import Conjectures.Bsd.LfunctionRational.Part03
import Conjectures.Bsd.LfunctionRational.Part08
import Conjectures.Bsd.LfunctionRational.Part14
import Conjectures.Bsd.LfunctionRational.Part19
import Conjectures.Bsd.LfunctionRational.Part20
import Conjectures.Bsd.LfunctionRational.Part55
import Conjectures.Bsd.LfunctionRational.Part61
import Conjectures.Bsd.LfunctionRational.Part62
import Conjectures.Bsd.LfunctionRational.Part63
import Conjectures.Bsd.LfunctionRational.Part64
import Conjectures.Bsd.LfunctionRational.Part67
import Conjectures.Bsd.LfunctionRational.Part68
import Conjectures.Bsd.LfunctionRational.Part89
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.LSeries.MellinEqDirichlet
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

/-
Adapted from OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics.
-/

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Conductor -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical






open DirSeries Filter
open scoped Topology ComplexConjugate

namespace Conductor


structure Poly (A : ℂ → ℂ) : Prop where
  diff : Differentiable ℂ A
  pos : Tendsto (fun x : ℝ ↦ ‖A x‖) atTop (𝓝 1)
  neg : ∃ b : ℝ, Tendsto (fun x : ℝ ↦ ‖A (1-x)‖ * Real.exp ((1-x)*b)) atTop (𝓝 1)

lemma one : Poly (fun _ ↦ 1) :=
  ⟨differentiable_const _, by simp,0,by simp⟩

lemma Poly.mul {A B} (h : Poly A) (g : Poly B) : Poly (fun s ↦ A s * B s) where
  diff := h.diff.mul g.diff
  pos := by simpa [norm_mul] using h.pos.mul g.pos
  neg := by
    obtain ⟨a,l⟩ := h.neg
    obtain ⟨b,m⟩ := g.neg
    refine ⟨a+b, ?_⟩
    have := l.mul m
    rw [one_mul] at this
    exact this.congr (fun x ↦ by rw [norm_mul,mul_add,Real.exp_add]; ring)

lemma leaf (a : Leaf) (ha : ‖a.u‖ = 1) : Poly a.pol := by
  have b := Real.log_pos (show (1:ℝ) < a.n by exact_mod_cast a.n_one)
  refine ⟨a.diff_pol, ?_, Real.log a.n, ?_⟩
  · have hz : Tendsto (fun x : ℝ ↦ wt x a.n) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simp only [norm_wt, Complex.ofReal_re]
      exact Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.atBot_mul_const b)
    simpa [Leaf.pol] using (hz.const_mul a.u).const_sub 1 |>.norm
  · have hz : Tendsto (fun x : ℝ ↦ (Real.exp ((1-x)*Real.log a.n) : ℂ)) atTop (𝓝 0) := by
      rw [← Complex.ofReal_zero]
      have : Tendsto (fun x : ℝ ↦ 1-x) atTop atBot := tendsto_atBot.2
        (fun c ↦ (eventually_ge_atTop (1-c)).mono (by intros; linarith))
      exact Complex.continuous_ofReal.continuousAt.tendsto.comp
        (Real.tendsto_exp_atBot.comp (this.atBot_mul_const b))
    have := (hz.sub_const a.u).norm
    rw [zero_sub,norm_neg,ha] at this
    apply this.congr
    intro x
    set t := (1-x)*Real.log a.n
    have e : wt (1-x) a.n = (Real.exp t : ℂ)⁻¹ := by
      rw [wt,neg_mul,Complex.exp_neg,Complex.ofReal_exp]
      unfold t
      rw [Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one]
    conv => rhs; rhs; rw [← Real.norm_of_nonneg (Real.exp_pos t).le,← Complex.norm_real]
    rw [← norm_mul,Leaf.pol,e, sub_mul,one_mul,mul_assoc,inv_mul_cancel₀
      (Complex.ofReal_ne_zero.mpr (Real.exp_pos t).ne'),mul_one]

lemma realize {E : Echo} (h : E ∈ Echo.finitePart) :
    ∃ A B, Poly A ∧ Poly B ∧ ∀ s : ℂ, 1 < s.re → A s = E.L s * B s := by
  refine Echo.finite_ind (P := fun E ↦ ∃ A B, Poly A ∧ Poly B ∧
    ∀ s : ℂ, 1 < s.re → A s = E.L s * B s) h ?_ ?_ ?_ ?_
  · intro a ha
    exact ⟨_,_,one,leaf a ha.norm,fun s h ↦ by
      have k := lt_trans zero_lt_one h
      rw [Leaf.L_eq _ k,inv_mul_cancel₀ (a.pol_ne k)]⟩
  · exact ⟨_,_,one,one,by simp⟩
  · intro E F _ _ i j
    obtain ⟨_,_,a,b,e⟩ := i
    obtain ⟨_,_,c,d,f⟩ := j
    exact ⟨_,_,a.mul c,b.mul d,fun s h ↦ by rw [e s h,f s h,Echo.L_add _ _ h]; ring⟩
  · intro E _ i
    obtain ⟨_,_,a,b,e⟩ := i
    exact ⟨_,_,b,a,fun s h ↦ by rw [e s h,Echo.L_neg _ h,inv_mul_cancel_left₀ (E.L_ne s)]⟩

private lemma affine {a b : ℝ}
    (h : Tendsto (fun x ↦ Real.exp (x*a + (1-x)*b)) atTop (𝓝 1)) : a = 0 := by
  have l : Tendsto (fun x ↦ x*a + (1-x)*b) atTop (𝓝 0) := by
    simpa only [Real.log_exp,Real.log_one] using h.log one_ne_zero
  have t : Tendsto (fun x : ℝ ↦ x+x-1) atTop atTop :=
    tendsto_atTop.2 (fun c ↦ (eventually_ge_atTop ((c+1)/2)).mono (by intros; linarith))
  have := (l.add l).sub (l.comp t)
  rw [add_zero,sub_zero] at this
  exact tendsto_nhds_unique tendsto_const_nhds
    (this.congr (fun x ↦ by rw [Function.comp_apply]; ring))

lemma unit {E : Echo} {N : ℚ} {μ : ℂ}
    (h : Mirror E 0 N μ) (fin : E ∈ Echo.finitePart) : N = 1 := by
  obtain ⟨_,_,r⟩ := h
  obtain ⟨A,B,pa,pb,right⟩ := realize fin
  set l := Real.log N / 2
  have eq (x : ℝ) :
      Real.exp (x*l) * ‖A x‖ * ‖B (1-x)‖ =
      Real.exp ((1-x)*l) * ‖A (1-x)‖ * ‖B x‖ := by
    have fe := r.transfer (C := fun s ↦ scale N s * A s) ((diff_scale N).mul pa.diff)
      pb.diff (fun s h ↦ by rw [right s h,completed,zpow_zero,mul_one,mul_assoc]) x
    have := congrArg (‖·‖) fe
    simpa [flip,norm_mul,r.norm,scale,norm_wave,l] using this
  obtain ⟨a,ha⟩ := pa.neg
  obtain ⟨b,hb⟩ := pb.neg
  suffices l = 0 by
    have n : (N : ℝ) = 1 := by
      rw [← Real.exp_log (Rat.cast_pos.mpr r.pos),
        show Real.log N = 0 by unfold l at this; linarith, Real.exp_zero]
    exact_mod_cast n
  have hn := ha.mul pb.pos
  have hd := pa.pos.mul hb
  rw [one_mul] at hn hd
  have ratio := hn.div hd one_ne_zero
  rw [div_one] at ratio
  apply affine (b := a-b-l)
  refine ratio.congr' ?_
  filter_upwards [hd.eventually_ne one_ne_zero] with x hx
  rw [Pi.div_apply,div_eq_iff hx]
  rw [mul_sub,mul_sub,Real.exp_add,Real.exp_sub,Real.exp_sub]
  field_simp
  linear_combination -eq x

end Conductor

lemma Mirror.unique_conductor {E F : Echo} {d : ℤ} {N M : ℚ} {μ ν : ℂ}
    (h : Mirror E d N μ) (g : Mirror F d M ν)
    (eo : E ∈ Echo.organic) (fo : F ∈ Echo.organic)
    (t : Finset Nat.Primes) (agree : ∀ q : PP, q.p ∉ t → E q = F q) :
    N = M := by
  have r := h.sub g
  rw [sub_self] at r
  exact (div_eq_one_iff_eq g.pos.ne').mp
    (Conductor.unit r ((E-F).finite_of_sparse (sub_mem eo fo) t
      (fun q h ↦ by rw [Echo.sub_apply,agree q h,sub_self])))
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Tuned -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

open North Filter
open scoped ComplexConjugate

abbrev Scoreline := GQ → ℂ

def Tuned (split : Nat.Primes → Prop) (h : Scoreline) (C : ℚ) : Prop :=
  ∃ (E : Echo) (d : ℤ) (ε : ℂ), E ∈ Echo.organic ∧
    (∀ᶠ q : Nat.Primes in cofinite, ∀ k : ℕ+, E (q,k) = h (loc q (frob q)^k.val)) ∧
    h 1 = 2*d ∧ Mirror E d C ε ∧ Twirls split E d C ε

abbrev Census := Nat.Primes → (Scoreline →+ ℂ) → Prop

def Certified (split : Nat.Primes → Prop) (c : Census) (h : Scoreline) : Prop :=
  ∃ C, Tuned split h C ∧ ∀ p r, c p r → r h = padicValRat p C

variable {h h' : Scoreline} {s s' : Nat.Primes → Prop} {c : Census} {C D : ℚ}

namespace Tuned

lemma zero : Tuned s 0 1 :=
  ⟨0,0,1,zero_mem _,by simp,by simp,Mirror.zero,Twirls.zero⟩

lemma pos (a : Tuned s h C) : 0 < C := let ⟨_,_,_,_,_,_,m,_⟩ := a; m.pos

lemma add (a : Tuned s h C) (b : Tuned s h' D) : Tuned s (h+h') (C*D) := by
  obtain ⟨E,d,ε,o,f,n,m,t⟩ := a
  obtain ⟨E',d',ε',o',f',n',m',t'⟩ := b
  refine ⟨E+E',d+d',ε*ε',add_mem o o',?_,by simp [n,n',mul_add],m.add m',t.add t'⟩
  filter_upwards [f,f'] with q g k i
  rw [Echo.add_apply,g,k]; rfl

lemma neg (a : Tuned s h C) : Tuned s (-h) C⁻¹ := by
  obtain ⟨E,d,ε,o,f,n,m,t⟩ := a
  refine ⟨-E,-d,ε⁻¹,neg_mem o,?_,by simp [n],m.neg,t.neg⟩
  filter_upwards [f] with q g i
  rw [Echo.neg_apply,g]; rfl

lemma bare (a : Tuned s h C) : Tuned (fun _ ↦ False) h C :=
  let ⟨_,_,_,o,f,n,m,_⟩ := a
  ⟨_,_,_,o,f,n,m,Eventually.of_forall (fun _ ↦ False.elim)⟩

lemma bar (a : Tuned s h C) : Tuned (fun _ ↦ False) (fun g ↦ conj (h g)) C := by
  obtain ⟨E,d,ε,o,f,n,m,_⟩ := a
  refine ⟨E.bar,d,conj ε,Echo.bar_organic o,?_,by simp [n,map_ofNat],m.bar,
    Eventually.of_forall (fun _ ↦ False.elim)⟩
  filter_upwards [f] with q g i
  rw [Echo.bar_apply,g]

lemma unique (a : Tuned s h C) (b : Tuned s' h D) : C = D := by
  obtain ⟨E,d,ε,o,f,n,m,_⟩ := a
  obtain ⟨E',d',ε',o',f',n',m',_⟩ := b
  obtain rfl : d = d' := Int.cast_injective (α := ℂ)
    (mul_left_cancel₀ (by norm_num) (n.symm.trans n'))
  have t : {q : Nat.Primes | ∀ k : ℕ+, E (q,k) = E' (q,k)}ᶜ.Finite :=
    (show ∀ᶠ q in cofinite, ∀ k, E (q,k) = E' (q,k) by
      filter_upwards [f,f'] with q e g i; rw [e,g])
  apply m.unique_conductor m' o o' t.toFinset
  rintro ⟨q,i⟩ h
  rw [Set.Finite.mem_toFinset,Set.notMem_compl_iff] at h
  exact h i

end Tuned

namespace Certified

lemma zero : Certified s c 0 :=
  ⟨1,Tuned.zero,by simp⟩

lemma add (a : Certified s c h) (b : Certified s c h') :
    Certified s c (h+h') :=
  let ⟨_,m,k⟩ := a; let ⟨_,m',k'⟩ := b
  ⟨_,m.add m',fun p r n ↦ by
    rw [map_add,k _ _ n,k' _ _ n,padicValRat.mul m.pos.ne' m'.pos.ne',Int.cast_add]⟩

lemma neg (a : Certified s c h) : Certified s c (-h) :=
  let ⟨_,m,k⟩ := a
  ⟨_,m.neg,fun p r n ↦ by rw [map_neg,k _ _ n,padicValRat.inv,Int.cast_neg]⟩

lemma sub (a : Certified s c h) (b : Certified s c h') :
    Certified s c (h-h') := by rw [sub_eq_add_neg]; exact a.add b.neg

lemma bill (a : Certified s c h) (b : Tuned s' h C) {p r} (k : c p r) :
    r h = padicValRat p C := let ⟨_,m,f⟩ := a; by rw [b.unique m,f _ _ k]

end Certified

variable (p : Nat.Primes)

def charge (n : ℕ) : Scoreline →+ ℂ where
  toFun f := f 1 - (∑ i ∈ Finset.range n, f (loc p (tau p)^i)) / n
  map_zero' := by simp
  map_add' := by intro f g; simp only [Pi.add_apply,Finset.sum_add_distrib]; ring

lemma charge_conj (n : ℕ) :
    charge p n (fun g ↦ conj (h g)) = conj (charge p n h) := by simp [charge]

lemma charge_one : charge p 1 h = 0 := by simp [charge]

open Gal

private lemma wave_nn {n : ℕ} (z : ℂ) (w : z^n = 1) :
    0 ≤ ((∑ i ∈ Finset.range n, z^i) / n).re := by
  rcases eq_or_ne z 1 with rfl|h
  · rcases eq_or_ne n 0 with rfl|h <;> simp_all
  rw [geom_sum_eq h, w]; simp

lemma charge_trace {n : ℕ} (hn : 0 < n) (R : GQ →* Mat ℂ)
    (e : R (loc p (tau p)) ^ n = 1) :
    (charge p n (fun g ↦ (R g).trace)).re ≤ 2 := by
  obtain ⟨x,y,_,_,_,w,t⟩ := roundPair _ ⟨n,hn,e⟩
  have a : x^n+y^n = 2 := by rw [← t,e]; simp
  have b : x^n*y^n = 1 := by rw [← mul_pow,w,← Matrix.det_pow,e,Matrix.det_one]
  have x1 : x^n = 1 := by
    rw [← sub_eq_zero, ← sq_eq_zero_iff]
    linear_combination x^n*a-b
  rw [x1,one_mul] at b
  change Complex.re ((R 1).trace - _) ≤ _
  simp_rw [map_pow,t]
  rw [Finset.sum_add_distrib,add_div,map_one,show (1 : Mat ℂ).trace = 2 by simp,
    Complex.sub_re,Complex.add_re,Complex.re_ofNat]
  exact sub_le_self _ (add_nonneg (wave_nn x x1) (wave_nn y b))

def quartet (h : Scoreline) : Scoreline := fun g ↦ 2*(h g + conj (h g))

lemma Tuned.billed (a : Tuned s h C) (b : Certified s' c (quartet h))
    {n} (k : c p (charge p n)) :
    (charge p n h).re = padicValRat p C := by
  have m := a.bare.add a.bar
  rw [show quartet h = (h + (fun g ↦ conj (h g))) + (h + (fun g ↦ conj (h g))) by
    funext; simp [quartet,two_mul]] at b
  have e := b.bill (m.add m) k
  have nz : C ≠ 0 := a.pos.ne'
  rw [map_add,map_add,charge_conj,padicValRat.mul (mul_ne_zero nz nz) (mul_ne_zero nz nz),
    padicValRat.mul nz nz] at e
  have f := congrArg Complex.re e
  simp at f
  linarith

def mugshot {G : Type} [Group G] (π : GQ →* G) : Census := fun q r ↦
  (∀ g ∈ wild q, π (loc q g) = 1) ∧
  ∃ n : ℕ, 0 < n ∧ ¬ q.val ∣ n ∧ π (loc q (tau q)) ^ n = 1 ∧ charge q n = r

def sunny {G : Type} [Group G] (π : GQ →* G) (q : Nat.Primes) : Prop :=
  π (loc q (frob q)) = 1
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Dab -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

open North NumberField
open North.Neck
open scoped nonZeroDivisors




variable {K : Type} [Field K] [NumberField K]
variable (p : Nat.Primes)

lemma dual_trace (y : K) : y ∈ D.lat (-different K) ↔
    ∀ x : 𝓞 K, ∃ n : ℤ, (n : ℚ) = Algebra.trace ℚ K (y*x) := by
  unfold D.lat
  rw [different,neg_neg,D.fi_fac]
  refine (FractionalIdeal.mem_dual (A := ℤ) (K := ℚ)
    (I := (1 : FractionalIdeal (𝓞 K)⁰ K)) (by exact (1 : FI K).ne_zero)).trans ?_
  simp [FractionalIdeal.mem_one_iff,Algebra.traceForm_apply]

lemma spot_trace (y : 𝓞 K) :
    ∃ n : ℤ, (n : ℚ) = Algebra.trace ℚ K y ∧ (n : kL p) = ∑ a, spot p a y := by
  obtain ⟨n,h⟩ := trace_int (x := (y : K))
    ((D.lat_le.mpr (neg_nonpos.mpr different_nn)) (lat_zero.mpr ⟨y,rfl⟩))
  let f (a) := OL.mk _ (bound_here p a y)
  have qb : (n : QB) = ∑ a : Emb K, a y := by
    rw [← map_intCast (algebraMap ℚ QB), h, trace_eq_sum_embeddings]
    exact (Fintype.sum_equiv Emb.alg _ _ (fun _ ↦ rfl)).symm
  have e : (n : OL p) = ∑ a, f a := by
    refine OL.coe_injective ?_
    rw [map_intCast,map_sum, ← map_intCast (via p), qb,map_sum]
    simp only [f, OL.coe_mk]; rfl
  exact ⟨n,h,by rw [← map_intCast (red p),e,map_sum]; simp only [spot_eq, f, small_of_bound _ (bound_here p _ y)]⟩

private lemma dual_spot (y : 𝓞 K) :
    (y : K)/p ∈ D.lat (-different K) ↔
      ∀ x : 𝓞 K, (∑ a, spot p a y * spot p a x) = 0 := by
  rw [dual_trace]
  refine forall_congr' fun x ↦ ?_
  obtain ⟨n,h,k⟩ := spot_trace p (y*x)
  simp_rw [← map_mul]
  rw [← k,CharP.intCast_eq_zero_iff _ (p : ℕ)]
  rw [show (y : K)/p * x = (p:ℚ)⁻¹ • ((y*x : 𝓞 K) : K) by
      rw [Algebra.smul_def,map_inv₀,map_natCast]; push_cast; ring,
    map_smul, ← h, smul_eq_mul, inv_mul_eq_div]
  simp_rw [eq_div_iff (Nat.cast_ne_zero.mpr p.prop.ne_zero : (p:ℚ) ≠ 0)]
  norm_cast
  simp [dvd_def, eq_comm, mul_comm]

private lemma spot_weight (y : 𝓞 K) (h : ∀ x, (∑ b, spot p b y * spot p b x) = 0)
    (a : Emb K) :
    (Finset.univ.filter (fun b ↦ spot p b = spot p a)).card * spot p a y = 0 := by
  have ind : LinearIndependent (kL p) (fun f : 𝓞 K →+* kL p ↦ ⇑f) :=
    (linearIndependent_monoidHom ..).comp RingHom.toMonoidHom
      (fun _ _ e ↦ DFunLike.ext _ _ (by have v := DFunLike.congr_fun e; exact v))
  apply linearIndependent_iff'.mp ind (Finset.univ.image (spot p))
    (fun f ↦ (Finset.univ.filter (fun b ↦ spot p b = f)).card * f y) _
    (spot p a) (Finset.mem_image_of_mem _ (Finset.mem_univ a))
  funext x
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,
    mul_assoc]
  simp only [← nsmul_eq_mul, ← Finset.sum_const]
  exact (Finset.sum_fiberwise_of_maps_to' (g := spot (K := K) p)
    (fun _ hb ↦ Finset.mem_image_of_mem _ hb) (fun f ↦ f y * f x)).trans (h x)


private lemma spot_mult (a : Emb K) :
    (Finset.univ.filter (fun b ↦ spot p b = spot p a)).card = (post p a).e := by
  let s := {b | spot p b = spot p a}
  suffices s.ncard = (post p a).e by
    simpa [s,← Set.ncard_coe_finset] using this
  refine le_antisymm ?_ ?_
  · obtain ⟨g,hg⟩ := exists_froben p
    let t := {b | post p b = post p a}
    let f : s × Fin (post p a).f → t := fun (b,i) ↦
      ⟨loc p (g^i.val) • b.val,by
        have e : spot p b.val = spot p a := b.prop
        rw [Set.mem_ofPred_eq,post_loc]
        apply IsDedekindDomain.HeightOneSpectrum.ext
        rw [post,post,label_ideal,label_ideal,e]⟩
    have read' (b) (i) (x) : spot p (f (b,i)).val x = spot p a x ^ p.val ^ i.val := by
      change spot p (loc p _ • b.val) x = _
      rw [spot_smul,map_pow,(air_eq_drift p).mpr hg,drift_pow,
        show spot p b.val = _ from b.prop]
    have inj : Function.Injective f := by
      rintro ⟨b,i⟩ ⟨c,j⟩ e
      obtain rfl : i = j := Fin.ext (spot_exponent p a i.isLt j.isLt
        (fun x ↦ by rw [← read' b, ← read' c,e]))
      have v := congrArg Subtype.val e
      dsimp only [f] at v
      exact Prod.ext (Subtype.ext (smul_left_cancel _ v)) rfl
    have le := Nat.card_le_card_of_injective _ inj
    rw [Nat.card_prod,Nat.card_fin,Nat.card_coe_set_eq,Nat.card_coe_set_eq,
      (post_spec p).count _ (post_p p a)] at le
    exact Nat.le_of_mul_le_mul_right le (post p a).f_pos
  · rw [← (post_spec p).inertia_count a]
    refine Set.ncard_le_ncard ?_
    rintro _ ⟨g,hg,rfl⟩
    change spot p _ = _
    exact DFunLike.ext _ _ (fun _ ↦ by rw [spot_smul,(air_eq_one p).mpr hg]; rfl)

lemma post_order (a : Emb K) : divisor (p:K) (post p a) = (post p a).e := by
  simpa [V.ord] using ord_p (post p a)

lemma spot_zero_iff (b : Emb K) {y : 𝓞 K} (hy : (y : K) ≠ 0) :
    spot p b y = 0 ↔ 0 < divisor (y:K) (post p b) := by
  rw [← RingHom.mem_ker, ← label_ideal,V.mem_iff _ hy]
  rfl

private lemma limit (a : Emb K) (tame : ¬ p.val ∣ (post p a).e) (i : ℤ) (hi : 0 ≤ i) :
    -(different K (post p a)) ≤ i - (post p a).e ↔ 0 < i := by
  obtain ⟨x,l,w⟩ := hit ((divisor (p:K)).update (post p a) i) {post p a}
  have here : divisor (x:K) (post p a) = i := by simpa using w _ (Finset.mem_singleton_self _)
  have away (v) (h : v ≠ post p a) : divisor (p:K) v ≤ divisor (x:K) v := by
    simpa [Finsupp.update_apply,h] using l v
  have nn : 0 ≤ divisor (x:K) := by
    intro v
    change (0:ℤ) ≤ _
    rcases eq_or_ne v (post p a) with rfl|ne
    · rwa [here]
    · refine le_trans ?_ (away v ne)
      simpa using divisor_int (p:𝓞 K) v
  obtain ⟨y,e⟩ := lat_zero.mp ((lat_iff x.ne_zero).mpr nn)
  have nz : (y : K) ≠ 0 := e.symm ▸ x.ne_zero
  have pn : (p:K) ≠ 0 := Nat.cast_ne_zero.mpr p.prop.ne_zero
  have iff := dual_spot p y
  rw [lat_iff (div_ne_zero nz pn),divisor_div nz pn,e] at iff
  constructor
  · intro h
    have v := spot_weight p y (iff.mp (by
      intro v
      rw [Finsupp.neg_apply,Finsupp.sub_apply]
      rcases eq_or_ne v (post p a) with rfl|ne
      · rwa [post_order,here]
      · exact (neg_nonpos.mpr (different_nn v)).trans (sub_nonneg.mpr (away v ne)))) a
    rw [spot_mult,mul_eq_zero,CharP.cast_eq_zero_iff _ p.val,spot_zero_iff p a nz,e,here] at v
    exact v.resolve_left tame
  · intro pos
    have h := iff.mpr (fun z ↦ Finset.sum_eq_zero fun b _ ↦ by
      have z : spot p b y = 0 := by
        rw [spot_zero_iff p b nz,e]
        rcases eq_or_ne (post p b) (post p a) with eq|ne
        · rwa [eq,here]
        exact lt_of_lt_of_le (by rw [post_order]; exact_mod_cast (post p b).e_pos)
          (away _ ne)
      rw [z,zero_mul]) (post p a)
    rwa [Finsupp.neg_apply,Finsupp.sub_apply,here,post_order] at h

lemma different_tame (v : V K) (tame : ¬ v.p.val ∣ v.e) :
    different K v = (v.e : ℤ) - 1 := by
  obtain ⟨a,h⟩ := send (v := v) rfl
  have t := limit v.p a (by rwa [h])
  rw [h] at t
  have := t 0 le_rfl
  have := t 1 zero_le_one
  omega

lemma norm_order (I : D K) :
    padicValRat p I.norm = ∑ v ∈ above K p, I v * (v.f : ℤ) := by
  induction I using D.induction with
  | zero => simp
  | add I J i j =>
    rw [D.norm_add,padicValRat.mul I.norm_pos.ne' J.norm_pos.ne',i,j]
    simp [add_mul,Finset.sum_add_distrib]
  | neg I i =>
    rw [D.norm_neg,padicValRat.inv,i]
    simp
  | atom v =>
    rw [D.norm_atom,v.q_eq,Nat.cast_pow,padicValRat.pow]
    rcases eq_or_ne v.p p with h|h
    · rw [h,padicValRat.self p.prop.one_lt]
      simp [V.atom_apply,h]
    · have nd : ¬ p.val ∣ v.p.val :=
        fun d ↦ h (Subtype.ext ((Nat.dvd_prime v.p.prop).mp d |>.resolve_left p.prop.ne_one).symm)
      rw [padicValRat.of_nat,padicValNat.eq_zero_of_not_dvd nd]
      simp [V.atom_apply,h]
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Bore -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

open North Filter NumberField

def pass (K : Type) [Field K] [NumberField K] : Scoreline := fun g ↦
  ∑ a : Emb K, if g • a = a then (1 : ℂ) else 0

variable {K : Type} [Field K] [NumberField K] (p : Nat.Primes)

private lemma period (killed : ∀ g ∈ wild p, ∀ a : Emb K, loc p g • a = a)
    (a : Emb K) (n : ℕ) : loc p (tau p)^n • a = a ↔ (post p a).e ∣ n := by
  let f := MulAction.toPermHom GQ (Emb K)
  let j := f.comp (loc p)
  let H := (Subgroup.zpowers (j (tau p))).comap j
  have contained : inertia p ≤ H := by
    apply inertia_generates
    · apply isClosed_iff_frequently.mpr
      intro x hx
      obtain ⟨y,hy,e⟩ := (hx.and_eventually (eventually_all.mpr fun a : Emb K ↦
        (continuous_loc p).continuousAt.eventually (a.eventually_smul (loc p x)))).exists
      change j x ∈ Subgroup.zpowers (j (tau p))
      rw [show j x = j y from Equiv.ext fun a ↦ (e a).symm]
      exact hy
    · intro x hx
      change j x ∈ Subgroup.zpowers (j (tau p))
      rw [show j x = 1 from Equiv.ext (killed x hx)]
      exact one_mem _
    · exact Subgroup.mem_zpowers _
  have eq : MulAction.orbit (Subgroup.zpowers (loc p (tau p))) a =
      {b | ∃ g ∈ inertia p, loc p g • a = b} := by
    ext b : 1
    constructor
    · rintro ⟨⟨g,z,rfl⟩,rfl⟩
      exact ⟨_, (inertia p).zpow_mem (tau_mem p) z, by rw [map_zpow]; rfl⟩
    · rintro ⟨g,m,rfl⟩
      obtain ⟨z,e⟩ : j g ∈ Subgroup.zpowers (f (loc p (tau p))) := contained m
      beta_reduce at e
      rw [← map_zpow] at e
      exact ⟨⟨_,z,rfl⟩,congrArg (fun u ↦ u a) e⟩
  rw [MulAction.pow_smul_eq_iff_minimalPeriod_dvd,MulAction.minimalPeriod_eq_card,
    ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, eq,(post_spec p).inertia_count]

lemma sum_post (f : V K → ℂ) :
    ∑ a, f (post p a) = ∑ v ∈ above K p, (v.e*v.f : ℂ) * f v := by
  rw [← Finset.sum_fiberwise_of_maps_to'
    (fun a _ ↦ mem_above.mpr (post_p p a))]
  apply Finset.sum_congr rfl
  intro v hv
  rw [Finset.sum_const, nsmul_eq_mul, ← Set.ncard_coe_finset]
  simp only [Finset.coe_filter, Finset.mem_univ,true_and,
    (post_spec p).count _ (mem_above.mp hv),Nat.cast_mul]

private lemma relative_hits (n d : ℕ) (hn : 0 < n) (hd : 0 < d) (h : d ∣ n) :
    (∑ i ∈ Finset.range n, if d ∣ i then (1:ℂ) else 0)/n = 1/d := by
  obtain ⟨k,rfl⟩ := h
  have e : (Finset.range (d*k)).filter (d ∣ ·) = (Finset.range k).image (d * ·) := by
    ext
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨l,x,rfl⟩
      exact ⟨x,(Nat.mul_lt_mul_left hd).mp l,rfl⟩
    · rintro ⟨x,l,rfl⟩
      exact ⟨(Nat.mul_lt_mul_left hd).mpr l,dvd_mul_right ..⟩
  rw [← Finset.sum_filter,e,Finset.sum_image (fun _ _ _ _ ↦ Nat.eq_of_mul_eq_mul_left hd),
    Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    div_eq_div_iff (Nat.cast_ne_zero.mpr hn.ne' : ((d*k : ℕ) : ℂ) ≠ 0)
      (Nat.cast_ne_zero.mpr hd.ne'),Nat.cast_mul]
  ring

theorem bill_pass {G : Type} [Group G] {π : GQ →* G}
    (small : ∀ g, π g = 1 → ∀ a : Emb K, g • a = a)
    {r} (h : mugshot π p r) :
    r (pass K) = padicValRat p (different K).norm := by
  obtain ⟨wild,n,hn,fresh,e,rfl⟩ := h
  have per := period p (fun g hg ↦ small _ (wild g hg))
  have dvd (a : Emb K) : (post p a).e ∣ n :=
    (per a n).mp (small _ (by rw [map_pow,e]) a)
  simp only [charge, pass, AddMonoidHom.coe_mk, ZeroHom.coe_mk, one_smul, ↓reduceIte, per]
  rw [Finset.sum_comm,Finset.sum_div,← Finset.sum_sub_distrib]
  simp_rw [fun a ↦ relative_hits n _ hn (post p a).e_pos (dvd a)]
  rw [sum_post p (fun v : V K ↦ 1-1/(v.e:ℂ)), norm_order,Int.cast_sum]
  apply Finset.sum_congr rfl
  intro v hv
  have tame : ¬ v.p.val ∣ v.e := by
    obtain ⟨a,rfl⟩ := send (mem_above.mp hv)
    rw [post_p]
    exact fun d ↦ fresh (d.trans (dvd a))
  rw [different_tame _ tame]
  push_cast
  have nz : (v.e:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr v.e_pos.ne'
  field_simp
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Wool -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

open North NumberField
open scoped ComplexConjugate



variable {K : Type} [Field K] [NumberField K] (p : Nat.Primes)

def Thread (x : K) (f : Emb K → ZMod p) : Prop :=
  ∀ a, ‖Neck.here p a x‖ ≤ 1 ∧
    small p (Neck.here p a x) = algebraMap _ _ (f a)

namespace Thread
variable {p} {x : K} {f : Emb K → ZMod p}


private lemma near_one (a : Emb K) {y} (h : (post p a).Halo 1 (x-y)) :
    ‖Neck.here p a x - Neck.here p a y‖ < 1 := by
  rw [← map_sub]
  rw [post_halo,zpow_one] at h
  exact h.trans_lt (post p a).digit_lt

lemma stitch (h : ∀ a, (post p a).Halo 1 (x-(f a).val)) : Thread p x f := by
  intro a
  have lt := near_one a (h a)
  rw [map_natCast] at lt
  rw [small_of_close _ lt,small_natCast, ← map_natCast (algebraMap (ZMod p) (kL p)),
    ZMod.natCast_zmod_val]
  refine ⟨?_,rfl⟩
  nth_rw 1 [← sub_add_cancel (Neck.here p a x) ((f a).val : QL p)]
  refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le lt.le ?_)
  simpa only [map_natCast] using bound_intQL p ((f a).val : ℤ_[p])

lemma separate (h : Thread p x f) {y g} (k : Thread p y g)
    (c : ∀ a, (post p a).Halo 1 (x-y)) : f = g :=
  funext fun a ↦ (algebraMap _ (kL p)).injective
    ((h a).2.symm.trans ((small_of_close _ (near_one a (c a))).trans (k a).2))

lemma at_iff (h : Thread p x f) (a) : (post p a).At 0 x ↔ f a ≠ 0 := by
  rw [← map_ne_zero_iff (algebraMap _ (kL p)) (algebraMap (ZMod p) (kL p)).injective,
    ← (h a).2,small_ne_zero]
  rcases eq_or_ne x 0 with rfl|nx
  · simp [V.At]
  rw [V.At, and_iff_right nx, post_unit p a nx]; rfl

private lemma reflect {z : ℚ} {u : ZMod p}
    (e : small p z = algebraMap _ _ u) (nz : u ≠ 0) :
    lacquer p z = u := by
  have a : ‖(z : ℚ_[p])‖ = 1 := by
    rw [← norm_ratQL,map_ratCast,← small_ne_zero,e]
    exact (isUnit_iff_ne_zero.mpr nz |>.map _).ne_zero
  let b : ℤ_[p] := ⟨z,a.le⟩
  rw [lacquer_residue b rfl a]
  apply (algebraMap _ (kL p)).injective
  rw [← small_int,IsScalarTower.algebraMap_eq _ ℚ_[p] _,RingHom.comp_apply,
    show algebraMap _ ℚ_[p] b = z from rfl,map_ratCast,e]

lemma norm [IsTotallyComplex K] (h : Thread p x f) (unit : ∀ a, f a ≠ 0) :
    lacquer p (divisor x).norm = ∏ a, f a := by
  let a : Emb K := Classical.ofNonempty
  have n := ((h.at_iff a).mpr (unit a)).1
  let z : Kˣ := Units.mk0 x n
  change lacquer p (divisor (z : K)).norm = _
  rw [D.norm_divisor,abs_of_nonneg (norm_nn _)]
  apply reflect _ (Finset.prod_ne_zero_iff.mpr (fun a _ ↦ unit a))
  have inqb : ((Algebra.norm ℚ x : ℚ) : QB) = ∏ a : Emb K, a x :=
    norm_QB x
  let g (b) := OL.mk _ (h b).1
  have eq : ((Algebra.norm ℚ (z : K) : ℚ) : QL p) =
      algebraMap _ _ (∏ b, g b) := by
    rw [map_prod,← map_ratCast (via p),show (z:K) = x from rfl,inqb,map_prod]
    simp only [g,OL.coe_mk]; rfl
  rw [eq,small_coe,map_prod,map_prod]
  exact Finset.prod_congr rfl (fun b _ ↦ ((small_of_bound p (h b).1).symm.trans (h b).2))

lemma buzz {y : 𝓞 K} (h : Thread p (y:K) f) :
    buzz ((y : K)/p) = ∏ a, ZMod.stdAddChar (f a) := by
  obtain ⟨n,e,w⟩ := spot_trace p y
  have z : (n : ZMod p) = ∑ a, f a := by
    apply (algebraMap _ (kL p)).injective
    rw [map_intCast,w,map_sum]
    exact Finset.sum_congr rfl (fun a _ ↦ by rw [Neck.spot_eq,(h a).2])
  have sum (s : Finset (Emb K)) :
      ∏ a ∈ s, ZMod.stdAddChar (f a) = ZMod.stdAddChar (∑ a ∈ s, f a) := by
    induction s using Finset.induction_on <;> simp_all [AddChar.map_add_eq_mul]
  rw [sum,← z,ZMod.stdAddChar_coe,Seed.buzz,
    show (y : K)/p = (p:ℚ)⁻¹ • (y:K) by simp [Algebra.smul_def]; ring,
    map_smul,← e,smul_eq_mul]
  push_cast; ring_nf

end Thread


structure Flat (K : Type) [Field K] [NumberField K] (p : Nat.Primes) : Prop where
  e (a : Emb K) : (post p a).e = 1
  inj : Function.Injective (post (K := K) p)

lemma Flat.weave {p : Nat.Primes} (h : Flat K p) (f : Emb K → ZMod p) :
    ∃ x : 𝓞 K, Thread p (x:K) f ∧ ∀ a, (post p a).Halo 1 ((x:K) - (f a).val) := by
  let up := Function.invFun (post (K := K) p)
  obtain ⟨x,c,l⟩ := approximate (0 : D K) (above K p)
    (fun v ↦ (f (up v)).val) (fun _ ↦ 1)
  have ok : Thread p (x:K) f := Thread.stitch (fun a ↦ by
    have t := c (post p a) (by simp)
    rwa [show up (post p a) = a from Function.leftInverse_invFun h.inj _] at t)
  obtain ⟨y,eq⟩ : ∃ y : 𝓞 K, (y:K) = x := by
    apply lat_zero.mp
    apply V.lat.mpr
    intro v
    by_cases m : v ∈ above K p
    · obtain ⟨a,rfl⟩ := send (mem_above.mp m)
      rw [Finsupp.coe_zero,Pi.zero_apply,post_halo,zpow_zero]
      exact (ok a).1
    · exact fun _ ↦ l v m
  refine ⟨y,eq.symm ▸ ok,fun a ↦ ?_⟩
  rw [eq]
  have t := c (post p a) (by simp)
  rwa [show up (post p a) = a from Function.leftInverse_invFun h.inj _] at t

def matP (K : Type) [Field K] (p : Nat.Primes) [NumberField K] : D K := divisor (p:K)

lemma p_nn : 0 ≤ matP K p := by simpa [matP] using divisor_int (p:𝓞 K)

lemma p_bad : (matP K p).bad = above K p := by
  ext v
  rw [D.mem_bad,mem_above]
  have n : ((p:𝓞 K) : K) ≠ 0 := by push_cast; exact Nat.cast_ne_zero.mpr p.prop.ne_zero
  rw [← Nat.Primes.coe_nat_inj]
  simpa [V.ord,matP,v.mem_asIdeal_natCast,(Nat.dvd_prime p.prop),v.p.prop.ne_one] using!
    (v.mem_iff n).symm

namespace Flat
variable {p}
lemma p_post (h : Flat K p) (a : Emb K) : matP K p (post p a) = 1 := by
  rw [matP,post_order,h.e]; rfl
end Flat

lemma tight_P {p : Nat.Primes} {x : K} {f} (t : Thread p x f) :
    Tight (matP K p).bad 0 x ↔ ∀ a, f a ≠ 0 := by
  rw [p_bad]
  refine ⟨fun d a ↦ (t.at_iff _).mp (d _ (by simp)), fun d v m ↦ ?_⟩
  obtain ⟨a,rfl⟩ := send (mem_above.mp m)
  exact (t.at_iff _).mpr (d a)

variable {p}

def hueTwist (χ : DirichletCharacter ℂ p) : Tint K where
  toFun I := .ofMul ⟨χ (lacquer p I.norm), by
    change _ ∈ Metric.sphere (0 : ℂ) 1
    rw [Metric.mem_sphere,dist_zero_right]
    exact (char_spark χ (isUnit_iff_ne_zero.mpr (lacquer_ne I.norm_pos.ne'))).norm⟩
  map_zero' := by
    apply glow_injective
    change χ _ = 1; simp
  map_add' I J := by
    apply glow_injective; rw [glow_add]
    exact show χ (lacquer p (I+J).norm) = χ (lacquer p I.norm) * χ (lacquer p J.norm) from
      by rw [D.norm_add,map_mul,map_mul]

lemma glow_hue (χ : DirichletCharacter ℂ p) (I : D K) :
    glow (hueTwist χ I) = χ (lacquer p I.norm) := rfl

namespace Flat
variable [IsTotallyComplex K]

lemma hue_primary (h : Flat K p) (χ : DirichletCharacter ℂ p) (ne : χ ≠ 1) :
    Primary (matP K p) (hueTwist χ) where
  nn := p_nn p
  respects x close := by
    have t : Thread p (x:K) (fun _ ↦ 1) := Thread.stitch (fun a ↦ by
      have c := close (post p a) (by simp [p_bad])
      simpa only [h.p_post,ZMod.val_one,Nat.cast_one] using c)
    apply glow_injective
    rw [glow_hue,t.norm (fun _ ↦ one_ne_zero)]
    simp
  witness v m := by
    obtain ⟨z,n,bad⟩ : ∃ z, z ≠ 0 ∧ χ z ≠ 1 := by
      by_contra! c
      refine ne (DFunLike.ext _ _ fun z ↦ ?_)
      by_cases u : IsUnit z
      · rw [c _ u.ne_zero]; rw [MulChar.one_apply u]
      rw [MulChar.map_nonunit _ u,MulChar.map_nonunit _ u]
    rw [p_bad,mem_above] at m
    obtain ⟨b,rfl⟩ := send m
    obtain ⟨x,t,c⟩ := h.weave (fun a ↦ if b = a then z else 1)
    have un (a : Emb K) : (if b = a then z else 1) ≠ 0 := by split <;> simp [n]
    have d := (tight_P t).mpr un
    refine ⟨Units.mk0 x ((t.at_iff b).mpr (un b)).1, ?_, by simpa using d.away, ?_⟩
    · intro w hw
      have q := D.bad_mono (sub_le_self _ (post p b).atom_nn) hw
      rw [p_bad,mem_above] at q
      obtain ⟨a,rfl⟩ := send q
      rw [D.mem_bad,Finsupp.sub_apply,h.p_post,V.atom_apply] at hw
      have na : post p b ≠ post p a := by intro e; simp [e] at hw
      rw [Finsupp.sub_apply,h.p_post,V.atom_apply,ite_eq_right na,sub_zero,Units.val_mk0]
      simpa only [ite_eq_right (ne_of_apply_ne _ na),ZMod.val_one,Nat.cast_one] using c a
    · rw [Units.val_mk0,ne_eq, ← glow_eq_one, glow_hue,t.norm un]
      simpa using bad

def dye (h : Flat K p) (χ : DirichletCharacter ℂ p) (ne : χ ≠ 1) : Hecke K :=
  ⟨_,_,h.hue_primary χ ne⟩

lemma dye_paint (h : Flat K p) (χ : DirichletCharacter ℂ p) (ne : χ ≠ 1)
          {x : K} {f} (t : Thread p x f) :
          (h.dye χ ne).paint (-matP K p) (x/p) = ∏ a, χ (f a) := by
        have nz : (p:K) ≠ 0 := Nat.cast_ne_zero.mpr p.prop.ne_zero
        have tight : Tight (h.dye χ ne).F.bad (matP K p) (p:K) := fun _ _ ↦ ⟨nz,rfl⟩
        have at_p : (h.dye χ ne).paint (matP K p) (p:K) = 1 := by
          rw [Hecke.paint,ite_eq_left tight,matP,sub_self,map_zero,glow_zero]
        rw [← one_mul ((h.dye χ ne).paint _ _), ← at_p,← Hecke.paint_mul _ tight,
    /- -/ add_neg_cancel,mul_div_cancel₀ _ nz]
        simp only [Hecke.paint,dye,sub_zero]
        rw [tight_P t]
        split
        next unit => rw [glow_hue,t.norm unit,map_prod]
        next z =>
          push Not at z
          obtain ⟨a,e⟩ := z
          exact (Finset.prod_eq_zero (Finset.mem_univ a) (by
            rw [e,MulChar.map_nonunit _ not_isUnit_zero])).symm

end Flat

lemma p_norm : (matP K p).norm = (p:ℚ)^deg K := by
  let x := Units.mk0 (p:K) (Nat.cast_ne_zero.mpr p.prop.ne_zero)
  change (divisor (x:K)).norm = _
  rw [D.norm_divisor,show (x:K) = p from rfl,Algebra.norm_natCast,abs_of_nonneg (by positivity)]
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Scarf -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

open NumberField

namespace Hecke
variable {K : Type} [Field K] [NumberField K]

structure Dry (H : Hecke K) (p : Nat.Primes) : Prop where
  flat : Flat K p
  disj : Disjoint H.F.bad (above K p)
  away : Away (above K p) H.pad
  hush : H.χ (matP K p) = 0

namespace Dry
variable {H : Hecke K} {p : Nat.Primes} (d : Dry H p)

private abbrev Tuple (K : Type) [Field K] (p : Nat.Primes) := Emb K → ZMod p

private def rep (d : Dry H p) (f : Tuple K p) : 𝓞 K := (d.flat.weave f).choose

include d

private lemma sewn (f : Tuple K p) : Thread p (d.rep f : K) f :=
  (d.flat.weave f).choose_spec.1

private lemma off : Away H.F.bad (matP K p) :=
  fun _ m ↦ D.zero_off (p_nn p) (fun n ↦ Finset.disjoint_left.mp d.disj m (by rwa [p_bad] at n))

omit d in
private lemma denom (x : 𝓞 K) : (x : K)/p ∈ D.lat (-matP K p) := by
  let n : (p:K) ≠ 0 := Nat.cast_ne_zero.mpr p.prop.ne_zero
  rcases eq_or_ne (x : K) 0 with z|nz
  · rw [z,zero_div]; apply zero_mem
  rw [lat_iff (div_ne_zero nz n),divisor_div nz n,matP]
  rw [le_sub_iff_add_le,neg_add_cancel]
  exact divisor_int x

private lemma sep {f g : Tuple K p}
    (h : (d.rep f : K)/p - (d.rep g : K)/p ∈ H.pad.lat) : f = g := by
  have k : (p : K) ∈ D.lat (matP K p) :=
    (lat_iff (Nat.cast_ne_zero.mpr p.prop.ne_zero)).mpr le_rfl
  have v := D.mul_lat h k
  rw [← sub_div,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr p.prop.ne_zero)] at v
  apply (d.sewn f).separate (d.sewn g)
  intro a
  simpa [d.flat.p_post,d.away _ (show post p a ∈ above K p by simp)] using V.lat.mp v (post p a)

private lemma old_paint (y : K) (x : 𝓞 K) :
    H.paint (H.pad - matP K p) (y + x/p) = H.paint H.pad y := by
  rw [H.paint_shift _ d.off,d.hush,glow_zero,one_mul]
  apply H.paint_close
  intro v m
  rw [add_sub_cancel_left,← Finsupp.add_apply, H.pad_add]
  apply (V.lat.mp (denom (p := p) x) v).mono
  rw [Finsupp.neg_apply,Finsupp.neg_apply,neg_le_neg_iff,d.off v m]
  exact different_nn v

variable [IsTotallyComplex K] (χ : DirichletCharacter ℂ p) (ne : χ ≠ 1)

private lemma dyed_paint {y : K} (hy : y ∈ H.pad.lat) (f : Tuple K p) :
    (d.flat.dye χ ne).paint (H.pad - matP K p) (y + (d.rep f : K)/p) =
      χ (lacquer p H.cond) * (∏ a, χ (f a)) := by
  have off : Away (d.flat.dye χ ne).F.bad (-H.pad) := by
    change Away (matP K p).bad _
    rw [p_bad]; exact d.away.neg
  have e := (d.flat.dye χ ne).paint_period (J := H.pad - matP K p)
    (x := y + (d.rep f : K)/p) (y := (d.rep f : K)/p) (by
      rw [add_sub_cancel_right,show (d.flat.dye χ ne).F = matP K p from rfl,sub_add_cancel]; exact hy)
  rw [e,show H.pad - matP K p = -matP K p - -H.pad by abel, paint_shift _ _ off,
    d.flat.dye_paint χ ne (d.sewn f),
    show (d.flat.dye χ ne).χ = hueTwist χ from rfl, glow_hue, D.norm_neg,H.norm_pad,inv_inv]

def jacket (d : Dry H p) (χ : DirichletCharacter ℂ p) (ne : χ ≠ 1) :=
  H.combine (d.flat.dye χ ne) (show Disjoint H.F.bad (d.flat.dye χ ne).F.bad from by change Disjoint _ (matP K p).bad; rw [p_bad]; exact d.disj)

lemma jacket_F : (d.jacket χ ne).F = H.F + matP K p := rfl

lemma jacket_pad : (d.jacket χ ne).pad = H.pad - matP K p := by
  rw [pad,jacket_F,pad]; abel

lemma jacket_cond : (d.jacket χ ne).cond = H.cond * (p:ℚ)^deg K := by
  rw [cond,jacket_F,D.norm_add,p_norm,cond,mul_assoc]

private lemma sample {y : K} (hy : y ∈ H.pad.lat) (f : Tuple K p) :
    let z := y + (d.rep f : K)/p
    (d.jacket χ ne).paint (d.jacket χ ne).pad z * buzz z =
      (H.paint H.pad y * buzz y) * χ (lacquer p H.cond) *
        ∏ a, (χ (f a) * ZMod.stdAddChar (f a)) := by
  dsimp only
  rw [jacket_pad,jacket,combine_paint,d.old_paint, d.dyed_paint χ ne hy,
    buzz_add,(d.sewn f).buzz,Finset.prod_mul_distrib]
  ring

lemma jacket_gauss :
    (d.jacket χ ne).gauss = H.gauss * χ (lacquer p H.cond) * budSum χ ^ deg K := by
  rw [(d.jacket χ ne).gauss_sum (fun z : Fin H.F.size × Tuple K p ↦
    H.pad.rep H.nn z.1 + (d.rep z.2:K)/p)]
  · rw [Fintype.sum_prod_type]
    simp_rw [fun i ↦ d.sample χ ne (H.pad.rep_mem H.nn i), ← Finset.mul_sum]
    rw [← Finset.sum_mul, ← Finset.sum_mul,
      ← Fintype.prod_sum (fun (_ : Emb K) x ↦ χ x * ZMod.stdAddChar x),
      Finset.prod_const,Finset.card_univ,Emb.card]
    rfl
  · rw [Fintype.card_prod,Fintype.card_fin,jacket_F,D.size_add H.nn (p_nn p)]
    have sz := D.cast_size (p_nn (K := K) p)
    rw [p_norm] at sz
    rw [Fintype.card_fun,ZMod.card,Emb.card,← deg]
    congr 1
    exact_mod_cast sz.symm
  · intro z
    rw [jacket_pad]
    have ng : H.pad ≤ 0 := sub_nonpos.mpr ((neg_nonpos.mpr different_nn).trans H.nn)
    exact add_mem ((D.lat_le.mpr (sub_le_self _ (p_nn p))) (H.pad.rep_mem H.nn z.1))
      ((D.lat_le.mpr (by simpa using sub_le_sub_left ng (matP K p))) (denom _))
  · rintro ⟨i,f⟩ ⟨j,g⟩ e
    dsimp only at e
    rw [add_sub_add_comm] at e
    obtain rfl : f = g := d.sep ((add_mem_cancel_left
      (sub_mem (H.pad.rep_mem H.nn i) (H.pad.rep_mem H.nn j))).mp
      ((D.lat_le.mpr (sub_le_self _ H.nn)) e))
    rw [sub_self,add_zero,← H.pad_add] at e
    exact Prod.ext (H.pad.rep_sep _ e) rfl

open Paint

private lemma atom_val (v : V K) :
    val (d.jacket χ ne).F.bad (d.jacket χ ne).χ v.atom =
      χ v.q * val H.F.bad H.χ v.atom := by
  rw [val_atom,val_atom,jacket_F,D.bad_add H.nn (p_nn p),p_bad]
  simp only [Finset.mem_union,mem_above]
  by_cases m : v ∈ H.F.bad
  · simp [m]
  simp only [m, false_or, ite_false]
  split
  next e =>
    rw [v.q_eq,e,Nat.cast_pow,ZMod.natCast_self,zero_pow v.f_pos.ne',
      MulChar.map_nonunit _ not_isUnit_zero,zero_mul]
  next e =>
    have nz : (v.q : ZMod p) ≠ 0 := by
      rw [v.q_eq,Nat.cast_pow]
      exact pow_ne_zero _ (mt (CharP.cast_eq_zero_iff _ p.val _).mp
        (fun h ↦ e (Subtype.ext (((Nat.dvd_prime v.p.prop).mp h).resolve_left p.prop.ne_one).symm)))
    rw [show (d.jacket χ ne).χ = H.χ + hueTwist χ from rfl,
      AddMonoidHom.add_apply,glow_add,glow_hue,D.norm_atom,lacquer_nat nz,mul_comm]

private lemma jacket_leaf (v : V K) :
    leaf (d.jacket χ ne).F.bad (d.jacket χ ne).χ v =
      (leaf H.F.bad H.χ v).twisted (scarf χ) := by
  unfold Leaf.twisted
  simp [leaf,Leaf.n,v.q_eq,d.atom_val,scarf_apply]

lemma jacket_echo :
    (d.jacket χ ne).echo = Echo.twist (scarf χ) H.echo := by
  apply Echo.ext; intro q
  simp only [Hecke.echo,echo_apply,d.jacket_leaf,Leaf.echo_twisted,Echo.twist_apply,Finset.mul_sum]

lemma jacket_root (n : ℕ) (e : deg K = 2*n) :
    (d.jacket χ ne).root =
      H.root * χ (lacquer p H.cond) * (budSum χ ^ 2 / p)^n := by
  rw [root,d.jacket_gauss,jacket_F,D.norm_add,p_norm,e,root,
    Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast,mul_comm 2 n,pow_mul (p:ℝ),
    Real.sqrt_mul' _ (sq_nonneg _),Real.sqrt_sq (by positivity)]
  push_cast
  rw [mul_comm n 2,pow_mul,div_pow]
  ring
end Dry
end Hecke
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Glyph -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

open NumberField North Filter

namespace Hum
variable {K : Type} [Field K] [NumberField K] (χ : Hum K)

def glyph : Scoreline := fun g ↦
  ∑ a : Emb K, if g ∈ a.den then glow (χ.val a g) else 0

lemma glyph_one : χ.glyph 1 = deg K := by
  simp [glyph, one,Emb.card,deg]

def Blank := ∀ a g, g ∈ a.den → χ.val a g = 0

private def Fits (H : Hecke K) (p : Nat.Primes) : Prop :=
  Glassy K p ∧ (∀ v ∈ above K p, v ∉ H.F.bad) ∧
  ∀ v ∈ above K p, H.χ v.atom = χ.ping v

private lemma fits_zero (b : χ.Blank) :
    ∀ᶠ p in cofinite, χ.Fits 0 p := by
  filter_upwards [glassy K] with p g
  refine ⟨g,by simp, fun v m ↦ ?_⟩
  obtain ⟨a,rfl⟩ := send (mem_above.mp m)
  rw [χ.ping_eq g a rfl,b _ _ (g.fixes a)]; rfl

private lemma find_fitting [IsTotallyComplex K] :
    ∃ H, (χ.Blank → H = 0) ∧ ∀ᶠ p in cofinite, χ.Fits H p := by
  by_cases b : χ.Blank
  · exact ⟨0,fun _ ↦ rfl,χ.fits_zero b⟩
  obtain ⟨S,h⟩ := off_finset χ.usual
  have := fillElls
  obtain ⟨n,r⟩ := (Ells.law (Finset.insert_nonempty trio S)
    (χ := χ) (fun p m ↦ h p (fun hp ↦ m (Finset.mem_insert_of_mem hp)))).smooth
  let t := overP K (insert trio S)
  have sm : Smooth t χ.tint := ⟨n,fun x c ↦ congrArg Subtype.val (r x c)⟩
  obtain ⟨F,sub,_,pr,e⟩ := sm.primary
  refine ⟨⟨_,_,pr⟩,fun k ↦ False.elim (b k),?_⟩
  filter_upwards [glassy K,V.above_cofinite (show ∀ᶠ v in cofinite, v ∉ t from
    t.finite_toSet.compl_mem_cofinite)] with p glass away
  simp_rw [← mem_above] at away
  exact ⟨glass,fun v m f ↦ away v m (sub f),
    fun v m ↦ (e _ (Away.atom (away v m))).trans (χ.atom v)⟩

omit [NumberField K] in
private lemma powers {a : Emb K} {g} (m : g ∈ a.den) (n : ℕ) :
    glow (χ.val a (g^n)) = glow (χ.val a g)^n := by
  induction n with
  | zero => simp [one]
  | succ n ih => rw [pow_succ,χ.mul (pow_mem m _) m,glow_add,ih,pow_succ]

variable {p : Nat.Primes}

private lemma reads {H : Hecke K} (fit : χ.Fits H p) (k : ℕ+) :
    H.echo (p,k) = χ.glyph (fr p ^ k.val) := by
  obtain ⟨g,off,h⟩ := fit
  let l (v : V K) := if v.f ∣ k.val then glow (χ.ping v) ^ (k.val / v.f) else 0
  change Paint.echo H.F.bad H.χ (p,k) = _
  rw [Paint.echo_apply,glyph]
  trans ∑ a, l (post p a)
  · rw [sum_post]
    apply Finset.sum_congr rfl
    intro v m
    rw [Paint.leaf_apply,Paint.val_atom,ite_eq_right (off v m),g.e v (mem_above.mp m),h v m]
    simp [l,mem_above.mp m]
  · apply Finset.sum_congr rfl
    intro a _
    dsimp only [l]
    refine if_ctx_congr (g.period a k.val).symm (fun fix ↦ ?_) (fun _ ↦ rfl)
    rw [χ.ping_eq g a rfl,← χ.powers (g.fixes a),← pow_mul,
      Nat.mul_div_cancel' ((g.period ..).mp fix)]

variable {G : Type} [Group G] (π : GQ →* G)

def Naps : Prop := ∀ g, π g = 1 → ∀ a, g ∈ χ.hush a

private lemma dry {H : Hecke K} (nap : χ.Naps π) (sun : sunny π p)
    (fit : χ.Fits H p) (away : Away (above K p) H.pad) :
    H.Dry p := by
  have hh := nap (fr p) sun
  obtain ⟨g,off,e⟩ := fit
  refine ⟨⟨fun a ↦ g.e _ (post_p ..),?_⟩,Finset.disjoint_right.mpr (fun v ↦ off v),away,?_⟩
  · intro a b eq
    obtain ⟨z,h⟩ := (g.fiber a b).mp eq
    exact (show fr p ^ z • a = a from a.den.zpow_mem (hh a).1 z).symm.trans h
  apply D.span_ind (motive := fun J ↦ H.χ J = 0) _ (by simp)
    (fun _ _ x y ↦ by rw [map_add,x,y,add_zero])
    (fun _ x ↦ by rw [map_neg,x,neg_zero])
  intro v m
  have mv : v ∈ above K p := by
    rw [← p_bad]
    exact of_not_not (fun n ↦ Finsupp.mem_support_iff.mp m (D.zero_off (p_nn p) n))
  obtain ⟨a,rfl⟩ := send (mem_above.mp mv)
  rw [e _ mv,χ.ping_eq g a rfl]
  exact ((χ.hush a).pow_mem (hh a) _).2

lemma certified [IsTotallyComplex K] (nap : χ.Naps π)
    {c : Census} (b : ∀ p r, c p r → χ.Blank ∧ mugshot π p r) :
    Certified (sunny π) c χ.glyph := by
  obtain ⟨H,z,fits⟩ := χ.find_fitting
  have e : deg K = 2 * slots K := by rw [Nat.mul_comm,slots_double]
  refine ⟨H.cond,⟨_,_,_,H.organic,fits.mono (fun _ f ↦ χ.reads f),
    by rw [χ.glyph_one,e]; simp,H.mirror,?_⟩,?_⟩
  · have aw : ∀ᶠ p in cofinite, Away (above K p) H.pad := by
      simp only [Away,mem_above]
      exact V.above_cofinite ((show ∀ᶠ v in cofinite, v ∉ H.pad.support from
        H.pad.support.finite_toSet.compl_mem_cofinite).mono (by simp))
    filter_upwards [fits,aw] with p f a sun ν ne
    have d := χ.dry π nap sun f a
    have m := (d.jacket ν ne).mirror
    rw [d.jacket_echo,d.jacket_cond,d.jacket_root _ _ _ e,e,pow_mul] at m
    simpa only [zpow_natCast] using m
  · intro p r u
    obtain ⟨blank,k⟩ := b p r u
    have per : χ.glyph = pass K := by
      funext g
      exact Finset.sum_congr rfl fun a _ ↦ if_ctx_congr
        (show g ∈ a.den ↔ g • a = a from Iff.rfl)
        (fun h ↦ by rw [blank _ _ h,glow_zero]) (fun _ ↦ rfl)
    rw [per,z blank,Hecke.cond,Hecke.F_zero,D.norm_zero,mul_one]
    exact bill_pass p (fun g h a ↦ (nap g h a).1) k
end Hum
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Fern -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

open NumberField North Filter Gal



namespace Facet

section
variable {G : Type} [Group G] [Fintype G] {π : GQ →* G}

private lemma chant_cert (lc : IsLocallyConstant π)
    (a : G) (dark : ∀ y, y⁻¹ * π conjInf * y ∉ Subgroup.zpowers a)
    (ν : song a) {c : Census}
    (want : ∀ p r, c p r → ν = 0 ∧ mugshot π p r) :
    Certified (sunny π) c (fun g ↦ Chant a ν (π g)) := by
  let H := Subgroup.zpowers a
  let batch (s : Finset G) : Scoreline := fun g ↦
    (∑ y ∈ s, ν.pulse glow (y⁻¹ * π g * y)) / orderOf a
  have each (x) : Certified (sunny π) c (batch (block π H x)) := by
    obtain ⟨K,f,n,a₀,h⟩ := room π lc H x
    have := h.night dark
    obtain ⟨χ,e⟩ := h.hum lc ν
    have fml : batch (block π H x) = χ.glyph := by
      funext g
      dsimp only [batch]
      rw [h.sum ν _ e,Nat.card_zpowers,nsmul_eq_mul,
        mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (orderOf_pos a).ne')]
      rfl
    rw [fml]
    apply χ.certified
    · intro g pg b
      obtain ⟨t,rfl⟩ := a₀.trans b
      rw [χ.hush_smul]
      have u : x⁻¹ * π (t⁻¹*g*t)*x = 1 := by simp [pg]
      have m := (h (t⁻¹*g*t)).mpr (by rw [u]; exact one_mem _)
      exact ⟨m,by rw [e _ m,u,ν.one]⟩
    · intro p r h
      refine ⟨fun b g m ↦ ?_,(want p r h).2⟩
      obtain ⟨t,n,eq⟩ := χ.across a₀ b m
      rw [← eq,e _ n,(want p r h).1]; rfl
  let B := block π H
  have mem (x y) : y ∈ B x ↔ Junior π H x y := by simp [B,block]
  have cell (x) : (Finset.univ.filter fun y ↦ B y = B x) = B x := by
    ext y
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    refine ⟨fun eq ↦ by rw [← eq,mem]; exact Junior.refl, fun m ↦ ?_⟩
    ext z
    rw [mem,mem]
    have r := (mem _ _).mp m
    exact ⟨r.trans,r.symm.trans⟩
  let part (s) := batch (Finset.univ.filter fun y ↦ B y = s)
  have eq : (fun g ↦ Chant a ν (π g)) = ∑ s ∈ Finset.univ.image B, part s := by
    funext g
    rw [Finset.sum_apply]
    unfold part batch Chant
    rw [← Finset.sum_div,Finset.sum_fiberwise_of_maps_to (fun _ m ↦ Finset.mem_image_of_mem _ m)]
  rw [eq]
  let C : AddSubmonoid Scoreline :=
    { carrier := {h | Certified (sunny π) c h}
      zero_mem' := Certified.zero
/- -/ add_mem' := Certified.add }
  apply C.sum_mem
  rintro s m
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp m
  unfold part; rw [cell]
  exact each x

end

variable (r : GRes trio)

private def face : GQ →* G := r.rho.toHomUnits

private lemma face_one (g) : face r g = 1 ↔ r.rho g = 1 :=
  ⟨fun h ↦ congrArg Units.val h, fun h ↦ Units.ext h⟩

private lemma face_det (g) : (face r g).val.det = cycl₁ trio g :=
  r.det g

private lemma lc : IsLocallyConstant (face r) := by
  have f := (IsLocallyConstant.iff_continuous _).mpr r.continuous
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun g ↦ ?_
  exact ((IsLocallyConstant.iff_eventually_eq _).mp f g).mono (fun _ h ↦ Units.ext h)

private lemma frost_dark {a} (h : Frost a) (y) :
    y⁻¹ * face r conjInf * y ∉ Subgroup.zpowers a := by
  intro m
  have sq : (y⁻¹ * face r conjInf * y)^2 = 1 := by
    have c : (face r conjInf)^2 = 1 := by rw [← map_pow,conjInf_sq,map_one]
    calc
      _ = y⁻¹ * (face r conjInf)^2 * y := by rw [pow_two,pow_two]; group
      _ = 1 := by rw [c,mul_one,inv_mul_cancel]
  have det : (y⁻¹ * face r conjInf * y).val.det = -1 := by
    simpa only [Units.val_mul, inv_inv,face_det,cycl₁_conjInf]
      using! Matrix.det_units_conj y⁻¹ (face r conjInf).val
  obtain ⟨i,hi,e⟩ := shortPow a m
  rw [← e] at sq det
  rw [h _ hi sq] at det
  exact (by decide : (1:k) ≠ -1) det

private def R := silk.comp (face r)
private def songline : Scoreline := fun g ↦ θ (face r g)

private lemma tuned : ∃ C, Tuned (clearDay r) (songline r) C := by
  let c : Census := fun _ _ ↦ False
  have ok (a) (h : Frost a) (ν : song a) :=
    chant_cert (c := c) (lc r) a (frost_dark r h) ν (fun _ _ ↦ False.elim)
  obtain ⟨ν,μ,e⟩ := chant_main
  obtain ⟨C,f,_⟩ := (ok _ frost_v ν).sub (ok _ frost_t μ)
  rw [show sunny (face r) = clearDay r by funext; exact propext (face_one ..)] at f
  exact ⟨C,by rw [show songline r = _ from ?_]; exact f; exact funext (fun _ ↦ (e _).symm)⟩

private lemma bill :
    Certified (sunny (face r)) (mugshot (face r)) (quartet (songline r)) := by
  have ok (a) (h : Frost a) :=
    chant_cert (c := mugshot (face r)) (lc r) a (frost_dark r h) 0 (fun _ _ m ↦ ⟨rfl,m⟩)
  have s := (ok _ frost_u).sub (ok _ frost_v)
  rw [show quartet (songline r) = _ from ?_]
  · exact ((ok _ frost_one).sub (ok _ frost_z)).sub (s.add s)
  · funext g
    unfold quartet songline
    rw [← chant_pair, two_mul]; rfl

private lemma tame_cost {C} (f : Tuned (clearDay r) (songline r) C)
    (p : Nat.Primes) (t : r.Tame p) :
    padicValRat p C ≤ 2 := by
  have ev := (continuous_loc p).continuousAt (x := 1) |>.eventually
    ((IsLocallyConstant.iff_eventually_eq _).mp (lc r) (loc p 1))
  obtain ⟨n,h,e⟩ := (gentle_tau p).hit ev
  have a : 0 < n := Nat.pos_of_ne_zero (fun hn ↦ h (hn.symm ▸ dvd_zero _))
  change face r (loc p ((tau p)^n)) = face r (loc p 1) at e
  rw [map_pow,map_pow,map_one,map_one] at e
  have k : mugshot (face r) p (charge p n) :=
    ⟨fun g m ↦ (face_one ..).mpr (t g m), n,a,h,e,rfl⟩
  have le : (padicValRat p C : ℝ) ≤ 2 := by
    rw [← f.billed p (bill r) k]
    exact charge_trace p a (R r) (by rw [R,MonoidHom.comp_apply,← map_pow,e,map_one])
  exact_mod_cast le

private lemma ur_cost {C} (f : Tuned (clearDay r) (songline r) C)
    (p : Nat.Primes) (u : r.Ur p) :
    padicValRat p C = 0 := by
  have k : mugshot (face r) p (charge p 1) :=
    ⟨fun g m ↦ (face_one ..).mpr (u g (wild_le_inertia p m)),
      1,one_pos,fun h ↦ p.prop.ne_one (Nat.eq_one_of_dvd_one h),by
        rw [pow_one,face_one]; exact u _ (tau_mem p), rfl⟩
  simpa [charge_one] using (f.billed p (bill r) k).symm

theorem fern (ad : r.Adequate) : Nonempty (Frond r) := by
  obtain ⟨C,f⟩ := tuned r
  have cost := fun p ↦ And.intro (fun h ↦ (ur_cost r f p h).le) (tame_cost r f p)
  obtain ⟨E,n,ε,o,h,a,m,t⟩ := f
  have z : 2 = (2 : ℂ)*n := by rw [← a,songline,map_one,θ_one]
  obtain rfl : n = 1 := Int.cast_injective (α := ℂ) (by rw [Int.cast_one]; linear_combination -z/2)
  refine ⟨⟨satin.comp (face r), ?_, ?_, fun g ↦ satin_red (face r g),R r,
    ⟨ad,?_,?_,fun g ↦ silk_unitary (face r g)⟩,fun g ↦ satin_agrees (face r g),
    E,o,h,C,ε,m,t,fun p _ ↦ cost p⟩⟩
  · intro; rw [MonoidHom.comp_apply,satin_det,face_det]
  · intro; rw [MonoidHom.comp_apply,← map_one satin,satin_inj.eq_iff,face_one]
  · intro; rw [R,MonoidHom.comp_apply,← map_one silk,silk_inj.eq_iff,face_one]
  · intro; rw [R,MonoidHom.comp_apply,silk_det,face_det]
end Facet
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Shine -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical


open Complex Filter Topology Metric Set

private def cap (M : ℝ) (g : ℂ → ℂ) := ∀ z : ℂ, ‖z‖ = 16 → ‖g z‖ ≤ Real.exp M
variable {M : ℝ} {f g : ℂ → ℂ}

private lemma soft (h : cap M g) (d : Differentiable ℂ g) {z : ℂ}
    (hz : ‖z‖ < 16) : ‖g z‖ ≤ Real.exp M := by
  apply norm_le_of_forall_mem_frontier_norm_le isBounded_ball d.diffContOnCl _
    (subset_closure (mem_ball_zero_iff.mpr hz))
  rw [frontier_ball _ (by norm_num)]
  exact fun _ e ↦ h _ (mem_sphere_zero_iff_norm.mp e)

private lemma shine (d : Differentiable ℂ g) (cg : cap M g) (cfg : cap M (f * g))
    (lo : Real.exp (-M) ≤ ‖g 0‖) :
    ∃ b : ℂ → ℂ, Differentiable ℂ b ∧ cap M b ∧ cap M (f*b) ∧
      Real.exp (-M) ≤ ‖b 0‖ ∧ ∀ z ∈ ball 0 4, b z ≠ 0 := by
  by_contra nope
  have it (n : ℕ) : ∃ b : ℂ → ℂ, Differentiable ℂ b ∧ cap M b ∧ cap M (f*b) ∧
      2 ^ n * Real.exp (-M) ≤ ‖b 0‖ := by
    induction n with
    | zero => exact ⟨g,d,cg,cfg,by simpa using lo⟩
    | succ n ih =>
      obtain ⟨b,p,c,e,l⟩ := ih
      have hh : ¬ ∀ z ∈ ball 0 4, b z ≠ 0 := fun h ↦ nope ⟨b,p,c,e,
        (le_mul_of_one_le_left (Real.exp_pos _).le (one_le_pow₀ (by norm_num))).trans l,h⟩
      simp only [not_forall,mem_ball_zero_iff,not_not,ne_eq] at hh
      obtain ⟨z,hz,eq⟩ := hh
      let k x := 8 * dslope b z x
      have en (x) : ‖x-z‖ * ‖k x‖ = 8 * ‖b x‖ := by
        rw [← norm_mul,show (x-z)*k x = 8 * ((x-z) • dslope b z x) by
          rw [smul_eq_mul,mul_left_comm _ (8:ℂ)],
          sub_smul_dslope,eq,sub_zero,norm_mul]; norm_num
      have boundary (x) (hx : ‖x‖ = 16) : ‖k x‖ ≤ ‖b x‖ := by
        have : 8 ≤ ‖x-z‖ := by linarith [norm_sub_norm_le x z]
        nlinarith [en x,norm_nonneg (k x)]
      refine ⟨k,(differentiable_const _).mul (differentiableOn_univ.mp
        ((differentiableOn_dslope univ_mem).mpr p.differentiableOn)),
        fun x hx ↦ (boundary x hx).trans (c x hx),fun x hx ↦ le_trans ?_ (e x hx),?_⟩
      · rw [Pi.mul_apply,Pi.mul_apply,norm_mul,norm_mul (f x)]
        exact mul_le_mul_of_nonneg_left (boundary x hx) (norm_nonneg _)
      · have en0 := en 0
        rw [zero_sub,norm_neg] at en0
        rw [pow_succ]
        linarith [mul_le_mul_of_nonneg_right hz.le (norm_nonneg (k 0))]
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (Real.exp M / Real.exp (-M))
    (by norm_num : (1:ℝ) < 2)
  obtain ⟨b,p,c,_,l⟩ := it n
  exact hn.not_ge ((le_div_iff₀ (Real.exp_pos _)).mpr (l.trans (soft c p (by simp))))


private lemma radiance (df : Differentiable ℂ f) (dg : Differentiable ℂ g) (hm : 0 < M)
    (cg : cap M g) (cfg : cap M (f * g)) (lo : Real.exp (-M) ≤ ‖g 0‖)
    {z : ℂ} (hz : ‖z‖ ≤ 2) : ‖f z‖ ≤ Real.exp (6*M) := by
  obtain ⟨b,d,c,e,l,ne⟩ := shine dg cg cfg lo
  have dd : DifferentiableOn ℂ (logDeriv b) (ball 0 4) :=
    d.deriv.differentiableOn.div d.differentiableOn ne
  obtain ⟨L,h0,dL⟩ := dd.isExactOn_ball.with_val_at 0 0
  have ddL : DifferentiableOn ℂ L (ball 0 4) :=
    fun w hw ↦ (dL w hw).differentiableAt.differentiableWithinAt
  have cd (w) (hw : w ∈ ball 0 4) : HasDerivAt (fun x ↦ exp (L x) / b x) 0 w := by
    refine ((dL w hw).cexp.div (d w).hasDerivAt (ne w hw)).congr_deriv ?_
    rw [logDeriv_apply,mul_assoc,div_mul_cancel₀ _ (ne w hw),sub_self,zero_div]
  have zero : (0:ℂ) ∈ ball 0 4 := mem_ball_self (by norm_num)
  have lower (w) (hw : w ∈ ball 0 4) : Real.exp ((L w).re - M) ≤ ‖b w‖ := by
    have eq := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected
      (fun x hx ↦ (cd x hx).differentiableAt.differentiableWithinAt) (fun x hx ↦ (cd x hx).deriv)
      hw zero
    rw [h0,exp_zero,div_eq_div_iff (ne w hw) (ne _ zero),one_mul] at eq
    rw [sub_eq_add_neg,Real.exp_add,← eq,norm_mul,norm_exp]
    gcongr
  have re : MapsTo L (ball 0 4) {x|x.re ≤ 2*M} := by
    intro w hw
    change _ ≤ 2*M
    linarith [Real.exp_le_exp.mp ((lower w hw).trans (soft c d
      ((mem_ball_zero_iff.mp hw).trans (by norm_num))))]
  have hz' : z ∈ ball 0 4 := mem_ball_zero_iff.mpr (by linarith)
  have bound : ‖L z‖ ≤ 4*M := by
    refine (borelCaratheodory_zero (by positivity) ddL re (by norm_num) hz' h0).trans ?_
    rw [div_le_iff₀ (by linarith)]
    linarith [mul_le_mul_of_nonneg_left hz hm.le]
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr (ne z hz'))
  rw [← norm_mul]
  exact (soft e (df.mul d) (z := z) (by linarith)).trans (le_trans
    (by rw [← Real.exp_add,Real.exp_le_exp]; linarith [abs_le.mp (abs_re_le_norm (L z)) |>.1])
    (mul_le_mul_of_nonneg_left (lower z hz') (Real.exp_pos _).le))

lemma glows (df : Differentiable ℂ f) (dg : Differentiable ℂ g)
    (hf : Rises (f * g)) (hg : Rises g) (ag : Anchor g) :
    ∃ C : ℝ, ∀ s : ℂ, s.re ∈ Icc (-(1/2)) (3/2) →
      ‖f s‖ ≤ Real.exp (C*(1+|s.im|)) := by
  obtain ⟨B,hB,b⟩ := hf.pos (-20) 20
  obtain ⟨D,hD,d⟩ := hg.pos (-20) 20
  obtain ⟨A,a⟩ := ag
  let K := B+D+|A|
  have k : 0 < K := by unfold K; positivity
  have BK : B ≤ K := by unfold K; linarith [abs_nonneg A]
  have DK : D ≤ K := by unfold K; linarith [abs_nonneg A]
  have AK : -A ≤ K := by unfold K; linarith [neg_le_abs A]
  refine ⟨6*K*20,?_⟩
  rintro s ⟨sl,sr⟩
  let w : ℂ := ⟨3/2,s.im⟩
  have wr : w.re = 3/2 := rfl
  have wn : ‖w‖ ≤ 3/2 + |s.im| := by
    exact (norm_le_abs_re_add_abs_im w).trans (by rw [wr,abs_of_pos (by norm_num)])
  let M := K * (20 * (1+|s.im|))
  have showCap {B : ℝ} {h : ℂ → ℂ} (ble : B ≤ K)
      (bound : ∀ z : ℂ, -20 ≤ z.re → z.re ≤ 20 → ‖h z‖ ≤ ramp B z) :
      cap M (fun z ↦ h (w+z)) := by
    intro z hz
    obtain ⟨l,r⟩ := abs_le.mp (abs_re_le_norm z)
    refine (bound _ (by rw [add_re,wr]; linarith) (by rw [add_re,wr]; linarith)).trans
      ((ramp_le ble _).trans (Real.exp_le_exp.mpr ?_))
    exact mul_le_mul_of_nonneg_left (by linarith [abs_nonneg s.im,norm_add_le w z]) k.le
  have shift : Differentiable ℂ (fun z ↦ w+z) := by fun_prop
  rw [show 6*K*20*(1+|s.im|) = 6*M by unfold M; ring,
    show f s = f (w+(s-w)) by congr 1; ring]
  refine radiance (f := fun z ↦ f (w+z)) (df.comp shift) (dg.comp shift)
    (by unfold M; positivity) (showCap DK d) (showCap BK b) ?_ ?_
  · rw [Function.comp_apply,add_zero]
    refine le_trans (Real.exp_le_exp.mpr (neg_le.mp ?_)) (a w wr)
    rw [← neg_mul]
    exact (mul_le_mul_of_nonneg_right AK (by positivity)).trans
      (mul_le_mul_of_nonneg_left (by linarith [abs_nonneg s.im]) k.le)
  · apply (norm_le_abs_re_add_abs_im _).trans
    rw [sub_re,wr,abs_of_nonpos (sub_nonpos.mpr sr),sub_im,show w.im = s.im from rfl,sub_self,abs_zero]
    linarith


open MeasureTheory

def rail (x y : ℝ) := (x:ℂ) + y * I
@[simp] lemma rail_re (x y) : (rail x y).re = x := by simp [rail]
@[simp] lemma rail_im (x y) : (rail x y).im = y := by simp [rail]
lemma rail_cont (x) : Continuous (rail x) := by unfold rail; fun_prop

variable {a b : ℝ}

private lemma drift (df : Differentiable ℂ f)
    (ia : Integrable (fun y ↦ f (rail a y))) (ib : Integrable (fun y ↦ f (rail b y)))
    (lim : ∀ u : ℝ → ℝ, Tendsto (fun t ↦ |u t|) atTop atTop →
      Tendsto (fun t ↦ ∫ x in a..b, f (rail x (u t))) atTop (𝓝 0)) :
    (∫ y, f (rail b y)) = ∫ y, f (rail a y) := by
  have L := ((lim _ (tendsto_abs_atBot_atTop.comp tendsto_neg_atTop_atBot)).sub
    (lim id tendsto_abs_atTop_atTop)).add
      ((intervalIntegral_tendsto_integral ib tendsto_neg_atTop_atBot tendsto_id).const_smul I)
  rw [sub_self,zero_add] at L
  apply smul_right_injective ℂ I_ne_zero
  exact tendsto_nhds_unique (L.congr (fun t ↦ sub_eq_zero.mp
    (integral_boundary_rect_eq_zero_of_differentiableOn f ⟨a,-t⟩ ⟨b,t⟩ df.differentiableOn)))
    ((intervalIntegral_tendsto_integral ia tendsto_neg_atTop_atBot tendsto_id).const_smul I)

lemma slide (ab : a ≤ b) (df : Differentiable ℂ f)
    (ia : Integrable (fun y ↦ f (rail a y))) (ib : Integrable (fun y ↦ f (rail b y)))
    {C D : ℝ} (bound : ∀ z : ℂ, z.re ∈ Icc a b → ‖f z‖ ≤ Real.exp (D+C*|z.im|)) :
    (∫ y, f (rail b y)) = ∫ y, f (rail a y) := by
  let k (d : ℝ) (z : ℂ) := exp (d*((z-a)*(z-b))) * f z
  have dk (d) : Differentiable ℂ (k d) :=
    ((differentiable_const _).mul ((differentiable_id.sub (differentiable_const _)).mul (differentiable_id.sub (differentiable_const _)))).cexp.mul df
  have me (d x) : AEStronglyMeasurable (fun y ↦ k d (rail x y)) volume :=
    ((dk d).continuous.comp (rail_cont _)).aestronglyMeasurable
  have bk {d} (hd : 0 < d) {x} (hx : x ∈ Icc a b) (y) :
      ‖k d (rail x y)‖ ≤ Real.exp (-d*y^2)*‖f (rail x y)‖ := by
    unfold k; rw [norm_mul,norm_exp]
    gcongr
    simp
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hd.le (mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr hx.1) (sub_nonpos.mpr hx.2))]
  have dom {d} (hd : 0 < d) {x} (hx : x ∈ Icc a b) (y) :
      ‖k d (rail x y)‖ ≤ ‖f (rail x y)‖ :=
    (bk hd hx y).trans (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd.le) (sq_nonneg _))))
  have lim {x} (hx : x ∈ Icc a b) (ix : Integrable (fun y ↦ f (rail x y))) :
      Tendsto (fun d ↦ ∫ y, k d (rail x y)) (𝓝[>] 0) (𝓝 (∫ y, f (rail x y))) := by
    refine tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall (me · x))
      (mem_of_superset self_mem_nhdsWithin (fun d hd ↦ ae_of_all _ (dom hd hx))) ix.norm
        (ae_of_all _ (fun y ↦ ?_))
    have ct : Continuous (fun d ↦ k d (rail x y)) :=
      (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).mul continuous_const
    simpa [ContinuousWithinAt,k] using ct.continuousWithinAt (s := Ioi 0) (x := 0)
  have la : a ∈ Icc a b := ⟨le_rfl,ab⟩
  have rb : b ∈ Icc a b := ⟨ab,le_rfl⟩
  refine tendsto_nhds_unique ((lim rb ib).congr' ?_) (lim la ia)
  filter_upwards [self_mem_nhdsWithin] with d (hd : 0 < d)
  refine drift (dk d) (ia.mono (me _ _) (ae_of_all _ (dom hd la)))
    (ib.mono (me _ _) (ae_of_all _ (dom hd rb))) (fun u hu ↦ ?_)
  have g : Tendsto (fun t ↦ D - |u t|) atTop atBot := tendsto_atBot.2 fun p ↦
    (hu.eventually (eventually_ge_atTop (D-p))).mono (fun _ h ↦ sub_le_comm.mp h)
  have h := (Real.tendsto_exp_atBot.comp g).mul_const |b-a|
  rw [zero_mul] at h
  refine squeeze_zero_norm' ?_ h
  filter_upwards [hu.eventually (eventually_ge_atTop ((C+1)/d))] with t ht
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  rw [uIoc_of_le ab]
  intro x hx
  have hx' : x ∈ Icc a b := Ioc_subset_Icc_self hx
  refine (bk hd hx' _).trans ((mul_le_mul_of_nonneg_left (bound _ (by rw [rail_re]; exact hx'))
    (Real.exp_pos _).le).trans ?_)
  rw [← Real.exp_add,rail_im,Function.comp_apply,Real.exp_le_exp,← sq_abs]
  linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hd).mp ht) (abs_nonneg (u t))]


open scoped Real

private lemma fall {s : ℂ} (hs : s.re = 3/2) :
    ‖Gamma s‖ ≤ 8 * Real.exp (-|s.im|) := by
  have a : ‖s-1‖ ≤ 2 * Real.exp (|s.im|/2) := by
    apply (norm_le_abs_re_add_abs_im _).trans
    rw [sub_re,sub_im,one_re,one_im,sub_zero,hs,abs_of_pos (by norm_num)]
    linarith [Real.add_one_le_exp (|s.im|/2)]
  have c : Real.exp (3*|s.im|)/2 ≤ Real.cosh (π*s.im) := by
    rw [← Real.cosh_abs,abs_mul,abs_of_pos Real.pi_pos,Real.cosh_eq]
    gcongr
    exact ((Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right Real.pi_gt_three.le (abs_nonneg _))).trans
      (le_add_of_nonneg_right (Real.exp_pos _).le))
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),gamma_line hs,← mul_div_assoc,
    div_le_iff₀ (Real.cosh_pos _)]
  calc
    _ ≤ (2 * Real.exp (|s.im| / 2))^2 * 4 := by gcongr; exact Real.pi_lt_four.le
    _ ≤ (8 * Real.exp (-|s.im|))^2 * (Real.exp (3*|s.im|)/2) := by
      rw [mul_pow,sq (Real.exp _),← Real.exp_add,add_halves,mul_pow,sq (Real.exp _),
        ← Real.exp_add,← mul_div_assoc,mul_assoc ((8:ℝ)^2),← Real.exp_add]
      rw [show -|s.im| + -|s.im| + 3 * |s.im| = |s.im| by ring]
      linarith [Real.exp_pos |s.im|]
    _ ≤ _ := by gcongr

lemma falls (E : Echo) (N : ℚ) :
    Integrable (fun y ↦ completed E 1 N (rail (3/2) y)) := by
  have ct : Continuous (fun y ↦ completed E 1 N (rail (3/2) y)) := continuous_iff_continuousAt.mpr
    (fun _ ↦ (diff_completed _ _ _ (by rw [rail_re]; norm_num)).continuousAt.comp
      (rail_cont _).continuousAt)
  have u : Integrable (fun y : ℝ ↦ Real.exp (-|y|)) := by
    rw [← integrableOn_univ,← show Iic (0:ℝ) ∪ Ioi 0 = univ from Iic_union_Ioi]
    exact ((integrableOn_exp_Iic 0).congr_fun
      (fun y h ↦ by rw [abs_of_nonpos h,neg_neg]) measurableSet_Iic).union
      ((integrableOn_exp_neg_Ioi 0).congr_fun (fun y h ↦ by rw [abs_of_pos h]) measurableSet_Ioi)
  obtain ⟨c,hc,b⟩ := (-E).L_lower (by norm_num : (1:ℝ) < 3/2)
  refine ((((u.const_mul 8).const_mul (Real.exp (3/2*(-Real.log (2*π))))).const_mul
      (Real.exp (3/2*(Real.log N/2)))).mul_const c⁻¹).mono' ct.aestronglyMeasurable
      (ae_of_all _ (fun y ↦ ?_))
  rw [completed,scale,zpow_one,diskGamma,norm_mul,norm_mul,norm_mul,norm_wave,norm_wave,rail_re]
  gcongr
  · simpa using fall (rail_re (3/2) y)
  · rw [le_inv_comm₀ (norm_pos_iff.mpr (E.L_ne _)) hc,← norm_inv,
      ← Echo.L_neg _ (by rw [rail_re]; norm_num)]
    exact b _ (rail_re _ _).ge
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Shunt -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical


open Complex MeasureTheory Filter Topology Set
open scoped ComplexConjugate

variable {E : Echo} {N : ℚ} {μ : ℂ} {A B : ℂ → ℂ}

private lemma join (h : Reflect E 1 N μ A B)
    (reg : ∀ s : ℂ, 1/2 ≤ s.re → Regular A B s) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ F * B = A := by
  have loc (s : ℂ) : ∃ f, DifferentiableAt ℂ f s ∧
      ∀ᶠ z in 𝓝[≠] s, A z = f z * B z := by
    rcases le_total (1/2) s.re with r|l
    · obtain ⟨f,d,e⟩ := reg s r
      exact ⟨_,d.differentiableAt,e.filter_mono nhdsWithin_le_nhds⟩
    obtain ⟨f,d,e⟩ := reg (1-conj s) (by simp; linarith)
    refine ⟨fun z ↦ μ * flip f z,differentiableAt_const _ |>.mul ?_,?_⟩
    · have d' := (d.differentiableAt.comp (conj s)
        ((differentiableAt_const (1:ℂ)).sub differentiableAt_id)).conj_conj
      rw [RCLike.conj_conj] at d'
      exact d'
    · have ct : Continuous (fun z : ℂ ↦ 1 - conj z) := by fun_prop
      filter_upwards [ct.continuousWithinAt.eventually e,h.flip_ne s] with z eq ne
      apply mul_right_cancel₀ ne
      have flipEq : flip A z = flip f z * flip B z := by
        rw [flip,eq,map_mul]; rfl
      rw [h.fe,flipEq]
      ring
  choose f d e using loc
  have eq (s) : A s = f s s * B s := tendsto_nhds_unique
    ((h.da.continuous.continuousWithinAt).tendsto.congr' (e s))
    ((d s).continuousAt.continuousWithinAt.tendsto.mul h.db.continuous.continuousWithinAt)
  refine ⟨fun z ↦ f z z,fun s ↦ (d s).congr_of_eventuallyEq
    (eventuallyEq_nhds_of_eventuallyEq_nhdsNE ?_ rfl),funext fun s ↦ (eq s).symm⟩
  filter_upwards [entire_ne h.db (h.ne 2 (by norm_num)) s,e s] with z ne p
  exact mul_right_cancel₀ ne ((eq z).symm.trans p)

def dial (E : Echo) (N : ℚ) : ℝ → ℂ :=
  mellinInv (3/2) (completed E 1 N)

def Shunt (E : Echo) (N : ℚ) (μ : ℂ) : Prop :=
  ∀ t, 0 < t → dial E N t = μ / t * dial E.bar N t⁻¹

lemma wave_log {t : ℝ} (h : 0 < t) (z : ℂ) : wave (Real.log t) z = (t:ℂ) ^ z := by
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr h.ne'),wave,ofReal_log h.le,mul_comm]

open scoped Real in
private lemma dial_eq (E : Echo) (N : ℚ) {t} (h : 0 < t) :
    dial E N t = (1 / (2 * π)) •
      ∫ y, wave (-Real.log t) (rail (3/2) y) * completed E 1 N (rail (3/2) y) := by
  rw [dial,mellinInv]
  have e (z) : wave (-Real.log t) z = (t:ℂ) ^ (-z) := by
    rw [← wave_log h,wave,wave,ofReal_neg,mul_neg,neg_mul]
  simp_rw [e]; rfl

private lemma sw_step2 {F : ℂ → ℂ} (d : Differentiable ℂ F) (r a : ℝ)
    (i : Integrable (fun y ↦ F (rail a y))) :
    Integrable (fun y ↦ wave r (rail a y) * F (rail a y)) := by
  have dd : Differentiable ℂ (fun z ↦ wave r z * F z) := (diff_wave _).mul d
  exact (i.norm.const_mul (Real.exp (a * r))).mono'
    (dd.continuous.comp (rail_cont a)).aestronglyMeasurable
    (ae_of_all _ fun y ↦ by rw [norm_mul, norm_wave, rail_re])

private lemma sw_bound {F : ℂ → ℂ} {C : ℝ}
    (bound : ∀ z : ℂ, z.re ∈ Icc (-(1/2)) (3/2) → ‖F z‖ ≤ Real.exp (C*(1+|z.im|)))
    (r : ℝ) (z : ℂ) (hz : z.re ∈ Icc (-(1/2)) (3/2)) :
    ‖wave r z * F z‖ ≤ Real.exp ((2 * |r| + C) + C * |z.im|) := by
  rw [norm_mul, norm_wave]
  have b : z.re * r ≤ 2 * |r| := (le_abs_self _).trans (by
    rw [abs_mul]
    gcongr
    obtain ⟨l,u⟩ := hz
    exact abs_le.mpr ⟨by linarith, by linarith⟩)
  exact (mul_le_mul_of_nonneg_left (bound z hz) (Real.exp_pos _).le).trans
    (by rw [← Real.exp_add, Real.exp_le_exp]; linarith)

private lemma sw_step3_gen {F : ℂ → ℂ} {a b C D : ℝ} (ab : a ≤ b) (d : Differentiable ℂ F) (r : ℝ)
    (ia : Integrable (fun y ↦ F (rail a y))) (ib : Integrable (fun y ↦ F (rail b y)))
    (hb : ∀ z : ℂ, z.re ∈ Icc a b → ‖wave r z * F z‖ ≤ Real.exp (D + C * |z.im|)) :
    (∫ y, wave r (rail b y) * F (rail b y)) =
      ∫ y, wave r (rail a y) * F (rail a y) :=
  slide (a := a) (b := b) (f := fun z ↦ wave r z * F z) ab ((diff_wave r).mul d)
    (sw_step2 d r a ia) (sw_step2 d r b ib) hb

private lemma slide_wave {F : ℂ → ℂ} (d : Differentiable ℂ F)
    (ia : Integrable (fun y ↦ F (rail (-(1/2)) y))) (ib : Integrable (fun y ↦ F (rail (3/2) y)))
    {C : ℝ} (bound : ∀ z : ℂ, z.re ∈ Icc (-(1/2)) (3/2) → ‖F z‖ ≤ Real.exp (C*(1+|z.im|)))
    (r : ℝ) :
    (∫ y, wave r (rail (3/2) y) * F (rail (3/2) y)) =
      ∫ y, wave r (rail (-(1/2)) (-y)) * F (rail (-(1/2)) (-y)) :=
  (sw_step3_gen (by norm_num) d r ia ib (sw_bound bound r)).trans
    (integral_neg_eq_self (fun y ↦ wave r (rail (-(1/2)) y) * F (rail (-(1/2)) y)) volume).symm

lemma Reflect.shunt (h : Reflect E 1 N μ A B)
    (reg : ∀ s : ℂ, 1/2 ≤ s.re → Regular A B s) : Shunt E N μ := by
  obtain ⟨F,d,eq⟩ := join h reg
  obtain ⟨C,b⟩ := glows d h.db (eq.symm ▸ h.upperA) h.upperB h.anchorB
  have right (z) (hz : 1 < z.re) : F z = completed E 1 N z :=
    mul_right_cancel₀ (h.ne z hz) ((congrFun eq z).trans (h.eq z hz))
  have rb (y) := right (rail (3/2) y) (by rw [rail_re]; norm_num)
  have fe (z) : F z = μ * flip F z := by
    simpa [flip] using h.transfer d (differentiable_const (1:ℂ))
      (fun z hz ↦ by rw [mul_one,right z hz]) z
  have left (y) : F (rail (-(1/2)) y) = μ * completed E.bar 1 N (rail (3/2) (-y)) := by
    rw [fe,flip,
      show 1 - conj (rail (-(1/2)) y) = conj (rail (3/2) (-y)) by apply Complex.ext <;> norm_num,
      right _ (by simp; norm_num)]
    simp [completed,scale_conj,diskGamma_conj,Echo.L_bar]
  have ia : Integrable (fun y ↦ F (rail (-(1/2)) y)) := by
    simp_rw [left]
    exact (falls _ _).comp_neg.const_mul _
  have ib : Integrable (fun y ↦ F (rail (3/2) y)) := by
    simp_rw [rb]
    exact falls _ _
  intro t ht
  rw [dial_eq _ _ ht,dial_eq _ _ (inv_pos.mpr ht),mul_smul_comm,← integral_const_mul]
  simp_rw [← rb]
  rw [slide_wave d ia ib b]
  congr 1
  refine integral_congr_ae (ae_of_all _ (fun y ↦ ?_))
  have w : wave (-Real.log t) (rail (-(1/2)) (-y)) =
      (t:ℂ)⁻¹ * wave (-Real.log t⁻¹) (rail (3/2) y) := by
    have e : exp (Real.log t) = (t:ℂ) := by rw [← ofReal_exp,Real.exp_log ht]
    rw [show rail (-(1/2)) (-y) = 1 - rail (3/2) y by apply Complex.ext <;> norm_num,
      wave,wave,Real.log_inv,neg_neg,ofReal_neg,mul_neg,sub_mul,one_mul,neg_sub,
      exp_sub,e,div_eq_inv_mul]
  dsimp only
  rw [left,neg_neg,w]
  ring

lemma Mirror.shunt [Might] (h : Mirror E 1 N μ) {r R} (tiara : Tiara r R)
    {m : ℕ} [NeZero m] {ν : DirichletCharacter ℂ m}
    (nice : E ∈ Echo.organic) (plays : Plays E R ν) : Shunt E N μ := by
  obtain ⟨A,B,j⟩ := h
  exact j.shunt (Might.extend tiara (NeZero.pos _) nice plays j)
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Spray -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical


open UpperHalfPlane hiding I
open Complex MeasureTheory Filter Topology Set
open Quasi
open scoped Real Manifold

namespace Echo
variable (E : Echo)


private lemma dir {s : ℂ} (h : 1 < s.re) :
    HasSum (fun n ↦ E.coeff n / (n:ℂ)^s) (E.L s) :=
  (E.lSeries h).congr_fun fun n ↦ by
    rw [LSeries.term_def₀ E.coeff_zero,cpow_neg,div_eq_mul_inv]

private lemma major {s : ℂ} (h : 1 < s.re) :
    Summable (fun n ↦ ‖E.coeff n‖ / (n:ℝ)^s.re) :=
  (E.dir h).summable.norm.congr fun n ↦ by
    rw [norm_div,norm_natCast_cpow_of_re_ne_zero _ (one_pos.trans h).ne']

lemma provide : ∃ f, Shows 1 (PowerSeries.mk E.coeff) f ∧ Moderate f := by
  have h : Summable (fun n ↦ ‖E.coeff n‖ / (n:ℝ)^2) := by
    simpa using E.major (s := 2) (by norm_num)
  obtain ⟨k,b⟩ := pow_unbounded_of_one_lt (∑' n, ‖E.coeff n‖ / (n:ℝ)^2)
    (by norm_num : (1:ℝ) < 2)
  refine Moderate.expansion _ (k+2) (fun n ↦ ?_)
  rw [PowerSeries.coeff_mk]
  rcases n.eq_zero_or_pos with rfl|hn
  · rw [coeff_zero,norm_zero]; positivity
  exact ((div_le_iff₀ (by positivity)).mp ((h.le_tsum n (by intros; positivity)).trans b.le)).trans
    (by rw [pow_add]; gcongr <;> simp)

def spray := E.provide.choose

lemma shows : Shows 1 (PowerSeries.mk E.coeff) E.spray := E.provide.choose_spec.1
lemma moderate : Moderate E.spray := E.provide.choose_spec.2
lemma holo : MDiff E.spray := E.shows.holomorphic one_pos

open Function.Periodic in
lemma spray_sum (z : ℍ) :
    HasSum (fun n ↦ E.coeff n * qParam 1 z ^ n) (E.spray z) :=
  (E.shows z).congr_fun fun _ ↦ by rw [PowerSeries.coeff_mk]

end Echo

def nozzle (y : ℝ) := ofComplex (y * I)

lemma nozzle_val {y : ℝ} (hy : 0 < y) : (nozzle y : ℂ) = y * I := by
  let z : ℍ := ⟨y * I,by simpa using hy⟩
  exact congrArg (fun z : ℍ ↦ (z:ℂ)) (ofComplex_apply z)

lemma nozzle_cont {y : ℝ} (hy : 0 < y) : ContinuousAt nozzle y := by
  have c : Continuous (fun y : ℝ ↦ (y:ℂ) * I) := by fun_prop
  exact (mdifferentiableAt_ofComplex (by simpa using hy)).continuousAt.comp c.continuousAt

variable (E : Echo) {N : ℚ} {s : ℂ}
open Function.Periodic

private def scaleOut (E : Echo) (t : ℝ) := E.spray (nozzle (t/(2*π)))

private lemma scaleOut_mellin (h : 1 < s.re) :
    mellin (scaleOut E) s = Gamma s * E.L s := by
  have pos (n : ℕ) : E.coeff n = 0 ∨ 0 < (n:ℝ) :=
    n.eq_zero_or_pos.imp (by rintro rfl; simp) (by exact_mod_cast id)
  have terms (t) (ht : t ∈ Ioi 0) :
      HasSum (fun n ↦ E.coeff n * Real.exp (-(n:ℝ)*t)) (scaleOut E t) := by
    refine (E.spray_sum _).congr_fun (fun n ↦ ?_)
    change 0 < t at ht
    rw [qParam,nozzle_val (by positivity),← exp_nat_mul,ofReal_exp]
    push_cast
    congr 2
    have : (π:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp
    simp
  exact (hasSum_mellin pos (one_pos.trans h) terms (E.major h)).unique
    (((E.dir h).mul_left _).congr_fun fun n ↦ by rw [ofReal_natCast,mul_div_assoc])

private lemma nozzle_mellin (hn : 0 < N) (h : 1 < s.re) :
    mellin (fun t ↦ E.spray (nozzle (t / √(N:ℝ)))) s = completed E 1 N s := by
  have n : 0 < (N:ℝ) := by positivity
  have pos : 0 < 2*π/√(N:ℝ) := by positivity
  have pw : ((2*π/√(N:ℝ) : ℝ):ℂ) ^ (-s) =
      scale N s * wave (-Real.log (2*π)) s := by
    rw [← wave_log pos,Real.log_div (by positivity) (by positivity),
      Real.log_sqrt n.le,scale,← wave_add,wave,wave]
    push_cast; congr 1; ring
  rw [show (fun t ↦ E.spray (nozzle (t / √(N:ℝ)))) =
      (fun t ↦ scaleOut E (2*π/√(N:ℝ)*t)) by
        unfold scaleOut; ext; congr 2; field_simp,
    mellin_comp_mul_left _ _ pos,scaleOut_mellin E h,smul_eq_mul,pw,completed,zpow_one,diskGamma]
  ring

lemma dial_spray (hn : 0 < N) {t} (ht : 0 < t) :
    dial E N t = E.spray (nozzle (t/√(N:ℝ))) := by
  let f (x) := E.spray (nozzle (x/√(N:ℝ)))
  have e (y) : mellin f (rail (3/2) y) = completed E 1 N (rail (3/2) y) :=
    nozzle_mellin _ hn (by rw [rail_re]; norm_num)
  calc
    _ = mellinInv (3/2) (mellin f) t := by
      unfold rail at e
      simp only [dial,mellinInv,e]
    _ = _ := by
      refine mellinInv_mellin_eq _ f ht ?_ ?_ ?_
      · by_contra ng
        have z : mellin f (↑(3/2:ℝ)) = 0 := integral_undef ng
        unfold f at z
        rw [nozzle_mellin _ hn (by norm_num)] at z
        exact completed_ne _ _ _ (by norm_num) z
      · exact (falls E N).congr (ae_of_all _ (fun y ↦ (e y).symm))
      · exact E.holo.continuous.continuousAt.comp
          ((nozzle_cont (by positivity)).comp (continuousAt_id.div_const _))

lemma nozzle_ext {f g : ℍ → ℂ} (d : MDiff f) (d' : MDiff g)
    (e : ∀ y, 0 < y → f (nozzle y) = g (nozzle y)) : f = g := by
  apply sub_eq_zero.mp (eq_zero_of_frequently (d.sub d') (τ := nozzle 1) ?_)
  intro h
  rw [eventually_nhdsWithin_iff] at h
  obtain ⟨y,m,hy⟩ := (((nozzle_cont (y := 1) one_pos).continuousWithinAt
    (s := Ioi 1)).eventually h |>.and self_mem_nhdsWithin).exists
  change 1 < y at hy
  have p := one_pos.trans hy
  refine m (fun h ↦ hy.ne' ?_) (sub_eq_zero.mpr (e y p))
  have hh := congrArg (fun z : ℍ ↦ Complex.im z) (show nozzle y = nozzle 1 from h)
  simpa only [nozzle_val p,nozzle_val one_pos,mul_I_im,ofReal_re] using hh

lemma Shunt.invert {E : Echo} {μ} (hn : 0 < N) (h : Shunt E N μ)
    (y : ℝ) (hy : 0 < y) :
    E.spray (nozzle (1 / (N*y))) = μ * √(N:ℝ) * y * E.bar.spray (nozzle y) := by
  have n : 0 < (N:ℝ) := by positivity
  have p : 0 < (√(N:ℝ)*y)⁻¹ := by positivity
  have d := h _ p
  rw [dial_spray _ hn p,dial_spray _ hn (inv_pos.mpr p),inv_inv,
    mul_div_cancel_left₀ _ (by positivity),
    show (√(N:ℝ)*y)⁻¹ / √(N:ℝ) = 1 / (N*y) by field_simp; rw [Real.sq_sqrt n.le],
    ofReal_inv,ofReal_mul,div_inv_eq_mul,← mul_assoc μ] at d
  exact d

open MatrixGroups CongruenceSubgroup ModularForm


lemma Echo.send (L : ℕ) [NeZero L]
    (slash : ∀ γ : SL(2,ℤ), γ ∈ Gamma1 L → E.spray ∣[(1:ℤ)] γ = E.spray) :
    ∃ f : ModularForm (Gamma1 L) 1, ⇑f = E.spray ∧ ∀ n, (qExpansion 1 f).coeff n = E.coeff n := by
  have le : Γ(L) ≤ Gamma1 L := by intro; simp only [Gamma_mem,Gamma1_mem]; tauto
  obtain ⟨G,g⟩ := mem_hol.mp (E.moderate.hol_of_slash E.shows (NeZero.pos L)
    (w := 1) (fun γ e ↦ slash γ (le e)))
  let F : ModularForm (Gamma1 L) 1 := {
    toFun := E.spray
    slash_action_eq' := by rintro _ ⟨γ,e,rfl⟩; exact slash γ e
    holo' := E.holo
    bdd_at_cusps' := by
      intro c hc
      rw [E.shows.unique g]
      apply ModularFormClass.bdd_at_cusps
      rwa [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc ⊢ }
  refine ⟨F,rfl,fun n ↦ ?_⟩
  rw [(shows_qExpansion F one_pos (by simp)).series_unique E.shows one_pos,
    PowerSeries.coeff_mk]
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Pivot -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

open UpperHalfPlane hiding I
open OAI.NumberTheory.Transcendence.MixedTate.Modular ModularForm SlashAction
open scoped MatrixGroups ComplexConjugate


open Matrix Complex
open scoped Real Manifold


def pivot (C : ℚ) (p : ℕ) : G := gl !![0, -(p:ℚ)⁻¹; C*p, 0]

variable {C : ℚ} {p : ℕ}

lemma val_pivot (c : 0 < C) (h : 0 < p) :
    (pivot C p).val = !![0, -(p:ℚ)⁻¹; C*p, 0] :=
  gl_val (by simp [h.ne',c.ne'])

lemma pos_pivot (c : 0 < C) (h : 0 < p) :
    0 < (pivot C p).det.val := by simp [val_pivot c h]; positivity

def hookK (C : ℚ) (μ : ℂ) := -I * μ / √(C:ℝ)

namespace Shunt
variable {E : Echo} {μ : ℂ}

lemma hook (s : Shunt E C μ) (c : 0 < C) :
    E.spray ∣[(1:ℤ)] pivot C 1 = hookK C μ • E.bar.spray := by
  have d := pos_pivot c one_pos
  refine nozzle_ext (E.holo.slash _ _) (E.bar.holo.const_smul _) (fun y hy ↦ ?_)
  rw [rat_slash_apply d,sub_self,zpow_zero,mul_one,show (-(1:ℤ)) = Int.negSucc 0 from rfl,zpow_negSucc,pow_one,
    Pi.smul_apply,smul_eq_mul]
  have den : denom (toReal (pivot C 1)) (nozzle y) = C * (y*I) := by
    rw [denom_toReal,val_pivot c one_pos,nozzle_val hy]
    simp
  have c' : 0 < (C:ℝ) := by positivity
  have cn : (C:ℂ) ≠ 0 := by exact_mod_cast c.ne'
  have yn : (y:ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
  have eq : toReal (pivot C 1) • nozzle y = nozzle (1/(C*y)) := by
    apply UpperHalfPlane.ext
    rw [coe_smul_of_det_pos (toReal_pos d),den,num_toReal,val_pivot c one_pos,
      nozzle_val hy,nozzle_val (by positivity)]
    simp
    field_simp
    simp
  rw [eq,s.invert c _ hy,den,hookK]
  have rt : (√(C:ℝ) : ℂ)^2 = (C:ℂ) := by exact_mod_cast Real.sq_sqrt c'.le
  have rn : (√(C:ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  field_simp
  rw [rt,I_sq]; ring

lemma twirl (c : 0 < C) (h : 0 < p)
    (s : Shunt E (C*p^2) μ) :
    E.spray ∣[(1:ℤ)] pivot C p = hookK C μ • E.bar.spray := by
  have cp : 0 < C*p^2 := by positivity
  have pn : (p:ℚ) ≠ 0 := by positivity
  have q : (p:ℚ)⁻¹ ≠ 0 := inv_ne_zero pn
  rw [show pivot C p = pivot (C*p^2) 1 * Zmat (p:ℚ)⁻¹ by
      apply Units.ext
      rw [Units.val_mul,val_pivot c h,val_pivot cp one_pos,val_Z q,mul_fin_two]
      apply congr_two <;> simp
      field_simp,
    slash_mul,slash_Z q,s.hook cp,smul_smul,
    show (1:ℤ)-2 = Int.negSucc 0 from rfl,zpow_negSucc,pow_one, Rat.cast_inv, Rat.cast_natCast, inv_inv]
  congr 1
  rw [hookK,hookK,Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast,
    Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity),
    ofReal_mul,ofReal_natCast,← div_div,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr h.ne')]

lemma resize (s : Shunt E C μ) (c : 0 < C) (h : 0 < p)
    (i j : ℕ) (ij : i*j = p^2) :
    (E.spray ∣[(1:ℤ)] Vmat i) ∣[(1:ℤ)] pivot C p =
      ((p:ℂ) / i * hookK C μ) • E.bar.spray ∣[(1:ℤ)] Vmat j := by
  obtain ⟨a,b⟩ : 0 < i ∧ 0 < j := by
    have : i*j ≠ 0 := by rw [ij]; positivity
    exact ⟨Nat.pos_of_ne_zero (left_ne_zero_of_mul this),Nat.pos_of_ne_zero (right_ne_zero_of_mul this)⟩
  have prod : (i:ℚ)*j = (p:ℚ)^2 := by exact_mod_cast ij
  have nz : (p:ℚ) ≠ 0 := by positivity
  have q : (i:ℚ)/p ≠ 0 := by positivity
  rw [← slash_mul,
    show Vmat i * pivot C p = pivot C 1 * Vmat j * Zmat ((i:ℚ)/p) by
      apply Units.ext
      rw [Units.val_mul,val_V a,val_pivot c h,mul_fin_two,
        Units.val_mul,val_Z q,Units.val_mul,val_V b,val_pivot c one_pos,mul_fin_two,mul_fin_two]
      apply congr_two <;> simp [div_eq_mul_inv]
      field_simp
      rw [← prod]; ring,
    slash_mul,slash_Z q,slash_mul,s.hook c,rat_smul_slash (pos_V b),smul_smul,
    show (1:ℤ)-2 = Int.negSucc 0 from rfl,zpow_negSucc,pow_one,Rat.cast_div,
    Rat.cast_natCast,Rat.cast_natCast,inv_div]

end Shunt

lemma V_one : Vmat 1 = 1 := by
  apply Units.ext; rw [val_V one_pos,Units.val_one,one_fin_two]; norm_num

lemma pivotal (c : 0 < C) (h : 0 < p) (γ : SL(2,ℤ)) (y : ℤ)
    (bot : γ 1 1 = p) (left : (γ 1 0 : ℚ) = C * y) :
    Umat (γ 0 1 / (p:ℚ)) * pivot C p =
      qsl γ * pivot C 1 * Umat (y/(p:ℚ)) := by
  have d := γ.prop
  rw [det_fin_two,bot] at d
  have t : (γ 0 0 : ℚ) * p - γ 0 1 * (C*y) = 1 := by rw [← left]; exact_mod_cast d
  have pn : (p:ℚ) ≠ 0 := by positivity
  apply Units.ext
  rw [Units.val_mul,val_U,val_pivot c h,mul_fin_two,Units.val_mul,
    Units.val_mul,val_U,val_qsl,val_pivot c one_pos,mul_fin_two,mul_fin_two,bot,left]
  apply congr_two <;> simp <;> field_simp
  · linear_combination t
  · ring

lemma slash_sub (f g : ℍ → ℂ) (A : G) :
    (f-g) ∣[(1:ℤ)] A = f ∣[(1:ℤ)] A - g ∣[(1:ℤ)] A := by
  rw [sub_eq_add_neg,sub_eq_add_neg,add_slash,neg_slash]

lemma gap_formula (c : 0 < C) (h : 0 < p) (γ : SL(2,ℤ)) (y : ℤ) (bot : γ 1 1 = p)
    (left : (γ 1 0 : ℚ) = C * y) (f : ℍ → ℂ) (z : ℂ) :
    (f ∣[(1:ℤ)] Umat (γ 0 1 / (p:ℚ))) ∣[(1:ℤ)] pivot C p -
      z • (f ∣[(1:ℤ)] pivot C 1) ∣[(1:ℤ)] Umat (y/(p:ℚ)) =
    ((f ∣[(1:ℤ)] γ - z • f) ∣[(1:ℤ)] pivot C 1) ∣[(1:ℤ)] Umat (y/(p:ℚ)) := by
  rw [← slash_mul,pivotal c h γ y bot left,slash_mul,slash_mul,slash_qsl,
    slash_sub,slash_sub,rat_smul_slash (pos_pivot c one_pos),rat_smul_slash (pos_U _)]

lemma trans_same (f : ℍ → ℂ) (m : ℚ) (period : ∀ k : ℤ, f ∣[(1:ℤ)] Umat (k*m) = f)
    (h : 0 < p) (a b : ℤ) (e : (a : ZMod p) = b) :
    f ∣[(1:ℤ)] Umat (a*m/p) = f ∣[(1:ℤ)] Umat (b*m/p) := by
  obtain ⟨k,t⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (a-b) p).mp
    (by rw [Int.cast_sub,e,sub_self])
  rw [show a*m/p = k*m + b*m/p by
    have u : (a:ℚ) = p*k+b := by exact_mod_cast sub_eq_iff_eq_add.mp t
    rw [u]; field_simp, U_add,slash_mul,period]

lemma sumUnits [Fact p.Prime] {M : Type*} [AddCommMonoid M] (f : ZMod p → M) :
    ∑ i, f i = (∑ i : (ZMod p)ˣ, f i) + f 0 := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ 0)]
  congr 1
  symm
  refine Finset.sum_bij (fun i _ ↦ i.val)
    (fun i _ ↦ Finset.mem_erase.mpr ⟨i.ne_zero,Finset.mem_univ _⟩)
    (fun _ _ _ _ ↦ Units.ext) (fun x hx ↦
      ⟨Units.mk0 x (Finset.mem_erase.mp hx).1,Finset.mem_univ _,rfl⟩) (fun _ _ ↦ rfl)

lemma vanish_step (f : ℍ → ℂ) (m : ℚ) (period : ∀ k : ℤ, f ∣[(1:ℤ)] Umat (k*m) = f)
    [Fact p.Prime] (z : (∑ i : (ZMod p)ˣ, f ∣[(1:ℤ)] Umat ((i : ZMod p).val * m / p)) = 0) :
    f = 0 := by
  let t (i : ZMod p) := Umat (i.val*m/p)
  have s : (∑ i, f ∣[(1:ℤ)] t i) = f := by
    rw [sumUnits]
    unfold t
    rw [z,ZMod.val_zero,Nat.cast_zero,zero_mul,zero_div,U_zero,slash_one,zero_add]
  have eq (j : ZMod p) : f ∣[(1:ℤ)] t j = f := by
    conv_lhs => rw [← s,sum_slash]
    refine Eq.trans (Fintype.sum_equiv (Equiv.addRight j) _ _ (fun i ↦ ?_)) s
    rw [← slash_mul]; unfold t
    rw [← U_add,← add_div,← add_mul]
    simpa using trans_same f m period (NeZero.pos p)
      ((i.val : ℤ) + j.val) (i+j).val (by simp)
  change ∑ i : (ZMod p)ˣ, f ∣[(1:ℤ)] t i = 0 at z
  simp_rw [eq] at z
  rw [Finset.sum_const,Finset.card_univ,smul_eq_zero] at z
  exact z.resolve_left (NeZero.ne _)
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Poem -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

open UpperHalfPlane hiding I
open OAI.NumberTheory.Transcendence.MixedTate.Modular ModularForm SlashAction
open scoped MatrixGroups ComplexConjugate


open Complex Function.Periodic
open scoped Real

namespace Echo
variable (E : Echo)

lemma bar_coeff (n : ℕ) : E.bar.coeff n = conj (E.coeff n) := by
  simp [coeff,conj_tsum,wordWt,logWt]

lemma spray_score : Classic.Score E.spray E.coeff := E.spray_sum

private lemma shifts (x : ℚ) : Classic.Score (E.spray ∣[(1:ℤ)] Umat x)
    (fun n ↦ E.coeff n * exp (2*π*I*x)^n) := by
  rw [show E.spray ∣[(1:ℤ)] Umat x = E.spray ∣[(2:ℤ)] Umat x by
    ext; rw [slash_U,slash_U]]
  exact E.spray_score.shift x

lemma period (a : ℤ) : E.spray ∣[(1:ℤ)] Umat a = E.spray := by
  have s := E.shifts a
  simp [mul_comm _ (a:ℂ)] at s
  exact s.unique_form E.spray_score

variable {p : ℕ} [Fact p.Prime]

def verse (x : ZMod p) := E.spray ∣[(1:ℤ)] Umat (x.val/p)

lemma verse_int (x : ℤ) : E.verse (x : ZMod p) = E.spray ∣[(1:ℤ)] Umat (x/p) := by
  unfold verse
  simpa using trans_same E.spray 1 (by simpa using E.period)
    (NeZero.pos p) (x : ZMod p).val x (by simp)

lemma verse_score (x : ZMod p) : Classic.Score (E.verse x)
    (fun n ↦ E.coeff n * ZMod.stdAddChar ((n:ZMod p)*x)) := by
  unfold verse
  convert E.shifts _ using 1
  ext n
  rw [show (n:ZMod p)*x = n • ((x.val : ℤ) : ZMod p) by simp,
    AddChar.map_nsmul_eq_pow,ZMod.stdAddChar_coe,mul_div_assoc,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast,Int.cast_natCast]

private lemma size_score {d : ℕ} (h : 0 < d) :
    Classic.Score (E.spray ∣[(1:ℤ)] Vmat d) (pushCoeff d E.coeff) := by
  have inj : Function.Injective (d * ·) := fun _ _ ↦ Nat.eq_of_mul_eq_mul_left h
  intro z
  rw [slash_V h,sub_self,zpow_zero,mul_one,← inj.hasSum_iff]
  · refine (E.spray_sum _).congr_fun (fun n ↦ ?_)
    rw [Function.comp_apply,push_mul h,pow_mul,qParam,qParam,smul_V h,← exp_nat_mul]
    congr 3
    ring
  intro n hn
  have : ¬ d ∣ n := fun ⟨_,e⟩ ↦ hn ⟨_,e.symm⟩
  simp [pushCoeff,this]

def Refrain (p : ℕ) (a o : ℂ) :=
  ∀ n, E.coeff (p*n) = a*E.coeff n - o*pushCoeff p E.coeff n

omit [Fact p.Prime] in
lemma bar_refrain {a o} (h : E.Refrain p a o) :
    E.bar.Refrain p (conj a) (conj o) := by
  intro n
  rw [bar_coeff,h,bar_coeff,map_sub,map_mul,map_mul,pushCoeff,pushCoeff]
  split <;> simp [bar_coeff]

lemma poem {a o} (h : E.Refrain p a o) :
    (∑ x : (ZMod p)ˣ, E.verse x.val) =
      ((p:ℂ)*a) • E.spray ∣[(1:ℤ)] Vmat p -
      ((p:ℂ)*o) • E.spray ∣[(1:ℤ)] Vmat (p^2) - E.spray := by
  rw [eq_sub_iff_add_eq]
  have zero : E.verse (0 : ZMod p) = E.spray := by simp [verse,U_zero,slash_one]
  conv_lhs => rhs; rw [← zero]
  rw [← sumUnits]
  have hp : 0 < p := NeZero.pos _
  refine (Classic.Score.sum E.verse_score _).unique_form ?_
  convert ((E.size_score hp).smul _).sub ((E.size_score (pow_pos hp 2)).smul _) using 1
  ext n
  rw [Finset.sum_apply]
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_comm (n : ZMod p),← Finset.mul_sum]
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar _),ZMod.card]
  simp only [ZMod.natCast_eq_zero_iff]
  split
  next pn =>
    obtain ⟨n,rfl⟩ := pn
    have sqp : pushCoeff (p^2) E.coeff (p*n) = pushCoeff p E.coeff n := by
      simp only [pushCoeff,sq,mul_dvd_mul_iff_left hp.ne',Nat.mul_div_mul_left _ _ hp]
    rw [sqp,push_mul hp,h]
    ring
  next nd =>
    have : ¬ p^2 ∣ n := fun d ↦ nd (dvd_trans (dvd_pow_self _ (by decide)) d)
    simp [pushCoeff,this,nd]

def space (C : ℚ) (μ o : ℂ) (x y : ZMod p) :=
  (E.verse x) ∣[(1:ℤ)] pivot C p - (hookK C μ * o) • E.bar.verse y

variable {C : ℚ} {μ o : ℂ}

lemma space_sum (c : 0 < C) (s : Shunt E C μ) (un : o * conj o = 1)
    {a} (h : E.Refrain p a o) (unit : a = o * conj a)
    (u v : Equiv.Perm (ZMod p)ˣ) :
    (∑ i, E.space C μ o (u i).val (v i).val) = 0 := by
  have pu : 0 < p := NeZero.pos _
  have pos := pos_pivot c pu
  have b := s.resize c pu 1 (p^2) (one_mul _)
  rw [V_one,slash_one] at b
  unfold space
  rw [Finset.sum_sub_distrib,← sum_slash,← Finset.smul_sum,
    Equiv.sum_comp u (fun i ↦ E.verse i.val),Equiv.sum_comp v (fun i ↦ E.bar.verse i.val),
    E.poem h,E.bar.poem (E.bar_refrain h),
    slash_sub,slash_sub,rat_smul_slash pos,rat_smul_slash pos,
    s.resize c pu p p (sq _).symm,s.resize c pu (p^2) 1 (mul_one _),b,V_one,slash_one]
  ext z
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,Nat.cast_one,Nat.cast_pow]
  have pn : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr pu.ne'
  field_simp
  suffices _ by exact mul_eq_zero_of_right _ this
  linear_combination (p:ℂ) * (E.bar.spray ∣[(1:ℤ)] Vmat p) z * unit +
    (p:ℂ) * (E.bar.spray ∣[(1:ℤ)] Vmat (p^2)) z * un

lemma space_formula (c : 0 < C) (s : Shunt E C μ)
    (γ : SL(2,ℤ)) (y : ℤ) (bot : γ 1 1 = p) (left : (γ 1 0 : ℚ) = C * y) :
    E.space C μ o (γ 0 1 : ZMod p) y =
      ((E.spray ∣[(1:ℤ)] γ - o • E.spray) ∣[(1:ℤ)] pivot C 1) ∣[(1:ℤ)] Umat (y/(p:ℚ)) := by
  rw [space,verse_int,verse_int,← gap_formula c (NeZero.pos _) γ y bot left,
    s.hook c,rat_smul_slash (pos_U _),smul_smul,mul_comm o]
end Echo
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Parcel -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

open UpperHalfPlane hiding I
open OAI.NumberTheory.Transcendence.MixedTate.Modular ModularForm SlashAction
open scoped MatrixGroups ComplexConjugate



namespace Echo
variable {p : Nat.Primes} (E : Echo)

private lemma detect (v : (ZMod p)ˣ → ℍ → ℂ)
    (h : ∀ χ : DirichletCharacter ℂ p, (∑ x, χ x.val • v x) = 0) (y) :
    v y = 0 := by
  have e : (∑ χ : DirichletCharacter ℂ p, χ y.val⁻¹ • ∑ x, χ x.val • v x) = 0 := by
    exact Finset.sum_eq_zero fun _ _ ↦ by rw [h,smul_zero]
  simp_rw [Finset.smul_sum,smul_smul] at e
  rw [Finset.sum_comm] at e
  simp_rw [← Finset.sum_smul,DirichletCharacter.sum_char_inv_mul_char_eq ℂ y.isUnit] at e
  have t : (p.val.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr p.prop.pos).ne'
  rw [Finset.sum_eq_single_of_mem y (Finset.mem_univ _),ite_eq_left rfl] at e
  · exact (smul_eq_zero.mp e).resolve_left t
  · intro x _ ne
    rw [ite_eq_right (fun g ↦ ne (Units.ext g.symm)),zero_smul]

private lemma bar_twist (χ : DirichletCharacter ℂ p) :
    twist (scarf χ⁻¹) E.bar = (twist (scarf χ) E).bar := by
  have f (x) : χ⁻¹ x = conj (χ x) := by
    rcases eq_or_ne x 0 with rfl|ne
    · rw [MulChar.map_nonunit χ⁻¹ not_isUnit_zero,MulChar.map_nonunit χ not_isUnit_zero,map_zero]
    have n := (char_spark χ (isUnit_iff_ne_zero.mpr ne)).norm
    rw [MulChar.inv_apply']
    apply mul_left_cancel₀ ((isUnit_iff_ne_zero.mpr ne).map χ).ne_zero
    rw [← map_mul,mul_inv_cancel₀ ne,map_one,Complex.mul_conj,Complex.normSq_eq_norm_sq,n]
    simp
  apply Echo.ext; intro n
  rw [twist_apply,bar_apply,bar_apply,twist_apply,map_mul,scarf_apply,scarf_apply,f]

private lemma chorus {χ : DirichletCharacter ℂ p} (ne : χ ≠ 1) :
    (∑ x : (ZMod p)ˣ, χ x.val • E.verse x.val) =
      budSum χ • (twist (scarf χ⁻¹) E).spray := by
  rw [← show (∑ x : ZMod p, χ x • E.verse x) = ∑ x : (ZMod p)ˣ, χ x.val • E.verse x.val by
    rw [sumUnits,MulChar.map_nonunit χ not_isUnit_zero,zero_smul,add_zero]]
  refine (Classic.Score.sum (fun x ↦ (E.verse_score x).smul _) _).unique_form ?_
  convert ((twist (scarf χ⁻¹) E).spray_score).smul _ using 1
  ext n
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply,smul_eq_mul, mul_left_comm _ (E.coeff n)]
  rw [← Finset.mul_sum,budSum_add ne,twist_coeff,scarf_apply]
  ring

variable {C : ℚ} {μ : ℂ}

private lemma chorus_pivot (c : 0 < C) {χ : DirichletCharacter ℂ p} (ne : χ ≠ 1)
    (hs : Shunt (twist (scarf χ) E) (C*p^2) (μ * χ (lacquer p C) * (budSum χ ^ 2 / p))) :
    (∑ x : (ZMod p)ˣ, χ⁻¹ x.val • (E.verse x.val) ∣[(1:ℤ)] pivot C p) =
      (hookK C μ * χ (-lacquer p C)) • ∑ y : (ZMod p)ˣ, χ y.val • E.bar.verse y.val := by
  have pos := pos_pivot c p.prop.pos
  simp_rw [← rat_smul_slash pos]
  rw [← sum_slash,E.chorus (inv_ne_one.mpr ne),inv_inv,rat_smul_slash pos,
    hs.twirl c p.prop.pos,E.bar.chorus ne,E.bar_twist,smul_smul,smul_smul]
  congr 1
  rw [show -lacquer p C = -1 * lacquer p C by ring, map_mul,hookK,hookK]
  have nz : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.prop.ne_zero
  linear_combination (norm := (field_simp; ring))
    (-Complex.I * μ / Real.sqrt C * χ (lacquer p C) * budSum χ / (p:ℂ)) * budSum_mul ne

def SumSpace (p : Nat.Primes) (C : ℚ) (μ o : ℂ) :=
  ∀ u v : Equiv.Perm (ZMod p)ˣ, (∑ i, E.space C μ o (u i).val (v i).val) = 0

lemma space_split (c : 0 < C) (sum : E.SumSpace p C μ 1)
    (hs : ∀ χ : DirichletCharacter ℂ p, χ ≠ 1 →
      Shunt (twist (scarf χ) E) (C*p^2) (μ * χ (lacquer p C) * (budSum χ ^ 2 / p)))
    (x y : ZMod p) (rel : x * (lacquer p C * y) = -1) :
    E.space C μ 1 x y = 0 := by
  have nz := neg_ne_zero.mpr (lacquer_ne (p := p) c.ne')
  let b := Units.mk0 _ nz
  let v : Equiv.Perm (ZMod p)ˣ := (Equiv.inv _).trans (Equiv.mulLeft b⁻¹)
  have prod (i : (ZMod p)ˣ) : -lacquer p C * (v i).val = i.val⁻¹ := by
    change b.val * (b⁻¹ * i⁻¹).val = _
    rw [← Units.val_mul,mul_inv_cancel_left,Units.val_inv_eq_inv_val]
  have xn : x ≠ 0 := left_ne_zero_of_mul (rel.symm ▸ neg_ne_zero.mpr one_ne_zero)
  let i := Units.mk0 x xn
  rw [show y = (v i).val by
    apply mul_left_cancel₀ nz
    rw [prod]
    exact eq_inv_of_mul_eq_one_right (by change x * _ = _; linear_combination -rel)]
  refine detect (fun j ↦ E.space C μ 1 j.val (v j).val) (fun χ ↦ ?_) i
  obtain ⟨χ,rfl⟩ : ∃ ψ : DirichletCharacter ℂ p, χ = ψ⁻¹ := ⟨_,(inv_inv _).symm⟩
  rcases eq_or_ne χ 1 with rfl|ne
  · simp_rw [inv_one,MulChar.one_apply_coe,one_smul]
    exact sum (Equiv.refl _) v
  simp only [space,mul_one,smul_sub]
  rw [Finset.sum_sub_distrib,sub_eq_zero,E.chorus_pivot c ne (hs χ ne),
    ← Equiv.sum_comp v (fun y ↦ χ y.val • E.bar.verse y.val),Finset.smul_sum]
  refine Finset.sum_congr rfl (fun j _ ↦ ?_)
  rw [smul_smul,smul_smul,mul_assoc,← map_mul,prod,MulChar.inv_apply',mul_comm]
end Echo
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Thread -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

open UpperHalfPlane hiding I
open OAI.NumberTheory.Transcendence.MixedTate.Modular ModularForm SlashAction
open scoped MatrixGroups ComplexConjugate


open North Gal Auto Filter Topology Matrix CongruenceSubgroup

namespace Frond
variable {r : GRes trio} (w : Frond r)

def Law (p : Nat.Primes) : Prop :=
  ∀ γ ∈ Gamma0 w.lvl, γ 1 1 = p → w.E.spray ∣[(1:ℤ)] γ = ω p • w.E.spray

def Common (p : Nat.Primes) : Prop :=
  ∀ γ ∈ Gamma0 w.lvl, γ 1 1 = p → ∀ δ ∈ Gamma0 w.lvl, δ 1 1 = p →
    w.E.spray ∣[(1:ℤ)] γ = w.E.spray ∣[(1:ℤ)] δ


private lemma residue_of {c : ℤ} [NeZero c.natAbs] (g : GQ) (d : ℤ)
    (h : ∀ p : Nat.Primes, (c : ℤ_[p]) ∣ d - cycl p g) :
    (UnitHat.res c.natAbs (cyclHat g) : ZMod c.natAbs) = d := by
  choose y hy using h
  have e : (d : ZHat) - UnitHat.val (cyclHat g) = c * y := by
    ext1 p
    simp [hy p,cyclHat_apply]
  rw [UnitHat.val_res,eq_comm,← sub_eq_zero,← map_intCast (ZHat.res c.natAbs),
    ← map_sub,e,map_mul,map_intCast,
    (ZMod.intCast_zmod_eq_zero_iff_dvd c c.natAbs).mpr (by simp),zero_mul]

private lemma residue_frob {c : ℤ} [NeZero c.natAbs]
    (p : Nat.Primes) (gt : c.natAbs < p) (t : GQ) :
    (UnitHat.res c.natAbs (cyclHat (t * loc p (frob p) * t⁻¹)) : ZMod c.natAbs) = p := by
  rw [map_mul cyclHat,map_mul cyclHat,map_inv,mul_comm (cyclHat t),mul_inv_cancel_right,← Int.cast_natCast]
  apply residue_of
  intro q
  rcases eq_or_ne q p with rfl|ne
  · suffices IsUnit (c : ℤ_[q]) from this.dvd
    rw [← residue_ne_iff,map_intCast,ne_eq,ZMod.intCast_zmod_eq_zero_iff_dvd]
    intro dvd
    exact gt.not_ge (Nat.le_of_dvd (NeZero.pos _) (by simpa using Int.natAbs_dvd_natAbs.mpr dvd))
  rw [cycl_frob ne,Int.cast_natCast,sub_self]
  exact dvd_zero _

private lemma select [Chebot] {c : ℤ} [NeZero c.natAbs] (d : ℤ) (g : GQ)
    (cg : (UnitHat.res c.natAbs (cyclHat g) : ZMod c.natAbs) = d)
    (often : ∀ᶠ p : Nat.Primes in cofinite, (r.rho g = 1 → clearDay r p) → w.Law p) :
    ∃ p : Nat.Primes, c ∣ (p:ℤ)-d ∧ w.Law p := by
  obtain ⟨N,b⟩ := ((mem_cofinite.mp often).image (fun p : Nat.Primes ↦ (p:ℕ))).bddAbove
  have near : ∀ᶠ u in 𝓝 g,
      UnitHat.res c.natAbs (cyclHat u) = UnitHat.res c.natAbs (cyclHat g) ∧ r.rho u = r.rho g :=
    (((UnitHat.continuous_res _).comp continuous_cyclHat).continuousAt.eventually
      (show ∀ᶠ y in 𝓝 _, y = _ from (isOpen_discrete _).mem_nhds rfl)).and
        (r.continuous.continuousAt.eventually (show ∀ᶠ y in 𝓝 _, y = _ from (isOpen_discrete _).mem_nhds rfl))
  obtain ⟨p,h,t,e,a⟩ := Chebot.often g _ near (max c.natAbs N)
  obtain ⟨hc,hN⟩ := max_lt_iff.mp h
  refine ⟨p,?_,?_⟩
  · have : (c.natAbs:ℤ) ∣ (p:ℤ)-d := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_natCast,
        ← residue_frob p hc t,e,cg,sub_self]
    simpa using this
  · have imp : (r.rho g = 1 → clearDay r p) → w.Law p := by
      by_contra bad; exact hN.not_ge (b ⟨p,bad,rfl⟩)
    apply imp
    intro one
    rw [clearDay,show loc p (frob p) = t⁻¹ * (t * loc p (frob p) * t⁻¹) * t by group,
      map_mul,map_mul,a,one,mul_one,← map_mul,inv_mul_cancel,map_one]

private lemma triangular {γ : SL(2,ℤ)} (h : γ 1 0 = 0) :
    w.E.spray ∣[(1:ℤ)] γ = ω (γ 1 1) • w.E.spray := by
  have d := γ.prop
  rw [det_fin_two,h,mul_zero,sub_zero] at d
  have u : IsUnit (γ 1 1) := IsUnit.of_mul_eq_one_right _ d
  rw [← slash_qsl]
  rcases Int.isUnit_iff.mp u with t|t
  · rw [t,mul_one] at d
    rw [t,Int.cast_one,map_one,one_smul,
      show qsl γ = Umat (γ 0 1) by
        apply Units.ext
        rw [val_U,val_qsl,d,h,t]; simp,w.E.period]
  · have nz : (-1:ℚ) ≠ 0 := by norm_num
    have a : γ 0 0 = -1 := by rw [t] at d; linarith
    rw [t,Int.cast_neg,Int.cast_one,ω_neg,
      show qsl γ = Umat ((-(γ 0 1)):ℤ) * Zmat (-1) by
        apply Units.ext
        rw [Units.val_mul,val_U,val_Z nz,val_qsl,a,h,t,mul_fin_two]
        simp,
      slash_mul,w.E.period,slash_Z nz]
    norm_num

private lemma zero3 {γ : SL(2,ℤ)} (h : γ ∈ Gamma0 w.lvl) :
    (γ 1 0 : ZMod trio) = 0 :=
  Gamma0_mem.mp (gamma0_le w.lvl_dvd h)

private lemma reach {γ : SL(2,ℤ)} (h : γ ∈ Gamma0 w.lvl)
    (select : ∀ [NeZero (γ 1 0).natAbs], ∃ p : Nat.Primes,
      γ 1 0 ∣ (p:ℤ) - γ 1 1 ∧ w.Law p) :
    w.E.spray ∣[(1:ℤ)] γ = ω (γ 1 1) • w.E.spray := by
  rcases eq_or_ne (γ 1 0) 0 with z|z
  · exact w.triangular z
  have : NeZero (γ 1 0).natAbs := ⟨(Int.natAbs_pos.mpr z).ne'⟩
  obtain ⟨p,⟨k,e⟩,law⟩ := select
  have pe := sub_eq_iff_eq_add.mp e
  have d : (p:ZMod trio) = γ 1 1 := by
    rw [← Int.cast_natCast,pe,Int.cast_add,Int.cast_mul,w.zero3 h,zero_mul,zero_add]
  have mem : γ * ModularGroup.T ^ k ∈ Gamma0 w.lvl :=
    (Gamma0 _).mul_mem h (by rw [Gamma0_mem,ModularGroup.coe_T_zpow]; simp)
  conv_lhs =>
    rw [show γ = (γ * ModularGroup.T ^ k) * ModularGroup.T ^ (-k) by
      group]
  rw [slash_mul,law _ mem,SL_smul_slash,← slash_qsl,qsl_T_zpow,w.E.period,d]
  simp [ModularGroup.coe_T_zpow,Matrix.mul_apply,Fin.sum_univ_two,pe]

private lemma unit_bottom (γ : SL(2,ℤ)) (n : ℕ) (h : (γ 1 0 : ZMod n) = 0) :
    IsUnit (γ 1 1 : ZMod n) := by
  have d := γ.prop
  rw [det_fin_two] at d
  have a := congrArg (Int.cast (R := ZMod n)) d
  push_cast at a
  rw [h,mul_zero,sub_zero] at a
  exact IsUnit.of_mul_eq_one_right _ a

lemma doffs [Chebot] (all : ∀ᶠ p in cofinite, w.Law p) : Doffs w.E.spray w.lvl := by
  intro γ h
  apply w.reach h
  intro nz
  obtain ⟨u,e⟩ := unit_bottom γ (γ 1 0).natAbs
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by simp))
  obtain ⟨g,c⟩ := surjective_cyclHat_res u
  exact w.select _ g (by rw [show UnitHat.res _ (cyclHat g) = u from c,e])
    (all.mono (fun _ h _ ↦ h))

lemma common [Chebot]
    (all : ∀ᶠ q in cofinite, clearDay r q → w.Law q) {p} (ur : r.Ur p) :
    w.Common p := by
  intro γ hγ eγ δ hδ eδ
  let m := γ * δ⁻¹
  have det := δ.prop
  rw [det_fin_two,eδ] at det
  have c : m 1 0 = (γ 1 0 - δ 1 0) * p := by
    change ((γ : Matrix (Fin 2) (Fin 2) ℤ) * ((δ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) 1 0 = _
    simp [SpecialLinearGroup.coe_inv, Matrix.mul_apply, Fin.sum_univ_two, adjugate_fin_two, eδ, eγ]
    ring
  have d : m 1 1 = 1 + (γ 1 0 - δ 1 0) * (-δ 0 1) := by
    change ((γ : Matrix (Fin 2) (Fin 2) ℤ) * ((δ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) 1 1 = _
    simp [SpecialLinearGroup.coe_inv, Matrix.mul_apply, Fin.sum_univ_two, adjugate_fin_two, eγ]
    linear_combination det
  have d3 : (m 1 1 : ZMod trio) = 1 := by
    rw [d]
    simp [w.zero3 hγ,w.zero3 hδ]
  rw [show γ = m*δ from (inv_mul_cancel_right γ δ).symm,slash_mul,
    w.reach ((Gamma0 _).mul_mem hγ ((Gamma0 _).inv_mem hδ)),d3,map_one,one_smul]
  intro nz
  have u : IsUnit (m 1 1 : ℤ_[p]) := by
    rw [← residue_ne_iff,map_intCast]
    exact (unit_bottom m p (by rw [c]; simp)).ne_zero
  obtain ⟨g,hg,cy⟩ := cycl_onto_inertia p u.unit
  apply w.select _ (loc p g) _ (all.mono (fun q h k ↦ h (k (ur g hg))))
  apply residue_of
  intro q
  rcases eq_or_ne q p with rfl|ne
  · rw [cy,u.unit_spec,sub_self]
    exact dvd_zero _
  rw [cycl_unram ne hg,Units.val_one,d,c]
  push_cast
  rw [add_sub_cancel_left]
  exact mul_dvd_mul (dvd_refl _) (padic_isUnit_prime ne).dvd
end Frond
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Treillage -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

open UpperHalfPlane hiding I
open OAI.NumberTheory.Transcendence.MixedTate.Modular ModularForm SlashAction
open scoped MatrixGroups ComplexConjugate


open North Gal Filter Matrix CongruenceSubgroup

namespace Frond
variable {r : GRes trio} (w : Frond r)

private def stride : ℕ := 3 * w.C.den
private lemma lvl_step : (w.lvl:ℚ) = w.C * w.stride := by rw [w.lvl_rat]; simp [stride]

private lemma eventual_nz (n : ℕ) (h : 0 < n) :
    ∀ᶠ p : Nat.Primes in cofinite, (n : ZMod p) ≠ 0 :=
  (prime_gt n).mono (fun _ hp eq ↦ hp.not_ge (Nat.le_of_dvd h
    ((ZMod.natCast_eq_zero_iff ..).mp eq)))

private lemma stride_nz : ∀ᶠ p : Nat.Primes in cofinite, (w.stride : ZMod p) ≠ 0 :=
  eventual_nz _ (Nat.mul_pos (by decide) w.C.den_pos)

private lemma sums (s : Shunt w.E w.C w.ε) :
    ∀ᶠ p : Nat.Primes in cofinite, w.E.SumSpace p w.C w.ε (ω p) := by
  filter_upwards [w.solo,show ∀ᶠ p in cofinite, p ≠ trio by simp] with p song ne u v
  refine w.E.space_sum w.mirror.pos s ?_ song.2 song.1 u v
  have nz : (p : ZMod trio) ≠ 0 := fun e ↦ ne (Subtype.ext ((Nat.prime_dvd_prime_iff_eq
    trio.prop p.prop).mp ((ZMod.natCast_eq_zero_iff ..).mp e)).symm)
  rw [ω_apply,map_intCast]
  exact (sq _).symm.trans (ω_sq nz)

private lemma split [Might] (s : Shunt w.E w.C w.ε) :
    ∀ᶠ p in cofinite, clearDay r p → w.Law p := by
  filter_upwards [w.sums s,w.twirls,w.stride_nz,eventual_nz _ w.lvl_pos,
    show ∀ᶠ p in cofinite, p ≠ trio by simp] with p sums tw m d ne day γ h bot
  obtain ⟨j,left⟩ := gamma0_dvd h
  let y : ℤ := w.stride * j
  have gap := w.E.space_formula (o := ω p) w.mirror.pos s γ y bot
    (by rw [left]; unfold y; push_cast; rw [w.lvl_step,mul_assoc])
  apply sub_eq_zero.mp
  apply (slash_eq_zero_iff (1:ℤ) (pivot w.C 1) _).mp
  apply (slash_eq_zero_iff (1:ℤ) (Umat (y/(p:ℚ))) _).mp
  rw [← gap]
  rw [omega_day ne day] at sums ⊢
  apply w.E.space_split w.mirror.pos sums
  · intro χ hn
    have mirror := tw day χ hn
    rw [zpow_one,zpow_one] at mirror
    exact mirror.shunt w.tiara (organic_scarf χ w.organic) (w.plays_scarf χ)
  · have det := γ.prop
    rw [det_fin_two,bot,left] at det
    apply_fun (Int.cast (R := ZMod p)) at det
    push_cast at det
    unfold y
    rw [Int.cast_mul,Int.cast_natCast,← mul_assoc (lacquer p w.C),
      ← lacquer_nat m,← map_mul,← w.lvl_step,lacquer_nat d]
    rw [ZMod.natCast_self] at det
    linear_combination -det

private def gap (p : Nat.Primes) (γ : SL(2,ℤ)) :=
  (w.E.spray ∣[(1:ℤ)] γ - ω p • w.E.spray) ∣[(1:ℤ)] pivot w.C 1

variable {p : Nat.Primes}

private lemma pinhole (s : Shunt w.E w.C w.ε) (com : w.Common p)
    (γ : SL(2,ℤ)) (h : γ ∈ Gamma0 w.lvl) (bot : γ 1 1 = p)
    (x : ZMod p) (j : ℤ) (rel : x * (w.lvl * j) = -1) :
    w.gap p γ ∣[(1:ℤ)] Umat (j * w.stride / (p:ℚ)) =
      w.E.space w.C w.ε (ω p) x (w.stride * j) := by
  obtain ⟨x,rfl⟩ := ZMod.intCast_surjective x
  obtain ⟨a,ea⟩ : (p:ℤ) ∣ 1 + x * (w.lvl * j) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [rel,add_neg_cancel]
  let δ : SL(2,ℤ) := ⟨!![a,x; w.lvl*j,p], by
    rw [det_fin_two_of]
    linear_combination -ea⟩
  have mem : δ ∈ Gamma0 w.lvl := by
    apply Gamma0_mem.mpr
    change (((w.lvl : ℤ) * j : ℤ) : ZMod w.lvl) = 0
    push_cast
    simp
  have left : (δ 1 0 : ℚ) = w.C * ((w.stride*j : ℤ):ℚ) := by
    change ((w.lvl*j : ℤ):ℚ) = _
    push_cast; rw [w.lvl_step,mul_assoc]
  rw [gap,com γ h bot δ mem rfl,mul_comm (j:ℚ)]
  have eq := w.E.space_formula (o := ω p) w.mirror.pos s δ _ rfl left
  push_cast at eq
  exact eq.symm

private lemma law (s : Shunt w.E w.C w.ε) (com : w.Common p)
    (m : (w.stride : ZMod p) ≠ 0) (d : (w.lvl : ZMod p) ≠ 0)
    (sums : w.E.SumSpace p w.C w.ε (ω p)) : w.Law p := by
  let u : Equiv.Perm (ZMod p)ˣ :=
    (Equiv.mulLeft (-(Units.mk0 _ d))).trans (Equiv.inv _)
  let v : Equiv.Perm (ZMod p)ˣ := Equiv.mulLeft (Units.mk0 _ m)
  intro γ h bot
  have gapFix (i : (ZMod p)ˣ) (j : ℤ) (hj : (j:ZMod p) = i.val) :
      w.gap p γ ∣[(1:ℤ)] Umat (j * w.stride / (p:ℚ)) =
        w.E.space w.C w.ε (ω p) (u i).val (v i).val := by
    rw [w.pinhole s com γ h bot (u i).val j,hj]
    · rfl
    · rw [hj]
      change (((-(Units.mk0 _ d)) * i)⁻¹).val * _ = _
      rw [neg_mul,inv_neg,Units.val_neg,neg_mul]
      congr 1
      change ((_ * i)⁻¹).val * (Units.mk0 _ d * i).val = _
      rw [← Units.val_mul,inv_mul_cancel]
      rfl
  apply sub_eq_zero.mp
  apply (slash_eq_zero_iff (1:ℤ) (pivot w.C 1) _).mp
  change w.gap p γ = 0
  apply vanish_step (p := p) _ w.stride
  · intro k
    apply sub_eq_zero.mp
    apply (slash_eq_zero_iff (1:ℤ) (Umat ((1:ℤ) * w.stride / (p:ℚ))) _).mp
    rw [slash_sub,← slash_mul,← U_add,
      show k * w.stride + (1:ℤ) * w.stride / (p:ℚ) =
          (↑(k*p+1:ℤ)) * w.stride / (p:ℚ) by
        have : (p:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr p.prop.ne_zero
        push_cast; field_simp,
      gapFix 1 _ (by simp),gapFix 1 _ (by simp),sub_self]
  · rw [← sums u v]
    exact Finset.sum_congr rfl fun i _ ↦ by
      have e := gapFix i i.val.val (by simp)
      rwa [Int.cast_natCast] at e

open Topology

private lemma often_ur (r : GRes trio) : ∀ᶠ p in cofinite, r.Ur p := by
  have near : {x | r.rho x = 1} ∈ 𝓝 (1:GQ) :=
    r.continuous.continuousAt.eventually (show ∀ᶠ y in 𝓝 (r.rho 1), y = 1 from
      (isOpen_discrete _).mem_nhds (map_one r.rho))
  exact (eventual_inertia _ near).mono (fun p h g hg ↦ by
    change r.rho (loc p g) = _; simpa using h g hg 1)

theorem realizes [Might] [Chebot] : w.Realized := by
  have s := w.mirror.shunt w.tiara w.organic w.plays_none
  have doff : Doffs w.E.spray w.lvl := by
    apply w.doffs
    filter_upwards [w.sums s,w.stride_nz,eventual_nz _ w.lvl_pos,often_ur r]
      with p sums m d ur
    exact w.law s (w.common (w.split s) ur) m d sums
  have : NeZero w.lvl := ⟨w.lvl_pos.ne'⟩
  have inv (γ : SL(2,ℤ)) (h : γ ∈ Gamma1 w.lvl) :
      w.E.spray ∣[(1:ℤ)] γ = w.E.spray := by
    have g := gamma1_le w.lvl_dvd h
    rw [Gamma1_mem] at g
    rw [doff γ (by rw [Gamma0_mem]; rw [Gamma1_mem] at h; tauto),g.2.1,map_one,one_smul]
  obtain ⟨f,e,a⟩ := w.E.send w.lvl inv
  exact ⟨f,e.symm ▸ doff,a⟩
end Frond
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Seed.Bloom -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical


theorem octagon [Might] [Cottage] : Octagon := by
  have := swoop.2.2
  apply Frond.octagon_of
  intro r ad
  obtain ⟨w⟩ := Facet.fern r ad
  exact ⟨w,w.realizes⟩
end OAI.NumberTheory.RankCircuits.XL.Seed
end
end
end

