import Conjectures.Bsd.LfunctionRational.Part02
import Conjectures.Bsd.LfunctionRational.Part03
import Conjectures.Bsd.LfunctionRational.Part04
import Conjectures.Bsd.LfunctionRational.Part05
import Conjectures.Bsd.LfunctionRational.Part07
import Conjectures.Bsd.LfunctionRational.Part08
import Conjectures.Bsd.LfunctionRational.Part09
import Conjectures.Bsd.LfunctionRational.Part11
import Conjectures.Bsd.LfunctionRational.Part12
import Conjectures.Bsd.LfunctionRational.Part13
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Module.End
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.NumberTheory.ModularForms.Derivative
import Mathlib.NumberTheory.ModularForms.QExpansion
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-
Adapted from OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics.
-/

/- @MOD OAI.NumberTheory.RankCircuits.XL.Auto.Extend -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology

open scoped OnePoint

namespace Par

variable {W : Type*} [AddCommGroup W] {N : ℕ} {f : QG → W} (p : Par N f)
include p

lemma mono {M : ℕ} (le : GammaQ M ≤ GammaQ N) : Par M f where
  mul _ hx _ hy := p.mul _ (le hx) _ (le hy)
  vanishes _ hx := p.vanishes _ (le hx)

lemma eq_of_smul {γ δ : QG} (h : γ ∈ GammaQ N) (k : δ ∈ GammaQ N) (x : P)
    (e : γ • x = δ • x) : f γ = f δ := by
  have m := (GammaQ N).mul_mem ((GammaQ N).inv_mem h) k
  have z := p.vanishes _ m x (by rw [mul_smul, ← e, inv_smul_smul])
  simpa [z] using (p.mul _ h _ m).symm

lemma affine : ∃ u : P → W, ∀ γ ∈ GammaQ N, ∀ x, u (γ • x) = f γ + u x := by
  let r := Quotient.mk (MulAction.orbitRel (GammaQ N) P)
  have (x : P) : ∃ γ ∈ GammaQ N, γ • (r x).out = x := by
    obtain ⟨γ,e⟩ := Quotient.exact (r x).out_eq.symm
    exact ⟨_,γ.property,e⟩
  choose a m e using this
  refine ⟨fun x => f (a x), fun γ h x => ?_⟩
  have eq : r (γ • x) = r x := Quotient.sound ⟨⟨γ,h⟩,rfl⟩
  rw [← p.mul _ h _ (m x)]
  apply p.eq_of_smul (m _) ((GammaQ N).mul_mem h (m x)) (r (γ • x)).out
  rw [e,mul_smul,eq,e]

omit p in
lemma paths_fixed (u : P → W)
    (law : ∀ γ ∈ GammaQ N, ∀ x, u (γ • x) = f γ + u x)
    (γ : QG) (h : γ ∈ GammaQ N) :
    γ • Paths.of u = Paths.of u := by
  refine Paths.ext fun x y => ?_
  simp [Paths.shift_apply, law _ ((GammaQ N).inv_mem h)]

lemma paths : ∃ F : Paths W,
    (∀ γ ∈ GammaQ N, γ • F = F) ∧ (∀ γ ∈ GammaQ N, f γ = F.loop γ) := by
  obtain ⟨u,law⟩ := p.affine
  exact ⟨_,paths_fixed u law,fun γ h => by simp [Paths.loop,law γ h]⟩

lemma extend (ok : P → Prop) (u : P → W)
    (inv : ∀ γ ∈ GammaQ N, ∀ x, ok (γ • x) ↔ ok x)
    (law : ∀ γ ∈ GammaQ N, ∀ x, ok x → u (γ • x) = f γ + u x) :
    ∃ F : Paths W,
      (∀ γ ∈ GammaQ N, γ • F = F) ∧
      ∀ x y, ok x → ok y → F x y = u y - u x := by
  classical
  obtain ⟨v,h⟩ := p.affine
  let w x := if ok x then u x else v x
  refine ⟨_,paths_fixed (f := f) w ?_, fun x y hx hy => by simp [w,hx,hy]⟩
  intro γ m x
  simp only [w,inv γ m]
  split
  · exact law _ m x ‹_›
  · exact h _ m x

end Par

end OAI.NumberTheory.RankCircuits.XL.Auto
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Auto.Bridge -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology

open scoped OnePoint

namespace LoopLaw

variable {p : Primes} {t : Primes → ℤ_[p]}
  {V : Type*} [AddCommGroup V] [DistribMulAction QG V]
  [Module ℤ_[p] V]
  {loop : V → (QG → Divs p) → Prop}
  (h : LoopLaw p loop)
include h

lemma eq {v w} {f} (a : loop v f) (b : loop w f) : v = w :=
  (h.unique a b).mpr (Eventually.of_forall (fun _ => rfl))

lemma exists_section (s : Symb (Divs p)) :
    ∃ z : Sect V, ∀ g, loop (z g) (s g).loop := by
  have (g : GA) : ∃ v, loop v (s g).loop := by
    obtain ⟨N,hN,e⟩ := congrFilter_iff.mp (s.germ_stab g)
    exact h.surj hN _ (Paths.loop_par e)
  choose v a using this
  refine ⟨⟨v,?_,?_⟩,a⟩
  · intro γ g
    refine h.eq (a _) ?_
    rw [Sect.equiv]
    exact h.congr (h.shift (a g) γ) (Paths.loop_shift (s.germ_stab g) γ)
  · filter_upwards [s.smooth] with u e
    intro g
    refine h.eq (a _) ?_
    rw [show s (g*u) = s g from e g]
    exact a g

variable [SMulCommClass QG ℤ_[p] V]

def lift (h : LoopLaw p loop) : Symb (Divs p) →ₗ[ℤ_[p]] Sect V where
  toFun s := (h.exists_section s).choose
  map_add' x y := Sect.ext fun g =>
    h.eq ((h.exists_section _).choose_spec g)
      (h.add ((h.exists_section x).choose_spec g) ((h.exists_section y).choose_spec g))
  map_smul' a x := Sect.ext fun g =>
    h.eq ((h.exists_section _).choose_spec g)
      (h.smul ((h.exists_section x).choose_spec g) a)

lemma lift_loop (s : Symb (Divs p)) (g : GA) :
    loop (h.lift s g) (s g).loop :=
  (h.exists_section s).choose_spec g

lemma lift_shift (g : GA) (s : Symb (Divs p)) :
    h.lift (g • s) = g • h.lift s :=
  Sect.ext fun k => h.eq (h.lift_loop _ k) (h.lift_loop s (k*g))

lemma lift_surjective : Function.Surjective h.lift := by
  have (v : V) : ∃ F : Paths (Divs p), loop v F.loop ∧ ∀ᶠ γ in congrFilter, γ • F = F := by
    obtain ⟨N,hN,f,P,e⟩ := h.total v
    obtain ⟨F,fix,a⟩ := P.paths
    exact ⟨F,h.congr e (congrFilter_iff.mpr ⟨N,hN,a⟩), congrFilter_iff.mpr ⟨N,hN,fix⟩⟩
  choose F a b using this
  intro z
  obtain ⟨L,hL,i⟩ := congrFilter_iff.mp
    (z.finite_range_ig.eventually_all.mpr (fun v _ => b v))
  obtain ⟨M,hM,f⟩ := exists_fixed_full z
  let N := L*M
  have hN : N ≠ 0 := mul_ne_zero hL hM
  have : NeZero N := ⟨hN⟩
  obtain ⟨s,fs,e⟩ := exists_sect_comp N (fun j => F (z (ig (compRep N j))))
    (fun j γ m => i γ (GammaQ_anti hN (dvd_mul_right ..) m) _ ⟨_,rfl⟩)
  refine ⟨s,(cover_comp N).ext (fs.map _ h.lift_shift)
    (f.mono (Level.full_anti hN (dvd_mul_left ..))) (fun j => ?_)⟩
  refine h.eq (h.lift_loop _ _) ?_
  rw [e]
  exact a _

lemma lift_injective (d : Diagnostic p t) {x y : Symb (Divs p)}
    (lx : Localized p t x) (ly : Localized p t y) (e : h.lift x = h.lift y) : x = y := by
  rw [← sub_eq_zero, ← (lx.sub ly).proj_eq]
  apply Symb.proj_zero_loop d
  intro k
  have a := (h.unique (h.lift_loop x (ig k)) (h.lift_loop y (ig k))).mp (by rw [e])
  exact a.mono fun _ r => sub_eq_zero.mpr r

lemma bridge (d : Diagnostic p t) :
    SymH.IsBridge p t loop (SymH.bridge p t loop) := by
  apply SymH.isBridge_bridge
  refine ⟨h.lift.comp SymH.val, ?_, ?_, ?_, fun x g => h.lift_loop x.val g⟩
  · simp [h.lift_shift]
  · exact fun x y e => SymH.val_injective
      (h.lift_injective d x.localized_val y.localized_val e)
  intro s
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x.centered_val.map _ h.lift_shift, x.localized_val.map _ h.lift_shift⟩
  obtain ⟨x,rfl⟩ := h.lift_surjective s
  rintro ⟨c,l⟩
  have e := map_proj_of_local _ h.lift_shift x l
  have b := proj_local t x
  have a : Centered (proj p t x) := by
    intro g m
    exact h.lift_injective d (b.shift g) b (by rw [h.lift_shift,e,c _ m])
  exact ⟨SymH.of _ a b, by rw [LinearMap.comp_apply,SymH.val_of,e]⟩

end LoopLaw

theorem germs : Germs where
  par_ext _ _ h _ _ hf hg e := par_ext h hf hg e
  par_finite := par_finite
  symbol_par := symbol_par
  bridge d _ _ _ _ _ _ h := h.bridge d

end OAI.NumberTheory.RankCircuits.XL.Auto
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Auto.Dial -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology


namespace GL2

variable {R : Type*} [CommRing R]


def dial : Rˣ →* GL2 R where
  toFun u := diagA u * diagD (u⁻¹)
  map_one' := by simp
  map_mul' a b := by
    rw [mul_inv, map_mul,map_mul, mul_assoc, ← mul_assoc (diagA b),
      (commute_diagA_diagD ..).eq]
    simp [mul_assoc]

variable (u v : Rˣ)

@[simp] lemma dial_a : (dial u).a = u := by simp [dial,-map_inv]
@[simp] lemma dial_b : (dial u).b = 0 := by simp [dial,-map_inv]
@[simp] lemma dial_c : (dial u).c = 0 := by simp [dial,-map_inv]
@[simp] lemma dial_d : (dial u).d = ↑(u⁻¹) := by simp [dial,-map_inv]

@[simp] lemma det_dial : det (dial u) = 1 := by simp [dial,-map_inv]

@[simp] lemma map_dial {S : Type*} [CommRing S] (f : R →+* S) :
    map f (dial u) = dial (Units.map f.toMonoidHom u) := by simp [dial]

lemma dial_commute_diagA : Commute (dial u) (diagA v) := by
  unfold Commute SemiconjBy
  apply GL2.ext <;> simp [mul_comm]

lemma dial_mul_upper (x : R) :
    dial u * upper x = upper ((u : R)^2 * x) * dial u := by
  change diagA _ * diagD _ * _ = _ * (diagA _ * diagD _)
  rw [mul_assoc,diagD_mul_upper,inv_inv, ← mul_assoc,diagA_mul_upper,mul_assoc,sq,mul_assoc]

end GL2

open scoped OnePoint

namespace QG

def dial : ℚˣ →* QG where
  toFun u := ⟨GL2.dial u, by simp⟩
  map_one' := QG.ext (map_one _)
  map_mul' _ _ := QG.ext (map_mul ..)

variable (u : ℚˣ)

@[simp] lemma dial_m : (dial u).m = GL2.dial u := rfl

@[simp] lemma dial_infty : dial u • (∞ : P) = ∞ := by simp

lemma dial_coe (x : ℚ) :
    dial u • (x : P) = ↑((u : ℚ)^2 * x) := by
  rw [smul_coe,dial_m,GL2.dial_c,zero_mul,zero_add,GL2.dial_d,ratio_ne_zero _ (Units.ne_zero _)]
  simp [sq,mul_comm,mul_left_comm]

end QG


def dialQ (q : Primes) : QG := QG.dial (primeRat q)

variable (q : Primes)

lemma qrat_dialQ (l : Primes) : qrat l (dialQ q) = GL2.dial (fieldUnit l (primeRat q)) :=
  GL2.map_dial ..

lemma commute_dialQ (u : UnitHat) :
    Commute (irat (dialQ q)) (ig (KA.diagA u)) := by
  unfold Commute SemiconjBy
  apply GA.ext
  intro l
  rw [map_mul,map_mul,evG_irat,qrat_dialQ]
  simp
  exact (GL2.dial_commute_diagA ..).eq

lemma kin_dial (u : ℤ_[q]ˣ) :
    kin q (GL2.dial u) = GL2.dial (kinUnit q u) :=
  GL2.map_dial ..

lemma split_dialQ (n : ℕ) :
    irat (dialQ q) ^ n =
      ig ((fun l => GL2.dial (primeHat q l) : KA) ^ n) *
      hereG q (GL2.dial (uniformizer q) ^ n) := by
  apply GA.ext
  intro l
  rw [map_pow,evG_irat,qrat_dialQ]
  rcases eq_or_ne l q with rfl | ne
  · simp
  · simp [ne,kin_dial,kinUnit_primeHat ne]

section

variable {X : Type*} [MulAction GA X]


def SLFixed (x : X) : Prop :=
  ∀ g : Gq q, g.det = 1 → hereG q g • x = x

variable {q} {x : X}

lemma SLFixed.shift (h : SLFixed q x) (a : GA) : SLFixed q (a • x) := by
  intro g hg
  rw [← inv_smul_eq_iff, ← mul_smul, ← mul_smul, show
    a⁻¹ * hereG q g * a = _ from (inv_inv a ▸ conjugate_hereG q (a⁻¹) g)]
  exact h _ (by simp [hg])

lemma SLFixed.period [AdSmooth X] (h : SLFixed q x) :
    ∃ T : ℕ, T ≠ 0 ∧ ∀ n : ℕ, T ∣ n → irat (dialQ q) ^ n • x = x := by
  obtain ⟨N,hN,f⟩ := exists_fixed_full x
  have : NeZero N := ⟨hN⟩
  let k : KA := fun l => GL2.dial (primeHat q l)
  refine ⟨orderOf (KA.res N k), (orderOf_pos _).ne', fun n hn => ?_⟩
  rw [split_dialQ,mul_smul,h _ (by simp)]
  exact f.eq_ig ((Level.mem_full ..).mpr (by rw [map_pow]; exact orderOf_dvd_iff_pow_eq_one.mp hn))

end

lemma turn_dial_w :
    GL2.turn * GL2.dial (uniformizer q) * Hecke.w q 1 =
      Hecke.w q 1 * GL2.turn := by
  have h := q.property.ne_zero
  apply GL2.ext <;> simp [h]

lemma SLFixed.of_pair {X : Type*} [MulAction GA X]
    {q : Primes} {x y : X}
    (hx : Sph q x) (hy : Sph q y) (e : x = Wq q 1 • y) :
    SLFixed q x := by
  intro g hg
  change hereG q g ∈ MulAction.stabilizer GA x
  apply hereG_SL_of_contract _ q (fun k _ => hx.eq k) (hereG q (GL2.dial (uniformizer q)))
    _ ((uniformizer q : ℚ_[q])^2) _ _ g hg
  · have t : hereG q GL2.turn = hereK q GL2.turn := by rw [← kin_turn,hereG_kin]
    rw [MulAction.mem_stabilizer_iff]
    apply MulAction.injective (hereG q GL2.turn)
    beta_reduce
    conv => rhs; rw [t,hx.eq]
    rw [e,Wq,← mul_smul,← mul_smul,← map_mul,← map_mul,turn_dial_w,map_mul,mul_smul,t,hy.eq]
  · rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) Padic.norm_p_lt_one (by decide)
  · rw [evG_hereG]
    exact GL2.dial_mul_upper _

end OAI.NumberTheory.RankCircuits.XL.Auto
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Auto.Deepen -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology

open scoped OnePoint

lemma GammaQ_infty_shape {N : ℕ} (h : 2 < N) {x : QG}
    (m : x ∈ GammaQ N) (e : x • (∞ : P) = ∞) :
    ∃ b : ℤ, x = QG.upper (N * (b : ℚ)) := by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨γ,rfl⟩ := GammaQ.exists_sgQ m
  rw [sgQ_mem_GammaQ] at m
  have c : γ 1 0 = 0 := by simpa using e
  have ad : γ 0 0 * γ 1 1 = 1 := by
    simpa only [Matrix.det_fin_two,c,mul_zero,sub_zero] using γ.property
  have a : γ 0 0 = 1 := by
    have u : IsUnit (γ 0 0) := isUnit_iff_exists_inv.mpr ⟨_,ad⟩
    refine (Int.isUnit_iff.mp u).resolve_right (fun z => ?_)
    have l : (-1 : ZMod N) = 1 := by simpa [z] using congrArg GL2.a m
    have d : N ∣ 2 := by
      rw [← ZMod.natCast_eq_zero_iff]
      norm_num
      linear_combination -l
    exact Nat.not_succ_le_self _ (h.trans_le (Nat.le_of_dvd (by decide) d))
  have d : γ 1 1 = 1 := by simpa [a] using ad
  have b : (N : ℤ) ∣ γ 0 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa using congrArg GL2.b m
  obtain ⟨b,hb⟩ := b
  exact ⟨b,by apply QG.ext; apply GL2.ext <;> simp [a,hb,c,d]⟩

lemma GammaQ_upper (N : ℕ) [NeZero N] (b : ℤ) : QG.upper (N * (b : ℚ)) ∈ GammaQ N := by
  have h : sgQ (SG.upper (N * b)) ∈ GammaQ N := by rw [sgQ_mem_GammaQ]; simp
  simpa using h

lemma QG.upper_pow (x : ℚ) (n : ℕ) : QG.upper x ^ n = QG.upper (n * x) := by
  induction n with
  | zero => rw [pow_zero,Nat.cast_zero,zero_mul]; rfl
  | succ n ih => rw [pow_succ,ih,← QG.upper_add,Nat.cast_succ,add_mul,one_mul]

lemma GammaQ_root {N B : ℕ} (h : 2 < B * N) {x : QG}
    (m : x ∈ GammaQ (B * N)) (y : P) (e : x • y = y) :
    ∃ z ∈ GammaQ N, z ^ B = x := by
  have : NeZero N := ⟨fun n => by rw [n,mul_zero] at h; omega⟩
  obtain ⟨γ,rfl⟩ := exists_sgQ_infty y
  obtain ⟨b,r⟩ := GammaQ_infty_shape h (GammaQ.conj_sgQ γ⁻¹ m)
    (by rwa [map_inv,inv_inv,mul_smul,mul_smul,inv_smul_eq_iff])
  refine ⟨_,GammaQ.conj_sgQ γ (GammaQ_upper N b), ?_⟩
  rw [map_inv,inv_inv,Nat.cast_mul,mul_assoc (B : ℚ)] at r
  rw [conj_pow,QG.upper_pow,← r]
  simp [mul_assoc]

lemma par_deepen {W : Type*} [AddCommGroup W] {N B : ℕ} (h : 2 < B * N) (f : QG → W)
    (mul : ∀ γ ∈ GammaQ N, ∀ δ ∈ GammaQ N, f (γ * δ) = f γ + f δ)
    (bound : ∀ γ ∈ GammaQ N, B • f γ = 0) :
    Par (B * N) f := by
  have i := GammaQ_anti (N := B * N) (by omega) (dvd_mul_left N B)
  refine ⟨fun _ m _ k => mul _ (i m) _ (i k), fun x m y e => ?_⟩
  obtain ⟨z,hz,rfl⟩ := GammaQ_root h m y e
  have pow (n : ℕ) : f (z ^ n) = n • f z := by
    induction n with
    | zero =>
      simpa using (mul _ hz _ (Subgroup.one_mem _)).symm
    | succ n ih =>
      rw [pow_succ,mul _ ((GammaQ N).pow_mem hz n) _ hz,ih,succ_nsmul]
  rw [pow,bound _ hz]

end OAI.NumberTheory.RankCircuits.XL.Auto
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Auto.PrimeCusp -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology

open scoped OnePoint

namespace PrimeCusp

variable (q : Primes) {N T : ℕ}

lemma prime (m a : ℤ) (hm : m ≠ 0) (h : IsCoprime a m) :
    ∃ l : ℕ, q.val < l ∧ Nat.Prime l ∧ ∃ t : ℤ, a + m*t = -l := by
  obtain ⟨l,g,p,e⟩ := Nat.forall_exists_prime_gt_and_zmodEq q.val
    (q := m.natAbs) (by simpa) (h.neg_left.of_isCoprime_of_dvd_right (Int.natAbs_dvd.mpr dvd_rfl))
  obtain ⟨t,r⟩ := Int.natAbs_dvd.mp (Int.modEq_iff_dvd.mp e)
  exact ⟨l,g,p,t, by omega⟩

lemma exponent {l : ℕ} (g : q.val < l) (p : l.Prime) (h : 2*T ∣ l+1) :
    ∃ r : ℕ, T ∣ r+1 ∧ ∃ b : ℤ, ((q.val : ℤ)^r)^2 - 1 = (l : ℤ)*b := by
  let r := (l-1) / 2
  obtain ⟨s,e⟩ := h
  rw [mul_assoc] at e
  have e' : r*2 = l-1 := by unfold r; omega
  refine ⟨r,⟨s,by omega⟩,?_⟩
  have : Fact l.Prime := ⟨p⟩
  have z : (q.val : ZMod l) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt q.property.pos g
  rw [← dvd_def, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
    ← pow_mul,e',Int.cast_sub,Int.cast_pow,Int.cast_natCast,
    ZMod.pow_card_sub_one_eq_one z,Int.cast_one,sub_self]

lemma spin (u : ℚˣ) (a c x : ℚ) (hc : c ≠ 0)
    (e : x*a = ((u : ℚ)^2 - 1)*c) :
    (QG.dial u)⁻¹ • ratio a c = QG.lower x • ratio a c := by
  rw [QG.smul_ratio _ _ _ (.inr hc), QG.smul_ratio _ _ _ (.inr hc), ← map_inv]
  simp only [QG.dial_m, GL2.dial_a, GL2.dial_b, GL2.dial_c, GL2.dial_d, inv_inv,
    QG.lower_m, GL2.lower_a, GL2.lower_b, GL2.lower_c, GL2.lower_d,
    zero_mul,add_zero,zero_add,one_mul]
  rw [← ratio_mul _ _ u.ne_zero]
  congr 1
  · rw [mul_right_comm,Units.inv_mul,one_mul]
  · rw [e]; ring

lemma maneuver_coords (hN : N ≠ 0) (hT : 2*T ∣ N) {a c : ℤ} (cop : IsCoprime a c)
    (ha : (N : ℤ) ∣ a-1) (hc : (N : ℤ) ∣ c) (nz : c ≠ 0) :
    ∃ r : ℕ, T ∣ r+1 ∧
      ∃ U ∈ GammaQ N, U • (∞ : P) = ∞ ∧
      ∃ L ∈ GammaQ N, L • ((0 : ℚ) : P) = ↑(0 : ℚ) ∧
      (dialQ q ^ r)⁻¹ • U • ratio (a : ℚ) c = L • U • ratio (a : ℚ) c := by
  obtain ⟨l,g,p,t,e⟩ := prime q (N*c) a
    (mul_ne_zero (by exact_mod_cast hN) nz)
    ((cop.of_isCoprime_of_dvd_right hc).mul_right cop)
  have d : N ∣ l+1 := by
    have h : (N : ℤ) ∣ l+1 := by
      rw [show (l : ℤ)+1 = -(a-1) - N*c*t by omega,mul_assoc]
      exact dvd_sub (dvd_neg.mpr ha) (dvd_mul_right ..)
    exact_mod_cast h
  obtain ⟨r,dr,b,eb⟩ := exponent q g p (hT.trans d)
  have : NeZero N := ⟨hN⟩
  refine ⟨r,dr,_,GammaQ_upper N t,by simp, sgQ (SG.lower (c * -b)),?_,by simp [QG.smul_zero],?_⟩
  · have z := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr hc
    rw [sgQ_mem_GammaQ]
    simp [z]
  have n : (c : ℚ) ≠ 0 := by exact_mod_cast nz
  have a' : QG.upper (N*(t : ℚ)) • ratio (a : ℚ) c = ratio (-(l : ℚ)) c := by
    rw [QG.smul_ratio _ _ _ (.inr n)]
    simp
    congr 1
    rw [mul_right_comm]
    exact_mod_cast e
  rw [a',SG.sgQ_lower,dialQ,← map_pow]
  apply spin _ _ _ _ n
  have k : ((q.val : ℚ)^r)^2 - 1 = (l : ℚ)*b := by exact_mod_cast eb
  rw [Int.cast_mul,Int.cast_neg,Units.val_pow_eq_pow_val,val_primeRat,k]
  ring

lemma maneuver (hN : N ≠ 0) (hT : 2*T ∣ N) {x : QG}
    (m : x ∈ GammaQ N) (h : x • (∞ : P) ≠ ∞) :
    ∃ r : ℕ, T ∣ r+1 ∧
      ∃ U ∈ GammaQ N, U • (∞ : P) = ∞ ∧
      ∃ L ∈ GammaQ N, L • ((0 : ℚ) : P) = ↑(0 : ℚ) ∧
      (dialQ q ^ r)⁻¹ • U • x • (∞ : P) = L • U • x • ∞ := by
  obtain ⟨γ,rfl⟩ := GammaQ.exists_sgQ m
  have : NeZero N := ⟨hN⟩
  rw [sgQ_mem_GammaQ] at m
  rw [QG.smul_infty (sgQ γ),sgQ_m,sg_a,sg_c]
  apply maneuver_coords q hN hT
  · refine ⟨γ 1 1, -γ 0 1, ?_⟩
    rw [mul_comm,neg_mul,← sub_eq_add_neg,← Matrix.det_fin_two]
    exact γ.property
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_one,sub_eq_zero]
    simpa using congrArg GL2.a m
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa using congrArg GL2.c m
  · simpa using h

end PrimeCusp

end OAI.NumberTheory.RankCircuits.XL.Auto
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Auto.Ihara -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology


open scoped OnePoint

namespace Paths

variable {W : Type*} [AddCommGroup W]

lemma fixed_endpoint {f : Paths W} {g : QG}
    (h : g • f = f) (x : P) (e : g • x = x) (y z : P) :
    f y (g • z) = f y z := by
  rw [at_shift h, loop_vanishes h x e, add_zero]

lemma loop_dial (q : Primes) {T : ℕ} (t : T ≠ 0)
    (a b : Paths W)
    (ga : ∀ᶠ γ in congrFilter, γ • a = a)
    (gb : ∀ᶠ γ in congrFilter, γ • b = b)
    (h : ∀ r : ℕ, T ∣ r+1 → (dialQ q ^ r) • a = b) :
    ∀ᶠ γ in congrFilter, a ∞ (γ • ∞) = b ∞ (γ • ∞) := by
  obtain ⟨M,hM,f⟩ := congrFilter_iff.mp (ga.and gb)
  let N := 2*T*M
  have hN : N ≠ 0 := mul_ne_zero (mul_ne_zero (by decide) t) hM
  have i : GammaQ N ≤ GammaQ M := GammaQ_anti hN (dvd_mul_left ..)
  refine congrFilter_iff.mpr ⟨N,hN,fun γ m => ?_⟩
  by_cases e : γ • (∞ : P) = ∞
  · simp [e]
  obtain ⟨r,dr,U,u,x,L,l,y,z⟩ := PrimeCusp.maneuver q hN (dvd_mul_right _ M) m e
  have w : (dialQ q ^ r)⁻¹ • (∞ : P) = ∞ := by
    rw [dialQ,← map_pow,← map_inv,QG.dial_infty]
  symm
  rw [← fixed_endpoint (f _ (i u)).2 _ x,
    ← h r dr,shift_apply,w,z,
    fixed_endpoint (f _ (i l)).1 _ y,
    fixed_endpoint (f _ (i u)).1 _ x]

end Paths

namespace SLFixed

variable {p q : Primes} {t : Primes → ℤ_[p]} {s : Symb (Divs p)}

lemma dial (h : SLFixed q s) (d : Diagnostic p t) (l : Localized p t s) :
    irat (dialQ q) • s = s := by
  obtain ⟨T,hT,e⟩ := h.period
  rw [smul_eq_iff_eq_inv_smul, ← sub_eq_zero, ← (l.sub (l.shift _)).proj_eq]
  apply Symb.proj_zero_diag d
  intro u
  simp only [Sect.sub_apply,Paths.sub_apply,sub_eq_zero]
  apply Paths.loop_dial q hT _ _ (Sect.germ_stab ..) (Sect.germ_stab ..)
  intro r dr
  have b : (irat (dialQ q))⁻¹ • s = irat (dialQ q) ^ r • s := by
    rw [inv_smul_eq_iff, ← mul_smul, ← pow_succ', e _ dr]
  rw [b, Sect.shift_apply, ← Sect.equiv,map_pow,
    ((commute_dialQ q u).pow_left r).eq]

lemma dial_all (h : SLFixed q s) (d : Diagnostic p t) (l : Localized p t s)
    (g : GA) :
    dialQ q • s g = s g := by
  rw [← Sect.equiv, ← Sect.shift_apply g,
    ← one_mul (irat _), ← Sect.shift_apply,
    (h.shift g).dial d (l.shift g),Sect.shift_apply,one_mul]

lemma vanish (h : SLFixed q s) (d : Diagnostic p t) (l : Localized p t s) :
    s = 0 := by
  refine Symb.ext_edge fun k => ?_
  have a : (1 : ℚ) < q.val := by exact_mod_cast q.property.one_lt
  let γ := QG.of ((q.val : ℚ)^2) 1 1 1 (by nlinarith)
  have e : γ • (∞ : P) = dialQ q • (γ • ((0 : ℚ) : P)) := by
    rw [QG.smul_infty,QG.smul_zero,dialQ]
    simp [γ,QG.dial_coe]
  have f : dialQ q • (∞ : P) = ∞ := QG.dial_infty _
  rw [map_zero,Symb.edge_apply, ← Symb.eqv s γ,e,
    Paths.fixed_endpoint (h.dial_all d l _) _ f,Paths.self]

end SLFixed

theorem ihara : Ihara where
  vanish d _ _ l h := SLFixed.vanish h d l
  inject := by
    intro p t d q s u l hs hu e
    have h : SLFixed q s :=
      SLFixed.of_pair hs (hu.neg) (by rw [smul_neg,eq_neg_iff_add_eq_zero]; exact e)
    obtain rfl := h.vanish d l
    rw [zero_add, smul_eq_iff_eq_inv_smul, smul_zero] at e
    exact ⟨rfl,e⟩

end OAI.NumberTheory.RankCircuits.XL.Auto
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Iw.Gen -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Iw

open Nat (Primes)
open Module (End)
open Auto

variable (p : Primes)


def third (t : ℤ_[p]) : GL2 ℤ_[p] :=
  ⟨1+t, t, -t, 1-t, by ring_nf; exact isUnit_one⟩


def ray (i : Fin 3) (x : ℤ_[p]) : GL2 ℤ_[p] :=
  let t := (p.val : ℤ_[p]) ^ 2 * x
  ![GL2.upper t, GL2.lower t, third p t] i


def gen (i : Fin 3) : GL2 ℤ_[p] := ray p i 1


def genpow (v : Fin 3 → ℕ) : GL2 ℤ_[p] :=
  gen p 0 ^ v 0 * gen p 1 ^ v 1 * gen p 2 ^ v 2

@[simp] lemma ray_zero (i) : ray p i 0 = 1 := by
  fin_cases i
  · simp [ray]
  · simp [ray]
  · apply GL2.ext <;> simp [ray, third]

lemma third_add (t u : ℤ_[p]) : third p (t + u) = third p t * third p u := by
  apply GL2.ext <;> simp [third] <;> ring

lemma ray_add (i) (x y : ℤ_[p]) : ray p i (x+y) = ray p i x * ray p i y := by
  fin_cases i <;> simp [ray, mul_add, GL2.upper_add, GL2.lower_add, third_add]

lemma gen_pow (i) (n : ℕ) : gen p i ^ n = ray p i n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, Nat.cast_succ, ray_add]; rfl


def iris (s : ℤ_[p]) : ℤ_[p]ˣ :=
  (show IsUnit (1 + (p.val : ℤ_[p]) ^ 2 * s) from
    (padic_isUnit p _).mpr (by simp)).unit

@[simp] lemma iris_val (s) : (iris p s : ℤ_[p]) = 1 + (p.val : ℤ_[p]) ^ 2 * s := rfl

@[simp] lemma iris_zero : iris p 0 = 1 := Units.ext (by simp)


def prism (v : Fin 4 → ℤ_[p]) : GL2 ℤ_[p] :=
  ray p 0 (v 0) * ray p 1 (v 1) * ray p 2 (v 2) * GL2.scalar (iris p (v 3))

@[simp] lemma prism_zero : prism p 0 = 1 := by simp [prism]

lemma prism_eq_genpow (v : Fin 4 → ℤ_[p]) (w : Fin 3 → ℕ)
    (h : ∀ i : Fin 3, v i.castSucc = w i) :
    prism p v = genpow p w * GL2.scalar (iris p (v 3)) := by
  simp only [prism, genpow, gen_pow, ← h]; rfl

end OAI.NumberTheory.RankCircuits.XL.Iw
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Iw.Color -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Iw

open Nat (Primes)
open Module (End)
open Auto

variable (p : Primes)


def entries {R : Type} [CommRing R] (g : GL2 R) : Fin 4 → R := ![g.a,g.b,g.c,g.d]

namespace Color

section

variable (R : Type) [CommRing R]


def lin : (Fin 4 → R) →ₗ[R] (Fin 4 → R) where
  toFun v := ![v 2 + v 3, v 0 + v 2, v 1 - v 2, v 3 - v 2]
  map_add' x y := by
    ext i; fin_cases i <;> simp <;> ring
  map_smul' a x := by
    ext i; fin_cases i <;> simp <;> ring

def unlin (h : R) : (Fin 4 → R) →ₗ[R] (Fin 4 → R) where
  toFun v :=
    let t := h * (v 0 - v 3)
    ![v 1 - t, v 2 + t, t, v 3 + t]
  map_add' x y := by
    ext i; fin_cases i <;> simp <;> ring
  map_smul' a x := by
    ext i; fin_cases i <;> simp <;> ring

lemma unlin_lin (h : R) (e : 2*h = 1) (v) : unlin R h (lin R v) = v := by
  have : h * (v 2 + v 3 - (v 3 - v 2)) = v 2 := by linear_combination (v 2) * e
  ext i; fin_cases i <;> simp [lin, unlin, this]

lemma map_lin {S : Type} [CommRing S] (f : R →+* S) (v) (i) :
    f (lin R v i) = lin S (f ∘ v) i := by
  fin_cases i <;> simp [lin]

lemma map_unlin {S : Type} [CommRing S] (f : R →+* S) (h) (v) (i) :
    f (unlin R h v i) = unlin S (f h) (f ∘ v) i := by
  fin_cases i <;> simp [unlin]


def corr (q : R) (v : Fin 4 → R) : Fin 4 → R :=
  let x := v 0
  let y := v 1
  let z := v 2
  let s := v 3
  let m := y * z
  let c := y - z + q*m
  let d := -z + q*m
  let a := z + q*(x * c)
  let b := x + z + q*(x * d)
  ![x * c + s * a, x * d + s * b, m + s * c, m + s * d]

lemma map_corr {S : Type} [CommRing S] (f : R →+* S) (q) (v) (i) :
    f (corr R q v i) = corr S (f q) (f ∘ v) i := by
  fin_cases i <;> simp [corr]

def tint (q : R) (v : Fin 4 → R) : Fin 4 → R :=
  lin R v + q • corr R q v

lemma map_tint {S : Type} [CommRing S] (f : R →+* S) (q) (v) (i) :
    f (tint R q v i) = tint S (f q) (f ∘ v) i := by
  simp [tint, map_lin, map_corr]

end


set_option maxHeartbeats 400000 in
lemma entries_prism (v) :
    entries (prism p v) = entries 1 + (((p.val : (ℤ_[p])) ^ 2)) • tint (ℤ_[p]) (((p.val : (ℤ_[p])) ^ 2)) v := by
  funext i; fin_cases i <;>
    simp [entries, prism, ray, third, tint, lin, corr] <;> ring

lemma half_exists (hp : 3 ≤ p.val) : ∃ h : (ℤ_[p]), 2 * h = 1 := by
  have u : IsUnit (2 : (ℤ_[p])) := by
    norm_cast
    simpa using (padic_isUnit_natCast p 2).mpr (Nat.not_dvd_of_pos_of_lt (by decide) hp)
  exact u.exists_right_inv

lemma residue_tint_inj (hp : 3 ≤ p.val) (n : ℕ) (v w)
    (e : residue p n ∘ tint (ℤ_[p]) (((p.val : (ℤ_[p])) ^ 2)) v = residue p n ∘ tint (ℤ_[p]) (((p.val : (ℤ_[p])) ^ 2)) w) :
    residue p n ∘ v = residue p n ∘ w := by
  obtain ⟨h, he⟩ := half_exists p hp
  induction n with
  | zero =>
    funext i
    rw [Function.comp_apply, Function.comp_apply, residue_eq_iff]
    simp
  | succ n ih =>
    have hpre := ih (by
      funext i
      simp only [Function.comp_apply]
      rw [← castHom_residue p (show n ≤ n+1 by omega),
        ← castHom_residue p (show n ≤ n+1 by omega) (tint (ℤ_[p]) (((p.val : (ℤ_[p])) ^ 2)) w i)]
      exact congrArg _ (congrFun e i))
    have ec (i) : residue p (n+1) ((((p.val : (ℤ_[p])) ^ 2)) * corr (ℤ_[p]) (((p.val : (ℤ_[p])) ^ 2)) v i) = residue p (n+1) ((((p.val : (ℤ_[p])) ^ 2)) * corr (ℤ_[p]) (((p.val : (ℤ_[p])) ^ 2)) w i) := by
      rw [residue_eq_iff, ← mul_sub, pow_succ']
      apply mul_dvd_mul (dvd_pow_self _ (by decide))
      rw [← residue_eq_iff, map_corr, map_corr, hpre]
    have el : residue p (n+1) ∘ lin (ℤ_[p]) v = residue p (n+1) ∘ lin (ℤ_[p]) w := by
      funext i
      have ei := congrFun e i
      simp only [Function.comp_apply, tint, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, ec,
  /- -/ add_left_inj] at ei
      exact ei
    funext i
    rw [Function.comp_apply, Function.comp_apply, ← unlin_lin (ℤ_[p]) h he v,
      ← unlin_lin (ℤ_[p]) h he w, map_unlin, map_unlin, el]

lemma residue_tint_surj (hp : 3 ≤ p.val) (n : ℕ) (c : Fin 4 → (ℤ_[p])) :
    ∃ v : Fin 4 → ℕ, (∀ i, v i < p.val ^ n) ∧
    residue p n ∘ tint (ℤ_[p]) (((p.val : (ℤ_[p])) ^ 2)) (fun i => v i) = residue p n ∘ c := by
  let f := fun a : Fin 4 → ZMod (p.val ^ n) =>
    residue p n ∘ tint (ℤ_[p]) (((p.val : (ℤ_[p])) ^ 2)) (fun i => (a i).val)
  have inj : Function.Injective f := by
    intro a b e
    have h := residue_tint_inj p hp n _ _ e
    funext i
    simpa using congrFun h i
  obtain ⟨a, ha⟩ := Finite.surjective_of_injective inj (residue p n ∘ c)
  exact ⟨fun i => (a i).val, fun i => ZMod.val_lt _, ha⟩

end Color

end OAI.NumberTheory.RankCircuits.XL.Iw
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Iw.K -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Iw

open Nat (Primes)
open Module (End)
open Auto

open Color

variable (p : Primes)

lemma entries_inj {R : Type} [CommRing R] : Function.Injective (@entries R _) := by
  intro g h e
  exact GL2.ext (congrFun e 0) (congrFun e 1) (congrFun e 2) (congrFun e 3)

lemma entries_res (n : ℕ) (g : Kq p) :
    entries (Kq.res p n g) = residue p n ∘ entries g := by
  funext i; fin_cases i <;> rfl

lemma irel_iff_res (n) (g h : Kq p) :
    g⁻¹ * h ∈ ball p n ↔ Kq.res p n g = Kq.res p n h := by
  change Kq.res p n _ = 1 ↔ _
  rw [map_mul, map_inv, inv_mul_eq_one]

lemma irel_iff_dvd (n) (g h : Kq p) :
    g⁻¹ * h ∈ ball p n ↔ ∀ i, (p.val : (ℤ_[p])) ^ n ∣ entries g i - entries h i := by
  rw [irel_iff_res, ← entries_inj.eq_iff, entries_res, entries_res, funext_iff]
  exact forall_congr' fun i => residue_eq_iff p n _ _

lemma iball_iff_dvd (n) (g : Kq p) :
    g ∈ ball p n ↔ ∀ i, (p.val : (ℤ_[p])) ^ n ∣ entries g i - entries 1 i := by
  simpa only [mul_one, Subgroup.inv_mem_iff] using irel_iff_dvd p n g 1

lemma prism_mem (v) : prism p v ∈ ball p 2 := by
  rw [iball_iff_dvd, entries_prism]; simp

lemma prism_iff_ball (n) (v) {g : Kq p} {c : Fin 4 → (ℤ_[p])} (h : entries g = entries 1 + (((p.val : (ℤ_[p])) ^ 2)) • c) :
    (prism p v)⁻¹ * g ∈ ball p (n+2) ↔
      residue p n ∘ tint (ℤ_[p]) (((p.val : (ℤ_[p])) ^ 2)) v = residue p n ∘ c := by
  rw [irel_iff_dvd, entries_prism, h, funext_iff]
  have : (((p.val : (ℤ_[p])) ^ 2)) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr p.property.ne_zero)
  apply forall_congr'
  intro i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_add_left_eq_sub, Function.comp_apply]
  rw [residue_eq_iff, ← mul_sub, pow_add, mul_comm _ (((p.val : (ℤ_[p])) ^ 2)), mul_dvd_mul_iff_left this]

lemma prism_mem_iff (hp : 3 ≤ p.val) (n : ℕ) (v w) :
    (prism p v)⁻¹ * prism p w ∈ ball p (n+2) ↔
      residue p n ∘ v = residue p n ∘ w := by
  rw [prism_iff_ball p n v (entries_prism p w)]
  refine ⟨residue_tint_inj p hp n v w, fun h => ?_⟩
  funext i; rw [Function.comp_apply, Function.comp_apply, map_tint, map_tint, h]

lemma prism_cover (hp : 3 ≤ p.val) (n : ℕ) {g : Kq p} (hg : g ∈ ball p 2) :
    ∃ v : Fin 4 → ℕ, (∀ i, v i < p.val ^ n) ∧
      (prism p (fun i => v i))⁻¹ * g ∈ ball p (n+2) := by
  rw [iball_iff_dvd] at hg
  choose c hc using hg
  have h : entries g = entries 1 + (((p.val : (ℤ_[p])) ^ 2)) • c := by
    funext i
    exact ((sub_eq_iff_eq_add.mp (hc i)).trans (add_comm ..))
  simp_rw [prism_iff_ball p n _ h]
  exact residue_tint_surj p hp n c

lemma scalar_ball (u : (ℤ_[p])ˣ) (hu : GL2.scalar u ∈ ball p 2) : ∃ s, iris p s = u := by
  obtain ⟨s, h⟩ := (iball_iff_dvd p 2 _).mp hu 0
  change (u : (ℤ_[p])) - 1 = (((p.val : (ℤ_[p])) ^ 2)) * s at h
  exact ⟨s, Units.ext ((sub_eq_iff_eq_add.mp h).trans (add_comm ..)).symm⟩

lemma prism_snoc (v : Fin 3 → ℕ) (s) :
    prism p (Fin.snoc (fun i => v i) s) = genpow p v * GL2.scalar (iris p s) := by
  rw [prism_eq_genpow p _ v (by simp)]
  rw [show (3 : Fin 4) = Fin.last 3 from rfl, Fin.snoc_last]

lemma prism_genpow (v : Fin 3 → ℕ) :
    prism p (Fin.snoc (fun i => v i) 0) = genpow p v := by simp [prism_snoc]

lemma genpow_mem (v) : genpow p v ∈ ball p 2 := by rw [← prism_genpow]; apply prism_mem

lemma genpow_unique (hp : 3 ≤ p.val) {n : ℕ} {v w : Fin 3 → ℕ} {u : (ℤ_[p])ˣ}
    (h : (genpow p v)⁻¹ * genpow p w * GL2.scalar u ∈ ball p (n+2)) (i) :
    v i ≡ w i [MOD p.val ^ n] := by
  have hu : GL2.scalar u ∈ ball p 2 :=
    ((ball p 2).mul_mem_cancel_left
      (Subgroup.mul_mem _ (Subgroup.inv_mem _ (genpow_mem p v)) (genpow_mem p w))).mp
      (ball_anti p (show 2 ≤ n+2 by omega) h)
  obtain ⟨s, rfl⟩ := scalar_ball p u hu
  rw [mul_assoc, ← prism_snoc, ← prism_genpow p v, prism_mem_iff p hp] at h
  rw [← ZMod.natCast_eq_natCast_iff]
  simpa using congrFun h i.castSucc

lemma genpow_iff (hp : 3 ≤ p.val) (n : ℕ) (v w) :
    (genpow p v)⁻¹ * genpow p w ∈ ball p (n+2) ↔
      ∀ i, v i ≡ w i [MOD p.val ^ n] := by
  refine ⟨fun h => genpow_unique p hp (u := 1) (by simpa using h), fun h => ?_⟩
  rw [← prism_genpow p v, ← prism_genpow p w, prism_mem_iff p hp]
  funext i
  refine Fin.lastCases (by simp only [Function.comp_apply, Fin.snoc_last]) (fun j => ?_) i
  simp only [Function.comp_apply, Fin.snoc_castSucc, map_natCast]
  exact (ZMod.natCast_eq_natCast_iff ..).mpr (h j)

lemma genpow_cover (hp : 3 ≤ p.val) (n : ℕ) {g : Kq p} (hg : g ∈ ball p 2) :
    ∃ v : Fin 3 → ℕ, (∀ i, v i < p.val ^ n) ∧
      ∃ u, (genpow p v)⁻¹ * g * GL2.scalar u ∈ ball p (n+2) := by
  obtain ⟨v, vb, hv⟩ := prism_cover p hp n hg
  let w : Fin 3 → ℕ := fun i => v i.castSucc
  rw [prism_eq_genpow p _ w (fun i => rfl), mul_inv_rev, mul_assoc,
    ← map_inv, (GL2.scalar_commute _ _).eq] at hv
  exact ⟨w, fun i => vb _, _, hv⟩

@[simp] lemma genpow_zero : genpow p 0 = 1 := by simp [genpow]

lemma genpow_single (i : Fin 3) (k : ℕ) :
    genpow p (fun j => if j = i then k else 0) = gen p i ^ k := by
  fin_cases i <;> simp [genpow]

lemma gen_mem (i) : gen p i ∈ ball p 2 := by
  rw [← pow_one (gen p i), ← genpow_single]; apply genpow_mem

lemma genpow_ball_iff (hp : 3 ≤ p.val) (n) (v) :
    genpow p v ∈ ball p (n+2) ↔ ∀ i, p.val ^ n ∣ v i := by
  simpa [Nat.ModEq, Nat.dvd_iff_mod_eq_zero, eq_comm] using genpow_iff p hp n 0 v

lemma gen_pow_mem (hp : 3 ≤ p.val) (n) (i) :
    gen p i ^ (p.val ^ n) ∈ ball p (n+2) := by
  rw [← genpow_single, genpow_ball_iff p hp]; intro j; split <;> simp

lemma genpow_cover_deep (hp : 3 ≤ p.val) (n : ℕ) {m : ℕ} {g : Kq p}
    (hg : g ∈ ball p (m+2)) :
    ∃ v : Fin 3 → ℕ, (∀ i, p.val ^ m ∣ v i) ∧
      ∃ u, (genpow p v)⁻¹ * g * GL2.scalar u ∈ ball p (n+2) := by
  obtain ⟨v, -, u, hu⟩ := genpow_cover p hp (max n m)
    (ball_anti p (show 2 ≤ m+2 by omega) hg)
  refine ⟨v, fun i => ?_, u, ball_anti p (by omega) hu⟩
  have h : (genpow p v)⁻¹ * genpow p 0 * GL2.scalar u ∈ ball p (m+2) := by
    rw [genpow_zero, mul_one, ← (ball p (m+2)).mul_mem_cancel_right hg,
      mul_assoc, (GL2.scalar_commute _ _).eq, ← mul_assoc]
    exact ball_anti p (by omega) hu
  rw [Nat.dvd_iff_mod_eq_zero]
  simpa [Nat.ModEq] using genpow_unique p hp h i

end OAI.NumberTheory.RankCircuits.XL.Iw
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Iw.Depth -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Iw

open Nat (Primes)
open Module (End)

variable {p : Primes}
  {H : Type} [AddCommGroup H] [Module ℤ_[p] H]
  {ι κ : Type}

variable {D : ι → End ℤ_[p] H}
  {l : List (Option ι)} {n m d : ℕ} {x y : H}
  {g : End ℤ_[p] H}

variable (D)


def letter : Option ι → End ℤ_[p] H
  | none => (p.val : End ℤ_[p] H)
  | some i => D i


def word (l : List (Option ι)) : End ℤ_[p] H :=
  (l.map (letter D)).prod


def Cool (d : ℕ) (x : H) : Prop :=
  ∀ l : List (Option ι), l.length = d → word D l x = 0


def chill (d : ℕ) : Submodule ℤ_[p] H where
        carrier := {x | Cool D d x}
        zero_mem' := fun _ _ => map_zero _
  /- -/ add_mem' hx hy _ hw := by rw [map_add, hx _ hw, hy _ hw, add_zero]
        smul_mem' _ _ hx _ hw := by rw [map_smul, hx _ hw, smul_zero]

@[simp] lemma letter_some (i : ι) : letter D (some i) = D i := rfl
@[simp] lemma letter_none : letter D none = (p.val : End ℤ_[p] H) := rfl

@[simp] lemma word_nil : word D [] = 1 := rfl

@[simp] lemma word_cons (i : Option ι) (l) :
    word D (i :: l) = letter D i * word D l := rfl

@[simp] lemma word_append (l m) :
    word D (l ++ m) = word D l * word D m := by simp [word]

@[simp] lemma word_replicate (n) (i : Option ι) :
    word D (List.replicate n i) = letter D i ^ n := by simp [word]

lemma word_replicate_none (n) :
    word D (List.replicate n none) = ((p.val ^ n : ℕ) : End ℤ_[p] H) := by simp

lemma word_replicate_none_apply (n) (x : H) :
    word D (List.replicate n none) x = (p.val ^ n) • x := by
  rw [word_replicate_none, End.natCast_apply]

@[simp] lemma cool_zero (d) : Cool D d 0 := (chill D d).zero_mem

variable {D}

@[simp] lemma mem_chill : x ∈ chill D d ↔ Cool D d x := Iff.rfl

lemma Cool.add (hx : Cool D d x) (hy : Cool D d y) : Cool D d (x + y) :=
  (chill D d).add_mem hx hy

lemma Cool.neg (hx : Cool D d x) : Cool D d (-x) :=
  (chill D d).neg_mem hx

lemma Cool.sub (hx : Cool D d x) (hy : Cool D d y) : Cool D d (x - y) :=
  (chill D d).sub_mem hx hy

lemma Cool.smul (a : ℤ_[p]) (hx : Cool D d x) : Cool D d (a • x) :=
  (chill D d).smul_mem a hx

lemma Cool.nsmul (n : ℕ) (hx : Cool D d x) : Cool D d (n • x) :=
  (chill D d).nsmul_mem hx n

lemma Cool.sum {s : Finset κ} {f : κ → H} (hf : ∀ i ∈ s, Cool D d (f i)) :
    Cool D d (∑ i ∈ s, f i) :=
  (chill D d).sum_mem hf

@[simp] lemma cool_zero_iff : Cool D 0 x ↔ x = 0 :=
  ⟨fun hx => hx [] rfl, fun h => h ▸ cool_zero D _⟩

lemma Cool.kill (hx : Cool D d x) (l) (hd : d ≤ l.length) :
    word D l x = 0 := by
  rw [← List.take_append_drop (l.length - d) l, word_append, End.mul_apply,
    hx _ (by rw [List.length_drop]; omega), map_zero]

lemma Cool.mono (hx : Cool D m x) (h : m ≤ n) : Cool D n x :=
  fun l hl => hx.kill l (by omega)

lemma Cool.killed (hx : Cool D d x) : p.val ^ d • x = 0 := by
  rw [← word_replicate_none_apply D]
  exact hx _ (by simp)

lemma Cool.read (hx : Cool D d x) (l) :
    Cool D (d - l.length) (word D l x) := by
  intro v hv
  rw [← End.mul_apply, ← word_append]
  exact hx.kill _ (by rw [List.length_append]; omega)

lemma Cool.hit (hx : Cool D d x) (i) :
    Cool D (d-1) (letter D i x) := by simpa using hx.read [i]

lemma Cool.down (hx : Cool D d x) (i) : Cool D (d-1) (D i x) :=
  hx.hit (some i)

lemma Cool.mulP (hx : Cool D d x) : Cool D (d-1) (p.val • x) := by
  simpa [End.natCast_apply] using hx.hit none

lemma Cool.mulPow (hx : Cool D d x) (n : ℕ) : Cool D (d-n) (p.val ^ n • x) := by
  simpa only [word_replicate_none_apply, List.length_replicate] using hx.read (List.replicate n none)

lemma cool_add_iff :
    Cool D (m+n) x ↔ ∀ l : List (Option ι), l.length = n → Cool D m (word D l x) := by
  constructor
  · intro hx l hl
    exact (hx.read l).mono (by omega)
  · intro h l hl
    rw [← List.take_append_drop m l, word_append, End.mul_apply]
    exact h _ (by rw [List.length_drop]; omega) _ (List.length_take_of_le (by omega))

lemma cool_succ_iff :
    Cool D (n+1) x ↔ ∀ i, Cool D n (letter D i x) := by
  refine ⟨fun hx i => hx.hit i, fun h => cool_add_iff.mpr fun l hl => ?_⟩
  obtain ⟨i, rfl⟩ := List.length_eq_one_iff.mp hl
  simpa using h i

lemma cool_succ_iff' :
    Cool D (n+1) x ↔ Cool D n (p.val • x) ∧ ∀ i, Cool D n (D i x) := by
  simp [cool_succ_iff, Option.forall, End.natCast_apply]

lemma cool_one_iff :
    Cool D 1 x ↔ ∀ i, letter D i x = 0 := by simp [cool_succ_iff]

lemma cool_one_iff' :
    Cool D 1 x ↔ p.val • x = 0 ∧ ∀ i, D i x = 0 := by simp [cool_succ_iff']

lemma commute_letter (h : ∀ i, Commute g (D i)) (i) : Commute g (letter D i) := by
  cases i with
  | some j => exact h j
  | none => exact (Nat.cast_commute _ _).symm

lemma commute_word (h : ∀ i, Commute g (D i)) (l) : Commute g (word D l) := by
  apply Commute.list_prod_right
  simp +contextual [commute_letter h]

lemma commute_word_apply (h : ∀ i, Commute g (D i)) (l) (x : H) :
    g (word D l x) = word D l (g x) := by
  rw [← End.mul_apply, (commute_word h l).eq]; rfl

lemma Cool.map (hx : Cool D d x) (h : ∀ i, Commute g (D i)) : Cool D d (g x) := by
  intro l hl
  rw [← commute_word_apply h, hx l hl, map_zero]

section

variable {G : Type} [AddCommGroup G] [Module ℤ_[p] G] {E : κ → End ℤ_[p] G}


lemma Cool.transfer {y : G} (hx : Cool D d x) (R : H → G → Prop)
    (r : R x y) (rz : ∀ {y}, R 0 y → y = 0)
    (rp : ∀ {x y}, R x y → R (p.val • x) (p.val • y))
    (rd : ∀ {x y}, R x y → ∀ i, E i y = 0 ∨ ∃ j, R (D j x) (E i y)) :
    Cool E d y := by
  induction d generalizing x y with
  | zero =>
    obtain rfl := cool_zero_iff.mp hx
    exact cool_zero_iff.mpr (rz r)
  | succ d ih =>
    refine cool_succ_iff'.mpr ⟨ih hx.mulP (rp r), fun i => ?_⟩
    obtain h | ⟨j, hj⟩ := rd r i
    · rw [h]; exact cool_zero _ _
    · exact ih (hx.down j) hj

end

variable {M N : Submodule ℤ_[p] H}


def Holds (D : ι → End ℤ_[p] H) (M : Submodule ℤ_[p] H) : Prop :=
  ∀ i, ∀ ⦃x⦄, x ∈ M → D i x ∈ M

lemma Holds.inf (hM : Holds D M) (hN : Holds D N) : Holds D (M ⊓ N) :=
  fun i _ hx => ⟨hM i hx.1, hN i hx.2⟩

lemma Holds.hit (h : Holds D M) (i) (hx : x ∈ M) : letter D i x ∈ M := by
  cases i with
  | none => simpa [End.natCast_apply] using M.nsmul_mem hx p.val
  | some i => exact h i hx

lemma Holds.read (h : Holds D M) (l) (hx : x ∈ M) : word D l x ∈ M := by
  induction l with
  | nil => exact hx
  | cons i l ih => exact h.hit i ih

lemma holds_chill : Holds D (chill D d) :=
  fun i _ hx => ((mem_chill.mp hx).down i).mono (Nat.sub_le ..)

end OAI.NumberTheory.RankCircuits.XL.Iw
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Iw.Wind -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Iw

open Nat (Primes)
open Module (End)
open Auto

variable {p : Primes}
  {H : Type} [AddCommGroup H] [Module ℤ_[p] H]
  {ι κ : Type}

variable (W : Kq p →* End ℤ_[p] H) (J : ι → End ℤ_[p] H)


def kPieces (i : Fin 3) : End ℤ_[p] H :=
  W (gen p i) - 1


def FixedBall (n : ℕ) (x : H) : Prop := ∀ g ∈ ball p n, W g x = x

structure Spin : Prop where
  torsion (x : H) : ∃ n : ℕ, p.val ^ n • x = 0
  smooth (x : H) : ∃ n : ℕ, FixedBall W n x
  center (u : ℤ_[p]ˣ) (x : H) : W (GL2.scalar u) x = x


def gust : Fin 3 ⊕ ι → End ℤ_[p] H :=
  Sum.elim (kPieces W) (fun i => J i - 1)

structure Diamonds : Prop where
  pair (i j) : Commute (J i) (J j)
  wheel (i g) : Commute (J i) (W g)

@[simp] lemma gust_inl (i) : gust W J (.inl i) = kPieces W i := rfl
@[simp] lemma gust_inr (i) : gust W J (.inr i) = J i - 1 := rfl

variable {W J} {n d : ℕ} {x y : H} {M : Submodule ℤ_[p] H}
  {δ : End ℤ_[p] H}

lemma FixedBall.mono (hx : FixedBall W n x) {m} (e : n ≤ m) : FixedBall W m x :=
  fun g hg => hx g (ball_anti p e hg)

lemma FixedBall.eq_of (hx : FixedBall W n x) {a b} (h : a⁻¹ * b ∈ ball p n) :
    W b x = W a x := by
  calc
    _ = W (a * (a⁻¹ * b)) x := by rw [mul_inv_cancel_left]
    _ = _ := by rw [map_mul, End.mul_apply, hx _ h]

lemma FixedBall.wheel (hx : FixedBall W n x) (g) : FixedBall W n (W g x) := by
  intro a ha
  rw [← End.mul_apply, ← map_mul]
  apply hx.eq_of
  rw [irel_iff_res]
  have : Kq.res p n a = 1 := ha
  rw [map_mul, this, one_mul]

lemma Spin.extract (s : Spin W) (hp : 3 ≤ p.val) (x : H)
    {g} (hg : g ∈ ball p (n+2)) :
    ∃ v : Fin 3 → ℕ, (∀ i, p.val ^ n ∣ v i) ∧ W g x = W (genpow p v) x := by
  obtain ⟨m, hm⟩ := s.smooth x
  obtain ⟨v, hv, u, hu⟩ := genpow_cover_deep p hp m hg
  refine ⟨v, hv, ?_⟩
  rw [mul_assoc] at hu
  have := (hm.mono (show m ≤ m+2 by omega)).eq_of hu
  rwa [map_mul, End.mul_apply, s.center] at this

lemma fix_pow (h : δ x = x) (m : ℕ) : (δ ^ m) x = x := by
  induction m with
  | zero => rw [pow_zero]; rfl
  | succ m ih => rw [pow_succ, End.mul_apply, h, ih]

lemma Spin.fixed_iff (s : Spin W) (hp : 3 ≤ p.val) (n : ℕ) :
    FixedBall W (n+2) x ↔ ∀ i, (W (gen p i) ^ (p.val ^ n)) x = x := by
  refine ⟨fun h i => by rw [← map_pow]; exact h _ (gen_pow_mem p hp n i), ?_⟩
  intro h g hg
  obtain ⟨v, hv, e⟩ := s.extract hp x hg
  have hg' (i) : W (gen p i ^ v i) x = x := by
    obtain ⟨t, ht⟩ := hv i
    rw [map_pow, ht, pow_mul]; exact fix_pow (h i) t
  rw [e]
  simp only [genpow, map_mul, End.mul_apply, hg']

lemma kPieces_zero (i) :
    kPieces W i x = 0 ↔ W (gen p i) x = x := sub_eq_zero

lemma Spin.one (s : Spin W) (hp : 3 ≤ p.val) :
    Cool (kPieces W) 1 x ↔ p.val • x = 0 ∧ FixedBall W 2 x := by
  rw [cool_one_iff', s.fixed_iff hp 0]
  simp only [kPieces_zero, pow_zero, pow_one]

lemma gust_one :
    Cool (gust W J) 1 x ↔ Cool (kPieces W) 1 x ∧ ∀ i, J i x = x := by
  simp [cool_one_iff', End.one_apply, sub_eq_zero, and_assoc]

lemma Cool.shed (hx : Cool (gust W J) d x) : Cool (kPieces W) d x := by
  refine hx.transfer Eq rfl (fun h => h.symm) (fun h => congrArg _ h) ?_
  rintro _ _ rfl i
  exact Or.inr ⟨.inl i, rfl⟩

lemma commute_pieces (h : ∀ g, Commute δ (W g)) (i) : Commute δ (kPieces W i) :=
  (h _).sub_right (Commute.one_right δ)

lemma commute_gust (hw : ∀ g, Commute δ (W g)) (hj : ∀ i, Commute δ (J i))
    (i) : Commute δ (gust W J i) := by
  cases i with
  | inl i => exact commute_pieces hw i
  | inr i => exact (hj i).sub_right (Commute.one_right δ)

lemma Diamonds.commutes (h : Diamonds W J) (i j) : Commute (J i) (gust W J j) :=
  commute_gust (h.wheel i) (h.pair i) j

lemma Diamonds.keep (h : Diamonds W J) (i) (hx : J i x = x) (j) :
    J i (gust W J j x) = gust W J j x := by
  rw [← End.mul_apply, (h.commutes i j).eq, End.mul_apply, hx]

lemma Cool.blow (hx : Cool (kPieces W) d x) (h : Diamonds W J) (fix : ∀ i, J i x = x) :
    Cool (gust W J) d x := by
  refine hx.transfer (fun x y => x = y ∧ ∀ i, J i y = y) ⟨rfl, fix⟩ (fun h => h.1.symm) ?_ ?_
  · rintro _ _ ⟨rfl, hx⟩
    exact ⟨rfl, fun i => by rw [map_nsmul, hx]⟩
  · rintro _ _ ⟨rfl, hx⟩ (j|j)
    · exact Or.inr ⟨j, rfl, fun i => h.keep i (hx i) _⟩
    · exact Or.inl (sub_eq_zero.mpr (hx j))

lemma holds_pieces (hw : ∀ g, ∀ ⦃x⦄, x ∈ M → W g x ∈ M) : Holds (kPieces W) M :=
  fun _ _ hx => M.sub_mem (hw _ hx) hx

lemma holds_gust (hw : ∀ g, ∀ ⦃x⦄, x ∈ M → W g x ∈ M)
    (hj : Holds J M) : Holds (gust W J) M := by
  rintro (i|i) x hx
  · exact holds_pieces hw i hx
  · exact M.sub_mem (hj i hx) hx

end OAI.NumberTheory.RankCircuits.XL.Iw
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Classic.Signal -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic
open Nat (Primes)
open Filter Auto

variable (p : Primes)
variable {X : Type} [AddCommGroup X] [DistribMulAction GA X]
  [Module ℤ_[p] X] [SMulCommClass GA ℤ_[p] X]

def wheel : Kq p →* Module.End ℤ_[p] X where
  toFun g := {
    toFun := (hereK p g • ·)
    map_add' := smul_add _
    map_smul' := smul_comm _ }
  map_one' := LinearMap.ext fun _ => by simp
  map_mul' g h := LinearMap.ext fun _ => by simp [mul_smul]

@[simp] theorem wheel_apply (g : Kq p) (x : X) : wheel p g x = hereK p g • x := rfl

def Short (N d : ℕ) (x : X) : Prop :=
  (∀ q, q ≠ p → Stable q (Level.full N q) x) ∧
    (Stable p (Level.full N p) x ∨ Iw.Cool (Iw.kPieces (wheel p)) d x)

def Signal (t : Primes → ℤ_[p]) : Prop :=
  Diagnostic p t ∧
  ∃ N B C : ℕ, N ≠ 0 ∧ ∀ r : ℕ, 0 < r → ∃ x : SymH p t,
    Short p N (C*r) x ∧ p.val^r • x = 0 ∧ p.val^(r-1) • x ≠ 0 ∧
    ∀ q : Primes, B < q.val → Hec q x = t q • x

end OAI.NumberTheory.RankCircuits.XL.Classic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Classic.Atlas -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic

open Filter


structure Atlas where
  good : Nat.Primes → Prop
  trace : Nat.Primes → ℤ
  often : ∀ᶠ q in cofinite, good q
  hasse (q) : trace q ^ 2 ≤ 4 * (q : ℤ)
  bad (q) : ¬good q → |trace q| ≤ 1


def Rough (B n : ℕ) : Prop := ∀ q : Nat.Primes, q.val ∣ n → B < q.val

open Classical in
noncomputable instance (B n) : Decidable (Rough B n) := propDecidable _

namespace Atlas
variable (A : Atlas)

open Classical in
def det (q : Nat.Primes) : ℤ := if A.good q then q else 0

open Polynomial in
def poly (q : Nat.Primes) : ℤ[X] := 1 - C (A.trace q) * X + C (A.det q) * X ^ 2

def pp (q : Nat.Primes) : ℕ → ℤ
  | 0 => 1
  | 1 => A.trace q
  | k+2 => A.trace q * pp q (k+1) - A.det q * pp q k

def coeff (n : ℕ) : ℤ :=
  if n = 0 then 0 else ∏ᶠ q : Nat.Primes, A.pp q (n.factorization q)

def cut (B n : ℕ) : ℤ := if Rough B n then A.coeff n else 0

end Atlas
end OAI.NumberTheory.RankCircuits.XL.Classic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Classic.Stages -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic

open CongruenceSubgroup UpperHalfPlane


def Score (f : ℍ → ℂ) (a : ℕ → ℂ) : Prop :=
  ∀ z : ℍ, HasSum (fun n ↦ a n * (Function.Periodic.qParam 1 z) ^ n) (f z)

def Records (N : ℕ) (a : ℕ → ℂ) : Prop :=
  ∃ f : ModularForm Γ(N) 2, Score f a

namespace Atlas


def WeakMod (A : Atlas) : Prop :=
  ∃ B N : ℕ, 0 < N ∧ Records N (fun n => A.cut B n)

open OAI.NumberTheory.Transcendence.MixedTate.Modular (fricke)


structure StrongAt (A : Atlas) (N : ℕ) : Prop where
  pos : 0 < N
  good (q) : A.good q ↔ N.factorization q.val = 0
  bad (q) : ¬A.good q → (A.trace q ≠ 0 ↔ N.factorization q.val = 1)
  cusp : ∃ f : CuspForm (Gamma0 N) 2, Score f (fun n => A.coeff n) ∧
    (fricke N f = f ∨ fricke N f = -(f : ℍ → ℂ))

def Strong (A : Atlas) : Prop := ∃ N, A.StrongAt N

end Atlas
end OAI.NumberTheory.RankCircuits.XL.Classic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Classic.Reverie -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic
open Nat (Primes)
open Filter Auto

class Reverie : Prop where
  weak {A : Atlas} {p : Primes} {t : Primes → ℤ_[p]} :
    2 < p.val → Signal p t → (∀ᶠ q in cofinite, t q = A.trace q) → A.WeakMod

end OAI.NumberTheory.RankCircuits.XL.Classic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Classic.Tone -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic

open CongruenceSubgroup ModularForm UpperHalfPlane MatrixGroups
open OAI.NumberTheory.Transcendence.MixedTate.Modular
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve
open scoped Manifold

structure InTune (f : ℍ → ℂ) : Prop where
  holo : MDiff f
  bdd : Bounded 2 f
  level : ∃ N : ℕ, NeZero N ∧ InvAt 2 Γ(N) f

variable {N : ℕ}

namespace InTune
variable {f g : ℍ → ℂ}

theorem of_gamma [NeZero N] (f : ModularForm Γ(N) 2) : InTune f :=
  ⟨f.holo', bounded f, N, inferInstance, fixed f⟩

theorem zero : InTune 0 :=
  of_gamma (N := 1) 0

theorem add (hf : InTune f) (hg : InTune g) : InTune (f + g) := by
  obtain ⟨M, hM, hi⟩ := hf.level
  obtain ⟨N, hN, hj⟩ := hg.level
  exact of_gamma (N := M*N) <|
    bundle (hi.mono (gamma_le (dvd_mul_right ..))) hf.holo hf.bdd +
    bundle (hj.mono (gamma_le (dvd_mul_left ..))) hg.holo hg.bdd

theorem smul (hf : InTune f) (c : ℂ) : InTune (c • f) := by
  obtain ⟨M, hM, hi⟩ := hf.level
  exact of_gamma (c • bundle hi hf.holo hf.bdd)

open ConjAct
open scoped Pointwise in
theorem slash (hf : InTune f) (g : G) : InTune (f ∣[(2:ℤ)] g) := by
  
  obtain ⟨M, hM, hi⟩ := hf.level
  obtain ⟨N, hN, d⟩ := exists_deeper M g
  have ar : (toConjAct (toReal g)⁻¹ • (Γ(M) : Subgroup (GL (Fin 2) ℝ))).IsArithmetic := by
    rw [← map_inv]
    exact Subgroup.IsArithmetic.conj _ g⁻¹
  let f' := ModularForm.translate (bundle hi hf.holo hf.bdd) (toReal g)
  exact ⟨f'.holo', bounded f', N, hN, hi.slash d⟩

def space : Submodule ℂ (ℍ → ℂ) where
        carrier := { f | InTune f }
        zero_mem' := zero
  /- -/ add_mem' := add
        smul_mem' c _ h := smul h c

end InTune

def Tone : Type := InTune.space

namespace Tone

instance : AddCommGroup Tone := inferInstanceAs (AddCommGroup InTune.space)
instance : Module ℂ Tone := inferInstanceAs (Module ℂ InTune.space)

def val : Tone →ₗ[ℂ] (ℍ → ℂ) := InTune.space.subtype

theorem val_inj : Function.Injective val := InTune.space.subtype_injective

theorem tuned (f : Tone) : InTune f.val := f.2

def slash (f : Tone) (g : G) : Tone := ⟨_, f.tuned.slash g⟩

@[simp] theorem val_slash (f : Tone) (g : G) :
    val (slash f g) = f.val ∣[(2:ℤ)] g := rfl

variable {Γ : Subgroup SL(2, ℤ)} {f g : Tone}

abbrev At (f : Tone) (Γ : Subgroup SL(2, ℤ)) : Prop := InvAt 2 Γ f.val

def form (f : Tone) (hf : f.At Γ) : ModularForm Γ 2 := bundle hf f.tuned.holo f.tuned.bdd

@[simp] theorem coe_form (hf : f.At Γ) : ⇑(f.form hf) = f.val := rfl

theorem level (f : Tone) : ∃ N : ℕ, NeZero N ∧ f.At Γ(N) := f.tuned.level

theorem at_zero : (0 : Tone).At Γ := InvAt.zero
theorem At.add (hf : f.At Γ) (hg : g.At Γ) : (f+g).At Γ := InvAt.add hf hg
theorem At.sub (hf : f.At Γ) (hg : g.At Γ) : (f-g).At Γ := InvAt.sub hf hg
theorem At.smul (hf : f.At Γ) (c : ℂ) : (c • f).At Γ := InvAt.smul hf c

def ofGamma [NeZero N] (f : ModularForm Γ(N) 2) : Tone := ⟨_, InTune.of_gamma f⟩

theorem at_ofGamma [NeZero N] (f : ModularForm Γ(N) 2) :
    (ofGamma f).At Γ(N) := fixed f

theorem ofForm [NeZero N] {Γ : Subgroup SL(2, ℤ)}
    [(Γ : Subgroup (GL (Fin 2) ℝ)).IsArithmetic]
    (hi : Γ(N) ≤ Γ) (f : ModularForm Γ 2) :
    ∃ t : Tone, t.val = f ∧ t.At Γ :=
  ⟨⟨f, f.holo', bounded f, N, inferInstance, (fixed f).mono hi⟩, rfl, fixed f⟩

def Cusp (f : Tone) : Prop := Global 2 f.val

namespace Cusp

theorem zero : (0 : Tone).Cusp := Global.zero
theorem add (hf : f.Cusp) (hg : g.Cusp) : (f+g).Cusp := Global.add hf hg
theorem sub (hf : f.Cusp) (hg : g.Cusp) : (f-g).Cusp := Global.sub hf hg
theorem smul (hf : f.Cusp) (c : ℂ) : (c • f).Cusp := Global.smul hf c
theorem slash (hf : f.Cusp) (g : G) : (f.slash g).Cusp := Global.slash hf g

end Cusp

def cuspSpace : Submodule ℂ Tone where
        carrier := {f | f.Cusp}
        zero_mem' := Cusp.zero
  /- -/ add_mem' := Cusp.add
        smul_mem' c _ h := Cusp.smul h c

def cuspForm (f : Tone) (hf : f.At Γ) (hc : f.Cusp) : CuspForm Γ 2 :=
  Global.bundle hc hf

@[simp] theorem coe_cuspForm (hf : f.At Γ) (hc : f.Cusp) :
    ⇑(f.cuspForm hf hc) = f.val := rfl

theorem cusp_iff : f.Cusp ↔ Decays 2 f.val := by
  obtain ⟨N, hN, hi⟩ := f.level
  exact ⟨fun hc => decays (f.cuspForm hi hc),
    fun hd => of_gamma (bundleCusp hi f.tuned.holo hd)⟩

theorem Cusp.infty (hf : f.Cusp) : IsZeroAtImInfty f.val := by
  simpa using cusp_iff.mp hf 1

open Filter Topology

theorem tends (f : Tone) : Tendsto f.val atImInfty (𝓝 (valueAtInfty f.val)) := by
  obtain ⟨N, hN, hi⟩ := f.level
  obtain ⟨c, hc, h⟩ := ModularFormClass.exp_decay_sub_atImInfty' (f.form hi)
  rw [coe_form] at h
  have hτ : Tendsto UpperHalfPlane.im atImInfty atTop := tendsto_comap
  have hz := h.trans_tendsto <| Real.tendsto_exp_atBot.comp <|
    hτ.const_mul_atTop_of_neg (neg_lt_zero.mpr hc)
  simpa using hz.add_const (valueAtInfty f.val)

def lim : Tone →ₗ[ℂ] ℂ where
  toFun f := valueAtInfty f.val
  map_add' f g := tendsto_nhds_unique (tends (f+g)) (f.tends.add g.tends)
  map_smul' c f := tendsto_nhds_unique (tends (c • f)) (f.tends.const_smul c)

theorem zeroAt_iff : IsZeroAtImInfty f.val ↔ lim f = 0 :=
  ⟨fun h => h.valueAtInfty_eq_zero,
    fun h => (show Tendsto f.val atImInfty (𝓝 0) by rw [← h]; exact f.tends)⟩

theorem lim_slash_B (f : Tone) {a d : ℚ} (h : 0 < a * d) (b : ℚ) :
    lim (f.slash (Bmat a b d)) = lim f * a / d := by
  refine tendsto_nhds_unique (tends _) ?_
  simp only [val_slash]
  have hz : (toReal (Bmat a b d)).val 1 0 = 0 := by
    rw [toReal_apply, val_B h]; simp
  refine (((f.tends.comp (tendsto_smul_atImInfty hz)).mul_const _).div_const _).congr ?_
  intro z
  rw [slash_B h, Function.comp_apply, show (2:ℤ)-1 = 1 by rfl, zpow_one]

end Tone
end OAI.NumberTheory.RankCircuits.XL.Classic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Classic.Score -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic

open CongruenceSubgroup ModularForm UpperHalfPlane MatrixGroups
open OAI.NumberTheory.Transcendence.MixedTate.Modular
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve

variable {a b : ℕ → ℂ} {N : ℕ}

namespace Score
variable {f g : ℍ → ℂ}

theorem unique_form (hf : Score f a) (hg : Score g a) : f = g :=
  funext fun z => (hf z).unique (hg z)

theorem zero : Score 0 0 := by
  intro z
  simp

theorem add (hf : Score f a) (hg : Score g b) : Score (f+g) (a+b) := by
  intro z
  simp only [Pi.add_apply, add_mul]
  exact (hf z).add (hg z)

theorem sub (hf : Score f a) (hg : Score g b) : Score (f-g) (a-b) := by
  intro z
  simp only [Pi.sub_apply, sub_mul]
  exact (hf z).sub (hg z)

theorem smul (hf : Score f a) (c : ℂ) : Score (c • f) (c • a) := by
  intro z
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact (hf z).mul_left c

theorem sum {ι : Type*} {f : ι → ℍ → ℂ} {a : ι → ℕ → ℂ}
    (h : ∀ i, Score (f i) (a i)) (s : Finset ι) :
    Score (∑ i ∈ s, f i) (∑ i ∈ s, a i) :=
  by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using zero
    | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi]; exact add (h i) ih

open scoped Real

theorem shift (hf : Score f a) (b : ℚ) :
    Score (f ∣[(2:ℤ)] Umat b) (fun n => a n * Complex.exp (2*π*Complex.I*b)^n) := by
  intro z
  rw [slash_U]
  refine (hf _).congr_fun fun n => ?_
  rw [smul_U, Function.Periodic.qParam, Function.Periodic.qParam]
  simp only [Complex.ofReal_one, div_one]
  rw [mul_assoc, mul_comm (Complex.exp _ ^ n), ← mul_pow, mul_add, Complex.exp_add]

theorem gamma1 (hf : Score f a) (hi : InvAt 2 Γ(N) f) : InvAt 2 (Gamma1 N) f := by
  intro γ hγ
  let n := γ.val 0 1
  have hr : red N γ = red N (ModularGroup.T ^ n) := by
    obtain ⟨ha, hd, hc⟩ := (Gamma1_mem ..).mp hγ
    apply Subtype.ext
    ext i j
    rw [red_apply, red_apply, ModularGroup.coe_T_zpow]
    fin_cases i <;> fin_cases j <;> simp [ha, hd, hc, n]
  rw [hi.congr_red hr, ← slash_qsl, qsl_T_zpow]
  have he : Complex.exp (2*π*Complex.I*n) = 1 := by
    rw [mul_comm _ (n : ℂ), Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
  exact unique_form (by simpa [he] using hf.shift n) hf

end Score

namespace Tone

private def playable : Submodule ℂ Tone where
        carrier := {f | ∃ a, Score f.val a}
        zero_mem' := ⟨_, Score.zero⟩
  /- -/ add_mem' := by rintro _ _ ⟨_, hf⟩ ⟨_, hg⟩; exact ⟨_, hf.add hg⟩
        smul_mem' := by rintro c _ ⟨_, hf⟩; exact ⟨_, hf.smul c⟩

variable {f : Tone}

theorem unique_notes (ha : Score f.val a) :
    (fun n => (qExpansion 1 f.val).coeff n) = a := by
  obtain ⟨N, hN, hi⟩ := f.level
  let mf := f.form (ha.gamma1 hi)
  exact funext fun n => (ModularFormClass.qExpansion_coeff_unique
    (f := mf) one_pos (one_period N) ha n).symm

theorem pitch_exists :
    ∃ p : Tone →ₗ[ℂ] (ℕ → ℂ), ∀ (f : Tone) a, Score f.val a → p f = a := by
  let p (f : Tone) (n : ℕ) := (qExpansion 1 f.val).coeff n
  have score (f : playable) : Score (val f) (p f) := by
    obtain ⟨_, h⟩ := f.property
    unfold p
    rw [unique_notes h]
    exact h
  let l : playable →ₗ[ℂ] (ℕ → ℂ) :=
    { toFun := fun f => p f
      map_add' := fun f g => unique_notes ((score f).add (score g))
      map_smul' := fun c f => unique_notes ((score f).smul c) }
  obtain ⟨L, hL⟩ := LinearMap.exists_extend l
  refine ⟨L, fun f a ha => ?_⟩
  have h : f ∈ playable := ⟨a, ha⟩
  exact (DFunLike.congr_fun hL ⟨f,h⟩).trans (unique_notes ha)


def notes : Tone →ₗ[ℂ] (ℕ → ℂ) := pitch_exists.choose

theorem plays (ha : Score f.val a) : f.notes = a := pitch_exists.choose_spec _ _ ha

theorem score (hf : f.At (Gamma1 N)) : Score f.val f.notes := by
  have h : Score f.val (fun n => (qExpansion 1 f.val).coeff n) :=
    hasSum_qExpansion one_pos (by simpa [Period] using period_of_gamma1 hf)
      f.tuned.holo f.tuned.bdd.infty
  rw [plays h]; exact h

theorem notes_eq (hf : f.At (Gamma1 N)) (n : ℕ) :
    f.notes n = (qExpansion 1 f.val).coeff n :=
  congrFun (unique_notes (score hf)).symm n

theorem notes_zero (hf : f.At (Gamma1 N)) : f.notes 0 = lim f := by
  have hp := period_of_gamma1 hf
  unfold Period at hp
  rw [Nat.cast_one] at hp
  rw [notes_eq hf]
  exact qExpansion_coeff_zero one_pos
    (analyticAt_cuspFunction_zero one_pos hp f.tuned.holo f.tuned.bdd.infty) hp

end Tone

theorem records_iff [NeZero N] :
    Records N a ↔ ∃ f : Tone, f.At (Gamma1 N) ∧ f.notes = a := by
  constructor
  · rintro ⟨g, hs⟩
    let f := Tone.ofGamma g
    exact ⟨f, hs.gamma1 (Tone.at_ofGamma g), Tone.plays hs⟩
  · rintro ⟨f, hi, rfl⟩
    exact ⟨f.form (hi.mono (gamma_le_gamma1 N)), Tone.score hi⟩

def repertoire : Submodule ℂ (ℕ → ℂ) where
        carrier := { a | ∃ f : Tone, Score f.val a }
        zero_mem' := ⟨0, Score.zero⟩
  /- -/ add_mem' := by rintro _ _ ⟨f,h⟩ ⟨g,k⟩; exact ⟨f+g, h.add k⟩
        smul_mem' := by rintro c _ ⟨f,h⟩; exact ⟨c • f, h.smul c⟩

theorem mem_repertoire : a ∈ repertoire ↔ ∃ N, 0 < N ∧ Records N a := by
  constructor
  · rintro ⟨f, hs⟩
    obtain ⟨N, hN, hi⟩ := f.level
    exact ⟨N, NeZero.pos _, f.form hi, hs⟩
  · rintro ⟨N,hN,g,hs⟩
    let : NeZero N := ⟨hN.ne'⟩
    exact ⟨Tone.ofGamma g, hs⟩

theorem Atlas.weakMod_iff (A : Atlas) :
    A.WeakMod ↔ ∃ B, (fun n => (A.cut B n : ℂ)) ∈ repertoire :=
  exists_congr fun _ => mem_repertoire.symm

end OAI.NumberTheory.RankCircuits.XL.Classic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Classic.Stretch -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic

open CongruenceSubgroup ModularForm UpperHalfPlane MatrixGroups
open OAI.NumberTheory.Transcendence.MixedTate.Modular
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve
open scoped Real

variable {f : ℍ → ℂ} {a : ℕ → ℂ} {m : ℕ}

theorem score_at_stretch (hm : 0 < m) (z : ℍ) :
    let z' := toReal (Vmat m) • z
    HasSum (fun n => (if m ∣ n then a (n/m) else 0) * (Function.Periodic.qParam 1 z)^n) (f z') ↔
    HasSum (fun n => a n * (Function.Periodic.qParam 1 z')^n) (f z') := by
  have h : Function.Injective (fun n => m*n) := fun _ _ => Nat.eq_of_mul_eq_mul_left hm
  dsimp
  rw [← h.hasSum_iff]
  · apply iff_of_eq
    congr 1
    funext n
    rw [Function.comp_apply, ite_eq_left (dvd_mul_right ..), Nat.mul_div_cancel_left _ hm,
      smul_V hm, pow_mul, Function.Periodic.qParam, Function.Periodic.qParam,
      ← Complex.exp_nat_mul]
    ring_nf
  · intro n hn
    rw [ite_eq_right, zero_mul]
    exact fun ⟨k,hk⟩ => hn ⟨k,hk.symm⟩

theorem score_stretch (hm : 0 < m) :
    Score (fun z => f (toReal (Vmat m) • z)) (fun n => if m ∣ n then a (n/m) else 0) ↔
      Score f a := by
  constructor
  · intro h z
    have hh := (score_at_stretch hm _ (a := a) (f := f)).mp (h ((toReal (Vmat m))⁻¹ • z))
    simpa only [smul_inv_smul] using hh
  · intro h z
    exact (score_at_stretch hm z).mpr (h _)

theorem score_smul {c : ℂ} (hc : c ≠ 0) :
    Score (c • f) (c • a) ↔ Score f a :=
  ⟨fun h => by simpa only [inv_smul_smul₀ hc] using h.smul c⁻¹, fun h => h.smul c⟩

theorem score_v (hm : 0 < m) :
    Score (f ∣[(2:ℤ)] Vmat m) (fun n => if m ∣ n then (m : ℂ)*a (n/m) else 0) ↔
      Score f a := by
  rw [← score_stretch hm (f := f),
    ← score_smul (show (m:ℂ) ≠ 0 by exact_mod_cast hm.ne') (f := fun z => f (toReal (Vmat m) • z))]
  apply iff_of_eq
  congr 1
  · funext z
    rw [Pi.smul_apply, smul_eq_mul, slash_V hm, show (2:ℤ)-1 = 1 by rfl, zpow_one, mul_comm]
  · funext n
    rw [Pi.smul_apply, smul_eq_mul]
    split <;> simp

theorem v_shift (hm : 0 < m) (i : ℚ) :
    (Bmat m i 1)⁻¹ * Vmat m = Umat (-i / m) := by
  rw [inv_mul_eq_iff_eq_mul]
  apply Units.ext
  have hn : (m:ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [val_V hm, Units.val_mul, val_U, val_B (by positivity)]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  field_simp
  ring

open scoped Fin.CommRing in
theorem exp_sum (hm : 0 < m) (n : ℕ) :
    ∑ i : Fin m, Complex.exp (2*π*Complex.I*((-i.val / m : ℚ) : ℂ))^n =
      if m ∣ n then (m : ℂ) else 0 := by
  let : NeZero m := ⟨hm.ne'⟩
  calc
    _ = ∑ i : ZMod m, ZMod.stdAddChar (i * -(n : ZMod m)) := by
      refine Fintype.sum_equiv (ZMod.finEquiv m).toEquiv _ _ fun i => ?_
      have hi : ZMod.finEquiv m i = (i.val : ZMod m) :=
        calc _ = ZMod.finEquiv m (i.val : Fin m) := by simp
             _ = _ := map_natCast ..
      dsimp
      have hh := ZMod.stdAddChar_coe (N := m) (i.val * -(n : ℤ))
      push_cast at hh ⊢
      rw [hi, hh, ← Complex.exp_nat_mul]
      ring_nf
    _ = _ := by
      rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar m)]
      simp [ZMod.natCast_eq_zero_iff]

theorem Score.mean (hs : Score f a) (hm : 0 < m) :
    Score (∑ i : Fin m, f ∣[(2:ℤ)] (Bmat m i.val 1)⁻¹) (fun n => a (m*n)) := by
  rw [← score_v hm, SlashAction.sum_slash]
  simp_rw [← SlashAction.slash_mul, v_shift hm]
  convert Score.sum (fun i : Fin m => hs.shift (-i.val / m)) Finset.univ using 1
  funext n
  rw [Finset.sum_apply, ← Finset.mul_sum, exp_sum hm]
  split
  · next h => rw [Nat.mul_div_cancel' h, mul_comm]
  · rw [mul_zero]


theorem un_stretch (N : ℕ) [NeZero N] (hm : 0 < m) :
    ∃ K : ℕ, 0 < K ∧ ∀ a : ℕ → ℂ,
      Records N (fun n => if m ∣ n then a (n/m) else 0) → Records K a := by
  obtain ⟨K,hK,d⟩ := exists_deeper N (Vmat m)⁻¹
  refine ⟨K, NeZero.pos _, ?_⟩
  rintro a ⟨g,hg⟩
  let t := Tone.ofGamma g
  let v := ((m : ℂ) • t).slash (Vmat m)⁻¹
  have hi : v.At Γ(K) := ((Tone.at_ofGamma g).smul (m : ℂ)).slash d
  refine ⟨v.form hi, ?_⟩
  rw [Tone.coe_form, ← score_v hm]
  dsimp only [v]
  rw [Tone.val_slash, ← SlashAction.slash_mul, inv_mul_cancel, SlashAction.slash_one,
    map_smul]
  change Score ((m : ℂ) • (g : ℍ → ℂ)) _
  convert hg.smul m using 1
  funext n
  rw [Pi.smul_apply, smul_eq_mul]
  split <;> simp

end OAI.NumberTheory.RankCircuits.XL.Classic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Classic.Notes -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic

variable {B m n : ℕ}

theorem Rough.mono {B' : ℕ} (h : Rough B n) (hb : B' ≤ B) : Rough B' n :=
  fun q hq => hb.trans_lt (h q hq)

theorem Rough.dvd (h : Rough B n) (hd : m ∣ n) : Rough B m :=
  fun q hq => h q (hq.trans hd)

theorem Rough.mul (hm : Rough B m) (hn : Rough B n) : Rough B (m*n) :=
  fun q hq => (q.2.dvd_mul.mp hq).elim (hm q) (hn q)

theorem rough_mul : Rough B (m*n) ↔ Rough B m ∧ Rough B n :=
  ⟨fun h => ⟨h.dvd (dvd_mul_right ..), h.dvd (dvd_mul_left ..)⟩,
    fun h => h.1.mul h.2⟩

theorem rough_prime (q : Nat.Primes) : Rough B q.val ↔ B < q.val :=
  ⟨fun h => h _ (dvd_refl q.val),
    fun h ℓ hd => (Nat.prime_dvd_prime_iff_eq ℓ.2 q.2).mp hd ▸ h⟩

theorem rough_one (B : ℕ) : Rough B 1 :=
  fun q hd => (q.2.not_dvd_one hd).elim

theorem rough_all (n) : Rough 0 n := fun q _ => q.2.pos

theorem Rough.div (h : Rough B n) (hd : m ∣ n) : Rough B (n/m) :=
  h.dvd (Nat.div_dvd_of_dvd hd)

theorem rough_div_iff {q : Nat.Primes} (hq : B < q.val) (hd : q.val ∣ n) :
    Rough B (n/q.val) ↔ Rough B n :=
  ⟨fun h => Nat.mul_div_cancel' hd ▸ ((rough_prime q).2 hq).mul h, fun h => h.div hd⟩


theorem rough_rec {P : ℕ → Prop} (base : P 1)
    (step : ∀ (q : Nat.Primes), B < q.val → ∀ m : ℕ, 0 < m → Rough B m → P m →
      (q.val ∣ m → P (m / q.val)) → P (q.val * m))
    (hn : 0 < n) (hr : Rough B n) : P n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases he : n = 1
    · exact he ▸ base
    obtain ⟨l, hl, hd⟩ := Nat.exists_prime_and_dvd he
    have hp := Nat.div_pos (Nat.le_of_dvd hn hd) hl.pos
    have ht := Nat.div_lt_self hn hl.one_lt
    have hm := hr.div hd
    rw [← Nat.mul_div_cancel' hd]
    exact step ⟨l, hl⟩ (hr ⟨l, hl⟩ hd) _ hp hm (ih _ ht hp hm)
      fun hd' => ih _ ((Nat.div_le_self ..).trans_lt ht)
        (Nat.div_pos (Nat.le_of_dvd hp hd') hl.pos) (hm.div hd')

namespace Atlas
variable (A : Atlas)
open Filter

@[simp] theorem pp_zero (q) : A.pp q 0 = 1 := by rw [pp]
@[simp] theorem pp_one (q) : A.pp q 1 = A.trace q := by rw [pp]
@[simp] theorem coeff_zero : A.coeff 0 = 0 := by rw [coeff, ite_eq_left rfl]
@[simp] theorem coeff_one : A.coeff 1 = 1 := by simp [coeff]

theorem pp_fin (n : ℕ) :
    Function.HasFiniteMulSupport (fun q => A.pp q (n.factorization q.val)) := by
  change ∀ᶠ q in cofinite, _ = 1
  exact (large_val n).mono fun q h => by rw [Nat.factorization_eq_zero_of_lt h, pp_zero]

theorem coeff_pp (q : Nat.Primes) (k : ℕ) : A.coeff (q.val ^ k) = A.pp q k := by
  rw [coeff, ite_eq_right (pow_ne_zero _ q.2.ne_zero), finprod_eq_single _ q]
  · rw [q.2.factorization_pow, Finsupp.single_eq_same]
  intro r hr
  rw [q.2.factorization_pow, Finsupp.single_eq_of_ne, pp_zero]
  exact fun h => hr (Subtype.ext h)

theorem coeff_prime (q) : A.coeff q.val = A.trace q := by
  simpa only [pow_one, pp_one] using A.coeff_pp q 1

theorem coeff_mul (h : m.Coprime n) : A.coeff (m*n) = A.coeff m * A.coeff n := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [coeff, coeff, coeff, ite_eq_right hm, ite_eq_right hn, ite_eq_right (mul_ne_zero hm hn),
    ← finprod_mul_distrib (A.pp_fin m) (A.pp_fin n)]
  refine finprod_congr fun q => ?_
  rw [Nat.factorization_mul_apply_of_coprime h]
  by_cases hd : q.val ∣ m
  · have hd' : ¬ q.val ∣ n := by
      intro h'
      exact q.2.not_dvd_one (h.gcd_eq_one ▸ Nat.dvd_gcd hd h')
    rw [Nat.factorization_eq_zero_of_not_dvd hd', add_zero, pp_zero, mul_one]
  · rw [Nat.factorization_eq_zero_of_not_dvd hd, zero_add, pp_zero, one_mul]

theorem coeff_rec (q : Nat.Primes) (n : ℕ) :
    A.coeff (q.val * n) =
      A.trace q * A.coeff n - if q.val ∣ n then A.det q * A.coeff (n/q.val) else 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn q.val q.2.ne_one
  have h := q.2.coprime_iff_not_dvd.mpr hm
  have he k : A.coeff (q.val ^ k * m) = A.pp q k * A.coeff m := by
    rw [A.coeff_mul (h.pow_left k), coeff_pp]
  rw [← mul_assoc, ← pow_succ', he, he]
  cases k with
  | zero =>
    rw [pp_one, pp_zero, pow_zero, one_mul, one_mul, ite_eq_right hm, sub_zero]
  | succ k =>
    rw [pow_succ', mul_assoc, ite_eq_left (dvd_mul_right ..),
      Nat.mul_div_cancel_left _ q.2.pos, he, pp]
    ring

@[simp] theorem cut_zero (B) : A.cut B 0 = 0 := by simp [cut]
@[simp] theorem cut_one (B) : A.cut B 1 = 1 := by simp [cut, rough_one]

theorem cut_prime (q : Nat.Primes) (hq : B < q.val) : A.cut B q.val = A.trace q := by
  rw [cut, ite_eq_left ((rough_prime q).2 hq), coeff_prime]

theorem cut_rec (q : Nat.Primes) (hq : B < q.val) (n : ℕ) :
    A.cut B (q.val * n) =
      A.trace q * A.cut B n - if q.val ∣ n then A.det q * A.cut B (n/q.val) else 0 := by
  simp only [cut, rough_mul, (rough_prime q).2 hq, true_and, coeff_rec]
  by_cases h : q.val ∣ n
  · simp only [ite_eq_left h, rough_div_iff hq h]
    split
    · rfl
    · simp
  · rw [ite_eq_right h, ite_eq_right h]
    split
    · rfl
    · simp

theorem cut_rec_good (q : Nat.Primes) (hq : B < q.val) (hg : A.good q) (n : ℕ) :
    A.cut B (q.val * n) =
      A.trace q * A.cut B n - if q.val ∣ n then (q.val : ℤ) * A.cut B (n/q.val) else 0 := by
  rw [A.cut_rec q hq, det, ite_eq_left hg]


theorem hear {V : Type*} [AddCommGroup V] (a : ℕ → V)
    (ha : ∀ q : Nat.Primes, B < q.val → ∀ m : ℕ, 0 < m → Rough B m →
      a (q.val * m) = A.trace q • a m - if q.val ∣ m then A.det q • a (m/q.val) else 0)
    (hn : 0 < n) (hr : Rough B n) :
    a n = A.coeff n • a 1 := by
  refine rough_rec (P := fun n => a n = A.coeff n • a 1) ?_ ?_ hn hr
  · rw [coeff_one, one_smul]
  intro q hq m hm hr' ih ih'
  rw [ha q hq m hm hr', ih, coeff_rec, sub_smul, mul_smul]
  split
  · next h => rw [ih' h, mul_smul]
  · rw [zero_smul]

end Atlas
end OAI.NumberTheory.RankCircuits.XL.Classic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Classic.Growth -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic

namespace Atlas
variable (A : Atlas)

theorem trace_bound (q : Nat.Primes) : |(A.trace q : ℝ)| ≤ 2 * √(q : ℝ) := by
  rw [← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs, mul_pow, Real.sq_sqrt (by positivity)]
  norm_num
  exact_mod_cast A.hasse q

private theorem invariant (q : Nat.Primes) (k : ℕ) :
    (A.pp q (k+1)) ^ 2 - A.trace q * A.pp q (k+1) * A.pp q k + A.det q * (A.pp q k)^2 =
      A.det q ^ (k+1) := by
  induction k with
  | zero =>
    rw [pp_one, pp_zero]
    ring
  | succ k ih =>
    rw [pow_succ (A.det q) (k+1), ← ih, pp]
    ring

theorem pp_midpoint (q : Nat.Primes) (h : A.good q) (k : ℕ) :
    |(A.pp q (k+1) : ℝ) - A.trace q / (2 : ℝ) * A.pp q k| ≤ √(q : ℝ) ^ (k+1) := by
  rw [← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs, pow_right_comm,
    Real.sq_sqrt (by positivity)]
  have he := congrArg (Int.cast (R := ℝ)) (invariant A q k)
  rw [det, ite_eq_left h] at he
  push_cast at he
  have ht : (A.trace q : ℝ)^2 ≤ 4 * (q : ℝ) := by exact_mod_cast A.hasse q
  linear_combination he + ((A.pp q k : ℝ)^2 / 4) * ht

theorem pp_bad (q) (h : ¬A.good q) (k : ℕ) : A.pp q k = A.trace q ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [pp, ih, det, ite_eq_right h, zero_mul, sub_zero, ← pow_succ']

theorem pp_bound (q : Nat.Primes) (k : ℕ) :
    |(A.pp q k : ℝ)| ≤ (k + 1 : ℝ) * √(q : ℝ) ^ k := by
  by_cases h : A.good q
  · induction k with
    | zero => simp
    | succ k ih =>
      let s := (A.trace q : ℝ) / 2
      have hs : |s| ≤ √(q : ℝ) := by
        unfold s
        rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
        linarith [A.trace_bound q]
      calc
        _ ≤ |(A.pp q (k+1) : ℝ) - s * A.pp q k| + |s * A.pp q k| := by
          exact le_trans (by rw [sub_add_cancel]) (abs_add_le ..)
        _ ≤ _ + √(q : ℝ) * ((k+1:ℝ) * √(q : ℝ)^k) := add_le_add (A.pp_midpoint q h k) <| by
          rw [abs_mul]
          exact mul_le_mul hs ih (abs_nonneg _) (Real.sqrt_nonneg _)
        _ = _ := by rw [pow_succ, Nat.cast_succ]; ring
  · have ht : |(A.trace q : ℝ)| ≤ 1 := by exact_mod_cast A.bad q h
    rw [A.pp_bad q h, Int.cast_pow, abs_pow]
    exact (pow_le_one₀ (abs_nonneg _) ht).trans (one_le_mul_of_one_le_of_one_le
      (by simp) (one_le_pow₀ (Real.one_le_sqrt.mpr (by exact_mod_cast q.2.one_le))))

theorem coeff_bound (n : ℕ) :
    |(A.coeff n : ℝ)| ≤ n.divisors.card * √(n : ℝ) := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p k hp =>
    let q : Nat.Primes := ⟨p, hp⟩
    have hs : √((p:ℝ) ^ k) = √(p : ℝ) ^ k := by
      rw [← sq_eq_sq₀ (by positivity) (by positivity), Real.sq_sqrt (by positivity),
        pow_right_comm (√(p : ℝ)), Real.sq_sqrt (by positivity)]
    rw [show A.coeff (p ^ k) = A.pp q k from A.coeff_pp q k,
      ← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow hp,
      Nat.cast_pow, hs, Nat.cast_add, Nat.cast_one]
    exact A.pp_bound ..
  | coprime a b _ _ h hi hj =>
    rw [A.coeff_mul h, Int.cast_mul, abs_mul, h.card_divisors_mul, Nat.cast_mul, Nat.cast_mul,
      Real.sqrt_mul (by positivity), mul_mul_mul_comm _ _ (√(a : ℝ))]
    exact mul_le_mul hi hj (abs_nonneg _) (by positivity)

theorem coeff_growth (n : ℕ) : |A.coeff n| ≤ (n : ℤ)^2 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hu : 1 ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have h : |(A.coeff n : ℝ)| ≤ (n : ℝ)^2 := (A.coeff_bound n).trans <| by
    rw [sq]
    refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
    · exact_mod_cast Nat.card_divisors_le_self n
    · rw [Real.sqrt_le_iff]
      exact ⟨by positivity, le_self_pow₀ hu (by decide)⟩
  exact_mod_cast h

theorem cut_growth (B n : ℕ) : |A.cut B n| ≤ (n : ℤ)^2 := by
  rw [cut]
  split
  · exact A.coeff_growth n
  · rw [abs_zero]; exact sq_nonneg _

theorem trace_excludes (q : Nat.Primes) : A.trace q ≠ q + (1 : ℤ) := by
  intro h
  have hs := A.hasse q
  rw [h] at hs
  have : (2:ℤ) ≤ q := by exact_mod_cast q.2.two_le
  nlinarith

end Atlas
end OAI.NumberTheory.RankCircuits.XL.Classic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Classic.Tile -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic

def sign (x : Fin 4 → ℤ) := (x 0).sign * (x 2).sign

def res (N : ℕ) (x : Fin 4 → ℤ) : Fin 4 → ZMod N := fun i => x i

def tiles (n : ℕ) : Finset (Fin 4 → ℤ) :=
  (Fintype.piFinset fun _ => Finset.Icc (-(n : ℤ)) n).filter
    fun x => 0 < x 0 * x 1 ∧ 0 < x 2 * x 3 ∧ x 0 * x 1 + x 2 * x 3 = n

theorem mem_tiles {x : Fin 4 → ℤ} {n} :
    x ∈ tiles n ↔ 0 < x 0 * x 1 ∧ 0 < x 2 * x 3 ∧ x 0 * x 1 + x 2 * x 3 = n := by
  simp only [tiles, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, ← abs_le]
  refine and_iff_right_of_imp ?_
  rintro ⟨ha, hb, he⟩ i
  have aux {m z : ℤ} (hm : 0 < m) (hd : z ∣ m) (hle : m ≤ n) : |z| ≤ n :=
    le_trans (Int.le_of_dvd hm (by rcases abs_choice z with h | h <;> simp [h, hd])) hle
  fin_cases i
  · exact aux ha (dvd_mul_right ..) (by omega)
  · exact aux ha (dvd_mul_left ..) (by omega)
  · exact aux hb (dvd_mul_right ..) (by omega)
  · exact aux hb (dvd_mul_left ..) (by omega)

end OAI.NumberTheory.RankCircuits.XL.Classic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Quasi.Basic -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Quasi

open UpperHalfPlane CongruenceSubgroup PowerSeries OAI.NumberTheory.Transcendence.Exponential.ME


def Shows (h : ℝ) (s : PowerSeries ℂ) (f : ℍ → ℂ) : Prop :=
  ∀ z : ℍ, HasSum (fun n => coeff n s * (Function.Periodic.qParam h z) ^ n) (f z)

namespace Shows
variable {h : ℝ} {s t : PowerSeries ℂ} {f g : ℍ → ℂ}

lemma zero (h : ℝ) : Shows h 0 0 :=
  fun _ => by simp

lemma add (hf : Shows h s f) (hg : Shows h t g) : Shows h (s + t) (f + g) :=
  fun z => by simpa [add_mul] using (hf z).add (hg z)

lemma smul (a : ℂ) (hf : Shows h s f) : Shows h (a • s) (a • f) :=
  fun z => by simpa [mul_assoc] using (hf z).mul_left a

lemma neg (hf : Shows h s f) : Shows h (-s) (-f) := by
  simpa using hf.smul (-1)

lemma sub (hf : Shows h s f) (hg : Shows h t g) : Shows h (s - t) (f - g) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

lemma one (h : ℝ) : Shows h 1 1 := by
  intro z
  refine (hasSum_ite_eq 0 _).congr_fun ?_
  intro n
  cases n <;> simp [coeff_one]

lemma mul (hf : Shows h s f) (hg : Shows h t g) : Shows h (s*t) (f*g) := by
  intro z
  have ha := (hf z).summable.norm
  have hb := (hg z).summable.norm
  rw [Pi.mul_apply, ← (hf z).tsum_eq, ← (hg z).tsum_eq,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ha hb]
  refine ((summable_norm_sum_mul_antidiagonal_of_summable_norm ha hb).of_norm.hasSum).congr_fun ?_
  intro n
  rw [coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hx, pow_add]
  ring

lemma pow (hf : Shows h s f) (n : ℕ) : Shows h (s^n) (f^n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact one h
  | succ n ih => simpa only [pow_succ] using ih.mul hf

end Shows

variable {N w w' : ℕ} {s t : PowerSeries ℂ}


def hol (N w : ℕ) : Submodule ℂ (PowerSeries ℂ) where
        carrier := {s | ∃ f : ModularForm Γ(N) w, Shows 1 s f}
        zero_mem' := ⟨0, Shows.zero _⟩
  /- -/ add_mem' := by
          rintro _ _ ⟨f, hf⟩ ⟨g, hg⟩; exact ⟨f + g, hf.add hg⟩
        smul_mem' := by
          rintro a _ ⟨f, hf⟩; exact ⟨a • f, hf.smul a⟩

lemma mem_hol :
    s ∈ hol N w ↔ ∃ f : ModularForm Γ(N) w, Shows 1 s f := Iff.rfl

lemma hol_one (N : ℕ) : (1 : PowerSeries ℂ) ∈ hol N 0 := by
  rw [mem_hol, Nat.cast_zero]
  exact ⟨ModularForm.const 1, Shows.one _⟩

lemma hol_mul (hs : s ∈ hol N w) (ht : t ∈ hol N w') :
    s * t ∈ hol N (w + w') := by
  rcases hs with ⟨f, hf⟩
  rcases ht with ⟨g, hg⟩
  rw [mem_hol, Nat.cast_add]
  exact ⟨f.mul g, hf.mul hg⟩

lemma hol_pow (hs : s ∈ hol N w) (n : ℕ) : s^n ∈ hol N (w*n) := by
  induction n with
  | zero => rw [pow_zero, mul_zero]; exact hol_one _
  | succ n ih => rw [pow_succ, Nat.mul_succ]; exact hol_mul ih hs


def e2 : PowerSeries ℂ := mk fun n => eisCoeff 1 (-24) n


def qm (N w : ℕ) : Submodule ℂ (PowerSeries ℂ) :=
  Submodule.span ℂ {s | ∃ n k : ℕ, 2*n + k = w ∧ ∃ g ∈ hol N k, s = e2^n * g}

lemma qm_term (n : ℕ) (hs : s ∈ hol N w) : e2^n * s ∈ qm N (2*n + w) :=
  Submodule.subset_span ⟨n, w, rfl, s, hs, rfl⟩

lemma hol_le_qm : hol N w ≤ qm N w := fun _ h => by simpa using qm_term 0 h

lemma e2_mem_qm (N : ℕ) : e2 ∈ qm N 2 := by
  simpa using qm_term 1 (hol_one N)

lemma qm_one (N : ℕ) : (1 : PowerSeries ℂ) ∈ qm N 0 :=
  hol_le_qm (hol_one _)

lemma qm_mul (hs : s ∈ qm N w) (ht : t ∈ qm N w') :
    s * t ∈ qm N (w + w') := by
  unfold qm at hs ht
  induction hs, ht using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    rcases hx with ⟨n, k, rfl, g, hg, rfl⟩
    rcases hy with ⟨m, l, rfl, f, hf, rfl⟩
    rw [mul_mul_mul_comm, ← pow_add, add_add_add_comm, ← mul_add]
    exact qm_term _ (hol_mul hg hf)
  | zero_left | zero_right => simp
  | add_left _ _ _ _ _ _ a b => rw [add_mul]; exact Submodule.add_mem _ a b
  | add_right _ _ _ _ _ _ a b => rw [mul_add]; exact Submodule.add_mem _ a b
  | smul_left _ _ _ _ _ a => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ a
  | smul_right _ _ _ _ _ a => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ a

lemma qm_pow (hs : s ∈ qm N w) (n : ℕ) : s^n ∈ qm N (w*n) := by
  induction n with
  | zero => rw [pow_zero, mul_zero]; exact qm_one _
  | succ n ih => rw [pow_succ, Nat.mul_succ]; exact qm_mul ih hs

end OAI.NumberTheory.RankCircuits.XL.Quasi
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Analytic.Lantern -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic


open UpperHalfPlane ModularForm CongruenceSubgroup MatrixGroups


def torchTerm (N : ℕ) (r s : ZMod N) (i j n : ℕ) (a : ℤ × ℤ) : ℂ :=
  if 0 < n ∧ a.1 * a.2 = n ∧ (a.1 : ZMod N) = r ∧ (a.2 : ZMod N) = s then
    (Int.sign a.1 : ℂ) * (a.1 : ℂ) ^ i * (a.2 : ℂ) ^ j
  else 0


def torch (N : ℕ) (r s : ZMod N) (i j : ℕ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => ∑ᶠ a, torchTerm N r s i j n a


class Lantern : Prop where
  form (N : ℕ) [NeZero N] (r s : ZMod N) (hr : r ≠ 0) (hs : s ≠ 0) (i : ℕ) :
    ∃ f : ModularForm (Gamma1 (N^2)) ((i : ℤ)+1), qExpansion 1 f = torch N r s i 0
  seed (N : ℕ) [NeZero N] :
    ∃ H : ZMod N → ModularForm (Gamma1 N) 1,
      (∀ (a : ZMod N) (γ : SL(2, ℤ)), γ ∈ Gamma0 N →
        ((H a : ℍ → ℂ) ∣[(1 : ℤ)] γ) = (H ((γ.1 0 0 : ZMod N) * a) : ℍ → ℂ)) ∧
      ∀ (a : ZMod N) (n : ℕ), ∃ z : ℤ,
        2 * ((qExpansion 1 (H a)).coeff n - if n = 0 then (a.val : ℂ) else 0) = (N : ℂ) * z

variable (N : ℕ) (r s : ZMod N) (i j n : ℕ)

lemma coeff_torch :
    (torch N r s i j).coeff n = ∑ᶠ a, torchTerm N r s i j n a :=
  PowerSeries.coeff_mk _ _

lemma coeff_zero_torch : (torch N r s i j).coeff 0 = 0 := by
  simp [coeff_torch, torchTerm]

lemma finite_support_torchTerm : (Function.support (torchTerm N r s i j n)).Finite := by
  have he := Set.finite_Icc (-(n : ℤ)) n
  refine (he.prod he).subset fun a h => ?_
  rw [Function.mem_support, torchTerm] at h
  split at h
  · rename_i ha
    obtain ⟨hn, e, _⟩ := ha
    have bound (c : ℤ) (d : c ∣ n) : c ∈ Set.Icc (-(n : ℤ)) n := by
      have := Int.natAbs_le_of_dvd_ne_zero d (by omega)
      rw [Set.mem_Icc]; omega
    exact ⟨bound _ (e ▸ dvd_mul_right ..), bound _ (e ▸ dvd_mul_left ..)⟩
  · exact (h rfl).elim

lemma coeff_torch_succ :
    (torch N r s (i+1) (j+1)).coeff n = n * (torch N r s i j).coeff n := by
  rw [coeff_torch, coeff_torch, mul_finsum]
  refine finsum_congr fun a => ?_
  unfold torchTerm
  split
  · rename_i h
    have e : (n : ℂ) = (a.1 : ℂ) * a.2 := by exact_mod_cast h.2.1.symm
    rw [e, pow_succ, pow_succ]
    ring
  · rw [mul_zero]

lemma torch_swap : torch N r s i j = torch N s r j i := by
  ext n
  rw [coeff_torch, coeff_torch, ← finsum_comp_equiv (Equiv.prodComm ℤ ℤ)]
  refine finsum_congr fun a => ?_
  simp only [Equiv.prodComm_apply, torchTerm, Prod.fst_swap, Prod.snd_swap, mul_comm a.2,
    and_comm (a := (a.2 : ZMod N) = r)]
  split
  · rename_i h
    have hp : (0:ℤ) < a.1 * a.2 := h.2.1 ▸ Int.natCast_pos.mpr h.1
    have e : Int.sign a.1 = Int.sign a.2 := by
      rcases mul_pos_iff.mp hp with h|h
      · rw [Int.sign_eq_one_of_pos h.1, Int.sign_eq_one_of_pos h.2]
      · rw [Int.sign_eq_neg_one_of_neg h.1, Int.sign_eq_neg_one_of_neg h.2]
    rw [e, mul_right_comm]
  · rfl

end OAI.NumberTheory.RankCircuits.XL.Analytic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Quasi.Series -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Quasi

open UpperHalfPlane hiding I
open CongruenceSubgroup PowerSeries Complex ModularForm Derivative
open scoped MatrixGroups Real Manifold Topology

def theta : Derivation ℂ (PowerSeries ℂ) (PowerSeries ℂ) :=
  (X : PowerSeries ℂ) • derivative (R := ℂ)

lemma coeff_theta (s : PowerSeries ℂ) (n : ℕ) : coeff n (theta s) = n * coeff n s := by
  change coeff n (X * derivative (R := ℂ) s) = _
  cases n with
  | zero => simp
  | succ n => rw [coeff_succ_X_mul, coeff_derivative, Nat.cast_succ, mul_comm]

namespace Shows
variable {h : ℝ} {s t : PowerSeries ℂ} {f g : ℍ → ℂ}

lemma unique (hf : Shows h s f) (hg : Shows h s g) : f = g :=
  funext fun z => (hf z).unique (hg z)

lemma bounded (hf : Shows h s f) (hh : 0 < h) : IsBoundedAtImInfty f :=
  isBoundedAtImInfty_of_hasSum_qExpansion (c := fun n => coeff n s) hh hf

open Filter

private lemma diff_aux (hf : Shows h s f) (hh : 0 < h) (z : ℍ) :
    DifferentiableAt ℂ (f ∘ ofComplex) (z:ℂ) ∧
    HasSum (fun n => coeff n ((h:ℂ)⁻¹ • theta s) * (Function.Periodic.qParam) h z ^ n) (D f z) := by
  let y := (z:ℂ).im / 2
  let w : ℍ := ⟨⟨0, y⟩, half_pos z.im_pos⟩
  let F (n : ℕ) (u : ℂ) := coeff n s * (Function.Periodic.qParam) h u ^ n
  have hs : Summable fun n => ‖F n w‖ := (hf w).summable.norm
  let U : Set ℂ := {u | y < u.im}
  have op : IsOpen U := isOpen_lt continuous_const continuous_im
  have zu : (z:ℂ) ∈ U := half_lt_self z.im_pos
  have bd (n) (u) (hu : u ∈ U) : ‖F n u‖ ≤ ‖F n w‖ := by
    simp only [F, norm_mul, norm_pow, Function.Periodic.norm_qParam]
    simp only [neg_mul]
    gcongr
    exact le_of_lt hu
  have qd (u : ℂ) : HasDerivAt ((Function.Periodic.qParam) h) ((Function.Periodic.qParam) h u * (2*π*I/h)) u := by
    simpa only [Function.Periodic.qParam, mul_one] using!
      (((hasDerivAt_id' u).const_mul (2*π*I)).div_const (h:ℂ)).cexp
  have d (n) : DifferentiableOn ℂ (F n) U := fun u _ =>
    (((qd u).differentiableAt.pow n).const_mul _).differentiableWithinAt
  have e : f ∘ ofComplex =ᶠ[𝓝 (z:ℂ)] fun u => ∑' n, F n u := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with u hu
    rw [Function.comp_apply, ofComplex_apply_of_im_pos hu]
    exact (hf ⟨u, hu⟩).tsum_eq.symm
  refine ⟨((differentiableOn_tsum_of_summable_norm hs d op bd).differentiableAt
    (op.mem_nhds zu)).congr_of_eventuallyEq e, ?_⟩
  rw [normalizedDerivOfComplex, e.deriv_eq]
  refine ((hasSum_deriv_of_summable_norm hs d op bd zu).mul_left _).congr_fun ?_
  intro n
  dsimp [F]
  rw [(((qd z).fun_pow _).const_mul _).deriv, coeff_theta]
  cases n with
  | zero => simp
  | succ n =>
      rw [pow_succ, Nat.succ_sub_one]
      field_simp

lemma holomorphic (hf : Shows h s f) (hh : 0 < h) : MDiff f :=
  fun z => UpperHalfPlane.mdifferentiableAt_iff.mpr (hf.diff_aux hh z).1

lemma diff (hf : Shows h s f) (hh : 0 < h) :
    Shows h ((h:ℂ)⁻¹ • theta s) (D f) :=
  fun z => (hf.diff_aux hh z).2

lemma diff_one (hf : Shows 1 s f) : Shows 1 (theta s) (D f) := by
  simpa using hf.diff one_pos

lemma series_unique (hf : Shows h s f) (ht : Shows h t f) (hh : 0 < h) : s = t := by
  have hz : Shows h (s - t) 0 := by simpa using hf.sub ht
  have e {x : PowerSeries ℂ} (hx : Shows h x 0) : x = qExpansion h 0 := by
    ext n
    exact qExpansion_coeff_unique (0 : ModularForm Γ(1) 0) (c := fun m => coeff m x) hh
      (analyticAt_cuspFunction_zero (f := 0) hh (fun _ => rfl) (hx.holomorphic hh) (hx.bounded hh)) hx n
  exact sub_eq_zero.mp ((e hz).trans (e (Shows.zero h)).symm)

end Shows

section Forms
variable {G H : Subgroup (GL (Fin 2) ℝ)} {k : ℤ} {N : ℕ}

def weaken (f : ModularForm G k) (h : H ≤ G) : ModularForm H k where
  toFun := f
  slash_action_eq' γ hγ := SlashInvariantForm.slash_action_eqn f γ (h hγ)
  holo' := ModularFormClass.holo f
  bdd_at_cusps' := fun hc => ModularFormClass.bdd_at_cusps f (hc.mono h)

def slashGamma (f : ModularForm Γ(N) k) (γ : SL(2, ℤ)) : ModularForm Γ(N) k :=
  weaken (translate f γ) (by
    rintro _ ⟨x, hx, rfl⟩
    rw [map_inv, Subgroup.mem_inv_pointwise_smul_iff, ConjAct.toConjAct_smul]
    exact ⟨_, (Gamma_normal N).conj_mem x hx γ, by rw [map_mul, map_mul, map_inv]; rfl⟩)

lemma coe_slashGamma (f : ModularForm Γ(N) k) (γ : SL(2, ℤ)) :
    ⇑(slashGamma f γ) = ⇑f ∣[k] γ := rfl

lemma shows_qExpansion [Fact (IsCusp OnePoint.infty G)] (f : ModularForm G k)
    {h : ℝ} (hh : 0 < h) (hp : h ∈ G.strictPeriods) : Shows h (qExpansion h f) f :=
  UpperHalfPlane.hasSum_qExpansion hh
    (SlashInvariantFormClass.periodic_comp_ofComplex f hp)
    (ModularFormClass.holo f) (ModularFormClass.bdd_at_infty f)

lemma shows_Gamma [NeZero N] (f : ModularForm Γ(N) k) : Shows N (qExpansion N f) f :=
  shows_qExpansion f (Nat.cast_pos.mpr (NeZero.pos N)) (by simp)

end Forms

end OAI.NumberTheory.RankCircuits.XL.Quasi
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Quasi.Serre -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Quasi

open UpperHalfPlane hiding I
open CongruenceSubgroup PowerSeries Complex ModularForm Derivative
open scoped MatrixGroups Real Manifold Topology

open OAI.NumberTheory.Transcendence.Exponential.ME EisensteinSeries

def e4 : PowerSeries ℂ := mk fun n => eisCoeff 3 240 n

def e6 : PowerSeries ℂ := mk fun n => eisCoeff 5 (-504) n

lemma shows_e2 : Shows 1 e2 E2 :=
  fun z => by simpa [e2, Modular.qmap] using Modular.sum_E2 z

lemma shows_e4 : Shows 1 e4 E₄ :=
  fun z => by simpa [e4, Modular.qmap] using Modular.sum_E4 z

lemma shows_e6 : Shows 1 e6 E₆ :=
  fun z => by simpa [e6, Modular.qmap] using Modular.sum_E6 z

lemma e4_mem_hol (N : ℕ) : e4 ∈ hol N 4 :=
  ⟨weaken E₄ (Subgroup.map_le_range ..), shows_e4⟩

lemma e6_mem_hol (N : ℕ) : e6 ∈ hol N 6 :=
  ⟨weaken E₆ (Subgroup.map_le_range ..), shows_e6⟩

lemma theta_e2 : theta e2 = (12 : ℂ)⁻¹ • (e2^2 - e4) := by
  have e : D E2 = (12 : ℂ)⁻¹ • (E2^2 - ⇑E₄) := by
    funext z
    rw [Modular.diff_E2, div_eq_inv_mul]
    rfl
  exact shows_e2.diff_one.series_unique (by
    rw [e]; exact ((shows_e2.pow 2).sub shows_e4).smul _) one_pos

lemma qm_theta_e2 (N : ℕ) : theta e2 ∈ qm N 4 := by
  rw [theta_e2]
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _
    (qm_pow (e2_mem_qm N) 2) (hol_le_qm (e4_mem_hol N)))

variable {N : ℕ} [NeZero N]

lemma serre_bounded {k : ℤ} (f : ModularForm Γ(N) k) :
    IsBoundedAtImInfty (serreDerivative k f) := by
  have hf := shows_Gamma f
  have hh : 0 < (N:ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have e : serreDerivative k f = D f + (-((k:ℂ) * 12⁻¹)) • E2 * ⇑f := by
    ext
    simp [sub_eq_add_neg, mul_assoc]
  rw [e]
  exact ((hf.diff hh).bounded hh).add
    (((shows_e2.smul _).bounded one_pos).mul (hf.bounded hh))

def serreForm {k : ℤ} (f : ModularForm Γ(N) k) : ModularForm Γ(N) (k+2) where
  toFun := serreDerivative k f
  slash_action_eq' := by
    rintro _ ⟨γ, hγ, rfl⟩
    exact serreDerivative_slash_invariant (γ := γ) (ModularFormClass.holo f)
      (SlashInvariantForm.slash_action_eqn f _ ⟨γ,hγ,rfl⟩)
  holo' := serreDerivative_mdifferentiable _ (ModularFormClass.holo f)
  bdd_at_cusps' := by
    intro c hc
    apply (OnePoint.isBoundedAt_iff_forall_SL2Z (hc.mono (Subgroup.map_le_range ..))).mpr
    intro γ _
    rw [serreDerivative_slash_equivariant (ModularFormClass.holo f)]
    exact serre_bounded (slashGamma f γ)

variable {w : ℕ} {s : PowerSeries ℂ}

lemma hol_serre (hs : s ∈ hol N w) :
    theta s - (((w:ℂ)*12⁻¹) • e2) * s ∈ hol N (w+2) := by
  rcases hs with ⟨f,hf⟩
  rw [mem_hol, Nat.cast_add, Nat.cast_ofNat]
  refine ⟨serreForm f, ?_⟩
  change Shows _ _ (serreDerivative ((w:ℤ) : ℂ) f)
  rw [Int.cast_natCast]
  exact hf.diff_one.sub ((shows_e2.smul _).mul hf)

lemma qm_theta (hs : s ∈ qm N w) : theta s ∈ qm N (w+2) := by
  unfold qm at hs
  induction hs using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ a b => rw [map_add]; exact Submodule.add_mem _ a b
  | smul _ _ _ a => rw [theta.map_smul]; exact Submodule.smul_mem _ _ a
  | mem x hx =>
    rcases hx with ⟨n,k,rfl,g,hg,rfl⟩
    induction n with
    | zero =>
      rw [pow_zero, one_mul, mul_zero, zero_add, ← sub_add_cancel (theta g) _]
      refine Submodule.add_mem _ (hol_le_qm (hol_serre hg)) ?_
      rw [add_comm]
      exact qm_mul (Submodule.smul_mem _ _ (e2_mem_qm N)) (hol_le_qm hg)
    | succ n ih =>
      rw [pow_succ', mul_assoc, theta.leibniz, smul_eq_mul, smul_eq_mul]
      apply Submodule.add_mem
      · convert qm_mul (e2_mem_qm N) ih using 2; omega
      · convert qm_mul (qm_term n hg) (qm_theta_e2 N) using 2; omega

end OAI.NumberTheory.RankCircuits.XL.Quasi
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Quasi.Torch -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Quasi


open UpperHalfPlane CongruenceSubgroup PowerSeries Analytic

variable [Lantern] {N : ℕ} [NeZero N] {r s : ZMod N}

lemma torch_hol (hr : r ≠ 0) (hs : s ≠ 0) (i : ℕ) :
    torch N r s i 0 ∈ hol (N^2) (i+1) := by
  obtain ⟨f,hf⟩ := Lantern.form N r s hr hs i
  rw [← hf, mem_hol, Nat.cast_add, Nat.cast_one]
  
  have h : Γ(N^2) ≤ Gamma1 (N^2) := by intro; simp only [Gamma_mem, Gamma1_mem]; tauto
  exact ⟨weaken f (Subgroup.map_mono h), shows_qExpansion f one_pos (by simp)⟩

lemma torch_qm (hr : r ≠ 0) (hs : s ≠ 0) (i j : ℕ) :
    torch N r s i j ∈ qm (N^2) (i+j+1) := by
  induction i generalizing j with
  | zero =>
    rw [torch_swap, zero_add]
    exact hol_le_qm (torch_hol hs hr _)
  | succ i ih =>
    cases j with
    | zero => exact hol_le_qm (torch_hol hr hs _)
    | succ j =>
      rw [show i+1+(j+1)+1 = i+j+1+2 by omega, show torch N r s (i+1) (j+1) =
        theta (torch N r s i j) by ext; rw [coeff_theta, coeff_torch_succ]]
      exact qm_theta (ih j)

end OAI.NumberTheory.RankCircuits.XL.Quasi
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Classic.Duet -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic

open Analytic Quasi

namespace Duet

abbrev X := Fin 4 → ℤ
abbrev R (N : ℕ) := Fin 4 → ZMod N
variable {N : ℕ}

def render : (X → ℂ) →ₗ[ℂ] PowerSeries ℂ where
  toFun f := PowerSeries.mk fun n => ∑ x ∈ tiles n, sign x * f x
  map_add' f g := by ext; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c f := by ext; simp [Finset.mul_sum, mul_left_comm]

theorem coeff_render (f : X → ℂ) (n : ℕ) :
    (render f).coeff n = ∑ x ∈ tiles n, sign x * f x := by simp [render]

def pairs (n : ℕ) : Finset (ℤ × ℤ) :=
  let s := Finset.Icc (-(n:ℤ)) n
  (s ×ˢ s).filter fun a => 0 < n ∧ a.1 * a.2 = n

theorem mem_pairs {n} {a : ℤ × ℤ} : a ∈ pairs n ↔ 0 < n ∧ a.1 * a.2 = n := by
  simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, ← abs_le]
  refine and_iff_right_of_imp ?_
  rintro ⟨hn,he⟩
  have aux (x : ℤ) (hd : x ∣ a.1*a.2) : |x| ≤ n := by
    rw [he] at hd
    exact Int.le_of_dvd (by omega) (by rcases abs_choice x with h|h <;> simp [h,hd])
  exact ⟨aux _ (dvd_mul_right ..), aux _ (dvd_mul_left ..)⟩

def join (a b : ℤ × ℤ) : X := ![a.1, a.2, b.1, b.2]

open Finset in
theorem tiles_sum (f : X → ℂ) (n : ℕ) :
    ∑ x ∈ tiles n, f x =
      ∑ m ∈ antidiagonal n, ∑ a ∈ pairs m.1, ∑ b ∈ pairs m.2, f (join a b) := by
  let index (x : X) := ((x 0 * x 1).toNat, (x 2 * x 3).toNat)
  have hi : ∀ x ∈ tiles n, index x ∈ antidiagonal n := by
    simp only [mem_tiles, index, HasAntidiagonal.mem_antidiagonal]
    omega
  rw [← sum_fiberwise_of_maps_to hi]
  refine sum_congr rfl ?_
  rintro ⟨k,l⟩ hk
  rw [← sum_product']
  refine sum_nbij' (fun x => ((x 0,x 1),(x 2,x 3))) (fun a => join a.1 a.2) ?_ ?_ ?_ ?_ ?_
  · simp only [mem_filter, mem_tiles, index, Prod.mk.injEq, mem_product, mem_pairs]; omega
  · rw [HasAntidiagonal.mem_antidiagonal] at hk
    simp [mem_pairs, mem_tiles, index, join]
    omega
  · intro x _
    funext i; fin_cases i <;> rfl
  · intros; rfl
  · intro x _
    congr 1
    funext i; fin_cases i <;> rfl

theorem torch_pairs (r s : ZMod N) (i j n : ℕ) :
    (torch N r s i j).coeff n =
      ∑ a ∈ pairs n, if (a.1 : ZMod N) = r ∧ (a.2 : ZMod N) = s
        then (Int.sign a.1 : ℂ) * (a.1:ℂ)^i * (a.2:ℂ)^j else 0 := by
  rw [coeff_torch, finsum_eq_sum_of_support_subset _ (s := pairs n)]
  · refine Finset.sum_congr rfl fun a ha => ?_
    obtain ⟨hp,he⟩ := mem_pairs.mp ha
    simp only [torchTerm, hp, he, true_and]
  · intro a ha
    change torchTerm .. ≠ 0 at ha
    rw [torchTerm] at ha
    split at ha
    · next h => exact mem_pairs.mpr ⟨h.1, h.2.1⟩
    · contradiction

abbrev Index := Fin 4 →₀ ℕ

def cell (r : R N) (e : Index) (x : X) : ℂ :=
  if res N x = r then ∏ i, (x i : ℂ) ^ e i else 0

theorem render_cell (r : R N) (e : Index) :
    render (cell r e) =
      torch N (r 0) (r 1) (e 0) (e 1) * torch N (r 2) (r 3) (e 2) (e 3) := by
  ext n
  rw [coeff_render, tiles_sum, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [torch_pairs, torch_pairs, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hx : res N (join a b) = r ↔
      ((a.1 : ZMod N) = r 0 ∧ (a.2 : ZMod N) = r 1) ∧
      (b.1 : ZMod N) = r 2 ∧ (b.2 : ZMod N) = r 3 := by
    simp [funext_iff, Fin.forall_fin_succ, res, join, and_assoc]
  rw [cell, ite_mul, zero_mul, mul_ite, mul_ite, mul_zero, mul_zero, ← ite_and]
  simp only [hx]
  split
  · simp [sign, Fin.prod_univ_four, join]
    ring
  · rfl

variable [NeZero N] [Lantern]

theorem cell_qm {r : R N} (h : ∀ i, r i ≠ 0) (e : Index) :
    render (cell r e) ∈ qm (N^2) (Finsupp.degree e + 2) := by
  rw [render_cell, Finsupp.degree_eq_sum, Fin.sum_univ_four, show
    e 0 + e 1 + e 2 + e 3 + 2 = (e 0 + e 1 + 1) + (e 2 + e 3 + 1) by omega]
  exact qm_mul (torch_qm (h _) (h _) _ _) (torch_qm (h _) (h _) _ _)

theorem cell_hol {r : R N} (h : ∀ i, r i ≠ 0) :
    render (cell r 0) ∈ hol (N^2) 2 := by
  rw [render_cell]
  exact hol_mul (torch_hol (h 0) (h 1) 0) (torch_hol (h 2) (h 3) 0)


theorem render_hol (f : X → ℂ) (cut : ∀ x, ¬(∀ i, res N x i ≠ 0) → f x = 0)
    (period : ∀ x y, res N x = res N y → f x = f y) :
    render f ∈ hol (N^2) 2 := by
  let lift (r : R N) : X := fun i => (r i).val
  have hr (r : R N) : res N (lift r) = r := by ext; simp [res, lift]
  have he : f = ∑ r : R N, f (lift r) • cell r 0 := by
    ext x
    simp [cell]
    exact period _ _ (hr _).symm
  rw [he, map_sum]
  refine Submodule.sum_mem _ fun r _ => ?_
  by_cases h : ∀ i, r i ≠ 0
  · rw [map_smul]; exact Submodule.smul_mem _ _ (cell_hol h)
  · rw [cut _ (by simpa only [hr] using h), zero_smul, map_zero]; exact Submodule.zero_mem _

end Duet
end OAI.NumberTheory.RankCircuits.XL.Classic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Classic.Parts -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic

open Analytic Quasi MvPolynomial

namespace Duet

def split (N d : ℕ) : AddSubmonoid (ℕ → X → ℂ) where
        carrier := {f | ∃ Q : ℕ → PowerSeries ℂ, (∀ w, Q w ∈ qm (N^2) w) ∧
          ∀ u : ℕ, (u : ℂ)^2 • render (f u) =
            ∑ w ∈ Finset.range (d+1), (u : ℂ)^w • Q w}
        zero_mem' := ⟨fun _ => 0, fun _ => Submodule.zero_mem _, by simp⟩
  /- -/ add_mem' := by
          rintro f g ⟨Q,hq,hf⟩ ⟨S,hs,hg⟩
          refine ⟨fun w => Q w + S w, fun w => Submodule.add_mem _ (hq w) (hs w), ?_⟩
          simp [smul_add, Finset.sum_add_distrib, hf, hg]

variable {N d : ℕ} [NeZero N] [Lantern]

theorem split_cell {r : R N} (h : ∀ i, r i ≠ 0) {e : Index}
    (he : Finsupp.degree e + 2 ≤ d) (c : ℂ) :
    (fun u : ℕ => (u : ℂ) ^ Finsupp.degree e • c • cell r e) ∈ split N d := by
  refine ⟨fun w => if w = Finsupp.degree e + 2 then c • render (cell r e) else 0, ?_, ?_⟩
  · intro w
    dsimp only
    split
    · subst w; exact Submodule.smul_mem _ _ (cell_qm h e)
    · exact Submodule.zero_mem _
  · intro u
    simp [he, ← mul_smul]
    congr 1
    ring

variable {K : Type*} [CommRing K]

def scaled (σ : K →+* ℂ) (P : MvPolynomial (Fin 4) K) (u : ℕ) (x : X) : ℂ :=
  σ (P.eval (fun i => (u : K) * x i))

omit [Lantern] in
theorem scaled_sum (σ : K →+* ℂ) (P : MvPolynomial (Fin 4) K) (u : ℕ) (x : X) :
    scaled σ P u x =
      ∑ e ∈ P.support, (u : ℂ)^Finsupp.degree e * (σ (P.coeff e) * ∏ i, (x i : ℂ)^e i) := by
  rw [scaled, MvPolynomial.eval_eq, map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.prod_subset (Finset.subset_univ _)]
  · simp only [map_mul, map_prod, map_pow, map_natCast, map_intCast,
      mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finsupp.degree_eq_sum]
    ring
  · intro i _ hi
    rw [Finsupp.notMem_support_iff.mp hi, pow_zero]

theorem split_piece (σ : K →+* ℂ) (c : ℂ)
    {r : R N} (h : ∀ i, r i ≠ 0)
    (P : MvPolynomial (Fin 4) K) (hd : P.totalDegree + 2 ≤ d) :
    (fun u x => if res N x = r then c * scaled σ P u x else 0) ∈ split N d := by
  let term (e : Index) (u : ℕ) :=
    (u : ℂ) ^ Finsupp.degree e • (c * σ (P.coeff e)) • cell r e
  have ht (e) (he : e ∈ P.support) : term e ∈ split N d :=
    split_cell h ((Nat.add_le_add_right (le_totalDegree he) _).trans hd) _
  convert (split N d).sum_mem ht using 1
  funext u x
  by_cases hx : res N x = r
  · simp only [hx, ite_true, Finset.sum_apply, term, Pi.smul_apply, smul_eq_mul, cell,
      scaled_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => ?_
    ring
  · simp [hx, term, cell]

def orchestra (σ : K →+* ℂ) (c : ℂ) (P : R N → MvPolynomial (Fin 4) K)
    (u : ℕ) (x : X) : ℂ :=
  if ∀ i, res N x i ≠ 0 then c * scaled σ (P (res N x)) u x else 0

theorem orchestra_split (σ : K →+* ℂ) (c : ℂ) (P : R N → MvPolynomial (Fin 4) K)
    (hd : ∀ r, (P r).totalDegree + 2 ≤ d) :
    ∃ Q : ℕ → PowerSeries ℂ, (∀ w, Q w ∈ qm (N^2) w) ∧
      ∀ u : ℕ, (u : ℂ)^2 • render (orchestra σ c P u) =
        ∑ w ∈ Finset.range (d+1), (u : ℂ)^w • Q w := by
  change orchestra σ c P ∈ split N d
  let piece (r : R N) (u : ℕ) (x : X) :=
    if res N x = r then c * scaled σ (P r) u x else 0
  let s := Finset.univ.filter (fun r : R N => ∀ i, r i ≠ 0)
  have hp (r) (h : r ∈ s) : piece r ∈ split N d :=
    split_piece σ c (Finset.mem_filter.mp h).2 _ (hd r)
  convert (split N d).sum_mem hp using 1
  funext u x
  simp [piece, s, orchestra]

end Duet
end OAI.NumberTheory.RankCircuits.XL.Classic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Quasi.Goal -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Quasi

open PowerSeries

def intSeries (a : ℕ → ℤ) : PowerSeries ℂ := mk (fun n => ↑(a n))

lemma coeff_intSeries (a : ℕ → ℤ) (n : ℕ) : coeff n (intSeries a) = ↑(a n) :=
  coeff_mk _ _


structure RoughHecke (B : ℕ) (a : ℕ → ℤ) : Prop where
  two_le : 2 ≤ B
  one : a 1 = 1
  support (n : ℕ) (p : Nat.Primes) : p.val ∣ n → p.val ≤ B → a n = 0
  growth : ∃ C : ℕ, ∀ n : ℕ, |a n| ≤ ((n:ℤ)+1)^C
  hecke (p : Nat.Primes) (hp : B < p.val) (n : ℕ) :
    a (p.val * n) =
      a p.val * a n - if p.val ∣ n then (p.val : ℤ) * a (n / p.val) else 0




def ApproxAt (p : Nat.Primes) (v : AbsoluteValue ℂ ℝ) (N D r d : ℕ)
    (f : PowerSeries ℂ) : Prop :=
  ∃ Q : ℕ → PowerSeries ℂ, (∀ w, Q w ∈ qm N w) ∧
    ∀ u : ℕ, 0 < u → u ≡ 1 [MOD D] → ∀ n,
      v (coeff n ((u:ℂ)^2 • f - ∑ w ∈ Finset.range (d+1), (u:ℂ)^w • Q w))
        ≤ (p.val:ℝ)⁻¹^r



def Approx (p : Nat.Primes) (v : AbsoluteValue ℂ ℝ) (a : ℕ → ℤ) : Prop :=
  ∃ (L : ℕ) (hL : L ≠ 0), ∃ N D C : ℕ, 0 < N ∧ 0 < D ∧
    ∀ r : ℕ, 0 < r → ApproxAt p v N D r (C*r) (expand L hL (intSeries a))


class Criterion : Prop where
  modular {p : Nat.Primes} {v : AbsoluteValue ℂ ℝ} {B : ℕ} {a : ℕ → ℤ}
    (hv : IsNonarchimedean v)
    (hp : v p.val = (p.val:ℝ)⁻¹)
    (h : RoughHecke B a) (ha : Approx p v a) :
    ∃ N : ℕ, 0 < N ∧ intSeries a ∈ hol N 2

end OAI.NumberTheory.RankCircuits.XL.Quasi
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Classic.Probe -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic

open Analytic Quasi Auto North

namespace Duet

def Double (a : ℕ → ℤ) (n : ℕ) : ℤ :=
  if 2 ∣ n then a (n / 2) else 0


structure Probe (p : Nat.Primes) (a : ℕ → ℤ) (N r d : ℕ) where
  weight : X → Divs p
  quad (n : ℕ) : Double a n • Divs.coin p r = ∑ x ∈ tiles n, sign x • weight x
  cut (x) : ¬(∀ i, res N x i ≠ 0) → weight x = 0
  poly : R N → MvPolynomial (Fin 4) ℚ_[p]
  degree (j) : (poly j).totalDegree ≤ d
  lift (u : ℕ) (hu : u ≡ 1 [MOD N]) (x : X) :
    Divs.reduce p ((poly (res N x)).eval (fun i => (u : ℚ_[p]) * x i)) = weight x

def embed (p : Nat.Primes) : ℚ_[p] →+* ℂ :=
  (beam p).symm.toAlgHom.toRingHom.comp (algebraMap ℚ_[p] (QL p))

def loud (p : Nat.Primes) : AbsoluteValue ℂ ℝ :=
  (NormedField.toAbsoluteValue (QL p)).comp
    ((beam p).toAlgHom.toRingHom.injective)

theorem loud_apply (p : Nat.Primes) (x) : loud p x = ‖beam p x‖ := rfl

theorem loud_nonarch (p : Nat.Primes) : IsNonarchimedean (loud p) := by
  intro x y
  rw [loud_apply, loud_apply, loud_apply, map_add]
  exact IsUltrametricDist.norm_add_le_max ..

theorem loud_embed (p : Nat.Primes) (x : ℚ_[p]) :
    loud p (embed p x) = ‖x‖ := by
  change ‖beam p ((beam p).symm (algebraMap ℚ_[p] (QL p) x))‖ = _
  rw [AlgEquiv.apply_symm_apply, norm_algebraMap']

theorem loud_p (p : Nat.Primes) : loud p p.val = (p:ℝ)⁻¹ := by
  simpa only [map_natCast, Padic.norm_p] using loud_embed p p.val

namespace Probe

variable {p : Nat.Primes} {a : ℕ → ℤ} {N r d : ℕ}
variable (P : Probe p a N r d)

def raw (u : ℕ) (x : X) : ℚ_[p] :=
  if ∀ i, res N x i ≠ 0 then
    (P.poly (res N x)).eval (fun i => (u : ℚ_[p]) * x i)
  else 0

theorem raw_reduce {u} (hu : u ≡ 1 [MOD N]) (x : X) :
    Divs.reduce p (P.raw u x) = P.weight x := by
  rw [raw]
  split
  · exact P.lift u hu x
  · next h => rw [P.cut _ h, map_zero]

def aggregate (u n : ℕ) : ℚ_[p] :=
  ∑ x ∈ tiles n, (sign x) • P.raw u x

theorem estimate {u} (hu : u ≡ 1 [MOD N]) (n : ℕ) :
    ‖(Double a n : ℚ_[p]) - (p:ℚ_[p]) ^ r * P.aggregate u n‖ ≤ (p : ℝ)⁻¹ ^ r := by
  let x := ((p:ℚ_[p]) ^ r)⁻¹ * Double a n - P.aggregate u n
  have h : ‖x‖ ≤ 1 := by
    rw [← Divs.reduce_zero_iff]
    unfold x aggregate
    rw [mul_comm, ← zsmul_eq_mul, map_sub, map_zsmul, map_sum,
      ← Divs.coin, P.quad]
    simp only [map_zsmul, P.raw_reduce hu, sub_self]
  have hp : (p:ℚ_[p]) ≠ 0 := by exact_mod_cast p.2.ne_zero
  have he : (p:ℚ_[p]) ^ r * x = Double a n - (p:ℚ_[p]) ^ r * P.aggregate u n := by
    unfold x
    rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero r hp), one_mul]
  rw [← he, norm_mul, norm_pow, Padic.norm_p]
  exact mul_le_of_le_one_right
    (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) _) h

def weightC (u : ℕ) :=
  orchestra (embed p) ((p : ℂ)^r) P.poly u

theorem weightC_eq (u : ℕ) (x : X) :
    P.weightC u x = embed p ((p:ℚ_[p])^r * P.raw u x) := by
  rw [weightC, orchestra, raw]
  split <;> simp [scaled]

theorem weightC_render (u n : ℕ) :
    (render (P.weightC u)).coeff n = embed p ((p:ℚ_[p])^r * P.aggregate u n) := by
  rw [coeff_render, aggregate, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [P.weightC_eq, zsmul_eq_mul, mul_left_comm ((p:ℚ_[p])^r),
    map_mul _ (sign x : ℚ_[p]), map_intCast]

include P in
theorem approx [NeZero N] [Lantern] {d' : ℕ} (hd : d + 2 ≤ d') :
    ApproxAt p (loud p) (N^2) N r d'
      (PowerSeries.expand 2 (by decide) (intSeries a)) := by
  obtain ⟨Q, hq, he⟩ := orchestra_split (embed p) ((p:ℂ)^r) P.poly
    (fun j => (Nat.add_le_add_right (P.degree j) _).trans hd)
  refine ⟨Q, hq, fun u _ hu n => ?_⟩
  have hdbl : (if 2 ∣ n then (a (n/2) : ℂ) else 0) = Double a n := by
    rw [Double]; split <;> simp
  rw [← he u, ← weightC, ← smul_sub, map_smul, map_sub, PowerSeries.coeff_expand,
    coeff_intSeries, hdbl, weightC_render, smul_eq_mul, map_mul, map_pow]
  have hu' : loud p u ≤ 1 := by
    rw [loud_apply, map_natCast]
    exact IsUltrametricDist.norm_natCast_le_one _ _
  rw [← map_intCast (embed p), ← map_sub, loud_embed]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    (pow_le_one₀ ((loud p).nonneg _) hu')).trans (P.estimate hu n)

end Probe
end Duet
end OAI.NumberTheory.RankCircuits.XL.Classic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Classic.Resultant -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic

open Analytic Quasi Auto Duet

theorem Atlas.roughHecke (A : Atlas) {B : ℕ} (hB : 2 ≤ B)
    (hg : ∀ q : Nat.Primes, B < q.val → A.good q) :
    RoughHecke B (A.cut B) where
  two_le := hB
  one := A.cut_one B
  support n q hd hq := by rw [cut, ite_eq_right fun h => not_lt.mpr hq (h q hd)]
  growth := ⟨2, fun n =>
    (A.cut_growth B n).trans (pow_le_pow_left₀ (Int.natCast_nonneg _) (by omega) _)⟩
  hecke q hq n := by rw [A.cut_prime q hq]; exact A.cut_rec_good q hq (hg q hq) n


theorem Atlas.probed [Lantern] [Criterion] (A : Atlas)
    (p : Nat.Primes) {B N C : ℕ}
    (hB : 2 ≤ B) (hg : ∀ q : Nat.Primes, B < q.val → A.good q)
    (hN : 0 < N)
    (hp : ∀ r : ℕ, 0 < r → Nonempty (Probe p (A.cut B) N r (C*r))) :
    A.WeakMod := by
  let : NeZero N := ⟨hN.ne'⟩
  have ha : Approx p (loud p) (A.cut B) := by
    refine ⟨2, by decide, N^2, N, C+2, by positivity, hN, fun r hr => ?_⟩
    obtain ⟨P⟩ := hp r hr
    exact P.approx (by rw [Nat.add_mul]; omega)
  obtain ⟨M,hM,h⟩ := Criterion.modular (loud_nonarch p) (loud_p p) (A.roughHecke hB hg) ha
  obtain ⟨f,hf⟩ := mem_hol.mp h
  refine ⟨B,M,hM,f, fun z => ?_⟩
  simpa only [coeff_intSeries] using hf z


theorem tiles_modular [Lantern] (N : ℕ) (hN : 0 < N) :
    ∃ M : ℕ, 0 < M ∧
      ∀ (w : Duet.X → ℂ), (∀ x, ¬(∀ i, res N x i ≠ 0) → w x = 0) →
      (∀ x y, res N x = res N y → w x = w y) →
      ∀ (a : ℕ → ℂ),
      (∀ n, (if 2 ∣ n then a (n/2) else 0) = ∑ x ∈ tiles n, sign x • w x) →
      Records M a := by
  let : NeZero N := ⟨hN.ne'⟩
  obtain ⟨M,hM,hs⟩ := un_stretch (N^2) (by decide : 0 < 2)
  refine ⟨M,hM,fun w hw hper a ha => hs a ?_⟩
  obtain ⟨f,hf⟩ := mem_hol.mp (render_hol w hw hper)
  refine ⟨f,fun z => ?_⟩
  simpa only [coeff_render, ha, zsmul_eq_mul] using hf z

end OAI.NumberTheory.RankCircuits.XL.Classic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Cross.Fan -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Cross
open Auto
open Classic
open Nat (Primes)




structure Page (p : Primes) (t : Primes → ℤ_[p]) (M B N : ℕ) where
  b : ℕ → SymH p t →ₗ[ℤ_[p]] Divs p
  zero : b 0 = 0
  sparse (n : ℕ) : ¬ Rough B n → b n = 0
  hecke (q : Primes) (hq : B < q.val) (n : ℕ) (s : SymH p t) :
    b n (Hec q s) = b (q.val * n) s +
      if q.val ∣ n then q.val • b (n / q.val) s else 0
  weight : (Fin 4 → ℤ) → SymH p t →ₗ[ℤ_[p]] Divs p
  expand (s : SymH p t) (hs : ∀ q : Primes, B < q.val → Sph q s) (n : ℕ) :
    (if 2 ∣ n then b (n / 2) s else 0) =
      ∑ x ∈ tiles n, Classic.sign x • weight x s
  vanish (x : Fin 4 → ℤ) : (∃ i, res N x i = 0) → weight x = 0
  periodic (s : SymH p t) (hs : Fixed (Level.full M) s) {x y : Fin 4 → ℤ}
    (e : res N x = res N y) : weight x s = weight y s
  approx {d : ℕ} {s : SymH p t} (hs : Short p M d s) (ρ : Fin 4 → ZMod N) :
    ∃ f : MvPolynomial (Fin 4) ℚ_[p],
      f.totalDegree ≤ 10 * d ∧
      ((∃ i, ρ i = 0) → f = 0) ∧
      ∀ x : Fin 4 → ℤ, res N x = ρ → ∀ u : ℕ, u ≡ 1 [MOD N] →
        Divs.reduce p (MvPolynomial.eval (fun i => u * (x i : ℚ_[p])) f) = weight x s

class Fan : Prop where
  detect {p : Primes} (hp : 3 ≤ p.val) (M : ℕ) {B : ℕ} (hB : p.val ≤ B) :
    ∃ N : ℕ, N ≠ 0 ∧
      ∀ {t}, Diagnostic p t → ∀ s : SymH p t, s ≠ 0 →
        ∃ P : Page p t M B N, P.b 1 s ≠ 0

end OAI.NumberTheory.RankCircuits.XL.Cross
end
end
end

