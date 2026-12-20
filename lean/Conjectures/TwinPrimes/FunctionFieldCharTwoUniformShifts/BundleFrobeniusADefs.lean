import Conjectures.Goldbach.TgfqtLong.TraceReduction

/- FrobeniusADefs -/
section
/-!
# Frobenius on the affine complex at varying radii

The traces are taken degree by degree, with the usual alternating signs.
The family of operators is compatible with restrictions of the radius.
-/

noncomputable section
namespace TgfqtLongProof.EvalSum.Affine

open Finset Dwork TgfqtLongProof.EvalSum.Action Narrow
open scoped Classical

variable {I J : Type} [Fintype I] [Fintype J] {p : ℕ} [Fact p.Prime]

structure Tower (b : J → ℂ_[p]) (W : J → Index I) (c : Finset I → I → ℂ_[p])
    (M : ℕ → ℂ_[p]) where
  R : Radius
  F : ∀ (r : Radius), r.r ≤ R.r → Finset I → Op p I r
  nuc : ∀ r hr S, IsNuclear (F r hr S)
  comm : ∀ r hr i j, chainMap r b W ∅ c i j * F r hr j = F r hr i * chainMap r b W ∅ c i j
  trace : ∀ r hr n, 0 < n → M n = ∑ S, (-1:ℂ_[p])^S.card * nuclearTrace ((F r hr S)^n)
  nat : ∀ l hl r hr (h : l.r ≤ r.r) S, (F l hl S).comp (includeMap p I h) =
    (includeMap p I h).comp (F r hr S)
  same : ∀ l hl r hr S n, 0 < n → nuclearTrace ((F l hl S)^n) = nuclearTrace ((F r hr S)^n)

end TgfqtLongProof.EvalSum.Affine
end
end

/- FrobeniusATrace -/
section
/-!
# The affine trace formula in arbitrary characteristic

The quadratic twists of the mixed formula in TgfqtLong require odd residue
characteristic. On the affine chart the digits are zero or Q−1. They compose
in every characteristic, and the ordinary geometric sum suffices.
-/

noncomputable section
namespace TgfqtLongProof.EvalSum.Affine

open Finset Dwork
open scoped Classical

variable {I J : Type} [Fintype I] {p Q R d n : ℕ} [Fact p.Prime] {r : Radius}

omit [Fintype I] in
theorem affine_digits (S : Finset I) (hQ : 0 < Q) (hR : 0 < R) :
    digit (Q*R) ∅ S = digit Q ∅ S + Q • digit R ∅ S := by
  funext i
  by_cases hi : i ∈ S
  · have hp := Nat.le_mul_of_pos_right Q hR
    simp [digit,hi,Nat.mul_sub]
    omega
  simp [digit,hi]

theorem join (e f : Expansion p I r) (S : Finset I)
    (hq : p ≤ Q) (hr : p ≤ R) (hqr : p ≤ Q*R) (he : e.fits Q) (hf : f.fits R) :
    (e.joint f Q).act (digit (Q*R) ∅ S) hqr =
      f.act (digit R ∅ S) hr * e.act (digit Q ∅ S) hq := by
  have hQ := (Fact.out : p.Prime).pos.trans_le hq
  have hR := (Fact.out : p.Prime).pos.trans_le hr
  let H (z : e.J × f.J) := (e.joint f Q).elem (digit (Q*R) ∅ S) hqr z
  have hh : Summable H := (e.joint f Q).op_sum _ hqr (e.join_steps f he hf hR)
  have step (i : e.J) (j : f.J) :
      H (i,j) = f.elem (digit R ∅ S) hr j * e.elem (digit Q ∅ S) hq i := by
    simp only [H,Expansion.elem,Expansion.joint]
    rw [ContinuousLinearMap.mul_def,ContinuousLinearMap.smul_comp,ContinuousLinearMap.comp_smul,
      drop_mul _ _ _ hq hr hqr (digit_lt _ _ hQ),affine_digits S hQ hR,smul_smul,mul_comm (f.a j)]
  refine hh.tsum_prod.trans ?_
  simp_rw [step,(f.op_sum _ hr hf).tsum_mul_right]
  exact (e.op_sum _ hq he).tsum_mul_left _

theorem evaluate (e : Expansion p I r) {L : Type} [Field L] [Fintype L] [DecidableEq L]
    (u : L →*₀ ℂ_[p]) (hu : Function.Injective u) (hx : ∀ x, ‖u x‖ ≤ 1)
    (hc : Fintype.card L = Q) (hq : p ≤ Q) (he : e.fits Q) :
    e.weightedEval ∅ u = e.trace ∅ hq := by
  have hh : ∀ x ∈ (univ : Finset (I → L)),
      HasSum (fun j => e.a j * mon (e.m j) (fun i => u (x i))) (e.eval (fun i => u (x i))) :=
    fun x _ => (e.eval_sum (x:=fun i => u (x i)) (fun i => hx _)).hasSum
  rw [e.trace_decomp ∅ hq he,Expansion.weightedEval]
  simp only [sign,notMem_empty,ite_false,prod_const_one,one_mul]
  rw [← (hasSum_sum hh).tsum_eq,← hc]
  refine tsum_congr fun j => ?_
  rw [← mul_sum]
  congr 1
  unfold mon
  rw [← Fintype.prod_sum (κ:=fun _ => L) (fun i x => u x ^ e.m j i)]
  exact prod_congr rfl fun i _ => by
    rw [geo_sum u hu,scan_affine Fintype.one_lt_card]

variable [Fintype J] {e : Expansion p I r} {a : J → ℂ_[p]} {W : J → Index I}

theorem iterate (he : e.realizes d a W)
    (ha : ∀ j n, 0 < n → a j^(p^(d*n)) = a j) (hd : 0 < d) (hn : 0 < n) :
    ∃ f : Expansion p I r, f.realizes (d*n) a W ∧
      ∀ S, f.operator (Nat.mul_pos hd hn) ∅ S = (e.operator hd ∅ S)^n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with h|h
    · subst n
      exact ⟨e,by simpa,fun S => by simp [Expansion.operator]⟩
    obtain ⟨f,hf,hf'⟩ := ih h
    refine ⟨_,hf.next he (fun j => ha j n h),?_⟩
    intro S
    rw [pow_succ',← hf' S]
    let hqr := (p_le p (Nat.mul_pos hd h)).trans
      (Nat.le_mul_of_pos_right _ (pow_pos (Fact.out : p.Prime).pos d))
    refine Eq.trans ?_ (join f e S (p_le p (Nat.mul_pos hd h)) (p_le p hd) hqr hf.1 he.1)
    unfold Expansion.operator
    congr 1 <;> rw [Nat.mul_succ,pow_add]

theorem formula (x : J → FF p d 1) (W : J → Index I) (hd : 0 < d)
    (he : e.realizes d (fun j => lift p d 1 (x j)) W) (hn : 0 < n) :
    twisted x W ∅ n =
      ∑ S : Finset I, (-1:ℂ_[p])^S.card * nuclearTrace ((Reduction.L hd ∅ e S)^n) := by
  obtain ⟨f,hf,hact⟩ := iterate he (fun j t ht => fixed_base hd ht _) hd hn
  have hq := card_fqSubfield p d n hd hn
  rw [← Reduction.frob_sum,← split_eval x W ∅ hd hn hf,
    evaluate f (lift p d n) lift_inj lift_bound hq (p_le p (Nat.mul_pos hd hn)) hf.1]
  refine sum_congr rfl fun S _ => ?_
  rw [← hact S]
  rfl

end TgfqtLongProof.EvalSum.Affine
end
end

/- FrobeniusAFrob -/
section
/-!
# Chain rule for the untwisted Frobenius

Before multiplication by the splitting function the Euler operator
has no half-integral shift. The Artin-Hasse differential identity then
gives the chain rule, adding one monomial at a time.
-/

noncomputable section
namespace TgfqtLongProof.EvalSum.Affine

open Finset Dwork TgfqtLongProof.EvalSum.Action
open scoped Classical

variable {I J : Type} [Fintype I] {p d : ℕ} [Fact p.Prime] {r : Radius}
    {a : J → ℂ_[p]} {W : J → Index I}

theorem empty_comm (i : I) :
    (p:ℂ_[p]) • (shiftE p r ∅ i * drop r (digit p ∅ ∅) 0 (le_refl p)) =
      drop r (digit p ∅ ∅) 0 (le_refl p) * shiftE p r ∅ i := by
  simpa [shiftE,half,digit] using E_drop r i 0 (digit p ∅ ∅) (le_refl p)

theorem one_step {s : Finset J} (h : supported p r W s a) :
    ∃ e : Expansion p I r, e.fits p ∧
      (∀ x, ClosedPoint x → e.eval x = ∏ j ∈ s, dworkTheta p (a j * mon (W j) x)) ∧
      ∀ i, (p:ℂ_[p]) • (connection r ∅ s (lifted 1 a) W i * manual e ∅) =
        manual e ∅ * connection r ∅ s a W i := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨Expansion.one ..,Expansion.one_fits,fun x _ => by rw [Expansion.one_eval,prod_empty],?_⟩
    intro i
    simpa only [connection,sum_empty,add_zero,manual,Expansion.one_act] using
      empty_comm (p:=p) (r:=r) i
  | @insert j s hj ih =>
    have h0 : supported p r W s a := ⟨fun i hi => h.1 i (mem_insert_of_mem hi),
      fun i hi => h.2 i (mem_insert_of_mem hi)⟩
    obtain ⟨e,he,hev,hc⟩ := ih h0
    have hx := h.1 j (mem_insert_self ..)
    have hm := h.2 j (mem_insert_self ..)
    let f := Expansion.theta hm.room (a j) hx (W j)
    have hf : f.fits p := Expansion.theta_fits _ _ _ _ le_rfl
    have hq := f.joint_fits e hf he
    refine ⟨f.joint e 1,hq,?_,?_⟩
    · intro x hcl
      rw [Expansion.joint_eval _ _ _ hcl,prod_insert hj]
      simp only [f,Expansion.theta_eval,pow_one,hev x hcl]
    intro i
    have hsh : Shrinks p (enlarged (manual e ∅) (dworkGamma p * a j) (W j)) := by
      rw [← add_manual e he ∅ hx hm]
      exact manual_shrinks _ hq _
    have hstep := step_comm (conn_raise ∅ i s h0.1 h0.2) (hc i)
      (e.bound_powers (digit p ∅ ∅) he (W j)) hx hm hsh
    rw [add_manual e he ∅ hx hm]
    simp only [connection,sum_insert hj,add_left_comm,add_comm,lifted,pow_one] at hstep ⊢
    exact hstep

variable [Fintype J]

theorem steps (h : supported p r W univ a) (hd : 0 < d) :
    ∃ e : Expansion p I r, e.realizes d a W ∧ ∀ i,
      ((p:ℂ_[p])^d) • (twistedE r ∅ (lifted d a) W i * e.operator hd ∅ ∅) =
        e.operator hd ∅ ∅ * twistedE r ∅ a W i := by
  induction d with
  | zero => omega
  | succ d ih =>
    have h' : supported p r W univ (lifted d a) := by
      refine ⟨fun j hj => ?_, h.2⟩
      rw [lifted,norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (h.1 j hj)
    obtain ⟨f,hf,hfe,hfc⟩ := one_step h'
    rcases Nat.eq_zero_or_pos d with rfl|hd'
    · simp only [show lifted 0 a = a by funext j; simp [lifted]] at hfe hfc
      refine ⟨f,⟨by simpa,fun x hx => ?_⟩,?_⟩
      · rw [hfe x hx]
        simp [Expansion.split]
      · intro i
        simp only [twistedE,Expansion.operator,Nat.zero_add,pow_one]
        exact hfc i
    obtain ⟨e,he,hc⟩ := ih hd'
    have hg := e.join_steps f he.1 hf (Fact.out : p.Prime).pos
    refine ⟨e.joint f (p^d),⟨by simpa [pow_succ],?_⟩,?_⟩
    · intro x hx
      have hx' : ClosedPoint (fun i => x i^(p^d)) := fun i => by
        rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hx i)
      rw [Expansion.joint_eval _ _ _ hx, he.2 _ hx, hfe _ hx',← prod_mul_distrib]
      refine prod_congr rfl fun j _ => ?_
      rw [Expansion.split,Expansion.split,prod_range_succ,Expansion.mon_pow,lifted,mul_pow]
    intro i
    have hh : p ≤ p^d*p := by
      rw [← pow_succ]; exact p_le _ hd
    have hg' : (e.joint f (p^d)).operator hd ∅ ∅ =
        manual f ∅ * e.operator hd' ∅ ∅ := by
      refine Eq.trans ?_ (join e f ∅ (p_le _ hd') le_rfl hh he.1 hf)
      unfold Expansion.operator
      congr 1
    have hle : lifted (d+1) a = lifted 1 (lifted d a) := by
      funext j
      simp only [lifted,pow_succ p d,pow_one,pow_mul]
    rw [hg',hle,pow_succ,mul_smul,← mul_assoc,← smul_mul_assoc]
    have hfc' : (p:ℂ_[p]) •
        (twistedE r ∅ (lifted 1 (lifted d a)) W i * manual f ∅) =
        manual f ∅ * twistedE r ∅ (lifted d a) W i := hfc i
    rw [hfc',mul_assoc,← mul_smul_comm,hc,mul_assoc]

theorem full (hd : 0 < d) (x : J → FF p d 1)
    (h : supported p r W univ (fun j => lift p d 1 (x j))) :
    let a := fun j => lift p d 1 (x j)
    ∃ e : Expansion p I r, e.realizes d a W ∧
      ∀ (c : Finset I → I → ℂ_[p]) (U S : Finset I),
        arrow p a W r ∅ c U S * Reduction.L hd ∅ e S =
          Reduction.L hd ∅ e U * arrow p a W r ∅ c U S := by
  intro a
  obtain ⟨e,he,hc⟩ := steps (a:=a) h hd
  have hr : lifted d a = a := by
    funext j
    simpa [lifted,a] using fixed_base hd (show 0 < 1 by decide) (x j)
  refine ⟨e,he,arrow_comm hd he.1 h ?_⟩
  simpa only [hr] using hc

end TgfqtLongProof.EvalSum.Affine
end
end

/- FrobeniusARadius -/
section
/-!
# Restriction of the Frobenius and gauge operators

Commutation with the differential can be established on one radius and
then tested on the common monomial basis. All diagonal coefficients of
all powers agree under these restrictions.
-/

noncomputable section
namespace TgfqtLongProof.EvalSum.Affine

open Finset Dwork Narrow TgfqtLongProof.EvalSum.Action Filter Topology
open scoped Classical

variable {I J : Type} [Fintype I] {p d : ℕ} [Fact p.Prime] {l r R : Radius}

def Rel (h : l.r ≤ r.r) (A : Op p I l) (B : Op p I r) :=
  A.comp (includeMap p I h) = (includeMap p I h).comp B

section

variable {h : l.r ≤ r.r} {A C : Op p I l} {B D : Op p I r}

theorem Rel.mul (ha : Rel h A B) (hc : Rel h C D) : Rel h (A * C) (B * D) := by
  unfold Rel at *
  rw [ContinuousLinearMap.mul_def,ContinuousLinearMap.comp_assoc,hc,
    ← ContinuousLinearMap.comp_assoc,ha,ContinuousLinearMap.comp_assoc,
    ContinuousLinearMap.mul_def]

theorem Rel.inv {U : (Op p I l)ˣ} {V : (Op p I r)ˣ} (hU : Rel h U.val V.val) :
    Rel h (U⁻¹).val (V⁻¹).val := by
  have he (x : TSeries p I r) : U.val (includeMap p I h x) = includeMap p I h (V.val x) :=
    DFunLike.congr_fun (show U.val.comp (includeMap p I h) = (includeMap p I h).comp V.val from hU) x
  ext1 x
  change (U⁻¹).val (includeMap p I h x) = includeMap p I h ((V⁻¹).val x)
  have he' := congrArg (U⁻¹).val (he ((V⁻¹).val x))
  change ((U⁻¹).val * U.val) _ = (U⁻¹).val (includeMap p I h ((V.val * (V⁻¹).val) x)) at he'
  rw [Units.inv_mul,Units.mul_inv] at he'
  exact he'.symm

theorem Rel.trace (ha : Rel h A B) (n : ℕ) :
    nuclearTrace (A ^ n) = nuclearTrace (B ^ n) := by
  have hp := Reduction.push_power _ (Eq.symm ha) n
  refine tsum_congr fun m => ?_
  have he : includeMap p I h ((B^n) (basic p r m)) = (A^n) (includeMap p I h (basic p r m)) :=
    DFunLike.congr_fun hp _
  rw [inc_basic] at he
  exact congrArg (fun y : TSeries p I l => y m) he.symm

theorem Rel.equal (ha : Rel h A B) (hc : Rel h C D) (he : B = D) : A = C := by
  subst D
  apply on_basis
  intro m
  change A (basic p l m) = C (basic p l m)
  rw [← inc_basic h]
  exact DFunLike.congr_fun (Eq.trans ha (Eq.symm hc)) _

end

theorem rel_trim (e : Expansion p I R) (hd : 0 < d) (he : e.fits (p^d))
    (hl : l.r ≤ R.r) (hr : r.r ≤ R.r) (h : l.r ≤ r.r) (S : Finset I) :
    Rel h (Reduction.L hd ∅ (Wide.trim e hl) S) (Reduction.L hd ∅ (Wide.trim e hr) S) := by
  rw [Rel,Reduction.L,Reduction.L,ContinuousLinearMap.smul_comp,ContinuousLinearMap.comp_smul]
  exact congrArg _ (Wide.act_nat (Wide.trim e hr) h (digit (p^d) ∅ S) (p_le p hd) he).symm

variable [Fintype J] {a b : J → ℂ_[p]} {W : J → Index I}

theorem choose_radius (x : J → FF p d 1) (W : J → Index I)
    (hb : ∀ j, ‖lift p d 1 (x j) - b j‖ < 1) :
    ∃ R, supported p R W univ (fun j => lift p d 1 (x j)) ∧
      near R (fun j => lift p d 1 (x j)) b W := by
  have hh : ∀ᶠ t : ℝ in 𝓝[>] 1, ∀ j, t ^ (p * total (W j)) < maxDist p ∧
      ‖lift p d 1 (x j) - b j‖ * t ^ (p * total (W j)) < 1 := by
    refine eventually_all.mpr fun j => ?_
    have h₁ : Continuous fun t : ℝ => t ^ (p * total (W j)) := by fun_prop
    have h₂ : Continuous fun t : ℝ => ‖lift p d 1 (x j) - b j‖ * t ^ (p * total (W j)) :=
      by fun_prop
    exact (h₁.continuousWithinAt.eventually (gt_mem_nhds (by simpa using high p))).and
      (h₂.continuousWithinAt.eventually (gt_mem_nhds (by simpa using hb j)))
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 1, 1 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,he⟩ := (ht.and hh).exists
  exact ⟨⟨t,ht⟩,⟨fun _ _ => lift_bound _,fun j _ => (he j).1⟩,fun j => (he j).2⟩

theorem rel_exp (ha : supported p R W univ a) (hb : near R a b W)
    (U : ∀ r : Radius, r.r ≤ R.r → (Op p I r)ˣ)
    (hU : ∀ r hr, (U r hr).val = NormedSpace.exp (adjust r a b W))
    (hl : l.r ≤ R.r) (hr : r.r ≤ R.r) (h : l.r ≤ r.r) :
    Rel h (U l hl).val (U r hr).val := by
  rw [hU,hU]
  exact exp_nat h (supp_less ha hr) (near_less hb hr)

end TgfqtLongProof.EvalSum.Affine
end
end

/- FrobeniusATower -/
section
/-!
# Compatible affine Frobenius maps for a polynomial lift

The initial splitting function uses the Teichmüller lift of each
coefficient. Conjugation by a small exponential changes the differential
to that of the prescribed polynomial lift without altering any trace.
-/

noncomputable section
namespace TgfqtLongProof.EvalSum.Affine

open Finset Dwork Narrow TgfqtLongProof.EvalSum.Action
open scoped Classical

variable {I J : Type} [Fintype I] [Fintype J] {p d : ℕ} [Fact p.Prime]

theorem tower (hd : 0 < d) (x : J → FF p d 1) (W : J → Index I)
    (b : J → ℂ_[p]) (c : Finset I → I → ℂ_[p])
    (hb : ∀ j, ‖lift p d 1 (x j) - b j‖ < 1) :
    Nonempty (Tower b W c (twisted x W ∅)) := by
  let a := fun j => lift p d 1 (x j)
  obtain ⟨R,ha,hnear⟩ := choose_radius x W hb
  obtain ⟨e,he,hc⟩ := full hd x ha
  have hunit (r : Radius) (hr : r.r ≤ R.r) :
      ∃ U : (Op p I r)ˣ, U.val = NormedSpace.exp (adjust r a b W) :=
    is_unit (supp_less ha hr) (near_less hnear hr)
  choose U hU using hunit
  let Z (r : Radius) (hr : r.r ≤ R.r) (S : Finset I) :=
    Reduction.L hd ∅ (Wide.trim e hr) S
  let F (r : Radius) (hr : r.r ≤ R.r) (S : Finset I) :=
    (U r hr).val * Z r hr S * ((U r hr)⁻¹).val
  have hcj (r : Radius) (hr : r.r ≤ R.r) (S : Finset I) :
      F r hr S * (U r hr).val = (U r hr).val * Z r hr S := by
    rw [show F r hr S = _ from rfl,mul_assoc,Units.inv_mul,mul_one]
  have hn (r : Radius) (hr : r.r ≤ R.r) (S : Finset I) : IsNuclear (F r hr S) :=
    ((((Wide.trim e hr).act_nuc _ _ he.1).smul _).comp_left (U r hr).val).comp_right
      ((U r hr)⁻¹).val
  have hnat (l : Radius) (hl : l.r ≤ R.r) (r : Radius) (hr : r.r ≤ R.r)
      (h : l.r ≤ r.r) (S : Finset I) : Rel h (F l hl S) (F r hr S) := by
    have hu := rel_exp ha hnear U hU hl hr h
    exact (hu.mul (rel_trim e hd he.1 hl hr h S)).mul hu.inv
  have hcomm (i j : Finset I) :
      chainMap R b W ∅ c i j * F R le_rfl j = F R le_rfl i * chainMap R b W ∅ c i j := by
    have hi (u v : Finset I) : chainMap R b W ∅ c u v * (U R le_rfl).val =
        (U R le_rfl).val * arrow p a W R ∅ c u v := by
      rw [hU]
      exact intertwines ha hnear ∅ c u v
    exact Wide.mat_comm (U R le_rfl) (hcj R le_rfl) hi (hc c) i j
  refine ⟨⟨R,F,hn,?_,?_,hnat,?_⟩⟩
  · intro r hr i j
    have hδ : Rel hr (chainMap r b W ∅ c i j) (chainMap R b W ∅ c i j) :=
      Wide.natural hr b W ∅ c i j
    exact (hδ.mul (hnat r hr R le_rfl hr j)).equal
      ((hnat r hr R le_rfl hr i).mul hδ) (hcomm i j)
  · intro r hr n hn'
    rw [formula x W hd he hn']
    refine sum_congr rfl fun S _ => ?_
    rw [(hnat r hr R le_rfl hr S).trace]
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn'.ne'
    exact congrArg _ (Reduction.conjugate_trace (U R le_rfl) (hcj R le_rfl S)
      (hn R le_rfl S) m)
  intro l hl r hr S n _
  exact ((hnat l hl R le_rfl hl S).trace n).trans ((hnat r hr R le_rfl hr S).trace n).symm

end TgfqtLongProof.EvalSum.Affine
end
end
