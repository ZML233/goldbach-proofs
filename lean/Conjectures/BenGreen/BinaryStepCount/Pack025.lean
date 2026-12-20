import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Equiv.Set
import Mathlib.MeasureTheory.Measure.Portmanteau
import Conjectures.BenGreen.BinaryStepCount.Pack016
import Conjectures.BenGreen.BinaryStepCount.Pack020

-- Adapted and combined from Asad-Shahab/math-results, binary-step-counting, Apache-2.0.
-- Green17/ProjectionBound.lean
section
open scoped BigOperators

namespace Green17

 
theorem weighted_sq_norm_sum_orthogonal {X M : Type*}
    (s : Finset X) (m : Finset M) (w : X → ℝ) (φ : M → X → ℂ)
    (horth : ∀ a ∈ m, ∀ b ∈ m, a ≠ b →
      ∑ x ∈ s, (w x : ℂ) * (φ a x * star (φ b x)) = 0) :
    ∑ x ∈ s, w x * ‖∑ a ∈ m, φ a x‖ ^ 2 =
      ∑ a ∈ m, ∑ x ∈ s, w x * ‖φ a x‖ ^ 2 := by
  classical
  have hnorm (a : ℂ) : a * star a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.ofReal_pow]; exact Complex.mul_conj' a
  have hpoint (x : X) :
      ((w x * ‖∑ a ∈ m, φ a x‖ ^ 2 : ℝ) : ℂ) =
        ∑ a ∈ m, ∑ b ∈ m, (w x : ℂ) * (φ a x * star (φ b x)) := by
    rw [Complex.ofReal_mul, ← hnorm, star_sum, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.mul_sum, Finset.mul_sum]
  have hcast :
      ((∑ x ∈ s, w x * ‖∑ a ∈ m, φ a x‖ ^ 2 : ℝ) : ℂ) =
        ((∑ a ∈ m, ∑ x ∈ s, w x * ‖φ a x‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    calc
      _ = ∑ x ∈ s, ∑ a ∈ m, ∑ b ∈ m, (w x : ℂ) * (φ a x * star (φ b x)) := by
        apply Finset.sum_congr rfl
        intro x hx
        simpa only [Complex.ofReal_mul, Complex.ofReal_pow] using hpoint x
      _ = ∑ a ∈ m, ∑ b ∈ m, ∑ x ∈ s, (w x : ℂ) * (φ a x * star (φ b x)) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro a ha
        rw [Finset.sum_comm]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [Finset.sum_eq_single a]
        · simp only [hnorm, Complex.ofReal_pow]
        · intro b hb hba
          exact horth a ha b hb hba.symm
        · exact fun h => (h ha).elim
  exact_mod_cast hcast

 
theorem weighted_sq_projection_error_le_influence {X M I : Type*} [DecidableEq I]
    (s : Finset X) (m : Finset M) (u : Finset I)
    (w : X → ℝ) (φ : M → X → ℂ) (support : M → Finset I)
    (hw : ∀ x ∈ s, 0 ≤ w x)
    (horth : ∀ a ∈ m, ∀ b ∈ m, a ≠ b →
      ∑ x ∈ s, (w x : ℂ) * (φ a x * star (φ b x)) = 0) :
    ∑ x ∈ s, w x * ‖(∑ a ∈ m, φ a x) -
        ∑ a ∈ m.filter (fun a => Disjoint u (support a)), φ a x‖ ^ 2 ≤
      ∑ i ∈ u, ∑ a ∈ m, if i ∈ support a then
        ∑ x ∈ s, w x * ‖φ a x‖ ^ 2 else 0 := by
  classical
  let lost := m.filter (fun a => ¬Disjoint u (support a))
  let mass (a : M) := ∑ x ∈ s, w x * ‖φ a x‖ ^ 2
  have he (x : X) :
      (∑ a ∈ m, φ a x) - ∑ a ∈ m.filter (fun a => Disjoint u (support a)), φ a x =
        ∑ a ∈ lost, φ a x := by
    have h := Finset.sum_filter_add_sum_filter_not m (fun a => Disjoint u (support a))
      (fun a => φ a x)
    rw [← h]
    exact add_sub_cancel_left _ _
  simp only [he]
  rw [weighted_sq_norm_sum_orthogonal s lost w φ
    (fun a ha b hb hne => horth a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hne)]
  change (∑ a ∈ lost, mass a) ≤ ∑ i ∈ u, ∑ a ∈ m, if i ∈ support a then mass a else 0
  rw [show (∑ i ∈ u, ∑ a ∈ m, if i ∈ support a then mass a else 0) =
      ∑ a ∈ m, ∑ i ∈ u, if i ∈ support a then mass a else 0 from Finset.sum_comm]
  rw [Finset.sum_filter]
  have hm (a : M) : 0 ≤ mass a :=
    Finset.sum_nonneg fun x hx => mul_nonneg (hw x hx) (sq_nonneg _)
  apply Finset.sum_le_sum
  intro a ha
  by_cases hd : Disjoint u (support a)
  · simp only [not_true_eq_false, hd, ite_false]
    exact Finset.sum_nonneg (fun i hi => by split <;> simp_all)
  · simp only [hd, not_false_eq_true, ite_true]
    rw [Finset.disjoint_left] at hd
    push Not at hd
    obtain ⟨i, hi, his⟩ := hd
    have hsingle := Finset.single_le_sum (s := u)
      (f := fun j => if j ∈ support a then mass a else 0)
      (fun j hj => by split <;> simp_all [hm a]) hi
    simpa [his] using hsingle

 
theorem norm_weighted_phase_test_sub_le_sqrt {X : Type*}
    (s : Finset X) (w d : X → ℝ) (phase f g : X → ℂ)
    (hw : ∀ x ∈ s, 0 ≤ w x) (hs : ∑ x ∈ s, w x = 1)
    (hp : ∀ x ∈ s, ‖phase x‖ ≤ 1)
    (C : ℝ) (hC : 0 ≤ C)
    (hLip : ∀ x ∈ s, ‖f x - g x‖ ≤ C * d x) :
    ‖(∑ x ∈ s, ((w x : ℂ) * phase x) * f x) -
        ∑ x ∈ s, ((w x : ℂ) * phase x) * g x‖ ≤
      C * Real.sqrt (∑ x ∈ s, w x * (d x) ^ 2) := by
  rw [← Finset.sum_sub_distrib]
  simp only [← mul_sub]
  have hwsq (x : X) (hx : x ∈ s) : (Real.sqrt (w x)) ^ 2 = w x :=
    Real.sq_sqrt (hw x hx)
  have h1 : (∑ x ∈ s, Real.sqrt (w x) * (Real.sqrt (w x) * d x)) =
      ∑ x ∈ s, w x * d x := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [← mul_assoc, ← pow_two, hwsq x hx]
  have h2 : (∑ x ∈ s, (Real.sqrt (w x) * d x) ^ 2) =
      ∑ x ∈ s, w x * (d x) ^ 2 := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [mul_pow, hwsq x hx]
  have h3 : (∑ x ∈ s, (Real.sqrt (w x)) ^ 2) = 1 := by
    rw [← hs]
    exact Finset.sum_congr rfl hwsq
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt s (fun x => Real.sqrt (w x))
    (fun x => Real.sqrt (w x) * d x)
  rw [h1, h2, h3, Real.sqrt_one, one_mul] at hcs
  calc
    _ ≤ ∑ x ∈ s, ‖((w x : ℂ) * phase x) * (f x - g x)‖ := norm_sum_le _ _
    _ ≤ ∑ x ∈ s, w x * (C * d x) := by
      apply Finset.sum_le_sum
      intro x hx
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw x hx)]
      calc
        _ ≤ w x * ‖f x - g x‖ :=
          mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (hw x hx) (hp x hx)) (norm_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_left (hLip x hx) (hw x hx)
    _ = C * ∑ x ∈ s, w x * d x := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hcs hC

 
theorem sum_avoiding_modes_eq_of_eq_off_deleted {I S M : Type*} [DecidableEq I]
    (m : Finset M) (u : Finset I) (support : M → Finset I)
    (φ : M → (I → S) → ℂ)
    (hmode : ∀ a ∈ m, ∀ x y, (∀ i ∈ support a, x i = y i) → φ a x = φ a y)
    (x y : I → S) (hxy : ∀ i ∉ u, x i = y i) :
    (∑ a ∈ m.filter (fun a => Disjoint u (support a)), φ a x) =
      ∑ a ∈ m.filter (fun a => Disjoint u (support a)), φ a y := by
  classical
  apply Finset.sum_congr rfl
  intro a ha
  obtain ⟨ham, hdis⟩ := Finset.mem_filter.mp ha
  apply hmode a ham x y
  intro i hi
  exact hxy i (fun hui => (Finset.disjoint_left.mp hdis) hui hi)

 
theorem sum_coordinate_influence_eq {I M : Type*} [DecidableEq I] [Fintype I]
    (m : Finset M) (support : M → Finset I) (mass : M → ℝ) :
    (∑ i : I, ∑ a ∈ m, if i ∈ support a then mass a else 0) =
      ∑ a ∈ m, (support a).card * mass a := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  rw [← Finset.sum_filter]
  simp [Finset.sum_const, nsmul_eq_mul]

 
theorem sum_coordinate_influence_le_of_degree {I M : Type*} [DecidableEq I] [Fintype I]
    (m : Finset M) (support : M → Finset I) (mass : M → ℝ) (D : ℕ)
    (hm : ∀ a ∈ m, 0 ≤ mass a) (hD : ∀ a ∈ m, (support a).card ≤ D) :
    (∑ i : I, ∑ a ∈ m, if i ∈ support a then mass a else 0) ≤
      D * (∑ a ∈ m, mass a) := by
  rw [sum_coordinate_influence_eq, Finset.mul_sum]
  exact Finset.sum_le_sum fun a ha =>
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hD a ha)) (hm a ha)

end Green17
end

-- Green17/CoordinateDeletion.lean
section
open Filter
open scoped BigOperators Topology

namespace Green17

 
theorem exists_subset_weight_between {I : Type*} [DecidableEq I]
    (s : Finset I) (h : I → ℝ) (t : ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ h i) (h1 : ∀ i ∈ s, h i ≤ 1)
    (ht : 0 ≤ t) (hreach : t ≤ ∑ i ∈ s, h i) :
    ∃ u ⊆ s, t ≤ ∑ i ∈ u, h i ∧ (∑ i ∈ u, h i) ≤ t + 1 := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨∅, Finset.Subset.refl _, ?_, ?_⟩
    · exact hreach
    · simpa using (show 0 ≤ t + 1 by linarith)
  | @insert a s ha ih =>
    by_cases hp : t ≤ ∑ i ∈ s, h i
    · obtain ⟨u, hu, hul, huh⟩ := ih
        (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi => h1 i (Finset.mem_insert_of_mem hi)) hp
      exact ⟨u, hu.trans (Finset.subset_insert _ _), hul, huh⟩
    · refine ⟨insert a s, Finset.Subset.refl _, hreach, ?_⟩
      rw [Finset.sum_insert ha]
      linarith [h1 a (Finset.mem_insert_self _ _)]

 
theorem exists_subset_large_deficit_small_influence {I : Type*} [DecidableEq I]
    (s : Finset I) (h inf : I → ℝ) (t κ B : ℝ)
    (hh0 : ∀ i ∈ s, 0 ≤ h i) (hh1 : ∀ i ∈ s, h i ≤ 1)
    (hi0 : ∀ i ∈ s, 0 ≤ inf i)
    (ht : 0 ≤ t) (hκ : 0 < κ)
    (hbudget : (∑ i ∈ s, inf i) ≤ B)
    (hlarge : κ * t + B ≤ κ * (∑ i ∈ s, h i)) :
    ∃ u ⊆ s, t ≤ ∑ i ∈ u, h i ∧ (∑ i ∈ u, h i) ≤ t + 1 ∧
      (∑ i ∈ u, inf i) ≤ κ * (t + 1) := by
  classical
  let good := s.filter (fun i => inf i ≤ κ * h i)
  let bad := s.filter (fun i => ¬inf i ≤ κ * h i)
  have hg : good ⊆ s := Finset.filter_subset _ _
  have hb : bad ⊆ s := Finset.filter_subset _ _
  have hbad : κ * (∑ i ∈ bad, h i) ≤ B := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ i ∈ bad, inf i := Finset.sum_le_sum fun i hi =>
        (lt_of_not_ge (Finset.mem_filter.mp hi).2).le
      _ ≤ ∑ i ∈ s, inf i := Finset.sum_le_sum_of_subset_of_nonneg hb
        (fun i hi _ => hi0 i hi)
      _ ≤ B := hbudget
  have hsplit : ∑ i ∈ good, h i + ∑ i ∈ bad, h i = ∑ i ∈ s, h i :=
    Finset.sum_filter_add_sum_filter_not s (fun i => inf i ≤ κ * h i) h
  have hgreach : t ≤ ∑ i ∈ good, h i := by
    apply (mul_le_mul_iff_right₀ hκ).mp
    have hsplit' := congrArg (fun x : ℝ => κ * x) hsplit
    rw [mul_add] at hsplit'
    linarith
  obtain ⟨u, hu, hreach, hupper⟩ := exists_subset_weight_between good h t
    (fun i hi => hh0 i (hg hi)) (fun i hi => hh1 i (hg hi)) ht hgreach
  refine ⟨u, hu.trans hg, hreach, hupper, ?_⟩
  calc
    _ ≤ ∑ i ∈ u, κ * h i := Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp (hu hi)).2
    _ = κ * ∑ i ∈ u, h i := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hupper hκ.le

 
theorem eventually_exists_coordinate_deletion_of_tendsto_atTop
    (F : Filter ℕ) (N : ℕ → ℕ) (h inf : (n : ℕ) → Fin (N n) → ℝ)
    (hh0 : ∀ n i, 0 ≤ h n i) (hh1 : ∀ n i, h n i ≤ 1)
    (hi0 : ∀ n i, 0 ≤ inf n i)
    (hescape : Tendsto (fun n => ∑ i, h n i) F atTop)
    (B : ℝ) (hbudget : ∀ᶠ n in F, (∑ i, inf n i) ≤ B)
    (t ε : ℝ) (ht : 0 ≤ t) (hε : 0 < ε) :
    ∀ᶠ n in F, ∃ u : Finset (Fin (N n)),
      t ≤ ∑ i ∈ u, h n i ∧ (∑ i ∈ u, inf n i) ≤ ε := by
  let κ := ε / (t + 1)
  have hκ : 0 < κ := div_pos hε (by linarith)
  have hsmall : κ * (t + 1) = ε := div_mul_cancel₀ _ (by linarith)
  filter_upwards [hbudget, tendsto_atTop.1 hescape ((κ * t + B) / κ)] with n hn hn'
  obtain ⟨u, _, hlo, _, hhi⟩ := exists_subset_large_deficit_small_influence
    Finset.univ (h n) (inf n) t κ B (fun i _ => hh0 n i) (fun i _ => hh1 n i)
    (fun i _ => hi0 n i) ht hκ hn (by
      simpa only [mul_comm κ] using (div_le_iff₀ hκ).mp hn')
  exact ⟨u, hlo, hhi.trans_eq hsmall⟩

 
theorem norm_independent_phase_test_le {X Y : Type*}
    (s : Finset X) (t : Finset Y) (wx : X → ℝ) (wy : Y → ℝ)
    (zx : X → ℂ) (zy fn : Y → ℂ)
    (hy0 : ∀ j ∈ t, 0 ≤ wy j) (hy1 : ∑ j ∈ t, wy j = 1)
    (hzy : ∀ j ∈ t, ‖zy j‖ ≤ 1) (hfn : ∀ j ∈ t, ‖fn j‖ ≤ 1) :
    ‖∑ i ∈ s, ∑ j ∈ t, ((wx i : ℂ) * zx i) * ((wy j : ℂ) * zy j * fn j)‖ ≤
      ‖∑ i ∈ s, (wx i : ℂ) * zx i‖ := by
  have hfac :
      (∑ i ∈ s, ∑ j ∈ t, ((wx i : ℂ) * zx i) * ((wy j : ℂ) * zy j * fn j)) =
      (∑ i ∈ s, ((wx i : ℂ) * zx i)) * (∑ j ∈ t, ((wy j : ℂ) * zy j * fn j)) := by
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
  rw [hfac, norm_mul]
  apply mul_le_of_le_one_right (norm_nonneg _)
  calc
    _ ≤ ∑ j ∈ t, ‖((wy j : ℂ) * zy j * fn j)‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ t, wy j := by
      apply Finset.sum_le_sum
      intro j hj
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hy0 j hj)]
      exact (mul_le_of_le_one_right (mul_nonneg (hy0 j hj) (norm_nonneg _)) (hfn j hj)).trans
        (mul_le_of_le_one_right (hy0 j hj) (hzy j hj))
    _ = 1 := hy1

 
theorem tendsto_zero_of_coordinate_deletion_bound
    (F : Filter ℕ) (N : ℕ → ℕ) (h inf : (n : ℕ) → Fin (N n) → ℝ)
    (hh0 : ∀ n i, 0 ≤ h n i) (hh1 : ∀ n i, h n i ≤ 1)
    (hi0 : ∀ n i, 0 ≤ inf n i)
    (hescape : Tendsto (fun n => ∑ i, h n i) F atTop)
    (B : ℝ) (hbudget : ∀ᶠ n in F, (∑ i, inf n i) ≤ B)
    (M : ℕ → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ n (u : Finset (Fin (N n))), ‖M n‖ ≤
      C * Real.sqrt (∑ i ∈ u, inf n i) + Real.exp (-(∑ i ∈ u, h n i))) :
    Tendsto M F (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun tol htol => ?_
  have hexp : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have he := Metric.tendsto_nhds.1 hexp (tol / 2) (by linarith)
  obtain ⟨T, hT⟩ := eventually_atTop.1 he
  let t := max 0 T
  have ht0 : 0 ≤ t := le_max_left _ _
  have ht : Real.exp (-t) < tol / 2 := by
    simpa [Real.dist_eq, abs_of_nonneg (Real.exp_pos _).le] using hT t (le_max_right _ _)
  let q := tol / (2 * (C + 1))
  have hq : 0 < q := div_pos htol (by positivity)
  have hqC : C * q ≤ tol / 2 := by
    calc
      _ ≤ (C + 1) * q := mul_le_mul_of_nonneg_right (by linarith) hq.le
      _ = tol / 2 := by
        dsimp [q]
        field_simp
  filter_upwards [eventually_exists_coordinate_deletion_of_tendsto_atTop F N h inf
    hh0 hh1 hi0 hescape B hbudget t (q ^ 2) ht0 (sq_pos_of_pos hq)] with n hn
  obtain ⟨u, hu₁, hu₂⟩ := hn
  rw [dist_zero_right]
  refine (hbound n u).trans_lt ?_
  have hsu : Real.sqrt (∑ i ∈ u, inf n i) ≤ q := by
    rw [← Real.sqrt_sq hq.le]
    exact Real.sqrt_le_sqrt hu₂
  have h₁ := (mul_le_mul_of_nonneg_left hsu hC).trans hqC
  have h₂ : Real.exp (-(∑ i ∈ u, h n i)) < tol / 2 :=
    (Real.exp_le_exp.mpr (neg_le_neg hu₁)).trans_lt ht
  linarith

end Green17
end

-- Green17/TensorDeletion.lean
section
open scoped BigOperators

namespace Green17

 
theorem norm_tensor_phase_test_off_deleted_le {I S : Type*} [Fintype I] [DecidableEq I]
    [Fintype S]
    (u : Finset I) (w : I → S → ℝ) (z : I → S → ℂ)
    (fn : ({i : I // i ∉ u} → S) → ℂ)
    (h0 : ∀ i j, 0 ≤ w i j) (h1 : ∀ i, ∑ j, w i j = 1)
    (hz : ∀ i j, ‖z i j‖ ≤ 1) (hfn : ∀ y, ‖fn y‖ ≤ 1) :
    ‖∑ x : I → S, (∏ i, (w i (x i) : ℂ) * z i (x i)) * fn (fun i => x i)‖ ≤
      Real.exp (-(∑ i ∈ u, (1 - ‖∑ a : S, (w i a : ℂ) * z i a‖))) := by
  classical
  let X := {i : I // i ∈ u} → S
  let Y := {i : I // i ∉ u} → S
  let wx (x : X) := ∏ i : {i : I // i ∈ u}, w i (x i)
  let wy (y : Y) := ∏ i : {i : I // i ∉ u}, w i (y i)
  let zx (x : X) := ∏ i : {i : I // i ∈ u}, z i (x i)
  let zy (y : Y) := ∏ i : {i : I // i ∉ u}, z i (y i)
  let e : (I → S) ≃ X × Y := Equiv.piEquivPiSubtypeProd (· ∈ u) (fun _ => S)
  have hsplit :
      (∑ x : I → S, (∏ i, (w i (x i) : ℂ) * z i (x i)) * fn (fun i => x i)) =
        ∑ p : X × Y, ((wx p.1 : ℂ) * zx p.1) * ((wy p.2 : ℂ) * zy p.2 * fn p.2) := by
    apply Fintype.sum_equiv e
    intro x
    change (∏ i, (w i (x i) : ℂ) * z i (x i)) * fn (fun i => x i) =
      ((wx (fun i => x i) : ℂ) * zx (fun i => x i)) *
        ((wy (fun i => x i) : ℂ) * zy (fun i => x i) * fn (fun i => x i))
    dsimp [wx, wy, zx, zy]
    push_cast
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← mul_assoc]
    congr 1
    let f (i : I) := (w i (x i) : ℂ) * z i (x i)
    have hcompl : (∏ i : {i : I // i ∉ u}, f i) = ∏ i ∈ uᶜ, f i :=
      (Finset.prod_subtype (uᶜ) (fun i => Finset.mem_compl) f).symm
    change (∏ i, f i) = (∏ i ∈ u.attach, f i) * ∏ i : {i : I // i ∉ u}, f i
    have hu : Disjoint u uᶜ := Finset.disjoint_left.mpr fun i hi hic => Finset.mem_compl.mp hic hi
    rw [Finset.prod_attach, hcompl, ← Finset.prod_union hu]
    simp
  have hweight0 (y : Y) : 0 ≤ wy y := Finset.prod_nonneg fun i _ => h0 i (y i)
  have hweight1 : ∑ y : Y, wy y = 1 := by
    dsimp [wy]
    rw [← Fintype.prod_sum]
    simp [h1]
  have hremain (y : Y) : ‖zy y‖ ≤ 1 := by
    dsimp [zy]
    rw [Complex.norm_prod]
    exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) (fun i _ => hz i (y i))
  rw [hsplit, Fintype.sum_prod_type]
  refine (norm_independent_phase_test_le Finset.univ Finset.univ wx wy zx zy fn
    (fun j _ => hweight0 j) hweight1 (fun j _ => hremain j) (fun j _ => hfn j)).trans ?_
  have hmean : (∑ x : X, (wx x : ℂ) * zx x) =
      ∏ i : {i : I // i ∈ u}, ∑ j : S, (w i j : ℂ) * z i j := by
    dsimp [wx, zx]
    push_cast
    simp_rw [← Finset.prod_mul_distrib]
    exact (Fintype.prod_sum (fun (i : {i : I // i ∈ u}) j => (w i j : ℂ) * z i j)).symm
  rw [hmean]
  have h := norm_prod_le_exp_neg_deficit
    (Finset.univ : Finset {i : I // i ∈ u})
    (fun i => ∑ j : S, (w i j : ℂ) * z i j)
  rw [Finset.sum_subtype u (p := fun i => i ∈ u) (fun _ => Iff.rfl)
    (fun (i : I) => 1 - ‖∑ j : S, (w i j : ℂ) * z i j‖)]
  exact h

end Green17
end

-- Green17/MixedMoment.lean
section
open Filter
open scoped BigOperators Topology

namespace Green17

 
noncomputable def coordinateProductWeight {I S : Type*} [Fintype I]
    (w : I → S → ℝ) (x : I → S) : ℝ :=
  ∏ i, w i (x i)

 
noncomputable def coordinateProductPhase {I S : Type*} [Fintype I]
    (z : I → S → ℂ) (x : I → S) : ℂ :=
  ∏ i, z i (x i)

 
noncomputable def mixedCoordinateInfluence {I S J M : Type*}
    [Fintype I] [Fintype S] [Fintype J] [DecidableEq I]
    (w : I → S → ℝ) (m : J → Finset M)
    (φ : J → M → (I → S) → ℂ) (support : J → M → Finset I) (i : I) : ℝ :=
  ∑ j, ∑ a ∈ m j, if i ∈ support j a then
    ∑ x : I → S, coordinateProductWeight w x * ‖φ j a x‖ ^ 2 else 0

 
noncomputable def tensorMixedMoment {I S J M : Type*}
    [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (z : I → S → ℂ) (m : J → Finset M)
    (φ : J → M → (I → S) → ℂ) (G : (J → ℂ) → ℂ) : ℂ :=
  ∑ x : I → S, ((coordinateProductWeight w x : ℂ) * coordinateProductPhase z x) *
    G (fun j => ∑ a ∈ m j, φ j a x)

 
theorem norm_tensor_mixed_moment_le_deleted {I S J M : Type*}
    [Fintype I] [DecidableEq I] [Fintype S] [Nonempty S] [Fintype J]
    (w : I → S → ℝ) (z : I → S → ℂ) (m : J → Finset M)
    (φ : J → M → (I → S) → ℂ) (support : J → M → Finset I) (u : Finset I)
    (G : (J → ℂ) → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hw0 : ∀ i s, 0 ≤ w i s) (hw1 : ∀ i, ∑ s, w i s = 1)
    (hz : ∀ i s, ‖z i s‖ ≤ 1) (hG : ∀ v, ‖G v‖ ≤ 1)
    (hLip : ∀ a b, ‖G a - G b‖ ≤ C * Real.sqrt (∑ j, ‖a j - b j‖ ^ 2))
    (horth : ∀ j a, a ∈ m j → ∀ b, b ∈ m j → a ≠ b →
      ∑ x : I → S, (coordinateProductWeight w x : ℂ) *
        (φ j a x * star (φ j b x)) = 0)
    (hmode : ∀ j a, a ∈ m j → ∀ x y : I → S,
      (∀ i ∈ support j a, x i = y i) → φ j a x = φ j a y) :
    ‖tensorMixedMoment w z m φ G‖ ≤
      C * Real.sqrt (∑ i ∈ u, mixedCoordinateInfluence w m φ support i) +
      Real.exp (-(∑ i ∈ u, (1 - ‖∑ s, (w i s : ℂ) * z i s‖))) := by
  classical
  let W := coordinateProductWeight w
  let Z := coordinateProductPhase z
  let X := I → S
  let Y := {i : I // i ∉ u} → S
  let orig (x : X) (j : J) := ∑ a ∈ m j, φ j a x
  let proj (x : X) (j : J) := ∑ a ∈ (m j).filter (fun a => Disjoint u (support j a)), φ j a x
  let extend (y : Y) (i : I) := if h : i ∉ u then y ⟨i, h⟩ else Classical.choice ‹Nonempty S›
  let Psi (y : Y) := G (proj (extend y))
  let d (x : X) := Real.sqrt (∑ j, ‖orig x j - proj x j‖ ^ 2)
  let Iu := ∑ i ∈ u, mixedCoordinateInfluence w m φ support i
  have hw0' (x : X) : 0 ≤ W x := Finset.prod_nonneg fun i _ => hw0 i (x i)
  have hw1' : ∑ x : X, W x = 1 := by
    dsimp [W, coordinateProductWeight]
    rw [← Fintype.prod_sum]
    simp [hw1]
  have hZ (x : X) : ‖Z x‖ ≤ 1 := by
    dsimp [Z, coordinateProductPhase]
    rw [Complex.norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => hz i (x i))
  have hL := norm_weighted_phase_test_sub_le_sqrt
    (Finset.univ : Finset X) W d Z (fun x => G (orig x)) (fun x => G (proj x))
    (fun x _ => hw0' x) hw1' (fun x _ => hZ x) C hC (fun x _ => hLip _ _)
  have hsumD : (∑ x : X, W x * (d x) ^ 2) ≤ Iu := by
    have hpoint (x : X) : (d x) ^ 2 = ∑ j, ‖orig x j - proj x j‖ ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    simp_rw [hpoint, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ j, ∑ i ∈ u, ∑ a ∈ m j, if i ∈ support j a then
        ∑ x : X, W x * ‖φ j a x‖ ^ 2 else 0 := by
        apply Finset.sum_le_sum
        intro j hj
        exact weighted_sq_projection_error_le_influence
          Finset.univ (m j) u W (φ j) (support j)
          (fun x _ => hw0' x) (fun a ha b hb hne => horth j a ha b hb hne)
      _ = Iu := by unfold Iu mixedCoordinateInfluence; apply Finset.sum_comm
  have hind (x : X) (j : J) : proj (extend (fun i => x i)) j = proj x j := by
    apply sum_avoiding_modes_eq_of_eq_off_deleted (m j) u (support j) (φ j)
      (fun a ha x y hxy => hmode j a ha x y hxy)
    intro i hi
    simp [extend, hi]
  have htest (x : X) : Psi (fun i => x i) = G (proj x) := by
    unfold Psi
    exact congrArg G (funext (hind x))
  let T := ∑ x : X, ((W x : ℂ) * Z x) * G (proj x)
  have hT : ‖T‖ ≤ Real.exp (-(∑ i ∈ u, (1 - ‖∑ s, (w i s : ℂ) * z i s‖))) := by
    have ht := norm_tensor_phase_test_off_deleted_le u w z Psi hw0 hw1 hz (fun _ => hG _)
    simp_rw [htest, Finset.prod_mul_distrib] at ht
    exact_mod_cast ht
  have hjoin :
      tensorMixedMoment w z m φ G =
        (tensorMixedMoment w z m φ G - T) + T := (sub_add_cancel _ _).symm
  nth_rw 1 [hjoin]
  exact (norm_add_le _ _).trans (add_le_add
    (hL.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsumD) hC)) hT)

 
theorem mixed_coordinate_influence_budget {I S J M : Type*}
    [Fintype I] [DecidableEq I] [Fintype S] [Fintype J]
    (w : I → S → ℝ) (m : J → Finset M) (φ : J → M → (I → S) → ℂ)
    (support : J → M → Finset I) (D : ℕ)
    (hw0 : ∀ i s, 0 ≤ w i s)
    (hD : ∀ j a, a ∈ m j → (support j a).card ≤ D) :
    (∑ i, mixedCoordinateInfluence w m φ support i) ≤
      (D : ℝ) * ∑ j, ∑ a ∈ m j, ∑ x : I → S,
        coordinateProductWeight w x * ‖φ j a x‖ ^ 2 := by
  unfold mixedCoordinateInfluence
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  exact sum_coordinate_influence_le_of_degree (m j) (support j)
    (fun a => ∑ x : I → S, coordinateProductWeight w x * ‖φ j a x‖ ^ 2)
    D (fun a _ => Finset.sum_nonneg fun x _ => mul_nonneg
      (Finset.prod_nonneg fun i _ => hw0 i (x i)) (sq_nonneg _)) (hD j)

 
theorem tensor_mixed_moment_tendsto_zero
    {S J M : Type*} [Fintype S] [Nonempty S] [Fintype J]
    (F : Filter ℕ) (N : ℕ → ℕ)
    (w : (n : ℕ) → Fin (N n) → S → ℝ) (z : (n : ℕ) → Fin (N n) → S → ℂ)
    (m : ℕ → J → Finset M) (φ : (n : ℕ) → J → M → (Fin (N n) → S) → ℂ)
    (support : (n : ℕ) → J → M → Finset (Fin (N n)))
    (G : (J → ℂ) → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hw0 : ∀ n i s, 0 ≤ w n i s) (hw1 : ∀ n i, ∑ s, w n i s = 1)
    (hz : ∀ n i s, ‖z n i s‖ ≤ 1) (hG : ∀ v, ‖G v‖ ≤ 1)
    (hLip : ∀ a b, ‖G a - G b‖ ≤ C * Real.sqrt (∑ j, ‖a j - b j‖ ^ 2))
    (horth : ∀ n j a, a ∈ m n j → ∀ b, b ∈ m n j → a ≠ b →
      ∑ x : Fin (N n) → S, (coordinateProductWeight (w n) x : ℂ) *
        (φ n j a x * star (φ n j b x)) = 0)
    (hmode : ∀ n j a, a ∈ m n j → ∀ x y : Fin (N n) → S,
      (∀ i ∈ support n j a, x i = y i) → φ n j a x = φ n j a y)
    (hescape : Tendsto (fun n => ∑ i, (1 - ‖∑ s, (w n i s : ℂ) * z n i s‖)) F atTop)
    (B : ℝ) (hbudget : ∀ᶠ n in F, (∑ i, mixedCoordinateInfluence (w n) (m n)
      (φ n) (support n) i) ≤ B) :
    Tendsto (fun n => tensorMixedMoment (w n) (z n) (m n) (φ n) G) F (𝓝 0) := by
  let d (n : ℕ) (i : Fin (N n)) := 1 - ‖∑ s, (w n i s : ℂ) * z n i s‖
  let infl (n : ℕ) := mixedCoordinateInfluence (w n) (m n) (φ n) (support n)
  have hd0 (n : ℕ) (i : Fin (N n)) : 0 ≤ d n i := by
    apply sub_nonneg.mpr
    calc
      _ ≤ ∑ s, ‖(w n i s : ℂ) * z n i s‖ := norm_sum_le _ _
      _ ≤ ∑ s, w n i s := by
        apply Finset.sum_le_sum
        intro s hs
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw0 n i s)]
        exact mul_le_of_le_one_right (hw0 n i s) (hz n i s)
      _ = 1 := hw1 n i
  have hd1 (n : ℕ) (i : Fin (N n)) : d n i ≤ 1 :=
    sub_le_self _ (norm_nonneg _)
  have hinfl (n : ℕ) (i : Fin (N n)) : 0 ≤ infl n i := by
    unfold infl mixedCoordinateInfluence
    apply Finset.sum_nonneg
    intro j hj
    apply Finset.sum_nonneg
    intro a ha
    split
    · exact Finset.sum_nonneg fun x _ => mul_nonneg
        (Finset.prod_nonneg fun k _ => hw0 n k (x k)) (sq_nonneg _)
    · exact le_refl 0
  exact tendsto_zero_of_coordinate_deletion_bound F N d infl hd0 hd1 hinfl hescape B hbudget
    _ C hC (fun n u => norm_tensor_mixed_moment_le_deleted
      (w n) (z n) (m n) (φ n) (support n) u G C hC (hw0 n) (hw1 n) (hz n)
      hG hLip (horth n) (hmode n))

end Green17
end

-- Green17/PhaseLipschitzUniqueness.lean
section
open MeasureTheory Filter Set BoundedContinuousFunction
open scoped Topology ENNReal
namespace Green17.PhaseHaar

variable {A E : Type*} [AddCommGroup A] [Countable A]
variable [PseudoEMetricSpace E] [MeasurableSpace E] [BorelSpace E]
variable (R : AddSubgroup A)

theorem phaseMixed_lipschitz_measure_ext
    (μ ν : Measure (phaseDual R × E)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ (a : A) (g : E →ᵇ ℝ), (∃ L, LipschitzWith L g) →
      (∫ z, g z.2 • phaseTest R a z.1 ∂μ) =
        ∫ z, g z.2 • phaseTest R a z.1 ∂ν) : μ = ν := by
  apply Measure.ext_prod
  intro S T hS hT
  let proj (ρ : Measure (phaseDual R × E)) := (ρ.restrict (Prod.fst ⁻¹' S)).map Prod.snd
  have hpart (ρ : Measure (phaseDual R × E)) (U : Set E) (hU : MeasurableSet U) :
      proj ρ U = ρ (S ×ˢ U) := by
    rw [show proj ρ = (ρ.restrict (Prod.fst ⁻¹' S)).map Prod.snd from rfl,
      Measure.map_apply measurable_snd hU,Measure.restrict_apply (measurable_snd hU)]
    congr 1
    ext z
    simp [and_comm]
  have fin (ρ : Measure (phaseDual R × E)) [IsFiniteMeasure ρ] : IsFiniteMeasure (proj ρ) :=
    ⟨by rw [hpart ρ univ MeasurableSet.univ]; exact measure_lt_top _ _⟩
  have : IsFiniteMeasure (proj μ) := fin μ
  have : IsFiniteMeasure (proj ν) := fin ν
  have hclosed (U : Set E) (hU : IsClosed U) : proj μ U = proj ν U := by
    let δ (n : ℕ) : ℝ := 1/(n+1)
    have hδ (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
    have hlim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    let q (n : ℕ) := thickenedIndicator (hδ n) U
    let g (n : ℕ) : E →ᵇ ℝ := (q n).comp NNReal.toReal NNReal.isometry_coe.lipschitzWith
    have hreal (n : ℕ) (x : E) : g n x = (q n x : ℝ) := rfl
    have hg (n : ℕ) : ∀ x, 0 ≤ g n x := fun x => NNReal.coe_nonneg _
    have hl (n : ℕ) : ∃ L, LipschitzWith L (g n) :=
      ⟨_,NNReal.isometry_coe.lipschitzWith.comp (lipschitzWith_thickenedIndicator (hδ n) U)⟩
    have he (ρ : Measure (phaseDual R × E)) (n : ℕ) :
        ((ρ.withDensity (fun z => ENNReal.ofReal (g n z.2))).map Prod.fst) S =
        ∫⁻ x, (q n x : ℝ≥0∞) ∂(proj ρ) := by
      rw [Measure.map_apply measurable_fst hS,withDensity_apply _ (measurable_fst hS)]
      change _ = ∫⁻ x, (q n x : ℝ≥0∞) ∂((ρ.restrict (Prod.fst ⁻¹' S)).map Prod.snd)
      rw [lintegral_map (q n).continuous.measurable.coe_nnreal_ennreal measurable_snd]
      simp_rw [hreal,ENNReal.ofReal_coe_nnreal]
    have hi (n : ℕ) :
        (∫⁻ x, (q n x : ℝ≥0∞) ∂(proj μ)) = ∫⁻ x, (q n x : ℝ≥0∞) ∂(proj ν) := by
      rw [← he μ n,← he ν n]
      exact congrArg (fun ρ : Measure (phaseDual R) => ρ S)
        (phaseWeighted_measure_ext R μ ν (g n) (hg n) (fun a => h a (g n) (hl n)))
    have h1 := tendsto_lintegral_thickenedIndicator_of_isClosed (proj μ) hU hδ hlim
    have h2 := tendsto_lintegral_thickenedIndicator_of_isClosed (proj ν) hU hδ hlim
    change Tendsto (fun n => ∫⁻ x, (q n x : ℝ≥0∞) ∂(proj μ)) atTop (𝓝 (proj μ U)) at h1
    simp_rw [hi] at h1
    exact tendsto_nhds_unique h1 h2
  have eqproj : proj μ = proj ν := by
    apply ext_of_generate_finite _ ?_ isPiSystem_isClosed
    · exact hclosed
    · exact hclosed univ isClosed_univ
    · rw [BorelSpace.measurable_eq (α := E), borel_eq_generateFrom_isClosed]
  rw [← hpart μ T hT, eqproj, hpart ν T hT]

 
theorem phaseMixed_lipschitz_limit_independent
    [SecondCountableTopology E] {ι : Type*} {U : Filter ι} [NeBot U]
    (ξs : ι → ProbabilityMeasure (phaseDual R × E))
    (ξ : ProbabilityMeasure (phaseDual R × E))
    (hξ : Tendsto ξs U (𝓝 ξ))
    (hzero : ∀ a : A, a ∉ R → ∀ g : E →ᵇ ℝ, (∃ L, LipschitzWith L g) →
      Tendsto (fun i => ∫ z, g z.2 • phaseTest R a z.1 ∂(ξs i).val) U (𝓝 0)) :
    ξ.val = (phaseHaar R).prod (ξ.val.map Prod.snd) := by
  have : IsProbabilityMeasure ξ.val := ξ.prop
  have : IsProbabilityMeasure (ξ.val.map Prod.snd) :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr inferInstance
  exact phaseMixed_lipschitz_measure_ext R _ _ (fun a g hg =>
    phaseMixed_limit_moment R ξs ξ hξ a g (fun ha => hzero a ha g hg))

end Green17.PhaseHaar
end

-- Green17/PhaseEmpiricalMixing.lean
section
open MeasureTheory Filter Set
open scoped BigOperators Topology
namespace Green17.PhaseHaar

variable {G S : Type*} [AddCommGroup G] [Countable G] {N : ℕ → ℕ}
variable (F : G →+ (S → ScalarPhaseArray N)) (D : Set (Fin 3 → S))
variable [Fintype D] [MeasurableSpace D] [MeasurableSingletonClass D]
variable (μ : Measure D) [IsProbabilityMeasure μ]

omit [Countable G] in
theorem nonresonant_deficit_tendsto (U : Ultrafilter ℕ)
    (K : AddSubgroup (ScalarPhaseArray N))
    (hK : ∀ a ∈ K, a ∈ boundedPhaseSubgroup N U → a = 0)
    (hF : ∀ g s, F g s ∈ K)
    (o : D) (ho : ∀ g j, F g (o.val j) = 0)
    (hμ : ∀ d : D, 0 < μ.real {d}) (a : Fin 3 → G) (ha : a ∉ phaseResonance F D) :
    Tendsto (fun n => ∑ i : Fin (N n),
      (1 - ‖∑ d : D, (μ.real {d} : ℂ) * (AddCircle.toCircle (atomArray F D a d n i) : ℂ)‖))
      (U : Filter ℕ) atTop := by
  classical
  have hsome : ∃ d : D, atomArray F D a d ≠ 0 := by
    by_contra! hh
    apply ha
    exact funext hh
  obtain ⟨d,hd⟩ := hsome
  have hout : atomArray F D a d ∉ boundedPhaseSubgroup N U := fun h =>
    hd (hK _ (K.sum_mem fun j _ => hF (a j) (d.val j)) h)
  have hzero : atomArray F D a o = 0 := by simp [atomArray,ho]
  let c := 8 * μ.real {o} * μ.real {d}
  have hc : 0 < c := mul_pos (mul_pos (by norm_num) (hμ o)) (hμ d)
  apply tendsto_atTop.2
  intro M
  have hh := (tendsto_atTop.1 (energy_tendsto_atTop_of_not_bounded U _ hout)) (M/c)
  filter_upwards [hh] with n hn
  have hl (i : Fin (N n)) :
      c * ‖atomArray F D a d n i‖ ^ 2 ≤
      1 - ‖∑ e : D, (μ.real {e} : ℂ) * (AddCircle.toCircle (atomArray F D a e n i) : ℂ)‖ := by
    have hz : atomArray F D a o n i = 0 := by rw [hzero]; rfl
    have ht := anchored_circle_energy_le_deficit Finset.univ (fun e : D => μ.real {e})
      (fun e => atomArray F D a e n i) (fun _ _ => measureReal_nonneg) (by simp)
      (Finset.mem_univ o) (Finset.mem_univ d) hz
    dsimp [c]
    linarith only [ht]
  calc
    M ≤ c * scalarPhaseEnergy (atomArray F D a d) n := by
      simpa only [mul_comm] using (div_le_iff₀ hc).mp hn
    _ = ∑ i, c * ‖atomArray F D a d n i‖ ^ 2 :=
      Finset.mul_sum _ _ _
    _ ≤ _ := Finset.sum_le_sum fun i _ => hl i

omit [Countable G] in
theorem empirical_nonresonant_mixed_tendsto {J M : Type*} [Fintype J]
    (U : Ultrafilter ℕ) (K : AddSubgroup (ScalarPhaseArray N))
    (hK : ∀ a ∈ K, a ∈ boundedPhaseSubgroup N U → a = 0)
    (hF : ∀ g s, F g s ∈ K)
    (o : D) (ho : ∀ g j, F g (o.val j) = 0)
    (hμ : ∀ d : D, 0 < μ.real {d}) (a : Fin 3 → G) (ha : a ∉ phaseResonance F D)
    (m : ℕ → J → Finset M) (φ : (n : ℕ) → J → M → (Fin (N n) → D) → ℂ)
    (support : (n : ℕ) → J → M → Finset (Fin (N n)))
    (T : (J → ℂ) → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hT : ∀ v, ‖T v‖ ≤ 1)
    (hLip : ∀ x y, ‖T x - T y‖ ≤ C * Real.sqrt (∑ j, ‖x j - y j‖ ^ 2))
    (horth : ∀ n j b, b ∈ m n j → ∀ c, c ∈ m n j → b ≠ c →
      ∑ x : Fin (N n) → D, (coordinateProductWeight (fun _ d => μ.real {d}) x : ℂ) *
        (φ n j b x * star (φ n j c x)) = 0)
    (hmode : ∀ n j b, b ∈ m n j → ∀ x y : Fin (N n) → D,
      (∀ i ∈ support n j b, x i = y i) → φ n j b x = φ n j b y)
    (B : ℝ) (hbudget : ∀ᶠ n in (U : Filter ℕ), (∑ i, mixedCoordinateInfluence
      (fun _ d => μ.real {d}) (m n) (φ n) (support n) i) ≤ B) :
    Tendsto (fun n => tensorMixedMoment (fun _ d => μ.real {d})
      (fun i d => AddCircle.toCircle (atomArray F D a d n i)) (m n) (φ n) T)
      (U : Filter ℕ) (𝓝 0) := by
  let : Nonempty D := ⟨o⟩
  exact tensor_mixed_moment_tendsto_zero _ N (fun _ _ d => μ.real {d})
    (fun n i d => AddCircle.toCircle (atomArray F D a d n i)) m φ support T C hC
    (fun _ _ _ => measureReal_nonneg) (fun _ _ => by simp)
    (fun _ _ _ => by simp) hT hLip horth hmode
    (nonresonant_deficit_tendsto F D μ U K hK hF o ho hμ a ha) B hbudget

omit [Countable G] in
theorem mixedMoment_eq_empirical_integral {J M : Type*} (n : ℕ) (a : Fin 3 → G)
    (m : J → Finset M) (φ : J → M → (Fin (N n) → D) → ℂ)
    (T : (J → ℂ) → ℂ) :
    tensorMixedMoment (fun _ d => μ.real {d})
      (fun i d => AddCircle.toCircle (atomArray F D a d n i)) m φ T =
    ∫ x : Fin (N n) → D, (AddCircle.toCircle ((wordPhase F D n x).val a) : ℂ) *
      T (fun j => ∑ b ∈ m j, φ j b x) ∂(Measure.pi fun _ => μ) := by
  rw [integral_fintype Integrable.of_finite]
  unfold tensorMixedMoment
  refine Finset.sum_congr rfl (fun x _ => ?_)
  have hμx : (Measure.pi fun _ => μ).real {x} = coordinateProductWeight (fun _ d => μ.real {d}) x := by
    rw [Measure.real, Measure.pi_singleton, ENNReal.toReal_prod]
    rfl
  rw [hμx,wordPhase_character]
  simp [coordinateProductPhase,Complex.real_smul,mul_assoc]

end Green17.PhaseHaar
end

-- Green17/PhaseFiniteIndependence.lean
section
open MeasureTheory Filter Set BoundedContinuousFunction
open scoped BigOperators Topology NNReal
namespace Green17.PhaseHaar

variable {G S J : Type*} [AddCommGroup G] [Countable G] [Fintype J] {N : ℕ → ℕ}
variable (F : G →+ (S → ScalarPhaseArray N)) (D : Set (Fin 3 → S))
variable [Fintype D] [MeasurableSpace D] [MeasurableSingletonClass D]
variable (μ : Measure D) [IsProbabilityMeasure μ]

noncomputable def empiricalPhaseFeatures
    (y : (n : ℕ) → (Fin (N n) → D) → (J → ℂ)) (n : ℕ) :
    ProbabilityMeasure (phaseDual (phaseResonance F D) × (J → ℂ)) :=
  ⟨(Measure.pi fun _ : Fin (N n) => μ).map (fun x => (wordPhase F D n x,y n x)),
    (Measure.isProbabilityMeasure_map_iff (measurable_of_finite _).aemeasurable).mpr inferInstance⟩

omit [Countable G] in
theorem empiricalPhaseFeatures_mixed
    (y : (n : ℕ) → (Fin (N n) → D) → (J → ℂ)) (n : ℕ) (a : Fin 3 → G)
    (g : (J → ℂ) →ᵇ ℝ) :
    (∫ z, g z.2 • phaseTest (phaseResonance F D) a z.1 ∂(empiricalPhaseFeatures F D μ y n).val) =
    ∫ x : Fin (N n) → D, (AddCircle.toCircle ((wordPhase F D n x).val a) : ℂ) * (g (y n x) : ℂ)
      ∂(Measure.pi fun _ => μ) := by
  have h : Measurable (fun z : phaseDual (phaseResonance F D) × (J → ℂ) =>
      g z.2 • phaseTest (phaseResonance F D) a z.1) :=
    (g.continuous.measurable.comp measurable_snd).smul
      ((phaseTest (phaseResonance F D) a).continuous.measurable.comp measurable_fst)
  change (∫ z, g z.2 • phaseTest (phaseResonance F D) a z.1
    ∂((Measure.pi fun _ => μ).map (fun x => (wordPhase F D n x,y n x)))) = _
  rw [integral_map (measurable_of_finite _).aemeasurable h.aestronglyMeasurable]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp [Complex.real_smul,mul_comm]

private theorem dist_le_sqrt_sum {J : Type*} [Fintype J] (x y : J → ℂ) :
    dist x y ≤ Real.sqrt (∑ j, ‖x j - y j‖ ^ 2) := by
  apply (dist_pi_le_iff (Real.sqrt_nonneg _)).2
  intro j
  rw [dist_eq_norm,Real.le_sqrt (norm_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  exact Finset.single_le_sum (fun k _ => sq_nonneg ‖x k-y k‖) (Finset.mem_univ j)

omit [Countable G] in
theorem empiricalPhaseFeatures_finite_mixed_zero {M : Type*}
    (U : Ultrafilter ℕ) (K : AddSubgroup (ScalarPhaseArray N))
    (hK : ∀ a ∈ K, a ∈ boundedPhaseSubgroup N U → a = 0)
    (hF : ∀ g s, F g s ∈ K)
    (o : D) (ho : ∀ g j, F g (o.val j) = 0)
    (hμ : ∀ d : D, 0 < μ.real {d})
    (m : ℕ → J → Finset M) (φ : (n : ℕ) → J → M → (Fin (N n) → D) → ℂ)
    (support : (n : ℕ) → J → M → Finset (Fin (N n)))
    (horth : ∀ n j b, b ∈ m n j → ∀ c, c ∈ m n j → b ≠ c →
      ∑ x : Fin (N n) → D, (coordinateProductWeight (fun _ d => μ.real {d}) x : ℂ) *
        (φ n j b x * star (φ n j c x)) = 0)
    (hmode : ∀ n j b, b ∈ m n j → ∀ x y : Fin (N n) → D,
      (∀ i ∈ support n j b, x i = y i) → φ n j b x = φ n j b y)
    (B : ℝ) (hbudget : ∀ᶠ n in (U : Filter ℕ), (∑ i, mixedCoordinateInfluence
      (fun _ d => μ.real {d}) (m n) (φ n) (support n) i) ≤ B)
    (a : Fin 3 → G) (ha : a ∉ phaseResonance F D)
    (g : (J → ℂ) →ᵇ ℝ) (L : ℝ≥0) (hg : LipschitzWith L g) :
    Tendsto (fun n => ∫ z, g z.2 • phaseTest (phaseResonance F D) a z.1
      ∂(empiricalPhaseFeatures F D μ (fun n x j => ∑ b ∈ m n j, φ n j b x) n).val)
      (U : Filter ℕ) (𝓝 0) := by
  let b := max 1 ‖g‖
  have hb : 0 < b := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let T (x : J → ℂ) : ℂ := (b⁻¹ : ℝ) * (g x : ℂ)
  have hT (x : J → ℂ) : ‖T x‖ ≤ 1 := by
    rw [show T x = ((b⁻¹ : ℝ) : ℂ) * (g x : ℂ) from rfl,norm_mul,Complex.norm_real,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hb.le)]
    exact (mul_le_mul_of_nonneg_left ((norm_coe_le_norm g x).trans (le_max_right _ _))
      (inv_nonneg.mpr hb.le)).trans_eq (inv_mul_cancel₀ hb.ne')
  have hLip (x y : J → ℂ) :
      ‖T x - T y‖ ≤ (b⁻¹ * L) * Real.sqrt (∑ j, ‖x j - y j‖ ^ 2) := by
    change ‖((b⁻¹ : ℝ) : ℂ) * (g x : ℂ) - ((b⁻¹ : ℝ) : ℂ) * (g y : ℂ)‖ ≤ _
    rw [← mul_sub,← Complex.ofReal_sub,norm_mul,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hb.le),mul_assoc]
    exact mul_le_mul_of_nonneg_left ((hg.dist_le_mul x y).trans
      (mul_le_mul_of_nonneg_left (dist_le_sqrt_sum x y) L.coe_nonneg))
        (inv_nonneg.mpr hb.le)
  have h := empirical_nonresonant_mixed_tendsto F D μ U K hK hF o ho hμ a ha
    m φ support T (b⁻¹ * L) (mul_nonneg (inv_nonneg.mpr hb.le) L.coe_nonneg)
    hT hLip horth hmode B hbudget
  simp_rw [mixedMoment_eq_empirical_integral] at h
  have h' := (tendsto_const_nhds (x := (b : ℂ)) (f := (U : Filter ℕ))).mul h
  rw [mul_zero] at h'
  apply h'.congr'
  apply Eventually.of_forall
  intro n
  let f (x : Fin (N n) → D) : ℂ := AddCircle.toCircle ((wordPhase F D n x).val a)
  let y (x : Fin (N n) → D) (j : J) := ∑ k ∈ m n j, φ n j k x
  change (b : ℂ) * (∫ x, f x * T (y x) ∂(Measure.pi fun _ => μ)) = _
  refine Eq.trans (integral_const_mul (μ := Measure.pi fun _ => μ) (b : ℂ) _).symm ?_
  refine Eq.trans ?_ (empiricalPhaseFeatures_mixed F D μ (fun n x j => ∑ k ∈ m n j, φ n j k x) n a g).symm
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change (b : ℂ) * (f x * (((b⁻¹ : ℝ) : ℂ) * (g (y x) : ℂ))) = f x * (g (y x) : ℂ)
  rw [Complex.ofReal_inv]
  calc
    _ = (b : ℂ) * (b : ℂ)⁻¹ * (f x * (g (y x) : ℂ)) := by ring
    _ = _ := by simp [hb.ne']

end Green17.PhaseHaar
end

-- Green17/PhaseTightApproximation.lean
section
open MeasureTheory Filter Set BoundedContinuousFunction
open scoped BigOperators Topology NNReal
namespace Green17.PhaseHaar

variable {G S J : Type*} [AddCommGroup G] [Countable G] [Fintype J] {N : ℕ → ℕ}
variable (F : G →+ (S → ScalarPhaseArray N)) (D : Set (Fin 3 → S))
variable [Fintype D] [MeasurableSpace D] [MeasurableSingletonClass D]
variable (μ : Measure D) [IsProbabilityMeasure μ]

variable (g : (J → ℂ) →ᵇ ℝ)

noncomputable def empiricalMixedMoment
    (y : (n : ℕ) → (Fin (N n) → D) → (J → ℂ)) (a : Fin 3 → G) (n : ℕ) : ℂ :=
  ∫ z, g z.2 • phaseTest (phaseResonance F D) a z.1 ∂(empiricalPhaseFeatures F D μ y n).val

omit [Countable G] in
private theorem norm_mix_sub_le (L : ℝ≥0) (hL : LipschitzWith L g)
    (y z : (n : ℕ) → (Fin (N n) → D) → (J → ℂ)) (a : Fin 3 → G) (n : ℕ) :
    ‖empiricalMixedMoment F D μ g y a n - empiricalMixedMoment F D μ g z a n‖ ≤
      (L : ℝ) * (∫ x : Fin (N n) → D, dist (y n x) (z n x) ∂(Measure.pi fun _ => μ)) := by
  unfold empiricalMixedMoment
  rw [empiricalPhaseFeatures_mixed,empiricalPhaseFeatures_mixed,← integral_sub Integrable.of_finite Integrable.of_finite]
  apply (norm_integral_le_integral_norm _).trans
  rw [← integral_const_mul]
  apply integral_mono Integrable.of_finite Integrable.of_finite
  intro x
  let c : ℂ := AddCircle.toCircle ((wordPhase F D n x).val a)
  change ‖c * (g (y n x) : ℂ) - c * (g (z n x) : ℂ)‖ ≤ _
  rw [← mul_sub,norm_mul,show ‖c‖ = 1 from Circle.norm_coe _,one_mul,← Complex.ofReal_sub,Complex.norm_real]
  exact hL.dist_le_mul _ _

omit [Countable G] in
theorem mixed_zero_of_approximation {U : Filter ℕ} (L : ℝ≥0) (hL : LipschitzWith L g)
    (y : (n : ℕ) → (Fin (N n) → D) → (J → ℂ)) (a : Fin 3 → G)
    (happrox : ∀ ε : ℝ, 0 < ε →
      ∃ z : (n : ℕ) → (Fin (N n) → D) → (J → ℂ),
        (∀ᶠ n in U, (∫ x : Fin (N n) → D, dist (y n x) (z n x) ∂(Measure.pi fun _ => μ)) < ε) ∧
        Tendsto (empiricalMixedMoment F D μ g z a) U (𝓝 0)) :
    Tendsto (empiricalMixedMoment F D μ g y a) U (𝓝 0) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  let δ : ℝ := ε / (2 * (L + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨z,hz,ht⟩ := happrox δ hδ
  filter_upwards [hz,Metric.tendsto_nhds.1 ht (ε/2) (by positivity)] with n hn hn'
  rw [dist_zero_right] at hn' ⊢
  have hδ' : (L : ℝ) * δ ≤ ε/2 := by
    dsimp [δ]
    calc
      (L : ℝ) * (ε / (2 * (L+1))) ≤ ((L : ℝ) + 1) * (ε / (2 * (L+1))) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ε/2 := by field_simp
  calc
    _ ≤ ‖empiricalMixedMoment F D μ g y a n - empiricalMixedMoment F D μ g z a n‖ + ‖empiricalMixedMoment F D μ g z a n‖ := norm_le_norm_sub_add _ _
    _ ≤ (L : ℝ) * δ + ‖empiricalMixedMoment F D μ g z a n‖ := add_le_add_left ((norm_mix_sub_le F D μ g L hL y z a n).trans
        (mul_le_mul_of_nonneg_left hn.le L.coe_nonneg)) _
    _ < ε := by linarith

end Green17.PhaseHaar
end

-- Green17/PhaseFiniteTightLimit.lean
section
open MeasureTheory Filter Set BoundedContinuousFunction
open scoped BigOperators Topology NNReal
namespace Green17.PhaseHaar

variable {G S J M : Type*} [AddCommGroup G] [Countable G] [Fintype J] {N : ℕ → ℕ}
variable (F : G →+ (S → ScalarPhaseArray N)) (D : Set (Fin 3 → S))
variable [Fintype D] [MeasurableSpace D] [MeasurableSingletonClass D]
variable (μ : Measure D) [IsProbabilityMeasure μ]

 
structure FeatureModes (U : Ultrafilter ℕ) (N : ℕ → ℕ) {X : Type*}
    [Fintype X] [MeasurableSpace X] (μ : Measure X) (J M : Type*) [Fintype J] where
  m : ℕ → J → Finset M
  f : (n : ℕ) → J → M → (Fin (N n) → X) → ℂ
  support : (n : ℕ) → J → M → Finset (Fin (N n))
  orth : ∀ n j b, b ∈ m n j → ∀ c, c ∈ m n j → b ≠ c →
    ∑ x : Fin (N n) → X, (coordinateProductWeight (fun _ d => μ.real {d}) x : ℂ) *
      (f n j b x * star (f n j c x)) = 0
  depends : ∀ n j b, b ∈ m n j → ∀ x y : Fin (N n) → X,
    (∀ i ∈ support n j b, x i = y i) → f n j b x = f n j b y
  bound : ℝ
  eventually_influence_le : ∀ᶠ n in (U : Filter ℕ), (∑ i, mixedCoordinateInfluence
    (fun _ d => μ.real {d}) (m n) (f n) (support n) i) ≤ bound

noncomputable def FeatureModes.eval {U : Ultrafilter ℕ} {N : ℕ → ℕ} {X : Type*}
    [Fintype X] [MeasurableSpace X] {μ : Measure X} (M₀ : FeatureModes U N μ J M)
    (n : ℕ) (x : Fin (N n) → X) (j : J) : ℂ :=
  ∑ b ∈ M₀.m n j, M₀.f n j b x

 
theorem empiricalPhaseFeatures_tight_independent
    (U : Ultrafilter ℕ) (K : AddSubgroup (ScalarPhaseArray N))
    (hK : ∀ a ∈ K, a ∈ boundedPhaseSubgroup N U → a = 0)
    (hF : ∀ g s, F g s ∈ K)
    (o : D) (ho : ∀ g j, F g (o.val j) = 0)
    (hμ : ∀ d : D, 0 < μ.real {d})
    (y : (n : ℕ) → (Fin (N n) → D) → (J → ℂ))
    (ξ : ProbabilityMeasure (phaseDual (phaseResonance F D) × (J → ℂ)))
    (hξ : Tendsto (empiricalPhaseFeatures F D μ y) (U : Filter ℕ) (𝓝 ξ))
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ A : FeatureModes U N μ J M,
      ∀ᶠ n in (U : Filter ℕ),
        (∫ x : Fin (N n) → D, dist (y n x) (A.eval n x) ∂(Measure.pi fun _ => μ)) < ε) :
    ξ.val = (phaseHaar (phaseResonance F D)).prod (ξ.val.map Prod.snd) := by
  apply phaseMixed_lipschitz_limit_independent (phaseResonance F D) _ ξ hξ
  intro a ha g hg
  obtain ⟨L,hL⟩ := hg
  apply mixed_zero_of_approximation F D μ g L hL y a
  intro ε hε
  obtain ⟨A,hA⟩ := happrox ε hε
  refine ⟨A.eval,hA,?_⟩
  exact empiricalPhaseFeatures_finite_mixed_zero F D μ U K hK hF o ho hμ
    A.m A.f A.support A.orth A.depends A.bound A.eventually_influence_le a ha g L hL

end Green17.PhaseHaar
end
