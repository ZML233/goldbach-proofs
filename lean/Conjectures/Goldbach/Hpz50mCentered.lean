import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-
Based on Le Cao, DYADIC-PHASE-MATRIX.md:
https://github.com/fchvvjchvccj-cmyk/gdbhmath/blob/7bddaaa40d8954ca7ef9bfb68ac73c4b9611abdc/docs/assets/DYADIC-PHASE-MATRIX.md
-/

theorem Conjectures.Goldbach.Hpz50mCentered : (by
  classical
  exact
    ∀ (n : ℕ) (x y : Fin n → ℝ) (w : Fin n → Fin n → ℝ),
      (∑ i, x i) = (∑ i, y i) →
      (∀ i j, 0 ≤ w i j) → (∀ i, ∑ j, w i j = 1) → (∀ j, ∑ i, w i j = 1) →
      let r : ℝ := (Finset.univ.filter (fun i => x i < 0)).card
      let N := fun z : Fin n → ℝ => ∑ i, max (-z i) 0
      (n:ℝ) * (max (N x - N y) 0)^2 ≤
        r * ((n:ℝ) - r) * ∑ i, ∑ j, w i j * (x i - y j)^2) := by
  classical
  intro n x y w htrace hw0 hwrow hwcol r N
  by_cases hn0 : n = 0
  · subst hn0
    have hr0 : r = 0 := by simp [r]
    simp [N, hr0]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  let S : Finset (Fin n) := Finset.univ.filter (fun i => x i < 0)
  have hr_eq : r = (S.card : ℝ) := rfl
  have hr_nonneg : 0 ≤ r := by dsimp [r]; positivity
  have hr_le : r ≤ n := by
    dsimp [r]
    exact_mod_cast (Finset.card_filter_le Finset.univ (fun i => x i < 0)).trans (by simp)
  have hrhs_nonneg : 0 ≤ r * ((n : ℝ) - r) * ∑ i, ∑ j, w i j * (x i - y j)^2 := by
    refine mul_nonneg (mul_nonneg hr_nonneg (sub_nonneg.mpr hr_le)) ?_
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (hw0 i j) (sq_nonneg _)
  by_cases hneg : N x - N y ≤ 0
  · rw [max_eq_right hneg]
    simpa using hrhs_nonneg
  have hpos : 0 ≤ N x - N y := le_of_not_ge hneg
  rw [max_eq_left hpos]
  have hNx : N x = ∑ i ∈ S, (-x i) := by
    dsimp [N]
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => x i < 0) (fun i => max (-x i) 0)
    have h1 : ∑ i ∈ S, max (-x i) 0 = ∑ i ∈ S, (-x i) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hlt := (Finset.mem_filter.mp hi).2
      exact max_eq_left (by linarith)
    have h2 : ∑ i ∈ Finset.univ.filter (fun i => ¬ x i < 0), max (-x i) 0 = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hge := not_lt.mp (Finset.mem_filter.mp hi).2
      exact max_eq_right (by linarith)
    dsimp [S] at h1 hsplit ⊢
    linarith
  have hNy : ∑ i ∈ S, ∑ j, w i j * (-y j) ≤ N y := by
    calc
      ∑ i ∈ S, ∑ j, w i j * (-y j)
          ≤ ∑ i ∈ S, ∑ j, w i j * max (-y j) 0 := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            exact mul_le_mul_of_nonneg_left (le_max_left _ _) (hw0 i j)
      _ = ∑ j, (∑ i ∈ S, w i j) * max (-y j) 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul]
      _ ≤ ∑ j, (∑ i, w i j) * max (-y j) 0 := by
            refine Finset.sum_le_sum fun j _ => ?_
            refine mul_le_mul_of_nonneg_right ?_ (le_max_right _ _)
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun i _ _ => hw0 i j
      _ = N y := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hwcol j, one_mul]
  have hNx_eq : N x = ∑ i ∈ S, ∑ j, w i j * (-x i) := by
    rw [hNx]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul, hwrow i, one_mul]
  have hsum_zero : ∑ i, ∑ j, w i j * (y j - x i) = 0 := by
    have hsub : ∑ i, ∑ j, w i j * (y j - x i) =
        (∑ i, ∑ j, w i j * y j) - ∑ i, ∑ j, w i j * x i := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    have hL : ∑ i, ∑ j, w i j * y j = ∑ j, y j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_mul, hwcol j, one_mul]
    have hR : ∑ i, ∑ j, w i j * x i = ∑ i, x i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_mul, hwrow i, one_mul]
    linarith
  let c : Fin n → ℝ := fun i => (if i ∈ S then 1 else 0) - r / n
  have hdiff_le : N x - N y ≤ ∑ i, ∑ j, w i j * (c i * (y j - x i)) := by
    have h1 : N x - N y ≤ ∑ i ∈ S, ∑ j, w i j * (y j - x i) := by
      have hsub : ∑ i ∈ S, ∑ j, w i j * (-x i) - ∑ i ∈ S, ∑ j, w i j * (-y j) =
          ∑ i ∈ S, ∑ j, w i j * (y j - x i) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      linarith
    have h2 : ∑ i, ∑ j, w i j * (c i * (y j - x i)) = ∑ i ∈ S, ∑ j, w i j * (y j - x i) := by
      have hsplit : ∑ i, ∑ j, w i j * (c i * (y j - x i)) =
          (∑ i, ∑ j, w i j * ((if i ∈ S then (1 : ℝ) else 0) * (y j - x i))) -
          (r / n) * ∑ i, ∑ j, w i j * (y j - x i) := by
        have hp : ∀ i j, w i j * (c i * (y j - x i)) =
            w i j * ((if i ∈ S then (1 : ℝ) else 0) * (y j - x i)) - (r / n) * (w i j * (y j - x i)) := by
          intro i j; dsimp [c]; ring
        simp_rw [hp, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hfilt : ∑ i, ∑ j, w i j * ((if i ∈ S then (1 : ℝ) else 0) * (y j - x i)) =
          ∑ i ∈ S, ∑ j, w i j * (y j - x i) := by
        have h3 : ∑ i, ∑ j, w i j * ((if i ∈ S then (1 : ℝ) else 0) * (y j - x i)) =
            ∑ i, if i ∈ S then ∑ j, w i j * (y j - x i) else 0 :=
          Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
        rw [h3, ← Finset.sum_filter]
        refine Finset.sum_congr (by ext i; simp) fun _ _ => rfl
      rw [hsplit, hsum_zero, mul_zero, sub_zero, hfilt]
    linarith
  have hcs :
      (∑ i, ∑ j, w i j * (c i * (y j - x i)))^2 ≤
      (∑ i, ∑ j, w i j * (c i)^2) * ∑ i, ∑ j, w i j * (x i - y j)^2 := by
    let A : ℝ := ∑ i, ∑ j, w i j * (c i)^2
    let B : ℝ := ∑ i, ∑ j, w i j * (x i - y j)^2
    let C : ℝ := ∑ i, ∑ j, w i j * (c i * (y j - x i))
    have hA : 0 ≤ A := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (hw0 i j) (sq_nonneg _)
    have hquad : ∀ t : ℝ, 0 ≤ A * t^2 + 2 * C * t + B := by
      intro t
      have hs : 0 ≤ ∑ i, ∑ j, w i j * (t * c i + (y j - x i))^2 :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (hw0 i j) (sq_nonneg _)
      have hid : ∑ i, ∑ j, w i j * (t * c i + (y j - x i))^2 = A * t^2 + 2 * C * t + B := by
        have hp : ∀ i j, w i j * (t * c i + (y j - x i))^2 =
            t^2 * (w i j * (c i)^2) + 2 * t * (w i j * (c i * (y j - x i))) + w i j * (x i - y j)^2 := by
          intro i j; ring
        simp_rw [hp, Finset.sum_add_distrib, ← Finset.mul_sum]
        dsimp [A, B, C]
        ring
      linarith
    rcases eq_or_lt_of_le hA with hA0 | hApos
    · by_contra hgt
      change ¬ C^2 ≤ A * B at hgt
      have hCne : C ≠ 0 := by
        intro hC0
        rw [← hA0, hC0] at hgt
        simp at hgt
      have := hquad ((-B - 1) / (2 * C))
      rw [← hA0, zero_mul, zero_add] at this
      have hid : 2 * C * ((-B - 1) / (2 * C)) + B = -1 := by
        have : 2 * C ≠ 0 := by simp [hCne]
        field_simp
        ring
      linarith
    · have := hquad (-C / A)
      have hAne : A ≠ 0 := ne_of_gt hApos
      have hid : A * (-C / A)^2 + 2 * C * (-C / A) + B = B - C^2 / A := by
        field_simp
        ring
      rw [hid] at this
      have hC2 : C^2 / A ≤ B := by linarith
      change C^2 ≤ A * B
      rw [mul_comm A B]
      exact (div_le_iff₀ hApos).mp hC2
  have hA_val : ∑ i, ∑ j, w i j * (c i)^2 = r * ((n : ℝ) - r) / n := by
    have h1 : ∑ i, ∑ j, w i j * (c i)^2 = ∑ i, (c i)^2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_mul, hwrow i, one_mul]
    rw [h1]
    have hexp : ∀ i, (c i)^2 = (if i ∈ S then (1 : ℝ) else 0) - 2 * (r / n) * (if i ∈ S then 1 else 0) + (r / n)^2 := by
      intro i
      dsimp [c]
      split_ifs <;> ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hsum_ind : ∑ i : Fin n, (if i ∈ S then (1 : ℝ) else 0) = r := by
      rw [← Finset.sum_filter]
      simp [S, r]
    rw [hsum_ind, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  have hsq_le : (N x - N y)^2 ≤ (∑ i, ∑ j, w i j * (c i * (y j - x i)))^2 :=
    sq_le_sq' (by linarith) hdiff_le
  have hcomb : (N x - N y)^2 ≤ (r * ((n : ℝ) - r) / n) * ∑ i, ∑ j, w i j * (x i - y j)^2 :=
    hsq_le.trans (hA_val ▸ hcs)
  have hn_comb := mul_le_mul_of_nonneg_left hcomb (le_of_lt hn_pos)
  calc
    (n : ℝ) * (N x - N y)^2 ≤ (n : ℝ) * ((r * ((n : ℝ) - r) / n) * ∑ i, ∑ j, w i j * (x i - y j)^2) := hn_comb
    _ = r * ((n : ℝ) - r) * ∑ i, ∑ j, w i j * (x i - y j)^2 := by field_simp
