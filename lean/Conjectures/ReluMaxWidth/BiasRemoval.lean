import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

theorem Conjectures.ReluMaxWidth.BiasRemoval : (
by
  classical
  exact
    let F : (N p q : ℕ) → (Fin p → Fin N → ℝ) → (Fin p → ℝ) → (Fin q → Fin p → ℝ) → (Fin q → ℝ) → (Fin q → ℝ) → ℝ → (Fin N → ℝ) → ℝ :=
      fun N p q W a U b v c x => (∑ j : Fin q, v j * max 0 ((∑ k : Fin p, U j k * max 0 ((∑ l : Fin N, W k l * x l) + a k)) + b j)) + c
    let IsMax : (N : ℕ) → ((Fin N → ℝ) → ℝ) → Prop :=
      fun N f => ∀ x : Fin N → ℝ, ∃ i : Fin N, (∀ j, x j ≤ x i) ∧ f x = x i
    ∀ (N p q : ℕ) (W : Fin p → Fin N → ℝ) (a : Fin p → ℝ) (U : Fin q → Fin p → ℝ) (b : Fin q → ℝ) (v : Fin q → ℝ) (c : ℝ), IsMax N (F N p q W a U b v c) → IsMax N (F N p q W (fun _ => 0) U (fun _ => 0) v 0)) := by
  dsimp only
  intro N p q W a U b v c hnet x
  rcases hnet x with ⟨i₀, hmax, _⟩
  refine ⟨i₀, hmax, ?_⟩
  simp only [add_zero]
  have hmax_lip : ∀ y z : ℝ, |max 0 y - max 0 z| ≤ |y - z| := by
    intro y z
    rw [abs_le]
    rcases le_total 0 y with hy | hy <;> rcases le_total 0 z with hz | hz
    · rw [max_eq_right hy, max_eq_right hz]
      exact ⟨neg_abs_le (y - z), le_abs_self (y - z)⟩
    · rw [max_eq_right hy, max_eq_left hz, sub_zero]
      have h1 : y ≤ y - z := by linarith
      have h2 : y - z ≤ |y - z| := le_abs_self _
      have h3 : -|y - z| ≤ 0 := neg_nonpos.mpr (abs_nonneg _)
      exact ⟨by linarith, by linarith⟩
    · rw [max_eq_left hy, max_eq_right hz, zero_sub]
      have h1 : z ≤ -(y - z) := by linarith
      have h2 : -(y - z) ≤ |y - z| := neg_le_abs _
      have h3 : 0 ≤ |y - z| := abs_nonneg _
      exact ⟨by linarith, by linarith⟩
    · rw [max_eq_left hy, max_eq_left hz, sub_self]
      exact ⟨neg_nonpos.mpr (abs_nonneg _), abs_nonneg _⟩
  have hmax_pos_mul : ∀ t y : ℝ, 0 < t → max 0 (t * y) = t * max 0 y := by
    intro t y ht
    rcases le_total 0 y with hy | hy
    · rw [max_eq_right hy, max_eq_right (mul_nonneg (le_of_lt ht) hy)]
    · rw [max_eq_left hy, mul_zero, max_eq_left (mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht) hy)]
  let C : ℝ := |c| + ∑ j : Fin q, |v j| * (|b j| + ∑ k : Fin p, |U j k| * |a k|)
  have hC0 : 0 ≤ C := by
    have h1 : 0 ≤ |c| := abs_nonneg c
    have h2 : 0 ≤ ∑ j : Fin q, |v j| * (|b j| + ∑ k : Fin p, |U j k| * |a k|) := by
      refine Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) ?_
      refine add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
    linarith
  let F0 : ℝ := ∑ j : Fin q, v j * max 0 (∑ k : Fin p, U j k * max 0 (∑ l : Fin N, W k l * x l))
  have hbound : ∀ t : ℝ, 0 < t → t * |F0 - x i₀| ≤ C := by
    intro t ht
    let tx : Fin N → ℝ := fun l => t * x l
    rcases hnet tx with ⟨i₁, hmax1, heq1⟩
    have htx_eq : tx i₁ = t * x i₀ := by
      have h1 : t * x i₀ ≤ tx i₁ := hmax1 i₀
      have h2 : tx i₁ ≤ t * x i₀ := mul_le_mul_of_nonneg_left (hmax i₁) (le_of_lt ht)
      linarith
    rw [htx_eq] at heq1
    have hF0_mul : t * F0 =
        ∑ j : Fin q, v j * max 0 (∑ k : Fin p, U j k * max 0 (∑ l : Fin N, W k l * tx l)) := by
      dsimp only [F0, tx]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← mul_assoc, mul_comm t (v j), mul_assoc, ← hmax_pos_mul t _ ht]
      congr 2
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← mul_assoc, mul_comm t (U j k), mul_assoc, ← hmax_pos_mul t _ ht]
      congr 2
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      ring
    have hdiff : t * F0 - t * x i₀ =
        (∑ j : Fin q, v j * (max 0 (∑ k : Fin p, U j k * max 0 (∑ l : Fin N, W k l * tx l)) -
          max 0 ((∑ k : Fin p, U j k * max 0 ((∑ l : Fin N, W k l * tx l) + a k)) + b j))) - c := by
      rw [hF0_mul, ← heq1]
      have hsub :
          (∑ j : Fin q, v j * max 0 (∑ k : Fin p, U j k * max 0 (∑ l : Fin N, W k l * tx l))) -
          (∑ j : Fin q, v j * max 0 ((∑ k : Fin p, U j k * max 0 ((∑ l : Fin N, W k l * tx l) + a k)) + b j)) =
          ∑ j : Fin q, v j * (max 0 (∑ k : Fin p, U j k * max 0 (∑ l : Fin N, W k l * tx l)) -
            max 0 ((∑ k : Fin p, U j k * max 0 ((∑ l : Fin N, W k l * tx l) + a k)) + b j)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      linarith
    have hterm : ∀ j : Fin q,
        |v j * (max 0 (∑ k : Fin p, U j k * max 0 (∑ l : Fin N, W k l * tx l)) -
          max 0 ((∑ k : Fin p, U j k * max 0 ((∑ l : Fin N, W k l * tx l) + a k)) + b j))| ≤
        |v j| * (|b j| + ∑ k : Fin p, |U j k| * |a k|) := by
      intro j
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have h1 := hmax_lip
        (∑ k : Fin p, U j k * max 0 (∑ l : Fin N, W k l * tx l))
        ((∑ k : Fin p, U j k * max 0 ((∑ l : Fin N, W k l * tx l) + a k)) + b j)
      have h2 :
          |(∑ k : Fin p, U j k * max 0 (∑ l : Fin N, W k l * tx l)) -
            ((∑ k : Fin p, U j k * max 0 ((∑ l : Fin N, W k l * tx l) + a k)) + b j)| ≤
          |b j| + ∑ k : Fin p, |U j k| * |a k| := by
        have hrew :
            (∑ k : Fin p, U j k * max 0 (∑ l : Fin N, W k l * tx l)) -
              ((∑ k : Fin p, U j k * max 0 ((∑ l : Fin N, W k l * tx l) + a k)) + b j) =
            (-b j) + ∑ k : Fin p, U j k * (max 0 (∑ l : Fin N, W k l * tx l) -
              max 0 ((∑ l : Fin N, W k l * tx l) + a k)) := by
          have hcon :
              (∑ k : Fin p, U j k * max 0 (∑ l : Fin N, W k l * tx l)) -
                (∑ k : Fin p, U j k * max 0 ((∑ l : Fin N, W k l * tx l) + a k)) =
              ∑ k : Fin p, U j k * (max 0 (∑ l : Fin N, W k l * tx l) -
                max 0 ((∑ l : Fin N, W k l * tx l) + a k)) := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun k _ => by ring
          linarith
        rw [hrew]
        refine le_trans (abs_add_le _ _) ?_
        rw [abs_neg]
        refine add_le_add (le_refl _) ?_
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
        refine Finset.sum_le_sum fun k _ => ?_
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have hlipk := hmax_lip (∑ l : Fin N, W k l * tx l) ((∑ l : Fin N, W k l * tx l) + a k)
        have hsubk : (∑ l : Fin N, W k l * tx l) - ((∑ l : Fin N, W k l * tx l) + a k) = -a k := by ring
        rw [hsubk, abs_neg] at hlipk
        exact hlipk
      exact le_trans h1 h2
    have hmul_abs : t * |F0 - x i₀| = |t * F0 - t * x i₀| := by
      have : t * F0 - t * x i₀ = t * (F0 - x i₀) := by ring
      rw [this, abs_mul, abs_of_pos ht]
    rw [hmul_abs, hdiff]
    have hsub_abs : ∀ u w : ℝ, |u - w| ≤ |w| + |u| := by
      intro u w
      have := abs_sub u w
      linarith
    refine le_trans (hsub_abs _ c) ?_
    dsimp only [C]
    refine add_le_add (le_refl |c|) ?_
    exact le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => hterm j)
  by_contra hne
  have hpos : 0 < |F0 - x i₀| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have ht_pos : 0 < (C + 1) / |F0 - x i₀| := div_pos (by linarith) hpos
  have hcontra := hbound ((C + 1) / |F0 - x i₀|) ht_pos
  have hcancel : (C + 1) / |F0 - x i₀| * |F0 - x i₀| = C + 1 := div_mul_cancel₀ (C + 1) (ne_of_gt hpos)
  linarith
