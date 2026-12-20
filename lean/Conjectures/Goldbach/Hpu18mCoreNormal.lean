import Mathlib

theorem Conjectures.Goldbach.Hpu18mCoreNormal : (by
  classical
  exact
    ∀ (n : ℕ) (H : Matrix (Fin n) (Fin n) ℚ), H.IsSymm →
      let B := fun (x y : Fin n → ℚ) => ∑ i, ∑ j, x i * H i j * y j
      ∀ p, B p p < 0 →
      (∀ i, ∀ x : Fin n → ℚ, x i = 0 → 0 ≤ B x x) →
      (∀ x, H.mulVec x = 0 → x = 0) ∧
      (∀ x : Fin n → ℚ, x ≠ 0 → B p x = 0 → 0 < B x x)) := by
  classical
  intro n H hHsym
  let B : (Fin n → ℚ) → (Fin n → ℚ) → ℚ := fun x y => ∑ i, ∑ j, x i * H i j * y j
  change ∀ p, B p p < 0 →
    (∀ i, ∀ x : Fin n → ℚ, x i = 0 → 0 ≤ B x x) →
    (∀ x, H.mulVec x = 0 → x = 0) ∧
    (∀ x : Fin n → ℚ, x ≠ 0 → B p x = 0 → 0 < B x x)
  intro p hpneg hdel
  have hBsym : ∀ x y : Fin n → ℚ, B x y = B y x := by
    intro x y
    dsimp only [B]
    conv_lhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [hHsym.apply i j]
    ring
  have hB_add_left : ∀ x y z : Fin n → ℚ, B (x + y) z = B x z + B y z := by
    intro x y z
    dsimp only [B]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [Pi.add_apply]
    ring
  have hB_add_right : ∀ x y z : Fin n → ℚ, B x (y + z) = B x y + B x z := by
    intro x y z
    dsimp only [B]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [Pi.add_apply]
    ring
  have hB_smul_left : ∀ (t : ℚ) (x y : Fin n → ℚ), B (t • x) y = t * B x y := by
    intro t x y
    dsimp only [B]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hB_smul_right : ∀ (t : ℚ) (x y : Fin n → ℚ), B x (t • y) = t * B x y := by
    intro t x y
    dsimp only [B]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hB_expand : ∀ (a b : Fin n → ℚ) (t : ℚ),
      B (a + t • b) (a + t • b) = B a a + t * (B a b + B b a) + t^2 * B b b := by
    intro a b t
    have h1 : B a (t • b) = t * B a b := hB_smul_right t a b
    have h2 : B (t • b) a = t * B b a := hB_smul_left t b a
    have h3 : B (t • b) (t • b) = t * B b (t • b) := hB_smul_left t b (t • b)
    have h4 : B b (t • b) = t * B b b := hB_smul_right t b b
    calc
      B (a + t • b) (a + t • b)
          = B a (a + t • b) + B (t • b) (a + t • b) := hB_add_left a (t • b) (a + t • b)
      _ = (B a a + B a (t • b)) + (B (t • b) a + B (t • b) (t • b)) := by
            rw [hB_add_right, hB_add_right]
      _ = (B a a + t * B a b) + (t * B b a + t * (t * B b b)) := by
            rw [h1, h2, h3, h4]
      _ = B a a + t * (B a b + B b a) + t^2 * B b b := by ring
  have no_nonpos_direction : ∀ x : Fin n → ℚ, x ≠ 0 → B p x = 0 → B x x ≤ 0 → False := by
    intro x hxne hBpx hBxx
    have hxk_exists : ∃ k : Fin n, x k ≠ 0 := by
      by_contra h
      apply hxne
      funext i
      by_contra hxi
      exact h ⟨i, hxi⟩
    obtain ⟨k, hxk⟩ := hxk_exists
    let t : ℚ := - p k / x k
    let q : Fin n → ℚ := p + t • x
    have hqk : q k = 0 := by
      dsimp only [q, t]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hxk]
      ring
    have hBxp : B x p = 0 := by rw [hBsym x p, hBpx]
    have hqB : B q q = B p p + t^2 * B x x := by
      dsimp only [q]
      rw [hB_expand p x t, hBpx, hBxp]
      ring
    have hneg : B q q < 0 := by
      rw [hqB]
      have ht2 : 0 ≤ t^2 := sq_nonneg t
      have hmul : t^2 * B x x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht2 hBxx
      linarith
    have hnonneg := hdel k q hqk
    linarith
  constructor
  · intro x hHx
    by_contra hxne
    have hB_y_x_zero : ∀ y : Fin n → ℚ, B y x = 0 := by
      intro y
      dsimp only [B]
      apply Finset.sum_eq_zero
      intro i hi
      have hcomp : ∑ j, H i j * x j = 0 := by
        have h := congrFun hHx i
        rw [Matrix.mulVec_apply_eq_sum] at h
        simpa using h
      calc
        ∑ j, y i * H i j * x j = y i * (∑ j, H i j * x j) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j hj
          ring
        _ = 0 := by rw [hcomp, mul_zero]
    exact no_nonpos_direction x hxne (hB_y_x_zero p) (le_of_eq (hB_y_x_zero x))
  · intro x hxne hBpx
    have hge : 0 ≤ B x x := by
      by_contra hnot
      rw [not_le] at hnot
      exact no_nonpos_direction x hxne hBpx (le_of_lt hnot)
    have hne0 : B x x ≠ 0 := by
      intro hzero
      exact no_nonpos_direction x hxne hBpx (by simp [hzero])
    exact lt_of_le_of_ne hge (Ne.symm hne0)

