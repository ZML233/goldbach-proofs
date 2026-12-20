import Mathlib

theorem Conjectures.Goldbach.Hpu18mCoreRepair : (by
  classical
  exact
    ∀ (n : ℕ) (H : Matrix (Fin n) (Fin n) ℚ), H.IsSymm →
      let B := fun (x y : Fin n → ℚ) => ∑ i, ∑ j, x i * H i j * y j
      ∀ p, B p p < 0 →
      (∀ x : Fin n → ℚ, x ≠ 0 → B p x = 0 → 0 < B x x) →
      ∀ (i : Fin n) (u : Fin n → ℚ), H.mulVec u = Pi.single i 1 →
      ∀ r : ℚ, 0 ≤ r →
      ((∀ x, 0 ≤ B x x + r * (x i)^2) ↔ (u i < 0 ∧ -(1 / u i) ≤ r))) := by
  intro n H hH B p hBp hpos_orth i u hu r _hr
  have hB_symm : ∀ x y, B x y = B y x := by
    intro x y
    dsimp only [B]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have hab : H b a = H a b := congrFun (congrFun hH a) b
    rw [hab]
    ring
  have hB_add_smul_left : ∀ x y z (t : ℚ), B (x + t • y) z = B x z + t * B y z := by
    intro x y z t
    dsimp only [B]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hB_add_smul_right : ∀ x y z (t : ℚ), B z (x + t • y) = B z x + t * B z y := by
    intro x y z t
    rw [hB_symm z, hB_add_smul_left, hB_symm x z, hB_symm y z]
  have hB_quad : ∀ x y (t : ℚ),
      B (x + t • y) (x + t • y) = B x x + 2 * t * B x y + t ^ 2 * B y y := by
    intro x y t
    rw [hB_add_smul_left, hB_add_smul_right, hB_add_smul_right, hB_symm y x]
    ring
  have hB_u : ∀ x, B x u = x i := by
    intro x
    have h1 : B x u = ∑ k, x k * (H.mulVec u k) := by
      dsimp only [B]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [h1, hu]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      simp [Pi.single_eq_of_ne hki]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hBuu : B u u = u i := hB_u u
  have hBpu : B p u = p i := hB_u p
  have hu_ne : u ≠ 0 := by
    intro h0
    have h1 : (H.mulVec u) i = (1 : ℚ) := by rw [hu]; simp
    rw [h0, Matrix.mulVec_zero] at h1
    simp at h1
  have hB_nonneg_orth : ∀ x, B p x = 0 → 0 ≤ B x x := by
    intro x hpx
    by_cases hx : x = 0
    · subst hx
      dsimp only [B]
      simp
    · exact le_of_lt (hpos_orth x hx hpx)
  constructor
  · intro hpos
    have hui_neg : u i < 0 := by
      by_contra hge
      push Not at hge
      rcases lt_or_eq_of_le hge with hui_pos | hui_zero
      · set t : ℚ := -(p i / u i)
        set y : Fin n → ℚ := p + t • u
        have hui_ne : u i ≠ 0 := ne_of_gt hui_pos
        have hyi : y i = 0 := by
          simp only [y, t, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          field_simp
          ring
        have hByy : B y y = B p p - (p i) ^ 2 / u i := by
          have hq := hB_quad p u t
          rw [hBpu, hBuu] at hq
          dsimp only [y]
          rw [hq]
          simp only [t]
          field_simp
          ring
        have hpy : 0 ≤ B p p - (p i) ^ 2 / u i := by
          simpa [hyi, hByy] using hpos y
        have hsq : 0 ≤ (p i) ^ 2 / u i := div_nonneg (sq_nonneg (p i)) (le_of_lt hui_pos)
        linarith
      · have hui0 : u i = 0 := hui_zero.symm
        have hpi_ne : p i ≠ 0 := by
          intro hpi0
          have h1 : B p u = 0 := by rw [hBpu, hpi0]
          have h2 : 0 < B u u := hpos_orth u hu_ne h1
          rw [hBuu, hui0] at h2
          linarith
        set t : ℚ := -(B p p + r * (p i) ^ 2 + 1) / (2 * p i)
        set y : Fin n → ℚ := p + t • u
        have hyi : y i = p i := by
          simp only [y, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hui0, mul_zero, add_zero]
        have hByy : B y y + r * (y i) ^ 2 = -1 := by
          rw [hyi]
          have hq := hB_quad p u t
          rw [hBpu, hBuu, hui0] at hq
          dsimp only [y]
          rw [hq]
          simp only [t]
          field_simp
          ring
        have hpy := hpos y
        rw [hByy] at hpy
        linarith
    refine ⟨hui_neg, ?_⟩
    have hpu := hpos u
    rw [hBuu] at hpu
    have hneg_pos : 0 < -u i := neg_pos.mpr hui_neg
    have h1 : 1 ≤ r * (-u i) := by nlinarith
    have h2 : 1 / (-u i) ≤ r := (div_le_iff₀ hneg_pos).mpr h1
    have h3 : -(1 / u i) = 1 / (-u i) := by rw [div_neg]
    linarith
  · rintro ⟨hui_neg, hr_ge⟩ x
    have hpi_ne : p i ≠ 0 := by
      intro hpi0
      have h1 : B p u = 0 := by rw [hBpu, hpi0]
      have h2 : 0 < B u u := hpos_orth u hu_ne h1
      rw [hBuu] at h2
      linarith
    set t : ℚ := -(B p x) / p i
    set v : Fin n → ℚ := x + t • u
    have hBpv : B p v = 0 := by
      dsimp only [v]
      rw [hB_add_smul_right, hBpu]
      simp only [t]
      field_simp
      ring
    have hBvv : 0 ≤ B v v := hB_nonneg_orth v hBpv
    have hq := hB_quad x u t
    rw [hB_u x, hBuu] at hq
    have hBvv' : 0 ≤ B x x + 2 * t * x i + t ^ 2 * u i := by
      simpa only [v, hq] using hBvv
    have hui_ne : u i ≠ 0 := ne_of_lt hui_neg
    have hid : B x x + 2 * t * x i + t ^ 2 * u i =
        B x x + u i * (t + x i / u i) ^ 2 - (x i) ^ 2 / u i := by
      field_simp
      ring
    have hterm : u i * (t + x i / u i) ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (le_of_lt hui_neg) (sq_nonneg _)
    have hrew : B x x - (x i) ^ 2 / u i = B x x + (-(1 / u i)) * (x i) ^ 2 := by
      ring
    have hge : (-(1 / u i)) * (x i) ^ 2 ≤ r * (x i) ^ 2 :=
      mul_le_mul_of_nonneg_right hr_ge (sq_nonneg (x i))
    linarith
