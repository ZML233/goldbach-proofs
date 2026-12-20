import Mathlib

theorem Conjectures.Goldbach.Hpu18mCorePrune : (by
  classical
  exact
    ∀ (n : ℕ) (H : Matrix (Fin n) (Fin n) ℚ), H.IsSymm →
      let B := fun (x y : Fin n → ℚ) => ∑ i, ∑ j, x i * H i j * y j
      ∀ p, B p p < 0 →
      (∀ x : Fin n → ℚ, x ≠ 0 → B p x = 0 → 0 < B x x) →
      ∀ (i : Fin n) (u : Fin n → ℚ), H.mulVec u = Pi.single i 1 →
      ((∀ x : Fin n → ℚ, x i = 0 → 0 ≤ B x x) ↔ u i ≤ 0) ∧
      (0 < u i → let y := p - (p i / u i) • u
                 y i = 0 ∧ B y y < 0)) := by
  classical
  intro n H hH B p hpp horth i u hHu
  have hB_symm : ∀ x y : Fin n → ℚ, B x y = B y x := by
    intro x y
    dsimp only [B]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have hij : H b a = H a b := hH.apply a b
    rw [hij]
    ring
  have hB_add_smul_left : ∀ (x y z : Fin n → ℚ) (t : ℚ),
      B (x + t • y) z = B x z + t * B y z := by
    intro x y z t
    dsimp only [B]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hB_add_smul : ∀ (x y : Fin n → ℚ) (t : ℚ),
      B (x + t • y) (x + t • y) = B x x + 2 * t * B x y + t ^ 2 * B y y := by
    intro x y t
    rw [hB_add_smul_left, hB_symm x (x + t • y), hB_add_smul_left,
      hB_symm y (x + t • y), hB_add_smul_left, hB_symm y x]
    ring
  have hB_u : ∀ x : Fin n → ℚ, B x u = x i := by
    intro x
    dsimp only [B]
    have hmul : ∀ a : Fin n, ∑ b : Fin n, x a * H a b * u b = x a * (H.mulVec u a) := by
      intro a
      simp only [Matrix.mulVec, dotProduct, mul_assoc, ← Finset.mul_sum]
    simp_rw [hmul, hHu]
    rw [Finset.sum_eq_single i]
    · simp
    · intro a _ ha
      simp [Pi.single_eq_of_ne ha]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hBuu : B u u = u i := hB_u u
  have hBpu : B p u = p i := hB_u p
  have hu_ne : u ≠ 0 := by
    intro h0
    have h1 := congrFun hHu i
    rw [h0, Matrix.mulVec_zero] at h1
    simp at h1
  have hprune : 0 < u i → let y := p - (p i / u i) • u; y i = 0 ∧ B y y < 0 := by
    intro hui y
    have hy_eq : y = p + (-(p i / u i)) • u := by
      ext k
      simp only [y, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hyi : y i = 0 := by
      simp only [y, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      have hne : u i ≠ 0 := ne_of_gt hui
      field_simp
      ring
    have hByy : B y y < 0 := by
      rw [hy_eq, hB_add_smul, hBpu, hBuu]
      have hne : u i ≠ 0 := ne_of_gt hui
      have halg : B p p + 2 * -(p i / u i) * p i + (-(p i / u i)) ^ 2 * u i =
          B p p - (p i) ^ 2 / u i := by
        field_simp
        ring
      rw [halg]
      have hsq : 0 ≤ (p i) ^ 2 / u i := div_nonneg (sq_nonneg _) (le_of_lt hui)
      linarith
    exact ⟨hyi, hByy⟩
  refine ⟨?_, hprune⟩
  constructor
  · intro hpos
    by_contra hgt
    push Not at hgt
    obtain ⟨hy0, hyneg⟩ := hprune hgt
    have := hpos (p - (p i / u i) • u) hy0
    linarith
  · intro hui x hxi
    have hpi_ne : p i ≠ 0 := by
      intro hpi0
      have hpos_u : 0 < B u u := horth u hu_ne (by rw [hBpu, hpi0])
      rw [hBuu] at hpos_u
      linarith
    let t : ℚ := -(B p x) / p i
    let v : Fin n → ℚ := x + t • u
    have hBpv : B p v = 0 := by
      rw [hB_symm, hB_add_smul_left, hB_symm x p, hB_symm u p, hBpu]
      dsimp only [t]
      field_simp
      ring
    have hBvv : 0 ≤ B v v := by
      by_cases hv : v = 0
      · rw [hv]
        dsimp only [B]
        simp
      · exact le_of_lt (horth v hv hBpv)
    rw [hB_add_smul, hB_u x, hxi, hBuu] at hBvv
    have hterm : t ^ 2 * u i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) hui
    linarith
