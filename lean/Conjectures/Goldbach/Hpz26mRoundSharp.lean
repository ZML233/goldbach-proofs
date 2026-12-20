import Mathlib

theorem Conjectures.Goldbach.Hpz26mRoundSharp : (by
  classical
  exact
    ∀ k : ℕ, 0 < k →
      let a := (k : ℚ)
      let q := fun x y : ℚ => (x-a*y)*(x-a*(a+2)*y)
      let t := (a+3)/(2*a*(a+2))
      |t| ≤ 1 ∧ q 1 t = -((a+1)^2)/(4*(a+2)) ∧
      (∀ x y : ℚ, |x| ≤ 1 → |y| ≤ 1 → q 1 t ≤ q x y) ∧
      ∀ N : ℕ, ((∃ x y : ℤ, |x| ≤ (N : ℤ) ∧ |y| ≤ (N : ℤ) ∧ q x y < 0) ↔ k+1 ≤ N)) := by
  classical
  intro k hk
  dsimp only
  let a : ℚ := (k : ℚ)
  let q : ℚ → ℚ → ℚ := fun x y => (x - a*y)*(x - a*(a+2)*y)
  let t : ℚ := (a+3)/(2*a*(a+2))
  change |t| ≤ 1 ∧ q 1 t = -((a+1)^2)/(4*(a+2)) ∧
    (∀ x y : ℚ, |x| ≤ 1 → |y| ≤ 1 → q 1 t ≤ q x y) ∧
    ∀ N : ℕ, ((∃ x y : ℤ, |x| ≤ (N : ℤ) ∧ |y| ≤ (N : ℤ) ∧
      q (x : ℚ) (y : ℚ) < 0) ↔ k+1 ≤ N)
  have ha : 0 < a := by
    dsimp only [a]
    exact_mod_cast hk
  have ha1 : 1 ≤ a := by
    dsimp only [a]
    exact_mod_cast hk
  have ha2pos : 0 < a + 2 := by linarith
  have ha_ne : a ≠ 0 := ne_of_gt ha
  have ha2_ne : a + 2 ≠ 0 := ne_of_gt ha2pos
  have ht_nonneg : 0 ≤ t := by
    dsimp only [t]
    apply div_nonneg
    · linarith
    · positivity
  have ht_abs : |t| ≤ 1 := by
    rw [abs_of_nonneg ht_nonneg]
    dsimp only [t]
    rw [div_le_iff₀ (by positivity : (0 : ℚ) < 2 * a * (a + 2))]
    nlinarith [ha1, sq_nonneg (a - 1)]
  have htq : q 1 t = -((a+1)^2)/(4*(a+2)) := by
    dsimp only [q, t]
    field_simp [ha_ne, ha2_ne]
    ring
  have hq_nonpos : q 1 t ≤ 0 := by
    rw [htq]
    apply div_nonpos_of_nonpos_of_nonneg
    · nlinarith [sq_nonneg (a + 1)]
    · positivity
  have hq_min : ∀ x y : ℚ, |x| ≤ 1 → |y| ≤ 1 → q 1 t ≤ q x y := by
    intro x y hx hy
    have hx2 : x^2 ≤ 1 := by
      have h := abs_le.mp hx
      have h1 : x - 1 ≤ 0 := by linarith [h.2]
      have h2 : 0 ≤ x + 1 := by linarith [h.1]
      have h3 : (x - 1) * (x + 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h1 h2
      nlinarith [h3]
    have hsq : 0 ≤ a^2 * (a + 2) * (y - (a + 3) * x / (2 * a * (a + 2)))^2 := by
      apply mul_nonneg
      · apply mul_nonneg
        · positivity
        · linarith
      · exact sq_nonneg _
    have hxq : q 1 t ≤ x^2 * q 1 t := by
      simpa using mul_le_mul_of_nonpos_right hx2 hq_nonpos
    have hqid : q x y = a^2 * (a + 2) *
        (y - (a + 3) * x / (2 * a * (a + 2)))^2 + x^2 * q 1 t := by
      rw [htq]
      dsimp only [q]
      field_simp [ha_ne, ha2_ne]
      ring
    calc
      q 1 t ≤ x^2 * q 1 t := hxq
      _ ≤ a^2 * (a + 2) * (y - (a + 3) * x / (2 * a * (a + 2)))^2 + x^2 * q 1 t := by
            linarith
      _ = q x y := by rw [hqid]
  have hNpart : ∀ N : ℕ, ((∃ x y : ℤ, |x| ≤ (N : ℤ) ∧ |y| ≤ (N : ℤ) ∧
      q (x : ℚ) (y : ℚ) < 0) ↔ k+1 ≤ N) := by
    intro N
    constructor
    · rintro ⟨x, y, hxabs, hyabs, hqneg⟩
      by_contra hNlt
      have hNle : N ≤ k := by omega
      let A : ℚ := (x : ℚ) - (k : ℚ) * (y : ℚ)
      let B : ℚ := (x : ℚ) - (k : ℚ) * ((k : ℚ) + 2) * (y : ℚ)
      have hprod : A * B < 0 := by
        simpa [A, B, q, a] using hqneg
      have hkpos : (0 : ℚ) < (k : ℚ) := by exact_mod_cast hk
      have hxle : (x : ℚ) ≤ (N : ℚ) := by
        have h := (abs_le.mp hxabs).2
        exact_mod_cast h
      have hxge : -(N : ℚ) ≤ (x : ℚ) := by
        have h := (abs_le.mp hxabs).1
        exact_mod_cast h
      have hNk : (N : ℚ) ≤ (k : ℚ) := by exact_mod_cast hNle
      rcases lt_trichotomy y 0 with hyneg | hyzero | hypos
      · have hynegq : (y : ℚ) < 0 := by exact_mod_cast hyneg
        have hAneg : A < 0 := by
          by_contra hA
          have hAnonneg : 0 ≤ A := le_of_not_gt hA
          have hBgtA : A < B := by
            have hdiff : 0 < B - A := by
              have hkk : 0 < (k : ℚ) * ((k : ℚ) + 1) := by
                exact mul_pos hkpos (by linarith)
              have hneg : 0 < -(y : ℚ) := by linarith
              have hdiff_eq : B - A = (k : ℚ) * ((k : ℚ) + 1) * (-(y : ℚ)) := by
                dsimp only [A, B]
                ring
              rw [hdiff_eq]
              exact mul_pos hkk hneg
            linarith
          have hBnonneg : 0 ≤ B := le_of_lt (lt_of_le_of_lt hAnonneg hBgtA)
          have hprod_nonneg : 0 ≤ A * B := mul_nonneg hAnonneg hBnonneg
          linarith
        have hym1 : (y : ℚ) ≤ -1 := by
          have : y ≤ (-1 : ℤ) := by omega
          exact_mod_cast this
        have hky : (k : ℚ) * (y : ℚ) ≤ -(k : ℚ) := by
          have hkk : (0 : ℚ) ≤ (k : ℚ) := le_of_lt hkpos
          simpa using mul_le_mul_of_nonneg_left hym1 hkk
        have hxlt : (x : ℚ) < -(k : ℚ) := by nlinarith [hAneg, hky]
        nlinarith [hxlt, hxge, hNk]
      · subst y
        have : (x : ℚ) * (x : ℚ) < 0 := by
          simpa [q, a] using hqneg
        nlinarith [mul_self_nonneg (x : ℚ)]
      · have hyposq : (0 : ℚ) < (y : ℚ) := by exact_mod_cast hypos
        have hApos : 0 < A := by
          by_contra hA
          have hAnonpos : A ≤ 0 := le_of_not_gt hA
          have hBltA : B < A := by
            have hdiff : 0 < A - B := by
              have hkk : 0 < (k : ℚ) * ((k : ℚ) + 1) := by
                exact mul_pos hkpos (by linarith)
              have hdiff_eq : A - B = (k : ℚ) * ((k : ℚ) + 1) * (y : ℚ) := by
                dsimp only [A, B]
                ring
              rw [hdiff_eq]
              exact mul_pos hkk hyposq
            linarith
          have hBnonpos : B ≤ 0 := le_of_lt (lt_of_lt_of_le hBltA hAnonpos)
          have hprod_nonneg : 0 ≤ A * B := mul_nonneg_of_nonpos_of_nonpos hAnonpos hBnonpos
          linarith
        have hy1 : (1 : ℚ) ≤ (y : ℚ) := by
          have : (1 : ℤ) ≤ y := by omega
          exact_mod_cast this
        have hky : (k : ℚ) ≤ (k : ℚ) * (y : ℚ) := by
          have hkk : (0 : ℚ) ≤ (k : ℚ) := le_of_lt hkpos
          simpa using mul_le_mul_of_nonneg_left hy1 hkk
        have hxgt : (k : ℚ) < (x : ℚ) := by nlinarith [hApos, hky]
        nlinarith [hxgt, hxle, hNk]
    · intro hN
      refine ⟨(k + 1 : ℤ), 1, ?_, ?_, ?_⟩
      · have hk1 : (k + 1 : ℤ) ≤ (N : ℤ) := by exact_mod_cast hN
        have hk1_nonneg : (0 : ℤ) ≤ (k + 1 : ℤ) := by positivity
        rw [abs_of_nonneg hk1_nonneg]
        exact hk1
      · have hN2 : 2 ≤ N := by omega
        have hN2' : (2 : ℤ) ≤ (N : ℤ) := by exact_mod_cast hN2
        rw [abs_of_nonneg (by positivity : (0 : ℤ) ≤ (1 : ℤ))]
        omega
      · dsimp only [q, a]
        push_cast
        have hk1q : (1 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
        nlinarith [hk1q]
  exact ⟨ht_abs, htq, hq_min, hNpart⟩
