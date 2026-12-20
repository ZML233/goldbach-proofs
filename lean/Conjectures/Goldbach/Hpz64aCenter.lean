import Mathlib

theorem Conjectures.Goldbach.Hpz64aCenter : (by
  classical
  exact
    ∀ (n : ℕ) (W : Fin n → Fin n → ℚ), 4 ≤ n →
      (∀ i j, W i j = W j i) → (∀ i, W i i = 0) →
      ∃! z : ℚ × (Fin n → ℚ),
        let c := z.1
        let u := z.2
        let B := fun i j => if i = j then 0 else W i j - c - u i - u j
        (∑ i, u i) = 0 ∧ (∀ i, (∑ j, B i j) = 0) ∧
        (∑ i, ∑ j, (W i j)^2) = (∑ i, ∑ j, (B i j)^2) +
          (n : ℚ)*(n-1 : ℚ)*c^2 + 2*(n-2 : ℚ)*(∑ i, (u i)^2)) := by
  classical
  intro n W hn hsym hdiag
  have hn4 : (4 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have hn0 : (n : ℚ) ≠ 0 := by linarith
  have hn1 : (n : ℚ) - 1 ≠ 0 := by linarith
  have hn2 : (n : ℚ) - 2 ≠ 0 := by linarith
  set r : Fin n → ℚ := fun i => ∑ j, W i j with hr
  set S : ℚ := ∑ i, r i with hS
  set c0 : ℚ := S / ((n : ℚ) * ((n : ℚ) - 1)) with hc
  set u0 : Fin n → ℚ := fun i => (r i - ((n : ℚ) - 1) * c0) / ((n : ℚ) - 2) with hu
  set B0 : Fin n → Fin n → ℚ := fun i j => if i = j then 0 else W i j - c0 - u0 i - u0 j with hB
  have hite : ∀ (f : Fin n → ℚ) (i : Fin n),
      (∑ j, if i = j then (0 : ℚ) else f j) = ∑ j, f j - f i := by
    intro f i
    have h : ∀ j, (if i = j then (0 : ℚ) else f j) = f j - (if i = j then f j else 0) := by
      intro j
      by_cases hij : i = j <;> simp [hij]
    rw [Finset.sum_congr rfl (fun j _ => h j), Finset.sum_sub_distrib, Fintype.sum_ite_eq]
  have hc0 : (n : ℚ) * ((n : ℚ) - 1) * c0 = S := by
    rw [hc]
    exact mul_div_cancel₀ S (mul_ne_zero hn0 hn1)
  have hu0sum : ∑ i, u0 i = 0 := by
    have hconst : ∑ i : Fin n, (((n : ℚ) - 1) * c0) = (n : ℚ) * (((n : ℚ) - 1) * c0) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hc0' : (n : ℚ) * (((n : ℚ) - 1) * c0) = S := by
      rw [← mul_assoc]
      exact hc0
    have hnum : ∑ i : Fin n, (r i - ((n : ℚ) - 1) * c0) = 0 := by
      rw [Finset.sum_sub_distrib, hconst, ← hS, hc0', sub_self]
    rw [hu]
    dsimp only
    rw [← Finset.sum_div, hnum, zero_div]
  have hrow_eq : ∀ (c : ℚ) (u : Fin n → ℚ),
      (∑ i, u i) = 0 →
      (∀ i, ∑ j, (if i = j then (0 : ℚ) else W i j - c - u i - u j) = 0) →
      ∀ i, r i = ((n : ℚ) - 1) * c + ((n : ℚ) - 2) * u i := by
    intro c u husum' hrow' i
    have h1 := hrow' i
    rw [hite (fun j => W i j - c - u i - u j) i] at h1
    have h2 : ∑ j, (W i j - c - u i - u j) = r i - (n : ℚ) * c - (n : ℚ) * u i := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      simp [hr, husum', Finset.sum_const, Finset.card_univ]
    rw [h2] at h1
    have h3 : W i i - c - u i - u i = -c - 2 * u i := by
      rw [hdiag i]
      ring
    rw [h3] at h1
    ring_nf at h1 ⊢
    linarith
  have hrow0 : ∀ i, ∑ j, B0 i j = 0 := by
    intro i
    have hsplit : ∑ j, B0 i j = ∑ j, (W i j - c0 - u0 i - u0 j) - (W i i - c0 - u0 i - u0 i) := by
      have h : ∀ j, B0 i j = (W i j - c0 - u0 i - u0 j) - (if i = j then (W i j - c0 - u0 i - u0 j) else 0) := by
        intro j
        rw [hB]
        dsimp only
        by_cases hij : i = j <;> simp [hij]
      rw [Finset.sum_congr rfl (fun j _ => h j), Finset.sum_sub_distrib, Fintype.sum_ite_eq]
    rw [hsplit]
    have hf : ∑ j, (W i j - c0 - u0 i - u0 j) = r i - (n : ℚ) * c0 - (n : ℚ) * u0 i := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      simp [hr, hu0sum, Finset.sum_const, Finset.card_univ]
    rw [hf]
    have hfii : W i i - c0 - u0 i - u0 i = -c0 - 2 * u0 i := by
      rw [hdiag i]
      ring
    rw [hfii]
    have hdef : ((n : ℚ) - 2) * u0 i = r i - ((n : ℚ) - 1) * c0 := by
      rw [hu]
      dsimp only
      exact mul_div_cancel₀ _ hn2
    ring_nf at hdef ⊢
    linarith
  have hrow0ex : ∀ i, (∑ j, (if i = j then (0 : ℚ) else W i j - c0 - u0 i - u0 j)) = 0 := by
    intro i
    have h := hrow0 i
    simpa only [hB] using h
  have hB0diag : ∀ i, B0 i i = 0 := by
    intro i
    simp [hB]
  have hB0sym : ∀ i j, B0 i j = B0 j i := by
    intro i j
    rw [hB]
    dsimp only
    by_cases hij : i = j
    · simp [hij]
    · rw [if_neg hij, if_neg (Ne.symm hij), hsym i j]
      ring
  have hW_split : ∀ i j, W i j = B0 i j + (if i = j then (0 : ℚ) else c0 + u0 i + u0 j) := by
    intro i j
    rw [hB]
    dsimp only
    by_cases hij : i = j
    · rw [if_pos hij, if_pos hij, hij, hdiag j]
      ring
    · rw [if_neg hij, if_neg hij]
      ring
  have hEnergy : ∀ (c : ℚ) (u : Fin n → ℚ) (B : Fin n → Fin n → ℚ),
      (∑ i, u i) = 0 →
      (∀ i, B i i = 0) →
      (∀ i j, B i j = B j i) →
      (∀ i, ∑ j, B i j = 0) →
      (∀ i j, W i j = B i j + (if i = j then 0 else c + u i + u j)) →
      (∑ i, ∑ j, (W i j)^2)
        = (∑ i, ∑ j, (B i j)^2)
          + (n : ℚ) * ((n : ℚ) - 1) * c^2
          + 2 * ((n : ℚ) - 2) * (∑ i, (u i)^2) := by
    intro c u B husum hBdiag' hBsym' hBrad' hW'
    have hsq : ∀ i j, (W i j)^2 = (B i j)^2 + 2 * (B i j) * (if i = j then (0 : ℚ) else c + u i + u j) + (if i = j then (0 : ℚ) else c + u i + u j)^2 := by
      intro i j
      rw [hW' i j]
      ring
    have hsum_sq : ∑ i, ∑ j, (W i j)^2
        = (∑ i, ∑ j, (B i j)^2)
          + (∑ i, ∑ j, 2 * (B i j) * (if i = j then (0 : ℚ) else c + u i + u j))
          + (∑ i, ∑ j, (if i = j then (0 : ℚ) else c + u i + u j)^2) := by
      calc ∑ i, ∑ j, (W i j)^2
          = ∑ i, ∑ j, ((B i j)^2 + 2 * (B i j) * (if i = j then (0 : ℚ) else c + u i + u j) + (if i = j then (0 : ℚ) else c + u i + u j)^2) := by
              apply Finset.sum_congr rfl
              intro i _
              apply Finset.sum_congr rfl
              intro j _
              exact hsq i j
        _ = ∑ i, ((∑ j, (B i j)^2) + (∑ j, 2 * (B i j) * (if i = j then (0 : ℚ) else c + u i + u j)) + (∑ j, (if i = j then (0 : ℚ) else c + u i + u j)^2)) := by
              apply Finset.sum_congr rfl
              intro i _
              rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        _ = (∑ i, ∑ j, (B i j)^2) + (∑ i, ∑ j, 2 * (B i j) * (if i = j then (0 : ℚ) else c + u i + u j)) + (∑ i, ∑ j, (if i = j then (0 : ℚ) else c + u i + u j)^2) := by
              rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hBC_point : ∀ i j, 2 * (B i j) * (if i = j then (0 : ℚ) else c + u i + u j) = 2 * (c * B i j + u i * B i j + u j * B i j) := by
      intro i j
      by_cases hij : i = j
      · rw [if_pos hij, hij, hBdiag' j]
        ring
      · rw [if_neg hij]
        ring
    have hBC : ∑ i, ∑ j, 2 * (B i j) * (if i = j then (0 : ℚ) else c + u i + u j) = 0 := by
      calc ∑ i, ∑ j, 2 * (B i j) * (if i = j then (0 : ℚ) else c + u i + u j)
          = ∑ i, ∑ j, 2 * (c * B i j + u i * B i j + u j * B i j) := by
              apply Finset.sum_congr rfl
              intro i _
              apply Finset.sum_congr rfl
              intro j _
              exact hBC_point i j
        _ = 2 * ∑ i, ∑ j, (c * B i j + u i * B i j + u j * B i j) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro i _
              rw [← Finset.mul_sum]
        _ = 2 * ∑ i, (c * (∑ j, B i j) + u i * (∑ j, B i j) + ∑ j, u j * B i j) := by
              congr 1
              apply Finset.sum_congr rfl
              intro i _
              rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ = 2 * ∑ i, ∑ j, u j * B i j := by
              congr 1
              apply Finset.sum_congr rfl
              intro i _
              rw [hBrad' i]
              ring
        _ = 2 * ∑ j, ∑ i, u j * B i j := by
              rw [Finset.sum_comm]
        _ = 2 * ∑ j, u j * (∑ i, B i j) := by
              congr 1
              apply Finset.sum_congr rfl
              intro j _
              rw [Finset.mul_sum]
        _ = 0 := by
              have hcol : ∀ j, ∑ i, B i j = 0 := by
                intro j
                calc ∑ i, B i j = ∑ i, B j i := Finset.sum_congr rfl (fun i _ => hBsym' i j)
                  _ = 0 := hBrad' j
              simp [hcol]
    have hQinner : ∀ i, ∑ j, (c + u i + u j)^2 = (n : ℚ) * (c + u i)^2 + (∑ i, (u i)^2) := by
      intro i
      have hpt : ∀ j, (c + u i + u j)^2 = (c + u i)^2 + 2 * (c + u i) * u j + (u j)^2 := by
        intro j
        ring
      calc ∑ j, (c + u i + u j)^2
          = ∑ j, ((c + u i)^2 + 2 * (c + u i) * u j + (u j)^2) := by
              apply Finset.sum_congr rfl
              intro j _
              exact hpt j
        _ = ∑ j, (c + u i)^2 + ∑ j, 2 * (c + u i) * u j + ∑ j, (u j)^2 := by
              rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        _ = (n : ℚ) * (c + u i)^2 + 2 * (c + u i) * (∑ j, u j) + ∑ j, (u j)^2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
        _ = (n : ℚ) * (c + u i)^2 + (∑ i, (u i)^2) := by
              rw [husum, mul_zero, add_zero]
    have huc : ∑ i, (c + u i)^2 = (n : ℚ) * c^2 + (∑ i, (u i)^2) := by
      have hpt : ∀ i, (c + u i)^2 = c^2 + 2 * c * u i + (u i)^2 := by
        intro i
        ring
      calc ∑ i, (c + u i)^2
          = ∑ i, (c^2 + 2 * c * u i + (u i)^2) := by
              apply Finset.sum_congr rfl
              intro i _
              exact hpt i
        _ = ∑ i, c^2 + ∑ i, 2 * c * u i + ∑ i, (u i)^2 := by
              rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        _ = (n : ℚ) * c^2 + 2 * c * (∑ i, u i) + ∑ i, (u i)^2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
        _ = (n : ℚ) * c^2 + (∑ i, (u i)^2) := by
              rw [husum, mul_zero, add_zero]
    have hA : ∑ i, ∑ j, (c + u i + u j)^2 = (n : ℚ) * ((n : ℚ) * c^2 + ∑ i, (u i)^2) + (n : ℚ) * (∑ i, (u i)^2) := by
      calc ∑ i, ∑ j, (c + u i + u j)^2
          = ∑ i, ((n : ℚ) * (c + u i)^2 + ∑ i, (u i)^2) := by
              apply Finset.sum_congr rfl
              intro i _
              exact hQinner i
        _ = (n : ℚ) * (∑ i, (c + u i)^2) + ∑ i, (∑ i, (u i)^2) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = (n : ℚ) * ((n : ℚ) * c^2 + ∑ i, (u i)^2) + (n : ℚ) * (∑ i, (u i)^2) := by
              rw [huc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hD : ∑ i, (c + u i + u i)^2 = (n : ℚ) * c^2 + 4 * (∑ i, (u i)^2) := by
      have hpt : ∀ i, (c + u i + u i)^2 = c^2 + 4 * c * u i + 4 * (u i)^2 := by
        intro i
        ring
      calc ∑ i, (c + u i + u i)^2
          = ∑ i, (c^2 + 4 * c * u i + 4 * (u i)^2) := by
              apply Finset.sum_congr rfl
              intro i _
              exact hpt i
        _ = ∑ i, c^2 + ∑ i, 4 * c * u i + ∑ i, 4 * (u i)^2 := by
              rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        _ = (n : ℚ) * c^2 + 4 * c * (∑ i, u i) + 4 * (∑ i, (u i)^2) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum]
        _ = (n : ℚ) * c^2 + 4 * (∑ i, (u i)^2) := by
              rw [husum, mul_zero, add_zero]
    have hQ : ∑ i, ∑ j, (if i = j then (0 : ℚ) else c + u i + u j)^2 = (n : ℚ) * ((n : ℚ) - 1) * c^2 + 2 * ((n : ℚ) - 2) * (∑ i, (u i)^2) := by
      have hsplit : ∑ i, ∑ j, (if i = j then (0 : ℚ) else c + u i + u j)^2 = (∑ i, ∑ j, (c + u i + u j)^2) - ∑ i, (c + u i + u i)^2 := by
        calc ∑ i, ∑ j, (if i = j then (0 : ℚ) else c + u i + u j)^2
            = ∑ i, ∑ j, (if i = j then (0 : ℚ) else (c + u i + u j)^2) := by
                apply Finset.sum_congr rfl
                intro i _
                apply Finset.sum_congr rfl
                intro j _
                by_cases hij : i = j <;> simp [hij]
          _ = ∑ i, (∑ j, (if i = j then (0 : ℚ) else (c + u i + u j)^2)) := rfl
          _ = ∑ i, (∑ j, (c + u i + u j)^2 - (c + u i + u i)^2) := by
                apply Finset.sum_congr rfl
                intro i _
                exact hite (fun j => (c + u i + u j)^2) i
          _ = (∑ i, ∑ j, (c + u i + u j)^2) - ∑ i, (c + u i + u i)^2 := by
                rw [Finset.sum_sub_distrib]
      rw [hsplit, hA, hD]
      ring
    rw [hsum_sq, hBC, hQ]
    ring
  have henergy0 : (∑ i, ∑ j, (W i j)^2)
      = (∑ i, ∑ j, (if i = j then (0 : ℚ) else W i j - c0 - u0 i - u0 j)^2)
        + (n : ℚ) * ((n : ℚ) - 1) * c0^2
        + 2 * ((n : ℚ) - 2) * (∑ i, (u0 i)^2) := by
    have h := hEnergy c0 u0 B0 hu0sum hB0diag hB0sym hrow0 hW_split
    simpa only [hB] using h
  refine ⟨(c0, u0), ?_, ?_⟩
  · dsimp only
    exact ⟨hu0sum, hrow0ex, henergy0⟩
  · rintro ⟨c, u⟩ h
    dsimp only at h
    obtain ⟨husum, hrow, -⟩ := h
    have hrgu := hrow_eq c u husum hrow
    have hr0 := hrow_eq c0 u0 hu0sum hrow0ex
    have hS1 : S = (n : ℚ) * ((n : ℚ) - 1) * c := by
      calc S = ∑ i, r i := hS
        _ = ∑ i, (((n : ℚ) - 1) * c + ((n : ℚ) - 2) * u i) := Finset.sum_congr rfl (fun i _ => hrgu i)
        _ = ∑ i, (((n : ℚ) - 1) * c) + ∑ i, (((n : ℚ) - 2) * u i) := Finset.sum_add_distrib
        _ = (n : ℚ) * (((n : ℚ) - 1) * c) + ((n : ℚ) - 2) * (∑ i, u i) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
        _ = (n : ℚ) * ((n : ℚ) - 1) * c := by
              rw [husum, mul_zero, add_zero]
              ring
    have hcc : (n : ℚ) * ((n : ℚ) - 1) * c = (n : ℚ) * ((n : ℚ) - 1) * c0 := hS1.symm.trans hc0.symm
    have hc_eq : c = c0 := mul_left_cancel₀ (mul_ne_zero hn0 hn1) hcc
    have hu_eq : u = u0 := by
      funext i
      have h1 := hrgu i
      rw [hc_eq] at h1
      have h2 := hr0 i
      exact mul_left_cancel₀ hn2 (add_left_cancel (h1.symm.trans h2))
    exact Prod.ext_iff.mpr ⟨hc_eq, hu_eq⟩
