import Mathlib

theorem Conjectures.Goldbach.Hpz61mShift : (by
  classical
  exact
    ∀ (A I : Finset ℕ) (l : ℕ) (w : ℕ → ℚ), (∀ h ∈ A, 0 < h) →
      let C := fun S : Finset ℕ => (-1 : ℚ)^(A.card - S.card) *
        (∏ h ∈ S, (1 + (h : ℚ)^2)) / (∏ h ∈ A, (h : ℚ)^2)
      let R := fun M : ℕ → ℚ => ∑ S ∈ A.powerset, C S * M (l + S.card)
      let x := fun j : ℕ => 1 / (1 + (j : ℚ)^2)
      let M := fun k : ℕ => ∑ j ∈ I, w j * (x j)^k
      R M = ∑ j ∈ I, w j * (x j)^l *
        ∏ h ∈ A, (((1 + (h : ℚ)^2) * x j - 1) / (h : ℚ)^2)) := by
  classical
  intro A I l w _hpos
  dsimp only
  set x : ℕ → ℚ := fun j => 1 / (1 + (j : ℚ) ^ 2)
  set D : ℚ := ∏ h ∈ A, (h : ℚ) ^ 2
  have hprod : ∀ j : ℕ,
      (∏ h ∈ A, (((1 + (h : ℚ) ^ 2) * x j - 1) / (h : ℚ) ^ 2)) =
      ∑ S ∈ A.powerset,
        ((-1 : ℚ) ^ (A.card - S.card) * (∏ h ∈ S, (1 + (h : ℚ) ^ 2)) / D) * (x j) ^ S.card := by
    intro j
    rw [Finset.prod_div_distrib]
    have hnum : (∏ h ∈ A, ((1 + (h : ℚ) ^ 2) * x j - 1)) =
        ∑ S ∈ A.powerset,
          (-1 : ℚ) ^ (A.card - S.card) * (∏ h ∈ S, (1 + (h : ℚ) ^ 2)) * (x j) ^ S.card := by
      have hsub : (∏ h ∈ A, ((1 + (h : ℚ) ^ 2) * x j - 1)) =
          ∏ h ∈ A, ((1 + (h : ℚ) ^ 2) * x j + (-1 : ℚ)) := by
        refine Finset.prod_congr rfl fun h _ => ?_
        ring
      rw [hsub, Finset.prod_add]
      refine Finset.sum_congr rfl fun S hS => ?_
      have hSA : S ⊆ A := Finset.mem_powerset.mp hS
      have hcard : (A \ S).card = A.card - S.card := by
        have h1 := Finset.card_sdiff_add_card_eq_card hSA
        omega
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const, hcard]
      ring
    rw [hnum, Finset.sum_div]
    refine Finset.sum_congr rfl fun S _ => ?_
    ring
  calc
    ∑ S ∈ A.powerset,
        ((-1 : ℚ) ^ (A.card - S.card) * (∏ h ∈ S, (1 + (h : ℚ) ^ 2)) / D) *
          ∑ j ∈ I, w j * (x j) ^ (l + S.card)
      = ∑ S ∈ A.powerset, ∑ j ∈ I,
          ((-1 : ℚ) ^ (A.card - S.card) * (∏ h ∈ S, (1 + (h : ℚ) ^ 2)) / D) *
            (w j * (x j) ^ (l + S.card)) := by
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [Finset.mul_sum]
    _ = ∑ j ∈ I, ∑ S ∈ A.powerset,
          ((-1 : ℚ) ^ (A.card - S.card) * (∏ h ∈ S, (1 + (h : ℚ) ^ 2)) / D) *
            (w j * (x j) ^ (l + S.card)) := Finset.sum_comm
    _ = ∑ j ∈ I, w j * (x j) ^ l *
          ∑ S ∈ A.powerset,
            ((-1 : ℚ) ^ (A.card - S.card) * (∏ h ∈ S, (1 + (h : ℚ) ^ 2)) / D) * (x j) ^ S.card := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [pow_add]
        ring
    _ = ∑ j ∈ I, w j * (x j) ^ l *
          ∏ h ∈ A, (((1 + (h : ℚ) ^ 2) * x j - 1) / (h : ℚ) ^ 2) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hprod j]
