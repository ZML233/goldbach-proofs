import Mathlib.Tactic

theorem Conjectures.Goldbach.Hpz60vRoots : (by
  classical
  exact
    ∀ (A B : Finset ℂ) (f g : ℂ → ℂ) (ε : ℝ),
      0 ≤ ε →
      let E := fun h : ℂ → ℂ => (∑ x ∈ A, f x * h x) - ∑ y ∈ B, g y * h y
      ∀ U : Finset ℂ, (∀ u ∈ U, ‖u‖ ≤ 1) →
      (∀ k : ℕ, k ≤ U.card → ‖E (fun z => z^k)‖ ≤ ε) →
      ‖E (fun z => ∏ u ∈ U, (z-u))‖ ≤ ε * 2^U.card) := by
  classical
  intro A B f g ε hε
  dsimp only
  intro U hU hE
  let E : (ℂ → ℂ) → ℂ := fun h => (∑ x ∈ A, f x * h x) - ∑ y ∈ B, g y * h y
  let c : Finset ℂ → ℂ := fun T => (-1 : ℂ)^(U.card - T.card) * ∏ u ∈ U \ T, u
  have hE' : ∀ k : ℕ, k ≤ U.card → ‖E (fun z => z^k)‖ ≤ ε := by
    intro k hk
    simpa only [E] using hE k hk
  have hexp : ∀ z : ℂ, ∏ u ∈ U, (z - u) = ∑ T ∈ U.powerset, c T * z^(T.card) := by
    intro z
    have hp := Finset.prod_add (fun _ : ℂ => z) (fun u : ℂ => -u) U
    calc
      ∏ u ∈ U, (z - u) = ∏ u ∈ U, (z + -u) := by simp only [sub_eq_add_neg]
      _ = ∑ T ∈ U.powerset, (∏ u ∈ T, z) * ∏ u ∈ U \ T, (-u) := hp
      _ = ∑ T ∈ U.powerset, c T * z ^ T.card := by
        apply Finset.sum_congr rfl
        intro T hT
        have hTU : T ⊆ U := Finset.mem_powerset.mp hT
        have hcard : (U \ T).card = U.card - T.card := Finset.card_sdiff_of_subset hTU
        have hneg : (∏ u ∈ U \ T, (-u)) = (-1 : ℂ)^(U.card - T.card) * ∏ u ∈ U \ T, u := by
          rw [show (∏ u ∈ U \ T, (-u)) = ∏ u ∈ U \ T, ((-1 : ℂ) * u) by simp]
          rw [Finset.prod_mul_distrib, Finset.prod_const, ← hcard]
        have hz : (∏ u ∈ T, z) = z ^ T.card := by simp
        rw [hneg, hz]
        dsimp only [c]
        ring
  have hlin : E (fun z => ∑ T ∈ U.powerset, c T * z^(T.card))
      = ∑ T ∈ U.powerset, c T * E (fun z => z^(T.card)) := by
    dsimp only [E]
    have hA : (∑ x ∈ A, f x * (∑ T ∈ U.powerset, c T * x ^ T.card))
        = ∑ T ∈ U.powerset, ∑ x ∈ A, f x * (c T * x ^ T.card) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
    have hB : (∑ y ∈ B, g y * (∑ T ∈ U.powerset, c T * y ^ T.card))
        = ∑ T ∈ U.powerset, ∑ y ∈ B, g y * (c T * y ^ T.card) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
    rw [hA, hB, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro T hT
    have hx : (∑ x ∈ A, f x * (c T * x ^ T.card)) = c T * ∑ x ∈ A, f x * x ^ T.card := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      ring
    have hy : (∑ y ∈ B, g y * (c T * y ^ T.card)) = c T * ∑ y ∈ B, g y * y ^ T.card := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y hy
      ring
    rw [hx, hy, mul_sub]
  have hEp : E (fun z => ∏ u ∈ U, (z - u))
      = ∑ T ∈ U.powerset, c T * E (fun z => z^(T.card)) := by
    have hp : (fun z : ℂ => ∏ u ∈ U, (z - u)) = fun z => ∑ T ∈ U.powerset, c T * z^(T.card) := by
      funext z
      exact hexp z
    rw [hp]
    exact hlin
  have hterm : ∀ T ∈ U.powerset, ‖c T * E (fun z => z ^ T.card)‖ ≤ ε := by
    intro T hT
    have hTU : T ⊆ U := Finset.mem_powerset.mp hT
    have hTcard : T.card ≤ U.card := Finset.card_le_card hTU
    have hEc : ‖E (fun z => z ^ T.card)‖ ≤ ε := hE' T.card hTcard
    have hc : ‖c T‖ ≤ 1 := by
      dsimp only [c]
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_prod]
      exact Finset.prod_le_one₀ (fun u hu => norm_nonneg u)
        (fun u hu => hU u (Finset.mem_sdiff.mp hu).1)
    calc
      ‖c T * E (fun z => z ^ T.card)‖ = ‖c T‖ * ‖E (fun z => z ^ T.card)‖ := norm_mul _ _
      _ ≤ 1 * ε := mul_le_mul hc hEc (norm_nonneg _) zero_le_one
      _ = ε := one_mul ε
  calc
    ‖E (fun z => ∏ u ∈ U, (z - u))‖
        = ‖∑ T ∈ U.powerset, c T * E (fun z => z ^ T.card)‖ := by rw [hEp]
    _ ≤ ∑ T ∈ U.powerset, ‖c T * E (fun z => z ^ T.card)‖ := norm_sum_le _ _
    _ ≤ ∑ T ∈ U.powerset, ε := Finset.sum_le_sum hterm
    _ = ε * 2 ^ U.card := by
          rw [Finset.sum_const, Finset.card_powerset]
          simp only [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
          ring
