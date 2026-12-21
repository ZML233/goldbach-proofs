import Mathlib

theorem Conjectures.TwinPrimes.OddspecFixedLevelTail : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F] (ψ : AddChar F ℂ),
      Odd (Fintype.card F) → ψ ≠ 1 →
      let q : ℝ := (Fintype.card F : ℝ)
      let mkV : ∀ k : ℕ, (Fin k → F) → Polynomial F := fun k c =>
        ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
      let mkM : ∀ k : ℕ, (Fin k → F) → Polynomial F := fun k c =>
        Polynomial.X ^ k + mkV k c
      let resChar : Polynomial F → Polynomial F → ℂ := fun c A =>
        ψ ((A %ₘ c).coeff (c.natDegree - 1))
      let modInv : Polynomial F → Polynomial F → Polynomial F := fun x c =>
        if h : IsCoprime x c then h.choose else 0
      let Kl : Polynomial F → Polynomial F → Polynomial F → ℂ := fun c a b =>
        ∑ x ∈ (Finset.univ : Finset (Fin c.natDegree → F)).filter
          (fun x => IsCoprime (mkV c.natDegree x) c),
          resChar c (a * mkV c.natDegree x + b * modInv (mkV c.natDegree x) c)
(∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ (Q a b : Polynomial F) (d : ℕ), Q.Monic → Q.natDegree ≤ d → a ≠ 0 →
          a.natDegree + b.natDegree + 2 ≤ 2*d →
          ‖∑ c ∈ (Finset.univ : Finset (Fin d → F)).filter (fun c => Q ∣ mkM d c),
              Kl (mkM d c) a b / (q ^ d : ℂ)‖ ≤
            C * q ^ ((((a.natDegree+1-Q.natDegree : ℕ) : ℝ) +
              ((b.natDegree+1-Q.natDegree : ℕ) : ℝ))/2 + ε * (d : ℝ))) →
      (∀ Q₀ : Polynomial F, Q₀.Monic → 1 ≤ Q₀.natDegree →
      ∀ (a b : Polynomial F), a ≠ 0 → b ≠ 0 → IsCoprime Q₀ a →
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ (d : ℕ), Q₀.natDegree ≤ d →
          ‖∑ c ∈ (Finset.univ : Finset (Fin d → F)).filter (fun c => Q₀ ∣ mkM d c),
            Kl (mkM d c) a b / (q ^ d : ℂ)‖ ≤
          C * q ^ (ε * (d : ℝ)))) := by
  classical
  intro F _ _ ψ _ _ q mkV mkM resChar modInv Kl H Q hQ _ a b ha _ _ ε hε
  obtain ⟨C, hC, h⟩ := H ε hε
  have hq : 0 < q := by unfold q; positivity
  let A : ℝ := (((a.natDegree+1-Q.natDegree : ℕ) : ℝ) +
    ((b.natDegree+1-Q.natDegree : ℕ) : ℝ))/2
  let S (d : ℕ) : ℝ :=
    ‖∑ c ∈ (Finset.univ : Finset (Fin d → F)).filter (fun c => Q ∣ mkM d c),
      Kl (mkM d c) a b / (q ^ d : ℂ)‖
  let low := Finset.range (a.natDegree + b.natDegree + 2)
  let R (d : ℕ) : ℝ := S d / q ^ (ε * (d : ℝ))
  obtain ⟨M, hM⟩ := (low.finite_toSet.image R).bddAbove
  refine ⟨max (C * q ^ A) M, lt_of_lt_of_le (by positivity) (le_max_left _ _), ?_⟩
  intro d hd
  change S d ≤ _
  by_cases hbig : a.natDegree + b.natDegree + 2 ≤ 2*d
  · have hu : S d ≤ C * q ^ (A + ε * (d : ℝ)) := h Q a b d hQ hd ha hbig
    rw [Real.rpow_add hq, ← mul_assoc] at hu
    exact hu.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hd' : d ∈ low := Finset.mem_range.mpr (by omega)
  have hr : R d ≤ M := hM ⟨d, hd', rfl⟩
  exact (div_le_iff₀ (Real.rpow_pos_of_pos hq (ε * (d : ℝ)))).mp
    (hr.trans (le_max_right _ _))
