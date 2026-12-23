import Mathlib
import Conjectures.Goldbach.DswCubic
import Conjectures.Goldbach.DswLarge
import Conjectures.Goldbach.DswSpecial
-- SPDX-License-Identifier: Apache-2.0

-- Combine the verified characteristic-three, large-field, and order-625 estimates.
-- DswLargeLocal.count_coordinates transports the common bound to coefficient vectors.
theorem Conjectures.TwinPrimes.FqsawinLargeQUniformEZero : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F],
      Odd (Fintype.card F) → (1087 ≤ Fintype.card F ∨ Fintype.card F = 625) →
      let q : ℝ := (Fintype.card F : ℝ)
      let sing := fun h : Polynomial F => ∏' π : {P : Polynomial F // P.Monic ∧ Irreducible P},
        if π.val ∣ h then (1 - (q ^ π.val.natDegree)⁻¹)⁻¹
        else 1 - ((q ^ π.val.natDegree) - 1)⁻¹ ^ 2
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        let mkM : (Fin n → F) → Polynomial F := fun f =>
          Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (f i) * Polynomial.X ^ (i : ℕ)
        ∀ (slope : Fˣ) (h : Polynomial F),
          h ≠ 0 → h - Polynomial.C (1 - (slope : F)) * Polynomial.X ^ n ∈ Polynomial.degreeLT F n →
          let cnt : ℕ := ((Finset.univ : Finset (Fin n → F)).filter
            (fun f => Irreducible (mkM f) ∧ Irreducible (Polynomial.C (slope : F) * mkM f + h))).card
          |(n : ℝ) ^ 2 * (cnt : ℝ) / (q ^ n * sing h) - 1| ≤ ε) := by
  classical
  intro F _ _ ho hq q sing ε hε
  let S := fun h : Polynomial F => ∏' P : {P : Polynomial F // P.Monic ∧ Irreducible P},
    let x : ℝ := q ^ P.val.natDegree
    if P.val ∣ h then (1 - 1 / x)⁻¹ else 1 - 1 / (x - 1)^2
  let prime := fun (n : ℕ) (P : Polynomial F) => P.Monic ∧ P.natDegree = n ∧ Irreducible P
  let count := fun (n : ℕ) (a : F) (h : Polynomial F) =>
    Set.ncard {P : Polynomial F | prime n P ∧ prime n (Polynomial.C a * P + h)}
  have bound : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ a : F, a ≠ 0 → ∀ h : Polynomial F, h ≠ 0 →
      (h - Polynomial.C (1 - a) * Polynomial.X ^ n).natDegree < n →
      |(n : ℝ)^2 * (count n a h : ℝ) / (q^n * S h) - 1| ≤ 0 + ε := by
    rcases hq with large | special
    · by_cases h3 : ringChar F = 3
      · exact Conjectures.Goldbach.DswCubic F h3 ε hε
      have hp := CharP.char_is_prime F (ringChar F)
      have h2 : ringChar F ≠ 2 := by
        have hd : ringChar F ∣ Fintype.card F := by
          have e : addOrderOf (1 : F) = ringChar F :=
            CharP.eq F (CharP.addOrderOf_one F) inferInstance
          rw [← e]
          exact addOrderOf_dvd_card
        intro hc
        rw [hc] at hd
        obtain ⟨u, hu⟩ := ho
        omega
      have h4 : ringChar F ≠ 4 := by
        intro hc
        rw [hc] at hp
        exact (by decide : ¬Nat.Prime 4) hp
      have hmin := hp.two_le
      exact Conjectures.Goldbach.DswLarge F ⟨by omega, large⟩ ε hε
    · exact Conjectures.Goldbach.DswSpecial F special ε hε
  obtain ⟨N, hN⟩ := bound
  refine ⟨max N 1, ?_⟩
  intro n hn mkM slope h hh hadm cnt
  have hdeg : (h - Polynomial.C (1 - (slope : F)) * Polynomial.X ^ n).natDegree < n := by
    rw [Polynomial.mem_degreeLT] at hadm
    by_cases h0 : h - Polynomial.C (1 - (slope : F)) * Polynomial.X ^ n = 0
    · rw [h0, Polynomial.natDegree_zero]
      omega
    · exact (Polynomial.natDegree_lt_iff_degree_lt h0).mpr hadm
  have hbound := hN n (le_trans (le_max_left _ _) hn) slope slope.ne_zero h hh hdeg
  have hc : count n slope h = cnt :=
    DswLargeLocal.count_coordinates n (slope : F) h hadm
  have hs : S h = sing h := by
    apply tprod_congr
    intro P
    simp only [one_div, inv_pow]
  rw [hc, hs, zero_add] at hbound
  exact hbound
