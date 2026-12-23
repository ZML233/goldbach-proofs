import Conjectures.Goldbach.DswCubic
import Conjectures.Goldbach.DswAllOdd.RelaySpecial
import Conjectures.Goldbach.DswAllOdd.RelayLarge
import Conjectures.Goldbach.DswFive
import Conjectures.Goldbach.DswSeven
import Conjectures.Goldbach.DswResidual
import Mathlib
-- SPDX-License-Identifier: Apache-2.0

-- Split by the characteristic and the size of the coefficient field.
-- A common tolerance below one ensures positivity of both count and product.
theorem Conjectures.Goldbach.DswAllOdd : (by
  classical
  exact ∀ (K : Type) [Field K] [Fintype K],
    let q := Fintype.card K
    let S := fun h : Polynomial K => ∏' P : {P : Polynomial K // P.Monic ∧ Irreducible P},
      let x : ℝ := (q : ℝ) ^ P.val.natDegree
      if P.val ∣ h then (1 - 1 / x)⁻¹ else 1 - 1 / (x - 1)^2
    let prime := fun (n : ℕ) (P : Polynomial K) => P.Monic ∧ P.natDegree = n ∧ Irreducible P
    let count := fun (n : ℕ) (a : K) (h : Polynomial K) =>
      Set.ncard {P : Polynomial K | prime n P ∧ prime n (Polynomial.C a * P + h)}
    Odd q →
    let b : ℝ := if ringChar K = 3 ∨ q = 625 ∨ 1087 ≤ q then 0 else
      if ringChar K = 5 then 206 / 1000000 else if ringChar K = 7 then 543 / 1000000 else 389 / 100000
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ a : K, a ≠ 0 → ∀ h : Polynomial K, h ≠ 0 →
      (h - Polynomial.C (1 - a) * Polynomial.X ^ n).natDegree < n →
      0 < count n a h ∧ 0 < S h ∧
      |(n : ℝ)^2 * (count n a h : ℝ) / ((q : ℝ)^n * S h) - 1| ≤ b + ε) := by
  classical
  intro K _ _ q S prime count ho b ε hε
  let δ := min ε (1/2)
  have hδ : 0 < δ := lt_min hε (by norm_num)
  obtain ⟨e,hp,he⟩ := FiniteField.card K (ringChar K)
  have hc : ringChar K = 3 ∨ ringChar K = 5 ∨ ringChar K = 7 ∨ 11 ≤ ringChar K := by
    have h2 : ringChar K ≠ 2 := by
      have hd : ringChar K ∣ q := by
        rw [show q = ringChar K ^ (e : ℕ) from he]
        exact dvd_pow_self _ e.2.ne'
      intro h
      rw [h] at hd
      obtain ⟨i,hi⟩ := ho
      omega
    by_cases hl : 11 ≤ ringChar K
    · exact .inr (.inr (.inr hl))
    have hs : ∀ i : Fin 11, i.val.Prime → i.val ≠ 2 →
        i.val = 3 ∨ i.val = 5 ∨ i.val = 7 := by decide
    exact (hs ⟨ringChar K, by omega⟩ hp h2).imp_right (Or.imp_right Or.inl)
  have main : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ a : K, a ≠ 0 → ∀ h : Polynomial K, h ≠ 0 →
      (h - Polynomial.C (1 - a) * Polynomial.X ^ n).natDegree < n →
      |(n : ℝ)^2 * (count n a h : ℝ) / ((q : ℝ)^n * S h) - 1| ≤ b + δ := by
    by_cases hx : ringChar K = 3 ∨ q = 625 ∨ 1087 ≤ q
    · rw [show b = 0 from ite_eq_left hx]
      rcases hx with h | h | h
      · exact Conjectures.Goldbach.DswCubic K h δ hδ
      · exact Conjectures.Goldbach.DswAllOdd.RelaySpecial K h δ hδ
      · by_cases h3 : ringChar K = 3
        · exact Conjectures.Goldbach.DswCubic K h3 δ hδ
        exact Conjectures.Goldbach.DswAllOdd.RelayLarge K ⟨by omega, h⟩ δ hδ
    · push Not at hx
      rcases hc with h | h | h | h
      · exact (hx.1 h).elim
      · have hq : q < 625 := by
          have e5 : q = 5 ^ (e : ℕ) := by rw [← h]; exact he
          by_cases ht : (e : ℕ) ≤ 4
          · have hv := Nat.pow_le_pow_right (by decide : 0 < 5) ht
            omega
          have hv := Nat.pow_le_pow_right (by decide : 0 < 5) (show 5 ≤ (e : ℕ) by omega)
          omega
        have hb : b = 206 / 1000000 := by simp only [b, h, hx.2.1, not_le.mpr hx.2.2]; norm_num
        rw [hb]
        exact Conjectures.Goldbach.DswFive K ⟨h,hq⟩ δ hδ
      · have hb : b = 543 / 1000000 := by simp only [b, h, hx.2.1, not_le.mpr hx.2.2]; norm_num
        rw [hb]
        exact Conjectures.Goldbach.DswSeven K ⟨h,hx.2.2⟩ δ hδ
      · have hb : b = 389 / 100000 := by
          dsimp only [b]
          split_ifs <;> first | rfl | omega
        rw [hb]
        exact Conjectures.Goldbach.DswResidual K ⟨h,hx.2.2⟩ δ hδ
  obtain ⟨N,hN⟩ := main
  refine ⟨N, fun n hn a ha h hh hd => ?_⟩
  have hv := hN n hn a ha h hh hd
  have hb : b < 1/2 := by dsimp only [b]; split_ifs <;> norm_num
  have pos : 0 < (n : ℝ)^2 * (count n a h : ℝ) / ((q : ℝ)^n * S h) := by
    have hl := (abs_le.mp hv).1
    have hsmall : δ ≤ 1/2 := min_le_right _ _
    linarith
  have nn : 0 ≤ (n : ℝ)^2 * (count n a h : ℝ) := by positivity
  obtain ⟨hn',hs⟩ := (div_pos_iff.mp pos).resolve_right (fun u => (not_lt_of_ge nn) u.1)
  have hcnt := pos_of_mul_pos_right hn' (sq_nonneg _)
  exact ⟨by exact_mod_cast hcnt, pos_of_mul_pos_right hs (by positivity),
    hv.trans (add_le_add_right (min_le_left _ _) _)⟩
