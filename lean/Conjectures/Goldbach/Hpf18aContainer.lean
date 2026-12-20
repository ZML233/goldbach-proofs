import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic

open scoped BigOperators

theorem Conjectures.Goldbach.Hpf18aContainer : (by
  classical
  exact
    ∀ A B E U : Finset ℤ, B ⊆ U → (∀ e ∈ E, ∀ a ∈ A, e-a ∈ U) →
    let r := fun d : ℤ => ((A ×ˢ A).filter (fun z => z.1 - z.2 = d)).card
    let h := ((E ×ˢ A).filter (fun z => z.1-z.2 ∈ B)).card
    (E.card*A.card-h)^2 ≤ (U.card-B.card)*(∑ e ∈ E, ∑ f ∈ E, r (e-f))) := by
  classical
  intro A B E U hBU hEA
  dsimp only
  set P : Finset (ℤ × ℤ) := E ×ˢ A with hP
  set Q : Finset (ℤ × ℤ) := A ×ˢ A with hQ
  set δ : ℤ × ℤ → ℤ := fun z => z.1 - z.2 with hδ
  set r : ℤ → ℕ := fun d => (Q.filter (fun z => δ z = d)).card with hr
  set h : ℕ := (P.filter (fun z => δ z ∈ B)).card with hh
  set g : ℤ → ℕ := fun d => (P.filter (fun z => δ z = d)).card with hg
  set C : Finset ℤ := U \ B with hC
  change (E.card * A.card - h)^2 ≤ (U.card - B.card) * ∑ e ∈ E, ∑ f ∈ E, r (e - f)
  have hPcard : P.card = E.card * A.card := by
    rw [hP, Finset.card_product]
  have hδU : ∀ z ∈ P, δ z ∈ U := by
    intro z hz
    have hz' : z.1 ∈ E ∧ z.2 ∈ A := by
      simpa [hP] using hz
    simpa [hδ] using hEA z.1 hz'.1 z.2 hz'.2
  have hpart : h + (P.filter (fun z => δ z ∈ C)).card = P.card := by
    have hnot : P.filter (fun z => ¬ δ z ∈ B) = P.filter (fun z => δ z ∈ C) := by
      ext z
      simp only [Finset.mem_filter, hC, Finset.mem_sdiff]
      constructor
      · rintro ⟨hz, hnb⟩
        exact ⟨hz, hδU z hz, hnb⟩
      · rintro ⟨hz, _, hnb⟩
        exact ⟨hz, hnb⟩
    rw [← hnot]
    exact Finset.card_filter_add_card_filter_not (s := P) (p := fun z => δ z ∈ B)
  have hcount : E.card * A.card - h = (P.filter (fun z => δ z ∈ C)).card := by
    rw [← hPcard, ← hpart]
    omega
  have hCcard : C.card = U.card - B.card := by
    rw [hC, Finset.card_sdiff_of_subset hBU]
  rw [hcount, ← hCcard]
  have hsum_gC : ∑ d ∈ C, g d = (P.filter (fun z => δ z ∈ C)).card := by
    simpa [hg] using Finset.sum_card_fiberwise_eq_card_filter P C δ
  have hg_eq : ∀ d : ℤ, g d = ∑ z ∈ P, if δ z = d then 1 else 0 := by
    intro d
    simpa [hg] using Finset.card_filter (fun z : ℤ × ℤ => δ z = d) P
  have hterm : ∀ z w : ℤ × ℤ, z ∈ P → w ∈ P →
      ∑ d ∈ U, (if δ z = d then (1 : ℕ) else 0) * (if δ w = d then 1 else 0)
        = if δ z = δ w then (1 : ℕ) else 0 := by
    intro z w hz hw
    by_cases heq : δ z = δ w
    · have hmem : δ z ∈ U := hδU z hz
      rw [if_pos heq]
      rw [Finset.sum_eq_single (δ z)]
      · simp [heq]
      · intro b hb hbne
        have hnb : ¬ δ z = b := fun h => hbne h.symm
        simp [hnb]
      · intro hnot
        exact absurd hmem hnot
    · have hzero : ∀ d ∈ U, (if δ z = d then (1 : ℕ) else 0) * (if δ w = d then 1 else 0) = 0 := by
        intro d hd
        by_cases h1 : δ z = d
        · have h2 : ¬ δ w = d := by
            intro h2
            exact heq (h1.trans h2.symm)
          simp [h1, h2]
        · simp [h1]
      rw [Finset.sum_eq_zero hzero, if_neg heq]
  have hEnergy : ∑ d ∈ U, (g d) ^ 2 = ∑ e ∈ E, ∑ f ∈ E, r (e - f) := by
    have h1 : ∑ d ∈ U, (g d) ^ 2 = ∑ d ∈ U, ∑ z ∈ P, ∑ w ∈ P,
        (if δ z = d then (1 : ℕ) else 0) * (if δ w = d then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [pow_two, hg_eq d, Finset.sum_mul_sum]
    rw [h1]
    have h2 : ∑ d ∈ U, ∑ z ∈ P, ∑ w ∈ P,
        (if δ z = d then (1 : ℕ) else 0) * (if δ w = d then 1 else 0)
        = ∑ z ∈ P, ∑ w ∈ P, ∑ d ∈ U,
        (if δ z = d then (1 : ℕ) else 0) * (if δ w = d then 1 else 0) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro z hz
      rw [Finset.sum_comm]
    rw [h2]
    have h3 : ∑ z ∈ P, ∑ w ∈ P, ∑ d ∈ U,
        (if δ z = d then (1 : ℕ) else 0) * (if δ w = d then 1 else 0)
        = ∑ z ∈ P, ∑ w ∈ P, if δ z = δ w then (1 : ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro z hz
      apply Finset.sum_congr rfl
      intro w hw
      exact hterm z w hz hw
    rw [h3]
    have hstep1 : ∑ z ∈ P, ∑ w ∈ P, (if δ z = δ w then (1 : ℕ) else 0)
        = ∑ e ∈ E, ∑ a ∈ A, ∑ f ∈ E, ∑ b ∈ A,
            (if e - a = f - b then (1 : ℕ) else 0) := by
      simp only [hP, hδ, Finset.sum_product]
    rw [hstep1]
    have hstep2 : ∑ e ∈ E, ∑ a ∈ A, ∑ f ∈ E, ∑ b ∈ A,
        (if e - a = f - b then (1 : ℕ) else 0)
        = ∑ e ∈ E, ∑ f ∈ E, ∑ a ∈ A, ∑ b ∈ A,
            (if a - b = e - f then (1 : ℕ) else 0) := by
      apply Finset.sum_congr rfl
      intro e he
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro f hf
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro b hb
      have hiff : (e - a = f - b) ↔ (a - b = e - f) := by omega
      simp [hiff]
    rw [hstep2]
    apply Finset.sum_congr rfl
    intro e he
    apply Finset.sum_congr rfl
    intro f hf
    symm
    rw [hr, hQ]
    dsimp only
    rw [Finset.card_filter, Finset.sum_product]
  have hsub : C ⊆ U := by
    intro x hx
    exact (Finset.mem_sdiff.1 hx).1
  have hle : ∑ d ∈ C, (g d) ^ 2 ≤ ∑ d ∈ U, (g d) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x hx hxU; exact Nat.zero_le _)
  calc
    (P.filter (fun z => δ z ∈ C)).card ^ 2
        = (∑ d ∈ C, g d) ^ 2 := by rw [hsum_gC]
    _ ≤ C.card * ∑ d ∈ C, (g d) ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ C.card * ∑ d ∈ U, (g d) ^ 2 := by exact Nat.mul_le_mul_left _ hle
    _ = C.card * ∑ e ∈ E, ∑ f ∈ E, r (e - f) := by rw [hEnergy]
