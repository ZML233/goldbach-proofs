import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

private lemma sq_sum_le_card_mul_sum_sq_int (s : Finset ℤ) (f : ℤ → ℤ) :
    (∑ x ∈ s, f x) ^ 2 ≤ (s.card : ℤ) * ∑ x ∈ s, (f x) ^ 2 := by
  have h0 : (0 : ℤ) ≤ ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => sq_nonneg _
  have h1 : ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 =
      2 * ((s.card : ℤ) * ∑ x ∈ s, (f x) ^ 2 - (∑ x ∈ s, f x) ^ 2) := by
    have hexp : ∀ x y : ℤ, (f x - f y) ^ 2 = (f x) ^ 2 - 2 * (f x * f y) + (f y) ^ 2 :=
      fun x y => by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  linarith

theorem Conjectures.Goldbach.Hpz37sCenter : (by
  classical
  exact
    ∀ (H D : Finset ℤ) (w : ℤ → ℕ), D ⊆ H →
      let a : ℤ := D.card
      let b : ℤ := (H \ D).card
      let n : ℤ := H.card
      let M := ∑ x ∈ H, (w x : ℤ)
      let E := ∑ x ∈ H, (w x : ℤ)^2
      let R := ∑ x ∈ H \ D, (w x : ℤ)
      (n*R-b*M)^2 ≤ a*b*(n*E-M^2)) := by
  classical
  intro H D w hD a b n M E R
  set S_D : ℤ := ∑ x ∈ D, (w x : ℤ)
  set E_D : ℤ := ∑ x ∈ D, (w x : ℤ) ^ 2
  set E_R : ℤ := ∑ x ∈ H \ D, (w x : ℤ) ^ 2
  have hn : n = a + b := by
    have hcard : (H \ D).card + D.card = H.card := Finset.card_sdiff_add_card_eq_card hD
    change (H.card : ℤ) = (D.card : ℤ) + ((H \ D).card : ℤ)
    omega
  have hM : M = S_D + R := by
    have hs := Finset.sum_sdiff (f := fun x => (w x : ℤ)) hD
    change ∑ x ∈ H, (w x : ℤ) = S_D + R
    linarith
  have hE : E = E_D + E_R := by
    have hs := Finset.sum_sdiff (f := fun x => (w x : ℤ) ^ 2) hD
    change ∑ x ∈ H, (w x : ℤ) ^ 2 = E_D + E_R
    linarith
  have ha : 0 ≤ a := Nat.cast_nonneg _
  have hb : 0 ≤ b := Nat.cast_nonneg _
  have hcsD : S_D ^ 2 ≤ a * E_D := sq_sum_le_card_mul_sum_sq_int D (fun x => (w x : ℤ))
  have hcsR : R ^ 2 ≤ b * E_R := sq_sum_le_card_mul_sum_sq_int (H \ D) (fun x => (w x : ℤ))
  have h1 : 0 ≤ b * (a + b) * (a * E_D - S_D ^ 2) :=
    mul_nonneg (mul_nonneg hb (by linarith)) (by linarith)
  have h2 : 0 ≤ a * (a + b) * (b * E_R - R ^ 2) :=
    mul_nonneg (mul_nonneg ha (by linarith)) (by linarith)
  have hid : a * b * (n * E - M ^ 2) - (n * R - b * M) ^ 2 =
      b * (a + b) * (a * E_D - S_D ^ 2) + a * (a + b) * (b * E_R - R ^ 2) := by
    rw [hn, hM, hE]
    ring
  linarith
