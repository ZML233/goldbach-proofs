import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Hpm18aSlackChargeAux

private lemma quad_min_of_bounds (wx k p z : ℤ) (hw : 0 ≤ wx)
    (hlo : wx * (2 * k - 1) ≤ p) (hhi : p ≤ wx * (2 * k + 1)) :
    wx * k ^ 2 - p * k ≤ wx * z ^ 2 - p * z := by
  have hdiff : (wx * z ^ 2 - p * z) - (wx * k ^ 2 - p * k) =
      (z - k) * (wx * (2 * k + (z - k)) - p) := by ring
  rcases lt_trichotomy z k with hlt | rfl | hgt
  · have h1 : z - k ≤ -1 := by omega
    have h2 : wx * (2 * k + (z - k)) - p ≤ 0 := by nlinarith
    nlinarith
  · exact le_rfl
  · have h1 : 1 ≤ z - k := by omega
    have h2 : 0 ≤ wx * (2 * k + (z - k)) - p := by nlinarith
    nlinarith

private lemma greedy_step_exists (X : Finset ℤ) (hX : X.Nonempty) (w : ℤ → ℕ) :
    ∀ s : ℕ, ∃ (g : ℤ → ℤ) (p : ℤ),
      (∑ x ∈ X, g x) = (s : ℤ) ∧
      ∀ x ∈ X, 0 ≤ g x ∧ (w x : ℤ) * (2 * g x - 1) ≤ p ∧ p ≤ (w x : ℤ) * (2 * g x + 1)
  | 0 => by
    refine ⟨fun _ => 0, 0, by simp, fun x _ => ?_⟩
    have hw : (0 : ℤ) ≤ (w x : ℤ) := Int.natCast_nonneg _
    refine ⟨le_rfl, ?_, ?_⟩ <;> nlinarith
  | s + 1 => by
    classical
    rcases greedy_step_exists X hX w s with ⟨g, p, hsum, hloc⟩
    rcases Finset.exists_min_image X (fun x => (w x : ℤ) * (2 * g x + 1)) hX with
      ⟨x₀, hx₀, hmin⟩
    let p' : ℤ := (w x₀ : ℤ) * (2 * g x₀ + 1)
    let g' : ℤ → ℤ := fun x => if x = x₀ then g x + 1 else g x
    refine ⟨g', p', ?_, ?_⟩
    · have hterm : ∀ x ∈ X, g' x = g x + if x = x₀ then 1 else 0 := by
        intro x _
        by_cases hx : x = x₀ <;> simp [g', hx]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp only [hx₀, ↓reduceIte, hsum, Nat.cast_add, Nat.cast_one]
    · intro x hx
      have hwx : (0 : ℤ) ≤ (w x : ℤ) := Int.natCast_nonneg _
      have hloc_x := hloc x hx
      have hloc_x₀ := hloc x₀ hx₀
      by_cases hxx₀ : x = x₀
      · subst hxx₀
        simp only [g', ↓reduceIte]
        refine ⟨by omega, ?_, ?_⟩
        · dsimp only [p']; nlinarith
        · dsimp only [p']; nlinarith
      · simp only [g', hxx₀, ↓reduceIte]
        refine ⟨hloc_x.1, ?_, hmin x hx⟩
        exact le_trans hloc_x.2.1 hloc_x₀.2.2

end Hpm18aSlackChargeAux

open Hpm18aSlackChargeAux in
theorem Conjectures.Goldbach.Hpm18aSlackCharge : (by
  classical
  exact
    ∀ (X : Finset ℤ) (w : ℤ → ℕ) (s : ℕ),
    let cost := fun f : ℤ → ℤ => ∑ x ∈ X, (w x : ℤ) * (f x)^2
    let ok := fun f : ℤ → ℤ => (∑ x ∈ X, f x) = (s : ℤ)
    (∃ f, ok f) → ∃ (g : ℤ → ℤ) (p : ℤ), ok g ∧
      (∀ x ∈ X, 0 ≤ g x ∧ ∀ z : ℤ,
        (w x : ℤ) * (g x)^2 - p * g x ≤ (w x : ℤ) * z^2 - p*z) ∧
      ∀ f, ok f → cost g ≤ cost f) := by
  classical
  intro X w s cost ok hfe
  by_cases hX : X.Nonempty
  · rcases greedy_step_exists X hX w s with ⟨g, p, hsum, hloc⟩
    have hlocal : ∀ x ∈ X, 0 ≤ g x ∧ ∀ z : ℤ,
        (w x : ℤ) * (g x) ^ 2 - p * g x ≤ (w x : ℤ) * z ^ 2 - p * z := by
      intro x hx
      rcases hloc x hx with ⟨hnn, hlo, hhi⟩
      exact ⟨hnn, fun z => quad_min_of_bounds (w x : ℤ) (g x) p z (Int.natCast_nonneg _) hlo hhi⟩
    refine ⟨g, p, hsum, hlocal, ?_⟩
    intro f hf
    have hsum_le : ∑ x ∈ X, ((w x : ℤ) * (g x) ^ 2 - p * g x) ≤
        ∑ x ∈ X, ((w x : ℤ) * (f x) ^ 2 - p * f x) :=
      Finset.sum_le_sum fun x hx => (hlocal x hx).2 (f x)
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_le
    change (∑ x ∈ X, (w x : ℤ) * (g x) ^ 2) ≤ ∑ x ∈ X, (w x : ℤ) * (f x) ^ 2
    have hgf : ∑ x ∈ X, g x = ∑ x ∈ X, f x := hsum.trans hf.symm
    rw [hgf] at hsum_le
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hX
    subst hX
    rcases hfe with ⟨f₀, hf₀⟩
    simp only [ok, Finset.sum_empty] at hf₀
    refine ⟨fun _ => 0, 0, ?_, fun _ hx => absurd hx (Finset.notMem_empty _), ?_⟩
    · simp only [ok, Finset.sum_empty, hf₀]
    · intro f _
      simp [cost]
