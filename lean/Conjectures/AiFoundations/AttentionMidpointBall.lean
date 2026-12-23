import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem Conjectures.AiFoundations.AttentionMidpointBall : (
by
  classical
  exact
    ∀ n d : ℕ, 2 ≤ n → 0 < d →
    ∀ Q K : Fin n → Fin d → ℝ, ∀ g : ℝ,
    let D := fun x y : Fin d → ℝ => ∑ l, x l * y l
    (∀ i, D (Q i) (Q i) = 1) → (∀ i, D (K i) (K i) = 1) →
    (∀ i j, i ≠ j → g ≤ D (Q i) (K i) - D (Q i) (K j)) →
    ∀ i, (∑ l, ((Q i l + K i l)/2)^2) = 1 - (∑ l, (Q i l - K i l)^2)/4) := by
  intro n d hn hd Q K g D hQ hK hgap i
  have hQ' : ∑ l, (Q i l) ^ 2 = 1 := by simpa [sq] using hQ i
  have hK' : ∑ l, (K i l) ^ 2 = 1 := by simpa [sq] using hK i
  have hdiv : ∀ (c : ℝ) (f : Fin d → ℝ), (∑ l, f l / c) = (∑ l, f l) / c := by
    intro c f
    simp only [div_eq_mul_inv]
    rw [Finset.sum_mul]
  have hq4 : ∑ l, (Q i l) ^ 2 / 4 = 1 / 4 := by rw [hdiv, hQ']
  have hk4 : ∑ l, (K i l) ^ 2 / 4 = 1 / 4 := by rw [hdiv, hK']
  have hmix : ∑ l, Q i l * K i l / 2 = (∑ l, Q i l * K i l) / 2 := by rw [hdiv]
  have hL : ∑ l, ((Q i l + K i l) / 2) ^ 2 = 1 / 2 + (∑ l, Q i l * K i l) / 2 := by
    have hpt : ∀ l, ((Q i l + K i l) / 2) ^ 2
        = (Q i l) ^ 2 / 4 + (K i l) ^ 2 / 4 + Q i l * K i l / 2 := by
      intro l; ring
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hq4, hk4, hmix]
    ring
  have hR : 1 - (∑ l, (Q i l - K i l) ^ 2) / 4 = 1 / 2 + (∑ l, Q i l * K i l) / 2 := by
    rw [← hdiv 4 (fun l => (Q i l - K i l) ^ 2)]
    have hpt : ∀ l, (Q i l - K i l) ^ 2 / 4
        = (Q i l) ^ 2 / 4 + (K i l) ^ 2 / 4 - Q i l * K i l / 2 := by
      intro l; ring
    simp_rw [hpt]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hq4, hk4, hmix]
    ring
  rw [hL, hR]
