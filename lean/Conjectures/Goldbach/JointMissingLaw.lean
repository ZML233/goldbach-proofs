import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Prime.Basic

theorem Conjectures.Goldbach.JointMissingLaw : (by
  classical
  exact
    ∀ N : ℕ, 8 ≤ N → Even N →
    let W := (Finset.range N).filter (fun m => N ≤ 4*m ∧ 4*m ≤ 3*N ∧ (m*(N-m)).Coprime 6)
    let A := fun S : Finset ℕ => ((S.filter Nat.Prime).card : ℝ)
    let B := fun S : Finset ℕ => ((S.filter (fun m => (N-m).Prime)).card : ℝ)
    let H := fun S : Finset ℕ => ((S.filter (fun m => m.Prime ∧ (N-m).Prime)).card : ℝ)
    let E := fun S : Finset ℕ => A S * B S / (S.card:ℝ)
    let L := fun S : Finset ℕ => if H S < E S then E S - H S + H S * Real.log (H S / E S) else 0
    let T := fun q r : ℕ => W.filter (fun m => m % q = r)
    let M := fun q : ℕ => ∑ r ∈ Finset.range q, E (T q r)
    let D := fun q : ℕ => ∑ r ∈ Finset.range q, L (T q r)
    (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=N) → ∀ q : ℕ, D q = M q) := by
  intro N _ _ W A B H E L T M D hno q
  apply Finset.sum_congr rfl
  intro r _
  have hH : H (T q r) = 0 := by
    have hempty : (T q r).filter (fun m => m.Prime ∧ (N - m).Prime) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro m hm hpr
      have hmemW : m ∈ W := (Finset.mem_filter.mp hm).1
      have hlt : m < N := Finset.mem_range.mp (Finset.mem_filter.mp hmemW).1
      exact hno ⟨m, N - m, hpr.1, hpr.2, Nat.add_sub_cancel' hlt.le⟩
    simp [H, hempty]
  have hE : 0 ≤ E (T q r) :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  dsimp only [L]
  rw [hH]
  by_cases hlt : 0 < E (T q r)
  · simp [hlt]
  · simp [hlt, le_antisymm (le_of_not_gt hlt) hE]
