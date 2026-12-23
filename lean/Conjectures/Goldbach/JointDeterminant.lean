import Mathlib

theorem Conjectures.Goldbach.JointDeterminant : (by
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
    ∀ S ⊆ W,
    let a := H S
    let b := A S - a
    let c := B S - a
    let d := (S.card:ℝ) - a - b - c
    a*d-b*c = (S.card:ℝ)*(H S-E S)) := by
  classical
  intro N hN hEven
  dsimp only
  intro S hS
  by_cases hS0 : S = ∅
  · subst hS0
    simp
  · have hcard : (S.card : ℝ) ≠ 0 := by
      exact_mod_cast (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hS0))
    field_simp [hcard]
    ring
