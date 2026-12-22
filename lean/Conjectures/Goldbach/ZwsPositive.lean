import Mathlib
import Conjectures.Goldbach.ZwsAllSpectral

/- Consequence of Conjectures.Goldbach.ZwsAllSpectral (verified by sstmminer).
The lemma is an implication between the frozen statements; nothing else is used. -/
theorem ZzPair.ZwsPositive_of_ZwsAllSpectral (h1 : (by
  classical
  exact
    let P := fun m : ℕ => Nat.Prime m ∨ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ m = q*r
    let I := fun N : ℕ => (Finset.range N).filter (fun m : ℕ => N ≤ 4*m ∧ 4*m ≤ 3*N ∧ m.Coprime N)
    let J := fun m : ℕ => if P m then (1 : ℝ) else 0
    let D := fun m : ℕ => if m.Prime then (1 : ℝ) else 0
    ∀ (N : ℕ) [NeZero N], 8 ≤ N → Even N →
    let W := fun (J : ℕ → ℝ) (χ : DirichletCharacter ℂ N) =>
      ∑ m ∈ I N, (J m : ℂ) * star (χ m)
    0 < (∑ χ : DirichletCharacter ℂ N, χ (-1)*W J χ*star (W D χ)).re)) :
    (by
  classical
  exact
    let P := fun m : ℕ => Nat.Prime m ∨ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ m = q*r
    let I := fun N : ℕ => (Finset.range N).filter (fun m : ℕ => N ≤ 4*m ∧ 4*m ≤ 3*N ∧ m.Coprime N)
    let J := fun m : ℕ => if P m then (1 : ℝ) else 0
    let D := fun m : ℕ => if m.Prime then (1 : ℝ) else 0
    ∀ (N : ℕ) [NeZero N], 100000 < N → Even N →
    let W := fun (J : ℕ → ℝ) (χ : DirichletCharacter ℂ N) =>
      ∑ m ∈ I N, (J m : ℂ) * star (χ m)
    0 < (∑ χ : DirichletCharacter ℂ N, χ (-1)*W J χ*star (W D χ)).re) := by
  intro P I J D N _ hN he
  exact h1 N (by omega) he

theorem Conjectures.Goldbach.ZwsPositive : (by
  classical
  exact
    let P := fun m : ℕ => Nat.Prime m ∨ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ m = q*r
    let I := fun N : ℕ => (Finset.range N).filter (fun m : ℕ => N ≤ 4*m ∧ 4*m ≤ 3*N ∧ m.Coprime N)
    let J := fun m : ℕ => if P m then (1 : ℝ) else 0
    let D := fun m : ℕ => if m.Prime then (1 : ℝ) else 0
    ∀ (N : ℕ) [NeZero N], 100000 < N → Even N →
    let W := fun (J : ℕ → ℝ) (χ : DirichletCharacter ℂ N) =>
      ∑ m ∈ I N, (J m : ℂ) * star (χ m)
    0 < (∑ χ : DirichletCharacter ℂ N, χ (-1)*W J χ*star (W D χ)).re) := by
  exact ZzPair.ZwsPositive_of_ZwsAllSpectral Conjectures.Goldbach.ZwsAllSpectral
