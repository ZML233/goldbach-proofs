import Mathlib
import Conjectures.Goldbach.DswRoughEmptyMarkTwist.Main

theorem Conjectures.Goldbach.DswRoughEmptyMarkTwist : (by
  classical
  exact ∀ (K : Type) [Field K] [Fintype K] (p : ℕ) [CharP K p], 3 ≤ p →
    let q : ℝ := Fintype.card K
    let V := fun d : ℕ => (Finset.univ : Finset (Fin d → K)).image
      (fun a => ∑ i : Fin d, Polynomial.C (a i) * (Polynomial.X : Polynomial K) ^ i.val)
    let M := fun d : ℕ => (V d).image (fun x => (Polynomial.X : Polynomial K) ^ d + x)
    let upto := fun d : ℕ => (Finset.range (d + 1)).biUnion M
    let rough := fun (y : ℕ) (F : Polynomial K) => Squarefree F ∧
      ∀ P ∈ upto y, Irreducible P → ¬ P ∣ F
    let mu := fun F : Polynomial K => (-1 : ℂ) ^ (UniqueFactorizationMonoid.normalizedFactors F).card
    let density := fun (y : ℕ) (h : Polynomial K) =>
      ∏ P ∈ (upto y).filter Irreducible, (1 - (if P ∣ h then 1 else 2 : ℝ) / q ^ P.natDegree)
    ∀ L : ℕ, 1 ≤ L → ∃ B : ℝ, 0 < B ∧ ∃ k : ℝ, 0 < k ∧
    ∀ κ : ℝ, 0 < κ → κ < k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    let y := ⌊κ * n⌋₊
    ∀ (a : K), a ≠ 0 → ∀ h : Polynomial K, h ≠ 0 →
    h - Polynomial.C (1 - a) * Polynomial.X ^ n ∈ V n →
    ∀ χ : Polynomial K → ℂ, (∀ x ∈ V n, ‖χ x‖ = 1) →
    (∀ x ∈ V n, ∀ z ∈ V n, χ (x + z) = χ x * χ z) →
    ‖∑ x ∈ V n,
      let F := Polynomial.X ^ n + x
      let G := Polynomial.C a * F + h
      if rough y (F * G) then mu F * mu G * χ x else 0‖ ≤
      B * κ ^ L * q ^ n * density y h) := by
  classical
  exact DswRoughEmpty.dsw_rough_empty_mark_twist_proof
