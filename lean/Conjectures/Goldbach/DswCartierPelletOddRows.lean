import Mathlib
import Conjectures.Goldbach.DswCartierPelletOddRows.Wrapper

theorem Conjectures.Goldbach.DswCartierPelletOddRows : (by
  classical
  exact ∀ (K : Type) [Field K] [Fintype K] (p : ℕ) [CharP K p], 5 ≤ p →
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
    ∀ δ : ℝ, 0 < δ → ∀ L : ℕ, 1 ≤ L → ∃ B : ℝ, 0 < B ∧ ∃ k : ℝ, 0 < k ∧
    ∀ κ : ℝ, 0 < κ → κ < k → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    let y := ⌊κ * n⌋₊
    ∀ (a : K), a ≠ 0 → ∀ h : Polynomial K, h ≠ 0 →
    h - Polynomial.C (1 - a) * Polynomial.X ^ n ∈ V n →
    ∀ u v : ℕ, u ≤ v → 2 * v ≤ n → n ≤ (v - u) ^ 2 →
    let m := n - u - v
    (((p : ℝ) - 1) * (v - u : ℕ) + δ * n ≤ (m : ℝ) ∨
      4 * (v : ℝ) + δ * n ≤ (n : ℝ) + u) →
    ∀ R : Finset (Polynomial K × Polynomial K),
    (∀ r ∈ R, r.1 ∈ M v ∧ r.2 ∈ M u ∧ rough y (r.1 * r.2) ∧ IsCoprime (r.1 * r.2) h) →
    ∀ A₀ C₀ : Polynomial K × Polynomial K → Polynomial K,
    (∀ r ∈ R, A₀ r ∈ M (n - v) ∧ C₀ r ∈ M (n - u) ∧
      r.2 * C₀ r = Polynomial.C a * r.1 * A₀ r + h) →
    ∀ b : Polynomial K → Polynomial K → ℂ, (∀ A J, ‖b A J‖ ≤ 1) →
    ∀ χ : Polynomial K × Polynomial K → Polynomial K → ℂ,
    (∀ r ∈ R, (∀ x ∈ V m, ‖χ r x‖ = 1) ∧
      ∀ x ∈ V m, ∀ z ∈ V m, χ r (x + z) = χ r x * χ r z) →
    (∑ r ∈ R, ‖∑ x ∈ V m,
      let A := A₀ r + r.2 * x
      let C := C₀ r + Polynomial.C a * r.1 * x
      if rough y (A * C) then b A r.2 * mu C * χ r x else 0‖) / q ^ n ≤
      B * κ ^ L * R.card * density y h / q ^ (u + v) +
      Real.rpow q (-(c * Real.rpow (n : ℝ) (1 / 10 : ℝ)))) := by
  classical
  exact DswCartierPellet.dsw_cartier_pellet_odd_rows_proof
