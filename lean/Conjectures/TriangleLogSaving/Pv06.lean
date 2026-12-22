import Mathlib
import Conjectures.TriangleLogSaving.Pv06.NonsquarefreeL2
import Conjectures.TriangleLogSaving.Pv06.ZeroMeanValue

open Conjectures.TriangleLogSaving.Pv06

theorem Conjectures.TriangleLogSaving.Pv06 : (open scoped Classical in
RiemannHypothesis →
let rho := fun y : ℝ => (1/2:ℂ)+(y:ℂ)*Complex.I
let mult := fun y : ℝ => analyticOrderNatAt riemannZeta (rho y)
let complete := fun (T H : ℝ) (G : Finset ℝ) =>
 (∀ y : ℝ, y ∈ G ↔ T < y ∧ y ≤ T+H ∧ riemannZeta (rho y) = 0) ∧
 ∀ y ∈ G, 0 < mult y
let e := fun x : ℝ => Complex.exp (Complex.I*(x:ℂ))
∀ ψ ξ : ℝ → ℝ,
 (∀ w ∈ ({ψ,ξ} : Set (ℝ → ℝ)), (∀ k : ℕ, ContDiff ℝ k w) ∧ AntitoneOn w (Set.Ici 0) ∧
  ∀ x : ℝ, 0 ≤ x → 0 ≤ w x ∧ w x ≤ 1) →
 (∀ x : ℝ, 0 ≤ x → x ≤ 0.47 → ψ x = 1) → (∀ x : ℝ, 0.48 ≤ x → ψ x = 0) →
 (∀ x : ℝ, 0 ≤ x → x ≤ 0.95 → ξ x = 1) → (∀ x : ℝ, 0.965 ≤ x → ξ x = 0) →
∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, 3 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
let L := Real.log T
let Z := T*L/(2*Real.pi)
∃ G : Finset ℝ, complete T T G ∧
let D := ⌊T^(0.965:ℝ)⌋₊
let x := fun n : ℕ => Real.log n/L
let A := fun (n : ℕ) (b : Bool) =>
 (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d:ℝ) *
    (1 - ψ (if b then x (n/d) else x d))) * ξ (x n)
let coeff := fun (n : ℕ) (b : Bool) =>
 if ¬ Squarefree n then A n false + (if b then -(A n true) else A n true) else 0
let B := fun (b : Bool) (y : ℝ) => ∑ n ∈ Finset.Icc 1 D,
 ((coeff n b / Real.sqrt n:ℝ):ℂ) * e (-y * Real.log n)
(∑ y ∈ G, (mult y:ℝ)*(Complex.normSq (B false y)+Complex.normSq (B true y))) ≤ C*Z/L^2) := by
  intro hRH rho mult complete e ψ ξ hw hψ1 hψ0 _hξ1 _hξ0
  have hψ_props := hw ψ (by simp)
  have hξ_props := hw ξ (by simp)
  obtain ⟨C₁, hC₁, hL2⟩ := nonsquarefree_coeff_L2 hψ_props.1 hψ1 hψ0 hξ_props.2.2
  obtain ⟨C₂, hC₂, T₀, hT₀, hMV⟩ := zero_mean_value_bound hRH hψ_props.1 hψ_props.2.2 hψ1 hψ0
  refine ⟨2 * C₁ * C₂, by positivity, T₀, hT₀, ?_⟩
  intro T hT L Z
  have hT3 : 3 ≤ T := hT₀.trans hT
  have hL_pos : 0 < L := Real.log_pos (by linarith)
  have hZ_nn : 0 ≤ Z := by
    dsimp only [Z]
    have : 0 < T := by linarith
    positivity
  obtain ⟨G, hG_comp, hG_mv⟩ := hMV T hT
  refine ⟨G, hG_comp, ?_⟩
  intro D x A coeff B
  have hsq : ∀ (b : Bool),
      ∑ n ∈ Finset.Icc 1 D, (coeff n b / Real.sqrt (n : ℝ)) ^ 2 =
      ∑ n ∈ Finset.Icc 1 D, (coeff n b) ^ 2 / (n : ℝ) := by
    intro b
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  have hbf : (∑ y ∈ G, (mult y : ℝ) * Complex.normSq (B false y)) ≤ C₂ * Z * (C₁ / L ^ 2) := by
    have h1 := hG_mv (fun n => coeff n false / Real.sqrt (n : ℝ))
    rw [hsq false] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (hL2 T hT3 false) (mul_nonneg hC₂.le hZ_nn))
  have hbt : (∑ y ∈ G, (mult y : ℝ) * Complex.normSq (B true y)) ≤ C₂ * Z * (C₁ / L ^ 2) := by
    have h1 := hG_mv (fun n => coeff n true / Real.sqrt (n : ℝ))
    rw [hsq true] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (hL2 T hT3 true) (mul_nonneg hC₂.le hZ_nn))
  have hsplit : (∑ y ∈ G, (mult y : ℝ) * (Complex.normSq (B false y) + Complex.normSq (B true y))) =
      (∑ y ∈ G, (mult y : ℝ) * Complex.normSq (B false y)) +
      (∑ y ∈ G, (mult y : ℝ) * Complex.normSq (B true y)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => by ring
  rw [hsplit]
  calc
    (∑ y ∈ G, (mult y : ℝ) * Complex.normSq (B false y)) +
        (∑ y ∈ G, (mult y : ℝ) * Complex.normSq (B true y))
      ≤ C₂ * Z * (C₁ / L ^ 2) + C₂ * Z * (C₁ / L ^ 2) := add_le_add hbf hbt
    _ = (2 * C₁ * C₂) * Z / L ^ 2 := by ring
