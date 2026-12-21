import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.S4Final

set_option maxHeartbeats 1500000 in
theorem Conjectures.Cuts.Refute710292e34cdee0a908f7b62f : ¬ (∃ C : ℝ, 0 < C ∧ ∃ K₀ : ℕ, 100 ≤ K₀ ∧ ∀ (K : ℕ) (t : ℝ), K₀ ≤ K → 0 < t →
let l := 2*Real.sqrt t
let b := Real.log K
(∀ u ∈ Set.Icc t (t+l), ⌊Real.sqrt (u/(2*Real.pi))⌋₊ = K) →
∀ G : ℂ → ℂ, G (1/4) = (Real.log ‖Complex.Gamma (1/4)‖:ℂ) →
(∀ w : ℂ, 0 < w.re → DifferentiableAt ℂ G w ∧ Complex.exp (G w) = Complex.Gamma w) →
let θ : ℂ → ℂ := fun z => (G (1/4+Complex.I*z/2)-G (1/4-Complex.I*z/2))/(2*Complex.I)
  - z*(Real.log Real.pi:ℂ)/2
let v : ℝ → ℝ := fun u => (deriv θ (u:ℂ)).re
let a := l/(K:ℝ)
let ν := a*v (t+l/2)/Real.pi
let e : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x : ℂ))
let F : (Fin (K+1) → ℝ) → ℂ → ℂ := fun x z =>
  ∑ n ∈ Finset.Icc 1 K, e (∑ p : Fin (K+1),
    (n.factorization p.val:ℝ)*(2*Real.pi*x p)) * (n:ℂ)^(-1/2-Complex.I*z)
let B := Set.Icc (0:(Fin (K+1) → ℝ)) 1
let V : (Fin (K+1) → ℝ) → ℝ → ℝ := fun x u =>
 if F x u = 0 then 0 else |v u + (deriv (F x) (u:ℂ) / F x u).im|
let J := Set.Icc t (t+l)
(∀ᵐ x ∂(MeasureTheory.volume.restrict B), MeasureTheory.IntegrableOn (V x) J ∧
  MeasureTheory.volume {u ∈ J | F x u = 0} = 0) ∧
MeasureTheory.IntegrableOn (fun x => ∫ u in J, V x u) B ∧
ν*l ≤ C*(∫ x in B, ∫ u in J, V x u) ∧
∀ ε : ℝ, 0 < ε → ε ≤ 1/5 →
  let S : (Fin (K+1) → ℝ) → ℝ := fun x => ∫ u in J, if V x u ≤ ε*v u then V x u else 0
  MeasureTheory.IntegrableOn S B ∧
  (∫ x in B, S x) ≤ C*ε^2*ν*l*Real.sqrt b) := SM4.complete
