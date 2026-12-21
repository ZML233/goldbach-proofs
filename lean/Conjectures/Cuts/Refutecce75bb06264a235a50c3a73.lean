import Conjectures.Cuts.Refutecce75bb06264a235a50c3a73.A17Final

set_option maxHeartbeats 1500000 in
theorem Conjectures.Cuts.Refutecce75bb06264a235a50c3a73 : ¬ (open MeasureTheory in
open scoped Classical in
let IsLogGamma (G : ℂ → ℂ) : Prop :=
  G (1/4) = (Real.log ‖Complex.Gamma (1/4)‖:ℂ) ∧
  ∀ w : ℂ, 0 < w.re → DifferentiableAt ℂ G w ∧ Complex.exp (G w) = Complex.Gamma w

let th (G : ℂ → ℂ) : ℂ → ℂ :=
  fun z => (G (1/4+Complex.I*z/2)-G (1/4-Complex.I*z/2))/(2*Complex.I)
  - z*(Real.log Real.pi:ℂ)/2

let Rr (K : ℕ) : ℂ → ℂ := fun z =>
  let y := z/(2*(Real.pi:ℂ))
  let p := y^(1/2:ℂ)-(K:ℂ)
  let C₀ := if p = 1/4 ∨ p = 3/4 then (1/2:ℂ) else
    Complex.cos (2*(Real.pi:ℂ)*(p^2-p-1/16))/Complex.cos (2*(Real.pi:ℂ)*p)
  (-1:ℂ)^(K-1)*y^(-1/4:ℂ)*C₀

∃ G : ℂ → ℂ, IsLogGamma G ∧
∃ ε C : ℝ, 0 < ε ∧ ε < 1/2 ∧ 0 < C ∧ ∃ N : ℕ,
∀ (K : ℕ) (t L : ℝ), 2 ≤ K → N ≤ K →
let ell := 2 * Real.sqrt t
2 * Real.pi * (K:ℝ)^2 ≤ t →
t + ell < 2 * Real.pi * ((K:ℝ)+1)^2 →
let h := Real.log (t / (2 * Real.pi)) / 2
let u := L - 2*h
Real.log (2 * Real.pi) - 3/10 ≤ u →
(∀ m : ℕ, 2 ≤ m →
  u ∉ Set.Icc (2*((m:ℝ)-1)*h - 2*(m:ℝ)*Real.log 16)
    (2*((m:ℝ)-1)*h + (m:ℝ)/2)) →
let X := Fin (K+1) → ℝ
let μ : Measure X := volume.restrict (Set.Icc (0:X) (fun _ => 1))
let F := fun (a : ℕ → ℝ) (z : ℂ) => Rr K z +
  ∑ n ∈ Finset.Icc 1 K,
    2 * Complex.cos (th G z + (a n : ℂ) - z * (Real.log n : ℂ)) /
      (Real.sqrt n : ℂ)
let roots := fun a => {z : ℂ | t < z.re ∧ z.re < t + ell ∧
  |L * z.im| ≤ 2 ∧ F a z = 0}
let cut := fun y : ℝ => if |y| ≤ 1 then (1:ℝ) else
  if |y| < 2 then Real.cos (Real.pi * (|y|-1)/2)^2 else 0
let w := fun (j : ℕ) (z : ℂ) =>
  let lam := ell / K
  let s := (z.re - (t + ((j:ℝ)+1/2)*lam)) / lam
  let b := if |s| < 1 then Real.cos (Real.pi*s/2)^2 else 0
  ((b * cut (L*z.im) : ℝ) : ℂ) * Complex.exp (Complex.I * L * z)
let pe := fun a =>
  ∑ j ∈ Finset.range K,
    let m := fun z => analyticOrderNatAt (F a) z
    let W := ∑ᶠ z ∈ roots a, (m z : ℂ) * w j z
    ‖W‖^2
let n₀ := ell * h / Real.pi
(∀ a : ℕ → ℝ, (roots a).Finite ∧
  ∀ z ∈ roots a, AnalyticAt ℂ (F a) z ∧ 0 < analyticOrderNatAt (F a) z) ∧
let m := n₀ / K
let bad := {x : X | n₀ * m ^ (1-ε) ≤
  pe (fun n => 2 * Real.pi * x (Fin.ofNat (K+1) n))}
MeasurableSet bad ∧ μ.real bad ≤ Real.exp (-C*K*Real.log m)) := V17.reduction V17.localProof
