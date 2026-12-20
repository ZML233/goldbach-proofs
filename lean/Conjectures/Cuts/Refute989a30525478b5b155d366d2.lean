import Mathlib
import Main
import Conjectures.EmberEdisonNumberTheory.FrontierTwistedMangoldtInteger
import Conjectures.Goldbach.ZetaZeroCountExplicit
import Conjectures.Cuts.Refute989a30525478b5b155d366d2.Entry

theorem Conjectures.Cuts.Refute989a30525478b5b155d366d2 : ¬ (RiemannHypothesis →
∃ a : ℝ, 0 < a ∧ ∃ N₀ : ℕ, 100 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
let mult : ℝ → ℕ := fun y => analyticOrderNatAt riemannZeta ((1/2:ℂ) + (y:ℂ)*Complex.I)
let X := (N:ℝ)/2
let L := Real.log X
let η := (N:ℝ)^(-1/10:ℝ)
let A := (N:ℝ)^(1/4:ℝ)
let cap := ⌊Real.sqrt (X*(1-η))/4⌋₊
∀ (W : ℕ) (t : ℕ → ℝ) (Γ : Finset ℝ), 0 < W → t 0 = A →
let B := t W
(∀ i < W, t i < t (i+1) ∧ t (i+1) = min B (t i + Real.log N^2*Real.sqrt (t i))) →
(∀ y : ℝ, y ∈ Γ ↔ A < y ∧ y ≤ B ∧ 0 < mult y) → B ∈ Γ →
let M := ∑ y ∈ Γ, mult y
M ≤ cap → (∀ y : ℝ, B < y → 0 < mult y →
  (∀ z : ℝ, B < z → z < y → mult z = 0) → cap < M+mult y) →
let J : ℕ → Finset ℝ := fun i => Γ.filter (fun y => t i < y ∧ y ≤ t (i+1))
let e : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x : ℂ))
let δ := 2*Real.pi/L
let s : ℝ → ℝ → ℝ := fun y c => δ*((⌊y/δ-c+1/2⌋:ℤ)+c)
let d : ℕ → ℕ → ℝ → ℕ → ℂ := fun r i c n =>
  ∑ y ∈ J i, let m := (mult y:ℝ)
             let v := Real.log n
             let u := s y c
             let b := 2*m^2/(n:ℝ)*(1-Real.cos ((u-y)*v))
             ((-2*m/Real.sqrt n*(Real.cos (u*v)-Real.cos (y*v)) + (if r = 1 then b else 0):ℝ):ℂ)
let P : ℕ → ℕ → ℕ → ℝ → ℕ → ℂ := fun r k i c n =>
  (d r i c n + (if k = 0 then 1 else -1)*d r i (c+1/2) n)/2
let H : (ℝ → ℂ) → ℂ := fun f => ∫ c in Set.Icc (0:ℝ) 1, f c*e (-4*Real.pi*c)
let Λ : ℕ → ℝ := fun n => ArithmeticFunction.vonMangoldt n
let I := (Finset.Icc 1 N).filter (fun n : ℕ => X*(1-η) ≤ (n:ℝ) ∧ (n:ℝ) ≤ X*(1+η))
let D : (ℕ → ℂ) → (ℕ → ℂ) → ℂ := fun f g =>
 ∑ n ∈ I, ∑ m ∈ I, if n+m ≤ N then ((Λ n*Λ m:ℝ):ℂ)*f n*g m else 0
let C : ℕ → ℕ → ℂ := fun i j => 2*H (fun c => D (P 1 1 i c) (P 1 1 j c))
a*(N:ℝ)^2*Real.log N^6 ≤
  ∑ j ∈ Finset.range W, ∑ i ∈ Finset.range j, ‖C i j‖^2) := by
  exact TriangleSN15.Endgame.refute
    Conjectures.EmberEdisonNumberTheory.FrontierTwistedMangoldtInteger
    Conjectures.Goldbach.ZetaZeroCountExplicit
    riemannHypothesis
