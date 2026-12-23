import Mathlib
import Conjectures.Bsd.ClosureLtArchSky

theorem Conjectures.Bsd.ClosureSkyArchCalculus : (by
  classical
  exact
    (
    (∀ {X Y : Type} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
                [SecondCountableTopology X] [TopologicalSpace Y] (μ : MeasureTheory.Measure X)
                [MeasureTheory.IsFiniteMeasure μ] [MeasureTheory.Measure.IsOpenPosMeasure μ]
                (q : Y → ℂ) (s : {z : ℂ // 0 < z.im} → Y)
                (hq : ∀ y : Y, 0 < (q y).im) (cq : Continuous q) (cs : Continuous s)
                (e : ∀ z : {z : ℂ // 0 < z.im}, q (s z) = (z : ℂ))
                (F : X → Y → ℂ) (cf : Continuous (Function.uncurry F))
                (bd : ∀ k : Set Y, IsCompact k → ∃ C : ℝ, ∀ (x : X) (y : Y), y ∈ k → ‖F x y‖ ≤ C)
                (hg : ∀ y : Y, ∃ g : ℂ → ℂ, DifferentiableOn ℂ g {z : ℂ | 0 < z.im} ∧
                  ∀ t : Y, (∫ x, star (F x y) * F x t ∂μ) = g (q t))
                (x : X),
                ∃ g : ℂ → ℂ, DifferentiableOn ℂ g {z : ℂ | 0 < z.im} ∧ ∀ y : Y, F x y = g (q y))
    ) ∧
    (
    let M : GL (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun g => (g : Matrix (Fin 2) (Fin 2) ℝ)
            let sqrtAbs : GL (Fin 2) ℝ → ℝ := fun g => Real.sqrt |Matrix.det (M g)|
            let letter : GL (Fin 2) ℝ → ℂ := fun g =>
              ((M g 1 0 : ℝ) : ℂ) * Complex.I + ((M g 1 1 : ℝ) : ℂ)
            let spin : GL (Fin 2) ℝ → ℂ := fun g =>
              ((((M g 0 0 : ℝ) : ℂ) + ((M g 1 1 : ℝ) : ℂ)) +
                (((M g 1 0 : ℝ) : ℂ) - ((M g 0 1 : ℝ) : ℂ)) * Complex.I) / (sqrtAbs g : ℂ)
            let flag : GL (Fin 2) ℝ → ℂ := fun g => letter g / (sqrtAbs g : ℂ)
            let sky : GL (Fin 2) ℝ → ℂ := fun g =>
              ((((M g 0 0 : ℝ) : ℂ) * Complex.I + ((M g 0 1 : ℝ) : ℂ)) / letter g)
            let radial : GL (Fin 2) ℝ → ℝ := fun g =>
              (((M g 0 0) ^ 2 + (M g 0 1) ^ 2 + (M g 1 0) ^ 2 + (M g 1 1) ^ 2) / |Matrix.det (M g)|)
            let rot : GL (Fin 2) ℝ → Prop := fun k =>
              M k * Matrix.transpose (M k) = 1 ∧ 0 < Matrix.det (M k)
            ∀ {X : Type} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
                [SecondCountableTopology X] (μ : MeasureTheory.Measure X) [MeasureTheory.IsFiniteMeasure μ] [MeasureTheory.Measure.IsOpenPosMeasure μ]
                (f : X → GL (Fin 2) ℝ → ℂ) (cf : Continuous (Function.uncurry f)) {C : ℝ}
                (bd : ∀ (x : X) (g : GL (Fin 2) ℝ), ‖f x g‖ ≤ C)
                (stationary : ∀ g h : GL (Fin 2) ℝ,
                  (∫ x, star (f x g) * f x h ∂μ) = ∫ x, star (f x 1) * f x (g⁻¹ * h) ∂μ)
                (s : ℝ → GL (Fin 2) ℝ) (hscalar : ∀ z : ℝ, M (s z) = (Real.exp z) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
                (center : ∀ (x : X) (z : ℝ) (g : GL (Fin 2) ℝ), f x (s z * g) = f x g)
                (right : ∀ (x : X) (g k : GL (Fin 2) ℝ), rot k → f x (g * k) = (letter k)⁻¹ * f x g)
                (hcoef : ∀ g : GL (Fin 2) ℝ, 0 < Matrix.det (M g) → (∫ x, star (f x 1) * f x g ∂μ) = (∫ x, star (f x 1) * f x 1 ∂μ) * (2 / spin g)) (a : X),
                ∃ F : ℂ → ℂ, DifferentiableOn ℂ F {z : ℂ | 0 < z.im} ∧
                  ∀ g : GL (Fin 2) ℝ, 0 < Matrix.det (M g) →
                    f a g = (Real.sqrt (Matrix.det (M g)) : ℂ) / letter g * F (sky g)
    )) := by
  exact Conjectures.Bsd.ClosureLtArchSky.2
