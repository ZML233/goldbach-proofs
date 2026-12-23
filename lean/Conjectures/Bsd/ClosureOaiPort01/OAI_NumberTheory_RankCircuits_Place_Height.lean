import Conjectures.Bsd.ClosureOaiPort01.OAI_NumberTheory_RankCircuits_Place
import Mathlib.Analysis.SpecialFunctions.Log.PosLog

/- Ported from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0)
   Original file: lean/OAI/NumberTheory/RankCircuits/Place/Height.lean
   Original module: OAI.NumberTheory.RankCircuits.Place.Height -/
section

noncomputable section

namespace OAI.NumberTheory.RankCircuits

variable {K : Type*} [Field K]

inductive Place (K : Type*) [Field K]
  | arch (σ : Arch K)
  | fin (e : FinPlace K)

def Place.abs : Place K → AbsoluteValue K ℝ
  | .arch σ => (NormedField.toAbsoluteValue ℂ).comp σ.injective
  | .fin e => (NormedField.toAbsoluteValue _).comp e.2.injective

@[simp] theorem Place.arch_abs (σ : Arch K) (x : K) :
    (Place.arch σ).abs x = ‖σ x‖ := rfl
@[simp] theorem Place.fin_abs (e : FinPlace K) (x : K) :
    (Place.fin e).abs x = ‖e.2 x‖ := rfl

variable [NumberField K]

/-- Sum over places normalized by degree. -/
def psum (f : Place K → ℝ) : ℝ :=
  (∑ᶠ v, f v) / Module.finrank ℚ K

/-- Absolute logarithmic height. -/
def ht (x : K) : ℝ := psum (fun v => Real.posLog (v.abs x))

end OAI.NumberTheory.RankCircuits
