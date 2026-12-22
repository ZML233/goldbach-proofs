import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
theorem Conjectures.Bsd.ClosureRigidityInnerProductSpaceOfDualParallelogramLe : (by classical exact ∀ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (h : ∀ a b : StrongDual ℝ V, ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2)), Nonempty (InnerProductSpace ℝ V)) := by
  classical
  intro V _ _ h
  have dbl (a : StrongDual ℝ V) : ‖a + a‖ = 2 * ‖a‖ := by
    rw [← two_smul ℝ, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  have law (a b : StrongDual ℝ V) :
      ‖a+b‖^2 + ‖a-b‖^2 = 2 * (‖a‖^2 + ‖b‖^2) := by
    refine le_antisymm (h a b) ?_
    have hv := h (a+b) (a-b)
    rw [show (a+b)+(a-b) = a+a by abel, show (a+b)-(a-b) = b+b by abel, dbl, dbl] at hv
    linarith only [hv]
  let _ : InnerProductSpace ℝ (StrongDual ℝ V) :=
    InnerProductSpace.ofNorm ℝ (fun a b => by simpa only [sq] using law a b)
  let j := NormedSpace.inclusionInDoubleDualLi (E := V) ℝ
  let r := (InnerProductSpace.toDual ℝ (StrongDual ℝ V)).symm
  refine ⟨InnerProductSpace.ofNorm ℝ ?_⟩
  intro x y
  have hl := parallelogram_law_with_norm_mul ℝ (r (j x)) (r (j y))
  rw [← r.map_add, ← r.map_sub, ← j.map_add, ← j.map_sub] at hl
  simpa only [r.norm_map, j.norm_map] using hl
