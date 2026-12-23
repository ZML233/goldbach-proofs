import Mathlib

/- Goldbach BSD closure, OpenAI math family 386. Statement from
   OAI/NumberTheory/BSD/RADCOM/C03/Slope/Attainment.lean, revision
   25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0). -/

namespace SlopeGaps
open Set

/-- In one dimension the interior corners on any convex domain are countable. -/
theorem interior_corners {f : ℝ → ℝ} {S : Set ℝ} (hf : ConvexOn ℝ S f) :
    {x ∈ interior S | ¬ DifferentiableAt ℝ f x}.Countable := by
  let L := fun x => derivWithin f (Iio x) x
  let R := fun x => derivWithin f (Ioi x) x
  let U := fun x => Ioo (L x) (R x)
  have sep {x y : ℝ} (hx : x ∈ interior S) (hy : y ∈ interior S) (h : x < y) :
      Disjoint (U x) (U y) := by
    have ht : R x ≤ L y :=
      (hf.rightDeriv_le_slope_of_mem_interior hx (interior_subset hy) h).trans
        (hf.slope_le_leftDeriv_of_mem_interior (interior_subset hx) hy h)
    exact Set.disjoint_left.mpr fun z hz hz' => hz'.1.not_ge (hz.2.le.trans ht)
  have hp : {x ∈ interior S | ¬ DifferentiableAt ℝ f x}.PairwiseDisjoint U := by
    intro x hx y hy h
    rcases lt_or_gt_of_ne h with h|h
    · exact sep hx.1 hy.1 h
    · exact (sep hy.1 hx.1 h).symm
  apply hp.countable_of_isOpen (fun _ _ => isOpen_Ioo)
  rintro x ⟨hx,hn⟩
  apply Set.nonempty_Ioo.mpr
  refine (hf.leftDeriv_le_rightDeriv_of_mem_interior hx).lt_of_ne ?_
  intro he
  have hl := hf.hasDerivWithinAt_leftDeriv_of_mem_interior hx
  rw [he] at hl
  have hr := hf.hasDerivWithinAt_rightDeriv_of_mem_interior hx
  have hh := hl.Iic_of_Iio.union hr.Ici_of_Ioi
  rw [Iic_union_Ici, hasDerivWithinAt_univ] at hh
  exact hn hh.differentiableAt

end SlopeGaps

theorem Conjectures.Goldbach.BsdClosureRadcomConvexCountableNotDiff : (by classical exact ∀ {f : ℝ → ℝ}, ConvexOn ℝ Set.univ f → {x : ℝ | ¬ DifferentiableAt ℝ f x}.Countable) := by
  intro f hf
  simpa only [interior_univ, Set.mem_univ, true_and] using SlopeGaps.interior_corners hf
