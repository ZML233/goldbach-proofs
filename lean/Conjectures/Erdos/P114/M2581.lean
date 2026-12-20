import Conjectures.Erdos.P114.M2580
import Conjectures.Erdos.P114.M2003
import Conjectures.Erdos.P114.M1351
noncomputable section
open Polynomial Set
open scoped ENNReal
namespace EHP
namespace Certificates.QuinticDisk
theorem area_disk (α β f : ℝ) (hf : f∈Icc (0:ℝ) (13/9)) :
    ENNReal.ofReal (36/17) < quinticPhaseArea α β f 1 := by
  have h := area_from_rows units all_rows α β f hf
  rw [total_units] at h
  refine lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num)).mpr ?_) h
  norm_num only [Nat.cast_ofNat]
  linarith only [Real.pi_gt_d2]
end Certificates.QuinticDisk
theorem quintic_comparison_and_equality (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=5) :
    length p ≤ length (model 5) ∧ (length p = length (model 5) ↔ IsExtremalForm 5 p) := by
  apply quintic_comparison_and_equality_of_reduced_area _ p hp hd
  intro α _ β _ q hq
  exact Certificates.QuinticDisk.area_disk α β q ⟨by linarith only [hq.1],hq.2.le⟩
end EHP
