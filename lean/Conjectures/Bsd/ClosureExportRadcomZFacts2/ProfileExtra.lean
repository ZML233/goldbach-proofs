import Mathlib
import Conjectures.Bsd.ClosureExportRadcomZFacts2.Profile

noncomputable section

open MeasureTheory Filter Topology Set
open scoped Quaternion
open scoped ENNReal

namespace Conjectures.Bsd.SeedC08
open Conjectures.Bsd.SeedC07

namespace Profile

variable {G : QGroup} (P Q : Profile G)

/-- Thickness scaling by max 0 c. -/
def scale (c : ℝ) : Profile G :=
  P.weight (fun _ => max 0 c) continuous_const (fun _ => le_max_left ..)

theorem scale_apply (c : ℝ) (z : Z G) : P.scale c z = max 0 c * P z := rfl

theorem scale_apply_of_nonneg {c : ℝ} (hc : 0 ≤ c) (z : Z G) : P.scale c z = c * P z := by
  rw [scale_apply, max_eq_right hc]

/-- The profile as an element of L1(kappa G). -/
def toL1 : Lp ℝ 1 (kappa G) := P.integrable.toL1 P

theorem coeFn_toL1 : P.toL1 =ᵐ[kappa G] P := P.integrable.coeFn_toL1

instance : PseudoMetricSpace (Profile G) :=
  PseudoMetricSpace.induced (Profile.toL1 (G := G)) inferInstance

theorem dist_eq : dist P Q = ∫ z, |P z - Q z| ∂kappa G := by
  change dist P.toL1 Q.toL1 = _
  rw [L1.dist_eq_integral_dist]
  apply integral_congr_ae
  filter_upwards [P.coeFn_toL1, Q.coeFn_toL1] with z hz hz'
  exact (congrArg₂ dist hz hz').trans (Real.dist_eq ..)

end Profile

end Conjectures.Bsd.SeedC08
