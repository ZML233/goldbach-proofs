import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.SlopeDiskData
import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.SlopeScales
import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.SlopeResidue
import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.DiskDouble

/- Generalized rank-six double reduction, adapting the approved
PrimeGap186Kloosterman2Correlation.SixDisk and SixReduction (original
FriedlanderIwaniec1985Tau3Ap58over115, source revision f4c721348ad9eaa771f94ca31ca511989fca50c4,
Apache-2.0). The sixth-root obstruction comes from the formal-papers
DifferentialIrred development (Google DeepMind, Apache-2.0). -/
noncomputable section
namespace Kl3Mill
open Dwork Dwork.Birch Matrix
open scoped Matrix

section Disk
variable {p : ℕ} [Fact p.Prime] {R : PosReal}

/-- Local irreducibility for the new rank-six family on the large disk. -/
theorem noStable_conn (n : ℕ) {a b : ℂ_[p]} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hR : 1 < R.1)
    (hcoord : ∃ γ : ℂ_[p], ‖γ‖ * R.1 = 1)
    (hu : 1 < ‖dworkGamma p‖^2 * R.1^(2*n+1))
    (hv : 1 < ‖dworkGamma p‖^6 * R.1^(6*n+1))
    (hres : ((2*n+1 : ℕ) : PadicResField p)^2 *
      (((2*n+1 : ℕ) : PadicResField p) + 2*((2*n : ℕ) : PadicResField p)) ≠ 0) :
    NoStable (conn ((2*n+1 : ℕ) : TateDisk p R) ((2*n : ℕ) : TateDisk p R)
      (xVarGen R a (2*n+1)) (xVarGen R b (2*n))) := by
  obtain ⟨γ,u,z,hγ,hu',hv',hz,hx,hy⟩ := exists_scales_gen n ha hb hR hcoord hu hv
  have hu₀ : u ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hu')
  have hz₀ : z ≠ 0 := right_ne_zero_of_mul (norm_pos_iff.mp (zero_lt_one.trans hv'))
  let t : TateDisk p R := γ • TateDisk.T
  let M := first ((2*n+1:ℕ):TateDisk p R) ((2*n:ℕ):TateDisk p R)
    (t^(2*n+1)) (t^(2*n)) (algebraMap ℂ_[p] (TateDisk p R) z)
  obtain ⟨hm,hn⟩ := disk_red_gen (2*n+1) (2*n) hγ hz
  refine noStable_of_double_red _ (u • M) (diagWt u z) (diagWt_ne_zero hu₀ hz₀)
    ?_ u (u*z) γ hu' hv' hγ
    (((2*n+1:ℕ):TateDisk p R)^2 * xVarGen R a (2*n+1)) _ _ ?_ ?_ (no_common_gen n hres)
  · rw [hx, hy]
    exact shear_gen (2*n+1) (2*n) hu₀ hz₀ (t^(2*n+1)) (t^(2*n))
  · rw [inv_smul_smul₀ hu₀]
    exact hm
  · rw [hx, square_gen (2*n+1) (2*n) hu₀ hz₀ (t^(2*n+1)) (t^(2*n))]
    exact hn

end Disk
end Kl3Mill
