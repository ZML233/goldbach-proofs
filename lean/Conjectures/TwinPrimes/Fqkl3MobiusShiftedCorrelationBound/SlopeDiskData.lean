import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.SlopeShear
import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.SlopeResidue

/- Entrywise integral lifts for the generalized double reduction.
The predicate and lift follow the approved RadiusDefs and SixDisk,
PrimeGap186Kloosterman2Correlation (Apache-2.0). -/
noncomputable section
namespace Kl3Mill
open Dwork Dwork.Birch Matrix

variable {p : ℕ} [Fact p.Prime] {R : PosReal}

private lemma lift_disk_gen {γ : ℂ_[p]} (hγ : ‖γ‖ * R.1 = 1)
    (C : Matrix (Fin 6) (Fin 6) (tateUnitBall p R)) :
    DiskRed γ hγ (C.map (tateUnitBall p R).subtype)
      (C.map ((algebraMap (Polynomial (PadicResField p)) (SlopeCoeff (PadicResField p))).comp
        (redPoly γ hγ))) := by
  intro i j
  exact ⟨(C i j).property, rfl⟩

lemma disk_red_gen (r s : ℕ) {γ z : ℂ_[p]} (hγ : ‖γ‖ * R.1 = 1) (hz : ‖z‖ < 1) :
    DiskRed γ hγ
      (first (r:TateDisk p R) (s:TateDisk p R)
        ((γ • TateDisk.T)^r) ((γ • TateDisk.T)^s) (algebraMap ℂ_[p] (TateDisk p R) z))
      (first (r:SlopeCoeff (PadicResField p)) (s:SlopeCoeff (PadicResField p))
        (slopeCoord (PadicResField p)^r) (slopeCoord (PadicResField p)^s) 0) ∧
    DiskRed γ hγ
      (second (r:TateDisk p R) (s:TateDisk p R)
        ((γ • TateDisk.T)^r) ((γ • TateDisk.T)^s) (algebraMap ℂ_[p] (TateDisk p R) z))
      (second (r:SlopeCoeff (PadicResField p)) (s:SlopeCoeff (PadicResField p))
        (slopeCoord (PadicResField p)^r) (slopeCoord (PadicResField p)^s) 0) := by
  have hz' : ‖algebraMap ℂ_[p] (TateDisk p R) z‖ < 1 := by
    rwa [Algebra.algebraMap_eq_smul_one, norm_smul, norm_one, mul_one]
  let t₀ : tateUnitBall p R := ⟨γ • TateDisk.T, by
    rw [mem_tateUnitBall, norm_smul, TateDisk.norm_T, hγ]⟩
  let z₀ : tateUnitBall p R := ⟨algebraMap ℂ_[p] (TateDisk p R) z, hz'.le⟩
  have hzred : redPoly γ hγ z₀ = 0 := (redPoly_eq_zero_iff hγ z₀).mpr hz'
  have htred : redPoly γ hγ t₀ = Polynomial.X := redPoly_alpha_T hγ
  have hm := lift_disk_gen hγ (first (r:tateUnitBall p R) (s:tateUnitBall p R) (t₀^r) (t₀^s) z₀)
  have hn := lift_disk_gen hγ (second (r:tateUnitBall p R) (s:tateUnitBall p R) (t₀^r) (t₀^s) z₀)
  rw [map_first, map_first] at hm
  rw [map_second, map_second] at hn
  simp only [map_natCast, map_pow, RingHom.comp_apply, hzred, htred, map_zero] at hm hn
  exact ⟨hm,hn⟩

end Kl3Mill
