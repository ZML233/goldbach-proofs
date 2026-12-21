import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.SlopeFormalQ
import Conjectures.Goldbach.Deligne1977HyperKloostermanKl3PrimeBound.TensorDiffPurity

/- q-Frobenius on the overconvergent fraction field. Uses the approved
TensorDiffPurity ring substitution and the formal descent from Google's
formal-papers development (Apache-2.0). -/
noncomputable section
namespace Kl3Mill
open Dwork

variable (p : ℕ) [Fact p.Prime]

private theorem frobOverRingQ_injective (d : ℕ) :
    Function.Injective (frobOverconvergentRing (p := p) (p^d) (Nat.pow_pos (Fact.out : p.Prime).pos)) := by
  have hq : 0 < p^d := Nat.pow_pos (Fact.out : p.Prime).pos
  intro f g h
  apply Subtype.ext
  ext k
  have hc := congrArg (fun x : OverconvergentRing p => PowerSeries.coeff (p^d*k) x.1) h
  simpa only [coeff_frobOverconvergentRing, dvd_mul_right, ite_true,
    Nat.mul_div_cancel_left k hq] using hc

def frobOverQ (d : ℕ) : OverconvergentField p →ₐ[ℂ_[p]] OverconvergentField p :=
  liftFractionAlgHom (frobOverconvergentRing (p := p) (p^d) (Nat.pow_pos (Fact.out : p.Prime).pos))
    (frobOverRingQ_injective p d)

private lemma toFormalField_frobOverQ_algebraMap (d : ℕ) (f : OverconvergentRing p) :
    toFormalField p (frobOverQ p d (algebraMap (OverconvergentRing p) (OverconvergentField p) f)) =
      frobFormalQ p d (toFormalField p (algebraMap (OverconvergentRing p) (OverconvergentField p) f)) := by
  rw [frobOverQ, liftFractionAlgHom_algebraMap, toFormalField_algebraMap,
    toFormalField_algebraMap, frobFormalQ_algebraMap]
  congr 1
  ext k
  rw [coeff_frobOverconvergentRing, coeff_iter_frobPS]

lemma toFormalField_frobOverQ (d : ℕ) (x : OverconvergentField p) :
    toFormalField p (frobOverQ p d x) = frobFormalQ p d (toFormalField p x) := by
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective (A := OverconvergentRing p) x
  simp only [map_div₀, toFormalField_frobOverQ_algebraMap]

private lemma deriv_frobFormalQ (d : ℕ) (x : FormalField p) :
    formalFieldDeriv p (frobFormalQ p d x) = ((p^d : ℕ) : ℂ_[p]) •
      frobFormalQ p d (formalFieldDeriv p x) := by
  induction d with
  | zero => simp [frobFormalQ_zero]
  | succ d ih =>
    rw [frobFormalQ_succ, formalFieldDeriv_frobFormal, ih, map_smul, smul_smul,
      frobFormalQ_succ, pow_succ', Nat.cast_mul]

lemma deriv_frobOverQ (d : ℕ) (x : OverconvergentField p) :
    overconvergentFieldDeriv p (frobOverQ p d x) = ((p^d : ℕ) : ℂ_[p]) •
      frobOverQ p d (overconvergentFieldDeriv p x) := by
  apply toFormalField_injective p
  rw [← formalFieldDeriv_toFormalField, toFormalField_frobOverQ, deriv_frobFormalQ,
    map_smul, toFormalField_frobOverQ, formalFieldDeriv_toFormalField]

lemma frobOverQ_ofTateDiskField (d : ℕ) {R : PosReal} (hR : 1 < R.1)
    (f : TateDisk p (R.pow (p^d))) :
    frobOverQ p d (ofTateDiskField (p := p)
      (PosReal.one_lt_pow hR (Nat.pow_pos (Fact.out : p.Prime).pos)) f) =
      ofTateDiskField (p := p) hR (TateDisk.frob (p^d) (Nat.pow_pos (Fact.out : p.Prime).pos) f) := by
  apply toFormalField_injective p
  rw [toFormalField_frobOverQ, toFormalField_ofTateDiskField, toFormalField_ofTateDiskField,
    frobFormalQ_algebraMap]
  congr 1
  ext k
  simp only [coeff_iter_frobPS, TateDisk.coeff_toPowerSeries, TateDisk.coeff_frob]

end Kl3Mill
