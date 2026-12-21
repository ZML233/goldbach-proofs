import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.MillFormal

/- Adapted from PrimeGap186Kloosterman2Correlation, PairODE.
   Based on gfhdhytghd and Google DeepMind formal-papers, Apache-2.0,
   via FriedlanderIwaniec1985Tau3Ap58over115, revision
   f4c721348ad9eaa771f94ca31ca511989fca50c4. -/
noncomputable section
namespace Kl3Mill.Nine
open Dwork Dwork.Birch
open Dwork.Birch.Pair PowerSeries
open scoped Kronecker


variable {p : ℕ} [Fact p.Prime] (r s : ℕ)

def fp (p : ℕ) [Fact p.Prime] (r : ℕ) : TateDisk p (millB p r) →+* TateDisk p (millC p r) :=
  (TateDisk.frob p (Fact.out : p.Prime).pos).toRingHom

def rp (p : ℕ) [Fact p.Prime] (r : ℕ) : TateDisk p (millB p r) →+* TateDisk p (millC p r) :=
  (TateDisk.restrict (PosReal.le_pow (millC_gt p r).le (Fact.out : p.Prime).one_le)).toRingHom

theorem fp_var (a : ℂ_[p]) (k : ℕ) :
    fp p r (millVar (millB p r) k (a^p)) = cπ p r ^ 2 * (a • TateDisk.T ^ k) ^ p := by
  change TateDisk.frob p (Fact.out : p.Prime).pos (millVar (millB p r) k (a^p)) = _
  unfold millB
  rw [millVar, map_smul, map_pow, TateDisk.frob_T, smul_pow, ← pow_mul,
    Nat.mul_comm p k, pow_mul]
  simp only [Algebra.smul_def, cπ, map_mul, map_pow, mul_assoc]

theorem rp_var (a : ℂ_[p]) (k : ℕ) :
    rp p r (millVar (millB p r) k a) = cπ p r ^ 2 * (a • TateDisk.T ^ k) := by
  change TateDisk.restrict (PosReal.le_pow (millC_gt p r).le (Fact.out : p.Prime).one_le)
    (millVar (millB p r) k a) = _
  unfold millB
  rw [millVar, map_smul, map_pow, restrict_T]
  simp only [Algebra.smul_def, cπ, map_mul, map_pow, mul_assoc]

variable (seed : MillSeed p) (a b : ℂ_[p])

def pairCoeff := m r s seed.theta seed.K a b

theorem eq_j (n : ℕ) :
    let Y := R9 (millVar (millB p r) r (a^p)) (millVar (millB p r) s (b^p))
    let X := R9 (millVar (millB p r) r a) (millVar (millB p r) s b)
    let M := m r s seed.theta seed.K a b
    (n : TateDisk p (millC p r)) • M n + (p : TateDisk p (millC p r)) •
      (N9 * M n + if p ≤ n then (cπ p r • Y.map (fp p r)) * M (n-p) else 0) =
      M n * N9 + if 0 < n then M (n-1) * (cπ p r • X.map (rp p r)) else 0 := by
  dsimp only
  rw [R9_map, R9_map, fp_var, fp_var, rp_var, rp_var]
  have hD : ((series r s seed.theta seed.K a b).map dj).map (coeff n) =
      (n : TateDisk p (millC p r)) • m r s seed.theta seed.K a b n := by
    apply Matrix.ext
    intro i j
    simp only [m, Matrix.map_apply, Matrix.smul_apply, coeff_dj, Nat.cast_smul_eq_nsmul]
  rw [← hD]
  exact coeff_equation _ p n _ _ _ _ (form_j r s seed a b)

theorem eq_s (n : ℕ) :
    let Y := F r s (millVar (millB p r) r (a^p)) (millVar (millB p r) s (b^p))
    let X := F r s (millVar (millB p r) r a) (millVar (millB p r) s b)
    let M := m r s seed.theta seed.K a b
    (M n).map TateDisk.D + (p : TateDisk p (millC p r)) •
      (L r s * M n + if p ≤ n then (cπ p r • Y.map (fp p r)) * M (n-p) else 0) =
      M n * L r s + if 0 < n then M (n-1) * (cπ p r • X.map (rp p r)) else 0 := by
  dsimp only
  rw [F_map, F_map, fp_var, fp_var, rp_var, rp_var]
  have hD : ((series r s seed.theta seed.K a b).map ds).map (coeff n) = (m r s seed.theta seed.K a b n).map TateDisk.D := by
    apply Matrix.ext
    intro i j
    exact coeff_ds _ _
  rw [← hD]
  exact coeff_equation _ p n _ _ _ _ (form_s r s seed a b)

def atD (z : ℂ_[p]) : Moving.Block p :=
  dworkGamma p • R9 (dworkGamma p ^ 2 * a * z ^ r) (dworkGamma p ^ 2 * b * z ^ s)

theorem atD_fp {z : ℂ_[p]} (hz : ‖z‖ ≤ 1) :
    (cπ p r • (R9 (millVar (millB p r) r (a^p)) (millVar (millB p r) s (b^p))).map
      (fp p r)).map (TateDisk.eval z (hz.trans (millC_gt p r).le)).toRingHom =
      atD r s (a^p) (b^p) (z^p) := by
  rw [lift_smul, R9_map, R9_map, fp_var, fp_var]
  simp only [cπ, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes,
    Algebra.algebraMap_self, RingHom.id_apply, map_mul, map_pow, map_smul, TateDisk.eval_T,
    smul_eq_mul, ← pull_pow, atD, mul_assoc]

theorem atD_rp {z : ℂ_[p]} (hz : ‖z‖ ≤ 1) :
    (cπ p r • (R9 (millVar (millB p r) r a) (millVar (millB p r) s b)).map
      (rp p r)).map (TateDisk.eval z (hz.trans (millC_gt p r).le)).toRingHom =
      atD r s a b z := by
  rw [lift_smul, R9_map, R9_map, rp_var, rp_var]
  simp only [cπ, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes,
    Algebra.algebraMap_self, RingHom.id_apply, map_mul, map_pow, map_smul, TateDisk.eval_T,
    smul_eq_mul, atD, mul_assoc]

theorem step (z : ℂ_[p]) (hz : ‖z‖ ≤ 1) :
    Moving.OneStep (evalCoeff r s seed.theta seed.K a b z hz)
      (atD r s a b z) (atD r s (a^p) (b^p) (z^p)) := by
  intro n
  let e := (TateDisk.eval z (hz.trans (millC_gt p r).le)).toRingHom
  have h := congrArg (fun Z : Matrix I9 I9 (TateDisk p (millC p r)) => Z.map e)
    (eq_j r s seed a b n)
  have hfp := atD_fp r s a b hz
  have hrp := atD_rp r s a b hz
  rw [lift_smul] at hfp hrp
  simp only [Matrix.map_add _ (map_add e), lift_smul, map_natCast,
    apply_ite (fun Z : Matrix I9 I9 (TateDisk p (millC p r)) => Z.map e),
    Matrix.map_mul, Matrix.map_zero _ (map_zero e), JDisk.N9_map] at h
  dsimp only [e] at h
  rw [hfp, hrp] at h
  rw [add_comm] at h
  exact h.symm

end Kl3Mill.Nine
end
