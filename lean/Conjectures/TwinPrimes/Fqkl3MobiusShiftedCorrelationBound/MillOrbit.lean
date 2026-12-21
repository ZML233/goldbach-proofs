import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.MillFrob
import Conjectures.Goldbach.Deligne1977HyperKloostermanKl3PrimeBound.DworkFrobeniusTrace

/- Adapted from PrimeGap186Kloosterman2Correlation.Kl3Trace and
   DworkFrobeniusTrace by gfhdhytghd and Google DeepMind formal-papers,
   Apache-2.0. The iterated change of basis now runs over d*m steps. -/
noncomputable section
open Dwork
namespace Kl3Mill.Linear
open scoped Matrix

variable {p : ℕ} [Fact p.Prime]

private lemma norm_pow_le_one (z : ℂ_[p]) (hz : ‖z‖ ≤ 1) (k : ℕ) : ‖z ^ k‖ ≤ 1 := by
  rw [norm_pow]
  exact (pow_le_pow_left₀ (norm_nonneg z) hz _).trans_eq (one_pow _)

private def evalH (h : X p) (z : ℂ_[p]) (hz : ‖z‖ ≤ 1) :=
  (H h).map (TateDisk.eval z ((hz.trans (millK_gt p).le).trans (kr_le_rad p)))

private lemma evalH_congr (h : X p) {x y : ℂ_[p]} (he : x = y) (hx : ‖x‖ ≤ 1)
    (hy : ‖y‖ ≤ 1) : evalH h x hx = evalH h y hy := by
  subst y
  rfl

private lemma restrict_eval {r s : PosReal} (hr : r.1 ≤ s.1) (M : Mat p s)
    (z : ℂ_[p]) (hz : ‖z‖ ≤ r.1) :
    (M.map (TateDisk.restrict hr)).map (TateDisk.eval z hz) =
      M.map (TateDisk.eval z (hz.trans hr)) := by
  apply Matrix.ext
  intro i j
  rfl

private lemma pull_eval (h : X p) (z : ℂ_[p]) (hz : ‖z‖ ≤ 1) :
    (frobH h).map (TateDisk.eval z (hz.trans (millK_gt p).le)) =
      evalH h (z ^ p) (norm_pow_le_one z hz p) := by
  apply Matrix.ext
  intro i j
  exact eval_tateFrobRes p (Fact.out : p.Prime).pos (krPow_le_rad p) z
    (hz.trans (millK_gt p).le) (H h i j)

private lemma eval_step {h : X p} (hh : Gauge h) (hs : ‖h - 1‖ < 1) (z : ℂ_[p]) (hz : ‖z‖ ≤ 1) :
    evalH h (z ^ p) (norm_pow_le_one z hz p) * (dworkFrobMatrixQ p 2 1 1).map (TateDisk.eval z (hz.trans (one_lt_dworkRadiusQ p 2 1).le)) =
      (mat h).map (TateDisk.eval z (hz.trans (millK_gt p).le)) *
        evalH h z hz := by
  have he := congrArg (fun X => X.map (TateDisk.eval z (hz.trans (millK_gt p).le))) (intertwine hh hs)
  have ho : (orig p).map (TateDisk.eval z (hz.trans (millK_gt p).le)) =
      (dworkFrobMatrixQ p 2 1 1).map (TateDisk.eval z (hz.trans (one_lt_dworkRadiusQ p 2 1).le)) :=
    restrict_eval (kr_le_orig p) (dworkFrobMatrixP p 2 1) z (hz.trans (millK_gt p).le)
  have hb : (baseH h).map (TateDisk.eval z (hz.trans (millK_gt p).le)) = evalH h z hz :=
    restrict_eval (kr_le_rad p) (H h) z (hz.trans (millK_gt p).le)
  simp only [Matrix.map_mul, pull_eval h z hz, ho, hb] at he
  exact he.symm

private lemma eval_iter {h : X p} (hh : Gauge h) (hs : ‖h - 1‖ < 1) (r : ℕ)
    (z : ℂ_[p]) (hz : ‖z‖ ≤ 1) :
    evalH h (z ^ (p ^ r)) (norm_pow_le_one z hz _) *
      frobMatIter (one_lt_dworkRadiusQ p 2 1) p (dworkFrobMatrixQ p 2 1 1) r z hz =
      frobMatIter (millK_gt p) p (mat h) r z hz *
        evalH h z hz := by
  induction r with
  | zero =>
    rw [frobMatIter_zero, frobMatIter_zero, one_mul, mul_one]
    exact evalH_congr h (by rw [pow_zero, pow_one]) _ _
  | succ r ih =>
    have he : z ^ (p ^ (r + 1)) = (z ^ (p ^ r)) ^ p := by rw [pow_succ, pow_mul]
    have hz' := norm_pow_le_one z hz (p ^ r)
    rw [frobMatIter_succ, frobMatIter_succ, ← mul_assoc, evalH_congr h he _ (norm_pow_le_one _ hz' p),
      eval_step hh hs _ hz', mul_assoc, ih, mul_assoc]

private lemma trace_conjugate {R : Type*} [CommRing R] {U B C : Matrix (Fin 3) (Fin 3) R}
    (hu : IsUnit U) (he : U * B = C * U) : Matrix.trace B = Matrix.trace C := by
  obtain ⟨u, rfl⟩ := hu
  calc
    _ = Matrix.trace (↑(u⁻¹) * (↑u * B)) := by rw [← mul_assoc, Units.inv_mul, one_mul]
    _ = _ := by rw [he, Matrix.trace_mul_comm, mul_assoc, Units.mul_inv, mul_one]

private lemma iter_trace {h : X p} (hh : Gauge h) (hs : ‖h - 1‖ < 1) (r : ℕ)
    (z : ℂ_[p]) (hz : ‖z‖ ≤ 1) (he : z ^ (p ^ r) = z) :
    Matrix.trace (frobMatIter (millK_gt p) p (mat h) r z hz) =
      Matrix.trace (frobMatIter (one_lt_dworkRadiusQ p 2 1) p (dworkFrobMatrixQ p 2 1 1) r z hz) := by
  have hu : IsUnit (evalH h z hz) :=
    (H_unit hh hs).map (TateDisk.eval z ((hz.trans (millK_gt p).le).trans (kr_le_rad p))).mapMatrix
  symm
  apply trace_conjugate hu
  exact (congrArg (fun X => X * _) (evalH_congr h he _ hz).symm).trans (eval_iter hh hs r z hz)

private lemma dworkFrobMatrixQ_eval_congr (p m : ℕ) [Fact p.Prime] (s : ℤˣ)
    {D₁ D₂ : ℕ} (hD : D₁ = D₂) (z : ℂ_[p]) (hz : ‖z‖ ≤ 1) :
    (dworkFrobMatrixQ p m s D₁).map
        (TateDisk.eval z (hz.trans (one_lt_dworkRadiusQ p m D₁).le)) =
      (dworkFrobMatrixQ p m s D₂).map
        (TateDisk.eval z (hz.trans (one_lt_dworkRadiusQ p m D₂).le)) := by
  subst hD; rfl

theorem mat_trace {h : X p} (hh : Gauge h) (hs : ‖h - 1‖ < 1)
    {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) (a : (FqSubfield p d m)ˣ) :
    Matrix.trace (frobMatIter (millK_gt p) p (mat h) (d*m)
      (teichLift p (a : FqSubfield p d m).1) (norm_teichLift_le_one _)) =
      AddChar.hyperKloostermanSum (canonicalAddChar p d m (dworkTheta p 1) dworkTheta_one_pow_p) 3 a := by
  have hf := (mem_fqSubfield_of_pos hd hm).mp (a : FqSubfield p d m).2
  have hdm : 1 ≤ d*m := Nat.mul_pos hd hm
  rw [iter_trace hh hs (d*m) _ _ (teichLift_pow_eq_self hdm hf)]
  have he := frobMatIter_dworkFrobMatrixQ_eq p 2 1 (le_refl 1) (d*m) hdm
    (teichLift p (a : FqSubfield p d m).1) (norm_teichLift_le_one _)
  rw [pow_one, dworkFrobMatrixQ_eval_congr p 2 1 (one_mul (d*m)) _ (norm_teichLift_le_one _)] at he
  rw [he, trace_dworkFrobMatrixQ_eval_teichLift (by decide : 1 ≤ 2) 1 hd hm a,
    neg_sq, one_pow, one_mul]
  rfl

end Kl3Mill.Linear
end
