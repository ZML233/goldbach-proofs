import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.MillPair
import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.MillPowers
import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.MillAPI

/- Adapted from PrimeGap186Kloosterman2Correlation, PairTeichAux and PairTeich.
   Based on gfhdhytghd and Google DeepMind formal-papers, Apache-2.0,
   via FriedlanderIwaniec1985Tau3Ap58over115, revision
   f4c721348ad9eaa771f94ca31ca511989fca50c4. -/
noncomputable section
namespace Kl3Mill.Nine
open Dwork Dwork.Birch
open Dwork.Birch.Pair
open scoped Kronecker Matrix.Norms.Elementwise

variable {p : ℕ} [Fact p.Prime] (r s : ℕ)

private lemma eval_scaled_eq {ρ : PosReal} (s : ℂ_[p]) (hs : ‖s‖ ≤ (millC p r).1)
    (z : ℂ_[p]) (hz : ‖z‖ ≤ (millD p).1) (f : TateDisk p ρ) (u : TateDisk p (millC p r))
    (hf : Decays (millD p) (scaled u f)) {x : ℂ_[p]} (hx : ‖x‖ ≤ ρ.1)
    (he : TateDisk.eval s hs u * z = x) :
    TateDisk.eval z hz (specialization s hs (scaled u f) hf) =
      TateDisk.eval x hx f := by
  subst x
  exact eval_scaled _ _ _ _ _ _ _ _

variable (seed : MillSeed p)

def orbitCoeff (a b z : ℂ_[p]) (hz : ‖z‖ ≤ 1) (i : ℕ) : Moving.Coeff p :=
  evalCoeff r s seed.theta seed.K (a^(p^i)) (b^(p^i)) (z^(p^i)) (Moving.norm_pow_le z hz _)

variable (hr : 1 ≤ r) (hs : s ≤ r)
    {a b : ℂ_[p]} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
include hr hs ha hb

private lemma diskM_apply (z : ℂ_[p]) (hz : ‖z‖ ≤ 1) (i j : I9) :
    Moving.diskM (decay r s seed.theta seed.K hr hs ha hb z hz) i j =
      specialization z (hz.trans (millC_gt p r).le) _
        (series_decays r s seed.theta seed.K hr hs ha hb i j) := by
  apply TateDisk.ext
  intro n
  rw [Moving.coeff_diskM]
  rfl

private lemma evalM_pull (z w : ℂ_[p]) (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    {x y : ℂ_[p]} (hx : ‖x‖ ≤ (millK p).1) (hy : ‖y‖ ≤ (millK p).1)
    (hex : a * z ^ r * w = x) (hey : b * z ^ s * w = y) :
    Moving.evalM (evalCoeff r s seed.theta seed.K a b z hz) w =
      TateDisk.eval w (hw.trans (millD_gt p).le) seed.theta •
        (seed.K.map (TateDisk.eval x hx) ⊗ₖ seed.K.map (TateDisk.eval y hy)) := by
  ext i j
  rw [← Moving.eval_diskM (decay r s seed.theta seed.K hr hs ha hb z hz) _ hw,
    diskM_apply r s seed hr hs ha hb]
  let hθ := scaled_theta r seed.theta
  let h₁ := scaled_var r r hr le_rfl ha (seed.K i.1 j.1)
  let h₂ := scaled_var r s hr hs hb (seed.K i.2 j.2)
  let hrc := hz.trans (millC_gt p r).le
  let hrd := hw.trans (millD_gt p).le
  change TateDisk.eval w hrd (specialization z hrc _ (hθ.mul (h₁.mul h₂))) =
      TateDisk.eval w hrd seed.theta * (TateDisk.eval x hx (seed.K i.1 j.1) *
        TateDisk.eval y hy (seed.K i.2 j.2))
  rw [specialization_mul z hrc hθ (h₁.mul h₂), specialization_mul z hrc h₁ h₂,
    map_mul, map_mul, eval_scaled_eq r z hrc w hrd seed.theta 1 hθ hrd (by simp),
    eval_scaled_eq r z hrc w hrd _ _ h₁ hx (by simpa [smul_eq_mul] using hex),
    eval_scaled_eq r z hrc w hrd _ _ h₂ hy (by simpa [smul_eq_mul] using hey)]

theorem evalH_pull (z w : ℂ_[p]) (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    {x y : ℂ_[p]} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hex : a * z ^ r * w = x) (hey : b * z ^ s * w = y) (l : ℕ) :
    Moving.evalH (orbitCoeff r s seed a b z hz) l w =
      (∏ i ∈ Finset.range l, TateDisk.eval (w ^ (p ^ i))
        ((Moving.norm_pow_le w hw _).trans (millD_gt p).le) seed.theta) •
        (frobMatIter (millK_gt p) p seed.K l x hx ⊗ₖ
          frobMatIter (millK_gt p) p seed.K l y hy) := by
  induction l with
  | zero =>
    simp only [Moving.evalH_zero, frobMatIter_zero, Finset.range_zero, Finset.prod_empty,
      Matrix.one_kronecker_one, one_smul]
  | succ l ih =>
    have hx' := (Moving.norm_pow_le x hx (p^l)).trans (millK_gt p).le
    have hy' := (Moving.norm_pow_le y hy (p^l)).trans (millK_gt p).le
    have h₁ : a^(p^l) * (z ^ (p ^ l)) ^ r * (w ^ (p ^ l)) = x ^ (p ^ l) := by
      rw [pull_pow, ← mul_pow, hex]
    have h₂ : b^(p^l) * (z ^ (p ^ l)) ^ s * (w ^ (p ^ l)) = y ^ (p ^ l) := by
      rw [pull_pow, ← mul_pow, hey]
    rw [Moving.evalH_succ, ih, frobMatIter_succ, frobMatIter_succ, orbitCoeff,
      evalM_pull r s seed hr hs (norm_power ha _) (norm_power hb _) _ _
        (Moving.norm_pow_le z hz _) (Moving.norm_pow_le w hw _) hx' hy' h₁ h₂,
      Finset.prod_range_succ, smul_mul_assoc, mul_smul_comm, smul_smul,
      mul_comm (TateDisk.eval _ _ seed.theta), Matrix.mul_kronecker_mul]

omit ha hb in
theorem eval_teich {d l : ℕ} (hd : 1 ≤ d) (hl : 1 ≤ l)
    (u v z : (FqSubfield p d l)ˣ) :
    (∑ j : (FqSubfield p d l)ˣ, Matrix.trace
      (Moving.evalH (orbitCoeff r s seed (liftU u) (liftU v) (liftU z) (norm_liftU z).le)
        (d*l) (liftU j))) =
      Dwork.Birch.B (canonicalAddChar p d l (dworkTheta p 1) dworkTheta_one_pow_p)
        (u * z ^ r) (v * z ^ s) := by
  unfold Dwork.Birch.B
  refine Finset.sum_congr rfl fun j _ => ?_
  let x := u * z ^ r * j
  let y := v * z ^ s * j
  rw [evalH_pull r s seed hr hs (norm_liftU u) (norm_liftU v) _ _
      (norm_liftU z).le (norm_liftU j).le (norm_liftU x).le (norm_liftU y).le
      (liftU_prod u z j r) (liftU_prod v z j s),
    Matrix.trace_smul, Matrix.trace_kronecker]
  unfold liftU
  rw [seed.K_trace hd hl x, seed.K_trace hd hl y, smul_eq_mul,
    seed.prod_theta hd hl (j : FqSubfield p d l), mul_assoc]

end Kl3Mill.Nine
end
