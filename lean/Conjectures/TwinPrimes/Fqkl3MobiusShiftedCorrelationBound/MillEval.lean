import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.MillProject
import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.MillApply
import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.MillTeich

/- Adapted from PrimeGap186Kloosterman2Correlation.PairTrace and JApply.
   Based on gfhdhytghd and Google DeepMind formal-papers, Apache-2.0,
   via FriedlanderIwaniec1985Tau3Ap58over115 at f4c721348ad9eaa771f94ca31ca511989fca50c4. -/
noncomputable section
namespace Kl3Mill.Nine
open Dwork Dwork.Birch
open scoped Matrix.Norms.Elementwise

variable {p : ℕ} [Fact p.Prime] (r s : ℕ) (seed : MillSeed p)

def atJ (a b z : ℂ_[p]) : Moving.Block p :=
  (dworkGamma p)⁻¹ • J9 (dworkGamma p ^ 2 * a * z ^ r) (dworkGamma p ^ 2 * b * z ^ s)

theorem atJ_left (a b z : ℂ_[p]) : atJ r s a b z * atD r s a b z = 1 := by
  rw [atJ, atD, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    inv_mul_cancel₀ (JDisk.gamma_ne p), one_smul, J9_mul_R9]

theorem atJ_right (a b z : ℂ_[p]) : atD r s a b z * atJ r s a b z = 1 := by
  rw [atJ, atD, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    mul_inv_cancel₀ (JDisk.gamma_ne p), one_smul, R9_mul_J9]

theorem A9Term_eval (a b z : ℂ_[p]) (hz : ‖z‖ ≤ 1) (k : ℕ) :
    (A9Term r s seed a b k).map (TateDisk.eval z (hz.trans (millC_gt p r).le)) =
      JDisk.C N9 (atJ r s (a^p) (b^p) (z^p)) k *
        Moving.single (evalCoeff r s seed.theta seed.K a b z hz) k 0 := by
  rw [A9Term, Matrix.map_mul, Moving.single_apply, ite_eq_left (Nat.zero_le _), Nat.sub_zero,
    atJ, ← row9_eval r s (a^p) (b^p) (z ^ p)
      ((Moving.norm_pow_le z hz _).trans (millB_gt p r).le)]
  congr 1
  apply Matrix.ext
  intro i j
  exact Moving.eval_frob p (Fact.out : p.Prime).pos z (hz.trans (millC_gt p r).le)
    (row9 r s (a^p) (b^p) k i j)

theorem A9_eval (hr : 1 ≤ r) (hs : s ≤ r)
    {a b : ℂ_[p]} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (z : ℂ_[p]) (hz : ‖z‖ ≤ 1) :
    (A9 r s seed a b).map (TateDisk.eval z (hz.trans (millC_gt p r).le)) =
      JDisk.U N9 (atJ r s (a^p) (b^p) (z^p))
        (Moving.single (evalCoeff r s seed.theta seed.K a b z hz)) 0 := by
  let e := TateDisk.eval z (p := p) (hz.trans (millC_gt p r).le)
  have h : HasSum (fun k => (A9Term r s seed a b k).map e) ((A9 r s seed a b).map e) := by
    refine hasSum_entry.mpr fun i j => ?_
    exact (summable_A9Term r s seed hr hs ha hb i j).hasSum.map e
      (continuous_contract _ (TateDisk.norm_eval_le _ _))
  unfold JDisk.U
  exact h.tsum_eq.symm.trans (tsum_congr (A9Term_eval r s seed a b z hz))

theorem orbit_eval (hr : 1 ≤ r) (hs : s ≤ r) {d l : ℕ} (hd : 1 ≤ d) (hl : 1 ≤ l)
    (a b z : ℂ_[p]) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hz : ‖z‖ ≤ 1)
    (ea : a ^ (p ^ (d*l)) = a) (eb : b ^ (p ^ (d*l)) = b) (ez : z ^ (p ^ (d*l)) = z) :
    Matrix.trace (orbitNine (millC_gt p r) (A9 r s seed) a b z hz (d*l)) =
      - ∑ j : (FqSubfield p d l)ˣ,
        Matrix.trace (Moving.evalH (orbitCoeff r s seed a b z hz) (d*l) (liftU j)) := by
  let D := fun i : ℕ => atD r s (a^(p^i)) (b^(p^i)) (z^(p^i))
  let J := fun i : ℕ => atJ r s (a^(p^i)) (b^(p^i)) (z^(p^i))
  let c := orbitCoeff r s seed a b z hz
  have hstep : Moving.Step c D := by
    intro i
    dsimp only [D, c, orbitCoeff]
    rw [pow_succ p i, pow_mul, pow_mul, pow_mul]
    exact step r s seed _ _ _ _
  refine Moving.orbit_trace (A := orbitNine (millC_gt p r) (A9 r s seed) a b z hz)
    (J := J) hstep ?_ ?_ (fun i => atJ_left r s _ _ _) (fun i => atJ_right r s _ _ _)
    rfl ?_ hd hl ?_ ?_
  · intro i
    exact decay r s seed.theta seed.K hr hs (norm_power ha _) (norm_power hb _)
      _ (Moving.norm_pow_le z hz _)
  · intro i
    exact norm_inv_eval r s hr hs (norm_power ha _) (norm_power hb _) (Moving.norm_pow_le z hz _)
  · intro i
    rw [orbitNine, A9_eval r s seed hr hs (norm_power ha _) (norm_power hb _)]
    dsimp only [J]
    rw [pow_succ p i, pow_mul, pow_mul, pow_mul]
    rfl
  · simp only [D, ea, eb, ez, pow_zero, pow_one]
  · simp only [J, ea, eb, ez, pow_zero, pow_one]

end Kl3Mill.Nine
end
