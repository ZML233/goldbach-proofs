import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.MillIter
import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.MillRadius
import Mathlib.Analysis.Matrix.Normed

/- Adapted from PrimeGap186Kloosterman2Correlation, IterBound and DiskFrobenius.
   Based on gfhdhytghd and Google DeepMind formal-papers, Apache-2.0,
   via FriedlanderIwaniec1985Tau3Ap58over115, revision
   f4c721348ad9eaa771f94ca31ca511989fca50c4. -/
noncomputable section
namespace Kl3Mill.Moving
open Dwork Dwork.Birch
open Filter Topology
open scoped Matrix.Norms.Elementwise


variable {p : ℕ} [Fact p.Prime]

def Decay (m : Coeff p) : Prop :=
  Tendsto (fun n => ‖m n‖ * (millD p).1 ^ n) atTop (𝓝 0)

variable {m : Coeff p} (hm : Decay m)

include hm in
lemma scalar_tends (i j : I9) :
    Tendsto (fun n => ‖m n i j‖ * (millD p).1 ^ n) atTop (𝓝 0) := by
  refine squeeze_zero (fun n => mul_nonneg (norm_nonneg _) (pow_nonneg (millD p).2.le _))
    (fun n => mul_le_mul_of_nonneg_right (Matrix.norm_apply_le_norm _)
      (pow_nonneg (millD p).2.le _)) hm

def diskM : Matrix I9 I9 (TateDisk p (millD p)) :=
  fun i j => TateDisk.ofFun (fun n => m n i j) (scalar_tends hm i j)

lemma coeff_diskM (i j : I9) (n : ℕ) :
    (diskM hm i j).coeff n = m n i j :=
  TateDisk.coeff_ofFun _ _ _

variable {a : ℕ → Coeff p} (ha : ∀ r, Decay (a r))

/-- At iteration r the radius is rd raised to the reciprocal of p^(r−1). -/
def diskH : (r : ℕ) → Matrix I9 I9 (TateDisk p (iterRadius (millD p) p r))
  | 0 => 1
  | r + 1 =>
    (diskM (ha r)).map
      ((TateDisk.frob (p ^ r) (Nat.pow_pos (Fact.out : p.Prime).pos)).comp
        (TateDisk.restrict (iterRadius_succ_pow_le (Fact.out : p.Prime).pos r))) *
      (diskH r).map (TateDisk.restrict (iterRadius_succ_le (millD_gt p) (Fact.out : p.Prime).pos r))

private lemma coeff_prod {ρ u v : PosReal} {q : ℕ} (hq : 0 < q)
    (hu : (PosReal.pow ρ q).1 ≤ u.1) (hv : ρ.1 ≤ v.1)
    (A : Matrix I9 I9 (TateDisk p u)) (B : Matrix I9 I9 (TateDisk p v))
    (a b : ℕ → Matrix I9 I9 ℂ_[p]) (ha : ∀ n i j, (A i j).coeff n = a n i j)
    (hb : ∀ n i j, (B i j).coeff n = b n i j) (n : ℕ) (i j : I9) :
    ((A.map ((TateDisk.frob q hq).comp (TateDisk.restrict hu)) *
      B.map (TateDisk.restrict hv)) i j).coeff n =
      (∑ de ∈ Finset.antidiagonal n, if q ∣ de.1 then a (de.1 / q) * b de.2 else 0) i j := by
  rw [Matrix.mul_apply, TateDisk.coeff_sum, Matrix.sum_apply]
  simp only [TateDisk.coeff_mul, Matrix.map_apply, AlgHom.comp_apply,
    TateDisk.coeff_frob, TateDisk.coeff_restrict, ha, hb]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun de _ => ?_
  by_cases hd : q ∣ de.1
  · simp only [hd, ite_true, Matrix.mul_apply]
  · simp [hd]

lemma diskH_zero : diskH ha 0 = 1 := rfl

lemma diskH_succ (r : ℕ) :
    diskH ha (r + 1) =
    (diskM (ha r)).map
      ((TateDisk.frob (p ^ r) (Nat.pow_pos (Fact.out : p.Prime).pos)).comp
        (TateDisk.restrict (iterRadius_succ_pow_le (Fact.out : p.Prime).pos r))) *
      (diskH ha r).map
        (TateDisk.restrict (iterRadius_succ_le (millD_gt p) (Fact.out : p.Prime).pos r)) := rfl

lemma coeff_diskH (r n : ℕ) (i j : I9) :
    (diskH ha r i j).coeff n = H a r n i j := by
  induction r generalizing n i j with
  | zero =>
    rw [diskH_zero, H_zero, Matrix.one_apply]
    by_cases hi : i = j <;> by_cases hn : n = 0 <;>
      simp only [hi, hn, ite_true, ite_false, TateDisk.coeff_one, TateDisk.coeff_zero,
        Matrix.one_apply, Matrix.zero_apply]
  | succ r ih =>
    rw [diskH_succ, H_succ]
    exact coeff_prod _ _ _ _ _ _ _ (fun n i j => coeff_diskM (ha r) i j n) ih n i j

lemma H_bound (r n : ℕ) :
    ‖H a r n‖ * (iterRadius (millD p) p r).1 ^ n ≤ ‖diskH ha r‖ := by
  have h := pow_pos (iterRadius (millD p) p r).2 n
  refine (le_div_iff₀ h).mp ((Matrix.norm_le_iff (div_nonneg (norm_nonneg _) h.le)).mpr ?_)
  intro i j
  rw [← coeff_diskH ha]
  exact (le_div_iff₀ h).mpr (((diskH ha r i j).term_le_norm n).trans
    (Matrix.norm_apply_le_norm _))

lemma iterRadius_pow {r : ℕ} (hr : 1 ≤ r) :
    (iterRadius (millD p) p r).1 ^ (p ^ r) = (millE p).1 := by
  obtain _ | r := r
  · omega
  have hne : ((p ^ r : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  rw [pow_succ, pow_mul, iterRadius_val, Nat.add_sub_cancel, ← Real.rpow_natCast _ (p ^ r),
    ← Real.rpow_mul (millD p).2.le, inv_mul_cancel₀ hne, Real.rpow_one]
  rfl

include ha in
theorem T_bound {r : ℕ} (hr : 1 ≤ r) :
    ∃ c : ℝ, 0 < c ∧ ∀ i j, ‖T a r i j‖ * (millE p).1 ^ i ≤ c * (millD p).1 ^ j := by
  let R := iterRadius (millD p) p r
  let c := ‖diskH ha r‖ + 1
  have hc : 0 < c := add_pos_of_nonneg_of_pos (norm_nonneg _) one_pos
  refine ⟨c, hc, fun i j => ?_⟩
  by_cases hj : j ≤ p ^ r * i
  · rw [T, ite_eq_left hj, ← iterRadius_pow hr, ← pow_mul, ← Nat.sub_add_cancel hj,
      pow_add, ← mul_assoc, Nat.add_sub_cancel]
    have hle : ‖diskH ha r‖ ≤ c := le_add_of_nonneg_right zero_le_one
    exact mul_le_mul ((H_bound ha r _).trans hle)
      (pow_le_pow_left₀ R.2.le (iterRadius_le (millD_gt p) (Fact.out : p.Prime).pos _) _)
      (pow_nonneg R.2.le _) hc.le
  rw [T, ite_eq_right hj, norm_zero, zero_mul]
  exact mul_nonneg hc.le (pow_nonneg (millD p).2.le _)

end Kl3Mill.Moving
end
