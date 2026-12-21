import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.MillCompanion

/- Weighted estimates on the linear Dwork module. The radius and the
   companion weight satisfy an exact equality, including at p = 3. -/
open Dwork
noncomputable section
namespace Kl3Mill.Linear
open TateDisk
variable {p : ℕ} [Fact p.Prime] {c : ℝ} {f : V p}

lemma Controlled.nonneg (hf : Controlled c f) : 0 ≤ c :=
  (mul_nonneg (norm_nonneg _) (pow_nonneg (W_pos p).le _)).trans (hf 0)

lemma Controlled.smul (hf : Controlled c f) (a : ℂ_[p]) : Controlled (‖a‖ * c) (a • f) := by
  intro i
  rw [Pi.smul_apply, norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf i) (norm_nonneg _)

private lemma norm_add (u v : Disk p) {w d : ℝ} (hw : 0 ≤ w)
    (hu : ‖u‖ * w ≤ d) (hv : ‖v‖ * w ≤ d) : ‖u + v‖ * w ≤ d := by
  refine (mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max u v) hw).trans ?_
  rwa [max_mul_of_nonneg _ _ hw, max_le_iff, and_iff_right hu]

lemma Controlled.theta (hf : Controlled c f) : Controlled (W p * c) (θ p f) := by
  have hD (i : Fin 3) : ‖D (f i)‖ * W p ^ i.val ≤ W p * c :=
    (mul_le_mul_of_nonneg_right (norm_D_le _) (pow_nonneg (W_pos p).le _)).trans
      ((hf i).trans (le_mul_of_one_le_left hf.nonneg (W_gt p).le))
  have hS (i : Fin 3) : ‖f i‖ * W p ^ (i.val+1) ≤ W p * c := by
    rw [pow_succ, ← mul_assoc, mul_comm _ (W p)]
    exact mul_le_mul_of_nonneg_left (hf i) (W_pos p).le
  intro i
  fin_cases i
  · change ‖θ p f 0‖ * W p ^ (0 : Fin 3).val ≤ _
    rw [θ₀]
    refine norm_add _ _ (pow_nonneg (W_pos p).le _) (hD 0) ?_
    change ‖_‖ * W p ^ 0 ≤ _
    rw [pow_zero, mul_one, norm_smul, norm_pow]
    refine (mul_le_mul_of_nonneg_left (norm_mul_le T (f 2)) (by positivity)).trans ?_
    rw [norm_T, ← mul_assoc, gamma_W, mul_comm]
    exact hS 2
  · change ‖θ p f 1‖ * W p ^ (1 : Fin 3).val ≤ _
    rw [θ₁]
    exact norm_add _ _ (pow_nonneg (W_pos p).le _) (hD 1) (hS 0)
  · change ‖θ p f 2‖ * W p ^ (2 : Fin 3).val ≤ _
    rw [θ₂]
    exact norm_add _ _ (pow_nonneg (W_pos p).le _) (hD 2) (hS 1)

lemma Controlled.step (hf : Controlled c f) (n : ℕ) :
    Controlled (W p * c) ((θ p - (n : EndV p)) f) := by
  intro i
  rw [sub_apply, ContinuousLinearMap.natCast_apply, Pi.sub_apply,
    Pi.smul_apply, ← Nat.cast_smul_eq_nsmul ℂ_[p], sub_eq_add_neg]
  refine norm_add _ _ (pow_nonneg (W_pos p).le _) (hf.theta i) ?_
  rw [norm_neg]
  exact ((hf.smul (n : ℂ_[p]) i)).trans (mul_le_mul_of_nonneg_right
    ((IsUltrametricDist.norm_natCast_le_one ℂ_[p] n).trans (W_gt p).le) hf.nonneg)

lemma Controlled.falling (hf : Controlled c f) (n : ℕ) :
    Controlled (W p ^ n * c) (fall (θ p) n f) := by
  induction n with
  | zero => simpa [fall] using hf
  | succ n ih =>
    rw [fall, pow_succ', mul_assoc, mul_apply_eq_comp]
    exact ih.step n

end Kl3Mill.Linear
end
