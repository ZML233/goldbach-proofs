import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Hybrid
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.CutBoxes

/- Adapted from WeakChenUnrestrictedComplementMass/ChenPackGeometry.lean
   (tazocin, Goldbach-Proofs contributors, Apache-2.0) and
   RoughSemiprimeJointTenth/RosserAllocation.lean (Goldbach-Proofs,
   Apache-2.0). Both parity tests imply the same quadratic budgets
   because the first bin is capped at half the residual level. -/
noncomputable section
namespace L2cCurve
open Finset Dyadic2k.RI
open ChenMass.Pack (bin tag bin_log bin_mono weight_eq)
open WangS1.Split (term acc mass acc_zero acc_succ term_out term_fin
  initial mem_initial acc_fin)
open JointTenth.Sort (marked prior_marked)
variable {d z g : ℝ} {k r D : ℕ} {u : Bool} {x : Fin r → ℕ}

theorem short_prefix (z : ℝ) (hk : (r+2)*200000 ≤ k) (hp : ∀ j, 0 < x j)
    (hD : (D:ℝ) ≤ (2^k:ℝ)^d)
    (I : Finset (Fin r)) (j : Fin r) (he : (∏ i ∈ I, x i) * x j ^ 2 < D) :
    (∑ i ∈ I, bin z k (x i)) + 2 * bin z k (x j) ≤ d + 1/200000 := by
  have hk0 : 0 < k := by omega
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hL : 0 < Real.log (2^k : ℝ) := by rw [Real.log_pow]; positivity
  have hc : I.card ≤ r := (card_le_univ I).trans_eq (Fintype.card_fin r)
  have hδ : ((I.card:ℝ)+2) * Real.log 2 ≤ (1/200000:ℝ) * Real.log (2^k:ℝ) := by
    have h₀ := (Nat.mul_le_mul_right 200000 (Nat.add_le_add_right hc 2)).trans hk
    have h' : ((I.card:ℝ)+2)*200000 ≤ (k:ℝ) := by exact_mod_cast h₀
    rw [Real.log_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) h2.le
  have hprod : 0 < (∏ i∈I,x i)*x j^2 :=
    Nat.mul_pos (prod_pos (fun i _ => hp i)) (pow_pos (hp j) 2)
  have h := Real.log_le_log (by exact_mod_cast hprod :
      (0 : ℝ) < (((∏ i∈I,x i)*x j^2:ℕ):ℝ)) ((Nat.cast_le.mpr he.le).trans hD)
  rw [Nat.cast_mul,Nat.cast_prod,Nat.cast_pow,
    Real.log_mul (by exact_mod_cast (prod_pos fun i (_ : i ∈ I) => hp i).ne')
      (by have := hp j; positivity),
    Real.log_prod (fun i _ => by exact_mod_cast (hp i).ne'),Real.log_pow,Real.log_rpow
      (by positivity)] at h
  have hh := sum_le_sum (fun i (_ : i ∈ I) => bin_log z hk0 (hp i))
  rw [← sum_mul,sum_add_distrib,sum_const,nsmul_eq_mul] at hh
  apply le_of_mul_le_mul_right _ hL
  push_cast at h
  linarith only [h,hh,hδ,bin_log z hk0 (hp j)]


theorem bin_budget (hg : 0 < g) (hk : (r+2)*200000 ≤ k) (hp : ∀ i, 0 < x i)
    (hD : (D:ℝ) ≤ (2^k:ℝ)^(g+0.000002)) (h : tupleRosserCut D u x) :
    ∀ i, acc (fun j => bin (cutR g) k (x j)) (List.finRange r) i +
      2 * term (fun j => bin (cutR g) k (x j)) (List.finRange r) i ≤ g + 0.00001 := by
  let v (i : Fin r) := bin (cutR g) k (x i)
  let xs := List.finRange r
  have hz : 0 < cutR g := lt_min (by norm_num) (by positivity)
  have hpos (i : ℕ) : 0 ≤ term v xs i := by
    by_cases hi : i < r
    · rw [show xs = List.finRange r by rfl,term_fin hi]
      exact le_min hz.le (by positivity)
    rw [show xs = List.finRange r by rfl,term_out (le_of_not_gt hi)]
  have hcap (i : ℕ) : term v xs i ≤ cutR g := by
    by_cases hi : i < r
    · rw [show xs = List.finRange r by rfl,term_fin hi]
      exact min_le_left _ _
    rw [show xs = List.finRange r by rfl,term_out (le_of_not_gt hi)]
    exact hz.le
  have hm : Antitone (term v xs) := by
    intro i j hij
    by_cases hj : j < r
    · rw [show xs = List.finRange r by rfl,term_fin hj,term_fin (hij.trans_lt hj)]
      exact bin_mono _ _ (h.1.antitone hij)
    rw [show xs = List.finRange r by rfl,term_out (le_of_not_gt hj)]
    exact hpos i
  have hc (i : ℕ) (hi : i < r) (ho : marked u i) :
      acc v xs i + 3 * term v xs i ≤ g + 0.00001 := by
    let j : Fin r := ⟨i,hi⟩
    have hj := h.2.2 j ho
    have he : Iic j = initial r (i+1) := by
      ext t
      rw [mem_Iic,mem_initial]
      exact (Nat.lt_succ_iff (m := t.val) (n := i)).symm
    rw [he] at hj
    have h₀ := short_prefix (cutR g) hk hp hD _ _ hj
    rw [← acc_fin (show i+1 ≤ r by omega),acc_succ,term_fin hi] at h₀
    rw [show xs = List.finRange r by rfl,term_fin hi]
    change acc v xs i + v j + 2 * v j ≤ _ at h₀
    change acc v xs i + 3 * v j ≤ _
    linarith
  change ∀ i, acc v xs i + 2 * term v xs i ≤ g + 0.00001
  intro i
  induction i with
  | zero =>
    rw [acc_zero]
    have h₁ : cutR g ≤ g/2 := min_le_right _ _
    linarith only [hcap 0,h₁]
  | succ i ih =>
    by_cases hi : i+1 < r
    · by_cases he : marked u (i+1)
      · linarith only [hc _ hi he,hpos (i+1)]
      rw [acc_succ]
      linarith only [hc i (by omega) (prior_marked he),hm (Nat.le_succ i)]
    rw [show xs = List.finRange r by rfl,term_out (le_of_not_gt hi),acc_succ]
    change acc v xs i + term v xs i + 2 * 0 ≤ g + 0.00001
    linarith only [hpos i,ih]

end L2cCurve
end
