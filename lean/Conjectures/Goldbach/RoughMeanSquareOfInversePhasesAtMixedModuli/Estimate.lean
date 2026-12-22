import Conjectures.Goldbach.RoughMeanSquareOfInversePhasesAtMixedModuli.Phase
import Conjectures.Goldbach.RoughMeanSquareOfInversePhasesAtMixedModuli.Growth
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.IncompleteKloosterman
open Finset BettinChandee
noncomputable section
open scoped ComplexConjugate
namespace Mixed

def rhs (q X W : ℕ) (u v : Pt) : ℝ :=
  (X:ℝ)*Real.sqrt q + (W:ℝ)*Nat.gcd (delta u v) q / q
lemma reindex {M : Type} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∑ i ∈ range n, f (i+1) = ∑ i ∈ Icc 1 n, f i := by
  rw [← Ico_add_one_right_eq_Icc,sum_Ico_eq_sum_range,Nat.add_sub_cancel]
  simp only [add_comm 1]

variable {q N X W : ℕ} {u v : Pt}
set_option maxHeartbeats 1500000 in
lemma short {C t : ℝ} (hC : 0 < C) (ht : 0 < t)
    (b : ∀ m : ℕ, 1 ≤ m → (m.divisors.card:ℝ) ≤ C*(m:ℝ)^t)
    (hq : 1 ≤ q) (hX : 1 ≤ X) (hc : q.Coprime N)
    (a : 1 ≤ u.1) (a' : u.1 ≤ X) (c : 1 ≤ v.1) (c' : v.1 ≤ X)
    (hu : proper q u) (hv : proper q v) (n : ℕ) (hn : n ≤ W) :
    ‖∑ i ∈ range n, osc (pairq q u v) (coeff q N u v) (i+1)‖ ≤
    factor C t * ((q:ℝ)*X)^(6*t) * rhs q X W u v := by
  let Q := pairq q u v
  let A := coeff q N u v
  have hQ : 1 ≤ Q := Nat.mul_le_mul (Nat.mul_le_mul a c) hq
  have hsq : Q ≤ X^2*q := by
    rw [pow_two]
    exact Nat.mul_le_mul_right q (Nat.mul_le_mul a' c')
  have bound := incomplete_kloosterman_basic 1 n Q hQ A
  rw [Nat.add_sub_cancel,sum_filter] at bound
  rw [reindex (osc (pairq q u v) (coeff q N u v))]
  refine le_trans bound ?_
  have F := frequency (W := W) (Nat.mul_le_mul a c) hq (Q := Q) rfl
    (reduceGcd hq hc a c hu hv) hn
  have Y : 1 ≤ (q:ℝ)*X := by exact_mod_cast (show 1 ≤ q*X from Nat.mul_le_mul hq hX)
  have Y2 : (Q:ℝ) ≤ ((q:ℝ)*X)^2 := by
    have H : X^2*q ≤ (q*X)^2 := by
      rw [mul_pow,mul_comm (q^2)]
      exact Nat.mul_le_mul_left _ (show q ≤ q^2 by nlinarith)
    exact_mod_cast hsq.trans H
  have P : 0 ≤ rhs q X W u v := by unfold rhs;positivity
  have G := grow hC ht b hQ Y Y2
  refine le_trans ?_ (mul_le_mul_of_nonneg_right G P)
  have ln := Real.log_nonneg (by exact_mod_cast hQ : (1:ℝ) ≤ Q)
  unfold loss
  rw [add_mul]
  have U : (X:ℝ)*Real.sqrt q ≤ rhs q X W u v := le_add_of_nonneg_right (by positivity)
  have V : (W:ℝ)*Nat.gcd (delta u v) q / q ≤ rhs q X W u v :=
    le_add_of_nonneg_left (by positivity)
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left ((rootBound hsq).trans U) (by positivity))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (F.trans V) (by positivity)

end Mixed
