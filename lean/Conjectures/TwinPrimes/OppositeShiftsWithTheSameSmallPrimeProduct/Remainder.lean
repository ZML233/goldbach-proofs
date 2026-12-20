import Mathlib
import Conjectures.TwinPrimes.OppositeShiftsWithTheSameSmallPrimeProduct.Weights

open Finset Filter KcShiftP71 KcShiftP71.TypeI
noncomputable section
namespace OppositeT75
section
variable {N : ℤ} {x : ℝ} {m : ℕ} {l : ℕ → ℝ} {A Q : Finset ℕ}

private lemma tail75 (hx : 1 ≤ x) (hb : supported75 x N A Q)
    (hA : A ⊆ Aset71 m l) (hcard : (A.card:ℝ) ≤ 2*x^(1/12:ℝ))
    (hlog : 4 * Real.log x ≤ x ^ (1/12:ℝ)) (z : ℝ) :
    |∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n => ¬ Nat.Prime n),
      ArithmeticFunction.vonMangoldt n * Rz z n * hits75 N A Q n| ≤ x ^ (2/3:ℝ) := by
  have hx' : 0 < x := by linarith
  have hL := Real.log_nonneg hx
  rw [abs_of_nonneg (sum_nonneg fun n _ => mul_nonneg (mul_nonneg
    ArithmeticFunction.vonMangoldt_nonneg (show 0 ≤ Rz z n by unfold Rz; split <;> norm_num))
      (hits75_bound hb hA n).1)]
  calc
    _ ≤ (A.card:ℝ) * (Chebyshev.psi x - Chebyshev.theta x) := by
      rw [← sum_nonprime_vonMangoldt, mul_sum]
      refine sum_le_sum fun n _ => ?_
      have hv : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
      have hr : Rz z n ≤ 1 := by unfold Rz; split <;> norm_num
      have hh := hits75_bound hb hA n
      rw [mul_comm (A.card : ℝ)]
      exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hv hr) hh.1).trans
        (mul_le_mul_of_nonneg_left hh.2 hv)
    _ ≤ (A.card:ℝ) * (2 * Real.sqrt x * Real.log x) :=
      mul_le_mul_of_nonneg_left (Chebyshev.psi_sub_theta_le hx) (by positivity)
    _ ≤ 2*x^(1/12:ℝ) * (2 * Real.sqrt x * Real.log x) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = x^(1/12:ℝ) * Real.sqrt x * (4 * Real.log x) := by ring
    _ ≤ x^(1/12:ℝ) * Real.sqrt x * x^(1/12:ℝ) := by gcongr
    _ = x ^ (2/3:ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx', ← Real.rpow_add hx']
      norm_num

private lemma prime75 (hx : 1 ≤ x) (hb : supported75 x N A Q) (z : ℝ)
    (hz : z < 4*x^(3/4:ℝ)) :
    ∑ n ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime,
      ArithmeticFunction.vonMangoldt n * Rz z n * hits75 N A Q n =
      ∑ a ∈ A, ∑ q ∈ Q, if Nat.Prime (nq N a q) then Real.log (nq N a q : ℝ) else 0 := by
  rw [← sum75 hx hb (fun n => if Nat.Prime n then Real.log (n:ℝ) else 0), sum_filter]
  refine sum_congr rfl fun n _ => ?_
  by_cases hp : n.Prime
  · rw [if_pos hp, if_pos hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
    by_cases hh : hits75 N A Q n = 0
    · simp [hh]
    · have hn := (hits75_support hb hh).1
      rw [Rz,if_pos (Or.inr (by rw [hp.minFac_eq]; exact hz.trans_le hn)), mul_one]
  · simp [hp]

lemma bridge75 (hx : 1 ≤ x) (hb : supported75 x N A Q)
    (hA : A ⊆ Aset71 m l) (hcard : (A.card:ℝ) ≤ 2*x^(1/12:ℝ))
    (hlog : 4 * Real.log x ≤ x ^ (1/12:ℝ)) (z : ℝ)
    (hz : z < 4*x^(3/4:ℝ)) :
    let U := x ^ (1/10:ℝ)
    |(∑ a ∈ A, ∑ q ∈ Q, if Nat.Prime (nq N a q) then Real.log (nq N a q : ℝ) else 0)
     - ∑ a ∈ A, ∑ q ∈ Q, Phi z U U (nq N a q)| ≤
      Vmass71 m l * |T3 ⌊x⌋₊ z U U (weight75 N m l A Q)| + x ^ (2/3:ℝ) := by
  intro U
  have h0 : 0 ≤ Vmass71 m l := by
    unfold Vmass71
    exact prod_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity
  by_cases hV : Vmass71 m l = 0
  · have he := Aset_empty_of_V_zero m l hV
    have ha := Finset.subset_empty.mp (he ▸ hA : A ⊆ ∅)
    simp only [ha, sum_empty, sub_zero, abs_zero, hV, zero_mul, zero_add]
    positivity
  let F := weight75 N m l A Q
  have hU : 1 ≤ U := Real.one_le_rpow hx (by norm_num)
  have hs : ∀ n, F n ≠ 0 → U < (n:ℝ) ∧ 1 ≤ n ∧ n ≤ ⌊x⌋₊ :=
    fun _ hn => state75 hx hb hn
  have h := congrArg (fun t => Vmass71 m l * t) (vaughanRough ⌊x⌋₊ z U U hU hU F hs)
  have hphi : Vmass71 m l * (T1 ⌊x⌋₊ z U F - T2 ⌊x⌋₊ z U U F) =
      ∑ a ∈ A, ∑ q ∈ Q, Phi z U U (nq N a q) := by
    rw [T1_sub_T2_eq _ _ _ _ _ (fun n hn => (hs n hn).2)]
    simp_rw [mul_comm (F _) (Phi _ _ _ _)]
    rw [← sum75 hx hb (Phi z U U)]
    exact scale75 hV (Phi z U U)
  rw [mul_add, hphi] at h
  unfold F at h
  rw [scale75 (x:=x) (N:=N) (A:=A) (Q:=Q) hV
    (fun n => ArithmeticFunction.vonMangoldt n * Rz z n)] at h
  rw [← sum_filter_add_sum_filter_not (Icc 1 ⌊x⌋₊) Nat.Prime, prime75 hx hb z hz] at h
  have hmain := tail75 hx hb hA hcard hlog z
  have eq : (∑ a ∈ A, ∑ q ∈ Q,
      if Nat.Prime (nq N a q) then Real.log (nq N a q : ℝ) else 0) -
      (∑ a ∈ A, ∑ q ∈ Q, Phi z U U (nq N a q)) =
      Vmass71 m l * T3 ⌊x⌋₊ z U U F -
        ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n => ¬ Nat.Prime n),
        ArithmeticFunction.vonMangoldt n * Rz z n * hits75 N A Q n := by
    linarith only [h]
  rw [eq]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg h0]
  exact add_le_add le_rfl hmain

end
end OppositeT75
end
