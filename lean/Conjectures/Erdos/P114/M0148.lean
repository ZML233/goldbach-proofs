import Conjectures.Erdos.P114.M0129
noncomputable section
open Complex Metric Set Filter
open scoped Topology BigOperators
namespace EHP
theorem analytic_root_average_hasSum (m : ℕ) [NeZero m] (H : ℂ → ℂ)
    (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1)) (q : ℂ) (hq : ‖q‖ < 1) :
    HasSum (fun k : ℕ => q ^ (m*k) *
      (iteratedDeriv (m*k) H 0 / ((m*k).factorial : ℂ)))
      ((∑ ν : ZMod m, H (q * ZMod.stdAddChar ν)) / (m : ℂ)) := by
  classical
  let a : ℕ → ℂ := fun j => iteratedDeriv j H 0 / (j.factorial : ℂ)
  obtain ⟨r, hqr, hr1⟩ := exists_between hq
  have hr : 0 < r := (norm_nonneg q).trans_lt hqr
  have hs (ν : ZMod m) : HasSum (fun j => (q * ZMod.stdAddChar ν)^j * a j)
      (H (q * ZMod.stdAddChar ν)) := by
    apply analytic_taylor_hasSum_on_disk H r hr
      (hHa.mono (closedBall_subset_ball hr1))
    simpa only [norm_mul, AddChar.norm_apply, mul_one] using hqr
  have hsum := (hasSum_sum (s := Finset.univ) (fun ν _ => hs ν)).div_const (m : ℂ)
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hc (j : ℕ) (ν : ZMod m) : ZMod.stdAddChar ν ^ j =
      ZMod.stdAddChar ((j : ZMod m) * ν) := by
    simpa only [nsmul_eq_mul] using (AddChar.map_nsmul_eq_pow ZMod.stdAddChar j ν).symm
  have he (j : ℕ) :
      (∑ ν : ZMod m, (q * ZMod.stdAddChar ν)^j * a j) / (m : ℂ) =
        if m ∣ j then q^j * a j else 0 := by
    have hsum' : (∑ ν : ZMod m, (q * ZMod.stdAddChar ν)^j * a j) =
        (q^j * a j) * ∑ ν : ZMod m, ZMod.stdAddChar ((j : ZMod m) * ν) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ν hν
      rw [mul_pow, hc]
      ring
    rw [hsum', sum_stdAddChar_mul]
    simp only [ZMod.natCast_eq_zero_iff]
    split_ifs <;> simp [hm]
  have hf : HasSum (fun j : ℕ => if m ∣ j then q^j * a j else 0)
      ((∑ ν : ZMod m, H (q * ZMod.stdAddChar ν)) / (m : ℂ)) := by
    simpa only [he] using hsum
  have hinj : Function.Injective (fun k : ℕ => m*k) := fun i j hij =>
    mul_left_cancel₀ (NeZero.ne m) hij
  have hzero (j : ℕ) (hj : j ∉ range (fun k : ℕ => m*k)) :
      (if m ∣ j then q^j * a j else 0) = 0 := by
    have hd : ¬ m ∣ j := by
      rintro ⟨k, hk⟩
      exact hj ⟨k, hk.symm⟩
    simp only [ite_eq_right hd]
  have Hsum := (hinj.hasSum_iff hzero).mpr hf
  simpa only [Function.comp_def, dvd_mul_right, ite_true, a] using Hsum
theorem analytic_root_average_sub_one_hasSum (m : ℕ) [NeZero m] (H : ℂ → ℂ)
    (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1)) (hH0 : H 0 = 1)
    (q : ℂ) (hq : ‖q‖ < 1) :
    HasSum (fun k : ℕ => q ^ (m*(k+1)) *
      (iteratedDeriv (m*(k+1)) H 0 / ((m*(k+1)).factorial : ℂ)))
      ((∑ ν : ZMod m, H (q * ZMod.stdAddChar ν)) / (m : ℂ) - 1) := by
  simpa only [Finset.sum_range_one, mul_zero, pow_zero, iteratedDeriv_zero,
    hH0, Nat.factorial_zero, Nat.cast_one, div_one, mul_one] using
    (hasSum_nat_add_iff' 1).mpr (analytic_root_average_hasSum m H hHa q hq)
theorem positive_multiple_coefficient_energy (m : ℕ) (hm : 2 ≤ m) (a : ℕ → ℂ)
    (hs : Summable (fun k => ‖a (k+2)‖ ^ 2)) :
    Summable (fun k => ‖a (m*(k+1))‖ ^ 2) ∧
      (∑' k, ‖a (m*(k+1))‖ ^ 2) ≤ ∑' k, ‖a (k+2)‖ ^ 2 := by
  let f : ℕ → ℕ := fun k => m*(k+1)-2
  have hk (k : ℕ) : 2 ≤ m*(k+1) := by
    exact hm.trans (by simpa using Nat.mul_le_mul_left m (Nat.succ_le_succ (Nat.zero_le k)))
  have he (k : ℕ) : f k + 2 = m*(k+1) := Nat.sub_add_cancel (hk k)
  have hi : Function.Injective f := by
    intro i j hij
    have h := congrArg (fun k : ℕ => k+2) hij
    rw [he, he] at h
    exact Nat.add_right_cancel (mul_left_cancel₀ (by omega : m ≠ 0) h)
  have hsub : Summable (fun k => ‖a (m*(k+1))‖ ^ 2) := by
    simpa only [Function.comp_def, he] using hs.comp_injective hi
  refine ⟨hsub, ?_⟩
  exact Summable.tsum_le_tsum_of_inj f hi (fun k _ => sq_nonneg _)
    (fun k => by rw [he]) hsub hs
end EHP
