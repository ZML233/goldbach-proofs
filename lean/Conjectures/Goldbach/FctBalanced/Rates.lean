import Conjectures.Goldbach.FctBalanced.Payment

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Conjectures.Erdos.Oai14OrderTriple (OpenAI NumberTheory).
The short square profile has multiplicity two on [1,2) and one on [2,3).
-/
noncomputable section
namespace SquareProfile
open OrderTriple Real
open OAI.NumberTheory.Beal

variable {p : Nat.Primes} {t : PadicAlgCl p.val} {c d : ℝ}

private lemma log250d189 : 279713901/1000000000 ≤ log ((250:ℝ)/189) := by
  simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
    (enclose 250 189 279713901 279713904 (by decide) (by decide +kernel)).1

private lemma log50d27 : 616186138/1000000000 ≤ log ((50:ℝ)/27) := by
  simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
    (enclose 50 27 616186138 616186141 (by decide) (by decide +kernel)).1

theorem value_short :
    7/6*0.36572 ≤ income 0 (63/100) 1 (5/6) := by
  rw [income,cut_eval (z:=250/189),cut_eval (z:=50/27),cut_eval (z:=2)] <;> norm_num
  linarith only [log_two_lt_d9,log_two_gt_d9,log_three_lt_d9,log250d189,log50d27]

lemma Chart.short (h : Chart t 0 c d) (hc : 0 ≤ c)
    (hd : c*(5/6) ≤ d) : Gain p t (c*0.36572) :=
  h.rate hc (by norm_num) hd (by norm_num) value_short

private lemma log50d33 : 415515442/1000000000 ≤ log ((50:ℝ)/33) := by
  simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
    (enclose 50 33 415515442 415515445 (by decide) (by decide +kernel)).1

private lemma log25d11 : 820980551/1000000000 ≤ log ((25:ℝ)/11) := by
  simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
    (enclose 25 11 820980551 820980554 (by decide) (by decide +kernel)).1

theorem value_long :
    7/6*0.18061 ≤ income (log 2/2) (11/25) 1 (2/3) := by
  rw [income,cut_eval (z:=50/33),cut_eval (z:=2),cut_eval (z:=25/11)] <;> norm_num
  linarith only [log_two_lt_d9,log_two_gt_d9,log_three_lt_d9,log50d33,log25d11]

lemma Chart.long (h : Chart t (log 2/2) c d) (hc : 0 ≤ c)
    (hd : c*(2/3) ≤ d) : Gain p t (c*0.18061) :=
  h.rate hc (by norm_num) hd (by norm_num) value_long

private lemma log100d81 : 210721030/1000000000 ≤ log ((100:ℝ)/81) := by
  simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
    (enclose 100 81 210721030 210721033 (by decide) (by decide +kernel)).1

theorem value_short3 :
    7/6*0.32369 ≤ income 0 (27/50) 1 (2/3) := by
  rw [income,cut_eval (z:=100/81),cut_eval (z:=2),cut_eval (z:=2)] <;> norm_num
  linarith only [log_two_lt_d9,log_two_gt_d9,log_three_lt_d9,log100d81]

lemma Chart.short3 (h : Chart t 0 c d) (hc : 0 ≤ c)
    (hd : c*(2/3) ≤ d) : Gain p t (c*0.32369) :=
  h.rate hc (by norm_num) hd (by norm_num) value_short3

private lemma log10d9 : 105360514/1000000000 ≤ log ((10:ℝ)/9) := by
  simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
    (enclose 10 9 105360514 105360517 (by decide) (by decide +kernel)).1

private lemma log20d9 : 798507695/1000000000 ≤ log ((20:ℝ)/9) := by
  simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
    (enclose 20 9 798507695 798507698 (by decide) (by decide +kernel)).1

theorem value_short2 :
    7/6*0.27450 ≤ income 0 (9/20) 1 (1/2) := by
  rw [income,cut_eval (z:=10/9),cut_eval (z:=2),cut_eval (z:=20/9)] <;> norm_num
  linarith only [log_two_lt_d9,log_two_gt_d9,log_three_lt_d9,log10d9,log20d9]

lemma Chart.short2 (h : Chart t 0 c d) (hc : 0 ≤ c)
    (hd : c*(1/2) ≤ d) : Gain p t (c*0.27450) :=
  h.rate hc (by norm_num) hd (by norm_num) value_short2

private lemma log25d19 : 274436844/1000000000 ≤ log ((25:ℝ)/19) := by
  simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
    (enclose 25 19 274436844 274436847 (by decide) (by decide +kernel)).1

private lemma log50d19 : 967584025/1000000000 ≤ log ((50:ℝ)/19) := by
  simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
    (enclose 50 19 967584025 967584028 (by decide) (by decide +kernel)).1

theorem value_long2 :
    7/6*0.15128 ≤ income (log 2/2) (19/50) 1 (1/2) := by
  rw [income,cut_eval (z:=25/19),cut_eval (z:=2),cut_eval (z:=50/19)] <;> norm_num
  linarith only [log_two_lt_d9,log_two_gt_d9,log_three_lt_d9,log25d19,log50d19]

lemma Chart.long2 (h : Chart t (log 2/2) c d) (hc : 0 ≤ c)
    (hd : c*(1/2) ≤ d) : Gain p t (c*0.15128) :=
  h.rate hc (by norm_num) hd (by norm_num) value_long2

private lemma log25d9 : 1021651246/1000000000 ≤ log ((25:ℝ)/9) := by
  simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
    (enclose 25 9 1021651246 1021651249 (by decide) (by decide +kernel)).1

theorem value_longLow :
    7/6*0.09758 ≤ income (log 2/2) (9/25) 1 (1/3) := by
  rw [income,cut_eval (z:=1),cut_eval (z:=2),cut_eval (z:=25/9)] <;> norm_num
  linarith only [log_two_lt_d9,log_two_gt_d9,log_three_lt_d9,log25d9]

lemma Chart.longLow (h : Chart t (log 2/2) c d) (hc : 0 ≤ c)
    (hd : c*(1/3) ≤ d) : Gain p t (c*0.09758) :=
  h.rate hc (by norm_num) hd (by norm_num) value_longLow


end SquareProfile
end
