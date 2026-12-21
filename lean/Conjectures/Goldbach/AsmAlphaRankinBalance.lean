import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open Real Set
namespace Balance
noncomputable def F (a : ℝ) := 2 - a + a * log (a / 2)
noncomputable def G (a : ℝ) := (a * log a - a + 1) / 2

lemma sec {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hne : x ≠ y) :
    x * (log y - log x) < y - x := by
  have h := log_lt_sub_one_of_pos (div_pos hy hx)
    (fun e => hne ((div_eq_one_iff_eq hx.ne').mp e).symm)
  rw [log_div hy.ne' hx.ne'] at h
  have t := mul_lt_mul_of_pos_left h hx
  rwa [mul_sub x (y/x),mul_div_cancel₀ _ hx.ne',mul_one] at t

lemma mono {x y : ℝ} (hx : 1 ≤ x) (hy : y ≤ 2) (h : x < y) :
    F y < F x ∧ G x < G y := by
  have xp : 0 < x := by linarith
  have yp : 0 < y := by linarith
  have e := log_nonpos (by positivity : 0 ≤ y/2) (by linarith)
  rw [log_div yp.ne' (by norm_num)] at e
  constructor
  · unfold F
    rw [log_div xp.ne' (by norm_num),log_div yp.ne' (by norm_num)]
    linarith only [sec xp yp h.ne, mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h.le) e]
  · unfold G
    linarith only [sec yp xp h.ne',mul_nonneg (sub_nonneg.mpr h.le) (log_nonneg hx)]

set_option maxHeartbeats 1000000 in
lemma lo : F (152961/100000) > G (152961/100000) ∧
    6024/100000 < G (152961/100000) := by
  have z := abs_log_sub_add_sum_range_le (x := -(2961/150000)) (by norm_num) 4
  rw [show (1:ℝ) - -(2961/150000) = (152961/100000)/(3/2) by norm_num,
    log_div (by norm_num) (by norm_num), log_div (by norm_num : (3:ℝ) ≠ 0) (by norm_num)] at z
  norm_num [Finset.sum_range_succ] at z
  unfold F G
  rw [log_div (by norm_num : (152961:ℝ)/100000 ≠ 0) (by norm_num)]
  constructor <;> linarith only [(abs_le.mp z).1,(abs_le.mp z).2,log_three_gt_d9,log_three_lt_d9,log_two_gt_d9,log_two_lt_d9]

set_option maxHeartbeats 1000000 in
lemma hi : F (152962/100000) < G (152962/100000) ∧
    G (152962/100000) < 6025/100000 := by
  have z := abs_log_sub_add_sum_range_le (x := -(2962/150000)) (by norm_num) 4
  rw [show (1:ℝ) - -(2962/150000) = (152962/100000)/(3/2) by norm_num,
    log_div (by norm_num) (by norm_num), log_div (by norm_num : (3:ℝ) ≠ 0) (by norm_num)] at z
  norm_num [Finset.sum_range_succ] at z
  unfold F G
  rw [log_div (by norm_num : (152962:ℝ)/100000 ≠ 0) (by norm_num)]
  constructor <;> linarith only [(abs_le.mp z).1,(abs_le.mp z).2,log_three_gt_d9,log_three_lt_d9,log_two_gt_d9,log_two_lt_d9]

end Balance
open Balance

theorem Conjectures.Goldbach.AsmAlphaRankinBalance : (by
  classical
  exact (
let f1 : Real → Real := fun a => 2 - a + a * Real.log (a / 2);
let f2 : Real → Real := fun a => (a * Real.log a - a + 1) / 2;
∃ aStar : Real,
  aStar ∈ Set.Ioo (1 : Real) 2 ∧
  f1 aStar = f2 aStar ∧
  (∀ a : Real, a ∈ Set.Icc (1 : Real) 2 → min (f1 a) (f2 a) ≤ min (f1 aStar) (f2 aStar)) ∧
  (∀ a : Real, a ∈ Set.Ioo (1 : Real) 2 → f1 a = f2 a → a = aStar) ∧
  (152961 : Real) / 100000 < aStar ∧ aStar < (152962 : Real) / 100000 ∧
  (6024 : Real) / 100000 < min (f1 aStar) (f2 aStar) ∧
  min (f1 aStar) (f2 aStar) < (6025 : Real) / 100000
)) := by
  classical
  let l : ℝ := 152961/100000
  let u : ℝ := 152962/100000
  have hl : 1 < l := by norm_num [l]
  have hu : u < 2 := by norm_num [u]
  have h : l ≤ u := by norm_num [l,u]
  have cont : ContinuousOn (fun x => G x - F x) (Icc l u) := by
    intro x hx
    have xp : 0 < x := by linarith [hx.1]
    unfold F G
    fun_prop (disch := positivity)
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc h cont
    (show (0:ℝ) ∈ Icc (G l-F l) (G u-F u) from
      ⟨sub_nonpos.mpr lo.1.le,sub_nonneg.mpr hi.1.le⟩)
  have eq : F x = G x := (sub_eq_zero.mp he).symm
  have xl : l < x := hx.1.lt_of_ne (fun e => lo.1.ne (by change G l = F l;rw [e,eq]))
  have xu : x < u := hx.2.lt_of_ne (fun e => hi.1.ne (by change F u = G u;rw [← e,eq]))
  have x1 := hl.trans xl
  have x2 := xu.trans hu
  refine ⟨x,⟨x1,x2⟩,eq,?_,?_,xl,xu,?_,?_⟩
  · intro a ha
    change min (F a) (G a) ≤ min (F x) (G x)
    rw [eq,min_self]
    rcases lt_trichotomy a x with t|rfl|t
    · exact (min_le_right _ _).trans (mono ha.1 x2.le t).2.le
    · exact min_le_right _ _
    · rw [← eq]
      exact (min_le_left _ _).trans (mono x1.le ha.2 t).1.le
  · intro a ha ea
    change F a = G a at ea
    rcases lt_trichotomy a x with t|t|t
    · obtain ⟨h1,h2⟩ := mono ha.1.le x2.le t
      linarith
    · exact t
    · obtain ⟨h1,h2⟩ := mono x1.le ha.2.le t
      linarith
  · change _ < min (F x) (G x)
    rw [eq,min_self]
    exact lo.2.trans (mono hl.le x2.le xl).2
  · change min (F x) (G x) < _
    rw [eq,min_self]
    exact (mono x1.le hu.le xu).2.trans hi.2
