import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
namespace Sharp
noncomputable def p (x : ℝ) := max x 0 ^ 2
lemma low {x : ℝ} (h : x ≤ 0) : p x = 0 := by simp [p,max_eq_right h]
lemma high {x : ℝ} (h : 0 ≤ x) : p x = x^2 := by simp [p,max_eq_left h]
lemma flip (e t : ℝ) :
    max (t+e) 0 ^ 2 - max (t-e) 0 ^ 2 =
    (t+e)^2 - 4 * p ((-t-e)/2) - 4 * p ((t-e)/2) := by
  have sc (x : ℝ) : max x 0 ^ 2 = 4 * p (x/2) := by
    rcases le_total x 0 with h|h
    · rw [max_eq_right h,low (by linarith : x/2 ≤ 0)]; ring
    · rw [max_eq_left h,high (by linarith : 0 ≤ x/2)]; ring
  rw [sc (t-e)]
  rcases le_total (t+e) 0 with h|h
  · rw [max_eq_right h,high (by linarith : 0 ≤ (-t-e)/2)]; ring
  · rw [max_eq_left h,low (by linarith : (-t-e)/2 ≤ 0)]; ring

lemma expand (a b c d e : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hcd : c ≤ d) (hde : d ≤ e) :
    let u := (a+b+c+d-e)/2
    (-([a,b,c,d,e].foldr
      (fun x (F : ℝ → ℝ) (t : ℝ) => F (t+x) - F (t-x))
      (fun t : ℝ => (max t 0)^2) 0)) =
      8*(p u- p (u-a)- p (u-b)- p (u-c)- p (u-d)+ p (u-a-b)) := by
  intro u
  have h : u ≤ (a+b+c)/2 := by unfold u;linarith
  let k := p (u) - p (u-a) - p (u-b) + p (u-a-b) - p (u-c) + p (u-a-c) + p (u-b-c) - p (u-a-b-c) - p (u-d) + p (u-a-d) + p (u-b-d) - p (u-a-b-d) + p (u-c-d) - p (u-a-c-d) - p (u-b-c-d) + p (u-a-b-c-d)
  trans 8*k
  · simp only [List.foldr,flip e]
    unfold k u
    ring_nf
    all_goals ring
  · unfold k
    rw [low (by linarith : u-a-c ≤ 0),
        low (by linarith : u-b-c ≤ 0),
        low (by linarith : u-a-b-c ≤ 0),
        low (by linarith : u-a-d ≤ 0),
        low (by linarith : u-b-d ≤ 0),
        low (by linarith : u-a-b-d ≤ 0),
        low (by linarith : u-c-d ≤ 0),
        low (by linarith : u-a-c-d ≤ 0),
        low (by linarith : u-b-c-d ≤ 0),
        low (by linarith : u-a-b-c-d ≤ 0)]
    ring
end Sharp
open Sharp
