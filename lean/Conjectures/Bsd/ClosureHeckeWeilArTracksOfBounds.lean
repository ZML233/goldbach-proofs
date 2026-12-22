import Mathlib

/- The error over an interval is at most its length times the decrease
in the tail mass. Bisection halves this estimate since the two decreases
telescope. No integrability assumption on the first moment is needed. -/
namespace TailGap
open MeasureTheory Set

def gap (s t x : ℝ) := max (x-s) 0 - max (x-t) 0

lemma limits {s t : ℝ} (h : s < t) (x : ℝ) :
    (Ioi t).indicator (fun _ => t-s) x ≤ gap s t x ∧
      gap s t x ≤ (Ioi s).indicator (fun _ => t-s) x := by
  simp only [indicator,gap,mem_Ioi]
  split_ifs <;> grind

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

lemma good {s t : ℝ} (h : s < t) : Integrable (gap s t) μ := by
  apply Integrable.of_bound (C:=t-s)
  · exact (show Continuous (gap s t) by unfold gap; fun_prop).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_le]
      unfold gap
      grind

lemma approx {s t : ℝ} (h : s < t) :
    (∫ x, gap s t x ∂μ) ∈ Icc (μ.real (Ioi t) * (t-s)) (μ.real (Ioi s) * (t-s)) := by
  have it (u : ℝ) := (integrable_const (μ:=μ) (t-s)).indicator (measurableSet_Ioi (a:=u))
  have l := integral_mono (it t) (good h) (fun x => (limits h x).1)
  have r := integral_mono (good h) (it s) (fun x => (limits h x).2)
  rw [integral_indicator_const _ measurableSet_Ioi, smul_eq_mul] at l r
  exact ⟨l,r⟩
end TailGap

open TailGap MeasureTheory Set in
theorem Conjectures.Bsd.ClosureHeckeWeilArTracksOfBounds : (by classical exact ∀ {μ : MeasureTheory.Measure ℝ} [MeasureTheory.IsFiniteMeasure μ] {C : ℝ → ℝ}, (∀ s t : ℝ, s < t → (C s - C t) / (t - s) ∈ Set.Icc (μ.real (Set.Ioi t)) (μ.real (Set.Ioi s))) → ∀ s t : ℝ, s < t → C s - C t = ∫ x, (max (x - s) 0 - max (x - t) 0) ∂μ) := by
  intro μ _ C H s t h
  let R := fun a b => C a - C b - ∫ x, gap a b x ∂μ
  have control (n : ℕ) (a b : ℝ) (hab : a < b) :
      |R a b| * 2^n ≤ (μ.real (Ioi a) - μ.real (Ioi b)) * (b-a) := by
    induction n generalizing a b with
    | zero =>
      obtain ⟨l,u⟩ := H a b hab
      have xl := (le_div_iff₀ (sub_pos.mpr hab)).mp l
      have xu := (div_le_iff₀ (sub_pos.mpr hab)).mp u
      obtain ⟨y,z⟩ := approx (μ:=μ) hab
      rw [pow_zero,mul_one,abs_le]
      unfold R
      constructor <;> linarith only [xl,xu,y,z]
    | succ n ih =>
      let m := (a+b)/2
      have i : a < m := by unfold m; linarith
      have j : m < b := by unfold m; linarith
      have sum : R a b = R a m + R m b := by
        have e : gap a b = fun x => gap a m x + gap m b x := by
          funext x; unfold gap; ring
        unfold R
        rw [e, integral_add (good i) (good j)]
        ring
      have p := ih _ _ i
      have q := ih _ _ j
      rw [sum,pow_succ]
      have tri := mul_le_mul_of_nonneg_right (abs_add_le (R a m) (R m b)) (show 0 ≤ (2:ℝ)^n by positivity)
      dsimp [m] at p q tri ⊢
      linarith only [p,q,tri]
  change C s - C t = ∫ x, gap s t x ∂μ
  by_contra ne
  have pos : 0 < |R s t| := abs_pos.mpr (sub_ne_zero.mpr ne)
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt
    ((μ.real (Ioi s) - μ.real (Ioi t)) * (t-s) / |R s t|) (show (1:ℝ) < 2 by norm_num)
  rw [div_lt_iff₀ pos,mul_comm ((2:ℝ)^n)] at hn
  exact (not_lt.mpr (control n s t h)) hn
