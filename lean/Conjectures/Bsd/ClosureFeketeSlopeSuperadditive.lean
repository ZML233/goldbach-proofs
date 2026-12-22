import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Filter
theorem Conjectures.Bsd.ClosureFeketeSlopeSuperadditive : (by classical exact ∀ {f : ℝ → ℝ}, 0 ≤ f 0 → Monotone f → (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → f x + f y ≤ f (x + y)) → (∀ x : ℝ, 0 ≤ x → f x ≤ x) → ∃ r : ℝ, Filter.Tendsto (fun x : ℝ => f x / x) Filter.atTop (nhds r)) := by
  intro f h₀ hm hsup hle
  let S := (fun t : ℝ => f t / t) '' Set.Ioi (0 : ℝ)
  have hb : BddAbove S := by
    refine ⟨1, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact (div_le_iff₀ ht).mpr (by rw [one_mul]; exact hle t (le_of_lt ht))
  have hs : S.Nonempty := ⟨f 1 / 1, 1, Set.mem_Ioi.mpr zero_lt_one, rfl⟩
  refine ⟨sSup S, tendsto_order.2 ⟨?_, ?_⟩⟩
  · intro a ha
    obtain ⟨_,⟨u,hu,rfl⟩,hu'⟩ := exists_lt_of_lt_csSup hs ha
    change 0 < u at hu
    change a < f u / u at hu'
    have hp := h₀.trans (hm hu.le)
    have hh (n : ℕ) : (n:ℝ)*f u ≤ f (n*u) := by
      induction n with
      | zero => simpa using h₀
      | succ n ih =>
        push_cast
        simp only [add_mul,one_mul]
        exact (add_le_add_left ih _).trans (hsup _ _ (by positivity) hu.le)
    filter_upwards [eventually_gt_atTop (0:ℝ), eventually_gt_atTop (f u / (f u / u - a))] with x hx hx'
    let n := ⌊x/u⌋₊
    have hn : (n:ℝ)*u ≤ x := (le_div_iff₀ hu).mp (Nat.floor_le (by positivity))
    have hfl : x/u < (n:ℝ)+1 := Nat.lt_floor_add_one _
    have hb₁ := mul_le_mul_of_nonneg_right hfl.le hp
    have hb₂ := (div_lt_iff₀ (sub_pos.mpr hu')).mp hx'
    rw [lt_div_iff₀ hx]
    apply lt_of_lt_of_le _ ((hh n).trans (hm hn))
    rw [div_mul_eq_mul_div] at hb₁
    rw [mul_sub,mul_div_assoc'] at hb₂
    linarith only [hb₁,hb₂]
  · intro b hb'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    exact lt_of_le_of_lt (le_csSup hb (show f x / x ∈ S from ⟨x,hx,rfl⟩)) hb'
