import Mathlib

theorem Conjectures.Bsd.ClosureBsdPrerawIterateCompare : (by classical exact ∀ (A B : ℝ → ℝ) (hA : ∀ t, 0 ≤ A t) (ca : Continuous A) (l : Filter ℝ) [l.NeBot] (lh : Filter.Tendsto id l (nhds 0)) (t : ℝ) (h : ∀ᶠ h in l, (∀ u, B u ≤ B (u-h) + (A (u+h) - A u)) ∧ Filter.Tendsto (fun n : ℕ => B (t - n*h)) Filter.atTop (nhds 0)), B t ≤ A t) := by
  classical
  intro A B hA ca l _ lh t h
  have hshift : Filter.Tendsto (fun x : ℝ => t + x) l (nhds t) := by
    simpa using (Filter.Tendsto.const_add t lh)
  have hAtend : Filter.Tendsto (fun x : ℝ => A (t + x)) l (nhds (A t)) := by
    exact (ca.continuousAt.tendsto.comp hshift)
  have hev : ∀ᶠ x in l, B t ≤ A (t + x) := by
    filter_upwards [h] with x hx
    rcases hx with ⟨hstep, hlim⟩
    have hiter : ∀ n : ℕ,
        B t - A (t + x) ≤ B (t - (n : ℝ) * x) - A (t - (n : ℝ) * x + x) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
          have hr := hstep (t - (n : ℝ) * x)
          have hr' : B (t - (n : ℝ) * x) - A (t - (n : ℝ) * x + x) ≤
              B (t - ((n : ℝ) + 1) * x) - A (t - (n : ℝ) * x) := by
            have := hr
            ring_nf at this ⊢
            linarith
          calc
            B t - A (t + x) ≤ B (t - (n : ℝ) * x) - A (t - (n : ℝ) * x + x) := ih
            _ ≤ B (t - ((n : ℝ) + 1) * x) - A (t - (n : ℝ) * x) := hr'
            _ = B (t - ((n + 1 : ℕ) : ℝ) * x) - A (t - ((n + 1 : ℕ) : ℝ) * x + x) := by
              congr 2 <;> push_cast <;> ring
    have hbound : ∀ n : ℕ, B t - A (t + x) ≤ B (t - (n : ℝ) * x) := by
      intro n
      exact (hiter n).trans (sub_le_self _ (hA _))
    have hzero : B t - A (t + x) ≤ 0 := by
      apply ge_of_tendsto hlim
      exact Filter.Eventually.of_forall hbound
    linarith
  exact ge_of_tendsto hAtend hev
