import Mathlib

theorem Conjectures.Bsd.SplitMeromorphicOrderAddNe : (by classical exact ∀ (f g : ℂ → ℂ) (z : ℂ), MeromorphicAt f z → MeromorphicAt g z → meromorphicOrderAt f z ≠ meromorphicOrderAt g z → meromorphicOrderAt (fun x => f x + g x) z = min (meromorphicOrderAt f z) (meromorphicOrderAt g z)) := by
  intro f g z hf hg hne
  apply le_antisymm _ (meromorphicOrderAt_add hf hg)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [min_eq_left hlt.le]
    by_contra h
    have hlt' : meromorphicOrderAt f z < meromorphicOrderAt (fun x => f x + g x) z := lt_of_not_ge h
    have h1 := meromorphicOrderAt_add (hf.add hg) hg.neg
    have hfg : (f + g + -g) = f := add_neg_cancel_right f g
    rw [hfg, ← meromorphicOrderAt_neg] at h1
    exact not_lt_of_ge h1 (lt_min hlt' hlt)
  · rw [min_eq_right hgt.le]
    by_contra h
    have hlt' : meromorphicOrderAt g z < meromorphicOrderAt (fun x => f x + g x) z := lt_of_not_ge h
    have h1 := meromorphicOrderAt_add (hf.add hg) hf.neg
    have hfg : (f + g + -f) = g := by ext x; simp [add_comm]
    rw [hfg, ← meromorphicOrderAt_neg] at h1
    exact not_lt_of_ge h1 (lt_min hlt' hgt)
