import Mathlib

theorem Conjectures.Bsd.PortErRadialCardinalComparison : (by
  classical
  exact
    ∀ E : WeierstrassCurve ℚ, E.IsElliptic → ∀ (a : ℕ) (g : ℝ → ℝ),
     Filter.Tendsto g (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (a : ℝ)) →
     (∀ r : ℕ, (r : Cardinal) ≤ Module.rank ℤ E.toAffine.Point → ∀ c : ℝ, c < r → ∀ᶠ x : ℝ in (nhdsWithin (0 : ℝ) (Set.Ioi 0)), c < g x) →
     Module.rank ℤ E.toAffine.Point ≤ (a : Cardinal)) := by
  intro E hE a g hg h
  by_contra! hl
  have hs : ((a + 1 : ℕ) : Cardinal) ≤ Module.rank ℤ E.toAffine.Point := by
    rw [Nat.cast_add, Nat.cast_one, ← Cardinal.succ_natCast]
    exact Order.succ_le_of_lt hl
  have hx := h (a+1) hs ((a:ℝ) + 1/2) (by push_cast; linarith)
  have hy := hg.eventually (gt_mem_nhds (show (a:ℝ) < a + 1/2 by linarith))
  obtain ⟨x, h1, h2⟩ := (hx.and hy).exists
  exact (lt_asymm h1 h2)
