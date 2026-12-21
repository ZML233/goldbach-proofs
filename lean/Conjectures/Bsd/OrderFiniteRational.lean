import Mathlib



theorem Conjectures.Bsd.OrderFiniteRational : (by
  classical
  exact
    ∀ (L : ℂ → ℂ), Differentiable ℂ L → (∃ s : ℂ, L s ≠ 0) →
      ∃ a : ℕ, analyticOrderAt L 1 = (a : ℕ∞)) := by
  rintro L h ⟨s, hs⟩
  have hn : analyticOrderAt L 1 ≠ ⊤ := by
    intro ht
    have ha : AnalyticOnNhd ℂ L Set.univ := fun z _ => h.analyticAt z
    have hz : L = (fun _ => (0:ℂ)) := ha.eq_of_eventuallyEq analyticOnNhd_const
      (z₀ := 1) (analyticOrderAt_eq_top.mp ht)
    exact hs (congrFun hz s)
  obtain ⟨a,ha⟩ := ENat.ne_top_iff_exists.mp hn
  exact ⟨a, ha.symm⟩
