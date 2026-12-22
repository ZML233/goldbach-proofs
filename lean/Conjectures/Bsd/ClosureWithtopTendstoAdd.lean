import Mathlib

open Filter in
theorem Conjectures.Bsd.ClosureWithtopTendstoAdd : (by classical exact ∀ {α : Type*} {l : Filter α} {f g : α → WithTop ℝ} {x y : WithTop ℝ}, Filter.Tendsto f l (nhds x) → Filter.Tendsto g l (nhds y) → Filter.Tendsto (fun i : α => f i + g i) l (nhds (x + y))) := by
  intro α l f g x y hf hg
  have topcase {a b : α → WithTop ℝ} {z : WithTop ℝ}
      (ha : Tendsto a l (nhds ⊤)) (hb : Tendsto b l (nhds z)) :
      Tendsto (fun i => a i + b i) l (nhds ⊤) := by
    obtain ⟨r,hr⟩ : ∃ r : ℝ, ↑r < z := by
      cases z with
      | top => exact ⟨0, WithTop.coe_lt_top _⟩
      | coe t => exact ⟨t-1, WithTop.coe_lt_coe.mpr (by linarith)⟩
    apply (WithTop.tendsto_nhds_top_iff _).mpr
    intro t
    filter_upwards [(WithTop.tendsto_nhds_top_iff a).mp ha (t-r), hb.eventually (lt_mem_nhds hr)]
      with i hi hj
    simpa only [← WithTop.coe_add, sub_add_cancel] using WithTop.add_lt_add hi (show ↑r < b i from hj)
  by_cases h : x = ⊤
  · subst x
    rw [WithTop.top_add]
    exact topcase hf hg
  by_cases k : y = ⊤
  · subst y
    rw [WithTop.add_top]
    simpa only [add_comm] using topcase hg hf
  have e (t : WithTop ℝ) (ht : t ≠ ⊤) : WithTop.some (WithTop.untopD 0 t) = t := by
    cases t <;> simp_all
  have ht := (WithTop.continuous_coe.tendsto _).comp
    (((WithTop.tendsto_untopD 0 h).comp hf).add ((WithTop.tendsto_untopD 0 k).comp hg))
  simp only [Function.comp_def, WithTop.coe_add, e _ h, e _ k] at ht
  apply ht.congr'
  filter_upwards [hf.eventually (eventually_ne_nhds h), hg.eventually (eventually_ne_nhds k)]
    with i hi hj
  exact congrArg₂ (· + ·) (e _ hi) (e _ hj)
