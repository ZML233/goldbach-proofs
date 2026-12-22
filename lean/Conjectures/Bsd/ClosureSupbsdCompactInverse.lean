import Mathlib

theorem Conjectures.Bsd.ClosureSupbsdCompactInverse : (
by classical exact ∀ {A B : Type*} [MetricSpace A] [CompactSpace A] [Nonempty A] [MeasurableSpace A] [BorelSpace A] [TopologicalSpace B] [T2Space B] [MeasurableSpace B] [BorelSpace B] {f : A → B}, Continuous f → ∃ g : B → A, Measurable g ∧ ∀ x, f (g (f x)) = f x
) := by
  classical
  intro A B _ _ _ _ _ _ _ _ _ f hf
  obtain ⟨φ, hφc, hφs⟩ := exists_nat_bool_continuous_surjective_of_compact A
  let v : cantorSet → A := φ ∘ cantorSetHomeomorphNatToBool
  have hvc : Continuous v := hφc.comp cantorSetHomeomorphNatToBool.continuous
  have hvs : Function.Surjective v := hφs.comp cantorSetHomeomorphNatToBool.surjective
  haveI : CompactSpace cantorSet := isCompact_iff_compactSpace.mp isCompact_cantorSet
  let h : cantorSet → B := fun x => f (v x)
  have hhc : Continuous h := hf.comp hvc
  let T : B → Set ℝ := fun y => Subtype.val '' {x : cantorSet | h x = y}
  have hTc : ∀ y, IsCompact (T y) := fun y =>
    ((isClosed_singleton.preimage hhc).isCompact).image continuous_subtype_val
  let m : B → ℝ := fun y => sInf (T y)
  let S := Set.range f
  have hS : IsClosed S := (isCompact_range hf).isClosed
  have hmem : ∀ y ∈ S, ∃ x : cantorSet, h x = y ∧ (x : ℝ) = m y := by
    rintro y ⟨a, rfl⟩
    have hne : (T (f a)).Nonempty := by
      obtain ⟨x, hx⟩ := hvs a
      exact ⟨x, x, by simp only [Set.mem_setOf_eq, h, hx], rfl⟩
    obtain ⟨x, hx, hxe⟩ := (hTc (f a)).sInf_mem hne
    exact ⟨x, hx, hxe⟩
  have hle : ∀ y (x : cantorSet), h x = y → m y ≤ x := fun y x hx =>
    csInf_le (hTc y).bddBelow ⟨x, hx, rfl⟩
  have hm0 : ∀ y, y ∉ S → m y = 0 := by
    intro y hyS
    have hT : T y = ∅ := by
      ext r
      simp only [T, Set.mem_image, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨x, hx, -⟩
      exact hyS ⟨v x, hx⟩
    simp only [m, hT, Real.sInf_empty]
  have hm : Measurable m := by
    refine measurable_of_Iic fun t => ?_
    have hset : m ⁻¹' Set.Iic t = (h '' {x : cantorSet | (x : ℝ) ≤ t}) ∪ (Sᶜ ∩ {_y | 0 ≤ t}) := by
      ext y
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union, Set.mem_image, Set.mem_setOf_eq,
        Set.mem_inter_iff, Set.mem_compl_iff]
      constructor
      · intro hy
        by_cases hyS : y ∈ S
        · obtain ⟨x, hx, hxe⟩ := hmem y hyS
          exact Or.inl ⟨x, by rw [hxe]; exact hy, hx⟩
        · right
          refine ⟨hyS, ?_⟩
          have := hm0 y hyS
          linarith
      · rintro (⟨x, hxt, hx⟩ | ⟨hyS, ht⟩)
        · exact (hle y x hx).trans hxt
        · have := hm0 y hyS
          linarith
    rw [hset]
    refine MeasurableSet.union ?_ ?_
    · exact ((isClosed_le continuous_subtype_val continuous_const).isCompact.image
        hhc).isClosed.measurableSet
    · exact hS.measurableSet.compl.inter (MeasurableSet.const _)
  let w : ℝ → A := fun r => if hr : r ∈ cantorSet then v ⟨r, hr⟩ else Classical.ofNonempty
  have hw : Measurable w :=
    Measurable.dite (s := cantorSet) (f := v) hvc.measurable (g := fun _ => Classical.ofNonempty)
      measurable_const isClosed_cantorSet.measurableSet
  refine ⟨fun y => if y ∈ S then w (m y) else Classical.ofNonempty, ?_, ?_⟩
  · exact Measurable.ite hS.measurableSet (hw.comp hm) measurable_const
  · intro a
    have hy : f a ∈ S := ⟨a, rfl⟩
    obtain ⟨x, hx, hxe⟩ := hmem (f a) hy
    have hw' : w (m (f a)) = v x := by
      simp only [w, ← hxe, x.2, dif_pos]
    simp only [hy, if_true, hw']
    exact hx
