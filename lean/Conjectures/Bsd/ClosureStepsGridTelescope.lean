import Mathlib

open scoped Topology

theorem Conjectures.Bsd.ClosureStepsGridTelescope : (by classical exact ∀ {α β : Type*} [AddCommGroup β] (s : Finset ℝ) (f : ℝ → α) (a b : α) (k : α → β), (∀ x y : ℝ, (∀ t ∈ s, x ≤ t ↔ y ≤ t) → f x = f y) → (∀ᶠ x in Filter.atBot, f x = a) → (∀ᶠ x in Filter.atTop, f x = b) → ∑ t ∈ s, (k (f t) - k (if h : ∃ c : α, ∀ᶠ y in nhdsWithin t {z : ℝ | t < z}, f y = c then h.choose else f t)) = k a - k b) := by
  classical
  intro α β _ s f a b k hgrid ha hb
  let after (t : ℝ) : α :=
    if h : ∃ c : α, ∀ᶠ y in nhdsWithin t {z : ℝ | t < z}, f y = c then h.choose else f t
  have hne : ∀ t : ℝ, (nhdsWithin t {z : ℝ | t < z}).NeBot := fun t =>
    nhdsGT_neBot t
  have hright : ∀ t : ℝ, ∀ᶠ y in nhdsWithin t {z : ℝ | t < z}, ∀ u ∈ s, y ≤ u ↔ t < u := by
    intro t
    rw [Filter.eventually_all_finset]
    intro u _
    by_cases htu : t < u
    · have hmem : Set.Ioc t u ∈ nhdsWithin t {z : ℝ | t < z} := Ioc_mem_nhdsGT htu
      exact Filter.mem_of_superset hmem fun y hy => by simp [htu, hy.2]
    · have hmem : {z : ℝ | t < z} ∈ nhdsWithin t {z : ℝ | t < z} := self_mem_nhdsWithin
      exact Filter.mem_of_superset hmem fun y hy => by
        have hyu : u < y := lt_of_le_of_lt (not_lt.mp htu) hy
        simp [htu, hyu]
  have hafter_ev : ∀ t : ℝ, ∀ᶠ y in nhdsWithin t {z : ℝ | t < z}, f y = after t := by
    intro t
    haveI : (nhdsWithin t {z : ℝ | t < z}).NeBot := hne t
    obtain ⟨y₀, hy₀⟩ := (hright t).exists
    have hex : ∃ c : α, ∀ᶠ y in nhdsWithin t {z : ℝ | t < z}, f y = c :=
      ⟨f y₀, (hright t).mono fun y hy => hgrid y y₀ fun u hu => (hy u hu).trans (hy₀ u hu).symm⟩
    have hspec := hex.choose_spec
    simpa only [after, hex, ↓reduceDIte] using hspec
  have hexpand : ∀ (r : Finset ℝ) (x : ℝ), r = s.filter (fun t => x ≤ t) →
      ∑ t ∈ r, (k (f t) - k (after t)) = k (f x) - k b := by
    intro r
    induction r using Finset.induction_on_min with
    | empty =>
      intro x hx
      have hall_lt : ∀ u ∈ s, u < x := by
        intro u hu
        by_contra hle
        have hmem : u ∈ s.filter (fun t => x ≤ t) := Finset.mem_filter.mpr ⟨hu, not_lt.mp hle⟩
        rw [← hx] at hmem
        exact Finset.notMem_empty u hmem
      have hgt_all : ∀ᶠ y in Filter.atTop, ∀ u ∈ s, u < y := by
        rw [Filter.eventually_all_finset]
        intro u _
        exact Filter.eventually_gt_atTop u
      obtain ⟨y, hyb, hygt⟩ := (hb.and hgt_all).exists
      have hfx : f x = b := by
        rw [← hyb]
        apply hgrid x y
        intro u hu
        simp [not_le.mpr (hall_lt u hu), not_le.mpr (hygt u hu)]
      simp [hfx]
    | insert t r' hmin ih =>
      intro x hx
      have htnr : t ∉ r' := fun ht => lt_irrefl t (hmin t ht)
      have hts : t ∈ s ∧ x ≤ t := by
        have hmem : t ∈ s.filter (fun u => x ≤ u) := by rw [← hx]; exact Finset.mem_insert_self t r'
        exact Finset.mem_filter.mp hmem
      have hfxt : f x = f t := by
        apply hgrid x t
        intro u hu
        constructor
        · intro hxu
          have hmem : u ∈ insert t r' := by rw [hx]; exact Finset.mem_filter.mpr ⟨hu, hxu⟩
          rcases Finset.mem_insert.mp hmem with rfl | hur
          · exact le_rfl
          · exact le_of_lt (hmin u hur)
        · intro htu
          exact le_trans hts.2 htu
      haveI : (nhdsWithin t {z : ℝ | t < z}).NeBot := hne t
      obtain ⟨y, hygrid, hyafter⟩ := ((hright t).and (hafter_ev t)).exists
      have hyfilt : r' = s.filter (fun u => y ≤ u) := by
        ext u
        simp only [Finset.mem_filter]
        constructor
        · intro hur
          have hmem : u ∈ s.filter (fun w => x ≤ w) := by
            rw [← hx]; exact Finset.mem_insert_of_mem hur
          have hus : u ∈ s := (Finset.mem_filter.mp hmem).1
          exact ⟨hus, (hygrid u hus).mpr (hmin u hur)⟩
        · rintro ⟨hus, hyu⟩
          have htu : t < u := (hygrid u hus).mp hyu
          have hxu : x ≤ u := le_trans hts.2 (le_of_lt htu)
          have hmem : u ∈ insert t r' := by rw [hx]; exact Finset.mem_filter.mpr ⟨hus, hxu⟩
          exact (Finset.mem_insert.mp hmem).resolve_left (ne_of_gt htu)
      rw [Finset.sum_insert htnr, ih y hyfilt, hyafter, hfxt, sub_add_sub_cancel]
  have hle_all : ∀ᶠ x in Filter.atBot, ∀ t ∈ s, x ≤ t := by
    rw [Filter.eventually_all_finset]
    intro t _
    exact Filter.eventually_le_atBot t
  obtain ⟨x, hxa, hxle⟩ := (ha.and hle_all).exists
  have hfilt : s = s.filter (fun t => x ≤ t) := (Finset.filter_true_of_mem hxle).symm
  rw [hexpand s x hfilt, hxa]
