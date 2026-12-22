import Mathlib

theorem Conjectures.Bsd.ClosureRadcomSwapRestrict : (by classical exact ∀ (cS : Finset ℕ) (cw : ℕ → ℝ) (cpos : ∀ j ∈ cS, 0 < cw j) (cnull : ∀ j ∉ cS, cw j = 0) {s t : Finset ℕ} {π : Equiv.Perm ℕ}, ({i : ℕ | π i ≠ i}.Finite ∧ Function.Involutive π) → Disjoint cS (cS.map π.toEmbedding) → cS = s ∪ t → Disjoint s t → ∃ ρ : Equiv.Perm ℕ, ({i : ℕ | ρ i ≠ i}.Finite ∧ Function.Involutive ρ) ∧ (∀ j, cw (ρ.symm j) + cw (π.symm (ρ.symm j)) = cw j + cw (π.symm j)) ∧ cS.map ρ.toEmbedding = s ∪ t.map π.toEmbedding) := by
  classical
  intro cS cw cpos cnull s t π hfin hdisj hcs hsd
  have hinv : Function.Involutive π := hfin.2
  let T : Finset ℕ := t ∪ t.map π.toEmbedding
  let f : ℕ → ℕ := fun j => if j ∈ T then π j else j
  have hπmem : ∀ j ∈ T, π j ∈ T := by
    intro j hj
    rcases Finset.mem_union.mp hj with hj | hj
    · apply Finset.mem_union_right
      rw [Finset.mem_map]
      exact ⟨j, hj, rfl⟩
    · rw [Finset.mem_map] at hj
      obtain ⟨x, hx, hxeq⟩ := hj
      have hpx : π x = j := hxeq
      rw [← hpx, hinv x]
      exact Finset.mem_union_left _ hx
  have hf : Function.Involutive f := by
    intro j
    by_cases hj : j ∈ T
    · have h1 : f j = π j := by simp [f, hj]
      have h2 : f (π j) = π (π j) := by simp [f, hπmem j hj]
      rw [h1, h2, hinv j]
    · have h1 : f j = j := by simp [f, hj]
      rw [h1]
      simp [f, hj]
  let ρ : Equiv.Perm ℕ :=
    { toFun := f
      invFun := f
      left_inv := hf
      right_inv := hf }
  have hρf : ∀ x, ρ x = f x := fun x => rfl
  have hρinv : Function.Involutive ρ := hf
  have hρsymm : ∀ x, ρ.symm x = ρ x := by
    intro x
    have h := hρinv (ρ.symm x)
    rw [Equiv.apply_symm_apply] at h
    exact h.symm
  have hπsymm : ∀ x, π.symm x = π x := by
    intro x
    have h := hinv (π.symm x)
    rw [Equiv.apply_symm_apply] at h
    exact h.symm
  have hfix : ∀ x ∉ T, ρ x = x := by
    intro x hx
    simp [hρf, f, hx]
  refine ⟨ρ, ⟨?_, hρinv⟩, ?_, ?_⟩
  · refine T.finite_toSet.subset ?_
    intro j hj
    by_contra hjT
    exact hj (hfix j hjT)
  · intro j
    by_cases hj : j ∈ T
    · have hρj : ρ j = π j := by simp [hρf, f, hj]
      have hsym : ρ.symm j = π j := by rw [hρsymm j, hρj]
      rw [hsym, hπsymm (π j), hinv j, hπsymm j]
      ring
    · have hρj : ρ j = j := hfix j hj
      have hsym : ρ.symm j = j := by rw [hρsymm j, hρj]
      rw [hsym]
  · have hsfix : ∀ x ∈ s, ρ x = x := by
      intro x hx
      apply hfix
      intro hxT
      rcases Finset.mem_union.mp hxT with hxt | hxt
      · exact Finset.disjoint_left.mp hsd hx hxt
      · rw [Finset.mem_map] at hxt
        obtain ⟨y, hy, hxy⟩ := hxt
        have hycs : y ∈ cS := by
          rw [hcs]
          exact Finset.mem_union_right _ hy
        have hxcs : x ∈ cS := by
          rw [hcs]
          exact Finset.mem_union_left _ hx
        have hmem : x ∈ cS.map π.toEmbedding := by
          rw [Finset.mem_map]
          exact ⟨y, hycs, hxy⟩
        exact Finset.disjoint_left.mp hdisj hxcs hmem
    have htfix : ∀ x ∈ t, ρ x = π x := by
      intro x hx
      have hxT : x ∈ T := Finset.mem_union_left _ hx
      simp [hρf, f, hxT]
    have hsm : s.map ρ.toEmbedding = s := by
      ext x
      rw [Finset.mem_map]
      constructor
      · rintro ⟨a, ha, hax⟩
        change ρ a = x at hax
        rw [← hax, hsfix a ha]
        exact ha
      · intro hx
        exact ⟨x, hx, hsfix x hx⟩
    have htm : t.map ρ.toEmbedding = t.map π.toEmbedding := by
      ext x
      rw [Finset.mem_map, Finset.mem_map]
      constructor
      · rintro ⟨a, ha, hax⟩
        change ρ a = x at hax
        refine ⟨a, ha, ?_⟩
        change π a = x
        rw [← htfix a ha]
        exact hax
      · rintro ⟨a, ha, hax⟩
        change π a = x at hax
        refine ⟨a, ha, ?_⟩
        change ρ a = x
        rw [htfix a ha]
        exact hax
    calc cS.map ρ.toEmbedding = (s ∪ t).map ρ.toEmbedding := by rw [hcs]
      _ = s.map ρ.toEmbedding ∪ t.map ρ.toEmbedding := by rw [Finset.map_union]
      _ = s ∪ t.map π.toEmbedding := by rw [hsm, htm]
