import Mathlib

theorem Conjectures.Goldbach.Hpz65mQuantile : (by
  classical
  exact
    ∀ (n k : ℕ) (w : Fin n → ℚ) (v : Fin k → ℚ),
      (∀ i, 0 ≤ w i) → (∀ j, 0 ≤ v j) → (∑ i, w i) = ∑ j, v j →
      ∃! A : Fin n → Fin k → ℚ,
        (∀ i j, 0 ≤ A i j) ∧ (∀ i, (∑ j, A i j) = w i) ∧
        (∀ j, (∑ i, A i j) = v j) ∧
        ∀ i u : Fin n, ∀ j l : Fin k, i < u → j < l → A i l * A u j = 0) := by
  classical
  intro n k w v hw hv htotal
  let L := fun {m : ℕ} (f : Fin m → ℚ) (i : Fin m) =>
    ∑ a ∈ Finset.univ.filter (fun a => a < i), f a
  let R := fun {m : ℕ} (f : Fin m → ℚ) (i : Fin m) =>
    ∑ a ∈ Finset.univ.filter (fun a => a ≤ i), f a
  have telescoping :
      ∀ {m : ℕ} (f : Fin m → ℚ) (g : ℚ → ℚ),
        (∑ i, (g (R f i) - g (L f i))) = g (∑ i, f i) - g 0 := by
    intro m f g
    have aux : ∀ s : Finset (Fin m),
        (∀ a ∈ s, ∀ b : Fin m, b ≤ a → b ∈ s) →
        (∑ i ∈ s, (g (R f i) - g (L f i))) =
          g (∑ i ∈ s, f i) - g 0 := by
      intro s
      induction s using Finset.strongInductionOn with
      | _ s ih =>
        intro hs
        by_cases h : s.Nonempty
        · let t := s.max' h
          have ht : t ∈ s := Finset.max'_mem s h
          have hmax : ∀ a ∈ s, a ≤ t := by
            intro a ha
            exact Finset.le_max' s a ha
          have he : s.erase t = Finset.univ.filter (fun a => a < t) := by
            ext a
            simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
              true_and]
            constructor
            · rintro ⟨hne, ha⟩
              exact lt_of_le_of_ne (hmax a ha) hne
            · intro ha
              exact ⟨ne_of_lt ha, hs t ht a ha.le⟩
          have hr : R f t = ∑ a ∈ s, f a := by
            have eq : Finset.univ.filter (fun a => a ≤ t) = s := by
              ext a
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨hs t ht a, hmax a⟩
            unfold R
            rw [eq]
          have hl : L f t = ∑ a ∈ s.erase t, f a := by
            unfold L
            rw [he]
          have hd : ∀ a ∈ s.erase t, ∀ b : Fin m, b ≤ a → b ∈ s.erase t := by
            rw [he]
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            intro a ha b hb
            exact lt_of_le_of_lt hb ha
          have hi := ih (s.erase t) (Finset.erase_ssubset ht) hd
          rw [← Finset.add_sum_erase s (fun i => g (R f i) - g (L f i)) ht,
            hi, hr, hl]
          ring
        · have hz : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
          simp [hz]
    exact aux Finset.univ (by simp)
  have bounds :
      ∀ {m : ℕ} (f : Fin m → ℚ), (∀ a, 0 ≤ f a) →
        ∀ i, 0 ≤ L f i ∧ L f i ≤ R f i ∧ R f i ≤ ∑ a, f a := by
    intro m f hf i
    unfold L R
    refine ⟨Finset.sum_nonneg (fun a _ => hf a), ?_, ?_⟩
    · apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        exact ha.le
      · exact fun a _ _ => hf a
    · apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.subset_univ _
      · exact fun a _ _ => hf a
  have ordered :
      ∀ {m : ℕ} (f : Fin m → ℚ), (∀ a, 0 ≤ f a) →
        ∀ i u, i < u → R f i ≤ L f u := by
    intro m f hf i u hi
    unfold R L
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      exact lt_of_le_of_lt ha hi
    · exact fun a _ _ => hf a
  have width :
      ∀ {m : ℕ} (f : Fin m → ℚ) (i : Fin m), R f i - L f i = f i := by
    intro m f i
    have eq : Finset.univ.filter (fun a => a ≤ i) =
        insert i (Finset.univ.filter (fun a => a < i)) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      exact le_iff_eq_or_lt
    unfold R L
    rw [eq, Finset.sum_insert (by simp)]
    ring
  let A : Fin n → Fin k → ℚ := fun i j =>
    (min (R w i) (R v j) - min (L w i) (R v j)) -
    (min (R w i) (L v j) - min (L w i) (L v j))
  have hn : ∀ i j, 0 ≤ A i j := by
    intro i j
    have hi := (bounds w hw i).2.1
    have hj := (bounds v hv j).2.1
    unfold A
    simp only [min_def]
    split_ifs <;> linarith
  have hrow : ∀ i, (∑ j, A i j) = w i := by
    intro i
    obtain ⟨h₁, h₂, h₃⟩ := bounds w hw i
    have h₄ : L w i ≤ ∑ j, v j := by
      rw [← htotal]
      exact h₂.trans h₃
    have h₅ : R w i ≤ ∑ j, v j := by
      rw [← htotal]
      exact h₃
    have h₆ : 0 ≤ R w i := h₁.trans h₂
    unfold A
    rw [telescoping v (fun x => min (R w i) x - min (L w i) x)]
    rw [min_eq_left h₅, min_eq_left h₄, min_eq_right h₆, min_eq_right h₁]
    simpa using width w i
  have hcol : ∀ j, (∑ i, A i j) = v j := by
    intro j
    obtain ⟨h₁, h₂, h₃⟩ := bounds v hv j
    have h₄ : L v j ≤ ∑ i, w i := by
      rw [htotal]
      exact h₂.trans h₃
    have h₅ : R v j ≤ ∑ i, w i := by
      rw [htotal]
      exact h₃
    have h₆ : 0 ≤ R v j := h₁.trans h₂
    calc
      (∑ i, A i j) =
          ∑ i, ((min (R w i) (R v j) - min (R w i) (L v j)) -
            (min (L w i) (R v j) - min (L w i) (L v j))) := by
              apply Finset.sum_congr rfl
              intro i _
              unfold A
              ring
      _ = v j := by
        rw [telescoping w (fun x => min x (R v j) - min x (L v j))]
        rw [min_eq_right h₅, min_eq_right h₄, min_eq_left h₆, min_eq_left h₁]
        simpa using width v j
  have hcross : ∀ i u : Fin n, ∀ j l : Fin k,
      i < u → j < l → A i l * A u j = 0 := by
    intro i u j l hi hj
    have hiu := ordered w hw i u hi
    have hjl := ordered v hv j l hj
    have hwi := (bounds w hw i).2.1
    have hwu := (bounds w hw u).2.1
    have hvj := (bounds v hv j).2.1
    have hvl := (bounds v hv l).2.1
    rcases le_total (R w i) (L v l) with h | h
    · apply mul_eq_zero.mpr
      left
      unfold A
      rw [min_eq_left (h.trans hvl), min_eq_left (hwi.trans (h.trans hvl)),
        min_eq_left h, min_eq_left (hwi.trans h)]
      ring
    · have h' : R v j ≤ L w u := hjl.trans (h.trans hiu)
      apply mul_eq_zero.mpr
      right
      unfold A
      rw [min_eq_right (h'.trans hwu), min_eq_right h',
        min_eq_right (hvj.trans (h'.trans hwu)), min_eq_right (hvj.trans h')]
      ring
  refine ⟨A, ⟨hn, hrow, hcol, hcross⟩, ?_⟩
  intro B hB
  obtain ⟨hBn, hBr, hBc, hBx⟩ := hB
  by_contra hne
  let s := Finset.univ.filter (fun i => B i ≠ A i)
  have hs : s.Nonempty := by
    by_contra h
    apply hne
    funext i
    by_contra hi
    exact h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let i := s.min' hs
  have hi : B i ≠ A i := (Finset.mem_filter.mp (Finset.min'_mem s hs)).2
  have early : ∀ u, u < i → B u = A u := by
    intro u hu
    by_contra h
    have hu' : u ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    exact (not_le_of_gt hu) (Finset.min'_le s u hu')
  have plus : ∃ j, A i j < B i j := by
    by_contra h
    push_neg at h
    have he : ∀ j ∈ Finset.univ, B i j = A i j := by
      apply (Finset.sum_eq_sum_iff_of_le (fun j _ => h j)).mp
      rw [hBr, hrow]
    exact hi (funext fun j => he j (Finset.mem_univ _))
  have minus : ∃ l, B i l < A i l := by
    by_contra h
    push_neg at h
    have he : ∀ l ∈ Finset.univ, A i l = B i l := by
      apply (Finset.sum_eq_sum_iff_of_le (fun l _ => h l)).mp
      rw [hBr, hrow]
    exact hi (funext fun l => (he l (Finset.mem_univ _)).symm)
  obtain ⟨j, hj⟩ := plus
  obtain ⟨l, hl⟩ := minus
  rcases lt_trichotomy j l with hjl | hjl | hjl
  · have hp : A i l ≠ 0 := ne_of_gt (lt_of_le_of_lt (hBn i l) hl)
    have hle : ∀ u ∈ Finset.univ, A u j ≤ B u j := by
      intro u _
      rcases lt_trichotomy u i with hu | hu | hu
      · rw [early u hu]
      · subst u
        exact hj.le
      · have hz := (mul_eq_zero.mp (hcross i u j l hu hjl)).resolve_left hp
        rw [hz]
        exact hBn u j
    have hlt : (∑ u, A u j) < ∑ u, B u j :=
      Finset.sum_lt_sum hle ⟨i, Finset.mem_univ _, hj⟩
    rw [hcol, hBc] at hlt
    exact (lt_irrefl _ hlt)
  · subst l
    exact (not_lt_of_ge hj.le) hl
  · have hp : B i j ≠ 0 := ne_of_gt (lt_of_le_of_lt (hn i j) hj)
    have hle : ∀ u ∈ Finset.univ, B u l ≤ A u l := by
      intro u _
      rcases lt_trichotomy u i with hu | hu | hu
      · rw [early u hu]
      · subst u
        exact hl.le
      · have hz := (mul_eq_zero.mp (hBx i u l j hu hjl)).resolve_left hp
        rw [hz]
        exact hn u l
    have hlt : (∑ u, B u l) < ∑ u, A u l :=
      Finset.sum_lt_sum hle ⟨i, Finset.mem_univ _, hl⟩
    rw [hBc, hcol] at hlt
    exact (lt_irrefl _ hlt)
