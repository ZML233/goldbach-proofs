import Mathlib

open Finset

private lemma erase_core :
    (by
      classical
      exact
        ∀ (M S : Finset ℕ) (A : ℕ → Finset ℕ) (q : ℕ), q ∉ S →
          let ok := fun X : Finset ℕ => ∀ t ∈ M, (X ∩ A t).Nonempty
          let locked := S.filter (fun x => ∃ t ∈ M, q ∉ A t ∧ S ∩ A t = {x})
          (S.filter (fun x => ok (insert q (S.erase x)))).card =
            if ok (insert q S) then S.card - locked.card else 0) := by
  classical
  intro M S A q hqS
  intro ok locked
  have ok_mono : ∀ {X Y : Finset ℕ}, X ⊆ Y → ok X → ok Y := by
    intro X Y hXY hX
    dsimp only [ok] at hX ⊢
    intro t ht
    obtain ⟨y, hy⟩ := hX t ht
    refine ⟨y, ?_⟩
    rw [Finset.mem_inter] at hy ⊢
    exact ⟨hXY hy.1, hy.2⟩
  by_cases hbase : ok (insert q S)
  · rw [if_pos hbase]
    have hbaseM : ∀ t ∈ M, ((insert q S) ∩ A t).Nonempty := by
      simpa only [ok] using hbase
    have hiff : ∀ x ∈ S, ok (insert q (S.erase x)) ↔ x ∉ locked := by
      intro x hxS
      constructor
      · intro hxok hxlock
        have hl := Finset.mem_filter.mp hxlock
        rcases hl with ⟨_, t, ht, hqAt, hSAt⟩
        have hxokM : ∀ t ∈ M,
            ((insert q (S.erase x)) ∩ A t).Nonempty := by
          simpa only [ok] using hxok
        obtain ⟨y, hy⟩ := hxokM t ht
        rw [Finset.mem_inter] at hy
        rcases hy with ⟨hyX, hyAt⟩
        rcases Finset.mem_insert.mp hyX with hqy | hyErase
        · subst y
          exact hqAt hyAt
        · have hyS : y ∈ S := (Finset.mem_erase.mp hyErase).2
          have hyneq : y ≠ x := (Finset.mem_erase.mp hyErase).1
          have hymem : y ∈ S ∩ A t := Finset.mem_inter.mpr ⟨hyS, hyAt⟩
          have hyx : y = x := by
            rw [hSAt] at hymem
            exact Finset.mem_singleton.mp hymem
          exact hyneq hyx
      · intro hxnot
        dsimp only [ok]
        intro t ht
        obtain ⟨y, hy⟩ := hbaseM t ht
        rw [Finset.mem_inter] at hy
        rcases hy with ⟨hyIns, hyAt⟩
        rcases Finset.mem_insert.mp hyIns with hqy | hyS
        · subst y
          refine ⟨q, ?_⟩
          rw [Finset.mem_inter]
          exact ⟨Finset.mem_insert.mpr (Or.inl rfl), hyAt⟩
        · by_cases hyx : y = x
          · by_cases hqAt : q ∈ A t
            · refine ⟨q, ?_⟩
              rw [Finset.mem_inter]
              exact ⟨Finset.mem_insert.mpr (Or.inl rfl), hqAt⟩
            · have hnotsing : S ∩ A t ≠ {x} := by
                intro hsing
                exact hxnot (Finset.mem_filter.mpr ⟨hxS, t, ht, hqAt, hsing⟩)
              have hxmem : x ∈ S ∩ A t := by
                rw [hyx] at hyS hyAt
                exact Finset.mem_inter.mpr ⟨hyS, hyAt⟩
              have hz : ∃ z ∈ S ∩ A t, z ≠ x := by
                by_contra hcon
                push_neg at hcon
                apply hnotsing
                ext z
                constructor
                · intro hzmem
                  rw [Finset.mem_singleton]
                  exact hcon z hzmem
                · intro hzsing
                  rw [Finset.mem_singleton] at hzsing
                  subst z
                  exact hxmem
              obtain ⟨z, hzmem, hzne⟩ := hz
              have hzS : z ∈ S := (Finset.mem_inter.mp hzmem).1
              have hzAt : z ∈ A t := (Finset.mem_inter.mp hzmem).2
              refine ⟨z, ?_⟩
              rw [Finset.mem_inter]
              exact ⟨Finset.mem_insert.mpr
                (Or.inr (Finset.mem_erase.mpr ⟨hzne, hzS⟩)), hzAt⟩
          · refine ⟨y, ?_⟩
            rw [Finset.mem_inter]
            exact ⟨Finset.mem_insert.mpr
              (Or.inr (Finset.mem_erase.mpr ⟨hyx, hyS⟩)), hyAt⟩
    have hfilter : S.filter (fun x => ok (insert q (S.erase x))) = S \ locked := by
      ext x
      constructor
      · intro hx
        have hxS : x ∈ S := (Finset.mem_filter.mp hx).1
        have hxok : ok (insert q (S.erase x)) := (Finset.mem_filter.mp hx).2
        exact Finset.mem_sdiff.mpr ⟨hxS, (hiff x hxS).mp hxok⟩
      · intro hx
        rcases Finset.mem_sdiff.mp hx with ⟨hxS, hxnot⟩
        exact Finset.mem_filter.mpr ⟨hxS, (hiff x hxS).mpr hxnot⟩
    rw [hfilter]
    exact Finset.card_sdiff_of_subset (by
      intro x hx
      exact (Finset.mem_filter.mp hx).1)
  · rw [if_neg hbase]
    apply Finset.card_eq_zero.mpr
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    have hxS : x ∈ S := (Finset.mem_filter.mp hx).1
    have hxok : ok (insert q (S.erase x)) := (Finset.mem_filter.mp hx).2
    have hsub : insert q (S.erase x) ⊆ insert q S := by
      intro y hy
      rcases Finset.mem_insert.mp hy with hyq | hyEr
      · exact Finset.mem_insert.mpr (Or.inl hyq)
      · exact Finset.mem_insert.mpr
          (Or.inr (Finset.mem_erase.mp hyEr).2)
    exact hbase (ok_mono hsub hxok)

theorem Conjectures.Goldbach.Hpz33aErase : (by
  classical
  exact
    ∀ (M S : Finset ℕ) (A : ℕ → Finset ℕ) (q : ℕ), q ∉ S →
      let ok := fun X : Finset ℕ => ∀ t ∈ M, (X ∩ A t).Nonempty
      let locked := S.filter (fun x => ∃ t ∈ M, q ∉ A t ∧ S ∩ A t = {x})
      (S.filter (fun x => ok (insert q (S.erase x)))).card =
        if ok (insert q S) then S.card - locked.card else 0) := by
  exact erase_core
