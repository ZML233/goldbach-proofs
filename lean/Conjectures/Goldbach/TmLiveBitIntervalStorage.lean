import Mathlib

open Finset

theorem Conjectures.Goldbach.TmLiveBitIntervalStorage : (by
  exact
    ∀ (n k : ℕ) (start finish : Fin n → ℕ),
      (∀ i, start i < finish i) →
      let live := fun (t : ℕ) (i : Fin n) => start i ≤ t ∧ t < finish i
      let packed :=
        ∀ t : ℕ, ∃ (enc : (Fin n → Bool) → (Fin k → Bool))
          (dec : (Fin k → Bool) → (Fin n → Bool)),
          ∀ (v : Fin n → Bool) (i : Fin n), live t i → dec (enc v) i = v i
      let stable :=
        ∃ slot : Fin n → Fin k, ∀ (t : ℕ) (i j : Fin n),
          live t i → live t j → slot i = slot j → i = j
      let capacity :=
        ∀ t : ℕ, ¬ ∃ f : Fin (k+1) → Fin n,
          Function.Injective f ∧ ∀ j, live t (f j)
      (packed ↔ stable) ∧ (stable ↔ capacity)) := by
  classical
  intro n k a b hab live packed stable cap
  have pc : packed → cap := by
    rintro h t ⟨f,hf,hl⟩
    obtain ⟨enc,dec,e⟩ := h t
    let code := fun v : Fin (k+1) → Bool => enc (Function.extend f v (fun _ => false))
    have inj : Function.Injective code := by
      intro v w eq
      funext i
      have u := congrArg (fun u => dec u (f i)) eq
      simpa only [code,e _ _ (hl i),hf.extend_apply] using u
    have u := Fintype.card_le_of_injective code inj
    simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] at u
    exact (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self k)).not_ge u
  have sp : stable → packed := by
    rintro ⟨c,h⟩ t
    refine ⟨fun v s => decide (∃ i, live t i ∧ c i = s ∧ v i = true),fun z i => z (c i),?_⟩
    intro v i hi
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    exact ⟨fun ⟨j,hj,u,l⟩ => h t j i hj hi u ▸ l, fun e => ⟨i,hi,rfl,e⟩⟩
  have cs : cap → stable := by
    intro h
    have bound (t : ℕ) (s : Finset (Fin n)) (hs : ∀ i ∈ s, live t i) : s.card ≤ k := by
      by_contra! l
      obtain ⟨f⟩ : Nonempty (Fin (k+1) ↪ ↥s) := Function.Embedding.nonempty_of_card_le (by simpa using l)
      exact h t ⟨fun j => f j,fun _ _ e => f.injective (Subtype.ext e),fun j => hs _ (f j).2⟩
    rcases isEmpty_or_nonempty (Fin n) with hn|ne'
    · exact ⟨fun i => isEmptyElim i,fun _ i => isEmptyElim i⟩
    obtain ⟨x⟩ := ne'
    have kp : 1 ≤ k := by
      simpa using bound (a x) {x} (by simp [live,hab])
    have paint (s : Finset (Fin n)) : ∃ c : Fin n → Fin k, ∀ t, ∀ i ∈ s, ∀ j ∈ s,
        live t i → live t j → c i = c j → i = j := by
      induction s using Finset.strongInductionOn with
      | _ s ih =>
        by_cases ne : s.Nonempty
        · obtain ⟨x,hx,top⟩ := exists_max_image s a ne
          obtain ⟨c,hc⟩ := ih _ (erase_ssubset hx)
          let u := s.filter (live (a x))
          have ux : x ∈ u := mem_filter.mpr ⟨hx,le_rfl,hab _⟩
          have sz : ((u.erase x).image c).card < (univ : Finset (Fin k)).card := by
            rw [card_univ,Fintype.card_fin]
            exact card_image_le.trans_lt ((card_erase_lt_of_mem ux).trans_le
              (bound (a x) u fun i hi => (mem_filter.mp hi).2))
          obtain ⟨j,_,hj⟩ := exists_mem_notMem_of_card_lt_card sz
          have avoid (t i) (hi : i ∈ s) (e : i ≠ x) (p : live t x) (z : live t i) : c i ≠ j :=
            fun eq => hj (mem_image.mpr ⟨i,mem_erase.mpr ⟨e,mem_filter.mpr
              ⟨hi,top i hi,lt_of_le_of_lt p.1 z.2⟩⟩,eq⟩)
          refine ⟨fun i => if i = x then j else c i,?_⟩
          rintro t i hi l hl pi pl
          dsimp only
          split_ifs with e f f
          · exact fun _ => e.trans f.symm
          · subst i
            exact fun eq => False.elim (avoid t l hl f pi pl eq.symm)
          · subst l
            exact fun eq => False.elim (avoid t i hi e pl pi eq)
          · exact hc t i (mem_erase.mpr ⟨e,hi⟩) l (mem_erase.mpr ⟨f,hl⟩) pi pl
        exact ⟨fun _ => ⟨0,kp⟩,fun _ i hi => (ne ⟨i,hi⟩).elim⟩
    simpa [stable] using paint univ
  exact ⟨⟨cs ∘ pc,sp⟩,⟨pc ∘ sp,cs⟩⟩
