import Mathlib

theorem Conjectures.Goldbach.RoughMarkedBinMultiplicity : (by
  classical
  exact ∀ (S : Finset ℕ) (b : ℕ) (g : ℕ → Fin b) (m : Fin b → ℕ) (r : ℕ),
    0 < b →
    let n := fun i : Fin b => (S.filter (fun x => g x = i)).card
    (S.powerset.filter (fun T =>
      (∀ i : Fin b, (T.filter (fun x => g x = i)).card = m i) ∧
      (∀ x ∈ S, x ∉ T → r ≤ (g x).val))).card =
      if ∀ i : Fin b, i.val < r → m i = n i then
        ∏ i : Fin b, Nat.choose (n i) (m i)
      else 0) := by

  classical
  intro S b g m r _ n
  let bin := fun (T : Finset ℕ) (i : Fin b) => T.filter (fun x => g x = i)
  have sub (T : Finset ℕ) (h : T ⊆ S) (i : Fin b) : bin T i ⊆ bin S i := by
    intro x hx
    obtain ⟨hx,he⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨h hx,he⟩
  split
  · rename_i low
    let A : Fin b → Finset (Finset ℕ) := fun i => (bin S i).powersetCard (m i)
    have hc : (Fintype.piFinset A).card = ∏ i, Nat.choose (n i) (m i) := by
      rw [Fintype.card_piFinset]
      exact Finset.prod_congr rfl (fun i _ => Finset.card_powersetCard _ _)
    rw [← hc]
    refine Finset.card_bij (fun T _ => bin T) ?_ ?_ ?_
    · intro T hT
      simp only [Finset.mem_filter] at hT
      obtain ⟨ht,hh,_⟩ := hT
      exact Fintype.mem_piFinset.mpr (fun i =>
        Finset.mem_powersetCard.mpr ⟨sub T (Finset.mem_powerset.mp ht) i, hh i⟩)
    · intro T _ U _ e
      ext x
      have he := congrArg (fun z : Fin b → Finset ℕ => x ∈ z (g x)) e
      simpa [bin] using (Iff.of_eq he)
    · intro F hF
      have hf (i : Fin b) : F i ⊆ bin S i ∧ (F i).card = m i :=
        Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hF i)
      let T := S.filter (fun x => x ∈ F (g x))
      have eq : bin T = F := by
        funext i
        ext x
        constructor
        · intro hx
          obtain ⟨ht,he⟩ := Finset.mem_filter.mp hx
          have h := (Finset.mem_filter.mp ht).2
          rwa [he] at h
        · intro hx
          obtain ⟨hs,he⟩ := Finset.mem_filter.mp ((hf i).1 hx)
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hs,by rwa [he]⟩,he⟩
      refine ⟨T, ?_, eq⟩
      simp only [Finset.mem_filter]
      refine ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_, ?_⟩
      · intro i
        change (bin T i).card = m i
        rw [eq, (hf i).2]
      · intro x hx hxt
        by_contra! hxr
        have he : F (g x) = bin S (g x) :=
          Finset.eq_of_subset_of_card_le (hf _).1
            (le_of_eq ((hf _).2.trans (low _ hxr)).symm)
        apply hxt
        exact Finset.mem_filter.mpr ⟨hx,by rw [he]; exact Finset.mem_filter.mpr ⟨hx,rfl⟩⟩
  · rename_i bad
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro T hT
    simp only [Finset.mem_filter] at hT
    obtain ⟨ht,hh,hlo⟩ := hT
    apply bad
    intro i hi
    have e : bin T i = bin S i := by
      apply Finset.Subset.antisymm (sub T (Finset.mem_powerset.mp ht) i)
      intro x hx
      obtain ⟨hs,he⟩ := Finset.mem_filter.mp hx
      refine Finset.mem_filter.mpr ⟨?_,he⟩
      by_contra hn
      have h := hlo x hs hn
      rw [he] at h
      exact (not_lt_of_ge h) hi
    exact (hh i).symm.trans (congrArg Finset.card e)
