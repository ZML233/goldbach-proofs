import Mathlib
namespace DiscreteIntervals

/-- On an ordered grid one can hit every nonempty interval trace using
as many points as there are intervals in a disjoint subfamily. -/
theorem packing (P : Finset ℕ) (I : Finset (ℕ × ℕ)) :
    let C := fun i : ℕ × ℕ => P.filter (fun x => i.1 ≤ x ∧ x ≤ i.2)
    (∀ i ∈ I, (C i).Nonempty) →
    ∃ T : Finset ℕ, ∃ L ⊆ I, T.card = L.card ∧
      (∀ x ∈ T, ∃ i ∈ I, x ∈ C i) ∧
      (∀ i ∈ I, (T ∩ C i).Nonempty) ∧
      (∀ i ∈ L, ∀ j ∈ L, i ≠ j → Disjoint (C i) (C j)) := by
  intro C
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    intro h
    rcases I.eq_empty_or_nonempty with hi|hi
    · subst I
      exact ⟨∅,∅,by simp⟩
    obtain ⟨a,ha,hmin⟩ := I.exists_min_image Prod.snd hi
    obtain ⟨p,hp,hmax⟩ := (C a).exists_max_image id (h a ha)
    let J := I.filter fun j => p ∉ C j
    have hsub : J ⊆ I := Finset.filter_subset _ _
    have ha' : a ∉ J := fun e => (Finset.mem_filter.mp e).2 hp
    have hJ : J ⊂ I := (Finset.ssubset_iff_of_subset hsub).mpr ⟨a,ha,ha'⟩
    have sep (i) (hi : i ∈ J) : Disjoint (C a) (C i) := by
      refine Finset.disjoint_left.mpr (fun y hy hy' => ?_)
      apply (Finset.mem_filter.mp hi).2
      obtain ⟨hpP,_,hle⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨hpP,(Finset.mem_filter.mp hy').2.1.trans (hmax y hy),
        hle.trans (hmin i (hsub hi))⟩
    obtain ⟨T,L,hL,he,ht,hh,hd⟩ := ih J hJ (fun j hj => h j (hsub hj))
    have hp' : p ∉ T := by
      intro e
      obtain ⟨i,hi,he⟩ := ht _ e
      exact (Finset.mem_filter.mp hi).2 he
    refine ⟨insert p T,insert a L,Finset.insert_subset ha (hL.trans hsub),?_,?_,?_,?_⟩
    · rw [Finset.card_insert_of_notMem hp', Finset.card_insert_of_notMem (mt (@hL a) ha'),he]
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact ⟨a,ha,hp⟩
      obtain ⟨i,hi,e⟩ := ht x hx
      exact ⟨i,hsub hi,e⟩
    · intro i hi
      by_cases e : p ∈ C i
      · exact ⟨p,Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _,e⟩⟩
      obtain ⟨x,hx⟩ := hh i (Finset.mem_filter.mpr ⟨hi,e⟩)
      obtain ⟨hx',e'⟩ := Finset.mem_inter.mp hx
      exact ⟨x,Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hx',e'⟩⟩
    · intro i hi j hj ne
      rcases Finset.mem_insert.mp hi with hia|hil
      · subst i
        exact sep j (hL ((Finset.mem_insert.mp hj).resolve_left (Ne.symm ne)))
      rcases Finset.mem_insert.mp hj with hja|hjl
      · subst j
        exact (sep i (hL hil)).symm
      · exact hd i hil j hjl ne
end DiscreteIntervals

theorem Conjectures.Goldbach.ExplorepHIntervalTransversal : (by
  classical
  exact ∀ N : ℕ, 4 ≤ N → Even N →
    let W := (Finset.range N).filter (fun x => 3 < x ∧ 2*x < N)
    let A := W.filter (fun x => x.Prime)
    let B := W.filter (fun x => (N-x).Prime)
    ∀ I : Finset (ℕ × ℕ),
    (∀ i ∈ I, ∃ x ∈ A ∩ B, i.1 ≤ x ∧ x ≤ i.2) →
    let C := fun i : ℕ × ℕ => (A ∩ B).filter (fun x => i.1 ≤ x ∧ x ≤ i.2)
    ∃ T ⊆ A ∩ B, ∃ L ⊆ I, T.card = L.card ∧
      (∀ i ∈ I, (T ∩ C i).Nonempty) ∧
      (∀ i ∈ L, ∀ j ∈ L, i ≠ j → Disjoint (C i) (C j))) := by
  intro N _ _ W A B I hI C
  have h : ∀ i ∈ I, (C i).Nonempty := by
    intro i hi
    obtain ⟨x,hx,h1,h2⟩ := hI i hi
    exact ⟨x,Finset.mem_filter.mpr ⟨hx,h1,h2⟩⟩
  obtain ⟨T,L,hL,he,hs,hit,sep⟩ := DiscreteIntervals.packing (A ∩ B) I h
  refine ⟨T,?_,L,hL,he,hit,sep⟩
  intro x hx
  obtain ⟨i,_,hi⟩ := hs x hx
  exact (Finset.mem_filter.mp hi).1
