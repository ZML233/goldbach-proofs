import Mathlib

open Finset Sum
set_option maxHeartbeats 900000 in
theorem Conjectures.Goldbach.Hpq18vUncertainGain : (by
  classical
  exact
    ∀ (I : Finset ℕ) (D : ℕ → Finset ℕ),
      let ok := fun f : ℕ → ℕ => (∀ i ∈ I, f i ∈ D i) ∧ Set.InjOn f (I : Set ℕ)
      let hit := fun (H : Finset ℕ) (f : ℕ → ℕ) => (I.filter (fun i => f i ∈ H)).card
      (∃ f, ok f) →

      ∀ H : Finset ℕ,
        let d := fun S : Finset ℕ => (S.card : ℤ) - ((S.biUnion D \ H).card : ℤ)
        ∃ (f : ℕ → ℕ) (S : Finset ℕ), ok f ∧ S ⊆ I ∧
          (hit H f : ℤ) = d S ∧
          (∀ g, ok g → hit H f ≤ hit H g) ∧
          ∀ T ⊆ I, d T ≤ d S) := by

  classical
  intro I D ok hit feasible H d
  obtain ⟨q,hq⟩ := feasible
  obtain ⟨S,hs,hm⟩ := I.powerset.exists_max_image d ⟨∅,mem_powerset.mpr (empty_subset _)⟩
  have si := mem_powerset.mp hs
  have best (U : Finset ℕ) (h : U ⊆ I) : d U ≤ d S := hm U (mem_powerset.mpr h)
  have non : 0 ≤ d S := by simpa [d] using best ∅ (empty_subset _)
  have lower (g) (hg : ok g) : d S ≤ (hit H g : ℤ) := by
    let L := I.filter (fun i => g i ∈ H)
    have out : (S \ L).card ≤ (S.biUnion D \ H).card := by
      apply card_le_card_of_injOn g
      · intro i hi
        obtain ⟨hsi,hn⟩ := mem_sdiff.mp (show i ∈ S \ L from hi)
        exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨i,hsi,hg.1 i (si hsi)⟩,
          fun h => hn (mem_filter.mpr ⟨si hsi,h⟩)⟩
      · exact hg.2.mono (fun i hi => si (mem_sdiff.mp hi).1)
    have cover : S ⊆ (S \ L) ∪ L := by
      intro i hi
      by_cases h : i ∈ L
      · exact mem_union_right _ h
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hi,h⟩)
    have cap := (card_le_card cover).trans (card_union_le _ _)
    change (S.card : ℤ) - ((S.biUnion D \ H).card : ℤ) ≤ (L.card : ℤ)
    omega
  let B := range (H.card - (d S).toNat)
  let T := I.disjSum B
  let N : (ℕ ⊕ ℕ) → Finset ℕ := Sum.elim D (fun _ => H)
  have hall (U : Finset (ℕ ⊕ ℕ)) (hu : U ⊆ T) : U.card ≤ (U.biUnion N).card := by
    have a : U.toLeft ⊆ I := fun i hi => inl_mem_disjSum.mp (hu (mem_toLeft.mp hi))
    have b : U.toRight ⊆ B := fun i hi => inr_mem_disjSum.mp (hu (mem_toRight.mp hi))
    have l : U.toLeft.biUnion D ⊆ U.biUnion N := by
      intro y hy
      obtain ⟨x,hx,h⟩ := mem_biUnion.mp hy
      exact mem_biUnion.mpr ⟨inl x,mem_toLeft.mp hx,h⟩
    have small : U.toLeft.card ≤ (U.biUnion N).card := by
      apply le_trans _ (card_le_card l)
      exact card_le_card_of_injOn q (fun i hi => mem_biUnion.mpr ⟨i,hi,hq.1 i (a hi)⟩)
        (hq.2.mono (fun i hi => a hi))
    rw [← card_toLeft_add_card_toRight (u:=U)]
    by_cases he : U.toRight.Nonempty
    · obtain ⟨z,hz⟩ := he
      have inc : H ⊆ U.biUnion N :=
        fun i hi => mem_biUnion.mpr ⟨inr z,mem_toRight.mp hz,hi⟩
      have left : U.toLeft.biUnion D \ H ⊆ U.biUnion N \ H :=
        fun i hi => mem_sdiff.mpr ⟨l (mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2⟩
      have lc := card_le_card left
      rw [card_sdiff_of_subset inc] at lc
      have hc := card_le_card inc
      have rc := card_le_card b
      unfold B at rc
      rw [card_range] at rc
      have bd := best _ a
      change (U.toLeft.card : ℤ) - ((U.toLeft.biUnion D \ H).card : ℤ) ≤ d S at bd
      omega
    · rw [not_nonempty_iff_eq_empty.mp he,card_empty,Nat.add_zero]
      exact small
  have hall' (Z : Finset ↥T) : Z.card ≤ (Z.biUnion (fun x => N x.val)).card := by
    have h := hall (Z.image Subtype.val) (by
      intro y hy
      obtain ⟨x,_,rfl⟩ := mem_image.mp hy
      exact x.property)
    have he : (Z.image Subtype.val).biUnion N = Z.biUnion (fun x => N x.val) := by
      ext y
      simp
    rwa [card_image_of_injective _ Subtype.val_injective,he] at h
  obtain ⟨f,hf,hn⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective'
    (fun x : ↥T => N x.val)).mp hall'
  let F := fun x => if h : x ∈ T then f ⟨x,h⟩ else (0 : ℕ)
  have fi : Set.InjOn F T := by
    intro x hx y hy h
    change x ∈ T at hx
    change y ∈ T at hy
    have h' : f ⟨x,hx⟩ = f ⟨y,hy⟩ := by simpa only [F,dite_eq_left hx,dite_eq_left hy] using h
    exact congrArg Subtype.val (hf h')
  have fn (x) (hx : x ∈ T) : F x ∈ N x := by
    unfold F
    rw [dite_eq_left hx]
    exact hn ⟨x,hx⟩
  let g := fun i => F (inl i)
  have good : ok g := by
    refine ⟨fun i hi => fn (inl i) (inl_mem_disjSum.mpr hi),?_⟩
    intro x hx y hy h
    exact Sum.inl.inj (fi (inl_mem_disjSum.mpr hx) (inl_mem_disjSum.mpr hy) h)
  let L := I.filter (fun i => g i ∈ H)
  have il : L.disjSum B ⊆ T := disjSum_mono (filter_subset _ _) (by exact Subset.rfl)
  have limit : (L.disjSum B).card ≤ H.card := by
    refine card_le_card_of_injOn F ?_ (fi.mono il)
    rintro (i|i) hi
    · exact (mem_filter.mp (inl_mem_disjSum.mp hi)).2
    · exact fn (inr i) (il hi)
  rw [card_disjSum] at limit
  unfold B at limit
  rw [card_range] at limit
  have up : (hit H g : ℤ) ≤ d S := by
    change (L.card : ℤ) ≤ d S
    omega
  refine ⟨g,S,good,si,le_antisymm up (lower g good),?_,best⟩
  intro f' hf'
  exact_mod_cast up.trans (lower f' hf')
