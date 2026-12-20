import Mathlib

open Finset Sum
set_option maxHeartbeats 1200000 in
theorem Conjectures.Goldbach.Hpq18vUncertainChain : (by
  classical
  exact
    ∀ (I : Finset ℕ) (D : ℕ → Finset ℕ),
      let ok := fun f : ℕ → ℕ => (∀ i ∈ I, f i ∈ D i) ∧ Set.InjOn f (I : Set ℕ)
      let hit := fun (H : Finset ℕ) (f : ℕ → ℕ) => (I.filter (fun i => f i ∈ H)).card
      (∃ f, ok f) →

      ∀ (n : ℕ) (H : ℕ → Finset ℕ), (∀ i < n, H i ⊆ H (i+1)) →
        ∃ f, ok f ∧ (∀ i < n, ∀ g, ok g → hit (H i) f ≤ hit (H i) g) ∧
          ∀ (w : ℕ → ℚ), (∀ i < n, 0 ≤ w i) → ∀ g, ok g →
            (∑ i ∈ Finset.range n, w i * hit (H i) f) ≤
            ∑ i ∈ Finset.range n, w i * hit (H i) g) := by

  classical
  intro I D ok hit feas n H hn
  have inc {i j : ℕ} (h : i ≤ j) (hj : j < n) : H i ⊆ H j := by
    induction j, h using Nat.le_induction with
    | base => exact Subset.rfl
    | succ j he ih => exact (ih (by omega)).trans (hn j (by omega))
  obtain ⟨q,hq⟩ := feas
  have best (i : ℕ) : ∃ f, ok f ∧ ∀ g, ok g → hit (H i) f ≤ hit (H i) g := by
    have he : ∃ k : ℕ, ∃ f, ok f ∧ hit (H i) f = k := ⟨_,q,hq,rfl⟩
    obtain ⟨f,hf,e⟩ := Nat.find_spec he
    exact ⟨f,hf,fun g hg => e.le.trans (Nat.find_min' he ⟨g,hg,rfl⟩)⟩
  let Q := fun i => Classical.choose (best i)
  have qo (i) : ok (Q i) := (Classical.choose_spec (best i)).1
  let free := fun i => H i \ I.image (Q i)
  let cap := fun i => (free i).card
  have size (i) : cap i + hit (H i) (Q i) = (H i).card := by
    let L := I.filter (fun x => Q i x ∈ H i)
    have eq : H i ∩ I.image (Q i) = L.image (Q i) := by
      ext y
      constructor
      · intro hy
        obtain ⟨hy,h⟩ := mem_inter.mp hy
        obtain ⟨x,hx,rfl⟩ := mem_image.mp h
        exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,hy⟩,rfl⟩
      · intro hy
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
        exact mem_inter.mpr ⟨(mem_filter.mp hx).2,mem_image_of_mem _ (mem_filter.mp hx).1⟩
    have sz := card_sdiff_add_card_inter (H i) (I.image (Q i))
    have inj : Set.InjOn (Q i) L := (qo i).2.mono (fun x hx => (mem_filter.mp hx).1)
    rw [eq,card_image_iff.mpr inj] at sz
    exact sz
  let B := (range n).biUnion (fun i => range (cap i))
  have onB (z : ℕ) (hz : z ∈ B) : ∃ i, i < n ∧ z < cap i := by
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp hz
    exact ⟨i,mem_range.mp hi,mem_range.mp h⟩
  let stage := fun z => if h : z ∈ B then Nat.find (onB z h) else 0
  have st (z : ℕ) (hz : z ∈ B) : stage z < n ∧ z < cap (stage z) := by
    unfold stage
    rw [dite_eq_left hz]
    exact Nat.find_spec (onB z hz)
  have early (i z : ℕ) (hi : i < n) (hz : z < cap i) : z ∈ B ∧ stage z ≤ i := by
    have mem : z ∈ B := mem_biUnion.mpr ⟨i,mem_range.mpr hi,mem_range.mpr hz⟩
    refine ⟨mem,?_⟩
    unfold stage
    rw [dite_eq_left mem]
    exact Nat.find_min' (onB z mem) ⟨hi,hz⟩
  let T := I.disjSum B
  let N : (ℕ ⊕ ℕ) → Finset ℕ := Sum.elim D (fun z => H (stage z))
  have hall (U : Finset (ℕ ⊕ ℕ)) (hu : U ⊆ T) : U.card ≤ (U.biUnion N).card := by
    have a : U.toLeft ⊆ I := fun i hi => inl_mem_disjSum.mp (hu (mem_toLeft.mp hi))
    have b : U.toRight ⊆ B := fun i hi => inr_mem_disjSum.mp (hu (mem_toRight.mp hi))
    have l (f) (hf : ok f) : U.toLeft.image f ⊆ U.biUnion N := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact mem_biUnion.mpr ⟨inl x,mem_toLeft.mp hx,hf.1 x (a hx)⟩
    have ci (f) (hf : ok f) : (U.toLeft.image f).card = U.toLeft.card :=
      card_image_iff.mpr (hf.2.mono (fun i hi => a hi))
    rw [← card_toLeft_add_card_toRight (u:=U)]
    by_cases he : U.toRight.Nonempty
    · obtain ⟨z,hz,hmax⟩ := U.toRight.exists_max_image stage he
      let i := stage z
      have hi := (st z (b hz)).1
      have rc : U.toRight ⊆ range (cap i) := by
        intro v hv
        have se := st v (b hv)
        have test := hmax v hv
        exact mem_range.mpr (by
          by_cases h : v ≤ z
          · exact h.trans_lt (st z (b hz)).2
          have e : stage z ≤ stage v := (early _ z se.1 (by omega)).2
          have eq : stage v = i := le_antisymm test e
          exact eq ▸ se.2)
      have cover : free i ⊆ U.biUnion N :=
        fun y hy => mem_biUnion.mpr ⟨inr z,mem_toRight.mp hz,(mem_sdiff.mp hy).1⟩
      have dj : Disjoint (U.toLeft.image (Q i)) (free i) := by
        apply Finset.disjoint_left.mpr
        exact fun y hy h' => (mem_sdiff.mp h').2 (image_mono (Q i) a hy)
      have sz := card_le_card (union_subset (l _ (qo i)) cover)
      rw [card_union_of_disjoint dj,ci _ (qo i)] at sz
      have bb := card_le_card rc
      rw [card_range] at bb
      exact (Nat.add_le_add_left bb _).trans sz
    · rw [not_nonempty_iff_eq_empty.mp he,card_empty,Nat.add_zero,← ci q hq]
      exact card_le_card (l _ hq)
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
  have minHit (i : ℕ) (hi : i < n) (p) (hp : ok p) : hit (H i) g ≤ hit (H i) p := by
    let L := I.filter fun x => g x ∈ H i
    have incL : L.disjSum (range (cap i)) ⊆ T :=
      disjSum_mono (filter_subset _ _) (fun z hz => (early i z hi (mem_range.mp hz)).1)
    have limit : (L.disjSum (range (cap i))).card ≤ (H i).card := by
      refine card_le_card_of_injOn F ?_ (fi.mono incL)
      rintro (x|x) hx
      · exact (mem_filter.mp (inl_mem_disjSum.mp hx)).2
      · have mem := early i x hi (mem_range.mp (inr_mem_disjSum.mp hx))
        exact inc mem.2 hi (fn (inr x) (incL hx))
    rw [card_disjSum,card_range] at limit
    apply le_trans _ ((Classical.choose_spec (best i)).2 p hp)
    change L.card ≤ hit (H i) (Q i)
    have := size i
    omega
  refine ⟨g,good,minHit,?_⟩
  intro w hw p hp
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (by
    exact_mod_cast minHit i (mem_range.mp hi) p hp) (hw i (mem_range.mp hi))
