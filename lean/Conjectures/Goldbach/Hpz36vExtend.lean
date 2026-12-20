import Mathlib
import ResearchSupport.Defs
private theorem audit_extend_forward (F : Finset (Finset ℕ)) (D X : Finset ℕ)
    (hDX : D ⊆ X)
    (hx : ∀ E ∈ F, (E ∩ X).Nonempty)
    (hmin : ∀ Y ⊆ X, (∀ E ∈ F, (E ∩ Y).Nonempty) → X = Y) :
    ∃ w : ℕ → Finset ℕ, (∀ x ∈ D, w x ∈ F ∧ w x ∩ D = {x}) ∧
      ∀ E ∈ F, Disjoint E D → (E \ D.biUnion w).Nonempty := by
  classical
  have he (x : ℕ) (hxd : x ∈ D) : ∃ E ∈ F, E ∩ X = {x} := by
    have hxx : x ∈ X := hDX hxd
    have hmiss : ¬ ∀ E ∈ F, (E ∩ X.erase x).Nonempty := by
      intro hh
      have heq := hmin (X.erase x) (Finset.erase_subset _ _) hh
      have hm : x ∈ X.erase x := heq ▸ hxx
      exact Finset.notMem_erase x X hm
    push_neg at hmiss
    obtain ⟨E,hEF,hn0⟩ := hmiss
    have hn : ¬ (E ∩ X.erase x).Nonempty := Finset.not_nonempty_iff_eq_empty.mpr hn0
    obtain ⟨y,hy⟩ := hx E hEF
    have hyx : y = x := by
      by_contra hne
      have hE : y ∈ E := (Finset.mem_inter.mp hy).1
      have hX : y ∈ X := (Finset.mem_inter.mp hy).2
      exact hn ⟨y, Finset.mem_inter.mpr ⟨hE,Finset.mem_erase.mpr ⟨hne,hX⟩⟩⟩
    refine ⟨E,hEF,?_⟩
    ext t
    constructor
    · intro ht
      apply Finset.mem_singleton.mpr
      by_contra hne
      exact hn ⟨t,Finset.mem_inter.mpr
        ⟨(Finset.mem_inter.mp ht).1,Finset.mem_erase.mpr ⟨hne,(Finset.mem_inter.mp ht).2⟩⟩⟩
    · intro ht
      have ht' := Finset.mem_singleton.mp ht
      simpa [ht',hyx] using hy
  let w : ℕ → Finset ℕ := fun x => if hh : x ∈ D then (he x hh).choose else ∅
  have hw (x : ℕ) (hxd : x ∈ D) : w x ∈ F ∧ w x ∩ X = {x} := by
    simpa [w, hxd] using (he x hxd).choose_spec
  refine ⟨w, ?_, ?_⟩
  · intro x hxd
    refine ⟨(hw x hxd).1, ?_⟩
    ext t
    constructor
    · intro ht
      have ht' : t ∈ w x ∩ X := Finset.mem_inter.mpr
        ⟨(Finset.mem_inter.mp ht).1,hDX (Finset.mem_inter.mp ht).2⟩
      rwa [(hw x hxd).2] at ht'
    · intro ht
      have htx := Finset.mem_singleton.mp ht
      subst t
      have hx' : x ∈ w x ∩ X := by rw [(hw x hxd).2]; simp
      exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx').1,hxd⟩
  · intro E hEF hED
    obtain ⟨y,hy⟩ := hx E hEF
    have hye := (Finset.mem_inter.mp hy).1
    have hyx := (Finset.mem_inter.mp hy).2
    refine ⟨y,Finset.mem_sdiff.mpr ⟨hye,?_⟩⟩
    intro hm
    obtain ⟨x,hxd,hyw⟩ := Finset.mem_biUnion.mp hm
    have hxy : y ∈ w x ∩ X := Finset.mem_inter.mpr ⟨hyw,hyx⟩
    rw [(hw x hxd).2] at hxy
    have hyx' := Finset.mem_singleton.mp hxy
    exact Finset.disjoint_left.mp hED hye (hyx' ▸ hxd)



private theorem dotExtendConstruct {α : Type*} [DecidableEq α]
    (D : Finset α) (F : Finset (Finset α)) (w : α → Finset α)
    (hw : ∀ x ∈ D, w x ∈ F ∧ w x ∩ D = {x})
    (hrest : ∀ E ∈ F, Disjoint E D → (E \ D.biUnion w).Nonempty) :
    let S := D ∪ (F.biUnion id \ D.biUnion w)
    D ⊆ S ∧ (∀ E ∈ F, (E ∩ S).Nonempty) ∧
      ∀ x ∈ D, w x ∩ S = {x} := by
  classical
  dsimp only
  constructor
  · exact Finset.subset_union_left
  constructor
  · intro E hE
    by_cases hED : (E ∩ D).Nonempty
    · obtain ⟨y, hy⟩ := hED
      obtain ⟨hyE, hyD⟩ := Finset.mem_inter.mp hy
      exact ⟨y, Finset.mem_inter.mpr ⟨hyE, Finset.mem_union.mpr (Or.inl hyD)⟩⟩
    · have hDis : Disjoint E D :=
        Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hED)
      obtain ⟨y, hy⟩ := hrest E hE hDis
      obtain ⟨hyE, hyNot⟩ := Finset.mem_sdiff.mp hy
      have hyU : y ∈ F.biUnion id := Finset.mem_biUnion.mpr ⟨E, hE, hyE⟩
      exact ⟨y, Finset.mem_inter.mpr ⟨hyE,
        Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hyU, hyNot⟩))⟩⟩
  · intro x hx
    obtain ⟨hwF, hwD⟩ := hw x hx
    ext y
    constructor
    · intro hy
      obtain ⟨hyw, hyS⟩ := Finset.mem_inter.mp hy
      rcases Finset.mem_union.mp hyS with hyD | hyDiff
      · have h : y ∈ w x ∩ D := Finset.mem_inter.mpr ⟨hyw, hyD⟩
        rwa [hwD] at h
      · exact False.elim ((Finset.mem_sdiff.mp hyDiff).2
          (Finset.mem_biUnion.mpr ⟨x, hx, hyw⟩))
    · intro hy
      have hyEq : y = x := Finset.mem_singleton.mp hy
      subst y
      have hxwD : x ∈ w x ∩ D := by rw [hwD]; simp
      exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hxwD).1,
        Finset.mem_union.mpr (Or.inl hx)⟩




open scoped Classical in
private theorem tupleEntropyMinimalHit {α : Type*} [DecidableEq α]
    (F : Finset (Finset α)) (S : Finset α)
    (hS : ∀ E ∈ F, (E ∩ S).Nonempty) :
    ∃ X : Finset α, X ⊆ S ∧ (∀ E ∈ F, (E ∩ X).Nonempty) ∧
      ∀ Y : Finset α, Y ⊆ X → (∀ E ∈ F, (E ∩ Y).Nonempty) → X = Y := by
  classical
  let C := S.powerset.filter (fun T => ∀ E ∈ F, (E ∩ T).Nonempty)
  have hC : C.Nonempty := ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), hS⟩⟩
  obtain ⟨X, hXC, hmin⟩ := Finset.exists_min_image C Finset.card hC
  have hXC' := Finset.mem_filter.mp hXC
  have hXS : X ⊆ S := Finset.mem_powerset.mp hXC'.1
  refine ⟨X, hXS, hXC'.2, ?_⟩
  intro Y hYX hY
  have hYC : Y ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hYX.trans hXS), hY⟩
  exact (Finset.eq_of_subset_of_card_le hYX (hmin Y hYC)).symm


theorem Conjectures.Goldbach.Hpz36vExtend : by
  classical
  exact
    ∀ (F : Finset (Finset ℕ)) (D : Finset ℕ),
      let hit := fun X : Finset ℕ => ∀ E ∈ F, (E ∩ X).Nonempty
      ((∃ X : Finset ℕ, D ⊆ X ∧ hit X ∧ ∀ Y ⊆ X, hit Y → X = Y) ↔
       (∃ w : ℕ → Finset ℕ, (∀ x ∈ D, w x ∈ F ∧ w x ∩ D = {x}) ∧
          ∀ E ∈ F, Disjoint E D → (E \ D.biUnion w).Nonempty)) := by
  classical
  intro F D
  dsimp only
  constructor
  · rintro ⟨X,hDX,hX,hmin⟩
    exact audit_extend_forward F D X hDX hX hmin
  · rintro ⟨w,hw,hrest⟩
    let S := D ∪ (F.biUnion id \ D.biUnion w)
    have hS : D ⊆ S ∧ (∀ E ∈ F, (E ∩ S).Nonempty) ∧ ∀ x ∈ D, w x ∩ S = {x} :=
      dotExtendConstruct D F w hw hrest
    obtain ⟨X,hXS,hX,hmin⟩ := tupleEntropyMinimalHit F S hS.2.1
    refine ⟨X, ?_, hX,hmin⟩
    intro x hx
    obtain ⟨y,hy⟩ := hX (w x) (hw x hx).1
    have hyS : y ∈ w x ∩ S := Finset.mem_inter.mpr
      ⟨(Finset.mem_inter.mp hy).1, hXS (Finset.mem_inter.mp hy).2⟩
    rw [hS.2.2 x hx] at hyS
    have heq := Finset.mem_singleton.mp hyS
    exact heq ▸ (Finset.mem_inter.mp hy).2
