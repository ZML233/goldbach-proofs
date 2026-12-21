import Conjectures.AntimagicGraphs.RegularGraphsComplete.CoveringEscape

namespace AntimagicResearch.RegularEven

open Finset
variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable (R : X → Y → Prop) [DecidableRel R]

/-- Move a center from the link family to the ordinary matching when
one of its endpoints was not receiving a matching edge. -/
private theorem drop_link {S : Finset X} (F : LinkPack R S)
    (f : {x : X // x∉S} ↪ Y) (hf : ∀ x, R x.val (f x))
    (c : S) (y : Y) (hcy : R c.val y) (hmiss : y ∉ Set.range f) :
    ∃ (_ : LinkPack R (S.erase c.val)) (g : {x : X // x ∉ S.erase c.val} ↪ Y),
      ∀ x, R x.val (g x) := by
  classical
  let t := c.val
  let W := {x : X // x∉S.erase t}
  let old (u : W) (h : u.val≠t) : {x : X // x∉S} := ⟨u.val,fun hu=>u.prop (mem_erase.mpr ⟨h,hu⟩)⟩
  let g (u : W) : Y := if h : u.val=t then y else f (old u h)
  have gT (u : W) (h : u.val=t) : g u=y := by simp only [g,dite_eq_left h]
  have gS (u : W) (h : u.val≠t) : g u=f (old u h) := by simp only [g,dite_eq_right h]
  refine ⟨F.restrict R (erase_subset t S),⟨g,?_⟩,?_⟩
  · intro u v h
    by_cases hu : u.val=t <;> by_cases hv : v.val=t
    · exact Subtype.ext (hu.trans hv.symm)
    · rw [gT u hu,gS v hv] at h
      exact False.elim (hmiss ⟨old v hv,h.symm⟩)
    · rw [gS u hu,gT v hv] at h
      exact False.elim (hmiss ⟨old u hu,h⟩)
    · rw [gS u hu,gS v hv] at h
      exact Subtype.ext (congrArg (fun u : {x : X // x∉S}=>u.val) (f.injective h))
  · intro u
    change R u.val (g u)
    by_cases hu : u.val=t
    · rw [gT u hu,hu]
      exact hcy
    · rw [gS u hu]
      exact hf (old u hu)

/-- In a minimum covering pair every link endpoint is already matched,
as required when choosing one reserved edge at each right vertex. -/
theorem exists_covering_pair_min {d : ℕ} (hd : 3≤d)
    (ld : ∀ x : X, (leftNeighbors R x).card=d)
    (rd : ∀ y : Y, load R univ y≤d+1) :
    ∃ (S : Finset X) (F : LinkPack R S) (f : {x : X // x∉S} ↪ Y),
      (∀ x, R x.val (f x)) ∧ (∀ i, F.endpoints i ∈ Set.range f) ∧
      (∀ (T : Finset X), LinkPack R T → ∀ (g : {x : X // x∉T} ↪ Y),
        (∀ x, R x.val (g x)) → S.card ≤ T.card) := by
  classical
  let P (n : ℕ) := ∃ (S : Finset X) (_ : LinkPack R S) (f : {x : X // x∉S} ↪ Y),
    (∀ x, R x.val (f x)) ∧ S.card=n
  obtain ⟨S,F,f,hf⟩ := exists_covering_pair R hd ld rd
  have hp : ∃ n, P n := ⟨S.card,S,F,f,hf,rfl⟩
  obtain ⟨T,FT,g,hg,hn⟩ := Nat.find_spec hp
  have hmin (U : Finset X) (FU : LinkPack R U) (e : {x : X // x∉U} ↪ Y)
      (he : ∀ x, R x.val (e x)) : T.card ≤ U.card :=
    hn.trans_le (Nat.find_min' hp ⟨U,FU,e,he,rfl⟩)
  refine ⟨T,FT,g,hg,?_,hmin⟩
  intro i
  by_contra h
  obtain ⟨F',f',h'⟩ := drop_link R FT g hg i.1 (FT.endpoints i) (FT.adjacent i) h
  have hb := hmin (T.erase i.1.val) F' f' h'
  exact (card_erase_lt_of_mem i.1.prop).not_ge hb

/-- Minimality in fact matches every neighbor of each link center,
including neighbors not used by its two link edges. -/
theorem center_neighbors_matched {S : Finset X} (F : LinkPack R S)
    (g : {x : X // x∉S} ↪ Y) (hg : ∀ x, R x.val (g x))
    (hmin : ∀ (T : Finset X), LinkPack R T → ∀ (f : {x : X // x∉T} ↪ Y),
        (∀ x, R x.val (f x)) → S.card ≤ T.card)
    (c : S) (y : Y) (h : R c.val y) : y ∈ Set.range g := by
  classical
  by_contra hmiss
  obtain ⟨F',f',h'⟩ := drop_link R F g hg c y h hmiss
  exact (card_erase_lt_of_mem c.prop).not_ge (hmin _ F' f' h')

/-- Keep all prescribed matching edges when reserving one neighbor per
right vertex; fill other right vertices by any available edge. -/
theorem extend_reservation {A : Type*} (f : A ↪ Y) (left : A → X)
    (hf : ∀ x, R (left x) (f x)) (hY : ∀ y, ∃ x, R x y) :
    ∃ σ : Y → X, (∀ y, R (σ y) y) ∧ ∀ x, σ (f x)=left x := by
  classical
  let σ (y : Y) := if h : y∈Set.range f then left (Classical.choose h)
    else Classical.choose (hY y)
  have ha (y : Y) (h : y ∈ Set.range f) :
      σ y = left (Classical.choose h) := by simp only [σ,dite_eq_left h]
  have hb (y : Y) (h : y ∉ Set.range f) :
      σ y = Classical.choose (hY y) := by simp only [σ,dite_eq_right h]
  refine ⟨σ,?_,?_⟩
  · intro y
    by_cases hy : y∈Set.range f
    · rw [ha y hy]
      let u : A := Classical.choose hy
      have hu : f u=y := Classical.choose_spec hy
      change R (left u) y
      rw [←hu]
      exact hf u
    · rw [hb y hy]
      exact Classical.choose_spec (hY y)
  · intro x
    have hm : f x ∈ Set.range f := ⟨x,rfl⟩
    rw [ha (f x) hm, f.injective (Classical.choose_spec hm)]

abbrev Full (d : ℕ) := {x : X // (leftNeighbors R x).card=d}

/-- Reservations and links on an arbitrary left part: only the full-degree
left vertices require coverage. Every right vertex has exactly one selected
left neighbor, and no selected edge is a link edge. -/
theorem covering_reservation {d : ℕ} (hd : 3≤d)
    (rd : ∀ y : Y, load R univ y≤d+1) (hY : ∀ y, ∃ x, R x y) :
    let B := Full R d
    let U : B → Y → Prop := fun x y=>R x.val y
    ∃ (S : Finset B) (F : LinkPack U S) (f : {x : B // x∉S} ↪ Y) (σ : Y → X),
      (∀ x, R x.val.val (f x) ∧ σ (f x)=x.val.val) ∧
      (∀ i, F.endpoints i ∈ Set.range f ∧ σ (F.endpoints i) ≠ i.1.val.val) ∧
      (∀ y, R (σ y) y) ∧
      (∀ c : S, ∀ y, R c.val.val y → σ y≠c.val.val) := by
  classical
  dsimp only
  let B := Full R d
  let U : B → Y → Prop := fun x y=>R x.val y
  let _ : DecidableRel U := fun x y=>inferInstanceAs (Decidable (R x.val y))
  have ld (x : B) : (leftNeighbors U x).card=d := x.prop
  have rU (y : Y) : load U univ y≤d+1 := by
    let W := (univ : Finset B).filter (fun x=>U x y)
    have hsub : W.image Subtype.val ⊆ (univ : Finset X).filter (fun x=>R x y) := by
      intro z hz
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hu).2⟩
    have hh := card_le_card hsub
    rw [card_image_of_injective _ Subtype.val_injective] at hh
    exact hh.trans (rd y)
  obtain ⟨S,F,f,hf,hcover,hmin⟩ := exists_covering_pair_min U hd ld rU
  obtain ⟨σ,hσ,hσmatch⟩ := extend_reservation R f (fun i=>i.val.val) hf hY
  have noCenter (c : S) (y : Y) (h : R c.val.val y) : σ y≠c.val.val := by
    obtain ⟨u,he⟩ := center_neighbors_matched U F f hf hmin c y h
    rw [←he,hσmatch]
    exact fun e=>u.prop ((Subtype.ext e).symm ▸ c.prop)
  exact ⟨S,F,f,σ,fun u=>⟨hf u,hσmatch u⟩,
    fun i=>⟨hcover i,noCenter i.1 _ (F.adjacent i)⟩,hσ,noCenter⟩

end AntimagicResearch.RegularEven
