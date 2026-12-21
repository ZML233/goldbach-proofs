import Conjectures.AntimagicGraphs.RegularGraphsComplete.CoveringExcess

namespace AntimagicResearch.RegularEven

/-- Shift a matching of a subset along an alternating path while preserving
all untouched assignments. The last position was free; the first
position becomes free. The input charts retain every slot and avoid
repetitions, so this applies unchanged to two reserved endpoints per center. -/
theorem shift_along_path {I Y : Type*} {n : ℕ} (R : I → Y → Prop)
    (f : I ↪ Y) (slot : Fin n ↪ I) (vertex : Fin (n+1) ↪ Y)
    (hmatch : ∀ i, R i (f i))
    (hold : ∀ i, f (slot i) = vertex i.castSucc)
    (hnew : ∀ i, R (slot i) (vertex i.succ))
    (hfree : vertex (Fin.last n) ∉ Set.range f) :
    ∃ g : I ↪ Y, (∀ i, R i (g i)) ∧
      (∀ i, g (slot i) = vertex i.succ) ∧
      (∀ i, i ∉ Set.range slot → g i = f i) ∧
      vertex 0 ∉ Set.range g ∧
      Set.range g ⊆ insert (vertex (Fin.last n)) (Set.range f) := by
  classical
  let new (i : I) : Y :=
    if h : i ∈ Set.range slot then vertex (Classical.choose h).succ else f i
  have atSlot (i : Fin n) : new (slot i) = vertex i.succ := by
    have h : slot i∈Set.range slot := ⟨i,rfl⟩
    simp only [new,dite_eq_left h]
    rw [slot.injective (Classical.choose_spec h)]
  have oldSlot (i : I) (hi : i∉Set.range slot) : new i=f i := by
    simp only [new,dite_eq_right hi]
  have unchanged (i : I) (hi : i ∉ Set.range slot) (j : Fin (n+1)) :
      f i ≠ vertex j := by
    intro e
    rcases Fin.eq_castSucc_or_eq_last j with ⟨k,rfl⟩|rfl
    · rw [←hold] at e
      exact hi ⟨k,(f.injective e).symm⟩
    · exact hfree ⟨i,e⟩
  have newInj : Function.Injective new := by
    intro i j h
    by_cases hi : i ∈ Set.range slot <;> by_cases hj : j ∈ Set.range slot
    · obtain ⟨i,rfl⟩ := hi
      obtain ⟨j,rfl⟩ := hj
      rw [atSlot,atSlot] at h
      have h' : i.succ=j.succ := vertex.injective h
      exact congrArg slot (Fin.succ_inj.mp h')
    · obtain ⟨i,rfl⟩ := hi
      rw [atSlot,oldSlot j hj] at h
      exact False.elim (unchanged j hj i.succ h.symm)
    · obtain ⟨j,rfl⟩ := hj
      rw [oldSlot i hi,atSlot] at h
      exact False.elim (unchanged i hi j.succ h)
    · rw [oldSlot i hi,oldSlot j hj] at h
      exact f.injective h
  let g : I ↪ Y := ⟨new,newInj⟩
  refine ⟨g,?_,atSlot,oldSlot,?_,?_⟩
  · intro i
    change R i (new i)
    by_cases h : i ∈ Set.range slot
    · obtain ⟨j,rfl⟩ := h
      rw [atSlot]
      exact hnew j
    · rw [oldSlot i h]
      exact hmatch i
  · rintro ⟨i,hi⟩
    change new i=vertex 0 at hi
    by_cases h : i∈Set.range slot
    · obtain ⟨j,rfl⟩ := h
      rw [atSlot] at hi
      have he := congrArg Fin.val (vertex.injective hi)
      simp at he
    · exact unchanged i h 0 ((oldSlot i h).symm.trans hi)
  · rintro z ⟨i,rfl⟩
    change new i∈_
    by_cases h : i ∈ Set.range slot
    · obtain ⟨j,rfl⟩ := h
      rw [atSlot]
      rcases Fin.eq_castSucc_or_eq_last j.succ with ⟨k,he⟩|he
      · rw [he,←hold k]
        exact Set.mem_insert_of_mem _ ⟨slot k,rfl⟩
      · rw [he]
        exact Set.mem_insert _ _
    · rw [oldSlot i h]
      exact Set.mem_insert_of_mem _ ⟨i,rfl⟩

end AntimagicResearch.RegularEven


namespace AntimagicResearch.RegularEven

open Finset

variable {X Y : Type*} [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable (R : X → Y → Prop) [DecidableRel R]

/-- Disjoint link family with exactly the displayed center set. -/
structure LinkPack (S : Finset X) where
  endpoints : S × Bool ↪ Y
  adjacent : ∀ i, R i.1.val (endpoints i)

omit [Fintype Y] [DecidableEq X] [DecidableEq Y] in
private theorem unoccupied_of_zero {S : Finset X} (F : LinkPack R S) {y : Y}
    (hy : load R S y = 0) : y ∉ Set.range F.endpoints := by
  rintro ⟨i,rfl⟩
  have hm : i.1.val ∈ S.filter (fun x=>R x (F.endpoints i)) :=
    mem_filter.mpr ⟨i.1.prop,F.adjacent i⟩
  exact (Finset.card_pos.mpr ⟨i.1.val,hm⟩).ne' hy

/-- Insert one new center, provided both its links are at unused endpoints. -/
noncomputable def LinkPack.insertCenter {S : Finset X} (F : LinkPack R S) {x : X}
    {a b : Y} (hab : a≠b) (ha : a∉Set.range F.endpoints) (hb : b∉Set.range F.endpoints)
    (hxa : R x a) (hxb : R x b) : LinkPack R (insert x S) := by
  classical
  let old (i : {u : X // u ∈ insert x S} × Bool) (hi : i.1.val≠x) : S × Bool :=
    (⟨i.1.val,(mem_insert.mp i.1.prop).resolve_left hi⟩,i.2)
  let atX (z : Bool) := if z then b else a
  have atX_inj : Function.Injective atX := by
    intro a b h
    cases a <;> cases b <;> simp_all [atX]
  let f (i : {u : X // u ∈ insert x S} × Bool) : Y :=
    if h : i.1.val=x then atX i.2 else F.endpoints (old i h)
  have feq (i : {u : X // u ∈ insert x S} × Bool) (hi : i.1.val=x) :
      f i=atX i.2 := by simp only [f,dite_eq_left hi]
  have fne (i : {u : X // u ∈ insert x S} × Bool) (hi : i.1.val≠x) :
      f i=F.endpoints (old i hi) := by simp only [f,dite_eq_right hi]
  have hn (q : Bool) : atX q ∉ Set.range F.endpoints := by
    cases q <;> assumption
  refine ⟨⟨f,?_⟩,?_⟩
  · intro i j e
    by_cases hi : i.1.val=x <;> by_cases hj : j.1.val=x
    · rw [feq i hi,feq j hj] at e
      exact Prod.ext (Subtype.ext (hi.trans hj.symm)) (atX_inj e)
    · rw [feq i hi,fne j hj] at e
      exact False.elim (hn i.2 ⟨old j hj,e.symm⟩)
    · rw [fne i hi,feq j hj] at e
      exact False.elim (hn j.2 ⟨old i hi,e⟩)
    · rw [fne i hi,fne j hj] at e
      have h := F.endpoints.injective e
      exact Prod.ext (Subtype.ext (congrArg (fun z : S × Bool=>z.1.val) h)) (congrArg (fun z : S × Bool=>z.2) h)
  · intro i
    change R i.1.val (f i)
    by_cases h : i.1.val=x
    · rw [feq i h]
      cases he : i.2
      · exact h.symm ▸ hxa
      · exact h.symm ▸ hxb
    · rw [fne i h]
      exact F.adjacent (old i h)

/-- Primary extremality alone forbids two uncovered right neighbors of a
single currently unused left center. This is the hypothesis `separate` of
the Hall counting part. -/
theorem maximal_separate {S : Finset X} (F : LinkPack R S)
    (hmax : ∀ T, LinkPack R T → (neighborUnion R T).card ≤ (neighborUnion R S).card) :
    ∀ ⦃u v : Y⦄, u≠v → load R S u=0 → load R S v=0 →
      ∀ ⦃x : X⦄, x∉S → R x u → ¬R x v := by
  classical
  intro u v huv hu hv x _ hxu hxv
  let F' := F.insertCenter R huv (unoccupied_of_zero R F hu) (unoccupied_of_zero R F hv) hxu hxv
  have hh := hmax (insert x S) F'
  have hs : neighborUnion R S ⊆ neighborUnion R (insert x S) := by
    unfold neighborUnion
    intro y hy
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp hy
    exact mem_biUnion.mpr ⟨i,mem_insert_of_mem hi,h⟩
  have hne : u ∈ neighborUnion R (insert x S) := mem_biUnion.mpr
    ⟨x,mem_insert_self _ _,mem_filter.mpr ⟨mem_univ u,hxu⟩⟩
  have hon : u ∉ neighborUnion R S := by
    intro uh
    obtain ⟨i,hi,hr⟩ := mem_biUnion.mp uh
    have H : i∈S.filter (fun i=>R i u) := mem_filter.mpr ⟨hi,(mem_filter.mp hr).2⟩
    exact (card_pos.mpr ⟨i,H⟩).ne' hu
  have hstrict := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hs,fun e=>hon (e.symm ▸ hne)⟩)
  omega

end AntimagicResearch.RegularEven


namespace AntimagicResearch.RegularEven
open Finset
variable {X Y : Type*} [DecidableEq X] [DecidableEq Y]
variable (R : X → Y → Prop) [DecidableRel R]

/-- Restrict a link family to the retained centers. -/
def LinkPack.restrict {S T : Finset X} (F : LinkPack R S) (h : T ⊆ S) :
    LinkPack R T where
  endpoints :=
    ⟨fun i=>F.endpoints (⟨i.1.val,h i.1.prop⟩,i.2),fun a b he=>by
      have hE := F.endpoints.injective he
      exact Prod.ext (Subtype.ext (congrArg (fun i : S × Bool=>i.1.val) hE))
        (congrArg (fun i : S × Bool=>i.2) hE)⟩
  adjacent := fun i=>F.adjacent (⟨i.1.val,h i.1.prop⟩,i.2)

/-- Add a new center after an alternating path frees one endpoint.
The second endpoint, already unused, is not part of the shifted image. -/
theorem LinkPack.augment_path {S : Finset X} (F : LinkPack R S)
    {n : ℕ} (slot : Fin n ↪ S × Bool) (vertex : Fin (n+1) ↪ Y)
    (hold : ∀ i, F.endpoints (slot i)=vertex i.castSucc)
    (hnew : ∀ i, R (slot i).1.val (vertex i.succ))
    (hfree : vertex (Fin.last n) ∉ Set.range F.endpoints)
    {x : X} {y : Y} (hy : y ∉ Set.range F.endpoints)
    (hyf : y ≠ vertex 0) (hyl : y ≠ vertex (Fin.last n))
    (hx₀ : R x (vertex 0)) (hx₁ : R x y) :
    Nonempty (LinkPack R (insert x S)) := by
  obtain ⟨g,hg,_,_,h0,hsubset⟩ := shift_along_path
    (fun i : S × Bool=>R i.1.val) F.endpoints slot vertex F.adjacent hold hnew hfree
  let F' : LinkPack R S := ⟨g,hg⟩
  have hny : y∉Set.range g := by
    intro hy'
    rcases Set.mem_insert_iff.mp (hsubset hy') with he|he
    · exact hyl he
    · exact hy he
  exact ⟨F'.insertCenter R hyf.symm h0 hny hx₀ hx₁⟩

/-- Replacing one center: remove it first, and use a freed former endpoint
as the terminus of the alternating path. -/
theorem LinkPack.exchange_path {S : Finset X} (F : LinkPack R S)
    {t x : X} (ht : t∈S) (ke : Bool)
    {n : ℕ} (slot : Fin n ↪ {v : X // v ∈ S.erase t} × Bool) (vertex : Fin (n+1) ↪ Y)
    (hold : ∀ i, ((F.restrict R (erase_subset t S)).endpoints (slot i))=vertex i.castSucc)
    (hnew : ∀ i, R (slot i).1.val (vertex i.succ))
    (hlast : vertex (Fin.last n) = F.endpoints (⟨t,ht⟩,ke))
    {y : Y} (hy : y ∉ Set.range F.endpoints)
    (hyf : y ≠ vertex 0) (hx₀ : R x (vertex 0)) (hx₁ : R x y) :
    Nonempty (LinkPack R (insert x (S.erase t))) := by
  let F' := F.restrict R (erase_subset t S)
  have hfree : vertex (Fin.last n) ∉ Set.range F'.endpoints := by
    rintro ⟨i,he⟩
    change F.endpoints (⟨i.1.val,erase_subset t S i.1.prop⟩,i.2) = vertex (Fin.last n) at he
    rw [hlast] at he
    have he' := congrArg (fun a : S × Bool=>a.1.val) (F.endpoints.injective he)
    exact (mem_erase.mp i.1.prop).1 he'
  have hy' : y ∉ Set.range F'.endpoints := by
    rintro ⟨i,hi⟩
    exact hy ⟨⟨⟨i.1.val,erase_subset t S i.1.prop⟩,i.2⟩,hi⟩
  have hyl : y ≠ vertex (Fin.last n) := fun h=>hy ⟨⟨⟨t,ht⟩,ke⟩,hlast.symm.trans h.symm⟩
  exact F'.augment_path R slot vertex hold hnew hfree hy' hyf hyl hx₀ hx₁

end AntimagicResearch.RegularEven
