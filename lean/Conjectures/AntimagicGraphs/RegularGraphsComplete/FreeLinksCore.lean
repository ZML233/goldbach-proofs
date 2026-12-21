import Conjectures.AntimagicGraphs.RegularGraphsComplete.CoveringMin

namespace AntimagicResearch.RegularEven

open Finset SimpleGraph
variable {A X Y : Type*} [Fintype A] [Fintype X] [Fintype Y]
variable [DecidableEq A] [DecidableEq X] [DecidableEq Y]

/-- The centers of the link family are fixed; each center has two distinct
endpoint slots and all right endpoints are globally distinct. -/
structure SliceLinks (R : X → Y → Prop) (host : A ↪ X) where
  endpoint : A × Bool ↪ Y
  valid : ∀ i, R (host i.1) (endpoint i)

namespace SliceLinks
variable {R : X → Y → Prop} {host : A ↪ X} (F : SliceLinks R host)

def Used (y : Y) : Prop := y ∈ Set.range F.endpoint

def LinkAt (x : X) (y : Y) : Prop := ∃ i, host i.1=x ∧ F.endpoint i=y

def residual (σ : Y → X) (x : X) (y : Y) : Prop :=
  R x y ∧ σ y≠x ∧ ¬ F.LinkAt x y

def bipGraph (r : X → Y → Prop) : SimpleGraph (X ⊕ Y) where
  Adj a b := match a,b with
    | .inl a, .inr b => r a b
    | .inr b, .inl a => r a b
    | .inl _, .inl _ => False
    | .inr _, .inr _ => False
  symm := ⟨by intro a b h; cases a <;> cases b <;> exact h⟩
  loopless := ⟨by intro a; cases a <;> exact id⟩

abbrev graph (σ : Y → X) := bipGraph (F.residual σ)

noncomputable local instance instResidual (σ : Y → X) : DecidableRel (F.residual σ) :=
  fun _ _ => Classical.propDecidable _
noncomputable local instance instGraph (σ : Y → X) : DecidableRel (F.graph σ).Adj := Classical.decRel _

noncomputable def degreeAt (σ : Y → X) (v : X ⊕ Y) : ℕ := (F.graph σ).degree v
noncomputable def leftFin (σ : Y → X) (x : X) : Finset Y := leftNeighbors (F.residual σ) x
@[simp] theorem mem_leftFin (σ : Y → X) (x : X) (y : Y) :
    y ∈ F.leftFin σ x ↔ F.residual σ x y := by simp [leftFin,leftNeighbors]

theorem degree_left (σ : Y → X) (x : X) :
    F.degreeAt σ (Sum.inl x) = (F.leftFin σ x).card := by
  classical
  unfold degreeAt leftFin
  rw [←SimpleGraph.card_neighborFinset_eq_degree]
  have he : (F.graph σ).neighborFinset (Sum.inl x) =
      (leftNeighbors (F.residual σ) x).image Sum.inr := by
    ext z
    rw [mem_neighborFinset]
    cases z <;> simp [graph,bipGraph,leftNeighbors]
  rw [he,card_image_of_injective _ Sum.inr_injective]

theorem center_profile (σ : Y → X) [DecidableRel R] (a : A)
    (hσ : ∀ y, R (host a) y → σ y ≠ host a) :
    F.degreeAt σ (Sum.inl (host a)) = (leftNeighbors R (host a)).card-2 := by
  classical
  rw [F.degree_left]
  let b := F.endpoint (a,false)
  let c := F.endpoint (a,true)
  have different : b≠c := fun h=>Bool.noConfusion (congrArg Prod.snd (F.endpoint.injective h))
  have hx (z : Y) : F.LinkAt (host a) z ↔ b=z ∨ c=z := by
    constructor
    · rintro ⟨⟨i,j⟩,hi,hj⟩
      have he : i=a := host.injective hi
      subst i
      cases j with
      | false => exact Or.inl hj
      | true => exact Or.inr hj
    · rintro (h|h)
      · exact ⟨(a,false),rfl,h⟩
      · exact ⟨(a,true),rfl,h⟩
  have he : leftNeighbors (F.residual σ) (host a) =
      leftNeighbors R (host a) \ ({b,c} : Finset Y) := by
    ext z
    simp only [leftNeighbors,mem_filter,mem_univ,true_and,mem_sdiff,
      mem_insert,mem_singleton,residual,hx]
    constructor
    · rintro ⟨hr,_,hn⟩
      exact ⟨hr,fun h=>hn (h.elim (fun h=>Or.inl h.symm) (fun h=>Or.inr h.symm))⟩
    · rintro ⟨hr,hn⟩
      exact ⟨hr,hσ z hr,fun h=>hn (h.elim (fun h=>Or.inl h.symm) (fun h=>Or.inr h.symm))⟩
  have hsub : ({b,c} : Finset Y) ⊆ leftNeighbors R (host a) := by
    intro z hz
    rcases mem_insert.mp hz with hz|hz
    · subst z; exact mem_filter.mpr ⟨mem_univ _,F.valid (a,false)⟩
    · have h := mem_singleton.mp hz
      subst z; exact mem_filter.mpr ⟨mem_univ _,F.valid (a,true)⟩
  rw [leftFin,he,card_sdiff_of_subset hsub]
  simp [different]

noncomputable def replace (i : A × Bool) (w : Y) (hw : ¬F.Used w)
    (h : R (host i.1) w) : SliceLinks R host := by
  classical
  let f := F.endpoint.trans ((Equiv.swap (F.endpoint i) w).toEmbedding)
  refine ⟨f,?_⟩
  intro j
  change R (host j.1) (Equiv.swap (F.endpoint i) w (F.endpoint j))
  by_cases hj : j=i
  · rw [hj,Equiv.swap_apply_left]
    exact h
  · rw [Equiv.swap_apply_of_ne_of_ne (fun e=>hj (F.endpoint.injective e)) (fun e=>hw ⟨j,e⟩)]
    exact F.valid j

theorem replace_at (i : A × Bool) (w : Y) (hw : ¬F.Used w) (h : R (host i.1) w) :
    (F.replace i w hw h).endpoint i = w := by
  change Equiv.swap (F.endpoint i) w (F.endpoint i)=w
  exact Equiv.swap_apply_left _ _

theorem replace_other (i : A × Bool) (w : Y) (hw : ¬F.Used w) (h : R (host i.1) w)
    (j : A × Bool) (hj : j≠i) : (F.replace i w hw h).endpoint j = F.endpoint j := by
  change Equiv.swap (F.endpoint i) w (F.endpoint j) = _
  rw [Equiv.swap_apply_of_ne_of_ne (fun e=>hj (F.endpoint.injective e)) (fun e=>hw ⟨j,e⟩)]

theorem unlinked_after_replacement (i : A × Bool) (w : Y)
    (hw : ¬F.Used w) (h : R (host i.1) w) :
    ¬(F.replace i w hw h).Used (F.endpoint i) := by
  rintro ⟨v,hv⟩
  by_cases hv' : v=i
  · subst v
    rw [replace_at] at hv
    exact hw ⟨i,hv.symm⟩
  · rw [replace_other F i w hw h v hv'] at hv
    exact hv' (F.endpoint.injective hv)

def Free (good : Y → Prop) (a : A) : Prop :=
  ∃ b : Bool, good (F.endpoint (a,b))

noncomputable def freeCenters (good : Y → Prop) : Finset A :=
  by classical exact (univ : Finset A).filter (F.Free good)

theorem free_count_bound (good : Y → Prop)
    (U : Finset Y) (h : ∀ y∈U, F.Used y ∧ good y) :
    U.card≤2*(F.freeCenters good).card := by
  classical
  let C := F.freeCenters good
  let pts (a : A) := (univ : Finset Bool).image (fun b=>F.endpoint (a,b))
  have hs : U ⊆ C.biUnion pts := by
    intro y hy
    obtain ⟨⟨⟨a,b⟩,rfl⟩,hg⟩ := h y hy
    exact mem_biUnion.mpr ⟨a,show a ∈ F.freeCenters good from mem_filter.mpr ⟨mem_univ _,⟨b,hg⟩⟩,
      mem_image.mpr ⟨b,mem_univ _,rfl⟩⟩
  have he (a : A) : (pts a).card=2 := by
    rw [card_image_of_injective _ (fun a b e=>congrArg Prod.snd (F.endpoint.injective e)),
      card_univ,Fintype.card_bool]
  calc
    U.card ≤ (C.biUnion pts).card := card_le_card hs
    _ ≤ ∑ a ∈ C,(pts a).card := card_biUnion_le
    _ = 2*C.card := by simp [he,Nat.mul_comm]

end SliceLinks
end AntimagicResearch.RegularEven
