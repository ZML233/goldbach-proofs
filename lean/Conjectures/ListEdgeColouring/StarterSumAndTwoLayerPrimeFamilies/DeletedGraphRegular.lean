import Conjectures.ListEdgeColouring.PfaffianCrossingBridgeAndTwinObstruction

open Finset
open scoped Classical

namespace StarterResearch

abbrev V2 (p : ℕ) := Fin (p+p)
abbrev E2 (p : ℕ) := {e : Sym2 (V2 p) // ¬e.IsDiag}

def finToLayers (p : ℕ) [NeZero p] : V2 p ≃ (Bool × ZMod p) :=
  finSumFinEquiv.symm.trans {
    toFun := fun u => u.elim (fun x=>(false,ZMod.finEquiv p x)) (fun x=>(true,ZMod.finEquiv p x))
    invFun := fun v => if v.1 then Sum.inr ((ZMod.finEquiv p).symm v.2)
      else Sum.inl ((ZMod.finEquiv p).symm v.2)
    left_inv := by intro x; cases x <;> simp
    right_inv := by rintro ⟨b,x⟩; cases b <;> simp }

@[simp] theorem finToLayers_left (p : ℕ) [NeZero p] (x : Fin p) :
    finToLayers p (Fin.castAdd p x) = (false,ZMod.finEquiv p x) := by
  simp [finToLayers,finSumFinEquiv_symm_apply_castAdd]

@[simp] theorem finToLayers_right (p : ℕ) [NeZero p] (x : Fin p) :
    finToLayers p (Fin.natAdd p x) = (true,ZMod.finEquiv p x) := by
  change Sum.elim _ _ (finSumFinEquiv.symm (Fin.natAdd p x)) = _
  rw [finSumFinEquiv_symm_apply_natAdd]
  rfl

noncomputable def edgeEquiv (p : ℕ) [NeZero p] :
    E2 p ≃ {e : Sym2 (Bool × ZMod p) // ¬e.IsDiag} where
  toFun e := ⟨e.1.map (finToLayers p),fun h=>e.2 ((Sym2.isDiag_map (finToLayers p).injective).mp h)⟩
  invFun e := ⟨e.1.map (finToLayers p).symm,fun h=>e.2 ((Sym2.isDiag_map (finToLayers p).symm.injective).mp h)⟩
  left_inv e := by
    apply Subtype.ext
    exact (Sym2.map_map _).trans (by simp [Sym2.map_id'])
  right_inv e := by
    apply Subtype.ext
    exact (Sym2.map_map _).trans (by simp [Sym2.map_id'])

theorem left_ne_right {p : ℕ} (x y : Fin p) : Fin.castAdd p x ≠ Fin.natAdd p y := by
  intro e
  have h := congrArg Fin.val e
  simp at h
  omega

def horizontal (p : ℕ) (x d : Fin p) : E2 p :=
  ⟨s(Fin.castAdd p x,Fin.natAdd p (x+d)),by
    simpa only [Sym2.mk_isDiag_iff] using left_ne_right x (x+d)⟩

theorem horizontal_inj {p : ℕ} {x d y f : Fin p}
    (h : horizontal p x d=horizontal p y f) : x=y ∧ d=f := by
  have hm : Fin.castAdd p x ∈ (horizontal p y f).1 := h ▸ Sym2.mem_mk_left _ _
  have hx : x=y := by
    rcases Sym2.mem_iff.mp hm with hh|hh
    · apply Fin.ext
      exact congrArg (fun z : Fin (p+p)=>z.val) hh
    · exact False.elim (left_ne_right _ _ hh)
  subst y
  have e := Sym2.congr_right.mp (congrArg Subtype.val h)
  have ed : x+d=x+f := by apply Fin.ext; simpa using congrArg Fin.val e
  haveI : NeZero p := ⟨by have := x.isLt;omega⟩
  exact ⟨rfl,add_left_cancel ed⟩

theorem edgeEquiv_horizontal {p : ℕ} [NeZero p] (x d : Fin p) :
    (edgeEquiv p (horizontal p x d)).1 =
      s((false,ZMod.finEquiv p x),(true,ZMod.finEquiv p x+ZMod.finEquiv p d)) := by
  change (s(Fin.castAdd p x,Fin.natAdd p (x+d)) : Sym2 (V2 p)).map (finToLayers p) = _
  rw [Sym2.map_mk,finToLayers_left,finToLayers_right,map_add]

noncomputable def deletedEdges (p : ℕ) (Eset : Finset (Fin p)) : Finset (E2 p) :=
  univ.filter (fun e=>∃ x d : Fin p, d∈Eset ∧ e=horizontal p x d)

noncomputable def deletedGraph (p : ℕ) [Fact p.Prime] (Eset : Finset (Fin p)) : Finset (E2 p) :=
  univ.filter (fun e=>¬ ∃ x d : Fin p, d∈Eset ∧
    e.1=s(Fin.castAdd p x,Fin.natAdd p ⟨(x.val+d.val) % p,Nat.mod_lt _ (Fact.out : p.Prime).pos⟩))

theorem deletedGraph_eq (p : ℕ) [Fact p.Prime] (Eset : Finset (Fin p)) :
    deletedGraph p Eset=univ\deletedEdges p Eset := by
  ext e
  simp only [deletedGraph,deletedEdges,mem_filter,mem_sdiff,mem_univ,true_and]
  apply not_congr
  constructor
  · rintro ⟨x,d,hd,he⟩
    exact ⟨x,d,hd,Subtype.ext he⟩
  · rintro ⟨x,d,hd,rfl⟩
    exact ⟨x,d,hd,rfl⟩

theorem deletedGraph_loop (p : ℕ) : LecCross.Loop (Subtype.val : E2 p→Sym2 (V2 p)) :=
  fun e=>e.2

theorem left_incident {p : ℕ} (u x d : Fin p) :
    Fin.castAdd p u ∈ (horizontal p x d).1 ↔ u=x := by
  change Fin.castAdd p u ∈ s(Fin.castAdd p x,Fin.natAdd p (x+d)) ↔ _
  rw [Sym2.mem_iff]
  constructor
  · rintro (h|h)
    · exact Fin.ext (congrArg (fun z : Fin (p+p)=>z.val) h)
    · exact False.elim (left_ne_right _ _ h)
  · intro h
    exact Or.inl (congrArg (Fin.castAdd p) h)

theorem right_incident {p : ℕ} (u x d : Fin p) :
    Fin.natAdd p u ∈ (horizontal p x d).1 ↔ u=x+d := by
  change Fin.natAdd p u ∈ s(Fin.castAdd p x,Fin.natAdd p (x+d)) ↔ _
  rw [Sym2.mem_iff]
  constructor
  · rintro (h|h)
    · exact False.elim (left_ne_right _ _ h.symm)
    · apply Fin.ext
      have h' := congrArg Fin.val h
      simp at h'
      omega
  · intro h
    exact Or.inr (congrArg (Fin.natAdd p) h)

theorem deleted_star_left (p : ℕ) (Eset : Finset (Fin p)) (u : Fin p) :
    LecCross.Star Subtype.val (deletedEdges p Eset) (Fin.castAdd p u) =
      Eset.image (horizontal p u) := by
  ext e
  simp only [LecCross.Star,deletedEdges,mem_filter,mem_univ,true_and,mem_image]
  constructor
  · rintro ⟨⟨x,d,hd,rfl⟩,hu⟩
    have hux := (left_incident u x d).mp hu
    subst x
    exact ⟨d,hd,rfl⟩
  · rintro ⟨d,hd,rfl⟩
    exact ⟨⟨u,d,hd,rfl⟩,(left_incident u u d).mpr rfl⟩

theorem deleted_star_right (p : ℕ) [NeZero p] (Eset : Finset (Fin p)) (u : Fin p) :
    LecCross.Star Subtype.val (deletedEdges p Eset) (Fin.natAdd p u) =
      Eset.image (fun d=>horizontal p (u-d) d) := by
  ext e
  simp only [LecCross.Star,deletedEdges,mem_filter,mem_univ,true_and,mem_image]
  constructor
  · rintro ⟨⟨x,d,hd,rfl⟩,hu⟩
    have hux := (right_incident u x d).mp hu
    have he : u-d=x := sub_eq_iff_eq_add.mpr hux
    exact ⟨d,hd,by rw [he]⟩
  · rintro ⟨d,hd,rfl⟩
    exact ⟨⟨u-d,d,hd,rfl⟩,(right_incident u (u-d) d).mpr (sub_add_cancel _ _).symm⟩

theorem deleted_star_card (p : ℕ) [NeZero p] (Eset : Finset (Fin p)) (v : V2 p) :
    (LecCross.Star Subtype.val (deletedEdges p Eset) v).card=Eset.card := by
  obtain ⟨x,hx⟩ := finSumFinEquiv.surjective v
  subst v
  cases x with
  | inl u =>
    rw [finSumFinEquiv_apply_left,deleted_star_left]
    exact card_image_of_injective _ (fun _ _ h=>(horizontal_inj h).2)
  | inr u =>
    rw [finSumFinEquiv_apply_right,deleted_star_right]
    exact card_image_of_injective _ (fun _ _ h=>(horizontal_inj h).2)

section Generic
variable {V : Type} [Fintype V] [DecidableEq V]

abbrev Genuine (α : Type) := {e : Sym2 α // ¬e.IsDiag}

noncomputable def around (v : V) (x : {w : V // w≠v}) : Genuine V :=
  ⟨s(v,x.1),by simpa only [Sym2.mk_isDiag_iff] using x.2.symm⟩

theorem star_complete (v : V) :
    (LecCross.Star Subtype.val (univ : Finset (Genuine V)) v).card = Fintype.card V-1 := by
  classical
  let U := (univ : Finset V).erase v
  let B : Finset (Genuine V) := U.attach.image (fun x=>around v ⟨x.1,(mem_erase.mp x.2).1⟩)
  have eQ : LecCross.Star Subtype.val (univ : Finset (Genuine V)) v = B := by
    ext e
    simp only [LecCross.Star,mem_filter,mem_univ,true_and,B,mem_image,mem_attach]
    constructor
    · intro h
      obtain ⟨a,b,ne,he⟩ := LecCross.sympair e.2
      rw [he,Sym2.mem_iff] at h
      rcases h with rfl|rfl
      · exact ⟨⟨b,mem_erase.mpr ⟨ne.symm,mem_univ _⟩⟩,Subtype.ext he.symm⟩
      · exact ⟨⟨a,mem_erase.mpr ⟨ne,mem_univ _⟩⟩,Subtype.ext (Sym2.eq_swap.trans he.symm)⟩
    · rintro ⟨x,rfl⟩
      exact Sym2.mem_mk_left _ _
  rw [eQ]
  unfold B
  rw [card_image_of_injective _ ?_,card_attach,card_erase_of_mem (mem_univ v),card_univ]
  intro x y h
  apply Subtype.ext
  exact Sym2.congr_right.mp (congrArg Subtype.val h)

omit [Fintype V] [DecidableEq V] in
theorem parallel_single (S : Finset (Genuine V)) {e : Genuine V} (h : e∈S) :
    (LecCross.Par Subtype.val S e).card=1 := by
  have he : LecCross.Par Subtype.val S e={e} := by
    ext x
    simp only [LecCross.Par,mem_filter,mem_singleton]
    exact ⟨fun hc=>Subtype.ext hc.2,fun j=>j.symm ▸ ⟨h,rfl⟩⟩
  rw [he,card_singleton]

end Generic

theorem deletedGraph_degree (p : ℕ) [Fact p.Prime] (Eset : Finset (Fin p)) (v : V2 p) :
    (LecCross.Star Subtype.val (deletedGraph p Eset) v).card=2*p-1-Eset.card := by
  classical
  have eQ : LecCross.Star Subtype.val (deletedGraph p Eset) v =
      LecCross.Star Subtype.val (univ : Finset (E2 p)) v \
        LecCross.Star Subtype.val (deletedEdges p Eset) v := by
    rw [deletedGraph_eq]
    ext e
    simp only [LecCross.Star,mem_filter,mem_sdiff,mem_univ,true_and]
    tauto
  have hsub : LecCross.Star Subtype.val (deletedEdges p Eset) v ⊆
      LecCross.Star Subtype.val (univ : Finset (E2 p)) v := by
    intro e he
    simp only [LecCross.Star,mem_filter,mem_univ,true_and] at he ⊢
    exact he.2
  rw [eQ,card_sdiff_of_subset hsub,deleted_star_card,star_complete,Fintype.card_fin]
  omega

theorem deletedGraph_reg (p : ℕ) [Fact p.Prime] (Eset : Finset (Fin p)) :
    LecCross.Reg Subtype.val (deletedGraph p Eset) (2*p-1-Eset.card) :=
  fun _ he=>⟨parallel_single _ he,fun v _=>deletedGraph_degree p Eset v⟩


private theorem mem_star_def {V E : Type} (g : E→Sym2 V) (S : Finset E) (v : V) (e : E) :
    e∈LecCross.Star g S v ↔ e∈S ∧ v∈g e := by
  classical
  simp [LecCross.Star]

theorem deletedGraph_act (p : ℕ) [Fact p.Prime] (Eset : Finset (Fin p)) (hE : Eset.card ≤ p-1) :
    LecCross.Act Subtype.val (deletedGraph p Eset) = univ := by
  classical
  ext v
  simp only [mem_univ,iff_true]
  refine LecCross.vertex.mpr ?_
  have hpos : 0 < (LecCross.Star Subtype.val (deletedGraph p Eset) v).card := by
    rw [deletedGraph_degree]
    have hP := (Fact.out : p.Prime).pos
    omega
  obtain ⟨e,he⟩ := card_pos.mp hpos
  have h := (mem_star_def Subtype.val (deletedGraph p Eset) v e).mp he
  exact ⟨e,h.1,h.2⟩

end StarterResearch
