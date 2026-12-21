import Conjectures.ListEdgeColouring.PfaffianDenseRegularParentBridge.Neighbours

namespace LECDense
open Finset LecCross
noncomputable section
open Classical

variable {V E : Type} {g : E → Sym2 V} {S T : Finset E} {L : E → Finset ℕ} {k n : ℕ}

variable {W : Type}

def edges (A : Finset W) := A.sym2.filter (fun z => ¬ z.IsDiag)

def inc (A : Finset W) : ↥(edges A) → Sym2 W := Subtype.val

theorem inc_loop (A : Finset W) : Loop (inc A) := fun e => (mem_filter.mp e.property).2

theorem edge_of_pair {A : Finset W} {x y : W} (hx : x ∈ A) (hy : y ∈ A) (hne : x ≠ y) :
    s(x,y) ∈ edges A := by
  exact mem_filter.mpr ⟨mk_mem_sym2_iff.mpr ⟨hx,hy⟩,by simpa using hne⟩

theorem inc_act {A : Finset W} (hn : 2 ≤ A.card) : Act (inc A) univ = A := by
  ext x
  rw [vertex]
  constructor
  · rintro ⟨e,_,hx⟩
    exact mem_sym2_iff.mp (mem_filter.mp e.property).1 x hx
  intro hx
  have hh : 0 < (A.erase x).card := by rw [card_erase_of_mem hx];omega
  obtain ⟨y,hy⟩ := card_pos.mp hh
  obtain ⟨hyx,hy⟩ := mem_erase.mp hy
  exact ⟨⟨s(x,y),edge_of_pair hx hy hyx.symm⟩,mem_univ _,by simp [inc]⟩

theorem inc_reg {A : Finset W} (hn : 2 ≤ A.card) :
    Reg (inc A) univ (A.card-1) := by
  refine full_reg (inc_loop A) Subtype.val_injective.injOn ?_ (by rw [inc_act hn])
  intro x hx y hy hxy
  rw [inc_act hn] at hx hy
  exact ⟨⟨s(x,y),edge_of_pair hx hy hxy⟩,mem_univ _,rfl⟩

def embedEdges {A : Finset W} (v : V ↪ W) (hg : Loop g) (hr : Reg g S k)
    (hv : ∀ x ∈ Act g S, v x ∈ A) : ↥S ↪ ↥(edges A) where
  toFun e := ⟨Sym2.map v (g e.val),mem_filter.mpr ⟨mem_sym2_iff.mpr (by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Sym2.mem_map.mp hy
    exact hv x (vertex.mpr ⟨_,e.property,hx⟩)),
    (Sym2.isDiag_map v.injective).not.mpr (hg _)⟩⟩
  inj' := fun a b h => Subtype.ext (simple hr a.property b.property
    (Sym2.map.injective v.injective (congrArg Subtype.val h)))

def lists {F : Type} (f : ↥S ↪ F) (L : E → Finset ℕ) (k : ℕ) :=
  Function.extend f (fun e => L e.val) (fun _ => range k)

theorem lists_ok {F : Type} (f : ↥S ↪ F) (T : Finset F) (hL : Exact S k L) :
    Exact T k (lists f L k) := by
  intro x _
  by_cases h : ∃ e, f e = x
  · obtain ⟨e,rfl⟩ := h
    rw [lists,f.injective.extend_apply]
    exact hL _ e.property
  simp [lists,Function.extend,h]

theorem pull {A : Finset W} {v : V ↪ W} {hg : Loop g} {hr : Reg g S k}
    {hv : ∀ x ∈ Act g S, v x ∈ A} {T : Finset ↥(edges A)}
    (ht : ∀ e, embedEdges v hg hr hv e ∈ T)
    (hc : Sol (inc A) T (lists (embedEdges v hg hr hv) L n)) : Sol g S L := by
  let f := embedEdges v hg hr hv
  obtain ⟨c,hc,hL⟩ := hc
  refine ⟨fun e => if h : e ∈ S then c (f ⟨e,h⟩) else 0,?_,?_⟩
  · rintro e he e' he' ⟨hne,x,hx,hx'⟩
    dsimp only
    rw [dite_eq_left he,dite_eq_left he']
    exact hc _ (ht ⟨e,he⟩) _ (ht ⟨e',he'⟩) ⟨f.injective.ne (fun h => hne (congrArg Subtype.val h)),v x,
      Sym2.mem_map.mpr ⟨x,hx,rfl⟩,Sym2.mem_map.mpr ⟨x,hx',rfl⟩⟩
  intro e he
  dsimp only
  rw [dite_eq_left he]
  have hh := hL _ (ht ⟨e,he⟩)
  rw [lists,(embedEdges v hg hr hv).injective.extend_apply] at hh
  exact hh

end
end LECDense
