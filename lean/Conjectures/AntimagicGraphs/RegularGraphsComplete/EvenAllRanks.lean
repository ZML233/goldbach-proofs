import Conjectures.AntimagicGraphs.RegularGraphsComplete.EvenLinkLedger
import Conjectures.AntimagicGraphs.RegularGraphsComplete.EvenSorting

namespace AntimagicResearch.RegularEven
open SimpleGraph Finset AntimagicResearch.Regular
noncomputable section
namespace Context

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {root : V} {k : ℕ} (D : Context G root k) (hC : G.Connected)

abbrev LayersIndex (V : Type) [Fintype V] := {i : ℕ // i+1 ≤ Fintype.card V}

abbrev owner := stage G root hC D.scheme.tag

abbrev lo (i : ℕ) := edgePrefix (blockSize (D.owner hC)) (Scheme.evenRestKey (V:=V) i)
abbrev num (i : ℕ) := blockSize (D.owner hC) (Scheme.evenRestKey (V:=V) i)
abbrev numLink (i : ℕ) := blockSize (D.owner hC) (Scheme.linkKey (V:=V) i)
abbrev hi (i : ℕ) := D.lo hC i+D.num hC i
abbrev lastLink (i : ℕ) := D.hi hC i+D.numLink hC i

def twoBuckets (V : Type) [Fintype V] : LayersIndex V × Bool ↪ Fin (4*(Fintype.card V+1)) where
  toFun j := Scheme.key j.1.val (if j.2 then 2 else 1)
  inj' := by
    rintro ⟨⟨i,hi⟩,a⟩ ⟨⟨j,hj⟩,b⟩ he
    have h := congrArg Fin.val he
    change 4*(Fintype.card V-(i+1))+(if a then (2:Fin 4) else 1).val =
      4*(Fintype.card V-(j+1))+(if b then (2:Fin 4) else 1).val at h
    cases a <;> cases b <;> simp at h ⊢ <;> omega

theorem bucket_not_sigma (i j : ℕ) (a : Bool) :
    Scheme.sigmaKey (V:=V) j ≠ Scheme.key (V:=V) i (if a then 2 else 1) := by
  intro h
  have he := congrArg Fin.val h
  change 4*(Fintype.card V-j)+3 =
    4*(Fintype.card V-(i+1))+(if a then (2:Fin 4) else 1).val at he
  cases a <;> simp at he <;> omega

theorem rest_card (i : LayersIndex V) :
    (D.scheme.evenRestEdges i.val).card = D.num hC i.val := by
  simpa only [blockSize,Fintype.card_coe] using (Fintype.card_congr (D.scheme.evenRestEquiv hC i.val i.prop)).symm

theorem rank_rest (i : LayersIndex V) (f : Sym2 V → ℕ)
    (hf : Set.BijOn f (↑(D.scheme.evenRestEdges i.val) : Set (Sym2 V))
      (Set.Icc (D.lo hC i.val+1) (D.hi hC i.val))) :
    ∃ r : Fiber (D.owner hC) (Scheme.evenRestKey i.val) ≃ Fin (D.num hC i.val),
      ∀ e, D.lo hC i.val+1+(r e).val=f e.val.val := by
  let X := Fiber (D.owner hC) (Scheme.evenRestKey i.val)
  have hm (e : X) : e.val.val∈D.scheme.evenRestEdges i.val :=
    (D.scheme.evenRestEquiv hC i.val i.prop e).prop
  refine rank_on_window (fun e : X => f e.val.val) (D.lo hC i.val+1) (D.hi hC i.val) ?_ ?_ ?_ ?_
  · change D.lo hC i.val+1+D.num hC i.val=D.hi hC i.val+1
    change D.lo hC i.val+1+D.num hC i.val=D.lo hC i.val+D.num hC i.val+1
    omega
  · exact fun e => hf.mapsTo (hm e)
  · intro a b h
    exact Subtype.ext (Subtype.ext (hf.injOn (hm a) (hm b) h))
  · intro j hj
    obtain ⟨e,he,H⟩ := hf.surjOn hj
    let w : X := (D.scheme.evenRestEquiv hC i.val i.prop).symm ⟨e,he⟩
    exact ⟨w,H⟩

theorem rest_agrees (i : LayersIndex V) (f : Sym2 V → ℕ) (r : LocalRanks (D.owner hC))
    (h : ∀ e : Fiber (D.owner hC) (Scheme.evenRestKey i.val),
      D.lo hC i.val+1+(r _ e).val=f e.val.val) :
    Set.EqOn f (fullLabelOf G (D.owner hC) r) (↑(D.scheme.evenRestEdges i.val) : Set (Sym2 V)) := by
  intro e he
  let x := (D.scheme.evenRestEquiv hC i.val i.prop).symm ⟨e,he⟩
  have h' := h x
  change f x.val.val=fullLabelOf G _ r x.val.val
  rw [fullLabelOf_edge,labelAt,global_rank_fiber _ _ x,← h']
  change D.lo hC i.val+1+(r _ x).val=D.lo hC i.val+(r _ x).val+1
  omega

theorem choose_all_ranks (F : LayersIndex V → Sym2 V → ℕ)
    (hF : ∀ i, Set.BijOn (F i) (↑(D.scheme.evenRestEdges i.val) : Set (Sym2 V))
      (Set.Icc (D.lo hC i.val+1) (D.hi hC i.val))) :
    ∃ r : LocalRanks (D.owner hC),
      (∀ i, Set.EqOn (F i) (fullLabelOf G (D.owner hC) r)
        (↑(D.scheme.evenRestEdges i.val) : Set (Sym2 V))) ∧
      (∀ (i : LayersIndex V) (a : (D.slices i.val).centers),
        fullLabelOf G (D.owner hC) r ((D.slices i.val).rawLink (a,false))+
        fullLabelOf G (D.owner hC) r ((D.slices i.val).rawLink (a,true))=
          2*D.hi hC i.val+D.numLink hC i.val+1) ∧
      (∀ (i : LayersIndex V) (a : (D.slices i.val).centers × Bool),
        (D.slices i.val).links.Bad (D.slices i.val).sigma k ((D.slices i.val).endVertex a) →
        fullLabelOf G (D.owner hC) r ((D.slices i.val).rawLink a)+k ≤ D.lastLink hC i.val) ∧
      (∀ i, 0 < i → i ≤ Fintype.card V → Function.Injective (fun v : layer G root i =>
        sumAt (D.owner hC) r (incidentEdges G v.val))) := by
  classical
  choose rr R using fun i => D.rank_rest hC i (F i) (hF i)
  choose ll L using fun i : LayersIndex V => D.prepare_link_rank hC i.val i.prop
  let c (j : LayersIndex V × Bool) : Fiber (D.owner hC) (twoBuckets V j) ≃
      Fin (blockSize (D.owner hC) (twoBuckets V j)) := by
    rcases j with ⟨i,b⟩
    cases b
    · exact rr i
    · exact ll i
  letI (t : Fin (4*(Fintype.card V+1))) :
      Nonempty (Fiber (D.owner hC) t ≃ Fin (blockSize (D.owner hC) t)) := ⟨Fintype.equivFin _⟩
  obtain ⟨a,ha⟩ := extend_buckets
    (fun t => Fiber (D.owner hC) t ≃ Fin (blockSize (D.owner hC) t)) (twoBuckets V) c
  obtain ⟨r,hs,ht⟩ := D.scheme.exists_sorted_layers hC a
  have hR (i : LayersIndex V) : r (Scheme.evenRestKey i.val) = rr i :=
    (hs _ (fun j _ _ => bucket_not_sigma (V:=V) i.val j false)).trans (ha (i,false))
  have hL (i : LayersIndex V) : r (Scheme.linkKey i.val) = ll i :=
    (hs _ (fun j _ _ => bucket_not_sigma (V:=V) i.val j true)).trans (ha (i,true))
  refine ⟨r,fun i => D.rest_agrees hC i (F i) r (fun e => ?_),?_,?_,ht⟩
  · rw [hR]
    exact R i e
  · intro i a
    rw [D.fullLink_eq hC i.val i.prop r (a,false), D.fullLink_eq hC i.val i.prop r (a,true), hL i]
    change _=2*D.hi hC i.val+D.numLink hC i.val+1
    change _=2*(edgePrefix (blockSize (D.owner hC)) (Scheme.evenRestKey i.val)+D.num hC i.val)+D.numLink hC i.val+1
    rw [← D.scheme.prefix_link hC i.val]
    exact (L i).1 a
  · intro i a hb
    rw [D.fullLink_eq hC i.val i.prop r a,hL i]
    have H := (L i).2 a hb
    dsimp only at H
    rw [D.scheme.prefix_link hC i.val] at H
    exact H

end Context
end
end AntimagicResearch.RegularEven
