import Mathlib

namespace AntimagicResearch
open SimpleGraph Finset

def IsAntimagic {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ f : Sym2 V → ℕ, Set.BijOn f G.edgeSet (Set.Icc 1 G.edgeFinset.card) ∧
    Function.Injective (fun v : V => ∑ e ∈ G.incidenceFinset v, f e)

section Indexing
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {m : ℕ}

def edgeLabel (e : Fin m ≃ G.edgeSet) (l : Fin m → ℕ) (x : Sym2 V) : ℕ :=
  if h : x ∈ G.edgeSet then l (e.symm ⟨x,h⟩) else 0

omit [Fintype V] [DecidableEq V] in
@[simp] theorem edgeLabel_edge (e : Fin m ≃ G.edgeSet) (l : Fin m → ℕ) (i : Fin m) :
    edgeLabel e l (e i).val = l i := by
  rw [edgeLabel,dite_eq_left (e i).prop]
  exact congrArg l (e.symm_apply_apply i)

theorem edgeLabel_bij (e : Fin m ≃ G.edgeSet) (l : Fin m → ℕ)
    (h : Set.BijOn l Set.univ (Set.Icc 1 m)) :
    Set.BijOn (edgeLabel e l) G.edgeSet (Set.Icc 1 G.edgeFinset.card) := by
  have hc : m = G.edgeFinset.card := by
    simpa only [Fintype.card_fin,SimpleGraph.card_edgeSet] using Fintype.card_congr e
  rw [← hc]
  refine ⟨?_,?_,?_⟩
  · intro x hx
    rw [edgeLabel,dite_eq_left hx]
    exact h.mapsTo (Set.mem_univ _)
  · intro x hx y hy eq
    rw [edgeLabel,dite_eq_left hx,edgeLabel,dite_eq_left hy] at eq
    exact congrArg Subtype.val (e.symm.injective (h.injOn (Set.mem_univ _) (Set.mem_univ _) eq))
  · intro j hj
    obtain ⟨i,_,hi⟩ := h.surjOn hj
    exact ⟨(e i).val,(e i).prop, (edgeLabel_edge e l i).trans hi⟩

theorem incidence_index (e : Fin m ≃ G.edgeSet) (l : Fin m → ℕ) (v : V) :
    (∑ x ∈ G.incidenceFinset v, edgeLabel e l x) =
      ∑ i ∈ Finset.univ.filter (fun i => v ∈ (e i).val), l i := by
  classical
  let emp : Fin m ↪ Sym2 V := ⟨fun i => (e i).val,Subtype.val_injective.comp e.injective⟩
  have hs : (Finset.univ.filter (fun i => v ∈ (e i).val)).map emp = G.incidenceFinset v := by
    ext x
    rw [Finset.mem_map,SimpleGraph.mem_incidenceFinset,SimpleGraph.incidenceSet,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact ⟨(e i).prop,(Finset.mem_filter.mp hi).2⟩
    · intro hx
      let i := e.symm ⟨x,hx.1⟩
      have hi : (e i).val = x := congrArg Subtype.val (e.apply_symm_apply ⟨x,hx.1⟩)
      refine ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa only [hi] using hx.2⟩,hi⟩
  rw [← hs,Finset.sum_map]
  exact Finset.sum_congr rfl (fun i _ => edgeLabel_edge e l i)

theorem isAntimagic_of_indexed (e : Fin m ≃ G.edgeSet) (l : Fin m → ℕ)
    (h : Set.BijOn l Set.univ (Set.Icc 1 m))
    (inj : Function.Injective
      (fun v : V => ∑ i ∈ Finset.univ.filter (fun i => v ∈ (e i).val), l i)) :
    IsAntimagic G := by
  refine ⟨edgeLabel e l,edgeLabel_bij e l h,?_⟩
  intro x y hxy
  change (∑ a ∈ G.incidenceFinset x, edgeLabel e l a) =
    (∑ a ∈ G.incidenceFinset y, edgeLabel e l a) at hxy
  rw [incidence_index,incidence_index] at hxy
  exact inj hxy

end Indexing
end AntimagicResearch
