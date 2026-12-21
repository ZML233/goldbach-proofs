module

public import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.CoreTypesGraph
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Sum

section

public section

namespace DiameterSix
open Classical Finset SimpleGraph Graph CoreTypesGraph
noncomputable section

theorem exists_equiv_of_label_multiset_eq {U V A : Type*} [Fintype U] [Fintype V]
    (f : U → A) (g : V → A) (h : univ.val.map f = univ.val.map g) :
    ∃ e : U ≃ V, ∀ u, g (e u) = f u := by
  classical
  have sizes (w : A) : Fintype.card {u : U // f u = w} = Fintype.card {v : V // g v = w} := by
    have he := congrArg (Multiset.count w) h
    rw [Multiset.count_map, Multiset.count_map] at he
    simp only [Fintype.card_subtype]
    change (univ.filter fun u => w = f u).card = (univ.filter fun v => w = g v).card at he
    convert! he using 2 <;> ext x <;> simp [eq_comm]
  let fibers (a : A) := Fintype.equivOfCardEq (sizes a)
  let e := (Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight fibers).trans (Equiv.sigmaFiberEquiv g))
  refine ⟨e, fun u => ?_⟩
  exact (fibers (f u) ⟨u,rfl⟩).property

theorem attach_iso_of_leafCounts {U V A B : Type*} [Fintype A] [Fintype B]
    {G : SimpleGraph U} {H : SimpleGraph V} (i : G ≃g H) (p : A → U) (q : B → V)
    (hc : ∀ u, leafCount p u = leafCount q (i u)) :
    Nonempty (attachLeaves G p ≃g attachLeaves H q) := by
  classical
  have hs (u : U) :
      Fintype.card {a : A // p a = u} = Fintype.card {b : B // q b = i u} := by
    simp only [Fintype.card_subtype]
    exact hc u
  let fibers (u : U) := Fintype.equivOfCardEq (hs u)
  let j := (Equiv.sigmaFiberEquiv p).symm.trans
    ((Equiv.sigmaCongr i.toEquiv fibers).trans (Equiv.sigmaFiberEquiv q))
  have hj (a : A) : q (j a) = i (p a) := (fibers (p a) ⟨a,rfl⟩).property
  let e := i.toEquiv.sumCongr j
  refine ⟨⟨e, ?_⟩⟩
  intro a b
  cases a with
  | inl a =>
    cases b with
    | inl b => exact i.map_adj_iff
    | inr b =>
      change i a = q (j b) ↔ a = p b
      rw [hj, i.injective.eq_iff]
  | inr a =>
    cases b with
    | inl b =>
      change i b = q (j a) ↔ b = p a
      rw [hj, i.injective.eq_iff]
    | inr b => rfl

end
end DiameterSix
end
end
