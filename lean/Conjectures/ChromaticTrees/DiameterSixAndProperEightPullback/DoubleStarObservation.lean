module

public import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.DoubleStarColor
import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.PrunedDiameter
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum

section

public section

namespace DiameterSix
open Classical Finset SimpleGraph Graph CoreTypesGraph
noncomputable section

theorem attach_relabel {U V A B : Type*} {S : SimpleGraph U} {T : SimpleGraph V}
    (e : S ≃g T) (i : A ≃ B) (p : A → U) (q : B → V) (h : ∀ a, q (i a) = e (p a)) :
    Nonempty (attachLeaves S p ≃g attachLeaves T q) := by
  let j := e.toEquiv.sumCongr i
  refine ⟨⟨j,?_⟩⟩
  intro x y
  cases x with
  | inl x =>
    cases y with
    | inl y => exact e.map_adj_iff
    | inr y =>
      change e x = q (i y) ↔ x = p y
      rw [h, e.injective.eq_iff]
  | inr x =>
    cases y with
    | inl y =>
      change e y = q (i x) ↔ y = p x
      rw [h, e.injective.eq_iff]
    | inr y => rfl

theorem inflate_relabel {U V : Type*} [Fintype U] [Fintype V]
    {S : SimpleGraph U} {T : SimpleGraph V} (i : S ≃g T) (c : U → ℕ) (d : V → ℕ)
    (h : ∀ u, d (i u) = c u) : Nonempty (inflate S c ≃g inflate T d) := by
  classical
  apply attach_iso_of_leafCounts i
  intro u
  rw [inflate_count, inflate_count, h]

end
end DiameterSix

namespace DiameterSix.DoubleStar
open Classical Finset SimpleGraph Graph CoreTypesGraph
noncomputable section

theorem core_standard {V : Type*} [Fintype V] {T : SimpleGraph V} (t : T.IsTree) (hd : T.diam = 3) :
    ∃ p : OriginalLeaves T → Fin 2, ∃ i : attachLeaves (⊤ : SimpleGraph (Fin 2)) p ≃g T,
      (∀ v : Fin 2, ¬ originalLeaf T (i (.inl v))) ∧
      (∀ a : OriginalLeaves T, i (.inr a) = a.val) := by
  classical
  obtain ⟨nt, ht⟩ := pruned_diam_eq_of_three_le t hd.ge
  let S := prunedGraph T
  have hcount := pruned_card_eq_two_of_diam_three t hd
  have ds : S.diam = 1 := by change S.diam + 2 = T.diam at ht; omega
  letI : Nontrivial (CoreVertices T) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let e := (Fintype.equivFinOfCardEq hcount).symm
  let j : (⊤ : SimpleGraph (Fin 2)) ≃g S := ⟨e, by
    intro u v
    have top : S = ⊤ := diam_eq_one.mp ds
    rw [top]
    exact e.injective.ne_iff⟩
  let original := originalParent T t.connected nt
  let p := e.symm ∘ original
  let f := e.sumCongr (Equiv.refl (OriginalLeaves T))
  let k : attachLeaves (⊤ : SimpleGraph (Fin 2)) p ≃g attachLeaves S original := ⟨f, by
    intro u v
    cases u <;> cases v <;> simp [f, p, attachLeaves, diam_eq_one.mp ds,
      Equiv.apply_eq_iff_eq_symm_apply]⟩
  let i := k.trans (pruningIso T t.connected nt)
  exact ⟨p,i,fun v => (e v).property,fun _ => rfl⟩

theorem standard {V : Type*} [Fintype V] {G : SimpleGraph V} (g : G.IsTree)
    (ng : 2 < Fintype.card V) (hd : (prunedGraph G).diam = 3) :
    ∃ p : OriginalLeaves (prunedGraph G) → Fin 2,
      ∃ i : attachLeaves (⊤ : SimpleGraph (Fin 2)) p ≃g prunedGraph G,
      (∀ v : Fin 2, ¬ originalLeaf (prunedGraph G) (i (.inl v))) ∧
      (∀ a : OriginalLeaves (prunedGraph G), i (.inr a) = a.val) ∧
      Nonempty (joined p
        (fun u => leafCount (originalParent G g.connected ng) (i (.inl u)))
        (fun a => leafCount (originalParent G g.connected ng) (i (.inr a))) ≃g G) := by
  classical
  let T := prunedGraph G
  have t := UniformLeafExtension.core_isTree G g ng
  obtain ⟨p,i,hi,ha⟩ := core_standard t hd
  let l := originalParent G g.connected ng
  let c := fun u => leafCount l (i (.inl u))
  let w := fun a => leafCount l (i (.inr a))
  have hx : ∀ u, leafCount (Sigma.fst : WeightedLeaves (Sum.elim c w) → _) u =
      leafCount l (i u) := by
    intro u
    rw [inflate_count]
    cases u <;> rfl
  obtain ⟨j⟩ := attach_iso_of_leafCounts i _ _ hx
  exact ⟨p,i,hi,ha,⟨j.trans (pruningIso G g.connected ng)⟩⟩

end
end DiameterSix.DoubleStar
end
end

section

public section

namespace DiameterSix.DoubleStar
open Classical Finset SimpleGraph Graph CoreTypesGraph
noncomputable section

theorem observed_labels {V A : Type*} [Fintype V] [Fintype A]
    {G : SimpleGraph V} (g : G.IsTree) (ng : 2 < Fintype.card V)
    (p : A → Fin 2) (i : attachLeaves (⊤ : SimpleGraph (Fin 2)) p ≃g prunedGraph G)
    (hl : ∀ a, originalLeaf (prunedGraph G) (i (.inr a)))
    (hn : ∀ u, ¬ originalLeaf (prunedGraph G) (i (.inl u))) :
    (Multiset.map Prod.snd ((degreeLeaves G g ng).filter (fun a => a.1 = 1)) =
      univ.val.map (fun a => leafCount (originalParent G g.connected ng) (i (.inr a)))) ∧
    (Multiset.map Prod.snd ((degreeLeaves G g ng).filter (fun a => a.1 ≠ 1)) =
      univ.val.map (fun u => leafCount (originalParent G g.connected ng) (i (.inl u)))) := by
  classical
  let label (v : CoreVertices G) :=
    ((prunedGraph G).degree v, leafCount (originalParent G g.connected ng) v)
  have transport : degreeLeaves G g ng = (univ : Finset (Fin 2 ⊕ A)).val.map (label ∘ i) := by
    unfold degreeLeaves
    rw [← Multiset.map_univ_val_equiv i.toEquiv, Multiset.map_map]
    rfl
  rw [transport, ← Finset.univ_disjSum_univ, Finset.val_disjSum, Multiset.map_disjSum]
  constructor
  · rw [Multiset.filter_add]
    simp only [Multiset.filter_map, Function.comp_def]
    have h0 : (univ : Finset (Fin 2)).val.filter (fun u => (label (i (.inl u))).1 = 1) = 0 := by
      apply Multiset.eq_zero_of_forall_notMem
      intro u hu
      exact hn u (degree_eq_one_iff_existsUnique_adj.mp (Multiset.mem_filter.mp hu).2)
    have h1 : (univ : Finset A).val.filter (fun a => (label (i (.inr a))).1 = 1) = univ.val := by
      apply Multiset.filter_eq_self.mpr
      intro a _
      exact degree_eq_one_iff_existsUnique_adj.mpr (hl a)
    rw [h0, h1]
    simp [Multiset.map_map, Function.comp_def, label]
  · rw [Multiset.filter_add]
    simp only [Multiset.filter_map, Function.comp_def]
    have h0 : (univ : Finset (Fin 2)).val.filter (fun u => (label (i (.inl u))).1 ≠ 1) = univ.val := by
      apply Multiset.filter_eq_self.mpr
      intro u _ hu
      exact hn u (degree_eq_one_iff_existsUnique_adj.mp hu)
    have h1 : (univ : Finset A).val.filter (fun a => (label (i (.inr a))).1 ≠ 1) = 0 := by
      apply Multiset.eq_zero_of_forall_notMem
      intro a ha
      exact (Multiset.mem_filter.mp ha).2 (degree_eq_one_iff_existsUnique_adj.mpr (hl a))
    rw [h0, h1]
    simp [Multiset.map_map, Function.comp_def, label]

end
end DiameterSix.DoubleStar
end
end
