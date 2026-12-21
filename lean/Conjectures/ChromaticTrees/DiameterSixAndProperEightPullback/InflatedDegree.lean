module

public import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.WeightedLeaves

section

public section

namespace DiameterSix
open Classical Finset SimpleGraph Graph CoreTypesGraph
noncomputable section

theorem attach_degree_inl {U L : Type*} [Fintype U] [Fintype L] (T : SimpleGraph U)
    (p : L → U) (v : U) :
    (attachLeaves T p).degree (.inl v) = T.degree v + leafCount p v := by
  classical
  have eq : (attachLeaves T p).neighborFinset (.inl v) =
      (T.neighborFinset v).disjSum (univ.filter (fun l => p l = v)) := by
    ext w
    rw [SimpleGraph.mem_neighborFinset]
    cases w <;> simp [attachLeaves, eq_comm]
  rw [← card_neighborFinset_eq_degree, eq, card_disjSum, card_neighborFinset_eq_degree] <;> rfl

theorem attach_leaf {U L : Type*} (T : SimpleGraph U) (p : L → U) (l : L) :
    originalLeaf (attachLeaves T p) (.inr l) := by
  refine ⟨.inl (p l), rfl, ?_⟩
  intro w hw
  cases w with
  | inl u => exact congrArg Sum.inl (show u = p l from hw)
  | inr u => exact hw.elim

theorem inflate_degree_inl {U : Type*} [Fintype U] (T : SimpleGraph U) (w : U → ℕ) (v : U) :
    (inflate T w).degree (.inl v) = T.degree v + w v := by
  classical
  rw [attach_degree_inl, inflate_count]

theorem iso_degree {U V : Type*} [Fintype U] [Fintype V]
    {G : SimpleGraph U} {H : SimpleGraph V} (i : G ≃g H) (u : U) :
    H.degree (i u) = G.degree u := by
  classical
  simpa only [card_neighborSet_eq_degree] using (Fintype.card_congr (i.mapNeighborSet u)).symm

theorem core_label_of_inflate {U : Type*} [Fintype U]
    (T : SimpleGraph U) (t : T.IsTree) (w : U → ℕ)
    (hn : 2 < Fintype.card (U ⊕ WeightedLeaves w))
    (h : ∀ u, 2 ≤ T.degree u + w u) :
    degreeLeaves (inflate T w) (attachLeaves_isTree T _ t) hn =
      univ.val.map (fun u => (T.degree u, w u)) := by
  classical
  let G := inflate T w
  have g : G.IsTree := attachLeaves_isTree T _ t
  let p : WeightedLeaves w → U := Sigma.fst
  have hnleaf (u : U) : ¬ originalLeaf G (.inl u) := by
    intro e
    have he := degree_eq_one_iff_existsUnique_adj.mpr e
    change (inflate T w).degree (.inl u) = 1 at he
    rw [inflate_degree_inl] at he
    have hu := h u
    omega
  let eu : U ≃ CoreVertices G :=
    Equiv.ofBijective (fun u => ⟨.inl u,hnleaf u⟩) ⟨fun _ _ h => Sum.inl.inj (congrArg Subtype.val h), by
      rintro ⟨u|l,hl⟩
      · exact ⟨u,rfl⟩
      · exact (hl (attach_leaf T p l)).elim⟩
  let el : WeightedLeaves w ≃ OriginalLeaves G :=
    Equiv.ofBijective (fun l => ⟨.inr l,attach_leaf T p l⟩) ⟨fun _ _ h => Sum.inr.inj (congrArg Subtype.val h), by
      rintro ⟨u|l,hl⟩
      · exact (hnleaf u hl).elim
      · exact ⟨l,rfl⟩⟩
  let i : T ≃g prunedGraph G := ⟨eu, fun {_ _} => Iff.rfl⟩
  let parent := originalParent G g.connected hn
  have hparent (l : WeightedLeaves w) : parent (el l) = eu (p l) := by
    apply Subtype.ext
    have hl := attach_leaf T p l
    exact hl.unique (attach_leaf T p l).exists.choose_spec (show G.Adj (.inr l) (.inl (p l)) from rfl)
  have hw (u : U) : leafCount parent (eu u) = w u := by
    rw [← inflate_count w u]
    unfold leafCount
    have hb : (univ : Finset (WeightedLeaves w)).filter (fun l => p l = u) =
      ((univ : Finset (OriginalLeaves G)).filter (fun l => parent l = eu u)).map el.symm.toEmbedding := by
      ext l
      simp [el.apply_symm_apply, hparent, eu.injective.eq_iff]
    rw [hb, card_map]
    congr 1
    ext l; simp
  change univ.val.map (fun v => ((prunedGraph G).degree v, leafCount parent v)) = _
  rw [← Multiset.map_univ_val_equiv eu, Multiset.map_map]
  congr 1
  funext u
  exact Prod.ext (iso_degree i u) (hw u)

end
end DiameterSix
end
end
