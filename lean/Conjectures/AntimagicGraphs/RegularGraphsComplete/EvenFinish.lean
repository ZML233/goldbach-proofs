import Conjectures.AntimagicGraphs.RegularGraphsComplete.EvenAdjFinish
import Conjectures.AntimagicGraphs.RegularGraphsComplete.OddRegular
import Conjectures.AntimagicGraphs.RegularGraphsComplete.DegreeTwo

namespace AntimagicResearch.RegularEven
open SimpleGraph Finset AntimagicResearch.Regular
noncomputable section

namespace Context
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {root : V} {k : ℕ} (D : Context G root k) (hC : G.Connected)

theorem layer_zero_bij (i : LayersIndex V) (hi : i.val=0) :
    Set.BijOn (fun _ => (0 : ℕ)) (↑(D.scheme.evenRestEdges i.val) : Set (Sym2 V))
      (Set.Icc (D.lo hC i.val+1) (D.hi hC i.val)) := by
  have hEmpty : (↑(D.scheme.evenRestEdges i.val) : Set (Sym2 V))=∅ := by
    rw [← D.rest_edgeSet,hi,D.rest_zero hC]
    simp
  have hCard : (D.scheme.evenRestEdges i.val).card=0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.coe_injective
    simpa only [coe_empty] using hEmpty
  have hz := (D.rest_card hC i).symm.trans hCard
  have hEmpty' : Set.Icc (D.lo hC i.val+1) (D.hi hC i.val)=∅ := by
    rw [show D.hi hC i.val=D.lo hC i.val+D.num hC i.val from rfl,hz,add_zero]
    exact Set.Icc_eq_empty_of_lt (by omega)
  simp only [hEmpty,hEmpty']
  exact ⟨Set.mapsTo_empty _ _,Set.injOn_empty _,Set.surjOn_empty _ _⟩

theorem prove_positive_layers (hg : G.IsRegularOfDegree (2*k+2))
    (hf : ∀ (i : LayersIndex V), 0 < i.val →
      ∃ f : Sym2 V → ℕ, Set.BijOn f (↑(D.scheme.evenRestEdges i.val) : Set (Sym2 V))
        (Set.Icc (D.lo hC i.val+1) (D.hi hC i.val)) ∧ D.AdditiveRestAccounts hC i f) :
    IsAntimagic G := by
  have H (i : LayersIndex V) :
      ∃ f : Sym2 V → ℕ, Set.BijOn f (↑(D.scheme.evenRestEdges i.val) : Set (Sym2 V))
        (Set.Icc (D.lo hC i.val+1) (D.hi hC i.val)) ∧
        (0 < i.val → D.AdditiveRestAccounts hC i f) := by
    by_cases h : 0 < i.val
    · obtain ⟨f,hf',hA⟩ := hf i h
      exact ⟨f,hf',fun _ => hA⟩
    · exact ⟨fun _ => 0,D.layer_zero_bij hC i (by omega),fun h' => (h h').elim⟩
  choose f hb ha using H
  exact D.prove_with_accounts hC hg f hb ha
end Context

/-- Once the even-degree connected construction is supplied, the complete
finite regular statement follows with no connectedness assumption. -/
theorem combine_regular_proofs
    (ev : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] (k : ℕ), 0 < k → G.Connected →
        G.IsRegularOfDegree (2*k+2) → IsAntimagic G)
    (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (hd : 2 ≤ d) (hg : G.IsRegularOfDegree d) : IsAntimagic G := by
  by_cases h2 : d=2
  · subst d
    exact AntimagicResearch.Regular.two_regular V G hg
  rcases Nat.even_or_odd d with he|ho
  · obtain ⟨n,hn⟩ := he
    let k := n-1
    have hEq : d=2*k+2 := by dsimp [k]; omega
    have hk : 0 < k := by omega
    apply regular_of_connected V G d (by omega) hg
    intro W _ _ H _ hc hr
    exact ev W H k hk hc (hEq ▸ hr)
  · exact AntimagicResearch.RegularOdd.odd_regular V G d hd ho hg

end
end AntimagicResearch.RegularEven
