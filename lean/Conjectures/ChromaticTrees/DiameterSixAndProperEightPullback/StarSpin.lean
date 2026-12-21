module

public import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.SpinLeaves
public import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.Assembly
import Mathlib.Tactic.Ring

section

public section


noncomputable section
open Classical Finset SimpleGraph
namespace DiameterSix.Graph

variable {U L W K F : Type*} [Fintype K] [CommRing F]


abbrev branchResponse (h b : K → F) (k : K) : F := (∑ i, h i) + h k * b k

variable [Fintype L]


abbrev absorbedActivity (p : L → U) (A : U ⊕ L → K → F) (b : K → F) (v : U) (k : K) : F :=
  A (.inl v) k * ∏ l ∈ univ.filter (fun l => p l = v), branchResponse (A (.inr l)) b k

variable [Fintype U] [Fintype W]


theorem vertexSpin_absorbLeaves (T : SimpleGraph U) (p : L → U) (A : U ⊕ L → K → F)
    (b : K → F) :
    vertexSpinEval (attachLeaves T p) A b = vertexSpinEval T (absorbedActivity p A b) b := by
  classical
  rw [vertexSpin_attachLeaves]
  unfold vertexSpinEval
  apply sum_congr
  · ext; simp
  intro c _
  have fibers :
      (∏ v, ∏ l ∈ univ.filter (fun l => p l = v), branchResponse (A (.inr l)) b (c v)) =
      ∏ l, branchResponse (A (.inr l)) b (c (p l)) := by
    calc
      _ = ∏ v, ∏ l ∈ univ.filter (fun l => p l = v), branchResponse (A (.inr l)) b (c (p l)) :=
        prod_congr rfl fun _ _ => prod_congr rfl fun l hl => by rw [(mem_filter.mp hl).2]
      _ = _ := prod_fiberwise univ p _
  unfold absorbedActivity
  rw [prod_mul_distrib, fibers]
  change _ = ((∏ v, A (.inl v) (c v)) * (∏ l, branchResponse (A (.inr l)) b (c (p l)))) *
    ∏ e ∈ T.edgeFinset, (1 + if (e.map c).IsDiag then b (c e.out.1) else 0)
  unfold branchResponse
  ring


abbrev centralStar (W : Type*) : SimpleGraph (Unit ⊕ W) :=
  attachLeaves (⊥ : SimpleGraph Unit) (fun _ : W => ())

private theorem botEdges [Fintype (⊥ : SimpleGraph Unit).edgeSet] :
    (⊥ : SimpleGraph Unit).edgeFinset = ∅ := by
  ext e
  simp [mem_edgeFinset]


theorem vertexSpin_centralStar (A : Unit ⊕ W → K → F) (b : K → F) :
    vertexSpinEval (centralStar W) A b =
      ∑ k, A (.inl ()) k * ∏ w, branchResponse (A (.inr w)) b k := by
  classical
  rw [centralStar,vertexSpin_attachLeaves]
  simp only [botEdges, prod_empty, mul_one, Fintype.prod_unique, branchResponse]
  convert (Equiv.funUnique Unit K).sum_comp
    (fun k => A (.inl ()) k * ∏ w, ((∑ i, A (.inr w) i) + A (.inr w) k * b k)) using 1
  apply sum_congr
  · ext; simp
  · intro c _; rfl


theorem vertexSpin_twoLevel (p : L → Unit ⊕ W) (A : (Unit ⊕ W) ⊕ L → K → F) (b : K → F) :
    vertexSpinEval (attachLeaves (centralStar W) p) A b =
      ∑ k, absorbedActivity p A b (.inl ()) k *
        ∏ w, branchResponse (absorbedActivity p A b (.inr w)) b k := by
  rw [vertexSpin_absorbLeaves,vertexSpin_centralStar]

section TreeShells
open DiameterSix.Assembly
variable {A B C V : Type*}


abbrev shellGraph (s : Levels A B C) : SimpleGraph (((Unit ⊕ A) ⊕ B) ⊕ C) :=
  attachLeaves (attachLeaves (centralStar A) (fun j : B => Sum.inr (s.parent₂ j)))
    (fun t : C => Sum.inr (s.parent₃ t))

abbrev shellReassociate : (((Unit ⊕ A) ⊕ B) ⊕ C) ≃ Vertices A B C where
  toFun
    | .inl (.inl (.inl v)) => .inl v
    | .inl (.inl (.inr a)) => .inr (.inl a)
    | .inl (.inr b) => .inr (.inr (.inl b))
    | .inr c => .inr (.inr (.inr c))
  invFun
    | .inl v => .inl (.inl (.inl v))
    | .inr (.inl a) => .inl (.inl (.inr a))
    | .inr (.inr (.inl b)) => .inl (.inr b)
    | .inr (.inr (.inr c)) => .inr c
  left_inv := by rintro (((_|_)|_)|_) <;> rfl
  right_inv := by rintro (_ | (_ | (_|_))) <;> rfl


abbrev shellGraphIso (s : Levels A B C) : shellGraph s ≃g s.graph where
  toEquiv := shellReassociate
  map_rel_iff' := by
    rintro (((u|a)|b)|c) (((v|d)|f)|h) <;>
      simp [shellGraph,centralStar,attachLeaves,Levels.graph,Levels.parent,shellReassociate,eq_comm]

variable [Fintype A] [Fintype B] [Fintype C]


abbrev shellSpinProduct (s : Levels A B C) (a b : K → F) : F :=
  let inner := absorbedActivity (fun t : C => (Sum.inr (s.parent₃ t) : (Unit ⊕ A) ⊕ B))
    (fun _ => a) b
  let hubs := absorbedActivity (fun j : B => (Sum.inr (s.parent₂ j) : Unit ⊕ A)) inner b
  ∑ k, hubs (.inl ()) k * ∏ j : A, branchResponse (hubs (.inr j)) b k

theorem spin_shellGraph (s : Levels A B C) (a b : K → F) :
    spinEval (shellGraph s) a b = shellSpinProduct s a b := by
  change vertexSpinEval (shellGraph s) (fun _ => a) b = _
  rw [shellGraph, vertexSpin_absorbLeaves, vertexSpin_twoLevel] <;> rfl


theorem spin_treeCentre [Fintype V] (T : SimpleGraph V) [Fintype T.edgeSet] (hT : T.IsTree)
    (r : V) (hr : ∀ v, T.dist v r ≤ 3) (a b : K → F) :
    spinEval T a b = shellSpinProduct (levelsOfTree T hT.connected r) a b := by
  classical
  let s := levelsOfTree T hT.connected r
  let i : shellGraph s ≃g T := (shellGraphIso s).trans (treeLevelIso T hT r hr)
  have hTree : (shellGraph s).IsTree :=
    ⟨i.connected_iff.mpr hT.connected, fun _ q hq =>
      hT.isAcyclic (q.map i.toHom) ((Walk.map_isCycle_iff_of_injective i.injective).mpr hq)⟩
  calc
    spinEval T a b = spinEval (shellGraph s) a b :=
      (spinEval_eq_of_ordinaryCSFEq hTree hT (ordinaryCSFEq_of_iso i) a b).symm
    _ = _ := spin_shellGraph s a b


theorem centreProducts_of_ordinaryCSFEq {P Q : Type*} [Fintype P] [Fintype Q]
    (G : SimpleGraph P) (H : SimpleGraph Q) [Fintype G.edgeSet] [Fintype H.edgeSet]
    (hG : G.IsTree) (hH : H.IsTree) (hd : G.diam = 6) (he : OrdinaryCSFEq G H) :
    ∃ r : P, ∃ s : Q, (∀ v, G.dist v r ≤ 3) ∧ (∀ v, H.dist v s ≤ 3) ∧
      ∀ a b : K → F, shellSpinProduct (levelsOfTree G hG.connected r) a b =
        shellSpinProduct (levelsOfTree H hH.connected s) a b := by
  obtain ⟨r,hr,_⟩ := diameterSixCentre hG hd
  obtain ⟨s,hs,_⟩ := diameterSixCentre hH ((diam_eq_of_ordinaryCSFEq hG hH he).symm.trans hd)
  refine ⟨r,s,hr,hs,fun a b => ?_⟩
  rw [← spin_treeCentre G hG r hr, ← spin_treeCentre H hH s hs]
  exact spinEval_eq_of_ordinaryCSFEq hG hH he a b

end TreeShells

end DiameterSix.Graph
end
end
end
