module

public import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.Assembly
public import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.DeskBridge

section

public section


namespace DiameterSix
open SimpleGraph Assembly Graph
noncomputable section
universe u v


abbrev DiameterSixReconstruction : Prop :=
  ∀ {V : Type u} {W : Type v} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W), G.IsTree → H.IsTree →
    G.diam = 6 → OrdinaryCSFEq G H → Nonempty (G ≃g H)

abbrev centreVertex {V : Type*} (G : SimpleGraph V) (g : G.IsTree) (d : G.diam = 6) : V := by
  classical
  exact (diameterSixCentre g d).exists.choose

theorem centreVertex_bound {V : Type*} (G : SimpleGraph V) (g : G.IsTree) (d : G.diam = 6) :
    ∀ x, G.dist x (centreVertex G g d) ≤ 3 :=
  (diameterSixCentre g d).exists.choose_spec


abbrev centralSignature {V : Type*} [Fintype V] (G : SimpleGraph V) (g : G.IsTree)
    (d : G.diam = 6) : Multiset (Multiset ℕ) := by
  classical
  exact (levelsOfTree G g.connected (diameterSixCentre g d).exists.choose).signature

theorem iso_of_centralSignature_eq {V : Type u} {W : Type v} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (g : G.IsTree) (h : H.IsTree)
    (d : G.diam = 6) (e : H.diam = 6)
    (eqsig : centralSignature G g d = centralSignature H h e) : Nonempty (G ≃g H) := by
  classical
  let au := (diameterSixCentre g d).exists
  let av := (diameterSixCentre h e).exists
  exact ⟨(treeLevelIso G g au.choose au.choose_spec).symm.trans
    (((levelsOfTree G g.connected au.choose).isoOfSignature
      (levelsOfTree H h.connected av.choose) eqsig).trans
      (treeLevelIso H h av.choose av.choose_spec))⟩


theorem diameterSix_of_signature_recovery
    (recover : ∀ {V : Type u} {W : Type v} [Fintype V] [Fintype W]
      (G : SimpleGraph V) (H : SimpleGraph W) (g : G.IsTree) (h : H.IsTree)
      (d : G.diam = 6) (e : H.diam = 6), OrdinaryCSFEq G H →
      centralSignature G g d = centralSignature H h e) :
    DiameterSixReconstruction.{u,v} := by
  classical
  intro V W _ _ G H g h d hX
  have e : H.diam = 6 := (diam_eq_of_ordinaryCSFEq g h hX).symm.trans d
  exact iso_of_centralSignature_eq G H g h d e (recover G H g h d e hX)

end
end DiameterSix
end
end
