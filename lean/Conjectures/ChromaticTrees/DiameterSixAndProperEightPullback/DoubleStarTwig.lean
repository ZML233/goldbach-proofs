module

public import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.DoubleStarObservation
public import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.InflatedDegree

section

public section

namespace DiameterSix.DoubleStar
open Classical Finset SimpleGraph Graph CoreTypesGraph
noncomputable section

variable {A : Type*} [Fintype A]

abbrev twigCore (A : Type*) := attachLeaves (⊥ : SimpleGraph Unit) (fun _ : A => ())
abbrev twig (c : ℕ) (w : A → ℕ) := inflate (twigCore A) (Sum.elim (fun _ => c) w)

theorem unit_tree : (⊥ : SimpleGraph Unit).IsTree := by
  have : (⊥ : SimpleGraph Unit).Connected := ⟨fun u v => (Subsingleton.elim u v) ▸ Reachable.rfl⟩
  exact ⟨this, isAcyclic_bot⟩

theorem twig_tree (c : ℕ) (w : A → ℕ) : (twig c w).IsTree :=
  attachLeaves_isTree _ _ (attachLeaves_isTree _ _ unit_tree)

theorem twig_core_root_degree : (twigCore A).degree (.inl ()) = Fintype.card A := by
  classical
  rw [attach_degree_inl]
  simp [leafCount]

theorem twig_core_arm_degree (a : A) : (twigCore A).degree (.inr a) = 1 := by
  classical
  exact degree_eq_one_iff_existsUnique_adj.mpr (attach_leaf _ _ a)

theorem twig_order (c : ℕ) (w : A → ℕ) [Nonempty A] (hw : ∀ a, 0 < w a) :
    2 < Fintype.card ((Unit ⊕ A) ⊕ WeightedLeaves (Sum.elim (fun _ : Unit => c) w)) := by
  classical
  have hc : 0 < Fintype.card A := Fintype.card_pos
  have hl : 0 < Fintype.card (WeightedLeaves (Sum.elim (fun _ : Unit => c) w)) := by
    let a := Classical.choice (inferInstance : Nonempty A)
    exact Fintype.card_pos_iff.mpr ⟨⟨.inr a,⟨0,hw a⟩⟩⟩
  simp only [Fintype.card_sum, Fintype.card_unit]
  omega

theorem twig_labels (c : ℕ) (w : A → ℕ) [Nonempty A] (hw : ∀ a, 0 < w a)
    (hc : 2 ≤ Fintype.card A + c) :
    degreeLeaves (twig c w) (twig_tree c w) (twig_order c w hw) =
      {(Fintype.card A,c)} + univ.val.map (fun a => (1,w a)) := by
  classical
  have nonleaves (u : Unit ⊕ A) :
      2 ≤ (twigCore A).degree u + Sum.elim (fun _ => c) w u := by
    cases u with
    | inl u =>
      cases u
      rw [twig_core_root_degree]
      exact hc
    | inr a =>
      rw [twig_core_arm_degree]
      change 2 ≤ 1 + w a
      have ha := hw a
      omega
  rw [core_label_of_inflate _ (attachLeaves_isTree _ _ unit_tree) _ _ nonleaves,
    ← Finset.univ_disjSum_univ, val_disjSum, Multiset.map_disjSum]
  simp only [Sum.elim_inl, Sum.elim_inr, twig_core_arm_degree]
  congr 1
  have hu : (univ : Finset Unit) = {()} := by ext; simp
  rw [hu]
  simp [twig_core_root_degree]

end
end DiameterSix.DoubleStar
end
end
