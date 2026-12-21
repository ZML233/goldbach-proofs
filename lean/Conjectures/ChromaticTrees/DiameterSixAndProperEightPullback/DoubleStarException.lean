module

public import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.DoubleStarTwig
import Mathlib.Data.Fintype.EquivFin

section

public section

namespace DiameterSix.DoubleStar
open Classical Finset SimpleGraph Graph CoreTypesGraph
noncomputable section

variable {A : Type*} [Fintype A]

private theorem star_by_size {U V : Type*} [Fintype U] [Fintype V]
    {G : SimpleGraph U} {H : SimpleGraph V} (u : U) (v : V)
    (hg : ∀ a b, G.Adj a b ↔ a ≠ b ∧ (a = u ∨ b = u))
    (hh : ∀ a b, H.Adj a b ↔ a ≠ b ∧ (a = v ∨ b = v))
    (hc : Fintype.card U = Fintype.card V) : Nonempty (G ≃g H) := by
  classical
  let i := Fintype.equivOfCardEq hc
  let e := i.trans (Equiv.swap (i u) v)
  have he : e u = v := by simp [e]
  refine ⟨⟨e,?_⟩⟩
  intro a b
  rw [hg, hh, ← he, e.injective.ne_iff, e.injective.eq_iff, e.injective.eq_iff]

theorem twig_exception_labels (w : A → ℕ) [Unique A] (hw : ∀ a, 0 < w a) :
    degreeLeaves (twig 0 w) (twig_tree 0 w) (twig_order 0 w hw) =
      {(0, w default + 1)} := by
  classical
  let G := twig 0 w
  let T : SimpleGraph Unit := ⊥
  let m := w default + 1
  let H := inflate T (fun _ => m)
  have gh : G.IsTree := twig_tree 0 w
  have th : H.IsTree := attachLeaves_isTree _ _ unit_tree
  have gm : 2 ≤ m := Nat.succ_le_succ (hw default)
  have hu : 2 < Fintype.card (Unit ⊕ WeightedLeaves (fun _ : Unit => m)) := by
    simp [Fintype.card_sigma, Fintype.sum_unique]
    omega
  have hv : 2 < Fintype.card ((Unit ⊕ A) ⊕ WeightedLeaves (Sum.elim (fun _ : Unit => 0) w)) :=
    twig_order 0 w hw
  have gc : Fintype.card ((Unit ⊕ A) ⊕ WeightedLeaves (Sum.elim (fun _ : Unit => 0) w)) =
      Fintype.card (Unit ⊕ WeightedLeaves (fun _ : Unit => m)) := by
    simp [Fintype.card_sigma, Fintype.sum_sum_type, Fintype.sum_unique, m]
    omega
  let u : (Unit ⊕ A) ⊕ WeightedLeaves (Sum.elim (fun _ : Unit => 0) w) := .inl (.inr default)
  have hG (a b : (Unit ⊕ A) ⊕ WeightedLeaves (Sum.elim (fun _ : Unit => 0) w)) :
      G.Adj a b ↔ a ≠ b ∧ (a = u ∨ b = u) := by
    have no_zero (v : Unit) (i : Fin (Sum.elim (fun _ : Unit => 0) w (.inl v))) : False :=
      Fin.elim0 i
    rcases a with (x|x) | ⟨(x|x),i⟩ <;>
      rcases b with (y|y) | ⟨(y|y),j⟩
    all_goals try exact (no_zero _ i).elim
    all_goals try exact (no_zero _ j).elim
    all_goals try
      have hx : x = (default : A) := Subsingleton.elim _ _
      subst x
    all_goals try
      have hy : y = (default : A) := Subsingleton.elim _ _
      subst y
    all_goals simp [G, twig, twigCore, inflate, attachLeaves, u,
      Subsingleton.elim]
  have hH (a b : Unit ⊕ WeightedLeaves (fun _ : Unit => m)) :
      H.Adj a b ↔ a ≠ b ∧ (a = .inl () ∨ b = .inl ()) := by
    cases a <;> cases b <;> simp [H, T, attachLeaves, Subsingleton.elim]
  obtain ⟨i⟩ := star_by_size u (Sum.inl ()) hG hH gc
  have obs := (degreeLeaves_of_ordinaryCSFEq G H gh th hv hu (ordinaryCSFEq_of_iso i)).2.2
  change degreeLeaves G gh hv = _
  rw [obs, core_label_of_inflate T unit_tree _ hu (by intro _; simpa [T] using gm)]
  have h1 : (univ : Finset Unit) = {()} := by ext; simp
  rw [h1]
  simp [T, m]

end
end DiameterSix.DoubleStar
end
end
