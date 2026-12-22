import Mathlib

theorem Conjectures.Bsd.ClosureBsdPositiveBuildRecursion : (by classical exact ∀ {I : Type*} [LinearOrder I] [WellFoundedLT I] {X : Type*} [Nonempty X] (P : I → X → Prop) (R : I → X → X → Prop) (step : ∀ i (f : Set.Iio i → X), (∀ j : Set.Iio i, P j (f j)) → (∀ j k : Set.Iio i, j < k → R j (f j) (f k)) → ∃ x, P i x ∧ ∀ j : Set.Iio i, R j (f j) x), ∃ g : I → X, (∀ i, P i (g i)) ∧ (∀ i j, i < j → R i (g i) (g j))) := by
  classical
  intro I _ _ X hX P R step
  let x0 : X := Classical.arbitrary X
  let F : (i : I) → ((j : I) → j < i → X) → X := fun i rec =>
    if h : (∀ j : Set.Iio i, P j (rec j.1 j.2)) ∧
           (∀ j k : Set.Iio i, j < k → R j (rec j.1 j.2) (rec k.1 k.2)) then
      Classical.choose (step i (fun j => rec j.1 j.2) h.1 h.2)
    else x0
  let g : I → X := WellFoundedLT.fix F
  have hspec : ∀ i : I, P i (g i) ∧ ∀ j : I, j < i → R j (g j) (g i) := by
    intro i
    refine WellFoundedLT.induction (motive := fun i => P i (g i) ∧ ∀ j : I, j < i → R j (g j) (g i)) i ?_
    intro i ih
    have hg_eq : g i = F i (fun j _ => g j) := WellFoundedLT.fix_eq F i
    have hP : ∀ j : Set.Iio i, P j (g j) := fun j => (ih j.1 j.2).1
    have hR : ∀ j k : Set.Iio i, j < k → R j (g j) (g k) := fun j k hjk =>
      (ih k.1 k.2).2 j.1 hjk
    have hgood : (∀ j : Set.Iio i, P j (g j)) ∧
        (∀ j k : Set.Iio i, j < k → R j (g j) (g k)) := ⟨hP, hR⟩
    have hc := Classical.choose_spec (step i (fun j => g j.1) hgood.1 hgood.2)
    have hgi : g i = Classical.choose (step i (fun j => g j.1) hgood.1 hgood.2) := by
      rw [hg_eq]
      dsimp [F]
      rw [dif_pos hgood]
    rw [hgi]
    exact ⟨hc.1, fun j hj => hc.2 ⟨j, hj⟩⟩
  exact ⟨g, fun i => (hspec i).1, fun i j hij => (hspec j).2 i hij⟩
