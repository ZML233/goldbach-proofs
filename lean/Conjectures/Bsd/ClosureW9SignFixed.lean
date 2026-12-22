import Mathlib

theorem Conjectures.Bsd.ClosureW9SignFixed : (by classical exact ∀ {G : Type*} [AddCommGroup G] [Fintype G] {X : Type*} [PseudoMetricSpace X] (x : X) (σ : G → X → X) (mid : X → X → X), (∀ g h, σ (g + h) = σ g ∘ σ h) → (∀ g y, σ g (σ g y) = y) → (∀ g y z, dist (σ g y) (σ g z) = dist y z) → (∀ y z, mid y z = mid z y) → (∀ z y w, dist z (mid y w) ^ 2 ≤ (dist z y ^ 2 + dist z w ^ 2) / 2) → (∀ g y w, σ g (mid y w) = mid (σ g y) (σ g w)) → ∃ y : X, dist x y ^ 2 ≤ (∑ g, dist (σ g x) x ^ 2) / (Fintype.card G : ℝ) ∧ ∀ g, σ g y = y) := by
  classical
  intro G inst fg X mx x σ mid act inv iso comm bd equiv
  let F := fun y => ∑ g, dist (σ g x) y ^ 2
  have aux (S : Finset G) : ∃ y, F y ≤ F x ∧ ∀ g ∈ S, σ g y = y := by
    induction S using Finset.induction_on with
    | empty => exact ⟨x,le_rfl,by simp⟩
    | @insert a S _ ih =>
      obtain ⟨y,hy,fixed⟩ := ih
      refine ⟨mid y (σ a y),le_trans ?_ hy,?_⟩
      · have sh : F (σ a y) = F y := by
          unfold F
          refine Fintype.sum_equiv (Equiv.addLeft a) _ _ ?_
          intro g
          change dist (σ g x) (σ a y) ^ 2 = dist (σ (a+g) x) y ^ 2
          rw [act,Function.comp_apply,← iso a (σ g x) (σ a y),inv]
        apply le_trans (Finset.sum_le_sum fun g _ => bd (σ g x) y (σ a y))
        rw [← Finset.sum_div,Finset.sum_add_distrib]
        change (F y + F (σ a y))/2 ≤ F y
        rw [sh];linarith
      · intro g hg
        rw [equiv]
        rcases Finset.mem_insert.mp hg with rfl|h
        · rw [inv,comm]
        · have t : σ g (σ a y) = σ a (σ g y) := by
            change (σ g ∘ σ a) y = (σ a ∘ σ g) y
            rw [← act,← act,add_comm]
          rw [t,fixed g h]
  obtain ⟨y,hy,h⟩ := aux Finset.univ
  have fix : ∀ g, σ g y = y := fun g => h g (Finset.mem_univ g)
  refine ⟨y,(le_div_iff₀ (by positivity : (0:ℝ) < Fintype.card G)).mpr ?_,fix⟩
  apply le_trans _ hy
  unfold F
  have t (g : G) : dist (σ g x) y = dist x y := by simpa [fix] using iso g x y
  simp [t,mul_comm]
