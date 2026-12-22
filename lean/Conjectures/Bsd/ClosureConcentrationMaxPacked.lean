import Mathlib

theorem Conjectures.Bsd.ClosureConcentrationMaxPacked : (by classical exact ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {ε : ℝ}, 0 < ε → ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (r : I → E →ₗᵢ[ℝ] E), (∀ i j : I, (∀ x : E, dist (r i x) (r j x) ≤ ε * ‖x‖) → i = j) ∧ (∀ {J : Type} [Fintype J] (s : J → E →ₗᵢ[ℝ] E), (∀ i j : J, (∀ x : E, dist (s i x) (s j x) ≤ ε * ‖x‖) → i = j) → Fintype.card J ≤ Fintype.card I)) := by
  classical
  intro E _ _ _ ε hε
  let Sep := fun {I : Type} (r : I → E →ₗᵢ[ℝ] E) =>
    ∀ i j, (∀ x, dist (r i x) (r j x) ≤ ε * ‖x‖) → i = j
  let S := {n : ℕ | ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I)
    (r : I → E →ₗᵢ[ℝ] E), Sep r ∧ n = Fintype.card I}
  have hn : S.Nonempty :=
    ⟨_,Unit,inferInstance,inferInstance,fun _ => LinearIsometry.id,fun _ _ _ => Subsingleton.elim ..,rfl⟩
  have hb : BddAbove S := by
    let A := Metric.closedBall (0 : E →L[ℝ] E) 1
    obtain ⟨t,_,ht,hcover⟩ := Metric.finite_approx_of_totallyBounded
      (show IsCompact A from isCompact_closedBall ..).totallyBounded (ε/2) (by positivity)
    letI := ht.fintype
    refine ⟨Fintype.card t,?_⟩
    rintro n ⟨I,fi,_,r,hr,rfl⟩
    let f (i) := (r i).toContinuousLinearMap
    have cover (i) : ∃ y : t, dist (f i) y.val < ε/2 := by
      have h : f i ∈ A := by
        rw [Metric.mem_closedBall,dist_zero_right]
        exact (r i).norm_toContinuousLinearMap_le
      obtain ⟨y,hy,h'⟩ := Set.mem_iUnion₂.mp (hcover h)
      exact ⟨⟨y,hy⟩,h'⟩
    choose g hg using cover
    refine Fintype.card_le_of_injective g ?_
    intro i j he
    apply hr
    intro x
    have h : ‖f i - f j‖ ≤ ε := by
      rw [← dist_eq_norm]
      have hh := dist_triangle (f i) (g i).val (f j)
      rw [dist_comm (g i).val (f j),he] at hh
      linarith [hg i,hg j,show dist (f i) (g j).val < ε/2 by rw [← he]; exact hg i]
    rw [dist_eq_norm]
    exact ((f i - f j).le_opNorm x).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  obtain ⟨I,fi,ne,r,hr,he⟩ := Nat.sSup_mem hn hb
  refine ⟨I,fi,ne,r,hr,?_⟩
  intro J fj s hs
  rw [← he]
  cases isEmpty_or_nonempty J with
  | inl h => simp
  | inr h => exact le_csSup hb ⟨J,fj,h,s,hs,rfl⟩
