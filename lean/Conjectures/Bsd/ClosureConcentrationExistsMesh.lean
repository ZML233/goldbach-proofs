import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Combinatorics.Hall.Finite

private def IsPackedMesh {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {I : Type} (ε : ℝ) (r : I → E →ₗᵢ[ℝ] E) : Prop :=
  ∀ i j, i ≠ j → ∃ x, ε * ‖x‖ < dist (r i x) (r j x)

private theorem maxMesh (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ε : ℝ} (he : 0 < ε) :
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (r : I → E →ₗᵢ[ℝ] E),
      IsPackedMesh ε r ∧ ∀ (J : Type) [Fintype J] (t : J → E →ₗᵢ[ℝ] E),
        IsPackedMesh ε t → Fintype.card J ≤ Fintype.card I := by
  classical
  let S : Set ℕ := {n | ∃ (I : Type) (_ : Fintype I) (r : I → E →ₗᵢ[ℝ] E),
    IsPackedMesh ε r ∧ Fintype.card I = n}
  have hone : 1 ∈ S := by
    refine ⟨Unit, inferInstance, fun _ => ⟨LinearMap.id, fun _ => rfl⟩, ?_, by simp⟩
    intro i j hij
    exact (hij (Subsingleton.elim _ _)).elim
  obtain ⟨N, _, hN, hcov⟩ :=
    (isCompact_closedBall (0 : E →L[ℝ] E) 1).finite_cover_balls (half_pos he)
  let _ : Fintype N := hN.fintype
  have hbd : BddAbove S := by
    refine ⟨Fintype.card N, ?_⟩
    rintro n ⟨I, tI, r, hr, rfl⟩
    have ht (i : I) : ∃ y : N, dist (r i).toContinuousLinearMap y.val < ε / 2 := by
      have hmem : (r i).toContinuousLinearMap ∈ Metric.closedBall 0 1 := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (r i).norm_toContinuousLinearMap_le
      obtain ⟨y, hy, hi⟩ := Set.mem_iUnion₂.mp (hcov hmem)
      exact ⟨⟨y, hy⟩, Metric.mem_ball.mp hi⟩
    choose u hu using ht
    apply Fintype.card_le_of_injective u
    intro i j hij
    by_contra hne
    obtain ⟨x, hx⟩ := hr i j hne
    have hclose : ‖(r i).toContinuousLinearMap - (r j).toContinuousLinearMap‖ ≤ ε := by
      rw [← dist_eq_norm]
      apply (dist_triangle _ (u i).val _).trans
      rw [dist_comm (u i).val]
      have hi := hu i
      rw [hij] at hi ⊢
      linarith [hu j]
    rw [dist_eq_norm] at hx
    exact (not_le.mpr hx) (ContinuousLinearMap.le_of_opNorm_le _ hclose x)
  obtain ⟨I, tI, r, hr, hcard⟩ := Nat.sSup_mem (show S.Nonempty from ⟨1, hone⟩) hbd
  refine ⟨I, tI, Fintype.card_pos_iff.mp ?_, r, hr, ?_⟩
  · rw [hcard]
    exact le_csSup hbd hone
  · intro J tJ t ht
    rw [hcard]
    exact le_csSup hbd ⟨J, tJ, t, ht, rfl⟩

theorem Conjectures.Bsd.ClosureConcentrationExistsMesh : (by classical exact ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {ε : ℝ}, 0 < ε → ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (r : I → E →ₗᵢ[ℝ] E), ∀ f : E →ₗᵢ[ℝ] E, ∃ e : Equiv.Perm I, ∀ i : I, ∀ x : E, dist (r i (f x)) (r (e i) x) ≤ ε * ‖x‖) := by
  classical
  intro E _ _ _ ε he
  obtain ⟨I, tI, nI, r, hr, hmax⟩ := maxMesh E he
  refine ⟨I, tI, nI, r, ?_⟩
  intro f
  let F (i : I) := Finset.univ.filter fun j => ∀ x : E, dist (r i (f x)) (r j x) ≤ ε * ‖x‖
  have hall (s : Finset I) : s.card ≤ (s.biUnion F).card := by
    let c := (s.biUnion F)ᶜ
    let t : (↥s ⊕ ↥c) → E →ₗᵢ[ℝ] E :=
      Sum.elim (fun i => (r i.val).comp f) (fun j => r j.val)
    have cross (i : ↥s) (j : ↥c) : ∃ x, ε * ‖x‖ < dist (r i.val (f x)) (r j.val x) := by
      by_contra! h
      have hj := Finset.mem_compl.mp j.property
      exact hj (Finset.mem_biUnion.mpr ⟨i.val, i.property,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩)
    have ht : IsPackedMesh ε t := by
      rintro (i|i) (j|j) hij
      · obtain ⟨x, hx⟩ := hr i.val j.val (fun h => hij (congrArg Sum.inl (Subtype.ext h)))
        obtain ⟨y, rfl⟩ := LinearMap.surjective_of_injective (f := f.toLinearMap) f.injective x
        refine ⟨y, ?_⟩
        change ε * ‖f y‖ < dist (r i.val (f y)) (r j.val (f y)) at hx
        rw [f.norm_map] at hx
        exact hx
      · exact cross i j
      · obtain ⟨x, hx⟩ := cross j i
        exact ⟨x, by rw [dist_comm]; exact hx⟩
      · exact hr i.val j.val (fun h => hij (congrArg Sum.inr (Subtype.ext h)))
    have hle := hmax _ t ht
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe, Finset.card_compl] at hle
    omega
  obtain ⟨g, hg, hgF⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' F).mp hall
  exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg), fun i =>
    (Finset.mem_filter.mp (hgF i)).2⟩
