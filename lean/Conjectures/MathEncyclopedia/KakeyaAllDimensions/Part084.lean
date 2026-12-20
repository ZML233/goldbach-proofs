import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part072
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part075

noncomputable section WrapFile0711
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter MeasureTheory OAI.Analysis.PDE.Green
open scoped Topology

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem real_operator_second_green_lattice_localized_bound
    {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} (c : ι ≃ Fin (m + 1))
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    (K : ι → ι → EuclideanSpace ℝ ι → ℝ) {r u v : EuclideanSpace ℝ ι → ℝ}
    (hK : ∀ i j, ContDiff ℝ 1 (K i j))
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (hr : ContDiff ℝ 2 r)
    (hKs : ∀ i j x, K i j x = K j i x)
    (hdiv : ∀ x ∈ (euclideanLatticeCell c L a b) ∩ {x | r x < 0},
      (∀ j, ∑ i, fderiv ℝ (K i j) x (EuclideanSpace.single i 1) = 0) ∨
      v =ᶠ[𝓝 x] (fun _ => 0))
    {ε W : ℝ} (hε : 0 ≤ ε)
    (hW : ∀ k : ℕ, (∫ x in Icc a b,
      OAI.Analysis.PDE.Green.normalCutoffWeight (r ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (L x))) k *
        ‖v ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (L x))‖) ≤ W)
    (hboundary : ∀ x ∈ euclideanLatticeCell c L a b, r x = 0 →
      (fderiv ℝ r x ≠ 0 ∧ ∀ᶠ y in 𝓝 x, r y = 0 → u y = 0 ∧
        ‖OAI.Analysis.PDE.Green.normalRealFlux (fun i => EuclideanSpace.single i 1) K r u y‖ ≤ ε) ∨
      v =ᶠ[𝓝 x] (fun _ => 0))
    (hface : CompatibleLatticeFaces c L a b r
      (OAI.Analysis.PDE.Green.secondGreenFlux (fun i => EuclideanSpace.single i 1) K u v)) :
    ‖(∫ x in (euclideanLatticeCell c L a b) ∩ {x | r x < 0}, u x *
      (∑ i, ∑ j, K i j x * fderiv ℝ (fderiv ℝ v) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))) -
    ∫ x in (euclideanLatticeCell c L a b) ∩ {x | r x < 0}, v x *
      (∑ i, ∑ j, K i j x * fderiv ℝ (fderiv ℝ u) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))‖ ≤ |L.toLinearEquiv.toLinearMap.det| * (ε * W) := by
  let d : ι → EuclideanSpace ℝ ι := fun i => EuclideanSpace.single i 1
  have hq₀ : ContDiff ℝ 1 (fun x => -OAI.Analysis.PDE.Green.normalRealFlux d K r u x) :=
    (OAI.Analysis.PDE.Green.contDiff_normalRealFlux d K hK hr hu).neg
  have hq₁ : ContDiff ℝ 1 (fun x => u x * OAI.Analysis.PDE.Green.normalRealFlux d K r v x) :=
    (hu.of_le (by norm_num)).mul (OAI.Analysis.PDE.Green.contDiff_normalRealFlux d K hK hr hv)
  have hloc : ∀ x ∈ euclideanLatticeCell c L a b, r x = 0 →
      (fderiv ℝ r x ≠ 0 ∧
        (∀ᶠ y in 𝓝 x, r y = 0 → ‖-OAI.Analysis.PDE.Green.normalRealFlux d K r u y‖ ≤ ε) ∧
        (∀ᶠ y in 𝓝 x, r y = 0 → u y * OAI.Analysis.PDE.Green.normalRealFlux d K r v y = 0)) ∨
      (v =ᶠ[𝓝 x] (fun _ => 0)) ∧
      ((fun y => u y * OAI.Analysis.PDE.Green.normalRealFlux d K r v y) =ᶠ[𝓝 x] (fun _ => 0)) := by
    intro x hx hrx
    rcases hboundary x hx hrx with ⟨hreg, hlocal⟩ | hz
    · refine Or.inl ⟨hreg, ?_, ?_⟩
      · filter_upwards [hlocal] with y hy hyr
        simpa only [norm_neg] using (hy hyr).2
      · filter_upwards [hlocal] with y hy hyr
        simp only [(hy hyr).1, zero_mul]
    · refine Or.inr ⟨hz, ?_⟩
      filter_upwards [hz, OAI.Analysis.PDE.Green.secondGreenFlux_eventually_zero d K u v x hz] with y hyv hyF
      have hh := OAI.Analysis.PDE.Green.secondGreenFlux_normal_decomposition d K r u v y
      simp only [hyF, mul_zero, Finset.sum_const_zero, hyv, zero_mul, zero_add] at hh
      exact hh.symm
  have hcompact : IsCompact (euclideanLatticeCell c L a b) :=
    (OAI.Analysis.PDE.Green.euclideanCoordinates c).toHomeomorph.isCompact_preimage.mpr (isCompact_Icc.image L.continuous)
  obtain ⟨C, hC, hbound⟩ := OAI.Analysis.PDE.Green.localized_product_boundary_bound hcompact
    (hr.of_le (by norm_num)) hq₀ hq₁ hv.continuous hε hloc
  have he := weighted_euclidean_lattice_divergence_bound c L a b hab
    (OAI.Analysis.PDE.Green.secondGreenFlux d K u v) (OAI.Analysis.PDE.Green.contDiff_secondGreenFlux d K hK hu hv)
    (hr.of_le (by norm_num)) hv.continuous hε hW
    (fun x hx => by
      rw [OAI.Analysis.PDE.Green.secondGreenFlux_normal_decomposition]
      exact hbound x hx) hface
  have hb := (isBounded_euclideanLatticeCell c L a b).subset
    (inter_subset_left : ((euclideanLatticeCell c L a b) ∩ {x | r x < 0}) ⊆ _)
  have hvi : IntegrableOn (fun x => u x * ∑ i, fderiv ℝ (OAI.Analysis.PDE.Green.realFlux d K v i) x (d i))
      ((euclideanLatticeCell c L a b) ∩ {x | r x < 0}) :=
    OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hb (hu.continuous.mul
      (continuous_finsetSum _ (fun i _ => OAI.Analysis.PDE.Green.continuous_directional (OAI.Analysis.PDE.Green.contDiff_realFlux d K hK hv i) (d i))))
  have hui : IntegrableOn (fun x => v x * ∑ i, fderiv ℝ (OAI.Analysis.PDE.Green.realFlux d K u i) x (d i))
      ((euclideanLatticeCell c L a b) ∩ {x | r x < 0}) :=
    OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hb (hv.continuous.mul
      (continuous_finsetSum _ (fun i _ => OAI.Analysis.PDE.Green.continuous_directional (OAI.Analysis.PDE.Green.contDiff_realFlux d K hK hu i) (d i))))
  change ‖∫ x in (euclideanLatticeCell c L a b) ∩ {x | r x < 0},
    ∑ i, fderiv ℝ (OAI.Analysis.PDE.Green.secondGreenFlux d K u v i) x (d i)‖ ≤ |L.toLinearEquiv.toLinearMap.det| * (ε * W) at he
  simp_rw [OAI.Analysis.PDE.Green.secondGreenFlux_divergence d K hK hu hv hKs] at he
  rw [integral_sub hvi hui] at he
  have hS : MeasurableSet ((euclideanLatticeCell c L a b) ∩ {x | r x < 0}) :=
    (measurableSet_euclideanLatticeCell c L a b).inter
      (isOpen_lt hr.continuous continuous_const).measurableSet
  have hvEq : (∫ x in (euclideanLatticeCell c L a b) ∩ {x | r x < 0},
      u x * ∑ i, fderiv ℝ (OAI.Analysis.PDE.Green.realFlux d K v i) x (d i)) =
      ∫ x in (euclideanLatticeCell c L a b) ∩ {x | r x < 0},
        u x * ∑ i, ∑ j, K i j x * fderiv ℝ (fderiv ℝ v) x (d i) (d j) := by
    apply setIntegral_congr_fun hS
    intro x hx
    rcases hdiv x hx with hd | hz
    · exact congrArg (fun t : ℝ => u x * t) (OAI.Analysis.PDE.Green.realFlux_divergence_at d K hK hv x hd)
    · have hfirst : fderiv ℝ v x = 0 := by simpa using hz.fderiv_eq (𝕜 := ℝ)
      have hsecond : fderiv ℝ (fderiv ℝ v) x = 0 := by
        simpa using (hz.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)
      simp [OAI.Analysis.PDE.Green.fderiv_realFlux d K hK hv, hfirst, hsecond]
  have huEq : (∫ x in (euclideanLatticeCell c L a b) ∩ {x | r x < 0},
      v x * ∑ i, fderiv ℝ (OAI.Analysis.PDE.Green.realFlux d K u i) x (d i)) =
      ∫ x in (euclideanLatticeCell c L a b) ∩ {x | r x < 0},
        v x * ∑ i, ∑ j, K i j x * fderiv ℝ (fderiv ℝ u) x (d i) (d j) := by
    apply setIntegral_congr_fun hS
    intro x hx
    rcases hdiv x hx with hd | hz
    · exact congrArg (fun t : ℝ => v x * t) (OAI.Analysis.PDE.Green.realFlux_divergence_at d K hK hu x hd)
    · simp only [hz.eq_of_nhds, zero_mul]
  rw [hvEq, huEq] at he
  exact he

end OAI.Analysis.PDE.Concentration
end
end WrapFile0711

noncomputable section WrapFile0712
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter Matrix MeasureTheory OAI.Analysis.PDE.Green OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.OLinearAlgebra.Moore
open scoped Matrix.Norms.Elementwise Topology

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternion_current_second_green_lattice_localized_bound {n s m : ℕ} (e : Fin s → Quaternion ℝ)
    (c : (Fin n × Fin s) ≃ Fin (m + 1)) (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    (hA : ContDiff ℝ 1 A) (hAh : ∀ x, (A x).IsHermitian)
    {r u v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ}
    (hdiv : ∀ x ∈ (euclideanLatticeCell c L a b) ∩ {x | r x < 0},
      (∀ j, OAI.Analysis.Calculus.Quaternion.strongDivergence e (fun p => fderiv ℝ A x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) j = 0) ∨
      v =ᶠ[𝓝 x] (fun _ => 0))
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (hr : ContDiff ℝ 2 r)
    {ε G W : ℝ} (hε : 0 ≤ ε) (hG : 0 ≤ G)
    (hW : ∀ k : ℕ, (∫ x in Icc a b,
      OAI.Analysis.PDE.Green.normalCutoffWeight (r ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (L x))) k *
        ‖v ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (L x))‖) ≤ W)
    (hboundary : ∀ x ∈ euclideanLatticeCell c L a b, r x = 0 →
      (fderiv ℝ r x ≠ 0 ∧ ∀ᶠ y in 𝓝 x, r y = 0 → u y = 0 ∧
        ‖star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r y) ᵥ* A y‖ ≤ ε ∧ ‖OAI.Analysis.PDE.Dirichlet.quaternionGradient e u y‖ ≤ G) ∨
      v =ᶠ[𝓝 x] (fun _ => 0))
    (hface : CompatibleLatticeFaces c L a b r (OAI.Analysis.PDE.Green.secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q) u v)) :
    ‖(∫ x in (euclideanLatticeCell c L a b) ∩ {x | r x < 0},
      u x * OAI.OLinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e v x)) -
    ∫ x in (euclideanLatticeCell c L a b) ∩ {x | r x < 0},
      v x * OAI.OLinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x)‖ ≤ |L.toLinearEquiv.toLinearMap.det| * ((n : ℝ) * ε * G * W) := by
  have hK (p q : Fin n × Fin s) :
      ContDiff ℝ 1 (fun x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q) :=
    (OAI.Analysis.PDE.Green.realCoefficientCLM e p q).contDiff.comp hA
  have hKs (p q : Fin n × Fin s) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
      OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q = OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) q p :=
    (congrFun (congrFun (OAI.Analysis.Calculus.Quaternion.realCoefficients_isSymm e (A x) (hAh x)) p) q).symm
  have hd : ∀ x ∈ (euclideanLatticeCell c L a b) ∩ {x | r x < 0},
      (∀ q, (∑ p, fderiv ℝ (fun y => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A y) p q) x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) = 0) ∨
      v =ᶠ[𝓝 x] (fun _ => 0) := by
    intro x hx
    rcases hdiv x hx with h | h
    · apply Or.inl
      intro q
      simp_rw [OAI.Analysis.PDE.Green.fderiv_realCoefficient e _ _ (hA.differentiable (by norm_num) x)]
      exact OAI.Analysis.Calculus.Quaternion.realCoefficients_divergence_zero e _ h q
    · exact Or.inr h
  have hlocal : ∀ x ∈ euclideanLatticeCell c L a b, r x = 0 →
      (fderiv ℝ r x ≠ 0 ∧ ∀ᶠ y in 𝓝 x, r y = 0 → u y = 0 ∧
        ‖OAI.Analysis.PDE.Green.normalRealFlux OAI.Analysis.PDE.Dirichlet.coordinateVector (fun p q y => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A y) p q) r u y‖ ≤
          (n : ℝ) * ε * G) ∨ v =ᶠ[𝓝 x] (fun _ => 0) := by
    intro x hx hrx
    rcases hboundary x hx hrx with ⟨hreg, hlocal⟩ | hz
    · refine Or.inl ⟨hreg, ?_⟩
      filter_upwards [hlocal] with y hy hyr
      exact ⟨(hy hyr).1, OAI.Analysis.PDE.Green.normalRealFlux_bound e A r u y (hy hyr).2.1 (hy hyr).2.2⟩
    · exact Or.inr hz
  have h := real_operator_second_green_lattice_localized_bound c L a b hab
    (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q) hK hu hv hr hKs hd
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hε) hG) hW hlocal hface
  have hform (f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ) (hf : ContDiff ℝ 2 f) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
      OAI.OLinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e f x) =
      ∑ p, ∑ q, OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q * OAI.Analysis.PDE.Dirichlet.realHessian f x p q :=
    OAI.Analysis.PDE.Green.realTrace_hessianMap (A x) e (OAI.Analysis.PDE.Dirichlet.realHessian f x) (OAI.Analysis.PDE.Dirichlet.realHessian_isSymm hf.contDiffAt)
  simpa only [hform u hu, hform v hv, OAI.Analysis.PDE.Dirichlet.realHessian, OAI.Analysis.PDE.Dirichlet.coordinateVector] using h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem current_time_test_lattice_localized_bound {n s m : ℕ} (e : Fin s → Quaternion ℝ)
    (he : ∀ α β, (e α * star (e β)).re = if α = β then 1 else 0)
    (c : (Fin (n + 1) × Fin s) ≃ Fin (m + 1)) (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ)}
    (hA : ContDiff ℝ 1 A) (hAh : ∀ x, (A x).IsHermitian)
    {r u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ} {η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s → ℝ}
    (hdiv : ∀ x ∈ (euclideanLatticeCell c L a b) ∩ {x | r x < 0},
      (∀ j, OAI.Analysis.Calculus.Quaternion.strongDivergence e (fun p => fderiv ℝ A x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) j = 0) ∨
      (fun y => η (OAI.Analysis.PDE.Green.timeProjection n s y)) =ᶠ[𝓝 x] (fun _ => 0))
    (hu : ContDiff ℝ 2 u) (hη : ContDiff ℝ 2 η) (hr : ContDiff ℝ 2 r)
    {ε G W : ℝ} (hε : 0 ≤ ε) (hG : 0 ≤ G)
    (hW : ∀ k : ℕ, (∫ x in Icc a b,
      OAI.Analysis.PDE.Green.normalCutoffWeight (r ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (L x))) k *
        ‖η (OAI.Analysis.PDE.Green.timeProjection n s ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (L x)))‖) ≤ W)
    (hboundary : ∀ x ∈ euclideanLatticeCell c L a b, r x = 0 →
      (fderiv ℝ r x ≠ 0 ∧ ∀ᶠ y in 𝓝 x, r y = 0 → u y = 0 ∧
        ‖star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r y) ᵥ* A y‖ ≤ ε ∧ ‖OAI.Analysis.PDE.Dirichlet.quaternionGradient e u y‖ ≤ G) ∨
      (fun y => η (OAI.Analysis.PDE.Green.timeProjection n s y)) =ᶠ[𝓝 x] (fun _ => 0))
    (hface : CompatibleLatticeFaces c L a b r (OAI.Analysis.PDE.Green.secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q) u (fun x => η (OAI.Analysis.PDE.Green.timeProjection n s x)))) :
    ‖(∫ x in (euclideanLatticeCell c L a b) ∩ {x | r x < 0},
      Laplacian.laplacian η (OAI.Analysis.PDE.Green.timeProjection n s x) * (u x * (A x 0 0).re)) -
    ∫ x in (euclideanLatticeCell c L a b) ∩ {x | r x < 0},
      η (OAI.Analysis.PDE.Green.timeProjection n s x) * OAI.OLinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x)‖ ≤
        |L.toLinearEquiv.toLinearMap.det| * ((n + 1 : ℕ) * ε * G * W) := by
  have h := quaternion_current_second_green_lattice_localized_bound e c L a b hab hA hAh hdiv hu
    (hη.comp (OAI.Analysis.PDE.Green.timeProjection n s).contDiff) hr hε hG hW hboundary hface
  have hid (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s) :
      u x * OAI.OLinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => η (OAI.Analysis.PDE.Green.timeProjection n s y)) x) =
        Laplacian.laplacian η (OAI.Analysis.PDE.Green.timeProjection n s x) * (u x * (A x 0 0).re) := by
    rw [OAI.Analysis.PDE.Green.realTrace_mul_time_test e he hη]
    ring
  simpa only [Function.comp_def, hid] using h

end OAI.Analysis.PDE.Concentration
end
end WrapFile0712

noncomputable section WrapFile0976
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fderiv_slice_right_at {f : ℝ × E → F} {t : ℝ} {x : E}
    (hf : DifferentiableAt ℝ f (t, x)) :
    fderiv ℝ (fun y ↦ f (t, y)) x =
      (fderiv ℝ f (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ E) := by
  have hi : HasFDerivAt (fun y : E ↦ (t, y)) (ContinuousLinearMap.inr ℝ ℝ E) x := by
    change HasFDerivAt (fun y : E ↦ (t, y))
      ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E)) x
    simpa only [id_eq] using (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
  exact (hf.hasFDerivAt.comp x hi).fderiv

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_slice_fderiv {f : ℝ × E → F} {I : Set ℝ}
    (hI : IsOpen I) (hf : ContDiffOn ℝ ∞ f {p | p.1 ∈ I}) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E ↦ fderiv ℝ (fun y ↦ f (p.1, y)) p.2)
      {p | p.1 ∈ I} := by
  have hopen : IsOpen {p : ℝ × E | p.1 ∈ I} := hI.preimage continuous_fst
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ f) {p | p.1 ∈ I} :=
    hf.fderiv_of_isOpen hopen (by simp)
  apply (hd.clm_comp contDiffOn_const).congr
  intro p hp
  exact fderiv_slice_right_at ((hf p hp).contDiffAt (hopen.mem_nhds hp) |>.differentiableAt (by simp))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def inverseFamily (Φ : ℝ × E → E) (t : ℝ) (x : E) : E :=
  Function.invFun (fun y ↦ Φ (t, y)) x

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def inverseJacobian (Φ : ℝ × E → E) (p : ℝ × E) : E →L[ℝ] E :=
  fderiv ℝ (inverseFamily Φ p.1) (Φ p)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def inverseHessian (Φ : ℝ × E → E) (p : ℝ × E) : E →L[ℝ] E →L[ℝ] E :=
  fderiv ℝ (fderiv ℝ (inverseFamily Φ p.1)) (Φ p)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_inverseJacobian {Φ : ℝ × E → E} {I : Set ℝ}
    (hI : IsOpen I) (hΦ : ContDiff ℝ ∞ Φ)
    (hi : ContDiffOn ℝ ∞ (fun p : ℝ × E ↦ inverseFamily Φ p.1 p.2) {p | p.1 ∈ I}) :
    ContDiffOn ℝ ∞ (inverseJacobian Φ) {p | p.1 ∈ I} := by
  exact (contDiffOn_slice_fderiv hI hi).comp (contDiff_fst.prodMk hΦ).contDiffOn
    (fun p hp ↦ hp)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_inverseHessian {Φ : ℝ × E → E} {I : Set ℝ}
    (hI : IsOpen I) (hΦ : ContDiff ℝ ∞ Φ)
    (hi : ContDiffOn ℝ ∞ (fun p : ℝ × E ↦ inverseFamily Φ p.1 p.2) {p | p.1 ∈ I}) :
    ContDiffOn ℝ ∞ (inverseHessian Φ) {p | p.1 ∈ I} := by
  exact (contDiffOn_slice_fderiv hI (contDiffOn_slice_fderiv hI hi)).comp
    (contDiff_fst.prodMk hΦ).contDiffOn (fun p hp ↦ hp)

omit [NormedSpace ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem inverseFamily_equivariant {Φ : ℝ × E → E} (t : ℝ)
    (hb : Function.Bijective (fun x ↦ Φ (t, x))) (v : E)
    (hp : ∀ x, Φ (t, x + v) = Φ (t, x) + v) (x : E) :
    inverseFamily Φ t (x + v) = inverseFamily Φ t x + v := by
  apply hb.injective
  change Φ (t, inverseFamily Φ t (x + v)) = Φ (t, inverseFamily Φ t x + v)
  rw [hp]
  exact (Function.invFun_eq (hb.surjective (x + v))).trans
    (congrArg (fun y ↦ y + v) (Function.invFun_eq (hb.surjective x))).symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fderiv_equivariant {f : E → F} (v : E) (w : F)
    (hp : ∀ x, f (x + v) = f x + w) (x : E) :
    fderiv ℝ f (x + v) = fderiv ℝ f x := by
  have he : (fun y ↦ f (y + v)) = fun y ↦ f y + w := funext hp
  calc
    _ = fderiv ℝ (fun y ↦ f (y + v)) x := (fderiv_comp_add_right v).symm
    _ = fderiv ℝ (fun y ↦ f y + w) x := by rw [he]
    _ = _ := fderiv_add_const w

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem inverseJacobian_periodic {Φ : ℝ × E → E} (t : ℝ)
    (hb : Function.Bijective (fun x ↦ Φ (t, x))) (v : E)
    (hp : ∀ x, Φ (t, x + v) = Φ (t, x) + v) (x : E) :
    inverseJacobian Φ (t, x + v) = inverseJacobian Φ (t, x) := by
  change fderiv ℝ (inverseFamily Φ t) (Φ (t, x + v)) = _
  rw [hp]
  exact fderiv_equivariant v v (inverseFamily_equivariant t hb v hp) _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem inverseHessian_periodic {Φ : ℝ × E → E} (t : ℝ)
    (hb : Function.Bijective (fun x ↦ Φ (t, x))) (v : E)
    (hp : ∀ x, Φ (t, x + v) = Φ (t, x) + v) (x : E) :
    inverseHessian Φ (t, x + v) = inverseHessian Φ (t, x) := by
  change fderiv ℝ (fderiv ℝ (inverseFamily Φ t)) (Φ (t, x + v)) = _
  rw [hp]
  apply fderiv_equivariant v 0
  intro y
  rw [add_zero]
  exact fderiv_equivariant v v (inverseFamily_equivariant t hb v hp) y

omit [NormedSpace ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem inverseFamily_zero {Φ : ℝ × E → E} (hzero : ∀ x, Φ (0, x) = x) :
    inverseFamily Φ 0 = id := by
  funext x
  change inverseFamily Φ 0 x = x
  have he : Φ (0, inverseFamily Φ 0 x) = x :=
    Function.invFun_eq (show ∃ y, Φ (0, y) = x from ⟨x, hzero x⟩)
  exact (hzero (inverseFamily Φ 0 x)).symm.trans he

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem inverseJacobian_zero {Φ : ℝ × E → E} (hzero : ∀ x, Φ (0, x) = x) (x : E) :
    inverseJacobian Φ (0, x) = ContinuousLinearMap.id ℝ E := by
  change fderiv ℝ (inverseFamily Φ 0) (Φ (0, x)) = _
  rw [inverseFamily_zero hzero, fderiv_id]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem inverseHessian_zero {Φ : ℝ × E → E} (hzero : ∀ x, Φ (0, x) = x) (x : E) :
    inverseHessian Φ (0, x) = 0 := by
  change fderiv ℝ (fderiv ℝ (inverseFamily Φ 0)) (Φ (0, x)) = 0
  rw [inverseFamily_zero hzero]
  have he : fderiv ℝ (id : E → E) = fun _ ↦ ContinuousLinearMap.id ℝ E := by
    funext y
    exact fderiv_id
  rw [he, fderiv_const_apply]

omit [NormedSpace ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem inverseFamily_preserves_level {Φ : ℝ × E → E} (t : ℝ)
    (hb : Function.Bijective (fun x ↦ Φ (t, x))) (r : E → ℝ)
    (hr : ∀ x, r (Φ (t, x)) = r x) (x : E) :
    r (inverseFamily Φ t x) = r x := by
  have he := Function.invFun_eq (hb.surjective x)
  calc
    r (inverseFamily Φ t x) = r (Φ (t, inverseFamily Φ t x)) := (hr _).symm
    _ = r x := congrArg r he

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile0976

noncomputable section WrapFile0977
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Schauder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def parameterDerivative (f : ℝ × E → F) (p : ℝ × E) : F :=
  deriv (fun t => f (t,p.2)) p.1

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasDerivAt_parameter_slice {f : ℝ × E → F} {t : ℝ} {x : E}
    (hf : DifferentiableAt ℝ f (t,x)) :
    HasDerivAt (fun s => f (s,x)) (fderiv ℝ f (t,x) (1,0)) t := by
  simpa only [Function.comp_def] using!
    hf.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem parameterDerivative_eq {f : ℝ × E → F} {p : ℝ × E}
    (hf : DifferentiableAt ℝ f p) :
    parameterDerivative f p = fderiv ℝ f p (1,0) :=
  (hasDerivAt_parameter_slice hf).deriv

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_parameterDerivative {f : ℝ × E → F} {U : Set ℝ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f {p | p.1 ∈ U}) :
    ContDiffOn ℝ ∞ (parameterDerivative f) {p | p.1 ∈ U} := by
  have hopen : IsOpen {p : ℝ × E | p.1 ∈ U} := hU.preimage continuous_fst
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ f) {p | p.1 ∈ U} :=
    hf.fderiv_of_isOpen hopen (by simp)
  apply (hD.clm_apply contDiffOn_const).congr
  intro p hp
  exact parameterDerivative_eq ((hf p hp).contDiffAt (hopen.mem_nhds hp) |>.differentiableAt (by simp))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_parameter_space_slice {f : ℝ × E → F} {U : Set ℝ}
    (hf : ContDiffOn ℝ ∞ f {p | p.1 ∈ U}) {t : ℝ} (ht : t ∈ U) :
    ContDiff ℝ ∞ (fun x => f (t,x)) := by
  rw [← contDiffOn_univ]
  exact hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun x _ => ht)

omit [NormedSpace ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem parameterDerivative_periodic {f : ℝ × E → F} {U : Set ℝ}
    (hU : IsOpen U) {t : ℝ} (ht : t ∈ U) (v : E)
    (hp : ∀ s ∈ U, ∀ x, f (s,x+v) = f (s,x)) (x : E) :
    parameterDerivative f (t,x+v) = parameterDerivative f (t,x) := by
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [hU.mem_nhds ht] with s hs
  exact hp s hs x

end OAI.Analysis.PDE.Schauder
end
end WrapFile0977

noncomputable section WrapFile1766
open Set Filter Metric Module
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder

variable {E P V F I : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype I]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_periodic_holder_family
    (e : E ≃L[ℝ] P × V) (b : Basis I ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    {U : Set ℝ} (f : ℝ × E → F) (hf : ContDiffOn ℝ ∞ f {p | p.1 ∈ U})
    (hp : ∀ t ∈ U, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => f (t,x))) :
    ∃ T : ℝ → OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} F α,
      ∀ t ∈ U, ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (T t) x = f (t,x) := by
  classical
  have he t (ht : t ∈ U) := OAI.Analysis.PDE.Dirichlet.exists_periodic_holder_field e b hK hr hrp hbounded
    (fun x => f (t,x)) ((contDiff_parameter_space_slice hf ht).of_le (by simp))
    (hp t ht) hα hα1
  let T (t : ℝ) : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} F α :=
    if ht : t ∈ U then (he t ht).choose else 0
  refine ⟨T,?_⟩
  intro t ht x
  simpa only [T,dite_eq_left ht] using (he t ht).choose_spec x

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuousOn_periodic_holder_family
    (e : E ≃L[ℝ] P × V) (b : Basis I ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) {U : Set ℝ} (hU : IsOpen U)
    (f : ℝ × E → F) (hf : ContDiffOn ℝ ∞ f {p | p.1 ∈ U})
    (hp : ∀ t ∈ U, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => f (t,x)))
    (T : ℝ → OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} F α)
    (hT : ∀ t ∈ U, ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (T t) x = f (t,x)) : ContinuousOn T U := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply continuous_periodic_holder_family e b hK hr hrp hbounded hα hα1
    (fun t : U => fun x => f (t,x)) (fun t : U => T t)
  · exact hf.continuousOn.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd) (fun p => p.1.property)
  · exact (OAI.Analysis.PDE.Dirichlet.contDiffOn_slice_fderiv hU hf).continuousOn.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd) (fun p => p.1.property)
  · intro t x
    exact (contDiff_parameter_space_slice hf t.property).differentiable (by simp) x
  · intro t
    exact hp t t.property
  · intro t x
    exact hT t t.property x

omit [ProperSpace E] [Fintype I] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem parameterDerivative_latticePeriodic
    (e : E ≃L[ℝ] P × V) (b : Basis I ℝ P) {U : Set ℝ} (hU : IsOpen U)
    {f : ℝ × E → F} (hp : ∀ t ∈ U, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => f (t,x)))
    {t : ℝ} (ht : t ∈ U) :
    OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => parameterDerivative f (t,x)) := by
  intro x l
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [hU.mem_nhds ht] with s hs
  exact hp s hs x l

end OAI.Analysis.PDE.Schauder
end
end WrapFile1766

noncomputable section WrapFile1767
open Set Filter Module
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder

variable {E P V F I : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype I]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasDerivAt_periodic_holder_family
    (e : E ≃L[ℝ] P × V) (b : Basis I ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) {U : Set ℝ} (hU : IsOpen U)
    (f : ℝ × E → F) (hf : ContDiffOn ℝ ∞ f {p | p.1 ∈ U})
    (hp : ∀ t ∈ U, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => f (t,x)))
    (T S : ℝ → OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} F α)
    (hT : ∀ t ∈ U, ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (T t) x = f (t,x))
    (hS : ∀ t ∈ U, ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (S t) x = parameterDerivative f (t,x))
    {a : ℝ} (ha : a ∈ U) : HasDerivAt T (S a) a := by
  have hpD : ∀ t ∈ U, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => parameterDerivative f (t,x)) :=
    fun t ht => parameterDerivative_latticePeriodic e b hU hp ht
  have hcS := continuousOn_periodic_holder_family e b hK hr hrp hbounded hα hα1 hU
    (parameterDerivative f) (contDiffOn_parameterDerivative hU hf) hpD S hS
  apply hasDerivAt_holder_of_pointwise hU ha (hcS.continuousAt (hU.mem_nhds ha))
  intro t ht x
  have hdiff : DifferentiableAt ℝ f (t,(x : E)) :=
    ((hf (t,x) ht).contDiffAt ((hU.preimage continuous_fst).mem_nhds ht)).differentiableAt (by simp)
  have hd := hasDerivAt_parameter_slice hdiff
  rw [← parameterDerivative_eq hdiff,← hS t ht x] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [hU.mem_nhds ht] with s hs
  exact hT s hs x

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_periodic_holder_family
    (e : E ≃L[ℝ] P × V) (b : Basis I ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) {U : Set ℝ} (hU : IsOpen U)
    (f : ℝ × E → F) (hf : ContDiffOn ℝ ∞ f {p | p.1 ∈ U})
    (hp : ∀ t ∈ U, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => f (t,x)))
    (T : ℝ → OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} F α)
    (hT : ∀ t ∈ U, ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (T t) x = f (t,x)) :
    ContDiffOn ℝ ∞ T U := by
  rw [contDiffOn_infty]
  intro q
  induction q generalizing f T with
  | zero =>
      exact contDiffOn_zero.mpr (continuousOn_periodic_holder_family
        e b hK hr hrp hbounded hα hα1 hU f hf hp T hT)
  | succ q ih =>
      have hfD := contDiffOn_parameterDerivative hU hf
      have hpD : ∀ t ∈ U, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => parameterDerivative f (t,x)) :=
        fun t ht => parameterDerivative_latticePeriodic e b hU hp ht
      obtain ⟨S,hS⟩ := exists_periodic_holder_family e b hK hr hrp hbounded hα hα1
        (parameterDerivative f) hfD hpD
      have hd t (ht : t ∈ U) : HasDerivAt T (S t) t :=
        hasDerivAt_periodic_holder_family e b hK hr hrp hbounded hα hα1 hU
          f hf hp T S hT hS ht
      rw [show (↑(q+1) : ℕ∞ω) = (q : ℕ∞ω)+1 by simp,
        contDiffOn_succ_iff_deriv_of_isOpen hU]
      refine ⟨fun t ht => (hd t ht).differentiableAt.differentiableWithinAt,?_,?_⟩
      · intro hq
        exact (by simp at hq)
      · exact (ih (parameterDerivative f) hfD hpD S hS).congr
          (fun t ht => (hd t ht).deriv)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_smooth_periodic_holder_family
    (e : E ≃L[ℝ] P × V) (b : Basis I ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) {U : Set ℝ} (hU : IsOpen U)
    (f : ℝ × E → F) (hf : ContDiffOn ℝ ∞ f {p | p.1 ∈ U})
    (hp : ∀ t ∈ U, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => f (t,x))) :
    ∃ T : ℝ → OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} F α, ContDiffOn ℝ ∞ T U ∧
      ∀ t ∈ U, ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (T t) x = f (t,x) := by
  obtain ⟨T,hT⟩ := exists_periodic_holder_family e b hK hr hrp hbounded hα hα1 f hf hp
  exact ⟨T,contDiffOn_periodic_holder_family e b hK hr hrp hbounded hα hα1 hU f hf hp T hT,hT⟩

end OAI.Analysis.PDE.Schauder
end
end WrapFile1767

noncomputable section WrapFile1768
open Set Module
open scoped ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder

variable {E P V I : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype I]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
structure DeformationFields (r : E → ℝ) (α : ℝ) (U : Set ℝ)
    (Φ : ℝ × E → E) (B₀ f : E → ℝ) where
  jacobian : ℝ → OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} (E →L[ℝ] E) α
  curvature : ℝ → OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} (E →L[ℝ] E →L[ℝ] E) α
  background : ℝ → OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} (E →L[ℝ] E →L[ℝ] ℝ) α
  source : ℝ → OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} ℝ α
  jacobian_smooth : ContDiffOn ℝ ∞ jacobian U
  curvature_smooth : ContDiffOn ℝ ∞ curvature U
  background_smooth : ContDiffOn ℝ ∞ background U
  source_smooth : ContDiffOn ℝ ∞ source U
  jacobian_value : ∀ t ∈ U, ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (jacobian t) x = OAI.Analysis.PDE.Dirichlet.inverseJacobian Φ (t,x)
  curvature_value : ∀ t ∈ U, ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (curvature t) x = OAI.Analysis.PDE.Dirichlet.inverseHessian Φ (t,x)
  background_value : ∀ t ∈ U, ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (background t) x =
    fderiv ℝ (fderiv ℝ B₀) (Φ (t,x))
  source_value : ∀ t ∈ U, ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (source t) x = f (Φ (t,x))

omit [ProperSpace E] [Fintype I] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem latticePeriodic_comp_equivariant {F : Type*}
    (e : E ≃L[ℝ] P × V) (b : Basis I ℝ P) {g : E → F} (hg : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b g)
    (φ : E → E) (hφ : ∀ l : Submodule.span ℤ (Set.range b), ∀ x,
      φ (x+e.symm ((l:P),0)) = φ x+e.symm ((l:P),0)) :
    OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (g ∘ φ) := by
  intro x l
  change g (φ (e.symm ((e x).1+(l:P),(e x).2))) = g (φ x)
  rw [OAI.Analysis.PDE.Dirichlet.lattice_translate_eq,add_comm (e.symm ((l:P),0)) x,hφ l]
  have h := hg (φ x) l
  simpa only [OAI.Analysis.PDE.Dirichlet.lattice_translate_eq,add_comm (e.symm ((l:P),0)) (φ x)] using h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem nonempty_deformationFields
    (e : E ≃L[ℝ] P × V) (b : Basis I ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) {U : Set ℝ} (hU : IsOpen U)
    (Φ : ℝ × E → E) (hΦ : ContDiff ℝ ∞ Φ)
    (hi : ContDiffOn ℝ ∞ (fun p : ℝ × E => OAI.Analysis.PDE.Dirichlet.inverseFamily Φ p.1 p.2) {p | p.1 ∈ U})
    (hbij : ∀ t ∈ U, Function.Bijective (fun x => Φ (t,x)))
    (hper : ∀ t ∈ U, ∀ l : Submodule.span ℤ (Set.range b), ∀ x,
      Φ (t,x+e.symm ((l:P),0)) = Φ (t,x)+e.symm ((l:P),0))
    (B₀ f : E → ℝ) (hB₀ : ContDiff ℝ ∞ B₀) (hf : ContDiff ℝ ∞ f)
    (hpB : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fderiv ℝ (fderiv ℝ B₀))) (hpf : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b f) :
    Nonempty (DeformationFields r α U Φ B₀ f) := by
  have hJ := OAI.Analysis.PDE.Dirichlet.contDiffOn_inverseJacobian hU hΦ hi
  have hT := OAI.Analysis.PDE.Dirichlet.contDiffOn_inverseHessian hU hΦ hi
  have hpJ t (ht : t ∈ U) : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => OAI.Analysis.PDE.Dirichlet.inverseJacobian Φ (t,x)) := by
    intro x l
    rw [OAI.Analysis.PDE.Dirichlet.lattice_translate_eq,add_comm (e.symm ((l:P),0)) x]
    exact OAI.Analysis.PDE.Dirichlet.inverseJacobian_periodic t (hbij t ht) _ (hper t ht l) x
  have hpT t (ht : t ∈ U) : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => OAI.Analysis.PDE.Dirichlet.inverseHessian Φ (t,x)) := by
    intro x l
    rw [OAI.Analysis.PDE.Dirichlet.lattice_translate_eq,add_comm (e.symm ((l:P),0)) x]
    exact OAI.Analysis.PDE.Dirichlet.inverseHessian_periodic t (hbij t ht) _ (hper t ht l) x
  have hBB : ContDiff ℝ ∞ (fun p => fderiv ℝ (fderiv ℝ B₀) (Φ p)) :=
    ((hB₀.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)).comp hΦ
  obtain ⟨J,hJs,hJv⟩ := exists_smooth_periodic_holder_family e b hK hr hrp hbounded hα hα1 hU
    (OAI.Analysis.PDE.Dirichlet.inverseJacobian Φ) hJ hpJ
  obtain ⟨T,hTs,hTv⟩ := exists_smooth_periodic_holder_family e b hK hr hrp hbounded hα hα1 hU
    (OAI.Analysis.PDE.Dirichlet.inverseHessian Φ) hT hpT
  obtain ⟨B,hBs,hBv⟩ := exists_smooth_periodic_holder_family e b hK hr hrp hbounded hα hα1 hU
    (fun p => fderiv ℝ (fderiv ℝ B₀) (Φ p)) hBB.contDiffOn
    (fun t ht => latticePeriodic_comp_equivariant e b hpB _ (hper t ht))
  obtain ⟨F,hFs,hFv⟩ := exists_smooth_periodic_holder_family e b hK hr hrp hbounded hα hα1 hU
    (fun p => f (Φ p)) (hf.comp hΦ).contDiffOn
    (fun t ht => latticePeriodic_comp_equivariant e b hpf _ (hper t ht))
  exact ⟨⟨J,T,B,F,hJs,hTs,hBs,hFs,hJv,hTv,hBv,hFv⟩⟩

end OAI.Analysis.PDE.Schauder
end
end WrapFile1768

noncomputable section WrapFile0978
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Schauder

variable {Z E F : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def parameterFDerivative (f : Z × E → F) (p : Z × E) : Z →L[ℝ] F :=
  fderiv ℝ (fun t => f (t,p.2)) p.1

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasFDerivAt_parameter_slice {f : Z × E → F} {t : Z} {x : E}
    (hf : DifferentiableAt ℝ f (t,x)) :
    HasFDerivAt (fun s => f (s,x))
      ((fderiv ℝ f (t,x)).comp (ContinuousLinearMap.inl ℝ Z E)) t := by
  have hi : HasFDerivAt (fun s : Z => (s,x)) (ContinuousLinearMap.inl ℝ Z E) t := by
    change HasFDerivAt (fun s : Z => (s,x))
      ((ContinuousLinearMap.id ℝ Z).prod (0 : Z →L[ℝ] E)) t
    simpa only [id_eq] using (hasFDerivAt_id t).prodMk (hasFDerivAt_const x t)
  exact hf.hasFDerivAt.comp t hi

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem parameterFDerivative_eq {f : Z × E → F} {p : Z × E}
    (hf : DifferentiableAt ℝ f p) :
    parameterFDerivative f p =
      (fderiv ℝ f p).comp (ContinuousLinearMap.inl ℝ Z E) :=
  (hasFDerivAt_parameter_slice hf).fderiv

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fderiv_space_slice {f : Z × E → F} {p : Z × E}
    (hf : DifferentiableAt ℝ f p) :
    fderiv ℝ (fun x => f (p.1,x)) p.2 =
      (fderiv ℝ f p).comp (ContinuousLinearMap.inr ℝ Z E) := by
  have hi : HasFDerivAt (fun x : E => (p.1,x)) (ContinuousLinearMap.inr ℝ Z E) p.2 := by
    change HasFDerivAt (fun x : E => (p.1,x))
      ((0 : E →L[ℝ] Z).prod (ContinuousLinearMap.id ℝ E)) p.2
    simpa only [id_eq] using (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
  exact (hf.hasFDerivAt.comp p.2 hi).fderiv

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_parameterFDerivative {f : Z × E → F} {U : Set Z}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f {p | p.1 ∈ U}) :
    ContDiffOn ℝ ∞ (parameterFDerivative f) {p | p.1 ∈ U} := by
  have hopen : IsOpen {p : Z × E | p.1 ∈ U} := hU.preimage continuous_fst
  have hd := hf.fderiv_of_isOpen hopen (m := ∞) (by simp)
  apply (hd.clm_comp contDiffOn_const).congr
  intro p hp
  exact parameterFDerivative_eq ((hf p hp).contDiffAt (hopen.mem_nhds hp) |>.differentiableAt (by simp))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_space_fderiv {f : Z × E → F} {U : Set Z}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f {p | p.1 ∈ U}) :
    ContDiffOn ℝ ∞ (fun p : Z × E => fderiv ℝ (fun x => f (p.1,x)) p.2)
      {p | p.1 ∈ U} := by
  have hopen : IsOpen {p : Z × E | p.1 ∈ U} := hU.preimage continuous_fst
  have hd := hf.fderiv_of_isOpen hopen (m := ∞) (by simp)
  apply (hd.clm_comp contDiffOn_const).congr
  intro p hp
  exact fderiv_space_slice ((hf p hp).contDiffAt (hopen.mem_nhds hp) |>.differentiableAt (by simp))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_fixed_parameter_slice {f : Z × E → F} {U : Set Z}
    (hf : ContDiffOn ℝ ∞ f {p | p.1 ∈ U}) {t : Z} (ht : t ∈ U) :
    ContDiff ℝ ∞ (fun x => f (t,x)) := by
  rw [← contDiffOn_univ]
  exact hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun x _ => ht)

end OAI.Analysis.PDE.Schauder
end
end WrapFile0978

noncomputable section WrapFile1774
open Set
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

variable {n : ℕ} {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ} {α : ℝ} {I : Set ℝ}
  {Φ : ℝ × OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4} {B₀ f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ}
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance deformationDualGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance deformationDualSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance deformationEndGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance deformationEndSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance deformationSecondGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance deformationSecondSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance deformationMapGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance deformationMapSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def DeformationFields.mooreOperator (C : DeformationFields r α I Φ B₀ f) (hα : 0 ≤ α)
    (D₁ : Z →L[ℝ] OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) α)
    (D₂ : Z →L[ℝ] OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) α)
    (p : ℝ × Z) : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} ℝ α :=
  transformedBackgroundMooreField hα (C.background p.1) (C.jacobian p.1)
    (C.curvature p.1) (D₁ p.2) (D₂ p.2) - C.source p.1

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem DeformationFields.contDiffOn_mooreOperator
    (C : DeformationFields r α I Φ B₀ f) (hα : 0 ≤ α)
    (D₁ : Z →L[ℝ] OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) α)
    (D₂ : Z →L[ℝ] OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) α) :
    ContDiffOn ℝ ∞ (C.mooreOperator hα D₁ D₂) {p | p.1 ∈ I} := by
  have hB₀ : ContDiffOn ℝ ∞ (fun p : ℝ × Z => C.background p.1) {p | p.1 ∈ I} :=
    C.background_smooth.comp contDiffOn_fst (fun p hp => hp)
  have hJ : ContDiffOn ℝ ∞ (fun p : ℝ × Z => C.jacobian p.1) {p | p.1 ∈ I} :=
    C.jacobian_smooth.comp contDiffOn_fst (fun p hp => hp)
  have hT : ContDiffOn ℝ ∞ (fun p : ℝ × Z => C.curvature p.1) {p | p.1 ∈ I} :=
    C.curvature_smooth.comp contDiffOn_fst (fun p hp => hp)
  have hF : ContDiffOn ℝ ∞ (fun p : ℝ × Z => C.source p.1) {p | p.1 ∈ I} :=
    C.source_smooth.comp contDiffOn_fst (fun p hp => hp)
  have hp : ContDiffOn ℝ ∞ (fun p : ℝ × Z => D₁ p.2) {p | p.1 ∈ I} :=
    (D₁.contDiff.comp contDiff_snd).contDiffOn
  have hB : ContDiffOn ℝ ∞ (fun p : ℝ × Z => D₂ p.2) {p | p.1 ∈ I} :=
    (D₂.contDiff.comp contDiff_snd).contDiffOn
  exact (contDiffOn_transformedBackgroundMooreField hα hB₀ hJ hT hp hB).sub hF

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem DeformationFields.mooreOperator_value
    (C : DeformationFields r α I Φ B₀ f) (hα : 0 ≤ α)
    (D₁ : Z →L[ℝ] OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) α)
    (D₂ : Z →L[ℝ] OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) α)
    {t : ℝ} (ht : t ∈ I) (v : Z) (u : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ) (x : {x | r x ≤ 0})
    (hbij : Function.Bijective (fun y => Φ (t,y)))
    (hB₀ : ContDiffAt ℝ 2 B₀ (Φ (t,x))) (hu : ContDiffAt ℝ 2 u x)
    (hi : ContDiffAt ℝ 2 (OAI.Analysis.PDE.Dirichlet.inverseFamily Φ t) (Φ (t,x)))
    (hD₁ : OAI.Analysis.Normed.Function.Holder.HolderMap.value (D₁ v) x = fderiv ℝ u x)
    (hD₂ : OAI.Analysis.Normed.Function.Holder.HolderMap.value (D₂ v) x = fderiv ℝ (fderiv ℝ u) x) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.mooreOperator hα D₁ D₂ (t,v)) x =
      OAI.OLinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots
        (fun y => B₀ y+u (OAI.Analysis.PDE.Dirichlet.inverseFamily Φ t y)) (Φ (t,x))) - f (Φ (t,x)) := by
  change OAI.Analysis.Normed.Function.Holder.HolderMap.value (transformedBackgroundMooreField hα (C.background t)
    (C.jacobian t) (C.curvature t) (D₁ v) (D₂ v)) x - OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.source t) x = _
  rw [C.source_value t ht x]
  congr 1
  apply transformedBackgroundMooreField_eq_composition hα _ _ _ _ _ B₀ u
    (OAI.Analysis.PDE.Dirichlet.inverseFamily Φ t) x x (Φ (t,x)) hB₀ hu hi
  · exact Function.leftInverse_invFun hbij.injective x
  · exact C.background_value t ht x
  · exact C.jacobian_value t ht x
  · exact C.curvature_value t ht x
  · exact hD₁
  · exact hD₂

end OAI.Analysis.PDE.Schauder
end
end WrapFile1774

noncomputable section WrapFile0984
open Set Filter Metric Module
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder

variable {Z E P V F ι : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_periodic_parameter_family
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    {U : Set Z} (f : Z × E → F) (hf : ContDiffOn ℝ ∞ f {p | p.1 ∈ U})
    (hp : ∀ t ∈ U, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => f (t,x))) :
    ∃ T : Z → OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} F α,
      ∀ t ∈ U, ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (T t) x = f (t,x) := by
  classical
  have he t (ht : t ∈ U) := OAI.Analysis.PDE.Dirichlet.exists_periodic_holder_field e b hK hr hrp hbounded
    (fun x => f (t,x)) ((contDiff_fixed_parameter_slice hf ht).of_le (by simp))
    (hp t ht) hα hα1
  let T (t : Z) : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} F α :=
    if ht : t ∈ U then (he t ht).choose else 0
  refine ⟨T,?_⟩
  intro t ht x
  simpa only [T,dite_eq_left ht] using (he t ht).choose_spec x

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuousOn_periodic_parameter_family
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) {U : Set Z} (hU : IsOpen U)
    (f : Z × E → F) (hf : ContDiffOn ℝ ∞ f {p | p.1 ∈ U})
    (hp : ∀ t ∈ U, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => f (t,x)))
    (T : Z → OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} F α)
    (hT : ∀ t ∈ U, ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (T t) x = f (t,x)) : ContinuousOn T U := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply continuous_periodic_holder_family e b hK hr hrp hbounded hα hα1
    (fun t : U => fun x => f (t,x)) (fun t : U => T t)
  · exact hf.continuousOn.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd) (fun p => p.1.property)
  · exact (contDiffOn_space_fderiv hU hf).continuousOn.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd) (fun p => p.1.property)
  · intro t x
    exact (contDiff_fixed_parameter_slice hf t.property).differentiable (by simp) x
  · intro t
    exact hp t t.property
  · intro t x
    exact hT t t.property x

omit [ProperSpace E] [Fintype ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem parameterFDerivative_latticePeriodic
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {U : Set Z} (hU : IsOpen U)
    {f : Z × E → F} (hp : ∀ t ∈ U, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => f (t,x)))
    {t : Z} (ht : t ∈ U) :
    OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => parameterFDerivative f (t,x)) := by
  intro x l
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [hU.mem_nhds ht] with s hs
  exact hp s hs x l

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasFDerivAt_periodic_parameter_family
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) {U : Set Z} (hU : IsOpen U)
    (f : Z × E → F) (hf : ContDiffOn ℝ ∞ f {p | p.1 ∈ U})
    (hp : ∀ t ∈ U, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => f (t,x)))
    (T : Z → OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} F α)
    (S : Z → OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} (Z →L[ℝ] F) α)
    (hT : ∀ t ∈ U, ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (T t) x = f (t,x))
    (hS : ∀ t ∈ U, ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (S t) x = parameterFDerivative f (t,x))
    {a : Z} (ha : a ∈ U) : HasFDerivAt T (holderTranspose (S a)) a := by
  have hpD : ∀ t ∈ U, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => parameterFDerivative f (t,x)) :=
    fun t ht => parameterFDerivative_latticePeriodic e b hU hp ht
  have hcS := continuousOn_periodic_parameter_family e b hK hr hrp hbounded hα hα1 hU
    (parameterFDerivative f) (contDiffOn_parameterFDerivative hU hf) hpD S hS
  apply hasFDerivAt_holder_of_pointwise hU ha
    (holderTransposeCLM.continuous.continuousAt.comp (hcS.continuousAt (hU.mem_nhds ha)))
  intro t ht x
  have hdiff : DifferentiableAt ℝ f (t,(x : E)) :=
    ((hf (t,x) ht).contDiffAt ((hU.preimage continuous_fst).mem_nhds ht)).differentiableAt (by simp)
  have hd := hasFDerivAt_parameter_slice hdiff
  rw [← parameterFDerivative_eq hdiff,← hS t ht x] at hd
  have hd' : HasFDerivAt (fun s => OAI.Analysis.Normed.Function.Holder.HolderMap.value (T s) x) (OAI.Analysis.Normed.Function.Holder.HolderMap.value (S t) x) t := by
    apply hd.congr_of_eventuallyEq
    filter_upwards [hU.mem_nhds ht] with s hs
    exact hT s hs x
  convert hd' using 1
  ext z
  rfl

end OAI.Analysis.PDE.Schauder
end
end WrapFile0984

noncomputable section WrapFile1777
open Set
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

variable {n : ℕ} {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ} {α : ℝ} {I : Set ℝ}
  {Φ : ℝ × OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4} {B₀ f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ}
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance deformationZeroDualGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance deformationZeroDualSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance deformationZeroEndGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance deformationZeroEndSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance deformationZeroSecondGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance deformationZeroSecondSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance deformationZeroMapGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance deformationZeroMapSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem DeformationFields.background_zero_eq_field
    (C : DeformationFields r α I Φ B₀ f) (hI : 0 ∈ I) (hΦ : ∀ x, Φ (0,x) = x)
    (B : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) α)
    (hB : ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value B x = fderiv ℝ (fderiv ℝ B₀) x) :
    C.background 0 = B := by
  apply OAI.Analysis.Normed.Function.Holder.HolderMap.value_injective
  apply BoundedContinuousFunction.ext
  intro x
  rw [C.background_value 0 hI,hΦ]
  exact (hB x).symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem DeformationFields.jacobian_zero
    (C : DeformationFields r α I Φ B₀ f) (hI : 0 ∈ I) (hΦ : ∀ x, Φ (0,x) = x) :
    C.jacobian 0 = OAI.Analysis.Normed.Function.Holder.HolderMap.constant (ContinuousLinearMap.id ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := by
  apply OAI.Analysis.Normed.Function.Holder.HolderMap.value_injective
  apply BoundedContinuousFunction.ext
  intro x
  rw [C.jacobian_value 0 hI,OAI.Analysis.Normed.Function.Holder.HolderMap.value_constant,OAI.Analysis.PDE.Dirichlet.inverseJacobian_zero hΦ]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem DeformationFields.curvature_zero
    (C : DeformationFields r α I Φ B₀ f) (hI : 0 ∈ I) (hΦ : ∀ x, Φ (0,x) = x) :
    C.curvature 0 = OAI.Analysis.Normed.Function.Holder.HolderMap.constant 0 := by
  apply OAI.Analysis.Normed.Function.Holder.HolderMap.value_injective
  apply BoundedContinuousFunction.ext
  intro x
  rw [C.curvature_value 0 hI,OAI.Analysis.Normed.Function.Holder.HolderMap.value_constant,OAI.Analysis.PDE.Dirichlet.inverseHessian_zero hΦ]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem DeformationFields.mooreOperator_zero
    (C : DeformationFields r α I Φ B₀ f) (hI : 0 ∈ I) (hΦ : ∀ x, Φ (0,x) = x)
    (hα : 0 ≤ α)
    (D₁ : Z →L[ℝ] OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) α)
    (D₂ : Z →L[ℝ] OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) α) (v : Z) :
    C.mooreOperator hα D₁ D₂ (0,v) =
      OAI.Analysis.Normed.Function.Holder.mooreDetField hα n (OAI.Analysis.Normed.Function.Holder.HolderMap.map (OAI.Analysis.PDE.Dirichlet.secondJetToQuaternionCLM OAI.Analysis.Calculus.Quaternion.fourSlots)
        (C.background 0 + D₂ v)) - C.source 0 := by
  unfold DeformationFields.mooreOperator transformedBackgroundMooreField
  rw [C.jacobian_zero hI hΦ,C.curvature_zero hI hΦ,transformedHessianField_identity]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem DeformationFields.mooreOperator_zero_affine_general
    (C : DeformationFields r α I Φ B₀ f) (hI : 0 ∈ I) (hΦ : ∀ x, Φ (0,x) = x)
    (hα : 0 ≤ α)
    (D₁ : Z →L[ℝ] OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) α)
    (D₂ : Z →L[ℝ] OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) α) (v : Z) :
    C.mooreOperator hα D₁ D₂ (0,v) =
      OAI.Analysis.Normed.Function.Holder.mooreDetField hα n
        ((OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (OAI.Analysis.PDE.Dirichlet.secondJetToQuaternionCLM OAI.Analysis.Calculus.Quaternion.fourSlots)) (C.background 0) +
          ((OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (OAI.Analysis.PDE.Dirichlet.secondJetToQuaternionCLM OAI.Analysis.Calculus.Quaternion.fourSlots)).comp D₂) v) - C.source 0 := by
  rw [C.mooreOperator_zero hI hΦ hα D₁ D₂ v]
  congr 2
  exact (OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (OAI.Analysis.PDE.Dirichlet.secondJetToQuaternionCLM OAI.Analysis.Calculus.Quaternion.fourSlots)).map_add _ _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem DeformationFields.hasFDerivAt_zero_general
    (C : DeformationFields r α I Φ B₀ f) (hI : 0 ∈ I) (hΦ : ∀ x, Φ (0,x) = x)
    (hα : 0 ≤ α)
    (D₁ : Z →L[ℝ] OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) α)
    (D₂ : Z →L[ℝ] OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) α) (v : Z) :
    HasFDerivAt (fun w => C.mooreOperator hα D₁ D₂ (0,w))
      ((fderiv ℝ (OAI.Analysis.Normed.Function.Holder.mooreDetField hα n)
        ((OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (OAI.Analysis.PDE.Dirichlet.secondJetToQuaternionCLM OAI.Analysis.Calculus.Quaternion.fourSlots)) (C.background 0) +
          ((OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (OAI.Analysis.PDE.Dirichlet.secondJetToQuaternionCLM OAI.Analysis.Calculus.Quaternion.fourSlots)).comp D₂) v)).comp
        ((OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (OAI.Analysis.PDE.Dirichlet.secondJetToQuaternionCLM OAI.Analysis.Calculus.Quaternion.fourSlots)).comp D₂)) v := by
  have he : (fun w => C.mooreOperator hα D₁ D₂ (0,w)) =
      (fun w => OAI.Analysis.Normed.Function.Holder.mooreDetField hα n
        ((OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (OAI.Analysis.PDE.Dirichlet.secondJetToQuaternionCLM OAI.Analysis.Calculus.Quaternion.fourSlots)) (C.background 0) +
          ((OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (OAI.Analysis.PDE.Dirichlet.secondJetToQuaternionCLM OAI.Analysis.Calculus.Quaternion.fourSlots)).comp D₂) w) - C.source 0) :=
    funext (fun w => C.mooreOperator_zero_affine_general hI hΦ hα D₁ D₂ w)
  rw [he]
  exact hasFDerivAt_mooreDetField_affine hα _ _ (C.source 0) v

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem DeformationFields.mooreOperator_zero_of_field
    (C : DeformationFields r α I Φ B₀ f) (hI : 0 ∈ I) (hΦ : ∀ x, Φ (0,x) = x)
    (hα : 0 ≤ α)
    (D₁ : Z →L[ℝ] OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) α)
    (D₂ : Z →L[ℝ] OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) α) (v : Z)
    (B : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) α)
    (hbase : C.background 0 + D₂ v = B)
    (heq : ∀ x, OAI.OLinearAlgebra.Moore.mooreDet n (OAI.Analysis.Normed.Function.Holder.HolderMap.value
      (OAI.Analysis.Normed.Function.Holder.HolderMap.map (OAI.Analysis.PDE.Dirichlet.secondJetToQuaternionCLM OAI.Analysis.Calculus.Quaternion.fourSlots) B) x) = f x) :
    C.mooreOperator hα D₁ D₂ (0,v) = 0 := by
  rw [C.mooreOperator_zero hI hΦ hα D₁ D₂ v,hbase]
  apply OAI.Analysis.Normed.Function.Holder.HolderMap.value_injective
  apply BoundedContinuousFunction.ext
  intro x
  change OAI.Analysis.Normed.Function.Holder.HolderMap.value (OAI.Analysis.Normed.Function.Holder.mooreDetField hα n
    (OAI.Analysis.Normed.Function.Holder.HolderMap.map (OAI.Analysis.PDE.Dirichlet.secondJetToQuaternionCLM OAI.Analysis.Calculus.Quaternion.fourSlots) B)) x -
      OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.source 0) x = 0
  rw [OAI.Analysis.Normed.Function.Holder.value_mooreDetField,heq x,C.source_value 0 hI,hΦ,sub_self]

end OAI.Analysis.PDE.Schauder
end
end WrapFile1777

noncomputable section WrapFile1769
open Set Module
open scoped ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder

variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
structure PeriodicDeformationFields (r : E → ℝ) (α : ℝ) (I : Set ℝ)
    (Φ : ℝ × E → E) (B₀ f : E → ℝ) (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) where
  fields : DeformationFields r α I Φ B₀ f
  background_periodic : ∀ t ∈ I, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b
    (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.HolderMap.value (fields.background t)))
  jacobian_periodic : ∀ t ∈ I, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b
    (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.HolderMap.value (fields.jacobian t)))
  curvature_periodic : ∀ t ∈ I, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b
    (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.HolderMap.value (fields.curvature t)))
  source_periodic : ∀ t ∈ I, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b
    (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.HolderMap.value (fields.source t)))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def DeformationFields.toPeriodic
    {r : E → ℝ} {α : ℝ} {I : Set ℝ} {Φ : ℝ × E → E} {B₀ f : E → ℝ}
    (C : DeformationFields r α I Φ B₀ f)
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) (hr : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r)
    (hbij : ∀ t ∈ I, Function.Bijective (fun x => Φ (t,x)))
    (hper : ∀ t ∈ I, ∀ l : Submodule.span ℤ (Set.range b), ∀ x,
      Φ (t,x+e.symm ((l:P),0)) = Φ (t,x)+e.symm ((l:P),0))
    (hpB : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fderiv ℝ (fderiv ℝ B₀))) (hpf : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b f) :
    PeriodicDeformationFields r α I Φ B₀ f e b where
  fields := C
  background_periodic t ht := holder_periodic_of_actual e b hr (C.background t)
    (fun x => fderiv ℝ (fderiv ℝ B₀) (Φ (t,x)))
    (latticePeriodic_comp_equivariant e b hpB _ (hper t ht)) (C.background_value t ht)
  jacobian_periodic t ht := by
    apply holder_periodic_of_actual e b hr (C.jacobian t) (fun x => OAI.Analysis.PDE.Dirichlet.inverseJacobian Φ (t,x))
    · intro x l
      rw [OAI.Analysis.PDE.Dirichlet.lattice_translate_eq,add_comm (e.symm ((l:P),0)) x]
      exact OAI.Analysis.PDE.Dirichlet.inverseJacobian_periodic t (hbij t ht) _ (hper t ht l) x
    · exact C.jacobian_value t ht
  curvature_periodic t ht := by
    apply holder_periodic_of_actual e b hr (C.curvature t) (fun x => OAI.Analysis.PDE.Dirichlet.inverseHessian Φ (t,x))
    · intro x l
      rw [OAI.Analysis.PDE.Dirichlet.lattice_translate_eq,add_comm (e.symm ((l:P),0)) x]
      exact OAI.Analysis.PDE.Dirichlet.inverseHessian_periodic t (hbij t ht) _ (hper t ht l) x
    · exact C.curvature_value t ht
  source_periodic t ht := holder_periodic_of_actual e b hr (C.source t)
    (fun x => f (Φ (t,x))) (latticePeriodic_comp_equivariant e b hpf _ (hper t ht))
    (C.source_value t ht)

end OAI.Analysis.PDE.Schauder
end
end WrapFile1769

noncomputable section WrapFile0985
open Set Filter Module
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder

universe u
variable {Z : Type} {E P V : Type*} {F : Type u} {ι : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance smoothParameterFunctionGroup : NormedAddCommGroup (Z →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance smoothParameterFunctionSpace : NormedSpace ℝ (Z →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance smoothParameterHolderGroup {S : Set E} {a : ℝ} :
    NormedAddCommGroup (OAI.Analysis.Normed.Function.Holder.HolderMap S F a) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance smoothParameterHolderSpace {S : Set E} {a : ℝ} :
    NormedSpace ℝ (OAI.Analysis.Normed.Function.Holder.HolderMap S F a) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance smoothParameterTargetGroup {S : Set E} {a : ℝ} :
    NormedAddCommGroup (Z →L[ℝ] OAI.Analysis.Normed.Function.Holder.HolderMap S F a) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance smoothParameterTargetSpace {S : Set E} {a : ℝ} :
    NormedSpace ℝ (Z →L[ℝ] OAI.Analysis.Normed.Function.Holder.HolderMap S F a) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_periodic_parameter_family_nat
    (q : ℕ) (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) {U : Set Z} (hU : IsOpen U)
    (f : Z × E → F) (hf : ContDiffOn ℝ ∞ f {p | p.1 ∈ U})
    (hp : ∀ t ∈ U, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => f (t,x)))
    (T : Z → OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} F α)
    (hT : ∀ t ∈ U, ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (T t) x = f (t,x)) :
    ContDiffOn ℝ q T U := by
  induction q generalizing F with
  | zero =>
      exact contDiffOn_zero.mpr (continuousOn_periodic_parameter_family
        e b hK hr hrp hbounded hα hα1 hU f hf hp T hT)
  | succ q ih =>
      have hfD := contDiffOn_parameterFDerivative hU hf
      have hpD : ∀ t ∈ U, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => parameterFDerivative f (t,x)) :=
        fun t ht => parameterFDerivative_latticePeriodic e b hU hp ht
      obtain ⟨S,hS⟩ := exists_periodic_parameter_family e b hK hr hrp hbounded hα hα1
        (parameterFDerivative f) hfD hpD
      have hd t (ht : t ∈ U) : HasFDerivAt T (holderTranspose (S t)) t :=
        hasFDerivAt_periodic_parameter_family e b hK hr hrp hbounded hα hα1 hU
          f hf hp T S hT hS ht
      have hs := ih (parameterFDerivative f) hfD hpD S hS
      have hg : ContDiffOn ℝ q (fun t => holderTranspose (S t)) U :=
        by
          let L : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} (Z →L[ℝ] F) α →L[ℝ]
              (Z →L[ℝ] OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} F α) := holderTransposeCLM
          have hL : ContDiff ℝ q L := L.contDiff
          simpa only [Function.comp_def] using! hL.comp_contDiffOn hs
      rw [show (↑(q+1) : ℕ∞ω) = (q : ℕ∞ω)+1 by simp,
        contDiffOn_succ_iff_fderiv_of_isOpen hU]
      refine ⟨fun t ht => (hd t ht).differentiableAt.differentiableWithinAt,by simp,?_⟩
      exact hg.congr (fun t ht => (hd t ht).fderiv)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_periodic_parameter_family
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) {U : Set Z} (hU : IsOpen U)
    (f : Z × E → F) (hf : ContDiffOn ℝ ∞ f {p | p.1 ∈ U})
    (hp : ∀ t ∈ U, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => f (t,x)))
    (T : Z → OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} F α)
    (hT : ∀ t ∈ U, ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (T t) x = f (t,x)) :
    ContDiffOn ℝ ∞ T U := by
  rw [contDiffOn_infty]
  intro q
  exact contDiffOn_periodic_parameter_family_nat q e b hK hr hrp hbounded hα hα1 hU f hf hp T hT

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_smooth_periodic_parameter_family
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) {U : Set Z} (hU : IsOpen U)
    (f : Z × E → F) (hf : ContDiffOn ℝ ∞ f {p | p.1 ∈ U})
    (hp : ∀ t ∈ U, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => f (t,x))) :
    ∃ T : Z → OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} F α, ContDiffOn ℝ ∞ T U ∧
      ∀ t ∈ U, ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (T t) x = f (t,x) := by
  obtain ⟨T,hT⟩ := exists_periodic_parameter_family e b hK hr hrp hbounded hα hα1 f hf hp
  exact ⟨T,contDiffOn_periodic_parameter_family e b hK hr hrp hbounded hα hα1 hU f hf hp T hT,hT⟩

end OAI.Analysis.PDE.Schauder
end
end WrapFile0985

noncomputable section WrapFile1785
open Set Module
open scoped ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder

variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {r : E → ℝ} {α : ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
  {e : E ≃L[ℝ] P × V} {b : Basis ι ℝ P}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def physicalPushback (B₀ : E → ℝ) (Ψ : E → E)
    (v : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) (x : E) : ℝ :=
  B₀ x + OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value v.val) (Ψ x)

omit [ProperSpace E] [Fintype ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_physicalPushback_of_mapsTo {B₀ : E → ℝ} {Ψ : E → E}
    (hr : Continuous r) (hB : ContDiff ℝ 2 B₀) (hΨ : ContDiff ℝ 2 Ψ)
    (hmap : MapsTo Ψ {x | r x < 0} {x | r x < 0})
    (v : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) :
    ContDiffOn ℝ 2 (physicalPushback B₀ Ψ v) {x | r x < 0} :=
  hB.contDiffOn.add ((OAI.Analysis.Normed.Function.Holder.C2Holder.contDiffOn_value
    (isOpen_lt hr continuous_const) v.val).comp hΨ.contDiffOn hmap)

omit [ProperSpace E] [Fintype ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuousOn_physicalPushback_of_mapsTo {B₀ : E → ℝ} {Ψ : E → E}
    (hB : Continuous B₀) (hΨ : Continuous Ψ)
    (hmap : MapsTo Ψ {x | r x ≤ 0} {x | r x ≤ 0})
    (v : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) :
    ContinuousOn (physicalPushback B₀ Ψ v) {x | r x ≤ 0} :=
  hB.continuousOn.add ((OAI.Analysis.Normed.Function.Holder.continuousOn_boundedZeroExtension _).comp hΨ.continuousOn hmap)

omit [ProperSpace E] [Fintype ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalPushback_boundary_of_mapsTo {B₀ : E → ℝ} {Ψ : E → E}
    (hmap : MapsTo Ψ {x | r x = 0} {x | r x = 0})
    (v : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)
    {x : E} (hx : r x = 0) : physicalPushback B₀ Ψ v x = B₀ x := by
  have hΨx : r (Ψ x) = 0 := hmap hx
  unfold physicalPushback
  rw [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply (OAI.Analysis.Normed.Function.Holder.C2Holder.value v.val)
    (show Ψ x ∈ {x | r x ≤ 0} from hΨx.le)]
  have hz := v.property.1 (⟨Ψ x,hΨx.le⟩ : {x | r x ≤ 0})
    (show Ψ x ∉ {x | r x < 0} by simp only [Set.mem_ofPred_eq,hΨx,lt_self_iff_false,not_false_eq_true])
  rw [hz,add_zero]

omit [ProperSpace E] [Fintype ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_physicalPushback {B₀ : E → ℝ} {Ψ : E → E}
    (hr : Continuous r) (hB : ContDiff ℝ 2 B₀) (hΨ : ContDiff ℝ 2 Ψ)
    (hlevel : ∀ x, r (Ψ x) = r x)
    (v : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) :
    ContDiffOn ℝ 2 (physicalPushback B₀ Ψ v) {x | r x < 0} := by
  exact hB.contDiffOn.add ((OAI.Analysis.Normed.Function.Holder.C2Holder.contDiffOn_value
    (isOpen_lt hr continuous_const) v.val).comp hΨ.contDiffOn
      (fun x hx => by simpa only [Set.mem_ofPred_eq,hlevel x] using hx))

omit [ProperSpace E] [Fintype ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuousOn_physicalPushback {B₀ : E → ℝ} {Ψ : E → E}
    (hB : Continuous B₀) (hΨ : Continuous Ψ) (hlevel : ∀ x, r (Ψ x) = r x)
    (v : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) :
    ContinuousOn (physicalPushback B₀ Ψ v) {x | r x ≤ 0} := by
  exact hB.continuousOn.add ((OAI.Analysis.Normed.Function.Holder.continuousOn_boundedZeroExtension _).comp hΨ.continuousOn
    (fun x hx => by simpa only [Set.mem_ofPred_eq,hlevel x] using hx))

omit [ProperSpace E] [Fintype ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem latticePeriodic_physicalPushback {B₀ : E → ℝ} {Ψ : E → E}
    (hB : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b B₀)
    (hΨ : ∀ l : Submodule.span ℤ (Set.range b), ∀ x,
      Ψ (x+e.symm ((l:P),0)) = Ψ x+e.symm ((l:P),0))
    (v : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) :
    OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (physicalPushback B₀ Ψ v) :=
  hB.add (latticePeriodic_comp_equivariant e b v.property.2 Ψ hΨ)

omit [ProperSpace E] [Fintype ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalPushback_boundary {B₀ : E → ℝ} {Ψ : E → E}
    (hlevel : ∀ x, r (Ψ x) = r x)
    (v : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)
    {x : E} (hx : r x = 0) : physicalPushback B₀ Ψ v x = B₀ x := by
  have hΨx : r (Ψ x) = 0 := (hlevel x).trans hx
  unfold physicalPushback
  rw [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply (OAI.Analysis.Normed.Function.Holder.C2Holder.value v.val)
    (show Ψ x ∈ {x | r x ≤ 0} from hΨx.le)]
  have hz := v.property.1 (⟨Ψ x,hΨx.le⟩ : {x | r x ≤ 0})
    (show Ψ x ∉ {x | r x < 0} by simp only [Set.mem_ofPred_eq,hΨx,lt_self_iff_false,not_false_eq_true])
  rw [hz,add_zero]

omit [ProperSpace E] [Fintype ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalPushback_pullback {B₀ : E → ℝ} {Φ Ψ : E → E}
    (hinv : Function.LeftInverse Ψ Φ)
    (v : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)
    (x : {x | r x ≤ 0}) :
    physicalPushback B₀ Ψ v (Φ x) - B₀ (Φ x) = OAI.Analysis.Normed.Function.Holder.C2Holder.value v.val x := by
  simp only [physicalPushback,hinv x,OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply _ x.property,add_sub_cancel_left]

end OAI.Analysis.PDE.Schauder
end
end WrapFile1785

noncomputable section WrapFile0987
open Set Module
open scoped ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder

variable {Z : Type} {E P V ι : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
structure ParameterJetFields (r : E → ℝ) (α : ℝ) (U : Set Z)
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) where
  jacobian : Z → OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} (E →L[ℝ] E) α
  curvature : Z → OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} (E →L[ℝ] E →L[ℝ] E) α
  background : Z → OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} (E →L[ℝ] E →L[ℝ] ℝ) α
  source : Z → OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} ℝ α
  jacobian_smooth : ContDiffOn ℝ ∞ jacobian U
  curvature_smooth : ContDiffOn ℝ ∞ curvature U
  background_smooth : ContDiffOn ℝ ∞ background U
  source_smooth : ContDiffOn ℝ ∞ source U
  jacobian_periodic : ∀ z ∈ U, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.HolderMap.value (jacobian z)))
  curvature_periodic : ∀ z ∈ U, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.HolderMap.value (curvature z)))
  background_periodic : ∀ z ∈ U, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.HolderMap.value (background z)))
  source_periodic : ∀ z ∈ U, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.HolderMap.value (source z)))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_parameterJetFields
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) {U : Set Z} (hU : IsOpen U)
    (J : Z × E → E →L[ℝ] E) (T : Z × E → E →L[ℝ] E →L[ℝ] E)
    (B : Z × E → E →L[ℝ] E →L[ℝ] ℝ) (f : Z × E → ℝ)
    (hJ : ContDiffOn ℝ ∞ J {p | p.1 ∈ U}) (hT : ContDiffOn ℝ ∞ T {p | p.1 ∈ U})
    (hB : ContDiffOn ℝ ∞ B {p | p.1 ∈ U}) (hf : ContDiffOn ℝ ∞ f {p | p.1 ∈ U})
    (hpJ : ∀ z ∈ U, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => J (z,x)))
    (hpT : ∀ z ∈ U, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => T (z,x)))
    (hpB : ∀ z ∈ U, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => B (z,x)))
    (hpf : ∀ z ∈ U, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => f (z,x))) :
    ∃ C : ParameterJetFields r α U e b,
      (∀ z ∈ U, ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.jacobian z) x = J (z,x)) ∧
      (∀ z ∈ U, ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.curvature z) x = T (z,x)) ∧
      (∀ z ∈ U, ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.background z) x = B (z,x)) ∧
      (∀ z ∈ U, ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.source z) x = f (z,x)) := by
  obtain ⟨Jh,hJs,hJv⟩ := exists_smooth_periodic_parameter_family e b hK hr hrp hbounded hα hα1 hU J hJ hpJ
  obtain ⟨Th,hTs,hTv⟩ := exists_smooth_periodic_parameter_family e b hK hr hrp hbounded hα hα1 hU T hT hpT
  obtain ⟨Bh,hBs,hBv⟩ := exists_smooth_periodic_parameter_family e b hK hr hrp hbounded hα hα1 hU B hB hpB
  obtain ⟨fh,hfs,hfv⟩ := exists_smooth_periodic_parameter_family e b hK hr hrp hbounded hα hα1 hU f hf hpf
  refine ⟨⟨Jh,Th,Bh,fh,hJs,hTs,hBs,hfs,?_,?_,?_,?_⟩,hJv,hTv,hBv,hfv⟩
  · exact fun z hz => holder_periodic_of_actual e b hrp (Jh z) _ (hpJ z hz) (hJv z hz)
  · exact fun z hz => holder_periodic_of_actual e b hrp (Th z) _ (hpT z hz) (hTv z hz)
  · exact fun z hz => holder_periodic_of_actual e b hrp (Bh z) _ (hpB z hz) (hBv z hz)
  · exact fun z hz => holder_periodic_of_actual e b hrp (fh z) _ (hpf z hz) (hfv z hz)

end OAI.Analysis.PDE.Schauder
end
end WrapFile0987

noncomputable section WrapFile1778
open Set Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

variable {n : ℕ} {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ} {α : ℝ} {I : Set ℝ}
  {Φ : ℝ × OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4} {B₀ f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ}
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance deformationHessianDualGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance deformationHessianDualSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance deformationHessianEndGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance deformationHessianEndSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance deformationHessianSecondGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance deformationHessianSecondSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance deformationHessianMapGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance deformationHessianMapSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def DeformationFields.hessianField (C : DeformationFields r α I Φ B₀ f) (hα : 0 ≤ α)
    (D₁ : Z →L[ℝ] OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) α)
    (D₂ : Z →L[ℝ] OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) α)
    (p : ℝ × Z) : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} (Matrix (Fin n) (Fin n) (Quaternion ℝ)) α :=
  OAI.Analysis.Normed.Function.Holder.HolderMap.map (OAI.Analysis.PDE.Dirichlet.secondJetToQuaternionCLM OAI.Analysis.Calculus.Quaternion.fourSlots)
    (C.background p.1+transformedHessianField hα (C.jacobian p.1)
      (C.curvature p.1) (D₁ p.2) (D₂ p.2))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem DeformationFields.hessianField_zero_general
    (C : DeformationFields r α I Φ B₀ f) (h0 : 0 ∈ I) (hΦ : ∀ x, Φ (0,x) = x)
    (hα : 0 ≤ α)
    (D₁ : Z →L[ℝ] OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) α)
    (D₂ : Z →L[ℝ] OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) α) (v : Z) :
    C.hessianField hα D₁ D₂ (0,v) =
      OAI.Analysis.Normed.Function.Holder.HolderMap.map (OAI.Analysis.PDE.Dirichlet.secondJetToQuaternionCLM OAI.Analysis.Calculus.Quaternion.fourSlots) (C.background 0+D₂ v) := by
  unfold DeformationFields.hessianField
  rw [C.jacobian_zero h0 hΦ,C.curvature_zero h0 hΦ,transformedHessianField_identity]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem DeformationFields.contDiffOn_hessianField
    (C : DeformationFields r α I Φ B₀ f) (hα : 0 ≤ α)
    (D₁ : Z →L[ℝ] OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) α)
    (D₂ : Z →L[ℝ] OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) α) :
    ContDiffOn ℝ ∞ (C.hessianField hα D₁ D₂) {p | p.1 ∈ I} := by
  have hB₀ : ContDiffOn ℝ ∞ (fun p : ℝ × Z => C.background p.1) {p | p.1 ∈ I} :=
    C.background_smooth.comp contDiffOn_fst (fun p hp => hp)
  have hJ : ContDiffOn ℝ ∞ (fun p : ℝ × Z => C.jacobian p.1) {p | p.1 ∈ I} :=
    C.jacobian_smooth.comp contDiffOn_fst (fun p hp => hp)
  have hT : ContDiffOn ℝ ∞ (fun p : ℝ × Z => C.curvature p.1) {p | p.1 ∈ I} :=
    C.curvature_smooth.comp contDiffOn_fst (fun p hp => hp)
  have hp : ContDiffOn ℝ ∞ (fun p : ℝ × Z => D₁ p.2) {p | p.1 ∈ I} :=
    (D₁.contDiff.comp contDiff_snd).contDiffOn
  have hB : ContDiffOn ℝ ∞ (fun p : ℝ × Z => D₂ p.2) {p | p.1 ∈ I} :=
    (D₂.contDiff.comp contDiff_snd).contDiffOn
  let L : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) α →L[ℝ]
      OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} (Matrix (Fin n) (Fin n) (Quaternion ℝ)) α :=
    OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (OAI.Analysis.PDE.Dirichlet.secondJetToQuaternionCLM OAI.Analysis.Calculus.Quaternion.fourSlots)
  exact L.contDiff.comp_contDiffOn (hB₀.add (contDiffOn_transformedHessianField hα hJ hT hp hB))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem DeformationFields.hessianField_value
    (C : DeformationFields r α I Φ B₀ f) (hα : 0 ≤ α)
    (D₁ : Z →L[ℝ] OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) α)
    (D₂ : Z →L[ℝ] OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) α)
    {t : ℝ} (ht : t ∈ I) (v : Z) (u : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ) (x : {x | r x ≤ 0})
    (hbij : Function.Bijective (fun y => Φ (t,y)))
    (hB₀ : ContDiffAt ℝ 2 B₀ (Φ (t,x))) (hu : ContDiffAt ℝ 2 u x)
    (hi : ContDiffAt ℝ 2 (OAI.Analysis.PDE.Dirichlet.inverseFamily Φ t) (Φ (t,x)))
    (hD₁ : OAI.Analysis.Normed.Function.Holder.HolderMap.value (D₁ v) x = fderiv ℝ u x)
    (hD₂ : OAI.Analysis.Normed.Function.Holder.HolderMap.value (D₂ v) x = fderiv ℝ (fderiv ℝ u) x) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.hessianField hα D₁ D₂ (t,v)) x =
      OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y => B₀ y+u (OAI.Analysis.PDE.Dirichlet.inverseFamily Φ t y)) (Φ (t,x)) := by
  have hinv : OAI.Analysis.PDE.Dirichlet.inverseFamily Φ t (Φ (t,x)) = x := Function.leftInverse_invFun hbij.injective x
  have hu' : ContDiffAt ℝ 2 u (OAI.Analysis.PDE.Dirichlet.inverseFamily Φ t (Φ (t,x))) := by simpa only [hinv] using hu
  have hadd : fderiv ℝ (fderiv ℝ (fun y => B₀ y+u (OAI.Analysis.PDE.Dirichlet.inverseFamily Φ t y))) (Φ (t,x)) =
      fderiv ℝ (fderiv ℝ B₀) (Φ (t,x)) +
        fderiv ℝ (fderiv ℝ (fun y => u (OAI.Analysis.PDE.Dirichlet.inverseFamily Φ t y))) (Φ (t,x)) := by
    simpa only [Function.comp_def] using! second_fderiv_add_at hB₀ (hu'.comp _ hi)
  change OAI.Analysis.Calculus.Quaternion.hessianMap OAI.Analysis.Calculus.Quaternion.fourSlots (fun i j =>
    (OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.background t) x +
      OAI.Analysis.Normed.Function.Holder.HolderMap.value (transformedHessianField hα (C.jacobian t)
        (C.curvature t) (D₁ v) (D₂ v)) x) (OAI.Analysis.PDE.Dirichlet.coordinateVector i) (OAI.Analysis.PDE.Dirichlet.coordinateVector j)) = _
  unfold OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.PDE.Dirichlet.realHessian
  congr 1
  funext i j
  rw [hadd]
  simp only [add_apply,value_transformedHessianField,
    C.background_value t ht x,C.jacobian_value t ht x,C.curvature_value t ht x,hD₁,hD₂,
    OAI.Analysis.PDE.Dirichlet.inverseJacobian,OAI.Analysis.PDE.Dirichlet.inverseHessian]
  congr 1
  simpa only [hinv] using! (OAI.Analysis.PDE.Elliptic.second_fderiv_comp hu' hi
    (OAI.Analysis.PDE.Dirichlet.coordinateVector i) (OAI.Analysis.PDE.Dirichlet.coordinateVector j)).symm

end OAI.Analysis.PDE.Schauder
end
end WrapFile1778

noncomputable section WrapFile1787
open Set Module
open scoped ContDiff ComplexOrder Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalPushback_identified
    (hn : 1 ≤ n) (e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K) {r B₀ ψ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ}
    (hr : ContDiff ℝ 2 r) (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hrpos : ∀ x, r x < 0 → (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hB : ContDiff ℝ 2 B₀) (hBp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b B₀)
    (hψ : ContDiffOn ℝ 2 ψ {x | r x < 0}) (hψc : ContinuousOn ψ {x | r x ≤ 0})
    (hψp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b ψ)
    (hψpos : ∀ x, r x < 0 → (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef)
    (hψbd : ∀ x, r x = 0 → ψ x = B₀ x)
    {Φ Ψ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4}
    (hΨ : ContDiff ℝ 2 Ψ) (hleft : Function.LeftInverse Ψ Φ)
    (hΦlevel : ∀ x, r (Φ x) = r x) (hΨlevel : ∀ x, r (Ψ x) = r x)
    (hΨp : ∀ l : Submodule.span ℤ (Set.range b), ∀ x,
      Ψ (x+e.symm ((l:P),0)) = Ψ x+e.symm ((l:P),0))
    {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (v : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)
    (hvpos : ∀ x, r x < 0 →
      (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (physicalPushback B₀ Ψ v) x)).PosDef)
    (hvdet : ∀ x, r x < 0 → OAI.OLinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (physicalPushback B₀ Ψ v) x) =
      OAI.OLinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)) :
    ∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.value v.val x = ψ (Φ x)-B₀ (Φ x) := by
  have heq := OAI.Analysis.PDE.Dirichlet.quaternionic_dirichlet_uniqueness_continuous_lattice hn e b hK
    (contDiffOn_physicalPushback hr.continuous hB hΨ hΨlevel v) hψ hr
    (continuousOn_physicalPushback hB.continuous hΨ.continuous hΨlevel v) hψc hbounded
    hrp (latticePeriodic_physicalPushback hBp hΨp v) hψp hrpos hvpos hψpos hvdet
    (fun x hx => (physicalPushback_boundary hΨlevel v hx).trans (hψbd x hx).symm)
  intro x
  rw [← physicalPushback_pullback hleft v x,heq (Φ x)]
  simpa only [Set.mem_ofPred_eq,hΦlevel] using x.property

end OAI.Analysis.PDE.Schauder
end
end WrapFile1787
