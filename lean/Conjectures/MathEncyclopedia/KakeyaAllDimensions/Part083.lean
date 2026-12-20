import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part069
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part072
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part073
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part074
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part075
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part076

noncomputable section WrapFile0714
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter MeasureTheory OAI.Analysis.PDE.Green
open scoped Topology

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem real_operator_second_green_lattice_localized
    {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} (c : ι ≃ Fin (m + 1))
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    (K : ι → ι → EuclideanSpace ℝ ι → ℝ) {r u v : EuclideanSpace ℝ ι → ℝ}
    (hK : ∀ i j, ContDiff ℝ 1 (K i j))
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (hr : ContDiff ℝ 2 r)
    (hKs : ∀ i j x, K i j x = K j i x)
    (hdiv : ∀ x j, ∑ i, fderiv ℝ (K i j) x (EuclideanSpace.single i 1) = 0)
    (hreg : ∀ x ∈ euclideanLatticeCell c L a b, r x = 0 →
      fderiv ℝ r x ≠ 0 ∨ v =ᶠ[𝓝 x] (fun _ => 0))
    (hzero : ∀ x, r x = 0 → ∑ i, fderiv ℝ r x (EuclideanSpace.single i 1) *
      OAI.Analysis.PDE.Green.secondGreenFlux (fun i => EuclideanSpace.single i 1) K u v i x = 0)
    (hface : CompatibleLatticeFaces c L a b r
      (OAI.Analysis.PDE.Green.secondGreenFlux (fun i => EuclideanSpace.single i 1) K u v)) :
    (∫ x in (euclideanLatticeCell c L a b) ∩ {x | r x < 0}, u x *
      (∑ i, ∑ j, K i j x * fderiv ℝ (fderiv ℝ v) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))) =
    ∫ x in (euclideanLatticeCell c L a b) ∩ {x | r x < 0}, v x *
      (∑ i, ∑ j, K i j x * fderiv ℝ (fderiv ℝ u) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := by
  let d : ι → EuclideanSpace ℝ ι := fun i => EuclideanSpace.single i 1
  have hb := (isBounded_euclideanLatticeCell c L a b).subset
    (inter_subset_left : ((euclideanLatticeCell c L a b) ∩ {x | r x < 0}) ⊆ _)
  have hvF := OAI.Analysis.PDE.Green.contDiff_realFlux d K hK hv
  have huF := OAI.Analysis.PDE.Green.contDiff_realFlux d K hK hu
  have hvi : IntegrableOn (fun x => u x * ∑ i, fderiv ℝ (OAI.Analysis.PDE.Green.realFlux d K v i) x (d i))
      ((euclideanLatticeCell c L a b) ∩ {x | r x < 0}) :=
    OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hb (hu.continuous.mul
      (continuous_finsetSum _ (fun i _ => OAI.Analysis.PDE.Green.continuous_directional (hvF i) (d i))))
  have hui : IntegrableOn (fun x => v x * ∑ i, fderiv ℝ (OAI.Analysis.PDE.Green.realFlux d K u i) x (d i))
      ((euclideanLatticeCell c L a b) ∩ {x | r x < 0}) :=
    OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hb (hv.continuous.mul
      (continuous_finsetSum _ (fun i _ => OAI.Analysis.PDE.Green.continuous_directional (huF i) (d i))))
  have hreg' : ∀ x ∈ euclideanLatticeCell c L a b, r x = 0 →
      fderiv ℝ r x ≠ 0 ∨ ∀ᶠ y in 𝓝 x, ∀ i, OAI.Analysis.PDE.Green.secondGreenFlux d K u v i y = 0 := by
    intro x hx hrx
    rcases hreg x hx hrx with h | h
    · exact Or.inl h
    · exact Or.inr (OAI.Analysis.PDE.Green.secondGreenFlux_eventually_zero d K u v x h)
  have he := integral_divergence_euclidean_lattice_localized c L a b hab
    (OAI.Analysis.PDE.Green.secondGreenFlux d K u v) (OAI.Analysis.PDE.Green.contDiff_secondGreenFlux d K hK hu hv) hr hreg' hzero hface
  change (∫ x in (euclideanLatticeCell c L a b) ∩ {x | r x < 0},
    ∑ i, fderiv ℝ (OAI.Analysis.PDE.Green.secondGreenFlux d K u v i) x (d i)) = 0 at he
  simp_rw [OAI.Analysis.PDE.Green.secondGreenFlux_divergence d K hK hu hv hKs] at he
  rw [integral_sub hvi hui] at he
  have heq := sub_eq_zero.mp he
  simpa only [OAI.Analysis.PDE.Green.realFlux_divergence d K hK hv hdiv,
    OAI.Analysis.PDE.Green.realFlux_divergence d K hK hu hdiv] using heq

end OAI.Analysis.PDE.Concentration
end
end WrapFile0714

noncomputable section WrapFile0715
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter Matrix MeasureTheory OAI.Analysis.PDE.Green OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.OLinearAlgebra.Moore
open scoped Topology Matrix.Norms.Elementwise MatrixOrder ComplexOrder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternion_current_second_green_lattice_localized {n s m : ℕ} (e : Fin s → Quaternion ℝ)
    (c : (Fin n × Fin s) ≃ Fin (m + 1)) (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    (hA : ContDiff ℝ 1 A) (hAh : ∀ x, (A x).IsHermitian)
    (hdiv : ∀ x j, OAI.Analysis.Calculus.Quaternion.strongDivergence e (fun p => fderiv ℝ A x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) j = 0)
    {r u v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (hr : ContDiff ℝ 2 r)
    (hreg : ∀ x ∈ euclideanLatticeCell c L a b, r x = 0 →
      fderiv ℝ r x ≠ 0 ∨ v =ᶠ[𝓝 x] (fun _ => 0))
    (hzero : ∀ x, r x = 0 → ∑ p, fderiv ℝ r x (OAI.Analysis.PDE.Dirichlet.coordinateVector p) *
      OAI.Analysis.PDE.Green.secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector (fun p q y => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A y) p q) u v p x = 0)
    (hface : CompatibleLatticeFaces c L a b r (OAI.Analysis.PDE.Green.secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q) u v)) :
    (∫ x in (euclideanLatticeCell c L a b) ∩ {x | r x < 0},
      u x * OAI.OLinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e v x)) =
    ∫ x in (euclideanLatticeCell c L a b) ∩ {x | r x < 0},
      v x * OAI.OLinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x) := by
  have hK (p q : Fin n × Fin s) : ContDiff ℝ 1 (fun x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q) :=
    (OAI.Analysis.PDE.Green.realCoefficientCLM e p q).contDiff.comp hA
  have hKs (p q : Fin n × Fin s) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
      OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q = OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) q p :=
    (congrFun (congrFun (OAI.Analysis.Calculus.Quaternion.realCoefficients_isSymm e (A x) (hAh x)) p) q).symm
  have hd (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) (q : Fin n × Fin s) :
      (∑ p, fderiv ℝ (fun y => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A y) p q) x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) = 0 := by
    simp_rw [OAI.Analysis.PDE.Green.fderiv_realCoefficient e _ _ (hA.differentiable (by norm_num) x)]
    exact OAI.Analysis.Calculus.Quaternion.realCoefficients_divergence_zero e _ (hdiv x) q
  have h := real_operator_second_green_lattice_localized c L a b hab
    (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q) hK hu hv hr hKs hd hreg hzero hface
  have hform (f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ) (hf : ContDiff ℝ 2 f) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
      OAI.OLinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e f x) =
      ∑ p, ∑ q, OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q * OAI.Analysis.PDE.Dirichlet.realHessian f x p q :=
    OAI.Analysis.PDE.Green.realTrace_hessianMap (A x) e (OAI.Analysis.PDE.Dirichlet.realHessian f x) (OAI.Analysis.PDE.Dirichlet.realHessian_isSymm hf.contDiffAt)
  simpa only [hform u hu, hform v hv, OAI.Analysis.PDE.Dirichlet.realHessian, OAI.Analysis.PDE.Dirichlet.coordinateVector] using h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem moore_cofactor_second_green_lattice_localized {n s m : ℕ} (e : Fin s → Quaternion ℝ)
    (c : (Fin n × Fin s) ≃ Fin (m + 1)) (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    {ψ r u v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hψ : ContDiff ℝ 3 ψ)
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (hr : ContDiff ℝ 2 r)
    (hreg : ∀ x ∈ euclideanLatticeCell c L a b, r x = 0 →
      fderiv ℝ r x ≠ 0 ∨ v =ᶠ[𝓝 x] (fun _ => 0))
    (hzero : ∀ x, r x = 0 → ∑ p, fderiv ℝ r x (OAI.Analysis.PDE.Dirichlet.coordinateVector p) *
      OAI.Analysis.PDE.Green.secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
        (fun p q y => OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.OLinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ y)) p q) u v p x = 0)
    (hface : CompatibleLatticeFaces c L a b r (OAI.Analysis.PDE.Green.secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.OLinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)) p q) u v)) :
    (∫ x in (euclideanLatticeCell c L a b) ∩ {x | r x < 0}, u x *
      OAI.OLinearAlgebra.Moore.mooreDifferential n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e v x)) =
    ∫ x in (euclideanLatticeCell c L a b) ∩ {x | r x < 0}, v x *
      OAI.OLinearAlgebra.Moore.mooreDifferential n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x) := by
  have hA : ContDiff ℝ 1 (fun x => OAI.OLinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)) :=
    (OAI.OLinearAlgebra.Moore.contDiff_mooreCofactor n 1).comp (OAI.Analysis.PDE.Green.contDiff_quaternionHessian_one e hψ)
  have h := quaternion_current_second_green_lattice_localized e c L a b hab hA
    (fun _ => OAI.OLinearAlgebra.Moore.mooreCofactor_isHermitian n _)
    (fun x j => OAI.Analysis.Calculus.Quaternion.mooreCofactor_quaternionHessian_divergence e hψ.contDiffAt j)
    hu hv hr hreg hzero hface
  simpa only [OAI.OLinearAlgebra.Moore.mooreCofactor_pairing n _ _ (OAI.Analysis.PDE.Dirichlet.quaternionHessian_isHermitian e hv.contDiffAt),
    OAI.OLinearAlgebra.Moore.mooreCofactor_pairing n _ _ (OAI.Analysis.PDE.Dirichlet.quaternionHessian_isHermitian e hu.contDiffAt)] using h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem pencil_second_green_lattice_localized {n s m : ℕ} (e : Fin s → Quaternion ℝ)
    (c : (Fin n × Fin s) ≃ Fin (m + 1)) (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    {r u B v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hr : ContDiff ℝ 2 r)
    (hu : ContDiff ℝ 3 u) (hB : ContDiff ℝ 3 B) (hv : ContDiff ℝ 2 v) (t : ℝ)
    (hreg : ∀ x ∈ euclideanLatticeCell c L a b, r x = 0 →
      fderiv ℝ r x ≠ 0 ∨ v =ᶠ[𝓝 x] (fun _ => 0))
    (hboundary : ∀ x, r x = 0 →
      ((∀ᶠ y in 𝓝 x, r y = 0 → u y = 0) ∧
        ∃ w : Fin n → Quaternion ℝ, w ≠ 0 ∧ OAI.Analysis.PDE.Dirichlet.quaternionHessian e r x *ᵥ w = 0 ∧
          OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x *ᵥ w = 0 ∧ star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x) ⬝ᵥ w = 0) ∨
      v =ᶠ[𝓝 x] (fun _ => 0))
    (hface : CompatibleLatticeFaces c L a b r (OAI.Analysis.PDE.Green.secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.OLinearAlgebra.Moore.mooreCofactor n
        (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x)) p q) u v)) :
    (∫ x in (euclideanLatticeCell c L a b) ∩ {x | r x < 0}, u x *
      OAI.OLinearAlgebra.Moore.mooreDifferential n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x)
        (OAI.Analysis.PDE.Dirichlet.quaternionHessian e v x)) =
    ∫ x in (euclideanLatticeCell c L a b) ∩ {x | r x < 0}, v x *
      OAI.OLinearAlgebra.Moore.mooreDifferential n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x)
        (OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x) := by
  apply moore_cofactor_second_green_lattice_localized e c L a b hab
    (hB.add (contDiff_const.mul hu)) (hu.of_le (by norm_num)) hv hr hreg _ hface
  intro x hx
  rcases hboundary x hx with ⟨hz, hc⟩ | hz
  · apply OAI.Analysis.PDE.Green.secondGreenFlux_tangent_local OAI.Analysis.PDE.Dirichlet.coordinateVector _ hr (hu.of_le (by norm_num)) x hx hz
    rw [OAI.Analysis.PDE.Green.realCoefficients_quadratic]
    exact OAI.Analysis.PDE.Green.boundary_pencil_normal_cofactor_zero_local e hr (hu.of_le (by norm_num))
      (hB.of_le (by norm_num)) t x hx hz hc
  · have hf := (OAI.Analysis.PDE.Green.secondGreenFlux_eventually_zero OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.OLinearAlgebra.Moore.mooreCofactor n
        (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x)) p q) u v x hz).self_of_nhds
    simp only [hf, mul_zero, Finset.sum_const_zero]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem determinant_pencil_variation_lattice_localized {n s m : ℕ}
    (e : Fin s → Quaternion ℝ) (c : (Fin n × Fin s) ≃ Fin (m + 1))
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    {r u B v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hr : ContDiff ℝ 2 r)
    (hu : ContDiff ℝ 3 u) (hB : ContDiff ℝ 3 B) (hv : ContDiff ℝ 3 v)
    (hreg : ∀ x ∈ euclideanLatticeCell c L a b, r x = 0 →
      fderiv ℝ r x ≠ 0 ∨ v =ᶠ[𝓝 x] (fun _ => 0))
    (hboundary : ∀ x, r x = 0 →
      ((∀ᶠ y in 𝓝 x, r y = 0 → u y = 0) ∧
        ∃ w : Fin n → Quaternion ℝ, w ≠ 0 ∧ OAI.Analysis.PDE.Dirichlet.quaternionHessian e r x *ᵥ w = 0 ∧
          OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x *ᵥ w = 0 ∧ star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x) ⬝ᵥ w = 0) ∨
      v =ᶠ[𝓝 x] (fun _ => 0))
    (hface : ∀ t : ℝ, CompatibleLatticeFaces c L a b r (OAI.Analysis.PDE.Green.secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.OLinearAlgebra.Moore.mooreCofactor n
        (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x)) p q) u v)) :
    (∫ x in (euclideanLatticeCell c L a b) ∩ {x | r x < 0},
      ∫ t in (0 : ℝ)..1, u x * OAI.OLinearAlgebra.Moore.mooreDifferential n
        (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e v x)) =
    ∫ x in (euclideanLatticeCell c L a b) ∩ {x | r x < 0}, v x *
      (OAI.OLinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x) -
        OAI.OLinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x)) := by
  have hb := (isBounded_euclideanLatticeCell c L a b).subset
    (inter_subset_left : ((euclideanLatticeCell c L a b) ∩ {x | r x < 0}) ⊆ _)
  have hgreen (t : ℝ) := pencil_second_green_lattice_localized e c L a b hab hr hu hB
    (hv.of_le (by norm_num)) t hreg hboundary (hface t)
  simp_rw [OAI.Analysis.PDE.Green.quaternionHessian_add_mul e (hB.of_le (by norm_num))
    (hu.of_le (by norm_num))] at hgreen ⊢
  have he := OAI.Analysis.PDE.Green.integrate_pencil_green hb hu.continuous hv.continuous
    (OAI.Analysis.PDE.Energy.continuous_quaternionHessian_three e hB)
    (OAI.Analysis.PDE.Energy.continuous_quaternionHessian_three e hu)
    (OAI.Analysis.PDE.Energy.continuous_quaternionHessian_three e hv) hgreen
  simpa only [OAI.Analysis.PDE.Energy.hessian_sum e (hB.of_le (by norm_num))
    (hu.of_le (by norm_num))] using he

end OAI.Analysis.PDE.Concentration
end
end WrapFile0715

noncomputable section WrapFile0716
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter Matrix MeasureTheory OAI.Analysis.PDE.Green OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.OLinearAlgebra.Moore
open scoped Topology Matrix.Norms.Elementwise MatrixOrder ComplexOrder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem determinant_energy_weak_time_laplacian_lattice_localized {n s m : ℕ}
    (e : Fin s → Quaternion ℝ)
    (he : ∀ α β, (e α * star (e β)).re = if α = β then 1 else 0)
    (c : (Fin (n + 1) × Fin s) ≃ Fin (m + 1))
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    {r u B : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ} {η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s → ℝ}
    (hr : ContDiff ℝ 2 r) (hu : ContDiff ℝ 3 u) (hB : ContDiff ℝ 3 B)
    (hη : ContDiff ℝ 3 η)
    (hreg : ∀ x ∈ euclideanLatticeCell c L a b, r x = 0 →
      fderiv ℝ r x ≠ 0 ∨ (fun y => η (OAI.Analysis.PDE.Green.timeProjection n s y)) =ᶠ[𝓝 x] (fun _ => 0))
    (hboundary : ∀ x, r x = 0 →
      ((∀ᶠ y in 𝓝 x, r y = 0 → u y = 0) ∧
        ∃ w : Fin (n + 1) → Quaternion ℝ, w ≠ 0 ∧ OAI.Analysis.PDE.Dirichlet.quaternionHessian e r x *ᵥ w = 0 ∧
          OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x *ᵥ w = 0 ∧ star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x) ⬝ᵥ w = 0) ∨
      (fun y => η (OAI.Analysis.PDE.Green.timeProjection n s y)) =ᶠ[𝓝 x] (fun _ => 0))
    (hspatial : ∀ x ∈ (euclideanLatticeCell c L a b) ∩ {x | r x < 0},
      Laplacian.laplacian η (OAI.Analysis.PDE.Green.timeProjection n s x) ≠ 0 → ∀ t ∈ Icc (0 : ℝ) 1,
      (OAI.OLinearAlgebra.Moore.complexify ((OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x).submatrix
        Fin.succ Fin.succ)).PosSemidef)
    (hface : ∀ t : ℝ, CompatibleLatticeFaces c L a b r (OAI.Analysis.PDE.Green.secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.OLinearAlgebra.Moore.mooreCofactor (n + 1)
        (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x)) p q) u
      (fun x => η (OAI.Analysis.PDE.Green.timeProjection n s x)))) :
    (∫ x in (euclideanLatticeCell c L a b) ∩ {x | r x < 0},
      Laplacian.laplacian η (OAI.Analysis.PDE.Green.timeProjection n s x) * OAI.Analysis.PDE.Green.spatialPencilEnergyDensity e B u x) =
    ∫ x in (euclideanLatticeCell c L a b) ∩ {x | r x < 0},
      η (OAI.Analysis.PDE.Green.timeProjection n s x) *
      (OAI.OLinearAlgebra.Moore.mooreDet (n + 1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x) -
        OAI.OLinearAlgebra.Moore.mooreDet (n + 1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x)) := by
  have htest : ContDiff ℝ 3 (fun y => η (OAI.Analysis.PDE.Green.timeProjection n s y)) :=
    hη.comp (OAI.Analysis.PDE.Green.timeProjection n s).contDiff
  have hv := determinant_pencil_variation_lattice_localized e c L a b hab hr hu hB htest
    hreg hboundary hface
  rw [← hv]
  apply setIntegral_congr_fun ((measurableSet_euclideanLatticeCell c L a b).inter
    (isOpen_lt hr.continuous continuous_const).measurableSet)
  intro x hx
  dsimp only
  unfold OAI.Analysis.PDE.Green.spatialPencilEnergyDensity
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Icc (0 : ℝ) 1 := by
    simpa [uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] using ht
  have hp : ContDiff ℝ 2 (fun y => B y + t * u y) :=
    (hB.of_le (by norm_num)).add (contDiff_const.mul (hu.of_le (by norm_num)))
  dsimp only
  by_cases hΔ : Laplacian.laplacian η (OAI.Analysis.PDE.Green.timeProjection n s x) = 0
  · rw [OAI.Analysis.PDE.Green.quaternionHessian_time_only e he (hη.of_le (by norm_num)), hΔ, zero_smul,
      OAI.Analysis.PDE.Green.mooreDifferential_zero_direction]
    ring
  · rw [OAI.Analysis.PDE.Green.mooreDifferential_time_test e he (hη.of_le (by norm_num)) _
      (OAI.Analysis.PDE.Dirichlet.quaternionHessian_isHermitian e hp.contDiffAt) (hspatial x hx hΔ t ht')]
    ring

end OAI.Analysis.PDE.Concentration
end
end WrapFile0716

noncomputable section WrapFile1679
open Set Metric
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_chart_schauder_return_bound
    (G P : E → E) (hG : ContDiff ℝ 3 G) (hP : ContDiff ℝ 3 P)
    {D S T : Set E} (hDc : IsCompact D) (hDv : Convex ℝ D) (hSv : Convex ℝ S)
    (hTD : T ⊆ D) (hPS : MapsTo P T S)
    (hinv : ∀ x ∈ T, ∀ᶠ y in 𝓝 x, G (P y) = y)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : E → ℝ, ContDiff ℝ 2 u → ∀ M : ℝ, 0 ≤ M →
      SchauderJetBoundsOn (fun z ↦ u (G z)) S α M → SchauderJetBoundsOn u T α (C*M) := by
  obtain ⟨C,hC,hcomp⟩ := exists_schauder_composition_bound P hP hDc hDv hSv hTD hPS hα hα1
  refine ⟨C,hC,?_⟩
  intro u hu M hM hb
  have hw : ContDiff ℝ 2 (fun z ↦ u (G z)) := hu.comp (hG.of_le (by norm_num))
  have hbound := hcomp (fun z ↦ u (G z)) hw M hM hb
  apply hbound.congr_germ
  intro x hx
  filter_upwards [hinv x hx] with y hy
  exact congrArg u hy

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_chart_schauder_return_bound_of_open
    (G P : E → E) (hG : ContDiff ℝ 3 G) (hP : ContDiff ℝ 3 P)
    {D S T V : Set E} (hDc : IsCompact D) (hDv : Convex ℝ D) (hSv : Convex ℝ S)
    (hTD : T ⊆ D) (hPS : MapsTo P T S) (hV : IsOpen V) (hTV : T ⊆ V)
    (hinv : ∀ x ∈ V, G (P x) = x)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : E → ℝ, ContDiff ℝ 2 u → ∀ M : ℝ, 0 ≤ M →
      SchauderJetBoundsOn (fun z ↦ u (G z)) S α M → SchauderJetBoundsOn u T α (C*M) := by
  apply exists_chart_schauder_return_bound G P hG hP hDc hDv hSv hTD hPS _ hα hα1
  intro x hx
  filter_upwards [hV.mem_nhds (hTV hx)] with y hy
  exact hinv y hy

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_closedBall_chart_schauder_return_bound
    (G P : E → E) (hG : ContDiff ℝ 3 G) (hP : ContDiff ℝ 3 P)
    (a : E) (R : ℝ) {K S V : Set E} (hSv : Convex ℝ S)
    (hPS : MapsTo P (closedBall a R ∩ K) S) (hV : IsOpen V)
    (hTV : closedBall a R ∩ K ⊆ V) (hinv : ∀ x ∈ V, G (P x) = x)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : E → ℝ, ContDiff ℝ 2 u → ∀ M : ℝ, 0 ≤ M →
      (∀ z ∈ S, |u (G z)| ≤ M) →
      (∀ z ∈ S, ‖fderiv ℝ (fun y ↦ u (G y)) z‖ ≤ M) →
      (∀ z ∈ S, ‖fderiv ℝ (fderiv ℝ (fun y ↦ u (G y))) z‖ ≤ M) →
      (∀ x ∈ S, ∀ y ∈ S,
        ‖fderiv ℝ (fderiv ℝ (fun z ↦ u (G z))) x-
          fderiv ℝ (fderiv ℝ (fun z ↦ u (G z))) y‖ ≤ M*‖x-y‖^α) →
      (∀ x ∈ closedBall a R ∩ K, |u x| ≤ C*M) ∧
      (∀ x ∈ closedBall a R ∩ K, ‖fderiv ℝ u x‖ ≤ C*M) ∧
      (∀ x ∈ closedBall a R ∩ K, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ C*M) ∧
      (∀ x ∈ closedBall a R ∩ K, ∀ y ∈ closedBall a R ∩ K,
        ‖fderiv ℝ (fderiv ℝ u) x-fderiv ℝ (fderiv ℝ u) y‖ ≤ C*M*‖x-y‖^α) := by
  obtain ⟨C,hC,hreturn⟩ := exists_chart_schauder_return_bound_of_open G P hG hP
    (isCompact_closedBall a R) (convex_closedBall a R) hSv
    (fun _ (hx : _ ∈ closedBall a R ∩ K) ↦ hx.1)
    hPS hV hTV hinv hα hα1
  refine ⟨C,hC,?_⟩
  intro u hu M hM h0 h1 h2 hH
  have hh := hreturn u hu M hM ⟨h0,h1,h2,hH⟩
  exact ⟨hh.value,hh.first,hh.second,hh.second_holder⟩

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1679

noncomputable section WrapFile1747
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Inst_linearizedFirstGroup
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
scoped instance linearizedFirstGroup (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (V →L[ℝ] ℝ) := inferInstance
end Inst_linearizedFirstGroup
open scoped Inst_linearizedFirstGroup
namespace Inst_linearizedFirstSpace
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
scoped instance linearizedFirstSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (V →L[ℝ] ℝ) := inferInstance
end Inst_linearizedFirstSpace
open scoped Inst_linearizedFirstSpace
namespace Inst_linearizedSecondGroup
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
scoped instance linearizedSecondGroup (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (V →L[ℝ] V →L[ℝ] ℝ) := inferInstance
end Inst_linearizedSecondGroup
open scoped Inst_linearizedSecondGroup
namespace Inst_linearizedSecondSpace
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
scoped instance linearizedSecondSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (V →L[ℝ] V →L[ℝ] ℝ) := inferInstance
end Inst_linearizedSecondSpace
open scoped Inst_linearizedSecondSpace
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance linearizedThirdGroup (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (V →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance linearizedThirdSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (V →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
abbrev NonlinearJet (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  (E × (E →L[ℝ] ℝ)) × (E →L[ℝ] E →L[ℝ] ℝ)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def nonlinearTwoJet (f : E → ℝ) (x : E) : NonlinearJet E :=
  ((x,fderiv ℝ f x),fderiv ℝ (fderiv ℝ f) x)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fderiv_constantDirectional_eq {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (v : E) :
    fderiv ℝ (constantDirectional f v) x = fderiv ℝ (fderiv ℝ f) x v := by
  ext w
  rw [fderiv_constantDirectional_apply hf, (hf.isSymmSndFDerivAt (by norm_num)).eq]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hessian_constantDirectional_eq {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 3 f x) (v : E) :
    fderiv ℝ (fderiv ℝ (constantDirectional f v)) x =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x v := by
  have he : fderiv ℝ (constantDirectional f v) =ᶠ[𝓝 x]
      fun y ↦ fderiv ℝ (fderiv ℝ f) y v := by
    filter_upwards [hf.eventually (by norm_num)] with y hy
    exact fderiv_constantDirectional_eq (hy.of_le (by norm_num)) v
  rw [he.fderiv_eq]
  have hH := ((hf.fderiv_right (m := 2) (by norm_num)).fderiv_right
    (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hder := ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) v).hasFDerivAt.comp x hH.hasFDerivAt).fderiv
  change fderiv ℝ (fun y ↦ fderiv ℝ (fderiv ℝ f) y v) x = _ at hder
  rw [hder]
  ext w z
  exact congrArg (fun L : E →L[ℝ] ℝ ↦ L z)
    (((hf.fderiv_right (m := 2) (by norm_num)).isSymmSndFDerivAt (by norm_num)).eq w v)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_nonlinearTwoJet {f : E → ℝ} {k : ℕ} (hf : ContDiff ℝ (k+2) f) :
    ContDiff ℝ k (nonlinearTwoJet f) := by
  exact (contDiff_id.prodMk (hf.fderiv_right (m := k) (by exact_mod_cast (by omega : k+1 ≤ k+2)))).prodMk
    ((hf.fderiv_right (m := k+1) (by norm_cast)).fderiv_right (m := k) (by norm_cast))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fderiv_nonlinearTwoJet_apply {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 3 f x) (v : E) :
    fderiv ℝ (nonlinearTwoJet f) x v =
      ((v,fderiv ℝ (constantDirectional f v) x),
        fderiv ℝ (fderiv ℝ (constantDirectional f v)) x) := by
  have hD := (hf.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)
  have hH := ((hf.fderiv_right (m := 2) (by norm_num)).fderiv_right
    (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have he := (((hasFDerivAt_id x).prodMk hD.hasFDerivAt).prodMk hH.hasFDerivAt).fderiv
  simp only [id_eq] at he
  change fderiv ℝ (fun y ↦ ((y,fderiv ℝ f y),fderiv ℝ (fderiv ℝ f) y)) x v = _
  rw [he, fderiv_constantDirectional_eq (hf.of_le (by norm_num)), hessian_constantDirectional_eq hf]
  rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def differentiatedResidual (F : NonlinearJet E → ℝ) (f : E → ℝ) (v : E)
    (p : NonlinearJet E) : ℝ :=
  fderiv ℝ F (nonlinearTwoJet f p.1.1) ((v,p.1.2),p.2)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_differentiatedResidual {F : NonlinearJet E → ℝ} {f : E → ℝ}
    (hF : ContDiff ℝ 2 F) (hf : ContDiff ℝ 3 f) (v : E) :
    ContDiff ℝ 1 (differentiatedResidual F f v) := by
  have hJ : ContDiff ℝ 1 (nonlinearTwoJet f) := contDiff_nonlinearTwoJet hf
  exact ((hF.fderiv_right (m := 1) (by norm_num)).comp
    (hJ.comp contDiff_fst.fst)).clm_apply
      ((contDiff_const.prodMk contDiff_fst.snd).prodMk contDiff_snd)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem differentiatedResidual_equation {F : NonlinearJet E → ℝ} {f : E → ℝ}
    (hF : ContDiff ℝ 2 F) (hf : ContDiff ℝ 3 f)
    {S : Set E} (hS : UniqueDiffOn ℝ S)
    (he : ∀ x ∈ S, F (nonlinearTwoJet f x) = 0)
    (v : E) {x : E} (hx : x ∈ S) :
    differentiatedResidual F f v (nonlinearTwoJet (constantDirectional f v) x) = 0 := by
  have hJ : DifferentiableAt ℝ (nonlinearTwoJet f) x :=
    (contDiff_nonlinearTwoJet (k := 1) hf).differentiable (by norm_num) x
  have hd := (hF.differentiable (by norm_num) (nonlinearTwoJet f x)).hasFDerivAt.comp x hJ.hasFDerivAt
  have hz : HasFDerivWithinAt (fun y ↦ F (nonlinearTwoJet f y)) 0 S x :=
    (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x).hasFDerivWithinAt.congr' he hx
  have hdw : HasFDerivWithinAt (fun y ↦ F (nonlinearTwoJet f y))
      ((fderiv ℝ F (nonlinearTwoJet f x)).comp (fderiv ℝ (nonlinearTwoJet f) x)) S x :=
    hd.hasFDerivWithinAt
  have heD := (hdw.fderivWithin (hS x hx)).symm.trans (hz.fderivWithin (hS x hx))
  have heval := congrArg (fun L : E →L[ℝ] ℝ ↦ L v) heD
  change fderiv ℝ F (nonlinearTwoJet f x) (fderiv ℝ (nonlinearTwoJet f) x v) = 0 at heval
  rw [fderiv_nonlinearTwoJet_apply hf.contDiffAt] at heval
  exact heval

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem differentiatedResidual_normal_symbol {F : NonlinearJet E → ℝ} {f : E → ℝ}
    (hF : ContDiff ℝ 2 F) (hf : ContDiff ℝ 3 f)
    (v : E) (p : NonlinearJet E) (N : E →L[ℝ] E →L[ℝ] ℝ) :
    fderiv ℝ (differentiatedResidual F f v) p (0,N) =
      fderiv ℝ F (nonlinearTwoJet f p.1.1) (0,N) := by
  have hd := (contDiff_differentiatedResidual hF hf v).differentiable (by norm_num) p
  rw [← deriv_affine_line (0,N) hd]
  have he : (fun t : ℝ ↦ differentiatedResidual F f v (p + t • (0,N))) =
      fun t ↦ differentiatedResidual F f v p +
        t * fderiv ℝ F (nonlinearTwoJet f p.1.1) (0,N) := by
    funext t
    have hpath : p + t • (0,N) = ((p.1.1,p.1.2),p.2 + t • N) := by
      change (p.1 + t • 0,p.2 + t • N) = _
      simp
    rw [hpath]
    dsimp only [differentiatedResidual]
    have hp : ((v,p.1.2),p.2 + t • N) = ((v,p.1.2),p.2) + t • (0,N) := by simp
    rw [hp, map_add, map_smul, smul_eq_mul]
  rw [he]
  simpa only [one_mul,id_eq] using (((hasDerivAt_id (0 : ℝ)).mul_const
    (fderiv ℝ F (nonlinearTwoJet f p.1.1) (0,N))).const_add
      (differentiatedResidual F f v p)).deriv

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1747

noncomputable section WrapFile1748
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance roughFourthBootstrapFirstGroup (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (V →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance roughFourthBootstrapFirstSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (V →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance roughFourthBootstrapSecondGroup (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (V →L[ℝ] V →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance roughFourthBootstrapSecondSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (V →L[ℝ] V →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_four_of_second_tangents
    (F : NonlinearJet E → ℝ) (hF : ContDiff ℝ 2 F)
    (ℓ : E →L[ℝ] ℝ) (ν : E) (hν : ℓ ν = 1)
    {S : Set E} (hS : UniqueDiffOn ℝ S) {f : E → ℝ} (hf : ContDiff ℝ 3 f)
    (ht : ∀ v, ℓ v = 0 → ∀ w, ℓ w = 0 →
      ContDiffOn ℝ 2 (constantDirectional (constantDirectional f v) w) S)
    (he : ∀ x ∈ S, F (nonlinearTwoJet f x) = 0)
    (hell : ∀ x ∈ S, fderiv ℝ F (nonlinearTwoJet f x) (0,ℓ.smulRight ℓ) ≠ 0) :
    ContDiffOn ℝ 4 f S := by
  have ht3 (v : E) (hv : ℓ v = 0) : ContDiffOn ℝ 3 (constantDirectional f v) S := by
    have hg : ContDiff ℝ 2 (constantDirectional f v) :=
      (hf.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const
    apply contDiffOn_of_nonlinear_equation_and_tangents
      (differentiatedResidual F f v) ℓ ν hν hS (k := 1) (by norm_num)
      hg.contDiffOn (fun x _ ↦ hg.contDiffAt) (ht v hv)
    · intro x hx
      exact (contDiff_differentiatedResidual hF hf v).contDiffAt
    · exact fun x hx ↦ differentiatedResidual_equation hF hf hS he v hx
    · intro x hx
      rw [differentiatedResidual_normal_symbol hF hf]
      exact hell x hx
  exact contDiffOn_of_nonlinear_equation_and_tangents F ℓ ν hν hS
    (k := 2) (by norm_num) hf.contDiffOn (fun x _ ↦ hf.contDiffAt.of_le (by norm_num))
    ht3 (fun x _ ↦ hF.contDiffAt) he hell

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1748

noncomputable section WrapFile1749
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eqOn_fderiv_of_uniqueDiff {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set E} (hS : UniqueDiffOn ℝ S) {f g : E → F} (he : EqOn g f S)
    (hf : ∀ x ∈ S, DifferentiableAt ℝ f x) (hg : ∀ x ∈ S, DifferentiableAt ℝ g x) :
    EqOn (fderiv ℝ g) (fderiv ℝ f) S := by
  intro x hx
  rw [← fderivWithin_eq_fderiv (hS x hx) (hg x hx),
    fderivWithin_congr' he hx, fderivWithin_eq_fderiv (hS x hx) (hf x hx)]

variable {m : ℕ}
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance halfballBootstrapFirstGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance halfballBootstrapFirstSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance halfballBootstrapSecondGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance halfballBootstrapSecondSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_C4_halfball_representative
    (F : NonlinearJet (EuclideanSpace ℝ (Fin m)) → ℝ) (hF : ContDiff ℝ 2 F)
    (ℓ : (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) (ν : (EuclideanSpace ℝ (Fin m))) (hν : ℓ ν = 1) {R : ℝ} (hR : 0 < R)
    {f : (EuclideanSpace ℝ (Fin m)) → ℝ} (hf : ContDiff ℝ 2 f)
    (ht : ∀ v, ℓ v = 0 → ContDiffOn ℝ 2 (constantDirectional f v) ({x | 0 ≤ ℓ x} ∩ ball 0 R))
    (htt : ∀ v, ℓ v = 0 → ∀ w, ℓ w = 0 →
      ContDiffOn ℝ 2 (constantDirectional (constantDirectional f v) w)
        ({x | 0 ≤ ℓ x} ∩ ball 0 R))
    (he : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ ball 0 R), F (nonlinearTwoJet f x) = 0)
    (hell : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ ball 0 R),
      fderiv ℝ F (nonlinearTwoJet f x) (0,ℓ.smulRight ℓ) ≠ 0) :
    ∃ g : (EuclideanSpace ℝ (Fin m)) → ℝ, ContDiff ℝ 4 g ∧
      EqOn g f ({x | 0 ≤ ℓ x} ∩ closedBall 0 (R/4)) := by
  let S : Set (EuclideanSpace ℝ (Fin m)) := {x | 0 ≤ ℓ x} ∩ ball 0 R
  have hS : UniqueDiffOn ℝ S :=
    (OAI.Analysis.Calculus.FiniteExtension.uniqueDiffOn_positive_halfspace ℓ ν hν).inter isOpen_ball
  have hf3 : ContDiffOn ℝ 3 f S :=
    contDiffOn_of_nonlinear_equation_and_tangents F ℓ ν hν hS (k := 1) (by norm_num)
      hf.contDiffOn (fun x _ ↦ hf.contDiffAt) ht
      (fun x _ ↦ (hF.of_le (by norm_num)).contDiffAt) he hell
  obtain ⟨g,hg,hgf⟩ := OAI.Analysis.Calculus.FiniteExtension.exists_contDiff_extension_halfball ℓ ν hν hR f hf3
  let T : Set (EuclideanSpace ℝ (Fin m)) := {x | 0 ≤ ℓ x} ∩ ball 0 (R/2)
  have hT : UniqueDiffOn ℝ T :=
    (OAI.Analysis.Calculus.FiniteExtension.uniqueDiffOn_positive_halfspace ℓ ν hν).inter isOpen_ball
  have hTS : T ⊆ S := fun x hx ↦ ⟨hx.1, ball_subset_ball (by linarith) hx.2⟩
  have he0 : EqOn g f T := fun x hx ↦ hgf ⟨hx.1,ball_subset_closedBall hx.2⟩
  have he1 : EqOn (fderiv ℝ g) (fderiv ℝ f) T := eqOn_fderiv_of_uniqueDiff hT he0
    (fun x _ ↦ hf.differentiable (by norm_num) x)
    (fun x _ ↦ hg.differentiable (by norm_num) x)
  have he2 : EqOn (fderiv ℝ (fderiv ℝ g)) (fderiv ℝ (fderiv ℝ f)) T :=
    eqOn_fderiv_of_uniqueDiff hT he1
      (fun x _ ↦ (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x)
      (fun x _ ↦ (hg.fderiv_right (m := 2) (by norm_num)).differentiable (by norm_num) x)
  have hjet (x : (EuclideanSpace ℝ (Fin m))) (hx : x ∈ T) : nonlinearTwoJet g x = nonlinearTwoJet f x := by
    simp only [nonlinearTwoJet,he1 hx,he2 hx]
  have ht2 (v : (EuclideanSpace ℝ (Fin m))) (hv : ℓ v = 0) (w : (EuclideanSpace ℝ (Fin m))) (hw : ℓ w = 0) :
      ContDiffOn ℝ 2 (constantDirectional (constantDirectional g v) w) T := by
    apply ((htt v hv w hw).mono hTS).congr
    intro x hx
    change fderiv ℝ (constantDirectional g v) x w = fderiv ℝ (constantDirectional f v) x w
    rw [fderiv_constantDirectional_apply (hg.contDiffAt.of_le (by norm_num)),
      fderiv_constantDirectional_apply hf.contDiffAt,he2 hx]
  have hg4 : ContDiffOn ℝ 4 g T := contDiffOn_four_of_second_tangents F hF ℓ ν hν hT hg ht2
    (fun x hx ↦ by rw [hjet x hx]; exact he x (hTS hx))
    (fun x hx ↦ by rw [hjet x hx]; exact hell x (hTS hx))
  obtain ⟨u,hu,hug⟩ := OAI.Analysis.Calculus.FiniteExtension.exists_contDiff_extension_halfball ℓ ν hν
    (half_pos hR) g hg4
  refine ⟨u,hu,?_⟩
  intro x hx
  have hhalf : R/2/2 = R/4 := by ring
  rw [hug ⟨hx.1,by simpa only [hhalf] using hx.2⟩]
  exact hgf ⟨hx.1,closedBall_subset_closedBall (by linarith) hx.2⟩

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1749

noncomputable section WrapFile1754
noncomputable section
open Set Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Inst_residualFirstGroup
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
scoped instance residualFirstGroup (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : NormedAddCommGroup (X →L[ℝ] Y) := inferInstance
end Inst_residualFirstGroup
open scoped Inst_residualFirstGroup
namespace Inst_residualFirstSpace
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
scoped instance residualFirstSpace (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : NormedSpace ℝ (X →L[ℝ] Y) := inferInstance
end Inst_residualFirstSpace
open scoped Inst_residualFirstSpace
namespace Inst_residualSecondGroup
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
scoped instance residualSecondGroup (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : NormedAddCommGroup (X →L[ℝ] X →L[ℝ] Y) := inferInstance
end Inst_residualSecondGroup
open scoped Inst_residualSecondGroup
namespace Inst_residualSecondSpace
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
scoped instance residualSecondSpace (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : NormedSpace ℝ (X →L[ℝ] X →L[ℝ] Y) := inferInstance
end Inst_residualSecondSpace
open scoped Inst_residualSecondSpace

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def mooreChartMatrix (Bg : ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ)) (J : (CoordinateSpace n 4) →L[ℝ] E) (T : ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] E))
    (p : E →L[ℝ] ℝ) (B : (E →L[ℝ] E →L[ℝ] ℝ)) : Matrix (Fin n) (Fin n) Q :=
  OAI.Analysis.Calculus.Quaternion.hessianMap OAI.Analysis.Calculus.Quaternion.fourSlots (fun i j ↦
    Bg (coordinateVector i) (coordinateVector j) +
      (B (J (coordinateVector i)) (J (coordinateVector j)) +
        p (T (coordinateVector i) (coordinateVector j))))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def mooreChartResidual (Bg : E → ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ)) (J : E → (CoordinateSpace n 4) →L[ℝ] E)
    (T : E → ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] E)) (load : E → ℝ) (p : NonlinearJet E) : ℝ :=
  OAI.OLinearAlgebra.Moore.mooreDet n (mooreChartMatrix (Bg p.1.1) (J p.1.1) (T p.1.1) p.1.2 p.2) - load p.1.1

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_mooreChartResidual {k : ℕ∞ω}
    {Bg : E → ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ)} {J : E → (CoordinateSpace n 4) →L[ℝ] E} {T : E → ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] E)} {load : E → ℝ}
    (hBg : ContDiff ℝ k Bg) (hJ : ContDiff ℝ k J) (hT : ContDiff ℝ k T)
    (hl : ContDiff ℝ k load) : ContDiff ℝ k (mooreChartResidual Bg J T load) := by
  let M : NonlinearJet E → Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ := fun p i j ↦
    Bg p.1.1 (coordinateVector i) (coordinateVector j) +
      (p.2 (J p.1.1 (coordinateVector i)) (J p.1.1 (coordinateVector j)) +
        p.1.2 (T p.1.1 (coordinateVector i) (coordinateVector j)))
  have hM : ContDiff ℝ k M := by
    apply contDiff_pi.mpr
    intro i
    apply contDiff_pi.mpr
    intro j
    have hx : ContDiff ℝ k (fun p : NonlinearJet E ↦ p.1.1) := contDiff_fst.fst
    have hBg' := hBg.comp hx
    have hJ' := hJ.comp hx
    have hT' := hT.comp hx
    exact ((hBg'.clm_apply contDiff_const).clm_apply contDiff_const).add
      (((contDiff_snd.clm_apply (hJ'.clm_apply contDiff_const)).clm_apply
        (hJ'.clm_apply contDiff_const)).add
          (contDiff_fst.snd.clm_apply ((hT'.clm_apply contDiff_const).clm_apply contDiff_const)))
  exact ((OAI.OLinearAlgebra.Moore.contDiff_mooreDet n k).comp ((hessianMatrixCLM OAI.Analysis.Calculus.Quaternion.fourSlots).contDiff.comp hM)).sub
    (hl.comp contDiff_fst.fst)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreChartMatrix_normal_add (Bg : ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ)) (J : (CoordinateSpace n 4) →L[ℝ] E) (T : ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] E))
    (p : E →L[ℝ] ℝ) (B : (E →L[ℝ] E →L[ℝ] ℝ)) (ℓ : E →L[ℝ] ℝ) (t : ℝ) :
    mooreChartMatrix Bg J T p (B + t • ℓ.smulRight ℓ) =
      mooreChartMatrix Bg J T p B + t • OAI.Analysis.Calculus.Quaternion.hessianMap OAI.Analysis.Calculus.Quaternion.fourSlots
        (fun i j ↦ ℓ (J (coordinateVector i)) * ℓ (J (coordinateVector j))) := by
  let A : Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ := fun i j ↦
    Bg (coordinateVector i) (coordinateVector j) +
      (B (J (coordinateVector i)) (J (coordinateVector j)) +
        p (T (coordinateVector i) (coordinateVector j)))
  let D : Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ := fun i j ↦
    ℓ (J (coordinateVector i)) * ℓ (J (coordinateVector j))
  have he : (fun i j ↦ Bg (coordinateVector i) (coordinateVector j) +
      ((B + t • ℓ.smulRight ℓ) (J (coordinateVector i)) (J (coordinateVector j)) +
        p (T (coordinateVector i) (coordinateVector j))) :
      Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) = A + t • D := by
    ext i j
    change Bg (coordinateVector i) (coordinateVector j) +
      ((B + t • ℓ.smulRight ℓ) (J (coordinateVector i)) (J (coordinateVector j)) +
        p (T (coordinateVector i) (coordinateVector j))) = A i j + t * D i j
    dsimp only [A,D]
    simp only [add_apply,smul_apply,
      ContinuousLinearMap.smulRight_apply,smul_eq_mul]
    ring
  have hh := congrArg (hessianMatrixCLM OAI.Analysis.Calculus.Quaternion.fourSlots) he
  rw [map_add,map_smul] at hh
  exact hh

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreChartResidual_normal_symbol
    {Bg : E → ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ)} {J : E → (CoordinateSpace n 4) →L[ℝ] E} {T : E → ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] E)} {load : E → ℝ}
    (p : NonlinearJet E) (ℓ : E →L[ℝ] ℝ)
    (hd : DifferentiableAt ℝ (mooreChartResidual Bg J T load) p) :
    fderiv ℝ (mooreChartResidual Bg J T load) p (0,ℓ.smulRight ℓ) =
      OAI.OLinearAlgebra.Moore.mooreDifferential n (mooreChartMatrix (Bg p.1.1) (J p.1.1) (T p.1.1) p.1.2 p.2)
        (OAI.Analysis.Calculus.Quaternion.hessianMap OAI.Analysis.Calculus.Quaternion.fourSlots
          (fun i j ↦ ℓ (J p.1.1 (coordinateVector i)) * ℓ (J p.1.1 (coordinateVector j)))) := by
  let A := mooreChartMatrix (Bg p.1.1) (J p.1.1) (T p.1.1) p.1.2 p.2
  let D := OAI.Analysis.Calculus.Quaternion.hessianMap OAI.Analysis.Calculus.Quaternion.fourSlots
    (fun i j ↦ ℓ (J p.1.1 (coordinateVector i)) * ℓ (J p.1.1 (coordinateVector j)))
  rw [← deriv_affine_line (0,ℓ.smulRight ℓ) hd]
  have he : (fun t : ℝ ↦ mooreChartResidual Bg J T load (p + t • (0,ℓ.smulRight ℓ))) =
      fun t ↦ OAI.OLinearAlgebra.Moore.mooreDet n (A + t • D) - load p.1.1 := by
    funext t
    have hpath : p + t • (0,ℓ.smulRight ℓ) = ((p.1.1,p.1.2),p.2 + t • ℓ.smulRight ℓ) := by
      change (p.1 + t • 0,p.2 + t • ℓ.smulRight ℓ) = _
      simp
    rw [hpath]
    exact congrArg (fun A ↦ OAI.OLinearAlgebra.Moore.mooreDet n A - load p.1.1)
      (mooreChartMatrix_normal_add _ _ _ _ _ _ _)
  rw [he]
  have hentry (i j : Fin n) : HasDerivAt (fun t : ℝ ↦ (A + t • D) i j) (D i j) 0 := by
    simpa only [Matrix.add_apply, Matrix.smul_apply, id_eq, one_smul] using
      ((hasDerivAt_id (0 : ℝ)).smul_const (D i j)).const_add (A i j)
  have hdet := OAI.OLinearAlgebra.Moore.hasDerivAt_mooreDet_path n (fun t : ℝ ↦ A + t • D) D 0 hentry
  simpa only [zero_smul,add_zero] using (hdet.sub_const (load p.1.1)).deriv

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem covector_coordinate_nonzero (L : (CoordinateSpace n 4) →L[ℝ] ℝ) (hL : L ≠ 0) :
    (fun i : Fin n × Fin 4 ↦ L (coordinateVector i)) ≠ 0 := by
  intro he
  apply hL
  ext x
  have hx : (∑ i, x i • coordinateVector i) = x := by
    simpa [coordinateVector] using (EuclideanSpace.basisFun (Fin n × Fin 4) ℝ).sum_repr x
  rw [← hx, map_sum]
  simp only [map_smul, zero_apply]
  apply Finset.sum_eq_zero
  intro i _
  have hi := congrFun he i
  simp only [Pi.zero_apply,hi,smul_zero]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreChartResidual_normal_pos
    {Bg : E → ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ)} {J : E → (CoordinateSpace n 4) →L[ℝ] E} {T : E → ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] E)} {load : E → ℝ}
    (p : NonlinearJet E) (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0)
    (hJ : Function.Surjective (J p.1.1))
    (hA : (OAI.OLinearAlgebra.Moore.complexify (mooreChartMatrix (Bg p.1.1) (J p.1.1) (T p.1.1) p.1.2 p.2)).PosDef)
    (hd : DifferentiableAt ℝ (mooreChartResidual Bg J T load) p) :
    0 < fderiv ℝ (mooreChartResidual Bg J T load) p (0,ℓ.smulRight ℓ) := by
  rw [mooreChartResidual_normal_symbol p ℓ hd]
  let A := mooreChartMatrix (Bg p.1.1) (J p.1.1) (T p.1.1) p.1.2 p.2
  obtain ⟨C,hAC,hCA⟩ := OAI.OLinearAlgebra.Moore.exists_quaternion_inverse_of_complexify_posDef A hA
  apply moore_fourSlot_principalSymbol_pos A C hA hAC hCA (OAI.OLinearAlgebra.Moore.mooreDet_pos_of_complexify_posDef A hA)
  apply covector_coordinate_nonzero (ℓ.comp (J p.1.1))
  intro hz
  apply hℓ
  ext y
  obtain ⟨x,rfl⟩ := hJ y
  exact congrArg (fun L : (CoordinateSpace n 4) →L[ℝ] ℝ ↦ L x) hz

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1754

noncomputable section WrapFile1755
noncomputable section
open Set Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance mooreChartFirstGroup (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : NormedAddCommGroup (X →L[ℝ] Y) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance mooreChartFirstSpace (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : NormedSpace ℝ (X →L[ℝ] Y) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance mooreChartSecondGroup (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : NormedAddCommGroup (X →L[ℝ] X →L[ℝ] Y) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance mooreChartSecondSpace (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : NormedSpace ℝ (X →L[ℝ] X →L[ℝ] Y) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreChartMatrix_eq_quaternionHessian
    {u₀ : (CoordinateSpace n 4) → ℝ} {u : E → ℝ} {P : (CoordinateSpace n 4) → E} {x : (CoordinateSpace n 4)}
    (h₀ : ContDiffAt ℝ 2 u₀ x) (hu : ContDiffAt ℝ 2 u (P x))
    (hP : ContDiffAt ℝ 2 P x) :
    mooreChartMatrix (fderiv ℝ (fderiv ℝ u₀) x) (fderiv ℝ P x)
      (fderiv ℝ (fderiv ℝ P) x) (fderiv ℝ u (P x)) (fderiv ℝ (fderiv ℝ u) (P x)) =
    quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ u₀ y + u (P y)) x := by
  unfold mooreChartMatrix quaternionHessian realHessian
  congr 1
  funext i j
  have hadd := OAI.Analysis.PDE.Schauder.second_fderiv_add_at h₀ (hu.comp x hP)
  simp only [Function.comp_def] at hadd
  rw [hadd]
  simp only [add_apply]
  congr 1
  exact (OAI.Analysis.PDE.Elliptic.second_fderiv_comp hu hP (coordinateVector i) (coordinateVector j)).symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fderiv_left_inverse_surjective
    {G : E → (CoordinateSpace n 4)} {P : (CoordinateSpace n 4) → E} {x : E}
    (hG : DifferentiableAt ℝ G x) (hP : DifferentiableAt ℝ P (G x))
    (hi : (fun y ↦ P (G y)) =ᶠ[𝓝 x] id) :
    Function.Surjective (fderiv ℝ P (G x)) := by
  have he : (fderiv ℝ P (G x)).comp (fderiv ℝ G x) = ContinuousLinearMap.id ℝ E := by
    rw [← fderiv_comp x hP hG]
    simpa only [Function.comp_def,fderiv_id] using hi.fderiv_eq (𝕜 := ℝ)
  intro y
  refine ⟨fderiv ℝ G x y,?_⟩
  exact congrArg (fun L : E →L[ℝ] E ↦ L y) he

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1755

noncomputable section WrapFile1756
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

variable {m n : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance mooreBootstrapFirstGroup (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : NormedAddCommGroup (X →L[ℝ] Y) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance mooreBootstrapFirstSpace (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : NormedSpace ℝ (X →L[ℝ] Y) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance mooreBootstrapSecondGroup (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : NormedAddCommGroup (X →L[ℝ] X →L[ℝ] Y) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance mooreBootstrapSecondSpace (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : NormedSpace ℝ (X →L[ℝ] X →L[ℝ] Y) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_C4_halfball_moore_representative
    (Bg : (EuclideanSpace ℝ (Fin m)) → (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) (J : (EuclideanSpace ℝ (Fin m)) → (CoordinateSpace n 4) →L[ℝ] (EuclideanSpace ℝ (Fin m)))
    (T : (EuclideanSpace ℝ (Fin m)) → (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (EuclideanSpace ℝ (Fin m))) (load : (EuclideanSpace ℝ (Fin m)) → ℝ)
    (hBg : ContDiff ℝ 2 Bg) (hJ : ContDiff ℝ 2 J) (hT : ContDiff ℝ 2 T)
    (hl : ContDiff ℝ 2 load)
    (ℓ : (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) (ν : (EuclideanSpace ℝ (Fin m))) (hν : ℓ ν = 1) {R : ℝ} (hR : 0 < R)
    {f : (EuclideanSpace ℝ (Fin m)) → ℝ} (hf : ContDiff ℝ 2 f)
    (ht : ∀ v, ℓ v = 0 → ContDiffOn ℝ 2 (constantDirectional f v) ({x | 0 ≤ ℓ x} ∩ ball 0 R))
    (htt : ∀ v, ℓ v = 0 → ∀ w, ℓ w = 0 →
      ContDiffOn ℝ 2 (constantDirectional (constantDirectional f v) w)
        ({x | 0 ≤ ℓ x} ∩ ball 0 R))
    (honto : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ ball 0 R), Function.Surjective (J x))
    (hpos : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ ball 0 R),
      (OAI.OLinearAlgebra.Moore.complexify (mooreChartMatrix (Bg x) (J x) (T x) (fderiv ℝ f x)
        (fderiv ℝ (fderiv ℝ f) x))).PosDef)
    (he : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ ball 0 R),
      OAI.OLinearAlgebra.Moore.mooreDet n (mooreChartMatrix (Bg x) (J x) (T x) (fderiv ℝ f x)
        (fderiv ℝ (fderiv ℝ f) x)) = load x) :
    ∃ g : (EuclideanSpace ℝ (Fin m)) → ℝ, ContDiff ℝ 4 g ∧
      EqOn g f ({x | 0 ≤ ℓ x} ∩ closedBall 0 (R/4)) := by
  have hF := contDiff_mooreChartResidual hBg hJ hT hl
  apply exists_C4_halfball_representative (mooreChartResidual Bg J T load) hF ℓ ν hν hR hf ht htt
  · intro x hx
    exact sub_eq_zero.mpr (he x hx)
  · intro x hx
    have hℓ : ℓ ≠ 0 := by
      intro hz
      simp [hz] at hν
    exact (mooreChartResidual_normal_pos (nonlinearTwoJet f x) ℓ hℓ (honto x hx)
      (hpos x hx) (hF.differentiable (by norm_num) _)).ne'

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1756

noncomputable section WrapFile1757
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

variable {m n : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance physicalBootstrapFirstGroup (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : NormedAddCommGroup (X →L[ℝ] Y) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance physicalBootstrapFirstSpace (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : NormedSpace ℝ (X →L[ℝ] Y) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance physicalBootstrapSecondGroup (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : NormedAddCommGroup (X →L[ℝ] X →L[ℝ] Y) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance physicalBootstrapSecondSpace (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : NormedSpace ℝ (X →L[ℝ] X →L[ℝ] Y) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreChartMatrix_of_local_inverse
    {ψ : (CoordinateSpace n 4) → ℝ} {G : (EuclideanSpace ℝ (Fin m)) → (CoordinateSpace n 4)} {P : (CoordinateSpace n 4) → (EuclideanSpace ℝ (Fin m))} {x : (EuclideanSpace ℝ (Fin m))}
    (hψ : ContDiffAt ℝ 2 ψ (G x)) (hG : ContDiffAt ℝ 2 G x)
    (hP : ContDiffAt ℝ 2 P (G x)) (hPG : P (G x) = x)
    (hGP : (fun y ↦ G (P y)) =ᶠ[𝓝 (G x)] id) :
    mooreChartMatrix 0 (fderiv ℝ P (G x)) (fderiv ℝ (fderiv ℝ P) (G x))
      (fderiv ℝ (ψ ∘ G) x) (fderiv ℝ (fderiv ℝ (ψ ∘ G)) x) =
        quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ (G x) := by
  have hf : ContDiffAt ℝ 2 (ψ ∘ G) (P (G x)) := by
    rw [hPG]
    exact hψ.comp x hG
  have hmat := mooreChartMatrix_eq_quaternionHessian
    (u₀ := fun _ : (CoordinateSpace n 4) ↦ (0 : ℝ)) contDiffAt_const hf hP
  have hz : fderiv ℝ (fderiv ℝ (fun _ : (CoordinateSpace n 4) ↦ (0 : ℝ))) (G x) = 0 := by
    simp
  rw [hz,hPG] at hmat
  refine hmat.trans (quaternionHessian_congr_germ OAI.Analysis.Calculus.Quaternion.fourSlots ?_)
  filter_upwards [hGP] with y hy
  change 0 + ψ (G (P y)) = ψ y
  simp only [zero_add,hy,id_eq]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_C4_moore_chart_representative
    {ψ : (CoordinateSpace n 4) → ℝ} (hψ : ContDiff ℝ 2 ψ) (G : (EuclideanSpace ℝ (Fin m)) → (CoordinateSpace n 4)) (P : (CoordinateSpace n 4) → (EuclideanSpace ℝ (Fin m)))
    (hG : ContDiff ℝ ∞ G) (hP : ContDiff ℝ ∞ P)
    (load : (CoordinateSpace n 4) → ℝ) (hl : ContDiff ℝ ∞ load)
    (ℓ : (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) (ν : (EuclideanSpace ℝ (Fin m))) (hν : ℓ ν = 1) {R : ℝ} (hR : 0 < R)
    (hPG : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ ball 0 R), (fun y ↦ P (G y)) =ᶠ[𝓝 x] id)
    (hGP : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ ball 0 R), (fun y ↦ G (P y)) =ᶠ[𝓝 (G x)] id)
    (ht : ∀ v, ℓ v = 0 → ContDiffOn ℝ 2 (constantDirectional (ψ ∘ G) v)
      ({x | 0 ≤ ℓ x} ∩ ball 0 R))
    (htt : ∀ v, ℓ v = 0 → ∀ w, ℓ w = 0 →
      ContDiffOn ℝ 2 (constantDirectional (constantDirectional (ψ ∘ G) v) w)
        ({x | 0 ≤ ℓ x} ∩ ball 0 R))
    (hpos : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ ball 0 R),
      (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ (G x))).PosDef)
    (he : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ ball 0 R),
      OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ (G x)) = load (G x)) :
    ∃ g : (EuclideanSpace ℝ (Fin m)) → ℝ, ContDiff ℝ 4 g ∧
      EqOn g (ψ ∘ G) ({x | 0 ≤ ℓ x} ∩ closedBall 0 (R/4)) := by
  let J : (EuclideanSpace ℝ (Fin m)) → (CoordinateSpace n 4) →L[ℝ] (EuclideanSpace ℝ (Fin m)) := fun x ↦ fderiv ℝ P (G x)
  let T : (EuclideanSpace ℝ (Fin m)) → (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (EuclideanSpace ℝ (Fin m)) := fun x ↦ fderiv ℝ (fderiv ℝ P) (G x)
  have hJ : ContDiff ℝ 2 J := (hP.fderiv_right (m := 2) (by simp)).comp (hG.of_le (by simp))
  have hT : ContDiff ℝ 2 T := ((hP.fderiv_right (m := ∞) (by simp)).fderiv_right
    (m := 2) (by simp)).comp (hG.of_le (by simp))
  have hm (x : (EuclideanSpace ℝ (Fin m))) (hx : x ∈ ({x | 0 ≤ ℓ x} ∩ ball 0 R)) :
      mooreChartMatrix 0 (J x) (T x) (fderiv ℝ (ψ ∘ G) x)
        (fderiv ℝ (fderiv ℝ (ψ ∘ G)) x) = quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ (G x) :=
    mooreChartMatrix_of_local_inverse hψ.contDiffAt (hG.contDiffAt.of_le (by simp))
      (hP.contDiffAt.of_le (by simp)) (hPG x hx).eq_of_nhds (hGP x hx)
  apply exists_C4_halfball_moore_representative (fun _ ↦ 0) J T (load ∘ G)
    contDiff_const hJ hT ((hl.of_le (by simp)).comp (hG.of_le (by simp)))
    ℓ ν hν hR (hψ.comp (hG.of_le (by simp))) ht htt
  · intro x hx
    exact fderiv_left_inverse_surjective (hG.differentiable (by simp) x)
      (hP.differentiable (by simp) (G x)) (hPG x hx)
  · intro x hx
    rw [hm x hx]
    exact hpos x hx
  · intro x hx
    rw [hm x hx]
    exact he x hx

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1757

noncomputable section WrapFile1758
noncomputable section
open Set Filter Module Metric
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
namespace OAI.Analysis.PDE.Dirichlet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_common_tangent_neighborhood
    {ι : Type*} [Fintype ι] (ℓ : E →L[ℝ] ℝ) (b : Basis ι ℝ ℓ.ker)
    {S : Set E} {a : E} {f : E → ℝ} (hf : ∀ x ∈ S, ContDiffAt ℝ 2 f x)
    (hlocal : ∀ v, ℓ v = 0 → ∃ O : Set E, IsOpen O ∧ a ∈ O ∧
      ContDiffOn ℝ 2 (constantDirectional f v) (S ∩ O) ∧
      ContDiffOn ℝ 2 (fun x ↦ fderiv ℝ (fderiv ℝ f) x v v) (S ∩ O)) :
    ∃ O : Set E, IsOpen O ∧ a ∈ O ∧
      (∀ v, ℓ v = 0 → ContDiffOn ℝ 2 (constantDirectional f v) (S ∩ O)) ∧
      (∀ v, ℓ v = 0 → ∀ w, ℓ w = 0 →
        ContDiffOn ℝ 2 (constantDirectional (constantDirectional f v) w) (S ∩ O)) := by
  classical
  obtain ⟨O₁,hO₁,ha₁,h₁⟩ := exists_common_contDiffOn_neighborhood
    (S := S) (x := a) (fun i : ι ↦ constantDirectional f (b i)) (by
      intro i
      obtain ⟨O,hO,ha,hfirst,hsecond⟩ := hlocal (b i) (b i).property
      exact ⟨O,hO,ha,hfirst⟩)
  obtain ⟨O₂,hO₂,ha₂,h₂⟩ := exists_common_contDiffOn_neighborhood
    (S := S) (x := a) (fun i : ι ↦ fun x ↦ fderiv ℝ (fderiv ℝ f) x (b i) (b i)) (by
      intro i
      obtain ⟨O,hO,ha,hfirst,hsecond⟩ := hlocal (b i) (b i).property
      exact ⟨O,hO,ha,hsecond⟩)
  obtain ⟨O₃,hO₃,ha₃,h₃⟩ := exists_common_contDiffOn_neighborhood
    (S := S) (x := a) (fun ij : ι × ι ↦ fun x ↦
      fderiv ℝ (fderiv ℝ f) x ((b ij.1 : E) + b ij.2) ((b ij.1 : E) + b ij.2)) (by
      intro ij
      have hz : ℓ ((b ij.1 : E) + b ij.2) = 0 := by
        have hleft : ℓ (b ij.1) = 0 := (b ij.1).property
        have hright : ℓ (b ij.2) = 0 := (b ij.2).property
        rw [map_add,hleft,hright,add_zero]
      obtain ⟨O,hO,ha,hfirst,hsecond⟩ := hlocal _ hz
      exact ⟨O,hO,ha,hsecond⟩)
  refine ⟨O₁ ∩ O₂ ∩ O₃,(hO₁.inter hO₂).inter hO₃,⟨⟨ha₁,ha₂⟩,ha₃⟩,?_,?_⟩
  · apply contDiffOn_tangents_of_basis ℓ b f
    intro i
    exact (h₁ i).mono (fun x hx ↦ ⟨hx.1,hx.2.1.1⟩)
  · apply contDiffOn_second_tangents_of_diagonal_basis ℓ b
      (fun x (hx : x ∈ S ∩ (O₁ ∩ O₂ ∩ O₃)) ↦ hf x hx.1)
    · intro i
      exact (h₂ i).mono (fun x hx ↦ ⟨hx.1,hx.2.1.2⟩)
    · intro i j
      exact (h₃ (i,j)).mono (fun x hx ↦ ⟨hx.1,hx.2.2⟩)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_common_tangent_halfball
    {ι : Type*} [Fintype ι] (ℓ : E →L[ℝ] ℝ) (b : Basis ι ℝ ℓ.ker)
    {R : ℝ} (hR : 0 < R) {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hlocal : ∀ v, ℓ v = 0 → ∃ O : Set E, IsOpen O ∧ (0 : E) ∈ O ∧
      ContDiffOn ℝ 2 (constantDirectional f v) (({x | 0 ≤ ℓ x} ∩ ball 0 R) ∩ O) ∧
      ContDiffOn ℝ 2 (fun x ↦ fderiv ℝ (fderiv ℝ f) x v v)
        (({x | 0 ≤ ℓ x} ∩ ball 0 R) ∩ O)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ R ∧
      (∀ v, ℓ v = 0 → ContDiffOn ℝ 2 (constantDirectional f v)
        ({x | 0 ≤ ℓ x} ∩ ball 0 ρ)) ∧
      (∀ v, ℓ v = 0 → ∀ w, ℓ w = 0 →
        ContDiffOn ℝ 2 (constantDirectional (constantDirectional f v) w)
          ({x | 0 ≤ ℓ x} ∩ ball 0 ρ)) := by
  obtain ⟨O,hO,hzero,hfirst,hsecond⟩ := exists_common_tangent_neighborhood
    ℓ b (fun _ _ ↦ hf.contDiffAt) hlocal
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hO 0 hzero
  let ρ := min R ε
  have hρ : 0 < ρ := lt_min hR hε
  have hsub : ({x | 0 ≤ ℓ x} ∩ ball 0 ρ) ⊆ ({x | 0 ≤ ℓ x} ∩ ball 0 R) ∩ O := by
    intro x hx
    exact ⟨⟨hx.1,lt_of_lt_of_le hx.2 (min_le_left R ε)⟩,
      hball (lt_of_lt_of_le hx.2 (min_le_right R ε))⟩
  exact ⟨ρ,hρ,min_le_left _ _,fun v hv ↦ (hfirst v hv).mono hsub,
    fun v hv w hw ↦ (hsecond v hv w hw).mono hsub⟩

section Physical
open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore
variable {m n : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_C4_moore_chart_of_local_tangents
    {ψ : (CoordinateSpace n 4) → ℝ} (hψ : ContDiff ℝ 2 ψ) (G : (EuclideanSpace ℝ (Fin m)) → (CoordinateSpace n 4)) (P : (CoordinateSpace n 4) → (EuclideanSpace ℝ (Fin m)))
    (hG : ContDiff ℝ ∞ G) (hP : ContDiff ℝ ∞ P)
    (load : (CoordinateSpace n 4) → ℝ) (hl : ContDiff ℝ ∞ load)
    (ℓ : (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) (ν : (EuclideanSpace ℝ (Fin m))) (hν : ℓ ν = 1) {R : ℝ} (hR : 0 < R)
    (hPG : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ ball 0 R), (fun y ↦ P (G y)) =ᶠ[𝓝 x] id)
    (hGP : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ ball 0 R), (fun y ↦ G (P y)) =ᶠ[𝓝 (G x)] id)
    (hlocal : ∀ v, ℓ v = 0 → ∃ O : Set (EuclideanSpace ℝ (Fin m)), IsOpen O ∧ (0 : (EuclideanSpace ℝ (Fin m))) ∈ O ∧
      ContDiffOn ℝ 2 (constantDirectional (ψ ∘ G) v)
        (({x | 0 ≤ ℓ x} ∩ ball 0 R) ∩ O) ∧
      ContDiffOn ℝ 2 (fun x ↦ fderiv ℝ (fderiv ℝ (ψ ∘ G)) x v v)
        (({x | 0 ≤ ℓ x} ∩ ball 0 R) ∩ O))
    (hpos : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ ball 0 R),
      (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ (G x))).PosDef)
    (he : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ ball 0 R),
      OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ (G x)) = load (G x)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ R ∧ ∃ g : (EuclideanSpace ℝ (Fin m)) → ℝ, ContDiff ℝ 4 g ∧
      EqOn g (ψ ∘ G) ({x | 0 ≤ ℓ x} ∩ closedBall 0 ρ) := by
  obtain ⟨ρ,hρ,hρR,hfirst,hsecond⟩ := exists_common_tangent_halfball ℓ
    (Module.finBasis ℝ ℓ.ker) hR (hψ.comp (hG.of_le (by simp))) hlocal
  have hsub : ({x | 0 ≤ ℓ x} ∩ ball 0 ρ) ⊆ {x | 0 ≤ ℓ x} ∩ ball 0 R := by
    intro x hx
    exact ⟨hx.1,lt_of_lt_of_le hx.2 hρR⟩
  obtain ⟨g,hg,heq⟩ := exists_C4_moore_chart_representative hψ G P hG hP load hl
    ℓ ν hν hρ (fun x hx ↦ hPG x (hsub hx)) (fun x hx ↦ hGP x (hsub hx))
    hfirst hsecond (fun x hx ↦ hpos x (hsub hx)) (fun x hx ↦ he x (hsub hx))
  exact ⟨ρ/4,by positivity,(by linarith),g,hg,heq⟩

end Physical
end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1758

noncomputable section WrapFile1940
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance higherBootstrapFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance higherBootstrapFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance higherBootstrapSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance higherBootstrapSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def iteratedConstantDirectional (f : E → ℝ) : List E → E → ℝ
  | [] => f
  | v :: vs => iteratedConstantDirectional (constantDirectional f v) vs

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_differentiatedResidual_order {k : ℕ}
    {F : NonlinearJet E → ℝ} {f : E → ℝ}
    (hF : ContDiff ℝ (k+1) F) (hf : ContDiff ℝ (k+2) f) (v : E) :
    ContDiff ℝ k (differentiatedResidual F f v) := by
  exact ((hF.fderiv_right (m := k) (by norm_cast)).comp
    ((contDiff_nonlinearTwoJet hf).comp contDiff_fst.fst)).clm_apply
      ((contDiff_const.prodMk contDiff_fst.snd).prodMk contDiff_snd)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_higher_of_iterated_tangents (k : ℕ)
    (F : NonlinearJet E → ℝ) (hF : ContDiff ℝ (k+1) F)
    (ℓ : E →L[ℝ] ℝ) (ν : E) (hν : ℓ ν = 1)
    {S : Set E} (hS : UniqueDiffOn ℝ S) {f : E → ℝ}
    (hf : ContDiff ℝ (k+2) f)
    (ht : ∀ vs : List E, vs.length = k+1 → (∀ v ∈ vs, ℓ v = 0) →
      ContDiffOn ℝ 2 (iteratedConstantDirectional f vs) S)
    (he : ∀ x ∈ S, F (nonlinearTwoJet f x) = 0)
    (hell : ∀ x ∈ S, fderiv ℝ F (nonlinearTwoJet f x) (0,ℓ.smulRight ℓ) ≠ 0) :
    ContDiffOn ℝ (k+3) f S := by
  induction k generalizing F f with
  | zero =>
      apply contDiffOn_of_nonlinear_equation_and_tangents F ℓ ν hν hS
        (k := 1) (by norm_num) hf.contDiffOn (fun x hx ↦ hf.contDiffAt)
      · intro v hv
        exact ht [v] rfl (by simpa using hv)
      · exact fun x hx ↦ hF.contDiffAt
      · exact he
      · exact hell
  | succ k ih =>
      have hf3 : ContDiff ℝ 3 f := hf.of_le (by exact_mod_cast (by omega : 3 ≤ k+1+2))
      have hF2 : ContDiff ℝ 2 F := hF.of_le (by exact_mod_cast (by omega : 2 ≤ k+1+1))
      have ht' (v : E) (hv : ℓ v = 0) :
          ContDiffOn ℝ (k+3) (constantDirectional f v) S := by
        have hg : ContDiff ℝ (k+2) (constantDirectional f v) :=
          (hf.fderiv_right (m := k+2) (by norm_cast)).clm_apply contDiff_const
        have hG : ContDiff ℝ (k+1) (differentiatedResidual F f v) :=
          contDiff_differentiatedResidual_order hF hf v
        apply ih (differentiatedResidual F f v) hG hg
        · intro vs hlen hvs
          exact ht (v::vs) (by simp only [List.length_cons,hlen])
            (by intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact hv; exact hvs w hw)
        · exact fun x hx ↦ differentiatedResidual_equation hF2 hf3 hS he v hx
        · intro x hx
          rw [differentiatedResidual_normal_symbol hF2 hf3]
          exact hell x hx
      apply contDiffOn_of_nonlinear_equation_and_tangents F ℓ ν hν hS
        (k := k+2) (by omega) hf.contDiffOn (fun x hx ↦ hf3.contDiffAt.of_le (by norm_num))
      · exact ht'
      · exact fun x hx ↦ hF.contDiffAt
      · exact he
      · exact hell

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1940

noncomputable section WrapFile1759
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {r : E → ℝ} {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance curveTangentsFirstGroup (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedAddCommGroup (X →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance curveTangentsFirstSpace (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedSpace ℝ (X →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance curveTangentsSecondGroup (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedAddCommGroup (X →L[ℝ] X →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance curveTangentsSecondSpace (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedSpace ℝ (X →L[ℝ] X →L[ℝ] ℝ) := inferInstance

omit [Nontrivial E] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem local_tangents_of_parameter_curves
    (hr : ContDiff ℝ 3 r) (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {S : Set V} {G : V → E} (hG : ContDiffOn ℝ 2 G S) (hGS : MapsTo G S {x | r x ≤ 0})
    {f : V → ℝ} (hf : ∀ z ∈ S, ContDiffAt ℝ 2 f z) (ℓ : V →L[ℝ] ℝ)
    (hcurves : ∀ v, ℓ v = 0 → ∃ O : Set V, IsOpen O ∧ (0 : V) ∈ O ∧
      ∃ U : ℝ → OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α, ContDiffAt ℝ 2 U 0 ∧
        ∀ z (hz : z ∈ S ∩ O),
          (fun t ↦ OAI.Analysis.Normed.Function.Holder.C2Holder.value (U t) ⟨G z,hGS hz.1⟩) =ᶠ[𝓝 0]
            fun t ↦ f (z + t • v)) :
    ∀ v, ℓ v = 0 → ∃ O : Set V, IsOpen O ∧ (0 : V) ∈ O ∧
      ContDiffOn ℝ 2 (constantDirectional f v) (S ∩ O) ∧
      ContDiffOn ℝ 2 (fun z ↦ fderiv ℝ (fderiv ℝ f) z v v) (S ∩ O) := by
  intro v hv
  obtain ⟨O,hO,hzero,U,hU,he⟩ := hcurves v hv
  refine ⟨O,hO,hzero,?_,?_⟩
  · exact first_tangent_contDiffOn_of_parameter_curve hr hreg
      (hU.differentiableAt (by norm_num)) (hG.mono inter_subset_left)
      (fun z hz ↦ hGS hz.1) v (fun z hz ↦ (hf z hz.1).differentiableAt (by norm_num)) he
  · exact diagonal_tangent_contDiffOn_of_parameter_curve hr hreg hU
      (hG.mono inter_subset_left) (fun z hz ↦ hGS hz.1) v (fun z hz ↦ hf z hz.1) he

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem tangent_regularities_add_smooth
    {S : Set V} {f b : V → ℝ} (hf : ∀ x ∈ S, ContDiffAt ℝ 2 f x)
    (hb : ContDiff ℝ 4 b) (v : V)
    (ht : ContDiffOn ℝ 2 (constantDirectional f v) S)
    (htt : ContDiffOn ℝ 2 (fun x ↦ fderiv ℝ (fderiv ℝ f) x v v) S) :
    ContDiffOn ℝ 2 (constantDirectional (fun x ↦ f x + b x) v) S ∧
      ContDiffOn ℝ 2 (fun x ↦ fderiv ℝ (fderiv ℝ (fun y ↦ f y + b y)) x v v) S := by
  have hb1 : ContDiff ℝ 2 (constantDirectional b v) :=
    (hb.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const
  have hb2 : ContDiff ℝ 2 (fun x ↦ fderiv ℝ (fderiv ℝ b) x v v) :=
    (((hb.fderiv_right (m := 3) (by norm_num)).fderiv_right (m := 2) (by norm_num)).clm_apply
      contDiff_const).clm_apply contDiff_const
  constructor
  · apply (ht.add hb1.contDiffOn).congr
    intro x hx
    simp only [constantDirectional]
    change fderiv ℝ (f + b) x v = _
    rw [fderiv_add ((hf x hx).differentiableAt (by norm_num))
      (hb.differentiable (by norm_num) x)]
    rfl
  · apply (htt.add hb2.contDiffOn).congr
    intro x hx
    rw [OAI.Analysis.PDE.Schauder.second_fderiv_add_at (hf x hx) (hb.contDiffAt.of_le (by norm_num))]
    rfl

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1759

noncomputable section WrapFile1941
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace OAI.Analysis.PDE.Dirichlet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def reverseDirections : (vs : List E) → Fin vs.length → E
  | [] => Fin.elim0
  | v :: vs => Fin.snoc (reverseDirections vs) v

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem iteratedConstantDirectional_eq_tensor (vs : List E)
    {f : E → ℝ} (hf : ContDiff ℝ vs.length f) (x : E) :
    iteratedConstantDirectional f vs x =
      iteratedFDeriv ℝ vs.length f x (reverseDirections vs) := by
  induction vs generalizing f with
  | nil =>
      exact (iteratedFDeriv_zero_apply _).symm
  | cons v vs ih =>
      have hd : ContDiff ℝ vs.length (fderiv ℝ f) :=
        hf.fderiv_right (m := vs.length)
          (by simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; exact le_rfl)
      have hg : ContDiff ℝ vs.length (constantDirectional f v) :=
        hd.clm_apply contDiff_const
      rw [iteratedConstantDirectional, ih hg]
      change iteratedFDeriv ℝ vs.length (constantDirectional f v) x (reverseDirections vs) =
        iteratedFDeriv ℝ (vs.length+1) f x (Fin.snoc (reverseDirections vs) v)
      rw [iteratedFDeriv_succ_apply_right]
      simp only [Fin.init_snoc, Fin.snoc_last]
      exact congrArg
        (fun B : ContinuousMultilinearMap ℝ (fun _ : Fin vs.length ↦ E) ℝ ↦
          B (reverseDirections vs))
        ((ContinuousLinearMap.apply ℝ ℝ v).iteratedFDeriv_comp_left
          hd.contDiffAt (i := vs.length) le_rfl)

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem iteratedFDeriv_affine_parameter {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {N : ℕ} {f : E → ℝ} (hf : ContDiff ℝ N f)
    (A : Z →L[ℝ] E) (x : E) (v : Fin N → Z) :
    iteratedFDeriv ℝ N (fun t : Z ↦ f (x+A t)) 0 v =
      iteratedFDeriv ℝ N f x (fun i ↦ A (v i)) := by
  have hs : ContDiff ℝ N (fun y : E ↦ f (x+y)) :=
    hf.comp (contDiff_const.add contDiff_id)
  have he := A.iteratedFDeriv_comp_right hs (0 : Z) (i := N) le_rfl
  have hev := congrArg
    (fun B : ContinuousMultilinearMap ℝ (fun _ : Fin N ↦ Z) ℝ ↦ B v) he
  simpa only [Function.comp_def, map_zero,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_comp_add_left, add_zero] using hev

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1941

noncomputable section WrapFile1764
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

variable {m n : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance curveMooreFirstGroup (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance curveMooreFirstSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance curveMooreSecondGroup (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance curveMooreSecondSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_C4_moore_chart_of_parameter_curves
    [Nontrivial (CoordinateSpace n 4)] {r : (CoordinateSpace n 4) → ℝ} {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hr : ContDiff ℝ 3 r) (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {ψ B₀ : (CoordinateSpace n 4) → ℝ} (hψ : ContDiff ℝ 2 ψ) (hB₀ : ContDiff ℝ ∞ B₀)
    (G : (EuclideanSpace ℝ (Fin m)) → (CoordinateSpace n 4)) (P : (CoordinateSpace n 4) → (EuclideanSpace ℝ (Fin m))) (hG : ContDiff ℝ ∞ G) (hP : ContDiff ℝ ∞ P)
    (load : (CoordinateSpace n 4) → ℝ) (hl : ContDiff ℝ ∞ load)
    (ℓ : (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) (ν : (EuclideanSpace ℝ (Fin m))) (hν : ℓ ν = 1) {R : ℝ} (hR : 0 < R)
    (hGS : MapsTo G ({x | 0 ≤ ℓ x} ∩ ball 0 R) {x | r x ≤ 0})
    (hPG : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ ball 0 R), (fun y ↦ P (G y)) =ᶠ[𝓝 x] id)
    (hGP : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ ball 0 R), (fun y ↦ G (P y)) =ᶠ[𝓝 (G x)] id)
    (hcurves : ∀ v, ℓ v = 0 → ∃ O : Set (EuclideanSpace ℝ (Fin m)), IsOpen O ∧ (0 : (EuclideanSpace ℝ (Fin m))) ∈ O ∧
      ∃ U : ℝ → OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α, ContDiffAt ℝ 2 U 0 ∧
        ∀ z (hz : z ∈ ({x | 0 ≤ ℓ x} ∩ ball 0 R) ∩ O),
          (fun t ↦ OAI.Analysis.Normed.Function.Holder.C2Holder.value (U t) ⟨G z,hGS hz.1⟩) =ᶠ[𝓝 0]
            fun t ↦ ψ (G (z + t • v)) - B₀ (G (z + t • v)))
    (hpos : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ ball 0 R),
      (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ (G x))).PosDef)
    (he : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ ball 0 R),
      OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ (G x)) = load (G x)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ R ∧ ∃ g : (EuclideanSpace ℝ (Fin m)) → ℝ, ContDiff ℝ 4 g ∧
      EqOn g (ψ ∘ G) ({x | 0 ≤ ℓ x} ∩ closedBall 0 ρ) := by
  let f : (EuclideanSpace ℝ (Fin m)) → ℝ := fun x ↦ ψ (G x) - B₀ (G x)
  let b : (EuclideanSpace ℝ (Fin m)) → ℝ := B₀ ∘ G
  have hf : ContDiff ℝ 2 f := (hψ.sub (hB₀.of_le (by simp))).comp (hG.of_le (by simp))
  have hb : ContDiff ℝ 4 b := (hB₀.of_le (by simp)).comp (hG.of_le (by simp))
  have hsum : (fun x ↦ f x + b x) = ψ ∘ G := by
    funext x
    dsimp [f,b]
    ring
  have hlocal := local_tangents_of_parameter_curves hr hreg
    (hG.of_le (by simp)).contDiffOn hGS (fun _ _ ↦ hf.contDiffAt) ℓ hcurves
  apply exists_C4_moore_chart_of_local_tangents hψ G P hG hP load hl ℓ ν hν hR hPG hGP
    _ hpos he
  intro v hv
  obtain ⟨O,hO,hzero,ht,htt⟩ := hlocal v hv
  refine ⟨O,hO,hzero,?_⟩
  have hadd := tangent_regularities_add_smooth (fun _ _ ↦ hf.contDiffAt) hb v ht htt
  simpa only [hsum] using hadd

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1764

noncomputable section WrapFile1760
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance interiorRegularityFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance interiorRegularityFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance interiorRegularitySecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance interiorRegularitySecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffAt_four_of_diagonal_hessian
    {f : E → ℝ} {a : E} (hf : ContDiffAt ℝ 2 f a)
    (hd : ∀ v : E, ContDiffAt ℝ 2 (fun x ↦ fderiv ℝ (fderiv ℝ f) x v v) a) :
    ContDiffAt ℝ 4 f a := by
  have hm (v w : E) : ContDiffAt ℝ 2 (fun x ↦ fderiv ℝ (fderiv ℝ f) x v w) a := by
    have hc : ContDiffAt ℝ 2 (fun x ↦ (1/2 : ℝ) *
        ((fderiv ℝ (fderiv ℝ f) x (v+w) (v+w) - fderiv ℝ (fderiv ℝ f) x v v) -
          fderiv ℝ (fderiv ℝ f) x w w)) a :=
      contDiffAt_const.mul (((hd (v+w)).sub (hd v)).sub (hd w))
    apply hc.congr_of_eventuallyEq
    filter_upwards [hf.eventually (by norm_num)] with x hx
    have hs := (hx.isSymmSndFDerivAt (by norm_num)).eq v w
    simp only [map_add,add_apply]
    linarith
  have hD : ContDiffAt ℝ 2 (fderiv ℝ (fderiv ℝ f)) a := by
    rw [← contDiffWithinAt_univ]
    apply contDiffWithinAt_clm_apply.mpr
    intro v
    apply contDiffWithinAt_clm_apply.mpr
    intro w
    exact (hm v w).contDiffWithinAt
  exact contDiffAt_of_hessian_field (k := 2) hf hD

variable {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffAt_four_of_interior_parameter_curves
    (hΩ : IsOpen Ω) {a : E} (ha : a ∈ Ω)
    {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hcurves : ∀ v : E, ∃ O : Set E, IsOpen O ∧ a ∈ O ∧
      ∃ U : ℝ → OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α, ContDiffAt ℝ 2 U 0 ∧
        ∀ x (hx : x ∈ Ω ∩ O),
          (fun t ↦ OAI.Analysis.Normed.Function.Holder.C2Holder.value (U t) ⟨x,hΩK hx.1⟩) =ᶠ[𝓝 0]
            fun t ↦ f (x + t • v)) :
    ContDiffAt ℝ 4 f a := by
  apply contDiffAt_four_of_diagonal_hessian hf.contDiffAt
  intro v
  obtain ⟨O,hO,haO,U,hU,he⟩ := hcurves v
  obtain ⟨W,hW⟩ := exists_second_tangent_jet_of_parameter_curve hU id
    (fun x (hx : x ∈ Ω ∩ O) ↦ hΩK hx.1) f v (fun _ _ ↦ hf.contDiffAt) he
  have hd := second_tangent_contDiffOn_of_jet hΩ (hΩ.inter hO)
    (G := id) contDiffOn_id (fun x hx ↦ hx.1) v v W hW
  exact (hd a ⟨ha,haO⟩).contDiffAt ((hΩ.inter hO).mem_nhds ⟨ha,haO⟩)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffAt_four_of_interior_geometric_curves
    (hΩ : IsOpen Ω) {a : E} (ha : a ∈ Ω)
    {ψ B : E → ℝ} (hψ : ContDiff ℝ 2 ψ) (hB : ContDiff ℝ 4 B)
    (hcurves : ∀ v : E, ∃ O : Set E, IsOpen O ∧ a ∈ O ∧
      ∃ U : ℝ → OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α, ContDiffAt ℝ 2 U 0 ∧
        ∀ x (hx : x ∈ Ω ∩ O),
          (fun t ↦ OAI.Analysis.Normed.Function.Holder.C2Holder.value (U t) ⟨x,hΩK hx.1⟩) =ᶠ[𝓝 0]
            fun t ↦ ψ (x + t • v) - B (x + t • v)) :
    ContDiffAt ℝ 4 ψ a := by
  have hf := contDiffAt_four_of_interior_parameter_curves hΩ ha
    (hψ.sub (hB.of_le (by norm_num))) hcurves
  have hs := hf.add hB.contDiffAt
  simpa only [sub_add_cancel] using hs

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1760

noncomputable section WrapFile1942
noncomputable section
open Set
open scoped ContDiff
namespace OAI.Analysis.PDE.Dirichlet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem reverseDirections_mem (vs : List E) (i : Fin vs.length) :
    reverseDirections vs i ∈ vs := by
  induction vs with
  | nil => exact Fin.elim0 i
  | cons v vs ih =>
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [reverseDirections, Fin.snoc_last, List.mem_cons, true_or]
      · simpa only [reverseDirections, Fin.snoc_castSucc] using List.mem_cons_of_mem v (ih j)

omit [FiniteDimensional ℝ E] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_iterated_tangent_of_parameter_tensors
    (ℓ : E →L[ℝ] ℝ) {S : Set E} {f : E → ℝ} (vs : List E)
    (hf : ContDiff ℝ vs.length f) (hvs : ∀ v ∈ vs, ℓ v = 0)
    (ht : ∀ v : Fin vs.length → ℓ.ker,
      ContDiffOn ℝ 2 (fun z ↦ iteratedFDeriv ℝ vs.length
        (fun t : ℓ.ker ↦ f (z+(t:E))) 0 v) S) :
    ContDiffOn ℝ 2 (iteratedConstantDirectional f vs) S := by
  let v : Fin vs.length → ℓ.ker := fun i ↦
    ⟨reverseDirections vs i, hvs _ (reverseDirections_mem vs i)⟩
  apply (ht v).congr
  intro z hz
  have he := iteratedFDeriv_affine_parameter hf ℓ.ker.subtypeL z v
  exact (iteratedConstantDirectional_eq_tensor vs hf z).trans he.symm

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1942

noncomputable section WrapFile1943
noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
namespace OAI.Analysis.PDE.Dirichlet

variable {m N : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_contDiff_extension_halfball_at
    (ℓ : (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) (ν : (EuclideanSpace ℝ (Fin m))) (hν : ℓ ν = 1)
    {a : (EuclideanSpace ℝ (Fin m))} (ha : ℓ a = 0) {R : ℝ} (hR : 0 < R) (f : (EuclideanSpace ℝ (Fin m)) → ℝ)
    (hf : ContDiffOn ℝ N f ({x | 0 ≤ ℓ x} ∩ ball a R)) :
    ∃ g : (EuclideanSpace ℝ (Fin m)) → ℝ, ContDiff ℝ N g ∧
      EqOn g f ({x | 0 ≤ ℓ x} ∩ closedBall a (R/2)) := by
  have hs : ContDiffOn ℝ N (fun z : (EuclideanSpace ℝ (Fin m)) ↦ f (a+z)) ({x | 0 ≤ ℓ x} ∩ ball 0 R) := by
    apply hf.comp (contDiff_const.add contDiff_id).contDiffOn
    intro z hz
    constructor
    · simpa only [Set.mem_ofPred_eq, map_add, ha, zero_add, id_eq] using hz.1
    · simpa only [mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero, id_eq] using hz.2
  obtain ⟨g,hg,he⟩ := OAI.Analysis.Calculus.FiniteExtension.exists_contDiff_extension_halfball ℓ ν hν hR _ hs
  refine ⟨fun x ↦ g (x-a), hg.comp (contDiff_id.sub contDiff_const), ?_⟩
  intro x hx
  have hsub : x-a ∈ {z | 0 ≤ ℓ z} ∩ closedBall 0 (R/2) := by
    constructor
    · simpa only [Set.mem_ofPred_eq, map_sub, ha, sub_zero] using hx.1
    · simpa only [mem_closedBall, dist_eq_norm, sub_zero] using hx.2
  change g (x-a) = f x
  rw [he hsub]
  simp only [← add_sub_assoc, add_sub_cancel_left]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem tangent_parameter_tensors_congr
    (ℓ : (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) {a : (EuclideanSpace ℝ (Fin m))} {R : ℝ} {f g : (EuclideanSpace ℝ (Fin m)) → ℝ}
    (he : EqOn g f ({x | 0 ≤ ℓ x} ∩ ball a R))
    {x : (EuclideanSpace ℝ (Fin m))} (hx : x ∈ {x | 0 ≤ ℓ x} ∩ ball a R)
    (N : ℕ) (v : Fin N → ℓ.ker) :
    iteratedFDeriv ℝ N (fun t : ℓ.ker ↦ g (x+(t:(EuclideanSpace ℝ (Fin m))))) 0 v =
      iteratedFDeriv ℝ N (fun t : ℓ.ker ↦ f (x+(t:(EuclideanSpace ℝ (Fin m))))) 0 v := by
  have hgerm : (fun t : ℓ.ker ↦ g (x+(t:(EuclideanSpace ℝ (Fin m))))) =ᶠ[𝓝 0]
      (fun t : ℓ.ker ↦ f (x+(t:(EuclideanSpace ℝ (Fin m))))) := by
    have hc : Continuous (fun t : ℓ.ker ↦ x+(t:(EuclideanSpace ℝ (Fin m)))) :=
      continuous_const.add continuous_subtype_val
    have hb : ∀ᶠ t : ℓ.ker in 𝓝 0, x+(t:(EuclideanSpace ℝ (Fin m))) ∈ ball a R := by
      apply hc.continuousAt.eventually_mem
      simpa only [ZeroMemClass.coe_zero, add_zero] using isOpen_ball.mem_nhds hx.2
    filter_upwards [hb] with t ht
    apply he
    refine ⟨?_,ht⟩
    change 0 ≤ ℓ (x+(t:(EuclideanSpace ℝ (Fin m))))
    rw [map_add, show ℓ (t:(EuclideanSpace ℝ (Fin m))) = 0 from t.property, add_zero]
    exact hx.1
  exact congrArg
    (fun B : ContinuousMultilinearMap ℝ (fun _ : Fin N ↦ ℓ.ker) ℝ ↦ B v)
    ((hgerm.iteratedFDeriv ℝ N).eq_of_nhds)

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1943

noncomputable section WrapFile1944
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fixedBootstrapFirstGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fixedBootstrapFirstSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fixedBootstrapSecondGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fixedBootstrapSecondSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffWithinAt_higher_at_boundary (k : ℕ)
    (F : NonlinearJet (EuclideanSpace ℝ (Fin m)) → ℝ) (hF : ContDiff ℝ (k+1) F)
    (ℓ : (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) (ν : (EuclideanSpace ℝ (Fin m))) (hν : ℓ ν = 1)
    {O : Set (EuclideanSpace ℝ (Fin m))} (hO : IsOpen O) {a : (EuclideanSpace ℝ (Fin m))} (ha : a ∈ O) (hℓa : ℓ a = 0)
    {f : (EuclideanSpace ℝ (Fin m)) → ℝ} (hf : ContDiff ℝ 2 f)
    (hh : ContDiffOn ℝ (k+2) f ({x | 0 ≤ ℓ x} ∩ O))
    (ht : ∀ v : Fin (k+1) → ℓ.ker, ContDiffOn ℝ 2
      (fun z ↦ iteratedFDeriv ℝ (k+1) (fun t : ℓ.ker ↦ f (z+(t:(EuclideanSpace ℝ (Fin m))))) 0 v)
      ({x | 0 ≤ ℓ x} ∩ O))
    (he : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ O), F (nonlinearTwoJet f x) = 0)
    (hell : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ O),
      fderiv ℝ F (nonlinearTwoJet f x) (0,ℓ.smulRight ℓ) ≠ 0) :
    ContDiffWithinAt ℝ (k+3) f ({x | 0 ≤ ℓ x} ∩ O) a := by
  obtain ⟨R,hR,hRO⟩ := Metric.isOpen_iff.mp hO a ha
  have hRS : {x | 0 ≤ ℓ x} ∩ ball a R ⊆ {x | 0 ≤ ℓ x} ∩ O :=
    fun x hx ↦ ⟨hx.1,hRO hx.2⟩
  obtain ⟨g,hg,hgf⟩ := exists_contDiff_extension_halfball_at ℓ ν hν hℓa hR f (hh.mono hRS)
  let T : Set (EuclideanSpace ℝ (Fin m)) := {x | 0 ≤ ℓ x} ∩ ball a (R/2)
  have hTS : T ⊆ {x | 0 ≤ ℓ x} ∩ O := fun x hx ↦
    hRS ⟨hx.1,ball_subset_ball (by linarith) hx.2⟩
  have hT : UniqueDiffOn ℝ T :=
    (OAI.Analysis.Calculus.FiniteExtension.uniqueDiffOn_positive_halfspace ℓ ν hν).inter isOpen_ball
  have h0 : EqOn g f T := fun x hx ↦ hgf ⟨hx.1,ball_subset_closedBall hx.2⟩
  have hg2 : ContDiff ℝ 2 g := hg.of_le (by exact_mod_cast (by omega : 2 ≤ k+2))
  have h1 : EqOn (fderiv ℝ g) (fderiv ℝ f) T := eqOn_fderiv_of_uniqueDiff hT h0
    (fun x _ ↦ hf.differentiable (by norm_num) x)
    (fun x _ ↦ hg2.differentiable (by norm_num) x)
  have h2 : EqOn (fderiv ℝ (fderiv ℝ g)) (fderiv ℝ (fderiv ℝ f)) T :=
    eqOn_fderiv_of_uniqueDiff hT h1
      (fun x _ ↦ (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x)
      (fun x _ ↦ (hg2.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x)
  have hjet (x : (EuclideanSpace ℝ (Fin m))) (hx : x ∈ T) : nonlinearTwoJet g x = nonlinearTwoJet f x := by
    simp only [nonlinearTwoJet,h1 hx,h2 hx]
  have htensor (v : Fin (k+1) → ℓ.ker) : ContDiffOn ℝ 2
      (fun z ↦ iteratedFDeriv ℝ (k+1) (fun t : ℓ.ker ↦ g (z+(t:(EuclideanSpace ℝ (Fin m))))) 0 v) T := by
    apply ((ht v).mono hTS).congr
    intro z hz
    exact tangent_parameter_tensors_congr ℓ h0 hz (k+1) v
  have hgup : ContDiffOn ℝ (k+3) g T := by
    apply contDiffOn_higher_of_iterated_tangents k F hF ℓ ν hν hT hg
    · intro vs hlen hvs
      apply contDiffOn_iterated_tangent_of_parameter_tensors ℓ vs
        (hg.of_le (by rw [hlen]; exact_mod_cast (by omega : k+1 ≤ k+2))) hvs
      intro v
      have hall : ∀ (N : ℕ), N = k+1 → ∀ w : Fin N → ℓ.ker,
          ContDiffOn ℝ 2 (fun z ↦ iteratedFDeriv ℝ N
            (fun t : ℓ.ker ↦ g (z+(t:(EuclideanSpace ℝ (Fin m))))) 0 w) T := by
        intro N hN
        subst N
        exact htensor
      exact hall vs.length hlen v
    · exact fun x hx ↦ by rw [hjet x hx]; exact he x (hTS hx)
    · exact fun x hx ↦ by rw [hjet x hx]; exact hell x (hTS hx)
  have haT : a ∈ T := ⟨by simp only [Set.mem_ofPred_eq,hℓa,le_refl],mem_ball_self (half_pos hR)⟩
  have hfup : ContDiffWithinAt ℝ (k+3) f T a :=
    (hgup a haT).congr (fun x hx ↦ (h0 hx).symm) (h0 haT).symm
  apply hfup.mono_of_mem_nhdsWithin
  have hhalf : {x | 0 ≤ ℓ x} ∈ 𝓝[{x | 0 ≤ ℓ x} ∩ O] a :=
    Filter.mem_of_superset self_mem_nhdsWithin inter_subset_left
  exact Filter.inter_mem hhalf (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds a (half_pos hR)))

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1944

noncomputable section WrapFile1945
noncomputable section
open Set
open scoped ContDiff
namespace OAI.Analysis.PDE.Dirichlet

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fixedSmoothFirstGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fixedSmoothFirstSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fixedSmoothSecondGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fixedSmoothSecondSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_infty_halfspace_of_mixed_tangents
    (F : NonlinearJet (EuclideanSpace ℝ (Fin m)) → ℝ) (hF : ContDiff ℝ ∞ F)
    (ℓ : (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) (ν : (EuclideanSpace ℝ (Fin m))) (hν : ℓ ν = 1)
    {O : Set (EuclideanSpace ℝ (Fin m))} (hO : IsOpen O) {f : (EuclideanSpace ℝ (Fin m)) → ℝ} (hf : ContDiff ℝ 2 f)
    (hi : ∀ x ∈ O, 0 < ℓ x → ContDiffAt ℝ ∞ f x)
    (ht : ∀ (N : ℕ) (v : Fin N → ℓ.ker), ContDiffOn ℝ 2
      (fun z ↦ iteratedFDeriv ℝ N (fun t : ℓ.ker ↦ f (z+(t:(EuclideanSpace ℝ (Fin m))))) 0 v)
      ({x | 0 ≤ ℓ x} ∩ O))
    (he : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ O), F (nonlinearTwoJet f x) = 0)
    (hell : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ O),
      fderiv ℝ F (nonlinearTwoJet f x) (0,ℓ.smulRight ℓ) ≠ 0) :
    ContDiffOn ℝ ∞ f ({x | 0 ≤ ℓ x} ∩ O) := by
  have hall : ∀ k : ℕ, ContDiffOn ℝ (k+2) f ({x | 0 ≤ ℓ x} ∩ O) := by
    intro k
    induction k with
    | zero => exact hf.contDiffOn
    | succ k ih =>
        intro x hx
        by_cases hx0 : ℓ x = 0
        · have h := contDiffWithinAt_higher_at_boundary k F (hF.of_le (by simp))
            ℓ ν hν hO hx.2 hx0 hf ih (ht (k+1)) he hell
          convert h using 1 ; norm_num [Nat.succ_eq_add_one, add_assoc]
        · have hpos : 0 < ℓ x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
          exact ((hi x hx.2 hpos).of_le (by simp)).contDiffWithinAt
  rw [contDiffOn_infty]
  intro N
  exact (hall N).of_le (by exact_mod_cast (by omega : N ≤ N+2))

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1945
