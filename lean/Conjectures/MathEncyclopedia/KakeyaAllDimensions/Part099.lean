import Mathlib.Analysis.Analytic.IsolatedZeros
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part087
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part091
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part092
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part093

noncomputable section WrapFile1812
noncomputable section
open Set Filter
open scoped Topology
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder

variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype I]
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance doubleHolder1Group : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance doubleHolder1Space : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance doubleHolder2Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance doubleHolder2Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance doubleHolder3Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance doubleHolder3Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance doubleHolder4Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance doubleHolder4Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def HasDoubleFieldHolderBound (K : Set E) (α : ℝ) (u : E → ℝ)
    (T W : E → E) (M : ℝ) : Prop :=
  ∃ H : OAI.Analysis.Normed.Function.Holder.HolderMap K (E →L[ℝ] E →L[ℝ] ℝ) α,
    (∀ x : K, OAI.Analysis.Normed.Function.Holder.HolderMap.value H x =
      fderiv ℝ (fderiv ℝ (fieldDerivative (fieldDerivative u T) W)) x) ∧ ‖H‖ ≤ M

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasDoubleFieldHolderBound_of_C2Holder
    {Ω K : Set E} {hΩK : Ω ⊆ K} {α M : ℝ} {u : E → ℝ} {T W : E → E}
    (U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) (hUn : ‖U‖ ≤ M)
    (hU : ∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x =
      fderiv ℝ (fderiv ℝ (fieldDerivative (fieldDerivative u T) W)) x) :
    HasDoubleFieldHolderBound K α u T W M := by
  refine ⟨U.val.2.2,hU,?_⟩
  exact ((le_max_right _ _).trans (le_max_right _ _)).trans hUn

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem double_field_constant_germ {u : E → ℝ} {T W : E → E} {v w x : E}
    (hT : T =ᶠ[𝓝 x] fun _ => v) (hW : W =ᶠ[𝓝 x] fun _ => w) :
    fieldDerivative (fieldDerivative u T) W =ᶠ[𝓝 x]
      OAI.Analysis.PDE.Dirichlet.directionalDerivative (OAI.Analysis.PDE.Dirichlet.directionalDerivative u v) w := by
  have he : fieldDerivative u T =ᶠ[𝓝 x] OAI.Analysis.PDE.Dirichlet.directionalDerivative u v := by
    filter_upwards [hT] with y hy
    change fderiv ℝ u y (T y) = fderiv ℝ u y v
    rw [hy]
  filter_upwards [he.eventuallyEq_nhds,hW] with y hy hw
  change fderiv ℝ (fieldDerivative u T) y (W y) =
    fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u v) y w
  rw [hy.fderiv_eq,hw]

omit [FiniteDimensional ℝ E] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_fourth_holder_of_double_derivatives
    (b : OrthonormalBasis I ℝ E) {S : Set E} {α M : ℝ}
    (hα : 0 ≤ α) (hM : 0 ≤ M) (u : E → ℝ) (hu : ContDiff ℝ 4 u)
    (B : I × I → OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] ℝ) α)
    (hB : ∀ i j (x : S), OAI.Analysis.Normed.Function.Holder.HolderMap.value (B (i,j)) x =
      fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (b i)) (b j))) x)
    (hBn : ∀ p, ‖B p‖ ≤ M) :
    HasFourthHolderBound S α u ((Fintype.card I : ℝ)^4*M) := by
  have h₁ : ContDiff ℝ 3 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have h₂ : ContDiff ℝ 2 (fderiv ℝ (fderiv ℝ u)) := h₁.fderiv_right (by norm_num)
  have h₃ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) := h₂.fderiv_right (by norm_num)
  apply exists_quadrilinear_holder_of_coordinates b hα hM _
    ((h₃.continuous_fderiv one_ne_zero).comp continuous_subtype_val)
    (fun i j k l => holderEvaluate (holderEvaluate (B (i,j)) (b k)) (b l))
  · intro i j k l
    exact (holderEvaluate_norm_le _ (b.norm_eq_one l).le).trans
      ((holderEvaluate_norm_le _ (b.norm_eq_one k).le).trans (hBn (i,j)))
  · intro i j k l x
    rw [value_holderEvaluate,value_holderEvaluate,hB,Function.comp_apply,
      fourth_derivative_directional_third u hu,
      OAI.Analysis.PDE.Nonlinear.third_derivative_directional_hessian _
        (OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative hu (by norm_num) _)]

omit [FiniteDimensional ℝ E] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fourth_holder_of_constant_field_germs
    (b : OrthonormalBasis I ℝ E) {K S : Set E} (hSK : S ⊆ K) {α M : ℝ}
    (hα : 0 ≤ α) (hM : 0 ≤ M) (u : E → ℝ) (hu : ContDiff ℝ 4 u)
    (T : I → E → E)
    (hT : ∀ i (x : S), T i =ᶠ[𝓝 (x : E)] fun _ => b i)
    (hB : ∀ i j, HasDoubleFieldHolderBound K α u (T i) (T j) M) :
    HasFourthHolderBound S α u ((Fintype.card I : ℝ)^4*M) := by
  classical
  have hh (p : I × I) := hB p.1 p.2
  choose B hBv hBn using hh
  let ι : S → K := fun x => ⟨x,hSK x.property⟩
  have hι : Isometry ι := by
    apply isometry_iff_dist_eq.mpr
    intro x y
    rfl
  let B' (p : I × I) := OAI.Analysis.PDE.Schauder.holderIsometricPullback hα ι hι (B p)
  apply exists_fourth_holder_of_double_derivatives b hα hM u hu B'
  · intro i j x
    change OAI.Analysis.Normed.Function.Holder.HolderMap.value (B (i,j)) (ι x) = _
    rw [hBv]
    exact (double_field_constant_germ (hT i x) (hT j x)).fderiv.fderiv_eq
  · intro p
    exact (OAI.Analysis.PDE.Schauder.norm_holderIsometricPullback_le hα ι hι (B p)).trans (hBn p)

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1812

noncomputable section WrapFile1815
noncomputable section
open Set Filter Metric Module
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.PDE.Elliptic OAI.Analysis.Calculus.SmoothExtension

variable {E P V ι Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def UniformPeriodicDoubleFieldBounds (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    (r : E → ℝ) (α : ℝ) (u : Z → E → ℝ) : Prop :=
  ∀ T W : E → E, ContDiff ℝ ∞ T → ContDiff ℝ ∞ W →
    LatticePeriodic e lat T → LatticePeriodic e lat W →
    (∀ x, r x = 0 → fderiv ℝ r x (T x) = 0) →
    (∀ x, r x = 0 → fderiv ℝ r x (W x) = 0) →
    ∃ M > 0, ∀ z, OAI.Analysis.PDE.Elliptic.HasDoubleFieldHolderBound {x | r x ≤ 0} α (u z) T W M

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem UniformPeriodicDoubleFieldBounds.interior_fourth_bound
    {e : E ≃L[ℝ] P × V} {lat : Basis ι ℝ P} {r : E → ℝ} {α : ℝ}
    {u : Z → E → ℝ} (h : UniformPeriodicDoubleFieldBounds e lat r α u)
    (hr : Continuous r) (hrp : LatticePeriodic e lat r)
    (hα : 0 ≤ α) (hu : ∀ z, ContDiff ℝ 4 (u z)) {a : E} (ha : r a < 0) :
    ∃ ρ > 0, ∃ C > 0, ∀ z,
      OAI.Analysis.PDE.Elliptic.HasFourthHolderBound (closedBall a ρ ∩ {x | r x ≤ 0}) α (u z) C := by
  classical
  let b := stdOrthonormalBasis ℝ E
  obtain ⟨ρ,hρ,T,hball,hT,hTp,hTtan,hTg⟩ :=
    OAI.Analysis.Calculus.SmoothExtension.exists_interior_periodic_constant_fields e lat hr hrp ha (fun i => b i)
  have hb (p : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E)) :=
    h (T p.1) (T p.2) (hT p.1) (hT p.2) (hTp p.1) (hTp p.2) (hTtan p.1) (hTtan p.2)
  choose M hM hMb using hb
  let N := (∑ p, M p)+1
  have hsum : 0 ≤ ∑ p, M p := Finset.sum_nonneg (fun p _ => (hM p).le)
  have hN : 0 ≤ N := by dsimp [N]; linarith
  have hMN (p) : M p ≤ N := by
    have hle : M p ≤ ∑ q, M q :=
      Finset.single_le_sum (fun q _ => (hM q).le) (Finset.mem_univ p)
    dsimp [N]
    linarith
  let C := (Module.finrank ℝ E : ℝ)^4*N+1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨ρ,hρ,C,hC,?_⟩
  intro z
  have hlocal : OAI.Analysis.PDE.Elliptic.HasFourthHolderBound (closedBall a ρ ∩ {x | r x ≤ 0}) α (u z)
      ((Module.finrank ℝ E : ℝ)^4*N) := by
    suffices H : OAI.Analysis.PDE.Elliptic.HasFourthHolderBound (closedBall a ρ ∩ {x | r x ≤ 0}) α (u z)
        ((Fintype.card (Fin (Module.finrank ℝ E)) : ℝ)^4*N) by
      simpa only [Fintype.card_fin] using H
    apply OAI.Analysis.PDE.Elliptic.fourth_holder_of_constant_field_germs b
      (K := {x | r x ≤ 0}) (S := closedBall a ρ ∩ {x | r x ≤ 0})
      (fun x hx => hx.2) hα hN (u z) (hu z) T
    · intro i x
      exact hTg i x x.property.1
    · intro i j
      obtain ⟨B,hB,hBn⟩ := hMb (i,j) z
      exact ⟨B,hB,hBn.trans (hMN (i,j))⟩
  exact hlocal.mono (by dsimp [C]; linarith)

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1815

noncomputable section WrapFile0530
open OAI.Analysis.Fourier.Wave

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration
open scoped RealInnerProductSpace

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def angularChartAxis {d : ℕ} (c : Fin d → ℝ) : Space (d + 1) :=
  WithLp.toLp 2 (Fin.cases 1 c)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem angularChartAxis_zero {d : ℕ} (c : Fin d → ℝ) :
    angularChartAxis c 0 = 1 := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem angularChartAxis_succ {d : ℕ} (c : Fin d → ℝ) (i : Fin d) :
    angularChartAxis c i.succ = c i := by simp [angularChartAxis]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem angularChartAxis_norm_ge_one {d : ℕ} (c : Fin d → ℝ) :
    1 ≤ ‖angularChartAxis c‖ := by
  simpa using PiLp.norm_apply_le (angularChartAxis c) 0

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def angularChartRotation {d : ℕ} (c : Fin d → ℝ) :
    Space (d + 1) ≃ₗᵢ[ℝ] Space (d + 1) :=
  Submodule.reflection (ℝ ∙ (angularChartAxis c -
    ‖angularChartAxis c‖ • EuclideanSpace.single 0 1))ᗮ

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem angularChartRotation_axis {d : ℕ} (c : Fin d → ℝ) :
    angularChartRotation c (angularChartAxis c) =
      ‖angularChartAxis c‖ • EuclideanSpace.single 0 1 := by
  apply Submodule.reflection_sub
  simp [norm_smul]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem euclidean_norm_le_sum_abs {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : EuclideanSpace ℝ ι) : ‖x‖ ≤ ∑ i, |x i| := by
  have he : (∑ i, EuclideanSpace.single i (x i)) = x := by
    ext j
    simp
  calc
    ‖x‖ = ‖∑ i, EuclideanSpace.single i (x i)‖ := congrArg norm he.symm
    _ ≤ ∑ i, ‖EuclideanSpace.single i (x i)‖ := norm_sum_le _ _
    _ = ∑ i, |x i| := by simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem angular_chart_residual_bound {d : ℕ} {γ : ℝ} (_ : 0 ≤ γ)
    (c : Fin d → ℝ) {ξ : Space (d + 1)} (_ : 0 ≤ ξ 0)
    (hw : ∀ i : Fin d, |ξ i.succ - c i * ξ 0| ≤ γ * ξ 0) :
    ‖ξ - ξ 0 • angularChartAxis c‖ ≤ (d : ℝ) * γ * ξ 0 := by
  calc
    ‖ξ - ξ 0 • angularChartAxis c‖ ≤
        ∑ i : Fin (d + 1), |(ξ - ξ 0 • angularChartAxis c) i| :=
      euclidean_norm_le_sum_abs _
    _ = ∑ i : Fin d, |ξ i.succ - c i * ξ 0| := by
      rw [Fin.sum_univ_succ]
      simp [mul_comm]
    _ ≤ ∑ _ : Fin d, γ * ξ 0 := Finset.sum_le_sum (fun i _ => hw i)
    _ = (d : ℝ) * γ * ξ 0 := by simp; ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem angular_chart_rotated_residual_bound {d : ℕ} {γ : ℝ} (hγ : 0 ≤ γ)
    (c : Fin d → ℝ) {ξ : Space (d + 1)} (hξ : 0 ≤ ξ 0)
    (hw : ∀ i : Fin d, |ξ i.succ - c i * ξ 0| ≤ γ * ξ 0) :
    ‖angularChartRotation c ξ -
      (ξ 0 * ‖angularChartAxis c‖) • EuclideanSpace.single 0 1‖ ≤
        (d : ℝ) * γ * ξ 0 := by
  have he : angularChartRotation c (ξ - ξ 0 • angularChartAxis c) =
      angularChartRotation c ξ -
        (ξ 0 * ‖angularChartAxis c‖) • EuclideanSpace.single 0 1 := by
    rw [map_sub, map_smul, angularChartRotation_axis, smul_smul]
  rw [← he, (angularChartRotation c).norm_map]
  exact angular_chart_residual_bound hγ c hξ hw

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem angular_chart_positive_rotated_axis {d : ℕ} {γ : ℝ} (hγ : 0 ≤ γ)
    (hsmall : (d : ℝ) * γ ≤ 1 / 2)
    (c : Fin d → ℝ) {ξ : Space (d + 1)} (hξ : 0 ≤ ξ 0)
    (hw : ∀ i : Fin d, |ξ i.succ - c i * ξ 0| ≤ γ * ξ 0) :
    ξ 0 / 2 ≤ angularChartRotation c ξ 0 := by
  have hr := angular_chart_rotated_residual_bound hγ c hξ hw
  have hc := PiLp.norm_apply_le (angularChartRotation c ξ -
      (ξ 0 * ‖angularChartAxis c‖) • EuclideanSpace.single 0 1) 0
  have hc' : |angularChartRotation c ξ 0 - ξ 0 * ‖angularChartAxis c‖| ≤
      (d : ℝ) * γ * ξ 0 := by
    simpa using hc.trans hr
  have haxis := mul_le_mul_of_nonneg_left (angularChartAxis_norm_ge_one c) hξ
  have hsize := mul_le_mul_of_nonneg_right hsmall hξ
  have hlo := (abs_le.mp hc').1
  nlinarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_transverseFrequency_le {d : ℕ} (η : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    ‖OAI.Analysis.PDE.Concentration.transverseFrequency η‖ ≤ ‖η‖ := by
  have ht : ‖OAI.Analysis.PDE.Concentration.transverseFrequency η‖ ^ 2 = ∑ i : Fin d, η (some i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    apply Finset.sum_congr rfl
    intro i hi
    simp [OAI.Analysis.PDE.Concentration.transverseFrequency, Complex.norm_real]
  have hη : ‖η‖ ^ 2 = η none ^ 2 + ∑ i : Fin d, η (some i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_option]
    simp
  nlinarith [sq_nonneg (η none), norm_nonneg η, norm_nonneg (OAI.Analysis.PDE.Concentration.transverseFrequency η)]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_transverse_rotated_chart_le {d : ℕ} {γ : ℝ} (hγ : 0 ≤ γ)
    (c : Fin d → ℝ) {ξ : Space (d + 1)} (hξ : 0 ≤ ξ 0)
    (hw : ∀ i : Fin d, |ξ i.succ - c i * ξ 0| ≤ γ * ξ 0) :
    ‖OAI.Analysis.PDE.Concentration.transverseFrequency ((OAI.Analysis.PDE.Concentration.spatialFinIsometry d).symm (angularChartRotation c ξ))‖ ≤
      (d : ℝ) * γ * ξ 0 := by
  let v := angularChartRotation c ξ -
      (ξ 0 * ‖angularChartAxis c‖) • EuclideanSpace.single 0 1
  have he : OAI.Analysis.PDE.Concentration.transverseFrequency ((OAI.Analysis.PDE.Concentration.spatialFinIsometry d).symm v) =
      OAI.Analysis.PDE.Concentration.transverseFrequency ((OAI.Analysis.PDE.Concentration.spatialFinIsometry d).symm (angularChartRotation c ξ)) := by
    ext i
    simp [OAI.Analysis.PDE.Concentration.transverseFrequency, OAI.Analysis.PDE.Concentration.spatialFinIsometry_symm_apply, v]
  rw [← he]
  exact (norm_transverseFrequency_le _).trans
    (by rw [(OAI.Analysis.PDE.Concentration.spatialFinIsometry d).symm.norm_map];
        exact angular_chart_rotated_residual_bound hγ c hξ hw)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem angular_chart_gaussian_velocity_bound {d : ℕ} {γ : ℝ} (hγ : 0 ≤ γ)
    (hsmall : (d : ℝ) * γ ≤ 1 / 2)
    (c : Fin d → ℝ) {ξ : Space (d + 1)} (hξ : 0 < ξ 0)
    (hw : ∀ i : Fin d, |ξ i.succ - c i * ξ 0| ≤ γ * ξ 0) :
    let η := (OAI.Analysis.PDE.Concentration.spatialFinIsometry d).symm (angularChartRotation c ξ)
    0 < OAI.Analysis.PDE.Concentration.gaussianFrequencyK η ∧ ‖OAI.Analysis.PDE.Concentration.gaussianVelocity η‖ ≤ 4 * d * γ := by
  dsimp only
  let η := (OAI.Analysis.PDE.Concentration.spatialFinIsometry d).symm (angularChartRotation c ξ)
  have hη0 : ξ 0 / 2 ≤ η none := by
    simpa [η, OAI.Analysis.PDE.Concentration.spatialFinIsometry_symm_apply] using
      angular_chart_positive_rotated_axis hγ hsmall c hξ.le hw
  have hsqrt0 : 0 < Real.sqrt 2 := by positivity
  have hsqrt2 : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hk : ξ 0 / 4 ≤ OAI.Analysis.PDE.Concentration.gaussianFrequencyK η := by
    rw [OAI.Analysis.PDE.Concentration.gaussianFrequencyK, le_div_iff₀ hsqrt0]
    have hh := mul_le_mul_of_nonneg_left hsqrt2 (show 0 ≤ ξ 0 / 4 by positivity)
    nlinarith [norm_nonneg η]
  have hk0 : 0 < OAI.Analysis.PDE.Concentration.gaussianFrequencyK η := lt_of_lt_of_le (by positivity) hk
  refine ⟨hk0, ?_⟩
  change ‖(OAI.Analysis.PDE.Concentration.gaussianFrequencyK η)⁻¹ • OAI.Analysis.PDE.Concentration.transverseFrequency η‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hk0), ← div_eq_inv_mul]
  apply (div_le_iff₀ hk0).mpr
  have ht := norm_transverse_rotated_chart_le hγ c hξ.le hw
  change ‖OAI.Analysis.PDE.Concentration.transverseFrequency η‖ ≤ (d : ℝ) * γ * ξ 0 at ht
  have hh := mul_le_mul_of_nonneg_left hk (show 0 ≤ 4 * (d : ℝ) * γ by positivity)
  nlinarith

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile0530

noncomputable section WrapFile0531
open OAI.Analysis.Fourier.Wave

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration
open scoped ContDiff ENNReal FourierTransform

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_fourierInv_comp_smooth {n : ℕ} {φ : Space n → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (R : Space n ≃L[ℝ] Space n) :
    eLpNorm (𝓕⁻ (φ ∘ R)) 1 volume = eLpNorm (𝓕⁻ φ) 1 volume := by
  apply eLpNorm_fourierInv_comp_linearEquiv R φ
  have he : ((𝓕⁻ (hc.toSchwartzMap hφ) : SchwartzMap (Space n) ℂ) : Space n → ℂ) =
      𝓕⁻ φ := by rw [SchwartzMap.fourierInv_coe]; rfl
  rw [← he]
  exact (𝓕⁻ (hc.toSchwartzMap hφ)).continuous.measurable

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem finite_positive_lower_bound {ι : Type*} [Fintype ι] (a : ι → ℝ)
    (ha : ∀ i, 0 < a i) : ∃ ε : ℝ, 0 < ε ∧ ∀ i, ε ≤ a i := by
  classical
  have h (s : Finset ι) : ∃ ε : ℝ, 0 < ε ∧ ∀ i ∈ s, ε ≤ a i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, by norm_num, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨ε, hε, hεs⟩ := ih
      refine ⟨min ε (a i), lt_min hε (ha i), ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hjs
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hεs j hjs)
  obtain ⟨ε, hε, hεall⟩ := h Finset.univ
  exact ⟨ε, hε, fun i => hεall i (Finset.mem_univ i)⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def angularPacketCompact (d : ℕ) (ε B : ℝ) : Set (OAI.Analysis.Calculus.Current.SpatialSpace d) :=
  {η | ‖η‖ ≤ B ∧ ε ≤ η none ∧
    ‖OAI.Analysis.PDE.Concentration.transverseFrequency η‖ ≤ OAI.Analysis.PDE.Concentration.gaussianFrequencyK η / 40}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem isCompact_angularPacketCompact (d : ℕ) (ε B : ℝ) :
    IsCompact (angularPacketCompact d ε B) := by
  apply (isCompact_closedBall (0 : OAI.Analysis.Calculus.Current.SpatialSpace d) B).of_isClosed_subset
  · exact (isClosed_le continuous_norm continuous_const).inter
      ((isClosed_le continuous_const (EuclideanSpace.proj none).continuous).inter
        (isClosed_le (OAI.Analysis.PDE.Concentration.transverseFrequency.continuous.norm)
          (OAI.Analysis.PDE.Concentration.continuous_gaussianFrequencyK.div_const 40)))
  · intro η hη
    simpa only [Metric.mem_closedBall, dist_zero_right] using hη.1

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem angularPacketCompact_positive {d : ℕ} {ε B : ℝ} (hε : 0 < ε)
    {η : OAI.Analysis.Calculus.Current.SpatialSpace d} (hη : η ∈ angularPacketCompact d ε B) :
    0 < OAI.Analysis.PDE.Concentration.gaussianFrequencyK η := by
  change 0 < (η none + ‖η‖) / Real.sqrt 2
  exact div_pos (add_pos_of_pos_of_nonneg (hε.trans_le hη.2.1) (norm_nonneg _)) (by positivity)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem angularPacketCompact_velocity {d : ℕ} {ε B : ℝ} (hε : 0 < ε)
    {η : OAI.Analysis.Calculus.Current.SpatialSpace d} (hη : η ∈ angularPacketCompact d ε B) :
    ‖OAI.Analysis.PDE.Concentration.gaussianVelocity η‖ ≤ 1 / 40 := by
  have hk := angularPacketCompact_positive hε hη
  rw [OAI.Analysis.PDE.Concentration.gaussianVelocity, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hk),
    ← div_eq_inv_mul]
  apply (div_le_iff₀ hk).mpr
  simpa only [div_eq_mul_inv, one_mul, mul_comm] using hη.2.2

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mem_angularPacketCompact {d : ℕ} {ε B : ℝ} {η : OAI.Analysis.Calculus.Current.SpatialSpace d}
    (hB : ‖η‖ ≤ B) (hε : ε ≤ η none) (hk : 0 < OAI.Analysis.PDE.Concentration.gaussianFrequencyK η)
    (hv : ‖OAI.Analysis.PDE.Concentration.gaussianVelocity η‖ ≤ 1 / 40) :
    η ∈ angularPacketCompact d ε B := by
  refine ⟨hB, hε, ?_⟩
  rw [OAI.Analysis.PDE.Concentration.gaussianVelocity, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hk),
    ← div_eq_inv_mul] at hv
  simpa only [div_eq_mul_inv, one_mul, mul_comm] using (div_le_iff₀ hk).mp hv

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile0531

noncomputable section WrapFile0532
open OAI.Analysis.Fourier.Wave

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter MeasureTheory
open scoped ContDiff Topology FourierTransform ENNReal

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem capWaveFamily_common_support {d : ℕ} {b : Space (d+1) → ℂ}
    {B : ℝ} (hs : ∀ ξ ∈ tsupport b, ξ 0 ≠ 0 ∧ |ξ 0| ≤ B) :
    tsupport (capWaveFamily b) ⊆ Set.univ ×ˢ
      (WithLp.toLp 2 '' Set.Icc (fun _ : Fin (d+1) => -B) (fun _ => B)) := by
  intro p hp
  have hx : p ∈ tsupport (fun q : (ℝ × (ℝ × (Fin d → ℝ))) × Space (d+1) =>
      angularChartFamily b (q.1.2,q.2)) := tsupport_mul_subset_left hp
  have hpre := tsupport_comp_subset_preimage (angularChartFamily b)
    (continuous_fst.snd.prodMk continuous_snd) hx
  exact ⟨trivial,(angularChartFamily_common_support hs hpre).2⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem waveAmplitude_chart_rescale {d : ℕ} {b : Space (d+1) → ℂ}
    {a : ℝ} (ha : 0 < a) (hs : ∀ ξ ∈ tsupport b, a ≤ ξ 0)
    {γ : ℝ} (hγ : γ ≠ 0) (c : Fin d → ℝ) (T : ℝ) :
    (waveAmplitude (angularChartSymbol b γ c) (γ^2) T ∘ angularChartLinearEquiv γ hγ c) =
      fun ξ => Complex.exp (-Complex.I*((T/γ^2)*capLinearPhase γ c ξ : ℝ))*
        capWaveFamily b ((T,γ,c),ξ) := by
  have hb0 : ∀ ξ, ξ 0 = 0 → b ξ = 0 := by
    intro ξ hξ
    by_contra hh
    have := hs ξ (subset_tsupport b hh)
    rw [hξ] at this
    linarith
  funext ξ
  have hsym : angularChartSymbol b γ c (angularChartLinearEquiv γ hγ c ξ) =
      angularChartFamily b ((γ,c),ξ) := by
    rw [angularChartSymbol_eq_rescaled hb0 hγ]
    simp only [ContinuousLinearEquiv.symm_apply_apply]
  simp only [Function.comp_apply,waveAmplitude,hsym,capWaveFamily]
  by_cases hbξ : b (angularChartRescale γ c ξ) = 0
  · simp [angularChartFamily,hbξ]
  · have hξ : 0 < ξ 0 := by
      have hx := hs (angularChartRescale γ c ξ) (subset_tsupport b hbξ)
      simpa only [angularChartRescale_zero] using ha.trans_le hx
    have hphase : (T/γ^2)*‖angularChartRescale γ c ξ‖ =
        (T/γ^2)*capLinearPhase γ c ξ + T*capPhaseRemainder γ c ξ := by
      have he := capPhaseRemainder_identity γ c ξ hξ
      field_simp
      linear_combination T*he
    change Complex.exp (-Complex.I*((T/γ^2)*‖angularChartRescale γ c ξ‖ : ℝ))*_ = _
    rw [hphase,Complex.ofReal_add,mul_add,Complex.exp_add]
    ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem uniform_wave_angularChart_kernel {d : ℕ} {b : Space (d+1) → ℂ}
    (hb : ContDiff ℝ ∞ b) (hc : HasCompactSupport b) {a : ℝ} (ha : 0 < a)
    (hs : ∀ ξ ∈ tsupport b, a ≤ ξ 0) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ γ : ℝ, 0 < γ → γ ≤ 1 →
      ∀ c : Fin d → ℝ, (∀ i, |c i| ≤ R) → ∀ T ∈ Icc (1 : ℝ) 2,
      eLpNorm (𝓕⁻ (waveAmplitude (angularChartSymbol b γ c) (γ^2) T)) 1 volume ≤
        ENNReal.ofReal C := by
  obtain ⟨B,hB,hbound⟩ := hc.isBounded.exists_pos_norm_le
  have hslab : ∀ ξ ∈ tsupport b, ξ 0 ≠ 0 ∧ |ξ 0| ≤ B := by
    intro ξ hξ
    exact ⟨ne_of_gt (ha.trans_le (hs ξ hξ)),
      (show |ξ 0| ≤ ‖ξ‖ from PiLp.norm_apply_le ξ 0).trans (hbound ξ hξ)⟩
  let K : Set (ℝ × (ℝ × (Fin d → ℝ))) := Icc 1 2 ×ˢ (Icc 0 1 ×ˢ Icc (fun _ => -R) (fun _ => R))
  let S : Set (Space (d+1)) := WithLp.toLp 2 '' Icc (fun _ : Fin (d+1) => -B) (fun _ => B)
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hS : IsCompact S := isCompact_Icc.image (PiLp.continuous_toLp 2 _)
  have hsupp := capWaveFamily_common_support hslab
  have hfamily := contDiff_capWaveFamily hb ha hs
  obtain ⟨C,hC,hkernel⟩ := uniform_linearly_rescaled_inverse_kernel_bound hK hS hfamily hsupp
  refine ⟨C,hC,?_⟩
  intro γ hγ hγ1 c hcR T hT
  let A := angularChartLinearEquiv γ hγ.ne' c
  let f : Space (d+1) → ℂ := fun ξ => capWaveFamily b ((T,γ,c),ξ)
  have hf : ContDiff ℝ ∞ f := hfamily.comp (contDiff_const.prodMk contDiff_id)
  have hfc : HasCompactSupport f := by
    apply hS.of_isClosed_subset (isClosed_tsupport _)
    intro ξ hξ
    exact (hsupp (tsupport_comp_subset_preimage (capWaveFamily b)
      (continuous_const.prodMk continuous_id) hξ)).2
  have hfi : Integrable f volume := hf.continuous.integrable_of_hasCompactSupport hfc
  have hbγ := contDiff_angularChartSymbol hb ha hs hγ.ne' c
  have hcγ := hc.of_isClosed_subset (isClosed_tsupport _) (tsupport_angularChartSymbol_subset b γ c)
  have hzγ : (0 : Space (d+1)) ∉ tsupport (angularChartSymbol b γ c) := by
    intro h
    have := hs 0 (tsupport_angularChartSymbol_subset b γ c h)
    simp only [PiLp.zero_apply] at this
    linarith
  rw [← eLpNorm_fourierInv_comp_smooth (contDiff_waveAmplitude hbγ hzγ (γ^2) T)
    (hasCompactSupport_waveAmplitude hcγ (γ^2) T) A,
    waveAmplitude_chart_rescale ha hs hγ.ne' c T,
    eLpNorm_fourierInv_cap_modulate hfi]
  simpa only [ContinuousLinearEquiv.refl_apply] using hkernel (T,γ,c)
    ⟨hT,⟨hγ.le,hγ1⟩,⟨fun i => (abs_le.mp (hcR i)).1,fun i => (abs_le.mp (hcR i)).2⟩⟩
    (ContinuousLinearEquiv.refl ℝ (Space (d+1)))

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile0532

noncomputable section WrapFile0533
open OAI.Analysis.Fourier.Wave

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter MeasureTheory
open scoped ContDiff Topology FourierTransform ENNReal

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fourierInv_sum_eLpNorm_le {n : ℕ} {I : Type*} [Fintype I]
    (f : I → Space n → ℂ) (hf : ∀ i, Integrable (f i)) :
    eLpNorm (𝓕⁻ (fun ξ => ∑ i, f i ξ)) 1 volume ≤
      ∑ i, eLpNorm (𝓕⁻ (f i)) 1 volume := by
  classical
  have he := OAI.Analysis.Fourier.BochnerRiesz.fourierInv_finset_sum Finset.univ f (fun i _ => hf i)
  rw [he]
  simpa only [Finset.sum_apply, Finset.sum_fn] using
    (eLpNorm_sum_le (p := (1 : ℝ≥0∞)) (μ := volume) (f := fun i => 𝓕⁻ (f i))
      (s := Finset.univ) le_rfl)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem waveAmplitude_integrable {n : ℕ} {b : Space n → ℂ}
    (hb : Continuous b) (hc : HasCompactSupport b) (h T : ℝ) :
    Integrable (waveAmplitude b h T) := by
  apply Continuous.integrable_of_hasCompactSupport _ (hasCompactSupport_waveAmplitude hc h T)
  unfold waveAmplitude
  fun_prop

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem uniform_wave_positive_chart_kernel {d : ℕ} {b : Space (d+1) → ℂ}
    (hb : ContDiff ℝ ∞ b) (hc : HasCompactSupport b) {a : ℝ} (ha : 0 < a)
    (hs : ∀ ξ ∈ tsupport b, a ≤ ξ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ γ : ℝ, 0 < γ → γ ≤ 1 → ∀ T ∈ Icc (1 : ℝ) 2,
      eLpNorm (𝓕⁻ (waveAmplitude b (γ^2) T)) 1 volume ≤ ENNReal.ofReal (C*(γ⁻¹)^d) := by
  classical
  obtain ⟨R,C₀,hR,hC₀,hpart⟩ := angular_chart_partition hb hc ha hs
  obtain ⟨C,hC,hkernel⟩ := uniform_wave_angularChart_kernel hb hc ha hs (R+1)
  refine ⟨(2*R+3)^d*C,mul_nonneg (pow_nonneg (by linarith) d) hC,?_⟩
  intro γ hγ hγ1 T hT
  let I := Fin d → Fin (2*angularGridSize R γ+1)
  let f : I → Space (d+1) → ℂ := fun k =>
    waveAmplitude (angularChartSymbol b γ (angularGridCenter R γ k)) (γ^2) T
  have hd := hpart γ hγ hγ1
  have hfi : ∀ k, Integrable (f k) := fun k =>
    waveAmplitude_integrable (hd.2.2 k).1.continuous (hd.2.2 k).2.1 (γ^2) T
  have he : waveAmplitude b (γ^2) T = fun ξ => ∑ k, f k ξ := by
    funext ξ
    simp only [f,waveAmplitude,← Finset.mul_sum]
    rw [congrFun hd.2.1 ξ]
  rw [he]
  calc
    _ ≤ ∑ k : I, eLpNorm (𝓕⁻ (f k)) 1 volume := fourierInv_sum_eLpNorm_le f hfi
    _ ≤ ∑ _k : I, ENNReal.ofReal C := Finset.sum_le_sum (fun k _ =>
      hkernel γ hγ hγ1 _ (angularGridCenter_bound hR hγ hγ1 k) T hT)
    _ = ENNReal.ofReal ((Fintype.card I : ℝ)*C) := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      simp
    _ ≤ ENNReal.ofReal (((2*R+3)/γ)^d*C) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hd.1 hC)
    _ = ENNReal.ofReal (((2*R+3)^d*C)*(γ⁻¹)^d) := by
      congr 1
      rw [div_eq_mul_inv,mul_pow]
      ring

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile0533

noncomputable section WrapFile0534
open OAI.Analysis.Fourier.Wave

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter MeasureTheory
open scoped ContDiff Topology FourierTransform ENNReal

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem uniform_wave_annular_kernel_sqrt {d : ℕ} {φ : Space (d+1) → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hz : 0 ∉ tsupport φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ γ : ℝ, 0 < γ → γ ≤ 1 → ∀ T ∈ Icc (1 : ℝ) 2,
      eLpNorm (𝓕⁻ (waveAmplitude φ (γ^2) T)) 1 volume ≤ ENNReal.ofReal (C*(γ⁻¹)^d) := by
  classical
  obtain ⟨s,b,a,hb,hsum⟩ := finite_angular_atlas hφ hc hz
  choose C hC hkernel using fun i : s =>
    uniform_wave_positive_chart_kernel (hb i).1 (hb i).2.1 (hb i).2.2.1 (hb i).2.2.2.1
  have hCsum : 0 ≤ ∑ i, C i := Finset.sum_nonneg (fun i _ => hC i)
  refine ⟨1+∑ i,C i,by linarith,?_⟩
  intro γ hγ hγ1 T hT
  let f : s → Space (d+1) → ℂ := fun i ξ => waveAmplitude (b i) (γ^2) T (i.val ξ)
  have hfi (i : s) : Integrable (f i) := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact (contDiff_waveAmplitude (hb i).1 (by
        intro h
        have := (hb i).2.2.2.1 0 h
        simp only [PiLp.zero_apply] at this
        linarith [(hb i).2.2.1]) (γ^2) T).continuous.comp i.val.continuous
    · exact (hasCompactSupport_waveAmplitude (hb i).2.1 (γ^2) T).comp_homeomorph i.val.toHomeomorph
  have he : waveAmplitude φ (γ^2) T = fun ξ => ∑ i, f i ξ := by
    funext ξ
    simp only [f,waveAmplitude,LinearIsometryEquiv.norm_map,← Finset.mul_sum]
    rw [congrFun hsum ξ]
  have hbound (i : s) : eLpNorm (𝓕⁻ (f i)) 1 volume ≤ ENNReal.ofReal (C i*(γ⁻¹)^d) := by
    have hzi : (0 : Space (d+1)) ∉ tsupport (b i) := by
      intro h
      have := (hb i).2.2.2.1 0 h
      simp only [PiLp.zero_apply] at this
      linarith [(hb i).2.2.1]
    change eLpNorm (𝓕⁻ (waveAmplitude (b i) (γ^2) T ∘ i.val)) 1 volume ≤ _
    have hcomp := eLpNorm_fourierInv_comp_smooth
      (contDiff_waveAmplitude (hb i).1 hzi (γ^2) T)
      (hasCompactSupport_waveAmplitude (hb i).2.1 (γ^2) T) i.val.toContinuousLinearEquiv
    simpa only using! hcomp.trans_le (hkernel i γ hγ hγ1 T hT)
  rw [he]
  calc
    _ ≤ ∑ i, eLpNorm (𝓕⁻ (f i)) 1 volume := fourierInv_sum_eLpNorm_le f hfi
    _ ≤ ∑ i, ENNReal.ofReal (C i*(γ⁻¹)^d) := Finset.sum_le_sum (fun i _ => hbound i)
    _ = ENNReal.ofReal ((∑ i,C i)*(γ⁻¹)^d) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (hC i) (by positivity)),
        Finset.sum_mul]
    _ ≤ ENNReal.ofReal ((1+∑ i,C i)*(γ⁻¹)^d) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem inv_sqrt_pow_eq_rpow {h : ℝ} (hh : 0 < h) (d : ℕ) :
    ((Real.sqrt h)⁻¹)^d = h^(-(d : ℝ)/2) := by
  rw [← Real.rpow_natCast,Real.inv_rpow (Real.sqrt_nonneg h),Real.sqrt_eq_rpow,
    ← Real.rpow_mul hh.le,← Real.rpow_neg hh.le]
  congr 1
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem uniform_wave_annular_kernel {d : ℕ} {φ : Space (d+1) → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hz : 0 ∉ tsupport φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ T ∈ Icc (1 : ℝ) 2,
      eLpNorm (𝓕⁻ (waveAmplitude φ h T)) 1 volume ≤ ENNReal.ofReal (C*h^(-(d : ℝ)/2)) := by
  obtain ⟨C,hC,hkernel⟩ := uniform_wave_annular_kernel_sqrt hφ hc hz
  refine ⟨C,hC,?_⟩
  intro h hh hh1 T hT
  have hsq1 : Real.sqrt h ≤ 1 := by
    simpa using Real.sqrt_le_sqrt hh1
  have H := hkernel (Real.sqrt h) (Real.sqrt_pos.2 hh) hsq1 T hT
  simpa only [Real.sq_sqrt hh.le,inv_sqrt_pow_eq_rpow hh d] using H

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile0534

noncomputable section WrapFile0535
open OAI.Analysis.Fourier.Wave

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter MeasureTheory
open scoped ContDiff Topology FourierTransform ENNReal RealInnerProductSpace

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem normalized_semiclassicalWaveKernel_eq_angularInverse {n : ℕ}
    (φ : Space n → ℂ) {h : ℝ} (hh : 0 < h) (T : ℝ) (x : Space n) :
    (((2*Real.pi : ℝ) : ℂ)^n)⁻¹*semiclassicalWaveKernel volume φ h T x =
      OAI.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ => waveAmplitude φ h T (h • ξ)) x := by
  rw [← scaled_wave_integral φ hh T x]
  simp only [OAI.Analysis.Fourier.LocalSmoothing.angularInverse,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_pow]
  refine congrArg₂ (HMul.hMul : ℂ → ℂ → ℂ) rfl ?_
  apply integral_congr_ae
  filter_upwards [] with ξ
  have hphase : (T/h)*(h*‖ξ‖) = T*‖ξ‖ := by field_simp
  simp only [waveAmplitude,norm_smul,Real.norm_eq_abs,abs_of_pos hh,hphase]
  rw [← mul_assoc,← Complex.exp_add]
  unfold oscillation euclideanWavePhase
  congr 2
  push_cast
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_normalized_semiclassicalWaveKernel {n : ℕ} {φ : Space n → ℂ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) {h : ℝ} (hh : 0 < h) (T : ℝ) :
    eLpNorm (fun x => (((2*Real.pi : ℝ) : ℂ)^n)⁻¹*semiclassicalWaveKernel volume φ h T x)
      1 volume = eLpNorm (𝓕⁻ (waveAmplitude φ h T)) 1 volume := by
  have he := funext (normalized_semiclassicalWaveKernel_eq_angularInverse φ hh T)
  rw [he,OAI.Analysis.Fourier.BochnerRiesz.eLpNorm_angularInverse_dilate_one (waveAmplitude_integrable hφ hc h T) hh,
    eLpNorm_fourierInv_eq_angularInverse (waveAmplitude_integrable hφ hc h T)]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem uniform_semiclassicalWaveKernel_L1 {d : ℕ} {φ : Space (d+1) → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hz : 0 ∉ tsupport φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ T ∈ Icc (1 : ℝ) 2,
      eLpNorm (fun x => (((2*Real.pi : ℝ) : ℂ)^(d+1))⁻¹*
        semiclassicalWaveKernel volume φ h T x) 1 volume ≤ ENNReal.ofReal (C*h^(-(d : ℝ)/2)) := by
  obtain ⟨C,hC,hbound⟩ := uniform_wave_annular_kernel hφ hc hz
  exact ⟨C,hC,fun h hh hh1 T hT =>
    (eLpNorm_normalized_semiclassicalWaveKernel hφ.continuous hc hh T).trans_le
      (hbound h hh hh1 T hT)⟩

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile0535

noncomputable section WrapFile0545
open OAI.Analysis.Fourier.Wave

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter MeasureTheory
open scoped ContDiff Topology FourierTransform ENNReal

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_exp_dslope : ContDiff ℝ ∞ (dslope Complex.exp 0) := by
  have H : ContDiff ℂ ∞ (dslope Complex.exp 0) := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z = 0
    · subst z
      obtain ⟨p,hp⟩ := (analyticAt_cexp : AnalyticAt ℂ Complex.exp 0)
      exact hp.has_fpower_series_dslope_fslope.analyticAt.contDiffAt
    · apply ContDiffAt.congr_of_eventuallyEq _ (dslope_eventuallyEq_slope_of_ne Complex.exp hz)
      change ContDiffAt ℂ ∞ (fun x : ℂ => (x-0)⁻¹ • (Complex.exp x-Complex.exp 0)) z
      simpa only [sub_zero, smul_eq_mul] using!
        (contDiffAt_id.inv hz).smul
          (Complex.contDiff_exp.contDiffAt.sub (contDiffAt_const (c := Complex.exp 0)))
  exact H.restrict_scalars ℝ

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def lowWaveFamily {n : ℕ} (b χ : Space n → ℂ)
    (p : (ℝ × ℝ) × Space n) : ℂ :=
  b p.2 * χ (p.1.2 • p.2) * (-Complex.I * (p.1.1 * ‖p.2‖ : ℝ)) *
    dslope Complex.exp 0 (-Complex.I * (p.1.1 * p.1.2 * ‖p.2‖ : ℝ))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem lowWaveFamily_identity {n : ℕ} (b χ : Space n → ℂ)
    (T r : ℝ) (ξ : Space n) :
    (r : ℂ) * lowWaveFamily b χ ((T,r),ξ) =
      b ξ * χ (r • ξ) * (Complex.exp (-Complex.I * (T*r*‖ξ‖ : ℝ)) - 1) := by
  have h := sub_smul_dslope Complex.exp (0 : ℂ) (-Complex.I * (T*r*‖ξ‖ : ℝ))
  simp only [sub_zero, smul_eq_mul, Complex.exp_zero] at h
  unfold lowWaveFamily
  rw [← h]
  push_cast
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_lowWaveFamily {n : ℕ} {b χ : Space n → ℂ}
    (hb : ContDiff ℝ ∞ b) (hχ : ContDiff ℝ ∞ χ) (hz : 0 ∉ tsupport b) :
    ContDiff ℝ ∞ (lowWaveFamily b χ) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases hp : p.2 = 0
  · have he := (notMem_tsupport_iff_eventuallyEq.mp (hp ▸ hz)).comp_tendsto
      (continuous_snd.continuousAt : ContinuousAt (fun q : (ℝ × ℝ) × Space n => q.2) p)
    apply (contDiffAt_const : ContDiffAt ℝ ∞
      (fun _ : (ℝ × ℝ) × Space n => (0 : ℂ)) p).congr_of_eventuallyEq
    filter_upwards [he] with q hq
    change b q.2 = 0 at hq
    simp only [lowWaveFamily,hq,zero_mul]
  · have hnorm := (contDiffAt_snd : ContDiffAt ℝ ∞
        (fun q : (ℝ × ℝ) × Space n => q.2) p).norm ℝ hp
    have hsmall : ContDiffAt ℝ ∞ (fun q : (ℝ × ℝ) × Space n =>
        -Complex.I * (q.1.1*q.1.2*‖q.2‖ : ℝ)) p :=
      contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp p
        ((contDiffAt_fst.fst.mul contDiffAt_fst.snd).mul hnorm))
    have hlarge : ContDiffAt ℝ ∞ (fun q : (ℝ × ℝ) × Space n =>
        -Complex.I * (q.1.1*‖q.2‖ : ℝ)) p :=
      contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp p
        (contDiffAt_fst.fst.mul hnorm))
    exact (((hb.comp contDiff_snd).contDiffAt.mul
      (hχ.comp (contDiff_fst.snd.smul contDiff_snd)).contDiffAt).mul hlarge).mul
      (contDiff_exp_dslope.contDiffAt.comp p hsmall)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem lowWaveFamily_support {n : ℕ} (b χ : Space n → ℂ) :
    tsupport (lowWaveFamily b χ) ⊆ univ ×ˢ tsupport b := by
  intro p hp
  have hsub : tsupport (lowWaveFamily b χ) ⊆ tsupport (fun q : (ℝ × ℝ) × Space n => b q.2) := by
    unfold lowWaveFamily
    exact tsupport_mul_subset_left.trans (tsupport_mul_subset_left.trans tsupport_mul_subset_left)
  exact ⟨mem_univ _,tsupport_comp_subset_preimage b continuous_snd (hsub hp)⟩

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile0545

noncomputable section WrapFile0830
open OAI.Analysis.Fourier.Wave

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration
open scoped ContDiff ENNReal FourierTransform

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem uniform_angular_partition {d : ℕ} {φ : Space (d + 1) → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hz : 0 ∉ tsupport φ) :
    ∃ Ccount Ckernel γ₀ : ℝ, ∃ K : Set (OAI.Analysis.Calculus.Current.SpatialSpace d),
      0 < Ccount ∧ 0 ≤ Ckernel ∧ 0 < γ₀ ∧ IsCompact K ∧
      (∀ η ∈ K, 0 < OAI.Analysis.PDE.Concentration.gaussianFrequencyK η) ∧
      (∀ η ∈ K, ‖OAI.Analysis.PDE.Concentration.gaussianVelocity η‖ ≤ 1 / 40) ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
        ∃ (I : Type) (_ : Fintype I) (ψ : I → Space (d + 1) → ℂ)
          (R : I → Space (d + 1) ≃ₗᵢ[ℝ] Space (d + 1)),
          (Fintype.card I : ℝ) ≤ Ccount * (γ⁻¹) ^ d ∧
          (fun ξ => ∑ i : I, ψ i ξ) = φ ∧
          ∀ i, ContDiff ℝ ∞ (ψ i) ∧ HasCompactSupport (ψ i) ∧
            tsupport (ψ i) ⊆ tsupport φ ∧
            eLpNorm (𝓕⁻ (ψ i)) 1 volume ≤ ENNReal.ofReal Ckernel ∧
            ∀ ξ ∈ tsupport (ψ i),
              (OAI.Analysis.PDE.Concentration.spatialFinIsometry d).symm (R i ξ) ∈ K ∧
              ‖OAI.Analysis.PDE.Concentration.gaussianVelocity ((OAI.Analysis.PDE.Concentration.spatialFinIsometry d).symm (R i ξ))‖ ≤ 4 * d * γ := by
  classical
  obtain ⟨s, b, a, hb, hsum⟩ := finite_angular_atlas hφ hc hz
  obtain ⟨a₀, ha₀, ha₀le⟩ := finite_positive_lower_bound a (fun i => (hb i).2.2.1)
  obtain ⟨B, hB, hbound⟩ := hc.isBounded.exists_pos_norm_le
  choose r C hr hC hpart using fun i : s =>
    angular_chart_partition (hb i).1 (hb i).2.1 (hb i).2.2.1 (hb i).2.2.2.1
  let Ccount : ℝ := 1 + ∑ i : s, (2 * r i + 3) ^ d
  let Ckernel : ℝ := ∑ i : s, C i
  let γ₀ : ℝ := (160 * ((d : ℝ) + 1))⁻¹
  let K := angularPacketCompact d (a₀ / 2) B
  have hcount : 0 < Ccount := by
    have hh : 0 ≤ ∑ i : s, (2 * r i + 3) ^ d :=
      Finset.sum_nonneg (fun i _ => pow_nonneg (by linarith [hr i]) d)
    exact add_pos_of_pos_of_nonneg zero_lt_one hh
  refine ⟨Ccount, Ckernel, γ₀, K, hcount, Finset.sum_nonneg (fun i _ => hC i),
    by dsimp [γ₀]; positivity, isCompact_angularPacketCompact _ _ _,
    fun η hη => angularPacketCompact_positive (by positivity) hη,
    fun η hη => angularPacketCompact_velocity (by positivity) hη, ?_⟩
  intro γ hγ hγ₀
  have hd0 : 0 ≤ (d : ℝ) := by positivity
  have hden : 0 < 160 * ((d : ℝ) + 1) := by positivity
  have hscale : γ * (160 * ((d : ℝ) + 1)) ≤ 1 := by
    apply (le_div_iff₀ hden).mp
    simpa only [one_div] using hγ₀
  have hγ1 : γ ≤ 1 := by nlinarith
  have hsmall : (d : ℝ) * γ ≤ 1 / 2 := by nlinarith
  have hvelsmall : 4 * (d : ℝ) * γ ≤ 1 / 40 := by nlinarith
  let J := fun i : s => Fin d → Fin (2 * angularGridSize (r i) γ + 1)
  let I := (i : s) × J i
  let χ := fun (i : s) (k : J i) => angularChartSymbol (b i) γ (angularGridCenter (r i) γ k)
  let ψ : I → Space (d + 1) → ℂ := fun j ξ => χ j.1 j.2 (j.1.val ξ)
  let R : I → Space (d + 1) ≃ₗᵢ[ℝ] Space (d + 1) := fun j =>
    j.1.val.trans (angularChartRotation (angularGridCenter (r j.1) γ j.2))
  have hj (i : s) := hpart i γ hγ hγ1
  change ∀ i : s,
    (Fintype.card (J i) : ℝ) ≤ ((2 * r i + 3) / γ) ^ d ∧
      (fun ξ => ∑ k : J i, χ i k ξ) = b i ∧
      ∀ k : J i, ContDiff ℝ ∞ (χ i k) ∧ HasCompactSupport (χ i k) ∧
        tsupport (χ i k) ⊆ tsupport (b i) ∧
        eLpNorm (𝓕⁻ (χ i k)) 1 volume ≤ ENNReal.ofReal (C i) ∧
        ∀ ξ ∈ tsupport (χ i k), ∀ l : Fin d,
          |ξ l.succ - angularGridCenter (r i) γ k l * ξ 0| ≤ γ * ξ 0 at hj
  refine ⟨I, inferInstance, ψ, R, ?_, ?_, ?_⟩
  · have he : (Fintype.card I : ℝ) = ∑ i : s, (Fintype.card (J i) : ℝ) := by
      simp [I, Fintype.card_sigma]
    rw [he]
    calc
      _ ≤ ∑ i : s, ((2 * r i + 3) / γ) ^ d := Finset.sum_le_sum (fun i _ => (hj i).1)
      _ = (∑ i : s, (2 * r i + 3) ^ d) * (γ⁻¹) ^ d := by
        simp_rw [div_eq_mul_inv, mul_pow]
        rw [Finset.sum_mul]
      _ ≤ Ccount * (γ⁻¹) ^ d := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        dsimp [Ccount]
        linarith
  · funext ξ
    change (∑ j : (i : s) × J i, χ j.1 j.2 (j.1.val ξ)) = φ ξ
    rw [Fintype.sum_sigma]
    calc
      _ = ∑ i : s, b i (i.val ξ) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact congrFun (hj i).2.1 (i.val ξ)
      _ = φ ξ := congrFun hsum ξ
  · rintro ⟨i, k⟩
    have hdata := (hj i).2.2 k
    have hsψ : tsupport (ψ ⟨i, k⟩) ⊆ tsupport φ := by
      intro ξ hξ
      have hx : i.val ξ ∈ tsupport (χ i k) :=
        tsupport_comp_subset_preimage (χ i k) i.val.continuous hξ
      have hx' := hdata.2.2.1 hx
      have hbpre : ξ ∈ tsupport (fun x => b i (i.val x)) := by
        change ξ ∈ tsupport (b i ∘ i.val.toHomeomorph)
        rw [tsupport_comp_eq_preimage]
        exact hx'
      exact (hb i).2.2.2.2 hbpre
    refine ⟨hdata.1.comp i.val.contDiff,
      hdata.2.1.comp_homeomorph i.val.toHomeomorph, hsψ, ?_, ?_⟩
    · have he : eLpNorm (𝓕⁻ (ψ ⟨i, k⟩)) 1 volume =
          eLpNorm (𝓕⁻ (χ i k)) 1 volume :=
        eLpNorm_fourierInv_comp_smooth hdata.1 hdata.2.1 i.val.toContinuousLinearEquiv
      rw [he]
      apply hdata.2.2.2.1.trans
      apply ENNReal.ofReal_le_ofReal
      exact Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ i)
    · intro ξ hξ
      have hx : i.val ξ ∈ tsupport (χ i k) :=
        tsupport_comp_subset_preimage (χ i k) i.val.continuous hξ
      have hxi : a i ≤ i.val ξ 0 := (hb i).2.2.2.1 _ (hdata.2.2.1 hx)
      have hx0 : 0 < i.val ξ 0 := lt_of_lt_of_le (hb i).2.2.1 hxi
      have hw := hdata.2.2.2.2 (i.val ξ) hx
      have hv := angular_chart_gaussian_velocity_bound hγ.le hsmall
        (angularGridCenter (r i) γ k) hx0 hw
      have hpos := angular_chart_positive_rotated_axis hγ.le hsmall
        (angularGridCenter (r i) γ k) hx0.le hw
      change (OAI.Analysis.PDE.Concentration.spatialFinIsometry d).symm
          (angularChartRotation (angularGridCenter (r i) γ k) (i.val ξ)) ∈ K ∧ _
      refine ⟨mem_angularPacketCompact ?_ ?_ hv.1 (hv.2.trans hvelsmall), hv.2⟩
      · rw [(OAI.Analysis.PDE.Concentration.spatialFinIsometry d).symm.norm_map, (angularChartRotation _).norm_map,
          i.val.norm_map]
        exact hbound ξ (hsψ hξ)
      · simp only [OAI.Analysis.PDE.Concentration.spatialFinIsometry_symm_apply]
        change a₀ / 2 ≤ angularChartRotation (angularGridCenter (r i) γ k) (i.val ξ) 0
        have := ha₀le i
        linarith

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile0830

noncomputable section WrapFile0546
open OAI.Analysis.Fourier.Wave

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter MeasureTheory
open scoped ContDiff Topology FourierTransform ENNReal

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def lowWaveAnnulus {n : ℕ} (b χ : Space n → ℂ) (r T : ℝ) (ξ : Space n) : ℂ :=
  b (r⁻¹ • ξ) * χ ξ * (Complex.exp (-Complex.I * (T*‖ξ‖ : ℝ)) - 1)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem lowWaveAnnulus_eq_dilate {n : ℕ} (b χ : Space n → ℂ)
    {r : ℝ} (hr : 0 < r) (T : ℝ) :
    lowWaveAnnulus b χ r T = fun ξ => r • lowWaveFamily b χ ((T,r),r⁻¹ • ξ) := by
  funext ξ
  rw [Complex.real_smul,lowWaveFamily_identity]
  simp only [smul_inv_smul₀ hr.ne',norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hr),lowWaveAnnulus]
  congr 3
  field_simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem uniform_lowWaveAnnulus_kernel {n : ℕ} {b χ : Space n → ℂ}
    (hb : ContDiff ℝ ∞ b) (hc : HasCompactSupport b) (hz : 0 ∉ tsupport b)
    (hχ : ContDiff ℝ ∞ χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ T ∈ Icc (1 : ℝ) 2,
      eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularInverse (lowWaveAnnulus b χ r T)) 1 volume ≤ ENNReal.ofReal (r*C) := by
  obtain ⟨C,hC,hbound⟩ := OAI.Analysis.Fourier.BochnerRiesz.uniform_angularInverse_L1
    (isCompact_Icc.prod isCompact_Icc) hc (contDiff_lowWaveFamily hb hχ hz)
    (lowWaveFamily_support b χ)
  refine ⟨C,hC,?_⟩
  intro r hr hr1 T hT
  have hi : Integrable (fun ξ => lowWaveFamily b χ ((T,r),ξ)) := by
    apply ((contDiff_lowWaveFamily hb hχ hz).continuous.comp
      (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
    apply hc.of_isClosed_subset (isClosed_tsupport _)
    intro ξ hξ
    exact ((lowWaveFamily_support b χ) (tsupport_comp_subset_preimage _
      (continuous_const.prodMk continuous_id) hξ)).2
  have he : OAI.Analysis.Fourier.LocalSmoothing.angularInverse (lowWaveAnnulus b χ r T) = fun x =>
      r • OAI.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ => lowWaveFamily b χ ((T,r),r⁻¹ • ξ)) x := by
    rw [lowWaveAnnulus_eq_dilate b χ hr T]
    exact funext (OAI.Analysis.Fourier.BochnerRiesz.angularInverse_smul_real r _)
  rw [he]
  change eLpNorm (r • (OAI.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ => lowWaveFamily b χ ((T,r),r⁻¹ • ξ))))
    1 volume ≤ _
  rw [eLpNorm_const_smul,Real.enorm_eq_ofReal hr.le,
    OAI.Analysis.Fourier.BochnerRiesz.eLpNorm_angularInverse_dilate_one hi (inv_pos.mpr hr),
    ENNReal.ofReal_mul hr.le]
  exact mul_le_mul' le_rfl (hbound (T,r) ⟨hT,hr.le,hr1⟩).2

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile0546

noncomputable section WrapFile0536
open OAI.Analysis.Fourier.Wave

open MeasureTheory Set
open scoped ENNReal ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing.Interpolation

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_convolveKernel_le {n : ℕ} {K f : Space n → ℂ}
    (hK : Continuous K) {M B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hKN : eLpNorm K 1 volume ≤ .ofReal B) (hf : ∀ x, ‖f x‖ ≤ M) (x : Space n) :
    ‖OAI.Analysis.Fourier.SquareFunction.convolveKernel K f x‖ ≤ B * M := by
  have H : ‖OAI.Analysis.Fourier.SquareFunction.convolveKernel K f x‖ₑ ≤ .ofReal (B * M) := by
    rw [OAI.Analysis.Fourier.SquareFunction.convolveKernel_commuted]
    calc
      _ ≤ ∫⁻ y, ‖f (x-y) • K y‖ₑ := enorm_integral_le_lintegral_enorm _
      _ ≤ ∫⁻ y, .ofReal M * ‖K y‖ₑ := by
        apply lintegral_mono
        intro y
        dsimp only
        rw [enorm_smul]
        exact mul_le_mul' (by simpa only [← ofReal_norm] using ENNReal.ofReal_le_ofReal (hf (x-y))) le_rfl
      _ = .ofReal M * eLpNorm K 1 volume := by
        rw [lintegral_const_mul _ hK.enorm.measurable,
          eLpNorm_one_eq_lintegral_enorm hK.aestronglyMeasurable]
      _ ≤ .ofReal M * .ofReal B := mul_le_mul' le_rfl hKN
      _ = _ := by rw [← ENNReal.ofReal_mul hM, mul_comm]
  rw [← ofReal_norm] at H
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hB hM)).mp H

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem frequencyWave_spacetime_young {n : ℕ} {φ f : Space n → ℂ}
    (hφ : Continuous φ) (hs : HasCompactSupport φ) {h : ℝ} (hh : 0 < h)
    (hf : Measurable f) (hi : Integrable f) {p : ℝ} (hp : 1 ≤ p) {A : ℝ≥0∞}
    (hK : ∀ t ∈ Icc (1 : ℝ) 2, eLpNorm (waveKernel φ h t) 1 volume ≤ A) :
    eLpNorm (fun z : Space n × ℝ => OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h z.2 f z.1)
      (.ofReal p) (OAI.Analysis.Fourier.LocalSmoothing.observationMeasure n) ≤ A * eLpNorm f (.ofReal p) volume := by
  apply observation_norm_le_of_slices (measurable_frequencyWave hφ hs hh hf hi) (by linarith)
  intro t ht
  exact (frequencyWave_slice_young hφ hs hh hf hi t (by
    simpa only [← ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp)
    ENNReal.ofReal_ne_top).trans (mul_le_mul' (hK t ht) le_rfl)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem frequencyWave_ae_bounded {n : ℕ} {φ f : Space n → ℂ}
    (hφ : Continuous φ) (hs : HasCompactSupport φ) {h : ℝ} (hh : 0 < h)
    (hi : Integrable f) {M B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hK : ∀ t ∈ Icc (1 : ℝ) 2, eLpNorm (waveKernel φ h t) 1 volume ≤ .ofReal B)
    (hf : ∀ x, ‖f x‖ ≤ M) :
    ∀ᵐ z : Space n × ℝ ∂OAI.Analysis.Fourier.LocalSmoothing.observationMeasure n, ‖OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h z.2 f z.1‖ ≤ B * M := by
  filter_upwards [observation_ae_time (n := n)] with z hz
  rw [frequencyHalfWave_eq_convolveKernel hφ hs hh z.2 hi]
  exact norm_convolveKernel_le (continuous_waveKernel hφ hs h z.2) hM hB (hK z.2 hz) hf z.1

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem uniform_waveKernel_L1 {n : ℕ} (hn : 0 < n) {φ : Space n → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) (hz : 0 ∉ tsupport φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ t ∈ Icc (1 : ℝ) 2,
      eLpNorm (waveKernel φ h t) 1 volume ≤ .ofReal (C * h ^ (-((n:ℝ)-1)/2)) := by
  cases n with
  | zero => omega
  | succ d =>
    obtain ⟨C,hC,hb⟩ := OAI.Analysis.Fourier.WavePackets.uniform_semiclassicalWaveKernel_L1 hφ hs hz
    refine ⟨C,hC,?_⟩
    intro h hh h1 t ht
    simpa only [waveKernel, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using! hb h hh h1 t ht

end OAI.Analysis.Fourier.LocalSmoothing.Interpolation
end
end WrapFile0536

noncomputable section WrapFile0539
open OAI.Analysis.Fourier.Wave

open MeasureTheory Set
open scoped ENNReal ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing.Interpolation

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem frequencyWave_schwartz_bound_extends {n : ℕ} {φ : Space n → ℂ}
    (hφ : Continuous φ) (hs : HasCompactSupport φ) {h : ℝ} (hh : 0 < h)
    {p : ℝ} (hp : 1 ≤ p) {A K : ℝ≥0∞} (hA : A ≠ ⊤) (hK : K ≠ ⊤)
    (hkernel : ∀ t ∈ Icc (1 : ℝ) 2, eLpNorm (waveKernel φ h t) 1 volume ≤ K)
    (hsharp : ∀ g : SchwartzMap (Space n) ℂ,
      eLpNorm (fun z : Space n × ℝ => OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h z.2 g z.1)
        (.ofReal p) (OAI.Analysis.Fourier.LocalSmoothing.observationMeasure n) ≤ A * eLpNorm g (.ofReal p) volume)
    {f : Space n → ℂ} (hf : Measurable f) (hi : Integrable f) (hfp : MemLp f (.ofReal p) volume) :
    eLpNorm (fun z : Space n × ℝ => OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h z.2 f z.1)
      (.ofReal p) (OAI.Analysis.Fourier.LocalSmoothing.observationMeasure n) ≤ A * eLpNorm f (.ofReal p) volume := by
  apply bound_of_schwartz_dense (OAI.Analysis.Fourier.LocalSmoothing.observationMeasure n)
    (fun g z => OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h z.2 g z.1)
    (fun g k hg hk z => frequencyHalfWave_add hφ hs hh z.2 hg hk z.1)
    (by simpa only [← ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp)
    ENNReal.ofReal_ne_top hA hK hsharp
    (fun g hg hi _ => frequencyWave_spacetime_young hφ hs hh hg hi hp hkernel) hf hi hfp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
structure FrequencyEndpoints (n : ℕ) (φ : Space n → ℂ) where
  twoConstant : ℝ
  criticalConstant : ℝ
  infinityConstant : ℝ
  two_pos : 0 < twoConstant
  critical_pos : 0 < criticalConstant
  infinity_pos : 0 < infinityConstant
  two : ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ f : Space n → ℂ,
    Measurable f → Integrable f → MemLp f 2 volume →
    eLpNorm (fun z : Space n × ℝ => OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h z.2 f z.1) 2 (OAI.Analysis.Fourier.LocalSmoothing.observationMeasure n) ≤
      .ofReal twoConstant * eLpNorm f 2 volume
  critical : ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ f : Space n → ℂ,
    Measurable f → Integrable f → MemLp f (.ofReal (OAI.Analysis.Fourier.LocalSmoothing.criticalExponent n)) volume →
    eLpNorm (fun z : Space n × ℝ => OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h z.2 f z.1)
      (.ofReal (OAI.Analysis.Fourier.LocalSmoothing.criticalExponent n)) (OAI.Analysis.Fourier.LocalSmoothing.observationMeasure n) ≤
      .ofReal (criticalConstant * (1 + Real.log (1/h)) ^ (2*n+5)) *
        eLpNorm f (.ofReal (OAI.Analysis.Fourier.LocalSmoothing.criticalExponent n)) volume
  infinity : ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ f : Space n → ℂ,
    Measurable f → Integrable f → ∀ M : ℝ, 0 < M → (∀ x, ‖f x‖ ≤ M) →
    ∀ᵐ z : Space n × ℝ ∂OAI.Analysis.Fourier.LocalSmoothing.observationMeasure n, ‖OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h z.2 f z.1‖ ≤
      (infinityConstant * h ^ (-((n:ℝ)-1)/2)) * M

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem frequency_endpoints_of_logarithmicRefinement (hlog : OAI.Analysis.Fourier.LocalSmoothing.LogarithmicRefinement)
    {n : ℕ} (hn : 2 ≤ n) {φ : Space n → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) (hz : 0 ∉ tsupport φ) :
    Nonempty (FrequencyEndpoints n φ) := by
  obtain ⟨A,hA,h2⟩ := frequencyWave_two hφ hs
  obtain ⟨B,hB,hc⟩ := hlog n hn φ hφ hs hz
  obtain ⟨K,hK,hk⟩ := uniform_waveKernel_L1 (by omega : 0 < n) hφ hs hz
  refine ⟨⟨A,B,K,hA,hB,hK,?_,?_,?_⟩⟩
  · intro h hh h1 f hf hi hp
    have H := frequencyWave_schwartz_bound_extends hφ.continuous hs hh
      (p := 2) (by norm_num) ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
      (hk h hh h1) (fun g => by simpa using (h2 h hh g).2) hf hi (by simpa using hp)
    simpa using H
  · intro h hh h1 f hf hi hp
    exact frequencyWave_schwartz_bound_extends hφ.continuous hs hh
      (by linarith [criticalExponent_gt_two hn]) ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
      (hk h hh h1) (fun g => (hc h hh h1 g).2) hf hi hp
  · intro h hh h1 f hf hi M hM hb
    exact frequencyWave_ae_bounded hφ.continuous hs hh hi hM.le
      (mul_nonneg hK.le (Real.rpow_nonneg hh.le _)) (hk h hh h1) hb

end OAI.Analysis.Fourier.LocalSmoothing.Interpolation
end
end WrapFile0539

noncomputable section WrapFile0543
open OAI.Analysis.Fourier.Wave

open MeasureTheory Set
open scoped ENNReal ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing.Interpolation

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def unweightedCutoff {n : ℕ} (χ : Space n → ℂ) (m : Space n → ℝ) (ξ : Space n) : ℂ :=
  (m ξ)⁻¹ • χ ξ

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_unweightedCutoff {n : ℕ} {χ : Space n → ℂ} {m : Space n → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hm : m.HasTemperateGrowth) (hne : ∀ ξ, m ξ ≠ 0) :
    ContDiff ℝ ∞ (unweightedCutoff χ m) := by
  exact (hm.1.inv hne).smul hχ

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasCompactSupport_unweightedCutoff {n : ℕ} {χ : Space n → ℂ} (m : Space n → ℝ)
    (hχ : HasCompactSupport χ) : HasCompactSupport (unweightedCutoff χ m) := by
  simpa only [unweightedCutoff, Pi.smul_apply] using!
    (hχ.smul_left (f := fun ξ : Space n => (m ξ)⁻¹))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem frequencyHalfWave_unweight {n : ℕ} (χ : Space n → ℂ) {m : Space n → ℝ}
    (hm : m.HasTemperateGrowth) (hne : ∀ ξ, m ξ ≠ 0)
    (f : SchwartzMap (Space n) ℂ) (t : ℝ) :
    OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave (unweightedCutoff χ m) 1 t (OAI.Analysis.Fourier.BesselPotential.angularSchwartzMultiplier m f) =
      OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave χ 1 t f := by
  unfold OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave
  congr 1
  funext ξ
  rw [OAI.Analysis.Fourier.BesselPotential.angularFourier_angularSchwartzMultiplier hm]
  simp only [one_smul, unweightedCutoff, Complex.real_smul, Complex.ofReal_inv]
  have hc : (m ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hne ξ)
  field_simp

end OAI.Analysis.Fourier.LocalSmoothing.Interpolation
end
end WrapFile0543

noncomputable section WrapFile0541
open OAI.Analysis.Fourier.Wave

open MeasureTheory Set
open scoped ENNReal ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing.Interpolation

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem finite_constant_majorant {A : ℝ≥0∞} (hA : A ≠ ⊤) :
    ∃ C : ℝ, 0 < C ∧ A ≤ .ofReal C := by
  refine ⟨A.toReal+1,by positivity,?_⟩
  calc
    A = .ofReal A.toReal := (ENNReal.ofReal_toReal hA).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem frequency_bound_below_critical {n : ℕ} (hn : 2 ≤ n) {φ : Space n → ℂ}
    (hφ : Continuous φ) (hs : HasCompactSupport φ) (E : FrequencyEndpoints n φ)
    {p : ℝ} (hp : 2 < p) (hpq : p < OAI.Analysis.Fourier.LocalSmoothing.criticalExponent n) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ f : SchwartzMap (Space n) ℂ,
      eLpNorm (fun z : Space n × ℝ => OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h z.2 f z.1)
        (.ofReal p) (OAI.Analysis.Fourier.LocalSmoothing.observationMeasure n) ≤
      .ofReal (C * h ^ (-OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p) * (1+Real.log (1/h)) ^ (2*n+5)) *
        eLpNorm f (.ofReal p) volume := by
  obtain ⟨D,hD,hKD⟩ := finite_constant_majorant
    (finiteInterpolationConstant_ne_top (q₀ := 2) (q₁ := OAI.Analysis.Fourier.LocalSmoothing.criticalExponent n) (by linarith : 0 < p))
  refine ⟨D*(E.twoConstant+E.criticalConstant),mul_pos hD (add_pos E.two_pos E.critical_pos),?_⟩
  intro h hh h1 f
  let L := 1+Real.log (1/h)
  have hL : 1 ≤ L := logarithm_weight_one_le hh h1
  have hpow : 1 ≤ L ^ (2*n+5) := one_le_pow₀ hL
  have hpw : 0 < L ^ (2*n+5) := lt_of_lt_of_le zero_lt_one hpow
  let M := (E.twoConstant+E.criticalConstant)*L^(2*n+5)
  have hM : 0 < M := mul_pos (add_pos E.two_pos E.critical_pos) hpw
  have h2M : E.twoConstant ≤ M := by
    calc
      _ ≤ E.twoConstant+E.criticalConstant := le_add_of_nonneg_right E.critical_pos.le
      _ ≤ M := le_mul_of_one_le_right (add_pos E.two_pos E.critical_pos).le hpow
  have hcM : E.criticalConstant*L^(2*n+5) ≤ M :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_left E.two_pos.le) hpw.le
  have H := operator_common_endpoint_bound volume (OAI.Analysis.Fourier.LocalSmoothing.observationMeasure n)
    (fun g z => OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h z.2 g z.1)
    (fun g hg hi => measurable_frequencyWave hφ hs hh hg hi)
    (fun g k hg hk z => frequencyHalfWave_add hφ hs hh z.2 hg hk z.1)
    (by norm_num : (0:ℝ)<2) hp hpq hM
    (fun g hg hi h2 _ => by
      have H2 := E.two h hh h1 g hg hi (by simpa using h2)
      exact (by simpa using H2 : eLpNorm (fun z : Space n × ℝ => frequencyHalfWave φ h z.2 g z.1)
        (.ofReal 2) (observationMeasure n) ≤ .ofReal E.twoConstant * eLpNorm g (.ofReal 2) volume).trans
          (mul_le_mul' (ENNReal.ofReal_le_ofReal h2M) le_rfl))
    (fun g hg hi _ hq => (E.critical h hh h1 g hg hi hq).trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal hcM) le_rfl))
    f.continuous.measurable f.integrable (f.memLp _ volume) (f.memLp _ volume)
  have hcoef : finiteInterpolationConstant 2 p (OAI.Analysis.Fourier.LocalSmoothing.criticalExponent n) * .ofReal M ≤
      .ofReal (D*(E.twoConstant+E.criticalConstant)*L^(2*n+5)) := by
    calc
      _ ≤ ENNReal.ofReal D * ENNReal.ofReal M := mul_le_mul' hKD le_rfl
      _ = _ := by rw [← ENNReal.ofReal_mul hD.le]; congr 1; dsimp [M]; ring
  have H' := H.trans (mul_le_mul' hcoef le_rfl)
  simpa only [smoothingOrder_of_le_critical hn (by linarith) hpq.le,
    neg_zero, Real.rpow_zero, mul_one, L] using H'

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem frequency_bound_above_critical {n : ℕ} (hn : 2 ≤ n) {φ : Space n → ℂ}
    (hφ : Continuous φ) (hs : HasCompactSupport φ) (E : FrequencyEndpoints n φ)
    {p : ℝ} (hqp : OAI.Analysis.Fourier.LocalSmoothing.criticalExponent n < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ f : SchwartzMap (Space n) ℂ,
      eLpNorm (fun z : Space n × ℝ => OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h z.2 f z.1)
        (.ofReal p) (OAI.Analysis.Fourier.LocalSmoothing.observationMeasure n) ≤
      .ofReal (C * h ^ (-OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p) * (1+Real.log (1/h)) ^ (2*n+5)) *
        eLpNorm f (.ofReal p) volume := by
  have hq : 0 < OAI.Analysis.Fourier.LocalSmoothing.criticalExponent n := lt_trans (by norm_num) (criticalExponent_gt_two hn)
  have hp : 0 < p := hq.trans hqp
  let θ := OAI.Analysis.Fourier.LocalSmoothing.criticalExponent n/p
  have ht : 0 ≤ θ := div_nonneg hq.le hp.le
  have ht1 : θ ≤ 1 := (div_le_one hp).mpr hqp.le
  obtain ⟨D,hD,hKD⟩ := finite_constant_majorant (infinityInterpolationConstant_ne_top (q := OAI.Analysis.Fourier.LocalSmoothing.criticalExponent n) hp)
  let C := D * (E.criticalConstant^θ * E.infinityConstant^(1-θ))
  have hC : 0 < C := mul_pos hD (mul_pos (Real.rpow_pos_of_pos E.critical_pos _)
    (Real.rpow_pos_of_pos E.infinity_pos _))
  refine ⟨C,hC,?_⟩
  intro h hh h1 f
  let L := 1+Real.log (1/h)
  have hL : 1 ≤ L := logarithm_weight_one_le hh h1
  have hLp : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have H := operator_finite_infinity_bound volume (OAI.Analysis.Fourier.LocalSmoothing.observationMeasure n)
    (fun g z => OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h z.2 g z.1)
    (fun g hg hi => measurable_frequencyWave hφ hs hh hg hi)
    (fun g k hg hk z => frequencyHalfWave_add hφ hs hh z.2 hg hk z.1)
    hq hqp (mul_pos E.critical_pos (pow_pos hLp _))
    (mul_pos E.infinity_pos (Real.rpow_pos_of_pos hh _))
    (fun g hg hi hqg => E.critical h hh h1 g hg hi hqg)
    (fun g hg hi M hM hb => E.infinity h hh h1 g hg hi M hM hb)
    f.continuous.measurable f.integrable (f.memLp _ volume)
  have hb := interpolation_factor_le (a := -((n:ℝ)-1)/2) (k := 2*n+5)
    E.critical_pos E.infinity_pos hL hh ht ht1
  rw [high_frequency_exponent hn hqp.le] at hb
  have hc : infinityInterpolationConstant (OAI.Analysis.Fourier.LocalSmoothing.criticalExponent n) p *
      .ofReal ((E.criticalConstant*L^(2*n+5))^θ *
        (E.infinityConstant*h^(-((n:ℝ)-1)/2))^(1-θ)) ≤
      .ofReal (C*h^(-OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p)*L^(2*n+5)) := by
    calc
      _ ≤ .ofReal D * .ofReal ((E.criticalConstant^θ*E.infinityConstant^(1-θ))*
          h^(-OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p)*L^(2*n+5)) := mul_le_mul' hKD (ENNReal.ofReal_le_ofReal hb)
      _ = _ := by rw [← ENNReal.ofReal_mul hD.le]; congr 1; dsimp [C]; ring
  exact H.trans (mul_le_mul' hc le_rfl)

end OAI.Analysis.Fourier.LocalSmoothing.Interpolation
end
end WrapFile0541

noncomputable section WrapFile0544
open OAI.Analysis.Fourier.Wave

open MeasureTheory Set
open scoped ENNReal ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing.Interpolation

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fixedFrequency_weighted_bound_of_kernel {n : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {χ : Space n → ℂ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    {m : Space n → ℝ} (hm : m.HasTemperateGrowth) (hne : ∀ ξ, m ξ ≠ 0)
    (hkernel : ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc (1 : ℝ) 2,
      eLpNorm (waveKernel (unweightedCutoff χ m) 1 t) 1 volume ≤ .ofReal C) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (Space n) ℂ,
      eLpNorm (fun z : Space n × ℝ => OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave χ 1 z.2 f z.1)
        (.ofReal p) (OAI.Analysis.Fourier.LocalSmoothing.observationMeasure n) ≤ .ofReal C *
          eLpNorm (OAI.Analysis.Fourier.BesselPotential.angularSchwartzMultiplier m f) (.ofReal p) volume := by
  have hd := contDiff_unweightedCutoff hχ hm hne
  have hs := hasCompactSupport_unweightedCutoff m hc
  obtain ⟨C,hC,hkernel⟩ := hkernel
  refine ⟨C,hC,?_⟩
  intro f
  have H := frequencyWave_spacetime_young hd.continuous hs (by norm_num : (0:ℝ)<1)
    (OAI.Analysis.Fourier.BesselPotential.angularSchwartzMultiplier m f).continuous.measurable
    (OAI.Analysis.Fourier.BesselPotential.angularSchwartzMultiplier m f).integrable hp hkernel
  simpa only [frequencyHalfWave_unweight χ hm hne f] using H

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem lowFrequency_bessel_bound_of_kernel {n : ℕ} {p : ℝ} (hp : 1 ≤ p) (σ : ℝ)
    (hkernel : ∀ χ : Space n → ℂ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
      ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc (1 : ℝ) 2,
        eLpNorm (waveKernel χ 1 t) 1 volume ≤ .ofReal C) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (Space n) ℂ,
      eLpNorm (fun z : Space n × ℝ => OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave OAI.Analysis.Fourier.LocalSmoothing.smoothingLowCutoff 1 z.2 f z.1)
        (.ofReal p) (OAI.Analysis.Fourier.LocalSmoothing.observationMeasure n) ≤
      .ofReal C * eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.besselPotential σ f) (.ofReal p) volume := by
  have hm := Function.hasTemperateGrowth_one_add_norm_sq_rpow (Space n) (σ/2)
  have hne (ξ : Space n) : (1+‖ξ‖^2)^(σ/2) ≠ 0 :=
    (Real.rpow_pos_of_pos (by positivity) _).ne'
  have hχ := OAI.Analysis.Fourier.LocalSmoothing.contDiff_smoothingLowCutoff n
  have hc := OAI.Analysis.Fourier.LocalSmoothing.hasCompactSupport_smoothingLowCutoff n
  obtain ⟨C,hC,hb⟩ := fixedFrequency_weighted_bound_of_kernel hp hχ hc hm hne
    (hkernel _ (contDiff_unweightedCutoff hχ hm hne) (hasCompactSupport_unweightedCutoff _ hc))
  refine ⟨C,hC,?_⟩
  intro f
  have H := hb f
  change _ ≤ .ofReal C * eLpNorm (OAI.Analysis.Fourier.BesselPotential.besselPotentialSchwartz σ f) (.ofReal p) volume at H
  simpa only [OAI.Analysis.Fourier.BesselPotential.besselPotentialSchwartz_eq] using H

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem lowFrequency_logBessel_bound_of_kernel {n : ℕ} {p : ℝ} (hp : 1 ≤ p) (s B : ℝ)
    (hkernel : ∀ χ : Space n → ℂ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
      ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc (1 : ℝ) 2,
        eLpNorm (waveKernel χ 1 t) 1 volume ≤ .ofReal C) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (Space n) ℂ,
      eLpNorm (fun z : Space n × ℝ => OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave OAI.Analysis.Fourier.LocalSmoothing.smoothingLowCutoff 1 z.2 f z.1)
        (.ofReal p) (OAI.Analysis.Fourier.LocalSmoothing.observationMeasure n) ≤
      .ofReal C * eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.logBesselPotential s B f) (.ofReal p) volume := by
  have hm := OAI.Analysis.Fourier.BesselPotential.temperate_log_bessel_weight (H := Space n) s B
  have hne (ξ : Space n) : (1+‖ξ‖^2)^(s/2) *
      Real.log (2+Real.sqrt (1+‖ξ‖^2))^B ≠ 0 := by
    apply mul_ne_zero
    · exact (Real.rpow_pos_of_pos (by positivity) _).ne'
    · apply (Real.rpow_pos_of_pos _ B).ne'
      exact Real.log_pos (by linarith [Real.sqrt_nonneg (1+‖ξ‖^2)])
  have hχ := OAI.Analysis.Fourier.LocalSmoothing.contDiff_smoothingLowCutoff n
  have hc := OAI.Analysis.Fourier.LocalSmoothing.hasCompactSupport_smoothingLowCutoff n
  obtain ⟨C,hC,hb⟩ := fixedFrequency_weighted_bound_of_kernel hp hχ hc hm hne
    (hkernel _ (contDiff_unweightedCutoff hχ hm hne) (hasCompactSupport_unweightedCutoff _ hc))
  refine ⟨C,hC,?_⟩
  intro f
  have H := hb f
  change _ ≤ .ofReal C * eLpNorm (OAI.Analysis.Fourier.BesselPotential.logBesselPotentialSchwartz s B f) (.ofReal p) volume at H
  simpa only [OAI.Analysis.Fourier.BesselPotential.logBesselPotentialSchwartz_eq] using H

end OAI.Analysis.Fourier.LocalSmoothing.Interpolation
end
end WrapFile0544

noncomputable section WrapFile0542
open OAI.Analysis.Fourier.Wave

open MeasureTheory Set
open scoped ENNReal ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing.Interpolation

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem frequency_bound_of_logarithmicRefinement (hlog : OAI.Analysis.Fourier.LocalSmoothing.LogarithmicRefinement)
    {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 2 ≤ p) {φ : Space n → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) (hz : 0 ∉ tsupport φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ f : SchwartzMap (Space n) ℂ,
      MemLp (fun z : Space n × ℝ => OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h z.2 f z.1)
        (.ofReal p) (OAI.Analysis.Fourier.LocalSmoothing.observationMeasure n) ∧
      eLpNorm (fun z : Space n × ℝ => OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h z.2 f z.1)
        (.ofReal p) (OAI.Analysis.Fourier.LocalSmoothing.observationMeasure n) ≤
      .ofReal (C * h ^ (-OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p) * (1+Real.log (1/h)) ^ (2*n+5)) *
        eLpNorm f (.ofReal p) volume := by
  obtain ⟨E⟩ := frequency_endpoints_of_logarithmicRefinement hlog hn hφ hs hz
  have Hb : ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ f : SchwartzMap (Space n) ℂ,
      eLpNorm (fun z : Space n × ℝ => OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h z.2 f z.1)
        (.ofReal p) (OAI.Analysis.Fourier.LocalSmoothing.observationMeasure n) ≤
      .ofReal (C * h ^ (-OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p) * (1+Real.log (1/h)) ^ (2*n+5)) *
        eLpNorm f (.ofReal p) volume := by
    rcases eq_or_lt_of_le hp with rfl | hp
    · refine ⟨E.twoConstant,E.two_pos,?_⟩
      intro h hh h1 f
      have H := E.two h hh h1 f f.continuous.measurable f.integrable (f.memLp _ volume)
      have hweight : 1 ≤ (1+Real.log (1/h))^(2*n+5) := one_le_pow₀ (logarithm_weight_one_le hh h1)
      have hc : E.twoConstant ≤ E.twoConstant*(1+Real.log (1/h))^(2*n+5) :=
        le_mul_of_one_le_right E.two_pos.le hweight
      simpa only [ENNReal.ofReal_ofNat,OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder_two,neg_zero,Real.rpow_zero,mul_one] using
        H.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hc) le_rfl)
    · rcases lt_trichotomy p (OAI.Analysis.Fourier.LocalSmoothing.criticalExponent n) with hpq | rfl | hqp
      · exact frequency_bound_below_critical hn hφ.continuous hs E hp hpq
      · refine ⟨E.criticalConstant,E.critical_pos,?_⟩
        intro h hh h1 f
        simpa only [smoothingOrder_of_le_critical hn (by linarith [criticalExponent_gt_two hn]) le_rfl,
          neg_zero,Real.rpow_zero,mul_one] using
          E.critical h hh h1 f f.continuous.measurable f.integrable (f.memLp _ volume)
      · exact frequency_bound_above_critical hn hφ.continuous hs E hqp
  obtain ⟨C,hC,hb⟩ := Hb
  refine ⟨C,hC,?_⟩
  intro h hh h1 f
  have H := hb h hh h1 f
  refine ⟨H.trans_lt ?_,H⟩
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (f.memLp _ volume).eLpNorm_lt_top

end OAI.Analysis.Fourier.LocalSmoothing.Interpolation
end
end WrapFile0542

noncomputable section WrapFile2017
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Module OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Dirichlet.ParameterDeformation OAI.Analysis.PDE.Concentration

variable {Z T E F P V ι : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {e : E ≃L[ℝ] P × V} {b : Basis ι ℝ P} {r : E → ℝ}

omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace T] [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem flowPullback_periodic (D : OAI.Analysis.PDE.Dirichlet.ParameterDeformation.PeriodicDomainDeformation (Z := T) e b r)
    {f : Z × E → F} (hf : ∀ z, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => f (z,x))) (z : Z) (t : T) :
    OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => flowPullback D.map f ((z,t),x)) := by
  apply OAI.Analysis.PDE.Concentration.latticePeriodic_of_basis_periods
  intro i x
  let l : Submodule.span ℤ (Set.range b) := ⟨b i,Submodule.subset_span (Set.mem_range_self i)⟩
  change f (z,D.map (t,x+e.symm ((l:P),0))) = f (z,D.map (t,x))
  rw [D.equivariant]
  exact OAI.Analysis.PDE.Dirichlet.ParameterDeformation.latticePeriodic_add_shift e b (hf z) _ l

omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace T] [Fintype ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem flowJacobian_periodic (D : OAI.Analysis.PDE.Dirichlet.ParameterDeformation.PeriodicDomainDeformation (Z := T) e b r)
    {J : Z × E → E →L[ℝ] E} (hJ : ∀ z, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => J (z,x)))
    (z : Z) (t : T) (ht : ‖t‖ < D.radius) :
    OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => flowJacobian D.map J ((z,t),x)) := by
  apply OAI.Analysis.PDE.Concentration.latticePeriodic_of_basis_periods
  intro i x
  let l : Submodule.span ℤ (Set.range b) := ⟨b i,Submodule.subset_span (Set.mem_range_self i)⟩
  have hA := OAI.Analysis.PDE.Dirichlet.ParameterDeformation.inverseJacobian_periodic t (D.bijective t ht) (e.symm ((l:P),0))
    (D.equivariant t l) x
  have hp := OAI.Analysis.PDE.Dirichlet.ParameterDeformation.latticePeriodic_add_shift e b (flowPullback_periodic D hJ z t) x l
  change flowPullback D.map J ((z,t),x+e.symm ((l:P),0)) =
    flowPullback D.map J ((z,t),x) at hp
  change (OAI.Analysis.PDE.Dirichlet.ParameterDeformation.inverseJacobian D.map (t,x+e.symm ((l:P),0))).comp
    (flowPullback D.map J ((z,t),x+e.symm ((l:P),0))) = _
  rw [hA,hp]
  rfl

omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace T] [Fintype ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem flowCurvature_periodic (D : OAI.Analysis.PDE.Dirichlet.ParameterDeformation.PeriodicDomainDeformation (Z := T) e b r)
    {J : Z × E → E →L[ℝ] E} (hJ : ∀ z, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => J (z,x)))
    {K : Z × E → E →L[ℝ] E →L[ℝ] E} (hK : ∀ z, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => K (z,x)))
    (z : Z) (t : T) (ht : ‖t‖ < D.radius) :
    OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => flowCurvature D.map J K ((z,t),x)) := by
  apply OAI.Analysis.PDE.Concentration.latticePeriodic_of_basis_periods
  intro i x
  let l : Submodule.span ℤ (Set.range b) := ⟨b i,Submodule.subset_span (Set.mem_range_self i)⟩
  have hA := OAI.Analysis.PDE.Dirichlet.ParameterDeformation.inverseJacobian_periodic t (D.bijective t ht) (e.symm ((l:P),0))
    (D.equivariant t l) x
  have hB := OAI.Analysis.PDE.Dirichlet.ParameterDeformation.inverseHessian_periodic t (D.bijective t ht) (e.symm ((l:P),0))
    (D.equivariant t l) x
  have hj := OAI.Analysis.PDE.Dirichlet.ParameterDeformation.latticePeriodic_add_shift e b (flowPullback_periodic D hJ z t) x l
  have hk := OAI.Analysis.PDE.Dirichlet.ParameterDeformation.latticePeriodic_add_shift e b (flowPullback_periodic D hK z t) x l
  change flowPullback D.map J ((z,t),x+e.symm ((l:P),0)) =
    flowPullback D.map J ((z,t),x) at hj
  change flowPullback D.map K ((z,t),x+e.symm ((l:P),0)) =
    flowPullback D.map K ((z,t),x) at hk
  change composeInverseCurvature (OAI.Analysis.PDE.Dirichlet.ParameterDeformation.inverseJacobian D.map (t,x+e.symm ((l:P),0)))
    (OAI.Analysis.PDE.Dirichlet.ParameterDeformation.inverseHessian D.map (t,x+e.symm ((l:P),0)))
    (flowPullback D.map J ((z,t),x+e.symm ((l:P),0)))
    (flowPullback D.map K ((z,t),x+e.symm ((l:P),0))) = _
  rw [hA,hB,hj,hk]
  rfl

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile2017

noncomputable section WrapFile2018
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Metric Module OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Dirichlet.ParameterDeformation
open OAI.Analysis.PDE.Schauder OAI.Analysis.Normed.Function.Holder
open scoped ContDiff

variable {Z T : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]
  {m : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 → ℝ} {α : ℝ} {U : Set Z}

omit [CompleteSpace T] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_flow_parameterJetFields
    (D : OAI.Analysis.PDE.Dirichlet.ParameterDeformation.PeriodicDomainDeformation (Z := T) e b r)
    {C : Set V} (hC : IsCompact C) (hr : Continuous r) (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hα : 0 ≤ α) (hα1 : α ≤ 1) (hU : IsOpen U)
    (J : Z × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) → (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4)) (K : Z × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) → (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4))
    (B : Z × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) → (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) →L[ℝ] ℝ) (F : Z × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) → ℝ)
    (hJ : ContDiff ℝ ∞ J) (hK : ContDiff ℝ ∞ K)
    (hB : ContDiff ℝ ∞ B) (hF : ContDiff ℝ ∞ F)
    (hJp : ∀ z, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => J (z,x)))
    (hKp : ∀ z, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => K (z,x)))
    (hBp : ∀ z, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => B (z,x)))
    (hFp : ∀ z, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => F (z,x))) :
    ∃ C : OAI.Analysis.PDE.Schauder.ParameterJetFields r α (U ×ˢ {t : T | ‖t‖ < D.radius}) e b,
      (∀ z ∈ U ×ˢ {t : T | ‖t‖ < D.radius}, ∀ x : {x | r x ≤ 0},
        OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.jacobian z) x = flowJacobian D.map J (z,x)) ∧
      (∀ z ∈ U ×ˢ {t : T | ‖t‖ < D.radius}, ∀ x : {x | r x ≤ 0},
        OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.curvature z) x = flowCurvature D.map J K (z,x)) ∧
      (∀ z ∈ U ×ˢ {t : T | ‖t‖ < D.radius}, ∀ x : {x | r x ≤ 0},
        OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.background z) x = flowPullback D.map B (z,x)) ∧
      (∀ z ∈ U ×ˢ {t : T | ‖t‖ < D.radius}, ∀ x : {x | r x ≤ 0},
        OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.source z) x = flowPullback D.map F (z,x)) := by
  have hI : IsOpen {t : T | ‖t‖ < D.radius} := isOpen_lt continuous_norm continuous_const
  apply OAI.Analysis.PDE.Schauder.exists_parameterJetFields e b hC hr hrp hbounded hα hα1 (hU.prod hI)
    (flowJacobian D.map J) (flowCurvature D.map J K) (flowPullback D.map B) (flowPullback D.map F)
  · exact (contDiffOn_flowJacobian hI D.smooth D.inverse_smooth hJ).mono (fun p hp => hp.2)
  · exact (contDiffOn_flowCurvature hI D.smooth D.inverse_smooth hJ hK).mono (fun p hp => hp.2)
  · exact (contDiff_flowPullback D.smooth hB).contDiffOn
  · exact (contDiff_flowPullback D.smooth hF).contDiffOn
  · intro p hp
    exact flowJacobian_periodic D hJp p.1 p.2 hp.2
  · intro p hp
    exact flowCurvature_periodic D hJp hKp p.1 p.2 hp.2
  · intro p hp
    exact flowPullback_periodic D hBp p.1 p.2
  · intro p hp
    exact flowPullback_periodic D hFp p.1 p.2

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile2018

noncomputable section WrapFile1952
noncomputable section
open Set Filter Metric Module
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
namespace OAI.Analysis.PDE.Dirichlet.ParameterDeformation

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

variable {m n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem HasGeometricSolutionFamilies.exists_smooth_chart_representative
    [Nontrivial (CoordinateSpace n 4)] (j : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] (CoordinateSpace n 4))
    {e : (CoordinateSpace n 4) ≃L[ℝ] P × V} {b : Basis ι ℝ P} {r ψ B : (CoordinateSpace n 4) → ℝ}
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (ℓ : (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) (ν : (EuclideanSpace ℝ (Fin m))) (hν : ℓ ν = 1)
    (hc : ParameterDeformation.HasGeometricSolutionFamilies (Z := ℓ.ker) e b r ψ B hΩD α)
    (hi : ∀ x, r x < 0 → ContDiffAt ℝ ∞ ψ x)
    (hr : ContDiff ℝ 3 r) (hrp : LatticePeriodic e b r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hψ : ContDiff ℝ 2 ψ) (hB : ContDiff ℝ ∞ B)
    (G : (EuclideanSpace ℝ (Fin m)) → (CoordinateSpace n 4)) (P' : (CoordinateSpace n 4) → (EuclideanSpace ℝ (Fin m))) (hG : ContDiff ℝ ∞ G) (hP : ContDiff ℝ ∞ P')
    (load : (CoordinateSpace n 4) → ℝ) (hl : ContDiff ℝ ∞ load)
    {R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1)
    (hGS : MapsTo G ({x | 0 ≤ ℓ x} ∩ ball 0 R) {x | r x ≤ 0})
    (hPG : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ ball 0 R), (fun y ↦ P' (G y)) =ᶠ[𝓝 x] id)
    (hGP : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ ball 0 R), (fun y ↦ G (P' y)) =ᶠ[𝓝 (G x)] id)
    (c : ℝ) (hcpos : 0 < c)
    (hlevel : ∀ z ∈ ball (0 : (EuclideanSpace ℝ (Fin m))) 1, r (G z) = -c * ℓ z)
    (hpos : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ ball 0 R),
      (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ (G x))).PosDef)
    (he : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ ball 0 R),
      OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ (G x)) = load (G x)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ R ∧ ∃ g : (EuclideanSpace ℝ (Fin m)) → ℝ, ContDiff ℝ ∞ g ∧
      EqOn g (ψ ∘ G) ({x | 0 ≤ ℓ x} ∩ closedBall 0 ρ) := by
  have hzero : (0 : (EuclideanSpace ℝ (Fin m))) ∈ {x | 0 ≤ ℓ x} ∩ ball 0 R := by
    simp only [mem_inter_iff,Set.mem_ofPred_eq,map_zero,le_refl,true_and,mem_ball,dist_self]
    exact hR
  obtain ⟨O,hO,hzeroO,ht⟩ := hc.all_mixed_tangent_orders hr hrp hreg
    j G P' hG hP (hPG 0 hzero) ((-c) • ℓ) 0 (by
      intro z hz
      simpa only [zero_add,smul_apply,smul_eq_mul] using hlevel z hz)
    ℓ.ker.subtypeL (by
      intro t
      change (-c) * ℓ (t : (EuclideanSpace ℝ (Fin m))) = 0
      rw [show ℓ (t : (EuclideanSpace ℝ (Fin m))) = 0 from t.property,mul_zero]) hGS
  obtain ⟨ε,hε,hεO⟩ := Metric.isOpen_iff.mp hO 0 hzeroO
  let R₀ := min R ε
  have hR₀ : 0 < R₀ := lt_min hR hε
  have hsmall : {x | 0 ≤ ℓ x} ∩ ball 0 R₀ ⊆ {x | 0 ≤ ℓ x} ∩ ball 0 R :=
    fun x hx ↦ ⟨hx.1,ball_subset_ball (min_le_left _ _) hx.2⟩
  have hsmallO : {x | 0 ≤ ℓ x} ∩ ball 0 R₀ ⊆
      ({x | 0 ≤ ℓ x} ∩ ball 0 R) ∩ O :=
    fun x hx ↦ ⟨hsmall hx,hεO (ball_subset_ball (min_le_right _ _) hx.2)⟩
  have hs : ContDiffOn ℝ ∞ (ψ ∘ G) ({x | 0 ≤ ℓ x} ∩ ball 0 R₀) := by
    apply contDiffOn_infty_moore_chart hψ hB G P' hG hP load hl ℓ ν hν isOpen_ball
      (fun x hx ↦ hPG x (hsmall hx)) (fun x hx ↦ hGP x (hsmall hx))
    · intro x hx hp
      apply hi (G x)
      rw [hlevel x (ball_subset_ball ((min_le_left _ _).trans hR1) hx)]
      exact mul_neg_of_neg_of_pos (neg_neg_of_pos hcpos) hp
    · intro N v
      exact (ht N v).mono hsmallO
    · exact fun x hx ↦ hpos x (hsmall hx)
    · exact fun x hx ↦ he x (hsmall hx)
  obtain ⟨g,hg,hgeq⟩ := OAI.Analysis.Calculus.SmoothExtension.exists_smooth_extension_of_halfball
    ℓ ν hν (ψ ∘ G) R₀ hR₀ (by simpa only [inter_comm] using hs)
  refine ⟨R₀/8,by positivity,?_,g,hg,?_⟩
  · have hle : R₀ ≤ R := min_le_left _ _
    linarith
  · intro x hx
    exact hgeq ⟨closedBall_subset_ball (by linarith : R₀/8 < R₀/4) hx.2,hx.1⟩

end OAI.Analysis.PDE.Dirichlet.ParameterDeformation
end
end WrapFile1952

noncomputable section WrapFile1953
noncomputable section
open Set Filter Metric Module
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
namespace OAI.Analysis.PDE.Dirichlet.ParameterDeformation

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore OAI.Analysis.PDE.Elliptic

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_smooth_boundary_representative_of_parameter_families
    [Nontrivial (CoordinateSpace n 4)] (hn : 1 ≤ n)
    {e : (CoordinateSpace n 4) ≃L[ℝ] P × V} {b : Basis ι ℝ P} {r ψ B : (CoordinateSpace n 4) → ℝ}
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hc : ∀ k : Fin (n*4), ParameterDeformation.HasGeometricSolutionFamilies
      (Z := (EuclideanSpace.proj k : (EuclideanSpace ℝ (Fin (n*4))) →L[ℝ] ℝ).ker) e b r ψ B hΩD α)
    (hi : ∀ x, r x < 0 → ContDiffAt ℝ ∞ ψ x)
    (hr : ContDiff ℝ ∞ r) (hrp : LatticePeriodic e b r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hψ : ContDiff ℝ 2 ψ) (hB : ContDiff ℝ ∞ B)
    (load : (CoordinateSpace n 4) → ℝ) (hl : ContDiff ℝ ∞ load)
    (hpos : ∀ x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef)
    (he : ∀ x, r x ≤ 0 → OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) = load x)
    {a : (CoordinateSpace n 4)} (ha : r a = 0) :
    ∃ O : Set (CoordinateSpace n 4), IsOpen O ∧ a ∈ O ∧ ∃ g : (CoordinateSpace n 4) → ℝ, ContDiff ℝ ∞ g ∧
      ∀ x ∈ O, r x ≤ 0 → g x = ψ x := by
  let j : (EuclideanSpace ℝ (Fin (n*4))) ≃ₗᵢ[ℝ] (CoordinateSpace n 4) := (flattenFourSlots n).symm
  let r' : (EuclideanSpace ℝ (Fin (n*4))) → ℝ := r ∘ j
  let a' : (EuclideanSpace ℝ (Fin (n*4))) := j.symm a
  let k : Fin (n*4) := ⟨0,by omega⟩
  have hr' : ContDiff ℝ ∞ r' := hr.comp j.toContinuousLinearEquiv.contDiff
  have ha' : r' a' = 0 := by simpa [r',a'] using ha
  have hreg' := regular_level_comp_equiv j.toContinuousLinearEquiv
    (hr.differentiable (by simp)) hreg
  obtain ⟨c,C,G₀,P₀,hcpos,hC,hG₀,hP₀,hGzero,hchart⟩ :=
    OAI.Analysis.PDE.Elliptic.exists_smooth_bounded_coordinate_chart k hr' a' (hreg' a' ha') isOpen_univ (mem_univ a')
  have hinv := (hchart 0 (mem_closedBall_self (by norm_num))).2.1
  obtain ⟨hPa,RV,hRV,W,hW,haW,hballW,hGP₀,hPW⟩ :=
    OAI.Analysis.PDE.Elliptic.exists_inverse_chart_neighborhood (hP₀.of_le (by simp)) (hG₀.of_le (by simp))
      hGzero hinv (show (0 : ℝ) < 1 by norm_num)
  have hpre : IsOpen (G₀ ⁻¹' W) := hW.preimage hG₀.continuous
  have hzero : (0 : (EuclideanSpace ℝ (Fin (n*4)))) ∈ G₀ ⁻¹' W := by simpa only [mem_preimage,hGzero] using haW
  obtain ⟨ε,hε,hεW⟩ := Metric.isOpen_iff.mp hpre 0 hzero
  let R : ℝ := min 1 ε
  have hR : 0 < R := lt_min zero_lt_one hε
  have hR1 : R ≤ 1 := min_le_left _ _
  have hRε : R ≤ ε := min_le_right _ _
  let G : (EuclideanSpace ℝ (Fin (n*4))) → (CoordinateSpace n 4) := j ∘ G₀
  let P' : (CoordinateSpace n 4) → (EuclideanSpace ℝ (Fin (n*4))) := P₀ ∘ j.symm
  have hG : ContDiff ℝ ∞ G := j.toContinuousLinearEquiv.contDiff.comp hG₀
  have hP : ContDiff ℝ ∞ P' := hP₀.comp j.symm.toContinuousLinearEquiv.contDiff
  have hG0 : G 0 = a := by simp [G,hGzero,a']
  have hlevel (z : (EuclideanSpace ℝ (Fin (n*4)))) (hz : z ∈ ball 0 1) : r (G z) = -c * z k := by
    have hb : z ∈ closedBall 0 2 := ball_subset_closedBall (ball_subset_ball (by norm_num) hz)
    have hh := (hchart z hb).2.2.1
    simpa only [ha',sub_zero,r',G,Function.comp_apply] using hh
  have hside (z : (EuclideanSpace ℝ (Fin (n*4)))) (hz : z ∈ ({z | 0 ≤ z k} ∩ ball 0 R)) : r (G z) ≤ 0 := by
    rw [hlevel z (ball_subset_ball hR1 hz.2)]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hcpos.le) hz.1
  have hPG (z : (EuclideanSpace ℝ (Fin (n*4)))) (hz : z ∈ ({z | 0 ≤ z k} ∩ ball 0 R)) :
      (fun y ↦ P' (G y)) =ᶠ[𝓝 z] id := by
    have hb : z ∈ closedBall 0 2 :=
      ball_subset_closedBall (ball_subset_ball (hR1.trans (by norm_num)) hz.2)
    simpa only [G,P',Function.comp_apply,j.symm_apply_apply] using (hchart z hb).2.1
  have hGP (z : (EuclideanSpace ℝ (Fin (n*4)))) (hz : z ∈ ({z | 0 ≤ z k} ∩ ball 0 R)) :
      (fun y ↦ G (P' y)) =ᶠ[𝓝 (G z)] id := by
    have hzW : G₀ z ∈ W := hεW (ball_subset_ball hRε hz.2)
    have hw : G z ∈ j.symm ⁻¹' W := by simpa [G] using hzW
    filter_upwards [(hW.preimage j.symm.continuous).mem_nhds hw] with y hy
    change j (G₀ (P₀ (j.symm y))) = y
    rw [hGP₀ _ hy,j.apply_symm_apply]
  obtain ⟨ρ,hρ,hρR,g,hg,hgeq⟩ := (hc k).exists_smooth_chart_representative j
    (EuclideanSpace.proj k) (EuclideanSpace.single k 1) (by simp) hi
    (hr.of_le (by simp)) hrp hreg hψ hB G P' hG hP load hl hR hR1
    hside hPG hGP c hcpos hlevel (fun z hz ↦ hpos _ (hside z hz)) (fun z hz ↦ he _ (hside z hz))
  let O : Set (CoordinateSpace n 4) := (j.symm ⁻¹' W) ∩ P' ⁻¹' ball 0 ρ
  have hO : IsOpen O := (hW.preimage j.symm.continuous).inter (isOpen_ball.preimage hP.continuous)
  have haO : a ∈ O := by
    refine ⟨haW,?_⟩
    change dist (P₀ (j.symm a)) 0 < ρ
    rw [show P₀ (j.symm a) = 0 from hPa,dist_self]
    exact hρ
  refine ⟨O,hO,haO,fun x ↦ g (P' x),hg.comp hP,?_⟩
  intro x hx hxr
  have hGPx : G (P' x) = x := by
    change j (G₀ (P₀ (j.symm x))) = x
    rw [hGP₀ _ hx.1,j.apply_symm_apply]
  have hPx1 : P' x ∈ ball 0 1 := ball_subset_ball (hρR.trans hR1) hx.2
  have hsign : 0 ≤ (P' x) k := by
    have hh := hlevel (P' x) hPx1
    rw [hGPx] at hh
    nlinarith
  exact (hgeq ⟨hsign,ball_subset_closedBall hx.2⟩).trans (congrArg ψ hGPx)

end OAI.Analysis.PDE.Dirichlet.ParameterDeformation
end
end WrapFile1953

noncomputable section WrapFile1957
noncomputable section
open Set Module
open scoped Topology ContDiff ComplexOrder Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Dirichlet.ParameterDeformation

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_smooth_periodic_representative_of_parameter_families
    [Nontrivial (CoordinateSpace n 4)] (hn : 1 ≤ n)
    {e : (CoordinateSpace n 4) ≃L[ℝ] P × V} {b : Basis ι ℝ P} {K : Set V} (hK : IsCompact K)
    {r ψ B : (CoordinateSpace n 4) → ℝ} {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hci : ParameterDeformation.HasGeometricSolutionFamilies (Z := (CoordinateSpace n 4)) e b r ψ B hΩD α)
    (hct : ∀ k : Fin (n*4), ParameterDeformation.HasGeometricSolutionFamilies
      (Z := (EuclideanSpace.proj k : (EuclideanSpace ℝ (Fin (n*4))) →L[ℝ] ℝ).ker) e b r ψ B hΩD α)
    (hr : ContDiff ℝ ∞ r) (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hψ : ContDiff ℝ 2 ψ) (hψp : LatticePeriodic e b ψ) (hB : ContDiff ℝ ∞ B)
    (load : (CoordinateSpace n 4) → ℝ) (hl : ContDiff ℝ ∞ load)
    (hpos : ∀ x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef)
    (he : ∀ x, r x ≤ 0 → OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) = load x) :
    ∃ g : (CoordinateSpace n 4) → ℝ, ContDiff ℝ ∞ g ∧ LatticePeriodic e b g ∧
      (∀ x, r x ≤ 0 → g x = ψ x) ∧
      (∀ x, r x ≤ 0 → fderiv ℝ g x = fderiv ℝ ψ x) ∧
      (∀ x, r x ≤ 0 → fderiv ℝ (fderiv ℝ g) x = fderiv ℝ (fderiv ℝ ψ) x) := by
  have hi : ∀ x, r x < 0 → ContDiffAt ℝ ∞ ψ x :=
    fun x hx ↦ hci.contDiffAt_interior hr.continuous hrp hB hx
  apply exists_smooth_periodic_representative_with_jets e b hK (hr.of_le (by simp))
    hrp hbounded hreg ψ hψ hψp hi
  intro a ha
  obtain ⟨O,hO,haO,g,hg,heq⟩ := ParameterDeformation.exists_smooth_boundary_representative_of_parameter_families
    hn hct hi hr hrp hreg hψ hB load hl hpos he ha
  exact ⟨O,hO,haO,g,hg.contDiffOn,heq⟩

end OAI.Analysis.PDE.Dirichlet.ParameterDeformation
end
end WrapFile1957
