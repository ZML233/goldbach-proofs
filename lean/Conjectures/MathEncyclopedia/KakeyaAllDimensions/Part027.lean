import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part011
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part018
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part019
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part020

noncomputable section WrapFile0403
open Set
open scoped Matrix ComplexOrder

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreDifferential_one_lower {n : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hA : (OAI.OLinearAlgebra.Moore.complexify A).PosDef)
    {M : ℝ} (hM : OAI.OLinearAlgebra.Moore.mooreDet n A ≤ M) :
    OAI.OLinearAlgebra.Moore.mooreDet n A / (2 * (M ^ 2 + 1)) ≤ OAI.OLinearAlgebra.Moore.mooreDifferential n A 1 := by
  let : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨C, hAC, hCA⟩ := OAI.OLinearAlgebra.Moore.exists_quaternion_inverse_of_complexify_posDef A hA
  have hC := OAI.OLinearAlgebra.Moore.complexify_inverse_posDef n A C hA hAC
  have hac : OAI.OLinearAlgebra.Moore.complexify A * OAI.OLinearAlgebra.Moore.complexify C = 1 := by
    rw [← OAI.OLinearAlgebra.Moore.complexify_mul, hAC, OAI.OLinearAlgebra.Moore.complexify_one]
  have hpos := OAI.OLinearAlgebra.Moore.mooreDet_pos_of_complexify_posDef A hA
  have hmb : (OAI.OLinearAlgebra.Moore.complexify A).det.re ≤ M ^ 2 := by
    rw [← OAI.OLinearAlgebra.Moore.mooreDet_sq_eq_complexify_det_of_posDef A hA]
    nlinarith
  have ht := complex_inverse_trace_lower (OAI.OLinearAlgebra.Moore.complexify A) (OAI.OLinearAlgebra.Moore.complexify C) hA hC hac hmb
  rw [OAI.OLinearAlgebra.Moore.complexify_trace_real] at ht
  rw [OAI.OLinearAlgebra.Moore.mooreDifferential_inverse n A 1 C (OAI.OLinearAlgebra.Moore.isHermitian_of_complexify hA.isHermitian)
    (by simp) hAC hCA, Matrix.mul_one]
  have hden : 0 < M ^ 2 + 1 := by positivity
  have ht' := (div_le_iff₀ hden).mp ht
  have hm := mul_le_mul_of_nonneg_left ht' hpos.le
  apply (div_le_iff₀ (by positivity : 0 < 2 * (M ^ 2 + 1))).mpr
  nlinarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreDifferential_defining_lower {n : ℕ} (hn : 1 ≤ n)
    (A R : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hA : (OAI.OLinearAlgebra.Moore.complexify A).PosDef)
    {m M r₀ : ℝ} (hr₀ : 0 < r₀) (hmin : m ≤ OAI.OLinearAlgebra.Moore.mooreDet n A) (hmax : OAI.OLinearAlgebra.Moore.mooreDet n A ≤ M)
    (hR : (OAI.OLinearAlgebra.Moore.complexify (R - r₀ • (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)))).PosSemidef) :
    r₀ * (m / (2 * (M ^ 2 + 1))) ≤ OAI.OLinearAlgebra.Moore.mooreDifferential n A R := by
  have hI := mooreDifferential_one_lower hn A hA hmax
  have hquot : m / (2 * (M ^ 2 + 1)) ≤ OAI.OLinearAlgebra.Moore.mooreDet n A / (2 * (M ^ 2 + 1)) :=
    div_le_div_of_nonneg_right hmin (by positivity)
  have hbound := mul_le_mul_of_nonneg_left (hquot.trans hI) hr₀.le
  have hdiff := OAI.OLinearAlgebra.Moore.mooreDifferential_nonneg_of_posDef A (R - r₀ • 1) hA hR
  have hsplit : OAI.OLinearAlgebra.Moore.mooreDifferential n A R =
      OAI.OLinearAlgebra.Moore.mooreDifferential n A (R - r₀ • 1) + r₀ * OAI.OLinearAlgebra.Moore.mooreDifferential n A 1 := by
    calc
      OAI.OLinearAlgebra.Moore.mooreDifferential n A R = OAI.OLinearAlgebra.Moore.mooreDifferential n A ((R - r₀ • 1) + r₀ • 1) := by
        rw [sub_add_cancel]
      _ = _ := by rw [OAI.OLinearAlgebra.Moore.mooreDifferential_add, OAI.OLinearAlgebra.Moore.mooreDifferential_smul]
  rw [hsplit]
  linarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionic_gradient_estimate {n : ℕ} (hn : 1 ≤ n)
    {K : Set (CoordinateSpace n 4)} (hK : IsCompact K)
    {ψ r F : CoordinateSpace n 4 → ℝ} (hψ : ContDiff ℝ 3 ψ) (hr : ContDiff ℝ 2 r)
    (hF : DifferentiableOn ℝ F (interior K))
    (hA : ∀ x ∈ interior K, (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef)
    (heq : ∀ x ∈ interior K, OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) = F x)
    (v : CoordinateSpace n 4) {m M r₀ L B : ℝ} (hm : 0 < m) (hr₀ : 0 < r₀) (hL : 0 ≤ L)
    (hdataBounds : ∀ x ∈ interior K, m ≤ F x ∧ F x ≤ M)
    (hconvex : ∀ x ∈ interior K,
      (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x - r₀ •
        (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)))).PosSemidef)
    (hdata : ∀ x ∈ interior K, |directionalDerivative F v x| ≤ L)
    (hboundary : ∀ x ∈ K, x ∉ interior K → |directionalDerivative ψ v x| ≤ B)
    (hrbd : ∀ x ∈ K, x ∉ interior K → r x = 0) :
    ∀ x ∈ K, |directionalDerivative ψ v x| ≤
      B - (L / (r₀ * (m / (2 * (M ^ 2 + 1))))) * r x := by
  apply quaternionic_gradient_estimate_of_barrier_coercivity hn hK hψ hr hF hA heq v
    (by positivity) hL ?_ hdata hboundary hrbd
  intro x hx
  apply mooreDifferential_defining_lower hn _ _ (hA x hx) hr₀
  · rw [heq x hx]
    exact (hdataBounds x hx).1
  · rw [heq x hx]
    exact (hdataBounds x hx).2
  · exact hconvex x hx

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionic_gradient_norm_estimate {n : ℕ} (hn : 1 ≤ n)
    {K : Set (CoordinateSpace n 4)} (hK : IsCompact K)
    {ψ r F : CoordinateSpace n 4 → ℝ} (hψ : ContDiff ℝ 3 ψ) (hr : ContDiff ℝ 2 r)
    (hF : DifferentiableOn ℝ F (interior K))
    (hA : ∀ x ∈ interior K, (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef)
    (heq : ∀ x ∈ interior K, OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) = F x)
    {m M r₀ L B : ℝ} (hm : 0 < m) (hr₀ : 0 < r₀) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hdataBounds : ∀ x ∈ interior K, m ≤ F x ∧ F x ≤ M)
    (hconvex : ∀ x ∈ interior K,
      (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x - r₀ •
        (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)))).PosSemidef)
    (hdata : ∀ x ∈ interior K, ‖fderiv ℝ F x‖ ≤ L)
    (hboundary : ∀ x ∈ K, x ∉ interior K → ‖fderiv ℝ ψ x‖ ≤ B)
    (hrbd : ∀ x ∈ K, x ∉ interior K → r x = 0)
    (hrnonpos : ∀ x ∈ K, r x ≤ 0) :
    ∀ x ∈ K, ‖fderiv ℝ ψ x‖ ≤ B - (L / (r₀ * (m / (2 * (M ^ 2 + 1))))) * r x := by
  let κ : ℝ := r₀ * (m / (2 * (M ^ 2 + 1)))
  have hκ : 0 < κ := by dsimp [κ]; positivity
  intro x hx
  change ‖fderiv ℝ ψ x‖ ≤ B - (L / κ) * r x
  apply ContinuousLinearMap.opNorm_le_bound _ (by
    have : (L / κ) * r x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (div_nonneg hL hκ.le) (hrnonpos x hx)
    linarith)
  intro v
  have hd : ∀ y ∈ interior K, |directionalDerivative F v y| ≤ L * ‖v‖ := by
    intro y hy
    calc
      |directionalDerivative F v y| ≤ ‖fderiv ℝ F y‖ * ‖v‖ := by
        simpa only [directionalDerivative, Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm (fderiv ℝ F y) v
      _ ≤ L * ‖v‖ := mul_le_mul_of_nonneg_right (hdata y hy) (norm_nonneg v)
  have hb : ∀ y ∈ K, y ∉ interior K → |directionalDerivative ψ v y| ≤ B * ‖v‖ := by
    intro y hy hyi
    calc
      |directionalDerivative ψ v y| ≤ ‖fderiv ℝ ψ y‖ * ‖v‖ := by
        simpa only [directionalDerivative, Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm (fderiv ℝ ψ y) v
      _ ≤ B * ‖v‖ := mul_le_mul_of_nonneg_right (hboundary y hy hyi) (norm_nonneg v)
  have hv := quaternionic_gradient_estimate hn hK hψ hr hF hA heq v hm hr₀
    (mul_nonneg hL (norm_nonneg v)) hdataBounds hconvex hd hb hrbd x hx
  change |directionalDerivative ψ v x| ≤ B * ‖v‖ - ((L * ‖v‖) / κ) * r x at hv
  rw [show B * ‖v‖ - ((L * ‖v‖) / κ) * r x = (B - (L / κ) * r x) * ‖v‖ by ring] at hv
  simpa only [directionalDerivative, Real.norm_eq_abs] using hv

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile0403

noncomputable section WrapFile0866
open Filter Set
open scoped Topology ComplexOrder

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreLinearization_second_directional_ge {n : ℕ}
    {ψ F : CoordinateSpace n 4 → ℝ} (hψ : ContDiff ℝ 4 ψ)
    {Ω : Set (CoordinateSpace n 4)} (hΩ : IsOpen Ω)
    (hA : ∀ x ∈ Ω, (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef)
    (heq : ∀ x ∈ Ω, OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) = F x)
    (v : CoordinateSpace n 4) {x : CoordinateSpace n 4} (hx : x ∈ Ω) :
    F x * deriv (deriv (fun t : ℝ ↦ Real.log (F (x + t • v)))) 0 ≤
      mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ)
        (directionalDerivative (directionalDerivative ψ v) v) x := by
  have hψ3 : ContDiff ℝ 3 ψ := hψ.of_le (by norm_num)
  have hv3 : ContDiff ℝ 3 (directionalDerivative ψ v) :=
    contDiff_directionalDerivative hψ (by norm_num) v
  have hv2 : ContDiff ℝ 2 (directionalDerivative ψ v) := hv3.of_le (by norm_num)
  have hvv2 : ContDiff ℝ 2 (directionalDerivative (directionalDerivative ψ v) v) :=
    contDiff_directionalDerivative hv3 (by norm_num) v
  have hc : Continuous (fun t : ℝ ↦ x + t • v) := by fun_prop
  have ht : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝 0) (𝓝 x) := by
    simpa using hc.tendsto 0
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, x + t • v ∈ Ω := ht.eventually (hΩ.mem_nhds hx)
  have hpos : (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ (x + (0 : ℝ) • v))).PosDef := by
    simpa only [zero_smul, add_zero] using hA x hx
  have hD (i j : Fin n) :
      HasDerivAt (fun t : ℝ ↦ quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (directionalDerivative ψ v)
        (x + t • v) i j)
        (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (directionalDerivative (directionalDerivative ψ v) v) x i j) 0 := by
    simpa only [zero_smul, add_zero] using hasDerivAt_quaternionHessian_path OAI.Analysis.Calculus.Quaternion.fourSlots hv3 x v 0 i j
  have hlocal : ∀ᶠ t : ℝ in 𝓝 0,
      (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ (x + t • v))).PosDef ∧
      (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (directionalDerivative ψ v) (x + t • v)).IsHermitian ∧
      ∀ i j, HasDerivAt (fun s : ℝ ↦ quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ (x + s • v) i j)
        (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (directionalDerivative ψ v) (x + t • v) i j) t := by
    filter_upwards [hnear] with t ht
    exact ⟨hA _ ht, quaternionHessian_isHermitian OAI.Analysis.Calculus.Quaternion.fourSlots hv2.contDiffAt,
      hasDerivAt_quaternionHessian_path OAI.Analysis.Calculus.Quaternion.fourSlots hψ3 x v t⟩
  have hb := OAI.OLinearAlgebra.Moore.mooreDifferential_second_derivative_bound
    (fun t : ℝ ↦ quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ (x + t • v))
    (fun t : ℝ ↦ quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (directionalDerivative ψ v) (x + t • v))
    (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (directionalDerivative (directionalDerivative ψ v) v) x) 0
    hpos (quaternionHessian_isHermitian OAI.Analysis.Calculus.Quaternion.fourSlots hv2.contDiffAt)
    (quaternionHessian_isHermitian OAI.Analysis.Calculus.Quaternion.fourSlots hvv2.contDiffAt)
    (hasDerivAt_quaternionHessian_path OAI.Analysis.Calculus.Quaternion.fourSlots hψ3 x v 0) hD hlocal
  have hlog : (fun t : ℝ ↦ Real.log (OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ (x + t • v))))
      =ᶠ[𝓝 0] (fun t : ℝ ↦ Real.log (F (x + t • v))) := by
    filter_upwards [hnear] with t ht
    rw [heq _ ht]
  rw [hlog.deriv.deriv_eq] at hb
  simpa only [zero_smul, add_zero, heq x hx, mooreLinearization] using hb

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionic_second_directional_estimate_of_barrier_coercivity {n : ℕ} (hn : 1 ≤ n)
    {K : Set (CoordinateSpace n 4)} (hK : IsCompact K)
    {ψ r F : CoordinateSpace n 4 → ℝ} (hψ : ContDiff ℝ 4 ψ) (hr : ContDiff ℝ 2 r)
    (hA : ∀ x ∈ interior K, (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef)
    (heq : ∀ x ∈ interior K, OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) = F x)
    (v : CoordinateSpace n 4) {κ L B : ℝ} (hκ : 0 < κ) (hL : 0 ≤ L)
    (hcoercive : ∀ x ∈ interior K, κ ≤ mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ) r x)
    (hdata : ∀ x ∈ interior K,
      -L ≤ F x * deriv (deriv (fun t : ℝ ↦ Real.log (F (x + t • v)))) 0)
    (hboundary : ∀ x ∈ K, x ∉ interior K →
      directionalDerivative (directionalDerivative ψ v) v x ≤ B)
    (hrbd : ∀ x ∈ K, x ∉ interior K → r x = 0) :
    ∀ x ∈ K, directionalDerivative (directionalDerivative ψ v) v x ≤ B - (L / κ) * r x := by
  have hv3 : ContDiff ℝ 3 (directionalDerivative ψ v) :=
    contDiff_directionalDerivative hψ (by norm_num) v
  have hvv2 : ContDiff ℝ 2 (directionalDerivative (directionalDerivative ψ v) v) :=
    contDiff_directionalDerivative hv3 (by norm_num) v
  apply moore_linearized_upper_estimate hn hK hvv2 hr hA ?_ hboundary hrbd
  intro x hx
  have hb := (hdata x hx).trans (mooreLinearization_second_directional_ge hψ isOpen_interior hA heq v hx)
  have hc := mul_le_mul_of_nonneg_left (hcoercive x hx) (div_nonneg hL hκ.le)
  rw [div_mul_cancel₀ _ hκ.ne'] at hc
  linarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionic_second_directional_estimate {n : ℕ} (hn : 1 ≤ n)
    {K : Set (CoordinateSpace n 4)} (hK : IsCompact K)
    {ψ r F : CoordinateSpace n 4 → ℝ} (hψ : ContDiff ℝ 4 ψ) (hr : ContDiff ℝ 2 r)
    (hA : ∀ x ∈ interior K, (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef)
    (heq : ∀ x ∈ interior K, OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) = F x)
    (v : CoordinateSpace n 4) {m M r₀ L B : ℝ}
    (hm : 0 < m) (hM : 0 ≤ M) (hr₀ : 0 < r₀) (hL : 0 ≤ L)
    (hdataBounds : ∀ x ∈ interior K, m ≤ F x ∧ F x ≤ M)
    (hconvex : ∀ x ∈ interior K,
      (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x -
        r₀ • (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)))).PosSemidef)
    (hdata : ∀ x ∈ interior K,
      -L ≤ deriv (deriv (fun t : ℝ ↦ Real.log (F (x + t • v)))) 0)
    (hboundary : ∀ x ∈ K, x ∉ interior K →
      directionalDerivative (directionalDerivative ψ v) v x ≤ B)
    (hrbd : ∀ x ∈ K, x ∉ interior K → r x = 0) :
    ∀ x ∈ K, directionalDerivative (directionalDerivative ψ v) v x ≤
      B - ((L * M) / (r₀ * (m / (2 * (M ^ 2 + 1))))) * r x := by
  apply quaternionic_second_directional_estimate_of_barrier_coercivity
    hn hK hψ hr hA heq v (by positivity) (mul_nonneg hL hM) ?_ ?_ hboundary hrbd
  · intro x hx
    apply mooreDifferential_defining_lower hn _ _ (hA x hx) hr₀
    · rw [heq x hx]
      exact (hdataBounds x hx).1
    · rw [heq x hx]
      exact (hdataBounds x hx).2
    · exact hconvex x hx
  · intro x hx
    have hFx : 0 ≤ F x := (hm.trans_le (hdataBounds x hx).1).le
    have hprod := mul_le_mul_of_nonneg_left (hdata x hx) hFx
    have hLM := mul_le_mul_of_nonneg_left (hdataBounds x hx).2 hL
    nlinarith

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile0866

noncomputable section WrapFile0584
open Set
open scoped ComplexOrder

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem moore_linearized_absolute_comparison {n : ℕ} (hn : 1 ≤ n)
    {A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    {f w : CoordinateSpace n 4 → ℝ} {K : Set (CoordinateSpace n 4)}
    (hK : IsCompact K) (hf : ContDiff ℝ 2 f) (hw : ContDiff ℝ 2 w)
    (hA : ∀ x ∈ interior K, (OAI.OLinearAlgebra.Moore.complexify (A x)).PosDef)
    (hL : ∀ x ∈ interior K, |mooreLinearization A f x| ≤ -mooreLinearization A w x)
    (hbd : ∀ x ∈ K, x ∉ interior K → |f x| ≤ w x) :
    ∀ x ∈ K, |f x| ≤ w x := by
  have hp : ∀ x ∈ K, f x + (-1 : ℝ) • w x ≤ 0 := by
    apply moore_maximum_principle_posDef hn hK (hf.add (hw.const_smul (-1 : ℝ))) hA
    · intro x hx
      rw [mooreLinearization_add_smul A hf hw]
      have := (abs_le.mp (hL x hx)).1
      linarith
    · intro x hx hxi
      have := (le_abs_self (f x)).trans (hbd x hx hxi)
      simp only [smul_eq_mul]
      linarith
  have hm : ∀ x ∈ K, (-1 : ℝ) • f x + (-1 : ℝ) • w x ≤ 0 := by
    apply moore_maximum_principle_posDef hn hK
      ((hf.const_smul (-1 : ℝ)).add (hw.const_smul (-1 : ℝ))) hA
    · intro x hx
      rw [mooreLinearization_add_smul A (hf.const_smul (-1 : ℝ)) hw,
        mooreLinearization_smul A hf]
      have := (abs_le.mp (hL x hx)).2
      linarith
    · intro x hx hxi
      have := (neg_le_abs (f x)).trans (hbd x hx hxi)
      simp only [smul_eq_mul]
      linarith
  intro x hx
  have hp' := hp x hx
  have hm' := hm x hx
  simp only [smul_eq_mul] at hp' hm'
  exact abs_le.mpr ⟨by linarith, by linarith⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreDifferential_ge_identity {n : ℕ}
    (A R : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hA : (OAI.OLinearAlgebra.Moore.complexify A).PosDef)
    (r₀ : ℝ)
    (hR : (OAI.OLinearAlgebra.Moore.complexify (R - r₀ • (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)))).PosSemidef) :
    r₀ * OAI.OLinearAlgebra.Moore.mooreDifferential n A 1 ≤ OAI.OLinearAlgebra.Moore.mooreDifferential n A R := by
  have hpos := OAI.OLinearAlgebra.Moore.mooreDifferential_nonneg_of_posDef A (R - r₀ • 1) hA hR
  have hsplit : OAI.OLinearAlgebra.Moore.mooreDifferential n A R =
      OAI.OLinearAlgebra.Moore.mooreDifferential n A (R - r₀ • 1) + r₀ * OAI.OLinearAlgebra.Moore.mooreDifferential n A 1 := by
    calc
      _ = OAI.OLinearAlgebra.Moore.mooreDifferential n A ((R - r₀ • 1) + r₀ • 1) := by rw [sub_add_cancel]
      _ = _ := by rw [OAI.OLinearAlgebra.Moore.mooreDifferential_add, OAI.OLinearAlgebra.Moore.mooreDifferential_smul]
  linarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem moore_linearized_quadratic_barrier {n : ℕ} (hn : 1 ≤ n)
    {A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    {f r : CoordinateSpace n 4 → ℝ} {K : Set (CoordinateSpace n 4)}
    {C M r₀ : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M) (hr₀ : 0 < r₀)
    (hK : IsCompact K) (hf : ContDiff ℝ 2 f) (hr : ContDiff ℝ 2 r)
    (hA : ∀ x ∈ interior K, (OAI.OLinearAlgebra.Moore.complexify (A x)).PosDef)
    (hR : ∀ x ∈ interior K, (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x -
      r₀ • (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)))).PosSemidef)
    (hL : ∀ x ∈ interior K, |mooreLinearization A f x| ≤ C * OAI.OLinearAlgebra.Moore.mooreDifferential n (A x) 1)
    (hbd : ∀ x ∈ K, x ∉ interior K →
      |f x| ≤ M * ‖x‖ ^ 2 - ((C + 8 * M) / r₀) * r x) :
    ∀ x ∈ K, |f x| ≤ M * ‖x‖ ^ 2 - ((C + 8 * M) / r₀) * r x := by
  let c := (C + 8 * M) / r₀
  have hc : 0 ≤ c := div_nonneg (by positivity) hr₀.le
  have hcr : c * r₀ = C + 8 * M := div_mul_cancel₀ _ hr₀.ne'
  let w : CoordinateSpace n 4 → ℝ := fun x ↦ M • ‖x‖ ^ 2 + (-c) • r x
  have hq : ContDiff ℝ 2 (fun x : CoordinateSpace n 4 ↦ ‖x‖ ^ 2) := contDiff_norm_sq ℝ
  have hw : ContDiff ℝ 2 w := (hq.const_smul M).add (hr.const_smul (-c))
  have hresult := moore_linearized_absolute_comparison hn hK hf hw hA
    (fun x hx ↦ ?_) (fun x hx hxi ↦ ?_)
  · simpa only [w, c, smul_eq_mul, neg_mul, ← sub_eq_add_neg] using hresult
  · have hrLower := mooreDifferential_ge_identity (A x) (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)
      (hA x hx) r₀ (hR x hx)
    have hscaled := mul_le_mul_of_nonneg_left hrLower hc
    have hcancel : c * (r₀ * OAI.OLinearAlgebra.Moore.mooreDifferential n (A x) 1) =
        (C + 8 * M) * OAI.OLinearAlgebra.Moore.mooreDifferential n (A x) 1 := by rw [← mul_assoc, hcr]
    rw [hcancel] at hscaled
    have hwL : mooreLinearization A w x =
        M * (8 * OAI.OLinearAlgebra.Moore.mooreDifferential n (A x) 1) - c * mooreLinearization A r x := by
      rw [show w = (fun y ↦ M • ‖y‖ ^ 2 + (-c) • r y) from rfl,
        mooreLinearization_add_smul A (hq.const_smul M) hr,
        mooreLinearization_smul A hq]
      simp only [mooreLinearization, quaternionHessian_four_norm_sq, OAI.OLinearAlgebra.Moore.mooreDifferential_smul]
      ring
    rw [hwL]
    have hforce := hL x hx
    change (C + 8 * M) * OAI.OLinearAlgebra.Moore.mooreDifferential n (A x) 1 ≤ c * mooreLinearization A r x at hscaled
    nlinarith
  · simpa only [w, c, smul_eq_mul, neg_mul, ← sub_eq_add_neg] using hbd x hx hxi

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile0584

noncomputable section WrapFile0867
open Set
open scoped ComplexOrder

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem realHessian_trace_nonneg_of_quaternion {n : ℕ}
    {ψ : CoordinateSpace n 4 → ℝ} {x : CoordinateSpace n 4}
    (hψ : ContDiffAt ℝ 2 ψ x)
    (hA : (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosSemidef) :
    0 ≤ (realHessian ψ x).trace := by
  have hc := (Complex.nonneg_iff.mp hA.trace_nonneg).1
  rw [OAI.OLinearAlgebra.Moore.complexify_trace_real] at hc
  have ht := congrArg (fun q : Quaternion ℝ ↦ q.re)
    (quaternionHessian_trace OAI.Analysis.Calculus.Quaternion.fourSlots OAI.Analysis.Calculus.Quaternion.fourSlots_orthonormal hψ)
  simp [Matrix.trace] at ht
  have hre (t : Finset (Fin n)) :
      (∑ i ∈ t, quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x i i).re =
        ∑ i ∈ t, (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x i i).re := by
    classical
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih => simp [hi, ih]
  rw [hre] at ht
  rw [realHessian_trace]
  linarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_coordinateVector {m s : ℕ} (i : Fin m × Fin s) :
    ‖coordinateVector i‖ = 1 := by
  simp [coordinateVector]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem realHessian_entry_abs_le {m s : ℕ} {ψ : CoordinateSpace m s → ℝ}
    {x : CoordinateSpace m s} (hψ : ContDiffAt ℝ 2 ψ x) {C : ℝ} (hC : 0 ≤ C)
    (htrace : 0 ≤ (realHessian ψ x).trace)
    (hupper : ∀ v : CoordinateSpace m s,
      (fderiv ℝ (fderiv ℝ ψ) x v) v ≤ C * ‖v‖ ^ 2)
    (i j : Fin m × Fin s) :
    |realHessian ψ x i j| ≤ ((Fintype.card (Fin m × Fin s) : ℝ) + 2) * C := by
  classical
  let H := realHessian ψ x
  let d : ℝ := Fintype.card (Fin m × Fin s)
  have hdiag (k : Fin m × Fin s) : H k k ≤ C := by
    simpa only [H, realHessian, norm_coordinateVector, one_pow, mul_one] using hupper (coordinateVector k)
  have hlower (k : Fin m × Fin s) : -d * C ≤ H k k := by
    have hs : ∑ a ∈ Finset.univ.erase k, H a a ≤ d * C := by
      calc
        ∑ a ∈ Finset.univ.erase k, H a a ≤ ∑ _a ∈ Finset.univ.erase k, C :=
          Finset.sum_le_sum fun a _ ↦ hdiag a
        _ ≤ ∑ _a : Fin m × Fin s, C :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset k Finset.univ) (fun _ _ _ ↦ hC)
        _ = d * C := by simp [d]
    have he : (∑ a ∈ Finset.univ.erase k, H a a) + H k k = H.trace := by
      exact Finset.sum_erase_add _ _ (Finset.mem_univ k)
    change 0 ≤ H.trace at htrace
    linarith
  have hnormp : ‖coordinateVector i + coordinateVector j‖ ≤ 2 := by
    simpa only [norm_coordinateVector, one_add_one_eq_two] using norm_add_le (coordinateVector i) (coordinateVector j)
  have hnormm : ‖coordinateVector i - coordinateVector j‖ ≤ 2 := by
    simpa only [norm_coordinateVector, one_add_one_eq_two] using norm_sub_le (coordinateVector i) (coordinateVector j)
  have hp := hupper (coordinateVector i + coordinateVector j)
  have hm := hupper (coordinateVector i - coordinateVector j)
  have hp' : C * ‖coordinateVector i + coordinateVector j‖ ^ 2 ≤ 4 * C := by
    have hs : ‖coordinateVector i + coordinateVector j‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (coordinateVector i + coordinateVector j)]
    nlinarith
  have hm' : C * ‖coordinateVector i - coordinateVector j‖ ^ 2 ≤ 4 * C := by
    have hs : ‖coordinateVector i - coordinateVector j‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (coordinateVector i - coordinateVector j)]
    nlinarith
  have hsym : H j i = H i j := by
    exact (hψ.isSymmSndFDerivAt (by norm_num)).eq (coordinateVector j) (coordinateVector i)
  simp only [map_add, map_sub, add_apply, sub_apply] at hp hm
  change H i i + H j i + (H i j + H j j) ≤ _ at hp
  change H i i - H j i - (H i j - H j j) ≤ _ at hm
  rw [hsym] at hp hm
  have hi := hlower i
  have hj := hlower j
  change |H i j| ≤ (d + 2) * C
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hessian_norm_le_of_entry_bound {m s : ℕ} (ψ : CoordinateSpace m s → ℝ)
    (x : CoordinateSpace m s) {C : ℝ} (hC : 0 ≤ C)
    (hentry : ∀ i j, |realHessian ψ x i j| ≤ C) :
    ‖fderiv ℝ (fderiv ℝ ψ) x‖ ≤ (Fintype.card (Fin m × Fin s) : ℝ) ^ 2 * C := by
  classical
  let d : ℝ := Fintype.card (Fin m × Fin s)
  have hcoord (v : CoordinateSpace m s) (i : Fin m × Fin s) : |v i| ≤ ‖v‖ := by
    simpa [coordinateVector, EuclideanSpace.inner_single_left] using
      abs_real_inner_le_norm (coordinateVector i) v
  have hbound (v w : CoordinateSpace m s) :
      |(fderiv ℝ (fderiv ℝ ψ) x v) w| ≤ (d ^ 2 * C * ‖v‖) * ‖w‖ := by
    rw [← realHessian_bilinear ψ x v w]
    calc
      |∑ i, ∑ j, v i * realHessian ψ x i j * w j| ≤
          ∑ i, ∑ j, |v i * realHessian ψ x i j * w j| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _i : Fin m × Fin s, ∑ _j : Fin m × Fin s, ‖v‖ * C * ‖w‖ := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        simp only [abs_mul]
        exact mul_le_mul (mul_le_mul (hcoord v i) (hentry i j) (abs_nonneg _) (norm_nonneg _))
          (hcoord w j) (abs_nonneg _) (mul_nonneg (norm_nonneg _) hC)
      _ = (d ^ 2 * C * ‖v‖) * ‖w‖ := by simp [d]; ring
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (sq_nonneg _) hC)
  intro v
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  exact hbound v w

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hessian_norm_le_of_quaternion_and_upper {n : ℕ}
    {ψ : CoordinateSpace n 4 → ℝ} {x : CoordinateSpace n 4}
    (hψ : ContDiffAt ℝ 2 ψ x)
    (hA : (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosSemidef)
    {C : ℝ} (hC : 0 ≤ C)
    (hupper : ∀ v : CoordinateSpace n 4,
      (fderiv ℝ (fderiv ℝ ψ) x v) v ≤ C * ‖v‖ ^ 2) :
    ‖fderiv ℝ (fderiv ℝ ψ) x‖ ≤ (Fintype.card (Fin n × Fin 4) : ℝ) ^ 2 *
      (((Fintype.card (Fin n × Fin 4) : ℝ) + 2) * C) := by
  apply hessian_norm_le_of_entry_bound ψ x (by positivity)
  exact realHessian_entry_abs_le hψ hC (realHessian_trace_nonneg_of_quaternion hψ hA) hupper

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionic_hessian_norm_estimate {n : ℕ} (hn : 1 ≤ n)
    {K : Set (CoordinateSpace n 4)} (hK : IsCompact K)
    {ψ r F : CoordinateSpace n 4 → ℝ} (hψ : ContDiff ℝ 4 ψ) (hr : ContDiff ℝ 2 r)
    (hA : ∀ x ∈ interior K, (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef)
    (heq : ∀ x ∈ interior K, OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) = F x)
    {m M r₀ L B : ℝ} (hm : 0 < m) (hM : 0 ≤ M) (hr₀ : 0 < r₀) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hdataBounds : ∀ x ∈ interior K, m ≤ F x ∧ F x ≤ M)
    (hconvex : ∀ x ∈ interior K,
      (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x -
        r₀ • (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)))).PosSemidef)
    (hdata : ∀ v : CoordinateSpace n 4, ∀ x ∈ interior K,
      -L * ‖v‖ ^ 2 ≤ deriv (deriv (fun t : ℝ ↦ Real.log (F (x + t • v)))) 0)
    (hboundary : ∀ v : CoordinateSpace n 4, ∀ x ∈ K, x ∉ interior K →
      directionalDerivative (directionalDerivative ψ v) v x ≤ B * ‖v‖ ^ 2)
    (hrbd : ∀ x ∈ K, x ∉ interior K → r x = 0)
    (hrneg : ∀ x ∈ K, r x ≤ 0) :
    ∀ x ∈ interior K, ‖fderiv ℝ (fderiv ℝ ψ) x‖ ≤
      (Fintype.card (Fin n × Fin 4) : ℝ) ^ 2 *
        (((Fintype.card (Fin n × Fin 4) : ℝ) + 2) *
          (B - ((L * M) / (r₀ * (m / (2 * (M ^ 2 + 1))))) * r x)) := by
  intro x hx
  have hxK := interior_subset hx
  let κ := r₀ * (m / (2 * (M ^ 2 + 1)))
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hcoef : 0 ≤ (L * M) / κ := div_nonneg (mul_nonneg hL hM) hκ.le
  have hC : 0 ≤ B - ((L * M) / κ) * r x := by
    have := mul_nonpos_of_nonneg_of_nonpos hcoef (hrneg x hxK)
    linarith
  apply hessian_norm_le_of_quaternion_and_upper (hψ.of_le (by norm_num)).contDiffAt
    (hA x hx).posSemidef hC
  intro v
  have hd : ∀ y ∈ interior K,
      -(L * ‖v‖ ^ 2) ≤ deriv (deriv (fun t : ℝ ↦ Real.log (F (y + t • v)))) 0 := by
    simpa only [neg_mul] using hdata v
  have hv := quaternionic_second_directional_estimate hn hK hψ hr hA heq v hm hM hr₀
    (mul_nonneg hL (sq_nonneg _)) hdataBounds hconvex hd (hboundary v) hrbd x hxK
  rw [directionalDerivative_twice (hψ.of_le (by norm_num))] at hv
  convert hv using 1 ; dsimp [κ] ; ring

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile0867

noncomputable section WrapFile0869
open scoped InnerProductSpace

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion

section Inner
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def realTangentProjection (ν v : E) : E := v - ⟪ν, v⟫_ℝ • ν

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem realTangentProjection_tangent {ν : E} (hν : ‖ν‖ = 1) (v : E) :
    ⟪ν, realTangentProjection ν v⟫_ℝ = 0 := by
  simp [realTangentProjection, inner_sub_right, real_inner_smul_right,
    hν]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem realTangentProjection_norm {ν v : E} (hν : ‖ν‖ = 1) (hv : ‖v‖ ≤ 1) :
    ‖realTangentProjection ν v‖ ≤ 2 := by
  have hi : |⟪ν, v⟫_ℝ| ≤ 1 := (abs_real_inner_le_norm ν v).trans (by simpa [hν] using hv)
  calc
    _ ≤ ‖v‖ + ‖⟪ν, v⟫_ℝ • ν‖ := norm_sub_le _ _
    _ = ‖v‖ + |⟪ν, v⟫_ℝ| := by rw [norm_smul, Real.norm_eq_abs, hν, mul_one]
    _ ≤ 2 := by linarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem normal_remainder_abs_bound (H : E →L[ℝ] E →L[ℝ] ℝ) {ν v w : E}
    (hν : ‖ν‖ = 1) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (hH : ∀ x y, H x y = H y x) {T M : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M)
    (ht : ∀ x y, ⟪ν, x⟫_ℝ = 0 → ⟪ν, y⟫_ℝ = 0 → |H x y| ≤ T * ‖x‖ * ‖y‖)
    (hm : ∀ x, ⟪ν, x⟫_ℝ = 0 → |H ν x| ≤ M * ‖x‖) :
    |H v w - H ν ν * ⟪ν, v⟫_ℝ * ⟪ν, w⟫_ℝ| ≤ 4 * T + 4 * M := by
  let x := realTangentProjection ν v
  let y := realTangentProjection ν w
  have hx : ‖x‖ ≤ 2 := realTangentProjection_norm hν hv
  have hy : ‖y‖ ≤ 2 := realTangentProjection_norm hν hw
  have hx0 : ⟪ν, x⟫_ℝ = 0 := realTangentProjection_tangent hν v
  have hy0 : ⟪ν, y⟫_ℝ = 0 := realTangentProjection_tangent hν w
  have hav : |⟪ν, v⟫_ℝ| ≤ 1 := (abs_real_inner_le_norm ν v).trans (by simpa [hν] using hv)
  have haw : |⟪ν, w⟫_ℝ| ≤ 1 := (abs_real_inner_le_norm ν w).trans (by simpa [hν] using hw)
  have hxy : |H x y| ≤ 4 * T := by
    have hprod : ‖x‖ * ‖y‖ ≤ 4 := by
      calc
        _ ≤ 2 * 2 := mul_le_mul hx hy (norm_nonneg _) (by norm_num)
        _ = 4 := by norm_num
    calc
      _ ≤ T * ‖x‖ * ‖y‖ := ht x y hx0 hy0
      _ = T * (‖x‖ * ‖y‖) := mul_assoc _ _ _
      _ ≤ T * 4 := mul_le_mul_of_nonneg_left hprod hT
      _ = 4 * T := mul_comm _ _
  have hmx : |H ν x| ≤ 2 * M := (hm x hx0).trans (by nlinarith)
  have hmy : |H ν y| ≤ 2 * M := (hm y hy0).trans (by nlinarith)
  have hxterm : |⟪ν, w⟫_ℝ * H ν x| ≤ 2 * M := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right haw (abs_nonneg _)).trans (by simpa using hmx)
  have hyterm : |⟪ν, v⟫_ℝ * H ν y| ≤ 2 * M := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hav (abs_nonneg _)).trans (by simpa using hmy)
  have heq : H v w - H ν ν * ⟪ν, v⟫_ℝ * ⟪ν, w⟫_ℝ =
      H x y + ⟪ν, v⟫_ℝ * H ν y + ⟪ν, w⟫_ℝ * H ν x := by
    simp only [x, y, realTangentProjection, map_sub, map_smul, sub_apply, smul_apply,
      smul_eq_mul]
    rw [hH v ν]
    ring
  rw [heq]
  calc
    _ ≤ |H x y + ⟪ν, v⟫_ℝ * H ν y| + |⟪ν, w⟫_ℝ * H ν x| := abs_add_le _ _
    _ ≤ (|H x y| + |⟪ν, v⟫_ℝ * H ν y|) + |⟪ν, w⟫_ℝ * H ν x| := add_le_add (abs_add_le _ _) le_rfl
    _ ≤ 4 * T + 4 * M := by linarith

end Inner
end OAI.Analysis.PDE.Dirichlet
end
end WrapFile0869

noncomputable section WrapFile0872
open Filter Set
open scoped Topology ComplexOrder Matrix

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem affineDerivative_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (e : E) (A : E →L[ℝ] E) :
    affineDerivative (fun y ↦ f y + g y) e A =
      fun y ↦ affineDerivative f e A y + affineDerivative g e A y := by
  funext x
  have hd : fderiv ℝ (fun y ↦ f y + g y) x = fderiv ℝ f x + fderiv ℝ g x :=
    ((hf x).hasFDerivAt.add (hg x).hasFDerivAt).fderiv
  unfold affineDerivative
  rw [hd]
  rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreDifferential_abs_le_identity {n : ℕ}
    (A D : Matrix (Fin n) (Fin n) Q) (hA : (OAI.OLinearAlgebra.Moore.complexify A).PosDef) (C : ℝ)
    (hplus : (OAI.OLinearAlgebra.Moore.complexify (D + C • 1)).PosSemidef)
    (hminus : (OAI.OLinearAlgebra.Moore.complexify ((-1 : ℝ) • D + C • 1)).PosSemidef) :
    |OAI.OLinearAlgebra.Moore.mooreDifferential n A D| ≤ C * OAI.OLinearAlgebra.Moore.mooreDifferential n A 1 := by
  have hp := OAI.OLinearAlgebra.Moore.mooreDifferential_nonneg_of_posDef A (D + C • 1) hA hplus
  have hm := OAI.OLinearAlgebra.Moore.mooreDifferential_nonneg_of_posDef A ((-1 : ℝ) • D + C • 1) hA hminus
  simp only [OAI.OLinearAlgebra.Moore.mooreDifferential_add, OAI.OLinearAlgebra.Moore.mooreDifferential_smul] at hp hm
  exact abs_le.mpr ⟨by linarith, by linarith⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreLinearization_rigid_remainder {n : ℕ}
    {B₀ u F : CoordinateSpace n 4 → ℝ}
    (hB₀ : ContDiff ℝ 3 B₀) (hu : ContDiff ℝ 3 u)
    (e : CoordinateSpace n 4) (R : Matrix (Fin n) (Fin n) Q) (hR : Rᴴ = -R)
    {x : CoordinateSpace n 4} (hF : DifferentiableAt ℝ F x)
    (heq : (fun y ↦ OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun z ↦ B₀ z + u z) y))
      =ᶠ[𝓝 x] F) :
    mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun z ↦ B₀ z + u z))
      (affineDerivative u e (realMatrixAction (realRepresentation R))) x =
      affineDerivative F e (realMatrixAction (realRepresentation R)) x -
      mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun z ↦ B₀ z + u z))
        (affineDerivative B₀ e (realMatrixAction (realRepresentation R))) x := by
  have hid := mooreLinearization_rigid_eq (hB₀.add hu) e R hR hF heq
  rw [affineDerivative_add (hB₀.differentiable (by norm_num))
    (hu.differentiable (by norm_num))] at hid
  have hb : ContDiff ℝ 2 (affineDerivative B₀ e (realMatrixAction (realRepresentation R))) :=
    contDiff_affineDerivative hB₀ (by norm_num) _ _
  have hh : ContDiff ℝ 2 (affineDerivative u e (realMatrixAction (realRepresentation R))) :=
    contDiff_affineDerivative hu (by norm_num) _ _
  have hadd := mooreLinearization_add_smul
    (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun z ↦ B₀ z + u z)) hb hh 1 x
  simp only [one_smul, one_mul] at hadd
  rw [hadd] at hid
  linarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreLinearization_rigid_forcing {n : ℕ}
    {B₀ u F : CoordinateSpace n 4 → ℝ}
    (hB₀ : ContDiff ℝ 3 B₀) (hu : ContDiff ℝ 3 u)
    (e : CoordinateSpace n 4) (R : Matrix (Fin n) (Fin n) Q) (hR : Rᴴ = -R)
    {x : CoordinateSpace n 4} (hF : DifferentiableAt ℝ F x)
    (heq : (fun y ↦ OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun z ↦ B₀ z + u z) y))
      =ᶠ[𝓝 x] F) {κ L K : ℝ} (hκ : 0 < κ) (hL : 0 ≤ L)
    (hA : (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun z ↦ B₀ z + u z) x)).PosDef)
    (htrace : κ ≤ OAI.OLinearAlgebra.Moore.mooreDifferential n
      (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun z ↦ B₀ z + u z) x) 1)
    (hFbound : |affineDerivative F e (realMatrixAction (realRepresentation R)) x| ≤ L)
    (hplus : (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots
      (affineDerivative B₀ e (realMatrixAction (realRepresentation R))) x + K • 1)).PosSemidef)
    (hminus : (OAI.OLinearAlgebra.Moore.complexify ((-1 : ℝ) • quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots
      (affineDerivative B₀ e (realMatrixAction (realRepresentation R))) x + K • 1)).PosSemidef) :
    |mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun z ↦ B₀ z + u z))
      (affineDerivative u e (realMatrixAction (realRepresentation R))) x| ≤
      (L / κ + K) * OAI.OLinearAlgebra.Moore.mooreDifferential n
        (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun z ↦ B₀ z + u z) x) 1 := by
  let A := quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun z ↦ B₀ z + u z) x
  let D := quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots
    (affineDerivative B₀ e (realMatrixAction (realRepresentation R))) x
  have hDb : |OAI.OLinearAlgebra.Moore.mooreDifferential n A D| ≤ K * OAI.OLinearAlgebra.Moore.mooreDifferential n A 1 :=
    mooreDifferential_abs_le_identity A D hA K hplus hminus
  have hLb : L ≤ (L / κ) * OAI.OLinearAlgebra.Moore.mooreDifferential n A 1 := by
    have h := mul_le_mul_of_nonneg_left htrace (div_nonneg hL hκ.le)
    rwa [div_mul_cancel₀ _ hκ.ne'] at h
  rw [mooreLinearization_rigid_remainder hB₀ hu e R hR hF heq]
  calc
    _ ≤ |affineDerivative F e (realMatrixAction (realRepresentation R)) x| +
        |OAI.OLinearAlgebra.Moore.mooreDifferential n A D| := by
      simpa only [A, D, mooreLinearization, sub_zero, zero_sub, abs_neg] using
        (abs_sub_le (affineDerivative F e (realMatrixAction (realRepresentation R)) x)
          0 (OAI.OLinearAlgebra.Moore.mooreDifferential n A D))
    _ ≤ L + K * OAI.OLinearAlgebra.Moore.mooreDifferential n A 1 := add_le_add hFbound hDb
    _ ≤ (L / κ) * OAI.OLinearAlgebra.Moore.mooreDifferential n A 1 + K * OAI.OLinearAlgebra.Moore.mooreDifferential n A 1 := add_le_add hLb le_rfl
    _ = _ := by ring

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile0872

noncomputable section WrapFile0870
open scoped Matrix.Norms.Elementwise

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance hessianMatrixOperatorNorm {n s : ℕ} :
    Norm (Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ →L[ℝ] Matrix (Fin n) (Fin n) Q) :=
  ContinuousLinearMap.hasOpNorm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def hessianMatrixLinear {n s : ℕ} (e : Fin s → Q) :
    Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) Q where
  toFun := OAI.Analysis.Calculus.Quaternion.hessianMap e
  map_add' := OAI.Analysis.Calculus.Quaternion.hessianMap_add e
  map_smul' c A := OAI.Analysis.Calculus.Quaternion.hessianMap_smul e A c

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def hessianMatrixCLM {n s : ℕ} (e : Fin s → Q) :
    Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ →L[ℝ] Matrix (Fin n) (Fin n) Q where
  toLinearMap := hessianMatrixLinear e
  cont := (hessianMatrixLinear e).continuous_of_finiteDimensional

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def hessianMapBound {n s : ℕ} (e : Fin s → Q) : ℝ := ‖hessianMatrixCLM (n := n) e‖

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hessianMapBound_nonneg {n s : ℕ} (e : Fin s → Q) : 0 ≤ hessianMapBound (n := n) e :=
  ContinuousLinearMap.opNorm_nonneg _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hessianMap_norm_le {n s : ℕ} (e : Fin s → Q)
    (H : Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ) :
    ‖OAI.Analysis.Calculus.Quaternion.hessianMap e H‖ ≤ hessianMapBound (n := n) e * ‖H‖ :=
  (hessianMatrixCLM e).le_opNorm H

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def gradientCoordinateLinear {n s : ℕ} (e : Fin s → Q) :
    CoordinateSpace n s →ₗ[ℝ] (Fin n → Q) where
  toFun := fun x ↦ OAI.Analysis.Calculus.Quaternion.gradientMap e x
  map_add' := by
    intro x y
    funext i
    simp [OAI.Analysis.Calculus.Quaternion.gradientMap, PiLp.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' := by
    intro c x
    funext i
    simp [OAI.Analysis.Calculus.Quaternion.gradientMap, PiLp.smul_apply, Finset.smul_sum, smul_smul]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def gradientCoordinateCLM {n s : ℕ} (e : Fin s → Q) :
    CoordinateSpace n s →L[ℝ] (Fin n → Q) where
  toLinearMap := gradientCoordinateLinear e
  cont := (gradientCoordinateLinear e).continuous_of_finiteDimensional

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem gradientMap_norm_le {n s : ℕ} (e : Fin s → Q) (v : CoordinateSpace n s) :
    ‖OAI.Analysis.Calculus.Quaternion.gradientMap e v‖ ≤ ‖gradientCoordinateCLM (n := n) e‖ * ‖v‖ :=
  (gradientCoordinateCLM e).le_opNorm v

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile0870

noncomputable section WrapFile0873
open Set Filter
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
private theorem continuous_complex_pair {X : Type*} [TopologicalSpace X]
    {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ (⟨f x, g x⟩ : ℂ)) := by
  have heq : (fun x ↦ (⟨f x, g x⟩ : ℂ)) =
      (fun x ↦ (f x : ℂ) + (g x : ℂ) * Complex.I) := by
    funext x
    apply Complex.ext <;> simp
  rw [heq]
  exact (Complex.continuous_ofReal.comp hf).add
    ((Complex.continuous_ofReal.comp hg).mul continuous_const)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_complexify_map {X : Type*} [TopologicalSpace X] {n : ℕ}
    {A : X → Matrix (Fin n) (Fin n) (Quaternion ℝ)} (hA : Continuous A) :
    Continuous (fun x ↦ OAI.OLinearAlgebra.Moore.complexify (A x)) := by
  apply continuous_pi
  rintro ⟨i, α⟩
  apply continuous_pi
  rintro ⟨j, β⟩
  have ha : Continuous (fun x ↦ A x i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp hA)
  fin_cases α <;> fin_cases β
  · exact continuous_complex_pair (Quaternion.continuous_re.comp ha) (Quaternion.continuous_imI.comp ha)
  · exact continuous_complex_pair (Quaternion.continuous_imJ.comp ha) (Quaternion.continuous_imK.comp ha)
  · exact continuous_complex_pair (Quaternion.continuous_imJ.comp ha).neg (Quaternion.continuous_imK.comp ha)
  · exact continuous_complex_pair (Quaternion.continuous_re.comp ha) (Quaternion.continuous_imI.comp ha).neg

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem complexify_shift_posSemidef {n : ℕ} (D : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hD : D.IsHermitian) {K : ℝ} (hK : ‖OAI.OLinearAlgebra.Moore.complexify D‖ ≤ K) :
    (OAI.OLinearAlgebra.Moore.complexify (D + K • (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)))).PosSemidef ∧
    (OAI.OLinearAlgebra.Moore.complexify (-D + K • (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)))).PosSemidef := by
  have hself : IsSelfAdjoint (OAI.OLinearAlgebra.Moore.complexify D) := OAI.OLinearAlgebra.Moore.complexify_isHermitian hD
  have hupper : OAI.OLinearAlgebra.Moore.complexify D ≤ ‖OAI.OLinearAlgebra.Moore.complexify D‖ • (1 : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) := by
    simpa only [Algebra.algebraMap_eq_smul_one] using hself.le_algebraMap_norm_self
  have hlower : -(‖OAI.OLinearAlgebra.Moore.complexify D‖ • (1 : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ)) ≤ OAI.OLinearAlgebra.Moore.complexify D := by
    simpa only [Algebra.algebraMap_eq_smul_one] using hself.neg_algebraMap_norm_le_self
  have hm : ‖OAI.OLinearAlgebra.Moore.complexify D‖ • (1 : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) ≤ K • 1 :=
    smul_le_smul_of_nonneg_right hK (Matrix.PosSemidef.one.nonneg)
  have hneg : OAI.OLinearAlgebra.Moore.complexify (-D) = -OAI.OLinearAlgebra.Moore.complexify D := by
    simpa only [neg_one_smul] using OAI.OLinearAlgebra.Moore.complexify_real_smul (-1 : ℝ) D
  constructor
  · apply Matrix.nonneg_iff_posSemidef.mp
    rw [OAI.OLinearAlgebra.Moore.complexify_add, OAI.OLinearAlgebra.Moore.complexify_real_smul, OAI.OLinearAlgebra.Moore.complexify_one]
    have h := sub_nonneg.mpr ((neg_le_neg hm).trans hlower)
    simpa only [sub_neg_eq_add] using h
  · apply Matrix.nonneg_iff_posSemidef.mp
    rw [OAI.OLinearAlgebra.Moore.complexify_add, hneg, OAI.OLinearAlgebra.Moore.complexify_real_smul, OAI.OLinearAlgebra.Moore.complexify_one]
    have h := sub_nonneg.mpr (hupper.trans hm)
    simpa only [sub_eq_add_neg, add_comm] using h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_fixed_hessian_bound {n : ℕ} {f : CoordinateSpace n 4 → ℝ}
    (hf : ContDiff ℝ 2 f) {S : Set (CoordinateSpace n 4)} (hS : IsCompact S) :
    ∃ K : ℝ, 0 < K ∧ ∀ x ∈ S,
      (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x +
        K • (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)))).PosSemidef ∧
      (OAI.OLinearAlgebra.Moore.complexify (-quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x +
        K • (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)))).PosSemidef := by
  have hc : Continuous (fun x ↦ ‖OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x)‖) :=
    (continuous_complexify_map (continuous_quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots hf)).norm
  obtain ⟨C, hC⟩ := hS.bddAbove_image hc.continuousOn
  refine ⟨max C 0 + 1, by positivity, ?_⟩
  intro x hx
  apply complexify_shift_posSemidef _ (quaternionHessian_isHermitian OAI.Analysis.Calculus.Quaternion.fourSlots hf.contDiffAt)
  have h := hC (mem_image_of_mem _ hx)
  have hmax : C ≤ max C 0 := le_max_left _ _
  linarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_uniform_rigid_forcing {n : ℕ} {B₀ F : CoordinateSpace n 4 → ℝ}
    (hB₀ : ContDiff ℝ 3 B₀) (hF : ContDiff ℝ 1 F)
    (e : CoordinateSpace n 4) (R : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hR : Rᴴ = -R) {S : Set (CoordinateSpace n 4)} (hS : IsCompact S)
    {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : CoordinateSpace n 4 → ℝ, ContDiff ℝ 3 u →
      ∀ x ∈ S,
      (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun z ↦ B₀ z + u z) x)).PosDef →
      κ ≤ OAI.OLinearAlgebra.Moore.mooreDifferential n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun z ↦ B₀ z + u z) x) 1 →
      (fun y ↦ OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun z ↦ B₀ z + u z) y)) =ᶠ[𝓝 x] F →
      |mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun z ↦ B₀ z + u z))
        (affineDerivative u e (realMatrixAction (realRepresentation R))) x| ≤
        C * OAI.OLinearAlgebra.Moore.mooreDifferential n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun z ↦ B₀ z + u z) x) 1 := by
  have hXB : ContDiff ℝ 2 (affineDerivative B₀ e (realMatrixAction (realRepresentation R))) :=
    contDiff_affineDerivative hB₀ (by norm_num) _ _
  obtain ⟨K, hK, hKH⟩ := exists_fixed_hessian_bound hXB hS
  have hXF : ContDiff ℝ 0 (affineDerivative F e (realMatrixAction (realRepresentation R))) :=
    contDiff_affineDerivative hF (by norm_num) _ _
  obtain ⟨L₀, hL₀⟩ := hS.bddAbove_image hXF.continuous.abs.continuousOn
  let L := max L₀ 0 + 1
  have hL : 0 < L := by dsimp [L]; positivity
  have hLF : ∀ x ∈ S, |affineDerivative F e (realMatrixAction (realRepresentation R)) x| ≤ L := by
    intro x hx
    have h := hL₀ (mem_image_of_mem _ hx)
    have hm : L₀ ≤ max L₀ 0 := le_max_left _ _
    dsimp [L]
    linarith
  refine ⟨L / κ + K, by positivity, ?_⟩
  intro u hu x hx hA htrace heq
  obtain ⟨hp, hm⟩ := hKH x hx
  exact mooreLinearization_rigid_forcing hB₀ hu e R hR
    ((hF.differentiable (by norm_num)) x) heq hκ hL.le hA htrace (hLF x hx) hp
    (by simpa only [neg_one_smul] using hm)

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile0873

noncomputable section WrapFile0404
open Filter Set
open scoped Topology

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

section NormedSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem inward_derivative_bound {u r : E → ℝ} {x v : E} {C : ℝ}
    (hu : DifferentiableAt ℝ u x) (hr : DifferentiableAt ℝ r x)
    (hux : u x = 0) (hrx : r x = 0)
    (hcontrol : ∀ᶠ y in 𝓝 x, r y < 0 → |u y| ≤ C * |r y|)
    (hinward : fderiv ℝ r x v < 0) :
    |fderiv ℝ u x v| ≤ C * |fderiv ℝ r x v| := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x)
  have htu : Tendsto (fun t : ℝ ↦ u (x + t • v) / t) (𝓝[>] 0) (𝓝 (fderiv ℝ u x v)) := by
    simpa only [hux, sub_zero, smul_eq_mul, div_eq_inv_mul] using
      (hu.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero_right
  have htr : Tendsto (fun t : ℝ ↦ r (x + t • v) / t) (𝓝[>] 0) (𝓝 (fderiv ℝ r x v)) := by
    simpa only [hrx, sub_zero, smul_eq_mul, div_eq_inv_mul] using
      (hr.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero_right
  have hpoint : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝[>] 0) (𝓝 x) := by
    simpa only [zero_smul, add_zero] using hline.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hneg : ∀ᶠ t : ℝ in 𝓝[>] 0, r (x + t • v) / t < 0 :=
    htr.eventually (eventually_lt_nhds hinward)
  have hle : ∀ᶠ t : ℝ in 𝓝[>] 0,
      |u (x + t • v) / t| ≤ C * |r (x + t • v) / t| := by
    filter_upwards [hpoint.eventually hcontrol, hneg, self_mem_nhdsWithin] with t hc hn ht
    have htpos : 0 < t := ht
    have hrneg : r (x + t • v) < 0 := by
      simpa only [zero_mul] using (div_lt_iff₀ htpos).mp hn
    have hb := div_le_div_of_nonneg_right (hc hrneg) htpos.le
    simpa only [abs_div, abs_of_pos htpos, mul_div_assoc] using hb
  exact le_of_tendsto_of_tendsto htu.abs (tendsto_const_nhds.mul htr.abs) hle

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem linear_form_bound_of_halfspace (f g : E →L[ℝ] ℝ) (hg : g ≠ 0) (C : ℝ)
    (hbound : ∀ v, g v < 0 → |f v| ≤ C * |g v|) :
    ∀ v, |f v| ≤ C * |g v| := by
  have hw : ∃ w, g w < 0 := by
    have he : ∃ w, g w ≠ 0 := by
      by_contra h
      push Not at h
      apply hg
      ext w
      exact h w
    obtain ⟨w, hw⟩ := he
    by_cases hn : g w < 0
    · exact ⟨w, hn⟩
    · refine ⟨-w, ?_⟩
      simp only [map_neg]
      exact neg_neg_of_pos (lt_of_le_of_ne (le_of_not_gt hn) (Ne.symm hw))
  obtain ⟨w, hw⟩ := hw
  intro v
  by_cases hn : g v < 0
  · exact hbound v hn
  by_cases hp : 0 < g v
  · simpa only [map_neg, abs_neg] using hbound (-v) (by simpa using neg_neg_of_pos hp)
  have hz : g v = 0 := le_antisymm (le_of_not_gt hp) (le_of_not_gt hn)
  have hε : ∀ᶠ ε : ℝ in 𝓝[>] 0, |f (v + ε • w)| ≤ C * |g (v + ε • w)| := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    apply hbound
    simp only [map_add, map_smul, smul_eq_mul, hz, zero_add]
    exact mul_neg_of_pos_of_neg hε hw
  have hfT : Tendsto (fun ε : ℝ ↦ |f (v + ε • w)|) (𝓝[>] 0) (𝓝 |f v|) := by
    have hc : Continuous (fun ε : ℝ ↦ |f (v + ε • w)|) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hgT : Tendsto (fun ε : ℝ ↦ C * |g (v + ε • w)|) (𝓝[>] 0) (𝓝 (C * |g v|)) := by
    have hc : Continuous (fun ε : ℝ ↦ C * |g (v + ε • w)|) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  exact le_of_tendsto_of_tendsto hfT hgT hε

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem boundary_derivative_bound {u r : E → ℝ} {x : E} {C : ℝ}
    (hu : DifferentiableAt ℝ u x) (hr : DifferentiableAt ℝ r x)
    (hux : u x = 0) (hrx : r x = 0) (hrne : fderiv ℝ r x ≠ 0)
    (hcontrol : ∀ᶠ y in 𝓝 x, r y < 0 → |u y| ≤ C * |r y|) :
    ∀ v, |fderiv ℝ u x v| ≤ C * |fderiv ℝ r x v| := by
  apply linear_form_bound_of_halfspace _ _ hrne C
  intro v hv
  exact inward_derivative_bound hu hr hux hrx hcontrol hv

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem boundary_gradient_norm_bound {u r : E → ℝ} {x : E} {C : ℝ}
    (hu : DifferentiableAt ℝ u x) (hr : DifferentiableAt ℝ r x)
    (hux : u x = 0) (hrx : r x = 0) (hrne : fderiv ℝ r x ≠ 0) (hC : 0 ≤ C)
    (hcontrol : ∀ᶠ y in 𝓝 x, r y < 0 → |u y| ≤ C * |r y|) :
    ‖fderiv ℝ u x‖ ≤ C * ‖fderiv ℝ r x‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC (norm_nonneg _))
  intro v
  calc
    ‖fderiv ℝ u x v‖ ≤ C * ‖fderiv ℝ r x v‖ := by
      simpa only [Real.norm_eq_abs] using boundary_derivative_bound hu hr hux hrx hrne hcontrol v
    _ ≤ C * (‖fderiv ℝ r x‖ * ‖v‖) := mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) hC
    _ = _ := by ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem boundary_gradient_norm_of_barriers {u r : E → ℝ} {K : Set E} {x : E} {b B : ℝ}
    (hu : DifferentiableAt ℝ u x) (hr : DifferentiableAt ℝ r x)
    (hux : u x = 0) (hrx : r x = 0) (hrne : fderiv ℝ r x ≠ 0)
    (hb : 0 ≤ b) (hbB : b ≤ B)
    (hbarriers : ∀ y ∈ K, B * r y ≤ u y ∧ u y ≤ b * r y)
    (hnear : ∀ᶠ y in 𝓝 x, r y < 0 → y ∈ K) :
    ‖fderiv ℝ u x‖ ≤ B * ‖fderiv ℝ r x‖ := by
  apply boundary_gradient_norm_bound hu hr hux hrx hrne (hb.trans hbB)
  filter_upwards [hnear] with y hy
  intro hry
  obtain ⟨hl, hu⟩ := hbarriers y (hy hry)
  have hnonpos : u y ≤ 0 := hu.trans (mul_nonpos_of_nonneg_of_nonpos hb hry.le)
  rw [abs_of_nonpos hnonpos, abs_of_neg hry]
  nlinarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem boundary_gradient_norm_add_of_barriers {f u r : E → ℝ}
    {K : Set E} {x : E} {b B : ℝ}
    (hf : DifferentiableAt ℝ f x) (hu : DifferentiableAt ℝ u x) (hr : DifferentiableAt ℝ r x)
    (hux : u x = 0) (hrx : r x = 0) (hrne : fderiv ℝ r x ≠ 0)
    (hb : 0 ≤ b) (hbB : b ≤ B)
    (hbarriers : ∀ y ∈ K, B * r y ≤ u y ∧ u y ≤ b * r y)
    (hnear : ∀ᶠ y in 𝓝 x, r y < 0 → y ∈ K) :
    ‖fderiv ℝ (fun y ↦ f y + u y) x‖ ≤ ‖fderiv ℝ f x‖ + B * ‖fderiv ℝ r x‖ := by
  have hd : fderiv ℝ (fun y ↦ f y + u y) x = fderiv ℝ f x + fderiv ℝ u x :=
    (hf.hasFDerivAt.add hu.hasFDerivAt).fderiv
  rw [hd]
  exact (norm_add_le _ _).trans (add_le_add le_rfl
    (boundary_gradient_norm_of_barriers hu hr hux hrx hrne hb hbB hbarriers hnear))

end NormedSpace
end OAI.Analysis.PDE.Dirichlet
end
end WrapFile0404

noncomputable section WrapFile0405
open Filter Set
open scoped Topology

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem inward_barrier_derivatives {u r : E → ℝ} {x v : E} {b B : ℝ}
    (hu : DifferentiableAt ℝ u x) (hr : DifferentiableAt ℝ r x)
    (hux : u x = 0) (hrx : r x = 0)
    (hcontrol : ∀ᶠ y in 𝓝 x, r y < 0 → B * r y ≤ u y ∧ u y ≤ b * r y)
    (hinward : fderiv ℝ r x v < 0) :
    B * fderiv ℝ r x v ≤ fderiv ℝ u x v ∧
      fderiv ℝ u x v ≤ b * fderiv ℝ r x v := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x)
  have htu : Tendsto (fun t : ℝ ↦ u (x + t • v) / t) (𝓝[>] 0)
      (𝓝 (fderiv ℝ u x v)) := by
    simpa only [hux, sub_zero, smul_eq_mul, div_eq_inv_mul] using
      (hu.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero_right
  have htr : Tendsto (fun t : ℝ ↦ r (x + t • v) / t) (𝓝[>] 0)
      (𝓝 (fderiv ℝ r x v)) := by
    simpa only [hrx, sub_zero, smul_eq_mul, div_eq_inv_mul] using
      (hr.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero_right
  have hpoint : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝[>] 0) (𝓝 x) := by
    simpa only [zero_smul, add_zero] using hline.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hneg : ∀ᶠ t : ℝ in 𝓝[>] 0, r (x + t • v) / t < 0 :=
    htr.eventually (eventually_lt_nhds hinward)
  have hle : ∀ᶠ t : ℝ in 𝓝[>] 0,
      B * (r (x + t • v) / t) ≤ u (x + t • v) / t ∧
      u (x + t • v) / t ≤ b * (r (x + t • v) / t) := by
    filter_upwards [hpoint.eventually hcontrol, hneg, self_mem_nhdsWithin] with t hc hn ht
    have htpos : 0 < t := ht
    have hrneg : r (x + t • v) < 0 := by
      simpa only [zero_mul] using (div_lt_iff₀ htpos).mp hn
    constructor
    · simpa only [mul_div_assoc] using
        div_le_div_of_nonneg_right (hc hrneg).1 htpos.le
    · simpa only [mul_div_assoc] using
        div_le_div_of_nonneg_right (hc hrneg).2 htpos.le
  exact ⟨le_of_tendsto_of_tendsto (tendsto_const_nhds.mul htr) htu (hle.mono fun _ h ↦ h.1),
    le_of_tendsto_of_tendsto htu (tendsto_const_nhds.mul htr) (hle.mono fun _ h ↦ h.2)⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem linear_form_factor_of_kernel (f g : E →L[ℝ] ℝ) (hg : g ≠ 0)
    (hker : ∀ v, g v = 0 → f v = 0) : ∃ a : ℝ, f = a • g := by
  have he : ∃ w, g w ≠ 0 := by
    by_contra h
    push Not at h
    apply hg
    ext w
    exact h w
  obtain ⟨w, hw⟩ := he
  refine ⟨f w / g w, ?_⟩
  ext v
  have hz : g (v - (g v / g w) • w) = 0 := by
    simp only [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hw, sub_self]
  have hfz := hker _ hz
  simp only [map_sub, map_smul, smul_eq_mul] at hfz
  change f v = (f w / g w) * g v
  calc
    f v = (g v / g w) * f w := sub_eq_zero.mp hfz
    _ = _ := by ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem linear_form_exists_negative (g : E →L[ℝ] ℝ) (hg : g ≠ 0) :
    ∃ w, g w < 0 := by
  have he : ∃ w, g w ≠ 0 := by
    by_contra h
    push Not at h
    apply hg
    ext w
    exact h w
  obtain ⟨w, hw⟩ := he
  by_cases hn : g w < 0
  · exact ⟨w, hn⟩
  · refine ⟨-w, ?_⟩
    simp only [map_neg]
    exact neg_neg_of_pos (lt_of_le_of_ne (le_of_not_gt hn) (Ne.symm hw))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem boundary_gradient_factor_of_barriers {u r : E → ℝ} {K : Set E}
    {x : E} {b B : ℝ}
    (hu : DifferentiableAt ℝ u x) (hr : DifferentiableAt ℝ r x)
    (hux : u x = 0) (hrx : r x = 0) (hrne : fderiv ℝ r x ≠ 0)
    (hb : 0 ≤ b) (_ : b ≤ B)
    (hbarriers : ∀ y ∈ K, B * r y ≤ u y ∧ u y ≤ b * r y)
    (hnear : ∀ᶠ y in 𝓝 x, r y < 0 → y ∈ K) :
    ∃ a : ℝ, b ≤ a ∧ a ≤ B ∧ fderiv ℝ u x = a • fderiv ℝ r x := by
  have hcontrol : ∀ᶠ y in 𝓝 x, r y < 0 → B * r y ≤ u y ∧ u y ≤ b * r y := by
    filter_upwards [hnear] with y hy
    exact fun h ↦ hbarriers y (hy h)
  have habs : ∀ᶠ y in 𝓝 x, r y < 0 → |u y| ≤ B * |r y| := by
    filter_upwards [hcontrol] with y hy
    intro hry
    obtain ⟨hl, hu⟩ := hy hry
    have hnonpos : u y ≤ 0 := hu.trans (mul_nonpos_of_nonneg_of_nonpos hb hry.le)
    rw [abs_of_nonpos hnonpos, abs_of_neg hry]
    nlinarith
  have hbound := boundary_derivative_bound hu hr hux hrx hrne habs
  obtain ⟨a, ha⟩ := linear_form_factor_of_kernel (fderiv ℝ u x) (fderiv ℝ r x) hrne
    (fun v hv ↦ by simpa only [hv, abs_zero, mul_zero, abs_nonpos_iff] using hbound v)
  obtain ⟨w, hw⟩ := linear_form_exists_negative (fderiv ℝ r x) hrne
  have hineq := inward_barrier_derivatives hu hr hux hrx hcontrol hw
  simp only [ha, smul_apply, smul_eq_mul] at hineq
  exact ⟨a, (mul_le_mul_right_of_neg hw).mp hineq.2,
    (mul_le_mul_right_of_neg hw).mp hineq.1, ha⟩

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile0405

noncomputable section WrapFile0406
open Filter Set
open scoped Topology

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem real_linear_form_range_top (g : E →L[ℝ] ℝ) (hg : g ≠ 0) : g.range = ⊤ := by
  obtain ⟨w, hw⟩ := linear_form_exists_negative g hg
  apply LinearMap.range_eq_top.mpr
  intro t
  refine ⟨(t / g w) • w, ?_⟩
  change g ((t / g w) • w) = t
  simp only [map_smul, smul_eq_mul]
  exact div_mul_cancel₀ _ hw.ne

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem level_set_derivative_zero [CompleteSpace E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {r : E → ℝ} {r' : E →L[ℝ] ℝ} {f : E → F} {f' : E →L[ℝ] F} {x v : E}
    (hr : HasStrictFDerivAt r r' x) (hrne : r' ≠ 0)
    (hf : HasFDerivAt f f' x)
    (hzero : ∀ᶠ y in 𝓝 x, r y = r x → f y = 0) (hv : r' v = 0) : f' v = 0 := by
  let hsurj := real_linear_form_range_top r' hrne
  let I : r'.ker → E := hr.implicitFunction r r' hsurj (r x)
  have hIx : I 0 = x := hr.implicitFunction_apply_image hsurj
  have hI : HasFDerivAt I r'.ker.subtypeL 0 := (hr.to_implicitFunction hsurj).hasFDerivAt
  have hIt : Tendsto I (𝓝 0) (𝓝 x) := hIx ▸ hI.continuousAt.tendsto
  have hp : Tendsto (fun z : r'.ker ↦ (r x, z)) (𝓝 0) (𝓝 (r x, 0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hlevel : ∀ᶠ z : r'.ker in 𝓝 0, r (I z) = r x :=
    hp.eventually (hr.map_implicitFunction_eq hsurj)
  have heq : (fun z : r'.ker ↦ f (I z)) =ᶠ[𝓝 0] (fun _ ↦ (0 : F)) := by
    filter_upwards [hIt.eventually hzero, hlevel] with z hz hl
    exact hz hl
  have hfI : HasFDerivAt f f' (I 0) := by simpa only [hIx] using hf
  have hcomp : HasFDerivAt (fun z ↦ f (I z)) (f'.comp r'.ker.subtypeL) 0 := hfI.comp 0 hI
  have hder : f'.comp r'.ker.subtypeL = 0 := by
    rw [← hcomp.fderiv, heq.fderiv_eq]
    simp
  have heval := congrArg (fun L : r'.ker →L[ℝ] F ↦ L ⟨v, hv⟩) hder
  simpa using heval

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem level_set_gradient_factor [CompleteSpace E]
    {r u : E → ℝ} {x : E}
    (hr : HasStrictFDerivAt r (fderiv ℝ r x) x) (hrne : fderiv ℝ r x ≠ 0)
    (hu : DifferentiableAt ℝ u x)
    (hzero : ∀ᶠ y in 𝓝 x, r y = r x → u y = 0) :
    ∃ a : ℝ, fderiv ℝ u x = a • fderiv ℝ r x := by
  apply linear_form_factor_of_kernel _ _ hrne
  intro v hv
  exact level_set_derivative_zero hr hrne hu.hasFDerivAt hzero hv

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem level_set_tangent_hessian [CompleteSpace E]
    {r u : E → ℝ} {x v z : E} {a : ℝ}
    (hr : ContDiff ℝ 2 r) (hu : ContDiff ℝ 2 u) (hrne : fderiv ℝ r x ≠ 0)
    (hzero : ∀ᶠ y in 𝓝 x, r y = r x → u y = 0)
    (hfactor : fderiv ℝ u x = a • fderiv ℝ r x)
    (hv : fderiv ℝ r x v = 0) (hz : fderiv ℝ r x z = 0) :
    fderiv ℝ (fderiv ℝ u) x v z = a * fderiv ℝ (fderiv ℝ r) x v z := by
  obtain ⟨w, hw⟩ := linear_form_exists_negative (fderiv ℝ r x) hrne
  have hDr (q : E) : ContDiff ℝ 1 (directionalDerivative r q) :=
    contDiff_directionalDerivative hr (by norm_num) q
  have hDu (q : E) : ContDiff ℝ 1 (directionalDerivative u q) :=
    contDiff_directionalDerivative hu (by norm_num) q
  have hlocal : ∀ᶠ y in 𝓝 x, ∀ᶠ p in 𝓝 y, r p = r x → u p = 0 := by
    obtain ⟨U, hU, hUopen, hxU⟩ := mem_nhds_iff.mp hzero
    filter_upwards [hUopen.mem_nhds hxU] with y hy
    exact Filter.mem_of_superset (hUopen.mem_nhds hy) hU
  have hnonzero : ∀ᶠ y in 𝓝 x, directionalDerivative r w y ≠ 0 :=
    ((hDr w).continuous.tendsto x).eventually (eventually_ne_nhds hw.ne)
  have hcross : ∀ᶠ y in 𝓝 x, r y = r x →
      directionalDerivative r w y * directionalDerivative u z y -
        directionalDerivative u w y * directionalDerivative r z y = 0 := by
    filter_upwards [hlocal, hnonzero] with y hy hyn
    intro hry
    have hyrne : fderiv ℝ r y ≠ 0 := by
      intro heq
      exact hyn (by simp [directionalDerivative, heq])
    have hzy : ∀ᶠ p in 𝓝 y, r p = r y → u p = 0 := by
      simpa only [hry] using hy
    obtain ⟨c, hc⟩ := level_set_gradient_factor (hr.hasStrictFDerivAt (by norm_num))
      hyrne ((hu.differentiable (by norm_num)) y) hzy
    simp only [directionalDerivative, hc, smul_apply, smul_eq_mul]
    ring
  have hprod := (((hDr w).differentiable (by norm_num) x).hasFDerivAt.mul
    ((hDu z).differentiable (by norm_num) x).hasFDerivAt).sub
    (((hDu w).differentiable (by norm_num) x).hasFDerivAt.mul
      ((hDr z).differentiable (by norm_num) x).hasFDerivAt)
  have hd := level_set_derivative_zero (hr.hasStrictFDerivAt (by norm_num))
    hrne hprod hcross hv
  have hrr (p q : E) : fderiv ℝ (directionalDerivative r q) x p =
      fderiv ℝ (fderiv ℝ r) x p q := directionalDerivative_twice hr p q x
  have huu (p q : E) : fderiv ℝ (directionalDerivative u q) x p =
      fderiv ℝ (fderiv ℝ u) x p q := directionalDerivative_twice hu p q x
  have huz : directionalDerivative u z x = 0 := by
    simp only [directionalDerivative, hfactor, smul_apply, smul_eq_mul, hz, mul_zero]
  have huw : directionalDerivative u w x = a * fderiv ℝ r x w := by
    simp only [directionalDerivative, hfactor, smul_apply, smul_eq_mul]
  simp only [sub_apply, add_apply, smul_apply,
    smul_eq_mul, hrr, huu] at hd
  rw [huz, huw] at hd
  simp only [directionalDerivative, hz, zero_mul, add_zero] at hd
  have heq : fderiv ℝ r x w * (fderiv ℝ (fderiv ℝ u) x v z -
      a * fderiv ℝ (fderiv ℝ r) x v z) = 0 := by nlinarith [hd]
  exact sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left hw.ne)

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile0406

noncomputable section WrapFile0411
open Filter Set
open scoped Topology

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion

section Normed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem bilinear_hyperplane_decomposition (H : E →L[ℝ] E →L[ℝ] ℝ)
    (g : E →L[ℝ] ℝ) (hg : g ≠ 0)
    (hsymm : ∀ v w, H v w = H w v)
    (htan : ∀ v w, g v = 0 → g w = 0 → H v w = 0) :
    ∃ l : E →L[ℝ] ℝ, ∀ v w, H v w = g v * l w + l v * g w := by
  obtain ⟨e₀, he₀⟩ := linear_form_exists_negative g hg
  let e := (g e₀)⁻¹ • e₀
  have he : g e = 1 := by simp [e, he₀.ne]
  refine ⟨H e - (H e e / 2) • g, ?_⟩
  intro v w
  have h := htan (v - g v • e) (w - g w • e) (by simp [he]) (by simp [he])
  simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul] at h ⊢
  rw [hsymm e v]
  nlinarith [h]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem boundary_hessian_decomposition [CompleteSpace E]
    {r u : E → ℝ} {x : E} {a : ℝ}
    (hr : ContDiff ℝ 2 r) (hu : ContDiff ℝ 2 u) (hrne : fderiv ℝ r x ≠ 0)
    (hzero : ∀ᶠ y in 𝓝 x, r y = r x → u y = 0)
    (hfactor : fderiv ℝ u x = a • fderiv ℝ r x) :
    ∃ l : E →L[ℝ] ℝ, ∀ v w,
      fderiv ℝ (fderiv ℝ u) x v w = a * fderiv ℝ (fderiv ℝ r) x v w +
        fderiv ℝ r x v * l w + l v * fderiv ℝ r x w := by
  let H := fderiv ℝ (fderiv ℝ u) x - a • fderiv ℝ (fderiv ℝ r) x
  have hs : ∀ v w, H v w = H w v := by
    intro v w
    simp only [H, sub_apply, smul_apply, smul_eq_mul]
    rw [(hu.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq v w,
      (hr.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq v w]
  have ht : ∀ v w, fderiv ℝ r x v = 0 → fderiv ℝ r x w = 0 → H v w = 0 := by
    intro v w hv hw
    simp only [H, sub_apply, smul_apply, smul_eq_mul]
    rw [level_set_tangent_hessian hr hu hrne hzero hfactor hv hw]
    ring
  obtain ⟨l, hl⟩ := bilinear_hyperplane_decomposition H (fderiv ℝ r x) hrne hs ht
  refine ⟨l, fun v w ↦ ?_⟩
  have h := hl v w
  simp only [H, sub_apply, smul_apply, smul_eq_mul] at h
  linarith

end Normed

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem boundary_realHessian_decomposition {n s : ℕ}
    {r u : CoordinateSpace n s → ℝ} {x : CoordinateSpace n s} {a : ℝ}
    (hr : ContDiff ℝ 2 r) (hu : ContDiff ℝ 2 u) (hrne : fderiv ℝ r x ≠ 0)
    (hzero : ∀ᶠ y in 𝓝 x, r y = r x → u y = 0)
    (hfactor : fderiv ℝ u x = a • fderiv ℝ r x) :
    ∃ l : Fin n × Fin s → ℝ, realHessian u x = a • realHessian r x +
      Matrix.of (fun i j ↦ realGradient r x i * l j) +
      Matrix.of (fun i j ↦ l i * realGradient r x j) := by
  obtain ⟨l, hl⟩ := boundary_hessian_decomposition hr hu hrne hzero hfactor
  refine ⟨fun i ↦ l (coordinateVector i), ?_⟩
  ext i j
  exact hl (coordinateVector i) (coordinateVector j)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem boundary_quaternionHessian_decomposition {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {r u : CoordinateSpace n s → ℝ} {x : CoordinateSpace n s} {a : ℝ}
    (hr : ContDiff ℝ 2 r) (hu : ContDiff ℝ 2 u) (hrne : fderiv ℝ r x ≠ 0)
    (hzero : ∀ᶠ y in 𝓝 x, r y = r x → u y = 0)
    (hfactor : fderiv ℝ u x = a • fderiv ℝ r x) :
    ∃ l : Fin n → Quaternion ℝ, quaternionHessian e u x = a • quaternionHessian e r x +
      Matrix.of (fun i j ↦ quaternionGradient e r x i * star (l j)) +
      Matrix.of (fun i j ↦ l i * star (quaternionGradient e r x j)) := by
  obtain ⟨l, hl⟩ := boundary_realHessian_decomposition hr hu hrne hzero hfactor
  refine ⟨OAI.Analysis.Calculus.Quaternion.gradientMap e l, ?_⟩
  simp only [quaternionHessian, quaternionGradient, hl, OAI.Analysis.Calculus.Quaternion.hessianMap_add,
    OAI.Analysis.Calculus.Quaternion.hessianMap_smul, OAI.Analysis.Calculus.Quaternion.hessianMap_tensor]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionForm_smul_matrix {n : ℕ} (a : ℝ)
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (z : Fin n → Quaternion ℝ) :
    quaternionForm (a • A) z = a • quaternionForm A z := by
  simp [quaternionForm, Finset.smul_sum]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionForm_tensor {n : ℕ} (g l z : Fin n → Quaternion ℝ) :
    quaternionForm (Matrix.of (fun i j ↦ g i * star (l j))) z =
      (∑ i, star (z i) * g i) * (∑ j, star (l j) * z j) := by
  simp only [quaternionForm, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem boundary_quaternionHessian_tangent {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {r u : CoordinateSpace n s → ℝ} {x : CoordinateSpace n s} {a : ℝ}
    (hr : ContDiff ℝ 2 r) (hu : ContDiff ℝ 2 u) (hrne : fderiv ℝ r x ≠ 0)
    (hzero : ∀ᶠ y in 𝓝 x, r y = r x → u y = 0)
    (hfactor : fderiv ℝ u x = a • fderiv ℝ r x)
    (z : Fin n → Quaternion ℝ)
    (hz : ∑ i, star (quaternionGradient e r x i) * z i = 0) :
    quaternionForm (quaternionHessian e u x) z =
      a • quaternionForm (quaternionHessian e r x) z := by
  obtain ⟨l, hl⟩ := boundary_quaternionHessian_decomposition e hr hu hrne hzero hfactor
  have hz' : ∑ i, star (z i) * quaternionGradient e r x i = 0 := by
    simpa only [star_sum, star_mul, star_star, star_zero] using congrArg star hz
  rw [hl, quaternionForm_add, quaternionForm_add, quaternionForm_smul_matrix,
    quaternionForm_tensor, quaternionForm_tensor, hz', hz]
  simp

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile0411

noncomputable section WrapFile1063
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def flatteningMap (r : E → ℝ) (x : E) (g : E →L[ℝ] ℝ) (w : E) (y : E) : E :=
  (y - x) + (r y - r x - g (y - x)) • w

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem flatteningMap_base (r : E → ℝ) (x : E) (g : E →L[ℝ] ℝ) (w : E) :
    flatteningMap r x g w x = 0 := by simp [flatteningMap]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem flatteningMap_level (r : E → ℝ) (x : E) (g : E →L[ℝ] ℝ) (w : E)
    (hw : g w = 1) (y : E) : g (flatteningMap r x g w y) = r y - r x := by
  simp only [flatteningMap, map_add, map_smul, hw, smul_eq_mul, mul_one]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_flatteningMap {r : E → ℝ} {n : WithTop ℕ∞}
    (hr : ContDiff ℝ n r) (x : E) (g : E →L[ℝ] ℝ) (w : E) :
    ContDiff ℝ n (flatteningMap r x g w) := by
  exact (contDiff_id.sub contDiff_const).add
    (((hr.sub contDiff_const).sub (g.contDiff.comp (contDiff_id.sub contDiff_const))).smul contDiff_const)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasFDerivAt_flatteningMap {r : E → ℝ} {x : E} {g : E →L[ℝ] ℝ}
    (hr : HasFDerivAt r g x) (w : E) :
    HasFDerivAt (flatteningMap r x g w) (ContinuousLinearMap.id ℝ E) x := by
  have hid : HasFDerivAt (fun y : E => y - x) (ContinuousLinearMap.id ℝ E) x := by
    simpa using (hasFDerivAt_id x).sub_const x
  have hg : HasFDerivAt (fun y : E => g (y - x)) g x := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using g.hasFDerivAt.comp x hid
  have hz : HasFDerivAt (fun y => r y - r x - g (y - x)) (0 : E →L[ℝ] ℝ) x := by
    simpa using! (hr.sub_const (r x)).sub hg
  have h := hid.add (hz.smul_const w)
  change HasFDerivAt (flatteningMap r x g w)
    (ContinuousLinearMap.id ℝ E + (0 : E →L[ℝ] ℝ).smulRight w) x at h
  simpa using h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_boundary_flattening [CompleteSpace E]
    {r : E → ℝ} (hr : ContDiff ℝ 3 r) (x : E) (hg : fderiv ℝ r x ≠ 0) :
    ∃ (w : E) (F : E → E) (R : ℝ), 0 < R ∧ fderiv ℝ r x w = 1 ∧ F 0 = x ∧
      HasFDerivAt F (ContinuousLinearMap.id ℝ E) 0 ∧
      (∀ y ∈ Metric.closedBall 0 R, ContDiffAt ℝ 3 F y) ∧
      (∀ y ∈ Metric.closedBall 0 R, flatteningMap r x (fderiv ℝ r x) w (F y) = y) ∧
      (∀ y ∈ Metric.closedBall 0 R, r (F y) - r x = fderiv ℝ r x y) := by
  have hsurj := OAI.Analysis.PDE.Dirichlet.real_linear_form_range_top (fderiv ℝ r x) hg
  obtain ⟨w, hw⟩ := LinearMap.range_eq_top.mp hsurj 1
  let P := flatteningMap r x (fderiv ℝ r x) w
  have hP : ContDiffAt ℝ 3 P x := (contDiff_flatteningMap hr x _ w).contDiffAt
  have hd : HasFDerivAt P (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) x :=
    hasFDerivAt_flatteningMap (hr.differentiable (by norm_num) x).hasFDerivAt w
  let F := hP.localInverse hd (by norm_num)
  have hPx : P x = 0 := flatteningMap_base r x _ w
  have hF0 : F 0 = x := by rw [← hPx]; exact hP.localInverse_apply_image hd (by norm_num)
  have hF : ContDiffAt ℝ 3 F 0 := by
    rw [← hPx]; exact hP.to_localInverse hd (by norm_num)
  have hstrict := hP.hasStrictFDerivAt' hd (by norm_num)
  have hDF : HasFDerivAt F (ContinuousLinearMap.id ℝ E) 0 := by
    simpa [F, ContDiffAt.localInverse, hstrict, hPx] using hstrict.to_localInverse.hasFDerivAt
  have hinv : ∀ᶠ y in 𝓝 (0 : E), P (F y) = y := by
    simpa [F, ContDiffAt.localInverse, hstrict, hPx] using hstrict.eventually_right_inverse
  have hgood : ∀ᶠ y in 𝓝 (0 : E), ContDiffAt ℝ 3 F y ∧ P (F y) = y :=
    (hF.eventually (by norm_num)).and hinv
  obtain ⟨ε, hε, heps⟩ := Metric.mem_nhds_iff.mp hgood
  have hsmall : Metric.closedBall (0 : E) (ε / 2) ⊆ Metric.ball 0 ε :=
    Metric.closedBall_subset_ball (by linarith)
  refine ⟨w, F, ε / 2, by positivity, hw, hF0, hDF,
    (fun y hy => (heps (hsmall hy)).1), (fun y hy => (heps (hsmall hy)).2), ?_⟩
  intro y hy
  have he := congrArg (fderiv ℝ r x) (heps (hsmall hy)).2
  rwa [flatteningMap_level r x _ w hw] at he

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1063

noncomputable section WrapFile1065
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Filter
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eventually_C3_derivative_bounds {f : E → F} {x : E} (hf : ContDiffAt ℝ 3 f x) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 x,
      ContDiffAt ℝ 3 f y ∧ ‖fderiv ℝ f y‖ ≤ C ∧
      ‖iteratedFDeriv ℝ 2 f y‖ ≤ C ∧
      ‖iteratedFDeriv ℝ 3 f y‖ ≤ C := by
  have h1 : ContDiffAt ℝ 2 (fderiv ℝ f) x := hf.fderiv_right (by norm_num)
  have h2 : ContinuousAt (iteratedFDeriv ℝ 2 f) x := hf.continuousAt_iteratedFDeriv (by norm_num)
  have h3 : ContinuousAt (iteratedFDeriv ℝ 3 f) x := hf.continuousAt_iteratedFDeriv (by norm_num)
  let C := ‖fderiv ℝ f x‖ + ‖iteratedFDeriv ℝ 2 f x‖ + ‖iteratedFDeriv ℝ 3 f x‖ + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have h1C : ‖fderiv ℝ f x‖ < C := by
    dsimp [C]; linarith [norm_nonneg (iteratedFDeriv ℝ 2 f x), norm_nonneg (iteratedFDeriv ℝ 3 f x)]
  have h2C : ‖iteratedFDeriv ℝ 2 f x‖ < C := by
    dsimp [C]; linarith [norm_nonneg (fderiv ℝ f x), norm_nonneg (iteratedFDeriv ℝ 3 f x)]
  have h3C : ‖iteratedFDeriv ℝ 3 f x‖ < C := by
    dsimp [C]; linarith [norm_nonneg (fderiv ℝ f x), norm_nonneg (iteratedFDeriv ℝ 2 f x)]
  refine ⟨C, hC, ?_⟩
  filter_upwards [hf.eventually (by norm_num),
    h1.continuousAt.norm.tendsto.eventually (eventually_lt_nhds h1C),
    h2.norm.tendsto.eventually (eventually_lt_nhds h2C),
    h3.norm.tendsto.eventually (eventually_lt_nhds h3C)] with y hy h1y h2y h3y
  exact ⟨hy, h1y.le, h2y.le, h3y.le⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eventually_derivative_close_id {f : E → E} {x : E}
    (hf : ContDiffAt ℝ 3 f x) (hD : fderiv ℝ f x = ContinuousLinearMap.id ℝ E) :
    ∀ᶠ y in 𝓝 x, ‖fderiv ℝ f y - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2 := by
  have hc : ContinuousAt (fun y => ‖fderiv ℝ f y - ContinuousLinearMap.id ℝ E‖) x :=
    ((hf.fderiv_right (m := 2) (by norm_num)).continuousAt.sub continuousAt_const).norm
  have hh : ‖fderiv ℝ f x - ContinuousLinearMap.id ℝ E‖ < 1 / 2 := by rw [hD]; norm_num
  exact (hc.tendsto.eventually (eventually_lt_nhds hh)).mono (fun _ h => h.le)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_bounded_boundary_flattening [CompleteSpace E]
    {r : E → ℝ} (hr : ContDiff ℝ 3 r) (x : E) (hg : fderiv ℝ r x ≠ 0) :
    ∃ (w : E) (F : E → E) (R C : ℝ), 0 < R ∧ 0 < C ∧ fderiv ℝ r x w = 1 ∧ F 0 = x ∧
      HasFDerivAt F (ContinuousLinearMap.id ℝ E) 0 ∧
      ∀ y ∈ Metric.closedBall 0 R,
        ContDiffAt ℝ 3 F y ∧
        flatteningMap r x (fderiv ℝ r x) w (F y) = y ∧
        r (F y) - r x = fderiv ℝ r x y ∧
        ‖fderiv ℝ F y - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2 ∧
        ‖fderiv ℝ (flatteningMap r x (fderiv ℝ r x) w) (F y) - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2 ∧
        ‖fderiv ℝ F y‖ ≤ C ∧ ‖iteratedFDeriv ℝ 2 F y‖ ≤ C ∧
        ‖iteratedFDeriv ℝ 3 F y‖ ≤ C ∧
        ‖fderiv ℝ (flatteningMap r x (fderiv ℝ r x) w) (F y)‖ ≤ C ∧
        ‖iteratedFDeriv ℝ 2 (flatteningMap r x (fderiv ℝ r x) w) (F y)‖ ≤ C ∧
        ‖iteratedFDeriv ℝ 3 (flatteningMap r x (fderiv ℝ r x) w) (F y)‖ ≤ C := by
  obtain ⟨w, F, R, hR, hw, hF0, hDF, hF, hinv, hlevel⟩ := exists_boundary_flattening hr x hg
  have h00 : (0 : E) ∈ Metric.closedBall 0 R := by simp [hR.le]
  have hFbase := hF 0 h00
  let P := flatteningMap r x (fderiv ℝ r x) w
  have hP : ContDiffAt ℝ 3 P x := (contDiff_flatteningMap hr x _ w).contDiffAt
  have hDP : fderiv ℝ P x = ContinuousLinearMap.id ℝ E :=
    (hasFDerivAt_flatteningMap (hr.differentiable (by norm_num) x).hasFDerivAt w).fderiv
  obtain ⟨C1, hC1, hbF⟩ := eventually_C3_derivative_bounds hFbase
  obtain ⟨C2, hC2, hbP⟩ := eventually_C3_derivative_bounds hP
  have hlim : Tendsto F (𝓝 0) (𝓝 x) := by simpa only [hF0] using hFbase.continuousAt.tendsto
  have hgood : ∀ᶠ y in 𝓝 (0 : E), y ∈ Metric.closedBall 0 R ∧
      (ContDiffAt ℝ 3 F y ∧ ‖fderiv ℝ F y‖ ≤ C1 ∧ ‖iteratedFDeriv ℝ 2 F y‖ ≤ C1 ∧
        ‖iteratedFDeriv ℝ 3 F y‖ ≤ C1) ∧
      (ContDiffAt ℝ 3 P (F y) ∧ ‖fderiv ℝ P (F y)‖ ≤ C2 ∧ ‖iteratedFDeriv ℝ 2 P (F y)‖ ≤ C2 ∧
        ‖iteratedFDeriv ℝ 3 P (F y)‖ ≤ C2) ∧
      ‖fderiv ℝ F y - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2 ∧
      ‖fderiv ℝ P (F y) - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2 := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : E) hR, hbF, hlim.eventually hbP,
      eventually_derivative_close_id hFbase hDF.fderiv,
      hlim.eventually (eventually_derivative_close_id hP hDP)] with y hy hyF hyP hcloseF hcloseP
    exact ⟨hy, hyF, hyP, hcloseF, hcloseP⟩
  obtain ⟨ε, hε, heps⟩ := Metric.mem_nhds_iff.mp hgood
  refine ⟨w, F, ε / 2, max C1 C2, by positivity, lt_max_of_lt_left hC1,
    hw, hF0, hDF, ?_⟩
  intro y hy
  have hs := heps (Metric.closedBall_subset_ball (by linarith : ε / 2 < ε) hy)
  exact ⟨hs.2.1.1, hinv y hs.1, hlevel y hs.1, hs.2.2.2.1, hs.2.2.2.2,
    hs.2.1.2.1.trans (le_max_left _ _), hs.2.1.2.2.1.trans (le_max_left _ _),
    hs.2.1.2.2.2.trans (le_max_left _ _), hs.2.2.1.2.1.trans (le_max_right _ _),
    hs.2.2.1.2.2.1.trans (le_max_right _ _), hs.2.2.1.2.2.2.trans (le_max_right _ _)⟩

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1065

noncomputable section WrapFile1066
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def pullbackEllipticOperator (T A : E →L[ℝ] E) : E →L[ℝ] E :=
  T.comp (A.comp T.adjoint)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem pullbackEllipticOperator_form (T A : E →L[ℝ] E) (v : E) :
    inner ℝ v (pullbackEllipticOperator T A v) = inner ℝ (T.adjoint v) (A (T.adjoint v)) := by
  exact (T.adjoint_inner_left (A (T.adjoint v)) v).symm

omit [CompleteSpace E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem near_identity_norm_bounds (T : E →L[ℝ] E)
    (hT : ‖T - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2) (v : E) :
    ‖v‖ / 2 ≤ ‖T v‖ ∧ ‖T v‖ ≤ (3 / 2) * ‖v‖ := by
  have hd : ‖T v - v‖ ≤ (1 / 2 : ℝ) * ‖v‖ := by
    have hh := (T - ContinuousLinearMap.id ℝ E).le_opNorm v
    simp only [sub_apply, ContinuousLinearMap.id_apply] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right hT (norm_nonneg v))
  have hh := abs_le.mp ((abs_norm_sub_norm_le (T v) v).trans hd)
  constructor <;> linarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem adjoint_near_identity (T : E →L[ℝ] E)
    (hT : ‖T - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2) :
    ‖T.adjoint - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2 := by
  have hh : ‖(T - ContinuousLinearMap.id ℝ E).adjoint‖ ≤ 1 / 2 := by
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact hT
  simpa only [map_sub, ContinuousLinearMap.adjoint_id] using hh

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem pullbackEllipticOperator_bounds (T A : E →L[ℝ] E)
    {lam L : ℝ} (hlam : 0 ≤ lam) (hL : 0 ≤ L)
    (hT : ‖T - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2)
    (hlo : ∀ v : E, lam * ‖v‖ ^ 2 ≤ inner ℝ v (A v))
    (hhi : ∀ v : E, inner ℝ v (A v) ≤ L * ‖v‖ ^ 2) (v : E) :
    (lam / 4) * ‖v‖ ^ 2 ≤ inner ℝ v (pullbackEllipticOperator T A v) ∧
      inner ℝ v (pullbackEllipticOperator T A v) ≤ (9 * L / 4) * ‖v‖ ^ 2 := by
  rw [pullbackEllipticOperator_form]
  have hn := near_identity_norm_bounds T.adjoint (adjoint_near_identity T hT) v
  have hslo : ‖v‖ ^ 2 / 4 ≤ ‖T.adjoint v‖ ^ 2 := by nlinarith [norm_nonneg v, norm_nonneg (T.adjoint v)]
  have hshi : ‖T.adjoint v‖ ^ 2 ≤ (9 / 4) * ‖v‖ ^ 2 := by nlinarith [norm_nonneg v, norm_nonneg (T.adjoint v)]
  have hl := (mul_le_mul_of_nonneg_left hslo hlam).trans (hlo (T.adjoint v))
  have hh := (hhi (T.adjoint v)).trans (mul_le_mul_of_nonneg_left hshi hL)
  constructor <;> nlinarith

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1066

noncomputable section WrapFile1070
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Filter
open scoped Topology

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem second_fderiv_comp
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : E → F} {f : F → G} {x : E}
    (hf : ContDiffAt ℝ 2 f (g x)) (hg : ContDiffAt ℝ 2 g x) (v w : E) :
    fderiv ℝ (fderiv ℝ (fun y => f (g y))) x v w =
      fderiv ℝ (fderiv ℝ f) (g x) (fderiv ℝ g x v) (fderiv ℝ g x w) +
      fderiv ℝ f (g x) (fderiv ℝ (fderiv ℝ g) x v w) := by
  have hfg : (fun y => fderiv ℝ (fun z => f (g z)) y) =ᶠ[𝓝 x]
      (fun y => (fderiv ℝ f (g y)).comp (fderiv ℝ g y)) := by
    filter_upwards [hg.eventually (by norm_num),
      hg.continuousAt.tendsto.eventually (hf.eventually (by norm_num))] with y hgy hfy
    exact fderiv_fun_comp y (hfy.differentiableAt (by norm_num)) (hgy.differentiableAt (by norm_num))
  have h1 := ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt.comp x
    (hg.differentiableAt (by norm_num)).hasFDerivAt
  have h2 := ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hd := h1.clm_comp h2
  have he := hfg.fderiv_eq.trans hd.fderiv
  have hh := congrArg (fun L => L v w) he
  simpa [ContinuousLinearMap.comp_apply, add_comm] using hh

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1070

noncomputable section WrapFile1071
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem inner_fderiv_gradient_at {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (v w : E) :
    inner ℝ (fderiv ℝ (gradient f) x v) w = fderiv ℝ (fderiv ℝ f) x v w := by
  have hd : fderiv ℝ (gradient f) x =
      (toDual ℝ E).symm.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ f) x) := by
    exact ((toDual ℝ E).symm.hasFDerivAt.comp x
      ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt).fderiv
  rw [hd]
  change ((toDual ℝ E) ((toDual ℝ E).symm (fderiv ℝ (fderiv ℝ f) x v))) w = _
  rw [LinearIsometryEquiv.apply_symm_apply]

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem second_fderiv_linear_comp (L : E →L[ℝ] ℝ) {g : E → E} {x : E}
    (hg : ContDiffAt ℝ 2 g x) (v w : E) :
    fderiv ℝ (fderiv ℝ (fun y => L (g y))) x v w = L (fderiv ℝ (fderiv ℝ g) x v w) := by
  have hL : fderiv ℝ (L : E → ℝ) = fun _ => L := funext (fun _ => L.fderiv)
  have hz : fderiv ℝ (fun _ : E => L) (g x) = 0 := by
    simp
  simpa only [hL, hz, zero_apply, zero_add] using!
    second_fderiv_comp L.contDiff.contDiffAt hg v w

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hessianOperator_comp {u : E → ℝ} {g : E → E} {x : E}
    (hu : ContDiffAt ℝ 2 u (g x)) (hg : ContDiffAt ℝ 2 g x) :
    fderiv ℝ (gradient (fun y => u (g y))) x =
      (fderiv ℝ g x).adjoint.comp ((fderiv ℝ (gradient u) (g x)).comp (fderiv ℝ g x)) +
      fderiv ℝ (gradient (fun y => fderiv ℝ u (g x) (g y))) x := by
  have hcomp : ContDiffAt ℝ 2 (fun y => u (g y)) x := hu.comp x hg
  have hlin : ContDiffAt ℝ 2 (fun y => fderiv ℝ u (g x) (g y)) x :=
    (fderiv ℝ u (g x)).contDiff.contDiffAt.comp x hg
  ext v
  apply ext_inner_right ℝ
  intro w
  simp only [add_apply, ContinuousLinearMap.comp_apply, inner_add_left]
  rw [inner_fderiv_gradient_at hcomp,
    ContinuousLinearMap.adjoint_inner_left, inner_fderiv_gradient_at hu,
    inner_fderiv_gradient_at hlin,
    second_fderiv_linear_comp _ hg]
  exact second_fderiv_comp hu hg v w

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem ellipticTrace_comp (A : E → E →L[ℝ] E) {u : E → ℝ} {g : E → E} {x : E}
    (hu : ContDiffAt ℝ 2 u (g x)) (hg : ContDiffAt ℝ 2 g x) :
    ellipticTrace A (fun y => u (g y)) x =
      ellipticTrace (fun _ => pullbackEllipticOperator (fderiv ℝ g x) (A x)) u (g x) +
      ellipticTrace A (fun y => fderiv ℝ u (g x) (g y)) x := by
  unfold ellipticTrace
  rw [hessianOperator_comp hu hg, ContinuousLinearMap.comp_add,
    ContinuousLinearMap.toLinearMap_add, map_add]
  congr 1
  let a := (A x).toLinearMap
  let t := (fderiv ℝ g x).toLinearMap
  let s := (fderiv ℝ g x).adjoint.toLinearMap
  let h := (fderiv ℝ (gradient u) (g x)).toLinearMap
  change LinearMap.trace ℝ E (a * (s * (h * t))) = LinearMap.trace ℝ E ((t * (a * s)) * h)
  simpa only [mul_assoc] using LinearMap.trace_mul_comm ℝ (a * s * h) t

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1071

noncomputable section WrapFile1072
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem second_fderiv_norm_bound {g : E → E} (x v w : E) :
    ‖fderiv ℝ (fderiv ℝ g) x v w‖ ≤ ‖iteratedFDeriv ℝ 2 g x‖ * ‖v‖ * ‖w‖ := by
  have hh := (iteratedFDeriv ℝ 2 g x).le_opNorm ![v, w]
  simpa [iteratedFDeriv_two_apply, Fin.prod_univ_two, mul_assoc] using hh

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hessian_linear_comp_norm (L : E →L[ℝ] ℝ) {g : E → E} {x : E}
    (hg : ContDiffAt ℝ 2 g x) :
    ‖fderiv ℝ (gradient (fun y => L (g y))) x‖ ≤ ‖L‖ * ‖iteratedFDeriv ℝ 2 g x‖ := by
  let H := fderiv ℝ (gradient (fun y => L (g y))) x
  have hk : ContDiffAt ℝ 2 (fun y => L (g y)) x := L.contDiff.contDiffAt.comp x hg
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro v
  change ‖H v‖ ≤ ‖L‖ * ‖iteratedFDeriv ℝ 2 g x‖ * ‖v‖
  by_cases hz : H v = 0
  · rw [hz, norm_zero]; positivity
  have hp : 0 < ‖H v‖ := norm_pos_iff.mpr hz
  have he : ‖H v‖ ^ 2 = L (fderiv ℝ (fderiv ℝ g) x v (H v)) := by
    rw [← real_inner_self_eq_norm_sq]
    change inner ℝ (fderiv ℝ (gradient (fun y => L (g y))) x v) (H v) = _
    rw [inner_fderiv_gradient_at hk, second_fderiv_linear_comp L hg]
  have hb := (L.le_opNorm (fderiv ℝ (fderiv ℝ g) x v (H v))).trans
    (mul_le_mul_of_nonneg_left (second_fderiv_norm_bound x v (H v)) (norm_nonneg L))
  rw [Real.norm_eq_abs, ← he, abs_of_nonneg (sq_nonneg _)] at hb
  nlinarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem abs_trace_le_finrank_norm (T : E →L[ℝ] E) :
    |LinearMap.trace ℝ E T.toLinearMap| ≤ Module.finrank ℝ E * ‖T‖ := by
  classical
  let b := stdOrthonormalBasis ℝ E
  rw [LinearMap.trace_eq_sum_inner _ b]
  calc
    |∑ i, inner ℝ (b i) (T (b i))| ≤ ∑ i, |inner ℝ (b i) (T (b i))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin (Module.finrank ℝ E), ‖T‖ := by
      apply Finset.sum_le_sum
      intro i _
      have hh := abs_real_inner_le_norm (b i) (T (b i))
      rw [b.orthonormal.norm_eq_one i, one_mul] at hh
      exact hh.trans (by simpa only [b.orthonormal.norm_eq_one i, mul_one] using T.le_opNorm (b i))
    _ = _ := by simp []

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem ellipticTrace_linear_comp_bound (A : E → E →L[ℝ] E) (L : E →L[ℝ] ℝ)
    {g : E → E} {x : E} (hg : ContDiffAt ℝ 2 g x) :
    |ellipticTrace A (fun y => L (g y)) x| ≤
      Module.finrank ℝ E * ‖A x‖ * ‖L‖ * ‖iteratedFDeriv ℝ 2 g x‖ := by
  unfold ellipticTrace
  have htrace := abs_trace_le_finrank_norm ((A x).comp (fderiv ℝ (gradient (fun y => L (g y))) x))
  have hnorm := ((A x).opNorm_comp_le _).trans
    (mul_le_mul_of_nonneg_left (hessian_linear_comp_norm L hg) (norm_nonneg _))
  have hh := htrace.trans (mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg _))
  simpa only [mul_assoc] using hh

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1072

noncomputable section WrapFile1321
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.PDE.Dirichlet InnerProductSpace

section Calculus
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def fieldDerivative (u : E → ℝ) (T : E → E) (x : E) : ℝ := fderiv ℝ u x (T x)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_fieldDerivative {u : E → ℝ} {T : E → E} {m n : WithTop ENat}
    (hu : ContDiff ℝ n u) (hT : ContDiff ℝ m T) (hmn : m + 1 ≤ n) :
    ContDiff ℝ m (fieldDerivative u T) :=
  (hu.fderiv_right hmn).clm_apply hT

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem directionalDerivative_fieldDerivative {u : E → ℝ} {T : E → E}
    (hu : ContDiff ℝ 2 u) (hT : Differentiable ℝ T) (v x : E) :
    OAI.Analysis.PDE.Dirichlet.directionalDerivative (fieldDerivative u T) v x =
      fderiv ℝ u x (fderiv ℝ T x v) + fderiv ℝ (fderiv ℝ u) x v (T x) := by
  unfold OAI.Analysis.PDE.Dirichlet.directionalDerivative fieldDerivative
  rw [fderiv_clm_apply ((hu.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x) (hT x)]
  rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hessian_fieldDerivative {u : E → ℝ} {T : E → E}
    (hu : ContDiff ℝ 3 u) (hT : ContDiff ℝ 2 T) (v w x : E) :
    fderiv ℝ (fderiv ℝ (fieldDerivative u T)) x v w =
      fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x v w (T x) +
      fderiv ℝ (fderiv ℝ u) x v (fderiv ℝ T x w) +
      fderiv ℝ (fderiv ℝ u) x w (fderiv ℝ T x v) +
      fderiv ℝ u x (fderiv ℝ (fderiv ℝ T) x v w) := by
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  have hf : ContDiff ℝ 2 (fieldDerivative u T) := contDiff_fieldDerivative hu hT (by norm_num)
  have hD1 := (hu.fderiv_right (m := 2) (by norm_num)).differentiable (by norm_num)
  have hD2 := ((hu.fderiv_right (m := 2) (by norm_num)).fderiv_right
    (m := 1) (by norm_num)).differentiable (by norm_num)
  have hDT := (hT.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hP : Differentiable ℝ (fun y => fderiv ℝ (fderiv ℝ u) y w) :=
    hD2.clm_apply (differentiable_const w)
  have hQ : Differentiable ℝ (fun y => fderiv ℝ T y w) :=
    hDT.clm_apply (differentiable_const w)
  have hfirst : OAI.Analysis.PDE.Dirichlet.directionalDerivative (fieldDerivative u T) w =
      fun y => fderiv ℝ u y (fderiv ℝ T y w) + fderiv ℝ (fderiv ℝ u) y w (T y) :=
    funext (directionalDerivative_fieldDerivative hu2 (hT.differentiable (by norm_num)) w)
  have hconst : fderiv ℝ (fun _ : E => w) x = 0 := by
    simp
  rw [← OAI.Analysis.PDE.Dirichlet.directionalDerivative_twice hf v w x, hfirst]
  unfold OAI.Analysis.PDE.Dirichlet.directionalDerivative
  have hadd : fderiv ℝ (fun y => fderiv ℝ u y (fderiv ℝ T y w) +
      fderiv ℝ (fderiv ℝ u) y w (T y)) x =
      fderiv ℝ (fun y => fderiv ℝ u y (fderiv ℝ T y w)) x +
      fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ u) y w (T y)) x :=
    (((hD1 x).clm_apply (hQ x)).hasFDerivAt.add
      ((hP x).clm_apply (hT.differentiable (by norm_num) x)).hasFDerivAt).fderiv
  rw [hadd,
    fderiv_clm_apply (hD1 x) (hQ x), fderiv_clm_apply (hP x) (hT.differentiable (by norm_num) x),
    fderiv_clm_apply (hDT x) (differentiableAt_const w),
    fderiv_clm_apply (hD2 x) (differentiableAt_const w)]
  simp only [hconst, ContinuousLinearMap.comp_zero, zero_add, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  simp [add_comm, add_left_comm, add_assoc]

end Calculus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hessianOperator_fieldDerivative {u : E → ℝ} {T : E → E}
    (hu : ContDiff ℝ 3 u) (hT : ContDiff ℝ 2 T) (x : E) :
    fderiv ℝ (gradient (fieldDerivative u T)) x =
      fderiv ℝ (gradient (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (T x))) x +
      (fderiv ℝ T x).adjoint.comp (fderiv ℝ (gradient u) x) +
      (fderiv ℝ (gradient u) x).comp (fderiv ℝ T x) +
      fderiv ℝ (gradient (fun y => fderiv ℝ u x (T y))) x := by
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  have hf := contDiff_fieldDerivative hu hT (m := 2) (by norm_num)
  have hd := OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative hu (m := 2) (by norm_num) (T x)
  have hl : ContDiff ℝ 2 (fun y => fderiv ℝ u x (T y)) := (fderiv ℝ u x).contDiff.comp hT
  ext v
  apply ext_inner_right ℝ
  intro w
  simp only [add_apply, ContinuousLinearMap.comp_apply, inner_add_left]
  rw [inner_fderiv_gradient_at hf.contDiffAt, hessian_fieldDerivative hu hT,
    inner_fderiv_gradient_at hd.contDiffAt, OAI.Analysis.PDE.Dirichlet.hessian_directionalDerivative hu,
    ContinuousLinearMap.adjoint_inner_left,
    inner_fderiv_gradient_at hu2.contDiffAt, inner_fderiv_gradient_at hu2.contDiffAt,
    inner_fderiv_gradient_at hl.contDiffAt, second_fderiv_linear_comp _ hT.contDiffAt]
  rw [(hu2.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq (fderiv ℝ T x v) w]

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1321
