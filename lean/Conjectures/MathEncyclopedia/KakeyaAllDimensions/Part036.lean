import Mathlib.Topology.MetricSpace.Thickening
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part027
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part030

noncomputable section WrapFile1073
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem clm_left_inverse_comm (D J : E →L[ℝ] E)
    (hJD : J.comp D = ContinuousLinearMap.id ℝ E) : D.comp J = ContinuousLinearMap.id ℝ E := by
  have hleft : Function.LeftInverse J D := fun v => congrArg (fun T : E →L[ℝ] E => T v) hJD
  have hsurj : Function.Surjective D := LinearMap.surjective_of_injective (f := D.toLinearMap) hleft.injective
  ext v
  obtain ⟨w, rfl⟩ := hsurj v
  change D (J (D w)) = D w
  rw [hleft w]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem inverse_jacobian_of_local_right_inverse {P F : E → E} {y : E}
    (hP : DifferentiableAt ℝ P (F y)) (hF : DifferentiableAt ℝ F y)
    (hinv : (fun z => P (F z)) =ᶠ[𝓝 y] id) :
    (fderiv ℝ F y).comp (fderiv ℝ P (F y)) = ContinuousLinearMap.id ℝ E := by
  apply clm_left_inverse_comm
  have hcomp := (hP.hasFDerivAt.comp y hF.hasFDerivAt).fderiv
  have he := hinv.fderiv_eq (𝕜 := ℝ)
  change fderiv ℝ (P ∘ F) y = fderiv ℝ id y at he
  rw [hcomp] at he
  simpa using he

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem pullbackEllipticOperator_comp (D J A : E →L[ℝ] E) :
    pullbackEllipticOperator D (pullbackEllipticOperator J A) =
      pullbackEllipticOperator (D.comp J) A := by
  ext v
  simp [pullbackEllipticOperator, ContinuousLinearMap.adjoint_comp]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem pullbackEllipticOperator_inverse (D J A : E →L[ℝ] E)
    (hDJ : D.comp J = ContinuousLinearMap.id ℝ E) :
    pullbackEllipticOperator D (pullbackEllipticOperator J A) = A := by
  rw [pullbackEllipticOperator_comp, hDJ]
  simp [pullbackEllipticOperator, ContinuousLinearMap.adjoint_id]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem ellipticTrace_inverse_pullback (A : E → E →L[ℝ] E) {P F : E → E} {u : E → ℝ} {y : E}
    (hP : DifferentiableAt ℝ P (F y)) (hF : ContDiffAt ℝ 2 F y) (hu : ContDiffAt ℝ 2 u (F y))
    (hinv : (fun z => P (F z)) =ᶠ[𝓝 y] id) :
    ellipticTrace (fun z => pullbackEllipticOperator (fderiv ℝ P (F z)) (A (F z)))
      (fun z => u (F z)) y =
    ellipticTrace A u (F y) +
      ellipticTrace (fun z => pullbackEllipticOperator (fderiv ℝ P (F z)) (A (F z)))
        (fun z => fderiv ℝ u (F y) (F z)) y := by
  rw [ellipticTrace_comp _ hu hF]
  rw [pullbackEllipticOperator_inverse _ _ _
    (inverse_jacobian_of_local_right_inverse hP (hF.differentiableAt (by norm_num)) hinv)]
  rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem ellipticTrace_inverse_pullback_bound (A : E → E →L[ℝ] E) {P F : E → E} {u : E → ℝ} {y : E}
    (hP : DifferentiableAt ℝ P (F y)) (hF : ContDiffAt ℝ 2 F y) (hu : ContDiffAt ℝ 2 u (F y))
    (hinv : (fun z => P (F z)) =ᶠ[𝓝 y] id) :
    |ellipticTrace (fun z => pullbackEllipticOperator (fderiv ℝ P (F z)) (A (F z)))
      (fun z => u (F z)) y| ≤
    |ellipticTrace A u (F y)| +
      Module.finrank ℝ E * ‖pullbackEllipticOperator (fderiv ℝ P (F y)) (A (F y))‖ *
        ‖fderiv ℝ u (F y)‖ * ‖iteratedFDeriv ℝ 2 F y‖ := by
  rw [ellipticTrace_inverse_pullback A hP hF hu hinv]
  exact (abs_add_le _ _).trans (add_le_add_right (ellipticTrace_linear_comp_bound _ _ hF) _)

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1073

noncomputable section WrapFile1365
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Filter InnerProductSpace
open scoped Topology

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem boundary_chart_normal_holder
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∀ V : ℝ, 0 ≤ V →
      ∃ C : ℝ, 0 < C ∧
      ∀ (v : EuclideanSpace ℝ ι), ‖v‖ = 1 →
      ∀ (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
        (P F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (u : EuclideanSpace ℝ ι → ℝ),
      (∀ z ∈ closedHalfBall v, ContDiffAt ℝ 2 F z) →
      (∀ z ∈ closedHalfBall v, ContDiffAt ℝ 2 u (F z)) →
      (∀ z ∈ closedHalfBall v, DifferentiableAt ℝ P (F z)) →
      (∀ z ∈ closedHalfBall v, (fun y => P (F y)) =ᶠ[𝓝 z] id) →
      (∀ z ∈ closedHalfBall v, ‖fderiv ℝ u (F z)‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖fderiv ℝ F z‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖iteratedFDeriv ℝ 2 F z‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖pullbackEllipticOperator (fderiv ℝ P (F z)) (A (F z))‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ∀ w,
        lam * ‖w‖ ^ 2 ≤ inner ℝ w (pullbackEllipticOperator (fderiv ℝ P (F z)) (A (F z)) w)) →
      (∀ z ∈ closedHalfBall v, ∀ w,
        inner ℝ w (pullbackEllipticOperator (fderiv ℝ P (F z)) (A (F z)) w) ≤ L * ‖w‖ ^ 2) →
      (∀ z ∈ openHalfBall v, |ellipticTrace A u (F z)| ≤ V) →
      (∀ z, ‖z‖ ≤ 1 → inner ℝ v z = 0 → u (F z) = 0) →
      ∀ z z', ‖z‖ ≤ 1 / 8 → ‖z'‖ ≤ 1 / 8 → inner ℝ v z = 0 → inner ℝ v z' = 0 →
        |fderiv ℝ u (F z) (fderiv ℝ F z v) - fderiv ℝ u (F z') (fderiv ℝ F z' v)| ≤
          C * ‖z - z'‖ ^ α := by
  obtain ⟨α, hα, hα1, hholder⟩ := boundary_normal_holder_local (ι := ι) hlam hL
  refine ⟨α, hα, hα1, ?_⟩
  intro V hV
  let d : ℝ := Fintype.card ι
  have hd : 0 < d := by dsimp [d]; exact_mod_cast Fintype.card_pos
  let K := (V + d * V ^ 3) / (2 * lam * d)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  obtain ⟨C, hC, hholder⟩ := hholder (-(V * V)) (V * V) K (by nlinarith) hK
  refine ⟨C, hC, ?_⟩
  intro v hv A P F u hF hu hP hinv hDu hDF hDDF hB hlo hhi hLu hzero z z' hz hz' hvz hvz'
  let B := fun z => pullbackEllipticOperator (fderiv ℝ P (F z)) (A (F z))
  let W := fun z => u (F z)
  have hW (z) (hz : z ∈ closedHalfBall v) : ContDiffAt ℝ 2 W z := (hu z hz).comp z (hF z hz)
  have hWD (z) (hz : z ∈ closedHalfBall v) : fderiv ℝ W z =
      (fderiv ℝ u (F z)).comp (fderiv ℝ F z) := by
    exact ((hu z hz).differentiableAt (by norm_num)).hasFDerivAt.comp z
      ((hF z hz).differentiableAt (by norm_num)).hasFDerivAt |>.fderiv
  have hWbound (z) (hz : z ∈ closedHalfBall v) : ‖fderiv ℝ W z‖ ≤ V * V := by
    rw [hWD z hz]
    exact ((fderiv ℝ u (F z)).opNorm_comp_le _).trans
      (mul_le_mul (hDu z hz) (hDF z hz) (norm_nonneg _) hV)
  have hWLu (z) (hz : z ∈ openHalfBall v) : |ellipticTrace B W z| ≤ 2 * K * lam * Fintype.card ι := by
    have hzc : z ∈ closedHalfBall v := ⟨hz.1.le, hz.2.le⟩
    have hh := ellipticTrace_inverse_pullback_bound A (hP z hzc) (hF z hzc) (hu z hzc) (hinv z hzc)
    have hp : Module.finrank ℝ (EuclideanSpace ℝ ι) *
        ‖B z‖ * ‖fderiv ℝ u (F z)‖ * ‖iteratedFDeriv ℝ 2 F z‖ ≤ d * V ^ 3 := by
      have hd' : (Module.finrank ℝ (EuclideanSpace ℝ ι) : ℝ) = d := by simp [d]
      rw [hd']
      calc
        d * ‖B z‖ * ‖fderiv ℝ u (F z)‖ * ‖iteratedFDeriv ℝ 2 F z‖ ≤ d * V * V * V := by
          gcongr
          exact hB z hzc
          exact hDu z hzc
          exact hDDF z hzc
        _ = _ := by ring
    have he : 2 * K * lam * (Fintype.card ι : ℝ) = V + d * V ^ 3 := by
      change 2 * ((V + d * V ^ 3) / (2 * lam * d)) * lam * d = _
      field_simp
    rw [he]
    exact hh.trans (add_le_add (hLu z hz) hp)
  have hslope := boundary_slope_of_gradient v hv
    (fun z hz => (hW z hz).differentiableAt (by norm_num)) hWbound hzero
  have hzmem : z ∈ closedHalfBall v := ⟨by linarith, by simp [hvz]⟩
  have hzmem' : z' ∈ closedHalfBall v := ⟨by linarith, by simp [hvz']⟩
  have hh := hholder v hv B W hW hslope hlo hhi hWLu z z' hz hz' hvz hvz'
  rw [hWD z hzmem, hWD z' hzmem'] at hh
  exact hh

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1365

noncomputable section WrapFile1544
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Filter InnerProductSpace
open scoped Topology

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem boundary_chart_first_order_expansion
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∀ V : ℝ, 0 ≤ V →
      ∃ C : ℝ, 0 < C ∧
      ∀ (v : EuclideanSpace ℝ ι), ‖v‖ = 1 →
      ∀ (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
        (P F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (u : EuclideanSpace ℝ ι → ℝ),
      (∀ z ∈ closedHalfBall v, ContDiffAt ℝ 2 F z) →
      (∀ z ∈ closedHalfBall v, ContDiffAt ℝ 2 u (F z)) →
      (∀ z ∈ closedHalfBall v, DifferentiableAt ℝ P (F z)) →
      (∀ z ∈ closedHalfBall v, (fun y => P (F y)) =ᶠ[𝓝 z] id) →
      (∀ z ∈ closedHalfBall v, ‖fderiv ℝ u (F z)‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖fderiv ℝ F z‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖iteratedFDeriv ℝ 2 F z‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖pullbackEllipticOperator (fderiv ℝ P (F z)) (A (F z))‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ∀ w,
        lam * ‖w‖ ^ 2 ≤ inner ℝ w (pullbackEllipticOperator (fderiv ℝ P (F z)) (A (F z)) w)) →
      (∀ z ∈ closedHalfBall v, ∀ w,
        inner ℝ w (pullbackEllipticOperator (fderiv ℝ P (F z)) (A (F z)) w) ≤ L * ‖w‖ ^ 2) →
      (∀ z ∈ openHalfBall v, |ellipticTrace A u (F z)| ≤ V) →
      (∀ z, ‖z‖ ≤ 1 → inner ℝ v z = 0 → u (F z) = 0) →
      ∀ z, ‖z‖ ≤ 1 / 4 → inner ℝ v z = 0 →
      ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ x, ‖x - z‖ ≤ r / 2 → 0 ≤ inner ℝ v x →
        |u (F x) - (fderiv ℝ u (F z) (fderiv ℝ F z v)) * inner ℝ v x| ≤
          C * r ^ α * inner ℝ v x := by
  obtain ⟨α, hα, hα1, hholder⟩ := boundary_centered_expansion_local (ι := ι) hlam hL
  refine ⟨α, hα, hα1, ?_⟩
  intro V hV
  let d : ℝ := Fintype.card ι
  have hd : 0 < d := by dsimp [d]; exact_mod_cast Fintype.card_pos
  let K := (V + d * V ^ 3) / (2 * lam * d)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  obtain ⟨C, hC, hholder⟩ := hholder (-(V * V)) (V * V) K (by nlinarith) hK
  refine ⟨C, hC, ?_⟩
  intro v hv A P F u hF hu hP hinv hDu hDF hDDF hB hlo hhi hLu hzero z hz hvz r hr hr1 x hx hxv
  let B := fun z => pullbackEllipticOperator (fderiv ℝ P (F z)) (A (F z))
  let W := fun z => u (F z)
  have hW (z) (hz : z ∈ closedHalfBall v) : ContDiffAt ℝ 2 W z := (hu z hz).comp z (hF z hz)
  have hWD (z) (hz : z ∈ closedHalfBall v) : fderiv ℝ W z =
      (fderiv ℝ u (F z)).comp (fderiv ℝ F z) := by
    exact ((hu z hz).differentiableAt (by norm_num)).hasFDerivAt.comp z
      ((hF z hz).differentiableAt (by norm_num)).hasFDerivAt |>.fderiv
  have hWbound (z) (hz : z ∈ closedHalfBall v) : ‖fderiv ℝ W z‖ ≤ V * V := by
    rw [hWD z hz]
    exact ((fderiv ℝ u (F z)).opNorm_comp_le _).trans
      (mul_le_mul (hDu z hz) (hDF z hz) (norm_nonneg _) hV)
  have hWLu (z) (hz : z ∈ openHalfBall v) : |ellipticTrace B W z| ≤ 2 * K * lam * Fintype.card ι := by
    have hzc : z ∈ closedHalfBall v := ⟨hz.1.le, hz.2.le⟩
    have hh := ellipticTrace_inverse_pullback_bound A (hP z hzc) (hF z hzc) (hu z hzc) (hinv z hzc)
    have hp : Module.finrank ℝ (EuclideanSpace ℝ ι) *
        ‖B z‖ * ‖fderiv ℝ u (F z)‖ * ‖iteratedFDeriv ℝ 2 F z‖ ≤ d * V ^ 3 := by
      have hd' : (Module.finrank ℝ (EuclideanSpace ℝ ι) : ℝ) = d := by simp [d]
      rw [hd']
      calc
        d * ‖B z‖ * ‖fderiv ℝ u (F z)‖ * ‖iteratedFDeriv ℝ 2 F z‖ ≤ d * V * V * V := by
          gcongr
          exact hB z hzc
          exact hDu z hzc
          exact hDDF z hzc
        _ = _ := by ring
    have he : 2 * K * lam * (Fintype.card ι : ℝ) = V + d * V ^ 3 := by
      change 2 * ((V + d * V ^ 3) / (2 * lam * d)) * lam * d = _
      field_simp
    rw [he]
    exact hh.trans (add_le_add (hLu z hz) hp)
  have hslope := boundary_slope_of_gradient v hv
    (fun z hz => (hW z hz).differentiableAt (by norm_num)) hWbound hzero
  have hzmem : z ∈ closedHalfBall v := ⟨by linarith, by simp [hvz]⟩
  have hh := hholder v hv B W hW hslope hlo hhi hWLu z hz hvz r hr hr1 x hx hxv
  rw [hWD z hzmem] at hh
  exact hh

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1544

noncomputable section WrapFile1322
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set InnerProductSpace
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def chartDrift (A : E → E →L[ℝ] E) (P : E → E) (x : E) : E :=
  ∑ i, fderiv ℝ (fderiv ℝ P) x (A x (stdOrthonormalBasis ℝ E i))
    (stdOrthonormalBasis ℝ E i)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem ellipticTrace_linear_chart (A : E → E →L[ℝ] E) (P : E → E)
    (L : E →L[ℝ] ℝ) (x : E) (hP : ContDiffAt ℝ 2 P x) :
    ellipticTrace A (fun y => L (P y)) x = L (chartDrift A P x) := by
  let b := stdOrthonormalBasis ℝ E
  have hLP : ContDiffAt ℝ 2 (fun y => L (P y)) x := L.contDiff.contDiffAt.comp x hP
  change LinearMap.trace ℝ E ((A x).toLinearMap *
    (fderiv ℝ (gradient (fun y => L (P y))) x).toLinearMap) = _
  rw [LinearMap.trace_mul_comm, LinearMap.trace_eq_sum_inner _ b]
  simp only [chartDrift, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change inner ℝ (b i) (fderiv ℝ (gradient (fun y => L (P y))) x (A x (b i))) = _
  rw [real_inner_comm, inner_fderiv_gradient_at hLP, second_fderiv_linear_comp L hP]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem chartDrift_norm (A : E → E →L[ℝ] E) (P : E → E) (x : E) :
    ‖chartDrift A P x‖ ≤ Module.finrank ℝ E * ‖fderiv ℝ (fderiv ℝ P) x‖ * ‖A x‖ := by
  let b := stdOrthonormalBasis ℝ E
  apply (norm_sum_le _ _).trans
  calc
    (∑ i, ‖fderiv ℝ (fderiv ℝ P) x (A x (b i)) (b i)‖) ≤
        ∑ _i : Fin (Module.finrank ℝ E), ‖fderiv ℝ (fderiv ℝ P) x‖ * ‖A x‖ := by
      apply Finset.sum_le_sum
      intro i _
      have hn : ‖b i‖ = 1 := b.norm_eq_one i
      have hA := (A x).le_opNorm (b i)
      have hD := (fderiv ℝ (fderiv ℝ P) x).le_opNorm (A x (b i))
      have hB := (fderiv ℝ (fderiv ℝ P) x (A x (b i))).le_opNorm (b i)
      rw [hn, mul_one] at hA hB
      exact hB.trans (hD.trans (mul_le_mul_of_nonneg_left hA (norm_nonneg _)))
    _ = Module.finrank ℝ E * ‖fderiv ℝ (fderiv ℝ P) x‖ * ‖A x‖ := by simp; ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def inverseChartDrift (A : E → E →L[ℝ] E) (G P : E → E) (y : E) : E :=
  fderiv ℝ P (G y) (chartDrift
    (fun z => pullbackEllipticOperator (fderiv ℝ P (G z)) (A (G z))) G y)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem ellipticTrace_inverse_chart_with_drift
    (A : E → E →L[ℝ] E) {G P : E → E} {u : E → ℝ} {y : E}
    (hP : DifferentiableAt ℝ P (G y)) (hG : ContDiffAt ℝ 2 G y)
    (hu : ContDiffAt ℝ 2 u (G y))
    (hinv : (fun z => P (G z)) =ᶠ[𝓝 y] id) :
    ellipticTrace (fun z => pullbackEllipticOperator (fderiv ℝ P (G z)) (A (G z)))
      (fun z => u (G z)) y = ellipticTrace A u (G y) +
        fderiv ℝ (fun z => u (G z)) y (inverseChartDrift A G P y) := by
  rw [ellipticTrace_inverse_pullback A hP hG hu hinv,
    ellipticTrace_linear_chart _ _ _ _ hG]
  congr 1
  have hd := (hu.differentiableAt (by norm_num)).hasFDerivAt.comp y
    (hG.differentiableAt (by norm_num)).hasFDerivAt
  have hde : fderiv ℝ (fun z => u (G z)) y =
      (fderiv ℝ u (G y)).comp (fderiv ℝ G y) := hd.fderiv
  rw [hde]
  simp only [ContinuousLinearMap.comp_apply, inverseChartDrift]
  have hJ := inverse_jacobian_of_local_right_inverse hP (hG.differentiableAt (by norm_num)) hinv
  have he := congrArg (fun T : E →L[ℝ] E => T (chartDrift
    (fun z => pullbackEllipticOperator (fderiv ℝ P (G z)) (A (G z))) G y)) hJ
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using
    congrArg (fderiv ℝ u (G y)) he.symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem inverseChartDrift_norm (A : E → E →L[ℝ] E) (G P : E → E) (y : E) :
    ‖inverseChartDrift A G P y‖ ≤
      ‖fderiv ℝ P (G y)‖ * (Module.finrank ℝ E * ‖fderiv ℝ (fderiv ℝ G) y‖ *
        ‖pullbackEllipticOperator (fderiv ℝ P (G y)) (A (G y))‖) := by
  exact ((fderiv ℝ P (G y)).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (chartDrift_norm _ G y) (norm_nonneg _))

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1322

noncomputable section WrapFile1404
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def secondTrace (D : E →L[ℝ] E →L[ℝ] E) (A : E →L[ℝ] E) : E :=
  ∑ i, D (A (stdOrthonormalBasis ℝ E i)) (stdOrthonormalBasis ℝ E i)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem secondTrace_norm (D : E →L[ℝ] E →L[ℝ] E) (A : E →L[ℝ] E) :
    ‖secondTrace D A‖ ≤ Module.finrank ℝ E * ‖D‖ * ‖A‖ := by
  let b := stdOrthonormalBasis ℝ E
  apply (norm_sum_le _ _).trans
  calc
    (∑ i, ‖D (A (b i)) (b i)‖) ≤
        ∑ _i : Fin (Module.finrank ℝ E), ‖D‖ * ‖A‖ := by
      apply Finset.sum_le_sum
      intro i _
      have hn : ‖b i‖ = 1 := b.norm_eq_one i
      have hA := A.le_opNorm (b i)
      have hD := D.le_opNorm (A (b i))
      have hB := (D (A (b i))).le_opNorm (b i)
      rw [hn, mul_one] at hA hB
      exact hB.trans (hD.trans (mul_le_mul_of_nonneg_left hA (norm_nonneg _)))
    _ = Module.finrank ℝ E * ‖D‖ * ‖A‖ := by simp; ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem secondTrace_sub (D H : E →L[ℝ] E →L[ℝ] E) (A B : E →L[ℝ] E) :
    secondTrace D A - secondTrace H B = secondTrace D (A-B) + secondTrace (D-H) B := by
  simp only [secondTrace, sub_apply, map_sub, Finset.sum_sub_distrib]
  abel

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem secondTrace_variation (D H : E →L[ℝ] E →L[ℝ] E) (A B : E →L[ℝ] E) :
    ‖secondTrace D A - secondTrace H B‖ ≤
      Module.finrank ℝ E * ‖D‖ * ‖A-B‖ + Module.finrank ℝ E * ‖D-H‖ * ‖B‖ := by
  rw [secondTrace_sub]
  exact (norm_add_le _ _).trans (add_le_add (secondTrace_norm _ _) (secondTrace_norm _ _))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem composed_secondTrace_variation
    (J K : E →L[ℝ] E) (D H : E →L[ℝ] E →L[ℝ] E) (A B : E →L[ℝ] E) :
    ‖J (secondTrace D A) - K (secondTrace H B)‖ ≤
      ‖J‖ * (Module.finrank ℝ E * ‖D‖ * ‖A-B‖ + Module.finrank ℝ E * ‖D-H‖ * ‖B‖) +
        ‖J-K‖ * (Module.finrank ℝ E * ‖H‖ * ‖B‖) := by
  have hid : J (secondTrace D A) - K (secondTrace H B) =
      J (secondTrace D A - secondTrace H B) + (J-K) (secondTrace H B) := by
    simp only [map_sub, sub_apply]
    abel
  rw [hid]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · exact (J.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (secondTrace_variation D H A B) (norm_nonneg _))
  · exact ((J-K).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (secondTrace_norm H B) (norm_nonneg _))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem secondTrace_holder_bound
    (J : E → E →L[ℝ] E) (D : E → E →L[ℝ] E →L[ℝ] E)
    (A : E → E →L[ℝ] E) {S : Set E} {L N α : ℝ}
    (hL : 0 ≤ L) (_ : 0 ≤ N) (hα1 : α ≤ 1)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ ≤ 1)
    (hJn : ∀ x ∈ S, ‖J x‖ ≤ L) (hDn : ∀ x ∈ S, ‖D x‖ ≤ L)
    (hJh : ∀ x ∈ S, ∀ y ∈ S, ‖J x-J y‖ ≤ L*‖x-y‖)
    (hDh : ∀ x ∈ S, ∀ y ∈ S, ‖D x-D y‖ ≤ L*‖x-y‖)
    (hAn : ∀ x ∈ S, ‖A x‖ ≤ N)
    (hAh : ∀ x ∈ S, ∀ y ∈ S, ‖A x-A y‖ ≤ N*‖x-y‖^α) :
    (∀ x ∈ S, ‖J x (secondTrace (D x) (A x))‖ ≤ Module.finrank ℝ E * L^2 * N) ∧
    (∀ x ∈ S, ∀ y ∈ S,
      ‖J x (secondTrace (D x) (A x)) - J y (secondTrace (D y) (A y))‖ ≤
        3 * Module.finrank ℝ E * L^2 * N * ‖x-y‖^α) := by
  constructor
  · intro x hx
    have hb := ((J x).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (secondTrace_norm (D x) (A x)) (norm_nonneg _))
    calc
      _ ≤ ‖J x‖ * (Module.finrank ℝ E * ‖D x‖ * ‖A x‖) := hb
      _ ≤ L * (Module.finrank ℝ E * L * N) := by gcongr; exacts [hJn x hx, hDn x hx, hAn x hx]
      _ = Module.finrank ℝ E * L^2 * N := by ring
  · intro x hx y hy
    have hd : ‖x-y‖ ≤ ‖x-y‖^α :=
      Real.self_le_rpow_of_le_one (norm_nonneg _) (hdiam x hx y hy) hα1
    have hJxy := (hJh x hx y hy).trans (mul_le_mul_of_nonneg_left hd hL)
    have hDxy := (hDh x hx y hy).trans (mul_le_mul_of_nonneg_left hd hL)
    calc
      _ ≤ ‖J x‖ * (Module.finrank ℝ E * ‖D x‖ * ‖A x-A y‖ +
          Module.finrank ℝ E * ‖D x-D y‖ * ‖A y‖) +
          ‖J x-J y‖ * (Module.finrank ℝ E * ‖D y‖ * ‖A y‖) :=
        composed_secondTrace_variation _ _ _ _ _ _
      _ ≤ L * (Module.finrank ℝ E * L * (N*‖x-y‖^α) +
          Module.finrank ℝ E * (L*‖x-y‖^α) * N) +
          (L*‖x-y‖^α) * (Module.finrank ℝ E * L * N) := by
        gcongr
        all_goals first | exact hJn x hx | exact hDn x hx | exact hDn y hy |
          exact hAn y hy | exact hAh x hx y hy
      _ = 3 * Module.finrank ℝ E * L^2 * N * ‖x-y‖^α := by ring

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1404

noncomputable section WrapFile0585
open Filter Set
open scoped Topology

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

section Normed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem inward_absolute_derivative_bound {u w r : E → ℝ} {x v : E}
    (hu : DifferentiableAt ℝ u x) (hw : DifferentiableAt ℝ w x)
    (hr : DifferentiableAt ℝ r x) (hux : u x = 0) (hwx : w x = 0) (hrx : r x = 0)
    (hcontrol : ∀ᶠ y in 𝓝 x, r y < 0 → |u y| ≤ w y)
    (hinward : fderiv ℝ r x v < 0) : |fderiv ℝ u x v| ≤ fderiv ℝ w x v := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x)
  have hslope (f : E → ℝ) (hf : DifferentiableAt ℝ f x) (hfx : f x = 0) :
      Tendsto (fun t : ℝ ↦ f (x + t • v) / t) (𝓝[>] 0) (𝓝 (fderiv ℝ f x v)) := by
    simpa only [hfx, sub_zero, smul_eq_mul, div_eq_inv_mul] using
      (hf.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero_right
  have hpoint : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝[>] 0) (𝓝 x) := by
    simpa only [zero_smul, add_zero] using hline.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hneg : ∀ᶠ t : ℝ in 𝓝[>] 0, r (x + t • v) / t < 0 :=
    (hslope r hr hrx).eventually (eventually_lt_nhds hinward)
  have hle : ∀ᶠ t : ℝ in 𝓝[>] 0, |u (x + t • v) / t| ≤ w (x + t • v) / t := by
    filter_upwards [hpoint.eventually hcontrol, hneg, self_mem_nhdsWithin] with t hc hn ht
    have htpos : 0 < t := ht
    have hrneg : r (x + t • v) < 0 := by simpa using (div_lt_iff₀ htpos).mp hn
    simpa only [abs_div, abs_of_pos htpos] using
      div_le_div_of_nonneg_right (hc hrneg) htpos.le
  exact le_of_tendsto_of_tendsto (hslope u hu hux).abs (hslope w hw hwx) hle

end Normed

section InnerProduct
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem boundary_derivative_of_quadratic_barrier {u r : E → ℝ} {v : E} {M c : ℝ}
    (hu : DifferentiableAt ℝ u 0) (hr : DifferentiableAt ℝ r 0)
    (hu0 : u 0 = 0) (hr0 : r 0 = 0)
    (hcontrol : ∀ᶠ y in 𝓝 (0 : E), r y < 0 → |u y| ≤ M * ‖y‖ ^ 2 - c * r y)
    (hinward : fderiv ℝ r 0 v < 0) : |fderiv ℝ u 0 v| ≤ -c * fderiv ℝ r 0 v := by
  let w : E → ℝ := fun y ↦ M • ‖y‖ ^ 2 + (-c) • r y
  have hq : DifferentiableAt ℝ (fun y : E ↦ ‖y‖ ^ 2) 0 :=
    ((contDiff_norm_sq ℝ : ContDiff ℝ 1 (fun y : E ↦ ‖y‖ ^ 2)).differentiable (by norm_num)) 0
  have hw := (hq.hasFDerivAt.const_smul M).add (hr.hasFDerivAt.const_smul (-c))
  have hw0 : w 0 = 0 := by simp [w, hr0]
  have hwD : fderiv ℝ w 0 v = -c * fderiv ℝ r 0 v := by
    have heq : fderiv ℝ w 0 = M • fderiv ℝ (fun y : E ↦ ‖y‖ ^ 2) 0 +
        (-c) • fderiv ℝ r 0 := hw.fderiv
    rw [heq, fderiv_norm_sq_apply]
    simp
  have hbound : |fderiv ℝ u 0 v| ≤ fderiv ℝ w 0 v := by
    apply inward_absolute_derivative_bound (w := w) hu hw.differentiableAt hr hu0 hw0 hr0 ?_ hinward
    simpa only [w, smul_eq_mul, neg_mul, ← sub_eq_add_neg] using hcontrol
  simpa only [hwD] using hbound

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem boundary_mixed_hessian_of_affine_barrier {u r : E → ℝ} {e v : E}
    {A : E →L[ℝ] E} {a M c : ℝ}
    (hu : ContDiff ℝ 2 u) (hr : DifferentiableAt ℝ r 0) (hr0 : r 0 = 0)
    (hfactor : fderiv ℝ u 0 = a • fderiv ℝ r 0)
    (he : fderiv ℝ r 0 e = 0) (hAv : fderiv ℝ r 0 (A v) = 0)
    (hinward : fderiv ℝ r 0 v < 0)
    (hcontrol : ∀ᶠ y in 𝓝 (0 : E), r y < 0 →
      |affineDerivative u e A y| ≤ M * ‖y‖ ^ 2 - c * r y) :
    |fderiv ℝ (fderiv ℝ u) 0 v e| ≤ -c * fderiv ℝ r 0 v := by
  have hX : ContDiff ℝ 1 (affineDerivative u e A) :=
    contDiff_affineDerivative hu (by norm_num) e A
  have hX0 : affineDerivative u e A 0 = 0 := by
    simp [affineDerivative, hfactor, he]
  have hDX : fderiv ℝ (affineDerivative u e A) 0 v = fderiv ℝ (fderiv ℝ u) 0 v e := by
    have h := directionalDerivative_affineDerivative hu e A v (0 : E)
    simpa only [directionalDerivative, map_zero, add_zero, hfactor, smul_apply,
      smul_eq_mul, hAv, mul_zero, zero_add] using h
  have hb := boundary_derivative_of_quadratic_barrier
    ((hX.differentiable (by norm_num)) 0) hr hX0 hr0 hcontrol hinward
  simpa only [hDX] using hb

end InnerProduct
end OAI.Analysis.PDE.Dirichlet
end
end WrapFile0585

noncomputable section WrapFile0586
open Set Filter Metric
open scoped Topology ComplexOrder

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def sublevelPatch (r : E → ℝ) (R : ℝ) : Set E :=
  {x | r x ≤ 0} ∩ closedBall 0 R

omit [NormedSpace ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem isCompact_sublevelPatch [ProperSpace E] {r : E → ℝ} (hr : Continuous r) (R : ℝ) :
    IsCompact (sublevelPatch r R) := by
  apply (isCompact_closedBall (0 : E) R).of_isClosed_subset
    ((isClosed_le hr continuous_const).inter isClosed_closedBall)
  exact fun _ h ↦ h.2

omit [NormedSpace ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mem_interior_sublevelPatch {r : E → ℝ} (hr : Continuous r)
    {R : ℝ} {x : E} (hrx : r x < 0) (hx : ‖x‖ < R) :
    x ∈ interior (sublevelPatch r R) := by
  apply mem_interior_iff_mem_nhds.mpr
  have ho : IsOpen ({y | r y < 0} ∩ ball (0 : E) R) :=
    (isOpen_lt hr continuous_const).inter isOpen_ball
  have hm : x ∈ {y | r y < 0} ∩ ball (0 : E) R := ⟨hrx, by simpa using hx⟩
  apply Filter.mem_of_superset (ho.mem_nhds hm)
  intro y hy
  have hry : r y < 0 := hy.1
  exact ⟨hry.le, ball_subset_closedBall hy.2⟩

omit [NormedSpace ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sublevelPatch_boundary_cases {r : E → ℝ} (hr : Continuous r)
    {R : ℝ} {x : E} (hx : x ∈ sublevelPatch r R)
    (hxi : x ∉ interior (sublevelPatch r R)) : r x = 0 ∨ ‖x‖ = R := by
  by_cases h : r x = 0
  · exact Or.inl h
  right
  by_contra hn
  have hnorm : ‖x‖ ≤ R := by simpa using hx.2
  exact hxi (mem_interior_sublevelPatch hr (lt_of_le_of_ne hx.1 h)
    (lt_of_le_of_ne hnorm hn))

omit [NormedSpace ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eventually_in_sublevelPatch {r : E → ℝ} {R : ℝ} (hR : 0 < R) :
    ∀ᶠ y in 𝓝 (0 : E), r y < 0 → y ∈ sublevelPatch r R := by
  filter_upwards [ball_mem_nhds (0 : E) hR] with y hy
  exact fun hry ↦ ⟨hry.le, ball_subset_closedBall hy⟩

omit [NormedSpace ℝ E] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quadratic_barrier_patch_boundary {r f : E → ℝ} {R C D c : ℝ}
    (hr : Continuous r) (hR : 0 < R) (hC : 0 ≤ C) (hD : 0 ≤ D) (hc : 0 ≤ c)
    (hlevel : ∀ x ∈ sublevelPatch r R, r x = 0 → |f x| ≤ C * ‖x‖ ^ 2)
    (hsize : ∀ x ∈ sublevelPatch r R, |f x| ≤ D) :
    ∀ x ∈ sublevelPatch r R, x ∉ interior (sublevelPatch r R) →
      |f x| ≤ (C + D / R ^ 2) * ‖x‖ ^ 2 - c * r x := by
  intro x hx hxi
  have hrad : 0 < R ^ 2 := sq_pos_of_pos hR
  have hDC : 0 ≤ D / R ^ 2 := div_nonneg hD hrad.le
  have hrterm : c * r x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc hx.1
  rcases sublevelPatch_boundary_cases hr hx hxi with hrx | hnorm
  · have h := hlevel x hx hrx
    have hm : C * ‖x‖ ^ 2 ≤ (C + D / R ^ 2) * ‖x‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hDC) (sq_nonneg ‖x‖)
    exact (h.trans hm).trans (by linarith)
  · have h := hsize x hx
    have hcancel : (D / R ^ 2) * R ^ 2 = D := div_mul_cancel₀ _ hrad.ne'
    have hpos : 0 ≤ C * R ^ 2 := mul_nonneg hC hrad.le
    rw [hnorm]
    nlinarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem moore_quadratic_estimate_on_patch {n : ℕ} (hn : 1 ≤ n)
    {A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    {f r : CoordinateSpace n 4 → ℝ} {R C D F r₀ : ℝ}
    (hR : 0 < R) (hC : 0 ≤ C) (hD : 0 ≤ D) (hF : 0 ≤ F) (hr₀ : 0 < r₀)
    (hf : ContDiff ℝ 2 f) (hr : ContDiff ℝ 2 r)
    (hA : ∀ x ∈ interior (sublevelPatch r R), (OAI.OLinearAlgebra.Moore.complexify (A x)).PosDef)
    (hconvex : ∀ x ∈ interior (sublevelPatch r R),
      (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x - r₀ •
        (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)))).PosSemidef)
    (hL : ∀ x ∈ interior (sublevelPatch r R),
      |mooreLinearization A f x| ≤ F * OAI.OLinearAlgebra.Moore.mooreDifferential n (A x) 1)
    (hlevel : ∀ x ∈ sublevelPatch r R, r x = 0 → |f x| ≤ C * ‖x‖ ^ 2)
    (hsize : ∀ x ∈ sublevelPatch r R, |f x| ≤ D) :
    ∀ x ∈ sublevelPatch r R, |f x| ≤ (C + D / R ^ 2) * ‖x‖ ^ 2 -
      ((F + 8 * (C + D / R ^ 2)) / r₀) * r x := by
  have hM : 0 ≤ C + D / R ^ 2 := add_nonneg hC (div_nonneg hD (sq_nonneg _))
  apply moore_linearized_quadratic_barrier hn hF hM hr₀
    (isCompact_sublevelPatch hr.continuous R) hf hr hA hconvex hL
  exact quadratic_barrier_patch_boundary hr.continuous hR hC hD
    (div_nonneg (by positivity) hr₀.le) hlevel hsize

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem boundary_mixed_hessian_on_patch {n : ℕ} (hn : 1 ≤ n)
    {A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    {u r : CoordinateSpace n 4 → ℝ} {e v : CoordinateSpace n 4}
    {B : CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4} {a R C D F r₀ : ℝ}
    (hR : 0 < R) (hC : 0 ≤ C) (hD : 0 ≤ D) (hF : 0 ≤ F) (hr₀ : 0 < r₀)
    (hu : ContDiff ℝ 3 u) (hr : ContDiff ℝ 2 r) (hr0 : r 0 = 0)
    (hfactor : fderiv ℝ u 0 = a • fderiv ℝ r 0)
    (he : fderiv ℝ r 0 e = 0) (hBv : fderiv ℝ r 0 (B v) = 0)
    (hinward : fderiv ℝ r 0 v < 0)
    (hA : ∀ x ∈ interior (sublevelPatch r R), (OAI.OLinearAlgebra.Moore.complexify (A x)).PosDef)
    (hconvex : ∀ x ∈ interior (sublevelPatch r R),
      (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x - r₀ •
        (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)))).PosSemidef)
    (hL : ∀ x ∈ interior (sublevelPatch r R),
      |mooreLinearization A (affineDerivative u e B) x| ≤ F * OAI.OLinearAlgebra.Moore.mooreDifferential n (A x) 1)
    (hlevel : ∀ x ∈ sublevelPatch r R, r x = 0 →
      |affineDerivative u e B x| ≤ C * ‖x‖ ^ 2)
    (hsize : ∀ x ∈ sublevelPatch r R, |affineDerivative u e B x| ≤ D) :
    |fderiv ℝ (fderiv ℝ u) 0 v e| ≤
      -((F + 8 * (C + D / R ^ 2)) / r₀) * fderiv ℝ r 0 v := by
  have hbound := moore_quadratic_estimate_on_patch hn hR hC hD hF hr₀
    (contDiff_affineDerivative hu (by norm_num) e B) hr hA hconvex hL hlevel hsize
  apply boundary_mixed_hessian_of_affine_barrier (hu.of_le (by norm_num))
    ((hr.differentiable (by norm_num)) 0) hr0 hfactor he hBv hinward
  filter_upwards [eventually_in_sublevelPatch (r := r) hR] with y hy
  exact fun hry ↦ hbound y (hy hry)

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile0586

noncomputable section WrapFile0587
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion

section Normed
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem second_fderiv_translation (f : E → F) (a x : E) :
    fderiv ℝ (fderiv ℝ (fun y ↦ f (a + y))) x = fderiv ℝ (fderiv ℝ f) (a + x) := by
  have hD : fderiv ℝ (fun y ↦ f (a + y)) = fun y ↦ fderiv ℝ f (a + y) :=
    funext fun y ↦ fderiv_comp_add_left a
  rw [hD, fderiv_comp_add_left]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem affineDerivative_translation (f : E → ℝ) (a e x : E) (A : E →L[ℝ] E) :
    affineDerivative (fun y ↦ f (a + y)) e A x =
      affineDerivative f (e - A a) A (a + x) := by
  simp only [affineDerivative, fderiv_comp_add_left]
  have heq : e - A a + A (a + x) = e + A x := by rw [map_add]; abel
  rw [heq]

end Normed

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionHessian_translation {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (f : CoordinateSpace n s → ℝ) (a x : CoordinateSpace n s) :
    quaternionHessian e (fun y ↦ f (a + y)) x = quaternionHessian e f (a + x) := by
  have heq : realHessian (fun y ↦ f (a + y)) x = realHessian f (a + x) := by
    apply Matrix.ext
    intro i j
    change fderiv ℝ (fderiv ℝ (fun y ↦ f (a + y))) x (coordinateVector i) (coordinateVector j) = _
    rw [second_fderiv_translation]
    rfl
  exact congrArg (OAI.Analysis.Calculus.Quaternion.hessianMap e) heq

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreLinearization_translation {n : ℕ}
    (A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (f : CoordinateSpace n 4 → ℝ) (a x : CoordinateSpace n 4) :
    mooreLinearization (fun y ↦ A (a + y)) (fun y ↦ f (a + y)) x =
      mooreLinearization A f (a + x) := by
  simp only [mooreLinearization, quaternionHessian_translation]

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile0587

noncomputable section WrapFile0588
open Set Module
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion

variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {e : E ≃L[ℝ] P × V} {b : Basis ι ℝ P}

omit [Fintype ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem LatticePeriodic.comp {W X : Type*} {f : E → W} (hf : LatticePeriodic e b f)
    (g : W → X) : LatticePeriodic e b (fun x ↦ g (f x)) := by
  intro x l
  exact congrArg g (hf x l)

omit [Fintype ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem LatticePeriodic.add {f g : E → ℝ} (hf : LatticePeriodic e b f)
    (hg : LatticePeriodic e b g) : LatticePeriodic e b (fun x ↦ f x + g x) := by
  intro x l
  exact congrArg₂ (· + ·) (hf x l) (hg x l)

omit [Fintype ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem LatticePeriodic.smul {f : E → ℝ} (hf : LatticePeriodic e b f) (c : ℝ) :
    LatticePeriodic e b (fun x ↦ c • f x) := hf.comp (fun y ↦ c • y)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem lattice_translate_eq (e : E ≃L[ℝ] P × V) (x : E) (l : P) :
    e.symm ((e x).1 + l, (e x).2) = e.symm (l, 0) + x := by
  apply e.injective
  simp only [e.apply_symm_apply, map_add]
  exact Prod.ext (add_comm _ _) (zero_add _).symm

omit [Fintype ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem LatticePeriodic.fderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : LatticePeriodic e b f) : LatticePeriodic e b (r_fderiv ℝ f) := by
  intro x l
  let t : E := e.symm ((l : P), 0)
  have htranslate : (fun z ↦ f (t + z)) = f := by
    funext z
    rw [show t + z = e.symm ((e z).1 + (l : P), (e z).2) from
      (lattice_translate_eq e z (l : P)).symm]
    exact hf z l
  rw [lattice_translate_eq]
  change r_fderiv ℝ f (t + x) = r_fderiv ℝ f x
  calc
    _ = r_fderiv ℝ (fun z ↦ f (t + z)) x := (fderiv_comp_add_left t).symm
    _ = _ := by rw [htranslate]

omit [Fintype ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem LatticePeriodic.quaternionHessian {n s : ℕ}
    {e : CoordinateSpace n s ≃L[ℝ] P × V} {b : Basis ι ℝ P}
    {f : CoordinateSpace n s → ℝ} (hf : LatticePeriodic e b f)
    (slots : Fin s → Quaternion ℝ) :
    LatticePeriodic e b (OAI.Analysis.PDE.Dirichlet.quaternionHessian slots f) := by
  intro x l
  have hfd : r_fderiv ℝ (r_fderiv ℝ f) (e.symm ((e x).1 + ↑l, (e x).2)) = r_fderiv ℝ (r_fderiv ℝ f) x :=
    hf.fderiv.fderiv x l
  unfold r_fderiv at hfd
  unfold OAI.Analysis.PDE.Dirichlet.quaternionHessian
  congr 1
  ext i j
  dsimp [OAI.Analysis.PDE.Dirichlet.realHessian]
  rw [hfd]

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile0588

noncomputable section WrapFile1019
open Filter Set Metric
open scoped Topology

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_le_quadratic_of_zero_jet {f : E → F} (hf : ContDiff ℝ 2 f)
    (hf0 : f 0 = 0) (hD0 : fderiv ℝ f 0 = 0) {C R : ℝ}
    (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hbound : ∀ y ∈ closedBall (0 : E) R, ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ C) :
    ∀ y ∈ closedBall (0 : E) R, ‖f y‖ ≤ C * ‖y‖ ^ 2 := by
  have hdf : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hdDf : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have h0 : (0 : E) ∈ closedBall 0 R := by simpa using hR
  have hgrad : ∀ y ∈ closedBall (0 : E) R, ‖fderiv ℝ f y‖ ≤ C * ‖y‖ := by
    intro y hy
    simpa only [hD0, sub_zero] using
      (convex_closedBall (0 : E) R).norm_image_sub_le_of_norm_fderiv_le
        (fun z _ ↦ hdDf z) hbound h0 hy
  intro y hy
  have hyR : ‖y‖ ≤ R := by simpa using hy
  have hgrad' : ∀ z ∈ closedBall (0 : E) ‖y‖, ‖fderiv ℝ f z‖ ≤ C * ‖y‖ := by
    intro z hz
    have hzy : ‖z‖ ≤ ‖y‖ := by simpa using hz
    have hzR : z ∈ closedBall (0 : E) R := by simpa using hzy.trans hyR
    exact (hgrad z hzR).trans (mul_le_mul_of_nonneg_left hzy hC)
  have h0' : (0 : E) ∈ closedBall 0 ‖y‖ := by simp
  have hy' : y ∈ closedBall (0 : E) ‖y‖ := by simp
  have h := (convex_closedBall (0 : E) ‖y‖).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ hdf z) hgrad' h0' hy'
  simpa only [hf0, sub_zero, pow_two, mul_assoc] using h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_quadratic_bound_of_zero_jet {f : E → F} (hf : ContDiff ℝ 2 f)
    (hf0 : f 0 = 0) (hD0 : fderiv ℝ f 0 = 0) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ y ∈ closedBall (0 : E) R, ‖f y‖ ≤ C * ‖y‖ ^ 2 := by
  let C := ‖fderiv ℝ (fderiv ℝ f) 0‖ + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hc : Continuous (fun y ↦ ‖fderiv ℝ (fderiv ℝ f) y‖) :=
    ((hf.fderiv_right (m := 1) (by norm_num)).fderiv_right
      (m := 0) (by norm_num)).continuous.norm
  have hevent : ∀ᶠ y in 𝓝 (0 : E), ‖fderiv ℝ (fderiv ℝ f) y‖ < C :=
    (hc.tendsto 0).eventually (eventually_lt_nhds (by dsimp [C]; linarith))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hevent
  have hR : 0 < ε / 2 := by positivity
  refine ⟨C, ε / 2, hC, hR, norm_le_quadratic_of_zero_jet hf hf0 hD0 hC.le hR.le ?_⟩
  intro y hy
  have hyε : y ∈ ball (0 : E) ε := by
    have hy' : dist y 0 ≤ ε / 2 := hy
    exact lt_of_le_of_lt hy' (by linarith)
  exact (hball hyε).le

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_quadratic_bound_on_level_set {f r : E → ℝ} {a : ℝ}
    (hf : ContDiff ℝ 2 f) (hr : ContDiff ℝ 2 r) (hf0 : f 0 = 0) (hr0 : r 0 = 0)
    (hD : fderiv ℝ f 0 = a • fderiv ℝ r 0) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧
      ∀ y ∈ closedBall (0 : E) R, r y = 0 → |f y| ≤ C * ‖y‖ ^ 2 := by
  let g : E → ℝ := fun y ↦ f y + (-a) • r y
  have hg : ContDiff ℝ 2 g := hf.add (hr.const_smul (-a))
  have hg0 : g 0 = 0 := by simp [g, hf0, hr0]
  have hDg : fderiv ℝ g 0 = 0 := by
    have hd : fderiv ℝ g 0 = fderiv ℝ f 0 + (-a) • fderiv ℝ r 0 :=
      (((hf.differentiable (by norm_num)) 0).hasFDerivAt.add
        (((hr.differentiable (by norm_num)) 0).hasFDerivAt.const_smul (-a))).fderiv
    rw [hd, hD]
    simp
  obtain ⟨C, R, hC, hR, hb⟩ := exists_quadratic_bound_of_zero_jet hg hg0 hDg
  refine ⟨C, R, hC, hR, ?_⟩
  intro y hy hry
  simpa only [g, hry, smul_zero, add_zero, Real.norm_eq_abs] using hb y hy

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1019

noncomputable section WrapFile1020
open Set Filter
open scoped Topology

namespace OAI.Analysis.PDE.Dirichlet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem affineDerivative_quadratic_on_boundary
    {r : E → ℝ} (hr : ContDiff ℝ 3 r) (hr0 : r 0 = 0)
    (hr' : fderiv ℝ r 0 ≠ 0) (e : E) (A : E →L[ℝ] E)
    (he : fderiv ℝ r 0 e = 0)
    (hjet : ∀ w, fderiv ℝ r 0 w = 0 →
      fderiv ℝ r 0 (A w) + fderiv ℝ (fderiv ℝ r) 0 w e = 0) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ x, ‖x‖ ≤ R → r x = 0 →
      |affineDerivative r e A x| ≤ C * ‖x‖ ^ 2 := by
  have hr2 : ContDiff ℝ 2 r := hr.of_le (by norm_num)
  have hX : ContDiff ℝ 2 (affineDerivative r e A) :=
    contDiff_affineDerivative hr (by norm_num) e A
  have hX0 : affineDerivative r e A 0 = 0 := by
    simpa only [affineDerivative, map_zero, add_zero] using he
  have hker : ∀ w, fderiv ℝ r 0 w = 0 →
      fderiv ℝ (affineDerivative r e A) 0 w = 0 := by
    intro w hw
    have hd := directionalDerivative_affineDerivative hr2 e A w 0
    simp only [directionalDerivative, map_zero, add_zero] at hd
    exact hd.trans (hjet w hw)
  obtain ⟨a, ha⟩ := linear_form_factor_of_kernel
    (fderiv ℝ (affineDerivative r e A) 0) (fderiv ℝ r 0) hr' hker
  simpa only [Metric.mem_closedBall, dist_zero_right] using
    exists_quadratic_bound_on_level_set hX hr2 hX0 hr0 ha

end OAI.Analysis.PDE.Dirichlet
end WrapFile1020

noncomputable section WrapFile1021
open scoped Matrix RealInnerProductSpace

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_adapted_quaternionic_field {n : ℕ}
    (g : CoordinateSpace n 4 →L[ℝ] ℝ) (hg : g ≠ 0)
    (H : CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 →L[ℝ] ℝ)
    (e : CoordinateSpace n 4) :
    ∃ (c : ℝ) (ν : CoordinateSpace n 4) (A : Matrix (Fin n) (Fin n) Q),
      0 < c ∧ ‖ν‖ = 1 ∧ g = c • innerSL ℝ ν ∧ Aᴴ = -A ∧
      g (realMatrixAction (realRepresentation A) ν) = 0 ∧
      ∀ w, g w = 0 → g (realMatrixAction (realRepresentation A) w) + H w e = 0 := by
  let G := (InnerProductSpace.toDual ℝ (CoordinateSpace n 4)).symm g
  let c := ‖G‖
  have hc : 0 < c := by
    dsimp [c, G]
    rw [(InnerProductSpace.toDual ℝ (CoordinateSpace n 4)).symm.norm_map]
    exact norm_pos_iff.mpr hg
  let ν : CoordinateSpace n 4 := c⁻¹ • G
  have hν : ‖ν‖ = 1 := by
    change ‖c⁻¹ • G‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc)]
    exact inv_mul_cancel₀ hc.ne'
  have hG (w) : ⟪G, w⟫ = g w := InnerProductSpace.toDual_symm_apply
  have hgval (w) : g w = c * ⟪ν, w⟫ := by
    dsimp [ν]
    rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul, hG]
  have hgform : g = c • innerSL ℝ ν := by
    ext w
    simpa only [smul_apply, innerSL_apply_apply, smul_eq_mul] using hgval w
  let z := (InnerProductSpace.toDual ℝ (CoordinateSpace n 4)).symm (H.flip e)
  have hz (w) : ⟪z, w⟫ = H w e := InnerProductSpace.toDual_symm_apply
  let v : CoordinateSpace n 4 := c⁻¹ • (z - ⟪ν, z⟫ • ν)
  have hv : ⟪ν, v⟫ = 0 := by
    simp [v, inner_sub_right, real_inner_smul_right, hν]
  obtain ⟨A, hA, hAv⟩ := exists_quaternionic_rotation ν v hν hv
  refine ⟨c, ν, A, hc, hν, hgform, hA, ?_, ?_⟩
  · rw [hAv, hgval, hv, mul_zero]
  intro w hw
  have hwν : ⟪ν, w⟫ = 0 := by
    have hw' : c * ⟪ν, w⟫ = 0 := (hgval w).symm.trans hw
    exact (mul_eq_zero.mp hw').resolve_left hc.ne'
  have hvw : ⟪v, w⟫ = c⁻¹ * H w e := by
    simp only [v, real_inner_smul_left, inner_sub_left, hwν, mul_zero, sub_zero, hz]
  rw [hgval, realMatrixAction_skew (realRepresentation_skew hA), hAv, hvw]
  rw [mul_neg, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_adapted_boundary_field {n : ℕ} {r : CoordinateSpace n 4 → ℝ}
    (hr : ContDiff ℝ 3 r) (hr0 : r 0 = 0) (hr' : fderiv ℝ r 0 ≠ 0)
    (e : CoordinateSpace n 4) (he : fderiv ℝ r 0 e = 0) :
    ∃ (c : ℝ) (ν : CoordinateSpace n 4) (A : Matrix (Fin n) (Fin n) Q) (C R : ℝ),
      0 < c ∧ ‖ν‖ = 1 ∧ fderiv ℝ r 0 = c • innerSL ℝ ν ∧ Aᴴ = -A ∧
      fderiv ℝ r 0 (realMatrixAction (realRepresentation A) ν) = 0 ∧
      0 < C ∧ 0 < R ∧ ∀ x, ‖x‖ ≤ R → r x = 0 →
        |affineDerivative r e (realMatrixAction (realRepresentation A)) x| ≤ C * ‖x‖ ^ 2 := by
  obtain ⟨c, ν, A, hc, hν, hg, hA, hAn, hjet⟩ :=
    exists_adapted_quaternionic_field (fderiv ℝ r 0) hr' (fderiv ℝ (fderiv ℝ r) 0) e
  obtain ⟨C, R, hC, hR, hquad⟩ :=
    affineDerivative_quadratic_on_boundary hr hr0 hr' e
      (realMatrixAction (realRepresentation A)) he hjet
  exact ⟨c, ν, A, C, R, hc, hν, hg, hA, hAn, hC, hR, hquad⟩

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1021

noncomputable section WrapFile0589
open Set Filter Module
open scoped Topology Matrix ComplexOrder

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionHessian_gap_posDef_of_barrier {n : ℕ}
    {f g r : CoordinateSpace n 4 → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hr : ContDiff ℝ 2 r)
    {ε : ℝ} (hε : 0 < ε) {x : CoordinateSpace n 4}
    (hrpos : (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hmax : IsLocalMax (fun y ↦ (f y + (-1 : ℝ) • g y) + ε • r y) x) :
    (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g x - quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x)).PosDef := by
  let F : CoordinateSpace n 4 → ℝ := fun y ↦ (f y + (-1 : ℝ) • g y) + ε • r y
  have hF : ContDiff ℝ 2 F := (hf.add (hg.const_smul (-1 : ℝ))).add (hr.const_smul ε)
  have hN := OAI.OLinearAlgebra.Moore.complexify_hessianMap_posSemidef OAI.Analysis.Calculus.Quaternion.fourSlots
    (realHessian_neg_posSemidef_of_localMax hF hmax)
  have hn : OAI.Analysis.Calculus.Quaternion.hessianMap OAI.Analysis.Calculus.Quaternion.fourSlots (-realHessian F x) = -quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots F x := by
    rw [← neg_one_smul ℝ (realHessian F x), OAI.Analysis.Calculus.Quaternion.hessianMap_smul]
    simp only [quaternionHessian, neg_one_smul]
  rw [hn] at hN
  have hHF : quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots F x =
      quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x + (-1 : ℝ) • quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g x +
        ε • quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x := by
    dsimp only [F]
    rw [quaternionHessian_add_smul OAI.Analysis.Calculus.Quaternion.fourSlots (hf.add (hg.const_smul (-1 : ℝ))) hr,
      quaternionHessian_add_smul OAI.Analysis.Calculus.Quaternion.fourSlots hf hg]
  have hgap : quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g x - quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x =
      -quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots F x + ε • quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x := by
    rw [hHF]
    module
  rw [hgap, OAI.OLinearAlgebra.Moore.complexify_add, OAI.OLinearAlgebra.Moore.complexify_real_smul]
  exact Matrix.PosDef.posSemidef_add hN (hrpos.smul hε)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionic_dirichlet_comparison_representatives {n : ℕ} (hn : 1 ≤ n)
    {f g r : CoordinateSpace n 4 → ℝ} {K : Set (CoordinateSpace n 4)}
    (p : CoordinateSpace n 4 → CoordinateSpace n 4)
    (hK : IsCompact K) (hKD : K ⊆ {x | r x ≤ 0})
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hr : ContDiff ℝ 2 r)
    (hrep : ∀ x, r x ≤ 0 → p x ∈ K)
    (hrp : ∀ x, r x ≤ 0 → r (p x) = r x)
    (hfp : ∀ x, r x ≤ 0 → f (p x) = f x)
    (hgp : ∀ x, r x ≤ 0 → g (p x) = g x)
    (hrpos : ∀ x, r x < 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hfpos : ∀ x, r x < 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x)).PosDef)
    (hdet : ∀ x, r x < 0 →
      OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g x) ≤ OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x))
    (hbd : ∀ x, r x = 0 → f x ≤ g x) : ∀ x, r x ≤ 0 → f x ≤ g x := by
  intro x hx
  have heps (ε : ℝ) (hε : 0 < ε) : f x - g x + ε * r x ≤ 0 := by
    let F : CoordinateSpace n 4 → ℝ := fun y ↦ (f y + (-1 : ℝ) • g y) + ε • r y
    have hF : ContDiff ℝ 2 F := (hf.add (hg.const_smul (-1 : ℝ))).add (hr.const_smul ε)
    have hFp : ∀ z, r z ≤ 0 → F (p z) = F z := by
      intro z hz
      simp only [F, hfp z hz, hgp z hz, hrp z hz]
    obtain ⟨y, hy, hmax⟩ := hK.exists_isMaxOn ⟨p x, hrep x hx⟩ hF.continuous.continuousOn
    by_cases hyz : r y = 0
    · have hxy : F (p x) ≤ F y := hmax (hrep x hx)
      rw [hFp x hx] at hxy
      have hby := hbd y hyz
      dsimp only [F, smul_eq_mul] at hxy
      rw [hyz] at hxy
      linarith
    · have hyneg : r y < 0 := lt_of_le_of_ne (hKD hy) hyz
      have hlocal := localMax_of_compact_representatives p hr.continuous hrep hFp hyneg hmax
      have hgap := quaternionHessian_gap_posDef_of_barrier hf hg hr hε (hrpos y hyneg) hlocal
      have hne : quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g y ≠ quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f y := by
        intro heq
        have hd := hgap.diag_pos (i := ((⟨0, by omega⟩ : Fin n), (0 : Fin 2)))
        have hr := (Complex.pos_iff.mp hd).1
        simp [heq, OAI.OLinearAlgebra.Moore.complexify, OAI.OLinearAlgebra.Moore.quaternionMatrix] at hr
      have hlt := OAI.OLinearAlgebra.Moore.mooreDet_lt_of_posSemidef_difference
        (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f y) (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g y)
        (hfpos y hyneg) hgap.posSemidef hne
      exact False.elim (not_lt_of_ge (hdet y hyneg) hlt)
  have ht : Tendsto (fun ε : ℝ ↦ f x - g x + ε * r x)
      (𝓝[>] 0) (𝓝 (f x - g x)) := by
    have hc : Continuous (fun ε : ℝ ↦ f x - g x + ε * r x) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hle : f x - g x ≤ 0 :=
    le_of_tendsto ht (Filter.Eventually.mono self_mem_nhdsWithin (fun ε hε ↦ heps ε hε))
  exact sub_nonpos.mp hle

section Lattice
variable {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionic_dirichlet_comparison_lattice {n : ℕ} (hn : 1 ≤ n)
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C) {f g r : CoordinateSpace n 4 → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hr : ContDiff ℝ 2 r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hrper : LatticePeriodic e b r) (hfper : LatticePeriodic e b f)
    (hgper : LatticePeriodic e b g)
    (hrpos : ∀ x, r x < 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hfpos : ∀ x, r x < 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x)).PosDef)
    (hdet : ∀ x, r x < 0 →
      OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g x) ≤ OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x))
    (hbd : ∀ x, r x = 0 → f x ≤ g x) : ∀ x, r x ≤ 0 → f x ≤ g x := by
  exact quaternionic_dirichlet_comparison_representatives hn (latticeRepresentative e b)
    (isCompact_latticeSublevelCell e b hC hr.continuous) inter_subset_right hf hg hr
    (fun x hx ↦ latticeRepresentative_mem_sublevelCell e b hrper hbounded hx)
    (fun x _ ↦ hrper.representative x) (fun x _ ↦ hfper.representative x)
    (fun x _ ↦ hgper.representative x) hrpos hfpos hdet hbd

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionic_dirichlet_uniqueness_lattice {n : ℕ} (hn : 1 ≤ n)
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C) {f g r : CoordinateSpace n 4 → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hr : ContDiff ℝ 2 r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hrper : LatticePeriodic e b r) (hfper : LatticePeriodic e b f)
    (hgper : LatticePeriodic e b g)
    (hrpos : ∀ x, r x < 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hfpos : ∀ x, r x < 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x)).PosDef)
    (hgpos : ∀ x, r x < 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g x)).PosDef)
    (hdet : ∀ x, r x < 0 →
      OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x) = OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g x))
    (hbd : ∀ x, r x = 0 → f x = g x) : ∀ x, r x ≤ 0 → f x = g x := by
  intro x hx
  apply le_antisymm
  · exact quaternionic_dirichlet_comparison_lattice hn e b hC hf hg hr hbounded
      hrper hfper hgper hrpos hfpos (fun z hz ↦ (hdet z hz).ge)
      (fun z hz ↦ (hbd z hz).le) x hx
  · exact quaternionic_dirichlet_comparison_lattice hn e b hC hg hf hr hbounded
      hrper hgper hfper hrpos hgpos (fun z hz ↦ (hdet z hz).le)
      (fun z hz ↦ (hbd z hz).ge) x hx

end Lattice
end OAI.Analysis.PDE.Dirichlet
end
end WrapFile0589

noncomputable section WrapFile0652
open Set Filter Module
open scoped Topology Matrix ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionHessian_congr_germ {m s : ℕ} (e : Fin s → Quaternion ℝ)
    {f g : CoordinateSpace m s → ℝ} {x : CoordinateSpace m s}
    (hfg : f =ᶠ[𝓝 x] g) : quaternionHessian e f x = quaternionHessian e g x := by
  have hD := (hfg.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)
  change OAI.Analysis.Calculus.Quaternion.hessianMap e
      (fun i j ↦ fderiv ℝ (fderiv ℝ f) x (coordinateVector i) (coordinateVector j)) =
    OAI.Analysis.Calculus.Quaternion.hessianMap e
      (fun i j ↦ fderiv ℝ (fderiv ℝ g) x (coordinateVector i) (coordinateVector j))
  rw [hD]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_contDiff_extension_near_point {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → ℝ} {k : ℕ} {x : E} (hf : ContDiffAt ℝ k f x) :
    ∃ g : E → ℝ, ContDiff ℝ k g ∧ g =ᶠ[𝓝 x] f := by
  obtain ⟨g, hg, heq⟩ := OAI.Analysis.PDE.Elliptic.exists_contDiff_extension_near_compact
    (K := {x}) isCompact_singleton (fun y hy ↦ by
      have hyx : y = x := mem_singleton_iff.mp hy
      simpa only [hyx] using hf)
  exact ⟨g, hg, heq x (mem_singleton x)⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionHessian_gap_posDef_of_barrier_at {n : ℕ}
    {f g r : CoordinateSpace n 4 → ℝ} {x : CoordinateSpace n 4}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (hr : ContDiffAt ℝ 2 r x)
    {ε : ℝ} (hε : 0 < ε)
    (hrpos : (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hmax : IsLocalMax (fun y ↦ (f y + (-1 : ℝ) • g y) + ε • r y) x) :
    (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g x - quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x)).PosDef := by
  obtain ⟨f', hf', hfeq⟩ := exists_contDiff_extension_near_point hf
  obtain ⟨g', hg', hgeq⟩ := exists_contDiff_extension_near_point hg
  obtain ⟨r', hr', hreq⟩ := exists_contDiff_extension_near_point hr
  have heq : (fun y ↦ (f' y + (-1 : ℝ) • g' y) + ε • r' y) =ᶠ[𝓝 x]
      (fun y ↦ (f y + (-1 : ℝ) • g y) + ε • r y) := by
    filter_upwards [hfeq, hgeq, hreq] with y hfy hgy hry
    rw [hfy, hgy, hry]
  have hm : IsLocalMax (fun y ↦ (f' y + (-1 : ℝ) • g' y) + ε • r' y) x := by
    have heqx : (f' x + (-1 : ℝ) • g' x) + ε • r' x =
        (f x + (-1 : ℝ) • g x) + ε • r x := heq.self_of_nhds
    filter_upwards [hmax, heq] with y hy heqy
    rw [heqy, heqx]
    exact hy
  have hR : (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r' x)).PosDef := by
    rwa [quaternionHessian_congr_germ OAI.Analysis.Calculus.Quaternion.fourSlots hreq]
  have hh := quaternionHessian_gap_posDef_of_barrier hf' hg' hr' hε hR hm
  simpa only [quaternionHessian_congr_germ OAI.Analysis.Calculus.Quaternion.fourSlots hgeq,
    quaternionHessian_congr_germ OAI.Analysis.Calculus.Quaternion.fourSlots hfeq] using hh

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile0652

noncomputable section WrapFile0956
open Set Module Metric
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem lattice_holder_of_thickened_cell {E P V F J ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [Fintype ι]
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} {r : E → ℝ}
    (hr : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (g : J → E → F) (hg : ∀ p, LatticePeriodic e b (g p))
    {α C M : ℝ} (hα : 0 ≤ α) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hnorm : ∀ p x, r x ≤ 0 → ‖g p x‖ ≤ M)
    (hholder : ∀ p x, x ∈ cthickening 1 (latticeSublevelCell e b K r) ∩ {z | r z ≤ 0} →
      ∀ y, y ∈ cthickening 1 (latticeSublevelCell e b K r) ∩ {z | r z ≤ 0} →
        ‖g p x - g p y‖ ≤ C * (dist x y) ^ α) :
    ∀ p x, r x ≤ 0 → ∀ y, r y ≤ 0 →
      ‖g p x - g p y‖ ≤ (C + 2 * M) * (dist x y) ^ α := by
  intro p x hx y hy
  by_cases hxy : dist x y ≤ 1
  · let l : Submodule.span ℤ (Set.range b) := -ZSpan.floor b (e x).1
    let t : E := e.symm ((l : P), 0)
    have hrep : t + x = latticeRepresentative e b x := by
      change e.symm ((l : P), 0) + x = _
      rw [← lattice_translate_eq]
      simp only [l, latticeRepresentative, ZSpan.fract_apply, Submodule.coe_neg, sub_eq_add_neg]
    have hcell : t + x ∈ latticeSublevelCell e b K r := by
      rw [hrep]
      exact latticeRepresentative_mem_sublevelCell e b hr hbounded hx
    have hshift (z : E) : g p (t + z) = g p z := by
      simpa only [lattice_translate_eq, t] using hg p z l
    have hrshift (z : E) : r (t + z) = r z := by
      simpa only [lattice_translate_eq, t] using hr z l
    have hball : closedBall (t + x) 1 ⊆ cthickening 1 (latticeSublevelCell e b K r) :=
      (closedBall_subset_cthickening_singleton _ _).trans
        (cthickening_subset_of_subset 1 (singleton_subset_iff.mpr hcell))
    have hx' : t + x ∈ cthickening 1 (latticeSublevelCell e b K r) ∩ {z | r z ≤ 0} :=
      ⟨hball (by simp), by change r (t + x) ≤ 0; rwa [hrshift]⟩
    have hy' : t + y ∈ cthickening 1 (latticeSublevelCell e b K r) ∩ {z | r z ≤ 0} := by
      refine ⟨hball ?_, by change r (t + y) ≤ 0; rwa [hrshift]⟩
      simpa only [mem_closedBall, dist_add_left, dist_comm y x] using hxy
    have hh := hholder p (t + x) hx' (t + y) hy'
    rw [hshift, hshift, dist_add_left] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg dist_nonneg _))
  · have hdist : 1 ≤ (dist x y) ^ α := Real.one_le_rpow (le_of_lt (lt_of_not_ge hxy)) hα
    calc
      ‖g p x - g p y‖ ≤ ‖g p x‖ + ‖g p y‖ := norm_sub_le _ _
      _ ≤ 2 * M := by linarith [hnorm p x hx, hnorm p y hy]
      _ ≤ C + 2 * M := by linarith
      _ ≤ (C + 2 * M) * (dist x y) ^ α := le_mul_of_one_le_right (by positivity) hdist

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile0956

noncomputable section WrapFile1028
open Set Filter Metric
open scoped Topology ComplexOrder

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem translated_patch_interior {n : ℕ} (r : CoordinateSpace n 4 → ℝ)
    (a : CoordinateSpace n 4) {R : ℝ} {y : CoordinateSpace n 4}
    (hy : y ∈ interior (sublevelPatch (fun z ↦ r (a + z)) R)) :
    a + y ∈ interior {z | r z ≤ 0} := by
  have hsub : sublevelPatch (fun z ↦ r (a + z)) R ⊆
      (fun z ↦ a + z) ⁻¹' {z | r z ≤ 0} := fun _ h ↦ h.1
  exact (Homeomorph.addLeft a).isOpenMap.interior_preimage_subset_preimage_interior
    (interior_mono hsub hy)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem boundary_mixed_hessian_centered {n : ℕ} (hn : 1 ≤ n)
    {A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    {u r : CoordinateSpace n 4 → ℝ} {x e v : CoordinateSpace n 4}
    {B : CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4} {a C D F r₀ : ℝ}
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hF : 0 ≤ F) (hr₀ : 0 < r₀)
    (hu : ContDiff ℝ 3 u) (hr : ContDiff ℝ 2 r) (hrx : r x = 0)
    (hfactor : fderiv ℝ u x = a • fderiv ℝ r x)
    (he : fderiv ℝ r x e = 0) (hBv : fderiv ℝ r x (B v) = 0)
    (hinward : fderiv ℝ r x v < 0)
    (hA : ∀ y ∈ interior {z | r z ≤ 0}, (OAI.OLinearAlgebra.Moore.complexify (A y)).PosDef)
    (hconvex : ∀ y ∈ interior {z | r z ≤ 0},
      (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r y - r₀ •
        (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)))).PosSemidef)
    (hL : ∀ y ∈ interior {z | r z ≤ 0}, ‖y - x‖ ≤ 1 →
      |mooreLinearization A (affineDerivative u (e - B x) B) y| ≤ F * OAI.OLinearAlgebra.Moore.mooreDifferential n (A y) 1)
    (hlevel : ∀ y, r y ≤ 0 → ‖y - x‖ ≤ 1 → r y = 0 →
      |affineDerivative u (e - B x) B y| ≤ C * ‖y - x‖ ^ 2)
    (hsize : ∀ y, r y ≤ 0 → ‖y - x‖ ≤ 1 → |affineDerivative u (e - B x) B y| ≤ D) :
    |fderiv ℝ (fderiv ℝ u) x v e| ≤ -((F + 8 * (C + D)) / r₀) * fderiv ℝ r x v := by
  let ut := fun y ↦ u (x + y)
  let rt := fun y ↦ r (x + y)
  let At := fun y ↦ A (x + y)
  have hut : ContDiff ℝ 3 ut := hu.comp (contDiff_const.add contDiff_id)
  have hrt : ContDiff ℝ 2 rt := hr.comp (contDiff_const.add contDiff_id)
  have hrt0 : rt 0 = 0 := by simpa [rt] using hrx
  have hfac : fderiv ℝ ut 0 = a • fderiv ℝ rt 0 := by
    simpa only [ut, rt, fderiv_comp_add_left, add_zero] using hfactor
  have het : fderiv ℝ rt 0 e = 0 := by simpa only [rt, fderiv_comp_add_left, add_zero] using he
  have hBvt : fderiv ℝ rt 0 (B v) = 0 := by simpa only [rt, fderiv_comp_add_left, add_zero] using hBv
  have hint : fderiv ℝ rt 0 v < 0 := by simpa only [rt, fderiv_comp_add_left, add_zero] using hinward
  have hXt : affineDerivative ut e B = fun y ↦ affineDerivative u (e - B x) B (x + y) := by
    funext y
    exact affineDerivative_translation u x e y B
  have h := boundary_mixed_hessian_on_patch hn (A := At) (R := 1) (by norm_num) hC hD hF hr₀
    hut hrt hrt0 hfac het hBvt hint
    (fun y hy ↦ hA (x + y) (translated_patch_interior r x hy))
    (fun y hy ↦ ?_) (fun y hy ↦ ?_) (fun y hy hry ↦ ?_) (fun y hy ↦ ?_)
  · simpa only [ut, rt, second_fderiv_translation, fderiv_comp_add_left, add_zero, one_pow, div_one] using h
  · simpa only [rt, quaternionHessian_translation] using
      hconvex (x + y) (translated_patch_interior r x hy)
  · rw [hXt, mooreLinearization_translation]
    have hy' : ‖(x + y) - x‖ ≤ 1 := by
      simpa only [add_sub_cancel_left, mem_closedBall, dist_zero_right] using (interior_subset hy).2
    exact hL (x + y) (translated_patch_interior r x hy) hy'
  · rw [hXt]
    have hy' : ‖(x + y) - x‖ ≤ 1 := by simpa [add_sub_cancel_left] using hy.2
    simpa only [add_sub_cancel_left] using hlevel (x + y) hy.1 hy' hry
  · rw [hXt]
    have hy' : ‖(x + y) - x‖ ≤ 1 := by simpa [add_sub_cancel_left] using hy.2
    exact hsize (x + y) hy.1 hy'

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1028

noncomputable section WrapFile1029
open Set Filter
open scoped Topology

namespace OAI.Analysis.PDE.Dirichlet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem affineDerivative_abs_bound {u : E → ℝ} (e : E) (A : E →L[ℝ] E)
    {x : E} {G R : ℝ} (hG : 0 ≤ G) (hu : ‖fderiv ℝ u x‖ ≤ G) (hx : ‖x‖ ≤ R) :
    |affineDerivative u e A x| ≤ G * (‖e‖ + ‖A‖ * R) := by
  have hfield : ‖e + A x‖ ≤ ‖e‖ + ‖A‖ * R := by
    calc
      _ ≤ ‖e‖ + ‖A x‖ := norm_add_le _ _
      _ ≤ ‖e‖ + ‖A‖ * ‖x‖ := add_le_add le_rfl (A.le_opNorm x)
      _ ≤ ‖e‖ + ‖A‖ * R := add_le_add le_rfl (mul_le_mul_of_nonneg_left hx (norm_nonneg A))
  calc
    _ = ‖fderiv ℝ u x (e + A x)‖ := by simp only [affineDerivative, Real.norm_eq_abs]
    _ ≤ ‖fderiv ℝ u x‖ * ‖e + A x‖ := (fderiv ℝ u x).le_opNorm _
    _ ≤ G * ‖e + A x‖ := mul_le_mul_of_nonneg_right hu (norm_nonneg _)
    _ ≤ G * (‖e‖ + ‖A‖ * R) := mul_le_mul_of_nonneg_left hfield hG

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem affineDerivative_abs_le_of_barriers {u r : E → ℝ} {K : Set E}
    {x : E} {b B : ℝ} (e : E) (A : E →L[ℝ] E)
    (hu : DifferentiableAt ℝ u x) (hr : DifferentiableAt ℝ r x)
    (hux : u x = 0) (hrx : r x = 0) (hrne : fderiv ℝ r x ≠ 0)
    (hb : 0 ≤ b) (hbB : b ≤ B)
    (hbarriers : ∀ y ∈ K, B * r y ≤ u y ∧ u y ≤ b * r y)
    (hnear : ∀ᶠ y in 𝓝 x, r y < 0 → y ∈ K) :
    |affineDerivative u e A x| ≤ B * |affineDerivative r e A x| := by
  obtain ⟨a, hba, haB, ha⟩ := boundary_gradient_factor_of_barriers
    hu hr hux hrx hrne hb hbB hbarriers hnear
  have hapos : 0 ≤ a := hb.trans hba
  simp only [affineDerivative, ha, smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hapos]
  exact mul_le_mul_of_nonneg_right haB (abs_nonneg _)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem affineDerivative_quadratic_data_of_barriers {u r : E → ℝ} {K : Set E}
    {x : E} {b B C : ℝ} (e : E) (A : E →L[ℝ] E)
    (hu : DifferentiableAt ℝ u x) (hr : DifferentiableAt ℝ r x)
    (hux : u x = 0) (hrx : r x = 0) (hrne : fderiv ℝ r x ≠ 0)
    (hb : 0 ≤ b) (hbB : b ≤ B)
    (hbarriers : ∀ y ∈ K, B * r y ≤ u y ∧ u y ≤ b * r y)
    (hnear : ∀ᶠ y in 𝓝 x, r y < 0 → y ∈ K)
    (hquad : |affineDerivative r e A x| ≤ C * ‖x‖ ^ 2) :
    |affineDerivative u e A x| ≤ (B * C) * ‖x‖ ^ 2 := by
  have h := affineDerivative_abs_le_of_barriers e A hu hr hux hrx hrne hb hbB hbarriers hnear
  have hB : 0 ≤ B := hb.trans hbB
  exact h.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hquad hB)

end OAI.Analysis.PDE.Dirichlet
end WrapFile1029

noncomputable section WrapFile1012
open Filter Set Module
open scoped Topology Matrix ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem moore_strict_maximum_principle_representatives {n : ℕ}
    {A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    {r f : CoordinateSpace n 4 → ℝ} {K : Set (CoordinateSpace n 4)} {M : ℝ}
    (p : CoordinateSpace n 4 → CoordinateSpace n 4)
    (hK : IsCompact K) (hKD : K ⊆ {x | r x ≤ 0}) (hr : Continuous r)
    (hf : ContDiff ℝ 2 f) (hrep : ∀ x, r x ≤ 0 → p x ∈ K)
    (hfp : ∀ x, r x ≤ 0 → f (p x) = f x)
    (hA : ∀ x, r x < 0 → (OAI.OLinearAlgebra.Moore.complexify (A x)).PosDef)
    (hL : ∀ x, r x < 0 → 0 < mooreLinearization A f x)
    (hbd : ∀ x, r x = 0 → f x ≤ M) : ∀ x, r x ≤ 0 → f x ≤ M := by
  intro x hx
  obtain ⟨y, hy, hmax⟩ := hK.exists_isMaxOn ⟨p x, hrep x hx⟩ hf.continuous.continuousOn
  by_cases hyz : r y = 0
  · rw [← hfp x hx]
    exact (hmax (hrep x hx)).trans (hbd y hyz)
  · have hyneg : r y < 0 := lt_of_le_of_ne (hKD hy) hyz
    have hlocal := localMax_of_compact_representatives p hr hrep hfp hyneg hmax
    obtain ⟨C, hAC, hCA⟩ := OAI.OLinearAlgebra.Moore.exists_quaternion_inverse_of_complexify_posDef (A y) (hA y hyneg)
    have hnonpos := mooreLinearization_nonpos_of_localMax C (hA y hyneg) hAC hCA
      (OAI.OLinearAlgebra.Moore.mooreDet_pos_of_complexify_posDef (A y) (hA y hyneg)).le hf hlocal
    exact False.elim (not_lt_of_ge hnonpos (hL y hyneg))

variable {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem moore_maximum_principle_lattice {n : ℕ}
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C)
    {A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    {r f : CoordinateSpace n 4 → ℝ} {M : ℝ}
    (hr : ContDiff ℝ 2 r) (hf : ContDiff ℝ 2 f)
    (hrper : LatticePeriodic e lat r) (hfper : LatticePeriodic e lat f)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hA : ∀ x, r x < 0 → (OAI.OLinearAlgebra.Moore.complexify (A x)).PosDef)
    (hL : ∀ x, r x < 0 → 0 ≤ mooreLinearization A f x)
    (hrL : ∀ x, r x < 0 → 0 < mooreLinearization A r x)
    (hbd : ∀ x, r x = 0 → f x ≤ M) : ∀ x, r x ≤ 0 → f x ≤ M := by
  intro x hx
  have heps (ε : ℝ) (hε : 0 < ε) : f x + ε * r x ≤ M := by
    apply moore_strict_maximum_principle_representatives (A := A)
      (latticeRepresentative e lat)
      (isCompact_latticeSublevelCell e lat hC hr.continuous) inter_subset_right hr.continuous
      (hf.add (hr.const_smul ε))
      (fun z hz ↦ latticeRepresentative_mem_sublevelCell e lat hrper hbounded hz)
      (fun z _ ↦ (hfper.add (hrper.smul ε)).representative z) hA _ _ x hx
    · intro z hz
      rw [mooreLinearization_add_smul A hf hr]
      exact add_pos_of_nonneg_of_pos (hL z hz) (mul_pos hε (hrL z hz))
    · intro z hz
      simpa only [hz, smul_zero, add_zero] using hbd z hz
  have ht : Tendsto (fun ε : ℝ ↦ f x + ε * r x) (𝓝[>] 0) (𝓝 (f x)) := by
    have hc : Continuous (fun ε : ℝ ↦ f x + ε * r x) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  exact le_of_tendsto ht (Filter.Eventually.mono self_mem_nhdsWithin (fun ε hε ↦ heps ε hε))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem moore_linearized_upper_estimate_lattice {n : ℕ}
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C)
    {A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    {r f : CoordinateSpace n 4 → ℝ} {B c : ℝ}
    (hr : ContDiff ℝ 2 r) (hf : ContDiff ℝ 2 f)
    (hrper : LatticePeriodic e lat r) (hfper : LatticePeriodic e lat f)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hA : ∀ x, r x < 0 → (OAI.OLinearAlgebra.Moore.complexify (A x)).PosDef)
    (hL : ∀ x, r x < 0 → 0 ≤ mooreLinearization A f x + c * mooreLinearization A r x)
    (hrL : ∀ x, r x < 0 → 0 < mooreLinearization A r x)
    (hbd : ∀ x, r x = 0 → f x ≤ B) :
    ∀ x, r x ≤ 0 → f x ≤ B - c * r x := by
  have hbound := moore_maximum_principle_lattice e lat hC hr (hf.add (hr.const_smul c))
    hrper (hfper.add (hrper.smul c)) hbounded hA
    (fun x hx ↦ by rw [mooreLinearization_add_smul A hf hr]; exact hL x hx) hrL
    (fun x hx ↦ by simpa only [hx, smul_zero, add_zero] using hbd x hx)
  intro x hx
  have h := hbound x hx
  change f x + c * r x ≤ B at h
  linarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem moore_linearized_barrier_estimate_lattice {n : ℕ}
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C)
    {A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    {r f : CoordinateSpace n 4 → ℝ} {B c : ℝ}
    (hr : ContDiff ℝ 2 r) (hf : ContDiff ℝ 2 f)
    (hrper : LatticePeriodic e lat r) (hfper : LatticePeriodic e lat f)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hA : ∀ x, r x < 0 → (OAI.OLinearAlgebra.Moore.complexify (A x)).PosDef)
    (hL : ∀ x, r x < 0 → |mooreLinearization A f x| ≤ c * mooreLinearization A r x)
    (hrL : ∀ x, r x < 0 → 0 < mooreLinearization A r x)
    (hbd : ∀ x, r x = 0 → |f x| ≤ B) :
    ∀ x, r x ≤ 0 → |f x| ≤ B - c * r x := by
  have hp := moore_linearized_upper_estimate_lattice e lat hC hr hf hrper hfper hbounded hA
    (fun x hx ↦ by have := (abs_le.mp (hL x hx)).1; linarith) hrL
    (fun x hx ↦ (le_abs_self _).trans (hbd x hx))
  have hm := moore_linearized_upper_estimate_lattice e lat hC hr (hf.const_smul (-1 : ℝ))
    hrper (hfper.smul (-1)) hbounded hA
    (fun x hx ↦ by
      rw [mooreLinearization_smul A hf]
      have := (abs_le.mp (hL x hx)).2
      linarith) hrL
    (fun x hx ↦ by simpa using (neg_le_abs _).trans (hbd x hx))
  intro x hx
  have hp' := hp x hx
  have hm' := hm x hx
  change -1 * f x ≤ B - c * r x at hm'
  exact abs_le.mpr ⟨by linarith, hp'⟩

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1012

noncomputable section WrapFile0959
open Set Module
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_lattice_norm_bound {W : Type*} [SeminormedAddCommGroup W]
    (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C) {r : E → ℝ} (hr : Continuous r)
    (hrper : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    {f : E → W} (hf : ContinuousOn f {x | r x ≤ 0}) (hfper : LatticePeriodic e lat f) :
    ∃ M : ℝ, 0 < M ∧ ∀ x, r x ≤ 0 → ‖f x‖ ≤ M := by
  let K := latticeSublevelCell e lat C r
  have hK : IsCompact K := isCompact_latticeSublevelCell e lat hC hr
  have hKD : K ⊆ {x | r x ≤ 0} := inter_subset_right
  obtain ⟨M, hM⟩ := hK.bddAbove_image (hf.mono hKD).norm
  refine ⟨max M 0 + 1, by positivity, ?_⟩
  intro x hx
  have hrep : latticeRepresentative e lat x ∈ K :=
    latticeRepresentative_mem_sublevelCell e lat hrper hbounded hx
  have hm : ‖f (latticeRepresentative e lat x)‖ ≤ M := hM (mem_image_of_mem _ hrep)
  rw [hfper.representative] at hm
  exact hm.trans (by linarith [le_max_left M 0])

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_lattice_positive_lower
    (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C) {r : E → ℝ} (hr : Continuous r)
    (hrper : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C) (hne : {x | r x ≤ 0}.Nonempty)
    {f : E → ℝ} (hf : ContinuousOn f {x | r x ≤ 0}) (hfper : LatticePeriodic e lat f)
    (hpos : ∀ x, r x ≤ 0 → 0 < f x) :
    ∃ m : ℝ, 0 < m ∧ ∀ x, r x ≤ 0 → m ≤ f x := by
  let K := latticeSublevelCell e lat C r
  have hK : IsCompact K := isCompact_latticeSublevelCell e lat hC hr
  have hKD : K ⊆ {x | r x ≤ 0} := inter_subset_right
  have hrep (x) (hx : r x ≤ 0) : latticeRepresentative e lat x ∈ K :=
    latticeRepresentative_mem_sublevelCell e lat hrper hbounded hx
  have hKne : K.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨_, hrep x hx⟩
  obtain ⟨y, hy, hmin⟩ := hK.exists_isMinOn hKne (hf.mono hKD)
  refine ⟨f y, hpos y (hKD hy), ?_⟩
  intro x hx
  have hm : f y ≤ f (latticeRepresentative e lat x) := hmin (hrep x hx)
  rwa [hfper.representative] at hm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_lattice_second_derivative_bound
    (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C) {r f : E → ℝ} (hr : Continuous r)
    (hrper : LatticePeriodic e lat r) (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hf : ContDiff ℝ 2 f) (hfper : LatticePeriodic e lat f) :
    ∃ M : ℝ, 0 < M ∧ ∀ x, r x ≤ 0 → ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ M := by
  apply exists_lattice_norm_bound e lat hC hr hrper hbounded
    _ hfper.fderiv.fderiv
  exact ((hf.fderiv_right (m := 1) (by norm_num)).fderiv_right
    (m := 0) (by norm_num)).continuous.continuousOn

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile0959

noncomputable section WrapFile1013
open Set Module
open scoped Matrix ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

variable {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionic_gradient_estimate_lattice {n : ℕ} (hn : 1 ≤ n)
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C)
    {ψ r F : CoordinateSpace n 4 → ℝ} (hψ : ContDiff ℝ 3 ψ) (hr : ContDiff ℝ 2 r)
    (hF : DifferentiableOn ℝ F {x | r x < 0})
    (hrper : LatticePeriodic e lat r) (hψper : LatticePeriodic e lat ψ)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hA : ∀ x, r x < 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef)
    (heq : ∀ x, r x < 0 → OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) = F x)
    (v : CoordinateSpace n 4) {m M r₀ L B : ℝ} (hm : 0 < m) (hr₀ : 0 < r₀) (hL : 0 ≤ L)
    (hdataBounds : ∀ x, r x < 0 → m ≤ F x ∧ F x ≤ M)
    (hconvex : ∀ x, r x < 0 →
      (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x - r₀ •
        (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)))).PosSemidef)
    (hdata : ∀ x, r x < 0 → |directionalDerivative F v x| ≤ L)
    (hboundary : ∀ x, r x = 0 → |directionalDerivative ψ v x| ≤ B) :
    ∀ x, r x ≤ 0 → |directionalDerivative ψ v x| ≤
      B - (L / (r₀ * (m / (2 * (M ^ 2 + 1))))) * r x := by
  let κ := r₀ * (m / (2 * (M ^ 2 + 1)))
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hcoercive (x) (hx : r x < 0) :
      κ ≤ mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ) r x := by
    apply mooreDifferential_defining_lower hn _ _ (hA x hx) hr₀
    · rw [heq x hx]; exact (hdataBounds x hx).1
    · rw [heq x hx]; exact (hdataBounds x hx).2
    · exact hconvex x hx
  apply moore_linearized_barrier_estimate_lattice e lat hC hr
    (contDiff_directionalDerivative hψ (by norm_num) v) hrper
    (hψper.fderiv.comp (fun D ↦ D v)) hbounded hA
  · intro x hx
    rw [mooreLinearization_directional_eq_on_open hψ
      (isOpen_lt hr.continuous continuous_const) hF heq v hx]
    calc
      |directionalDerivative F v x| ≤ L := hdata x hx
      _ = (L / κ) * κ := (div_mul_cancel₀ L hκ.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (hcoercive x hx) (div_nonneg hL hκ.le)
  · exact fun x hx ↦ hκ.trans_le (hcoercive x hx)
  · exact hboundary

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionic_second_directional_estimate_lattice {n : ℕ} (hn : 1 ≤ n)
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C)
    {ψ r F : CoordinateSpace n 4 → ℝ} (hψ : ContDiff ℝ 4 ψ) (hr : ContDiff ℝ 2 r)
    (hrper : LatticePeriodic e lat r) (hψper : LatticePeriodic e lat ψ)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hA : ∀ x, r x < 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef)
    (heq : ∀ x, r x < 0 → OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) = F x)
    (v : CoordinateSpace n 4) {m M r₀ L B : ℝ}
    (hm : 0 < m) (hM : 0 ≤ M) (hr₀ : 0 < r₀) (hL : 0 ≤ L)
    (hdataBounds : ∀ x, r x < 0 → m ≤ F x ∧ F x ≤ M)
    (hconvex : ∀ x, r x < 0 →
      (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x - r₀ •
        (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)))).PosSemidef)
    (hdata : ∀ x, r x < 0 →
      -L ≤ deriv (deriv (fun t : ℝ ↦ Real.log (F (x + t • v)))) 0)
    (hboundary : ∀ x, r x = 0 →
      directionalDerivative (directionalDerivative ψ v) v x ≤ B) :
    ∀ x, r x ≤ 0 → directionalDerivative (directionalDerivative ψ v) v x ≤
      B - ((L * M) / (r₀ * (m / (2 * (M ^ 2 + 1))))) * r x := by
  let κ := r₀ * (m / (2 * (M ^ 2 + 1)))
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hcoercive (x) (hx : r x < 0) :
      κ ≤ mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ) r x := by
    apply mooreDifferential_defining_lower hn _ _ (hA x hx) hr₀
    · rw [heq x hx]; exact (hdataBounds x hx).1
    · rw [heq x hx]; exact (hdataBounds x hx).2
    · exact hconvex x hx
  have hv3 : ContDiff ℝ 3 (directionalDerivative ψ v) :=
    contDiff_directionalDerivative hψ (by norm_num) v
  have hvper : LatticePeriodic e lat (directionalDerivative ψ v) :=
    hψper.fderiv.comp (fun D ↦ D v)
  apply moore_linearized_upper_estimate_lattice e lat hC hr
    (contDiff_directionalDerivative hv3 (by norm_num) v) hrper
    (hvper.fderiv.comp (fun D ↦ D v)) hbounded hA
  · intro x hx
    have hFx : 0 ≤ F x := (hm.trans_le (hdataBounds x hx).1).le
    have hprod := mul_le_mul_of_nonneg_left (hdata x hx) hFx
    have hLM := mul_le_mul_of_nonneg_left (hdataBounds x hx).2 hL
    have hsecond := mooreLinearization_second_directional_ge hψ
      (isOpen_lt hr.continuous continuous_const) hA heq v hx
    have hc := mul_le_mul_of_nonneg_left (hcoercive x hx)
      (div_nonneg (mul_nonneg hL hM) hκ.le)
    rw [div_mul_cancel₀ _ hκ.ne'] at hc
    change 0 ≤ _ + ((L * M) / κ) * _
    nlinarith
  · exact fun x hx ↦ hκ.trans_le (hcoercive x hx)
  · exact hboundary

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1013

noncomputable section WrapFile0850
open Set Module
open scoped Matrix ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

variable {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem uniform_dirichlet_solution_barriers_lattice {n : ℕ} (hn : 1 ≤ n)
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C) {B₀ r : CoordinateSpace n 4 → ℝ}
    (hne : {x | r x ≤ 0}.Nonempty)
    (hB₀ : ContDiff ℝ 2 B₀) (hr : ContDiff ℝ 2 r)
    (F : CoordinateSpace n 4 → ℝ) (hF : Continuous F)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hBper : LatticePeriodic e lat B₀) (hrper : LatticePeriodic e lat r)
    (hFper : LatticePeriodic e lat F)
    (hA : ∀ x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀ x)).PosSemidef)
    (hR : ∀ x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hzero : ∀ x, r x ≤ 0 → OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀ x) = 0)
    (hFpos : ∀ x, r x ≤ 0 → 0 < F x) :
    ∃ b B : ℝ, 0 < b ∧ b ≤ B ∧ ∀ u : CoordinateSpace n 4 → ℝ, ContDiff ℝ 2 u →
      LatticePeriodic e lat u →
      (∀ x, r x < 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x)).PosDef) →
      (∀ x, r x < 0 → OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x) = F x) →
      (∀ x, r x = 0 → u x = 0) →
      ∀ x, r x ≤ 0 → B * r x ≤ u x ∧ u x ≤ b * r x := by
  let K := latticeSublevelCell e lat C r
  have hK : IsCompact K := isCompact_latticeSublevelCell e lat hC hr.continuous
  have hKD : K ⊆ {x | r x ≤ 0} := inter_subset_right
  have hrep (x) (hx : r x ≤ 0) : latticeRepresentative e lat x ∈ K :=
    latticeRepresentative_mem_sublevelCell e lat hrper hbounded hx
  have hKne : K.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨_, hrep x hx⟩
  obtain ⟨b, B, hb, hbB, hbounds⟩ := exists_uniform_moore_barriers hn hK hKne
    (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀) (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r) F
    (continuous_quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots hB₀) (continuous_quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots hr)
    hF (fun x hx ↦ hA x (hKD hx)) (fun x hx ↦ hR x (hKD hx))
    (fun x hx ↦ hzero x (hKD hx)) (fun x hx ↦ hFpos x (hKD hx))
  have hboundsD (x) (hx : r x ≤ 0) := hbounds _ (hrep x hx)
  simp only [(hBper.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots).representative,
    (hrper.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots).representative, hFper.representative] at hboundsD
  refine ⟨b, B, hb, hbB, ?_⟩
  intro u hu huper husol heq hubd
  have hB : 0 < B := hb.trans_le hbB
  have hlower : ∀ x, r x ≤ 0 → B₀ x + B • r x ≤ B₀ x + u x := by
    apply quaternionic_dirichlet_comparison_lattice hn e lat hC
      (hB₀.add (hr.const_smul B)) (hB₀.add hu) hr hbounded hrper
      (hBper.add (hrper.smul B)) (hBper.add huper) (fun x hx ↦ hR x hx.le)
    · intro x hx
      rw [quaternionHessian_add_smul OAI.Analysis.Calculus.Quaternion.fourSlots hB₀ hr]
      exact moore_barrier_matrix_posDef _ _ (hA x hx.le) (hR x hx.le) hB
    · intro x hx
      rw [heq x hx, quaternionHessian_add_smul OAI.Analysis.Calculus.Quaternion.fourSlots hB₀ hr]
      exact (hboundsD x hx.le).2.le
    · intro x hx
      simp [hx, hubd x hx]
  have hupper : ∀ x, r x ≤ 0 → B₀ x + u x ≤ B₀ x + b • r x := by
    apply quaternionic_dirichlet_comparison_lattice hn e lat hC
      (hB₀.add hu) (hB₀.add (hr.const_smul b)) hr hbounded hrper
      (hBper.add huper) (hBper.add (hrper.smul b)) (fun x hx ↦ hR x hx.le) husol
    · intro x hx
      rw [heq x hx, quaternionHessian_add_smul OAI.Analysis.Calculus.Quaternion.fourSlots hB₀ hr]
      exact (hboundsD x hx.le).1.le
    · intro x hx
      simp [hx, hubd x hx]
  intro x hx
  constructor
  · simpa only [smul_eq_mul, add_le_add_iff_left] using hlower x hx
  · simpa only [smul_eq_mul, add_le_add_iff_left] using hupper x hx

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile0850

noncomputable section WrapFile1039
open Set Module
open scoped Matrix ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

variable {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem uniform_solution_barriers_bounded_density_lattice {n : ℕ} (hn : 1 ≤ n)
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C) {B₀ r : CoordinateSpace n 4 → ℝ}
    (hne : {x | r x ≤ 0}.Nonempty)
    (hB₀ : ContDiff ℝ 2 B₀) (hr : ContDiff ℝ 2 r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hBper : LatticePeriodic e lat B₀) (hrper : LatticePeriodic e lat r)
    (hA : ∀ x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀ x)).PosSemidef)
    (hR : ∀ x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hzero : ∀ x, r x ≤ 0 → OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀ x) = 0)
    {m U : ℝ} (hm : 0 < m) :
    ∃ b B : ℝ, 0 < b ∧ b ≤ B ∧ ∀ F : CoordinateSpace n 4 → ℝ,
      (∀ x, r x ≤ 0 → m ≤ F x) → (∀ x, r x ≤ 0 → F x ≤ U) →
      ∀ u : CoordinateSpace n 4 → ℝ, ContDiff ℝ 2 u →
      LatticePeriodic e lat u →
      (∀ x, r x < 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x)).PosDef) →
      (∀ x, r x < 0 → OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x) = F x) →
      (∀ x, r x = 0 → u x = 0) →
      ∀ x, r x ≤ 0 → B * r x ≤ u x ∧ u x ≤ b * r x := by
  let K := latticeSublevelCell e lat C r
  have hK : IsCompact K := isCompact_latticeSublevelCell e lat hC hr.continuous
  have hKD : K ⊆ {x | r x ≤ 0} := inter_subset_right
  have hrep (x) (hx : r x ≤ 0) : latticeRepresentative e lat x ∈ K :=
    latticeRepresentative_mem_sublevelCell e lat hrper hbounded hx
  have hKne : K.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨_, hrep x hx⟩
  let A := quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀
  let R := quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r
  have hAc : Continuous A := continuous_quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots hB₀
  have hRc : Continuous R := continuous_quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots hr
  obtain ⟨B, hB1, hlarge⟩ := exists_uniform_large_moore_barrier hn hK hKne
    A R (fun _ ↦ U) (fun x hx ↦ hA x (hKD hx)) (fun x hx ↦ hR x (hKD hx))
    ((OAI.OLinearAlgebra.Moore.continuous_mooreDet n).comp hRc).continuousOn continuousOn_const
  obtain ⟨b, hb, hb1, hsmall⟩ := exists_uniform_small_moore_barrier hK hKne
    A R (fun _ ↦ m) (fun x hx ↦ hzero x (hKD hx)) continuousOn_const (fun _ _ ↦ hm)
    (continuous_mooreAffineDifferential A R hAc hRc).continuousOn
  have hbB : b ≤ B := hb1.trans hB1
  have hboundsD (x) (hx : r x ≤ 0) :
      OAI.OLinearAlgebra.Moore.mooreDet n (A x + b • R x) < m ∧ U < OAI.OLinearAlgebra.Moore.mooreDet n (A x + B • R x) := by
    have hsmall' := hsmall _ (hrep x hx)
    have hlarge' := hlarge _ (hrep x hx)
    dsimp only [A, R] at hsmall' hlarge' ⊢
    simpa only [(hBper.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots).representative,
      (hrper.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots).representative] using And.intro hsmall' hlarge'
  refine ⟨b, B, hb, hbB, ?_⟩
  intro F hmin hmax u hu huper husol heq hubd
  have hB : 0 < B := hb.trans_le hbB
  have hlower : ∀ x, r x ≤ 0 → B₀ x + B • r x ≤ B₀ x + u x := by
    apply quaternionic_dirichlet_comparison_lattice hn e lat hC
      (hB₀.add (hr.const_smul B)) (hB₀.add hu) hr hbounded hrper
      (hBper.add (hrper.smul B)) (hBper.add huper) (fun x hx ↦ hR x hx.le)
    · intro x hx
      rw [quaternionHessian_add_smul OAI.Analysis.Calculus.Quaternion.fourSlots hB₀ hr]
      exact moore_barrier_matrix_posDef _ _ (hA x hx.le) (hR x hx.le) hB
    · intro x hx
      rw [heq x hx, quaternionHessian_add_smul OAI.Analysis.Calculus.Quaternion.fourSlots hB₀ hr]
      exact (hmax x hx.le).trans (hboundsD x hx.le).2.le
    · intro x hx
      simp [hx, hubd x hx]
  have hupper : ∀ x, r x ≤ 0 → B₀ x + u x ≤ B₀ x + b • r x := by
    apply quaternionic_dirichlet_comparison_lattice hn e lat hC
      (hB₀.add hu) (hB₀.add (hr.const_smul b)) hr hbounded hrper
      (hBper.add huper) (hBper.add (hrper.smul b)) (fun x hx ↦ hR x hx.le) husol
    · intro x hx
      rw [heq x hx, quaternionHessian_add_smul OAI.Analysis.Calculus.Quaternion.fourSlots hB₀ hr]
      exact (hboundsD x hx.le).1.le.trans (hmin x hx.le)
    · intro x hx
      simp [hx, hubd x hx]
  intro x hx
  constructor
  · simpa only [smul_eq_mul, add_le_add_iff_left] using hlower x hx
  · simpa only [smul_eq_mul, add_le_add_iff_left] using hupper x hx

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1039

noncomputable section WrapFile1608
open Set Metric Module
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder

variable {E P V F ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]

omit [NormedSpace ℝ F] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem lattice_norm_le_of_thickened_cell
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} {r : E → ℝ}
    (hr : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (g : E → F) (hg : LatticePeriodic e b g) {M : ℝ}
    (hn : ∀ x, x ∈ cthickening 1 (latticeSublevelCell e b K r) ∩ {x | r x ≤ 0} →
      ‖g x‖ ≤ M) : ∀ x, r x ≤ 0 → ‖g x‖ ≤ M := by
  intro x hx
  let y := latticeRepresentative e b x
  have hy : y ∈ latticeSublevelCell e b K r :=
    latticeRepresentative_mem_sublevelCell e b hr hbounded hx
  have hb : closedBall y 1 ⊆ cthickening 1 (latticeSublevelCell e b K r) :=
    (closedBall_subset_cthickening_singleton _ _).trans
      (cthickening_subset_of_subset 1 (singleton_subset_iff.mpr hy))
  have hys : y ∈ cthickening 1 (latticeSublevelCell e b K r) ∩ {x | r x ≤ 0} :=
    ⟨hb (by simp), hy.2⟩
  have h := hn y hys
  simpa only [y, hg.representative] using h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem lattice_holder_norm_le_of_thickened_cell
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} {r : E → ℝ}
    (hr : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    {α M : ℝ} (hα : 0 ≤ α) (hM : 0 ≤ M)
    (g : E → F) (hg : LatticePeriodic e b g)
    (v : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} F α)
    (hv : ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value v x = g x)
    (hn : ∀ x, x ∈ cthickening 1 (latticeSublevelCell e b K r) ∩ {x | r x ≤ 0} →
      ‖g x‖ ≤ M)
    (hh : ∀ x, x ∈ cthickening 1 (latticeSublevelCell e b K r) ∩ {x | r x ≤ 0} →
      ∀ y, y ∈ cthickening 1 (latticeSublevelCell e b K r) ∩ {x | r x ≤ 0} →
        ‖g x-g y‖ ≤ M * dist x y ^ α) :
    ‖v‖ ≤ 3 * M := by
  have hglobal := lattice_norm_le_of_thickened_cell e b hr hbounded g hg hn
  have hholder := lattice_holder_of_thickened_cell e b hr hbounded
    (fun _ : Unit => g) (fun _ => hg) hα hM hM
    (fun _ => hglobal) (fun _ => hh)
  apply OAI.Analysis.Normed.Function.Holder.HolderMap.norm_le_of_bounds hα (by positivity) v
  · intro x
    rw [hv]
    exact (hglobal x x.property).trans (by linarith)
  · intro x y
    rw [hv, hv]
    change ‖g (x : E)-g (y : E)‖ ≤ 3 * M * dist (x : E) (y : E) ^ α
    have h := hholder () x x.property y y.property
    convert h using 1 ; ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem lattice_holder_norm_absorption [ProperSpace E]
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (ρ : ↥(cthickening 1 (latticeSublevelCell e b K r) ∩ {x | r x ≤ 0}) → ℝ)
    (hρ : ∀ x, 0 < ρ x)
    {α : ℝ} (hα : 0 < α) {I : Type*}
    (g : I → E → F) (hg : ∀ i, LatticePeriodic e b (g i))
    (v : I → OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} F α)
    (hv : ∀ i x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (v i) x = g i x)
    (N : I → ℝ) (hN : ∀ i, 0 ≤ N i)
    (hlocal : ∀ ε > 0, ∃ D > 0, ∀ i
      (x y : ↥(cthickening 1 (latticeSublevelCell e b K r) ∩ {x | r x ≤ 0})),
      dist y x ≤ ρ x → ‖g i y‖ ≤ ε * ‖v i‖ + D * N i ∧
      ∀ z : ↥(cthickening 1 (latticeSublevelCell e b K r) ∩ {x | r x ≤ 0}),
        dist z x ≤ ρ x → ‖g i y-g i z‖ ≤
          (ε * ‖v i‖ + D * N i) * dist y z ^ α) :
    ∃ C > 0, ∀ i, ‖v i‖ ≤ C * N i := by
  let S := cthickening 1 (latticeSublevelCell e b K r) ∩ {x | r x ≤ 0}
  have hS : IsCompact S :=
    (isCompact_latticeSublevelCell e b hK hr).cthickening.inter_right
      (isClosed_le hr continuous_const)
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  obtain ⟨A, hA, hcover⟩ := OAI.Analysis.PDE.Schauder.compact_fixed_cover_holder_constant (E := F) ρ hρ hα
  obtain ⟨D, hD, hloc⟩ := hlocal (1 / (6*A)) (by positivity)
  refine ⟨6*A*D, by positivity, ?_⟩
  intro i
  have hNi := hN i
  let M := (1 / (6*A)) * ‖v i‖ + D * N i
  have hM : 0 ≤ M := by dsimp [M]; positivity
  obtain ⟨hn, hh⟩ := hcover (fun x : S => g i x) M hM (hloc i)
  have hbound := lattice_holder_norm_le_of_thickened_cell e b hrp hbounded hα.le
    (mul_nonneg hA.le hM) (g i) (hg i) (v i) (hv i)
    (fun x hx => hn ⟨x, hx⟩) (fun x hx y hy => hh ⟨x, hx⟩ ⟨y, hy⟩)
  have heq : 3 * (A * M) = ‖v i‖ / 2 + 3*A*D*N i := by
    dsimp [M]
    field_simp
    ; ring
  rw [heq] at hbound
  nlinarith only [hbound]

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1608
