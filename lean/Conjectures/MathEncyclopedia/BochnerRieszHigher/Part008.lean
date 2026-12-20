import Mathlib
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Tactic
import Mathlib.Topology.Algebra.InfiniteSum.Real

noncomputable section WrapFile1476
noncomputable section
open Set Metric
namespace OAI.Analysis.PDE.Schauder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem abs_linear_height_sub_le (ℓ : E →L[ℝ] ℝ) (hℓ : ‖ℓ‖ ≤ 1) (x y : E) :
    |ℓ x - ℓ y| ≤ ‖x - y‖ := by
  rw [← map_sub, ← Real.norm_eq_abs]
  exact (ℓ.le_opNorm (x - y)).trans (by nlinarith [norm_nonneg (x - y)])

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem holder_of_boundary_jet_and_derivative
    (ℓ : E →L[ℝ] ℝ) (hℓ : ‖ℓ‖ ≤ 1) (f b : E → F)
    {α A B C : ℝ} (hα : 0 < α) (hαone : α < 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (herr : ∀ x, ‖f x - b x‖ ≤ A * |ℓ x| ^ α)
    (htrace : ∀ x y, ‖b x - b y‖ ≤ B * ‖x - y‖ ^ α)
    (hdiff : ∀ x, ℓ x ≠ 0 → DifferentiableAt ℝ f x)
    (hder : ∀ x, ℓ x ≠ 0 → ‖fderiv ℝ f x‖ ≤ C * |ℓ x| ^ (α - 1))
    (x y : E) :
    ‖f x - f y‖ ≤ (C + A * ((2 : ℝ) ^ α + (3 : ℝ) ^ α) + B) * ‖x - y‖ ^ α := by
  by_cases hxy : x = y
  · subst y
    simp only [sub_self, norm_zero, Real.zero_rpow hα.ne', mul_zero, le_refl]
  let d := ‖x - y‖
  have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hdα : 0 ≤ d ^ α := Real.rpow_nonneg hd.le _
  have hscale : 0 ≤ A * ((2 : ℝ) ^ α + (3 : ℝ) ^ α) + B := add_nonneg (mul_nonneg hA (add_nonneg (Real.rpow_nonneg (by norm_num) _)
      (Real.rpow_nonneg (by norm_num) _))) hB
  by_cases hnear : 2 * d < |ℓ x|
  · have hheight (z : E) (hz : z ∈ closedBall x d) : d < |ℓ z| := by
      have hz' : ‖x - z‖ ≤ d := by simpa only [mem_closedBall, dist_eq_norm, norm_sub_rev] using hz
      have hl := abs_linear_height_sub_le ℓ hℓ x z
      have ht : |ℓ x| ≤ |ℓ x - ℓ z| + |ℓ z| := by
        simpa only [sub_add_cancel] using abs_add_le (ℓ x - ℓ z) (ℓ z)
      linarith
    have hne (z : E) (hz : z ∈ closedBall x d) : ℓ z ≠ 0 :=
      abs_pos.mp (hd.trans (hheight z hz))
    have hbnd (z : E) (hz : z ∈ closedBall x d) :
        ‖fderiv ℝ f z‖ ≤ C * d ^ (α - 1) := by
      apply (hder z (hne z hz)).trans
      apply mul_le_mul_of_nonneg_left _ hC
      exact Real.rpow_le_rpow_of_nonpos hd (hheight z hz).le (by linarith)
    have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz ↦ hdiff z (hne z hz)) hbnd (convex_closedBall x d)
      (mem_closedBall_self hd.le) (show y ∈ closedBall x d by simp [d, dist_eq_norm, norm_sub_rev])
    have hpow : d ^ (α - 1) * d = d ^ α := by
      rw [Real.rpow_sub_one hd.ne', div_mul_cancel₀ _ hd.ne']
    have hsmall : ‖f x - f y‖ ≤ C * d ^ α := by
      rw [norm_sub_rev (f y), norm_sub_rev y] at hmv
      change ‖f x - f y‖ ≤ C * d ^ (α - 1) * d at hmv
      simpa only [mul_assoc, hpow] using hmv
    exact hsmall.trans (mul_le_mul_of_nonneg_right (by linarith) hdα)
  · have hheightx : |ℓ x| ≤ 2 * d := le_of_not_gt hnear
    have hheighty : |ℓ y| ≤ 3 * d := by
      have hl := abs_linear_height_sub_le ℓ hℓ y x
      rw [norm_sub_rev y] at hl
      have ht : |ℓ y| ≤ |ℓ y - ℓ x| + |ℓ x| := by
        simpa only [sub_add_cancel] using abs_add_le (ℓ y - ℓ x) (ℓ x)
      linarith
    have hxpow := Real.rpow_le_rpow (abs_nonneg (ℓ x)) hheightx hα.le
    have hypow := Real.rpow_le_rpow (abs_nonneg (ℓ y)) hheighty hα.le
    rw [Real.mul_rpow (by norm_num) hd.le] at hxpow hypow
    have ht : ‖f x - f y‖ ≤ ‖f x - b x‖ + ‖b x - b y‖ + ‖f y - b y‖ := by
      calc
        _ ≤ ‖f x - b x‖ + ‖b x - f y‖ := by
          simpa only [dist_eq_norm] using dist_triangle (f x) (b x) (f y)
        _ ≤ _ := by
          have h := dist_triangle (b x) (b y) (f y)
          simp only [dist_eq_norm] at h
          rw [norm_sub_rev (b y)] at h
          linarith
    have hx := herr x
    have hy := herr y
    have hb := htrace x y
    have ha := mul_le_mul_of_nonneg_left hxpow hA
    have ha' := mul_le_mul_of_nonneg_left hypow hA
    change ‖f x - f y‖ ≤ (C + A * ((2 : ℝ) ^ α + (3 : ℝ) ^ α) + B) * d ^ α
    change ‖b x - b y‖ ≤ B * d ^ α at hb
    nlinarith [mul_nonneg hC hdα]

end OAI.Analysis.PDE.Schauder
end
end WrapFile1476

noncomputable section WrapFile1261
open Set MeasureTheory Matrix
noncomputable section
namespace OAI.Analysis.Normed.Function.Sobolev

variable {d : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def normalScale (k : Fin d) (a : ℝ) : (Fin d→ℝ)→L[ℝ] (Fin d→ℝ) :=
  ContinuousLinearMap.pi (fun i ↦ (if i=k then a else 1) • ContinuousLinearMap.proj i)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem normalScale_apply (k : Fin d) (a : ℝ) (x : Fin d→ℝ) (i : Fin d) :
    normalScale k a x i=(if i=k then a else 1)*x i := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem normalScale_apply_same (k : Fin d) (a : ℝ) (x : Fin d→ℝ) :
    normalScale k a x k=a*x k := by simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem normalScale_apply_ne (k : Fin d) (a : ℝ) (x : Fin d→ℝ) {i : Fin d} (hi : i≠k) :
    normalScale k a x i=x i := by simp [hi]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem normalScale_one (k : Fin d) (x : Fin d→ℝ) : normalScale k 1 x=x := by
  ext i
  simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem normalScale_comp (k : Fin d) (a b : ℝ) (x : Fin d→ℝ) :
    normalScale k a (normalScale k b x)=normalScale k (a*b) x := by
  ext i
  by_cases hi : i=k <;> simp [hi,mul_assoc]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def normalScaleEquiv (k : Fin d) (a : ℝ) (ha : a≠0) : (Fin d→ℝ)≃L[ℝ] (Fin d→ℝ) where
  toLinearEquiv :=
    { toFun := normalScale k a
      invFun := normalScale k a⁻¹
      map_add' := (normalScale k a).map_add
      map_smul' := (normalScale k a).map_smul
      left_inv := fun x ↦ by rw [normalScale_comp,inv_mul_cancel₀ ha,normalScale_one]
      right_inv := fun x ↦ by rw [normalScale_comp,mul_inv_cancel₀ ha,normalScale_one] }
  continuous_toFun := (normalScale k a).continuous
  continuous_invFun := (normalScale k a⁻¹).continuous

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem normalScale_matrix (k : Fin d) (a : ℝ) :
    (normalScale k a : (Fin d→ℝ)→(Fin d→ℝ))=
      Matrix.toLin' (Matrix.diagonal (fun i : Fin d ↦ if i=k then a else 1)) := by
  funext x
  ext i
  simp [Matrix.toLin'_apply,Matrix.mulVec,dotProduct,Matrix.diagonal_apply,ite_mul]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem normalScale_matrix_det (k : Fin d) (a : ℝ) :
    Matrix.det (Matrix.diagonal (fun i : Fin d ↦ if i=k then a else 1))=a := by
  simp [Matrix.det_diagonal]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem map_volume_normalScale (k : Fin d) {a : ℝ} (ha : a≠0) :
    Measure.map (normalScale k a) volume=ENNReal.ofReal |a⁻¹| • volume := by
  rw [normalScale_matrix]
  have hdet := normalScale_matrix_det k a
  rw [Real.map_matrix_volume_pi_eq_smul_volume_pi (by rw [hdet]; exact ha),hdet]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem normalScale_single (k i : Fin d) (a : ℝ) :
    normalScale k a (Pi.single i 1)=(if i=k then a else 1) • Pi.single i 1 := by
  ext j
  by_cases hj : j=i
  · subst j
    simp
  · simp [hj]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem normalScale_on_boundary (k : Fin d) (a : ℝ) {x : Fin d→ℝ} (hx : x k=0) :
    normalScale k a x=x := by
  ext i
  by_cases hi : i=k <;> simp [hi,hx]

end OAI.Analysis.Normed.Function.Sobolev
end
end WrapFile1261

noncomputable section WrapFile1262
open Set MeasureTheory Filter
noncomputable section
namespace OAI.Analysis.Normed.Function.Sobolev

variable {d : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem normalScale_quasiMeasurePreserving (k : Fin d) {a : ℝ} (ha : a≠0) :
    MeasureTheory.QuasiMeasurePreserving (normalScale k a) volume volume := by
  refine ⟨(normalScale k a).continuous.aemeasurable,?_⟩
  rw [map_volume_normalScale k ha]
  intro s hs
  simp [hs]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem memLp_normalScale (k : Fin d) {a : ℝ} (ha : a≠0)
    {p : ENNReal} {f : (Fin d→ℝ)→ℝ} (hf : MemLp f p volume) :
    MemLp (fun x ↦ f (normalScale k a x)) p volume := by
  have hm : MemLp f p (Measure.map (normalScale k a) volume) := by
    rw [map_volume_normalScale k ha]
    exact hf.smul_measure ENNReal.ofReal_ne_top
  exact hm.comp_of_map (normalScale k a).continuous.measurable.aemeasurable

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integrable_normalScale (k : Fin d) {a : ℝ} (ha : a≠0)
    {f : (Fin d→ℝ)→ℝ} (hf : Integrable f) :
    Integrable (fun x ↦ f (normalScale k a x)) := by
  exact (memLp_one_iff_integrable).mp (memLp_normalScale k ha (memLp_one_iff_integrable.mpr hf))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_normalScale (k : Fin d) {a : ℝ} (ha : a≠0) (f : (Fin d→ℝ)→ℝ) :
    (∫x,f (normalScale k a x))=|a⁻¹| *(∫x,f x) := by
  let e := (normalScaleEquiv k a ha).toHomeomorph.toMeasurableEquiv
  have he := integral_map_equiv (μ := volume) e f
  change (∫x,f x ∂Measure.map (normalScale k a) volume)=∫x,f (normalScale k a x) at he
  rw [map_volume_normalScale k ha,integral_smul_measure,ENNReal.toReal_ofReal (abs_nonneg _)] at he
  exact he.symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem setIntegral_normalScale_negative
    (k : Fin d) {a : ℝ} (ha : a<0) (f φ : (Fin d→ℝ)→ℝ) :
    (∫x in {x|x k<0},f (normalScale k a x)*φ x)=
      |a⁻¹| *(∫y in {y|0<y k},f y*φ (normalScale k a⁻¹ y)) := by
  have hneg : MeasurableSet {x : Fin d→ℝ|x k<0} := measurableSet_lt (measurable_pi_apply k) measurable_const
  have hpos : MeasurableSet {x : Fin d→ℝ|0<x k} := measurableSet_lt measurable_const (measurable_pi_apply k)
  let F : (Fin d→ℝ)→ℝ := {y : Fin d→ℝ|0<y k}.indicator (fun y ↦ f y*φ (normalScale k a⁻¹ y))
  have hF x : F (normalScale k a x)=
      {y : Fin d→ℝ|y k<0}.indicator (fun y ↦ f (normalScale k a y)*φ y) x := by
    have hiff : 0<normalScale k a x k ↔ x k<0 := by
      rw [normalScale_apply_same]
      constructor
      · intro h
        by_contra hn
        exact (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg ha.le (le_of_not_gt hn))) h
      · exact fun hx ↦ mul_pos_of_neg_of_neg ha hx
    by_cases hx : x k<0
    · simp only [F,indicator,Set.mem_ofPred_eq,hx,hiff.mpr hx,ite_true,
        normalScale_comp,inv_mul_cancel₀ ha.ne,normalScale_one]
    · have hn : ¬0<normalScale k a x k := fun h ↦ hx (hiff.mp h)
      simp only [F,indicator,Set.mem_ofPred_eq,hn,hx,ite_false]
  have h := integral_normalScale k ha.ne F
  simp_rw [hF] at h
  rw [integral_indicator hneg] at h
  simpa only [F,integral_indicator hpos] using h

end OAI.Analysis.Normed.Function.Sobolev
end
end WrapFile1262

noncomputable section WrapFile0031
namespace OAI.Analysis.Fourier.SquareFunction

open MeasureTheory intervalIntegral

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem beta_integral {a : ℝ} (ha : -1 < a) :
    (∫ u : ℝ in (0 : ℝ)..1, u * (1 - u) ^ a) =
      1 / ((a + 1) * (a + 2)) := by
  have hs : (∫ u : ℝ in (0 : ℝ)..1, u * (1 - u) ^ a) =
      ∫ u : ℝ in (0 : ℝ)..1, (1 - u) * u ^ a := by
    simpa only [sub_zero, sub_self, sub_sub_cancel] using
      (integral_comp_sub_left (fun u : ℝ => u * (1 - u) ^ a) 1
        (a := (0 : ℝ)) (b := 1)).symm
  rw [hs]
  have he : (∫ u : ℝ in (0 : ℝ)..1, (1 - u) * u ^ a) =
      ∫ u : ℝ in (0 : ℝ)..1, (u ^ a - u ^ (a + 1)) := by
    apply integral_congr_Ioo_of_le zero_le_one
    intro u hu
    dsimp
    rw [Real.rpow_add_one (ne_of_gt hu.1)]
    ring
  rw [he, integral_sub (intervalIntegrable_rpow' ha)
    (intervalIntegrable_rpow' (by linarith : -1 < a + 1)),
    integral_rpow (Or.inl ha),
    integral_rpow (Or.inl (by linarith : -1 < a + 1))]
  have h1 : a + 1 ≠ 0 := by linarith
  have h2 : a + 1 + 1 ≠ 0 := by linarith
  simp only [Real.one_rpow, Real.zero_rpow h1, Real.zero_rpow h2, sub_zero]
  have h3 : a + 2 ≠ 0 := by linarith
  field_simp [h1, h2, h3]
  ; ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem square_function_constant {α : ℝ} (hα : 1 / 2 < α) :
    2 * α ^ 2 * (∫ u : ℝ in (0 : ℝ)..1, u * (1 - u) ^ (2 * α - 2)) =
      α / (2 * α - 1) := by
  rw [beta_integral (by linarith : -1 < 2 * α - 2)]
  have h1 : 2 * α - 1 ≠ 0 := by linarith
  have h2 : 2 * α - 2 + 1 ≠ 0 := by linarith
  have h3 : 2 * α - 2 + 2 ≠ 0 := by linarith
  rw [mul_one_div]
  apply (div_eq_div_iff (mul_ne_zero h2 h3) h1).2
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem threshold_identity (n p : ℝ) :
    1 / 2 + max (n * (1 / 2 - 1 / p) - 1 / 2) 0 =
      max (1 / 2) (n * (1 / 2 - 1 / p)) := by
  rw [add_max, max_comm]
  congr 1 <;> ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem shell_decay_positive_iff (n p α : ℝ) :
    0 < α - 1 / 2 - max (n * (1 / 2 - 1 / p) - 1 / 2) 0 ↔
      max (1 / 2) (n * (1 / 2 - 1 / p)) < α := by
  rw [← threshold_identity]
  constructor <;> intro h <;> linarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem summable_shell_weights {d : ℝ} (hd : 0 < d) (A : ℝ) :
    Summable (fun j : ℕ => (2 : ℝ) ^ (-(j : ℝ) * d) * (1 + (j : ℝ)) ^ A) := by
  obtain ⟨k, hk⟩ := exists_nat_gt A
  let r : ℝ := 2 ^ (-d)
  have hrpos : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr : ‖r‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos hrpos]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hbase : Summable (fun j : ℕ => (j : ℝ) ^ k * r ^ j) :=
    summable_pow_mul_geometric_of_norm_lt_one k (r := r) hr
  have hsum : Summable (fun j : ℕ => ((j + 1 : ℕ) : ℝ) ^ k * r ^ (j + 1)) :=
    (summable_nat_add_iff (f := fun j : ℕ => (j : ℝ) ^ k * r ^ j) 1).2 hbase
  have hmajor : Summable (fun j : ℕ => (1 + (j : ℝ)) ^ k * r ^ j) := by
    convert hsum.mul_right r⁻¹ using 1
    ext j
    simp only [Nat.cast_add, Nat.cast_one, pow_succ]
    field_simp
    ; ring
  apply Summable.of_nonneg_of_le (fun j => by positivity) _ hmajor
  intro j
  have he : (2 : ℝ) ^ (-(j : ℝ) * d) = r ^ j := by
    rw [show -(j : ℝ) * d = (-d) * (j : ℝ) by ring]
    exact Real.rpow_mul_natCast (by norm_num) (-d) j
  rw [he, mul_comm]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (le_of_lt hrpos) j)
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le
    (by have := Nat.cast_nonneg (α := ℝ) j; linarith) hk.le

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem summable_stein_shell_weights {n p α : ℝ}
    (hα : max (1 / 2) (n * (1 / 2 - 1 / p)) < α) (A : ℝ) :
    Summable (fun j : ℕ =>
      (2 : ℝ) ^ (-(j : ℝ) *
        (α - 1 / 2 - max (n * (1 / 2 - 1 / p) - 1 / 2) 0)) *
        (1 + (j : ℝ)) ^ A) :=
  summable_shell_weights ((shell_decay_positive_iff n p α).2 hα) A

end OAI.Analysis.Fourier.SquareFunction
end WrapFile0031

noncomputable section WrapFile0032
namespace OAI.Analysis.Fourier.SquareFunction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem radius_derivative {ρ r : ℝ} (hρ : 0 ≤ ρ) (hr : ρ < r) (α : ℝ) :
    r * deriv (fun s : ℝ => (1 - ρ ^ 2 / s ^ 2) ^ α) r =
      2 * α * (ρ ^ 2 / r ^ 2) * (1 - ρ ^ 2 / r ^ 2) ^ (α - 1) := by
  have hrpos : 0 < r := lt_of_le_of_lt hρ hr
  have hr0 : r ≠ 0 := ne_of_gt hrpos
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr0
  have hbase : 0 < 1 - ρ ^ 2 / r ^ 2 := by
    have : ρ ^ 2 / r ^ 2 < 1 :=
      (div_lt_one (sq_pos_of_pos hrpos)).2 (by nlinarith)
    linarith
  have hpow : HasDerivAt (fun s : ℝ => s ^ 2) (2 * r) r := by
    simpa using hasDerivAt_pow 2 r
  have hquot := (hasDerivAt_const r (ρ ^ 2)).div hpow hr2
  have hdiff := (hasDerivAt_const r (1 : ℝ)).sub hquot
  have hder := hdiff.rpow_const (p := α) (Or.inl (ne_of_gt hbase))
  simp only [Pi.sub_apply, Pi.div_apply] at hder
  rw [hder.deriv]
  field_simp
  ; ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem shell_factorization {ρ r : ℝ} (hρ : 0 ≤ ρ) (hr : ρ < r) (α : ℝ) :
    2 * α * (ρ ^ 2 / r ^ 2) * (1 - ρ ^ 2 / r ^ 2) ^ (α - 1) =
      2 * α * ρ ^ 2 * r ^ (-2 * α) * (r + ρ) ^ (α - 1) *
        (r - ρ) ^ (α - 1) := by
  have hrpos : 0 < r := lt_of_le_of_lt hρ hr
  have hr0 : r ≠ 0 := ne_of_gt hrpos
  have hplus : 0 < r + ρ := by linarith
  have hminus : 0 < r - ρ := by linarith
  have hratio : 1 - ρ ^ 2 / r ^ 2 = (r + ρ) * (r - ρ) / r ^ 2 := by
    field_simp
    ; ring
  rw [hratio, Real.div_rpow (mul_nonneg hplus.le hminus.le) (sq_nonneg r),
    Real.mul_rpow hplus.le hminus.le,
    ← Real.rpow_natCast_mul hrpos.le]
  have hpower : r ^ 2 * r ^ ((2 : ℝ) * (α - 1)) = r ^ (2 * α) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hrpos]
    congr 1
    ring
  rw [show -2 * α = -(2 * α) by ring, Real.rpow_neg hrpos.le]
  rw [← hpower]
  simp only [Nat.cast_ofNat, mul_inv_rev]
  ring

end OAI.Analysis.Fourier.SquareFunction
end WrapFile0032

noncomputable section WrapFile0033
namespace OAI.Analysis.Fourier.SquareFunction

open Set MeasureTheory
open scoped ENNReal

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
lemma radius_substitution_image {ρ : ℝ} (hρ : 0 < ρ) :
    (fun r : ℝ => ρ ^ 2 / r ^ 2) '' Ioi ρ = Ioo 0 1 := by
  ext u
  constructor
  · rintro ⟨r, hr, rfl⟩
    change ρ < r at hr
    have hrpos : 0 < r := hρ.trans hr
    refine ⟨div_pos (sq_pos_of_pos hρ) (sq_pos_of_pos hrpos), ?_⟩
    apply (div_lt_one (sq_pos_of_pos hrpos)).2
    nlinarith
  · intro hu
    have hs : 0 < Real.sqrt u := Real.sqrt_pos.2 hu.1
    have hs1 : Real.sqrt u < 1 := by
      nlinarith [Real.sq_sqrt hu.1.le, hu.2]
    refine ⟨ρ / Real.sqrt u, ?_, ?_⟩
    · apply (lt_div_iff₀ hs).2
      nlinarith
    · dsimp
      rw [div_pow]
      field_simp
      nlinarith [Real.sq_sqrt hu.1.le]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
lemma radius_substitution_injective {ρ : ℝ} (hρ : 0 < ρ) :
    InjOn (fun r : ℝ => ρ ^ 2 / r ^ 2) (Ioi ρ) := by
  intro r hr s hs heq
  have hrpos : 0 < r := hρ.trans hr
  have hspos : 0 < s := hρ.trans hs
  have hsq : r ^ 2 = s ^ 2 := by
    have hcross := (div_eq_div_iff (ne_of_gt (sq_pos_of_pos hrpos))
      (ne_of_gt (sq_pos_of_pos hspos))).1 heq
    nlinarith [sq_pos_of_pos hρ]
  nlinarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
lemma hasDerivAt_radius_substitution {ρ r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun s : ℝ => ρ ^ 2 / s ^ 2) (-2 * ρ ^ 2 / r ^ 3) r := by
  convert (hasDerivAt_const r (ρ ^ 2)).div (hasDerivAt_pow 2 r)
    (pow_ne_zero 2 hr) using 1
  field_simp
  ; ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem radius_integral {ρ α : ℝ} (hρ : 0 < ρ) (hα : 1 / 2 < α) :
    (∫ r in Ioi ρ,
      (2 * α * (ρ ^ 2 / r ^ 2) * (1 - ρ ^ 2 / r ^ 2) ^ (α - 1)) ^ 2 / r) =
      α / (2 * α - 1) := by
  let g : ℝ → ℝ := fun u => 2 * α ^ 2 * (u * (1 - u) ^ (2 * α - 2))
  have hchange := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun r (hr : r ∈ Ioi ρ) =>
      (hasDerivAt_radius_substitution (ne_of_gt (hρ.trans hr))).hasDerivWithinAt)
    (radius_substitution_injective hρ) g
  rw [radius_substitution_image hρ] at hchange
  have hscalar : (∫ u in Ioo 0 1, g u) = α / (2 * α - 1) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    dsimp [g]
    rw [intervalIntegral.integral_const_mul]
    exact square_function_constant hα
  rw [← hscalar, hchange]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  change ρ < r at hr
  have hrpos : 0 < r := hρ.trans hr
  have hr0 : r ≠ 0 := ne_of_gt hrpos
  have hb : 0 < 1 - ρ ^ 2 / r ^ 2 := by
    have : ρ ^ 2 / r ^ 2 < 1 :=
      (div_lt_one (sq_pos_of_pos hrpos)).2 (by nlinarith)
    linarith
  have hp : ((1 - ρ ^ 2 / r ^ 2) ^ (α - 1)) ^ (2 : ℕ) =
      (1 - ρ ^ 2 / r ^ 2) ^ (2 * α - 2) := by
    rw [← Real.rpow_mul_natCast hb.le]
    congr 1
    ring
  have hneg : -2 * ρ ^ 2 / r ^ 3 < 0 := div_neg_of_neg_of_pos
    (by nlinarith [sq_pos_of_pos hρ]) (pow_pos hrpos 3)
  simp only [g, smul_eq_mul, abs_of_neg hneg]
  rw [mul_pow, hp]
  field_simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def radiusMultiplier (α ρ r : ℝ) : ℝ :=
  if ρ < r then 2 * α * (ρ ^ 2 / r ^ 2) * (1 - ρ ^ 2 / r ^ 2) ^ (α - 1)
  else 0

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem measurable_radiusMultiplier (α : ℝ) :
    Measurable (fun x : ℝ × ℝ => radiusMultiplier α x.1 x.2) := by
  unfold radiusMultiplier
  apply Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
  · fun_prop
  · exact measurable_const

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem radius_lintegral {ρ α : ℝ} (hρ : 0 < ρ) (hα : 1 / 2 < α) :
    (∫⁻ r in Ioi 0, ENNReal.ofReal ((radiusMultiplier α ρ r) ^ 2 / r)) =
      ENNReal.ofReal (α / (2 * α - 1)) := by
  let f : ℝ → ℝ := fun r =>
    (2 * α * (ρ ^ 2 / r ^ 2) * (1 - ρ ^ 2 / r ^ 2) ^ (α - 1)) ^ 2 / r
  have hi : IntegrableOn f (Ioi ρ) := by
    apply Integrable.of_integral_ne_zero
    rw [show (∫ r in Ioi ρ, f r) = α / (2 * α - 1) from radius_integral hρ hα]
    exact ne_of_gt (div_pos (by linarith) (by linarith))
  have hn : 0 ≤ᵐ[volume.restrict (Ioi ρ)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact div_nonneg (sq_nonneg _) (le_of_lt (hρ.trans hr))
  have he : (fun r => ENNReal.ofReal ((radiusMultiplier α ρ r) ^ 2 / r)) =
      (Ioi ρ).indicator (fun r => ENNReal.ofReal (f r)) := by
    ext r
    by_cases hr : ρ < r
    · simp [radiusMultiplier, hr, f]
    · simp [radiusMultiplier, hr]
  rw [he, lintegral_indicator measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_left.mpr (Ioi_subset_Ioi hρ.le)]
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn, radius_integral hρ hα]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem spectral_energy_identity {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] {α : ℝ} (hα : 1 / 2 < α)
    (R : X → ℝ) (hR : Measurable R) (hpos : ∀ᵐ x ∂μ, 0 < R x)
    (F : X → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ r in Ioi 0, ∫⁻ x,
      ENNReal.ofReal ((radiusMultiplier α (R x) r) ^ 2 / r) * F x ∂μ) =
      ENNReal.ofReal (α / (2 * α - 1)) * ∫⁻ x, F x ∂μ := by
  have hm : Measurable (fun z : ℝ × X => radiusMultiplier α (R z.2) z.1) :=
    (measurable_radiusMultiplier α).comp ((hR.comp measurable_snd).prodMk measurable_fst)
  have he : Measurable (fun z : ℝ × X =>
      ENNReal.ofReal ((radiusMultiplier α (R z.2) z.1) ^ 2 / z.1)) := by
    fun_prop
  have hmeas : Measurable (fun z : ℝ × X =>
      ENNReal.ofReal ((radiusMultiplier α (R z.2) z.1) ^ 2 / z.1) * F z.2) :=
    he.mul (hF.comp measurable_snd)
  rw [lintegral_lintegral_swap hmeas.aemeasurable]
  calc
    _ = ∫⁻ x, ENNReal.ofReal (α / (2 * α - 1)) * F x ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hpos] with x hx
      have hmx : Measurable (fun r : ℝ => radiusMultiplier α (R x) r) :=
        (measurable_radiusMultiplier α).comp (measurable_const.prodMk measurable_id)
      rw [lintegral_mul_const (F x) (by fun_prop), radius_lintegral hx hα]
    _ = _ := lintegral_const_mul _ hF

end OAI.Analysis.Fourier.SquareFunction
end WrapFile0033

noncomputable section WrapFile1055
open Polynomial
open scoped BigOperators
noncomputable section
namespace OAI.Analysis.Normed.Function.Sobolev

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def reflectionNode {N : ℕ} (j : Fin N) : ℝ := -((j.val : ℝ)+1)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def reflectionCoefficient (N : ℕ) (j : Fin N) : ℝ :=
  (Lagrange.basis Finset.univ reflectionNode j).eval 1

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem reflectionNode_negative {N : ℕ} (j : Fin N) : reflectionNode j<0 := by
  dsimp [reflectionNode]
  linarith [Nat.cast_nonneg (α:=ℝ) j.val]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem reflectionNode_injective (N : ℕ) : Function.Injective (@reflectionNode N) := by
  intro i j hij
  apply Fin.ext
  dsimp [reflectionNode] at hij
  have hc : (i.val:ℝ)=j.val := by linarith
  exact_mod_cast hc

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem reflectionCoefficient_moment {N r : ℕ} (hr : r<N) :
    ∑ j : Fin N, reflectionCoefficient N j * reflectionNode j ^ r = 1 := by
  have hinj : Set.InjOn (@reflectionNode N) (Finset.univ : Finset (Fin N)) :=
    (reflectionNode_injective N).injOn
  have hdeg : ((X : ℝ[X])^r).degree < (Finset.univ : Finset (Fin N)).card := by
    rw [Polynomial.degree_X_pow]
    simpa using hr
  have he := congrArg (Polynomial.eval (1:ℝ)) (Lagrange.eq_interpolate hinj hdeg)
  simp only [Polynomial.eval_pow,Polynomial.eval_X,one_pow,Lagrange.interpolate_apply,
    Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C] at he
  rw [he]
  apply Finset.sum_congr rfl
  intro j _
  simp only [reflectionCoefficient]
  ring

end OAI.Analysis.Normed.Function.Sobolev
end
end WrapFile1055

noncomputable section WrapFile1056
noncomputable section
open Set
open scoped BigOperators
namespace OAI.Analysis.Calculus.FiniteExtension

open OAI.Analysis.Normed.Function.Sobolev

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem multilinear_piecewise_smul {q : ℕ}
    (A : MultilinearMap (RingHom.id ℝ) (fun _ : Fin q => E) F)
    (t v : Fin q → E) (s : Finset (Fin q)) (a : ℝ) :
    A (s.piecewise (fun i => a • v i) t) = a ^ s.card • A (s.piecewise v t) := by
  classical
  have he : s.piecewise (fun i => a • v i) t =
      s.piecewise (fun i => a • s.piecewise v t i) (s.piecewise v t) := by
    funext i
    by_cases hi : i ∈ s <;> simp [Finset.piecewise, hi]
  rw [he, A.map_piecewise_smul]
  simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem reflection_multilinear_moments {N q : ℕ} (hq : q < N)
    (A : MultilinearMap (RingHom.id ℝ) (fun _ : Fin q => E) F) (t v : Fin q → E) :
    (∑ j : Fin N, OAI.Analysis.Normed.Function.Sobolev.reflectionCoefficient N j •
      A (fun i => t i + OAI.Analysis.Normed.Function.Sobolev.reflectionNode j • v i)) = A (fun i => t i + v i) := by
  classical
  have hexpand (a : ℝ) : A (fun i => t i + a • v i) =
      ∑ s : Finset (Fin q), a ^ s.card • A (s.piecewise v t) := by
    have he : (fun i => t i + a • v i) = (fun i => a • v i) + t := by
      funext i
      simp only [Pi.add_apply, add_comm]
    rw [he, A.map_add_univ]
    apply Finset.sum_congr rfl
    intro s _
    exact multilinear_piecewise_smul A t v s a
  simp_rw [hexpand, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have hm (s : Finset (Fin q)) :
      (∑ j : Fin N, OAI.Analysis.Normed.Function.Sobolev.reflectionCoefficient N j * OAI.Analysis.Normed.Function.Sobolev.reflectionNode j ^ s.card) = 1 := by
    apply OAI.Analysis.Normed.Function.Sobolev.reflectionCoefficient_moment
    have hcard : s.card ≤ q := by simpa using s.card_le_univ
    omega
  simp_rw [← Finset.sum_smul, hm, one_smul]
  have he : (fun i => t i + v i) = v + t := by funext i; simp only [Pi.add_apply, add_comm]
  rw [he, A.map_add_univ]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem reflection_continuousMultilinear_moments {N q : ℕ} (hq : q < N)
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin q => E) F)
    (T R : E →L[ℝ] E) (hTR : T + R = ContinuousLinearMap.id ℝ E) :
    (∑ j : Fin N, OAI.Analysis.Normed.Function.Sobolev.reflectionCoefficient N j •
      A.compContinuousLinearMap (fun _ => T + OAI.Analysis.Normed.Function.Sobolev.reflectionNode j • R)) = A := by
  classical
  ext v
  simp only [sum_apply, smul_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  change (∑ j : Fin N, OAI.Analysis.Normed.Function.Sobolev.reflectionCoefficient N j •
    A (fun i => T (v i) + OAI.Analysis.Normed.Function.Sobolev.reflectionNode j • R (v i))) = A v
  calc
    _ = A (fun i => T (v i) + R (v i)) :=
      reflection_multilinear_moments hq A.toMultilinearMap (fun i => T (v i)) (fun i => R (v i))
    _ = A v := by
      congr 1
      funext i
      exact congrArg (fun L : E →L[ℝ] E => L (v i)) hTR

end OAI.Analysis.Calculus.FiniteExtension
end
end WrapFile1056

noncomputable section WrapFile1057
noncomputable section
open Set
namespace OAI.Analysis.Calculus.FiniteExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def reflectionLinear (ℓ : E →L[ℝ] ℝ) (ν : E) (a : ℝ) : E →L[ℝ] E :=
  (ContinuousLinearMap.id ℝ E - ℓ.smulRight ν) + a • ℓ.smulRight ν

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem reflectionLinear_apply (ℓ : E →L[ℝ] ℝ) (ν : E) (a : ℝ) (x : E) :
    reflectionLinear ℓ ν a x = x - ℓ x • ν + a • (ℓ x • ν) := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem reflectionLinear_normal (ℓ : E →L[ℝ] ℝ) (ν : E) (hν : ℓ ν = 1)
    (a : ℝ) (x : E) : ℓ (reflectionLinear ℓ ν a x) = a * ℓ x := by
  simp only [reflectionLinear_apply, map_add, map_sub, map_smul, hν, smul_eq_mul, mul_one]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem reflectionLinear_boundary (ℓ : E →L[ℝ] ℝ) (ν : E) (a : ℝ)
    {x : E} (hx : ℓ x = 0) : reflectionLinear ℓ ν a x = x := by
  simp only [reflectionLinear_apply, hx, zero_smul, sub_zero, smul_zero, add_zero]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem reflectionLinear_maps_negative (ℓ : E →L[ℝ] ℝ) (ν : E) (hν : ℓ ν = 1)
    {a : ℝ} (ha : a ≤ 0) :
    MapsTo (reflectionLinear ℓ ν a) {x | ℓ x ≤ 0} {x | 0 ≤ ℓ x} := by
  intro x hx
  change 0 ≤ ℓ (reflectionLinear ℓ ν a x)
  rw [reflectionLinear_normal ℓ ν hν]
  exact mul_nonneg_of_nonpos_of_nonpos ha hx

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem reflectionLinear_jet_moments {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {N q : ℕ} (hq : q < N) (ℓ : E →L[ℝ] ℝ) (ν : E)
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin q => E) F) :
    (∑ j : Fin N, OAI.Analysis.Normed.Function.Sobolev.reflectionCoefficient N j •
      A.compContinuousLinearMap (fun _ => reflectionLinear ℓ ν (OAI.Analysis.Normed.Function.Sobolev.reflectionNode j))) = A :=
  reflection_continuousMultilinear_moments hq A _ _ (sub_add_cancel _ _)

end OAI.Analysis.Calculus.FiniteExtension
end
end WrapFile1057

noncomputable section WrapFile1946
noncomputable section
open Polynomial
open scoped BigOperators
namespace OAI.Analysis.Calculus.SmoothExtension

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def momentNode (n : ℕ) (j : Fin (n+1)) : ℝ := -((j.val : ℝ)+1)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def topMomentWeight (n : ℕ) (j : Fin (n+1)) : ℝ :=
  (Lagrange.basis Finset.univ (momentNode n) j).coeff n

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem momentNode_neg (n : ℕ) (j : Fin (n+1)) : momentNode n j < 0 := by
  dsimp [momentNode]
  linarith [Nat.cast_nonneg (α := ℝ) j.val]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem one_le_abs_momentNode (n : ℕ) (j : Fin (n+1)) : 1 ≤ |momentNode n j| := by
  rw [abs_of_neg (momentNode_neg n j)]
  dsimp [momentNode]
  linarith [Nat.cast_nonneg (α := ℝ) j.val]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem momentNode_injective (n : ℕ) : Function.Injective (momentNode n) := by
  intro i j hij
  apply Fin.ext
  dsimp [momentNode] at hij
  have h : (i.val : ℝ) = j.val := by linarith
  exact_mod_cast h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem topMomentWeight_moment (n q : ℕ) (hq : q ≤ n) :
    (∑ j : Fin (n+1), topMomentWeight n j * momentNode n j ^ q) =
      if q=n then 1 else 0 := by
  have hinj : Set.InjOn (momentNode n) (Finset.univ : Finset (Fin (n+1))) :=
    (momentNode_injective n).injOn
  have hdeg : ((X : ℝ[X])^q).degree < (Finset.univ : Finset (Fin (n+1))).card := by
    rw [Polynomial.degree_X_pow]
    simpa using (show (q : WithBot ℕ) < n+1 by exact_mod_cast (Nat.lt_succ_of_le hq))
  have he := congrArg (fun p : ℝ[X] => p.coeff n) (Lagrange.eq_interpolate hinj hdeg)
  simp only [Lagrange.interpolate_apply, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.eval_pow, Polynomial.eval_X] at he
  simpa [topMomentWeight, Polynomial.coeff_X_pow, eq_comm, mul_comm] using he.symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def scaledMomentNode (n : ℕ) (R : ℝ) (j : Fin (n+1)) : ℝ := R*momentNode n j

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def scaledMomentWeight (n : ℕ) (c R : ℝ) (j : Fin (n+1)) : ℝ :=
  c / R^n * topMomentWeight n j

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem scaledMomentWeight_moment (n q : ℕ) (hq : q ≤ n)
    (c R : ℝ) (hR : R ≠ 0) :
    (∑ j : Fin (n+1), scaledMomentWeight n c R j * scaledMomentNode n R j ^ q) =
      if q=n then c else 0 := by
  simp only [scaledMomentWeight, scaledMomentNode, mul_pow]
  have he : (∑ j : Fin (n+1), c/R^n*topMomentWeight n j*(R^q*momentNode n j^q)) =
      (c/R^n*R^q) * ∑ j : Fin (n+1), topMomentWeight n j*momentNode n j^q := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he,topMomentWeight_moment n q hq]
  by_cases hqn : q=n
  · simp only [hqn,ite_true,mul_one]
    field_simp
  · simp [hqn]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem scaledMomentWeight_abs_moment (n q : ℕ) (hq : q ≤ n)
    (c R : ℝ) (hR : 0 < R) :
    (∑ j : Fin (n+1), |scaledMomentWeight n c R j| * |scaledMomentNode n R j| ^ q) =
      (|c| * ∑ j : Fin (n+1), |topMomentWeight n j| * |momentNode n j| ^ q) /
        R^(n-q) := by
  simp only [scaledMomentWeight, scaledMomentNode, abs_mul, abs_div, abs_pow,
    abs_of_pos hR]
  rw [Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  have hn : R^n = R^q * R^(n-q) := by rw [← pow_add, Nat.add_sub_of_le hq]
  rw [hn]
  field_simp
  simp only [mul_pow]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_scale_small_moments (n : ℕ) (c ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ q : ℕ, q < n →
      (∑ j : Fin (n+1), |scaledMomentWeight n c R j| *
        |scaledMomentNode n R j| ^ q) ≤ ε := by
  open Filter in
  have he : ∀ q : Fin n, ∀ᶠ R : ℝ in atTop,
      (∑ j : Fin (n+1), |scaledMomentWeight n c R j| *
        |scaledMomentNode n R j| ^ (q:ℕ)) ≤ ε := by
    intro q
    have ht : Tendsto (fun R : ℝ =>
        (|c| * ∑ j : Fin (n+1), |topMomentWeight n j| *
          |momentNode n j|^(q:ℕ)) / R^(n-(q:ℕ))) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by omega))
    filter_upwards [ht.eventually (gt_mem_nhds hε), eventually_gt_atTop (0:ℝ)] with R he hR
    rw [scaledMomentWeight_abs_moment n q q.isLt.le c R hR]
    exact he.le
  open Filter in
  obtain ⟨R, hR, h⟩ := ((eventually_ge_atTop (1:ℝ)).and
    (Filter.eventually_all.2 he)).exists
  exact ⟨R,hR,fun q hq => h ⟨q,hq⟩⟩

end OAI.Analysis.Calculus.SmoothExtension
end
end WrapFile1946

noncomputable section WrapFile1947
noncomputable section
open scoped BigOperators
open Filter
namespace OAI.Analysis.Calculus.SmoothExtension

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def momentScale (n : ℕ) (c : ℝ) : ℝ :=
  (exists_scale_small_moments n c ((1/2:ℝ)^n) (by positivity)).choose

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem momentScale_ge_one (n : ℕ) (c : ℝ) : 1 ≤ momentScale n c :=
  (exists_scale_small_moments n c ((1/2:ℝ)^n) (by positivity)).choose_spec.1

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def blockWeight (n : ℕ) (c : ℝ) (j : Fin (n+1)) : ℝ :=
  scaledMomentWeight n c (momentScale n c) j

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def blockNode (n : ℕ) (c : ℝ) (j : Fin (n+1)) : ℝ :=
  scaledMomentNode n (momentScale n c) j

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def blockMoment (n : ℕ) (c : ℝ) (q : ℕ) : ℝ :=
  ∑ j : Fin (n+1), blockWeight n c j * blockNode n c j ^ q

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem blockMoment_eq (n : ℕ) (c : ℝ) (q : ℕ) (hq : q ≤ n) :
    blockMoment n c q = if q=n then c else 0 :=
  scaledMomentWeight_moment n q hq c (momentScale n c)
    (ne_of_gt (lt_of_lt_of_le zero_lt_one (momentScale_ge_one n c)))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem block_abs_moment_small (n : ℕ) (c : ℝ) (q : ℕ) (hq : q < n) :
    (∑ j : Fin (n+1), |blockWeight n c j| * |blockNode n c j| ^ q) ≤ (1/2:ℝ)^n :=
  (exists_scale_small_moments n c ((1/2:ℝ)^n) (by positivity)).choose_spec.2 q hq

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def momentResidual : ℕ → ℕ → ℝ
  | 0, _ => 1
  | n+1, q => momentResidual n q - blockMoment n (momentResidual n n) q

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem momentResidual_zero (n q : ℕ) (hq : q < n) : momentResidual n q = 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [momentResidual]
    rw [blockMoment_eq n _ q (by omega)]
    by_cases h : q=n
    · simp [h]
    · rw [ite_eq_right h, ih (by omega), sub_zero]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def seeleyWeight (i : Σ n : ℕ, Fin (n+1)) : ℝ :=
  blockWeight i.1 (momentResidual i.1 i.1) i.2

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def seeleyNode (i : Σ n : ℕ, Fin (n+1)) : ℝ :=
  blockNode i.1 (momentResidual i.1 i.1) i.2

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem seeleyNode_le_neg_one (i : Σ n : ℕ, Fin (n+1)) : seeleyNode i ≤ -1 := by
  have hR := momentScale_ge_one i.1 (momentResidual i.1 i.1)
  have hd := one_le_abs_momentNode i.1 i.2
  rw [abs_of_neg (momentNode_neg i.1 i.2)] at hd
  dsimp [seeleyNode,blockNode,scaledMomentNode]
  nlinarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem block_abs_moments_summable (q : ℕ) :
    Summable (fun n : ℕ => ∑ j : Fin (n+1),
      |blockWeight n (momentResidual n n) j| * |blockNode n (momentResidual n n) j|^q) := by
  apply Summable.of_norm_bounded_eventually_nat
    (summable_geometric_of_norm_lt_one (show ‖(1/2:ℝ)‖ < 1 by norm_num))
  filter_upwards [eventually_gt_atTop q] with n hn
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg (fun _ _ => by positivity))]
  exact block_abs_moment_small n _ q hn

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem seeley_abs_moment_summable (q : ℕ) :
    Summable (fun i : Σ n : ℕ, Fin (n+1) => |seeleyWeight i| * |seeleyNode i|^q) := by
  apply (summable_sigma_of_nonneg (fun i => by positivity)).2
  constructor
  · intro n
    exact Summable.of_finite
  · simpa only [tsum_fintype,seeleyWeight,seeleyNode] using block_abs_moments_summable q

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem blockMoment_partial_sum (N q : ℕ) :
    (∑ n ∈ Finset.range N, blockMoment n (momentResidual n n) q) = 1-momentResidual N q := by
  induction N with
  | zero => simp [momentResidual]
  | succ N ih =>
    rw [Finset.sum_range_succ,ih]
    simp only [momentResidual]
    ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem seeley_moment_summable (q : ℕ) :
    Summable (fun i : Σ n : ℕ, Fin (n+1) => seeleyWeight i * seeleyNode i^q) := by
  apply Summable.of_norm
  simpa only [Real.norm_eq_abs,abs_mul,abs_pow] using seeley_abs_moment_summable q

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem seeley_moment (q : ℕ) :
    (∑' i : Σ n : ℕ, Fin (n+1), seeleyWeight i * seeleyNode i^q) = 1 := by
  rw [(seeley_moment_summable q).tsum_sigma]
  have he : (fun n : ℕ => ∑' j : Fin (n+1), seeleyWeight ⟨n,j⟩ * seeleyNode ⟨n,j⟩^q) =
      fun n => blockMoment n (momentResidual n n) q := by
    funext n
    simp only [tsum_fintype,seeleyWeight,seeleyNode,blockMoment]
  rw [he, tsum_eq_sum (s := Finset.range (q+1))]
  · rw [blockMoment_partial_sum, momentResidual_zero (q+1) q (by omega),sub_zero]
  · intro n hn
    rw [Finset.mem_range] at hn
    rw [blockMoment_eq n _ q (by omega), ite_eq_right (by omega)]

end OAI.Analysis.Calculus.SmoothExtension
end
end WrapFile1947

noncomputable section WrapFile1948
noncomputable section
open Set
open scoped BigOperators ContDiff
namespace OAI.Analysis.Calculus.SmoothExtension

open OAI.Analysis.Calculus.FiniteExtension

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
abbrev ReflectionIndex := Σ n : ℕ, Fin (n+1)

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def seeleyReflection (ℓ : E →L[ℝ] ℝ) (ν : E) (f : E → F) (x : E) : F :=
  ∑' i : ReflectionIndex, seeleyWeight i • f (OAI.Analysis.Calculus.FiniteExtension.reflectionLinear ℓ ν (seeleyNode i) x)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem reflectionLinear_norm_le (ℓ : E →L[ℝ] ℝ) (ν : E) (i : ReflectionIndex) :
    ‖OAI.Analysis.Calculus.FiniteExtension.reflectionLinear ℓ ν (seeleyNode i)‖ ≤
      (‖ContinuousLinearMap.id ℝ E - ℓ.smulRight ν‖ + ‖ℓ.smulRight ν‖) * |seeleyNode i| := by
  have hi : 1 ≤ |seeleyNode i| := by
    rw [abs_of_nonpos ((seeleyNode_le_neg_one i).trans (by norm_num))]
    linarith [seeleyNode_le_neg_one i]
  calc
    _ ≤ ‖ContinuousLinearMap.id ℝ E - ℓ.smulRight ν‖ +
      ‖seeleyNode i • ℓ.smulRight ν‖ := norm_add_le _ _
    _ = ‖ContinuousLinearMap.id ℝ E - ℓ.smulRight ν‖ +
      |seeleyNode i| * ‖ℓ.smulRight ν‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ _ := by nlinarith [norm_nonneg (ContinuousLinearMap.id ℝ E - ℓ.smulRight ν)]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem seeley_jet_summable (ℓ : E →L[ℝ] ℝ) (ν : E) (q : ℕ)
    (A : ReflectionIndex → ContinuousMultilinearMap ℝ (fun _ : Fin q => E) F)
    (B : ℝ) (hB : 0 ≤ B) (hA : ∀ i, ‖A i‖ ≤ B) :
    Summable (fun i => seeleyWeight i • (A i).compContinuousLinearMap
      (fun _ => OAI.Analysis.Calculus.FiniteExtension.reflectionLinear ℓ ν (seeleyNode i))) := by
  let C := ‖ContinuousLinearMap.id ℝ E - ℓ.smulRight ν‖ + ‖ℓ.smulRight ν‖
  have hC : 0 ≤ C := add_nonneg (norm_nonneg _) (norm_nonneg _)
  apply Summable.of_norm_bounded ((seeley_abs_moment_summable q).mul_left (B*C^q))
  intro i
  rw [norm_smul, Real.norm_eq_abs]
  calc
    _ ≤ |seeleyWeight i| * (‖A i‖ * ‖OAI.Analysis.Calculus.FiniteExtension.reflectionLinear ℓ ν (seeleyNode i)‖^q) := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      simpa using (A i).norm_compContinuousLinearMap_le
        (fun _ : Fin q => OAI.Analysis.Calculus.FiniteExtension.reflectionLinear ℓ ν (seeleyNode i))
    _ ≤ |seeleyWeight i| * (B * (C * |seeleyNode i|)^q) := by
      gcongr
      · exact hA i
      · exact reflectionLinear_norm_le ℓ ν i
    _ = _ := by rw [mul_pow]; ring

omit [CompleteSpace F] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem seeley_multilinear_moments {q : ℕ}
    (A : MultilinearMap (RingHom.id ℝ) (fun _ : Fin q => E) F) (t v : Fin q → E) :
    (∑' i : ReflectionIndex, seeleyWeight i •
      A (fun j => t j + seeleyNode i • v j)) = A (fun j => t j + v j) := by
  classical
  have hexpand (a : ℝ) : A (fun i => t i + a • v i) =
      ∑ s : Finset (Fin q), a ^ s.card • A (s.piecewise v t) := by
    have he : (fun i => t i + a • v i) = (fun i => a • v i) + t := by
      funext i
      simp only [Pi.add_apply, add_comm]
    rw [he,A.map_add_univ]
    apply Finset.sum_congr rfl
    intro s _
    exact OAI.Analysis.Calculus.FiniteExtension.multilinear_piecewise_smul A t v s a
  simp_rw [hexpand,Finset.smul_sum,smul_smul]
  rw [Summable.tsum_finsetSum]
  · simp_rw [(seeley_moment_summable _).tsum_smul_const, seeley_moment, one_smul]
    have he : (fun i => t i+v i) = v+t := by funext i; simp [add_comm]
    rw [he,A.map_add_univ]
  · intro s _
    exact (seeley_moment_summable s.card).smul_const _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem seeley_jet_moments {q : ℕ} (ℓ : E →L[ℝ] ℝ) (ν : E)
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin q => E) F) :
    (∑' i : ReflectionIndex, seeleyWeight i • A.compContinuousLinearMap
      (fun _ => OAI.Analysis.Calculus.FiniteExtension.reflectionLinear ℓ ν (seeleyNode i))) = A := by
  ext v
  rw [ContinuousMultilinearMap.tsum_eval
    (seeley_jet_summable ℓ ν q (fun _ => A) ‖A‖ (norm_nonneg _) (fun _ => le_rfl))]
  simp only [smul_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,OAI.Analysis.Calculus.FiniteExtension.reflectionLinear_apply]
  have h := seeley_multilinear_moments A.toMultilinearMap
    (fun i => v i - ℓ (v i) • ν) (fun i => ℓ (v i) • ν)
  have heval (w : Fin q → E) : A.toMultilinearMap w = A w := rfl
  simpa only [heval,sub_add_cancel] using h

end OAI.Analysis.Calculus.SmoothExtension
end
end WrapFile1948

noncomputable section WrapFile1250
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace OAI.Analysis.PDE.Weak

variable {X Y F : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def boundedComposeL2 (μ : Measure X) (ν : Measure Y) (G : X → Y)
    (hG : Measurable G) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (hbound : Measure.map G μ ≤ c • ν) :
    Lp F 2 ν →L[ℝ] Lp F 2 μ :=
  (Lp.compMeasurePreservingₗᵢ ℝ G ⟨hG, rfl⟩).toContinuousLinearMap.comp
    (Lp.LpToLpOfMeasureLeSMul hc hbound)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem boundedComposeL2_ae (μ : Measure X) (ν : Measure Y) (G : X → Y)
    (hG : Measurable G) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (hbound : Measure.map G μ ≤ c • ν) (u : Lp F 2 ν) :
    boundedComposeL2 μ ν G hG hc hbound u =ᵐ[μ] fun x => u (G x) := by
  have hm : MeasurePreserving G μ (Measure.map G μ) := ⟨hG, rfl⟩
  exact (Lp.coeFn_compMeasurePreserving _ hm).trans
    (hm.quasiMeasurePreserving.ae (Lp.coeFn_LpToLpOfMeasureLeSMul hc hbound u))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def zeroExtendL2Fun (μ : Measure X) (U : Set X) (hU : MeasurableSet U)
    (u : Lp F 2 (μ.restrict U)) : Lp F 2 μ :=
  ((memLp_indicator_iff_restrict hU.nullMeasurableSet).mpr (Lp.memLp u)).toLp (U.indicator u)

omit [NormedSpace ℝ F] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem zeroExtendL2Fun_ae (μ : Measure X) (U : Set X) (hU : MeasurableSet U)
    (u : Lp F 2 (μ.restrict U)) : zeroExtendL2Fun μ U hU u =ᵐ[μ] U.indicator u :=
  MemLp.coeFn_toLp _

omit [NormedSpace ℝ F] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem zeroExtendL2Fun_add (μ : Measure X) (U : Set X) (hU : MeasurableSet U)
    (u v : Lp F 2 (μ.restrict U)) :
    zeroExtendL2Fun μ U hU (u + v) = zeroExtendL2Fun μ U hU u + zeroExtendL2Fun μ U hU v := by
  apply Lp.ext
  have huv := (ae_restrict_iff' hU).mp (Lp.coeFn_add u v)
  filter_upwards [zeroExtendL2Fun_ae μ U hU (u + v),
    Lp.coeFn_add (zeroExtendL2Fun μ U hU u) (zeroExtendL2Fun μ U hU v),
    zeroExtendL2Fun_ae μ U hU u, zeroExtendL2Fun_ae μ U hU v, huv] with x hx ha hu hv hs
  rw [hx, ha]
  simp only [Pi.add_apply, hu, hv]
  by_cases hh : x ∈ U
  · simpa only [indicator_of_mem hh, Pi.add_apply] using hs hh
  · simp only [indicator_of_notMem hh, add_zero]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem zeroExtendL2Fun_smul (μ : Measure X) (U : Set X) (hU : MeasurableSet U)
    (a : ℝ) (u : Lp F 2 (μ.restrict U)) :
    zeroExtendL2Fun μ U hU (a • u) = a • zeroExtendL2Fun μ U hU u := by
  apply Lp.ext
  have hau := (ae_restrict_iff' hU).mp (Lp.coeFn_smul a u)
  filter_upwards [zeroExtendL2Fun_ae μ U hU (a • u),
    Lp.coeFn_smul a (zeroExtendL2Fun μ U hU u), zeroExtendL2Fun_ae μ U hU u, hau]
    with x hx ha hu hs
  rw [hx, ha]
  simp only [Pi.smul_apply, hu]
  by_cases hh : x ∈ U
  · simpa only [indicator_of_mem hh, Pi.smul_apply] using hs hh
  · simp only [indicator_of_notMem hh, smul_zero]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def zeroExtendL2Linear (μ : Measure X) (U : Set X) (hU : MeasurableSet U) :
    Lp F 2 (μ.restrict U) →ₗ[ℝ] Lp F 2 μ where
  toFun := zeroExtendL2Fun μ U hU
  map_add' := zeroExtendL2Fun_add μ U hU
  map_smul' := zeroExtendL2Fun_smul μ U hU

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_zeroExtendL2Linear (μ : Measure X) (U : Set X) (hU : MeasurableSet U)
    (u : Lp F 2 (μ.restrict U)) : ‖zeroExtendL2Linear μ U hU u‖ = ‖u‖ := by
  change ‖((memLp_indicator_iff_restrict hU.nullMeasurableSet).mpr (Lp.memLp u)).toLp (U.indicator u)‖ = _
  rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_indicator_eq_eLpNorm_restrict hU.nullMeasurableSet]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def zeroExtendL2 (μ : Measure X) (U : Set X) (hU : MeasurableSet U) :
    Lp F 2 (μ.restrict U) →L[ℝ] Lp F 2 μ :=
  (zeroExtendL2Linear μ U hU).mkContinuous 1 (fun u => by
    rw [norm_zeroExtendL2Linear, one_mul])

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem zeroExtendL2_ae (μ : Measure X) (U : Set X) (hU : MeasurableSet U)
    (u : Lp F 2 (μ.restrict U)) : zeroExtendL2 μ U hU u =ᵐ[μ] U.indicator u :=
  zeroExtendL2Fun_ae μ U hU u

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def chartComposeL2 (μ : Measure X) (ν : Measure Y) (U : Set X) (hU : MeasurableSet U)
    (G : X → Y) (hG : Measurable G) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (hbound : Measure.map G (μ.restrict U) ≤ c • ν) : Lp F 2 ν →L[ℝ] Lp F 2 μ :=
  (zeroExtendL2 μ U hU).comp (boundedComposeL2 (μ.restrict U) ν G hG hc hbound)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem chartComposeL2_ae (μ : Measure X) (ν : Measure Y) (U : Set X) (hU : MeasurableSet U)
    (G : X → Y) (hG : Measurable G) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (hbound : Measure.map G (μ.restrict U) ≤ c • ν) (u : Lp F 2 ν) :
    chartComposeL2 μ ν U hU G hG hc hbound u =ᵐ[μ] U.indicator (fun x => u (G x)) := by
  have ha := (ae_restrict_iff' hU).mp (boundedComposeL2_ae (μ.restrict U) ν G hG hc hbound u)
  change zeroExtendL2 μ U hU (boundedComposeL2 (μ.restrict U) ν G hG hc hbound u) =ᵐ[μ] _
  filter_upwards [zeroExtendL2_ae μ U hU (boundedComposeL2 (μ.restrict U) ν G hG hc hbound u),
    ha] with x hx hy
  rw [hx]
  by_cases hh : x ∈ U
  · simpa [hh] using hy hh
  · simp [hh]

end OAI.Analysis.PDE.Weak
end
end WrapFile1250

noncomputable section WrapFile1547
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Metric

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_uniform_sublevel_balls
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {r : E → ℝ} (hr : ContDiff ℝ 1 r) {K U : Set E}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) {c : ℝ} (hc : 0 < c) :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧
      ∀ x ∈ K, ∀ h : ℝ, 0 < h → h ≤ 1 → r x = -c * h →
        closedBall x (κ * h) ⊆ U ∩ {y | r y < 0} := by
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU hKU
  have hKδ : IsCompact (cthickening δ K) := hK.cthickening
  have hDr : Continuous (fderiv ℝ r) := (hr.fderiv_right (m := 0) (by norm_num)).continuous
  obtain ⟨D₀, hD₀⟩ := hKδ.exists_bound_of_continuousOn hDr.continuousOn
  let D := max D₀ 0 + 1
  have hD : 0 < D := by dsimp [D]; positivity
  have hD₀D : D₀ ≤ D := by dsimp [D]; linarith [le_max_left D₀ 0]
  let κ := min 1 (min δ (c / (2 * D)))
  have hκ : 0 < κ := lt_min zero_lt_one (lt_min hδ (div_pos hc (by positivity)))
  have hκδ : κ ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have hκc : κ ≤ c / (2 * D) := (min_le_right _ _).trans (min_le_right _ _)
  have hDκ : D * κ ≤ c / 2 := by
    have hh := (le_div_iff₀ (show 0 < 2 * D by positivity)).mp hκc
    nlinarith
  refine ⟨κ, hκ, min_le_left _ _, ?_⟩
  intro x hx h hh hh1 hrx y hy
  have hradius : κ * h ≤ δ := (mul_le_of_le_one_right hκ.le hh1).trans hκδ
  have hyδ : y ∈ closedBall x δ := closedBall_subset_closedBall hradius hy
  have hsubset : closedBall x δ ⊆ cthickening δ K := closedBall_subset_cthickening hx δ
  refine ⟨hδU (hsubset hyδ), ?_⟩
  have hdiff := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z (_ : z ∈ closedBall x δ) => hr.differentiable (by norm_num) z)
    (fun z hz => (hD₀ z (hsubset hz)).trans hD₀D) (convex_closedBall x δ)
    (mem_closedBall_self hδ.le) hyδ
  have hxy : ‖y - x‖ ≤ κ * h := by simpa only [mem_closedBall, dist_eq_norm] using hy
  have hybound : r y - r x ≤ D * (κ * h) :=
    (le_abs_self _).trans (hdiff.trans (mul_le_mul_of_nonneg_left hxy hD.le))
  have hprod := mul_le_mul_of_nonneg_right hDκ hh.le
  rw [hrx] at hybound
  change r y < 0
  nlinarith [mul_pos hc hh]

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1547

noncomputable section WrapFile0701
namespace OAI.Analysis.PDE.Concentration

open MeasureTheory InnerProductSpace Laplacian Filter
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]

omit [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_laplacian_of_contDiff_two {f : E → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (Δ f) := by
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  apply continuous_finsetSum
  intro i _
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hdd : ContDiff ℝ 0 (fderiv ℝ (fderiv ℝ f)) := hd.fderiv_right (by norm_num)
  exact (hdd.continuous.clm_apply continuous_const).clm_apply continuous_const

omit [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
  [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem second_directional_eq_hessian {f : E → ℝ} (hf : ContDiff ℝ 2 f) (v x : E) :
    fderiv ℝ (fun y => fderiv ℝ f y v) x v = (fderiv ℝ (fderiv ℝ f) x v) v := by
  have hd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  rw [fderiv_clm_apply (hd.differentiable (by norm_num) x) (differentiableAt_const v)]
  simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_second_directional_test {f η : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hη : ContDiff ℝ 2 η) (hs : HasCompactSupport η) (v : E) :
    (∫ x, f x * fderiv ℝ (fun y => fderiv ℝ η y v) x v) =
      ∫ x, η x * fderiv ℝ (fun y => fderiv ℝ f y v) x v := by
  have hdf : ContDiff ℝ 1 (fun x => fderiv ℝ f x v) :=
    (hf.fderiv_right (by norm_num)).clm_apply contDiff_const
  have hdη : ContDiff ℝ 1 (fun x => fderiv ℝ η x v) :=
    (hη.fderiv_right (by norm_num)).clm_apply contDiff_const
  have hddf : Continuous (fun x => fderiv ℝ (fun y => fderiv ℝ f y v) x v) :=
    (hdf.fderiv_right (show (0 : WithTop ℕ∞) + 1 ≤ 1 by norm_num)).continuous.clm_apply continuous_const
  have hddη : Continuous (fun x => fderiv ℝ (fun y => fderiv ℝ η y v) x v) :=
    (hdη.fderiv_right (show (0 : WithTop ℕ∞) + 1 ≤ 1 by norm_num)).continuous.clm_apply continuous_const
  have hsη := hs.fderiv_apply ℝ v
  have hssη := hsη.fderiv_apply ℝ v
  have hfirst := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := (volume : Measure E))
    ((hddf.mul hη.continuous).integrable_of_hasCompactSupport hs.mul_left)
    ((hdf.continuous.mul hdη.continuous).integrable_of_hasCompactSupport hsη.mul_left)
    ((hdf.continuous.mul hη.continuous).integrable_of_hasCompactSupport hs.mul_left)
    (fun x _ => hdf.differentiable (by norm_num) x)
    (fun x _ => hη.differentiable (by norm_num) x)
  have hsecond :
      (∫ x : E, f x * (fderiv ℝ (fun y => (fderiv ℝ η y) v) x) v) =
        -∫ x : E, (fderiv ℝ f x) v * (fderiv ℝ η x) v :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := (volume : Measure E))
    ((hdf.continuous.mul hdη.continuous).integrable_of_hasCompactSupport hsη.mul_left)
    ((hf.continuous.mul hddη).integrable_of_hasCompactSupport hssη.mul_left)
    ((hf.continuous.mul hdη.continuous).integrable_of_hasCompactSupport hsη.mul_left)
    (fun x _ => hf.differentiable (by norm_num) x)
    (fun x _ => hdη.differentiable (by norm_num) x)
  rw [hsecond, hfirst, neg_neg]
  apply integral_congr_ae
  filter_upwards [] with x
  exact mul_comm _ _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_laplacian_test {f η : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hη : ContDiff ℝ 2 η) (hs : HasCompactSupport η) :
    (∫ x, (Δ η) x * f x) = ∫ x, η x * (Δ f) x := by
  let v := stdOrthonormalBasis ℝ E
  have hformula (g : E → ℝ) (hg : ContDiff ℝ 2 g) (x : E) :
      Δ g x = ∑ i, fderiv ℝ (fun y => fderiv ℝ g y (v i)) x (v i) := by
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis g v]
    simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      second_directional_eq_hessian hg]
  simp_rw [hformula η hη, hformula f hf, Finset.sum_mul, Finset.mul_sum]
  have hL (i) : Integrable (fun x =>
      fderiv ℝ (fun y => fderiv ℝ η y (v i)) x (v i) * f x) := by
    have hd : ContDiff ℝ 1 (fun y => fderiv ℝ η y (v i)) :=
      (hη.fderiv_right (by norm_num)).clm_apply contDiff_const
    have hdd : Continuous (fun x => fderiv ℝ (fun y => fderiv ℝ η y (v i)) x (v i)) :=
      (hd.fderiv_right (show (0 : WithTop ℕ∞) + 1 ≤ 1 by norm_num)).continuous.clm_apply continuous_const
    exact (hdd.mul hf.continuous).integrable_of_hasCompactSupport
      ((hs.fderiv_apply ℝ (v i)).fderiv_apply ℝ (v i)).mul_right
  have hR (i) : Integrable (fun x =>
      η x * fderiv ℝ (fun y => fderiv ℝ f y (v i)) x (v i)) := by
    have hd : ContDiff ℝ 1 (fun y => fderiv ℝ f y (v i)) :=
      (hf.fderiv_right (by norm_num)).clm_apply contDiff_const
    have hdd : Continuous (fun x => fderiv ℝ (fun y => fderiv ℝ f y (v i)) x (v i)) :=
      (hd.fderiv_right (show (0 : WithTop ℕ∞) + 1 ≤ 1 by norm_num)).continuous.clm_apply continuous_const
    exact (hη.continuous.mul hdd).integrable_of_hasCompactSupport hs.mul_right
  rw [integral_finsetSum _ (fun i _ => hL i), integral_finsetSum _ (fun i _ => hR i)]
  apply Finset.sum_congr rfl
  intro i _
  simpa only [mul_comm] using integral_second_directional_test hf hη hs (v i)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem laplacian_eq_of_weak_identity {f g : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hg : Continuous g)
    (hweak : ∀ η : E → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      (∫ x, (Δ η) x * f x) = ∫ x, η x * g x) : Δ f = g := by
  have hΔ := continuous_laplacian_of_contDiff_two hf
  apply Measure.eq_of_ae_eq (μ := volume) _ hΔ hg
  apply ae_eq_of_integral_contDiff_smul_eq hΔ.locallyIntegrable hg.locallyIntegrable
  intro η hη hs
  simp only [smul_eq_mul]
  rw [← integral_laplacian_test hf (hη.of_le (by simp)) hs]
  exact hweak η hη hs

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem nonpos_of_nonpositive_test_integrals {g : E → ℝ} (hg : Continuous g)
    {U : Set E} (hU : IsOpen U)
    (htest : ∀ η : E → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ U → (∀ x, 0 ≤ η x) → (∫ x, η x * g x) ≤ 0) :
    ∀ x ∈ U, g x ≤ 0 := by
  intro x hx
  by_contra! hpos
  have hnb : U ∩ {y | 0 < g y} ∈ nhds x :=
    inter_mem (hU.mem_nhds hx) ((isOpen_lt (continuous_const : Continuous fun _ => (_ : ℝ)) hg).mem_nhds hpos)
  obtain ⟨η, hsU, hs, hη, hrange, hxη⟩ := exists_contDiff_tsupport_subset (n := ⊤) hnb
  have hηnonneg (y : E) : 0 ≤ η y := (hrange ⟨y, rfl⟩).1
  have hnonneg (y : E) : 0 ≤ η y * g y := by
    by_cases hy : η y = 0
    · simp [hy]
    · exact mul_nonneg (hηnonneg y) (hsU (subset_tsupport η hy)).2.le
  have hprod : Continuous (fun y => η y * g y) := hη.continuous.mul hg
  have hpositive : 0 < ∫ y, η y * g y :=
    hprod.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := x) hs.mul_right hnonneg
      (by simpa only [hxη, one_mul] using hpos.ne')
  exact (htest η hη hs (hsU.trans Set.inter_subset_left) hηnonneg).not_gt hpositive

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem laplacian_le_of_weak_inequality {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    {U : Set E} (hU : IsOpen U) {δ : ℝ}
    (hweak : ∀ η : E → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ U → (∀ x, 0 ≤ η x) →
      (∫ x, (Δ η) x * f x) ≤ δ * ∫ x, η x) :
    ∀ x ∈ U, Δ f x ≤ δ := by
  have hΔ := continuous_laplacian_of_contDiff_two hf
  have hnonpos : ∀ x ∈ U, Δ f x - δ ≤ 0 :=
    nonpos_of_nonpositive_test_integrals (g := fun x => Δ f x - δ)
      (hΔ.sub continuous_const) hU (by
    intro η hη hs hsU hn
    have hi₁ : Integrable (fun x => η x * Δ f x) :=
      (hη.continuous.mul hΔ).integrable_of_hasCompactSupport hs.mul_right
    have hi₂ : Integrable (fun x => η x * δ) :=
      (hη.continuous.mul continuous_const).integrable_of_hasCompactSupport hs.mul_right
    simp_rw [mul_sub]
    rw [integral_sub hi₁ hi₂, integral_mul_const,
      ← integral_laplacian_test hf (hη.of_le (by simp)) hs]
    linarith [hweak η hη hs hsU hn])
  intro x hx
  exact sub_nonpos.mp (hnonpos x hx)

end OAI.Analysis.PDE.Concentration
end WrapFile0701

noncomputable section WrapFile0720
namespace OAI.Analysis.PDE.Concentration

open MeasureTheory Set Filter Metric InnerProductSpace
open scoped ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def meanPotential (x : E) : ℝ := expNegInvGlue (1 - ‖x‖ ^ 2)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def meanWeight (x : E) : ℝ := 2 * deriv expNegInvGlue (1 - ‖x‖ ^ 2)

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_meanPotential : ContDiff ℝ ∞ (meanPotential : E → ℝ) :=
  expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_meanWeight : ContDiff ℝ ∞ (meanWeight : E → ℝ) := by
  have hd : ContDiff ℝ ∞ (deriv expNegInvGlue) :=
    (contDiff_infty_iff_deriv.mp expNegInvGlue.contDiff).2
  exact contDiff_const.mul (hd.comp (contDiff_const.sub (contDiff_norm_sq ℝ)))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem meanPotential_nonneg (x : E) : 0 ≤ meanPotential x := expNegInvGlue.nonneg _

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem meanWeight_nonneg (x : E) : 0 ≤ meanWeight x :=
  mul_nonneg (by norm_num) expNegInvGlue.monotone.deriv_nonneg

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem meanPotential_zero {x : E} (hx : 1 ≤ ‖x‖) : meanPotential x = 0 := by
  apply expNegInvGlue.zero_of_nonpos
  nlinarith

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem meanWeight_zero {x : E} (hx : 1 < ‖x‖) : meanWeight x = 0 := by
  have hs : 1 - ‖x‖ ^ 2 < 0 := by nlinarith
  have he : expNegInvGlue =ᶠ[𝓝 (1 - ‖x‖ ^ 2)] (fun _ => (0 : ℝ)) := by
    filter_upwards [Iio_mem_nhds hs] with t ht
    exact expNegInvGlue.zero_of_nonpos (le_of_lt ht)
  simp only [meanWeight, he.deriv_eq, deriv_const, mul_zero]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem meanPotential_support : tsupport (meanPotential : E → ℝ) ⊆ closedBall 0 1 := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  simp only [mem_closedBall, dist_zero_right]
  by_contra hn
  exact hx (meanPotential_zero (le_of_lt (lt_of_not_ge hn)))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem meanWeight_support : tsupport (meanWeight : E → ℝ) ⊆ closedBall 0 1 := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  simp only [mem_closedBall, dist_zero_right]
  by_contra hn
  exact hx (meanWeight_zero (lt_of_not_ge hn))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasCompactSupport_meanPotential : HasCompactSupport (meanPotential : E → ℝ) :=
  (isCompact_closedBall 0 1).of_isClosed_subset (isClosed_tsupport _) meanPotential_support

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasCompactSupport_meanWeight : HasCompactSupport (meanWeight : E → ℝ) :=
  (isCompact_closedBall 0 1).of_isClosed_subset (isClosed_tsupport _) meanWeight_support

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fderiv_meanPotential (x y : E) :
    fderiv ℝ meanPotential x y = -meanWeight x * ⟪x, y⟫_ℝ := by
  have hs := ((show ContDiff ℝ ∞ expNegInvGlue from
    expNegInvGlue.contDiff).differentiable (by simp) (1 - ‖x‖ ^ 2)).hasDerivAt
  have hi := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_sub 1
  have h := hs.comp_hasFDerivAt x hi
  change HasFDerivAt (meanPotential : E → ℝ) _ x at h
  rw [h.fderiv]
  simp [meanWeight]
  ring

variable [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integrable_meanWeight : Integrable (meanWeight : E → ℝ) :=
  contDiff_meanWeight.continuous.integrable_of_hasCompactSupport hasCompactSupport_meanWeight

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_meanWeight_pos [Nontrivial E] : 0 < ∫ x : E, meanWeight x := by
  have hd : deriv expNegInvGlue 1 = expNegInvGlue 1 := by
    simpa using (expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (1 : Polynomial ℝ) 1).deriv
  apply contDiff_meanWeight.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (x := (0 : E)) hasCompactSupport_meanWeight meanWeight_nonneg
  simp only [meanWeight, norm_zero, zero_pow two_ne_zero, sub_zero, hd]
  exact ne_of_gt (mul_pos (by norm_num) (expNegInvGlue.pos_of_pos (by norm_num)))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [MeasureTheory.Measure.IsAddHaarMeasure (MeasureTheory.volume : MeasureTheory.Measure E)] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem meanWeight_pos {x : E} (hx : ‖x‖ < 1) : 0 < meanWeight x := by
  have ht : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have hd (t : ℝ) : deriv expNegInvGlue t = (t⁻¹) ^ 2 * expNegInvGlue t := by
    simpa using (expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (1 : Polynomial ℝ) t).deriv
  rw [meanWeight, hd]
  exact mul_pos (by norm_num) (mul_pos (sq_pos_of_pos (inv_pos.mpr ht)) (expNegInvGlue.pos_of_pos ht))

omit [MeasureSpace E] [BorelSpace E] [MeasureTheory.Measure.IsAddHaarMeasure (MeasureTheory.volume : MeasureTheory.Measure E)] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem meanWeight_lower_on_half_ball : ∃ c : ℝ, 0 < c ∧
    ∀ x ∈ closedBall (0 : E) (1 / 2), c ≤ meanWeight x := by
  obtain ⟨x, hx, hmin⟩ := (isCompact_closedBall (0 : E) (1 / 2)).exists_isMinOn
    ⟨0, by simp⟩ contDiff_meanWeight.continuous.continuousOn
  refine ⟨meanWeight x, meanWeight_pos ?_, hmin⟩
  have hn : ‖x‖ ≤ 1 / 2 := by simpa using hx
  linarith

end OAI.Analysis.PDE.Concentration
end WrapFile0720

noncomputable section WrapFile0721
namespace OAI.Analysis.PDE.Concentration

open MeasureTheory Set InnerProductSpace Laplacian
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_mean_radial_derivative {f : E → ℝ} (hf : ContDiff ℝ 2 f) :
    (∫ x, meanWeight x * fderiv ℝ f x x) = ∫ x, meanPotential x * Δ f x := by
  let v := stdOrthonormalBasis ℝ E
  have hdf : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hD (i) : ContDiff ℝ 1 (fun x => fderiv ℝ f x (v i)) :=
    hdf.clm_apply contDiff_const
  have hDD (i) : Continuous (fun x => fderiv ℝ (fun y => fderiv ℝ f y (v i)) x (v i)) :=
    ((hD i).fderiv_right (show (0 : WithTop ℕ∞) + 1 ≤ 1 by norm_num)).continuous.clm_apply
      continuous_const
  have hL (i) : Integrable (fun x => meanWeight x * ⟪x, v i⟫_ℝ * fderiv ℝ f x (v i)) :=
    ((contDiff_meanWeight.continuous.mul (continuous_id.inner continuous_const)).mul
      (hD i).continuous).integrable_of_hasCompactSupport
        (hasCompactSupport_meanWeight.mul_right.mul_right)
  have hR (i) : Integrable (fun x => meanPotential x *
      fderiv ℝ (fun y => fderiv ℝ f y (v i)) x (v i)) :=
    (contDiff_meanPotential.continuous.mul (hDD i)).integrable_of_hasCompactSupport
      hasCompactSupport_meanPotential.mul_right
  have hIBP (i) :
      (∫ x, meanWeight x * ⟪x, v i⟫_ℝ * fderiv ℝ f x (v i)) =
        ∫ x, meanPotential x * fderiv ℝ (fun y => fderiv ℝ f y (v i)) x (v i) := by
    have hpD : Continuous (fun x : E => fderiv ℝ meanPotential x (v i)) :=
      (contDiff_meanPotential.fderiv_right (show (0 : WithTop ℕ∞) + 1 ≤ ∞ by simp)).continuous.clm_apply
        continuous_const
    have hh := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (μ := (volume : Measure E))
      ((hpD.mul (hD i).continuous).integrable_of_hasCompactSupport
        (hasCompactSupport_meanPotential.fderiv_apply ℝ (v i)).mul_right)
      (hR i)
      ((contDiff_meanPotential.continuous.mul (hD i).continuous).integrable_of_hasCompactSupport
        hasCompactSupport_meanPotential.mul_right)
      (fun x _ => contDiff_meanPotential.differentiable (by simp) x)
      (fun x _ => (hD i).differentiable (by norm_num) x)
    simp_rw [fderiv_meanPotential, neg_mul, integral_neg, neg_neg] at hh
    exact hh.symm
  have he (x : E) : meanWeight x * fderiv ℝ f x x =
      ∑ i, meanWeight x * ⟪x, v i⟫_ℝ * fderiv ℝ f x (v i) := by
    have hsum := congrArg (fderiv ℝ f x) (v.sum_repr' x)
    simp only [map_sum, map_smul, smul_eq_mul] at hsum
    rw [← hsum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [real_inner_comm]
    ring
  have hΔ (x : E) : meanPotential x * Δ f x =
      ∑ i, meanPotential x * fderiv ℝ (fun y => fderiv ℝ f y (v i)) x (v i) := by
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f v, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [second_directional_eq_hessian hf]
    simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  simp_rw [he, hΔ]
  rw [integral_finsetSum _ (fun i _ => hL i), integral_finsetSum _ (fun i _ => hR i)]
  exact Finset.sum_congr rfl (fun i _ => hIBP i)

omit [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem laplacian_affine_dilate {f : E → ℝ} (hf : ContDiff ℝ 2 f) (a : E) (r : ℝ) (x : E) :
    Δ (fun y => f (a + r • y)) x = r ^ 2 * Δ f (a + r • x) := by
  have hg : ContDiff ℝ 2 (fun y => f (a + y)) := hf.comp (contDiff_const.add contDiff_id)
  have hh := iteratedFDeriv_comp_const_smul r hg
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
    laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  rw [show (fun y => f (a + r • y)) = (fun y => (fun z => f (a + z)) (r • y)) from rfl, hh]
  simp only [iteratedFDeriv_comp_add_left, smul_apply, smul_eq_mul,
    Finset.mul_sum]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mean_radial_derivative_nonpos {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hΔ : ∀ x ∈ Metric.closedBall (0 : E) 1, Δ f x ≤ 0) :
    (∫ x, meanWeight x * fderiv ℝ f x x) ≤ 0 := by
  rw [integral_mean_radial_derivative hf]
  apply integral_nonpos
  intro x
  change meanPotential x * Δ f x ≤ 0
  by_cases hx : x ∈ Metric.closedBall (0 : E) 1
  · exact mul_nonpos_of_nonneg_of_nonpos (meanPotential_nonneg x) (hΔ x hx)
  · have hn : 1 < ‖x‖ := by simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hx
    rw [meanPotential_zero hn.le, zero_mul]

end OAI.Analysis.PDE.Concentration
end WrapFile0721

noncomputable section WrapFile0722
namespace OAI.Analysis.PDE.Concentration

open MeasureTheory Set Filter Metric InnerProductSpace
open scoped ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def weightedBallAverage (f : E → ℝ) (x : E) (r : ℝ) : ℝ :=
  ∫ y, meanWeight y * f (x + r • y)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasDerivAt_weightedBallAverage {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x : E) (r : ℝ) :
    HasDerivAt (weightedBallAverage f x)
      (∫ y, meanWeight y * fderiv ℝ f (x + r • y) y) r := by
  have hdf := (hf.fderiv_right (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)).continuous
  have hadd1 : Continuous (fun p : ℝ × E => x + p.1 • p.2) :=
    (continuous_const (y := x)).add (continuous_fst.smul continuous_snd)
  have hc0 := (contDiff_meanWeight.continuous.comp continuous_snd).mul
      ((hdf.comp hadd1).clm_apply continuous_snd)
  have hc : Continuous (fun p : ℝ × E => meanWeight p.2 * fderiv ℝ f (x + p.1 • p.2) p.2) := hc0
  obtain ⟨C, hC⟩ := ((isCompact_closedBall r 1).prod
    (isCompact_closedBall (0 : E) 1)).exists_bound_of_continuousOn hc.continuousOn
  let D := max C 0
  have hD : 0 ≤ D := le_max_right _ _
  let β : ContDiffBump (0 : E) :=
    {rIn := 1, rOut := 2, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num}
  have hb : Integrable (fun y : E => D * β y) :=
    ((continuous_const (y := D)).mul β.continuous).integrable_of_hasCompactSupport β.hasCompactSupport.mul_left
  have hd (s : ℝ) (y : E) : HasDerivAt (fun t : ℝ => meanWeight y * f (x + t • y))
      (meanWeight y * fderiv ℝ f (x + s • y) y) s := by
    have hg : HasDerivAt (fun t : ℝ => x + t • y) y s :=
      by simpa only [one_smul, id_eq] using ((hasDerivAt_id s).smul_const y).const_add x
    exact ((hf.differentiable (by norm_num) (x + s • y)).hasFDerivAt.comp_hasDerivAt s hg).const_mul
      (meanWeight y)
  have hF (s : ℝ) : Continuous (fun y : E => meanWeight y * f (x + s • y)) := by
    have hadds : Continuous (fun y : E => x + s • y) :=
      (continuous_const (y := x)).add (continuous_id.const_smul s)
    have hFs := contDiff_meanWeight.continuous.mul (hf.continuous.comp hadds)
    exact hFs
  have hcont' : Continuous (fun y : E => meanWeight y * fderiv ℝ f (x + r • y) y) := by
    have harg_r : Continuous (fun y : E => (r, y)) := (continuous_const (y := r)).prodMk continuous_id
    have hc' := hc.comp harg_r
    exact hc'
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := (volume : Measure E)) (F := fun s y => meanWeight y * f (x + s • y))
    (F' := fun s y => meanWeight y * fderiv ℝ f (x + s • y) y)
    (closedBall_mem_nhds r (by norm_num : (0 : ℝ) < 1))
    (Filter.Eventually.of_forall (fun s => (hF s).aestronglyMeasurable))
    ((hF r).integrable_of_hasCompactSupport hasCompactSupport_meanWeight.mul_right)
    hcont'.aestronglyMeasurable (bound := fun y => D * β y) ?_ hb
    (Filter.Eventually.of_forall (fun y s _ => hd s y))
  · exact h.2
  · apply Filter.Eventually.of_forall
    intro y s hs
    by_cases hy : y ∈ closedBall (0 : E) 1
    · have he : β y = 1 := β.one_of_mem_closedBall hy
      rw [he, mul_one]
      exact (hC (s, y) ⟨hs, hy⟩).trans (le_max_left _ _)
    · have hw : meanWeight y = 0 := by
        apply meanWeight_zero
        simpa only [mem_closedBall, dist_zero_right, not_le] using hy
      rw [hw, zero_mul, norm_zero]
      exact mul_nonneg hD β.nonneg

end OAI.Analysis.PDE.Concentration
end WrapFile0722

noncomputable section WrapFile0723
namespace OAI.Analysis.PDE.Concentration

open MeasureTheory Set Metric InnerProductSpace Laplacian
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem derivative_weightedBallAverage_nonpos {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (x : E) {R r : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hΔ : ∀ y ∈ closedBall x R, Δ f y ≤ 0) :
    deriv (weightedBallAverage f x) r ≤ 0 := by
  let g : E → ℝ := fun y => f (x + r • y)
  have hg : ContDiff ℝ 2 g := hf.comp (contDiff_const.add (contDiff_id.const_smul r))
  have hnonpos : (∫ y, meanWeight y * fderiv ℝ g y y) ≤ 0 :=
    mean_radial_derivative_nonpos hg (by
      intro y hy
      change Δ (fun y => f (x + r • y)) y ≤ 0
      rw [laplacian_affine_dilate hf]
      apply mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (hΔ _ _)
      simp only [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_eq_abs, abs_of_pos hr]
      have hy' : ‖y‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hy
      exact (mul_le_of_le_one_right hr.le hy').trans hrR)
  have hdg (y : E) : fderiv ℝ g y y = r * fderiv ℝ f (x + r • y) y := by
    have hin : HasFDerivAt (fun z : E => x + r • z) (r • ContinuousLinearMap.id ℝ E) y :=
      (((ContinuousLinearMap.id ℝ E).hasFDerivAt).const_smul r).const_add x
    have h := (hf.differentiable (by norm_num) (x + r • y)).hasFDerivAt.comp y hin
    change HasFDerivAt g _ y at h
    rw [h.fderiv]
    simp
  have he : r * deriv (weightedBallAverage f x) r = ∫ y, meanWeight y * fderiv ℝ g y y := by
    rw [(hasDerivAt_weightedBallAverage hf x r).deriv, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with y
    rw [hdg]
    ring
  have hprod : r * deriv (weightedBallAverage f x) r ≤ 0 := he.symm ▸ hnonpos
  nlinarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem weightedBallAverage_le {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (x : E) {R : ℝ} (hR : 0 ≤ R) (hΔ : ∀ y ∈ closedBall x R, Δ f y ≤ 0) :
    weightedBallAverage f x R ≤ f x * ∫ y : E, meanWeight y := by
  have hd : Differentiable ℝ (weightedBallAverage f x) :=
    fun r => (hasDerivAt_weightedBallAverage hf x r).differentiableAt
  have hm : AntitoneOn (weightedBallAverage f x) (Icc 0 R) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hd.continuous.continuousOn hd.differentiableOn
    intro r hr
    rw [interior_Icc] at hr
    exact derivative_weightedBallAverage_nonpos hf x hr.1 hr.2.le hΔ
  have he : weightedBallAverage f x 0 = f x * ∫ y : E, meanWeight y := by
    simp [weightedBallAverage, integral_const_mul, mul_comm]
  rw [← he]
  exact hm ⟨le_rfl, hR⟩ ⟨hR, le_rfl⟩ hR

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem normalized_weightedBallAverage_le [Nontrivial E] {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) (x : E) {R : ℝ} (hR : 0 ≤ R)
    (hΔ : ∀ y ∈ closedBall x R, Δ f y ≤ 0) :
    weightedBallAverage f x R / (∫ y : E, meanWeight y) ≤ f x :=
  (div_le_iff₀ integral_meanWeight_pos).mpr (weightedBallAverage_le hf x hR hΔ)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem weightedBallAverage_le_of_contDiffOn {f : E → ℝ} {U : Set E} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) (x : E) {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    (hball : closedBall x R ⊆ U) (hΔ : ∀ y ∈ closedBall x r, Δ f y ≤ 0) :
    weightedBallAverage f x r ≤ f x * ∫ y : E, meanWeight y := by
  let β : ContDiffBump x :=
    {rIn := (r + R) / 2, rOut := R, rIn_pos := by linarith,
      rIn_lt_rOut := by linarith}
  let F : E → ℝ := fun y => β y * f y
  have hsupport : tsupport β ⊆ U := by
    rw [β.tsupport_eq]
    exact hball
  have hF : ContDiff ℝ 2 F := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ tsupport β
    · exact β.contDiffAt.mul ((hf y (hsupport hy)).contDiffAt (hU.mem_nhds (hsupport hy)))
    · apply (show ContDiffAt ℝ 2 (fun _ : E => (0 : ℝ)) y from contDiffAt_const).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
      simp [F, hz]
  have he (y : E) (hy : y ∈ closedBall x r) : F =ᶠ[nhds y] f := by
    have hyn : y ∈ ball x β.rIn := by
      change dist y x < (r + R) / 2
      have hy' : dist y x ≤ r := hy
      linarith
    filter_upwards [β.eventuallyEq_one_of_mem_ball hyn] with z hz
    change β z = 1 at hz
    simp [F, hz]
  have hFF : weightedBallAverage F x r = weightedBallAverage f x r := by
    apply integral_congr_ae
    filter_upwards [] with y
    by_cases hw : meanWeight y = 0
    · simp only [hw, zero_mul]
    · have hy : y ∈ closedBall (0 : E) 1 := meanWeight_support (subset_tsupport _ hw)
      have hp : x + r • y ∈ closedBall x r := by
        simp only [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_eq_abs, abs_of_nonneg hr]
        have hy' : ‖y‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hy
        exact mul_le_of_le_one_right hr hy'
      rw [(he _ hp).self_of_nhds]
  have hbound := weightedBallAverage_le hF x hr (fun y hy => by
    rw [(laplacian_congr_nhds (he y hy)).self_of_nhds]
    exact hΔ y hy)
  rw [hFF, (he x (mem_closedBall_self hr)).self_of_nhds] at hbound
  exact hbound

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem normalized_weightedBallAverage_le_of_contDiffOn [Nontrivial E]
    {f : E → ℝ} {U : Set E} (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U)
    (x : E) {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R) (hball : closedBall x R ⊆ U)
    (hΔ : ∀ y ∈ closedBall x r, Δ f y ≤ 0) :
    weightedBallAverage f x r / (∫ y : E, meanWeight y) ≤ f x :=
  (div_le_iff₀ integral_meanWeight_pos).mpr
    (weightedBallAverage_le_of_contDiffOn hU hf x hr hrR hball hΔ)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem weightedBallAverage_eq_of_harmonic {f : E → ℝ} {U : Set E}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) (x : E) {r R : ℝ}
    (hr : 0 ≤ r) (hrR : r < R) (hball : closedBall x R ⊆ U)
    (hΔ : ∀ y ∈ closedBall x r, Δ f y = 0) :
    weightedBallAverage f x r = f x * ∫ y : E, meanWeight y := by
  apply le_antisymm (weightedBallAverage_le_of_contDiffOn hU hf x hr hrR hball
    (fun y hy => (hΔ y hy).le))
  have hneg := weightedBallAverage_le_of_contDiffOn hU hf.neg x hr hrR hball (by
    intro y hy
    change Δ (-f) y ≤ 0
    rw [laplacian_neg]
    simp [hΔ y hy])
  have he : weightedBallAverage (-f) x r = -weightedBallAverage f x r := by
    simp only [weightedBallAverage, Pi.neg_apply, mul_neg, integral_neg]
  change weightedBallAverage (-f) x r ≤ (-f) x * ∫ y : E, meanWeight y at hneg
  rw [he] at hneg
  simp only [Pi.neg_apply, neg_mul] at hneg
  linarith

end OAI.Analysis.PDE.Concentration
end WrapFile0723

noncomputable section WrapFile0724
namespace OAI.Analysis.PDE.Concentration

open MeasureTheory Set Metric InnerProductSpace Laplacian
open scoped Topology ContDiff

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def annulusLog (a b : ℝ) (z : ℂ) : ℝ :=
  (Real.log ‖z‖ - Real.log a) / (Real.log b - Real.log a)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem harmonicAt_annulusLog (a b : ℝ) {z : ℂ} (hz : z ≠ 0) :
    HarmonicAt (annulusLog a b) z := by
  have hlog : HarmonicAt (fun z : ℂ => Real.log ‖z‖) z :=
    analyticAt_id.harmonicAt_log_norm hz
  have h := (hlog.sub (harmonicAt_const (Real.log a))).const_smul
    (c := (Real.log b - Real.log a)⁻¹)
  convert h using 1
  funext w
  simp [annulusLog, div_eq_mul_inv, mul_comm]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem annulusLog_inner (a b : ℝ) {z : ℂ} (hz : ‖z‖ = a) : annulusLog a b z = 0 := by
  simp [annulusLog, hz]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem annulusLog_outer {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {z : ℂ} (hz : ‖z‖ = b) : annulusLog a b z = 1 := by
  have hd : 0 < Real.log b - Real.log a := sub_pos.mpr (Real.log_lt_log ha hab)
  simp [annulusLog, hz, hd.ne']

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem annulusLog_mem_Icc {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {z : ℂ} (haz : a ≤ ‖z‖) (hzb : ‖z‖ ≤ b) : annulusLog a b z ∈ Icc 0 1 := by
  have hd : 0 < Real.log b - Real.log a := sub_pos.mpr (Real.log_lt_log ha hab)
  have hla : Real.log a ≤ Real.log ‖z‖ := Real.log_le_log ha haz
  have hlb : Real.log ‖z‖ ≤ Real.log b := Real.log_le_log (ha.trans_le haz) hzb
  constructor
  · exact div_nonneg (sub_nonneg.mpr hla) hd.le
  · exact (div_le_one hd).mpr (sub_le_sub_right hlb _)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem annulusLog_weighted_mean (a b : ℝ) (z : ℂ) {r R : ℝ}
    (hr : 0 ≤ r) (hrR : r < R) (hR : R < ‖z‖) :
    weightedBallAverage (annulusLog a b) z r =
      annulusLog a b z * ∫ y : ℂ, meanWeight y := by
  have hU : IsOpen ({0}ᶜ : Set ℂ) := isClosed_singleton.isOpen_compl
  have hh : HarmonicOnNhd (annulusLog a b) ({0}ᶜ : Set ℂ) := by
    intro w hw
    exact harmonicAt_annulusLog a b (by simpa using hw)
  have hball : closedBall z R ⊆ ({0}ᶜ : Set ℂ) := by
    intro w hw
    simp only [mem_compl_iff, mem_singleton_iff]
    intro hz
    subst w
    have hn : ‖z‖ ≤ R := by simpa only [mem_closedBall, dist_zero_left] using hw
    linarith
  apply weightedBallAverage_eq_of_harmonic hU hh.contDiffOn z hr hrR hball
  intro w hw
  exact (hh w (hball (closedBall_subset_closedBall hrR.le hw))).2.self_of_nhds

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem annulusLog_at_four_a {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : ‖z‖ = 4 * a) :
    annulusLog (2 * a) 1 z = Real.log 2 / Real.log (1 / (2 * a)) := by
  have h2a : (2 * a : ℝ) ≠ 0 := by positivity
  have ha0 := ha.ne'
  have hnum : Real.log (4 * a) - Real.log (2 * a) = Real.log 2 := by
    rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) ha0,
      Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) ha0]
    have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num,
        Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)]
      ring
    rw [h4]
    ring
  rw [annulusLog, hz, hnum, Real.log_div one_ne_zero h2a, Real.log_one]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem annulusLog_complement {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {z : ℂ} (hz : z ≠ 0) :
    1 - annulusLog a b z = Real.log (b / ‖z‖) / Real.log (b / a) := by
  have hb := ha.trans hab
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hd : Real.log b - Real.log a ≠ 0 := (sub_pos.mpr (Real.log_lt_log ha hab)).ne'
  rw [annulusLog, Real.log_div hb.ne' hn, Real.log_div hb.ne' ha.ne']
  field_simp
  ring

end OAI.Analysis.PDE.Concentration
end WrapFile0724

noncomputable section WrapFile0702
namespace OAI.Analysis.PDE.Concentration

open MeasureTheory InnerProductSpace Laplacian Filter Set Metric
open scoped ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_global_contDiff_two_eq_near {f : E → ℝ} {U : Set E} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) {x : E} (hx : x ∈ U) :
    ∃ F : E → ℝ, ∃ V : Set E, ContDiff ℝ 2 F ∧ IsOpen V ∧ x ∈ V ∧
      V ⊆ U ∧ EqOn F f V := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  let b : ContDiffBump x :=
    { rIn := r / 4, rOut := r / 2, rIn_pos := by positivity, rIn_lt_rOut := by linarith }
  have hs : tsupport b ⊆ U := by
    rw [b.tsupport_eq]
    intro y hy
    apply hball
    have hy' : dist y x ≤ r / 2 := hy
    exact lt_of_le_of_lt hy' (by linarith)
  refine ⟨fun y => b y * f y, ball x (r / 4), ?_, isOpen_ball, mem_ball_self (by positivity),
    ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ tsupport b
    · exact b.contDiffAt.mul ((hf y (hs hy)).contDiffAt (hU.mem_nhds (hs hy)))
    · apply (show ContDiffAt ℝ 2 (fun _ : E => (0 : ℝ)) y from contDiffAt_const).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
      simp only [hz, Pi.zero_apply, zero_mul]
  · intro y hy
    exact hball (lt_trans (show dist y x < r / 4 from hy) (by linarith))
  · intro y hy
    dsimp only
    rw [b.one_of_mem_closedBall (show dist y x ≤ b.rIn from
      (show dist y x < r / 4 from hy).le), one_mul]

variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem laplacian_le_of_weak_inequality_on {f : E → ℝ} {U : Set E} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) {δ : ℝ}
    (hweak : ∀ η : E → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ U → (∀ x, 0 ≤ η x) →
      (∫ x, (Δ η) x * f x) ≤ δ * ∫ x, η x) :
    ∀ x ∈ U, Δ f x ≤ δ := by
  intro x hx
  obtain ⟨F, V, hF, hV, hxV, hVU, heq⟩ := exists_global_contDiff_two_eq_near hU hf hx
  have hbound : ∀ y ∈ V, Δ F y ≤ δ := laplacian_le_of_weak_inequality hF hV (by
    intro η hη hs hsV hn
    have he : (∫ y, Δ η y * F y) = ∫ y, Δ η y * f y := by
      apply integral_congr_ae
      filter_upwards [] with y
      by_cases hy : y ∈ V
      · rw [heq hy]
      · have hys : y ∉ tsupport η := fun h => hy (hsV h)
        have hz : Δ η y = 0 := by
          rw [(laplacian_congr_nhds (notMem_tsupport_iff_eventuallyEq.mp hys)).self_of_nhds]
          simp only [Pi.zero_def, laplacian_const, Pi.zero_apply]
        simp only [hz, zero_mul]
    rw [he]
    exact hweak η hη hs (hsV.trans hVU) hn)
  have he : F =ᶠ[𝓝 x] f := eventuallyEq_of_mem (hV.mem_nhds hxV) heq
  simpa only [(laplacian_congr_nhds he).self_of_nhds] using hbound x hxV

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_mul_of_support_inside {a g : E → ℝ} (ha : Continuous a)
    {U : Set E} (hU : IsOpen U) (hg : ContinuousOn g U) (hs : tsupport a ⊆ U) :
    Continuous (fun x => a x * g x) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ tsupport a
  · exact ha.continuousAt.mul ((hg x (hs hx)).continuousAt (hU.mem_nhds (hs hx)))
  · apply (show ContinuousAt (fun _ : E => (0 : ℝ)) x from continuousAt_const).congr
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    simp only [hy, Pi.zero_apply, zero_mul]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem laplacian_le_of_weak_forcing_on {f g : E → ℝ} {U : Set E} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) (hg : ContinuousOn g U) {δ : ℝ}
    (hbound : ∀ x ∈ U, g x ≤ δ)
    (hweak : ∀ η : E → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ U → (∫ x, Δ η x * f x) = ∫ x, η x * g x) :
    ∀ x ∈ U, Δ f x ≤ δ := by
  apply laplacian_le_of_weak_inequality_on hU hf
  intro η hη hs hsU hn
  rw [hweak η hη hs hsU]
  have hi : Integrable (fun x => η x * g x) :=
    (continuous_mul_of_support_inside hη.continuous hU hg hsU).integrable_of_hasCompactSupport
      hs.mul_right
  have hc : Integrable (fun x => η x * δ) :=
    (hη.continuous.mul continuous_const).integrable_of_hasCompactSupport hs.mul_right
  calc
    _ ≤ ∫ x, η x * δ := integral_mono hi hc (fun x => by
      by_cases hx : x ∈ tsupport η
      · exact mul_le_mul_of_nonneg_left (hbound x (hsU hx)) (hn x)
      · have hz : η x = 0 := by
          by_contra h
          exact hx (subset_tsupport η h)
        simp only [hz, zero_mul, le_refl])
    _ = _ := by rw [integral_mul_const, mul_comm]

end OAI.Analysis.PDE.Concentration
end WrapFile0702

noncomputable section WrapFile0725
namespace OAI.Analysis.PDE.Concentration

open Set

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def cylinderRadialBarrier (r : ℝ) : ℝ :=
  (1 + r ^ 2 / 100) * (Real.log 3 - Real.log r) + (r ^ 2 - 9) / 100

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def cylinderRadialBarrierDeriv (r : ℝ) : ℝ :=
  r / 50 * (Real.log 3 - Real.log r) + r / 100 - 1 / r

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_cylinderRadialBarrier :
    ContDiffOn ℝ 2 cylinderRadialBarrier (Ioi 0) := by
  have hl : ContDiffOn ℝ 2 Real.log (Ioi 0) :=
    fun r hr => (Real.contDiffAt_log.mpr hr.ne').contDiffWithinAt
  exact ((contDiffOn_const.add ((contDiffOn_id.pow 2).div_const 100)).mul
    (contDiffOn_const.sub hl)).add (((contDiffOn_id.pow 2).sub contDiffOn_const).div_const 100)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasDerivAt_cylinderRadialBarrier {r : ℝ} (hr : 0 < r) :
    HasDerivAt cylinderRadialBarrier (cylinderRadialBarrierDeriv r) r := by
  have hlog := (Real.hasDerivAt_log hr.ne').const_sub (Real.log 3)
  have hsq := (hasDerivAt_id r).pow 2
  have h := (((hsq.div_const 100).const_add 1).mul hlog).add
    ((hsq.sub_const 9).div_const 100)
  convert h using 1
  · funext x
    simp [cylinderRadialBarrier]
  · dsimp [cylinderRadialBarrierDeriv]
    field_simp
    ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasDerivAt_cylinderRadialBarrierDeriv {r : ℝ} (hr : 0 < r) :
    HasDerivAt cylinderRadialBarrierDeriv
      ((Real.log 3 - Real.log r) / 50 - 1 / 100 + 1 / r ^ 2) r := by
  have hlog := (Real.hasDerivAt_log hr.ne').const_sub (Real.log 3)
  have h := ((((hasDerivAt_id r).div_const 50).mul hlog).add
    ((hasDerivAt_id r).div_const 100)).sub ((hasDerivAt_id r).inv hr.ne')
  convert h using 1
  · funext x
    simp [cylinderRadialBarrierDeriv, one_div]
  · dsimp only [id_eq]
    field_simp
    ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cylinderRadialBarrier_radial_laplacian {r : ℝ} (hr : 0 < r) :
    deriv (deriv cylinderRadialBarrier) r + deriv cylinderRadialBarrier r / r =
      (Real.log 3 - Real.log r) / 25 := by
  have he : deriv cylinderRadialBarrier =ᶠ[nhds r] cylinderRadialBarrierDeriv := by
    filter_upwards [Ioi_mem_nhds hr] with x hx
    exact (hasDerivAt_cylinderRadialBarrier hx).deriv
  rw [he.deriv_eq, (hasDerivAt_cylinderRadialBarrierDeriv hr).deriv,
    (hasDerivAt_cylinderRadialBarrier hr).deriv]
  dsimp [cylinderRadialBarrierDeriv]
  field_simp
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem cylinderRadialBarrier_three : cylinderRadialBarrier 3 = 0 := by
  norm_num [cylinderRadialBarrier]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cylinderRadialBarrier_bounds {r : ℝ} (hr : 0 < r) (hr3 : r ≤ 3) :
    (Real.log 3 - Real.log r) / 2 ≤ cylinderRadialBarrier r ∧
      cylinderRadialBarrier r ≤ 2 * (Real.log 3 - Real.log r) := by
  let t := Real.log 3 - Real.log r
  have ht : 0 ≤ t := sub_nonneg.mpr (Real.log_le_log hr hr3)
  have hl : Real.log (r / 3) ≤ r / 3 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div hr.ne' (by norm_num : (3 : ℝ) ≠ 0)] at hl
  have hquad : 9 - r ^ 2 ≤ 18 * t := by
    dsimp [t]
    nlinarith [sq_nonneg (r - 3)]
  have hr2 : r ^ 2 ≤ 9 := by nlinarith
  have hmul : r ^ 2 * t ≤ 9 * t := mul_le_mul_of_nonneg_right hr2 ht
  have hnonneg : 0 ≤ r ^ 2 * t := mul_nonneg (sq_nonneg r) ht
  change t / 2 ≤ (1 + r ^ 2 / 100) * t + (r ^ 2 - 9) / 100 ∧
    (1 + r ^ 2 / 100) * t + (r ^ 2 - 9) / 100 ≤ 2 * t
  constructor <;> nlinarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cylinderRadialBarrier_pos {r : ℝ} (hr : 0 < r) (hr3 : r < 3) :
    0 < cylinderRadialBarrier r := by
  have hl : 0 < Real.log 3 - Real.log r := sub_pos.mpr (Real.log_lt_log hr hr3)
  exact (half_pos hl).trans_le (cylinderRadialBarrier_bounds hr hr3.le).1

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cylinderRadialBarrier_subsolution {r : ℝ} (hr : 0 < r) (hr3 : r ≤ 3) :
    cylinderRadialBarrier r / 100 ≤
      deriv (deriv cylinderRadialBarrier) r + deriv cylinderRadialBarrier r / r := by
  rw [cylinderRadialBarrier_radial_laplacian hr]
  have hb := (cylinderRadialBarrier_bounds hr hr3).2
  have hl := sub_nonneg.mpr (Real.log_le_log hr hr3)
  linarith

end OAI.Analysis.PDE.Concentration
end WrapFile0725

noncomputable section WrapFile1712
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem derivative_commuting_inclusions
    {X Y E G : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (i : X →L[ℝ] E) (j : Y →L[ℝ] G)
    (F : X → Y) (H : E → G) (v : E) (u w : X)
    (hF : DifferentiableAt ℝ F u) (hH : DifferentiableAt ℝ H (v + i u))
    (heq : ∀ z, j (F z) = H (v + i z)) :
    j (fderiv ℝ F u w) = fderiv ℝ H (v + i u) (i w) := by
  have hleft : HasFDerivAt (fun z ↦ j (F z)) (j.comp (fderiv ℝ F u)) u :=
    j.hasFDerivAt.comp u hF.hasFDerivAt
  have hin : HasFDerivAt (fun z ↦ v + i z) i u := i.hasFDerivAt.const_add v
  have hright : HasFDerivAt (fun z ↦ j (F z))
      ((fderiv ℝ H (v + i u)).comp i) u := by
    simp_rw [heq]
    exact hH.hasFDerivAt.comp u hin
  exact congrArg (fun T : X →L[ℝ] G ↦ T w) (hleft.unique hright)

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1712
