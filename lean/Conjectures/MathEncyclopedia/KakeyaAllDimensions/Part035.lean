import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part027
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part028
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part029

noncomputable section WrapFile0422
noncomputable section
namespace OAI.Analysis.Calculus.Current

open OAI.Analysis.Calculus.Quaternion MeasureTheory
open scoped Matrix Matrix.Norms.Elementwise

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem currentColumn_norm_le {d : ℕ} {ι : Type*} [Fintype ι]
    (W : Fin d → ℂ) (v : ι → Fin d → ℂ) (a : ι → OAI.Analysis.Calculus.Quaternion.Q) :
    ‖currentColumn W v a‖ ≤ ∑ j, ‖tangentVector (v j) W‖ * ‖a j‖ := by
  apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
  intro i
  calc
    ‖currentColumn W v a i‖ ≤ ∑ j, ‖complexK (tangentVector (v j) W i) * star (a j)‖ :=
      norm_sum_le _ _
    _ = ∑ j, ‖tangentVector (v j) W i‖ * ‖a j‖ := by
      simp only [norm_mul, complexK_norm, Quaternion.norm_star]
    _ ≤ _ := Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (norm_le_pi_norm _ i) (norm_nonneg _)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem outer_norm_le {m : Type*} [Fintype m] (u : m → OAI.Analysis.Calculus.Quaternion.Q) :
    ‖OAI.Analysis.Calculus.Quaternion.outer u‖ ≤ ‖u‖ ^ 2 := by
  apply (pi_norm_le_iff_of_nonneg (sq_nonneg ‖u‖)).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg (sq_nonneg ‖u‖)).mpr
  intro j
  simp only [OAI.Analysis.Calculus.Quaternion.outer, norm_mul, Quaternion.norm_star, pow_two]
  exact mul_le_mul (norm_le_pi_norm _ i) (norm_le_pi_norm _ j) (norm_nonneg _) (norm_nonneg _)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem currentMatrix_norm_le {d : ℕ} {ι : Type*} [Fintype ι]
    (W : Fin d → ℂ) (v : ι → Fin d → ℂ) (a : ι → OAI.Analysis.Calculus.Quaternion.Q) :
    ‖currentMatrix W v a‖ ≤ (∑ j, ‖tangentVector (v j) W‖ * ‖a j‖) ^ 2 := by
  exact (outer_norm_le _).trans (pow_le_pow_left₀ (norm_nonneg _) (currentColumn_norm_le W v a) 2)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def gaussianModeSize {d : ℕ} (κ cR cI : ℝ) (v : Fin d → ℝ) (z : Index d → ℂ) : ℝ :=
  ((κ / ‖z none‖) ^ ((d : ℝ) / 2) *
    Real.exp (-κ * ‖z none‖ / 2 * squaredDistance (ratio z) v)) * ‖(⟨cR, cI⟩ : ℂ)‖

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def gaussianCurrentMajorant {d : ℕ} {ι : Type*} [Fintype ι]
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (z : Index d → ℂ) : ℝ :=
  ∑ j, ‖tangentVector (fun i => (v j i : ℂ)) (ratio z)‖ *
    gaussianModeSize (κ j) (cR j) (cI j) (v j) z

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem waveCurrent_norm_le_gaussian {d : ℕ} {ι : Type*} [Fintype ι]
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (hκ : ∀ j, 0 < κ j)
    (x : Index d → ℝ) (z : Index d → ℂ) (hY : z none ≠ 0) :
    ‖waveCurrent κ cR cI v x z‖ ≤ gaussianCurrentMajorant κ cR cI v z ^ 2 := by
  have hn := currentMatrix_norm_le (ratio z) (fun j i => (v j i : ℂ))
    (fun j => normalizedModeAmplitude (κ j) (cR j) (cI j) (v j) x z)
  simpa only [waveCurrent, gaussianCurrentMajorant, gaussianModeSize,
    normalizedModeAmplitude_norm _ _ _ (hκ _) _ _ _ hY] using! hn

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem averagedWaveCurrent_norm_le_gaussian {d : ℕ} {ι α : Type*} [Fintype ι]
    [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (shift : α → Index d → ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (hκ : ∀ j, 0 < κ j) (x : Index d → ℝ) (z : Index d → ℂ) (hY : z none ≠ 0) :
    ‖averagedWaveCurrent μ shift κ cR cI v x z‖ ≤ gaussianCurrentMajorant κ cR cI v z ^ 2 := by
  have hn := norm_integral_le_of_norm_le_const (μ := μ)
    (Filter.Eventually.of_forall fun t => waveCurrent_norm_le_gaussian κ cR cI v hκ (x + shift t) z hY)
  simpa [averagedWaveCurrent, measureReal_def] using! hn

end OAI.Analysis.Calculus.Current
end
end WrapFile0422

noncomputable section WrapFile0423
noncomputable section
namespace OAI.Analysis.Calculus.Current

open scoped Matrix Matrix.Norms.Elementwise

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fiberDefining_normalized {d : ℕ} (w a : ℝ) (z : Index d → ℂ) :
    fiberDefining w a z = (∑ i, ‖ratio z i‖ ^ 2) / w ^ 2 +
      100 * ‖phi z / (a : ℂ)‖ ^ 2 - 1 := by
  rw [fiberDefining_formula]
  simp only [norm_div, Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem phaseCutoff_ne_zero_norm_lt (q : ℂ) (hq : phaseCutoff q ≠ 0) :
    ‖q‖ < 1 / 20 := by
  by_contra hn
  exact hq (phaseCutoff_eq_zero q (le_of_not_gt hn))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fiber_lateral_ratio_lower {d : ℕ} (a : ℝ) (z : Index d → ℂ)
    (hr : fiberDefining (1 / 10) a z = 0)
    (hg : phaseCutoff (phi z / (a : ℂ)) ≠ 0) :
    (1 : ℝ) / 400 ≤ ∑ i, ‖ratio z i‖ ^ 2 := by
  rw [fiberDefining_normalized] at hr
  have hq := phaseCutoff_ne_zero_norm_lt _ hg
  have hqs : ‖phi z / (a : ℂ)‖ ^ 2 ≤ (1 / 20 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hq.le 2
  norm_num at hr hqs
  nlinarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem ratio_sq_le_distance_velocity {d : ℕ} (W : Fin d → ℂ) (v : Fin d → ℝ) :
    (∑ i, ‖W i‖ ^ 2) ≤ 2 * squaredDistance W v + 2 * ∑ i, |v i| ^ 2 := by
  have hi (i : Fin d) : ‖W i‖ ^ 2 ≤ 2 * ‖W i - (v i : ℂ)‖ ^ 2 + 2 * |v i| ^ 2 := by
    have hn : ‖W i‖ ≤ ‖W i - (v i : ℂ)‖ + |v i| := by
      calc
        ‖W i‖ = ‖(W i - (v i : ℂ)) + (v i : ℂ)‖ := by congr 1; ring
        _ ≤ ‖W i - (v i : ℂ)‖ + ‖(v i : ℂ)‖ := norm_add_le _ _
        _ = _ := by simp
    have hs := pow_le_pow_left₀ (norm_nonneg _) hn 2
    nlinarith [sq_nonneg (‖W i - (v i : ℂ)‖ - |v i|)]
  have hh := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hi i)
  simpa only [squaredDistance, Finset.sum_add_distrib, ← Finset.mul_sum] using hh

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem lateral_squaredDistance_lower {d : ℕ} (a : ℝ) (z : Index d → ℂ)
    (hr : fiberDefining (1 / 10) a z = 0)
    (hg : phaseCutoff (phi z / (a : ℂ)) ≠ 0) (v : Fin d → ℝ)
    (hv : (∑ i, |v i| ^ 2) ≤ 1 / 1600) :
    (1 : ℝ) / 1600 ≤ squaredDistance (ratio z) v := by
  have hw := fiber_lateral_ratio_lower a z hr hg
  have hd := ratio_sq_le_distance_velocity (ratio z) v
  linarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem normalizedModeAmplitude_lateral_norm_le {d : ℕ}
    (a κ cR cI : ℝ) (hκ : 0 < κ) (v : Fin d → ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) (hY : z none ≠ 0)
    (hr : fiberDefining (1 / 10) a z = 0)
    (hg : phaseCutoff (phi z / (a : ℂ)) ≠ 0)
    (hv : (∑ i, |v i| ^ 2) ≤ 1 / 1600) :
    ‖normalizedModeAmplitude κ cR cI v x z‖ ≤
      ((κ / ‖z none‖) ^ ((d : ℝ) / 2) *
        Real.exp (-κ * ‖z none‖ / 3200)) * ‖(⟨cR, cI⟩ : ℂ)‖ := by
  rw [normalizedModeAmplitude_norm κ cR cI hκ v x z hY]
  have hd := lateral_squaredDistance_lower a z hr hg v hv
  have hmul := mul_le_mul_of_nonneg_left hd (show 0 ≤ κ * ‖z none‖ / 2 by positivity)
  have he : Real.exp (-κ * ‖z none‖ / 2 * squaredDistance (ratio z) v) ≤
      Real.exp (-κ * ‖z none‖ / 3200) := Real.exp_le_exp.mpr (by nlinarith)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by positivity)) (norm_nonneg _)

end OAI.Analysis.Calculus.Current
end
end WrapFile0423

noncomputable section WrapFile0424
noncomputable section
namespace OAI.Analysis.Calculus.Current

open OAI.Analysis.Calculus.Quaternion
open scoped Matrix Matrix.Norms.Elementwise

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem tangentVector_norm_le {d : ℕ} (v W : Fin d → ℂ)
    (hv : ∀ i, ‖v i‖ ≤ 1) (hW : ∀ i, ‖W i‖ ≤ 1) :
    ‖tangentVector v W‖ ≤ (d : ℝ) + 1 := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro a
  cases a with
  | none => simp [tangentVector]
  | some a =>
    cases a with
    | none =>
      have hs : ‖∑ i, W i * v i‖ ≤ d := by
        calc
          _ ≤ ∑ i, ‖W i * v i‖ := norm_sum_le _ _
          _ ≤ ∑ i : Fin d, (1 : ℝ) := by
            apply Finset.sum_le_sum
            intro i _
            rw [norm_mul]
            exact (mul_le_mul (hW i) (hv i) (norm_nonneg _) (by norm_num)).trans_eq (by ring)
          _ = _ := by simp
      simp only [tangentVector, norm_div, norm_neg]
      norm_num
      linarith [Nat.cast_nonneg (α := ℝ) d]
    | some i =>
      calc
        _ = ‖v i + W i‖ / 2 := by simp [tangentVector]
        _ ≤ (‖v i‖ + ‖W i‖) / 2 := div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num)
        _ ≤ (d : ℝ) + 1 := by linarith [hv i, hW i, Nat.cast_nonneg (α := ℝ) d]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem normalizedModeAmplitude_norm_le_parameters {d : ℕ}
    (κ cR cI R C L : ℝ) (hκ : 0 < κ) (v : Fin d → ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) (hY : z none ≠ 0)
    (hR : κ / ‖z none‖ ≤ R) (hC : ‖(⟨cR, cI⟩ : ℂ)‖ ≤ C)
    (hL : L ≤ κ * ‖z none‖ / 2 * squaredDistance (ratio z) v) :
    ‖normalizedModeAmplitude κ cR cI v x z‖ ≤
      (R ^ ((d : ℝ) / 2) * Real.exp (-L)) * C := by
  rw [normalizedModeAmplitude_norm κ cR cI hκ v x z hY]
  have hr : 0 ≤ κ / ‖z none‖ := by positivity
  have hRp : (κ / ‖z none‖) ^ ((d : ℝ) / 2) ≤ R ^ ((d : ℝ) / 2) :=
    Real.rpow_le_rpow hr hR (by positivity)
  have he : Real.exp (-κ * ‖z none‖ / 2 * squaredDistance (ratio z) v) ≤ Real.exp (-L) :=
    Real.exp_le_exp.mpr (by nlinarith)
  exact mul_le_mul (mul_le_mul hRp he (Real.exp_pos _).le
    (Real.rpow_nonneg (hr.trans hR) _)) hC (norm_nonneg _)
      (mul_nonneg (Real.rpow_nonneg (hr.trans hR) _) (Real.exp_pos _).le)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem currentMatrix_norm_le_uniform {d : ℕ} {ι : Type*} [Fintype ι]
    (W : Fin d → ℂ) (v : ι → Fin d → ℂ) (a : ι → OAI.Analysis.Calculus.Quaternion.Q)
    (B M : ℝ) (hB : 0 ≤ B) (_ : 0 ≤ M)
    (hv : ∀ j, ‖tangentVector (v j) W‖ ≤ B) (ha : ∀ j, ‖a j‖ ≤ M) :
    ‖currentMatrix W v a‖ ≤ ((Fintype.card ι : ℝ) * B * M) ^ 2 := by
  apply (currentMatrix_norm_le W v a).trans
  apply pow_le_pow_left₀ (Finset.sum_nonneg fun j _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  calc
    (∑ j, ‖tangentVector (v j) W‖ * ‖a j‖) ≤ ∑ j : ι, B * M :=
      Finset.sum_le_sum fun j _ => mul_le_mul (hv j) (ha j) (norm_nonneg _) hB
    _ = _ := by simp [mul_assoc]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem waveCurrent_norm_le_parameters {d : ℕ} {ι : Type*} [Fintype ι]
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (R C L : ℝ)
    (hκ : ∀ j, 0 < κ j) (hR0 : 0 ≤ R) (hC0 : 0 ≤ C)
    (x : Index d → ℝ) (z : Index d → ℂ) (hY : z none ≠ 0)
    (hR : ∀ j, κ j / ‖z none‖ ≤ R) (hC : ∀ j, ‖(⟨cR j, cI j⟩ : ℂ)‖ ≤ C)
    (hv : ∀ j i, |v j i| ≤ 1) (hW : ∀ i, ‖ratio z i‖ ≤ 1)
    (hL : ∀ j, L ≤ κ j * ‖z none‖ / 2 * squaredDistance (ratio z) (v j)) :
    ‖waveCurrent κ cR cI v x z‖ ≤
      ((Fintype.card ι : ℝ) * ((d : ℝ) + 1) * (R ^ ((d : ℝ) / 2) * Real.exp (-L) * C)) ^ 2 := by
  apply currentMatrix_norm_le_uniform _ _ _ _ _ (by positivity) (by positivity)
  · intro j
    apply tangentVector_norm_le _ _ _ hW
    intro i
    simpa using hv j i
  · intro j
    exact normalizedModeAmplitude_norm_le_parameters _ _ _ R C L (hκ j) _ x z hY
      (hR j) (hC j) (hL j)

end OAI.Analysis.Calculus.Current
end
end WrapFile0424

noncomputable section WrapFile0425
noncomputable section
namespace OAI.Analysis.Calculus.Current

open OAI.Analysis.Calculus.Quaternion MeasureTheory
open scoped Matrix Matrix.Norms.Elementwise

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fiber_ratio_coordinate_le_one {d : ℕ} (a : ℝ) (z : Index d → ℂ)
    (hr : fiberDefining (1 / 10) a z ≤ 0) (i : Fin d) : ‖ratio z i‖ ≤ 1 := by
  have hs := fiber_ratio_bound (1 / 10) a z (by norm_num) hr
  have hi : ‖ratio z i‖ ^ 2 ≤ ∑ j, ‖ratio z j‖ ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg ‖ratio z j‖) (Finset.mem_univ i)
  nlinarith [norm_nonneg (ratio z i)]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem velocity_coordinate_le_one {d : ℕ} (v : Fin d → ℝ)
    (hv : (∑ i, |v i| ^ 2) ≤ 1 / 1600) (i : Fin d) : |v i| ≤ 1 := by
  have hi : |v i| ^ 2 ≤ ∑ j, |v j| ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg |v j|) (Finset.mem_univ i)
  nlinarith [abs_nonneg (v i)]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem waveCurrent_lateral_norm_le {d : ℕ} {ι : Type*} [Fintype ι]
    (a R C k : ℝ) (hR0 : 0 ≤ R) (hC0 : 0 ≤ C)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (hκ : ∀ j, 0 < κ j) (hk : ∀ j, k ≤ κ j)
    (x : Index d → ℝ) (z : Index d → ℂ) (hY : z none ≠ 0)
    (hR : ∀ j, κ j / ‖z none‖ ≤ R) (hC : ∀ j, ‖(⟨cR j, cI j⟩ : ℂ)‖ ≤ C)
    (hv : ∀ j, (∑ i, |v j i| ^ 2) ≤ 1 / 1600)
    (hr : fiberDefining (1 / 10) a z = 0)
    (hg : phaseCutoff (phi z / (a : ℂ)) ≠ 0) :
    ‖waveCurrent κ cR cI v x z‖ ≤ ((Fintype.card ι : ℝ) * ((d : ℝ) + 1) *
      (R ^ ((d : ℝ) / 2) * Real.exp (-(k * ‖z none‖ / 3200)) * C)) ^ 2 := by
  apply waveCurrent_norm_le_parameters κ cR cI v R C (k * ‖z none‖ / 3200)
    hκ hR0 hC0 x z hY hR hC
    (fun j i => velocity_coordinate_le_one (v j) (hv j) i)
    (fiber_ratio_coordinate_le_one a z hr.le)
  intro j
  have hj := hκ j
  have hd := lateral_squaredDistance_lower a z hr hg (v j) (hv j)
  have h₁ := mul_le_mul_of_nonneg_left hd
    (show 0 ≤ κ j * ‖z none‖ / 2 by positivity)
  have h₂ := mul_le_mul_of_nonneg_right (hk j) (show 0 ≤ ‖z none‖ / 3200 by positivity)
  nlinarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cutoffCurrent_norm_le {d : ℕ} (a : ℝ)
    (A : (Index d → ℝ) → (Index d → ℂ) → Matrix (Index d) (Index d) OAI.Analysis.Calculus.Quaternion.Q)
    (x : Index d → ℝ) (z : Index d → ℂ) :
    ‖cutoffCurrent phaseCutoff a A x z‖ ≤ ‖A x z‖ := by
  change ‖phaseCutoff (phi z / (a : ℂ)) • A x z‖ ≤ ‖A x z‖
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (phaseCutoff_nonneg _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (phaseCutoff_le_one _)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def sourceWavePart {d : ℕ} {ι : Type*} [Fintype ι]
    (h a : ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) : Matrix (Index d) (Index d) OAI.Analysis.Calculus.Quaternion.Q :=
  cutoffCurrent phaseCutoff a
    (averagedWaveCurrent (periodizedKernelMeasure d h) cubeSpatialShift κ cR cI v) x z

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sourceWavePart_lateral_norm_le {d : ℕ} {ι : Type*} [Fintype ι]
    (h a R C k : ℝ) (hh : 0 < h) (hR0 : 0 ≤ R) (hC0 : 0 ≤ C)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (hκ : ∀ j, 0 < κ j) (hk : ∀ j, k ≤ κ j)
    (x : Index d → ℝ) (z : Index d → ℂ) (hY : z none ≠ 0)
    (hR : ∀ j, κ j / ‖z none‖ ≤ R) (hC : ∀ j, ‖(⟨cR j, cI j⟩ : ℂ)‖ ≤ C)
    (hv : ∀ j, (∑ i, |v j i| ^ 2) ≤ 1 / 1600)
    (hr : fiberDefining (1 / 10) a z = 0) :
    ‖sourceWavePart h a κ cR cI v x z‖ ≤ ((Fintype.card ι : ℝ) * ((d : ℝ) + 1) *
      (R ^ ((d : ℝ) / 2) * Real.exp (-(k * ‖z none‖ / 3200)) * C)) ^ 2 := by
  by_cases hg : phaseCutoff (phi z / (a : ℂ)) = 0
  · simp only [sourceWavePart, cutoffCurrent, hg, zero_smul, norm_zero]
    positivity
  let := periodizedKernelMeasure_isProbability d h hh
  apply (cutoffCurrent_norm_le a _ x z).trans
  have hn := norm_integral_le_of_norm_le_const (μ := periodizedKernelMeasure d h)
    (Filter.Eventually.of_forall fun t => waveCurrent_lateral_norm_le a R C k hR0 hC0
      κ cR cI v hκ hk (x + cubeSpatialShift t) z hY hR hC hv hr hg)
  simpa [averagedWaveCurrent, measureReal_def] using! hn

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exp_neg_le_rpow_of_log_bound (h s A : ℝ) (hh : 0 < h)
    (hA : s * Real.log h⁻¹ ≤ A) : Real.exp (-A) ≤ h ^ s := by
  rw [Real.rpow_def_of_pos hh]
  apply Real.exp_le_exp.mpr
  rw [Real.log_inv] at hA
  nlinarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sourceWavePart_lateral_power_bound {d : ℕ} {ι : Type*} [Fintype ι]
    (h a R C k b M : ℝ) (hh : 0 < h) (hR0 : 0 ≤ R) (hC0 : 0 ≤ C)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (hκ : ∀ j, 0 < κ j) (hk : ∀ j, k ≤ κ j)
    (x : Index d → ℝ) (z : Index d → ℂ) (hY : z none ≠ 0)
    (hR : ∀ j, κ j / ‖z none‖ ≤ R) (hC : ∀ j, ‖(⟨cR j, cI j⟩ : ℂ)‖ ≤ C)
    (hv : ∀ j, (∑ i, |v j i| ^ 2) ≤ 1 / 1600)
    (hr : fiberDefining (1 / 10) a z = 0)
    (hpoly : (Fintype.card ι : ℝ) * ((d : ℝ) + 1) *
      (R ^ ((d : ℝ) / 2) * C) ≤ h ^ (-b))
    (hlog : (b + M / 2) * Real.log h⁻¹ ≤ k * ‖z none‖ / 3200) :
    ‖sourceWavePart h a κ cR cI v x z‖ ≤ h ^ M := by
  have he := exp_neg_le_rpow_of_log_bound h (b + M / 2) _ hh hlog
  have hnonneg : 0 ≤ (Fintype.card ι : ℝ) * ((d : ℝ) + 1) *
      (R ^ ((d : ℝ) / 2) * C) := by positivity
  have hp := mul_le_mul hpoly he (Real.exp_nonneg _) (Real.rpow_nonneg hh.le _)
  have hpow : h ^ (-b) * h ^ (b + M / 2) = h ^ (M / 2) := by
    rw [← Real.rpow_add hh]
    congr 1
    ring
  rw [hpow] at hp
  have hsq := pow_le_pow_left₀ (mul_nonneg hnonneg (Real.exp_nonneg _)) hp 2
  have hsqpow : (h ^ (M / 2)) ^ 2 = h ^ M := by
    rw [pow_two, ← Real.rpow_add hh]
    congr 1
    ring
  rw [hsqpow] at hsq
  refine (sourceWavePart_lateral_norm_le h a R C k hh hR0 hC0
    κ cR cI v hκ hk x z hY hR hC hv hr).trans ?_
  convert hsq using 1 ; ring

end OAI.Analysis.Calculus.Current
end
end WrapFile0425

noncomputable section WrapFile0426
noncomputable section
namespace OAI.OLinearAlgebra.Moore

open Matrix OAI.Analysis.Calculus.Quaternion
open scoped Matrix.Norms.Elementwise

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem pfaffianDifferential_homogeneous (n : ℕ) (c : ℂ)
    (M N : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) :
    pfaffianDifferential n (c • M) N = c ^ (n - 1) * pfaffianDifferential n M N := by
  classical
  have hp (σ : Equiv.Perm (Fin n × Fin 2)) (i : Fin n) :
      (∏ j ∈ Finset.univ.erase i, (c * M (σ (j, 0)) (σ (j, 1)))) =
        c ^ (n - 1) * ∏ j ∈ Finset.univ.erase i, M (σ (j, 0)) (σ (j, 1)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const]
    simp
  unfold pfaffianDifferential
  simp only [Matrix.smul_apply, smul_eq_mul, hp]
  rw [mul_left_comm (c ^ (n - 1))]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreDifferential_homogeneous (n : ℕ) (c : ℝ)
    (A D : Matrix (Fin n) (Fin n) OAI.Analysis.Calculus.Quaternion.Q) :
    mooreDifferential n (c • A) D = c ^ (n - 1) * mooreDifferential n A D := by
  simp only [mooreDifferential, skewComplexify_real_smul, pfaffianDifferential_homogeneous,
    ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem rawCofactor_homogeneous (n : ℕ) (c : ℝ) (A : Matrix (Fin n) (Fin n) OAI.Analysis.Calculus.Quaternion.Q) :
    rawCofactor n (c • A) = c ^ (n - 1) • rawCofactor n A := by
  apply Matrix.ext
  intro i j
  apply Quaternion.ext <;>
    simp [rawCofactor, quaternionDualVector, mooreDifferentialLinear,
      mooreDifferential_homogeneous]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreCofactor_homogeneous (n : ℕ) (c : ℝ) (A : Matrix (Fin n) (Fin n) OAI.Analysis.Calculus.Quaternion.Q) :
    mooreCofactor n (c • A) = c ^ (n - 1) • mooreCofactor n A := by
  rw [mooreCofactor, rawCofactor_homogeneous,
    quaternionMatrix_conjTranspose_real_smul, ← smul_add, smul_comm]
  rfl

end OAI.OLinearAlgebra.Moore
namespace OAI.Analysis.Calculus.Quaternion

open OAI.OLinearAlgebra.Moore
open scoped Matrix.Norms.Elementwise

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem homogeneous_norm_bound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (m : ℕ) (hf : Continuous f)
    (hhom : ∀ c : ℝ, ∀ x, f (c • x) = c ^ m • f x) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, ‖f x‖ ≤ C * ‖x‖ ^ m := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max B 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro x
  by_cases hx : x = 0
  · subst x
    by_cases hm : m = 0
    · subst m
      simpa using (hB 0 (by simp)).trans (le_max_left B 1)
    · have hz := hhom 0 (0 : E)
      simp only [zero_smul, zero_pow hm] at hz
      simp [hz, zero_pow hm]
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hnorm : ‖‖x‖⁻¹ • x‖ = 1 := by simp [norm_smul, hn]
  have hmem : ‖x‖⁻¹ • x ∈ Metric.closedBall (0 : E) 1 := by simp [Metric.mem_closedBall, dist_zero_right, hnorm]
  have hbound : ‖f (‖x‖⁻¹ • x)‖ ≤ max B 1 := (hB _ hmem).trans (le_max_left B 1)
  have hscale := hhom ‖x‖ (‖x‖⁻¹ • x)
  rw [smul_smul, mul_inv_cancel₀ hn, one_smul] at hscale
  rw [hscale, norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg x) m)]
  exact (mul_le_mul_of_nonneg_left hbound (pow_nonneg (norm_nonneg x) m)).trans_eq (mul_comm _ _)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreCofactor_norm_bound (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ A : Matrix (Fin n) (Fin n) OAI.Analysis.Calculus.Quaternion.Q,
      ‖mooreCofactor n A‖ ≤ C * ‖A‖ ^ (n - 1) := by
  exact OAI.Analysis.Calculus.Quaternion.homogeneous_norm_bound (mooreCofactor n) (n - 1)
    (contDiff_mooreCofactor n 0).continuous (mooreCofactor_homogeneous n)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem indexedCofactor_homogeneous {ι : Type*} [Fintype ι]
    (c : ℝ) (A : Matrix ι ι OAI.Analysis.Calculus.Quaternion.Q) :
    OAI.Analysis.Calculus.Quaternion.indexedCofactor (c • A) = c ^ (Fintype.card ι - 1) • OAI.Analysis.Calculus.Quaternion.indexedCofactor A := by
  unfold OAI.Analysis.Calculus.Quaternion.indexedCofactor
  change OAI.Analysis.Calculus.Quaternion.matrixFromFin (mooreCofactor (Fintype.card ι) (c • OAI.Analysis.Calculus.Quaternion.matrixToFin A)) = _
  rw [mooreCofactor_homogeneous]
  rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem indexedCofactor_norm_bound (ι : Type*) [Fintype ι] :
    ∃ C : ℝ, 0 < C ∧ ∀ A : Matrix ι ι OAI.Analysis.Calculus.Quaternion.Q,
      ‖OAI.Analysis.Calculus.Quaternion.indexedCofactor A‖ ≤ C * ‖A‖ ^ (Fintype.card ι - 1) := by
  exact OAI.Analysis.Calculus.Quaternion.homogeneous_norm_bound OAI.Analysis.Calculus.Quaternion.indexedCofactor (Fintype.card ι - 1)
    (OAI.Analysis.Calculus.Quaternion.contDiff_indexedCofactor 0).continuous OAI.Analysis.Calculus.Quaternion.indexedCofactor_homogeneous

end OAI.Analysis.Calculus.Quaternion
end
end WrapFile0426

noncomputable section WrapFile0427
noncomputable section
namespace OAI.Analysis.Calculus.Current

open OAI.Analysis.Calculus.Quaternion
open scoped Matrix Matrix.Norms.Elementwise

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem phaseRow_norm_le {d : ℕ} (W : Fin d → ℂ) (hW : ∀ i, ‖W i‖ ≤ 1) :
    ‖phaseRow W‖ ≤ (d : ℝ) + 1 := by
  have ht := tangentVector_norm_le W W hW hW
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro b
  cases b with
  | none => exact (norm_le_pi_norm (tangentVector W W) (some none)).trans ht
  | some b =>
    cases b with
    | none => exact (norm_le_pi_norm (tangentVector W W) none).trans ht
    | some i =>
      change ‖W i‖ ≤ _
      exact (hW i).trans (by simp)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem ratioRow_norm_le {d : ℕ} (z : Index d → ℂ) (hW : ∀ i, ‖ratio z i‖ ≤ 1)
    (i : Fin d) : ‖ratioRow z i‖ ≤ ‖z none‖⁻¹ := by
  apply (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr (norm_nonneg _))).mpr
  intro b
  cases b with
  | none =>
    change ‖-ratio z i / z none‖ ≤ _
    rw [norm_div, norm_neg, ← one_div]
    exact div_le_div_of_nonneg_right (hW i) (norm_nonneg _)
  | some b =>
    cases b with
    | none => simp [ratioRow]
    | some j => by_cases hji : j = i <;> simp [ratioRow, hji]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fiberJacobian_norm_le {d : ℕ} (a : ℝ) (ha : 0 < a)
    (z : Index d → ℂ) (hay : a ≤ ‖z none‖)
    (hr : fiberDefining (1 / 10) a z ≤ 0) :
    ‖fiberJacobian (1 / 10) a z‖ ≤ 10 * ((d : ℝ) + 1) / a := by
  have hW := fiber_ratio_coordinate_le_one a z hr
  have hinv : ‖z none‖⁻¹ ≤ a⁻¹ := inv_anti₀ ha hay
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro b
  cases i with
  | none =>
    have hp := (norm_le_pi_norm (phaseRow (ratio z)) b).trans (phaseRow_norm_le _ hW)
    change ‖(10 / (a : ℂ)) * phaseRow (ratio z) b‖ ≤ _
    simp only [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
    norm_num
    exact (mul_le_mul_of_nonneg_left hp (show 0 ≤ 10 / a by positivity)).trans_eq (by ring)
  | some i =>
    have hp := ((norm_le_pi_norm (ratioRow z i) b).trans (ratioRow_norm_le z hW i)).trans hinv
    change ‖(1 / ((1 / 10 : ℝ) : ℂ)) * ratioRow z i b‖ ≤ _
    norm_num
    have hd : (1 : ℝ) ≤ (d : ℝ) + 1 := by simp
    calc
      _ ≤ 10 * a⁻¹ := mul_le_mul_of_nonneg_left hp (by norm_num)
      _ ≤ (10 / a) * ((d : ℝ) + 1) := by
        simpa only [mul_one, div_eq_mul_inv] using
          mul_le_mul_of_nonneg_left hd (show 0 ≤ 10 / a by positivity)
      _ = _ := by ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionFiberJacobian_norm_le {d : ℕ} (a : ℝ) (ha : 0 < a)
    (z : Index d → ℂ) (hay : a ≤ ‖z none‖)
    (hr : fiberDefining (1 / 10) a z ≤ 0) :
    ‖quaternionFiberJacobian (1 / 10) a z‖ ≤ 10 * ((d : ℝ) + 1) / a := by
  have hJ := fiberJacobian_norm_le a ha z hay hr
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro b
  change ‖complexK (fiberJacobian (1 / 10) a z i b)‖ ≤ _
  rw [complexK_norm]
  exact (norm_le_pi_norm _ b).trans ((norm_le_pi_norm _ i).trans hJ)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionGram_norm_le {ι ν : Type*} [Fintype ι] [Fintype ν]
    (J : Matrix ι ν OAI.Analysis.Calculus.Quaternion.Q) : ‖Jᴴ * J‖ ≤ (Fintype.card ι : ℝ) * ‖J‖ ^ 2 := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro a
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro b
  calc
    _ ≤ ∑ i, ‖star (J i a) * J i b‖ := norm_sum_le _ _
    _ ≤ ∑ _i : ι, ‖J‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul, norm_star, pow_two]
      exact mul_le_mul ((norm_le_pi_norm _ a).trans (norm_le_pi_norm _ i))
        ((norm_le_pi_norm _ b).trans (norm_le_pi_norm _ i)) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fiberHessian_norm_le {d : ℕ} (a : ℝ) (ha : 0 < a)
    (z : Index d → ℂ) (hay : a ≤ ‖z none‖)
    (hr : fiberDefining (1 / 10) a z ≤ 0) :
    ‖fiberHessian (1 / 10) a z‖ ≤ 400 * ((d : ℝ) + 1) ^ 3 / a ^ 2 := by
  have hY : z none ≠ 0 := norm_pos_iff.mp (ha.trans_le hay)
  rw [fiberHessian_factorization _ _ _ hY, norm_smul]
  have hG := quaternionGram_norm_le (quaternionFiberJacobian (1 / 10) a z)
  have hJ := pow_le_pow_left₀ (norm_nonneg _) (quaternionFiberJacobian_norm_le a ha z hay hr) 2
  have hg : ‖(quaternionFiberJacobian (1 / 10) a z)ᴴ * quaternionFiberJacobian (1 / 10) a z‖ ≤
      ((d : ℝ) + 1) * (10 * ((d : ℝ) + 1) / a) ^ 2 := by
    apply hG.trans
    simpa [Fintype.card_option] using mul_le_mul_of_nonneg_left hJ (show 0 ≤ (d : ℝ) + 1 by positivity)
  norm_num
  calc
    _ ≤ 4 * (((d : ℝ) + 1) * (10 * ((d : ℝ) + 1) / a) ^ 2) := by linarith
    _ = _ := by ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fiberCofactor_norm_bound (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : ℝ) (z : Index d → ℂ), 0 < a → a ≤ ‖z none‖ →
      fiberDefining (1 / 10) a z ≤ 0 →
      ‖fiberCofactor (1 / 10) a z‖ ≤ C / a ^ (2 * (d + 1)) := by
  obtain ⟨C, hC, hbound⟩ := OAI.Analysis.Calculus.Quaternion.indexedCofactor_norm_bound (Index d)
  refine ⟨C * (400 * ((d : ℝ) + 1) ^ 3) ^ (d + 1), by positivity, ?_⟩
  intro a z ha hay hr
  have hcf : ‖fiberCofactor (1 / 10) a z‖ ≤
      C * ‖fiberHessian (1 / 10) a z‖ ^ (d + 1) := by
    simpa [fiberCofactor, Index] using hbound (fiberHessian (1 / 10) a z)
  calc
    _ ≤ C * (400 * ((d : ℝ) + 1) ^ 3 / a ^ 2) ^ (d + 1) := hcf.trans
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (fiberHessian_norm_le a ha z hay hr) _) hC.le)
    _ = _ := by rw [div_pow, ← pow_mul]; ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem regularizingCofactor_norm_bound (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (h a : ℝ) (z : Index d → ℂ), 0 < h → h ≤ a →
      a ≤ ‖z none‖ → fiberDefining (1 / 10) a z ≤ 0 →
      ‖h ^ (50 * (d + 1)) • fiberCofactor (1 / 10) a z‖ ≤ C * h ^ (48 * (d + 1)) := by
  obtain ⟨C, hC, hbound⟩ := fiberCofactor_norm_bound d
  refine ⟨C, hC, ?_⟩
  intro h a z hh hha hay hr
  have hcf := hbound a z (hh.trans_le hha) hay hr
  have hcf' : ‖fiberCofactor (1 / 10) a z‖ ≤ C / h ^ (2 * (d + 1)) :=
    hcf.trans (div_le_div_of_nonneg_left hC.le (pow_pos hh _)
      (pow_le_pow_left₀ hh.le hha _))
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hh.le _)]
  calc
    _ ≤ h ^ (50 * (d + 1)) * (C / h ^ (2 * (d + 1))) :=
      mul_le_mul_of_nonneg_left hcf' (pow_nonneg hh.le _)
    _ = _ := by
      rw [show 50 * (d + 1) = 48 * (d + 1) + 2 * (d + 1) by omega, pow_add]
      field_simp

end OAI.Analysis.Calculus.Current
end
end WrapFile0427

noncomputable section WrapFile0428
noncomputable section
namespace OAI.Analysis.Calculus.Current

open OAI.Analysis.Calculus.Quaternion MeasureTheory
open scoped Matrix Matrix.Norms.Elementwise

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sourceWavePart_norm_le {d : ℕ} {ι : Type*} [Fintype ι]
    (h a R C : ℝ) (hh : 0 < h) (hR0 : 0 ≤ R) (hC0 : 0 ≤ C)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (hκ : ∀ j, 0 < κ j)
    (x : Index d → ℝ) (z : Index d → ℂ) (hY : z none ≠ 0)
    (hR : ∀ j, κ j / ‖z none‖ ≤ R) (hC : ∀ j, ‖(⟨cR j, cI j⟩ : ℂ)‖ ≤ C)
    (hv : ∀ j, (∑ i, |v j i| ^ 2) ≤ 1 / 1600)
    (hr : fiberDefining (1 / 10) a z ≤ 0) :
    ‖sourceWavePart h a κ cR cI v x z‖ ≤ ((Fintype.card ι : ℝ) * ((d : ℝ) + 1) *
      (R ^ ((d : ℝ) / 2) * C)) ^ 2 := by
  let := periodizedKernelMeasure_isProbability d h hh
  apply (cutoffCurrent_norm_le a _ x z).trans
  have hpoint (t : SpatialCube d) := waveCurrent_norm_le_parameters
    κ cR cI v R C 0 hκ hR0 hC0 (x + cubeSpatialShift t) z hY hR hC
    (fun j i => velocity_coordinate_le_one (v j) (hv j) i)
    (fiber_ratio_coordinate_le_one a z hr)
    (fun j => mul_nonneg (div_nonneg (mul_nonneg (hκ j).le (norm_nonneg _)) (by norm_num))
      (Finset.sum_nonneg fun i _ => sq_nonneg _))
  have hn := norm_integral_le_of_norm_le_const (μ := periodizedKernelMeasure d h)
    (Filter.Eventually.of_forall hpoint)
  simpa [sourceWavePart, averagedWaveCurrent, measureReal_def] using! hn

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem frequency_over_height_bound (h K κ y : ℝ) (hh : 0 < h)
    (hκ0 : 0 ≤ κ) (hκ : κ ≤ K / h) (hy : h ≤ y) : κ / y ≤ K / h ^ 2 := by
  calc
    _ ≤ κ / h := div_le_div_of_nonneg_left hκ0 hh hy
    _ ≤ (K / h) / h := div_le_div_of_nonneg_right hκ hh.le
    _ = _ := by ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem scale_rpow_half (h K : ℝ) (d : ℕ) (hh : 0 < h) (hK : 0 ≤ K) :
    (K / h ^ 2) ^ ((d : ℝ) / 2) = K ^ ((d : ℝ) / 2) / h ^ d := by
  rw [Real.div_rpow hK (sq_nonneg h), ← Real.rpow_natCast_mul hh.le]
  norm_num only [Nat.cast_ofNat]
  rw [show (2 : ℝ) * ((d : ℝ) / 2) = d by ring, Real.rpow_natCast]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sourceWavePart_crude_bound {d : ℕ} {ι : Type*} [Fintype ι]
    (h a N K C : ℝ) (hh : 0 < h) (hh1 : h ≤ 1)
    (_ : 0 ≤ N) (hK : 0 ≤ K) (hC0 : 0 ≤ C)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (hκ : ∀ j, 0 < κ j)
    (x : Index d → ℝ) (z : Index d → ℂ) (hy : h ≤ ‖z none‖)
    (hcount : (Fintype.card ι : ℝ) ≤ N / h ^ (d + 1))
    (hfreq : ∀ j, κ j ≤ K / h) (hC : ∀ j, ‖(⟨cR j, cI j⟩ : ℂ)‖ ≤ C)
    (hv : ∀ j, (∑ i, |v j i| ^ 2) ≤ 1 / 1600)
    (hr : fiberDefining (1 / 10) a z ≤ 0) :
    ‖sourceWavePart h a κ cR cI v x z‖ ≤
      (N * ((d : ℝ) + 1) * (K ^ ((d : ℝ) / 2) * C)) ^ 2 / h ^ (5 * (d + 1)) := by
  have hY : z none ≠ 0 := norm_pos_iff.mp (hh.trans_le hy)
  have hb := sourceWavePart_norm_le h a (K / h ^ 2) C hh (by positivity) hC0
    κ cR cI v hκ x z hY (fun j => frequency_over_height_bound h K (κ j) _ hh
      (hκ j).le (hfreq j) hy) hC hv hr
  rw [scale_rpow_half h K d hh hK] at hb
  have hcount' := mul_le_mul_of_nonneg_right hcount
    (show 0 ≤ ((d : ℝ) + 1) * (K ^ ((d : ℝ) / 2) / h ^ d * C) by positivity)
  have hbase : (Fintype.card ι : ℝ) * ((d : ℝ) + 1) *
      (K ^ ((d : ℝ) / 2) / h ^ d * C) ≤
      N * ((d : ℝ) + 1) * (K ^ ((d : ℝ) / 2) * C) / h ^ (2 * d + 1) := by
    convert hcount' using 1
    · ring
    · rw [show 2 * d + 1 = (d + 1) + d by omega, pow_add]
      ring
  have hsq := pow_le_pow_left₀ (by positivity) hbase 2
  have hpow : h ^ (5 * (d + 1)) ≤ h ^ (2 * (2 * d + 1)) :=
    pow_le_pow_of_le_one hh.le hh1 (by omega)
  calc
    _ ≤ (N * ((d : ℝ) + 1) * (K ^ ((d : ℝ) / 2) * C) / h ^ (2 * d + 1)) ^ 2 := hb.trans hsq
    _ = (N * ((d : ℝ) + 1) * (K ^ ((d : ℝ) / 2) * C)) ^ 2 / h ^ (2 * (2 * d + 1)) := by
      rw [div_pow, ← pow_mul, Nat.mul_comm (2 * d + 1) 2]
    _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hh _) hpow

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sourceRegularizedCurrent_crude_bound (d : ℕ) (N K C : ℝ)
    (hN : 0 ≤ N) (hK : 0 ≤ K) (hC0 : 0 ≤ C) :
    ∃ D : ℝ, 0 < D ∧ ∀ {ι : Type} [Fintype ι]
      (h a : ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
      (x : Index d → ℝ) (z : Index d → ℂ),
      0 < h → h ≤ 1 → h ≤ a → a ≤ ‖z none‖ →
      (∀ j, 0 < κ j) → (Fintype.card ι : ℝ) ≤ N / h ^ (d + 1) →
      (∀ j, κ j ≤ K / h) → (∀ j, ‖(⟨cR j, cI j⟩ : ℂ)‖ ≤ C) →
      (∀ j, (∑ i, |v j i| ^ 2) ≤ 1 / 1600) →
      fiberDefining (1 / 10) a z ≤ 0 →
      ‖sourceRegularizedCurrent h a κ cR cI v x z‖ ≤ D / h ^ (5 * (d + 1)) := by
  obtain ⟨B, hB, hcof⟩ := regularizingCofactor_norm_bound d
  let W := (N * ((d : ℝ) + 1) * (K ^ ((d : ℝ) / 2) * C)) ^ 2
  refine ⟨W + B, add_pos_of_nonneg_of_pos (sq_nonneg _) hB, ?_⟩
  intro ι inst h a κ cR cI v x z hh hh1 hha hay hκ hcount hfreq hC hv hr
  have hw := sourceWavePart_crude_bound h a N K C hh hh1 hN hK hC0
    κ cR cI v hκ x z (hha.trans hay) hcount hfreq hC hv hr
  have hc := hcof h a z hh hha hay hr
  have hp₁ : h ^ (48 * (d + 1)) ≤ 1 := pow_le_one₀ hh.le hh1
  have hp₂ : h ^ (5 * (d + 1)) ≤ 1 := pow_le_one₀ hh.le hh1
  have hc' : ‖h ^ (50 * (d + 1)) • fiberCofactor (1 / 10) a z‖ ≤ B / h ^ (5 * (d + 1)) := by
    apply hc.trans
    calc
      _ ≤ B := mul_le_of_le_one_right hB.le hp₁
      _ ≤ B / h ^ (5 * (d + 1)) := (le_div_iff₀ (pow_pos hh _)).mpr
        (mul_le_of_le_one_right hB.le hp₂)
  change ‖sourceWavePart h a κ cR cI v x z +
    h ^ (50 * (d + 1)) • fiberCofactor (1 / 10) a z‖ ≤ _
  exact (norm_add_le _ _).trans ((add_le_add hw hc').trans_eq (by simp [W, add_div]))

end OAI.Analysis.Calculus.Current
end
end WrapFile0428

noncomputable section WrapFile0429
noncomputable section
namespace OAI.Analysis.Calculus.Current

open OAI.Analysis.Calculus.Quaternion
open scoped Matrix Matrix.Norms.Elementwise

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fiberCofactor_normal_row_zero {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) : star (fiberGradient w a z) ᵥ* fiberCofactor w a z = 0 := by
  funext b
  have h := fiberCofactor_orthogonal_gradient w a z hY (Pi.single b 1)
  simpa [Matrix.mulVec_single_one, Matrix.vecMul, dotProduct] using h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sourceRegularizedCurrent_normal_row {d : ℕ} {ι : Type*} [Fintype ι]
    (h a : ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) (hY : z none ≠ 0) :
    star (fiberGradient (1 / 10) a z) ᵥ* sourceRegularizedCurrent h a κ cR cI v x z =
      star (fiberGradient (1 / 10) a z) ᵥ* sourceWavePart h a κ cR cI v x z := by
  change _ ᵥ* (sourceWavePart h a κ cR cI v x z +
    h ^ (50 * (d + 1)) • fiberCofactor (1 / 10) a z) = _
  rw [Matrix.vecMul_add, Matrix.vecMul_smul, fiberCofactor_normal_row_zero _ _ _ hY,
    smul_zero, add_zero]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternion_vecMul_norm_le {ι ν : Type*} [Fintype ι] [Fintype ν]
    (u : ι → OAI.Analysis.Calculus.Quaternion.Q) (A : Matrix ι ν OAI.Analysis.Calculus.Quaternion.Q) :
    ‖u ᵥ* A‖ ≤ (Fintype.card ι : ℝ) * ‖u‖ * ‖A‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro b
  calc
    _ ≤ ∑ i, ‖u i * A i b‖ := norm_sum_le _ _
    _ ≤ ∑ _i : ι, ‖u‖ * ‖A‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul]
      exact mul_le_mul (norm_le_pi_norm u i)
        ((norm_le_pi_norm _ b).trans (norm_le_pi_norm _ i)) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp [mul_assoc]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sourceRegularizedCurrent_normal_flux_bound {d : ℕ} {ι : Type*} [Fintype ι]
    (h a : ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) (hY : z none ≠ 0) :
    ‖star (fiberGradient (1 / 10) a z) ᵥ* sourceRegularizedCurrent h a κ cR cI v x z‖ ≤
      ((d : ℝ) + 2) * ‖fiberGradient (1 / 10) a z‖ * ‖sourceWavePart h a κ cR cI v x z‖ := by
  rw [sourceRegularizedCurrent_normal_row _ _ _ _ _ _ _ _ hY]
  simpa [Index, norm_star, add_assoc] using
    quaternion_vecMul_norm_le (star (fiberGradient (1 / 10) a z)) (sourceWavePart h a κ cR cI v x z)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fiberMap_coordinate_norm_le_one {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (hr : fiberDefining w a z ≤ 0) (i : Option (Fin d)) : ‖fiberMap w a z i‖ ≤ 1 := by
  have hi : ‖fiberMap w a z i‖ ^ 2 ≤ ∑ j, ‖fiberMap w a z j‖ ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg ‖fiberMap w a z j‖) (Finset.mem_univ i)
  change (∑ j, ‖fiberMap w a z j‖ ^ 2) - 1 ≤ 0 at hr
  nlinarith [norm_nonneg (fiberMap w a z i)]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fiberGradient_norm_le {d : ℕ} (a : ℝ) (ha : 0 < a)
    (z : Index d → ℂ) (hay : a ≤ ‖z none‖)
    (hr : fiberDefining (1 / 10) a z ≤ 0) :
    ‖fiberGradient (1 / 10) a z‖ ≤ 20 * ((d : ℝ) + 1) ^ 2 / a := by
  have hY : z none ≠ 0 := norm_pos_iff.mp (ha.trans_le hay)
  have hJ := quaternionFiberJacobian_norm_le a ha z hay hr
  have hqi : ‖qi‖ = 1 := by
    have hs : Quaternion.normSq qi = 1 := by norm_num [qi, Quaternion.normSq_def']
    rw [Quaternion.normSq_eq_norm_mul_self] at hs
    nlinarith [norm_nonneg qi]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro b
  have hv : ‖((quaternionFiberJacobian (1 / 10) a z)ᴴ *ᵥ
      (fun i => complexK (fiberMap (1 / 10) a z i))) b‖ ≤
      ((d : ℝ) + 1) * (10 * ((d : ℝ) + 1) / a) := by
    calc
      _ ≤ ∑ i, ‖star (quaternionFiberJacobian (1 / 10) a z i b) *
          complexK (fiberMap (1 / 10) a z i)‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Option (Fin d), 10 * ((d : ℝ) + 1) / a := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_mul, norm_star, complexK_norm]
        have hij := ((norm_le_pi_norm (quaternionFiberJacobian (1 / 10) a z i) b).trans
          (norm_le_pi_norm (quaternionFiberJacobian (1 / 10) a z) i)).trans hJ
        exact (mul_le_mul hij (fiberMap_coordinate_norm_le_one _ _ _ hr i)
          (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
      _ = _ := by simp [Fintype.card_option]
  rw [fiberGradient_formula _ _ _ hY, norm_smul, norm_mul, hqi]
  norm_num
  calc
    _ ≤ 2 * (((d : ℝ) + 1) * (10 * ((d : ℝ) + 1) / a)) := by linarith
    _ = _ := by ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sourceRegularizedCurrent_lateral_power_flux_bound {d : ℕ} {ι : Type*} [Fintype ι]
    (h a R C k b M : ℝ) (hh : 0 < h) (hha : h ≤ a)
    (hR0 : 0 ≤ R) (hC0 : 0 ≤ C) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (hκ : ∀ j, 0 < κ j) (hk : ∀ j, k ≤ κ j)
    (x : Index d → ℝ) (z : Index d → ℂ) (hay : a ≤ ‖z none‖)
    (hR : ∀ j, κ j / ‖z none‖ ≤ R) (hC : ∀ j, ‖(⟨cR j, cI j⟩ : ℂ)‖ ≤ C)
    (hv : ∀ j, (∑ i, |v j i| ^ 2) ≤ 1 / 1600)
    (hr : fiberDefining (1 / 10) a z = 0)
    (hpoly : (Fintype.card ι : ℝ) * ((d : ℝ) + 1) *
      (R ^ ((d : ℝ) / 2) * C) ≤ h ^ (-b))
    (hlog : (b + M / 2) * Real.log h⁻¹ ≤ k * ‖z none‖ / 3200) :
    ‖star (fiberGradient (1 / 10) a z) ᵥ* sourceRegularizedCurrent h a κ cR cI v x z‖ ≤
      (20 * ((d : ℝ) + 2) * ((d : ℝ) + 1) ^ 2) * h ^ (M - 1) := by
  have ha := hh.trans_le hha
  have hY : z none ≠ 0 := norm_pos_iff.mp (ha.trans_le hay)
  have hw := sourceWavePart_lateral_power_bound h a R C k b M hh hR0 hC0
    κ cR cI v hκ hk x z hY hR hC hv hr hpoly hlog
  have hg : ‖fiberGradient (1 / 10) a z‖ ≤ 20 * ((d : ℝ) + 1) ^ 2 / h :=
    (fiberGradient_norm_le a ha z hay hr.le).trans
      (div_le_div_of_nonneg_left (by positivity) hh hha)
  refine (sourceRegularizedCurrent_normal_flux_bound h a κ cR cI v x z hY).trans ?_
  have hp := mul_le_mul
    (mul_le_mul_of_nonneg_left hg (show 0 ≤ (d : ℝ) + 2 by positivity)) hw
    (norm_nonneg _) (by positivity)
  convert hp using 1
  rw [Real.rpow_sub hh, Real.rpow_one]
  ring

end OAI.Analysis.Calculus.Current
end
end WrapFile0429

noncomputable section WrapFile0430
noncomputable section
namespace OAI.Analysis.Calculus.Current

open OAI.Analysis.Calculus.Quaternion
open scoped Matrix Matrix.Norms.Elementwise

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def imaginaryTime {d : ℕ} (z : Index d → ℂ) : ℂ :=
  (z none - z (some none)) / (Real.sqrt 2 : ℂ)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fiberDenominator_mul_height {d : ℕ} (z : Index d → ℂ) :
    fiberDenominator (ratio z) * z none = z none - z (some none) + phi z := by
  by_cases hY : z none = 0
  · simp [fiberDenominator, fiberQuadratic, ratio, phi, hY]
  · simp only [fiberDenominator, fiberQuadratic, ratio, phi]
    simp_rw [div_mul_div_comm]
    rw [← Finset.sum_div]
    field_simp
    ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fiber_phase_norm_le {d : ℕ} (a : ℝ) (ha : 0 < a) (z : Index d → ℂ)
    (hr : fiberDefining (1 / 10) a z ≤ 0) : ‖phi z‖ ≤ a / 10 := by
  have hf := fiberMap_coordinate_norm_le_one (1 / 10) a z hr none
  have hf' : 10 * ‖phi z‖ / a ≤ 1 := by
    simpa [fiberMap, norm_div, norm_mul, abs_of_pos ha] using hf
  have := (div_le_iff₀ ha).mp hf'
  linarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fiberDenominator_norm_le {d : ℕ} (a : ℝ) (z : Index d → ℂ)
    (hr : fiberDefining (1 / 10) a z ≤ 0) :
    ‖fiberDenominator (ratio z)‖ ≤ 201 / 200 := by
  have hq := (norm_fiberQuadratic_le (ratio z)).trans
    (fiber_ratio_bound (1 / 10) a z (by norm_num) hr)
  calc
    _ ≤ ‖(1 : ℂ)‖ + ‖fiberQuadratic (ratio z) / 2‖ := norm_add_le _ _
    _ ≤ _ := by simp only [norm_one, norm_div]; norm_num; linarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fiber_time_norm_le {d : ℕ} (a : ℝ) (ha : 0 < a) (z : Index d → ℂ)
    (hr : fiberDefining (1 / 10) a z ≤ 0) :
    ‖z none - z (some none)‖ ≤ (201 / 200) * ‖z none‖ + a / 10 := by
  have he : z none - z (some none) = fiberDenominator (ratio z) * z none - phi z := by
    rw [fiberDenominator_mul_height]
    ring
  rw [he]
  calc
    _ ≤ ‖fiberDenominator (ratio z) * z none‖ + ‖phi z‖ := norm_sub_le _ _
    _ ≤ _ := by
      rw [norm_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right (fiberDenominator_norm_le a z hr)
        (norm_nonneg _)) (fiber_phase_norm_le a ha z hr)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fiber_height_lower_of_null_time {d : ℕ} (a : ℝ) (ha : 0 < a)
    (z : Index d → ℂ) (hr : fiberDefining (1 / 10) a z ≤ 0)
    (ht : (6 / 5) * a ≤ ‖z none - z (some none)‖) : a ≤ ‖z none‖ := by
  have hu := fiber_time_norm_le a ha z hr
  nlinarith [norm_nonneg (z none)]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fiber_height_ge_scale {d : ℕ} (a : ℝ) (ha : 0 < a)
    (z : Index d → ℂ) (hr : fiberDefining (1 / 10) a z ≤ 0)
    (ht : a ≤ ‖imaginaryTime z‖) : a ≤ ‖z none‖ := by
  apply fiber_height_lower_of_null_time a ha z hr
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hs' : (6 / 5 : ℝ) ≤ Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have ht' : a ≤ ‖z none - z (some none)‖ / Real.sqrt 2 := by
    simpa [imaginaryTime, norm_div, abs_of_pos hs] using ht
  have hmul := (le_div_iff₀ hs).mp ht'
  nlinarith [mul_le_mul_of_nonneg_right hs' ha.le]

end OAI.Analysis.Calculus.Current
end
end WrapFile0430

noncomputable section WrapFile0431
noncomputable section
namespace OAI.Analysis.Calculus.Current

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fiberDenominator_norm_lower {d : ℕ} (a : ℝ) (z : Index d → ℂ)
    (hr : fiberDefining (1 / 10) a z ≤ 0) :
    (199 / 200 : ℝ) ≤ ‖fiberDenominator (ratio z)‖ := by
  have hq := (norm_fiberQuadratic_le (ratio z)).trans
    (fiber_ratio_bound (1 / 10) a z (by norm_num) hr)
  have hd : ‖(1 : ℂ) - fiberDenominator (ratio z)‖ ≤ (1 / 200 : ℝ) := by
    have he : (1 : ℂ) - fiberDenominator (ratio z) = - (fiberQuadratic (ratio z) / 2) := by
      unfold fiberDenominator
      ring
    rw [he, norm_neg, norm_div]
    norm_num
    linarith
  have hn := norm_sub_norm_le (1 : ℂ) (fiberDenominator (ratio z))
  norm_num at hn
  linarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fiber_height_upper_of_null_time {d : ℕ} (a : ℝ) (ha : 0 < a)
    (z : Index d → ℂ) (hr : fiberDefining (1 / 10) a z ≤ 0)
    (ht : a ≤ ‖z none - z (some none)‖) :
    ‖z none‖ ≤ 2 * ‖z none - z (some none)‖ := by
  have he := congrArg norm (fiberDenominator_mul_height z)
  rw [norm_mul] at he
  have hb := norm_add_le (z none - z (some none)) (phi z)
  rw [← he] at hb
  have hl := mul_le_mul_of_nonneg_right (fiberDenominator_norm_lower a z hr) (norm_nonneg (z none))
  have hf := fiber_phase_norm_le a ha z hr
  nlinarith [norm_nonneg (z none - z (some none))]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem imaginaryTime_norm {d : ℕ} (z : Index d → ℂ) :
    ‖z none - z (some none)‖ = ‖imaginaryTime z‖ * Real.sqrt 2 := by
  have hs : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  simp [imaginaryTime, abs_of_nonneg (Real.sqrt_nonneg _), hs]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fiber_height_le_time {d : ℕ} (a : ℝ) (ha : 0 < a)
    (z : Index d → ℂ) (hr : fiberDefining (1 / 10) a z ≤ 0)
    (ht : a ≤ ‖imaginaryTime z‖) : ‖z none‖ ≤ 3 * ‖imaginaryTime z‖ := by
  have hs₁ : (1 : ℝ) ≤ Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg (2 : ℝ)]
  have hs₂ : Real.sqrt 2 ≤ (3 / 2 : ℝ) := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg (2 : ℝ)]
  have ht' : a ≤ ‖z none - z (some none)‖ := by
    rw [imaginaryTime_norm]
    exact ht.trans (le_mul_of_one_le_right (norm_nonneg _) hs₁)
  have hy := fiber_height_upper_of_null_time a ha z hr ht'
  rw [imaginaryTime_norm] at hy
  nlinarith [mul_le_mul_of_nonneg_left hs₂ (norm_nonneg (imaginaryTime z))]

end OAI.Analysis.Calculus.Current
end
end WrapFile0431

noncomputable section WrapFile0432
noncomputable section
namespace OAI.Analysis.Calculus.Current

open OAI.Analysis.Calculus.Quaternion
open scoped Matrix Matrix.Norms.Elementwise

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def radialHeight {d : ℕ} (z : Index d → ℂ) : ℂ :=
  (phi z - z none * fiberQuadratic (ratio z)) / fiberDenominator (ratio z)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def fiberRadialField {d : ℕ} (z : Index d → ℂ) : Index d → ℂ
  | none => radialHeight z
  | some none => radialHeight z
  | some (some i) => ratio z i * (z none + radialHeight z)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fiberRadialField_time_zero {d : ℕ} (z : Index d → ℂ) :
    fiberRadialField z none - fiberRadialField z (some none) = 0 := sub_self _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem ratioRow_fiberRadialField {d : ℕ} (z : Index d → ℂ)
    (hY : z none ≠ 0) (i : Fin d) :
    ∑ b, ratioRow z i b * fiberRadialField z b = ratio z i := by
  simp [ratioRow, fiberRadialField, Fintype.sum_option]
  field_simp
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem phaseRow_fiberRadialField {d : ℕ} (z : Index d → ℂ)
    (hD : fiberDenominator (ratio z) ≠ 0) :
    ∑ b, phaseRow (ratio z) b * fiberRadialField z b = phi z := by
  simp only [Fintype.sum_option, phaseRow, fiberRadialField, one_mul]
  simp_rw [← mul_assoc, ← Finset.sum_mul]
  change -(fiberQuadratic (ratio z)) / 2 * radialHeight z +
    (radialHeight z + fiberQuadratic (ratio z) * (z none + radialHeight z)) = _
  unfold radialHeight
  have he : fiberDenominator (ratio z) = 1 + fiberQuadratic (ratio z) / 2 := rfl
  rw [he] at hD ⊢
  have h₂ : 2 + fiberQuadratic (ratio z) ≠ 0 := by
    intro h
    apply hD
    linear_combination h / 2
  field_simp [h₂]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fiberJacobian_fiberRadialField {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) (hD : fiberDenominator (ratio z) ≠ 0) :
    fiberJacobian w a z *ᵥ fiberRadialField z = fiberMap w a z := by
  funext i
  cases i with
  | none =>
    simp only [Matrix.mulVec, dotProduct, fiberJacobian, mul_assoc, ← Finset.mul_sum,
      phaseRow_fiberRadialField z hD, fiberMap]
    ring
  | some i =>
    simp only [Matrix.mulVec, dotProduct, fiberJacobian, mul_assoc, ← Finset.mul_sum,
      ratioRow_fiberRadialField z hY i, fiberMap]
    ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fderiv_fiberDefining_radial {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) (hD : fiberDenominator (ratio z) ≠ 0) :
    fderiv ℝ (fiberDefining w a) z (fiberRadialField z) = 2 * (fiberDefining w a z + 1) := by
  have hf (i : Option (Fin d)) :=
    (contDiffAt_fiberMap_complex w a z hY i).differentiableAt (by norm_num)
  have hd (i : Option (Fin d)) :
      fderiv ℝ (fun q => ‖fiberMap w a q i‖ ^ 2) z (fiberRadialField z) =
        2 * ‖fiberMap w a z i‖ ^ 2 := by
    rw [(hf i |>.hasFDerivAt.restrictScalars ℝ).norm_sq.fderiv]
    simp only [add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, two_smul]
    change inner ℝ (fiberMap w a z i)
      (fderiv ℂ (fun q => fiberMap w a q i) z (fiberRadialField z)) +
      inner ℝ (fiberMap w a z i)
      (fderiv ℂ (fun q => fiberMap w a q i) z (fiberRadialField z)) = _
    rw [fderiv_fiberMap w a z _ hY i, congrFun (fiberJacobian_fiberRadialField w a z hY hD) i]
    simp [] ; ring
  unfold fiberDefining
  rw [fderiv_sub_const, fderiv_fun_sum]
  · simp only [sum_apply, hd, ← Finset.mul_sum]
    ring
  · intro i _
    exact ((hf i).restrictScalars ℝ).norm_sq ℂ

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem radial_transverse_coefficient {d : ℕ} (a : ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) (hr : fiberDefining (1 / 10) a z ≤ 0) :
    1 ≤ fderiv ℝ (fiberDefining (1 / 10) a) z (fiberRadialField z) +
      (fiberDefining (1 / 10) a z) ^ 2 := by
  rw [fderiv_fiberDefining_radial _ _ _ hY (fiberDenominator_ne_zero_on_fiber a z hr)]
  nlinarith [sq_nonneg (fiberDefining (1 / 10) a z + 1)]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffAt_radialHeight {d : ℕ} (z : Index d → ℂ)
    (hY : z none ≠ 0) (hD : fiberDenominator (ratio z) ≠ 0) :
    ContDiffAt ℝ ⊤ (radialHeight : (Index d → ℂ) → ℂ) z := by
  have hQ : ContDiffAt ℝ ⊤ (fun q => fiberQuadratic (ratio q)) z := by
    apply ContDiffAt.sum
    intro i _
    exact (contDiffAt_ratio z hY i).mul (contDiffAt_ratio z hY i)
  have hYf : ContDiffAt ℝ ⊤ (fun q : Index d → ℂ => q none) z := by fun_prop
  have hDf : ContDiffAt ℝ ⊤ (fun q => fiberDenominator (ratio q)) z := by
    exact contDiffAt_const.add (hQ.div_const 2)
  have hN : ContDiffAt ℝ ⊤ (fun q => phi q - q none * fiberQuadratic (ratio q)) z :=
    (contDiffAt_phi_real z hY).sub (hYf.mul hQ)
  simpa only [radialHeight, div_eq_mul_inv, Pi.inv_apply] using! hN.mul (hDf.inv hD)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffAt_fiberRadialField {d : ℕ} (z : Index d → ℂ)
    (hY : z none ≠ 0) (hD : fiberDenominator (ratio z) ≠ 0) :
    ContDiffAt ℝ ⊤ (fiberRadialField : (Index d → ℂ) → Index d → ℂ) z := by
  apply contDiffAt_pi.mpr
  intro i
  cases i with
  | none => exact contDiffAt_radialHeight z hY hD
  | some i =>
    cases i with
    | none => exact contDiffAt_radialHeight z hY hD
    | some i =>
      have hYf : ContDiffAt ℝ ⊤ (fun q : Index d → ℂ => q none) z := by fun_prop
      exact (contDiffAt_ratio z hY i).mul (hYf.add (contDiffAt_radialHeight z hY hD))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem radialHeight_norm_le {d : ℕ} (a : ℝ) (z : Index d → ℂ)
    (ha : 0 < a) (hay : a ≤ ‖z none‖) (hr : fiberDefining (1 / 10) a z ≤ 0) :
    ‖radialHeight z‖ ≤ ‖z none‖ := by
  have hQ := (norm_fiberQuadratic_le (ratio z)).trans (fiber_ratio_bound (1 / 10) a z (by norm_num) hr)
  have hP := fiber_phase_norm_le a ha z hr
  have hD := fiberDenominator_norm_lower a z hr
  have hDpos : 0 < ‖fiberDenominator (ratio z)‖ := by linarith
  unfold radialHeight
  rw [norm_div, div_le_iff₀ hDpos]
  calc
    ‖phi z - z none * fiberQuadratic (ratio z)‖ ≤
        ‖phi z‖ + ‖z none‖ * ‖fiberQuadratic (ratio z)‖ := by
      simpa only [norm_mul] using norm_sub_le (phi z) (z none * fiberQuadratic (ratio z))
    _ ≤ a / 10 + ‖z none‖ * (1 / 10 : ℝ) ^ 2 := add_le_add hP (mul_le_mul_of_nonneg_left hQ (norm_nonneg _))
    _ ≤ ‖z none‖ * ‖fiberDenominator (ratio z)‖ := by
      nlinarith [mul_le_mul_of_nonneg_left hD (norm_nonneg (z none))]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fiberRadialField_norm_le {d : ℕ} (a : ℝ) (z : Index d → ℂ)
    (ha : 0 < a) (hay : a ≤ ‖z none‖) (hr : fiberDefining (1 / 10) a z ≤ 0) :
    ‖fiberRadialField z‖ ≤ 2 * ‖z none‖ := by
  have hH := radialHeight_norm_le a z ha hay hr
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 2 * ‖z none‖)).mpr
  intro i
  cases i with
  | none => exact hH.trans (by nlinarith [norm_nonneg (z none)])
  | some i =>
    cases i with
    | none => exact hH.trans (by nlinarith [norm_nonneg (z none)])
    | some i =>
      change ‖ratio z i * (z none + radialHeight z)‖ ≤ _
      rw [norm_mul]
      calc
        _ ≤ 1 * (‖z none‖ + ‖radialHeight z‖) :=
          mul_le_mul (fiber_ratio_coordinate_le_one a z hr i) (norm_add_le _ _)
            (norm_nonneg _) (by norm_num)
        _ ≤ _ := by linarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fiberRadialField_norm_le_on_time_strip {d : ℕ} (a : ℝ) (z : Index d → ℂ)
    (ha : 0 < a) (hr : fiberDefining (1 / 10) a z ≤ 0)
    (ht : a ≤ ‖imaginaryTime z‖) (ht' : ‖imaginaryTime z‖ ≤ 4) :
    ‖fiberRadialField z‖ ≤ 24 := by
  have hb := fiberRadialField_norm_le a z ha (fiber_height_ge_scale a ha z hr ht) hr
  have hy := fiber_height_le_time a ha z hr ht
  linarith

end OAI.Analysis.Calculus.Current
end
end WrapFile0432

noncomputable section WrapFile0438
noncomputable section
namespace OAI.Analysis.Calculus.Current

open OAI.Analysis.Calculus.Quaternion Set Metric
open scoped Matrix Matrix.Norms.Elementwise

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def admissibleRatios (d : ℕ) : Set (Fin d → ℂ) :=
  {W | (∑ i, ‖W i‖ ^ 2) ≤ (1 / 10 : ℝ) ^ 2}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem isCompact_admissibleRatios (d : ℕ) : IsCompact (admissibleRatios d) := by
  have hc : IsClosed (admissibleRatios d) := isClosed_le (by fun_prop) continuous_const
  apply (isCompact_closedBall (0 : Fin d → ℂ) 1).of_isClosed_subset hc
  intro W hW
  simp only [mem_closedBall, dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  have hi : ‖W i‖ ^ 2 ≤ ∑ j, ‖W j‖ ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg ‖W j‖) (Finset.mem_univ i)
  change (∑ j, ‖W j‖ ^ 2) ≤ (1 / 10 : ℝ) ^ 2 at hW
  nlinarith [norm_nonneg (W i)]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem admissibleRatios_nonempty (d : ℕ) : (admissibleRatios d).Nonempty := by
  exact ⟨0, by simp [admissibleRatios]⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def modelFiberPoint {d : ℕ} (W : Fin d → ℂ) : Index d → ℂ
  | none => 1
  | some none => 0
  | some (some i) => W i

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem ratio_modelFiberPoint {d : ℕ} (W : Fin d → ℂ) : ratio (modelFiberPoint W) = W := by
  funext i
  simp [ratio, modelFiberPoint]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def baseFiberJacobian {d : ℕ} (W : Fin d → ℂ) : Matrix (Option (Fin d)) (Index d) OAI.Analysis.Calculus.Quaternion.Q :=
  quaternionFiberJacobian 1 10 (modelFiberPoint W)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def fiberSpatialLift {d : ℕ} (v : Option (Fin d) → OAI.Analysis.Calculus.Quaternion.Q) : Index d → OAI.Analysis.Calculus.Quaternion.Q
  | none => v none
  | some none => v none
  | some (some i) => v (some i)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fiberSpatialLift_injective (d : ℕ) : Function.Injective (fiberSpatialLift (d := d)) := by
  intro v w h
  funext i
  cases i with
  | none => exact congrFun h none
  | some i => exact congrFun h (some (some i))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fiberSpatialLift_smul {d : ℕ} (r : ℝ) (v : Option (Fin d) → OAI.Analysis.Calculus.Quaternion.Q) :
    fiberSpatialLift (r • v) = r • fiberSpatialLift v := by
  funext b
  cases b with
  | none => rfl
  | some b => cases b <;> rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_fiberSpatialLift (d : ℕ) : Continuous (fiberSpatialLift (d := d)) := by
  apply continuous_pi
  intro b
  cases b with
  | none => exact continuous_apply none
  | some b => cases b <;> exact continuous_apply _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_baseFiberJacobian (d : ℕ) : Continuous (baseFiberJacobian (d := d)) := by
  classical
  apply continuous_pi
  intro i
  apply continuous_pi
  intro b
  apply contDiff_complexK.continuous.comp
  cases i with
  | none =>
    cases b with
    | none => simp [fiberJacobian,
        phaseRow, ratio_modelFiberPoint]; fun_prop
    | some b => cases b <;>
        simp [fiberJacobian,
          phaseRow, ratio_modelFiberPoint] <;> fun_prop
  | some i =>
    cases b with
    | none => simp [fiberJacobian,
        ratioRow, ratio_modelFiberPoint, modelFiberPoint]; fun_prop
    | some b => cases b <;>
        simp [fiberJacobian,
          ratioRow, modelFiberPoint] <;> fun_prop

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem baseFiberJacobian_spatial_injective {d : ℕ} (W : Fin d → ℂ)
    (hW : W ∈ admissibleRatios d) (v : Option (Fin d) → OAI.Analysis.Calculus.Quaternion.Q)
    (hv : baseFiberJacobian W *ᵥ fiberSpatialLift v = 0) : v = 0 := by
  have hD : fiberDenominator W ≠ 0 := fiberDenominator_ne_zero W (by
    change (∑ i, ‖W i‖ ^ 2) ≤ (1 / 10 : ℝ) ^ 2 at hW
    linarith)
  have hz := quaternionFiberJacobian_spatial_injective 1 10 (modelFiberPoint W)
    (fiberSpatialLift v) (by norm_num) (by norm_num) (by simp [modelFiberPoint])
    (by simpa [ratio_modelFiberPoint] using hD) rfl hv
  apply fiberSpatialLift_injective d
  have hzero : fiberSpatialLift (0 : Option (Fin d) → OAI.Analysis.Calculus.Quaternion.Q) = 0 := by
    funext b
    cases b with
    | none => rfl
    | some b => cases b <;> rfl
  rw [hzero]
  exact hz

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem baseFiberJacobian_uniform_lower (d : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ W ∈ admissibleRatios d, ∀ v : Option (Fin d) → OAI.Analysis.Calculus.Quaternion.Q,
      c * ‖v‖ ^ 2 ≤ ‖baseFiberJacobian W *ᵥ fiberSpatialLift v‖ ^ 2 := by
  have hs : (sphere (0 : Option (Fin d) → OAI.Analysis.Calculus.Quaternion.Q) 1).Nonempty :=
    ⟨fun _ => 1, by simp []⟩
  apply OAI.Analysis.PDE.Dirichlet.uniform_positive_quadratic_lower
    (isCompact_admissibleRatios d) (admissibleRatios_nonempty d) hs
    (fun W v => ‖baseFiberJacobian W *ᵥ fiberSpatialLift v‖ ^ 2)
  · have hJ := continuous_baseFiberJacobian d
    have hv := continuous_fiberSpatialLift d
    apply Continuous.continuousOn
    fun_prop
  · intro W hW v hv
    apply sq_pos_of_pos
    apply norm_pos_iff.mpr
    exact fun h => hv (baseFiberJacobian_spatial_injective W hW v h)
  · intro W hW r v
    simp [fiberSpatialLift_smul, Matrix.mulVec_smul, norm_smul, mul_pow]

end OAI.Analysis.Calculus.Current
end
end WrapFile0438

noncomputable section WrapFile0433
noncomputable section
namespace OAI.Analysis.Calculus.Current

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem ratio_smul_real {d : ℕ} (c : ℝ) (hc : c ≠ 0) (z : Index d → ℂ) :
    ratio (c • z) = ratio z := by
  funext i
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  simp [ratio, Complex.real_smul, mul_div_mul_left _ _ hc']

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem phi_smul_real {d : ℕ} (c : ℝ) (hc : c ≠ 0) (z : Index d → ℂ) :
    phi (c • z) = c • phi z := by
  have h := fiberDenominator_mul_height (c • z)
  rw [ratio_smul_real c hc z] at h
  have h' := fiberDenominator_mul_height z
  simp only [Pi.smul_apply, Complex.real_smul] at h ⊢
  linear_combination -h + (c : ℂ) * h'

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem radialHeight_smul_real {d : ℕ} (c : ℝ) (hc : c ≠ 0) (z : Index d → ℂ) :
    radialHeight (c • z) = c • radialHeight z := by
  unfold radialHeight
  rw [ratio_smul_real c hc z, phi_smul_real c hc z]
  simp only [Pi.smul_apply, Complex.real_smul]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fiberRadialField_smul_real {d : ℕ} (c : ℝ) (hc : c ≠ 0) (z : Index d → ℂ) :
    fiberRadialField (c • z) = c • fiberRadialField z := by
  funext i
  cases i with
  | none => exact radialHeight_smul_real c hc z
  | some i =>
    cases i with
    | none => exact radialHeight_smul_real c hc z
    | some i =>
      simp only [fiberRadialField, ratio_smul_real c hc z,
        radialHeight_smul_real c hc z, Pi.smul_apply, Complex.real_smul]
      ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem homogeneous_one_fderiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (c : ℝ) (hc : c ≠ 0) (x : E)
    (hhom : ∀ q, f (c • q) = c • f q)
    (hf : DifferentiableAt ℝ f x) (hfc : DifferentiableAt ℝ f (c • x)) :
    fderiv ℝ f (c • x) = fderiv ℝ f x := by
  have hl := hfc.hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul c)
  have hr : HasFDerivAt (fun q => f (c • q)) (c • fderiv ℝ f x) x := by
    simpa only [hhom, Pi.smul_def] using! hf.hasFDerivAt.const_smul c
  have he := hl.unique hr
  ext v
  have hev := congrArg (fun L : E →L[ℝ] F => L v) he
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, map_smul] at hev
  have := congrArg (fun w : F => c⁻¹ • w) hev
  simpa only [inv_smul_smul₀ hc] using this

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fiberRadialField_fderiv_smul {d : ℕ} (c : ℝ) (hc : c ≠ 0)
    (z : Index d → ℂ) (hY : z none ≠ 0) (hD : fiberDenominator (ratio z) ≠ 0) :
    fderiv ℝ (fiberRadialField : (Index d → ℂ) → Index d → ℂ) (c • z) =
      fderiv ℝ fiberRadialField z := by
  apply homogeneous_one_fderiv _ c hc z (fiberRadialField_smul_real c hc)
  · exact (contDiffAt_fiberRadialField z hY hD).differentiableAt (by norm_num)
  · apply (contDiffAt_fiberRadialField (c • z) _ _).differentiableAt (by norm_num)
    · intro hz
      have hh := congrArg norm hz
      simp only [Pi.smul_apply, norm_smul, norm_zero] at hh
      exact (mul_ne_zero (norm_ne_zero_iff.mpr hc) (norm_ne_zero_iff.mpr hY)) hh
    · simpa only [ratio_smul_real c hc z] using hD

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fiber_norm_eq_height {d : ℕ} (a : ℝ) (z : Index d → ℂ)
    (ha : 0 < a) (hay : a ≤ ‖z none‖) (hr : fiberDefining (1 / 10) a z ≤ 0) :
    ‖z‖ = ‖z none‖ := by
  have hY : z none ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt (ha.trans_le hay))
  have hQ := (norm_fiberQuadratic_le (ratio z)).trans
    (fiber_ratio_bound (1 / 10) a z (by norm_num) hr)
  have hP := fiber_phase_norm_le a ha z hr
  have hS : z (some none) = phi z - z none * fiberQuadratic (ratio z) / 2 := by
    have h := fiberDenominator_mul_height z
    unfold fiberDenominator at h
    linear_combination h
  apply le_antisymm _ (norm_le_pi_norm z none)
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  cases i with
  | none => exact le_rfl
  | some i =>
    cases i with
    | none =>
      rw [hS]
      calc
        _ ≤ ‖phi z‖ + ‖z none‖ * ‖fiberQuadratic (ratio z)‖ / 2 := by
          convert norm_sub_le (phi z) (z none * fiberQuadratic (ratio z) / 2) using 1 ;
            simp []
        _ ≤ a / 10 + ‖z none‖ * (1 / 10 : ℝ) ^ 2 / 2 := by
          gcongr
        _ ≤ ‖z none‖ := by nlinarith [norm_nonneg (z none)]
    | some i =>
      have he : z (some (some i)) = ratio z i * z none := by simp [ratio, hY]
      rw [he, norm_mul]
      exact (mul_le_mul_of_nonneg_right (fiber_ratio_coordinate_le_one a z hr i)
        (norm_nonneg _)).trans_eq (one_mul _)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def normalizedRadialSet (d : ℕ) : Set (Index d → ℂ) :=
  {z | ‖z‖ ≤ 1 ∧ ‖z none‖ = 1 ∧ (∑ i : Fin d, ‖z (some (some i))‖ ^ 2) ≤ (1 / 10 : ℝ) ^ 2}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem isCompact_normalizedRadialSet (d : ℕ) : IsCompact (normalizedRadialSet d) := by
  have hp : Continuous (fun z : Index d → ℂ => ∑ i : Fin d, ‖z (some (some i))‖ ^ 2) := by fun_prop
  have hc : IsClosed (normalizedRadialSet d) := by
    unfold normalizedRadialSet
    simp only [Set.ofPred_and]
    apply IsClosed.inter (isClosed_le continuous_norm continuous_const)
    exact (isClosed_eq (continuous_apply none |>.norm) continuous_const).inter
      (isClosed_le hp continuous_const)
  apply (isCompact_closedBall (0 : Index d → ℂ) 1).of_isClosed_subset hc
  intro z hz
  simpa only [Metric.mem_closedBall, dist_zero_right] using hz.1

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem normalizedRadialSet_domain {d : ℕ} {z : Index d → ℂ}
    (hz : z ∈ normalizedRadialSet d) : z none ≠ 0 ∧ fiberDenominator (ratio z) ≠ 0 := by
  have hY : z none ≠ 0 := by
    intro h
    have := hz.2.1
    simp [h] at this
  refine ⟨hY, fiberDenominator_ne_zero _ ?_⟩
  have hs : (∑ i : Fin d, ‖ratio z i‖ ^ 2) = ∑ i : Fin d, ‖z (some (some i))‖ ^ 2 := by
    simp [ratio, hz.2.1]
  rw [hs]
  exact lt_of_le_of_lt hz.2.2 (by norm_num)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem normalize_mem_radialSet {d : ℕ} (a : ℝ) (z : Index d → ℂ)
    (ha : 0 < a) (hay : a ≤ ‖z none‖) (hr : fiberDefining (1 / 10) a z ≤ 0) :
    ‖z none‖⁻¹ • z ∈ normalizedRadialSet d := by
  have hy : 0 < ‖z none‖ := ha.trans_le hay
  have hc : ‖z none‖⁻¹ ≠ 0 := inv_ne_zero hy.ne'
  refine ⟨?_, ?_, ?_⟩
  · simp [norm_smul, fiber_norm_eq_height a z ha hay hr, hy.ne']
  · simp [Pi.smul_apply, hy.ne']
  · have hb := fiber_ratio_bound (1 / 10) a z (by norm_num) hr
    have hi (i : Fin d) : ‖(‖z none‖⁻¹ • z) (some (some i))‖ = ‖ratio z i‖ := by
      simp [Pi.smul_apply, ratio, div_eq_mul_inv, mul_comm]
    simpa only [hi] using hb

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fiberRadialField_fderiv_uniform_bound (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : ℝ) (z : Index d → ℂ),
      0 < a → a ≤ ‖z none‖ → fiberDefining (1 / 10) a z ≤ 0 →
      ‖fderiv ℝ (fiberRadialField : (Index d → ℂ) → Index d → ℂ) z‖ ≤ C := by
  have hcont : ContinuousOn
      (fun z => ‖fderiv ℝ (fiberRadialField : (Index d → ℂ) → Index d → ℂ) z‖)
      (normalizedRadialSet d) := by
    intro z hz
    obtain ⟨hY, hD⟩ := normalizedRadialSet_domain hz
    exact ((contDiffAt_fiberRadialField z hY hD).continuousAt_fderiv (by norm_num)).norm.continuousWithinAt
  obtain ⟨B, hB⟩ := (isCompact_normalizedRadialSet d).exists_bound_of_continuousOn hcont
  refine ⟨|B| + 1, by positivity, ?_⟩
  intro a z ha hay hr
  have hy : 0 < ‖z none‖ := ha.trans_le hay
  have hY := norm_ne_zero_iff.mp hy.ne'
  have hz := normalize_mem_radialSet a z ha hay hr
  have hb := hB _ hz
  rw [fiberRadialField_fderiv_smul _ (inv_ne_zero hy.ne') z hY
    (fiberDenominator_ne_zero_on_fiber a z hr)] at hb
  exact (le_abs_self _).trans (hb.trans (by linarith [le_abs_self B]))

end OAI.Analysis.Calculus.Current
end
end WrapFile0433

noncomputable section WrapFile0439
noncomputable section
namespace OAI.Analysis.Calculus.Current

open OAI.Analysis.Calculus.Quaternion
open scoped Matrix Matrix.Norms.Elementwise

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def fiberRowScale {d : ℕ} (a : ℝ) (z : Index d → ℂ) : Option (Fin d) → ℂ
  | none => (a : ℂ) / 10
  | some _ => z none / 10

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem baseFiberJacobian_entry {d : ℕ} (a : ℝ) (ha : a ≠ 0)
    (z : Index d → ℂ) (hY : z none ≠ 0) (i : Option (Fin d)) (b : Index d) :
    baseFiberJacobian (ratio z) i b = complexK (fiberRowScale a z i) *
      quaternionFiberJacobian (1 / 10) a z i b := by
  classical
  change complexK (fiberJacobian 1 10 (modelFiberPoint (ratio z)) i b) =
    complexK (fiberRowScale a z i) * complexK (fiberJacobian (1 / 10) a z i b)
  rw [← map_mul]
  congr 1
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  cases i with
  | none => simp [fiberJacobian, fiberRowScale, ratio_modelFiberPoint]; field_simp
  | some i =>
    cases b with
    | none => simp [fiberJacobian, fiberRowScale, ratioRow, ratio_modelFiberPoint, modelFiberPoint]; field_simp
    | some b =>
      cases b with
      | none => simp [fiberJacobian, fiberRowScale, ratioRow]
      | some j => by_cases hji : j = i <;>
          simp [fiberJacobian, fiberRowScale, ratioRow, modelFiberPoint, hji] ; field_simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem baseFiberJacobian_mulVec {d : ℕ} (a : ℝ) (ha : a ≠ 0)
    (z : Index d → ℂ) (hY : z none ≠ 0) (v : Index d → OAI.Analysis.Calculus.Quaternion.Q) :
    baseFiberJacobian (ratio z) *ᵥ v = fun i => complexK (fiberRowScale a z i) *
      (quaternionFiberJacobian (1 / 10) a z *ᵥ v) i := by
  funext i
  simp only [Matrix.mulVec, dotProduct, baseFiberJacobian_entry a ha z hY]
  simp only [Finset.mul_sum, mul_assoc]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem baseFiberJacobian_mulVec_norm_le {d : ℕ} (a : ℝ) (ha : 0 < a)
    (z : Index d → ℂ) (hay : a ≤ ‖z none‖) (v : Index d → OAI.Analysis.Calculus.Quaternion.Q) :
    ‖baseFiberJacobian (ratio z) *ᵥ v‖ ≤ (‖z none‖ / 10) *
      ‖quaternionFiberJacobian (1 / 10) a z *ᵥ v‖ := by
  have hY : z none ≠ 0 := norm_pos_iff.mp (ha.trans_le hay)
  rw [baseFiberJacobian_mulVec a ha.ne' z hY]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [norm_mul, complexK_norm]
  have hs : ‖fiberRowScale a z i‖ ≤ ‖z none‖ / 10 := by
    cases i with
    | none => simpa [fiberRowScale, norm_div, abs_of_pos ha] using
        div_le_div_of_nonneg_right hay (by norm_num : (0 : ℝ) ≤ 10)
    | some i => simp [fiberRowScale]
  exact mul_le_mul hs (norm_le_pi_norm _ i) (norm_nonneg _) (by positivity)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem pi_norm_sq_le_sum {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    (v : ι → E) : ‖v‖ ^ 2 ≤ ∑ i, ‖v i‖ ^ 2 := by
  have hs : 0 ≤ ∑ i, ‖v i‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hn : ‖v‖ ≤ Real.sqrt (∑ i, ‖v i‖ ^ 2) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro i
    have hi : ‖v i‖ ^ 2 ≤ ∑ j, ‖v j‖ ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg ‖v j‖) (Finset.mem_univ i)
    nlinarith [Real.sq_sqrt hs, Real.sqrt_nonneg (∑ i, ‖v i‖ ^ 2), norm_nonneg (v i)]
  nlinarith [Real.sq_sqrt hs, norm_nonneg v]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fiberHessian_form_lower_jacobian {d : ℕ} (a : ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) (v : Index d → OAI.Analysis.Calculus.Quaternion.Q) :
    4 * ‖quaternionFiberJacobian (1 / 10) a z *ᵥ v‖ ^ 2 ≤
      (star v ⬝ᵥ (fiberHessian (1 / 10) a z *ᵥ v)).re := by
  rw [fiberHessian_factorization _ _ _ hY, Matrix.smul_mulVec, dotProduct_smul,
    Quaternion.re_smul, smul_eq_mul, OAI.Analysis.Calculus.Quaternion.quaternionGram_quadratic]
  have h := pi_norm_sq_le_sum (quaternionFiberJacobian (1 / 10) a z *ᵥ v)
  simp only [Quaternion.normSq_eq_norm_mul_self, ← pow_two]
  linarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fiberHessian_uniform_weighted_lower (d : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (a : ℝ) (z : Index d → ℂ), 0 < a → a ≤ ‖z none‖ →
      fiberDefining (1 / 10) a z ≤ 0 → ∀ v : Option (Fin d) → OAI.Analysis.Calculus.Quaternion.Q,
      c * ‖v‖ ^ 2 ≤ ‖z none‖ ^ 2 *
        (star (fiberSpatialLift v) ⬝ᵥ (fiberHessian (1 / 10) a z *ᵥ fiberSpatialLift v)).re := by
  obtain ⟨c, hc, hbase⟩ := baseFiberJacobian_uniform_lower d
  refine ⟨400 * c, by positivity, ?_⟩
  intro a z ha hay hr v
  have hW : ratio z ∈ admissibleRatios d := fiber_ratio_bound (1 / 10) a z (by norm_num) hr
  have h₁ := hbase (ratio z) hW v
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) (baseFiberJacobian_mulVec_norm_le a ha z hay (fiberSpatialLift v)) 2
  have h₃ := fiberHessian_form_lower_jacobian a z (norm_pos_iff.mp (ha.trans_le hay)) (fiberSpatialLift v)
  have h₄ := mul_le_mul_of_nonneg_left h₃ (sq_nonneg ‖z none‖)
  nlinarith

end OAI.Analysis.Calculus.Current
end
end WrapFile0439

noncomputable section WrapFile0434
noncomputable section
namespace OAI.Analysis.Calculus.Current

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def physicalLift (d : ℕ) : (Option (Fin d) → ℂ) →L[ℝ] (Index d → ℂ) :=
  ContinuousLinearMap.pi fun b => match b with
    | none => (Real.sqrt 2)⁻¹ • ContinuousLinearMap.proj none
    | some none => (Real.sqrt 2)⁻¹ • ContinuousLinearMap.proj none
    | some (some i) => ContinuousLinearMap.proj (some i)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def physicalProjection (d : ℕ) : (Index d → ℂ) →L[ℝ] (Option (Fin d) → ℂ) :=
  ContinuousLinearMap.pi fun b => match b with
    | none => Real.sqrt 2 • ContinuousLinearMap.proj none
    | some i => ContinuousLinearMap.proj (some (some i))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def physicalTimeOffset {d : ℕ} (τ : ℂ) : Index d → ℂ
  | none => (Real.sqrt 2)⁻¹ • τ
  | some none => -(Real.sqrt 2)⁻¹ • τ
  | some (some _) => 0

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def physicalEmbedding {d : ℕ} (τ : ℂ) (q : Option (Fin d) → ℂ) : Index d → ℂ :=
  physicalLift d q + physicalTimeOffset τ

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def physicalFiberDefining {d : ℕ} (w a : ℝ) (τ : ℂ) (q : Option (Fin d) → ℂ) : ℝ :=
  fiberDefining w a (physicalEmbedding τ q)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def physicalRadialField {d : ℕ} (τ : ℂ) (q : Option (Fin d) → ℂ) : Option (Fin d) → ℂ :=
  physicalProjection d (fiberRadialField (physicalEmbedding τ q))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem imaginaryTime_physicalEmbedding {d : ℕ} (τ : ℂ) (q : Option (Fin d) → ℂ) :
    imaginaryTime (physicalEmbedding τ q) = τ := by
  have hs : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hs0 : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  simp only [imaginaryTime, physicalEmbedding, physicalLift, physicalTimeOffset,
    ContinuousLinearMap.pi_apply, smul_apply, ContinuousLinearMap.proj_apply,
    Pi.add_apply, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_neg]
  field_simp
  linear_combination -τ * hs

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasFDerivAt_physicalEmbedding {d : ℕ} (τ : ℂ) (q : Option (Fin d) → ℂ) :
    HasFDerivAt (physicalEmbedding τ) (physicalLift d) q :=
  (physicalLift d).hasFDerivAt.add_const _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_physicalEmbedding {d : ℕ} (τ : ℂ) :
    ContDiff ℝ ⊤ (physicalEmbedding (d := d) τ) :=
  (physicalLift d).contDiff.add contDiff_const

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalLift_physicalRadialField {d : ℕ} (τ : ℂ) (q : Option (Fin d) → ℂ) :
    physicalLift d (physicalRadialField τ q) = fiberRadialField (physicalEmbedding τ q) := by
  have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  funext b
  cases b with
  | none => simp [physicalLift, physicalProjection, physicalRadialField, hs]
  | some b =>
    cases b with
    | none => simp [physicalLift, physicalProjection, physicalRadialField, fiberRadialField, hs]
    | some i => rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fderiv_physicalFiberDefining_radial {d : ℕ} (w a : ℝ) (τ : ℂ)
    (q : Option (Fin d) → ℂ) (hY : physicalEmbedding τ q none ≠ 0)
    (hD : fiberDenominator (ratio (physicalEmbedding τ q)) ≠ 0) :
    fderiv ℝ (physicalFiberDefining w a τ) q (physicalRadialField τ q) =
      2 * (physicalFiberDefining w a τ q + 1) := by
  have hr := (contDiffAt_fiberDefining w a (physicalEmbedding τ q) hY).differentiableAt (by norm_num)
  have he := hasFDerivAt_physicalEmbedding τ q
  have hh := hr.hasFDerivAt.comp q he
  rw [show physicalFiberDefining w a τ = fiberDefining w a ∘ physicalEmbedding τ from rfl,
    hh.fderiv]
  simpa only [ContinuousLinearMap.comp_apply, physicalLift_physicalRadialField,
    Function.comp_apply] using fderiv_fiberDefining_radial w a (physicalEmbedding τ q) hY hD

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physical_radial_transverse_coefficient {d : ℕ} (a : ℝ) (τ : ℂ)
    (q : Option (Fin d) → ℂ) (hY : physicalEmbedding τ q none ≠ 0)
    (hr : physicalFiberDefining (1 / 10) a τ q ≤ 0) :
    1 ≤ fderiv ℝ (physicalFiberDefining (1 / 10) a τ) q (physicalRadialField τ q) +
      (physicalFiberDefining (1 / 10) a τ q) ^ 2 := by
  rw [fderiv_physicalFiberDefining_radial _ _ _ _ hY
    (fiberDenominator_ne_zero_on_fiber _ _ hr)]
  nlinarith [sq_nonneg (physicalFiberDefining (1 / 10) a τ q + 1)]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffAt_physicalRadialField {d : ℕ} (τ : ℂ) (q : Option (Fin d) → ℂ)
    (hY : physicalEmbedding τ q none ≠ 0)
    (hD : fiberDenominator (ratio (physicalEmbedding τ q)) ≠ 0) :
    ContDiffAt ℝ ⊤ (physicalRadialField τ) q :=
  (physicalProjection d).contDiff.contDiffAt.comp q
    ((contDiffAt_fiberRadialField _ hY hD).comp q (contDiff_physicalEmbedding τ).contDiffAt)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffAt_physicalFiberDefining {d : ℕ} (w a : ℝ) (τ : ℂ)
    (q : Option (Fin d) → ℂ) (hY : physicalEmbedding τ q none ≠ 0) :
    ContDiffAt ℝ ⊤ (physicalFiberDefining w a τ) q :=
  (contDiffAt_fiberDefining w a _ hY).comp q (contDiff_physicalEmbedding τ).contDiffAt

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalFiberDefining_ge_neg_one {d : ℕ} (w a : ℝ) (τ : ℂ)
    (q : Option (Fin d) → ℂ) : -1 ≤ physicalFiberDefining w a τ q := by
  have : 0 ≤ ∑ i, ‖fiberMap w a (physicalEmbedding τ q) i‖ ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  change -1 ≤ (∑ i, ‖fiberMap w a (physicalEmbedding τ q) i‖ ^ 2) - 1
  linarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalFiberDefining_regular_boundary {d : ℕ} (a : ℝ) (τ : ℂ)
    (q : Option (Fin d) → ℂ) (hY : physicalEmbedding τ q none ≠ 0)
    (hr : physicalFiberDefining (1 / 10) a τ q = 0) :
    fderiv ℝ (physicalFiberDefining (1 / 10) a τ) q ≠ 0 := by
  have hd := fderiv_physicalFiberDefining_radial (1 / 10) a τ q hY
    (fiberDenominator_ne_zero_on_fiber a (physicalEmbedding τ q) hr.le)
  intro hz
  rw [hz, zero_apply, hr] at hd
  norm_num at hd

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalLift_norm_le (d : ℕ) : ‖physicalLift d‖ ≤ 1 := by
  have hs : 1 ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  simp only [one_mul]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro b
  have h0 : ‖(Real.sqrt 2)⁻¹ • v none‖ ≤ ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (by positivity))]
    calc
      _ ≤ 1 * ‖v none‖ := mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hs) (norm_nonneg _)
      _ ≤ ‖v‖ := by simpa only [one_mul] using norm_le_pi_norm v none
  cases b with
  | none => exact h0
  | some b =>
    cases b with
    | none => exact h0
    | some i => exact norm_le_pi_norm v (some i)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalProjection_norm_le (d : ℕ) : ‖physicalProjection d‖ ≤ 2 := by
  have hs : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro v
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro b
  cases b with
  | none =>
    change ‖Real.sqrt 2 • v none‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul hs (norm_le_pi_norm v none) (norm_nonneg _) (by norm_num)
  | some i =>
    exact (norm_le_pi_norm v (some (some i))).trans (by nlinarith [norm_nonneg v])

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalRadialField_uniform_bounds (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : ℝ) (τ : ℂ) (q : Option (Fin d) → ℂ),
      0 < a → a ≤ ‖τ‖ → ‖τ‖ ≤ 4 → physicalFiberDefining (1 / 10) a τ q ≤ 0 →
      ‖physicalRadialField τ q‖ ≤ 48 ∧ ‖fderiv ℝ (physicalRadialField τ) q‖ ≤ C := by
  obtain ⟨B, hB, hb⟩ := fiberRadialField_fderiv_uniform_bound d
  refine ⟨2 * B, by positivity, ?_⟩
  intro a τ q ha ht ht' hr
  let z := physicalEmbedding τ q
  have htime : imaginaryTime z = τ := imaginaryTime_physicalEmbedding τ q
  have hay : a ≤ ‖z none‖ := fiber_height_ge_scale a ha z hr (by simpa only [htime] using ht)
  have hY : z none ≠ 0 := norm_ne_zero_iff.mp (ha.trans_le hay).ne'
  have hD := fiberDenominator_ne_zero_on_fiber a z hr
  have hnorm : ‖fiberRadialField z‖ ≤ 24 := fiberRadialField_norm_le_on_time_strip a z ha hr
    (by simpa only [htime] using ht) (by simpa only [htime] using ht')
  constructor
  · exact ((physicalProjection d).le_opNorm _).trans
      ((mul_le_mul (physicalProjection_norm_le d) hnorm (norm_nonneg _) (by norm_num)).trans_eq (by norm_num))
  · have hv := (contDiffAt_fiberRadialField z hY hD).differentiableAt (by norm_num)
    have hh := (physicalProjection d).hasFDerivAt.comp q
      (hv.hasFDerivAt.comp q (hasFDerivAt_physicalEmbedding τ q))
    change ‖fderiv ℝ (physicalProjection d ∘ fiberRadialField ∘ physicalEmbedding τ) q‖ ≤ 2 * B
    rw [hh.fderiv]
    calc
      _ ≤ ‖physicalProjection d‖ * (‖fderiv ℝ fiberRadialField z‖ * ‖physicalLift d‖) :=
        ((physicalProjection d).opNorm_comp_le _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ 2 * (B * 1) := by
        gcongr
        · exact physicalProjection_norm_le d
        · exact hb a z ha hay hr
        · exact physicalLift_norm_le d
      _ = _ := by ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalFiberDefining_fderiv_norm_lower {d : ℕ} (a : ℝ) (τ : ℂ)
    (q : Option (Fin d) → ℂ) (ha : 0 < a) (ht : a ≤ ‖τ‖) (ht' : ‖τ‖ ≤ 4)
    (hr : physicalFiberDefining (1 / 10) a τ q ≤ 0)
    (hr' : -(1 / 2 : ℝ) ≤ physicalFiberDefining (1 / 10) a τ q) :
    (1 / 48 : ℝ) ≤ ‖fderiv ℝ (physicalFiberDefining (1 / 10) a τ) q‖ := by
  have hy := fiber_height_ge_scale a ha (physicalEmbedding τ q) hr
    (by simpa only [imaginaryTime_physicalEmbedding] using ht)
  have hY : physicalEmbedding τ q none ≠ 0 := norm_ne_zero_iff.mp (ha.trans_le hy).ne'
  have hd := fderiv_physicalFiberDefining_radial (1 / 10) a τ q hY
    (fiberDenominator_ne_zero_on_fiber a _ hr)
  obtain ⟨C, hC, hb⟩ := physicalRadialField_uniform_bounds d
  have hv := (hb a τ q ha ht ht' hr).1
  have hn := (fderiv ℝ (physicalFiberDefining (1 / 10) a τ) q).le_opNorm (physicalRadialField τ q)
  rw [hd, Real.norm_eq_abs, abs_of_nonneg (by linarith)] at hn
  have hm := mul_le_mul_of_nonneg_left hv
    (norm_nonneg (fderiv ℝ (physicalFiberDefining (1 / 10) a τ) q))
  nlinarith

end OAI.Analysis.Calculus.Current
end
end WrapFile0434

noncomputable section WrapFile0440
noncomputable section
namespace OAI.Analysis.Calculus.Current

open OAI.Analysis.Calculus.Quaternion
open scoped Matrix Matrix.Norms.Elementwise

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def fiberSpatialForm {d : ℕ} (a : ℝ) (z : Index d → ℂ)
    (v : Option (Fin d) → OAI.Analysis.Calculus.Quaternion.Q) : ℝ :=
  (star (fiberSpatialLift v) ⬝ᵥ
    (fiberHessian (1 / 10) a z *ᵥ fiberSpatialLift v)).re

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fiberHessian_uniform_spatial_lower (d : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (a : ℝ) (z : Index d → ℂ), 0 < a →
      fiberDefining (1 / 10) a z ≤ 0 → a ≤ ‖imaginaryTime z‖ → ‖imaginaryTime z‖ ≤ 4 →
      ∀ v : Option (Fin d) → OAI.Analysis.Calculus.Quaternion.Q, c * ‖v‖ ^ 2 ≤ fiberSpatialForm a z v := by
  obtain ⟨c, hc, hbound⟩ := fiberHessian_uniform_weighted_lower d
  refine ⟨c / 144, by positivity, ?_⟩
  intro a z ha hr ht ht4 v
  have hay := fiber_height_ge_scale a ha z hr ht
  have hy : ‖z none‖ ≤ 12 := (fiber_height_le_time a ha z hr ht).trans (by linarith)
  have hY : z none ≠ 0 := norm_pos_iff.mp (ha.trans_le hay)
  have hn := fiberHessian_nonneg (1 / 10) a z hY (fiberSpatialLift v)
  have hw := hbound a z ha hay hr v
  have hs : ‖z none‖ ^ 2 ≤ 144 := by nlinarith [norm_nonneg (z none)]
  have hm := mul_le_mul_of_nonneg_right hs hn
  change c / 144 * ‖v‖ ^ 2 ≤ _
  dsimp [fiberSpatialForm]
  nlinarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fiberHessian_small_time_spatial_lower (d : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (a : ℝ) (z : Index d → ℂ), 0 < a →
      fiberDefining (1 / 10) a z ≤ 0 → a ≤ ‖imaginaryTime z‖ → ‖imaginaryTime z‖ ≤ 4 * a →
      ∀ v : Option (Fin d) → OAI.Analysis.Calculus.Quaternion.Q, (c / a ^ 2) * ‖v‖ ^ 2 ≤ fiberSpatialForm a z v := by
  obtain ⟨c, hc, hbound⟩ := fiberHessian_uniform_weighted_lower d
  refine ⟨c / 144, by positivity, ?_⟩
  intro a z ha hr ht ht4 v
  have hay := fiber_height_ge_scale a ha z hr ht
  have hy : ‖z none‖ ≤ 12 * a := (fiber_height_le_time a ha z hr ht).trans (by linarith)
  have hY : z none ≠ 0 := norm_pos_iff.mp (ha.trans_le hay)
  have hn := fiberHessian_nonneg (1 / 10) a z hY (fiberSpatialLift v)
  have hw := hbound a z ha hay hr v
  have hs : ‖z none‖ ^ 2 ≤ 144 * a ^ 2 := by nlinarith [norm_nonneg (z none)]
  have hm := mul_le_mul_of_nonneg_right hs hn
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (sq_pos_of_pos ha)).mpr
  dsimp [fiberSpatialForm]
  nlinarith

end OAI.Analysis.Calculus.Current
end
end WrapFile0440

noncomputable section WrapFile0999
open InnerProductSpace
open scoped Matrix
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore OAI.Analysis.PDE.Elliptic

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def operatorCoordinateMatrix {n s : ℕ} :
    (CoordinateSpace n s →L[ℝ] CoordinateSpace n s) →ₗ[ℝ]
      Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ where
  toFun H i j := inner ℝ (H (coordinateVector i)) (coordinateVector j)
  map_add' H K := by
    ext i j
    change inner ℝ ((H + K) (coordinateVector i)) (coordinateVector j) =
      inner ℝ (H (coordinateVector i)) (coordinateVector j) +
        inner ℝ (K (coordinateVector i)) (coordinateVector j)
    simp only [add_apply, inner_add_left]
  map_smul' c H := by
    ext i j
    change inner ℝ ((c • H) (coordinateVector i)) (coordinateVector j) =
      c * inner ℝ (H (coordinateVector i)) (coordinateVector j)
    simp only [smul_apply, inner_smul_left, starRingEnd_apply, star_trivial]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem operatorCoordinateMatrix_fderiv_gradient {n s : ℕ}
    {f : CoordinateSpace n s → ℝ} (hf : ContDiff ℝ 2 f) (x : CoordinateSpace n s) :
    operatorCoordinateMatrix (fderiv ℝ (gradient f) x) = realHessian f x := by
  ext i j
  exact OAI.Analysis.PDE.Elliptic.inner_fderiv_gradient hf x (coordinateVector i) (coordinateVector j)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem operatorCoordinateMatrix_rankOne {n s : ℕ} (v : CoordinateSpace n s) :
    operatorCoordinateMatrix (rankOne ℝ v v) = fun i j ↦ v i * v j := by
  ext i j
  change inner ℝ (rankOne ℝ v v (coordinateVector i)) (coordinateVector j) = v i * v j
  simp [rankOne_apply, coordinateVector,
    EuclideanSpace.inner_single_right]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def logOperatorFunctional {n : ℕ} (A : Matrix (Fin n) (Fin n) Q) :
    (CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4) →ₗ[ℝ] ℝ :=
  (OAI.OLinearAlgebra.Moore.mooreDet n A)⁻¹ • (OAI.OLinearAlgebra.Moore.mooreDifferentialLinear n A).comp
    ((hessianMatrixLinear OAI.Analysis.Calculus.Quaternion.fourSlots).comp operatorCoordinateMatrix)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem logOperatorFunctional_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) Q)
    (H : CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4) :
    logOperatorFunctional A H =
      OAI.OLinearAlgebra.Moore.mooreDifferential n A (OAI.Analysis.Calculus.Quaternion.hessianMap OAI.Analysis.Calculus.Quaternion.fourSlots (operatorCoordinateMatrix H)) /
        OAI.OLinearAlgebra.Moore.mooreDet n A := by
  change (OAI.OLinearAlgebra.Moore.mooreDet n A)⁻¹ *
    OAI.OLinearAlgebra.Moore.mooreDifferential n A (OAI.Analysis.Calculus.Quaternion.hessianMap OAI.Analysis.Calculus.Quaternion.fourSlots (operatorCoordinateMatrix H)) = _
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def logRealOperator {n : ℕ} (A : Matrix (Fin n) (Fin n) Q) :
    CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 :=
  OAI.Analysis.PDE.Elliptic.symmetricTraceDual (EuclideanSpace.basisFun (Fin n × Fin 4) ℝ)
    (logOperatorFunctional A)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem logRealOperator_isSymmetric {n : ℕ} (A : Matrix (Fin n) (Fin n) Q) :
    (logRealOperator A).toLinearMap.IsSymmetric :=
  OAI.Analysis.PDE.Elliptic.symmetricTraceDual_isSymmetric _ _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem logRealOperator_symbol {n : ℕ} (A : Matrix (Fin n) (Fin n) Q)
    (v : CoordinateSpace n 4) :
    inner ℝ v (logRealOperator A v) = logPrincipalSymbol A v := by
  rw [logRealOperator, OAI.Analysis.PDE.Elliptic.symmetricTraceDual_symbol, logOperatorFunctional_apply,
    operatorCoordinateMatrix_rankOne, OAI.Analysis.Calculus.Quaternion.hessianMap_rankOne]
  rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem logRealOperator_linearization {n : ℕ}
    (A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) Q)
    {f : CoordinateSpace n 4 → ℝ} (hf : ContDiff ℝ 2 f) (x : CoordinateSpace n 4) :
    OAI.Analysis.PDE.Elliptic.ellipticTrace (fun y ↦ logRealOperator (A y)) f x =
      mooreLinearization A f x / OAI.OLinearAlgebra.Moore.mooreDet n (A x) := by
  change OAI.Analysis.PDE.Elliptic.traceRight (fderiv ℝ (gradient f) x)
    (OAI.Analysis.PDE.Elliptic.symmetricTraceDual _ (logOperatorFunctional (A x))) = _
  rw [OAI.Analysis.PDE.Elliptic.symmetricTraceDual_represents _ _ _ (OAI.Analysis.PDE.Elliptic.fderiv_gradient_isSymmetric hf x),
    logOperatorFunctional_apply, operatorCoordinateMatrix_fderiv_gradient hf]
  rfl

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile0999

noncomputable section WrapFile1555
open InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Elliptic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def rescalePotential (f : E → ℝ) (z : E) (R : ℝ) (x : E) : ℝ :=
  (R ^ 2)⁻¹ • f (OAI.Analysis.PDE.Elliptic.rescalePoint z R x)

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_rescalePotential {f : E → ℝ} {k : WithTop ENat}
    (hf : ContDiff ℝ k f) (z : E) (R : ℝ) :
    ContDiff ℝ k (rescalePotential f z R) :=
  (hf.comp ((OAI.Analysis.PDE.Elliptic.rescalePoint_contDiff z R).of_le le_top)).const_smul _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fderiv_gradient_smul {f : E → ℝ} (hf : ContDiff ℝ 2 f) (c : ℝ) (x : E) :
    fderiv ℝ (gradient (fun y ↦ c • f y)) x = c • fderiv ℝ (gradient f) x := by
  have hg : gradient (fun y ↦ c • f y) = fun y ↦ c • gradient f y := by
    funext y
    have hd : fderiv ℝ (fun y ↦ c • f y) y = c • fderiv ℝ f y :=
      (((hf.differentiable (by norm_num)) y).hasFDerivAt.const_smul c).fderiv
    change (toDual ℝ E).symm (fderiv ℝ (fun y ↦ c • f y) y) =
      c • (toDual ℝ E).symm (fderiv ℝ f y)
    rw [hd, map_smul]
  rw [hg]
  exact ((OAI.Analysis.PDE.Elliptic.differentiable_gradient hf x).hasFDerivAt.const_smul c).fderiv

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fderiv_gradient_rescalePotential {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (z : E) {R : ℝ} (hR : R ≠ 0) (x : E) :
    fderiv ℝ (gradient (rescalePotential f z R)) x =
      fderiv ℝ (gradient f) (OAI.Analysis.PDE.Elliptic.rescalePoint z R x) := by
  unfold rescalePotential
  have hcomp : ContDiff ℝ 2 (fun y ↦ f (OAI.Analysis.PDE.Elliptic.rescalePoint z R y)) :=
    hf.comp ((OAI.Analysis.PDE.Elliptic.rescalePoint_contDiff z R).of_le le_top)
  rw [fderiv_gradient_smul hcomp,
    OAI.Analysis.PDE.Elliptic.fderiv_gradient_rescalePoint hf, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hR), one_smul]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem second_fderiv_rescalePotential {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (z : E) {R : ℝ} (hR : R ≠ 0) (x : E) :
    fderiv ℝ (fderiv ℝ (rescalePotential f z R)) x =
      fderiv ℝ (fderiv ℝ f) (OAI.Analysis.PDE.Elliptic.rescalePoint z R x) := by
  ext u v
  rw [← OAI.Analysis.PDE.Elliptic.inner_fderiv_gradient (contDiff_rescalePotential hf z R),
    fderiv_gradient_rescalePotential hf z hR, OAI.Analysis.PDE.Elliptic.inner_fderiv_gradient hf]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionHessian_rescalePotential {n s : ℕ}
    (e : Fin s → Quaternion ℝ) {f : CoordinateSpace n s → ℝ} (hf : ContDiff ℝ 2 f)
    (z : CoordinateSpace n s) {R : ℝ} (hR : R ≠ 0) (x : CoordinateSpace n s) :
    quaternionHessian e (rescalePotential f z R) x =
      quaternionHessian e f (OAI.Analysis.PDE.Elliptic.rescalePoint z R x) := by
  unfold quaternionHessian realHessian
  rw [second_fderiv_rescalePotential hf z hR]

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1555
