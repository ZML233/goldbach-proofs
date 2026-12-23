import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M034
import Conjectures.Erdos.MerelAllDimensions.M035

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- Lib.ValuedLattice.RealFiltration.Metric
section
open Filter Topology Set MeasureTheory MetricLattice CompleteMetricLattice
open scoped NNReal RealInnerProductSpace
namespace IsSortingLattice
variable {X X' : Type*} [MetricSpace X] [Lattice X] [IsSortingLattice X 2] [MetricSpace X']
  [Lattice X'] [IsSortingLattice X' 2] {x y z : X}
theorem dist_sq_add_dist_sq_le (hxy : x ≤ y) (hyz : y ≤ z) :
    dist x y ^ 2 + dist y z ^ 2 ≤ dist x z ^ 2 := by
  simpa [hxy, hyz] using sort x z y y
theorem dist_inf_le_dist_sup (x y : X) : dist (x ⊓ y) y ≤ dist x (x ⊔ y) := by
  simpa using dist_inf_le x (x ⊔ y) y y
theorem dist_inf_sq_add_dist_sup_sq (x y : X) :
    dist (x ⊓ y) x ^ 2 + dist x (x ⊔ y) ^ 2 = dist x y ^ 2 := by
  refine le_antisymm (by simpa [dist_comm] using sort x x y x) ?_
  grw [← dist_inf_le_dist_sup]
  simpa [dist_comm] using sort x (x ⊓ y) (x ⊓ y) y
theorem map_sup_and_inf {φ : X → X'} (mono : Monotone φ) (hφ : ∀ x y, dist (φ x) (φ y) ≤ dist x y)
    (kept : dist x y ≤ dist (φ x) (φ y)) : φ (x ⊔ y) = φ x ⊔ φ y ∧ φ (x ⊓ y) = φ x ⊓ φ y := by
  set u := φ x
  set v := φ y
  set m := φ (x ⊓ y)
  set M := φ (x ⊔ y)
  have middle : dist (u ⊓ v) u ^ 2 + dist u (u ⊔ v) ^ 2 = dist u v ^ 2 :=
    dist_inf_sq_add_dist_sup_sq u v
  have lower : dist m (u ⊓ v) ^ 2 + dist (u ⊓ v) u ^ 2 ≤ dist m u ^ 2 :=
    dist_sq_add_dist_sq_le (mono.map_inf_le x y) inf_le_left
  have upper : dist u (u ⊔ v) ^ 2 + dist (u ⊔ v) M ^ 2 ≤ dist u M ^ 2 :=
    dist_sq_add_dist_sq_le le_sup_left (mono.le_map_sup x y)
  have ends : dist m u ^ 2 + dist u M ^ 2 ≤ dist u v ^ 2 := by
    grw [hφ (x ⊓ y) x, hφ x (x ⊔ y), dist_inf_sq_add_dist_sup_sq, kept]
  rw [eq_comm]
  constructor <;> rw [← dist_eq_zero, ← sq_nonpos_iff] <;>
    linarith [sq_nonneg (dist (u ⊔ v) M), sq_nonneg (dist m (u ⊓ v))]
end IsSortingLattice
open IsSortingLattice
open Real in
theorem Real.integral_posPart_mul_exp (C : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    ∫ a, (|a| - R)⁺ * exp (C - |a|) = 2 * exp (C - R) := by
  calc _ = 2 * ∫ a in Ioi R, (a - R)⁺ * exp (C - a) := by
        rw [integral_comp_abs (f := fun a => (a - R)⁺ * exp (C - a)),
          setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi (Ioi_subset_Ioi hR)
            fun a mem => by simp [notMem_Ioi.1 mem.2]]
    _ = 2 * ∫ t in Ioi 0, exp (C - R) * (exp (-t) * t ^ (2 - 1 : ℝ)) := by
        rw [← (measurePreserving_add_right _ R).setIntegral_preimage_emb
          (measurableEmbedding_addRight R), preimage_add_const_Ioi, sub_self]
        exact congrArg _ <| setIntegral_congr_fun measurableSet_Ioi fun t (pos : 0 < t) => by
          norm_num [pos.le, exp_sub, exp_add, exp_neg]
          ring
    _ = _ := by rw [integral_const_mul, ← Gamma_eq_integral two_pos, Gamma_two, mul_one]
theorem Real.integrable_posPart_mul_exp (C : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    Integrable fun a => (|a| - R)⁺ * exp (C - |a|) :=
  .of_integral_ne_zero ((integral_posPart_mul_exp C hR).trans_ne (by positivity))
variable {L : Type*} [CompleteMetricLattice L] {s : ℝ → L}
theorem Antitone.integrable_mul_of_tails_le_exp (anti : Antitone s) {C : ℝ}
    (tails : ∀ a, tail s a ≤ Real.exp (C - |a|)) : Integrable fun a => |a| * tail s a :=
  anti.integrable_mul_tail (Real.integrable_posPart_mul_exp C le_rfl) 0
    fun a _ => by grw [tails, sub_zero, posPart_of_nonneg (abs_nonneg a)]
namespace RealFiltration
variable (x y z : RealFiltration L)
noncomputable def levelGap (q : ℝ × ℝ) : ℝ :=
  if q.2 < q.1 then relVal (x.step q.1) (y.step q.2) else relVal (y.step q.2) (x.step q.1)
theorem levelGap_nonneg (q : ℝ × ℝ) : 0 ≤ levelGap x y q :=
  ite_nonneg (relVal_nonneg ..) (relVal_nonneg ..)
theorem stronglyMeasurable_levelGap : StronglyMeasurable (levelGap x y) := by
  unfold levelGap
  simp only [relVal_eq_dist]
  have hx : StronglyMeasurable (fun q : ℝ × ℝ => x.step q.1) :=
    x.stronglyMeasurable_step.comp_measurable measurable_fst
  have hy : StronglyMeasurable (fun q : ℝ × ℝ => y.step q.2) :=
    y.stronglyMeasurable_step.comp_measurable measurable_snd
  exact .ite (by measurability) ((hx.inf hy).dist hx) ((hy.inf hx).dist hy)
theorem integral_levelGap_truncate (R : ℝ≥0) (a : ℝ) :
    ∫ b, levelGap x (x.truncate R) (a, b) = (|a| - R)⁺ * tail x.step a := by
  let I : Set ℝ := if a ≤ 0 then Icc a (-R) else Ioo R a
  have gap (b) : levelGap x (x.truncate R) (a, b) = I.indicator (fun _ => tail x.step a) b := by
    have nonneg := R.coe_nonneg
    rw [levelGap, step_truncate, tail_eq, Set.indicator]
    by_cases low : b ≤ -R
    ·
      grind [relVal, inf_top_eq, top_inf_eq]
    by_cases middle : b ≤ R
    ·
      grind [= relVal_of_le, x.antitone_step, Antitone]
    ·
      grind [relVal, inf_bot_eq, bot_inf_eq, val_bot]
  have measurable : MeasurableSet I := .ite' (by simp) (by simp)
  have length : volume I = .ofReal (|a| - R) := by grind [Real.volume_Icc, Real.volume_Ioo]
  simp [gap, measurable, Measure.real, length, ENNReal.toReal_ofReal', posPart_def]
theorem integrable_levelGap : Integrable (levelGap x y) := by
  let g (x : RealFiltration L) := {q : ℝ × ℝ | |q.2| ≤ |q.1|}.indicator fun q => tail x.step q.1
  have le (S T : L) : relVal S T ≤ val S ∧ relVal S T ≤ val (⊤ : L) - val T :=
    ⟨sub_le_self _ (val_nonneg _), by grw [relVal_eq_val_sup_sub, val_le_val_top (S ⊔ T)]⟩
  have bound : levelGap x y ≤ g x + g y ∘ Prod.swap := fun (a, b) => by
    grind [levelGap, tail_eq, tail_nonneg, Set.indicator, Pi.add_apply,
      le (x.step a) (y.step b), le (y.step b) (x.step a)]
  have integrable (x) : Integrable (g x) := by
    have line (a b) : g x (a, b) = (Icc (-|a|) |a|).indicator (fun _ => tail x.step a) b := by
      simp [g, Set.indicator, abs_le]
    have measurable : AEStronglyMeasurable (g x) :=
      x.integrable_tail.1.comp_fst.indicator (by measurability)
    refine (integrable_prod_iff measurable).2
      ⟨.of_forall fun a => by simp [line, integrable_indicator_iff], ?_⟩
    simpa [line, norm_indicator_eq_indicator_norm, add_mul, abs_of_nonneg (tail_nonneg _)] using
      x.integrable_mul.fun_add x.integrable_mul
  exact ((integrable x).add (integrable y).swap).mono_nonneg
    (stronglyMeasurable_levelGap ..).aestronglyMeasurable (.of_forall (levelGap_nonneg x y))
    (.of_forall bound)
noncomputable instance : Dist (RealFiltration L) :=
  ⟨fun x y => √(2 * ∫ q, levelGap x y q)⟩
protected theorem dist_nonneg : 0 ≤ dist x y := Real.sqrt_nonneg _
protected theorem dist_comm : dist x y = dist y x := by
  have off : ∀ᵐ q : ℝ × ℝ, q.2 ≠ q.1 :=
    (Measure.ae_prod_iff_ae_ae (by measurability)).2 (.of_forall fun a => Measure.ae_ne _ a)
  have swap : ∫ q, levelGap x y q = ∫ q, levelGap y x q := (integral_prod_swap _).symm.trans
    (integral_congr_ae (off.mono fun q ne => by grind [levelGap]))
  exact congr(√(2 * $swap))
theorem dist_sq_eq_integral : dist x y ^ 2 = 2 * ∫ q, levelGap x y q :=
  Real.sq_sqrt (mul_nonneg zero_le_two (integral_nonneg (levelGap_nonneg x y)))
protected theorem dist_self : dist x x = 0 := by
  have gap (q) : levelGap x x q = 0 := by
    grind [levelGap, = relVal_of_le, x.antitone_step, Antitone]
  simpa [gap] using x.dist_sq_eq_integral x
theorem dist_truncate_sq_eq_integral (R : ℝ≥0) :
    dist x (x.truncate R) ^ 2 = 2 * ∫ a : ℝ, (|a| - R)⁺ * tail x.step a := by
  simp only [dist_sq_eq_integral, ← integral_levelGap_truncate]
  exact congrArg _ (integral_prod _ (integrable_levelGap ..))
theorem dist_zero_sq_eq_integral : dist x 0 ^ 2 = 2 * ∫ a, |a| * tail x.step a := by
  simpa [truncate_zero] using x.dist_truncate_sq_eq_integral 0
theorem dist_truncate_sq_le {C : ℝ} (tails : ∀ a, tail x.step a ≤ Real.exp (C - |a|)) (R : ℝ≥0) :
    dist x (x.truncate R) ^ 2 ≤ 4 * Real.exp (C - R) := by
  have le : ∫ a : ℝ, (|a| - R)⁺ * tail x.step a ≤ ∫ a : ℝ, (|a| - R)⁺ * Real.exp (C - |a|) :=
    integral_mono_of_nonneg (.of_forall fun a => mul_nonneg (posPart_nonneg _) (tail_nonneg a))
      (Real.integrable_posPart_mul_exp C R.coe_nonneg)
      (.of_forall fun a => mul_le_mul_of_nonneg_left (tails a) (posPart_nonneg _))
  linarith [x.dist_truncate_sq_eq_integral R, Real.integral_posPart_mul_exp C R.coe_nonneg]
theorem inner_indicator_sub_eq_integral_levelGap (a : ℝ) :
    ⟪indicator (x.step a), y⟫ - ⟪indicator (step 0 a), y⟫ =
      ∫ b, (levelGap x 0 + levelGap 0 y - levelGap x y) (a, b) := by
  let f (S : L) (b : ℝ) := val (S ⊓ y.step b) - val (S ⊓ step 0 b)
  have gaps (b) :
      (levelGap x 0 + levelGap 0 y - levelGap x y) (a, b) = f (x.step a) b - f (step 0 a) b := by
    simp only [f, levelGap, relVal, step_zero, Pi.add_apply, Pi.sub_apply]
    grind [inf_top_eq, inf_bot_eq, val_bot, inf_comm]
  simp only [gaps, f, integral_sub, integrable_val_inf_sub, inner_indicator_eq_lovasz_val_inf,
    lovasz]
theorem integrable_inner_indicator_sub :
    Integrable fun a => ⟪indicator (x.step a), y⟫ - ⟪indicator (step 0 a), y⟫ := by
  simp only [inner_indicator_sub_eq_integral_levelGap]
  exact (((x.integrable_levelGap 0).add (integrable_levelGap 0 y)).sub
    (x.integrable_levelGap y)).integral_prod_left
protected theorem inner_def : ⟪x, y⟫ = (dist x 0 ^ 2 + dist y 0 ^ 2 - dist x y ^ 2) / 2 := by
  rw [y.dist_comm 0]
  simp only [inner_eq_lovasz x, lovasz, inner_indicator_sub_eq_integral_levelGap]
  rw [← integral_prod] <;>
    simp only [← Measure.volume_eq_prod, dist_sq_eq_integral, integral_sub', integral_add',
      Integrable.add, Integrable.sub, integrable_levelGap]
  ring
protected theorem inner_comm : ⟪x, y⟫ = ⟪y, x⟫ := by
  simp only [RealFiltration.inner_def, RealFiltration.dist_comm, add_comm]
protected theorem inner_smul_right (t : ℝ≥0) : ⟪x, t • y⟫ = t * ⟪x, y⟫ := by
  rw [x.inner_comm, y.inner_smul_left, x.inner_comm]
theorem shift_inner (c : ℝ) : ⟪x.shift c, y⟫ = ⟪x, y⟫ + c * y.mean := by
  simpa only [← inner_eq_lovasz, inner_indicator_top, inner_indicator_bot, sub_zero] using
    lovasz_shift (⟪indicator ·, y⟫) (x.integrable_inner_indicator_sub y) c
theorem inner_shift (c : ℝ) : ⟪x, y.shift c⟫ = ⟪x, y⟫ + c * x.mean := by
  simp only [x.inner_comm, shift_inner]
noncomputable def normSqAddSub : ℝ := ⟪x, x⟫ + ⟪y, y⟫ + ⟪z, z⟫ + 2 * (⟪x, y⟫ - ⟪z, x⟫ - ⟪z, y⟫)
noncomputable def tripleGap (q : ℝ × ℝ) : ℝ :=
  dist (x.step q.1) (z.step (q.1 + q.2)) + dist (z.step (q.1 + q.2)) (y.step q.2) -
    dist (x.step q.1) (y.step q.2)
theorem tripleGap_eq : tripleGap x y z = (2 : ℝ) • (levelGap x 0 + levelGap 0 y - levelGap x y +
    (levelGap z x ∘ fun q => (q.1 + q.2, q.1)) + (levelGap z y ∘ fun q => (q.1 + q.2, q.2)) -
    levelGap z 0 ∘ fun q => (q.1 + q.2, q.2)) := by
  ext ⟨a, b⟩
  simp only [tripleGap, dist_eq_val_add_sub, levelGap, relVal, step_zero, Pi.add_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
  grind [inf_top_eq, inf_bot_eq, val_bot, inf_comm]
theorem integrable_and_integral_tripleGap :
    Integrable (tripleGap x y z) ∧ normSqAddSub x y z = ∫ q, tripleGap x y z q := by
  have expansion : normSqAddSub x y z = dist x 0 ^ 2 + dist 0 y ^ 2 - dist x y ^ 2 +
      dist z x ^ 2 + dist z y ^ 2 - dist z 0 ^ 2 := by
    simp only [normSqAddSub, RealFiltration.inner_def, RealFiltration.dist_self,
      RealFiltration.dist_comm 0]
    ring
  have shear {φ : ℝ × ℝ → ℝ × ℝ} (hφ : MeasurePreserving φ) (u) :
      Integrable (levelGap z u ∘ φ) ∧ ∫ q, (levelGap z u ∘ φ) q = ∫ q, levelGap z u q :=
    have gap := integrable_levelGap z u
    ⟨hφ.integrable_comp_of_integrable gap, hφ.hasLaw.integral_comp gap.1⟩
  have first := shear (φ := fun q => (q.1 + q.2, q.1))
    (Measure.measurePreserving_swap.comp (measurePreserving_prod_add ..))
  have second := shear (φ := fun q => (q.1 + q.2, q.2)) (measurePreserving_add_prod ..)
  let I (u v : RealFiltration L) := ∫ q, levelGap u v q
  have termwise : Integrable (tripleGap x y z) ∧
      ∫ q, tripleGap x y z q = 2 * (I x 0 + I 0 y - I x y + I z x + I z y - I z 0) := by
    simp (maxDischargeDepth := 6) only [tripleGap_eq, integral_add', integral_sub', Pi.smul_apply,
      smul_eq_mul, integral_const_mul, Integrable.smul, Integrable.add, Integrable.sub,
      integrable_levelGap, first, second, I, and_self]
  simp only [expansion, dist_sq_eq_integral, I, termwise, true_and]
  ring
theorem normSqAddSub_nonneg : 0 ≤ normSqAddSub x y z := by
  rw [(integrable_and_integral_tripleGap ..).2]
  exact integral_nonneg fun _ => sub_nonneg.2 (dist_triangle ..)
noncomputable instance : PseudoMetricSpace (RealFiltration L) where
  dist_self := RealFiltration.dist_self
  dist_comm := RealFiltration.dist_comm
  dist_triangle x y z := by
    have cauchySchwarz : (dist x z ^ 2 - dist x y ^ 2 - dist y z ^ 2) / 2 ≤ dist x y * dist y z :=
      Real.le_mul_of_forall_two_mul_le_sq_add_sq (x.dist_nonneg y) (y.dist_nonneg z) fun t => by
        have expansion := normSqAddSub_nonneg (t • x) z ((t + 1) • y)
        simp only [normSqAddSub, RealFiltration.inner_smul_left, RealFiltration.inner_smul_right,
          y.inner_comm x, NNReal.coe_add, NNReal.coe_one] at expansion
        simp only [RealFiltration.inner_def, RealFiltration.dist_self] at expansion
        linarith
    exact le_of_sq_le_sq (by linarith) (add_nonneg (x.dist_nonneg y) (y.dist_nonneg z))
instance : IsSortingLattice (RealFiltration L) 2 where
  sort x x' y y' := by
    have gaps (q) : levelGap (x ⊓ y) (x' ⊓ y') q + levelGap (x ⊔ y) (x' ⊔ y') q ≤
        levelGap x x' q + levelGap y y' q := by
      simp only [levelGap]
      split_ifs <;> exact relVal_inf_add_relVal_sup_le ..
    simp only [dist_sq_eq_integral, ← mul_add, ← integral_add, integrable_levelGap]
    grw [integral_mono _ _ gaps] <;> exact (integrable_levelGap ..).add (integrable_levelGap ..)
variable {x y} in
theorem dist_mapLipschitz_le {L' : Type*} [CompleteMetricLattice L'] {f : BoundedOrderHom L L'}
    (lipschitz : LipschitzWith 1 f) :
    dist (x.mapLipschitz f lipschitz) (y.mapLipschitz f lipschitz) ≤ dist x y := by
  have mono := OrderHomClass.mono f
  have le (S T) := calc relVal (f S) (f T)
    _ ≤ relVal (f S) (f (S ⊓ T)) := relVal_mono le_rfl (mono inf_le_right)
    _ ≤ relVal S T := by simpa [relVal_eq_dist, mono inf_le_left] using lipschitz.dist_le_mul _ S
  have gaps (q) :
      levelGap (x.mapLipschitz f lipschitz) (y.mapLipschitz f lipschitz) q ≤ levelGap x y q := by
    simp only [levelGap]
    split_ifs <;> exact le ..
  grw [← sq_le_sq₀ dist_nonneg dist_nonneg, dist_sq_eq_integral, dist_sq_eq_integral,
    integral_mono (integrable_levelGap ..) (integrable_levelGap ..) gaps]
theorem continuous_mean : Continuous fun x : RealFiltration L => x.mean := by
  simp only [← inner_indicator_top, RealFiltration.inner_def]
  fun_prop
noncomputable instance : MetricSpace (RealFiltration L) where
  eq_of_dist_eq_zero {x y} zero := by
    have continuous : Continuous fun z => (x ⊔ z).mean - (x ⊓ z).mean :=
      (continuous_mean.comp (continuous_const.sup continuous_id)).sub
        (continuous_mean.comp (continuous_const.inf continuous_id))
    have means : (x ⊔ y).mean ≤ (x ⊓ y).mean := by
      simpa using ((Metric.inseparable_iff.2 zero).map continuous).eq.ge
    exact inf_eq_sup.1 (eq_of_le_of_mean_le inf_le_sup means)
variable {x y} in
theorem tendsto_of_tendsto_step {w : ℕ → RealFiltration L}
    (lim : ∀ᵐ a, Tendsto (w · |>.step a) atTop (𝓝 (x.step a)))
    (between : ∀ᵐ a, ∀ i, (w i).step a ∈ uIcc (y.step a) (x.step a)) : Tendsto w atTop (𝓝 x) := by
  have bound (i) : ∀ᵐ q, ‖levelGap (w i) x q‖ ≤ levelGap y x q := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae between] with (a, b) between
    rw [Real.norm_of_nonneg (levelGap_nonneg ..), levelGap, levelGap]
    split_ifs with lt
    · exact relVal_le_of_le_sup (by grw [(between i).2, x.antitone_step lt.le])
    · exact relVal_le_of_inf_le
        (by grw [← (between i).1, x.antitone_step (not_lt.1 lt), inf_comm])
  have gaps : ∀ᵐ q, Tendsto (fun i => levelGap (w i) x q) atTop (𝓝 (levelGap x x q)) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae lim] with q lim
    simp only [levelGap, relVal_eq_dist]
    split_ifs
    · exact (lim.inf_nhds tendsto_const_nhds).dist lim
    · exact (tendsto_const_nhds.inf_nhds lim).dist tendsto_const_nhds
  have integrals := tendsto_integral_of_dominated_convergence _
    (fun _ => (integrable_levelGap ..).1) (integrable_levelGap ..) bound gaps
  rw [tendsto_iff_dist_tendsto_zero, ← dist_self x]
  exact (integrals.const_mul 2).sqrt
theorem tendsto_truncate : Tendsto (fun R : ℕ => x.truncate R) atTop (𝓝 x) := by
  have late (a : ℝ) : ∀ᶠ R : ℕ in atTop, x.step a = (x.truncate R).step a :=
    (tendsto_natCast_atTop_atTop.eventually_gt_atTop |a|).mono fun R lt => by
      grind [step_truncate, NNReal.coe_natCast]
  have between (a) (R : ℕ) : (x.truncate R).step a ∈ uIcc (step 0 a) (x.step a) := by
    grind [step_truncate, step_zero, left_mem_uIcc, right_mem_uIcc, (R : ℝ≥0).coe_nonneg]
  exact tendsto_of_tendsto_step (.of_forall fun a => tendsto_const_nhds.congr' (late a))
    (.of_forall between)
theorem exists_tendsto_of_monotone_or_antitone {w : ℕ → RealFiltration L}
    (mono : Monotone w ∨ Antitone w) (bounded : Bornology.IsBounded (range w)) :
    ∃ z, Tendsto w atTop (𝓝 z) := by
  have steps (a) : ∃ S, Tendsto (w · |>.step a) atTop (𝓝 S) ∧
      ∀ n, (w n).step a ∈ uIcc ((w 0).step a) S := by
    obtain mono | anti := mono
    · exact ⟨_, tendsto_atTop_iSup fun _ _ le => mono le a,
        fun n => mem_uIcc_of_le (mono n.zero_le a) (le_iSup (w · |>.step a) n)⟩
    · exact ⟨_, tendsto_atTop_iInf fun _ _ le => anti le a,
        fun n => mem_uIcc_of_ge (iInf_le (w · |>.step a) n) (anti n.zero_le a)⟩
  choose s lim between using steps
  have anti : Antitone s :=
    fun a b le => le_of_tendsto_of_tendsto' (lim b) (lim a) fun n => (w n).antitone_step le
  let t (a : ℝ) := ⨅ b ∈ Iio a, s b
  have anti_t : Antitone t := fun _ _ le => biInf_mono (Iio_subset_Iio le)
  have left (a) : ContinuousWithinAt t (Iio a) a :=
    anti_t.continuousWithinAt_Iio_of_iInf_le <| le_iInf₂ fun c (lt : c < a) =>
      have ⟨b, low, high⟩ := exists_between lt
      iInf₂_le_of_le b high (iInf₂_le c low)
  have agree : ∀ᵐ a, s a = t a := by
    filter_upwards [anti.countable_not_continuousAt_of_val.ae_notMem volume] with a continuous
    exact tendsto_nhds_unique (not_not.1 continuous).continuousWithinAt (anti.tendsto_nhdsLT_iInf a)
  obtain ⟨C, le⟩ := bounded.subset_closedBall 0
  have moments (n) : ∫⁻ a, ‖|a| * tail (w n).step a‖ₑ ≤ .ofReal (C ^ 2 / 2) := by
    grw [← ofReal_integral_norm_eq_lintegral_eNorm (w n).integrable_mul,
      ← Metric.mem_closedBall.1 (le (mem_range_self n)), dist_zero_sq_eq_integral]
    simp [abs_of_nonneg (tail_nonneg _)]
  have steps : ∀ᵐ a, Tendsto (w · |>.step a) atTop (𝓝 (t a)) := agree.mono fun a eq => eq ▸ lim a
  have tails : ∀ᵐ a, Tendsto (fun n => |a| * tail (w n).step a) atTop (𝓝 (|a| * tail t a)) :=
    steps.mono fun a lim => (lim.dist tendsto_const_nhds).const_mul _
  have moment := integrable_of_tendsto tails (w · |>.integrable_mul.1) <|
    ne_top_of_le_ne_top (by simp) (liminf_le_of_frequently_le' (.of_forall moments))
  let z : RealFiltration L := ⟨t, anti_t, left, moment⟩
  exact ⟨z, tendsto_of_tendsto_step steps (agree.mono fun a (eq : _ = z.step a) => eq ▸ between a)⟩
instance : CompleteSpace (RealFiltration L) :=
  completeSpace_of_monotone_or_antitone fun mono cauchy =>
    exists_tendsto_of_monotone_or_antitone mono cauchy.isBounded_range
end RealFiltration
end

-- Lib.ValuedLattice.RealFiltration.Sum
section
open Filter Topology Set MeasureTheory MetricLattice CompleteMetricLattice
open scoped NNReal RealInnerProductSpace CatZeroCone
variable {L : Type*} [CompleteMetricLattice L]
namespace RealFiltration
variable {x y z x' y' : RealFiltration L}
theorem sup_inf_le_iInf_sup (x y : RealFiltration L) (a b : ℝ) :
    let W := ⨅ t, x.step t ⊔ y.step (a + b - t)
    (x.step a ⊔ W) ⊓ y.step b ≤ W := le_iInf fun t => by
  obtain le | le := le_total t a
  · exact inf_le_of_left_le (sup_le (le_sup_of_le_left (x.antitone_step le)) (iInf_le _ t))
  · exact inf_le_of_right_le (le_sup_of_le_right (y.antitone_step (by linarith)))
theorem iInf_sup_mem_uIcc (x y : RealFiltration L) (a b : ℝ) :
    ⨅ t, x.step t ⊔ y.step (a + b - t) ∈ uIcc (x.step a) (y.step b) :=
  ⟨(inf_le_inf_right _ le_sup_left).trans (sup_inf_le_iInf_sup ..), iInf_le_of_le a (by simp)⟩
noncomputable instance : ConeAdd (RealFiltration L) where
  coneAdd x y :=
    have anti : Antitone fun c => ⨅ a, x.step a ⊔ y.step (c - a) :=
      fun _ _ le => iInf_mono fun a => sup_le_sup_left ((y.shift a).antitone_step le) _
    { step c := ⨅ a, x.step a ⊔ y.step (c - a)
      antitone_step := anti
      continuousWithinAt_step c := by
        refine anti.continuousWithinAt_Iio_of_iInf_le (le_iInf fun a => ?_)
        exact ge_of_tendsto (tendsto_const_nhds.sup_nhds ((y.shift a).continuousWithinAt_step c))
          (eventually_nhdsWithin_of_forall fun b lt => iInf₂_le_of_le b lt (iInf_le _ a))
      integrable_mul := by
        refine anti.integrable_mul_of_mem_uIcc ((2 : ℝ≥0) • x) ((2 : ℝ≥0) • y) fun c => ?_
        simpa only [add_halves, step_smul two_ne_zero] using!
          iInf_sup_mem_uIcc x y (c / 2) (c / 2) }
theorem step_coneAdd_mem_uIcc (x y : RealFiltration L) (a b : ℝ) :
    ((ConeAdd.coneAdd x y)).step (a + b) ∈ uIcc (x.step a) (y.step b) :=
  iInf_sup_mem_uIcc x y a b
theorem step_inf_step_le_step_coneAdd (x y : RealFiltration L) (a b : ℝ) :
    x.step a ⊓ y.step b ≤ ((ConeAdd.coneAdd x y)).step (a + b) :=
  (step_coneAdd_mem_uIcc ..).1
theorem step_coneAdd_le_sup (x y : RealFiltration L) (a b : ℝ) :
    ((ConeAdd.coneAdd x y)).step (a + b) ≤ x.step a ⊔ y.step b :=
  (step_coneAdd_mem_uIcc ..).2
theorem step_coneAdd_le {J : L} {a b c : ℝ} (hx : x.step a ≤ J) (hy : y.step b ≤ J)
    (le : a + b ≤ c) : ((ConeAdd.coneAdd x y)).step c ≤ J :=
  (((ConeAdd.coneAdd x y)).antitone_step le).trans ((step_coneAdd_le_sup ..).trans (sup_le hx hy))
theorem le_coneAdd (h : ∀ a b, z.step (a + b) ≤ x.step a ⊔ y.step b) : z ≤ (ConeAdd.coneAdd x y) :=
  fun c => le_iInf fun a => by simpa using! h a (c - a)
theorem map_step_coneAdd_le {L' : Type*} [CompleteMetricLattice L'] {f : L → L'}
    (map_sup : ∀ S T, f (S ⊔ T) = f S ⊔ f T) {u v : RealFiltration L'}
    (hx : ∀ a, f (x.step a) ≤ u.step a) (hy : ∀ a, f (y.step a) ≤ v.step a) (c : ℝ) :
    f (((ConeAdd.coneAdd x y)).step c) ≤ ((ConeAdd.coneAdd u v)).step c :=
  le_iInf fun a => calc f (((ConeAdd.coneAdd x y)).step c)
    _ ≤ f (x.step a ⊔ y.step (c - a)) := Monotone.of_map_sup map_sup (iInf_le _ a)
    _ = f (x.step a) ⊔ f (y.step (c - a)) := map_sup ..
    _ ≤ u.step a ⊔ v.step (c - a) := sup_le_sup (hx a) (hy _)
theorem coneAdd_mono (hx : x ≤ x') (hy : y ≤ y') : (ConeAdd.coneAdd x y) ≤ (ConeAdd.coneAdd x' y') :=
  map_step_coneAdd_le (f := id) (fun _ _ => rfl) hx hy
theorem normSqAddSub_coneAdd (x y : RealFiltration L) : normSqAddSub x y ((ConeAdd.coneAdd x y)) = 0 := by
  have gap (q) : tripleGap x y ((ConeAdd.coneAdd x y)) q = 0 :=
    sub_eq_zero.2 (dist_add_dist_eq (sup_inf_le_iInf_sup ..) (step_coneAdd_le_sup ..))
  simp [integrable_and_integral_tripleGap, gap]
theorem normSqAddSub_shift (x y z : RealFiltration L) (c : ℝ) :
    normSqAddSub (x.shift c) y z =
      normSqAddSub x y z + 2 * c * (x.mean + y.mean - z.mean) + c ^ 2 * val (⊤ : L) := by
  simp only [normSqAddSub, shift_inner, inner_shift, mean_shift]
  ring
theorem mean_coneAdd (x y : RealFiltration L) : ((ConeAdd.coneAdd x y)).mean = x.mean + y.mean := by
  have nonneg (t : ℝ) :
      0 ≤ val (⊤ : L) * (t * t) + 2 * (x.mean + y.mean - ((ConeAdd.coneAdd x y)).mean) * t + 0 := by
    linarith [normSqAddSub_nonneg (x.shift t) y ((ConeAdd.coneAdd x y)), normSqAddSub_shift x y ((ConeAdd.coneAdd x y)) t,
      normSqAddSub_coneAdd x y]
  simpa [discrim, sub_eq_zero, eq_comm (a := ((ConeAdd.coneAdd x y)).mean)] using discrim_le_zero nonneg
protected theorem inner_coneAdd_self_le (x y : RealFiltration L) :
    ⟪(ConeAdd.coneAdd x y), (ConeAdd.coneAdd x y)⟫ ≤ ⟪x, x⟫ + ⟪y, y⟫ + 2 * ⟪x, y⟫ := by
  set s := (ConeAdd.coneAdd x y)
  set N := ⟪x, x⟫ + ⟪y, y⟫ + 2 * ⟪x, y⟫
  refine sub_nonpos.1 (Real.nonpos_of_forall_two_mul_le_sq_mul (μ := 2 * N) fun t => ?_)
  have grown : normSqAddSub ((t + 1) • x) ((t + 1) • y) s =
      (t + 1) * normSqAddSub x y s + t * (N - ⟪s, s⟫) + t ^ 2 * N := by
    simp only [N, normSqAddSub, RealFiltration.inner_smul_left, RealFiltration.inner_smul_right,
      NNReal.coe_add, NNReal.coe_one]
    ring
  rw [normSqAddSub_coneAdd] at grown
  linarith [normSqAddSub_nonneg ((t + 1) • x) ((t + 1) • y) s]
noncomputable def restrict (x : RealFiltration L) (S : L) : RealFiltration (Iic S) :=
  x.mapLipschitz
    { toFun T := ⟨S ⊓ T, inf_le_left⟩
      monotone' _ _ le := inf_le_inf_left S le
      map_top' := Subtype.ext (inf_top_eq S)
      map_bot' := Subtype.ext (inf_bot_eq S) }
    ((lipschitzWith_inf S).subtype_mk _)
theorem mean_restrict (x : RealFiltration L) (S : L) : (x.restrict S).mean = ⟪indicator S, x⟫ :=
  (lovasz_mapLipschitz val x).trans (inner_indicator_eq_lovasz_val_inf x S).symm
theorem restrict_coneAdd_restrict_le (x y : RealFiltration L) (S : L) :
    (ConeAdd.coneAdd (x.restrict S) (y.restrict S)) ≤ ((ConeAdd.coneAdd x y)).restrict S := fun c =>
  le_inf (step _ c : Iic S).2 <| map_step_coneAdd_le (fun _ _ => rfl)
    (fun _ => inf_le_right) (fun _ => inf_le_right) c
theorem integrable_and_inner_coneAdd_sub (x y z : RealFiltration L) :
    let δ (w : RealFiltration L) := ⟪w, (ConeAdd.coneAdd x y)⟫ - (⟪w, x⟫ + ⟪w, y⟫)
    Integrable (fun a => δ (indicator (z.step a))) ∧ δ z = ∫ a, δ (indicator (z.step a)) := by
  intro δ
  let f (u : RealFiltration L) (a : ℝ) := ⟪indicator (z.step a), u⟫ - ⟪indicator (step 0 a), u⟫
  have integrable (u) : Integrable (f u) := integrable_inner_indicator_sub z u
  have integral (u) : ⟪z, u⟫ = ∫ a, f u a := inner_eq_lovasz z u
  have cancel (a) : δ (indicator (step 0 a)) = 0 := by
    rw [step_zero]
    split_ifs <;> simp [δ, inner_indicator_top, inner_indicator_bot, mean_coneAdd]
  have layers (a) : δ (indicator (z.step a)) = f ((ConeAdd.coneAdd x y)) a - (f x a + f y a) := by
    linear_combination cancel a
  have sum : Integrable fun a => f x a + f y a := (integrable x).add (integrable y)
  rw [funext layers, integral_sub (integrable _) sum, integral_add (integrable x) (integrable y)]
  exact ⟨(integrable _).sub sum, by simp only [δ, integral]⟩
protected theorem inner_add_inner_le (z x y : RealFiltration L) :
    ⟪z, x⟫ + ⟪z, y⟫ ≤ ⟪z, (ConeAdd.coneAdd x y)⟫ := by
  have steps (S : L) : ⟪indicator S, x⟫ + ⟪indicator S, y⟫ ≤ ⟪indicator S, (ConeAdd.coneAdd x y)⟫ := by
    simpa only [mean_coneAdd, mean_restrict] using mean_mono (restrict_coneAdd_restrict_le x y S)
  have ⟨_, defect⟩ := integrable_and_inner_coneAdd_sub x y z
  exact sub_nonneg.1 ((integral_nonneg fun a => sub_nonneg.2 (steps _)).trans_eq defect.symm)
noncomputable instance : CatZeroCone (RealFiltration L) where
  inner_eq := RealFiltration.inner_def
  inner_smul_left t x y := x.inner_smul_left y t
  inner_add_inner_le := RealFiltration.inner_add_inner_le
  inner_coneAdd_self_le := RealFiltration.inner_coneAdd_self_le
theorem inf_step_coneAdd_le {S : L} (additive : CatZeroCone.Splits x y (indicator S))
    (a b : ℝ) :
    S ⊓ ((ConeAdd.coneAdd x y)).step (a + b) ≤ S ⊓ x.step a ⊔ S ⊓ y.step b := by
  have induced : (ConeAdd.coneAdd (x.restrict S) (y.restrict S)) = ((ConeAdd.coneAdd x y)).restrict S :=
    eq_of_le_of_mean_le (restrict_coneAdd_restrict_le x y S)
      (by simpa only [mean_coneAdd, mean_restrict] using additive.le)
  exact (induced.ge (a + b)).trans (step_coneAdd_le_sup ..)
theorem add_le_mean (h : ∀ a b, x.step a ⊓ y.step b ≤ z.step (a + b)) :
    x.mean + y.mean ≤ z.mean := by
  set d := x.mean + y.mean - z.mean
  have lower (t : ℝ≥0) : 2 * (t * d) ≤ t ^ 2 * val (⊤ : L) := by
    let x' := x.shift (-t)
    have gaps : tripleGap x y z ≤ tripleGap x' y z :=
      fun q => dist_add_dist_sub_le (x.antitone_step (by simp)) (h ..)
    have integrals : normSqAddSub x y z ≤ normSqAddSub x' y z := by
      have ⟨integrable, eq⟩ := integrable_and_integral_tripleGap x y z
      have ⟨integrable', eq'⟩ := integrable_and_integral_tripleGap x' y z
      linarith [integral_mono integrable integrable' gaps]
    have change : normSqAddSub x' y z = normSqAddSub x y z - 2 * (t * d) + t ^ 2 * val (⊤ : L) := by
      rw [normSqAddSub_shift]
      ring
    linarith
  exact sub_nonpos.1 (Real.nonpos_of_forall_two_mul_le_sq_mul lower)
theorem coneAdd_le (h : ∀ a b, x.step a ⊓ y.step b ≤ z.step (a + b)) : (ConeAdd.coneAdd x y) ≤ z :=
  inf_eq_left.1 <| eq_of_le_of_mean_le inf_le_left <| (mean_coneAdd x y).trans_le <| add_le_mean fun a b => le_inf (step_inf_step_le_step_coneAdd ..) (h a b)
theorem eq_coneAdd_of_step_mem_uIcc
    (between : ∀ a b, z.step (a + b) ∈ uIcc (x.step a) (y.step b)) : z = (ConeAdd.coneAdd x y) :=
  (le_coneAdd (between · · |>.2)).antisymm (coneAdd_le (between · · |>.1))
theorem shift_coneAdd_shift (x y : RealFiltration L) (c d : ℝ) :
    (ConeAdd.coneAdd (x.shift c) (y.shift d)) = ((ConeAdd.coneAdd x y)).shift (c + d) :=
  .symm <| eq_coneAdd_of_step_mem_uIcc fun a b => by
    simpa only [step_shift, add_sub_add_comm] using step_coneAdd_mem_uIcc x y (a - c) (b - d)
theorem coneAdd_shift (x y : RealFiltration L) (c : ℝ) :
    (ConeAdd.coneAdd x (y.shift c)) = ((ConeAdd.coneAdd x y)).shift c := by
  simpa [shift_zero] using shift_coneAdd_shift x y 0 c
theorem shift_coneAdd (x y : RealFiltration L) (c : ℝ) :
    (ConeAdd.coneAdd (x.shift c) y) = ((ConeAdd.coneAdd x y)).shift c := by
  simpa [shift_zero] using shift_coneAdd_shift x y c 0
theorem coneAdd_const (x : RealFiltration L) (c : ℝ) : (ConeAdd.coneAdd x (const c)) = x.shift c := by
  rw [const, coneAdd_shift, CatZeroCone.coneAdd_zero]
theorem inf_coneAdd_sup (x y : RealFiltration L) : (ConeAdd.coneAdd (x ⊓ y) (x ⊔ y)) = (ConeAdd.coneAdd x y) := by
  refine eq_of_le_of_mean_le (le_coneAdd fun a b => ?_)
    (by rw [mean_coneAdd, mean_coneAdd, ← mean_sup_add_mean_inf, add_comm])
  grw [← min_add_max, step_coneAdd_le_sup, step_inf, step_sup, x.antitone_step (le_max_left a b),
    y.antitone_step (le_max_right a b)]
  cases le_total a b <;> simp [*]
theorem indicator_coneAdd_indicator (S T : L) :
    (ConeAdd.coneAdd (indicator S) (indicator T)) = indicator (S ⊔ T) ⊔ (2 : ℝ≥0) • indicator (S ⊓ T) := by
  refine (eq_coneAdd_of_step_mem_uIcc fun a b => ?_).symm
  simp only [uIcc, step_sup, step_smul two_ne_zero, step_indicator, NNReal.coe_two]
  split_ifs <;> first | linarith | simp [*]
theorem inner_const_right (x : RealFiltration L) (c : ℝ) : ⟪x, const c⟫ = c * x.mean := by
  simp [const, inner_shift]
end RealFiltration
end

-- Lib.ValuedLattice.RealFiltration.Inner
section
open Filter Topology Set MeasureTheory MetricLattice CompleteMetricLattice CatZeroCone
open scoped NNReal RealInnerProductSpace
namespace CatZeroCone
open IsSortingLattice
variable {X : Type*} [CatZeroCone X] [Lattice X] [IsSortingLattice X 2] {x x' : X}
theorem monotone_inner_sub (le : x ≤ x') : Monotone fun z => ⟪z, x'⟫ - ⟪z, x⟫ :=
  fun z z' hz => by
    have sorted : dist z x ^ 2 + dist z' x' ^ 2 ≤ dist z x' ^ 2 + dist z' x ^ 2 := by
      simpa [hz, le] using sort z x' z' x
    simp only [dist_sq_eq] at sorted
    linarith
theorem norm_inf_le (x y : X) : ‖x ⊓ y‖ ≤ ‖x‖ + ‖y‖ := by
  simpa only [inf_idem, norm_def] using dist_inf_le x 0 y 0
theorem norm_sup_le (x y : X) : ‖x ⊔ y‖ ≤ ‖x‖ + ‖y‖ := by
  simpa only [sup_idem, norm_def] using dist_sup_le x 0 y 0
end CatZeroCone
namespace RealFiltration
variable {L : Type*} [CompleteMetricLattice L] (x y : RealFiltration L) (S T : L)
theorem inner_indicator_indicator : ⟪indicator S, indicator T⟫ = val (S ⊓ T) := by
  simp [inner_indicator_eq_lovasz_val_inf, lovasz_indicator, val_bot]
theorem dist_indicator_indicator : dist (indicator S) (indicator T) = √(dist S T) := by
  rw [← Real.sqrt_sq (dist_nonneg (x := indicator S)), CatZeroCone.dist_sq_eq]
  simp only [← inner_self, inner_indicator_indicator, inf_idem, dist_eq_val_add_sub S T]
theorem mean_indicator : (indicator S).mean = val S := by simp [mean, lovasz_indicator, val_bot]
theorem continuous_indicator : Continuous (indicator : L → RealFiltration L) := by
  rw [continuous_iff_continuous_dist]
  simp only [dist_indicator_indicator]
  fun_prop
theorem norm_const (c : ℝ) : ‖(const c : RealFiltration L)‖ = |c| * √(val (⊤ : L)) := by
  rw [← sq_eq_sq₀ (CatZeroCone.norm_nonneg _) (by positivity), mul_pow,
    Real.sq_sqrt (val_nonneg ⊤), ← inner_self, inner_const_right]
  simp [mean_const, sq, mul_assoc]
variable {x y} in
theorem dist_le_of_le_shift {R : ℝ} (hR : 0 ≤ R) (hx : x ≤ y.shift R)
    (hy : y ≤ x.shift R) : dist x y ≤ R * √(val (⊤ : L)) := by
  have product : ⟪x, x.shift R⟫ - ⟪x, y⟫ ≤
      ⟪y.shift R, x.shift R⟫ - ⟪y.shift R, y⟫ := monotone_inner_sub hy hx
  have square : dist x y ^ 2 ≤ R ^ 2 * val (⊤ : L) := by
    simp only [shift_inner, inner_shift, mean_shift, inner_self] at product
    linarith [dist_sq_eq x y, inner_comm x y]
  refine le_of_sq_le_sq ?_ (by positivity)
  rwa [mul_pow, Real.sq_sqrt (val_nonneg ⊤)]
variable {x} in
theorem IsBounded.norm_le {R : ℝ} (h : x.IsBounded R) (hR : 0 ≤ R) : ‖x‖ ≤ R * √(val (⊤ : L)) :=
  dist_le_of_le_shift hR h.2 fun a => by simpa [const, step_shift] using h.1 (a - R)
theorem tail_mul_sq_le (a : ℝ) : tail x.step a * a ^ 2 ≤ ‖x‖ ^ 2 := by
  have le (b) (mem : b ∈ uIoc 0 a) : tail x.step a ≤ tail x.step b := by
    obtain ⟨_, le⟩ | ⟨lt, _⟩ := mem_uIoc.1 mem
    · grind [tail_eq, val_mono (x.antitone_step le)]
    · grind [tail_eq, val_mono (x.antitone_step lt.le)]
  calc _ = 2 * ∫ b in uIoc 0 a, |b - 0| ^ 1 * tail x.step a := by
        rw [integral_mul_const, integral_pow_abs_sub_uIoc]
        grind [sq_abs]
    _ ≤ 2 * ∫ b in uIoc 0 a, |b| * tail x.step b := by
        grw [setIntegral_mono_on (Continuous.integrableOn_uIoc (by fun_prop))
          x.integrable_mul.integrableOn measurableSet_uIoc fun b mem => by grw [le b mem]; simp]
    _ ≤ _ := by
        grw [norm_def, dist_zero_sq_eq_integral, setIntegral_le_integral x.integrable_mul
          (.of_forall fun b => mul_nonneg (abs_nonneg b) (tail_nonneg b))]
theorem inner_sub_inner_eq_lovasz (y' : RealFiltration L) :
    ⟪x, y⟫ - ⟪x, y'⟫ = lovasz (fun S => ⟪indicator S, y⟫ - ⟪indicator S, y'⟫) x := by
  simp only [inner_eq_lovasz x, lovasz, ← integral_sub, integrable_inner_indicator_sub]
  simp only [sub_sub_sub_comm ⟪indicator (x.step _), y⟫ ⟪_, y⟫]
theorem IsBounded.inner_sub_inner_le {z : RealFiltration L} {R : ℝ} (bounded : z.IsBounded R)
    (x y : RealFiltration L) : ⟪z, x⟫ - ⟪z, y⟫ ≤ R * (relVal x y + relVal y x) := by
  have positive : ⟪z, x⟫ - ⟪z, x ⊓ y⟫ ≤ ⟪const R, x⟫ - ⟪const R, x ⊓ y⟫ :=
    monotone_inner_sub inf_le_left bounded.2
  have negative : ⟪const (-R), y⟫ - ⟪const (-R), x ⊓ y⟫ ≤ ⟪z, y⟫ - ⟪z, x ⊓ y⟫ :=
    monotone_inner_sub inf_le_right bounded.1
  simp only [inner_comm (const _), inner_const_right] at positive negative
  simp only [relVal, val_eq_mean, inf_comm y]
  linarith
variable {x} in
theorem monotone_inner_indicator (h : x.step 0 = ⊤) : Monotone fun S => ⟪indicator S, x⟫ := by
  have mono : Monotone (indicator (L := L)) := fun S T le a => by grind [step_indicator]
  have sub_mono : Monotone fun S => ⟪indicator S, x⟫ - ⟪indicator S, const 0⟫ :=
    (monotone_inner_sub (const_le_iff.2 h)).comp mono
  simpa [const_zero] using sub_mono
variable {x T} in
theorem const_le_restrict_iff {c : ℝ} : const c ≤ x.restrict T ↔ T ≤ x.step c :=
  const_le_iff.trans (Subtype.ext_iff.trans inf_eq_left)
variable {x T} in
theorem mul_val_le_inner_indicator {c : ℝ} (h : T ≤ x.step c) : c * val T ≤ ⟪indicator T, x⟫ := by
  simpa only [mean_const, mean_restrict] using! mean_mono (const_le_restrict_iff.2 h)
theorem isClosed_setOf_le_step (c : ℝ) : IsClosed {x : RealFiltration L | T ≤ x.step c} := by
  have continuous : Continuous (restrict · T) :=
    (LipschitzWith.mk_one fun _ _ => dist_mapLipschitz_le _).continuous
  simpa only [← const_le_restrict_iff] using isClosed_le continuous_const continuous
variable {x y} in
theorem splits_iff_forall_step {z : RealFiltration L} :
    Splits y z x ↔ ∀ a, Splits y z (indicator (x.step a)) := by
  have ⟨integrable, defect⟩ := integrable_and_inner_coneAdd_sub y z x
  have ae : Splits y z x ↔ ∀ᵐ a, Splits y z (indicator (x.step a)) := by
    simpa only [← defect, EventuallyEq, Pi.zero_apply, sub_eq_zero] using
      integral_eq_zero_iff_of_nonneg (fun _ => sub_nonneg.2 (inner_add_inner_le ..)) integrable
  have ci := continuous_indicator (L := L)
  have innerCont (w : RealFiltration L) : Continuous fun S => ⟪indicator S, w⟫ := by
    simp only [CatZeroCone.inner_def, CatZeroCone.norm_def]
    exact (((ci.dist continuous_const).pow 2 |>.add continuous_const).sub
      ((ci.dist continuous_const).pow 2)).div_const _
  have closed : IsClosed {S | Splits y z (indicator S)} :=
    isClosed_eq (innerCont _) ((innerCont y).add (innerCont z))
  exact ae.trans ⟨x.step_mem_of_ae closed, .of_forall⟩
end RealFiltration
end

-- Lib.ValuedLattice.RealFiltration.IntegerJumps
section
open Filter Topology Set MeasureTheory MetricLattice CompleteMetricLattice CatZeroCone
open scoped NNReal RealInnerProductSpace
theorem Finset.sum_range_two_mul_sub_sub_one (c : ℝ) (n : ℕ) :
    ∑ j ∈ range n, (2 * (c - j) - 1) = c ^ 2 - (c - n) ^ 2 := by
  induction n <;> grind [sum_range_succ, sum_range_zero]
namespace RealFiltration
variable {L : Type*} [CompleteMetricLattice L] {x y : RealFiltration L} {R S : ℕ}
structure HasIntegerJumps (x : RealFiltration L) (R : ℕ) : Prop where
  step_ceil : ∀ a : ℝ, x.step ⌈a⌉ = x.step a
  isBounded : x.IsBounded R
theorem HasIntegerJumps.isFinite (hx : x.HasIntegerJumps R) : x.IsFinite := by
  refine StepsIn.isFinite (fun a => ?_)
    ((toFinite {⊤, ⊥}).union ((finite_Ioc (-R : ℤ) R).image fun k : ℤ => x.step k))
  by_cases mem : a ∈ Ioc (-R : ℝ) R
  · exact .inr ⟨⌈a⌉, by simpa [Int.lt_ceil, Int.ceil_le] using mem, hx.step_ceil a⟩
  · grind [hx.isBounded.top a, hx.isBounded.bot a]
theorem ofInt_mem_Icc {s : ℤ → L} (anti : Antitone s) (top : s (-R) = ⊤) (bot : s (S + 1) = ⊥) :
    ofInt anti top bot ∈ Icc (const (-R)) (const S) :=
  ⟨const_le_iff.2 (by simpa [ofInt, Int.ceil_neg]),
    le_const_iff.2 fun a ha => eq_bot_mono (anti (Int.lt_ceil.2 (by simpa using ha))) bot⟩
theorem hasIntegerJumps_ofInt {s : ℤ → L} (anti : Antitone s) (top : s (-R) = ⊤)
    (bot : s (R + 1) = ⊥) : (ofInt anti top bot).HasIntegerJumps R :=
  ⟨by simp [ofInt], ofInt_mem_Icc ..⟩
theorem IsBounded.exists_rounding (h : x.IsBounded R) (b : ℤ → ℝ)
    (hb : ∀ k : ℤ, b k ∈ Ioc (k - 1 : ℝ) k) : ∃ z : RealFiltration L,
    z.HasIntegerJumps R ∧ (∀ a, z.step a = x.step (b ⌈a⌉)) ∧ dist x z ≤ √(val (⊤ : L)) := by
  let z := ofInt (s := fun k => x.step (b k)) (m := -R) (n := R + 1)
    (antitone_int_of_succ_le fun k => x.antitone_step (by grind [hb k, hb (k + 1)]))
    (h.top _ (by simpa using (hb (-R)).2)) (h.bot _ (by simpa using (hb (R + 1)).1))
  have above : x ≤ z.shift 1 :=
    fun a => x.antitone_step (by linarith [(hb ⌈a - 1⌉).2, Int.ceil_lt_add_one (a - 1)])
  have below : z ≤ x.shift 1 :=
    fun a => x.antitone_step (by linarith [(hb ⌈a⌉).1, Int.le_ceil a])
  exact ⟨z, hasIntegerJumps_ofInt .., fun _ => rfl,
    by simpa using dist_le_of_le_shift zero_le_one above below⟩
theorem IsFinite.exists_hasIntegerJumps_lovasz_le (fin : x.IsFinite) (bounded : x.IsBounded R)
    {𝒟 : Set L} (steps : x.StepsIn 𝒟) (χ : L → ℝ) :
    ∃ z : RealFiltration L, z.HasIntegerJumps R ∧ z.StepsIn 𝒟 ∧
      lovasz χ x ≤ lovasz χ z ∧ dist x z ≤ √(val (⊤ : L)) := by
  have best (k : ℤ) : ∃ b ∈ Ioc (k - 1 : ℝ) k, ∀ a ∈ Ioc (k - 1 : ℝ) k, χ (x.step a) ≤
      χ (x.step b) := by
    simpa only [exists_mem_image, forall_mem_image] using! exists_max_image
      (x.step '' Ioc (k - 1 : ℝ) k) χ (fin.subset (image_subset_range ..)) (by simp)
  choose b mem max using best
  obtain ⟨z, integer, step_eq, near⟩ := bounded.exists_rounding b mem
  have le (a) : χ (x.step a) ≤ χ (z.step a) := step_eq a ▸ max ⌈a⌉ a (Int.ceil_eq_iff.1 rfl)
  refine ⟨z, integer, fun a => step_eq a ▸ steps _, ?_, near⟩
  exact integral_mono (fin.integrable_sub χ) (integer.isFinite.integrable_sub χ) fun a =>
    sub_le_sub_right (le a) _
theorem relVal_smul (c : ℝ≥0) (x y : RealFiltration L) :
    relVal (c • x) (c • y) = c * relVal x y := by
  simp [relVal, val_eq_mean, ← RealFiltration.smul_inf, mean_smul, mul_sub]
section Sum
variable (ceil : ∀ a : ℝ, x.step ⌈a⌉ = x.step a) (bounds : x ∈ Icc (const (-R)) (const S))
  {χ : L → ℝ} (bot : χ ⊥ = 0)
include ceil bot
theorem integral_mul_sub_eq_sum (low : const (-R) ≤ x)
    (high : ∀ a > (S : ℝ), χ (x.step a) = 0) {w : ℝ → ℝ} (hw : Continuous w) :
    ∫ a, w a * (χ (x.step a) - χ (step 0 a)) =
      ∑ j ∈ Finset.range (S + R), (∫ a in (S - j - 1)..(S - j), w a) * χ (x.step (S - j)) -
        (∫ a in -R..0, w a) * χ ⊤ := by
  let box (p q : ℝ) := (Ioc p q).indicator w
  have steps (a) : box (-R) S a * χ (x.step a) =
      ∑ j ∈ Finset.range (S + R), box (S - j - 1) (S - j) a * χ (x.step (S - j)) := by
    have unit (j : ℕ) : a ∈ Ioc (S - j - 1 : ℝ) (S - j) ↔ ⌈a⌉ = S - j := by simp [Int.ceil_eq_iff]
    have range : a ∈ Ioc (-R : ℝ) S ↔ ⌈a⌉ ∈ Ioc (-R : ℤ) S := by simp [Int.lt_ceil, Int.ceil_le]
    simp only [box, indicator_apply, unit, range]
    split_ifs with inside
    ·
      obtain ⟨j, lt, top⟩ : ∃ j < S + R, ⌈a⌉ = S - j := ⟨(S - ⌈a⌉).toNat, by grind⟩
      simp [top, lt, ← ceil a]
    ·
      rw [zero_mul, Finset.sum_eq_zero (by grind)]
  have boxes (a) : w a * (χ (x.step a) - χ (step 0 a)) =
      box (-R) S a * χ (x.step a) - box (-R) 0 a * χ ⊤ := by
    have top (le : a ≤ -R) : x.step a = ⊤ := const_le_iff.1 ((const_mono le).trans low)
    simp only [box, indicator_apply, step_zero, apply_ite χ, bot]
    grind [R.cast_nonneg (α := ℝ), S.cast_nonneg (α := ℝ)]
  have integrable (p q c) : Integrable (box p q · * c) :=
    (hw.integrableOn_Ioc.integrable_indicator measurableSet_Ioc).mul_const c
  have value {p q} (le : p ≤ q) (c) : ∫ a, box p q a * c = (∫ a in p..q, w a) * c := by
    simp [box, integral_mul_const, integral_indicator, intervalIntegral.integral_of_le le]
  simp only [boxes]
  simp only [steps]
  simp [integral_sub, integral_finsetSum, integrable_finsetSum, integrable, value]
include bounds
theorem lovasz_eq_sum_of_mem_Icc :
    lovasz χ x = ∑ j ∈ Finset.range (S + R), χ (x.step (S - j)) - R * χ ⊤ := by
  simpa [lovasz] using integral_mul_sub_eq_sum ceil bot bounds.1
    (le_const_iff.1 bounds.2 · · ▸ bot) continuous_one
omit bot in
theorem inner_indicator_eq_sum (T : L) :
    ⟪indicator T, x⟫ = ∑ j ∈ Finset.range (S + R), val (T ⊓ x.step (S - j)) - R * val T := by
  simp [inner_indicator_eq_lovasz_val_inf, lovasz_eq_sum_of_mem_Icc ceil bounds, val_bot]
omit bot in
theorem norm_sq_eq_sum : ‖x‖ ^ 2 =
    ∑ j ∈ Finset.range (S + R), (2 * (S - j) - 1) * val (x.step (S - j)) + R ^ 2 * val (⊤ : L) := by
  have unit (c : ℝ) : 2 * ∫ a in (c - 1)..c, a = 2 * c - 1 := by grind [integral_id]
  have negative : 2 * ∫ a in (-R : ℝ)..0, a = -R ^ 2 := by grind [integral_id]
  have signs (a : ℝ) : |a| * tail x.step a = a * (val (x.step a) - val (step (L := L) 0 a)) := by
    grind [tail_eq, step_zero, val_bot]
  simp only [norm_def, dist_zero_sq_eq_integral, signs]
  rw [integral_mul_sub_eq_sum ceil val_bot bounds.1
    (le_const_iff.1 bounds.2 · · ▸ val_bot) continuous_id', mul_sub, Finset.mul_sum]
  simp only [← mul_assoc, unit, negative, neg_mul, sub_neg_eq_add]
end Sum
namespace HasIntegerJumps
theorem zero : (0 : RealFiltration L).HasIntegerJumps 0 where
  step_ceil a := by simp [step_zero, Int.ceil_le]
  isBounded := by simp [IsBounded, const_zero]
theorem mono (hx : x.HasIntegerJumps R) (le : R ≤ S) : x.HasIntegerJumps S :=
  ⟨hx.step_ceil, hx.isBounded.mono (mod_cast le)⟩
theorem inf (hx : x.HasIntegerJumps R) (hy : y.HasIntegerJumps R) : (x ⊓ y).HasIntegerJumps R where
  step_ceil := by simp [step_inf, hx.step_ceil, hy.step_ceil]
  isBounded := ⟨le_inf hx.isBounded.1 hy.isBounded.1, inf_le_of_left_le hx.isBounded.2⟩
theorem sup (hx : x.HasIntegerJumps R) (hy : y.HasIntegerJumps R) : (x ⊔ y).HasIntegerJumps R where
  step_ceil := by simp [step_sup, hx.step_ceil, hy.step_ceil]
  isBounded := ⟨le_sup_of_le_left hx.isBounded.1, sup_le hx.isBounded.2 hy.isBounded.2⟩
theorem truncate (hx : x.HasIntegerJumps S) (R : ℕ) : (x.truncate R).HasIntegerJumps R := by
  refine ⟨fun a => ?_, x.isBounded_truncate R⟩
  have low : (⌈a⌉ : ℝ) ≤ -R ↔ a ≤ -R := mod_cast Int.ceil_le (z := -R)
  have high : (⌈a⌉ : ℝ) ≤ R ↔ a ≤ R := mod_cast Int.ceil_le (z := R)
  simp [step_truncate, low, high, hx.step_ceil]
theorem natCast_smul (hx : x.HasIntegerJumps R) (n : ℕ) :
    ((n : ℝ≥0) • x).HasIntegerJumps (n * R) := by
  obtain rfl | pos := n.eq_zero_or_pos
  · simpa using zero
  refine ⟨fun a => ?_, by simpa using hx.isBounded.smul n⟩
  have ceil : ⌈(⌈a⌉ / n : ℝ)⌉ = ⌈a / n⌉ := eq_of_forall_ge_iff fun k => by
    simp only [Int.ceil_le, div_le_iff₀ (Nat.cast_pos.2 pos : (0 : ℝ) < n)]
    exact_mod_cast Int.ceil_le
  simp [step_smul, pos.ne', ← hx.step_ceil (_ / _), ceil]
theorem eq_smul (hx : x.HasIntegerJumps R) {c : ℝ≥0} (ne : c ≠ 0) (means : y.mean = c * x.mean)
    (le : ∀ j : ℕ, x.step (R - j) ≤ y.step (c * (R - j))) : y = c • x := by
  refine (eq_of_le_of_mean_le (fun a => ?_) (by rw [mean_smul, means])).symm
  rw [step_smul ne]
  obtain high | low := lt_or_ge (R : ℝ) (a / c)
  · simp [hx.isBounded.bot _ high]
  obtain ⟨j, hj⟩ : ∃ j : ℕ, ⌈a / c⌉ + j = R := Int.le.dest (Int.ceil_le.2 (mod_cast low))
  have ceil_eq : (⌈a / c⌉ : ℝ) = R - j := eq_sub_of_add_eq (mod_cast hj)
  have level : a ≤ c * (R - j) :=
    (div_le_iff₀' (by positivity)).1 ((Int.le_ceil _).trans_eq ceil_eq)
  grw [← hx.step_ceil, ceil_eq, le, y.antitone_step level]
theorem lovasz_eq_sum (hx : x.HasIntegerJumps R) {χ : L → ℝ} (bot : χ ⊥ = 0) :
    lovasz χ x = ∑ j ∈ Finset.range (2 * R), χ (x.step (R - j)) - R * χ ⊤ :=
  two_mul R ▸ lovasz_eq_sum_of_mem_Icc hx.step_ceil hx.isBounded bot
theorem relVal_eq_sum (hx : x.HasIntegerJumps R) (meet : (x ⊓ y).HasIntegerJumps R) :
    relVal x y = ∑ j ∈ Finset.range (2 * R), relVal (x.step (R - j)) (y.step (R - j)) := by
  simp [relVal, val_eq_mean, mean, hx.lovasz_eq_sum val_bot, meet.lovasz_eq_sum val_bot, step_inf]
end HasIntegerJumps
section StepsIn
variable {𝒟 : Set L} (steps : x.StepsIn 𝒟) (top : ⊤ ∈ 𝒟) (bot : ⊥ ∈ 𝒟)
include steps top bot
theorem StepsIn.exists_hasIntegerJumps :
    ∃ y R, HasIntegerJumps y R ∧ y.StepsIn 𝒟 ∧ dist x y ≤ 1 + √(val (⊤ : L)) := by
  obtain ⟨R, cut : dist (x.truncate R) x < 1⟩ :=
    (Metric.tendsto_nhds.1 x.tendsto_truncate 1 one_pos).exists
  obtain ⟨y, integer, step_eq, rounded⟩ := (x.isBounded_truncate R).exists_rounding (↑) (by simp)
  refine ⟨y, R, integer, fun a => step_eq a ▸ steps.truncate top bot R _, ?_⟩
  grw [dist_triangle_left x y (x.truncate R), cut, rounded]
theorem StepsIn.mem_closure :
    x ∈ closure {y : RealFiltration L | y.IsFinite ∧ y.StepsIn 𝒟 ∧ ∃ R, y.IsBounded R} := by
  refine Metric.mem_closure_iff.2 fun ε pos => ?_
  obtain ⟨t, t_pos, small⟩ := exists_pos_mul_lt pos (1 + √(val (⊤ : L)))
  lift t to ℝ≥0 using t_pos.le
  obtain ⟨y, R, integer, mem, near⟩ := (steps.smul top bot t⁻¹).exists_hasIntegerJumps top bot
  refine ⟨t • y, ⟨integer.isFinite.smul t, mem.smul top bot t, _, integer.isBounded.smul t⟩, ?_⟩
  grw [← smul_inv_smul₀ (mod_cast t_pos.ne' : t ≠ 0) x, dist_smul_smul, near, mul_comm, small]
end StepsIn
theorem dense_isFinite : Dense {x : RealFiltration L | x.IsFinite} := fun _ =>
  closure_mono (fun _ => And.left) (StepsIn.mem_closure (𝒟 := univ) mem_univ trivial trivial)
end RealFiltration
end

-- Lib.ValuedLattice.RealFiltration.Map
section
open Filter Topology Set MeasureTheory MetricLattice CompleteMetricLattice CatZeroCone
open scoped NNReal RealInnerProductSpace
variable {L L' : Type*} [CompleteMetricLattice L] [CompleteMetricLattice L']
namespace RealFiltration
variable (f : MetricLatticeHom L L') (x y : RealFiltration L)
noncomputable def map : RealFiltration L' :=
  x.mapLipschitz f.toBoundedOrderHom f.lipschitzWith
theorem step_map (a : ℝ) : (x.map f).step a = f (x.step a) := rfl
theorem map_indicator (S : L) : (indicator S).map f = indicator (f S) := by
  apply RealFiltration.ext
  intro a
  simp only [step_map, step_indicator, apply_ite f.toFun, f.map_top', f.map_bot']
theorem map_zero : (0 : RealFiltration L).map f = 0 :=
  (map_indicator f ⊥).trans (congrArg indicator f.map_bot')
theorem lovasz_map (χ : L' → ℝ) : lovasz χ (x.map f) = lovasz (fun a => χ (f a)) x :=
  lovasz_mapLipschitz ..
theorem mean_map : (x.map f).mean = x.mean := by simp only [mean, lovasz_map, f.val_map]
theorem norm_map : ‖x.map f‖ = ‖x‖ := by
  have tails (a) : tail (x.map f).step a = tail x.step a := by
    simp only [tail_eq, step_map, ← f.map_top', f.val_map]
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).1 (by simp only [dist_zero_sq_eq_integral, tails])
theorem map_shift (c : ℝ) : (x.shift c).map f = (x.map f).shift c := rfl
theorem map_const (c : ℝ) : (const c : RealFiltration L).map f = const c := by
  rw [const, const, map_shift, map_zero]
theorem map_mono : Monotone (map f) := fun _ _ le a => f.monotone' (le a)
variable {x}
theorem IsFinite.map (h : x.IsFinite) : (x.map f).IsFinite :=
  (h.image f).subset (range_comp f x.step).subset
theorem HasIntegerJumps.map {R : ℕ} (h : x.HasIntegerJumps R) : (x.map f).HasIntegerJumps R where
  step_ceil a := congrArg f (h.step_ceil a)
  isBounded := by simpa only [IsBounded, map_const] using (map_mono f).mapsTo_Icc h.isBounded
variable (x)
theorem dist_map_le : dist (x.map f) (y.map f) ≤ dist x y := dist_mapLipschitz_le f.lipschitzWith
theorem lipschitzWith_map : LipschitzWith 1 (map f) :=
  LipschitzWith.mk_one (dist_map_le f)
theorem continuous_map : Continuous (map f) := (lipschitzWith_map f).continuous
theorem isNormPreservingContraction_map :
    IsNormPreservingContraction (map f) := ⟨norm_map f, dist_map_le f⟩
theorem map_smul (t : ℝ≥0) (x : RealFiltration L) : (t • x).map f = t • x.map f :=
  (isNormPreservingContraction_map f).map_smul ..
theorem isConeEmbedding_map (map_inf : ∀ a b, f (a ⊓ b) = f a ⊓ f b) : IsConeEmbedding (map f) :=
  ⟨fun _ _ => by simp only [inner_eq_lovasz_lovasz, lovasz_map, ← map_inf, f.val_map]⟩
end RealFiltration
end

-- Lib.ValuedLattice.RealFiltration.LimitMap
section
open Filter Topology CatZeroCone CatZeroCone.Ultralimit
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace MetricLatticeHom
variable {L L' : Type*} [CompleteMetricLattice L] [CompleteMetricLattice L']
  (f : MetricLatticeHom L L') (ξ : Ultrapower (RealFiltration L)) {x : ℕ → RealFiltration L}
def mapUltralimit : Ultrapower (RealFiltration L') := ξ.map fun _ => RealFiltration.map f
variable {ξ} in
theorem represents_mapUltralimit (hx : Represents x ξ) :
    Represents (fun i => (x i).map f) (mapUltralimit f ξ) :=
  hx.map (fun _ => RealFiltration.lipschitzWith_map f) fun _ => RealFiltration.map_zero f
variable {f} in
theorem mapUltralimit_mapUltralimit {L'' : Type*} [CompleteMetricLattice L'']
    {g : MetricLatticeHom L' L''} {h : MetricLatticeHom L L''} (eq : ∀ a, g (f a) = h a) :
    g.mapUltralimit (f.mapUltralimit ξ) = h.mapUltralimit ξ :=
  (g.represents_mapUltralimit (f.represents_mapUltralimit ξ.represents_out)).unique
    (h.represents_mapUltralimit ξ.represents_out) fun _ => RealFiltration.ext fun _ => eq _
theorem isNormPreservingContraction_mapUltralimit :
    IsNormPreservingContraction f.mapUltralimit where
  map_norm ξ := tendsto_nhds_unique (represents_mapUltralimit f ξ.represents_out).tendsto_norm <| by
    simpa only [RealFiltration.norm_map] using ξ.represents_out.tendsto_norm
  dist_le ξ η := by
    simpa using! dist_map_le (fun _ => RealFiltration.lipschitzWith_map f)
      (fun _ => RealFiltration.map_zero f) ξ η
end MetricLatticeHom
namespace RealFiltration
variable {L L' : Type*} [CompleteMetricLattice L] [CompleteMetricLattice L'] {q : ℕ → ℝ≥0}
  {ξ : Ultrapower (RealFiltration L)} {w : ℕ → RealFiltration L} {R : ℕ → ℕ}
variable (q ξ w R) in
structure IsIntegralApproximation : Prop where
  hasIntegerJumps i : (w i).HasIntegerJumps (R i)
  represents : Represents (fun i => (q i)⁻¹ • w i) ξ
namespace IsIntegralApproximation
variable (h : IsIntegralApproximation q ξ w R)
include h
theorem map (f : MetricLatticeHom L L') :
    IsIntegralApproximation q (f.mapUltralimit ξ) (fun i => (w i).map f) R :=
  ⟨fun i => (h.hasIntegerJumps i).map f, by
    simpa only [map_smul] using f.represents_mapUltralimit h.represents⟩
theorem natCast_smul (m : ℕ) :
    IsIntegralApproximation q ((m : ℝ≥0) • ξ) (fun i => (m : ℝ≥0) • w i) (m * R ·) :=
  ⟨fun i => (h.hasIntegerJumps i).natCast_smul m, by
    simpa only [smul_comm (m : ℝ≥0)] using h.represents.smul m⟩
end IsIntegralApproximation
end RealFiltration
end
end

-- Lib.ValuedLattice.RealFiltration.Rescale
section
open MeasureTheory MetricLattice CompleteMetricLattice
open scoped RealInnerProductSpace CatZeroCone
def MetricLattice.Rescaled (L : Type*) (_n : ℕ+) := L
variable {L : Type*} [CompleteMetricLattice L] (n : ℕ+)
noncomputable instance : MetricSpace (Rescaled L n) where
  dist (a b : L) := dist a b / n
  dist_self (a : L) := by simp
  dist_comm (a b : L) := by rw [dist_comm]
  dist_triangle (a b c : L) := by grw [dist_triangle a b c, add_div]
  eq_of_dist_eq_zero {a b : L} zero := by simpa using! zero
noncomputable instance : CompleteMetricLattice (Rescaled L n) where
  toLattice := inferInstanceAs (Lattice L)
  toBoundedOrder := inferInstanceAs (BoundedOrder L)
  val (a : L) := val a / n
  val_sup_add_val_inf (a b : L) := by
    simpa only [add_div] using! congrArg (· / (n : ℝ)) (val_sup_add_val_inf a b)
  dist_eq (a b : L) := by simpa only [sub_div] using! congrArg (· / (n : ℝ)) (dist_eq a b)
  val_bot := by simpa only [zero_div] using! congrArg (· / (n : ℝ)) (val_bot (L := L))
  toCompleteSpace := by
    let f : Rescaled L n →ᵈ L :=
      .mkOfDistEq id ⟨n, by simp, fun a b => (mul_div_cancel₀ _ (by simp)).symm⟩
    exact ((Dilation.isUniformInducing f).completeSpace_congr Function.surjective_id).2
      inferInstance
namespace RealFiltration
variable (x y : RealFiltration L)
noncomputable def rescale : RealFiltration (Rescaled L n) :=
  x.mapLipschitz (L' := Rescaled L n) (.id L)
    (.mk_one fun _ _ => div_le_self dist_nonneg (mod_cast n.pos))
theorem rescale_coneAdd : ((ConeAdd.coneAdd x y)).rescale n = (ConeAdd.coneAdd (x.rescale n) (y.rescale n)) :=
  eq_coneAdd_of_step_mem_uIcc (step_coneAdd_mem_uIcc x y)
theorem inner_rescale : ⟪x.rescale n, y.rescale n⟫ = (n : ℝ)⁻¹ * ⟪x, y⟫ := by
  simp only [inner_eq_lovasz_lovasz, ← lovasz_const_mul]
  simp only [← div_eq_inv_mul]
  rfl
end RealFiltration
end

-- Lib.ValuedLattice.RealFiltration.LimitLattice
section
open Filter Topology MetricLattice RealFiltration IsSortingLattice
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace CatZeroCone.Ultralimit
variable {I : Type*} {𝒰 : Ultrafilter I}
section Lattice
variable {X : I → Type*} [∀ i, CatZeroCone (X i)] [∀ i, Lattice (X i)] {x y : ∀ i, X i}
  {ξ η : Ultralimit 𝒰 X}
instance : Max (Ultralimit 𝒰 X) := ⟨fun ξ η => ofFamily 𝒰 fun i => ξ.out i ⊔ η.out i⟩
instance : Min (Ultralimit 𝒰 X) := ⟨fun ξ η => ofFamily 𝒰 fun i => ξ.out i ⊓ η.out i⟩
variable [∀ i, IsSortingLattice (X i) 2]
theorem Represents.sup (hx : Represents x ξ) (hy : Represents y η) :
    Represents (fun i => x i ⊔ y i) (ξ ⊔ η) :=
  hx.map₂ (K := 1) hy (by simp [dist_sup_le]) fun _ => sup_idem 0
theorem Represents.inf (hx : Represents x ξ) (hy : Represents y η) :
    Represents (fun i => x i ⊓ y i) (ξ ⊓ η) :=
  hx.map₂ (K := 1) hy (by simp [dist_inf_le]) fun _ => inf_idem 0
instance : Lattice (Ultralimit 𝒰 X) := by
  refine .mk' ?_ ?_ ?_ ?_ ?_ ?_
  all_goals
    intros
    apply Represents.unique
    · apply_rules [Represents.sup, Represents.inf, represents_out]
    · apply_rules [Represents.sup, Represents.inf, represents_out]
    · exact fun _ => by order
theorem Represents.le (hx : Represents x ξ) (hy : Represents y η) (le : x ≤ y) : ξ ≤ η :=
  sup_eq_right.1 ((hx.sup hy).unique hy fun i => sup_eq_right.2 (le i))
theorem exists_represents_le (le : ξ ≤ η) :
    ∃ x y, Represents x ξ ∧ Represents y η ∧ ∀ i, x i ≤ y i :=
  ⟨_, _, inf_of_le_left le ▸ ξ.represents_out.inf η.represents_out, η.represents_out,
    fun _ => inf_le_right⟩
theorem monotone_of_represents {J : Type*} {𝒱 : Ultrafilter J} {Y : J → Type*}
    [∀ j, CatZeroCone (Y j)] [∀ j, Lattice (Y j)] [∀ j, IsSortingLattice (Y j) 2]
    {f : Ultralimit 𝒰 X → Ultralimit 𝒱 Y} {g : (∀ i, X i) → ∀ j, Y j}
    (represents : ∀ {x ξ}, Represents x ξ → Represents (g x) (f ξ)) (monotone : Monotone g) :
    Monotone f := fun _ _ le =>
  have ⟨_, _, hx, hy, le⟩ := exists_represents_le le
  (represents hx).le (represents hy) (monotone le)
instance : IsSortingLattice (Ultralimit 𝒰 X) 2 where
  sort ξ ξ' η η' := by
    refine le_of_tendsto_of_tendsto' (b := 𝒰) ?_ ?_ fun i =>
      sort (ξ.out i) (ξ'.out i) (η.out i) (η'.out i)
    all_goals apply_rules (transparency := .instances) [Tendsto.add, Tendsto.pow,
      Represents.tendsto_dist, Represents.sup, Represents.inf, represents_out]
end Lattice
variable {L : Type*} [CompleteMetricLattice L]
  {x y : ℕ → RealFiltration L} {ξ η : Ultrapower (RealFiltration L)}
variable (ξ) in
def shift (c : ℝ) : Ultrapower (RealFiltration L) := (ConeAdd.coneAdd ξ (ofConst _ (const c)))
variable (ξ) in
def truncate (R : ℝ≥0) : Ultrapower (RealFiltration L) :=
  ξ ⊓ ofConst _ (const R) ⊔ ofConst _ (const (-R))
variable (ξ) in
def mean : ℝ := ⟪ξ, ofConst _ (const (L := L) 1)⟫
namespace Represents
variable (hx : Represents x ξ)
include hx
theorem shift (c : ℝ) : Represents (fun i => (x i).shift c) (ξ.shift c) := by
  simpa only [coneAdd_const] using! hx.coneAdd (.const (RealFiltration.const c))
theorem truncate (R : ℝ≥0) : Represents (fun i => (x i).truncate R) (ξ.truncate R) :=
  (hx.inf (.const _)).sup (.const _)
theorem tendsto_mean : Tendsto (fun i => (x i).mean) (hyperfilter ℕ) (𝓝 ξ.mean) := by
  simpa only [inner_const_right, one_mul] using! hx.tendsto_inner (.const (RealFiltration.const 1))
end Represents
variable (ξ η)
theorem monotone_coneAdd : Monotone ((ConeAdd.coneAdd ξ ·)) :=
  monotone_of_represents (ξ.represents_out.coneAdd ·) fun _ _ le i => coneAdd_mono le_rfl (le i)
theorem inner_shift (c : ℝ) : ⟪ξ, η.shift c⟫ = ⟪ξ, η⟫ + c * ξ.mean :=
  have ⟨hx, hy⟩ := And.intro ξ.represents_out η.represents_out
  tendsto_nhds_unique (hx.tendsto_inner (hy.shift c)) <| by
    simpa only [RealFiltration.inner_shift] using
      (hx.tendsto_inner hy).add (hx.tendsto_mean.const_mul c)
instance : ValuedLattice (Ultrapower (RealFiltration L)) where
  val := mean
  val_sup_add_val_inf ξ η :=
    have ⟨hx, hy⟩ := And.intro ξ.represents_out η.represents_out
    tendsto_nhds_unique ((hx.sup hy).tendsto_mean.add (hx.inf hy).tendsto_mean) <| by
      simpa only [mean_sup_add_mean_inf] using hx.tendsto_mean.add hy.tendsto_mean
  val_mono _ _ le :=
    have ⟨_, _, hx, hy, le⟩ := exists_represents_le le
    le_of_tendsto_of_tendsto' hx.tendsto_mean hy.tendsto_mean fun i => mean_mono (le i)
theorem dist_truncate_le (R : ℝ≥0) : dist (ξ.truncate R) (η.truncate R) ≤ dist ξ η := by
  grw [truncate, truncate, dist_sup_le, dist_inf_le]
  simp
theorem smul_truncate_mem_Icc {ϱ r : ℝ≥0} {R : ℝ} (le : ϱ * r ≤ R) :
    ϱ • ξ.truncate r ∈ Set.Icc (ofConst _ (const (-R))) (ofConst _ (const R)) :=
  have hx : Represents (fun i => ϱ • (ξ.out i).truncate r) (ϱ • ξ.truncate r) :=
    (ξ.represents_out.truncate r).smul ϱ
  have bounded (i) : const (-R) ≤ ϱ • (ξ.out i).truncate r ∧ ϱ • (ξ.out i).truncate r ≤ const R :=
    ((isBounded_truncate (ξ.out i) r).smul ϱ).mono le
  ⟨(Represents.const _).le hx fun i => (bounded i).1, hx.le (.const _) fun i => (bounded i).2⟩
end CatZeroCone.Ultralimit
end
end

-- New.Foundations.RankModule.Filtration
section
open ValuedModule
open scoped NNReal RealInnerProductSpace CatZeroCone
variable {R : Type} [CommRing R] {M : RankModule R} {ι : Type} [Fintype ι]
namespace RankModule
variable (M) in
abbrev Filtration : Type 1 := RealFiltration (M.Sub Unit)
namespace Filtration
open MeasureTheory MetricLattice RealFiltration
section Pi
variable {J κ : Type} [Fintype J] [Fintype κ] (e : (Σ _ : J, κ) ≃ ι)
  (y y' : J → RealFiltration (M.Sub κ))
noncomputable def pi : RealFiltration (M.Sub ι) where
  step a := Sub.pi e fun j => (y j).step a
  antitone_step _ _ le := Sub.pi_mono fun j => (y j).antitone_step le
  continuousWithinAt_step a := (ValuedModule.continuous_pi e).continuousAt.comp_continuousWithinAt
    (continuousWithinAt_pi.2 fun j => (y j).continuousWithinAt_step a)
  integrable_mul := by
    have tails (a) : tail (fun a => Sub.pi e (y · |>.step a)) a = ∑ j, tail (y j).step a := by
      by_cases le : a ≤ 0 <;> simp [tail_eq, le, dim_pi, ← Fintype.card_congr e]
    simpa only [tails, Finset.mul_sum] using
      integrable_finsetSum .univ fun j _ => (y j).integrable_mul
theorem step_pi (a : ℝ) : (pi e y).step a = Sub.pi e fun j => (y j).step a := rfl
theorem pi_const (c : ℝ) : pi (M := M) e (fun _ => const c) = const c := by
  apply RealFiltration.ext
  intro a
  by_cases le : a ≤ c <;> simp [step_pi, step_const, le]
theorem pi_zero : pi (M := M) e (fun _ => 0) = 0 := by simpa only [const_zero] using pi_const e 0
theorem dist_pi_sq : dist (pi e y) (pi e y') ^ 2 = ∑ j, dist (y j) (y' j) ^ 2 := by
  have gap (q) : levelGap (pi e y) (pi e y') q = ∑ j, levelGap (y j) (y' j) q := by
    by_cases lt : q.2 < q.1 <;> simp [levelGap, lt, relVal, step_pi, Sub.pi_inf_pi, dim_pi]
  simp only [dist_sq_eq_integral, gap, ← Finset.mul_sum]
  rw [integral_finsetSum _ fun j _ => integrable_levelGap ..]
theorem inner_pi : ⟪pi e y, pi e y'⟫ = ∑ j, ⟪y j, y' j⟫ := by
  have norm (y) : ‖pi (M := M) e y‖ ^ 2 = ∑ j, ‖y j‖ ^ 2 := by
    simpa only [CatZeroCone.norm_def, pi_zero] using dist_pi_sq e y fun _ => 0
  simp [CatZeroCone.inner_def, norm, dist_pi_sq, ← Finset.sum_div, Finset.sum_add_distrib]
theorem mean_pi : (pi e y).mean = ∑ j, (y j).mean := by
  simpa [pi_const, inner_const_right] using inner_pi e y fun _ => const 1
theorem pi_coneAdd : pi e (fun j => (ConeAdd.coneAdd (y j) (y' j))) = (ConeAdd.coneAdd (pi e y) (pi e y')) := by
  refine (eq_of_le_of_mean_le (coneAdd_le fun a b => ?_) ?_).symm
  · exact Sub.pi_inf_pi.trans_le (Sub.pi_mono fun _ => step_inf_step_le_step_coneAdd ..)
  · simp [mean_pi, mean_coneAdd, Finset.sum_add_distrib]
end Pi
noncomputable abbrev box (y : ι → M.Filtration) : RealFiltration (M.Sub ι) := pi (.sigmaPUnit ι) y
noncomputable abbrev pow (x : M.Filtration) (ι : Type) [Fintype ι] : RealFiltration (M.Sub ι) :=
  box fun _ => x
theorem pow_unit (x : M.Filtration) : x.pow Unit = x := RealFiltration.ext fun _ => Sub.pow_unit _
theorem shift_pow (x : M.Filtration) (c : ℝ) : pow (x.shift c) ι = (x.pow ι).shift c :=
  rfl
end Filtration
open RealFiltration MeasureTheory in
theorem inner_indicator_supermodular {κ : Type} [Fintype κ] {X : RealFiltration (M.Sub ι)}
    {Y : RealFiltration (M.Sub κ)} {S : M.Sub ι} {t : Matrix κ ι R}
    (maps : ∀ a, t ∈ (S ⊓ X.step a).hom (Y.step a)) (T : M.Sub κ) :
    ⟪indicator S, X⟫ + ⟪indicator T, Y⟫ ≤
      ⟪indicator (S.infComap t T), X⟫ + ⟪indicator (S.mapSup t T), Y⟫ := by
  simp only [inner_indicator_eq_lovasz_val_inf, lovasz, ← integral_add, integrable_val_inf_sub]
  have integrable (S T) := (X.integrable_val_inf_sub S).add (Y.integrable_val_inf_sub T)
  refine integral_mono (integrable ..) (integrable ..) fun a => ?_
  simp only [step_zero]
  split_ifs <;> simp only [inf_top_eq, inf_bot_eq] <;>
    linarith [val_mapSup_add_val_infComap S t T, dim_inf_add_dim_inf_le (maps a) T]
end RankModule
namespace ValuedModule.Reduction
variable {O S : Type} [CommRing O] [CommRing S] [Algebra O R] {σ : O →+* S} {N : RankModule S}
  (r : M.Reduction σ N) (x : M.Filtration)
noncomputable def subspaceHom : MetricLatticeHom (M.Sub ι) (N.Sub ι) where
  toOrderHom := ⟨_, r.isLax.monotone⟩
  val_map := r.dim_app
  map_top' := r.app_top
theorem map_pow : (x.pow ι).map r.subspaceHom = RankModule.Filtration.pow (x.map r.subspaceHom) ι :=
  RealFiltration.ext fun a => r.app_pow (x.step a)
theorem map_action {φ : M.Hom M} {ψ : N.Hom N} (h : r.IsEquivariant φ ψ) (x : M.Filtration) :
    (x.map φ.subspaceHom).map r.subspaceHom = (x.map r.subspaceHom).map ψ.subspaceHom :=
  RealFiltration.ext fun c => h (x.step c)
end ValuedModule.Reduction
end

-- Lib.ValuedLattice.OuterMeasure
section
open Set Filter Topology MeasureTheory Metric MetricLattice CompleteMetricLattice
variable {L ι : Type*} [CompleteMetricLattice L] {e : ℝ → ℝ → L} {U V : Set ℝ}
theorem CompleteMetricLattice.val_iSup_le {z : ι → L} {C : ℝ}
    (le : ∀ F : Finset ι, ∑ i ∈ F, val (z i) ≤ C) : val (⨆ i, z i) ≤ C :=
  le_of_tendsto' ((continuous_val.tendsto _).comp (tendsto_finsetSup_iSup z))
    fun F => (val_finset_sup_le_sum F z).trans (le F)
variable (e U) in
noncomputable def outerPart : L :=
  sInf {b | ∀ x ∈ U ∩ Icc 0 1, ∀ᶠ δ in 𝓝[>] 0, e (x - δ) (x + δ) ≤ b}
theorem outerPart_mono : Monotone (outerPart e) := fun _ _ subset =>
  sInf_le_sInf fun _ bound x mem => bound x ⟨subset mem.1, mem.2⟩
theorem le_outerPart_sup {y w : L}
    (le : ∀ b, (∀ x ∈ U ∩ Icc 0 1, ∀ᶠ δ in 𝓝[>] 0, e (x - δ) (x + δ) ≤ b) → y ≤ b ⊔ w) :
    y ≤ outerPart e U ⊔ w := by
  have closed : IsClosed {b | y ≤ b ⊔ w} := isClosed_le (by fun_prop) (by fun_prop)
  refine closed.sInf_mem_of_directedOn le ⟨⊤, by simp⟩
    (InfClosed.codirectedOn fun b hb b' hb' x mem => ?_)
  filter_upwards [hb x mem, hb' x mem] with δ using le_inf
theorem outerPart_union : outerPart e (U ∪ V) = outerPart e U ⊔ outerPart e V := by
  refine le_antisymm (le_outerPart_sup fun b hb => ?_) (outerPart_mono.le_map_sup U V)
  rw [sup_comm b]
  refine le_outerPart_sup fun c hc => sInf_le ?_
  rintro x ⟨mem | mem, unit⟩
  · filter_upwards [hb x ⟨mem, unit⟩] with δ using le_sup_of_le_right
  · filter_upwards [hc x ⟨mem, unit⟩] with δ using le_sup_of_le_left
theorem val_outerPart_le (mono : ∀ {u v u' v'}, u' ≤ u → v ≤ v' → e u v ≤ e u' v')
    (short : ∀ {u v} (k : ℕ), v < u + 2⁻¹ ^ k → val (e u v) ≤ 2⁻¹ ^ k * val (⊤ : L))
    (U) : val (outerPart e U) ≤ val (⊤ : L) * (Measure.real (volume.restrict (Icc (0 : ℝ) 1))) U := by
  refine le_mul_of_forall_lt₀ fun M hM m hm => ?_
  have pos : 0 < M := (val_nonneg ⊤).trans_lt hM
  let radii (x) := {r | ∃ r' > r, val (e (x - r') (x + r')) ≤ M * volume.real (closedBall x r)}
  have small (x) {δ} (hδ : 0 < δ) : ∃ r ∈ radii x, r ∈ Ioo 0 δ := by
    obtain ⟨k, small⟩ : ∃ k : ℕ, 2⁻¹ ^ k < δ := exists_pow_lt_of_lt_one hδ (by norm_num)
    obtain ⟨r, large, lt⟩ : ∃ r > 2⁻¹ ^ k * val (⊤ : L) / M / 2, r < 2⁻¹ ^ k / 2 :=
      exists_between (by simpa [field])
    obtain ⟨r', longer, fits⟩ := exists_between lt
    have hr : 0 < r := large.trans_le' (by positivity [val_nonneg (⊤ : L)])
    refine ⟨r, ⟨r', longer, ?_⟩, hr, by linarith⟩
    grw [short k (by linarith), Real.volume_real_closedBall hr.le, ← large.lt]
    exact le_of_eq (by field)
  obtain ⟨t, r, -, -, good : ∀ x ∈ t, r x ∈ radii x,
      cover : U ∩ Icc 0 1 ⊆ ⋃ x ∈ t, closedBall x (r x),
      total : ∑' x : t, volume (closedBall x.1 (r x)) ≤ volume (U ∩ Icc 0 1) + .ofReal (m - (Measure.real (volume.restrict (Icc (0 : ℝ) 1))) U)⟩ :=
    Besicovitch.exists_closedBall_covering_tsum_measure_le volume
      (ENNReal.ofReal_pos.2 (sub_pos.2 hm)).ne' radii (U ∩ Icc 0 1) fun x _ _ => small x
  rw [← Measure.restrict_apply' measurableSet_Icc] at total
  choose! r' longer le using good
  have below : outerPart e U ≤ ⨆ x : t, e (x - r' x) (x + r' x) := sInf_le fun y mem => by
    obtain ⟨x, centre, near : |y - x| ≤ r x⟩ := mem_iUnion₂.1 (cover mem)
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 (longer x centre))] with δ ⟨_, small⟩
    exact le_iSup_of_le ⟨x, centre⟩ (mono (by grind) (by grind))
  refine (val_mono below).trans (val_iSup_le fun F => ?_)
  calc ∑ x ∈ F, val (e (x - r' x) (x + r' x))
    _ ≤ M * (∑ x ∈ F, volume (closedBall x.1 (r x))).toReal := by
      rw [ENNReal.toReal_sum fun _ _ => measure_closedBall_lt_top.ne, Finset.mul_sum]
      exact Finset.sum_le_sum fun x _ => le x x.2
    _ ≤ M * m := by
      grw [(sum_le_tsum F).trans total, ENNReal.toReal_add_le, ENNReal.toReal_ofReal (by linarith),
        Measure.real, add_sub_cancel]
      finiteness
end
