import Conjectures.Goldbach.RoughMarkedTranslationEnergy.Iso
import Conjectures.Goldbach.RoughMarkedTranslationEnergy.Core

/- Uses carl-joseph-lee’s RoughAllRankHingeIsometry and adapts the product
   bounds and limit from RoughSignedMassFromHinges, SignedHinges.fac_bounds
   and SignedHinges.approximation. -/
open MeasureTheory HingeSpace
noncomputable section
namespace QMark
open Finset Filter Real
open scoped Classical Topology
local instance fibersSigned : MeasurableSpace HingeSpace.Ω := HingeSpace.fibers

private lemma signedSpeed : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
  tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop

private def damped (f : ℝ → ℝ) (n : ℕ) (w : Ω) :=
  A f w.1 w.2 * P ((n:ℝ)+1) w.1 (up w.1 1 w.2)

private lemma dampedMeas {f : ℝ → ℝ} (hf : ContinuousOn f D) (n : ℕ) :
    Measurable (damped f n) := by
  intro s hs k
  have hm : Measurable (P ((n:ℝ)+1) k) := by unfold P; fun_prop
  exact ((Ameas hf k).mul (hm.comp (upMeas k 1))) hs

private lemma productBounds {k : ℕ} {x : Fin (k+1) → ℝ} (hx : ∀ i, 0 < x i) (n : ℕ) :
    0 ≤ P ((n:ℝ)+1) k x ∧ P ((n:ℝ)+1) k x ≤ 1 := by
  have hh (i) (_ : i ∈ univ) : 0 ≤ 1 - exp (-((n:ℝ)+1) * x i) :=
    sub_nonneg.mpr (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (by positivity)) (hx i).le))
  refine ⟨prod_nonneg hh,?_⟩
  simpa [P] using prod_le_prod₀ hh (g := fun _ => (1:ℝ)) (fun i _ => sub_le_self _ (exp_pos _).le)

private lemma dampedLimit (f : ℝ → ℝ) (w : Ω) :
    (∀ n, ‖damped f n w‖ ≤ ‖A f w.1 w.2‖) ∧
      Tendsto (fun n => damped f n w) atTop (𝓝 (A f w.1 w.2)) := by
  obtain ⟨k,y⟩ := w
  simp only [damped]
  by_cases h : ∀ i, 0 < up k 1 y i
  · constructor
    · intro n
      obtain ⟨hp,hq⟩ := productBounds h n
      rw [norm_mul,Real.norm_of_nonneg hp]
      exact mul_le_of_le_one_right (norm_nonneg _) hq
    · have decay (i : Fin (k+1)) :
          Tendsto (fun n : ℕ => exp (-((n:ℝ)+1) * up k 1 y i)) atTop (𝓝 0) := by
        simpa only [neg_mul,Function.comp_def] using
          Real.tendsto_exp_neg_atTop_nhds_zero.comp (signedSpeed.atTop_mul_const (h i))
      have ht : Tendsto (fun n : ℕ => P ((n:ℝ)+1) k (up k 1 y)) atTop (𝓝 1) := by
        simpa only [prod_const_one,sub_zero,P] using
          tendsto_finsetProd (f := fun i (n : ℕ) => 1 - exp (-((n:ℝ)+1) * up k 1 y i))
            (a := fun _ => (1:ℝ)-0) univ (fun i _ => tendsto_const_nhds.sub (decay i))
      simpa only [mul_one] using ht.const_mul (A f k y)
  · have he : A f k y = 0 := by simp [A,mass,h]
    simp [he]

set_option maxHeartbeats 1000000 in
private lemma dampedEntry (f : ℝ → ℝ) (n k : ℕ) (y : Fin k → ℝ) :
    damped f n (inc k y) = ((n:ℝ)+1) *
      mass k 1 (fun x => U f k x * U (E ((n:ℝ)+1)) k x) y := by
  let a := (n:ℝ)+1
  have ha : 0 < a := by unfold a; positivity
  rw [← wt_pair 1 k y (U f k) (U (E a) k)]
  change A f k y * P a k (up k 1 y) =
    a * (wt 1 (inc k y) * U f k (up k 1 y) * B 1 (E a) (inc k y))
  rw [B_exp ha]
  have he : A f k y = wt 1 (inc k y) * U f k (up k 1 y) * (wt 1 (inc k y) * 1) :=
    by simpa only [A,mul_one] using (wt_pair 1 k y (U f k) (fun _ => 1)).symm
  rw [he]
  unfold P phi
  field_simp

private lemma dampedIntegral {f : ℝ → ℝ} (hf : ContinuousOn f D)
    (ha : Integrable (fun w : Ω => A f w.1 w.2) μ) (n : ℕ) :
    (∫ w, damped f n w ∂μ) =
      ((n:ℝ)+1) * ∫ t in Set.Icc 0 1, f t * E ((n:ℝ)+1) t := by
  have hi : Integrable (damped f n) μ :=
    ha.mono (dampedMeas hf n).aestronglyMeasurable
      (Eventually.of_forall fun w => (dampedLimit f w).1 n)
  have hs := (slices hi).2
  simp_rw [dampedEntry, integral_const_mul] at hs
  exact hs.unique (((isometry zero_lt_one hf (cont_E ((n:ℝ)+1)).continuousOn).2).mul_left _)

private def scaled (f : ℝ → ℝ) (a : ℝ) :=
  (Set.Ioc 0 a).indicator (fun x => f (x/a) * exp (-x))

private lemma scaledEq (f : ℝ → ℝ) {a : ℝ} (ha : 0 < a) :
    (∫ x in Set.Ioi (0:ℝ), scaled f a x) =
      a * ∫ t in Set.Icc 0 1, f t * E a t := by
  have sub : Set.Ioc 0 a ⊆ Set.Ioi 0 := fun _ hx => hx.1
  rw [scaled,integral_indicator measurableSet_Ioc,Measure.restrict_restrict_of_subset sub,
    ← intervalIntegral.integral_of_le ha.le, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  have he (x : ℝ) : exp (-x) = E a (x/a) := by
    rw [E,neg_mul,mul_div_cancel₀ _ ha.ne']
  simp_rw [he]
  rw [intervalIntegral.integral_comp_div (fun t => f t * E a t) ha.ne',
    zero_div, div_self ha.ne',smul_eq_mul]

private lemma scaledMem {x a : ℝ} (ha : 0 < a) (hx : x ∈ Set.Ioc 0 a) :
    x/a ∈ D := ⟨div_nonneg hx.1.le ha.le, (div_le_one ha).mpr hx.2⟩

set_option maxHeartbeats 1000000 in
private lemma endpointLimit {f : ℝ → ℝ} (hf : ContinuousOn f D) :
    Tendsto (fun n : ℕ => ((n:ℝ)+1) * ∫ t in Set.Icc 0 1, f t * E ((n:ℝ)+1) t)
      atTop (𝓝 (f 0)) := by
  have eq : (∫ x in Set.Ioi (0:ℝ), f 0 * exp (-x)) = f 0 := by
    rw [integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]
  have eqn (n : ℕ) := scaledEq f (a := (n:ℝ)+1) (by positivity)
  simp_rw [← eqn]
  rw [← eq]
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hm := (norm_nonneg _).trans (hM 0 ⟨le_rfl,zero_le_one⟩)
  apply tendsto_integral_of_dominated_convergence (fun x => M * exp (-x))
  · intro n
    unfold scaled
    rw [aestronglyMeasurable_indicator_iff measurableSet_Ioc]
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioc
    refine ContinuousOn.mul (hf.comp (by fun_prop) ?_) (by fun_prop)
    exact fun _ hx => scaledMem (by positivity) hx
  · exact (integrableOn_exp_neg_Ioi 0).const_mul M
  · intro n
    refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ Set.Ioc 0 ((n:ℝ)+1)
    · rw [scaled, Set.indicator_of_mem hx,norm_mul,Real.norm_of_nonneg (exp_pos _).le]
      exact mul_le_mul_of_nonneg_right (hM _ (scaledMem (by positivity) hx)) (exp_pos _).le
    · rw [scaled, Set.indicator_of_notMem hx,norm_zero]
      exact mul_nonneg hm (exp_pos _).le
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have ht : Tendsto (fun n : ℕ => x/((n:ℝ)+1)) atTop (𝓝[ D ] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨(tendsto_const_nhds (x := x)).div_atTop signedSpeed, ?_⟩
      filter_upwards [signedSpeed.eventually (eventually_ge_atTop x)] with n hn
      exact scaledMem (by positivity) ⟨hx,hn⟩
    have hl := ((hf 0 ⟨le_rfl,zero_le_one⟩).tendsto.comp ht).mul_const (exp (-x))
    apply hl.congr'
    filter_upwards [signedSpeed.eventually (eventually_ge_atTop x)] with n hn
    exact (Set.indicator_of_mem (s := Set.Ioc 0 ((n:ℝ)+1)) (a := x) ⟨hx,hn⟩ (fun t => f (t/((n:ℝ)+1)) * exp (-t))).symm

theorem signed {f : ℝ → ℝ} (hf : ContinuousOn f D)
    (ha : Integrable (fun w : Ω => A f w.1 w.2) μ) :
    HasSum (fun k => ∫ y, A f k y) (f 0) := by
  have hl : Tendsto (fun n => ∫ w, damped f n w ∂μ) atTop
      (𝓝 (∫ w : Ω, A f w.1 w.2 ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun w : Ω => ‖A f w.1 w.2‖)
    · exact fun n => (dampedMeas hf n).aestronglyMeasurable
    · exact ha.norm
    · exact fun n => Eventually.of_forall fun w => (dampedLimit f w).1 n
    · exact Eventually.of_forall fun w => (dampedLimit f w).2
  simp_rw [dampedIntegral hf ha] at hl
  rw [← tendsto_nhds_unique hl (endpointLimit hf)]
  exact (slices ha).2

end QMark
end
