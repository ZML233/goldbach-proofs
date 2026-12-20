import Conjectures.Erdos.P114.M0344
import Mathlib.MeasureTheory.Measure.Portmanteau
import Conjectures.Erdos.P114.M0222
import Conjectures.Erdos.P114.M0170
import Conjectures.Erdos.P114.M0192
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Conjectures.Erdos.P114.M0355
section
noncomputable section
open Polynomial Complex Filter Metric Set MeasureTheory
open scoped Topology ENNReal Classical
namespace EHP
theorem circle_intersection_count_inter_eq_card (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (U : Set ℂ) (θ h : ℝ) :
    curveIntersectionCount (U ∩ lemniscate p) θ h =
      (((circleSlice p (exp ((θ : ℂ) * I)) h).roots.toFinset.filter
        (fun x : ℝ => exp ((θ : ℂ) * I) * ((x : ℂ) + (h : ℂ) * I) ∈ U)).card : ℝ≥0∞) := by
  let u := exp ((θ : ℂ) * I)
  let g : ℝ → ℂ := fun x => u * ((x : ℂ) + (h : ℂ) * I)
  let T := (circleSlice p u h).roots.toFinset.filter (fun x => g x ∈ U)
  have hq0 := circleSlice_ne_zero p hp hn u (norm_exp_ofReal_mul_I θ) h
  have hroot (x : ℝ) : x ∈ (circleSlice p u h).roots.toFinset ↔ ‖p.eval (g x)‖ = 1 := by
    simp only [Multiset.mem_toFinset, mem_roots hq0, IsRoot, circleSlice_eval]
    have H := norm_nonneg (p.eval (g x))
    change ‖p.eval (g x)‖ ^ 2 - 1 = 0 ↔ ‖p.eval (g x)‖ = 1
    constructor <;> intro he <;> nlinarith
  have hmem (x : ℝ) : x ∈ T ↔ g x ∈ U ∩ lemniscate p := by
    simp only [T, Finset.mem_filter, hroot, mem_inter_iff, mem_lemniscate, and_comm]
  have hgi : Function.Injective g := by
    intro x y hxy
    exact ofReal_injective (add_right_cancel (mul_left_cancel₀ (exp_ne_zero _) hxy))
  have heq : {z | z ∈ U ∩ lemniscate p ∧ normalProjection θ z = h} = g '' (T : Set ℝ) := by
    ext z
    constructor
    · rintro ⟨hz, hproj⟩
      obtain ⟨x, hx⟩ := exists_rotated_line_parameter θ h z hproj
      refine ⟨x, (hmem x).mpr ?_, hx⟩
      simpa only [g, u, hx] using hz
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(hmem x).mp hx, normalProjection_rotated_line θ h x⟩
  unfold curveIntersectionCount
  rw [heq, hgi.encard_image, ← (Finset.finite_toSet T).cast_ncard_eq]
  simp only [ncard_coe_finset]
  norm_cast
theorem ae_eventually_circle_open_intersection_count_ge
    (P : ℕ → ℂ[X]) (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (hP : ∀ k, (P k).Monic) (hd : ∀ k, (P k).natDegree = p.natDegree)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (U : Set ℂ) (hU : IsOpen U) (θ : ℝ) :
    ∀ᵐ h : ℝ, ∀ᶠ k in atTop,
      curveIntersectionCount (U ∩ lemniscate p) θ h ≤
        curveIntersectionCount (U ∩ lemniscate (P k)) θ h := by
  let u := exp ((θ : ℂ) * I)
  have hu : ‖u‖ = 1 := norm_exp_ofReal_mul_I θ
  have hnP (k : ℕ) : 0 < (P k).natDegree := by rw [hd k]; exact hn
  filter_upwards [ae_circleSlice_simple_real_roots p hn θ] with h hsimple
  let g : ℝ → ℂ := fun x => u * ((x : ℂ) + (h : ℂ) * I)
  let V := g ⁻¹' U
  let S := (circleSlice p u h).roots.toFinset.filter (fun x => x ∈ V)
  have hV : IsOpen V := hU.preimage (by dsimp [g]; fun_prop)
  have hdeg (k : ℕ) : (circleSlice (P k) u h).natDegree ≤ 2 * p.natDegree := by
    simpa only [hd k] using (circleSlice_degree_and_top_coeff (P k) (hP k) (hnP k) u hu h).1
  have H := eventually_real_root_count_in_open_le (fun k => circleSlice (P k) u h)
    (circleSlice p u h) (2 * p.natDegree) hdeg
    (circleSlice_degree_and_top_coeff p hp hn u hu h).1
    (fun j => tendsto_circleSlice_coeff P p p.natDegree (fun k => (hd k).le) le_rfl hc u h j)
    S (fun x hx => by
      have he := isRoot_of_mem_roots (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hx).1)
      exact ⟨he, hsimple x he⟩) V hV (fun x hx => (Finset.mem_filter.mp hx).2)
  filter_upwards [H] with k hk
  rw [circle_intersection_count_inter_eq_card p hp hn U,
    circle_intersection_count_inter_eq_card (P k) (hP k) (hnP k) U]
  exact_mod_cast hk
theorem circle_measure_open_le_liminf
    (P : ℕ → ℂ[X]) (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (hP : ∀ k, (P k).Monic) (hd : ∀ k, (P k).natDegree = p.natDegree)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (U : Set ℂ) (hU : IsOpen U) :
    μH[1] (U ∩ lemniscate p) ≤ liminf (fun k => μH[1] (U ∩ lemniscate (P k))) atTop := by
  have hnP (k : ℕ) : 0 < (P k).natDegree := by rw [hd k]; exact hn
  let J (q : ℂ[X]) (θ : ℝ) := ∫⁻ h : ℝ, curveIntersectionCount (U ∩ lemniscate q) θ h
  have hS (q : ℂ[X]) : MeasurableSet (U ∩ lemniscate q) :=
    hU.measurableSet.inter (isClosed_lemniscate q).measurableSet
  have hJ (k : ℕ) : Measurable (J (P k)) :=
    (circle_projection_measurability (P k) (hnP k) _ (hS (P k)) inter_subset_right).2
  have hinner (θ : ℝ) : J p θ ≤ liminf (fun k => J (P k) θ) atTop := by
    apply le_trans ?_ (lintegral_liminf_le' (fun k =>
      (circle_projection_measurability (P k) (hnP k) _ (hS (P k)) inter_subset_right).1 θ))
    apply lintegral_mono_ae
    filter_upwards [ae_eventually_circle_open_intersection_count_ge P p hp hn hP hd hc U hU θ]
      with h hh
    exact le_liminf_of_le (by isBoundedDefault) hh
  have H := (lintegral_mono (μ := volume.restrict (Icc (0 : ℝ) Real.pi)) hinner).trans
    (lintegral_liminf_le hJ)
  have heqP (k : ℕ) : (∫⁻ θ in Icc (0 : ℝ) Real.pi, J (P k) θ) =
      2 * μH[1] (U ∩ lemniscate (P k)) :=
    crofton_polynomial_circle_subset (P k) (hnP k) _ (hS (P k)) inter_subset_right
  have heqp : (∫⁻ θ in Icc (0 : ℝ) Real.pi, J p θ) =
      2 * μH[1] (U ∩ lemniscate p) :=
    crofton_polynomial_circle_subset p hn _ (hS p) inter_subset_right
  simp_rw [heqP, heqp] at H
  rw [ENNReal.liminf_const_mul_of_ne_zero_of_ne_top
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)] at H
  have H' := mul_le_mul_of_nonneg_left H
    (show (0 : ℝ≥0∞) ≤ (2 : ℝ≥0∞)⁻¹ from zero_le)
  simpa only [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤), one_mul] using H'
theorem weighted_circle_length_le_liminf
    (P : ℕ → ℂ[X]) (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (hP : ∀ k, (P k).Monic) (hd : ∀ k, (P k).natDegree = p.natDegree)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (f : ℂ → ℝ) (hf : Continuous f) (hpos : ∀ z, 0 ≤ f z) :
    (∫⁻ z in lemniscate p, ENNReal.ofReal (f z) ∂(μH[1] : Measure ℂ)) ≤
      liminf (fun k => ∫⁻ z in lemniscate (P k), ENNReal.ofReal (f z) ∂(μH[1] : Measure ℂ)) atTop := by
  apply lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure hf hpos
  intro U hU
  simpa only [Measure.restrict_apply hU.measurableSet] using
    circle_measure_open_le_liminf P p hp hn hP hd hc U hU
end EHP
end
end
section
noncomputable section
open Polynomial Filter Metric Set MeasureTheory
open scoped Topology ENNReal NNReal Classical
namespace EHP
def circleArclengthMeasure (p : ℂ[X]) (hn : 0 < p.natDegree) : FiniteMeasure ℂ :=
  ⟨(μH[1] : Measure ℂ).restrict (lemniscate p), ⟨by
    simpa only [Measure.restrict_apply_univ, length] using length_lt_top p hn⟩⟩
theorem circleArclengthMeasure_mass (p : ℂ[X]) (hn : 0 < p.natDegree) :
    ((circleArclengthMeasure p hn).mass : ℝ≥0∞) = length p := by
  rw [FiniteMeasure.ennreal_mass]
  exact Measure.restrict_apply_univ (lemniscate p)
theorem circleArclengthMeasure_ne_zero (p : ℂ[X]) (hn : 0 < p.natDegree) :
    circleArclengthMeasure p hn ≠ 0 := by
  intro he
  have h := circleArclengthMeasure_mass p hn
  rw [he] at h
  simpa using (length_pos p hn).ne' h.symm
theorem finiteMeasure_normalize_apply (μ : FiniteMeasure ℂ) (hμ : μ ≠ 0) (U : Set ℂ) :
    (μ.normalize : Measure ℂ) U = ((μ : Measure ℂ) univ)⁻¹ * (μ : Measure ℂ) U := by
  rw [μ.toMeasure_normalize_eq_of_ne_zero hμ]
  change (↑(μ.mass⁻¹) : ℝ≥0∞) * (μ : Measure ℂ) U = _
  rw [ENNReal.coe_inv (μ.mass_ne_zero_iff.mpr hμ), FiniteMeasure.ennreal_mass]
theorem tendsto_circleArclengthMeasure_of_coeff_tendsto
    (P : ℕ → ℂ[X]) (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (hP : ∀ k, (P k).Monic) (hd : ∀ k, (P k).natDegree = p.natDegree)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j))) :
    Tendsto (fun k => circleArclengthMeasure (P k) (by rw [hd k]; exact hn)) atTop
      (𝓝 (circleArclengthMeasure p hn)) := by
  let μ := circleArclengthMeasure p hn
  let ν : ℕ → FiniteMeasure ℂ := fun k => circleArclengthMeasure (P k) (by rw [hd k]; exact hn)
  have hmass : Tendsto (fun k => ((ν k).mass : ℝ≥0∞)) atTop (𝓝 (μ.mass : ℝ≥0∞)) := by
    simp only [ν, μ, circleArclengthMeasure_mass]
    exact tendsto_length_of_coeff_tendsto P p hp hn hP hd hc
  have hmassNN : Tendsto (fun k => (ν k).mass) atTop (𝓝 μ.mass) :=
    ENNReal.tendsto_coe.mp hmass
  have hnorm : Tendsto (fun k => (ν k).normalize) atTop (𝓝 μ.normalize) := by
    apply tendsto_of_forall_isOpen_le_liminf_nat'
    intro U hU
    have hbase : (μ : Measure ℂ) U ≤ liminf (fun k => (ν k : Measure ℂ) U) atTop := by
      simpa only [μ, ν, circleArclengthMeasure, FiniteMeasure.toMeasure,
        Measure.restrict_apply hU.measurableSet] using
        circle_measure_open_le_liminf P p hp hn hP hd hc U hU
    have hinv : Tendsto (fun k => ((ν k : Measure ℂ) univ)⁻¹) atTop
        (𝓝 ((μ : Measure ℂ) univ)⁻¹) := by
      simp only [← FiniteMeasure.ennreal_mass]
      exact tendsto_inv_iff.mpr hmass
    rw [finiteMeasure_normalize_apply μ (circleArclengthMeasure_ne_zero p hn)]
    simp_rw [finiteMeasure_normalize_apply (ν _) (circleArclengthMeasure_ne_zero _ _)]
    calc
      ((μ : Measure ℂ) univ)⁻¹ * (μ : Measure ℂ) U
          ≤ ((μ : Measure ℂ) univ)⁻¹ * liminf (fun k => (ν k : Measure ℂ) U) atTop :=
            mul_le_mul_of_nonneg_left hbase zero_le
      _ = liminf (fun k => ((ν k : Measure ℂ) univ)⁻¹) atTop *
          liminf (fun k => (ν k : Measure ℂ) U) atTop := by rw [hinv.liminf_eq]
      _ ≤ liminf (fun k => ((ν k : Measure ℂ) univ)⁻¹ * (ν k : Measure ℂ) U) atTop :=
        ENNReal.le_liminf_mul
  exact FiniteMeasure.tendsto_of_tendsto_normalize_testAgainstNN_of_tendsto_mass hnorm hmassNN
end EHP
end
end
section
noncomputable section
open Polynomial Filter Metric Set MeasureTheory
open scoped Topology ENNReal NNReal Classical BoundedContinuousFunction
namespace EHP
theorem tendsto_weighted_circle_length_nn
    (P : ℕ → ℂ[X]) (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (hP : ∀ k, (P k).Monic) (hd : ∀ k, (P k).natDegree = p.natDegree)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (f : ℂ → ℝ≥0) (hf : Continuous f) :
    Tendsto (fun k => ∫⁻ z in lemniscate (P k), (f z : ℝ≥0∞) ∂(μH[1] : Measure ℂ)) atTop
      (𝓝 (∫⁻ z in lemniscate p, (f z : ℝ≥0∞) ∂(μH[1] : Measure ℂ))) := by
  obtain ⟨R, hR, hbound⟩ := exists_uniform_lemniscate_bound P p p.natDegree hn hP hd hc
  let K := closedBall (0 : ℂ) R ∪ lemniscate p
  have hK : IsCompact K := (isCompact_closedBall 0 R).union (isCompact_lemniscate p hn)
  obtain ⟨C, hC⟩ := (hK.image hf).bddAbove
  let g : ℂ →ᵇ ℝ≥0 := ⟨⟨fun z => min (f z) C, hf.min continuous_const⟩,
    isBounded_range_iff.mp ((isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) C)).isBounded.subset (by
      rintro y ⟨z, rfl⟩
      exact ⟨zero_le, min_le_right _ _⟩))⟩
  have hg (z : ℂ) (hz : z ∈ K) : g z = f z :=
    min_eq_left (hC ⟨z, hz, rfl⟩)
  have heqp : (∫⁻ z, (g z : ℝ≥0∞) ∂(circleArclengthMeasure p hn : Measure ℂ)) =
      ∫⁻ z in lemniscate p, (f z : ℝ≥0∞) ∂(μH[1] : Measure ℂ) := by
    apply setLIntegral_congr_fun (isClosed_lemniscate p).measurableSet
    intro z hz
    dsimp only
    rw [hg z (Or.inr hz)]
  have heqP (k : ℕ) : (∫⁻ z, (g z : ℝ≥0∞)
      ∂(circleArclengthMeasure (P k) (by rw [hd k]; exact hn) : Measure ℂ)) =
      ∫⁻ z in lemniscate (P k), (f z : ℝ≥0∞) ∂(μH[1] : Measure ℂ) := by
    apply setLIntegral_congr_fun (isClosed_lemniscate (P k)).measurableSet
    intro z hz
    dsimp only
    rw [hg z (Or.inl (by simpa only [mem_closedBall, dist_zero_right] using hbound k z hz))]
  have H := FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.mp
    (tendsto_circleArclengthMeasure_of_coeff_tendsto P p hp hn hP hd hc) g
  simpa only [heqp, heqP] using H
theorem tendsto_weighted_circle_length
    (P : ℕ → ℂ[X]) (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (hP : ∀ k, (P k).Monic) (hd : ∀ k, (P k).natDegree = p.natDegree)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (f : ℂ → ℝ) (hf : Continuous f) :
    Tendsto (fun k => ∫⁻ z in lemniscate (P k), ENNReal.ofReal (f z) ∂(μH[1] : Measure ℂ)) atTop
      (𝓝 (∫⁻ z in lemniscate p, ENNReal.ofReal (f z) ∂(μH[1] : Measure ℂ))) := by
  exact tendsto_weighted_circle_length_nn P p hp hn hP hd hc
    (fun z => (f z).toNNReal) (continuous_real_toNNReal.comp hf)
end EHP
end
end
section
noncomputable section
open Polynomial Filter Finset
open scoped Topology BigOperators
namespace EHP
def polynomialDiskBound (B : ℂ[X]) (d : ℕ) (R : ℝ) : ℝ :=
  ∑ j ∈ range (d + 1), ‖B.coeff j‖ * R ^ j
theorem polynomialDiskBound_nonneg (B : ℂ[X]) (d : ℕ) (R : ℝ) (hR : 0 ≤ R) :
    0 ≤ polynomialDiskBound B d R := by
  apply sum_nonneg
  intro j _
  positivity
theorem norm_eval_le_polynomialDiskBound (B : ℂ[X]) (d : ℕ) (hB : B.natDegree ≤ d)
    (R : ℝ) (_hR : 0 ≤ R) (z : ℂ) (hz : ‖z‖ ≤ R) :
    ‖B.eval z‖ ≤ polynomialDiskBound B d R := by
  rw [eval_eq_sum_range' (by omega : B.natDegree < d + 1) z]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro j _
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz _) (norm_nonneg _)
theorem norm_eval_sub_le_polynomialDiskBound (A B : ℂ[X]) (d : ℕ)
    (hA : A.natDegree ≤ d) (hB : B.natDegree ≤ d)
    (R : ℝ) (hR : 0 ≤ R) (z : ℂ) (hz : ‖z‖ ≤ R) :
    ‖A.eval z - B.eval z‖ ≤ polynomialDiskBound (A - B) d R := by
  rw [← eval_sub]
  exact norm_eval_le_polynomialDiskBound (A - B) d
    ((natDegree_sub_le A B).trans (max_le hA hB)) R hR z hz
theorem norm_sq_difference_le (a b : ℂ) (C e : ℝ)
    (_hC : 0 ≤ C) (he : 0 ≤ e) (hb : ‖b‖ ≤ C) (hab : ‖a - b‖ ≤ e) :
    |‖a‖ ^ 2 - ‖b‖ ^ 2| ≤ e * (2 * C + e) := by
  have hdiff : |‖a‖ - ‖b‖| ≤ e := (abs_norm_sub_norm_le a b).trans hab
  have ha : ‖a‖ ≤ C + e := by
    have H := (abs_le.mp hdiff).2
    linarith
  calc
    _ = |‖a‖ - ‖b‖| * (‖a‖ + ‖b‖) := by
      rw [← abs_of_nonneg (add_nonneg (norm_nonneg a) (norm_nonneg b)), ← abs_mul]
      congr 1
      ring
    _ ≤ e * (2 * C + e) := mul_le_mul hdiff (by linarith) (by positivity) he
theorem tendsto_polynomialDiskBound_sub
    (B : ℕ → ℂ[X]) (b : ℂ[X]) (d : ℕ) (R : ℝ)
    (hc : ∀ j, Tendsto (fun k => (B k).coeff j) atTop (𝓝 (b.coeff j))) :
    Tendsto (fun k => polynomialDiskBound (B k - b) d R) atTop (𝓝 0) := by
  have H := tendsto_finsetSum (range (d + 1)) (fun j _ =>
    ((hc j).sub (tendsto_const_nhds (x := b.coeff j))).norm.mul_const (R ^ j))
  simpa only [polynomialDiskBound, coeff_sub, sub_self, norm_zero, zero_mul,
    sum_const_zero] using H
end EHP
end
end
section
noncomputable section
open Filter MeasureTheory
open scoped Topology ENNReal
namespace EHP
theorem ennreal_tendsto_of_add_error (a b e : ℕ → ℝ≥0∞) (L : ℝ≥0∞)
    (hb : Tendsto b atTop (𝓝 L)) (he : Tendsto e atTop (𝓝 0))
    (hab : ∀ k, a k ≤ b k + e k) (hba : ∀ k, b k ≤ a k + e k) :
    Tendsto a atTop (𝓝 L) := by
  refine tendsto_of_le_liminf_of_limsup_le ?_ ?_
  · have h := liminf_le_liminf (f := atTop) (Filter.Eventually.of_forall hba)
    rw [hb.liminf_eq] at h
    exact h.trans_eq (ENNReal.liminf_add_of_right_tendsto_zero he a)
  · have h := limsup_le_limsup (f := atTop) (Filter.Eventually.of_forall hab)
    exact h.trans_eq ((ENNReal.limsup_add_of_right_tendsto_zero he b).trans hb.limsup_eq)
theorem tendsto_lintegral_of_uniform_add_error {α : Type*} [MeasurableSpace α]
    (μ : ℕ → Measure α) (f : ℕ → α → ℝ≥0∞) (g : α → ℝ≥0∞)
    (L M : ℝ≥0∞) (e : ℕ → ℝ≥0∞) (hM : M ≠ ⊤)
    (hmass : Tendsto (fun k => μ k Set.univ) atTop (𝓝 M))
    (hg : Tendsto (fun k => ∫⁻ z, g z ∂μ k) atTop (𝓝 L))
    (he : Tendsto e atTop (𝓝 0))
    (hfg : ∀ k, ∀ᵐ z ∂μ k, f k z ≤ g z + e k)
    (hgf : ∀ k, ∀ᵐ z ∂μ k, g z ≤ f k z + e k) :
    Tendsto (fun k => ∫⁻ z, f k z ∂μ k) atTop (𝓝 L) := by
  have herr : Tendsto (fun k => e k * μ k Set.univ) atTop (𝓝 0) := by
    simpa only [zero_mul] using ENNReal.Tendsto.mul he (Or.inr hM) hmass (Or.inr (by simp))
  apply ennreal_tendsto_of_add_error _ _ _ L hg herr
  · intro k
    calc
      _ ≤ ∫⁻ z, g z + e k ∂μ k := lintegral_mono_ae (hfg k)
      _ = (∫⁻ z, g z ∂μ k) + e k * μ k Set.univ := by
        rw [lintegral_add_right _ measurable_const, lintegral_const]
  · intro k
    calc
      _ ≤ ∫⁻ z, f k z + e k ∂μ k := lintegral_mono_ae (hgf k)
      _ = (∫⁻ z, f k z ∂μ k) + e k * μ k Set.univ := by
        rw [lintegral_add_right _ measurable_const, lintegral_const]
end EHP
end
end
section
noncomputable section
open Polynomial Filter Metric Set MeasureTheory
open scoped Topology ENNReal NNReal Classical
namespace EHP
theorem tendsto_polynomial_weighted_circle_length
    (P : ℕ → ℂ[X]) (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (hP : ∀ k, (P k).Monic) (hd : ∀ k, (P k).natDegree = p.natDegree)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (B : ℕ → ℂ[X]) (b : ℂ[X]) (d : ℕ)
    (hB : ∀ k, (B k).natDegree ≤ d) (hb : b.natDegree ≤ d)
    (hBc : ∀ j, Tendsto (fun k => (B k).coeff j) atTop (𝓝 (b.coeff j))) :
    Tendsto (fun k => ∫⁻ z in lemniscate (P k), ENNReal.ofReal (‖(B k).eval z‖ ^ 2)
      ∂(μH[1] : Measure ℂ)) atTop
      (𝓝 (∫⁻ z in lemniscate p, ENNReal.ofReal (‖b.eval z‖ ^ 2) ∂(μH[1] : Measure ℂ))) := by
  obtain ⟨R, hR, hbound⟩ := exists_uniform_lemniscate_bound P p p.natDegree hn hP hd hc
  let C := polynomialDiskBound b d R
  let δ : ℕ → ℝ := fun k => polynomialDiskBound (B k - b) d R
  let e : ℕ → ℝ := fun k => δ k * (2 * C + δ k)
  have hC : 0 ≤ C := polynomialDiskBound_nonneg b d R hR.le
  have hδ (k : ℕ) : 0 ≤ δ k := polynomialDiskBound_nonneg _ d R hR.le
  have he (k : ℕ) : 0 ≤ e k :=
    mul_nonneg (hδ k) (add_nonneg (mul_nonneg (by norm_num) hC) (hδ k))
  have hδlim : Tendsto δ atTop (𝓝 0) := tendsto_polynomialDiskBound_sub B b d R hBc
  have helim : Tendsto e atTop (𝓝 0) := by
    simpa only [zero_mul] using hδlim.mul (tendsto_const_nhds.add hδlim)
  have herr (k : ℕ) (z : ℂ) (hz : z ∈ lemniscate (P k)) :
      |‖(B k).eval z‖ ^ 2 - ‖b.eval z‖ ^ 2| ≤ e k :=
    norm_sq_difference_le _ _ C (δ k) hC (hδ k)
      (norm_eval_le_polynomialDiskBound b d hb R hR.le z (hbound k z hz))
      (norm_eval_sub_le_polynomialDiskBound (B k) b d (hB k) hb R hR.le z (hbound k z hz))
  apply tendsto_lintegral_of_uniform_add_error
    (fun k => (μH[1] : Measure ℂ).restrict (lemniscate (P k)))
    (fun k z => ENNReal.ofReal (‖(B k).eval z‖ ^ 2))
    (fun z => ENNReal.ofReal (‖b.eval z‖ ^ 2)) _ (length p)
    (fun k => ENNReal.ofReal (e k)) (length_lt_top p hn).ne
  · simpa only [Measure.restrict_apply_univ, length] using
      tendsto_length_of_coeff_tendsto P p hp hn hP hd hc
  · exact tendsto_weighted_circle_length P p hp hn hP hd hc _ (by fun_prop)
  · simpa only [ENNReal.ofReal_zero, Function.comp_def] using ENNReal.continuous_ofReal.tendsto 0 |>.comp helim
  · intro k
    filter_upwards [ae_restrict_mem (isClosed_lemniscate (P k)).measurableSet] with z hz
    rw [← ENNReal.ofReal_add (sq_nonneg _) (he k)]
    exact ENNReal.ofReal_le_ofReal (by linarith [(abs_le.mp (herr k z hz)).2])
  · intro k
    filter_upwards [ae_restrict_mem (isClosed_lemniscate (P k)).measurableSet] with z hz
    rw [← ENNReal.ofReal_add (sq_nonneg _) (he k)]
    exact ENNReal.ofReal_le_ofReal (by linarith [(abs_le.mp (herr k z hz)).1])
theorem continuous_polynomial_weighted_circle_scaleRoots
    (p B : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree) :
    Continuous (fun t : ℂ => ∫⁻ z in lemniscate (p.scaleRoots t),
      ENNReal.ofReal (‖(B.scaleRoots t).eval z‖ ^ 2) ∂(μH[1] : Measure ℂ)) := by
  apply continuous_iff_seqContinuous.mpr
  intro a t ht
  apply tendsto_polynomial_weighted_circle_length
    (fun k => p.scaleRoots (a k)) (p.scaleRoots t) ((monic_scaleRoots_iff t).mpr hp)
    (by simpa only [natDegree_scaleRoots] using hn)
    (fun k => (monic_scaleRoots_iff (a k)).mpr hp)
    (fun k => by simp only [natDegree_scaleRoots])
    (fun j => by simp only [coeff_scaleRoots]; exact tendsto_const_nhds.mul (ht.pow _))
    (fun k => B.scaleRoots (a k)) (B.scaleRoots t) B.natDegree
    (fun k => by simp only [natDegree_scaleRoots, le_refl]) (by simp only [natDegree_scaleRoots, le_refl])
  intro j
  simp only [coeff_scaleRoots]
  exact tendsto_const_nhds.mul (ht.pow _)
end EHP
end
end
