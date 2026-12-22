import Conjectures.Goldbach.RoughMarkedTranslationEnergy.Marks

noncomputable section
open Finset MeasureTheory HingeSpace Filter
open scoped Classical ENNReal Topology
namespace QMark

local instance fibersWhole : MeasurableSpace HingeSpace.Ω := HingeSpace.fibers

lemma HHmeas {f : ℝ → ℝ} (hf : ContinuousOn f D) (d : ℝ) (k : ℕ) :
    Measurable (HH f d k) := by
  unfold HH
  rw [massCut f k (fun x z => z^2 * W d k x)]
  exact massMeas (((cutMeas hf k).pow_const 2).mul (Wmeas d k))

lemma baseNN (f : ℝ → ℝ) {d : ℝ} (hd : 0 < d) (k : ℕ) (y : Fin k → ℝ) :
    0 ≤ h d * Sq f 1 k y := mul_nonneg (hpos hd).le (massNN (fun _ => sq_nonneg _) _)

lemma splitHH {f : ℝ → ℝ} (hf : ContinuousOn f D) {d : ℝ} (hd : 0 < d) (k : ℕ) :
    (∫⁻ y, ENNReal.ofReal (HH f d k y)) =
      ENNReal.ofReal (h d * ∫ y, Sq f 1 k y) + ∑ i, mkVal f d k i := by
  have eq (y : Fin k → ℝ) : HH f d k y =
      (h d * Sq f 1 k y) + ∑ i, marked f d k i y := by
    simp only [HH, Sq, marked, mass, W]
    split_ifs
    · rw [← sum_div, ← mul_sum]
      ring
    · simp
  have hm (i : Fin (k+1)) : Measurable (fun y => ENNReal.ofReal (marked f d k i y)) :=
    (mkMeas hf d k i).ennreal_ofReal
  have ha (y : Fin k → ℝ) :
      ENNReal.ofReal (HH f d k y) = ENNReal.ofReal (h d * Sq f 1 k y) +
      ∑ i, ENNReal.ofReal (marked f d k i y) := by
    rw [eq,ENNReal.ofReal_add (baseNN f hd k y) (sum_nonneg fun i _ => mkNN f d k i y),
      ENNReal.ofReal_sum_of_nonneg (fun i _ => mkNN f d k i y)]
  have hi := (isoSq zero_lt_one hf).1 k
  simp_rw [ha]
  rw [lintegral_add_right _ (Finset.measurable_sum univ (fun i _ => hm i)),
    lintegral_finsetSum _ (fun i _ => hm i), ← integral_const_mul,
    ofReal_integral_eq_lintegral_ofReal (hi.const_mul _) (Eventually.of_forall (baseNN f hd k))]
  rfl

lemma whole {f : ℝ → ℝ} (hf : ContinuousOn f D) {d : ℝ} (hd : 0 < d)
    (hd1 : d ≤ 1/25) (hi : IntegrableOn (R f d) (Set.Icc 0 d)) :
    Integrable (fun w : Ω => HH f d w.1 w.2) μ ∧
    HasSum (fun k => ∫ y, HH f d k y)
      (h d * (∫ t in D, (f t)^2) + ∫ t in Set.Icc 0 d, R f d t) := by
  let F := fun w : Ω => HH f d w.1 w.2
  let Q := h d * (∫ t in D, (f t)^2) + ∫ t in Set.Icc 0 d, R f d t
  have hm : Measurable F := fun _ hs k => HHmeas hf d k hs
  have hn : 0 ≤ᵐ[μ] F := Eventually.of_forall fun w =>
    massNN (fun x => mul_nonneg (sq_nonneg _) (wpos hd _ x).le) _
  have hb : 0 ≤ h d * (∫ t in D, (f t)^2) :=
    mul_nonneg (hpos hd).le (integral_nonneg fun _ => sq_nonneg _)
  have hr : 0 ≤ ∫ t in Set.Icc 0 d, R f d t :=
    setIntegral_nonneg measurableSet_Icc fun _ ht => rNN f d ht.1
  have he : (∫⁻ w, ENNReal.ofReal (F w) ∂μ) = ENNReal.ofReal Q := by
    have em (k : ℕ) : (∫⁻ w, ENNReal.ofReal (F w) ∂volume.map (inc k)) =
        ENNReal.ofReal (h d * ∫ y, Sq f 1 k y) + ∑ i, mkVal f d k i := by
      rw [lintegral_map hm.ennreal_ofReal (meas_inc k)]
      exact splitHH hf hd k
    rw [μ, lintegral_sum_measure]
    simp_rw [em]
    have hs := (isoSq zero_lt_one hf).2.mul_left (h d)
    have bnn (k : ℕ) : 0 ≤ h d * ∫ y, Sq f 1 k y := by
      rw [← integral_const_mul]
      exact integral_nonneg (baseNN f hd _)
    rw [tsum_add, allMarks hf hd hd1 hi, ← ENNReal.ofReal_tsum_of_nonneg bnn hs.summable,
      hs.tsum_eq]
    exact (ENNReal.ofReal_add hb hr).symm
  have hfi : Integrable F μ := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hn,he]
    exact ENNReal.ofReal_lt_top
  have hv : (∫ w, F w ∂μ) = Q := by
    rw [integral_eq_lintegral_of_nonneg_ae hn hm.aestronglyMeasurable, he,
      ENNReal.toReal_ofReal (show 0 ≤ Q from add_nonneg hb hr)]
  refine ⟨hfi, ?_⟩
  have hs := (slices hfi).2
  rw [hv] at hs
  exact hs

end QMark
