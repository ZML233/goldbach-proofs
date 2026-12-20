import Conjectures.Erdos.P114.M0345
import Conjectures.Erdos.P114.M0180
import Conjectures.Erdos.P114.M0304
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Conjectures.Erdos.P114.M0425
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic
import Conjectures.Erdos.P114.M0387
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
section
noncomputable section
open Polynomial Complex Filter Set MeasureTheory Metric
open scoped Topology ENNReal Classical
namespace EHP
theorem ae_eventually_clippedCircle_count_eq
    (P : ℕ → ℂ[X]) (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (hP : ∀ k, (P k).Monic) (hd : ∀ k, (P k).natDegree = p.natDegree)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (A : ℕ → ℂ) (a : ℂ) (ha : ‖a‖ = 1) (haT : Tendsto A atTop (𝓝 a))
    (T : ℕ → ℝ) (hT : ∀ k, T k ≠ 0) (hTlim : Tendsto T atTop (𝓝 0))
    (R : ℝ) (hR : 0 ≤ R) (θ : ℝ) :
    ∀ᵐ h : ℝ, ∀ᶠ k in atTop,
      curveIntersectionCount (clippedCircleInverse (P k) (A k) (T k) R) θ h =
        curveIntersectionCount (clippedCircleInverse p a 0 R) θ h := by
  obtain ⟨B, hB, hbound, hboundp⟩ := exists_uniform_sublevel_bound P p p.natDegree
    hn hp rfl hP hd hc R hR
  have ha0 : a ≠ 0 := by intro he; simp [he] at ha
  let u := exp ((θ : ℂ) * I)
  have hu : ‖u‖ = 1 := norm_exp_ofReal_mul_I θ
  let K := closedBall (0 : ℝ) B
  have hinK (q : ℂ[X]) (hb : ∀ z, ‖q.eval z‖ ≤ R → ‖z‖ < B) (h x : ℝ)
      (hx : 0 ≤ (targetDiskSlice q R u h).eval x) : x ∈ interior K := by
    have hv : ‖q.eval (u * ((x : ℂ) + (h : ℂ) * I))‖ ≤ R := by
      rw [targetDiskSlice_eval] at hx
      have H := norm_nonneg (q.eval (u * ((x : ℂ) + (h : ℂ) * I)))
      nlinarith
    apply ball_subset_interior_closedBall
    rw [mem_ball, dist_zero_right, Real.norm_eq_abs]
    have H : |x| ≤ ‖u * ((x : ℂ) + (h : ℂ) * I)‖ := by
      simpa only [norm_mul, hu, one_mul, add_re, ofReal_re, mul_re,
        ofReal_im, I_re, I_im, mul_zero, zero_mul, sub_zero, add_zero] using
        abs_re_le_norm ((x : ℂ) + (h : ℂ) * I)
    exact H.trans_lt (hb _ hv)
  filter_upwards [ae_movingCircleSlice_zero_simple p hn a ha0 θ,
    ae_no_line_clipping_boundary p hn a ha R θ] with h hsimple hboundary
  let q := movingCircleSlice p a 0 u h
  let g := targetDiskSlice p R u h
  let Q := fun k => movingCircleSlice (P k) (A k) (T k) u h
  let G := fun k => targetDiskSlice (P k) R u h
  have hq0 : q ≠ 0 := by
    intro he
    have H := hsimple 0 (show q.eval 0 = 0 by rw [he]; simp)
    change q.derivative.eval 0 ≠ 0 at H
    simp [he] at H
  have hns (k : ℕ) : 0 < (P k).natDegree := by rw [hd k]; exact hn
  have hstab := eventually_clipped_real_root_count_eq Q G q g (2 * p.natDegree)
    (2 * p.natDegree)
    (fun k => by simpa only [hd k] using (movingCircleSlice_natDegree_le
      (P k) (hP k) (hns k) (A k) (T k) u hu h))
    (movingCircleSlice_natDegree_le p hp hn a 0 u hu h) hq0
    (fun k => by simpa only [hd k] using (targetDiskSlice_natDegree_le
      (P k) (hP k) (hns k) R u hu h))
    (targetDiskSlice_natDegree_le p hp hn R u hu h)
    (fun j => tendsto_movingCircleSlice_coeff P p p.natDegree
      (fun k => (hd k).le) le_rfl hc A a haT T 0 hTlim u h j)
    (fun j => tendsto_targetDiskSlice_coeff P p p.natDegree
      (fun k => (hd k).le) le_rfl hc R u h j)
    K (isCompact_closedBall _ _) (fun x _ hx => hsimple x hx)
    (fun x _ _ hx => hinK p hboundp h x hx) (fun x _ hx hgzero => by
      have hzero : (a * p.eval (u * ((x : ℂ) + (h : ℂ) * I))).im = 0 := by
        change (movingCircleSlice p a 0 u h).eval x = 0 at hx
        rw [movingCircleSlice_eval] at hx
        nlinarith
      apply hboundary x hzero
      change (targetDiskSlice p R u h).eval x = 0 at hgzero
      rw [targetDiskSlice_eval] at hgzero
      have H := norm_nonneg (p.eval (u * ((x : ℂ) + (h : ℂ) * I)))
      nlinarith)
  have hfilter (q' : ℝ[X]) (p' : ℂ[X])
      (hb : ∀ z, ‖p'.eval z‖ ≤ R → ‖z‖ < B) :
      realRootsIn q' {x | 0 ≤ (targetDiskSlice p' R u h).eval x} =
        q'.roots.toFinset.filter (fun x => x ∈ K ∧ 0 ≤ (targetDiskSlice p' R u h).eval x) := by
    ext x
    simp only [realRootsIn, Finset.mem_filter, mem_ofPred_eq]
    constructor
    · rintro ⟨hx, hg⟩
      exact ⟨hx, interior_subset (hinK p' hb h x hg), hg⟩
    · rintro ⟨hx, _, hg⟩
      exact ⟨hx, hg⟩
  filter_upwards [hstab] with k hk
  rw [clippedCircle_count_eq (P k) (A k) (T k) R θ h hR
      (movingCircleSlice_ne_zero (P k) (hP k) (hns k) (A k) (T k) (hT k) u hu h),
    clippedCircle_count_eq p a 0 R θ h hR hq0,
    hfilter _ (P k) (hbound k), hfilter _ p hboundp]
  exact_mod_cast hk
end EHP
end
end
section
noncomputable section
open Polynomial MeasureTheory Filter Set Metric
open scoped Topology ENNReal
namespace EHP
theorem tendsto_length_of_crofton_counts
    (S : ℕ → Set ℂ) (s : Set ℂ) (B : ℝ) (C₀ : ℝ≥0∞) (hC : C₀ ≠ ⊤)
    (hbound : ∀ k, S k ⊆ closedBall 0 B) (hbound₀ : s ⊆ closedBall 0 B)
    (hcount : ∀ k θ h, curveIntersectionCount (S k) θ h ≤ C₀)
    (hinner : ∀ k θ, AEMeasurable (curveIntersectionCount (S k) θ) volume)
    (houter : ∀ k, Measurable (fun θ => ∫⁻ h : ℝ, curveIntersectionCount (S k) θ h))
    (hlim : ∀ θ, ∀ᵐ h : ℝ, Tendsto (fun k => curveIntersectionCount (S k) θ h)
      atTop (𝓝 (curveIntersectionCount s θ h)))
    (hcrofton : ∀ k, (∫⁻ θ in Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      curveIntersectionCount (S k) θ h) = 2 * μH[1] (S k))
    (hcrofton₀ : (∫⁻ θ in Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      curveIntersectionCount s θ h) = 2 * μH[1] s) :
    Tendsto (fun k => μH[1] (S k)) atTop (𝓝 (μH[1] s)) := by
  let T := Icc (-B) B
  let J (A : Set ℂ) (θ : ℝ) := ∫⁻ h : ℝ, curveIntersectionCount A θ h
  have hsupport (A : Set ℂ) (hb : A ⊆ closedBall 0 B) (θ : ℝ) :
      Function.support (curveIntersectionCount A θ) ⊆ T := by
    simpa only [normalProjection, mul_zero, Complex.zero_im, zero_sub, zero_add] using
      projection_count_support_closedBall A 0 B θ hb
  have hJeq (A : Set ℂ) (hb : A ⊆ closedBall 0 B) (θ : ℝ) :
      J A θ = ∫⁻ h in T, curveIntersectionCount A θ h :=
    (setLIntegral_eq_of_support_subset (hsupport A hb θ)).symm
  have hJlim (θ : ℝ) : Tendsto (fun k => J (S k) θ) atTop (𝓝 (J s θ)) := by
    simp_rw [hJeq _ (hbound _) θ, hJeq _ hbound₀ θ]
    apply tendsto_lintegral_of_dominated_convergence' (fun _ => C₀)
      (fun k => (hinner k θ).restrict)
      (fun k => Eventually.of_forall (hcount k θ))
    · simp only [lintegral_const, Measure.restrict_apply_univ, T, Real.volume_Icc]
      exact ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top
    · exact ae_mono (Measure.restrict_le_self (μ := volume) (s := T)) (hlim θ)
  have hJbound (k : ℕ) (θ : ℝ) : J (S k) θ ≤ C₀ * ENNReal.ofReal (2 * B) := by
    rw [hJeq _ (hbound k) θ]
    calc
      _ ≤ ∫⁻ _h in T, C₀ := lintegral_mono (hcount k θ)
      _ = _ := by rw [setLIntegral_const, Real.volume_Icc]; congr 2; ring
  have H := tendsto_lintegral_of_dominated_convergence
    (μ := volume.restrict (Icc (0 : ℝ) Real.pi))
    (fun _ => C₀ * ENNReal.ofReal (2 * B)) houter
    (fun k => Eventually.of_forall (hJbound k))
    (by
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc]
      exact ENNReal.mul_ne_top (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top)
        ENNReal.ofReal_ne_top)
    (Eventually.of_forall hJlim)
  have H' := (ENNReal.continuous_const_mul (a := (2 : ℝ≥0∞)⁻¹)
    (by norm_num)).tendsto _ |>.comp H
  simp only [Function.comp_def, J, hcrofton, hcrofton₀, ← mul_assoc,
    ENNReal.inv_mul_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ ⊤), one_mul] at H'
  exact H'
end EHP
end
end
section
noncomputable section
open Polynomial Complex MeasureTheory Filter Set Metric
open scoped Topology ENNReal
namespace EHP
theorem clippedCircle_zero_crofton (p : ℂ[X]) (hn : 0 < p.natDegree)
    (a : ℂ) (ha : a ≠ 0) (R : ℝ) :
    (∫⁻ θ in Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      curveIntersectionCount (clippedCircleInverse p a 0 R) θ h) =
        2 * μH[1] (clippedCircleInverse p a 0 R) := by
  apply crofton_polynomial_real_subset (C a * p)
  · rwa [natDegree_C_mul ha]
  · exact (isClosed_clippedCircleInverse p a 0 R).measurableSet
  · intro z hz
    simp only [eval_mul, eval_C]
    have H := hz.1
    change (0 : ℝ) * ‖p.eval z‖ ^ 2 = 2 * (a * p.eval z).im at H
    linarith
theorem tendsto_clippedCircle_length
    (P : ℕ → ℂ[X]) (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (hP : ∀ k, (P k).Monic) (hd : ∀ k, (P k).natDegree = p.natDegree)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (A : ℕ → ℂ) (a : ℂ) (hA : ∀ k, ‖A k‖ = 1) (ha : ‖a‖ = 1)
    (haT : Tendsto A atTop (𝓝 a))
    (T : ℕ → ℝ) (hT : ∀ k, T k ≠ 0) (hTlim : Tendsto T atTop (𝓝 0))
    (R : ℝ) (hR : 0 ≤ R) :
    Tendsto (fun k => μH[1] (clippedCircleInverse (P k) (A k) (T k) R)) atTop
      (𝓝 (μH[1] (clippedCircleInverse p a 0 R))) := by
  obtain ⟨B, _, hbound, hboundp⟩ := exists_uniform_sublevel_bound P p p.natDegree
    hn hp rfl hP hd hc R hR
  have hnP (k : ℕ) : 0 < (P k).natDegree := by rw [hd k]; exact hn
  apply tendsto_length_of_crofton_counts
    (fun k => clippedCircleInverse (P k) (A k) (T k) R)
    (clippedCircleInverse p a 0 R) B (2 * p.natDegree)
    (ENNReal.mul_ne_top (by norm_num) (by simp))
  · intro k z hz
    simpa only [mem_closedBall, dist_zero_right] using (hbound k z hz.2).le
  · intro z hz
    simpa only [mem_closedBall, dist_zero_right] using (hboundp z hz.2).le
  · intro k θ h
    simpa only [hd k] using clippedCircle_count_le (P k) (hP k) (hnP k)
      (A k) (T k) R θ h (hT k) hR
  · intro k
    exact (clippedCircle_projection_measurability (P k) (hnP k) (A k)
      (hA k) (T k) R (hT k)).1
  · intro k
    exact (clippedCircle_projection_measurability (P k) (hnP k) (A k)
      (hA k) (T k) R (hT k)).2
  · intro θ
    filter_upwards [ae_eventually_clippedCircle_count_eq P p hp hn hP hd hc A a ha haT
      T hT hTlim R hR θ] with h hh
    exact (tendsto_congr' hh).mpr tendsto_const_nhds
  · intro k
    exact clippedCircle_crofton (P k) (hnP k) (A k) (hA k) (T k) R (hT k)
  · exact clippedCircle_zero_crofton p hn a (by intro he; simp [he] at ha) R
end EHP
end
end
section
noncomputable section
open Polynomial Complex MeasureTheory Filter Set Metric
open scoped Topology ENNReal NNReal ComplexConjugate
namespace EHP
theorem lineThroughZero_clip_eq_segment (a : ℂ) (ha : ‖a‖ = 1)
    (R : ℝ) :
    circleThroughZero a 0 ∩ closedBall 0 R =
      (fun s : ℝ => conj a * (s : ℂ)) '' Icc (-R) R := by
  have hmul : a * conj a = 1 := by
    rw [mul_conj, normSq_eq_norm_sq, ha]
    norm_num
  have hmul' : conj a * a = 1 := by rw [mul_comm]; exact hmul
  ext w
  constructor
  · rintro ⟨hw, hR⟩
    have him : (a * w).im = 0 := by
      change (0 : ℝ) * ‖w‖ ^ 2 = 2 * (a * w).im at hw
      linarith
    have hre : ((a * w).re : ℂ) = a * w :=
      Complex.ext rfl (by simp only [ofReal_im, him])
    refine ⟨(a * w).re, ?_, ?_⟩
    · apply abs_le.mp
      calc
        |(a * w).re| ≤ ‖a * w‖ := abs_re_le_norm _
        _ = ‖w‖ := by rw [norm_mul, ha, one_mul]
        _ ≤ R := by simpa only [mem_closedBall, dist_zero_right] using hR
    · dsimp only
      rw [hre, ← mul_assoc, hmul', one_mul]
  · rintro ⟨s, hs, rfl⟩
    constructor
    · change (0 : ℝ) * ‖conj a * (s : ℂ)‖ ^ 2 = 2 * (a * (conj a * (s : ℂ))).im
      rw [← mul_assoc, hmul, one_mul, ofReal_im]
      ring
    · simpa only [mem_closedBall, dist_zero_right, norm_mul, norm_conj, ha,
        one_mul, norm_real, Real.norm_eq_abs] using abs_le.mpr hs
theorem clippedCircle_zero_eq_affineLineTruncation (p : ℂ[X])
    (a : ℂ) (ha : ‖a‖ = 1) (R : ℝ) :
    clippedCircleInverse p a 0 (R ^ p.natDegree) = affineLineTruncation p 0 (conj a) R := by
  have he : clippedCircleInverse p a 0 (R ^ p.natDegree) =
      p.eval ⁻¹' (circleThroughZero a 0 ∩ closedBall 0 (R ^ p.natDegree)) := by
    ext z
    simp only [clippedCircleInverse, mem_ofPred_eq, mem_preimage, mem_inter_iff,
      mem_closedBall, dist_zero_right]
  rw [he, lineThroughZero_clip_eq_segment a ha]
  simp only [affineLineTruncation, zero_add]
theorem clippedCircle_zero_length_lt_top (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (a : ℂ) (ha : ‖a‖ = 1) (R : ℝ) :
    μH[1] (clippedCircleInverse p a 0 (R ^ p.natDegree)) < ⊤ := by
  rw [clippedCircle_zero_eq_affineLineTruncation p a ha]
  obtain ⟨q, _, hdeg, hlen⟩ := normalize_affine_line p hp hn 0 (conj a) (by simpa using ha)
  rw [← hlen R]
  exact inverse_line_segment_length_lt_top q (by simpa only [hdeg] using hn) _ _
theorem tendsto_clippedLine_length_difference (p q : ℂ[X]) (hp : p.Monic) (hq : q.Monic)
    (hn : 0 < p.natDegree) (hd : q.natDegree = p.natDegree)
    (a : ℂ) (ha : ‖a‖ = 1) :
    Tendsto (fun R : ℝ =>
      (μH[1] (clippedCircleInverse q a 0 (R ^ p.natDegree))).toReal -
      (μH[1] (clippedCircleInverse p a 0 (R ^ p.natDegree))).toReal) atTop
        (𝓝 (affineLineDeficit p 0 (conj a) - affineLineDeficit q 0 (conj a))) := by
  have Hp := tendsto_affineLineDeficit p hp hn 0 (conj a) (by simpa using ha)
  have Hq := tendsto_affineLineDeficit q hq (by rwa [hd]) 0 (conj a) (by simpa using ha)
  have H := Hp.sub Hq
  apply H.congr'
  apply Eventually.of_forall
  intro R
  dsimp only
  have heq : clippedCircleInverse q a 0 (R ^ p.natDegree) =
      affineLineTruncation q 0 (conj a) R := by
    rw [← hd]
    exact clippedCircle_zero_eq_affineLineTruncation q a ha R
  rw [heq, clippedCircle_zero_eq_affineLineTruncation p a ha, hd]
  ring
end EHP
end
end
section
open Filter
open scoped Topology
namespace EHP
theorem tendsto_of_uniform_cutoff (F : ℕ → ℝ) (f : ℝ → ℕ → ℝ)
    (g E : ℝ → ℝ) (L R₀ : ℝ)
    (hclip : ∀ R > R₀, Tendsto (f R) atTop (𝓝 (g R)))
    (herror : ∀ R > R₀, ∀ k, |F k - f R k| ≤ E R)
    (hE : Tendsto E atTop (𝓝 0)) (hg : Tendsto g atTop (𝓝 L)) :
    Tendsto F atTop (𝓝 L) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have heps : 0 < ε / 3 := by positivity
  have he := (Metric.tendsto_nhds.mp hE) (ε / 3) heps
  have hg' := (Metric.tendsto_nhds.mp hg) (ε / 3) heps
  obtain ⟨R, hR, heR, hgR⟩ := ((eventually_gt_atTop R₀).and (he.and hg')).exists
  have hf := (Metric.tendsto_nhds.mp (hclip R hR)) (ε / 3) heps
  filter_upwards [hf] with k hk
  rw [Real.dist_eq] at heR hgR hk ⊢
  rw [sub_zero] at heR
  have H := abs_sub_le (F k) (f R k) L
  have H' := abs_sub_le (f R k) (g R) L
  have Herr := herror R hR k
  have HE : E R < ε / 3 := (le_abs_self (E R)).trans_lt heR
  linarith
end EHP
end
section
noncomputable section
open Polynomial MeasureTheory Filter Set Metric
open scoped Topology ENNReal NNReal ComplexConjugate
namespace EHP
theorem exists_common_coefficient_bound (P : ℕ → ℂ[X]) (p q : ℂ[X])
    (hd : ∀ k, (P k).natDegree = p.natDegree) (hdq : q.natDegree = p.natDegree)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j))) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      (∀ k j, j < (P k).natDegree → ‖(P k).coeff j‖ ≤ C₀) ∧
      ∀ j < q.natDegree, ‖q.coeff j‖ ≤ C₀ := by
  let v : ℕ → Fin p.natDegree → ℂ := fun k j => (P k).coeff j
  have hv : Tendsto v atTop (𝓝 (fun j : Fin p.natDegree => p.coeff j)) :=
    tendsto_pi_nhds.mpr (fun j => hc j)
  obtain ⟨C₁, hC₁, hbound⟩ := hv.cauchySeq.isBounded_range.exists_pos_norm_le
  let b : Fin p.natDegree → ℂ := fun j => q.coeff j
  refine ⟨C₁ + ‖b‖, by positivity, ?_, ?_⟩
  · intro k j hj
    have hjn : j < p.natDegree := by rwa [hd k] at hj
    exact ((norm_le_pi_norm (v k) ⟨j, hjn⟩).trans
      (hbound (v k) ⟨k, rfl⟩)).trans (by linarith [norm_nonneg b])
  · intro j hj
    have hjn : j < p.natDegree := by rwa [hdq] at hj
    exact (norm_le_pi_norm b ⟨j, hjn⟩).trans (by linarith)
theorem tendsto_circle_inverse_length_difference
    (P : ℕ → ℂ[X]) (p q : ℂ[X]) (hp : p.Monic) (hq : q.Monic)
    (hn : 2 ≤ p.natDegree) (hdq : q.natDegree = p.natDegree)
    (hP : ∀ k, (P k).Monic) (hd : ∀ k, (P k).natDegree = p.natDegree)
    (hcenter : ∀ k, IsCentered (P k)) (hcenterq : IsCentered q)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (A : ℕ → ℂ) (a : ℂ) (hA : ∀ k, ‖A k‖ = 1) (ha : ‖a‖ = 1)
    (haT : Tendsto A atTop (𝓝 a))
    (T : ℕ → ℝ) (hT : ∀ k, T k ≠ 0) (hTlim : Tendsto T atTop (𝓝 0)) :
    Tendsto (fun k =>
      (μH[1] (q.eval ⁻¹' circleThroughZero (A k) (T k))).toReal -
      (μH[1] ((P k).eval ⁻¹' circleThroughZero (A k) (T k))).toReal) atTop
        (𝓝 (affineLineDeficit p 0 (conj a) - affineLineDeficit q 0 (conj a))) := by
  have hnp : 0 < p.natDegree := by omega
  have hnq : 0 < q.natDegree := by rwa [hdq]
  have hnP (k : ℕ) : 0 < (P k).natDegree := by rw [hd k]; exact hnp
  obtain ⟨C₀, hC, hcP, hcq⟩ := exists_common_coefficient_bound P p q hd hdq hc
  let B := (p.natDegree + 1 : ℝ) * (C₀ + 1) *
    (2 * ((p.natDegree - 1 : ℝ) * C₀) + 2) ^ p.natDegree
  let K := 8 * Real.pi * (((2 : ℝ) ^ p.natDegree + 2) * ((p.natDegree - 1 : ℝ) * C₀))
  let E : ℝ → ℝ := fun R => K * (R ^ p.natDegree) ^ (-(p.natDegree : ℝ)⁻¹) /
    (1 - (2 : ℝ) ^ (-(p.natDegree : ℝ)⁻¹))
  let f : ℝ → ℕ → ℝ := fun R k =>
    (μH[1] (clippedCircleInverse q (A k) (T k) (R ^ p.natDegree))).toReal -
    (μH[1] (clippedCircleInverse (P k) (A k) (T k) (R ^ p.natDegree))).toReal
  let g : ℝ → ℝ := fun R =>
    (μH[1] (clippedCircleInverse q a 0 (R ^ p.natDegree))).toReal -
    (μH[1] (clippedCircleInverse p a 0 (R ^ p.natDegree))).toReal
  apply tendsto_of_uniform_cutoff _ f g E _ (max 1 B)
  · intro R hR
    have hRpos : 0 < R := lt_trans (by norm_num : (0 : ℝ) < 1)
      ((le_max_left 1 B).trans_lt hR)
    have hpfin := clippedCircle_zero_length_lt_top p hp hnp a ha R
    have hqfin : μH[1] (clippedCircleInverse q a 0 (R ^ p.natDegree)) < ⊤ := by
      simpa only [hdq] using clippedCircle_zero_length_lt_top q hq hnq a ha R
    have HP := (ENNReal.tendsto_toReal hpfin.ne).comp
      (tendsto_clippedCircle_length P p hp hnp hP hd hc A a hA ha haT T hT hTlim
        (R ^ p.natDegree) (pow_nonneg hRpos.le _))
    have HQ := (ENNReal.tendsto_toReal hqfin.ne).comp
      (tendsto_clippedCircle_length (fun _ => q) q hq hnq (fun _ => hq) (fun _ => rfl)
        (fun _ => tendsto_const_nhds) A a hA ha haT T hT hTlim
          (R ^ p.natDegree) (pow_nonneg hRpos.le _))
    exact HQ.sub HP
  · intro R hR k
    have hR1 : 1 < R := (le_max_left 1 B).trans_lt hR
    have hRpos : 0 < R := lt_trans (by norm_num) hR1
    have hpow : R ≤ R ^ p.natDegree := by
      simpa only [pow_one] using pow_le_pow_right₀ hR1.le (show 1 ≤ p.natDegree by omega)
    have hlarge : B < R ^ p.natDegree := ((le_max_right 1 B).trans_lt hR).trans_le hpow
    have H := circle_tail_length_difference_le (P k) q (hP k) hq
      (by simpa only [hd k] using hn) (by rw [hdq, hd k])
      (hcenter k) hcenterq C₀ hC.le (hcP k) hcq (A k) (hA k) (T k) (hT k)
      (R ^ p.natDegree) (pow_pos hRpos _) (by simpa only [hd k] using hlarge)
    rw [hd k] at H
    dsimp only [f, E, K]
    rw [inverse_circleThroughZero_length_split q hnq (A k) (hA k) (T k) (hT k)
        (R ^ p.natDegree),
      inverse_circleThroughZero_length_split (P k) (hnP k) (A k) (hA k) (T k) (hT k)
        (R ^ p.natDegree)]
    convert H using 1
    rw [abs_sub_comm]
    congr 1
    ring
  · have hnR : (0 : ℝ) < p.natDegree := by exact_mod_cast hnp
    have hx : 0 < (p.natDegree : ℝ)⁻¹ := inv_pos.mpr hnR
    have H := (((tendsto_rpow_neg_atTop hx).comp
      (tendsto_pow_atTop hnp.ne')).const_mul K).div_const
        (1 - (2 : ℝ) ^ (-(p.natDegree : ℝ)⁻¹))
    simpa only [mul_zero, zero_div, Function.comp_def, E] using H
  · exact tendsto_clippedLine_length_difference p q hp hq hnp hdq a ha
end EHP
end
end
section
noncomputable section
open Polynomial Complex MeasureTheory Filter Set Metric
open scoped Topology ENNReal NNReal ComplexConjugate
namespace EHP
theorem power_affine_line_truncation_length (n : ℕ) (hn : 0 < n)
    (u : ℂ) (hu : ‖u‖ = 1) (R : ℝ) (hR : 0 ≤ R) :
    μH[1] (affineLineTruncation (X ^ n) 0 u R) = ENNReal.ofReal (2 * n * R) := by
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq u hn
  have hvnorm : ‖v‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg v) hn.ne').mp (by rw [← norm_pow, hv, hu])
  have hv0 : v ≠ 0 := norm_pos_iff.mp (by rw [hvnorm]; norm_num)
  have hu0 : u ≠ 0 := norm_pos_iff.mp (by rw [hu]; norm_num)
  let S := (fun z : ℂ => z ^ n) ⁻¹' (ofReal '' Icc (-(R ^ n)) (R ^ n))
  have he : affineLineTruncation (X ^ n) 0 u R = (fun z : ℂ => v * z) '' S := by
    ext z
    simp only [affineLineTruncation, natDegree_X_pow, mem_preimage, mem_image,
      zero_add, eval_pow, eval_X]
    constructor
    · rintro ⟨s, hs, he⟩
      refine ⟨v⁻¹ * z, ?_, by simp only [← mul_assoc, mul_inv_cancel₀ hv0, one_mul]⟩
      refine ⟨s, hs, ?_⟩
      dsimp only
      rw [mul_pow, inv_pow, hv, ← he]
      simp only [← mul_assoc, inv_mul_cancel₀ hu0, one_mul]
    · rintro ⟨w, hw, rfl⟩
      rcases hw with ⟨s, hs, he⟩
      dsimp only at he
      exact ⟨s, hs, by rw [mul_pow, hv, ← he]⟩
  have hi : Isometry (fun z : ℂ => v * z) := by
    apply isometry_iff_dist_eq.mpr
    intro z w
    simp only [dist_eq_norm, ← mul_sub, norm_mul, hvnorm, one_mul]
  rw [he, hi.hausdorffMeasure_image (Or.inl (by norm_num))]
  exact power_line_truncation_length n hn R hR
theorem affineLineDeficit_power (n : ℕ) (hn : 0 < n) (u : ℂ) (hu : ‖u‖ = 1) :
    affineLineDeficit (X ^ n) 0 u = 0 := by
  have H := tendsto_affineLineDeficit (X ^ n) (monic_X_pow n)
    (by simpa only [natDegree_X_pow] using hn) 0 u hu
  have he : (fun R : ℝ => 2 * (X ^ n : ℂ[X]).natDegree * R -
      (μH[1] (affineLineTruncation (X ^ n) 0 u R)).toReal) =ᶠ[atTop] fun _ => 0 := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    rw [power_affine_line_truncation_length n hn u hu R hR,
      ENNReal.toReal_ofReal (by positivity), natDegree_X_pow, sub_self]
  exact tendsto_nhds_unique H (tendsto_congr' he |>.mpr tendsto_const_nhds)
theorem tendsto_circle_inverse_model_difference
    (P : ℕ → ℂ[X]) (p : ℂ[X]) (hp : p.Monic) (hn : 2 ≤ p.natDegree)
    (hP : ∀ k, (P k).Monic) (hd : ∀ k, (P k).natDegree = p.natDegree)
    (hcenter : ∀ k, IsCentered (P k))
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (A : ℕ → ℂ) (a : ℂ) (hA : ∀ k, ‖A k‖ = 1) (ha : ‖a‖ = 1)
    (haT : Tendsto A atTop (𝓝 a))
    (T : ℕ → ℝ) (hT : ∀ k, T k ≠ 0) (hTlim : Tendsto T atTop (𝓝 0)) :
    Tendsto (fun k =>
      (μH[1] ((fun z : ℂ => z ^ p.natDegree) ⁻¹' circleThroughZero (A k) (T k))).toReal -
      (μH[1] ((P k).eval ⁻¹' circleThroughZero (A k) (T k))).toReal) atTop
        (𝓝 (affineLineDeficit p 0 (conj a))) := by
  have hnp : 0 < p.natDegree := by omega
  have hqcenter : IsCentered (X ^ p.natDegree : ℂ[X]) := by
    simp only [IsCentered, natDegree_X_pow, coeff_X_pow,
      ite_eq_right (show p.natDegree - 1 ≠ p.natDegree by omega)]
  have H := tendsto_circle_inverse_length_difference P p (X ^ p.natDegree) hp
    (monic_X_pow _) hn (natDegree_X_pow _) hP hd hcenter hqcenter hc A a hA ha haT T hT hTlim
  simpa only [eval_pow, eval_X, affineLineDeficit_power p.natDegree hnp (conj a)
    (by simpa using ha), sub_zero] using H
end EHP
end
end
