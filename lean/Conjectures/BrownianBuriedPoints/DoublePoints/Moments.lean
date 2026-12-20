import Conjectures.BrownianBuriedPoints.DoublePoints.Foundation

noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal

namespace Conjectures.BrownianBuriedPoints.DoubleAux

open ExcursionsBrownianBase FrozenTargets FiniteContactAux AvoidanceRotationalTube

private def firstDisk (x : ℂ) (r : ℝ) : Set (Ω × Ω) :=
  {p | X p.1 1 + X p.2 1 ∈ closedBall x r}

private lemma first_eval {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P) :
    (P.prod P).map (fun f => X f 1) = gauss2D 1 := by
  have h := dp_increment_law hB (s := 1) (t := 0) zero_le_one le_rfl
  rw [dist_zero_right, norm_one, Real.toNNReal_one] at h
  refine (Measure.map_congr ?_).trans h
  filter_upwards [ae_X_zero hB.toIsPreBrownianReal] with f hf
  simp only [hf, sub_zero]

private lemma first_loss {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (x : ℂ) {r : ℝ} (hr : 0 < r) {S : Set Ω} (hS : MeasurableSet S) :
    ((P.prod P).prod (P.prod P)) (firstDisk x r ∩ Prod.fst ⁻¹' S) ≤
      (P.prod P) S * ENNReal.ofReal (r^2) := by
  let μ := P.prod P
  let k := ENNReal.ofReal (r^2)
  have hd : MeasurableSet (firstDisk x r) :=
    measurableSet_closedBall.preimage
      (((measurable_X_eval 1).comp measurable_fst).add
       ((measurable_X_eval 1).comp measurable_snd))
  rw [Measure.prod_apply (hd.inter (hS.preimage measurable_fst))]
  calc
    _ ≤ ∫⁻ f, S.indicator (fun _ => k) f ∂μ := by
      refine lintegral_mono ?_
      intro f
      by_cases hf : f ∈ S
      · rw [Set.indicator_of_mem hf]
        have hu := dp_gauss_upper (x - X f 1) hr
        rw [← first_eval hB, Measure.map_apply (measurable_X_eval 1) measurableSet_closedBall] at hu
        refine le_trans (measure_mono ?_) hu
        intro g hg
        change X g 1 ∈ closedBall (x - X f 1) r
        have hm : X f 1 + X g 1 ∈ closedBall x r := hg.1
        rw [mem_closedBall, ← dist_sub_right (X f 1 + X g 1) x (X f 1), add_sub_cancel_left] at hm
        exact hm
      · rw [Set.indicator_of_notMem hf]
        have hzero : Prod.mk f ⁻¹' (firstDisk x r ∩ Prod.fst ⁻¹' S) = ∅ :=
          Set.eq_empty_of_forall_notMem fun _ h => hf h.2
        change (P.prod P) (Prod.mk f ⁻¹' (firstDisk x r ∩ Prod.fst ⁻¹' S)) ≤ 0
        rw [hzero, measure_empty]
    _ = _ := by rw [lintegral_indicator hS, setLIntegral_const, mul_comm]

private lemma first_loss_right {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (x : ℂ) {r : ℝ} (hr : 0 < r) {S : Set Ω} (hS : MeasurableSet S) :
    ((P.prod P).prod (P.prod P)) (firstDisk x r ∩ Prod.snd ⁻¹' S) ≤
      (P.prod P) S * ENNReal.ofReal (r^2) := by
  refine le_trans (measure_mono ?_)
    ((Measure.measurePreserving_swap.measure_preimage_le _).trans (first_loss hB x hr hS))
  intro fg hf
  exact ⟨show X fg.2 1 + X fg.1 1 ∈ closedBall x r by rw [add_comm]; exact hf.1, hf.2⟩

private def firstNear (x : ℂ) (η : ℝ) : Set Ω :=
  {f | ∃ t ∈ I_unit, dist x (X f t) < η}

private lemma first_meas (x : ℂ) (η : ℝ) : MeasurableSet (firstNear x η) := by
  have hm : Measurable (fun f : Ω => (f,x)) := measurable_id.prodMk measurable_const
  have h := ((dp_avoid_meas 1 η).preimage hm).compl
  have he : firstNear x η =
      ((fun f : Ω => (f,x)) ⁻¹' {u : Ω × ℂ | ∀ t ∈ Icc (0:ℝ) 1, η ≤ dist u.2 (X u.1 t)})ᶜ := by
    ext f
    simp only [firstNear, I_unit, mem_ofPred_eq, mem_compl_iff, mem_preimage, not_forall,
      not_le]
    constructor <;> rintro ⟨t,ht,he⟩ <;> exact ⟨t,ht,he⟩
  rw [he]
  exact h

private lemma first_keep {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (x : ℂ) {r : ℝ} (hr : 0 < r) {A B : Set Ω}
    (hA : MeasurableSet A) (hB' : MeasurableSet B)
    {c : ℝ≥0∞} (hc : c ≠ ∞)
    (ha : (P.prod P) A ≤ c/2/2) (hb : (P.prod P) B ≤ c/2/2)
    (hl : c * ENNReal.ofReal (r^2) ≤ gauss2D 2 (closedBall x r)) :
    c/2 * ENNReal.ofReal (r^2) ≤
      ((P.prod P).prod (P.prod P)) {p | p ∈ firstDisk x r ∧ p.1 ∉ A ∧ p.2 ∉ B} := by
  let μ := P.prod P
  let G := {p : Ω × Ω | p ∈ firstDisk x r ∧ p.1 ∉ A ∧ p.2 ∉ B}
  let D := firstDisk x r
  let U : Set (Ω × Ω) := D ∩ Prod.fst ⁻¹' A
  let V : Set (Ω × Ω) := D ∩ Prod.snd ⁻¹' B
  let k := ENNReal.ofReal (r^2)
  have hd : c * k ≤ (μ.prod μ) D := by
    have hm : Measurable (fun z : Ω × Ω => X z.1 1 + X z.2 1) :=
      ((measurable_X_eval _).comp measurable_fst).add ((measurable_X_eval _).comp measurable_snd)
    rw [← dp_sum_law hB, Measure.map_apply hm measurableSet_closedBall] at hl
    exact hl
  have hu : (μ.prod μ) U ≤ c/2/2 * k :=
    (first_loss hB x hr hA).trans (mul_le_mul_of_nonneg_right ha bot_le)
  have hv : (μ.prod μ) V ≤ c/2/2 * k :=
    (first_loss_right hB x hr hB').trans (mul_le_mul_of_nonneg_right hb bot_le)
  have hbad : (μ.prod μ) (U ∪ V) ≤ c/2*k := by
    refine (measure_union_le U V).trans ((add_le_add hu hv).trans_eq ?_)
    rw [← add_mul, ENNReal.add_halves]
  have hsub : D ⊆ G ∪ (U ∪ V) := by
    intro z hz
    by_cases h1 : z.1 ∈ A
    · exact Or.inr (Or.inl ⟨hz,h1⟩)
    by_cases h2 : z.2 ∈ B
    · exact Or.inr (Or.inr ⟨hz,h2⟩)
    exact Or.inl ⟨hz,h1,h2⟩
  have hfin : c/2*k ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.div_lt_top hc (by norm_num)).ne ENNReal.ofReal_ne_top
  apply (ENNReal.add_le_add_iff_right hfin).mp
  calc
    _ = c*k := by rw [← add_mul, ENNReal.add_halves]
    _ ≤ (μ.prod μ) D := hd
    _ ≤ (μ.prod μ) (G ∪ (U ∪ V)) := measure_mono hsub
    _ ≤ (μ.prod μ) G + (μ.prod μ) (U ∪ V) := measure_union_le _ _
    _ ≤ _ := add_le_add le_rfl hbad

private lemma first_reversed {g : Ω} {x : ℂ} {η : ℝ}
    (hg : revFull2 1 g ∉ firstNear (-x) η) (t : ℝ) (ht : t ∈ I_unit) :
    η ≤ ‖x + (X g 1 - X g t)‖ := by
  have hne : η ≤ dist (-x) (X (revFull2 1 g) (1-t)) :=
    le_of_not_gt fun hm => hg ⟨1-t, ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩, hm⟩
  have ht1 : 1-t ≤ ((1:ℝ≥0):ℝ) := by simpa only [NNReal.coe_one] using sub_le_self 1 ht.1
  rw [X_revFull2_of_le _ _ (sub_nonneg.mpr ht.2) ht1, NNReal.coe_one,
    sub_sub_cancel, dist_eq_norm, show -x - (X g 1 - X g t) = -(x + (X g 1 - X g t)) by abel, norm_neg] at hne
  exact hne

private lemma first_close {f g h j : Ω} {s t : ℝ} {r : ℝ}
    (hd : (h,j) ∈ firstDisk (X f s - X f 1 - X g t) r) :
    closeAt r ((f,g),(h,j)) (s,t) := by
  change dist (X h 1 + X j 1) (X f s - X f 1 - X g t) ≤ r at hd
  change dist (X f s) (X f 1 + X h 1 + X j 1 + X g t) ≤ r
  rw [dist_comm,dist_eq_norm,show X f 1 + X h 1 + X j 1 + X g t - X f s =
    X h 1 + X j 1 - (X f s - X f 1 - X g t) by abel]
  rwa [dist_eq_norm] at hd

private lemma first_bridges {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (S : Stock (P.prod P)) :
    ∃ η : ℝ, 0 < η ∧ ∃ c : ℝ≥0∞, 0 < c ∧ c ≠ ∞ ∧
      ∀ n : ℕ, ∀ p : Stamp, ∀ y : Ω × Ω, allowed S.K y.1 p.1 → allowed S.K y.2 p.2 →
        c * ENNReal.ofReal ((eps n)^2) ≤
          ((P.prod P).prod (P.prod P)) {z | p ∈ choices S.K η n (y,z)} := by
  obtain ⟨l,hl,hlf,hgauss⟩ := dp_gauss_lower (add_pos S.hL S.hL)
  have hl2 := ENNReal.half_pos hl.ne'
  obtain ⟨η,hη,hpolar⟩ := dp_polar hB S.hd S.hL (D := 1) zero_lt_one
    (ENNReal.half_pos hl2.ne')
  refine ⟨η,hη,l/2,hl2,(ENNReal.div_lt_top hlf (by norm_num)).ne,?_⟩
  rintro n ⟨s,t⟩ ⟨f,g⟩ hf hg
  obtain ⟨_,_,_,_,_,_,_,hx,hx'⟩ := S.valid f s hf
  obtain ⟨_,_,_,_,_,hy,hy',_,_⟩ := S.valid g t hg
  let x := X f s - X f 1
  let y := X g t
  let A := firstNear x η
  let B := revFull2 1 ⁻¹' firstNear (-y) η
  rw [dist_eq_norm] at hx hx'
  have hxy : ‖x-y‖ ≤ S.L + S.L := (norm_sub_le x y).trans (add_le_add hx' hy')
  have hA : (P.prod P) A ≤ l/2/2 := hpolar x hx hx'
  have hB0 : (P.prod P) B ≤ l/2/2 := by
    refine ((measurePreserving_revFull2 hB.toIsPreBrownianReal 1).measure_preimage_le _).trans ?_
    exact hpolar (-y) (by rw [norm_neg]; exact hy) (by rw [norm_neg]; exact hy')
  have hr : 0 < eps n := by unfold eps; positivity
  have hr1 : eps n ≤ 1 := by
    apply (div_le_one (by positivity : 0 < (n:ℝ)+1)).mpr
    simp
  have hm : MeasurableSet B := (first_meas (-y) η).preimage (measurable_revFull2 1)
  refine (first_keep hB (x-y) hr (first_meas x η) hm hlf hA hB0
    (hgauss _ hxy _ hr hr1)).trans (measure_mono ?_)
  rintro ⟨h,j⟩ ⟨hclose,h1,h2⟩
  exact ⟨⟨hf, hg, fun u hu => le_of_not_gt fun hh => h1 ⟨u,hu,hh⟩,
    first_reversed h2⟩, first_close hclose⟩

private def firstMarks (K : Set (Ω × ℝ)) : Set (Ω × ℝ) :=
  {q | allowed K q.1 q.2}

private def firstTime (K : Set (Ω × ℝ)) (s : ℝ) : Set Ω :=
  (fun f => (f,s)) ⁻¹' firstMarks K

private lemma first_marks_meas {K : Set (Ω × ℝ)} (hk : IsCompact K) :
    MeasurableSet (firstMarks K) := by
  have hm : Measurable (fun p : Ω × ℝ => (stopMap2 1 p.1,p.2)) :=
    ((measurable_stopMap2 _).comp measurable_fst).prodMk measurable_snd
  exact hk.measurableSet.preimage hm

private lemma first_slice {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K : Set (Ω × ℝ)} (hk : IsCompact K) {η : ℝ} {n : ℕ} {p : Stamp}
    {k : ℝ≥0∞} (h : ∀ y : Ω × Ω, allowed K y.1 p.1 → allowed K y.2 p.2 →
      k ≤ (μ.prod μ) {z | p ∈ choices K η n (y,z)}) :
    k * (μ (firstTime K p.1) * μ (firstTime K p.2)) ≤
      four μ {z | p ∈ choices K η n z} := by
  let D := firstTime K p.1 ×ˢ firstTime K p.2
  have hm (s : ℝ) : MeasurableSet (firstTime K s) :=
    measurable_prodMk_right (first_marks_meas hk)
  have hD : MeasurableSet D := (hm p.1).prod (hm p.2)
  have hQ : MeasurableSet {z | p ∈ choices K η n z} :=
    measurable_prodMk_right (dp_choices_meas hk η n)
  unfold four
  rw [Measure.prod_apply hQ]
  calc
    _ = ∫⁻ y, D.indicator (fun _ => k) y ∂μ.prod μ := by
      rw [lintegral_indicator hD, setLIntegral_const]
      exact congrArg (k * ·) (Measure.prod_prod _ _).symm
    _ ≤ _ := by
      apply lintegral_mono
      intro y
      by_cases hy : y ∈ D
      · rw [Set.indicator_of_mem hy]
        exact h y hy.1 hy.2
      · rw [Set.indicator_of_notMem hy]
        exact zero_le

private lemma first_unit : IsProbabilityMeasure unitLaw := by
  constructor
  unfold unitLaw
  rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]

private lemma first_total {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K : Set (Ω × ℝ)} (hk : IsCompact K) {η : ℝ} {n : ℕ} {k : ℝ≥0∞} (hkf : k ≠ ∞)
    (h : ∀ p : Stamp, ∀ y : Ω × Ω, allowed K y.1 p.1 → allowed K y.2 p.2 →
      k ≤ (μ.prod μ) {z | p ∈ choices K η n (y,z)}) :
    k * ((μ.prod unitLaw) (firstMarks K) * (μ.prod unitLaw) (firstMarks K)) ≤
      ((four μ).prod pairLaw) {w : Block × Stamp | w.2 ∈ choices K η n w.1} := by
  have : IsProbabilityMeasure unitLaw := first_unit
  have : IsProbabilityMeasure pairLaw := by unfold pairLaw; infer_instance
  have : IsProbabilityMeasure (four μ) := by unfold four; infer_instance
  let F := fun t => μ (firstTime K t)
  have hf : Measurable F := measurable_measure_prodMk_right (first_marks_meas hk)
  have he : (μ.prod unitLaw) (firstMarks K) = ∫⁻ t, F t ∂unitLaw :=
    Measure.prod_apply_symm (first_marks_meas hk)
  have hp : (∫⁻ p, F p.1 * F p.2 ∂pairLaw) =
      (∫⁻ t, F t ∂unitLaw) * (∫⁻ t, F t ∂unitLaw) :=
    lintegral_prod_mul hf.aemeasurable hf.aemeasurable
  rw [he, ← hp, ← lintegral_const_mul' k _ hkf,
    Measure.prod_apply_symm (dp_choices_meas hk η n)]
  exact lintegral_mono fun p => first_slice hk (h p)

private lemma first_average {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K : Set (Ω × ℝ)} (hk : IsCompact K) (η : ℝ) (n : ℕ) :
    (∫⁻ z, mass K η n z ∂four μ) =
      weight n * ((four μ).prod pairLaw) {w : Block × Stamp | w.2 ∈ choices K η n w.1} := by
  have : IsProbabilityMeasure unitLaw := first_unit
  have : IsProbabilityMeasure pairLaw := by unfold pairLaw; infer_instance
  have hw : weight n ≠ ∞ := ENNReal.ofReal_ne_top
  rw [Measure.prod_apply (dp_choices_meas hk η n), ← lintegral_const_mul' _ _ hw]
  apply lintegral_congr
  intro z
  unfold mass sample
  rw [smul_apply, Measure.restrict_apply_univ]
  rfl

theorem dp_first {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P) (S : Stock (P.prod P)) :
    ∃ η : ℝ, 0 < η ∧ ∃ a : ℝ≥0∞, 0 < a ∧ a ≠ ∞ ∧
      ∀ᶠ n : ℕ in atTop, a ≤ ∫⁻ z, mass S.K η n z ∂four (P.prod P) := by
  obtain ⟨η,hη,c,hc,hcf,h⟩ := first_bridges hB S
  let q := ((P.prod P).prod unitLaw) (firstMarks S.K)
  have : IsProbabilityMeasure unitLaw := first_unit
  have hq : 0 < q := S.pos
  have hqf : q ≠ ∞ := measure_ne_top _ _
  refine ⟨η,hη,c*(q*q),ENNReal.mul_pos hc.ne' (ENNReal.mul_pos hq.ne' hq.ne').ne',
    ENNReal.mul_ne_top hcf (ENNReal.mul_ne_top hqf hqf),Eventually.of_forall fun n => ?_⟩
  have hr : 0 < (eps n)^2 := by unfold eps; positivity
  have hw : weight n * ENNReal.ofReal ((eps n)^2) = 1 := by
    unfold weight
    rw [ENNReal.ofReal_inv_of_pos hr,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top]
  rw [first_average S.compact]
  calc
    _ = weight n * (c * ENNReal.ofReal ((eps n)^2) * (q*q)) := by
      rw [← mul_assoc (weight n) (c * _) (q*q), mul_left_comm (weight n) c, hw, mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (first_total S.compact (ENNReal.mul_ne_top hcf ENNReal.ofReal_ne_top) (h n)) zero_le


end Conjectures.BrownianBuriedPoints.DoubleAux

noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal

namespace Conjectures.BrownianBuriedPoints.DoubleAux

open ExcursionsBrownianBase FrozenTargets FiniteContactAux AvoidanceRotationalTube

private def papersCore (α R : ℝ) : ℂ → ℝ≥0∞ :=
  (ball (0:ℂ) R).indicator (fun a => (edist a 0)^(-α))

private lemma papers_core_meas (α R : ℝ) : Measurable (papersCore α R) := by
  exact (ENNReal.continuous_rpow_const.measurable.comp
    (measurable_id.edist measurable_const)).indicator measurableSet_ball

private lemma papers_finite {α : ℝ} (hα : α < 2) :
    (∫⁻ z : ℂ, papersCore α 1 z) ≠ ∞ := by
  have hi : Integrable (fun z : ℂ => ‖z‖ ^ (-α))
      (volume.restrict (ball (0:ℂ) 1)) := by
    apply integrableOn_ball_of_norm_le_rpow (C := (1:ℝ)) (α := α)
      (by rw [Complex.finrank_real_complex]; norm_num)
      (by rw [Complex.finrank_real_complex]; norm_num; exact hα)
    · filter_upwards with z
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _), one_mul]
    · exact (show Measurable (fun z : ℂ => ‖z‖ ^ (-α)) by fun_prop).aestronglyMeasurable
  have he : (fun z : ℂ => (edist z 0)^(-α)) =ᵐ[volume]
      (fun z : ℂ => ENNReal.ofReal (‖z‖ ^ (-α))) := by
    have hn : ∀ᵐ z : ℂ ∂volume, z ≠ 0 := by
      rw [ae_iff]
      simp
    filter_upwards [hn] with z hz
    rw [edist_dist, dist_zero_right, ENNReal.ofReal_rpow_of_pos (norm_pos_iff.mpr hz)]
  unfold papersCore
  rw [lintegral_indicator measurableSet_ball, lintegral_congr_ae (ae_restrict_of_ae he)]
  exact hi.lintegral_lt_top.ne

private lemma papers_dilate (α : ℝ) {R : ℝ} (hr : 0 < R) (z : ℂ) :
    papersCore α R z = ENNReal.ofReal (R^(-α)) * papersCore α 1 (R⁻¹ • z) := by
  have hm : R⁻¹ • z ∈ ball (0:ℂ) 1 ↔ z ∈ ball (0:ℂ) R := by
    rw [mem_ball, mem_ball, dist_zero_right, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_lt_iff₀ hr, mul_one]
  unfold papersCore
  by_cases hz : z ∈ ball (0:ℂ) R
  · rw [indicator_of_mem hz, indicator_of_mem (hm.mpr hz)]
    have hd : edist z 0 = ENNReal.ofReal R * edist (R⁻¹ • z) 0 := by
      rw [edist_dist, dist_zero_right, edist_dist, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hr.le), ← ENNReal.ofReal_mul hr.le,
        mul_inv_cancel_left₀ hr.ne']
    rw [hd, ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top (edist_ne_top _ _),
      ENNReal.ofReal_rpow_of_pos hr]
  · rw [indicator_of_notMem hz, indicator_of_notMem (mt hm.mp hz), mul_zero]

private lemma papers_core_integral (α : ℝ) {R : ℝ} (hr : 0 < R) :
    (∫⁻ z : ℂ, papersCore α R z) =
      ENNReal.ofReal (R^(2-α)) * ∫⁻ z : ℂ, papersCore α 1 z := by
  have hm : Measurable (fun z : ℂ => R⁻¹ • z) := measurable_const_smul _
  simp_rw [papers_dilate α hr]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_map (papers_core_meas α 1) hm,
    Measure.map_addHaar_smul volume (inv_ne_zero hr.ne'),
    Complex.finrank_real_complex, inv_pow, inv_inv, abs_of_nonneg (sq_nonneg R),
    lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
  have hpow : R^(-α) * R^2 = R^(2-α) := by
    rw [show (2:ℝ)-α = -α+2 by ring, Real.rpow_add hr, Real.rpow_two]
  rw [hpow]

private lemma papers_density {h : ℝ≥0} (hh : 0 < h) :
    gauss2D h ≤ ENNReal.ofReal (h : ℝ)⁻¹ • (volume : Measure ℂ) := by
  have hgm := ClockFoundation.gauss2D_shift_le_smul_volume hh.ne' 0
  have he : gauss2D h ≤ ENNReal.ofReal (1/(2*Real.pi*(h : ℝ))) • (volume : Measure ℂ) := by
    simpa only [zero_add, Measure.map_id'] using hgm
  refine he.trans ?_
  have h' := NNReal.coe_pos.mpr hh
  have hc : 1/(2*Real.pi*(h : ℝ)) ≤ (h : ℝ)⁻¹ := by
    rw [← one_div (h : ℝ)]
    exact one_div_le_one_div_of_le h' (by nlinarith only [Real.pi_gt_three, h'])
  intro s
  exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hc) (zero_le : (0:ℝ≥0∞) ≤ volume s)

private lemma papers_disk {h : ℝ≥0} (hh : 0 < h) (x : ℂ) {r : ℝ} (hr : 0 < r) :
    gauss2D h (closedBall x (2*r)) ≤ ENNReal.ofReal (4*Real.pi*r^2*(h:ℝ)⁻¹) := by
  refine ((papers_density hh) (closedBall x (2*r))).trans ?_
  rw [smul_apply, smul_eq_mul, Complex.volume_closedBall,
    ← ENNReal.ofReal_pow (by positivity : 0 ≤ 2*r), ← ENNReal.ofReal_coe_nnreal,
    NNReal.coe_real_pi, ← ENNReal.ofReal_mul (sq_nonneg _),
    ← ENNReal.ofReal_mul (by positivity)]
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))

private lemma papers_swap (h k : ℝ≥0) (u : ℝ) :
    (∫⁻ a : ℂ, gauss2D k (closedBall a u) ∂gauss2D h) =
      ∫⁻ b : ℂ, gauss2D h (closedBall b u) ∂gauss2D k := by
  let S := {p : ℂ × ℂ | dist p.2 p.1 ≤ u}
  have hs : MeasurableSet S :=
    measurableSet_le (measurable_snd.dist measurable_fst) measurable_const
  change (∫⁻ a : ℂ, gauss2D k (Prod.mk a ⁻¹' S) ∂gauss2D h) = _
  rw [← Measure.prod_apply hs, Measure.prod_apply_symm hs]
  apply lintegral_congr
  intro b
  congr 1
  ext a
  change dist b a ≤ u ↔ dist a b ≤ u
  rw [dist_comm]

private lemma papers_small {h k : ℝ≥0} (hk : 0 < k)
    {r T' : ℝ} (hr : 0 < r) (ht : 0 < T') (htk : T' ≤ k) :
    (∫⁻ a : ℂ, gauss2D k (closedBall a (2*r)) ∂gauss2D h) ≤
      ENNReal.ofReal (4*Real.pi*r^2*T'⁻¹) := by
  calc
    _ ≤ ∫⁻ _ : ℂ, ENNReal.ofReal (4*Real.pi*r^2*(k:ℝ)⁻¹) ∂gauss2D h :=
       lintegral_mono (fun a => papers_disk hk a hr)
    _ = ENNReal.ofReal (4*Real.pi*r^2*(k:ℝ)⁻¹) := by
      rw [lintegral_const, measure_univ, mul_one]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_mul_of_nonneg_left (inv_anti₀ ht htk) (by positivity)

private lemma papers_near {h k : ℝ≥0} (hh : 0 < h) (hk : 0 < k)
    {r R : ℝ} (hr : 0 < r) (hR : 0 < R) (he : R^4=(h:ℝ)*k) :
    (∫⁻ a : ℂ, gauss2D k (closedBall a (2*r)) ∂gauss2D h) ≤
      ENNReal.ofReal (4*Real.pi*r^2*(R^2)⁻¹) := by
  by_cases hle : R^2 ≤ (k:ℝ)
  · exact papers_small hk hr (sq_pos_of_pos hR) hle
  · have hle' : R^2 ≤ (h:ℝ) := by
      by_contra! hn
      have hlt := mul_lt_mul_of_pos_right hn (NNReal.coe_pos.mpr hk)
      have hlt' := mul_lt_mul_of_pos_left (lt_of_not_ge hle) (sq_pos_of_pos hR)
      have hf : (h:ℝ)*k < R^2*R^2 := hlt.trans hlt'
      rw [← he, ← pow_add] at hf
      exact lt_irrefl _ hf
    rw [papers_swap]
    exact papers_small hh hr (sq_pos_of_pos hR) hle'

private lemma papers_bound (a : ℂ) {α R : ℝ} (ha : 0 ≤ α) (hr : 0 < R) :
    (edist a 0)^(-α) ≤ papersCore α R a + ENNReal.ofReal (R^(-α)) := by
  by_cases h : a ∈ ball (0:ℂ) R
  · rw [papersCore, indicator_of_mem h]
    exact le_self_add
  · rw [papersCore, indicator_of_notMem h, zero_add, ← ENNReal.ofReal_rpow_of_pos hr,
       ENNReal.rpow_neg, ENNReal.rpow_neg, ENNReal.inv_le_inv, edist_dist]
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal
      (le_of_not_gt fun h' => h (mem_ball.mpr h'))) ha

private lemma papers_inside {h : ℝ≥0} (hh : 0 < h)
    (α : ℝ) {R : ℝ} (hr : 0 < R) :
    (∫⁻ a : ℂ, papersCore α R a ∂gauss2D h) ≤
      ENNReal.ofReal (h : ℝ)⁻¹ * (ENNReal.ofReal (R^(2-α)) *
        ∫⁻ a : ℂ, papersCore α 1 a) := by
  have hle := lintegral_mono' (papers_density hh) (le_refl (papersCore α R))
  rw [lintegral_smul_measure, smul_eq_mul, papers_core_integral α hr] at hle
  exact hle

private lemma papers_two_terms {α : ℝ} (hα : 0 ≤ α)
    {h k : ℝ≥0} (hh : 0 < h) (hk : 0 < k)
    {r R : ℝ} (hr : 0 < r) (hR : 0 < R) (he : R^4=(h:ℝ)*k) :
    (∫⁻ a : ℂ, ∫⁻ b : ℂ, Set.indicator (closedBall a (2*r))
         (fun _ => (edist a 0)^(-α)) b ∂gauss2D k ∂gauss2D h) ≤
      (ENNReal.ofReal (h : ℝ)⁻¹ * (ENNReal.ofReal (R^(2-α)) *
        ∫⁻ a : ℂ, papersCore α 1 a)) * ENNReal.ofReal (4*Real.pi*r^2*(k:ℝ)⁻¹) +
      ENNReal.ofReal (R^(-α)) * ENNReal.ofReal (4*Real.pi*r^2*(R^2)⁻¹) := by
  simp_rw [lintegral_indicator_const measurableSet_closedBall]
  calc
    _ ≤ ∫⁻ a : ℂ, (papersCore α R a * ENNReal.ofReal (4*Real.pi*r^2*(k:ℝ)⁻¹) +
        ENNReal.ofReal (R^(-α)) * gauss2D k (closedBall a (2*r))) ∂gauss2D h := by
      apply lintegral_mono
      intro a
      refine (mul_le_mul_of_nonneg_right (papers_bound a hα hR) zero_le).trans ?_
      rw [add_mul]
      exact add_le_add_left (mul_le_mul_of_nonneg_left (papers_disk hk a hr) zero_le) _
    _ ≤ _ := by
      have hm : Measurable (fun a : ℂ =>
          papersCore α R a * ENNReal.ofReal (4*Real.pi*r^2*(k:ℝ)⁻¹)) :=
        (papers_core_meas α R).mul measurable_const
      rw [lintegral_add_left hm,
        lintegral_mul_const _ (papers_core_meas α R),
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact add_le_add (mul_le_mul_of_nonneg_right (papers_inside hh α hR) zero_le)
        (mul_le_mul_of_nonneg_left (papers_near hh hk hr hR he) zero_le)

private lemma papers_radius (α : ℝ) {R h k : ℝ}
    (hh : 0 < h) (hk : 0 < k) (hR : 0 < R) (he : R^4 = h*k) :
    R^(-(2+α)) = h^(-((2+α)/4))*k^(-((2+α)/4)) := by
  rw [← Real.mul_rpow hh.le hk.le, ← he,
    ← Real.rpow_natCast_mul hR.le]
  congr 1
  push_cast
  ring

private lemma papers_radii (α X : ℝ) {R h k : ℝ}
    (hh : 0 < h) (hk : 0 < k) (hR : 0 < R) (he : R^4 = h*k) :
    h⁻¹ * R^(2-α) * (X*k⁻¹) = X * (h^(-((2+α)/4))*k^(-((2+α)/4))) ∧
    R^(-α) * (X*(R^2)⁻¹) = X * (h^(-((2+α)/4))*k^(-((2+α)/4))) := by
  rw [← papers_radius α hh hk hR he]
  have hi : R^(2-α) * (R^4)⁻¹ = R^(-(2+α)) := by
    rw [← Real.rpow_natCast (x := R) (n := 4),
      ← Real.rpow_neg hR.le, ← Real.rpow_add hR]
    congr 1
    push_cast
    ring
  have ho : R^(-α) * (R^2)⁻¹ = R^(-(2+α)) := by
    rw [← Real.rpow_two, ← Real.rpow_neg hR.le, ← Real.rpow_add hR]
    congr 1
    ring
  rw [he, mul_inv] at hi
  constructor
  · rw [← hi]
    ring
  · rw [← ho]
    ring

private lemma papers_finish (α r : ℝ) (D : ℝ≥0∞)
    {h k : ℝ≥0} (hh : 0 < h) (hk : 0 < k) {R : ℝ} (hR : 0 < R)
    (he : R^4=(h:ℝ)*k) :
    (ENNReal.ofReal (h : ℝ)⁻¹ * (ENNReal.ofReal (R^(2-α)) * D)) *
        ENNReal.ofReal (4*Real.pi*r^2*(k:ℝ)⁻¹) +
      ENNReal.ofReal (R^(-α)) * ENNReal.ofReal (4*Real.pi*r^2*(R^2)⁻¹) =
      ((D + 1) * ENNReal.ofReal (4*Real.pi)) * ENNReal.ofReal (r^2) *
        ((h : ℝ≥0∞)^(-((2+α)/4)) * (k : ℝ≥0∞)^(-((2+α)/4))) := by
  have hh' := NNReal.coe_pos.mpr hh
  have hk' := NNReal.coe_pos.mpr hk
  obtain ⟨hi, ho⟩ := papers_radii α (4*Real.pi*r^2) hh' hk' hR he
  have hI := congrArg ENNReal.ofReal hi
  have hO := congrArg ENNReal.ofReal ho
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity :
    0 ≤ (h:ℝ)⁻¹)] at hI
  rw [ENNReal.ofReal_mul (by positivity)] at hO
  have heq :
      ENNReal.ofReal (4*Real.pi*r^2 * ((h:ℝ)^(-((2+α)/4)) * (k:ℝ)^(-((2+α)/4)))) =
      ENNReal.ofReal (4*Real.pi) * ENNReal.ofReal (r^2) *
        ((h : ℝ≥0∞)^(-((2+α)/4)) * (k : ℝ≥0∞)^(-((2+α)/4))) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (Real.rpow_nonneg hh'.le _), ← ENNReal.ofReal_rpow_of_pos hh',
      ← ENNReal.ofReal_rpow_of_pos hk', ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_coe_nnreal]
  rw [heq] at hI hO
  rw [hO]
  calc
    _ = D * (ENNReal.ofReal (h : ℝ)⁻¹ * ENNReal.ofReal (R^(2-α)) *
        ENNReal.ofReal (4*Real.pi*r^2*(k:ℝ)⁻¹)) +
        ENNReal.ofReal (4*Real.pi) * ENNReal.ofReal (r^2) *
        ((h : ℝ≥0∞)^(-((2+α)/4)) * (k : ℝ≥0∞)^(-((2+α)/4))) := by
      congr 1
      ac_rfl
    _ = _ := by rw [hI]; ring

theorem dp_gaussian {α : ℝ} (hα : 0 ≤ α) (hα' : α < 2) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ h k : ℝ≥0, 0 < h → 0 < k → ∀ r : ℝ, 0 < r →
      (∫⁻ a : ℂ, ∫⁻ b : ℂ, Set.indicator (closedBall a (2*r))
         (fun _ => (edist a 0)^(-α)) b ∂gauss2D k ∂gauss2D h) ≤
      C * ENNReal.ofReal (r^2) *
        ((h : ℝ≥0∞)^(-((2+α)/4)) * (k : ℝ≥0∞)^(-((2+α)/4))) := by
  let D := ∫⁻ a : ℂ, papersCore α 1 a
  have hD : D ≠ ∞ := papers_finite hα'
  refine ⟨(D + 1) * ENNReal.ofReal (4*Real.pi),
    ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨hD, ENNReal.one_ne_top⟩)
      ENNReal.ofReal_ne_top, ?_⟩
  intro h k hh hk r hr
  let R := ((h:ℝ)*k)^(1/4:ℝ)
  have hhk := mul_pos (NNReal.coe_pos.mpr hh) (NNReal.coe_pos.mpr hk)
  have hR : 0 < R := Real.rpow_pos_of_pos hhk _
  have he : R^4=(h:ℝ)*k := by
    unfold R
    rw [← Real.rpow_mul_natCast hhk.le]
    norm_num
  exact (papers_two_terms hα hh hk hr hR he).trans_eq (papers_finish α r D hh hk hR he)


end Conjectures.BrownianBuriedPoints.DoubleAux

noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal

namespace Conjectures.BrownianBuriedPoints.DoubleAux

open ExcursionsBrownianBase FrozenTargets FiniteContactAux AvoidanceRotationalTube

private def kernelFn (α r : ℝ) (z : ℂ × ℂ) : ℝ≥0∞ :=
  Set.indicator (closedBall z.1 (2*r)) (fun _ => (edist z.1 0)^(-α)) z.2

private def kernelDiff (p q : Stamp) : Ω × Ω → ℂ × ℂ :=
  Prod.map (fun f : Ω => X f p.1 - X f q.1) (fun g : Ω => X g p.2 - X g q.2)

private lemma kernel_fn_meas (α r : ℝ) : Measurable (kernelFn α r) := by
  let S := {z : ℂ × ℂ | dist z.2 z.1 ≤ 2*r}
  have hm : MeasurableSet S :=
    measurableSet_le (measurable_snd.dist measurable_fst) measurable_const
  have he : kernelFn α r = S.indicator (fun z => (edist z.1 0)^(-α)) := by
    funext z
    by_cases hz : z.2 ∈ closedBall z.1 (2*r)
    · unfold kernelFn
      rw [indicator_of_mem hz, indicator_of_mem (show z ∈ S from mem_closedBall.mp hz)]
    · have hn : z ∉ S := fun h => hz (mem_closedBall.mpr h)
      unfold kernelFn
      rw [indicator_of_notMem hz, indicator_of_notMem hn]
  rw [he]
  exact ((measurable_fst.edist measurable_const).pow_const (-α)).indicator hm

private lemma kernel_diff_meas (p q : Stamp) : Measurable (kernelDiff p q) :=
  ((measurable_X_eval p.1).sub (measurable_X_eval q.1)).prodMap
    ((measurable_X_eval p.2).sub (measurable_X_eval q.2))

private lemma kernel_close_meas (r : ℝ) (p : Stamp) :
    MeasurableSet {z : Block | closeAt r z p} := by
  have hx : Measurable fun z : Block => loc z p :=
    (measurable_X_eval p.1).comp (measurable_fst.comp measurable_fst)
  have hy : Measurable fun z : Block => dst z p :=
    (measurable_X_eval p.2).comp (measurable_snd.comp measurable_fst)
  have hz : Measurable anchor :=
    (((measurable_X_eval 1).comp (measurable_fst.comp measurable_fst)).add
      ((measurable_X_eval 1).comp (measurable_fst.comp measurable_snd))).add
        ((measurable_X_eval 1).comp (measurable_snd.comp measurable_snd))
  exact measurableSet_le (hx.dist (hz.add hy)) measurable_const

private lemma kernel_charge_meas (α r : ℝ) (p q : Stamp) :
    Measurable (pairCharge α r p q) := by
  have hx (u : Stamp) : Measurable fun z : Block => loc z u :=
    (measurable_X_eval u.1).comp (measurable_fst.comp measurable_fst)
  exact (((hx p).edist (hx q)).pow_const (-α)).indicator
    ((kernel_close_meas r p).inter (kernel_close_meas r q))

private lemma kernel_end_law {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P) :
    (P.prod P).map (fun f : Ω => X f 1) = gauss2D 1 := by
  have h := dp_increment_law hB (show (0:ℝ) ≤ 1 by norm_num) (le_refl (0:ℝ))
  rw [Measure.map_congr (show (fun f : Ω => X f 1 - X f 0) =ᵐ[P.prod P]
      (fun f : Ω => X f 1) from by
        filter_upwards [ae_X_zero hB.toIsPreBrownianReal] with f hf
        exact sub_eq_self.mpr hf)] at h
  simpa using h

private lemma kernel_gap {r : ℝ} {x y x' y' o : ℂ}
    (h : dist x (o+y) ≤ r) (h' : dist x' (o+y') ≤ r) :
    y-y' ∈ closedBall (x-x') (2*r) := by
  rw [mem_closedBall, dist_comm, dist_eq_norm]
  rw [dist_eq_norm] at h h'
  have he : (x-x')-(y-y') = (x-(o+y))-(x'-(o+y')) := by abel
  rw [he]
  exact (norm_sub_le _ _).trans (by linarith only [h, h'])

private lemma kernel_disk {r : ℝ} {x y u v : ℂ}
    (h : dist x (u+v+y) ≤ r) : v ∈ closedBall (x-y-u) r := by
  rw [mem_closedBall, dist_comm, dist_eq_norm]
  rw [dist_eq_norm] at h
  rwa [show x-y-u-v = x-(u+v+y) by abel]

private lemma kernel_section {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (α : ℝ) {r : ℝ} (hr : 0 < r) (p q : Stamp) (w : Ω × Ω) (f : Ω) :
    (∫⁻ g, pairCharge α r p q (w, f, g) ∂P.prod P) ≤
      kernelFn α r (kernelDiff p q w) * ENNReal.ofReal (r^2) := by
  let b := closedBall (X w.1 p.1 - X w.2 p.2 - (X w.1 1 + X f 1)) r
  let R := (fun g : Ω => X g 1) ⁻¹' b
  let C := kernelFn α r (kernelDiff p q w)
  have hb : MeasurableSet b := measurableSet_closedBall
  have hm : MeasurableSet R := (measurable_X_eval 1) hb
  have ht : (P.prod P) R ≤ ENNReal.ofReal (r^2) := by
    unfold R
    rw [← Measure.map_apply (measurable_X_eval 1) hb, kernel_end_law hB]
    exact dp_gauss_upper _ hr
  calc
    _ ≤ ∫⁻ g : Ω, R.indicator (fun _ => C) g ∂P.prod P := by
      apply lintegral_mono
      intro g
      change pairCharge α r p q (w, f, g) ≤ R.indicator (fun _ => C) g
      by_cases h : (w,f,g) ∈ {z : Block | closeAt r z p ∧ closeAt r z q}
      · have hg : g ∈ R := kernel_disk h.1
        have hd : (kernelDiff p q w).2 ∈ closedBall (kernelDiff p q w).1 (2*r) :=
          kernel_gap h.1 h.2
        unfold pairCharge
        rw [indicator_of_mem h, indicator_of_mem hg]
        unfold C kernelFn
        rw [indicator_of_mem hd]
        change (edist (X w.1 p.1) (X w.1 q.1)) ^ (-α) ≤
          (edist (X w.1 p.1 - X w.1 q.1) 0) ^ (-α)
        rw [edist_dist, edist_dist, dist_zero_right, dist_eq_norm]
      · unfold pairCharge
        rw [indicator_of_notMem h]
        exact bot_le
    _ = C * (P.prod P) R := lintegral_indicator_const hm C
    _ ≤ _ := mul_le_mul_right ht C

private lemma kernel_first {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (α : ℝ) {r : ℝ} (hr : 0 < r) (p q : Stamp) :
    let μ := P.prod P
    (∫⁻ z, pairCharge α r p q z ∂four μ) ≤
      (∫⁻ w, kernelFn α r (kernelDiff p q w) ∂μ.prod μ) * ENNReal.ofReal (r^2) := by
  intro μ
  have hmeas := kernel_charge_meas α r p q
  have hk : Measurable fun w => kernelFn α r (kernelDiff p q w) :=
    (kernel_fn_meas α r).comp (kernel_diff_meas p q)
  unfold four
  rw [lintegral_prod _ hmeas.aemeasurable, ← lintegral_mul_const _ hk]
  apply lintegral_mono
  intro w
  change (∫⁻ u : Ω × Ω, pairCharge α r p q (w,u) ∂μ.prod μ) ≤
    kernelFn α r (kernelDiff p q w) * ENNReal.ofReal (r^2)
  have hs : Measurable fun u : Ω × Ω => pairCharge α r p q (w,u) :=
    hmeas.comp measurable_prodMk_left
  rw [lintegral_prod _ hs.aemeasurable]
  calc
    _ ≤ ∫⁻ _ : Ω, kernelFn α r (kernelDiff p q w) * ENNReal.ofReal (r^2) ∂μ :=
      lintegral_mono fun f => kernel_section hB α hr p q w f
    _ = _ := by rw [lintegral_const, measure_univ, mul_one]

private lemma kernel_push {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (α r : ℝ) {p q : Stamp}
    (hp : 0 ≤ p.1 ∧ 0 ≤ p.2) (hq : 0 ≤ q.1 ∧ 0 ≤ q.2) :
    let μ := P.prod P
    (∫⁻ w, kernelFn α r (kernelDiff p q w) ∂μ.prod μ) =
      ∫⁻ a : ℂ, ∫⁻ b : ℂ, Set.indicator (closedBall a (2*r))
        (fun _ => (edist a 0)^(-α)) b ∂gauss2D (dist p.2 q.2).toNNReal
        ∂gauss2D (dist p.1 q.1).toNNReal := by
  intro μ
  have hf := (measurable_X_eval p.1).sub (measurable_X_eval q.1)
  have hg := (measurable_X_eval p.2).sub (measurable_X_eval q.2)
  have hm : (μ.prod μ).map (kernelDiff p q) =
      (gauss2D (dist p.1 q.1).toNNReal).prod (gauss2D (dist p.2 q.2).toNNReal) := by
    rw [← dp_increment_law hB hp.1 hq.1, ← dp_increment_law hB hp.2 hq.2]
    exact (Measure.map_prod_map μ μ hf hg).symm
  rw [← lintegral_map (kernel_fn_meas α r) (kernel_diff_meas p q), hm,
    lintegral_prod _ (kernel_fn_meas α r).aemeasurable]
  rfl

private lemma kernel_stamp_nonneg : ∀ᵐ p ∂pairLaw, 0 ≤ p.1 ∧ 0 ≤ p.2 := by
  have h : ∀ᵐ s ∂unitLaw, 0 ≤ s :=
    (ae_restrict_mem measurableSet_Icc).mono fun _ hu => hu.1
  exact (Measure.quasiMeasurePreserving_fst.ae h).and
    (Measure.quasiMeasurePreserving_snd.ae h)

private lemma kernel_stamp_dist (p : Stamp) :
    ∀ᵐ q ∂pairLaw, 0 < (dist p.1 q.1).toNNReal ∧ 0 < (dist p.2 q.2).toNNReal := by
  have h (x : ℝ) : ∀ᵐ y ∂unitLaw, 0 < (dist x y).toNNReal := by
    apply ae_restrict_of_ae
    filter_upwards [(volume : Measure ℝ).ae_ne x] with y hy
    exact Real.toNNReal_pos.mpr (dist_pos.mpr hy.symm)
  exact (Measure.quasiMeasurePreserving_fst.ae (h p.1)).and
    (Measure.quasiMeasurePreserving_snd.ae (h p.2))

theorem dp_pair_bound {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P) {α : ℝ} (hα : 0 ≤ α) (hα' : α < 2) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ r : ℝ, 0 < r →
      ∀ᵐ p ∂pairLaw, ∀ᵐ q ∂pairLaw,
       (∫⁻ z, pairCharge α r p q z ∂four (P.prod P)) ≤
         C * ENNReal.ofReal (r^2)^2 * timeCost α p q := by
  obtain ⟨C, hC, hmax⟩ := dp_gaussian hα hα'
  refine ⟨C, hC, ?_⟩
  intro r hr
  filter_upwards [kernel_stamp_nonneg] with p hp
  filter_upwards [kernel_stamp_nonneg, kernel_stamp_dist p] with q hq hd
  have h := kernel_first hB α hr p q
  dsimp only at h
  rw [kernel_push hB α r hp hq] at h
  have hb := h.trans (mul_le_mul_left (hmax _ _ hd.1 hd.2 r hr) (ENNReal.ofReal (r^2)))
  have he (s t : ℝ) : ((dist s t).toNNReal : ℝ≥0∞) = edist s t := by
    rw [ENNReal.coe_nnreal_eq, Real.coe_toNNReal _ dist_nonneg, edist_dist]
  rw [he, he] at hb
  refine hb.trans (le_of_eq ?_)
  unfold timeCost
  rw [sq (ENNReal.ofReal (r^2))]
  ac_rfl


end Conjectures.BrownianBuriedPoints.DoubleAux

noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal

namespace Conjectures.BrownianBuriedPoints.DoubleAux

open ExcursionsBrownianBase FrozenTargets FiniteContactAux AvoidanceRotationalTube

private lemma en_pair_finite : IsFiniteMeasure pairLaw := by
  have : IsFiniteMeasure unitLaw := isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  unfold pairLaw
  infer_instance

private lemma en_weight (n : ℕ) :
    weight n ≠ ∞ ∧ weight n ^ 2 * ENNReal.ofReal (eps n ^ 2)^2 = 1 := by
  have hp : 0 < eps n := by unfold eps; positivity
  have h0 := (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hp)).ne'
  unfold weight
  refine ⟨ENNReal.ofReal_ne_top, ?_⟩
  rw [← mul_pow, ENNReal.ofReal_inv_of_pos (sq_pos_of_pos hp),
    ENNReal.inv_mul_cancel h0 ENNReal.ofReal_ne_top, one_pow]

set_option maxHeartbeats 1200000 in
private lemma en_charge_meas {α r : ℝ} {U : Type} [MeasurableSpace U]
    {v w : U → Stamp} {Z : U → Block} (hv : Measurable v) (hw : Measurable w)
    (hz : Measurable Z) : Measurable (fun u => pairCharge α r (v u) (w u) (Z u)) := by
  have he : Measurable (fun u => anchor (Z u)) :=
    (((measurable_X_eval 1).comp hz.fst.fst).add
      ((measurable_X_eval 1).comp hz.snd.fst)).add
      ((measurable_X_eval 1).comp hz.snd.snd)
  have hm (q : U → Stamp) (hq : Measurable q) :
      Measurable (fun u => loc (Z u) (q u)) ∧
      MeasurableSet {u | closeAt r (Z u) (q u)} := by
    have hL : Measurable (fun u => loc (Z u) (q u)) :=
      measurable_X_uncurry.comp (hz.fst.fst.prodMk hq.fst)
    have hR : Measurable (fun u => dst (Z u) (q u)) :=
      measurable_X_uncurry.comp (hz.fst.snd.prodMk hq.snd)
    exact ⟨hL, measurableSet_le (hL.dist (he.add hR)) measurable_const⟩
  obtain ⟨hv₁,hv₂⟩ := hm _ hv
  obtain ⟨hw₁,hw₂⟩ := hm _ hw
  have hh := ((hv₁.edist hw₁).pow_const (-α)).indicator (hv₂.inter hw₂)
  convert hh using 1
  funext u
  unfold pairCharge
  by_cases h : closeAt r (Z u) (v u) ∧ closeAt r (Z u) (w u)
  · rw [Set.indicator_of_mem (show Z u ∈ {z | closeAt r z (v u) ∧ closeAt r z (w u)} from h),
      Set.indicator_of_mem (show u ∈ {i | closeAt r (Z i) (v i)} ∩
        {i | closeAt r (Z i) (w i)} from h)]
  · rw [Set.indicator_of_notMem (show Z u ∉ {z | closeAt r z (v u) ∧ closeAt r z (w u)} from h),
      Set.indicator_of_notMem (show u ∉ {i | closeAt r (Z i) (v i)} ∩
        {i | closeAt r (Z i) (w i)} from h)]

private lemma en_dominate {K : Set (Ω × ℝ)} (hk : IsCompact K)
    (η α : ℝ) (n : ℕ) (z : Block) :
    expense K η α n z ≤ weight n ^ 2 *
      ∫⁻ p, ∫⁻ q, pairCharge α (eps n) p q z ∂pairLaw ∂pairLaw := by
  have hc : MeasurableSet (choices K η n z) :=
    measurable_prodMk_left (x := z) (dp_choices_meas hk η n)
  let m₀ := pairLaw.restrict (choices K η n z)
  have hbase : (∫⁻ p, ∫⁻ q, (edist (loc z p) (loc z q)) ^ (-α) ∂m₀ ∂m₀) ≤
      ∫⁻ p, ∫⁻ q, pairCharge α (eps n) p q z ∂pairLaw ∂pairLaw := by
    have hres : m₀ ≤ pairLaw := Measure.restrict_le_self
    refine le_trans ?_ (lintegral_mono' hres (f := fun p =>
      ∫⁻ q, pairCharge α (eps n) p q z ∂pairLaw) le_rfl)
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem hc] with p hp
    refine le_trans ?_ (lintegral_mono' hres (f := fun q =>
      pairCharge α (eps n) p q z) le_rfl)
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem hc] with q hq
    exact (Set.indicator_of_mem (s := {x : Block |
      closeAt (eps n) x p ∧ closeAt (eps n) x q}) (a := z)
      ⟨hp.2,hq.2⟩ (fun x => (edist (loc x p) (loc x q)) ^ (-α))).ge
  unfold expense energy sample
  simp only [lintegral_smul_measure, smul_eq_mul]
  rw [lintegral_const_mul' _ _ (en_weight n).1, ← mul_assoc, ← sq]
  exact mul_le_mul_right hbase _

private lemma en_rotate {α r : ℝ} {μ : Measure Block} [IsFiniteMeasure μ] :
    (∫⁻ z, ∫⁻ p, ∫⁻ q, pairCharge α r p q z ∂pairLaw ∂pairLaw ∂μ) =
      ∫⁻ p, ∫⁻ q, ∫⁻ z, pairCharge α r p q z ∂μ ∂pairLaw ∂pairLaw := by
  have : IsFiniteMeasure pairLaw := en_pair_finite
  have hm : Measurable (fun u : (Block × Stamp) × Stamp =>
      pairCharge α r u.1.2 u.2 u.1.1) :=
    en_charge_meas measurable_fst.snd measurable_snd measurable_fst.fst
  rw [lintegral_lintegral_swap (Measurable.lintegral_prod_right' hm).aemeasurable]
  refine lintegral_congr fun p => ?_
  exact lintegral_lintegral_swap (en_charge_meas
    (U := Block × Stamp) (measurable_const (a := p)) measurable_snd measurable_fst).aemeasurable

theorem dp_energy {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P) (S : Stock (P.prod P)) (η : ℝ) {α : ℝ} (hα : 0 ≤ α) (hα' : α < 2) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ n : ℕ,
      (∫⁻ z, expense S.K η α n z ∂four (P.prod P)) ≤ C := by
  obtain ⟨C, hC, hpair⟩ := dp_pair_bound hB hα hα'
  let D := ∫⁻ p, ∫⁻ q, timeCost α p q ∂pairLaw ∂pairLaw
  refine ⟨C*D, ENNReal.mul_ne_top hC (dp_time_integral hα hα'), ?_⟩
  intro n
  have : IsFiniteMeasure (four (P.prod P)) := by unfold four; infer_instance
  have he : 0 < eps n := by unfold eps; positivity
  let A := ENNReal.ofReal (eps n ^ 2)^2
  have ha : C*A ≠ ∞ := ENNReal.mul_ne_top hC (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  have hbound :
      (∫⁻ p, ∫⁻ q, ∫⁻ z, pairCharge α (eps n) p q z ∂four (P.prod P) ∂pairLaw ∂pairLaw) ≤
      C * A * D := by
    refine le_trans (b := ∫⁻ p, ∫⁻ q, C * A * timeCost α p q ∂pairLaw ∂pairLaw) ?_ ?_
    · refine lintegral_mono_ae ?_
      filter_upwards [hpair (eps n) he] with p hp using lintegral_mono_ae hp
    · simp only [lintegral_const_mul' (C*A) _ ha, D, le_refl]
  calc
    _ ≤ ∫⁻ z, weight n ^ 2 *
        (∫⁻ p, ∫⁻ q, pairCharge α (eps n) p q z ∂pairLaw ∂pairLaw) ∂four (P.prod P) :=
      lintegral_mono fun z => en_dominate S.compact η α n z
    _ ≤ weight n ^ 2 * (C * A * D) := by
      rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top (en_weight n).1), en_rotate]
      exact mul_le_mul_right hbound _
    _ = C * D := by
      rw [show weight n ^ 2 * (C*A*D) = (weight n ^ 2 * A) * (C*D) by ac_rfl,
        show weight n ^ 2 * A = 1 from (en_weight n).2, one_mul]

theorem dp_mass_sq {K : Set (Ω × ℝ)} {η : ℝ} {n : ℕ} {z : Block} :
    mass K η n z ^ 2 = expense K η 0 n z := by
  simp only [expense, energy, mass, neg_zero, ENNReal.rpow_zero,
    lintegral_const, one_mul, sq]


end Conjectures.BrownianBuriedPoints.DoubleAux

noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal

namespace Conjectures.BrownianBuriedPoints.DoubleAux

open ExcursionsBrownianBase FrozenTargets FiniteContactAux AvoidanceRotationalTube

private lemma budget_truncate {μ : Measure Block} [IsProbabilityMeasure μ]
    {M : Block → ℝ≥0∞} (hm : Measurable M)
    {a b : ℝ≥0∞} (ha : a ≠ ∞) (hb : 0 < b) (hb' : b ≠ ∞)
    (hfirst : a ≤ ∫⁻ z, M z ∂μ)
    (hsecond : (∫⁻ z, M z ^ 2 ∂μ) ≤ b * (a/2/2)) :
    (a/2)/b ≤ μ {z | a/2/2 ≤ M z ∧ M z ≤ b} := by
  let t := a/2/2
  let G := {z | t ≤ M z ∧ M z ≤ b}
  let F (z : Block) := G.indicator (fun _ => b) z
  have hpoint (z) : M z ≤ t + (b⁻¹ * M z ^ 2 + F z) := by
    rcases le_total (M z) t with hz | hz
    · exact hz.trans (self_le_add_right _ _)
    rcases le_total (M z) b with hz' | hz'
    · have he : F z = b := indicator_of_mem (show z ∈ G from ⟨hz,hz'⟩) _
      rw [he]
      exact hz'.trans ((self_le_add_left _ _).trans (self_le_add_left _ _))
    · have h : M z ≤ b⁻¹ * M z ^ 2 := by
        calc
          M z = b⁻¹ * (b * M z) := (ENNReal.inv_mul_cancel_left hb.ne' hb').symm
          _ ≤ b⁻¹ * M z ^ 2 := by rw [pow_two]; gcongr
      exact h.trans ((self_le_add_right _ _).trans (self_le_add_left _ _))
  have hsec : b⁻¹ * (∫⁻ z, M z ^ 2 ∂μ) ≤ t :=
    (ENNReal.inv_mul_le_iff hb.ne' hb').mpr hsecond
  have hm2 : Measurable (fun z => b⁻¹ * M z ^ 2) :=
    measurable_const.mul (hm.pow_const 2)
  have hin : a ≤ a/2 + b * μ G := by
    calc
      a ≤ ∫⁻ z, t + (b⁻¹ * M z ^ 2 + F z) ∂μ := hfirst.trans (lintegral_mono hpoint)
      _ = t + (b⁻¹ * (∫⁻ z, M z ^ 2 ∂μ) + ∫⁻ z, F z ∂μ) := by
        rw [lintegral_add_left measurable_const,
          lintegral_add_left hm2,
          lintegral_const_mul _ (hm.pow_const 2), lintegral_const, measure_univ, mul_one]
      _ ≤ t + (t + b * μ G) := add_le_add le_rfl (add_le_add hsec (lintegral_indicator_const_le G b))
      _ = a/2 + b * μ G := by
        rw [← add_assoc, show t+t = a/2 from ENNReal.add_halves _]
  apply (ENNReal.div_le_iff' hb.ne' hb').mpr
  apply (ENNReal.add_le_add_iff_left (ENNReal.div_ne_top ha (two_ne_zero : (2:ℝ≥0∞) ≠ 0))).mp
  rw [ENNReal.add_halves]
  exact hin

private lemma budget_overrun {μ : Measure Block} (V : ℕ → Block → ℝ≥0∞)
    (hm : ∀ j, Measurable (V j)) (w : ℕ → ℝ≥0∞)
    (hw : ∀ j, (∫⁻ z, V j z ∂μ) ≤ w j)
    (δ : ℕ → ℝ≥0) (hd : ∀ j, 0 < δ j) :
    μ (⋃ j, {z | (δ j : ℝ≥0∞)⁻¹ ≤ V j z}) ≤ ∑' j, w j * δ j := by
  refine (measure_iUnion_le _).trans (tsum_le_tsum fun j => ?_)
  have hp : (δ j : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr (hd j).ne'
  refine (meas_ge_le_lintegral_div (hm j).aemeasurable
    (ENNReal.inv_ne_zero.mpr ENNReal.coe_ne_top) (ENNReal.inv_ne_top.mpr hp)).trans ?_
  rw [div_eq_mul_inv, inv_inv]
  gcongr
  exact hw j

private lemma budget_frequent {μ : Measure Block} [IsProbabilityMeasure μ]
    (E : ℕ → Set Block) (hm : ∀ n, MeasurableSet (E n)) {p : ℝ≥0∞}
    (hp : ∀ᶠ n in atTop, p ≤ μ (E n)) :
    p ≤ μ {z | ∃ᶠ n in atTop, z ∈ E n} := by
  let U (N : ℕ) := ⋃ n ≥ N, E n
  have hb (N) : MeasurableSet (U N) :=
    MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => hm i
  have hanti : Antitone U := by
    intro i j hij
    exact iUnion₂_mono' fun n hn => ⟨n, hij.trans hn, Subset.rfl⟩
  have hu (N) : p ≤ μ (U N) := by
    obtain ⟨n,hn,hne⟩ := ((eventually_ge_atTop N).and hp).exists
    exact hne.trans (measure_mono (subset_iUnion₂ (s := fun i (_ : N ≤ i) => E i) n hn))
  have hsub : (⋂ N, U N) ⊆ {z | ∃ᶠ n in atTop, z ∈ E n} := by
    intro z hz
    apply frequently_atTop.mpr
    intro N
    obtain ⟨n,hn,he⟩ := mem_iUnion₂.mp (mem_iInter.mp hz N)
    exact ⟨n,hn,he⟩
  refine le_trans ?_ (measure_mono hsub)
  rw [hanti.measure_iInter (fun N => (hb N).nullMeasurableSet) ⟨0, measure_ne_top _ _⟩]
  exact le_iInf hu

theorem dp_positive {μ : Measure Block} [IsProbabilityMeasure μ]
    {K : Set (Ω × ℝ)} (hk : IsCompact K) {η : ℝ} {a : ℝ≥0∞}
    (ha : 0 < a) (ha' : a ≠ ∞)
    (hl : ∀ᶠ n : ℕ in atTop, a ≤ ∫⁻ z, mass K η n z ∂μ)
    (hs : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ n : ℕ, (∫⁻ z, mass K η n z ^ 2 ∂μ) ≤ C)
    (he : ∀ j : ℕ, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ n : ℕ, (∫⁻ z, expense K η (power j) n z ∂μ) ≤ C) :
    ∃ c : Prices, 0 < μ {z | wins K η c z} := by
  obtain ⟨C, hC, hsq⟩ := hs
  choose w hw using he
  let t := a/2/2
  have ht : 0 < t := ENNReal.half_pos (ENNReal.half_pos ha.ne').ne'
  have ht' : t ≠ ∞ := ENNReal.div_ne_top (ENNReal.div_ne_top ha' two_ne_zero) two_ne_zero
  let b := t + C/t
  have htb : t ≤ b := self_le_add_right _ _
  have hb := ht.trans_le htb
  have hb' : b ≠ ∞ := ENNReal.add_ne_top.mpr ⟨ht', ENNReal.div_ne_top hC ht.ne'⟩
  have hCb : C ≤ b * t :=
    (ENNReal.div_le_iff ht.ne' ht').mp (self_le_add_left _ _)
  let p := (a/2)/b
  have hp : 0 < p := ENNReal.div_pos (ENNReal.half_pos ha.ne').ne' hb'
  have hp' : p ≠ ∞ := ENNReal.div_ne_top (ENNReal.div_ne_top ha' two_ne_zero) hb.ne'
  obtain ⟨δ, hd, htotal⟩ := ENNReal.exists_pos_tsum_mul_lt_of_countable
    (ENNReal.half_pos hp.ne').ne' w (fun j => (hw j).1)
  let c : Prices := ⟨t, b, fun j => (δ j : ℝ≥0∞)⁻¹, ht, hb', htb,
    fun j => ENNReal.inv_ne_top.mpr (ENNReal.coe_ne_zero.mpr (hd j).ne')⟩
  let A (n : ℕ) := {z | t ≤ mass K η n z ∧ mass K η n z ≤ b}
  let D (n : ℕ) := ⋃ j, {z | c.cost j ≤ expense K η (power j) n z}
  let E (n : ℕ) := A n \ D n
  have hme (n) : MeasurableSet (E n) := by
    have hm := dp_mass_meas hk η n
    have hma : MeasurableSet (A n) :=
      (measurableSet_le measurable_const hm).inter (measurableSet_le hm measurable_const)
    exact hma.diff (MeasurableSet.iUnion fun j =>
      measurableSet_le measurable_const (dp_expense_meas hk η (power j) n))
  have hgood : ∀ᶠ n in atTop, p/2 ≤ μ (E n) := by
    filter_upwards [hl] with n hn
    have hwins : p ≤ μ (A n) :=
      budget_truncate (dp_mass_meas hk η n) ha' hb hb' hn ((hsq n).trans hCb)
    have hloss : μ (D n) ≤ p/2 :=
      (budget_overrun (fun j => expense K η (power j) n)
        (fun j => dp_expense_meas hk η (power j) n) w (fun j => (hw j).2 n) δ hd).trans htotal.le
    calc
      p/2 = p - p/2 := (ENNReal.sub_half hp').symm
      _ ≤ μ (A n) - μ (D n) := tsub_le_tsub hwins hloss
      _ ≤ μ (E n) := le_measure_sdiff
  refine ⟨c, (ENNReal.half_pos hp.ne').trans_le ((budget_frequent E hme hgood).trans ?_)⟩
  apply measure_mono
  intro z hz
  apply Filter.Frequently.mono hz
  intro n hn
  exact ⟨hn.1.1, hn.1.2, fun j => le_of_not_ge fun hj => hn.2 (mem_iUnion.mpr ⟨j,hj⟩)⟩


end Conjectures.BrownianBuriedPoints.DoubleAux
