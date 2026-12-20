import Conjectures.BrownianBuriedPoints.DoublePoints.Common

noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal

namespace Conjectures.BrownianBuriedPoints.DoubleAux

open ExcursionsBrownianBase FrozenTargets FiniteContactAux AvoidanceRotationalTube

private theorem borel_Law : SFinite pairLaw := by
  have : IsFiniteMeasure unitLaw := by
    constructor
    rw [unitLaw, Measure.restrict_apply_univ]
    exact (show IsCompact I_unit from isCompact_Icc).measure_lt_top
  unfold pairLaw
  infer_instance

private theorem borel_loc : Continuous (fun w : Block × Stamp => loc w.1 w.2) :=
  continuous_X_uncurry.comp ((continuous_fst.fst.fst).prodMk continuous_snd.fst)

private theorem borel_dst : Continuous (fun w : Block × Stamp => dst w.1 w.2) :=
  continuous_X_uncurry.comp ((continuous_fst.fst.snd).prodMk continuous_snd.snd)

private theorem borel_eval {Z : Type} [TopologicalSpace Z] {g : Z → Ω}
    (hg : Continuous g) (t : ℝ) : Continuous (fun z => X (g z) t) :=
  continuous_X_uncurry.comp (hg.prodMk continuous_const)

private theorem borel_anchor : Continuous anchor :=
  ((borel_eval continuous_fst.fst 1).add (borel_eval continuous_snd.fst 1)).add
    (borel_eval continuous_snd.snd 1)

private theorem borel_tip : Continuous tip :=
  borel_anchor.add (borel_eval continuous_fst.snd 1)

private theorem borel_good {K : Set (Ω × ℝ)} (hk : IsCompact K) (η : ℝ) :
    MeasurableSet {w : Block × Stamp | goodMark K η w.1 w.2} := by
  unfold goodMark allowed
  rw [ofPred_and, ofPred_and, ofPred_and]
  refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_))
  · exact (((measurable_stopMap2 1).comp measurable_fst.fst.fst).prodMk
      measurable_snd.fst) hk.isClosed.measurableSet
  · exact (((measurable_stopMap2 1).comp measurable_fst.fst.snd).prodMk
      measurable_snd.snd) hk.isClosed.measurableSet
  · apply IsClosed.measurableSet
    simp only [ofPred_forall]
    refine isClosed_iInter fun u => isClosed_iInter fun _ => isClosed_le continuous_const ?_
    exact (borel_loc.sub (borel_eval continuous_fst.fst.fst 1)).dist
      (borel_eval continuous_fst.snd.fst u)
  · apply IsClosed.measurableSet
    simp only [ofPred_forall]
    refine isClosed_iInter fun u => isClosed_iInter fun _ => isClosed_le continuous_const ?_
    exact (borel_dst.add ((borel_eval continuous_fst.snd.snd 1).sub
      (borel_eval continuous_fst.snd.snd u))).norm

theorem dp_choices_meas {K : Set (Ω × ℝ)} (hk : IsCompact K) (η : ℝ) (n : ℕ) :
    MeasurableSet {w : Block × Stamp | w.2 ∈ choices K η n w.1} := by
  change MeasurableSet {w : Block × Stamp | goodMark K η w.1 w.2 ∧ closeAt (eps n) w.1 w.2}
  rw [ofPred_and]
  exact (borel_good hk η).inter (isClosed_le
    (borel_loc.dist ((borel_anchor.comp continuous_fst).add borel_dst)) continuous_const).measurableSet

theorem dp_mass_meas {K : Set (Ω × ℝ)} (hk : IsCompact K) (η : ℝ) (n : ℕ) :
    Measurable (mass K η n) := by
  have : SFinite pairLaw := borel_Law
  unfold mass sample
  simp only [smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
  exact (measurable_measure_prodMk_left (ν := pairLaw) (dp_choices_meas hk η n)).const_mul _

private theorem borel_integral {Z : Type} [MeasurableSpace Z] {K : Set (Ω × ℝ)}
    (hk : IsCompact K) (η : ℝ) (n : ℕ) {z : Z → Block} (hz : Measurable z)
    (g : Z → Stamp → ℝ≥0∞) (hg : Measurable (Function.uncurry g)) :
    Measurable (fun a => ∫⁻ p, g a p ∂sample K η n (z a)) := by
  have : SFinite pairLaw := borel_Law
  let E := {w : Z × Stamp | w.2 ∈ choices K η n (z w.1)}
  have he : MeasurableSet E := ((hz.comp measurable_fst).prodMk measurable_snd)
    (dp_choices_meas hk η n)
  have hm := (hg.indicator he).lintegral_prod_right' (ν := pairLaw)
  have hfn (a : Z) : (∫⁻ p, g a p ∂sample K η n (z a)) =
      weight n * ∫⁻ p, E.indicator (Function.uncurry g) (a,p) ∂pairLaw := by
    rw [sample, lintegral_smul_measure, smul_eq_mul]
    have he' : MeasurableSet (choices K η n (z a)) := measurable_prodMk_left he
    rw [← lintegral_indicator he']
    rfl
  simp_rw [hfn]
  exact hm.const_mul _

theorem dp_expense_meas {K : Set (Ω × ℝ)} (hk : IsCompact K) (η α : ℝ) (n : ℕ) :
    Measurable (expense K η α n) := by
  unfold expense energy
  refine borel_integral hk η n measurable_id
    (fun z p => ∫⁻ q, (edist (loc z p) (loc z q)) ^ (-α) ∂sample K η n z) ?_
  refine borel_integral hk η n measurable_fst
    (fun w q => (edist (loc w.1 w.2) (loc w.1 q)) ^ (-α)) ?_
  exact ((borel_loc.measurable.comp measurable_fst).edist
    (borel_loc.measurable.comp (measurable_fst.fst.prodMk measurable_snd))).pow_const _

private theorem borel_earns {K : Set (Ω × ℝ)} (hk : IsCompact K)
    (η : ℝ) (c : Prices) (n : ℕ) : MeasurableSet {z | earns K η c n z} := by
  unfold earns
  rw [ofPred_and, ofPred_and, ofPred_forall]
  have hm := dp_mass_meas hk η n
  exact (measurableSet_le measurable_const hm).inter
    ((measurableSet_le hm measurable_const).inter
      (MeasurableSet.iInter fun j =>
        measurableSet_le (dp_expense_meas hk η (power j) n) measurable_const))

private theorem borel_frequently {Z : Type} [MeasurableSpace Z] (E : ℕ → Z → Prop)
    (he : ∀ n, MeasurableSet {z | E n z}) :
    MeasurableSet {z | ∃ᶠ n : ℕ in atTop, E n z} := by
  simp only [frequently_atTop, ofPred_forall, ofPred_exists, ofPred_and]
  exact MeasurableSet.iInter fun _ =>
    MeasurableSet.iUnion fun n => (MeasurableSet.const _).inter (he n)

theorem dp_wins_meas {K : Set (Ω × ℝ)} (hk : IsCompact K) (η : ℝ) (c : Prices) :
    MeasurableSet {z | wins K η c z} := by
  exact borel_frequently (earns K η c) (borel_earns hk η c)

private theorem borel_away (D ε : ℝ) :
    MeasurableSet {w : (Block × Ω × Ω) × Stamp |
      w.2 ∈ away (extras w.1.1 D w.1.2) ε w.1.1} := by
  have : SecondCountableTopology (Ω × Ω) := inferInstance
  have : OpensMeasurableSpace (Ω × Ω) := inferInstance
  have : SecondCountableTopology Block := inferInstance
  have : OpensMeasurableSpace Block := inferInstance
  have : OpensMeasurableSpace (Block × Ω × Ω) := inferInstance
  apply IsClosed.measurableSet
  change IsClosed {w : (Block × Ω × Ω) × Stamp |
    ∀ y ∈ extras w.1.1 D w.1.2, ε ≤ dist (loc w.1.1 w.2) y}
  simp only [extras, T, forall_mem_union, forall_mem_image,
    ofPred_and, ofPred_forall]
  have hl : Continuous (fun w : (Block × Ω × Ω) × Stamp => loc w.1.1 w.2) :=
    borel_loc.comp (continuous_fst.fst.prodMk continuous_snd)
  apply IsClosed.inter
  · refine isClosed_iInter fun t => isClosed_iInter fun _ => isClosed_le continuous_const ?_
    exact hl.dist (borel_eval continuous_fst.snd.fst t).neg
  · refine isClosed_iInter fun t => isClosed_iInter fun _ => isClosed_le continuous_const ?_
    exact hl.dist ((borel_tip.comp continuous_fst.fst).add
      (borel_eval continuous_fst.snd.snd t))

private theorem borel_remainder {K : Set (Ω × ℝ)} (hk : IsCompact K)
    (η D ε : ℝ) (n : ℕ) : Measurable (fun w : Block × Ω × Ω =>
      sample K η n w.1 (away (extras w.1 D w.2) ε w.1)) := by
  have : SFinite pairLaw := borel_Law
  have ha := borel_away D ε
  have hc := (dp_choices_meas hk η n).preimage (show Measurable
      (fun w : (Block × Ω × Ω) × Stamp => (w.1.1,w.2)) from
        measurable_fst.fst.prodMk measurable_snd)
  have hm := measurable_measure_prodMk_left (ν := pairLaw) (ha.inter hc)
  have hs (w : Block × Ω × Ω) : MeasurableSet (away (extras w.1 D w.2) ε w.1) :=
    measurable_prodMk_left ha
  simp only [sample, smul_apply, smul_eq_mul, Measure.restrict_apply (hs _)]
  exact hm.const_mul _

theorem dp_survives_meas {K : Set (Ω × ℝ)} (hk : IsCompact K) (η D : ℝ) (c : Prices) :
    MeasurableSet {w : Block × Ω × Ω | survives K η c w.1 (extras w.1 D w.2)} := by
  unfold survives
  rw [ofPred_exists]
  apply MeasurableSet.iUnion
  intro j
  exact borel_frequently _ fun n => (measurable_fst (borel_earns hk η c n)).inter
    (measurableSet_le measurable_const (borel_remainder hk η D (eps j) n))


end Conjectures.BrownianBuriedPoints.DoubleAux

noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal

namespace Conjectures.BrownianBuriedPoints.DoubleAux

open ExcursionsBrownianBase FrozenTargets FiniteContactAux AvoidanceRotationalTube

theorem dp_block_meas : Measurable block :=
  (measurable_id.prodMk (measurable_shiftMap2 3)).prodMk
    ((measurable_shiftMap2 1).prodMk (measurable_shiftMap2 2))

private def readingEq (z w : Block) : Prop :=
  EqOn (X z.1.1) (X w.1.1) I_unit ∧ EqOn (X z.1.2) (X w.1.2) I_unit ∧
  EqOn (X z.2.1) (X w.2.1) I_unit ∧ EqOn (X z.2.2) (X w.2.2) I_unit

private lemma readingStop {f g : Ω} (h : EqOn (X f) (X g) I_unit) :
    stopMap2 1 f = stopMap2 1 g := by
  have he (b : ℝ≥0) (hb : b ≤ 1) : f.1 b = g.1 b ∧ f.2 b = g.2 b := by
    have he' : X f b = X g b := h ⟨b.2, by exact_mod_cast hb⟩
    constructor
    · simpa [X] using congrArg Complex.re he'
    · simpa [X] using congrArg Complex.im he'
  apply Prod.ext
  · exact ContinuousMap.ext fun x => (he (min x 1) (min_le_right _ _)).1
  · exact ContinuousMap.ext fun x => (he (min x 1) (min_le_right _ _)).2

private lemma readingSupport : ∀ᵐ p ∂pairLaw, p.1 ∈ I_unit ∧ p.2 ∈ I_unit := by
  have h : ∀ᵐ t ∂unitLaw, t ∈ I_unit := ae_restrict_mem measurableSet_Icc
  unfold pairLaw
  exact (Measure.quasiMeasurePreserving_fst.ae h).and
    (Measure.quasiMeasurePreserving_snd.ae h)

private lemma readingChoices {z w : Block} (h : readingEq z w)
    (K : Set (Ω × ℝ)) (η : ℝ) (n : ℕ) :
    choices K η n z =ᵐ[pairLaw] choices K η n w := by
  have h1 : (1:ℝ) ∈ I_unit := ⟨zero_le_one, le_rfl⟩
  obtain ⟨hf,hg,hh,hj⟩ := h
  filter_upwards [readingSupport] with p hp
  change goodMark K η z p ∧ closeAt (eps n) z p ↔
    goodMark K η w p ∧ closeAt (eps n) w p
  have hleft : loc z p = loc w p := hf hp.1
  have hright : dst z p = dst w p := hg hp.2
  have hmid : anchor z = anchor w := by
    rw [anchor, anchor, hf h1, hh h1, hj h1]
  simp only [goodMark, allowed, closeAt, readingStop hf, readingStop hg, hleft, hright,
    hmid, hf h1, hj h1]
  have hu : (∀ u ∈ I_unit, η ≤ dist (loc w p - X w.1.1 1) (X z.2.1 u)) ↔
      ∀ u ∈ I_unit, η ≤ dist (loc w p - X w.1.1 1) (X w.2.1 u) := by
    exact forall_congr' fun _ => forall_congr' fun hv => by rw [hh hv]
  have hv : (∀ u ∈ I_unit, η ≤ ‖dst w p + (X w.2.2 1 - X z.2.2 u)‖) ↔
      ∀ u ∈ I_unit, η ≤ ‖dst w p + (X w.2.2 1 - X w.2.2 u)‖ := by
    exact forall_congr' fun _ => forall_congr' fun hw => by rw [hj hw]
  rw [hu,hv]

private lemma readingSample {z w : Block} (h : readingEq z w)
    (K : Set (Ω × ℝ)) (η : ℝ) (n : ℕ) :
    sample K η n z = sample K η n w := by
  unfold sample
  rw [Measure.restrict_congr_set (readingChoices h K η n)]

private lemma readingExpense {z w : Block} (h : readingEq z w)
    (K : Set (Ω × ℝ)) (η α : ℝ) (n : ℕ) :
    expense K η α n z = expense K η α n w := by
  have he : loc z =ᵐ[sample K η n w] loc w := by
    unfold sample
    apply Measure.ae_smul_measure
    apply ae_restrict_of_ae
    filter_upwards [readingSupport] with p hp
    exact h.1 hp.1
  rw [expense, expense, readingSample h, energy, energy]
  apply lintegral_congr_ae
  filter_upwards [he] with p hp
  apply lintegral_congr_ae
  filter_upwards [he] with q hq
  simp only [hp,hq]

private lemma readingWins {z w : Block} (h : readingEq z w) (K : Set (Ω × ℝ))
    (η : ℝ) (c : Prices) : wins K η c z ↔ wins K η c w := by
  refine frequently_congr (Eventually.of_forall fun n => ?_)
  simp only [earns, mass, readingSample h, readingExpense h]

private lemma readingShift {f g : Ω} (he : EqOn (X f) (X g) (Icc (0:ℝ) 4))
    (a : ℝ≥0) (ha : (a:ℝ) ≤ 3) :
    EqOn (X (shiftMap2 a f)) (X (shiftMap2 a g)) I_unit := by
  intro t ht
  have hs : (a:ℝ)+t ∈ Icc (0:ℝ) 4 :=
    ⟨add_nonneg a.2 ht.1, by linarith only [ha, ht.2]⟩
  have hb : (a:ℝ) ∈ Icc (0:ℝ) 4 := ⟨a.2, ha.trans (by norm_num)⟩
  rw [X_shiftMap2 a f ht.1, X_shiftMap2 a g ht.1, he hs, he hb]

theorem dp_wins_congr {f g : Ω} (he : EqOn (X f) (X g) (Icc (0:ℝ) 4))
    (K : Set (Ω × ℝ)) (η : ℝ) (c : Prices) :
    wins K η c (block f) ↔ wins K η c (block g) := by
  apply readingWins
  exact ⟨he.mono (Icc_subset_Icc_right (by norm_num)), readingShift he 3 (by norm_num),
    readingShift he 1 (by norm_num), readingShift he 2 (by norm_num)⟩

private def readingJoin (z : Block) : Ω :=
  paste 2 (paste 1 z.1.1 z.2.1) (paste 1 z.2.2 z.1.2)

private lemma readingLaw {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsPreBrownianReal (fun t (x : F) => x t) P) :
    MeasurePreserving readingJoin (four (P.prod P)) (P.prod P) := by
  let μ := P.prod P
  have h1 := paste_preserving hB 1
  have hs : MeasurePreserving Prod.swap (μ.prod μ) (μ.prod μ) :=
    Measure.measurePreserving_swap
  exact (paste_preserving hB 2).comp
    ((h1.prod (h1.comp hs)).comp (measurePreserving_prod4 μ μ μ μ))

private lemma readingBefore {s : ℝ} (hs : s ≤ 1) (f g : Ω) :
    X (paste 1 f g) s = X f s :=
  X_paste_before (t := 1) (by simpa using hs) f g

private lemma readingAfter {s : ℝ} (hs : 0 ≤ s) (f g : Ω) (hg : X g 0 = 0) :
    X (paste 1 f g) (1+s) = X f 1 + X g s := by
  simpa only [NNReal.coe_one] using X_paste_after (t := 1) hs f g hg

private lemma readingRecover {z : Block}
    (hg : X z.1.2 0 = 0) (hh : X z.2.1 0 = 0) (hj : X z.2.2 0 = 0) :
    readingEq z (block (readingJoin z)) := by
  let A := paste 1 z.1.1 z.2.1
  let B := paste 1 z.2.2 z.1.2
  have hB : X B 0 = 0 := (readingBefore zero_le_one _ _).trans hj
  let J := readingJoin z
  have hL (s : ℝ) (hs : s ≤ 2) : X J s = X A s :=
    X_paste_before (t := 2) (by norm_num; exact hs) A B
  have hR (s : ℝ) (hs : 0 ≤ s) : X J (2+s) = X A 2 + X B s := by
    change X (paste 2 A B) (2+s) = X A 2 + X B s
    simpa only [NNReal.coe_ofNat] using X_paste_after (t := 2) hs A B hB
  have h3 : X J 3 = X A 2 + X z.2.2 1 := by
    have h := hR 1 zero_le_one
    rw [show (2:ℝ)+1 = 3 by norm_num] at h
    exact h.trans (congrArg (X A 2 + ·) (readingBefore le_rfl _ _))
  refine ⟨?_,?_,?_,?_⟩
  · intro s hs
    change X z.1.1 s = X J s
    rw [hL s (by linarith only [hs.2])]
    exact (readingBefore hs.2 _ _).symm
  · intro s hs
    change X z.1.2 s = X (shiftMap2 3 J) s
    rw [X_shiftMap2 _ J hs.1]
    norm_num only [NNReal.coe_ofNat]
    rw [show (3:ℝ)+s=2+(1+s) by ring, hR _ (by linarith only [hs.1]), h3]
    unfold B
    rw [readingAfter hs.1 _ _ hg]
    abel
  · intro s hs
    change X z.2.1 s = X (shiftMap2 1 J) s
    rw [X_shiftMap2 _ J hs.1, NNReal.coe_one,
      hL _ (by linarith only [hs.2]), hL 1 (by norm_num)]
    unfold A
    rw [readingAfter hs.1 _ _ hh, readingBefore le_rfl]
    abel
  · intro s hs
    change X z.2.2 s = X (shiftMap2 2 J) s
    rw [X_shiftMap2 _ J hs.1]
    norm_num only [NNReal.coe_ofNat]
    rw [hR s hs.1, hL 2 le_rfl]
    unfold B
    rw [readingBefore hs.2]
    abel

private lemma readingRecovered {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsPreBrownianReal (fun t (x : F) => x t) P) :
    ∀ᵐ z ∂four (P.prod P), readingEq z (block (readingJoin z)) := by
  let μ := P.prod P
  have hf : ∀ᵐ p ∂μ.prod μ, X p.1 0 = 0 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_X_zero hB)
  have hs : ∀ᵐ p ∂μ.prod μ, X p.2 0 = 0 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_X_zero hB)
  unfold four
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hs,
    Measure.quasiMeasurePreserving_snd.ae hf, Measure.quasiMeasurePreserving_snd.ae hs]
    with z hg hh hj
  exact readingRecover hg hh hj

theorem dp_block_pos {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P) {K : Set (Ω × ℝ)} (hk : IsCompact K) (η : ℝ) (c : Prices)
    (h : 0 < four (P.prod P) {z | wins K η c z}) :
    0 < (P.prod P) {f | wins K η c (block f)} := by
  have hm : MeasurableSet {f | wins K η c (block f)} :=
    dp_block_meas (dp_wins_meas hk η c)
  rw [← (readingLaw hB.toIsPreBrownianReal).measure_preimage hm.nullMeasurableSet]
  apply h.trans_le
  apply measure_mono_ae
  filter_upwards [readingRecovered hB.toIsPreBrownianReal] with z hz
  exact (readingWins hz K η c).mp


end Conjectures.BrownianBuriedPoints.DoubleAux

noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal

namespace Conjectures.BrownianBuriedPoints.DoubleAux

open ExcursionsBrownianBase FrozenTargets FiniteContactAux AvoidanceRotationalTube

theorem dp_avoid_meas (D ε : ℝ) :
    MeasurableSet {u : Ω × ℂ | ∀ t ∈ Icc (0:ℝ) D, ε ≤ dist u.2 (X u.1 t)} := by
  apply IsClosed.measurableSet
  simp only [ofPred_forall]
  apply isClosed_iInter
  intro t
  apply isClosed_iInter
  intro _
  exact isClosed_le continuous_const
    (continuous_snd.dist (continuous_X_uncurry.comp (continuous_fst.prodMk continuous_const)))

private lemma polar_point {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {x : ℂ} (hx : x ≠ 0) (D : ℝ) {p : ℝ≥0∞} (hp : 0 < p) :
    ∃ ε : ℝ, 0 < ε ∧ (P.prod P) {f | ∃ t ∈ Icc (0:ℝ) D, dist x (X f t) < ε} ≤ p := by
  let S := fun ε : ℝ => {f : Ω | ∃ t ∈ Icc (0:ℝ) D, dist x (X f t) < ε}
  have hm (ε : ℝ) : MeasurableSet (S ε) := by
    have h : S ε = {f : Ω | ∀ t ∈ Icc (0:ℝ) D, ε ≤ dist x (X f t)}ᶜ := by
      ext; simp [S, and_assoc]
    rw [h]
    exact ((measurable_id.prodMk (measurable_const (a := x))) (dp_avoid_meas D ε)).compl
  have hzero : (P.prod P) (⋂ r > (0:ℝ), S r) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [ClockFoundation.avoidsLabel_ae
      (Y := fun _ => x) hB measurable_const (le_refl 0), ae_X_zero hB.toIsPreBrownianReal]
      with f hf h0
    have hpos : ∀ t ∈ Icc (0:ℝ) D, 0 < dist x (X f t) := by
      intro t ht
      apply dist_pos.mpr
      rcases ht.1.eq_or_lt with h|h
      · rwa [← h, h0]
      · exact (hf t h).symm
    obtain ⟨r, hr, h⟩ := isCompact_Icc.exists_forall_le'
      (continuous_const.dist (continuous_X f)).continuousOn hpos
    intro hi
    obtain ⟨t, ht, he⟩ := mem_iInter₂.mp hi r hr
    exact (h t ht).not_gt he
  have hlim : Tendsto ((P.prod P) ∘ S) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    rw [← hzero]
    refine tendsto_measure_biInter_gt (fun r _ => (hm r).nullMeasurableSet) ?_
      ⟨1, one_pos, measure_ne_top _ _⟩
    rintro a b _ hab f ⟨t, ht, hd⟩
    exact ⟨t, ht, hd.trans_le hab⟩
  have hev : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨ε, hε, h⟩ := (hev.and (hlim.eventually (gt_mem_nhds hp))).exists
  exact ⟨ε, hε, le_of_lt h⟩

theorem dp_polar {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P) {d L D : ℝ} (hd : 0 < d) (hL : 0 < L) (hD : 0 < D)
    {p : ℝ≥0∞} (hp : 0 < p) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x : ℂ, d ≤ ‖x‖ → ‖x‖ ≤ L →
      (P.prod P) {f | ∃ t ∈ Icc (0:ℝ) D, dist x (X f t) < ε} ≤ p := by
  have _ := And.intro hL hD
  let A := closedBall (0:ℂ) L ∩ {x : ℂ | d ≤ ‖x‖}
  have hA : IsCompact A := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const continuous_norm)
  let S := fun (x : ℂ) (r : ℝ) => {f : Ω | ∃ t ∈ Icc (0:ℝ) D, dist x (X f t) < r}
  have hmono (x : ℂ) {r s : ℝ} (hrs : r ≤ s) : (P.prod P) (S x r) ≤ (P.prod P) (S x s) := by
    apply measure_mono
    rintro f ⟨t, ht, h⟩
    exact ⟨t, ht, h.trans_le hrs⟩
  suffices ∃ r : ℝ, 0 < r ∧ ∀ x ∈ A, (P.prod P) (S x r) ≤ p by
    obtain ⟨r, hr, h⟩ := this
    exact ⟨r, hr, fun x hdx hxl => h x ⟨by simpa using hxl, hdx⟩⟩
  apply hA.induction_on (p := fun B => ∃ r : ℝ, 0 < r ∧ ∀ x ∈ B, (P.prod P) (S x r) ≤ p)
  · exact ⟨1, one_pos, by simp⟩
  · rintro B C h ⟨r, hr, hc⟩
    exact ⟨r, hr, fun x hx => hc _ (h hx)⟩
  · rintro B C ⟨r, hr, hb⟩ ⟨s, hs, hc⟩
    refine ⟨min r s, lt_min hr hs, ?_⟩
    rintro x (hx|hx)
    · exact (hmono x (min_le_left _ _)).trans (hb _ hx)
    · exact (hmono x (min_le_right _ _)).trans (hc _ hx)
  · intro x hx
    obtain ⟨r, hr, hh⟩ := polar_point hB (norm_pos_iff.mp (hd.trans_le hx.2)) D hp
    refine ⟨ball x (r/2), mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (half_pos hr)),
      r/2, half_pos hr, fun y hy => le_trans (measure_mono ?_) hh⟩
    rintro f ⟨t, ht, h⟩
    refine ⟨t, ht, ?_⟩
    have hxy : dist x y < r/2 := by rw [dist_comm]; exact hy
    exact (dist_triangle _ y _).trans_lt (by linarith)


end Conjectures.BrownianBuriedPoints.DoubleAux

noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal

namespace Conjectures.BrownianBuriedPoints.DoubleAux

open ExcursionsBrownianBase FrozenTargets FiniteContactAux AvoidanceRotationalTube

private lemma denInterval {L a r : ℝ} (hl : 0 < L) (ha : |a| ≤ L) (hr : r ≤ 1) :
    gaussianPDF 0 2 (L+1) * ENNReal.ofReal r ≤
      gaussianReal 0 2 (Icc (a-r/2) (a+r/2)) := by
  rw [gaussianReal_apply _ (by norm_num : (2:ℝ≥0) ≠ 0)]
  have hvol : volume (Icc (a-r/2) (a+r/2)) = ENNReal.ofReal r := by
    rw [Real.volume_Icc, show a+r/2-(a-r/2) = r by ring]
  rw [← hvol, ← setLIntegral_const]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (measurableSet_Icc (a := a-r/2) (b := a+r/2))] with y hy
  obtain ⟨hal, hau⟩ := abs_le.mp ha
  have hd : |y| ≤ L + 1 := abs_le.mpr
    ⟨by linarith only [hy.1, hal, hr], by linarith only [hy.2, hau, hr]⟩
  have hsq : y ^ 2 ≤ (L + 1) ^ 2 :=
    sq_le_sq.mpr (by rw [abs_of_pos (by positivity : 0 < L + 1)]; exact hd)
  simp only [gaussianPDF, gaussianPDFReal_def, sub_zero]
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hsq) (by positivity)))
    (by positivity)

private lemma denRect (x : ℂ) {r : ℝ} :
    Icc (x.re-r/2) (x.re+r/2) ×ˢ Icc (x.im-r/2) (x.im+r/2) ⊆
      Complex.measurableEquivRealProd.symm ⁻¹' closedBall x r := by
  rintro ⟨a,b⟩ ⟨⟨ha,ha'⟩,hb,hb'⟩
  rw [mem_preimage, mem_closedBall, dist_eq_norm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  change |a-x.re| + |b-x.im| ≤ r
  have h₁ : |a-x.re| ≤ r/2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h₂ : |b-x.im| ≤ r/2 := abs_le.mpr ⟨by linarith, by linarith⟩
  linarith only [h₁,h₂]

theorem dp_gauss_lower {L : ℝ} (hl : 0 < L) :
    ∃ c : ℝ≥0∞, 0 < c ∧ c ≠ ∞ ∧ ∀ x : ℂ, ‖x‖ ≤ L → ∀ r : ℝ, 0 < r → r ≤ 1 →
      c * ENNReal.ofReal (r^2) ≤ gauss2D 2 (closedBall x r) := by
  let c := gaussianPDF 0 2 (L+1)
  have hp : 0 < c := gaussianPDF_pos _ (by norm_num : (2:ℝ≥0) ≠ 0) _
  have hf : c ≠ ∞ := gaussianPDF_lt_top.ne
  refine ⟨c*c, ENNReal.mul_pos hp.ne' hp.ne', ENNReal.mul_ne_top hf hf, ?_⟩
  intro x hx r hr hr'
  rw [gauss2D, Measure.map_apply Complex.measurableEquivRealProd.symm.measurable
    measurableSet_closedBall]
  refine le_trans ?_ (measure_mono (denRect x))
  rw [Measure.prod_prod, ENNReal.ofReal_pow hr.le, sq, mul_mul_mul_comm]
  exact mul_le_mul' (denInterval hl ((Complex.abs_re_le_norm x).trans hx) hr')
    (denInterval hl ((Complex.abs_im_le_norm x).trans hx) hr')

theorem dp_gauss_upper (x : ℂ) {r : ℝ} (hr : 0 < r) :
    gauss2D 1 (closedBall x r) ≤ ENNReal.ofReal (r^2) := by
  have hm := ClockFoundation.gauss2D_shift_le_smul_volume
    (by norm_num : (1:ℝ≥0) ≠ 0) 0
  have hs := Measure.le_iff.mp hm (closedBall x r) measurableSet_closedBall
  rw [Measure.map_apply (by fun_prop) measurableSet_closedBall] at hs
  simp only [zero_add, smul_apply, smul_eq_mul, Complex.volume_closedBall,
    NNReal.coe_one, mul_one] at hs
  refine hs.trans ?_
  rw [← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi,
    ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  field_simp
  nlinarith only [sq_nonneg r]

private lemma denAhead {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsPreBrownianReal (fun t (x : F) => x t) P) {s t : ℝ} (ht : 0 ≤ t) (hts : t ≤ s) :
    (P.prod P).map (fun f : Ω => X f s - X f t) = gauss2D (dist s t).toNNReal := by
  have hp := measurePreserving_shiftMap2 hB t.toNNReal
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hts),
    ← ClockFoundation.planar_law hB (s-t).toNNReal]
  have hfun : (fun f : Ω => X f s - X f t) =
      (fun g : Ω => X g (↑(s-t).toNNReal)) ∘ shiftMap2 t.toNNReal := by
    funext f
    rw [Function.comp_apply, X_shiftMap2 _ _ (by positivity),
      Real.coe_toNNReal _ ht, Real.coe_toNNReal _ (sub_nonneg.mpr hts), show t+(s-t) = s by ring]
  rw [hfun, ← Measure.map_map (measurable_X_eval _) hp.measurable, hp.map_eq]

theorem dp_increment_law {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (P.prod P).map (fun f : Ω => X f s - X f t) = gauss2D (dist s t).toNNReal := by
  rcases le_total t s with h | h
  · exact denAhead hB.toIsPreBrownianReal ht h
  have hp := measurePreserving_rotMap2 hB.toIsPreBrownianReal Real.pi
  have hfun : (fun f : Ω => X f s - X f t) =
      (fun g : Ω => X g t - X g s) ∘ rotMap2 Real.pi := by
    funext f
    rw [Function.comp_apply, X_rotMap2, X_rotMap2, Complex.exp_pi_mul_I]
    ring
  have hm : Measurable (fun g : Ω => X g t - X g s) :=
    (measurable_X_eval t).sub (measurable_X_eval s)
  rw [hfun, ← Measure.map_map hm hp.measurable, hp.map_eq, denAhead hB.toIsPreBrownianReal hs h, dist_comm]

theorem dp_sum_law {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P) :
    ((P.prod P).prod (P.prod P)).map (fun z : Ω × Ω => X z.1 1 + X z.2 1) =
      gauss2D 2 := by
  have hp := paste_preserving hB.toIsPreBrownianReal 1
  have hz : ∀ᵐ z ∂(P.prod P).prod (P.prod P), X z.2 0 = 0 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_X_zero hB.toIsPreBrownianReal)
  have eq : (fun z : Ω × Ω => X z.1 1 + X z.2 1) =ᵐ[(P.prod P).prod (P.prod P)]
      (fun g : Ω => X g (↑(2:ℝ≥0))) ∘ (fun z : Ω × Ω => paste 1 z.1 z.2) := by
    filter_upwards [hz] with z h
    simpa only [Function.comp_apply, NNReal.coe_ofNat, NNReal.coe_one, one_add_one_eq_two] using
      (X_paste_after (t := 1) (u := 1) zero_le_one z.1 z.2 h).symm
  rw [Measure.map_congr eq, ← Measure.map_map (measurable_X_eval _) hp.measurable,
    hp.map_eq, ClockFoundation.planar_law hB.toIsPreBrownianReal]


end Conjectures.BrownianBuriedPoints.DoubleAux

noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal

namespace Conjectures.BrownianBuriedPoints.DoubleAux

open ExcursionsBrownianBase FrozenTargets FiniteContactAux AvoidanceRotationalTube

private lemma times_inner (s : ℝ) (hs : s < 1) :
    (∫⁻ u in ball (0:ℝ) 2, edist u (0:ℝ) ^ (-s)) < ∞ := by
  have hi : IntegrableOn (fun u : ℝ => ‖u‖ ^ (-s)) (ball 0 2) volume := by
    apply integrableOn_ball_of_norm_le_rpow (α := s) (C := 1) (by simp)
    · simpa using hs
    · filter_upwards with u
      rw [one_mul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    · exact (measurable_id.norm.pow_const (-s)).aestronglyMeasurable
  refine lt_of_eq_of_lt (lintegral_congr_ae ?_) hi.lintegral_lt_top
  have h0 : ∀ᵐ u : ℝ ∂volume, u ∉ ({0} : Set ℝ) :=
    measure_eq_zero_iff_ae_notMem.mp (measure_singleton _)
  filter_upwards [ae_restrict_of_ae h0] with u hu
  have hn : u ≠ 0 := hu
  rw [edist_dist, ENNReal.ofReal_rpow_of_pos (dist_pos.mpr hn), dist_zero_right]

private lemma times_shift (s x : ℝ) (hx : x ∈ I_unit) :
    (∫⁻ y, edist x y ^ (-s) ∂unitLaw) ≤
      ∫⁻ u in ball (0:ℝ) 2, edist u (0:ℝ) ^ (-s) := by
  let g := fun y : ℝ => y - x
  let F := fun u : ℝ => edist u 0 ^ (-s)
  have hm : Measurable F :=
    (measurable_id.edist measurable_const).pow_const _
  have hg : MeasurePreserving g volume volume := measurePreserving_sub_right _ _
  have hsub : I_unit ⊆ g ⁻¹' ball (0:ℝ) 2 := by
    intro y hy
    rw [mem_preimage, mem_ball, dist_zero_right, Real.norm_eq_abs]
    change |y - x| < 2
    exact abs_lt.mpr ⟨by linarith [hx.2,hy.1], by linarith [hx.1,hy.2]⟩
  calc
    _ = ∫⁻ y in I_unit, F (g y) := by
      refine lintegral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [F, g, edist_dist, dist_eq_norm_sub, sub_zero, norm_sub_rev]
    _ ≤ ∫⁻ y in g ⁻¹' ball (0:ℝ) 2, F (g y) := lintegral_mono_set hsub
    _ = ∫⁻ u in ball (0:ℝ) 2, F u := by
      rw [← setLIntegral_map measurableSet_ball hm hg.measurable, hg.map_eq]

theorem dp_time_integral {α : ℝ} (hα : 0 ≤ α) (hα' : α < 2) :
    (∫⁻ p, ∫⁻ q, timeCost α p q ∂pairLaw ∂pairLaw) ≠ ∞ := by
  have _ := hα
  let s := (2 + α)/4
  let C := ∫⁻ u in ball (0:ℝ) 2, edist u (0:ℝ) ^ (-s)
  have hc : C ≠ ∞ := (times_inner s (by unfold s; linarith)).ne
  have : IsFiniteMeasure unitLaw := by unfold unitLaw I_unit; infer_instance
  have : IsFiniteMeasure pairLaw := by unfold pairLaw; infer_instance
  have h : ∀ᵐ p ∂pairLaw, (∫⁻ q, timeCost α p q ∂pairLaw) ≤ C * C := by
    have he : ∀ᵐ a ∂unitLaw, a ∈ I_unit := ae_restrict_mem measurableSet_Icc
    filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := unitLaw)).ae he, (Measure.quasiMeasurePreserving_snd (μ := unitLaw)).ae he] with p h₁ h₂
    have hm (x : ℝ) : AEMeasurable (fun y : ℝ => edist x y ^ (-s)) unitLaw :=
      ((measurable_const.edist measurable_id).pow_const _).aemeasurable
    rw [show (∫⁻ q, timeCost α p q ∂pairLaw) = _ from lintegral_prod_mul (hm p.1) (hm p.2)]
    exact mul_le_mul' (times_shift _ _ h₁) (times_shift _ _ h₂)
  apply ne_of_lt
  refine (lintegral_mono_ae h).trans_lt ?_
  rw [lintegral_const]
  exact (ENNReal.mul_ne_top (ENNReal.mul_ne_top hc hc) (measure_ne_top _ _)).lt_top


end Conjectures.BrownianBuriedPoints.DoubleAux
