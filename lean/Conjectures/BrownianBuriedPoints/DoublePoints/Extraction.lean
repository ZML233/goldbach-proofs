import Conjectures.BrownianBuriedPoints.DoublePoints.Foundation

noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal

namespace Conjectures.BrownianBuriedPoints.DoubleAux

open ExcursionsBrownianBase FrozenTargets FiniteContactAux AvoidanceRotationalTube

private lemma outer_away {z : Block} {D ε : ℝ} {p : Stamp} {e : Ω × Ω} :
    p ∈ away (extras z D e) ε z ↔
    (∀ u ∈ Icc (0:ℝ) D, ε ≤ dist (-(loc z p)) (X e.1 u)) ∧
    (∀ u ∈ Icc (0:ℝ) D, ε ≤ dist (loc z p - tip z) (X e.2 u)) := by
  have hleft (y : ℂ) : dist (-loc z p) y = dist (loc z p) (-y) := by
    simpa only [neg_neg] using dist_neg_neg (loc z p) (-y)
  have hright (y : ℂ) : dist (loc z p - tip z) y = dist (loc z p) (tip z + y) := by
    rw [dist_sub_eq_dist_add_left,add_comm y]
  constructor
  · intro h
    constructor
    · intro u hu
      rw [hleft]
      exact h _ (Or.inl ⟨_,⟨u,hu,rfl⟩,rfl⟩)
    · intro u hu
      rw [hright]
      exact h _ (Or.inr ⟨_,⟨u,hu,rfl⟩,rfl⟩)
  · rintro ⟨hl,hr⟩ y (⟨_,⟨u,hu,rfl⟩,rfl⟩|⟨_,⟨u,hu,rfl⟩,rfl⟩)
    · exact (hl u hu).trans_eq (hleft _)
    · exact (hr u hu).trans_eq (hright _)

private def outer_loss (z : Block) (D ε : ℝ) : Set ((Ω × Ω) × Stamp) :=
  {w | w.2 ∉ away (extras z D w.1) ε z}

private lemma outer_loss_meas (z : Block) (D ε : ℝ) :
    MeasurableSet (outer_loss z D ε) := by
  have hm : Measurable (fun w : (Ω × Ω) × Stamp => loc z w.2) :=
    (continuous_X z.1.1).measurable.comp measurable_snd.fst
  have hl := (dp_avoid_meas D ε).preimage (measurable_fst.fst.prodMk hm.neg)
  have hr := (dp_avoid_meas D ε).preimage (measurable_fst.snd.prodMk (hm.sub (measurable_const
    (a := tip z))))
  convert (hl.inter hr).compl using 1
  ext w
  exact not_congr outer_away

private lemma outer_annulus {μ : Measure Ω} (S : Stock μ) {η : ℝ} {z : Block} {n : ℕ}
    (hn : eps n < S.d/2) {p : Stamp} (hp : p ∈ choices S.K η n z) :
    (S.d/2 ≤ ‖-loc z p‖ ∧ ‖-loc z p‖ ≤ S.L + S.d) ∧
    (S.d/2 ≤ ‖loc z p - tip z‖ ∧ ‖loc z p - tip z‖ ≤ S.L + S.d) := by
  obtain ⟨_,_,_,_,_,hlo,hhi,_,_⟩ := S.valid _ _ hp.1.1
  obtain ⟨_,_,_,_,_,_,_,hl,hu⟩ := S.valid _ _ hp.1.2.1
  have hd := S.hd
  constructor
  · rw [norm_neg]
    exact ⟨(half_le_self hd.le).trans hlo,hhi.trans (le_add_of_nonneg_right hd.le)⟩
  · have ht : dist (anchor z + dst z p) (tip z) = dist (dst z p) (X z.1.2 1) :=
      dist_add_left _ _ _
    have hclose : dist (loc z p) (anchor z + dst z p) ≤ eps n := hp.2
    have hlow := dist_triangle (anchor z + dst z p) (loc z p) (tip z)
    rw [dist_comm (anchor z + dst z p) (loc z p),ht] at hlow
    have htop := dist_triangle (loc z p) (anchor z + dst z p) (tip z)
    rw [ht] at htop
    change S.d ≤ dist (dst z p) (X z.1.2 1) at hl
    change dist (dst z p) (X z.1.2 1) ≤ S.L at hu
    rw [← dist_eq_norm]
    constructor
    · linarith only [hlow,hclose,hn,hl]
    · linarith only [htop,hclose,hn,hu,hd]

private lemma outer_section {μ : Measure Ω} [IsProbabilityMeasure μ] (S : Stock μ)
    {η D ε δ : ℝ} {z : Block} {n : ℕ} {v : ℝ≥0∞} (hεδ : ε ≤ δ)
    (h : ∀ x : ℂ, S.d/2 ≤ ‖x‖ → ‖x‖ ≤ S.L + S.d →
      μ {f | ∃ t ∈ Icc (0:ℝ) D, dist x (X f t) < δ} ≤ v)
    (hn : eps n < S.d/2) {p : Stamp} (hp : p ∈ choices S.K η n z) :
    (μ.prod μ) ((fun e => (e,p)) ⁻¹' outer_loss z D ε) ≤ v + v := by
  let H (x : ℂ) := {f : Ω | ∃ t ∈ Icc (0:ℝ) D, dist x (X f t) < δ}
  let L := H (-loc z p) ×ˢ (univ : Set Ω)
  let R := (univ : Set Ω) ×ˢ H (loc z p - tip z)
  have hsub : (fun e => (e,p)) ⁻¹' outer_loss z D ε ⊆ L ∪ R := by
    intro e he
    by_contra hne
    apply he
    apply outer_away.mpr
    constructor
    · intro t ht
      exact le_of_not_gt fun hlt => hne (Or.inl ⟨⟨t,ht,hlt.trans_le hεδ⟩,mem_univ _⟩)
    · intro t ht
      exact le_of_not_gt fun hlt => hne (Or.inr ⟨mem_univ _,⟨t,ht,hlt.trans_le hεδ⟩⟩)
  obtain ⟨⟨hl,hl'⟩,hr,hr'⟩ := outer_annulus S hn hp
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  unfold L R
  rw [Measure.prod_prod,Measure.prod_prod,measure_univ,mul_one,one_mul]
  exact add_le_add (h _ hl hl') (h _ hr hr')

private lemma outer_integral {μ : Measure Ω} [IsProbabilityMeasure μ] (S : Stock μ)
    {η D ε δ : ℝ} {z : Block} {n : ℕ} {v : ℝ≥0∞} {c : Prices}
    (hεδ : ε ≤ δ)
    (h : ∀ x : ℂ, S.d/2 ≤ ‖x‖ → ‖x‖ ≤ S.L + S.d →
      μ {f | ∃ t ∈ Icc (0:ℝ) D, dist x (X f t) < δ} ≤ v)
    (hn : eps n < S.d/2) (he : earns S.K η c n z) :
    c.a/2 * (μ.prod μ) {e | sample S.K η n z (away (extras z D e) ε z) < c.a/2} ≤
      (v+v)*c.b := by
  let m := sample S.K η n z
  have hb : m univ ≤ c.b := he.2.1
  have hm : IsFiniteMeasure m := ⟨hb.trans_lt (lt_top_iff_ne_top.mpr c.hb)⟩
  have hchoice : MeasurableSet (choices S.K η n z) :=
    (dp_choices_meas S.compact η n).preimage (measurable_const.prodMk measurable_id)
  have hm' : ∀ᵐ p ∂m, p ∈ choices S.K η n z :=
    Measure.ae_smul_measure (ae_restrict_mem hchoice) (weight n)
  let R := outer_loss z D ε
  have hR : MeasurableSet R := outer_loss_meas z D ε
  let L (e : Ω × Ω) := m (Prod.mk e ⁻¹' R)
  have hL : Measurable L := measurable_measure_prodMk_left hR
  have hsub : {e | sample S.K η n z (away (extras z D e) ε z) < c.a/2} ⊆
      {e | c.a/2 ≤ L e} := by
    intro e he'
    let A := away (extras z D e) ε z
    change m A < c.a/2 at he'
    change c.a/2 ≤ m Aᶜ
    by_contra! hh
    have hlt := ENNReal.add_lt_add he' hh
    rw [ENNReal.add_halves] at hlt
    have hu : m univ ≤ m A + m Aᶜ := by
      simpa only [union_compl_self] using measure_union_le (μ := m) A Aᶜ
    exact hlt.not_ge (he.1.trans hu)
  calc
    _ ≤ c.a/2 * (μ.prod μ) {e | c.a/2 ≤ L e} :=
      mul_le_mul_right (measure_mono hsub) _
    _ ≤ ∫⁻ e, L e ∂μ.prod μ := mul_meas_ge_le_lintegral hL _
    _ = ((μ.prod μ).prod m) R := (Measure.prod_apply hR).symm
    _ = ∫⁻ p, (μ.prod μ) ((fun e => (e,p)) ⁻¹' R) ∂m := Measure.prod_apply_symm hR
    _ ≤ ∫⁻ _p, (v+v) ∂m := lintegral_mono_ae
      (hm'.mono (fun _ hp => outer_section S hεδ h hn hp))
    _ ≤ _ := by
      rw [lintegral_const]
      exact mul_le_mul_right hb _

private lemma outer_bound {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P) (S : Stock (P.prod P))
    {η : ℝ} (hη : 0 < η) (c : Prices) (z : Block) (hz : wins S.K η c z)
    {D : ℝ} (hD : 0 < D) {v : ℝ≥0∞} (hv : 0 < v) :
    c.a/2 * ((P.prod P).prod (P.prod P)) {e | ¬survives S.K η c z (extras z D e)} ≤
      (v+v)*c.b := by
  obtain ⟨δ,hδ,h⟩ := dp_polar hB (half_pos S.hd) (add_pos S.hL S.hd) hD hv
  obtain ⟨j,hj⟩ := exists_nat_one_div_lt hδ
  let Bad (N : ℕ) := {e : Ω × Ω | ∀ n ≥ N, earns S.K η c n z →
    sample S.K η n z (away (extras z D e) (eps j) z) < c.a/2}
  have hmono : Monotone Bad := by
    intro N M hNM e he n hn
    exact he n (hNM.trans hn)
  have hsub : {e | ¬survives S.K η c z (extras z D e)} ⊆ ⋃ N, Bad N := by
    intro e he
    have hno : ¬ ∃ᶠ n : ℕ in atTop, earns S.K η c n z ∧
        c.a/2 ≤ sample S.K η n z (away (extras z D e) (eps j) z) :=
      fun hh => he ⟨j,hh⟩
    obtain ⟨N,hN⟩ := eventually_atTop.mp (not_frequently.mp hno)
    exact mem_iUnion.mpr ⟨N,fun n hn hearn => lt_of_not_ge fun hge =>
      hN n hn ⟨hearn,hge⟩⟩
  let ν := (P.prod P).prod (P.prod P)
  refine (show _ ≤ c.a/2 * ν (⋃ N, Bad N) from
    mul_le_mul_right (measure_mono hsub) _).trans ?_
  rw [hmono.measure_iUnion, ENNReal.mul_iSup]
  apply iSup_le
  intro N
  have ht : Tendsto eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hsmall := ht.eventually_lt_const (lt_min (half_pos S.hd) hη)
  obtain ⟨n,hN,hearn,hn⟩ := frequently_atTop.mp (Frequently.and_eventually hz hsmall) N
  refine (mul_le_mul_right (measure_mono
    (show Bad N ⊆ {e | sample S.K η n z (away (extras z D e) (eps j) z) < c.a/2} from
      fun _ he => he n hN hearn)) _).trans ?_
  exact outer_integral S hj.le h (lt_min_iff.mp hn).1 hearn

theorem dp_extras {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P) (S : Stock (P.prod P)) {η : ℝ} (hη : 0 < η)
    (c : Prices) (z : Block) (hz : wins S.K η c z) {D : ℝ} (hD : 0 < D) :
    ∀ᵐ e ∂(P.prod P).prod (P.prod P), survives S.K η c z (extras z D e) := by
  let ν := (P.prod P).prod (P.prod P)
  let B := {e | ¬survives S.K η c z (extras z D e)}
  have ht : Tendsto (fun n => ENNReal.ofReal (eps n)) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal
      (show Tendsto eps atTop (𝓝 0) from tendsto_one_div_add_atTop_nhds_zero_nat)
  have ht' := ENNReal.Tendsto.mul_const (ht.add ht) (Or.inr c.hb)
  rw [add_zero,zero_mul] at ht'
  have hzero : c.a/2 * ν B ≤ 0 := ge_of_tendsto ht' <|
    Eventually.of_forall fun n => outer_bound hB S hη c z hz hD
      (ENNReal.ofReal_pos.mpr (by unfold eps; positivity))
  rw [ae_iff]
  exact (mul_eq_zero.mp (nonpos_iff_eq_zero.mp hzero)).resolve_left
    (ENNReal.half_pos c.ha.ne').ne'


end Conjectures.BrownianBuriedPoints.DoubleAux

noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal

namespace Conjectures.BrownianBuriedPoints.DoubleAux

open ExcursionsBrownianBase FrozenTargets FiniteContactAux AvoidanceRotationalTube

-- The projection argument applies to the actual event, without assuming measurability.
private lemma remote_outer {S T' : Type} [MeasurableSpace S] [StandardBorelSpace S]
    [MeasurableSpace T'] [StandardBorelSpace T'] {μ : Measure S} [IsFiniteMeasure μ]
    {g : S → T'} (hg : Measurable g) (A : Set T') :
    μ (g ⁻¹' A) = μ.map g A := by
  let := upgradeStandardBorel T'
  refine le_antisymm (Measure.le_map_apply hg.aemeasurable A) ?_
  let U := toMeasurable μ (g ⁻¹' A)
  have hU : MeasurableSet U := measurableSet_toMeasurable _ _
  let R : Set (T' × S) := {p | p.2 ∉ U ∧ g p.2 = p.1}
  have hm : MeasurableSet R :=
    (measurable_snd hU.compl).inter
      (measurableSet_eq_fun (hg.comp measurable_snd) measurable_fst)
  let J : Set T' := {t | ∃ s, (t,s) ∈ R}
  have hj : NullMeasurableSet J (μ.map g) :=
    MarkedClosureAux.Panel.null_projection (μ.map g) hm
  have ha : A ⊆ Jᶜ := by
    rintro t ht ⟨s, hs, he⟩
    change g s = t at he
    subst t
    exact hs (subset_toMeasurable μ (g ⁻¹' A) ht)
  have hu : g ⁻¹' Jᶜ ⊆ U := by
    intro s hs
    by_contra hn
    exact hs ⟨s, hn, rfl⟩
  calc
    μ.map g A ≤ μ.map g Jᶜ := measure_mono ha
    _ = μ (g ⁻¹' Jᶜ) := Measure.map_apply₀ hg.aemeasurable hj.compl
    _ ≤ μ U := measure_mono hu
    _ = μ (g ⁻¹' A) := measure_toMeasurable _

private lemma remote_stop {f g : Ω} (h : EqOn (X f) (X g) I_unit) :
    stopMap2 1 f = stopMap2 1 g := by
  have hxy (u : ℝ≥0) : X f ((min u 1 : ℝ≥0) : ℝ) = X g ((min u 1 : ℝ≥0) : ℝ) :=
    h ⟨(min u 1).coe_nonneg, by exact_mod_cast min_le_right u (1:ℝ≥0)⟩
  apply Prod.ext
  · ext u
    change f.1 (min u 1) = g.1 (min u 1)
    simpa [X, ← NNReal.coe_min] using congrArg Complex.re (hxy u)
  · ext u
    change f.2 (min u 1) = g.2 (min u 1)
    simpa [X, ← NNReal.coe_min] using congrArg Complex.im (hxy u)

private lemma remote_shift {f g : Ω} (h : EqOn (X f) (X g) (Icc (0:ℝ) 4))
    (b : ℝ≥0) (hb : (b:ℝ) ≤ 3) :
    EqOn (X (shiftMap2 b f)) (X (shiftMap2 b g)) I_unit := by
  intro t ht
  have h0 : (b:ℝ) ∈ Icc (0:ℝ) 4 := ⟨b.coe_nonneg, by linarith only [hb]⟩
  have ht' : (b:ℝ)+t ∈ Icc (0:ℝ) 4 :=
    ⟨add_nonneg b.coe_nonneg ht.1, by linarith only [hb, ht.2]⟩
  rw [X_shiftMap2 b f ht.1, X_shiftMap2 b g ht.1, h ht', h h0]

private lemma remote_domain : ∀ᵐ p ∂pairLaw, p.1 ∈ I_unit ∧ p.2 ∈ I_unit := by
  have h : ∀ᵐ t ∂unitLaw, t ∈ I_unit := ae_restrict_mem measurableSet_Icc
  exact (Measure.quasiMeasurePreserving_fst.ae h).and (Measure.quasiMeasurePreserving_snd.ae h)

private lemma remote_sample {f g : Ω} (h : EqOn (X f) (X g) (Icc (0:ℝ) 4))
    (K : Set (Ω × ℝ)) (η : ℝ) (n : ℕ) :
    sample K η n (block f) = sample K η n (block g) := by
  have h1 : (1:ℝ) ∈ I_unit := ⟨zero_le_one, le_rfl⟩
  have hF : EqOn (X (block f).1.1) (X (block g).1.1) I_unit :=
    h.mono (Icc_subset_Icc_right (by norm_num))
  have hG : EqOn (X (block f).1.2) (X (block g).1.2) I_unit := remote_shift h 3 (by norm_num)
  have hH : EqOn (X (block f).2.1) (X (block g).2.1) I_unit := remote_shift h 1 (by norm_num)
  have hJ : EqOn (X (block f).2.2) (X (block g).2.2) I_unit := remote_shift h 2 (by norm_num)
  unfold sample
  congr 1
  apply Measure.restrict_congr_set
  filter_upwards [remote_domain] with p hp
  have hloc : loc (block f) p = loc (block g) p := hF hp.1
  have hdst : dst (block f) p = dst (block g) p := hG hp.2
  simp only [choices, mem_ofPred_eq, goodMark, allowed, closeAt, anchor, remote_stop hF,
    remote_stop hG, hloc, hdst, hF h1, hH h1, hJ h1]
  have hh : ∀ y : ℂ,
      (∀ u ∈ I_unit, η ≤ dist y (X (block f).2.1 u)) ↔
      ∀ u ∈ I_unit, η ≤ dist y (X (block g).2.1 u) :=
    fun _ => forall_congr' fun _ => forall_congr' fun hu => by rw [hH hu]
  have hj : ∀ y z : ℂ,
      (∀ u ∈ I_unit, η ≤ ‖y + (z-X (block f).2.2 u)‖) ↔
      ∀ u ∈ I_unit, η ≤ ‖y + (z-X (block g).2.2 u)‖ :=
    fun _ _ => forall_congr' fun _ => forall_congr' fun hu => by rw [hJ hu]
  rw [hh, hj]

private lemma remote_location {f g : Ω} (h : EqOn (X f) (X g) (Icc (0:ℝ) 4))
    (K : Set (Ω × ℝ)) (η : ℝ) (n : ℕ) :
    loc (block f) =ᵐ[sample K η n (block g)] loc (block g) := by
  unfold sample
  apply Measure.ae_smul_measure
  apply ae_restrict_of_ae
  filter_upwards [remote_domain] with p hp
  exact h ⟨hp.1.1, hp.1.2.trans (by norm_num)⟩

private lemma remote_transfer {f g : Ω} (h : EqOn (X f) (X g) (Icc (0:ℝ) 4))
    {K : Set (Ω × ℝ)} {η : ℝ} {c : Prices} {A B : Set ℂ} (hsub : B ⊆ A)
    (hs : survives K η c (block f) A) : survives K η c (block g) B := by
  obtain ⟨j,hj⟩ := hs
  refine ⟨j, hj.mono fun n hn => ?_⟩
  have hm := remote_sample h K η n
  have hl := remote_location h K η n
  have he (α : ℝ) : expense K η α n (block f) = expense K η α n (block g) := by
    rw [expense, expense, hm, energy, energy]
    apply lintegral_congr_ae
    filter_upwards [hl] with p hp
    apply lintegral_congr_ae
    filter_upwards [hl] with q hq
    rw [hp,hq]
  refine ⟨by simpa only [earns,mass,hm,he] using hn.1, hn.2.trans ?_⟩
  rw [hm]
  apply measure_mono_ae
  filter_upwards [hl] with p hp
  intro hA y hy
  rw [← hp]
  exact hA y (hsub hy)

private def remote_arms (h : ℝ) (e : Ω × Ω) : Ω × Ω :=
  (scaleMap2 h.toNNReal (revFull2 (beginAt h).toNNReal e.1), scaleMap2 h.toNNReal e.2)

private def remote_mid (h : ℝ) (f : Ω) := block (scaleMap2 h.toNNReal f)

private lemma remote_trials {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P) (S : Stock (P.prod P)) {η : ℝ} (hη : 0 < η)
    (c : Prices) {h : ℝ} (hh : 0 < h) :
    ∀ᵐ z ∂(P.prod P).prod ((P.prod P).prod (P.prod P)),
      wins S.K η c (remote_mid h z.1) →
        survives S.K η c (remote_mid h z.1) (extras (remote_mid h z.1) (1/h) (remote_arms h z.2)) := by
  let μ := P.prod P
  have hp := hB.toIsPreBrownianReal
  have hs := measurePreserving_scaleMap2 hp (c := h.toNNReal)
    (Real.toNNReal_pos.mpr hh).ne'
  have ha : MeasurePreserving (remote_arms h) (μ.prod μ) (μ.prod μ) :=
    (hs.comp (measurePreserving_revFull2 hp (beginAt h).toNNReal)).prod hs
  have hm : Measurable (remote_mid h) := dp_block_meas.comp hs.measurable
  have hen : MeasurableSet {z : RootAux.Trip | wins S.K η c (remote_mid h z.1)} :=
    (hm.comp measurable_fst) (dp_wins_meas S.compact η c)
  have hok : MeasurableSet {z : RootAux.Trip | survives S.K η c (remote_mid h z.1)
      (extras (remote_mid h z.1) (1/h) (remote_arms h z.2))} :=
    ((hm.comp measurable_fst).prodMk (ha.measurable.comp measurable_snd))
      (dp_survives_meas S.compact η (1/h) c)
  refine (Measure.ae_prod_iff_ae_ae (hen.imp hok)).mpr (Eventually.of_forall fun f => ?_)
  by_cases hf : wins S.K η c (remote_mid h f)
  · have hE := dp_extras hB S hη c _ hf (D := 1/h) (by positivity)
    filter_upwards [ha.quasiMeasurePreserving.ae hE] with e he
    exact fun _ => he
  · exact Eventually.of_forall fun _ he => (hf he).elim

private lemma remote_tip (f : Ω) : tip (block f) = X f 4 := by
  change X f 1 + X (shiftMap2 1 f) 1 + X (shiftMap2 2 f) 1 +
    X (shiftMap2 3 f) 1 = X f 4
  rw [X_shiftMap2 1 f zero_le_one, X_shiftMap2 2 f zero_le_one, X_shiftMap2 3 f zero_le_one]
  norm_num

private def remote_join (h : ℝ) :=
  RootAux.joinMap (beginAt h).toNNReal (4*h).toNNReal

private lemma remote_start (h : ℝ) (z : RootAux.Trip) {s : ℝ} (hs : s ≤ beginAt h) :
    X (remote_join h z) s = X z.2.1 s :=
  X_paste_before (hs.trans (Real.le_coe_toNNReal _)) _ _

private lemma remote_between {h : ℝ} (hh' : h ≤ 1/8) (z : RootAux.Trip)
    (hz : X z.1 0 = 0) {s : ℝ} (hs : 0 ≤ s) :
    X (remote_join h z) (beginAt h+s) = X z.2.1 (beginAt h) +
      X (paste (4*h).toNNReal z.1 z.2.2) s := by
  have ha : 0 ≤ beginAt h := by unfold beginAt; linarith only [hh']
  have hzero : X (paste (4*h).toNNReal z.1 z.2.2) 0 = 0 :=
    (X_paste_before (4*h).toNNReal.coe_nonneg _ _).trans hz
  have e := X_paste_after (t := (beginAt h).toNNReal) hs z.2.1 _ hzero
  rw [Real.coe_toNNReal _ ha] at e
  exact e

private lemma remote_equal {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1/8)
    (z : RootAux.Trip) (hz : X z.1 0 = 0) :
    EqOn (X (scaleMap2 h.toNNReal z.1)) (X (localPath h (remote_join h z))) (Icc 0 4) := by
  intro s hs
  have ha : 0 ≤ beginAt h := by unfold beginAt; linarith only [hh']
  have h0 := mul_nonneg hh.le hs.1
  have h1 := (show h*s ≤ 4*h by nlinarith only [hh,hs.2]).trans
    (Real.le_coe_toNNReal _)
  unfold localPath
  rw [X_scaleMap2 _ _ hs.1, X_scaleMap2 _ _ hs.1, Real.coe_toNNReal _ hh.le,
    X_shiftMap2 _ _ h0, Real.coe_toNNReal _ ha, remote_between hh' z hz h0,
    X_paste_before h1, remote_start h z le_rfl, add_sub_cancel_left]

private lemma remote_after {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1/8) (z : RootAux.Trip)
    (hz : X z.1 0 = 0) (hr : X z.2.2 0 = 0) {s : ℝ} (hs : 0 ≤ s) :
    X (remote_join h z) (endAt h+s) - X (remote_join h z) (beginAt h) =
      X z.1 (4*h) + X z.2.2 s := by
  have h4 : 0 ≤ 4*h := by positivity
  have he := X_paste_after (t := (4*h).toNNReal) hs z.1 z.2.2 hr
  rw [Real.coe_toNNReal _ h4] at he
  rw [endAt, add_assoc, remote_between hh' z hz (add_nonneg h4 hs), he,
    remote_start h z le_rfl, add_sub_cancel_left]

private lemma remote_left_eval {h : ℝ} (hh : 0 < h) (z : RootAux.Trip)
    {t : ℝ} (ht : t ∈ Icc 0 (beginAt h)) :
    (((Real.sqrt h)⁻¹ : ℝ) : ℂ) *
      (X (remote_join h z) t - X (remote_join h z) (beginAt h)) ∈
      (fun y : ℂ => -y) '' T (remote_arms h z.2).1 (1/h) := by
  have ha : 0 ≤ beginAt h := ht.1.trans ht.2
  have ha1 : beginAt h ≤ 1 := by unfold beginAt; linarith only [hh]
  have hq : (beginAt h-t)/h ∈ Icc (0:ℝ) (1/h) :=
    ⟨div_nonneg (sub_nonneg.mpr ht.2) hh.le, div_le_div_of_nonneg_right
      ((sub_le_self _ ht.1).trans ha1) hh.le⟩
  refine ⟨_, ⟨_, hq, rfl⟩, ?_⟩
  have hpre := X_revFull2_of_le (beginAt h).toNNReal z.2.1 (sub_nonneg.mpr ht.2)
    ((sub_le_self _ ht.1).trans (Real.le_coe_toNNReal _))
  rw [Real.coe_toNNReal _ ha, sub_sub_cancel] at hpre
  simp only [remote_arms, X_scaleMap2 _ _ hq.1, Real.coe_toNNReal _ hh.le,
    mul_div_cancel₀ _ hh.ne', hpre, remote_start h z ht.2, remote_start h z le_rfl,
    Complex.ofReal_inv]
  ring

private lemma remote_right_eval {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1/8) (z : RootAux.Trip)
    (hz : X z.1 0 = 0) (hr : X z.2.2 0 = 0) {t : ℝ} (ht : t ∈ Icc (endAt h) 1) :
    (((Real.sqrt h)⁻¹ : ℝ) : ℂ) *
      (X (remote_join h z) t - X (remote_join h z) (beginAt h)) ∈
      (fun y : ℂ => tip (remote_mid h z.1) + y) '' T (remote_arms h z.2).2 (1/h) := by
  have hb : 0 ≤ endAt h := by unfold endAt beginAt; linarith only [hh]
  have hq : (t-endAt h)/h ∈ Icc (0:ℝ) (1/h) :=
    ⟨div_nonneg (sub_nonneg.mpr ht.1) hh.le, div_le_div_of_nonneg_right
      ((sub_le_self _ hb).trans ht.2) hh.le⟩
  refine ⟨_, ⟨_, hq, rfl⟩, ?_⟩
  have he := remote_after hh hh' z hz hr (sub_nonneg.mpr ht.1)
  rw [add_sub_cancel] at he
  simp only [remote_mid, remote_arms, remote_tip, X_scaleMap2 _ _ hq.1,
    X_scaleMap2 _ _ (by norm_num : (0:ℝ) ≤ 4), Real.coe_toNNReal _ hh.le,
    mul_div_cancel₀ _ hh.ne', he, Complex.ofReal_inv, mul_add, mul_comm h (4:ℝ)]

private lemma remote_subset {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1/8) (z : RootAux.Trip)
    (hz : X z.1 0 = 0) (hr : X z.2.2 0 = 0) :
    remote h (remote_join h z) ⊆ extras (remote_mid h z.1) (1/h) (remote_arms h z.2) := by
  rintro _ ⟨t,ht,rfl⟩
  rcases ht with hl | hr'
  · exact Or.inl (remote_left_eval hh z hl)
  · exact Or.inr (remote_right_eval hh hh' z hz hr hr')

theorem dp_remote {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P) (S : Stock (P.prod P)) {η : ℝ} (hη : 0 < η)
    (c : Prices) {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1/8) :
    ∀ᵐ f ∂P.prod P, wins S.K η c (localBlock h f) →
      survives S.K η c (localBlock h f) (remote h f) := by
  let μ := P.prod P
  let ν := μ.prod (μ.prod μ)
  let good := fun f => wins S.K η c (localBlock h f) →
    survives S.K η c (localBlock h f) (remote h f)
  have hzero : ∀ᵐ f ∂μ, X f 0 = 0 := ae_X_zero hB.toIsPreBrownianReal
  have hm : ∀ᵐ z ∂ν, X z.1 0 = 0 := Measure.quasiMeasurePreserving_fst.ae hzero
  have hr : ∀ᵐ z ∂ν, X z.2.2 0 = 0 :=
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae hzero)
  have hgood : ∀ᵐ z ∂ν, good (remote_join h z) := by
    filter_upwards [hm, hr, remote_trials hB S hη c hh] with z hz hz' he
    intro hw
    have hx := remote_equal hh hh' z hz
    have hs := he ((dp_wins_congr hx _ _ _).mpr hw)
    exact remote_transfer hx (remote_subset hh hh' z hz hz') hs
  have : StandardBorelSpace Ω := inferInstance
  have : StandardBorelSpace (Ω × Ω) := StandardBorelSpace.prod
  have : StandardBorelSpace RootAux.Trip := StandardBorelSpace.prod
  have hj : MeasurePreserving (remote_join h) ν μ :=
    RootAux.joined_law hB.toIsPreBrownianReal _ _
  have e := remote_outer (μ := ν) hj.measurable {f | ¬good f}
  rw [hj.map_eq] at e
  exact ae_iff.mpr (e.symm.trans (ae_iff.mp hgood))


end Conjectures.BrownianBuriedPoints.DoubleAux

noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal

namespace Conjectures.BrownianBuriedPoints.DoubleAux

open ExcursionsBrownianBase FrozenTargets FiniteContactAux AvoidanceRotationalTube

private lemma dimension_eps_pos (n : ℕ) : 0 < eps n := by
  unfold eps
  positivity

private lemma dimension_eps_zero : Tendsto eps atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private lemma dimension_power_pos (n : ℕ) : 0 < power n := by
  have h : eps n ≤ 1 := by
    unfold eps
    exact div_le_one_of_le₀ (by simp) (by positivity)
  unfold power
  linarith only [h]

private lemma dimension_loc (z : Block) : Continuous (loc z) :=
  (continuous_X z.1.1).comp continuous_fst

private lemma dimension_dst (z : Block) : Continuous (dst z) :=
  (continuous_X z.1.2).comp continuous_snd

private def dimension_error (z : Block) (p : Stamp) : ℝ :=
  dist (loc z p) (anchor z + dst z p)

private lemma dimension_cont (z : Block) : Continuous (dimension_error z) :=
  (dimension_loc z).dist (continuous_const.add (dimension_dst z))

private lemma dimension_allclosed {ι : Type} {I : Set ι} {P : Stamp → ι → Prop}
    (h : ∀ u, IsClosed {p | P p u}) : IsClosed {p | ∀ u ∈ I, P p u} := by
  have he : {p | ∀ u ∈ I, P p u} = ⋂ u ∈ I, {p | P p u} := by
    ext p
    simp only [mem_ofPred_eq, mem_iInter]
  rw [he]
  exact isClosed_iInter fun u => isClosed_iInter fun _ => h u

private lemma dimension_good {K : Set (Ω × ℝ)} (hk : IsCompact K) (η : ℝ) (z : Block) :
    IsClosed {p | goodMark K η z p} := by
  have h1 : IsClosed {p : Stamp | allowed K z.1.1 p.1} :=
    hk.isClosed.preimage (f := fun p : Stamp => (stopMap2 1 z.1.1, p.1)) (continuous_const.prodMk continuous_fst)
  have h2 : IsClosed {p : Stamp | allowed K z.1.2 p.2} :=
    hk.isClosed.preimage (f := fun p : Stamp => (stopMap2 1 z.1.2, p.2)) (continuous_const.prodMk continuous_snd)
  have h3 : IsClosed {p | ∀ u ∈ I_unit, η ≤ dist (loc z p - X z.1.1 1) (X z.2.1 u)} := by
    refine dimension_allclosed fun u => ?_
    exact isClosed_le continuous_const
      (((dimension_loc z).sub continuous_const).dist continuous_const)
  have h4 : IsClosed {p | ∀ u ∈ I_unit, η ≤ ‖dst z p + (X z.2.2 1 - X z.2.2 u)‖} := by
    refine dimension_allclosed fun u => ?_
    exact isClosed_le continuous_const ((dimension_dst z).add continuous_const).norm
  exact h1.inter (h2.inter (h3.inter h4))

private lemma dimension_away (B : Set ℂ) (d : ℝ) (z : Block) :
    IsClosed (away B d z) := by
  refine dimension_allclosed fun y => ?_
  exact isClosed_le continuous_const ((dimension_loc z).dist continuous_const)

private lemma dimension_mark_compact {μ : Measure Ω} (S : Stock μ) (η : ℝ) (z : Block) :
    IsCompact {p | goodMark S.K η z p} := by
  have hi : IsCompact (Icc (0:ℝ) 1) := isCompact_Icc
  refine (hi.prod hi).of_isClosed_subset
    (dimension_good S.compact η z) ?_
  intro p hp
  have hx := (S.valid _ _ hp.1).2.1
  have hy := (S.valid _ _ hp.2.1).2.1
  exact ⟨⟨hx.1.le, hx.2.le⟩, ⟨hy.1.le, hy.2.le⟩⟩

private def dimension_fiber (K : Set (Ω × ℝ)) (η : ℝ) (z : Block)
    (B : Set ℂ) (j : ℕ) : Set Stamp :=
  {p | goodMark K η z p} ∩ away B (eps j) z ∩ {p | closeAt 0 z p}

private lemma dimension_fiber_compact {μ : Measure Ω} (S : Stock μ) (η : ℝ)
    (z : Block) (B : Set ℂ) (j : ℕ) :
    IsCompact (dimension_fiber S.K η z B j) := by
  exact ((dimension_mark_compact S η z).inter_right (dimension_away B (eps j) z)).inter_right
    (isClosed_le (dimension_cont z) continuous_const)

private lemma dimension_cover_tail {μ : Measure Ω} (S : Stock μ) (η : ℝ)
    (z : Block) (B : Set ℂ) (j : ℕ) {U : Set ℂ} (ho : IsOpen U)
    (hu : loc z '' dimension_fiber S.K η z B j ⊆ U) :
    ∀ᶠ n in atTop, away B (eps j) z ∩ choices S.K η n z ⊆ loc z ⁻¹' U := by
  let D := {p | goodMark S.K η z p} ∩ away B (eps j) z ∩ (loc z ⁻¹' Uᶜ)
  have hk : IsCompact D :=
    ((dimension_mark_compact S η z).inter_right (dimension_away B (eps j) z)).inter_right
      (ho.isClosed_compl.preimage (dimension_loc z))
  by_cases h : D.Nonempty
  · obtain ⟨p, hp, hmin⟩ := hk.exists_isMinOn h (dimension_cont z).continuousOn
    have hpos : 0 < dimension_error z p := by
      apply lt_of_not_ge
      intro hh
      exact hp.2 (hu ⟨p, ⟨hp.1, hh⟩, rfl⟩)
    filter_upwards [dimension_eps_zero.eventually (gt_mem_nhds hpos)] with n hn
    intro q hq
    by_contra hu'
    have hq' : q ∈ D := ⟨⟨hq.2.1, hq.1⟩, hu'⟩
    exact (not_lt_of_ge (hmin hq')) (lt_of_le_of_lt hq.2.2 hn)
  · exact Eventually.of_forall fun n q hq =>
      Classical.byContradiction fun hq' => h ⟨q, ⟨hq.2.1, hq.1⟩, hq'⟩

private lemma dimension_inside {K : Set (Ω × ℝ)} (hk : IsCompact K)
    (η : ℝ) (n : ℕ) (z : Block) {T U : Set Stamp} (h : T ∩ choices K η n z ⊆ U) :
    sample K η n z T ≤ sample K η n z U := by
  have hmeas : MeasurableSet (choices K η n z) :=
    ((dimension_good hk η z).inter (isClosed_le (dimension_cont z) continuous_const)).measurableSet
  unfold sample
  rw [smul_apply, smul_apply, Measure.restrict_apply' hmeas, Measure.restrict_apply' hmeas]
  exact mul_le_mul_of_nonneg_left (measure_mono (μ := pairLaw) (subset_inter h inter_subset_right)) (bot_le)

private def dimension_pot (d : ℝ) (g : Stamp → ℂ) (m : Measure Stamp) (p : Stamp) :=
  ∫⁻ q, edist (g p) (g q) ^ (-d) ∂m

private lemma dimension_pot_meas (d : ℝ) {g : Stamp → ℂ} (hg : Continuous g)
    (m : Measure Stamp) [IsFiniteMeasure m] :
    Measurable (dimension_pot d g m) := by
  unfold dimension_pot
  apply Measurable.lintegral_prod_right
  exact (ENNReal.continuous_rpow_const (y := -d)).measurable.comp
    ((hg.measurable.comp measurable_fst).edist (hg.measurable.comp measurable_snd))

private lemma dimension_piece {g : Stamp → ℂ} (hg : Continuous g)
    {d : ℝ} (hd : 0 < d) {m : Measure Stamp} [IsFiniteMeasure m]
    (R : ℝ≥0∞) {U : Set ℂ} (hU : IsOpen U)
    {b : ℝ≥0∞} (hb : 0 < b) (hbf : b ≠ ∞) (hub : ediam U ≤ b) :
    m ((g ⁻¹' U) ∩ {p | dimension_pot d g m p < R}) ≤ b^d * R := by
  by_cases h : ((g ⁻¹' U) ∩ {p | dimension_pot d g m p < R}).Nonempty
  · obtain ⟨x, hx, hp⟩ := h
    have hl : (b ^ d)⁻¹ * m (g ⁻¹' U) ≤ dimension_pot d g m x := by
      rw [← setLIntegral_const]
      refine le_trans ?_ (setLIntegral_le_lintegral (g ⁻¹' U) _)
      refine setLIntegral_mono' (hU.measurableSet.preimage hg.measurable) ?_
      intro y hy
      rw [ENNReal.rpow_neg]
      exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow
        ((edist_le_ediam_of_mem (show g x ∈ U from hx) (show g y ∈ U from hy)).trans hub) hd.le)
    calc
      _ ≤ m (g ⁻¹' U) := measure_mono inter_subset_left
      _ = (b ^ d) * ((b ^ d)⁻¹ * m (g ⁻¹' U)) :=
        (ENNReal.mul_inv_cancel_left (ENNReal.rpow_pos hb hbf).ne'
          (ENNReal.rpow_ne_top_of_ne_zero hb.ne' hbf)).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (hl.trans (le_of_lt hp)) bot_le
  · rw [not_nonempty_iff_eq_empty.mp h, measure_empty]
    exact bot_le

private lemma dimension_bound {g : Stamp → ℂ} (hg : Continuous g)
    {d : ℝ} (hd : 0 < d) (m : Measure Stamp) [IsFiniteMeasure m]
    {R : ℝ≥0∞} (hr : R ≠ 0) (hrf : R ≠ ∞)
    {U : ℕ → Set ℂ} (hU : ∀ i, IsOpen (U i))
    {b : ℕ → ℝ≥0∞} (hb : ∀ i, 0 < b i) (hbf : ∀ i, b i ≠ ∞)
    (hub : ∀ i, ediam (U i) ≤ b i) :
    m (g ⁻¹' (⋃ i, U i)) ≤ energy d g m / R + (∑' i, b i ^ d) * R := by
  let F := dimension_pot d g m
  let W : ℕ → Set Stamp := fun i => (g ⁻¹' U i) ∩ {p | F p < R}
  have hbad : m {p | R ≤ F p} ≤ energy d g m / R :=
    meas_ge_le_lintegral_div (dimension_pot_meas d hg m).aemeasurable hr hrf
  have hs : g ⁻¹' (⋃ i, U i) ⊆ {p | R ≤ F p} ∪ ⋃ i, W i := by
    intro p hp
    rcases le_or_gt R (F p) with h | h
    · exact Or.inl h
    · obtain ⟨i, hi⟩ := mem_iUnion.mp (show g p ∈ ⋃ i, U i from hp)
      exact Or.inr (mem_iUnion.mpr ⟨i, hi, h⟩)
  refine (measure_mono hs).trans ((measure_union_le _ _).trans (add_le_add hbad ?_))
  rw [← ENNReal.tsum_mul_right]
  exact (measure_iUnion_le W).trans (tsum_le_tsum fun i =>
    dimension_piece hg hd R (hU i) (hb i) (hbf i) (hub i))

private lemma dimension_cheap {A : Set ℂ} {d : ℝ} (hd : 0 < d)
    (hz : Measure.hausdorffMeasure d A = 0) {a : ℝ≥0∞} (ha : 0 < a) :
    ∃ t : ℕ → Set ℂ, A ⊆ ⋃ i, t i ∧ (∀ i, ediam (t i) ≤ 1) ∧
      (∑' i, ediam (t i) ^ d) < a := by
  rw [Measure.hausdorffMeasure_apply] at hz
  have h : (⨅ t : ℕ → Set ℂ, ⨅ (_ : A ⊆ ⋃ n, t n),
      ⨅ (_ : ∀ n, ediam (t n) ≤ 1), ∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ d) < a :=
    (le_iSup₂_of_le (1 : ℝ≥0∞) zero_lt_one le_rfl).trans_lt (hz.trans_lt ha)
  obtain ⟨t, hs⟩ := iInf_lt_iff.mp h
  obtain ⟨ht, hs⟩ := iInf_lt_iff.mp hs
  obtain ⟨hb, hs⟩ := iInf_lt_iff.mp hs
  refine ⟨t, ht, hb, lt_of_le_of_lt (tsum_le_tsum ?_) hs⟩
  intro n
  by_cases hn : (t n).Nonempty
  · exact le_iSup_of_le hn le_rfl
  · dsimp only
    rw [not_nonempty_iff_eq_empty.mp hn, ediam_empty, ENNReal.zero_rpow_of_pos hd]
    exact bot_le

private lemma dimension_widen {b : ℝ≥0∞} (hb : b ≤ 1) {d : ℝ} (hd : 0 < d)
    {a : ℝ≥0∞} (ha : 0 < a) :
    ∃ e : ℝ≥0, 0 < e ∧ (b + 2 * (e : ℝ≥0∞))^d < b^d + a := by
  have h₁ : b ^ d ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hd.le (ne_top_of_le_ne_top ENNReal.one_ne_top hb)
  have ht : Tendsto (fun e : ℝ≥0 => (b + 2 * (e : ℝ≥0∞))^d)
      (𝓝[>] 0) (𝓝 (b^d)) := by
    have hc : Continuous (fun e : ℝ≥0 => b + 2 * (e : ℝ≥0∞)) := by
      simp only [two_mul]
      fun_prop
    have hg := (hc.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using hg.ennrpow_const d
  have he : ∀ᶠ e : ℝ≥0 in 𝓝[>] 0, 0 < e := self_mem_nhdsWithin
  exact (he.and (ht.eventually (gt_mem_nhds (ENNReal.lt_add_right h₁ ha.ne')))).exists

private lemma dimension_open {A : Set ℂ} {d : ℝ} (hd : 0 < d)
    (hz : Measure.hausdorffMeasure d A = 0) {a : ℝ≥0∞} (ha : 0 < a) :
    ∃ (U : ℕ → Set ℂ) (b : ℕ → ℝ≥0∞), A ⊆ ⋃ i, U i ∧ (∀ i, IsOpen (U i)) ∧
      (∀ i, 0 < b i) ∧ (∀ i, b i ≠ ∞) ∧ (∀ i, ediam (U i) ≤ b i) ∧
      (∑' i, b i ^ d) < a := by
  obtain ⟨t, hsub, ht, hcost⟩ := dimension_cheap hd hz (ENNReal.half_pos ha.ne')
  obtain ⟨w, hw, hw'⟩ := ENNReal.exists_pos_sum_of_countable'
    (ENNReal.half_pos ha.ne').ne' ℕ
  choose e he hc using fun i => dimension_widen (ht i) hd (hw i)
  refine ⟨fun i => thickening (e i) (t i), fun i => ediam (t i) + 2 * (e i : ℝ≥0∞),
    hsub.trans (iUnion_mono fun i => self_subset_thickening (show (0:ℝ) < e i from he i) _),
    fun _ => isOpen_thickening, ?_, ?_, fun i => ediam_thickening_le _, ?_⟩
  · intro i
    exact lt_of_lt_of_le (ENNReal.mul_pos (by norm_num : (2:ℝ≥0∞) ≠ 0)
      (ENNReal.coe_pos.mpr (he i)).ne') le_add_self
  · intro i
    exact ENNReal.add_ne_top.2 ⟨ne_top_of_le_ne_top ENNReal.one_ne_top (ht i),
      ENNReal.mul_ne_top (by norm_num) ENNReal.coe_ne_top⟩
  · have hsum : (∑' i, (ediam (t i) ^ d + w i)) < a := by
      rw [tsum_add]
      exact (ENNReal.add_lt_add hcost hw').trans_eq (ENNReal.add_halves a)
    exact (tsum_le_tsum fun i => (hc i).le).trans_lt hsum

private lemma dimension_nonzero {A : Set ℂ} {g : Stamp → ℂ} (hg : Continuous g)
    {d : ℝ} (hd : 0 < d) {m C : ℝ≥0∞} (hm : 0 < m) (hmf : m ≠ ∞) (hC : C ≠ ∞)
    (he : ∀ U : Set ℂ, IsOpen U → A ⊆ U →
      ∃ ν : Measure Stamp, IsFiniteMeasure ν ∧ m ≤ ν (g ⁻¹' U) ∧ energy d g ν ≤ C) :
    Measure.hausdorffMeasure d A ≠ 0 := by
  intro hzero
  have hh := ENNReal.half_pos hm.ne'
  have hhf : m / 2 ≠ ∞ := ENNReal.div_ne_top hmf (by norm_num)
  let R := (C+1)/(m/2)
  have hR : R ≠ 0 :=
    (ENNReal.div_pos (show C + 1 ≠ 0 by simp) hhf).ne'
  have hRf : R ≠ ∞ := ENNReal.div_ne_top
    (ENNReal.add_ne_top.2 ⟨hC, ENNReal.one_ne_top⟩) hh.ne'
  have hgain : C/R < m/2 := by
    rw [ENNReal.div_lt_iff (Or.inl hR) (Or.inl hRf)]
    unfold R
    rw [ENNReal.mul_div_cancel hh.ne' hhf]
    exact ENNReal.lt_add_right hC one_ne_zero
  obtain ⟨U, b, hsub, ho, hb, hbf, hu, hcost⟩ :=
    dimension_open hd hzero (ENNReal.div_pos hh.ne' hRf)
  obtain ⟨ν, hν, hmass, hc⟩ := he _ (isOpen_iUnion ho) hsub
  have hbound := dimension_bound hg hd ν hR hRf ho hb hbf hu
  have h₁ := (ENNReal.div_le_div_right hc R).trans_lt hgain
  have h₂ := (ENNReal.lt_div_iff_mul_lt (Or.inl hR) (Or.inl hRf)).1 hcost
  exact (lt_irrefl m) (hmass.trans_lt (hbound.trans_lt
    ((ENNReal.add_lt_add h₁ h₂).trans_eq (ENNReal.add_halves m))))

private lemma dimension_full (A : Set ℂ)
    (h : ∀ i : ℕ, Measure.hausdorffMeasure (power i) A ≠ 0) :
    dimH A = 2 := by
  refine le_antisymm ?_ ?_
  · have hu := dimH_mono (subset_univ A)
    rw [Real.dimH_univ_eq_finrank, Complex.finrank_real_complex] at hu
    simpa using hu
  · have hp : Tendsto power atTop (𝓝 2) := by
      change Tendsto (fun i => 2 - eps i) atTop (𝓝 2)
      simpa only [sub_zero] using
        (tendsto_const_nhds (x := (2:ℝ)) (f := atTop)).sub dimension_eps_zero
    have hlim : Tendsto (fun i => ENNReal.ofReal (power i)) atTop (𝓝 2) := by
      convert ENNReal.tendsto_ofReal hp using 2
      norm_num
    refine le_of_tendsto hlim (Eventually.of_forall fun i => ?_)
    have hle := le_dimH_of_hausdorffMeasure_ne_zero
      (d := ⟨power i, (dimension_power_pos i).le⟩) (s := A) (h i)
    exact (ENNReal.ofReal_coe_nnreal (p := ⟨power i, (dimension_power_pos i).le⟩)).trans_le hle

theorem dp_fiber {μ : Measure Ω} (S : Stock μ) {η : ℝ} (hη : 0 < η)
    {c : Prices} {z : Block} {B : Set ℂ} (hs : survives S.K η c z B) :
    ∃ A : Set ℂ, IsCompact A ∧ dimH A = 2 ∧
      ∀ x ∈ A, x ∉ B ∧ ∃ p : Stamp, goodMark S.K η z p ∧ closeAt 0 z p ∧ loc z p = x := by
  obtain ⟨j, hfreq⟩ := hs
  let A := loc z '' dimension_fiber S.K η z B j
  have ha := ENNReal.half_pos c.ha.ne'
  have haf : c.a/2 ≠ ∞ := ENNReal.div_ne_top (ne_top_of_le_ne_top c.hb c.ab) (by norm_num)
  refine ⟨A, (dimension_fiber_compact S η z B j).image (dimension_loc z), ?_, ?_⟩
  · refine dimension_full A fun i => dimension_nonzero
      (dimension_loc z) (dimension_power_pos i) ha haf (c.finite i) ?_
    intro U ho hu
    obtain ⟨n, ⟨hwin, hmass⟩, hsub⟩ :=
      (hfreq.and_eventually (dimension_cover_tail S η z B j ho hu)).exists
    have hf : IsFiniteMeasure (sample S.K η n z) :=
      (isFiniteMeasure_iff _).mpr (hwin.2.1.trans_lt (lt_top_iff_ne_top.mpr c.hb))
    exact ⟨_, hf, hmass.trans (dimension_inside S.compact η n z hsub), hwin.2.2 i⟩
  · rintro x ⟨p, hp, rfl⟩
    refine ⟨?_, p, hp.1.1, hp.2, rfl⟩
    intro h
    have hpos := lt_min hη (dimension_eps_pos j)
    have hdist := (min_le_right η (eps j)).trans (hp.1.2 (loc z p) h)
    rw [dist_self] at hdist
    exact (not_lt_of_ge hdist) hpos


end Conjectures.BrownianBuriedPoints.DoubleAux

noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal

namespace Conjectures.BrownianBuriedPoints.DoubleAux

open ExcursionsBrownianBase FrozenTargets FiniteContactAux AvoidanceRotationalTube

private def germStart (r : ℝ≥0) : ℝ≥0 := ((1-(r:ℝ))/2).toNNReal
private def germDelay (r : ℝ≥0) (h : ℝ) : ℝ≥0 := (((r:ℝ)-h)/2).toNNReal

private lemma germ_start_cont : Continuous germStart := by
  unfold germStart
  fun_prop

private lemma germ_join {r : ℝ≥0} (z : RootAux.Trip) (hz : X z.1 0 = 0)
    {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ (r:ℝ)) :
    X (RootAux.joinMap (germStart r) r z) ((germStart r : ℝ)+u) =
      X z.2.1 (germStart r) + X z.1 u := by
  have he : X (paste r z.1 z.2.2) 0 = 0 := (X_paste_before r.coe_nonneg _ _).trans hz
  change X (paste (germStart r) z.2.1 (paste r z.1 z.2.2)) _ = _
  rw [X_paste_after hu _ _ he, X_paste_before hu']

private lemma germ_local {r : ℝ≥0} (hr : (r:ℝ) < 1) {h : ℝ}
    (hh : 0 < h) (hh' : h < (r:ℝ) / 8) (z : RootAux.Trip) (hz : X z.1 0 = 0) :
    EqOn (X (localPath h (RootAux.joinMap (germStart r) r z)))
      (X (scaleMap2 h.toNNReal (shiftMap2 (germDelay r h) z.1))) (Icc (0:ℝ) 4) := by
  rintro t ⟨ht,ht'⟩
  have hg : (germStart r : ℝ) = (1-(r:ℝ))/2 := Real.coe_toNNReal _ (by linarith)
  have hd : (germDelay r h : ℝ) = ((r:ℝ)-h)/2 := Real.coe_toNNReal _ (by linarith)
  have ha : ((beginAt h).toNNReal:ℝ) =
      (germStart r:ℝ) + (germDelay r h:ℝ) := by
    rw [beginAt, Real.coe_toNNReal _ (by linarith),hg,hd]
    ring
  have hvt : 0 ≤ (h.toNNReal : ℝ)*t := mul_nonneg h.toNNReal.coe_nonneg ht
  have hv : 0 ≤ (germDelay r h:ℝ) + (h.toNNReal : ℝ)*t := add_nonneg (germDelay r h).coe_nonneg hvt
  have hv' : (germDelay r h:ℝ) + (h.toNNReal : ℝ)*t ≤ (r:ℝ) := by
    rw [hd,Real.coe_toNNReal _ hh.le]
    linarith only [mul_le_mul_of_nonneg_left ht' hh.le,hh',hh]
  rw [localPath, X_scaleMap2 _ _ ht, X_scaleMap2 _ _ ht, X_shiftMap2 _ _ hvt,
    X_shiftMap2 _ _ hvt, ha, add_assoc, germ_join z hz hv hv',
    germ_join z hz (germDelay r h).coe_nonneg ((le_add_of_nonneg_right hvt).trans hv'), add_sub_add_left_eq_sub]

private lemma germ_fixed {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P) {K : Set (Ω × ℝ)} (hk : IsCompact K)
    (η : ℝ) (c : Prices) (hp : 0 < (P.prod P) {f | wins K η c (block f)})
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ f ∂P.prod P, ∃ h : ℚ, (0:ℝ) < h ∧ (h:ℝ) ≤ 1/8 ∧ 4*(h:ℝ) < δ ∧
      wins K η c (localBlock h f) := by
  let A := {f : Ω | wins K η c (block f)}
  have hm : MeasurableSet A := dp_block_meas (dp_wins_meas hk η c)
  let D := {f : Ω | ¬ ∃ h : ℚ, (0:ℝ) < h ∧ (h:ℝ) ≤ 1/8 ∧ 4*(h:ℝ) < δ ∧
      wins K η c (localBlock h f)}
  have hb := hB.toIsPreBrownianReal
  change (P.prod P) D = 0
  refine RootAux.small_window hb germ_start_cont D hp ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (show (0:ℝ≥0) < 1 from zero_lt_one))] with r hr hr'
  have hr0 : 0 < (r:ℝ) := hr
  have hr1 : (r:ℝ) < 1 := hr'
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (lt_min (div_pos hr0 (by norm_num : (0:ℝ)<8))
    (div_pos hδ (by norm_num : (0:ℝ)<4)))
  have hq1 := hq'.trans_le (min_le_left _ _)
  have hq2 := hq'.trans_le (min_le_right _ _)
  let d := germDelay r q
  let G := scaleMap2 (q:ℝ).toNNReal ∘ shiftMap2 d
  have hG : MeasurePreserving G (P.prod P) (P.prod P) :=
    (measurePreserving_scaleMap2 hb (Real.toNNReal_pos.mpr hq).ne').comp
      (measurePreserving_shiftMap2 hb d)
  let S := {f : Ω | X f 0 = 0}
  have hS : MeasurableSet S := measurableSet_eq_fun (measurable_X_eval 0) measurable_const
  refine ⟨S ∩ G ⁻¹' A,hS.inter (hG.measurable hm),?_,?_⟩
  · have he : S ∩ G ⁻¹' A =ᵐ[P.prod P] G ⁻¹' A := by
      filter_upwards [ae_X_zero hb] with f hf
      exact ⟨fun h => h.2,fun h => ⟨hf,h⟩⟩
    rw [measure_congr he,hG.measure_preimage hm.nullMeasurableSet]
  · intro z hz hfail
    refine hfail ⟨q,hq,by linarith only [hq1,hr1],by linarith only [hq2],?_⟩
    exact (dp_wins_congr (germ_local hr1 hq hq1 z hz.1) K η c).mpr hz.2

theorem dp_germ {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P) {K : Set (Ω × ℝ)} (hk : IsCompact K) (η : ℝ) (c : Prices)
    (hp : 0 < (P.prod P) {f | wins K η c (block f)}) :
    ∀ᵐ f ∂P.prod P, ∀ δ : ℝ, 0 < δ →
      ∃ h : ℚ, (0:ℝ) < h ∧ (h:ℝ) ≤ 1/8 ∧ 4*(h:ℝ) < δ ∧
        wins K η c (localBlock h f) := by
  have hall : ∀ᵐ f ∂P.prod P, ∀ q : ℚ, (0:ℝ) < q → ∃ h : ℚ,
      (0:ℝ) < h ∧ (h:ℝ) ≤ 1/8 ∧ 4*(h:ℝ) < (q:ℝ) ∧ wins K η c (localBlock h f) := by
    refine ae_all_iff.mpr fun q => ?_
    by_cases hq : (0:ℝ) < q
    · exact (germ_fixed hB hk η c hp hq).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (hq h).elim
  filter_upwards [hall] with f hf
  intro δ hδ
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hδ
  obtain ⟨h,hh,hu,hn,hw⟩ := hf q hq
  exact ⟨h,hh,hu,hn.trans hq',hw⟩


end Conjectures.BrownianBuriedPoints.DoubleAux
