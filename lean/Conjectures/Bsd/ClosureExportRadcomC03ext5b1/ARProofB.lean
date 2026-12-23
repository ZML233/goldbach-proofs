import Conjectures.Bsd.ClosureExportRadcomC03ext5a
import Conjectures.Bsd.ClosureExportRadcomC03ext5b1.ARProofA

/-
C03 extension 5b1 (Flag proof stack): source HeckeWeil/AR proof files,
ShaFiniteness/Flags/Canon/* and Canonical (FrameFlags.has + FlagTheory instance).
Part of the genuine Flag stack; built over verified C03ext5a.
-/

noncomputable section

open Filter Topology Set MeasureTheory
open scoped Topology unitInterval ENNReal NNReal BigOperators

noncomputable section
namespace Conjectures.Bsd.SeedC03.HeckeWeil.AR

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace Strike

variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {s t u : ℝ}

lemma payoff (hμ : Integrable (fun x => x) μ) (s : ℝ) :
    Integrable (fun x => max (x - s) 0) μ :=
  (hμ.sub (integrable_const s)).sup (integrable_const 0)

lemma nonneg (μ : Measure ℝ) (s : ℝ) : 0 ≤ strike μ s :=
  integral_nonneg fun _ => le_max_right ..

lemma ae_le_iff (hμ : Integrable (fun x => x) μ) (s : ℝ) :
    strike μ s = 0 ↔ ∀ᵐ x ∂μ, x ≤ s := by
  rw [strike, integral_eq_zero_iff_of_nonneg (f := fun x => max (x - s) 0)
    (fun _ => le_max_right ..) (payoff hμ _)]
  exact eventually_congr (.of_forall fun _ => max_eq_right_iff.trans sub_nonpos)

/-- Call spread payoff. -/
def spread (s t x : ℝ) := max (x - s) 0 - max (x - t) 0

lemma abs_spread (s t x : ℝ) : |spread s t x| ≤ |t - s| :=
  (abs_max_sub_max_le_abs ..).trans_eq (congrArg abs (by abel))

lemma spread_nonneg (h : s ≤ t) (x : ℝ) : 0 ≤ spread s t x :=
  sub_nonneg.mpr (max_le_max (sub_le_sub_left h x) le_rfl)

lemma spread_eq_zero (h : s ≤ t) {x : ℝ} (hx : x ≤ s) : spread s t x = 0 := by
  rw [spread, max_eq_right (sub_nonpos.mpr hx),
    max_eq_right (sub_nonpos.mpr (hx.trans h)), sub_self]

lemma spread_eq_sub (h : s ≤ t) {x : ℝ} (hx : t ≤ x) : spread s t x = t - s := by
  rw [spread, max_eq_left (sub_nonneg.mpr (h.trans hx)), max_eq_left (sub_nonneg.mpr hx)]
  abel

lemma spread_int (s t : ℝ) : Integrable (spread s t) μ :=
  .of_bound (by unfold spread; fun_prop) _ (.of_forall fun x =>
    by rw [Real.norm_eq_abs]; exact abs_spread s t x)

lemma strike_sub (hμ : Integrable (fun x => x) μ) (s t : ℝ) :
    strike μ s - strike μ t = ∫ x, spread s t x ∂μ :=
  (integral_sub (payoff hμ _) (payoff hμ _)).symm

lemma spread_bounds (h : s ≤ t) :
    (∫ x, spread s t x ∂μ) ∈ Icc (μ.real (Ici t) * (t - s)) (μ.real (Ioi s) * (t - s)) := by
  constructor
  · rw [← smul_eq_mul, ← integral_indicator_const _ measurableSet_Ici]
    apply integral_mono ((integrable_const _).indicator measurableSet_Ici) (spread_int ..)
    intro x
    rw [indicator_apply]
    split_ifs with hx
    · exact (spread_eq_sub h hx).ge
    · exact spread_nonneg h x
  · rw [← smul_eq_mul, ← integral_indicator_const _ measurableSet_Ioi]
    apply integral_mono (spread_int ..) ((integrable_const _).indicator measurableSet_Ioi)
    intro x
    rw [indicator_apply]
    split_ifs with hx
    · exact (le_abs_self _).trans ((abs_spread ..).trans_eq (abs_of_nonneg (sub_nonneg.mpr h)))
    · exact (spread_eq_zero h (not_lt.mp hx)).le

lemma secant (hμ : Integrable (fun t => t) μ) (h : s < t) :
    (strike μ s - strike μ t) / (t - s) ∈ Icc (μ.real (Ici t)) (μ.real (Ioi s)) := by
  rw [strike_sub hμ, mem_Icc, le_div_iff₀ (sub_pos.mpr h), div_le_iff₀ (sub_pos.mpr h)]
  exact spread_bounds h.le

/-- Left derivative up to sign: closed tail mass. -/
lemma slope_left (hμ : Integrable (fun x => x) μ) (t : ℝ) :
    Tendsto (fun s => (strike μ s - strike μ t) / (t - s)) (𝓝[<] t)
      (𝓝 (μ.real (Ici t))) := by
  rw [show μ.real (Ici t) = ∫ x, (Ici t).indicator (fun _ => (1 : ℝ)) x ∂μ from
    by rw [integral_indicator_const _ measurableSet_Ici, smul_eq_mul, mul_one]]
  simp only [strike_sub hμ, ← integral_div]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (.of_forall fun s => ((spread_int ..).div_const _).1) _ (integrable_const _)
  · apply Eventually.of_forall
    intro x
    apply tendsto_const_nhds.congr'
    rcases lt_or_ge x t with h | h
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h)] with s hs hs'
      rw [indicator_of_notMem (mt mem_Ici.mp h.not_ge), spread_eq_zero
        (le_of_lt hs) (le_of_lt hs'), zero_div]
    · filter_upwards [self_mem_nhdsWithin] with s hs
      rw [indicator_of_mem (mem_Ici.mpr h), spread_eq_sub (le_of_lt hs) h,
        div_self (sub_pos.mpr hs).ne']
  · filter_upwards [self_mem_nhdsWithin] with s hs
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_div, div_le_one (abs_pos.mpr (sub_pos.mpr hs).ne')]
    exact abs_spread ..

lemma ext (hμ : Integrable (fun t => t) μ) (hν : Integrable (fun t => t) ν)
    (h : ∀ s, strike μ s = strike ν s) :
    μ = ν := by
  apply Measure.ext_of_Ici
  intro t
  rw [← ofReal_measureReal (μ := μ), ← ofReal_measureReal (μ := ν)]
  congr 1
  apply tendsto_nhds_unique (slope_left hμ _)
  simpa only [h] using slope_left hν t

lemma continuous (hμ : Integrable (fun t => t) μ) : Continuous (strike μ) := by
  apply LipschitzWith.continuous (K := ⟨μ.real univ, measureReal_nonneg⟩)
  apply LipschitzWith.of_dist_le_mul
  intro s t
  rw [Real.dist_eq, Real.dist_eq, strike_sub hμ, ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ x, ‖spread s t x‖ ∂μ := norm_integral_le_integral_norm ..
    _ ≤ ∫ _x, |t - s| ∂μ := integral_mono (spread_int ..).norm (integrable_const _)
      (fun x => (Real.norm_eq_abs _).trans_le (abs_spread ..))
    _ = _ := by rw [integral_const, abs_sub_comm]; rfl

omit [IsFiniteMeasure μ] in
lemma strike_map {f : ℝ → ℝ} (hf : Measurable f) (s : ℝ) :
    strike (μ.map f) s = ∫ x, max (f x - s) 0 ∂μ :=
  integral_map hf.aemeasurable (by fun_prop)

omit [IsFiniteMeasure μ] in
lemma int_map {f : ℝ → ℝ} (hf : Integrable f μ) :
    Integrable (fun x => x) (μ.map f) :=
  (integrable_map_measure (by fun_prop) hf.aemeasurable).mpr hf

/-- Reflected image. -/
abbrev rev (μ : Measure ℝ) : Measure ℝ := μ.map (fun x => -x)

omit [IsFiniteMeasure μ] in
lemma rev_int (hμ : Integrable (fun x => x) μ) : Integrable (fun x => x) (rev μ) :=
  int_map hμ.neg

lemma put (hμ : Integrable (fun x => x) μ) (s : ℝ) :
    Integrable (fun x => max (-x - s) 0) μ :=
  (hμ.neg.sub (integrable_const s)).sup (integrable_const 0)

lemma put_call (hμ : Integrable (fun x => x) μ) (s : ℝ) :
    strike μ s - strike (rev μ) (-s) = (∫ x, x ∂μ) - μ.real univ * s := by
  rw [strike_map measurable_neg, strike, ← integral_sub (payoff hμ _) (put hμ _),
    ← smul_eq_mul, ← integral_const, ← integral_sub hμ (integrable_const _)]
  apply integral_congr_ae
  filter_upwards with x
  grind

lemma abs_moment (hμ : Integrable (fun x => x) μ) :
    (∫ x, |x| ∂μ) = strike μ 0 + strike (rev μ) 0 := by
  rw [strike_map measurable_neg, strike, ← integral_add (payoff hμ _) (put hμ _)]
  apply integral_congr_ae
  filter_upwards with x
  grind

/-- Twice the symmetrized price; integral over positive strikes gives quadratic moment. -/
def both (μ : Measure ℝ) (s : ℝ) := 2 * (strike μ s + strike (rev μ) s)

lemma both_cont (hμ : Integrable (fun x => x) μ) : Continuous (both μ) :=
  continuous_const.mul ((continuous hμ).add (continuous (rev_int hμ)))

lemma both_nonneg (μ : Measure ℝ) (s : ℝ) : 0 ≤ both μ s :=
  mul_nonneg (by norm_num) (add_nonneg (nonneg ..) (nonneg ..))

lemma triangle_int (x : ℝ) :
    (∫⁻ s in Ioi 0, ENNReal.ofReal (2 * (|x| - s))) = ENNReal.ofReal (x ^ 2) := by
  calc
    _ = ∫⁻ s in Ioi 0,
        (Ioc 0 |x|).indicator (fun y => ENNReal.ofReal (2 * (|x| - y))) s := by
          apply lintegral_congr_ae
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
          rw [indicator_apply]
          split_ifs with h
          · rfl
          · have : |x| < s := lt_of_not_ge fun he => h ⟨hs, he⟩
            exact ENNReal.ofReal_of_nonpos (by linarith)
    _ = ENNReal.ofReal (∫ s in Ioc 0 |x|, 2 * (|x| - s)) := by
      rw [lintegral_indicator measurableSet_Ioc,
        Measure.restrict_restrict_of_subset Ioc_subset_Ioi_self]
      symm
      apply ofReal_integral_eq_lintegral_ofReal
      · exact Continuous.integrableOn_Ioc (by fun_prop)
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        exact mul_nonneg (by norm_num) (sub_nonneg.mpr hs.2)
    _ = _ := by
      rw [← intervalIntegral.integral_of_le (abs_nonneg x),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_sub,
        intervalIntegral.integral_const, smul_eq_mul, integral_id]
      · congr 1
        linarith [sq_abs x]
      · exact continuous_const.intervalIntegrable ..
      · exact continuous_id.intervalIntegrable ..

lemma both_ennreal (hμ : Integrable (fun x => x) μ) (hs : 0 ≤ s) :
    ENNReal.ofReal (both μ s) = ∫⁻ x, ENNReal.ofReal (2 * (|x| - s)) ∂μ := by
  rw [both, strike_map measurable_neg, strike,
    ← integral_add (payoff hμ _) (put hμ _), ← integral_const_mul,
    ofReal_integral_eq_lintegral_ofReal]
  · apply lintegral_congr
    intro x
    rcases le_total s |x| with h | h
    · congr 1
      grind
    · rw [ENNReal.ofReal_of_nonpos, ENNReal.ofReal_of_nonpos] <;> grind
  · exact ((payoff hμ _).add (put hμ _)).const_mul _
  · exact .of_forall fun _ => mul_nonneg (by norm_num) (add_nonneg
      (le_max_right ..) (le_max_right ..))

/-- Area formula (unnormalized). -/
lemma sq_ennreal (hμ : Integrable (fun x => x) μ) :
    (∫⁻ s in Ioi 0, ENNReal.ofReal (both μ s)) =
      ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂μ := by
  simp only [← triangle_int]
  rw [lintegral_lintegral_swap (by unfold Function.uncurry; fun_prop)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  exact both_ennreal hμ (le_of_lt hs)

lemma sq_integrable_iff (hμ : Integrable (fun x => x) μ) :
    Integrable (fun x => x ^ 2) μ ↔ IntegrableOn (both μ) (Ioi 0) := by
  have e : HasFiniteIntegral (fun x => x ^ 2) μ ↔
      HasFiniteIntegral (both μ) (volume.restrict (Ioi 0)) := by
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ => sq_nonneg _),
      hasFiniteIntegral_iff_ofReal (.of_forall (both_nonneg μ)), sq_ennreal hμ]
  exact ⟨fun h => ⟨(both_cont hμ).aestronglyMeasurable, e.mp h.2⟩,
    fun h => ⟨by fun_prop, e.mpr h.2⟩⟩

lemma of_sq (hμ : Integrable (fun x => x ^ 2) μ) : Integrable (fun x => x) μ := by
  apply (hμ.add (integrable_const 1)).mono' (by fun_prop)
  filter_upwards with x
  change ‖x‖ ≤ x ^ 2 + 1
  rw [Real.norm_eq_abs]
  nlinarith [sq_abs x, sq_nonneg (|x| - 1)]

lemma both_integrable (hμ : Integrable (fun x => x ^ 2) μ) :
    IntegrableOn (both μ) (Ioi 0) := (sq_integrable_iff (of_sq hμ)).mp hμ

lemma sq_integral (hμ : Integrable (fun x => x ^ 2) μ) :
    (∫ x, x ^ 2 ∂μ) = ∫ s in Ioi 0, both μ s := by
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun x => sq_nonneg x) hμ.1,
    integral_eq_lintegral_of_nonneg_ae (.of_forall (both_nonneg μ)) (both_integrable hμ).1,
    sq_ennreal (of_sq hμ)]

/-- Strict quadratic superiority unless laws coincide. -/
lemma dominance (hμ : Integrable (fun t => t ^ 2) μ) (hν : Integrable (fun t => t ^ 2) ν)
    (h₀ : μ.real univ = ν.real univ) (h₁ : (∫ t, t ∂μ) = ∫ t, t ∂ν)
    (h : ∀ s, strike μ s ≤ strike ν s) :
    μ = ν ∨ (∫ t, t ^ 2 ∂μ) < ∫ t, t ^ 2 ∂ν := by
  have hm := of_sq hμ
  have hn := of_sq hν
  have id (s : ℝ) : both ν s - both μ s =
      2 * ((strike ν s - strike μ s) + (strike ν (-s) - strike μ (-s))) := by
    have e := put_call hm (-s)
    have f := put_call hn (-s)
    rw [h₀, h₁] at e
    rw [neg_neg] at e f
    unfold both
    linarith
  have hg : both μ ≤ both ν := fun s => by linarith [id s, h s, h (-s)]
  rw [sq_integral hμ, sq_integral hν]
  have p := both_integrable hμ
  have q := both_integrable hν
  refine (integral_mono p q hg).eq_or_lt.imp_left fun e => ?_
  have e' := Measure.eqOn_open_of_ae_eq
    ((integral_eq_iff_of_ae_le p q (.of_forall hg)).mp e) isOpen_Ioi
    (both_cont hm).continuousOn (both_cont hn).continuousOn
  have E := e'.closure (both_cont hm) (both_cont hn)
  rw [closure_Ioi] at E
  refine ext hm hn fun s => ?_
  rcases le_total 0 s with r | r
  · linarith [id s, E (mem_Ici.mpr r), h s, h (-s)]
  · have g := id (-s)
    rw [neg_neg] at g
    linarith [E (mem_Ici.mpr (neg_nonneg.mpr r)), h s, h (-s)]

end Strike

lemma strikeAPI : StrikeAPI where
  strike_ext := Strike.ext
  strike_secant h _ _ := Strike.secant h
  strike_dominance := Strike.dominance

end Conjectures.Bsd.SeedC03.HeckeWeil.AR

noncomputable section
namespace Conjectures.Bsd.SeedC03.HeckeWeil.AR

open Set Filter MeasureTheory
open scoped ENNReal Topology

open Strike

/-- Increment formula for the price `C`, via spread payoffs (thus not needing
prior integrability of the coordinate). -/
def Tracks (μ : Measure ℝ) (C : ℝ → ℝ) : Prop :=
  ∀ s t : ℝ, s < t → C s - C t = ∫ x, spread s t x ∂μ

namespace Tracks

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {C D : ℝ → ℝ} {m s t : ℝ}

lemma reverse (h : Tracks μ C)
    (he : ∀ s, C s - D (-s) = m - μ.real univ * s) :
    Tracks (rev μ) D := by
  intro s t hst
  rw [integral_map measurable_neg.aemeasurable (spread_int ..).1]
  have e : (fun x => spread s t (-x)) = fun x => (t - s) - spread (-t) (-s) x := by
    ext x
    unfold spread
    grind
  rw [e, integral_sub (integrable_const _) (spread_int ..), integral_const,
    ← h _ _ (neg_lt_neg hst), smul_eq_mul]
  have hs := he (-s)
  have ht := he (-t)
  rw [neg_neg] at hs ht
  linarith

/-- Recover integrability of the payoff and exact price by monotone convergence. -/
lemma payoff (h : Tracks μ C) (hc : 0 ≤ C) (ht : Tendsto C atTop (𝓝 0)) (s : ℝ) :
    Integrable (fun x => max (x - s) 0) μ ∧ strike μ s = C s := by
  have e : (∫⁻ x, ENNReal.ofReal (max (x - s) 0) ∂μ) = ENNReal.ofReal (C s) := by
    have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (C s - C n))
        atTop (𝓝 (ENNReal.ofReal (C s))) := by
      simpa [Function.comp_def] using
        ENNReal.tendsto_ofReal ((ht.comp tendsto_natCast_atTop_atTop).const_sub (C s))
    refine tendsto_nhds_unique_of_eventuallyEq
      (lintegral_tendsto_of_tendsto_of_monotone
        (f := fun n x => ENNReal.ofReal (spread s n x))
        (fun n => (spread_int ..).aemeasurable.ennreal_ofReal)
        (.of_forall fun x i j hij => ENNReal.ofReal_le_ofReal (sub_le_sub le_rfl
          (max_le_max (sub_le_sub_left (Nat.cast_le.mpr hij) x) le_rfl)))
        (.of_forall fun x => tendsto_const_nhds.congr' ?_)) hlim ?_
    · filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop x)] with n hn
      rw [spread, max_eq_right (sub_nonpos.mpr hn), sub_zero]
    · filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop s)] with n hn
      rw [h _ _ hn, ofReal_integral_eq_lintegral_ofReal (spread_int ..)
        (.of_forall (spread_nonneg hn.le))]
  have hp : 0 ≤ᵐ[μ] fun x => max (x - s) 0 := .of_forall fun _ => le_max_right ..
  have hm : AEStronglyMeasurable (fun x => max (x - s) 0) μ := by fun_prop
  refine ⟨⟨hm, (hasFiniteIntegral_iff_ofReal hp).mpr (e.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [strike, integral_eq_lintegral_of_nonneg_ae hp hm, e, ENNReal.toReal_ofReal (hc s)]

/-- A telescoping secant test, by iterative error-halving. -/
lemma unique {G V : ℝ → ℝ}
    (h : ∀ s t, s < t → |G s - G t| ≤ (V s - V t) * (t - s))
    (hst : s < t) :
    G s = G t := by
  have k (n : ℕ) (a b : ℝ) (hab : a < b) :
      |G a - G b| ≤ (1 / 2 : ℝ) ^ n * ((V a - V b) * (b - a)) := by
    induction n generalizing a b with
    | zero => simpa using h a b hab
    | succ n ih =>
      calc
        _ ≤ |G a - G ((a + b) / 2)| + |G ((a + b) / 2) - G b| := abs_sub_le ..
        _ ≤ _ := (add_le_add (ih a _ (by linarith)) (ih _ b (by linarith))).trans_eq
          (by rw [pow_succ]; ring)
  have hm := ge_of_tendsto' ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_const _)
    (fun n => k n s t hst)
  simpa [sub_eq_zero] using hm

/-- By telescoping, matching secant bounds give identical increments. -/
lemma of_bounds (h : ∀ s t, s < t → (C s - C t) / (t - s) ∈
    Icc (μ.real (Ioi t)) (μ.real (Ioi s))) :
    Tracks μ C := by
  let G (s : ℝ) := C s - ∫ x, spread s 0 x ∂μ
  have sub (s t : ℝ) : G s - G t = (C s - C t) - ∫ x, spread s t x ∂μ := by
    rw [show spread s t = fun x => spread s 0 x - spread t 0 x from by
      ext; unfold spread; ring, integral_sub (spread_int ..) (spread_int ..)]
    unfold G
    ring
  intro s t hst
  rw [← sub_eq_zero, ← sub, sub_eq_zero]
  apply unique (V := fun s => μ.real (Ioi s)) _ hst
  intro a b hab
  rw [sub]
  have hp := sub_pos.mpr hab
  have hk := h a b hab
  rw [mem_Icc, le_div_iff₀ hp, div_le_iff₀ hp] at hk
  obtain ⟨lo, hi⟩ := spread_bounds (μ := μ) hab.le
  have e : μ.real (Ioi b) * (b - a) ≤ μ.real (Ici b) * (b - a) :=
    mul_le_mul_of_nonneg_right (measureReal_mono Ioi_subset_Ici_self) hp.le
  rw [abs_le]
  constructor <;> linarith [hk.1, hk.2]

end Tracks

/-- Sufficient conditions for the existence of a law of mass `R`, first moment `m`,
with `strike` equal to `C`, and for its reflection equal to `D`. -/
structure PricePair (C D : ℝ → ℝ) (R m : ℝ) : Prop where
  rate : 0 ≤ R
  call_nonneg : 0 ≤ C
  put_nonneg : 0 ≤ D
  anti_call : Antitone C
  anti_put : Antitone D
  parity (s : ℝ) : C s - D (-s) = m - R * s
  cont : Continuous C
  convex : ConvexOn ℝ univ C
  call_tail : Tendsto C atTop (𝓝 0)
  put_tail : Tendsto D atTop (𝓝 0)

namespace PricePair

/-- Minimizer at tilt `r`, for use on the open interval from 0 to `R`. -/
def quant (C : ℝ → ℝ) (r : ℝ) : ℝ :=
  Classical.epsilon fun x => ∀ y, C x + r * x ≤ C y + r * y

def secant (C : ℝ → ℝ) (s t : ℝ) := (C s - C t) / (t - s)

/-- Distribution of minimizers. -/
def law (C : ℝ → ℝ) (R : ℝ) : Measure ℝ :=
  (volume.restrict (Ioo 0 R)).map (quant C)

variable {C D : ℝ → ℝ} {R m r s t : ℝ}

instance : IsFiniteMeasure (law C R) := by unfold law; infer_instance

variable (h : PricePair C D R m)
include h

lemma quant_min (hr : r ∈ Ioo 0 R) :
    ∀ y, C (quant C r) + r * quant C r ≤ C y + r * y := by
  refine Classical.epsilon_spec (p := fun x => ∀ y, C x + r * x ≤ C y + r * y) ?_
  apply (h.cont.add (continuous_const.mul continuous_id')).exists_forall_le' 0
  simp only [Pi.add_apply, Pi.mul_apply]
  rw [cocompact_eq_atBot_atTop, eventually_sup]
  constructor
  · filter_upwards [eventually_le_atBot ((m - C 0) / (R - r))] with x hx
    have hp : 0 ≤ D (-x) := h.put_nonneg _
    linarith [(le_div_iff₀ (sub_pos.mpr hr.2)).mp hx, h.parity x]
  · filter_upwards [eventually_ge_atTop (C 0 / r)] with x hx
    have hp : 0 ≤ C x := h.call_nonneg _
    linarith [(div_le_iff₀ hr.1).mp hx]

lemma quant_anti : AntitoneOn (quant C) (Ioo 0 R) := by
  intro a ha b hb hab
  rcases hab.eq_or_lt with rfl | hlt
  · exact le_rfl
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hlt)
  linarith [h.quant_min ha (quant C b), h.quant_min hb (quant C a)]

lemma quant_meas : AEMeasurable (quant C) (volume.restrict (Ioo 0 R)) := by
  apply aemeasurable_restrict_of_measurable_subtype measurableSet_Ioo
  apply Antitone.measurable
  exact fun a b hab => h.quant_anti a.2 b.2 hab

lemma law_apply {s : Set ℝ} (hs : MeasurableSet s) :
    law C R s = volume (quant C ⁻¹' s ∩ Ioo 0 R) := by
  rw [law, Measure.map_apply_of_aemeasurable h.quant_meas hs,
    Measure.restrict_apply' measurableSet_Ioo]

lemma mass : (law C R).real univ = R := by
  rw [Measure.real, h.law_apply MeasurableSet.univ, preimage_univ, univ_inter,
    Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal h.rate]

lemma secant_mem (hst : s < t) : secant C s t ∈ Icc 0 R := by
  rw [secant, mem_Icc, le_div_iff₀ (sub_pos.mpr hst), div_le_iff₀ (sub_pos.mpr hst)]
  constructor
  · linarith [h.anti_call hst.le]
  · linarith [h.parity s, h.parity t, h.anti_put (neg_le_neg hst.le)]

lemma secant_adj {u : ℝ} (hst : s < t) (htu : t < u) : secant C t u ≤ secant C s t := by
  unfold secant
  rw [← neg_sub (C u), ← neg_sub (C t) (C s), neg_div, neg_div, neg_le_neg_iff]
  exact h.convex.slope_mono_adjacent trivial trivial hst htu

lemma secant_hi (hst : s < t) (hr : r ∈ Ioo 0 R) (hq : quant C r ≤ s) :
    secant C s t ≤ r := by
  rcases hq.eq_or_lt with rfl | hlt
  · rw [secant, div_le_iff₀ (sub_pos.mpr hst)]
    linarith [h.quant_min hr t]
  · refine (h.secant_adj hlt hst).trans ?_
    rw [secant, div_le_iff₀ (sub_pos.mpr hlt)]
    linarith [h.quant_min hr s]

lemma secant_lo (hst : s < t) (hr : r ∈ Ioo 0 R) (hq : t < quant C r) :
    r ≤ secant C s t := by
  refine le_trans ?_ (h.secant_adj hst hq)
  rw [secant, le_div_iff₀ (sub_pos.mpr hq)]
  linarith [h.quant_min hr t]

/-- Secant bounds vs. quantiles imply matching secant bounds as in `Tracks.of_bounds`. -/
lemma tracks : Tracks (law C R) C := by
  apply Tracks.of_bounds
  intro s t hst
  let p := secant C s t
  have hp : p ∈ Icc 0 R := h.secant_mem hst
  constructor
  · have g : law C R (Ioi t) ≤ ENNReal.ofReal p := by
      rw [h.law_apply measurableSet_Ioi,
        ← show volume (Ioc 0 p) = ENNReal.ofReal p from by rw [Real.volume_Ioc, sub_zero]]
      exact measure_mono fun r hr => ⟨hr.2.1, h.secant_lo hst hr.2 hr.1⟩
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top g).trans_eq (ENNReal.toReal_ofReal hp.1)
  · have g : ENNReal.ofReal p ≤ law C R (Ioi s) := by
      rw [h.law_apply measurableSet_Ioi,
        ← show volume (Ioo 0 p) = ENNReal.ofReal p from by rw [Real.volume_Ioo, sub_zero]]
      apply measure_mono
      intro r hr
      have he : r ∈ Ioo 0 R := ⟨hr.1, hr.2.trans_le hp.2⟩
      exact ⟨lt_of_not_ge fun hn => hr.2.not_ge (h.secant_hi hst he hn), he⟩
    exact (ENNReal.toReal_ofReal hp.1).symm.trans_le (ENNReal.toReal_mono (measure_ne_top _ _) g)

lemma tracks_rev : Tracks (rev (law C R)) D :=
  h.tracks.reverse (by rw [h.mass]; exact h.parity)

lemma call (s : ℝ) : strike (law C R) s = C s :=
  (h.tracks.payoff h.call_nonneg h.call_tail s).2

lemma put (s : ℝ) : strike (rev (law C R)) s = D s :=
  (h.tracks_rev.payoff h.put_nonneg h.put_tail s).2

lemma int : Integrable (fun x => x) (law C R) := by
  have hp := (h.tracks.payoff h.call_nonneg h.call_tail 0).1
  have hn := (h.tracks_rev.payoff h.put_nonneg h.put_tail 0).1.comp_measurable measurable_neg
  apply (hp.sub hn).congr
  filter_upwards with x
  change max (x - 0) 0 - max (-x - 0) 0 = x
  grind

lemma mean : (∫ x, x ∂law C R) = m := by
  have e := Strike.put_call h.int 0
  rw [h.call, h.put, h.parity, mul_zero, mul_zero, sub_zero, sub_zero] at e
  exact e.symm

end Conjectures.Bsd.SeedC03.HeckeWeil.AR.PricePair

noncomputable section
namespace Conjectures.Bsd.SeedC03.HeckeWeil.AR

open Set Filter MeasureTheory
open scoped ENNReal Topology

variable {X : Type*} [WBT X] {x y z : X}

/-- L² analogue of gap, oriented here like call (`gap y x`). -/
def excess (x y : X) := dist (y ⊓ x) y

lemma excess_nonneg (x y : X) : 0 ≤ excess x y := dist_nonneg

lemma excess_sup (x y : X) : excess x y = dist x (x ⊔ y) := by
  rw [excess, inf_comm, dist_inf_eq_sup']

lemma excess_shift_right (x y : X) (s : ℝ) :
    excess x (shift y s) = excess (shift x (-s)) y := by
  rw [excess, ← dist_shift _ _ (-s), shift_inf, shift_shift, add_neg_cancel, shift_zero, excess]

lemma excesses (x y : X) : excess x y ^ 2 + excess y x ^ 2 = dist x y ^ 2 := by
  rw [add_comm, excess_sup x, excess]
  exact (dist_sq_rectangle x y).symm

lemma excess_le_of_le (y : X) (h : z ≤ x) :
    excess x y ≤ dist z y := by
  apply le_of_sq_le_sq _ dist_nonneg
  have g := (projects_inf y x).sq_le h
  rw [dist_comm y z, dist_comm y (y ⊓ x)] at g
  unfold excess
  linarith [sq_nonneg (dist (y ⊓ x) z)]

lemma excess_le (x y : X) : excess x y ≤ dist x y := excess_le_of_le y le_rfl

lemma excess_of_le (h : y ≤ x) : excess x y = 0 := by rw [excess, inf_eq_left.mpr h, dist_self]

lemma excess_triangle (x y z : X) : excess x z ≤ excess x y + excess y z :=
  calc
    _ ≤ dist (z ⊓ (y ⊓ x)) z := excess_le_of_le z (inf_le_right.trans inf_le_right)
    _ ≤ _ := (dist_triangle _ (z ⊓ y) z).trans (add_le_add (dist_inf_left_le ..) le_rfl)

/-- One-sided derivative estimate: test with a translate of the minimizer. -/
lemma excess_upper (x y : X) (s : ℝ) :
    excess (shift x s) y ^ 2 ≤ excess x y ^ 2 - 2 * s * gap y x + rate X * s ^ 2 := by
  calc
    _ ≤ dist (shift (y ⊓ x) s) y ^ 2 := pow_le_pow_left₀ (excess_nonneg ..)
      (excess_le_of_le _ (shift_mono s inf_le_right)) _
    _ = _ := by rw [dist_sq_shift, gap_eq, excess]; ring

/-- Other side by reversal (sum of the two oriented squares is squared distance,
varying by the axial formula). -/
lemma excess_lower (x y : X) (s : ℝ) :
    excess x y ^ 2 - 2 * s * gap y x ≤ excess (shift x s) y ^ 2 := by
  have e := excesses (shift x s) y
  rw [dist_sq_shift, excess_shift_right, ← excesses, ← gap_sub_rev] at e
  linarith [excess_upper y x (-s)]

lemma deriv_excess (x y : X) (s : ℝ) :
    HasDerivAt (fun t => -(excess (shift x t) y ^ 2) / 2) (call x y s) s := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  have hm : Tendsto (fun h => rate X * |h|) (𝓝 0) (𝓝 0) := by
    simpa using (show Tendsto id (𝓝 (0 : ℝ)) (𝓝 0) from tendsto_id).abs.const_mul (rate X)
  filter_upwards [hm.eventually_lt_const (show 0 < 2 * c by positivity)] with h hh
  have e := mul_le_mul_of_nonneg_right hh.le (abs_nonneg h)
  rw [mul_assoc, ← sq, sq_abs] at e
  rw [smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_le, shift_add, call]
  constructor
  · linarith [excess_upper (shift x s) y h]
  · exact le_trans (by linarith [excess_lower (shift x s) y h])
      (mul_nonneg hc.le (abs_nonneg h))

lemma call_decay (x y : X) (s : ℝ) :
    2 * s * call x y s ≤ excess x y ^ 2 := by
  have e := excess_lower (shift x s) y (-s)
  rw [shift_shift, add_neg_cancel, shift_zero] at e
  unfold call
  linarith [sq_nonneg (excess (shift x s) y)]

lemma tendsto_call_tail (x y : X) : Tendsto (call x y) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_nhds.div_atTop (a := excess x y ^ 2 / 2) tendsto_id)
    (.of_forall (call_nonneg x y)) ?_
  filter_upwards [eventually_gt_atTop 0] with s hs
  exact (le_div_iff₀ hs).mpr (by linarith [call_decay x y s])

/-- Escaping part of excess. -/
def runaway (x y : X) := ⨅ s, excess (shift x s) y

lemma tendsto_runaway (x y : X) :
    Tendsto (fun s => excess (shift x s) y) atTop (𝓝 (runaway x y)) := by
  apply tendsto_atTop_ciInf
  · intro s t h
    exact excess_le_of_le y (inf_le_right.trans (monotone_shift x h))
  · exact ⟨0, forall_mem_range.mpr fun _ => excess_nonneg ..⟩

lemma runaway_nonneg (x y : X) : 0 ≤ runaway x y :=
  le_ciInf fun _ => excess_nonneg ..

lemma runaway_le (x y : X) (s : ℝ) : runaway x y ≤ excess (shift x s) y :=
  ciInf_le (f := fun s => excess (shift x s) y)
    ⟨0, forall_mem_range.mpr fun _ => excess_nonneg ..⟩ s

lemma runaway_dist (x y : X) : runaway x y ≤ dist x y := by
  simpa using (runaway_le x y 0).trans (excess_le ..)

lemma runaway_triangle (x y z : X) : runaway x z ≤ runaway x y + runaway y z := by
  apply ge_of_tendsto' ((tendsto_runaway x y).add (tendsto_runaway y z))
  intro s
  refine (runaway_le x z (s + s)).trans ?_
  have e := excess_triangle (shift x (s + s)) (shift y s) z
  rwa [excess_shift_right, shift_shift, add_assoc, add_neg_cancel, add_zero] at e

lemma runaway_of_capped (hx : Capped x) (hy : Capped y) : runaway x y = 0 := by
  obtain ⟨_, _, h, k⟩ := hx.common hy
  exact le_antisymm ((runaway_le x y _).trans_eq (excess_of_le (k.le_shift h)))
    (runaway_nonneg ..)

lemma runaway_of_tight (hx : Tight x) (hy : Tight y) : runaway x y = 0 := by
  apply le_antisymm _ (runaway_nonneg ..)
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨a, ha, hxa⟩ := Metric.mem_closure_iff.mp hx _ (half_pos he)
  obtain ⟨b, hb, hyb⟩ := Metric.mem_closure_iff.mp hy _ (half_pos he)
  rw [dist_comm] at hyb
  linarith [runaway_triangle x a y, runaway_triangle a b y,
    runaway_of_capped ha hb, runaway_dist x a, runaway_dist b y]

/-- Vanishing runaways give approximation between shifts of `x`; thus tightness of `y`. -/
lemma tight_of_runaway (hx : Tight x) (hy : runaway x y = 0) (hz : runaway y x = 0) :
    Tight y := by
  let f (t : ℝ) := (y ⊓ shift x t) ⊔ shift x (-t)
  refine isClosed_tight.mem_of_tendsto (f := f) (b := atTop) ?_ ?_
  · rw [tendsto_iff_dist_tendsto_zero]
    have hm := (tendsto_runaway x y).add (tendsto_runaway y x)
    rw [hy, hz, add_zero] at hm
    refine squeeze_zero (fun _ => dist_nonneg) (fun t => ?_) hm
    refine (dist_triangle _ (y ⊔ shift x (-t)) _).trans (add_le_add
      (dist_sup_right_le ..) ?_)
    rw [dist_comm, ← excess_sup, excess_shift_right, neg_neg]
  · filter_upwards [eventually_ge_atTop 0] with t ht
    exact (hx.shift _).of_between (hx.shift t) le_sup_right
      (sup_le inf_le_right (monotone_shift x (by linarith)))

lemma integrableCall (x y : X) (s : ℝ) : IntegrableOn (call x y) (Ioi s) volume :=
  integrableOn_Ioi_deriv_of_nonneg' (fun t _ => deriv_excess x y t)
    (fun _ _ => call_nonneg ..) (((tendsto_runaway x y).pow 2).neg.div_const 2)

lemma cost_runaway (x y : X) :
    callCost x y = excess x y ^ 2 - runaway x y ^ 2 := by
  rw [callCost, integral_Ioi_of_hasDerivAt_of_nonneg' (fun t _ => deriv_excess x y t)
    (fun _ _ => call_nonneg ..) (((tendsto_runaway x y).pow 2).neg.div_const 2), shift_zero]
  ring

lemma area_cost (x y : X) :
    area x y = callCost x y + callCost y x := by
  rw [area, integral_add (integrableCall ..) (integrableCall ..), mul_add, callCost, callCost]

/-- Exact accounting for the loss in the area formula. -/
lemma area_runaway (x y : X) :
    area x y = dist x y ^ 2 - (runaway x y ^ 2 + runaway y x ^ 2) := by
  rw [area_cost, cost_runaway, cost_runaway, ← excesses]
  ring

lemma area_bound (x y : X) : area x y ≤ dist x y ^ 2 := by
  rw [area_runaway]
  exact sub_le_self _ (by positivity)

lemma area_exact_iff (hx : Tight x) : area x y = dist x y ^ 2 ↔ Tight y := by
  rw [area_runaway, sub_eq_self, add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _),
    sq_eq_zero_iff, sq_eq_zero_iff]
  exact ⟨fun h => tight_of_runaway hx h.1 h.2,
    fun h => ⟨runaway_of_tight hx h, runaway_of_tight h hx⟩⟩

lemma BT.areaMetric (X : Type*) [BT X] : AreaMetric X where
  integrable x y := integrableCall ..
  dist_sq x y := by
    rw [mul_add, ← callCost, ← callCost, ← area_cost]
    exact ((area_exact_iff (bt_tight x)).mpr (bt_tight y)).symm

end Conjectures.Bsd.SeedC03.HeckeWeil.AR

noncomputable section
namespace Conjectures.Bsd.SeedC03.HeckeWeil.AR

open Set Filter MeasureTheory
open scoped ENNReal Topology

open scoped unitInterval

variable {X : Type*} [WBT X]

lemma call_convex (x y : X) : ConvexOn ℝ univ (call x y) := by
  refine ⟨convex_univ, ?_⟩
  intro s _ t _ a b ha hb he
  have h := call_chord_le x x y y ⟨b, hb, by linarith⟩ s t
  rw [chord_same, chord_same] at h
  rw [show a = 1 - b by linarith]
  exact h

lemma pricePair (x y : X) :
    PricePair (call x y) (call y x) (rate X) (len y - len x) where
  rate := rate_nonneg
  call_nonneg := call_nonneg x y
  put_nonneg := call_nonneg y x
  anti_call := antitone_call ..
  anti_put := antitone_call ..
  parity := call_sub_rev x y
  cont := call_cont ..
  convex := call_convex ..
  call_tail := tendsto_call_tail ..
  put_tail := tendsto_call_tail ..

lemma displ_eq_law (x y : X) : displ x y = PricePair.law (call x y) (rate X) := by
  have h := pricePair x y
  obtain ⟨_, hi, hs⟩ : IsFiniteMeasure (displ x y) ∧
      Integrable (fun t => t) (displ x y) ∧ ∀ s, call x y s = strike (displ x y) s :=
    Classical.epsilon_spec (p := fun μ => IsFiniteMeasure μ ∧ Integrable (fun t => t) μ ∧
      ∀ s, call x y s = strike μ s)
      ⟨_, inferInstance, h.int, fun s => (h.call s).symm⟩
  exact Strike.ext hi h.int fun s => by rw [h.call, hs]

namespace Displ

variable (x y : X)

lemma finite : IsFiniteMeasure (displ x y) := by rw [displ_eq_law]; infer_instance

local instance finiteInst (x y : X) : IsFiniteMeasure (displ x y) := finite x y

lemma mass : (displ x y).real univ = rate X := by
  rw [displ_eq_law]; exact (pricePair x y).mass

lemma int : Integrable (fun t => t) (displ x y) := by
  rw [displ_eq_law]; exact (pricePair x y).int

lemma strike_call (s : ℝ) : strike (displ x y) s = call x y s := by
  rw [displ_eq_law]; exact (pricePair x y).call s

lemma put (s : ℝ) : strike (Strike.rev (displ x y)) s = call y x s := by
  rw [displ_eq_law]; exact (pricePair x y).put s

lemma both : Strike.both (displ x y) = fun s => 2 * (call x y s + call y x s) := by
  ext
  rw [Strike.both, strike_call, put]

lemma sq : Integrable (fun t => t ^ 2) (displ x y) := by
  rw [Strike.sq_integrable_iff (int x y), both]
  exact ((integrableCall x y 0).integrable.add (integrableCall y x 0)).const_mul _

lemma unique {ν : Measure ℝ} [IsFiniteMeasure ν] (hi : Integrable (fun t => t) ν)
    (hc : ∀ s, call x y s = strike ν s) :
    displ x y = ν := Strike.ext (int x y) hi fun s => by rw [strike_call, hc]

lemma of_map {μ : Measure ℝ} [IsFiniteMeasure μ] {f : ℝ → ℝ}
    (hi : Integrable f μ)
    (hc : ∀ s, call x y s = ∫ t, max (f t - s) 0 ∂μ) :
    displ x y = μ.map f :=
  unique x y (Strike.int_map hi) fun s => by
    rw [hc, strike, integral_map hi.aemeasurable (by fun_prop)]

lemma self : displ x x = ENNReal.ofReal (rate X) • Measure.dirac 0 := by
  have : IsFiniteMeasure (ENNReal.ofReal (rate X) • Measure.dirac (0 : ℝ)) :=
    ⟨by rw [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]; exact ENNReal.ofReal_lt_top⟩
  apply unique
  · exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  · intro s
    rw [call_self, strike, integral_smul_measure, integral_dirac, zero_sub,
      ENNReal.toReal_ofReal rate_nonneg, smul_eq_mul]

lemma shift_right (r : ℝ) : displ x (shift y r) = (displ x y).map (· + r) := by
  apply of_map
  · exact (int x y).add (integrable_const _)
  · intro s
    rw [call_shift_right, ← strike_call, strike]
    congr 1
    ext t
    rw [show t - (s - r) = t + r - s by ring]

lemma scale {x' y' : X} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ s, call x' y' (r * s) = r * call x y s)
    (h₀ : r = 0 → y' = x') :
    displ x' y' = (displ x y).map (r * ·) := by
  apply of_map
  · exact (int x y).const_mul _
  · intro t
    rcases hr.eq_or_lt with rfl | hp
    · rw [h₀ rfl, call_self]
      simp only [zero_mul, zero_sub, integral_const, mass, smul_eq_mul]
    rw [← mul_div_cancel₀ t hp.ne', h, ← strike_call, strike, ← integral_const_mul]
    congr 1
    ext s
    rw [mul_max_of_nonneg _ _ hr, mul_zero, mul_sub]

lemma max_map (s : ℝ) : displ x (y ⊔ shift x s) = (displ x y).map (max s) := by
  apply of_map
  · exact (integrable_const s).sup (int x y)
  · intro t
    have e : call x (y ⊔ shift x s) t =
        call x y (max s t) + rate X * (max s t - t) := by
      have he : shift x s ⊔ shift x t = shift x (max s t) :=
        ((monotone_shift x).map_sup s t).symm
      rw [call, gap_eq_sup, sup_assoc, he, call, gap_eq_sup, len_shift x t, len_shift x (max s t)]
      ring
    rw [e, ← strike_call, strike, ← mass x y, ← smul_eq_mul, ← integral_const,
      ← integral_add (Strike.payoff (int ..) _) (integrable_const _)]
    congr 1
    ext
    grind

lemma min_map (s : ℝ) : displ x (y ⊓ shift x s) = (displ x y).map (min s) := by
  apply of_map
  · exact (integrable_const s).inf (int x y)
  · intro t
    have e : call x (y ⊓ shift x s) t = call x y (min s t) - call x y s := by
      have he : shift x s ⊓ shift x t = shift x (min s t) :=
        ((monotone_shift x).map_inf s t).symm
      rw [call, gap_eq, inf_assoc, he, call, gap_eq, call, gap_eq]
      ring
    rw [e, ← strike_call, ← strike_call, Strike.strike_sub (int ..)]
    congr 1
    ext
    unfold Strike.spread
    grind

lemma theory : LawTheory X where
  displ_finite := finite
  displ_mass := mass
  displ_int := int
  displ_sq := sq
  displ_call := strike_call
  displ_mean x y := by rw [displ_eq_law]; exact (pricePair x y).mean
  displ_abs x y := by
    rw [Strike.abs_moment (int ..), put, strike_call, call_zero, call_zero, d1, add_comm]
  displ_area x y := by
    rw [Strike.sq_integral (sq ..), both, integral_const_mul, area]
  integrableOn_call := integrableCall
  area_le := area_bound
  area_eq_iff := area_exact_iff
  displ_self := self
  displ_rev x y := (unique y x (Strike.rev_int (int ..)) (fun s => (put ..).symm)).symm
  displ_shift_right := shift_right
  displ_chord x y t := scale x y t.2.1 (call_chord x y t) fun h => by
    rw [show t = 0 from Subtype.ext h]; simp
  displ_le h := (Strike.ae_le_iff (int ..) _).mp ((strike_call ..).trans (gap_of_le h))
  displ_inf := min_map
  displ_sup := max_map

end Displ

lemma displAPI : DisplAPI where
  laws _ _ := Displ.theory

lemma displ_scale_dil {C : Type*} [WBTCone C] (x y : C) {s : ℝ} (hs : 0 ≤ s) :
    displ (dil s x) (dil s y) = (displ x y).map (s * ·) :=
  Displ.scale x y hs (call_dil x y hs) fun h => by simp [h]

end Conjectures.Bsd.SeedC03.HeckeWeil.AR

noncomputable section
namespace Conjectures.Bsd.SeedC03.HeckeWeil.AR

open Set Filter MeasureTheory
open scoped ENNReal Topology

variable {X : Type*} [BTCone X] {x y : X}

lemma isInd_zero : IsInd (0 : X) := ⟨le_rfl, anchor_nonneg zero_le_one, by simp⟩

lemma isInd_one : IsInd (anchor 1 : X) :=
  ⟨anchor_nonneg zero_le_one, le_rfl, by rw [size_sq_anchor, len_anchor]; simp⟩

lemma closed_isInd : IsClosed {x : X | IsInd x} :=
  isClosed_Ici.inter (isClosed_Iic.inter (isClosed_eq (continuous_size.pow 2) continuous_len))

lemma InCap.size_sq_le_len (hx : InCap 0 1 x) : size x ^ 2 ≤ len x := by
  rw [← pair_self]
  have hx' : 0 ≤ x := (anchor_zero (X := X)).symm.trans_le hx.1
  simpa using pair_mono_right hx' hx.2

namespace IsInd

lemma cap (hx : IsInd x) : InCap 0 1 x := ⟨by rw [anchor_zero]; exact hx.1, hx.2.1⟩

lemma sort (hx : IsInd x) (hy : IsInd y) : IsInd (x ⊓ y) ∧ IsInd (x ⊔ y) := by
  have i := hx.cap.inf hy.cap
  have s := hx.cap.sup hy.cap
  refine ⟨⟨le_inf hx.1 hy.1, i.2, ?_⟩, ⟨hx.1.trans le_sup_left, s.2, ?_⟩⟩ <;>
    linarith [hx.2.2, hy.2.2, size_sq_sort x y, len_val x y, i.size_sq_le_len, s.size_sq_le_len]

lemma inf (hx : IsInd x) (hy : IsInd y) : IsInd (x ⊓ y) := (hx.sort hy).1
lemma sup (hx : IsInd x) (hy : IsInd y) : IsInd (x ⊔ y) := (hx.sort hy).2

lemma pair_of_le (hx : IsInd x) (h : x ≤ y) (hy : y ≤ anchor 1) :
    pair x y = len x :=
  le_antisymm (by simpa using pair_mono_right hx.1 hy)
    (by rw [← hx.2.2, ← pair_self]; exact pair_mono_right hx.1 h)

lemma dist_of_le (hx : IsInd x) (hy : IsInd y) (h : x ≤ y) :
    dist x y ^ 2 = len y - len x := by
  have e := hx.pair_of_le h hy.2.1
  unfold pair at e
  linarith [hx.2.2, hy.2.2]

lemma dist_sq (hx : IsInd x) (hy : IsInd y) : dist x y ^ 2 = d1 x y := by
  rw [← dist_inf_sup, (hx.inf hy).dist_of_le (hx.sup hy) inf_le_sup, d1_eq_sub]

lemma pair_len (hx : IsInd x) (hy : IsInd y) : pair x y = len (x ⊓ y) := by
  rw [pair, hx.dist_sq hy, d1_eq_sub]
  linarith [len_val x y, hx.2.2, hy.2.2]

end IsInd

theorem IndicatorObj.ext {X : Type*} [BTCone X] {x y : IndicatorObj X} (h : x.val = y.val) :
    x = y := by
  cases x; cases y; cases h; rfl

namespace IndicatorObj

/- We expose the intrinsic structure the proof will use;
not a global instance (RecognitionAPI supplies abstract instances). -/

lemma val_injective : Function.Injective (val : IndicatorObj X → X) :=
  fun _ _ h => IndicatorObj.ext h

local instance : LE (IndicatorObj X) := ⟨fun x y => x.val ≤ y.val⟩
local instance : LT (IndicatorObj X) := ⟨fun x y => x.val < y.val⟩
local instance : Min (IndicatorObj X) := ⟨fun x y => ⟨_, x.good.inf y.good⟩⟩
local instance : Max (IndicatorObj X) := ⟨fun x y => ⟨_, x.good.sup y.good⟩⟩

local instance : Lattice (IndicatorObj X) :=
  Function.Injective.lattice val val_injective Iff.rfl Iff.rfl (fun _ _ => rfl) (fun _ _ => rfl)

local instance : ValLat (IndicatorObj X) where
  len x := len x.val
  len_mono _ _ h := len_mono h
  len_val x y := ValLat.len_val x.val y.val

local instance : Strict (IndicatorObj X) := ⟨fun {_ _} h => strictMono_len (L := X) h⟩

local instance : BoundedOrder (IndicatorObj X) where
  top := ⟨_, isInd_one⟩
  bot := ⟨_, isInd_zero⟩
  le_top x := x.good.2.1
  bot_le x := x.good.1

local instance : MetricSpace (IndicatorObj X) := rankMetric _

lemma metric (p q : IndicatorObj X) : dist p q = dist p.val q.val ^ 2 :=
  (p.good.dist_sq q.good).symm

local instance : CompleteSpace (IndicatorObj X) := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro f hf
  have hc : CauchySeq (fun n => (f n).val) := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0] at hf ⊢
    simpa only [metric, Real.sqrt_sq dist_nonneg, Real.sqrt_zero] using hf.sqrt
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hc
  have hi := closed_isInd.mem_of_tendsto hz (.of_forall fun n => (f n).good)
  refine ⟨⟨z, hi⟩, ?_⟩
  rw [tendsto_iff_dist_tendsto_zero] at hz ⊢
  simp only [metric]
  simpa using hz.pow 2

/-- Indicator rank lattice with induced operations and metric `d1`. -/
abbrev intrinsic : RankLat (IndicatorObj X) := RankLat.of _ len_zero (fun _ _ => rfl)

local instance intrinsicInst : RankLat (IndicatorObj X) := intrinsic

lemma total_intrinsic : total (IndicatorObj X) = rate X :=
  (len_anchor 1).trans (mul_one _)

end Conjectures.Bsd.SeedC03.HeckeWeil.AR.IndicatorObj

noncomputable section
namespace Conjectures.Bsd.SeedC03.HeckeWeil.AR

open Set Filter MeasureTheory
open scoped ENNReal Topology

variable {X : Type*} [BTCone X] {x y : X} {t r : ℝ}

local instance : DisplAPI := displAPI
local instance : RankLat (IndicatorObj X) := IndicatorObj.intrinsic

/-- Ramp ending at `t`, of slope `r` (for `r ≥ 0`), clipped to `[0,1]`. -/
def ramp (x : X) (t r : ℝ) := clip (shift (dil r x) (1 - r * t)) 0 1

lemma ramp_cap (x : X) (t r : ℝ) : InCap 0 1 (ramp x t r) :=
  inCap_clip _ zero_le_one

lemma ramp_repr (x : X) (t : ℝ) (hr : 0 ≤ r) :
    ramp x t r = shift (dil r (shift x (-t) ⊓ 0)) 1 ⊔ 0 := by
  rw [ramp, clip, dil_inf, dil_shift hr, dil_zero, shift_inf, shift_origin,
    shift_shift, anchor_zero, show r * -t + 1 = 1 - r * t by ring]

lemma dil_anti_of_nonpos (hx : x ≤ 0) {s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) :
    dil s x ≤ dil r x := by
  have e : dil (s - r) x ≤ 0 := by simpa using dil_mono (s - r) hx
  simpa [← dil_add (sub_nonneg.mpr hrs) hr] using cadd_mono e (le_refl (dil r x))

lemma ramp_anti (x : X) (t : ℝ) {s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) :
    ramp x t s ≤ ramp x t r := by
  rw [ramp_repr _ _ (hr.trans hrs), ramp_repr _ _ hr]
  exact sup_le_sup (shift_mono _ (dil_anti_of_nonpos inf_le_right hr hrs)) le_rfl

lemma clip_sup_cone (x y : X) (a b : ℝ) :
    clip (x ⊔ y) a b = clip x a b ⊔ clip y a b := by
  obtain ⟨_, h, hx, hy⟩ := exists_maxFlat_pair x y
  rw [clip, inf_comm, h.distrib (h.anchor_mem b) hx hy,
    inf_comm _ x, inf_comm _ y, clip, clip, sup_sup_sup_comm _ (anchor a), sup_idem]

lemma MaxFlat.codistrib {Z : Type*} [WBTCone Z] {S : Set Z} (h : MaxFlat S)
    {x y z : Z} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) :
    x ⊔ y ⊓ z = (x ⊔ y) ⊓ (x ⊔ z) := by
  symm
  rw [h.distrib (h.sup_mem hx hy) hx hz, inf_eq_right.mpr le_sup_left,
    inf_comm, h.distrib hz hx hy, ← sup_assoc,
    sup_eq_left.mpr (show z ⊓ x ≤ x from inf_le_right), inf_comm]

lemma clip_inf_cone (x y : X) (a b : ℝ) :
    clip (x ⊓ y) a b = clip x a b ⊓ clip y a b := by
  obtain ⟨_, h, hx, hy⟩ := exists_maxFlat_pair x y
  rw [clip, clip, clip, sup_comm, sup_comm (x ⊓ _), sup_comm (y ⊓ _),
    ← h.codistrib (h.anchor_mem _) (h.inf_mem hx (h.anchor_mem _)) (h.inf_mem hy (h.anchor_mem _)),
    inf_inf_inf_comm x (anchor b), inf_idem]

/-- Intrinsic break at t. -/
def breakPoint (x : X) (t : ℝ) : X :=
  letI := WBT.cond X
  ⨅ r, ramp x t (max r 0)

lemma tendsto_ramp (x : X) (t : ℝ) :
    Tendsto (ramp x t) atTop (𝓝 (breakPoint x t)) := by
  let := WBT.cond X
  have h : Antitone (fun r => ramp x t (max r 0)) :=
    fun _ _ hrs => ramp_anti x t (le_max_right ..) (max_le_max hrs le_rfl)
  refine (tendsto_atTop_ciInf h ⟨_, forall_mem_range.mpr fun _ => (ramp_cap ..).1⟩).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with r hr
  rw [max_eq_left hr]

lemma break_cap (x : X) (t : ℝ) : InCap 0 1 (breakPoint x t) :=
  isClosed_Icc.mem_of_tendsto (tendsto_ramp ..) (.of_forall (ramp_cap x t))

namespace Ramp

def real (t r x : ℝ) : ℝ := max 0 (min 1 (r * x + (1 - r * t)))

lemma continuous (t r : ℝ) : Continuous (real t r) := by unfold real; fun_prop

lemma map (x : X) (t : ℝ) (hr : 0 ≤ r) :
    displ 0 (ramp x t r) = (displ 0 x).map (real t r) := by
  have h := displ_scale_dil 0 x hr
  rw [dil_zero] at h
  rw [ramp, clip, anchor, anchor, displ_sup, displ_inf, displ_shift_right, h,
    Measure.map_map, Measure.map_map, Measure.map_map]
  · rfl
  all_goals first | exact (continuous t r).measurable | fun_prop

lemma real_mem (t r x : ℝ) : real t r x ∈ Icc 0 1 :=
  ⟨le_max_left .., max_le zero_le_one (min_le_left ..)⟩

lemma real_eventually (t x : ℝ) :
    ∀ᶠ r in atTop, real t r x = if t ≤ x then 1 else 0 := by
  rcases le_or_gt t x with h | h
  · filter_upwards [eventually_ge_atTop 0] with r hr
    rw [real, ite_eq_left h, min_eq_left (by linarith [mul_le_mul_of_nonneg_left h hr]),
      max_eq_right zero_le_one]
  · filter_upwards [eventually_ge_atTop (1 / (t - x))] with r hr
    rw [real, ite_eq_right h.not_ge]
    exact max_eq_left (min_le_of_right_le (by linarith [(div_le_iff₀ (sub_pos.mpr h)).mp hr]))

lemma moment (x : X) (t : ℝ) (n : ℕ) (hn : n ≠ 0) :
    Tendsto (fun r => ∫ s, s ^ n ∂displ 0 (ramp x t r)) atTop
      (𝓝 ((displ 0 x).real (Ici t))) := by
  have h : Tendsto (fun r => ∫ s, real t r s ^ n ∂displ 0 x) atTop
      (𝓝 (∫ s, (Ici t).indicator (fun _ => (1 : ℝ)) s ∂displ 0 x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
      (.of_forall fun r => ((continuous t r).pow n).aestronglyMeasurable)
      ?_ (integrable_const _) (.of_forall fun s => ?_)
    · filter_upwards with r
      filter_upwards with s
      obtain ⟨hp, hq⟩ := real_mem t r s
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hp _)]
      exact pow_le_one₀ hp hq
    · apply tendsto_const_nhds.congr'
      filter_upwards [real_eventually t s] with r hr
      rw [hr, indicator_apply]
      simp only [mem_Ici]
      split_ifs
      · rw [one_pow]
      · rw [zero_pow hn]
  rw [integral_indicator_const _ measurableSet_Ici, smul_eq_mul, mul_one] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 0] with r hr
  rw [map x t hr, integral_map (continuous ..).measurable.aemeasurable (by fun_prop)]

end Ramp

lemma break_len (x : X) (t : ℝ) :
    len (breakPoint x t) = (displ 0 x).real (Ici t) := by
  apply tendsto_nhds_unique (tendsto_ramp x t).len
  simpa only [pow_one, displ_mean, len_zero, sub_zero] using Ramp.moment x t 1 (by decide)

lemma break_ind (x : X) (t : ℝ) : IsInd (breakPoint x t) := by
  refine ⟨anchor_zero.symm.trans_le (break_cap ..).1, (break_cap ..).2, ?_⟩
  rw [break_len]
  apply tendsto_nhds_unique ((tendsto_ramp x t).size.pow 2)
  simpa only [displ_area, area_bt, dist_origin_left] using Ramp.moment x t 2 (by decide)

lemma break_sup (x y : X) (t : ℝ) :
    breakPoint (x ⊔ y) t = breakPoint x t ⊔ breakPoint y t :=
  tendsto_nhds_unique_of_eventuallyEq (tendsto_ramp ..)
    ((tendsto_ramp ..).sup_nhds (tendsto_ramp ..)) (.of_forall fun r =>
      by simp only [ramp, dil_sup, shift_sup, clip_sup_cone])

lemma break_inf (x y : X) (t : ℝ) :
    breakPoint (x ⊓ y) t = breakPoint x t ⊓ breakPoint y t :=
  tendsto_nhds_unique_of_eventuallyEq (tendsto_ramp ..)
    ((tendsto_ramp ..).inf_nhds (tendsto_ramp ..)) (.of_forall fun r =>
      by simp only [ramp, dil_inf, shift_inf, clip_inf_cone])

lemma break_anti (x : X) : Antitone (breakPoint x) := by
  intro s t h
  apply le_of_tendsto_of_tendsto (tendsto_ramp ..) (tendsto_ramp ..)
  filter_upwards [eventually_ge_atTop 0] with r hr
  exact clip_mono _ _ (monotone_shift _ (sub_le_sub_left (mul_le_mul_of_nonneg_left h hr) _))

lemma break_shift (x : X) (s t : ℝ) :
    breakPoint (shift x s) t = breakPoint x (t - s) := by
  apply tendsto_nhds_unique_of_eventuallyEq (tendsto_ramp ..) (tendsto_ramp ..)
  filter_upwards [eventually_ge_atTop 0] with r hr
  rw [ramp, ramp, dil_shift hr, shift_shift, show r * s + (1 - r * t) = 1 - r * (t - s) by ring]

lemma break_dil (x : X) {s : ℝ} (hs : 0 < s) (t : ℝ) :
    breakPoint (dil s x) t = breakPoint x (t / s) := by
  apply tendsto_nhds_unique_of_eventuallyEq (tendsto_ramp ..)
    ((tendsto_ramp ..).comp (tendsto_id.atTop_mul_const hs))
  filter_upwards [eventually_ge_atTop 0] with r hr
  rw [Function.comp_apply, id_eq, ramp, ramp, dil_dil hr hs.le, mul_assoc, mul_div_cancel₀ t hs.ne']

lemma displ_nonneg (h : 0 ≤ x) : ∀ᵐ t ∂displ 0 x, 0 ≤ t := by
  have e := displ_le (show 0 ≤ shift x 0 by simpa)
  rw [← displ_rev] at e
  simpa using ae_of_ae_map measurable_neg.aemeasurable e

lemma IsInd.bernoulli (h : IsInd x) : ∀ᵐ t ∂displ 0 x, t = 0 ∨ t = 1 := by
  have e : (fun t : ℝ => t ^ 2) =ᵐ[displ 0 x] (fun t => t) := by
    apply (integral_eq_iff_of_ae_le (displ_sq ..) (displ_int ..) _).mp
    · rw [displ_area, area_bt, dist_origin_left, h.2.2, displ_mean, len_zero, sub_zero]
    · filter_upwards [displ_nonneg h.1, displ_le h.2.1] with t hp hq
      nlinarith
  filter_upwards [e] with t ht
  rw [show t = 1 ↔ t - 1 = 0 from sub_eq_zero.symm, ← mul_eq_zero]
  linarith

lemma IsInd.len_break_of_mem (h : IsInd x) (ht : 0 < t) (ht' : t ≤ 1) :
    len (breakPoint x t) = len x := by
  rw [break_len]
  have e : (∫ z, (Ici t).indicator (fun _ => (1 : ℝ)) z ∂displ 0 x) =
      ∫ z, z ∂displ 0 x := by
    apply integral_congr_ae
    filter_upwards [h.bernoulli] with z hz
    rcases hz with rfl | rfl
    · rw [indicator_of_notMem (mt mem_Ici.mp ht.not_ge)]
    · rw [indicator_of_mem (mem_Ici.mpr ht')]
  rwa [integral_indicator_const _ measurableSet_Ici, smul_eq_mul, mul_one, displ_mean,
    len_zero, sub_zero] at e

/-- Zooming at `1` returns the indicator itself: length unchanged,
ramp decreasing from `r=1`. -/
lemma IsInd.break_one (h : IsInd x) : breakPoint x 1 = x := by
  apply eq_of_len_eq _ (h.len_break_of_mem zero_lt_one le_rfl)
  apply le_of_tendsto (tendsto_ramp ..)
  filter_upwards [eventually_ge_atTop 1] with r hr
  refine (ramp_anti _ _ zero_le_one hr).trans_eq ?_
  rw [ramp, mul_one, sub_self, dil_one, shift_zero, h.cap.clip_eq]

lemma IsInd.break_eq (h : IsInd x) (t : ℝ) :
    breakPoint x t = if t ≤ 0 then anchor 1 else if t ≤ 1 then x else 0 := by
  split_ifs with htt ht
  · apply eq_of_len_eq (break_ind x t).2.1
    rw [break_len, len_anchor, mul_one, ← displ_mass 0 x]
    unfold Measure.real
    rw [measure_congr (show Ici t =ᵐ[displ 0 x] univ from by
      filter_upwards [displ_nonneg h.1] with z hz
      exact iff_of_true (htt.trans hz) trivial)]
  · exact (eq_of_len_eq (h.break_one.symm.trans_le (break_anti x ht))
      (h.len_break_of_mem (not_le.mp htt) ht).symm).symm
  · symm
    apply eq_of_len_eq (break_ind x t).1
    rw [len_zero, break_len,
      Measure.real, measure_congr (show Ici t =ᵐ[displ 0 x] (∅ : Set ℝ) from by
        filter_upwards [displ_le h.2.1] with z hz
        exact iff_of_false (hz.trans_lt (not_le.mp ht)).not_ge (fun h => h)),
      measure_empty, ENNReal.toReal_zero]

end Conjectures.Bsd.SeedC03.HeckeWeil.AR

noncomputable section
namespace Conjectures.Bsd.SeedC03.HeckeWeil.AR

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace Layers

/-- Tail mass centered at the step profile for zero. -/
def tail (μ : Measure ℝ) (t : ℝ) : ℝ :=
  μ.real (Ici t) - if t ≤ 0 then μ.real univ else 0

/-- `f` on the oriented interval from 0 to `x`. -/
def ker (f : ℝ → ℝ) (x t : ℝ) : ℝ :=
  (if t ≤ x then f t else 0) - (if t ≤ 0 then f t else 0)

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {f : ℝ → ℝ}

lemma ker_integral (hf : Continuous f) (x : ℝ) :
    Integrable (ker f x) ∧ (∫ t, ker f x t) = ∫ t in (0 : ℝ)..x, f t := by
  have e : ker f x = fun t => (Ioc 0 x).indicator f t - (Ioc x 0).indicator f t := by
    ext
    simp only [ker, indicator_apply, mem_Ioc]
    grind
  rw [e]
  have hi (a b : ℝ) : Integrable ((Ioc a b).indicator f) :=
    hf.integrableOn_Ioc.integrable_indicator measurableSet_Ioc
  refine ⟨(hi ..).sub (hi ..), ?_⟩
  rw [integral_sub (hi ..) (hi ..), integral_indicator measurableSet_Ioc,
    integral_indicator measurableSet_Ioc]
  rfl

lemma ker_tail (t : ℝ) : (∫ x, ker f x t ∂μ) = f t * tail μ t := by
  have e : (fun x => ker f x t) =
      fun x => (Ici t).indicator (fun _ => f t) x - (if t ≤ 0 then f t else 0) := by
    ext; simp [ker, indicator_apply]
  rw [e, integral_sub ((integrable_const _).indicator measurableSet_Ici) (integrable_const _),
    integral_indicator_const _ measurableSet_Ici, integral_const, smul_eq_mul, smul_eq_mul, tail]
  split <;> ring

/-- Layer identity by Fubini; the sign condition gives integrability. -/
lemma integral (hf : Continuous f)
    (hsign : ∀ x, 0 ≤ ker f x ∨ ker f x ≤ 0)
    {F : ℝ → ℝ} (he : ∀ x, (∫ t in (0 : ℝ)..x, f t) = F x) (hF : Integrable F μ) :
    Integrable (fun t => f t * tail μ t) ∧
    (∫ t, f t * tail μ t) = ∫ x, F x ∂μ := by
  have ex (x : ℝ) := (ker_integral hf x).2.trans (he x)
  have hn (x : ℝ) : (∫ t, ‖ker f x t‖) = ‖F x‖ := by
    rw [← ex]
    simp only [Real.norm_eq_abs]
    rcases hsign x with h | h
    · simp only [show ∀ t, |ker f x t| = ker f x t from fun t => abs_of_nonneg (h t),
        abs_of_nonneg (integral_nonneg h)]
    · simp only [show ∀ t, |ker f x t| = -ker f x t from fun t => abs_of_nonpos (h t),
        abs_of_nonpos (integral_nonpos h), integral_neg]
  have hp : Integrable (Function.uncurry (ker f)) (μ.prod volume) := by
    rw [integrable_prod_iff]
    · exact ⟨.of_forall fun x => (ker_integral hf x).1,
        by simpa only [Function.uncurry, hn] using hF.norm⟩
    · apply Measurable.aestronglyMeasurable
      exact (.sub (.ite (measurableSet_le measurable_snd measurable_fst)
          (hf.measurable.comp measurable_snd) measurable_const)
        (.ite (measurableSet_le measurable_snd measurable_const)
          (hf.measurable.comp measurable_snd) measurable_const))
  simp only [← ker_tail, ← integral_integral_swap hp, ex]
  exact ⟨hp.integral_prod_right, trivial⟩

lemma tail_mean (h : Integrable (fun x => x) μ) :
    Integrable (tail μ) ∧ (∫ t, tail μ t) = ∫ x, x ∂μ := by
  have hs (x : ℝ) : 0 ≤ ker (fun _ => 1) x ∨ ker (fun _ => 1) x ≤ 0 := by
    rcases le_total 0 x with g | g
    · left; intro t; change (0 : ℝ) ≤ _; unfold ker; grind
    · right; intro t; change _ ≤ (0 : ℝ); unfold ker; grind
  simpa using integral continuous_const hs (fun x => by simp) h

lemma tail_square (h : Integrable (fun x => x ^ 2) μ) :
    Integrable (fun t => (2 * t) * tail μ t) ∧
    (∫ t, (2 * t) * tail μ t) = ∫ x, x ^ 2 ∂μ := by
  refine integral (by fun_prop) (fun x => Or.inl ?_) (fun x => ?_) h
  · intro t
    change (0 : ℝ) ≤ _; unfold ker; grind
  · rw [intervalIntegral.integral_const_mul, integral_id]; ring

lemma tail_both (h : Integrable (fun x => x) μ) (k : Integrable (fun x => x ^ 2) μ) :
    Integrable (fun t => (1 + |t|) * tail μ t) := by
  have hi : Integrable (fun t => |t| * tail μ t) := by
    refine (tail_square k).1.mono
      (continuous_abs.aestronglyMeasurable.mul (tail_mean h).1.1) (.of_forall fun t => ?_)
    simp only [Real.norm_eq_abs, abs_mul, abs_abs, show |(2 : ℝ)| = 2 from by norm_num]
    exact mul_le_mul_of_nonneg_right (by linarith [abs_nonneg t]) (abs_nonneg _)
  simp only [add_mul, one_mul]
  exact (tail_mean h).1.add hi

lemma tail_left (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    ContinuousWithinAt (fun s => μ.real (Ici s)) (Iic t) t := by
  unfold ContinuousWithinAt
  have e (s : ℝ) : μ.real (Ici s) = ∫ x, (Ici s).indicator (fun _ => (1 : ℝ)) x ∂μ := by
    rw [integral_indicator_const _ measurableSet_Ici, smul_eq_mul, mul_one]
  simp only [e]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (.of_forall fun s => ((integrable_const _).indicator measurableSet_Ici).1)
    (.of_forall fun _ => .of_forall fun _ => by rw [indicator_apply]; split <;> simp)
    (integrable_const _) (.of_forall fun x => tendsto_const_nhds.congr' ?_)
  rcases le_or_gt t x with h | h
  · filter_upwards [self_mem_nhdsWithin] with s hs
    rw [indicator_of_mem (mem_Ici.mpr h), indicator_of_mem (mem_Ici.mpr ((mem_Iic.mp hs).trans h))]
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h)] with s hs
    rw [indicator_of_notMem (mt mem_Ici.mp h.not_ge),
      indicator_of_notMem (mt mem_Ici.mp (show x < s from hs).not_ge)]

end Conjectures.Bsd.SeedC03.HeckeWeil.AR.Layers

noncomputable section
namespace Conjectures.Bsd.SeedC03.HeckeWeil.AR

open MeasureTheory

variable {X : Type*} [Flags X]

lemma ind_len (U : Obj X) : len (ind U) = len U := by
  have h : tailLen (cut (ind U)) = (Set.Ioc 0 1).indicator (fun _ => len U) := by
    funext t
    rw [tailLen, cut_ind]
    rcases le_or_gt t 0 with ht | ht
    · rw [ite_eq_left ht, ite_eq_left ht, Set.indicator_of_notMem (s := Set.Ioc 0 1) (a := t) (fun h => ht.not_gt h.1)]
      exact sub_self _
    rw [ite_eq_right ht.not_ge, ite_eq_right ht.not_ge, sub_zero]
    split
    · rw [Set.indicator_of_mem (show t ∈ Set.Ioc 0 1 from ⟨ht, ‹_›⟩)]
    · rw [len_bot, Set.indicator_of_notMem (s := Set.Ioc 0 1) (a := t) (fun h => ‹¬ t ≤ 1› h.2)]
  rw [len_eq_cut, h, integral_indicator measurableSet_Ioc, setIntegral_const]
  simp

lemma obj_total : total (Obj X) = rate X := by
  rw [total, ← ind_len, ind_top, len_anchor]
  simp

lemma inf_of_cut {x y z : X} (h : ∀ t, cut z t = cut x t ⊓ cut y t) :
    x ⊓ y = z := by
  apply le_antisymm
  · exact le_iff_cut.mpr fun t => (le_inf (cut_mono inf_le_left _) (cut_mono inf_le_right _)).trans
      (h t).ge
  · exact le_inf (le_iff_cut.mpr fun t => (h t).le.trans inf_le_left)
      (le_iff_cut.mpr fun t => (h t).le.trans inf_le_right)

lemma sup_of_cut {x y z : X} (h : ∀ t, cut z t = cut x t ⊔ cut y t) :
    x ⊔ y = z := by
  apply le_antisymm
  · exact sup_le (le_iff_cut.mpr fun t => le_sup_left.trans (h t).ge)
      (le_iff_cut.mpr fun t => le_sup_right.trans (h t).ge)
  · exact le_iff_cut.mpr fun t => (h t).le.trans
      (sup_le (cut_mono le_sup_left _) (cut_mono le_sup_right _))

lemma ind_meet (U V : Obj X) : ind (U ⊓ V) = ind U ⊓ ind V := by
  symm
  apply inf_of_cut
  intro t
  simp only [cut_ind]
  split_ifs <;> simp

lemma ind_join (U V : Obj X) : ind (U ⊔ V) = ind U ⊔ ind V := by
  symm
  apply sup_of_cut
  intro t
  simp only [cut_ind]
  split_ifs <;> simp

lemma dil_ind_inf (U : Obj X) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    dil t (ind U) ⊓ anchor s = dil s (ind U) := by
  apply inf_of_cut
  intro u
  simp only [cut_dil_ind, cut_anchor]
  split_ifs <;> simp <;> linarith

lemma dil_ind_sup (U : Obj X) {s t : ℝ} (hs : 0 ≤ s) (_hst : s ≤ t) :
    dil t (ind U) ⊔ anchor s = shift (dil (t - s) (ind U)) s := by
  apply sup_of_cut
  intro u
  simp only [cut_shift, cut_dil_ind, cut_anchor, sub_nonpos, sub_le_sub_iff_right]
  split_ifs <;> simp <;> linarith

lemma ind_size_sq (U : Obj X) : size (ind U) ^ 2 = len U := by
  have h12 : (1 : ℝ) ≤ 2 := by norm_num
  have h := size_sq_sort (dil 2 (ind U)) (anchor 1)
  rw [dil_ind_inf _ zero_le_one h12, dil_ind_sup _ zero_le_one h12,
    show (2 : ℝ) - 1 = 1 by norm_num, dil_one, size_sq_shift, ind_len, size_sq_anchor,
    size_dil (by norm_num)] at h
  linarith

end Conjectures.Bsd.SeedC03.HeckeWeil.AR

noncomputable section
namespace Conjectures.Bsd.SeedC03.HeckeWeil.AR

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace CutProof

variable {X : Type*} [Flags X]

lemma clip_lower (x : X) : ind (cut x 1) ≤ clip x 0 1 := by
  rw [clip_eq_inf _ zero_le_one, anchor_zero]
  refine le_inf (le_iff_cut.mpr fun t => ?_) (ind_le_one _)
  rw [cut_ind]
  split_ifs with h h'
  · exact (anchor_le_iff.mp ((anchor_nonpos h).trans le_sup_right)).ge
  · exact (antitone_cut x h').trans (cut_mono le_sup_left _)
  · exact bot_le

lemma clip_upper (x : X) : clip x 0 1 ≤ ind (cut x 0) := by
  rw [clip, anchor_zero]
  refine sup_le (le_iff_cut.mpr fun t => ?_) (ind_nonneg _)
  rw [cut_ind]
  split_ifs with h h'
  · exact le_top
  · exact (cut_mono inf_le_left _).trans (antitone_cut x (not_le.mp h).le)
  · exact (le_anchor_iff.mp inf_le_right _ (not_le.mp h')).le

lemma sandwich (x : X) (t : ℝ) {r : ℝ} (hr : 0 < r) :
    ind (cut x t) ≤ ramp x t r ∧ ramp x t r ≤ ind (cut x (t - r⁻¹)) := by
  let y := shift (dil r x) (1 - r * t)
  have e (s : ℝ) : cut y s = cut x (t + (s - 1) * r⁻¹) := by
    rw [cut_shift, cut_dil hr]
    congr 1
    field_simp
    ring
  change ind (cut x t) ≤ clip y 0 1 ∧ clip y 0 1 ≤ _
  constructor
  · simpa [e] using clip_lower y
  · simpa [e, sub_eq_add_neg] using clip_upper y

lemma indicator (U : Obj X) : IsInd (ind U) :=
  ⟨ind_nonneg U, ind_le_one U, (ind_size_sq U).trans (ind_len U).symm⟩

lemma gap_eq (U V : Obj X) : gap (ind U) (ind V) = gap U V := by
  rw [AR.gap_eq, ← ind_meet, ind_len, ind_len, AR.gap_eq]

lemma dist_eq (U V : Obj X) : dist (ind U) (ind V) ^ 2 = dist U V := by
  rw [(indicator U).dist_sq (indicator V), d1, gap_eq, gap_eq, dist_eq_d1, d1]

lemma continuous : Continuous (ind : Obj X → X) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have e (y : Obj X) : dist (ind y) (ind x) = √(dist y x) := by
    rw [← dist_eq, Real.sqrt_sq dist_nonneg]
  simp only [e]
  simpa using
    ((show Tendsto id (𝓝 x) (𝓝 x) from tendsto_id).dist (tendsto_const_nhds (x := x))).sqrt

lemma inv_lim (t : ℝ) : Tendsto (fun r => t - r⁻¹) atTop (𝓝[≤] t) :=
  tendsto_nhdsWithin_iff.mpr ⟨by simpa using tendsto_inv_atTop_zero.const_sub t,
    (eventually_ge_atTop 0).mono fun _ h => sub_le_self _ (inv_nonneg.mpr h)⟩

lemma agrees (x : X) (t : ℝ) : breakPoint x t = ind (cut x t) := by
  apply le_antisymm
  · apply le_of_tendsto_of_tendsto (tendsto_ramp ..)
      ((continuous.tendsto _).comp ((cut_left x t).tendsto.comp (inv_lim t)))
    exact (eventually_gt_atTop 0).mono fun _ h => (sandwich x t h).2
  · exact ge_of_tendsto (tendsto_ramp ..)
      ((eventually_gt_atTop 0).mono fun _ h => (sandwich x t h).1)

/-- Joint continuity at continuity cuts. Upper bound on distance to base cut via
gaps of two ramps, continuous at finite zoom; upper bound at base point tends to zero. -/
lemma joint {x : X} {t : ℝ} (h : ContinuousAt (cut x) t) :
    ContinuousAt (fun p : X × ℝ => cut p.1 p.2) (x, t) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let k := ind (cut x t)
  let g (r : ℝ) (p : X × ℝ) := gap (ramp p.1 p.2 r) k + gap k (ramp p.1 (p.2 + r⁻¹) r)
  have upper (p : X × ℝ) (r : ℝ) (hr : 0 < r) :
      dist (cut p.1 p.2) (cut x t) ≤ g r p := by
    rw [dist_eq_d1, d1, ← gap_eq, ← gap_eq (cut x t)]
    have b := (sandwich p.1 (p.2 + r⁻¹) hr).2
    rw [add_sub_cancel_right] at b
    exact add_le_add (gap_mono_left (sandwich _ _ hr).1 _) (gap_anti_right _ b)
  have cont (r : ℝ) : Continuous (g r) := by
    change Continuous (fun p : X × ℝ =>
      gap (ramp p.1 p.2 r) k + gap k (ramp p.1 (p.2 + r⁻¹) r))
    have hramp : Continuous (fun p : X × ℝ => ramp p.1 p.2 r) := by
      change Continuous (fun p : X × ℝ => clip (shift (dil r p.1) (1 - r * p.2)) 0 1)
      have h1 : Continuous (fun p : X × ℝ => dil r p.1) :=
        continuous_dil.comp (continuous_const.prodMk continuous_fst)
      have h2 : Continuous (fun p : X × ℝ => 1 - r * p.2) :=
        continuous_const.sub (continuous_const.mul continuous_snd)
      exact Continuous.clip (Continuous.shift h1 h2) continuous_const continuous_const
    have hramp2 : Continuous (fun p : X × ℝ => ramp p.1 (p.2 + r⁻¹) r) :=
      hramp.comp (continuous_fst.prodMk (continuous_snd.add continuous_const))
    exact (Continuous.gap hramp continuous_const).add
      (Continuous.gap continuous_const hramp2)
  have hlim : Tendsto (fun r => gap (cut x (t - r⁻¹)) (cut x t) +
      gap (cut x t) (cut x (t + r⁻¹))) atTop (𝓝 0) := by
    have hl : Tendsto (fun r => t + r⁻¹) atTop (𝓝 t) := by
      simpa using tendsto_inv_atTop_zero.const_add t
    simpa [Function.comp_def] using
      (((cut_left x t).tendsto.comp (inv_lim t)).gap (tendsto_const_nhds (x := cut x t))).add
        ((tendsto_const_nhds (x := cut x t)).gap (h.tendsto.comp hl))
  obtain ⟨r, hr, he⟩ := ((eventually_gt_atTop 0).and (hlim.eventually_lt_const he)).exists
  rw [← gap_eq, ← gap_eq (cut x t)] at he
  have hh : g r (x, t) < ε :=
    lt_of_le_of_lt (add_le_add (gap_mono_left (sandwich _ _ hr).2 _)
      (gap_anti_right _ (sandwich _ _ hr).1)) he
  exact (((cont r).tendsto _).eventually_lt_const hh).mono fun p => lt_of_le_of_lt (upper p r hr)

lemma countable (x : X) : {t | ¬ ContinuousAt (cut x) t}.Countable := by
  apply ((len_mono.comp_antitone (antitone_cut x)).countable_not_continuousAt).mono
  intro t ht h
  apply ht
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have g (s : ℝ) : dist (cut x s) (cut x t) = |len (cut x s) - len (cut x t)| := by
    rcases le_total s t with k | k
    · rw [dist_comm, dist_rank_of_le (antitone_cut x k), abs_of_nonneg
        (sub_nonneg.mpr (len_mono (antitone_cut x k)))]
    · rw [dist_rank_of_le (antitone_cut x k), abs_sub_comm, abs_of_nonneg
        (sub_nonneg.mpr (len_mono (antitone_cut x k)))]
  simp only [g]
  simpa [Function.comp_def] using (h.tendsto.sub_const (len (cut x t))).abs

lemma meet (x y : X) (t : ℝ) : cut (x ⊓ y) t = cut x t ⊓ cut y t :=
  ind_inj.mp (by rw [ind_meet, ← agrees, break_inf, agrees, agrees])

lemma join (x y : X) (t : ℝ) : cut (x ⊔ y) t = cut x t ⊔ cut y t :=
  ind_inj.mp (by rw [ind_join, ← agrees, break_sup, agrees, agrees])

local instance : DisplAPI := displAPI

lemma tail (x : X) (t : ℝ) : (displ 0 x).real (Ici t) = len (cut x t) := by
  rw [← break_len, agrees, ind_len]

lemma tail_int (x : X) : Integrable (tailLen (cut x)) := by
  have h : tailLen (cut x) = Layers.tail (displ 0 x) := by
    ext
    rw [tailLen, obj_total, Layers.tail, tail, displ_mass]
  rw [h]
  exact (Layers.tail_mean (displ_int ..)).1

lemma gap_tail (x y : X) (t : ℝ) :
    gap (cut x t) (cut y t) = tailLen (cut x) t - tailLen (cut (x ⊓ y)) t := by
  rw [AR.gap_eq, tailLen, tailLen, meet]
  ring

lemma gap_int (x y : X) : Integrable (fun t => gap (cut x t) (cut y t)) := by
  simp only [gap_tail]
  exact (tail_int x).sub (tail_int _)

lemma gap_value (x y : X) : (∫ t, gap (cut x t) (cut y t)) = gap x y := by
  simp only [gap_tail]
  rw [integral_sub (tail_int _) (tail_int _), ← len_eq_cut, ← len_eq_cut, AR.gap_eq]

lemma tail_top (x : X) : Tendsto (cut x) atTop (𝓝 ⊥) := by
  have e : (⋂ t : ℝ, Ici t) = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun t h => by
      obtain ⟨s, hs⟩ := exists_gt t
      exact hs.not_ge (mem_iInter.mp h s)
  have k := tendsto_measure_iInter_atTop (μ := displ 0 x) (s := Ici)
    (fun _ => measurableSet_Ici.nullMeasurableSet)
    (fun _ _ => Ici_subset_Ici.mpr) ⟨0, measure_ne_top _ _⟩
  rw [e, measure_empty] at k
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [dist_bot, ← tail, Measure.real]
  simpa [Function.comp_def] using (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ∞)).comp k

lemma tail_bot (x : X) : Tendsto (cut x) atBot (𝓝 ⊤) := by
  have k := tendsto_measure_iUnion_atBot (μ := displ 0 x) (s := Ici)
    (fun _ _ => Ici_subset_Ici.mpr)
  rw [iUnion_Ici] at k
  have h : Tendsto (fun t => (displ 0 x).real (Ici t)) atBot (𝓝 ((displ 0 x).real univ)) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp k
  simp only [tail, displ_mass] at h
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [dist_top, obj_total, sub_self] using h.const_sub (rate X)

lemma bounded {L : Type*} [RankLat L] (f : ℝ → L) (ha : Antitone f)
    (hl : ∀ t, ContinuousWithinAt f (Iic t) t)
    (l u : ℝ) (h₁ : ∀ t ≤ l, f t = ⊤) (h₂ : ∀ t, u < t → f t = ⊥) :
    IsFil f := by
  refine ⟨ha, hl, ?_⟩
  have m : Measurable (tailLen f) :=
    (len_mono.comp_antitone ha).measurable.sub
      (.ite measurableSet_Iic measurable_const measurable_const)
  let s := Ioc (min 0 l) (max 0 u)
  have i : Integrable (s.indicator (fun t => (1 + |t|) * total L)) :=
    Continuous.integrableOn_Ioc (by fun_prop) |>.integrable_indicator measurableSet_Ioc
  apply i.mono' (by fun_prop)
  filter_upwards with t
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (show 0 < 1 + |t| by positivity)]
  by_cases lo : t ≤ min 0 l
  · rw [indicator_of_notMem (show t ∉ s from fun h => lo.not_gt h.1),
      tailLen, h₁ _ (le_min_iff.mp lo).2, len_top, ite_eq_left (le_min_iff.mp lo).1]
    simp
  by_cases hi : max 0 u < t
  · rw [indicator_of_notMem (show t ∉ s from fun h => hi.not_ge h.2),
      tailLen, h₂ _ (max_lt_iff.mp hi).2, len_bot, ite_eq_right (max_lt_iff.mp hi).1.not_ge]
    simp
  rw [indicator_of_mem (show t ∈ s from ⟨not_le.mp lo, not_lt.mp hi⟩)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [tailLen, abs_le]
  split <;> constructor <;> linarith [len_nonneg (f t), len_le_total (f t)]

lemma theory : CutTheory X where
  isFil_bounded := bounded
  countable_cut := countable
  measurable_cut x := .of_countable_not_continuousAt (countable x)
  tendsto_cut_top := tail_top
  tendsto_cut_bot := tail_bot
  continuousAt_cut := joint
  cut_inf := meet
  cut_sup := join
  cut_clip x a b t := by
    rw [clip, join, meet, cut_anchor, cut_anchor]
    split_ifs <;> simp
  ind_inf := ind_meet
  ind_sup := ind_join
  len_ind := ind_len
  size_sq_ind := ind_size_sq
  pair_ind U V := by rw [(indicator U).pair_len (indicator V), ← ind_meet, ind_len]
  dist_sq_ind := dist_eq
  gap_ind := gap_eq
  continuous_ind := continuous
  isInd_ind := indicator
  ind_cut_one h := by rw [← agrees, h.break_one]
  total_obj := obj_total
  tail_displ := tail
  integrable_tail := tail_int
  integrable_gap_cut := gap_int
  integral_gap_cut := gap_value
  integrable_dist_cut x y := by
    simp only [dist_eq_d1, d1]
    exact (gap_int x y).add (gap_int y x)
  integral_dist_cut x y := by
    simp only [dist_eq_d1, d1]
    rw [integral_add (gap_int ..) (gap_int ..), gap_value, gap_value]
  tendsto_clip_cut x t := by rw [← agrees]; exact tendsto_ramp x t

end CutProof

lemma cutAPI : CutAPI where
  cuts _ _ := CutProof.theory

end Conjectures.Bsd.SeedC03.HeckeWeil.AR

noncomputable section
namespace Conjectures.Bsd.SeedC03.HeckeWeil.AR

open MeasureTheory Filter Set
open scoped ENNReal Topology

/-- Shifted lattice with compatible extended directed gap. -/
class ELat (X : Type*) extends Lattice X where
  eGap : X → X → ℝ≥0∞
  move : X → ℝ → X
  mass : ℝ
  mass_nonneg : 0 ≤ mass
  eGap_zero {x y} : eGap x y = 0 ↔ x ≤ y
  eGap_chain {x y z} : x ≤ y → y ≤ z → eGap z x = eGap z y + eGap y x
  eGap_inf (x y) : eGap x (x ⊓ y) = eGap x y
  eGap_sup (x y) : eGap (x ⊔ y) y = eGap x y
  move_zero (x) : move x 0 = x
  move_move (x s t) : move (move x s) t = move x (s + t)
  monotone_move (x) : Monotone (move x)
  eGap_move (x y s) : eGap (move x s) (move y s) = eGap x y
  eGap_move_self (x) {s} : 0 ≤ s → eGap (move x s) x = ENNReal.ofReal (mass * s)
export ELat (eGap move)

namespace ELat

variable {X : Type*} [ELat X]

def eCall (x y : X) (s : ℝ) : ℝ≥0∞ := eGap y (move x s)

def eD1 (x y : X) : ℝ≥0∞ := eGap x y + eGap y x

def eDsq (x y : X) : ℝ≥0∞ :=
  2 * ∫⁻ s in Ioi 0, eCall x y s + eCall y x s

def eD (x y : X) : ℝ≥0∞ := eDsq x y ^ (2⁻¹ : ℝ)

/-- Sequential completeness of the quadratic metric. -/
class Full (X : Type*) [ELat X] : Prop where
  complete (u : ℕ → X)
    (h : Tendsto (fun p : ℕ × ℕ => eD (u p.1) (u p.2)) atTop (𝓝 0)) :
    ∃ x, Tendsto (fun n => eD (u n) x) atTop (𝓝 0)

/-- Stronger but elementary condition. -/
def Full1 (X : Type*) [ELat X] : Prop :=
  ∀ u : ℕ → X, Tendsto (fun p : ℕ × ℕ => eD1 (u p.1) (u p.2)) atTop (𝓝 0) →
    ∃ x, Tendsto (fun n => eD1 (u n) x) atTop (𝓝 0)

/-- Finite-distance component. -/
structure Part (o : X) where
  val : X
  near : eD val o < ⊤
theorem Part.ext {o : X} {x y : Part o} (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl
instance (o : X) : CoeOut (Part o) X := ⟨Part.val⟩

end Conjectures.Bsd.SeedC03.HeckeWeil.AR.ELat

noncomputable section
namespace Conjectures.Bsd.SeedC03.HeckeWeil.AR

namespace ELat
open scoped ENNReal

variable {X : Type*} [ELat X]

@[simp] lemma eGap_self (x : X) : eGap x x = 0 := eGap_zero.mpr le_rfl

lemma eGap_mono_left {x y : X} (h : x ≤ y) (z : X) : eGap x z ≤ eGap y z := by
  rw [← eGap_sup x, ← eGap_sup y, eGap_chain le_sup_right (sup_le_sup h le_rfl)]
  exact le_add_self

lemma eGap_anti_right (x : X) {y z : X} (h : y ≤ z) : eGap x z ≤ eGap x y := by
  rw [← eGap_inf x, ← eGap_inf x y, eGap_chain (inf_le_inf le_rfl h) inf_le_left]
  exact le_self_add

lemma eGap_mono {x y z w : X} (hx : x ≤ y) (hz : w ≤ z) : eGap x z ≤ eGap y w :=
  (eGap_mono_left hx z).trans (eGap_anti_right y hz)

lemma eGap_triangle (x y z : X) : eGap x z ≤ eGap x y + eGap y z := by
  calc
    _ ≤ eGap x (x ⊓ y ⊓ z) := eGap_anti_right _ inf_le_right
    _ = eGap x y + eGap (x ⊓ y) z := by
      rw [eGap_chain (show x ⊓ y ⊓ z ≤ x ⊓ y from inf_le_left) inf_le_left,
        eGap_inf, eGap_inf]
    _ ≤ _ := add_le_add le_rfl (eGap_mono_left inf_le_right _)

lemma eGap_inf_right_le (x y z : X) : eGap (x ⊓ z) (y ⊓ z) ≤ eGap x y := by
  rw [← eGap_inf]
  have : x ⊓ z ⊓ (y ⊓ z) = x ⊓ z ⊓ y := by
    rw [inf_comm y, ← inf_assoc, inf_right_idem]
  rw [this, eGap_inf]
  exact eGap_mono_left inf_le_left _

lemma eGap_sup_right_le (x y z : X) : eGap (x ⊔ z) (y ⊔ z) ≤ eGap x y := by
  rw [← eGap_sup, sup_assoc, sup_comm y, sup_left_idem, eGap_sup]
  exact eGap_anti_right _ le_sup_right

lemma eD1_comm (x y : X) : eD1 x y = eD1 y x := add_comm ..

@[simp] lemma eD1_self (x : X) : eD1 x x = 0 := by simp [eD1]

@[simp] lemma eD1_zero {x y : X} : eD1 x y = 0 ↔ x = y := by
  simp [eD1, eGap_zero, ← le_antisymm_iff]

lemma eGap_le_eD1 (x y : X) : eGap x y ≤ eD1 x y := le_self_add

lemma eD1_triangle (x y z : X) : eD1 x z ≤ eD1 x y + eD1 y z := by
  unfold eD1
  refine (add_le_add (eGap_triangle x y z) (eGap_triangle z y x)).trans ?_
  exact le_of_eq (by ac_rfl)

@[simp] lemma move_le_move_iff {x y : X} {s : ℝ} : move x s ≤ move y s ↔ x ≤ y := by
  rw [← eGap_zero, eGap_move, eGap_zero]

lemma move_mono (s : ℝ) : Monotone (fun x : X => move x s) :=
  fun _ _ h => move_le_move_iff.mpr h

@[simp] lemma move_move_neg (x : X) (s : ℝ) : move (move x s) (-s) = x := by
  rw [move_move, add_neg_cancel, move_zero]

@[simp] lemma move_neg_move (x : X) (s : ℝ) : move (move x (-s)) s = x := by
  rw [move_move, neg_add_cancel, move_zero]

def moveIso (s : ℝ) : X ≃o X where
  toFun x := move x s
  invFun x := move x (-s)
  left_inv _ := move_move_neg ..
  right_inv _ := move_neg_move ..
  map_rel_iff' := move_le_move_iff

lemma move_inf (x y : X) (s : ℝ) : move (x ⊓ y) s = move x s ⊓ move y s :=
  (moveIso s).map_inf ..

lemma move_sup (x y : X) (s : ℝ) : move (x ⊔ y) s = move x s ⊔ move y s :=
  (moveIso s).map_sup ..

lemma eGap_move_left (x y : X) (s : ℝ) :
    eGap (move x s) y = eGap x (move y (-s)) := by
  rw [← eGap_move _ _ (-s), move_move_neg]

lemma eGap_move_self_eq (x : X) (s : ℝ) :
    eGap (move x s) x = ENNReal.ofReal (mass X * s) := by
  rcases le_total 0 s with hs | hs
  · exact eGap_move_self x hs
  · rw [ENNReal.ofReal_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos mass_nonneg hs), eGap_zero]
    exact (monotone_move x hs).trans_eq (move_zero x)

lemma antitone_eCall (x y : X) : Antitone (eCall x y) :=
  fun _ _ h => eGap_anti_right _ (monotone_move x h)

open MeasureTheory Set

lemma eD_comm (x y : X) : eD x y = eD y x := by
  unfold eD eDsq
  simp_rw [add_comm (eCall x y _)]

@[simp] lemma eD_self (x : X) : eD x x = 0 := by
  have hzero : ∀ᵐ s ∂(volume.restrict (Ioi 0)), eCall x x s + eCall x x s = 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have h : x ≤ move x s := (move_zero x).symm.trans_le (monotone_move x (le_of_lt hs))
    simp [eCall, eGap_zero.mpr h]
  simp [eD, eDsq, lintegral_congr_ae hzero]

lemma sq_eD (x y : X) : eD x y ^ 2 = eDsq x y := by
  rw [eD, ← ENNReal.rpow_mul_natCast]
  norm_num

end Conjectures.Bsd.SeedC03.HeckeWeil.AR.ELat

noncomputable section
namespace Conjectures.Bsd.SeedC03.HeckeWeil.AR

universe u
open Filter Set
open scoped Topology ENNReal

namespace ELat

/-- Metric theory. -/
class Theory (X : Type*) [ELat X] : Prop where
  eD_triangle (x y z : X) : eD x z ≤ eD x y + eD y z
  eD_zero {x y : X} : eD x y = 0 ↔ x = y
  eD1_le {x y : X} (h : eD x y < ⊤) :
    eD1 x y ≤ ENNReal.ofReal (Real.sqrt (mass X)) * eD x y
  eD_inf_right_le (x y z : X) : eD (x ⊓ z) (y ⊓ z) ≤ eD x y
  eD_sup_right_le (x y z : X) : eD (x ⊔ z) (y ⊔ z) ≤ eD x y
  eD_move (x y : X) (s : ℝ) : eD (move x s) (move y s) = eD x y
  eD_move_self (x : X) (s : ℝ) :
    eD (move x s) x = ENNReal.ofReal (Real.sqrt (mass X) * |s|)
  continuous_eCall (x y : X) : Continuous (eCall x y)
  /-- A comparison via both oriented calls (rescaling allowed). -/
  eD_le_of_calls {x y z w : X} {c : ℝ} (hc : 0 < c)
      (h₁ : ∀ s : ℝ, 0 < s → eCall x y (c * s) ≤ ENNReal.ofReal c * eCall z w s)
      (h₂ : ∀ s : ℝ, 0 < s → eCall y x (c * s) ≤ ENNReal.ofReal c * eCall w z s) :
    eD x y ≤ ENNReal.ofReal c * eD z w
  eD_le_liminf {u v : ℕ → X} {x y : X}
      (hu : Tendsto (fun n => eD1 (u n) x) atTop (𝓝 0))
      (hv : Tendsto (fun n => eD1 (v n) y) atTop (𝓝 0)) :
    eD x y ≤ liminf (fun n => eD (u n) (v n)) atTop
  full_of_full1 : Full1 X → Full X

export Theory (eD_triangle eD_zero eD1_le eD_inf_right_le eD_sup_right_le
  eD_move eD_move_self continuous_eCall eD_le_of_calls eD_le_liminf full_of_full1)
@[simp] lemma theory_eD_zero {X : Type*} [ELat X] [Theory X] {x y : X} :
    eD x y = 0 ↔ x = y := Theory.eD_zero
@[simp] lemma theory_eD_move {X : Type*} [ELat X] [Theory X] (x y : X) (s : ℝ) :
    eD (move x s) (move y s) = eD x y := Theory.eD_move x y s

variable {X : Type*} [ELat X]

structure PartSpec (o : X) [BT (Part o)] : Prop where
  le_iff_val {x y : Part o} : x ≤ y ↔ x.val ≤ y.val
  val_inf (x y : Part o) : (x ⊓ y).val = x.val ⊓ y.val
  val_sup (x y : Part o) : (x ⊔ y).val = x.val ⊔ y.val
  val_zero : (0 : Part o).val = o
  val_shift (x : Part o) (s : ℝ) : (shift x s).val = move x.val s
  rate : AR.rate (Part o) = mass X
  eGap_val (x y : Part o) : eGap x.val y.val = ENNReal.ofReal (gap x y)
  eD_val (x y : Part o) : eD x.val y.val = edist x y

end ELat

open ELat in
/-- Extended distances and geometry on components. -/
class ExtendedAPI : Prop where
  theory (X : Type u) [ELat X] : Theory X
  geometry {X : Type u} [ELat X] [Full X] (o : X) : ∃ _ : BT (Part o), PartSpec o

instance extendedTheory (X : Type u) [ELat X] [ExtendedAPI.{u}] : ELat.Theory X :=
  ExtendedAPI.theory X

namespace ELat.Part

variable [ExtendedAPI.{u}] {X : Type u} [ELat X] [Full X] {o : X}

instance : BT (Part o) := (ExtendedAPI.geometry o).choose

lemma spec (o : X) : PartSpec o := (ExtendedAPI.geometry o).choose_spec

lemma le_iff_val {x y : Part o} : x ≤ y ↔ x.val ≤ y.val := (spec o).le_iff_val

@[simp] lemma val_inf (x y : Part o) : (x ⊓ y).val = x.val ⊓ y.val := (spec o).val_inf ..

@[simp] lemma val_sup (x y : Part o) : (x ⊔ y).val = x.val ⊔ y.val := (spec o).val_sup ..

@[simp] lemma val_zero : (0 : Part o).val = o := (spec o).val_zero

@[simp] lemma val_shift (x : Part o) (s : ℝ) : (shift x s).val = move x.val s :=
  (spec o).val_shift ..

@[simp] lemma val_anchor (o : X) (s : ℝ) : (anchor s : Part o).val = move o s := by
  simp [anchor]

@[simp] lemma rate_part (o : X) : rate (Part o) = mass X := (spec o).rate

lemma eGap_val (x y : Part o) : eGap x.val y.val = ENNReal.ofReal (gap x y) :=
  (spec o).eGap_val ..

lemma eD_val (x y : Part o) : eD x.val y.val = edist x y := (spec o).eD_val ..

end ELat.Part

namespace ELat

variable (X : Type*) [ELat X] [Theory X]

/-- To make an instance if desired on a concrete type. -/
abbrev emetric : EMetricSpace X where
  edist := eD
  edist_self := eD_self
  edist_comm := eD_comm
  edist_triangle := eD_triangle
  eq_of_edist_eq_zero := eD_zero.mp

end Conjectures.Bsd.SeedC03.HeckeWeil.AR.ELat

noncomputable section
namespace Conjectures.Bsd.SeedC03.HeckeWeil.AR

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace ELat.Raw

variable {X : Type*} [ELat X]

lemma eD1_move (x y : X) (s : ℝ) : eD1 (move x s) (move y s) = eD1 x y := by
  rw [eD1, eD1, eGap_move, eGap_move]

lemma gap_shift (x : X) (s t : ℝ) :
    eGap (move x s) (move x t) = ENNReal.ofReal (mass X * (s - t)) := by
  rw [← eGap_move _ _ (-t), move_move_neg, move_move, eGap_move_self_eq, sub_eq_add_neg]

lemma eCall_triangle (x y z : X) (s t : ℝ) :
    eCall x z (s + t) ≤ eCall x y s + eCall y z t := by
  rw [eCall, eCall, add_comm (eGap y _), ← move_move, ← eGap_move y _ t]
  exact eGap_triangle ..

lemma eGap_change (x y z w : X) :
    eGap x y ≤ eGap z w + (eD1 x z + eD1 y w) := by
  apply (eGap_triangle x z y).trans
  rw [add_left_comm, eD1_comm y w]
  exact add_le_add (eGap_le_eD1 ..)
    ((eGap_triangle ..).trans (add_le_add le_rfl (eGap_le_eD1 ..)))

section
variable {ι : Type*} {l : Filter ι} {u v : ι → X} {x y : X}

lemma tendsto_eGap (hu : Tendsto (fun i => eD1 (u i) x) l (𝓝 0))
    (hv : Tendsto (fun i => eD1 (v i) y) l (𝓝 0)) :
    Tendsto (fun i => eGap (u i) (v i)) l (𝓝 (eGap x y)) := by
  have h := hu.add hv
  rw [zero_add] at h
  have k := h.const_add (eGap x y)
  have k' := ENNReal.Tendsto.sub (tendsto_const_nhds (x := eGap x y)) h (by simp)
  rw [add_zero] at k; rw [tsub_zero] at k'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le k' k (fun i => ?_) (fun _ => eGap_change ..)
  rw [eD1_comm, eD1_comm (v _)]
  exact tsub_le_iff_right.mpr (eGap_change ..)

lemma tendsto_eCall (hu : Tendsto (fun i => eD1 (u i) x) l (𝓝 0))
    (hv : Tendsto (fun i => eD1 (v i) y) l (𝓝 0)) (s : ℝ) :
    Tendsto (fun i => eCall (u i) (v i) s) l (𝓝 (eCall x y s)) :=
  tendsto_eGap hv (by simpa only [eD1_move])

lemma eCall_cont (x y : X) : Continuous (eCall x y) := by
  refine continuous_iff_continuousAt.mpr fun s => tendsto_eGap (by simp) ?_
  have h : Continuous (fun t => eD1 (move x t) (move x s)) := by
    simp only [eD1, gap_shift]
    have := ENNReal.continuous_ofReal
    exact (this.comp (continuous_const.mul (continuous_id.sub continuous_const))).add
      (this.comp (continuous_const.mul (continuous_const.sub continuous_id)))
  simpa only [eD1_self] using h.tendsto s
end

lemma eCall_bound (x y : X) (s : ℝ) :
    eCall x y s * ENNReal.ofReal s ≤ eD x y ^ 2 := by
  rw [sq_eD, eDsq]
  apply le_trans _ (le_mul_of_one_le_left' (by norm_num : (1 : ℝ≥0∞) ≤ 2))
  rw [show ENNReal.ofReal s = volume (Ioc 0 s) by simp, ← setLIntegral_const]
  exact le_trans (setLIntegral_mono' measurableSet_Ioc fun _ ht =>
    (antitone_eCall x y ht.2).trans le_self_add) (lintegral_mono_set Ioc_subset_Ioi_self)

lemma eGap_lt {x y : X} (h : eD x y < ⊤) : eGap y x < ⊤ := by
  apply (eGap_triangle y (move x 1) x).trans_lt
  rw [eGap_move_self_eq, ENNReal.add_lt_top]
  refine ⟨?_, ENNReal.ofReal_lt_top⟩
  simpa only [ENNReal.ofReal_one, mul_one, eCall] using
    (eCall_bound x y 1).trans_lt (ENNReal.pow_lt_top h)

lemma le_of_zero {x y : X} (h : eD x y = 0) : y ≤ x := by
  have k (s : ℝ) (hs : 0 < s) : eCall x y s ≤ 0 := by
    have g := eCall_bound x y s
    simpa [h, hs.not_ge] using g
  have g := le_of_tendsto (((eCall_cont x y).tendsto 0).mono_left (nhdsWithin_le_nhds
    (s := Ioi 0))) (eventually_nhdsWithin_of_forall k)
  simpa [eCall, move_zero, eGap_zero] using g

lemma zero_iff {x y : X} : eD x y = 0 ↔ x = y :=
  ⟨fun h => le_antisymm (le_of_zero ((eD_comm y x).trans h)) (le_of_zero h), by rintro rfl; simp⟩

def density (x y : X) (s : ℝ) := 2 * (eCall x y s + eCall y x s)

lemma measurable_density (x y : X) : Measurable (density x y) :=
  measurable_const.mul ((eCall_cont ..).measurable.add (eCall_cont ..).measurable)

lemma sq_density (x y : X) : eD x y ^ 2 = ∫⁻ s in Ioi 0, density x y s := by
  rw [sq_eD, eDsq]
  exact (lintegral_const_mul _ ((eCall_cont ..).measurable.add (eCall_cont ..).measurable)).symm

lemma sq_scaled (x y : X) {a : ℝ} (ha : 0 < a) :
    eD x y ^ 2 = ENNReal.ofReal a * ∫⁻ s in Ioi 0, density x y (a * s) := by
  rw [sq_density]
  conv_lhs => rw [← Real.smul_map_volume_mul_left ha.ne']
  rw [abs_of_pos ha, Measure.restrict_smul, lintegral_smul_measure,
    setLIntegral_map (g := fun s => a * s) measurableSet_Ioi (measurable_density ..)
      (by fun_prop),
    show (fun s => a * s) ⁻¹' Ioi 0 = Ioi 0 from Set.ext fun _ => mul_pos_iff_of_pos_left ha]
  rfl

/-- After rescaling the integration variable by the distance,
the density integrates to the distance itself. -/
lemma scaled_eq {x y : X} {a : ℝ} (ha : 0 < a) (he : ENNReal.ofReal a = eD x y) :
    ∫⁻ s in Ioi 0, density x y (a * s) = eD x y := by
  apply (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr ha).ne' ENNReal.ofReal_ne_top).mp
  rw [← sq_scaled x y ha, he, sq]

lemma density_triangle (x y z : X) (s t : ℝ) :
    density x z (s + t) ≤ density x y s + density y z t := by
  rw [density, density, density, ← mul_add, add_add_add_comm]
  apply mul_le_mul_right
  apply add_le_add (eCall_triangle ..)
  rw [add_comm s, add_comm (eCall y x s)]
  exact eCall_triangle ..

lemma triangle (x y z : X) : eD x z ≤ eD x y + eD y z := by
  rcases eq_or_ne x y with rfl | hx
  · simp
  rcases eq_or_ne y z with rfl | hy
  · simp
  rcases eq_or_ne (eD x y) ⊤ with h | h
  · simp [h]
  rcases eq_or_ne (eD y z) ⊤ with k | k
  · simp [k]
  let a := (eD x y).toReal
  let b := (eD y z).toReal
  have ha : 0 < a := ENNReal.toReal_pos (mt zero_iff.mp hx) h
  have hb : 0 < b := ENNReal.toReal_pos (mt zero_iff.mp hy) k
  apply (ENNReal.pow_le_pow_left_iff (by decide : 2 ≠ 0)).mp
  rw [sq_scaled x z (add_pos ha hb), ENNReal.ofReal_add ha.le hb.le,
    ENNReal.ofReal_toReal h, ENNReal.ofReal_toReal k, sq]
  apply mul_le_mul_right
  rw [← scaled_eq ha (ENNReal.ofReal_toReal h), ← scaled_eq hb (ENNReal.ofReal_toReal k),
    ← lintegral_add_left (f := fun s => density x y (a * s))
      ((measurable_density ..).comp (measurable_const.mul measurable_id'))]
  exact lintegral_mono fun s => by simp only [add_mul]; exact density_triangle ..

lemma compare {x y z w : X} {c : ℝ} (hc : 0 < c)
    (h₁ : ∀ s : ℝ, 0 < s → eCall x y (c * s) ≤ ENNReal.ofReal c * eCall z w s)
    (h₂ : ∀ s : ℝ, 0 < s → eCall y x (c * s) ≤ ENNReal.ofReal c * eCall w z s) :
    eD x y ≤ ENNReal.ofReal c * eD z w := by
  apply (ENNReal.pow_le_pow_left_iff (by decide : 2 ≠ 0)).mp
  rw [sq_scaled x y hc, mul_pow, sq_density, sq, mul_assoc,
    ← lintegral_const_mul _ (measurable_density ..)]
  apply mul_le_mul_right
  refine setLIntegral_mono' measurableSet_Ioi fun s hs => ?_
  simp only [density]
  rw [mul_left_comm (ENNReal.ofReal _), mul_add (ENNReal.ofReal _)]
  exact mul_le_mul_right (add_le_add (h₁ s hs) (h₂ s hs)) _

lemma liminf_bound {u v : ℕ → X} {x y : X}
    (hu : Tendsto (fun n => eD1 (u n) x) atTop (𝓝 0))
    (hv : Tendsto (fun n => eD1 (v n) y) atTop (𝓝 0)) :
    eD x y ≤ liminf (fun n => eD (u n) (v n)) atTop := by
  apply (ENNReal.pow_le_pow_left_iff (by decide : 2 ≠ 0)).mp
  have mono : Monotone (fun a : ℝ≥0∞ => a ^ 2) := fun _ _ h => pow_le_pow_left₀ bot_le h _
  rw [mono.map_liminf_of_continuousAt _ ((ENNReal.continuous_pow 2).continuousAt)]
  simp only [Function.comp_def, sq_density]
  refine le_trans ?_ (lintegral_liminf_le fun i => measurable_density ..)
  refine lintegral_mono fun s => ge_of_eq (Tendsto.liminf_eq ?_)
  exact ((ENNReal.continuous_const_mul (by simp)).tendsto _).comp
    ((tendsto_eCall hu hv s).add (tendsto_eCall hv hu s))

end Conjectures.Bsd.SeedC03.HeckeWeil.AR.ELat.Raw

noncomputable section
namespace Conjectures.Bsd.SeedC03.HeckeWeil.AR

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace ELat.Raw

variable {X : Type*} [ELat X]

lemma compare' (x y z w : X)
    (h : ∀ s, 0 ≤ s → eCall x y s ≤ eCall z w s)
    (k : ∀ s, 0 ≤ s → eCall y x s ≤ eCall w z s) :
    eD x y ≤ eD z w := by
  apply (ENNReal.pow_le_pow_left_iff (by decide : 2 ≠ 0)).mp
  rw [sq_density, sq_density]
  exact setLIntegral_mono' measurableSet_Ioi fun s hs =>
    mul_le_mul_right (add_le_add (h s (le_of_lt hs)) (k s (le_of_lt hs))) _

lemma self_le_move (x : X) {s : ℝ} (hs : 0 ≤ s) : x ≤ move x s :=
  (move_zero _).symm.trans_le (monotone_move _ hs)

lemma inf_le (x y z : X) : eD (x ⊓ z) (y ⊓ z) ≤ eD x y := by
  apply compare' <;> intro s hs <;> rw [eCall, eCall, move_inf] <;>
    exact (eGap_anti_right _ (inf_le_inf le_rfl (self_le_move z hs))).trans (eGap_inf_right_le ..)

lemma sup_le' (x y z : X) : eD (x ⊔ z) (y ⊔ z) ≤ eD x y := by
  apply compare' <;> intro s hs <;> rw [eCall, eCall, move_sup] <;>
    exact (eGap_anti_right _ (sup_le_sup le_rfl (self_le_move z hs))).trans (eGap_sup_right_le ..)

lemma move_both (x y : X) (t : ℝ) : eD (move x t) (move y t) = eD x y := by
  have h (x y : X) (s : ℝ) : eCall (move x t) (move y t) s = eCall x y s := by
    rw [eCall, eCall, move_move, add_comm, ← move_move, eGap_move]
  simp only [eD, eDsq, h]

lemma near_move_pos (x : X) {t : ℝ} (ht : 0 ≤ t) : eD x (move x t) < ⊤ := by
  let c := eGap (move x t) x
  have hc : c < ⊤ := (eGap_move_self_eq x t).trans_lt ENNReal.ofReal_lt_top
  classical
  let f := (Ioc 0 t).indicator (fun _ => c)
  have k : ∫⁻ s, f s < ⊤ := by
    rw [lintegral_indicator measurableSet_Ioc, setLIntegral_const, Real.volume_Ioc]
    exact ENNReal.mul_lt_top hc ENNReal.ofReal_lt_top
  suffices h : eD x (move x t) ^ 2 < ⊤ by
    by_contra! g
    simp [top_unique g] at h
  rw [sq_eD, eDsq]
  apply ENNReal.mul_lt_top (by simp)
  refine lt_of_le_of_lt ?_ (lt_of_le_of_lt (setLIntegral_le_lintegral (Ioi 0) _) k)
  refine setLIntegral_mono' measurableSet_Ioi fun s hs => ?_
  simp only [eCall, eGap_zero.mpr ((self_le_move x ht).trans
    (self_le_move _ (le_of_lt hs))), add_zero]
  rcases le_total s t with h | h
  · rw [show f s = c from Set.indicator_of_mem (show s ∈ Ioc 0 t from ⟨hs, h⟩) _]
    exact eGap_anti_right _ (self_le_move x (le_of_lt hs))
  · rw [eGap_zero.mpr (monotone_move x h)]
    exact bot_le

lemma near_move (x : X) (s : ℝ) : eD (move x s) x < ⊤ := by
  rcases le_total 0 s with h | h
  · rw [eD_comm]
    exact near_move_pos x h
  · rw [← move_both _ _ (-s), move_move_neg]
    exact near_move_pos x (neg_nonneg.mpr h)

lemma trans {x y z : X} (h : eD x y < ⊤) (k : eD y z < ⊤) : eD x z < ⊤ :=
  (triangle x y z).trans_lt (ENNReal.add_lt_top.mpr ⟨h, k⟩)

/-! ## Finite-distance components -/

variable {o : X}

lemma near (x y : Part o) : eD x.val y.val < ⊤ :=
  trans x.near ((eD_comm ..).trans_lt y.near)

lemma val_inj : Function.Injective (Part.val (o := o)) := fun _ _ => Part.ext

local instance metric : MetricSpace (Part o) where
  dist x y := (eD x.val y.val).toReal
  dist_self x := by simp
  dist_comm x y := by rw [eD_comm]
  dist_triangle x y z := by
    rw [← ENNReal.toReal_add (near ..).ne (near ..).ne]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨(near ..).ne, (near ..).ne⟩) (triangle ..)
  edist x y := eD x.val y.val
  edist_dist x y := (ENNReal.ofReal_toReal (near ..).ne).symm
  eq_of_dist_eq_zero h := val_inj (zero_iff.mp ((ENNReal.toReal_eq_zero_iff ..).mp h
    |>.resolve_right (near ..).ne))

lemma ed (x y : Part o) : ENNReal.ofReal (dist x y) = eD x.val y.val :=
  ENNReal.ofReal_toReal (near ..).ne

local instance : Zero (Part o) := ⟨⟨o, by simp⟩⟩

local instance : LE (Part o) := ⟨fun x y => x.val ≤ y.val⟩
local instance : LT (Part o) := ⟨fun x y => x.val < y.val⟩

local instance : Min (Part o) := ⟨fun x y => ⟨x.val ⊓ y.val, by
  refine trans ?_ y.near
  simpa using (inf_le x.val y.val y.val).trans_lt (near ..)⟩⟩
local instance : Max (Part o) := ⟨fun x y => ⟨x.val ⊔ y.val, by
  refine trans ?_ y.near
  simpa using (sup_le' x.val y.val y.val).trans_lt (near ..)⟩⟩

local instance : Lattice (Part o) :=
  Function.Injective.lattice Part.val val_inj Iff.rfl Iff.rfl (fun _ _ => rfl) (fun _ _ => rfl)

/-- Real value of the gap on this component (finite by `eGap_lt`). -/
def g (x y : Part o) : ℝ := (eGap x.val y.val).toReal

lemma g_inf (x y : Part o) : g x (x ⊓ y) = g x y :=
  congrArg ENNReal.toReal (eGap_inf ..)

lemma g_sup (x y : Part o) : g (x ⊔ y) y = g x y :=
  congrArg ENNReal.toReal (eGap_sup ..)

lemma g_chain {x y z : Part o} (h : x ≤ y) (k : y ≤ z) :
    g z x = g z y + g y x := by
  unfold g
  rw [eGap_chain h k, ENNReal.toReal_add (eGap_lt (near ..)).ne (eGap_lt (near ..)).ne]

local instance : Len (Part o) := ⟨fun x => g x 0 - g 0 x⟩

lemma len_via {x z : Part o} (h : z ≤ x) (k : z ≤ 0) :
    len x = g x z - g 0 z := by
  change g x 0 - g 0 x = _
  rw [g_chain (le_inf h k) inf_le_left, g_chain (le_inf h k) inf_le_right,
    g_inf, inf_comm x, g_inf]
  ring

lemma g_of_le {x y : Part o} (h : x ≤ y) :
    g y x = len y - len x := by
  rw [len_via ((@inf_le_left _ _ x 0).trans h) inf_le_right,
    len_via inf_le_left inf_le_right, g_chain inf_le_left h]
  ring

local instance : ValLat (Part o) where
  len_mono _ _ h := sub_nonneg.mp ((g_of_le h).symm ▸ ENNReal.toReal_nonneg)
  len_val x y := by
    have k := (g_inf x y).trans (g_sup x y).symm
    rw [g_of_le inf_le_left, g_of_le le_sup_right] at k
    linarith

lemma g_gap (x y : Part o) : g x y = gap x y :=
  (g_inf ..).symm.trans (g_of_le inf_le_left)

lemma eg (x y : Part o) : eGap x.val y.val = ENNReal.ofReal (gap x y) := by
  rw [← g_gap, g, ENNReal.ofReal_toReal (eGap_lt (near ..)).ne]

local instance : Shift (Part o) where
  shift x s := ⟨move x.val s, trans (near_move ..) x.near⟩
  rate := mass X

local instance : ShiftLat (Part o) where
  shift_zero _ := val_inj (move_zero _)
  shift_shift _ _ _ := val_inj (move_move ..)
  rate_nonneg := mass_nonneg
  len_zero := sub_self _
  len_shift x s := by
    rw [← sub_eq_iff_eq_add', ← gap_sub_rev, ← g_gap, ← g_gap]
    change (eGap (move x.val s) x.val).toReal - (eGap x.val (move x.val s)).toReal = mass X * s
    rw [eGap_move_self_eq, ← eGap_move _ _ (-s), move_move_neg, eGap_move_self_eq, mul_neg]
    simp only [ENNReal.toReal_ofReal']
    cases le_total 0 (mass X * s) with
    | inl h => rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    | inr h => rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
  shift_mono s _ _ h := move_mono s h
  monotone_shift x := monotone_move x.val

lemma ec (x y : Part o) (s : ℝ) :
    ENNReal.ofReal (call x y s) = eCall x.val y.val s :=
  (eg y (shift x s)).symm

/-- Thus can now view the metric on the component as a regular area metric,
even before imposing completeness. Gives the exact translation formula
and `eD1` ≤ (square root mass) × `eD`. -/
lemma area (o : X) : AreaMetric (Part o) := AreaMetric.of_ennreal fun x y => by
  simp only [ENNReal.ofReal_pow dist_nonneg, ed, sq_eD, eDsq, ec]

lemma move_self (x : X) (s : ℝ) :
    eD (move x s) x = ENNReal.ofReal (Real.sqrt (mass X) * |s|) :=
  (ed (shift (0 : Part x) s) 0).symm.trans
    (congrArg ENNReal.ofReal ((area x).dist_moved ..))

lemma linear_bound {x y : X} (h : eD x y < ⊤) :
    eD1 x y ≤ ENNReal.ofReal (Real.sqrt (mass X)) * eD x y := by
  have aux (p q : Part y) :
      eD1 p.val q.val ≤ ENNReal.ofReal (Real.sqrt (mass X)) * eD p.val q.val := by
    rw [eD1, eg, eg, ← ENNReal.ofReal_add (gap_nonneg ..) (gap_nonneg ..),
      ← ed, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    exact ENNReal.ofReal_le_ofReal ((area y).d1_bound p q)
  exact aux ⟨x, h⟩ 0

/-- `eD1` completeness suffices by lower semicontinuity. -/
lemma full1 (h : Full1 X) : Full X := by
  refine ⟨fun u hu => ?_⟩
  have hu₁ : Tendsto (fun p : ℕ × ℕ => eD1 (u p.1) (u p.2)) atTop (𝓝 0) := by
    have k := ((ENNReal.continuous_const_mul (ENNReal.ofReal_ne_top
      (r := Real.sqrt (mass X)))).tendsto _).comp hu
    rw [mul_zero] at k
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds k
      (.of_forall fun _ => bot_le) ((hu.eventually_lt_const ENNReal.zero_lt_top).mono
        fun _ => linear_bound)
  obtain ⟨x, hx⟩ := h u hu₁
  refine ⟨x, ENNReal.tendsto_nhds_zero.mpr (fun ε hε => ?_)⟩
  obtain ⟨⟨a, b⟩, k⟩ := eventually_atTop.mp (hu.eventually_lt_const hε)
  filter_upwards [eventually_ge_atTop a] with n hn
  apply (liminf_bound (u := fun _ => u n) (by simp) hx).trans
  exact liminf_le_of_frequently_le ((eventually_ge_atTop b).mono fun m hm =>
    (k (n, m) ⟨hn, hm⟩).le).frequently

local instance [Full X] : CompleteSpace (Part o) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  rw [cauchySeq_iff_tendsto_dist_atTop_0] at hu
  have h := (ENNReal.continuous_ofReal.tendsto _).comp hu
  simp only [Function.comp_def, ed, ENNReal.ofReal_zero] at h
  obtain ⟨x, hx⟩ := Full.complete (fun n => (u n).val) h
  obtain ⟨n, hn⟩ := (hx.eventually_lt_const ENNReal.zero_lt_top).exists
  refine ⟨⟨x, trans ((eD_comm ..).trans_lt hn) (u n).near⟩, ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  have hh := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hx
  rw [ENNReal.toReal_zero] at hh
  exact hh

lemma geometry [Full X] (o : X) : ∃ _ : BT (Part o), PartSpec o :=
  letI inst := (area o).bt
  ⟨inst,
    { le_iff_val := Iff.rfl
      val_inf := fun _ _ => rfl
      val_sup := fun _ _ => rfl
      val_zero := rfl
      val_shift := fun _ _ => rfl
      rate := rfl
      eGap_val := eg
      eD_val := fun _ _ => rfl }⟩

lemma theory (X : Type*) [ELat X] : Theory X where
  eD_triangle := triangle
  eD_zero := zero_iff
  eD1_le := linear_bound
  eD_inf_right_le := inf_le
  eD_sup_right_le := sup_le'
  eD_move := move_both
  eD_move_self := move_self
  continuous_eCall := eCall_cont
  eD_le_of_calls := compare
  eD_le_liminf := liminf_bound
  full_of_full1 := full1

end ELat.Raw

theorem extendedAPI : ExtendedAPI where
  theory := ELat.Raw.theory
  geometry := ELat.Raw.geometry

end Conjectures.Bsd.SeedC03.HeckeWeil.AR

noncomputable section
namespace Conjectures.Bsd.SeedC03.HeckeWeil.AR

open Set Filter MeasureTheory
open scoped ENNReal Topology

section
variable {X : Type*} [Flags X] [CutTheory X] [LawTheory X] [StrikeAPI]

/-- The pairing itself satisfies a layer formula. Just use the scores representing
a common maximal flat; use layers of the first score in the product. -/
lemma layer_pair_eq (x y : X) :
    Integrable (layer (fun U => pair (ind U) y) x) ∧
    (∫ t, layer (fun U => pair (ind U) y) x t) = pair x y := by
  obtain ⟨S, d, hx, hy⟩ := exists_maxFlat_pair x y
  obtain ⟨μ, h⟩ := d.law zero_le_one
  have := h.finite
  let K (ω : X → ℝ) := Layers.ker (fun _ => ω y) (ω x)
  have k (ω : X → ℝ) := Layers.ker_integral (continuous_const (y := ω y)) (ω x)
  have i ω : (∫ t, K ω t) = ω x * ω y := by simpa using (k ω).2
  have n ω : (∫ t, ‖K ω t‖) = |ω x * ω y| := by
    have e t : ‖K ω t‖ = ((Ioc 0 (ω x)).indicator (fun _ => |ω y|) t +
        (Ioc (ω x) 0).indicator (fun _ => |ω y|) t) := by
      simp only [K, Layers.ker, indicator_apply, mem_Ioc, Real.norm_eq_abs]
      grind
    simp only [e]
    have f (a b : ℝ) := (Continuous.integrableOn_Ioc (a := a) (b := b)
      (μ := volume) (continuous_const (y := |ω y|))).integrable_indicator measurableSet_Ioc
    rw [integral_add (f ..) (f ..)]
    simp [integral_indicator_const _ measurableSet_Ioc, abs_mul, ← add_mul]
  -- Fubini.
  have im {w} (hw : w ∈ S) : Integrable (fun ω => ω w * ω y) μ :=
    (h.lp hw).integrable_mul (h.lp hy)
  have j : Integrable (Function.uncurry K) (μ.prod volume) := by
    rw [integrable_prod_iff]
    · refine ⟨.of_forall fun ω => (k ω).1, ?_⟩
      simpa only [Function.uncurry, n] using (im hx).abs
    · apply Measurable.aestronglyMeasurable
      unfold Function.uncurry K Layers.ker
      apply Measurable.sub <;> apply Measurable.ite
      all_goals first | (apply measurableSet_le <;> fun_prop) | fun_prop
  have u t : layer (fun U => pair (ind U) y) x t = ∫ ω, K ω t ∂μ := by
    have a := d.cut_mem hx t
    have b := d.anchor_mem 1
    have s : ∀ᵐ ω ∂μ, (ω (ind (cut x t)) = 1) ↔ (t ≤ ω x) := h.seen_cut hx t
    rw [layer, ind_top, ← one_mul (pair (ind _) y), ← one_mul (pair (anchor 1) y),
      ← h.integral_mul a hy, ← h.integral_mul b hy]
    split
    · rw [← integral_sub (im a) (im b)]
      apply integral_congr_ae
      filter_upwards [s, h.ae_ind a, h.ae_anchor 1] with ω
      unfold K Layers.ker; grind
    · rw [sub_zero]
      apply integral_congr_ae
      filter_upwards [s, h.ae_ind a] with ω
      unfold K Layers.ker; grind
  rw [funext u]
  exact ⟨j.integral_prod_right,
    by simp_rw [← integral_integral_swap j, i, h.integral_mul hx hy, one_mul]⟩

lemma scoreTheory : ScoreTheory X where
  patch_flat d := d.panel_closure.flat
  scores_scale d := d.law
  chains_flat h k := by
    obtain ⟨x, p⟩ := encode_chain h
    obtain ⟨y, q⟩ := encode_chain k
    obtain ⟨S, d, hx, hy⟩ := exists_maxFlat_pair x y
    exact ⟨S, d, fun U h => p U h ▸ d.cut_mem hx _, fun U h => q U h ▸ d.cut_mem hy _⟩
  integrable_layer_pair x y := (layer_pair_eq x y).1
  integral_layer_pair x y := (layer_pair_eq x y).2

end

local instance : StrikeAPI := strikeAPI
local instance : CutAPI := cutAPI
local instance : DisplAPI := displAPI

lemma scoreAPI : ScoreAPI := ⟨fun _ _ => scoreTheory⟩

end Conjectures.Bsd.SeedC03.HeckeWeil.AR
