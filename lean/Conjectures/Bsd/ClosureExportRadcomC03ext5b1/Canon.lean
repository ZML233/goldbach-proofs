import Conjectures.Bsd.ClosureExportRadcomC03ext5a
import Conjectures.Bsd.ClosureExportRadcomC03ext5b1.ARProofA
import Conjectures.Bsd.ClosureExportRadcomC03ext5b1.ARProofB

/-
C03 extension 5b1 (Flag proof stack): source HeckeWeil/AR proof files,
ShaFiniteness/Flags/Canon/* and Canonical (FrameFlags.has + FlagTheory instance).
Part of the genuine Flag stack; built over verified C03ext5a.
-/

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal Topology BigOperators

noncomputable section

open MeasureTheory Filter Set Topology Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.HeckeWeil.AR.ELat
open scoped ENNReal

namespace Conjectures.Bsd.SeedC03.ShaFiniteness.FrameFlags

universe u
variable {L : Type u} [RankLat L]

theorem measurable_tail {f : ℝ → L} (h : Antitone f) : Measurable (tailLen f) :=
  (len_mono.comp_antitone h).measurable.sub
    (Measurable.ite measurableSet_Iic measurable_const measurable_const)

theorem measurable_gap {f g : ℝ → L} (h : Antitone f) (k : Antitone g) :
    Measurable (fun t => gap (f t) (g t)) :=
  (len_mono.comp_antitone h).measurable.sub
    (len_mono.comp_antitone (h.inf k)).measurable

theorem measurable_dist {f g : ℝ → L} (h : Antitone f) (k : Antitone g) :
    Measurable (fun t => dist (f t) (g t)) := by
  simp_rw [dist_eq_d1, d1]; exact (measurable_gap h k).add (measurable_gap k h)

structure First (L : Type u) [RankLat L] where
  atLevel : ℝ → L
  anti : Antitone atLevel
  left (t : ℝ) : ContinuousWithinAt atLevel (Iic t) t
  int : Integrable (tailLen atLevel) volume
theorem First.ext {L : Type u} [RankLat L] {x y : First L} (h : x.atLevel = y.atLevel) : x = y := by
  cases x; cases y; cases h; rfl

namespace First

instance : CoeFun (First L) (fun _ => ℝ → L) := ⟨atLevel⟩

instance : Zero (First L) := ⟨{
  atLevel t := if t ≤ 0 then ⊤ else ⊥
  anti := by intro s t h; dsimp; split_ifs <;> first | exact le_top | exact bot_le | grind
  left t := by
    refine tendsto_const_nhds.congr' ?_
    rcases le_or_gt t 0 with h|h
    · filter_upwards [self_mem_nhdsWithin] with s (hs : s ≤ t)
      simp [h, hs.trans h]
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h)] with s (hs : 0 < s)
      simp [h.not_ge, hs.not_ge]
  int := by
    refine (integrable_zero _ _ _).congr (Eventually.of_forall fun t => ?_)
    simp only [tailLen]; split <;> simp
}⟩

theorem zero_apply (t : ℝ) : (0 : First L) t = if t ≤ 0 then ⊤ else ⊥ := rfl

theorem tail_abs (f : ℝ → L) (t : ℝ) :
    |tailLen f t| = dist (f t) ((0 : First L) t) := by
  rw [tailLen, zero_apply]
  split
  · rw [dist_top, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (len_le_total _))]
  · rw [dist_bot, sub_zero, abs_of_nonneg (len_nonneg _)]

instance : Lattice (First L) where
  __ := PartialOrder.lift atLevel (fun _ _ => First.ext)

  inf x y :=
    { atLevel := fun t => x t ⊓ y t
      anti := x.anti.inf y.anti
      left t := (x.left t).inf (y.left t)
      int :=
        (x.int.abs.add y.int.abs).mono'
          (measurable_tail (x.anti.inf y.anti)).aestronglyMeasurable
          (Eventually.of_forall fun t => by
            simp only [Real.norm_eq_abs, tail_abs, Pi.add_apply]
            simpa using dist_inf_le (x t) (y t) ((0 : First L) t) ((0 : First L) t)) }

  sup x y :=
    { atLevel := fun t => x t ⊔ y t
      anti := x.anti.sup y.anti
      left t := (x.left t).sup (y.left t)
      int :=
        (x.int.abs.add y.int.abs).mono'
          (measurable_tail (x.anti.sup y.anti)).aestronglyMeasurable
          (Eventually.of_forall fun t => by
            simp only [Real.norm_eq_abs, tail_abs, Pi.add_apply]
            simpa using dist_sup_le (x t) (y t) ((0 : First L) t) ((0 : First L) t)) }

  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ h k t := le_inf (h t) (k t)
  le_sup_left _ _ _ := le_sup_left
  le_sup_right _ _ _ := le_sup_right
  sup_le _ _ _ h k t := sup_le (h t) (k t)

def trace (x : First L) : ℝ := ∫ t, tailLen x t

@[simp] theorem trace_zero : trace (0 : First L) = 0 := by
  have : tailLen (0 : First L) = fun _ => 0 := by
    funext t; rw [tailLen, zero_apply]; split <;> simp
  simp [trace, this]

theorem shift_trace (x : First L) (s : ℝ) :
    Integrable (tailLen (fun t => x (t - s))) ∧
      (∫ t, tailLen (fun t => x (t - s)) t) = trace x + total L * s := by
  have e : tailLen (fun t => x (t - s)) =
      fun t => tailLen x (t - s) + Layers.ker (fun _ => total L) s t := by
    funext t
    simp only [tailLen, Layers.ker, sub_nonpos]
    ring
  obtain ⟨h,k⟩ := Layers.ker_integral (continuous_const (y := total L)) s
  rw [e]
  refine ⟨(x.int.comp_sub_right s).add h, ?_⟩
  rw [integral_add (x.int.comp_sub_right s) h, integral_sub_right_eq_self, k]
  simp [trace, mul_comm]

def slide (x : First L) (s : ℝ) : First L where
  atLevel t := x (t - s)
  anti := fun _ _ h => x.anti (by gcongr)
  left t :=
    (x.left (t-s)).comp (f := fun t => t - s) (s := Iic t) (continuousWithinAt_id.sub continuousWithinAt_const)
      (fun u h => show u - s ≤ t - s from sub_le_sub h le_rfl)
  int := (shift_trace x s).1

def penalty (x y : First L) : ℝ≥0∞ :=
  ∫⁻ t, ENNReal.ofReal (gap (x t) (y t))

theorem trace_mono : Monotone (trace (L := L)) :=
  fun {x y} h => integral_mono x.int y.int fun t =>
    sub_le_sub (len_mono (h t)) le_rfl

theorem penalty_of_le {x y : First L} (h : x ≤ y) :
    penalty y x = ENNReal.ofReal (trace y - trace x) := by
  rw [trace, trace, ← integral_sub y.int x.int]
  have e (t) : tailLen y t - tailLen x t = gap (y t) (x t) := by
    rw [gap_of_ge (h t), tailLen, tailLen]; ring
  have hi : Integrable (fun t => tailLen y t - tailLen x t) := y.int.sub x.int
  rw [ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall fun t => by dsimp; rw [e]; exact gap_nonneg ..)]
  simp_rw [penalty, e]

theorem penalty_zero {x y : First L} : penalty x y = 0 ↔ x ≤ y := by
  rw [penalty, lintegral_eq_zero_iff (measurable_gap x.anti y.anti).ennreal_ofReal]
  simp only [EventuallyEq, Pi.zero_apply, ENNReal.ofReal_eq_zero,
    show ∀ a b : L, gap a b ≤ 0 ↔ gap a b = 0 from
      fun _ _ => ⟨fun h => le_antisymm h (gap_nonneg ..), Eq.le⟩, gap_eq_zero]
  constructor
  · intro h t
    apply le_of_tendsto_of_tendsto_of_frequently (x.left t) (y.left t)
    intro hb
    obtain ⟨u,hu,hu'⟩ := mem_nhdsLE_iff_exists_Ioc_subset.mp hb
    obtain ⟨v,hv,huv,hvt⟩ := (Measure.dense_of_ae h).exists_between hu
    exact hu' ⟨huv,hvt.le⟩ hv
  · exact fun h => Eventually.of_forall h

instance : ELat (First L) where
  eGap := penalty
  move := slide
  mass := total L
  mass_nonneg := total_nonneg L
  eGap_zero := penalty_zero
  eGap_chain h k := by
    rw [penalty_of_le h, penalty_of_le k, penalty_of_le (h.trans k),
      ← ENNReal.ofReal_add (sub_nonneg.mpr (trace_mono k)) (sub_nonneg.mpr (trace_mono h))]
    congr 1; ring
  eGap_inf x y := lintegral_congr fun _ => congrArg _ (gap_inf ..)
  eGap_sup x y := lintegral_congr fun _ => congrArg _ (gap_sup ..)
  move_zero x := by apply First.ext; funext t; simp [slide]
  move_move x s t := by apply First.ext; funext u; simp [slide, sub_sub, add_comm t s]
  monotone_move x _ _ h t := x.anti (sub_le_sub le_rfl h)
  eGap_move x y s :=
    lintegral_sub_right_eq_self (fun t => ENNReal.ofReal (gap (x t) (y t))) s
  eGap_move_self x {s} h := by
    have he : trace (slide x s) = trace x + total L * s := (shift_trace x s).2
    rw [penalty_of_le (show x ≤ slide x s from fun t => x.anti (sub_le_self t h)), he]
    congr 1; ring

theorem move_apply (x : First L) (s t) : move x s t = x (t-s) := rfl

theorem eGap_eq (x y : First L) :
    eGap x y = ∫⁻ t, ENNReal.ofReal (gap (x t) (y t)) := rfl

theorem eGap_toReal {x y : First L} (h : x ≤ y) :
    (eGap y x).toReal = y.trace - x.trace := by
  change (penalty y x).toReal = _
  rw [penalty_of_le h, ENNReal.toReal_ofReal (sub_nonneg.mpr (trace_mono h))]

theorem of_isFil_int {f : ℝ → L} (h : IsFil f) : Integrable (tailLen f) :=
  h.tail.mono (measurable_tail h.anti).aestronglyMeasurable
    (Eventually.of_forall fun t => by
      simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (show 0 < 1 + |t| by positivity)]
      exact le_mul_of_one_le_left (abs_nonneg _) (le_add_of_nonneg_right (abs_nonneg _)))

end First
end Conjectures.Bsd.SeedC03.ShaFiniteness.FrameFlags

noncomputable section

open MeasureTheory Filter Set Topology Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.HeckeWeil.AR.ELat
open scoped ENNReal

namespace Conjectures.Bsd.SeedC03.ShaFiniteness.FrameFlags

universe u
variable {L : Type u} [RankLat L]

private theorem regularize (f : ℝ → L) {D : Set ℝ}
    (hd : ∀ᵐ t ∂volume, t ∈ D) (hf : AntitoneOn f D) :
    ∃ g, Antitone g ∧ (∀ t, ContinuousWithinAt g (Iic t) t) ∧ f =ᵐ[volume] g := by
  let g (t : ℝ) := ⨅ s ∈ D, ⨅ (_ : s < t), f s
  have hs {s t} (hd : s ∈ D) (hst : s < t) : g t ≤ f s :=
    iInf_le_of_le s (iInf_le_of_le hd (iInf_le _ hst))
  have hg : Antitone g :=
    fun _ _ h => le_iInf fun _ => le_iInf fun hd => le_iInf fun hst => hs hd (hst.trans_le h)
  refine ⟨g,hg,?_,?_⟩
  · intro t
    rw [← continuousWithinAt_Iio_iff_Iic, ContinuousWithinAt, ← map_coe_Iio_atTop,
      tendsto_map'_iff]
    refine tendsto_atTop_isGLB (fun _ _ h => hg h) ⟨?_, ?_⟩
    · rintro _ ⟨⟨s, hst⟩, rfl⟩; exact hg (le_of_lt hst)
    · intro b hb
      refine le_iInf fun s => le_iInf fun hd => le_iInf fun hst => ?_
      obtain ⟨u, hu, hut⟩ := exists_between hst
      exact (hb ⟨⟨u,hut⟩,rfl⟩).trans (hs hd hu)
  · have hae : ∀ᵐ t ∂volume, ContinuousAt (fun s => len (g s)) t :=
      (len_mono.comp_antitone hg).countable_not_continuousAt.measure_zero volume
    filter_upwards [hd, hae] with t ht hc
    have le : f t ≤ g t := le_iInf fun _ => le_iInf fun hd => le_iInf fun hst => hf hd ht hst.le
    refine eq_of_len_eq le (le_antisymm (len_mono le) ?_)
    exact le_of_tendsto (hc.continuousWithinAt (s := Ioi t))
      (eventually_nhdsWithin_of_forall fun _ h => len_mono (hs ht h))

private def delta (f g : ℝ → L) : ℝ≥0∞ := ∫⁻ t, edist (f t) (g t)

namespace First

private theorem measurable_ed {f g : ℝ → L} (hf : Antitone f) (hg : Antitone g) :
    Measurable (fun t => edist (f t) (g t)) := by
  simp_rw [edist_dist]
  exact (measurable_dist hf hg).ennreal_ofReal

private theorem delta_eq (x y : First L) : eD1 x y = delta x y := by
  rw [eD1, eGap_eq, eGap_eq,
      ← lintegral_add_left (measurable_gap x.anti y.anti).ennreal_ofReal]
  exact lintegral_congr fun _ => by
    rw [edist_dist, dist_eq_d1, d1, ENNReal.ofReal_add (gap_nonneg ..) (gap_nonneg ..)]

private theorem of_delta_lt (x : First L) {g : ℝ → L}
    (hg : Antitone g) (h : delta x g < ⊤) : Integrable (tailLen g) := by
  have hi : Integrable (fun t => dist (x t) (g t)) := by
    refine ⟨(measurable_dist x.anti hg).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => dist_nonneg)).mpr ?_⟩
    simpa [delta, edist_dist] using h
  refine (hi.add x.int.abs).mono' (measurable_tail hg).aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  simp only [Real.norm_eq_abs, tail_abs, Pi.add_apply]
  rw [dist_comm (x t) (g t)]
  exact dist_triangle ..

theorem full1 : Full1 (First L) := by
  intro x hx
  obtain ⟨r,hr,hr'⟩ := ENNReal.exists_pos_sum_of_countable (ε := ⊤) (by simp) ℕ
  simp_rw [delta_eq] at hx
  have he (n) : ∀ᶠ k : ℕ in atTop, ∀ l ≥ k, delta (x k) (x l) ≤ r n := by
    obtain ⟨a,h⟩ := eventually_atTop_prod_self.mp
      ((ENNReal.tendsto_nhds_zero.mp hx) _ (ENNReal.coe_pos.mpr (hr n)))
    exact (eventually_ge_atTop a).mono fun k hk l hl => h k l hk (hk.trans hl)
  obtain ⟨p,hp,hp'⟩ := extraction_forall_of_eventually he
  let f t := limUnder atTop fun n => x (p n) t
  have hae : ∀ᵐ t ∂volume, Tendsto (fun n => x (p n) t) atTop (𝓝 (f t)) := by
    let d (n : ℕ) (t : ℝ) := edist (x (p n) t) (x (p (n+1)) t)
    have hm (n) : Measurable (d n) := measurable_ed (x _).anti (x _).anti
    have hi : ∀ᵐ t ∂volume, (∑' n, d n t) < ⊤ := by
      apply ae_lt_top (Measurable.tsum hm)
      rw [lintegral_tsum (fun n => (hm n).aemeasurable)]
      exact (lt_of_le_of_lt (ENNReal.tsum_le_tsum fun n =>
        hp' n _ (hp.monotone n.le_succ)) hr').ne
    filter_upwards [hi] with t ht
    have hc : CauchySeq (fun n => x (p n) t) :=
      cauchySeq_of_edist_le_of_tsum_ne_top (fun n => d n t) (fun _ => le_rfl) ht.ne
    obtain ⟨a,ha⟩ := cauchySeq_tendsto_of_complete hc
    unfold f
    rwa [ha.limUnder_eq]
  obtain ⟨g,hg,hleft,heq⟩ := regularize f (D := {t | Tendsto _ atTop (𝓝 (f t))}) hae
    (fun _ hs _ ht h => le_of_tendsto_of_tendsto ht hs
      (Eventually.of_forall fun n => (x (p n)).anti h))
  have ht : Tendsto (fun n => delta (x n) g) atTop (𝓝 0) := by
    refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
    obtain ⟨a,h⟩ := eventually_atTop_prod_self.mp (ENNReal.tendsto_nhds_zero.mp hx ε hε)
    filter_upwards [eventually_ge_atTop a] with n hn
    calc delta (x n) g = ∫⁻ t, liminf (fun k => edist (x n t) (x (p k) t)) atTop := by
          apply lintegral_congr_ae
          filter_upwards [hae, heq] with t ht heq
          rw [heq] at ht
          exact (tendsto_const_nhds.edist ht).liminf_eq.symm
      _ ≤ liminf (fun k => delta (x n) (x (p k))) atTop :=
        lintegral_liminf_le (fun k => measurable_ed (x n).anti (x (p k)).anti)
      _ ≤ ε := liminf_le_of_frequently_le
        ((eventually_ge_atTop a).mono fun k hk => h _ _ hn (hk.trans (hp.id_le _))).frequently
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds (show (0 : ℝ≥0∞) < ⊤ by simp))).exists
  refine ⟨⟨g,hg,hleft,of_delta_lt (x n) hg hn⟩, ?_⟩
  simp_rw [delta_eq]; exact ht

instance [ExtendedAPI.{u}] : Full (First L) := full_of_full1 full1

end First
end Conjectures.Bsd.SeedC03.ShaFiniteness.FrameFlags

noncomputable section

open MeasureTheory Filter Set Topology Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.HeckeWeil.AR.ELat
open scoped ENNReal

namespace Conjectures.Bsd.SeedC03.ShaFiniteness.FrameFlags

universe u
variable {L : Type u} [RankLat L]

namespace First

private theorem calls_zero (x : First L) {s : ℝ} (hs : 0 < s) :
    eCall x 0 s + eCall 0 x s =
     ∫⁻ t, if s < |t| then ENNReal.ofReal |tailLen x t| else 0 := by
  have h : eCall x 0 s = eGap (move 0 (-s)) x := by rw [eGap_move_left, neg_neg, eCall]
  rw [h, eCall, eGap_eq, eGap_eq,
    ← lintegral_add_left (measurable_gap (move (0 : First L) (-s)).anti x.anti).ennreal_ofReal]
  apply lintegral_congr_ae
  have hae : ∀ᵐ t ∂volume, t ≠ -s := by
    simp [ae_iff]
  filter_upwards [hae] with t ht
  rw [tail_abs, move_apply, move_apply, zero_apply, zero_apply, zero_apply]
  simp only [sub_nonpos]
  rcases lt_or_ge t (-s) with h|h
  · have h' : t ≤ s := by linarith
    have h'' : t ≤ 0 := by linarith
    have hs : s < |t| := by rw [abs_of_nonpos h'']; linarith
    rw [ite_eq_left h.le, ite_eq_left h', ite_eq_left h'', ite_eq_left hs, gap_of_le le_top,
      gap_of_ge le_top, dist_top]
    simp
  · rw [ite_eq_right (lt_of_le_of_ne h ht.symm).not_ge, gap_of_le bot_le]
    rcases le_or_gt t s with k|k
    · rw [ite_eq_left k, gap_of_le le_top, ite_eq_right (abs_le.mpr ⟨h,k⟩).not_gt]
      simp
    · rw [ite_eq_right k.not_ge, gap_of_ge bot_le, ite_eq_left (k.trans_le (le_abs_self _)),
        ite_eq_right (hs.trans k).not_ge, dist_bot]
      simp

theorem sq_zero (x : First L) :
    eD x 0 ^ 2 = 2 * ∫⁻ t, ENNReal.ofReal ‖|t| * tailLen x t‖ := by
  rw [sq_eD, eDsq]
  congr 1
  rw [setLIntegral_congr_fun measurableSet_Ioi (fun _ h => calls_zero x h),
    lintegral_lintegral_swap]
  · refine lintegral_congr fun t => ?_
    rw [show (fun s => if s < |t| then ENNReal.ofReal |tailLen x t| else 0) =
        (Iio |t|).indicator (fun _ => ENNReal.ofReal |tailLen x t|) from by
          ext; simp [indicator],
      lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      inter_comm, Ioi_inter_Iio, setLIntegral_const, Real.volume_Ioo]
    rw [Real.norm_eq_abs, abs_mul, abs_abs, ENNReal.ofReal_mul (abs_nonneg _), sub_zero,
      mul_comm]
  · exact (Measurable.ite (measurableSet_lt measurable_fst measurable_snd.norm)
      (((measurable_tail x.anti).comp measurable_snd).norm.ennreal_ofReal)
      measurable_const).aemeasurable

theorem near_iff (x : First L) : eD x 0 < ⊤ ↔ IsFil x := by
  have hm := (measurable_id.norm.mul (measurable_tail x.anti))
  have hpow : eD x 0 < ⊤ ↔ eD x 0 ^ 2 < ⊤ := by simp [ENNReal.pow_lt_top_iff]
  rw [hpow, sq_zero, ENNReal.mul_lt_top_iff, ← hasFiniteIntegral_iff_norm]
  constructor
  · intro h
    have hi : Integrable (fun t => |t| * tailLen x t) := by
      refine ⟨hm.aestronglyMeasurable, ?_⟩
      rcases h with h | h | h
      · exact h.2
      · simp at h
      · rw [hasFiniteIntegral_iff_norm, h]; simp
    exact ⟨x.anti, x.left, by simpa only [add_mul, one_mul] using! x.int.add hi⟩
  · intro h
    have hi : Integrable (fun t => |t| * tailLen x t) := by
      exact (h.tail.sub x.int).congr (Eventually.of_forall fun t => by simp [add_mul])
    exact Or.inl ⟨by simp, hi.2⟩

end First
end Conjectures.Bsd.SeedC03.ShaFiniteness.FrameFlags

noncomputable section

open MeasureTheory Filter Set Topology Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.HeckeWeil.AR.ELat
open scoped ENNReal

namespace Conjectures.Bsd.SeedC03.ShaFiniteness.FrameFlags

universe u
variable {L : Type u} [RankLat L]

namespace First

variable {s : ℝ}

theorem rescaleInt (hs : 0 < s) (x : First L) :
    Integrable (tailLen (fun t => x (t / s))) ∧
      (∫ t, tailLen (fun t => x (t / s)) t) = s * x.trace := by
  have e : tailLen (fun t => x (t / s)) = fun t => tailLen x (t / s) := by
    funext t
    simp [tailLen, div_le_iff₀ hs]
  rw [e]
  exact ⟨x.int.comp_div hs.ne', by
    rw [Measure.integral_comp_div, abs_of_pos hs, smul_eq_mul]; rfl⟩

def scale (hs : 0 < s) (x : First L) : First L where
  atLevel t := x (t / s)
  anti := fun _ _ h => x.anti (by gcongr)
  left t := (x.left _).comp (f := fun u => u/s) (s := Iic t)
    (continuousWithinAt_id.div_const _)
    (fun u h => show u/s ≤ t/s from div_le_div_of_nonneg_right h hs.le)
  int := (rescaleInt hs x).1

theorem trace_scale (hs : 0 < s) (x : First L) : (scale hs x).trace = s * x.trace :=
  (rescaleInt hs x).2

theorem scale_zero (hs : 0 < s) : scale hs (0 : First L) = 0 := by
  apply First.ext; funext t
  simp [scale, zero_apply, div_le_iff₀ hs]

private theorem eGap_trace (x y : First L) :
    eGap x y = ENNReal.ofReal (x.trace - (x ⊓ y).trace) := by
  rw [← eGap_inf]
  exact penalty_of_le inf_le_left

theorem eGap_scale (hs : 0 < s) (x y : First L) :
    eGap (scale hs x) (scale hs y) = ENNReal.ofReal s * eGap x y := by
  rw [eGap_trace, show scale hs x ⊓ scale hs y = scale hs (x ⊓ y) from rfl,
    trace_scale, trace_scale, ← mul_sub, ENNReal.ofReal_mul hs.le, eGap_trace]

theorem eCall_scale (hs : 0 < s) (x y : First L) (a : ℝ) :
    eCall (scale hs x) (scale hs y) (s*a) = ENNReal.ofReal s * eCall x y a := by
  have h : move (scale hs x) (s*a) = scale hs (move x a) := by
    apply First.ext; funext t
    change x ((t-s*a)/s) = x (t/s - a)
    rw [sub_div, mul_div_cancel_left₀ _ hs.ne']
  rw [eCall, h, eGap_scale, eCall]

variable [ExtendedAPI.{u}]

private theorem eD_scale_le (hs : 0 < s) (x y : First L) :
    eD (scale hs x) (scale hs y) ≤ ENNReal.ofReal s * eD x y :=
  eD_le_of_calls hs (fun _ _ => (eCall_scale ..).le) (fun _ _ => (eCall_scale ..).le)

theorem eD_scale (hs : 0 < s) (x y : First L) :
    eD (scale hs x) (scale hs y) = ENNReal.ofReal s * eD x y := by
  apply le_antisymm (eD_scale_le ..)
  have h := eD_scale_le (inv_pos.mpr hs) (scale hs x) (scale hs y)
  have e (x : First L) : scale (inv_pos.mpr hs) (scale hs x) = x := by
    apply First.ext; funext t
    change x (t/s⁻¹/s) = x t
    rw [div_inv_eq_mul, mul_div_cancel_right₀ _ hs.ne']
  rw [e,e] at h
  refine (mul_le_mul_right h (ENNReal.ofReal s)).trans ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul hs.le, mul_inv_cancel₀ hs.ne',
      ENNReal.ofReal_one, one_mul]

end First

abbrev Space (L : Type u) [RankLat L] := Part (0 : First L)

variable [ExtendedAPI.{u}]

namespace Space

private theorem trace_sub {x y : Space L} (h : x ≤ y) :
    len y - len x = y.val.trace - x.val.trace := by
  rw [← First.eGap_toReal (Part.le_iff_val.mp h), Part.eGap_val,
    ENNReal.toReal_ofReal (gap_nonneg ..), gap_of_ge h]

theorem len_trace (x : Space L) : len x = x.val.trace := by
  have h := trace_sub (inf_le_left (a := x) (b := 0))
  have k := trace_sub (inf_le_right (a := x) (b := 0))
  -- cancel against common lower bound
  conv_lhs at k => lhs; rw [len_zero]
  conv_rhs at k => lhs; rw [Part.val_zero, First.trace_zero]
  linarith

variable {s t : ℝ}

def posScale (hs : 0 < s) (x : Space L) : Space L :=
  ⟨First.scale hs x.val, by
    have h := First.eD_scale hs x.val 0
    rw [First.scale_zero] at h
    rw [h]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top x.near⟩

theorem posScale_zero (hs : 0 < s) : posScale hs (0 : Space L) = 0 := by
  apply ELat.Part.ext
  simp [posScale, First.scale_zero]

theorem posScale_one (x : Space L) : posScale one_pos x = x := by
  apply ELat.Part.ext; apply First.ext; funext u
  simp [posScale, First.scale]

theorem posScale_mul (hs : 0 < s) (ht : 0 < t) (x : Space L) :
    posScale (mul_pos hs ht) x = posScale hs (posScale ht x) := by
  apply ELat.Part.ext; apply First.ext; funext u
  simp [posScale, First.scale, div_div]

theorem dist_posScale (hs : 0 < s) (x y : Space L) :
    dist (posScale hs x) (posScale hs y) = s * dist x y := by
  rw [dist_edist, ← Part.eD_val]
  change (eD (First.scale hs x.val) (First.scale hs y.val)).toReal = _
  rw [First.eD_scale, ENNReal.toReal_mul, ENNReal.toReal_ofReal hs.le, Part.eD_val, ← dist_edist]

theorem size_posScale (hs : 0 < s) (x : Space L) :
    size (posScale hs x) = s * size x := by
  simpa only [size, posScale_zero] using dist_posScale hs x 0

open scoped unitInterval

private theorem chord_cut_le (x y : Space L) (a b : ℝ) (r : I) :
    x.val a ⊓ y.val b ≤ (chord x y r).val ((1-r.val)*a + r.val*b) := by
  have h := chord_mono (inf_le_left (a := shift x (-a)) (b := shift y (-b)))
    (inf_le_right (a := shift x (-a)) (b := shift y (-b))) r
  rw [chord_same, chord_shift, Part.le_iff_val, Part.val_inf, Part.val_shift,
    Part.val_shift, Part.val_shift] at h
  have h0 := h 0
  change x.val (0 - -a) ⊓ y.val (0 - -b) ≤
    (chord x y r).val (0 - ((1-r.val) * -a + r.val * -b)) at h0
  simpa only [mul_neg, ← neg_add, sub_neg_eq_add, zero_add] using h0

theorem posScale_chord (r : I) (hr : 0 < (r : ℝ)) (x : Space L) :
    posScale hr x = chord 0 x r := by
  apply eq_of_len_eq
  · rw [Part.le_iff_val]
    intro t
    have h := chord_cut_le 0 x 0 (t / r) r
    rw [Part.val_zero, First.zero_apply, ite_eq_left le_rfl, top_inf_eq,
      mul_zero, zero_add, mul_div_cancel₀ _ hr.ne'] at h
    exact h
  · rw [len_chord, len_zero, mul_zero, zero_add, len_trace, len_trace]
    exact First.trace_scale hr _

def expand (s : ℝ) (x : Space L) : Space L :=
  if hs : 0 < s then posScale hs x else 0

@[simp] theorem expand_zero (s : ℝ) : expand s (0 : Space L) = 0 := by
  simp [expand, posScale_zero]

theorem expand_mul (hs : 0 ≤ s) (ht : 0 ≤ t) (x : Space L) :
    expand (s*t) x = expand s (expand t x) := by
  rcases hs.eq_or_lt with rfl|hs
  · simp [expand]
  rcases ht.eq_or_lt with rfl|ht
  · simp [expand, hs, posScale_zero]
  simp [expand, hs, ht, mul_pos hs ht, posScale_mul]

theorem dist_expand_of_le (hs : 0 ≤ s) (hst : s ≤ t) (x : Space L) :
    dist (expand s x) (expand t x) = |s - t| * size x := by
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
  rcases hst.eq_or_lt with rfl|hst
  · simp
  have ht := hs.trans_lt hst
  rcases hs.eq_or_lt with rfl|hs
  · rw [dist_comm]
    simpa [expand, ht, size] using size_posScale ht x
  let r : I := ⟨s/t, (div_pos hs ht).le, (div_le_one ht).mpr hst.le⟩
  have hr : 0 < (r:ℝ) := div_pos hs ht
  have e : (r:ℝ) * t = s := div_mul_cancel₀ s ht.ne'
  rw [← e, expand_mul hr.le ht.le]
  simp only [expand, hr, ht, dite_true]
  rw [posScale_chord, dist_chord_right, dist_comm 0]
  change _ * size (posScale ht x) = _
  rw [size_posScale]
  ring

instance : BTCone (Space L) where
  toBT := inferInstance
  dil := expand
  dil_nonpos h _ := dite_eq_right h.not_gt
  dil_one x := by simp [expand, posScale_one]
  dil_mul := expand_mul
  dist_dil {t} ht x y := by
    rcases ht.eq_or_lt with rfl|ht
    · simp [expand]
    · simp [expand, ht, dist_posScale]
  dist_dil_self {t s} ht hs x := by
    rcases le_total t s with h|h
    · exact dist_expand_of_le ht h x
    rw [dist_comm, abs_sub_comm]
    exact dist_expand_of_le hs h x
  dil_mono t := by
    intro x y h
    by_cases ht : 0 < t
    · rw [expand, expand, dite_eq_left ht, dite_eq_left ht, Part.le_iff_val]
      exact fun u => Part.le_iff_val.mp h (u/t)
    · simp [expand, ht]

theorem dil_apply (hs : 0 < s) (x : Space L) (u : ℝ) :
    (dil s x).val u = x.val (u/s) := by
  change (expand s x).val u = _
  rw [expand, dite_eq_left hs]
  rfl

end Space
end Conjectures.Bsd.SeedC03.ShaFiniteness.FrameFlags

noncomputable section
open Conjectures.Bsd.SeedC03.HeckeWeil.AR ELat

namespace Conjectures.Bsd.SeedC03.ShaFiniteness
namespace FrameFlags

universe u
variable {L : Type u} [RankLat L]

private theorem indicator (U : L) :
    IsFil (fun t => if t ≤ 0 then ⊤ else if t ≤ 1 then U else ⊥) := by
  let x : First L := 0
  let y := move x 1
  have e : (fun t : ℝ => if t ≤ 0 then ⊤ else if t ≤ 1 then U else ⊥) =
      (fun t => x t ⊔ (y t ⊓ U)) := by
    funext t
    simp only [y, x, First.move_apply, First.zero_apply, sub_nonpos]
    split_ifs <;> simp
  refine CutProof.bounded _ ?_ ?_ 0 1 (fun _ h => ite_eq_left h) (fun _ h => ?_)
  · rw [e]
    exact x.anti.sup (y.anti.inf antitone_const)
  · rw [e]
    exact fun t => (x.left t).sup ((y.left t).inf continuousWithinAt_const)
  · simp [h.not_ge, (zero_lt_one.trans h).not_ge]

private def ofIsFil (f : ℝ → L) (h : IsFil f) : Space L :=
  ⟨⟨f, h.anti, h.left, First.of_isFil_int h⟩, (First.near_iff _).mpr h⟩

theorem has (L : Type u) [RankLat L] : Nonempty (HasFlags L) := by
  let := extendedAPI.{u}
  exact ⟨{
    X := Space L
    cut x := x.val
    ind U := ofIsFil _ (indicator U)
    reads := {
      isFil_cut x := (First.near_iff _).mp x.near
      exists_cut f h := ⟨ofIsFil f h, rfl⟩
      le_iff_cut := Part.le_iff_val
      len_eq_cut := Space.len_trace
      cut_zero t := by simp only [Part.val_zero, First.zero_apply]
      cut_shift x s t := by simp only [Part.val_shift, First.move_apply]
      cut_dil := Space.dil_apply
      cut_ind _ _ := rfl
    }
  }⟩

end FrameFlags

public instance : FlagTheory where
  toCutAPI := cutAPI
  toDisplAPI := displAPI
  toScoreAPI := scoreAPI
  has := FrameFlags.has

end Conjectures.Bsd.SeedC03.ShaFiniteness
