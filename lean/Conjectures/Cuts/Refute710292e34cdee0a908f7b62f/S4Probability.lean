import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.S4Mob
import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.S4Stages
import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.S4Geom
import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.S4Split

section
noncomputable section
open Finset MeasureTheory Filter V17
open scoped Classical ENNReal
namespace SM4

abbrev phaseU : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
def turnPhase (u : ℝ) : ℂ := e (2 * Real.pi * u)
def turnWeight (r u : ℝ) : ℝ :=
  (1 - r^2) / ‖1 - (r : ℂ) * turnPhase u‖^2

private lemma turnPhase_meas : Measurable turnPhase := by
  unfold turnPhase e
  fun_prop

private lemma turnWeight_nonneg {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (u : ℝ) :
    0 ≤ turnWeight r u :=
  div_nonneg (sub_nonneg.mpr (pow_lt_one₀ h0 h1 (by decide : 2 ≠ 0)).le) (sq_nonneg _)

private lemma turnWeight_int {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    Integrable (turnWeight r) phaseU := by
  have h : Continuous (turnWeight r) := by
    unfold turnWeight
    refine Continuous.div (g := fun u => ‖1 - (r : ℂ) * turnPhase u‖^2) continuous_const ?_ ?_
    · unfold turnPhase e
      fun_prop
    · intro u
      apply pow_ne_zero
      apply norm_ne_zero_iff.mpr
      apply sub_ne_zero.mpr
      intro he
      have hn := congrArg norm he
      have hz : ‖turnPhase u‖ = 1 := by simp [turnPhase, e, Complex.norm_exp]
      rw [norm_one, norm_mul, hz, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg h0] at hn
      exact h1.ne hn.symm
  exact h.integrableOn_Icc

private lemma map_turnPhase_one {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1)
    {s : Set ℂ} (hs : MeasurableSet s) :
    phaseU.map (fun u => mob r (turnPhase u)) s =
      ENNReal.ofReal (∫ u in turnPhase ⁻¹' s, turnWeight r u ∂phaseU) := by
  have hm := map_mob_phase h0 h1
  change phaseU.map (fun u => mob r (turnPhase u)) =
    (phaseU.map turnPhase).withDensity
      (fun z : ℂ => ENNReal.ofReal ((1 - r^2) / ‖1 - (r : ℂ) * z‖^2)) at hm
  rw [hm, withDensity_apply _ hs, setLIntegral_map hs (by fun_prop) turnPhase_meas,
    ofReal_integral_eq_lintegral_ofReal (turnWeight_int h0 h1).restrict
      (ae_of_all _ (turnWeight_nonneg h0 h1))]
  rfl

/-- Joint law of the Möbius phases, expressed as a weighted law of ordinary phases. -/
theorem map_mob_phase_pi {ι : Type*} [Fintype ι] (r : ι → ℝ)
    (hr : ∀ i, 0 ≤ r i ∧ r i < 1) :
    (Measure.pi (fun _ : ι => phaseU)).map
        (fun x i => mob (r i) (turnPhase (x i))) =
    ((Measure.pi (fun _ : ι => phaseU)).withDensity
      (fun x => ENNReal.ofReal (∏ i, turnWeight (r i) (x i)))).map
        (fun x i => turnPhase (x i)) := by
  let T (i : ι) (u : ℝ) := mob (r i) (turnPhase u)
  have ht (i : ι) : Measurable (T i) := by
    unfold T mob turnPhase e
    fun_prop
  have hz : Measurable (fun x : ι → ℝ => fun i => turnPhase (x i)) :=
    Measurable.of_eval fun i => turnPhase_meas.comp (measurable_pi_apply i)
  rw [Measure.pi_map_pi (μ := fun _ : ι => phaseU) (f := T)
    (Y := fun _ => ℂ) (fun i => (ht i).aemeasurable)]
  refine Measure.pi_eq fun s hs => ?_
  let ν (i : ι) := phaseU.restrict (turnPhase ⁻¹' s i)
  let w (i : ι) := turnWeight (r i)
  have hi (i : ι) : Integrable (w i) (ν i) :=
    (turnWeight_int (hr i).1 (hr i).2).restrict
  have hn (i : ι) (u : ℝ) : 0 ≤ w i u := turnWeight_nonneg (hr i).1 (hr i).2 u
  have hp : (fun x : ι → ℝ => fun i => turnPhase (x i)) ⁻¹' (Set.univ.pi s) =
      Set.univ.pi (fun i => turnPhase ⁻¹' s i) := by ext x; simp
  rw [Measure.map_apply hz (.univ_pi hs), withDensity_apply _ (hz (.univ_pi hs)),
    hp, Measure.restrict_pi_pi,
    ← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod hi)
      (ae_of_all _ (fun x => prod_nonneg (fun i _ => hn i (x i)))),
    integral_fintype_prod_eq_prod (E := fun _ => ℝ) w,
    ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (hn i))]
  exact prod_congr rfl fun i _ => (map_turnPhase_one (hr i).1 (hr i).2 (hs i)).symm


def bandRate (K l : ℕ) (i : Fin (K+1)) : ℝ :=
  if i.val ∈ band K l then q K l i.val else 0

private lemma bandRate_range (K l : ℕ) (i : Fin (K+1)) :
    0 ≤ bandRate K l i ∧ bandRate K l i < 1 := by
  unfold bandRate
  split
  · next hp =>
      have hp' := Nat.prime_of_mem_primesLE (mem_filter.mp hp).1
      have h1 : 1 < (i.val:ℝ) := by exact_mod_cast hp'.one_lt
      have hy : 0 ≤ y K i.val := le_trans (by positivity) (mem_filter.mp hp).2.1
      have hA : 0 ≤ A l := by unfold A; positivity
      have h2 := Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hA) hy)
      unfold q
      refine ⟨by positivity, (div_lt_one (by positivity)).mpr (h2.trans_lt ?_)⟩
      rw [Real.lt_sqrt (by norm_num)]
      simpa using h1
  · exact ⟨le_rfl, zero_lt_one⟩

private lemma bandRate_idx {K l p : ℕ} (hp : p ∈ band K l) :
    bandRate K l (Fin.ofNat (K+1) p) = q K l p := by
  rw [bandRate, Am16Twist.idx_val (Nat.le_of_mem_primesLE (mem_filter.mp hp).1), ite_eq_left hp]

private lemma phaseU_pi (K : ℕ) :
    μ K = Measure.pi (fun _ : Fin (K+1) => phaseU) := by
  unfold μ
  rw [← Set.pi_univ_Icc, volume_pi, Measure.restrict_pi_pi]
  rfl

theorem prod_turnWeight_bandRate (K l : ℕ) (x : X K) :
    (∏ i, turnWeight (bandRate K l i) (x i)) =
      ‖Rband K l x 0‖ ^ 2 / centerMass K l := by
  let s := univ.filter (fun i : Fin (K+1) => i.val ∈ band K l)
  have hs : s ⊆ univ := subset_univ _
  rw [← prod_subset hs (by
    intro i _ hi
    have hp : i.val ∉ band K l := fun h => hi (mem_filter.mpr ⟨mem_univ _, h⟩)
    simp [turnWeight, bandRate, hp])]
  rw [Rband, norm_prod, ← Finset.prod_pow, centerMass, ← Finset.prod_div_distrib]
  refine prod_bij (fun i _ => i.val) (fun i hi => (mem_filter.mp hi).2)
    (fun _ _ _ _ he => Fin.ext he) ?_ ?_
  · intro p hp
    have hpK := Nat.le_of_mem_primesLE (mem_filter.mp hp).1
    exact ⟨⟨p, Nat.lt_succ_of_le hpK⟩, mem_filter.mpr ⟨mem_univ _, hp⟩, rfl⟩
  · intro i hi
    have hp := (mem_filter.mp hi).2
    have hidx : Fin.ofNat (K+1) i.val = i :=
      Fin.ext (Am16Twist.idx_val (Nat.le_of_lt_succ i.isLt))
    have hm : mask K l i.val 0 = 1 := by simp [mask, tau, e]
    rw [turnWeight, bandRate, ite_eq_left hp, hm, mul_one, ph, hidx, norm_inv,
      inv_pow, div_inv_eq_mul, div_eq_mul_inv, mul_comm]
    rfl


/-- The entire sequence of tilted Euler products has the law obtained by
weighting the original sequence by its normalized central energy. -/
theorem map_Rtilt_eq (K l : ℕ) :
    (μ K).map (Rtilt K l) =
    ((μ K).withDensity (fun x =>
      ENNReal.ofReal (‖Rband K l x 0‖ ^ 2 / centerMass K l))).map (Rband K l) := by
  let F (z : Fin (K+1) → ℂ) (k : ℤ) :=
    ∏ p ∈ band K l, (1 - (q K l p:ℂ) * z (Fin.ofNat (K+1) p) * mask K l p k)⁻¹
  let T (x : X K) (i : Fin (K+1)) := mob (bandRate K l i) (turnPhase (x i))
  let Z (x : X K) (i : Fin (K+1)) := turnPhase (x i)
  have hF : Measurable F := by
    refine Measurable.of_eval fun k => ?_
    unfold F
    refine Finset.measurable_prod _ fun p _ => ?_
    fun_prop
  have hT : Measurable T := by
    refine Measurable.of_eval fun i => ?_
    unfold T mob turnPhase e
    fun_prop
  have hZ : Measurable Z :=
    Measurable.of_eval fun i => turnPhase_meas.comp (measurable_pi_apply i)
  have he : F ∘ T = Rtilt K l := by
    funext x k
    refine prod_congr rfl fun p hp => ?_
    simp only [T, bandRate_idx hp, turnPhase, ph]
  have h := map_mob_phase_pi (bandRate K l) (bandRate_range K l)
  rw [← phaseU_pi] at h
  simp_rw [prod_turnWeight_bandRate] at h
  have h' := congrArg (Measure.map F) h
  rw [Measure.map_map hF hT, Measure.map_map hF hZ, he] at h'
  exact h'

theorem Rtilt_measureReal_eq (K l : ℕ) {s : Set (ℤ → ℂ)} (hs : MeasurableSet s) :
    (μ K).real (Rtilt K l ⁻¹' s) =
      (∫ x in Rband K l ⁻¹' s, ‖Rband K l x 0‖ ^ 2 ∂μ K) / centerMass K l := by
  have ht : Measurable (Rtilt K l) := by
    refine Measurable.of_eval fun k => ?_
    unfold Rtilt
    refine Finset.measurable_prod _ fun p _ => ?_
    unfold mob ph e
    fun_prop
  have hb : Measurable (Rband K l) :=
    Measurable.of_eval fun k => (rotation_Rband_continuous K l k).measurable
  have hi := (rotation_Rband_integrable K l 0).div_const (centerMass K l)
  have hn (x : X K) : 0 ≤ ‖Rband K l x 0‖ ^ 2 / centerMass K l :=
    div_nonneg (sq_nonneg _) (rotation_centerMass_pos K l).le
  rw [measureReal_def, ← Measure.map_apply ht hs, map_Rtilt_eq, Measure.map_apply hb hs,
    withDensity_apply _ (hb hs),
    ← ofReal_integral_eq_lintegral_ofReal hi.restrict (ae_of_all _ hn),
    ENNReal.toReal_ofReal (integral_nonneg hn), integral_div]

theorem Rtilt_bad_le (K l : ℕ) {η : ℝ} (hη : 0 < η) :
    (μ K).real {x | ∑ k ∈ modes l, ‖Rtilt K l x k‖ ^ 2 <
      η * (N l:ℝ) * centerMass K l} ≤ η := by
  let s : Set (ℤ → ℂ) := {z | ∑ k ∈ modes l, ‖z k‖ ^ 2 <
      η * (N l:ℝ) * centerMass K l}
  have hs : MeasurableSet s := by
    apply measurableSet_lt _ measurable_const
    fun_prop
  change (μ K).real (Rtilt K l ⁻¹' s) ≤ η
  rw [Rtilt_measureReal_eq K l hs, div_le_iff₀ (rotation_centerMass_pos K l)]
  exact Rband_rotation_le K l hη

theorem Rtilt_bad_eventually (l : ℕ) :
    ∀ᶠ K in atTop, (μ K).real {x | ∑ k ∈ modes l, ‖Rtilt K l x k‖ ^ 2 <
      Real.exp (-(l:ℝ)) * (N l:ℝ) * centerMass K l} ≤ Real.exp (-(l:ℝ)) :=
  Eventually.of_forall fun K => Rtilt_bad_le K l (Real.exp_pos _)

end SM4
end
end

section
noncomputable section
open MeasureTheory Filter V17 Finset
open scoped Classical Topology
namespace SM4

private lemma testModes_N (l : ℕ) : (N l : ℝ) ≤ 2 * Real.exp ((l : ℝ)^4) := by
  unfold N
  have h := Real.one_le_exp (show 0 ≤ (l : ℝ)^4 by positivity)
  linarith [Nat.ceil_lt_add_one (Real.exp_pos ((l : ℝ)^4)).le]

private lemma testModes_card (l : ℕ) :
    ((modes l).card : ℝ) ≤ 5 * Real.exp ((l : ℝ)^4) := by
  have hc : (modes l).card = 2 * N l + 1 := by
    rw [modes, Int.card_Icc]
    omega
  rw [hc]
  push_cast
  linarith [testModes_N l, Real.one_le_exp (show 0 ≤ (l : ℝ)^4 by positivity)]

private lemma testModes_A (l : ℕ) : A l ≤ 4 * Real.exp ((l : ℝ)^4) := by
  let t := (l : ℝ)^4 / 2
  have ht : 0 ≤ t := by unfold t; positivity
  have hte : t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  calc
    A l = 4 * t^2 := by unfold A t; ring
    _ ≤ 4 * (Real.exp t)^2 := by gcongr
    _ = 4 * Real.exp ((l : ℝ)^4) := by
      rw [sq, ← Real.exp_add, show t + t = (l : ℝ)^4 by unfold t; ring]

private lemma testModes_norm {l : ℕ} {k : ℤ} (hk : k ∈ modes l) :
    1 + ‖zetaPt l k‖ ≤ 69 * Real.exp ((l : ℝ)^4) := by
  obtain ⟨h₁, h₂⟩ := mem_Icc.mp hk
  have hk' : |(k : ℝ)| ≤ (N l : ℝ) := by
    exact abs_le.mpr ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩
  have ht : |tau k| ≤ 32 * (N l : ℝ) := by
    rw [tau, abs_mul, abs_of_pos (by positivity : 0 < 8 * Real.pi)]
    exact mul_le_mul (by linarith [Real.pi_lt_four]) hk' (abs_nonneg _) (by norm_num)
  have hz : ‖zetaPt l k‖ ≤ A l + |tau k| := by
    unfold zetaPt
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ A l by unfold A; positivity)]
  linarith [testModes_A l, testModes_N l, Real.one_le_exp (show 0 ≤ (l : ℝ)^4 by positivity)]

-- On the exceptional set the sum of the norms is at least 1/2.
private lemma testModes_markov {K l : ℕ} (f : ℤ → X K → ℝ)
    (hn : ∀ k ∈ modes l, ∀ x, 0 ≤ f k x)
    (hi : ∀ k ∈ modes l, Integrable (f k) (μ K)) :
    (μ K).real {x | 1/2 < ∑ k ∈ modes l, (f k x)^2} ≤
      2 * ∑ k ∈ modes l, ∫ x, f k x ∂μ K := by
  have hsum (x : X K) : 0 ≤ ∑ k ∈ modes l, f k x :=
    sum_nonneg fun k hk => hn k hk x
  have hsub : {x | 1/2 < ∑ k ∈ modes l, (f k x)^2} ⊆
      {x | 1/2 ≤ ∑ k ∈ modes l, f k x} := by
    intro x hx
    have hs := sum_sq_le_sq_sum_of_nonneg (s := modes l) (f := fun k => f k x)
      (fun k hk => hn k hk x)
    change 1/2 < ∑ k ∈ modes l, (f k x)^2 at hx
    change 1/2 ≤ ∑ k ∈ modes l, f k x
    by_contra! h
    have hh := pow_le_pow_left₀ (hsum x) h.le 2
    linarith only [hh, hx, hs]
  refine (measureReal_mono (μ := μ K) hsub).trans ?_
  have hm := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hsum)
    (integrable_finsetSum (modes l) (f := f) hi) (1/2)
  rw [integral_finsetSum _ hi] at hm
  linarith only [hm]

private lemma testModes_decay {l : ℕ} (hl : 16 ≤ l) :
    2 ≤ A l ∧ 3 * (l : ℝ)^4 - A l / 4 ≤ -(l : ℝ) := by
  have h16 : (16 : ℝ) ≤ l := by exact_mod_cast hl
  have h4 : (l : ℝ) ≤ (l : ℝ)^4 := le_self_pow₀ (by linarith) (by decide)
  have h8 : 16 * (l : ℝ)^4 ≤ A l := by
    calc
      _ ≤ (l : ℝ)^4 * (l : ℝ)^4 :=
        mul_le_mul_of_nonneg_right (h16.trans h4) (by positivity)
      _ = A l := by unfold A; ring
  constructor <;> linarith only [h16, h4, h8]

private lemma testModes_bound {C : ℝ} (hC : 0 < C) {l : ℕ} (hl : 16 ≤ l) :
    2 * (((modes l).card : ℝ) *
      (C * (69 * Real.exp ((l : ℝ)^4))^2 * Real.exp (-(A l)/4))) ≤
      (10 * 69^2 * C) * Real.exp (-(l : ℝ)) := by
  calc
    _ ≤ 2 * ((5 * Real.exp ((l : ℝ)^4)) *
        (C * (69 * Real.exp ((l : ℝ)^4))^2 * Real.exp (-(A l)/4))) := by
      gcongr
      exact testModes_card l
    _ = (10 * 69^2 * C) * Real.exp (3 * (l : ℝ)^4 - A l / 4) := by
      rw [show 3 * (l : ℝ)^4 - A l / 4 =
        (l : ℝ)^4 + (l : ℝ)^4 + (l : ℝ)^4 + (-(A l)/4) by ring,
        Real.exp_add, Real.exp_add, Real.exp_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (testModes_decay hl).2)
      (by positivity)

theorem testEst_modes (ht : TestEst) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ l : ℕ in atTop, ∀ᶠ K in atTop,
      (μ K).real {x | 1/2 < ∑ k ∈ modes l,
        ‖(zetaPt l k * test K x (zetaPt l k) - prodL K x (zetaPt l k)) / D K x‖^2} ≤ δ := by
  obtain ⟨C, hC, htest⟩ := ht
  have hlim : Tendsto (fun l : ℕ => (10 * 69^2 * C) * Real.exp (-(l : ℝ)))
      atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).const_mul
        (10 * 69^2 * C)
  filter_upwards [eventually_ge_atTop 16, hlim.eventually (ge_mem_nhds hδ)] with l hl hsmall
  filter_upwards [htest] with K hK
  let f (k : ℤ) (x : X K) :=
    ‖(zetaPt l k * test K x (zetaPt l k) - prodL K x (zetaPt l k)) / D K x‖
  have hre (k : ℤ) : (zetaPt l k).re = A l := by simp [zetaPt]
  have hs (k : ℤ) : 2 ≤ (zetaPt l k).re := (hre k).symm ▸ (testModes_decay hl).1
  have hi : ∀ k ∈ modes l, Integrable (f k) (μ K) := fun k _ =>
    (hK _ (hs k)).1
  refine (testModes_markov f (fun k _ x => norm_nonneg _) hi).trans ?_
  refine le_trans ?_ ((testModes_bound hC hl).trans hsmall)
  rw [← nsmul_eq_mul, ← sum_const]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun k hk => ?_) (by norm_num)
  refine (hK _ (hs k)).2.trans ?_
  rw [hre k]
  gcongr
  exact testModes_norm hk

end SM4
end
end

section
noncomputable section
open MeasureTheory Filter V17 Finset
open scoped Classical Topology
namespace SM4

/-- One Markov bound controls the large inverse and the sum of squared errors. -/
private lemma disc_markov {α : Type} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] {d Y : α → ℝ} (hd : ∀ x, 0 ≤ d x) (hY : ∀ x, 0 ≤ Y x)
    (id' : Integrable d ν) (iY : Integrable Y ν) {T : ℝ} (hT : 0 < T) :
    ν.real {x | 1/2 < Y x * (d x)^2} ≤
      (∫ x, d x ∂ν) / T + 2*T^2 * (∫ x, Y x ∂ν) := by
  let F : α → ℝ := fun x => d x / T + 2*T^2 * Y x
  have hF : 0 ≤ᵐ[ν] F := by
    filter_upwards with x
    exact add_nonneg (div_nonneg (hd x) hT.le) (mul_nonneg (by positivity) (hY x))
  have hi : Integrable F ν := (id'.div_const T).add (iY.const_mul _)
  have hm := mul_meas_ge_le_integral_of_nonneg hF hi 1
  rw [one_mul] at hm
  calc
    _ ≤ ν.real {x | 1 ≤ F x} := by
      refine measureReal_mono ?_ (measure_ne_top _ _)
      intro x hx
      change 1/2 < Y x * (d x)^2 at hx
      change 1 ≤ d x / T + 2*T^2 * Y x
      rcases le_total T (d x) with ht | ht
      · exact le_add_of_le_of_nonneg ((one_le_div hT).mpr ht)
          (mul_nonneg (by positivity) (hY x))
      · have hs : (d x)^2 ≤ T^2 := pow_le_pow_left₀ (hd x) ht 2
        have hy := hx.trans_le (mul_le_mul_of_nonneg_left hs (hY x))
        exact le_add_of_nonneg_of_le (div_nonneg (hd x) hT.le) (by linarith)
    _ ≤ ∫ x, F x ∂ν := hm
    _ = _ := by
      unfold F
      rw [integral_add (id'.div_const T) (iY.const_mul _), integral_div, integral_const_mul]

private lemma disc_exponents {u : ℝ} (hu : 0 < u) (C B : ℝ) :
    C * u^(1/4:ℝ) / u^(1/3:ℝ) + 2*(u^(1/3:ℝ))^2 * (B/u) =
      C * u^(-(1/12):ℝ) + 2*B * u^(-(1/3):ℝ) := by
  rw [mul_div_assoc, ← Real.rpow_sub hu,
    show (1/4:ℝ)-1/3 = -(1/12) by norm_num,
    ← Real.rpow_mul_natCast hu.le,
    show (-(1/3):ℝ) = 1/3 * (↑(2:ℕ) : ℝ) - 1 by norm_num,
    Real.rpow_sub hu, Real.rpow_one]
  ring

theorem sample_discretization :
    Sampling → ProductEst → ∀ l : ℕ, 2 ≤ l → ∀ δ : ℝ, 0 < δ →
    ∀ᶠ K in atTop, ∀ m, Fine K m →
      (μ K).real {x | 1/2 < ∑ k ∈ modes l,
        ‖(test K x (zetaPt l k) - sample K m x (zetaPt l k)) / D K x‖^2} ≤ δ := by
  intro hS hP l hl δ hδ
  obtain ⟨C, _, hC⟩ := hP
  let B : ℝ := ∑ k ∈ modes l, 10^7 * (1+‖zetaPt l k‖)^2
  have hs (k : ℤ) : 2 ≤ (zetaPt l k).re := by
    have hl' : (2:ℝ) ≤ l := by exact_mod_cast hl
    simp only [zetaPt, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero, A]
    exact le_trans (by norm_num : (2:ℝ) ≤ 2^8) (pow_le_pow_left₀ (by norm_num) hl' 8)
  have ht : Tendsto (fun K => C * (h K)^(-(1/12):ℝ) + 2*B * (h K)^(-(1/3):ℝ))
      atTop (𝓝 0) := by
    have t₁ := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/12)).comp
      h_tendsto).const_mul C
    have t₂ := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/3)).comp
      h_tendsto).const_mul (2*B)
    simpa only [Function.comp_apply, mul_zero, add_zero] using t₁.add t₂
  filter_upwards [eventually_ge_atTop 2, hC, ht.eventually (eventually_lt_nhds hδ)]
    with K hK hCK hsmall
  intro m hm
  let d : X K → ℝ := fun x => ‖(D K x)⁻¹‖
  let E (k : ℤ) (x : X K) := ‖test K x (zetaPt l k) - sample K m x (zetaPt l k)‖^2
  let Y (x : X K) := ∑ k ∈ modes l, E k x
  have hd : Integrable d (μ K) :=
    ((continuous_D hK).inv₀ (D_ne_zero hK)).norm.integrableOn_Icc
  have hi (k : ℤ) (_ : k ∈ modes l) : Integrable (E k) (μ K) :=
    (hS.2.2.2 hK hm (hs k)).1
  have hY : Integrable Y (μ K) := integrable_finsetSum _ hi
  have hb : (∫ x, Y x ∂μ K) ≤ B / h K := by
    unfold Y B
    rw [integral_finsetSum _ hi, Finset.sum_div]
    exact Finset.sum_le_sum fun k _ => (hS.2.2.2 hK hm (hs k)).2
  have he (x : X K) : (∑ k ∈ modes l,
      ‖(test K x (zetaPt l k) - sample K m x (zetaPt l k)) / D K x‖^2) = Y x * (d x)^2 := by
    simp only [div_eq_mul_inv, norm_mul, mul_pow, Y, E, d, Finset.sum_mul]
  simp_rw [he]
  have hu := geom_h_pos hK
  have hT := Real.rpow_pos_of_pos hu (1/3:ℝ)
  calc
    _ ≤ (∫ x, d x ∂μ K) / (h K)^(1/3:ℝ) + 2*((h K)^(1/3:ℝ))^2 * (∫ x, Y x ∂μ K) :=
      disc_markov (fun x => norm_nonneg _) (fun x => Finset.sum_nonneg fun k _ =>
        sq_nonneg _) hd hY hT
    _ ≤ C * (h K)^(1/4:ℝ) / (h K)^(1/3:ℝ) + 2*((h K)^(1/3:ℝ))^2 * (B / h K) :=
      (add_le_add (div_le_div_of_nonneg_right hCK.1 hT.le)
        (mul_le_mul_of_nonneg_left hb (by positivity)))
    _ ≤ δ := (disc_exponents hu C B).le.trans hsmall.le

end SM4
end
end

section
noncomputable section
open MeasureTheory Filter V17 Finset
open scoped Classical
namespace SM4

theorem dratio_long_tail : ∀ᶠ K in atTop, ∀ u : ℝ, 10 * Real.log (h K) < u →
    (μ K).real {x | Real.exp u ≤ Dratio K x} ≤ 20000 * Real.exp (-u) := by
  filter_upwards [eventually_S_lower, eventually_ge_atTop 2,
    h_tendsto.eventually (eventually_ge_atTop 1)] with K hS hK hh u hu
  have hpos : 0 < h K := geom_h_pos hK
  have he : h K ^ 2 ≤ Real.exp u := by
    rw [← Real.exp_log hpos, sq, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith only [hu, Real.log_nonneg hh]
  let r := Real.exp u / (100 * Real.sqrt (h K))
  have hr : 0 < r := by unfold r; positivity
  have hsub : {x | Real.exp u ≤ Dratio K x} ⊆ {x | r ^ 2 ≤ ‖D K x‖ ^ 2} := by
    intro x hx
    have hpx : 0 < S K x := lt_of_lt_of_le (by positivity) (hS x)
    have hle : r ≤ ‖D K x‖ := by
      unfold r
      rw [div_eq_mul_one_div]
      exact (mul_le_mul_of_nonneg_left (hS x) (Real.exp_pos u).le).trans
        ((le_div_iff₀ hpx).mp hx)
    exact pow_le_pow_left₀ hr.le hle 2
  have hi : Integrable (fun x => ‖D K x‖ ^ 2) (μ K) :=
    integrable_prodL_norm_sq hK (by simp)
  have hb : (∫ x, ‖D K x‖ ^ 2 ∂μ K) ≤ 2 * h K :=
    integral_prodL_norm_sq_le hK (by simp)
  have hm := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ (fun _ => sq_nonneg _)) hi (r ^ 2)
  refine (measureReal_mono (μ := μ K) hsub).trans ?_
  apply le_of_mul_le_mul_left _ (pow_pos hr 2)
  refine (hm.trans hb).trans ?_
  unfold r
  rw [div_pow, mul_pow, Real.sq_sqrt hpos.le, Real.exp_neg]
  have hex := Real.exp_pos u
  field_simp
  nlinarith only [he]

private lemma dratio_poly (u : ℝ) (hu : 0 ≤ u) :
    (1 + u)^2 * Real.exp (-u/1000) ≤ 4000^2 * Real.exp (-(1/2000)*u) := by
  have hp : 1 + u ≤ 4000 * Real.exp (u/4000) := by
    linarith only [Real.add_one_le_exp (u/4000)]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hp 2)
    (Real.exp_pos _).le).trans_eq ?_
  rw [mul_pow, sq (Real.exp _), mul_assoc, ← Real.exp_add, ← Real.exp_add]
  congr 2
  ring

def DratioShortBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ K in atTop, ∀ u : ℝ, 1 ≤ u → u ≤ 10 * Real.log (h K) →
    (μ K).real {x | Real.exp u ≤ Dratio K x} ≤ C * (1+u)^2 * Real.exp (-u/1000)

theorem smallRatio_of_short (hs : DratioShortBound) : SmallRatio := by
  obtain ⟨C,hC,hshort⟩ := hs
  let B := Real.exp 1 + C * 4000^2 + 20000
  refine ⟨B, 1/2000, by unfold B; positivity, by norm_num, ?_⟩
  filter_upwards [hshort, dratio_long_tail] with K hk hl u hu
  rcases lt_or_ge u 1 with hu1 | hu1
  · have hB : Real.exp 1 ≤ B := by unfold B; linarith
    refine measureReal_le_one.trans (le_trans ?_ (mul_le_mul_of_nonneg_right hB
      (Real.exp_pos _).le))
    rw [← Real.exp_add]
    exact Real.one_le_exp_iff.mpr (by linarith)
  rcases le_or_gt u (10 * Real.log (h K)) with hsm | hlg
  · refine (hk u hu1 hsm).trans ?_
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left (dratio_poly u hu) hC.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by unfold B; linarith [Real.exp_pos 1]) (Real.exp_pos _).le
  · refine (hl u hlg).trans ?_
    exact mul_le_mul (by unfold B; linarith [Real.exp_pos 1])
      (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (by unfold B; positivity)

theorem smallRatio_of_estimates
    (hs : Sampling → TestEst → ProductEst → DistEst → DratioShortBound) :
    Sampling → TestEst → ProductEst → DistEst → SmallRatio :=
  fun h₁ h₂ h₃ h₄ => smallRatio_of_short (hs h₁ h₂ h₃ h₄)

private lemma dratio_tail_integral {C c : ℝ} (hC : 0 < C) (hc : 0 < c) :
    (∫⁻ t : ℝ in Set.Ioi 0, ENNReal.ofReal (2*C * (t * Real.exp (-(c*t))))) =
      ENNReal.ofReal (2*C * (1/c)^2) := by
  have hi : Integrable (fun t : ℝ => t * Real.exp (-(c*t)))
      (volume.restrict (Set.Ioi 0)) := by
    simpa only [Real.rpow_one, neg_mul, IntegrableOn] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (s := 1) (p := 1) (b := c)
        (by norm_num) (by norm_num) hc)
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0:ℝ))]
      (fun t => 2*C * (t * Real.exp (-(c*t)))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change 0 < t at ht
    change (0:ℝ) ≤ _
    positivity
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.const_mul (2*C)) hnn, integral_const_mul]
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (by norm_num) hc
  rw [show (2:ℝ)-1 = 1 by norm_num, Real.Gamma_two] at h
  simp only [Real.rpow_one, Real.rpow_two, mul_one] at h
  rw [h]

theorem measurable_Dratio {K : ℕ} (hK : 2 ≤ K) : Measurable (Dratio K) := by
  have hpre (v : ℝ) : Continuous (fun x => pre K x v) :=
    continuous_finsetSum _ fun n _ => (continuous_mult K n).div_const _
  have hS : Continuous (S K) :=
    (continuous_finsetSum (big K) fun p _ =>
      ((hpre (1-y K p)).norm.pow 2).div_const (p : ℝ)).sqrt
  exact (continuous_D hK).norm.measurable.div hS.measurable

theorem tailGoal_of_bound {K : ℕ} (hK : 2 ≤ K) {C c : ℝ}
    (hC : 0 < C) (hc : 0 < c)
    (hsmall : ∀ u : ℝ, 0 ≤ u →
      (μ K).real {x | Real.exp u ≤ Dratio K x} ≤ C * Real.exp (-c*u)) :
    TailGoal K (2*C * (1/c)^2) := by
  let g := fun x => lp (Dratio K x)
  have hm := measurable_Dratio hK
  have hgm : Measurable g := measurable_const.max hm.log
  have hgn : 0 ≤ᵐ[μ K] g := Eventually.of_forall fun x => le_max_left _ _
  have h2 : 0 ≤ᵐ[μ K] (fun x => g x ^ 2) := Eventually.of_forall fun x => sq_nonneg _
  have hInt (x : X K) : (∫ t in (0:ℝ)..g x, 2*t) = (g x)^2 := by
    rw [intervalIntegral.integral_const_mul, integral_id]
    ring
  have hb : (∫⁻ x, ENNReal.ofReal ((g x)^2) ∂μ K) ≤ ENNReal.ofReal (2*C * (1/c)^2) := by
    simp_rw [← hInt]
    have hp : ∀ᵐ t ∂volume.restrict (Set.Ioi (0:ℝ)), 0 ≤ 2*t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact mul_nonneg (by norm_num) (le_of_lt ht)
    rw [lintegral_comp_eq_lintegral_meas_lt_mul (g := fun t => 2*t) (μ K) hgn hgm.aemeasurable
      (fun _ _ => (continuous_const.mul continuous_id).intervalIntegrable _ _) hp,
      ← dratio_tail_integral hC hc]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change 0 < t at ht
    have sub : {x | t < g x} ⊆ {x | Real.exp t ≤ Dratio K x} := by
      intro x hx
      have hlt := (lt_max_iff.mp (show t < max 0 (Real.log (Dratio K x)) from hx)).resolve_left
        (not_lt.mpr ht.le)
      have hn : 0 ≤ Dratio K x := div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
      have hne : Dratio K x ≠ 0 := by
        intro hz
        rw [hz, Real.log_zero] at hlt
        exact (not_lt.mpr ht.le) hlt
      exact (Real.le_log_iff_exp_le (lt_of_le_of_ne hn (Ne.symm hne))).mp hlt.le
    have hprob := ENNReal.ofReal_le_ofReal (hsmall t ht.le)
    rw [ofReal_measureReal (measure_ne_top (μ K) _)] at hprob
    refine le_trans (mul_le_mul_left ((measure_mono sub).trans hprob)
      (ENNReal.ofReal (2*t))) ?_
    rw [← ENNReal.ofReal_mul (by positivity), neg_mul]
    exact le_of_eq (congrArg ENNReal.ofReal (by ring))
  have hg2 : AEStronglyMeasurable (fun x => g x ^ 2) (μ K) :=
    (hgm.pow_const 2).aestronglyMeasurable
  refine ⟨hm, ⟨hg2, (hasFiniteIntegral_iff_ofReal h2).mpr
    (hb.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  change (∫ x, g x ^ 2 ∂μ K) ≤ _
  rw [integral_eq_lintegral_of_nonneg_ae h2 hg2]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

theorem tailGoal_of_smallRatio (hs : SmallRatio) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ K in atTop, TailGoal K C := by
  obtain ⟨C,c,hC,hc,hsmall⟩ := hs
  refine ⟨2*C * (1/c)^2, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 2, hsmall] with K hK hk
  exact tailGoal_of_bound hK hC hc hk

end SM4
end
end
