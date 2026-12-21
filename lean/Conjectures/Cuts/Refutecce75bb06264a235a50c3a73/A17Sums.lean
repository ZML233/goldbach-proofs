import Conjectures.Cuts.Refutecce75bb06264a235a50c3a73.A17Goal
import Conjectures.Cuts.Refutecce75bb06264a235a50c3a73.A17Base
import Conjectures.Cuts.Refutecce75bb06264a235a50c3a73.A17Anal
import Conjectures.Cuts.Refutecce75bb06264a235a50c3a73.A17Mult

section Sourcemeas
noncomputable section
open MeasureTheory Finset
open scoped Classical ComplexConjugate

namespace V17

theorem e_two_pi_fract (u : ℝ) :
    e (2 * Real.pi * Int.fract u) = e (2 * Real.pi * u) := by
  unfold e
  rw [Int.fract, mul_sub, Complex.ofReal_sub, mul_sub, Complex.exp_sub]
  have he : Complex.I * ((2 * Real.pi * (⌊u⌋ : ℝ) : ℝ) : ℂ) =
      (⌊u⌋ : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [he, Complex.exp_int_mul_two_pi_mul_I, div_one]

theorem e_draw_of_mem_mid (K : ℕ) (ε : ℝ) (y : Ω K) {n : ℕ}
    (hn : n ∈ mid K ε) :
    e (2 * Real.pi * draw K ε y (Fin.ofNat (K+1) n)) =
      mult K y.1 n * e (2 * Real.pi * y.2 (Fin.ofNat (K+1) n) / (h K)^2) := by
  have hnK : n ≤ K := (mem_Icc.mp (mem_sdiff.mp (mem_filter.mp hn).1).1).2
  have hv : (Fin.ofNat (K+1) n).val = n := Nat.mod_eq_of_lt (Nat.lt_succ_of_le hnK)
  simp only [draw, hv, ite_eq_left hn]
  rw [e_two_pi_fract, mul_add, ← mul_div_assoc]
  simp only [mult, e, Complex.ofReal_add, mul_add, Complex.exp_add]

theorem e_draw_of_notMem_mid (K : ℕ) (ε : ℝ) (y : Ω K) {n : ℕ}
    (hnK : n ≤ K) (hn : n ∉ mid K ε) :
    e (2 * Real.pi * draw K ε y (Fin.ofNat (K+1) n)) =
      e (2 * Real.pi * y.2 (Fin.ofNat (K+1) n)) := by
  have hv : (Fin.ofNat (K+1) n).val = n := Nat.mod_eq_of_lt (Nat.lt_succ_of_le hnK)
  simp only [draw, hv, ite_eq_right hn]

theorem measurable_block (K : ℕ) (s : Finset ℕ) (c : ℝ) :
    Measurable (fun y : X K => block K s c y) := by
  apply Continuous.measurable
  unfold block e
  fun_prop

theorem measurable_mult_sum (K : ℕ) (s : Finset ℕ) (b : ℕ → ℂ) :
    Measurable (fun x : X K => ∑ n ∈ s, b n * mult K x n) := by
  apply Continuous.measurable
  unfold mult e arg
  fun_prop

theorem measurable_mult_twist (K : ℕ) (s : Finset ℕ) (z : ℂ) :
    Measurable (fun x : X K => ∑ n ∈ s,
      mult K x n * Complex.exp (-Complex.I * z * (Real.log n : ℂ)) / (Real.sqrt n : ℂ)) := by
  apply Continuous.measurable
  unfold mult e arg
  fun_prop

theorem measurable_mult_noise_sum (K : ℕ) (s : Finset ℕ) (b : ℕ → ℂ) :
    Measurable (fun y : Ω K => ∑ n ∈ s, b n * mult K y.1 n *
      e (2 * Real.pi * y.2 (Fin.ofNat (K+1) n) / (h K)^2)) := by
  apply Continuous.measurable
  unfold mult e arg
  fun_prop

private theorem avmeas_draw (K : ℕ) (ε : ℝ) : Measurable (draw K ε) := by
  apply Measurable.of_eval
  intro i
  by_cases hi : i.val ∈ mid K ε
  · simp only [draw, ite_eq_left hi, arg]
    apply Measurable.fract
    fun_prop
  · simp only [draw, ite_eq_right hi]
    fun_prop

theorem measurable_F_draw (G : ℂ → ℂ) (K : ℕ) (ε : ℝ) (z : ℂ) :
    Measurable (fun y : Ω K => F G K (draw K ε y) z) := by
  have hc : Continuous (fun x : X K => F G K x z) := by
    unfold F
    fun_prop
  exact hc.measurable.comp (avmeas_draw K ε)

def T (K : ℕ) (x : X K) (z : ℂ) : ℂ :=
  ∑ n ∈ Icc 1 K, e (2 * Real.pi * x (Fin.ofNat (K+1) n)) *
    Complex.exp (-Complex.I * z * (Real.log n : ℂ)) / (Real.sqrt n : ℂ)

theorem measurable_T_draw (K : ℕ) (ε : ℝ) (z : ℂ) :
    Measurable (fun y : Ω K => T K (draw K ε y) z) := by
  have hc : Continuous (fun x : X K => T K x z) := by
    unfold T e
    fun_prop
  exact hc.measurable.comp (avmeas_draw K ε)

theorem measurable_iSup_norm_on {Y : Type*} [MeasurableSpace Y]
    (S : Set ℂ) (f : Y → ℂ → ℂ)
    (hm : ∀ z ∈ S, Measurable (fun y => f y z))
    (hc : ∀ y, ContinuousOn (f y) S) :
    Measurable (fun y => ⨆ z : S, ‖f y z‖) := by
  obtain ⟨D, hD, hd⟩ := TopologicalSpace.exists_countable_dense S
  let : Countable D := hD.to_subtype
  have he : (fun y => ⨆ z : S, ‖f y z‖) = fun y => ⨆ z : D, ‖f y z.val‖ := by
    funext y
    exact (hd.ciSup' (hc y).domRestrict.norm).symm
  rw [he]
  exact Measurable.iSup fun z => (hm z.val z.val.property).norm

theorem measurable_F_draw_disk (G : ℂ → ℂ) (K : ℕ) (ε : ℝ) (b : ℂ) (r : ℝ)
    (hc : ∀ y, ContinuousOn (F G K (draw K ε y)) (Metric.closedBall b r)) :
    Measurable (fun y : Ω K =>
      ⨆ z : Metric.closedBall b r, ‖F G K (draw K ε y) z‖) :=
  measurable_iSup_norm_on _ (fun y => F G K (draw K ε y))
    (fun z _ => measurable_F_draw G K ε z) hc

theorem measurable_T_draw_disk (K : ℕ) (ε : ℝ) (b : ℂ) (r : ℝ) :
    Measurable (fun y : Ω K =>
      ⨆ z : Metric.closedBall b r, ‖T K (draw K ε y) z‖) := by
  refine measurable_iSup_norm_on _ (fun y => T K (draw K ε y))
    (fun z _ => measurable_T_draw K ε z) ?_
  intro y
  apply Continuous.continuousOn
  unfold T
  fun_prop

private theorem avmeas_cos (w z : ℂ) (v l d : ℝ) :
    2 * Complex.cos (w + v - z * l) / (d : ℂ) =
      Complex.exp (Complex.I * w) *
        (e v * Complex.exp (-Complex.I * z * (l : ℂ)) / (d : ℂ)) +
      Complex.exp (-Complex.I * w) *
        star (e v * Complex.exp (-Complex.I * conj z * (l : ℂ)) / (d : ℂ)) := by
  simp only [Complex.two_cos, Complex.star_def, e, map_div₀, map_mul, ← Complex.exp_conj,
    Complex.conj_ofReal, map_neg, Complex.conj_I, starRingEnd_self_apply]
  simp only [add_div, ← mul_div_assoc, ← Complex.exp_add]
  congr 3 <;> ring

theorem F_eq_T (G : ℂ → ℂ) (K : ℕ) (x : X K) (z : ℂ) :
    F G K x z = rr K z + Complex.exp (Complex.I * theta G z) * T K x z +
      Complex.exp (-Complex.I * theta G z) * star (T K x (conj z)) := by
  rw [F, T, T, star_sum, Finset.mul_sum, Finset.mul_sum, add_assoc,
    ← Finset.sum_add_distrib]
  congr 1
  exact sum_congr rfl fun n _ => avmeas_cos _ _ _ _ _

end V17
end
end Sourcemeas

section Sourceclos
noncomputable section
open Filter Finset
open scoped Classical ComplexConjugate Topology
namespace V17

theorem amp_norm_add_div_zed {K : ℕ} {ε : ℝ} {A D : ℂ}
    (ha : amp K ε A D) (r : ℤ) :
    Real.sqrt (B K ε) / 4 ≤ ‖A + D / zed (P K) (M K ε) r‖ := by
  have hz : ‖zed (P K) (M K ε) r‖ = 1 := by simp [zed, e, Complex.norm_exp]
  have ht := norm_sub_le (A + D / zed (P K) (M K ε) r) (D / zed (P K) (M K ε) r)
  rw [add_sub_cancel_right, norm_div, hz, div_one] at ht
  linarith [ha.1, ha.2.2.2, Real.sqrt_nonneg (B K ε)]

private lemma avclos_cos (u : ℂ) :
    2 * Complex.cos u = Complex.exp (Complex.I * u) + Complex.exp (-Complex.I * u) := by
  rw [Complex.cos, mul_comm u, neg_mul u, mul_comm u, neg_mul]
  ring

lemma avclos_F_eq (G : ℂ → ℂ) (K : ℕ) (x : X K) (z : ℂ) :
    F G K x z = rr K z +
      (Complex.exp (Complex.I * theta G z) * positiveSum K (Icc 1 K) x z +
       Complex.exp (-Complex.I * theta G z) * conj (positiveSum K (Icc 1 K) x (conj z))) := by
  unfold F positiveSum
  rw [map_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  refine sum_congr rfl fun n _ => ?_
  simp only [avclos_cos, e, map_div₀, map_add, map_mul, ← Complex.exp_conj, map_neg, Complex.conj_I,
    Complex.conj_ofReal, starRingEnd_self_apply, neg_neg, ← mul_div_assoc, ← add_div,
    ← Complex.exp_add]
  congr 3 <;> ring

set_option maxHeartbeats 600000 in
private lemma avclos_model (w v : ℂ) (t₀ : ℝ) :
    2 * Complex.cos (w + ((t₀ + Complex.arg v : ℝ) : ℂ)) * (‖v‖ : ℂ) =
      Complex.exp (Complex.I * ((t₀ : ℂ) + w)) * v +
      Complex.exp (-Complex.I * ((t₀ : ℂ) + w)) * conj v := by
  have hp := Complex.norm_mul_exp_arg_mul_I v
  have hm := congrArg (fun z : ℂ => conj z) hp
  simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I] at hm
  rw [avclos_cos, Complex.ofReal_add, add_mul]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [show Complex.I * (w + ((t₀ : ℂ) + Complex.arg v)) =
        Complex.I * ((t₀ : ℂ) + w) + (Complex.arg v : ℂ) * Complex.I by ring,
      Complex.exp_add, mul_assoc, mul_comm _ (‖v‖ : ℂ), hp]
  · rw [show -Complex.I * (w + ((t₀ : ℂ) + Complex.arg v)) =
        -Complex.I * ((t₀ : ℂ) + w) + (Complex.arg v : ℂ) * -Complex.I by ring,
      Complex.exp_add, mul_assoc, mul_comm _ (‖v‖ : ℂ), hm]

private lemma avclos_branch {u q T v : ℂ} {r δ : ℝ}
    (hq : q.re ≤ 6) (hu : ‖u - q‖ ≤ δ) (hδ : δ ≤ 1) (hT : ‖T - v‖ ≤ 10 * r) :
    ‖Complex.exp u * T - Complex.exp q * v‖ ≤
      Real.exp 6 * (30 * r + 2 * δ * ‖v‖) := by
  have he := Complex.norm_exp_sub_one_le (hu.trans hδ)
  have he' : ‖Complex.exp (u - q)‖ ≤ 3 := by
    have hh := norm_add_le (Complex.exp (u - q) - 1) (1 : ℂ)
    rw [sub_add_cancel, norm_one] at hh
    linarith
  have hfac : Complex.exp u * T - Complex.exp q * v = Complex.exp q *
      (Complex.exp (u-q) * (T-v) + (Complex.exp (u-q) - 1) * v) := by
    have hx : Complex.exp u = Complex.exp q * Complex.exp (u-q) := by
      rw [← Complex.exp_add]; congr 1; ring
    calc
      _ = (Complex.exp q * Complex.exp (u-q)) * T - Complex.exp q * v := by rw [← hx]
      _ = _ := by ring
  rw [hfac, norm_mul, Complex.norm_exp]
  refine mul_le_mul (Real.exp_le_exp.mpr hq) ?_ (norm_nonneg _) (Real.exp_pos _).le
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    exact (mul_le_mul he' hT (norm_nonneg _) (by norm_num)).trans (by linarith)
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (he.trans (by linarith)) (norm_nonneg _)


private lemma avclos_error {r δ m : ℝ} (hr : 0 < r) (hm : r^5/4 ≤ m) :
    r + (Real.exp 6 * (30*r + 2*δ*m) + Real.exp 6 * (30*r + 2*δ*m)) ≤
      ((1 + 60 * Real.exp 6) * (4 / r^4) + 4 * Real.exp 6 * δ) * m := by
  have h1 : r ≤ (4 / r^4) * m := calc
    _ = (4 / r^4) * (r^5/4) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hm (by positivity)
  linarith only [mul_le_mul_of_nonneg_left h1
    (show 0 ≤ 1 + 60 * Real.exp 6 by positivity)]

lemma avclos_near_bound {G : ℂ → ℂ} {K : ℕ} {x : X K} {b : ℝ} {v : ℂ} {r δ d : ℝ}
    (hr : 0 < r) (hv : r^5 / 4 ≤ ‖v‖) (hδ : δ ≤ 1)
    (hd : (1 + 60 * Real.exp 6) * (4 / r^4) + 4 * Real.exp 6 * δ ≤ d^2)
    (hb : (theta G b).im = 0)
    (happ : ∀ w : ℂ, ‖w‖ ≤ 6 →
      let z := (b : ℂ) + w / (h K : ℂ)
      ‖positiveSum K (Icc 1 K) x z - v‖ ≤ 10*r ∧
      ‖theta G z - theta G b - w‖ ≤ δ ∧ ‖rr K z‖ ≤ r) :
    near G K x b v d := by
  intro w hw
  let z := (b : ℂ) + w / (h K : ℂ)
  let T := positiveSum K (Icc 1 K) x
  let q := ((theta G b).re : ℂ) + w
  have hb' : ((theta G b).re : ℂ) = theta G b := by
    apply Complex.ext <;> simp [hb]
  obtain ⟨ht, hu, hrr⟩ := happ w hw
  have hc : ‖conj (T (conj z)) - conj v‖ ≤ 10*r := by
    rw [← map_sub, Complex.norm_conj]
    simpa only [T, z, map_add, map_div₀, Complex.conj_ofReal] using
      (happ (conj w) (by simpa using hw)).1
  have hu' : ‖theta G z - q‖ ≤ δ := by
    unfold q
    rw [hb', ← sub_sub]
    exact hu
  have hwi := (Complex.abs_im_le_norm w).trans hw
  have hp : ‖Complex.exp (Complex.I * theta G z) * T z -
      Complex.exp (Complex.I * q) * v‖ ≤ Real.exp 6 * (30*r + 2*δ*‖v‖) := by
    apply avclos_branch _ _ hδ ht
    · simp [q]
      linarith [(abs_le.mp hwi).1]
    · rw [← mul_sub, norm_mul, Complex.norm_I, one_mul]
      exact hu'
  have hm : ‖Complex.exp (-Complex.I * theta G z) * conj (T (conj z)) -
      Complex.exp (-Complex.I * q) * conj v‖ ≤ Real.exp 6 * (30*r + 2*δ*‖v‖) := by
    have hl : (-Complex.I * q).re ≤ 6 := by
      simpa [q] using (abs_le.mp hwi).2
    have hl' : ‖-Complex.I * theta G z - -Complex.I * q‖ ≤ δ := by
      rw [← mul_sub, norm_mul, norm_neg, Complex.norm_I, one_mul]
      exact hu'
    simpa only [Complex.norm_conj] using avclos_branch hl hl' hδ hc
  have hv0 : 0 < ‖v‖ := lt_of_lt_of_le (by positivity) hv
  have hc0 : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv0.ne'
  rw [div_sub' hc0, mul_comm (‖v‖ : ℂ), avclos_model, norm_div, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hv0, div_le_iff₀ hv0, avclos_F_eq]
  rw [add_sub_assoc, add_sub_add_comm]
  exact (norm_add_le _ _).trans ((add_le_add hrr
    ((norm_add_le _ _).trans (add_le_add hp hm))).trans
      ((avclos_error hr hv).trans (mul_le_mul_of_nonneg_right hd hv0.le)))

theorem near_of_positiveSum (G : ℂ → ℂ) {ε d : ℝ} (he : 0 < ε) (hd : 0 < d) :
    ∀ᶠ K : ℕ in atTop, ∀ (b : ℝ) (x : X K) (v : ℂ),
      Real.sqrt (B K ε) / 4 ≤ ‖v‖ →
      (theta G b).im = 0 →
      (∀ w : ℂ, ‖w‖ ≤ 6 →
        let z := (b : ℂ) + w / (h K : ℂ)
        ‖positiveSum K (Icc 1 K) x z - v‖ ≤ 10 * R K ε ∧
        ‖theta G z - theta G b - w‖ ≤ 70 / ((K : ℝ) * h K) ∧
        ‖rr K z‖ ≤ R K ε) → near G K x b v d := by
  have th : Tendsto h atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have tr : Tendsto (fun K => R K ε) atTop atTop :=
    (tendsto_rpow_atTop (show 0 < ε/100 by positivity)).comp th
  have td : Tendsto (fun K : ℕ => 70 / ((K : ℝ) * h K)) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ th).const_div_atTop 70
  have t4 : Tendsto (fun K : ℕ => 4 / (R K ε)^4) atTop (𝓝 0) :=
    ((tendsto_pow_atTop (show (4 : ℕ) ≠ 0 by decide)).comp tr).const_div_atTop 4
  have te : Tendsto (fun K : ℕ => (1 + 60 * Real.exp 6) * (4 / (R K ε)^4) +
      4 * Real.exp 6 * (70 / ((K : ℝ) * h K))) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      (t4.const_mul (1 + 60 * Real.exp 6)).add (td.const_mul (4 * Real.exp 6))
  filter_upwards [tr.eventually_gt_atTop 0, td.eventually (gt_mem_nhds zero_lt_one),
    te.eventually (gt_mem_nhds (show 0 < d^2 by positivity))] with K hr hδ hE
  intro b x v hv hb happ
  have hs : Real.sqrt (B K ε) = (R K ε)^5 := by
    rw [B, show R K ε ^ 10 = (R K ε ^ 5)^2 by ring, Real.sqrt_sq (by positivity)]
  rw [hs] at hv
  exact avclos_near_bound hr hv (le_of_lt hδ) (le_of_lt hE) hb happ

end V17
end
end Sourceclos

section SourceSum
noncomputable section
open MeasureTheory Finset Filter
open scoped Classical
namespace V17

lemma tail_eq {K : ℕ} (hk : 1 ≤ K) (hh : 0 < h K) :
    (Icc 1 K : Finset ℕ).filter (fun (n : ℕ) => h K - 2 * Real.log (h K) < Real.log n) =
    tailSet K := by
  ext n
  simp only [tailSet,mem_filter]
  refine and_congr_right fun hn => ?_
  simpa only [not_le] using (not_iff_not.mpr (band_log_cut_iff hk hh (mem_Icc.mp hn).1)).symm

lemma positiveSum_other {K : ℕ} {ε : ℝ} (y : Ω K) (z : ℂ) (s : Finset ℕ)
    (hs : s ⊆ Icc 1 K) (hdis : ∀ n ∈ s, n ∉ mid K ε) :
    positiveSum K s (draw K ε y) z = positiveSum K s y.2 z := by
  refine sum_congr rfl fun n hn => ?_
  rw [e_draw_of_notMem_mid K ε y (mem_Icc.mp (hs hn)).2 (hdis n hn)]

lemma positiveSum_decomp {ε : ℝ} (he : 0 < ε) (he' : ε < 1/2) :
    ∀ᶠ K in atTop, ∀ (y : Ω K) (z : ℂ),
      positiveSum K (Icc 1 K) (draw K ε y) z =
        positiveSum K (low K ε) y.2 z + positiveSum K (side K ε) y.2 z +
        positiveSum K (mid K ε) (draw K ε y) z + positiveSum K (tailSet K) y.2 z := by
  filter_upwards [band_total_sum_eventually (E := ℂ) he he',
      band_parameters_eventually he he'] with K hsum hp
  intro y z
  have heq (s : Finset ℕ) (hs : s ⊆ Icc 1 K) (hs' : s ⊆ low K ε ∪ side K ε) :
      positiveSum K s (draw K ε y) z = positiveSum K s y.2 z :=
    positiveSum_other y z _ hs (fun n hn hm => (mem_sdiff.mp (mem_filter.mp hm).1).2 (hs' hn))
  have hh : positiveSum K (tailSet K) (draw K ε y) z = positiveSum K (tailSet K) y.2 z :=
    positiveSum_other _ _ _ (filter_subset _ _) (fun n hn hm =>
      (mem_filter.mp hn).2.not_ge (mem_filter.mp hm).2)
  rw [← heq (low K ε) (filter_subset _ _) subset_union_left,
    ← heq (side K ε) (filter_subset _ _) subset_union_right,← hh]
  unfold positiveSum
  rw [hsum,tail_eq hp.1 (by linarith [hp.2.1])]

def LowGoal (K : ℕ) (ε : ℝ) (j : ℕ) (r : ℤ) : Prop :=
  ∃ E : Set (Ω K), MeasurableSet E ∧ (law K).real E ≤ 2 * noiseRate K / 5 ∧
    ∀ y ∉ E, ∀ w : ℂ, ‖w‖ ≤ 6 →
      let z := (loc K j r:ℂ) + w / (h K:ℂ)
      ‖positiveSum K (low K ε) y.2 z + positiveSum K (side K ε) y.2 z -
        bandValue K ε (center K j) r y‖ ≤ 2 * R K ε
def HighGoal (K : ℕ) (ε b : ℝ) : Prop :=
  ∃ E : Set (Ω K), MeasurableSet E ∧ (law K).real E ≤ noiseRate K / 5 ∧
    ∀ y ∉ E, ∀ w : ℂ, ‖w‖ ≤ 6 →
      ‖positiveSum K (tailSet K) y.2 ((b:ℂ)+w/(h K:ℂ))‖ ≤ R K ε
def NoiseGoal (K : ℕ) (ε b : ℝ) : Prop :=
  ∃ E : Set (Ω K), MeasurableSet E ∧ (law K).real E ≤ noiseRate K / 5 ∧
    ∀ y ∉ E, ∀ w : ℂ, ‖w‖ ≤ 6 →
      let z := (b:ℂ)+w/(h K:ℂ)
      ‖positiveSum K (mid K ε) (draw K ε y) z - pureSum K (mid K ε) y.1 z‖ ≤ R K ε
def FourGoal (K : ℕ) (ε b : ℝ) : Prop :=
  ∃ E : Set (Ω K), MeasurableSet E ∧ (law K).real E ≤ noiseRate K / 5 ∧
    ∀ y ∉ E, ∀ w : ℂ, ‖w‖ ≤ 6 →
      ‖pureSum K (mid K ε) y.1 ((b:ℂ)+w/(h K:ℂ))‖ ≤ 4 * R K ε

lemma total_close {a b c d e t : ℂ} {r : ℝ}
    (h1 : ‖a+b-t‖ ≤ 2*r) (h2 : ‖c-d‖ ≤ r) (h3 : ‖d‖ ≤ 4*r) (h4 : ‖e‖ ≤ r) :
    ‖a+b+c+e-t‖ ≤ 10*r := by
  have ht : ‖c‖ ≤ 5*r := by
    have h := norm_add_le (c-d) d
    rw [sub_add_cancel] at h
    linarith
  rw [show a+b+c+e-t = a+b-t+c+e by ring]
  linarith [norm_add_le (a+b-t+c) e,norm_add_le (a+b-t) c,norm_nonneg c]

lemma sumGoal_eventually {ε : ℝ} (he : 0 < ε) (he' : ε < 1/2) :
    ∀ᶠ K in atTop, ∀ j r,
      LowGoal K ε j r → HighGoal K ε (loc K j r) → NoiseGoal K ε (loc K j r) →
      FourGoal K ε (loc K j r) → SumGoal K ε j r := by
  filter_upwards [positiveSum_decomp he he'] with K hk
  rintro j r ⟨A,hA,hA',ha⟩ ⟨B,hB,hB',hb⟩ ⟨C,hC,hC',hc⟩ ⟨D,hD,hD',hd⟩
  refine ⟨A ∪ B ∪ C ∪ D, ((hA.union hB).union hC).union hD, ?_, ?_⟩
  · linarith [measureReal_union_le (μ := law K) A B,
      measureReal_union_le (μ := law K) (A ∪ B) C, measureReal_union_le (μ := law K) (A ∪ B ∪ C) D]
  intro y hy w hw
  simp only [Set.mem_union, not_or] at hy
  rw [hk]
  exact total_close (ha y hy.1.1.1 w hw) (hc y hy.1.2 w hw)
    (hd y hy.2 w hw) (hb y hy.1.1.2 w hw)

lemma nearGoal_eventually {G : ℂ → ℂ} (hG : LG G) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ K in atTop, ∀ j r, inZone K (loc K j r) →
      SumGoal K ε j r → NearGoal G K ε j r := by
  obtain ⟨C,hC,hrr⟩ := rr_local
  filter_upwards [near_of_positiveSum G he (show 0 < tol by unfold tol; norm_num),
      hrr, (R_tendsto he).eventually_ge_atTop C,theta_local G hG] with K hnear hr hR ht
  rintro j r hz ⟨E,hm,hp,hs⟩
  refine ⟨E,hm,hp,?_⟩
  intro y hy hy'
  refine hnear _ _ _ (amp_norm_add_div_zed hy r) (theta_ofReal_im G hG _) ?_
  intro w hw
  have hw' : ‖w‖ ≤ 7 := by linarith
  exact ⟨hs y hy' w hw,(ht _ hz.1 hz.2 w hw').2.2, (hr _ hz.1 hz.2 w hw').2.trans hR⟩

end V17
end
end SourceSum

section Sourceparse
noncomputable section
open MeasureTheory Finset ProbabilityTheory
open scoped Classical ComplexConjugate
namespace V17.Phase

def uni : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)

theorem uni_prob : IsProbabilityMeasure uni := by
  constructor
  simp [uni, Real.volume_Icc]

theorem cube (K : ℕ) : μ K = Measure.pi (fun _ : Fin (K+1) => uni) := by
  unfold μ uni
  rw [← Set.pi_univ_Icc, volume_pi, Measure.restrict_pi_pi]
  rfl

theorem cube_prob (K : ℕ) : IsProbabilityMeasure (μ K) := by
  have := uni_prob
  rw [cube]
  infer_instance

variable {K : ℕ} {s : Finset ℕ}

def unitPhase (x : ℝ) := e (2*Real.pi*x)

theorem unit_cont : Continuous unitPhase := by unfold unitPhase e; fun_prop

theorem unit_norm (x : ℝ) : ‖unitPhase x‖ = 1 := by
  simp [unitPhase, e, Complex.norm_exp, Complex.mul_re]

theorem unit_mean : (∫ x, unitPhase x ∂uni) = 0 := by
  let z := 2 * (Real.pi : ℂ) * Complex.I
  have hz : z ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have hu (x : ℝ) : unitPhase x = Complex.exp (z * x) := by
    unfold unitPhase e z
    push_cast
    congr 1
    ring
  simp_rw [hu]
  unfold uni
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    integral_exp_mul_complex hz]
  simp [z, Complex.exp_two_pi_mul_I]

theorem coord_mean (i : Fin (K+1)) : (∫ y, unitPhase (y i) ∂μ K) = 0 := by
  have := uni_prob
  rw [cube]
  have he := measurePreserving_eval (fun _ : Fin (K+1) => uni) i
  exact (integral_map he.measurable.aemeasurable unit_cont.aestronglyMeasurable).symm.trans
    (by rw [he.map_eq]; exact unit_mean)

theorem coord_indep (K : ℕ) :
    iIndepFun (fun (i : Fin (K+1)) (y : X K) => y i) (μ K) := by
  have := uni_prob
  rw [cube]
  exact iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)

def term (K : ℕ) (c : ℕ → ℂ) (n : ℕ) (y : X K) :=
  unitPhase (y (Fin.ofNat (K+1) n)) * c n

def series (K : ℕ) (s : Finset ℕ) (c : ℕ → ℂ) (y : X K) :=
  ∑ n ∈ s, term K c n y

theorem term_cont (K : ℕ) (c : ℕ → ℂ) (n : ℕ) : Continuous (term K c n) := by
  unfold term unitPhase e
  fun_prop

theorem series_cont (K : ℕ) (s : Finset ℕ) (c : ℕ → ℂ) :
    Continuous (series K s c) :=
  continuous_finsetSum _ fun n _ => term_cont K c n

theorem series_meas (K : ℕ) (s : Finset ℕ) (c : ℕ → ℂ) :
    Measurable (series K s c) := (series_cont K s c).measurable

theorem ci {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X K → E} (hf : Continuous f) : Integrable f (μ K) :=
  hf.continuousOn.integrableOn_compact isCompact_Icc

theorem series_sq_int (K : ℕ) (s : Finset ℕ) (c : ℕ → ℂ) :
    Integrable (fun y => ‖series K s c y‖^2) (μ K) :=
  ci ((series_cont K s c).norm.pow 2)

theorem series_L2 (K : ℕ) (s : Finset ℕ) (c : ℕ → ℂ) :
    MemLp (series K s c) 2 (μ K) :=
  (memLp_two_iff_integrable_sq_norm (series_cont K s c).aestronglyMeasurable).mpr
    (series_sq_int K s c)

theorem off_diag (c : ℕ → ℂ) {n m : ℕ} (hn : n ∈ Icc 1 K) (hm : m ∈ Icc 1 K)
    (hne : m ≠ n) :
    (∫ y, term K c n y * conj (term K c m y) ∂μ K) = 0 := by
  have hv {j : ℕ} (hj : j ∈ Icc 1 K) : (Fin.ofNat (K+1) j).val = j :=
    Nat.mod_eq_of_lt (Nat.lt_succ_of_le (mem_Icc.mp hj).2)
  have hidx : Fin.ofNat (K+1) n ≠ Fin.ofNat (K+1) m := by
    intro he
    apply hne.symm
    simpa only [hv hn, hv hm] using congrArg Fin.val he
  have hi := (coord_indep K).indepFun hidx
  have he := hi.integral_fun_comp_mul_comp
    (f := fun x => unitPhase x * c n) (g := fun x => conj (unitPhase x * c m))
    (measurable_pi_apply _).aemeasurable (measurable_pi_apply _).aemeasurable
    (unit_cont.mul continuous_const).aestronglyMeasurable
    (by exact (continuous_star.comp (unit_cont.mul continuous_const)).aestronglyMeasurable)
  unfold term
  rw [he, integral_mul_const, coord_mean, zero_mul, zero_mul]

set_option maxHeartbeats 500000 in
theorem parseval (hs : s ⊆ Icc 1 K) (c : ℕ → ℂ) :
    (∫ y, ‖series K s c y‖^2 ∂μ K) = ∑ n ∈ s, ‖c n‖^2 := by
  have := cube_prob K
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, Complex.ofReal_sum]
  simp only [Complex.ofReal_pow, ← Complex.mul_conj', series, map_sum,
    Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum]
  · refine sum_congr rfl fun n hn => ?_
    rw [integral_finsetSum, sum_eq_single_of_mem n hn]
    · simp only [Complex.mul_conj', term, norm_mul, unit_norm, one_mul]
      rw [integral_const]
      simp
    · exact fun m hm hne => off_diag c (hs hm) (hs hn) hne.symm
    · intro m _
      exact ci ((term_cont K c m).mul (continuous_star.comp (term_cont K c n)))
  · intro n _
    exact ci (continuous_finsetSum _ fun m _ =>
      (term_cont K c m).mul (continuous_star.comp (term_cont K c n)))

theorem law_meas (K : ℕ) (s : Finset ℕ) (c : ℕ → ℂ) :
    Measurable (fun y : Ω K => series K s c y.2) :=
  (series_meas K s c).comp measurable_snd

theorem law_L2 (K : ℕ) (s : Finset ℕ) (c : ℕ → ℂ) :
    MemLp (fun y : Ω K => series K s c y.2) 2 (law K) := by
  have := cube_prob K
  exact (series_L2 K s c).comp_measurePreserving measurePreserving_snd

theorem law_sq_int (K : ℕ) (s : Finset ℕ) (c : ℕ → ℂ) :
    Integrable (fun y : Ω K => ‖series K s c y.2‖^2) (law K) :=
  (memLp_two_iff_integrable_sq_norm (law_L2 K s c).aestronglyMeasurable).mp (law_L2 K s c)

theorem law_parseval (hs : s ⊆ Icc 1 K) (c : ℕ → ℂ) :
    (∫ y, ‖series K s c y.2‖^2 ∂law K) = ∑ n ∈ s, ‖c n‖^2 := by
  have := cube_prob K
  unfold law
  rw [integral_fun_snd (fun y => ‖series K s c y‖^2), probReal_univ, one_smul, parseval hs]


theorem unit_indep (K : ℕ) :
    iIndepFun (fun (i : Fin (K+1)) (y : X K) => unitPhase (y i)) (μ K) :=
  (coord_indep K).comp (γ := fun _ => ℂ) (fun _ => unitPhase) (fun _ => unit_cont.measurable)

def expo (K : ℕ) (a : ℝ) (w : ℂ) (n : ℕ) :=
  -Complex.I * ((a:ℂ) + w / (h K:ℂ)) * (Real.log n:ℂ)

def weight (K : ℕ) (a : ℝ) (w : ℂ) (n : ℕ) :=
  Complex.exp (expo K a w n) / (Real.sqrt n:ℂ)

def residual (K : ℕ) (a c ω : ℝ) (w : ℂ) (n : ℕ) :=
  weight K a w n - e (-c*Real.log n - (a-c)*ω) / (Real.sqrt n:ℂ)

theorem exp_lipschitz {x y : ℂ} (hx : x.re ≤ 7) (hy : y.re ≤ 7) :
    ‖Complex.exp x - Complex.exp y‖ ≤ Real.exp 7 * ‖x-y‖ := by
  exact (convex_halfSpace_re_le 7).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Complex.exp) (f' := Complex.exp)
    (fun z _ => (Complex.hasDerivAt_exp z).hasDerivWithinAt)
    (fun z hz => by rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr hz) hy hx

theorem log_range {n : ℕ} (hn : n ∈ Icc 1 K) :
    0 ≤ Real.log n ∧ Real.log n ≤ h K := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hl
  exact ⟨Real.log_nonneg hn1, Real.log_le_log (lt_of_lt_of_le zero_lt_one hn1)
    (by exact_mod_cast hu)⟩

theorem expo_re {n : ℕ} (hn : n ∈ Icc 1 K) (hh : 0 < h K)
    (a : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 7) : (expo K a w n).re ≤ 7 := by
  obtain ⟨hl,hu⟩ := log_range hn
  unfold expo
  rw [mul_add, add_mul, Complex.add_re,
    show (-Complex.I * (a:ℂ) * (Real.log n:ℂ)).re = 0 by simp only [Complex.mul_re, Complex.neg_re, Complex.I_re, Complex.ofReal_im, neg_zero, zero_mul, mul_zero, sub_zero], zero_add]
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, norm_div,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos hh, abs_of_nonneg hl]
  exact (mul_le_mul (div_le_div_of_nonneg_right hw hh.le) hu hl
    (by positivity)).trans (by rw [div_mul_cancel₀ _ hh.ne'])

theorem div_sq (z : ℂ) (n : ℕ) :
    ‖z / (Real.sqrt n:ℂ)‖^2 = ‖z‖^2 * (1/(n:ℝ)) := by
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    div_pow, Real.sq_sqrt (by positivity), mul_one_div]

theorem exp_sq : Real.exp 7 ^ 2 = Real.exp 14 := by
  rw [sq, ← Real.exp_add]
  norm_num

theorem weight_bound (hs : s ⊆ Icc 1 K) (hh : 0 < h K)
    (a : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 7) :
    ∑ n ∈ s, ‖weight K a w n‖^2 ≤ Real.exp 14 * ∑ n ∈ s, 1/(n:ℝ) := by
  rw [Finset.mul_sum]
  refine sum_le_sum fun n hn => ?_
  rw [weight, div_sq, Complex.norm_exp, ← exp_sq]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le
    (Real.exp_le_exp.mpr (expo_re (hs hn) hh a hw)) 2) (by positivity)

theorem high_mu (hs : s ⊆ Icc 1 K) (hh : 0 < h K)
    (a : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 7) :
    (∫ y, ‖series K s (weight K a w) y‖^2 ∂μ K) ≤
      Real.exp 14 * ∑ n ∈ s, 1/(n:ℝ) :=
  (parseval hs _).trans_le (weight_bound hs hh a hw)

theorem high_law (hs : s ⊆ Icc 1 K) (hh : 0 < h K)
    (a : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 7) :
    (∫ y, ‖series K s (weight K a w) y.2‖^2 ∂law K) ≤
      Real.exp 14 * ∑ n ∈ s, 1/(n:ℝ) :=
  (law_parseval hs _).trans_le (weight_bound hs hh a hw)

theorem residual_norm {n : ℕ} (hn : n ∈ Icc 1 K) (hh : 0 < h K)
    (a c : ℝ) {ω D : ℝ} (hl : ω ≤ Real.log n) (hu : Real.log n ≤ ω + D)
    {w : ℂ} (hw : ‖w‖ ≤ 7) :
    ‖Complex.exp (expo K a w n) - e (-c*Real.log n - (a-c)*ω)‖ ≤
      Real.exp 7 * ((|a-c| + 7/h K)*D + 7*ω/h K) := by
  unfold e
  have hre (t : ℝ) : (Complex.I * (t:ℂ)).re ≤ 7 := by
    rw [Complex.mul_re, Complex.I_re, Complex.ofReal_im]
    norm_num
  refine (exp_lipschitz (expo_re hn hh a hw) (hre _)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have he :
      expo K a w n - Complex.I * ((-c*Real.log n - (a-c)*ω:ℝ):ℂ) =
        -Complex.I * (((a-c:ℝ):ℂ) * ((Real.log n-ω:ℝ):ℂ) +
          (w / (h K:ℂ)) * (Real.log n:ℂ)) := by
    unfold expo
    push_cast
    ring
  rw [he, norm_mul, norm_neg, Complex.norm_I, one_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_div]
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hl),
    abs_of_pos hh, abs_of_nonneg (log_range hn).1]
  calc
    _ ≤ |a-c| * D + (7/h K)*(ω+D) := by
      exact add_le_add (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _))
        (mul_le_mul (div_le_div_of_nonneg_right hw hh.le) hu (log_range hn).1 (by positivity))
    _ = _ := by ring

theorem band_bound (hs : s ⊆ Icc 1 K) (hh : 0 < h K)
    (a c : ℝ) {ω D : ℝ} (hb : ∀ n ∈ s, ω ≤ Real.log n ∧ Real.log n ≤ ω + D)
    {w : ℂ} (hw : ‖w‖ ≤ 7) :
    ∑ n ∈ s, ‖residual K a c ω w n‖^2 ≤
      Real.exp 14 * ((|a-c| + 7/h K)*D + 7*ω/h K)^2 * ∑ n ∈ s, 1/(n:ℝ) := by
  rw [Finset.mul_sum]
  refine sum_le_sum fun n hn => ?_
  rw [residual, weight, ← sub_div, div_sq, ← exp_sq, ← mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
    (residual_norm (hs hn) hh a c (hb n hn).1 (hb n hn).2 hw) 2) (by positivity)

theorem band_mu (hs : s ⊆ Icc 1 K) (hh : 0 < h K)
    (a c : ℝ) {ω D : ℝ} (hb : ∀ n ∈ s, ω ≤ Real.log n ∧ Real.log n ≤ ω + D)
    {w : ℂ} (hw : ‖w‖ ≤ 7) :
    (∫ y, ‖series K s (residual K a c ω w) y‖^2 ∂μ K) ≤
      Real.exp 14 * ((|a-c| + 7/h K)*D + 7*ω/h K)^2 * ∑ n ∈ s, 1/(n:ℝ) :=
  (parseval hs _).trans_le (band_bound hs hh a c hb hw)

theorem band_law (hs : s ⊆ Icc 1 K) (hh : 0 < h K)
    (a c : ℝ) {ω D : ℝ} (hb : ∀ n ∈ s, ω ≤ Real.log n ∧ Real.log n ≤ ω + D)
    {w : ℂ} (hw : ‖w‖ ≤ 7) :
    (∫ y, ‖series K s (residual K a c ω w) y.2‖^2 ∂law K) ≤
      Real.exp 14 * ((|a-c| + 7/h K)*D + 7*ω/h K)^2 * ∑ n ∈ s, 1/(n:ℝ) :=
  (law_parseval hs _).trans_le (band_bound hs hh a c hb hw)

theorem phase_mul (x l a c ω : ℝ) :
    e x * e (-c*l - (a-c)*ω) = e (-(a-c)*ω) * e (x-c*l) := by
  unfold e
  rw [← Complex.exp_add, ← Complex.exp_add]
  push_cast
  congr 1
  ring

set_option maxHeartbeats 500000 in
theorem residual_eq (K : ℕ) (s : Finset ℕ) (a c ω : ℝ) (w : ℂ) (y : X K) :
    series K s (residual K a c ω w) y =
      series K s (weight K a w) y - e (-(a-c)*ω) * block K s c y := by
  unfold series term residual block unitPhase
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine sum_congr rfl fun n _ => ?_
  rw [mul_sub, ← mul_div_assoc, ← mul_div_assoc, phase_mul]

theorem low_eq (K : ℕ) (s : Finset ℕ) (a c : ℝ) (w : ℂ) (y : X K) :
    series K s (residual K a c 0 w) y = series K s (weight K a w) y - block K s c y := by
  simp [residual_eq, e]

theorem low_mu (hs : s ⊆ Icc 1 K) (hh : 0 < h K)
    (a c : ℝ) {D : ℝ} (hb : ∀ n ∈ s, Real.log n ≤ D)
    {w : ℂ} (hw : ‖w‖ ≤ 7) :
    (∫ y, ‖series K s (weight K a w) y - block K s c y‖^2 ∂μ K) ≤
      Real.exp 14 * (|a-c| + 7/h K)^2 * D^2 * ∑ n ∈ s, 1/(n:ℝ) := by
  have hb' : ∀ n ∈ s, 0 ≤ Real.log n ∧ Real.log n ≤ 0 + D :=
    fun n hn => ⟨(log_range (hs hn)).1, by simpa only [zero_add] using hb n hn⟩
  simpa only [low_eq, mul_zero, zero_div, add_zero, mul_pow, mul_assoc] using
    band_mu hs hh a c hb' hw

theorem low_law (hs : s ⊆ Icc 1 K) (hh : 0 < h K)
    (a c : ℝ) {D : ℝ} (hb : ∀ n ∈ s, Real.log n ≤ D)
    {w : ℂ} (hw : ‖w‖ ≤ 7) :
    (∫ y, ‖series K s (weight K a w) y.2 - block K s c y.2‖^2 ∂law K) ≤
      Real.exp 14 * (|a-c| + 7/h K)^2 * D^2 * ∑ n ∈ s, 1/(n:ℝ) := by
  have hb' : ∀ n ∈ s, 0 ≤ Real.log n ∧ Real.log n ≤ 0 + D :=
    fun n hn => ⟨(log_range (hs hn)).1, by simpa only [zero_add] using hb n hn⟩
  simpa only [low_eq, mul_zero, zero_div, add_zero, mul_pow, mul_assoc] using
    band_law hs hh a c hb' hw

theorem low_block_law (hh : 0 < h K) (ε a c : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 7) :
    (∫ y, ‖series K (low K ε) (weight K a w) y.2 - block K (low K ε) c y.2‖^2 ∂law K) ≤
      Real.exp 14 * (|a-c| + 7/h K)^2 * (B K ε)^2 * ∑ n ∈ low K ε, 1/(n:ℝ) :=
  low_law (filter_subset _ _) hh a c (fun _ hn => (mem_filter.mp hn).2) hw

theorem side_mu (hh : 0 < h K) (ε a c : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 7) :
    (∫ y, ‖series K (side K ε) (weight K a w) y -
      e (-(a-c)*freq K ε) * block K (side K ε) c y‖^2 ∂μ K) ≤
      Real.exp 14 * ((|a-c| + 7/h K)*(B K ε/10000) + 7*freq K ε/h K)^2 *
        ∑ n ∈ side K ε, 1/(n:ℝ) := by
  simp_rw [← residual_eq]
  exact band_mu (filter_subset _ _) hh a c (fun n hn =>
    ⟨(mem_filter.mp hn).2.1.le, (mem_filter.mp hn).2.2⟩) hw

theorem side_law (hh : 0 < h K) (ε a c : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 7) :
    (∫ y, ‖series K (side K ε) (weight K a w) y.2 -
      e (-(a-c)*freq K ε) * block K (side K ε) c y.2‖^2 ∂law K) ≤
      Real.exp 14 * ((|a-c| + 7/h K)*(B K ε/10000) + 7*freq K ε/h K)^2 *
        ∑ n ∈ side K ε, 1/(n:ℝ) := by
  simp_rw [← residual_eq]
  exact band_law (filter_subset _ _) hh a c (fun n hn =>
    ⟨(mem_filter.mp hn).2.1.le, (mem_filter.mp hn).2.2⟩) hw

theorem phase_grid (hh : 0 < h K) (ε c : ℝ) (r : ℤ) :
    e (-(a K c r - c)*freq K ε) = (zed (P K) (M K ε) r)⁻¹ := by
  have he : -(a K c r - c)*freq K ε = -(4*(M K ε:ℝ)*(2*Real.pi*r/P K)) := by
    unfold a freq delta
    rw [add_sub_cancel_left]
    field_simp
  rw [he, zed, e, e, Complex.ofReal_neg, mul_neg, Complex.exp_neg]

theorem side_grid_law (hh : 0 < h K) (ε c : ℝ) (r : ℤ) {w : ℂ} (hw : ‖w‖ ≤ 7) :
    (∫ y, ‖series K (side K ε) (weight K (a K c r) w) y.2 -
      block K (side K ε) c y.2 / zed (P K) (M K ε) r‖^2 ∂law K) ≤
      Real.exp 14 * ((|a K c r-c| + 7/h K)*(B K ε/10000) + 7*freq K ε/h K)^2 *
        ∑ n ∈ side K ε, 1/(n:ℝ) := by
  have hb := side_law hh ε (a K c r) c hw
  rw [phase_grid hh] at hb
  simpa only [div_eq_mul_inv, mul_comm] using hb
end V17.Phase
end
end Sourceparse

section Sourcenoise
noncomputable section
open MeasureTheory Finset
open scoped Classical
namespace V17

/-- A coefficient depending on the second cube is fixed during the first integration. -/
theorem mult_law_parseval (K : ℕ) (s : Finset ℕ) (d : ℕ → X K → ℂ)
    (hs : s ⊆ Icc 1 K) (hd : ∀ n ∈ s, Continuous (d n)) :
    Integrable (fun y : Ω K => ‖∑ n ∈ s, mult K y.1 n * d n y.2‖ ^ 2) (law K) ∧
    Integrable (fun z => ∑ n ∈ s, ‖d n z‖ ^ 2) (μ K) ∧
    (∫ y, ‖∑ n ∈ s, mult K y.1 n * d n y.2‖ ^ 2 ∂law K) =
      ∫ z, ∑ n ∈ s, ‖d n z‖ ^ 2 ∂μ K := by
  let f := fun y : Ω K => ‖∑ n ∈ s, mult K y.1 n * d n y.2‖ ^ 2
  have hf : Continuous f := by
    apply Continuous.pow
    apply Continuous.norm
    exact continuous_finsetSum _ fun n hn =>
      ((continuous_mult K n).comp continuous_fst).mul ((hd n hn).comp continuous_snd)
  have hi : Integrable f ((μ K).prod (μ K)) := by
    unfold μ
    rw [Measure.prod_restrict]
    exact hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hp : (fun z => ∫ x, f (x,z) ∂μ K) = fun z => ∑ n ∈ s, ‖d n z‖ ^ 2 := by
    funext z
    simpa only [f, mul_comm (mult K _ _)] using
      mult_parseval_of_subset K s (fun n => d n z) hs
  refine ⟨hi, ?_, ?_⟩
  · exact hp ▸ hi.integral_prod_right
  · exact (integral_prod_symm f hi).trans (congrArg (fun g => ∫ z, g z ∂μ K) hp)

/-- Deterministic harmonic majorant, also valid for the empty range. -/
theorem mult_coeff_sq_le (K : ℕ) (s : Finset ℕ) (c : ℕ → ℂ) (C : ℝ)
    (hs : s ⊆ Icc 1 K) (hc : ∀ n ∈ s, ‖c n‖ ≤ C / Real.sqrt n) :
    ∑ n ∈ s, ‖c n‖ ^ 2 ≤ C ^ 2 * (1 + h K) := by
  have hsum : ∑ n ∈ Icc 1 K, (n : ℝ)⁻¹ ≤ 1 + h K := by
    cases K with
    | zero => simp [h]
    | succ k =>
      simpa [h] using Am17.harmonicUpper (a := 1) (b := k+1) (by decide) (Nat.succ_pos k)
  calc
    _ ≤ ∑ n ∈ s, (C / Real.sqrt n) ^ 2 :=
      sum_le_sum fun n hn => pow_le_pow_left₀ (norm_nonneg _) (hc n hn) _
    _ = C ^ 2 * ∑ n ∈ s, (n : ℝ)⁻¹ := by
      rw [mul_sum]
      exact sum_congr rfl fun n _ => by rw [div_pow, Real.sq_sqrt (by positivity), div_eq_mul_inv]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans hsum)
      (sq_nonneg C)

/-- The pure multiplicative sum has exactly the diagonal second moment under law. -/
theorem pure_mult_law_parseval (K : ℕ) (s : Finset ℕ) (c : ℕ → ℂ)
    (hs : s ⊆ Icc 1 K) :
    Integrable (fun y : Ω K => ‖∑ n ∈ s, mult K y.1 n * c n‖ ^ 2) (law K) ∧
    (∫ y, ‖∑ n ∈ s, mult K y.1 n * c n‖ ^ 2 ∂law K) = ∑ n ∈ s, ‖c n‖ ^ 2 := by
  obtain ⟨hi, _, he⟩ := mult_law_parseval K s (fun n _ => c n) hs (fun _ _ => continuous_const)
  exact ⟨hi, by simpa using he⟩

theorem pure_mult_law_moment (K : ℕ) (s : Finset ℕ) (c : ℕ → ℂ)
    (hs : s ⊆ Icc 1 K) (hc : ∀ n ∈ s, ‖c n‖ ≤ Real.exp 7 / Real.sqrt n) :
    Integrable (fun y : Ω K => ‖∑ n ∈ s, mult K y.1 n * c n‖ ^ 2) (law K) ∧
    (∫ y, ‖∑ n ∈ s, mult K y.1 n * c n‖ ^ 2 ∂law K) ≤
      (Real.exp 7)^2 * (1 + h K) := by
  obtain ⟨hi, he⟩ := pure_mult_law_parseval K s c hs
  exact ⟨hi, he.trans_le (mult_coeff_sq_le K s c _ hs hc)⟩

theorem mult_noise_factor_le (K : ℕ) (v : ℝ) (hv : v ∈ Set.Icc (0:ℝ) 1) :
    ‖e (2 * Real.pi * v / (h K)^2) - 1‖ ≤ 2 * Real.pi / (h K)^2 := by
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  have hv0 := hv.1
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_right
    (mul_le_of_le_one_right (by positivity) hv.2) (sq_nonneg _)

/-- The error in replacing the perturbed sum by the pure sum. -/
theorem noise_mult_law_moment (K : ℕ) (s : Finset ℕ) (c : ℕ → ℂ)
    (hs : s ⊆ Icc 1 K) (hc : ∀ n ∈ s, ‖c n‖ ≤ Real.exp 7 / Real.sqrt n) :
    Integrable (fun y : Ω K => ‖∑ n ∈ s, mult K y.1 n *
      (e (2 * Real.pi * y.2 (Fin.ofNat (K+1) n) / (h K)^2) - 1) * c n‖ ^ 2) (law K) ∧
    (∫ y, ‖∑ n ∈ s, mult K y.1 n *
      (e (2 * Real.pi * y.2 (Fin.ofNat (K+1) n) / (h K)^2) - 1) * c n‖ ^ 2 ∂law K) ≤
      (2 * Real.pi * Real.exp 7)^2 * (1 + h K) / (h K)^4 := by
  let d := fun (n : ℕ) (z : X K) =>
    (e (2 * Real.pi * z (Fin.ofNat (K+1) n) / (h K)^2) - 1) * c n
  have hd (n) (_ : n ∈ s) : Continuous (d n) := by
    unfold d e
    fun_prop
  obtain ⟨hi, hj, he⟩ := mult_law_parseval K s d hs hd
  let C := 2 * Real.pi * Real.exp 7 / (h K)^2
  have hb : (∫ z, ∑ n ∈ s, ‖d n z‖ ^ 2 ∂μ K) ≤ C^2 * (1 + h K) := by
    refine le_trans (integral_mono_ae hj (integrable_const (C^2 * (1 + h K))) ?_) (by simp)
    have hz : ∀ᵐ z ∂μ K, z ∈ Set.Icc (0 : X K) (fun _ => 1) :=
      ae_restrict_mem measurableSet_Icc
    filter_upwards [hz] with z hz
    refine mult_coeff_sq_le K s (fun n => d n z) C hs ?_
    intro n hn
    let i := Fin.ofNat (K+1) n
    dsimp only [d]
    rw [norm_mul]
    refine (mul_le_mul (mult_noise_factor_le K (z i) ⟨hz.1 i, hz.2 i⟩)
      (hc n hn) (norm_nonneg _) (by positivity)).trans ?_
    exact le_of_eq (by unfold C; ring)
  have hC : C^2 * (1 + h K) = (2 * Real.pi * Real.exp 7)^2 * (1 + h K) / (h K)^4 := by
    unfold C
    rw [div_pow, ← pow_mul]
    ring
  constructor
  · simpa only [d, mul_assoc] using hi
  · simpa only [d, mul_assoc] using (he.trans_le hb).trans_eq hC

/-- Uniform coefficient bound on the radius-seven disk, at every real center. -/
theorem mult_disk_coeff_le (K : ℕ) (a : ℝ) (w : ℂ) (hw : ‖w‖ ≤ 7)
    (n : ℕ) (hn : n ∈ Icc 1 K) :
    ‖Complex.exp (-Complex.I * ((a:ℂ) + w / (h K:ℂ)) * (Real.log n:ℂ)) /
      (Real.sqrt n:ℂ)‖ ≤ Real.exp 7 / Real.sqrt n := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hn).1
  have hnK : (n:ℝ) ≤ K := by exact_mod_cast (mem_Icc.mp hn).2
  have hl : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hle : Real.log n ≤ h K := Real.log_le_log (by linarith) hnK
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    Complex.norm_exp]
  refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.sqrt_nonneg _)
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.neg_re, Complex.I_re, Complex.I_im, Complex.add_im,
    Complex.div_ofReal_im, zero_mul, zero_add, mul_zero, sub_zero, neg_mul,
    one_mul, zero_sub, neg_neg]
  rcases (hl.trans hle).eq_or_lt with hz | hp
  · simp [← hz]
  rw [div_mul_eq_mul_div, div_le_iff₀ hp]
  exact (mul_le_mul_of_nonneg_right ((Complex.im_le_norm w).trans hw) hl).trans
    (mul_le_mul_of_nonneg_left hle (by norm_num))

/-- Remove the fractional part in the middle block and separate the perturbation. -/
theorem mult_noise_draw_eq (K : ℕ) (ε : ℝ) (y : Ω K) (n : ℕ) (hn : n ∈ mid K ε) :
    e (2 * Real.pi * draw K ε y (Fin.ofNat (K+1) n)) =
      mult K y.1 n * e (2 * Real.pi * y.2 (Fin.ofNat (K+1) n) / (h K)^2) := by
  have hnK : n ≤ K := (mem_Icc.mp (mem_sdiff.mp (mem_filter.mp hn).1).1).2
  have hi : (Fin.ofNat (K+1) n).val = n := Nat.mod_eq_of_lt (Nat.lt_succ_of_le hnK)
  have hfract (v : ℝ) : e (2 * Real.pi * Int.fract v) = e (2 * Real.pi * v) := by
    unfold e Int.fract
    rw [mul_sub, Complex.ofReal_sub, mul_sub, Complex.exp_sub]
    have hcast : Complex.I * ((2 * Real.pi * (⌊v⌋:ℝ) : ℝ) : ℂ) =
        (⌊v⌋:ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [hcast, Complex.exp_int_mul_two_pi_mul_I, div_one]
  unfold draw
  rw [hi, ite_eq_left hn, hfract, mul_add, ← mul_div_assoc]
  unfold mult e
  rw [Complex.ofReal_add, mul_add, Complex.exp_add]

/-- Exact difference between the drawn middle block and the pure multiplicative sum. -/
theorem mult_noise_draw_sub (K : ℕ) (ε : ℝ) (y : Ω K) (c : ℕ → ℂ) :
    (∑ n ∈ mid K ε, e (2 * Real.pi * draw K ε y (Fin.ofNat (K+1) n)) * c n) -
      (∑ n ∈ mid K ε, mult K y.1 n * c n) =
    ∑ n ∈ mid K ε, mult K y.1 n *
      (e (2 * Real.pi * y.2 (Fin.ofNat (K+1) n) / (h K)^2) - 1) * c n := by
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun n hn => ?_
  rw [mult_noise_draw_eq K ε y n hn, mul_sub, mul_one, sub_mul]

end V17
end
end Sourcenoise

section Sourcecutfour
noncomputable section
open MeasureTheory Filter
open scoped Classical
namespace V17

private lemma mid_four_rate {x : ℝ} (hx : 5 ≤ x) :
    4 * (x ^ 10)⁻¹ ≤ (x ^ 8)⁻¹ / 5 := by
  have hx0 : 0 < x := by linarith
  rw [← div_eq_mul_inv, inv_eq_one_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    4 * (x ^ 8 * 5) = x ^ 8 * 20 := by ring
    _ ≤ x ^ 8 * x ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    _ = 1 * x ^ 10 := by ring

theorem mid_pureSum_eventually {ε : ℝ} (he : 0 < ε) (he' : ε < 1/2) :
    ∀ᶠ K : ℕ in atTop, MidGoal K (ε/100) → ∀ b : ℝ,
      ∃ E : Set (Ω K), MeasurableSet E ∧ (law K).real E ≤ noiseRate K / 5 ∧
        ∀ y ∉ E, ∀ w : ℂ, ‖w‖ ≤ 6 →
          ‖pureSum K (mid K ε) y.1 ((b:ℂ) + w / (h K:ℂ))‖ ≤ 4 * R K ε := by
  have hlog : Tendsto (fun K => Real.log (h K)) atTop atTop :=
    Real.tendsto_log_atTop.comp h_tendsto
  filter_upwards [band_parameters_eventually he he',
    band_mid_sum_eventually (E := ℂ) he he', hlog.eventually (eventually_ge_atTop 5)]
    with K hparam hsum hlarge
  intro hmid b
  obtain ⟨_, _, hB, hf, ht⟩ := hparam
  have h₁ : 1 ≤ B K ε := by linarith
  have h₂ := h₁.trans hf.le
  have h₃ : 1 ≤ freq K ε + B K ε / 10000 := by linarith
  have h₄ := h₃.trans ht.le
  have u₄ : h K - 2 * Real.log (h K) ≤ h K := by linarith
  have u₃ := ht.le.trans u₄
  have u₂ : freq K ε ≤ h K := by linarith
  have u₁ := hf.le.trans u₂
  obtain ⟨E₁, m₁, p₁, g₁⟩ := hmid _ h₁ u₁ b
  obtain ⟨E₂, m₂, p₂, g₂⟩ := hmid _ h₂ u₂ b
  obtain ⟨E₃, m₃, p₃, g₃⟩ := hmid _ h₃ u₃ b
  obtain ⟨E₄, m₄, p₄, g₄⟩ := hmid _ h₄ u₄ b
  refine ⟨Prod.fst ⁻¹' ((E₁ ∪ E₂) ∪ (E₃ ∪ E₄)),
    ((m₁.union m₂).union (m₃.union m₄)).preimage measurable_fst, ?_, ?_⟩
  · rw [law, ← Set.prod_univ, measureReal_prod_prod, probReal_univ, mul_one]
    refine le_trans ?_ (mid_four_rate hlarge)
    refine (measureReal_union_le _ _).trans
      ((add_le_add (measureReal_union_le _ _) (measureReal_union_le _ _)).trans ?_)
    linarith only [p₁, p₂, p₃, p₄]
  · intro y hy w hw
    simp only [Set.mem_preimage, Set.mem_union, not_or] at hy
    let z := (b:ℂ) + w / (h K:ℂ)
    let S := fun H => pureSum K (headSet K H) y.1 z
    have hsplit : pureSum K (mid K ε) y.1 z =
        (S (freq K ε) - S (B K ε)) +
        (S (h K - 2 * Real.log (h K)) - S (freq K ε + B K ε / 10000)) :=
      hsum (fun n => mult K y.1 n * Complex.exp (-Complex.I*z*(Real.log n:ℂ)) /
        (Real.sqrt n:ℂ))
    change ‖pureSum K (mid K ε) y.1 z‖ ≤ _
    rw [hsplit]
    refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) (norm_sub_le _ _)).trans ?_)
    exact (add_le_add
      (add_le_add (g₂ y.1 hy.1.2 w hw) (g₁ y.1 hy.1.1 w hw))
      (add_le_add (g₄ y.1 hy.2.2 w hw) (g₃ y.1 hy.2.1 w hw))).trans
      (by unfold R; ring_nf; exact le_rfl)

end V17
end
end Sourcecutfour
