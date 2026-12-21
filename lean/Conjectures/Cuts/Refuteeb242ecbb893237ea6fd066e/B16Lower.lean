import Conjectures.Cuts.Refuteeb242ecbb893237ea6fd066e.B16Defs
import Conjectures.Cuts.Refuteeb242ecbb893237ea6fd066e.A17Final

noncomputable section
open MeasureTheory Finset Filter V17
open scoped Classical
namespace V16

def around (K j : ℕ) (c : ℝ) := |c - center K j| ≤ tol / 2

lemma close01 {K j : ℕ} {c : ℝ} (hc : around K j c) : |center K j - c| ≤ 1/10 := by
  rw [abs_sub_comm]
  exact hc.trans (by norm_num [tol])

lemma limitLam {K : ℕ} (hk : 0 < K) : lam K ≤ 11/2 := by
  rw [geo_lam_eq hk]
  have hp : Real.sqrt (2 * Real.pi) ≤ 11 / 4 := by
    apply (Real.sqrt_le_iff).mpr
    constructor
    · norm_num
    · linarith [Real.pi_lt_d2]
  linarith

lemma shifted_zone {K j : ℕ} {c : ℝ} {r : ℤ} (hk : 1000 ≤ K) (hj : inner K j)
    (hc : around K j c) (hr : r ∈ grid (P K)) : inZone K (a K c r) := by
  have h1 := abs_le.mp (close01 hc)
  have h2 := abs_le.mp (geo_grid_shift (c := c) hk hr)
  have h3 := geo_center_bounds hk hj
  have h4 : (1000:ℝ) ≤ K := by exact_mod_cast hk
  constructor <;> linarith
def BNearGoal (G : ℂ → ℂ) (K : ℕ) (ε : ℝ) (j : ℝ) (r : ℤ) : Prop :=
  ∃ E : Set (Ω K), MeasurableSet E ∧ (law K).real E ≤ noiseRate K ∧
  ∀ y ∈ bandEvent K ε j, y ∉ E →
    near G K (draw K ε y) (a K j r) (bandValue K ε j r y) tol
def BSumGoal (K : ℕ) (ε : ℝ) (j : ℝ) (r : ℤ) : Prop :=
  ∃ E : Set (Ω K), MeasurableSet E ∧ (law K).real E ≤ noiseRate K ∧
    ∀ y ∉ E, ∀ w : ℂ, ‖w‖ ≤ 6 →
      ‖positiveSum K (Icc 1 K) (draw K ε y) ((a K j r:ℂ) + w / (h K:ℂ)) -
        bandValue K ε j r y‖ ≤ 10 * R K ε
def BLowGoal (K : ℕ) (ε : ℝ) (j : ℝ) (r : ℤ) : Prop :=
  ∃ E : Set (Ω K), MeasurableSet E ∧ (law K).real E ≤ 2 * noiseRate K / 5 ∧
    ∀ y ∉ E, ∀ w : ℂ, ‖w‖ ≤ 6 →
      let z := (a K j r:ℂ) + w / (h K:ℂ)
      ‖positiveSum K (low K ε) y.2 z + positiveSum K (side K ε) y.2 z -
        bandValue K ε j r y‖ ≤ 2 * R K ε
theorem BlowGoal_eventually {ε : ℝ} (he : 0 < ε) (he' : ε < 1/2) :
    ∀ᶠ K in atTop, ∀ j r, central K ε r → BLowGoal K ε j r := by
  filter_upwards [eventually_params he he', band_harmonics_eventually he he',
    band_budget_eventually he he',
    noise_budget_eventually he (show 0 < 2 * Real.exp 14 by positivity)]
    with K p hmass hb hrate
  intro j r hr
  have hh : 0 < h K := by linarith only [p.h_ge]
  have hR : 0 < R K ε := by linarith only [p.R_ge]
  have hB : 0 ≤ B K ε := by unfold B; positivity
  have hf : 0 ≤ freq K ε := by
    have hd : 0 ≤ delta K := by linarith only [p.delta_lo]
    unfold freq
    positivity
  have hd := CutLow.central_dist p j hr
  have hbudget := hb _ (abs_nonneg _) hd
  obtain ⟨_, hlow, hside⟩ := hmass
  have hlo : ∀ n ∈ low K ε, 0 ≤ Real.log n ∧ Real.log n ≤ 0 + B K ε := by
    intro n hn
    obtain ⟨hn',hn''⟩ := mem_filter.mp hn
    exact ⟨(Phase.log_range hn').1, by simpa only [zero_add] using hn''⟩
  have hsi : ∀ n ∈ side K ε,
      freq K ε ≤ Real.log n ∧ Real.log n ≤ freq K ε + B K ε := by
    intro n hn
    obtain ⟨_,h1,h2⟩ := mem_filter.mp hn
    exact ⟨h1.le, by linarith only [hB,h2]⟩
  obtain ⟨E, hEm, hE, hEg⟩ := CutLow.band_bad (s := low K ε) hh hR hB le_rfl hf
    (filter_subset _ _) hlo (by linarith only [hB,hlow.2]) hbudget hrate
  obtain ⟨F, hFm, hF, hFg⟩ := CutLow.band_bad (s := side K ε) hh hR hB hf le_rfl
    (filter_subset _ _) hsi (by linarith only [hB,hside.2]) hbudget hrate
  refine ⟨E ∪ F, hEm.union hFm, ?_, ?_⟩
  · linarith only [hE, hF, measureReal_union_le (μ := law K) E F]
  intro y hy w hw
  have hl := hEg y (fun h => hy (Or.inl h)) w hw
  have hs := hFg y (fun h => hy (Or.inr h)) w hw
  rw [Phase.low_eq, CutLow.weight_eq] at hl
  rw [Phase.residual_eq, CutLow.weight_eq, Phase.phase_grid hh, mul_comm (_ : ℂ)⁻¹,
    ← div_eq_mul_inv] at hs
  dsimp only [bandValue]
  rw [add_sub_add_comm, two_mul]
  exact (norm_add_le _ _).trans (add_le_add hl hs)

lemma BsumGoal_eventually {ε : ℝ} (he : 0 < ε) (he' : ε < 1/2) :
    ∀ᶠ K in atTop, ∀ j r,
      BLowGoal K ε j r → HighGoal K ε (a K j r) → NoiseGoal K ε (a K j r) →
      FourGoal K ε (a K j r) → BSumGoal K ε j r := by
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

lemma BnearGoal_eventually {G : ℂ → ℂ} (hG : LG G) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ K in atTop, ∀ j r, inZone K (a K j r) →
      BSumGoal K ε j r → BNearGoal G K ε j r := by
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

theorem Bexists_good_window {G : ℂ → ℂ} {K : ℕ} {j : ℝ} {ε : ℝ}
    (p : ParamBounds K ε)
    (hc : ∀ r ∈ grid (P K), CountGoal G K ε (a K j r))
    (hn : ∀ r ∈ grid (P K), central K ε r → BNearGoal G K ε j r)
    (hp : 1/1000 ≤ (law K).real (bandEvent K ε j))
    (hb : cellScale K * (10 / R K ε + Real.sqrt (noiseRate K) + loss K ε * P K) ≤
      1/100000 * (1/1000) / 2) :
    ∃ good : Set (Ω K), MeasurableSet good ∧ good ⊆ bandEvent K ε j ∧
      1/2000 ≤ (law K).real good ∧
      ∀ y ∈ good, ∃ (J : ℤ → ℝ) (S : Finset ℤ),
        (∀ r ∈ grid (P K), 1 ≤ J r) ∧
        (∀ r ∈ grid (P K), ∀ s : Finset ℂ, covers G K (draw K ε y) s →
          countZ G K (draw K ε y) s (a K j r) ≤ J r) ∧
        (∀ r ∈ grid (P K), r ∉ S → central K ε r ∧
          near G K (draw K ε y) (a K j r) (bandValue K ε j r y) tol) ∧
        (∑ r ∈ (grid (P K)).filter (· ∈ S), wt (P K) (M K ε) r * J r) +
          loss K ε * (∑ r ∈ grid (P K), J r) ≤ 1/100000 := by
  unfold CountGoal at hc
  choose! J hm h1 hi h2 hcount using hc
  unfold BNearGoal at hn
  choose! E hEm hEprob hnear using hn
  let g := grid (P K)
  let tail := fun r : ℤ => R K ε * P K / M K ε < |(r : ℝ)|
  have hcentral (r : ℤ) (hr : r ∈ g) (ht : r ∉ g.filter tail) : central K ε r :=
    le_of_not_gt fun h => ht (mem_filter.mpr ⟨hr, h⟩)
  have htail : ∑ r ∈ g.filter tail, wt (P K) (M K ε) r ≤ 10 / R K ε :=
    wt_tail p.M_pos p.grid_lt (by linarith [p.R_ge])
  have hband : MeasurableSet (bandEvent K ε j) :=
    measurable_snd (twoBand_meas K ε j)
  have hl : 0 ≤ loss K ε := by
    have hh : 0 ≤ h K := by linarith [p.h_ge]
    unfold loss
    positivity
  have hQ : ∀ᵐ y ∂law K, ∀ r ∈ g, ∀ s : Finset ℂ, covers G K (draw K ε y) s →
      countZ G K (draw K ε y) s (a K j r) ≤ J r y := by
    rw [eventually_all_finset]
    exact hcount
  obtain ⟨good, hgm, hsub, hmass, hg⟩ :=
    aggError_good (J := J) (E := E) (κ := 1/100000)
      (fun r _ => wt_nonneg (P K) (M K ε) r) (sum_wt p.M_pos p.grid_lt)
      (filter_subset tail g) htail
      (fun r hr ht => hEm r hr (hcentral r hr ht))
      (fun r hr ht => hEprob r hr (hcentral r hr ht))
      hm h1 hi h2 (sq_nonneg (Real.log (h K))) hl hband hp (by norm_num)
      (by simpa only [g, grid_card] using hb) hQ
  refine ⟨good, hgm, hsub, le_trans (by norm_num) hmass, ?_⟩
  intro y hy
  obtain ⟨herr, hJ⟩ := hg y hy
  let S := g.filter (fun r => tail r ∨ y ∈ E r)
  refine ⟨fun r => J r y, S, fun r hr => h1 r hr y, hJ, ?_, ?_⟩
  · intro r hr hrS
    have hrt : ¬ (tail r ∨ y ∈ E r) := fun h => hrS (mem_filter.mpr ⟨hr, h⟩)
    have hrc : central K ε r := le_of_not_gt (not_or.mp hrt).1
    exact ⟨hrc, hnear r hr hrc y (hsub hy) (not_or.mp hrt).2⟩
  · have hS : g.filter (· ∈ S) = S :=
      (filter_mem_eq_inter).trans (inter_eq_right.mpr (filter_subset _ _))
    rw [aggError_filter_eq] at herr
    rw [show (grid (P K)).filter (· ∈ S) = S from hS]
    exact herr

def BWaveGoal (G : ℂ → ℂ) (K : ℕ) (ε : ℝ) (j : ℕ) (c : ℝ) (r : ℤ) : Prop :=
  ∀ y ∈ bandEvent K ε c, ∀ s : Finset ℂ, covers G K (draw K ε y) s →
  near G K (draw K ε y) (a K c r) (bandValue K ε c r y) tol →
  ‖wave G K j (draw K ε y) s (a K c r) -
    ideal G K (center K j) (bandValue K ε c r y)‖ ≤ 1/100000
private lemma avwj_theta {G : ℂ → ℂ} (hG : LG G) {K : ℕ} (hk : 1000 ≤ K)
    {b c : ℝ} (hb : inZone K b) (hc : inZone K c) (hbc : |b-c| ≤ tol) :
    |(theta G b).re - (theta G c).re - h K * (b-c)| ≤ tol := by
  have hk' : (1000 : ℝ) ≤ K := by exact_mod_cast hk
  have hlin := theta_real_linear G hG K (by linarith) b c hb.1 hb.2 hc.1 hc.2
  have hre := (Complex.abs_re_le_norm _).trans hlin
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at hre
  have hfac : 10 / (K : ℝ) ≤ 1 := by
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < K)]
    linarith
  exact hre.trans ((mul_le_of_le_one_left (abs_nonneg _) hfac).trans hbc)

private lemma avwj_band {K : ℕ} {ε c : ℝ} (p : ParamBounds K ε)
    {y : Ω K} (hy : y ∈ bandEvent K ε c) (r : ℤ) : bandValue K ε c r y ≠ 0 := by
  have hr : 0 < R K ε := lt_of_lt_of_le (by norm_num) p.R_ge
  have hb : 0 < Real.sqrt (B K ε) / 4 := by unfold B; positivity
  exact norm_pos_iff.mp (hb.trans_le (amp_norm_add_div_zed hy r))


lemma shifted_wave {G : ℂ → ℂ} (hG : LG G) {ε : ℝ} (he : 0 < ε) (he' : ε < 1/2) :
    ∀ᶠ K in atTop, ∀ j, inner K j → ∀ c, around K j c → ∀ r ∈ grid (P K),
        central K ε r → BWaveGoal G K ε j c r := by
  have hd : 0 < tol := by norm_num [tol]
  have hs : tol ≤ 1/100 := by norm_num [tol]
  filter_upwards [eventually_params he he', eventually_geo_central he
      (show 0 < tol/2 by positivity), near_cell_estimate_eventually hG] with K p hgeo hcell
  intro j hj c hc r hr hcentral y hy s hcover hnear
  have hb := shifted_zone p.geo_K_ge hj hc hr
  have hcen : inZone K (center K j) := (p.geo_grid hj hr).1
  obtain ⟨hbc, hscale, _⟩ := hgeo j hj r hcentral
  have hdif : |a K c r - center K j| ≤ tol := by
    rw [show a K c r - center K j = (a K (center K j) r - center K j) + (c - center K j)
      by unfold a; ring]
    exact (abs_add_le _ _).trans ((add_le_add hbc hc).trans (by linarith))
  obtain ⟨hlo,hhi⟩ := geo_inside_of_close p.geo_K_ge hj (hdif.trans (by linarith))
  have ht := avwj_theta hG p.geo_K_ge hb hcen hdif
  have hv := avwj_band p hy r
  obtain ⟨_,hwt,hz⟩ := hcell hlo hhi hb.2 hd hs hcover hv hnear
  have hh : 0 < h K := lt_of_lt_of_le (by norm_num) p.h_ge
  exact (wave_ideal_of_cell (j := j) hh hd hs hv rfl hdif (by linarith) p.geo_lam.1 ht hz hwt).trans
    (by norm_num [tol])

variable {c : ℝ}
lemma hat_sum_shifted {K j : ℕ} (hc : around K j c) (hh : 10 ≤ h K) (hlo : 4 ≤ lam K) (hhi : lam K ≤ 11/2)
    (G : ℂ → ℂ) (x : X K) (l : ℝ) (z : ℂ) :
    atom G K j x l z = ∑ r ∈ grid (P K),
      (hw K (a K c r) z : ℂ) * atom G K j x l z := by
  by_cases hz : |z.re - c| ≤ 6
  · rw [← sum_mul,← Complex.ofReal_sum]
    unfold hw
    rw [hat_partition K c z.re hh hz,Complex.ofReal_one,one_mul]
  · have hzero : bump K j z = 0 := by
      unfold bump
      dsimp only
      rw [ite_eq_right]
      rw [abs_div,abs_of_pos (by linarith : 0 < lam K),div_lt_iff₀ (by linarith : 0 < lam K)]
      linarith [abs_sub_le z.re (center K j) c, close01 hc]
    simp [atom,hzero]

lemma sum_atom_shifted {K j : ℕ} (hc : around K j c) (hh : 10 ≤ h K) (hlo : 4 ≤ lam K) (hhi : lam K ≤ 11/2)
    (G : ℂ → ℂ) (x : X K) (l : ℝ) (s : Finset ℂ) :
    ∑ z ∈ s, atom G K j x l z = ∑ r ∈ grid (P K),
      ∑ z ∈ cell s K (a K c r),
        (hw K (a K c r) z : ℂ) * atom G K j x l z := by
  conv_lhs => arg 2; ext z; rw [hat_sum_shifted hc hh hlo hhi G x l z]
  rw [sum_comm]
  refine sum_congr rfl fun r hr => ?_
  symm
  apply sum_subset (filter_subset _ _)
  intro z hz hnot
  have ha : hw K (a K c r) z = 0 := by
    apply le_antisymm _ (le_max_left _ _)
    by_contra! hd
    exact hnot (mem_filter.mpr ⟨hz, hat_support K c z.re r hd⟩)
  rw [ha,Complex.ofReal_zero,zero_mul]

def Bpost (c : ℝ) (G : ℂ → ℂ) (K : ℕ) (ε : ℝ) (j : ℕ) (x : X K) :=
  (∑ l ∈ pairs K ε, e (-(u K ε l.1 l.2 * c)) *
    Am17.window G K (L K ε l.1 l.2) j x) / ((M K ε:ℂ) * P K)
def Brotated (c : ℝ) (K _j : ℕ) (v : ℝ) (z : ℂ) : ℂ :=
  (damp ((2*h K+v)*z.im) : ℂ) * e ((2*h K+v)*z.re) * e (-(v*c))

def Bfrozen (c : ℝ) (K _j : ℕ) (v b : ℝ) (z : ℂ) : ℂ :=
  (damp (2*h K*z.im) : ℂ) * e (2*h K*z.re) * e (v*(b-c))

def Bavg (c : ℝ) (G : ℂ → ℂ) (K : ℕ) (ε : ℝ) (j : ℕ) (x : X K) (s : Finset ℂ)
    (f : ℝ → ℝ → ℂ → ℂ) : ℂ :=
  (∑ r ∈ grid (P K),
    let b := a K c r
    ∑ z ∈ cell s K b, ∑ l ∈ pairs K ε,
      (mass G K j x b z : ℂ) * f (u K ε l.1 l.2) b z) /
    ((M K ε:ℂ)*P K)

lemma Brotated_eq (G : ℂ → ℂ) (K j : ℕ) (x : X K) (v b : ℝ) (z : ℂ) :
    e (-(v*c)) * ((hw K b z : ℂ) * atom G K j x (2*h K+v) z) =
      (mass G K j x b z : ℂ) * Brotated c K j v z := by
  unfold mass Brotated atom damp
  rw [exp_decompose]
  push_cast
  ring

set_option maxHeartbeats 800000 in
lemma Bpost_eq_avg {G : ℂ → ℂ} {K j : ℕ} {ε : ℝ} {x : X K} {s : Finset ℂ}
    (hh : 10 ≤ h K) (hlo : 4 ≤ lam K) (hhi : lam K ≤ 11/2) (hc : around K j c) (hs : covers G K x s)
    (hu : ∀ l ∈ pairs K ε, 10 ≤ u K ε l.1 l.2) :
    Bpost c G K ε j x = Bavg c G K ε j x s (fun v _ => Brotated c K j v) := by
  have hpart (l : ℕ × ℕ) (hl : l ∈ pairs K ε) :
      e (-(u K ε l.1 l.2 * c)) * Am17.window G K (L K ε l.1 l.2) j x =
        ∑ r ∈ grid (P K), ∑ z ∈ cell s K (a K c r),
          (mass G K j x (a K c r) z : ℂ) * Brotated c K j (u K ε l.1 l.2) z := by
    rw [window_eq (by linarith : 1 ≤ h K) hs (by unfold baseL L; linarith [hu l hl]),
      sum_atom_shifted hc hh hlo hhi, mul_sum]
    refine sum_congr rfl fun r hr => ?_
    rw [mul_sum]
    exact sum_congr rfl fun z hz => Brotated_eq (c := c) G K j x _ _ z
  unfold Bpost Bavg
  rw [sum_congr rfl hpart, sum_comm]
  congr 1
  exact sum_congr rfl fun _ _ => sum_comm

set_option maxHeartbeats 500000 in
lemma Bavg_frozen {G : ℂ → ℂ} {K j : ℕ} {ε : ℝ} {x : X K} {s : Finset ℂ}
    (hker : ∀ r, (wt (P K) (M K ε) r : ℂ) * zed (P K) (M K ε) r =
      (∑ i ∈ range (M K ε), ∑ k ∈ range (M K ε),
        e (u K ε i k * (a K c r - c))) / ((P K : ℂ) * M K ε)) :
    Bavg c G K ε j x s (Bfrozen c K j) =
      ∑ r ∈ grid (P K), (wt (P K) (M K ε) r : ℂ) * zed (P K) (M K ε) r *
        wave G K j x s (a K c r) := by
  unfold Bavg
  rw [sum_div]
  refine sum_congr rfl fun r hr => ?_
  dsimp only
  rw [hker r, wave, mul_sum, sum_div]
  refine sum_congr rfl fun z hz => ?_
  exact avg_factor (M K ε) (P K) (mass G K j x (a K c r) z)
    (damp (2*h K*z.im)) (e (2*h K*z.re))
    (fun i k => e (u K ε i k * (a K c r - c)))

set_option maxHeartbeats 1000000 in
lemma Bavg_dist {G : ℂ → ℂ} {K j : ℕ} {ε D : ℝ} {x : X K} {s : Finset ℂ}
    (hb : ∀ z, bump K j z ∈ Set.Icc (0:ℝ) 1)
    (_hD : 0 ≤ D) {f g : ℝ → ℝ → ℂ → ℂ}
    (hd : ∀ r ∈ grid (P K), ∀ z ∈ cell s K (a K c r), ∀ l ∈ pairs K ε,
      ‖f (u K ε l.1 l.2) (a K c r) z -
        g (u K ε l.1 l.2) (a K c r) z‖ ≤ D) :
    ‖Bavg c G K ε j x s f - Bavg c G K ε j x s g‖ ≤
      (((M K ε:ℝ)^2 * D) * (∑ r ∈ grid (P K), countZ G K x s (a K c r))) /
        ((M K ε:ℝ) * P K) := by
  unfold Bavg
  rw [← sub_div,norm_div,norm_mul,Complex.norm_natCast,Complex.norm_natCast,← sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun r hr => ?_)
  dsimp only
  rw [countZ,mul_sum,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun z hz => ?_)
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _l ∈ pairs K ε, (ordZ G K x z : ℝ)*D := by
      refine sum_le_sum fun l hl => ?_
      rw [← mul_sub,norm_mul]
      exact mul_le_mul (mass_abs (hb z)) (hd r hr z hz l hl) (norm_nonneg _) (by positivity)
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, pairs, card_product,card_range]
      push_cast
      ring

lemma Bpost_close {G : ℂ → ℂ} {K j : ℕ} {ε : ℝ} {x : X K} {s : Finset ℂ}
    (p : ParamBounds K ε) (hlo : 4 ≤ lam K) (hhi : lam K ≤ 11/2) (hc : around K j c)
    (hu : ∀ l ∈ pairs K ε, 10 ≤ u K ε l.1 l.2 ∧ u K ε l.1 l.2 ≤ M K ε)
    (hs : covers G K x s) (J : ℤ → ℝ)
    (hJ : ∀ r ∈ grid (P K), countZ G K x s (a K c r) ≤ J r) :
    ‖Bpost c G K ε j x - weightSum K ε (fun r => wave G K j x s (a K c r))‖ ≤
      loss K ε * ∑ r ∈ grid (P K), J r := by
  have hh : 10 ≤ h K := by linarith [p.h_ge]
  have h0 : 0 < h K := by linarith
  rw [Bpost_eq_avg hh hlo hhi hc hs (fun l hl => (hu l hl).1)]
  have hf := Bavg_frozen (G := G) (j := j) (x := x) (s := s)
    (grid_wt_mul_zed_eq_sum_u h0.ne' ε c)
  change ‖_ - ∑ r ∈ grid (P K), (wt (P K) (M K ε) r : ℂ) * zed (P K) (M K ε) r *
    wave G K j x s (a K c r)‖ ≤ _
  rw [← hf]
  refine (Bavg_dist (bump_mem K j) (D := 200 * M K ε / h K) (by positivity) ?_).trans ?_
  · intro r hr z hz l hl
    obtain ⟨hzs,hzb⟩ := mem_filter.mp hz
    exact freeze_root hh (hu l hl).1 (hu l hl).2 p.M_le_h (((hs z).mp hzs).2.2.1) hzb
  have hm : 0 < (M K ε : ℝ) := by exact_mod_cast p.M_pos
  have hp : 0 < (P K : ℝ) := by linarith [p.P_lo]
  calc
    _ = loss K ε * (∑ r ∈ grid (P K), countZ G K x s (a K c r)) := by
      unfold loss
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum hJ) (by unfold loss; positivity)

set_option maxHeartbeats 1000000 in
lemma Bpost_large {G : ℂ → ℂ} {K j : ℕ} {ε : ℝ} {y : Ω K} {s : Finset ℂ}
    (p : ParamBounds K ε) (hlo : 4 ≤ lam K) (hhi : lam K ≤ 11/2) (hc : around K j c)
    (hu : ∀ l ∈ pairs K ε, 10 ≤ u K ε l.1 l.2 ∧ u K ε l.1 l.2 ≤ M K ε)
    (hs : covers G K (draw K ε y) s) (hy : y ∈ bandEvent K ε c)
    (S : Finset ℤ) (J : ℤ → ℝ) (h1 : ∀ r ∈ grid (P K), 1 ≤ J r)
    (hJ : ∀ r ∈ grid (P K), countZ G K (draw K ε y) s (a K c r) ≤ J r)
    (hgood : ∀ r ∈ grid (P K), r ∉ S → central K ε r ∧
      near G K (draw K ε y) (a K c r) (bandValue K ε c r y) tol)
    (hwave : ∀ r ∈ grid (P K), central K ε r → BWaveGoal G K ε j c r)
    (hloss : (∑ r ∈ (grid (P K)).filter (· ∈ S), wt (P K) (M K ε) r * J r) +
      loss K ε * (∑ r ∈ grid (P K), J r) ≤ 1/100000) :
    1/10000 ≤ ‖Bpost c G K ε j (draw K ε y)‖ := by
  let f := fun r => wave G K j (draw K ε y) s (a K c r)
  let g := fun r => ideal G K (center K j) (bandValue K ε c r y)
  have hB : 0 < B K ε := by
    have hR : 0 < R K ε := by linarith [p.R_ge]
    unfold B
    positivity
  have hmain : 1/3200 ≤ ‖weightSum K ε g‖ :=
    ideal_phase_lower G K ε (center K j) _ _ hB hy (fun _ _ => grid_wt_nonneg _ _ _)
      (fun _ _ => grid_zed_norm _ _ _) (sum_wt p.M_pos p.grid_lt)
      (sum_wt_mul_zed p.M_pos p.grid_lt) (sum_wt_mul_zed_sq p.M_pos p.grid_lt)
  have hfail (r) (hr : r ∈ grid (P K)) (_ : r ∈ S) : ‖f r - g r‖ ≤ 11*J r := by
    have hff : ‖f r‖ ≤ 10 * J r :=
      (wave_norm_le _ _ _ _ _ _).trans (mul_le_mul_of_nonneg_left (hJ r hr) (by norm_num))
    have hgg : ‖g r‖ ≤ 1 := ideal_norm_le _ _ _ _
    exact (norm_sub_le _ _).trans (by linarith [h1 r hr])
  have hg := weightSum_error (f := f) (g := g) p S J (fun r hr h =>
    hwave r hr (hgood r hr h).1 y hy s hs (hgood r hr h).2) hfail
  have hpost := Bpost_close p hlo hhi hc hu hs J hJ
  have hfg := (abs_le.mp (abs_norm_sub_norm_le (weightSum K ε f) (weightSum K ε g))).1
  have hpf := (abs_le.mp (abs_norm_sub_norm_le (Bpost c G K ε j (draw K ε y)) (weightSum K ε f))).1
  have hnn : 0 ≤ loss K ε * (∑ r ∈ grid (P K), J r) := by
    have hh : 0 < h K := by linarith [p.h_ge]
    refine mul_nonneg (by unfold loss; positivity) (sum_nonneg fun r hr => ?_)
    exact zero_le_one.trans (h1 r hr)
  change ‖_ - weightSum K ε f‖ ≤ _ at hpost
  linarith only [hmain,hg,hpost,hfg,hpf,hnn,hloss]


set_option maxHeartbeats 1200000 in
theorem many_subwindows {G : ℂ → ℂ} (hG : LG G) {ε : ℝ} (he : 0 < ε) (he' : ε < 1/2) :
    ∀ᶠ K in atTop, (∀ x, (roots G K x (baseL K)).Finite) →
      ∀ j, inner K j → ∀ c, around K j c →
      ∃ good : Set (Ω K), MeasurableSet good ∧ 1/2000 ≤ (law K).real good ∧
        ∀ y ∈ good, 1/10000 ≤ ‖Bpost c G K ε j (draw K ε y)‖ := by
  obtain ⟨C,hC,hf⟩ := wholeGoal_eventually hG ε
  filter_upwards [eventually_params he he', cell_budget_eventually he he',
    band_event_eventually he he', countGoal_eventually hG ε C hC, hf,
    BnearGoal_eventually hG he, BsumGoal_eventually he he', mid_pureSum_eventually he he',
    mid_eventually (by positivity : 0 < ε/100) (by linarith), BlowGoal_eventually he he',
    highGoal_eventually he, noiseGoal_eventually he, shifted_wave hG he he'] with
    K p hbudget hband hcount hfull hnear hsum h4 hmid hlo hhi hnoise hwave
  intro hfK j hj b hb
  have hcounts (r) (hr : r ∈ grid (P K)) : CountGoal G K ε (a K b r) :=
    hcount _ (shifted_zone p.geo_K_ge hj hb hr) (hfull _ (shifted_zone p.geo_K_ge hj hb hr))
  have hnear' (r) (hr : r ∈ grid (P K)) (hrc : central K ε r) : BNearGoal G K ε b r :=
    hnear b r (shifted_zone p.geo_K_ge hj hb hr) (hsum b r (hlo b r hrc)
      (hhi _) (hnoise _) (h4 hmid _))
  obtain ⟨good,hm,hsub,hp,hgood⟩ := Bexists_good_window p hcounts hnear' (hband b) hbudget
  refine ⟨good,hm,hp,?_⟩
  intro y hy
  obtain ⟨J,S,h1,hJ,hg,hloss⟩ := hgood y hy
  let s := (hfK (draw K ε y)).toFinset
  have hs : covers G K (draw K ε y) s := fun z => by simp [s]
  have hk : 0 < K := by have := p.geo_K_ge; omega
  exact Bpost_large p p.geo_lam.1 (limitLam hk) hb (fun _ hl => p.geo_pair hl)
    hs (hsub hy) S J h1 (fun r hr => hJ r hr s hs) hg (hwave j hj b hb) hloss
end V16
end
