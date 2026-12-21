import Mathlib
import Conjectures.TriangleLogSaving.By17

namespace PairScale
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
open Real
open scoped ComplexConjugate

/- We use two compactifications. Frequency measures will be tested in the
   variable exp(-k/R), and pair measures in 1/(1+s²). Both then have finite
   mass, and a single approximation argument treats both transforms. -/

abbrev UnitSeg := Set.Icc (0:ℝ) 1
abbrev Test (f : ℝ → ℝ) := ContinuousOn f UnitSeg
abbrev Obs := (ℝ → ℝ) → ℝ

structure Positive (P : Obs) : Prop where
  sum {f g : ℝ → ℝ} : Test f → Test g → P (fun x => f x + g x) = P f + P g
  mul (a : ℝ) {f : ℝ → ℝ} : Test f → P (fun x => a * f x) = a * P f
  le {f g : ℝ → ℝ} : Test f → Test g → (∀ x ∈ UnitSeg, f x ≤ g x) → P f ≤ P g

abbrev oneF (_ : ℝ) := (1 : ℝ)
abbrev PowerF (n : ℕ) (x : ℝ) := x^n

lemma Positive.sub {P : Obs} (h : Positive P) {f g : ℝ → ℝ} (hf : Test f) (hg : Test g) :
    P (fun x => f x - g x) = P f - P g := by
  have e := h.sum hf (continuousOn_const (c := (-1:ℝ)) |>.mul hg)
  change P (fun x => f x + -1 * g x) = P f + P (fun x => -1 * g x) at e
  rw [h.mul (-1) hg] at e
  simpa only [neg_one_mul, sub_eq_add_neg] using e

lemma Positive.est {P : Obs} (h : Positive P) {f g : ℝ → ℝ} (hf : Test f)
    (hg : Test g) {d : ℝ} (he : ∀ x ∈ UnitSeg, |f x - g x| ≤ d) :
    |P f - P g| ≤ d * P oneF := by
  have h1 : Test oneF := continuousOn_const
  have aux (u v : ℝ → ℝ) (hu : Test u) (hv : Test v)
      (h' : ∀ x ∈ UnitSeg, u x - v x ≤ d) : P u - P v ≤ d * P oneF := by
    rw [← h.sub hu hv, ← h.mul d h1]
    exact h.le (hu.sub hv) (continuousOn_const.mul h1) (by simpa [oneF] using h')
  exact abs_sub_le_iff.mpr ⟨aux f g hf hg (fun x hx => (abs_sub_le_iff.mp (he x hx)).1),
    aux g f hg hf (fun x hx => (abs_sub_le_iff.mp (he x hx)).2)⟩

lemma via_approx {f : ℕ → ℝ} {L : ℝ}
    (ha : ∀ ε : ℝ, 0 < ε → ∃ g : ℕ → ℝ, ∃ l : ℝ, Tendsto g atTop (𝓝 l) ∧
      |l - L| ≤ ε ∧ ∀ᶠ n in atTop, |f n - g n| ≤ ε) :
    Tendsto f atTop (𝓝 L) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨g,l,hg,hl,hfg⟩ := ha (ε/4) (by positivity)
  filter_upwards [hfg, Metric.tendsto_nhds.mp hg (ε/4) (by positivity)] with n hn hn'
  rw [Real.dist_eq] at hn' ⊢
  exact (abs_sub_le (f n) (g n) L).trans_lt
    (by linarith [abs_sub_le (g n) l L])

set_option maxHeartbeats 1000000 in
lemma positive_closure {P : ℕ → Obs} {Q : Obs} (hp : ∀ᶠ n in atTop, Positive (P n))
    (hq : Positive Q) (ho : Tendsto (fun n => P n oneF) atTop (𝓝 (Q oneF)))
    {f : ℝ → ℝ} (hf : Test f)
    (ha : ∀ ε : ℝ, 0 < ε → ∃ g : ℝ → ℝ, Test g ∧
      Tendsto (fun n => P n g) atTop (𝓝 (Q g)) ∧ ∀ x ∈ UnitSeg, |f x - g x| ≤ ε) :
    Tendsto (fun n => P n f) atTop (𝓝 (Q f)) := by
  apply via_approx
  intro ε hε
  let B := |Q oneF| + 1
  have hb : Q oneF < B := (le_abs_self _).trans_lt (lt_add_one _)
  have bpos : 0 < B := by unfold B; positivity
  obtain ⟨g,hg,hgt,he⟩ := ha (ε/B) (by positivity)
  have mul (x : ℝ) (h : x < B) : ε/B*x ≤ ε := by
    calc
      _ ≤ ε/B*B := mul_le_mul_of_nonneg_left h.le (by positivity)
      _ = ε := div_mul_cancel₀ _ bpos.ne'
  refine ⟨_,_,hgt, ?_, ?_⟩
  · rw [abs_sub_comm]
    exact (hq.est hf hg he).trans (mul _ hb)
  · filter_upwards [hp,ho.eventually (gt_mem_nhds hb)] with n hn hb'
    exact (hn.est hf hg he).trans (mul _ hb')

lemma power_test (n : ℕ) : Test (PowerF n) := continuousOn_id.pow n

set_option maxHeartbeats 1000000 in
lemma moment_density {P : ℕ → Obs} {Q : Obs} (hp : ∀ᶠ n in atTop, Positive (P n))
    (hq : Positive Q)
    (ht : ∀ k, Tendsto (fun n => P n (PowerF k)) atTop (𝓝 (Q (PowerF k))))
    {f : ℝ → ℝ} (hf : Test f) :
    Tendsto (fun n => P n f) atTop (𝓝 (Q f)) := by
  have ho : Tendsto (fun n => P n oneF) atTop (𝓝 (Q oneF)) := by
    have he : oneF = PowerF 0 := by ext; simp [oneF, PowerF]
    rw [he]
    exact ht 0
  have hpoly (p : Polynomial ℝ) :
      Tendsto (fun n => P n (fun x => p.eval x)) atTop (𝓝 (Q (fun x => p.eval x))) := by
    induction p using Polynomial.induction_on' with
    | add p q ih jh =>
      have h1 := p.continuous.continuousOn (s := UnitSeg)
      have h2 := q.continuous.continuousOn (s := UnitSeg)
      simp only [Polynomial.eval_add]
      rw [hq.sum h1 h2]
      apply (ih.add jh).congr'
      filter_upwards [hp] with n hn
      exact (hn.sum h1 h2).symm
    | monomial k a =>
      simp only [Polynomial.eval_monomial]
      change Tendsto _ _ (𝓝 (Q fun x => a * PowerF k x))
      rw [hq.mul a (power_test k)]
      apply ((ht k).const_mul a).congr'
      filter_upwards [hp] with n hn
      exact (hn.mul a (power_test k)).symm
  apply positive_closure hp hq ho hf
  intro ε hε
  let F : C(↥UnitSeg,ℝ) := ⟨_,hf.domRestrict⟩
  obtain ⟨p,hp'⟩ := exists_polynomial_near_continuousMap 0 1 F ε hε
  refine ⟨_, p.continuous.continuousOn, hpoly p, fun x hx => ?_⟩
  rw [abs_sub_comm, ← Real.norm_eq_abs]
  exact (ContinuousMap.norm_coe_le_norm (p.toContinuousMapOn UnitSeg - F) ⟨x,hx⟩).trans hp'.le

def resF (v : ℝ) (k : ℕ) (x : ℝ) := x^k/(1+v*x)

lemma res_test {v : ℝ} (hv : 0 < v) (k : ℕ) : Test (resF v k) :=
  (power_test k).div (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
    (by intro x hx; change 1 + v*x ≠ 0; have := hx.1; positivity)

set_option maxHeartbeats 1000000 in
lemma res_on {P : Obs} (hp : Positive P) {v : ℝ} (hv : 0 < v) (k : ℕ) :
    P (resF v (k+1)) = v⁻¹ * (P (PowerF k) - P (resF v k)) := by
  have h1 := power_test k
  have h2 := res_test hv k
  rw [← hp.sub h1 h2]
  have hmul := hp.mul v⁻¹ (show Test (fun x => PowerF k x - resF v k x) from h1.sub h2)
  rw [← hmul]
  have e (x : ℝ) (hx : x ∈ UnitSeg) :
      resF v (k+1) x = v⁻¹ * (PowerF k x - resF v k x) := by
    have h := hx.1
    have : 0 < 1+v*x := by positivity
    unfold resF PowerF
    rw [pow_succ]
    field_simp
    ring
  have h3 := res_test hv (k+1)
  have h4 : Test (fun x => v⁻¹ * (PowerF k x - resF v k x)) :=
    continuousOn_const.mul (h1.sub h2)
  exact le_antisymm (hp.le h3 h4 fun x hx => (e x hx).le) (hp.le h4 h3 fun x hx => (e x hx).ge)

lemma res_dist {v : ℝ} (hv : 0 < v) (k : ℕ) (x : ℝ) (hx : x ∈ UnitSeg) :
    |PowerF k x - resF v k x| ≤ v := by
  have h := hx.1
  have hd : 0 < 1+v*x := by positivity
  have hk := pow_le_one₀ h hx.2 (n := k+1)
  have ee : PowerF k x - resF v k x = v*x^(k+1)/(1+v*x) := by
    unfold PowerF resF
    rw [pow_succ]
    field_simp
    ring
  rw [ee,abs_of_nonneg (by positivity),div_le_iff₀ hd]
  exact mul_le_mul_of_nonneg_left (hk.trans (le_add_of_nonneg_right (by positivity))) hv.le

set_option maxHeartbeats 1000000 in
lemma resolvent_density {P : ℕ → Obs} {Q : Obs} (hp : ∀ᶠ n in atTop, Positive (P n))
    (hq : Positive Q) (ho : Tendsto (fun n => P n oneF) atTop (𝓝 (Q oneF)))
    (ht : ∀ v, 0 < v → Tendsto (fun n => P n (resF v 0)) atTop (𝓝 (Q (resF v 0))))
    {f : ℝ → ℝ} (hf : Test f) : Tendsto (fun n => P n f) atTop (𝓝 (Q f)) := by
  have hr (k : ℕ) : ∀ v, 0 < v →
      Tendsto (fun n => P n (resF v k)) atTop (𝓝 (Q (resF v k))) := by
    induction k with
    | zero => exact ht
    | succ k ih =>
      intro v hv
      have hm := positive_closure hp hq ho (power_test k) fun ε hε =>
        ⟨_, res_test hε k, ih ε hε, res_dist hε k⟩
      rw [res_on hq hv k]
      apply ((hm.sub (ih v hv)).const_mul v⁻¹).congr'
      filter_upwards [hp] with n hn
      exact (res_on hn hv k).symm
  exact moment_density hp hq (fun k => positive_closure hp hq ho (power_test k)
    fun ε hε => ⟨_, res_test hε k, hr k ε hε, res_dist hε k⟩) hf

def freqPart (R : ℝ) (u : ℕ → ℝ) (l : ℝ) := ∑ k ∈ range (⌊l*R⌋₊+1), u k
def spectral (R : ℝ) (u : ℕ → ℝ) (z : ℝ) := ∑' k : ℕ, u k * exp (-(z*k/R))

def freqStep (R : ℝ) (u : ℕ → ℝ) (z : ℝ) (k : ℕ) :=
  (Set.Ici (z*k/R)).indicator (fun x => u k * exp (-x))

lemma freq_id {R z : ℝ} (hR : 0 < R) (hz : 0 < z) (u : ℕ → ℝ) {x : ℝ}
    (hx : 0 < x) : (∑' k : ℕ, freqStep R u z k x) = freqPart R u (x/z) * exp (-x) := by
  have ee (k : ℕ) : k ∈ range (⌊x/z*R⌋₊ + 1) ↔ x ∈ Set.Ici (z*k/R) := by
    rw [mem_range,Nat.lt_succ_iff,Nat.le_floor_iff (by positivity),Set.mem_Ici,div_le_iff₀ hR]
    rw [div_mul_eq_mul_div,le_div_iff₀ hz,mul_comm (k:ℝ) z]
  unfold freqPart
  rw [sum_mul,tsum_eq_sum (s := range (⌊x/z*R⌋₊+1))]
  · exact sum_congr rfl fun k hk => Set.indicator_of_mem ((ee k).mp hk) _
  · intro k hk
    exact Set.indicator_of_notMem (mt (ee k).mpr hk) _

lemma freq_step_int (R z : ℝ) (u : ℕ → ℝ) (k : ℕ) :
    IntegrableOn (freqStep R u z k) (Set.Ioi 0) :=
  ((integrableOn_exp_neg_Ioi 0).const_mul _).indicator measurableSet_Ici

lemma freq_cont (R z : ℝ) (u : ℕ → ℝ) (k : ℕ) :
    (∫ x in Set.Ioi 0, freqStep R u z k x) =
      ∫ x in Set.Ioi (max 0 (z*k/R)), u k * exp (-x) := by
  unfold freqStep
  rw [setIntegral_indicator measurableSet_Ici,← integral_Ici_eq_integral_Ioi]
  rw [← Set.Ici_inter_Ici]
  apply setIntegral_congr_set
  exact Ioi_ae_eq_Ici.inter (by rfl)

set_option maxHeartbeats 1000000 in
lemma spectral_laplace {R z : ℝ} (hR : 0 < R) (hz : 0 < z) {u : ℕ → ℝ}
    (hu : ∀ k, 0 ≤ u k) (hs : Summable fun k : ℕ => u k * exp (-(z*k/R))) :
    spectral R u z = ∫ x in Set.Ioi 0, freqPart R u (x/z) * exp (-x) := by
  have he (k : ℕ) : (∫ x in Set.Ioi 0, freqStep R u z k x) = u k * exp (-(z*k/R)) := by
    rw [freq_cont,max_eq_right (by positivity),integral_const_mul,integral_exp_neg_Ioi]
  have hsn : Summable fun k : ℕ => ∫ x in Set.Ioi 0, ‖freqStep R u z k x‖ := by
    apply hs.congr
    intro k
    rw [← he]
    apply integral_congr_ae
    filter_upwards with x
    have h : 0 ≤ freqStep R u z k x := Set.indicator_nonneg (fun t _ =>
      mul_nonneg (hu k) (exp_pos _).le) _
    exact (Real.norm_of_nonneg h).symm
  unfold spectral
  calc
    _ = ∑' k : ℕ, ∫ x in Set.Ioi 0, freqStep R u z k x := tsum_congr fun k => (he k).symm
    _ = _ := by
      rw [integral_tsum_of_summable_integral_norm (freq_step_int R z u) hsn]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact freq_id hR hz u hx

set_option maxHeartbeats 1000000 in
lemma step_bound {R z : ℝ} (hR : 0 < R) (hz : 0 < z) {u : ℕ → ℝ}
    (hu : ∀ k, 0 ≤ u k) (hs : Summable fun k : ℕ => u k * exp (-(z/2*k/R)))
    {x : ℝ} (hx : 0 < x) :
    ‖freqPart R u (x/z) * exp (-x)‖ ≤ spectral R u (z/2) * exp ((-1/2)*x) := by
  unfold freqPart spectral
  rw [Real.norm_of_nonneg (mul_nonneg (sum_nonneg fun k _ => hu k) (exp_pos _).le)]
  let S := range (⌊x/z*R⌋₊+1)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (hs.sum_le_tsum S (fun k _ => mul_nonneg (hu k) (exp_pos _).le)) (exp_pos _).le)
  rw [sum_mul,sum_mul]
  apply sum_le_sum
  intro k hk
  have hk' := (Nat.le_floor_iff (a := x/z*R) (by positivity)).mp (Nat.lt_succ_iff.mp (mem_range.mp hk))
  rw [div_mul_eq_mul_div, le_div_iff₀ hz] at hk'
  rw [mul_assoc,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (hu k)
  rw [exp_le_exp]
  have : z/2*k/R ≤ x/2 := (div_le_iff₀ hR).mpr (by nlinarith)
  linarith

set_option maxHeartbeats 1000000 in
lemma laplace_affine (A B z : ℝ) :
    (∫ x : ℝ in Set.Ioi 0, (A + B * (x/z)) * exp (-x)) = A + B/z := by
  have he : (∫ x in Set.Ioi (0:ℝ), x * exp (-x)) = 1 := by
    simpa only [show (2:ℝ) - 1 = 1 from by norm_num,Real.rpow_one,
      one_mul,one_div,inv_one,Real.one_rpow,Gamma_two] using
        Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0:ℝ)<2) zero_lt_one
  have hi : IntegrableOn (fun x : ℝ => x * exp (-x)) (Set.Ioi 0) := by
    by_contra h
    rw [integral_undef h] at he
    exact zero_ne_one he
  have eq : (fun x : ℝ => (A + B * (x/z)) * exp (-x)) =
      fun x => A * exp (-x) + (B/z) * (x * exp (-x)) := by
    ext x
    ring
  rw [eq,integral_add ((integrableOn_exp_neg_Ioi 0).const_mul A) (hi.const_mul (B/z)),
    integral_const_mul,integral_const_mul,he,integral_exp_neg_Ioi_zero,mul_one,mul_one]

def Admissible (R : ℕ → ℝ) (u : ℕ → ℕ → ℝ) :=
  (∀ᶠ n in atTop, 0 < R n ∧ (∀ k, 0 ≤ u n k) ∧
      ∀ z : ℝ, 0 < z → Summable fun k : ℕ => u n k * exp (-(z*k/R n))) ∧
  ∀ z : ℝ, 0 < z → ∃ C : ℝ, ∀ᶠ n in atTop, spectral (R n) (u n) z ≤ C

set_option maxHeartbeats 1000000 in
theorem abelian {R : ℕ → ℝ} {u : ℕ → ℕ → ℝ} {A B : ℝ} (ha : Admissible R u)
    (h : ∀ l, 0 < l → Tendsto (fun n => freqPart (R n) (u n) l) atTop (𝓝 (A + B*l)))
    {z : ℝ} (hz : 0 < z) :
    Tendsto (fun n => spectral (R n) (u n) z) atTop (𝓝 (A + B/z)) := by
  let F := fun (n : ℕ) (x : ℝ) => freqPart (R n) (u n) (x/z) * exp (-x)
  obtain ⟨C,hC⟩ := ha.2 (z/2) (by positivity)
  have hm (n : ℕ) : Measurable (F n) := by
    have hm' : Measurable (fun j : ℕ => ∑ k ∈ range (j+1), u n k) := measurable_of_countable _
    exact (hm'.comp (show Measurable (fun x : ℝ => ⌊x/z*R n⌋₊) by fun_prop)).mul
      (show Measurable (fun x : ℝ => exp (-x)) by fun_prop)
  rw [← laplace_affine A B z]
  have hi := (integrableOn_exp_mul_Ioi (by norm_num : (-1/2:ℝ)<0) 0).const_mul C
  have ht : Tendsto (fun n => ∫ x in Set.Ioi 0, F n x) atTop
      (𝓝 (∫ x : ℝ in Set.Ioi 0, (A+B*(x/z))*exp (-x))) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      (.of_forall fun n => (hm n).aestronglyMeasurable) ?_ hi ?_
    · filter_upwards [ha.1,hC] with n hn hc
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact (step_bound hn.1 hz hn.2.1 (hn.2.2 _ (by positivity)) hx).trans
        (mul_le_mul_of_nonneg_right hc (exp_pos _).le)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact (h (x/z) (div_pos hx hz)).mul_const _
  apply ht.congr'
  filter_upwards [ha.1] with n hn
  exact (spectral_laplace hn.1 hz hn.2.1 (hn.2.2 _ hz)).symm

def unitVar (R : ℝ) (k : ℕ) := exp (-(k/R))
def freqObs (R : ℝ) (u : ℕ → ℝ) : Obs :=
  fun f => ∑' k : ℕ, u k * unitVar R k * f (unitVar R k)
def freqRef (A B : ℝ) : Obs := fun f => A * f 1 + B * ∫ x in UnitSeg, f x

lemma unit_inside {R : ℝ} (hr : 0 < R) (k : ℕ) : unitVar R k ∈ UnitSeg :=
  ⟨(exp_pos _).le,exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))⟩

lemma freq_test {R : ℝ} (hr : 0 < R) {u : ℕ → ℝ} (hu : ∀ k, 0 ≤ u k)
    (hs : Summable fun k : ℕ => u k * exp (-(1*k/R)))
    {f : ℝ → ℝ} (hf : Test f) :
    Summable fun k : ℕ => u k * unitVar R k * f (unitVar R k) := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine (hs.mul_right C).of_norm_bounded ?_
  intro k
  rw [norm_mul,Real.norm_of_nonneg (mul_nonneg (hu k) (unit_inside hr k).1),one_mul]
  exact mul_le_mul_of_nonneg_left (hC _ (unit_inside hr k))
    (mul_nonneg (hu k) (unit_inside hr k).1)

set_option maxHeartbeats 1000000 in
lemma freq_mono {R : ℝ} (hr : 0 < R) {u : ℕ → ℝ} (hu : ∀ k, 0 ≤ u k)
    (hs : Summable fun k : ℕ => u k * exp (-(1*k/R))) :
    Positive (freqObs R u) := by
  have hi := @freq_test R hr u hu hs
  constructor
  · intro f g hf hg
    simp only [freqObs,mul_add]
    exact (hi hf).tsum_add (hi hg)
  · intro a f hf
    simp only [freqObs,← tsum_mul_left]
    exact tsum_congr fun k => by ring
  · intro f g hf hg hfg
    exact (hi hf).tsum_le_tsum (fun k =>
      mul_le_mul_of_nonneg_left (hfg _ (unit_inside hr k))
        (mul_nonneg (hu k) (unit_inside hr k).1)) (hi hg)

set_option maxHeartbeats 1000000 in
lemma ref_mono {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) : Positive (freqRef A B) := by
  constructor
  · intro f g hf hg
    unfold freqRef
    rw [integral_add hf.integrableOn_Icc hg.integrableOn_Icc]
    ring
  · intro a f hf
    unfold freqRef
    rw [integral_const_mul]
    ring
  · intro f g hf hg hfg
    exact add_le_add (mul_le_mul_of_nonneg_left (hfg _ ⟨zero_le_one,le_rfl⟩) hA)
      (mul_le_mul_of_nonneg_left
        (setIntegral_mono_on hf.integrableOn_Icc hg.integrableOn_Icc measurableSet_Icc hfg) hB)

lemma spectral_moment (R : ℝ) (u : ℕ → ℝ) (j : ℕ) :
    freqObs R u (PowerF j) = spectral R u (j+1) := by
  apply tsum_congr
  intro k
  unfold PowerF unitVar
  rw [mul_assoc,← Real.exp_nat_mul,← exp_add]
  congr 2
  ring

lemma ref_moment (A B : ℝ) (j : ℕ) : freqRef A B (PowerF j) = A+B/(j+1) := by
  unfold freqRef UnitSeg PowerF
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,integral_pow]
  rw [one_pow,one_pow, zero_pow (by omega),sub_zero,mul_one]
  ring

lemma spectral_cont {R : ℕ → ℝ} {u : ℕ → ℕ → ℝ} {A B : ℝ} (ha : Admissible R u)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ht : ∀ z, 0 < z → Tendsto (fun n => spectral (R n) (u n) z) atTop (𝓝 (A + B/z)))
    {f : ℝ → ℝ} (hf : Test f) :
    Tendsto (fun n => freqObs (R n) (u n) f) atTop (𝓝 (freqRef A B f)) := by
  have hp : ∀ᶠ n in atTop, Positive (freqObs (R n) (u n)) := by
    filter_upwards [ha.1] with n hn
    exact freq_mono hn.1 hn.2.1 (hn.2.2 1 zero_lt_one)
  apply moment_density hp (ref_mono hA hB) _ hf
  intro j
  simp only [spectral_moment,ref_moment]
  exact ht _ (by positivity)

def bandRaw (l : ℝ) := (Set.Ici (exp (-l))).indicator (fun x : ℝ => (max x (exp (-l)))⁻¹)
def bandSoft (l h x : ℝ) :=
  min 1 (max 0 ((x - exp (-h))/(exp (-l) - exp (-h)))) * (max x (exp (-h)))⁻¹

lemma band_test (l h : ℝ) : Test (bandSoft l h) := by
  apply Continuous.continuousOn
  unfold bandSoft
  have hh (x : ℝ) : max x (exp (-h)) ≠ 0 := ((exp_pos _).trans_le (le_max_right _ _)).ne'
  fun_prop (disch := exact hh _)

lemma band_eq {l x : ℝ} (hx : exp (-l) ≤ x) : bandRaw l x = x⁻¹ := by
  rw [bandRaw,Set.indicator_of_mem (Set.mem_Ici.mpr hx),max_eq_left hx]

lemma band_zero {l x : ℝ} (hx : x < exp (-l)) : bandRaw l x = 0 :=
  Set.indicator_of_notMem (mt Set.mem_Ici.mp hx.not_ge) _

lemma band_nn (l x : ℝ) : 0 ≤ bandRaw l x := by
  apply Set.indicator_nonneg
  intro y hy
  exact inv_nonneg.mpr ((exp_pos _).le.trans (le_max_right _ _))

set_option maxHeartbeats 1000000 in
lemma band_le {l h : ℝ} (hlh : l < h) (x : ℝ) :
    bandRaw l x ≤ bandSoft l h x ∧ bandSoft l h x ≤ bandRaw h x := by
  have hl := exp_lt_exp.mpr (neg_lt_neg hlh)
  have hd := sub_pos.mpr hl
  unfold bandSoft
  rcases lt_or_ge x (exp (-h)) with hx|hx
  · rw [band_zero hx,band_zero (hx.trans hl),max_eq_left (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr hx.le) hd.le)]
    simp
  rw [band_eq hx,max_eq_left hx]
  have p := inv_nonneg.mpr ((exp_pos _).le.trans hx)
  refine ⟨?_,mul_le_of_le_one_left p (min_le_left _ _)⟩
  rcases lt_or_ge x (exp (-l)) with hxl|hxl
  · rw [band_zero hxl]
    exact mul_nonneg (le_min zero_le_one (le_max_left _ _)) p
  rw [band_eq hxl, min_eq_left ((one_le_div hd).mpr (by linarith) |>.trans
    (le_max_right (0:ℝ) _)), one_mul]

lemma band_integrable (l : ℝ) : IntegrableOn (bandRaw l) UnitSeg := by
  have h : Continuous (fun x : ℝ => (max x (exp (-l)))⁻¹) :=
    (continuous_id.max continuous_const).inv₀ fun x =>
      ((exp_pos _).trans_le (le_max_right _ _)).ne'
  exact h.continuousOn.integrableOn_Icc.indicator measurableSet_Ici

set_option maxHeartbeats 1000000 in
lemma band_ref {l : ℝ} (hl : 0 < l) (A B : ℝ) :
    freqRef A B (bandRaw l) = A + B*l := by
  have hle := exp_le_one_iff.mpr (neg_nonpos.mpr hl.le)
  have he : (∫ x in UnitSeg, bandRaw l x) = l := by
    rw [bandRaw,setIntegral_indicator measurableSet_Ici]
    have hset : UnitSeg ∩ Set.Ici (exp (-l)) = Set.Icc (exp (-l)) 1 := by
      ext x
      exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨(exp_pos _).le.trans h.1,h.2⟩,h.1⟩⟩
    rw [hset]
    calc
      _ = ∫ x in Set.Icc (exp (-l)) 1, x⁻¹ := setIntegral_congr_fun measurableSet_Icc
        fun x hx => by rw [max_eq_left hx.1]
      _ = l := by
        rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hle,
          integral_inv_of_pos (exp_pos _) zero_lt_one,one_div,Real.log_inv,log_exp,neg_neg]
  rw [freqRef,he,band_eq hle, inv_one, mul_one]

lemma freq_raw {R l : ℝ} (hr : 0 < R) (hl : 0 < l) (u : ℕ → ℝ) :
    freqObs R u (bandRaw l) = freqPart R u l := by
  have eq (k : ℕ) : k ∈ range (⌊l*R⌋₊+1) ↔ exp (-l) ≤ unitVar R k := by
    rw [unitVar,exp_le_exp,neg_le_neg_iff,div_le_iff₀ hr,mem_range,Nat.lt_succ_iff,
      Nat.le_floor_iff (by positivity)]
  rw [freqObs,freqPart,tsum_eq_sum (s := range (⌊l*R⌋₊+1))]
  · apply sum_congr rfl
    intro k hk
    rw [band_eq ((eq k).mp hk),mul_inv_cancel_right₀ (show unitVar R k ≠ 0 from (exp_pos _).ne')]
  · intro k hk
    rw [band_zero (lt_of_not_ge (mt (eq k).mpr hk)),mul_zero]

lemma band_summable {R l : ℝ} (hr : 0 < R) (hl : 0 < l) (u : ℕ → ℝ) :
    Summable fun k : ℕ => u k * unitVar R k * bandRaw l (unitVar R k) := by
  apply summable_of_ne_finset_zero (s := range (⌊l*R⌋₊+1))
  intro k hk
  have he : unitVar R k < exp (-l) := by
    rw [unitVar,exp_lt_exp,neg_lt_neg_iff,lt_div_iff₀ hr]
    rw [mem_range,Nat.lt_succ_iff,Nat.le_floor_iff (by positivity)] at hk
    exact lt_of_not_ge hk
  rw [band_zero he,mul_zero]

lemma band_at_ref {A B l h : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hl : 0 < l) (hlh : l < h) :
    A + B*l ≤ freqRef A B (bandSoft l h) ∧ freqRef A B (bandSoft l h) ≤ A + B*h := by
  have htest := (band_test l h).integrableOn_Icc (μ := volume)
  rw [← band_ref hl,← band_ref (hl.trans hlh)]
  exact ⟨add_le_add (mul_le_mul_of_nonneg_left (band_le hlh 1).1 hA)
    (mul_le_mul_of_nonneg_left (setIntegral_mono_on (band_integrable l) htest
      measurableSet_Icc (fun x _ => (band_le hlh x).1)) hB), add_le_add
    (mul_le_mul_of_nonneg_left (band_le hlh 1).2 hA)
    (mul_le_mul_of_nonneg_left (setIntegral_mono_on htest (band_integrable h)
      measurableSet_Icc (fun x _ => (band_le hlh x).2)) hB)⟩

lemma band_at_obs {R l h : ℝ} (hr : 0 < R) {u : ℕ → ℝ} (hu : ∀ k, 0 ≤ u k)
    (hs : Summable fun k : ℕ => u k * exp (-(1*k/R))) (hl : 0 < l) (hlh : l < h) :
    freqPart R u l ≤ freqObs R u (bandSoft l h) ∧ freqObs R u (bandSoft l h) ≤ freqPart R u h := by
  rw [← freq_raw hr hl,← freq_raw hr (hl.trans hlh)]
  have test := freq_test hr hu hs (band_test l h)
  have hp (k : ℕ) := mul_nonneg (hu k) (unit_inside hr k).1
  exact ⟨(band_summable hr hl u).tsum_le_tsum
    (fun k => mul_le_mul_of_nonneg_left (band_le hlh _).1 (hp k)) test,
    test.tsum_le_tsum (fun k => mul_le_mul_of_nonneg_left (band_le hlh _).2 (hp k))
      (band_summable hr (hl.trans hlh) u)⟩

set_option maxHeartbeats 1000000 in
theorem tauberian {R : ℕ → ℝ} {u : ℕ → ℕ → ℝ} {A B : ℝ} (ha : Admissible R u)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ht : ∀ z, 0 < z → Tendsto (fun n => spectral (R n) (u n) z) atTop (𝓝 (A + B/z)))
    {l : ℝ} (hl : 0 < l) :
    Tendsto (fun n => freqPart (R n) (u n) l) atTop (𝓝 (A + B*l)) := by
  have hc : ContinuousAt (fun y : ℝ => A+B*y) l := by fun_prop
  rw [tendsto_order]
  constructor
  · intro y hy
    obtain ⟨x,hx,hx',hxy⟩ := ((show ∀ᶠ x in 𝓝[<] l, x < l from self_mem_nhdsWithin).and
      (((show ∀ᶠ x in 𝓝 l, 0 < x from lt_mem_nhds hl).filter_mono nhdsWithin_le_nhds).and
        ((hc.eventually (lt_mem_nhds hy)).filter_mono nhdsWithin_le_nhds))).exists
    have ht' := spectral_cont ha hA hB ht (band_test x l)
    have hy' := lt_of_lt_of_le hxy (band_at_ref hA hB hx' hx).1
    filter_upwards [ha.1,ht'.eventually (lt_mem_nhds hy')] with n hn hn'
    exact lt_of_lt_of_le hn' (band_at_obs hn.1 hn.2.1 (hn.2.2 1 zero_lt_one) hx' hx).2
  · intro y hy
    obtain ⟨x,hx,hxy⟩ := ((show ∀ᶠ x in 𝓝[>] l, l < x from self_mem_nhdsWithin).and
      ((hc.eventually (gt_mem_nhds hy)).filter_mono nhdsWithin_le_nhds)).exists
    have ht' := spectral_cont ha hA hB ht (band_test l x)
    have hy' := lt_of_le_of_lt (band_at_ref hA hB hl hx).2 hxy
    filter_upwards [ha.1,ht'.eventually (gt_mem_nhds hy')] with n hn hn'
    exact lt_of_le_of_lt (band_at_obs hn.1 hn.2.1 (hn.2.2 1 zero_lt_one) hl hx).1 hn'

/- The chordal coordinate keeps the Poisson denominator exact. -/
def chord (R t : ℝ) := 2*R*sin (t/2)
def damping (R z : ℝ) := exp (-(z/R))
def pk (R z s : ℝ) :=
  R*(1 - damping R z ^ 2) / ((R*(1-damping R z))^2 + damping R z*s^2)
def ck (z s : ℝ) := 2*z/(z^2+s^2)
def hw (k : ℕ) : ℝ := if k = 0 then 1/2 else 1
def cis (k : ℕ) (t : ℝ) := Complex.exp (-(k:ℂ)*Complex.I*(t:ℂ))

lemma cis_re (k : ℕ) (t : ℝ) : (cis k t).re = cos (k*t) := by
  simp [cis,Complex.exp_re]

lemma cis_norm (k : ℕ) (t : ℝ) : ‖cis k t‖ = 1 := by simp [cis,Complex.norm_exp]

lemma cis_pair (k : ℕ) (u v : ℝ) :
    cis k u * conj (cis k v) = cis k (u-v) := by
  unfold cis
  rw [← Complex.exp_conj,← Complex.exp_add]
  congr 1
  simp
  <;> ring

lemma damp_lt {R z : ℝ} (hr : 0 < R) (hz : 0 < z) : damping R z < 1 :=
  exp_lt_one_iff.mpr (neg_neg_of_pos (div_pos hz hr))

lemma damp_pow (R z : ℝ) (k : ℕ) : damping R z ^ k = exp (-(z*k/R)) := by
  rw [damping,← exp_nat_mul]; congr 1; ring

lemma poiss_alg {r R : ℝ} (hr : 0 < R) (ht : r < 1) (hp : 0 < r) (t : ℝ) :
    (1-r*cos t)/((1-r)^2+4*r*sin (t/2)^2) - 1/2 =
      R/2 * (R*(1-r^2)/((R*(1-r))^2+r*chord R t ^2)) := by
  have e : cos t = 1-2*sin (t/2)^2 := by
    simpa only [mul_div_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0)] using cos_two_mul_eq_one_sub (t/2)
  rw [e,chord,show ((R*(1-r))^2+r*(2*R*sin (t/2))^2) =
    R^2*((1-r)^2+4*r*sin (t/2)^2) by ring]
  have h : 0 < (1-r)^2+4*r*sin (t/2)^2 := by
    exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (by linarith)) (by positivity)
  field_simp
  <;> ring

set_option maxHeartbeats 1000000 in
lemma poisson {R z : ℝ} (hr : 0 < R) (hz : 0 < z) (t : ℝ) :
    HasSum (fun k : ℕ => hw k * cos (k*t) * exp (-(z*k/R)))
      (R/2 * pk R z (chord R t)) := by
  let r := damping R z
  have h : r < 1 := damp_lt hr hz
  have hp : 0 < r := exp_pos _
  let w := (r:ℂ) * cis 1 t
  have hu : ‖w‖ < 1 := by simpa [w,norm_mul,cis_norm,abs_of_pos hp] using h
  have hn : Complex.normSq (1-w) = (1-r)^2+4*r*sin (t/2)^2 := by
    rw [Complex.normSq_sub,Complex.normSq_one,Complex.normSq_eq_norm_sq,
      one_mul,Complex.conj_re]
    simp only [w,norm_mul,cis_norm,mul_one,Complex.norm_real,norm_eq_abs,abs_of_pos hp,
      Complex.re_ofReal_mul,cis_re,Nat.cast_one,one_mul]
    have he := cos_two_mul_eq_one_sub (t/2)
    rw [mul_div_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0)] at he
    rw [he]; ring
  have hwk (k : ℕ) : (w^k).re = exp (-(z*k/R)) * cos (k*t) := by
    have h' : (cis 1 t)^k = cis k t := by
      rw [cis,← Complex.exp_nat_mul,cis]
      simp; ring
    rw [show w = (r:ℂ)*cis 1 t from rfl,mul_pow,h',← Complex.ofReal_pow,
      Complex.re_ofReal_mul,cis_re,damp_pow]
  have hs := (Complex.hasSum_re (hasSum_geometric_of_norm_lt_one hu)).sub
    (hasSum_ite_eq (0:ℕ) (1/2 : ℝ))
  rw [Complex.inv_re,hn,Complex.sub_re,Complex.one_re] at hs
  have he : w.re = r * cos t := by simp [w,cis_re]
  rw [he,poiss_alg hr h hp] at hs
  convert hs using 1
  funext k
  rw [hwk,hw]
  split
  · subst k; norm_num
  · ring
  rfl

def mix (S : Finset ℕ) (A θ : ℕ → ℝ) (k : ℕ) : ℂ :=
  ∑ p ∈ S, (A p:ℂ) * cis k (θ p)
def pure (R : ℝ) (S : Finset ℕ) (A θ : ℕ → ℝ) (k : ℕ) : ℝ :=
  hw k * Complex.normSq (mix S A θ k) / R^2
def edges (S : Finset ℕ) := (S ×ˢ S).filter fun p => p.1 < p.2
def diag (R : ℝ) (S : Finset ℕ) (A : ℕ → ℝ) := (∑ p ∈ S, A p ^ 2) / R
def off (R : ℝ) (S : Finset ℕ) (A θ : ℕ → ℝ) (f : ℝ → ℝ) :=
  (∑ p ∈ edges S, A p.1*A p.2*f (chord R (θ p.2-θ p.1))) / R

lemma pure_nn (R : ℝ) (S : Finset ℕ) (A θ : ℕ → ℝ) (k : ℕ) :
    0 ≤ pure R S A θ k :=
  div_nonneg (mul_nonneg (by unfold hw; split <;> norm_num) (Complex.normSq_nonneg _)) (sq_nonneg _)

lemma gram_mix (S : Finset ℕ) (A θ : ℕ → ℝ) (k : ℕ) :
    Complex.normSq (mix S A θ k) =
      ∑ p ∈ S, ∑ q ∈ S, A p * A q * cos (k*(θ q-θ p)) := by
  rw [← Complex.ofReal_re (Complex.normSq _),Complex.normSq_eq_conj_mul_self]
  unfold mix
  rw [map_sum,sum_mul_sum]
  simp only [Complex.re_sum]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  rw [map_mul,Complex.conj_ofReal,mul_mul_mul_comm,← Complex.ofReal_mul,
    mul_comm (conj _),cis_pair,Complex.re_ofReal_mul,cis_re]

set_option maxHeartbeats 1000000 in
lemma half_sq (S : Finset ℕ) (f : ℕ → ℕ → ℝ) (hf : ∀ p q, f p q = f q p) :
    (∑ p ∈ S, ∑ q ∈ S, f p q) = (∑ p ∈ S, f p p) +
      2*(∑ pq ∈ edges S, f pq.1 pq.2) := by
  let F := fun p q => if p < q then f p q else 0
  have e : (∑ pq ∈ edges S, f pq.1 pq.2) = ∑ p ∈ S, ∑ q ∈ S, F p q := by
    rw [edges,sum_filter,sum_product]
  rw [e,two_mul]
  have h : (∑ p ∈ S, ∑ q ∈ S, F q p) = ∑ p ∈ S, ∑ q ∈ S, F p q := sum_comm
  conv_rhs => rhs; rhs; rw [← h]
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  have hd : f p p = ∑ q ∈ S, if p = q then f p p else 0 := by simp [hp]
  rw [hd,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  rcases lt_trichotomy p q with h|rfl|h
  · simp [F,h,h.ne,not_lt.mpr h.le]
  · simp [F]
  · simp [F,h,h.ne',not_lt.mpr h.le,hf q p]

set_option maxHeartbeats 1000000 in
lemma pure_sum {R z : ℝ} (hr : 0 < R) (hz : 0 < z)
    (S : Finset ℕ) (A θ : ℕ → ℝ) :
    HasSum (fun k : ℕ => pure R S A θ k * exp (-(z*k/R)))
      (diag R S A * pk R z 0 / 2 + off R S A θ (pk R z)) := by
  let f (p q : ℕ) := A p * A q * pk R z (chord R (θ q-θ p))
  have h (p q : ℕ) : HasSum
      (fun k : ℕ => hw k * (A p * A q * cos (k*(θ q-θ p))) / R^2 * exp (-(z*k/R)))
      (f p q / (2*R)) := by
    convert (poisson hr hz (θ q-θ p)).mul_left (A p * A q / R^2) using 1
    · ext; ring
    · unfold f; field_simp
  have symm (p q : ℕ) : f p q = f q p := by
    unfold f pk chord
    rw [show θ p - θ q = -(θ q - θ p) by ring]
    rw [neg_div,sin_neg]
    ring
  have h' := hasSum_sum (s := S) fun p _ => hasSum_sum (s := S) fun q _ => h p q
  convert h' using 1
  · funext k
    simp only [pure,gram_mix,mul_sum,sum_div,sum_mul]
  · simp only [← sum_div]
    rw [half_sq S f symm]
    have hd (p : ℕ) : f p p = A p ^ 2 * pk R z 0 := by simp [f,chord,sq]
    simp_rw [hd]
    rw [← sum_mul,diag,off]
    unfold f
    field_simp
    <;> ring

lemma spectral_id {R z : ℝ} (hr : 0 < R) (hz : 0 < z) (S : Finset ℕ) (A θ : ℕ → ℝ) :
    spectral R (pure R S A θ) z = diag R S A * pk R z 0 / 2 + off R S A θ (pk R z) :=
  (pure_sum hr hz S A θ).tsum_eq

def dec (R z : ℝ) := R*(1-damping R z)
def num (R z : ℝ) := R*(1-damping R z ^ 2)
def leftRatio (R z : ℝ) := num R z * z^2 / (2*z*dec R z ^ 2)
def rightRatio (R z : ℝ) := num R z / (2*z*damping R z)
def lo (R z : ℝ) := min (leftRatio R z) (rightRatio R z)
def hi (R z : ℝ) := max (leftRatio R z) (rightRatio R z)

lemma damp_limit (z : ℝ) : Tendsto (fun R => damping R z) atTop (𝓝 1) := by
  simpa [damping,Function.comp_def] using tendsto_exp_nhds_zero_nhds_one.comp
    (tendsto_const_nhds (x := z) |>.div_atTop (tendsto_id (α := ℝ)) |>.neg)

set_option maxHeartbeats 1000000 in
lemma dec_limit {z : ℝ} (hz : 0 < z) : Tendsto (fun R => dec R z) atTop (𝓝 z) := by
  have h : Tendsto (fun R : ℝ => -(z/R)) atTop (𝓝[≠] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using ((tendsto_const_nhds (x := z)).div_atTop
        (tendsto_id (α := ℝ) (x := atTop))).neg
    · filter_upwards [eventually_gt_atTop 0] with R hr
      exact neg_ne_zero.mpr (div_ne_zero hz.ne' hr.ne')
  have e := (((hasDerivAt_exp 0).tendsto_slope_zero).comp h).const_mul z
  rw [exp_zero,mul_one] at e
  apply e.congr'
  filter_upwards [eventually_gt_atTop 0] with R hr
  simp only [Function.comp_apply,zero_add,smul_eq_mul,dec,damping,exp_zero]
  field_simp
  <;> ring

lemma num_limit {z : ℝ} (hz : 0 < z) : Tendsto (fun R => num R z) atTop (𝓝 (2*z)) := by
  have h := (dec_limit hz).mul ((damp_limit z).const_add 1)
  rw [show z*(1+1)=2*z by ring] at h
  apply h.congr
  intro R
  unfold dec num; ring

lemma ratio_limits {z : ℝ} (hz : 0 < z) :
    Tendsto (fun R => lo R z) atTop (𝓝 1) ∧ Tendsto (fun R => hi R z) atTop (𝓝 1) := by
  have h₁ : Tendsto (fun R => leftRatio R z) atTop (𝓝 1) := by
    have h := ((num_limit hz).mul_const (z^2)).div
      (((dec_limit hz).pow 2).const_mul (2*z)) (by positivity)
    rw [div_self (by positivity)] at h
    exact h
  have h₂ : Tendsto (fun R => rightRatio R z) atTop (𝓝 1) := by
    have h := (num_limit hz).div ((damp_limit z).const_mul (2*z)) (by positivity)
    rw [mul_one,div_self (by positivity)] at h
    exact h
  exact ⟨by simpa [lo] using h₁.min h₂,by simpa [hi] using h₁.max h₂⟩

set_option maxHeartbeats 1000000 in
lemma pk_sandwich {R z : ℝ} (hr : 0 < R) (hz : 0 < z) (s : ℝ) :
    lo R z * ck z s ≤ pk R z s ∧ pk R z s ≤ hi R z * ck z s := by
  have hd : 0 < damping R z := exp_pos _
  have ha : 0 < dec R z := mul_pos hr (sub_pos.mpr (damp_lt hr hz))
  have h₁ : lo R z * (2*z*dec R z ^ 2) ≤ num R z * z^2 :=
    (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  have h₂ : lo R z * (2*z*damping R z) ≤ num R z :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have h₃ : num R z * z^2 ≤ hi R z * (2*z*dec R z ^ 2) :=
    (div_le_iff₀ (by positivity)).mp (le_max_left _ _)
  have h₄ : num R z ≤ hi R z * (2*z*damping R z) :=
    (div_le_iff₀ (by positivity)).mp (le_max_right _ _)
  change _ * (2*z/(z^2+s^2)) ≤ num R z / (dec R z ^ 2 + damping R z*s^2) ∧
    num R z / (dec R z ^ 2 + damping R z*s^2) ≤ _ * (2*z/(z^2+s^2))
  rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),
    div_le_div_iff₀ (by positivity) (by positivity)]
  constructor
  · linarith only [h₁,mul_le_mul_of_nonneg_right h₂ (sq_nonneg s)]
  · linarith only [h₃,mul_le_mul_of_nonneg_right h₄ (sq_nonneg s)]

lemma off_le {R : ℝ} (hr : 0 < R) (S : Finset ℕ) {A : ℕ → ℝ} (ha : ∀ p ∈ S, 0 ≤ A p)
    (θ : ℕ → ℝ) {f g : ℝ → ℝ} (h : ∀ t, f t ≤ g t) :
    off R S A θ f ≤ off R S A θ g := by
  refine div_le_div_of_nonneg_right (sum_le_sum fun pq hpq => ?_) hr.le
  obtain ⟨hp,hq⟩ := mem_product.mp (mem_filter.mp hpq).1
  exact mul_le_mul_of_nonneg_left (h _) (mul_nonneg (ha _ hp) (ha _ hq))

lemma off_mul (R : ℝ) (S : Finset ℕ) (A θ : ℕ → ℝ) (c : ℝ) (f : ℝ → ℝ) :
    off R S A θ (fun t => c * f t) = c * off R S A θ f := by
  unfold off
  rw [← mul_div_assoc,mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma pk_at_zero {z : ℝ} (hz : 0 < z) :
    Tendsto (fun R => pk R z 0) atTop (𝓝 (2/z)) := by
  have h := (num_limit hz).div ((dec_limit hz).pow 2) (by positivity)
  rw [show 2*z/z^2=2/z by field_simp] at h
  simpa [num,dec,pk] using! h

section
set_option maxHeartbeats 1000000 in
lemma bracket_iff {f g l u : ℕ → ℝ} (hl : Tendsto l atTop (𝓝 1))
    (hu : Tendsto u atTop (𝓝 1))
    (he : ∀ᶠ n in atTop, l n * f n ≤ g n ∧ g n ≤ u n * f n) (A : ℝ) :
    Tendsto f atTop (𝓝 A) ↔ Tendsto g atTop (𝓝 A) := by
  constructor
  · intro h
    have h₁ := hl.mul h
    have h₂ := hu.mul h
    rw [one_mul] at h₁ h₂
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂
      (he.mono fun _ h => h.1) (he.mono fun _ h => h.2)
  · intro h
    have h₁ := h.div hu one_ne_zero
    have h₂ := h.div hl one_ne_zero
    rw [div_one] at h₁ h₂
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂ ?_ ?_
    · filter_upwards [he,hu.eventually (lt_mem_nhds zero_lt_one)] with n h hu'
      exact (div_le_iff₀ hu').mpr (by rw [mul_comm]; exact h.2)
    · filter_upwards [he,hl.eventually (lt_mem_nhds zero_lt_one)] with n h hl'
      exact (le_div_iff₀ hl').mpr (by rw [mul_comm]; exact h.1)

variable {R : ℕ → ℝ} {S : ℕ → Finset ℕ} {A θ : ℕ → ℕ → ℝ}

lemma kernel_equiv (hr : Tendsto R atTop atTop)
    (ha : ∀ᶠ n in atTop, ∀ p ∈ S n, 0 ≤ A n p)
    (θ : ℕ → ℕ → ℝ) {z : ℝ} (hz : 0 < z) (a : ℝ) :
    Tendsto (fun n => off (R n) (S n) (A n) (θ n) (ck z)) atTop (𝓝 a) ↔
    Tendsto (fun n => off (R n) (S n) (A n) (θ n) (pk (R n) z)) atTop (𝓝 a) := by
  apply bracket_iff (((ratio_limits hz).1).comp hr) (((ratio_limits hz).2).comp hr)
  filter_upwards [ha,hr.eventually_gt_atTop 0] with n hn hp
  simp only [Function.comp_apply, ← off_mul]
  exact ⟨off_le hp _ hn _ (fun s => (pk_sandwich hp hz s).1),
    off_le hp _ hn _ (fun s => (pk_sandwich hp hz s).2)⟩

set_option maxHeartbeats 1000000 in
lemma gram_equiv (hr : Tendsto R atTop atTop)
    (ha : ∀ᶠ n in atTop, ∀ p ∈ S n, 0 ≤ A n p) {b : ℝ}
    (hd : Tendsto (fun n => diag (R n) (S n) (A n)) atTop (𝓝 b))
    (θ : ℕ → ℕ → ℝ) {z : ℝ} (hz : 0 < z) (a : ℝ) :
    Tendsto (fun n => off (R n) (S n) (A n) (θ n) (ck z)) atTop (𝓝 a) ↔
    Tendsto (fun n => spectral (R n) (pure (R n) (S n) (A n) (θ n)) z)
      atTop (𝓝 (a+b/z)) := by
  rw [kernel_equiv hr ha θ hz]
  have hv := (hd.mul ((pk_at_zero hz).comp hr)).div_const 2
  rw [show b*(2/z)/2=b/z by ring] at hv
  constructor
  · intro h
    apply (h.add hv).congr'
    filter_upwards [hr.eventually_gt_atTop 0] with n hn
    simp only [Function.comp_apply,spectral_id hn hz,add_comm]
  · intro h
    have h' := h.sub hv
    rw [add_sub_cancel_right] at h'
    apply h'.congr'
    filter_upwards [hr.eventually_gt_atTop 0] with n hn
    simp [Function.comp_apply,spectral_id hn hz]

def Unif (f : ℕ → ℝ) := ∃ C : ℝ, ∀ᶠ n in atTop, f n ≤ C

lemma Unif.of_limit {f : ℕ → ℝ} {a : ℝ} (h : Tendsto f atTop (𝓝 a)) : Unif f :=
  ⟨a+1,h.eventually (ge_mem_nhds (lt_add_one _))⟩

set_option maxHeartbeats 1000000 in
lemma gram_admissible (hr : Tendsto R atTop atTop)
    (ha : ∀ᶠ n in atTop, ∀ p ∈ S n, 0 ≤ A n p) {b : ℝ}
    (hd : Tendsto (fun n => diag (R n) (S n) (A n)) atTop (𝓝 b))
    (h : ∀ z, 0 < z → Unif (fun n => off (R n) (S n) (A n) (θ n) (ck z))) :
    Admissible R (fun n => pure (R n) (S n) (A n) (θ n)) := by
  constructor
  · filter_upwards [hr.eventually_gt_atTop 0] with n hn
    exact ⟨hn,pure_nn _ _ _ _,fun z hz => (pure_sum hn hz _ _ _).summable⟩
  · intro z hz
    obtain ⟨c,hc⟩ := h z hz
    obtain ⟨d,he⟩ := Unif.of_limit ((hd.mul ((pk_at_zero hz).comp hr)).div_const 2)
    have hu := (ratio_limits hz).2.comp hr
    refine ⟨d + 2*|c|,?_⟩
    filter_upwards [hc,he,ha,hr.eventually_gt_atTop 0,hu.eventually (le_mem_nhds
      (by norm_num : (0:ℝ)<1)),hu.eventually (ge_mem_nhds (by norm_num : (1:ℝ)<2))]
      with n h₁ h₂ h₃ h₄ h₅ h₆
    rw [spectral_id h₄ hz]
    refine add_le_add h₂ ?_
    refine (off_le h₄ _ h₃ _ (fun s => (pk_sandwich h₄ hz s).2)).trans ?_
    rw [off_mul]
    exact (mul_le_mul_of_nonneg_left (h₁.trans (le_abs_self c)) h₅).trans
      (mul_le_mul_of_nonneg_right h₆ (abs_nonneg _))

lemma gram_criterion (hr : Tendsto R atTop atTop)
    (ha : ∀ᶠ n in atTop, ∀ p ∈ S n, 0 ≤ A n p) {a b : ℝ} (hp : 0 ≤ a) (hb : 0 ≤ b)
    (hd : Tendsto (fun n => diag (R n) (S n) (A n)) atTop (𝓝 b))
    (h : ∀ z, 0 < z → Unif (fun n => off (R n) (S n) (A n) (θ n) (ck z))) :
    (∀ l, 0 < l → Tendsto (fun n => freqPart (R n) (pure (R n) (S n) (A n) (θ n)) l)
      atTop (𝓝 (a+b*l))) ↔
    (∀ z, 0 < z → Tendsto (fun n => off (R n) (S n) (A n) (θ n) (ck z)) atTop (𝓝 a)) := by
  have hm := gram_admissible hr ha hd h
  exact ⟨fun e _ hz => (gram_equiv hr ha hd θ hz a).mpr (abelian hm e hz),
    fun e _ hl => tauberian hm hp hb (fun z hz => (gram_equiv hr ha hd θ hz a).mp (e z hz)) hl⟩
end

def b := log 2
def g (v : ℝ) := sinh (max (b - |v|) 0)
def ig := (15/16:ℝ) - b
def coeff (k : ℕ) := ∫ v : ℝ in Set.Icc (-b) b, (g v:ℂ) *
  Complex.exp (((1/2:ℂ) - (k:ℂ)*Complex.I)*(v:ℂ))
def bell (v : ℝ) := exp (v/2)*g v
def G (v : ℝ) := exp v * g v ^ 2
def mass := ∫ v : ℝ in Set.Icc (-b) b, G v

set_option maxHeartbeats 1000000 in
lemma bpos : 0 < b := log_pos (by norm_num)
lemma blt : b < 1 := log_two_lt_d9.trans (by norm_num)
lemma igpos : 0 < ig := sub_pos.mpr (log_two_lt_d9.trans (by norm_num))
lemma gcts : Continuous g := by unfold g; fun_prop
lemma gnn (v : ℝ) : 0 ≤ g v := sinh_nonneg_iff.mpr (le_max_right _ _)
lemma gout {v : ℝ} (h : b ≤ |v|) : g v = 0 := by
  simp [g,max_eq_right (sub_nonpos.mpr h)]
lemma bects : Continuous bell := (by fun_prop : Continuous (fun v : ℝ => exp (v/2))).mul gcts
lemma Gcts : Continuous G := continuous_exp.mul (gcts.pow 2)
lemma Gsq (v : ℝ) : G v = bell v ^ 2 := by
  rw [G,bell,mul_pow,← exp_nat_mul]; push_cast; ring_nf
lemma mass_nn : 0 ≤ mass :=
  setIntegral_nonneg measurableSet_Icc (fun v _ => mul_nonneg (exp_pos v).le (sq_nonneg _))

set_option maxHeartbeats 1000000 in
lemma ig_integral : (∫ x in Set.Icc (-b) b, g x ^ 2) = ig := by
  have hb := bpos
  have h := (show Continuous (fun x => g x ^ 2) from gcts.pow 2).intervalIntegrable (μ := volume)
  have hi : (∫ x in (0:ℝ)..b, sinh x ^ 2) = 15/32 - b/2 := by
    have hd : ∀ x ∈ Set.uIcc (0:ℝ) b,
        HasDerivAt (fun y : ℝ => sinh (2*y)/4-y/2) (sinh x ^ 2) x := by
      intro x _
      convert ((((hasDerivAt_id' x).const_mul 2).sinh.div_const 4).sub
        ((hasDerivAt_id' x).div_const 2)) using 1
      rw [cosh_two_mul]; linarith [sinh_sq x]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by
      apply Continuous.intervalIntegrable; fun_prop)]
    simp only [b,sinh_two_mul,sinh_log (by norm_num : (0:ℝ)<2),
      cosh_log (by norm_num : (0:ℝ)<2)]
    norm_num
  have hf : (∫ x in (0:ℝ)..b, g x ^ 2) = 15/32 - b/2 := by
    calc
      _ = ∫ x in (0:ℝ)..b, sinh (b-x)^2 := by
        apply intervalIntegral.integral_congr
        rw [Set.uIcc_of_le hb.le]
        intro x hx
        simp [g,abs_of_nonneg hx.1,max_eq_left (sub_nonneg.mpr hx.2)]
      _ = _ := by
        simpa using (intervalIntegral.integral_comp_sub_left (a:=0) (b:=b)
          (fun x => sinh x ^ 2) b).trans (by simpa using hi)
  have hr : (∫ x in -b..(0:ℝ), g x ^ 2) = 15/32 - b/2 := by
    simpa [g] using (intervalIntegral.integral_comp_neg (a:=0) (b:=b)
      (fun x => g x ^ 2)).symm.trans (by simpa [g] using hf)
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by linarith : -b ≤ b),
    ← intervalIntegral.integral_add_adjacent_intervals (h (-b) 0) (h 0 b),hr,hf,ig]
  ring

lemma b_outside {v : ℝ} (h : v ∉ Set.Icc (-b) b) : g v = 0 :=
  gout (le_of_not_gt fun h' => h ⟨(abs_lt.mp h').1.le,(abs_lt.mp h').2.le⟩)

def harm (k : ℤ) := ∫ v : ℝ, (bell v:ℂ)*Complex.exp (-(k:ℂ)*Complex.I*(v:ℂ))

lemma coeff_harm (k : ℕ) : coeff k = harm k := by
  rw [coeff,setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx => by simp [b_outside hx]),harm]
  apply integral_congr_ae
  filter_upwards with x
  rw [bell,Complex.ofReal_mul,Complex.ofReal_exp]
  push_cast
  rw [show ((1:ℂ)/2-k*Complex.I)*(x:ℂ)=x/2+(-(k:ℂ)*Complex.I*(x:ℂ)) by ring,Complex.exp_add]
  ring

lemma coeff_ne : coeff 0 ≠ 0 := by
  have ht := bpos
  have hp : 0 < ∫ x in -b..b, bell x := by
    apply intervalIntegral.integral_pos (by linarith) bects.continuousOn
      (fun x _ => mul_nonneg (exp_pos _).le (gnn x))
    refine ⟨0,⟨by linarith,ht.le⟩,?_⟩
    simpa [bell,g,max_eq_left ht.le] using (sinh_pos_iff.mpr ht)
  rw [intervalIntegral.integral_of_le (by linarith : -b ≤ b),← integral_Icc_eq_integral_Ioc,
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by simp [bell,b_outside hx])] at hp
  simpa [coeff_harm,harm,integral_complex_ofReal] using hp.ne'

lemma harm_neg (k : ℤ) : harm (-k) = conj (harm k) := by
  unfold harm
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards with x
  rw [map_mul,Complex.conj_ofReal,← Complex.exp_conj]
  simp

lemma pi_interval {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (h : ∀ v, g v = 0 → f v = 0) :
    (∫ x in -π..π, f x) = ∫ x : ℝ, f x := by
  rw [intervalIntegral.integral_of_le (by linarith [pi_pos] : -π ≤ π),
    ← integral_Icc_eq_integral_Ioc]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
    h x (b_outside fun e => hx ⟨by linarith [e.1,blt,pi_gt_three],
      by linarith [e.2,blt,pi_gt_three]⟩)

set_option maxHeartbeats 1000000 in
lemma harm_fourier (k : ℤ) (hp : -π < π) :
    (2*π) • fourierCoeffOn hp (fun x => (bell x:ℂ)) k = harm k := by
  rw [fourierCoeffOn_eq_integral,smul_smul,
    show 2*π*(1/(π - -π)) = 1 by field_simp; ring,one_smul,pi_interval
      (fun x hx => by simp [bell,hx]),harm]
  apply integral_congr_ae
  filter_upwards with x
  rw [smul_eq_mul,mul_comm,fourier_coe_apply]
  push_cast
  congr 2
  have hz : (π:ℂ) ≠ 0 := by exact_mod_cast pi_pos.ne'
  field_simp
  ring

set_option maxHeartbeats 1000000 in
lemma harm_parseval : HasSum (fun k : ℤ => ‖harm k‖ ^ 2) (2*π*mass) := by
  have hp : -π < π := by linarith [pi_pos]
  have hc : Continuous (fun x => (bell x:ℂ)) := Complex.continuous_ofReal.comp bects
  have h₂ : MemLp (fun x => (bell x:ℂ)) 2 (volume.restrict (Set.Ioc (-π) π)) := by
    rw [memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable]
    exact (hc.norm.pow 2).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hm : (∫ x in -π..π, ‖(bell x:ℂ)‖ ^ 2) = mass := by
    rw [pi_interval (fun v hv => by simp [bell,hv]),mass,
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [G,b_outside hx])]
    simp [Gsq,Complex.norm_real]
  have hh := (hasSum_sq_fourierCoeffOn hp h₂).mul_left ((2*π)^2)
  rw [hm, smul_eq_mul,show (2*π)^2*((π - -π)⁻¹*mass) = 2*π*mass by field_simp; ring] at hh
  refine hh.congr_fun (fun k => ?_)
  rw [← harm_fourier k hp,norm_smul,mul_pow,Real.norm_of_nonneg (by positivity)]

lemma coeff_parseval : HasSum (fun k : ℕ => hw k * Complex.normSq (coeff k)) (π*mass) := by
  have h := (harm_parseval.nat_add_neg.sub (hasSum_ite_eq (0:ℕ) (‖harm 0‖^2))).div_const 2
  rw [show (2*π*mass + ‖harm 0‖^2 - ‖harm 0‖^2)/2 = π*mass by ring] at h
  refine h.congr_fun fun k => ?_
  rw [coeff_harm,Complex.normSq_eq_norm_sq,harm_neg,RCLike.norm_conj,hw]
  split_ifs with e
  · subst k; norm_num; ring
  · ring

section Move
variable {r : ℕ → ℝ} {u f : ℕ → ℕ → ℝ} {l : ℝ}

lemma Admissible.part (ha : Admissible r u) (hl : 0 < l) :
    Unif (fun n => freqPart (r n) (u n) l) := by
  obtain ⟨C,hC⟩ := ha.2 (1/2) (by norm_num)
  refine ⟨C * exp ((-1/2)*l) / exp (-l),?_⟩
  filter_upwards [ha.1,hC] with n hn hc
  have hb := step_bound hn.1 (by norm_num : (0:ℝ)<1) hn.2.1
    (hn.2.2 _ (by norm_num)) hl
  rw [div_one,Real.norm_eq_abs] at hb
  exact (le_div_iff₀ (exp_pos _)).mpr ((le_abs_self _).trans
    (hb.trans (mul_le_mul_of_nonneg_right hc (exp_pos _).le)))

lemma freq_sum {v : ℕ → ℝ} {L : ℝ} (hv : HasSum v L)
    (hr : Tendsto r atTop atTop) (hl : 0 < l) :
    Tendsto (fun n => freqPart (r n) v l) atTop (𝓝 L) :=
  hv.tendsto_sum_nat.comp (tendsto_atTop_mono (f := fun n => ⌊l*r n⌋₊)
    (fun n => Nat.le_succ _) (tendsto_nat_floor_atTop.comp (hr.const_mul_atTop hl)))

set_option maxHeartbeats 1000000 in
lemma small_mass (ha : Admissible r u) (hl : 0 < l)
    (hf : ∀ k, Tendsto (fun n => f n k) atTop (𝓝 0))
    (he : ∀ d, 0 < d → ∃ w : ℕ → ℝ, Summable w ∧
      ∀ᶠ n in atTop, ∀ k, |f n k| ≤ d*u n k + w k) :
    Tendsto (fun n => freqPart (r n) (f n) l) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := ha.part hl
  rw [Metric.tendsto_nhds]
  intro ε hε
  let d := ε / 2 / (|C|+1)
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨w,hw,he⟩ := he d hd
  let rem (n k : ℕ) := max (|f n k| - d*u n k) 0
  have hr (n k : ℕ) : 0 ≤ rem n k := le_max_right _ _
  have hrw : ∀ᶠ n in atTop, ∀ k, ‖rem n k‖ ≤ |w k| := by
    filter_upwards [he] with n hn k
    rw [Real.norm_of_nonneg (hr _ _)]
    exact max_le ((sub_le_iff_le_add'.mpr (hn k)).trans (le_abs_self _)) (abs_nonneg _)
  have ht (k) : Tendsto (fun n => rem n k) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall (fun n => hr n k)) ?_ (by simpa using (hf k).abs)
    filter_upwards [ha.1] with n hn
    exact max_le (sub_le_self _ (mul_nonneg hd.le (hn.2.1 k))) (abs_nonneg _)
  have hh := tendsto_tsum_of_dominated_convergence hw.abs ht hrw
  simp only [tsum_zero] at hh
  filter_upwards [hh.eventually (gt_mem_nhds (half_pos hε)),hrw,hC] with n hn hrw hc
  have hs := hw.abs.of_norm_bounded hrw
  rw [Real.dist_eq,sub_zero]
  unfold freqPart
  refine (abs_sum_le_sum_abs _ _).trans_lt ?_
  refine (sum_le_sum (g := fun k => d*u n k + rem n k)
    (fun i _ => sub_le_iff_le_add'.mp (le_max_left _ _))).trans_lt ?_
  rw [sum_add_distrib,← mul_sum]
  refine lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_left hc hd.le)
    (hs.sum_le_tsum _ (fun k _ => hr n k))) ?_
  have hm : d*C ≤ ε/2 := by
    rw [show d*C = ε/2*C/(|C|+1) by unfold d; ring,div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (by linarith [le_abs_self C]) (half_pos hε).le
  linarith
end Move

def powFreq (U : ℕ → ℂ) (k : ℕ) := hw k * Complex.normSq (U k)
def centered (U : ℕ → ℂ) (k : ℕ) := U k - U 0 / coeff 0 * coeff k
def loss (U : ℕ → ℂ) (k : ℕ) := powFreq U k - powFreq (centered U) k

lemma loss_bd {d : ℝ} (hd : 0 < d) (x y : ℂ) :
    |Complex.normSq x - Complex.normSq (x-y)| ≤
      d*Complex.normSq x + (1 + d⁻¹)*Complex.normSq y := by
  have hp := Complex.abs_re_le_norm (x*conj y)
  rw [norm_mul,RCLike.norm_conj] at hp
  rw [Complex.normSq_sub,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq]
  have hh : 2*‖x‖*‖y‖ ≤ d * ‖x‖^2 + d⁻¹ * ‖y‖^2 := by
    apply le_of_mul_le_mul_left _ hd
    rw [mul_add,← mul_assoc d d⁻¹,mul_inv_cancel₀ hd.ne']
    nlinarith [sq_nonneg (d*‖x‖ - ‖y‖)]
  exact abs_le.mpr ⟨by linarith [(abs_le.mp hp).1],by linarith [(abs_le.mp hp).2,sq_nonneg ‖y‖]⟩

lemma hw_nn (k : ℕ) : 0 ≤ hw k := by unfold hw; split <;> norm_num

set_option maxHeartbeats 1000000 in
lemma loss_est {d B a : ℝ} (hd : 0 < d) (ha : 0 ≤ a) {U : ℕ → ℂ}
    (hu : Complex.normSq (U 0 / coeff 0) ≤ B) (k : ℕ) :
    |loss U k - a * powFreq coeff k| ≤
      d*powFreq U k + ((1+d⁻¹)*B+a)*powFreq coeff k := by
  have hw := hw_nn k
  have hk := Complex.normSq_nonneg (coeff k)
  have hh := loss_bd hd (U k) (U 0 / coeff 0 * coeff k)
  rw [Complex.normSq_mul] at hh
  unfold loss powFreq centered
  rw [← mul_sub]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg hw,abs_of_nonneg (mul_nonneg ha (mul_nonneg hw hk))]
  refine (add_le_add_left (mul_le_mul_of_nonneg_left hh hw) _).trans ?_
  have he := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu hk)
    (mul_nonneg hw (show 0 ≤ 1+d⁻¹ by positivity))
  linarith

lemma pow_limit {U : ℕ → ℕ → ℂ} {y : ℂ} {k : ℕ}
    (h : Tendsto (fun n => U n k) atTop (𝓝 y)) :
    Tendsto (fun n => powFreq (U n) k) atTop (𝓝 (hw k * Complex.normSq y)) :=
  (Complex.continuous_normSq.continuousAt.tendsto.comp h).const_mul _

set_option maxHeartbeats 1000000 in
lemma loss_total {U : ℕ → ℕ → ℂ} {r : ℕ → ℝ} {a l : ℝ} (ha : 0 ≤ a) (hl : 0 < l)
    (hr : Tendsto r atTop atTop) (hu : Admissible r (fun n => powFreq (U n)))
    (hm : ∀ k, Tendsto (fun n => U n k) atTop (𝓝 ((√a:ℂ)*coeff k))) :
    Tendsto (fun n => freqPart (r n) (loss (U n)) l) atTop (𝓝 (a*(π*mass))) := by
  have hc := (hm 0).div_const (coeff 0)
  rw [mul_div_cancel_right₀ _ coeff_ne] at hc
  have hb := Complex.continuous_normSq.continuousAt.tendsto.comp hc
  obtain ⟨B,hB⟩ := Unif.of_limit hb
  have hf (k) : Tendsto (fun n => loss (U n) k - a * powFreq coeff k) atTop (𝓝 0) := by
    have hx : Tendsto (fun n => centered (U n) k) atTop (𝓝 (0:ℂ)) := by
      simpa only [sub_self,centered] using (hm k).sub (hc.mul_const (coeff k))
    have hy := ((pow_limit (U:=U) (k:=k) (hm k)).sub
      (pow_limit (U:=fun n => centered (U n)) (k:=k) hx)).sub_const (a*powFreq coeff k)
    rw [Complex.normSq_mul,Complex.normSq_ofReal,mul_self_sqrt ha,map_zero,
      mul_zero,sub_zero,show hw k * (a*Complex.normSq (coeff k)) - a*powFreq coeff k = 0 by
        unfold powFreq; ring] at hy
    exact hy
  have h := small_mass hu hl hf (fun d hd => ⟨_,coeff_parseval.summable.mul_left
    ((1+d⁻¹)*B+a),hB.mono fun _ h _ => loss_est hd ha h _⟩)
  have hz := h.add (freq_sum (coeff_parseval.mul_left a) hr hl)
  simpa only [freqPart,sum_sub_distrib,sub_add_cancel,zero_add,powFreq] using hz

def raw (R : ℝ) (S : Finset ℕ) (A θ : ℕ → ℝ) (k : ℕ) : ℂ := mix S A θ k / (R:ℂ)

lemma power_raw (R : ℝ) (S : Finset ℕ) (A θ : ℕ → ℝ) :
    powFreq (raw R S A θ) = pure R S A θ := by
  funext k
  rw [powFreq,raw,pure,Complex.normSq_div,Complex.normSq_ofReal,pow_two,mul_div_assoc]

lemma freq_center {U : ℕ → ℕ → ℂ} {r : ℕ → ℝ} {a l I : ℝ} (ha : 0 ≤ a) (hl : 0 < l)
    (hr : Tendsto r atTop atTop) (hu : Admissible r (fun n => powFreq (U n)))
    (hm : ∀ k, Tendsto (fun n => U n k) atTop (𝓝 ((√a:ℂ)*coeff k))) :
    Tendsto (fun n => freqPart (r n) (powFreq (centered (U n))) l) atTop (𝓝 I) ↔
    Tendsto (fun n => freqPart (r n) (powFreq (U n)) l) atTop (𝓝 (a*(π*mass)+I)) := by
  have h := loss_total ha hl hr hu hm
  constructor
  · intro he
    simpa only [freqPart,loss,sum_sub_distrib,sub_add_cancel] using h.add he
  · intro he
    simpa only [freqPart,loss,sum_sub_distrib,sub_sub_cancel,add_sub_cancel_left] using he.sub h

end
end PairScale
