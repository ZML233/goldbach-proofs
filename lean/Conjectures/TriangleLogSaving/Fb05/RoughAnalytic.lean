import Conjectures.TriangleLogSaving.Fb05.Model
import Conjectures.TriangleLogSaving.Fb13.Harmonic
import Conjectures.TriangleLogSaving.Fb13.Major
import Conjectures.TriangleLogSaving.Fb13.Minor
import Conjectures.TriangleLogSaving.Fb13.Smooth

noncomputable section
namespace Band
open Finset Filter
open scoped Classical Topology
open Real (log)

private lemma rn_top : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop

private lemma log_top : Tendsto (fun n : ℕ => log n) atTop atTop :=
  Real.tendsto_log_atTop.comp rn_top

private abbrev LogRate (f : ℕ → ℕ) (a : ℝ) :=
  Tendsto (fun n => log (f n) / log n) atTop (𝓝 a)

private lemma rate_top {f : ℕ → ℕ} {a : ℝ} (h : LogRate f a) (ha : 0 < a) :
    Tendsto f atTop atTop := by
  have ht : Tendsto (fun n => log (f n)) atTop atTop := by
    refine (h.pos_mul_atTop ha log_top).congr' ?_
    filter_upwards [log_top.eventually (eventually_gt_atTop 0)] with n hn
    exact div_mul_cancel₀ _ hn.ne'
  exact tendsto_natCast_atTop_iff.mp (tendsto_atTop_mono
    (fun n => Real.log_le_self (Nat.cast_nonneg (f n))) ht)

private lemma rate_le {f g : ℕ → ℕ} {a b : ℝ}
    (hf : LogRate f a) (hg : LogRate g b) (ha : 0 < a) (hab : a < b) :
    ∀ᶠ n in atTop, f n ≤ g n := by
  have ht := (hg.sub hf).eventually_const_lt (sub_pos.mpr hab)
  filter_upwards [ht, log_top.eventually (eventually_gt_atTop 0),
    (rate_top hf ha).eventually (eventually_gt_atTop 0),
    (rate_top hg (ha.trans hab)).eventually (eventually_gt_atTop 0)] with n h hL hu hv
  rw [← sub_div] at h
  have hlog := sub_pos.mp ((div_pos_iff_of_pos_right hL).mp h)
  exact Nat.cast_le.mp ((Real.log_le_log_iff (by positivity) (by positivity)).mp hlog.le)

private lemma rate_power {f : ℕ → ℕ} {a : ℝ} (h : LogRate f a) (k : ℕ) :
    LogRate (fun n => f n ^ k) (k * a) := by
  refine (h.const_mul (k:ℝ)).congr' ?_
  filter_upwards with n
  rw [Nat.cast_pow, Real.log_pow, mul_div_assoc]

private lemma rate_const_mul {f : ℕ → ℕ} {a : ℝ} (h : LogRate f a)
    (ha : 0 < a) (k : ℕ) (hk : 0 < k) : LogRate (fun n => k * f n) a := by
  have ht := ((tendsto_const_nhds (x := log k)).div_atTop log_top).add h
  rw [zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [(rate_top h ha).eventually (eventually_gt_atTop 0)] with n hn
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity), add_div]

private lemma rate_id : LogRate id 1 := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [log_top.eventually (eventually_gt_atTop 0)] with n hn
  exact (div_self hn.ne').symm

private lemma root_log_bounds {p k n : ℕ} (hk : 0 < k) (hn : 0 < n) :
    (p:ℝ) / k * log n ≤ log (Nat.nthRoot k (n^p) + 1 : ℕ) ∧
    log (Nat.nthRoot k (n^p)) ≤ p / (k:ℝ) * log n ∧
    log (Nat.nthRoot k (n^p) + 1 : ℕ) ≤ log 2 + log (Nat.nthRoot k (n^p)) := by
  let u := Nat.nthRoot k (n^p)
  have hu : 1 ≤ u := (Nat.le_nthRoot_iff hk.ne').mpr (by rw [one_pow]; exact pow_pos hn _)
  have hlo : (u:ℝ)^k ≤ (n:ℝ)^p := by exact_mod_cast Nat.pow_nthRoot_le (a := n^p) (.inl hk.ne')
  have hhi : (n:ℝ)^p < ((u+1:ℕ):ℝ)^k := by exact_mod_cast Nat.lt_pow_nthRoot_add_one hk.ne' (n^p)
  have hl := Real.log_le_log (by positivity) hlo
  have hh := Real.log_le_log (by positivity) hhi.le
  rw [Real.log_pow, Real.log_pow] at hl hh
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hu' : (0:ℝ) < u := by exact_mod_cast hu
  refine ⟨?_, ?_, ?_⟩
  · rw [div_mul_eq_mul_div, div_le_iff₀ hk', mul_comm _ (k:ℝ)]
    exact hh
  · rw [div_mul_eq_mul_div, le_div_iff₀ hk', mul_comm _ (k:ℝ)]
    exact hl
  · change log ((u+1:ℕ):ℝ) ≤ log 2 + log u
    rw [← Real.log_mul (by norm_num) hu'.ne']
    apply Real.log_le_log (by positivity)
    exact_mod_cast (show u+1 ≤ 2*u by omega)

private lemma root_rates {k : ℕ} (hk : 0 < k) (p : ℕ) :
    LogRate (fun n => Nat.nthRoot k (n^p) + 1) ((p:ℝ)/k) ∧
    LogRate (fun n => Nat.nthRoot k (n^p)) ((p:ℝ)/k) := by
  have hz := (tendsto_const_nhds (x := log 2)).div_atTop log_top
  have hlo := hz.const_sub ((p:ℝ)/k)
  have hhi := hz.add_const ((p:ℝ)/k)
  rw [sub_zero] at hlo
  rw [zero_add] at hhi
  have hb : ∀ᶠ n : ℕ in atTop,
      (p:ℝ)/k ≤ log (Nat.nthRoot k (n^p) + 1 : ℕ)/log n ∧
      log (Nat.nthRoot k (n^p))/log n ≤ (p:ℝ)/k ∧
      log (Nat.nthRoot k (n^p) + 1 : ℕ)/log n ≤
        log 2/log n + log (Nat.nthRoot k (n^p))/log n := by
    filter_upwards [eventually_gt_atTop 0,
      log_top.eventually (eventually_gt_atTop 0)] with n hn hL
    rw [le_div_iff₀ hL, div_le_iff₀ hL, ← add_div, div_le_div_iff_of_pos_right hL]
    exact root_log_bounds hk hn
  refine ⟨tendsto_const_nhds.squeeze' hhi (hb.mono fun _ h => h.1) ?_,
    hlo.squeeze' tendsto_const_nhds ?_ (hb.mono fun _ h => h.2.1)⟩
  · filter_upwards [hb] with n h
    exact h.2.2.trans (add_le_add_right h.2.1 _)
  · filter_upwards [hb] with n h
    exact sub_le_iff_le_add'.mpr (h.1.trans h.2.2)

private lemma rateA : LogRate A (1/3) := by
  unfold A
  simpa only [pow_one, Nat.cast_one, Nat.cast_ofNat] using (root_rates (k := 3) (by decide) 1).1

private lemma rateB : LogRate B (2/5) := by
  unfold B
  simpa only [Nat.cast_ofNat] using (root_rates (k := 5) (by decide) 2).1

private lemma rateC : LogRate C (12/25) := by
  unfold C
  simpa only [Nat.cast_ofNat] using (root_rates (k := 25) (by decide) 12).1

private def harmonicBand (u v : ℕ) : ℝ := ∑ p ∈ (Icc u v).filter Nat.Prime, 1/(p:ℝ)

private lemma harmonic_limit {f g : ℕ → ℕ} {a b : ℝ} (hf : LogRate f a)
    (hg : LogRate g b) (ha : 0 < a) (hab : a < b) (hba : b < 6*a) :
    Tendsto (fun n => harmonicBand (f n) (g n)) atTop (𝓝 (log (b/a))) := by
  have hb := ha.trans hab
  have hft := rate_top hf ha
  have hgt := rate_top hg hb
  have hlf : Tendsto (fun n => log (f n)) atTop atTop := log_top.comp hft
  have hlg : Tendsto (fun n => log (g n)) atTop atTop := log_top.comp hgt
  have hmain : Tendsto (fun n => log (log (g n)) - log (log (f n))) atTop (𝓝 (log (b/a))) := by
    rw [Real.log_div hb.ne' ha.ne']
    refine ((hg.log hb.ne').sub (hf.log ha.ne')).congr' ?_
    filter_upwards [hlf.eventually (eventually_gt_atTop 0),
      hlg.eventually (eventually_gt_atTop 0), log_top.eventually (eventually_gt_atTop 0)]
      with n hu hv hn
    rw [Real.log_div hv.ne' hn.ne', Real.log_div hu.ne' hn.ne']
    ring
  have herr : Tendsto (fun n => 1 / log (f n)^2) atTop (𝓝 0) := by
    have ht := ((tendsto_const_nhds (x := 1)).div_atTop hlf).pow 2
    simpa only [div_pow, one_pow, zero_pow (by decide : 2 ≠ 0)] using ht
  have hz : Tendsto (fun n => harmonicBand (f n) (g n) -
      (log (log (g n)) - log (log (f n)))) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ herr
    have h6 := rate_le hg (rate_power hf 6) hb (by norm_num; exact hba)
    filter_upwards [hft.eventually FB.prime_harmonic, rate_le hf hg ha hab, h6] with n hn hu hv
    exact hn (g n) hu hv
  simpa only [sub_add_cancel, zero_add] using hz.add hmain

private def weightedBand (u v : ℕ) : ℝ := ∑ p ∈ (Ico u (v+1)).filter Nat.Prime, 1/((p:ℝ)-1)

private lemma weighted_bounds {u v : ℕ} (hu : 1 < u) : harmonicBand u v ≤ weightedBand u v ∧
    weightedBand u v ≤ (1 + 1/((u:ℝ)-1))*harmonicBand u v := by
  have he : Ico u (v+1) = Icc u v := by ext p; simp
  unfold weightedBand harmonicBand
  rw [he, mul_sum]
  constructor
  · apply sum_le_sum
    intro p hp
    have hp' : (1:ℝ) < p := by exact_mod_cast hu.trans_le (mem_Icc.mp (mem_filter.mp hp).1).1
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  apply sum_le_sum
  intro p hp
  have hp' : (u:ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hp).1).1
  have hu' : (1:ℝ) < u := by exact_mod_cast hu
  have h₁ : 0 < (p:ℝ)-1 := by linarith
  have h₂ : 0 < (p:ℝ) := by linarith
  calc
    _ = (1 + 1/((p:ℝ)-1)) * (1/(p:ℝ)) := by field_simp; ring
    _ ≤ _ := by
      gcongr

private lemma weighted_limit {f g : ℕ → ℕ} {a b : ℝ} (hf : LogRate f a)
    (hg : LogRate g b) (ha : 0 < a) (hab : a < b) (hba : b < 6*a) :
    Tendsto (fun n => weightedBand (f n) (g n)) atTop (𝓝 (log (b/a))) := by
  have hm := harmonic_limit hf hg ha hab hba
  have ht := rate_top hf ha
  have ht' : Tendsto (fun n => (f n:ℝ) - 1) atTop atTop := by
    simpa only [sub_eq_add_neg, Function.comp_apply] using
      tendsto_atTop_add_const_right atTop (-1:ℝ) (rn_top.comp ht)
  have hz := (tendsto_const_nhds (x := 1)).div_atTop ht'
  have hs := (hz.const_add 1).mul hm
  rw [add_zero, one_mul] at hs
  have hb := (ht.eventually (eventually_gt_atTop 1)).mono
    (fun n h => weighted_bounds (v := g n) h)
  exact hm.squeeze' hs (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2)

theorem offset_zero : Vanish offset := by
  have hb : LogRate (fun n => Nat.nthRoot 5 (n^2)) (2/5) := by
    simpa only [Nat.cast_ofNat] using (root_rates (k := 5) (by decide) 2).2
  have hc : LogRate (fun n => Nat.nthRoot 25 (n^12)) (12/25) := by
    simpa only [Nat.cast_ofNat] using (root_rates (k := 25) (by decide) 12).2
  have h₁ := weighted_limit rateA hb (by norm_num) (by norm_num) (by norm_num)
  have h₂ := weighted_limit rateB hc (by norm_num) (by norm_num) (by norm_num)
  have hz : Tendsto offset atTop (𝓝 0) := by
    have h := h₁.sub h₂
    rw [show (2/5:ℝ) / (1/3) = (12/25) / (2/5) by norm_num, sub_self] at h
    exact h
  intro ε hε
  exact (hz.abs.eventually_lt_const (by rwa [abs_zero] : |(0:ℝ)| < ε)).mono fun _ h => h.le

private lemma rate_square {f : ℕ → ℕ} {a : ℝ} (hf : LogRate f a)
    (ha : 0 < a) (ha' : a < 1/2) : ∀ᶠ n in atTop, 4 * f n ^ 2 ≤ n := by
  have ht := rate_const_mul (rate_power hf 2) (by positivity) 4 (by decide)
  exact rate_le ht rate_id (by positivity) (by norm_num; linarith)

private lemma quotient_log_bounds {n x c : ℕ}
    (hn : 0 < n) (hc : 0 < c) (hs : 4 * c ^ 2 ≤ n) (hxl : n ≤ 4*x) (hxu : x ≤ n) :
    log n - log 8 - log c ≤ log (x / c : ℕ) ∧
    log (x / c : ℕ) ≤ log n - log c := by
  have hmc : c ≤ x / c := (Nat.le_div_iff_mul_le hc).mpr (by rw [← pow_two]; omega)
  have hm := hc.trans_le hmc
  have hmu := (Nat.div_mul_le_self x c).trans hxu
  have hml : n ≤ 8 * ((x/c)*c) := by
    have h1 := Nat.lt_div_mul_add (a := x) hc
    have h2 : c ≤ x/c*c := Nat.le_mul_of_pos_left c hm
    omega
  have h₁ := Real.log_le_log (show 0 < (n:ℝ) by positivity)
    (show (n:ℝ) ≤ 8 * (((x/c:ℕ):ℝ) * c) by exact_mod_cast hml)
  have h₂ := Real.log_le_log (show 0 < ((x/c:ℕ):ℝ) * c by positivity)
    (show ((x/c:ℕ):ℝ) * c ≤ n by exact_mod_cast hmu)
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by positivity)] at h₁
  rw [Real.log_mul (by positivity) (by positivity)] at h₂
  constructor <;> linarith

private lemma rate_quotient {f x : ℕ → ℕ} {a : ℝ} (hf : LogRate f a)
    (ha : 0 < a) (ha' : a < 1/2) (hx : ∀ᶠ n in atTop, n ≤ 4*x n ∧ x n ≤ n) :
    LogRate (fun n => x n / f n) (1-a) := by
  have hz := (tendsto_const_nhds (x := log 8)).div_atTop log_top
  have hlo := (rate_id.sub hz).sub hf
  rw [sub_zero] at hlo
  have hb : ∀ᶠ n : ℕ in atTop,
      log n - log 8 - log (f n) ≤ log (x n / f n : ℕ) ∧
      log (x n / f n : ℕ) ≤ log n - log (f n) := by
    filter_upwards [eventually_gt_atTop 0, (rate_top hf ha).eventually (eventually_gt_atTop 0),
      rate_square hf ha ha', hx] with n hn hc hs h
    exact quotient_log_bounds hn hc hs h.1 h.2
  apply hlo.squeeze' (rate_id.sub hf)
  · filter_upwards [hb, log_top.eventually (eventually_gt_atTop 0)] with n h hL
    simpa only [sub_div, id_eq] using div_le_div_of_nonneg_right h.1 hL.le
  · filter_upwards [hb, log_top.eventually (eventually_gt_atTop 0)] with n h hL
    simpa only [sub_div, id_eq] using div_le_div_of_nonneg_right h.2 hL.le

private lemma coeff_limit {f x : ℕ → ℕ} {a : ℝ} (hf : LogRate f a)
    (ha : 1/3 ≤ a) (ha' : a < 1/2) (hx : ∀ᶠ n in atTop, n ≤ 4*x n ∧ x n ≤ n) :
    Tendsto (fun n => FB.coeff (f n) (x n)) atTop (𝓝 (log ((1-a)/a))) :=
  harmonic_limit hf (rate_quotient hf (by linarith) ha' hx)
    (by linarith) (by linarith) (by linarith)

private lemma coeff_order (c : ℕ) : Monotone (FB.coeff c) := by
  intro x y hxy
  refine sum_le_sum_of_subset_of_nonneg ?_ (by intros; positivity)
  exact filter_subset_filter _ (Icc_subset_Icc le_rfl (Nat.div_le_div_right hxy))

private def thetaSum (n : ℕ) := ∑ i ∈ Ioc 0 n, PF.theta i
private def primeBox (n : ℕ) := ∑ x ∈ box n, FB.primeInd x
private def thetaBox (n : ℕ) := ∑ x ∈ box n, PF.theta x

private lemma theta_sum_limit :
    Tendsto (fun n => thetaSum n / n) atTop (𝓝 1) := by
  have he : ∀ᶠ n : ℕ in atTop, |thetaSum n / n - 1| ≤ 1 / log n := by
    filter_upwards [PF.arc_sw 0 1, eventually_gt_atTop 0] with n hs hn
    have hcut : PF.cut n - 1 ≤ n := by
      rw [PF.cut, Nat.add_sub_cancel]
      exact (Nat.le_self_pow (by decide : 3 ≠ 0) _).trans (Nat.pow_nthRoot_le (.inl (by decide)))
    have ht := hs n 1 1 hcut le_rfl le_rfl (by simp) (Nat.coprime_one_right _)
    have h' : |thetaSum n - n| ≤ n / log n := by
      simpa only [Nat.modEq_one, ite_true, Nat.totient_one, Nat.cast_one, div_one, pow_one,
        thetaSum] using ht
    have hp : (0:ℝ) < n := by exact_mod_cast hn
    rw [← div_self hp.ne', ← sub_div, abs_div, abs_of_pos hp]
    calc
      _ ≤ ((n:ℝ) / log n) / n := div_le_div_of_nonneg_right h' hp.le
      _ = _ := by ring
  have hz : Tendsto (fun n => thetaSum n / n - 1) atTop (𝓝 0) :=
    (tendsto_zero_iff_abs_tendsto_zero _).mpr (squeeze_zero' (Eventually.of_forall fun _ =>
      abs_nonneg _) he (tendsto_const_nhds.div_atTop log_top))
  simpa only [sub_add_cancel, zero_add] using hz.add_const 1

private lemma theta_endpoint {f : ℕ → ℕ} {k : ℕ} (hk : 0 < k)
    (h : ∀ n, f n * k ≤ n ∧ n ≤ f n * k + k) :
    Tendsto (fun n => thetaSum (f n) / n) atTop (𝓝 (1/(k:ℝ))) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hv : Tendsto (fun n => (f n:ℝ) / n) atTop (𝓝 (1/(k:ℝ))) := by
    have hlo := ((tendsto_const_nhds (x := 1)).div_atTop rn_top).const_sub (1/(k:ℝ))
    rw [sub_zero] at hlo
    apply hlo.squeeze' tendsto_const_nhds
    · filter_upwards [rn_top.eventually (eventually_gt_atTop 0)] with n hn
      have hu : (n:ℝ) ≤ f n * (k:ℝ) + k := by exact_mod_cast (h n).2
      rw [sub_le_iff_le_add, ← add_div, div_le_div_iff₀ hk' hn, one_mul, add_mul, one_mul]
      exact hu
    · filter_upwards [rn_top.eventually (eventually_gt_atTop 0)] with n hn
      rw [div_le_div_iff₀ hn hk', one_mul]
      exact_mod_cast (h n).1
  have hf : Tendsto f atTop atTop := by
    refine tendsto_natCast_atTop_iff.mp ((hv.pos_mul_atTop (by positivity) rn_top).congr' ?_)
    filter_upwards [rn_top.eventually (eventually_gt_atTop 0)] with n hn
    exact div_mul_cancel₀ _ hn.ne'
  have hz := (theta_sum_limit.comp hf).mul hv
  rw [one_mul] at hz
  refine hz.congr' ?_
  filter_upwards [hf.eventually (eventually_gt_atTop 0)] with n hn
  rw [Function.comp_apply]
  field_simp

private lemma theta_box_limit : Tendsto (fun n => thetaBox n / n) atTop (𝓝 (1/4)) := by
  have hh := theta_endpoint (f := FB.hi) (k := 2) (by decide) (by intro n; unfold FB.hi; omega)
  have hl := theta_endpoint (f := FB.lo) (k := 4) (by decide) (by intro n; unfold FB.lo; omega)
  have ht := hh.sub hl
  rw [show 1/((2:ℕ):ℝ) - 1/((4:ℕ):ℝ) = 1/4 by norm_num] at ht
  refine ht.congr' ?_
  filter_upwards with n
  have ho : FB.lo n ≤ FB.hi n := by unfold FB.lo FB.hi; omega
  have hd : Disjoint (Ioc 0 (FB.lo n)) (Ioc (FB.lo n) (FB.hi n)) := by
    exact disjoint_left.mpr fun _ h₁ h₂ => (mem_Ioc.mp h₂).1.not_ge (mem_Ioc.mp h₁).2
  change (∑ i ∈ Ioc 0 (FB.hi n), PF.theta i) / n - _ =
    (∑ i ∈ Ioc (FB.lo n) (FB.hi n), PF.theta i) / n
  rw [← Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) ho, sum_union hd, add_div]
  unfold thetaSum
  ring

private lemma theta_box_bounds (n : ℕ) : primeBox n * (log n - log 4) ≤ thetaBox n ∧
    thetaBox n ≤ primeBox n * log n := by
  unfold primeBox thetaBox
  rw [sum_mul, sum_mul]
  have hb (x : ℕ) (hx : x ∈ box n) : FB.primeInd x * (log n - log 4) ≤ PF.theta x ∧
      PF.theta x ≤ FB.primeInd x * log n := by
    by_cases hp : Nat.Prime x
    · simp only [FB.primeInd, PF.theta, hp, ite_true, one_mul]
      obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hx
      have hn : 0 < n := by omega
      have hxp := hp.pos
      have hx' : (n:ℝ) ≤ 4*x := by exact_mod_cast (show n ≤ 4*x by omega)
      have hu : (x:ℝ) ≤ n := by exact_mod_cast (show x ≤ n by omega)
      have ht := Real.log_le_log (by positivity) hx'
      rw [Real.log_mul (by norm_num) (by positivity)] at ht
      exact ⟨by linarith, Real.log_le_log (by positivity) hu⟩
    simp [FB.primeInd, PF.theta, hp]
  exact ⟨sum_le_sum fun x h => (hb x h).1, sum_le_sum fun x h => (hb x h).2⟩

private lemma prime_box_limit : Tendsto (fun n => primeBox n / cap n) atTop (𝓝 1) := by
  have hv := ((tendsto_const_nhds (x := log 4)).div_atTop log_top).const_sub 1
  rw [sub_zero] at hv
  have ht := theta_box_limit.const_mul 4
  rw [show (4:ℝ)*(1/4) = 1 by norm_num] at ht
  have hu := ht.div hv one_ne_zero
  rw [div_one] at hu
  apply ht.squeeze' hu
  · filter_upwards [rn_top.eventually (eventually_gt_atTop 0)] with n hn
    rw [cap, div_div_eq_mul_div]
    calc
      _ = 4 * thetaBox n / n := by ring
      _ ≤ 4 * (primeBox n * log n) / n :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (theta_box_bounds n).2
          (by norm_num)) hn.le
      _ = _ := by ring
  · filter_upwards [rn_top.eventually (eventually_gt_atTop 0),
      log_top.eventually (eventually_gt_atTop 0), hv.eventually_const_lt zero_lt_one] with n hn hL hv'
    rw [Pi.div_apply, le_div_iff₀ hv', cap, div_div_eq_mul_div]
    calc
      _ = 4 * (primeBox n * (log n - log 4)) / n := by field_simp
      _ ≤ 4 * thetaBox n / n :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (theta_box_bounds n).1
          (by norm_num)) hn.le
      _ = _ := by ring

private def primeModel (n c : ℕ) := ∑ x ∈ box n, (1+FB.coeff c x)*FB.primeInd x

private lemma prime_model_bounds (n c : ℕ) :
    (1 + FB.coeff c (FB.lo n + 1))*primeBox n ≤ primeModel n c ∧
    primeModel n c ≤ (1 + FB.coeff c n)*primeBox n := by
  unfold primeModel primeBox
  rw [mul_sum, mul_sum]
  have hn (x : ℕ) : 0 ≤ FB.primeInd x := by unfold FB.primeInd; split <;> norm_num
  constructor
  · refine sum_le_sum fun x hx => mul_le_mul_of_nonneg_right ?_ (hn x)
    exact add_le_add_right (coeff_order c (mem_Ioc.mp hx).1) _
  refine sum_le_sum fun x hx => mul_le_mul_of_nonneg_right ?_ (hn x)
  have h : x ≤ n := by have := (mem_Ioc.mp hx).2; omega
  exact add_le_add_right (coeff_order c h) _

private lemma cap_positive : ∀ᶠ n : ℕ in atTop, 0 < cap n := by
  filter_upwards [rn_top.eventually (eventually_gt_atTop 0),
    log_top.eventually (eventually_gt_atTop 0)] with n hn hL
  unfold cap
  positivity

private lemma model_limit {f : ℕ → ℕ} {a : ℝ} (hf : LogRate f a)
    (ha : 1/3 ≤ a) (ha' : a < 1/2) :
    Tendsto (fun n => primeModel n (f n) / cap n) atTop (𝓝 (1 + log ((1-a)/a))) := by
  have hl := coeff_limit (x := fun n => FB.lo n + 1) hf ha ha' (by
    filter_upwards [eventually_gt_atTop 0] with n hn; unfold FB.lo; omega)
  have hh := coeff_limit (x := fun n => n) hf ha ha' (by filter_upwards with n; omega)
  have hlo := (hl.const_add 1).mul prime_box_limit
  have hhi := (hh.const_add 1).mul prime_box_limit
  rw [mul_one] at hlo hhi
  apply hlo.squeeze' hhi
  · filter_upwards [cap_positive] with n hn
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (prime_model_bounds n (f n)).1 hn.le
  · filter_upwards [cap_positive] with n hn
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (prime_model_bounds n (f n)).2 hn.le

private lemma discrepancy_arc (n c : ℕ) :
    |((roughs n c).card:ℝ) - primeModel n c| = ‖PF.arcSum 0 (FB.rem c) (FB.lo n) (FB.hi n)‖ := by
  have he : PF.arcSum 0 (FB.rem c) (FB.lo n) (FB.hi n) =
      ((∑ x ∈ box n, FB.rem c x : ℝ):ℂ) := by
    simp only [PF.arcSum, PF.phase, zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      mul_one, Complex.ofReal_sum]
    rfl
  rw [he, Complex.norm_real, Real.norm_eq_abs]
  simp only [FB.rem, sum_sub_distrib, FB.roughInd, sum_boole, roughs, primeModel]

private lemma discrepancy_limit {f : ℕ → ℕ} (hu : ∀ᶠ n in atTop, FB.usable n (f n)) :
    Tendsto (fun n => (((roughs n (f n)).card:ℝ) - primeModel n (f n)) / cap n)
      atTop (𝓝 0) := by
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_
    ((tendsto_const_nhds (x := 4)).div_atTop log_top)
  filter_upwards [hu, FB.gen_smooth FB.gen_major FB.gen_minor 2, cap_positive,
    rn_top.eventually (eventually_gt_atTop 0),
    log_top.eventually (eventually_gt_atTop 0)] with n hc hs hp hn hL
  have hw : PF.span n (FB.lo n) (FB.hi n) := by unfold PF.span FB.lo FB.hi; omega
  rw [Function.comp_apply, abs_div, abs_of_pos hp, discrepancy_arc]
  refine (div_le_div_of_nonneg_right (hs _ hc 0 _ _ hw) hp.le).trans_eq ?_
  unfold PF.save cap
  field_simp

private lemma rough_limit {f : ℕ → ℕ} {a : ℝ} (hf : LogRate f a)
    (ha : 1/3 ≤ a) (ha' : a < 1/2) (hle : ∀ᶠ n in atTop, A n ≤ f n) :
    Tendsto (fun n => ((roughs n (f n)).card:ℝ) / cap n)
      atTop (𝓝 (1 + log ((1-a)/a))) := by
  have hu : ∀ᶠ n in atTop, FB.usable n (f n) := by
    filter_upwards [hle, rate_square hf (by linarith) ha'] with n h hs
    exact ⟨h, by omega⟩
  have h := (discrepancy_limit hu).add (model_limit hf ha ha')
  simpa only [sub_div, sub_add_cancel, zero_add] using h

private lemma decimal_A : |1 + log ((1 - 1/3)/(1/3)) - 1693/1000| < 1/1000 := by
  rw [show ((1 - 1/3)/(1/3) : ℝ) = 2 by norm_num, abs_lt]
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

private lemma decimal_B : |1 + log ((1 - 2/5)/(2/5)) - 14055/10000| < 1/1000 := by
  rw [show ((1 - 2/5)/(2/5) : ℝ) = 3/2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), abs_lt]
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9,
    Real.log_three_gt_d9, Real.log_three_lt_d9]

private lemma decimal_C : |1 + log ((1 - 12/25)/(12/25)) - 108/100| < 1/1000 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -1/12) (by norm_num) 3
  rw [show ((1 - 12/25)/(12/25) : ℝ) = 1 - -1/12 by norm_num]
  norm_num [sum_range_succ, abs_le, abs_lt] at h ⊢
  constructor <;> linarith

private lemma numeric_rough {f : ℕ → ℕ} {l d : ℝ}
    (ht : Tendsto (fun n => ((roughs n (f n)).card:ℝ) / cap n) atTop (𝓝 l))
    (hd : |l-d| < 1/1000) :
    ∀ᶠ n in atTop, |((roughs n (f n)).card:ℝ) - d * cap n| ≤ cap n / 1000 := by
  filter_upwards [((ht.sub_const d).abs).eventually_lt_const hd, cap_positive] with n hn hp
  have he : ((roughs n (f n)).card:ℝ) / cap n - d =
      (((roughs n (f n)).card:ℝ) - d * cap n) / cap n := by field_simp
  rw [he, abs_div, abs_of_pos hp, div_lt_iff₀ hp] at hn
  exact hn.le.trans_eq (by ring)

theorem rough_approx : RoughApprox := by
  have ha := rough_limit rateA le_rfl (by norm_num) (Eventually.of_forall fun _ => le_rfl)
  have hb := rough_limit rateB (by norm_num) (by norm_num)
    (rate_le rateA rateB (by norm_num) (by norm_num))
  have hc := rough_limit rateC (by norm_num) (by norm_num)
    (rate_le rateA rateC (by norm_num) (by norm_num))
  exact (numeric_rough ha decimal_A).and ((numeric_rough hb decimal_B).and
    (numeric_rough hc decimal_C))

end Band
end
