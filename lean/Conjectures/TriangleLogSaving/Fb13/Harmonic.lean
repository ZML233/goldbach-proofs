import Conjectures.TriangleLogSaving.Fb13.FBBase
import Conjectures.TriangleLogSaving.Pf17.MajorArcs

noncomputable section
namespace FB
open Filter Finset
open Real (log)

private def discrepancy (t : ℕ) : ℝ := (∑ i ∈ Ioc 0 t, theta i) - (t : ℝ)

private lemma discrepancy_next (t : ℕ) :
    discrepancy (t+1) = discrepancy t + theta (t+1) - 1 := by
  unfold discrepancy
  rw [sum_Ioc_succ_top (Nat.zero_le t), Nat.cast_add_one]
  ring

-- The q = 1 case of the estimate from PF17.
private lemma discrepancy_bound :
    ∀ᶠ N : ℕ in atTop, ∀ t : ℕ, N ≤ t →
      |discrepancy t| ≤ (1 / (log N)^3) * t := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp (PF.arc_sw 0 3)
  filter_upwards [eventually_ge_atTop n, eventually_gt_atTop 1] with N hN h1
  intro t ht
  have hcut : PF.cut t - 1 ≤ t := by
    rw [PF.cut, Nat.add_sub_cancel]
    exact (Nat.le_self_pow (by decide : 3 ≠ 0) _).trans (Nat.pow_nthRoot_le (.inl (by decide)))
  have hs := hn t (hN.trans ht) t 1 1 hcut le_rfl le_rfl (by simp) (Nat.coprime_one_right _)
  have hlog := Real.log_pos (show (1:ℝ) < N by exact_mod_cast h1)
  have he : |discrepancy t| ≤ (t:ℝ) / (log t)^3 := by
    simpa only [Nat.modEq_one, ite_true, Nat.totient_one, Nat.cast_one, div_one, discrepancy,
      theta, PF.theta] using hs
  refine he.trans ?_
  rw [one_div, mul_comm, ← div_eq_mul_inv]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  exact pow_le_pow_left₀ hlog.le (Real.log_le_log (by positivity) (Nat.cast_le.mpr ht)) _

private lemma log_gap {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (y-x) / y ≤ log y - log x ∧ log y - log x ≤ (y-x) / x := by
  have hp := Real.log_le_sub_one_of_pos (div_pos hx hy)
  have hq := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hx.ne' hy.ne'] at hp
  rw [Real.log_div hy.ne' hx.ne'] at hq
  constructor
  · rw [sub_div, div_self hy.ne']
    linarith
  · rwa [sub_div, div_self hx.ne']

private def wt (t : ℕ) : ℝ := 1 / ((t:ℝ) * log t)
private def ll (t : ℕ) : ℝ := log (log t)

private lemma wt_nonneg (t : ℕ) : 0 ≤ wt t :=
  div_nonneg zero_le_one (mul_nonneg (by positivity) (Real.log_natCast_nonneg _))

private lemma wt_gap {t : ℕ} (ht : 1 < t) :
    wt (t+1) ≤ ll (t+1) - ll t ∧ ll (t+1) - ll t ≤ wt t := by
  have hx : (1:ℝ) < t := by exact_mod_cast ht
  have hy : (1:ℝ) < (t:ℝ)+1 := by linarith
  have hu := Real.log_pos hx
  have hv := Real.log_pos hy
  have h := log_gap (zero_lt_one.trans hx) (zero_lt_one.trans hy)
  rw [add_sub_cancel_left] at h
  have g := log_gap hu hv
  unfold wt ll
  rw [Nat.cast_add_one, div_mul_eq_div_div, div_mul_eq_div_div]
  exact ⟨(div_le_div_of_nonneg_right h.1 hv.le).trans g.1,
    g.2.trans (div_le_div_of_nonneg_right h.2 hu.le)⟩

-- Carry the right endpoint discrepancy in the induction.
private lemma weighted_aux {N M : ℕ} (hN : 1 < N) (hNM : N ≤ M)
    {δ : ℝ} (hd : 0 ≤ δ)
    (hE : ∀ t : ℕ, N ≤ t → |discrepancy t| ≤ δ * t) :
    |(∑ i ∈ Ioc N M, theta i * wt i) - (ll M - ll N) - discrepancy M * wt M| ≤
      wt N - wt M + δ * (ll M - ll N + 2 * N * wt N - M * wt M) := by
  induction M, hNM using Nat.le_induction with
  | base =>
    simp only [Ioc_self, sum_empty, sub_self, zero_sub, abs_neg, abs_mul,
      abs_of_nonneg (wt_nonneg N)]
    linarith only [mul_le_mul_of_nonneg_right (hE N le_rfl) (wt_nonneg N)]
  | succ t ht ih =>
    obtain ⟨ha,hb⟩ := wt_gap (hN.trans_le ht)
    have hm : 0 ≤ wt t - wt (t+1) := sub_nonneg.mpr (ha.trans hb)
    obtain ⟨hl,hu⟩ := abs_le.mp (hE t ht)
    have hl' := mul_le_mul_of_nonneg_right hl hm
    have hu' := mul_le_mul_of_nonneg_right hu hm
    have hd' := mul_le_mul_of_nonneg_left ha hd
    rw [sum_Ioc_succ_top ht, discrepancy_next, Nat.cast_add_one]
    obtain ⟨hi,hj⟩ := abs_le.mp ih
    exact abs_le.mpr ⟨by linarith only [hi,hl',hd',hb], by linarith only [hj,hu',hd',ha,hb]⟩

private lemma weighted {N M : ℕ} (hN : 1 < N) (hNM : N ≤ M)
    {δ : ℝ} (hd : 0 ≤ δ)
    (hE : ∀ t : ℕ, N ≤ t → |discrepancy t| ≤ δ * t) :
    |(∑ i ∈ Ioc N M, theta i * wt i) - (ll M - ll N)| ≤
      wt N + δ * (ll M - ll N + 2 * N * wt N) := by
  have h := weighted_aux hN hNM hd hE
  have hm := wt_nonneg M
  have hE' := mul_le_mul_of_nonneg_right (hE M hNM) hm
  rw [← abs_of_nonneg hm] at hE'
  rw [← abs_mul, abs_of_nonneg hm] at hE'
  obtain ⟨hl,hu⟩ := abs_le.mp h
  obtain ⟨hl',hu'⟩ := abs_le.mp hE'
  exact abs_le.mpr ⟨by linarith only [hm,hl,hl'], by linarith only [hm,hu,hu']⟩

private lemma prime_wt (t : ℕ) :
    (if t.Prime then 1 / (t:ℝ) else 0) = theta t * wt t := by
  unfold theta wt
  split_ifs with ht
  · have h : (1:ℝ) < t := by exact_mod_cast ht.one_lt
    have hl := Real.log_pos h
    have hp := zero_lt_one.trans h
    field_simp
  · simp

private lemma harmonic_bound {N M : ℕ} (hN : 1 < N) (hNM : N ≤ M)
    {δ : ℝ} (hd : 0 ≤ δ)
    (hE : ∀ t : ℕ, N ≤ t → |discrepancy t| ≤ δ * t) :
    |(∑ p ∈ (Icc N M).filter Nat.Prime, 1/(p:ℝ)) - (ll M - ll N)| ≤
      1 / (N:ℝ) + wt N + δ * (ll M - ll N + 2 * N * wt N) := by
  rw [sum_filter, Icc_eq_cons_Ioc hNM, sum_cons]
  have hsum : (∑ i ∈ Ioc N M, if i.Prime then 1 / (i:ℝ) else 0) =
      ∑ i ∈ Ioc N M, theta i * wt i := sum_congr rfl fun i _ => prime_wt i
  rw [hsum, add_sub_assoc, add_assoc]
  refine (abs_add_le _ _).trans (add_le_add ?_ (weighted hN hNM hd hE))
  split_ifs
  · exact le_of_eq (abs_of_nonneg (by positivity))
  · rw [abs_zero]
    positivity

private lemma ll_bound {N M : ℕ} (hN : 1 < N) (hNM : N ≤ M) (hm : M ≤ N^6) :
    ll M - ll N ≤ 5 := by
  have hx : (1:ℝ) < N := by exact_mod_cast hN
  have hy : (1:ℝ) < M := by exact_mod_cast hN.trans_le hNM
  have hu := Real.log_pos hx
  have hv := Real.log_pos hy
  have hlog := Real.log_le_log (zero_lt_one.trans hy)
    (show (M:ℝ) ≤ (N:ℝ)^6 by exact_mod_cast hm)
  rw [Real.log_pow, Nat.cast_ofNat] at hlog
  refine (log_gap hu hv).2.trans ((div_le_iff₀ hu).mpr ?_)
  linarith only [hlog]

private lemma log_cube_bound : ∀ᶠ N : ℕ in atTop, (log N)^3 ≤ (N:ℝ) := by
  have h := (isLittleO_log_rpow_rpow_atTop ((3:ℕ):ℝ)
    (show (0:ℝ) < 1 by norm_num)).bound (show (0:ℝ) < 1 by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with N hN
  simpa only [Real.rpow_one, Real.rpow_natCast, Real.norm_of_nonneg (Nat.cast_nonneg N),
    Real.norm_of_nonneg (pow_nonneg (Real.log_natCast_nonneg N) 3), one_mul] using hN

theorem prime_harmonic : Harmonic := by
  have hl : Tendsto (fun N : ℕ => log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 1, hl.eventually (eventually_ge_atTop 9),
    discrepancy_bound, log_cube_bound] with N hN hL hE hc
  intro M hNM hm
  have hx : (1:ℝ) < N := by exact_mod_cast hN
  have hp := zero_lt_one.trans hx
  have hu := Real.log_pos hx
  have hL' : 1 ≤ log N := by linarith only [hL]
  have hw : wt N ≤ 1 / (N:ℝ) :=
    one_div_le_one_div_of_le hp (le_mul_of_one_le_right hp.le hL')
  have ha : (N:ℝ) * wt N ≤ 1 := by
    have he := mul_le_mul_of_nonneg_left hw hp.le
    rwa [mul_one_div, div_self hp.ne'] at he
  have hb := one_div_le_one_div_of_le (by positivity) hc
  have hd : 0 ≤ 1 / (log N)^3 := by positivity
  have hg : ll M - ll N + 2 * N * wt N ≤ 7 := by
    linarith only [ll_bound hN hNM hm, ha]
  refine (harmonic_bound hN hNM hd hE).trans ?_
  calc
    _ ≤ (1 / (log N)^3) * 9 := by
      linarith only [hw, hb, mul_le_mul_of_nonneg_left hg hd]
    _ ≤ (1 / (log N)^3) * log N := mul_le_mul_of_nonneg_left hL hd
    _ = 1 / (log N)^2 := by field_simp

end FB
end
