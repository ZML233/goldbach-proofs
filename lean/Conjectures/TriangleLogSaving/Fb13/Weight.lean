import Conjectures.TriangleLogSaving.Fb13.FBBase

noncomputable section
namespace FB
open scoped Classical Topology
open Finset Filter
open Real (log exp)

private lemma log_gap_upper {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    log u - log v ≤ (u - v) / v := by
  have h := Real.log_le_sub_one_of_pos (div_pos hu hv)
  rwa [Real.log_div hu.ne' hv.ne', ← div_self hv.ne',
    ← sub_div] at h

private lemma log_gap_tendsto {U V : ℕ → ℝ} (hV : Tendsto V atTop atTop)
    (hUV : ∀ᶠ i in atTop, V i ≤ U i ∧ U i ≤ V i + 1) :
    Tendsto (fun i => log (U i) - log (V i)) atTop (𝓝 0) := by
  apply tendsto_const_nhds.squeeze' ((tendsto_const_nhds (x := 1)).div_atTop hV)
  · filter_upwards [hUV, hV.eventually (eventually_gt_atTop 0)] with i hi hv
    exact sub_nonneg.mpr (Real.log_le_log hv hi.1)
  · filter_upwards [hUV, hV.eventually (eventually_gt_atTop 0)] with i hi hv
    exact (log_gap_upper (hv.trans_le hi.1) hv).trans
      (div_le_div_of_nonneg_right (by linarith [hi.2]) hv.le)

private lemma log_scale {T U : ℕ → ℝ} {a d : ℝ}
    (ht : Tendsto T atTop atTop)
    (hd : Tendsto (fun i => U i - a * T i) atTop (𝓝 d)) :
    Tendsto (fun i => U i / T i) atTop (𝓝 a) := by
  have hs := (hd.div_atTop ht).add_const a
  rw [zero_add] at hs
  refine hs.congr' ?_
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with i h
  field_simp
  ring

private lemma log_first {T U : ℕ → ℝ} {a d : ℝ}
    (ht : Tendsto T atTop atTop) (ha : 0 < a)
    (hd : Tendsto (fun i => U i - a * T i) atTop (𝓝 d)) :
    Tendsto (fun i => T i * (log (U i) - (log a + log (T i)))) atTop (𝓝 (d / a)) := by
  have hr := log_scale ht hd
  have hp : ∀ᶠ i in atTop, 0 < T i ∧ 0 < U i := by
    filter_upwards [ht.eventually (eventually_gt_atTop 0),
      hr.eventually_const_lt ha] with i ht' hr'
    exact ⟨ht', (div_pos_iff_of_pos_right ht').mp hr'⟩
  apply (hd.div hr ha.ne').squeeze' (hd.div_const a)
  · filter_upwards [hp] with i hi
    obtain ⟨ht',hu⟩ := hi
    rw [← Real.log_mul ha.ne' ht'.ne']
    calc
      (U i - a * T i) / (U i / T i) = -(T i * ((a * T i - U i) / U i)) := by field_simp ; ring
      _ ≤ -(T i * (log (a * T i) - log (U i))) :=
        neg_le_neg (mul_le_mul_of_nonneg_left (log_gap_upper (mul_pos ha ht') hu) ht'.le)
      _ = _ := by ring
  · filter_upwards [hp] with i hi
    obtain ⟨ht',hu⟩ := hi
    rw [← Real.log_mul ha.ne' ht'.ne']
    exact (mul_le_mul_of_nonneg_left (log_gap_upper hu (mul_pos ha ht')) ht'.le).trans_eq
      (by field_simp)

private lemma log_level {n : ℕ → ℕ} {a b : ℝ}
    (hn : Tendsto n atTop atTop) (ha : 0 < a) :
    Tendsto (fun i => level a b (n i)) atTop atTop ∧
    Tendsto (fun i => log (level a b (n i)) - a * log (n i)) atTop (𝓝 b) := by
  have ht : Tendsto (fun i => log (n i)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hn)
  have hv : Tendsto (fun i => exp (a * log (n i) + b)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_atTop_add_const_right _ _ (ht.const_mul_atTop ha))
  have hu : ∀ᶠ i in atTop, exp (a * log (n i) + b) ≤ level a b (n i) ∧
      (level a b (n i) : ℝ) ≤ exp (a * log (n i) + b) + 1 := by
    filter_upwards with i
    rw [level, Nat.cast_add, Nat.cast_one]
    exact ⟨(Nat.lt_floor_add_one _).le, add_le_add_left (Nat.floor_le (Real.exp_pos _).le) 1⟩
  refine ⟨tendsto_natCast_atTop_iff.mp (tendsto_atTop_mono' _ (hu.mono fun _ h => h.1) hv), ?_⟩
  have h := (log_gap_tendsto hv hu).add_const b
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards with i
  rw [Real.log_exp]
  ring

private lemma window_bounds {n x : ℕ} (hx : x ∈ window n) :
    0 < n ∧ 0 < x ∧ n ≤ 4 * x ∧ x ≤ n := by
  obtain ⟨hl,hh⟩ := mem_Ioc.mp hx
  unfold lo at hl
  unfold hi at hh
  omega

private lemma level_range {n x c : ℕ} (hx : x ∈ window n)
    (hc : small n ≤ c ∧ 4 * c ^ 2 ≤ n) :
    0 < c ∧ c ≤ x / c ∧ x / c ≤ c ^ 6 := by
  obtain ⟨_,_,hxl,hxu⟩ := window_bounds hx
  have hp : 0 < c := lt_of_lt_of_le (Nat.succ_pos _) hc.1
  have hn : n < small n ^ 3 := Nat.lt_pow_nthRoot_add_one (by decide) n
  refine ⟨hp, (Nat.le_div_iff_mul_le hp).mpr ?_, ?_⟩
  · rw [← pow_two]
    have := hc.2
    omega
  exact (Nat.div_le_self _ _).trans (hxu.trans (hn.le.trans
    ((Nat.pow_le_pow_left hc.1 3).trans (pow_le_pow_right₀ hp (by decide)))))

private lemma log_level_high {n x c : ℕ → ℕ} {a b y : ℝ}
    (hx : ∀ i, x i ∈ window (n i))
    (hr : ∀ᶠ i in atTop, 0 < c i ∧ c i ≤ x i / c i ∧ x i / c i ≤ c i ^ 6)
    (hc : Tendsto c atTop atTop)
    (hl : Tendsto (fun i => log (c i) - a * log (n i)) atTop (𝓝 b))
    (hy : Tendsto (fun i => log ((x i : ℝ) / n i)) atTop (𝓝 y)) :
    Tendsto (fun i => log (x i / c i : ℕ) - (1 - a) * log (n i)) atTop (𝓝 (y - b)) := by
  have hm : Tendsto (fun i => ((x i / c i : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_iff.mpr (tendsto_atTop_mono' _ (hr.mono fun _ h => h.2.1) hc)
  have hb : ∀ᶠ i in atTop, ((x i / c i : ℕ) : ℝ) ≤ (x i : ℝ) / c i ∧
      (x i : ℝ) / c i ≤ ((x i / c i : ℕ) : ℝ) + 1 := by
    filter_upwards [hr] with i hi
    have hp : (0:ℝ) < c i := by exact_mod_cast hi.1
    rw [le_div_iff₀ hp, div_le_iff₀ hp, add_mul, one_mul]
    exact ⟨by exact_mod_cast Nat.div_mul_le_self (x i) (c i),
      by exact_mod_cast (Nat.lt_div_mul_add (a := x i) hi.1).le⟩
  have hd := (hy.sub hl).sub (log_gap_tendsto hm hb)
  rw [sub_zero] at hd
  refine hd.congr' ?_
  filter_upwards [hr] with i hi
  obtain ⟨hn,hx',_⟩ := window_bounds (hx i)
  have hp := hi.1
  rw [Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity)]
  ring

private lemma harmonic_negligible {n x c : ℕ → ℕ} {a b : ℝ}
    (hh : Harmonic) (ha : 0 < a)
    (ht : Tendsto (fun i => log (n i)) atTop atTop)
    (hr : ∀ᶠ i in atTop, 0 < c i ∧ c i ≤ x i / c i ∧ x i / c i ≤ c i ^ 6)
    (hc : Tendsto c atTop atTop)
    (hl : Tendsto (fun i => log (c i) - a * log (n i)) atTop (𝓝 b)) :
    Tendsto (fun i => log (n i) * (coeff (c i) (x i) -
      (log (log (x i / c i : ℕ)) - log (log (c i))))) atTop (𝓝 0) := by
  have hu : Tendsto (fun i => log (c i)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hc)
  have hz := ((log_scale ht hl).inv₀ ha.ne').div_atTop hu
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hz
  filter_upwards [hr, hc.eventually hh, ht.eventually (eventually_gt_atTop 0)] with i hi h ht'
  rw [Function.comp_apply, abs_mul, abs_of_pos ht', inv_div]
  refine (mul_le_mul_of_nonneg_left (h _ hi.2.1 hi.2.2) ht'.le).trans_eq ?_
  ring

private lemma level_coeff_limit {n x : ℕ → ℕ} {a b y : ℝ}
    (hh : Harmonic) (ha : 0 < a) (ha' : a < 1)
    (had : ∀ᶠ k in atTop, small k ≤ level a b k ∧ 4 * (level a b k)^2 ≤ k)
    (hn : Tendsto n atTop atTop) (hx : ∀ i, x i ∈ window (n i))
    (hy : Tendsto (fun i => log ((x i : ℝ) / n i)) atTop (𝓝 y)) :
    Tendsto (fun i => log (n i) * (coeff (level a b (n i)) (x i) - log ((1-a)/a)))
      atTop (𝓝 ((y-b)/(1-a) - b/a)) := by
  let c := fun i => level a b (n i)
  have ht : Tendsto (fun i => log (n i)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hn)
  have hr : ∀ᶠ i in atTop, 0 < c i ∧ c i ≤ x i / c i ∧ x i / c i ≤ c i ^ 6 := by
    filter_upwards [hn.eventually had] with i hi
    exact level_range (hx i) hi
  obtain ⟨hc,hl⟩ := log_level (b := b) hn ha
  have hm := log_level_high hx hr hc hl hy
  have hz := harmonic_negligible hh ha ht hr hc hl
  have hp := sub_pos.mpr ha'
  have main := ((log_first ht hp hm).sub (log_first ht ha hl)).add hz
  rw [add_zero] at main
  refine main.congr' ?_
  filter_upwards with i
  rw [Real.log_div hp.ne' ha.ne']
  unfold c
  ring

private lemma center_cancellation :
    3 * (1 + log ((1 - 1/3) / (1/3))) = 4 * (1 + log ((1 - center) / center)) := by
  let t := -((1 + log 2)/4)
  have h : (1 - center) / center = 2 * exp t := by
    change (1 - 1/(1 + 2 * exp t)) / (1/(1 + 2 * exp t)) = 2 * exp t
    have hu : 0 < 1 + 2 * exp t := by positivity
    field_simp
    ring
  rw [show ((1 - 1/3) / (1/3) : ℝ) = 2 by norm_num, h,
    Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_exp]
  unfold t
  ring

private lemma weight_sequence {n x : ℕ → ℕ} {b y : ℝ}
    (hh : Harmonic) (hs : Admissible small) (hl : Admissible (level center b))
    (he : ∀ k : ℕ, 1 ≤ k → small k = level (1/3) 0 k)
    (hlo : 1/3 < center) (hhi : center < 1/2)
    (hn : Tendsto n atTop atTop) (hx : ∀ i, x i ∈ window (n i))
    (hy : Tendsto (fun i => log ((x i : ℝ) / n i)) atTop (𝓝 y)) :
    Tendsto (fun i => log (n i) * (3*(1+coeff (small (n i)) (x i)) -
      4*(1+coeff (level center b (n i)) (x i))) -
      (slope * log ((x i : ℝ) / n i) + factor*b)) atTop (𝓝 0) := by
  have ha : ∀ᶠ k in atTop, small k ≤ level (1/3) 0 k ∧ 4 * (level (1/3) 0 k)^2 ≤ k := by
    filter_upwards [hs.2, eventually_ge_atTop 1] with k hk hk'
    rw [← he k hk']
    exact hk
  have hc : 0 < center := by linarith
  have hc' : center < 1 := by linarith
  have h₁ := level_coeff_limit hh (by norm_num) (by norm_num) ha hn hx hy
  have h₂ := level_coeff_limit hh hc hc' hl.2 hn hx hy
  have h₃ := ((h₁.const_mul 3).sub (h₂.const_mul 4)).sub
    ((hy.const_mul slope).add_const (factor*b))
  have hz : 3 * ((y-0)/(1-1/3) - 0/(1/3)) - 4 * ((y-b)/(1-center) - b/center) -
      (slope*y + factor*b) = 0 := by
    have hu := sub_pos.mpr hc'
    unfold slope factor
    field_simp
    ring
  rw [hz] at h₃
  refine h₃.congr' ?_
  filter_upwards [hn.eventually (eventually_ge_atTop 1)] with i hi
  rw [he _ hi]
  linear_combination -log (n i) * center_cancellation

private lemma weight_compact {n x : ℕ → ℕ} (hx : ∀ i, x i ∈ window (n i)) :
    ∃ y : ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun i => log ((x (φ i) : ℝ) / n (φ i))) atTop (𝓝 y) := by
  have hb : ∀ i, (x i : ℝ) / n i ∈ Set.Icc (1/4 : ℝ) 1 := by
    intro i
    obtain ⟨hn,_,h₁,h₂⟩ := window_bounds (hx i)
    have hp : (0:ℝ) < n i := by exact_mod_cast hn
    rw [Set.mem_Icc, le_div_iff₀ hp, div_le_iff₀ hp, one_mul]
    have h₃ : (n i : ℝ) ≤ 4 * x i := by exact_mod_cast h₁
    exact ⟨by linarith, by exact_mod_cast h₂⟩
  obtain ⟨a,ha,φ,hφ,ht⟩ := isCompact_Icc.tendsto_subseq hb
  have hp : (0:ℝ) < a := lt_of_lt_of_le (by norm_num) ha.1
  exact ⟨log a, φ, hφ, ht.log hp.ne'⟩

theorem weight_limit (hh : Harmonic) (hs : Admissible small)
    (hl : ∀ b : ℝ, Admissible (level center b))
    (he : ∀ n : ℕ, 1 ≤ n → small n = level (1/3) 0 n)
    (hlo : 1/3 < center) (hhi : center < 1/2) : WeightLimit := by
  intro b ε hε
  by_contra hf
  rw [not_eventually, frequently_atTop] at hf
  push Not at hf
  choose n hn x hx hx' using hf
  have ht : Tendsto n atTop atTop := tendsto_atTop_mono hn tendsto_id
  obtain ⟨y,φ,hφ,hy⟩ := weight_compact hx
  have hz := weight_sequence hh hs (hl b) he hlo hhi (ht.comp hφ.tendsto_atTop)
    (fun i => hx (φ i)) hy
  obtain ⟨i,hi⟩ := (hz.abs.eventually_lt_const (by simpa only [abs_zero] using hε)).exists
  exact (hx' (φ i)).not_ge hi.le

end FB
end
