import Conjectures.Goldbach.ZwsAllSpectral.High102P07

/- Central Chen intervals. Adapted and extended from Zhe Wei,
Higgsinos/goldbach. Apache-2.0. See ZwsAllSpectral.lean for credits. -/

/- Central-window estimates adapted from Zhe Wei, Higgsinos/goldbach,
c8c2428650c432de7b09617d66e92834a3c541fa and 703156dfeb188208565562c46b77f446c3f0462a,
Apache-2.0. Grouped proofs and compact interval witnesses. -/
noncomputable section
namespace ChenTent.Late.Core.Chord
open Real Finset SignedReflection.Targets SignedReflection.Reciprocal
section
open SignedReflection.Reciprocal.Main (B scale scale_eq scale_pos)
variable {a u R d x y j : ℝ} {N q r p : ℕ} {S : Finset ℕ}
lemma log_edge (hx : 0 < x) (hy : x ≤ y) (n k : ℕ) (hn : 0 < n)
    (hc : y^n * 2^k ≤ 1 + k*0.693147180 - n*d) : log x ≤ -d := by
  have h := hx.trans_le hy
  have h₁ := log_le_sub_one_of_pos (show 0 < y^n * 2^k by positivity)
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow] at h₁
  refine (log_le_log hx hy).trans ?_
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ) by exact_mod_cast hn)
  linarith only [h₁,hc,mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) k)]
lemma by_ratio (hR : 0 < R) (h : -d < log ((p:ℝ)/R))
    (h₁ : 1-j*a ≤ y) (hz : H a (p/R) ≠ 0) (ha : Band a)
    (n k : ℕ) (hn : 0 < n) (hc : y^n * 2^k ≤ 1 + k*0.693147180 - n*d) :
    R-j*(a*R) < p := by
  by_contra! hh
  have h₀ : 0 < (p:ℝ)/R := by linarith only [(H_range ha hz).1]
  have ht : (p:ℝ)/R ≤ y := le_trans ((div_le_iff₀ hR).mpr (by linarith only [hh])) h₁
  exact h.not_ge (log_edge h₀ ht n k hn hc)
lemma no_support (ha : Band a) (h : ∀ p ∈ S, -0.2876 < log ((p:ℝ)/R)) :
    (∑ p ∈ S, test u a R p) = 0 := by
  apply sum_eq_zero
  intro p hp
  apply test_zero_of_H
  by_contra hz
  have hx : 0 < (p:ℝ)/R := by linarith only [(H_range ha hz).1]
  have hl : (p:ℝ)/R ≤ 0.75001 := by linarith only [ha.lo,(H_supp ha hz).2]
  exact (h p hp).not_ge (log_edge hx hl 12 5 (by decide) (by norm_num))
def four (u b : ℝ) (r : ℕ) :=
  (if log r ≤ b-0.9807 then (full u-0.8425)*(1/(r:ℝ)) else 0) +
  (if log r ≤ b-0.693 then (0.8425-0.4204)*(1/(r:ℝ)) else 0) +
  (if log r ≤ b-0.4698 then (0.4204-0.084)*(1/(r:ℝ)) else 0) +
  (if log r ≤ b-0.2876 then 0.084*(1/(r:ℝ)) else 0)
set_option maxHeartbeats 5000000 in
theorem row_term_four (hθ : Theta u) (ha : Band (alpha N)) (hu : 36 ≤ u)
    (hn : 0 < N) (hq : q.Prime) (hs : ∀ p ∈ S, Nat.Prime p ∧ u < log p)
    (hr : r.Prime) :
    (∑ s ∈ S, test u (alpha N) (scale N q r) s) ≤
      ((N:ℝ)/q)/6 * four u (B (log N) q-u) r := by
  have hR := scale_pos hn hq hr
  have hlow : ∀ s ∈ S, exp u < (s:ℝ) := fun s h =>
    (lt_log_iff_exp_lt (by exact_mod_cast (hs s h).1.pos)).mp (hs s h).2
  have hlog {d : ℝ} (hd : B (log N) q-u-d < log r) (s : ℕ) (h : s ∈ S) :
      -d < log ((s:ℝ)/scale N q r) :=
    ratio_log hn hq hr (hs s h).1 hd (hs s h).2
  unfold four
  by_cases h₁ : log r ≤ B (log N) q-u-0.9807
  · rw [ite_eq_left h₁,ite_eq_left (by linarith only [h₁]),ite_eq_left (by linarith only [h₁]),
      ite_eq_left (by linarith only [h₁])]
    refine (test_sum_general hθ ha (by linarith) hR S hlow).trans_eq ?_
    unfold full scale
    ring
  rw [ite_eq_right h₁,zero_add]
  by_cases h₂ : log r ≤ B (log N) q-u-0.693
  · rw [ite_eq_left h₂,ite_eq_left (by linarith only [h₂]),ite_eq_left (by linarith only [h₂])]
    refine (three_quarter_sum hθ ha hu hR ?_ hlow).trans_eq ?_
    · intro p hp hz
      exact by_ratio hR (hlog (not_le.mp h₁) p hp)
        (show 1-2.5*alpha N ≤ 0.375025 by linarith only [ha.lo]) hz ha 12 17 (by decide) (by norm_num)
    unfold scale
    ring
  rw [ite_eq_right h₂,zero_add]
  by_cases h₃ : log r ≤ B (log N) q-u-0.4698
  · rw [ite_eq_left h₃,ite_eq_left (by linarith only [h₃])]
    refine (half_sum_sharp hθ ha hu hR ?_ hlow).trans_eq ?_
    · intro p hp hz
      exact by_ratio hR (hlog (not_le.mp h₂) p hp)
        (show 1-2*alpha N ≤ 0.50002 by linarith only [ha.lo]) hz ha 1 1 (by decide) (by norm_num)
    unfold scale
    ring
  rw [ite_eq_right h₃,zero_add]
  by_cases h₄ : log r ≤ B (log N) q-u-0.2876
  · rw [ite_eq_left h₄]
    refine (far_sum hθ ha hu hR ?_ hlow).trans_eq ?_
    · intro p hp hz
      exact ⟨by_ratio hR (hlog (not_le.mp h₃) p hp)
        (show 1-1.5*alpha N ≤ 0.625015 by linarith only [ha.lo]) hz ha 3 2 (by decide) (by norm_num),
        (first_nonzero ha hR hz).2.le⟩
    unfold scale
    ring
  rw [ite_eq_right h₄,mul_zero,no_support ha (hlog (not_le.mp h₄))]
end
section
variable {a b d k E : ℝ}
lemma log_ratio {x : ℝ} (hx : 0 < x) (hh : x ≤ 1.733) : log x ≤ 0.55 := by
  have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1.733^5/2^4)
  rw [log_div (by norm_num) (by norm_num),log_pow,log_pow] at h
  push_cast at h
  exact (log_le_log hx hh).trans (by linarith only [h,log_two_lt_d9])
set_option maxHeartbeats 5000000 in
lemma discount_four (hE' : E ≤ 0.001) (ha : 36 ≤ a) (hab : a ≤ b) (hc : b ≤ 1.733*a)
    (hk : 0 ≤ k) (hd : 1.733*0.551*k ≤ d) (h : a ≤ b-d) :
    log ((b-d)/a)+E ≤ (1-k/a)*(log (b/a)+E) := by
  have ha' : 0 < a := by linarith
  have hb' : 0 < b := by linarith
  have ht : 0 < b-d := by linarith
  have hx := log_ratio (div_pos hb' ha') ((div_le_iff₀ ha').mpr hc)
  have h₁ : k/a * (log (b/a)+E) ≤ d/b := by
    rw [div_mul_eq_mul_div,div_le_div_iff₀ ha' hb']
    linarith only [mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (show log (b/a)+E ≤ 0.551 by linarith only [hx,hE']) hk) hb'.le,
      mul_le_mul_of_nonneg_left hc hk,mul_le_mul_of_nonneg_right hd ha'.le]
  have h₀ := log_le_sub_one_of_pos (div_pos ht hb')
  rw [log_div ht.ne' hb'.ne',sub_div,div_self hb'.ne'] at h₀
  have he : log ((b-d)/a) = log (b/a)+(log (b-d)-log b) := by
    rw [log_div ht.ne' ha'.ne',log_div hb'.ne' ha'.ne']
    ring
  linarith only [he,h₁,h₀]
set_option maxHeartbeats 5000000 in
lemma cut_mass_four (hE : 0 ≤ E) (hE' : E ≤ 0.001) (ht2 : T2 a E)
    (ha : 36 ≤ a) (hab : a ≤ b) (hc : b ≤ 1.733*a)
    (hk : 0 ≤ k) (hk' : k ≤ 2) (hd : 1.733*0.551*k ≤ d)
    (S : Finset ℕ) (hs : ∀ p ∈ S, Nat.Prime p ∧ a < log p) :
    (∑ p ∈ cut S b d, 1/(p:ℝ)) ≤ (1-k/a)*(log (b/a)+E) := by
  by_cases h : a ≤ b-d
  · apply le_trans _ (discount_four hE' ha hab hc hk hd h)
    apply ht2 h
    intro p hp
    obtain ⟨hp,h'⟩ := mem_filter.mp hp
    obtain ⟨hpr,hp'⟩ := hs p hp
    have hp₀ : 0 < (p:ℝ) := by exact_mod_cast hpr.pos
    exact ⟨hpr,(le_log_iff_exp_le hp₀).mp hp'.le,(log_le_iff_le_exp hp₀).mp h'⟩
  have ht : cut S b d = ∅ := by
    apply filter_eq_empty_iff.mpr
    exact fun p hp hl => h ((hs p hp).2.le.trans hl)
  rw [ht,sum_empty]
  exact mul_nonneg (sub_nonneg.mpr ((div_le_one (by linarith : 0 < a)).mpr (by linarith)))
    (log_posE hE ha hab)
lemma balance_four (ha : 36 ≤ a) (hu : a ≤ 60) :
    (full a - 0.8425)*(1-1.027/a) + (0.8425-0.4204)*(1-0.7257/a) +
      (0.4204-0.084)*(1-0.4919/a) + 0.084*(1-0.3011/a) ≤ 1.00012 - 0.249/a := by
  have h : 0 < a := by linarith
  have h₁ := mul_le_mul_of_nonneg_right (full_lower ha hu) (inv_nonneg.mpr h.le)
  apply le_trans (b:=full a-0.666/a)
  · simp only [div_eq_mul_inv]
    linarith only [h₁,inv_nonneg.mpr h.le]
  unfold full
  field_simp
  linarith
set_option maxHeartbeats 5000000 in
theorem four_price (hE : 0 ≤ E) (hE' : E ≤ 0.001) (ht2 : T2 a E)
    (ha : 36 ≤ a) (hu : a ≤ 60) (hb : a ≤ b) (hc : b ≤ 1.733*a)
    (S : Finset ℕ) (hs : ∀ p ∈ S, Nat.Prime p ∧ a < log p) :
    (∑ r ∈ S, four a b r) ≤ (1.00012 - 0.249/a)*(log (b/a)+E) := by
  have h₁ := cut_mass_four (d:=0.9807) (k:=1.027) hE hE' ht2 ha hb hc
    (by norm_num) (by norm_num) (by norm_num) S hs
  have h₂ := cut_mass_four (d:=0.693) (k:=0.7257) hE hE' ht2 ha hb hc
    (by norm_num) (by norm_num) (by norm_num) S hs
  have h₃ := cut_mass_four (d:=0.4698) (k:=0.4919) hE hE' ht2 ha hb hc
    (by norm_num) (by norm_num) (by norm_num) S hs
  have h₄ := cut_mass_four (d:=0.2876) (k:=0.3011) hE hE' ht2 ha hb hc
    (by norm_num) (by norm_num) (by norm_num) S hs
  have h := add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left h₁ (show 0 ≤ full a-0.8425 by linarith only [full_lower ha hu]))
    (mul_le_mul_of_nonneg_left h₂ (show (0:ℝ) ≤ 0.8425-0.4204 by norm_num)))
    (mul_le_mul_of_nonneg_left h₃ (show (0:ℝ) ≤ 0.4204-0.084 by norm_num)))
    (mul_le_mul_of_nonneg_left h₄ (show (0:ℝ) ≤ 0.084 by norm_num))
  unfold cut at h
  rw [mul_sum,mul_sum,mul_sum,mul_sum,sum_filter,sum_filter,sum_filter,sum_filter] at h
  unfold four
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib]
  refine h.trans ?_
  linarith only [mul_le_mul_of_nonneg_right (balance_four ha hu) (log_posE hE ha hb)]
end
section
open SignedReflection.Reciprocal.Main (B scale)
variable {E : ℝ} {N q : ℕ}
set_option maxHeartbeats 5000000 in
theorem row_bound_four_variable (hθ : Theta (A (log N))) (hE : 0 ≤ E) (hE' : E ≤ 0.001)
    (ht2 : T2 (A (log N)) E) (hn : 0 < N) (hL : 108 ≤ log N) (hU : log N ≤ 180)
    (hq : q.Prime) (hz : 0.089*log N ≤ log q) (hlog : log q ≤ log N / 3) (S : Finset ℕ)
    (hs : ∀ p ∈ S, Nat.Prime p ∧ A (log N) < log p) :
    (∑ r ∈ S, ∑ s ∈ S, test (A (log N)) (alpha N) (scale N q r) s) ≤
      (1.00012-0.249/A (log N))/6 * ((N:ℝ)/q) * (log ((B (log N) q - A (log N))/A (log N)) + E) := by
  let u := A (log N)
  let b := B (log N) q - u
  have ha := band (large_nat hL)
  have hu : 36 ≤ u := by unfold u A; linarith
  have hu' : u ≤ 60 := by unfold u A; linarith
  have hb : u ≤ b := by unfold b B u A; linarith
  have hc : b ≤ 1.733*u := by unfold b B u A; linarith
  have ht := four_price hE hE' ht2 hu hu' hb hc S hs
  have h := sum_le_sum (s:=S) (fun r hr => row_term_four hθ ha hu hn hq hs (hs r hr).1)
  rw [←mul_sum] at h
  exact (h.trans (mul_le_mul_of_nonneg_left ht (by positivity))).trans_eq (by unfold b u; ring)
set_option maxHeartbeats 5000000 in
theorem row_bound_four (hθ : Theta (A (log N))) (hE : 0 ≤ E) (hE' : E ≤ 0.001)
    (ht2 : T2 (A (log N)) E) (hn : 0 < N) (hL : 108 ≤ log N) (hU : log N ≤ 180)
    (hq : q.Prime) (hz : 0.089*log N ≤ log q) (hlog : log q ≤ log N / 3) (S : Finset ℕ)
    (hs : ∀ p ∈ S, Nat.Prime p ∧ A (log N) < log p) :
    (∑ r ∈ S, ∑ s ∈ S, test (A (log N)) (alpha N) (scale N q r) s) ≤
      0.99597/6 * ((N:ℝ)/q) * (log ((B (log N) q - A (log N))/A (log N)) + E) := by
  have ha : 36 ≤ A (log N) := by unfold A; linarith
  have hb : A (log N) ≤ B (log N) q - A (log N) := by unfold A B; linarith
  have h := row_bound_four_variable hθ hE hE' ht2 hn hL (by linarith) hq hz hlog S hs
  have h₀ : 0 < A (log N) := by linarith
  have h₁ : 1.00012-0.249/A (log N) ≤ 0.99597 := by
    rw [sub_le_comm,le_div_iff₀ h₀]
    unfold A
    linarith only [hU]
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right h₁ (by norm_num)) (by positivity)) (log_posE hE ha hb))
end
end ChenTent.Late.Core.Chord
namespace SignedReflection.Reciprocal.S09
open SpectralChen.Resolvent SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows (V)
open SignedReflection.Reciprocal.Clock (P)
open Real Targets
variable {M ξ A u : ℝ}
theorem scale13_ratio1335 (G : GRH) (c : Cell) (hz : 13.35 ≤ c.Z) (hx : 17 ≤ ξ)
    (hm : 0 ≤ M) (ha : 0 ≤ A) (N : ℕ) :
    scale13 N c * v (P ξ ++ seven) * M * (1+A) / V N c.z ≤
      1.00154*M*c.Z/ξ*(1+A) := by
  refine scale_relative (a:=1.00004) (b:=1.00154) (e:=0.001495)
    G c (by linarith) hx hm ha N (by norm_num) (by norm_num) ?_
  refine Ratio.ratio (t:=788) G (by norm_num : (13:ℝ) ≤ 13.35) (by decide) ?_ hz hx
    (by norm_num) (by norm_num [Ratio.budget,Ratio.power_fee])
  simpa only [Nat.cast_ofNat] using rt1335
theorem t2_45 {v : ℝ} (g : GRH) (hu : 45 ≤ u) (huv : u ≤ v)
    (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p ∧ exp u ≤ (p:ℝ) ∧ (p:ℝ) ≤ exp v) :
    (∑ p ∈ s, 1/(p:ℝ)) ≤ log (v/u) + 1/1000000000 := by
  have he : (5000000000:ℝ) ≤ exp (45/2) := by
    simpa only [Nat.cast_ofNat] using Ratio.root_cert 45 5000000000 (by norm_num)
  have h := t2_thresholds g (by linarith : 13 ≤ u) huv (a:=45) (b:=45)
    (by norm_num) (by norm_num) hu (hu.trans huv) (by norm_num) (by norm_num) he he s hs
  exact h.trans (add_le_add le_rfl (by norm_num))
end SignedReflection.Reciprocal.S09
namespace ChenTent.Late.Deep
open ChenTent.Medium (unit)
open ChenTent.Deep (grid cost_near)
open ChenTent.Late.Core (A)
open ChenTent.Late.Core.Chord (row_bound_four)
open Real Finset SignedReflection.Targets SignedReflection.Reciprocal
open SignedReflection.Reciprocal.Main (B scale scale_eq scale_pos)
open SpectralChen.Intervals.Rows.Ordered SpectralChen.Intervals.Rows.Ordered.Cell
variable {N q r s : ℕ}
set_option maxHeartbeats 5000000 in
theorem per_prime (g : GRH) (hn : 0 < N) (hL : 135 ≤ log N) (hU : log N ≤ 180)
    (hq : q.Prime) (_hz : 0.089*log N < log q) (hl : log q ≤ log N/3) (d : Cell)
    (hs : ∀ p ∈ d.long, Nat.Prime p ∧ A (log N) < log p) :
    log N / 4 * longMass d N q ≤
      ((N:ℝ)/6 * (0.99597/2)) * unit (log N) q := by
  have hb : 0 < B (log N) q := by unfold B; linarith
  have hu : 45 ≤ A (log N) := by unfold A; linarith only [hL]
  have ha : 0 < A (log N) := by linarith only [hu]
  have hs₀ : ∀ p ∈ d.long, A (log N) ≤ log p := fun p hp => (hs p hp).2.le
  have he : B (log N) q * longMass d N q ≤
      2 * ∑ r ∈ d.long, ∑ s ∈ d.long, Core.Chord.test (A (log N)) (alpha N) (scale N q r) s := by
    unfold longMass
    simp only [mul_sum]
    have h := sum_le_sum (s := d.long) fun r hr => sum_le_sum (s := d.long) fun s h =>
      Core.Chord.symmetric d (band (Core.Chord.large_nat (N:=N) (by linarith only [hL]))) hn hq hb.le ha (hs r hr).1 (hs s h).1 (hs₀ r hr) (hs₀ s h)
    simp only [sum_add_distrib] at h
    have ht : (∑ r ∈ d.long, ∑ s ∈ d.long, Core.Chord.test (A (log N)) (alpha N) (scale N q s) r) =
        ∑ r ∈ d.long, ∑ s ∈ d.long, Core.Chord.test (A (log N)) (alpha N) (scale N q r) s := sum_comm
    rw [ht,← two_mul] at h
    simpa only [mul_sum] using h
  have hrow := row_bound_four (E:=1/1000000000) (theta_uniform g (by linarith only [hu]))
    (by norm_num) (by norm_num) (fun hh s hp => S09.t2_45 g hu hh s hp) hn
    (by linarith only [hL]) hU hq _hz.le hl d.long hs
  have h₁ := he.trans (mul_le_mul_of_nonneg_left hrow (by norm_num))
  apply le_of_mul_le_mul_left _ hb
  have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ log N / 4 by linarith)
  unfold unit
  unfold A at h₂
  have hq₀ : (0:ℝ)<q := by exact_mod_cast hq.pos
  field_simp at h₂ ⊢
  linarith only [h₂]
theorem short_interval (d : Cell) (hb : d.b = log N)
    (hz : 0.089 * log N ≤ d.Z) (hy : log N/3 ≤ d.Y)
    (hq : q ∈ d.short N) :
    Nat.Prime q ∧ 0.089*log N < log q ∧ log q ≤ log N/3 := by
  rw [short,Q] at hq
  obtain ⟨hr,hpr,hz',-⟩ := mem_filter.mp hq
  have hq₀ : (0:ℝ)<q := by exact_mod_cast hpr.pos
  have hu := (log_le_iff_le_exp hq₀).mpr
    ((Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp hr))).trans
      (Nat.floor_le (exp_pos _).le))
  exact ⟨hpr,hz.trans_lt ((lt_log_iff_exp_lt hq₀).mpr hz'),by linarith only [hu,hb,hy]⟩
set_option maxHeartbeats 5000000 in
theorem cell_main (g : GRH) (hL : 135 ≤ log N) (hU : log N ≤ 180) (d : Cell) (hb : d.b = log N)
    (hz : 0.089 * log N ≤ d.Z) (hy : log N/3 ≤ d.Y-d.h) :
    d.tL N (fun _ => 1) ≤ (N:ℝ)/6 * 0.28020 := by
  have hn : 0 < N := by have := Core.Chord.large_nat (N:=N) (by linarith only [hL]); omega
  have hs : ∀ p ∈ d.long, Nat.Prime p ∧ A (log N) < log p := by
    intro p hp
    obtain ⟨_,hpr,hlo,-⟩ := mem_filter.mp hp
    exact ⟨hpr,hy.trans_lt hlo⟩
  have hy' : log N/3 ≤ d.Y := by linarith only [hy,d.hpos]
  have hshort : ∀ q ∈ d.short N, Nat.Prime q ∧ 0.089*log N < log q ∧ log q ≤ log N/3 :=
    fun _ hq => short_interval d hb hz hy' hq
  have h₁ := (grid g hL (d.short N) hshort).trans cost_near
  have he : d.tL N (fun _ => 1) = ∑ q ∈ d.short N, log N / 4 * longMass d N q := by
    rw [tL_eq,hb,mul_sum]
    simp only [longMass,Nat.cast_mul,mul_one]
  rw [he]
  calc
    _ ≤ ∑ q ∈ d.short N, ((N:ℝ)/6 * (0.99597/2)) * unit (log N) q :=
      sum_le_sum fun q hq => per_prime g hn hL hU (hshort q hq).1
        (hshort q hq).2.1 (hshort q hq).2.2 d hs
    _ ≤ _ := by
      rw [← mul_sum]
      linarith only [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) N),
        Nat.cast_nonneg (α := ℝ) N]
end ChenTent.Late.Deep
namespace SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows.Ordered
section
open SpectralChen.Intervals.Rows (B B_pos V V_pos tripleWeight)
open SpectralChen.Intervals.Rows.Quadratic (starred)
open Real SignedStep
variable {N q k : ℕ} {P : List ℕ} {z key t w : ℝ} {U : Bounds}
namespace MidInput
variable {c : Cell} {C M a ξ : ℝ} (h : MidInput c N P C M)
include h
set_option maxHeartbeats 5000000 in
theorem deep_triple_bound (hn : 4 ≤ N) (hL : 135 ≤ log N)
    (hl : log N ≤ c.b) (hx : ξ ≤ 0.2 * log N)
    (hcover : ∀ p ∈ P ++ seven, (p:ℝ) ≤ exp ξ)
    (hc : Covers (tReflectedSample c N P key C) (M/0.2814) t w [] (P++seven) U)
    (hk : k*w ≤ t) :
    Cell.tTripleWeight N c.z c.y / B .first N c.z ≤
      C*v (P ++ seven)*M*(1+(U k).1)/V N c.z := by
  let F := fun u => prefixMask N (P ++ seven) (residue N u)
  have hpos : ∀ u, 0 ≤ F u := by
    intro u
    simpa only [joint,bits,List.map_nil,List.prod_nil,mul_one,F]
      using residue_nonnegative N u (P++seven) []
  have ht : c.Target N (exp ξ) F := by
    intro t hm ht _
    have hrow := SpectralChen.Intervals.Rows.mem_rows.mp hm
    have hn := hrow.1
    have hp := hrow.2.1
    have hlt : N-t < N := by have := hp.pos; omega
    unfold F
    rw [mask_value _ hlt]
    apply ite_eq_left
    intro p hpr
    refine Or.inr ?_
    rw [Nat.sub_sub_self hn.le]
    intro hd
    have hpt := (Nat.prime_dvd_prime_iff_eq (h.primes p hpr).1 hp).mp hd
    exact ht.not_ge (hpt ▸ hcover p hpr)
  have hN : 0 < (N:ℝ) := by exact_mod_cast h.positive
  have hv := V_pos N c.z
  have hmain := h.mid_reflected_reading hc hk
  rw [tReflection_eq] at hmain
  have hD : exp ξ ≤ ((N/4:ℕ):ℝ) := by
    have h₁ : 7 ≤ exp (log N - ξ) := by
      linarith only [hL,hx,add_one_le_exp (log N-ξ)]
    have h₂ := mul_le_mul_of_nonneg_left h₁ (exp_pos ξ).le
    rw [←exp_add,show ξ + (log N - ξ) = log N by ring,exp_log hN] at h₂
    have h₃ : (N:ℝ) ≤ 7*((N/4:ℕ):ℝ) := by exact_mod_cast (show N ≤ 7*(N/4) by omega)
    linarith only [h₂,h₃]
  apply (div_le_div_of_nonneg_right (c.tTest hn hl hD hpos ht) (B_pos hn _ _).le).trans
  apply le_trans _ (div_le_div_of_nonneg_right hmain hv.le)
  change c.tL N F / B .first N c.z ≤ c.tL N F / ((N:ℝ)/6) / V N c.z
  rw [B]
  exact le_of_eq (by ring)
end MidInput
end
section
open SpectralChen.Intervals.Fourier (spacing)
open Real Finset
variable {c : Cell} {N d : ℕ} {H S G m y M t ratio : ℝ}
open SpectralChen.Intervals SmoothingLimit
theorem Rate.wide (hH : 135 ≤ H) (h : ∀ d : ℕ, c.T5 d 0.288 2.17) :
    Rate c H 0.8 := by
  refine ⟨by norm_num,fun d hd => ⟨0.288,2.17,2.17+0.288*(H/2),by norm_num,by norm_num,h d,
    by linarith only [hH],by linarith only [hd],?_⟩⟩
  unfold moment Moment.price
  nlinarith only [sq_nonneg (H-135), hH]
set_option maxHeartbeats 5000000 in
theorem Rate.wide_control (hr : Rate c H ratio) (hL : 135 ≤ log N) (hn : 0 < N) (hz : 2 ≤ c.z) {D : ℝ}
    (hD : 2 ≤ D) (hY : D ≤ exp (c.Y-c.h)) (hd : d ∣ Cell.P D) (hc : N.Coprime d)
    (hS : Fourier.mass (c.short N) ≤ S)
    (hH : c.b ≤ H) (hd' : log d ≤ H/2) :
    |c.tL N (Cell.residue N d) - c.tL N (Cell.reference d)| / ((N:ℝ)/6) ≤
      adjustKernel ratio c N H S d := by
  have hN : 0 < (N:ℝ) := by positivity
  have hS' : 0 ≤ S := le_trans (by unfold Fourier.mass; positivity) hS
  have hb := c.bpos
  have hH' := hb.trans_le hH
  obtain ⟨J,B₁,C,hj,hb₁,ht,hLJ,hC,hprice⟩ := hr.cap d hd'
  have hm := c.tT8_T9_two (ChenTent.Late.band (ChenTent.Late.Core.Chord.large_nat (N:=N) (by linarith only [hL]))) hn hz hD hY hd hc hj hb₁ ht hLJ hC
  have hcost : c.cost N d ≤ √S + √(2*exp (c.b-2*c.Y)/d) := by
    have ha := add_le_add hS (div_le_div_of_nonneg_right (c.spacing_finite N)
      (by positivity : (0:ℝ) ≤ d))
    refine Real.sqrt_le_iff.mpr ⟨by positivity,ha.trans ?_⟩
    rw [add_sq,Real.sq_sqrt hS',Real.sq_sqrt (by positivity)]
    linarith only [show 0 ≤ 2 * √S * √(2*exp (c.b-2*c.Y)/d) by positivity]
  apply (div_le_div_of_nonneg_right hm (by positivity : 0 ≤ (N:ℝ)/6)).trans
  trans (3*c.b/(2*√(N:ℝ))) * (2*Moment.price C J) * c.cost N d
  · apply le_of_eq
    have hs' := sqrt_pos.mpr hN
    field_simp
    rw [Real.sq_sqrt hN.le]
    ring
  have h₁ : 0 ≤ c.cost N d := Real.sqrt_nonneg _
  have h₂ : 0 ≤ 2 * Moment.price C J := by
    have : 0 ≤ C := le_trans (by positivity) hLJ
    unfold Moment.price
    positivity
  have h₃ := moment_nonneg hH'.le
  have h₄ := hr.pos
  refine le_trans (mul_le_mul (mul_le_mul (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hH (by norm_num)) (by positivity)) hprice h₂ (by positivity))
    hcost h₁ (by positivity)) ?_
  exact le_of_eq (by unfold adjustKernel kernel; ring)
end
section
open SpectralChen.Intervals SmoothingLimit
open Real Finset SignedStep
variable {c : Cell} {N : ℕ} {P I J A : List ℕ} {ξ t H S G m M w C key ratio m₀ : ℝ}
namespace MidInput
variable (h : MidInput c N P C M) (r : PriceInput c N P ξ t H S G m₀ M)
include h r
set_option maxHeartbeats 5000000 in
theorem deep_product_cost (hL : 135 ≤ log N) (haR : Rate c H ratio) (he : P ++ seven = J ++ I) (ha : A.Sublist J)
    (ht : log A.prod + log I.prod ≤ t) :
    ProductBound N (tReflection c N - tReflectedRef c N P) (A ++ I) (adjustKernel ratio c N H S) := by
  have hs : (A ++ I).Sublist (P ++ seven) := by rw [he]; exact ha.append (List.Sublist.refl I)
  have hp : ∀ p ∈ A ++ I, Nat.Prime p := fun p hm => (h.primes p (hs.subset hm)).1
  intro L hd hl ha'
  have hsub := List.Subset.trans hl hs.subset
  have hpr := fun p hm => hp p (hl hm)
  have hprod : L.prod ∣ (A ++ I).prod := by
    obtain ⟨K,hk,hj⟩ := List.subperm_iff.mp (List.subperm_of_subset hd hl)
    rw [← hk.prod_eq]
    exact hj.prod_dvd_prod
  have hb : log L.prod ≤ H/2 := by
    have hle := Nat.le_of_dvd (list_primes_pos hp) hprod
    have hlp := list_primes_pos hpr
    have h₁ := list_primes_pos (J:=A) fun p hm => hp p (by simp [hm])
    have h₂ := list_primes_pos (J:=I) fun p hm => hp p (by simp [hm])
    have hl' := log_le_log (Nat.cast_pos.mpr hlp) (Nat.cast_le.mpr hle)
    rw [List.prod_append,Nat.cast_mul,log_mul (by positivity) (by positivity)] at hl'
    linarith only [hl',ht,r.time,r.height,r.within]
  have hdiv : L.prod ∣ Cell.P (exp ξ) := by
    have e : L.prod = ∏ p ∈ L.toFinset, p := by
      clear * - hd
      induction L with
      | nil => simp
      | cons p L ih =>
        obtain ⟨h,hn⟩ := List.nodup_cons.mp hd
        rw [List.prod_cons,List.toFinset_cons,prod_insert (by simpa using h),ih hn]
    rw [e]
    apply prod_dvd_prod_of_subset _ _ (fun t : ℕ => t)
    intro p hp'
    have hm := hsub (List.mem_toFinset.mp hp')
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor (r.range p hm))),
      h.primes p hm⟩
  have hc : N.Coprime L.prod := list_coprime fun p hm =>
    ((hpr p hm).coprime_iff_not_dvd.mpr (ha' p hm)).symm
  rw [tReflected_trace h.nodup hd hsub hpr ha',abs_div,
    abs_of_nonneg (by positivity : 0 ≤ (N:ℝ)/6)]
  exact haR.wide_control hL h.positive h.cutoff r.upper (exp_le_exp.mpr r.width)
    hdiv hc r.short r.height hb
set_option maxHeartbeats 5000000 in
theorem deep_update (hL : 135 ≤ log N) (haR : Rate c H ratio) (hm : 0 < m) (hM : ratio*m ≤ M) {U : Bounds} (he : P ++ seven = J ++ I)
    (hc : Covers (tReflectedSample c N P key C) (M/0.2814) t w J I U) :
    Covers (tReflectedSample c N P key C) (M/0.2814) t w J I (reprice w H S G m I U) := by
  let V : Bounds := fun k =>
    let x := 2^I.length / v I * debit H S G m (k*w)
    (x,x)
  have hH := c.bpos.le.trans r.height
  have hi : I.Sublist (P ++ seven) := by rw [he]; exact List.sublist_append_right _ _
  have hv := (prob_range (N:=N) (h.nodup.sublist hi)
    (fun p hm => (h.primes p (hi.subset hm)).2)).2.2
  have hp : ∀ (d : ℕ), 0 < d → ∀ k : ℕ, log I.prod ≤ k*w → k*w ≤ t - log d →
      1.00001 * 2 ^ I.length / v I * (d * adjustKernel ratio c N H S d / M) ≤
        Min.min (V k).1 (V k).2 := by
    intro d hd k _ hk
    simp only [V,min_self]
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (adjust_payment (S:=S) haR.pos h.positive hd hH r.time hm hM r.gap hk)
      (by positivity : 0 ≤ 2^I.length / v I))
    exact le_of_eq (by ring)
  have hh := h.price (B:=V) (key:=key) r.length (fun _ => h.deep_product_cost r hL haR he)
    (adjust_kernel_cost haR.pos.le _ _ _ hH) he hp
  intro A ha ha' k hk
  have hu := hc A ha ha' k hk
  unfold reprice
  split
  · rename_i hle
    have hx := hh A ha k hle hk
    exact ⟨le_min hu.1 hx.1,le_min hu.2 hx.2⟩
  · exact hu
end MidInput
variable {U : Bounds}
set_option maxHeartbeats 5000000 in
theorem deep_reflected_head {c : Cell} {N : ℕ} {P : List ℕ} {ξ S G m M C key : ℝ}
    (h : MidInput c N P C M) (r : PriceInput c N P ξ t H S G m₀ M)
    (hL : 135 ≤ log N) (haR : Rate c H ratio) (hm : 0 < m) (hM : ratio*m ≤ M)
    (he : P ++ seven = J ++ I)
    (hh : Head 1.007 w H (13*H) (productPrice w H S G m) I U) :
    Covers (tReflectedSample c N P key C) (M/0.2814) t w J I U := by
  have hcap := h.finite_product_cap (key:=key)
  exact hh.covers hcap.coeff (r.time.trans (by linarith only [r.within,r.height]))
    he hcap.odd hcap.cap_bound (h.product_seed r.height) (fun he hc => h.deep_update r hL haR hm hM he hc)
end
end SpectralChen.Resolvent.Finite
namespace SignedReflection.Reciprocal.S09.Deep
open SpectralChen.Lanes SpectralChen.Resolvent SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows (V V_pos B B_pos)
open SignedReflection.Reciprocal.Clock (P P_seven_nodup)
open Real Targets SpectralChen.Intervals
open scoped Classical
variable {r : Row} {z : OpeningGroup} {N t : ℕ} {ξ : ℝ} {c : Cell}
structure Scene (N : ℕ) (c : Cell) (ξ : ℝ) : Prop where
  large : 135 ≤ log N
  limited : log N ≤ 180
  top : c.b = log N
  width : c.h = 1/64
  start : 0.089 * log N ≤ c.Z
  stop : c.Z ≤ 0.09 * log N
  floor : log N/3 ≤ c.Y-c.h
  ceil : c.Y ≤ 0.35 * log N
  early : 0.126 * log N ≤ ξ
  late : ξ ≤ 0.20 * log N
namespace Scene
variable (d : Scene N c ξ)
include d
set_option maxHeartbeats 5000000 in
lemma short_mass (G : GRH) : Fourier.mass (c.short N) ≤ 1.4 := by
  have hL := d.large
  have ha : 9.875 ≤ 0.089*log N := by linarith
  have hb : 0.089*log N ≤ log N/3 := by linarith
  have h₁ := S09.t2_grid G ha hb
    (c.short N) (by
      intro p hp
      obtain ⟨hpr,hz,hu⟩ := ChenTent.Late.Deep.short_interval c d.top d.start
        (by linarith [d.floor,d.width]) hp
      have hp₀ : (0:ℝ) < p := by exact_mod_cast hpr.pos
      exact ⟨hpr,((lt_log_iff_exp_lt hp₀).mp hz).le,(log_le_iff_le_exp hp₀).mp hu⟩)
  have h₂ : log (log N/3 / (0.089*log N)) ≤ log ((2:ℝ)^2) := by
    apply log_le_log (div_pos (by linarith) (by linarith))
    rw [div_le_iff₀ (by linarith)]
    linarith
  rw [log_pow] at h₂
  norm_num only [Nat.cast_ofNat] at h₂
  unfold Fourier.mass
  linarith only [h₁,h₂,Real.log_two_lt_d9]
set_option maxHeartbeats 5000000 in
lemma input (G : GRH) : MidInput c N (P ξ) (S09.scale12 N c) 0.28020 := by
  have hL := d.large
  have hn : 0 < N := by have := ChenTent.Late.Core.Chord.large_nat (N:=N) (by linarith only [hL]); omega
  have hz : 9.875 ≤ c.Z := by linarith [d.start]
  have hz₁ : 12 ≤ c.Z := by linarith [d.start]
  have hcut : 2 ≤ c.z := cut_big hz
  have hξ : 9.875 ≤ ξ := by linarith [d.early]
  have hm : c.Z ≤ ξ := by linarith [d.early,d.stop]
  have hw : ξ ≤ c.Y-c.h := by linarith [d.floor,d.late]
  have hpr : ∀ p, p ∈ P ξ ++ seven ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ exp ξ :=
    fun _ => Grid.mem_P_seven hξ
  refine ⟨hn,by linarith,by linarith [d.top],by norm_num,hcut,hm.trans hw,
    by linarith [d.top,d.floor,d.width],P_seven_nodup ξ,
    fun p hp => ⟨((hpr p).mp hp).1,((hpr p).mp hp).2.1⟩,?_,S09.scale12_pos G c hz₁ N,?_,?_⟩
  · apply le_trans _ (mul_le_mul_of_nonneg_left (Grid.v_lower G hξ) (log_natCast_nonneg N))
    rw [←mul_div_assoc,le_div_iff₀ (by linarith)]
    linarith only [d.late,hL]
  · rw [mul_comm]
    exact ChenTent.Late.Deep.cell_main G hL d.limited c d.top d.start d.floor
  · exact reflected_survival12 d.top.ge hz₁ (by linarith [d.top,d.width,d.floor,d.start])
      hm hw hcut (hm.trans hw) (P_seven_nodup ξ) (P_seven_nodup c.Z) hpr
      (fun _ => Grid.mem_P_seven hz)
end Scene
end SignedReflection.Reciprocal.S09.Deep
namespace ChenTent.TAux
namespace Clock
open Real
open SignedReflection.Targets SpectralChen.Intervals.Rows.Quadratic
open scoped Classical
variable {N X n d f : ℕ}
open Spectral (principal)
set_option maxHeartbeats 5000000 in
lemma raw_bound [NeZero f] (hx : 10^8 ≤ X)
    (hn : 4*X ≤ N) {l : ℝ} (hl : 10 ≤ l) (hf : log f ≤ l)
    {χ : DirichletCharacter ℂ f} (hp : χ.IsPrimitive) :
    ‖transform N (raw X) χ - center X f‖ ≤ 36 + 1.2575 * √N + 1.875 * √N * l := by
  have hx' : 4*(X:ℝ) ≤ N := by exact_mod_cast hn
  have hs₁ : √X ≤ 0.5 * √N := by
    rw [Real.sqrt_le_left (by positivity),mul_pow,Real.sq_sqrt (by positivity)]
    linarith only [hx']
  have hnx : 3*X ≤ N := by omega
  have hn' : 10^8 ≤ N := by omega
  rw [raw_transform hnx]
  by_cases hq : f = 1
  · subst f
    have h1 := principal hp (by omega : 0 < X) (by omega) hn'
    have h2 := principal hp (by omega : 0 < 2*X) (by omega) hn'
    have h3 := principal hp (by omega : 0 < 3*X) (by omega) hn'
    rw [center_eq,show Q X χ - 8 * Q (2*X) χ + 9 * Q (3*X) χ -
        (centerTerm X 1 - 8 * centerTerm (2*X) 1 + 9 * centerTerm (3*X) 1) =
        (Q X χ - centerTerm X 1) - 8 * (Q (2*X) χ - centerTerm (2*X) 1) +
          9 * (Q (3*X) χ - centerTerm (3*X) 1) by ring]
    apply (norm_add_le _ _).trans
    apply (add_le_add (norm_sub_le _ _) le_rfl).trans
    rw [norm_mul,norm_mul]
    norm_num
    linarith only [h1,h2,h3,mul_le_mul_of_nonneg_left hl (sqrt_nonneg (N:ℝ)),sqrt_nonneg (N:ℝ)]
  rw [Q_eq_closed (by omega) χ,Q_eq_closed (by omega) χ,Q_eq_closed (by omega) χ,
    center,ite_eq_right hq,sub_zero]
  push_cast
  have hx'' : (2:ℝ) ≤ X := by exact_mod_cast (show 2 ≤ X by omega)
  apply (tent_psi lines.complete hq hp hx'').trans
  linarith only [Middle.root_size hn',hs₁,
    mul_le_mul_of_nonneg_right hs₁ (log_natCast_nonneg f),
    mul_le_mul_of_nonneg_left hf (sqrt_nonneg (N:ℝ))]
set_option maxHeartbeats 5000000 in
lemma clean_bound [NeZero d] (hL : 106 ≤ Real.log N) (hdx : d ≤ N/4) {l : ℝ} (hl : 10 ≤ l) (hd : log d ≤ l)
    (χ : DirichletCharacter ℂ d) :
    ‖transform N (clean N (N/4)) χ - center (N/4) χ.conductor‖ ≤
      2.69 * √N + 1.875 * √N * l := by
  have hn := Middle.size hL
  have hx : 10^8 ≤ N/4 := by omega
  have hf : log (χ.conductor:ℝ) ≤ l :=
    (log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero χ.conductor_ne_zero))
      (Nat.cast_le.mpr (Nat.le_of_dvd (NeZero.pos _) χ.conductor_dvd_level))).trans hd
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have h1 := clean_cost (N:=N) (X:=N/4) hL (by omega) (by omega) (NeZero.pos _) hdx χ rfl
  have h2 := raw_bound hx (by omega : 4*(N/4) ≤ N) hl hf χ.primitiveCharacter_isPrimitive
  apply (norm_sub_le_norm_sub_add_norm_sub _
    (transform N (raw (N/4)) χ.primitiveCharacter) _).trans
  have hs := ChenLoghat.Correction.large_root (by linarith only [hL] : 21 ≤ Real.log N)
  linarith only [h1,h2,hs.1,hs.2]
end Clock
end ChenTent.TAux
namespace SignedReflection
namespace Packets.HalfLine.TFlex
open SpectralChen.Intervals.Rows hiding Bounds Fits
open SpectralChen.Intervals.Rows.Quadratic
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent SpectralChen.Resolvent.Finite
open SpectralChen.SignedStep
open SpectralChen.Lanes (outerList view shift_time val antiCheck)
open SignedReflection.Packets.FinitePrime (Base)
open SignedReflection.Reciprocal.S09 (Row ordinaryReading)
open SignedReflection.Reciprocal.Clock (P P_seven_nodup)
open SignedReflection.Targets
open Real Finset
open scoped Classical
open SpectralChen.Intervals.Rows.Quadratic.Local
open TFinite (weight average data observe support lattice prime_reading tS tDebit t_active cost)
section
variable {N d q b k : ℕ} {H R z t h l r w : ℝ} {P J I K A : List ℕ} {U : Bounds}
section
lemma support_quarter [NeZero d] (hL : 106 ≤ log N) (hdx : d ≤ N/4) :
    Support N d (TFinite.weight N) := by
  have hn := ChenTent.Middle.size hL
  intro n _ he
  have hc : ChenTent.clean N (N/4) n ≠ 0 := by
    intro h
    exact he (by simp [TFinite.weight,h])
  obtain ⟨hp,_,_,_,_⟩ := ChenTent.clean_support (by omega) hc
  have ht : ChenTent.tent (N/4) n ≠ 0 := fun h => hc (by simp [ChenTent.clean,ChenTent.raw,h])
  have hx := (ChenTent.tent_support (by omega : 0 < N/4) ht).1
  exact hp.coprime_iff_not_dvd.mpr fun hv => hx.not_ge
    ((Nat.le_of_dvd (NeZero.pos d) hv).trans hdx)
set_option maxHeartbeats 5000000 in
lemma band_price [NeZero d] (hL : 106 ≤ log N) (hdx : d ≤ N/4)
    (hl : 10 ≤ l) (hd : log d ≤ l) :
    Band N d (TFinite.weight N) ((N:ℝ)/6) (√N * (0.625*l + 0.90)) := by
  have hn := ChenTent.Middle.size hL
  intro χ
  have hχ := ChenTent.TAux.Clock.clean_bound hL hdx hl hd χ
  have he : transform N (TFinite.weight N) χ =
      transform N (ChenTent.clean N (N/4)) χ / 3 := by
    unfold transform TFinite.weight
    rw [sum_div]
    apply sum_congr rfl
    intro n _
    push_cast
    ring
  have hc : ‖ChenTent.center (N/4) χ.conductor / 3 -
      (if χ = 1 then (((N:ℝ)/6:ℝ):ℂ) else 0)‖ ≤ 1 := by
    unfold ChenTent.center
    simp only [← DirichletCharacter.eq_one_iff_conductor_eq_one]
    split
    · rw [show (2*(↑(N/4:ℕ):ℂ)/3 - (((N:ℝ)/6:ℝ):ℂ)) =
          ((2*(↑(N/4:ℕ):ℝ)/3 - (N:ℝ)/6:ℝ):ℂ) by push_cast; ring,
          Complex.norm_real,Real.norm_eq_abs,abs_le]
      have hu' : (N:ℝ) ≤ 4*((N/4:ℕ):ℝ)+3 := by exact_mod_cast (show N ≤ 4*(N/4)+3 by omega)
      have hl : 4*((N/4:ℕ):ℝ) ≤ N := by exact_mod_cast (show 4*(N/4) ≤ N by omega)
      constructor <;> linarith only [hu',hl]
    · norm_num
  rw [he]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (ChenTent.center (N/4) χ.conductor/3) _).trans
  rw [←sub_div,norm_div]
  norm_num at hc ⊢
  have hs := ChenTent.Middle.root_size (by omega : 10^8 ≤ N)
  linarith only [hχ,hc,hs]
end
section
open ChenLoghat.Wide
open ChenLoghat.Wide.Mixed (trim poly W Source pass main alpha beta)
section
def slope (N : ℕ) (I : List ℕ) := 2^I.length * v I * √N * 0.625
def baseFee (l : ℝ) (I : List ℕ) := 0.625*(l+log I.prod/2) + 0.90
def fees (l : ℝ) (I J : List ℕ) (k : ℕ) :=
  (2:ℝ)^I.length * (alpha k J * baseFee l I + 0.625*beta k J)
set_option maxHeartbeats 5000000 in
theorem inlet (hL : 106 ≤ log N) (hl : 10 ≤ l) (hd : log d ≤ l) (hne : 0 < d)
    (hnd : (J ++ I).Nodup) (hp : ∀ p ∈ J ++ I, p.Prime ∧ 3 ≤ p ∧ p.Coprime d)
    (hc : (J ++ I).prod*d ≤ N/4) :
    Source N (masked N I (TFinite.weight N)) J d (prob N I * ((N:ℝ)/6))
      (2^I.length * v I * √N * baseFee l I) (slope N I) := by
  have hi : ∀ p ∈ I, p.Prime ∧ 3 ≤ p ∧ p.Coprime d :=
    fun p hh => hp p (List.mem_append_right _ hh)
  have hj : ∀ p ∈ J, p.Prime := fun p hh => (hp p (List.mem_append_left _ hh)).1
  have hI := list_primes_pos (fun p hh => (hi p hh).1)
  have hJ := list_primes_pos hj
  rw [List.prod_append,mul_comm J.prod,mul_assoc] at hc
  have : NeZero (I.prod*(J.prod*d)) := ⟨(Nat.mul_pos hI (Nat.mul_pos hJ hne)).ne'⟩
  have hsup := support_quarter hL hc
  constructor
  · exact fun n hn hw => hsup.drop n hn (left_ne_zero_of_mul hw)
  · intro e he
    have hepos := Nat.pos_of_dvd_of_pos he hJ
    have hdep := Nat.mul_pos hepos hne
    have : NeZero (e*d) := ⟨hdep.ne'⟩
    have hdv : e*d ∣ J.prod*d := Nat.mul_dvd_mul_right he d
    have hs : Support N (I.prod*(e*d)) (TFinite.weight N) :=
      fun n hn hw => (hsup n hn hw).of_dvd_right (Nat.mul_dvd_mul_left _ hdv)
    obtain ⟨_,hnt,hdis⟩ := List.nodup_append.mp hnd
    have hi' : ∀ p ∈ I, p.Prime ∧ 3 ≤ p ∧ p.Coprime (e*d) := by
      intro p ht
      obtain ⟨h₁,h₂,h₃⟩ := hi p ht
      exact ⟨h₁,h₂,Nat.coprime_mul_iff_right.mpr
        ⟨(head_coprime h₁ (fun hh => hdis p hh p ht rfl) hj).of_dvd_right he,h₃⟩⟩
    have hb : 0 ≤ √N*(0.625*(l+log e)+0.90) := by
      apply mul_nonneg (sqrt_nonneg _)
      linarith only [hl, log_natCast_nonneg e]
    have hlocal : ∀ f : ℕ, f ∣ I.prod → Band N (f*(e*d)) (TFinite.weight N)
        ((N:ℝ)/6) (√N*(0.625*(l+log e)+0.90) + √N*0.625 * log f) := by
      intro f ht
      have hpos := Nat.pos_of_dvd_of_pos ht hI
      have : NeZero (f*(e*d)) := ⟨(Nat.mul_pos hpos hdep).ne'⟩
      have h₁ := Nat.le_of_dvd (Nat.mul_pos hI (Nat.mul_pos hJ hne)) (Nat.mul_dvd_mul ht hdv)
      have h₂ : 10 ≤ l+log e+log f := by
        linarith only [hl,log_natCast_nonneg e,log_natCast_nonneg f]
      have h₃ : log ↑(f*(e*d):ℕ) ≤ l+log e+log f := by
        rw [Nat.cast_mul,Nat.cast_mul,log_mul (by positivity) (by positivity),
          log_mul (by positivity) (by positivity)]
        linarith only [hd]
      apply (band_price hL (h₁.trans hc) h₂ h₃).widen
      exact le_of_eq (by ring)
    apply (Band.ladder hnt hi' hb (show 0 ≤ √N*0.625 by positivity) hlocal hs).widen
    unfold baseFee slope
    exact le_of_eq (by ring)
set_option maxHeartbeats 5000000 in
theorem mix (hL : 106 ≤ log N) (hl : 10 ≤ l) (hd : log d ≤ l) (hne : 0 < d)
    (hnd : (J ++ I).Nodup) (hp : ∀ p ∈ J ++ I, p.Prime ∧ 3 ≤ p ∧ p.Coprime d)
    (hc : (J ++ I).prod*d ≤ N/4) (hN : N.Coprime d)
    (hs : (J.map g).sum ≤ 1) (k : ℕ) :
    |ap N d (W N (masked N I (TFinite.weight N)) k J []) -
      prob N I * ((N:ℝ)/6) * main k J / d.totient| ≤ v I * √N * fees l I J k := by
  have h := inlet hL hl hd hne hnd hp hc
  have : NeZero d := ⟨hne.ne'⟩
  have hh : ∀ p ∈ J, p.Prime ∧ 3 ≤ p ∧ p.Coprime d :=
    fun p h' => hp p (List.mem_append_left _ h')
  have hm' := pass h (List.nodup_append.mp hnd).1 hh (R:=[]) (by simp) (by simpa using hs) k
  have hb := hm'.ap_bound hN
  simp only [Mixed.A,Mixed.D,Mixed.smooth,List.map_nil,List.append_nil] at hb
  apply hb.trans
  unfold slope fees alpha beta
  exact le_of_eq (by ring)
end
section
def sg (rev : Bool) : ℝ := if rev then -1 else 1
def parity (rev : Bool) (j : ℕ) : Prop := if rev then j=1 ∨ j=3 else j=0 ∨ j=2
def bias (rev : Bool) (j : ℕ) (J : List ℕ) := sg rev * (main j J / v J - 1)
variable {rev : Bool} {j : ℕ}
lemma orientation (hr : parity rev j) (L : List ℝ) (hh : ∀ x ∈ L, 0 ≤ x ∧ x ≤ 1) :
    sg rev * (L.map (fun y => 1-y)).prod ≤ sg rev * poly j L := by
  obtain ⟨_,h₀,h₁,h₂,h₃⟩ := Mixed.poly_sandwich L hh
  cases rev
  · change j=0 ∨ j=2 at hr
    rcases hr with rfl|rfl <;> simp only [sg,Bool.false_eq_true,ite_false,one_mul]
    · exact h₀
    · exact h₂
  · change j=1 ∨ j=3 at hr
    rcases hr with rfl|rfl <;> simp only [sg,ite_true,neg_one_mul,neg_le_neg_iff]
    · exact h₁
    · exact h₃
lemma bias_pos (hr : parity rev j) (hJ : ∀ p ∈ J, 3 ≤ p) (hv : 0 < v J) :
    0 ≤ bias rev j J := by
  have h : ∀ x ∈ J.map g, 0 ≤ x ∧ x ≤ 1 := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    exact ⟨(g_pos (hJ _ hp)).1.le,(g_pos (hJ _ hp)).2.le⟩
  have he : ((J.map g).map (fun y => 1-y)).prod = v J := by
    clear * - J
    induction J with
    | nil => simp [v]
    | cons p J ih => rw [List.map_cons,List.map_cons,List.prod_cons,ih,v]
  have ht := orientation hr _ h
  rw [he] at ht
  unfold bias Mixed.main
  field_simp
  linarith only [ht]
set_option maxHeartbeats 5000000 in
lemma clip (hn : 4 ≤ N) (hJ : ∀ p ∈ J, 3 ≤ p) (hd : J.Nodup)
    (hr : parity rev j) :
    v J * (sg rev * ap N d (masked N (J ++ I) (TFinite.weight N))) ≤
      prob N J * (sg rev * ap N d (W N (masked N I (TFinite.weight N)) j J [])) := by
  have hp := prob_range (N:=N) hd hJ
  have hprob := hp.2.2.le.trans hp.1
  unfold ap
  simp only [mul_sum]
  apply sum_le_sum
  intro n hn'
  by_cases hh : d ∣ N-n
  · rw [ite_eq_left hh,ite_eq_left hh]
    have hm := mem_range.mp hn'
    have hw : 0 ≤ masked N I (TFinite.weight N) n := by
      rw [masked, mask_value _ hm, TFinite.weight]
      exact mul_nonneg (div_nonneg (ChenTent.clean_nonneg (by omega : 0 < N/4) N n)
        (by norm_num)) (ite_nonneg zero_le_one le_rfl)
    have hh' : ∀ x ∈ J.map (trim N n), 0 ≤ x ∧ x ≤ 1 := by
      intro x hx
      obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hx
      unfold trim
      split
      · exact ⟨(g_pos (hJ _ hp')).1.le,(g_pos (hJ _ hp')).2.le⟩
      · split <;> norm_num
    have ha := mul_le_mul_of_nonneg_left (orientation hr _ hh') (mul_nonneg hprob hw)
    rw [mul_left_comm (v J),Mixed.identity J I hd hm]
    simp only [W,Mixed.smooth,List.map_nil,List.append_nil]
    linarith only [ha]
  · rw [ite_eq_right hh,ite_eq_right hh]
    simp
lemma fees_pos (hJ : ∀ p ∈ J, 3 ≤ p) (hl : 10 ≤ l) (I : List ℕ) (j : ℕ) :
    0 ≤ fees l I J j := by
  obtain ⟨ha,hb⟩ := Mixed.cost_nonneg hJ j
  have ht : 0 ≤ baseFee l I := by
    unfold baseFee
    linarith only [hl,log_natCast_nonneg I.prod]
  unfold fees
  positivity
end
section
variable {rev : Bool} {j : ℕ} {L : List ℕ}
section
set_option maxHeartbeats 5000000 in
lemma focal {C : ℝ} (hJc : prob N J ≤ C * v J) (hL : 106 ≤ log N) (hl : 10 ≤ l) (hd : log d ≤ l) (hne : 0 < d)
    (hnd : (J ++ I).Nodup) (hp : ∀ p ∈ J ++ I, p.Prime ∧ 3 ≤ p ∧ p.Coprime d)
    (hc : (J ++ I).prod*d ≤ N/4) (hN : N.Coprime d)
    (hs : (J.map g).sum ≤ 1) (hr : parity rev j) :
    sg rev * (ap N d (masked N (J ++ I) (TFinite.weight N)) -
      prob N (J ++ I) * ((N:ℝ)/6) / d.totient) ≤
      prob N (J ++ I) * ((N:ℝ)/6) / d.totient * bias rev j J +
      C * (v I * √N * fees l I J j) := by
  have hn := ChenTent.Middle.size hL
  have hJ : ∀ p ∈ J, 3 ≤ p := fun p ht => (hp p (List.mem_append_left _ ht)).2.1
  have hI : ∀ p ∈ I, 3 ≤ p := fun p ht => (hp p (List.mem_append_right _ ht)).2.1
  obtain ⟨hJd,hId,_⟩ := List.nodup_append.mp hnd
  obtain ⟨a,_,c⟩ := prob_range (N:=N) hJd hJ
  have hpj := c.le.trans a
  have hvi := (prob_range (N:=N) hId hI).2.2
  have ht := clip (d:=d) (I:=I) (by omega : 4 ≤ N) hJ hJd hr
  have hm := mix hL hl hd hne hnd hp hc hN hs j
  have hu : sg rev * (ap N d (W N (masked N I (TFinite.weight N)) j J []) -
      prob N I * ((N:ℝ)/6) * main j J / d.totient) ≤ v I * √N * fees l I J j := by
    cases rev
    · simpa [sg] using (abs_le.mp hm).2
    · simp only [sg,ite_true,neg_one_mul]; linarith only [(abs_le.mp hm).1]
  have hfee := fees_pos hJ hl I j
  have hr' := (mul_le_mul_of_nonneg_left hu hpj).trans
    (mul_le_mul_of_nonneg_right hJc (by positivity))
  apply le_of_mul_le_mul_left _ c
  rw [Mixed.prob_mul N hnd,bias,
    show v J * (prob N J * prob N I * ((N:ℝ)/6) / d.totient *
        (sg rev * (main j J / v J - 1)) + C * (v I * √N * fees l I J j)) =
      prob N J * prob N I * ((N:ℝ)/6) / d.totient *
        (sg rev * (main j J - v J)) + C * v J * (v I * √N * fees l I J j) by
          have hf := Nat.totient_pos.mpr hne
          field_simp]
  simp only [div_eq_mul_inv] at ht hr' ⊢
  linarith only [ht,hr']
end
section
set_option maxHeartbeats 5000000 in
lemma quarter (hn : 0 < N) (hL : 106 ≤ log N) (hd : 0 < d)
    (h : log d ≤ log N/2) (hP : 0 < L.prod) (hl : log L.prod ≤ 40) :
    L.prod * d ≤ N/4 := by
  rw [Nat.le_div_iff_mul_le (by decide : 0 < 4)]
  have hp : log (4:ℝ) ≤ 2 := by
    rw [show (4:ℝ) = 2*2 by norm_num,log_mul (by norm_num) (by norm_num)]
    linarith only [Real.log_two_lt_d9]
  have ht : ((L.prod*d*4:ℕ):ℝ) ≤ N := by
    rw [← log_le_log_iff (by positivity) (by positivity),Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,
      log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)]
    linarith only [hp,h,hl,hL]
  exact_mod_cast ht
set_option maxHeartbeats 5000000 in
lemma subdensity (B : Base N q b z P) (hR : P ++ seven = K ++ (J ++ I)) :
    prob N J ≤ (data N q z P).C * v J := by
  have hd := B.nodup
  have ho : ∀ p ∈ P ++ seven, 3 ≤ p := fun p h => ((B.cover p).mp h).2.1
  have hv := (prob_range (N:=N) hd ho).2.2
  have hf : prob N (P ++ seven) = V N z := by
    have hu := reference_value (N:=N) (q:=1) hd B.cover
    simpa [primeReference,prob] using hu
  have hi := init_segment N hd ho hR
  rw [hf] at hi
  rw [hR] at hd ho
  have hj := (List.nodup_append.mp hd).2.1
  have hI := prob_range (N:=N) (List.nodup_append.mp hj).2.1
    (fun p h => ho p (List.mem_append_right _ (List.mem_append_right _ h)))
  have hJ := prob_range (N:=N) (List.nodup_append.mp hj).1
    (fun p h => ho p (List.mem_append_right _ (List.mem_append_left _ h)))
  rw [Mixed.prob_mul N hj,Mixed.v_mul J I] at hi
  change prob N J ≤ V N z / v (P ++ seven) * v J
  rw [div_mul_eq_mul_div,le_div_iff₀ hv]
  apply le_of_mul_le_mul_right _ hI.2.2
  have hh := mul_le_mul_of_nonneg_right hI.1
    (mul_nonneg (hJ.2.2.le.trans hJ.1) hv.le)
  linarith only [hh,hi]
structure Slice (N q : ℕ) (P K L A : List ℕ) (l : ℝ) : Prop where
  live : 0 < q*A.prod
  modBound : log ↑(q*A.prod:ℕ) ≤ l
  mask : P ++ seven = K ++ L
  nodup : L.Nodup
  good : ∀ p ∈ L, p.Prime ∧ 3 ≤ p ∧ p.Coprime (q*A.prod)
  limit : L.prod*(q*A.prod) ≤ N/4
  cop : N.Coprime (q*A.prod)
  mean : primeReference P q (joint N L A) =
    (prob N L * ((N:ℝ)/6) / (q*A.prod).totient) / ((N:ℝ)/6)
  obs : average N q (joint N L A) =
    ap N (q*A.prod) (masked N L (TFinite.weight N)) / ((N:ℝ)/6)
set_option maxHeartbeats 5000000 in
theorem slice (B : Base N q b z P) (hL : 106 ≤ log N)
    (hR : P ++ seven = K ++ L) (hA : A.Nodup) (hs : A ⊆ K) (ha : ∀ p ∈ A, ¬p ∣ N)
    (hf : log ↑(q*A.prod:ℕ) ≤ log N / 2) (hl : log ↑(q*A.prod:ℕ) ≤ l)
    (hsize : log L.prod ≤ 40) : Slice N q P K L A l := by
  have hk : A ⊆ P ++ seven := by rw [hR]; exact List.Subset.trans hs (List.subset_append_left _ _)
  have hi : L ⊆ P ++ seven := by rw [hR]; exact List.subset_append_right _ _
  obtain ⟨hj,hqj,_⟩ := B.arith hk
  obtain ⟨hip,_,_⟩ := B.arith hi
  have hd := B.nodup
  rw [hR] at hd
  obtain ⟨_,hid,hdis⟩ := List.nodup_append.mp hd
  have hh : ∀ p ∈ L, Nat.Prime p ∧ 3 ≤ p ∧ p.Coprime (q * A.prod) := by
    intro p hp
    refine ⟨hip p hp,((B.cover p).mp (hi hp)).2.1, Nat.coprime_mul_iff_right.mpr
        ⟨(B.clear p (hi hp)).symm,head_coprime (hip p hp) ?_ hj⟩⟩
    exact fun h' => hdis p (hs h') p hp rfl
  have hne := Nat.mul_pos B.positive (list_primes_pos hj)
  have hc := Nat.coprime_mul_iff_right.mpr ⟨B.unit,list_coprime (J:=A)
    (fun p hv => ((hj p hv).coprime_iff_not_dvd.mpr (ha p hv)).symm)⟩
  refine ⟨hne,hl,hR,hid,hh,quarter B.hn hL hne hf (list_primes_pos hip) hsize,
    hc,?_,TFinite.observe hqj hA hj ha⟩
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr B.hn
  have hφ : (0:ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr B.positive)
  have hφ' : (0:ℝ) < (A.prod.totient:ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (list_primes_pos hj))
  rw [joint_reference hR B.nodup hA hs ha,Nat.totient_mul hqj,Nat.cast_mul,← totient_list hA hj]
  field_simp
end
end
end
end
section
variable {t : ℝ} {J I A : List ℕ}
open ChenLoghat.Wide
open ChenLoghat.Wide.Mixed (trim poly W Source pass main alpha beta)
variable {rev : Bool}
namespace Perturbation
variable {D : Sample} {s cap k : ℝ} {R J I : List ℕ} (h : Lattice D s cap k R)
include h
set_option maxHeartbeats 5000000 in
theorem project (he : R = J ++ I) (ha : A.Sublist J) (hact : ∀ p ∈ A, ¬p ∣ D.N) :
    |E D I A - D.factor A * (D.μ (joint D.N I A) - D.μ₀ (joint D.N I A))| ≤
      4*D.lam 1*k*s ∧ D.factor A * D.μ₀ (joint D.N I A) ≤ v I * s := by
  have hc : 0 < D.C := lt_of_lt_of_le zero_lt_one h.scale
  have hs := h.coeff
  have hq := Nat.totient_pos.mpr h.conductor
  have hm : 0 < D.M := by unfold Sample.M; split <;> norm_num
  have hu : 0 < unitPrice D s := by unfold unitPrice; positivity
  have hk : 0 < k := lt_of_lt_of_le zero_lt_one h.budget
  have ho : ∀ p ∈ A, 3 ≤ p := fun p hp => h.odd p (by simp [he,ha.subset hp])
  have hG := g_product_pos ho
  have hcancel : D.factor A * (unitPrice D s * (A.map g).prod) = s / D.C := by
    unfold Sample.factor unitPrice
    rw [mul_mul_mul_comm,factor_cancel ho]
    field_simp
  have hf : 0 ≤ D.factor A :=
    nonneg_of_mul_nonneg_left (le_trans (by positivity) hcancel.ge) (mul_pos hu hG)
  have hbound : HitsBound D.N (restrictBy (D.μ - D.μ₀) (prefixMask D.N I)) A
      (k * unitPrice D s) := by
    intro K hj
    have hJ := g_product_pos (A:=K) fun p hp => ho p (hj.subset hp)
    have hact' := fun p hp => hact p (hj.subset hp)
    obtain ⟨a,b⟩ := h.actual J I K he (hj.trans ha) hact'
    obtain ⟨c,d,_⟩ := h.reference J I K he (hj.trans ha) hact'
    have hd := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hu.le h.budget) hJ.le
    change |D.μ (joint D.N I K) - D.μ₀ (joint D.N I K)| ≤ _
    exact abs_le.mpr ⟨by linarith only [a,d,hd],by linarith only [b,c]⟩
  obtain ⟨_,_,d⟩ := h.reference J I A he ha hact
  have hE := all_error hbound (mul_pos hk hu).le ho (lam_small h.large) 1
  let W := D.μ (joint D.N I A) - D.μ₀ (joint D.N I A)
  have hF : |E D I A - D.factor A * W| ≤ 4*D.lam 1*k*s := by
    unfold E SpectralChen.SignedStep.measure
    rw [←mul_sub,abs_mul,abs_of_nonneg hf]
    apply (mul_le_mul_of_nonneg_left hE hf).trans
    have hl := (lam_small h.large 1).1
    calc
      _ = (4*D.lam 1*k) * (D.factor A * (unitPrice D s * (A.map g).prod)) := by ring
      _ ≤ _ := by
        rw [hcancel]
        exact mul_le_mul_of_nonneg_left (div_le_self hs.le h.scale) (by positivity)
  refine ⟨hF,?_⟩
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left d hf
    _ = (D.C * v I) * (D.factor A * (unitPrice D s * (A.map g).prod)) := by ring
    _ = _ := by rw [hcancel]; field_simp
end Perturbation
set_option maxHeartbeats 5000000 in
theorem transfer_packet {D : Sample} {x fee cap κ : ℝ} {R : List ℕ}
    (h : Lattice D 1 cap κ R) (hs : 4*D.lam 1*κ ≤ 0.0003*v I)
    (hC : 1 ≤ D.C * D.M)
    (he : R = J ++ I) (ha : A.Sublist J) (hact : ∀ p ∈ A, ¬p ∣ D.N)
    (hp : ∀ p ∈ A, Nat.Prime p) (hv : 0 < v I) (hx : 0 ≤ x) (hf : 0 ≤ fee)
    (ht : ((D.Q*A.prod:ℕ):ℝ) / √D.N ≤ exp (-t))
    (hh : sg rev * ((D.μ - D.μ₀) (joint D.N I A)) ≤
      D.μ₀ (joint D.N I A) * x + D.C * D.M * v I * (6 / √D.N) * fee) :
    sg rev * value D 1 I A ≤ 0.0003 + x + 6 * fee * exp (-t) := by
  obtain ⟨h₁,h₂⟩ := Perturbation.project h he ha hact
  rw [mul_one] at h₁ h₂
  obtain ⟨hfn,hfc⟩ := factor_le D (by linarith only [hC]) hp
  have hu : D.factor A * (D.C * D.M) ≤ ((D.Q*A.prod:ℕ):ℝ) :=
    (le_div_iff₀ (by linarith only [hC])).mp hfc
  have hpkt : sg rev * (E D I A - D.factor A * (D.μ (joint D.N I A) - D.μ₀ (joint D.N I A))) ≤
      0.0003 * v I := by
    apply le_trans _ (h₁.trans hs)
    cases rev
    · simp only [sg,Bool.false_eq_true,ite_false,one_mul]; exact le_abs_self _
    · simp only [sg,ite_true,neg_one_mul]; exact neg_le_abs _
  have hz := ((div_le_div_of_nonneg_right hu (sqrt_nonneg (D.N:ℝ))).trans ht)
  have hf' := mul_le_mul_of_nonneg_left hz (show 0 ≤ 6 * v I * fee by positivity)
  have hx' := mul_le_mul_of_nonneg_right h₂ hx
  rw [LinearMap.sub_apply] at hh
  have h₃ := mul_le_mul_of_nonneg_left hh hfn
  rw [value,mul_one,←mul_div_assoc,div_le_iff₀ hv]
  simp only [div_eq_mul_inv] at hf' h₃
  linarith only [hpkt,hf',hx',h₃]
end
section
variable {N d q b k : ℕ} {H R z t h l r w : ℝ} {P J I K A : List ℕ} {U : Bounds}
open ChenLoghat.Wide
open ChenLoghat.Wide.Mixed (trim poly W Source pass main alpha beta)
section
variable {j : ℕ} {rev : Bool}
set_option maxHeartbeats 5000000 in
theorem direct_joint (B : Base N q b z P) (hL : 106 ≤ log N)
    (hl : 10 ≤ l) (S : Slice N q P K I A l) :
    |(average N q - primeReference P q) (joint N I A)| ≤
      2^I.length * v I * (6/√N * baseFee l I) := by
  have hd : ([] ++ I).Nodup := S.nodup
  have hw := mix hL hl S.modBound S.live hd S.good S.limit S.cop (by simp) 0
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr B.hn
  rw [LinearMap.sub_apply,S.obs,S.mean,←sub_div,abs_div,abs_of_pos (by positivity : 0 < (N:ℝ)/6)]
  have he : W N (masked N I (TFinite.weight N)) 0 [] [] = masked N I (TFinite.weight N) := by
    funext n
    simp [W,Mixed.smooth]
  rw [he] at hw
  simp only [Mixed.main,Mixed.poly_zero,mul_one,fees,Mixed.alpha,Mixed.beta,
    Mixed.disc_zero,mul_zero,add_zero,one_mul] at hw
  apply (div_le_div_of_nonneg_right hw (by positivity : 0 ≤ (N:ℝ)/6)).trans
  apply le_of_eq
  have hsqrt : 0 < √N := by positivity
  field_simp
  rw [Real.sq_sqrt hn.le]
  ring
set_option maxHeartbeats 5000000 in
theorem mixed_joint (B : Base N q b z P) (hL : 106 ≤ log N)
    (hl : 10 ≤ l) (S : Slice N q P K (J ++ I) A l)
    (hs : (J.map g).sum ≤ 1) (hr : parity rev j) :
    sg rev * ((average N q - primeReference P q) (joint N (J ++ I) A)) ≤
      primeReference P q (joint N (J ++ I) A) * bias rev j J +
      (data N q z P).C * (data N q z P).M * v (J ++ I) * (6/√N) * (fees l I J j / v J) := by
  have hm := focal (subdensity B S.mask) hL hl S.modBound S.live
    S.nodup S.good S.limit S.cop hs hr
  have hv := (prob_range (N:=N) (List.nodup_append.mp S.nodup).1
      (fun p h => (S.good p (List.mem_append_left _ h)).2.1)).2.2
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr B.hn
  have hsqrt : 0 < √N := by positivity
  have hd : (data N q z P).M = 1 := rfl
  rw [LinearMap.sub_apply,S.obs,S.mean,←sub_div,←mul_div_assoc,hd,mul_one,Mixed.v_mul]
  apply (div_le_div_of_nonneg_right hm (by positivity : 0 ≤ (N:ℝ)/6)).trans
  rw [add_div, mul_div_right_comm]
  apply add_le_add le_rfl
  apply le_of_eq
  field_simp
  rw [Real.sq_sqrt hn.le]
  ring
set_option maxHeartbeats 5000000 in
theorem direct (B : Base N q b z P) (hL : 106 ≤ log N)
    (hR : P ++ seven = K ++ I) (ha : A.Sublist K)
    (ht : t ≤ log N / 2) (hx : 0 ≤ k*h) (hf : Fits (data N q z P) t h A k)
    (hl : 10 ≤ l) (hl' : t-k*h ≤ l) (hsize : log I.prod ≤ 40) :
    |value (data N q z P) 1 I A| ≤
      6 * 1.00001 * 2^I.length * baseFee l I * exp (-(k*h)) := by
  let D := data N q z P
  have hsub : A ⊆ P ++ seven := by
    rw [hR]; exact List.Subset.trans ha.subset (List.subset_append_left _ _)
  have hsi : I ⊆ P ++ seven := by rw [hR]; exact List.subset_append_right _ _
  have hpa := (B.arith hsub).1
  have hamp := list_primes_pos hpa
  have hm := Nat.mul_pos B.positive hamp
  have hd := B.nodup
  rw [hR] at hd
  have hv := (prob_range (N:=N) (List.nodup_append.mp hd).2.1
    (fun p h' => ((B.cover p).mp (hsi h')).2.1)).2.2
  have hfi : (k:ℝ)*h ≤ t - log ((q*A.prod:ℕ):ℝ) := by
    change k*h ≤ t - D.logProduct A at hf
    rw [logProduct_eq D B.positive hpa] at hf
    exact hf
  have hfe : log ((q*A.prod:ℕ):ℝ) ≤ t-k*h := by linarith only [hfi]
  have hshift := shift_scale B.hn hm ht hfi
  have hb : 0 ≤ baseFee l I := by unfold baseFee; linarith only [hl,log_natCast_nonneg I.prod]
  have hdens : 1 ≤ D.C * D.M := B.density (key:=0)
  apply lift_price (D:=D) B.hn hdens hpa hv hshift hb
  have had := (List.nodup_append.mp hd).1.sublist ha
  have hL' : 42 ≤ D.L := B.low
  apply packet_price hL' had (fun p h' => ((B.cover p).mp (hsub h')).2.1) _ (by positivity)
  intro J hJ hs hact
  have hjs : J ⊆ K := List.Subset.trans hs ha.subset
  have hjp := (B.arith (List.Subset.trans hs hsub)).1
  have hj := Nat.mul_pos B.positive (list_primes_pos hjp)
  obtain ⟨L,hperm,hsub'⟩ := List.subperm_iff.mp (List.subperm_of_subset hJ hs)
  have hdv : J.prod ∣ A.prod := by rw [← hperm.prod_eq]; exact hsub'.prod_dvd_prod
  have hmn := Nat.mul_le_mul_left q (Nat.le_of_dvd hamp hdv)
  have hlog := log_le_log (Nat.cast_pos.mpr hj : (0:ℝ) < ↑(q*J.prod)) (Nat.cast_le.mpr hmn)
  have hcap : log ((q*J.prod:ℕ):ℝ) ≤ log N/2 := by linarith only [hlog,hfe,ht,hx]
  exact direct_joint B hL hl (slice B hL hR hJ hjs hact hcap (hlog.trans (hfe.trans hl')) hsize)
set_option maxHeartbeats 5000000 in
theorem optional (B : Base N q b z P) (hL : 106 ≤ log N)
    (hc : Lattice (data N q z P) 1 1.002 (3*log N) (P ++ seven))
    (hR : P ++ seven = K ++ (J ++ I)) (ha : A.Sublist K) (hact : ∀ p ∈ A, ¬p ∣ N)
    (ht : t ≤ log N / 2) (hx : 0 ≤ k*h) (hf : Fits (data N q z P) t h A k)
    (hl : 10 ≤ l) (hl' : t-k*h ≤ l) (hsize : log (J ++ I).prod ≤ 40)
    (hv : 0.19 ≤ v (J ++ I)) (hs : (J.map g).sum ≤ 1) (hr : parity rev j) :
    sg rev * value (data N q z P) 1 (J ++ I) A ≤
      0.0003 + bias rev j J + 6 * (fees l I J j / v J) * exp (-(k*h)) := by
  let D := data N q z P
  have hsub : A ⊆ P ++ seven := by
    rw [hR]; exact List.Subset.trans ha.subset (List.subset_append_left _ _)
  have hpa := (B.arith hsub).1
  have hm := Nat.mul_pos B.positive (list_primes_pos hpa)
  have hd := B.nodup
  rw [hR] at hd
  have hfi : (k:ℝ)*h ≤ t - log ((q*A.prod:ℕ):ℝ) := by
    change k*h ≤ t - D.logProduct A at hf
    rw [logProduct_eq D B.positive hpa] at hf
    exact hf
  have hfe : log ((q*A.prod:ℕ):ℝ) ≤ t-k*h := by linarith only [hfi]
  have hshift := shift_scale B.hn hm ht hfi
  have hcap : log ((q*A.prod:ℕ):ℝ) ≤ log N/2 := by linarith only [hfe,ht,hx]
  have hA := (List.nodup_append.mp hd).1.sublist ha
  have Hs := slice B hL hR hA ha.subset hact hcap (hfe.trans hl') hsize
  have ho : ∀ p ∈ J, 3 ≤ p := fun p h => (Hs.good p (List.mem_append_left _ h)).2.1
  have hvj := (prob_range (N:=N) (List.nodup_append.mp Hs.nodup).1 ho).2.2
  have hpkt : 4*D.lam 1*(3*log N) ≤ 0.0003*v (J ++ I) := by
    change 4*(1/(2^1*1000*(log N)^2))*(3*log N) ≤ _
    have hp : 0 < log N := by linarith
    apply le_trans _ (mul_le_mul_of_nonneg_left hv (by norm_num))
    field_simp
    linarith only [hL]
  exact transfer_packet hc hpkt (B.density (key:=0)) hR ha hact hpa
    (by linarith only [hv]) (bias_pos hr ho hvj) (div_nonneg (fees_pos ho hl I j) hvj.le)
    hshift (mixed_joint B hL hl Hs hs hr)
end
section
structure Tile where
  way : ℕ
  gate : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  deriving Repr
namespace Tile
def fee (m : Tile) (H : ℝ) := ((m.a:ℝ)*(H-80)+m.b)/10000000
def adj (m : Tile) := (m.c:ℝ)/10000000
def start (m : Tile) := (m.gate:ℝ)/256
def Verified (L : List ℕ) (m : Tile) : Prop :=
  m.gate ≤ 8192 ∧ log L.prod ≤ 40 ∧
  ((m.way = 0 ∧ ∀ H : ℝ, 106 ≤ H →
    6 * 1.00001 * 2^L.length * baseFee (H/2-m.start) L ≤ m.fee H) ∨
  (∃ (J I : List ℕ) (rev : Bool) (j : ℕ), L = J ++ I ∧
    m.way = (if rev then 2 else 1) ∧ parity rev j ∧ 0.19 ≤ v L ∧
    (J.map g).sum ≤ 1 ∧ 0.0003 + bias rev j J ≤ m.adj ∧
    ∀ H : ℝ, 106 ≤ H → 6 * (fees (H/2-m.start) I J j / v J) ≤ m.fee H))
def Enforces (m : Tile) (x y : ℝ) :=
  (m.way ≠ 2 → x ≤ y) ∧ (m.way ≠ 1 → -x ≤ y)
lemma Enforces.mono {m : Tile} {x y z : ℝ} (h : m.Enforces x y) (h' : y ≤ z) :
    m.Enforces x z := ⟨fun a => (h.1 a).trans h',fun a => (h.2 a).trans h'⟩
set_option maxHeartbeats 5000000 in
theorem apply_price {m : Tile} {L : List ℕ} (hm : Verified L m)
    (B : Base N q b z P) (hL : 106 ≤ log N) (hH : log N ≤ H)
    (hc : Lattice (data N q z P) 1 1.002 (3*log N) (P ++ seven))
    (hR : P ++ seven = K ++ L) (ha : A.Sublist K) (hact : ∀ p ∈ A, ¬p ∣ N)
    (ht : t ≤ log N / 2) (hx : 0 ≤ k*h) (hf : Fits (data N q z P) t h A k)
    (hg : m.start ≤ k*h) :
    m.Enforces (value (data N q z P) 1 L A) (m.fee H * exp (-(k*h)) + m.adj) := by
  obtain ⟨hgate,hsize,hit⟩ := hm
  have ht₀ : m.start ≤ 32 := by
    unfold start
    have hh : (m.gate:ℝ) ≤ 8192 := by exact_mod_cast hgate
    linarith only [hh]
  have hl : 10 ≤ H/2 - m.start := by linarith only [ht₀,hL,hH]
  have hl' : t-k*h ≤ H/2 - m.start := by linarith only [ht,hH,hg]
  have hH' := hL.trans hH
  rcases hit with ⟨_,hi⟩ | ⟨J,I,rev,j,rfl,hw,hr,hv,hs,hb,hi⟩
  · have h₁ := direct B hL hR ha ht hx hf hl hl' hsize
    have h₂ := h₁.trans (mul_le_mul_of_nonneg_right (hi H hH') (exp_pos _).le)
    have h₃ := h₂.trans (le_add_of_nonneg_right (show 0 ≤ m.adj by unfold adj; positivity))
    exact ⟨fun _ => (le_abs_self _).trans h₃,fun _ => (neg_le_abs _).trans h₃⟩
  · have h₁ := optional B hL hc hR ha hact ht hx hf hl hl' hsize hv hs hr
    have h₂ := h₁.trans (add_le_add hb (mul_le_mul_of_nonneg_right (hi H hH') (exp_pos _).le))
    rw [add_comm m.adj] at h₂
    cases rev <;> simp [sg] at h₂ hw <;> simp [Enforces,hw,h₂]
end Tile
abbrev Menu := ℕ → List Tile
def Menu.Valid (f : Menu) := ∀ L : List ℕ, L <:+ opening → ∀ m ∈ f L.length, Tile.Verified L m
end
section
open SpectralChen
open SpectralChen.Lanes
namespace Tile
variable {m : Tile} {cfg : OpeningGroup} {X : Pair} {x : ℝ}
def upA (m : Tile) (cfg : OpeningGroup) :=
  ceilQuot ((m.a*(cfg.H-80)+m.b)*Lanes.S) 10000000
def upC (m : Tile) := ceilQuot (m.c*Lanes.S) 10000000
def shift (m : Tile) (cfg : OpeningGroup) := ceilQuot (cfg.K*m.gate) 256
def bank (m : Tile) (cfg : OpeningGroup) :=
  quote cfg.n (m.upA cfg) m.upC (fast cfg.K cfg.n) (fill cfg.n Lanes.E)
def applies (m : Tile) (cfg : OpeningGroup) :=
  decide (m.upA cfg < 2^98 ∧ m.upC < 2^98)
def paint (m : Tile) (cfg : OpeningGroup) (X : Pair) : Pair :=
  let Y := Lanes.head cfg.n (m.shift cfg) (m.bank cfg) X
  ⟨if m.way = 2 then X.u else Y.u, if m.way = 1 then X.d else Y.d⟩
lemma rounding (x y : ℕ) (hy : 0 < y) :
    (x:ℝ)/y ≤ (ceilQuot x y:ℝ) := by
  have h : x ≤ ceilQuot x y * y := by
    unfold ceilQuot
    have := Nat.mod_add_div (x+(y-1)) y
    have := Nat.mod_lt (x+(y-1)) hy
    rw [mul_comm]
    omega
  rw [div_le_iff₀ (by positivity : (0:ℝ)<y)]
  exact_mod_cast h
lemma gate_le (hk : 0 < cfg.K) (h : m.shift cfg ≤ k) : m.start ≤ k*(1/(cfg.K:ℝ)) := by
  have he : (cfg.K:ℝ) * m.gate / 256 ≤ k := by
    have ht := rounding (cfg.K*m.gate) 256 (by decide)
    rw [Nat.cast_mul,Nat.cast_ofNat] at ht
    exact ht.trans (Nat.cast_le.mpr h)
  rw [←div_eq_mul_one_div,le_div_iff₀ (by positivity : (0:ℝ) < cfg.K)]
  unfold start
  linarith only [he]
set_option maxHeartbeats 5000000 in
lemma prices (ht : Tables cfg.K cfg.n (fast cfg.K cfg.n) (slow cfg.K cfg.n))
    (hH : 106 ≤ (cfg.H:ℝ)) (ha : m.applies cfg = true) (hk : k < cfg.n) :
    m.fee cfg.H * exp (-(k*(1/(cfg.K:ℝ)))) + m.adj ≤ val (lane (m.bank cfg) k) := by
  have hH' : 80 ≤ cfg.H := by exact_mod_cast (show (80:ℝ) ≤ cfg.H by linarith only [hH])
  have hA : m.fee cfg.H ≤ (m.upA cfg:ℝ)/Lanes.S := by
    have h₀ := rounding ((m.a*(cfg.H-80)+m.b)*Lanes.S) 10000000 (by decide)
    rw [Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_sub hH',Nat.cast_ofNat,Nat.cast_ofNat] at h₀
    rw [le_div_iff₀ Lanes.positive]
    unfold fee upA
    linarith only [h₀]
  have hC : m.adj ≤ (m.upC:ℝ)/Lanes.S := by
    have h₀ := rounding (m.c*Lanes.S) 10000000 (by decide)
    rw [Nat.cast_mul,Nat.cast_ofNat] at h₀
    rw [le_div_iff₀ Lanes.positive]
    unfold adj upC
    linarith only [h₀]
  rw [applies,decide_eq_true_eq] at ha
  obtain ⟨L,r,hK,hf⟩ := ht.main
  have h₁ : exp (-(k*(1/(cfg.K:ℝ)))) ≤ lane (fast cfg.K cfg.n) k / (expUnit:ℝ) := by
    have h₂ := hf.half hk
    rw [show (-(k*(1/(cfg.K:ℝ)))) = -(k*(1/(L:ℝ)))/2 by
      rw [hK,Nat.cast_mul,Nat.cast_ofNat];ring]
    exact h₂
  have hs : ∀ i < cfg.n, lane (fill cfg.n Lanes.E) i ≤ Lanes.E := by
    intro i hi
    rw [lane_fill hi (by decide : Lanes.E < Lanes.B)]
  rw [Lanes.val,bank,lane_quote hk ha.1 ha.2 ht.fast_max hs,lane_fill hk (by decide : Lanes.E < Lanes.B)]
  apply (add_le_add (mul_le_mul_of_nonneg_right hA (exp_pos _).le) hC).trans
  apply (add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity : (0:ℝ) ≤ (m.upA cfg:ℝ)/Lanes.S))
    (le_refl ((m.upC:ℝ)/Lanes.S))).trans
  apply le_trans _ (div_le_div_of_nonneg_right
    (rounded_ratio (m.upA cfg*lane (fast cfg.K cfg.n) k + m.upC*Lanes.E)) Lanes.positive.le)
  push_cast
  change _ ≤ ((m.upA cfg:ℝ) * lane (fast cfg.K cfg.n) k + m.upC * (expUnit:ℝ)) / expUnit / Lanes.S
  have hp := expUnit_pos
  have hS := Lanes.positive
  exact le_of_eq (by field_simp)
set_option maxHeartbeats 5000000 in
lemma paint_rows (m : Tile) (hx : X.wide cfg.n) (hk : k < cfg.n) :
    lane (m.paint cfg X).u k = (if m.way ≠ 2 ∧ m.shift cfg ≤ k then
      min (lane X.u k) (lane (m.bank cfg) k) else lane X.u k) ∧
    lane (m.paint cfg X).d k = (if m.way ≠ 1 ∧ m.shift cfg ≤ k then
      min (lane X.d k) (lane (m.bank cfg) k) else lane X.d k) := by
  obtain ⟨h₁,h₂⟩ := lane_head hk hx
    (quote_small cfg.n (m.upA cfg) m.upC (fast cfg.K cfg.n) (fill cfg.n Lanes.E)) (m.shift cfg)
  unfold bank at *
  constructor
  · by_cases h : m.way = 2 <;> simp only [paint,bank,h,not_true_eq_false,not_false_eq_true,
      true_and,false_and,ite_true,ite_false,ne_eq,h₁]
  · by_cases h : m.way = 1 <;> simp only [paint,bank,h,not_true_eq_false,not_false_eq_true,
      true_and,false_and,ite_true,ite_false,ne_eq,h₂]
lemma wide (m : Tile) (hx : X.wide cfg.n) : (m.paint cfg X).wide cfg.n := by
  constructor
  · intro i hi
    rw [(m.paint_rows hx hi).1]
    split
    · exact (min_le_left _ _).trans_lt (hx.1 i hi)
    · exact hx.1 i hi
  · intro i hi
    rw [(m.paint_rows hx hi).2]
    split
    · exact (min_le_left _ _).trans_lt (hx.2 i hi)
    · exact hx.2 i hi
set_option maxHeartbeats 5000000 in
lemma enclose (hx : X.wide cfg.n) (hk : k < cfg.n)
    (hu : Encloses (view cfg.n 1.0005 X k) x)
    (h : m.shift cfg ≤ k → m.Enforces x (val (lane (m.bank cfg) k))) :
    Encloses (view cfg.n 1.0005 (m.paint cfg X) k) x := by
  rw [view_at _ _ hk] at hu ⊢
  rw [(m.paint_rows hx hk).1,(m.paint_rows hx hk).2]
  constructor
  · dsimp only
    split
    · rename_i he
      rw [val_min]
      exact le_min hu.1 ((h he.2).1 he.1)
    · exact hu.1
  · dsimp only
    split
    · rename_i he
      rw [val_min]
      exact le_min (hu.2.trans (min_le_left _ _)) (le_min
        (hu.2.trans (min_le_right _ _)) ((h he.2).2 he.1))
    · exact hu.2
end Tile
end
section
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
lemma logUp3 : log (3:ℝ) ≤ 1098613 / 1000000 := by
  have h := Finite.log_bound (a:=1098613) (b:=1000000) (x:=3) (by decide) (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
lemma logUp5 : log (5:ℝ) ≤ 1609438 / 1000000 := by
  have h := Finite.log_bound (a:=1609438) (b:=1000000) (x:=5) (by decide) (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
lemma logUp7 : log (7:ℝ) ≤ 1945911 / 1000000 := by
  have h := Finite.log_bound (a:=1945911) (b:=1000000) (x:=7) (by decide) (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
lemma logUp11 : log (11:ℝ) ≤ 2397896 / 1000000 := by
  have h := Finite.log_bound (a:=2397896) (b:=1000000) (x:=11) (by decide) (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
lemma logUp13 : log (13:ℝ) ≤ 2564950 / 1000000 := by
  have h := Finite.log_bound (a:=2564950) (b:=1000000) (x:=13) (by decide) (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
lemma logUp17 : log (17:ℝ) ≤ 2833214 / 1000000 := by
  have h := Finite.log_bound (a:=2833214) (b:=1000000) (x:=17) (by decide) (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
lemma logUp19 : log (19:ℝ) ≤ 2944439 / 1000000 := by
  have h := Finite.log_bound (a:=2944439) (b:=1000000) (x:=19) (by decide) (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
lemma logUp23 : log (23:ℝ) ≤ 3135495 / 1000000 := by
  have h := Finite.log_bound (a:=3135495) (b:=1000000) (x:=23) (by decide) (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
lemma logUp29 : log (29:ℝ) ≤ 3367296 / 1000000 := by
  have h := Finite.log_bound (a:=3367296) (b:=1000000) (x:=29) (by decide) (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
lemma logUp31 : log (31:ℝ) ≤ 3433988 / 1000000 := by
  have h := Finite.log_bound (a:=3433988) (b:=1000000) (x:=31) (by decide) (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
lemma logUp37 : log (37:ℝ) ≤ 3610918 / 1000000 := by
  have h := Finite.log_bound (a:=3610918) (b:=1000000) (x:=37) (by decide) (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
lemma logUp41 : log (41:ℝ) ≤ 3713573 / 1000000 := by
  have h := Finite.log_bound (a:=3713573) (b:=1000000) (x:=41) (by decide) (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
lemma logUp15 : log (15:ℝ) ≤ 2708051 / 1000000 := by
  have h := Finite.log_bound (a:=2708051) (b:=1000000) (x:=15) (by decide) (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
lemma logUp105 : log (105:ℝ) ≤ 4653961 / 1000000 := by
  have h := Finite.log_bound (a:=4653961) (b:=1000000) (x:=105) (by decide) (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
lemma logUp1155 : log (1155:ℝ) ≤ 7051856 / 1000000 := by
  have h := Finite.log_bound (a:=7051856) (b:=1000000) (x:=1155) (by decide) (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
lemma logUp15015 : log (15015:ℝ) ≤ 9616805 / 1000000 := by
  have h := Finite.log_bound (a:=9616805) (b:=1000000) (x:=15015) (by decide) (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
lemma logUp255255 : log (255255:ℝ) ≤ 12450019 / 1000000 := by
  have h := Finite.log_bound (a:=12450019) (b:=1000000) (x:=255255) (by decide) (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
lemma logUp4849845 : log (4849845:ℝ) ≤ 15394458 / 1000000 := by
  have h := Finite.log_bound (a:=15394458) (b:=1000000) (x:=4849845) (by decide) (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
lemma logAny {m : ℕ} (hm : 0 < m) (hu : m ≤ 152125131763605) : log m ≤ 40 := by
  have h := Finite.log_bound (a:=40) (b:=1) (x:=152125131763605) (by decide) (by decide) (by decide +kernel)
  have hh := log_le_log (Nat.cast_pos.mpr hm : (0:ℝ) < m) (Nat.cast_le.mpr hu)
  norm_num at h hh
  exact hh.trans h
end
end
end Packets.HalfLine.TFlex
namespace Reciprocal.S09.Adjust
namespace SharpExtend200
open SpectralChen.Lanes SpectralChen.Resolvent.Finite
open SignedReflection.Reciprocal.S09.Near (Item)
def setup : OpeningGroup := ⟨200,206,32,3297,2135456823311508,6305039478318696,7680,256,5328730941332315,1949391134⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hv : setup.valid = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hc : setup.certificate = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hc' : (zP setup).verified false = true := by decide +kernel
def p := job (zP setup) false
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p0:CPX p:=⟨0,p.x,p.start (by decide +kernel)⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p64:CPX p:=by
 have h:=prep p0 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p128:CPX p:=by
 have h:=prep p64 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p192:CPX p:=by
 have h:=prep p128 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p256:CPX p:=by
 have h:=prep p192 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p320:CPX p:=by
 have h:=prep p256 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p384:CPX p:=by
 have h:=prep p320 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p416:CPX p:=by
 have h:=prep p384 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p434:CPX p:=by
 have h:=prep p416 18
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
def q := job setup true
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q0:CPX q:=⟨0,q.x,q.start (by decide +kernel)⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q64:CPX q:=by
 have h:=prep q0 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q128:CPX q:=by
 have h:=prep q64 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q192:CPX q:=by
 have h:=prep q128 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q256:CPX q:=by
 have h:=prep q192 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q320:CPX q:=by
 have h:=prep q256 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q384:CPX q:=by
 have h:=prep q320 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q448:CPX q:=by
 have h:=prep q384 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q512:CPX q:=by
 have h:=prep q448 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q576:CPX q:=by
 have h:=prep q512 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q640:CPX q:=by
 have h:=prep q576 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q704:CPX q:=by
 have h:=prep q640 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q768:CPX q:=by
 have h:=prep q704 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q800:CPX q:=by
 have h:=prep q768 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q828:CPX q:=by
 have h:=prep q800 28
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
def block0:=openRows 2 25600 0x3003b803003b6
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b0 : RowsOK setup 587 981 true block0 :=
  restart p416.ok q768.ok (by decide +kernel)
def block1:=openRows 12 25696 0x1803d504803d204803cf04803cc04003c903803c704003c403803c203003c003003be03003bc03003ba
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b1 : RowsOK setup 587 981 true block1 :=
  restart p416.ok q800.ok (by decide +kernel)
def table := (block0 ++ block1)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem verified : validBook setup 587 981 true table = true :=
  (b0.join b1).entire p434.ok q828.ok
    (by decide +kernel) hv hc hc' (by decide +kernel)
end SharpExtend200
namespace SharpExtend206
open SpectralChen.Lanes SpectralChen.Resolvent.Finite
open SignedReflection.Reciprocal.S09.Near (Item)
def setup : OpeningGroup := ⟨206,216,32,3457,2135456823311508,6305039478318696,7910,256,5328730941332315,1243958130⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hv : setup.valid = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hc : setup.certificate = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hc' : (zP setup).verified false = true := by decide +kernel
def p := job (zP setup) false
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p0:CPX p:=⟨0,p.x,p.start (by decide +kernel)⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p64:CPX p:=by
 have h:=prep p0 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p128:CPX p:=by
 have h:=prep p64 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p192:CPX p:=by
 have h:=prep p128 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p256:CPX p:=by
 have h:=prep p192 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p320:CPX p:=by
 have h:=prep p256 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p384:CPX p:=by
 have h:=prep p320 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p416:CPX p:=by
 have h:=prep p384 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p448:CPX p:=by
 have h:=prep p416 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p463:CPX p:=by
 have h:=prep p448 15
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
def q := job setup true
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q0:CPX q:=⟨0,q.x,q.start (by decide +kernel)⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q64:CPX q:=by
 have h:=prep q0 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q128:CPX q:=by
 have h:=prep q64 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q192:CPX q:=by
 have h:=prep q128 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q256:CPX q:=by
 have h:=prep q192 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q320:CPX q:=by
 have h:=prep q256 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q384:CPX q:=by
 have h:=prep q320 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q448:CPX q:=by
 have h:=prep q384 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q512:CPX q:=by
 have h:=prep q448 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q576:CPX q:=by
 have h:=prep q512 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q640:CPX q:=by
 have h:=prep q576 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q704:CPX q:=by
 have h:=prep q640 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q768:CPX q:=by
 have h:=prep q704 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q800:CPX q:=by
 have h:=prep q768 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q832:CPX q:=by
 have h:=prep q800 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q864:CPX q:=by
 have h:=prep q832 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q878:CPX q:=by
 have h:=prep q864 14
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
def block0:=openRows 2 26368 0x4003d703803d5
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b0 : RowsOK setup 616 1031 true block0 :=
  restart p416.ok q800.ok (by decide +kernel)
def block1:=openRows 6 26488 0x4803e904803e605003e304803e004803dd04803da
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b1 : RowsOK setup 616 1031 true block1 :=
  restart p416.ok q832.ok (by decide +kernel)
def block2:=openRows 4 26928 0x6003f705803f305803ef0500bec
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b2 : RowsOK setup 616 1031 true block2 :=
  restart p448.ok q832.ok (by decide +kernel)
def block3:=openRows 4 27280 0x380407070040306803fe06003fa
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b3 : RowsOK setup 616 1031 true block3 :=
  restart p448.ok q864.ok (by decide +kernel)
def table := ((block0 ++ block1) ++ (block2 ++ block3))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem verified : validBook setup 616 1031 true table = true :=
  ((b0.join b1).join (b2.join b3)).entire p463.ok q878.ok
    (by decide +kernel) hv hc hc' (by decide +kernel)
end SharpExtend206
end Reciprocal.S09.Adjust
end SignedReflection
end
