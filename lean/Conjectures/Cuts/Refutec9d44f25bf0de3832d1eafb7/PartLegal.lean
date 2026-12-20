import Conjectures.Cuts.Refutec9d44f25bf0de3832d1eafb7.MxBase
noncomputable section
open Finset Filter
open scoped Classical
namespace Mx

private theorem product_bounds {A P a p T : ℕ} (hap : A * P = T)
    (ha : A < a ∧ a ≤ 4 * A) (hp : P < p ∧ p ≤ 4 * P) :
    T ≤ a * p ∧ a * p ≤ 16 * T := by
  constructor
  · rw [← hap]
    exact Nat.mul_le_mul ha.1.le hp.1.le
  · calc
      a * p ≤ (4 * A) * (4 * P) := Nat.mul_le_mul ha.2 hp.2
      _ = 16 * T := by rw [mul_mul_mul_comm, hap, show 4 * 4 = (16 : ℕ) by decide]

private theorem next_power {Y X k j : ℕ} (hY : 4 ≤ Y) (hX : X ≤ Y ^ k) :
    k + 1 = j → 4 * X ≤ Y ^ j := by
  rintro rfl
  rw [pow_succ']
  exact Nat.mul_le_mul hY hX

private theorem above_total {Y n t k r : ℕ} (hY : 32 < Y)
    (hn : n ≤ 32 * Y ^ 4800) (ht : Y ^ k ≤ t) (hkr : 4800 + 1 ≤ k * r) :
    n < t ^ r := by
  have hy : 0 < Y := Nat.lt_trans (by decide : 0 < 32) hY
  calc
    n ≤ 32 * Y ^ 4800 := hn
    _ < Y * Y ^ 4800 := Nat.mul_lt_mul_of_pos_right hY (pow_pos hy _)
    _ = Y ^ (4800 + 1) := (pow_succ' Y 4800).symm
    _ ≤ Y ^ (k * r) := pow_le_pow_right₀ (show 1 ≤ Y from hy) hkr
    _ = (Y ^ k) ^ r := pow_mul Y k r
    _ ≤ t ^ r := Nat.pow_le_pow_left ht r

private theorem floor_bound {n T : ℕ} {d : ℝ} (hT : 0 < T) (hn : n ≤ 32 * T)
    (hd : 32 < d) : ⌊(n : ℝ) / d⌋₊ < T := by
  have hd0 : 0 < d := lt_trans (by norm_num : (0 : ℝ) < 32) hd
  have hu : (n : ℝ) ≤ 32 * (T : ℝ) := by exact_mod_cast hn
  refine (Nat.floor_lt (div_nonneg (Nat.cast_nonneg n) hd0.le)).mpr ?_
  rw [div_lt_iff₀ hd0, mul_comm (T : ℝ)]
  exact hu.trans_lt (mul_lt_mul_of_pos_right hd (Nat.cast_pos.mpr hT))

private theorem log_bounds {Y n : ℕ}
    (hY : 0 < Y) (hlog : 20000 ≤ Real.log (Y : ℝ))
    (hlo : Y ≤ n) (hhi : n ≤ 32 * Y ^ 4800) :
    let L := 1 + Real.log (n : ℝ)
    ⌊(n : ℝ) / L ^ 12⌋₊ < Y ^ 4800 ∧ Real.exp (L ^ (3 / 50 : ℝ)) < (Y : ℝ) / 4 := by
  intro L
  have hy : 0 < (Y : ℝ) := Nat.cast_pos.mpr hY
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (hY.trans_le hlo)
  have hu : (n : ℝ) ≤ 32 * (Y : ℝ) ^ 4800 := by exact_mod_cast hhi
  have hl : 32 < L := by
    have h := Real.log_le_log hy (Nat.cast_le.mpr hlo)
    unfold L
    linarith only [h, hlog]
  have h1 : 1 ≤ L := le_trans (by norm_num : (1 : ℝ) ≤ 32) hl.le
  constructor
  · have hpow : 32 < L ^ 12 := hl.trans_le (le_self_pow₀ h1 (by decide))
    exact floor_bound (pow_pos hY 4800) hhi hpow
  · have hL : L ≤ 5000 * Real.log (Y : ℝ) := by
      have h := Real.log_le_log hn hu
      rw [Real.log_mul (by norm_num) (pow_pos hy _).ne', Real.log_pow] at h
      norm_num only [Nat.cast_ofNat] at h
      unfold L
      linarith only [h, hlog, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 32)]
    have hs : Real.sqrt L ≤ Real.log (Y : ℝ) / 2 := by
      refine Real.sqrt_le_iff.mpr ⟨by linarith only [hlog], hL.trans ?_⟩
      have hm := mul_le_mul_of_nonneg_right hlog (Real.log_natCast_nonneg Y)
      linarith only [hm]
    have hexp : L ^ (3 / 50 : ℝ) < Real.log ((Y : ℝ) / 4) := by
      calc
        L ^ (3 / 50 : ℝ) ≤ L ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
        _ = Real.sqrt L := (Real.sqrt_eq_rpow L).symm
        _ ≤ Real.log (Y : ℝ) / 2 := hs
        _ < Real.log ((Y : ℝ) / 4) := by
          rw [Real.log_div hy.ne' (by norm_num)]
          linarith only [hlog, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
    exact (Real.exp_lt_exp.mpr hexp).trans_eq (Real.exp_log (by positivity))

private theorem coeff_gap {a b Y : ℕ} {u : ℝ} (ha : 0 < a) (ha' : a ≤ 4 * Y ^ 1597)
    (hb : Y ^ 1598 ≤ b) (hu : u < (Y : ℝ) / 4) : (a : ℝ) * u < b := by
  have h : a * Y ≤ 4 * b := by
    calc
      a * Y ≤ 4 * Y ^ 1597 * Y := Nat.mul_le_mul_right Y ha'
      _ = 4 * Y ^ 1598 := by rw [mul_assoc, ← pow_succ]
      _ ≤ 4 * b := Nat.mul_le_mul_left _ hb
  apply (mul_lt_mul_of_pos_left hu (Nat.cast_pos.mpr ha)).trans_le
  rw [← mul_div_assoc, div_le_iff₀ (by norm_num : (0 : ℝ) < 4), mul_comm (b : ℝ)]
  exact_mod_cast h

set_option maxHeartbeats 800000 in
theorem legal : ∀ᶠ Y : ℕ in atTop, ∀ A B P Q, Scale Y A B P Q → ∀ e ∈ edges A B P Q, e ∈ goal (total e) := by
  have hlog : Tendsto (fun Y : ℕ => Real.log (Y : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually (eventually_ge_atTop 20000)] with Y hlarge
  intro A B P Q s
  rintro ⟨⟨a, b⟩, p, q⟩ he
  simp only [edges, box, pr, mem_filter, mem_product, mem_Ioc] at he
  obtain ⟨⟨⟨ha, hb, _⟩, ⟨hp, pp⟩, hq, pq⟩, _⟩ := he
  have hY : 32 < Y := lt_of_lt_of_le (by decide : 32 < 10 ^ 10) s.big
  have hy : 0 < Y := lt_trans (by decide : 0 < 32) hY
  have hy4 : 4 ≤ Y := le_trans (by decide : 4 ≤ 32) hY.le
  have ha0 : 0 < a := (Nat.zero_le A).trans_lt ha.1
  have hb0 : 0 < b := (Nat.zero_le B).trans_lt hb.1
  have hap := product_bounds s.ap ha hp
  have hbq := product_bounds s.bq hb hq
  let n := a * p + b * q
  have han : a * p ≤ n := Nat.le_add_right _ _
  have hbn : b * q ≤ n := Nat.le_add_left _ _
  have hn : n ≤ 32 * Y ^ 4800 := by
    have h := Nat.add_le_add hap.2 hbq.2
    rw [← Nat.add_mul] at h
    exact h
  have hn' : Y ≤ n := by
    have hT : Y ≤ Y ^ 4800 := le_self_pow₀ (show 1 ≤ Y from hy) (by decide)
    exact Nat.le_trans hT (Nat.le_trans hap.1 han)
  obtain ⟨hm, hexp⟩ := log_bounds hy hlarge hn' hn
  have hqp : q < p :=
    (hq.2.trans (next_power hy4 s.qh (by decide : 3202 + 1 = 3203))).trans_lt (s.pl.trans_lt hp.1)
  have hb3 : b ^ 3 ≤ n := by
    calc
      b ^ 3 ≤ (Y ^ 1600) ^ 3 :=
        pow_le_pow_left₀ (Nat.zero_le b) (hb.2.trans (next_power hy4 s.bh (by decide : 1599 + 1 = 1600))) _
      _ = Y ^ 4800 := by rw [← pow_mul, show (1600 : ℕ) * 3 = 4800 by decide]
      _ ≤ n := hap.1.trans han
  unfold goal
  apply Finset.mem_filter.mpr
  simp only [total, mem_product, mem_Icc]
  refine ⟨⟨⟨⟨ha0, (Nat.le_mul_of_pos_right a pp.pos).trans han⟩,
    ⟨hb0, (Nat.le_mul_of_pos_right b pq.pos).trans hbn⟩⟩,
    ⟨pp.pos, (Nat.le_mul_of_pos_left p ha0).trans han⟩,
    ⟨pq.pos, (Nat.le_mul_of_pos_left q hb0).trans hbn⟩⟩,
    True.intro, hqp.ne', pp, pq, ?_, ?_, hm.trans_le hap.1,
    Nat.add_lt_add_left (hm.trans_le hbq.1) _, ?_, hb3, ?_⟩
  · exact above_total hY hn (s.pl.trans hp.1.le) (by decide)
  · exact above_total hY hn (s.ql.trans hq.1.le) (by decide)
  · exact above_total hY hn (s.al.trans ha.1.le) (by decide)
  · exact coeff_gap ha0 (ha.2.trans (Nat.mul_le_mul_left _ s.ah)) (s.bl.trans hb.1.le) hexp

end Mx
