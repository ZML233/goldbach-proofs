import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A054Gram
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A059Ladder

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- Chowla.Ladder.Scale
/-! # The polynomial scale for simultaneous removal -/

noncomputable section
noncomputable section
open Filter

namespace ArrayChowla.Ladder
open Levels Levels.Harmonic Levels.Band

def scale (H : ℕ) := (H:ℝ)^(1/10:ℝ)
def left (H : ℕ) := (H:ℝ)^(29/400:ℝ)
def right (H : ℕ) := (H:ℝ)^(19/240:ℝ)
def indices (H : ℕ) := Finset.Ioc ⌊left H⌋₊ ⌊right H⌋₊

variable {a b c d : ℝ} {H k ℓ : ℕ}

theorem smaller_power (d : ℝ) (h : a < b) :
    ∀ᶠ H : ℕ in atTop, d * (H:ℝ)^a ≤ (H:ℝ)^b := by
  have ht := (tendsto_rpow_atTop (sub_pos.mpr h)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_gt_atTop 0,ht.eventually_ge_atTop d] with H hh hH
  change d ≤ (H:ℝ)^(b-a) at hH
  simpa only [← Real.rpow_add (show (0:ℝ) < H by positivity),sub_add_cancel] using
    mul_le_mul_of_nonneg_right hH (by positivity : 0 ≤ (H:ℝ)^a)

theorem log_smaller (d : ℝ) (hd : 0 < d) (ha : 0 < a) :
    ∀ᶠ H : ℕ in atTop, d * Real.log H ≤ (H:ℝ)^a := by
  have ho := (isLittleO_log_rpow_atTop ha).def (inv_pos.mpr hd)
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually ho] with H hH h
  have h₀ : 1 ≤ (H:ℝ) := by exact_mod_cast hH
  rw [Real.norm_of_nonneg (Real.log_nonneg h₀), Real.norm_of_nonneg (by positivity),
    ← div_eq_inv_mul,le_div_iff₀ hd] at h
  linarith

theorem mem_indices (hk : k ∈ indices H) : Index H k := by
  obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp hk
  exact ⟨((Nat.floor_lt (by unfold left; positivity : 0 ≤ left H)).mp hl).le,
    (Nat.le_floor_iff (by unfold right; positivity : 0 ≤ right H)).mp hu⟩

theorem widths {H : ℕ} (h : 0 < H) : left H ≤ right H ∧ right H ≤ scale H ∧ scale H ≤ H := by
  have hh : 1 ≤ (H:ℝ) := by exact_mod_cast h
  unfold left right scale
  exact ⟨Real.rpow_le_rpow_of_exponent_le hh (by norm_num),
    Real.rpow_le_rpow_of_exponent_le hh (by norm_num),
    by simpa using Real.rpow_le_rpow_of_exponent_le hh (by norm_num : (1/10:ℝ) ≤ 1)⟩

/-- Bare scale inequalities used in the proof of the four selections. -/
structure Room (H : ℕ) : Prop where
  pos : 0 < H
  log : 300 ≤ Real.log H
  loglog : 1 ≤ R H
  third : 1 ≤ triple H
  gap : 16 * (3+Real.log H+3*(H:ℝ)^(1/15:ℝ)) ≤ left H
  exponent : 64 * right H * Real.log H ≤ scale H
  budget : 1000000000000 * (R H)^3 ≤ Real.log H
  fit : 3*(scale H)^9 ≤ (H:ℝ)

theorem room_eventually : ∀ᶠ H : ℕ in atTop, Room H := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hR : Tendsto (fun H : ℕ => R H) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog
  have hfit := smaller_power 3 (by norm_num : (1/10:ℝ)*(9:ℕ) < 1)
  have hex := log_smaller 64 (by norm_num) (by norm_num : (0:ℝ) < 1/10 - 19/240)
  have hgap := smaller_power 100 (by norm_num : (1/15:ℝ) < 29/400)
  have hb := (Real.tendsto_exp_div_pow_atTop 3).comp hR
  filter_upwards [eventually_gt_atTop 0,hlog.eventually_ge_atTop 300,
    hR.eventually_ge_atTop 1,triple_tendsto.eventually_ge_atTop 1,
    log_smaller 100 (by norm_num) (by norm_num : (0:ℝ) < 29/400), hgap, hex,
    hb.eventually_ge_atTop 1000000000000, hfit] with H h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  change 300 ≤ Real.log (H:ℝ) at h₁
  change 1 ≤ R H at h₂
  refine ⟨h₀,h₁,h₂,h₃,?_,?_,?_,?_⟩
  · unfold left
    linarith
  · have he := mul_le_mul_of_nonneg_right h₆ (by positivity : 0 ≤ (H:ℝ)^(19/240:ℝ))
    rw [← Real.rpow_add (by positivity),sub_add_cancel] at he
    unfold right scale
    linarith
  · change 1000000000000 ≤ Real.exp (R H) / (R H)^3 at h₇
    rw [le_div_iff₀ (by positivity)] at h₇
    have ht : Real.exp (R H) = Real.log H := Real.exp_log (by linarith)
    linarith
  · simpa only [Real.rpow_mul_natCast (Nat.cast_nonneg H),Real.rpow_one,scale] using h₈

theorem Room.log_le (r : Room H) : Real.log H ≤ scale H := by
  have hh := r.pos
  have hr : 1 ≤ right H :=
    Real.one_le_rpow (by exact_mod_cast hh) (by norm_num)
  nlinarith only [r.exponent,hr,r.log]

theorem Room.loglog_le (r : Room H) : R H ≤ Real.log H :=
  Real.log_le_self (by linarith [r.log])

theorem Room.loglog_cube (r : Room H) : (R H)^2 ≤ (R H)^3 :=
  pow_le_pow_right₀ r.loglog (by decide)

theorem Room.scale_one (r : Room H) : 1 ≤ scale H :=
  (show 1 ≤ Real.log H by linarith [r.log]).trans r.log_le

theorem Room.threshold_control (r : Room H) (hc : c ≤ 1) :
    1 / R H ≤ width (threshold c H) ∧ 1 / R H ≤ goal (threshold c H) := by
  have ht : 0 < triple H := by linarith [r.third]
  have hr : 0 < R H := by linarith [r.loglog]
  have he : Real.exp (triple H) = R H := Real.exp_log hr
  have ht' : triple H ≤ R H := Real.log_le_self hr.le
  constructor
  · rw [width,threshold,Real.rpow_neg ht.le,inv_pow,← Real.rpow_mul_natCast ht.le,
      one_div]
    have hsmall : (triple H) ^ (c/100 * (4:ℕ)) ≤ triple H := by
      simpa using Real.rpow_le_rpow_of_exponent_le r.third
        (show c/100 * (4:ℕ) ≤ 1 by push_cast; linarith)
    exact inv_anti₀ (by positivity) (hsmall.trans ht')
  · rw [goal,threshold_z c ht,← he,one_div,← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    have hh : (triple H)^c ≤ triple H := by
      simpa using Real.rpow_le_rpow_of_exponent_le r.third hc
    linarith

theorem Room.index_room (r : Room H) (hi : Index H k) (g : Gap H ℓ) :
    16*(3 + Real.log H + (ℓ:ℝ)) ≤ (k:ℝ) := by
  linarith [r.gap,g.bounds.2,show left H ≤ (k:ℝ) from hi.1]

theorem Room.growth (r : Room H) (hi : Index H k) (g : Gap H ℓ)
    {j : ℕ} (hj : k-ℓ ≤ j) :
    (2^ℓ*H:ℕ) ≤ 2^j ∧ 100 * Real.log H ≤ Real.log ((2:ℝ)^j)^2 := by
  have hi' := r.index_room hi g
  have h₁ : (k:ℝ) ≤ j + (ℓ:ℝ) := by exact_mod_cast (by omega : k ≤ j + ℓ)
  have hlog : 1/2 ≤ Real.log 2 := by
    linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
  have target : 8*(3+Real.log H)+7*(ℓ:ℝ) ≤ Real.log ((2:ℝ)^j) := by
    rw [Real.log_pow]
    linarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg j)]
  constructor
  · have hh := r.pos
    have h₂ := (Real.log_le_log_iff (by positivity : 0 < (2:ℝ)^ℓ*H)
      (by positivity : 0 < (2:ℝ)^j)).mp (by
        rw [Real.log_mul (by positivity) (by positivity),Real.log_pow]
        have hb : Real.log 2 ≤ 1 := by
          linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
        linarith [mul_le_of_le_one_right (Nat.cast_nonneg ℓ) hb,r.log,
          Nat.cast_nonneg (α := ℝ) ℓ])
    exact_mod_cast h₂
  · have ht : 8*Real.log H ≤ Real.log ((2:ℝ)^j) := by
      linarith [Nat.cast_nonneg (α := ℝ) ℓ]
    nlinarith [r.log]

end ArrayChowla.Ladder
end
end

-- Chowla.Ladder.Windows
/-! # Dictionaries and CRT periods at the common polynomial scale -/

noncomputable section
noncomputable section

open Filter Finset

namespace ArrayChowla.Ladder
open Levels Levels.Harmonic Levels.Band Erase

variable {W : Waves} {H ℓ k j : ℕ} {Z d ξ : ℝ}

/-- The fixed wave family has polynomial-size nets at mesh 1/m. -/
def Nets (W : Waves) : Prop :=
  ∃ d : ℝ, 0 < d ∧ ∀ᶠ m : ℕ in atTop, ∃ D : Finset Word,
    Gram.Net W m D (1/(m:ℝ)) ∧ Real.log (4*(D.card:ℝ)^2) ≤ d * Real.log m

theorem Nets.windows (hn : Nets W) :
    ∀ᶠ H : ℕ in atTop, ∀ ℓ : ℕ, Gap H ℓ → ∀ Z : ℝ, 64*(H:ℝ) ≤ Z →
      Gram.Windows W Z ((2:ℝ)^ℓ*Z) H (2^ℓ*H) (scale H) := by
  obtain ⟨d,hd,hnet⟩ := hn
  obtain ⟨m₀,hm₀⟩ := eventually_atTop.1 hnet
  filter_upwards [room_eventually,eventually_ge_atTop m₀,
    smaller_power d (by norm_num : (29/400:ℝ) < 1/10)] with H r hH hsmall
  intro ℓ g Z hz
  have hp := r.pos
  have hle : H ≤ 2^ℓ*H := Nat.le_mul_of_pos_left _ (by positivity)
  have ht : Real.log (↑(3*(2^ℓ*H)):ℝ) ≤ left H := by
    push_cast
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity)
      (by positivity),Real.log_pow]
    have hlog : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [r.gap,r.log,g.bounds.2,Real.log_le_self (by norm_num : (0:ℝ) ≤ 3),
      mul_le_of_le_one_right (Nat.cast_nonneg ℓ) hlog,Nat.cast_nonneg (α := ℝ) ℓ]
  have hD (m : ℕ) (hl : H ≤ m) (hu : m ≤ 3*(2^ℓ*H)) :
      Gram.SmallNet W m (scale H) := by
    obtain ⟨D,hn',hcard⟩ := hm₀ m (hH.trans hl)
    have hpos := hp.trans_le hl
    refine ⟨D,1/(m:ℝ),hn',one_div_le_one_div_of_le
      (zero_lt_one.trans_le r.scale_one) ((widths hp).2.2.trans (Nat.cast_le.mpr hl)),
      hcard.trans ?_⟩
    exact (mul_le_mul_of_nonneg_left
      ((Real.log_le_log (by positivity) (Nat.cast_le.mpr hu)).trans ht) hd.le).trans hsmall
  refine ⟨r.scale_one,le_min r.fit (r.fit.trans (Nat.cast_le.mpr hle)),hz,?_,
    hD _ (by omega) (by omega), hD _ (by omega) le_rfl⟩
  push_cast
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hz (by positivity)

theorem log_modulus {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p)
    (hl : ∀ p ∈ P, p ≤ j) : Real.log (modulus P) ≤ 2*j := by
  have hs : P ⊆ Nat.primesLE j :=
    fun p h => Nat.mem_primesLE.mpr ⟨hl p h,hp p h⟩
  calc
    _ = ∑ p ∈ P, Real.log p := by
      rw [modulus,Nat.cast_prod,Real.log_prod (fun p h => Nat.cast_ne_zero.mpr (hp p h).ne_zero)]
    _ ≤ ∑ p ∈ Nat.primesLE j, Real.log p := Finset.sum_le_sum_of_subset_of_nonneg hs
      (fun p h _ => Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE h).one_le))
    _ = Chebyshev.theta j := (Chebyshev.theta_eq_sum_primesLE_log j).symm
    _ ≤ Real.log 4 * (j:ℝ) := Chebyshev.theta_le_log4_mul_x (by positivity)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow]
      push_cast
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem period_small (hz : 1 < Z) (hR : 100 ≤ Real.log Z)
    (hB : (2:ℝ)^k ≤ Real.sqrt (Real.log Z)) (hj : j ≤ k) :
    (modulus (row ξ j):ℝ)^2 ≤ Z/32 := by
  have hv := log_modulus (strip_prime (2^j) ξ) (j := 2*2^j)
    (fun p hp => (strip_dyadic _ _ p hp).2.le)
  push_cast at hv
  change Real.log (modulus (row ξ j)) ≤ _ at hv
  have ht := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hj).trans hB
  have h₁ : 10 ≤ Real.sqrt (Real.log Z) :=
    (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have h₂ : Real.log 32 ≤ 5 := by
    rw [show (32:ℝ) = 2^5 by norm_num,Real.log_pow]
    push_cast
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have h₃ := Real.sq_sqrt (Real.log_pos hz).le
  have hm : 0 < modulus (row ξ j) := modulus_pos (strip_prime _ _)
  have hp : 0 < Z := by linarith
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_pow,Real.log_div hp.ne' (by norm_num)]
  push_cast
  nlinarith

theorem uniform_scale :
    ∀ᶠ H : ℕ in atTop, ∀ Z : ℝ, 1 < Z → 0 < R Z → 64*(H:ℝ) ≤ Z →
      (H:ℝ) ≤ 2*(R Z)^12 →
      100 ≤ Real.log Z ∧ fence H ≤ R Z / 2 := by
  obtain ⟨A,hA⟩ := eventually_atTop.1 (fence_exp (by norm_num : (0:ℝ) < 1/2))
  let B := max A 100
  have hb : 0 < B := lt_of_lt_of_le (by norm_num : (0:ℝ) < 100) (le_max_right ..)
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
    (2*B^12)] with H hH
  intro Z hz hr _ ht
  change 2*B^12 ≤ (H:ℝ) at hH
  have hl : B ≤ R Z := by
    by_contra! h
    have hh := pow_lt_pow_left₀ h hr.le (by decide : 12 ≠ 0)
    linarith
  have hf := hA _ ((le_max_left ..).trans hl) _ ht
  have h₀ : 100 ≤ R Z := (le_max_right ..).trans hl
  exact ⟨h₀.trans (Real.log_le_self (Real.log_pos hz).le),by linarith⟩

end ArrayChowla.Ladder
end
end

-- Chowla.Ladder.Budget
/-! # The common available reciprocal mass at two adjacent bands -/

noncomputable section
noncomputable section
open Finset

namespace ArrayChowla.Ladder

def allowance (δ : ℝ) (k : ℕ) := width δ / (64*k)

variable {H : ℕ} {c : ℝ}

theorem allowance_nonneg (δ : ℝ) (k : ℕ) : 0 ≤ allowance δ k :=
  div_nonneg (width_nonneg _) (by positivity)

theorem index_sum (r : Room H) :
    Real.log H / 300 ≤ ∑ k ∈ indices H, 1 / (k:ℝ) := by
  have ht (n : ℕ) : (harmonic n:ℝ) = ∑ k ∈ Ioc 0 n, 1/(k:ℝ) := by
    have he : Ioc 0 n = Icc 1 n := by ext k; simp only [mem_Ioc,mem_Icc]; omega
    simp only [he,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,one_div]
  let A := ⌊left H⌋₊
  let B := ⌊right H⌋₊
  have h₀ := r.pos
  have h₁ : 1 ≤ left H := Real.one_le_rpow (by exact_mod_cast h₀) (by norm_num)
  have ha : 1 ≤ A := Nat.le_floor (by simpa using h₁)
  have hab : A ≤ B := Nat.floor_mono (widths h₀).1
  have hsub : Ioc 0 A ⊆ Ioc 0 B := fun k hk =>
    mem_Ioc.mpr ⟨(mem_Ioc.mp hk).1,(mem_Ioc.mp hk).2.trans hab⟩
  have hd : Ioc 0 B \ Ioc 0 A = indices H := by
    change Ioc 0 B \ Ioc 0 A = Ioc A B
    ext k
    simp only [mem_sdiff,mem_Ioc]
    omega
  have he : ∑ k ∈ indices H, 1 / (k:ℝ) + ∑ k ∈ Ioc 0 A, 1/(k:ℝ) =
      ∑ k ∈ Ioc 0 B, 1/(k:ℝ) := by
    rw [← hd]
    exact sum_sdiff hsub
  rw [← ht,← ht] at he
  have hl := harmonic_le_one_add_log A
  have hu := log_add_one_le_harmonic B
  have hla : Real.log A ≤ (29/400)*Real.log H := by
    have hlA : (A:ℝ) ≤ left H := Nat.floor_le (le_trans zero_le_one h₁)
    have hb := Real.log_le_log (by positivity : 0 < (A:ℝ)) hlA
    unfold left at hb
    rw [Real.log_rpow (by positivity)] at hb
    exact hb
  have hub : (19/240)*Real.log H ≤ Real.log (↑(B+1):ℝ) := by
    have hle : right H ≤ (↑(B+1):ℝ) := by
      push_cast
      exact (Nat.lt_floor_add_one _).le
    have hb := Real.log_le_log (by unfold right; positivity : 0 < right H) hle
    unfold right at hb
    rw [Real.log_rpow (by positivity)] at hb
    exact hb
  linarith [r.log]

theorem allowance_sum (r : Room H) (hc : c ≤ 1) :
    1000000*(R H)^2 ≤ ∑ k ∈ indices H, allowance (threshold c H) k := by
  have hr : 0 < R H := by linarith [r.loglog]
  have hl : 0 < Real.log H := by linarith [r.log]
  have he : ∑ k ∈ indices H, allowance (threshold c H) k =
      width (threshold c H) / 64 * (∑ k ∈ indices H, 1 / (k:ℝ)) := by
    rw [Finset.mul_sum]
    refine sum_congr rfl fun k _ => ?_
    unfold allowance
    ring
  rw [he]
  refine le_trans ?_ (mul_le_mul
    (div_le_div_of_nonneg_right (r.threshold_control hc).1 (by norm_num : (0:ℝ) ≤ 64))
    (index_sum r) (by positivity) (div_nonneg (width_nonneg _) (by norm_num)))
  field_simp
  linarith [r.budget,pow_pos hr 3]

theorem selection_price (r : Room H) (hc : c ≤ 1) :
    4 * (100 * (768 + 49152/scale H * ∑ i ∈ indices H, allowance (threshold c H) i)) <
      (∑ i ∈ indices H, allowance (threshold c H) i) * goal (threshold c H)^2 := by
  let S := ∑ i ∈ indices H, allowance (threshold c H) i
  have hr : 0 < R H := by linarith [r.loglog]
  have hs : 1000000*(R H)^2 ≤ S := allowance_sum r hc
  have hs' : 0 < S := lt_of_lt_of_le (by positivity) hs
  have hscale : 1000000000000*(R H)^2 ≤ scale H := by
    linarith [r.loglog_cube,r.budget,r.log_le]
  have hscale' : 0 < scale H := zero_lt_one.trans_le r.scale_one
  have h₁ : 4*(100*(49152 / scale H * S)) ≤ S/(2*R H^2) := by
    field_simp
    linarith [sq_nonneg (R H)]
  have h₂ : 4*(100*768) < S/(2*R H^2) := by
    field_simp
    linarith [pow_pos hr 2]
  have h₃ : S/(2*R H^2) + S/(2*R H^2) ≤ S * goal (threshold c H)^2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (r.threshold_control hc).2 2) hs'.le)
    exact le_of_eq (by field_simp; ring)
  change 4*(100*(768 + 49152/scale H * S)) < S * goal (threshold c H)^2
  linarith

end ArrayChowla.Ladder
end
end

-- Chowla.Ladder.Removal
/-! # Supplying simultaneous mark removal from prime counts and wave nets -/

noncomputable section
noncomputable section
open Filter Finset

namespace ArrayChowla.Ladder
open Levels Levels.Band

variable {Z c δ : ℝ} {H j k ℓ : ℕ} {W : Waves}

/-- All the controls needed to select a single index at the two lengths. -/
structure Available (H ℓ : ℕ) (Z δ : ℝ) : Prop where
  size : H ≤ 2^ℓ*H
  small : Small δ
  center : 1 < Z
  large : ∀ k ∈ indices H, ℓ < k
  prime : ∀ k ∈ indices H, ∀ j : ℕ, k-ℓ ≤ j → j ≤ k →
    2^ℓ*H ≤ 2^j ∧
    allowance δ k ≤ mass (row (width δ) j) ∧
    (mass (row (width δ) j))⁻¹ ≤ scale H ∧
    (Erase.modulus (row (width δ) j):ℝ)^2 ≤ Z/32

theorem mass_control (r : Room H) (hc : c ≤ 1) (hu : Usable c H)
    (hi : Index H k) (g : Gap H ℓ) (hj : k-ℓ ≤ j) (hj' : j ≤ k)
    (ht : CountAt ((2:ℝ)^j)) :
    allowance (threshold c H) k ≤ mass (row (width (threshold c H)) j) ∧
    (mass (row (width (threshold c H)) j))⁻¹ ≤ scale H := by
  let δ := threshold c H
  have hd := hu.ready.small
  have hl := (hu.index k ℓ hi g).1
  have hjp : 0 < j := by omega
  have hkp : 0 < k := by omega
  have hp : 1 < (↑(2^j:ℕ):ℝ) := by
    push_cast
    exact one_lt_pow₀ (by norm_num) hjp.ne'
  have hlog := Real.log_pos hp
  have h₁ : 100 * Real.log H ≤ Real.log (↑(2^j:ℕ):ℝ)^2 := by
    push_cast
    exact (r.growth hi g hj).2
  have hr : 0 < R H := by linarith [r.loglog]
  have h₂ : 100 / Real.log (↑(2^j:ℕ):ℝ)^2 ≤ width δ := by
    apply le_trans _ (r.threshold_control hc).1
    rw [div_le_div_iff₀ (by positivity) hr]
    linarith [r.loglog_le]
  have hn : CountAt (↑(2^j:ℕ):ℝ) := by push_cast; exact ht
  have h₃ := strip_lower hp hn hd.width_one h₂
  have h₄ : Real.log (↑(2^j:ℕ):ℝ) ≤ (k:ℝ) := by
    push_cast
    rw [Real.log_pow]
    exact (mul_le_of_le_one_right (Nat.cast_nonneg _) (show Real.log 2 ≤ 1 by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)])).trans
        (Nat.cast_le.mpr hj')
  have hs : allowance δ k ≤ mass (row (width δ) j) :=
    (div_le_div_of_nonneg_left (width_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_left h₄ (by norm_num : (0:ℝ) ≤ 64))).trans h₃
  refine ⟨hs,?_⟩
  have hw : 1/R H ≤ width δ := (r.threshold_control hc).1
  have h₅ : (scale H)⁻¹ ≤ allowance δ k := by
    have hp' := zero_lt_one.trans_le r.scale_one
    rw [allowance,← one_div]
    apply le_trans _ (div_le_div_of_nonneg_right hw (by positivity : 0 ≤ 64*(k:ℝ)))
    rw [← div_mul_eq_div_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have hv : (k:ℝ) ≤ right H := hi.2
    calc
      _ = 64 * (k:ℝ) * R H := by ring
      _ ≤ 64 * right H * Real.log H := mul_le_mul
        (mul_le_mul_of_nonneg_left hv (by norm_num)) r.loglog_le hr.le
        (by unfold right; positivity)
      _ ≤ _ := r.exponent
  have hl' := h₅.trans hs
  have hs' := inv_anti₀ (inv_pos.mpr (zero_lt_one.trans_le r.scale_one)) hl'
  simpa only [inv_inv] using hs'

theorem available_eventually (hθ : Theta) (hc : 0 < c) (hc' : c < 1) :
    ∀ᶠ H : ℕ in atTop, ∀ Z : ℝ, 1 < Z → 0 < R Z → 64*(H:ℝ) ≤ Z →
      (H:ℝ) ≤ 2*(R Z)^12 → ∀ ℓ : ℕ, Gap H ℓ → Available H ℓ Z (threshold c H) := by
  obtain ⟨A,hA⟩ := eventually_atTop.1 hθ.count
  filter_upwards [usable_eventually hc hc',room_eventually,uniform_scale,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop A] with H hu r hs hH
  intro Z hz hr hh ht ℓ g
  obtain ⟨hl,hf⟩ := hs Z hz hr hh ht
  have hle : H ≤ 2^ℓ*H := Nat.le_mul_of_pos_left _ (by positivity)
  refine ⟨hle,hu.ready.small,hz,fun k h => (hu.index k ℓ (mem_indices h) g).1,?_⟩
  intro k hk j hj hj'
  have hi := mem_indices hk
  have h₁ := (r.growth hi g hj).1
  have h₂ := band_below_sqrt hi le_rfl hz hf
  have h₃ : A ≤ (2:ℝ)^j := hH.trans (by exact_mod_cast hle.trans h₁)
  have hm := mass_control r hc'.le hu hi g hj hj' (hA _ h₃)
  exact ⟨h₁,hm.1,hm.2,period_small hz hl h₂ hj'⟩

namespace Available
variable (D : Available H ℓ Z δ)
include D

theorem bands (t : ℕ) (ht : t ≤ ℓ) :
    Gram.Bands (indices H) (fun k => row (width δ) (k-t)) (allowance δ) where
  prime _ _ := strip_prime _ _
  nonempty := by
    intro k hk
    have h₁ := D.large k hk
    have hp : 0 < allowance δ k := by
      have hδ := D.small.pos
      have hkp : 0 < k := by omega
      unfold allowance width
      positivity
    exact nonempty_of_mass_pos (hp.trans_le
      (D.prime k hk (k-t) (by omega) (by omega)).2.1)
  small _ _ := strip_upper (by positivity) _
  disjoint := by
    intro i hi j hj h
    have h₁ := D.large i hi
    have h₂ := D.large j hj
    exact row_disjoint _ (by omega)
  weight k hk := (D.prime k hk (k-t) (by omega) (by omega)).2.1

theorem large_at (t : ℕ) (ht : t ≤ ℓ) :
    Gram.Large (indices H) (fun k => row (width δ) (k-t))
      Z ((2:ℝ)^ℓ*Z) H (2^ℓ*H) (scale H) where
  reciprocal k hk := (D.prime k hk (k-t) (by omega) (by omega)).2.2.1
  period := by
    intro k hk
    have hlo : Z ≤ (2:ℝ)^ℓ*Z :=
      le_mul_of_one_le_left (zero_le_one.trans D.center.le) (one_le_pow₀ (by norm_num))
    rw [min_eq_left hlo]
    exact (D.prime k hk (k-t) (by omega) (by omega)).2.2.2
  lower := by
    intro k hk p hp
    rw [max_eq_right D.size]
    exact (D.prime k hk (k-t) (by omega) (by omega)).1.trans
      (strip_dyadic _ _ _ hp).1

end Available

/-- The simultaneous selection in §A.3 requires just theta and nets. -/
theorem selector_eventually (hθ : Theta) (hn : Nets W) (hc : 0 < c) (hc' : c < 1) :
    ∀ᶠ H : ℕ in atTop, ∀ Z : ℝ, 1 < Z → 0 < R Z → 64*(H:ℝ) ≤ Z →
      (H:ℝ) ≤ 2*(R Z)^12 → ∀ ℓ : ℕ, Gap H ℓ → Selector W Z H ℓ (threshold c H) := by
  filter_upwards [available_eventually hθ hc hc',hn.windows,room_eventually] with H h₁ h₂ r
  intro Z hz hr hh ht ℓ g f hf
  have D := h₁ Z hz hr hh ht ℓ g
  have hleft := D.bands 0 (Nat.zero_le _)
  have hright := D.bands ℓ le_rfl
  obtain ⟨k,hk,hp,hq,hp',_⟩ := Gram.four (fun k _ => allowance_nonneg _ k)
    (goal_pos (threshold c H)).le (f := f) hf hleft hright (h₂ ℓ g Z hh)
    (D.large_at 0 (Nat.zero_le _)) (D.large_at ℓ le_rfl) (selection_price r hc'.le)
  exact ⟨k,_,_,_,mem_indices hk,row_range D.small.width_one (hleft.nonempty k hk),
    row_full D.small.width_one k,row_range D.small.width_one (hright.nonempty k hk),
    le_rfl,hp,hq,hp'⟩

/-- The remaining analytic input at the small lengths. -/
def EarlyRaising (W : Waves) (c : ℝ) : Prop :=
  ∀ᶠ H : ℕ in atTop, ∀ Z : ℝ, 1 < Z → 0 < R Z → 64*(H:ℝ) ≤ Z →
    (H:ℝ) ≤ 2*(R Z)^12 → RaiseAt W Z H (threshold c H)

theorem early_supply (hθ : Theta) (hn : Nets W) (hc : 0 < c) (hc' : c < 1)
    (hr : EarlyRaising W c) : ∃ M, Early W c M := by
  obtain ⟨M,hM⟩ := eventually_atTop.1 ((selector_eventually hθ hn hc hc').and hr)
  refine ⟨M,?_⟩
  intro H hh Z hz hR h₁ h₂ ℓ g
  exact ⟨(hM H hh).1 Z hz hR h₁ h₂ ℓ g,(hM H hh).2 Z hz hR h₁ h₂⟩

end ArrayChowla.Ladder
end
end

-- Chowla.Ladder.Limit
/-! # The maximal local correlation for arbitrarily slowly growing lengths -/

-- A different signal can be used at each outer scale. A global instance
-- would identify those choices and make uniformity impossible to state.
noncomputable section
noncomputable section
open Filter
open scoped Topology

namespace ArrayChowla.Ladder
variable {rowTag : ℕ} [σ₀ : ArrayChowla.Signal rowTag]
open Levels Levels.Harmonic

/-- The maximum is taken after the starting point is chosen. -/
def peak (W : Waves) (u h : ℕ) : ℝ :=
  sSup {v : ℝ | ∃ a ∈ W.atoms, On u h a ∧ ‖corr plain a (Finset.Ico u (u+h))‖ = v}

def mean (W : Waves) (x h : ℕ) : ℝ :=
  (∑ u ∈ Finset.Ico x (2*x), peak W u h) / (x*h:ℝ)

theorem peak_nonneg (W : Waves) (u h : ℕ) : 0 ≤ peak W u h := by
  apply Real.sSup_nonneg
  rintro _ ⟨a,_,_,rfl⟩
  exact norm_nonneg _

theorem mean_nonneg (W : Waves) (x h : ℕ) : 0 ≤ mean W x h :=
  div_nonneg (Finset.sum_nonneg fun _ _ => peak_nonneg _ _ _) (by positivity)

variable {W : Waves} {x h N M J : ℕ} {v c b a C η : ℝ}

/-- Finite sums of suprema are bounded by the same bound as all
independent choices. No maximizer or compactness assumption enters. -/
theorem sum_peak_le (s : Finset ℕ)
    (hb : ∀ A : ℕ → Word, (∀ u ∈ s, A u ∈ W.atoms ∧ On u h (A u)) →
      ∑ u ∈ s, ‖corr plain (A u) (Finset.Ico u (u+h))‖ ≤ v) :
    ∑ u ∈ s, peak W u h ≤ v := by
  induction s using Finset.induction_on generalizing v with
  | empty =>
    simpa using hb 0 (by simp)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,← le_sub_iff_add_le]
    unfold peak
    refine csSup_le ?_ ?_
    · exact ⟨0,0,W.zero,fun n hn => (hn rfl).elim,by simp [corr]⟩
    rintro _ ⟨a,ha,ha',rfl⟩
    rw [le_sub_iff_add_le,add_comm,← le_sub_iff_add_le]
    apply ih
    intro A hA
    have hb' := hb (Function.update A i a) (by
      intro u hu
      rcases Finset.mem_insert.mp hu with he|hu
      · subst u
        simpa using And.intro ha ha'
      · have hne : u ≠ i := fun e => hi (e ▸ hu)
        simpa only [Function.update_of_ne hne] using hA u hu)
    rw [Finset.sum_insert hi,Function.update_self] at hb'
    have he : ∑ u ∈ s, ‖corr plain (Function.update A i a u) (Finset.Ico u (u+h))‖ =
        ∑ u ∈ s, ‖corr plain (A u) (Finset.Ico u (u+h))‖ := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [Function.update_of_ne (show u ≠ i from fun e => hi (e ▸ hu))]
    rw [he] at hb'
    linarith

/-- No lower bound on h as a function of x is required. -/
theorem mean_le (hb : 0 < b) (he : 0 < η) (hC : 0 ≤ C) (hJ : 2 ≤ J)
    (hphase : Phased W) (ht : Tail c b C J M) (d₀ : Early W c M)
    (hx : Big x a η) (hl : M ≤ height x) (late : Late W x a b c C η J)
    (hh : 2^M ≤ h) (hh' : h ≤ x) :
    mean W x h ≤ b := by
  have hpos : 0 < h := lt_of_lt_of_le (by positivity) hh
  have hx' := hpos.trans_le hh'
  unfold mean
  rw [div_le_iff₀ (by positivity),← mul_assoc]
  apply sum_peak_le
  intro A hA
  exact (sliding_bound hb he hC hJ hphase ht d₀ hx hl late hh hh'
    ⟨fun u hu => (hA u hu).1,fun u hu => (hA u hu).2⟩).le

omit σ₀ in
/-- A threshold independent of the input array, provided the terminal
bound is available at the scale of the sliding average. -/
theorem uniform_at (hc : 0 < c) (hc' : c < 1) (hphase : Phased W) (early : Early W c N)
    (hb : 0 < b) (ha : 0 < a) (he : 0 < η) (hC : 0 ≤ C) (hJ : 2 ≤ J) :
    ∃ D : ℕ, ∀ x h : ℕ, D ≤ h → h ≤ x → ∀ {rowTag : ℕ} [_s : Signal rowTag],
      Late W x a b c C η J → mean W x h ≤ b := by
  obtain ⟨m,hm,ht⟩ := tail_exists (C := C) hc hc' hb J N
  have hd : Early W c m := fun H hh => early H (hm.trans hh)
  have h₁ := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (big_eventually ha he)
  have h₂ := (height_tendsto.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop m
  obtain ⟨x₀,hx₀⟩ := eventually_atTop.1 (h₁.and h₂)
  refine ⟨max x₀ (2^m),?_⟩
  intro x h hh hh' rowTag s hl
  obtain ⟨h₃,h₄⟩ := max_le_iff.mp hh
  obtain ⟨hx,hh₀⟩ := hx₀ x (h₃.trans hh')
  exact mean_le hb he hC hJ hphase ht hd hx hh₀ hl h₄ hh'

end ArrayChowla.Ladder
end
end
