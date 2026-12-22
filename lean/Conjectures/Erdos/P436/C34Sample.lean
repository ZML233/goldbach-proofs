import Mathlib
import Conjectures.Erdos.P436.C25Divisors
import Conjectures.Erdos.P436.C28Prefix

-- SPDX-License-Identifier: Apache-2.0
/- Erdős 436 (ii). Regrouped for v4.36.0, with changes to instances, proofs and names.
Adapted from Brice Pouly, affine correlations, hexagon:2612.02133v2.
https://github.com/Vulkin-prog/affine-elliott-lean/tree/0ab1014590b54c25ad1ccee5bb29ad43281ac785
The Chowla components derive from Vlado Vojdanovski and Codex,
https://github.com/Vlado-V/ordinary-chowla/tree/eb022d3b81880c295389e55757edebb56e03eb8d
including the Goldbach port, Conjectures.Goldbach.ChowlaLiouvilleAllOrders,
https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/cc0323672b6c821bdddce95702b9b6b2208d4e3c
Progression and lattice arguments by OpenAI and collaborators from
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1
All these sources are licensed under Apache-2.0. -/

-- Chowla.Sample.Budget
noncomputable section
open Filter Real Finset Chowla.Divisors
noncomputable section
namespace Chowla.Sample

variable {Q N s r : ℕ} {t l τ c : ℝ}

private theorem log_coords (hQ : 10 ≤ Q) :
    log (9*(Q:ℝ)^2+1) ≤ 3 * log Q := by
  have hq : 10 ≤ (Q:ℝ) := by exact_mod_cast hQ
  have h : 0 < (Q:ℝ) := by linarith
  calc
    _ ≤ log ((Q:ℝ)^3) := by
      apply log_le_log (by positivity)
      nlinarith only [show 1 ≤ (Q:ℝ)^2 by nlinarith, mul_le_mul_of_nonneg_right hq (sq_nonneg (Q:ℝ))]
    _ = _ := by rw [Real.log_pow]; norm_num

private theorem log_count (hQ : 10 ≤ Q) (hN : 0 < N)
    (hb : N ≤ (Q^2+1)^((r+1)*(2*Q)) * (9*Q^2+1)^s) :
    log (2*(N:ℝ)) ≤ 9*((r:ℝ)+1)*Q * log Q + (s:ℝ) * 3 * log Q := by
  have h : (0:ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
  have hq : 1 ≤ (Q:ℝ) := by exact_mod_cast (show 1 ≤ Q by omega)
  have hL := Real.log_nonneg hq
  have hi : 2*N ≤ (9*Q^2+1)^(1+(r+1)*(2*Q)+s) := by
    rw [pow_add, pow_add, pow_one, mul_assoc]
    exact Nat.mul_le_mul (by nlinarith)
      (hb.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)))
  have he : (2*(N:ℝ)) ≤ (9*(Q:ℝ)^2+1)^(1+(r+1)*(2*Q)+s) := by exact_mod_cast hi
  apply (Real.log_le_log (by positivity) he).trans
  rw [log_pow]
  apply (mul_le_mul_of_nonneg_left (log_coords hQ) (Nat.cast_nonneg _)).trans
  push_cast
  have hc : 1 ≤ ((r:ℝ)+1)*Q := (le_mul_of_one_le_left h.le (by simp)).trans' hq
  linarith only [mul_le_mul_of_nonneg_right hc hL]

private theorem table_half (Q r : ℕ) {B : ℝ} (hB : 0 < B)
    (hc : 18*((r:ℝ)+1)*log Q*B*growth c Q ≤ Q) :
    9*((r:ℝ)+1)*Q * log Q ≤ (Q:ℝ)^2 / B * growth (-c) Q / 2 := by
  have hG := growth_pos c Q
  rw [growth_neg]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg Q)]

private theorem mask_half (Q D : ℕ) (A : Finset ℕ) (hm : 0 < mass A) (hL : 0 ≤ log Q)
    (hc : 24*(3*(D:ℝ)+1)*log Q ≤ growth (τ+l-t-c) Q) :
    (slots A D (Q^2) (growth l Q) (growth (-τ) Q):ℝ) * 6 * log Q ≤
      (Q:ℝ)^2 / (growth t Q / mass A) * growth (-c) Q / 2 := by
  have ht := growth_pos t Q
  have hl := growth_pos l Q
  have hτ := growth_pos τ Q
  have hτ' := growth_pos (-τ) Q
  have hG := growth_pos c Q
  unfold slots
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Nat.floor_le (by positivity)) (by norm_num : (0:ℝ) ≤ 6)) hL).trans
  rw [show τ+l-t-c = τ+l+(-t)+(-c) by ring, growth_add, growth_add, growth_add,
    growth_neg, growth_neg] at hc
  rw [growth_neg, growth_neg, Nat.cast_pow]
  field_simp at hc ⊢
  linarith only [mul_le_mul_of_nonneg_left hc (sq_nonneg (Q:ℝ))]

theorem budget_eventually (r D : ℕ) (hc : 0 < c)
    (hgap : 0 < τ+l-t-c) :
    ∀ᶠ Q : ℕ in atTop, ∀ (A : Finset ℕ) (N : ℕ),
      0 < mass A → log (growth t Q / mass A) ≤ 2*allowance Q → 0 < N →
      N ≤ (Q^2+1)^((r+1)*(2*Q)) *
        (9*Q^2+1)^(2*slots A D (Q^2) (growth l Q) (growth (-τ) Q)) →
      log (2*(N:ℝ)) ≤ (Q:ℝ)^2 / (growth t Q / mass A) * growth (-c) Q := by
  filter_upwards [eventually_ge_atTop 10, log_atTop.eventually_ge_atTop 0,
    public_eventually hc (show (0:ℝ) < 18*((r:ℝ)+1) by positivity),
    log_le_growth hgap (show (0:ℝ) < 24*(3*(D:ℝ)+1) by positivity)] with Q hQ hL hp hs
  intro A N hm hB hN hn
  apply (log_count hQ hN hn).trans
  have e := table_half Q r (div_pos (growth_pos t Q) hm) (hp _ (div_pos (growth_pos t Q) hm) hB)
  rw [Nat.cast_mul,Nat.cast_ofNat]
  linarith only [e, mask_half Q D A hm hL hs]

theorem accuracy_eventually (k b : ℕ) {ε : ℝ} (hε : 0 < ε) (hgap : 0 < l-k*τ) :
    ∀ᶠ Q : ℕ in atTop, 8*b * ((k:ℝ)^2 / (growth l Q * growth (-τ) Q ^ k)) ≤ ε := by
  filter_upwards [growth_eventually hgap (8*b*(k:ℝ)^2/ε)] with Q hQ
  rw [← growth_mul, ← growth_add, mul_neg, ← sub_eq_add_neg, ← mul_div_assoc,
    div_le_iff₀ (growth_pos ..), mul_comm ε]
  exact (div_le_iff₀ hε).mp hQ

end Chowla.Sample
end
end

-- Chowla.Sample.Choice
/-! # Fixing the lower predictor and balancing the exponents -/

noncomputable section
open Filter Real Finset Chowla.Divisors Chowla.Law
noncomputable section
namespace Chowla.Sample

variable {ε β : ℝ} {k : ℕ}

theorem exists_fixed (u : Cut) (b : ℕ) (hε : 0 < ε) :
    ∃ (g : Obs) (J : Finset ℚ) (r D : ℕ), Fit u b g (ε/32) ∧
      Public J g r ∧ 0 ∉ J ∧ J.Nonempty ∧ 0 < D ∧ Clears J D := by
  obtain ⟨g,hg⟩ := exists_fit u b (show 0 < ε/32 by positivity)
  obtain ⟨K,hK,hread⟩ := hg.ext
  let J := insert (1:ℚ) K
  have hJ : 0 ∉ J := by simpa [J] using disjoint_singleton_right.mp hK
  obtain ⟨r,hr⟩ := public_of_reads (hread.mono (subset_insert (1:ℚ) K))
  let D := ∏ s ∈ J, s.den
  have hD : 0 < D := prod_pos fun s _ => s.den_pos
  refine ⟨g,J,r,D,hg,hr,hJ,insert_nonempty ..,hD,?_⟩
  intro s hs
  obtain ⟨a,ha⟩ := dvd_prod_of_mem Rat.den hs
  have e : (D:ℚ)*s = (((a:ℤ) * s.num : ℤ):ℚ) := by
    rw [show D = s.den*a from ha, Nat.cast_mul, mul_comm (s.den:ℚ), mul_assoc,
      Rat.den_mul_eq_num, Int.cast_mul, Int.cast_natCast]
  unfold offset
  rw [e, Int.floor_intCast]

theorem sites_eventually (J : Finset ℚ) :
    ∀ᶠ Q : ℕ in atTop, ∀ d : ℕ, d < 2*Q → ∀ s ∈ J, |(d:ℚ)*s| ≤ ((Q^2:ℕ):ℚ) := by
  have hs : ∀ᶠ Q : ℕ in atTop, ∀ s ∈ J, 2*|s| ≤ (Q:ℚ) :=
    J.eventually_all.mpr fun s _ => tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [hs] with Q h
  intro d hd s hsj
  have he : (d:ℚ) ≤ 2*Q := by exact_mod_cast hd.le
  rw [abs_mul, Nat.abs_cast, Nat.cast_pow]
  apply (mul_le_mul_of_nonneg_right he (abs_nonneg s)).trans
  linarith only [mul_le_mul_of_nonneg_left (h s hsj) (Nat.cast_nonneg Q)]

theorem exponents (hβ : 0 < β) (hk : 0 < k) :
    ∃ γ τ c : ℝ, 0 < γ ∧ γ < β ∧ 0 < τ ∧ 0 < c ∧
      0 < τ + (β-γ) - (β+γ) - c ∧ 0 < β-γ-k*τ := by
  let τ := β / (4*k)
  have ht : 0 < τ := by unfold τ; positivity
  have h₁ : (1:ℝ) ≤ k := by exact_mod_cast hk
  have e : (k:ℝ)*τ = β/4 := by unfold τ; field_simp
  have h₂ := mul_le_mul_of_nonneg_right h₁ ht.le
  refine ⟨τ/8,τ,τ/4,by positivity,?_,ht,by positivity,?_,?_⟩ <;>
    linarith only [ht,hβ,e,h₂]

def tolerance (ε : ℝ) (b : ℕ) : ℝ := ε / (8 * (b+1))

theorem tolerance_pos (hε : 0 < ε) (b : ℕ) : 0 < tolerance ε b := by
  unfold tolerance
  positivity

private theorem tolerance_mul (hε : 0 < ε) (b : ℕ) : tolerance ε b * b ≤ ε/8 := by
  apply (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
    (tolerance_pos hε b).le).trans_eq
  unfold tolerance
  field_simp

theorem finish_numeric {δ x μ y : ℝ} {b Q H : ℕ} (hε : 0 < ε)
    (hδ : 0 ≤ δ) (hm : 0 < μ) (he : 8*(b:ℝ) * y ≤ ε/2)
    (hx : x ≤ tolerance ε b * b * Q * μ) :
    2*H*(4*Q*(δ+ε/32) + x / μ) + Q*b * (8*H*y) ≤
      (16*δ+ε) * Q * H := by
  have hQ := Nat.cast_nonneg (α := ℝ) Q
  have hH := Nat.cast_nonneg (α := ℝ) H
  have hs := ((div_le_iff₀ hm).mpr hx).trans
    (mul_le_mul_of_nonneg_right (tolerance_mul hε b) hQ)
  have hQH := mul_nonneg hQ hH
  linarith only [mul_le_mul_of_nonneg_right hs hH, mul_le_mul_of_nonneg_right he hQH,
    mul_nonneg hδ hQH]

end Chowla.Sample
end
end

-- Chowla.Sample.Initial
noncomputable section
open Filter Real Finset Chowla.Divisors Chowla.Law
noncomputable section
namespace Chowla.Sample

def Supply : Prop :=
  ∀ (J : Finset ℚ) (D : ℕ), Clears J D → 0 < D →
    ∃ β : ℝ, 0 < β ∧ ∀ γ : ℝ, 0 < γ → γ < β → ∀ η : ℝ, 0 < η →
      ∀ᶠ Q : ℕ in atTop, ∃ A : Finset ℕ,
        (∀ d ∈ A, Q ≤ d ∧ d < 2*Q) ∧ (∀ d ∈ A, D ∣ d) ∧
        0 < mass A ∧ log (1 / mass A) ≤ allowance Q ∧
        (∀ u b, discarded u b A D J (growth (β-γ) Q) (growth (β+γ) Q) ≤
          η*b*Q*mass A) ∧
        (∀ u b, I u b (fun _ n => w A n / mass A -
          W A (growth (β-γ) Q) (growth (β+γ) Q) n) ≤ η*b)

def Initial (u : Cut) (b : ℕ) (ε c η : ℝ) (Q : ℕ) : Prop :=
  ∃ (A : Finset ℕ) (U V : ℝ) (book : Finset (Fin (Q^2) → ℝ))
      (a : ℕ → ℕ → Fin (Q^2) → ℝ),
    0 < Q ∧ (∀ d ∈ A, Q ≤ d ∧ d < 2*Q) ∧ 0 < mass A ∧ 0 < U ∧ 0 < V ∧
    1 ≤ V / mass A ∧ log (V / mass A) ≤ 2*allowance Q ∧
    (∀ u' b', I u' b' (fun _ n => w A n / mass A - W A U V n) ≤ η*b') ∧
    (∀ X n, a X n ∈ book) ∧ (∀ v ∈ book, ∀ i, |v i| ≤ 1) ∧
    log (2*(book.card:ℝ)) ≤ (Q:ℝ)^2 / (V / mass A) * growth (-c) Q ∧
    ∀ {f : Obs} {δ : ℝ} {B : ℕ}, Fit u B f δ → 2*Q*b ≤ B →
      risk u (Q*b) (Q^2) f (fun n => W A U V n) a ≤
        (16*δ+ε) * Q * (Q:ℝ)^2

theorem initial_of_supply (hs : Supply) (u : Cut) (b : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ η : ℝ, 0 < η → ∀ᶠ Q : ℕ in atTop, Initial u b ε c η Q := by
  obtain ⟨g,J,r,D,hg,⟨K,code,hp⟩,hJ,hk,hD,hc⟩ := exists_fixed u b hε
  obtain ⟨β,hβ,ha⟩ := hs J D hc hD
  obtain ⟨γ,τ,c,hγ,hγ',hτ,hc',hsize,herror⟩ := exponents hβ (card_pos.mpr hk)
  refine ⟨c,hc',?_⟩
  intro η hη
  let ξ := min η (tolerance ε b)
  have hξ : 0 < ξ := lt_min hη (tolerance_pos hε b)
  filter_upwards [eventually_ge_atTop K, ha γ hγ hγ' ξ hξ, sites_eventually J, eventually_ge_atTop 2,
    mask_eventually hτ, cap_eventually (add_pos hβ hγ),
    budget_eventually r D hc' hsize,
    accuracy_eventually J.card b (half_pos hε) herror] with Q hK hA hsites hQ hθ hcap hbook herr
  obtain ⟨A,hr,hd,hm,hM,hbad,hlost⟩ := hA
  have h : Setup A D J Q (Q^2) :=
    ⟨by omega, by nlinarith, hD,hJ,hk,hr,hd,hm,hc, fun d had => hsites d (hr d had).2⟩
  obtain ⟨hV,hB⟩ := hcap A D J _ h hM
  obtain ⟨book,a,hmemb,hw,hnum,hrisk⟩ := finite_start h hg hp (hK.trans (by nlinarith))
    (growth_pos (β-γ) Q) (growth_pos _ _) hθ (growth (β+γ) Q)
  refine ⟨A, growth (β-γ) Q, growth (β+γ) Q, book, a, h.hQ, hr, hm, growth_pos ..,
    growth_pos .., hV, hB, ?_, hmemb, hw, hbook A book.card hm hB
      (card_pos.mpr ⟨_,hmemb 0 0⟩) hnum, ?_⟩
  · intro u' b'
    exact (hlost u' b').trans (mul_le_mul_of_nonneg_right (min_le_left ..) (Nat.cast_nonneg _))
  · intro f δ B hf hB'
    have he : discarded u b A D J (growth (β-γ) Q) (growth (β+γ) Q) ≤
        tolerance ε b * b * Q * mass A :=
      (hbad u b).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_right ..)
          (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) hm.le)
    rw [← Nat.cast_pow]
    exact (hrisk hf hB').trans (finish_numeric (H := Q^2) hε hf.nonneg hm herr he)

end Chowla.Sample
end
end

-- Chowla.Sample.Limit
/-! # Vanishing discarded mass and exact ordinary normalization -/

noncomputable section
open Filter Real Finset Chowla.Divisors Chowla.Law
open scoped Topology
noncomputable section
namespace Chowla.Sample

/-- A vanishing sequence of tolerances for all sufficiently large Q,
keeping one fixed exponent in the logarithmic bound. -/
theorem vanishing {u : Cut} {b : ℕ} {ε c : ℝ}
    (h : ∀ η : ℝ, 0 < η → ∀ᶠ Q : ℕ in atTop, Initial u b ε c η Q) :
    ∃ η : ℕ → ℝ, (∀ Q, 0 < η Q) ∧ Tendsto η atTop (𝓝 0) ∧
      ∀ᶠ Q : ℕ in atTop, Initial u b ε c (η Q) Q := by
  classical
  let tol := fun j : ℕ => 1 / ((j:ℝ)+1)
  let P := fun Q j : ℕ => Initial u b ε c (tol j) Q
  let r := fun Q => Nat.findGreatest (P Q) Q
  have he (j : ℕ) : ∀ᶠ Q in atTop, P Q j := h (tol j) (by unfold tol; positivity)
  have hr : Tendsto r atTop atTop := by
    apply tendsto_atTop.mpr
    intro j
    filter_upwards [eventually_ge_atTop j, he j] with Q hj hh
    exact Nat.le_findGreatest (P := P Q) hj hh
  refine ⟨fun Q => tol (r Q), fun _ => by unfold tol; positivity,
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hr, ?_⟩
  filter_upwards [he 0] with Q hh
  exact Nat.findGreatest_spec (P := P Q) (Nat.zero_le _) hh

/-- A version of the initial dictionary assertion with a single o(1) term. -/
theorem vanishing_of_supply (hs : Supply) (u : Cut) (b : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ η : ℕ → ℝ, (∀ Q, 0 < η Q) ∧ Tendsto η atTop (𝓝 0) ∧
      ∀ᶠ Q : ℕ in atTop, Initial u b ε c (η Q) Q := by
  obtain ⟨c,hc,h⟩ := initial_of_supply hs u b hε
  exact ⟨c,hc,vanishing h⟩

variable {A : Finset ℕ} {Q : ℕ} {U V η : ℝ}

theorem I_weight (u : Cut) (b : ℕ) (hQ : 0 < Q)
    (ha : ∀ d ∈ A, Q ≤ d ∧ d < 2*Q) (hm : 0 < mass A)
    (he : I u b (fun _ n => w A n / mass A - W A U V n) ≤ η*b) :
    (1-η)*b ≤ I u b (fun _ n => W A U V n) ∧
      I u b (fun _ n => W A U V n) ≤ b := by
  have hw : Bdd fun _ n : ℕ => w A n := bdd_w A Nat.cast
  have heq : I u b (fun _ n => w A n * (mass A)⁻¹) = b := by
    rw [I_mul_const u b hw, I_w u b A (fun d hd => hQ.trans_le (ha d hd).1),
      mul_inv_cancel_right₀ hm.ne']
  simp only [div_eq_mul_inv] at he
  rw [I_sub _ _ (hw.mul (bdd_const _)) (bdd_W ..), heq] at he
  refine ⟨by linarith only [he], ?_⟩
  exact (I_mono _ _ (bdd_W ..) (hw.mul (bdd_const (mass A)⁻¹)) (fun X n => by
    simpa only [div_eq_mul_inv] using W_le A U V n)).trans_eq heq

theorem weight_period_mean (u : Cut) (hQ : 0 < Q)
    (ha : ∀ d ∈ A, Q ≤ d ∧ d < 2*Q) (hm : 0 < mass A)
    (he : I u 1 (fun _ n => w A n / mass A - W A U V n) ≤ η*1) :
    (1-η)*(2*Q).factorial ≤ ∑ n ∈ range (2*Q).factorial, W A U V n ∧
      (∑ n ∈ range (2*Q).factorial, W A U V n) ≤ (2*Q).factorial := by
  obtain ⟨hl,hr⟩ := I_weight u 1 hQ ha hm (η := η) (by simpa using he)
  have hp : ∀ x : ℕ, W A U V (x+(2*Q).factorial:ℕ) = W A U V x :=
    fun x => W_modEq hQ ha _ _ (by show _ % _ = _ % _; simp)
  have eq := I_period_mul u 1 _ (bdd_W A U V) hp
  rw [Nat.cast_one, one_mul] at eq
  rw [Nat.cast_one, mul_one] at hl
  rw [Nat.cast_one] at hr
  rw [← eq, mul_comm (1-η)]
  exact ⟨mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _),
    mul_le_of_le_one_right (Nat.cast_nonneg _) hr⟩

end Chowla.Sample
end
end

-- Chowla.Sample.SeedScale
/-! # The two numerical bounds needed at the start of iteration -/

noncomputable section
open Filter Real Finset
noncomputable section
namespace Chowla.Sample

def rho₀ (Q : ℕ) : ℝ := exp (-((log (log Q))^(19/10 : ℝ)))

def cap₀ (Q : ℕ) : ℝ := exp (exp (log (log Q) / 4))

theorem stage_cap_eventually :
    ∀ᶠ Q : ℕ in atTop, 2 * allowance Q ≤ exp (log (log Q) / 4) := by
  have small := isLittleO_log_rpow_atTop (show (0:ℝ) < 1/20 by norm_num)
  filter_upwards [log_atTop.eventually_gt_atTop 0,
    log_atTop.eventually (small.bound (show (0:ℝ) < 1/2 by norm_num))] with Q hL hs
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hL _)] at hs
  have hl := (le_abs_self _).trans hs
  have e : exp (log (log Q) / 4) = (log Q)^(1/4:ℝ) := by
    rw [Real.rpow_def_of_pos hL]
    congr 1
    ring
  rw [e, show (1/4:ℝ) = 1/5 + 1/20 by norm_num, Real.rpow_add hL, allowance]
  linarith only [mul_le_mul_of_nonneg_left hl (Real.rpow_pos_of_pos hL (1/5)).le]

theorem stage_budget_eventually {c : ℝ} (hc : 0 < c) :
    ∀ᶠ Q : ℕ in atTop, growth (-c) Q ≤ rho₀ Q := by
  have hpow : Tendsto (fun Q : ℕ => (log (log Q)) ^ (1/10:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (show (0:ℝ) < 1/10 by norm_num)).comp iterLog_atTop
  filter_upwards [iterLog_atTop.eventually_gt_atTop 0,
    (hpow.const_mul_atTop hc).eventually_ge_atTop 1] with Q hu he
  rw [growth, rho₀, exp_le_exp, neg_mul, neg_le_neg_iff]
  have e : log (log Q)^2 = (log (log Q))^(19/10:ℝ) * log (log Q)^(1/10:ℝ) := by
    rw [← Real.rpow_add hu]
    norm_num
  rw [e]
  linarith only [mul_le_mul_of_nonneg_right he (Real.rpow_pos_of_pos hu (19/10)).le]

end Chowla.Sample
end
end

-- Chowla.Sample.Weights
/-! # Initial weights and the corresponding prior on divisors -/

noncomputable section
open Finset Chowla.Divisors Chowla.Law
noncomputable section
namespace Chowla.Sample

def prior (A : Finset ℕ) (d : ℕ) : ℝ := (d:ℝ)⁻¹ / mass A

def K (d n : ℕ) : ℝ := if d ∣ n then d else 0

variable {A : Finset ℕ} {Q : ℕ} {U V ε : ℝ}

theorem prior_nonneg (A : Finset ℕ) (d : ℕ) : 0 ≤ prior A d :=
  div_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (mass_nonneg _)

theorem prior_sum (hm : 0 < mass A) : ∑ d ∈ A, prior A d = 1 := by
  unfold prior
  rw [← sum_div]
  exact div_self hm.ne'

theorem prior_kernel (hQ : 0 < Q) (hA : ∀ d ∈ A, Q ≤ d ∧ d < 2*Q)
    (n : ℕ) : ∑ d ∈ A, prior A d * K d n = w A n / mass A := by
  rw [w_nat, sum_div]
  apply sum_congr rfl
  intro d hd
  have h : (d:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hQ.trans_le (hA d hd).1).ne'
  unfold prior K
  split
  · rw [div_mul_eq_mul_div, inv_mul_cancel₀ h]
  · rw [mul_zero, zero_div]

/-- Numerical, periodic and prior properties of the weights for the
initial dictionary. The normalization is uniform over all ordinary cuts. -/
structure SeedWeights (A : Finset ℕ) (U V ε : ℝ) (Q : ℕ) : Prop where
  hQ : 0 < Q
  hA : ∀ d ∈ A, Q ≤ d ∧ d < 2*Q
  hm : 0 < mass A
  hU : 0 < U
  hV : 0 < V
  capLo : 1 ≤ V / mass A
  capHi : V / mass A ≤ cap₀ Q
  nonneg : ∀ x : ℕ, 0 ≤ W A U V x
  bound : ∀ x : ℕ, W A U V x ≤ V / mass A
  average : ∀ u b, (1-ε)*b ≤ I u b (fun _ n => W A U V n) ∧
    I u b (fun _ n => W A U V n) ≤ b
  window : ∀ z : ℤ, ∀ n : ℕ, (∑ i ∈ range n, W A U V (z+i)) ≤ n+2*(Q:ℝ)
  period : ∀ x y : ℕ, x ≡ y [MOD (2*Q).factorial] → W A U V x = W A U V y
  invariant : ∀ d : ℕ, d.Coprime (2*Q).factorial → ∀ x : ℕ,
    W A U V (d*x:ℕ) = W A U V x
  covered : ∀ n : ℕ, W A U V n ≤ ∑ d ∈ A, prior A d * K d n
  lost : ∀ u b, I u b (fun _ n =>
    (∑ d ∈ A, prior A d * K d n) - W A U V n) ≤ ε*b

theorem seedWeights_of_initial (hQ : 0 < Q)
    (hA : ∀ d ∈ A, Q ≤ d ∧ d < 2*Q) (hm : 0 < mass A)
    (hU : 0 < U) (hV : 0 < V) (h0 : 1 ≤ V / mass A)
    (hc : V / mass A ≤ cap₀ Q)
    (he : ∀ u b, I u b (fun _ n => w A n / mass A - W A U V n) ≤ ε*b) :
    SeedWeights A U V ε Q := by
  refine ⟨hQ,hA,hm,hU,hV,h0,hc,fun x => W_nonneg ..,fun x => W_le_cap _ _ hV.le x,
    fun u b => I_weight u b hQ hA hm (he u b),fun z n => sum_W_le _ _ _ z n hQ hA hm,
    fun _ _ h => W_modEq hQ hA U V h,fun _ h => W_coprime hQ hA U V h,?_,?_⟩
  · intro n
    rw [prior_kernel hQ hA]
    exact W_le ..
  · intro u b
    simp only [prior_kernel hQ hA]
    exact he u b

end Chowla.Sample
end
end

-- Chowla.Sample.Schedule
/-! # Numerical schedule for the paired prime stages

Stage j starts at j = 0 and consumes the slots j k through (j+1) k − 1.
The upper envelopes for slot ranges are deterministic. They include the
constant in the elementary prime supply estimate.
-/

noncomputable section
open Filter Real Finset
noncomputable section
namespace Chowla.Sample.Schedule

def u (Q : ℕ) : ℝ := log (log Q)
def m (Q : ℕ) : ℕ := ⌈100 * u Q⌉₊
def h (Q : ℕ) : ℕ := ⌈100 * log (u Q)⌉₊
def k (Q : ℕ) : ℕ := ⌈5 * log (u Q)⌉₊
def n (Q : ℕ) : ℕ := m Q * k Q

def v (Q i : ℕ) : ℝ :=
  if i < h Q * k Q then log (u Q)^10 else (n Q:ℝ)^6

def E (Q i : ℕ) : ℝ := u Q + 2 + ∑ t ∈ range i, 40 * v Q t

def X (Q i : ℕ) : ℝ := exp (exp (E Q i))

def cmp (Q j : ℕ) : ℝ :=
  if j < h Q then exp (5 * u Q) else exp (100 * (n Q:ℝ)^7)

def R (Q j : ℕ) : ℝ := (cmp Q j)^(k Q)

def B (Q : ℕ) (B₀ : ℝ) : ℕ → ℝ
  | 0 => B₀
  | j+1 => B Q B₀ j * (R Q j)^2

def g (Q j : ℕ) : ℝ := (u Q)^(19/10:ℝ) * (13/10:ℝ)^j
def rho (Q j : ℕ) : ℝ := exp (-(g Q j))
def theta (Q j : ℕ) : ℝ := exp (-(g Q j)/2)
def beta (Q : ℕ) : ℝ := ((2:ℝ)^(k Q))⁻¹
def L (Q : ℕ) : ℝ := (1 + 1/(n Q:ℝ)^2)^(k Q+1)

def early (Q : ℕ) : ℝ := 1 / (log (u Q))^2
def late (Q : ℕ) : ℝ := 1 / (u Q * log (u Q))
def slack (Q j : ℕ) : ℝ := if j < h Q then early Q else late Q

def e (Q : ℕ) (ε : ℝ) : ℕ → ℝ
  | 0 => √(ε/128)
  | j+1 => L Q * (e Q ε j + 2 * √(√(exp (8 * k Q / v Q (j * k Q)) - 1))) +
      2 * √(beta Q) + √(√(8 * (L Q * beta Q * rho Q j * R Q j / theta Q j)))

theorem rho_zero (Q : ℕ) : rho Q 0 = rho₀ Q := by simp [rho,g,u,rho₀]
theorem B_zero (Q : ℕ) (B₀ : ℝ) : B Q B₀ 0 = B₀ := rfl
theorem B_succ (Q : ℕ) (B₀ : ℝ) (j : ℕ) :
    B Q B₀ (j+1) = B Q B₀ j * (R Q j)^2 := rfl
theorem g_succ (Q j : ℕ) : g Q (j+1) = g Q j * (13/10) := by
  rw [g, g, pow_succ, mul_assoc]

theorem E_succ (Q i : ℕ) : E Q (i+1) = E Q i + 40 * v Q i := by
  simp only [E, sum_range_succ, add_assoc]

theorem X_pos (Q i : ℕ) : 0 < X Q i := exp_pos _
theorem X_gt_one (Q i : ℕ) : 1 < X Q i := one_lt_exp_iff.mpr (exp_pos _)
theorem log_X (Q i : ℕ) : log (X Q i) = exp (E Q i) := log_exp _
theorem v_nonneg (Q i : ℕ) : 0 ≤ v Q i := by unfold v; split <;> positivity
theorem E_mono (Q : ℕ) : Monotone (E Q) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [E_succ]
  exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (v_nonneg ..))

theorem X_mono (Q : ℕ) : Monotone (X Q) := fun _ _ h =>
  exp_le_exp.mpr (exp_le_exp.mpr (E_mono Q h))

theorem cmp_pos (Q j : ℕ) : 0 < cmp Q j := by unfold cmp; split <;> exact exp_pos _
theorem R_pos (Q j : ℕ) : 0 < R Q j := pow_pos (cmp_pos ..) _
theorem B_pos (Q : ℕ) {B₀ : ℝ} (hb : 0 < B₀) (j : ℕ) : 0 < B Q B₀ j := by
  induction j with
  | zero => exact hb
  | succ j ih => exact mul_pos ih (pow_pos (R_pos ..) _)
theorem rho_pos (Q j : ℕ) : 0 < rho Q j := exp_pos _
theorem theta_pos (Q j : ℕ) : 0 < theta Q j := exp_pos _
theorem beta_pos (Q : ℕ) : 0 < beta Q := by unfold beta; positivity
theorem L_ge_one (Q : ℕ) : 1 ≤ L Q := one_le_pow₀ (le_add_of_nonneg_right (by positivity))

theorem u_atTop : Tendsto u atTop atTop := iterLog_atTop
theorem log_u_atTop : Tendsto (fun Q => log (u Q)) atTop atTop :=
  Real.tendsto_log_atTop.comp u_atTop

end Chowla.Sample.Schedule
end
end

-- Chowla.Sample.Ranges
/-! # Deterministic slot ranges -/

noncomputable section
open Filter Real Finset
noncomputable section
namespace Chowla.Sample.Schedule

structure Ranges (Q : ℕ) : Prop where
  hQ : 2 ≤ Q
  hn : 2 ≤ n Q
  hk : 1 ≤ k Q
  hv : ∀ i, 1 ≤ v Q i
  base : (2*(Q:ℝ))^2 ≤ X Q 0
  large : (200:ℝ)^4 ≤ X Q 0
  wide : 4096*(n Q:ℝ)^4 ≤ X Q 0
  next : ∀ i, X Q i * ((X Q i)^4)^(Real.exp (34*v Q i)) ≤ X Q (i+1)
  cap : ∀ j < m Q, 256*(n Q:ℝ)^2*Real.log (X Q ((j+1)*k Q)) ≤ cmp Q j

theorem X_next {Q i : ℕ} (hv : 1 ≤ v Q i) :
    X Q i * ((X Q i)^4)^(exp (34*v Q i)) ≤ X Q (i+1) := by
  have he : 0 < X Q i := X_pos ..
  have h₁ : 1 ≤ exp (34 * v Q i) := Real.one_le_exp (by linarith)
  have h₂ : 5 ≤ exp (6 * v Q i) := by linarith only [hv, add_one_le_exp (6*v Q i)]
  rw [← Real.log_le_log_iff (by positivity) (X_pos ..),
    Real.log_mul he.ne' (by positivity), Real.log_rpow (by positivity),
    Real.log_pow, Nat.cast_ofNat, log_X, log_X, E_succ, Real.exp_add,
    show 40*v Q i = 34*v Q i + 6*v Q i by ring, Real.exp_add]
  have hs : 1 + 4 * exp (34*v Q i) ≤ exp (34*v Q i) * exp (6*v Q i) := by
    linarith only [h₁, mul_le_mul_of_nonneg_left h₂ (Real.exp_pos (34*v Q i)).le]
  linarith only [mul_le_mul_of_nonneg_left hs (Real.exp_pos (E Q i)).le]

end Chowla.Sample.Schedule
end
end

-- Chowla.Sample.Large
/-! # Two elementary asymptotic comparisons for all stages -/

noncomputable section
open Filter Real Finset
noncomputable section
namespace Chowla.Sample.Schedule

/-- A fixed collection of inequalities from which all later uniform estimates
will follow. The scales may be chosen without using a rate of convergence for
the initial predictor. -/
structure Large (Q : ℕ) : Prop where
  hQ : 20000 ≤ Q
  hu : 100 ≤ u Q
  hw : 100 ≤ log (u Q)
  small : 1000000 * log (u Q)^12 ≤ u Q
  tiny : 1000000 * u Q^20 ≤ exp (u Q/4)

theorem large : ∀ᶠ Q : ℕ in atTop, Large Q := by
  have he : Tendsto (fun Q => exp (u Q/4)) atTop atTop :=
    tendsto_exp_atTop.comp (u_atTop.atTop_div_const (by norm_num : (0:ℝ) < 4))
  filter_upwards [eventually_ge_atTop 20000, u_atTop.eventually_ge_atTop 100,
    log_u_atTop.eventually_ge_atTop 100,
    u_atTop.eventually ((Real.isLittleO_pow_log_id_atTop (n := 12)).bound
      (show (0:ℝ) < 1/1000000 by norm_num)),
    he.eventually ((Real.isLittleO_pow_log_id_atTop (n := 20)).bound
      (show (0:ℝ) < 1/(1000000*4^20) by norm_num))] with Q hQ hu hw hs ht
  have hp : 0 < u Q := by linarith only [hu]
  refine ⟨hQ,hu,hw,?_,?_⟩
  · rw [Real.norm_eq_abs, id, Real.norm_eq_abs, abs_of_pos hp] at hs
    linarith only [hs, le_abs_self (log (u Q)^12)]
  · rw [Real.norm_eq_abs, log_exp, id, Real.norm_eq_abs, abs_of_pos (exp_pos _)] at ht
    linarith only [ht, le_abs_self ((u Q/4)^20)]

namespace Large
variable {Q : ℕ} (a : Large Q)
include a

theorem uq : 0 < u Q := by linarith only [a.hu]
theorem wq : 0 < log (u Q) := by linarith only [a.hw]
theorem u1 : 1 ≤ u Q := by linarith only [a.hu]
theorem w1 : 1 ≤ log (u Q) := by linarith only [a.hw]
theorem q2 : 2 ≤ Q := by have := a.hQ; omega
theorem q1 : 1 < (Q:ℝ) := by exact_mod_cast a.q2
theorem logQ : 0 < log Q := Real.log_pos a.q1
theorem exp_u : exp (u Q) = log Q := exp_log a.logQ
theorem exp_w : exp (log (u Q)) = u Q := exp_log a.uq

theorem small_pow {i : ℕ} (hi : i ≤ 12) :
    1000000 * log (u Q)^i ≤ u Q :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ a.w1 hi) (by norm_num)).trans a.small

theorem small₁ : 1000000 * log (u Q) ≤ u Q := by
  simpa only [pow_one] using a.small_pow (show 1 ≤ 12 by decide)

theorem tiny_pow {i : ℕ} (hi : i ≤ 20) :
    1000000 * u Q^i ≤ exp (u Q/4) :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ a.u1 hi) (by norm_num)).trans a.tiny

theorem tiny_log {i : ℕ} (hi : i ≤ 20) : 1000000 * u Q^i ≤ log Q := by
  rw [← a.exp_u]
  exact (a.tiny_pow hi).trans (exp_le_exp.mpr (by linarith only [a.hu]))

omit a in theorem mlo (Q : ℕ) : 100*u Q ≤ m Q := Nat.le_ceil _
omit a in theorem hlo (Q : ℕ) : 100*log (u Q) ≤ h Q := Nat.le_ceil _
omit a in theorem klo (Q : ℕ) : 5*log (u Q) ≤ k Q := Nat.le_ceil _
theorem mhi : (m Q:ℝ) ≤ 101*u Q := by
  unfold m
  linarith only [Nat.ceil_lt_add_one (mul_nonneg (by norm_num : (0:ℝ) ≤ 100) a.uq.le),a.hu]
theorem hhi : (h Q:ℝ) ≤ 101*log (u Q) := by
  unfold h
  linarith only [Nat.ceil_lt_add_one (mul_nonneg (by norm_num : (0:ℝ) ≤ 100) a.wq.le),a.hw]
theorem khi : (k Q:ℝ) ≤ 6*log (u Q) := by
  unfold k
  linarith only [Nat.ceil_lt_add_one (mul_nonneg (by norm_num : (0:ℝ) ≤ 5) a.wq.le),a.hw]

theorem m_pos : 1 ≤ m Q := by
  have t : (1:ℝ) ≤ m Q := by linarith only [mlo Q,a.hu]
  exact_mod_cast t
theorem k_pos : 1 ≤ k Q := by
  have t : (1:ℝ) ≤ k Q := by linarith only [klo Q,a.hw]
  exact_mod_cast t
theorem hm : h Q ≤ m Q := by
  have t : (h Q:ℝ) ≤ m Q := by linarith only [a.hhi,a.small₁,a.hw,mlo Q]
  exact_mod_cast t
theorem nlo : u Q ≤ (n Q:ℝ) := by
  rw [n,Nat.cast_mul]
  have hk : (1:ℝ) ≤ k Q := by exact_mod_cast a.k_pos
  exact (show u Q ≤ (m Q:ℝ) by linarith only [mlo Q,a.hu]).trans
    (le_mul_of_one_le_right (by positivity) hk)
theorem nhi : (n Q:ℝ) ≤ u Q^2 := by
  rw [n,Nat.cast_mul]
  have hu := a.uq
  have t : 606*log (u Q) ≤ u Q := by linarith only [a.small₁,a.hw]
  apply (mul_le_mul a.mhi a.khi (by positivity) (by positivity)).trans
  linarith only [mul_le_mul_of_nonneg_left t hu.le]
theorem n2 : 2 ≤ n Q := by
  have t : (2:ℝ) ≤ n Q := by linarith only [a.nlo,a.hu]
  exact_mod_cast t
theorem n1 : 1 ≤ (n Q:ℝ) := a.u1.trans a.nlo
theorem nq : 0 < (n Q:ℝ) := a.uq.trans_le a.nlo
theorem n_le : 8*(n Q:ℝ) ≤ Q := by
  linarith only [a.tiny_log (show 2 ≤ 20 by decide),a.nhi,
    Real.log_le_sub_one_of_pos (show 0 < (Q:ℝ) by linarith only [a.q1]),a.nq]
theorem k_le : (k Q:ℝ) ≤ n Q := by
  linarith only [a.khi,a.small₁,a.hw,a.nlo]
theorem v_lo (i : ℕ) : 1 ≤ v Q i := by
  unfold v
  split
  · exact one_le_pow₀ a.w1
  · exact one_le_pow₀ a.n1
theorem v_hi (i : ℕ) : v Q i ≤ (n Q:ℝ)^6 := by
  unfold v
  split
  · have t : log (u Q)^10 ≤ u Q := by
      linarith only [a.small_pow (show 10 ≤ 12 by decide),a.hu]
    exact (t.trans a.nlo).trans (le_self_pow₀ a.n1 (by decide))
  · exact le_rfl

end Large
end Chowla.Sample.Schedule
end
end

-- Chowla.Sample.Envelope
/-! # Uniform slot bounds, early and late -/

noncomputable section
open Filter Real Finset
noncomputable section
namespace Chowla.Sample.Schedule
namespace Large
variable {Q : ℕ} (a : Large Q)
include a

theorem early_E {i : ℕ} (hi : i ≤ h Q * k Q) : E Q i ≤ 2 * u Q := by
  have hw := a.wq
  have hb : (i:ℝ) ≤ 101 * log (u Q) * (6 * log (u Q)) := by
    apply le_trans (b := (h Q:ℝ) * k Q) (by exact_mod_cast hi)
    exact mul_le_mul a.hhi a.khi (by positivity) (by positivity)
  have ht := sum_le_card_nsmul (range i) (fun t => 40 * v Q t) (40 * log (u Q)^10)
    (fun t ht => by rw [v, ite_eq_left (lt_of_lt_of_le (mem_range.mp ht) hi)])
  rw [card_range, nsmul_eq_mul] at ht
  have hs := ht.trans (mul_le_mul_of_nonneg_right hb (by positivity))
  unfold E
  linarith only [hs, a.small, a.hu]

theorem late_E {i : ℕ} (hi : i ≤ n Q) : E Q i ≤ 50 * (n Q:ℝ)^7 := by
  have ht := sum_le_card_nsmul (range i) (fun t => 40 * v Q t) (40 * (n Q:ℝ)^6)
    (fun t _ => mul_le_mul_of_nonneg_left (a.v_hi t) (by norm_num))
  rw [card_range, nsmul_eq_mul] at ht
  have hs := ht.trans (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hi) (by positivity))
  unfold E
  linarith only [hs, a.nlo, a.hu, le_self_pow₀ a.n1 (show (7:ℕ) ≠ 0 by decide)]

theorem log_n : log (n Q) ≤ 2*log (u Q) := by
  have ht := Real.log_le_log a.nq a.nhi
  rwa [Real.log_pow, Nat.cast_ofNat] at ht

theorem log_width : log (256 * (n Q:ℝ)^2) ≤ u Q := by
  have ht : log 256 ≤ 8 := by
    rw [show (256:ℝ) = 2^8 by norm_num, Real.log_pow, Nat.cast_ofNat]
    linarith only [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  have hn := a.nq
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Nat.cast_ofNat]
  linarith only [ht,a.log_n,a.small₁,a.hw]

theorem cap {j : ℕ} (hj : j < m Q) :
    256*(n Q:ℝ)^2*log (X Q ((j+1)*k Q)) ≤ cmp Q j := by
  rw [log_X]
  have hn := a.nq
  rw [← Real.log_le_log_iff (by positivity) (cmp_pos ..),
    Real.log_mul (by positivity) (exp_pos _).ne', log_exp, cmp]
  split
  · next h₁ =>
      rw [log_exp]
      linarith only [a.early_E (Nat.mul_le_mul_right (k Q) (Nat.succ_le_of_lt h₁)),
        a.log_width,a.hu]
  · rw [log_exp]
    have ht : (j+1)*k Q ≤ n Q := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hj)
    linarith only [a.late_E ht,a.log_width,a.nlo,a.hu,
      le_self_pow₀ a.n1 (show (7:ℕ) ≠ 0 by decide)]

theorem X_zero : (Q:ℝ)^4 ≤ X Q 0 := by
  have hq : 0 < (Q:ℝ) := by linarith only [a.q1]
  have h2 : 2 ≤ exp 1 := by linarith only [add_one_le_exp 1]
  have h4 : 4 ≤ exp 2 := by
    rw [show (2:ℝ)=1+1 by norm_num,Real.exp_add]
    linarith only [pow_le_pow_left₀ (by norm_num) h2 2]
  rw [← Real.log_le_log_iff (by positivity) (X_pos ..), Real.log_pow,
    Nat.cast_ofNat,log_X,E,sum_range_zero,add_zero,Real.exp_add,a.exp_u,mul_comm]
  exact mul_le_mul_of_nonneg_left h4 a.logQ.le

theorem ranges : Ranges Q where
  hQ := a.q2
  hn := a.n2
  hk := a.k_pos
  hv := a.v_lo
  base := by
    apply le_trans _ a.X_zero
    have h2 : (2:ℝ) ≤ Q := by exact_mod_cast a.q2
    rw [show (4:ℕ)=2*2 by decide,pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by rw [sq]; gcongr) _
  large := by
    have h2 : (200:ℝ) ≤ Q := by exact_mod_cast (show 200 ≤ Q by have := a.hQ; omega)
    exact (pow_le_pow_left₀ (by norm_num) h2 _).trans a.X_zero
  wide := by
    apply le_trans _ a.X_zero
    convert pow_le_pow_left₀ (by positivity) a.n_le 4 using 1
    ring
  next := fun i => X_next (a.v_lo i)
  cap := fun _ h => a.cap h

end Large
end Chowla.Sample.Schedule
end
end

-- Chowla.Sample.Loss
/-! # Rounding and single-slot losses -/

noncomputable section
open Filter Real Finset
noncomputable section
namespace Chowla.Sample.Schedule
namespace Large
variable {Q : ℕ} (a : Large Q)
include a

theorem L_m : L Q ^ m Q ≤ 3/2 := by
  have hn := a.nq
  have h₁ : 1/3 ≤ log (3/2) := by
    have ht := Real.log_le_sub_one_of_pos (show (0:ℝ) < (3/2:ℝ)⁻¹ by norm_num)
    rw [log_inv] at ht
    linarith only [ht]
  have h₂ : log (1+1/(n Q:ℝ)^2) ≤ 1/(n Q:ℝ)^2 := by
    linarith only [Real.log_le_sub_one_of_pos (show 0 < 1+1/(n Q:ℝ)^2 by positivity)]
  rw [L,← log_le_log_iff (by positivity) (by norm_num),log_pow,log_pow,Nat.cast_succ]
  apply le_trans _ h₁
  rw [← mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_left h₂ (by positivity))
  have hk : (1:ℝ) ≤ k Q := by exact_mod_cast a.k_pos
  have hmk : (m Q:ℝ) * (k Q:ℝ) = n Q := by rw [n,Nat.cast_mul]
  have h₃ : (m Q:ℝ) * ((k Q:ℝ)+1) ≤ 2 * (n Q:ℝ) := by
    linarith only [hmk,mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg (α := ℝ) (m Q))]
  apply le_trans (mul_le_mul_of_nonneg_right h₃ (by positivity))
  field_simp
  linarith only [a.nlo,a.hu]

theorem L_le : L Q ≤ 3/2 :=
  (le_self_pow₀ (L_ge_one Q) (show m Q ≠ 0 from Nat.ne_of_gt a.m_pos)).trans a.L_m

theorem late_pos : 0 < late Q := one_div_pos.mpr (mul_pos a.uq a.wq)
theorem late_early : late Q ≤ early Q := by
  have hw := a.wq
  have hwu : log (u Q) ≤ u Q := by linarith only [a.small₁,hw]
  exact one_div_le_one_div_of_le (by positivity : 0 < log (u Q)^2)
    (by rw [sq]; exact mul_le_mul_of_nonneg_right hwu hw.le)
theorem late_slack (j : ℕ) : late Q ≤ slack Q j := by
  unfold slack
  split
  · exact a.late_early
  · exact le_rfl
theorem slack_pos (j : ℕ) : 0 < slack Q j := a.late_pos.trans_le (a.late_slack j)
end Large
end Chowla.Sample.Schedule
end
end

-- Chowla.Sample.Seed
/-! # Initial data at the precision needed by the paired prime iteration

A diagonal choice lets the prediction error and the discarded mass go to
zero simultaneously. No rate of approximation by exterior queries is needed.
-/

noncomputable section
open Filter Real Finset Chowla.Divisors Chowla.Law
open scoped Topology
noncomputable section
namespace Chowla.Sample

/-- The initial dictionary at one scale, with precision ε for both the
prediction and the lost mass. -/
def Seed (u : Cut) (b : ℕ) (ε : ℝ) (Q : ℕ) : Prop :=
  ∃ (A : Finset ℕ) (U V : ℝ) (book : Finset (Fin (Q^2) → ℝ))
      (a : ℕ → ℕ → Fin (Q^2) → ℝ),
    SeedWeights A U V ε Q ∧
    (∀ X n, a X n ∈ book) ∧ (∀ v ∈ book, ∀ i, |v i| ≤ 1) ∧
    log (2*(book.card:ℝ)) ≤ (Q:ℝ)^2 * rho₀ Q / (V / mass A) ∧
    ∀ {f : Obs} {δ : ℝ} {B : ℕ}, Fit u B f δ → 2*Q*b ≤ B →
      risk u (Q*b) (Q^2) f (fun n => W A U V n) a ≤
        (16*δ+ε) * Q * (Q:ℝ)^2

theorem seed_of_supply (hs : Supply) (u : Cut) (b : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ Q : ℕ in atTop, Seed u b ε Q := by
  obtain ⟨c,hc,h⟩ := initial_of_supply hs u b hε
  filter_upwards [h ε hε, stage_cap_eventually, stage_budget_eventually hc] with Q hi hcap hr
  obtain ⟨A,U,V,book,a,hQ,hA,hm,hU,hV,h0,h1,hl,ha,hv,hc',he⟩ := hi
  have hb : V / mass A ≤ cap₀ Q :=
    (Real.log_le_iff_le_exp (div_pos hV hm)).mp (h1.trans hcap)
  refine ⟨A,U,V,book,a,seedWeights_of_initial hQ hA hm hU hV h0 hb hl,ha,hv,?_,he⟩
  apply hc'.trans
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr (sq_nonneg _)) (div_pos hV hm).le

theorem seeds_of_supply (hs : Supply) (u : Cut) (b : ℕ) :
    ∃ ε : ℕ → ℝ, (∀ Q, 0 < ε Q) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ Q : ℕ in atTop, Seed u b (ε Q) Q := by
  classical
  let tol := fun j : ℕ => 1 / ((j:ℝ)+1)
  let P := fun Q j : ℕ => Seed u b (tol j) Q
  let r := fun Q => Nat.findGreatest (P Q) Q
  have he (j : ℕ) : ∀ᶠ Q in atTop, P Q j := seed_of_supply hs u b (show 0 < tol j by
    unfold tol
    positivity)
  have hr : Tendsto r atTop atTop := by
    apply tendsto_atTop.mpr
    intro j
    filter_upwards [eventually_ge_atTop j, he j] with Q hj hh
    exact Nat.le_findGreatest (P := P Q) hj hh
  refine ⟨fun Q => tol (r Q), fun _ => by unfold tol; positivity,
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hr, ?_⟩
  filter_upwards [he 0] with Q hh
  exact Nat.findGreatest_spec (P := P Q) (Nat.zero_le _) hh

end Chowla.Sample
end
end

-- Chowla.Sample.Construction
/-! # Initial dictionary and seed for paired prime iteration

These conclusions combine the arithmetic construction of the divisor
families with the sparse sampling and the ordinary cutoff comparisons.
-/

noncomputable section
open Filter Chowla.Law
open scoped Topology
noncomputable section
namespace Chowla.Sample

theorem supply : Supply := Chowla.Divisors.families

/-- Initial dictionary with fixed tolerances. -/
theorem initial (u : Cut) (b : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ η : ℝ, 0 < η → ∀ᶠ Q : ℕ in atTop, Initial u b ε c η Q :=
  initial_of_supply supply u b hε

/-- The initial dictionary estimate on ordinary prefixes. Only the tolerance
for the high fit is charged in addition to ε. -/
theorem initial_vanishing (u : Cut) (b : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ η : ℕ → ℝ, (∀ Q, 0 < η Q) ∧ Tendsto η atTop (𝓝 0) ∧
      ∀ᶠ Q : ℕ in atTop, Initial u b ε c (η Q) Q :=
  vanishing_of_supply supply u b hε

/-- The initial dictionary with the two bounds used for iteration. -/
theorem seed (u : Cut) (b : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ Q : ℕ in atTop, Seed u b ε Q := seed_of_supply supply u b hε

/-- One error sequence, vanishing over all sufficiently large integer scales,
controls both the square error and the mass lost by truncation. -/
theorem seeds (u : Cut) (b : ℕ) :
    ∃ ε : ℕ → ℝ, (∀ Q, 0 < ε Q) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ Q : ℕ in atTop, Seed u b (ε Q) Q :=
  seeds_of_supply supply u b

end Chowla.Sample
end
end

-- Chowla.Rows.Moment
/-! # Compensated single-site exponential moments -/

noncomputable section
noncomputable section
open Finset Real Chowla.Entropy Chowla.Entropy.Haar
open scoped BigOperators
namespace Chowla.Rows

/-- Parameters for simultaneous row comparisons, before choosing the dictionary. -/
structure Rate (B R δ D t : ℝ) : Prop where
  small : 0 < δ
  unit : δ ≤ 1
  cutoff : 1 ≤ D
  tail : R ≤ D * δ
  pos : 0 < t
  slope : 160 * t * B * D ≤ δ

/-- The untruncated one-site estimates. A missing prime in the top row
may decrease the mean by at most δ. -/
structure Marginal (M : ℕ) [NeZero M] (Z : ℕ → ℝ) (R δ : ℝ) : Prop where
  nonneg : ∀ n, 0 ≤ Z n
  lower : 1 - δ ≤ Haar.mean M Z
  upper : Haar.mean M Z ≤ 1
  second : Haar.mean M (fun n => Z n ^ 2) ≤ R

def clip (D : ℝ) (Z : ℕ → ℝ) (n : ℕ) := min (Z n) D

def payoff (δ t w f z : ℝ) := t*w*(f*(z-1) - 16*δ)

variable {M : ℕ} [NeZero M] {Z : ℕ → ℝ} {B R δ D t w f : ℝ}

theorem Marginal.clip_tail (hZ : Marginal M Z R δ) (hr : Rate B R δ D t) :
    Haar.mean M (fun n => Z n - clip D Z n) ≤ δ := by
  have hD : 0 < D := by linarith [hr.cutoff]
  rw [← mul_le_mul_iff_right₀ hD, ← mean_const_mul]
  refine (mean_mono M (g := fun n => Z n ^ 2) ?_).trans (hZ.second.trans hr.tail)
  intro n
  unfold clip
  rcases le_total (Z n) D with h | h
  · rw [min_eq_left h, sub_self, mul_zero]
    exact sq_nonneg _
  rw [min_eq_right h]
  nlinarith [sq_nonneg (Z n - D)]

theorem Marginal.clip_mean (hZ : Marginal M Z R δ) (hr : Rate B R δ D t) :
    |Haar.mean M (clip D Z) - 1| ≤ 2 * δ := by
  have ha := hZ.clip_tail hr
  rw [mean_sub] at ha
  have hb : Haar.mean M (clip D Z) ≤ Haar.mean M Z :=
    mean_mono M fun _ => min_le_left _ _
  rw [abs_le]
  constructor <;> linarith [hZ.lower, hZ.upper, hr.small]

private theorem payoff_abs (hδ : 0 < δ) (ht : 0 < t) (hw : 0 ≤ w)
    (hf : |f| ≤ 4) (z : ℝ) :
    |payoff δ t w f z| ≤ t*w*(4*|z-1| + 16*δ) := by
  unfold payoff
  rw [abs_mul, abs_of_nonneg (show 0 ≤ t*w by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (show 0 ≤ 16*δ by positivity)]
  exact add_le_add (mul_le_mul_of_nonneg_right hf (abs_nonneg _)) le_rfl

omit [NeZero M] in
theorem payoff_small (hr : Rate B R δ D t) (hw : 0 ≤ w) (hb : w ≤ B)
    (hf : |f| ≤ 4) {z : ℝ} (hz : 0 ≤ z) (hd : z ≤ D) :
    |payoff δ t w f z| ≤ δ / 8 := by
  have ht := hr.pos
  have hD := hr.cutoff
  have hx : |z-1| ≤ D := by rw [abs_le]; constructor <;> linarith
  apply le_trans (payoff_abs hr.small ht hw hf z)
  calc
    _ ≤ t*B*(20*D) := mul_le_mul (mul_le_mul_of_nonneg_left hb ht.le)
      (by linarith [hr.unit]) (by have := hr.small; positivity) (by have := hw.trans hb; positivity)
    _ ≤ _ := by linarith only [hr.slope]

private theorem exp_bounds {x : ℝ} (hx : |x| ≤ 1/8) :
    1/2 ≤ exp x ∧ exp x ≤ 2 := by
  have hm := (abs_le.mp (abs_exp_sub_one_sub_id_le (hx.trans (by norm_num)))).2
  have hv := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs] at hv
  constructor <;> linarith [(abs_le.mp hx).1, (abs_le.mp hx).2, add_one_le_exp x]

theorem Marginal.exp_bounds (hZ : Marginal M Z R δ) (hr : Rate B R δ D t)
    (hw : 0 ≤ w) (hb : w ≤ B) (hf : |f| ≤ 4) (n : ℕ) :
    1/2 ≤ exp (payoff δ t w f (clip D Z n)) ∧ exp (payoff δ t w f (clip D Z n)) ≤ 2 :=
  Rows.exp_bounds <| (payoff_small hr hw hb hf
    (le_min (hZ.nonneg n) (zero_le_one.trans hr.cutoff)) (min_le_right _ _)).trans
      (by linarith [hr.unit])

/-- The compensation is proportional to the actual old weight at a site,
so taking out a deterministic upper bound for the entire row is unnecessary. -/
theorem Marginal.exp_mean (hZ : Marginal M Z R δ) (hr : Rate B R δ D t)
    (hw : 0 ≤ w) (hb : w ≤ B) (hf : |f| ≤ 4) :
    Haar.mean M (fun n => exp (payoff δ t w f (clip D Z n))) ≤ 1 := by
  let F (n) := payoff δ t w f (clip D Z n)
  have hδ := hr.small
  have ht := hr.pos
  have hu (n) : exp (F n) ≤ F n + 1 + (δ/8) * |F n| := by
    have hs : |F n| ≤ δ/8 := payoff_small hr hw hb hf
      (le_min (hZ.nonneg n) (zero_le_one.trans hr.cutoff)) (min_le_right _ _)
    have hx := (abs_le.mp (abs_exp_sub_one_sub_id_le (hs.trans (by linarith [hr.unit])))).2
    have hg := mul_le_mul_of_nonneg_right hs (abs_nonneg (F n))
    rw [← sq, sq_abs] at hg
    linarith only [hx, hg]
  have hmean : Haar.mean M F ≤ t*w*(-8*δ) := by
    unfold F payoff
    rw [mean_const_mul, mean_sub, mean_const_mul, mean_sub, mean_const, mean_const]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have he := mul_le_mul hf (hZ.clip_mean hr) (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at he
    linarith only [(le_abs_self _).trans he]
  have hma : Haar.mean M (fun n => |F n|) ≤ t*w*24 := by
    have hg : Haar.mean M (fun n => |clip D Z n - 1|) ≤ 2 := by
      have he (n) : |clip D Z n - 1| ≤ Z n + 1 := by
        have hlo : 0 ≤ clip D Z n := le_min (hZ.nonneg _) (zero_le_one.trans hr.cutoff)
        have hhi : clip D Z n ≤ Z n := min_le_left _ _
        rw [abs_le]; constructor <;> linarith [hZ.nonneg n]
      refine (mean_mono M he).trans ?_
      rw [mean_add, mean_const]
      linarith [hZ.upper]
    refine (mean_mono M (fun n => payoff_abs hδ ht hw hf (clip D Z n))).trans ?_
    rw [mean_const_mul, mean_add, mean_const_mul, mean_const]
    exact mul_le_mul_of_nonneg_left (by linarith [hr.unit]) (by positivity)
  refine (mean_mono M hu).trans ?_
  rw [mean_add, mean_add, mean_const, mean_const_mul]
  linarith only [hmean, mul_le_mul_of_nonneg_left hma hδ.le,
    show 0 ≤ δ * t * w by positivity]

end Chowla.Rows
end
end

-- Chowla.Rows.Separate
/-! # Separating public row data from auxiliary flags -/

noncomputable section
noncomputable section
open Finset Real Chowla.Entropy Chowla.Entropy.Haar
open scoped BigOperators
namespace Chowla.Rows

/-- The old weight may have arbitrary dependence within its residue modulus. -/
structure Geometry (M N H e m : ℕ) [NeZero M] (W : ℕ → ℝ) (B : ℝ) : Prop where
  positive : 0 < N
  divisor : 0 < e
  length : 0 < H
  short : N ≤ e*H
  long : e*H ≤ 3*N
  base : m ∣ M
  step : e ∣ M
  coprime : e.Coprime m
  depends : Depends m W
  nonneg : ∀ x, 0 ≤ W x
  bound : ∀ x, W x ≤ B
  average : Haar.mean M W ≤ 1

/-- The auxiliary measure need only involve primes strictly above H and at least 8. -/
structure Auxiliary (M H e m : ℕ) [NeZero M] (Z : ℕ → ℝ) (R δ : ℝ) : Prop
    extends Marginal M Z R δ where
  support : ∃ S : Finset ℕ, Flags S Z ∧
    (∀ p ∈ S, p.Prime) ∧ (∀ p ∈ S, H < p) ∧ (∀ p ∈ S, 8 ≤ p) ∧
    (∀ p ∈ S, e.Coprime p) ∧ (∀ p ∈ S, m.Coprime p) ∧ (∀ p ∈ S, p ∣ M)

variable {M N H e m : ℕ} [NeZero M] {W Z : ℕ → ℝ} {B R δ D t : ℝ}

omit [NeZero M] in
theorem modulus_dvd {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime)
    (hd : ∀ p ∈ S, p ∣ M) : Erase.modulus S ∣ M := by
  unfold Erase.modulus
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hps ih =>
    rw [prod_insert hps]
    have hc : p.Coprime (∏ q ∈ S, q) := Nat.Coprime.prod_right fun q hq =>
      (Nat.coprime_primes (hp p (mem_insert_self _ _)) (hp q (mem_insert_of_mem hq))).mpr
        (by rintro rfl; contradiction)
    exact hc.mul_dvd_of_dvd_of_dvd (hd p (mem_insert_self _ _))
      (ih (fun _ h => hp _ (mem_insert_of_mem h)) (fun _ h => hd _ (mem_insert_of_mem h)))

theorem Auxiliary.depends (hz : Auxiliary M H e m Z R δ) : Depends M Z := by
  obtain ⟨_, hf, _, _, _, _, _, hd⟩ := hz.support
  exact hf.depends hd

theorem Geometry.period (g : Geometry M N H e m W B) : e*m ∣ M :=
  g.coprime.mul_dvd_of_dvd_of_dvd g.step g.base

theorem Geometry.marked (g : Geometry M N H e m W B) :
    Depends (e*m) (fun n => Erase.mark e n * W n) :=
  ((Depends.mark e).of_dvd (dvd_mul_right _ _)).mul (g.depends.of_dvd (dvd_mul_left _ _))

theorem Geometry.mass (g : Geometry M N H e m W B) :
    Haar.mean M (fun n => Erase.mark e n * W n) ≤ 1 := by
  rw [mean_mul M g.step g.base g.coprime (Depends.mark e) g.depends, mean_mark M g.step, one_mul]
  exact g.average

theorem Geometry.tail (g : Geometry M N H e m W B) (hz : Auxiliary M H e m Z R δ)
    (hr : Rate B R δ D t) :
    Haar.mean M (fun n => Erase.mark e n * W n * (Z n - clip D Z n)) ≤ δ := by
  obtain ⟨S, hf, hp, _, _, he, hm, hd⟩ := hz.support
  have hc : (e*m).Coprime (Erase.modulus S) := Nat.Coprime.prod_right fun p h =>
    (he p h).mul_left (hm p h)
  have hh : Depends (Erase.modulus S) (fun n => Z n - clip D Z n) :=
    hf.modulus.map (fun z => z - min z D)
  rw [mean_mul M g.period (modulus_dvd hp hd) hc g.marked hh]
  have hr' := hz.toMarginal.clip_tail hr
  exact (mul_le_mul g.mass hr' (mean_nonneg M (fun _ => sub_nonneg.mpr (min_le_left _ _)))
    zero_le_one).trans_eq (one_mul δ)

private theorem active_sum (L : ℕ) (hL : 0 < L) (F : ℕ → ℕ → ℝ)
    (hx : ∀ z, Depends L (fun x => F x z)) (n : ℕ) :
    F n n = ∑ c ∈ range L, (if n % L = c then 1 else 0) * F c n := by
  rw [sum_eq_single_of_mem (n % L) (mem_range.mpr (Nat.mod_lt _ hL))]
  · simp only [ite_true, one_mul]
    exact hx n _ _ (by simp [Nat.ModEq])
  intro c _ hc
  simp [Ne.symm hc]

/-- Complete-residue conditioning. -/
theorem separate_mean {L Q : ℕ} (hL : L ∣ M) (hQ : Q ∣ M) (hc : L.Coprime Q)
    (F : ℕ → ℕ → ℝ) (hx : ∀ z, Depends L (fun x => F x z))
    (hz : ∀ x, Depends Q (F x)) {C : ℝ} (h : ∀ x, Haar.mean M (F x) ≤ C) :
    Haar.mean M (fun n => F n n) ≤ C := by
  have hl := Nat.pos_of_dvd_of_pos hL (NeZero.pos _)
  let I (c n : ℕ) := if n % L = c then (1:ℝ) else 0
  have hi (c) : Depends L (I c) := by
    intro x y he
    simp only [I, show x % L = y % L from he]
  have hsum (n) : ∑ c ∈ range L, I c n = 1 := by
    simp [I, Nat.mod_lt n hl]
  have hs : ∑ c ∈ range L, Haar.mean M (I c) = 1 := by
    rw [← mean_sum M _ I]
    simp only [hsum, mean_const]
  let G (c n : ℕ) := I c n * F c n
  have he (n) : F n n = ∑ c ∈ range L, G c n := active_sum L hl F hx n
  simp only [he]
  rw [mean_sum M _ G]
  calc
    _ = ∑ c ∈ range L, Haar.mean M (I c) * Haar.mean M (F c) :=
      sum_congr rfl fun c _ => mean_mul M hL hQ hc (hi c) (hz c)
    _ ≤ ∑ c ∈ range L, Haar.mean M (I c) * C := by
      refine sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (h c) (mean_nonneg M ?_)
      intro n; unfold I; split <;> simp
    _ = _ := by rw [← sum_mul, hs, one_mul]

/-- Sum of the compensated payoffs on the actual hits. -/
def score (e : ℕ) (W Z : ℕ → ℝ) (δ D t : ℝ) (f : Fin N → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ sites N e n, payoff δ t (W (n+i.val)) (f i) (clip D Z (n+i.val))

theorem Geometry.score_period (g : Geometry M N H e m W B)
    (hz : Auxiliary M H e m Z R δ) (D t : ℝ) (f : Fin N → ℝ) :
    Depends M (score e W Z δ D t f) := by
  intro x y h
  unfold score
  refine sum_congr (sites_congr (h.of_dvd g.step)) fun i _ => ?_
  unfold clip
  rw [g.depends _ _ ((h.of_dvd g.base).add_right i.val), hz.depends _ _ (h.add_right i.val)]

theorem Geometry.score_moment (g : Geometry M N H e m W B)
    (hz : Auxiliary M H e m Z R δ) (hr : Rate B R δ D t)
    (f : Fin N → ℝ) (hf : ∀ i, |f i| ≤ 4) :
    Haar.mean M (fun n => exp (score e W Z δ D t f n)) ≤ exp 18 := by
  obtain ⟨S, hflags, hp, hH, h8, he, hm, hd⟩ := hz.support
  have hc : (e*m).Coprime (Erase.modulus S) := Nat.Coprime.prod_right fun p h =>
    (he p h).mul_left (hm p h)
  let G (x) (i : Fin N) (z) := exp (payoff δ t (W (x+i.val)) (f i) (clip D Z z))
  have hg (x i) : Flags S (G x i) :=
    hflags.map (fun z => exp (payoff δ t (W (x+i.val)) (f i) (min z D)))
  let F (x z : ℕ) := ∏ i ∈ sites N e x, G x i (z+i.val)
  have hf' (n) : exp (score e W Z δ D t f n) = F n n := by unfold score F G; rw [exp_sum]
  simp only [hf']
  apply separate_mean g.period (modulus_dvd hp hd) hc F
  · intro z x y h
    unfold F
    refine prod_congr (sites_congr (h.of_dvd (dvd_mul_right e m))) fun i _ => ?_
    unfold G
    rw [g.depends _ _ ((h.of_dvd (dvd_mul_left m e)).add_right i.val)]
  · exact fun x a b h => prod_congr rfl fun i _ =>
      (hg x i).modulus _ _ (h.add_right i.val)
  intro x
  have hprod := product_moment M (sites N e x) Fin.val S hp h8 hd
    (fun p h => distinct_sites g.short (hH p h).le (he p h) x) (G x)
    (fun i _ => hg x i) (fun i _ =>
      hz.toMarginal.exp_bounds hr (g.nonneg _) (g.bound _) (hf i))
  refine hprod.trans ?_
  have hcost := exp_le_exp.mpr (cost_sites g.length g.divisor g.short hH x)
  have hle : (∏ i ∈ sites N e x, Haar.mean M (G x i)) ≤ 1 :=
    prod_le_one₀ (fun i _ => mean_nonneg M fun _ => (exp_pos _).le)
      (fun i _ => hz.toMarginal.exp_mean hr (g.nonneg _) (g.bound _) (hf i))
  exact (mul_le_of_le_one_right (exp_pos _).le hle).trans hcost

end Chowla.Rows
end
end

-- Chowla.Rows.Envelope
/-! # Simultaneous discrepancy for a finite family of row tests -/

noncomputable section
noncomputable section
open Finset Real Chowla.Entropy Chowla.Entropy.Haar
open scoped BigOperators
namespace Chowla.Rows

variable {M N H e m : ℕ} [NeZero M] {W Z : ℕ → ℝ} {B R δ D t : ℝ}
variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Deterministic majorant for all adaptive choices of a finite index. -/
theorem exp_envelope (F : ι → ℕ → ℝ)
    (hf : ∀ a, Depends M (F a))
    (hm : ∀ a, Haar.mean M (fun n => exp (F a n)) ≤ exp 18) :
    ∃ G, Depends M G ∧ Haar.mean M G ≤ log (Fintype.card ι) + 18 ∧
      ∀ a n, F a n ≤ G n := by
  let C := log (Fintype.card ι) + 18
  let S (n) := ∑ a, exp (F a n)
  have hs : Depends M S :=
    fun x y h => sum_congr rfl fun a _ => congrArg exp (hf a x y h)
  refine ⟨fun n => S n / exp C + (C - 1), hs.map (fun x => x / exp C + (C-1)), ?_, ?_⟩
  · have hc : Haar.mean M S ≤ exp C := by
      unfold S C
      rw [mean_sum M _ (fun a n => exp (F a n)), exp_add, exp_log (by positivity)]
      exact (sum_le_sum (fun a (_ : a ∈ univ) => hm a)).trans_eq
        (by rw [sum_const, card_univ, nsmul_eq_mul])
    simp only [div_eq_mul_inv]
    rw [mean_add, mean_mul_const, mean_const, ← div_eq_mul_inv]
    have he := (div_le_one (exp_pos C)).mpr hc
    change _ ≤ C
    linarith only [he]
  intro a n
  have hs' : exp (F a n) ≤ S n := single_le_sum
    (f := fun b => exp (F b n)) (fun _ _ => (exp_pos _).le) (mem_univ _)
  have he := add_one_le_exp (F a n - C)
  rw [exp_sub] at he
  linarith only [he, div_le_div_of_nonneg_right hs' (exp_pos C).le]

omit [Nonempty ι] [Fintype ι] in
theorem mean_slide (N : ℕ) (hn : 0 < N) {f : ℕ → ℝ} (hf : Depends M f) :
    Haar.mean M (fun n => 𝔼 i : Fin N, f (n+i.val)) = Haar.mean M f := by
  have : Nonempty (Fin N) := ⟨⟨0,hn⟩⟩
  rw [show Haar.mean M (fun n => 𝔼 i : Fin N, f (n+i.val)) =
      𝔼 i : Fin N, Haar.mean M (fun n => f (n+i.val)) from
      expect_comm univ univ (fun z : ZMod M => fun i : Fin N => f (z.val+i.val))]
  simp only [mean_shift M hf, Fintype.expect_const]

private theorem payoff_compare {w : ℝ} (ht : 0 < t) (hw : 0 ≤ w)
    {f : ℝ} (hf : |f| ≤ 4) (z : ℝ) :
    w * (z-1) * f ≤ (1/t)*payoff δ t w f (min z D) +
      16 * δ * w + 4 * (w * (z - min z D)) := by
  have hh := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hf)
    (mul_nonneg hw (sub_nonneg.mpr (min_le_left z D)))
  unfold payoff
  rw [← mul_assoc, ← mul_assoc, one_div, inv_mul_cancel₀ ht.ne', one_mul]
  linarith only [hh]

def rowSum (e : ℕ) (W : ℕ → ℝ) (n : ℕ) (f : Fin N → ℝ) : ℝ :=
  𝔼 i : Fin N, Erase.mark e (n+i.val) * W (n+i.val) * f i

private theorem pointwise (g : Geometry M N H e m W B) (hr : Rate B R δ D t)
    (Z : ℕ → ℝ) (n : ℕ) (f : Fin N → ℝ) (hf : ∀ i, |f i| ≤ 4) :
    rowSum e W n (fun i => (Z (n+i.val)-1)*f i) ≤
      ((e:ℝ)/N * (1/t)) * score e W Z δ D t f n +
      16*δ * (𝔼 i : Fin N, Erase.mark e (n+i.val) * W (n+i.val)) +
      4 * (𝔼 i : Fin N, Erase.mark e (n+i.val) * W (n+i.val) *
        (Z (n+i.val) - clip D Z (n+i.val))) := by
  let F (i : Fin N) := payoff δ t (W (n+i.val)) (f i) (clip D Z (n+i.val))
  have he : (𝔼 i : Fin N, Erase.mark e (n+i.val) * F i) =
      ((e:ℝ)/N) * score e W Z δ D t f n := expect_mark e n F
  rw [show ((e:ℝ)/N * (1/t)) * score e W Z δ D t f n =
      (1/t) * (((e:ℝ)/N) * score e W Z δ D t f n) by ring, ← he,
      mul_expect, mul_expect, mul_expect, ← expect_add_distrib, ← expect_add_distrib]
  unfold rowSum
  refine expect_le_expect fun i _ => ?_
  have hh := mul_le_mul_of_nonneg_left
    (payoff_compare (D := D) (δ := δ) hr.pos (g.nonneg (n+i.val)) (hf i) (Z (n+i.val)))
    (Erase.mark_nonneg e (n+i.val))
  dsimp only
  unfold F clip
  linarith only [hh]

theorem Geometry.envelope (g : Geometry M N H e m W B)
    (hz : Auxiliary M H e m Z R δ) (hr : Rate B R δ D t)
    (hc : log (Fintype.card ι) + 18 ≤ t*H*δ)
    (f : ι → Fin N → ℝ) (hf : ∀ a i, |f a i| ≤ 4) :
    ∃ G : ℕ → ℝ, Depends M G ∧ Haar.mean M G ≤ 23*δ ∧
      ∀ a n, rowSum e W n (fun i => (Z (n+i.val)-1)*f a i) ≤ G n := by
  obtain ⟨A, ha, hma, hle⟩ := exp_envelope (fun a => score e W Z δ D t (f a))
    (fun a => g.score_period hz D t (f a)) (fun a => g.score_moment hz hr (f a) (hf a))
  let U (n : ℕ) := Erase.mark e n * W n
  let V (n : ℕ) := U n * (Z n - clip D Z n)
  let slide (F : ℕ → ℝ) (n : ℕ) := 𝔼 i : Fin N, F (n+i.val)
  have hs {F} (h : Depends M F) : Depends M (slide F) :=
    fun x y he => expect_congr rfl fun i _ => h _ _ (he.add_right i.val)
  have hu : Depends M U := g.marked.of_dvd g.period
  have hv : Depends M V := hu.mul (hz.depends.map fun z => z - min z D)
  let c := (e:ℝ)/N * (1/t)
  have ht := hr.pos
  have hδ := hr.small
  have cp : 0 ≤ c := by unfold c; positivity
  refine ⟨fun n => c * A n + 16*δ * slide U n + 4 * slide V n, ?_, ?_, ?_⟩
  · intro x y he
    dsimp only
    rw [ha _ _ he, hs hu _ _ he, hs hv _ _ he]
  · have hc' : c * Haar.mean M A ≤ 3*δ := by
      refine (mul_le_mul_of_nonneg_left (hma.trans hc) cp).trans ?_
      have hn := g.positive
      have hl : (e:ℝ) * H ≤ 3 * N := by exact_mod_cast g.long
      unfold c
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right hl hδ.le]
    unfold slide
    rw [mean_add, mean_add, mean_const_mul, mean_const_mul, mean_const_mul,
      mean_slide N g.positive hu, mean_slide N g.positive hv]
    have hu' : Haar.mean M U ≤ 1 := g.mass
    have hv' : Haar.mean M V ≤ δ := g.tail hz hr
    linarith only [hc', mul_le_mul_of_nonneg_left hu' hδ.le, hv']
  intro a n
  exact (pointwise g hr Z n (f a) (hf a)).trans <| add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left (hle a n) cp) le_rfl) le_rfl

end Chowla.Rows
end
end

-- Chowla.Rows.Error
/-! # Weighted block errors and dictionary changes of measure -/

noncomputable section
noncomputable section
open Finset Real Chowla.Entropy Chowla.Entropy.Haar Chowla.Law
open scoped BigOperators
namespace Chowla.Rows

abbrev Block (N : ℕ) := ℕ → ℕ → Fin N → ℝ

variable {N M H e m : ℕ} {u : Cut} {k : ℕ} {W Z : ℕ → ℝ} {B R δ D t : ℝ}
variable {a b c : Block N}

def One (a : Block N) : Prop := ∀ X n i, |a X n i| ≤ 1

def distance (W : ℕ → ℝ) (n : ℕ) (a b : Fin N → ℝ) : ℝ :=
  𝔼 i : Fin N, W (n+i.val) * (a i - b i)^2

def err (u : Cut) (k : ℕ) (W : ℕ → ℝ) (a b : Block N) : ℝ :=
  I u k (fun X n => distance W n (a X n) (b X n))

def rowWeight (e : ℕ) (W : ℕ → ℝ) (n : ℕ) : ℝ := Erase.mark e n * W n

def tilt (e : ℕ) (W Z : ℕ → ℝ) (n : ℕ) : ℝ := rowWeight e W n * Z n

def view (N : ℕ) (Y : Obs) : Block N := fun X n i => Y X (n+i.val)

def select {ι : Type*} (A : ι → Fin N → ℝ) (a : ℕ → ℕ → ι) : Block N :=
  fun X n => A (a X n)

theorem one_view {Y : Obs} (h : UnitBound Y) (N : ℕ) : One (view N Y) :=
  fun _ _ _ => h _ _

theorem one_select {ι : Type*} {A : ι → Fin N → ℝ} (h : ∀ a i, |A a i| ≤ 1)
    (a : ℕ → ℕ → ι) : One (select A a) := fun _ _ _ => h _ _

theorem One.bdd (ha : One a) (i : Fin N) : Bdd fun X n => a X n i :=
  ⟨1, fun X n => ha X n _⟩

theorem bdd_distance (hw : Bdd fun _ n => W n) (ha : One a) (hb : One b) :
    Bdd fun X n => distance W n (a X n) (b X n) :=
  bdd_expect univ (fun i : Fin N => fun X n => W (n+i.val) * (a X n i - b X n i)^2)
    fun i _ => (hw.comp (· + i.val)).mul ((ha.bdd i).sub (hb.bdd i)).sq

theorem err_expect (u : Cut) (k : ℕ) (hw : Bdd fun _ n => W n) (ha : One a) (hb : One b) :
    err u k W a b =
      𝔼 i : Fin N, I u k (fun X n => W (n+i.val) * (a X n i - b X n i)^2) :=
  I_expect u k univ (fun i : Fin N => fun X n => W (n+i.val) * (a X n i - b X n i)^2)
    fun i _ => (hw.comp (· + i.val)).mul ((ha.bdd i).sub (hb.bdd i)).sq

theorem distance_nonneg (hw : ∀ n, 0 ≤ W n) (n : ℕ) (a b : Fin N → ℝ) :
    0 ≤ distance W n a b :=
  expect_nonneg fun _ _ => mul_nonneg (hw _) (sq_nonneg _)

theorem distance_comm (W : ℕ → ℝ) (n : ℕ) (a b : Fin N → ℝ) :
    distance W n a b = distance W n b a :=
  expect_congr rfl fun _ _ => congrArg (_ * ·) (sub_sq_comm _ _)

theorem distance_triangle (hw : ∀ n, 0 ≤ W n) (n : ℕ) (a b c : Fin N → ℝ) :
    distance W n a b ≤ 2 * distance W n a c + 2 * distance W n c b := by
  unfold distance
  rw [mul_expect, mul_expect, ← expect_add_distrib]
  refine expect_le_expect fun i _ => ?_
  have he : (a i-b i)^2 ≤ 2*(a i-c i)^2 + 2*(c i-b i)^2 := by
    nlinarith [sq_nonneg (a i+b i-2*c i)]
  linarith only [mul_le_mul_of_nonneg_left he (hw (n+i.val))]

theorem err_nonneg (u : Cut) (k : ℕ) (hw : Bdd fun _ n => W n)
    (h0 : ∀ n, 0 ≤ W n) (ha : One a) (hb : One b) : 0 ≤ err u k W a b :=
  I_nonneg u k (bdd_distance hw ha hb) fun _ _ => distance_nonneg h0 _ _ _

theorem err_comm (u : Cut) (k : ℕ) (W : ℕ → ℝ) (a b : Block N) :
    err u k W a b = err u k W b a :=
  I_congr u k fun _ _ _ _ => distance_comm _ _ _ _

theorem err_triangle (u : Cut) (k : ℕ) (hw : Bdd fun _ n => W n)
    (h0 : ∀ n, 0 ≤ W n) (ha : One a) (hb : One b) (hc : One c) :
    err u k W a b ≤ 2 * err u k W a c + 2 * err u k W c b := by
  have hx := (bdd_const 2).mul (bdd_distance hw ha hc)
  have hy := (bdd_const 2).mul (bdd_distance hw hc hb)
  refine (I_mono u k (bdd_distance hw ha hb) (hx.add hy)
    (fun _ _ => distance_triangle h0 _ _ _ _)).trans_eq ?_
  rw [I_add u k hx hy, I_const_mul u k _ (bdd_distance hw ha hc),
    I_const_mul u k _ (bdd_distance hw hc hb)]
  rfl

theorem err_add (u : Cut) (k : ℕ) (hw : Bdd fun _ n => W n)
    (hz : Bdd fun _ n => Z n) (ha : One a) (hb : One b) :
    err u k (fun n => W n + Z n) a b = err u k W a b + err u k Z a b := by
  unfold err distance
  simp only [add_mul, expect_add_distrib]
  exact I_add u k (bdd_distance hw ha hb) (bdd_distance hz ha hb)

theorem err_mono (u : Cut) (k : ℕ) (hw : Bdd fun _ n => W n)
    (hz : Bdd fun _ n => Z n) (ha : One a) (hb : One b) (hle : ∀ n, W n ≤ Z n) :
    err u k W a b ≤ err u k Z a b :=
  I_mono u k (bdd_distance hw ha hb) (bdd_distance hz ha hb)
    fun _ _ => expect_le_expect fun _ _ =>
      mul_le_mul_of_nonneg_right (hle _) (sq_nonneg _)

theorem sq_test {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |(x-y)^2| ≤ 4 := by
  rw [abs_pow]
  have he : |x-y| ≤ 2 := (abs_sub _ _).trans (by linarith)
  exact (pow_le_pow_left₀ (abs_nonneg _) he 2).trans (by norm_num : (2:ℝ)^2 ≤ 4)

variable [NeZero M]

theorem Geometry.mark_bdd (g : Geometry M N H e m W B) :
    Bdd fun _ n => rowWeight e W n := (g.marked.of_dvd g.period).bdd

theorem Geometry.mark_nonneg (g : Geometry M N H e m W B) (n) :
    0 ≤ rowWeight e W n := mul_nonneg (Erase.mark_nonneg _ _) (g.nonneg _)

theorem Geometry.tilt_bdd (g : Geometry M N H e m W B) (hz : Auxiliary M H e m Z R δ) :
    Bdd fun _ n => tilt e W Z n := g.mark_bdd.mul hz.depends.bdd

theorem Geometry.tilt_nonneg (g : Geometry M N H e m W B) (hz : Auxiliary M H e m Z R δ) (n) :
    0 ≤ tilt e W Z n := mul_nonneg (g.mark_nonneg _) (hz.nonneg _)

theorem Geometry.change (u : Cut) (k : ℕ) (g : Geometry M N H e m W B)
    (hz : Auxiliary M H e m Z R δ) (hr : Rate B R δ D t)
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (hc : log (Fintype.card (ι × ι)) + 18 ≤ t*H*δ)
    {A : ι → Fin N → ℝ} (h : ∀ a i, |A a i| ≤ 1)
    (a b : ℕ → ℕ → ι) :
    |err u k (tilt e W Z) (select A a) (select A b) -
      err u k (rowWeight e W) (select A a) (select A b)| ≤ k * (23*δ) := by
  let f (p : ι × ι) (i : Fin N) := (A p.1 i - A p.2 i)^2
  have hf (p i) : |f p i| ≤ 4 := sq_test (h _ _) (h _ _)
  have h1 := bdd_distance (g.tilt_bdd hz) (one_select h a) (one_select h b)
  have h0 := bdd_distance g.mark_bdd (one_select h a) (one_select h b)
  let D₁ (X n) := distance (tilt e W Z) n (select A a X n) (select A b X n)
  let D₀ (X n) := distance (rowWeight e W) n (select A a X n) (select A b X n)
  change |I u k D₁ - I u k D₀| ≤ _
  rw [abs_sub_le_iff]
  constructor
  · obtain ⟨G, hG, hm, he⟩ := g.envelope hz hr hc f hf
    rw [← I_sub u k h1 h0]
    refine (I_mono u k (h1.sub h0) hG.bdd ?_).trans ?_
    · intro X n
      refine le_trans (le_of_eq ?_) (he (a X n,b X n) n)
      unfold distance rowSum
      rw [← expect_sub_distrib]
      exact expect_congr rfl fun i _ => by simp only [select, tilt, rowWeight, f]; ring
    rw [I_eq_mean u k M hG]
    exact mul_le_mul_of_nonneg_left hm (by positivity)
  obtain ⟨G, hG, hm, he⟩ := g.envelope hz hr hc (fun p i => -f p i)
    (fun p i => by rw [abs_neg]; exact hf p i)
  rw [← I_sub u k h0 h1]
  refine (I_mono u k (h0.sub h1) hG.bdd ?_).trans ?_
  · intro X n
    refine le_trans (le_of_eq ?_) (he (a X n,b X n) n)
    unfold distance rowSum
    rw [← expect_sub_distrib]
    exact expect_congr rfl fun i _ => by simp only [select, tilt, rowWeight, f]; ring
  rw [I_eq_mean u k M hG]
  exact mul_le_mul_of_nonneg_left hm (by positivity)

end Chowla.Rows
end
end
