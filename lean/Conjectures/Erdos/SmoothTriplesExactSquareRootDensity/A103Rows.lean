import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A074Rows
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A087Ascent
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A088Sample

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- Chowla.Rows.Normalized
/-! # The normalized fixed-bin estimate -/

noncomputable section
noncomputable section
open Finset Real ArrayChowla.Entropy ArrayChowla.Entropy.Haar ArrayChowla.Law
open scoped BigOperators
namespace ArrayChowla.Rows

theorem charge_twice {T P : ℕ} {δ x y c : ℝ} (hT : 0 < T) (hP : 0 < P)
    (hd : 0 ≤ δ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : c ≤ δ) :
    (1/(T*P:ℝ)) * charge P (T*P*32) δ (x + 4*c)
      (charge P (T*P*32) δ (x + 4*c) y) ≤
      250000 * (x/T + y/(T*P) + δ) := by
  have ht : (1:ℝ) ≤ T := by exact_mod_cast hT
  have hp : (0:ℝ) < P := by positivity
  have h₁ := mul_le_mul_of_nonneg_right (hc.trans (le_mul_of_one_le_left hd ht)) hp.le
  unfold charge
  push_cast
  field_simp
  linarith only [h₁, mul_nonneg hx hp.le, hy,
    mul_nonneg (mul_nonneg hp.le (zero_le_one.trans ht)) hd]

/-- Rates admitting a fixed dictionary. The cost includes the square of the
number of words because the two selected labels can depend on the same data. -/
def FitsCost (B R δ : ℝ) (H L : ℕ) : Prop :=
  160 * B * R * (log ((L*L:ℕ):ℝ) + 18) ≤ δ^3 * H

theorem rate_of_cost {B R δ : ℝ} {H L : ℕ} (hB : 0 < B) (hR : 1 ≤ R)
    (hd : 0 < δ) (h1 : δ ≤ 1) (h : FitsCost B R δ H L) :
    ∃ D t, Rate B R δ D t ∧ log ((L*L:ℕ):ℝ) + 18 ≤ t*H*δ := by
  have hr : 0 < R := zero_lt_one.trans_le hR
  refine ⟨R / δ, δ^2 / (160 * B * R), ⟨hd, h1, ?_, ?_, by positivity, ?_⟩, ?_⟩
  · exact (one_le_div hd).mpr (h1.trans hR)
  · rw [div_mul_cancel₀ _ hd.ne']
  · field_simp
    exact le_rfl
  unfold FitsCost at h
  field_simp
  linarith only [h]

variable {J α β : Type*} [Fintype J] [DecidableEq J] [Fintype α] [Nonempty α]
variable {M P H m p k l F : ℕ} [NeZero M] {b : J → Bin}
variable {W : ℕ → ℝ} {B R δ D t τ : ℝ} {u : Cut} {Y : Obs}

namespace Setting
variable (s : Setting M P H m b W B R δ)
variable {A : α → Fin H → ℝ} {U : β → Fin (P*H) → ℝ}
variable (ha : ∀ a i, |A a i| ≤ 1) (hu : ∀ a i, |U a i| ≤ 1)
variable (a : ℕ → ℕ → α) (z : ℕ → ℕ → β)
include s
include ha hu

theorem before_rate {T : ℕ} (hT : 0 < T) (hy : Fit u F Y τ)
    (hr : Rate B R δ D t) (hcost : log (Fintype.card (α × α)) + 18 ≤ t*H*δ)
    (hl : 3*P*(T*128) ≤ F) (hc : maxWeight P B R * τ ≤ δ) :
    Combine.before u T P H W (s.record z) (s.decode A U) Y ≤ 250000 *
      (err u (T*128) (lowerW b W P) (select A a) (view H Y) / T +
       err u (T*P*32) (upperW b W) (select U z) (view (P*H) Y) / (T*P) + δ) := by
  have h := s.before_raw ha hu a z hy hr hcost hl
  rw [mul_left_comm (maxWeight P B R) 4 τ] at h
  exact h.trans <| charge_twice hT s.P_pos hr.small.le
    (err_nonneg _ _ s.lower_bdd s.lower_nonneg (one_select ha a) (one_view hy.bound H))
    (err_nonneg _ _ s.upper_bdd s.upper_nonneg (one_select hu z) (one_view hy.bound _)) hc

theorem before_bound {T : ℕ} (hT : 0 < T) (hy : Fit u F Y τ) (hd : 0 < δ)
    (h1 : δ ≤ 1) (hB : 0 < B) (hcost : FitsCost B R δ H (Fintype.card α))
    (hl : 3*P*(T*128) ≤ F) (hc : maxWeight P B R * τ ≤ δ) :
    Combine.before u T P H W (s.record z) (s.decode A U) Y ≤ 250000 *
      (err u (T*128) (lowerW b W P) (select A a) (view H Y) / T +
       err u (T*P*32) (upperW b W) (select U z) (view (P*H) Y) / (T*P) + δ) := by
  have hR : 1 ≤ R := (le_add_of_nonneg_right (by positivity)).trans s.band_bound
  obtain ⟨D, t, hr, ht⟩ := rate_of_cost hB hR hd h1 hcost
  rw [← Fintype.card_prod] at ht
  exact s.before_rate ha hu a z hT hy hr ht hl hc

end Setting

theorem ascent_err (u : Cut) (k : ℕ) (a : Ascent.Code H) (hy : UnitBound Y)
    (hw : Bdd fun _ n => W n) :
    err u k W a.read (view H Y) = k * Ascent.err u k Y W a := by
  have hb := Ascent.blockLoss_bdd a hy.bdd hw
  rw [err_comm]
  unfold err distance Ascent.err
  simp only [expect_eq_sum_div_card, card_univ, Fintype.card_fin]
  change I u k (fun X n => Ascent.blockLoss Y W a X n / (H:ℝ)) = _
  simp only [div_eq_mul_inv]
  rw [I_mul_const u k hb]
  by_cases hk : k = 0
  · subst k
    obtain ⟨C,hc⟩ := hb
    have hz := I_abs_bound u 0 hc
    rw [Nat.cast_zero, zero_mul, abs_nonpos_iff] at hz
    simp [hz]
  rw [mul_inv_rev]
  have hk' : (k:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  field_simp

end ArrayChowla.Rows
end
end

-- Chowla.Rows.Pooling
/-! # Averaging the suffix before evaluating the lower error

The lower code can depend on all residues. We use bounded loss, complete
periods and a coprime old weight to discard the three averaged marks.
-/

noncomputable section
noncomputable section
open Finset Real ArrayChowla.Entropy ArrayChowla.Entropy.Haar ArrayChowla.Law
open scoped BigOperators
namespace ArrayChowla.Rows

variable {M m H q k : ℕ} [NeZero M] {W G : ℕ → ℝ} {r : ℝ}
variable {J : Type*} [Fintype J] [DecidableEq J]
open StageBins (Label chosen prior)

private theorem err_perturb (u : Cut) (k : ℕ) (hH : 0 < H)
    (hm : m ∣ M) (hq : q ∣ M) (hc : m.Coprime q)
    (hw : Depends m W) (h0 : ∀ n, 0 ≤ W n) (hmass : Haar.mean M W ≤ 1)
    (hg : Depends q G) (hvar : Haar.mean M (fun n => (G n - 1)^2) ≤ r)
    {a b : Block H} (ha : One a) (hb : One b) :
    err u k (fun n => W n * G n) a b ≤ err u k W a b + 4*k*√r := by
  let F (n) := W n * |G n - 1|
  have hw' := hw.of_dvd hm
  have hg' : Depends q (fun n => G n - 1) := hg.map (· - 1)
  have hf : Depends M F := hw'.mul ((hg'.of_dvd hq).map abs)
  have hL : Haar.mean M F ≤ √r := mean_mul_abs_le M hm hq hc hw hg' hmass hvar
  let U (n) := 𝔼 i : Fin H, F (n+i.val)
  have hu : Depends M U := fun _ _ h => expect_congr rfl fun i _ => hf _ _ (h.add_right i.val)
  have hmean : Haar.mean M U ≤ √r := (mean_slide H hH hf).le.trans hL
  have hx := bdd_distance (hw'.mul (hg.of_dvd hq)).bdd ha hb
  have hy := bdd_distance hw'.bdd ha hb
  have hz := (bdd_const 4).mul hu.bdd
  refine (I_mono u k hx (hy.add hz) ?_).trans ?_
  · intro X n
    unfold distance U
    rw [mul_expect, ← expect_add_distrib]
    refine expect_le_expect fun i _ => ?_
    let x := n+i.val
    have ht := (le_abs_self _).trans (sq_test (ha X n i) (hb X n i))
    have hs : W x * (G x - 1) * (a X n i - b X n i)^2 ≤ F x * 4 :=
      mul_le_mul (mul_le_mul_of_nonneg_left (le_abs_self _) (h0 x)) ht (sq_nonneg _)
        (mul_nonneg (h0 x) (abs_nonneg _))
    unfold x at hs
    linarith only [hs]
  rw [I_add _ _ hy hz, I_const_mul _ _ _ hu.bdd, I_eq_mean u k M hu]
  unfold err
  linarith only [mul_le_mul_of_nonneg_left hmean (Nat.cast_nonneg k : (0:ℝ) ≤ k)]

omit [NeZero M] in
theorem top_period {ι : Type*} [Fintype ι] (w : ι → ℝ) (P : ι → ℕ)
    (hd : ∀ i, ∀ p ∈ primes (P i), p ∣ M) (hc : ∀ i, ∀ p ∈ primes (P i), m.Coprime p) :
    ∃ q, q ∣ M ∧ m.Coprime q ∧ Depends q (fun n => ∑ i, w i * top (P i) n) := by
  let S := univ.biUnion (fun i => primes (P i))
  have hsub (i) : primes (P i) ⊆ S := fun _ h => mem_biUnion.mpr ⟨i, mem_univ _, h⟩
  refine ⟨Erase.modulus S, modulus_dvd ?_ ?_, Nat.Coprime.prod_right ?_, ?_⟩
  · intro p hp
    obtain ⟨_,_,h⟩ := mem_biUnion.mp hp
    exact (mem_primes.mp h).2
  · intro p hp
    obtain ⟨i,_,h⟩ := mem_biUnion.mp hp
    exact hd i p h
  · intro p hp
    obtain ⟨i,_,h⟩ := mem_biUnion.mp hp
    exact hc i p h
  intro x y he
  refine sum_congr rfl fun i _ => congrArg (w i * ·) ?_
  exact top_flags _ x y fun _ hp => he.dvd_iff (Erase.dvd_modulus (hsub i hp))

private theorem mix_lower (s : J → Slot) (P : Label s → ℕ) (W : ℕ → ℝ) (x : ℕ) :
    (∑ i, prior s i * lowerW (chosen s i) W (P i) x) =
      W x + W x * (∑ i, prior s i * Fixed.A (chosen s i) x) +
        W x * (∑ i, prior s i * Fixed.V (chosen s i) x) +
        W x * (∑ i, prior s i * top (P i) x) := by
  simp only [lowerW, mul_left_comm (prior s _) (W x), ← mul_sum, mul_add,
    mul_one, sum_add_distrib, ← sum_mul, StageBins.prior_sum, one_mul]

/-- Pooled lower error. All active slot primes and top primes must be units
for the old weight. No independent sampling of the selected lower code is used. -/
theorem pooled_lower (u : Cut) {s : J → Slot} (P : Label s → ℕ)
    (hs : StageBins.Separate s) (hm : m ∣ M) (hq : StageBins.q s ∣ M)
    (hc : m.Coprime (StageBins.q s)) (hw : Depends m W)
    (h0 : ∀ n, 0 ≤ W n) (hmass : Haar.mean M W ≤ 1)
    (hd : ∀ i, ∀ p ∈ primes (P i), p ∣ M)
    (hp : ∀ i, ∀ p ∈ primes (P i), m.Coprime p)
    (hbudget : exp (StageBins.budget s) - 1 ≤ r)
    (htop : Haar.mean M (fun n => ((∑ i, prior s i * top (P i) n)-1)^2) ≤ r)
    {Y : Obs} (hy : UnitBound Y) (hk : 0 < k) (hH : 0 < H)
    (a : Ascent.Code H) :
    (∑ i, prior s i * Ascent.err u k Y (lowerW (chosen s i) W (P i)) a) ≤
      4 * Ascent.err u k Y W a + 12 * √r := by
  obtain ⟨q', hq', hc', ht⟩ := top_period (prior s) P hd hp
  have hA := (hs.A_density hq).depends
  have hV := (hs.V_density hq).depends
  have hw' := hw.of_dvd hm
  have hb (i) (_ : i ∈ univ) : Bdd fun _ n => lowerW (chosen s i) W (P i) n := by
    have hq₁ := (StageBins.chosen_q_dvd s i).trans hq
    have hA₁ := bdd_expect univ (fun c _ n => Fixed.U (chosen s i) c n)
      (fun c _ => ((hs.fixed i).U_density hq₁ c).depends.of_dvd hq₁ |>.bdd)
    have hV₁ := (((hs.fixed i).V_density hq₁).depends.of_dvd hq₁).bdd
    exact hw'.bdd.mul ((((bdd_const _).add hA₁).add hV₁).add ((top_flags _).depends (hd i)).bdd)
  have ha : One a.read := a.abs_le
  have hv := one_view hy H
  have h₁ := err_perturb u k hH hm hq hc hw h0 hmass hA ((hs.variance_A hq).trans hbudget) ha hv
  have h₂ := err_perturb u k hH hm hq hc hw h0 hmass hV ((hs.variance_V hq).trans hbudget) ha hv
  have h₃ := err_perturb u k hH hm hq' hc' hw h0 hmass ht htop ha hv
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hk : (0:ℝ) < k)
  rw [mul_sum]
  simp only [mul_left_comm (k:ℝ) (prior s _)]
  have he (i) : k * Ascent.err u k Y (lowerW (chosen s i) W (P i)) a =
      err u k (lowerW (chosen s i) W (P i)) a.read (view H Y) :=
    (ascent_err u k a hy (hb i (mem_univ i))).symm
  simp_rw [he]
  rw [← err_weighted u k univ (prior s)
    (Ω := fun i => lowerW (chosen s i) W (P i)) hb ha hv, funext (mix_lower s P W)]
  have hW := hw'.bdd
  have hWA := (hw'.mul (hA.of_dvd hq)).bdd
  have hWV := (hw'.mul (hV.of_dvd hq)).bdd
  have hWt := (hw'.mul (ht.of_dvd hq')).bdd
  let A := fun n => W n * ∑ i, prior s i * Fixed.A (chosen s i) n
  let V := fun n => W n * ∑ i, prior s i * Fixed.V (chosen s i) n
  let Z := fun n => W n * ∑ i, prior s i * top (P i) n
  rw [err_add u k (W := fun n => W n + A n + V n) (Z := Z)
      ((hW.add hWA).add hWV) hWt ha hv,
    err_add u k (W := fun n => W n + A n) (Z := V) (hW.add hWA) hWV ha hv,
    err_add u k (W := W) (Z := A) hW hWA ha hv]
  unfold A V Z
  linarith only [h₁,h₂,h₃,ascent_err u k a hy hW]

end ArrayChowla.Rows
end
end

-- Chowla.Sample.Fitting
/-! # Numerical input to the common lower and upper row fits -/

noncomputable section
open Filter Real Finset
noncomputable section
namespace ArrayChowla.Sample.Schedule

def level (Q : ℕ) (δ : ℝ) : ℝ := radius Q / δ
def slope (Q : ℕ) (B₀ δ : ℝ) : ℝ := δ^2 / (160 * B Q B₀ (h Q) * radius Q)

namespace Large
variable {Q : ℕ} (a : Large Q)
include a

theorem rate {B₀ δ : ℝ} (hb : 1 ≤ B₀) (hd : 0 < δ) (hd' : δ ≤ 1) :
    Rows.Rate (B Q B₀ (h Q)) (radius Q) δ (level Q δ) (slope Q B₀ δ) := by
  have hr := radius_pos Q
  have hp := zero_lt_one.trans_le (a.B_one hb (h Q))
  unfold slope level
  refine ⟨hd, hd', (le_div_iff₀ hd).mpr ?_, ?_, by positivity, ?_⟩
  · rw [one_mul]
    exact hd'.trans (radius_one Q)
  · rw [div_mul_cancel₀ _ hd.ne']
  · field_simp
    exact le_rfl

theorem room {B₀ : ℝ} (hb : 1 ≤ B₀) (hb' : B₀ ≤ cap₀ Q) {H : ℕ}
    (hH : Q^(2^(h Q)) ≤ H) :
    18 ≤ (H:ℝ) * rho Q (h Q) / B Q B₀ (h Q) := by
  have hh : 0 < h Q := by
    have hhr : 0 < (h Q:ℝ) := by linarith only [a.hw,hlo Q]
    exact Nat.cast_pos.mp hhr
  have hprev : h Q - 1 < m Q := (Nat.sub_lt hh Nat.one_pos).trans_le a.hm
  have hH' : Q^(2^(h Q-1)) ≤ H :=
    (Nat.pow_le_pow_right (by have := a.q2; omega)
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le _ _))).trans hH
  have hc := a.public_cost hb hb' hprev hH'
  rw [Nat.sub_add_cancel hh] at hc
  have hp := zero_lt_one.trans_le (a.B_one hb (h Q))
  rw [le_div_iff₀ hp]
  linarith only [hc,mul_le_mul_of_nonneg_right a.n1 hp.le,hp]

theorem rate_cost {B₀ δ : ℝ} (hb : 1 ≤ B₀)
    (hs : 480 * rho Q (h Q) * radius Q ≤ δ^3) (H : ℕ) :
    3 * ((H:ℝ) * rho Q (h Q) / B Q B₀ (h Q)) ≤ slope Q B₀ δ * H * δ := by
  have hr := radius_pos Q
  have hp := zero_lt_one.trans_le (a.B_one hb (h Q))
  unfold slope
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) H)]

theorem pair_cost {B₀ δ : ℝ} (hb : 1 ≤ B₀) (hb' : B₀ ≤ cap₀ Q)
    (hs : 480 * rho Q (h Q) * radius Q ≤ δ^3) {H : ℕ}
    (hH : Q^(2^(h Q)) ≤ H) {L : ℕ} (hl : 0 < L)
    (hc : log (2 * (L:ℝ)) ≤ (H:ℝ) * rho Q (h Q) / B Q B₀ (h Q)) :
    log ((L*L:ℕ):ℝ) + 18 ≤ slope Q B₀ δ * H * δ := by
  have hp := Nat.cast_pos (α := ℝ) |>.mpr hl
  have hl' := (log_le_log hp (le_mul_of_one_le_left hp.le (by norm_num : (1:ℝ) ≤ 2))).trans hc
  rw [Nat.cast_mul,log_mul hp.ne' hp.ne']
  linarith only [a.room hb hb' hH,hl',a.rate_cost hb hs H]

theorem upper_cost {B₀ : ℝ} (hb : 1 ≤ B₀) {P H K L : ℕ}
    (hH : H ≤ K) (hK : (K:ℝ) ≤ X Q (h Q * k Q)) (hl : 0 < L)
    (hc : log (2 * (L:ℝ)) ≤ ((P*H:ℕ):ℝ) * rho Q (m Q) / B Q B₀ (m Q)) :
    (K:ℝ)^6 * log L ≤ P := by
  have hp := Nat.cast_pos (α := ℝ) |>.mpr hl
  have hl' := (log_le_log hp (le_mul_of_one_le_left hp.le (by norm_num : (1:ℝ) ≤ 2))).trans hc
  rw [Nat.cast_mul] at hl'
  have hr := rho_pos Q (m Q)
  have h₁ := hl'.trans (div_le_self (by positivity) (a.B_one hb _))
  have h₂ : log L ≤ P * (K:ℝ) * rho Q (m Q) := by
    apply h₁.trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hH) (by positivity)) hr.le
  linarith only [mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ (K:ℝ)^6),
    mul_le_mul_of_nonneg_left (a.record_loss (Nat.cast_nonneg K) hK)
      (Nat.cast_nonneg (α := ℝ) P),Nat.cast_nonneg (α := ℝ) P]

theorem band_bound {P C : ℕ} (hp : 0 < P) (hx : (P:ℝ) ≤ X Q (n Q))
    (hcount : (P:ℝ) ≤ 8 * log P * C) :
    1 + (2*P:ℝ)/C ≤ radius Q := by
  have hc : (0:ℝ) < C := by
    apply Nat.cast_pos.mpr
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he,Nat.cast_zero,mul_zero] at hcount
    exact (Nat.cast_pos.mpr hp).not_ge hcount
  apply le_trans _ (a.radius_log (Nat.cast_pos.mpr hp) hx)
  apply add_le_add_right
  rw [div_le_iff₀ hc]
  linarith only [hcount]

end Large
end ArrayChowla.Sample.Schedule
end
end

-- Chowla.Ascent.State
/-! # A valid code at an intermediate stage -/

noncomputable section
noncomputable section
open Finset ArrayChowla.Law ArrayChowla.Entropy ArrayChowla.Sample.Schedule
open ArrayChowla.Entropy.StageBins (Label chosen prior)
namespace ArrayChowla.Ascent

/-- Deterministic fields for a fixed choice of bins up to a stage. -/
structure State where
  H : ℕ
  T : ℕ
  w : Weight
  a : Code H

namespace State

def error (z : State) (u : Cut) := risk u (128*z.T) z.w.W z.a

theorem error_nonneg (z : State) (u : Cut) : 0 ≤ z.error u :=
  risk_nonneg u _ z.w.bdd z.w.nonneg z.a

/-- The bounds needed to apply another stage of the numerical schedule. -/
structure Valid (z : State) (Q : ℕ) (B₀ : ℝ) (j : ℕ) : Prop where
  pos : 0 < z.T
  time : z.T ≤ z.H
  low : Q^(2^j) ≤ z.H
  high : (z.H : ℝ) ≤ X Q (j*k Q)
  period : Real.log z.w.M ≤ X Q (j*k Q)
  primes : ∀ p : ℕ, p.Prime → p ∣ z.w.M → (p:ℝ) ≤ X Q (j*k Q)
  cap : ∀ n, z.w.W n ≤ B Q B₀ j
  cost : z.a.cost ≤ z.H * rho Q j / B Q B₀ j

variable {Q j : ℕ} {B₀ : ℝ} {z : State} (s : Bins.Supply Q)

/-- Deterministic transformation of lengths and weights at one stage. -/
structure Advances (z z' : State) (j : ℕ) (x : Label (s.stage j)) : Prop where
  height : z'.H = s.D j x * z.H
  time : z'.T = s.D j x * z.T
  weight : ∀ n, z'.w.W n = z.w.W n * Fixed.L (chosen (s.stage j) x) n

theorem small_primes (hz : z.Valid Q B₀ j) (x : Label (s.stage j))
    (p : ℕ) (hp : p.Prime) (h : p ∣ z.w.M * Fixed.q (chosen (s.stage j) x)) :
    (p:ℝ) ≤ X Q ((j+1)*k Q) := by
  rcases hp.dvd_mul.mp h with h | h
  · exact (hz.primes p hp h).trans
      (X_mono Q (Nat.mul_le_mul_right _ (Nat.le_succ _)))
  by_contra hn
  refine (hp.coprime_iff_not_dvd.mp ?_) h
  refine Nat.Coprime.prod_right (fun i _ => Nat.Coprime.prod_right (fun r hr =>
    (Nat.coprime_primes hp (((s.stage j i).bin (x i)).hp r hr)).mpr ?_))
  intro he
  subst r
  exact hn (s.stage_upper j p (mem_biUnion.mpr
    ⟨i, mem_univ i, (s.stage j i).bin_subset (x i) hr⟩)).le

theorem low_next (hz : z.Valid Q B₀ j) (x : Label (s.stage j)) :
    Q^(2^(j+1)) ≤ s.D j x * z.H := by
  rw [pow_succ, pow_mul, sq]
  exact Nat.mul_le_mul (hz.low.trans (s.stage_H_le_D j x hz.high)) hz.low

def toll (Q j : ℕ) : ℝ :=
  2 * √(beta Q) + √(√(8 * (Sample.Schedule.L Q * beta Q * rho Q j * R Q j / theta Q j)))

def extraToll (Q j : ℕ) : ℝ :=
  2 * √(√(Real.exp (8 * k Q / v Q (j * k Q)) - 1))

theorem toll_nonneg (Q j : ℕ) : 0 ≤ toll Q j := by unfold toll; positivity
theorem extraToll_nonneg (Q j : ℕ) : 0 ≤ extraToll Q j := by unfold extraToll; positivity

theorem next_one (u : Cut) (hQ : Large Q) (hb : 1 ≤ B₀) (hb' : B₀ ≤ Sample.cap₀ Q)
    (hj : j < m Q) (hz : z.Valid Q B₀ j) (x : Label (s.stage j)) :
    ∃ z' : State, z'.Valid Q B₀ (j+1) ∧ Advances s z z' j x ∧
      √(z'.error u) ≤ Sample.Schedule.L Q *
        √(risk u (128*z.T) (fun n => z.w.W n * Fixed.A (chosen (s.stage j) x) n) z.a)
        + toll Q j := by
  let b := chosen (s.stage j) x
  let D := s.D j x
  have hs : Fixed.Separate b := (s.stage_separate j).fixed x
  have hc : (Fixed.q b).Coprime z.w.M := (s.stage_coprime j hz.primes).coprime_dvd_left
    (StageBins.chosen_q_dvd (s.stage j) x)
  have hp (p : ℕ) (h : p ∈ Fixed.S b) : z.H ≤ p := by
    exact_mod_cast hz.high.trans (s.stage_lower j p
      (StageBins.subset (s.stage j) x h)).le
  have ht : 0 < 128*z.T := Nat.mul_pos (by decide) hz.pos
  have hB := B_pos Q (zero_lt_one.trans_le hb) j
  obtain ⟨a, ha, he⟩ := fixed_step u z.w b z.a hs hc hp ht (hz.pos.trans_le hz.time)
    (s.stage_D_pos j x) rfl (s.stage_D_le j x)
    (zero_le_one.trans (L_ge_one Q)) (s.stage_d_le j x) hB hz.cap
    (rho_pos Q j).le (theta_pos Q j) hz.cost (s.stage_cap j hj x)
  let z' : State := ⟨D*z.H, D*z.T, z.w.extend hs hc, a⟩
  refine ⟨z', ?_, ⟨rfl, rfl, fun _ => rfl⟩, ?_⟩
  · refine ⟨Nat.mul_pos (s.stage_D_pos j x) hz.pos,
      Nat.mul_le_mul_left _ hz.time, low_next s hz x, s.stage_H j x hz.high,
      s.stage_log j x z.w.pos hz.period, small_primes s hz x,
      z.w.extend_bound hs hc hz.cap (s.stage_cap j hj x),
      ha.trans ?_⟩
    exact hQ.closure hb hb' hj rfl hz.low (s.stage_period j x z.w.pos hz.period)
  · rw [show ⌊Fixed.X (chosen (s.stage j) x)⌋₊ * (128*z.T) = 128*(D*z.T)
      from Nat.mul_left_comm _ _ _, Fintype.card_fin, add_assoc] at he
    exact he

end State
end ArrayChowla.Ascent
end
end

-- Chowla.Ascent.AverageStep
/-! # Averaging a fresh stage, conditionally and jointly -/

noncomputable section
noncomputable section
open Finset ArrayChowla.Law ArrayChowla.Entropy ArrayChowla.Sample.Schedule
open ArrayChowla.Entropy.StageBins (Label chosen prior)
namespace ArrayChowla.Ascent.State

variable {Q j : ℕ} {B₀ : ℝ} {z : State} (s : Bins.Supply Q) (u : Cut)

theorem risk_A_nonneg (x : Label (s.stage j)) (z : State) :
    0 ≤ risk u (128*z.T) (fun n => z.w.W n * Fixed.A (chosen (s.stage j) x) n) z.a := by
  rw [← risk_extra]
  exact expect_nonneg (fun c _ => risk_nonneg u _ (z.w.row_bdd _ c)
    (fun n => mul_nonneg (z.w.nonneg _) (Fixed.U_nonneg _ c n)) z.a)

theorem one_stage (hQ : Large Q) (hb : 1 ≤ B₀) (hb' : B₀ ≤ Sample.cap₀ Q)
    (hj : j < m Q) (hz : z.Valid Q B₀ j) :
    ∃ z' : Label (s.stage j) → State,
      (∀ x, (z' x).Valid Q B₀ (j+1)) ∧
      (∀ x, Advances s z (z' x) j x) ∧
      √(∑ x, prior (s.stage j) x * (z' x).error u) ≤
        Sample.Schedule.L Q * √(z.error u) +
        (Sample.Schedule.L Q * extraToll Q j + toll Q j) := by
  choose z' hv ha he using next_one s u hQ hb hb' hj hz
  refine ⟨z', hv, ha, ?_⟩
  have hm := risk_over_bins u z.w z.a (s.stage_separate j) (s.stage_coprime j hz.primes)
    (Nat.mul_pos (by decide : 0 < 128) hz.pos) (hz.pos.trans_le hz.time) (s.stage_budget j)
  have h := weighted_rms_le (StageBins.prior_nonneg (s.stage j)) (StageBins.prior_sum _)
    (fun x => (z' x).error_nonneg u) (fun x => risk_A_nonneg s u x z)
    (zero_le_one.trans (L_ge_one Q)) (toll_nonneg Q j) he (z.error_nonneg u) hm
  rwa [mul_add, add_assoc] at h

theorem recurrence (Q j : ℕ) (ε : ℝ) :
    e Q ε (j+1) =
      Sample.Schedule.L Q * e Q ε j +
        (Sample.Schedule.L Q * extraToll Q j + toll Q j) := by
  rw [e, toll, extraToll]
  ring

variable {Y : Type*} [Fintype Y] (p : Y → ℝ) (Z : Y → State) {ε : ℝ}

theorem next_many (hQ : Large Q) (hb : 1 ≤ B₀) (hb' : B₀ ≤ Sample.cap₀ Q)
    (hj : j < m Q) (hp : ∀ y, 0 ≤ p y) (hn : ∑ y, p y = 1)
    (hz : ∀ y, (Z y).Valid Q B₀ j)
    (he : √(∑ y, p y * (Z y).error u) ≤ e Q ε j) :
    ∃ Z' : Y → Label (s.stage j) → State,
      (∀ y x, (Z' y x).Valid Q B₀ (j+1)) ∧
      (∀ y x, Advances s (Z y) (Z' y x) j x) ∧
      √(∑ y, p y * ∑ x, prior (s.stage j) x * (Z' y x).error u) ≤
        e Q ε (j+1) := by
  choose Z' hv ha herr using fun y => one_stage s u hQ hb hb' hj (hz y)
  refine ⟨Z', hv, ha, ?_⟩
  have hK := zero_le_one.trans (L_ge_one Q)
  have hE := add_nonneg (mul_nonneg hK (extraToll_nonneg Q j)) (toll_nonneg Q j)
  rw [recurrence]
  exact (weighted_rms hp hn (fun y => sum_nonneg fun x _ =>
    mul_nonneg (StageBins.prior_nonneg _ _) ((Z' y x).error_nonneg u))
    (fun y => (Z y).error_nonneg u) hK hE herr).trans
      (add_le_add (mul_le_mul_of_nonneg_left he hK) le_rfl)

end ArrayChowla.Ascent.State
end
end

-- Chowla.Ascent.Interface
/-! # The two code families supplied by the paired-prime iteration -/

noncomputable section
noncomputable section
open Finset Filter ArrayChowla.Law ArrayChowla.Entropy ArrayChowla.Sample.Schedule
open ArrayChowla.Entropy.StageBins (Label chosen prior)
namespace ArrayChowla.Ascent

variable {Q : ℕ} (s : Bins.Supply Q)

abbrev Pre := Label (s.block (h Q))
abbrev Post := Label (s.segment (h Q) (m Q-h Q))
abbrev H (b : Pre s) : ℕ := Q^2 * s.factor 0 (h Q) b
abbrev T (b : Pre s) : ℕ := Q * s.factor 0 (h Q) b
abbrev P (j : Post s) : ℕ := s.factor (h Q) (m Q-h Q) j

abbrev old (A : Finset ℕ) (U V : ℝ) (b : Pre s) (z : ℕ) : ℝ :=
  Divisors.W A U V z * Fixed.L (chosen (s.block (h Q)) b) z

abbrev total (A : Finset ℕ) (U V : ℝ) (j : Post s) (b : Pre s) (z : ℕ) : ℝ :=
  old s A U V b z * Fixed.L (chosen (s.segment (h Q) (m Q-h Q)) j) z

/-- A common pair of dictionaries at the end of the initial segment and the
end of the suffix, with error bounds valid for arbitrarily good fits. -/
structure Books (u : Cut) (ε : ℝ) where
  A : Finset ℕ
  U : ℝ
  V : ℝ
  seed : Sample.SeedWeights A U V ε Q
  lower : ∀ b : Pre s, Code (H s b)
  upper : ∀ j : Post s, ∀ b : Pre s, Code (P s j * H s b)
  length : ∀ b, Q^(2^(h Q)) ≤ H s b
  lower_cost : ∀ b, (lower b).cost ≤
    H s b * rho Q (h Q) / B Q (V / Divisors.mass A) (h Q)
  upper_cost : ∀ j b, (upper j b).cost ≤
    ((P s j * H s b : ℕ):ℝ) * rho Q (m Q) / B Q (V / Divisors.mass A) (m Q)
  lower_err : ∀ ξ : ℝ, 0 < ξ → ∀ᶠ f in (fits u : Filter Obs),
    (∑ b, prior (s.block (h Q)) b *
      err u (128*T s b) f (old s A U V b) (lower b)) ≤ (e Q ε (h Q))^2 + ξ
  upper_err : ∀ ξ : ℝ, 0 < ξ → ∀ᶠ f in (fits u : Filter Obs),
    (∑ j, prior (s.segment (h Q) (m Q-h Q)) j *
      ∑ b, prior (s.block (h Q)) b * err u (128*(P s j*T s b)) f
        (total s A U V j b) (upper j b)) ≤ (e Q ε (m Q))^2 + ξ

end ArrayChowla.Ascent
end
end

-- Chowla.Ascent.Initial
/-! # Starting the recursion at the supplied divisor dictionary -/

noncomputable section
noncomputable section
open Finset Filter ArrayChowla.Law ArrayChowla.Entropy ArrayChowla.Sample.Schedule
open scoped Topology
namespace ArrayChowla.Ascent

variable {Q : ℕ} {ε U V : ℝ} {A : Finset ℕ}

def initialWeight (h : Sample.SeedWeights A U V ε Q) : Weight where
  M := (2*Q).factorial
  pos := Nat.factorial_pos _
  W := fun z => Divisors.W A U V z
  nonneg := h.nonneg
  periodic := h.period
  invariant := h.invariant
  mass := fun u k => (h.average u k).2

def start (h : Sample.SeedWeights A U V ε Q) (a : Code (Q^2)) : State :=
  ⟨Q^2, Q, initialWeight h, a⟩

theorem log_factorial (N : ℕ) (h : 0 < N) :
    Real.log (N.factorial:ℝ) ≤ (N:ℝ)^2 := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast h
  have hm := Real.log_le_log (Nat.cast_pos (α := ℝ) |>.mpr (Nat.factorial_pos N))
    (Nat.cast_le.mpr (Nat.factorial_le_pow N))
  rw [Nat.cast_pow, Real.log_pow] at hm
  rw [sq]
  exact hm.trans (mul_le_mul_of_nonneg_left
    ((Real.log_le_sub_one_of_pos hn).trans (sub_le_self _ zero_le_one)) hn.le)

theorem valid_start (hQ : Large Q) (h : Sample.SeedWeights A U V ε Q)
    (a : Code (Q^2)) (ha : a.cost ≤ (Q:ℝ)^2 * Sample.rho₀ Q / (V / Divisors.mass A)) :
    (start h a).Valid Q (V / Divisors.mass A) 0 := by
  have hbase := hQ.ranges.base
  have ht : Q ≤ Q^2 := by rw [sq]; exact Nat.le_mul_self _
  refine ⟨h.hQ, ht, by rw [pow_zero, pow_one]; exact ht, ?_, ?_, ?_, h.bound, ?_⟩
  · change ((Q^2:ℕ):ℝ) ≤ _
    rw [zero_mul, Nat.cast_pow]
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_mul_of_one_le_left (Nat.cast_nonneg _)
      (by norm_num : (1 : ℝ) ≤ 2)) 2).trans hbase
  · rw [zero_mul]
    exact (log_factorial (2*Q) (Nat.mul_pos (by decide) h.hQ)).trans (by
      push_cast; exact hbase)
  · intro p hp hd
    rw [zero_mul]
    have hl : p ≤ 2*Q := hp.dvd_factorial.mp hd
    have hq : 1 ≤ 2*(Q:ℝ) := by
      have hq' := hQ.q1
      linarith
    exact le_trans (by exact_mod_cast hl : (p:ℝ) ≤ 2*(Q:ℝ))
      ((le_self_pow₀ hq (by decide : (2:ℕ) ≠ 0)).trans hbase)
  · change a.cost ≤ (↑(Q^2):ℝ) * rho Q 0 / B Q _ 0
    rwa [rho_zero, B_zero, Nat.cast_pow]

theorem start_of_seed (u : Cut) (hQ : Large Q) (hs : Sample.Seed u 128 ε Q) :
    ∃ (A : Finset ℕ) (U V : ℝ) (h : Sample.SeedWeights A U V ε Q) (a : Code (Q^2)),
      (start h a).Valid Q (V / Divisors.mass A) 0 ∧
      √((start h a).error u) ≤ e Q ε 0 := by
  obtain ⟨A,U,V,book,read,h,hm,hb,hc,hr⟩ := hs
  let a : Code (Q^2) := ⟨book,read,hm,hb⟩
  refine ⟨A,U,V,h,a,valid_start hQ h a hc, ?_⟩
  rw [e]
  apply Real.sqrt_le_sqrt
  change risk u (128*Q) (initialWeight h).W a ≤ ε / 128
  rw [Nat.mul_comm 128]
  by_contra! hbad
  let δ := risk u (Q*128) (initialWeight h).W a - ε / 128
  have hd : 0 < δ := sub_pos.mpr hbad
  have he : risk u (Q*128) (initialWeight h).W a ≤ (16*δ+ε) / 128 := by
    refine le_of_tendsto (tendsto_err u (Q*128) (initialWeight h).bdd a) ?_
    filter_upwards [eventually_fit u (2*Q*128) hd] with f hf
    rw [err_eq_risk]
    refine le_trans (div_le_div_of_nonneg_right (hr hf le_rfl) (by positivity)) ?_
    have hq := h.hQ
    exact le_of_eq (by push_cast; field_simp)
  unfold δ at hd he
  linarith only [hd, he]

end ArrayChowla.Ascent
end
end

-- Chowla.Ascent.Iterate
/-! # Iteration over a consecutive set of prime stages -/

noncomputable section
noncomputable section
open Finset ArrayChowla.Law ArrayChowla.Entropy ArrayChowla.Sample.Schedule
open ArrayChowla.Entropy.StageBins (Label chosen prior)
namespace ArrayChowla.Ascent.State

variable {Q j l : ℕ} {B₀ ε : ℝ} (s : Bins.Supply Q)

/-- The arithmetic parameters of a whole segment are deterministic. -/
structure Across (z z' : State) (j l : ℕ) (x : Label (s.segment j l)) : Prop where
  height : z'.H = s.factor j l x * z.H
  time : z'.T = s.factor j l x * z.T
  weight : ∀ n, z'.w.W n = z.w.W n * Fixed.L (chosen (s.segment j l) x) n

theorem across_zero (z : State) (j : ℕ) (x : Label (s.segment j 0)) :
    Across s z z j 0 x := by
  refine ⟨by rw [s.factor_zero, one_mul], by rw [s.factor_zero, one_mul], fun n => ?_⟩
  simp [Fixed.L]

theorem across_succ {z y z' : State} {x : Label (s.segment j (l+1))}
    (h : Across s z y j l (s.split j l x).1)
    (h' : Advances s y z' (l+j) (s.split j l x).2) :
    Across s z z' j (l+1) x := by
  refine ⟨?_, ?_, fun n => ?_⟩
  · rw [h'.height, h.height, s.factor_succ, mul_assoc]
  · rw [h'.time, h.time, s.factor_succ, mul_assoc]
  rw [h'.weight, h.weight, s.weight_succ, mul_assoc]

variable (u : Cut) {Y : Type*} [Fintype Y] (p : Y → ℝ) (Z : Y → State)

/-- An arbitrary initial segment can remain fixed as the second label of the
new words. This retains one common earlier code across all suffixes. -/
theorem run (hQ : Large Q) (hb : 1 ≤ B₀) (hb' : B₀ ≤ Sample.cap₀ Q)
    (hl : l+j ≤ m Q) (hp : ∀ y, 0 ≤ p y) (hn : ∑ y, p y = 1)
    (hz : ∀ y, (Z y).Valid Q B₀ j)
    (he : √(∑ y, p y * (Z y).error u) ≤ e Q ε j) :
    ∃ Z' : Label (s.segment j l) → Y → State,
      (∀ x y, (Z' x y).Valid Q B₀ (l+j)) ∧
      (∀ x y, Across s (Z y) (Z' x y) j l x) ∧
      √(∑ x, prior (s.segment j l) x * ∑ y, p y * (Z' x y).error u) ≤ e Q ε (l+j) := by
  induction l with
  | zero =>
    refine ⟨fun _ y => Z y, fun x y => by simpa only [zero_add] using hz y,
      fun x y => across_zero s (Z y) j x, ?_⟩
    rwa [← sum_mul, StageBins.prior_sum, one_mul, zero_add]
  | succ l ih =>
    obtain ⟨z, hv, ha, herr⟩ := ih (by omega)
    let A := Label (s.segment j l)
    let p' (i : A × Y) := prior (s.segment j l) i.1 * p i.2
    let Z₁ (i : A × Y) := z i.1 i.2
    have hp' (i) : 0 ≤ p' i := mul_nonneg (StageBins.prior_nonneg _ _) (hp _)
    have hn' : ∑ i, p' i = 1 := by
      simp only [p', Fintype.sum_prod_type, ← mul_sum, hn, mul_one]
      exact StageBins.prior_sum (s.segment j l)
    have he' : √(∑ i, p' i * (Z₁ i).error u) ≤ e Q ε (l+j) := by
      simpa only [p', Z₁, Fintype.sum_prod_type, mul_assoc, ← mul_sum] using herr
    obtain ⟨Z₂, hv₂, ha₂, he₂⟩ := next_many s u p' Z₁ hQ hb hb' (j := l+j)
      (by omega) hp' hn' (fun i => hv i.1 i.2) he'
    let Z₃ := fun (x : Label (s.segment j (l+1))) y =>
      Z₂ ((s.split j l x).1, y) (s.split j l x).2
    refine ⟨Z₃, ?_, ?_, ?_⟩
    · intro x y
      rw [Nat.succ_add]
      exact hv₂ _ _
    · exact fun x y => across_succ s (ha _ _) (ha₂ ((s.split j l x).1, y) _)
    · rw [Nat.succ_add, s.sum_succ j l (fun i t => ∑ y, p y * (Z₂ (i,y) t).error u)]
      refine le_trans (le_of_eq (congrArg Real.sqrt ?_)) he₂
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun i _ => ?_
      simp only [p', mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun y _ => sum_congr rfl fun t _ => by ring

end ArrayChowla.Ascent.State
end
end

-- Chowla.Ascent.TwoCuts
/-! # Two compatible terminal collections from the same recursion -/

noncomputable section
noncomputable section
open Finset Filter ArrayChowla.Law ArrayChowla.Entropy ArrayChowla.Sample.Schedule
open ArrayChowla.Entropy.StageBins (Label chosen prior)
namespace ArrayChowla.Ascent

variable {Q : ℕ} {ε : ℝ} (s : Bins.Supply Q) (u : Cut)

theorem two_cuts {B₀ : ℝ} (hQ : Large Q) (hb : 1 ≤ B₀) (hb' : B₀ ≤ Sample.cap₀ Q)
    (z : State) (hv : z.Valid Q B₀ 0) (he : √(z.error u) ≤ e Q ε 0) :
    ∃ (y : Pre s → State) (x : Post s → Pre s → State),
      (∀ b, (y b).Valid Q B₀ (h Q)) ∧
      (∀ b, State.Across s z (y b) 0 (h Q) b) ∧
      √(∑ b, prior (s.block (h Q)) b * (y b).error u) ≤ e Q ε (h Q) ∧
      (∀ j b, (x j b).Valid Q B₀ (m Q)) ∧
      (∀ j b, State.Across s (y b) (x j b) (h Q) (m Q-h Q) j) ∧
      √(∑ j, prior (s.segment (h Q) (m Q-h Q)) j *
        ∑ b, prior (s.block (h Q)) b * (x j b).error u) ≤ e Q ε (m Q) := by
  obtain ⟨Y,hy,ha,hE⟩ := State.run s u (fun _ : Unit => 1) (fun _ => z)
    hQ hb hb' (j := 0) (l := h Q) (ε := ε) hQ.hm
    (fun _ => zero_le_one) (by simp) (fun _ => hv) (by simpa)
  let y : Pre s → State := fun b => Y b ()
  have hY (b) : (y b).Valid Q B₀ (h Q) := hy b ()
  have hE' : √(∑ b, prior (s.block (h Q)) b * (y b).error u) ≤ e Q ε (h Q) := by
    simp only [Fintype.sum_unique, one_mul] at hE
    exact hE
  obtain ⟨x,hx,ht,hE₂⟩ := State.run s u (prior (s.block (h Q))) y
    hQ hb hb' (l := m Q-h Q) (Nat.sub_add_cancel hQ.hm).le
    (StageBins.prior_nonneg _) (StageBins.prior_sum _) hY hE'
  rw [Nat.sub_add_cancel hQ.hm] at hx hE₂
  exact ⟨y,x,hY,(fun b => ha b ()),hE',hx,ht,hE₂⟩

end ArrayChowla.Ascent
end
end

-- Chowla.Ascent.Finish
/-! # Extracting actual dictionary words for a common fit -/

noncomputable section
noncomputable section
open Finset Filter ArrayChowla.Law ArrayChowla.Entropy ArrayChowla.Sample.Schedule
open ArrayChowla.Entropy.StageBins (Label chosen prior)
open scoped Topology
namespace ArrayChowla.Ascent

namespace State

variable (z : State) {h₁ : ℕ}

/-- Reindex a code after identifying its length arithmetically. -/
def code (h : z.H = h₁) : Code h₁ := h ▸ z.a

theorem code_cost (h : z.H = h₁) : (z.code h).cost = z.a.cost := by
  subst h₁
  rfl

theorem tendsto_code (u : Cut) (h : z.H = h₁)
    {t : ℕ} {W : ℕ → ℝ} (ht : z.T = t) (hw : ∀ n, z.w.W n = W n) :
    Tendsto (fun f => err u (128*t) f W (z.code h)) (fits u : Filter Obs)
      (𝓝 (z.error u)) := by
  subst h₁ t
  rw [← funext hw]
  exact tendsto_err u _ z.w.bdd z.a

end State

theorem eventually_sq {u : Cut} {F : Obs → ℝ} {r e : ℝ}
    (ht : Tendsto F (fits u : Filter Obs) (𝓝 r)) (h : √r ≤ e) {ξ : ℝ} (hξ : 0 < ξ) :
    ∀ᶠ f in (fits u : Filter Obs), F f ≤ e^2 + ξ := by
  have hr := (Real.sqrt_le_left ((Real.sqrt_nonneg _).trans h)).mp h
  exact (ht.eventually (gt_mem_nhds (hr.trans_lt (lt_add_of_pos_right _ hξ)))).mono
    (fun _ he => le_of_lt he)

end ArrayChowla.Ascent
end
end

-- Chowla.Ascent.Books
/-! # Two compatible small dictionaries for composite and prime recovery -/

noncomputable section
noncomputable section
open Finset Filter ArrayChowla.Law ArrayChowla.Entropy ArrayChowla.Sample.Schedule
open ArrayChowla.Entropy.StageBins (Label chosen prior)
open scoped Topology
namespace ArrayChowla.Ascent

variable {Q : ℕ} {ε : ℝ} (s : Bins.Supply Q) (u : Cut)

/-- Run the paired-prime construction to the two specified cuts. -/
theorem books (hQ : Large Q) (hseed : Sample.Seed u 128 ε Q) :
    Nonempty (Books s u ε) := by
  obtain ⟨A,U,V,hs,a,hv,he⟩ := start_of_seed u hQ hseed
  obtain ⟨y,x,hy,ha,hE,hx,ht,hE₂⟩ := two_cuts s u hQ hs.capLo hs.capHi (start hs a) hv he
  have hyH (b) : (y b).H = H s b :=
    (ha b).height.trans (Nat.mul_comm _ _)
  have hyT (b) : (y b).T = T s b :=
    (ha b).time.trans (Nat.mul_comm _ _)
  have hyW (b n) : (y b).w.W n = old s A U V b n := (ha b).weight n
  have hxH (j b) : (x j b).H = P s j * H s b :=
    (ht j b).height.trans (congrArg (_ * ·) (hyH b))
  have hxT (j b) : (x j b).T = P s j * T s b :=
    (ht j b).time.trans (congrArg (_ * ·) (hyT b))
  have hxW (j b n) : (x j b).w.W n = total s A U V j b n :=
    (ht j b).weight n |>.trans (congrArg (· * _) (hyW b n))
  refine ⟨⟨A,U,V,hs,(fun b => (y b).code (hyH b)),
    (fun j b => (x j b).code (hxH j b)), ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro b
    exact (hy b).low.trans_eq (hyH b)
  · intro b
    rw [State.code_cost]
    simpa only [hyH b] using (hy b).cost
  · intro j b
    rw [State.code_cost]
    simpa only [hxH j b] using (hx j b).cost
  · intro ξ hξ
    refine eventually_sq ?_ hE hξ
    exact tendsto_finsetSum _ fun b _ =>
      ((y b).tendsto_code u (hyH b) (hyT b) (hyW b)).const_mul _
  · intro ξ hξ
    refine eventually_sq ?_ hE₂ hξ
    exact tendsto_finsetSum _ fun j _ =>
      (tendsto_finsetSum _ fun b _ =>
        ((x j b).tendsto_code u (hxH j b) (hxT j b) (hxW j b)).const_mul _).const_mul _

/-- Independent choices of slots are permitted at every sufficiently large scale. -/
theorem books_eventually (u : Cut) :
    ∃ ε : ℕ → ℝ, (∀ Q, 0 < ε Q) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ Q : ℕ in atTop, ∀ s : Bins.Supply Q, Nonempty (Books s u (ε Q)) := by
  obtain ⟨ε,hε,ht,he⟩ := Sample.seeds u 128
  refine ⟨ε,hε,ht,?_⟩
  filter_upwards [he, large] with Q hseed hQ
  exact fun s => books s u hQ hseed

end ArrayChowla.Ascent
end
end
