import Mathlib
import Conjectures.TriangleLogSaving.Pf10.Defs
import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradov.AnalyticNumberTheory.PrimeDistribution.SiegelWalfisz

namespace Pf10
noncomputable section

open scoped BigOperators Classical
open Finset LixiangAnalyticNumberTheory.PrimeDistribution

lemma inv_kappa_lt_three : 1 / kappa < 3 := by
  unfold kappa
  rw [one_div_div, div_lt_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 4 / 3))]
  have h : (2 : ℝ) < (4 / 3 : ℝ) ^ 3 := by norm_num
  have hlog := Real.log_lt_log (by norm_num : (0 : ℝ) < 2) h
  rw [Real.log_pow] at hlog
  push_cast at hlog
  linarith

lemma one_add_inv_kappa_le_four : 1 + 1 / kappa ≤ 4 := by
  linarith [inv_kappa_lt_three]

lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    (∑ b ∈ s.biUnion t, f b) ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [biUnion_insert, sum_insert ha]
    have h := sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    have hnn : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := sum_nonneg fun b _ => hf b
    linarith

private lemma exp_sqrt_log_dominates (K c : ℝ) (hK : 0 < K) (hc : 0 < c) (k : ℕ) :
    ∃ U₀ : ℝ, 4 ≤ U₀ ∧ ∀ u : ℝ, U₀ ≤ u →
      K * (Real.log u) ^ k ≤ Real.exp (c * Real.sqrt (Real.log u)) := by
  let m : ℕ := 2 * k + 1
  let T : ℝ := max 2 (K * (m.factorial : ℝ) / c ^ m)
  refine ⟨Real.exp (T ^ 2), ?_, ?_⟩
  · have hT2 : 2 ≤ T := le_max_left _ _
    have h4 : (4 : ℝ) ≤ T ^ 2 := by nlinarith
    have he := Real.add_one_le_exp (T ^ 2)
    linarith
  · intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le (Real.exp_pos _) hu
    have hlog_ge : T ^ 2 ≤ Real.log u := (Real.le_log_iff_exp_le hu_pos).mpr hu
    have hT0 : 0 ≤ T := le_trans (by norm_num) (le_max_left _ _)
    set t : ℝ := Real.sqrt (Real.log u)
    have ht_ge : T ≤ t := by
      rw [show T = Real.sqrt (T ^ 2) from (Real.sqrt_sq hT0).symm]
      exact Real.sqrt_le_sqrt hlog_ge
    have ht_pos : 0 < t := lt_of_lt_of_le (by linarith [le_max_left (2 : ℝ) (K * (m.factorial : ℝ) / c ^ m)]) ht_ge
    have hlog_eq : Real.log u = t ^ 2 := (Real.sq_sqrt (by nlinarith)).symm
    have hpow := Real.pow_div_factorial_le_exp (c * t) (by positivity) m
    have hfac : (0 : ℝ) < (m.factorial : ℝ) := by positivity
    have hct : K * (m.factorial : ℝ) ≤ c ^ m * t := by
      have h1 : K * (m.factorial : ℝ) / c ^ m ≤ t := (le_max_right _ _).trans ht_ge
      rw [div_le_iff₀ (by positivity)] at h1
      linarith
    calc
      K * (Real.log u) ^ k = K * t ^ (2 * k) := by rw [hlog_eq, ← pow_mul]
      _ = (K * (m.factorial : ℝ)) * t ^ (2 * k) / (m.factorial : ℝ) := by field_simp
      _ ≤ (c ^ m * t) * t ^ (2 * k) / (m.factorial : ℝ) := by gcongr
      _ = (c * t) ^ m / (m.factorial : ℝ) := by
          rw [mul_pow]; dsimp only [m]; ring
      _ ≤ Real.exp (c * t) := hpow

private lemma logIntegral_sub_eq {u h : ℝ} (hu : 2 ≤ u) (hh : 0 ≤ h) :
    logIntegral (u + h) - logIntegral u = ∫ t in u..(u + h), (Real.log t)⁻¹ := by
  have hint : ∀ a b : ℝ, 2 ≤ a → a ≤ b →
      IntervalIntegrable (fun t : ℝ => (Real.log t)⁻¹) MeasureTheory.volume a b := by
    intro a b ha hab
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab]
    exact ContinuousOn.inv₀ (Real.continuousOn_log.mono fun t ht => ne_of_gt (lt_of_lt_of_le (by linarith) ht.1))
      (fun t ht => (Real.log_pos (lt_of_lt_of_le (by linarith) ht.1)).ne')
  unfold logIntegral
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hint 2 u le_rfl hu) (hint u (u + h) hu (by linarith))
  linarith

private lemma logIntegral_sub_le {u h : ℝ} (hu : 2 ≤ u) (hh : 0 ≤ h) :
    logIntegral (u + h) - logIntegral u ≤ h / Real.log u := by
  rw [logIntegral_sub_eq hu hh]
  have hle : ∀ t ∈ Set.Icc u (u + h), (Real.log t)⁻¹ ≤ (Real.log u)⁻¹ := fun t ht =>
    inv_anti₀ (Real.log_pos (by linarith)) (Real.log_le_log (by linarith) ht.1)
  have hint : IntervalIntegrable (fun t : ℝ => (Real.log t)⁻¹) MeasureTheory.volume u (u + h) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by linarith)]
    exact ContinuousOn.inv₀ (Real.continuousOn_log.mono fun t ht => ne_of_gt (lt_of_lt_of_le (by linarith) ht.1))
      (fun t ht => (Real.log_pos (lt_of_lt_of_le (by linarith) ht.1)).ne')
  have h := intervalIntegral.integral_mono_on (by linarith) hint intervalIntegrable_const hle
  simp only [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul] at h
  rwa [div_eq_mul_inv]

private lemma logIntegral_sub_ge {u h : ℝ} (hu : 2 ≤ u) (hh : 0 ≤ h) :
    h / Real.log (u + h) ≤ logIntegral (u + h) - logIntegral u := by
  rw [logIntegral_sub_eq hu hh]
  have hle : ∀ t ∈ Set.Icc u (u + h), (Real.log (u + h))⁻¹ ≤ (Real.log t)⁻¹ := fun t ht =>
    inv_anti₀ (Real.log_pos (by linarith [ht.1])) (Real.log_le_log (by linarith [ht.1]) ht.2)
  have hint : IntervalIntegrable (fun t : ℝ => (Real.log t)⁻¹) MeasureTheory.volume u (u + h) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by linarith)]
    exact ContinuousOn.inv₀ (Real.continuousOn_log.mono fun t ht => ne_of_gt (lt_of_lt_of_le (by linarith) ht.1))
      (fun t ht => (Real.log_pos (lt_of_lt_of_le (by linarith) ht.1)).ne')
  have h := intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const hint hle
  simp only [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul] at h
  rwa [div_eq_mul_inv]

private lemma prime_card_Ioc_eq_piAP_sub {u h : ℝ} (hu : 1 ≤ u) (hh : 0 ≤ h) :
    (((Ioc ⌊u⌋₊ ⌊u + h⌋₊).filter Nat.Prime).card : ℝ) =
      piAP (u + h) 1 0 - piAP u 1 0 := by
  have hsub : (Icc 1 ⌊u⌋₊).filter Nat.Prime ⊆ (Icc 1 ⌊u + h⌋₊).filter Nat.Prime := by
    intro p hp
    rcases mem_filter.mp hp with ⟨hpI, hpp⟩
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hpI).1,
      (mem_Icc.mp hpI).2.trans (Nat.floor_mono (by linarith))⟩, hpp⟩
  have hsdiff : (Ioc ⌊u⌋₊ ⌊u + h⌋₊).filter Nat.Prime =
      (Icc 1 ⌊u + h⌋₊).filter Nat.Prime \ (Icc 1 ⌊u⌋₊).filter Nat.Prime := by
    ext p
    have hfl1 : 1 ≤ ⌊u⌋₊ := Nat.le_floor (by norm_cast)
    simp only [mem_filter, mem_Ioc, mem_sdiff, mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; exact ⟨⟨⟨by omega, h2⟩, hp⟩, fun h => by omega⟩
    · rintro ⟨⟨⟨_, h2⟩, hp⟩, hnot⟩
      refine ⟨⟨?_, h2⟩, hp⟩
      by_contra hle; exact hnot ⟨⟨by omega, by omega⟩, hp⟩
  have hpi : ∀ x : ℝ, piAP x 1 0 = (((Icc 1 ⌊x⌋₊).filter Nat.Prime).card : ℝ) := by
    intro x
    rw [piAP_eq_sum]
    simp [Nat.modEq_one]
  rw [hpi (u + h), hpi u, hsdiff, card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub)]

private lemma prime_interval_bounds :
    ∃ U₀ : ℝ, 16 ≤ U₀ ∧ ∀ u h : ℝ, U₀ ≤ u → 0 ≤ h → h ≤ u →
      (((Ioc ⌊u⌋₊ ⌊u + h⌋₊).filter Nat.Prime).card : ℝ) ≤
        h / Real.log u + u / (Real.log u) ^ 3 ∧
      h / Real.log (u + h) - u / (Real.log u) ^ 3 ≤
        (((Ioc ⌊u⌋₊ ⌊u + h⌋₊).filter Nat.Prime).card : ℝ) := by
  obtain ⟨C, hC, c, hc, hSW⟩ := siegelWalfisz_piAP_sub_logIntegral siegelWalfisz 0 le_rfl
  obtain ⟨U₁, hU₁, hdom⟩ := exp_sqrt_log_dominates (3 * C) c (by positivity) hc 3
  refine ⟨max 16 U₁, le_max_left _ _, ?_⟩
  intro u h hu hh hhu
  have hu16 : 16 ≤ u := (le_max_left _ _).trans hu
  have hu1 : 1 ≤ u := by linarith
  have hu2 : 2 ≤ u := by linarith
  have huU₁ : U₁ ≤ u := (le_max_right _ _).trans hu
  have hlog_pos : 0 < Real.log u := Real.log_pos (by linarith)
  have herr_u := hSW u 1 0 hu2 le_rfl (by simp) ((Nat.coprime_zero_left 1).mpr rfl)
  have herr_uh := hSW (u + h) 1 0 (by linarith) le_rfl (by simp) ((Nat.coprime_zero_left 1).mpr rfl)
  simp only [Nat.totient_one, Nat.cast_one, div_one] at herr_u herr_uh
  have hexp_mono : Real.exp (-c * Real.sqrt (Real.log (u + h))) ≤
      Real.exp (-c * Real.sqrt (Real.log u)) := by
    apply Real.exp_le_exp.mpr
    nlinarith [Real.sqrt_le_sqrt (Real.log_le_log (by linarith) (by linarith : u ≤ u + h))]
  have herr_sum : |piAP (u + h) 1 0 - logIntegral (u + h)| + |piAP u 1 0 - logIntegral u| ≤
      u / (Real.log u) ^ 3 := by
    have h1 : C * (u + h) * Real.exp (-c * Real.sqrt (Real.log (u + h))) ≤
        2 * C * u * Real.exp (-c * Real.sqrt (Real.log u)) :=
      mul_le_mul (by nlinarith) hexp_mono (Real.exp_pos _).le (by positivity)
    have h2 := hdom u huU₁
    have h3 : 3 * C * Real.exp (-c * Real.sqrt (Real.log u)) ≤ 1 / (Real.log u) ^ 3 := by
      rw [show -c * Real.sqrt (Real.log u) = -(c * Real.sqrt (Real.log u)) by ring,
        Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
      linarith
    calc
      |piAP (u + h) 1 0 - logIntegral (u + h)| + |piAP u 1 0 - logIntegral u|
        ≤ 2 * C * u * Real.exp (-c * Real.sqrt (Real.log u)) +
          C * u * Real.exp (-c * Real.sqrt (Real.log u)) := add_le_add (herr_uh.trans h1) herr_u
      _ = u * (3 * C * Real.exp (-c * Real.sqrt (Real.log u))) := by ring
      _ ≤ u * (1 / (Real.log u) ^ 3) := by gcongr
      _ = u / (Real.log u) ^ 3 := by ring
  rw [prime_card_Ioc_eq_piAP_sub hu1 hh]
  have heq : (piAP (u + h) 1 0 - piAP u 1 0) - (logIntegral (u + h) - logIntegral u) =
      (piAP (u + h) 1 0 - logIntegral (u + h)) - (piAP u 1 0 - logIntegral u) := by ring
  have hbound : |(piAP (u + h) 1 0 - piAP u 1 0) - (logIntegral (u + h) - logIntegral u)| ≤
      u / (Real.log u) ^ 3 := by
    rw [heq]
    exact (abs_sub _ _).trans herr_sum
  have hli_up := logIntegral_sub_le hu2 hh
  have hli_lo := logIntegral_sub_ge hu2 hh
  constructor
  · linarith [(abs_le.mp hbound).2]
  · linarith [(abs_le.mp hbound).1]

lemma prime_interval_le :
    ∃ U₀ : ℝ, 16 ≤ U₀ ∧ ∀ u h : ℝ, U₀ ≤ u → u / (Real.log u) ^ 2 ≤ h → h ≤ u →
      (((Ioc ⌊u⌋₊ ⌊u + h⌋₊).filter Nat.Prime).card : ℝ) ≤ 2 * h / Real.log u := by
  obtain ⟨U₀, hU₀, hb⟩ := prime_interval_bounds
  refine ⟨U₀, hU₀, ?_⟩
  intro u h hu hlo hhi
  have hlog : 0 < Real.log u := Real.log_pos (by linarith)
  have h1 := (hb u h hu (le_trans (div_nonneg (by linarith) (sq_nonneg _)) hlo) hhi).1
  have h2 : u / (Real.log u) ^ 3 ≤ h / Real.log u := by
    rw [show u / (Real.log u) ^ 3 = (u / (Real.log u) ^ 2) / Real.log u by ring]
    exact div_le_div_of_nonneg_right hlo hlog.le
  linarith [show 2 * h / Real.log u = h / Real.log u + h / Real.log u by ring]

lemma prime_interval_ge :
    ∃ X₀ : ℕ, 1025 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      (X : ℝ) / (10 * Real.log X) ≤ (((Ioc (3 * X / 4) X).filter Nat.Prime).card : ℝ) ∧
      (X : ℝ) / (10 * Real.log X) ≤ (((Ioc (X / 2) (3 * X / 4)).filter Nat.Prime).card : ℝ) := by
  obtain ⟨U₀, hU₀, hb⟩ := prime_interval_bounds
  refine ⟨max 1025 (max ⌈2 * U₀ + 4⌉₊ ⌈Real.exp 10⌉₊), le_max_left _ _, ?_⟩
  intro X hX
  have hX1025 : 1025 ≤ X := (le_max_left _ _).trans hX
  have hX_U : 2 * U₀ + 4 ≤ (X : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_left _ _).trans (le_max_right _ _)).trans hX)
  have hX_e : Real.exp 10 ≤ (X : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _)).trans hX)
  have hlogX : 10 ≤ Real.log (X : ℝ) := (Real.le_log_iff_exp_le (by positivity)).mpr hX_e
  have hlog_pos : 0 < Real.log (X : ℝ) := by linarith
  have hhalf : ∀ a b : ℕ, X / 2 ≤ a → a ≤ b → b ≤ X →
      (X : ℝ) / 4 - 1 ≤ (b : ℝ) - (a : ℝ) → (b : ℝ) - (a : ℝ) ≤ (a : ℝ) →
      (X : ℝ) / (10 * Real.log X) ≤ (((Ioc a b).filter Nat.Prime).card : ℝ) := by
    intro a b ha hab hbX hba hba_hi
    have ha_lo : (X : ℝ) / 2 - 1 ≤ (a : ℝ) := by
      have hqR : (X : ℝ) ≤ 2 * ((X / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast (show X ≤ 2 * (X / 2) + 1 by omega)
      have ha' : ((X / 2 : ℕ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
      linarith
    have haR : U₀ ≤ (a : ℝ) := by linarith
    have hlo := (hb (a : ℝ) ((b : ℝ) - (a : ℝ)) haR
      (by have hle : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
          linarith)
      hba_hi).2
    simp only [add_sub_cancel, Nat.floor_natCast] at hlo
    have hloga : Real.log (X : ℝ) / 2 ≤ Real.log (a : ℝ) := by
      have ha_sqrt : Real.sqrt (X : ℝ) ≤ (a : ℝ) := by
        have hX16 : (16 : ℝ) ≤ X := by exact_mod_cast (show 16 ≤ X by omega)
        have hsq : Real.sqrt (X : ℝ) ≤ (X : ℝ) / 4 := by
          rw [Real.sqrt_le_left (by positivity)]; nlinarith
        linarith
      have h1 := Real.log_le_log (Real.sqrt_pos.mpr (by positivity)) ha_sqrt
      rwa [Real.log_sqrt (by positivity)] at h1
    have hb_pos : (0 : ℝ) < (b : ℝ) := by
      exact_mod_cast Nat.lt_of_lt_of_le (show 0 < X / 2 by omega) (ha.trans hab)
    have hlogb : Real.log (b : ℝ) ≤ Real.log (X : ℝ) :=
      Real.log_le_log hb_pos (by exact_mod_cast hbX)
    have hlogb_pos : 0 < Real.log (b : ℝ) := by
      have hb2 : (2 : ℝ) ≤ b := by
        exact_mod_cast (show 2 ≤ X / 2 by omega).trans (ha.trans hab)
      exact Real.log_pos (by linarith)
    have haR_lo : (X : ℝ) / 2 - 1 ≤ (a : ℝ) := ha_lo
    have haR_hi : (a : ℝ) ≤ (X : ℝ) := by exact_mod_cast hab.trans hbX
    have hterm1 : (X : ℝ) / (5 * Real.log X) ≤ ((b : ℝ) - (a : ℝ)) / Real.log (b : ℝ) := by
      have hnum : (X : ℝ) / 5 ≤ (b : ℝ) - (a : ℝ) := by
        have : (1025 : ℝ) ≤ X := by exact_mod_cast hX1025
        linarith
      calc
        (X : ℝ) / (5 * Real.log X) = ((X : ℝ) / 5) / Real.log X := by ring
        _ ≤ ((b : ℝ) - (a : ℝ)) / Real.log X := div_le_div_of_nonneg_right hnum hlog_pos.le
        _ ≤ ((b : ℝ) - (a : ℝ)) / Real.log b :=
            div_le_div_of_nonneg_left (by linarith) hlogb_pos hlogb
    have hterm2 : (a : ℝ) / (Real.log (a : ℝ)) ^ 3 ≤ (X : ℝ) / (10 * Real.log X) := by
      have haX : (a : ℝ) ≤ (X : ℝ) := by exact_mod_cast hab.trans hbX
      have hden : 10 * Real.log X ≤ (Real.log (a : ℝ)) ^ 3 := by
        have h1 : (Real.log X / 2) ^ 3 ≤ (Real.log (a : ℝ)) ^ 3 :=
          pow_le_pow_left₀ (by linarith) hloga 3
        have h2 : 10 * Real.log X ≤ (Real.log X / 2) ^ 3 := by
          nlinarith [sq_nonneg (Real.log X)]
        linarith
      exact div_le_div₀ (by positivity) haX (by positivity) hden
    linarith [show (X : ℝ) / (5 * Real.log X) - (X : ℝ) / (10 * Real.log X) =
      (X : ℝ) / (10 * Real.log X) by ring]
  constructor
  · refine hhalf (3 * X / 4) X (by omega) (by omega) le_rfl ?_ ?_
    · have hqR : 4 * ((3 * X / 4 : ℕ) : ℝ) ≤ 3 * (X : ℝ) := by exact_mod_cast (show 4 * (3 * X / 4) ≤ 3 * X by omega)
      linarith
    · have hle : ((X - 3 * X / 4 : ℕ) : ℝ) = (X : ℝ) - ((3 * X / 4 : ℕ) : ℝ) :=
        Nat.cast_sub (by omega)
      have hnat : ((X - 3 * X / 4 : ℕ) : ℝ) ≤ ((3 * X / 4 : ℕ) : ℝ) := by
        exact_mod_cast (show X - 3 * X / 4 ≤ 3 * X / 4 by omega)
      linarith
  · refine hhalf (X / 2) (3 * X / 4) le_rfl (by omega) (by omega) ?_ ?_
    · have h1R : 2 * ((X / 2 : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 2 * (X / 2) ≤ X by omega)
      have h2R : 3 * (X : ℝ) ≤ 4 * ((3 * X / 4 : ℕ) : ℝ) + 3 := by exact_mod_cast (show 3 * X ≤ 4 * (3 * X / 4) + 3 by omega)
      linarith
    · have h1R : ((3 * X / 4 : ℕ) : ℝ) ≤ 2 * ((X / 2 : ℕ) : ℝ) := by exact_mod_cast (show 3 * X / 4 ≤ 2 * (X / 2) by omega)
      linarith

lemma sum_inv_primes_short_le (M : ℕ) (hM : 1 ≤ M) :
    ∃ U₀ : ℝ, 16 ≤ U₀ ∧ ∀ u : ℝ, U₀ ≤ u →
      (∑ p ∈ (Ioc ⌊u⌋₊ ⌊u * (1 + 1 / (M : ℝ))⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
        2 / ((M : ℝ) * Real.log u) := by
  obtain ⟨U₁, hU₁, hpi⟩ := prime_interval_le
  refine ⟨max U₁ (Real.exp (Real.sqrt (M : ℝ))), (le_max_left _ _).trans' hU₁, ?_⟩
  intro u hu
  have huU₁ : U₁ ≤ u := (le_max_left _ _).trans hu
  have hu_pos : 0 < u := by linarith
  have hlog_ge : Real.sqrt (M : ℝ) ≤ Real.log u :=
    (Real.le_log_iff_exp_le hu_pos).mpr ((le_max_right _ _).trans hu)
  have hM_le_sq : (M : ℝ) ≤ (Real.log u) ^ 2 := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hlog_ge 2
    rwa [Real.sq_sqrt (by positivity)] at this
  have hlog_pos : 0 < Real.log u := by
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    exact lt_of_lt_of_le (Real.sqrt_pos.mpr (by linarith)) hlog_ge
  have hhi : u / (M : ℝ) ≤ u := div_le_self hu_pos.le (by exact_mod_cast hM)
  have hlo : u / (Real.log u) ^ 2 ≤ u / (M : ℝ) :=
    div_le_div_of_nonneg_left hu_pos.le (by positivity) hM_le_sq
  have hcard := hpi u (u / (M : ℝ)) huU₁ hlo hhi
  rw [show u * (1 + 1 / (M : ℝ)) = u + u / (M : ℝ) by ring]
  calc
    ∑ p ∈ (Ioc ⌊u⌋₊ ⌊u + u / (M : ℝ)⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)
      ≤ ∑ _p ∈ (Ioc ⌊u⌋₊ ⌊u + u / (M : ℝ)⌋₊).filter Nat.Prime, (1 : ℝ) / u :=
        sum_le_sum fun p hp => one_div_le_one_div_of_le hu_pos
          ((Nat.lt_floor_add_one u).le.trans (by exact_mod_cast (mem_Ioc.mp (mem_filter.mp hp).1).1))
    _ = (((Ioc ⌊u⌋₊ ⌊u + u / (M : ℝ)⌋₊).filter Nat.Prime).card : ℝ) * (1 / u) := by
        simp [nsmul_eq_mul]
    _ ≤ (2 * (u / (M : ℝ)) / Real.log u) * (1 / u) := by gcongr
    _ = 2 / ((M : ℝ) * Real.log u) := by field_simp

private lemma sum_inv_primes_band_le :
    ∃ Y₀ : ℕ, 1025 ≤ Y₀ ∧ ∀ Y : ℕ, Y₀ ≤ Y →
      (∑ p ∈ (Ioc ⌊(Y : ℝ) ^ (1 / 3 : ℝ)⌋₊ ⌊2 * Real.sqrt (Y : ℝ)⌋₊).filter Nat.Prime,
        (1 : ℝ) / (p : ℝ)) ≤ 24 := by
  obtain ⟨U₁, hU₁, hpi⟩ := prime_interval_le
  let Y₀ : ℕ := max 1025 (max ⌈(2 * U₁) ^ 3⌉₊ (max (2 ^ 12) ⌈Real.exp 16⌉₊))
  refine ⟨Y₀, le_max_left _ _, ?_⟩
  intro Y hY
  have hY1025 : 1025 ≤ Y := (le_max_left _ _).trans hY
  have hY_pos : (0 : ℝ) < Y := by positivity
  have hY_U : (2 * U₁) ^ 3 ≤ (Y : ℝ) := (Nat.le_ceil _).trans (by
    exact_mod_cast ((le_max_left _ _).trans (le_max_right _ _)).trans hY)
  have hY_12 : (2 : ℝ) ^ 12 ≤ (Y : ℝ) := by
    exact_mod_cast (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hY
  have hY_e : Real.exp 16 ≤ (Y : ℝ) := (Nat.le_ceil _).trans (by
    exact_mod_cast (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hY)
  have hlogY : 16 ≤ Real.log (Y : ℝ) := (Real.le_log_iff_exp_le hY_pos).mpr hY_e
  have hY13_ge : 2 * U₁ ≤ (Y : ℝ) ^ (1 / 3 : ℝ) := by
    have := Real.rpow_le_rpow (by positivity) hY_U (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by linarith),
      show ((3 : ℕ) : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one] at this
  have hY13_ge16 : (16 : ℝ) ≤ (Y : ℝ) ^ (1 / 3 : ℝ) := by
    have := Real.rpow_le_rpow (by positivity) hY_12 (by norm_num : (0 : ℝ) ≤ 1 / 3)
    have h24 : ((2 : ℝ) ^ 12) ^ (1 / 3 : ℝ) = 16 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    linarith
  set lo := ⌊(Y : ℝ) ^ (1 / 3 : ℝ)⌋₊
  set hi := ⌊2 * Real.sqrt (Y : ℝ)⌋₊
  set k₀ := Nat.log 2 lo
  set k₁ := Nat.log 2 hi
  have hsub : (Ioc lo hi).filter Nat.Prime ⊆
      (Icc k₀ k₁).biUnion (fun k => (Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime) := by
    intro p hp
    rcases mem_filter.mp hp with ⟨hpI, hpp⟩
    have hplo : lo < p := (mem_Ioc.mp hpI).1
    have hphi : p ≤ hi := (mem_Ioc.mp hpI).2
    have hlo16 : 16 ≤ lo := Nat.le_floor hY13_ge16
    let k := Nat.log 2 (p - 1)
    refine mem_biUnion.mpr ⟨k, mem_Icc.mpr ⟨Nat.log_mono_right (by omega), Nat.log_mono_right (by omega)⟩,
      mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_, ?_⟩, hpp⟩⟩
    · have := Nat.pow_log_le_self 2 (show p - 1 ≠ 0 by omega)
      have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (p - 1)
      have hpow_le : 2 ^ k ≤ p - 1 := this
      omega
    · have hlt : p - 1 < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (p - 1)
      omega
  have hblock : ∀ k ∈ Icc k₀ k₁,
      (∑ p ∈ (Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
        8 / Real.log (Y : ℝ) := by
    intro k hk
    have hk0 : k₀ ≤ k := (mem_Icc.mp hk).1
    have h2k_ge : (Y : ℝ) ^ (1 / 3 : ℝ) / 2 ≤ ((2 ^ k : ℕ) : ℝ) := by
      have hlt : lo < 2 ^ (k₀ + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) lo
      have hltR : (Y : ℝ) ^ (1 / 3 : ℝ) < (2 ^ (k₀ + 1) : ℝ) :=
        (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hlt)
      have hmono : (2 ^ k₀ : ℝ) ≤ (2 ^ k : ℝ) := by exact_mod_cast Nat.pow_le_pow_right (by norm_num) hk0
      have hpow : (2 ^ (k₀ + 1) : ℝ) = 2 * (2 ^ k₀ : ℝ) := by ring
      push_cast; linarith
    have hu : U₁ ≤ ((2 ^ k : ℕ) : ℝ) := by linarith
    have hlog2k : Real.log (Y : ℝ) / 4 ≤ Real.log ((2 ^ k : ℕ) : ℝ) := by
      have hY14 : (Y : ℝ) ^ (1 / 4 : ℝ) ≤ (Y : ℝ) ^ (1 / 3 : ℝ) / 2 := by
        have hY112 : (2 : ℝ) ≤ (Y : ℝ) ^ (1 / 12 : ℝ) := by
          have := Real.rpow_le_rpow (by positivity) hY_12 (by norm_num : (0 : ℝ) ≤ 1 / 12)
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at this
          norm_num at this; exact this
        have hmul : (Y : ℝ) ^ (1 / 4 : ℝ) * (Y : ℝ) ^ (1 / 12 : ℝ) = (Y : ℝ) ^ (1 / 3 : ℝ) := by
          rw [← Real.rpow_add hY_pos]; norm_num
        nlinarith [Real.rpow_nonneg hY_pos.le (1 / 4 : ℝ)]
      have h := Real.log_le_log (Real.rpow_pos_of_pos hY_pos _) (hY14.trans h2k_ge)
      rw [Real.log_rpow hY_pos] at h
      linarith
    have hlog_pos : 0 < Real.log ((2 ^ k : ℕ) : ℝ) := by linarith
    have hlo_w : ((2 ^ k : ℕ) : ℝ) / (Real.log ((2 ^ k : ℕ) : ℝ)) ^ 2 ≤ ((2 ^ k : ℕ) : ℝ) :=
      div_le_self (by positivity) (by nlinarith)
    have hcard := hpi ((2 ^ k : ℕ) : ℝ) ((2 ^ k : ℕ) : ℝ) hu hlo_w le_rfl
    have heq2 : ((2 ^ k : ℕ) : ℝ) + ((2 ^ k : ℕ) : ℝ) = ((2 ^ (k + 1) : ℕ) : ℝ) := by
      push_cast; ring
    rw [heq2, Nat.floor_natCast, Nat.floor_natCast] at hcard
    calc
      ∑ p ∈ (Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ)
        ≤ ∑ _p ∈ (Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime, (1 : ℝ) / ((2 ^ k : ℕ) : ℝ) :=
          sum_le_sum fun p hp => one_div_le_one_div_of_le (by positivity)
            (by exact_mod_cast (mem_Ioc.mp (mem_filter.mp hp).1).1.le)
      _ = (((Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime).card : ℝ) / ((2 ^ k : ℕ) : ℝ) := by
          simp [nsmul_eq_mul, div_eq_mul_inv]
      _ ≤ (2 * ((2 ^ k : ℕ) : ℝ) / Real.log ((2 ^ k : ℕ) : ℝ)) / ((2 ^ k : ℕ) : ℝ) := by gcongr
      _ = 2 / Real.log ((2 ^ k : ℕ) : ℝ) := by field_simp
      _ ≤ 2 / (Real.log (Y : ℝ) / 4) := div_le_div_of_nonneg_left (by norm_num) (by linarith) hlog2k
      _ = 8 / Real.log (Y : ℝ) := by ring
  have hk_card : ((Icc k₀ k₁).card : ℝ) ≤ 3 * Real.log (Y : ℝ) := by
    have hhi_le : hi ≤ Y := by
      refine Nat.floor_le_of_le ?_
      rw [mul_comm, ← le_div_iff₀ (by norm_num : (0 : ℝ) < 2), Real.sqrt_le_left (by positivity)]
      have : (1025 : ℝ) ≤ Y := by exact_mod_cast hY1025
      nlinarith
    have hk1_le : (k₁ : ℝ) ≤ 2 * Real.log (Y : ℝ) := by
      have hpow : (2 ^ k₁ : ℝ) ≤ (Y : ℝ) := by
        by_cases hhi0 : hi = 0
        · simp [k₁, hhi0]; linarith
        · exact_mod_cast (Nat.pow_log_le_self 2 hhi0).trans hhi_le
      have hlog := Real.log_le_log (by positivity) hpow
      rw [Real.log_pow] at hlog
      have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
        rw [show (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2)) by simp]
        refine Real.log_lt_log (Real.exp_pos _) ?_
        have := Real.exp_one_lt_d9
        have hsq : Real.exp (1 / 2) ^ 2 < 2 ^ 2 := by
          rw [← Real.exp_nat_mul]; norm_num; linarith
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      nlinarith
    have hcard_le : ((Icc k₀ k₁).card : ℝ) ≤ (k₁ : ℝ) + 1 := by
      rw [Nat.card_Icc]; exact_mod_cast (show k₁ + 1 - k₀ ≤ k₁ + 1 by omega)
    linarith
  calc
    ∑ p ∈ (Ioc lo hi).filter Nat.Prime, (1 : ℝ) / (p : ℝ)
      ≤ ∑ p ∈ (Icc k₀ k₁).biUnion (fun k => (Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime),
          (1 : ℝ) / (p : ℝ) := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ ∑ k ∈ Icc k₀ k₁, ∑ p ∈ (Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime,
          (1 : ℝ) / (p : ℝ) := sum_biUnion_le_of_nonneg _ _ _ (fun _ => by positivity)
    _ ≤ ∑ _k ∈ Icc k₀ k₁, (8 / Real.log (Y : ℝ)) := sum_le_sum hblock
    _ = ((Icc k₀ k₁).card : ℝ) * (8 / Real.log (Y : ℝ)) := by simp [nsmul_eq_mul]
    _ ≤ (3 * Real.log (Y : ℝ)) * (8 / Real.log (Y : ℝ)) := by gcongr
    _ = 24 := by field_simp; ring

private lemma card_isD_inner_le {M Y u w : ℕ} (hM : 20 ≤ M) {U₁ : ℝ} (hU₁ : 16 ≤ U₁)
    (hpi : ∀ u h : ℝ, U₁ ≤ u → u / (Real.log u) ^ 2 ≤ h → h ≤ u →
      (((Ioc ⌊u⌋₊ ⌊u + h⌋₊).filter Nat.Prime).card : ℝ) ≤ 2 * h / Real.log u)
    (hY1025 : 1025 ≤ Y) (hY_U : (12 * U₁) ^ 2 ≤ (Y : ℝ)) (hY_M2 : 100 * M * M ≤ Y)
    (hY_pos : (0 : ℝ) < Y) (hlog_M : 32 * (M : ℝ) ≤ (Real.log (Y : ℝ)) ^ 2)
    (hu : Y / 5 ≤ u) (huY : u ≤ Y) (hw : w ≤ 2 * (Y / M))
    {p₁ : ℕ} (hp₁ : p₁ ∈ (Ioc ⌊(Y : ℝ) ^ (1 / 3 : ℝ)⌋₊ ⌊2 * Real.sqrt (Y : ℝ)⌋₊).filter Nat.Prime) :
    (((Ioc (u / p₁) ((u + max w (Y / (2 * M))) / p₁)).filter Nat.Prime).card : ℝ) ≤
      16 * ((max w (Y / (2 * M)) : ℕ) : ℝ) / ((p₁ : ℝ) * Real.log (Y : ℝ)) := by
  set h : ℕ := max w (Y / (2 * M))
  have hlogY_pos : 0 < Real.log (Y : ℝ) := by
    have hsq : 32 * (20 : ℝ) ≤ (Real.log (Y : ℝ)) ^ 2 := by
      have : (20 : ℝ) ≤ M := by exact_mod_cast hM
      linarith
    by_contra hc; push Not at hc
    have hY1 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast (show 1 ≤ Y by omega)
    have hlog0 : Real.log (Y : ℝ) = 0 := le_antisymm hc (Real.log_nonneg hY1)
    rw [hlog0] at hsq; norm_num at hsq
  have hp1_pos : (0 : ℝ) < p₁ := by exact_mod_cast (mem_filter.mp hp₁).2.pos
  have hp1_hi : (p₁ : ℝ) ≤ 2 * Real.sqrt (Y : ℝ) :=
    (by exact_mod_cast (mem_Ioc.mp (mem_filter.mp hp₁).1).2 : (p₁ : ℝ) ≤ ⌊2 * Real.sqrt (Y : ℝ)⌋₊).trans
      (Nat.floor_le (by positivity))
  have huR : (Y : ℝ) / 5 - 1 ≤ (u : ℝ) := by
    have hqR : (Y : ℝ) ≤ 5 * ((Y / 5 : ℕ) : ℝ) + 4 := by exact_mod_cast (show Y ≤ 5 * (Y / 5) + 4 by omega)
    have hu' : ((Y / 5 : ℕ) : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
    linarith
  have hdiv_lo : (u : ℝ) / (p₁ : ℝ) - 1 ≤ ((u / p₁ : ℕ) : ℝ) := by
    have hq : u ≤ p₁ * (u / p₁) + p₁ := by
      have := Nat.div_add_mod u p₁; have := Nat.mod_lt u (mem_filter.mp hp₁).2.pos; omega
    have hqR : (u : ℝ) ≤ (p₁ : ℝ) * ((u / p₁ : ℕ) : ℝ) + (p₁ : ℝ) := by exact_mod_cast hq
    have hdiv : (u : ℝ) / (p₁ : ℝ) ≤ ((u / p₁ : ℕ) : ℝ) + 1 :=
      (div_le_iff₀ hp1_pos).mpr (by nlinarith)
    linarith
  have hu_div_ge : Real.sqrt (Y : ℝ) / 12 ≤ ((u / p₁ : ℕ) : ℝ) := by
    have hsq : Real.sqrt (Y : ℝ) * Real.sqrt (Y : ℝ) = (Y : ℝ) := Real.mul_self_sqrt hY_pos.le
    have hM2R : 100 * (M : ℝ) * (M : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY_M2
    have hM20R : (20 : ℝ) ≤ M := by exact_mod_cast hM
    have hY_big : (40000 : ℝ) ≤ (Y : ℝ) := by nlinarith
    have hsq_ge : (200 : ℝ) ≤ Real.sqrt (Y : ℝ) := by
      rw [Real.le_sqrt (by norm_num) hY_pos.le]; linarith
    have hrat' : Real.sqrt (Y : ℝ) / 12 + 1 ≤ (u : ℝ) / (p₁ : ℝ) := by
      rw [le_div_iff₀ hp1_pos]
      have h1 : (Real.sqrt (Y : ℝ) / 12 + 1) * (p₁ : ℝ) ≤
          (Real.sqrt (Y : ℝ) / 12 + 1) * (2 * Real.sqrt (Y : ℝ)) :=
        mul_le_mul_of_nonneg_left hp1_hi (by positivity)
      have h2 : (Real.sqrt (Y : ℝ) / 12 + 1) * (2 * Real.sqrt (Y : ℝ)) =
          (Y : ℝ) / 6 + 2 * Real.sqrt (Y : ℝ) := by nlinarith
      nlinarith
    linarith
  have hu_U : U₁ ≤ ((u / p₁ : ℕ) : ℝ) := by
    have : 12 * U₁ ≤ Real.sqrt (Y : ℝ) := by
      rw [Real.le_sqrt (by positivity) hY_pos.le]; exact hY_U
    linarith
  have hlog_div : Real.log (Y : ℝ) / 4 ≤ Real.log ((u / p₁ : ℕ) : ℝ) := by
    have hY14 : (Y : ℝ) ^ (1 / 4 : ℝ) ≤ Real.sqrt (Y : ℝ) / 12 := by
      have hsq : (Y : ℝ) ^ (1 / 4 : ℝ) * (Y : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt (Y : ℝ) := by
        rw [← Real.rpow_add hY_pos, Real.sqrt_eq_rpow]; norm_num
      have h12 : (12 : ℝ) ≤ (Y : ℝ) ^ (1 / 4 : ℝ) := by
        have h40000 : (40000 : ℝ) ≤ (Y : ℝ) := by
          have hM2R : 100 * (M : ℝ) * (M : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY_M2
          have hM20R : (20 : ℝ) ≤ M := by exact_mod_cast hM
          nlinarith
        have h1 := Real.rpow_le_rpow (by positivity) h40000 (by norm_num : (0 : ℝ) ≤ 1 / 4)
        have h2 : (12 : ℝ) ≤ (40000 : ℝ) ^ (1 / 4 : ℝ) := by
          rw [show (12 : ℝ) = ((12 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num]
          exact Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
        linarith
      nlinarith [Real.rpow_nonneg hY_pos.le (1 / 4 : ℝ)]
    have h1 := Real.log_le_log (Real.rpow_pos_of_pos hY_pos _) (hY14.trans hu_div_ge)
    rw [Real.log_rpow hY_pos] at h1
    linarith
  have hlog_div_pos : 0 < Real.log ((u / p₁ : ℕ) : ℝ) := by linarith
  have hh_ge : (Y : ℝ) / (2 * (M : ℝ)) - 1 ≤ (h : ℝ) := by
    have h1 : ((Y / (2 * M) : ℕ) : ℝ) ≤ (h : ℝ) := by exact_mod_cast le_max_right w (Y / (2 * M))
    have hq : Y ≤ (2 * M) * (Y / (2 * M)) + (2 * M) := by
      have := Nat.div_add_mod Y (2 * M); have := Nat.mod_lt Y (by omega : 0 < 2 * M); omega
    have hqR : (Y : ℝ) ≤ (2 * (M : ℝ)) * ((Y / (2 * M) : ℕ) : ℝ) + (2 * (M : ℝ)) := by exact_mod_cast hq
    have h2 : (Y : ℝ) / (2 * (M : ℝ)) ≤ ((Y / (2 * M) : ℕ) : ℝ) + 1 := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * M)]; nlinarith
    linarith
  have hh_le : (h : ℝ) ≤ 2 * (Y : ℝ) / (M : ℝ) := by
    have hdiv_le : Y / (2 * M) ≤ Y / M := Nat.div_le_div_left (by omega : M ≤ 2 * M) (by omega : 0 < M)
    have hle_N : h ≤ 2 * (Y / M) := max_le hw (by omega)
    have h1 : (h : ℝ) ≤ 2 * ((Y / M : ℕ) : ℝ) := by exact_mod_cast hle_N
    have h2 : ((Y / M : ℕ) : ℝ) ≤ (Y : ℝ) / (M : ℝ) := Nat.cast_div_le (α := ℝ)
    linarith [show 2 * ((Y : ℝ) / (M : ℝ)) = 2 * (Y : ℝ) / (M : ℝ) by ring]
  have hsub_hi : (u + h) / p₁ ≤ u / p₁ + ⌈(h : ℝ) / (p₁ : ℝ)⌉₊ := by
    have hp1p : 0 < p₁ := (mem_filter.mp hp₁).2.pos
    refine (Nat.div_le_iff_le_mul_add_pred hp1p).mpr ?_
    have hmod := Nat.div_add_mod u p₁
    have hlt := Nat.mod_lt u hp1p
    have hceil : (h : ℝ) ≤ (p₁ : ℝ) * (⌈(h : ℝ) / (p₁ : ℝ)⌉₊ : ℝ) := by
      have := Nat.le_ceil ((h : ℝ) / (p₁ : ℝ))
      rwa [div_le_iff₀ hp1_pos, mul_comm] at this
    have hceilN : h ≤ p₁ * ⌈(h : ℝ) / (p₁ : ℝ)⌉₊ := by exact_mod_cast hceil
    calc u + h = p₁ * (u / p₁) + u % p₁ + h := by omega
      _ ≤ p₁ * (u / p₁) + u % p₁ + p₁ * ⌈(h : ℝ) / (p₁ : ℝ)⌉₊ := Nat.add_le_add_left hceilN _
      _ = p₁ * (u / p₁ + ⌈(h : ℝ) / (p₁ : ℝ)⌉₊) + u % p₁ := by ring
      _ ≤ p₁ * (u / p₁ + ⌈(h : ℝ) / (p₁ : ℝ)⌉₊) + (p₁ - 1) := Nat.add_le_add_left (by omega) _
  set step : ℝ := (h : ℝ) / (p₁ : ℝ) + 1
  have hstep_ge : ((u / p₁ : ℕ) : ℝ) / (Real.log ((u / p₁ : ℕ) : ℝ)) ^ 2 ≤ step := by
    have hu_le : ((u / p₁ : ℕ) : ℝ) ≤ (u : ℝ) / (p₁ : ℝ) := Nat.cast_div_le (α := ℝ)
    have hnum : (u : ℝ) / (Real.log ((u / p₁ : ℕ) : ℝ)) ^ 2 ≤ (Y : ℝ) / (2 * (M : ℝ)) := by
      have huYR : (u : ℝ) ≤ (Y : ℝ) := by exact_mod_cast huY
      have hden : 2 * (M : ℝ) ≤ (Real.log ((u / p₁ : ℕ) : ℝ)) ^ 2 := by
        have := pow_le_pow_left₀ (by linarith) hlog_div 2; linarith
      exact div_le_div₀ hY_pos.le huYR (by positivity) hden
    have hdiv_step : ((u : ℝ) / (p₁ : ℝ)) / (Real.log ((u / p₁ : ℕ) : ℝ)) ^ 2 ≤
        ((Y : ℝ) / (2 * (M : ℝ))) / (p₁ : ℝ) := by
      rw [div_right_comm]; exact div_le_div_of_nonneg_right hnum hp1_pos.le
    have hhp : ((Y : ℝ) / (2 * (M : ℝ))) / (p₁ : ℝ) ≤ step := by
      have h1 : ((Y : ℝ) / (2 * (M : ℝ))) / (p₁ : ℝ) ≤ ((h : ℝ) + 1) / (p₁ : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hp1_pos.le
      have h2 : 1 / (p₁ : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast (mem_filter.mp hp₁).2.pos) hp1_pos.le
      linarith [show ((h : ℝ) + 1) / (p₁ : ℝ) = (h : ℝ) / (p₁ : ℝ) + 1 / (p₁ : ℝ) by ring]
    exact (div_le_div_of_nonneg_right hu_le (by positivity)).trans (hdiv_step.trans hhp)
  have hstep_le : step ≤ ((u / p₁ : ℕ) : ℝ) := by
    have h1 : (h : ℝ) / (p₁ : ℝ) ≤ (2 * (Y : ℝ) / (M : ℝ)) / (p₁ : ℝ) :=
      div_le_div_of_nonneg_right hh_le hp1_pos.le
    have hdiff : 2 * (Y : ℝ) / (M : ℝ) + 2 * (p₁ : ℝ) ≤ (u : ℝ) := by
      have hM20 : (20 : ℝ) ≤ M := by exact_mod_cast hM
      have h2YM : 2 * (Y : ℝ) / (M : ℝ) ≤ (Y : ℝ) / 10 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have hmul := mul_le_mul_of_nonneg_left hM20 hY_pos.le
        linarith
      have hsqrt : 4 * Real.sqrt (Y : ℝ) ≤ (Y : ℝ) / 20 := by
        have hsq : Real.sqrt (Y : ℝ) * Real.sqrt (Y : ℝ) = (Y : ℝ) := Real.mul_self_sqrt hY_pos.le
        have hY6400 : (6400 : ℝ) ≤ (Y : ℝ) := by
          have h1 : 100 * 20 * 20 ≤ Y := le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left 100 hM) hM) hY_M2
          exact_mod_cast (show 6400 ≤ Y by omega)
        have h80 : (80 : ℝ) ≤ Real.sqrt (Y : ℝ) := by
          rw [Real.le_sqrt (by norm_num : (0 : ℝ) ≤ 80) hY_pos.le]
          exact (by norm_num : (80 : ℝ) ^ 2 = 6400).symm ▸ hY6400
        have hmul := (mul_le_mul_of_nonneg_right h80 (Real.sqrt_nonneg (Y : ℝ))).trans_eq hsq
        linarith
      have hY1025R : (1025 : ℝ) ≤ Y := by exact_mod_cast hY1025
      linarith
    have h3 : (2 * (Y : ℝ) / (M : ℝ)) / (p₁ : ℝ) + 2 ≤ (u : ℝ) / (p₁ : ℝ) := by
      have hd := div_le_div_of_nonneg_right hdiff hp1_pos.le
      rw [add_div, mul_div_cancel_right₀ 2 hp1_pos.ne'] at hd
      exact hd
    linarith
  have hfl_hi : (u + h) / p₁ ≤ ⌊((u / p₁ : ℕ) : ℝ) + step⌋₊ := by
    refine Nat.le_floor ?_
    have hceil : (⌈(h : ℝ) / (p₁ : ℝ)⌉₊ : ℝ) ≤ step := (Nat.ceil_lt_add_one (by positivity)).le
    have hsubR : (((u + h) / p₁ : ℕ) : ℝ) ≤ ((u / p₁ : ℕ) : ℝ) + (⌈(h : ℝ) / (p₁ : ℝ)⌉₊ : ℝ) := by
      exact_mod_cast hsub_hi
    linarith
  have hsub_I : Ioc (u / p₁) ((u + h) / p₁) ⊆
      Ioc ⌊((u / p₁ : ℕ) : ℝ)⌋₊ ⌊((u / p₁ : ℕ) : ℝ) + step⌋₊ := by
    intro x hx; rw [Nat.floor_natCast]
    exact mem_Ioc.mpr ⟨(mem_Ioc.mp hx).1, (mem_Ioc.mp hx).2.trans hfl_hi⟩
  have hcard := hpi ((u / p₁ : ℕ) : ℝ) step hu_U hstep_ge hstep_le
  have hmono : (((Ioc (u / p₁) ((u + h) / p₁)).filter Nat.Prime).card : ℝ) ≤
      2 * step / Real.log ((u / p₁ : ℕ) : ℝ) :=
    (by exact_mod_cast card_le_card (filter_subset_filter Nat.Prime hsub_I) : _ ≤ _).trans hcard
  have hstep_2 : step ≤ 2 * (h : ℝ) / (p₁ : ℝ) := by
    have hp1_le_h : (p₁ : ℝ) ≤ (h : ℝ) := by
      have hM2R : 100 * (M : ℝ) * (M : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY_M2
      have hM20R : (20 : ℝ) ≤ M := by exact_mod_cast hM
      have h10M : 10 * (M : ℝ) ≤ Real.sqrt (Y : ℝ) := by
        rw [Real.le_sqrt (by positivity) hY_pos.le]
        calc (10 * (M : ℝ)) ^ 2 = 100 * (M : ℝ) * (M : ℝ) := by ring
          _ ≤ (Y : ℝ) := hM2R
      have hsq : 10 * (M : ℝ) * Real.sqrt (Y : ℝ) ≤ (Y : ℝ) :=
        (mul_le_mul_of_nonneg_right h10M (Real.sqrt_nonneg (Y : ℝ))).trans_eq
          (Real.mul_self_sqrt hY_pos.le)
      have h1 : 2 * Real.sqrt (Y : ℝ) + 1 ≤ (Y : ℝ) / (2 * (M : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        have hsq32 : (32 : ℝ) ≤ Real.sqrt (Y : ℝ) := by
          rw [Real.le_sqrt (by norm_num) hY_pos.le]
          exact_mod_cast (show 1024 ≤ Y by omega)
        have h2M : 2 * (M : ℝ) ≤ 2 * (M : ℝ) * Real.sqrt (Y : ℝ) :=
          le_mul_of_one_le_right (by positivity) (by linarith)
        calc (2 * Real.sqrt (Y : ℝ) + 1) * (2 * (M : ℝ))
            = 4 * (M : ℝ) * Real.sqrt (Y : ℝ) + 2 * (M : ℝ) := by ring
          _ ≤ 4 * (M : ℝ) * Real.sqrt (Y : ℝ) + 2 * (M : ℝ) * Real.sqrt (Y : ℝ) := by linarith
          _ = 6 * (M : ℝ) * Real.sqrt (Y : ℝ) := by ring
          _ ≤ 10 * (M : ℝ) * Real.sqrt (Y : ℝ) := by
              have : 0 ≤ (M : ℝ) * Real.sqrt (Y : ℝ) := by positivity
              linarith
          _ ≤ (Y : ℝ) := hsq
      linarith
    have h1 : 1 ≤ (h : ℝ) / (p₁ : ℝ) := by
      rwa [le_div_iff₀ hp1_pos, one_mul]
    linarith [show 2 * (h : ℝ) / (p₁ : ℝ) = (h : ℝ) / (p₁ : ℝ) + (h : ℝ) / (p₁ : ℝ) by ring]
  calc
    (((Ioc (u / p₁) ((u + h) / p₁)).filter Nat.Prime).card : ℝ)
      ≤ 2 * step / Real.log ((u / p₁ : ℕ) : ℝ) := hmono
    _ ≤ 2 * (2 * (h : ℝ) / (p₁ : ℝ)) / (Real.log (Y : ℝ) / 4) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hstep_2 (by norm_num)) (by linarith) hlog_div
    _ = 16 * (h : ℝ) / ((p₁ : ℝ) * Real.log (Y : ℝ)) := by ring

lemma card_isD_interval_le (M : ℕ) (hM : 20 ≤ M) :
    ∃ Y₀ : ℕ, 1025 ≤ Y₀ ∧ ∀ Y u w : ℕ, Y₀ ≤ Y →
      Y / 5 ≤ u → u ≤ Y → w ≤ 2 * (Y / M) →
      (((Ioc u (u + w)).filter (isD Y)).card : ℝ) ≤
        384 * ((max w (Y / (2 * M)) : ℕ) : ℝ) / Real.log (Y : ℝ) := by
  obtain ⟨U₁, hU₁, hpi⟩ := prime_interval_le
  obtain ⟨Y₁, hY₁, hband⟩ := sum_inv_primes_band_le
  let Y₀ : ℕ := max 1025 (max Y₁ (max ⌈(12 * U₁) ^ 2⌉₊ (max ⌈Real.exp 16⌉₊
    (max (100 * M * M) ⌈Real.exp (Real.sqrt (32 * M))⌉₊))))
  refine ⟨Y₀, le_max_left _ _, ?_⟩
  intro Y u w hY hu huY hw
  have hY1025 : 1025 ≤ Y := (le_max_left _ _).trans hY
  have hY_Y₁ : Y₁ ≤ Y := ((le_max_left _ _).trans (le_max_right _ _)).trans hY
  have hY_U : (12 * U₁) ^ 2 ≤ (Y : ℝ) := (Nat.le_ceil _).trans (by
    exact_mod_cast (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hY)
  have hY_e : Real.exp 16 ≤ (Y : ℝ) := (Nat.le_ceil _).trans (by
    exact_mod_cast ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hY)
  have hY_M2 : 100 * M * M ≤ Y :=
    (((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hY
  have hY_logM : Real.exp (Real.sqrt (32 * (M : ℝ))) ≤ (Y : ℝ) := (Nat.le_ceil _).trans (by
    exact_mod_cast (((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hY)
  have hY_pos : (0 : ℝ) < Y := by positivity
  have hlogY : 16 ≤ Real.log (Y : ℝ) := (Real.le_log_iff_exp_le hY_pos).mpr hY_e
  have hlog_M : 32 * (M : ℝ) ≤ (Real.log (Y : ℝ)) ^ 2 := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) ((Real.le_log_iff_exp_le hY_pos).mpr hY_logM) 2
    rwa [Real.sq_sqrt (by positivity)] at this
  set h : ℕ := max w (Y / (2 * M))
  set P₁ : Finset ℕ := (Ioc ⌊(Y : ℝ) ^ (1 / 3 : ℝ)⌋₊ ⌊2 * Real.sqrt (Y : ℝ)⌋₊).filter Nat.Prime
  have hsub : (Ioc u (u + w)).filter (isD Y) ⊆
      P₁.biUnion (fun p₁ => ((Ioc (u / p₁) ((u + h) / p₁)).filter Nat.Prime).image (fun p₂ => p₁ * p₂)) := by
    intro x hx
    rcases mem_filter.mp hx with ⟨hxI, p₁, p₂, hp₁, hp₂, hp1Y, hp12, rfl⟩
    have hxlo : u < p₁ * p₂ := (mem_Ioc.mp hxI).1
    have hxhi : p₁ * p₂ ≤ u + w := (mem_Ioc.mp hxI).2
    have hwh : w ≤ h := le_max_left _ _
    have hp1_lo : ⌊(Y : ℝ) ^ (1 / 3 : ℝ)⌋₊ < p₁ := by
      refine (Nat.floor_lt (by positivity)).mpr ?_
      have h1 : ((Y : ℝ) ^ (1 / 3 : ℝ)) ^ 3 < (p₁ : ℝ) ^ 3 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hY_pos.le,
          show (1 / 3 : ℝ) * (3 : ℕ) = 1 by norm_num, Real.rpow_one]
        exact_mod_cast hp1Y
      by_contra hcon; push Not at hcon
      linarith [pow_le_pow_left₀ (by positivity) hcon 3]
    have hp1_hi : p₁ ≤ ⌊2 * Real.sqrt (Y : ℝ)⌋₊ := by
      refine Nat.le_floor ?_
      have hsq : p₁ * p₁ ≤ 2 * Y := by
        have : p₁ * p₁ ≤ p₁ * p₂ := Nat.mul_le_mul_left p₁ hp12.le
        have : w ≤ Y := by
          have : Y / M ≤ Y / 2 := Nat.div_le_div_left (by omega) (by omega)
          omega
        omega
      have hsqR : (p₁ : ℝ) ^ 2 ≤ (2 * Real.sqrt (Y : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hY_pos.le]
        have : ((p₁ * p₁ : ℕ) : ℝ) ≤ 2 * (Y : ℝ) := by exact_mod_cast hsq
        push_cast at this
        nlinarith
      nlinarith [Real.sqrt_nonneg (Y : ℝ)]
    have hp2_lo : u / p₁ < p₂ := (Nat.div_lt_iff_lt_mul hp₁.pos).mpr (by rw [Nat.mul_comm]; exact hxlo)
    have hp2_hi : p₂ ≤ (u + h) / p₁ := (Nat.le_div_iff_mul_le hp₁.pos).mpr (by rw [Nat.mul_comm]; omega)
    exact mem_biUnion.mpr ⟨p₁, mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp1_lo, hp1_hi⟩, hp₁⟩,
      mem_image.mpr ⟨p₂, mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp2_lo, hp2_hi⟩, hp₂⟩, rfl⟩⟩
  have hinner : ∀ p₁ ∈ P₁,
      (((Ioc (u / p₁) ((u + h) / p₁)).filter Nat.Prime).card : ℝ) ≤
        16 * (h : ℝ) / ((p₁ : ℝ) * Real.log (Y : ℝ)) :=
    fun _ hp₁ => card_isD_inner_le hM hU₁ hpi hY1025 hY_U hY_M2 hY_pos hlog_M hu huY hw hp₁
  calc
    (((Ioc u (u + w)).filter (isD Y)).card : ℝ)
      ≤ ((P₁.biUnion (fun p₁ => ((Ioc (u / p₁) ((u + h) / p₁)).filter Nat.Prime).image (fun p₂ => p₁ * p₂))).card : ℝ) := by
          exact_mod_cast card_le_card hsub
    _ ≤ ∑ p₁ ∈ P₁, ((((Ioc (u / p₁) ((u + h) / p₁)).filter Nat.Prime).image (fun p₂ => p₁ * p₂)).card : ℝ) := by
          exact_mod_cast card_biUnion_le
    _ ≤ ∑ p₁ ∈ P₁, (((Ioc (u / p₁) ((u + h) / p₁)).filter Nat.Prime).card : ℝ) :=
          sum_le_sum fun p₁ _ => by exact_mod_cast card_image_le
    _ ≤ ∑ p₁ ∈ P₁, 16 * (h : ℝ) / ((p₁ : ℝ) * Real.log (Y : ℝ)) := sum_le_sum hinner
    _ = (16 * (h : ℝ) / Real.log (Y : ℝ)) * ∑ p₁ ∈ P₁, (1 : ℝ) / (p₁ : ℝ) := by
          rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    _ ≤ (16 * (h : ℝ) / Real.log (Y : ℝ)) * 24 := by gcongr; exact hband Y hY_Y₁
    _ = 384 * (h : ℝ) / Real.log (Y : ℝ) := by ring

lemma rpow_third_mul_step {Y M : ℕ} (hM : 1 ≤ M) :
    ((Y + Y / M : ℕ) : ℝ) ^ (1 / 3 : ℝ) ≤ (Y : ℝ) ^ (1 / 3 : ℝ) * (1 + 1 / (M : ℝ)) := by
  have hY0 : (0 : ℝ) ≤ Y := by positivity
  have hM0 : (0 : ℝ) < M := by positivity
  have hle : ((Y + Y / M : ℕ) : ℝ) ≤ (Y : ℝ) * (1 + 1 / (M : ℝ)) ^ 3 := by
    have hdiv : ((Y / M : ℕ) : ℝ) ≤ (Y : ℝ) / (M : ℝ) := Nat.cast_div_le (α := ℝ)
    push_cast
    have hexp : (1 + 1 / (M : ℝ)) ^ 3 = 1 + 3 / (M : ℝ) + 3 / (M : ℝ) ^ 2 + 1 / (M : ℝ) ^ 3 := by ring
    rw [hexp]
    have h1 : (Y : ℝ) / (M : ℝ) ≤ 3 * (Y : ℝ) / (M : ℝ) := by
      have : 0 ≤ (Y : ℝ) / (M : ℝ) := by positivity
      linarith [show 3 * (Y : ℝ) / (M : ℝ) = 3 * ((Y : ℝ) / (M : ℝ)) by ring]
    have h2 : 0 ≤ (Y : ℝ) * (3 / (M : ℝ) ^ 2 + 1 / (M : ℝ) ^ 3) := by positivity
    linarith [show (Y : ℝ) * (1 + 3 / (M : ℝ) + 3 / (M : ℝ) ^ 2 + 1 / (M : ℝ) ^ 3) =
      (Y : ℝ) + 3 * (Y : ℝ) / (M : ℝ) + (Y : ℝ) * (3 / (M : ℝ) ^ 2 + 1 / (M : ℝ) ^ 3) by ring]
  have h := Real.rpow_le_rpow (by positivity) hle (by norm_num : (0 : ℝ) ≤ 1 / 3)
  rw [Real.mul_rpow hY0 (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
    show ((3 : ℕ) : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one] at h
  exact h

lemma rpow_two_fifths_mul_step {Y M : ℕ} (hM : 1 ≤ M) :
    ((Y + Y / M : ℕ) : ℝ) ^ (2 / 5 : ℝ) ≤ (Y : ℝ) ^ (2 / 5 : ℝ) * (1 + 1 / (M : ℝ)) := by
  have hY0 : (0 : ℝ) ≤ Y := by positivity
  have hM0 : (0 : ℝ) < M := by positivity
  have hle : ((Y + Y / M : ℕ) : ℝ) ^ 2 ≤ (Y : ℝ) ^ 2 * (1 + 1 / (M : ℝ)) ^ 5 := by
    have hdiv : ((Y / M : ℕ) : ℝ) ≤ (Y : ℝ) / (M : ℝ) := Nat.cast_div_le (α := ℝ)
    push_cast
    have hsq : ((Y : ℝ) + ((Y / M : ℕ) : ℝ)) ^ 2 ≤ (Y : ℝ) ^ 2 * (1 + 1 / (M : ℝ)) ^ 2 := by
      have : (Y : ℝ) + ((Y / M : ℕ) : ℝ) ≤ (Y : ℝ) * (1 + 1 / (M : ℝ)) := by
        linarith [show (Y : ℝ) * (1 + 1 / (M : ℝ)) = (Y : ℝ) + (Y : ℝ) / (M : ℝ) by ring]
      simpa [mul_pow] using pow_le_pow_left₀ (by positivity) this 2
    have hpow : (1 + 1 / (M : ℝ)) ^ 2 ≤ (1 + 1 / (M : ℝ)) ^ 5 :=
      pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) (by norm_num)
    exact hsq.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
  have h := Real.rpow_le_rpow (by positivity) hle (by norm_num : (0 : ℝ) ≤ 1 / 5)
  rw [← Real.rpow_natCast ((Y + Y / M : ℕ) : ℝ) 2, ← Real.rpow_mul (by positivity),
    show ((2 : ℕ) : ℝ) * (1 / 5 : ℝ) = 2 / 5 by norm_num,
    Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast (Y : ℝ) 2, ← Real.rpow_mul hY0,
    show ((2 : ℕ) : ℝ) * (1 / 5 : ℝ) = 2 / 5 by norm_num,
    ← Real.rpow_natCast (1 + 1 / (M : ℝ)) 5, ← Real.rpow_mul (by positivity),
    show ((5 : ℕ) : ℝ) * (1 / 5 : ℝ) = 1 by norm_num, Real.rpow_one] at h
  exact h

lemma rough_nonprime_decomp {Y n x : ℕ}
    (_hY : 8 ≤ Y) (hYn : Y ≤ n) (hx_ge2 : 2 ≤ x) (hx_lt : x < Y)
    (hrough : ∀ p ∈ Icc 2 n, p.Prime → p ^ 3 ≤ n → ¬ p ∣ x)
    (hnp : ¬ x.Prime) (hnsq : ¬ ∃ p : ℕ, p.Prime ∧ x = p * p) :
    isD Y x := by
  set p₁ := x.minFac
  have hp₁ : p₁.Prime := Nat.minFac_prime (by omega)
  have hdvd : p₁ ∣ x := Nat.minFac_dvd x
  have hp₁_le : p₁ ≤ n := (Nat.le_of_dvd (by omega) hdvd).trans (by omega)
  have hp₁_gt : Y < p₁ ^ 3 := by
    by_contra hle; push Not at hle
    exact hrough p₁ (mem_Icc.mpr ⟨hp₁.two_le, hp₁_le⟩) hp₁ (hle.trans hYn) hdvd
  set p₂ := x / p₁
  have hx_eq : x = p₁ * p₂ := (Nat.mul_div_cancel' hdvd).symm
  have hp₂_ge : p₁ ≤ p₂ := by
    have hsq : p₁ ^ 2 ≤ x := Nat.minFac_sq_le_self (by omega) hnp
    rw [sq, hx_eq] at hsq
    exact Nat.le_of_mul_le_mul_left hsq hp₁.pos
  have hp₂_ne : p₁ ≠ p₂ := fun heq => hnsq ⟨p₁, hp₁, by rw [hx_eq, heq]⟩
  have hp₂_gt : p₁ < p₂ := lt_of_le_of_ne hp₂_ge hp₂_ne
  have hp₂_ge2 : 2 ≤ p₂ := by have := hp₁.two_le; omega
  have hp₂_prime : p₂.Prime := by
    by_contra hnp2
    have hq_ge : p₁ ≤ p₂.minFac :=
      Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega)).two_le
        ((Nat.minFac_dvd p₂).trans (by rw [hx_eq]; exact dvd_mul_left p₂ p₁))
    have hq_sq : p₂.minFac ^ 2 ≤ p₂ := Nat.minFac_sq_le_self (by omega) hnp2
    have hcube : p₁ ^ 3 ≤ x := by
      rw [hx_eq]
      calc
        p₁ ^ 3 = p₁ * p₁ ^ 2 := by ring
        _ ≤ p₁ * p₂.minFac ^ 2 := Nat.mul_le_mul_left p₁ (Nat.pow_le_pow_left hq_ge 2)
        _ ≤ p₁ * p₂ := Nat.mul_le_mul_left p₁ hq_sq
    omega
  exact ⟨p₁, p₂, hp₁, hp₂_prime, hp₁_gt, hp₂_gt, hx_eq⟩

lemma bad_count_div_le {Y s : ℕ} (_hY : 16 ≤ Y) (_hs : s ≤ Y)
    (P : Finset ℕ) (hP : ∀ p ∈ P, 0 < p) (_hPcard : (P.card : ℝ) ≤ (Y : ℝ))
    (Qcard_bound : (((Ioc (Y / 2) Y).filter Nat.Prime).card : ℝ) ≤ 4 * (Y : ℝ) / Real.log (Y : ℝ)) :
    (∑ n ∈ (Ico Y (Y + s)).filter Even,
      ∑ q ∈ (Ioc (Y / 2) Y).filter Nat.Prime,
        if ∃ p ∈ P, p ∣ n - q then (1 : ℝ) else 0) ≤
      (4 * (Y : ℝ) / Real.log (Y : ℝ)) *
        ((s : ℝ) * (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) + (P.card : ℝ)) := by
  have h1 : ∀ n ∈ (Ico Y (Y + s)).filter Even, ∀ q ∈ (Ioc (Y / 2) Y).filter Nat.Prime,
      (if ∃ p ∈ P, p ∣ n - q then (1 : ℝ) else 0) ≤
        ∑ p ∈ P, if p ∣ n - q then (1 : ℝ) else 0 := by
    intro n _ q _
    by_cases h : ∃ p ∈ P, p ∣ n - q
    · rcases h with ⟨p, hp, hdiv⟩
      have hex : ∃ p ∈ P, p ∣ n - q := ⟨p, hp, hdiv⟩
      simp only [hex, ite_true]
      exact le_trans (by simp [hdiv]) (single_le_sum (fun _ _ => by split_ifs <;> norm_num) hp)
    · simp only [h, ite_false]; exact sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have hmod_cnt : ∀ q p : ℕ, q ≤ Y → 0 < p →
      (((Ico Y (Y + s)).filter (fun n => p ∣ n - q)).card : ℝ) ≤ (s : ℝ) / (p : ℝ) + 1 := by
    intro q p hqY hp
    have hq_sub : (Ico Y (Y + s)).filter (fun n => p ∣ n - q) ⊆
        (range (s / p + 1)).image (fun k => Y + (p - (Y - q) % p) % p + k * p) := by
      intro n hn
      rcases mem_filter.mp hn with ⟨hnI, hdiv⟩
      have hnlo : Y ≤ n := (mem_Ico.mp hnI).1
      have hnhi : n < Y + s := (mem_Ico.mp hnI).2
      have hmod : (n - q) % p = 0 := Nat.mod_eq_zero_of_dvd hdiv
      set r := (p - (Y - q) % p) % p
      have hle' : Y + r ≤ n := by
        by_contra hlt; push Not at hlt
        have heq_nq : (Y - q) + (n - Y) = n - q := by omega
        have h1 : n - Y < r := by omega
        have hltm := Nat.mod_lt (Y - q) hp
        by_cases hz : (Y - q) % p = 0
        · simp [r, hz] at h1
        · have hr_eq : r = p - (Y - q) % p := Nat.mod_eq_of_lt (by omega)
          have hmod_eq : (n - q) % p = (Y - q) % p + (n - Y) := by
            rw [← heq_nq, Nat.add_mod, Nat.mod_eq_of_lt (by omega : n - Y < p)]
            exact Nat.mod_eq_of_lt (by omega)
          omega
      have heq_nq : n - q = (n - (Y + r)) + ((Y - q) + r) := by omega
      have hr : p ∣ (Y - q) + r := by
        rw [Nat.dvd_iff_mod_eq_zero]
        dsimp only [r]
        have hltm := Nat.mod_lt (Y - q) hp
        by_cases hz : (Y - q) % p = 0
        · simp [hz]
        · rw [Nat.mod_eq_of_lt (by omega : p - (Y - q) % p < p)]
          rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : p - (Y - q) % p < p),
            Nat.add_sub_cancel' hltm.le, Nat.mod_self]
      have hdv : p ∣ n - (Y + r) := (Nat.dvd_add_left hr).mp (heq_nq ▸ hdiv)
      refine mem_image.mpr ⟨(n - (Y + r)) / p, mem_range.mpr ?_, ?_⟩
      · have : (n - (Y + r)) / p ≤ s / p := Nat.div_le_div_right (by omega)
        omega
      · have hmc := Nat.mul_div_cancel' hdv
        rw [Nat.mul_comm] at hmc; omega
    calc
      (((Ico Y (Y + s)).filter (fun n => p ∣ n - q)).card : ℝ)
        ≤ (((range (s / p + 1)).image (fun k => Y + (p - (Y - q) % p) % p + k * p)).card : ℝ) := by
            exact_mod_cast card_le_card hq_sub
      _ ≤ ((range (s / p + 1)).card : ℝ) := by exact_mod_cast card_image_le
      _ = ((s / p : ℕ) : ℝ) + 1 := by simp
      _ ≤ (s : ℝ) / (p : ℝ) + 1 := by gcongr; exact Nat.cast_div_le (α := ℝ)
  calc
    ∑ n ∈ (Ico Y (Y + s)).filter Even, ∑ q ∈ (Ioc (Y / 2) Y).filter Nat.Prime,
        (if ∃ p ∈ P, p ∣ n - q then (1 : ℝ) else 0)
      ≤ ∑ n ∈ Ico Y (Y + s), ∑ q ∈ (Ioc (Y / 2) Y).filter Nat.Prime,
          ∑ p ∈ P, (if p ∣ n - q then (1 : ℝ) else 0) :=
        (sum_le_sum fun n hn => sum_le_sum fun q hq => h1 n hn q hq).trans
          (sum_le_sum_of_subset_of_nonneg (filter_subset Even _)
            (fun _ _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> norm_num))
    _ = ∑ q ∈ (Ioc (Y / 2) Y).filter Nat.Prime, ∑ p ∈ P,
          ∑ n ∈ Ico Y (Y + s), (if p ∣ n - q then (1 : ℝ) else 0) := by
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ ∑ q ∈ (Ioc (Y / 2) Y).filter Nat.Prime, ∑ p ∈ P, ((s : ℝ) / (p : ℝ) + 1) := by
        refine sum_le_sum fun q hq => sum_le_sum fun p hp => ?_
        rw [sum_boole]
        exact hmod_cnt q p (mem_Ioc.mp (mem_filter.mp hq).1).2 (hP p hp)
    _ = (((Ioc (Y / 2) Y).filter Nat.Prime).card : ℝ) *
          ((s : ℝ) * (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) + (P.card : ℝ)) := by
        rw [sum_const, nsmul_eq_mul]
        congr 1
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, mul_sum]
        congr 1
        exact sum_congr rfl fun _ _ => by ring
    _ ≤ (4 * (Y : ℝ) / Real.log (Y : ℝ)) *
          ((s : ℝ) * (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) + (P.card : ℝ)) := by gcongr


end
end Pf10
