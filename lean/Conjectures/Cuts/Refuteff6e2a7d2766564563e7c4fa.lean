import Mathlib
import Conjectures.Goldbach.FrontierSqrtModulusArcBand
import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.Resolution

/-
Five-power theorem and proof due to Andrew D. Droll and contributors. Copyright 2026 the authors of goldbach-frontier.
Source https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/tree/c4d6a49c122f7540282d9234887f505c7c3e7476
Apache License, Version 2.0. See https://www.apache.org/licenses/LICENSE-2.0
Upstream notices https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/c4d6a49c122f7540282d9234887f505c7c3e7476/NOTICE
Adaptations here cover version 4.36.0, real progression endpoints, the character estimate from short intervals, and the six-to-five implication.
The short-interval result is due to the FrontierSqrtModulusArcBand contributors in CGandGameEngineLearner/goldbach-proofs.
Dirichlet GRH is provided by Levent Alpöge and Claude, with the formalization from grh-lean.
-/
/- Adapted for GN06 from Conjectures.Cuts.Taskd7633dd858178f9bdbc49612 at
CGandGameEngineLearner/goldbach-proofs, commit 278b03065f510448fd7f85177b9ff8d00fc45508.
The sections at lines 14–29, 18606–18919 and 18941–18990 supply the character estimate.
We close the first section, rename its namespaces and simplify one tactic sequence. -/

section

namespace GN06Twist

open Finset
open scoped Classical

set_option maxHeartbeats 4000000 in
noncomputable def e (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * x * Complex.I)

set_option maxHeartbeats 4000000 in
noncomputable def expSum (f : ℕ → ℂ) (N : ℕ) (α : ℝ) : ℂ :=
  ∑ m ∈ Icc 1 N, f m * e (m * α)

set_option maxHeartbeats 4000000 in
noncomputable def vM (m : ℕ) : ℂ := ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)

end GN06Twist
end

section

namespace GN06ShortWindow
open Finset GoldbachWindow
open scoped Classical

set_option maxHeartbeats 4000000 in
theorem box_lower {h : ℕ} {t : ℝ} (ht : 6 * (h : ℝ) * |t| ≤ 1) :
    (h : ℝ) / 2 ≤ ‖poly h (fun _ => 1) t‖ := by
  apply le_trans _ (Complex.re_le_norm _)
  unfold poly
  simp only [one_mul, Complex.re_sum, GoldbachFourthMoment.phase, Complex.exp_ofReal_mul_I_re]
  calc
    _ = ∑ _ ∈ range h, (1 / 2 : ℝ) := by rw [Finset.sum_const, card_range, nsmul_eq_mul]; ring
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j hj
      have hjh : (j : ℝ) ≤ h := by exact_mod_cast (mem_range.mp hj).le
      have hfac := mul_le_mul_of_nonneg_right hjh (abs_nonneg t)
      have hangle : |2 * Real.pi * ((j : ℝ) * t)| ≤ Real.pi / 3 := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi), abs_mul,
          abs_of_nonneg (Nat.cast_nonneg j : 0 ≤ (j : ℝ))]
        calc
          _ ≤ (2 * Real.pi) * ((h : ℝ) * |t|) := mul_le_mul_of_nonneg_left hfac (by positivity)
          _ ≤ _ := by
            have h' : (h : ℝ) * |t| ≤ 1 / 6 := by linarith only [ht]
            have h'' := mul_le_mul_of_nonneg_left h' (show 0 ≤ 2 * Real.pi by positivity)
            linarith only [h'']
      rw [← Real.cos_pi_div_three, ← Real.cos_abs (2 * Real.pi * ((j : ℝ) * t))]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hangle

set_option maxHeartbeats 4000000 in
theorem poly_sq (a : ℕ → ℂ) (n : ℕ) (t : ℝ) :
    ‖poly n a t‖ ^ 2 ≤ (n : ℝ) * ∑ j ∈ range n, ‖a j‖ ^ 2 := by
  have h : ‖poly n a t‖ ≤ ∑ j ∈ range n, ‖a j‖ := by
    unfold poly
    refine (norm_sum_le _ _).trans_eq ?_
    apply sum_congr rfl
    intro j _
    simp [GoldbachFourthMoment.phase, Complex.norm_exp]
  have hc := sum_mul_sq_le_sq_mul_sq (range n) (fun _ : ℕ => (1 : ℝ)) (fun j => ‖a j‖)
  simpa using (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (by simpa using hc :
    (∑ j ∈ range n, ‖a j‖) ^ 2 ≤ (n : ℝ) * ∑ j ∈ range n, ‖a j‖ ^ 2)

set_option maxHeartbeats 4000000 in
theorem choose_length {n : ℕ} (hn : 2 ≤ n) (t : ℝ) :
    ∃ h : ℕ, 1 ≤ h ∧ h ≤ n ∧ (h = 1 ∨ 6 * (h : ℝ) * |t| ≤ 1) ∧
      (n : ℝ) ≤ 16 * (h : ℝ) * (1 + (n : ℝ) * |t|) := by
  let T : ℝ := 1 + (n : ℝ) * |t|
  have hT : 1 ≤ T := le_add_of_nonneg_right (by positivity)
  have hT0 : 0 < T := zero_lt_one.trans_le hT
  let r : ℝ := n / (8 * T)
  let k := ⌊r⌋₊
  let h := max 1 k
  have hk : (k : ℝ) ≤ r := Nat.floor_le (by dsimp [r]; positivity)
  have hrn : r ≤ n := by
    apply div_le_self (Nat.cast_nonneg _) (by linarith)
  have hkn : k ≤ n := by exact_mod_cast hk.trans hrn
  have h1 : 1 ≤ h := le_max_left _ _
  have hhk : k ≤ h := le_max_right _ _
  have hh : h ≤ n := max_le (by omega) hkn
  have hf : r < (h : ℝ) + 1 :=
    (Nat.lt_floor_add_one r).trans_le (add_le_add (Nat.cast_le.mpr hhk) le_rfl)
  have h1r : (1 : ℝ) ≤ h := by exact_mod_cast h1
  refine ⟨h, h1, hh, ?_, ?_⟩
  · by_cases Hone : h = 1
    · exact Or.inl Hone
    · right
      have hkeq : h = k := max_eq_right (by omega)
      have hb : (h : ℝ) * (8 * T) ≤ n :=
        (le_div_iff₀ (by positivity)).mp (by simpa only [hkeq] using hk)
      have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hnt : 0 ≤ (h : ℝ) * |t| := by positivity
      dsimp only [T] at hb
      have hm : 8 * (h : ℝ) * |t| * (n : ℝ) ≤ n := by
        nlinarith only [hb, Nat.cast_nonneg (α := ℝ) h]
      exact (by nlinarith only [(le_of_mul_le_mul_right (by simpa using hm : 8 * (h : ℝ) * |t| * (n : ℝ) ≤ 1 * n) hnpos), hnt])
  · have hr : r ≤ 2 * (h : ℝ) := by linarith
    have hm := (div_le_iff₀ (by positivity : 0 < 8 * T)).mp hr
    change (n : ℝ) ≤ 16 * (h : ℝ) * T
    linarith only [hm]

set_option maxHeartbeats 4000000 in
theorem window_algebra {u n h t l C : ℝ} (hu : 0 ≤ u) (hn : 0 ≤ n) (hh : 0 < h)
    (ht : 0 ≤ t) (hC : 0 ≤ C) (hscale : n ≤ 16 * h * t)
    (hq : u ^ 2 * (h / 2) ^ 2 ≤ (3 * n) * (C * n * h * l ^ 4)) :
    u ≤ Real.sqrt (192 * C) * Real.sqrt n * Real.sqrt t * l ^ 2 := by
  have h1 : u ^ 2 * h ≤ 12 * C * n ^ 2 * l ^ 4 := by
    apply le_of_mul_le_mul_right _ hh
    nlinarith only [hq]
  have h2 : u ^ 2 ≤ 192 * C * n * t * l ^ 4 := by
    apply le_of_mul_le_mul_right _ hh
    calc
      u ^ 2 * h ≤ 12 * C * n ^ 2 * l ^ 4 := h1
      _ = (12 * C * n * l ^ 4) * n := by ring
      _ ≤ (12 * C * n * l ^ 4) * (16 * h * t) :=
        mul_le_mul_of_nonneg_left hscale (by positivity)
      _ = _ := by ring
  apply (sq_le_sq₀ hu (by positivity)).mp
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 192 * C),
    Real.sq_sqrt hn, Real.sq_sqrt ht]
  convert h2 using 1
  ring

end GN06ShortWindow

end

section

namespace GN06ShortWindow
open SqrtBandGRH
open scoped Classical

set_option maxHeartbeats 4000000 in
theorem ms_all :
    ∃ C : ℝ, 0 < C ∧ ∀ (n q h : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      2 ≤ n → 1 ≤ h → h ≤ n →
      (∑ m ∈ Finset.range (n + 1 + h),
        ‖winErr (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ)) χ
          (Finset.Icc (m + 1 - h) (min m n))‖ ^ 2) ≤
        C * (n : ℝ) * (h : ℝ) * (Real.log (2 * (q : ℝ) * (n : ℝ))) ^ 4 := by
  obtain ⟨C1, hC1, hb1⟩ := GoldbachGRHCharacter.twistedMangoldtInterval SqrtBandGRH.grh
  obtain ⟨C2, hC2, hb2⟩ := ms_interior
  refine ⟨810 * C1 ^ 2 + 3 * C2, by positivity, ?_⟩
  intro n q h _ χ hn hh hhn
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  let z := 2 * q * n
  have hnz : n ≤ z := by
    have h : 1 ≤ 2 * q := by have := NeZero.pos q; omega
    exact le_mul_of_one_le_left (Nat.zero_le _) h
  have hqz : q ≤ z := by
    have h : 1 ≤ 2 * n := by omega
    simpa [z, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
      (le_mul_of_one_le_left (Nat.zero_le q) h)
  have hzR : (z : ℝ) = 2 * (q : ℝ) * n := by simp [z]
  have hlog0 : 0 ≤ Real.log (2 * (q : ℝ) * n) := by
    rw [← hzR]
    exact Real.log_natCast_nonneg _
  have hlog : Real.log (2 * (q : ℝ) * n) ≤ 3 * Real.log (2 * (q : ℝ) * n) := by linarith
  have hpt : ∀ m : ℕ, ‖winErr (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ)) χ
      (Finset.Icc (m + 1 - h) (min m n))‖ ^ 2 ≤ 81 * C1 ^ 2 * n * Real.log (2 * (q : ℝ) * (n : ℝ)) ^ 4 := by
    intro m
    have h1 : ‖winErr (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ)) χ
        (Finset.Icc (m + 1 - h) (min m n))‖ ≤
        C1 * Real.sqrt (n : ℝ) * (3 * Real.log (2 * (q : ℝ) * (n : ℝ))) ^ 2 := by
      by_cases hab : m + 1 - h ≤ min m n
      · refine (hb1 q χ n (m + 1 - h) (min m n) hn hab (min_le_right _ _)).trans ?_
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog0 hlog 2)
          (mul_nonneg hC1.le (Real.sqrt_nonneg _))
      · have h0 : winErr (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ)) χ
            (Finset.Icc (m + 1 - h) (min m n)) = 0 := by
          rw [Finset.Icc_eq_empty hab]
          simp [winErr]
        rw [h0, norm_zero]
        positivity
    calc ‖winErr (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ)) χ
          (Finset.Icc (m + 1 - h) (min m n))‖ ^ 2
        ≤ (C1 * Real.sqrt (n : ℝ) * (3 * Real.log (2 * (q : ℝ) * (n : ℝ))) ^ 2) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = 81 * C1 ^ 2 * Real.sqrt (n : ℝ) ^ 2 * Real.log (2 * (q : ℝ) * (n : ℝ)) ^ 4 := by ring
      _ = 81 * C1 ^ 2 * n * Real.log (2 * (q : ℝ) * (n : ℝ)) ^ 4 := by rw [Real.sq_sqrt (Nat.cast_nonneg n)]
  have hdy : (∑ m ∈ Finset.Ioc (8 * h) n,
      ‖errTw χ (m : ℝ) - errTw χ ((m : ℝ) - (h : ℝ))‖ ^ 2) ≤
      3 * (C2 * h * Real.log (2 * (q : ℝ) * (n : ℝ)) ^ 4) * n := by
    apply dyadic_sum_le (fun m : ℕ => ‖errTw χ (m : ℝ) - errTw χ ((m : ℝ) - (h : ℝ))‖ ^ 2)
      (fun m => by positivity) (C2 * h * Real.log (2 * (q : ℝ) * (n : ℝ)) ^ 4) (by positivity) (8 * h) n
      (by omega)
    intro Y hY hYn
    calc (∑ m ∈ Finset.Ioc Y (2 * Y), ‖errTw χ (m : ℝ) - errTw χ ((m : ℝ) - (h : ℝ))‖ ^ 2)
        ≤ C2 * (Y : ℝ) * (h : ℝ) * (Real.log (2 * (q : ℝ) * (n : ℝ))) ^ 4 := by
          simpa only [hzR] using hb2 z q χ h Y (hn.trans hnz) hqz hh hY (hYn.trans hnz)
      _ = C2 * h * Real.log (2 * (q : ℝ) * (n : ℝ)) ^ 4 * Y := by ring
  have hA : (∑ m ∈ (Finset.range (n + 1 + h)).filter (fun m => 8 * h < m ∧ m ≤ n),
      ‖winErr (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ)) χ
        (Finset.Icc (m + 1 - h) (min m n))‖ ^ 2) ≤
      3 * (C2 * h * Real.log (2 * (q : ℝ) * (n : ℝ)) ^ 4) * n := by
    have hs : (Finset.range (n + 1 + h)).filter (fun m => 8 * h < m ∧ m ≤ n) =
        Finset.Ioc (8 * h) n := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
      omega
    rw [hs]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun m hm => ?_)) hdy
    rw [ms_vonMangoldt_aux1 χ m h n (by have := (Finset.mem_Ioc.mp hm).1; omega)
      (Finset.mem_Ioc.mp hm).2]
  have hB : (∑ m ∈ (Finset.range (n + 1 + h)).filter (fun m => ¬ (8 * h < m ∧ m ≤ n)),
      ‖winErr (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ)) χ
        (Finset.Icc (m + 1 - h) (min m n))‖ ^ 2) ≤
      10 * h * (81 * C1 ^ 2 * n * Real.log (2 * (q : ℝ) * (n : ℝ)) ^ 4) := by
    have hcard : ((Finset.range (n + 1 + h)).filter (fun m => ¬ (8 * h < m ∧ m ≤ n))).card ≤
        10 * h := by
      have hsub : (Finset.range (n + 1 + h)).filter (fun m => ¬ (8 * h < m ∧ m ≤ n)) ⊆
          Finset.range (8 * h + 1) ∪ Finset.Ico (n + 1) (n + 1 + h) := by
        intro m hm
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Ico] at hm ⊢
        omega
      calc ((Finset.range (n + 1 + h)).filter (fun m => ¬ (8 * h < m ∧ m ≤ n))).card
          ≤ (Finset.range (8 * h + 1) ∪ Finset.Ico (n + 1) (n + 1 + h)).card :=
            Finset.card_le_card hsub
        _ ≤ (Finset.range (8 * h + 1)).card + (Finset.Ico (n + 1) (n + 1 + h)).card :=
            Finset.card_union_le _ _
        _ ≤ 10 * h := by rw [Finset.card_range, Nat.card_Ico]; omega
    calc (∑ m ∈ (Finset.range (n + 1 + h)).filter (fun m => ¬ (8 * h < m ∧ m ≤ n)),
          ‖winErr (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ)) χ
            (Finset.Icc (m + 1 - h) (min m n))‖ ^ 2)
        ≤ ∑ _m ∈ (Finset.range (n + 1 + h)).filter (fun m => ¬ (8 * h < m ∧ m ≤ n)),
            81 * C1 ^ 2 * n * Real.log (2 * (q : ℝ) * (n : ℝ)) ^ 4 := Finset.sum_le_sum fun m _ => hpt m
      _ = (((Finset.range (n + 1 + h)).filter (fun m => ¬ (8 * h < m ∧ m ≤ n))).card : ℝ) *
            (81 * C1 ^ 2 * n * Real.log (2 * (q : ℝ) * (n : ℝ)) ^ 4) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 10 * h * (81 * C1 ^ 2 * n * Real.log (2 * (q : ℝ) * (n : ℝ)) ^ 4) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast hcard
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1 + h))
    (fun m => 8 * h < m ∧ m ≤ n)]
  calc _ ≤ 3 * (C2 * h * Real.log (2 * (q : ℝ) * (n : ℝ)) ^ 4) * n +
        10 * h * (81 * C1 ^ 2 * n * Real.log (2 * (q : ℝ) * (n : ℝ)) ^ 4) := add_le_add hA hB
    _ = (810 * C1 ^ 2 + 3 * C2) * (n : ℝ) * (h : ℝ) * (Real.log (2 * (q : ℝ) * (n : ℝ))) ^ 4 := by ring

end GN06ShortWindow

end

section

namespace GN06ShortWindow
open Finset GN06Twist SqrtBandGRH GoldbachWindow
open scoped Classical
noncomputable section

set_option maxHeartbeats 4000000 in
def coeff {q : ℕ} (χ : DirichletCharacter ℂ q) (k : ℕ) : ℂ :=
  vM k * χ (k : ZMod q) - (if χ = 1 then 1 else 0)

set_option maxHeartbeats 4000000 in
lemma coeff_zero_norm {q : ℕ} (χ : DirichletCharacter ℂ q) : ‖coeff χ 0‖ ≤ 1 := by
  by_cases h : χ = 1 <;> simp [coeff, vM, h]

set_option maxHeartbeats 4000000 in
lemma sum_coeff {q : ℕ} (χ : DirichletCharacter ℂ q) (I : Finset ℕ) :
    ∑ k ∈ I, coeff χ k = winErr vM χ I := by
  by_cases hc : χ = 1 <;> simp [coeff, winErr, hc, sum_sub_distrib]

set_option maxHeartbeats 4000000 in
lemma indexed_window (n h m : ℕ) :
    (range (n + 1)).filter (fun k => m + 1 - h ≤ k ∧ k ≤ m) =
      Icc (m + 1 - h) (min m n) := by
  ext k
  simp only [mem_filter, mem_range, mem_Icc, le_min_iff]
  omega

set_option maxHeartbeats 4000000 in
lemma moving_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (n h m : ℕ) :
    moving (n + 1) h (coeff χ) m = winErr vM χ (Icc (m + 1 - h) (min m n)) := by
  rw [moving_eq_sum, indexed_window, sum_coeff]

set_option maxHeartbeats 4000000 in
lemma erasing_zero {q : ℕ} (χ : DirichletCharacter ℂ q) (I : Finset ℕ) :
    ‖winErr vM χ (I.erase 0)‖ ^ 2 ≤ 2 * ‖winErr vM χ I‖ ^ 2 + 2 := by
  rw [← sum_coeff, ← sum_coeff]
  have h : ‖∑ k ∈ I.erase 0, coeff χ k‖ ≤ ‖∑ k ∈ I, coeff χ k‖ + 1 := by
    by_cases hz : 0 ∈ I
    · have he := sum_erase_add I (coeff χ) hz
      rw [eq_sub_of_add_eq he]
      exact (norm_sub_le _ _).trans (add_le_add le_rfl (coeff_zero_norm χ))
    · rw [erase_eq_of_notMem hz]
      linarith
  have h' := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith only [h', sq_nonneg (‖∑ k ∈ I, coeff χ k‖ - 1)]

set_option maxHeartbeats 4000000 in
lemma phase_agrees (x : ℝ) : GoldbachFourthMoment.phase x = e x := by
  unfold GoldbachFourthMoment.phase e
  push_cast
  rfl

set_option maxHeartbeats 4000000 in
lemma poly_centered {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) (β : ℝ) :
    expSum (fun k => vM k * χ (k : ZMod q)) n β -
        (if χ = 1 then expSum (fun _ => 1) n β else 0)
      = poly (n + 1) (coeff χ) β - coeff χ 0 := by
  have hr : range (n + 1) = insert 0 (Icc 1 n) := by
    ext k
    simp only [mem_range, mem_insert, mem_Icc]
    omega
  have hz : (0 : ℕ) ∉ Icc 1 n := by simp
  rw [poly, hr, sum_insert hz]
  simp only [Nat.cast_zero, zero_mul, GoldbachFourthMoment.phase, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, mul_one]
  change _ = coeff χ 0 + (∑ k ∈ Icc 1 n, coeff χ k * GoldbachFourthMoment.phase ((k : ℝ) * β)) - coeff χ 0
  rw [add_sub_cancel_left]
  simp only [phase_agrees, coeff, sub_mul, sum_sub_distrib, expSum]
  by_cases hp : χ = 1 <;> simp [hp]

end
end GN06ShortWindow

end

section

namespace GN06Twist
open Finset GoldbachWindow GN06ShortWindow
open scoped Classical

set_option maxHeartbeats 4000000 in
theorem majorArc_log_one_le {q X : ℝ} (hq : 1 ≤ q) (hX : 2 ≤ X) :
    1 ≤ Real.log (2 * q * X) := by
  apply (Real.le_log_iff_exp_le (by positivity)).2
  exact Real.exp_one_lt_three.le.trans (by
    have h := mul_le_mul_of_nonneg_right hq (show 0 ≤ X by linarith)
    nlinarith only [h, hX])

set_option maxHeartbeats 4000000 in
theorem majorArc_character_bound (_H : DirichletLZerosOnLine) :
    ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (N : ℕ) (β : ℝ),
      2 ≤ N → |β| ≤ 1 / 2 →
      ‖expSum (fun n => vM n * χ (n : ZMod q)) N β -
        (if χ = 1 then expSum (fun _ => 1) N β else 0)‖ ≤
        K * Real.sqrt N * Real.sqrt (1 + (N : ℝ) * |β|) * Real.log (2 * q * N) ^ 2 := by
  obtain ⟨C,hC,hms⟩ := ms_all
  refine ⟨Real.sqrt (192*C) + 1, by positivity, ?_⟩
  intro q _ χ N β hN _
  let T := 1 + (N : ℝ) * |β|
  let L := Real.log (2 * (q : ℝ) * N)
  have hn : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hT : 1 ≤ T := le_add_of_nonneg_right (by positivity)
  have hL : 1 ≤ L := majorArc_log_one_le (by exact_mod_cast NeZero.pos q) hn
  obtain ⟨h,hh,hhN,hbox,hscale⟩ := choose_length hN β
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh
  have hbig : (↑(N + 1 + h) : ℝ) ≤ 3 * (N : ℝ) := by
    exact_mod_cast (show N + 1 + h ≤ 3 * N by omega)
  have hsum : (∑ m ∈ range (N + 1 + h), ‖moving (N+1) h (coeff χ) m‖ ^ 2) ≤
      C * (N : ℝ) * h * L ^ 4 := by
    have hw : (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ)) = vM := rfl
    simpa only [moving_eq, hw, L] using hms N q h χ hN hh hhN
  have hmult := (poly_sq (moving (N+1) h (coeff χ)) (N+1+h) β).trans
    (mul_le_mul hbig hsum (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  rw [poly_moving_mul, norm_mul, mul_pow] at hmult
  have hlower : (h : ℝ) / 2 ≤ ‖poly h (fun _ => 1) β‖ := by
    rcases hbox with Hone | Ht
    · subst h
      norm_num [poly, GoldbachFourthMoment.phase]
    · exact GN06ShortWindow.box_lower Ht
  have h0 := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlower 2)
    (sq_nonneg ‖poly (N+1) (coeff χ) β‖)).trans hmult
  have hu := window_algebra (norm_nonneg _) (Nat.cast_nonneg _) hhR
    (zero_le_one.trans hT) hC.le hscale h0
  have hbudget : 1 ≤ Real.sqrt N * Real.sqrt T * L ^ 2 := by
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr (by linarith)) (Real.one_le_sqrt.mpr hT))
      (one_le_pow₀ hL)
  rw [poly_centered]
  calc
    _ ≤ ‖poly (N+1) (coeff χ) β‖ + ‖coeff χ 0‖ := norm_sub_le _ _
    _ ≤ Real.sqrt (192*C) * Real.sqrt N * Real.sqrt T * L ^ 2 + 1 := by
      exact add_le_add hu (coeff_zero_norm χ)
    _ ≤ Real.sqrt (192*C) * Real.sqrt N * Real.sqrt T * L ^ 2 +
          Real.sqrt N * Real.sqrt T * L ^ 2 := add_le_add le_rfl hbudget
    _ = _ := by change _ = (Real.sqrt (192*C)+1) * Real.sqrt N * Real.sqrt T * L^2; ring
end GN06Twist

end

theorem Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa : ¬ (by
  classical
  exact
    ∀ n : ℕ, 16384 ≤ n → Even n →
      let k := Nat.log 2 n
      let I := (Finset.Icc 3 (n-3)).filter Odd
      let good := fun x : ℕ => Nat.Prime x ∧ Nat.Prime (n-x)
      let jump := fun x i : ℕ =>
        let z := if i < 4 then x else n-x
        let d := Nat.minFac z
        let h := if i % 2 = 0 then d-1 else d+1
        let y := if i % 4 < 2 then x-h else x+h
        if Nat.Prime z ∨ y ∉ I then x else y
      ∀ x ∈ I, ∃ t : ℕ, t ≤ k ∧ ∃ f : ℕ → ℕ,
        f 0 = x ∧ good (f t) ∧
        (∀ j : ℕ, j < t → ∃ i : ℕ, i < 8 ∧ f (j+1) = jump (f j) i) ∧
        ((∀ j : ℕ, j < t → f j < f (j+1)) ∨
         (∀ j : ℕ, j < t → f (j+1) < f j))) := by
  classical
  apply GN06.resolution
  obtain ⟨K, hK, h⟩ := GN06Twist.majorArc_character_bound LFunction_eq_zero_re
  refine ⟨K, hK, ?_⟩
  intro q _ χ N β hN hβ
  have hw := h q χ N β hN hβ
  -- The two modules use different decision procedures for character equality.
  by_cases hχ : χ = 1
  · rw [ite_eq_left hχ] at hw ⊢
    exact hw
  · rw [ite_eq_right hχ] at hw ⊢
    exact hw
