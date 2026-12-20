import Mathlib
import Conjectures.TriangleLogSaving.SF4V2.Arith
import Conjectures.TriangleLogSaving.SF4V2.Kernel
import Conjectures.TriangleLogSaving.SF4V2.Abel
import Conjectures.TriangleLogSaving.SF10V2.Arith
import Conjectures.TriangleLogSaving.SF10V2.KernelL2

namespace Conjectures.TriangleLogSaving.SF10V2Aux

open Finset Real MeasureTheory Filter Topology
open Conjectures.TriangleLogSaving.SF4V2

noncomputable section

-- Section 4: Tail kernel definition, summability, Fubini identity, and Fatou assembly

private def sf10G (a D q : ℕ) : ℝ :=
  (∑ d ∈ q.divisors, if D < d ∧ Squarefree (q / d) then sf4C a d else 0) -
    (sf4M a - 6 / Real.pi ^ 2 * ∑ d ∈ Finset.Icc 1 D, sf4C a d / (d : ℝ))

private def sf10Num (Φ : ℝ → ℝ) (a D : ℕ) (h Y y : ℝ) : ℂ :=
  ∑' q : ℕ, if q = 0 then (0 : ℂ) else (sf10G a D q : ℂ) * sf4K Φ a h Y y (q : ℝ)

private def sf10T (Φ : ℝ → ℝ) (a D : ℕ) (h Y y : ℝ) : ℂ :=
  sf10Num Φ a D h Y y / (((a : ℝ) * sf4H a h y : ℝ) : ℂ)

private lemma sf10G_zero (a : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    sf10G a 0 q = sf4V a q - sf4M a := by
  unfold sf10G
  have hIcc : Finset.Icc 1 0 = ∅ := by decide
  rw [hIcc, Finset.sum_empty, mul_zero, sub_zero, sf4V_eq_conv a hq]
  congr 1
  refine Finset.sum_congr rfl (fun d hd => ?_)
  have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
  have hqd_pos : 0 < q / d := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)) hd_pos
  rw [sf4Mu_sq_eq_ite (q / d)]
  by_cases hsq : Squarefree (q / d)
  · simp [hd_pos, hqd_pos, hsq]
  · simp [hd_pos, hqd_pos, hsq]

private lemma sf10G_abs_le (a D : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    |sf10G a D q| ≤ (1 + |sf4M a - 6 / Real.pi ^ 2 * ∑ d ∈ Finset.Icc 1 D, sf4C a d / (d : ℝ)|) * (q : ℝ) ^ 3 := by
  unfold sf10G
  have hsum : |∑ d ∈ q.divisors, if D < d ∧ Squarefree (q / d) then sf4C a d else 0| ≤ (q : ℝ) ^ 3 := by
    calc _ ≤ ∑ d ∈ q.divisors, |if D < d ∧ Squarefree (q / d) then sf4C a d else 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d ∈ q.divisors, (q : ℝ) ^ 2 := by
          refine Finset.sum_le_sum (fun d hd => ?_)
          split_ifs
          · have hdle : (d : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)
            exact (sf4C_abs_le_sq a d).trans (pow_le_pow_left₀ (Nat.cast_nonneg d) hdle 2)
          · rw [abs_zero]; positivity
      _ = (q.divisors.card : ℝ) * (q : ℝ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (q : ℝ) * (q : ℝ) ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          have hsub : q.divisors ⊆ Finset.Icc 1 q := fun d hd =>
            Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)⟩
          have hcard : q.divisors.card ≤ q := by
            calc q.divisors.card ≤ (Finset.Icc 1 q).card := Finset.card_le_card hsub
              _ = q := by rw [Nat.card_Icc]; omega
          exact_mod_cast hcard
      _ = (q : ℝ) ^ 3 := by ring
  have hq3 : (1 : ℝ) ≤ (q : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hq)
  set c0 : ℝ := |sf4M a - 6 / Real.pi ^ 2 * ∑ d ∈ Finset.Icc 1 D, sf4C a d / (d : ℝ)|
  calc |∑ d ∈ q.divisors, (if D < d ∧ Squarefree (q / d) then sf4C a d else 0) -
        (sf4M a - 6 / Real.pi ^ 2 * ∑ d ∈ Finset.Icc 1 D, sf4C a d / (d : ℝ))|
      ≤ (q : ℝ) ^ 3 + c0 := (abs_sub _ _).trans (add_le_add hsum le_rfl)
    _ ≤ (q : ℝ) ^ 3 + c0 * (q : ℝ) ^ 3 := add_le_add le_rfl (le_mul_of_one_le_right (abs_nonneg _) hq3)
    _ = (1 + c0) * (q : ℝ) ^ 3 := by ring

private lemma sf10K_cube_uniform_bound {Φ : ℝ → ℝ} (hΦ : ∀ n : ℕ, ContDiff ℝ n Φ)
    (hsupp : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → Φ x = 0)
    {a : ℕ} (ha : 1 ≤ a) {h Y : ℝ} (hh : 0 < h) (hY : 0 < Y) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ Set.Icc (1 : ℝ) (3 / 2),
      Summable (fun q : ℕ => ((q + 1 : ℕ) : ℝ) ^ 3 * ‖sf4K Φ a h Y y ((q + 1 : ℕ) : ℝ)‖) ∧
      (∑' q : ℕ, ((q + 1 : ℕ) : ℝ) ^ 3 * ‖sf4K Φ a h Y y ((q + 1 : ℕ) : ℝ)‖) ≤ M := by
  obtain ⟨C6, hC6, hb6⟩ := sf4F_decay hΦ hsupp 6
  have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  let Xmax : ℝ := (a : ℝ) * Y
  let Hmax : ℝ := (a : ℝ) * h
  have hXmax : 0 < Xmax := mul_pos ha0 hY
  have hHmax : 0 < Hmax := mul_pos ha0 hh
  let Q₀ : ℕ := ⌈2 * Xmax⌉₊ + 1
  let maj : ℕ → ℝ := fun q =>
    if q + 1 ≤ Q₀ then ((Q₀ : ℝ) ^ 3 * C6)
    else C6 * (2 * Hmax) ^ 6 / ((q + 1 : ℕ) : ℝ) ^ 3
  have hmaj_sum : Summable maj := by
    have htail : Summable (fun q : ℕ => C6 * (2 * Hmax) ^ 6 / ((q + 1 : ℕ) : ℝ) ^ 3) := by
      have h1 := (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 3))
      exact (h1.mul_left (C6 * (2 * Hmax) ^ 6)).congr (fun q => by rw [div_eq_mul_inv])
    have hfin : Summable (fun q : ℕ => if q + 1 ≤ Q₀ then ((Q₀ : ℝ) ^ 3 * C6) else 0) :=
      summable_of_ne_finset_zero (s := Finset.range Q₀) (fun q hq => by
        have : ¬ (q + 1 ≤ Q₀) := by simp only [Finset.mem_range] at hq; omega
        exact ite_eq_right this)
    refine Summable.of_nonneg_of_le (fun q => by unfold maj; split_ifs <;> positivity) (fun q => ?_) (hfin.add htail)
    unfold maj
    split_ifs <;> linarith [show 0 ≤ C6 * (2 * Hmax) ^ 6 / ((q + 1 : ℕ) : ℝ) ^ 3 by positivity]
  refine ⟨∑' q : ℕ, maj q, tsum_nonneg (fun q => by unfold maj; split_ifs <;> positivity), ?_⟩
  intro y hy
  have hy0 : 0 < y := by linarith [hy.1]
  have hHy0 : 0 < sf4H a h y := by unfold sf4H; positivity
  have hHy_le : sf4H a h y ≤ Hmax := by unfold sf4H Hmax; exact div_le_self (by positivity) (by nlinarith [hy.1])
  have hx_le : (a : ℝ) * Y / y ≤ Xmax := div_le_self (by positivity) hy.1
  have hdom : ∀ q : ℕ, ((q + 1 : ℕ) : ℝ) ^ 3 * ‖sf4K Φ a h Y y ((q + 1 : ℕ) : ℝ)‖ ≤ maj q := by
    intro q; unfold maj; split_ifs with hq
    · have hq3 : ((q + 1 : ℕ) : ℝ) ^ 3 ≤ (Q₀ : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hq) 3
      have hF : ‖sf4K Φ a h Y y ((q + 1 : ℕ) : ℝ)‖ ≤ C6 :=
        (hb6 _).trans (div_le_self hC6.le (one_le_pow₀ (by linarith [abs_nonneg (((a : ℝ) * Y / y - ((q + 1 : ℕ) : ℝ)) / sf4H a h y)])))
      exact mul_le_mul hq3 hF (norm_nonneg _) (by positivity)
    · have hq_gt : 2 * Xmax ≤ ((q + 1 : ℕ) : ℝ) := by
        have h1 : Q₀ ≤ q + 1 := by omega
        have h2 : (Q₀ : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by exact_mod_cast h1
        have h3 : 2 * Xmax ≤ (⌈2 * Xmax⌉₊ : ℝ) := Nat.le_ceil _
        unfold Q₀ at h2; push_cast at h2 ⊢; linarith only [h2, h3]
      have hqpos : (0 : ℝ) < ((q + 1 : ℕ) : ℝ) := by positivity
      have hdiff : ((q + 1 : ℕ) : ℝ) / (2 * Hmax) ≤ |((a : ℝ) * Y / y - ((q + 1 : ℕ) : ℝ)) / sf4H a h y| := by
        rw [abs_div, abs_of_pos hHy0, abs_sub_comm, abs_of_nonneg (by linarith)]
        calc ((q + 1 : ℕ) : ℝ) / (2 * Hmax) = (((q + 1 : ℕ) : ℝ) / 2) / Hmax := by ring
          _ ≤ (((q + 1 : ℕ) : ℝ) - (a : ℝ) * Y / y) / Hmax := div_le_div_of_nonneg_right (by linarith) hHmax.le
          _ ≤ (((q + 1 : ℕ) : ℝ) - (a : ℝ) * Y / y) / sf4H a h y := div_le_div_of_nonneg_left (by linarith) hHy0 hHy_le
      have hpow : (((q + 1 : ℕ) : ℝ) / (2 * Hmax)) ^ 6 ≤ (1 + |((a : ℝ) * Y / y - ((q + 1 : ℕ) : ℝ)) / sf4H a h y|) ^ 6 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 6
      have hF : ‖sf4K Φ a h Y y ((q + 1 : ℕ) : ℝ)‖ ≤ C6 * (2 * Hmax) ^ 6 / ((q + 1 : ℕ) : ℝ) ^ 6 := by
        calc ‖sf4K Φ a h Y y ((q + 1 : ℕ) : ℝ)‖
            ≤ C6 / (1 + |((a : ℝ) * Y / y - ((q + 1 : ℕ) : ℝ)) / sf4H a h y|) ^ 6 := hb6 _
          _ ≤ C6 / (((q + 1 : ℕ) : ℝ) / (2 * Hmax)) ^ 6 := div_le_div_of_nonneg_left hC6.le (by positivity) hpow
          _ = C6 * (2 * Hmax) ^ 6 / ((q + 1 : ℕ) : ℝ) ^ 6 := by field_simp [hqpos.ne', hHmax.ne']
      calc ((q + 1 : ℕ) : ℝ) ^ 3 * ‖sf4K Φ a h Y y ((q + 1 : ℕ) : ℝ)‖
          ≤ ((q + 1 : ℕ) : ℝ) ^ 3 * (C6 * (2 * Hmax) ^ 6 / ((q + 1 : ℕ) : ℝ) ^ 6) := mul_le_mul_of_nonneg_left hF (by positivity)
        _ = C6 * (2 * Hmax) ^ 6 / ((q + 1 : ℕ) : ℝ) ^ 3 := by field_simp [hqpos.ne']
  have hsum : Summable (fun q : ℕ => ((q + 1 : ℕ) : ℝ) ^ 3 * ‖sf4K Φ a h Y y ((q + 1 : ℕ) : ℝ)‖) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hdom hmaj_sum
  exact ⟨hsum, hsum.tsum_le_tsum hdom hmaj_sum⟩

private lemma sf10_G_weighted_summable {Φ : ℝ → ℝ} (hΦ : ∀ n : ℕ, ContDiff ℝ n Φ)
    (hsupp : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → Φ x = 0)
    {a D : ℕ} (ha : 1 ≤ a) {h Y : ℝ} (hh : 0 < h) (hY : 0 < Y)
    {y : ℝ} (hy : y ∈ Set.Icc (1 : ℝ) (3 / 2)) :
    Summable (fun q : ℕ => ‖(sf10G a D (q + 1) : ℂ) * sf4K Φ a h Y y ((q + 1 : ℕ) : ℝ)‖) := by
  obtain ⟨_, _, hbd⟩ := sf10K_cube_uniform_bound hΦ hsupp ha hh hY
  have hcube := (hbd y hy).1
  let cG : ℝ := 1 + |sf4M a - 6 / Real.pi ^ 2 * ∑ d ∈ Finset.Icc 1 D, sf4C a d / (d : ℝ)|
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun q => ?_) (hcube.mul_left cG)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hG := sf10G_abs_le a D (show 1 ≤ q + 1 by omega)
  calc |sf10G a D (q + 1)| * ‖sf4K Φ a h Y y ((q + 1 : ℕ) : ℝ)‖
      ≤ (cG * ((q + 1 : ℕ) : ℝ) ^ 3) * ‖sf4K Φ a h Y y ((q + 1 : ℕ) : ℝ)‖ :=
        mul_le_mul_of_nonneg_right hG (norm_nonneg _)
    _ = cG * (((q + 1 : ℕ) : ℝ) ^ 3 * ‖sf4K Φ a h Y y ((q + 1 : ℕ) : ℝ)‖) := by ring

private lemma sf10_integrable_T {Φ W : ℝ → ℝ} (hΦ : ∀ n : ℕ, ContDiff ℝ n Φ)
    (hW : ∀ n : ℕ, ContDiff ℝ n W)
    (hsuppΦ : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → Φ x = 0)
    (hsuppW : ∀ x : ℝ, (x ∉ Set.Ioo (1 : ℝ) (3 / 2) → W x = 0) ∧ 0 ≤ W x ∧ W x ≤ 1)
    {a D : ℕ} (ha : 1 ≤ a) {h Y : ℝ} (hh : 0 < h) (hY : 0 < Y) :
    MeasureTheory.Integrable (fun y : ℝ => W y * ‖sf10T Φ a D h Y y‖ ^ 2) := by
  obtain ⟨M, hM, hbd⟩ := sf10K_cube_uniform_bound hΦ hsuppΦ ha hh hY
  have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  let cG : ℝ := 1 + |sf4M a - 6 / Real.pi ^ 2 * ∑ d ∈ Finset.Icc 1 D, sf4C a d / (d : ℝ)|
  have hk_m : ∀ q : ℝ, Measurable (fun y : ℝ => sf4K Φ a h Y y q) := fun q => by
    unfold sf4K sf4H
    exact (sf4F_continuous hΦ hsuppΦ).measurable.comp
      (((measurable_const.div measurable_id).sub measurable_const).div
        (measurable_const.div (measurable_id.pow_const 2)))
  have hNum_meas : Measurable (sf10Num Φ a D h Y) := by
    unfold sf10Num
    refine Measurable.tsum (fun q => ?_)
    by_cases hq : q = 0
    · simp only [hq, ite_true]; exact measurable_const
    · simp only [hq, ite_false]; exact measurable_const.mul (hk_m (q : ℝ))
  have hDen_meas : Measurable (fun y : ℝ => (((a : ℝ) * sf4H a h y : ℝ) : ℂ)) := by
    unfold sf4H
    exact Complex.continuous_ofReal.measurable.comp
      (measurable_const.mul (measurable_const.div (measurable_id.pow_const 2)))
  have hT_meas : Measurable (sf10T Φ a D h Y) := hNum_meas.div hDen_meas
  have hmeas : Measurable (fun y : ℝ => W y * ‖sf10T Φ a D h Y y‖ ^ 2) :=
    (hW 0).continuous.measurable.mul (hT_meas.norm.pow_const 2)
  let Bnd : ℝ := ((9 / (4 * (a : ℝ) ^ 2 * h)) * (cG * M)) ^ 2
  have hdom : Integrable (Set.indicator (Set.Icc (1 : ℝ) (3 / 2)) (fun _ => Bnd)) :=
    (integrableOn_const (C := Bnd) (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  refine hdom.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall (fun y => ?_))
  by_cases hy : y ∈ Set.Icc (1 : ℝ) (3 / 2)
  · rw [Set.indicator_of_mem hy, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hsuppW y).2.1 (sq_nonneg _))]
    have hy0 : 0 < y := by linarith [hy.1]
    have hy2 : y ^ 2 ≤ 9 / 4 := by nlinarith [hy.1, hy.2]
    have hNum_le : ‖sf10Num Φ a D h Y y‖ ≤ cG * M := by
      have hshift : sf10Num Φ a D h Y y = ∑' q : ℕ, (sf10G a D (q + 1) : ℂ) * sf4K Φ a h Y y ((q + 1 : ℕ) : ℝ) := by
        unfold sf10Num
        have hsum0 : Summable (fun q : ℕ => if q = 0 then (0 : ℂ) else (sf10G a D q : ℂ) * sf4K Φ a h Y y (q : ℝ)) := by
          rw [← summable_nat_add_iff 1]
          simpa using (sf10_G_weighted_summable hΦ hsuppΦ ha hh hY hy).of_norm
        rw [hsum0.tsum_eq_zero_add]; simp
      rw [hshift]
      have hsumG := sf10_G_weighted_summable (D := D) hΦ hsuppΦ ha hh hY hy
      have hcube := hbd y hy
      calc ‖∑' q : ℕ, (sf10G a D (q + 1) : ℂ) * sf4K Φ a h Y y ((q + 1 : ℕ) : ℝ)‖
          ≤ ∑' q : ℕ, ‖(sf10G a D (q + 1) : ℂ) * sf4K Φ a h Y y ((q + 1 : ℕ) : ℝ)‖ :=
            norm_tsum_le_tsum_norm hsumG
        _ ≤ ∑' q : ℕ, cG * (((q + 1 : ℕ) : ℝ) ^ 3 * ‖sf4K Φ a h Y y ((q + 1 : ℕ) : ℝ)‖) := by
            refine hsumG.tsum_le_tsum (fun q => ?_) (hcube.1.mul_left cG)
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have hG := sf10G_abs_le a D (show 1 ≤ q + 1 by omega)
            calc |sf10G a D (q + 1)| * ‖sf4K Φ a h Y y ((q + 1 : ℕ) : ℝ)‖
                ≤ (cG * ((q + 1 : ℕ) : ℝ) ^ 3) * ‖sf4K Φ a h Y y ((q + 1 : ℕ) : ℝ)‖ :=
                  mul_le_mul_of_nonneg_right hG (norm_nonneg _)
              _ = cG * (((q + 1 : ℕ) : ℝ) ^ 3 * ‖sf4K Φ a h Y y ((q + 1 : ℕ) : ℝ)‖) := by ring
        _ = cG * ∑' q : ℕ, ((q + 1 : ℕ) : ℝ) ^ 3 * ‖sf4K Φ a h Y y ((q + 1 : ℕ) : ℝ)‖ := tsum_mul_left
        _ ≤ cG * M := mul_le_mul_of_nonneg_left hcube.2 (by positivity)
    have hDen_ge : (4 / 9 : ℝ) * (a : ℝ) ^ 2 * h ≤ ‖(((a : ℝ) * sf4H a h y : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by unfold sf4H; positivity)]
      unfold sf4H
      rw [mul_div_assoc', le_div_iff₀ (sq_pos_of_pos hy0)]
      have hmul := mul_le_mul_of_nonneg_left hy2 (show 0 ≤ (4 / 9 : ℝ) * (a : ℝ) ^ 2 * h by positivity)
      linarith only [hmul, show (4 / 9 : ℝ) * (a : ℝ) ^ 2 * h * (9 / 4) = (a : ℝ) * ((a : ℝ) * h) by ring]
    have hT_le : ‖sf10T Φ a D h Y y‖ ≤ (9 / (4 * (a : ℝ) ^ 2 * h)) * (cG * M) := by
      unfold sf10T; rw [norm_div]
      calc ‖sf10Num Φ a D h Y y‖ / ‖(((a : ℝ) * sf4H a h y : ℝ) : ℂ)‖
          ≤ (cG * M) / ((4 / 9 : ℝ) * (a : ℝ) ^ 2 * h) := div_le_div₀ (by positivity) hNum_le (by positivity) hDen_ge
        _ = (9 / (4 * (a : ℝ) ^ 2 * h)) * (cG * M) := by ring
    have hT_sq : ‖sf10T Φ a D h Y y‖ ^ 2 ≤ Bnd := pow_le_pow_left₀ (norm_nonneg _) hT_le 2
    calc W y * ‖sf10T Φ a D h Y y‖ ^ 2 ≤ 1 * Bnd := mul_le_mul (hsuppW y).2.2 hT_sq (sq_nonneg _) zero_le_one
      _ = Bnd := one_mul _
  · rw [Set.indicator_of_notMem hy]
    have hnot : y ∉ Set.Ioo (1 : ℝ) (3 / 2) := fun h => hy ⟨h.1.le, h.2.le⟩
    rw [(hsuppW y).1 hnot, zero_mul, norm_zero]

private lemma sf10Num_eq_tsum_SdCent {Φ : ℝ → ℝ} (hΦ : ∀ n : ℕ, ContDiff ℝ n Φ)
    (hsupp : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → Φ x = 0)
    {a D : ℕ} (ha : 1 ≤ a) {h Y : ℝ} (hh : 0 < h) (hY : 0 < Y)
    {y : ℝ} (hy : y ∈ Set.Icc (1 : ℝ) (3 / 2)) :
    Summable (fun d : ℕ => if D < d then (sf4C a d : ℂ) * sf10SdCent Φ a d h Y y else 0) ∧
    sf10Num Φ a D h Y y = ∑' d : ℕ, if D < d then (sf4C a d : ℂ) * sf10SdCent Φ a d h Y y else 0 := by
  obtain ⟨M, _, hbd⟩ := sf10K_cube_uniform_bound hΦ hsupp ha hh hY
  have hcube := (hbd y hy).1
  let f : ℕ × ℕ → ℂ := fun p =>
    if D < p.1 then (sf4C a p.1 : ℂ) * (((sf4Mu (p.2 + 1)) ^ 2 : ℝ) : ℂ) *
      sf4K Φ a h Y y ((p.1 * (p.2 + 1) : ℕ) : ℝ) else 0
  have hf_sum_norm : Summable (fun p : ℕ × ℕ => ‖f p‖) := by
    refine summable_of_sum_le (fun _ => norm_nonneg _) (c := ∑' q : ℕ, ((q + 1 : ℕ) : ℝ) ^ 3 * ‖sf4K Φ a h Y y ((q + 1 : ℕ) : ℝ)‖) ?_
    intro s
    let Q := (s.image (fun p : ℕ × ℕ => p.1 * (p.2 + 1))).filter (fun q => 1 ≤ q)
    have hstep : (∑ p ∈ s, ‖f p‖) ≤ ∑ q ∈ Q, (q : ℝ) ^ 3 * ‖sf4K Φ a h Y y (q : ℝ)‖ := by
      have hzero_out : (∑ p ∈ s, ‖f p‖) = ∑ p ∈ s.filter (fun p => D < p.1), ‖f p‖ := by
        rw [← Finset.sum_filter_add_sum_filter_not s (fun p => D < p.1)]
        have hz : (∑ p ∈ s.filter (fun p => ¬ D < p.1), ‖f p‖) = 0 :=
          Finset.sum_eq_zero (fun p hp => by unfold f; rw [ite_eq_right (Finset.mem_filter.mp hp).2, norm_zero])
        linarith
      rw [hzero_out]
      have hmaps : ∀ p ∈ s.filter (fun p => D < p.1), p.1 * (p.2 + 1) ∈ Q := by
        intro p hp
        have hps := (Finset.mem_filter.mp hp).1
        have hp1 : 1 ≤ p.1 := by have := (Finset.mem_filter.mp hp).2; omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨p, hps, rfl⟩, Nat.mul_pos hp1 (Nat.succ_pos _)⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_le_sum (fun q hq => ?_)
      have hq1 : 1 ≤ q := (Finset.mem_filter.mp hq).2
      let Fib := (s.filter (fun p => D < p.1)).filter (fun p => p.1 * (p.2 + 1) = q)
      have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1) (Fib : Set (ℕ × ℕ)) := by
        intro p₁ hp₁ p₂ hp₂ heq
        dsimp only at heq
        have h1 : p₁.1 * (p₁.2 + 1) = q := (Finset.mem_filter.mp hp₁).2
        have h2 : p₂.1 * (p₂.2 + 1) = q := (Finset.mem_filter.mp hp₂).2
        have hp1pos : 0 < p₁.1 := by have := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).2; omega
        have hmul : p₁.1 * (p₁.2 + 1) = p₁.1 * (p₂.2 + 1) := by rw [h1, ← h2, heq]
        have hsnd : p₁.2 = p₂.2 := by have := Nat.eq_of_mul_eq_mul_left hp1pos hmul; omega
        exact Prod.ext heq hsnd
      have hsub_div : Fib.image (fun p => p.1) ⊆ q.divisors := by
        intro d hd
        rcases Finset.mem_image.mp hd with ⟨p, hp, rfl⟩
        have hmul : p.1 * (p.2 + 1) = q := (Finset.mem_filter.mp hp).2
        exact Nat.mem_divisors.mpr ⟨⟨p.2 + 1, hmul.symm⟩, by omega⟩
      have hcard : Fib.card ≤ q := by
        have h1 : Fib.card = (Fib.image (fun p => p.1)).card := (Finset.card_image_of_injOn hinj).symm
        have h2 : (Fib.image (fun p => p.1)).card ≤ q.divisors.card := Finset.card_le_card hsub_div
        have h3 : q.divisors.card ≤ (Finset.Icc 1 q).card := Finset.card_le_card (fun d hd =>
          Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)⟩)
        rw [Nat.card_Icc] at h3; omega
      calc (∑ p ∈ Fib, ‖f p‖)
          ≤ ∑ _p ∈ Fib, (q : ℝ) ^ 2 * ‖sf4K Φ a h Y y (q : ℝ)‖ := by
            refine Finset.sum_le_sum (fun p hp => ?_)
            have hmul : p.1 * (p.2 + 1) = q := (Finset.mem_filter.mp hp).2
            have hpD : D < p.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
            have hp1_le : (p.1 : ℝ) ≤ (q : ℝ) := by
              have : p.1 ≤ q := Nat.le_of_dvd (by omega) ⟨p.2 + 1, hmul.symm⟩
              exact_mod_cast this
            unfold f
            rw [ite_eq_left hpD, hmul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs]
            have hc : |sf4C a p.1| ≤ (q : ℝ) ^ 2 :=
              (sf4C_abs_le_sq a p.1).trans (pow_le_pow_left₀ (Nat.cast_nonneg p.1) hp1_le 2)
            have hmu : |(sf4Mu (p.2 + 1)) ^ 2| ≤ 1 := sf10_mu_sq_abs_le_one _
            calc |sf4C a p.1| * |(sf4Mu (p.2 + 1)) ^ 2| * ‖sf4K Φ a h Y y (q : ℝ)‖
                ≤ ((q : ℝ) ^ 2 * 1) * ‖sf4K Φ a h Y y (q : ℝ)‖ :=
                  mul_le_mul_of_nonneg_right (mul_le_mul hc hmu (abs_nonneg _) (by positivity)) (norm_nonneg _)
              _ = (q : ℝ) ^ 2 * ‖sf4K Φ a h Y y (q : ℝ)‖ := by rw [mul_one]
        _ = (Fib.card : ℝ) * ((q : ℝ) ^ 2 * ‖sf4K Φ a h Y y (q : ℝ)‖) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (q : ℝ) * ((q : ℝ) ^ 2 * ‖sf4K Φ a h Y y (q : ℝ)‖) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
        _ = (q : ℝ) ^ 3 * ‖sf4K Φ a h Y y (q : ℝ)‖ := by ring
    let Q' : Finset ℕ := Q.image (fun q => q - 1)
    have hQeq : (∑ q ∈ Q, (q : ℝ) ^ 3 * ‖sf4K Φ a h Y y (q : ℝ)‖) =
        ∑ q' ∈ Q', ((q' + 1 : ℕ) : ℝ) ^ 3 * ‖sf4K Φ a h Y y ((q' + 1 : ℕ) : ℝ)‖ := by
      have himg := Finset.sum_image (f := fun q' : ℕ => ((q' + 1 : ℕ) : ℝ) ^ 3 * ‖sf4K Φ a h Y y ((q' + 1 : ℕ) : ℝ)‖)
        (g := fun q : ℕ => q - 1) (s := Q) (fun q₁ hq₁ q₂ hq₂ heq => by
          dsimp only at heq
          have h1 : 1 ≤ q₁ := (Finset.mem_filter.mp hq₁).2
          have h2 : 1 ≤ q₂ := (Finset.mem_filter.mp hq₂).2
          omega)
      change _ = ∑ q' ∈ Q.image (fun q => q - 1), _
      rw [himg]
      refine Finset.sum_congr rfl (fun q hq => ?_)
      have h1 : 1 ≤ q := (Finset.mem_filter.mp hq).2
      rw [Nat.sub_add_cancel h1]
    exact hstep.trans (hQeq.le.trans (hcube.sum_le_tsum Q' (fun _ _ => by positivity)))
  have hf_sum : Summable f := hf_sum_norm.of_norm
  -- Direction 1: fiberwise by Prod.fst gives Summable (fun d => ∑' n, f (d, n)) and tsum equality
  have hdir1_fib := hf_sum.hasSum.tsum_fiberwise Prod.fst
  have hfib_fst : ∀ d : ℕ, (∑' (x : ↥(Prod.fst ⁻¹' ({d} : Set ℕ))), f x.1) = ∑' n : ℕ, f (d, n) := by
    intro d
    let eF : ℕ ≃ ↥(Prod.fst ⁻¹' ({d} : Set ℕ)) :=
      { toFun := fun n => ⟨(d, n), rfl⟩
        invFun := fun x => x.1.2
        left_inv := fun _ => rfl
        right_inv := fun ⟨⟨d', n⟩, hd'⟩ => by
          have : d' = d := hd'
          subst this; rfl }
    exact (Equiv.tsum_eq eF (fun x => f x.1)).symm
  have hdir1_sum : Summable (fun d : ℕ => ∑' n : ℕ, f (d, n)) :=
    hdir1_fib.summable.congr hfib_fst
  have hdir1_eq : (∑' p : ℕ × ℕ, f p) = ∑' d : ℕ, ∑' n : ℕ, f (d, n) := hf_sum.tsum_prod
  have hrow_eq : ∀ d : ℕ, (∑' n : ℕ, f (d, n)) =
      if D < d then (sf4C a d : ℂ) * ∑' n : ℕ, (((sf4Mu (n + 1)) ^ 2 : ℝ) : ℂ) *
        sf4K Φ a h Y y ((d * (n + 1) : ℕ) : ℝ) else 0 := by
    intro d
    by_cases hd : D < d
    · simp only [f, hd, ite_true, mul_assoc, tsum_mul_left]
    · simp only [f, hd, ite_false, tsum_zero]
  -- Direction 2: fiberwise by q = p.1 * (p.2 + 1)
  have hdir2_eq : (∑' p : ℕ × ℕ, f p) =
      ∑' q : ℕ, if q = 0 then (0 : ℂ) else
        ((∑ d ∈ q.divisors, if D < d ∧ Squarefree (q / d) then sf4C a d else 0 : ℝ) : ℂ) *
          sf4K Φ a h Y y (q : ℝ) := by
    rw [← (hf_sum.hasSum.tsum_fiberwise (fun p : ℕ × ℕ => p.1 * (p.2 + 1))).tsum_eq]
    refine tsum_congr (fun q => ?_)
    by_cases hq : q = 0
    · subst hq; simp only [ite_true]
      rw [show (fun x : ↥((fun p : ℕ × ℕ => p.1 * (p.2 + 1)) ⁻¹' ({0} : Set ℕ)) => f x.1) = (fun _ => (0 : ℂ)) from
        funext (fun ⟨p, hp⟩ => by
          have hp0 : p.1 = 0 := (Nat.mul_eq_zero.mp hp).resolve_right (Nat.succ_ne_zero p.2)
          change (if D < p.1 then _ else 0) = 0
          exact ite_eq_right (by omega)), tsum_zero]
    · rw [ite_eq_right hq]
      have hq1 : 1 ≤ q := by omega
      let eDiv : q.divisors ≃ ↥((fun p : ℕ × ℕ => p.1 * (p.2 + 1)) ⁻¹' ({q} : Set ℕ)) :=
        { toFun := fun d => ⟨(d.1, q / d.1 - 1), by
            change d.1 * (q / d.1 - 1 + 1) = q
            have hd_dvd : d.1 ∣ q := Nat.dvd_of_mem_divisors d.2
            have hqdiv_pos : 1 ≤ q / d.1 := Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd) (Nat.pos_of_mem_divisors d.2)
            rw [Nat.sub_add_cancel hqdiv_pos, Nat.mul_div_cancel' hd_dvd]⟩
          invFun := fun p => ⟨p.1.1, Nat.mem_divisors.mpr ⟨⟨p.1.2 + 1, p.2.symm⟩, hq⟩⟩
          left_inv := fun d => by ext; rfl
          right_inv := fun p => by
            ext
            · rfl
            · dsimp only
              have hp1pos : 0 < p.1.1 := by
                by_contra h0; have : p.1.1 = 0 := by omega
                have hmul : p.1.1 * (p.1.2 + 1) = q := p.2
                rw [this, zero_mul] at hmul; exact hq hmul.symm
              have hdiv : q / p.1.1 = p.1.2 + 1 := by
                calc q / p.1.1 = (p.1.1 * (p.1.2 + 1)) / p.1.1 := congrArg (· / p.1.1) p.2.symm
                  _ = p.1.2 + 1 := Nat.mul_div_cancel_left _ hp1pos
              omega }
      rw [← Equiv.tsum_eq eDiv, tsum_fintype, ← Finset.sum_attach q.divisors,
        Complex.ofReal_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun d _ => ?_)
      change f (d.1, q / d.1 - 1) = _
      unfold f
      have hd_dvd : d.1 ∣ q := Nat.dvd_of_mem_divisors d.2
      have hd_pos : 0 < d.1 := Nat.pos_of_mem_divisors d.2
      have hd_le : d.1 ≤ q := Nat.le_of_dvd (by omega) hd_dvd
      have hqdiv_pos : 1 ≤ q / d.1 := Nat.div_pos hd_le hd_pos
      rw [Nat.sub_add_cancel hqdiv_pos, Nat.mul_div_cancel' hd_dvd, sf4Mu_sq_eq_ite (q / d.1)]
      by_cases hD : D < d.1
      · by_cases hsq : Squarefree (q / d.1)
        · simp [hD, hsq, hd_pos, hd_le]
        · simp [hD, hsq]
      · simp [hD]
  -- Constant term identity
  have hKsum_norm : Summable (fun q : ℕ => ‖sf4K Φ a h Y y ((q + 1 : ℕ) : ℝ)‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun q => ?_) hcube
    have hq3 : (1 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast Nat.succ_pos q)
    exact le_mul_of_one_le_left (norm_nonneg _) hq3
  have hKsum : Summable (fun q : ℕ => sf4K Φ a h Y y ((q + 1 : ℕ) : ℝ)) := hKsum_norm.of_norm
  have hCdiv_sum : Summable (fun d : ℕ => sf4C a d / (d : ℝ)) := (sf4C_div_summable ha).of_abs
  have htail_m : sf4M a - 6 / Real.pi ^ 2 * ∑ d ∈ Finset.Icc 1 D, sf4C a d / (d : ℝ) =
      ∑' d : ℕ, if D < d then 6 / Real.pi ^ 2 * (sf4C a d / (d : ℝ)) else 0 := by
    unfold sf4M
    rw [← mul_sub, ← hCdiv_sum.sum_add_tsum_compl (s := Finset.range (D + 1))]
    have hrange_eq : (∑ d ∈ Finset.range (D + 1), sf4C a d / (d : ℝ)) =
        ∑ d ∈ Finset.Icc 1 D, sf4C a d / (d : ℝ) := by
      rw [Finset.sum_range_succ', sf4C_zero, zero_div, add_zero]
      have hIcc : Finset.Icc 1 D = (Finset.range D).image (fun k => k + 1) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        constructor
        · intro ⟨h1, h2⟩; exact ⟨n - 1, by omega, by omega⟩
        · rintro ⟨k, hk, rfl⟩; omega
      rw [hIcc, Finset.sum_image (fun _ _ _ _ h => by omega)]
    rw [hrange_eq, add_sub_cancel_left, ← tsum_mul_left]
    rw [tsum_subtype ((Finset.range (D + 1) : Set ℕ)ᶜ) (fun d => (6 / Real.pi ^ 2) * (sf4C a d / (d : ℝ)))]
    refine tsum_congr (fun d => ?_)
    by_cases hd : D < d
    · have hmem : d ∈ ((Finset.range (D + 1) : Set ℕ)ᶜ) := by simp; omega
      rw [Set.indicator_of_mem hmem, ite_eq_left hd]
    · have hnot : d ∉ ((Finset.range (D + 1) : Set ℕ)ᶜ) := by simp; omega
      rw [Set.indicator_of_notMem hnot, ite_eq_right hd]
  have hterm2_sum : Summable (fun d : ℕ => if D < d then
      (sf4C a d : ℂ) * (((6 / (Real.pi ^ 2 * (d : ℝ)) : ℝ) : ℂ) * ∑' q : ℕ, sf4K Φ a h Y y ((q + 1 : ℕ) : ℝ)) else 0) := by
    have h1 : Summable (fun d : ℕ => if D < d then (6 / Real.pi ^ 2 * (sf4C a d / (d : ℝ)) : ℝ) else 0) :=
      Summable.of_norm_bounded ((sf4C_div_summable ha).mul_left (6 / Real.pi ^ 2)) (fun d => by
        split_ifs
        · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
        · rw [norm_zero]; positivity)
    have h2 : Summable (fun d : ℕ => ((if D < d then 6 / Real.pi ^ 2 * (sf4C a d / (d : ℝ)) else 0 : ℝ) : ℂ) *
        (∑' q : ℕ, sf4K Φ a h Y y ((q + 1 : ℕ) : ℝ))) :=
      (Complex.summable_ofReal.mpr h1).mul_right _
    refine h2.congr (fun d => ?_)
    split_ifs <;> push_cast <;> ring
  have hterm1_sum : Summable (fun d : ℕ => if D < d then
      (sf4C a d : ℂ) * ∑' n : ℕ, (((sf4Mu (n + 1)) ^ 2 : ℝ) : ℂ) * sf4K Φ a h Y y ((d * (n + 1) : ℕ) : ℝ) else 0) :=
    hdir1_sum.congr hrow_eq
  have hdiff_sum : Summable (fun d : ℕ => if D < d then (sf4C a d : ℂ) * sf10SdCent Φ a d h Y y else 0) := by
    refine (hterm1_sum.sub hterm2_sum).congr (fun d => ?_)
    unfold sf10SdCent; split_ifs <;> ring
  refine ⟨hdiff_sum, ?_⟩
  have hsum_q2 : Summable (fun q : ℕ => if q = 0 then (0 : ℂ) else
      ((sf4M a - 6 / Real.pi ^ 2 * ∑ d ∈ Finset.Icc 1 D, sf4C a d / (d : ℝ) : ℝ) : ℂ) *
        sf4K Φ a h Y y (q : ℝ)) := by
    rw [← summable_nat_add_iff 1]; simpa using hKsum.mul_left _
  have hsum_q1 : Summable (fun q : ℕ => if q = 0 then (0 : ℂ) else
      ((∑ d ∈ q.divisors, if D < d ∧ Squarefree (q / d) then sf4C a d else 0 : ℝ) : ℂ) *
        sf4K Φ a h Y y (q : ℝ)) := by
    have hG1 := sf10_G_weighted_summable (D := D) hΦ hsupp ha hh hY hy
    have hG2 : Summable (fun q : ℕ => if q = 0 then (0 : ℂ) else (sf10G a D q : ℂ) * sf4K Φ a h Y y (q : ℝ)) := by
      rw [← summable_nat_add_iff 1]; simpa using hG1.of_norm
    refine (hG2.add hsum_q2).congr (fun q => ?_)
    split_ifs with hq
    · simp
    · unfold sf10G; push_cast; ring
  have hNum_split : sf10Num Φ a D h Y y =
      (∑' q : ℕ, if q = 0 then (0 : ℂ) else
        ((∑ d ∈ q.divisors, if D < d ∧ Squarefree (q / d) then sf4C a d else 0 : ℝ) : ℂ) *
          sf4K Φ a h Y y (q : ℝ)) -
      (∑' q : ℕ, if q = 0 then (0 : ℂ) else
        ((sf4M a - 6 / Real.pi ^ 2 * ∑ d ∈ Finset.Icc 1 D, sf4C a d / (d : ℝ) : ℝ) : ℂ) *
          sf4K Φ a h Y y (q : ℝ)) := by
    rw [← hsum_q1.tsum_sub hsum_q2]
    unfold sf10Num; refine tsum_congr (fun q => ?_)
    split_ifs with hq
    · simp
    · unfold sf10G; push_cast; ring
  have hconst_eq : (∑' q : ℕ, if q = 0 then (0 : ℂ) else
      ((sf4M a - 6 / Real.pi ^ 2 * ∑ d ∈ Finset.Icc 1 D, sf4C a d / (d : ℝ) : ℝ) : ℂ) *
        sf4K Φ a h Y y (q : ℝ)) =
      ∑' d : ℕ, if D < d then
        (sf4C a d : ℂ) * (((6 / (Real.pi ^ 2 * (d : ℝ)) : ℝ) : ℂ) *
          ∑' q : ℕ, sf4K Φ a h Y y ((q + 1 : ℕ) : ℝ)) else 0 := by
    rw [hsum_q2.tsum_eq_zero_add]
    simp only [ite_true, zero_add, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false]
    rw [tsum_mul_left, htail_m, Complex.ofReal_tsum, ← tsum_mul_right]
    refine tsum_congr (fun d => ?_)
    split_ifs <;> push_cast <;> ring
  have hdir1_rw : (∑' d : ℕ, ∑' n : ℕ, f (d, n)) =
      ∑' d : ℕ, if D < d then (sf4C a d : ℂ) * ∑' n : ℕ, (((sf4Mu (n + 1)) ^ 2 : ℝ) : ℂ) *
        sf4K Φ a h Y y ((d * (n + 1) : ℕ) : ℝ) else 0 := tsum_congr hrow_eq
  rw [hNum_split, ← hdir2_eq, hdir1_eq, hdir1_rw, hconst_eq, ← hterm1_sum.tsum_sub hterm2_sum]
  refine tsum_congr (fun d => ?_)
  unfold sf10SdCent; split_ifs <;> ring

private lemma sf10_main_L2_bound {Φ W : ℝ → ℝ} (hΦ : ∀ n : ℕ, ContDiff ℝ n Φ)
    (hW : ∀ n : ℕ, ContDiff ℝ n W)
    (hsuppΦ : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → Φ x = 0)
    (hsuppW : ∀ x : ℝ, (x ∉ Set.Ioo (1 : ℝ) (3 / 2) → W x = 0) ∧ 0 ≤ W x ∧ W x ≤ 1)
    {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (h Y : ℝ) (a D : ℕ), 4 ≤ h → h ^ (5 / 2 : ℝ) ≤ Y → 1 ≤ a →
      let B : ℝ := C * (a : ℝ) ^ ξ *
        ((a : ℝ) ^ (-7 / 4 : ℝ) + h ^ (3 / 4 : ℝ) * Y ^ (-39 / 100 : ℝ) * (a : ℝ) ^ (-139 / 100 : ℝ))
      h ^ (3 / 2 : ℝ) * (∫ y : ℝ, W y * ‖sf10T Φ a D h Y y‖ ^ 2) ≤
        (B * ((max D 1 : ℕ) : ℝ) ^ (-1 / 8 : ℝ)) ^ 2 := by
  obtain ⟨Csd, hCsd, hsd⟩ := sf10_Sd_cent_L2 hΦ hsuppΦ
  obtain ⟨Cc, hCc, hctail⟩ := sf10C_tail_quarter_bound hξ
  let C : ℝ := (9 / 4 : ℝ) * Real.sqrt Csd * Cc
  refine ⟨C, by unfold C; positivity, ?_⟩
  intro h Y a D hh hY ha B
  have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have ha0 : (0 : ℝ) < (a : ℝ) := by linarith
  have hh0 : 0 < h := by linarith
  have hY0 : 0 < Y := lt_of_lt_of_le (Real.rpow_pos_of_pos hh0 _) hY
  let M : ℝ := ((a : ℝ) * h) ^ (1 / 4 : ℝ) + (a : ℝ) ^ (61 / 100 : ℝ) * h * Y ^ (-39 / 100 : ℝ)
  let Stail : ℝ := ∑' d : ℕ, if D < d then |sf4C a d| / (d : ℝ) ^ (1 / 4 : ℝ) else 0
  have hStail_sum := (hctail a D ha).1
  have hStail_le : Stail ≤ Cc * (a : ℝ) ^ ξ * ((max D 1 : ℕ) : ℝ) ^ (-1 / 8 : ℝ) := (hctail a D ha).2
  have hStail_nn : 0 ≤ Stail := tsum_nonneg (fun d => by split_ifs <;> positivity)
  let term : ℕ → ℝ → ℂ := fun d y => if D < d then (sf4C a d : ℂ) * sf10SdCent Φ a d h Y y else 0
  let F : ℕ → ℝ → ℝ := fun N y => ‖∑ d ∈ Finset.range N, term d y‖ ^ 2
  have hk_m : ∀ q : ℝ, Measurable (fun y : ℝ => sf4K Φ a h Y y q) := fun q => by
    unfold sf4K sf4H
    exact (sf4F_continuous hΦ hsuppΦ).measurable.comp
      (((measurable_const.div measurable_id).sub measurable_const).div
        (measurable_const.div (measurable_id.pow_const 2)))
  have hSd_meas : ∀ d : ℕ, Measurable (fun y : ℝ => sf10SdCent Φ a d h Y y) := fun d => by
    unfold sf10SdCent
    exact (Measurable.tsum (fun n => measurable_const.mul (hk_m _))).sub
      (measurable_const.mul (Measurable.tsum (fun q => hk_m _)))
  have hF_meas : ∀ N : ℕ, Measurable (F N) := fun N => by
    unfold F term
    refine (Measurable.norm (Finset.measurable_sum _ (fun d _ => ?_))).pow_const 2
    by_cases hd : D < d
    · simp only [hd, ite_true]; exact measurable_const.mul (hSd_meas d)
    · simp only [hd, ite_false]; exact measurable_const
  have hF_int_le : ∀ N : ℕ,
      (∫⁻ y in Set.Icc (1 : ℝ) (3 / 2), ENNReal.ofReal (F N y)) ≤
        ENNReal.ofReal (Csd * Stail ^ 2 * M ^ 2) := by
    intro N
    have hpt_cs : ∀ y : ℝ, F N y ≤ Stail * ∑ d ∈ Finset.range N,
        if D < d then |sf4C a d| * (d : ℝ) ^ (1 / 4 : ℝ) * ‖sf10SdCent Φ a d h Y y‖ ^ 2 else 0 := by
      intro y
      let S := (Finset.range N).filter (fun d => D < d)
      have hsum_eq : (∑ d ∈ Finset.range N, term d y) = ∑ d ∈ S, (sf4C a d : ℂ) * sf10SdCent Φ a d h Y y := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.range N) (fun d => D < d)]
        have hz : (∑ d ∈ (Finset.range N).filter (fun d => ¬ D < d), term d y) = 0 :=
          Finset.sum_eq_zero (fun d hd => by unfold term; exact ite_eq_right (Finset.mem_filter.mp hd).2)
        rw [hz, add_zero]
        exact Finset.sum_congr rfl (fun d hd => by unfold term; exact ite_eq_left (Finset.mem_filter.mp hd).2)
      have htri : ‖∑ d ∈ S, (sf4C a d : ℂ) * sf10SdCent Φ a d h Y y‖ ≤
          ∑ d ∈ S, |sf4C a d| * ‖sf10SdCent Φ a d h Y y‖ := by
        calc _ ≤ ∑ d ∈ S, ‖(sf4C a d : ℂ) * sf10SdCent Φ a d h Y y‖ := norm_sum_le _ _
          _ = ∑ d ∈ S, |sf4C a d| * ‖sf10SdCent Φ a d h Y y‖ :=
              Finset.sum_congr rfl (fun d _ => by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs])
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq S
        (fun d => Real.sqrt (|sf4C a d| / (d : ℝ) ^ (1 / 4 : ℝ)))
        (fun d => Real.sqrt (|sf4C a d| * (d : ℝ) ^ (1 / 4 : ℝ)) * ‖sf10SdCent Φ a d h Y y‖)
      have hprod : (∑ d ∈ S, Real.sqrt (|sf4C a d| / (d : ℝ) ^ (1 / 4 : ℝ)) *
          (Real.sqrt (|sf4C a d| * (d : ℝ) ^ (1 / 4 : ℝ)) * ‖sf10SdCent Φ a d h Y y‖)) =
          ∑ d ∈ S, |sf4C a d| * ‖sf10SdCent Φ a d h Y y‖ := by
        refine Finset.sum_congr rfl (fun d hd => ?_)
        have hd1 : 1 ≤ d := by have := (Finset.mem_filter.mp hd).2; omega
        have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
        have hsq : Real.sqrt (|sf4C a d| / (d : ℝ) ^ (1 / 4 : ℝ)) *
            Real.sqrt (|sf4C a d| * (d : ℝ) ^ (1 / 4 : ℝ)) = |sf4C a d| := by
          rw [← Real.sqrt_mul (by positivity)]
          have hmul : |sf4C a d| / (d : ℝ) ^ (1 / 4 : ℝ) * (|sf4C a d| * (d : ℝ) ^ (1 / 4 : ℝ)) = |sf4C a d| ^ 2 := by
            field_simp [(Real.rpow_pos_of_pos hd0 _).ne']
          rw [hmul, Real.sqrt_sq (abs_nonneg _)]
        rw [← mul_assoc, hsq]
      have h1 : (∑ d ∈ S, (Real.sqrt (|sf4C a d| / (d : ℝ) ^ (1 / 4 : ℝ))) ^ 2) ≤ Stail := by
        calc (∑ d ∈ S, (Real.sqrt (|sf4C a d| / (d : ℝ) ^ (1 / 4 : ℝ))) ^ 2)
            = ∑ d ∈ S, |sf4C a d| / (d : ℝ) ^ (1 / 4 : ℝ) :=
              Finset.sum_congr rfl (fun d _ => Real.sq_sqrt (by positivity))
          _ = ∑ d ∈ Finset.range N, if D < d then |sf4C a d| / (d : ℝ) ^ (1 / 4 : ℝ) else 0 := by
              rw [Finset.sum_filter]
          _ ≤ Stail := hStail_sum.sum_le_tsum (Finset.range N) (fun d _ => by split_ifs <;> positivity)
      have h2 : (∑ d ∈ S, (Real.sqrt (|sf4C a d| * (d : ℝ) ^ (1 / 4 : ℝ)) * ‖sf10SdCent Φ a d h Y y‖) ^ 2) =
          ∑ d ∈ Finset.range N, if D < d then |sf4C a d| * (d : ℝ) ^ (1 / 4 : ℝ) * ‖sf10SdCent Φ a d h Y y‖ ^ 2 else 0 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun d _ => ?_)
        split_ifs
        · rw [mul_pow, Real.sq_sqrt (by positivity)]
        · rfl
      rw [hprod, h2] at hcs
      unfold F; rw [hsum_eq]
      calc ‖∑ d ∈ S, (sf4C a d : ℂ) * sf10SdCent Φ a d h Y y‖ ^ 2
          ≤ (∑ d ∈ S, |sf4C a d| * ‖sf10SdCent Φ a d h Y y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
        _ ≤ (∑ d ∈ S, (Real.sqrt (|sf4C a d| / (d : ℝ) ^ (1 / 4 : ℝ))) ^ 2) * _ := hcs
        _ ≤ Stail * _ := mul_le_mul_of_nonneg_right h1 (Finset.sum_nonneg (fun d _ => by split_ifs <;> positivity))
    let gTerm : ℕ → ℝ → ℝ := fun d y =>
      if D < d then |sf4C a d| * (d : ℝ) ^ (1 / 4 : ℝ) * ‖sf10SdCent Φ a d h Y y‖ ^ 2 else 0
    have hgTerm_int : ∀ d ∈ Finset.range N, IntegrableOn (gTerm d) (Set.Icc (1 : ℝ) (3 / 2)) := by
      intro d _; unfold gTerm
      by_cases hd : D < d
      · simp only [hd, ite_true]
        exact ((hsd a d h Y ha (by omega) hh hY).1.const_mul (|sf4C a d| * (d : ℝ) ^ (1 / 4 : ℝ))).congr
          (Filter.Eventually.of_forall (fun _ => by ring))
      · simp only [hd, ite_false]; exact integrableOn_zero
    have hRHS_int : IntegrableOn (fun y => Stail * ∑ d ∈ Finset.range N, gTerm d y) (Set.Icc (1 : ℝ) (3 / 2)) :=
      (sf10_integrable_finset_sum (Finset.range N) gTerm hgTerm_int).const_mul Stail
    have hFN_int : IntegrableOn (F N) (Set.Icc (1 : ℝ) (3 / 2)) := by
      refine hRHS_int.mono' (hF_meas N).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y _
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hpt_cs y
    have hFN_real : (∫ y in Set.Icc (1 : ℝ) (3 / 2), F N y) ≤ Csd * Stail ^ 2 * M ^ 2 := by
      calc (∫ y in Set.Icc (1 : ℝ) (3 / 2), F N y)
          ≤ ∫ y in Set.Icc (1 : ℝ) (3 / 2), Stail * ∑ d ∈ Finset.range N, gTerm d y :=
            MeasureTheory.setIntegral_mono_on hFN_int hRHS_int measurableSet_Icc (fun y _ => hpt_cs y)
        _ = Stail * ∑ d ∈ Finset.range N, ∫ y in Set.Icc (1 : ℝ) (3 / 2), gTerm d y := by
            rw [integral_const_mul, sf10_integral_finset_sum (Finset.range N) gTerm hgTerm_int]
        _ ≤ Stail * ∑ d ∈ Finset.range N,
              if D < d then (Csd * M ^ 2) * (|sf4C a d| / (d : ℝ) ^ (1 / 4 : ℝ)) else 0 := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun d _ => ?_)) hStail_nn
            unfold gTerm
            by_cases hd : D < d
            · simp only [hd, ite_true]
              have hd1 : 1 ≤ d := by omega
              have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
              rw [show (fun y => |sf4C a d| * (d : ℝ) ^ (1 / 4 : ℝ) * ‖sf10SdCent Φ a d h Y y‖ ^ 2) =
                  fun y => (|sf4C a d| * (d : ℝ) ^ (1 / 4 : ℝ)) * ‖sf10SdCent Φ a d h Y y‖ ^ 2 by rfl,
                integral_const_mul]
              have hsd_bd := (hsd a d h Y ha hd1 hh hY).2
              have hcomb : (d : ℝ) ^ (1 / 4 : ℝ) * (d : ℝ) ^ (-(1 / 2 : ℝ)) = ((d : ℝ) ^ (1 / 4 : ℝ))⁻¹ := by
                rw [← Real.rpow_add hd0, ← Real.rpow_neg hd0.le]; norm_num
              calc (|sf4C a d| * (d : ℝ) ^ (1 / 4 : ℝ)) * ∫ y in Set.Icc (1 : ℝ) (3 / 2), ‖sf10SdCent Φ a d h Y y‖ ^ 2
                  ≤ (|sf4C a d| * (d : ℝ) ^ (1 / 4 : ℝ)) * (Csd * (d : ℝ) ^ (-(1 / 2 : ℝ)) * M ^ 2) :=
                    mul_le_mul_of_nonneg_left hsd_bd (by positivity)
                _ = (Csd * M ^ 2) * (|sf4C a d| * ((d : ℝ) ^ (1 / 4 : ℝ) * (d : ℝ) ^ (-(1 / 2 : ℝ)))) := by ring
                _ = (Csd * M ^ 2) * (|sf4C a d| / (d : ℝ) ^ (1 / 4 : ℝ)) := by
                    rw [hcomb, ← div_eq_mul_inv]
            · simp only [hd, ite_false, integral_zero, le_rfl]
        _ = Stail * (Csd * M ^ 2 * ∑ d ∈ Finset.range N, if D < d then |sf4C a d| / (d : ℝ) ^ (1 / 4 : ℝ) else 0) := by
            congr 1; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun d _ => by split_ifs <;> ring)
        _ ≤ Stail * (Csd * M ^ 2 * Stail) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (hStail_sum.sum_le_tsum (Finset.range N) (fun d _ => by split_ifs <;> positivity)) (by positivity)) hStail_nn
        _ = Csd * Stail ^ 2 * M ^ 2 := by ring
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hFN_int
      (Filter.Eventually.of_forall (fun _ => sq_nonneg _))]
    exact ENNReal.ofReal_le_ofReal hFN_real
  have hNum_lint : (∫⁻ y in Set.Icc (1 : ℝ) (3 / 2), ENNReal.ofReal (‖sf10Num Φ a D h Y y‖ ^ 2)) ≤
      ENNReal.ofReal (Csd * Stail ^ 2 * M ^ 2) := by
    have hlim : ∀ y ∈ Set.Icc (1 : ℝ) (3 / 2),
        ENNReal.ofReal (‖sf10Num Φ a D h Y y‖ ^ 2) =
          Filter.liminf (fun N => ENNReal.ofReal (F N y)) atTop := by
      intro y hy
      have hconv := sf10Num_eq_tsum_SdCent (D := D) hΦ hsuppΦ ha hh0 hY0 hy
      have htend : Tendsto (fun N => ∑ d ∈ Finset.range N, term d y) atTop (𝓝 (sf10Num Φ a D h Y y)) := by
        rw [hconv.2]; exact hconv.1.hasSum.tendsto_sum_nat
      have htend_sq : Tendsto (fun N => ENNReal.ofReal (F N y)) atTop (𝓝 (ENNReal.ofReal (‖sf10Num Φ a D h Y y‖ ^ 2))) :=
        (ENNReal.continuous_ofReal.tendsto _).comp ((continuous_pow 2).tendsto _ |>.comp (htend.norm))
      exact htend_sq.liminf_eq.symm
    calc (∫⁻ y in Set.Icc (1 : ℝ) (3 / 2), ENNReal.ofReal (‖sf10Num Φ a D h Y y‖ ^ 2))
        = ∫⁻ y in Set.Icc (1 : ℝ) (3 / 2), Filter.liminf (fun N => ENNReal.ofReal (F N y)) atTop :=
          MeasureTheory.setLIntegral_congr_fun measurableSet_Icc (fun y hy => hlim y hy)
      _ ≤ Filter.liminf (fun N => ∫⁻ y in Set.Icc (1 : ℝ) (3 / 2), ENNReal.ofReal (F N y)) atTop :=
          MeasureTheory.lintegral_liminf_le (fun N => ENNReal.continuous_ofReal.measurable.comp (hF_meas N))
      _ ≤ ENNReal.ofReal (Csd * Stail ^ 2 * M ^ 2) :=
          Filter.liminf_le_of_frequently_le' (Filter.Eventually.of_forall hF_int_le).frequently
  have hT_int := sf10_integrable_T (D := D) hΦ hW hsuppΦ hsuppW ha hh0 hY0
  have hNum_int : IntegrableOn (fun y => ‖sf10Num Φ a D h Y y‖ ^ 2) (Set.Icc (1 : ℝ) (3 / 2)) := by
    have hNum_meas : Measurable (fun y => ‖sf10Num Φ a D h Y y‖ ^ 2) := by
      unfold sf10Num
      refine (Measurable.norm (Measurable.tsum (fun q => ?_))).pow_const 2
      by_cases hq : q = 0
      · simp only [hq, ite_true]; exact measurable_const
      · simp only [hq, ite_false]; exact measurable_const.mul (hk_m (q : ℝ))
    have hlt : (∫⁻ y in Set.Icc (1 : ℝ) (3 / 2), ENNReal.ofReal (‖sf10Num Φ a D h Y y‖ ^ 2)) < ⊤ :=
      hNum_lint.trans_lt ENNReal.ofReal_lt_top
    refine ⟨hNum_meas.aestronglyMeasurable, ?_⟩
    simpa [MeasureTheory.hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (fun _ => sq_nonneg _))] using hlt
  have hNum_real : (∫ y in Set.Icc (1 : ℝ) (3 / 2), ‖sf10Num Φ a D h Y y‖ ^ 2) ≤ Csd * Stail ^ 2 * M ^ 2 := by
    have h1 := hNum_lint
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hNum_int
      (Filter.Eventually.of_forall (fun _ => sq_nonneg _))] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
  have hW_eq_Icc : (∫ y : ℝ, W y * ‖sf10T Φ a D h Y y‖ ^ 2) =
      ∫ y in Set.Icc (1 : ℝ) (3 / 2), W y * ‖sf10T Φ a D h Y y‖ ^ 2 := by
    rw [← MeasureTheory.integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun y => ?_))
    by_cases hy : y ∈ Set.Icc (1 : ℝ) (3 / 2)
    · rw [Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy]
      dsimp only
      rw [(hsuppW y).1 (fun h => hy ⟨h.1.le, h.2.le⟩), zero_mul]
  have hT_le_num : (∫ y : ℝ, W y * ‖sf10T Φ a D h Y y‖ ^ 2) ≤
      (81 / (16 * (a : ℝ) ^ 4 * h ^ 2)) * (Csd * Stail ^ 2 * M ^ 2) := by
    rw [hW_eq_Icc]
    have hpt : ∀ y ∈ Set.Icc (1 : ℝ) (3 / 2),
        W y * ‖sf10T Φ a D h Y y‖ ^ 2 ≤ (81 / (16 * (a : ℝ) ^ 4 * h ^ 2)) * ‖sf10Num Φ a D h Y y‖ ^ 2 := by
      intro y hy
      have hy0 : 0 < y := by linarith [hy.1]
      have hy2 : y ^ 2 ≤ 9 / 4 := by nlinarith [hy.1, hy.2]
      have hden_ge : (4 / 9 : ℝ) * (a : ℝ) ^ 2 * h ≤ ‖(((a : ℝ) * sf4H a h y : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by unfold sf4H; positivity)]
        unfold sf4H; rw [mul_div_assoc', le_div_iff₀ (sq_pos_of_pos hy0)]
        have hmul := mul_le_mul_of_nonneg_left hy2 (show 0 ≤ (4 / 9 : ℝ) * (a : ℝ) ^ 2 * h by positivity)
        linarith only [hmul, show (4 / 9 : ℝ) * (a : ℝ) ^ 2 * h * (9 / 4) = (a : ℝ) * ((a : ℝ) * h) by ring]
      have hden_sq : (16 / 81 : ℝ) * (a : ℝ) ^ 4 * h ^ 2 ≤ ‖(((a : ℝ) * sf4H a h y : ℝ) : ℂ)‖ ^ 2 := by
        have hsq := pow_le_pow_left₀ (by positivity) hden_ge 2
        linarith only [hsq, show ((4 / 9 : ℝ) * (a : ℝ) ^ 2 * h) ^ 2 = (16 / 81 : ℝ) * (a : ℝ) ^ 4 * h ^ 2 by ring]
      have hTsq : ‖sf10T Φ a D h Y y‖ ^ 2 ≤ (81 / (16 * (a : ℝ) ^ 4 * h ^ 2)) * ‖sf10Num Φ a D h Y y‖ ^ 2 := by
        unfold sf10T; rw [norm_div, div_pow]
        calc ‖sf10Num Φ a D h Y y‖ ^ 2 / ‖(((a : ℝ) * sf4H a h y : ℝ) : ℂ)‖ ^ 2
            ≤ ‖sf10Num Φ a D h Y y‖ ^ 2 / ((16 / 81 : ℝ) * (a : ℝ) ^ 4 * h ^ 2) :=
              div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden_sq
          _ = (81 / (16 * (a : ℝ) ^ 4 * h ^ 2)) * ‖sf10Num Φ a D h Y y‖ ^ 2 := by ring
      calc W y * ‖sf10T Φ a D h Y y‖ ^ 2 ≤ 1 * ‖sf10T Φ a D h Y y‖ ^ 2 := mul_le_mul_of_nonneg_right (hsuppW y).2.2 (sq_nonneg _)
        _ = ‖sf10T Φ a D h Y y‖ ^ 2 := one_mul _
        _ ≤ (81 / (16 * (a : ℝ) ^ 4 * h ^ 2)) * ‖sf10Num Φ a D h Y y‖ ^ 2 := hTsq
    calc (∫ y in Set.Icc (1 : ℝ) (3 / 2), W y * ‖sf10T Φ a D h Y y‖ ^ 2)
        ≤ ∫ y in Set.Icc (1 : ℝ) (3 / 2), (81 / (16 * (a : ℝ) ^ 4 * h ^ 2)) * ‖sf10Num Φ a D h Y y‖ ^ 2 :=
          MeasureTheory.setIntegral_mono_on hT_int.integrableOn (hNum_int.const_mul _) measurableSet_Icc hpt
      _ = (81 / (16 * (a : ℝ) ^ 4 * h ^ 2)) * ∫ y in Set.Icc (1 : ℝ) (3 / 2), ‖sf10Num Φ a D h Y y‖ ^ 2 :=
          integral_const_mul _ _
      _ ≤ (81 / (16 * (a : ℝ) ^ 4 * h ^ 2)) * (Csd * Stail ^ 2 * M ^ 2) :=
          mul_le_mul_of_nonneg_left hNum_real (by positivity)
  have hM_scale : (h ^ (3 / 4 : ℝ) / ((a : ℝ) ^ 2 * h)) * M =
      (a : ℝ) ^ (-7 / 4 : ℝ) + h ^ (3 / 4 : ℝ) * Y ^ (-39 / 100 : ℝ) * (a : ℝ) ^ (-139 / 100 : ℝ) := by
    unfold M
    rw [mul_add, Real.mul_rpow ha0.le hh0.le]
    congr 1
    · have ha_eq : (a : ℝ) ^ (1 / 4 : ℝ) / (a : ℝ) ^ 2 = (a : ℝ) ^ (-7 / 4 : ℝ) := by
        rw [show (a : ℝ) ^ 2 = (a : ℝ) ^ ((2 : ℕ) : ℝ) by rw [Real.rpow_natCast], ← Real.rpow_sub ha0]; norm_num
      have hh_eq : h ^ (3 / 4 : ℝ) * h ^ (1 / 4 : ℝ) / h = 1 := by
        rw [← Real.rpow_add hh0, show (3 / 4 : ℝ) + 1 / 4 = 1 by norm_num, Real.rpow_one, div_self hh0.ne']
      calc h ^ (3 / 4 : ℝ) / ((a : ℝ) ^ 2 * h) * ((a : ℝ) ^ (1 / 4 : ℝ) * h ^ (1 / 4 : ℝ))
          = ((a : ℝ) ^ (1 / 4 : ℝ) / (a : ℝ) ^ 2) * (h ^ (3 / 4 : ℝ) * h ^ (1 / 4 : ℝ) / h) := by ring
        _ = (a : ℝ) ^ (-7 / 4 : ℝ) * 1 := by rw [ha_eq, hh_eq]
        _ = (a : ℝ) ^ (-7 / 4 : ℝ) := mul_one _
    · have ha_eq : (a : ℝ) ^ (61 / 100 : ℝ) / (a : ℝ) ^ 2 = (a : ℝ) ^ (-139 / 100 : ℝ) := by
        rw [show (a : ℝ) ^ 2 = (a : ℝ) ^ ((2 : ℕ) : ℝ) by rw [Real.rpow_natCast], ← Real.rpow_sub ha0]; norm_num
      calc h ^ (3 / 4 : ℝ) / ((a : ℝ) ^ 2 * h) * ((a : ℝ) ^ (61 / 100 : ℝ) * h * Y ^ (-39 / 100 : ℝ))
          = h ^ (3 / 4 : ℝ) * Y ^ (-39 / 100 : ℝ) * ((a : ℝ) ^ (61 / 100 : ℝ) / (a : ℝ) ^ 2) * (h / h) := by ring
        _ = h ^ (3 / 4 : ℝ) * Y ^ (-39 / 100 : ℝ) * (a : ℝ) ^ (-139 / 100 : ℝ) := by
            rw [ha_eq, div_self hh0.ne', mul_one]
  have hh32 : h ^ (3 / 2 : ℝ) = (h ^ (3 / 4 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast (h ^ (3 / 4 : ℝ)) 2, ← Real.rpow_mul hh0.le]; norm_num
  have hStail_sq : Stail ^ 2 ≤ (Cc * (a : ℝ) ^ ξ * ((max D 1 : ℕ) : ℝ) ^ (-1 / 8 : ℝ)) ^ 2 :=
    pow_le_pow_left₀ hStail_nn hStail_le 2
  calc h ^ (3 / 2 : ℝ) * (∫ y : ℝ, W y * ‖sf10T Φ a D h Y y‖ ^ 2)
      ≤ h ^ (3 / 2 : ℝ) * ((81 / (16 * (a : ℝ) ^ 4 * h ^ 2)) * (Csd * Stail ^ 2 * M ^ 2)) :=
        mul_le_mul_of_nonneg_left hT_le_num (by positivity)
    _ ≤ h ^ (3 / 2 : ℝ) * ((81 / (16 * (a : ℝ) ^ 4 * h ^ 2)) *
          (Csd * (Cc * (a : ℝ) ^ ξ * ((max D 1 : ℕ) : ℝ) ^ (-1 / 8 : ℝ)) ^ 2 * M ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hStail_sq hCsd.le) (sq_nonneg M))
          (by positivity)) (by positivity)
    _ = ((9 / 4 : ℝ) * Real.sqrt Csd * (Cc * (a : ℝ) ^ ξ * ((max D 1 : ℕ) : ℝ) ^ (-1 / 8 : ℝ)) *
          ((h ^ (3 / 4 : ℝ) / ((a : ℝ) ^ 2 * h)) * M)) ^ 2 := by
        rw [hh32, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, div_pow, mul_pow,
          Real.sq_sqrt hCsd.le]
        ring
    _ = (B * ((max D 1 : ℕ) : ℝ) ^ (-1 / 8 : ℝ)) ^ 2 := by
        rw [hM_scale]; unfold B C; ring

end
end Conjectures.TriangleLogSaving.SF10V2Aux

open Conjectures.TriangleLogSaving.SF4V2
open Conjectures.TriangleLogSaving.SF10V2Aux

theorem Conjectures.TriangleLogSaving.SF10V2 : (∀ Φ W : ℝ → ℝ, (∀ order : ℕ, ContDiff ℝ order Φ) → (∀ order : ℕ, ContDiff ℝ order W) →
 (∀ x : ℝ, (x ∉ Set.Ioo (1:ℝ) 2 → Φ x = 0) ∧
   (x ∉ Set.Ioo (1:ℝ) (3/2) → W x = 0) ∧ 0 ≤ W x ∧ W x ≤ 1) →
 (∃ x, Φ x ≠ 0) → (∃ x, 0 < W x) →
let v : ℕ → ℕ → ℝ := fun a q =>
  if 0 < q ∧ Squarefree q ∧ Nat.Coprime q a then ((q:ℝ)/(Nat.totient q:ℝ))^2 else 0
let c : ℕ → ℕ → ℝ := fun a n => if n = 0 then 0 else
  ∏ p ∈ n.primeFactors, (-1:ℝ)^(n.factorization p - 1) *
    ((if p ∣ a then 0 else ((p:ℝ)/((p:ℝ)-1))^2) - 1)
let m : ℕ → ℝ := fun a => 6 / Real.pi^2 * ∑' d : ℕ, c a d / (d:ℝ)
let e : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x : ℂ))
let F : ℝ → ℂ := fun x => ∫ z : ℝ, (Φ z:ℂ)*e (-2*Real.pi*z*x)
let H : ℕ → ℝ → ℝ → ℝ := fun a h y => (a:ℝ)*h/y^2
let k : ℕ → ℝ → ℝ → ℝ → ℝ → ℂ := fun a h Y y q =>
  F (((a:ℝ)*Y/y-q)/H a h y)
(∀ a : ℕ, 1 ≤ a → Summable (fun d : ℕ => |c a d/(d:ℝ)|) ∧
  ∀ h Y y : ℝ, 0 < h → 0 < Y → y ∈ Set.Icc (1:ℝ) (3/2) →
   Summable (fun q : ℕ => ‖((v a (q+1)-m a:ℝ):ℂ)*k a h Y y (q+1:ℕ)‖)) ∧
(let U : ℕ → ℝ → ℝ → ℝ → ℂ := fun a h Y y =>
  (∑' q : ℕ, if q = 0 then (0:ℂ) else ((v a q-m a:ℝ):ℂ)*k a h Y y q) /
   (((a:ℝ)*H a h y:ℝ):ℂ)
∀ ξ : ℝ, 0 < ξ → ∃ C h₀ : ℝ, 0 < C ∧ 2 ≤ h₀ ∧ ∀ h : ℝ, h₀ ≤ h →
∀ Y : ℝ, h^(5/2:ℝ) ≤ Y → Y ≤ h^(9/2:ℝ) →
∀ a D : ℕ, 1 ≤ a → 1 ≤ D →
 let G : ℕ → ℝ := fun q =>
   (∑ d ∈ q.divisors, if D < d ∧ Squarefree (q/d) then c a d else 0)
    - (m a - 6/Real.pi^2*(∑ d ∈ Finset.Icc 1 D, c a d/(d:ℝ)))
 let T : ℝ → ℂ := fun y =>
   (∑' q : ℕ, if q = 0 then (0:ℂ) else (G q:ℂ)*k a h Y y q) / (((a:ℝ)*H a h y:ℝ):ℂ)
 let B := C*(a:ℝ)^ξ*((a:ℝ)^(-7/4:ℝ)+h^(3/4:ℝ)*Y^(-39/100:ℝ)*(a:ℝ)^(-139/100:ℝ))
 let norm : (ℝ → ℂ) → ℝ := fun f => h^(3/2:ℝ)*(∫ y : ℝ, W y*‖f y‖^2)
 (∀ y ∈ Set.Icc (1:ℝ) (3/2), Summable (fun q : ℕ => ‖(G (q+1):ℂ)*k a h Y y (q+1:ℕ)‖)) ∧
 MeasureTheory.Integrable (fun y => W y*‖U a h Y y‖^2) ∧
 MeasureTheory.Integrable (fun y => W y*‖T y‖^2) ∧
 norm (U a h Y) ≤ B^2 ∧ norm T ≤ (B*(D:ℝ)^(-1/8:ℝ))^2)) := by
  intro Φ W hΦ hW hsupp _hΦne _hWpos
  have hsuppΦ : ∀ x : ℝ, x ∉ Set.Ioo (1 : ℝ) 2 → Φ x = 0 := fun x hx => (hsupp x).1 hx
  have hsuppW : ∀ x : ℝ, (x ∉ Set.Ioo (1 : ℝ) (3 / 2) → W x = 0) ∧ 0 ≤ W x ∧ W x ≤ 1 :=
    fun x => (hsupp x).2
  refine ⟨?_, ?_⟩
  · intro a ha
    refine ⟨sf4C_div_summable ha, ?_⟩
    intro h Y y hh _hY hy
    exact sf4K_weighted_summable hΦ hsuppΦ ha hh hy
  · intro _U ξ hξ
    obtain ⟨C, hC, hmain⟩ := sf10_main_L2_bound hΦ hW hsuppΦ hsuppW hξ
    refine ⟨C, 4, hC, by norm_num, ?_⟩
    intro h hh Y hY _hYhi a D ha hD G T B norm
    have hh0 : 0 < h := by linarith
    have hY0 : 0 < Y := lt_of_lt_of_le (Real.rpow_pos_of_pos hh0 _) hY
    have hU_eq : ∀ y : ℝ, _U a h Y y = sf10T Φ a 0 h Y y := by
      intro y
      dsimp only [_U, sf10T, sf10Num]
      congr 1
      refine tsum_congr (fun q => ?_)
      by_cases hq : q = 0
      · simp [hq]
      · simp only [hq, ite_false]
        rw [sf10G_zero a (by omega)]
        rfl
    have hT_eq : ∀ y : ℝ, T y = sf10T Φ a D h Y y := fun _ => rfl
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro y hy
      exact sf10_G_weighted_summable hΦ hsuppΦ ha hh0 hY0 hy
    · simp_rw [hU_eq]
      exact sf10_integrable_T hΦ hW hsuppΦ hsuppW (D := 0) ha hh0 hY0
    · simp_rw [hT_eq]
      exact sf10_integrable_T hΦ hW hsuppΦ hsuppW (D := D) ha hh0 hY0
    · have h0 := hmain h Y a 0 hh hY ha
      have hmax0 : (((max 0 1 : ℕ) : ℝ) ^ (-1 / 8 : ℝ)) = 1 := by simp
      dsimp only [norm, B]
      simp_rw [hU_eq]
      simpa only [hmax0, mul_one] using h0
    · have hD_bd := hmain h Y a D hh hY ha
      have hmaxD : max D 1 = D := max_eq_left hD
      dsimp only [norm, B]
      simp_rw [hT_eq]
      simpa only [hmaxD] using hD_bd
