import Conjectures.Goldbach.DswCubic.RoughDiscrepancy
import Conjectures.TwinPrimes.OddtwinFourMarginCell.Weighted
import Conjectures.TwinPrimes.OddtwinMinimalPrimeCell.Peel
import Conjectures.TwinPrimes.OddtwinSievedAffineFibers.Average
import Conjectures.TwinPrimes.OddtwinSievedAffineFibers.MeanSieve
import Conjectures.TwinPrimes.OddtwinSievedAffineFibers.RectBound
import Conjectures.TwinPrimes.OddtwinHalfIntermediateSwap.Parts
import Conjectures.TwinPrimes.OddtwinMinimalPrimeCell.Bridge
import Conjectures.TwinPrimes.OddtwinLowUnsignedFourSquare.Limit
import Conjectures.TwinPrimes.OddtwinLowUnsignedCounts.Far

section
/- Adapted from DswCubic.Prop26Bridge and OddtwinFourMarginCell.Weighted
   in CGandGameEngineLearner/goldbach-proofs, Apache License 2.0,
   and FruitG1Affine.PrimeBand.rect_bound. The estimate here is directed. -/

namespace FruitG1Affine.Even

open scoped Classical Polynomial
open Polynomial OddtwinFourMarginCellProof
open DswCubicOT.AsymmetricRough DswCubicOT.RoughDiscrepancy
open DswCubicOT.Char3ClosureAssembly
open DswCubicOT (admissibleShift)
open OddTwin (singularSeries singularSeries_pos)
open Conjectures.Goldbach.DswProp26Bridge

noncomputable section

private theorem pairRough_iff_dswRough {K : Type} [Field K] [Fintype K] {n y : ℕ}
    {slope : Kˣ} {h : K[X]} (hh : h ∈ admissibleShift K n slope) (A : DswCubicOT.M K n) :
    let X : K[X] := A.1
    let Y := DswCubicOT.affine K slope h X
    (X ∈ DswCubicOT.Rough K n y ∧
      Y ∈ DswCubicOT.Rough K n y ∧ Squarefree (X * Y)) ↔
      dswRough K y (X * Y) := by
  dsimp only
  have hYm : DswCubicOT.affine K slope h A.1 ∈ DswCubicOT.M K n :=
    (DswCubicOT.affine_mem_M_iff K hh).mpr A.2
  constructor
  · rintro ⟨hXr, hYr, hsq⟩
    refine ⟨hsq, fun P hPu hPi hdvd => ?_⟩
    obtain ⟨hPm, hPd⟩ := mem_dswUpto_iff.mp hPu
    rcases hPi.prime.dvd_mul.mp hdvd with hPX | hPY
    · exact not_lt.mpr hPd (hXr.2.2 P ⟨hPm, hPi⟩ hPX)
    · exact not_lt.mpr hPd (hYr.2.2 P ⟨hPm, hPi⟩ hPY)
  · rintro ⟨hsq, hav⟩
    have hXsq : Squarefree A.1 := hsq.squarefree_of_dvd (dvd_mul_right _ _)
    have hYsq : Squarefree (DswCubicOT.affine K slope h A.1) := hsq.squarefree_of_dvd (dvd_mul_left _ _)
    refine ⟨⟨A.2, hXsq, fun P ⟨hPm, hPi⟩ hPX => lt_of_not_ge (fun hPd =>
        hav P (mem_dswUpto_iff.mpr ⟨hPm, hPd⟩) hPi (dvd_mul_of_dvd_left hPX _))⟩,
      ⟨hYm, hYsq, fun P ⟨hPm, hPi⟩ hPY => lt_of_not_ge (fun hPd =>
        hav P (mem_dswUpto_iff.mpr ⟨hPm, hPd⟩) hPi (dvd_mul_of_dvd_right hPY _))⟩,
      hsq⟩

variable {F : Type} [Field F] [Fintype F]

private def realSum (n y : ℕ) (s : Fˣ) (h : F[X]) (f g : Multiset ℕ → ℝ) : ℝ :=
  ∑ P ∈ dswM F n,
    let Q := C (s : F) * P + h
    if dswRough F y (P * Q) then f (factorDegreeType P) * g (factorDegreeType Q) else 0

private lemma sum_eq {n : ℕ} {s : Fˣ} {h : F[X]} (hh : h ∈ admissibleShift F n s)
    (y : ℕ) (f g : Multiset ℕ → ℝ) :
    pairSum n y y s h (fun P Q => f (factorDegreeType P) * g (factorDegreeType Q)) =
      realSum n y s h f g := by
  unfold pairSum realSum
  refine Finset.sum_bij (fun (A : DswCubicOT.M F n) _ => A.1)
    (fun A _ => mem_dswM_iff.mpr A.2) (fun _ _ _ _ heq => Subtype.ext heq)
    (fun P hP => ⟨⟨P, mem_dswM_iff.mp hP⟩, Finset.mem_univ _, rfl⟩) (fun A _ => ?_)
  exact if_congr (pairRough_iff_dswRough (y := y) hh A) rfl rfl

set_option maxHeartbeats 1200000 in
private lemma scale {κ ε : ℝ} {n y : ℕ} {s : Fˣ} {h : F[X]}
    (hq : 3 ≤ Fintype.card F) (hε : 0 < ε) (hn : 0 < n)
    (hh' : h ∈ admissibleShift F n s) (hy : roughCutoff κ n = y)
    (f g : Multiset ℕ → ℝ)
    (hr : |realSum n y s h f g| ≤
      ε * singularSeries F 1 * (Fintype.card F : ℝ)^n *
        ((y : ℝ) + 1)^2 * dswDensity F y h / (n : ℝ)^2) :
    |empiricalPairMeasure F κ n s h f g| ≤ ε := by
  have hh : h ≠ 0 := hh'.1
  have hq' : 2 < Fintype.card F := by omega
  have hs1 : 0 < singularSeries F 1 := singularSeries_pos F hq' one_ne_zero
  have hsh : 0 < singularSeries F h := singularSeries_pos F hq' hh
  have hqpos : 0 < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos (α := F)
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast hn
  have hscale : 0 < (n : ℝ)^2 / ((Fintype.card F : ℝ)^n * singularSeries F h) := by
    positivity
  have hs : DswCubicOT.singularSeries F h = singularSeries F h := rfl
  rw [empiricalPairMeasure, hs, hy, sum_eq hh', abs_mul, abs_of_pos hscale]
  refine (mul_le_mul_of_nonneg_left hr hscale.le).trans ?_
  calc
    _ = (ε * singularSeries F 1 / singularSeries F h) *
        (((y : ℝ) + 1)^2 * dswDensity F y h) := by
      field_simp [hnpos.ne', (pow_pos hqpos n).ne', hsh.ne']
    _ ≤ (ε * singularSeries F 1 / singularSeries F h) *
        ((singularSeries F 1)⁻¹ * singularSeries F h) :=
      mul_le_mul_of_nonneg_left (density_mul_y_succ_sq_le hq y hh) (by positivity)
    _ = ε := by field_simp [hs1.ne', hsh.ne']

set_option maxHeartbeats 1500000 in
theorem normalize (hq : 3 ≤ Fintype.card F) (f g : ℕ → Multiset ℕ → ℝ)
    (bound : ∀ ε : ℝ, 0 < ε → ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
      ∀ᶠ n : ℕ in Filter.atTop,
        let y := ⌊κ * (n : ℝ)⌋₊
        ∀ (s : Fˣ) (h : F[X]), h ≠ 0 → h - C (1 - (s : F)) * X ^ n ∈ dswV F n →
          ‖∑ P ∈ dswM F n,
            let Q := C (s : F) * P + h
            if dswRough F y (P * Q) then
              (f n (factorDegreeType P) : ℂ) * (g n (factorDegreeType Q) : ℂ)
            else 0‖ ≤
          ε * (Fintype.card F : ℝ)^n * ((y : ℝ) + 1)^2 * dswDensity F y h / (n : ℝ)^2) :
    VanishesUniformly (F := F) (fun κ n s h =>
      empiricalPairMeasure F κ n s h (f n) (g n)) := by
  intro ε hε
  have hs1 : 0 < singularSeries F 1 := singularSeries_pos F (by omega) one_ne_zero
  obtain ⟨k, hk, H⟩ := bound (ε * singularSeries F 1) (mul_pos hε hs1)
  refine ⟨min k (1/2), by positivity, fun κ hκ hκk => ?_⟩
  have hκ1 : κ < 1 := lt_of_le_of_lt (hκk.trans (min_le_right _ _)) (by norm_num)
  filter_upwards [H κ hκ (hκk.trans (min_le_left _ _)),
    Filter.eventually_ge_atTop (1 : ℕ)] with n hemp hn s h hh
  refine scale hq hε hn hh (roughCutoff_eq_floor hκ1 hn) (f n) (g n) ?_
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  dsimp only [realSum]
  simp only [Complex.ofReal_sum, apply_ite Complex.ofReal, Complex.ofReal_mul, Complex.ofReal_zero]
  exact hemp s h hh.1 (mem_dswV_iff.mpr hh.2)

end
end FruitG1Affine.Even
end

section
/- Adapted from CGandGameEngineLearner/goldbach-proofs, Apache License 2.0,
   OddtwinMinimalPrimeCell.Peel. The input on the first variable is any
   type weight supported on shapes with a degree strictly below d*n.
   The sign and the full affine weight of the second mark are retained. -/

namespace FruitG1Affine.Even

open MinimalCell
open Polynomial Finset UniqueFactorizationMonoid FqtShort TubeSieve
open OddtwinEightTail EightSecondProof EightSecondSubband
open scoped Classical

noncomputable section

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem low_emp (F : Type) [Field F] [Fintype F] (ho : Odd (Fintype.card F))
    (a b d : ℝ) (ha : 0 < a) (hab : a < b) (hb : b < 1/2)
    (hd0 : 0 < d) (hd4 : 4*d < 1+a) (hdU : d + 2*b < 1)
    (w : ℕ → Multiset ℕ → ℝ) (hP_bd : ∀ n m, |w n m| ≤ 6 * (2:ℝ)^m.card)
    (hw : ∀ (n : ℕ) (m : Multiset ℕ), (∀ j ∈ m, d * (n:ℝ) ≤ (j:ℝ)) → w n m = 0)
    (c : ℝ) (hc : 0 ≤ c) (hc1 : c ≤ 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
      ∀ᶠ n in Filter.atTop, ∀ (s : Fˣ) (h : Polynomial F),
        (h ≠ 0 ∧ h - Polynomial.C (1 - (s : F)) * Polynomial.X ^ n ∈ Polynomial.degreeLT F n) →
        |empRaw κ n s h (w n) (scaledA a b c n)| ≤ ε := by
  have hp : 3 ≤ ringChar F := by
    have hp₂ := (CharP.char_is_prime F (ringChar F)).two_le
    have hn : ringChar F ≠ 2 := by
      intro ht
      have heven := (FiniteField.even_card_iff_char_two (F := F)).mp ht
      have hodd := Nat.odd_iff.mp ho
      omega
    omega
  letI : OddCarrier.Data (ringChar F) := DswLeastPrime.mkOddData3 F _ hp
  have hbpos : 0 < b := ha.trans hab
  have hs1 : 0 < TubeSieve.sing (1 : Polynomial F) := TubeSieve.sing_pos ho one_ne_zero
  have hA_eq (n : ℕ) (m : Multiset ℕ) :
      scaledA a b c n m =
      ∑ S : Finset ↥(EightSecondProof.mLabels m),
        let t := ∑ x ∈ S, EightSecondProof.mWt n m x
        if t ∈ Set.Ico a b then
          (if t = 1 / 2 then (1 : ℝ) / 2 else 1) * ((t - c) / ((1 : ℝ))) * (-1 : ℝ) ^ Sᶜ.card
        else 0 := rfl
  have hA_bd : ∀ n m, |scaledA a b c n m| ≤ (2 : ℝ) ^ m.card := fun n m =>
    scaled_A_bound a b ha hb n c hc hc1 m
  obtain ⟨k_tail, hk_tail, htail_main⟩ :=
    OddtwinEightTail.high_omega_tail_vanish (F := F) ho (by norm_num : (0 : ℝ) ≤ 6)
      (f := w) (g := scaledA a b c) hP_bd hA_bd (by positivity : 0 < ε / 2)
  let ε_b : ℝ := (ε / 2) * TubeSieve.sing (1 : Polynomial F) / 12
  have hε_b : 0 < ε_b := by unfold ε_b; positivity
  obtain ⟨k_body, hk_body, hbody_main⟩ :=
    EightSecondSubband.target_real_subband_bound_96 d a b ε_b hd0 ha hab hb hd4 hdU hε_b
  let k : ℝ := min (min k_tail (k_body / 2)) (1 / 10)
  have hk : 0 < k := by unfold k; positivity
  refine ⟨k, hk, fun κ hκ0 hκk => ?_⟩
  have hκ_tail : κ ≤ k_tail := hκk.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hκ_body : κ < k_body := by
    have h1 : κ ≤ k_body / 2 := hκk.trans ((min_le_left _ _).trans (min_le_right _ _))
    linarith
  have hκ10 : κ ≤ 1 / 10 := hκk.trans (min_le_right _ _)
  obtain ⟨N_body, hN_body⟩ := hbody_main κ hκ0 hκ_body
  obtain ⟨N_ab, hN_ab⟩ := exists_nat_gt (2 / (b - a))
  filter_upwards [htail_main κ hκ0 hκ_tail, Filter.eventually_ge_atTop (max N_body 100),
    Filter.eventually_ge_atTop N_ab] with n htail_n hn hn_ab
  have hn_body : N_body ≤ n := (le_max_left _ _).trans hn
  have hn100 : 100 ≤ n := (le_max_right _ _).trans hn
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hy_cut : min ⌊κ * (n : ℝ)⌋₊ (n - 1) = ⌊κ * (n : ℝ)⌋₊ := by
    have h1 : (⌊κ * (n : ℝ)⌋₊ : ℝ) ≤ κ * (n : ℝ) := Nat.floor_le (by positivity)
    have hn100' : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
    have h2 : (⌊κ * (n : ℝ)⌋₊ : ℝ) ≤ (n : ℝ) - 1 := by nlinarith only [h1, hκ10, hn100']
    have h3 : ⌊κ * (n : ℝ)⌋₊ ≤ n - 1 := by
      have : ⌊κ * (n : ℝ)⌋₊ + 1 ≤ n := by
        exact_mod_cast (show (⌊κ * (n : ℝ)⌋₊ : ℝ) + 1 ≤ (n : ℝ) by linarith only [h2])
      omega
    exact min_eq_left h3
  set y0 : ℕ := ⌊κ * (n : ℝ)⌋₊
  intro s h hgood
  obtain ⟨hh0, hh_degLT⟩ := hgood
  have hsh : 0 < TubeSieve.sing h := TubeSieve.sing_pos ho hh0
  have hq_pos : 0 < FqtShort.orderF F := FqtShort.order_pos
  have hpre_nn : 0 ≤ (n : ℝ) ^ 2 / (FqtShort.orderF F ^ n * TubeSieve.sing h) := by positivity
  have hsum_mon :
      empRaw κ n s h (w n) (scaledA a b c n) =
      (n : ℝ) ^ 2 / (FqtShort.orderF F ^ n * TubeSieve.sing h) *
        ∑ X ∈ FqtShort.mon F n,
          let Y := Polynomial.C (s : F) * X + h
          if Y.Monic ∧ Y.natDegree = n ∧ Squarefree (X * Y) ∧
              (∀ j ∈ TubeSieve.shape X, y0 < j) ∧ (∀ j ∈ TubeSieve.shape Y, y0 < j)
          then w n (TubeSieve.shape X) * scaledA a b c n (TubeSieve.shape Y)
          else 0 := by
    unfold empRaw
    dsimp only
    rw [TubeSieve.series_eq h]
    congr 1
    refine (TubeSieve.mon_sum n (fun X =>
      let Y := Polynomial.C (s : F) * X + h
      if Y.Monic ∧ Y.natDegree = n ∧ Squarefree (X * Y) ∧
          (∀ j ∈ TubeSieve.shape X, min ⌊κ * n⌋₊ (n - 1) < j) ∧
          (∀ j ∈ TubeSieve.shape Y, min ⌊κ * n⌋₊ (n - 1) < j)
      then w n (TubeSieve.shape X) * scaledA a b c n (TubeSieve.shape Y)
      else 0)).trans ?_
    refine Finset.sum_congr rfl fun X _ => ?_
    rw [hy_cut]
  rw [hsum_mon]
  let M_cut : ℝ := 6 * (κ⁻¹ ^ 12) ^ 8
  have hM_pos : 0 < M_cut := by unfold M_cut; positivity
  let f_norm : Multiset ℕ → ℝ := fun m =>
    if (2 : ℝ) ^ m.card ≤ (κ⁻¹ ^ 12) ^ 8 then w n m / M_cut else 0
  have hf_norm : ∀ m, |f_norm m| ≤ 1 := fun m => by
    dsimp only [f_norm]
    split_ifs with hle
    · rw [abs_div, abs_of_pos hM_pos]
      refine div_le_one_of_le₀ ?_ hM_pos.le
      exact (hP_bd n m).trans (by unfold M_cut; exact mul_le_mul_of_nonneg_left hle (by norm_num))
    · norm_num
  let bodySum : ℝ :=
    ∑ X ∈ FqtShort.mon F n,
      let Y := Polynomial.C (s : F) * X + h
      if Y.Monic ∧ Y.natDegree = n ∧ Squarefree (X * Y) ∧
          (∀ j ∈ TubeSieve.shape X, y0 < j) ∧ (∀ j ∈ TubeSieve.shape Y, y0 < j)
      then (M_cut * f_norm (TubeSieve.shape X)) * scaledA a b c n (TubeSieve.shape Y)
      else 0
  let tailSum : ℝ :=
    ∑ X ∈ FqtShort.mon F n,
      let Y := Polynomial.C (s : F) * X + h
      if Y.Monic ∧ Y.natDegree = n ∧ Squarefree (X * Y) ∧
          (∀ j ∈ TubeSieve.shape X, y0 < j) ∧ (∀ j ∈ TubeSieve.shape Y, y0 < j) ∧
          (κ⁻¹ ^ 12) ^ 8 < (2 : ℝ) ^ (TubeSieve.shape X).card
      then w n (TubeSieve.shape X) * scaledA a b c n (TubeSieve.shape Y)
      else 0
  have hdecomp :
      (∑ X ∈ FqtShort.mon F n,
        let Y := Polynomial.C (s : F) * X + h
        if Y.Monic ∧ Y.natDegree = n ∧ Squarefree (X * Y) ∧
            (∀ j ∈ TubeSieve.shape X, y0 < j) ∧ (∀ j ∈ TubeSieve.shape Y, y0 < j)
        then w n (TubeSieve.shape X) * scaledA a b c n (TubeSieve.shape Y)
        else 0) = bodySum + tailSum := by
    dsimp only [bodySum, tailSum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun X _ => ?_
    by_cases hcond : (Polynomial.C (s : F) * X + h).Monic ∧
        (Polynomial.C (s : F) * X + h).natDegree = n ∧
        Squarefree (X * (Polynomial.C (s : F) * X + h)) ∧
        (∀ j ∈ TubeSieve.shape X, y0 < j) ∧
        (∀ j ∈ TubeSieve.shape (Polynomial.C (s : F) * X + h), y0 < j)
    · rw [ite_eq_left hcond, ite_eq_left hcond]
      by_cases hle : (2 : ℝ) ^ (TubeSieve.shape X).card ≤ (κ⁻¹ ^ 12) ^ 8
      · have hnot : ¬ (κ⁻¹ ^ 12) ^ 8 < (2 : ℝ) ^ (TubeSieve.shape X).card := not_lt.mpr hle
        rw [ite_eq_right (fun hc' => hnot hc'.2.2.2.2.2), add_zero]
        dsimp only [f_norm]
        rw [ite_eq_left hle, mul_div_cancel₀ _ hM_pos.ne']
      · have hgt : (κ⁻¹ ^ 12) ^ 8 < (2 : ℝ) ^ (TubeSieve.shape X).card := lt_of_not_ge hle
        rw [ite_eq_left ⟨hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2.1, hcond.2.2.2.2, hgt⟩]
        dsimp only [f_norm]
        rw [ite_eq_right hle, mul_zero, zero_mul, zero_add]
    · rw [ite_eq_right hcond, ite_eq_right hcond,
        ite_eq_right (fun hc' => hcond ⟨hc'.1, hc'.2.1, hc'.2.2.1, hc'.2.2.2.1, hc'.2.2.2.2.1⟩), add_zero]
  have htail_le :
      (n : ℝ) ^ 2 / (FqtShort.orderF F ^ n * TubeSieve.sing h) * |tailSum| ≤ ε / 2 := by
    have h1 : |tailSum| ≤ ∑ X ∈ FqtShort.mon F n,
        let Y := Polynomial.C (s : F) * X + h
        if Y.Monic ∧ Y.natDegree = n ∧ Squarefree (X * Y) ∧
            (∀ j ∈ TubeSieve.shape X, TubeSieve.cutoff κ n < j) ∧
            (∀ j ∈ TubeSieve.shape Y, TubeSieve.cutoff κ n < j) ∧
            (κ⁻¹ ^ 12) ^ 8 < (2 : ℝ) ^ (TubeSieve.shape X).card
        then |w n (TubeSieve.shape X) * scaledA a b c n (TubeSieve.shape Y)|
        else 0 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun X _ => ?_)
      dsimp only
      have hcut_eq : TubeSieve.cutoff κ n = y0 := hy_cut
      rw [hcut_eq]
      split_ifs <;> simp
    exact (mul_le_mul_of_nonneg_left h1 hpre_nn).trans (htail_n s h hh0)
  set u₀ : ℕ := ⌈a * (n : ℝ)⌉₊
  set u₁ : ℕ := ⌈b * (n : ℝ)⌉₊ - 1
  have hu0_le_u1 : u₀ ≤ u₁ := by
    have h1 : 2 / (b - a) < (n : ℝ) := hN_ab.trans_le (Nat.cast_le.mpr hn_ab)
    have h2 := (div_lt_iff₀ (sub_pos.mpr hab)).mp h1
    have h3 := Nat.ceil_lt_add_one (by positivity : 0 ≤ a * (n : ℝ))
    have h4 := Nat.le_ceil (b * (n : ℝ))
    have h5 : (u₀ : ℝ) < (⌈b * (n : ℝ)⌉₊ : ℝ) := by dsimp only [u₀]; linarith only [h2, h3, h4]
    have h6 : u₀ < ⌈b * (n : ℝ)⌉₊ := by exact_mod_cast h5
    omega
  have hu0_ge : a ≤ (u₀ : ℝ) / (n : ℝ) := (le_div_iff₀ hn_pos).mpr (Nat.le_ceil _)
  have hu1_le : (u₁ : ℝ) / (n : ℝ) ≤ b := by
    rw [div_le_iff₀ hn_pos]
    have hceil : 0 < ⌈b * (n : ℝ)⌉₊ := Nat.ceil_pos.mpr (by positivity)
    have h1 := Nat.ceil_lt_add_one (by positivity : 0 ≤ b * (n : ℝ))
    rw [show u₁ = ⌈b * (n : ℝ)⌉₊ - 1 from rfl, Nat.cast_sub hceil, Nat.cast_one]
    linarith only [h1]
  have hh_vec : h - Polynomial.C (1 - (s : F)) * Polynomial.X ^ n ∈ OddGoldbach.vectors n :=
    OddGoldbach.mem_vectors.mpr (Polynomial.mem_degreeLT.mp hh_degLT)
  let slice : ℕ → ℝ := fun u' =>
    ∑ X ∈ OddGoldbach.monics n,
      let Y := DswLeastPrime.dswG (s : F) h X
      if DswCartierPellet.dswRough y0 (X * Y) ∧
          (∃ j ∈ DswLeastPrime.degType X, (j : ℝ) < d * (n : ℝ))
      then f_norm (DswLeastPrime.degType X) *
            ∑ D ∈ (DswCartierPellet.dswUpto n).filter (fun D => D ∣ Y ∧ D.natDegree = u'),
              (-1 : ℝ) ^ (UniqueFactorizationMonoid.normalizedFactors (Y / D)).card
      else 0
  have hbody_eq_abel : bodySum = M_cut * ∑ u' ∈ Finset.Icc u₀ u₁, (((u' : ℝ) / (n : ℝ) - c) / ((1 : ℝ))) * slice u' := by
    have h1 : bodySum = M_cut * ∑ X ∈ OddGoldbach.monics n,
        let Y := DswLeastPrime.dswG (s : F) h X
        if DswCartierPellet.dswRough y0 (X * Y) ∧
            (∃ j ∈ DswLeastPrime.degType X, (j : ℝ) < d * (n : ℝ))
        then f_norm (DswLeastPrime.degType X) * scaledA a b c n (DswLeastPrime.degType Y)
        else 0 := by
      dsimp only [bodySum]
      rw [← EightSecondProof.monics_eq_mon hp n, Finset.mul_sum]
      refine Finset.sum_congr rfl fun X hX => ?_
      have hXm : X.Monic := (OddGoldbach.mem_monics.mp hX).1
      have hGmon := OddGoldbach.mem_monics.mp (DswLeastPrime.G_mem_monics hh_vec hX)
      have hrough_iff := EightSecondProof.dswRough_iff_rough_shape hp (y := y0) (n := n) hXm hGmon.1
      dsimp only [DswLeastPrime.dswG, DswLeastPrime.degType, TubeSieve.shape] at hGmon hrough_iff ⊢
      by_cases hr : DswCartierPellet.dswRough y0 (X * (Polynomial.C (s : F) * X + h))
      · trans M_cut * f_norm ((UniqueFactorizationMonoid.normalizedFactors X).map Polynomial.natDegree) *
          scaledA a b c n ((UniqueFactorizationMonoid.normalizedFactors (Polynomial.C (s : F) * X + h)).map Polynomial.natDegree)
        · apply @ite_eq_left
          exact ⟨hGmon.1, hGmon.2, hrough_iff.mp hr⟩
        by_cases hex : ∃ j ∈ (UniqueFactorizationMonoid.normalizedFactors X).map Polynomial.natDegree,
            (j : ℝ) < d * (n : ℝ)
        · simp only [hr, hex, and_self, ↓reduceIte]
          exact mul_assoc _ _ _
        · simp only [hex, and_false, ↓reduceIte, mul_zero]
          have hno : ∀ j ∈ (UniqueFactorizationMonoid.normalizedFactors X).map Polynomial.natDegree,
              d * (n : ℝ) ≤ (j : ℝ) :=
            fun j hj => le_of_not_gt (fun hlt => hex ⟨j, hj, hlt⟩)
          have hp0 := hw n _ hno
          have hf0 : f_norm ((UniqueFactorizationMonoid.normalizedFactors X).map Polynomial.natDegree) = 0 := by
            dsimp only [f_norm]
            split
            · rw [hp0, zero_div]
            · rfl
          simp only [hf0, mul_zero, zero_mul]
      · have hncond : ¬ (DswCartierPellet.dswRough y0 (X * (Polynomial.C (s : F) * X + h)) ∧
            ∃ j ∈ (UniqueFactorizationMonoid.normalizedFactors X).map Polynomial.natDegree,
            (j : ℝ) < d * (n : ℝ)) := fun hc' => hr hc'.1
        simp only [hncond, ↓reduceIte, mul_zero]
        apply @ite_eq_right
        exact fun hc' => hr (hrough_iff.mpr hc'.2.2)
    rw [h1]
    congr 1
    have hinner : ∀ X ∈ OddGoldbach.monics n,
        (let Y := DswLeastPrime.dswG (s : F) h X
         if DswCartierPellet.dswRough y0 (X * Y) ∧
             (∃ j ∈ DswLeastPrime.degType X, (j : ℝ) < d * (n : ℝ))
         then f_norm (DswLeastPrime.degType X) * scaledA a b c n (DswLeastPrime.degType Y)
         else 0) =
        ∑ u' ∈ Finset.Icc u₀ u₁, (((u' : ℝ) / (n : ℝ) - c) / ((1 : ℝ))) *
          (let Y := DswLeastPrime.dswG (s : F) h X
           if DswCartierPellet.dswRough y0 (X * Y) ∧
               (∃ j ∈ DswLeastPrime.degType X, (j : ℝ) < d * (n : ℝ))
           then f_norm (DswLeastPrime.degType X) *
                 ∑ D ∈ (DswCartierPellet.dswUpto n).filter (fun D => D ∣ Y ∧ D.natDegree = u'),
                   (-1 : ℝ) ^ (UniqueFactorizationMonoid.normalizedFactors (Y / D)).card
           else 0) := by
      intro X hX
      dsimp only
      by_cases hcond : DswCartierPellet.dswRough y0 (X * DswLeastPrime.dswG (s : F) h X) ∧
          (∃ j ∈ DswLeastPrime.degType X, (j : ℝ) < d * (n : ℝ))
      · rw [ite_eq_left hcond]
        have hGmon := OddGoldbach.mem_monics.mp (DswLeastPrime.G_mem_monics hh_vec hX)
        have hYsq : Squarefree (DswLeastPrime.dswG (s : F) h X) :=
          (squarefree_mul_iff.mp hcond.1.1).2.2
        have hZ_sl := sqfree_Z_eq_sum_slices_c hp (c := c) ha hb hbpos hn1 rfl rfl hGmon.1 hGmon.2 hYsq
        rw [hA_eq, hZ_sl, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u' _ => ?_
        rw [ite_eq_left hcond]
        ring
      · rw [ite_eq_right hcond]
        symm
        exact Finset.sum_eq_zero fun u' _ => by rw [ite_eq_right hcond, mul_zero]
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u' _ => ?_
    dsimp only [slice]
    rw [Finset.mul_sum]
  have hinitial_eq : ∀ m ∈ Finset.Icc u₀ u₁,
      (∑ u' ∈ Finset.Icc u₀ m, slice u') =
      DswLeastPrime.targetRealSum d ((u₀ : ℝ) / (n : ℝ)) ((m : ℝ) / (n : ℝ))
        y0 n (s : F) h f_norm := by
    intro m hm
    have hm_le : (m : ℝ) ≤ b * (n : ℝ) := by
      have h1 : (m : ℝ) ≤ (u₁ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).2
      have h2 := (div_le_iff₀ hn_pos).mp hu1_le
      linarith
    dsimp only [slice, DswLeastPrime.targetRealSum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun X _ => ?_
    by_cases hcond : DswCartierPellet.dswRough y0 (X * DswLeastPrime.dswG (s : F) h X) ∧
        (∃ j ∈ DswLeastPrime.degType X, (j : ℝ) < d * (n : ℝ))
    · simp only [ite_eq_left hcond, ← Finset.mul_sum]
      congr 1
      exact (EightSecondProof.Z_real_eq_sum_slices hp hb hn1 hm_le _).symm
    · simp only [ite_eq_right hcond, Finset.sum_const_zero]
  have hinitial_bound : ∀ m ∈ Finset.Icc u₀ u₁,
      |∑ u' ∈ Finset.Icc u₀ m, slice u'| ≤
      (ε_b * (κ ^ 12) ^ 8) * (OddCarrier.𝓺 : ℝ) ^ n *
        (((y0 : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y0 h := by
    intro m hm
    rw [hinitial_eq m hm]
    have hm_U : (m : ℝ) / (n : ℝ) ≤ b :=
      (div_le_div_of_nonneg_right (by exact_mod_cast (Finset.mem_Icc.mp hm).2) hn_pos.le).trans hu1_le
    exact hN_body n hn_body (s : F) s.ne_zero h hh0 hh_vec f_norm hf_norm
      ((u₀ : ℝ) / (n : ℝ)) ((m : ℝ) / (n : ℝ)) hu0_ge hm_U
  set B_val : ℝ := (ε_b * (κ ^ 12) ^ 8) * (OddCarrier.𝓺 : ℝ) ^ n *
    (((y0 : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y0 h
  have hB_nn : 0 ≤ B_val := by
    have ha' := (OddGoldbach.avoid_positive y0 h).le
    unfold B_val
    positivity
  have hbody_abs : |bodySum| ≤ 2 * (M_cut * B_val) := by
    rw [hbody_eq_abel, abel_sum_Icc_c slice c n u₀ u₁ hu0_le_u1,
      abs_mul, abs_of_pos hM_pos, mul_left_comm 2 M_cut B_val]
    refine mul_le_mul_of_nonneg_left ?_ hM_pos.le
    have htri := abs_sub ((((u₁ : ℝ) / (n : ℝ) - c) / ((1 : ℝ))) * ∑ u' ∈ Finset.Icc u₀ u₁, slice u')
      ((1 / (((1 : ℝ)) * (n : ℝ))) * ∑ m ∈ Finset.Ico u₀ u₁, ∑ u' ∈ Finset.Icc u₀ m, slice u')
    have h1 : |(((u₁ : ℝ) / (n : ℝ) - c) / ((1 : ℝ))) * ∑ u' ∈ Finset.Icc u₀ u₁, slice u'| ≤ 1 * B_val := by
      rw [abs_mul]
      have hbound : |((u₁ : ℝ) / (n : ℝ) - c) / ((1 : ℝ))| ≤ 1 := by
        have hnon : 0 ≤ (u₁ : ℝ) / (n : ℝ) := by positivity
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (1 : ℝ)),
          div_le_one (by positivity : (0 : ℝ) < (1 : ℝ)), abs_le]
        constructor <;> linarith only [hnon, hu1_le, hb, hc, hc1]
      exact mul_le_mul hbound (hinitial_bound u₁ (Finset.mem_Icc.mpr ⟨hu0_le_u1, le_rfl⟩))
        (abs_nonneg _) (by norm_num)
    have h2 : |(1 / (((1 : ℝ)) * (n : ℝ))) * ∑ m ∈ Finset.Ico u₀ u₁, ∑ u' ∈ Finset.Icc u₀ m, slice u'| ≤
        ((u₁ - u₀ : ℕ) : ℝ) / (((1 : ℝ)) * (n : ℝ)) * B_val := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      have hs : |∑ m ∈ Finset.Ico u₀ u₁, ∑ u' ∈ Finset.Icc u₀ m, slice u'| ≤
          ((u₁ - u₀ : ℕ) : ℝ) * B_val := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine (Finset.sum_le_sum fun m hm => hinitial_bound m (Finset.Ico_subset_Icc_self hm)).trans ?_
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      calc
        1 / (((1 : ℝ)) * (n : ℝ)) * |∑ m ∈ Finset.Ico u₀ u₁, ∑ u' ∈ Finset.Icc u₀ m, slice u'|
            ≤ 1 / (((1 : ℝ)) * (n : ℝ)) * (((u₁ - u₀ : ℕ) : ℝ) * B_val) :=
              mul_le_mul_of_nonneg_left hs (by positivity)
        _ = ((u₁ - u₀ : ℕ) : ℝ) / (((1 : ℝ)) * (n : ℝ)) * B_val := by ring
    have hdiv : ((u₁ - u₀ : ℕ) : ℝ) / (((1 : ℝ)) * (n : ℝ)) ≤ 1 := by
      have hle' : ((u₁ - u₀ : ℕ) : ℝ) ≤ (u₁ : ℝ) := by exact_mod_cast Nat.sub_le u₁ u₀
      have hden : (n : ℝ) ≤ ((1 : ℝ)) * (n : ℝ) := by nlinarith
      calc
        ((u₁ - u₀ : ℕ) : ℝ) / (((1 : ℝ)) * (n : ℝ))
            ≤ (u₁ : ℝ) / (n : ℝ) := by
              rw [div_le_div_iff₀ (by positivity) hn_pos]
              nlinarith
        _ ≤ 1 := hu1_le.trans (by linarith)
    have h2' := h2.trans (mul_le_mul_of_nonneg_right hdiv hB_nn)
    linarith only [htri, h1, h2']
  have hbody_le :
      (n : ℝ) ^ 2 / (FqtShort.orderF F ^ n * TubeSieve.sing h) * |bodySum| ≤ ε / 2 := by
    have hav := EightSecondProof.avoid_le_sing_ratio hp ho hh0 y0
    have hq_eq : (OddCarrier.𝓺 : ℝ) = FqtShort.orderF F := rfl
    have hMB : 2 * (M_cut * B_val) =
        (12 * ε_b) * FqtShort.orderF F ^ n * (((y0 : ℝ) + 1) ^ 2 * OddGoldbach.avoid y0 h) / (n : ℝ) ^ 2 := by
      unfold M_cut B_val
      rw [hq_eq]
      have hkinv : (κ⁻¹ ^ 12) ^ 8 * (κ ^ 12) ^ 8 = 1 := by
        rw [← mul_pow, ← mul_pow, inv_mul_cancel₀ hκ0.ne', one_pow, one_pow]
      calc
        2 * (6 * (κ⁻¹ ^ 12) ^ 8 * (ε_b * (κ ^ 12) ^ 8 * FqtShort.orderF F ^ n *
              (((y0 : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y0 h))
            = (12 * ε_b) * ((κ⁻¹ ^ 12) ^ 8 * (κ ^ 12) ^ 8) * FqtShort.orderF F ^ n *
                (((y0 : ℝ) + 1) ^ 2 * OddGoldbach.avoid y0 h) / (n : ℝ) ^ 2 := by ring
        _ = (12 * ε_b) * FqtShort.orderF F ^ n *
              (((y0 : ℝ) + 1) ^ 2 * OddGoldbach.avoid y0 h) / (n : ℝ) ^ 2 := by rw [hkinv, mul_one]
    calc
      (n : ℝ) ^ 2 / (FqtShort.orderF F ^ n * TubeSieve.sing h) * |bodySum|
          ≤ (n : ℝ) ^ 2 / (FqtShort.orderF F ^ n * TubeSieve.sing h) * (2 * (M_cut * B_val)) :=
            mul_le_mul_of_nonneg_left hbody_abs hpre_nn
      _ = (12 * ε_b) * (((y0 : ℝ) + 1) ^ 2 * OddGoldbach.avoid y0 h) / TubeSieve.sing h := by
            rw [hMB]
            have hqne : FqtShort.orderF F ^ n ≠ 0 := pow_ne_zero _ hq_pos.ne'
            field_simp
      _ ≤ (12 * ε_b) * (TubeSieve.sing h / TubeSieve.sing (1 : Polynomial F)) / TubeSieve.sing h := by
            gcongr
      _ = ε / 2 := by
            unfold ε_b
            field_simp
  rw [hdecomp, abs_mul, abs_of_nonneg hpre_nn]
  have htri := abs_add_le bodySum tailSum
  have hmul := mul_le_mul_of_nonneg_left htri hpre_nn
  rw [mul_add] at hmul
  linarith

end
end FruitG1Affine.Even
end

section
/- The two marks use the labelled expansion of OddtwinFourMarginCell.Model
   in CGandGameEngineLearner/goldbach-proofs, Apache License 2.0.
   The complement is the factor A of X = E A. Only its degrees are cut. -/

namespace FruitG1Affine.Even

open scoped Classical
open Finset OddtwinFourMarginCellProof Average

noncomputable section

def weight (l e : ℝ) (n : ℕ) (d : Multiset ℕ) : ℝ :=
  let t := (d.sum : ℝ) / n
  if t ∈ Set.Ico l e then t - 1/3 else 0

def plain (l e : ℝ) (n : ℕ) (m : Multiset ℕ) : ℝ :=
  mMark m (fun d _ => weight l e n d)

def dropped (r l e : ℝ) (n : ℕ) (m : Multiset ℕ) : ℝ :=
  mMark m (fun d c => weight l e n d * ((-1:ℝ)^c.card + 1 - 2 * parityCut r n c))

lemma label_sum (m : Multiset ℕ) (f : Multiset ℕ → Multiset ℕ → ℝ) :
    mMark m f = ∑ S : Finset ↥(mLabels m),
      f (S.val.map fun x => x.1.1) ((univ \ S).val.map fun x => x.1.1) := by
  have h := as_fin (fun x : ↥(mLabels m) => x.1.1) univ f
  rw [mLabels_map_fst, powerset_univ] at h
  exact h.symm

lemma balance {e : ℝ} (he : e < 1/2) (r l : ℝ) (n : ℕ) (m : Multiset ℕ) :
    ZcBox n l e (1/3) m + plain l e n m =
      dropped r l e n m + 2 * evenMark r n l e m := by
  rw [Zc_eq_mMark n (1/3) l e he]
  unfold plain dropped evenMark
  simp only [label_sum, weight]
  rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun S _ => ?_
  split_ifs <;> ring

lemma dropped_zero (r l e : ℝ) (n : ℕ) (m : Multiset ℕ)
    (hm : ∀ j ∈ m, r * (n : ℝ) ≤ (j : ℝ)) : dropped r l e n m = 0 := by
  have hzero (d : Multiset ℕ) : weight l e n d *
      ((-1:ℝ)^(m-d).card + 1 - 2 * parityCut r n (m-d)) = 0 := by
    have hc : ∀ j ∈ m-d, r * (n : ℝ) ≤ (j : ℝ) :=
      fun j hj => hm j (Multiset.mem_of_le (Multiset.sub_le_self _ _) hj)
    unfold parityCut
    rcases Nat.even_or_odd (m-d).card with h | h
    · rw [if_pos ⟨h, hc⟩, h.neg_one_pow]
      ring
    · rw [if_neg (fun hk => Nat.not_even_iff_odd.mpr h hk.1), h.neg_one_pow]
      ring
  simp only [dropped, mMark, hzero]
  simp

lemma weight_bound {l e : ℝ} (hl : 0 < l) (he : e < 1/2) (n : ℕ) (m : Multiset ℕ) :
    |weight l e n m| ≤ 1 := by
  unfold weight
  dsimp only
  split
  next ht =>
    rw [abs_le]
    constructor <;> linarith only [hl, he, ht.1, ht.2]
  next => norm_num

private lemma mark_bound {C : ℝ} (m : Multiset ℕ) (f : Multiset ℕ → Multiset ℕ → ℝ)
    (hf : ∀ d c, |f d c| ≤ C) : |mMark m f| ≤ C * 2^m.card := by
  have hc : Fintype.card ↥(mLabels m) = m.card := by
    have h := congrArg Multiset.card (mLabels_map_fst m)
    rw [Multiset.card_map] at h
    exact (Finset.card_univ (α := ↥(mLabels m))).symm.trans h
  rw [label_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (g := fun _ => C) fun _ _ => hf _ _).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_finset, hc, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat, mul_comm]

lemma plain_bound {l e : ℝ} (hl : 0 < l) (he : e < 1/2) (n : ℕ) (m : Multiset ℕ) :
    |plain l e n m| ≤ (2:ℝ)^m.card := by
  exact (mark_bound m (fun d _ => weight l e n d)
    (fun d _ => weight_bound hl he n d)).trans_eq (one_mul _)

lemma dropped_bound {l e : ℝ} (hl : 0 < l) (he : e < 1/2) (r : ℝ)
    (n : ℕ) (m : Multiset ℕ) : |dropped r l e n m| ≤ 6 * (2:ℝ)^m.card := by
  unfold dropped
  apply mark_bound
  intro d c
  rw [abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (weight_bound hl he n d)).trans ?_
  have hs : |(-1:ℝ)^c.card| ≤ 1 := by rw [abs_pow, abs_neg, abs_one, one_pow]
  rw [abs_le] at hs ⊢
  unfold parityCut
  split <;> constructor <;> linarith only [hs.1, hs.2]

end
end FruitG1Affine.Even
end

section
/- Based on OddtwinLowUnsignedFourSquare.Mark, OddtwinFourMarginCell.Model
   and DswCubic.RoughDiscrepancy in CGandGameEngineLearner/goldbach-proofs,
   Apache License 2.0. -/

namespace FruitG1Affine.Even

open scoped Classical
open Finset OddtwinFourMarginCellProof Average
open DswCubicOT.Mark DswCubicOT.Char3ClosureAssembly DswCubicOT.RoughDiscrepancy

noncomputable section

/- The divisor sign cancels the sign in the weighted sum, leaving plain. -/
def signedHead (l e : ℝ) (n : ℕ) (d : Multiset ℕ) : ℝ :=
  (-1:ℝ)^d.card * weight l e n d

lemma signedHead_bound {l e : ℝ} (hl : 0 < l) (he : e < 1/2)
    (n : ℕ) (m : Multiset ℕ) (k : ℕ) : |signedHead l e n m| ≤ 1 * (8:ℝ)^k := by
  rw [signedHead, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, one_mul]
  exact (weight_bound hl he n m).trans (one_le_pow₀ (by norm_num))

lemma plain_expansion (l e : ℝ) (n : ℕ) (m : Multiset ℕ) :
    (∑ S : Finset ↥(partLabels m), if mass (partWeight n m) S ≤ e then
      mobiusSign S * signedHead l e n (S.val.map fun x => x.1.1) else 0) =
    plain l e n m := by
  rw [plain, label_sum]
  refine sum_congr rfl fun S _ => ?_
  let d := S.val.map (fun x : ↥(partLabels m) => x.1.1)
  have ht : mass (partWeight n m) S = (d.sum : ℝ) / n := by
    unfold mass partWeight d
    rw [← Finset.sum_div]
    congr 1
    change (S.val.map (Nat.cast (R := ℝ) ∘ fun x : ↥(partLabels m) => x.1.1)).sum = _
    rw [← Multiset.map_map, Nat.cast_multiset_sum]
  have hc : d.card = S.card := Multiset.card_map _ _
  change (if mass (partWeight n m) S ≤ e then
    (-1:ℝ)^S.card * ((-1:ℝ)^d.card * weight l e n d) else 0) = weight l e n d
  rw [ht, hc, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul]
  by_cases h : (d.sum : ℝ) / n ≤ e
  · exact ite_eq_left h
  · have hn : (d.sum : ℝ) / n ∉ Set.Ico l e := fun ht' => h ht'.2.le
    rw [ite_eq_right h]
    simp only [weight, ite_eq_right hn]

private lemma combine_bound {x u d v m t ε : ℝ} (h : x + u = d + 2*v)
    (hd : |d| ≤ ε/6) (hv : |v| ≤ ε/6) (hu : |u - t| ≤ ε/6)
    (hm : |m| ≤ ε/6) (ht : |t| ≤ ε/6) :
    |x - m| ≤ ε := by
  rw [abs_le] at hd hv hu hm ht ⊢
  constructor <;> linarith only [h, hd.1, hd.2, hv.1, hv.2, hu.1, hu.2, hm.1, hm.2, ht.1, ht.2]

set_option maxHeartbeats 1800000 in
theorem combine (F : Type) [Field F] [Fintype F] {r l e : ℝ} (he : e < 1/2)
    (g : ℕ → Multiset ℕ → ℝ)
    (hd : VanishesUniformly (F := F) (fun κ n s h =>
      empiricalPairMeasure F κ n s h (dropped r l e n) (g n)))
    (hv : VanishesUniformly (F := F) (fun κ n s h =>
      empiricalPairMeasure F κ n s h (evenMark r n l e) (g n)))
    (hu : VanishesUniformly (F := F) (fun κ n s h =>
      directedRoughDiscrepancy F κ n s h (plain l e n) (g n)))
    (hm : VanishesUniformly (F := F) (fun κ n _ _ =>
      modelMeasure κ n (ZcBox n l e (1/3)) * modelMeasure κ n (g n)))
    (ht : VanishesUniformly (F := F) (fun κ n _ _ =>
      modelMeasure κ n (plain l e n) * modelMeasure κ n (g n))) :
    VanishesUniformly (F := F) (fun κ n s h =>
      roughDiscrepancy F κ n s h (ZcBox n l e (1/3)) (g n)) := by
  refine vanishesUniformly_roughDiscrepancy_of_directed F
    (fun n => ZcBox n l e (1/3)) g ?_
  intro ε hε
  have hε' : 0 < ε/6 := by positivity
  obtain ⟨kd, hkd, D⟩ := hd _ hε'
  obtain ⟨kv, hkv, V⟩ := hv _ hε'
  obtain ⟨ku, hku, U⟩ := hu _ hε'
  obtain ⟨km, hkm, M⟩ := hm _ hε'
  obtain ⟨kt, hkt, T⟩ := ht _ hε'
  refine ⟨min (min kd kv) (min ku (min km kt)), by positivity, fun κ hκ hk => ?_⟩
  simp only [le_min_iff] at hk
  filter_upwards [D κ hκ hk.1.1, V κ hκ hk.1.2, U κ hκ hk.2.1,
    M κ hκ hk.2.2.1, T κ hκ hk.2.2.2] with n hd' hv' hu' hm' ht' s h hh
  have hsum : (fun m => ZcBox n l e (1/3) m + plain l e n m) =
      (fun m => dropped r l e n m + 2 * evenMark r n l e m) :=
    funext (balance he r l n)
  have hpair := congrArg (fun f => empiricalPairMeasure F κ n s h f (g n)) hsum
  rw [empiricalPairMeasure_add_left, empiricalPairMeasure_add_left,
    empiricalPairMeasure_const_mul_left] at hpair
  exact combine_bound hpair (hd' s h hh) (hv' s h hh) (hu' s h hh) (hm' s h hh) (ht' s h hh)

end
end FruitG1Affine.Even
end

section
/- Based on OddtwinMinimalPrimeCell.Bridge, OddtwinLowUnsignedFourSquare.Limit
   and OddtwinLowUnsignedCounts.Far in CGandGameEngineLearner/goldbach-proofs,
   Apache License 2.0. The second mark stays signed throughout. -/

namespace FruitG1Affine.Even

open scoped Classical
open OddtwinFourMarginCellProof
open DswCubicOT.RoughDiscrepancy DswCubicOT.Char3ClosureAssembly
open DswCubicOT.Char3ConcreteUnsigned DswCubicOT.WeightedBox

noncomputable section

private lemma z_scaled (n : ℕ) (a b : ℝ) :
    ZcBox n a b (1/3) = MinimalCell.scaledA a b (1/3) n := by
  funext m
  simp only [ZcBox, MinimalCell.scaledA, div_one]
  rfl

private lemma z_bound {a b : ℝ} (ha : 0 < a) (hb : b < 1/2)
    (n : ℕ) (m : Multiset ℕ) : |ZcBox n a b (1/3) m| ≤ (2:ℝ)^m.card := by
  rw [z_scaled]
  exact MinimalCell.scaled_A_bound a b ha hb n (1/3) (by norm_num) (by norm_num) m

private lemma head_eq (l e : ℝ) (n : ℕ) :
    multiMark n e (signedHead l e n) = plain l e n :=
  funext (plain_expansion l e n)

private theorem unsigned (F : Type) [Field F] [Fintype F] (hq : 3 ≤ Fintype.card F)
    {a b l e : ℝ} (ha : 0 < a) (hb : b < 1/2) (hl : 0 < l) (hle : l < e)
    (he : e < 1/2) :
    VanishesUniformly (F := F) (fun κ n s h =>
      directedRoughDiscrepancy F κ n s h (plain l e n) (ZcBox n a b (1/3))) := by
  have h := vanishes_weighted (F := F) hq (B := 1) (C₁ := 0) (C₂ := 1)
    (hl.trans hle).le he zero_le_one le_rfl zero_le_one
    (fun _ => signedHead l e)
    (fun _ n m => signedHead_bound hl he n m _)
    (fun _ n m => signedHead_bound hl he n m _)
    (fun n => ZcBox n a b (1/3))
    (fun n _ m _ _ => by rw [zero_add, one_mul]; exact z_bound ha hb n m)
  simpa only [head_eq] using h

/- The unsigned head may have a large model. Third-order decay on the
   second variable compensates its inverse square bound. -/
private theorem model_product (F : Type) [Field F] [Fintype F]
    {a b : ℝ} (ha : 0 < a) (hb : b < 1/2)
    (T : ℕ → Multiset ℕ → ℝ) (hT : ∀ n m, |T n m| ≤ (2:ℝ)^m.card) :
    VanishesUniformly (F := F) (fun κ n _ _ =>
      modelMeasure κ n (T n) * modelMeasure κ n (ZcBox n a b (1/3))) := by
  intro ε hε
  obtain ⟨C, hC, k, hk, H⟩ :=
    Conjectures.Goldbach.DswCubic.ModelDecay.abs_modelMeasure_ZRawType_le
      (by norm_num : (0:ℝ) < 1/4) (Set.Ico a b) (MinimalCell.w (1/3))
      (fun _ ht => by linarith only [hb, ht.2])
      (fun _ ht => MinimalCell.w_le ha hb (by norm_num) (by norm_num) ht) 3
  refine ⟨min k (min (1/2) (ε/(3*C))), by positivity, fun κ hκ hκk => ?_⟩
  simp only [le_min_iff] at hκk
  have hκ1 : κ < 1 := lt_of_le_of_lt hκk.2.1 (by norm_num)
  filter_upwards [H κ hκ hκk.1, Filter.eventually_ge_atTop (1:ℕ)] with n hn hn' _ _ _
  have hg : |modelMeasure κ n (ZcBox n a b (1/3))| ≤ C * κ^3 := by
    rw [z_scaled, MinimalCell.aeq]
    exact hn
  rw [abs_mul]
  refine (mul_le_mul (MovingLow.model_bound hκ hκ1 hn' (T n) (hT n)) hg
    (abs_nonneg _) (by positivity)).trans ?_
  calc
    3 * (κ⁻¹)^2 * (C * κ^3) = κ * (3*C) := by
      field_simp
    _ ≤ ε := (le_div_iff₀ (by positivity : 0 < 3*C)).mp hκk.2.2

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem transfer (F : Type) [Field F] [Fintype F] (ho : Odd (Fintype.card F))
    {r a b l e : ℝ} (ha : 2/5 < a) (hab : a < b) (hal : a ≤ l) (hbe : b ≤ e)
    (hle : l < e) (he : e ≤ 19/40) (hr : 0 < r) (hr4 : 4*r < 1+a) (hr2 : r+2*b < 1)
    (havg : FruitG1Affine.Average.MeanReady F r a b l e) :
    Hat.Vanish (F := F) (fun κ n s h =>
      Hat.D κ n s h (PrimeBand.Zc n (1/3) (Set.Ico l e))
        (PrimeBand.Zc n (1/3) (Set.Ico a b))) := by
  have hp : 3 ≤ ringChar F := by
    have hp₂ := (CharP.char_is_prime F (ringChar F)).two_le
    have hn : ringChar F ≠ 2 := by
      intro heq
      have hd := (FiniteField.even_card_iff_char_two (F := F)).mp heq
      have ho' := Nat.odd_iff.mp ho
      omega
    omega
  have hq : 3 ≤ Fintype.card F := by
    have hcard : 1 < Fintype.card F := Fintype.one_lt_card
    have ho' := Nat.odd_iff.mp ho
    omega
  have ha₀ : 0 < a := by linarith only [ha]
  have hl₀ : 0 < l := ha₀.trans_le hal
  have he₂ : e < 1/2 := by linarith only [he]
  have hb₂ : b < 1/2 := hbe.trans_lt he₂
  let g := fun n => ZcBox n a b (1/3)
  have hd : VanishesUniformly (F := F) (fun κ n s h =>
      empiricalPairMeasure F κ n s h (dropped r l e n) (g n)) := by
    simp only [g, z_scaled, ← MinimalCell.raw_bridge]
    exact low_emp F ho a b r ha₀ hab hb₂ hr hr4 hr2 (dropped r l e)
      (dropped_bound hl₀ he₂ r) (dropped_zero r l e) (1/3) (by norm_num) (by norm_num)
  have hv : VanishesUniformly (F := F) (fun κ n s h =>
      empiricalPairMeasure F κ n s h (Average.evenMark r n l e) (g n)) := by
    refine normalize hq (fun n => Average.evenMark r n l e) g ?_
    intro ε hε
    exact MeanSieve.emp_bound F (ringChar F) hp
      (by linarith only [ha] : 17/50 ≤ a) hab (hbe.trans he)
      (by linarith only [ha, hal] : 37/100 ≤ l) hle he havg hε
  simp only [HalfIntermediate.hat_D, PrimeBand.rect_mark]
  exact combine F he₂ g hd hv (unsigned F hq ha₀ hb₂ hl₀ hle he₂)
    (model_product F ha₀ hb₂ (fun n => ZcBox n l e (1/3)) (z_bound hl₀ he₂))
    (model_product F ha₀ hb₂ (plain l e) (plain_bound hl₀ he₂))

end
end FruitG1Affine.Even
end
