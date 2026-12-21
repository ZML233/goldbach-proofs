import Mathlib
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinarySound.BuchstabSwitchingK2.FiniteSlabs.OrdinaryCertSound
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18Data.BuchstabSwitchingK2.FiniteSlabs.PrimeBins18Data
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedBinCore.BuchstabSwitchingK2.FiniteSlabs.PrimeBitmaskSieve
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18SmallChecker.BuchstabSwitchingK2.FiniteSlabs.Bins18SmallCheckCore
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18SmallSound.BuchstabSwitchingK2.FiniteSlabs.Bins18SoundCommon
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18SmallSound.BuchstabSwitchingK2.FiniteSlabs.Bins18SoundCount
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18MidSound
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.Bins18SmallA
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.Bins18SmallB
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.Bins18GrhSound

namespace BuchstabSwitchingK2.FiniteSlabs.Bins18Small

open BuchstabSwitchingK2.FiniteSlabs.BitmaskSieve

theorem checkSmallRange_true_of_forall (pm si stride : ℕ) :
    ∀ n j : ℕ,
      (∀ i, j ≤ i → i < j + n → checkSmallBin pm stride i (bins18For si i) = true) →
      checkSmallRange pm si stride n j = true
  | 0, _, _ => rfl
  | n + 1, j, h => by
      have hj : checkSmallBin pm stride j (bins18For si j) = true :=
        h j le_rfl (by omega)
      have htail := checkSmallRange_true_of_forall pm si stride n (j+1)
        (fun i hlo hhi => h i (by omega) (by omega))
      simpa only [checkSmallRange, hj, ↓reduceIte] using htail

theorem checkSmallRange_append (pm si stride : ℕ) {n m j : ℕ}
    (left : checkSmallRange pm si stride n j = true)
    (right : checkSmallRange pm si stride m (j + n) = true) :
    checkSmallRange pm si stride (n + m) j = true := by
  apply checkSmallRange_true_of_forall
  intro i hlow hhigh
  by_cases h : i < j + n
  · exact checkSmallRange_spec pm si stride n j left i hlow h
  · exact checkSmallRange_spec pm si stride m (j + n) right i (by omega) (by omega)

end BuchstabSwitchingK2.FiniteSlabs.Bins18Small

namespace BuchstabSwitchingK2.FiniteSlabs.Bins18Small

open BuchstabSwitchingK2.FiniteSlabs.BitmaskSieve

private theorem check_small_16_tail_from_65 : checkSmallRange (segPrimeMask 1 SMALL_MASK_W) 16 1 12 65 = true :=
  checkSmallRange_append (segPrimeMask 1 SMALL_MASK_W) 16 1
    (n := 8) (m := 4) (j := 65) check_small_16_from_65 check_small_16_from_73

private theorem check_small_16_tail_from_57 : checkSmallRange (segPrimeMask 1 SMALL_MASK_W) 16 1 20 57 = true :=
  checkSmallRange_append (segPrimeMask 1 SMALL_MASK_W) 16 1
    (n := 8) (m := 12) (j := 57) check_small_16_from_57 check_small_16_tail_from_65

private theorem check_small_16_tail_from_49 : checkSmallRange (segPrimeMask 1 SMALL_MASK_W) 16 1 28 49 = true :=
  checkSmallRange_append (segPrimeMask 1 SMALL_MASK_W) 16 1
    (n := 8) (m := 20) (j := 49) check_small_16_from_49 check_small_16_tail_from_57

private theorem check_small_16_tail_from_41 : checkSmallRange (segPrimeMask 1 SMALL_MASK_W) 16 1 36 41 = true :=
  checkSmallRange_append (segPrimeMask 1 SMALL_MASK_W) 16 1
    (n := 8) (m := 28) (j := 41) check_small_16_from_41 check_small_16_tail_from_49

private theorem check_small_16_tail_from_33 : checkSmallRange (segPrimeMask 1 SMALL_MASK_W) 16 1 44 33 = true :=
  checkSmallRange_append (segPrimeMask 1 SMALL_MASK_W) 16 1
    (n := 8) (m := 36) (j := 33) check_small_16_from_33 check_small_16_tail_from_41

private theorem check_small_16_tail_from_25 : checkSmallRange (segPrimeMask 1 SMALL_MASK_W) 16 1 52 25 = true :=
  checkSmallRange_append (segPrimeMask 1 SMALL_MASK_W) 16 1
    (n := 8) (m := 44) (j := 25) check_small_16_from_25 check_small_16_tail_from_33

private theorem check_small_16_tail_from_17 : checkSmallRange (segPrimeMask 1 SMALL_MASK_W) 16 1 60 17 = true :=
  checkSmallRange_append (segPrimeMask 1 SMALL_MASK_W) 16 1
    (n := 8) (m := 52) (j := 17) check_small_16_from_17 check_small_16_tail_from_25

private theorem check_small_16_tail_from_9 : checkSmallRange (segPrimeMask 1 SMALL_MASK_W) 16 1 68 9 = true :=
  checkSmallRange_append (segPrimeMask 1 SMALL_MASK_W) 16 1
    (n := 8) (m := 60) (j := 9) check_small_16_from_9 check_small_16_tail_from_17

private theorem check_small_16_tail_from_1 : checkSmallRange (segPrimeMask 1 SMALL_MASK_W) 16 1 76 1 = true :=
  checkSmallRange_append (segPrimeMask 1 SMALL_MASK_W) 16 1
    (n := 8) (m := 68) (j := 1) check_small_16_from_1 check_small_16_tail_from_9

theorem check_bins18_small_16 : checkSmallRange (segPrimeMask 1 SMALL_MASK_W) 16 1 76 1 = true :=
  check_small_16_tail_from_1

end BuchstabSwitchingK2.FiniteSlabs.Bins18Small

namespace BuchstabSwitchingK2.FiniteSlabs.Bins18Small

open BuchstabSwitchingK2.FiniteSlabs.BitmaskSieve

private theorem check_small_8_tail_from_65 : checkSmallRange (segPrimeMask 1 SMALL_MASK_W) 8 2 9 65 = true :=
  checkSmallRange_append (segPrimeMask 1 SMALL_MASK_W) 8 2
    (n := 8) (m := 1) (j := 65) check_small_8_from_65 check_small_8_from_73

private theorem check_small_8_tail_from_57 : checkSmallRange (segPrimeMask 1 SMALL_MASK_W) 8 2 17 57 = true :=
  checkSmallRange_append (segPrimeMask 1 SMALL_MASK_W) 8 2
    (n := 8) (m := 9) (j := 57) check_small_8_from_57 check_small_8_tail_from_65

private theorem check_small_8_tail_from_49 : checkSmallRange (segPrimeMask 1 SMALL_MASK_W) 8 2 25 49 = true :=
  checkSmallRange_append (segPrimeMask 1 SMALL_MASK_W) 8 2
    (n := 8) (m := 17) (j := 49) check_small_8_from_49 check_small_8_tail_from_57

private theorem check_small_8_tail_from_41 : checkSmallRange (segPrimeMask 1 SMALL_MASK_W) 8 2 33 41 = true :=
  checkSmallRange_append (segPrimeMask 1 SMALL_MASK_W) 8 2
    (n := 8) (m := 25) (j := 41) check_small_8_from_41 check_small_8_tail_from_49

private theorem check_small_8_tail_from_33 : checkSmallRange (segPrimeMask 1 SMALL_MASK_W) 8 2 41 33 = true :=
  checkSmallRange_append (segPrimeMask 1 SMALL_MASK_W) 8 2
    (n := 8) (m := 33) (j := 33) check_small_8_from_33 check_small_8_tail_from_41

private theorem check_small_8_tail_from_25 : checkSmallRange (segPrimeMask 1 SMALL_MASK_W) 8 2 49 25 = true :=
  checkSmallRange_append (segPrimeMask 1 SMALL_MASK_W) 8 2
    (n := 8) (m := 41) (j := 25) check_small_8_from_25 check_small_8_tail_from_33

private theorem check_small_8_tail_from_17 : checkSmallRange (segPrimeMask 1 SMALL_MASK_W) 8 2 57 17 = true :=
  checkSmallRange_append (segPrimeMask 1 SMALL_MASK_W) 8 2
    (n := 8) (m := 49) (j := 17) check_small_8_from_17 check_small_8_tail_from_25

private theorem check_small_8_tail_from_9 : checkSmallRange (segPrimeMask 1 SMALL_MASK_W) 8 2 65 9 = true :=
  checkSmallRange_append (segPrimeMask 1 SMALL_MASK_W) 8 2
    (n := 8) (m := 57) (j := 9) check_small_8_from_9 check_small_8_tail_from_17

private theorem check_small_8_tail_from_1 : checkSmallRange (segPrimeMask 1 SMALL_MASK_W) 8 2 73 1 = true :=
  checkSmallRange_append (segPrimeMask 1 SMALL_MASK_W) 8 2
    (n := 8) (m := 65) (j := 1) check_small_8_from_1 check_small_8_tail_from_9

theorem check_bins18_small_8 : checkSmallRange (segPrimeMask 1 SMALL_MASK_W) 8 2 73 1 = true :=
  check_small_8_tail_from_1

end BuchstabSwitchingK2.FiniteSlabs.Bins18Small

namespace BuchstabSwitchingK2.FiniteSlabs.Bins18Small

open BuchstabSwitchingK2.FiniteSlabs.BitmaskSieve

private theorem check_small_4_tail_from_25 : checkSmallRange (segPrimeMask 1 SMALL_MASK_W) 4 4 13 25 = true :=
  checkSmallRange_append (segPrimeMask 1 SMALL_MASK_W) 4 4
    (n := 8) (m := 5) (j := 25) check_small_4_from_25 check_small_4_from_33

private theorem check_small_4_tail_from_17 : checkSmallRange (segPrimeMask 1 SMALL_MASK_W) 4 4 21 17 = true :=
  checkSmallRange_append (segPrimeMask 1 SMALL_MASK_W) 4 4
    (n := 8) (m := 13) (j := 17) check_small_4_from_17 check_small_4_tail_from_25

private theorem check_small_4_tail_from_9 : checkSmallRange (segPrimeMask 1 SMALL_MASK_W) 4 4 29 9 = true :=
  checkSmallRange_append (segPrimeMask 1 SMALL_MASK_W) 4 4
    (n := 8) (m := 21) (j := 9) check_small_4_from_9 check_small_4_tail_from_17

private theorem check_small_4_tail_from_1 : checkSmallRange (segPrimeMask 1 SMALL_MASK_W) 4 4 37 1 = true :=
  checkSmallRange_append (segPrimeMask 1 SMALL_MASK_W) 4 4
    (n := 8) (m := 29) (j := 1) check_small_4_from_1 check_small_4_tail_from_9

theorem check_bins18_small_4 : checkSmallRange (segPrimeMask 1 SMALL_MASK_W) 4 4 37 1 = true :=
  check_small_4_tail_from_1

end BuchstabSwitchingK2.FiniteSlabs.Bins18Small

namespace BuchstabSwitchingK2.FiniteSlabs.Bins18Small

open BuchstabSwitchingK2.FiniteSlabs.BitmaskSieve

private theorem check_small_2_tail_from_9 : checkSmallRange (segPrimeMask 1 SMALL_MASK_W) 2 8 11 9 = true :=
  checkSmallRange_append (segPrimeMask 1 SMALL_MASK_W) 2 8
    (n := 8) (m := 3) (j := 9) check_small_2_from_9 check_small_2_from_17

private theorem check_small_2_tail_from_1 : checkSmallRange (segPrimeMask 1 SMALL_MASK_W) 2 8 19 1 = true :=
  checkSmallRange_append (segPrimeMask 1 SMALL_MASK_W) 2 8
    (n := 8) (m := 11) (j := 1) check_small_2_from_1 check_small_2_tail_from_9

theorem check_bins18_small_2 : checkSmallRange (segPrimeMask 1 SMALL_MASK_W) 2 8 19 1 = true :=
  check_small_2_tail_from_1

end BuchstabSwitchingK2.FiniteSlabs.Bins18Small

namespace BuchstabSwitchingK2.FiniteSlabs.Bins18Small

open BuchstabSwitchingK2.FiniteSlabs.BitmaskSieve

private theorem check_small_1_tail_from_1 : checkSmallRange (segPrimeMask 1 SMALL_MASK_W) 1 16 10 1 = true :=
  checkSmallRange_append (segPrimeMask 1 SMALL_MASK_W) 1 16
    (n := 8) (m := 2) (j := 1) check_small_1_from_1 check_small_1_from_9

theorem check_bins18_small_1 : checkSmallRange (segPrimeMask 1 SMALL_MASK_W) 1 16 10 1 = true :=
  check_small_1_tail_from_1

end BuchstabSwitchingK2.FiniteSlabs.Bins18Small

private theorem bins18SmallMask_local :
    ∀ k : ℕ, k < BuchstabSwitchingK2.FiniteSlabs.Bins18Small.SMALL_MASK_W →
      (BuchstabSwitchingK2.FiniteSlabs.BitmaskSieve.segPrimeMask 1 BuchstabSwitchingK2.FiniteSlabs.Bins18Small.SMALL_MASK_W).testBit k = decide (2 * (1 + k) + 1).Prime :=
  (BuchstabSwitchingK2.FiniteSlabs.segPrimeMask_spec (L0 := 1)
    (W := BuchstabSwitchingK2.FiniteSlabs.Bins18Small.SMALL_MASK_W) (by decide) (by norm_num [BuchstabSwitchingK2.FiniteSlabs.Bins18Small.SMALL_MASK_W])).2

namespace BuchstabSwitchingK2.FiniteSlabs.Bins18Sound

open scoped BigOperators
open BuchstabSwitchingK2.FiniteSlabs.BitmaskSieve
open BuchstabSwitchingK2.FiniteSlabs.Bins18Small

private lemma extractPrimesGo_spec {pm : ℕ}
    (hpm : ∀ k < SMALL_MASK_W, pm.testBit k = decide (2 * (1 + k) + 1).Prime) :
    ∀ (n i : ℕ), 1 ≤ i → i + n ≤ SMALL_MASK_W + 1 →
      (extractPrimesGo pm i n).Pairwise (· < ·) ∧
      (∀ p, p ∈ extractPrimesGo pm i n ↔
        ∃ t, i ≤ t ∧ t < i + n ∧ (2 * t + 1).Prime ∧ p = 2 * t + 1)
  | 0, i, _, _ => by
    refine ⟨List.Pairwise.nil, fun p => ?_⟩
    simp only [extractPrimesGo, List.not_mem_nil, false_iff]
    rintro ⟨t, ht1, ht2, _⟩
    lia
  | n + 1, i, hi1, hbd => by
    have ih := extractPrimesGo_spec hpm n (i + 1) (by lia) (by lia)
    have hbit : pm.testBit (i - 1) = decide (2 * i + 1).Prime := by
      have h1 := hpm (i - 1) (by lia)
      rwa [show 1 + (i - 1) = i by lia] at h1
    unfold extractPrimesGo
    rw [hbit]
    by_cases hpr : (2 * i + 1).Prime
    · simp only [decide_eq_true hpr, ↓reduceIte]
      constructor
      · refine List.Pairwise.cons (fun q hq => ?_) ih.1
        rcases (ih.2 q).mp hq with ⟨t, ht1, _, _, rfl⟩
        lia
      · intro p
        simp only [List.mem_cons, ih.2]
        constructor
        · rintro (rfl | ⟨t, ht1, ht2, hpt, rfl⟩)
          · exact ⟨i, le_rfl, by lia, hpr, rfl⟩
          · exact ⟨t, by lia, by lia, hpt, rfl⟩
        · rintro ⟨t, ht1, ht2, hpt, rfl⟩
          rcases eq_or_lt_of_le ht1 with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr ⟨t, by lia, by lia, hpt, rfl⟩
    · simp only [decide_eq_false hpr, Bool.false_eq_true, ↓reduceIte]
      refine ⟨ih.1, fun p => ?_⟩
      rw [ih.2]
      constructor
      · rintro ⟨t, ht1, ht2, hpt, rfl⟩
        exact ⟨t, by lia, by lia, hpt, rfl⟩
      · rintro ⟨t, ht1, ht2, hpt, rfl⟩
        rcases eq_or_lt_of_le ht1 with rfl | hlt
        · exact False.elim (hpr hpt)
        · exact ⟨t, by lia, by lia, hpt, rfl⟩

lemma extractPrimes_spec {pm A B : ℕ}
    (hpm : ∀ k < SMALL_MASK_W, pm.testBit k = decide (2 * (1 + k) + 1).Prime)
    (hA : 1 ≤ A) (hAB : A ≤ B) (hB : B ≤ 22026) :
    let ps := extractPrimes pm ((A + 1) / 2) ((B + 1) / 2)
    ps.Nodup ∧ ps.toFinset = oddPrimesIoc A B := by
  set L0 := (A + 1) / 2
  set L1 := (B + 1) / 2
  have hL0 : 1 ≤ L0 := by dsimp [L0]; lia
  have hL01 : L0 ≤ L1 := Nat.div_le_div_right (by lia)
  have hL1_bd : L1 ≤ SMALL_MASK_W + 1 := by dsimp [L1, SMALL_MASK_W]; lia
  have hgo := extractPrimesGo_spec hpm (L1 - L0) L0 hL0 (by lia)
  refine ⟨List.Pairwise.imp (fun h => ne_of_lt h) hgo.1, ?_⟩
  rw [oddPrimesIoc_eq_image_idx hA]
  ext p
  simp only [extractPrimes, List.mem_toFinset, hgo.2, Finset.mem_image, oddPrimesIdx,
    Finset.mem_filter, Finset.mem_Ico]
  constructor
  · rintro ⟨t, ht1, ht2, hpr, rfl⟩
    exact ⟨t, ⟨⟨ht1, by lia⟩, hpr⟩, rfl⟩
  · rintro ⟨t, ⟨⟨ht1, ht2⟩, hpr⟩, rfl⟩
    exact ⟨t, ht1, by lia, hpr, rfl⟩

end BuchstabSwitchingK2.FiniteSlabs.Bins18Sound

namespace BuchstabSwitchingK2.FiniteSlabs.Bins18Sound

open scoped BigOperators
open BuchstabSwitchingK2.FiniteSlabs.BitmaskSieve
open BuchstabSwitchingK2.FiniteSlabs.Bins18Small

lemma restMass28Loop_sound :
    ∀ (ps : List ℕ) (acc : ℕ), ps.Nodup → (∀ p ∈ ps, 1 < p) →
      (acc : ℝ) / (S28 : ℝ) + ∑ p ∈ ps.toFinset, (1 : ℝ) / ((p : ℝ) - 1) ≤
        (restMass28Loop ps acc : ℝ) / (S28 : ℝ)
  | [], acc, _, _ => by simp [restMass28Loop]
  | p :: ps, acc, hnd, hgt => by
    rw [List.nodup_cons] at hnd
    have hp1 : 1 < p := hgt p List.mem_cons_self
    have hps_gt : ∀ q ∈ ps, 1 < q := fun q hq => hgt q (List.mem_cons_of_mem p hq)
    have hS28_eq : ((S28Nat : ℕ) : ℝ) = (S28 : ℝ) := by unfold S28Nat S28; norm_num
    have hS28_pos : (0 : ℝ) < (S28 : ℝ) := S28_real_pos
    have hterm : (1 : ℝ) / ((p : ℝ) - 1) ≤ (ceilDivNat S28Nat (p - 1) : ℝ) / (S28 : ℝ) := by
      have hp_sub : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub (by lia), Nat.cast_one]
      have hcd := le_ceilDivNat_real S28Nat (p - 1) (by lia)
      rw [hp_sub, hS28_eq] at hcd
      have hp_pos : (0 : ℝ) < (p : ℝ) - 1 := by
        have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp1
        linarith
      rw [div_le_div_iff₀ hp_pos hS28_pos, one_mul]
      rwa [div_le_iff₀ hp_pos] at hcd
    have hih := restMass28Loop_sound ps (acc + ceilDivNat S28Nat (p - 1)) hnd.2 hps_gt
    have hmem : p ∉ ps.toFinset := by simpa [List.mem_toFinset] using hnd.1
    rw [List.toFinset_cons, Finset.sum_insert hmem]
    unfold restMass28Loop
    have hadd : ((acc + ceilDivNat S28Nat (p - 1) : ℕ) : ℝ) / (S28 : ℝ) =
        (acc : ℝ) / (S28 : ℝ) + (ceilDivNat S28Nat (p - 1) : ℝ) / (S28 : ℝ) := by
      push_cast; ring
    linarith

end BuchstabSwitchingK2.FiniteSlabs.Bins18Sound

namespace BuchstabSwitchingK2.FiniteSlabs.Bins18Sound

open scoped BigOperators
open BuchstabSwitchingK2.FiniteSlabs.BitmaskSieve
open BuchstabSwitchingK2.FiniteSlabs.Bins18Small

lemma surv28Loop_sound :
    ∀ (ps : List ℕ) (acc : ℕ), ps.Nodup → (∀ p ∈ ps, 3 ≤ p) →
      (surv28Loop ps acc : ℝ) / (S28 : ℝ) ≤
        ((acc : ℝ) / (S28 : ℝ)) * ∏ p ∈ ps.toFinset, (1 - (1 : ℝ) / ((p : ℝ) - 1))
  | [], acc, _, _ => by simp [surv28Loop]
  | p :: ps, acc, hnd, h3 => by
    rw [List.nodup_cons] at hnd
    have hp3 : 3 ≤ p := h3 p List.mem_cons_self
    have hps3 : ∀ q ∈ ps, 3 ≤ q := fun q hq => h3 q (List.mem_cons_of_mem p hq)
    have hS28_pos : (0 : ℝ) < (S28 : ℝ) := S28_real_pos
    have hfac_eq : 1 - (1 : ℝ) / ((p : ℝ) - 1) = ((p - 2 : ℕ) : ℝ) / ((p - 1 : ℕ) : ℝ) := by
      have hp1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub (by lia), Nat.cast_one]
      have hp2 : ((p - 2 : ℕ) : ℝ) = (p : ℝ) - 2 := by rw [Nat.cast_sub (by lia)]; norm_num
      have hpos : (p : ℝ) - 1 ≠ 0 := by
        have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
        linarith
      rw [hp1, hp2]; field_simp [hpos]; ring
    have hstep : (((acc * (p - 2)) / (p - 1) : ℕ) : ℝ) / (S28 : ℝ) ≤
        ((acc : ℝ) / (S28 : ℝ)) * (1 - (1 : ℝ) / ((p : ℝ) - 1)) := by
      rw [hfac_eq]
      have hd := nat_div_real_le (acc * (p - 2)) (p - 1) (by lia)
      have hmul : (((acc * (p - 2) : ℕ) : ℝ) / ((p - 1 : ℕ) : ℝ)) / (S28 : ℝ) =
          ((acc : ℝ) / (S28 : ℝ)) * (((p - 2 : ℕ) : ℝ) / ((p - 1 : ℕ) : ℝ)) := by
        push_cast; ring
      calc (((acc * (p - 2)) / (p - 1) : ℕ) : ℝ) / (S28 : ℝ)
          ≤ (((acc * (p - 2) : ℕ) : ℝ) / ((p - 1 : ℕ) : ℝ)) / (S28 : ℝ) :=
            div_le_div_of_nonneg_right hd hS28_pos.le
        _ = _ := hmul
    have hprod_nn : 0 ≤ ∏ q ∈ ps.toFinset, (1 - (1 : ℝ) / ((q : ℝ) - 1)) := by
      refine Finset.prod_nonneg fun q hq => ?_
      have hq3 : 3 ≤ q := hps3 q (List.mem_toFinset.mp hq)
      have hqR : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
      have : (1 : ℝ) / ((q : ℝ) - 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      linarith
    have hih := surv28Loop_sound ps ((acc * (p - 2)) / (p - 1)) hnd.2 hps3
    have hmem : p ∉ ps.toFinset := by simpa [List.mem_toFinset] using hnd.1
    rw [List.toFinset_cons, Finset.prod_insert hmem]
    unfold surv28Loop
    calc (surv28Loop ps ((acc * (p - 2)) / (p - 1)) : ℝ) / (S28 : ℝ)
        ≤ ((((acc * (p - 2)) / (p - 1) : ℕ) : ℝ) / (S28 : ℝ)) *
            ∏ q ∈ ps.toFinset, (1 - (1 : ℝ) / ((q : ℝ) - 1)) := hih
      _ ≤ (((acc : ℝ) / (S28 : ℝ)) * (1 - (1 : ℝ) / ((p : ℝ) - 1))) *
            ∏ q ∈ ps.toFinset, (1 - (1 : ℝ) / ((q : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_right hstep hprod_nn
      _ = _ := by ring

end BuchstabSwitchingK2.FiniteSlabs.Bins18Sound

namespace BuchstabSwitchingK2.FiniteSlabs.Bins18Sound

open scoped BigOperators
open BuchstabSwitchingK2.FiniteSlabs.BitmaskSieve
open BuchstabSwitchingK2.FiniteSlabs.Bins18Small

private lemma checkSmallBin_sound {pm stepInv stride j : ℕ} {b : PrimeBin18}
    (hpm : ∀ k < SMALL_MASK_W, pm.testBit k = decide (2 * (1 + k) + 1).Prime)
    (hs : 0 < stepInv) (hprod : stepInv * stride = 16)
    (hj160 : j * stride ≤ 160)
    (hchk : checkSmallBin pm stride j b = true) :
    PrimeBin18Valid stepInv j b := by
  have hj304 : j * stride ≤ 304 := by lia
  have hbin := bin_eps16_eq hs hprod hj304
  set A := eps16 ((j - 1) * stride)
  set B := eps16 (j * stride)
  have hjm : (j - 1) * stride ≤ j * stride := Nat.mul_le_mul_right stride (Nat.sub_le j 1)
  have hA1 : 1 ≤ A := eps16_ge_one (hjm.trans hj304)
  have hAB : A ≤ B := eps16_mono_le hjm hj304
  have hB22 : B ≤ 22026 := by
    have := eps16_mono_le hj160 (by decide : 160 ≤ 304)
    rwa [eps16_160_eq] at this
  have hps := extractPrimes_spec hpm hA1 hAB hB22
  set ps := extractPrimes pm ((A + 1) / 2) ((B + 1) / 2)
  set smallP := ps.filter (fun p => Nat.ble p 8191)
  set restP := ps.filter (fun p => Nat.blt 8191 p)
  unfold checkSmallBin at hchk
  simp only [Bool.and_eq_true, beq_iff_eq, bleInt_eq, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨hsmall_eq, hcnt⟩, hmassNN⟩, hmass⟩, hsurvPos⟩, hsurv⟩
  have hsmall_nd : smallP.Nodup := hps.1.filter _
  have hrest_nd : restP.Nodup := hps.1.filter _
  have hsdiff : oddPrimesIoc A B \ b.smallPrimes.toFinset = restP.toFinset := by
    rw [hsmall_eq, ← hps.2]
    ext p
    simp only [Finset.mem_sdiff, List.mem_toFinset, restP, List.mem_filter,
      Nat.ble_eq, Nat.blt]
    constructor
    · rintro ⟨hp, hnot⟩
      refine ⟨hp, ?_⟩
      by_contra hle
      exact hnot ⟨hp, by lia⟩
    · rintro ⟨hp, hgt⟩
      exact ⟨hp, fun h => by lia⟩
  have hall3 : ∀ p ∈ ps, 3 ≤ p := by
    intro p hp
    have hm : p ∈ oddPrimesIoc A B := by rw [← hps.2]; exact List.mem_toFinset.mpr hp
    simp only [oddPrimesIoc, Finset.mem_filter] at hm
    lia
  have hrest3 : ∀ p ∈ restP, 1 < p := fun p hp => by
    have := hall3 p (List.mem_of_mem_filter hp); lia
  refine ⟨?_, ?_, ?_, ?_, hmassNN, by lia, ?_⟩
  · rw [hsmall_eq]; exact hsmall_nd
  · intro p hp
    rw [hbin, ← hps.2, List.mem_toFinset]
    rw [hsmall_eq] at hp
    exact List.mem_of_mem_filter hp
  · rw [hbin, hsdiff, List.toFinset_card_of_nodup hrest_nd]
    exact checkSciCount18_sound hcnt
  · rw [hbin, hsdiff]
    have hrm := restMass28Loop_sound restP 0 hrest_nd hrest3
    simp only [Nat.cast_zero, zero_div, zero_add] at hrm
    have hmR : ((restMass28Loop restP 0 : ℕ) : ℝ) ≤ (b.restMassHi : ℝ) := by exact_mod_cast hmass
    exact hrm.trans (div_le_div_of_nonneg_right hmR S28_real_pos.le)
  · unfold oddPrimeBinSurvival
    rw [hbin, ← hps.2]
    have hsv := surv28Loop_sound ps S28Nat hps.1 hall3
    have hS28_eq : ((S28Nat : ℕ) : ℝ) = (S28 : ℝ) := by unfold S28Nat S28; norm_num
    rw [hS28_eq, div_self S28_real_pos.ne', one_mul] at hsv
    have hsR : (b.survLo18 : ℝ) ≤ ((surv28Loop ps S28Nat : ℕ) : ℝ) := by exact_mod_cast hsurv
    exact (div_le_div_of_nonneg_right hsR S28_real_pos.le).trans hsv

lemma bins18_small_valid_of_range {pm stepInv stride n : ℕ}
    (hpm : ∀ k < SMALL_MASK_W, pm.testBit k = decide (2 * (1 + k) + 1).Prime)
    (hs : 0 < stepInv) (hprod : stepInv * stride = 16) (hn : n * stride ≤ 160)
    (hchk : checkSmallRange pm stepInv stride n 1 = true) :
    ∀ j, 1 ≤ j → j ≤ n → PrimeBin18Valid stepInv j (bins18For stepInv j) := by
  intro j hj1 hjn
  have hb := checkSmallRange_spec pm stepInv stride n 1 hchk j hj1 (by lia)
  exact checkSmallBin_sound hpm hs hprod (by nlinarith) hb

end BuchstabSwitchingK2.FiniteSlabs.Bins18Sound

namespace BuchstabSwitchingK2.FiniteSlabs.Bins18Sound

open scoped BigOperators
open BuchstabSwitchingK2.FiniteSlabs.BitmaskSieve
open BuchstabSwitchingK2.FiniteSlabs.Bins18Small

/-- The 215 bins checked by exact small-prime extraction, including the four mixed bins. -/
theorem bins18_small_valid :
    (∀ j, 1 ≤ j → j ≤ 76 → PrimeBin18Valid 16 j (bins18For 16 j)) ∧
    (∀ j, 1 ≤ j → j ≤ 73 → PrimeBin18Valid 8 j (bins18For 8 j)) ∧
    (∀ j, 1 ≤ j → j ≤ 37 → PrimeBin18Valid 4 j (bins18For 4 j)) ∧
    (∀ j, 1 ≤ j → j ≤ 19 → PrimeBin18Valid 2 j (bins18For 2 j)) ∧
    (∀ j, 1 ≤ j → j ≤ 10 → PrimeBin18Valid 1 j (bins18For 1 j)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact bins18_small_valid_of_range (pm := segPrimeMask 1 SMALL_MASK_W)
      (stepInv := 16) (stride := 1) (n := 76)
      bins18SmallMask_local (by decide) (by decide) (by decide) check_bins18_small_16
  · exact bins18_small_valid_of_range (pm := segPrimeMask 1 SMALL_MASK_W)
      (stepInv := 8) (stride := 2) (n := 73)
      bins18SmallMask_local (by decide) (by decide) (by decide) check_bins18_small_8
  · exact bins18_small_valid_of_range (pm := segPrimeMask 1 SMALL_MASK_W)
      (stepInv := 4) (stride := 4) (n := 37)
      bins18SmallMask_local (by decide) (by decide) (by decide) check_bins18_small_4
  · exact bins18_small_valid_of_range (pm := segPrimeMask 1 SMALL_MASK_W)
      (stepInv := 2) (stride := 8) (n := 19)
      bins18SmallMask_local (by decide) (by decide) (by decide) check_bins18_small_2
  · exact bins18_small_valid_of_range (pm := segPrimeMask 1 SMALL_MASK_W)
      (stepInv := 1) (stride := 16) (n := 10)
      bins18SmallMask_local (by decide) (by decide) (by decide) check_bins18_small_1

end BuchstabSwitchingK2.FiniteSlabs.Bins18Sound

/-- Validity of every high-precision ordinary bin in the K2 fine sieve. -/
theorem BuchstabSwitchingK2.FiniteSlabs.bins18AllSound_local :
    BuchstabSwitchingK2.CitedPremises.UpstreamGRHPremise →
    (∀ j : ℕ, 1 ≤ j → j ≤ 76 →
      BuchstabSwitchingK2.FiniteSlabs.PrimeBin18Valid 16 j (BuchstabSwitchingK2.FiniteSlabs.bins18For 16 j)) ∧
    (∀ j : ℕ, 1 ≤ j → j ≤ 174 →
      BuchstabSwitchingK2.FiniteSlabs.PrimeBin18Valid 8 j (BuchstabSwitchingK2.FiniteSlabs.bins18For 8 j)) ∧
    (∀ j : ℕ, 1 ≤ j → j ≤ 132 →
      BuchstabSwitchingK2.FiniteSlabs.PrimeBin18Valid 4 j (BuchstabSwitchingK2.FiniteSlabs.bins18For 4 j)) ∧
    (∀ j : ℕ, 1 ≤ j → j ≤ 170 →
      BuchstabSwitchingK2.FiniteSlabs.PrimeBin18Valid 2 j (BuchstabSwitchingK2.FiniteSlabs.bins18For 2 j)) ∧
    (∀ j : ℕ, 1 ≤ j → j ≤ 348 →
      BuchstabSwitchingK2.FiniteSlabs.PrimeBin18Valid 1 j (BuchstabSwitchingK2.FiniteSlabs.bins18For 1 j)) := by
  intro hGRH
  rcases BuchstabSwitchingK2.FiniteSlabs.Bins18Sound.bins18_small_valid with ⟨h16Small, h8Small, h4Small, h2Small, h1Small⟩
  rcases Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18MidSound with ⟨h8Mid, h4Mid, h2Mid, h1Mid⟩
  rcases BuchstabSwitchingK2.FiniteSlabs.Bins18Sound.bins18_grh_tail_valid_of_grh hGRH with ⟨h8Grh, h4Grh, h2Grh, h1Grh⟩
  refine ⟨h16Small, ?_, ?_, ?_, ?_⟩
  · intro j hj1 hj2
    by_cases h1 : j ≤ 73
    · exact h8Small j hj1 h1
    · by_cases h2 : j ≤ 152
      · exact h8Mid j (by lia) h2
      · exact h8Grh j (by lia) hj2
  · intro j hj1 hj2
    by_cases h1 : j ≤ 37
    · exact h4Small j hj1 h1
    · by_cases h2 : j ≤ 76
      · exact h4Mid j (by lia) h2
      · exact h4Grh j (by lia) hj2
  · intro j hj1 hj2
    by_cases h1 : j ≤ 19
    · exact h2Small j hj1 h1
    · by_cases h2 : j ≤ 38
      · exact h2Mid j (by lia) h2
      · exact h2Grh j (by lia) hj2
  · intro j hj1 hj2
    by_cases h1 : j ≤ 10
    · exact h1Small j hj1 h1
    · by_cases h2 : j ≤ 19
      · exact h1Mid j (by lia) h2
      · exact h1Grh j (by lia) hj2
