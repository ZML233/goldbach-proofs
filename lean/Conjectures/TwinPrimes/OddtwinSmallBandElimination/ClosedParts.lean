import Conjectures.TwinPrimes.OddtwinHalfComplementCross.Bridge
import Conjectures.TwinPrimes.OddtwinHalfComplementCross.Marks
import Conjectures.TwinPrimes.OddtwinSmallBandElimination.ClosedSwitchDefs

open scoped Classical Polynomial
open Finset Polynomial Filter
open DswCubicOT DswCubicOT.Mark DswCubicOT.RoughDiscrepancy DswCubicOT.Char3ClosureAssembly
open DswCubicOT.Char3ConcreteUnsigned DswCubicOT.Char3UnsignedClosure HalfCross

namespace SmallBandMid
noncomputable section

def middle : Set ℝ := Set.Icc (6/25) (9/20)
def test (c t : ℝ) : ℝ := tieWeight t * (t - c) / (c+1)
def first (c t : ℝ) : ℝ :=
  if t ∈ Set.Ico 0 (19/40) then (1-c-t)/(c+1) else 0
def last (c t : ℝ) : ℝ :=
  if t ∈ Set.Icc (19/40) (1/2) then tieWeight t * (1-c-t)/(c+1) else 0

def mid (c : ℝ) := SmallBandSelected.raw middle (test c)
def initial (c : ℝ) (n : ℕ) := unsignedMarkType n (19/40) (first c)
def finalPart (c : ℝ) := SmallBandSelected.sel (last c) (1/2)

lemma test_bound {c : ℝ} (hc : 0 < c) (t : ℝ) (ht : t ∈ middle) : |test c t| ≤ 1 := by
  unfold test
  rw [abs_div, abs_of_pos (show 0 < c+1 by linarith), div_le_iff₀ (by linarith), one_mul]
  unfold tieWeight
  split <;> rw [abs_le] <;> constructor <;> linarith [ht.1, ht.2]

lemma first_bound {c : ℝ} (hc : 0 < c) (t : ℝ) : |first c t| ≤ 1 := by
  unfold first
  split
  next ht =>
    rw [abs_div, abs_of_pos (show 0 < c+1 by linarith), div_le_iff₀ (by linarith), one_mul,
      abs_le]
    constructor <;> linarith [ht.1, ht.2]
  · norm_num

lemma last_bound {c : ℝ} (hc : 0 < c) (t : ℝ) : |last c t| ≤ 1 := by
  unfold last
  split
  next ht =>
    rw [abs_div, abs_of_pos (show 0 < c+1 by linarith), div_le_iff₀ (by linarith), one_mul]
    unfold tieWeight
    split <;> rw [abs_le] <;> constructor <;> linarith [ht.1, ht.2]
  · norm_num

lemma last_zero (c t : ℝ) (ht : t < 19/40) : last c t = 0 := by
  exact ite_eq_right fun h => (not_le.mpr ht) h.1

private lemma part_weight_nonneg (n : ℕ) (m : Multiset ℕ) (s : Finset ↥(partLabels m)) :
    0 ≤ mass (partWeight n m) s :=
  sum_nonneg fun _ _ => by unfold partWeight; positivity

lemma prime_eq {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 0 < n)
    (m : Multiset ℕ) (hm : m.sum = n) :
    p1Type m = band c (Set.Iic (1/2)) n m + (c+1) * (initial c n m + finalPart c n m) := by
  have : Nonempty ↥(partLabels m) := by
    rw [← Fintype.card_pos_iff, Fintype.card_coe, card_partLabels]
    have hnz : m ≠ 0 := fun h => by simp [h] at hm; omega
    exact Multiset.card_pos.mpr hnz
  rw [← sub_eq_iff_eq_add']
  change p1 ↥(partLabels m) - Z (partWeight n m) (Set.Iic (1/2)) (fun t => t - c) =
    (c+1) * (unsignedMarkType n (19/40) (first c) m + unsignedMarkType n (1/2) (last c) m)
  rw [← Zc_eq_Z_lower, prime_sub_Zc_marked_only _ (sum_partWeight hn hm)]
  unfold unsignedMarkType
  rw [← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun s _ => ?_
  have ht := part_weight_nonneg n m s
  set t := mass (partWeight n m) s
  unfold lowerWeight first last
  simp only [Set.mem_Ico, Set.mem_Icc]
  by_cases ha : t < 19/40
  · have hb : t ≤ 1/2 := by linarith
    rw [ite_eq_left hb, ite_eq_left hb, ite_eq_left ha.le, ite_eq_left (And.intro ht ha),
      ite_eq_right (show ¬ (19/40 ≤ t ∧ t ≤ 1/2) from fun h => (not_le.mpr ha) h.1),
      tieWeight, ite_eq_right (show t ≠ 1/2 by linarith)]
    field_simp <;> ring
  · have hlo : (if t ≤ 19/40 then mobiusSign s *
        (if 0 ≤ t ∧ t < 19/40 then (1-c-t)/(c+1) else 0) else 0) = 0 := by
      rw [ite_eq_right (show ¬ (0 ≤ t ∧ t < 19/40) from fun h => ha h.2), mul_zero, ite_self]
    rw [hlo, zero_add]
    by_cases hb : t ≤ 1/2
    · rw [ite_eq_left hb, ite_eq_left hb, ite_eq_left (And.intro (le_of_not_gt ha) hb)]
      field_simp <;> ring
    · rw [ite_eq_right hb, ite_eq_right hb]
      ring

lemma split_full (c : ℝ) (n : ℕ) (m : Multiset ℕ) :
    band c (Set.Iic (1/2)) n m =
      band c (Set.Ico 0 (6/25)) n m + band c (Set.Icc (6/25) (1/2)) n m := by
  unfold band Z
  rw [← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  have ht := part_weight_nonneg n m s
  simp only [Set.mem_Iic, Set.mem_Ico, Set.mem_Icc]
  set t := mass (partWeight n m) s
  by_cases ha : t < 6/25
  · simp only [ht, ha, show t ≤ 1/2 by linarith, not_le.mpr ha, true_and, false_and,
      ite_true, ite_false, add_zero]
  · simp only [ha, le_of_not_gt ha, and_false, true_and, ite_false, zero_add]

lemma split_mid {c : ℝ} (hc : 0 < c) (n : ℕ) (m : Multiset ℕ) :
    band c (Set.Icc 0 (9/20)) n m =
      band c (Set.Ico 0 (6/25)) n m + (c+1) * mid c n m := by
  change band c (Set.Icc 0 (9/20)) n m =
      band c (Set.Ico 0 (6/25)) n m + (c+1) * ZRawType n middle (test c) m
  unfold band Z ZRawType ZRaw middle
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  have ht := part_weight_nonneg n m s
  simp only [Set.mem_Ico, Set.mem_Icc]
  set t := mass (partWeight n m) s
  by_cases ha : t < 6/25
  · simp only [ht, ha, show t ≤ 9/20 by linarith, not_le.mpr ha, true_and, false_and,
      ite_true, ite_false, mul_zero, add_zero]
  · simp only [ht, ha, le_of_not_gt ha, true_and, ite_false, zero_add]
    split
    · unfold test
      field_simp
    · rw [mul_zero]

variable {F : Type} [Field F] [Fintype F]

lemma hat_D (κ : ℝ) (n : ℕ) (s : Fˣ) (h : F[X]) (f g : Multiset ℕ → ℝ) :
    Hat.D κ n s h f g = roughDiscrepancy F κ n s h f g := by
  have he (f g : Multiset ℕ → ℝ) :
      Hat.emp κ n s h f g = empiricalPairMeasure F κ n s h f g :=
    HalfCross.emp_eq κ n s h f g
  have hm (f : Multiset ℕ → ℝ) : Hat.model κ n f = modelMeasure κ n f :=
    HalfCross.model_eq κ n f
  unfold Hat.D Hat.dir
  rw [he, he, hm, hm]
  rfl

lemma inter_identity {c : ℝ} (hc : 0 < c) (κ : ℝ) (n : ℕ) (s : Fˣ) (h : F[X]) :
    let D := roughDiscrepancy F κ n s h
    let A := band c (Set.Iic (1/2)) n
    let B := band c (Set.Icc 0 (9/20)) n
    let L := band c (Set.Ico 0 (6/25)) n
    let K := band c (Set.Icc (6/25) (1/2)) n
    D p1Type B - D A B - (D p1Type L - D L L - D K L) =
      (c+1)^2 * (D (initial c n) (mid c n) + D (mid c n) (finalPart c n)) := by
  intro D A B L K
  have hB (f : Multiset ℕ → ℝ) : D f B = D f L + (c+1) * D f (mid c n) := by
    change roughDiscrepancy F κ n s h f B = _
    rw [roughDiscrepancy_congr_right F (g₂ := fun m => L m + (c+1)*mid c n m)
      (fun _ m _ _ => split_mid hc n m), roughDiscrepancy_add_right,
      roughDiscrepancy_const_mul_right]
  have hAL : D A L = D L L + D K L := by
    change roughDiscrepancy F κ n s h A L = _
    rw [roughDiscrepancy_congr_left F (f₂ := fun m => L m + K m)
      (fun _ m _ _ => split_full c n m), roughDiscrepancy_add_left]
  have hp : D p1Type (mid c n) = D A (mid c n) +
      (c+1) * (D (initial c n) (mid c n) + D (finalPart c n) (mid c n)) := by
    change roughDiscrepancy F κ n s h p1Type (mid c n) = _
    rw [roughDiscrepancy_congr_left F (f₂ := fun m =>
      A m + (c+1) * (initial c n m + finalPart c n m))
      (fun hn m hm _ => prime_eq hc hn m hm), roughDiscrepancy_add_left,
      roughDiscrepancy_const_mul_left, roughDiscrepancy_add_left]
  have hs : D (finalPart c n) (mid c n) = D (mid c n) (finalPart c n) := by
    unfold D roughDiscrepancy
    rw [add_comm]
  rw [hB p1Type, hB A, hAL, hp, hs]
  ring

lemma initial_vanish (hq : 3 ≤ Fintype.card F) {c : ℝ} (hc : 0 < c) :
    VanishesUniformly (F := F) (fun κ n s h =>
      roughDiscrepancy F κ n s h (initial c n) (mid c n)) := by
  apply vanishesUniformly_roughDiscrepancy_of_directed F (initial c) (mid c)
  refine vanishesUniformly_unsignedMark_of_bounded hq (c := 19/40) (M_φ := 1)
    (C₁ := 0) (C₂ := 1) (by norm_num) (by norm_num) zero_le_one le_rfl zero_le_one
    (first c) (first_bound hc) (mid c) ?_
  intro n _ m _ _
  rw [zero_add, one_mul]
  exact SmallBandSelected.raw_bound middle (test c) (test_bound hc) n m

end
end SmallBandMid
