import Mathlib
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.TypeI.PerA
import Conjectures.TwinPrimes.OppositeShiftsWithTheSameSmallPrimeProduct.BrunTail

open private dvd_Pia_le_pow card_I12_le hS_le_sq abs_κS_le from Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.TypeI.PerA
open Finset Filter Topology KcShiftP71 KcShiftP71.TypeI

noncomputable section
namespace OppositeT75

def bvSum (Y : ℝ) :=
  ∑ m ∈ Icc 1 (⌊Y ^ (2/5:ℝ)⌋₊),
    (m.divisors.card:ℝ)^2 * ChenCore.maxPrimeAPError Y m

def apBound (x Y U z : ℝ) (R : ℕ) :=
  16 * Real.log x ^ 2 * bvSum Y + 8 * Real.log x * (U^2 * z^(R+1))

variable {W d lo hi R : ℕ} {r : Bool} {x Y U z : ℝ}

lemma height_le (F : SieveFrame W d lo hi r x Y U z R)
    {e : ℕ} (he : e ∈ Dle z 2 d R) : (e:ℝ) ≤ z^(R+1) :=
  dvd_Pia_le_pow z (by linarith [F.hz]) 2 d e (R+1)
    (Nat.dvd_of_mem_divisors (mem_filter.mp he).1)
    (Nat.le_succ_of_le (mem_filter.mp he).2)

lemma card_height_le (F : SieveFrame W d lo hi r x Y U z R) :
    ((Dle z 2 d R).card:ℝ) ≤ z^(R+1) := by
  have h : Dle z 2 d R ⊆ Icc 1 ⌊z^(R+1)⌋₊ := by
    intro e he
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors (mem_filter.mp he).1,
      Nat.le_floor (height_le F he)⟩
  have hcard := card_le_card h
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hcard
  have hz : 0 ≤ z := by linarith [F.hz]
  exact le_trans (by exact_mod_cast hcard) (Nat.floor_le (by positivity))

lemma grouped (F : SieveFrame W d lo hi r x Y U z R) :
    ∑ i ∈ I12 U, ∑ e ∈ Dle z 2 d R, ChenCore.maxPrimeAPError Y (W * (hS i * e)) ≤
      2 * bvSum Y := by
  let M := ⌊Y ^ (2/5:ℝ)⌋₊
  have hw := F.hw
  have hp : W ≠ 0 := by omega
  let h := fun i : Ind => W * hS i
  have hh : ∀ i ∈ I12 U, h i ≠ 0 := fun i hi' => Nat.mul_ne_zero hp (hS_ne_zero U i hi')
  have hmaps : ∀ i ∈ I12 U, ∀ e ∈ Dle z 2 d R, h i * e ∈ Icc 1 M := by
    intro i hi' e he
    have he1 : 1 ≤ e := Nat.pos_of_mem_divisors (mem_filter.mp he).1
    refine mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (hh i hi') (by omega)),
      Nat.le_floor ?_⟩
    unfold h
    push_cast
    exact le_trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (hS_le_sq U F.hu hi') (Nat.cast_nonneg W))
      (height_le F he) (Nat.cast_nonneg _) (by positivity)) F.hmod
  have hcount (m : ℕ) (hm : m ∈ Icc 1 M) :
      (((I12 U).filter fun i => h i ∣ m).card:ℝ) ≤ 2 * (m.divisors.card:ℝ)^2 := by
    have hm0 : m ≠ 0 := by have := (mem_Icc.mp hm).1; omega
    have hs : ((I12 U).filter fun i => h i ∣ m) ⊆ (I12 U).filter (fun i => hS i ∣ m) := by
      intro i hi'
      obtain ⟨hi₁,hi₂⟩ := mem_filter.mp hi'
      exact mem_filter.mpr ⟨hi₁,dvd_trans (dvd_mul_left _ W) hi₂⟩
    exact_mod_cast (card_le_card hs).trans (card_I12_dvd_le U m hm0)
  have g := sum_pairs_le (I12 U) h hh (Dle z 2 d R) M hmaps
    (fun m => 2 * (m.divisors.card:ℝ)^2) hcount
    (ChenCore.maxPrimeAPError Y) (PrimeBV.maxPrimeAPError_nonneg Y)
  simp only [h,mul_assoc] at g
  unfold bvSum
  rw [mul_sum]
  simpa only [M,mul_assoc] using g

lemma paired_term (F : SieveFrame W d lo hi r x Y U z R)
    {i : Ind} (hi' : i ∈ I12 U) {e : ℕ} (he : e ∈ Dle z 2 d R) :
    |κS z i| *
      |(ArithmeticFunction.moebius e:ℝ) *
        (row W d lo hi (hS i*e) r (-2) i - row W d lo hi (hS i*e) (!r) 2 i)| ≤
      8 * Real.log x ^ 2 * ChenCore.maxPrimeAPError Y (W * (hS i * e)) + 4 * Real.log x := by
  have hL := Real.log_nonneg (show 1 ≤ x by linarith [F.hx])
  have hE := PrimeBV.maxPrimeAPError_nonneg Y (W * (hS i * e))
  by_cases hκ : κS z i = 0
  · rw [hκ,abs_zero,zero_mul]
    positivity
  have he1 : 1 ≤ e := Nat.pos_of_mem_divisors (mem_filter.mp he).1
  have hm := Nat.mul_pos (Nat.pos_of_ne_zero (hS_ne_zero U i hi')) he1
  have hed : e ∣ Pia z 2 d := Nat.dvd_of_mem_divisors (mem_filter.mp he).1
  obtain ⟨hd,hn⟩ := F.coprime hi' hκ hed (Or.inr rfl)
  have hg := pair_point F.toFrame hm hd hn hi'
  have hμ : |(ArithmeticFunction.moebius e:ℝ)| ≤ 1 := by
    rcases ArithmeticFunction.moebius_eq_or e with h|h|h <;> rw [h] <;> norm_num
  rw [abs_mul]
  refine (mul_le_mul (abs_κS_le z U x F.hx F.hu F.hux hi')
    (mul_le_mul hμ hg (abs_nonneg _) zero_le_one) (by positivity) hL).trans ?_
  exact le_of_eq (by ring)

lemma trunc_diff (F : SieveFrame W d lo hi r x Y U z R) :
    |truncRow W d lo hi r (-2) z U R - truncRow W d lo hi (!r) 2 z U R| ≤
      apBound x Y U z R := by
  unfold truncRow
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hL := Real.log_nonneg (show 1 ≤ x by linarith [F.hx])
  apply le_trans (b := ∑ i ∈ I12 U, ∑ e ∈ Dle z 2 d R,
     (8 * Real.log x ^ 2 * ChenCore.maxPrimeAPError Y (W * (hS i * e)) + 4 * Real.log x))
  · refine sum_le_sum fun i hi' => ?_
    rw [← mul_sub,abs_mul,← sum_sub_distrib]
    refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (abs_nonneg _)).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun e he => ?_
    rw [← mul_sub]
    exact paired_term F hi' he
  · simp only [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
    have hB := mul_le_mul_of_nonneg_left (grouped F) (show 0 ≤ 8 * Real.log x ^ 2 by positivity)
    have hC := mul_le_mul_of_nonneg_right (mul_le_mul (card_I12_le U F.hu)
      (card_height_le F) (Nat.cast_nonneg _) (by positivity)) (show 0 ≤ 4 * Real.log x by positivity)
    unfold apBound
    linarith only [hB,hC]

lemma local_diff (F : SieveFrame W d lo hi r x Y U z R) :
    |phiRow W d lo hi r (-2) z U - phiRow W d lo hi (!r) 2 z U| ≤
      2 * brunBound x Y U z R + apBound x Y U z R := by
  have h₁ := (trunc_est F r (Or.inl rfl)).trans (tail_est F r (Or.inl rfl))
  have h₂ := (trunc_est F (!r) (Or.inr rfl)).trans (tail_est F (!r) (Or.inr rfl))
  have h₃ := trunc_diff F
  rw [abs_le] at h₁ h₂ h₃ ⊢
  constructor <;> linarith

end OppositeT75
