import Mathlib
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.TypeI.PerA
import Conjectures.TwinPrimes.OppositeShiftsWithTheSameSmallPrimeProduct.Truncated

open private card_Deq_le card_I12_le sum_I12_inv_totient_le_20 abs_κS_le from Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.TypeI.PerA
open Finset Filter Topology KcShiftP71 KcShiftP71.TypeI

noncomputable section
namespace OppositeT75

variable {W d lo hi R M : ℕ} {r : Bool} {x Y U z : ℝ} {N : ℤ}

lemma card_ap (S : Finset ℕ) (hY : 0 ≤ Y) (hu : ∀ q ∈ S, (q:ℝ) ≤ Y)
    (hM : 1 ≤ M) (c : ℕ) (hC : ∀ q ∈ S, q % M = c) :
    (S.card:ℝ) ≤ Y / M + 1 := by
  have hM' : 0 < (M:ℝ) := by exact_mod_cast hM
  have h : S.card ≤ (range (⌊Y/(M:ℝ)⌋₊ + 1)).card := by
    apply card_le_card_of_injOn (fun q => q / M)
    · intro q hq
      apply mem_range.mpr
      apply Nat.lt_succ_of_le
      apply Nat.le_floor
      rw [le_div_iff₀ hM']
      exact le_trans (by exact_mod_cast Nat.div_mul_le_self q M) (hu q hq)
    · intro a ha b hb hab
      have h₁ := Nat.mod_add_div a M
      have h₂ := Nat.mod_add_div b M
      change a / M = b / M at hab
      rw [hC a ha,hab] at h₁
      rw [hC b hb] at h₂
      exact h₁.symm.trans h₂
  rw [card_range] at h
  calc (S.card:ℝ) ≤ (⌊Y/(M:ℝ)⌋₊:ℝ) + 1 := by exact_mod_cast h
       _ ≤ Y/M+1 := add_le_add_left (Nat.floor_le (div_nonneg hY hM'.le)) _

lemma count_term (F : SieveFrame W d lo hi r x Y U z R) (s : Bool) (hN : N = -2 ∨ N = 2)
    {i : Ind} (h : i ∈ I12 U) (hκ : κS z i ≠ 0) {e : ℕ} (he : e ∈ Deq z 2 d R) :
    (∑ q ∈ qBand W s lo hi, if hS i * e ∣ nq N d q then |ωS i (nq N d q)| else 0)
       ≤ Real.log x * (Y / ((hS i * e : ℕ) : ℝ) + 1) := by
  have hL := Real.log_nonneg (show 1 ≤ x by linarith [F.hx])
  have he1 : 1 ≤ e := Nat.pos_of_mem_divisors (mem_filter.mp he).1
  have hm := Nat.mul_pos (Nat.pos_of_ne_zero (hS_ne_zero U i h)) he1
  have hed : e ∣ Pia z 2 d := Nat.dvd_of_mem_divisors (mem_filter.mp he).1
  obtain ⟨hd,hn⟩ := F.coprime h hκ hed hN
  obtain ⟨c,_,_,hres⟩ := residue_of_dvd d (hS i * e) N hm hd hn
  let S := (qBand W s lo hi).filter fun q => hS i * e ∣ nq N d q
  have hcard : (S.card:ℝ) ≤ Y / ((hS i * e : ℕ) : ℝ) + 1 := by
    apply card_ap S F.pos.le _ hm c
    · intro q hq
      obtain ⟨hh,hdiv⟩ := mem_filter.mp hq
      obtain ⟨hp,h₁,h₂⟩ := qBand_mem hh
      apply (hres q).mp
      rw [← F.cast hN q h₁ h₂]
      exact Int.natCast_dvd_natCast.mpr hdiv
    · intro q hq
      have ht := (qBand_mem (mem_filter.mp hq).1).2.2
      exact le_trans (by exact_mod_cast ht) F.hy
  rw [← sum_filter]
  refine (sum_le_card_nsmul _ _ (Real.log x) ?_).trans ?_
  · intro q hq
    obtain ⟨_,h₁,h₂⟩ := qBand_mem (mem_filter.mp hq).1
    exact (abs_of_nonneg (F.weights hN h q h₁ h₂).1).le.trans (F.weights hN h q h₁ h₂).2
  · rw [nsmul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left hcard hL

def brunBound (x Y U z : ℝ) (R : ℕ) :=
  Real.log x ^ 2 * (Y * (20 * Real.log x ^ 4) * (Sz z ^ (R + 1) / ((R + 1).factorial : ℝ)) +
    (2 * U ^ 2) * z ^ (R + 1))

/-
The reciprocal-sum estimate follows the verified KcShiftProp71WeightedCount.Main.TypeI.PerA
proof of errBrun_bound by shuaijunchen2-bit, with the count now over the specified AP.
-/
lemma weighted_tail (x Y z U : ℝ) (hx : 3 ≤ x) (hY : 0 ≤ Y) (hz : 1 ≤ z)
    (hU1 : 1 ≤ U) (hUx : U ≤ x) (N : ℤ) (a R : ℕ) :
    Real.log x ^ 2 * (∑ i ∈ I12 U, ∑ e ∈ Deq z N a R, (Y / ((hS i * e : ℕ) : ℝ) + 1)) ≤
      brunBound x Y U z R := by
  have hsplit : ∑ i ∈ I12 U, ∑ e ∈ Deq z N a R, (Y / ((hS i * e : ℕ) : ℝ) + 1) =
      Y * (∑ i ∈ I12 U, (1 : ℝ) / (hS i : ℝ)) * (∑ e ∈ Deq z N a R, (1 : ℝ) / (e : ℝ)) +
        ((I12 U).card : ℝ) * ((Deq z N a R).card : ℝ) := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
    rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro e _
    push_cast; ring
  have hinv_I12 : ∑ i ∈ I12 U, (1 : ℝ) / (hS i : ℝ) ≤ 20 * Real.log x ^ 4 := by
    refine le_trans (Finset.sum_le_sum fun i hi => ?_) (sum_I12_inv_totient_le_20 U x hx hU1 hUx)
    exact inv_le_inv_totient (hS i) (Nat.pos_of_ne_zero (hS_ne_zero U i hi))
  have hDeq_inv := sum_Deq_inv_le z N a R
  have hDeq_nn : 0 ≤ ∑ e ∈ Deq z N a R, (1 : ℝ) / (e : ℝ) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hterm1 : Y * (∑ i ∈ I12 U, (1 : ℝ) / (hS i : ℝ)) * (∑ e ∈ Deq z N a R, (1 : ℝ) / (e : ℝ)) ≤
      Y * (20 * Real.log x ^ 4) * ((Sz z) ^ (R + 1) / ((R + 1).factorial : ℝ)) := by
    apply mul_le_mul (mul_le_mul_of_nonneg_left hinv_I12 hY) hDeq_inv hDeq_nn (by positivity)
  have hterm2 : ((I12 U).card : ℝ) * ((Deq z N a R).card : ℝ) ≤ (2 * U ^ 2) * z ^ (R + 1) :=
    mul_le_mul (card_I12_le U hU1) (card_Deq_le z hz N a R) (Nat.cast_nonneg _) (by positivity)
  rw [hsplit]
  exact mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) (sq_nonneg _)

lemma tail_est (F : SieveFrame W d lo hi r x Y U z R) (s : Bool) (hN : N = -2 ∨ N = 2) :
    errRow W d lo hi s N z U R ≤ brunBound x Y U z R := by
  refine le_trans ?_ (weighted_tail x Y z U F.hx F.pos.le (by linarith [F.hz]) F.hu F.hux 2 d R)
  rw [errRow,mul_sum]
  apply sum_le_sum
  intro i h
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro e he
  have hy := F.pos
  by_cases hh : κS z i = 0
  · rw [hh,abs_zero,zero_mul]
    positivity
  have hL := Real.log_nonneg (show 1 ≤ x by linarith [F.hx])
  have hc := count_term F s hN h hh he
  have hκ := abs_κS_le z U x F.hx F.hu F.hux h
  refine (mul_le_mul hκ hc (sum_nonneg fun q _ => by split <;> simp) hL).trans ?_
  exact le_of_eq (by ring)

end OppositeT75
