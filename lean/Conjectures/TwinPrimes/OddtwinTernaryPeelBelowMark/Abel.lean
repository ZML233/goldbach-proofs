import Conjectures.TwinPrimes.OddtwinTernaryPeelBelowMark.Group
import Conjectures.TwinPrimes.OddtwinTernaryPeelBelowMark.Target

namespace Below

open OddCarrier Polynomial Finset
open OddGoldbach DswCartierPellet DswLeastPrime
open scoped Classical

variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]

-- 按除子的次数分组。两侧保留相同的中点权重，空区间也适用。
private lemma z_interval {n : ℕ} (hn : 0 < n) (v m : ℕ) (Y : Poly) :
    Z_real ((v : ℝ) / n) ((m : ℝ) / n) n Y =
      ∑ t ∈ Icc v m, Z_real ((t : ℝ) / n) ((t : ℝ) / n) n Y := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  unfold Z_real
  have hmaps : ∀ D ∈ (dswUpto n).filter
      (fun D => D ∣ Y ∧ (v : ℝ) / n * n ≤ (D.natDegree : ℝ) ∧
        (D.natDegree : ℝ) ≤ (m : ℝ) / n * n), D.natDegree ∈ Icc v m := by
    intro D hD
    simpa only [mem_Icc, div_mul_cancel₀ _ hnR.ne', Nat.cast_le] using (mem_filter.mp hD).2.2
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun t ht => ?_
  refine sum_congr ?_ fun _ _ => rfl
  ext D
  simp only [mem_filter, div_mul_cancel₀ _ hnR.ne', Nat.cast_le]
  constructor
  · rintro ⟨⟨hD, hdiv, _, _⟩, he⟩
    exact ⟨hD, hdiv, he.ge, he.le⟩
  · rintro ⟨hD, hdiv, hlo, hhi⟩
    obtain ⟨hv, hm⟩ := mem_Icc.mp ht
    exact ⟨⟨hD, hdiv, hv.trans hlo, hhi.trans hm⟩, le_antisymm hhi hlo⟩

private lemma target_interval {n : ℕ} (hn : 0 < n) (v m y : ℕ) (a : 𝓚)
    (h : Poly) (f : Multiset ℕ → ℝ) :
    (∑ t ∈ Icc v m,
      targetRealSum (dv n v) ((t : ℝ) / n) ((t : ℝ) / n) y n a h (fv f v)) =
      targetRealSum (dv n v) ((v : ℝ) / n) ((m : ℝ) / n) y n a h (fv f v) := by
  unfold targetRealSum
  rw [sum_comm]
  refine sum_congr rfl fun P _ => ?_
  by_cases hc : dswRough y (P * dswG a h P) ∧
      ∃ j ∈ degType P, (j : ℝ) < dv n v * n
  · simp only [ite_eq_left hc, ← mul_sum]
    rw [z_interval hn v m]
  · simp only [ite_eq_right hc, sum_const_zero]

theorem prefix_eq {n : ℕ} (hn : 0 < n) (d : ℝ) (y : ℕ) (a : 𝓚)
    (h : Poly) (f : Multiset ℕ → ℝ) (m : ℕ) :
    (∑ t ∈ Icc 1 m, sumSlice d y n a h f t) =
      ∑ v ∈ primeDegRange d y n,
        targetRealSum (dv n v) ((v : ℝ) / n) ((m : ℝ) / n) y n a h (fv f v) := by
  unfold sumSlice
  rw [sum_comm]
  refine sum_congr rfl fun v hv => ?_
  have hyv : y < v := (mem_Ioo.mp (mem_filter.mp hv).1).1
  have hset : (Icc 1 m).filter (fun t => v ≤ t) = Icc v m := by
    ext t
    simp only [mem_filter, mem_Icc]
    omega
  rw [← sum_filter, hset]
  exact target_interval hn v m y a h f

private lemma abel_sum_Icc (g : ℕ → ℝ) (n u₀ u₁ : ℕ) (hle : u₀ ≤ u₁) :
    (∑ u' ∈ Icc u₀ u₁, ((u' : ℝ) / (n : ℝ)) * g u') =
      ((u₁ : ℝ) / (n : ℝ)) * (∑ u' ∈ Icc u₀ u₁, g u') -
      (1 / (n : ℝ)) * ∑ m ∈ Ico u₀ u₁, (∑ u' ∈ Icc u₀ m, g u') := by
  induction u₁, hle using Nat.le_induction with
  | base =>
    rw [Icc_self, sum_singleton, sum_singleton, Ico_self, sum_empty, mul_zero, sub_zero]
  | succ m hm ih =>
    have hIcc : Icc u₀ (m + 1) = insert (m + 1) (Icc u₀ m) := by
      ext d; simp only [mem_Icc, mem_insert]; omega
    have hnot1 : m + 1 ∉ Icc u₀ m := by simp
    have hIco : Ico u₀ (m + 1) = insert m (Ico u₀ m) := by
      ext d; simp only [mem_Ico, mem_insert]; omega
    have hnot2 : m ∉ Ico u₀ m := by simp
    rw [hIcc, sum_insert hnot1, sum_insert hnot1, ih, hIco, sum_insert hnot2]
    push_cast
    ring

-- 末项系数与相邻权重差的总和至多为 2m/n。
private lemma weighted_prefix_bound {n m : ℕ} (hn : 0 < n) (hm : 2 * m ≤ n)
    (g : ℕ → ℝ) (B : ℝ) (hb : ∀ j ≤ m, |∑ t ∈ Icc 1 j, g t| ≤ B) :
    |∑ t ∈ Icc 1 m, ((t : ℝ) / n) * g t| ≤ B := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hb m le_rfl)
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · rw [Icc_eq_empty_of_lt (by decide : (0 : ℕ) < 1), sum_empty, abs_zero]
    exact hB
  have hs : |∑ j ∈ Ico 1 m, ∑ t ∈ Icc 1 j, g t| ≤ (m : ℝ) * B := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum fun j hj => hb j (mem_Ico.mp hj).2.le).trans ?_
    rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le m 1)) hB
  have hcoef : 2 * (m : ℝ) / n ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast hm) (Nat.cast_pos.mpr hn).le
  rw [abel_sum_Icc g n 1 m hpos]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ (m : ℝ) / n by positivity),
    abs_of_nonneg (show 0 ≤ (1 : ℝ) / n by positivity)]
  calc
    _ ≤ (m : ℝ) / n * B + 1 / (n : ℝ) * ((m : ℝ) * B) := by
      gcongr
      · exact hb m le_rfl
    _ = 2 * (m : ℝ) / n * B := by ring
    _ ≤ B := mul_le_of_le_one_left hB hcoef

theorem abel_bound (d U ε : ℝ)
    (hd0 : 0 < d) (hU0 : 0 < U) (hU : U < 1 / 2)
    (hd2U : d + 2 * U < 1) (hε : 0 < ε) :
    ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ < k →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    let y := ⌊κ * (n : ℝ)⌋₊
    ∀ (a : 𝓚), a ≠ 0 → ∀ h : Poly, h ≠ 0 →
      h - C (1-a) * X^n ∈ vectors n →
      ∀ f : Multiset ℕ → ℝ, (∀ t, |f t| ≤ 1) →
      ∀ m : ℕ, (m : ℝ) ≤ U * n →
        |∑ t ∈ Icc 1 m, ((t : ℝ) / n) * sumSlice d y n a h f t| ≤
          (ε * (κ ^ 12) ^ 8) * (𝓺 : ℝ)^n *
            (((y : ℝ) + 1)^2 / (n : ℝ)^2) * OddGoldbach.avoid y h := by
  obtain ⟨k, hk, hbound⟩ := target_bound (baseChar := baseChar) d U ε hd0 hU0 hU hd2U hε
  refine ⟨k, hk, fun κ hκ hκk => ?_⟩
  obtain ⟨N, hN⟩ := hbound κ hκ hκk
  refine ⟨max N 1, ?_⟩
  intro n hn y a ha h hh ht f hf m hm
  obtain ⟨hnN, hn1⟩ := max_le_iff.mp hn
  have hmn : 2 * m ≤ n := by
    have hreal := mul_le_mul_of_nonneg_right hU.le (Nat.cast_nonneg (α := ℝ) n)
    exact_mod_cast (show (2 : ℝ) * m ≤ n by linarith only [hm, hreal])
  refine weighted_prefix_bound hn1 hmn (sumSlice d y n a h f) _ ?_
  intro j hj
  rw [prefix_eq hn1]
  exact hN n hnN a ha h hh ht f hf j ((Nat.cast_le.mpr hj).trans hm)

end Below
