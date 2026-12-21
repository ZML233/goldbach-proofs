import Conjectures.TwinPrimes.OddtwinTernaryPeelBelowMark.Defs

namespace Below
open EightSecondProof Finset
open scoped Classical
noncomputable section

private def signedSlice (m : Multiset ℕ) (t : ℕ) : ℝ :=
  ∑ S : Finset ↥(mLabels m),
    if (∑ i ∈ S, i.1.1) = t then (-1 : ℝ)^Sᶜ.card else 0

private lemma label_le {n : ℕ} (hn : 0 < (n : ℝ)) (a : Multiset ℕ) (k : ℕ) :
    (∃ i : ↥(mLabels a), mWt n a i ≤ (k : ℝ) / n) ↔ ∃ v ∈ a, v ≤ k := by
  simp only [mWt, div_le_div_iff_of_pos_right hn, Nat.cast_le]
  constructor
  · rintro ⟨i, hi⟩
    have hcount := (mem_mLabels a i.1).mp i.2
    exact ⟨i.1.1, Multiset.count_pos.mp ((Nat.zero_le _).trans_lt hcount), hi⟩
  · rintro ⟨v, hv, hk⟩
    exact ⟨⟨(v, 0), (mem_mLabels a (v, 0)).mpr (Multiset.count_pos.mpr hv)⟩, hk⟩

private lemma side_by_degree {n : ℕ} (hn : 1 ≤ n) (a m : Multiset ℕ) :
    side n a m = ∑ t ∈ Icc 1 ⌊(17/50 : ℝ) * n⌋₊,
      ((t : ℝ) / n) * (if ∃ v ∈ a, v ≤ t then signedSlice m t else 0) := by
  have hnpos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  simp only [side, signedSlice, ite_sum_zero, mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  let k := ∑ i ∈ S, i.1.1
  have hmass : (∑ i ∈ S, mWt n m i) = (k : ℝ) / n := by
    simp only [mWt, ← sum_div, k, Nat.cast_sum]
  have hI : (k : ℝ) / n ∈ Set.Ioc (0 : ℝ) (17/50) ↔ k ∈ Icc 1 ⌊(17/50 : ℝ) * n⌋₊ := by
    rw [Set.mem_Ioc, mem_Icc, lt_div_iff₀ hnpos, div_le_iff₀ hnpos, zero_mul,
      Nat.cast_pos, Nat.le_floor_iff (by positivity)]
    rfl
  have select (t : ℕ) (z : ℝ) :
      ((t : ℝ) / n) * (if ∃ v ∈ a, v ≤ t then (if k = t then z else 0) else 0) =
      if k = t then (if ∃ v ∈ a, v ≤ t then ((t : ℝ) / n) * z else 0) else 0 := by
    by_cases hk : k = t <;> simp [hk, mul_ite]
  unfold k at hmass hI select
  simp only [hmass, hI, decide_eq_true_eq, label_le hnpos, select, sum_ite_eq]

private lemma slice_eq {F : Type} [Field F] [Fintype F] [CharP F 3]
    {n t : ℕ} (hn : 1 ≤ n) (ht : t ∈ Icc 1 ⌊(17/50 : ℝ) * n⌋₊)
    {Y : Polynomial F} (hYm : Y.Monic) (hYd : Y.natDegree = n) (hYsq : Squarefree Y) :
    letI : OddCarrier.Data 3 := DswLeastPrime.mkOddData3 F 3 (by decide)
    signedSlice (TubeSieve.shape Y) t = DswLeastPrime.Z_real ((t : ℝ) / n) ((t : ℝ) / n) n Y := by
  letI : OddCarrier.Data 3 := DswLeastPrime.mkOddData3 F 3 (by decide)
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have htpos : 0 < (t : ℝ) := Nat.cast_pos.mpr (mem_Icc.mp ht).1
  have htu : (t : ℝ) ≤ 17/50 * (n : ℝ) :=
    (Nat.le_floor_iff (by positivity)).mp (mem_Icc.mp ht).2
  let l := (t : ℝ) / n
  let r := ((t : ℝ) + 1/10) / n
  have hl : 0 < l := div_pos htpos hnpos
  have hr : r < 1 / 2 := (div_lt_iff₀ hnpos).mpr (by linarith only [htu, hnR])
  have hrpos : 0 < r := div_pos (by positivity) hnpos
  have hlu : l ≤ 17 / 50 := (div_le_iff₀ hnpos).mpr htu
  have hlo : t = ⌈l * (n : ℝ)⌉₊ := by
    unfold l
    rw [div_mul_cancel₀ _ hnpos.ne', Nat.ceil_natCast]
  have hhi : t = ⌈r * (n : ℝ)⌉₊ - 1 := by
    have hc : ⌈r * (n : ℝ)⌉₊ = t + 1 := by
      unfold r
      rw [div_mul_cancel₀ _ hnpos.ne', Nat.ceil_eq_iff (Nat.succ_ne_zero t),
        Nat.succ_sub_one, Nat.cast_succ]
      exact ⟨lt_add_of_pos_right _ (by norm_num), add_le_add le_rfl (by norm_num)⟩
    rw [hc, Nat.add_sub_cancel]
  have hs := sqfree_Z_eq_sum_slices (p := 3) (by decide) hl hr hrpos hn hlo hhi hYm hYd hYsq
  have hz := Z_real_eq_sum_slices (p := 3) (u₀ := t) (by decide) (by norm_num : (17/50 : ℝ) < 1/2)
    hn htu Y
  rw [show TubeSieve.shape Y = DswLeastPrime.degType Y from rfl, hz]
  simp only [Icc_self, sum_singleton] at hs ⊢
  apply mul_left_cancel₀ (show l - 425/1000 ≠ 0 by linarith only [hlu])
  refine Eq.trans ?_ hs
  unfold signedSlice
  rw [mul_sum]
  refine sum_congr rfl fun S _ => ?_
  let k := ∑ i ∈ S, i.1.1
  have hmass : (∑ i ∈ S, mWt n (DswLeastPrime.degType Y) i) = (k : ℝ) / n := by
    simp only [mWt, ← sum_div, k, Nat.cast_sum]
  have hI : (k : ℝ) / n ∈ Set.Ico l r ↔ k = t := by
    unfold l r
    rw [Set.mem_Ico, div_le_div_iff_of_pos_right hnpos, div_lt_div_iff_of_pos_right hnpos]
    constructor
    · rintro ⟨hle, hlt⟩
      have h₁ : t ≤ k := Nat.cast_le.mp hle
      have h₂ : (k : ℝ) < ((t + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_add, Nat.cast_one]
        linarith only [hlt]
      exact Nat.le_antisymm (Nat.le_of_lt_succ (Nat.cast_lt.mp h₂)) h₁
    · rintro rfl
      exact ⟨le_rfl, lt_add_of_pos_right _ (by norm_num)⟩
  rw [hmass]
  simp only [hI]
  by_cases hk : k = t
  · have hne : (t : ℝ) / n ≠ 1 / 2 := ne_of_lt (hlu.trans_lt (by norm_num))
    rw [ite_eq_left hk, ite_eq_left hk, hk, ite_eq_right hne, one_mul]
  · rw [ite_eq_right hk, ite_eq_right hk, mul_zero]

theorem side_slices {F : Type} [Field F] [Fintype F] [CharP F 3]
    {n : ℕ} (hn : 1 ≤ n) (a : Multiset ℕ)
    {Y : Polynomial F} (hYm : Y.Monic) (hYd : Y.natDegree = n) (hYsq : Squarefree Y) :
    letI : OddCarrier.Data 3 := DswLeastPrime.mkOddData3 F 3 (by decide)
    side n a (TubeSieve.shape Y) =
      ∑ t ∈ Icc 1 ⌊(17/50 : ℝ) * n⌋₊, ((t : ℝ) / n) *
        (if ∃ v ∈ a, v ≤ t then DswLeastPrime.Z_real ((t : ℝ) / n) ((t : ℝ) / n) n Y else 0) := by
  letI : OddCarrier.Data 3 := DswLeastPrime.mkOddData3 F 3 (by decide)
  rw [side_by_degree hn]
  refine sum_congr rfl fun t ht => ?_
  rw [slice_eq hn ht hYm hYd hYsq]

end
end Below
