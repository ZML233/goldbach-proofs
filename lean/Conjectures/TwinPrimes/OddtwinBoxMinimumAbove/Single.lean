import Conjectures.TwinPrimes.OddtwinBoxMinimumAbove.Defs

namespace Above
open EightSecondProof Finset
open scoped Classical
noncomputable section

private lemma mass_ico {n : ℕ} (hn : 0 < (n : ℝ)) (t : ℕ) (m : Multiset ℕ)
    (S : Finset ↥(mLabels m)) :
    (∑ x ∈ S, mWt n m x) ∈ Set.Ico ((t : ℝ) / n) (((t + 1 : ℕ) : ℝ) / n) ↔
      (∑ x ∈ S, mWt n m x) ∈ ({(t : ℝ) / n} : Set ℝ) := by
  simp only [mWt, ← sum_div, ← Nat.cast_sum, Set.mem_Ico, Set.mem_singleton_iff,
    div_le_div_iff_of_pos_right hn, div_lt_div_iff_of_pos_right hn, div_left_inj₀ hn.ne',
    Nat.cast_le, Nat.cast_lt, Nat.cast_inj]
  omega

private lemma same_ite (P : Prop) (d e : Decidable P) (x y : ℝ) :
    @ite ℝ P d x y = @ite ℝ P e x y := by
  rw [Subsingleton.elim d e]

theorem single_eq {F : Type} [Field F] [Fintype F] {p : ℕ} [CharP F p] (hp : 3 ≤ p)
    {n t : ℕ} (hn : 100 ≤ n) (ht : t ∈ marks n)
    {Y : Polynomial F} (hYm : Y.Monic) (hYd : Y.natDegree = n) (hYsq : Squarefree Y) :
    letI : OddCarrier.Data p := DswLeastPrime.mkOddData3 F p hp
    Zc n {(t : ℝ) / n} (TubeSieve.shape Y) =
      ((t : ℝ) / n - 425/1000) * DswLeastPrime.Z_real ((t : ℝ) / n) ((t : ℝ) / n) n Y := by
  letI : OddCarrier.Data p := DswLeastPrime.mkOddData3 F p hp
  have hn1 : 1 ≤ n := by omega
  have hnR : (100 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn1
  let a := (t : ℝ) / n
  let b := ((t + 1 : ℕ) : ℝ) / n
  have htI : a ∈ Set.Ico (240/1000 : ℝ) (309/1000) := (mem_filter.mp ht).2
  have ha : 0 < a := lt_of_lt_of_le (by norm_num) htI.1
  have ha' : a < 1 / 2 := htI.2.trans (by norm_num)
  have hb : b < 1 / 2 := by
    have ht' := (div_lt_iff₀ hnpos).mp htI.2
    unfold b
    rw [div_lt_iff₀ hnpos, Nat.cast_add, Nat.cast_one]
    linarith only [ht', hnR]
  have hbpos : 0 < b := div_pos (by positivity) hnpos
  have ha_mul : a * (n : ℝ) = t := div_mul_cancel₀ _ hnpos.ne'
  have hu₀ : t = ⌈a * (n : ℝ)⌉₊ := by rw [ha_mul, Nat.ceil_natCast]
  have hu₁ : t = ⌈b * (n : ℝ)⌉₊ - 1 := by
    unfold b
    rw [div_mul_cancel₀ _ hnpos.ne', Nat.ceil_natCast, Nat.add_sub_cancel]
  have hs := sqfree_Z_eq_sum_slices hp ha hb hbpos hn1 hu₀ hu₁ hYm hYd hYsq
  have hz := Z_real_eq_sum_slices hp (u₀ := t) ha' hn1 ha_mul.symm.le Y
  calc
    _ = Zc n (Set.Ico a b) (TubeSieve.shape Y) := by
      unfold Zc
      refine sum_congr rfl fun S _ => ?_
      dsimp only
      rw [mass_ico hnpos t _ S]
    _ = _ := by
      rw [hz]
      simp only [Icc_self, sum_singleton] at hs ⊢
      refine Eq.trans ?_ hs
      unfold Zc
      refine sum_congr rfl fun S _ => ?_
      dsimp only
      exact same_ite _ _ _ _ _

private lemma mem_gap {n k : ℕ} (hn : 0 < (n : ℝ)) (m : Multiset ℕ) :
    ((k : ℝ) / n ∈ Set.Ico (240/1000 : ℝ) (309/1000) ∧
      ¬ ((least m : ℝ) - (k : ℝ) / n * n)^2 < (n : ℝ) ∧
      0 < (least m : ℝ) - (k : ℝ) / n * n) ↔
    k ∈ (marks n).filter (fun t => t < least m ∧ n ≤ (least m - t)^2) := by
  rw [div_mul_cancel₀ _ hn.ne', not_lt, sub_pos, Nat.cast_lt,
    mem_filter, marks, mem_filter, mem_range]
  constructor
  · rintro ⟨hI, hgap, hk⟩
    have hkn : (k : ℝ) ≤ n := by linarith only [(div_lt_iff₀ hn).mp hI.2, hn]
    rw [← Nat.cast_sub hk.le] at hgap
    exact ⟨⟨Nat.lt_succ_of_le (Nat.cast_le.mp hkn), hI⟩, hk, by exact_mod_cast hgap⟩
  · rintro ⟨⟨_, hI⟩, hk, hgap⟩
    refine ⟨hI, ?_, hk⟩
    rw [← Nat.cast_sub hk.le]
    exact_mod_cast hgap

theorem split_marks {n : ℕ} (hn : 100 ≤ n) (m r : Multiset ℕ) :
    Zc n {u | u ∈ Set.Ico (240/1000) (309/1000) ∧
      ¬ ((least m : ℝ) - u*n)^2 < (n : ℝ) ∧ 0 < (least m : ℝ) - u*n} r =
    ∑ t ∈ marks n, if t < least m ∧ n ≤ (least m - t)^2 then Zc n {(t : ℝ) / n} r else 0 := by
  have hnpos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [← sum_filter]
  unfold Zc
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  simp only [mWt, ← sum_div, ← Nat.cast_sum, Set.mem_ofPred_eq, Set.mem_singleton_iff,
    div_left_inj₀ hnpos.ne', Nat.cast_inj, sum_ite_eq, mem_gap hnpos m]

end
end Above
