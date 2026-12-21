import Conjectures.Goldbach.DswCubic.Char3UnsignedClosure05
import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Moebius
import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Bound
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Peel
import Mathlib.Tactic.Rify
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Push
import Mathlib.Tactic.SplitIfs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exp

namespace BoxUnsigned

open scoped BigOperators Classical
open Finset DswCubicOT.RoughDiscrepancy

noncomputable section

namespace Moment

private def pWeight (m : Multiset ℕ) : ℝ :=
  ∏ j ∈ m.toFinset, ((j : ℝ) ^ (m.count j) * ((m.count j).factorial : ℝ))⁻¹

private lemma pWeight_nonneg (m : Multiset ℕ) : 0 ≤ pWeight m := by
  unfold pWeight; positivity

private lemma pWeight_cons (m : Multiset ℕ) (j : ℕ) (hj : 0 < j) :
    pWeight (j ::ₘ m) * j * ((j ::ₘ m).count j : ℝ) = pWeight m := by
  let w (a : Multiset ℕ) (i : ℕ) := ((i : ℝ) ^ (a.count i) * ((a.count i).factorial : ℝ))⁻¹
  let S := insert j m.toFinset
  have he : pWeight m = ∏ i ∈ S, w m i := by
    apply prod_subset (subset_insert _ _)
    intro i _ hi
    have hn : i ∉ m := fun h => hi (Multiset.mem_toFinset.mpr h)
    simp [Multiset.count_eq_zero.mpr hn]
  have h : j ∈ S := mem_insert_self _ _
  rw [he]
  change (∏ i ∈ (j ::ₘ m).toFinset, w (j ::ₘ m) i) * _ * _ = _
  rw [Multiset.toFinset_cons, prod_eq_prod_sdiff_singleton_mul h, prod_eq_prod_sdiff_singleton_mul h]
  have hh : (∏ i ∈ S \ {j}, w (j ::ₘ m) i) = ∏ i ∈ S \ {j}, w m i := by
    refine prod_congr rfl fun i hi => ?_
    have hij : i ≠ j := by simpa using (mem_sdiff.mp hi).2
    simp [w, hij]
  rw [hh]
  simp only [w, Multiset.count_cons_self, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one, pow_succ]
  field_simp

private lemma remove_one (n : ℕ) (F : ℕ → Multiset ℕ → ℝ) :
    (∑ p : Nat.Partition n, pWeight p.parts *
      ∑ j ∈ p.parts.toFinset, (p.parts.count j : ℝ) * (j : ℝ) * F j (p.parts.erase j)) =
    ∑ j ∈ Icc 1 n, ∑ q : Nat.Partition (n - j), pWeight q.parts * F j q.parts := by
  have incl (p : Nat.Partition n) : p.parts.toFinset ⊆ Icc 1 n := by
    intro j hj
    have h := Multiset.mem_toFinset.mp hj
    exact mem_Icc.mpr ⟨p.parts_pos h, p.parts_sum ▸ Multiset.le_sum_of_mem h⟩
  simp_rw [mul_sum]
  have hswap (p : Nat.Partition n) (f : ℕ → ℝ) :
      ∑ j ∈ p.parts.toFinset, f j = ∑ j ∈ Icc 1 n, if j ∈ p.parts then f j else 0 := by
    rw [← sum_filter]
    have he : (Icc 1 n).filter (fun j => j ∈ p.parts) = p.parts.toFinset := by
      ext j
      simp only [mem_filter, Multiset.mem_toFinset]
      exact ⟨And.right, fun h => ⟨incl p (Multiset.mem_toFinset.mpr h), h⟩⟩
    rw [he]
  simp_rw [hswap]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  obtain ⟨hj', hjn⟩ := mem_Icc.mp hj
  rw [← sum_filter]
  let mkPart (q : Nat.Partition (n - j)) : Nat.Partition n :=
    ⟨j ::ₘ q.parts, by
        intro i hi
        rcases Multiset.mem_cons.mp hi with rfl | h
        · exact hj'
        · exact q.parts_pos h,
      by rw [Multiset.sum_cons, q.parts_sum]; omega⟩
  symm
  apply sum_bij (fun q _ => mkPart q)
  · intro q _; exact mem_filter.mpr ⟨mem_univ _, Multiset.mem_cons_self _ _⟩
  · intro p _ q _ h
    apply Nat.Partition.ext
    have he := congrArg (fun x : Nat.Partition n => x.parts.erase j) h
    simpa [mkPart] using he
  · intro p hp
    have hm := (mem_filter.mp hp).2
    have hs : (p.parts.erase j).sum = n - j := by
      have hh := congrArg Multiset.sum (Multiset.cons_erase hm)
      rw [Multiset.sum_cons, p.parts_sum] at hh
      omega
    let q : Nat.Partition (n - j) :=
      ⟨p.parts.erase j, fun h => p.parts_pos (Multiset.mem_of_mem_erase h), hs⟩
    exact ⟨q, mem_univ _, Nat.Partition.ext (Multiset.cons_erase hm)⟩
  · intro q _
    dsimp [mkPart]
    rw [Multiset.erase_cons_head]
    linear_combination -F j q.parts * pWeight_cons q.parts j hj'

private def pSum (n : ℕ) (f : Multiset ℕ → ℝ) : ℝ :=
  ∑ p : Nat.Partition n, pWeight p.parts * f p.parts

private lemma pSum_zero (f : Multiset ℕ → ℝ) : pSum 0 f = f 0 := by
  let q : Nat.Partition 0 := ⟨0, by simp, by simp⟩
  have hu : (univ : Finset (Nat.Partition 0)) = {q} := by
    ext p
    simp only [mem_univ, mem_singleton, true_iff]
    apply Nat.Partition.ext
    change p.parts = 0
    by_contra hn
    obtain ⟨i, hi, _⟩ := p.parts.exists_min_image id hn
    exact (p.parts_pos hi).ne (Multiset.sum_eq_zero_iff.mp p.parts_sum i hi).symm
  unfold pSum
  rw [hu, sum_singleton]
  simp [q, pWeight]

private lemma pSum_rec (n : ℕ) (f : Multiset ℕ → ℝ) :
    (n : ℝ) * pSum n f = ∑ j ∈ Icc 1 n, pSum (n - j) (fun s => f (j ::ₘ s)) := by
  unfold pSum
  rw [← remove_one n (fun j m => f (j ::ₘ m)), mul_sum]
  apply sum_congr rfl
  intro p _
  have hw : ∑ j ∈ p.parts.toFinset, (p.parts.count j : ℝ) * j = n := by
    have he := sum_multiset_map_count p.parts id
    simp only [Multiset.map_id', id_eq, p.parts_sum, smul_eq_mul] at he
    exact_mod_cast he.symm
  conv_lhs => rw [← hw, sum_mul]
  rw [mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [Multiset.cons_erase (Multiset.mem_toFinset.mp hj)]
  ring

private def growth (y : ℕ) (m : Multiset ℕ) : ℝ :=
  if ∀ j ∈ m, y < j then (8 : ℝ)^m.card else 0

private def pEight (y n : ℕ) : ℝ := pSum n (growth y)

private lemma pEight_nonneg (y n : ℕ) : 0 ≤ pEight y n := by
  unfold pEight pSum
  refine sum_nonneg fun p _ => mul_nonneg (pWeight_nonneg _) ?_
  unfold growth
  split <;> positivity

private lemma pEight_zero (y : ℕ) : pEight y 0 = 1 := by
  rw [pEight, pSum_zero]
  simp [growth]

private lemma growth_cons (y j : ℕ) (m : Multiset ℕ) :
    growth y (j ::ₘ m) = if y < j then 8 * growth y m else 0 := by
  by_cases hj : y < j
  · by_cases hm : ∀ i ∈ m, y < i <;>
      simp [growth, hj, hm, pow_succ']
  · simp [growth, hj]

-- 删除一个大于 y 的部分后，剩余次数依次为 0 到 n-y-1。
private lemma pEight_rec (y n : ℕ) :
    (n : ℝ) * pEight y n = 8 * ∑ k ∈ range (n - y), pEight y k := by
  have hterm (j : ℕ) :
      pSum (n - j) (fun m => growth y (j ::ₘ m)) =
        if y < j then 8 * pEight y (n - j) else 0 := by
    by_cases hj : y < j
    · rw [ite_eq_left hj]
      unfold pEight pSum
      rw [mul_sum]
      refine sum_congr rfl fun p _ => ?_
      dsimp only
      rw [growth_cons, ite_eq_left hj, mul_left_comm]
    · rw [ite_eq_right hj]
      unfold pSum
      refine sum_eq_zero fun p _ => ?_
      dsimp only
      rw [growth_cons, ite_eq_right hj, mul_zero]
  rw [pEight, pSum_rec]
  simp_rw [hterm]
  rw [← sum_filter, mul_sum]
  refine sum_bij' (fun j _ => n - j) (fun k _ => n - k) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j hj
    simp only [mem_filter, mem_Icc, mem_range] at hj ⊢
    omega
  · intro k hk
    simp only [mem_filter, mem_Icc, mem_range] at hk ⊢
    omega
  · intro j hj
    exact Nat.sub_sub_self (mem_Icc.mp (mem_filter.mp hj).1).2
  · intro k hk
    exact Nat.sub_sub_self ((mem_range.mp hk).le.trans (Nat.sub_le _ _))

private def partialMass (y n : ℕ) : ℝ := ∑ k ∈ range n, pEight y k

private lemma partialMass_base (y : ℕ) : partialMass y (y + 1) = 1 := by
  unfold partialMass
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos _))]
  · exact pEight_zero _
  · intro k hk hk0
    have hky : k ≤ y := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hrec := pEight_rec y k
    rw [Nat.sub_eq_zero_of_le hky, range_zero, sum_empty, mul_zero] at hrec
    exact (mul_eq_zero.mp hrec).resolve_left (Nat.cast_ne_zero.mpr hk0)

private lemma pEight_le (y n : ℕ) :
    (n : ℝ) * pEight y n ≤ 8 * partialMass y n := by
  rw [pEight_rec, partialMass]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le n y))
    (fun k _ _ => pEight_nonneg y k)

private lemma partialMass_bound (y n : ℕ) (hn : y + 1 ≤ n) :
    partialMass y n ≤ ((n : ℝ) / ((y : ℝ) + 1)) ^ 8 := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [partialMass_base, Nat.cast_add, Nat.cast_one, div_self (by positivity), one_pow]
  | succ n hn ih =>
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hstep : pEight y n ≤ (8 : ℝ) / n * partialMass y n := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hn0, mul_comm]
      exact pEight_le y n
    have hbern : 1 + (8 : ℝ) / n ≤ (1 + 1 / (n : ℝ)) ^ 8 := by
      have hh : (-2 : ℝ) ≤ 1 / (n : ℝ) := le_trans (b := (0 : ℝ)) (by norm_num) (by positivity)
      simpa only [Nat.cast_ofNat, mul_one_div] using one_add_mul_le_pow hh 8
    have hnn : 0 ≤ partialMass y n := sum_nonneg fun k _ => pEight_nonneg y k
    calc
      partialMass y (n + 1) = partialMass y n + pEight y n := sum_range_succ _ _
      _ ≤ partialMass y n + (8 : ℝ) / n * partialMass y n := add_le_add le_rfl hstep
      _ = (1 + (8 : ℝ) / n) * partialMass y n := by rw [add_mul, one_mul]
      _ ≤ (1 + 1 / (n : ℝ)) ^ 8 * ((n : ℝ) / ((y : ℝ) + 1)) ^ 8 :=
        mul_le_mul hbern ih hnn (by positivity)
      _ = _ := by
        rw [← mul_pow, Nat.cast_add, Nat.cast_one]
        congr 1
        field_simp

private lemma compare_model (κ : ℝ) (n : ℕ) {hfun : Multiset ℕ → ℝ}
    (hmod : ∀ m, 0 ≤ hfun m ∧ hfun m ≤ (8 : ℝ) ^ m.card) :
    modelMeasure κ n hfun ≤ (n : ℝ) * pEight (roughCutoff κ n) n := by
  unfold modelMeasure roughPartitions Nat.Partition.restricted pEight pSum
  rw [sum_filter, mul_sum]
  refine sum_le_sum fun p _ => ?_
  unfold growth
  by_cases hm : ∀ j ∈ p.parts, roughCutoff κ n < j
  · rw [ite_eq_left hm, ite_eq_left hm, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (hmod p.parts).2
      (mul_nonneg (Nat.cast_nonneg n) (pWeight_nonneg p.parts))
  · rw [ite_eq_right hm, ite_eq_right hm, mul_zero, mul_zero]

end Moment

open Moment in
theorem model_moment {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) {n : ℕ} (hn : 0 < n)
    {hfun : Multiset ℕ → ℝ} (hmod : ∀ m, 0 ≤ hfun m ∧ hfun m ≤ (8 : ℝ)^m.card) :
    modelMeasure κ n hfun ≤ 8 * (2 / κ)^8 := by
  let y := roughCutoff κ n
  have hy : y + 1 ≤ n := roughCutoff_lt hn
  have hyr : κ * (n : ℝ) < (y : ℝ) + 1 := by
    unfold y
    rw [roughCutoff_eq_floor hκ1 hn]
    exact Nat.lt_floor_add_one _
  have hratio : (n : ℝ) / ((y : ℝ) + 1) ≤ 2 / κ := by
    rw [div_le_div_iff₀ (by positivity) hκ, mul_comm (n : ℝ)]
    exact hyr.le.trans (le_mul_of_one_le_left (by positivity) (by norm_num))
  refine (compare_model κ n hmod).trans ((pEight_le y n).trans ?_)
  exact mul_le_mul_of_nonneg_left ((partialMass_bound y n hy).trans
    (pow_le_pow_left₀ (by positivity) hratio 8)) (by norm_num)

end
end BoxUnsigned
