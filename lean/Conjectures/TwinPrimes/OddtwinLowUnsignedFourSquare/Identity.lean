import Conjectures.TwinPrimes.OddtwinLowUnsignedFourSquare.Limit
import Conjectures.TwinPrimes.OddtwinLowSquareRemainder.Labels
import Conjectures.TwinPrimes.OddtwinMinimalPrimeCell.Bridge
open scoped BigOperators Classical Polynomial
open Polynomial Finset Filter UniqueFactorizationMonoid
open DswCubicOT DswCubicOT.AsymmetricRough DswCubicOT.Mark DswCubicOT.Certs.Char3
open DswCubicOT.Char3ClosureAssembly DswCubicOT.RoughDiscrepancy
open DswCubicOT.Char3ConcreteUnsigned DswCubicOT.Char3UnsignedClosure
open Conjectures.Goldbach.DswCubic.Prop26Bridge
namespace DswCubicOT.WeightedBox
open RemainderLift
noncomputable section
def cap (c κ : ℝ) (n : ℕ) (m : Multiset ℕ) : ℝ :=
  if m.card ≤ ⌊1/κ⌋₊ ∧ m.sum ≤ n then tr (W c n) m else 0

lemma capFine (c : ℝ) (hc : 0 < c) (κ : ℝ) (n : ℕ) (m : Multiset ℕ) :
    |cap c κ n m| ≤ (1+c)*8^m.card := by
  unfold cap
  split
  next h => exact tr_bound c hc n m h.2
  next => rw [abs_zero]; positivity

lemma capBd (c : ℝ) (hc : 0 < c) (κ : ℝ) (n : ℕ) (m : Multiset ℕ) :
    |cap c κ n m| ≤ (1+c)*8^⌊1/κ⌋₊ := by
  unfold cap
  split
  next h => exact (tr_bound c hc n m h.2).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) h.1) (by positivity))
  next => rw [abs_zero]; positivity

lemma cap_eq (c : ℝ) {κ : ℝ} {n : ℕ} (hk : 0 < κ) (hk1 : κ < 1) (hn : 0 < n)
    (m : Multiset ℕ) (hs : m.sum = n) (hr : ∀ d ∈ m, roughCutoff κ n < d) :
    W c n m = multiMark n (184/1000) (cap c κ n) m := by
  have hcard : m.card ≤ ⌊1/κ⌋₊ := by
    have hsum : m.card * (roughCutoff κ n + 1) ≤ m.sum := by
      clear hs
      induction m using Multiset.induction_on with
      | empty => simp
      | cons x m ih =>
        rw [Multiset.card_cons, Nat.succ_mul, Multiset.sum_cons, add_comm x]
        exact Nat.add_le_add (ih (fun d h => hr d (Multiset.mem_cons_of_mem h))) (hr x (Multiset.mem_cons_self _ _))
    rw [hs] at hsum
    have hR : (m.card:ℝ)*((roughCutoff κ n:ℝ)+1) ≤ n := by exact_mod_cast hsum
    have hlt : κ*(n:ℝ) < (roughCutoff κ n:ℝ)+1 := by
      rw [roughCutoff_eq_floor hk1 hn]
      exact Nat.lt_floor_add_one _
    rw [Nat.le_floor_iff (by positivity), le_div_iff₀ hk]
    have hm := (mul_le_mul_of_nonneg_left hlt.le (Nat.cast_nonneg m.card)).trans hR
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    nlinarith
  let d := fun x : ↥(partLabels m) => x.1.1
  let U := (Finset.univ : Finset ↥(partLabels m))
  have hs' : U.val.map d = m := OddtwinHalfOddPeelingProof.mLabels_map_fst m
  have heq := tr_as d U (tr (W c n))
  rw [hs',RemainderLift.inv] at heq
  unfold multiMark
  rw [heq]
  have huniv : U.powerset = Finset.univ := by
    ext S
    exact iff_of_true (Finset.mem_powerset.mpr (Finset.subset_univ S)) (Finset.mem_univ S)
  rw [huniv]
  refine Finset.sum_congr rfl fun S _ => ?_
  let t := S.val.map d
  have ht : t ≤ m := by
    have hle : t ≤ U.val.map d := Multiset.map_le_map (Finset.val_le_iff.mpr (Finset.subset_univ S))
    exact hle.trans_eq hs'
  have htn : t.sum ≤ n := by
    obtain ⟨z,hz⟩ := Multiset.le_iff_exists_add.mp ht
    rw [hz,Multiset.sum_add] at hs
    omega
  have hm : (t.sum:ℝ)/n = mass (partWeight n m) S := by
    change ((∑ x ∈ S, d x : ℕ):ℝ)/n = _
    rw [Nat.cast_sum, Finset.sum_div]
    rfl
  change (-1:ℝ)^S.card * tr (W c n) t = if mass (partWeight n m) S ≤ 184/1000 then
    (-1:ℝ)^S.card * cap c κ n t else 0
  split
  next h =>
    rw [cap, ite_eq_left ⟨(Multiset.card_le_card ht).trans hcard, htn⟩]
  next h =>
    rw [W_high c n t (by rw [hm]; exact lt_of_not_ge h), mul_zero]

end
end DswCubicOT.WeightedBox
