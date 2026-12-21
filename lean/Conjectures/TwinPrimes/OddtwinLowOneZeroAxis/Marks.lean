import Conjectures.TwinPrimes.OddtwinLowOneZeroAxis.AxisDefs
import Mathlib.Algebra.BigOperators.Field

namespace AxisProof

open Finset OddCarrier OddGoldbach OddGoldbach.Pattern OddGoldbach.Pattern.Degree
open scoped Classical

private lemma B_finset {α : Type} [DecidableEq α] (n : ℕ) (c : ℝ)
    (d : α → ℕ) (V : Finset α) :
    B n c (V.val.map d) =
      (-1 : ℝ)^V.card * ∑ S ∈ V.powerset,
        (-1 : ℝ)^S.card * φ c (∑ i ∈ S, (d i : ℝ) / n) := by
  rw [B, Multiset.card_map, ← TPLowSq.as_labels]
  simp only [Finset.card, Nat.cast_sum, ← Finset.sum_div]

private lemma split_mark (t c u : ℝ) (hc : 0 < c) :
    (if t ∈ Set.Ico 0 (6/25 : ℝ) then
      (if t = 1/2 then (1 : ℝ)/2 else 1) * (t-c) * u else 0) =
    (if t ∈ ({0} : Set ℝ) then
      (if t = 1/2 then (1 : ℝ)/2 else 1) * (t-c) * u else 0) +
      (c+1) * (u * φ c t) := by
  by_cases h0 : t = 0
  · subst t
    norm_num [φ]
  have hiff : t ∈ Set.Ico 0 (6/25 : ℝ) ↔ t ∈ Set.Ioo 0 (6/25 : ℝ) :=
    ⟨fun h => ⟨lt_of_le_of_ne h.1 (Ne.symm h0), h.2⟩, fun h => ⟨h.1.le, h.2⟩⟩
  by_cases ht : t ∈ Set.Ioo 0 (6/25 : ℝ)
  · have hh : t ≠ 1/2 := by linarith [ht.2]
    simp only [hiff, ht, ite_true, Set.mem_singleton_iff, h0, ite_false, hh, one_mul, zero_add, φ]
    field_simp
  simp [φ, hiff, ht, h0]

theorem L_eq (n : ℕ) (c : ℝ) (hc : 0 < c) (m : Multiset ℕ) :
    L n c m = EmptyPair.E n c m + (c+1) * B n c m := by
  have hB := B_finset n c (TPLowSq.len m) (univ : Finset ↥(TPLowSq.marks m))
  rw [TPLowSq.stored, Finset.powerset_univ] at hB
  rw [L, EmptyPair.E, hB, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun S _ => ?_
  have hsign := OddGoldbach.Pattern.sign_sdiff (subset_univ S)
  change (-1 : ℝ)^Sᶜ.card =
    (-1 : ℝ)^(univ : Finset ↥(TPLowSq.marks m)).card * (-1 : ℝ)^S.card at hsign
  rw [← mul_assoc _ _ (φ c _), ← hsign]
  exact split_mark _ c _ hc

theorem B_typ {baseChar : ℕ} [ctx : OddCarrier.Data baseChar] (n : ℕ) (c : ℝ)
    (F : Poly) (hsq : Squarefree F) (hne : F ≠ 0) :
    B n c (EmptyPair.typ F) = signed (scalar (normDeg n) (φ c)) (factors F) := by
  have hdup := (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hne).mp hsq
  have hval : (factors F).val.map Polynomial.natDegree = EmptyPair.typ F := by
    rw [factors, Multiset.toFinset_val, hdup.dedup]
    rfl
  rw [← hval, B_finset]
  rfl

end AxisProof
