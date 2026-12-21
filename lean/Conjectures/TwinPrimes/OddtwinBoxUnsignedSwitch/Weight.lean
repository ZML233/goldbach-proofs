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
open Finset
open scoped Classical

private lemma subsets_bound {α : Type} [Fintype α] {k : ℕ} (hk : Fintype.card α = k)
    (g : Finset α → ℝ) (b : ℝ) (h : ∀ U, |g U| ≤ b) :
    |∑ U, g U| ≤ (2:ℝ)^k * b := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (b := ∑ _ : Finset α, b) (sum_le_sum fun U _ => h U) ?_
  rw [sum_const, card_univ, Fintype.card_finset, hk, nsmul_eq_mul]
  simp

set_option maxHeartbeats 1200000 in
theorem weight_bound (l e dY R : ℝ) (hl : 0 < l) (he : e < 1/2)
    (lam : ℝ → ℕ → ℕ → ℝ)
    (hb : ∀ κ n j, 0 ≤ lam κ n j ∧ lam κ n j ≤ 1) :
    (by
      classical
      exact
        let c := (425:ℝ)/1000
        let labels := fun m : Multiset ℕ => m.toFinset.biUnion fun d => (Finset.range (m.count d)).image fun i => (d,i)
        let wt := fun (n : ℕ) (m : Multiset ℕ) (x : ↥(labels m)) => (x.1.1:ℝ) / n
        let mass := fun (n : ℕ) (m : Multiset ℕ) (U : Finset ↥(labels m)) => ∑ x ∈ U, wt n m x
        let valid := fun (n : ℕ) (m : Multiset ℕ) (U : Finset ↥(labels m)) =>
          (∀ x ∈ U, dY < wt n m x) ∧ mass n m U ∈ Set.Ico l e
        let sq := fun (κ : ℝ) (n : ℕ) (m : Multiset ℕ) (U : Finset ↥(labels m)) =>
          (∑ V : Finset ↥(labels m),
            if Disjoint V U ∧ mass n m V ≤ R/2 then
              (-1:ℝ)^V.card * lam κ n (∑ x ∈ V, x.1.1) else 0)^2
        let T := fun (κ : ℝ) (n : ℕ) (m : Multiset ℕ) =>
          ∑ U : Finset ↥(labels m), if valid n m U then
            (mass n m U-c) * (-1:ℝ)^Uᶜ.card * sq κ n m U else 0
        ∀ (κ : ℝ) (n : ℕ) (m : Multiset ℕ), |T κ n m| ≤ (8:ℝ)^m.card) := by
  classical
  intro c labels wt mass valid sq T κ n m
  have hcard : Fintype.card ↥(labels m) = m.card := by
    rw [Fintype.card_coe]
    dsimp only [labels]
    rw [Finset.card_biUnion]
    · calc
        _ = ∑ d ∈ m.toFinset, m.count d := by
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
            Finset.card_range]
        _ = m.card := Multiset.toFinset_sum_count_eq m
    · intro d₁ _ d₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      rcases Finset.mem_image.mp hx₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hx₂ with ⟨_, _, hEq⟩
      exact hne (Prod.mk.inj hEq).1.symm
  have hlin {t : ℝ} (ht : t ∈ Set.Ico l e) : |t-c| ≤ 1 := by
    dsimp only [c]
    rw [abs_le]
    constructor <;> linarith [ht.1, ht.2]
  have hs (U : Finset ↥(labels m)) : |sq κ n m U| ≤ ((2:ℝ)^m.card)^2 := by
    dsimp only [sq]
    rw [abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    refine (subsets_bound hcard _ 1 ?_).trans_eq (mul_one _)
    intro V
    split
    · rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (hb κ n _).1]
      exact (hb κ n _).2
    · norm_num
  have hT : |T κ n m| ≤ (8:ℝ)^m.card := by
    dsimp only [T]
    calc
      _ ≤ (2:ℝ)^m.card * ((2:ℝ)^m.card)^2 := by
        refine subsets_bound hcard _ _ fun U => ?_
        split
        next hv =>
          rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
          exact (mul_le_of_le_one_left (abs_nonneg _) (hlin hv.2)).trans (hs U)
        next => rw [abs_zero]; positivity
      _ = _ := by rw [pow_two, ← mul_pow, ← mul_pow]; norm_num
  exact hT

end BoxUnsigned
