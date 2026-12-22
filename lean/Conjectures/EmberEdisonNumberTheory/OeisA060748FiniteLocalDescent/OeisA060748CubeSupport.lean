import Mathlib.NumberTheory.NumberField.Cyclotomic.Three
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Ember Edison number theory library.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/a060748_unconditional.md
-/

namespace OEIS.A060748

open UniqueFactorizationMonoid
open scoped NumberField

theorem cube_class_representative_of_supported_counts {A : Type*}
    [CommMonoidWithZero A] [NormalizationMonoid A] [UniqueFactorizationMonoid A]
    [DecidableEq A] {a : A} (ha : a ≠ 0) (S : Finset A)
    (h : ∀ p ∉ S, 3 ∣ (normalizedFactors a).count p) :
    ∃ u : Aˣ, ∃ e : A → Fin 3, ∃ t : A,
      a = (u : A) * (∏ p ∈ S, p ^ (e p).val) * t ^ 3 := by
  let M := normalizedFactors a
  let T := M.toFinset
  let e (p : A) := Fin.ofNat 3 (M.count p)
  let t := ∏ p ∈ T, p ^ (M.count p / 3)
  obtain ⟨u, hu⟩ := prod_normalizedFactors ha
  refine ⟨u, e, t, ?_⟩
  have hprod : M.prod = (∏ p ∈ T, p ^ (e p).val) * t ^ 3 := by
    dsimp only [t]
    rw [Finset.prod_multiset_count, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p _
    rw [← pow_mul, ← pow_add]
    congr 1
    change M.count p = M.count p % 3 + (M.count p / 3) * 3
    omega
  have hTS :
      ∏ p ∈ T, p ^ (e p).val = ∏ p ∈ S, p ^ (e p).val := by
    have hT : (∏ p ∈ T, p ^ (e p).val) = ∏ p ∈ T ∪ S, p ^ (e p).val := by
      apply Finset.prod_subset Finset.subset_union_left
      intro p _ hp
      have hzero : M.count p = 0 :=
        Multiset.count_eq_zero_of_notMem (fun hmem => hp (Multiset.mem_toFinset.mpr hmem))
      simp [e, hzero]
    have hS : (∏ p ∈ S, p ^ (e p).val) = ∏ p ∈ T ∪ S, p ^ (e p).val := by
      apply Finset.prod_subset Finset.subset_union_right
      intro p _ hp
      have hzero : M.count p % 3 = 0 := Nat.mod_eq_zero_of_dvd (h p hp)
      change p ^ (M.count p % 3) = 1
      rw [hzero, pow_zero]
    exact hT.trans hS.symm
  calc
    a = M.prod * (u : A) := hu.symm
    _ = _ := by rw [hprod, hTS]; ac_rfl

theorem eisenstein_global_unit_cube_class {K : Type*} [Field K] [NumberField K]
    [IsCyclotomicExtension {3} ℚ K] {ω : K} (hω : IsPrimitiveRoot ω 3) (u : (𝓞 K)ˣ) :
    ∃ i : Fin 3, ∃ z : 𝓞 K, (u : 𝓞 K) = hω.toInteger ^ i.val * z ^ 3 := by
  have hu := IsCyclotomicExtension.Rat.Three.Units.mem hω u
  fin_cases hu
  · exact ⟨0, 1, by simp⟩
  · exact ⟨0, -1, by norm_num [pow_succ]⟩
  · exact ⟨1, 1, by simp [IsCyclotomicExtension.Rat.Three.coe_eta]⟩
  · exact ⟨1, -1, by simp [pow_succ, IsCyclotomicExtension.Rat.Three.coe_eta]⟩
  · exact ⟨2, 1, by simp [IsCyclotomicExtension.Rat.Three.coe_eta]⟩
  · exact ⟨2, -1, by simp [pow_succ, IsCyclotomicExtension.Rat.Three.coe_eta]⟩

end OEIS.A060748
