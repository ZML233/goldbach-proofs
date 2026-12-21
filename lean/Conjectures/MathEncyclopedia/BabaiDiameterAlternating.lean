import Mathlib
import Conjectures.MathEncyclopedia.BabaiDiameterAlternating.Conclusion

/-
The proof of the uniform polynomial bound in this bundle is adapted from
Matija Bucić's formalization, PALOMAR-2026-12-21-000038 v1, licensed under
Apache 2.0, the same license distributed in this repository's LICENSE file.
https://github.com/mbucic4/polynomial-diameter-palomar/tree/9834e442632fb44b1041533d8567e115e70bf31a
The mathematical result is due to Matija Bucić, Fankang He and Filip Kučerák.
https://hexagonmath.org/2612.04299v2 (CC BY 4.0)

Changes include a port to Mathlib 4.36, source reorganization, and proof
adjustments throughout the imported development. The argument below
identifies the two graph definitions, treats the three trivial degrees,
rounds the uniform exponent up, and passes to the supremum over generators.
-/

namespace AlternatingBound

lemma tiny {n : ℕ} (hn : n < 3) : Subsingleton (alternatingGroup (Fin n)) := by
  interval_cases n
  · infer_instance
  · infer_instance
  · apply Fintype.card_le_one_iff_subsingleton.mp
    rw [card_alternatingGroup,Fintype.card_fin]
    decide

lemma cayley {G : Type} [Group G] (S : Set G) :
    SimpleGraph.fromRel (fun g h : G => g⁻¹*h ∈ S) = SimpleGraph.mulCayley S := by
  ext g h
  rw [SimpleGraph.fromRel_adj,SimpleGraph.mulCayley_adj]

lemma allDegrees (C : ℝ) (h : ∀ n : ℕ, 3 ≤ n →
      ∀ S : Set (alternatingGroup (Fin n)), Subgroup.closure S = ⊤ →
        (SimpleGraph.mulCayley S).Connected ∧
        ((SimpleGraph.mulCayley S).diam : ℝ) ≤ (n:ℝ)^C)
    (n : ℕ) (S : Set (alternatingGroup (Fin n))) (hs : Subgroup.closure S = ⊤) :
    (SimpleGraph.fromRel (fun g k : alternatingGroup (Fin n) => g⁻¹*k ∈ S)).diam ≤ n ^ ⌈C⌉₊ := by
  rw [cayley]
  rcases lt_or_ge n 3 with hn|hn
  · rw [SimpleGraph.diam_eq_zero.mpr (.inr (tiny hn))]
    exact Nat.zero_le _
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have h₁ := (h n hn S hs).2.trans (Real.rpow_le_rpow_of_exponent_le hn' (Nat.le_ceil C))
  rw [Real.rpow_natCast] at h₁
  exact_mod_cast h₁
end AlternatingBound

theorem Conjectures.MathEncyclopedia.BabaiDiameterAlternating : (by
  classical
  exact
    let δ := fun (G : Type) [Group G] [Fintype G] => sSup {d : ℕ | ∃ S : Set G, Subgroup.closure S = ⊤ ∧ (SimpleGraph.fromRel (fun g h : G => g⁻¹*h ∈ S)).diam = d}
    ∃ C : ℕ, ∀ n : ℕ, (δ (alternatingGroup (Fin n)) : ℝ) ≤ (n : ℝ)^C) := by
  classical
  obtain ⟨C, _, hC⟩ := BabaiDiameter.PolyDiam.theorem_one
  refine ⟨⌈C⌉₊,fun n => ?_⟩
  rw [← Nat.cast_pow, Nat.cast_le]
  apply csSup_le'
  rintro d ⟨S,hs,rfl⟩
  exact AlternatingBound.allDegrees C hC n S hs
