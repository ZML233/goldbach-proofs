import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M053
import Conjectures.Erdos.MerelAllDimensions.M075

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- Lib.Elimination.Arithmetic.Height
section
open Set Height NumberField MvPolynomial
section
namespace Size
end Size
open Size
variable {σ : GrowthScale} {s g : ℕ}
section Degree
open IntermediateField
variable {k K : Type*} [Field k] [Field K] [Algebra k K]
theorem Size.finrank_adjoin_simple_le_of_mem_smallPolyRoots {S : Set K} {a : K}
    (hS : S ⊆ range (algebraMap k K)) (ha : a ∈ smallPolyRoots g S) :
    IsIntegral k a ∧ Module.finrank k k⟮a⟯ ≤ g := by
  obtain ⟨S, rfl⟩ := subset_range_iff_exists_image_eq.1 hS
  obtain ⟨p, small, ne, root⟩ := exists_eval₂_eq_zero_of_mem_smallPolyRoots _ ha
  have integral : IsIntegral k a := IsAlgebraic.isIntegral ⟨p, ne, root⟩
  grw [adjoin.finrank integral, Polynomial.natDegree_le_of_dvd (minpoly.dvd k a root) ne]
  exact ⟨integral, natDegree_le_of_mem_smallPolyValues small⟩
theorem Size.smallPolyRoots_range_subset [IsIntegrallyClosedIn k K] :
    smallPolyRoots g (range (algebraMap k K)) ⊆ range (algebraMap k K) :=
  fun _ ha ↦ IsIntegrallyClosedIn.isIntegral_iff.1
    (finrank_adjoin_simple_le_of_mem_smallPolyRoots subset_rfl ha).1
theorem Size.finrank_adjoin_range_le {ι : Type*} [Fintype ι] {S : Set K} {x : ι → K}
    (hS : S ⊆ range (algebraMap k K)) (card : Fintype.card ι ≤ σ.dim s)
    (hx : ∀ i, x i ∈ smallPolyRoots (σ s) S) :
    FiniteDimensional k (adjoin k (range x)) ∧
      Module.finrank k (adjoin k (range x)) ≤ σ (s + 1) := by
  choose integral degree using fun i ↦ finrank_adjoin_simple_le_of_mem_smallPolyRoots hS (hx i)
  refine ⟨finiteDimensional_adjoin (forall_mem_range.2 integral), ?_⟩
  rw [← iUnion_singleton_eq_range, adjoin_iUnion]
  exact (finrank_iSup_le_pow degree).trans (σ.pow_le_size_succ_of_le_dim le_rfl card)
theorem Size.card_le_of_subset_smallPolyRoots (hσ : σ.Absorbs id) {C W : Set K} (finite : C.Finite)
    (few : C.ncard ≤ σ s) (subset : W ⊆ smallPolyRoots (σ s) C) :
    ∃ _ : Fintype W, Fintype.card W ≤ σ (s + 7) :=
  have ⟨finite, count⟩ := ncard_le_of_subset_smallPolyRoots hσ finite
    (hσ.le_dim_succ_of_le_size few) (subset.trans (by (focus open Size in (intro _ _; (with_reducible apply mem_smallPolyRoots_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))))
  ⟨finite.fintype, (@Nat.card_eq_fintype_card _ (_)).ge.trans count⟩
theorem Size.normal_and_finrank_le_adjoin_smallPolyRoots [IsAlgClosed K] (hσ : σ.Absorbs id) {Y : Set K}
    (finite : Y.Finite) (card : Y.ncard ≤ σ.dim s) (hY : Y ⊆ range (algebraMap k K)) :
    Normal k (adjoin k (smallPolyRoots (σ s) Y)) ∧
      FiniteDimensional k (adjoin k (smallPolyRoots (σ s) Y)) ∧
      Module.finrank k (adjoin k (smallPolyRoots (σ s) Y)) ≤ σ (s + 10) := by
  obtain ⟨_, few⟩ :=
    card_le_of_subset_smallPolyRoots hσ finite (card.trans (σ.dim_le_size s)) subset_rfl
  have degree := finrank_adjoin_range_le (s := s + 9) (x := fun a : smallPolyRoots (σ s) Y ↦ a.1) hY
    (by (focus (with_reducible apply GrowthScale.Absorbs.le_dim_succ_of_le_size ‹_›); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)) fun a ↦ mem_smallPolyRoots_of_le a.2 le_self_add
  rw [Subtype.range_coe] at degree
  refine ⟨?_, degree⟩
  obtain ⟨S, rfl⟩ := subset_range_iff_exists_image_eq.1 hY
  have splitting (P : Polynomial k) : Normal k (adjoin k (P.rootSet K)) :=
    have := adjoin_rootSet_isSplittingField (IsAlgClosed.splits (P.map (algebraMap k K)))
    .of_isSplittingField P
  rw [smallPolyRoots_image_eq_iUnion_rootSet, adjoin_iUnion]
  exact normal_iSup ..
end Degree
theorem Size.absLogHeight₁_le_of_mem_smallPolyRoots_empty {K : Type*} [Field K] [CharZero K] {a : K}
    (ha : a ∈ smallPolyRoots g ∅) : absLogHeight₁ a ≤ 2 * g := by
  grw [absLogHeight₁_le_of_mem_smallPolyRoots (c := ![]) (by simpa using ha) (by simp),
    affineAbsLogHeight_le_sum]
  simp
theorem Size.affineAbsLogHeight_le_of_mem_smallPolyRoots {K ι κ : Type*} [Field K] [CharZero K]
    [Finite ι] [Fintype κ] {c : ι → K} {a : κ → K} (card : Fintype.card κ ≤ σ s)
    (ha : ∀ j, a j ∈ smallPolyRoots (σ s) (range c))
    (hc : ∀ i, IsAlgebraic ℚ (c i) := by exact fun _ ↦ Algebra.IsAlgebraic.isAlgebraic _) :
    affineAbsLogHeight a ≤ σ (s + 2) * (affineAbsLogHeight c + 1) := by
  have nonneg := affineAbsLogHeight_nonneg c
  grw [affineAbsLogHeight_le_mul card fun j ↦ absLogHeight₁_le_of_mem_smallPolyRoots (ha j) hc,
    ← mul_assoc]
  gcongr
  (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.ofNat_le); simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]; exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible exact Nat.cast_nonneg _); positivity))
theorem Size.mem_smallPolyRoots_empty_of_absLogHeight₁_le {K : Type*} [Field K] [CharZero K]
    [FiniteDimensional ℚ K] {a : K} (finrank_le : Module.finrank ℚ K ≤ σ s)
    (ha : absLogHeight₁ a ≤ σ s) : a ∈ smallPolyRoots (σ (s + 2)) ∅ := by
  obtain ⟨f, f_ne, root, degree, coeff⟩ := exists_aeval_eq_zero_natAbs_coeff_le finrank_le ha
  have size_le : 2 * (σ s * (σ s + 1)) + 2 * σ s ≤ σ (s + 2) :=
    calc _ ≤ (2 * 2) * (σ s * σ s) := by nlinarith [σ.two_le s]
      _ ≤ σ (s + 2) := by (focus (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.mul_le); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.mul_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)))
  have small : f ∈ smallUnivariatePolys (σ (s + 2)) ∅ := smallPolyValues_mono size_le le_rfl <|
    polynomial_mem_smallPolyValues_of_coeff degree fun i ↦ intCast_mem_smallPolyValues (coeff i)
  rw [← image_empty (algebraMap ℤ K), smallPolyRoots_image_eq_iUnion_rootSet]
  exact mem_iUnion_of_mem ⟨f, small⟩ ((Polynomial.mem_rootSet_of_ne f_ne).2 root)
abbrev NumberField.numbersOfHeightLE (F : Type*) [Field F] [CharZero F] (H : ℝ) : Set F :=
  {a | NumberField.absLogHeight₁ a ≤ H}
theorem Size.mem_smallPolyRoots_numbersOfHeightLE {K L : Type*} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] (size : Module.finrank K L ≤ σ s) {a : L} {H : ℝ}
    (le : σ s * (absLogHeight₁ a + 1) ≤ H) :
    a ∈ smallPolyRoots (σ (s + 2)) (algebraMap K L '' numbersOfHeightLE K H) := by
  set Y := numbersOfHeightLE K H
  let μ := minpoly K a
  have degree : μ.natDegree ≤ σ s := (minpoly.natDegree_le a).trans size
  have nonneg := absLogHeight₁_nonneg a
  have low (j) : μ.coeff j ∈ Y :=
    calc _ ≤ affineAbsLogHeight fun i : Fin (j + 1) ↦ μ.coeff i :=
          absLogHeight₁_le_affineAbsLogHeight (fun i : Fin (j + 1) ↦ μ.coeff i) (.last j)
      _ ≤ H := by grw [affineAbsLogHeight_coeff_minpoly_le, size, le]
  have small : μ ∈ smallUnivariatePolys (σ (s + 2)) Y := smallPolyValues_mono (by (focus (with_reducible apply GrowthScale.add_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.mul_le); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)))) le_rfl <|
    polynomial_mem_smallPolyValues_of_coeff degree fun j ↦
      mem_smallPolyValues_of_mem (s := s) (low j)
  rw [smallPolyRoots_image_eq_iUnion_rootSet]
  exact mem_iUnion_of_mem ⟨μ, small⟩
    (by simp [μ, Polynomial.mem_rootSet, minpoly.ne_zero_of_finite])
end
end

-- Lib.Elimination.Polynomial.Support
section
open MvPolynomial Set
namespace Size
variable {R F : Type*} [CommRing R] {σ : GrowthScale} {s g : ℕ} {S V : Set R} {a : R}
  {φ : F → R}
theorem IsSignedMonomialSum.exists_card_le {S : Set F} {N d : ℕ}
    (ha : IsSignedMonomialSum (φ '' S ∪ V) N d a) :
    ∃ T : Finset F, ↑T ⊆ S ∧ T.card ≤ d * N ∧ IsSignedMonomialSum (φ '' T ∪ V) N d a := by
  classical
  induction ha with
  | intCast n hn => exact ⟨∅, by simp, zero_le, intCast n hn⟩
  | add _ _ ih ih' =>
    obtain ⟨⟨T, hT, card, sum⟩, T', hT', card', sum'⟩ := And.intro ih ih'
    exact ⟨T ∪ T', by simp [*], by grw [T.card_union_le, card, card', mul_add],
      (sum.mono_left (by gcongr; simp)).add (sum'.mono_left (by gcongr; simp))⟩
  | @mul_left N _ x _ hx ha ih =>
    obtain rfl | pos := N.eq_zero_or_pos
    · exact ⟨∅, by simp [ha.eq_zero rfl, zero]⟩
    obtain ⟨T, hT, card, sum⟩ := ih
    obtain ⟨c, hc, rfl⟩ | hx := hx
    · exact ⟨insert c T, by simp [*, insert_subset], (T.card_insert_le c).trans (by lia),
        (sum.mono_left (by gcongr; simp)).mul_left (by simp)⟩
    · exact ⟨T, hT, by lia, sum.mul_left (.inr hx)⟩
section Family
variable {τ : Type*} [Finite τ]
theorem exists_finset_forall_mem_smallPolyValues {b : τ → R} {S : Set F}
    (small : ∀ i, b i ∈ smallPolyValues g (φ '' S ∪ V)) :
    ∃ T : Finset F, ↑T ⊆ S ∧ T.card ≤ Nat.card τ * (g * 2 ^ g) ∧
      ∀ i, b i ∈ smallPolyValues g (φ '' T ∪ V) := by
  classical
  have := Fintype.ofFinite τ
  choose T subset card over_T using fun i ↦ (small i).exists_card_le
  refine ⟨Finset.univ.biUnion T, by simpa, ?_, fun i ↦ (over_T i).mono_left ?_⟩
  · simpa using Finset.univ.card_biUnion_le_card_mul T _ fun i _ ↦ card i
  · gcongr
    exact Finset.subset_biUnion_of_mem T (Finset.mem_univ i)
theorem exists_finset_forall_mem_smallPolyRoots {b : τ → R} {S : Set F}
    (small : ∀ i, b i ∈ smallPolyRoots g (φ '' S ∪ V)) :
    ∃ T : Finset F, ↑T ⊆ S ∧ T.card ≤ Nat.card τ * (g * 2 ^ g) ∧
      ∀ i, b i ∈ smallPolyRoots g (φ '' T ∪ V) := by
  simp only [smallPolyRoots, smallUnivariatePolys, image_union, image_image, ← union_insert]
    at small ⊢
  choose P hP root using small
  obtain ⟨T, subset, few, over_T⟩ := exists_finset_forall_mem_smallPolyValues hP
  exact ⟨T, subset, few, fun i ↦ ⟨P i, over_T i, root i⟩⟩
end Family
theorem exists_finset_mem_smallPolyRoots (ha : a ∈ smallPolyRoots g S) :
    ∃ T : Finset R, ↑T ⊆ S ∧ T.card ≤ g * 2 ^ g ∧ a ∈ smallPolyRoots g T := by
  simpa using exists_finset_forall_mem_smallPolyRoots (b := fun _ : Unit ↦ a) (φ := id) (V := ∅)
    (by simpa using ha)
section Height
open NumberField
variable {E : Type*} [Field E] [CharZero E] [Algebra.IsAlgebraic ℚ E] {S : Set E} {a : E} {K : ℝ}
theorem absLogHeight₁_le_two_pow_mul_of_mem_smallPolyRoots (ha : a ∈ smallPolyRoots (σ s) S)
    (hK : 1 ≤ K)
    (low : ∀ b ∈ S, absLogHeight₁ b ≤ K) : absLogHeight₁ a ≤ (2 ^ σ (s + 3) : ℕ) * K := by
  obtain ⟨T, subset, few, root⟩ := exists_finset_mem_smallPolyRoots ha
  grw [absLogHeight₁_le_card_mul_of_mem_smallPolyRoots root hK fun b hb ↦ low b (subset hb), few]
  gcongr
  exact mod_cast by (focus (with_reducible apply GrowthScale.mul_le_two_pow); (with_reducible apply GrowthScale.mul_le_two_pow); apply GrowthScale.le_two_pow_of_le; exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; apply GrowthScale.le_two_pow_of_le; (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.add_le_two_pow); (with_reducible apply GrowthScale.mul_le_two_pow); apply GrowthScale.le_two_pow_of_le; (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible exact GrowthScale.le_two_pow_of_le_two_pow le_rfl (by omega)); apply GrowthScale.le_two_pow_of_le; exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl)
theorem absLogHeight₁_le_mul_of_mem_smallPolyRoots_range {κ : Type*} [Fintype κ] {y : κ → E}
    (ha : a ∈ smallPolyRoots (σ (s + 1)) (range y)) (hK : 1 ≤ K) (card : Fintype.card κ ≤ σ s)
    (low : ∀ l, absLogHeight₁ (y l) ≤ σ s * K) : absLogHeight₁ a ≤ σ (s + 3) * K :=
  calc absLogHeight₁ a ≤ 2 * σ (s + 1) * (σ (s + 2) * K) := by
        grw [absLogHeight₁_le_of_mem_smallPolyRoots ha, σ.affineAbsLogHeight_add_one_le hK card low]
    _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by (focus (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.ofNat_le); refine GrowthScale.le_size_of_le_dim ?_ le_rfl; (with_reducible apply GrowthScale.le_dim_add_of_le_two_pow); norm_num; (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible exact Nat.cast_nonneg _); (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible exact Nat.cast_nonneg _))) (by positivity)
theorem absLogHeight₁_le_mul_of_mem_smallPolyRoots (hσ : σ.Absorbs id)
    (ha : a ∈ smallPolyRoots (σ s) S)
    (hK : 1 ≤ K) (low : ∀ b ∈ S, absLogHeight₁ b ≤ K) : absLogHeight₁ a ≤ σ (s + 10) * K := by
  grw [absLogHeight₁_le_two_pow_mul_of_mem_smallPolyRoots ha hK low,
    hσ.le_of_le_two_pow (s := s + 8) (show 2 ^ σ (s + 3) ≤ _ by (focus (with_reducible exact GrowthScale.le_two_pow_of_le_two_pow le_rfl (by omega))))]
theorem sum_absLogHeight₁_le_mul_of_mem_smallPolyRoots (hσ : σ.Absorbs id) {κ : Type*} [Fintype κ]
    (card : Fintype.card κ ≤ σ (s + 10)) {y : κ → E} (hy : ∀ l, y l ∈ smallPolyRoots (σ s) S)
    (hK : 1 ≤ K) (low : ∀ b ∈ S, absLogHeight₁ b ≤ K) :
    ∑ l, absLogHeight₁ (y l) ≤ σ (s + 11) * K :=
  calc _ ≤ σ (s + 10) * (σ (s + 10) * K) := σ.sum_le_size_mul_of_card_le card (by positivity)
        fun l ↦ absLogHeight₁_le_mul_of_mem_smallPolyRoots hσ (hy l) hK low
    _ ≤ _ := σ.mul_mul_le (by positivity) (by omega)
end Height
theorem exists_forall_hasSmallRelation_eval_eq_zero {k : Type} {τ : Type*} [Field k] [Fintype τ]
    {S : Set k} (hσ : σ.Absorbs id) (finite : S.Finite) (card : S.ncard + Fintype.card τ ≤ σ s) :
    ∃ Q : MvPolynomial τ k, Q ≠ 0 ∧ Q.totalDegree ≤ σ (s + 10) ∧
      ∀ y, HasSmallRelation (σ s) S y → eval y Q = 0 := by
  obtain ⟨Q, ne, small, vanishes⟩ := exists_common_equation_of_hasSmallRelation finite card (σ s)
  exact ⟨Q, ne, (totalDegree_le_of_mem_smallPolysOver small).trans (by (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.add_le_dim); (with_reducible apply GrowthScale.Absorbs.le_dim_succ_of_le_size ‹_›); (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.add_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); (with_reducible apply GrowthScale.add_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.Absorbs.le_dim_succ_of_le_size ‹_›); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.Absorbs.le_dim_succ_of_le_size ‹_›); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega))))),
    fun y related ↦ vanishes k y (by simpa)⟩
theorem exists_not_hasSmallRelation_natCast {K : Type} {ρ : Type*} [Field K] [CharZero K]
    [Fintype ρ] (hσ : σ.Absorbs id) {S : Set K} (finite : S.Finite)
    (card : S.ncard + Fintype.card ρ ≤ σ s) :
    ∃ n : ρ → ℕ, (∀ j, n j ≤ σ (s + 10)) ∧ ¬ HasSmallRelation (σ s) S ((↑) ∘ n) := by
  obtain ⟨Q, ne, degree, vanishes⟩ := exists_forall_hasSmallRelation_eval_eq_zero hσ finite card
  obtain ⟨n, n_le, avoids⟩ := exists_eval_add_natCast_ne_zero ne degree Nat.cast_injective.injOn 0
  exact ⟨n, n_le, by simpa using! mt (vanishes _) avoids⟩
theorem mem_smallPolyRoots_of_subset_smallPolyRoots [IsDomain R] (hσ : σ.Absorbs id) {T : Set R}
    {r t : ℕ} (ha : a ∈ smallPolyRoots (σ s) T) (hT : T ⊆ smallPolyRoots (σ r) S)
    (le : r + 10 ≤ t ∧ s + 14 ≤ t := by omega) :
    a ∈ smallPolyRoots (σ t) S := by
  obtain ⟨W, subset, few, root : a ∈ smallPolyRoots (σ s) (W : Set R)⟩ :=
    exists_finset_mem_smallPolyRoots ha
  obtain ⟨u, rfl⟩ : ∃ u, t = u + 10 := Nat.exists_eq_add_of_le' (by omega)
  have card_le : (W : Set R).ncard ≤ σ.dim (s + 4) := by
    grw [ncard_coe_finset, few]
    (focus (with_reducible apply GrowthScale.Absorbs.le_dim_succ_of_le_size ‹_›); (with_reducible apply GrowthScale.mul_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.Absorbs.le_dim_succ_of_le_size ‹_›); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)))
  have over_S : ↑W ⊆ smallPolyRoots (σ u) S :=
    subset_smallPolyRoots_of_le (subset.trans hT) (by omega)
  exact mem_smallPolyRoots_trans W.finite_toSet (by (focus (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)) root over_S
theorem smallPolyValues_subset_smallPolyRoots [IsDomain R] (hσ : σ.Absorbs id) {Y : Set R}
    (hY : Y ⊆ smallPolyRoots (σ s) S) : smallPolyValues (σ s) Y ⊆ smallPolyRoots (σ (s + 20)) S :=
  fun _ ha ↦ mem_smallPolyRoots_of_subset_smallPolyRoots hσ
    (mem_smallPolyRoots_of_mem_smallPolyValues ha) hY
theorem aeval_mem_smallPolyRoots [IsDomain R] {k τ : Type*} [CommRing k] [Algebra k R] {C : Set k}
    (hσ : σ.Absorbs id) {Q : MvPolynomial τ k} (hQ : Q ∈ smallPolysOver (σ s) C τ)
    (hC : algebraMap k R '' C ⊆ smallPolyRoots (σ s) S) {x : τ → R}
    (hx : ∀ i, x i ∈ smallPolyRoots (σ s) S) : aeval x Q ∈ smallPolyRoots (σ (s + 20)) S :=
  smallPolyValues_subset_smallPolyRoots hσ (union_subset hC (range_subset_iff.2 hx))
    (mem_smallPolyValues_iff_exists_aeval.2 ⟨Q, hQ, rfl⟩)
variable {K ι κ : Type*} [Field K] [Fintype ι] {B : Set K}
theorem mem_smallPolyRoots_of_linearIndependent (card : Fintype.card ι ≤ σ s) {v : ι → κ → K}
    (free : LinearIndependent K v) (hv : ∀ i t, v i t ∈ smallPolyValues (σ s) B) {x : ι → K}
    (hx : ∀ t, ∑ i, x i * v i t ∈ smallPolyValues (σ s) B) (i : ι) :
    x i ∈ smallPolyRoots (σ (s + 5)) B := by
  have relations : HasSmallLinearRelations (σ (s + 1)) (smallPolyValues (σ (s + 3)) B)
      {f : κ → K | ∀ t, f t ∈ smallPolyValues (σ (s + 1)) B} :=
    hasSmallLinearRelations_pi κ (σ.two_mul_sq_le _)
  obtain ⟨q, small, ne, multiple⟩ : ∃ q ∈ smallPolyValues (σ (s + 3)) B, q ≠ 0 ∧
      ∀ i, q * x i ∈ smallPolyValues (σ (s + 3)) B :=
    relations.exists_mul_mem (card.trans_lt (σ.strictMono s.lt_succ_self))
      (fun i t ↦ by (focus have := (hv i t); open Size in ((try unfold smallPolysOver at *); (with_reducible apply mem_smallPolyValues_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))) free
      fun t ↦ by simpa using neg_mem_smallPolyValues (by (focus have := (hx t); open Size in ((try unfold smallPolysOver at *); (with_reducible apply mem_smallPolyValues_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)))
  exact mem_smallPolyRoots_of_mul_pow_mem 1 small ne (by simpa using multiple i) (by (focus (with_reducible apply GrowthScale.add_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl))
end Size
end

-- Lib.Elimination.Quotient
section
namespace Size
open MvPolynomial Set Pointwise
variable {R K K' : Type*} [CommRing R] [Field K] [Field K'] {g : ℕ}
theorem map_mem_smallFractions {R' : Type*} [CommRing R'] (φ : R →+* R') {S : Set R}
    {S' : Set R'} (hS : MapsTo φ S S') {a : R} (ha : a ∈ smallFractions g S) :
    φ a ∈ smallFractions g S' := by
  obtain ⟨_, hp, q, hq, unit, rfl⟩ := ha
  exact ⟨_, map_mem_smallPolyValues φ hS hp, φ q, map_mem_smallPolyValues φ hS hq, unit.map φ,
    (map_mul ..).symm⟩
theorem image_smallFractions {R' : Type*} [CommRing R'] [Nontrivial R'] (φ : R →+* R') {S : Set R}
    (unit : ∀ a ∈ smallPolyValues g S, a ≠ 0 → IsUnit a := by simp) :
    φ '' smallFractions g S = smallFractions g (φ '' S) := by
  refine Subset.antisymm
    (forall_mem_image.2 fun _ ↦ map_mem_smallFractions φ (mapsTo_image ..)) ?_
  rw [smallFractions, smallFractions, ← image_smallPolyValues]
  rintro e ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, image_unit, eq⟩
  obtain ⟨u, rfl⟩ := unit b hb (ne_zero_of_map image_unit.ne_zero)
  exact ⟨↑u⁻¹ * a, ⟨a, ha, u, hb, u.isUnit, u.mul_inv_cancel_left a⟩,
    image_unit.mul_left_cancel (by rw [eq, ← map_mul, u.mul_inv_cancel_left])⟩
theorem neg_mem_smallFractions {S : Set R} {a : R} (ha : a ∈ smallFractions g S) :
    -a ∈ smallFractions g S := by
  obtain ⟨_, hp, q, hq, unit, rfl⟩ := ha
  exact ⟨-(q * a), neg_mem_smallPolyValues hp, q, hq, unit, mul_neg q a⟩
theorem add_mem_smallFractions {S : Set R} {a b : R} {g' : ℕ} (ha : a ∈ smallFractions g S)
    (hb : b ∈ smallFractions g' S) : a + b ∈ smallFractions (g + g' + 1) S := by
  obtain ⟨_, hp, q, hq, unit, rfl⟩ := ha
  obtain ⟨_, hp', q', hq', unit', rfl⟩ := hb
  exact ⟨q * a * q' + q * (q' * b), add_mem_smallPolyValues_of_lt
    (mul_mem_smallPolyValues_add hp hq') (mul_mem_smallPolyValues_add hq hp') (by simp),
    q * q', smallPolyValues_mono le_self_add subset_rfl (mul_mem_smallPolyValues_add hq hq'),
    unit.mul unit', by ring⟩
theorem mul_mem_smallFractions {S : Set R} {a b : R} {g' : ℕ} (ha : a ∈ smallFractions g S)
    (hb : b ∈ smallFractions g' S) : a * b ∈ smallFractions (g + g') S := by
  obtain ⟨_, hp, q, hq, unit, rfl⟩ := ha
  obtain ⟨_, hp', q', hq', unit', rfl⟩ := hb
  exact ⟨_, mul_mem_smallPolyValues_add hp hp', _, mul_mem_smallPolyValues_add hq hq',
    unit.mul unit', mul_mul_mul_comm ..⟩
theorem pow_mem_smallFractions {S : Set R} {a : R} (ha : a ∈ smallFractions g S) (n : ℕ) :
    a ^ n ∈ smallFractions (n * g) S := by
  obtain ⟨_, hp, q, hq, unit, rfl⟩ := ha
  exact ⟨_, pow_mem_smallPolyValues_mul hp n, _, pow_mem_smallPolyValues_mul hq n,
    unit.pow n, (mul_pow ..).symm⟩
theorem exists_mapsTo_mul_smallPolyValues {ι : Type*} {I : Finset ι} {z : ι → R} {S : Set R}
    (hz : ∀ i ∈ I, z i ∈ smallFractions g S) (n : ℕ) :
    ∃ d ∈ smallPolyValues (n * (I.card * g + 1)) S, IsUnit d ∧
      MapsTo (d * ·) (smallPolyValues n (z '' I)) (smallPolyValues (n * (I.card * g + 1)) S) := by
  obtain ⟨d, small, unit, clears⟩ := exists_common_denom hz le_rfl
  exact ⟨d ^ n, smallPolyValues_mono (by lia) subset_rfl (pow_mem_smallPolyValues_mul small n),
    unit.pow n, fun a ha ↦ pow_mul_mem_smallPolyValues ha small (forall_mem_image.2 clears)⟩
namespace SameSmallRelations
variable {S : Set (K × K')} {a : K × K'}
theorem isUnit_of_mem_smallPolyValues_of_ne_zero (h : SameSmallRelations g S)
    (ha : a ∈ Size.smallPolyValues g S) (ne : a ≠ 0) : IsUnit a := by
  have zero_iff : a.1 = 0 ↔ a.2 = 0 := h a ha
  simpa [Prod.isUnit_iff, Prod.ext_iff, zero_iff] using ne
theorem smallFractions_eq_div (h : SameSmallRelations g S) :
    smallFractions g S = Size.smallPolyValues g S / Size.smallPolyValues g S := by
  refine Subset.antisymm (fun a ⟨p, hp, q, hq, unit, eq⟩ ↦ ⟨p, hp, q, hq, ?_⟩) ?_
  · simp only [← eq, unit.mul_div_cancel_left]
  rintro _ ⟨p, hp, q, hq, rfl⟩
  obtain rfl | ne := eq_or_ne q 0
  · exact mem_of_eq_of_mem
      (by ext <;> simp) (mem_smallFractions_of_mem_smallPolyValues zero_mem_smallPolyValues)
  · have unit := h.isUnit_of_mem_smallPolyValues_of_ne_zero hq ne
    exact ⟨p, hp, q, hq, unit, unit.mul_div_cancel p⟩
theorem inv_mem_smallFractions (h : SameSmallRelations g S) (ha : a ∈ smallFractions g S) :
    a⁻¹ ∈ smallFractions g S := by
  rwa [← mem_inv, h.smallFractions_eq_div, inv_div, ← h.smallFractions_eq_div]
theorem eq_zero_iff_of_mem_smallFractions (h : SameSmallRelations g S)
    (ha : a ∈ smallFractions g S) :
    a.1 = 0 ↔ a.2 = 0 := by
  obtain ⟨p, hp, q, hq, rfl⟩ := h.smallFractions_eq_div.le ha
  simp [h p hp, h q hq]
theorem image_smallFractions (h : SameSmallRelations g S) {R' : Type*} [CommRing R'] [Nontrivial R']
    (φ : K × K' →+* R') : φ '' smallFractions g S = smallFractions g (φ '' S) :=
  Size.image_smallFractions φ fun _ ↦ h.isUnit_of_mem_smallPolyValues_of_ne_zero
end SameSmallRelations
end Size
end

-- Lib.Elimination.Root.Bound
section
open Polynomial Set
namespace Size
variable {σ : GrowthScale} {s g : ℕ}
theorem finite_smallPolyRoots {R : Type*} [CommRing R] [IsDomain R] {V : Set R} (hV : V.Finite) :
    (smallPolyRoots g V).Finite := (ncard_smallPolyRoots_le_mul hV).1
theorem smallPolyRoots_subset_valuationSubring {K : Type*} [Field K] {O : ValuationSubring K}
    {S : Set K} (unit : ∀ b ∈ smallPolyValues g S, b ≠ 0 → O.valuation b = 1) :
    smallPolyRoots g S ⊆ O := by
  intro a ha
  obtain ⟨P, ne, root, -, small⟩ := exists_polynomial_of_mem_smallPolyRoots ha
  have coeff_mem (i) : P.coeff i ∈ O := by
    obtain zero | coeff_ne := eq_or_ne (P.coeff i) 0
    · simp [zero]
    · exact O.mem_of_valuation_le_one _ (unit _ (small i) coeff_ne).le
  exact O.mem_of_root_of_valuation_leadingCoeff_eq_one (φ := .id K) coeff_mem
    (unit _ (small _) (leadingCoeff_ne_zero.2 ne)) root
variable {𝕜 : Type*} [RCLike 𝕜] {a : 𝕜}
theorem norm_le_of_mem_smallPolyRoots (ha : a ∈ smallPolyRoots g ∅) : ‖a‖ ≤ 2 ^ (g + 1) := by
  obtain ⟨P, ne, root, -, small⟩ := exists_polynomial_of_mem_smallPolyRoots ha
  choose n n_le eq using fun i ↦ mem_smallPolyValues_empty.1 (small i)
  have norm_eq (i) : ‖P.coeff i‖₊ = (n i).natAbs := by
    rw [← eq, ← nnNorm_natAbs, RCLike.nnNorm_natCast]
  have one_le : 1 ≤ ‖P.leadingCoeff‖₊ := by
    have pos : 0 < ‖P.leadingCoeff‖₊ := by simpa
    rw [leadingCoeff, norm_eq] at pos ⊢
    exact mod_cast pos
  have sup_le : (Finset.range P.natDegree).sup (‖P.coeff ·‖₊) ≤ 2 ^ g :=
    Finset.sup_le fun i _ ↦ norm_eq i ▸ mod_cast n_le i
  have le : ‖a‖₊ ≤ 2 ^ (g + 1) :=
    calc ‖a‖₊ ≤ P.cauchyBound := (root.norm_lt_cauchyBound ne).le
      _ ≤ 2 ^ g + 1 := by grw [cauchyBound, sup_le, ← one_le, div_one]
      _ ≤ 2 ^ (g + 1) := mod_cast Nat.pow_lt_pow_succ one_lt_two
  exact_mod_cast le
theorem norm_lt_two_pow_of_mem_smallPolyRoots {t : ℕ} (ha : a ∈ smallPolyRoots (σ s) ∅)
    (lt : s < t := by omega) : ‖a‖ < 2 ^ σ t :=
  (norm_le_of_mem_smallPolyRoots ha).trans_lt <| pow_lt_pow_right₀ one_lt_two <|
    (GrowthScale.add_le le_rfl (σ.two_le s)).trans (σ.mono lt)
theorem inv_lt_norm_of_mem_smallPolyRoots {t : ℕ} (ha : a ∈ smallPolyRoots (σ s) ∅) (ne : a ≠ 0)
    (lt : s + 2 < t := by omega) : (2 ^ σ t)⁻¹ < ‖a‖ := by
  rw [inv_lt_comm₀ (by positivity) (norm_pos_iff.2 ne), ← norm_inv]
  exact norm_lt_two_pow_of_mem_smallPolyRoots (inv_mem_smallPolyRoots ha) lt
end Size
end

-- Lib.Elimination.Root.Sign
section
open ComplexConjugate
namespace Size
abbrev AlgebraicNumber : Type := algebraicClosure ℚ ℂ
variable {τ : GrowthScale} {s : ℕ}
section RealConstants
variable {S : Set ℂ} {a : ℂ} (real : conj '' S ⊆ S) (ha : a ∈ smallPolyRoots (τ s) S)
include real ha
theorem conj_mem_smallPolyRoots : conj a ∈ smallPolyRoots (τ s) S :=
  map_mem_smallPolyRoots (starRingEnd ℂ).injective real ha
theorem re_mem_smallPolyRoots : (a.re : ℂ) ∈ smallPolyRoots (τ (s + 20)) S := by
  rw [Complex.re_eq_add_conj]
  exact div_mem_smallPolyRoots (s := s + 10)
    (add_mem_smallPolyRoots ha (conj_mem_smallPolyRoots real ha))
    (mem_smallPolyRoots_of_mem_smallPolyValues (ofNat_mem_smallPolyValues (τ.two_le _)))
theorem norm_mem_smallPolyRoots : (‖a‖ : ℂ) ∈ smallPolyRoots (τ (s + 22)) S :=
  mem_smallPolyRoots_of_pow_mem_smallPolyRoots (s := s + 10) (n := 2)
    (Complex.mul_conj' a ▸ mul_mem_smallPolyRoots ha (conj_mem_smallPolyRoots real ha)) two_pos
      (τ.two_le _)
end RealConstants
open Set MvPolynomial in
theorem nonneg_of_frequently_nonneg {x : ℝ} (hx : 2 ^ 2 ^ τ (s + 5) ≤ x) {φ : ℝ → ℝ}
    (continuous : Continuous φ) (small : ∀ t : ℝ, (φ t : ℂ) ∈ smallPolyRoots (τ s) {(t : ℂ)})
    (often : ∃ᶠ y in .atTop, 0 ≤ φ y) : 0 ≤ φ x := by
  let p (t : ℝ) (o : Option Unit) : ℂ := o.elim (φ t) fun _ => t
  have hp : Continuous p := continuous_pi <|
    Option.rec (Complex.continuous_ofReal.comp continuous) fun _ => Complex.continuous_ofReal
  obtain ⟨W, W_ne, W_small, vanishes⟩ := exists_common_equation_of_hasSmallRelation (k := ℂ)
    (τ := Option Unit) finite_empty (n := 2) (by simp) (τ s)
  have on_curve (t) : eval (p t) W = 0 := vanishes ℂ _ <|
    .of_mem_smallPolyRoots (i := none)
      (smallPolyRoots_mono le_rfl (by simp [p, Option.exists]) (small t))
  obtain ⟨Q, Q_small, Q_ne, n, U, rfl⟩ := exists_eq_X_pow_mul W_small W_ne
  let Z := {t | φ t ≤ 0} ∩ {t | eval (p t) (X none * U + rename some Q) = 0}
  have closed : IsClosed Z := (isClosed_le continuous continuous_const).inter <|
    isClosed_eq ((continuous_eval _).comp hp) continuous_const
  have mem_Z {t} (neg : φ t < 0) : t ∈ Z := ⟨neg.le, by simpa [p, neg.ne] using on_curve t⟩
  by_contra! neg
  obtain ⟨y, nonneg, hy⟩ := (often.and_eventually (Filter.eventually_ge_atTop _)).exists
  obtain ⟨t, large : 2 ^ 2 ^ τ (s + 5) ≤ t, ge : 0 ≤ φ t, le : φ t ≤ 0, root⟩ :=
    isPreconnected_closed_iff.1 isPreconnected_Ici _ Z (isClosed_le continuous_const continuous)
      closed (fun t _ => (le_or_gt 0 (φ t)).imp_right mem_Z) ⟨y, hy, nonneg⟩ ⟨x, hx, mem_Z neg⟩
  have mem : (t : ℂ) ∈ smallPolyRoots (τ.exp 2 (s + 4)) ∅ :=
    mem_smallPolyRoots_iff_hasSmallRelation.2
      ⟨Q, smallPolysOver_mono (Nat.pow_le_pow_right two_pos (by (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.add_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); (with_reducible apply GrowthScale.add_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; exact GrowthScale.le_dim_of_le_add_two (by omega); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)))))) le_rfl Q_small, Q_ne,
        by simpa [p, le.antisymm ge, eval_rename] using! root⟩
  exact large.not_gt (lt_of_abs_lt (by simpa using norm_lt_two_pow_of_mem_smallPolyRoots mem))
end Size
end

-- Lib.Elimination.Root.Splitting
section
open Set IntermediateField
namespace Size
variable {L L' : Type*} [CommRing L] [Field L'] {σ : GrowthScale} {s g : ℕ} {B : Set L}
variable (g B) in
def ContainsSmallPolyRoots : Prop :=
  ∀ P ∈ smallUnivariatePolys g B, P.Splits
namespace ContainsSmallPolyRoots
theorem of_isAlgClosed [IsAlgClosed L'] {B : Set L'} : ContainsSmallPolyRoots g B :=
  fun P _ ↦ IsAlgClosed.splits P
theorem of_subset_range [IsAlgClosed L'] (φ : L →+* L')
    (subset : smallPolyRoots g (φ '' B) ⊆ range φ)
    (injective : Function.Injective φ := by exact RingHom.injective _) :
    ContainsSmallPolyRoots g B := fun P small ↦
  .of_splits_map_of_injective injective (IsAlgClosed.splits _) fun _ root ↦
    subset ⟨_, (image_polynomialMap_smallPolyValues φ).le ⟨P, small, rfl⟩,
      Polynomial.mem_roots'.1 root⟩
theorem smallPolyRoots_image_subset [IsDomain L] (h : ContainsSmallPolyRoots g B) (ρ : L →+* L') :
    smallPolyRoots g (ρ '' B) ⊆ ρ '' smallPolyRoots g B := by
  rintro x ⟨_, image, ne, root⟩
  obtain ⟨P, small, rfl⟩ := (image_polynomialMap_smallPolyValues ρ).ge image
  have mem : x ∈ P.roots.map ρ := by
    rwa [← (h P small).roots_map_of_ne_zero ne, Polynomial.mem_roots ne]
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 mem
  exact ⟨a, ⟨P, small, Polynomial.mem_roots'.1 ha⟩, rfl⟩
end ContainsSmallPolyRoots
open Module in
theorem exists_normal_smallPolyRoots_subset {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]
    [IsAlgClosed Ω] [Normal F Ω] {L : IntermediateField F Ω} [FiniteDimensional F L] {B : Set Ω}
    (hσ : σ.Absorbs id) (subset : B ⊆ L) (finite : B.Finite) (card : B.ncard ≤ σ.dim s)
    (degree : finrank F L ≤ σ s) :
    ∃ E : IntermediateField F Ω, L ≤ E ∧ smallPolyRoots (σ s) B ⊆ E ∧
      Normal F E ∧ FiniteDimensional F E ∧ finrank F E ≤ σ (s + 13) := by
  let M := adjoin L (smallPolyRoots (σ s) B)
  obtain ⟨-, _, finrank_le : finrank L M ≤ σ (s + 10)⟩ :=
    normal_and_finrank_le_adjoin_smallPolyRoots hσ finite card fun a ha ↦
      ⟨(⟨a, subset ha⟩ : L), rfl⟩
  have : FiniteDimensional F M := .trans F L M
  have M_le : finrank F M ≤ σ (s + 11) := by
    rw [← finrank_mul_finrank F L M]
    (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
  let E := normalClosure F M Ω
  have E_le : finrank F E ≤ σ (s + 13) := (finrank_normalClosure_le Ω).trans
    (σ.pow_le_size_succ_of_le_dim (by (focus (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)) (hσ.le_dim_succ_of_le_size M_le))
  have mem (a : M) : a.1 ∈ E := (algebraMap M E a).2
  exact ⟨E, fun a ha ↦ mem (algebraMap L M ⟨a, ha⟩), fun a ha ↦ mem ⟨a, subset_adjoin _ _ ha⟩,
    inferInstance, inferInstance, E_le⟩
end Size
end

-- Lib.Elimination.Arithmetic.CommonHypersurface
section
section
namespace Size
end Size
open Size
open MvPolynomial Module NumberField
theorem Size.exists_common_equation_of_absLogHeight₁_le (d B : ℕ) :
    ∃ Q : Polynomial ℤ, Q ≠ 0 ∧ Q ∈ smallUnivariatePolys (2 ^ (4 * (d + 1) ^ 2 * (B + 1))) ∅ ∧
      ∀ (F : Type*) [Field F] [NumberField F], finrank ℚ F ≤ d → ∀ a : F, absLogHeight₁ a ≤ B →
        Q.aeval a = 0 := by
  let e := 2 * (d * (B + 1))
  let T := {P : Polynomial ℤ | P.natDegree ≤ d ∧ ∀ i, (P.coeff i).natAbs ≤ 2 ^ e}
  have determined : T.InjOn fun P (i : Fin (d + 1)) ↦ P.coeff i := fun _ hP _ hQ eq ↦
    (Polynomial.ext_iff_natDegree_le hP.1 hQ.1).2 fun i le ↦ congrFun eq ⟨i, by omega⟩
  obtain ⟨S, S_eq, few⟩ := determined.exists_finset_card_le_of_abs_le (B := 2 ^ e)
    fun _ hP i ↦ Int.abs_eq_natAbs _ ▸ mod_cast hP.2 i
  replace few : T.ncard ≤ 2 ^ ((e + 2) * (d + 1)) := by
    grw [← S_eq, Set.ncard_coe_finset, few, Fintype.card_fin, pow_mul 2 (e + 2)]
    gcongr
    grind [Nat.two_pow_pos e]
  obtain ⟨Q, Q_ne, small, dvd⟩ := exists_common_multiple_mem_smallPolyValues (S_eq ▸ S.finite_toSet)
    few fun _ hP ↦ polynomial_mem_smallPolyValues_of_coeff (S := ∅) hP.1
      fun i ↦ intCast_mem_smallPolyValues (hP.2 i)
  have exponent_le : (e + 2) * (d + 1) + (e + 2 * d) ≤ 4 * (d + 1) ^ 2 * (B + 1) := by
    simp only [e]
    ring_nf
    omega
  refine ⟨Q, Q_ne, smallPolyValues_mono (Nat.pow_le_pow_right two_pos exponent_le) subset_rfl small,
    fun F _ _ hd a low ↦ ?_⟩
  obtain ⟨f, f_ne, root, mem⟩ := exists_aeval_eq_zero_natAbs_coeff_le hd low
  exact Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero (dvd f mem f_ne) root
theorem NumberField.cardLE_setOf_absLogHeight₁_le (K : Type*) [Field K] [NumberField K]
    {H : ℝ} (hH : 0 ≤ H) :
    {x : K | absLogHeight₁ x ≤ H}.CardLE (Real.exp (4 * (finrank ℚ K + 1) ^ 2 * (H + 2))) := by
  obtain ⟨Q, Q_ne, small, root⟩ := exists_common_equation_of_absLogHeight₁_le (finrank ℚ K) ⌈H⌉₊
  refine .mono ⟨Q.rootSet_finite K, le_rfl⟩ (fun x low ↦ (Polynomial.mem_rootSet_of_ne Q_ne).2
    (root K le_rfl x (low.out.trans (Nat.le_ceil H)))) ?_
  calc _ ≤ (2 ^ (4 * (finrank ℚ K + 1) ^ 2 * (⌈H⌉₊ + 1)) : ℝ) :=
        mod_cast (Q.ncard_rootSet_le K).trans (natDegree_le_of_mem_smallPolyValues small)
    _ ≤ Real.exp (4 * (finrank ℚ K + 1) ^ 2 * (⌈H⌉₊ + 1) : ℕ) := by
        grw [← Real.exp_one_pow, ← Real.exp_one_gt_two]
    _ ≤ _ := by
        push_cast
        grw [Nat.ceil_lt_add_one hH, add_assoc, one_add_one_eq_two]
theorem NumberField.exists_finset_card_le_of_coeff_le (K ι : Type*) [Field K] [NumberField K]
    [Fintype ι] (κ : ℕ) {H : ℝ} (hH : 0 ≤ H) : ∃ T : Finset (MvPolynomial ι K), (T.card : ℝ) ≤
      Real.exp ((κ + 1) ^ Fintype.card ι * (4 * (finrank ℚ K + 1) ^ 2 * (H + 2))) ∧
      ∀ P, P.totalDegree ≤ κ → (∀ m, absLogHeight₁ (P.coeff m) ≤ H) → P ∈ T := by
  obtain ⟨finite, few⟩ := cardLE_setOf_absLogHeight₁_le K hH
  obtain ⟨T, card_T, mem_T⟩ := exists_finset_card_le_of_totalDegree_le (σ := ι) finite.toFinset κ
  refine ⟨T, ?_, fun P degree_le low ↦ mem_T P degree_le (by simpa)⟩
  grw [card_T, Nat.cast_pow, ← Set.ncard_eq_toFinset_card _ finite, few, ← Real.exp_nat_mul]
  simp
end
end

-- Lib.Lie.Grading.Filtration
section
open Matrix
noncomputable section
namespace LieLattice
variable {n : ℕ} (L : LieLattice n) {K : Type} [Field K]
abbrev degreeGE (h : Fin n → K) (j : ℤ) : Submodule K (Fin n → K) := L.degrees h (.Ici j)
variable {L} {c : ℕ} {h y : Fin n → K} {j : ℤ} {S T U : Set ℤ}
theorem lie_mem_degreeGE_one (hy : y ∈ L.degreeGE h 0) : ⁅h, y⁆ ∈ L.degreeGE h 1 := by
  simpa using lie_sub_smul_mem_degrees (T := .Ici 1) hy 0
theorem self_mem_degrees (zero : 0 ∈ S := by simp) : h ∈ L.degrees h S :=
  mem_degrees_of_subset self_mem_degreePart_zero
variable [CharZero K]
theorem IsBoundedGrading.degreeGE_eq_bot (hh : L.IsBoundedGrading c h) (lt : c < j) :
    L.degreeGE h j = ⊥ :=
  bot_unique fun _ hy ↦ eq_zero_of_mem_degrees hy (hh.ge trivial)
theorem degrees_le_map_ad (zero : 0 ∉ S := by simp) :
    L.degrees h S ≤ (L.degrees h S).map (L.ad K h).mulVecLin := by
  refine degrees_le.2 fun k hk x hx ↦ ?_
  have ne : (k : K) ≠ 0 := Int.cast_ne_zero.2 (ne_of_mem_of_not_mem hk zero)
  exact (Submodule.smul_mem_iff _ ne).1 ⟨x, mem_degrees_of_subset hx, mem_degreePart.1 hx⟩
theorem degrees_inter : L.degrees h (S ∩ T) = L.degrees h S ⊓ L.degrees h T := by
  have split : L.degrees h S = L.degrees h (S ∩ T) ⊔ L.degrees h (S \ T) := by
    simp only [degrees, ← iSup_union, Set.inter_union_sdiff]
  rw [split, sup_inf_assoc_of_le _ (degrees_mono Set.inter_subset_right),
    Disjoint.eq_bot disjoint_degrees, sup_bot_eq]
namespace IsGradingElement
variable (hh : L.IsGradingElement h U)
include hh
omit [CharZero K] in
theorem codisjoint_degrees_compl (S : Set ℤ) : Codisjoint (L.degrees h S) (L.degrees h Sᶜ) := by
  rw [codisjoint_iff, degrees, degrees, ← iSup_union, Set.union_compl_self]
  exact hh.univ
theorem killingPerp_degrees (hL : L.IsKilling) (iff : ∀ j, j ∈ T ↔ -j ∉ S := by grind) :
    L.killingPerp (L.degrees h S) = L.degrees h T := by
  have le : L.degrees h T ≤ L.killingPerp (L.degrees h S) :=
    fun x hx ↦ mem_killingPerp.2 fun y hy ↦ killing_eq_zero_of_mem_degrees hy hx
  suffices Disjoint (L.degrees h Tᶜ) (L.killingPerp (L.degrees h S)) from
    ((le_iff_eq_of_codisjoint_of_disjoint (hh.codisjoint_degrees_compl T) this).1 le).symm
  refine Submodule.disjoint_def.2 fun b hb perp ↦
    eq_of_forall_killing_eq (hL.isUnit_killing K) fun w ↦ ?_
  obtain ⟨y, z, hy, hz, rfl⟩ :=
    Submodule.codisjoint_iff_exists_add_eq.1 (hh.codisjoint_degrees_compl S) w
  simp [mem_killingPerp.1 perp y hy, killing_eq_zero_of_mem_degrees hz hb]
theorem isNilpotent_of_mulVec_mem_degreeGE {A : Matrix (Fin n) (Fin n) K}
    (raises : ∀ k : ℤ, ∀ x ∈ L.degreeGE h k, A *ᵥ x ∈ L.degreeGE h (k + 1)) : IsNilpotent A := by
  obtain ⟨c, hh⟩ := hh.exists_isBoundedGrading
  exact isNilpotent_of_mulVec_mem (F := fun k ↦ L.degreeGE h (c + 1 - k)) (N := 2 * c + 1)
    (hh.degreeGE_eq_bot (by simp)) (top_unique fun x _ ↦ hh.mem_degrees x)
    fun _ _ hx ↦ mem_degrees_of_subset (raises _ _ hx)
theorem isNilpotent_ad_of_mem_degreeGE_one (hy : y ∈ L.degreeGE h 1) : IsNilpotent (L.ad K y) :=
  hh.isNilpotent_of_mulVec_mem_degreeGE fun _ _ => lie_mem_degrees hy
end IsGradingElement
theorem IsBoundedGrading.degreeGE_eq_degreePart (hh : L.IsBoundedGrading c h) :
    L.degreeGE h c = L.degreePart h c := by
  rw [← inf_top_eq (L.degreeGE h c), ← hh, ← degrees_inter]
  exact congrArg _ (by grind)
end LieLattice
end
end
