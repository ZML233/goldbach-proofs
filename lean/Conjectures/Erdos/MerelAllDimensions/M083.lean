import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M081
import Conjectures.Erdos.MerelAllDimensions.M082

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- Lib.Elimination.Root.Family
section
open MvPolynomial Set
section
namespace Size
end Size
open Size
variable {k K : Type*} [Field k] [Field K] [Algebra k K] {σ : GrowthScale} {s g g' : ℕ}
structure Size.IsSmallFamily (σ : GrowthScale) (s : ℕ) (S : Set k) (W : Set K) : Prop where
  finite : W.Finite
  ncard_le : W.ncard ≤ σ.dim s
  exists_parameters : ∃ (n : ℕ) (u : Fin n → K), AlgebraicIndependent k u ∧ n ≤ σ.dim s ∧
    W ⊆ smallPolyRoots (σ s) (algebraMap k K '' S ∪ range u)
variable {S S' : Set k} {W Y : Set K} {a : K}
theorem Size.IsSmallFamily.of_le {τ : GrowthScale} {t : ℕ} (h : IsSmallFamily σ s S W)
    (dim_le : σ.dim s ≤ τ.dim t) (size_le : σ s ≤ τ t) (hS : S ⊆ S') (hY : Y ⊆ W) :
    IsSmallFamily τ t S' Y where
  finite := h.finite.subset hY
  ncard_le := ((ncard_le_ncard hY h.finite).trans h.ncard_le).trans dim_le
  exists_parameters :=
    have ⟨n, u, free, few, root⟩ := h.exists_parameters
    ⟨n, u, free, few.trans dim_le, (hY.trans root).trans (smallPolyRoots_mono size_le (by gcongr))⟩
theorem Size.IsSmallFamily.mono {t : ℕ} (h : IsSmallFamily σ s S W) (hst : s ≤ t) (hS : S ⊆ S')
    (hY : Y ⊆ W) : IsSmallFamily σ t S' Y :=
  h.of_le (σ.dim_mono hst) (σ.mono hst) hS hY
theorem Size.IsSmallFamily.of_pow {τ : GrowthScale} {m t : ℕ} (h : IsSmallFamily (σ.exp (m + 2)) s S W)
    (exponent : σ s ≤ τ.dim t) (m_le : m ≤ τ t) : IsSmallFamily τ (t + 2) S W :=
  have power : (m + 2) ^ σ s ≤ τ (t + 2) := by (focus have := (exponent); have := (m_le); open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
  h.of_le (exponent.trans (by (focus (with_reducible exact GrowthScale.le_dim_of_level_le le_rfl (by omega))))) power le_rfl le_rfl
theorem Size.IsSmallFamily.of_algebraicIndependent {κ : Type*} [Fintype κ] {u : κ → K}
    (free : AlgebraicIndependent k u) (few : Fintype.card κ ≤ σ.dim s) (finite : W.Finite)
    (card : W.ncard ≤ σ.dim s) (small : W ⊆ smallPolyRoots (σ s) (algebraMap k K '' S ∪ range u)) :
    IsSmallFamily σ s S W :=
  let e := (Fintype.equivFin κ).symm
  ⟨finite, card, _, u ∘ e, free.comp e e.injective, few, by rwa [e.surjective.range_comp]⟩
theorem Size.IsSmallFamily.of_transcendental (free : Transcendental k a) (finite : W.Finite)
    (card : W.ncard ≤ σ.dim s) (small : W ⊆ smallPolyRoots (σ s) (algebraMap k K '' S ∪ {a})) :
    IsSmallFamily σ s S W :=
  ⟨finite, card, 1, ![a], algebraicIndependent_iff_transcendental.2 free, by (focus exact GrowthScale.le_dim_of_le_add_two (by omega)),
    by rwa [Matrix.range_cons_empty]⟩
theorem Size.IsSmallFamily.of_hasSmallRelation (finite : W.Finite) (card : W.ncard ≤ σ.dim s)
    (related : ∀ d ≤ W.ncard, ∀ x : Fin d → K, range x ⊆ W → ¬ AlgebraicIndependent k x →
      HasSmallRelation (σ s) (algebraMap k K '' S) x) :
    IsSmallFamily σ s S W := by
  have := finite.to_subtype
  obtain ⟨d, T, free, root⟩ :=
    exists_not_hasSmallRelation_forall_mem_smallPolyRoots σ s (algebraMap k K '' S) ((↑) : W → K)
  have few : d ≤ W.ncard := by simpa using Nat.card_le_card_of_injective T T.injective
  exact ⟨finite, card, d, _, not_imp_comm.1 (related d few _ (by simp [range_subset_iff])) free,
    few.trans card, fun a ha ↦ root ⟨a, ha⟩⟩
theorem Size.IsSmallFamily.hasSmallRelation (h : IsSmallFamily σ s S W) {ι : Type*} [Finite ι]
    {x : ι → K} (mem : range x ⊆ W) (dependent : ¬ AlgebraicIndependent k x) :
    HasSmallRelation (σ (s + 10)) (algebraMap k K '' S) x :=
  have ⟨_, _, free, few, root⟩ := h.exists_parameters
  hasSmallRelation_of_mem_smallPolyRoots free (by simpa) (fun i ↦ root (mem ⟨i, rfl⟩)) dependent
theorem Set.Finite.exists_le_range_eq {α : Type*} {W Y : Set α} {N : ℕ} (finite : W.Finite)
    (few : W.ncard ≤ N) (subset : Y ⊆ W) : ∃ n ≤ N, ∃ y : Fin n → α, range y = Y := by
  obtain ⟨n, y, injective, rfl⟩ := (finite.subset subset).fin_param
  exact ⟨n, by simpa [ncard_range_of_injective injective] using
    (ncard_le_ncard subset finite).trans few, y, rfl⟩
theorem Size.IsSmallFamily.exists_finset_constants_card_le (hσ : σ.Absorbs id)
    (h : IsSmallFamily σ s S W) :
    ∃ C : Finset k, ↑C ⊆ S ∧ C.card ≤ σ (s + 5) ∧ IsSmallFamily σ s (C : Set k) W := by
  have : Finite W := h.finite.to_subtype
  have few : Nat.card W ≤ _ := h.ncard_le
  obtain ⟨n, u, free, few_u, small⟩ := h.exists_parameters
  obtain ⟨C, subset, card_le, over_C⟩ :=
    exists_finset_forall_mem_smallPolyRoots fun a : W ↦ small a.2
  exact ⟨C, subset, card_le.trans (by (focus (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.mul_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.Absorbs.le_dim_succ_of_le_size ‹_›); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)))), h.finite, h.ncard_le, n, u, free, few_u,
    fun a ha ↦ over_C ⟨a, ha⟩⟩
theorem Size.IsSmallFamily.mem_smallPolyRoots_of_isAlgebraic {t : ℕ} (h : IsSmallFamily σ s S W)
    (hY : Y ⊆ W) (ha : a ∈ W) (alg : IsAlgebraic (IntermediateField.adjoin k Y) a)
    (le : s + 10 ≤ t := by omega) : a ∈ smallPolyRoots (σ t) (algebraMap k K '' S ∪ Y) := by
  have := (h.finite.subset hY).to_subtype
  obtain ⟨n, u, free, few, small⟩ := h.exists_parameters
  rw [← Subtype.range_coe (s := Y)] at alg ⊢
  exact mem_smallPolyRoots_of_le
    (mem_smallPolyRoots_of_isAlgebraic_adjoin free
      (by simpa) (fun i ↦ small (hY i.2)) (small ha) alg)
    le
theorem Size.IsSmallFamily.of_image {L : Type*} [Field L] [Algebra k L] (φ : K →ₐ[k] L)
    (h : IsSmallFamily σ s S (φ '' W)) : IsSmallFamily σ (s + 10) S W := by
  have card : W.ncard ≤ σ.dim s := (ncard_image_of_injective W φ.injective).ge.trans h.ncard_le
  refine .of_hasSmallRelation (h.finite.of_finite_image φ.injective.injOn) (by (focus (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
    fun d _ x mem dependent ↦ ?_
  have related : HasSmallRelation (σ (s + 10)) (φ '' (algebraMap k K '' S)) (φ ∘ x) := by
    simpa [image_image] using! h.hasSmallRelation ((range_comp ..).le.trans (image_mono mem))
      (mt (.of_comp φ) dependent)
  exact (hasSmallRelation_map_iff φ.toRingHom.injective).1 related
theorem Size.IsSmallFamily.union_smallPolyRoots (h : IsSmallFamily σ s S W) (hY : Y.Finite)
    (card : Y.ncard ≤ σ.dim s) (small : Y ⊆ smallPolyRoots (σ s) (algebraMap k K '' S ∪ W)) :
    IsSmallFamily σ (s + 10) S (W ∪ Y) where
  finite := h.finite.union hY
  ncard_le := by (focus have := (h.ncard_le); open Size in ((try unfold smallPolysOver at *); (with_reducible refine (Set.ncard_union_le _ _).trans ?_); (with_reducible apply GrowthScale.add_le_dim); (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
  exists_parameters := by
    obtain ⟨n, u, free, few, root⟩ := h.exists_parameters
    exact ⟨n, u, free, by (focus (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega), union_subset (by (focus open Size in ((with_reducible apply subset_smallPolyRoots_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))) fun y hy ↦
      mem_smallPolyRoots_trans h.finite h.ncard_le (small hy) root⟩
end
end

-- Lib.Elimination.Specialization.GenericUpTo
section
open MvPolynomial Set Size
theorem Size.inv_mem_smallPolyRoots_succ {K : Type*} [Field K] {S : Set K} {g : ℕ} {a : K}
    (ha : a ∈ smallPolyValues g S) (ne : a ≠ 0) : a⁻¹ ∈ smallPolyRoots (g + 1) S :=
  mem_smallPolyRoots_of_mul_pow_mem 1 ha ne (by simpa [ne] using one_mem_smallPolyValues) le_rfl
theorem Subring.isUnit_of_smallPolyRoots_subset {K : Type*} [Field K] {A : Subring K}
    {σ : GrowthScale}
    {s : ℕ} {S : Set A} (h : smallPolyRoots (σ (s + 1)) ((↑) '' S) ⊆ (A : Set K)) :
    ∀ a ∈ smallPolyValues (σ s) S, a ≠ 0 → IsUnit a := fun a ha ne ↦
  have inverse := inv_mem_smallPolyRoots_succ
    (map_mem_smallPolyValues A.subtype (mapsTo_image ..) ha) (by simpa)
  .of_mul_eq_one ⟨_, h (smallPolyRoots_mono (by (focus (with_reducible apply GrowthScale.add_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl)) le_rfl inverse)⟩ (Subtype.ext (by simp [ne]))
namespace FunctionField.Specialization
variable {K F ι : Type*} [Field K] [Field F]
  {z : Specialization K F} {σ : GrowthScale} {s g g' : ℕ} {B Y : Set K} {a : K}
theorem image_smallPolyValues (hY : Y ⊆ z.domain) :
    z '' smallPolyValues g Y = smallPolyValues g (z '' Y) := by
  lift Y to Set z.domain using hY
  rw [← Subring.coe_subtype, ← Size.image_smallPolyValues, image_image, image_image]
  exact Size.image_smallPolyValues z.toRingHom
theorem map_mem_smallPolyValues (hY : Y ⊆ z.domain) (ha : a ∈ smallPolyValues g Y) :
    z a ∈ smallPolyValues g (z '' Y) :=
  (image_smallPolyValues hY).le (mem_image_of_mem _ ha)
theorem map_mem_smallPolyRoots (hB : B ⊆ z.domain) (ha : a ∈ z.domain) {P : Polynomial K}
    (small : P ∈ smallUnivariatePolys g B) (leading : z P.leadingCoeff ≠ 0) (root : P.IsRoot a) :
    z a ∈ smallPolyRoots g (z '' B) := by
  lift B to Set z.domain using hB
  lift a to z.domain using ha
  obtain ⟨P, hP, rfl⟩ := (image_polynomialMap_smallPolyValues z.domain.subtype).ge small
  have ne : P.map z.toRingHom ≠ 0 := fun zero ↦ leading <| by
    simpa [P.leadingCoeff_map_of_injective z.domain.subtype_injective]
      using congr(($zero).coeff P.natDegree)
  have zero : P.IsRoot a := .of_map root Subtype.val_injective
  rw [image_image]
  exact ⟨_, (image_polynomialMap_smallPolyValues z.toRingHom).le ⟨P, hP, rfl⟩, ne,
    zero.map z.toRingHom⟩
def IsGenericUpTo (z : Specialization K F) (g : ℕ) (B : Set K) : Prop :=
  smallPolyRoots g B ⊆ z.domain
namespace IsGenericUpTo
theorem mono (h : z.IsGenericUpTo g' B) (hg : g ≤ g') (hY : Y ⊆ B) : z.IsGenericUpTo g Y :=
  (smallPolyRoots_mono hg hY).trans h
theorem subset (h : z.IsGenericUpTo (σ s) B) : B ⊆ z.domain :=
  fun _ ha ↦ h (mem_smallPolyRoots_of_mem ha)
theorem eq_zero_of_map_eq_zero (h : z.IsGenericUpTo g' B) (ha : a ∈ smallPolyValues g B)
    (zero : z a = 0) (le : g + 1 ≤ g' := by (first | assumption | exact GrowthScale.strictMono _ (by omega) | (apply GrowthScale.lt_size_succ_of_le_size; exact GrowthScale.le_size_of_level_le le_rfl (by omega)) | omega)) : a = 0 := by
  by_contra ne
  exact z.map_ne_zero (h.mono le le_rfl (mem_smallPolyRoots_succ_of_mem_smallPolyValues ha))
    (h.mono le le_rfl (inv_mem_smallPolyRoots_succ ha ne)) ne zero
theorem aeval_eq_zero {R : Type*} [CommRing R] [Algebra R K] [Algebra R F]
    (hom : IsAlgHomOn R z z.domain) {S : Set R} {u : ι → K}
    (h : z.IsGenericUpTo g' (algebraMap R K '' S ∪ range u)) {P : MvPolynomial ι R}
    (hP : P ∈ smallPolysOver g S ι) (zero : aeval (z ∘ u) P = 0) (le : g + 1 ≤ g' := by (first | assumption | exact GrowthScale.strictMono _ (by omega) | (apply GrowthScale.lt_size_succ_of_le_size; exact GrowthScale.le_size_of_level_le le_rfl (by omega)) | omega)) :
    aeval u P = 0 :=
  have defined (i) : u i ∈ z.domain := h (mem_smallPolyRoots_self (by omega) (.inr ⟨i, rfl⟩))
  h.eq_zero_of_map_eq_zero (mem_smallPolyValues_iff_exists_aeval.2 ⟨P, hP, rfl⟩)
    ((hom.map_aeval defined P).trans zero) le
theorem sameSmallRelations (h : z.IsGenericUpTo g' B) (le : g + 1 ≤ g' := by (first | assumption | exact GrowthScale.strictMono _ (by omega) | (apply GrowthScale.lt_size_succ_of_le_size; exact GrowthScale.le_size_of_level_le le_rfl (by omega)) | omega)) :
    SameSmallRelations g (graphOn z B) := by
  lift B to Set z.domain using fun _ hb ↦ h (mem_smallPolyRoots_self (by omega) hb)
  rw [graphOn, image_image]
  refine (sameSmallRelations_image_iff_map_eq_zero z.domain.subtype z.toRingHom).2 fun a ha ↦ ?_
  have small : ↑a ∈ smallPolyValues g ((↑) '' B : Set K) :=
    Size.map_mem_smallPolyValues z.domain.subtype (mapsTo_image ..) ha
  exact ⟨by simp +contextual [z.map_zero], fun zero ↦ h.eq_zero_of_map_eq_zero small zero le⟩
theorem not_hasSmallRelation {k : Type*} [CommRing k] [Algebra k K] {u : ι → K}
    (h : z.IsGenericUpTo g' (range u)) (free : AlgebraicIndependent k u)
    (le : g + 1 ≤ g' := by (first | assumption | exact GrowthScale.strictMono _ (by omega) | (apply GrowthScale.lt_size_succ_of_le_size; exact GrowthScale.le_size_of_level_le le_rfl (by omega)) | omega)) : ¬ HasSmallRelation g ∅ (z ∘ u) := fun related ↦
  have lifted : HasSmallRelation g ∅ u :=
    (h.sameSmallRelations le).swap.hasSmallRelation (by simp [pairs, range_subset_iff]) (by simp)
      related
  lifted.not_algebraicIndependent (empty_subset _) free
variable {t : ℕ} (h : z.IsGenericUpTo (σ t) B)
include h
theorem sameSmallRelations_pairs {w : ι → K} (subset : range w ⊆ B) (lt : s < t := by omega) :
    SameSmallRelations (σ s) (pairs w (z ∘ w)) :=
  (h.sameSmallRelations (σ.strictMono lt)).mono le_rfl
    (range_subset_iff.2 fun i ↦ ⟨w i, subset ⟨i, rfl⟩, rfl⟩)
theorem val_mem_smallPolyRoots (ha : a ∈ smallPolyRoots (σ s) B) (lt : s < t := by omega) :
    z a ∈ smallPolyRoots (σ s) (z '' B) := by
  obtain ⟨P, small, ne, root⟩ := id ha
  have leading : z P.leadingCoeff ≠ 0 := fun zero ↦ Polynomial.leadingCoeff_ne_zero.2 ne <|
    h.eq_zero_of_map_eq_zero (polynomial_coeff_mem_smallPolyValues small _) zero (σ.strictMono lt)
  exact map_mem_smallPolyRoots h.subset (h (by (focus open Size in ((with_reducible apply mem_smallPolyRoots_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)))) small leading root
theorem mem_smallPolyRoots_of_map_mem_smallPolyRoots (sub : insert a Y ⊆ B)
    (ha : z a ∈ smallPolyRoots (σ s) (z '' Y))
    (lt : s < t := by omega) : a ∈ smallPolyRoots (σ s) Y :=
  (h.sameSmallRelations (σ.strictMono lt)).swap.mem_smallPolyRoots (by simpa using sub (.inl rfl))
    (forall_mem_image.2 fun b hb ↦ ⟨b, hb, by simpa using sub (.inr hb)⟩) ha
theorem union (finite : Y.Finite) (card : Y.ncard ≤ σ.dim s) (small : Y ⊆ smallPolyRoots (σ s) B)
    (le : s + 10 ≤ t := by omega) : z.IsGenericUpTo (σ s) (B ∪ Y) :=
  fun _ ha ↦ h (mem_smallPolyRoots_of_le (mem_smallPolyRoots_trans finite card ha small) le)
theorem injOn (le : s + 10 ≤ t := by omega) : InjOn z (smallPolyRoots (σ s) B) := by
  intro a ha b hb
  have pair : z.IsGenericUpTo (σ s) (B ∪ {a, b}) :=
    h.union (toFinite _) (σ.ncard_pair_le_dim s a b) (pair_subset ha hb)
  exact ((pair.sameSmallRelations (σ.two_le s)).eq_iff_eq (by simp) (by simp) le_rfl).2
theorem of_subset_smallPolyRoots (hσ : σ.Absorbs id) {r : ℕ} (hY : Y ⊆ smallPolyRoots (σ r) B)
    (le : r + 10 ≤ t ∧ s + 14 ≤ t := by omega) : z.IsGenericUpTo (σ s) Y :=
  fun _ ha ↦ h (mem_smallPolyRoots_of_subset_smallPolyRoots hσ ha hY le)
omit h
theorem exists_apply_eq [IsAlgClosed K] (tame : z.IsGenericUpTo (σ s) B)
    {x : F} (hx : x ∈ smallPolyRoots (σ s) (z '' B)) : ∃ a ∈ smallPolyRoots (σ s) B, z a = x := by
  lift B to Set z.domain using tame.subset
  have splits : ContainsSmallPolyRoots (σ s) B :=
    .of_subset_range z.domain.subtype (by simpa using! tame) Subtype.val_injective
  obtain ⟨a, ha, rfl⟩ := splits.smallPolyRoots_image_subset z.toRingHom (by rwa [image_image] at hx)
  exact ⟨a, Size.map_mem_smallPolyRoots z.domain.subtype_injective subset_rfl ha, rfl⟩
theorem exists_point_comp_eq [IsAlgClosed K] {t : ℕ} (tame : z.IsGenericUpTo (σ t) B) {u : ι → K}
    (hu : range u ⊆ B) {κ : Type*} {T : ι → κ} {x : κ → F} (value : z ∘ u = x ∘ T)
    (root : ∀ i, x i ∈ smallPolyRoots (σ s) (z '' B)) (le : s + 10 ≤ t := by omega) :
    ∃ w, w ∘ T = u ∧ z ∘ w = x ∧ ∀ i, w i ∈ smallPolyRoots (σ s) B := by
  choose w small eq using fun i ↦ (tame.mono (σ.mono (by omega)) le_rfl).exists_apply_eq (root i)
  have parameters (j) : w (T j) = u j := tame.injOn le (small _)
    (mem_smallPolyRoots_of_mem (hu ⟨j, rfl⟩)) ((eq _).trans (congrFun value j).symm)
  exact ⟨w, funext parameters, funext eq, small⟩
end IsGenericUpTo
end FunctionField.Specialization
theorem FunctionField.PlaceOver.isGenericUpTo {k K F : Type*} [CommRing k] [Field K] [Field F]
    [Algebra k K] [Algebra k F] (π : PlaceOver k K F) {g : ℕ} {B : Set K}
    (h : ∀ a ∈ smallPolyValues g B, π.toSpecialization a = 0 → a = 0) :
    π.toSpecialization.IsGenericUpTo g B :=
  smallPolyRoots_subset_valuationSubring fun a ha ne ↦
    π.valuation_eq_one_iff_toSpecialization_ne_zero.2 (mt (h a ha) ne)
section
namespace Size
end Size
open Size
open FunctionField IntermediateField Cardinal
variable {k K F κ ι : Type*} [Field k] [Field K] [Field F] [Algebra k K]
  [Algebra k F] {σ : GrowthScale} {s g : ℕ} {S : Set k}
  {T : κ → ι} {W : ι → K} {x : ι → F}
theorem Size.isTranscendenceBasis_of_mem_smallPolyRoots {u : κ → K} (free : AlgebraicIndependent k u)
    {Y : Set K} (top : adjoin k Y = ⊤)
    (roots : Y ⊆ smallPolyRoots g (algebraMap k K '' S ∪ range u)) :
    IsTranscendenceBasis k u :=
  free.isTranscendenceBasis_iff_isAlgebraic.2 <| Subalgebra.isAlgebraic_of_adjoin_eq_top _ top
    fun _ mem ↦ isAlgebraic_adjoin_of_mem_smallPolyRoots_union (roots mem)
theorem SpecializesOver.exists_isGenericUpTo [IsAlgClosed F] {R : Type*} [CommRing R]
    [Algebra R K] [Algebra R F] {S : Set R} (h : SpecializesOver R W x)
    (free : ¬ HasSmallRelation g (algebraMap R F '' S) (x ∘ T))
    (constants : ∀ a ∈ smallPolyValues g S, algebraMap R F a = 0 → a = 0 := by simp) :
    ∃ π : PlaceOver R K F, π.toSpecialization ∘ W = x ∧
      π.toSpecialization.IsGenericUpTo g (algebraMap R K '' S ∪ range (W ∘ T)) := by
  obtain ⟨π, hπ⟩ := h.exists_placeOver
  obtain rfl : π.toSpecialization ∘ W = x := funext (hπ · |>.2)
  refine ⟨π, rfl, π.isGenericUpTo fun a ha zero ↦ by_contra fun ne ↦ free ?_⟩
  obtain ⟨P, hP, rfl⟩ := mem_smallPolyValues_iff_exists_aeval.1 ha
  rw [π.toSpecialization_aeval (x := W ∘ T) fun _ ↦ (hπ _).1] at zero
  exact (hasSmallRelation_image_iff constants).2 ⟨P, hP, ne_zero_of_map ne, zero⟩
variable (k K) in
theorem Size.exists_placeOver_isGenericUpTo [IsAlgClosed K] [IsAlgClosed F]
    (large : ℵ₀ ≤ Algebra.trdeg k K) [Fintype ι] (x : ι → F) (c : ℕ) (le : 10 ≤ c := by omega) :
    ∃ t ∈ Icc s (s + c * Fintype.card ι), ∃ (π : PlaceOver k K F) (W : ι → K),
      ∃ d ≤ Fintype.card ι, ∃ T : Fin d → ι, π.toSpecialization ∘ W = x ∧
        AlgebraicIndependent k (W ∘ T) ∧ (∀ i, W i ∈ smallPolyRoots (σ t) (range (W ∘ T))) ∧
          π.toSpecialization.IsGenericUpTo (σ (t + c)) (range (W ∘ T)) := by
  obtain ⟨t, level : t ∈ Icc s (s + c * Fintype.card ι), d, T, d_le,
      root : ∀ i, x i ∈ smallPolyRoots (σ t) (∅ ∪ range (x ∘ T)),
      free : ¬ HasSmallRelation (σ (t + c)) ∅ (x ∘ T)⟩ :=
    exists_comp_not_hasSmallRelation σ.mono (σ.one_le s) (fun _ ↦ ∅) x c (Fintype.card ι)
  obtain ⟨u, hu : AlgebraicIndependent k u⟩ :=
    Algebra.exists_algebraicIndependent_of_le_trdeg (n := d) (natCast_le_aleph0.trans large)
  obtain ⟨π, value : π.toSpecialization ∘ u = x ∘ T,
      generic : π.toSpecialization.IsGenericUpTo (σ (t + c)) (_ ∪ range u)⟩ :=
    (hu.specializesOver (x ∘ T)).exists_isGenericUpTo (S := ∅) (T := id) (by simpa using free)
  rw [image_empty, empty_union] at generic
  obtain ⟨W, rfl : W ∘ T = u, point : π.toSpecialization ∘ W = x, lifted⟩ :=
    generic.exists_point_comp_eq (s := t) le_rfl value (by simpa [← range_comp, value] using root)
  exact ⟨t, level, π, W, d, d_le, T, point, hu, lifted, generic⟩
end
end

-- Lib.Elimination.Specialization.Spread
section
open Set Topology Filter MvPolynomial
namespace Size
variable {μ ι κ : Type} {τ : GrowthScale} {u g g' : ℕ} {C : Set (ι → ℂ)} {C' : Set (κ → ℂ)}
  {x z v : ι → ℂ} {d : ι → ℕ}
variable (g C) in
def smallEquations : Set (MvPolynomial ι ℤ) := {P | PolySizeLE g P ∧ ∀ x ∈ C, aeval x P = 0}
variable (g C) in
def spread : Set (ι → ℂ) := {z | ∀ P ∈ smallEquations g C, aeval z P = 0}
theorem subset_spread : C ⊆ spread g C := fun x hx _ hP ↦ hP.2 x hx
theorem SameSmallRelations.mem_spread_iff (alike : SameSmallRelations g (pairs x z)) (le : g' ≤ g) :
    x ∈ spread g' C ↔ z ∈ spread g' C :=
  forall₂_congr fun P hP ↦ sameSmallRelations_pairs_iff_aeval_eq_zero.1 alike P (hP.1.mono le)
theorem aeval_comp_mem_spread (hz : z ∈ spread (τ (u + 2)) C)
    {φ : κ → MvPolynomial ι ℤ} (small : ∀ o, PolySizeLE (τ u) (φ o))
    (maps : ∀ x ∈ C, aeval x ∘ φ ∈ C') : aeval z ∘ φ ∈ spread (τ u) C' := by
  intro P hP
  have value (x : ι → ℂ) : aeval x (bind₁ φ P) = aeval (aeval x ∘ φ) P := aeval_bind₁ ..
  have size : bind₁ φ P ∈ smallPolyValues (τ (u + 2)) (range X) :=
    mem_smallPolyValues_trans (hP.1.aeval_mem φ) (by (focus open Size in ((with_reducible refine Set.range_subset_iff.2 ?_); (with_reducible intro _); (with_reducible apply PolySizeLE.mem_smallPolyValues_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)))
  have equation : bind₁ φ P ∈ smallEquations (τ (u + 2)) C :=
    ⟨mem_smallPolyValues_range_X.1 size, fun x hx ↦ (value x).trans (hP.2 _ (maps x hx))⟩
  rw [← value, hz _ equation]
theorem aeval_eq_zero_of_mem_smallPolysOver {R : Type} [CommRing R] [Algebra ℂ R] {z : ι → R}
    (solves : ∀ P ∈ smallEquations g C, aeval z P = 0) {e : μ → ι} {a} {m : κ → ι} {F}
    (small : F ∈ smallPolysOver g (range a) κ) (fixed : ∀ x ∈ C, x ∘ e = a)
    (zero : ∀ x ∈ C, aeval (x ∘ m) F = 0) (const : z ∘ e = algebraMap ℂ R ∘ a) :
    aeval (z ∘ m) F = 0 := by
  rw [smallPolysOver, union_comm, ← range_comp, ← Sum.elim_range] at small
  obtain ⟨P, hP, rfl⟩ := mem_smallPolyValues_range.1 small
  let Q := rename (Sum.elim m e) P
  have hQ : Q ∈ smallEquations g C := ⟨polySizeLE_rename hP _, fun x hx ↦ by
    rw [aeval_rename, Sum.comp_elim, fixed x hx]
    exact (aeval_sumElim P a _).trans (zero x hx)⟩
  calc _ = aeval (Sum.elim (z ∘ m) (algebraMap ℂ R ∘ a)) P := (aeval_sumElim ..).symm
    _ = aeval z Q := by rw [aeval_rename, Sum.comp_elim, const]
    _ = 0 := solves Q hQ
theorem weightedSMul_mem_spread (cone : ∀ c ≠ 0, MapsTo (weightedSMul d c) C C) :
    ∀ c ≠ 0, MapsTo (weightedSMul d c) (spread g C) (spread g C) := fun c hc z hz P hP ↦ by
  have equation (l) : weightedHomogeneousComponent d l P ∈ smallEquations g C :=
    ⟨hP.1.weightedHomogeneousComponent l, fun x hx ↦
      aeval_weightedSMul_eq_zero_iff.1 (fun c hc ↦ hP.2 _ (cone c hc hx)) l⟩
  exact aeval_weightedSMul_eq_zero_iff.2 (fun l ↦ hz _ (equation l)) c hc
variable [Fintype ι] {m : κ → ι}
theorem isClosed_iUnion_spread {β : Type} (C : β → Set (ι → ℂ)) :
    IsClosed (⋃ b, spread g (C b)) := by
  have few : (range fun b ↦ spread g (C b)).Finite :=
    (finite_setOf_polySizeLE.finite_subsets.image fun E ↦ {z | ∀ P ∈ E, aeval z P = 0}).subset
      (range_subset_iff.2 fun b ↦ ⟨smallEquations g (C b), fun _ ↦ And.left, rfl⟩)
  have closed (b) : IsClosed (spread g (C b)) := by
    simp only [spread, ofPred_forall]
    exact isClosed_biInter fun P _ ↦ isClosed_eq (ComplexPoint.continuous_aeval P) continuous_const
  exact few.isClosed_sUnion (forall_mem_range.2 closed)
open Metric in
theorem exists_norm_le_mul_norm_comp [Fintype μ] [Fintype κ] {β : Type} {C : β → Set (ι → ℂ)}
    {a : μ → ℂ} (finite : ∀ b x, Sum.elim a x ∈ spread g (Sum.elim a '' C b) → x ∘ m = 0 → x = 0)
    (cone : ∀ b, ∀ c ≠ (0 : ℂ), ∀ x ∈ C b, c • x ∈ C b) :
    ∃ M > 0, ∀ᶠ a' in 𝓝 a, ∀ b x,
      Sum.elim a' x ∈ spread g (Sum.elim a '' C b) → ‖x‖ ≤ M * ‖x ∘ m‖ := by
  let S (b) := spread g (Sum.elim a '' C b)
  let K := {((ε, a'), x) : (ℝ × _) × _ | Sum.elim a' x ∈ ⋃ b, S b ∧ ‖x ∘ m‖ ≤ ε}
  have closed : IsClosed K :=
    ((isClosed_iUnion_spread _).preimage
      (Homeomorph.sumArrowHomeomorphProdArrow.symm.continuous.comp
        (continuous_snd.prodMap continuous_id))).and (isClosed_le (by fun_prop) (by fun_prop))
  have misses (x) (hx : x ∈ sphere 0 1) : ((0, a), x) ∉ K := fun ⟨mem, le⟩ ↦
    have ⟨b, mem⟩ := mem_iUnion.1 mem
    ne_of_mem_sphere hx one_ne_zero (finite b x mem (norm_le_zero_iff.1 le))
  have tube : ∀ᶠ q in 𝓝 (0, a), ∀ x ∈ sphere 0 1, (q, x) ∉ K :=
    (isCompact_sphere ..).eventually_forall_of_forall_eventually
      (closed.compl_mem_nhds <| misses · ·)
  obtain ⟨ε, pos, near⟩ := tube.curry_nhds.exists_gt
  have scale (c : ℂ) (a' : μ → ℂ) (x : ι → ℂ) :
      Sum.elim a' (c • x) = weightedSMul (Sum.elim 0 1) c (Sum.elim a' x) :=
    funext (by simp [weightedSMul])
  have smul_mem {c : ℂ} (ne : c ≠ 0) {b a' x} (mem : Sum.elim a' x ∈ S b) :
      Sum.elim a' (c • x) ∈ S b :=
    scale .. ▸ weightedSMul_mem_spread
      (fun c hc ↦ mapsTo_image_iff.2 fun y hy ↦ ⟨_, cone b c hc y hy, scale ..⟩) c ne mem
  refine ⟨ε⁻¹, inv_pos.2 pos, near.mono fun a' off b x mem ↦ ?_⟩
  refine (le_inv_mul_iff₀ pos).2 (le_of_not_gt fun lt ↦ ?_)
  have x_pos : 0 < ‖x‖ := norm_pos_iff.2 fun zero ↦ by simp [zero] at lt
  refine off ((‖x‖⁻¹ : ℂ) • x) (by simp [norm_smul, x_pos.ne'])
    ⟨mem_iUnion_of_mem b (smul_mem (by simp [x_pos.ne']) mem), ?_⟩
  simpa [Pi.smul_comp, norm_smul, field, mul_comm] using lt.le
noncomputable instance : Fintype (smallEquations g C) :=
  (finite_setOf_polySizeLE.subset fun _ ↦ And.left).fintype
variable (g C m) in
noncomputable def equationMap (z : ι → ℂ) : (smallEquations g C → ℂ) × (κ → ℂ) :=
  ((aeval z ·.1), z ∘ m)
omit [Fintype ι] in
@[simp] theorem equationMap_eq {q} : equationMap g C m z = (0, q) ↔ z ∈ spread g C ∧ z ∘ m = q := by
  simp [equationMap, spread, funext_iff (f := fun _ : smallEquations g C ↦ _)]
variable [Fintype κ]
theorem analyticAt_equationMap : AnalyticAt ℂ (equationMap g C m) z :=
  have coord := analyticAt_pi_iff.1 analyticAt_id
  .prod (.pi fun _ ↦ .aeval_mvPolynomial coord _) (.pi (coord <| m ·))
variable (g C m) in
def IsTangentToFibre (z v : ι → ℂ) : Prop :=
  (∀ P ∈ smallEquations g C, derivAlong z v P = 0) ∧ v ∘ m = 0
omit [Fintype κ] in
theorem IsTangentToFibre.derivAlong_eq_zero_of_mem_smallPolysOver
    (tangent : IsTangentToFibre g C m z v) (hz : z ∈ C) {a} {F : MvPolynomial ι ℂ}
    (small : F ∈ smallPolysOver g (range a) ι) (fixed : ∀ x ∈ C, x ∘ m = a)
    (zero : ∀ x ∈ C, aeval x F = 0) : derivAlong z v F = 0 := by
  let x (i) : DualNumber ℂ := (z i, v i)
  obtain ⟨tangent, fixes⟩ := tangent
  have solves (P) (hP : P ∈ smallEquations g C) : aeval x P = 0 :=
    aeval_dualNumber_eq_zero.2 ⟨hP.2 z hz, tangent P hP⟩
  have above : x ∘ m = algebraMap ℂ _ ∘ a :=
    funext fun j ↦ TrivSqZeroExt.ext (congrFun (fixed z hz) j) (congrFun fixes j)
  have root : aeval x F = 0 :=
    aeval_eq_zero_of_mem_smallPolysOver solves (m := id) small fixed zero above
  exact (aeval_dualNumber_eq_zero.1 root).2
theorem fderiv_equationMap_eq_zero :
    fderiv ℂ (equationMap g C m) z v = 0 ↔ IsTangentToFibre g C m z v := by
  have chain : HasFDerivAt (equationMap g C m) _ z :=
    (hasFDerivAt_pi.2 fun _ ↦ hasFDerivAt_aeval _ z).prodMk
      (hasFDerivAt_pi.2 fun j ↦ hasFDerivAt_apply (m j) z)
  have value : fderiv ℂ (equationMap g C m) z v = ((derivAlong z v ·.1), v ∘ m) := by
    ext <;> simp [chain.fderiv]
  simp [value, IsTangentToFibre, funext_iff]
theorem isTangentToFibre_fderiv {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {p : E → ι → ℂ}
    {t q} (hp : DifferentiableAt ℂ p t) (stays : ∀ᶠ x in 𝓝 t, p x ∈ spread g C ∧ p x ∘ m = q) (ξ) :
    IsTangentToFibre g C m (p t) (fderiv ℂ p t ξ) := by
  have constant : equationMap g C m ∘ p =ᶠ[𝓝 t] fun _ ↦ (0, q) :=
    stays.mono fun _ ↦ equationMap_eq.2
  have zero : fderiv ℂ (_ ∘ p) t = 0 := constant.fderiv_eq.trans (fderiv_const_apply _)
  rw [fderiv_comp _ analyticAt_equationMap.differentiableAt hp] at zero
  exact fderiv_equationMap_eq_zero.1 congr($zero ξ)
variable (g C m) in
def UnramifiedOver (z : ι → ℂ) : Prop := ∀ v, IsTangentToFibre g C m z v → v = 0
theorem UnramifiedOver.injective_fderiv (unramified : UnramifiedOver g C m z) :
    Function.Injective (fderiv ℂ (equationMap g C m) z) :=
  (injective_iff_map_eq_zero _).2 fun v zero ↦ unramified v (fderiv_equationMap_eq_zero.1 zero)
theorem UnramifiedOver.exists_injOn (unramified : UnramifiedOver g C m z) :
    ∃ N ∈ 𝓝 z, InjOn (· ∘ m) (N ∩ spread g C) := by
  obtain ⟨N, hN, injOn : InjOn (equationMap g C m) N⟩ :=
    analyticAt_equationMap.exists_injOn unramified.injective_fderiv
  exact ⟨N, hN, fun x hx y hy same ↦ injOn hx.1 hy.1
    ((equationMap_eq.2 ⟨hx.2, same⟩).trans (equationMap_eq.2 ⟨hy.2, rfl⟩).symm)⟩
omit [Fintype κ] in
theorem SameSmallRelations.isTangentToFibre_iff {y w : μ → ℂ}
    (alike : SameSmallRelations (τ (u + 30)) (pairs y w)) (card : Fintype.card ι ≤ τ u)
    (j j' : ι → μ) :
    IsTangentToFibre (τ u) C m (y ∘ j) (y ∘ j') ↔ IsTangentToFibre (τ u) C m (w ∘ j) (w ∘ j') := by
  have fixes : (y ∘ j') ∘ m = 0 ↔ (w ∘ j') ∘ m = 0 :=
    funext_iff.trans ((forall_congr' fun l ↦ alike.eq_zero_iff ⟨_, rfl⟩).trans funext_iff.symm)
  have solves (P) (hP : P ∈ smallEquations (τ u) C) :
      derivAlong (y ∘ j) (y ∘ j') P = 0 ↔ derivAlong (w ∘ j) (w ∘ j') P = 0 :=
    (alike.mono (by (focus (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)))) le_rfl).derivAlong_eq_zero_iff card hP.1 (⟨j ·, rfl⟩) (⟨j' ·, rfl⟩)
  exact and_congr (forall₂_congr solves) fixes
end Size
end

-- Lib.Hermitian.BoundedDomain.Growth
section
open Asymptotics Matrix Filter
namespace HermitianDatum
variable {n : ℕ} (D : HermitianDatum n)
def moderateGrowth : Subalgebra ℂ ((Fin n → ℝ) → ℂ) where
  carrier := {f | D.IsHolomorphic f ∧ IsPolyBounded (𝓟 D.domain) f id}
  mul_mem' := fun ⟨hf, growth⟩ ⟨hg, growth'⟩ => ⟨hf.mul hg, growth.mul growth'⟩; add_mem' := fun ⟨hf, growth⟩ ⟨hg, growth'⟩ => ⟨hf.add hg, growth.add growth'⟩
  algebraMap_mem' a := ⟨ChartedSet.isHolomorphic_const a, isPolyBounded_const a⟩
variable {D} {f f' : (Fin n → ℝ) → ℂ} {a : ℕ}
theorem mem_moderateGrowth_of_eqOn (hf : f ∈ D.moderateGrowth) (eq : Set.EqOn f' f D.domain) :
    f' ∈ D.moderateGrowth :=
  ⟨hf.1.congr eq.symm, hf.2.congr eq.symm⟩
theorem IsMorphism.comp_mem_moderateGrowth {m : ℕ} {D' : HermitianDatum m}
    {α : Matrix (Fin m) (Fin n) ℝ}
    (hα : D.IsMorphism D' α) {f : (Fin m → ℝ) → ℂ} (hf : f ∈ D'.moderateGrowth) :
    f ∘ α.mulVec ∈ D.moderateGrowth :=
  ⟨hf.1.comp_mulVec hα, hf.2.comp_tendsto hα.mapsTo.tendsto α.mulVecLin.isPolyBounded⟩
variable (D) in
def growthLE (a : ℕ) : Submodule ℂ ((Fin n → ℝ) → ℂ) where
  carrier := {f | D.IsHolomorphic f ∧ f =O[𝓟 D.domain] fun y ↦ (1 + ‖y‖) ^ a}; add_mem' := fun ⟨hf, growth⟩ ⟨hg, growth'⟩ ↦ ⟨hf.add hg, growth.add growth'⟩
  zero_mem' := ⟨ChartedSet.isHolomorphic_const 0, isBigO_zero ..⟩
  smul_mem' c _ := fun ⟨hf, growth⟩ ↦
    ⟨(ChartedSet.isHolomorphic_const c).mul hf, growth.const_smul_left c⟩
instance : SetLike.GradedMonoid D.growthLE where
  one_mem := ⟨ChartedSet.isHolomorphic_const 1, .of_norm_le (by simp)⟩
  mul_mem _ _ _ _ hf hg := ⟨hf.1.mul hg.1, by simpa only [pow_add] using! hf.2.mul hg.2⟩
theorem mem_growthLE_of_le (hf : D.IsHolomorphic f) (C : ℝ)
    (le : ∀ y ∈ D.domain, ‖f y‖ ≤ C * (1 + ‖y‖) ^ a) : f ∈ D.growthLE a :=
  ⟨hf, .of_bound C (by simpa [abs_of_nonneg, add_nonneg])⟩
theorem exists_nonneg_norm_le_of_mem_growthLE (hf : f ∈ D.growthLE a) :
    ∃ C ≥ 0, ∀ y ∈ D.domain, ‖f y‖ ≤ C * (1 + ‖y‖) ^ a := by
  simpa [isBigOWith_principal, abs_of_nonneg, add_nonneg] using hf.2.exists_nonneg
theorem growthLE_mono : Monotone D.growthLE := fun _ _ le _ hf ↦
  ⟨hf.1, hf.2.trans (.pow_of_le_right (.of_forall (by simp)) le)⟩
theorem mem_moderateGrowth_iff_exists_growthLE : f ∈ D.moderateGrowth ↔ ∃ a, f ∈ D.growthLE a :=
  exists_and_left.symm
theorem mem_moderateGrowth_of_mem_growthLE (hf : f ∈ D.growthLE a) : f ∈ D.moderateGrowth :=
  mem_moderateGrowth_iff_exists_growthLE.2 ⟨a, hf⟩
theorem mem_growthLE_of_eqOn (hf : f ∈ D.growthLE a) (eq : Set.EqOn f f' D.domain) :
    f' ∈ D.growthLE a :=
  ⟨hf.1.congr eq, hf.2.congr' eq .rfl⟩
theorem IsMorphism.comp_mem_growthLE {n'} {D' : HermitianDatum n'}
    {α : Matrix (Fin n') (Fin n) ℝ} (hα : D.IsMorphism D' α) {a f} (hf : f ∈ D'.growthLE a) :
    f ∘ α.mulVec ∈ D.growthLE a := by
  have linear : (fun y ↦ 1 + ‖α *ᵥ y‖) =O[𝓟 D.domain] fun y ↦ 1 + ‖y‖ := by
    simpa using (isBigO_refl (fun _ ↦ (1 : ℝ)) _).add_add
      (α.mulVecLin.toContinuousLinearMap.isBigO_id _).norm_norm
  exact ⟨hf.1.comp_mulVec hα, (hf.2.comp_tendsto hα.mapsTo.tendsto).trans (linear.pow a)⟩
theorem Chart.comp_coord_mem_growthLE (c : D.Chart) {A : (Fin D.dim → ℂ) → ℂ}
    (hA : AnalyticOnNhd ℂ A Set.univ) : A ∘ c.coord ∈ D.growthLE 0 := by
  obtain ⟨C, bound⟩ := c.isBounded_target.isCompact_closure.exists_bound_of_continuousOn
    hA.continuous.continuousOn
  exact mem_growthLE_of_le (c.isHolomorphic_comp_coord (hA.mono (Set.subset_univ _))) C
    fun y hy ↦ by simpa using bound _ (subset_closure (c.coord_mem hy))
theorem comp_harishChandraCoord_mem_growthLE {F : (Fin n → ℂ) → ℂ} (hF : ∀ Z, AnalyticAt ℂ F Z) :
    F ∘ D.harishChandraCoord D.base ∈ D.growthLE 0 := by
  let c := D.fixedChart
  refine mem_growthLE_of_eqOn (c.comp_coord_mem_growthLE (A := F ∘ c.basis.mulVec) fun v _ ↦ ?_)
    fun y hy ↦ by simp [c.basis_mulVec_harishChandraCoord hy]
  exact (hF _).comp (c.basis.mulVecLin.toContinuousLinearMap.analyticAt v)
theorem Chart.coord_mem_growthLE (c : D.Chart) (i : Fin D.dim) : (c.coord · i) ∈ D.growthLE 0 :=
  c.comp_coord_mem_growthLE (A := (· i)) fun _ _ ↦ analyticAt_pi_iff.1 analyticAt_id i
end HermitianDatum
end

-- Lib.Hermitian.Slice.Basic
section
open Matrix
namespace HermitianDatum
variable {n : ℕ} {D : HermitianDatum n} {U V : Submodule ℚ (Fin n → ℚ)} {y : Fin n → ℝ}
theorem IsNormalisedSubalgebra.slice_subset_of_lie_mem (hU : D.IsNormalisedSubalgebra U y)
    (hV : D.IsNormalisedSubalgebra V y) (le : ∀ b ∈ U.realSpan, ⁅y, b⁆ ∈ V.realSpan) :
    D.slice U y ⊆ D.slice V y := by
  simp only [← slice_periodDomain, ← isNormalisedSubalgebra_periodDomain_iff] at hU hV ⊢
  exact hU.slice_subset_of_lie_mem hV (hodgeCocharacter_lie_mem_iff.2 le)
theorem sliceDim_top : D.sliceDim ⊤ = D.dim := by
  rw [(isNormalisedSubalgebra_top base_mem_domain).sliceDim_eq, Submodule.complexSpan,
    Submodule.piBaseChange_top, top_inf_eq, finrank_pMinus base_mem_domain]
end HermitianDatum
end

-- Lib.LFunction.Dedekind.Completed
section
open Complex MeasureTheory NumberField.ArakelovClassGroup Set
theorem integrable_posPart_mul_exp_and_integral_eq {s : ℂ} (hs : 1 < s.re) :
    let P (t : ℝ) := ((Real.exp (-t) - 1)⁺ : ℝ) * exp (s * t)
    Integrable P ∧ ∫ t, P t = 1 / (s * (s - 1)) := by
  intro P
  have pos : 0 < s.re ∧ 0 < (s - 1).re := ⟨one_pos.trans hs, by simpa⟩
  have P_eq : P = (Iic 0).indicator fun t : ℝ => exp ((s - 1) * t) - exp (s * t) := by
    ext t
    obtain le | lt := le_or_gt t 0
    · simp [P, le, sub_mul, exp_sub, exp_neg, field]
    · simp [P, lt, lt.le]
  have first := integrableOn_exp_mul_complex_Iic pos.2 0
  have second := integrableOn_exp_mul_complex_Iic pos.1 0
  rw [P_eq]
  refine ⟨(first.sub second).integrable_indicator measurableSet_Iic, ?_⟩
  calc _ = 1 / (s - 1) - 1 / s := by
        rw [integral_indicator measurableSet_Iic, integral_sub first second]
        simp [integral_exp_mul_complex_Iic, pos, -sub_re]
    _ = _ := by field [ne_zero_of_re_pos pos.1, ne_zero_of_re_pos pos.2]
namespace NumberField
variable {F : Type*} [Field F] [NumberField F] (D : ArakelovClassGroup F)
noncomputable def truncatedTheta : ℝ := min (theta D) (dualTheta D)
theorem truncatedTheta_canonical_sub :
    truncatedTheta (canonical F - D) = Real.exp D.logCovolume * truncatedTheta D := by
  simp [truncatedTheta, dualTheta, mul_min_of_nonneg, Real.exp_nonneg, Real.exp_neg, min_comm]
theorem truncatedTheta_mul_exp_one_sub (s : ℂ) : truncatedTheta D * exp ((1 - s) * D.logCovolume) =
    truncatedTheta (canonical F - D) * exp (s * (canonical F - D).logCovolume) := by
  simp [truncatedTheta_canonical_sub, sub_mul, exp_sub, exp_neg, field]
theorem truncatedTheta_eq :
    truncatedTheta D = theta D - (Real.exp (-D.logCovolume) - 1)⁺ := by
  have reflected : dualTheta D = theta D - (Real.exp (-D.logCovolume) - 1) := by
    linarith [theta_add_one D]
  rw [truncatedTheta, reflected, posPart_def, sub_sup, sub_zero, min_comm]
variable (F)
noncomputable def completedDedekindZeta₀ (s : ℂ) : ℂ :=
  ∫ D, truncatedTheta D * exp (s * D.logCovolume) ∂haar F
theorem completedDedekindZeta₀_one_sub (s : ℂ) :
    completedDedekindZeta₀ F (1 - s) = completedDedekindZeta₀ F s := by
  simp only [completedDedekindZeta₀, truncatedTheta_mul_exp_one_sub]
  exact integral_sub_left_eq_self (fun D => truncatedTheta D * exp (s * D.logCovolume)) ..
theorem completedDedekindZeta₀_eq {s : ℂ} (hs : 1 < s.re) :
    Integrable (fun D => truncatedTheta D * exp (s * D.logCovolume)) (haar F) ∧
      completedDedekindZeta₀ F s =
        dedekindGammaFactor F s * dedekindZeta F s - volumeDegreeZero F / (s * (s - 1)) := by
  let P (t : ℝ) := ((Real.exp (-t) - 1)⁺ : ℝ) * exp (s * t)
  obtain ⟨on_line : Integrable P volume, line : ∫ t, P t = 1 / (s * (s - 1))⟩ :=
    integrable_posPart_mul_exp_and_integral_eq hs
  have polar : Integrable P ((haar F).map logCovolume) :=
    map_logCovolume_haar F ▸ on_line.smul_measure_nnreal
  have poles : ∫ D, P D.logCovolume ∂haar F = volumeDegreeZero F / (s * (s - 1)) := by
    rw [← integral_map (measurable_logCovolume (K := F)).aemeasurable polar.1, map_logCovolume_haar, integral_smul_nnreal_measure,
      line, NNReal.smul_def, real_smul, mul_one_div]
  obtain ⟨integrable, hecke⟩ := hecke_integral_formula F hs
  replace polar := polar.comp_measurable measurable_logCovolume
  have integrand (D : ArakelovClassGroup F) : truncatedTheta D * exp (s * D.logCovolume) =
      theta D * exp (s * D.logCovolume) - P D.logCovolume := by
    rw [truncatedTheta_eq, ofReal_sub, sub_mul]
  simp only [completedDedekindZeta₀, integrand, ← hecke, ← poles]
  exact ⟨integrable.sub polar, integral_sub integrable polar⟩
theorem integrable_truncatedTheta_mul_exp_one_sub {s : ℂ} (hs : 1 < s.re) :
    Integrable (fun D => truncatedTheta D * exp ((1 - s) * D.logCovolume)) (haar F) := by
  simp only [truncatedTheta_mul_exp_one_sub]
  exact (completedDedekindZeta₀_eq F hs).1.comp_sub_left (canonical F)
noncomputable def dedekindXi (s : ℂ) : ℂ :=
  s * (s - 1) * completedDedekindZeta₀ F s + volumeDegreeZero F
theorem differentiable_dedekindXi : Differentiable ℂ (dedekindXi F) := by
  have entire : Differentiable ℂ (completedDedekindZeta₀ F) :=
    differentiable_integral_mul_exp measurable_logCovolume
      (fun _ hs => (completedDedekindZeta₀_eq F hs).1)
      fun _ => integrable_truncatedTheta_mul_exp_one_sub F
  exact (Differentiable.mul (by fun_prop) entire).add_const _
theorem dedekindXi_eq {s : ℂ} (hs : 1 < s.re) :
    dedekindXi F s = s * (s - 1) * (dedekindGammaFactor F s * dedekindZeta F s) := by
  rw [dedekindXi, (completedDedekindZeta₀_eq F hs).2]
  field [ne_zero_of_one_lt_re hs, sub_one_ne_zero_of_one_lt_re hs]
theorem dedekindXi_one_sub (s : ℂ) : dedekindXi F (1 - s) = dedekindXi F s := by
  simp only [dedekindXi, completedDedekindZeta₀_one_sub]
  ring
theorem norm_completedDedekindZeta₀_le {b : ℝ} (hb : 1 < b) {s : ℂ} (hs : s.re ∈ Icc (1 - b) b) :
    ‖completedDedekindZeta₀ F s‖ ≤ (completedDedekindZeta₀ F b).re := by
  have ends : ‖completedDedekindZeta₀ F s‖ ≤
      max (completedDedekindZeta₀ F (1 - b : ℝ)).re (completedDedekindZeta₀ F b).re :=
    norm_integral_mul_exp_le (fun D => le_min (theta_nonneg D) (dualTheta_nonneg D))
      (by simpa using integrable_truncatedTheta_mul_exp_one_sub F (s := b) hb)
      (completedDedekindZeta₀_eq F hb).1 hs
  simpa [completedDedekindZeta₀_one_sub] using ends
theorem norm_dedekindXi_sub_le {s : ℂ} {r : ℝ} (hs : ‖s - 1‖ ≤ r) (hr : r ≤ 3) :
    ‖dedekindXi F s - dedekindXi F 1‖ ≤
      (r + 1) * r / 12 * (‖dedekindXi F 4‖ - ‖dedekindXi F 1‖) := by
  let E := completedDedekindZeta₀ F
  have near : |s.re - 1| ≤ r := by simpa using (abs_re_le_norm _).trans hs
  have bound : ‖E s‖ ≤ (E 4).re := norm_completedDedekindZeta₀_le F (b := 4) (by simp) (by grind)
  have at_four : 12 * (E 4).re + volumeDegreeZero F ≤ ‖dedekindXi F 4‖ :=
    le_of_eq_of_le (by norm_num [dedekindXi, E]) (re_le_norm _)
  have factor : ‖s‖ ≤ r + 1 := by grw [norm_le_norm_sub_add s 1, hs, norm_one]
  calc _ = ‖s * (s - 1) * E s‖ := by simp [dedekindXi, E]
    _ ≤ (r + 1) * r * (E 4).re := norm_mul_le_of_le (norm_mul_le_of_le factor hs) bound
    _ ≤ _ := by
        have nonneg := (norm_nonneg _).trans hs
        grw [← at_four]
        simp [dedekindXi, field]
end NumberField
end
