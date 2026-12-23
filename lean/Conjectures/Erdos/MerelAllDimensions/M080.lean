import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M079

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- Lib.Elimination.Specialization.SmallPartner
section
open Set FunctionField
namespace Size
variable {K K' ι : Type*} [Field K] [Field K'] {σ : GrowthScale} {s t : ℕ}
  {O : ValuationSubring K} {O' : ValuationSubring K'} {G : Set (K × K')}
variable (σ G) in
structure SameSmallRelationsAt (t : ℕ) : Prop where
  absorbs : σ.Absorbs id
  finite : G.Finite
  sameSmallRelations : SameSmallRelations (σ t) G
variable (σ G) in
theorem sameSmallRelationsAt_iff (t : ℕ) :
    SameSmallRelationsAt σ G t ↔
    (σ.Absorbs id) ∧
    (G.Finite) ∧
    (SameSmallRelations (σ t) G) := by
  constructor
  · rintro ⟨hf0, hf1, hf2⟩
    exact ⟨hf0, hf1, hf2⟩
  · rintro ⟨hf0, hf1, hf2⟩
    exact ⟨hf0, hf1, hf2⟩
theorem SameSmallRelationsAt.mono {H u} (h : SameSmallRelationsAt σ H u) (sub : G ⊆ H)
    (le : t ≤ u) :
    SameSmallRelationsAt σ G t :=
  ⟨h.absorbs, h.finite.subset sub, h.sameSmallRelations.mono (σ.mono le) sub⟩
theorem SameSmallRelationsAt.of_le {u} (h : SameSmallRelationsAt σ G u) (le : t ≤ u) :
    SameSmallRelationsAt σ G t :=
  h.mono subset_rfl le
variable (σ t O O' G) in
structure PreservesIntegrality : Prop extends SameSmallRelationsAt σ G t where
  mem : ∀ x ∈ smallFractions (σ t) G, x.1 ∈ O → x.2 ∈ O'
theorem PreservesIntegrality.of_level_le (h : PreservesIntegrality σ t O O' G) (le : s ≤ t) :
    PreservesIntegrality σ s O O' G :=
  ⟨h.of_le le, fun x hx ↦ h.mem x (mem_smallFractions_of_le hx le)⟩
theorem preservesIntegrality_pairs {A : Type*} [CommRing A] (φ : A →+* K) (ψ : A →+* K') [Finite ι]
    (y : ι → A) (hσ : σ.Absorbs id)
    (mem : ∀ e ∈ smallFractions (σ t) (range y), φ e ∈ O → ψ e ∈ O')
    (unit : ∀ a ∈ smallPolyValues (σ t) (range y), a ≠ 0 → IsUnit a := by simp) :
    PreservesIntegrality σ t O O' (pairs (φ ∘ y) (ψ ∘ y)) := by
  rw [show pairs (φ ∘ y) (ψ ∘ y) = φ.prod ψ '' range y from range_comp (φ.prod ψ) y]
  exact ⟨⟨hσ, (finite_range y).image _, sameSmallRelations_image_of_isUnit φ ψ unit⟩,
    image_smallFractions (φ.prod ψ) unit ▸ forall_mem_image.2 mem⟩
variable [IsAlgClosed K] [Fintype ι]
section Extension
variable [IsAlgClosed K']
open Pointwise in
theorem SameSmallRelationsAt.exists_union_pairs_valuation_le
    (alike : SameSmallRelationsAt σ G (t + 11))
    (card : Fintype.card ι ≤ σ t) {V : Set (K × K')} (hV : V.Finite) (ne : ∀ u ∈ V, u.2 ≠ 0)
    (obeys : ∀ x ∈ Size.smallFractions (σ (t + 11)) G, ∀ k ≤ σ (t + 11), ∀ u ∈ V ^ k,
      O.valuation x.1 ≤ O.valuation u.1 → O'.valuation x.2 ≤ O'.valuation u.2)
    (le : t + 10 ≤ s) (few : G.ncard + Fintype.card ι ≤ σ s) (z : ι → K) :
    ∃ z', range z' ⊆ smallPolyRoots (σ (s + 21)) (Prod.snd '' (G ∪ V)) ∧
      PreservesIntegrality σ t O O' (G ∪ pairs z z') ∧
        ∀ i, ∀ u ∈ V, O.valuation (z i) ≤ O.valuation u.1 → O'.valuation (z' i) ≤ O'.valuation u.2 := by
  let ℬ : PartnerBounds K K' O.ValueGroup O'.ValueGroup (σ (s + 11)) :=
    { abs := O.valuation, abs' := O'.valuation, bounds := V, tolerance := 1, finite := hV, ne_zero := ne
      one_le := le_rfl
      τ := 1, τ' := 1, add_le := (by simp), add_le' := (by simp), pow_mem := by simp }
  have start : ℬ.IsObeyedBy (σ (t + 11)) G := ⟨alike.sameSmallRelations, by simpa [ℬ] using obeys⟩
  obtain ⟨z', extended : ℬ.IsObeyedBy (σ t) (G ∪ pairs z z'), roots⟩ :=
    start.exists_union_pairs alike.absorbs alike.finite card le few z
  have keeps : ∀ x ∈ Size.smallFractions (σ t) (G ∪ pairs z z'),
      ∀ k ≤ σ t, ∀ u ∈ V ^ k, O.valuation x.1 ≤ O.valuation u.1 → O'.valuation x.2 ≤ O'.valuation u.2 := by
    simpa [ℬ] using extended.le
  refine ⟨z', roots, ?_, fun i u hu ↦ ?_⟩
  ·
    exact {
      absorbs := alike.absorbs
      finite := alike.finite.union (finite_range _)
      sameSmallRelations := extended.sameSmallRelations
      mem x hx := by simpa using keeps x hx 0 zero_le 1 }
  ·
    have member : (z i, z' i) ∈ Size.smallFractions (σ t) (G ∪ pairs z z') :=
      mem_smallFractions_of_mem_smallPolyValues (mem_smallPolyValues_of_mem (.inr ⟨i, rfl⟩))
    exact keeps _ member 1 (σ.one_le t) u (by simpa)
theorem PreservesIntegrality.exists_union_pairs (h : PreservesIntegrality σ (t + 11) O O' G)
    (card : Fintype.card ι ≤ σ t) (z : ι → K) :
    ∃ z', PreservesIntegrality σ t O O' (G ∪ pairs z z') := by
  let s := t + 10 + (G.ncard + Fintype.card ι)
  have few : G.ncard + Fintype.card ι ≤ σ s := le_add_self.trans σ.strictMono.le_apply
  obtain ⟨z', -, keeps, -⟩ := h.exists_union_pairs_valuation_le card (V := {1})
    (finite_singleton 1) (ne := by simp) (obeys := fun x hx _ _ ↦ by simpa using h.mem x hx)
    le_self_add few z
  exact ⟨z', keeps⟩
end Extension
section Constants
variable (hσ : σ.Absorbs id) {S : Set K} (hS : S.Finite) (card : S.ncard + Fintype.card ι ≤ σ s)
include hσ hS card
theorem exists_preservesIntegrality_valuation_le [IsAlgClosed K'] (ψ : K →+* K') {a : K} {b : K'}
    (ne : b ≠ 0) (fits : ∀ e ∈ smallFractions (σ (s + 11)) S, ∀ k ≤ σ (s + 11),
      O.valuation e ≤ O.valuation a ^ k → O'.valuation (ψ e) ≤ O'.valuation b ^ k) (z : ι → K) :
    ∃ z', range z' ⊆ smallPolyRoots (σ (s + 31)) (insert b (ψ '' S)) ∧
      PreservesIntegrality σ s O O' (graphOn ψ S ∪ pairs z z') ∧
        ∀ i, O.valuation (z i) ≤ O.valuation a → O'.valuation (z' i) ≤ O'.valuation b := by
  have alike : SameSmallRelationsAt σ (graphOn ψ S) (s + 11) :=
    ⟨hσ, hS.image _, sameSmallRelations_graph_of_injective ψ.injective S⟩
  have obeys : ∀ x ∈ smallFractions (σ (s + 11)) (graphOn ψ S), ∀ k ≤ σ (s + 11),
      O.valuation x.1 ≤ O.valuation a ^ k → O'.valuation x.2 ≤ O'.valuation b ^ k := fun x hx ↦ by
    obtain ⟨e, he, rfl⟩ := (image_smallFractions ((RingHom.id K).prod ψ)).ge hx
    exact fits e he
  have few : (graphOn ψ S).ncard + Fintype.card ι ≤ σ (s + 10) := by
    rw [ncard_graphOn]
    (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
  have constants : Prod.snd '' (graphOn ψ S ∪ {(a, b)}) = insert b (ψ '' S) := by
    simp [image_insert_eq]
  simpa only [constants, forall_mem_singleton] using alike.exists_union_pairs_valuation_le
    (by omega) (finite_singleton (a, b)) (by simpa) (by simpa using obeys) le_rfl few z
variable (O) in
theorem exists_preservesIntegrality_smallPolyRoots (z : ι → K) :
    ∃ z', range z' ⊆ smallPolyRoots (σ (s + 42)) S ∧
      PreservesIntegrality σ s O O (graphOn id S ∪ pairs z z') := by
  obtain ⟨z', small, keeps, -⟩ := exists_preservesIntegrality_valuation_le (O := O) (O' := O)
    hσ hS card (.id K) (a := 1) one_ne_zero (fun _ _ _ _ ↦ id) z
  replace small : range z' ⊆ smallPolyRoots (σ (s + 31)) (insert 1 S) := by simpa using small
  have root (y) (hy : y ∈ range z') : y ∈ smallPolyRoots (σ (s + 31 + 10)) S :=
    mem_smallPolyRoots_insert_trans (small hy) one_mem_smallPolyRoots
  exact ⟨z', fun y hy ↦ mem_smallPolyRoots_of_le (root y hy) (by omega), keeps⟩
end Constants
variable (O) in
theorem exists_mem_smallPolyRoots_valuation_le {S : Set K} (hS : S.Finite) (a : K) :
    ∃ b ∈ smallPolyRoots (σ (s + 1)) S, O.valuation b ≤ O.valuation a ∧
      ∀ e ∈ smallFractions (σ s) S, ∀ k ≤ σ s, O.valuation e ≤ O.valuation a ^ k → O.valuation e ≤ O.valuation b ^ k := by
  obtain ⟨b, ⟨small, b_le⟩, largest⟩ :=
    exists_max_image {y ∈ smallPolyRoots (σ (s + 1)) S | O.valuation y ≤ O.valuation a}
    O.valuation ((finite_smallPolyRoots hS).sep _) ⟨0, zero_mem_smallPolyRoots, by simp⟩
  refine ⟨b, small, b_le, fun e he k hk le ↦ ?_⟩
  obtain rfl | pos := k.eq_zero_or_pos
  · simpa using le
  obtain ⟨y, rfl⟩ := IsAlgClosed.exists_pow_nat_eq e pos
  obtain ⟨_, hp, q, hq, unit, rfl⟩ := he
  have root : y ∈ smallPolyRoots (σ (s + 1)) S :=
    mem_smallPolyRoots_of_mul_pow_mem k hq unit.ne_zero hp (by (focus (with_reducible apply GrowthScale.add_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
  simp only [map_pow, pow_le_pow_iff_left₀ zero_le zero_le pos.ne'] at le ⊢
  exact largest y ⟨root, le⟩
end Size
end

-- Lib.Elimination.Specialization.Partner
section
open Set
namespace Size
variable {K K' ι : Type*} [Field K] [Field K'] [Fintype ι] {σ : GrowthScale} {G : Set (K × K')}
    {s t : ℕ}
namespace SameSmallRelationsAt
theorem swap (h : SameSmallRelationsAt σ G t) : SameSmallRelationsAt σ (Prod.swap ⁻¹' G) t :=
  image_swap_eq_preimage_swap ▸ ⟨h.absorbs, h.finite.image _, h.sameSmallRelations.swap⟩
theorem image_prodMap_iff {L L' : Type*} [Field L] [Field L'] (φ : K →+* L) (ψ : K' →+* L') :
    SameSmallRelationsAt σ (Prod.map φ ψ '' G) t ↔ SameSmallRelationsAt σ G t := by
  simp only [sameSmallRelationsAt_iff, finite_image_iff (φ.injective.prodMap ψ.injective).injOn,
    sameSmallRelations_image_prodMap_iff φ.injective ψ.injective]
theorem factorial_ne_zero (h : SameSmallRelationsAt σ G t) {m : ℕ} (m_le : m ≤ σ s)
    (ne : (m.factorial : K) ≠ 0) (le : s + 2 ≤ t := by omega) : (m.factorial : K') ≠ 0 :=
  have small : m.factorial ≤ σ (s + 2) := σ.factorial_le (h.absorbs.le_dim_succ_of_le_size m_le)
  ((h.of_le le).sameSmallRelations _ (natCast_mem_smallPolyValues small)).ne.1 ne
theorem exists_union_pairs [IsAlgClosed K'] (h : SameSmallRelationsAt σ G (t + 11))
    (card : Fintype.card ι ≤ σ t) (z : ι → K) :
    ∃ z', SameSmallRelationsAt σ (G ∪ pairs z z') t := by
  let j := algebraMap K (AlgebraicClosure K)
  have trivial : PreservesIntegrality σ (t + 11) ⊤ ⊤ _ :=
    ⟨(image_prodMap_iff j (.id K')).2 h, fun _ _ ↦ id⟩
  obtain ⟨z', alike, -⟩ := trivial.exists_union_pairs card (j ∘ z)
  refine ⟨z', (image_prodMap_iff j (.id K')).1 ?_⟩
  simpa only [image_union, pairs, ← range_comp] using! alike
theorem exists_union_pairs_left [IsAlgClosed K] (h : SameSmallRelationsAt σ G (t + 11))
    (card : Fintype.card ι ≤ σ t) (z' : ι → K') :
    ∃ z, SameSmallRelationsAt σ (G ∪ pairs z z') t := by
  obtain ⟨z, alike⟩ := h.swap.exists_union_pairs card z'
  use z
  simpa [← image_swap_eq_preimage_swap, swap_image_pairs, image_image] using alike.swap
open MvPolynomial in
theorem exists_algebraicIndependent_aeval_eq_zero_iff {L κ : Type*} [Field L] [Algebra K' L]
    [Finite κ] (h : SameSmallRelationsAt σ G (t + 11)) (card : Fintype.card ι ≤ σ t) {y : ι → L}
    {e : κ → ι} (free : AlgebraicIndependent K' (y <| e ·)) :
    ∃ w : ι → AlgebraicClosure (FractionRing (MvPolynomial κ K)),
      AlgebraicIndependent K (w <| e ·) ∧ ∀ P ∈ smallPolysOver (σ t) G ι,
        aeval w (map (.fst K K') P) = 0 ↔ aeval y (map (.snd K K') P) = 0 := by
  let Ω := AlgebraicClosure (FractionRing (MvPolynomial κ K))
  obtain ⟨u, free'⟩ : ∃ u : κ → Ω, AlgebraicIndependent K u :=
    ⟨_, algebraicIndependent_X_algebraicClosure κ K⟩
  let G' := Prod.map (algebraMap K Ω) (algebraMap K' L) '' G
  have extended : SameSmallRelationsAt σ (G' ∪ pairs u (y <| e ·)) (t + 11) :=
    ⟨h.absorbs, (h.finite.image _).union (finite_range _),
      sameSmallRelations_image_algebraMap_union_pairs.2 fun P hP ↦ by
        rw [map_eq_zero_iff _ free, map_eq_zero_iff _ free',
          h.sameSmallRelations.map_eq_zero_iff hP]⟩
  obtain ⟨w, -, -, alike : SameSmallRelations (σ t) (G' ∪ pairs u (y <| e ·) ∪ pairs w y)⟩ :=
    extended.exists_union_pairs_left card y
  have value (j) : w (e j) = u j :=
    (alike.eq_iff_eq (.inr ⟨e j, rfl⟩) (.inl (.inr ⟨j, rfl⟩))).2 rfl
  exact ⟨w, by simpa only [value], sameSmallRelations_image_algebraMap_union_pairs.1
    (alike.mono le_rfl (union_subset_union_left _ subset_union_left))⟩
theorem exists_small_polynomial_of_totalDegree_le [IsAlgClosed K] {κ : Type*} [Fintype κ]
    (h : SameSmallRelationsAt σ G (t + 11)) (card : Fintype.card ι ≤ σ s)
    {F : κ → MvPolynomial ι K'}
    (deg : ∀ j, (F j).totalDegree ≤ σ s) (few : Fintype.card κ ≤ σ s) (le : s + 9 ≤ t := by omega) :
    ∃ H ⊇ G, SameSmallRelationsAt σ H t ∧
      ∀ j, ∃ P ∈ smallPolysOver (σ (s + 2)) H ι, P.map (RingHom.snd K K') = F j := by
  have small (j) : F j ∈ smallPolysOver (σ (s + 2)) univ ι :=
    mem_smallPolysOver_univ card (deg j)
  obtain ⟨T, -, short, mem⟩ := exists_finset_forall_mem_smallPolyValues small
  replace short : T.card ≤ σ (s + 7) := short.trans (by (focus have := (h.absorbs); open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.mul_le); simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.mul_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.Absorbs.le_dim_succ_of_le_size ‹_›); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)))))
  obtain ⟨c, alike : SameSmallRelationsAt σ (G ∪ pairs c ((↑) : T → K')) t⟩ :=
    h.exists_union_pairs_left (by (focus open Size in ((try unfold smallPolysOver at *); simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))) ((↑) : T → K')
  exact ⟨_, subset_union_left, alike, fun j ↦ (image_map_smallPolysOver (.snd K K')).ge
    (smallPolysOver_mono le_rfl (by simp [image_union]) (mem j))⟩
end SameSmallRelationsAt
end Size
end

-- Lib.Elimination.Polynomial.Factor
section
open MvPolynomial Set
namespace Size
variable {K K' τ : Type*} [Field K] [Field K'] {σ : GrowthScale} {s g : ℕ}
theorem SameSmallRelations.isUnit_map_iff {S : Set (K × K')} {G : MvPolynomial τ (K × K')}
    (h : SameSmallRelations g S) (hG : G ∈ smallPolysOver g S τ) :
    IsUnit (map (RingHom.fst K K') G) ↔ IsUnit (map (RingHom.snd K K') G) := by
  simp only [isUnit_iff_totalDegree_of_isReduced, isUnit_iff_ne_zero, ← mem_support_iff,
    totalDegree, h.support_map_eq hG]
theorem SameSmallRelationsAt.irreducible_map_snd {S : Set (K × K')} [Fintype τ] [IsAlgClosed K]
    {t : ℕ} (h : SameSmallRelationsAt σ S t) (card : Fintype.card τ ≤ σ s)
    {G : MvPolynomial τ (K × K')} (hG : G ∈ smallPolysOver (σ s) S τ)
    (irreducible : Irreducible (map (RingHom.fst K K') G)) (le : s + 20 ≤ t := by omega) :
    Irreducible (map (RingHom.snd K K') G) := by
  replace h := h.of_le le
  have low : SameSmallRelations (σ s) S := (h.of_le le_self_add).sameSmallRelations
  refine ⟨(low.isUnit_map_iff hG).not.1 irreducible.not_isUnit, fun B D factors ↦ ?_⟩
  have ne_zero : map (.snd K K') G ≠ 0 := (low.map_eq_zero_iff hG).not.1 irreducible.ne_zero
  have deg (i) : (![B, D] i).totalDegree ≤ σ s :=
    calc (![B, D] i).totalDegree ≤ (map (.snd K K') G).totalDegree :=
          totalDegree_le_of_dvd_of_isDomain (by fin_cases i <;> simp [factors]) ne_zero
      _ ≤ G.totalDegree := totalDegree_map_le ..
      _ ≤ σ s := totalDegree_le_of_mem_smallPolysOver hG
  obtain ⟨S', subset, ⟨-, -, alike⟩, lift⟩ :=
    h.exists_small_polynomial_of_totalDegree_le card deg (σ.two_le s)
  choose H hH snd_H using lift
  have small : G - H 0 * H 1 ∈ smallPolysOver (σ (s + 9)) S' τ := by
    (focus have := (smallPolysOver_mono le_rfl subset hG); open Size in ((try unfold smallPolysOver at *); (with_reducible apply sub_mem_smallPolyValues); (with_reducible apply mem_smallPolyValues_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply mul_mem_smallPolyValues); (with_reducible apply mem_smallPolyValues_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply mem_smallPolyValues_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
  have zero : map (.snd K K') (G - H 0 * H 1) = 0 := by simp [snd_H, factors]
  have copy : map (.fst K K') G = map (.fst K K') (H 0) * map (.fst K K') (H 1) := by
    simpa [sub_eq_zero] using (alike.map_eq_zero_iff small).2 zero
  have unit (i) : IsUnit (map (.fst K K') (H i)) ↔ IsUnit (![B, D] i) :=
    snd_H i ▸ alike.isUnit_map_iff (mem_smallPolyValues_of_le (hH i) (by omega))
  exact (irreducible.isUnit_or_isUnit copy).imp (unit 0).1 (unit 1).1
end Size
end

-- Lib.Elimination.Derivation.Tangent
alias Up0279_funext_iff := funext_iff
section
open Set TrivSqZeroExt DualNumber
section
namespace Size
end Size
open Size
open MvPolynomial Module
variable {k F ι τ : Type} [Field k] [Field F] [Fintype ι] {σ : GrowthScale} {s g g' : ℕ}
    {S S' : Set F} {y u : ι → F}
variable (g y) in
noncomputable abbrev Size.relationTangentSpace (S : Set F := ∅) : Submodule F (ι → F) :=
  zariskiTangentSpace (smallPolysOver g S ι) y
theorem Size.mem_relationTangentSpace_image {A : Type} [CommRing A] [Algebra A F] {S : Set A} :
    u ∈ relationTangentSpace g y (algebraMap A F '' S) ↔
      u ∈ zariskiTangentSpace (smallPolysOver g S ι) y := by
  rw [relationTangentSpace, ← image_map_smallPolysOver]
  refine forall_mem_image.trans ?_
  simp [zariskiTangentSpace, derivAlong_apply, pderiv_map, aeval_def]
theorem Size.mem_relationTangentSpace : u ∈ relationTangentSpace g y ↔
    ∀ ρ : MvPolynomial ι ℤ, PolySizeLE g ρ → aeval y ρ = 0 → derivAlong y u ρ = 0 := by
  rw [← image_empty (algebraMap ℤ F), mem_relationTangentSpace_image]
  simp [zariskiTangentSpace, mem_smallPolysOver_empty]
theorem Size.mem_relationTangentSpace_iff_smallPolyValues : u ∈ relationTangentSpace g y S ↔
    ∀ a ∈ smallPolyValues g (algebraMap F F[ε] '' S ∪ range fun l ↦ inl (y l) + inr (u l)),
      a.fst = 0 → a = 0 := by
  simp only [mem_smallPolyValues_iff_exists_aeval, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, aeval_inl_add_inr]
  simp +contextual [zariskiTangentSpace, TrivSqZeroExt.ext_iff]
theorem Size.relationTangentSpace_anti (le : g' ≤ g) (subset : S' ⊆ S) :
    relationTangentSpace g y S ≤ relationTangentSpace g' y S' :=
  fun _ hu P hP ↦ hu P (smallPolysOver_mono le subset hP)
theorem Derivation.comp_mem_relationTangentSpace {R : Type} [CommRing R] [Algebra R F]
    (D : Derivation R F F) (hS : S ⊆ range (algebraMap R F)) (y : ι → F) :
    D ∘ y ∈ relationTangentSpace g y S :=
  relationTangentSpace_anti le_rfl (hS.trans image_univ.ge) <|
    mem_relationTangentSpace_image.2 fun P _ zero ↦ by
      rw [← D.apply_aeval_eq_derivAlong, zero, map_zero]
theorem Size.relationTangentSpace_eq_top (free : ¬ HasSmallRelation g S y) :
    relationTangentSpace g y S = ⊤ :=
  eq_top_iff.2 fun u _ P small root ↦ by
    obtain rfl : P = 0 := by_contra fun ne ↦ free ⟨P, small, ne, root⟩
    simp [derivAlong_apply]
theorem Size.apply_eq_zero_of_eq_zero (hu : u ∈ relationTangentSpace g y S) (hg : 1 ≤ g) (i : ι) :
    y i = 0 → u i = 0 := by
  simpa using hu _ (smallPolysOver_mono hg le_rfl (X_mem_smallPolysOver i))
theorem Size.relationTangentSpace_algebraMap [Algebra k F] {y : ι → k} {T : Set k}
    (constants : algebraMap k F '' T = S := by simp) :
    relationTangentSpace g (algebraMap k F ∘ y) S =
      (relationTangentSpace g y T).piBaseChange F := by
  subst constants
  ext u
  have solves (P : MvPolynomial ι k) : derivAlong (algebraMap k F ∘ y) u P = 0 ↔
      ∀ φ : Dual k F, derivAlong y (φ ∘ u) P = 0 :=
    calc _ ↔ ∑ l, aeval y (pderiv l P) • u l = 0 := by
          simp only [derivAlong_apply, aeval_algebraMap_apply, Algebra.smul_def, mul_comm]
      _ ↔ _ := by
          simp [← forall_dual_apply_eq_zero_iff k (∑ l, _ • u l), derivAlong_apply, mul_comm]
  rw [mem_relationTangentSpace_image, Submodule.mem_piBaseChange_iff_forall_comp_mem]
  simp [zariskiTangentSpace, solves, aeval_algebraMap_apply, forall_comm (α := Dual k F)]
theorem Size.map_mem_relationTangentSpace {y u : ι → k} {T : Set k} (φ : k →+* F)
    (constants : φ '' T = S := by simp) :
    φ ∘ u ∈ relationTangentSpace g (φ ∘ y) S ↔ u ∈ relationTangentSpace g y T := by
  algebraize [φ]
  exact (SetLike.ext_iff.1 (relationTangentSpace_algebraMap constants) _).trans
    Submodule.algebraMap_comp_mem_piBaseChange_iff
theorem Size.exists_tangentSpace_le {A : Type} [CommRing A] [Algebra A F] {R : Set (MvPolynomial ι A)}
    (zero_mem : 0 ∈ R) (y : ι → F) :
    ∃ ρ : ι → MvPolynomial ι A, (∀ l, ρ l ∈ R) ∧ (∀ l, aeval y (ρ l) = 0) ∧
      zariskiTangentSpace (range ρ) y ≤ zariskiTangentSpace R y := by
  let gradient (P : MvPolynomial ι A) (l) := aeval y (pderiv l P)
  have dot (u Q) : derivAlong y u Q = u ⬝ᵥ gradient Q := derivAlong_apply ..
  obtain ⟨ρ, relation, spans⟩ := Submodule.exists_span_image_le
    (A := {P ∈ R | aeval y P = 0}) ⟨zero_mem, map_zero _⟩ gradient
  obtain ⟨mem, root⟩ := forall_and.1 relation
  refine ⟨ρ, mem, root, fun u hu P hP zero ↦ ?_⟩
  obtain ⟨c, combination⟩ : ∃ c : ι → F, ∑ l, c l • gradient (ρ l) = gradient P :=
    (Submodule.mem_span_range_iff_exists_fun F).1 <|
      spans (Submodule.subset_span ⟨P, ⟨hP, zero⟩, rfl⟩)
  have tangent (l) : derivAlong y u (ρ l) = 0 := hu _ ⟨l, rfl⟩ (root l)
  calc derivAlong y u P
    _ = ∑ l, c l * derivAlong y u (ρ l) := by simp [dot, ← combination, dotProduct_sum]
    _ = 0 := by simp [tangent]
theorem Size.isSpannedBy_relationTangentSpace (card : Fintype.card ι ≤ σ s) :
    (relationTangentSpace (σ s) y S).IsSpannedBy
      fun u ↦ ∀ l, u l ∈ smallPolyValues (σ (s + 3)) (S ∪ range y) := by
  let v (l) (P : {P // P ∈ smallPolysOver (σ s) S ι ∧ eval y P = 0}) := eval y (pderiv l P.1)
  have kernel : relationTangentSpace (σ s) y S = (Fintype.linearCombination F v).ker := by
    ext
    simp [v, Fintype.linearCombination_apply, Up0279_funext_iff, zariskiTangentSpace,
      derivAlong_apply]
  have entries (l P) : v l P ∈ smallPolyValues (σ (s + 1)) (S ∪ range y) :=
    eval_mem_smallPolyValues (pderiv_mem_smallPolysOver P.prop.1 l) y
  exact kernel ▸
    (hasSmallLinearRelations_pi _ (σ.two_mul_sq_le _)).isSpannedBy_ker (by (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))) entries
theorem Size.apply_eq_derivAlong (hu : u ∈ relationTangentSpace g y S) [Fintype τ] (e : τ → ι)
    {P : MvPolynomial τ F} (size : P ∈ smallPolysOver g' S τ) (lt : g' < g) {i : ι}
    (value : y i = eval (y ∘ e) P) : u i = derivAlong (y ∘ e) (u ∘ e) P := by
  have small : X i - rename e P ∈ smallPolysOver (g' + 1) S ι :=
    sub_mem_smallPolyValues_succ_of_mem (.inr ⟨i, rfl⟩) (rename_mem_smallPolysOver size e)
  have kept := hu _ (smallPolysOver_mono lt le_rfl small) (by simp [eval_rename, value])
  rwa [map_sub, derivAlong_X, derivAlong_rename, sub_eq_zero] at kept
theorem Size.apply_eq_zero_of_mem_smallPolyValues (hu : u ∈ relationTangentSpace g y S) (lt : g' < g)
    {i : ι} (mem : y i ∈ smallPolyValues g' S) : u i = 0 := by
  simpa using apply_eq_derivAlong hu id (C_mem_smallPolyValues mem) lt (eval_C _).symm
variable [Fintype τ] {e : τ → ι}
theorem Size.comp_mem_relationTangentSpace (hu : u ∈ relationTangentSpace g y S) (e : τ → ι) :
    u ∘ e ∈ relationTangentSpace g (y ∘ e) S := fun P hP zero ↦ by
  rw [← derivAlong_rename]
  exact hu _ (rename_mem_smallPolysOver hP e) (by rwa [aeval_rename])
theorem Size.elim_mem_relationTangentSpace {c : τ → F} :
    Sum.elim (fun _ ↦ 0) u ∈ relationTangentSpace g (Sum.elim c y) ↔
      u ∈ relationTangentSpace g y (range c) := by
  simp [mem_relationTangentSpace_iff_smallPolyValues, Sum.range_eq, ← range_comp, Function.comp_def,
    algebraMap_eq_inl]
theorem Size.comp_mem_relationTangentSpace_of_comp_eq_zero (hu : u ∈ relationTangentSpace g y)
    {κ : Type} [Fintype κ] {c : κ → ι} (fixes : u ∘ c = 0) (e : τ → ι) :
    u ∘ e ∈ relationTangentSpace g (y ∘ e) (range (y ∘ c)) :=
  elim_mem_relationTangentSpace.1 <| by
    simpa [Sum.comp_elim, fixes] using! comp_mem_relationTangentSpace hu (Sum.elim c e)
theorem Size.SameSmallRelations.derivAlong_eq_zero_iff {G : Set (F × k)}
    (alike : SameSmallRelations (σ (s + 3)) G)
    (card : Fintype.card ι ≤ σ s) {P : MvPolynomial ι ℤ} (hP : PolySizeLE (σ s) P) {y' u' : ι → k}
    (hy : ∀ i, (y i, y' i) ∈ G) (hu : ∀ i, (u i, u' i) ∈ G) :
    derivAlong y u P = 0 ↔ derivAlong y' u' P = 0 := by
  refine alike (derivAlong y u P, derivAlong y' u' P) ?_
  have pair : (derivAlong y u P, derivAlong y' u' P) =
      ∑ i, (u i, u' i) * (aeval y (pderiv i P), aeval y' (pderiv i P)) := by
    simp [derivAlong_apply, ← prod_mk_sum]
  rw [pair]
  (focus have := (fun i ↦ (hP.pderiv i).aeval_mem_smallPolyValues_pairs hy); open Size in ((try unfold smallPolysOver at *); (with_reducible apply sum_mem_smallPolyValues); apply GrowthScale.le_two_pow_of_le; simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible intro _); (with_reducible intro _); (with_reducible apply mul_mem_smallPolyValues); refine mem_smallPolyValues_of_mem ?_; (solve | assumption | simp [*]); (with_reducible apply mem_smallPolyValues_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
theorem Size.commutator_mem_relationTangentSpace (card : Fintype.card ι ≤ σ s) {v u' v' : ι → F}
    (hv : Sum.elim u v' ∈ relationTangentSpace (σ (s + 3)) (Sum.elim y v) S)
    (hu : Sum.elim v u' ∈ relationTangentSpace (σ (s + 3)) (Sum.elim y u) S) :
    v' - u' ∈ relationTangentSpace (σ s) y S := fun P small root ↦ by
  let Q : MvPolynomial (ι ⊕ ι) F := ∑ l, X (.inr l) * rename .inl (pderiv l P)
  have Q_small : Q ∈ smallPolysOver (σ (s + 3)) S _ := by
    (focus have := (fun l ↦ rename_mem_smallPolysOver (pderiv_mem_smallPolysOver small l) (Sum.inl (β := ι))); open Size in ((try unfold smallPolysOver at *); (with_reducible apply sum_mem_smallPolyValues); apply GrowthScale.le_two_pow_of_le; simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible intro _); (with_reducible intro _); (with_reducible apply mul_mem_smallPolyValues); refine mem_smallPolyValues_of_mem ?_; (solve | assumption | simp [*]); (with_reducible apply mem_smallPolyValues_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
  have value (v) : aeval (Sum.elim y v) Q = derivAlong y v P := by
    simp [Q, eval_rename, derivAlong_apply]
  let H (u v : ι → F) := ∑ l, v l * derivAlong y u (pderiv l P)
  have slope (u v v') :
      derivAlong (Sum.elim y v) (Sum.elim u v') Q = derivAlong y v' P + H u v := by
    simp [Q, H, derivAlong_mul, derivAlong_rename, eval_rename,
      derivAlong_apply _ _ P, Finset.sum_add_distrib]
  have symm (u v) : H u v = H v u := by
    simp only [H, derivAlong_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [pderiv_comm, mul_left_comm]
  have along {u v u' v'} (hv : Sum.elim u v' ∈ relationTangentSpace (σ (s + 3)) (Sum.elim y v) S)
      (hu : Sum.elim v u' ∈ relationTangentSpace (σ (s + 3)) (Sum.elim y u) S) :
      derivAlong y v' P = -H u v := by
    have tangent : derivAlong y v P = 0 :=
      comp_mem_relationTangentSpace hu .inl P (by (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply mem_smallPolyValues_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))) root
    rw [eq_neg_iff_add_eq_zero, ← slope]
    exact hv Q Q_small ((value _).trans tangent)
  simp [along hv hu, along hu hv, symm u]
theorem Size.apply_eq_derivAlong_of_lt (hu : u ∈ relationTangentSpace g y) {P : MvPolynomial τ ℤ}
    (size : PolySizeLE g' P) (lt : g' < g) {i : ι} (value : y i = aeval (y ∘ e) P) :
    u i = derivAlong (y ∘ e) (u ∘ e) P := by
  simpa [derivAlong_apply, pderiv_map, aeval_def] using apply_eq_derivAlong hu e
    (map_mem_smallPolysOver (algebraMap ℤ F) size) lt (by rwa [eval_map])
def Size.pointsAndDifferences (b : τ → F) : τ ⊕ τ × τ → F := Sum.elim b fun q ↦ b q.1 - b q.2
theorem Size.eq_pointsAndDifferences {b : τ → F} {v : τ ⊕ τ × τ → F}
    (tangent : v ∈ relationTangentSpace (σ (s + 2)) (pointsAndDifferences b) S) :
    v = pointsAndDifferences (v ∘ .inl) := by
  ext (i | ⟨i, j⟩)
  · rfl
  have kept := tangent (X (.inr (i, j)) - (X (.inl i) - X (.inl j))) (by (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply sub_mem_smallPolyValues); refine mem_smallPolyValues_of_mem ?_; (solve | assumption | simp [*]); (with_reducible apply sub_mem_smallPolyValues); refine mem_smallPolyValues_of_mem ?_; (solve | assumption | simp [*]); refine mem_smallPolyValues_of_mem ?_; (solve | assumption | simp [*]))))
    (by simp [pointsAndDifferences])
  rwa [map_sub, map_sub, derivAlong_X, derivAlong_X, derivAlong_X, sub_eq_zero] at kept
theorem Size.exists_forall_eq_dotProduct {A : Type} [CommRing A] [IsDomain A] [CharZero A] {S : Set A}
    {x : Option τ → A} (small : x none ∈ smallPolyRoots (σ s) (S ∪ range (x ∘ some)))
    (unit : ∀ a ∈ smallPolyValues (σ (s + 3)) (S ∪ range x), a ≠ 0 → IsUnit a := by simp) :
    ∃ c : τ → A, (∀ j, c j ∈ smallFractions (σ (s + 3)) (S ∪ range x)) ∧
      ∀ {F : Type} [Field F] (φ : A →+* F),
        ∀ u ∈ relationTangentSpace (σ (s + 2)) (φ ∘ x) (φ '' S), u none = φ ∘ c ⬝ᵥ u ∘ some := by
  obtain ⟨P, size, root, simple⟩ := exists_eval_pderiv_ne_zero small
  let G (o) := eval x (pderiv o P)
  have G_mem (o) : G o ∈ smallPolyValues (σ (s + 3)) (S ∪ range x) :=
    eval_mem_smallPolyValues (pderiv_mem_smallPolysOver size o) x
  have G_unit : IsUnit (G none) := unit _ (G_mem none) simple
  choose c (hc : ∀ j, -G (some j) = G none * c j) using fun j ↦ G_unit.dvd (a := -G (some j))
  refine ⟨c, fun j ↦ ⟨_, neg_mem_smallPolyValues (G_mem j), _, G_mem none, G_unit, (hc j).symm⟩,
    fun φ u hu ↦ (G_unit.map φ).mul_left_cancel ?_⟩
  have kept : u none * φ (G none) + ∑ j, u (some j) * φ (G (some j)) = 0 := by
    simpa [derivAlong_apply, pderiv_map, ← eval₂_comp] using
      hu _ ((image_map_smallPolysOver φ).le ⟨P, size, rfl⟩) (by simp [← eval₂_comp, root])
  calc φ (G none) * u none = ∑ j, φ (-G (some j)) * u (some j) := by
        simpa [eq_neg_iff_add_eq_zero, mul_comm] using kept
    _ = φ (G none) * φ ∘ c ⬝ᵥ u ∘ some := by simp [hc, dotProduct, Finset.mul_sum, mul_assoc]
variable [CharZero F]
theorem Size.injOn_funLeft_relationTangentSpace
    (roots : ∀ i, y i ∈ smallPolyRoots (σ s) (S ∪ range (y ∘ e))) :
    InjOn (LinearMap.funLeft F F e) (relationTangentSpace (σ (s + 2)) y S) :=
  fun u hu w hw (agree : u ∘ e = w ∘ e) ↦ funext fun i ↦ by
  let p (o : Option τ) := o.elim i e
  obtain ⟨c, -, formula⟩ := exists_forall_eq_dotProduct (x := y ∘ p) (roots i)
  have entry {v} (hv : v ∈ relationTangentSpace (σ (s + 2)) y S) : v i = c ⬝ᵥ v ∘ e :=
    formula (.id F) (v ∘ p) (by simpa using comp_mem_relationTangentSpace hv p)
  rw [entry hu, entry hw, agree]
theorem Size.finrank_relationTangentSpace_le
    (roots : ∀ i, y i ∈ smallPolyRoots (σ s) (S ∪ range (y ∘ e))) :
    finrank F (relationTangentSpace (σ (s + 2)) y S) ≤ Fintype.card τ :=
  (((LinearMap.funLeft F F e).domRestrict _).finrank_le_finrank_of_injective
    (injOn_funLeft_relationTangentSpace roots).injective).trans_eq (finrank_pi F)
theorem Size.HasSmallRelation.finrank_relationTangentSpace_lt (h : HasSmallRelation (σ s) S y) :
    finrank F (relationTangentSpace (σ (s + 2)) y S) < Fintype.card ι := by
  obtain ⟨d, T, free, roots⟩ := exists_not_hasSmallRelation_forall_mem_smallPolyRoots σ s S y
  calc _ ≤ Fintype.card (Fin d) := finrank_relationTangentSpace_le roots
    _ < Fintype.card ι :=
        Fintype.card_lt_of_injective_not_surjective T T.injective (mt h.comp_surjective free)
theorem Size.mem_smallPolyRoots_of_forall_tangent_eq_zero (card : Fintype.card ι ≤ σ.dim s) {i : ι}
    (fixed : ∀ v ∈ relationTangentSpace (σ s) y S, v i = 0) :
    y i ∈ smallPolyRoots (σ (s + 13)) S := by
  refine mem_smallPolyRoots_of_forall_isAlgebraic (s := s + 5) (by (focus (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
    fun Ω _ _ z solves specializes ↦ ?_
  have := Algebra.charZero_of_charZero F Ω
  refine Derivation.isAlgebraic_of_forall_apply_eq_zero fun D ↦ by_contra fun moves ↦ ?_
  have mem : D ∘ z ∈ relationTangentSpace (σ s) z (algebraMap F Ω '' S) :=
    D.comp_mem_relationTangentSpace (image_subset_range ..) z
  obtain ⟨u, ⟨tangent, small⟩, ne⟩ := Submodule.exists_apply_ne_zero_of_mem_span
    (isSpannedBy_relationTangentSpace (by (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))) mem) (.proj i) moves
  choose U U_small (U_eq : ∀ l, aeval z (U l) = u l) using
    fun l ↦ mem_smallPolyValues_iff_exists_aeval.1 (small l)
  have tangent' : (fun l ↦ eval y (U l)) ∈ relationTangentSpace (σ s) y S := fun P small root ↦ by
    have along_u : derivAlong z u P = 0 :=
      mem_relationTangentSpace_image.1 tangent P small (solves P (by (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply mem_smallPolyValues_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))) root)
    have at_z : aeval z (∑ l, U l * pderiv l P) = 0 := by
      simpa [derivAlong_apply, U_eq] using along_u
    simpa [derivAlong_apply] using specializes _ at_z
  have at_y : eval y (U i) = 0 := fixed _ tangent'
  have at_z : aeval z (U i) = 0 := solves (U i) (by (focus have := (U_small i); open Size in ((try unfold smallPolysOver at *); (with_reducible apply mem_smallPolyValues_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))) at_y
  exact ne ((U_eq i).symm.trans at_z)
theorem Size.eval_mem_smallPolyRoots_of_critical (card : Fintype.card ι ≤ σ.dim s) {P : MvPolynomial ι F}
    (small : P ∈ smallPolysOver (σ s) S ι)
    (critical : ∀ v ∈ relationTangentSpace (σ (s + 1)) y S, derivAlong y v P = 0) :
    eval y P ∈ smallPolyRoots (σ (s + 14)) S := by
  refine mem_smallPolyRoots_of_forall_tangent_eq_zero
    (y := (Option.elim · (eval y P) y)) (i := none)
    (by (focus open Size in ((try unfold smallPolysOver at *); simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]; (with_reducible apply GrowthScale.add_le_dim); (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; exact GrowthScale.le_dim_of_le_add_two (by omega)))) fun v tangent ↦ ?_
  have slope : v none = derivAlong y (v ∘ some) P :=
    apply_eq_derivAlong tangent some small (by (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.lt_size_succ_of_le_size); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega))))) rfl
  exact slope.trans (critical _ (comp_mem_relationTangentSpace tangent some))
theorem Size.map_relationTangentSpace_eq_top (card : Fintype.card ι ≤ σ.dim s)
    (free : ¬ HasSmallRelation (σ (s + 13)) S (y ∘ e)) :
    (relationTangentSpace (σ s) y S).map (.funLeft F F e) = ⊤ := by
  classical
  refine (Submodule.eq_top_iff_forall_basis_mem (Pi.basisFun F τ)).2 fun j ↦ ?_
  obtain ⟨v, keeps, moves⟩ : ∃ v ∈ relationTangentSpace (σ s) y (S ∪ y ∘ e '' {j}ᶜ),
      v (e j) ≠ 0 := by
    by_contra! fixed
    exact free (.of_mem_smallPolyRoots (mem_smallPolyRoots_of_forall_tangent_eq_zero card fixed))
  have fixes (i) (ne : i ≠ j) : v (e i) = 0 :=
    apply_eq_zero_of_mem_smallPolyValues keeps (σ.two_le s)
      (mem_smallPolyValues_self le_rfl (.inr ⟨i, ne, rfl⟩))
  have single : ((v (e j))⁻¹ • v) ∘ e = Pi.single j 1 :=
    Function.eq_update_iff.2 ⟨inv_mul_cancel₀ moves, by simp +contextual [fixes]⟩
  exact ⟨_, Submodule.smul_mem _ _ (relationTangentSpace_anti le_rfl subset_union_left keeps),
    by rwa [Pi.basisFun_apply]⟩
theorem Size.hasSmallRelation_of_finrank_lt (card : Fintype.card ι ≤ σ.dim s)
    (rank : finrank F (relationTangentSpace (σ s) y S) < Fintype.card τ) :
    HasSmallRelation (σ (s + 13)) S (y ∘ e) := by
  by_contra free
  have onto : (relationTangentSpace (σ s) y S).map (.funLeft F F e) = ⊤ :=
    map_relationTangentSpace_eq_top card free
  grw [← Submodule.finrank_map_le (.funLeft F F e), onto] at rank
  simp at rank
theorem Size.relationTangentSpace_comp_le_map_funLeft (card : Fintype.card ι ≤ σ.dim s)
    (le : σ (s + 15 * Fintype.card τ + 2) ≤ g) :
    relationTangentSpace g (y ∘ e) S ≤ (relationTangentSpace (σ s) y S).map (.funLeft F F e) :=
  fun u hu ↦ by
  obtain ⟨r, ⟨le_r, r_le⟩, d, J, -,
      root : ∀ i, y (e i) ∈ smallPolyRoots (σ r) (S ∪ range (y ∘ e ∘ J)),
      free : ¬ HasSmallRelation (σ (r + 15)) S (y ∘ e ∘ J)⟩ :=
    exists_comp_not_hasSmallRelation σ.mono (σ.one_le s) (fun _ ↦ S) (y ∘ e) 15
  have onto : (relationTangentSpace (σ (r + 2)) y S).map (.funLeft F F (e ∘ J)) = ⊤ :=
    map_relationTangentSpace_eq_top (by (focus (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)) free
  obtain ⟨w, hw : w ∈ relationTangentSpace (σ (r + 2)) y S, on_J : (w ∘ e) ∘ J = u ∘ J⟩ :=
    Submodule.eq_top_iff'.1 onto (u ∘ J)
  have size_le : σ (r + 2) ≤ g := (σ.mono (by simpa using r_le)).trans le
  have u_tangent : u ∈ relationTangentSpace (σ (r + 2)) (y ∘ e) S :=
    relationTangentSpace_anti size_le le_rfl hu
  have w_tangent : w ∘ e ∈ relationTangentSpace (σ (r + 2)) (y ∘ e) S :=
    comp_mem_relationTangentSpace hw e
  have agree : w ∘ e = u := injOn_funLeft_relationTangentSpace root w_tangent u_tangent on_J
  exact ⟨w, relationTangentSpace_anti (by (focus (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)))) le_rfl hw, agree⟩
end
end

-- Lib.Height.TangentSpace
section
open MvPolynomial Matrix NumberField
namespace Size
variable {F κ : Type} [Field F] [Fintype κ] {y : κ → F}
theorem wedge_eq_mul_div {σ : GrowthScale} {s : ℕ} {S : Set F} {a : κ} (ha : y a = 1)
    {u : κ × κ → F} (tangent : u ∈ relationTangentSpace (σ (s + 2)) (fun p ↦ y p.2 / y p.1) S)
    (p : κ × κ) :
    wedge y (fun l ↦ u (a, l)) p = y p.1 * y p.2 * (u p / (y p.2 / y p.1)) := by
  have fixed {l} (zero : y l = 0) : u (a, l) = 0 :=
    apply_eq_zero_of_eq_zero tangent (σ.one_le _) _ (by simp [zero])
  obtain ⟨l, m⟩ := p
  obtain hl | hl := eq_or_ne (y l) 0
  · simp [wedge_apply, hl, fixed hl]
  obtain hm | hm := eq_or_ne (y m) 0
  · simp [wedge_apply, hm, fixed hm]
  have product_rule : u (a, m) = u (l, m) * y l + y m / y l * u (a, l) := by
    have kept := tangent (X (a, m) - X (l, m) * X (a, l)) (by (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply sub_mem_smallPolyValues); refine mem_smallPolyValues_of_mem ?_; (solve | assumption | simp [*]); (with_reducible apply mul_mem_smallPolyValues); refine mem_smallPolyValues_of_mem ?_; (solve | assumption | simp [*]); refine mem_smallPolyValues_of_mem ?_; (solve | assumption | simp [*])))) (by simp [ha, hl])
    rw [map_sub, sub_eq_zero] at kept
    simpa [derivAlong_mul, ha] using kept
  rw [wedge_apply, product_rule]
  field
variable (y) in
def CanonicalClassHeightLE [CharZero F] {ι : Type} [Fintype ι] [DecidableEq ι] (S : Set F) (n : ℕ)
    (A : ℝ) (e : ι → κ) : Prop :=
  ∃ v : ι → κ → F, (∀ b, v b ∈ relationTangentSpace n y S) ∧
    (∀ b i, v b (e i) = if b = i then 1 else 0) ∧
      absLogHeight (frameMinor y v) ≤ 2 * Fintype.card ι * absLogHeight y + A
end Size
end
