import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M102

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- Lib.Elimination.Specialization.Dense
section
section
namespace Uniform
end Uniform
open Uniform
open MvPolynomial IntermediateField Set Size Function FunctionField
variable {k K L ν μ I : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
  {σ : GrowthScale} {s t b d e : ℕ} {x : ν → K} {T : μ → ν} {A : Set (ν → k)} {S : Set k}
variable (k x) in
abbrev Uniform.rationalPoints : Set (ν → k) := {y | SpecializesOver k x y}
theorem Uniform.IsDenseUpToDegree.exists_mem_of_sUnion {𝒵 : Set (Set (ν → k))}
    (h : IsDenseUpToDegree k (b * d) x (⋃₀ 𝒵)) (few : 𝒵.encard ≤ b) :
    ∃ Z ∈ 𝒵, IsDenseUpToDegree k d x Z := by
  by_contra! sparse
  simp only [IsDenseUpToDegree, not_forall] at sparse
  choose! P vanishes degree ne using sparse
  obtain ⟨𝒵, rfl⟩ := (finite_of_encard_le_coe few).exists_finset_coe
  have product_le : (∏ Z ∈ 𝒵, P Z).totalDegree ≤ b * d := by
    grw [totalDegree_finsetProd, Finset.sum_le_card_nsmul _ _ _ degree, smul_eq_mul]
    exact Nat.mul_le_mul_right d (by simpa using few)
  have product_ne : aeval x (∏ Z ∈ 𝒵, P Z) ≠ 0 := by simpa [Finset.prod_eq_zero_iff] using ne
  refine product_ne (h _ (fun y ⟨Z, hZ, mem⟩ ↦ ?_) product_le)
  rw [map_prod, Finset.prod_eq_zero hZ (vanishes Z hZ y mem)]
theorem Uniform.IsDenseUpToDegree.specializesOver [CharZero k] [Fintype ν]
    (dense : IsDenseUpToDegree k (σ (s + 70)) x A) {ξ : ν → L} (points : A ⊆ rationalPoints k ξ)
    (small : IsSmallFamily σ s S (range ξ)) : SpecializesOver k ξ x :=
  small.specializesOver_of_totalDegree_le Submodule.subset_span
    fun Q root ↦ dense Q fun _ hy ↦ points hy Q (root ξ rfl)
section BaseChange
variable {F : Type} [Field F] [Algebra k F] [Algebra F L] [IsScalarTower k F L]
theorem SpecializesOver.baseChange [Algebra.IsAlgebraic k F] {v : ν → k}
    (point : SpecializesOver k x v) (j : K →ₐ[k] L) :
    SpecializesOver F (j ∘ x) (algebraMap k F ∘ v) := by
  let Ω := AlgebraicClosure k
  have over_k : SpecializesOver k (j ∘ x) (Algebra.ofId k Ω ∘ v) :=
    ((SpecializesOver.of_injective x j j.injective).trans point).trans (.algHom_comp v _)
  obtain ⟨_, _, over_F⟩ := over_k.exists_algebra_values F
  have fixed : Algebra.ofId k Ω ∘ v = Algebra.ofId F Ω ∘ algebraMap k F ∘ v :=
    funext fun i ↦ IsScalarTower.algebraMap_apply k F Ω (v i)
  rw [fixed] at over_F
  exact over_F.trans (.of_injective _ _ (RingHom.injective _))
theorem Size.IsSmallFamily.image [Algebra.IsAlgebraic k F]
    (h : IsSmallFamily σ s (univ : Set k) (range x)) (j : K →ₐ[k] L) :
    IsSmallFamily σ s (univ : Set F) (range (j ∘ x)) := by
  obtain ⟨n, u, free, few, small⟩ := h.exists_parameters
  rw [range_comp]
  have subset : j '' (algebraMap k K '' univ ∪ range u) ⊆
      algebraMap F L '' univ ∪ range (j ∘ u) := by
    simp [image_union, ← range_comp, range_subset_iff, IsScalarTower.algebraMap_apply k F L]
  have roots : j '' range x ⊆ smallPolyRoots (σ s) (algebraMap F L '' univ ∪ range (j ∘ u)) :=
    image_subset_iff.2 fun a ha ↦ map_mem_smallPolyRoots j.injective subset (small ha)
  exact ⟨h.finite.image j, (ncard_image_le h.finite).trans h.ncard_le, n, j ∘ u,
    (free.map' j.injective).extendScalars F, few, roots⟩
theorem Uniform.IsDenseUpToDegree.baseChange (h : IsDenseUpToDegree k b x A) (j : K →ₐ[k] L) :
    IsDenseUpToDegree F b (j ∘ x) ((algebraMap k F ∘ ·) '' A) := fun P vanishes degree ↦ by
  by_contra ne
  obtain ⟨Q, support, Q_ne, descends⟩ := exists_aeval_ne_zero_forall_eval_imp k ne
  have on_A : Q ∈ vanishingIdeal k A := fun y mem ↦ descends y (vanishes _ ⟨y, mem, rfl⟩)
  have at_x : aeval x Q = 0 := h Q on_A ((Finset.sup_mono support).trans degree)
  exact Q_ne (SpecializesOver.algHom_comp x j Q at_x)
end BaseChange
theorem Uniform.IsDenseUpToDegree.isIntegrallyClosedIn [CharZero k] [Fintype ν]
    (dense : IsDenseUpToDegree k (σ (s + 70)) x (rationalPoints k x)) (top : adjoin k (range x) = ⊤)
    (small : IsSmallFamily σ s (univ : Set k) (range x)) : IsIntegrallyClosedIn k K := by
  let C := algebraicClosure k K
  have points : (algebraMap k C ∘ ·) '' rationalPoints k x ⊆ rationalPoints C x :=
    forall_mem_image.2 fun _ point ↦ point.baseChange (.id k K)
  exact .of_forall_specializesOver_conjugate C (.id k K) top fun g ↦
    (dense.baseChange g).specializesOver points (small.image (.id k K))
theorem Uniform.IsDenseUpToDegree.image (h : IsDenseUpToDegree k b x (rationalPoints k x)) (j : L →ₐ[k] K)
    {w : μ → L} {u : Option μ → MvPolynomial ν k} (degree_u : ∀ o, (u o).totalDegree ≤ d)
    (ne : aeval x (u none) ≠ 0) (eq : j ∘ w = fun a ↦ aeval x (u (some a)) / aeval x (u none))
    (le : (1 + e) * d ≤ b) : IsDenseUpToDegree k e w (rationalPoints k w) :=
      fun R vanishes degree ↦ by
  obtain ⟨H, form, zero_iff⟩ := exists_isHomogeneous_aeval_eq_zero_iff none some degree
  have on_points (y) (point : SpecializesOver k x y) : aeval (fun o ↦ eval y (u o)) H = 0 := by
    rw [zero_iff, or_iff_not_imp_left]
    intro off
    have value : SpecializesOver k (j ∘ w) fun a ↦ eval y (u (some a)) / eval y (u none) :=
      eq ▸ point.aeval_div (u ∘ some) (fun _ ↦ u none) fun _ ↦ off
    exact vanishes _ ((SpecializesOver.algHom_comp w j).trans value)
  have root : aeval (aeval x <| u ·) H = 0 :=
    h.polynomialImage degree_u le H (forall_mem_image.2 on_points) form.totalDegree_le
  rw [zero_iff] at root
  apply SpecializesOver.of_injective w j j.injective R
  rw [eq]
  exact root.resolve_left ne
theorem Size.HasSmallRelation.uncurry_option {p : Option I → μ → k}
    (h : HasSmallRelation b S (uncurry p)) :
    HasSmallRelation b S (uncurry (p ∘ some)) ∨ HasSmallRelation b (S ∪ range (uncurry (p ∘ some)))
    (p none) := by
  have reindexed := h.comp_surjective (e := Sum.elim (Prod.map some id) (Prod.mk none))
    (by simp [Surjective, Option.forall])
  rw [Sum.comp_elim] at reindexed
  exact hasSmallRelation_sumElim_iff.1 reindexed
theorem Uniform.IsDenseUpToDegree.exists_not_hasSmallRelation [Finite I] [Fintype μ]
    (h : IsDenseUpToDegree k (σ (t + 10)) x A)
    (hσ : σ.Absorbs id) (independent : AlgebraicIndependent k (x ∘ T)) (finite : S.Finite)
    (card : S.ncard + Nat.card I * Fintype.card μ ≤ σ t) :
    ∃ y : I → ν → k, (∀ i, y i ∈ A) ∧ ¬ HasSmallRelation (σ t) S (uncurry (y · ∘ T)) := by
  induction I using Finite.induction_empty_option with
  | of_equiv e ih =>
    obtain ⟨y, points, free⟩ := ih (by rwa [Nat.card_congr e])
    exact ⟨y ∘ e.symm, fun _ ↦ points _, fun dependent ↦ free <|
      .of_comp (e := Prod.map e.symm id) dependent (e.symm.injective.prodMap injective_id)⟩
  | h_empty => exact ⟨PEmpty.elim, (·.elim), not_hasSmallRelation_of_isEmpty _⟩
  | h_option ih =>
    rw [Finite.card_option, add_one_mul, ← add_assoc] at card
    obtain ⟨y, points, free⟩ := ih (le_of_add_le_left card)
    let S' := S ∪ range (uncurry (y · ∘ T))
    have few : S'.ncard + Fintype.card μ ≤ σ t := by
      grw [ncard_union_le, ncard_range_le_card, ← card]
      simp
    obtain ⟨Q, ne, degree, vanishes⟩ :=
      exists_forall_hasSmallRelation_eval_eq_zero hσ (finite.union (finite_range _)) few
    have off : aeval x (rename T Q) ≠ 0 := by rwa [aeval_rename, map_ne_zero_iff _ independent]
    obtain ⟨a, mem, misses⟩ : ∃ a ∈ A, eval (a ∘ T) Q ≠ 0 := by
      simpa [eval_rename] using mt (h _ · ((totalDegree_rename_le T Q).trans degree)) off
    have general : ¬ HasSmallRelation (σ t) S' (a ∘ T) := mt (vanishes _) misses
    exact ⟨(·.elim a y), Option.rec mem points, (·.uncurry_option.elim free general)⟩
variable (σ s A) in
def Uniform.HasDenseCover (u : ℕ) : Prop :=
  ∃ 𝒬 : Set (Set (ν → k)), 𝒬.encard ≤ σ u ∧ ⋃₀ 𝒬 = A ∧ ∀ B ∈ 𝒬, ∃ t ≥ s, t + 2000 ≤ u ∧
    ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (ξ : ν → K), adjoin k (range ξ) = ⊤ ∧
      IsSmallFamily σ t (univ : Set k) (range ξ) ∧ B ⊆ rationalPoints k ξ ∧
      IsDenseUpToDegree k (σ (t + 2000)) ξ B
variable [CharZero k] [Fintype ν] (card : Fintype.card ν ≤ σ.dim s)
include card
theorem Uniform.hasDenseCover_of_pointDim_lt {d u : ℕ} (level : s ≤ t) (le : t + 2020 * d ≤ u)
    (dim : ∀ (K : Type) [Field K] [Algebra k K] (x : ν → K),
      IsDenseUpToDegree k (σ t) x A → pointDim k x < d) : HasDenseCover σ s A u := by
  induction d generalizing t u A with
  | zero =>
    obtain rfl : A = ∅ := eq_empty_of_forall_notMem fun y hy ↦
      Nat.not_lt_zero _ (dim k y fun _ vanishes _ ↦ vanishes y hy)
    exact ⟨∅, by simp, by simp, by simp⟩
  | succ d ih =>
  obtain ⟨u, rfl⟩ : ∃ v, u = v + 1 := ⟨u - 1, by lia⟩
  let E := {P ∈ vanishingIdeal k A | P.totalDegree ≤ σ t}
  have component (q) (hq : q ∈ (Ideal.span E).minimalPrimes) :
      HasDenseCover σ s (A ∩ zeroLocus k q) u := by
    have := hq.isPrime
    obtain ⟨L, _, _, ξ, top, rfl⟩ := q.exists_ker_aeval_eq
    have size : E ⊆ smallPolysOver (σ (t + 2)) univ ν :=
      fun P hP ↦ mem_smallPolysOver_univ (by (focus (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)) hP.2
    have small : IsSmallFamily σ (t + 12) (univ : Set k) (range ξ) :=
      isSmallFamily_of_mem_minimalPrimes (by (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))) size hq
    by_cases dense : IsDenseUpToDegree k (σ (t + 2012)) ξ (A ∩ rationalPoints k ξ)
    · exact ⟨{_}, by simpa using σ.one_le u, sUnion_singleton _,
        forall_eq.2 ⟨t + 12, by lia, by lia, L, _, _, ξ, top, small, inter_subset_right, dense⟩⟩
    refine ih (t := t + 2012) (by lia) (by lia) fun K _ _ x zero ↦ ?_
    have inside : SpecializesOver k ξ x :=
      (zero.mono (σ.mono (by lia)) subset_rfl).specializesOver inter_subset_right small
    have proper : ¬ SpecializesOver k x ξ :=
      fun back ↦ dense fun P vanishes degree ↦ back P (zero P vanishes degree)
    calc pointDim k x < pointDim k ξ := not_le.1 (mt inside.symm_of_pointDim_le proper)
      _ ≤ d := Nat.le_of_lt_succ (dim L ξ fun P hP degree ↦ hq.le (Ideal.subset_span ⟨hP, degree⟩))
  choose! 𝒬 few cover pieces using component
  have bezout : (Ideal.span E).minimalPrimes.encard ≤ σ (t + 12) :=
    encard_minimalPrimes_le_of_totalDegree_le (by (focus (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)) fun _ ↦ And.right
  have covers (y) (hy : y ∈ A) : y ∈ ⋃₀ ⋃ q ∈ (Ideal.span E).minimalPrimes, 𝒬 q := by
    obtain ⟨x, hq, le⟩ :=
      exists_ker_mem_minimalPrimes (Ideal.span_le.2 fun P (hP : P ∈ E) ↦ hP.1 y hy)
    exact sUnion_mono (subset_biUnion_of_mem hq) ((cover _ hq).ge ⟨hy, le⟩)
  refine ⟨_, σ.encard_biUnion_le bezout few (by lia),
    Subset.antisymm (by simp +contextual [sUnion_iUnion, cover]) covers, fun B hB ↦ ?_⟩
  obtain ⟨q, hq, mem⟩ := mem_iUnion₂.1 hB
  obtain ⟨r, r_ge, r_le, variety⟩ := pieces q hq B mem
  exact ⟨r, r_ge, by lia, variety⟩
variable (A) in
theorem Uniform.hasDenseCover {u : ℕ} (le : s + 2020 * (Fintype.card ν + 1) ≤ u) : HasDenseCover σ s A u :=
  hasDenseCover_of_pointDim_lt card le_rfl le
    fun _ _ _ x _ ↦ Nat.lt_succ_of_le (pointDim_le_fintypeCard x)
end
end

-- Lib.Elimination.Specialization.NumberFieldPoint
section
open IntermediateField MvPolynomial Set Module FunctionField
variable {k L τ : Type} [Field k] [Field L] [Algebra k L] {t : τ → L}
theorem AlgebraicIndependent.exists_placeOver_mem_range [Infinite k] [IsAlgClosed L]
    (ht : AlgebraicIndependent k t) {S : Set (adjoin k (range t))} (hS : S.Finite) :
    ∃ π : PlaceOver (algebraicClosure k L) L (algebraicClosure k L),
      ∀ c ∈ S, ↑c ∈ π.ring ∧ π.toSpecialization c ∈ (algebraMap k (algebraicClosure k L)).fieldRange := by
  have := hS.fintype
  choose p q q_ne eq using fun c : S ↦ exists_aeval_ne_zero_eq_div c.1.2
  obtain ⟨a, off⟩ : ∃ a, ∀ c, eval a (q c) ≠ 0 := by
    simpa [Finset.prod_eq_zero_iff, fun c ↦ ne_zero_of_map (q_ne c)] using
      MvPolynomial.funext (p := ∏ c, q c) (q := 0)
  have special : SpecializesOver k (fun c : S ↦ (c : L)) fun c ↦ eval a (p c) / eval a (q c) :=
    funext eq ▸ (ht.specializesOver a).aeval_div p q off
  obtain ⟨π, value⟩ := (special.baseChange (F := (algebraicClosure k L)) (.id k L)).exists_placeOver
  exact ⟨π, Subtype.forall'.2 fun c ↦ (value c).imp_right fun eq ↦ ⟨_, eq.symm⟩⟩
theorem IntermediateField.exists_finite_forall_finrank_adjoin_le {K : IntermediateField k L}
    {M : IntermediateField K L} [FiniteDimensional K M] {ι : Type} [Finite ι] {x : ι → L}
    (mem : ∀ i, x i ∈ M) : ∃ S : Set K, S.Finite ∧ ∀ π : PlaceOver (algebraicClosure k L) L (algebraicClosure k L),
      (∀ c ∈ S, ↑c ∈ π.ring ∧ π.toSpecialization c ∈ (algebraMap k (algebraicClosure k L)).fieldRange) →
      (∀ i, x i ∈ π.ring) ∧
        finrank k (adjoin k (range (π.toSpecialization ∘ x))) ≤ finrank K M := by
  have := Free.of_divisionRing K M
  let b := finBasis K M
  let c (i j) := b.repr (⟨x i, mem i⟩ * b j)
  refine ⟨⋃ i, ⋃ j, range (c i j), toFinite _, fun π rational ↦ ?_⟩
  simp only [forall_mem_iUnion, forall_mem_range] at rational
  choose c_mem γ c_value using rational
  have := b.index_nonempty
  obtain ⟨m, largest⟩ := Finite.exists_max fun j ↦ π.ring.valuation (b j)
  let u (j) : L := b j / b m
  have u_mem (j) : u j ∈ π.ring := π.ring.div_mem_of_valuation_le (largest j)
  have one : u m = 1 := by simp [u, b.ne_zero]
  have mul (i j) : x i * u j = ∑ l, c i j l * u l := by
    have expand : ∑ l, c i j l • b l = ⟨x i, mem i⟩ * b j := b.sum_repr _
    simpa [u, mul_div_assoc, Finset.sum_div, Algebra.smul_def] using congr(($expand / b m : L)).symm
  have finite (i) : x i ∈ π.ring := by
    rw [← mul_one (x i), ← one, mul]
    exact sum_mem fun l _ ↦ mul_mem (c_mem ..) (u_mem l)
  set z := π.toSpecialization
  let V := Submodule.span k (range (z ∘ u))
  have stable (i) : V ≤ V.comap (LinearMap.mulLeft k (z (x i))) := by
    refine Submodule.span_le.2 (range_subset_iff.2 fun j ↦ show z (x i) * z (u j) ∈ V from ?_)
    rw [← z.map_mul (finite i) (u_mem j), mul, z.map_sum_mul (c_mem i j) u_mem]
    exact sum_mem fun l _ ↦ by
      simpa [← c_value, Algebra.smul_def] using V.smul_mem _ (Submodule.subset_span ⟨l, rfl⟩)
  have le : (adjoin k (range (z ∘ x))).toSubalgebra.toSubmodule ≤ V := by
    rw [adjoin_toSubalgebra_of_isAlgebraic fun a _ ↦ Algebra.IsAlgebraic.isAlgebraic a,
      Algebra.adjoin_toSubmodule_le]
    exact fun _ ↦ Submonoid.closure_induction_left (Submodule.subset_span ⟨m, by simp [one]⟩)
      (forall_mem_range.2 fun i _ _ mem ↦ stable i mem)
  have : Module.Finite k V := .span_of_finite k (finite_range _)
  exact ⟨finite, (Submodule.finrank_mono le).trans (by simpa using! finrank_range_le_card (z ∘ u))⟩
def SpecializesToRat (K : Type) [Field K] : Prop :=
  ∀ ⦃S : Set K⦄, S.Finite → ∃ z : Specialization K ℚ, S ⊆ z.domain
theorem Rat.specializesToRat : SpecializesToRat ℚ := fun _ _ ↦ ⟨.ofRingHom (.id ℚ), subset_univ _⟩
theorem AlgebraicIndependent.specializesToRat [CharZero L] [IsAlgClosed L]
    (ht : AlgebraicIndependent ℚ t) : SpecializesToRat (adjoin ℚ (range t)) := fun _ finite ↦ by
  obtain ⟨π, rational⟩ := ht.exists_placeOver_mem_range finite
  let z := π.toSpecialization.comp (.ofRingHom (algebraMap (adjoin ℚ (range t)) L))
  obtain ⟨z', -, mem_domain⟩ := z.exists_map_eq (algebraMap ℚ _)
  exact ⟨z', fun c hc ↦ mem_domain c ⟨trivial, (rational c hc).1⟩ (rational c hc).2⟩
theorem AlgebraicIndependent.exists_specializesOver_aeval_ne_zero [CharZero L] [IsAlgClosed L]
    (ht : AlgebraicIndependent k t) {M : IntermediateField (adjoin k (range t)) L}
    [FiniteDimensional (adjoin k (range t)) M] {ι : Type} [Finite ι] {x : ι → L}
    (mem : ∀ i, x i ∈ M) {F : MvPolynomial ι (algebraicClosure k L)} (ne : aeval x F ≠ 0) :
    ∃ y : ι → (algebraicClosure k L), SpecializesOver (algebraicClosure k L) x y ∧ aeval y F ≠ 0 ∧
      finrank k (adjoin k (range (y · : ι → L))) ≤ finrank (adjoin k (range t)) M := by
  have := (algebraMap k L).charZero
  let E := adjoin k (range t)
  have value : aeval x F ∈ algebraicClosure E L :=
    eval₂_mem (fun m _ ↦ IsIntegral.tower_top (F.coeff m).2)
      fun i ↦ (M.isAlgebraic_of_finiteDimensional (mem i)).isIntegral
  have : FiniteDimensional E E⟮(aeval x F)⁻¹⟯ := adjoin.finiteDimensional (inv_mem value)
  obtain ⟨S, hS, at_x⟩ := exists_finite_forall_finrank_adjoin_le mem
  obtain ⟨S', hS', at_inverse⟩ := exists_finite_forall_finrank_adjoin_le
    fun _ : Unit ↦ mem_adjoin_simple_self E (aeval x F)⁻¹
  obtain ⟨π, rational⟩ := ht.exists_placeOver_mem_range (hS.union hS')
  let y := π.toSpecialization ∘ x
  obtain ⟨finite : ∀ i, x i ∈ π.ring, degree : finrank k (adjoin k (range y)) ≤ finrank E M⟩ :=
    at_x π fun c hc ↦ rational c (.inl hc)
  have inverse : (aeval x F)⁻¹ ∈ π.ring := (at_inverse π fun c hc ↦ rational c (.inr hc)).1 ()
  refine ⟨y, π.specializesOver finite, ?_, degree.trans_eq' ?_⟩
  · calc aeval y F = π.toSpecialization (aeval x F) := (π.toSpecialization_aeval finite F).symm
      _ ≠ 0 := π.toSpecialization.map_ne_zero (π.isAlgHomOn.aeval_mem finite F) inverse ne
  ·
    rw [(equivMap _ ((algebraicClosure k L)).val).toLinearEquiv.finrank_eq, adjoin_map, ← range_comp]
    rfl
end

-- Lib.Elimination.Coordinates.GenericAtLevel
section
theorem Algebra.exists_charZero_eq_toRatAlgebra (K : Type*) [Field K] [algebra : Algebra ℚ K] :
    ∃ _ : CharZero K, algebra = DivisionRing.toRatAlgebra :=
  ⟨charZero_of_charZero ℚ K, Subsingleton.elim _ _⟩
namespace FunctionField.AffineModel
open Set Size MvPolynomial
variable {K F : Type} [Field K] [Field F] {ν : Type} [Finite ν] {σ : GrowthScale} {s t r r' : ℕ}
  {z : Specialization K F} {f g : K} {Y : Set K}
  {k : Type} [Field k] {𝔠 : Finset k} [Algebra k K] {X : AffineModel k K ν 𝔠}
variable (X σ s t z) in
structure IsGenericAtLevel : Prop extends X.IsSmallModel σ s where
  absorbs : σ.Absorbs id
  generic : z.IsGenericUpTo (σ t) (algebraMap k K '' 𝔠 ∪ range X.parameters)
section
open FunctionField.Specialization IntermediateField
variable [CharZero k] (hσ : σ.Absorbs id)
include hσ
section Spreading
variable {E : Type} [Field E] [Algebra F E] {z : Specialization k F} {p : ν → E}
theorem IsSmallModel.exists_restrict (hX : X.IsSmallModel σ s) {B : Set k} (hB : ↑𝔠 ⊆ B)
    (tame : z.IsGenericUpTo (σ (t + 120)) B) {M : Type} [Field M] [Algebra F M]
    {π : Specialization K M} (above : π.LiesOver z)
    (generic : π.IsGenericUpTo (σ (t + 120)) (algebraMap k K '' B ∪ range X.parameters))
    {φ : E →ₐ[F] M} (value : π ∘ X.x = φ ∘ p) (le : s ≤ t := by omega) :
    ∃ z' : Specialization K E, z'.LiesOver z ∧ z' ∘ X.x = p ∧
      z'.IsGenericUpTo (σ t) (algebraMap k K '' B ∪ range X.parameters) ∧
        ∀ a ∈ z'.domain, φ (z' a) = π a := by
  have := Fintype.ofFinite ν
  obtain ⟨z', agree : ∀ a ∈ z'.domain, φ (z' a) = π a,
      mem_domain : ∀ a ∈ π.domain, π a ∈ range φ → a ∈ z'.domain⟩ := π.exists_map_eq φ.toRingHom
  have restrict {a b} (mem : a ∈ π.domain) (eq : π a = φ b) : a ∈ z'.domain ∧ z' a = b :=
    have mem' : a ∈ z'.domain := mem_domain a mem ⟨b, eq.symm⟩
    ⟨mem', φ.injective ((agree a mem').trans eq)⟩
  have liesOver : z'.LiesOver z := fun a ha ↦ restrict (above a ha).1 (by simp [(above a ha).2])
  let P := algebraMap k K '' B ∪ range X.parameters
  let S := smallPolyRoots (σ t) P
  have x_mem (i) : X.x i ∈ S :=
    smallPolyRoots_mono (σ.mono le) (union_subset_union_left _ (image_mono hB)) (hX.x_mem i)
  have defined : S ⊆ π.domain := generic.mono (by (focus (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)))) le_rfl
  have point : z' ∘ X.x = p :=
    funext fun i ↦ (restrict (defined (x_mem i)) (congrFun value i)).2
  refine ⟨z', liesOver, point, fun a (ha : a ∈ S) ↦ mem_domain a (defined ha) ?_, agree⟩
  have family : IsSmallFamily σ (t + 1) B (insert a (range X.x)) :=
    .of_algebraicIndependent X.basis.1 (by (focus have := (hX.card_fin_le); open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))) (toFinite _)
      (by (focus have := (hX.card_le); open Size in ((try unfold smallPolysOver at *); (with_reducible refine (Set.ncard_insert_le _ _).trans ?_); (with_reducible apply GrowthScale.add_le_dim); (with_reducible refine (Set.ncard_range_le_card _).trans ?_); (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; exact GrowthScale.le_dim_of_le_add_two (by omega)))) (by (focus open Size in ((with_reducible apply Set.insert_subset); (with_reducible apply mem_smallPolyRoots_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible refine Set.range_subset_iff.2 ?_); (with_reducible intro _); (with_reducible apply mem_smallPolyRoots_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)))
  have on_B : z.IsGenericUpTo (σ (t + 101)) B := tame.mono (by (focus (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)))) le_rfl
  have on_x : π.IsGenericUpTo (σ (t + 101)) (algebraMap k K '' B ∪ range X.x) :=
    generic.of_subset_smallPolyRoots (r := t) hσ (by (focus open Size in ((with_reducible apply Set.union_subset); intro _ _; refine mem_smallPolyRoots_of_mem ?_; simp [*]; (with_reducible refine Set.range_subset_iff.2 ?_); (with_reducible intro _); (with_reducible apply mem_smallPolyRoots_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)))
  have rational : π a ∈ adjoin F (π '' range X.x) :=
    above.map_mem_adjoin hσ family on_B on_x (X.adjoin_x.ge trivial)
  have field : adjoin F (π '' range X.x) ≤ φ.fieldRange := by
    simp [← range_comp, value, range_subset_iff]
  exact field rational
theorem exists_isGenericAtLevel_liesOver (tame : z.IsGenericUpTo (σ (t + 121)) 𝔠)
    (few : Nat.card ν + 𝔠.card ≤ σ.dim s) {n : ℕ} {T : Fin n → ν}
    (root : ∀ i, p i ∈ smallPolyRoots (σ s) (algebraMap F E '' (z '' 𝔠) ∪ range (p ∘ T)))
    (free : ¬ HasSmallRelation (σ (t + 120)) (algebraMap F E '' (z '' 𝔠)) (p ∘ T))
    (le : s ≤ t := by omega) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra k K)
      (X : AffineModel k K ν 𝔠) (z' : Specialization K E),
      X.IsGenericAtLevel σ s t z' ∧
      z'.LiesOver z ∧
      z' ∘ X.x = p ∧
      ∃ dim : X.n = n, X.basisIndex = T ∘ Fin.cast dim := by
  let M := AlgebraicClosure E
  let φ := IsScalarTower.toAlgHom F E M
  let q := φ ∘ p
  let A := algebraMap F M '' (z '' 𝔠)
  replace root (i) : q i ∈ smallPolyRoots (σ s) (A ∪ range (q ∘ T)) := by
    simpa only [image_union, image_image φ.toRingHom, ← range_comp] using!
      (map_mem_smallPolyRoots_iff φ.toRingHom.injective).2 (root i)
  replace free : ¬ HasSmallRelation (σ (t + 120)) A (q ∘ T) := by
    rwa [← hasSmallRelation_map_iff φ.toRingHom.injective, image_image φ.toRingHom] at free
  obtain ⟨Ω, _, _, _, u, hu : AlgebraicIndependent k u⟩ :=
    exists_isAlgClosed_algebraicIndependent (Fin n) k
  let P := algebraMap k Ω '' 𝔠 ∪ range u
  obtain ⟨π, above : π.LiesOver z, value : π ∘ u = q ∘ T,
      generic : π.IsGenericUpTo (σ (t + 120)) P⟩ :=
    tame.exists_liesOver_of_not_hasSmallRelation hu free
  have image : π '' P = A ∪ range (q ∘ T) := by
    rw [image_union, above.image tame.subset, ← range_comp, value]
  obtain ⟨w, rfl : w ∘ T = u, point : π ∘ w = q, w_mem : ∀ i, w i ∈ smallPolyRoots (σ s) P⟩ :=
    generic.exists_point_comp_eq subset_union_right value (by rwa [image])
  let K := adjoin k (range w)
  let x (i) : K := ⟨w i, subset_adjoin k _ ⟨i, rfl⟩⟩
  let P' := algebraMap k K '' 𝔠 ∪ range (x ∘ T)
  have parameters : algebraMap K Ω '' P' = P := image_union_range
  have x_mem (i) : x i ∈ smallPolyRoots (σ s) P' :=
    (map_mem_smallPolyRoots_iff (algebraMap K Ω).injective).1 (parameters ▸ w_mem i)
  have top : adjoin k (range x) = ⊤ := adjoin_range_coord_eq_top k w
  have basis : IsTranscendenceBasis k (x ∘ T) :=
    isTranscendenceBasis_of_mem_smallPolyRoots (.of_comp K.val hu) top (range_subset_iff.2 x_mem)
  let X : AffineModel k K ν 𝔠 := ⟨n, x, T, top, basis⟩
  have hX : X.IsSmallModel σ s := ⟨few, x_mem⟩
  let π' := π.comp (ofRingHom (algebraMap K Ω))
  have above' : π'.LiesOver z := fun a ha ↦ ⟨⟨trivial, (above a ha).1⟩, (above a ha).2⟩
  have generic' : π'.IsGenericUpTo (σ (t + 120)) P' :=
    (isGenericUpTo_ofRingHom _).comp (generic.mono le_rfl parameters.le)
  obtain ⟨z', liesOver : z'.LiesOver z, value' : z' ∘ X.x = p,
      defined : z'.IsGenericUpTo (σ t) P', -⟩ :=
    hX.exists_restrict hσ subset_rfl (tame.mono (by (focus (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)))) le_rfl) above' generic' point
  exact ⟨K, _, _, X, z', ⟨hX, hσ, defined⟩, liesOver, value', rfl, rfl⟩
theorem exists_isGenericAtLevel_liesOver_comp_eq (few : Nat.card ν + 𝔠.card ≤ σ.dim s) (c : ℕ)
    (tame : z.IsGenericUpTo (σ (s + (c + 120) * Nat.card ν + c + 121)) 𝔠) (p : ν → E) :
    ∃ t ∈ Icc s (s + (c + 120) * Nat.card ν), ∃ (K : Type) (_ : Field K) (_ : Algebra k K)
      (X : AffineModel k K ν 𝔠) (z' : Specialization K E),
      X.IsGenericAtLevel σ t (t + c) z' ∧ z' ∘ X.x = p ∧ z'.LiesOver z := by
  let A := algebraMap F E '' (z '' 𝔠)
  obtain ⟨t, level : t ∈ Icc s (s + (c + 120) * Nat.card ν), d, T, -,
      root : ∀ i, p i ∈ smallPolyRoots (σ t) (A ∪ range (p ∘ T)),
      free : ¬ HasSmallRelation (σ (t + (c + 120))) A (p ∘ T)⟩ :=
    exists_comp_not_hasSmallRelation σ.mono (σ.one_le s) (fun _ ↦ A) p (c + 120)
  have base : z.IsGenericUpTo (σ (t + c + 121)) 𝔠 := tame.mono (σ.mono (by grind)) le_rfl
  obtain ⟨K, _, _, X, z', generic, above, value, -⟩ := exists_isGenericAtLevel_liesOver hσ base
    (σ.le_dim_of_level_le few level.1) root (by rwa [add_assoc])
  exact ⟨t, level, K, _, _, X, z', generic, value, above⟩
end Spreading
variable [Algebra k F] {y : ν → F}
theorem exists_isGenericAtLevel_isAlgHomOn (few : Nat.card ν + 𝔠.card ≤ σ.dim s)
    {n : ℕ} {T : Fin n → ν}
    (root : ∀ i, y i ∈ smallPolyRoots (σ s) (algebraMap k F '' 𝔠 ∪ range (y ∘ T)))
    (free : ¬ HasSmallRelation (σ (t + 120)) (algebraMap k F '' 𝔠) (y ∘ T))
    (le : s ≤ t := by omega) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra k K)
      (X : AffineModel k K ν 𝔠) (z : Specialization K F),
      X.IsGenericAtLevel σ s t z ∧
      IsAlgHomOn k z z.domain ∧
      z ∘ X.x = y ∧
      ∃ dim : X.n = n, X.basisIndex = T ∘ Fin.cast dim := by
  simpa only [liesOver_id_iff] using
    exists_isGenericAtLevel_liesOver hσ (isGenericUpTo_ofRingHom (.id k)) few (p := y) (T := T)
      (by simpa using root) (by simpa using free) le
theorem IsSmallModel.exists_isGenericAtLevel (hX : X.IsSmallModel σ s)
    (hy : SpecializesOver k X.x y)
    (free : ¬ HasSmallRelation (σ (t + 120)) (algebraMap k F '' 𝔠) (y ∘ X.basisIndex))
    (le : s ≤ t := by omega) :
    ∃ z, X.IsGenericAtLevel σ s t z ∧ z ∘ X.x = y ∧ IsAlgHomOn k z z.domain := by
  let φ := IsScalarTower.toAlgHom k F (AlgebraicClosure F)
  rw [← hasSmallRelation_map_iff φ.toRingHom.injective, image_image] at free
  obtain ⟨π, value : π.toSpecialization ∘ X.x = φ ∘ y,
      tame : π.toSpecialization.IsGenericUpTo (σ (t + 120)) _⟩ :=
    (hy.trans (.algHom_comp y φ)).exists_isGenericUpTo free
  obtain ⟨z, liesOver, point : z ∘ X.x = y, generic, -⟩ := hX.exists_restrict hσ subset_rfl
    (subset_univ _) (liesOver_id_iff.2 π.isAlgHomOn) tame value
  exact ⟨z, ⟨hX, hσ, generic⟩, point, liesOver_id_iff.1 liesOver⟩
variable (k) in
theorem exists_isGenericAtLevel_comp_eq (card : Nat.card ν ≤ σ.dim s) (c : ℕ) (y : ν → F) :
    ∃ t ∈ Icc s (s + (c + 120) * Nat.card ν), ∃ (K : Type) (_ : Field K) (_ : Algebra k K)
      (X : AffineModel k K ν) (z : Specialization K F), X.IsGenericAtLevel σ t (t + c) z ∧
        z ∘ X.x = y ∧ IsAlgHomOn k z z.domain := by
  simpa only [liesOver_id_iff] using
    exists_isGenericAtLevel_liesOver_comp_eq hσ (𝔠 := ∅) card c (isGenericUpTo_ofRingHom (.id k)) y
end
theorem IsGenericAtLevel.exists_liesOver_comp_eq [CharZero k] {μ : Type} [Finite μ] {c : ℕ}
    (tame : X.IsGenericAtLevel σ s (s + (c + 120) * Nat.card μ + c + 121) z)
    (few : Nat.card (μ ⊕ ν) + 𝔠.card ≤ σ.dim s) (p : μ → F) :
    ∃ t ∈ Icc s (s + (c + 120) * Nat.card μ),
    ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (_ : Algebra K L) (_ : IsScalarTower k K L)
      (W : AffineModel k L (μ ⊕ ν) 𝔠) (z' : Specialization L F),
      W.IsGenericAtLevel σ t (t + c) z' ∧
      z'.LiesOver z ∧
      z' ∘ W.x ∘ .inl = p ∧
      W.x ∘ .inr = algebraMap K L ∘ X.x := by
  classical
  have := Algebra.charZero_of_charZero k K
  let 𝔟 := 𝔠.image (algebraMap k K) ∪ Finset.univ.image X.parameters
  have coe_𝔟 : ↑𝔟 = algebraMap k K '' 𝔠 ∪ range X.parameters := by
    rw [Finset.coe_union, Finset.coe_image, Fintype.coe_image_univ]
  have few_𝔟 : Nat.card μ + 𝔟.card ≤ σ.dim s := by
    grw [Finset.card_union_le, Finset.card_image_le, Finset.card_image_le, Finset.card_fin,
      X.n_le_card, ← few, Nat.card_sum, add_assoc, add_comm 𝔠.card]
  obtain ⟨t, level, L, _, _, Y, z', fibre : Y.IsGenericAtLevel σ t (t + c) z', value, above⟩ :=
    exists_isGenericAtLevel_liesOver_comp_eq tame.absorbs few_𝔟 c (coe_𝔟 ▸ tame.generic) p
  algebraize [(algebraMap K L).comp (algebraMap k K)]
  let W : AffineModel k L (μ ⊕ ν) 𝔠 :=
    { n := Y.n + X.n
      x := Sum.elim Y.x (algebraMap K L ∘ X.x)
      basisIndex := Sum.map Y.basisIndex X.basisIndex ∘ finSumFinEquiv.symm
      adjoin_x := by
        rw [Sum.elim_range, union_comm, range_comp]
        exact IntermediateField.adjoin_image_union_eq_top X.adjoin_x Y.adjoin_x
      basis := by
        rw [← Function.comp_assoc, Sum.elim_comp_map]
        exact (X.basis.sumElim_comp Y.basis).comp_equiv _ }
  have same : algebraMap k L '' 𝔠 ∪ range W.parameters =
      algebraMap K L '' 𝔟 ∪ range Y.parameters := by
    simp [W, coe_𝔟, parameters, ← Function.comp_assoc, Sum.elim_comp_map, image_union, image_image,
      range_comp, union_assoc, union_comm (Y.x '' _), ← IsScalarTower.algebraMap_apply]
  have x_mem : ∀ i, W.x i ∈ Y.smallFunctions σ t := Sum.rec fibre.x_mem fun i ↦
    image_smallPolyRoots_subset ⟨_, coe_𝔟 ▸ (tame.1.mono level.1).x_mem i, rfl⟩
  have model : W.IsSmallModel σ t :=
    ⟨σ.le_dim_of_level_le few level.1, by rwa [smallFunctions, same]⟩
  exact ⟨t, level, L, _, _, _, ‹_›, W, z', ⟨model, tame.absorbs, same ▸ fibre.generic⟩,
    above, value,
    rfl⟩
open FunctionField.Specialization in
theorem exists_isGenericAtLevel_smallPolyRoots [CharZero F] (hσ : σ.Absorbs id) {B : Set F}
    [Finite B] (card : B.ncard ≤ σ.dim s) (c : ℕ) :
    ∃ t ∈ Icc (s + 10) (s + 10 + (c + 130) * B.ncard),
    ∃ (K : Type) (_ : Field K) (_ : CharZero K)
      (X : AffineModel ℚ K (smallPolyRoots (σ s) B)) (z : Specialization K F),
      X.IsGenericAtLevel σ t (t + c) z ∧
      z ∘ X.x = (↑) ∧
      (∀ i, z (X.x (X.basisIndex i)) ∈ B) ∧
      IsAlgHomOn ℚ z z.domain := by
  obtain ⟨r, ⟨le_r : s ≤ r, r_le : r ≤ s + (c + 130) * B.ncard⟩, d, T₀, -, root_B, free⟩ :=
    exists_comp_not_hasSmallRelation σ.mono (σ.one_le s) (fun _ ↦ ∅) ((↑) : B → F) (c + 130) B.ncard
  set R := smallPolyRoots (σ s) B
  let T (i) : R := ⟨T₀ i, mem_smallPolyRoots_of_mem (T₀ i).2⟩
  let t := r + 10
  have root (a : R) : ↑a ∈ smallPolyRoots (σ t) (∅ ∪ range ((↑) ∘ T) : Set F) :=
    mem_smallPolyRoots_trans (toFinite B) (by (focus (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)) a.2 fun b hb ↦ root_B ⟨b, hb⟩
  have free_T : ¬ HasSmallRelation (σ (t + c + 120)) (∅ : Set F) ((↑) ∘ T) :=
    (by omega : r + (c + 130) = t + c + 120) ▸ free
  have count : R.ncard ≤ σ (s + 6) :=
    (ncard_le_of_subset_smallPolyRoots hσ (toFinite B) card subset_rfl).2
  have few : Nat.card R ≤ σ.dim t :=
    σ.le_dim_of_level_le (hσ.le_dim_succ_of_le_size count) (by omega)
  obtain ⟨K, _, _, X, z, generic, hom, value, rfl, basis : X.basisIndex = T⟩ :=
    exists_isGenericAtLevel_isAlgHomOn (k := ℚ) (𝔠 := ∅) (t := t + c) hσ few
      (by simpa using root) (by simpa using free_T)
  obtain ⟨_, rfl⟩ := Algebra.exists_charZero_eq_toRatAlgebra K
  refine ⟨t, ⟨by omega, by omega⟩, K, _, _, X, z, generic, value, fun i ↦ ?_, hom⟩
  rw [basis]
  exact mem_of_eq_of_mem (congrFun value _) (T₀ i).2
theorem IsSmallModel.aeval_mem_smallFunctions (hX : X.IsSmallModel σ s) (hσ : σ.Absorbs id)
    {P : MvPolynomial ν k}
    (hP : P ∈ smallPolysOver (σ s) (smallPolyRoots (σ s) 𝔠) ν) :
    aeval X.x P ∈ X.smallFunctions σ (s + 20) :=
  aeval_mem_smallPolyRoots hσ hP image_smallPolyRoots_subset hX.x_mem
theorem IsSmallModel.comp_mem {Ω : Type} [Field Ω] [Algebra k Ω] {A : Set (ν → Ω)}
    (hX : X.IsSmallModel σ s) (hσ : σ.Absorbs id)
    (hA : IsConstructibleOfSize (σ s) (algebraMap k Ω '' smallPolyRoots (σ s) 𝔠) A)
    {R : Subalgebra k K} (φ ψ : R →ₐ[k] Ω) (defined : X.smallFunctions σ (s + 30) ⊆ R)
    {x : ν → R} (hx : R.val ∘ x = X.x) : φ ∘ x ∈ A → ψ ∘ x ∈ A := by
  let U := algebraMap k R '' smallPolyRoots (σ s) 𝔠 ∪ range x
  have small : R.val '' U ⊆ X.smallFunctions σ s := by
    rw [image_union, image_image, ← range_comp, hx]
    exact union_subset image_smallPolyRoots_subset (range_subset_iff.2 hX.x_mem)
  have unit : ∀ a ∈ smallPolyValues (σ s) U, a ≠ 0 → IsUnit a :=
    R.toSubring.isUnit_of_smallPolyRoots_subset
      fun a ha ↦ defined (mem_smallPolyRoots_of_subset_smallPolyRoots hσ ha small)
  have alike : SameSmallRelations (σ s) ((fun a ↦ (φ a, ψ a)) '' U) :=
    sameSmallRelations_image_of_isUnit φ.toRingHom ψ.toRingHom unit
  exact hA _ _ (by simpa [U, image_union, image_image, graphOn, ← range_comp'] using! alike)
namespace IsGenericAtLevel
variable (h : X.IsGenericAtLevel σ s t z)
include h
theorem mono (le : s ≤ r) : X.IsGenericAtLevel σ r t z :=
  ⟨h.toIsSmallModel.mono le, h.absorbs, h.generic⟩
theorem mem_domain (hf : f ∈ X.smallFunctions σ r) (hr : r ≤ t := by omega) : f ∈ z.domain :=
  h.generic (smallFunctions_mono hr hf)
theorem map_ne_zero (hf : f ∈ X.smallFunctions σ r) (ne : f ≠ 0)
    (hr : r + 100 ≤ t := by omega) : z f ≠ 0 :=
  z.map_ne_zero (h.mem_domain hf) (h.mem_domain (inv_mem_smallPolyRoots hf)) ne
theorem map_mul (hf : f ∈ X.smallFunctions σ r) (hg : g ∈ X.smallFunctions σ r')
    (hr : max r r' ≤ t := by omega) : z (f * g) = z f * z g :=
  z.map_mul (h.mem_domain hf) (h.mem_domain hg)
theorem map_pow (hf : f ∈ X.smallFunctions σ r) (n : ℕ) (hr : r ≤ t := by omega) :
    z (f ^ n) = z f ^ n :=
  z.map_pow (h.mem_domain hf) n
theorem map_inv (hf : f ∈ X.smallFunctions σ r) (hr : r + 100 ≤ t := by omega) : z f⁻¹ = (z f)⁻¹ :=
  z.map_inv (h.mem_domain hf) (h.mem_domain (inv_mem_smallPolyRoots hf))
theorem map_div (hf : f ∈ X.smallFunctions σ r) (hg : g ∈ X.smallFunctions σ r')
    (hr : max r r' + 100 ≤ t := by omega) : z (f / g) = z f / z g :=
  z.map_div (h.mem_domain hf) (h.mem_domain hg) (h.mem_domain (inv_mem_smallPolyRoots hg))
theorem isGenericUpTo (hY : Y ⊆ X.smallFunctions σ r')
    (hr : max r r' + 100 ≤ t := by omega) : z.IsGenericUpTo (σ r) Y :=
  h.generic.of_subset_smallPolyRoots h.absorbs hY
theorem sameSmallRelations (hr : max r r' + 200 ≤ t := by omega) :
    SameSmallRelations (σ r) (graphOn z (X.smallFunctions σ r')) :=
  (h.isGenericUpTo (r := r + 1) subset_rfl).sameSmallRelations
theorem map_mem_smallPolyRoots_iff (hY : Y ⊆ X.smallFunctions σ r') (hf : f ∈ X.smallFunctions σ r')
    (hr : max r r' + 200 ≤ t := by omega) :
    z f ∈ smallPolyRoots (σ r) (z '' Y) ↔ f ∈ smallPolyRoots (σ r) Y :=
  have generic : z.IsGenericUpTo (σ (r + 1)) (X.smallFunctions σ r') := h.isGenericUpTo subset_rfl
  ⟨(generic.mem_smallPolyRoots_of_map_mem_smallPolyRoots (insert_subset hf hY) ·),
    ((generic.mono le_rfl hY).val_mem_smallPolyRoots ·)⟩
theorem eq_of_map_eq (hf : f ∈ X.smallFunctions σ r) (hg : g ∈ X.smallFunctions σ r')
    (eq : z f = z g) (hr : max r r' + 200 ≤ t := by omega) : f = g :=
  h.generic.injOn (s := max r r') (by omega) (by (focus open Size in ((with_reducible apply mem_smallPolyRoots_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))) (by (focus open Size in ((with_reducible apply mem_smallPolyRoots_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))) eq
theorem x_eq_one {i} (one : z (X.x i) = 1) (hs : s + 200 ≤ t := by omega) : X.x i = 1 :=
  h.eq_of_map_eq (h.x_mem i) (one_mem_smallPolyRoots (s := s)) (by simpa using one)
theorem aeval_eq_zero [Algebra k F] (hom : IsAlgHomOn k z z.domain) {P : MvPolynomial ν k}
    (hP : P ∈ smallPolysOver (σ s) (smallPolyRoots (σ s) 𝔠) ν) (zero : aeval (z ∘ X.x) P = 0)
    (hs : s + 200 ≤ t := by omega) : aeval X.x P = 0 :=
  have level : algebraMap k K '' smallPolyRoots (σ s) 𝔠 ∪ range X.x ⊆ X.smallFunctions σ s :=
    union_subset image_smallPolyRoots_subset (range_subset_iff.2 h.x_mem)
  (h.isGenericUpTo (r := s + 1) level).aeval_eq_zero hom hP zero
theorem map_mem_smallPolyRoots_of_isAlgebraic (hY : Y ⊆ X.smallFunctions σ r)
    (hf : f ∈ X.smallFunctions σ r) (algebraic : IsAlgebraic (IntermediateField.adjoin k Y) f)
    (hr : s ≤ r ∧ r + 200 ≤ t := by omega) :
    z f ∈ smallPolyRoots (σ (r + 17)) (z '' (algebraMap k K '' 𝔠 ∪ Y)) := by
  let B := algebraMap k K '' 𝔠 ∪ Y
  have root : f ∈ smallPolyRoots (σ (r + 17)) B :=
    (h.isSmallFamily h.absorbs subset_rfl hr.1).mem_smallPolyRoots_of_isAlgebraic hY hf algebraic
  have generic : z.IsGenericUpTo (σ (r + 18)) B :=
    h.isGenericUpTo (union_subset (fun _ ↦ mem_smallPolyRoots_of_mem ∘ .inl) hY)
  exact generic.val_mem_smallPolyRoots root
open IntermediateField in
theorem algebraicIndependent_adjoin (hY : Y ⊆ X.smallFunctions σ s) {κ : Type} {u : κ → K}
    (hu : ∀ i, u i ∈ X.smallFunctions σ s)
    (free : ¬ HasSmallRelation (σ (s + 17)) (z '' (algebraMap k K '' 𝔠 ∪ Y)) (z ∘ u))
    (hs : s + 200 ≤ t := by omega) : AlgebraicIndependent (adjoin k Y) u := by
  refine algebraicIndependent_of_finite_type' Subtype.val_injective
    fun J _ _ i (other : i ∉ J) algebraic ↦ free ?_
  have over_k : IsAlgebraic (adjoin k (Y ∪ u '' J)) (u i) :=
    adjoin_adjoin_left k Y _ ▸ isAlgebraic_adjoin_iff.2 algebraic
  have members : Y ∪ u '' J ⊆ X.smallFunctions σ s := by grind
  have value_root :
      z (u i) ∈ smallPolyRoots (σ (s + 17)) (z '' (algebraMap k K '' 𝔠 ∪ (Y ∪ u '' J))) :=
    h.map_mem_smallPolyRoots_of_isAlgebraic members (hu i) over_k
  exact .of_mem_smallPolyRoots (i := i) (smallPolyRoots_mono le_rfl (by grind) value_root)
end IsGenericAtLevel
end FunctionField.AffineModel
open Set Size in
theorem FunctionField.Specialization.IsGenericUpTo.exists_liesOver_map_mem_smallPolyRoots
    {L F Ω κ : Type} (E : Type) [Field L] [Field F]
    [Field Ω] [Field E] [IsAlgClosed E] [CharZero E] [Algebra L Ω] [Algebra F E] [Fintype κ]
    {σ : GrowthScale} {s : ℕ} {f : Specialization L F} {A : Set L} [Finite A]
    (tame : f.IsGenericUpTo (σ (s + 21)) A) (hσ : σ.Absorbs id)
    (few : A.ncard + Fintype.card κ ≤ σ s) {u : κ → Ω}
    (hu : AlgebraicIndependent L u) :
    ∃ π : Specialization Ω E, π.LiesOver f ∧
      π.IsGenericUpTo (σ s) (algebraMap L Ω '' A ∪ range u) ∧
      ∀ Y ⊆ smallPolyRoots (σ s) A, ∀ g ∈ smallPolyRoots (σ s) (algebraMap L Ω '' Y ∪ range u),
        π g ∈ smallPolyRoots (σ (s + 40)) (algebraMap F E '' (f '' Y)) := by
  have card : (algebraMap F E '' (f '' A)).ncard + Fintype.card κ ≤ σ (s + 20) := by
    grw [image_image, ncard_image_le, few]
    (focus (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)))
  obtain ⟨c, c_le : ∀ q, c q ≤ σ (s + 30), free⟩ :=
    exists_not_hasSmallRelation_natCast hσ (toFinite _) card
  let withU (Y : Set L) := algebraMap L Ω '' Y ∪ range u
  obtain ⟨π, above, value : π ∘ u = (↑) ∘ c, tame_A : π.IsGenericUpTo (σ (s + 20)) (withU A)⟩ :=
    tame.exists_liesOver_of_not_hasSmallRelation hu free
  refine ⟨π, above, tame_A.mono (by (focus (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)))) le_rfl,
    fun Y hY g (hg : g ∈ smallPolyRoots (σ s) (withU Y)) ↦ ?_⟩
  have subset : withU Y ⊆ smallPolyRoots (σ s) (withU A) := image_union_subset_smallPolyRoots hY
  have root : π g ∈ smallPolyRoots (σ s) (π '' withU Y) :=
    (tame_A.of_subset_smallPolyRoots (s := s + 1) hσ subset).val_mem_smallPolyRoots hg
  have values : π '' withU Y ⊆ smallPolyValues (σ (s + 38)) (algebraMap F E '' (f '' Y)) := by
    rw [image_union, above.image fun a ha ↦ tame (by (focus have := (hY ha); open Size in ((try unfold smallPolysOver at *); (with_reducible apply mem_smallPolyRoots_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))), ← range_comp, value]
    exact union_subset (fun _ ↦ mem_smallPolyValues_of_mem)
      (range_subset_iff.2 fun q ↦ natCast_mem_smallPolyValues (by (focus (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)))
  exact mem_smallPolyRoots_of_subset_smallPolyValues
    (mem_smallPolyRoots_of_le root (by omega)) values
end

-- Lib.Elimination.Coordinates.Frame
section
open Set Size
variable {k L κ ν : Type} [Field k] [Field L] [Algebra k L] {σ : GrowthScale} {s : ℕ}
namespace FunctionField
namespace AffineModel
variable {𝔠 : Finset k} [Finite ν] {X : AffineModel k L ν 𝔠}
variable (Δ : Set (ValuationSubring L)) (O : ValuationSubring L)
variable (X σ s) in
structure IsSmallLogFrame (u : Fin X.n → L) : Prop where
  basis : IsTranscendenceBasis k u
  mem_smallFunctions (l) : u l ∈ X.smallFunctions σ (s + 1100)
  valuation_eq_one : HasPolesAlong (X.smallFunctions σ s ∩ O) Δ → ∀ l, O.valuation (u l) = 1
variable {Δ O} in
theorem IsSmallLogFrame.of_inter_eq {u t} {V : ValuationSubring L}
    (frame : X.IsSmallLogFrame σ s Δ V u)
    (twin : X.smallFunctions σ t ∩ V = X.smallFunctions σ t ∩ O) (le : s + 1110 ≤ t := by omega) :
    X.IsSmallLogFrame σ s Δ O u := by
  refine { frame with valuation_eq_one far l := ?_ }
  rw [← inter_eq_inter_mono_left twin (smallFunctions_mono (by omega))] at far
  obtain ⟨ne, mem, inv_mem⟩ := V.valuation_eq_one_iff_isUnitIn.1 (frame.valuation_eq_one far l)
  have small := frame.mem_smallFunctions l
  exact O.valuation_eq_one_iff_isUnitIn.2
    ⟨ne, (twin.le ⟨by (focus open Size in ((with_reducible apply mem_smallPolyRoots_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)), mem⟩).2,
      (twin.le ⟨by (focus have := (inv_mem_smallPolyRoots small); open Size in ((try unfold smallPolysOver at *); (with_reducible apply mem_smallPolyRoots_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)), inv_mem⟩).2⟩
end AffineModel
end FunctionField
end
