import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M087

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- Lib.Elimination.Ideal.Relation
section
open MvPolynomial Set
namespace Uniform
variable {k K L ν μ : Type*} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
  {b d e : ℕ} {x : ν → K} {A : Set (ν → L)}
variable (k b x A) in
def IsDenseUpToDegree : Prop := ∀ Q ∈ vanishingIdeal k A, Q.totalDegree ≤ b → aeval x Q = 0
theorem IsDenseUpToDegree.mono {b' : ℕ} {A' : Set (ν → L)} (h : IsDenseUpToDegree k b x A)
    (le : b' ≤ b) (subset : A ⊆ A') : IsDenseUpToDegree k b' x A' :=
  fun Q vanishes degree ↦ h Q (vanishingIdeal_anti_mono subset vanishes) (degree.trans le)
theorem IsDenseUpToDegree.polynomialImage (h : IsDenseUpToDegree k b x A)
    {u : μ → MvPolynomial ν k} (degree_u : ∀ m, (u m).totalDegree ≤ d) (le : e * d ≤ b) :
    IsDenseUpToDegree k e (aeval x <| u ·) ((fun y m ↦ aeval y (u m)) '' A) :=
      fun Q vanishes degree ↦ by
  have degree_le : (bind₁ u Q).totalDegree ≤ b :=
    (totalDegree_aeval_le_mul degree_u Q).trans (by grw [degree, le])
  rw [← aeval_bind₁]
  exact h _ (fun y hy ↦ (aeval_bind₁ ..).trans (vanishes _ ⟨y, hy, rfl⟩)) degree_le
theorem IsDenseUpToDegree.linearImage [Fintype ν] {w : ν → L} (h : IsDenseUpToDegree k d x {w})
    (c : μ → ν → k) : IsDenseUpToDegree k d (∑ i, c · i • x i) {(∑ i, c · i • w i)} := by
  have linear (m) : (∑ i, c m i • X i : MvPolynomial ν k).totalDegree ≤ 1 :=
    totalDegree_finsetSum_le fun i _ ↦ (totalDegree_smul_le _ _).trans (totalDegree_X i).le
  simpa using h.polynomialImage linear (mul_one d).le
end Uniform
section
namespace Size
end Size
open Size
open Uniform
variable {k K : Type*} [Field k] [Field K] [Algebra k K] {σ : GrowthScale} {s g : ℕ}
variable {S : Set k} {W Y : Set K} {a : K}
theorem Polynomial.Monic.eq_neg_sum_coeff_mul_inv_pow {p : Polynomial K} (monic : p.Monic)
    (root : p.IsRoot a) (ne : a ≠ 0) :
    a = -∑ i ∈ .range p.natDegree, p.coeff i * a⁻¹ ^ (p.natDegree - (i + 1)) := by
  set d := p.natDegree
  have equation : ∑ i ∈ .range d, p.coeff i * a ^ i = -a ^ d := by
    rw [monic.as_sum] at root
    simpa [Polynomial.eval_finsetSum, add_eq_zero_iff_eq_neg'] using root
  have power (i) (hi : i ∈ Finset.range d) : a ^ i * (a / a ^ d) = a⁻¹ ^ (d - (i + 1)) := by
    rw [inv_pow_sub₀ ne (by simpa using hi)]
    field
  calc a = -(-a ^ d * (a / a ^ d)) := by field
    _ = _ := by simp +contextual only [← equation, Finset.sum_mul, mul_assoc, power]
theorem Size.IsSmallFamily.exists_relation_of_not_algebraicIndependent (h : IsSmallFamily σ s S W)
    {ι : Type*} [Finite ι] {l : ι → K} (linear : ∀ i, l i ∈ Submodule.span k W)
    (dependent : ¬ AlgebraicIndependent k l) :
    ∃ P : MvPolynomial ι k, P ≠ 0 ∧ P.totalDegree ≤ σ (s + 23) ∧ aeval l P = 0 := by
  have small (i) : l i ∈ smallPolyValues (σ (s + 2)) (algebraMap k K '' univ ∪ W) := by
    have card := h.ncard_le
    lift W to Finset K using h.finite
    obtain ⟨c, -, eq⟩ := Submodule.mem_span_finset.1 (linear i)
    simp only [← eq, Algebra.smul_def, ncard_coe_finset] at card ⊢
    (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply sum_mem_smallPolyValues); apply GrowthScale.le_two_pow_of_le; (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible intro _); (with_reducible intro _); (with_reducible apply mul_mem_smallPolyValues); refine mem_smallPolyValues_of_mem ?_; simp [*]; refine mem_smallPolyValues_of_mem ?_; simp [*]))
  have family : IsSmallFamily σ (s + 3) univ W := h.mono le_self_add (subset_univ S) subset_rfl
  obtain ⟨n, u, free, few, root⟩ := family.exists_parameters
  have roots (i) : l i ∈ smallPolyRoots (σ (s + 13)) (algebraMap k K '' univ ∪ range u) :=
    mem_smallPolyRoots_trans h.finite family.ncard_le
      (mem_smallPolyRoots_of_mem_smallPolyValues (small i)) root
  exact (hasSmallRelation_of_mem_smallPolyRoots free
    (by (focus simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]; (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)) roots dependent).exists_totalDegree_le
variable [Infinite k]
theorem specializesOver_of_relations {ι F : Type*} [Fintype ι] [Field F] [IsAlgClosed F]
    [Algebra k F] {w : ι → K} {p : ι → F} {d : ℕ}
    (related : ∀ (ν : Type) [Fintype ν] (y : ν → K), (∀ o, y o ∈ Submodule.span k (range w)) →
      pointDim k w < Fintype.card ν → ∃ P : MvPolynomial ν k, P ≠ 0 ∧ P.totalDegree ≤ d ∧
        aeval y P = 0)
    (hp : IsDenseUpToDegree k d p {w}) : SpecializesOver k w p := by
  classical
  obtain ⟨n, c, free, integral⟩ := exists_linear_noetherNormalization k w
  let forms (u : ι → k) (o : Option (Fin n)) := o.elim u c
  let x (u o) := ∑ i, forms u o i • w i
  let ξ (u) (z : ι → F) (o) := ∑ i, forms u o i • z i
  have equation (u) : ∃ Q, (optionEquivLeft k _ Q).Monic ∧ ∀ P, aeval (x u) P = 0 ↔ Q ∣ P := by
    have values : x u = (·.elim (∑ i, u i • w i) (∑ i, c · i • w i)) :=
      funext (Option.rec rfl fun _ ↦ rfl)
    exact values ▸ exists_monic_forall_aeval_eq_zero_iff_dvd free <|
      IsIntegral.sum _ fun i _ ↦ (integral i).smul (u i)
  choose Q monic relation using equation
  have dim : pointDim k w ≤ pointDim k (∑ i, c · i • w i) := pointDim_le_of_isAlgebraic fun i ↦
    IntermediateField.isAlgebraic_adjoin_iff.2 (integral i).isAlgebraic
  have low (u) : (Q u).totalDegree ≤ d := by
    have many : pointDim k w < Fintype.card (Option (Fin n)) :=
      dim.trans_lt (by simp [free.pointDim_eq_card])
    obtain ⟨P, ne, degree, root⟩ := related _ (x u)
      (fun _ ↦ (Submodule.mem_span_range_iff_exists_fun k).2 ⟨_, rfl⟩) many
    exact (totalDegree_le_of_dvd_of_isDomain ((relation u P).1 root) ne).trans degree
  have holds (u) {z} (hz : IsDenseUpToDegree k d z {w}) : aeval (ξ u z) (Q u) = 0 :=
    hz.linearImage (forms u) (Q u) (by simpa using (relation u _).2 dvd_rfl) (low u)
  let η := (∑ i, c · i • p i)
  let Z := {z : ι → F | (∑ i, c · i • z i) = η ∧ IsDenseUpToDegree k d z {w}}
  have finite : Z.Finite := by
    let f (i) := (optionEquivLeft k _ (Q (Pi.single i 1))).map (aeval η).toRingHom
    have root (z) (hz : z ∈ Z) (i) : (f i).IsRoot (z i) := by
      have values : ξ (Pi.single i 1) z = (·.elim (z i) η) := by
        ext (_ | _) <;> simp [ξ, forms, ← hz.1, Pi.single_apply]
      have zero := holds (Pi.single i 1) hz.2
      rwa [values, aeval_optionElim] at zero
    exact (Finite.pi' fun i ↦ (f i).finite_setOfPred_isRoot ((monic _).map _).ne_zero).subset root
  obtain ⟨u, separates⟩ := finite.exists_injOn_sum_smul k
  have projection : SpecializesOver k (x u) (ξ u p) := by
    intro P root
    obtain ⟨V, rfl⟩ := (relation u P).1 root
    rw [map_mul, holds u hp, zero_mul]
  obtain ⟨π, hπ : ∀ o, x u o ∈ π.ring ∧ π.toSpecialization (x u o) = ξ u p o⟩ :=
    projection.exists_placeOver
  have regular (i) : w i ∈ π.ring :=
    isIntegral_adjoin_iff_forall_valuationSubring.1 (integral i) _ π.algebraMap_mem
      (range_subset_iff.2 fun j ↦ (hπ (some j)).1)
  let z (i) := π.toSpecialization (w i)
  have special : SpecializesOver k w z := π.specializesOver regular
  have same (o) : ξ u z o = ξ u p o :=
    (π.isAlgHomOn.map_sum_smul _ fun i _ ↦ regular i).symm.trans (hπ o).2
  have z_mem : z ∈ Z := ⟨funext (same <| some ·), fun Q root _ ↦ special Q (root w rfl)⟩
  exact separates z_mem ⟨rfl, hp⟩ (same none) ▸ special
theorem Size.IsSmallFamily.specializesOver_of_totalDegree_le (h : IsSmallFamily σ s S W) {ι F : Type*}
    [Fintype ι] [Field F] [Algebra k F] {w : ι → K} (hw : range w ⊆ Submodule.span k W) {p : ι → F}
    (hp : IsDenseUpToDegree k (σ (s + 70)) p {w}) : SpecializesOver k w p := by
  let φ := IsScalarTower.toAlgHom k F (AlgebraicClosure F)
  suffices SpecializesOver k w (φ ∘ p) from this.trans (.of_injective p φ φ.injective)
  refine specializesOver_of_relations (d := σ (s + 23)) (fun _ _ y linear many ↦ ?_)
    fun P root degree ↦ SpecializesOver.algHom_comp p φ P (hp P root (degree.trans (by (focus (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega))))))
  have dim : pointDim k y ≤ pointDim k w := pointDim_le_of_mem_adjoin fun j ↦
    IntermediateField.algebra_adjoin_le_adjoin k _ (Algebra.span_le_adjoin k _ (linear j))
  exact h.exists_relation_of_not_algebraicIndependent (Submodule.span_le.2 hw <| linear ·)
    fun free ↦ (dim.trans_lt many).ne free.pointDim_eq_card
omit [Infinite k]
variable [CharZero k]
theorem Size.IsSmallFamily.specializesOver (h : IsSmallFamily σ s S W) (hσ : σ.Absorbs id)
    {ι F : Type*} [Fintype ι] (card : Fintype.card ι ≤ σ.dim (s + 70)) [Field F] [Algebra k F]
    {w : ι → K} (hw : range w ⊆ W) {p : ι → F}
    (hp : ∀ P ∈ smallPolysOver (σ (s + 110)) (smallPolyRoots (σ (s + 122)) S) ι,
      aeval w P = 0 → aeval p P = 0) :
    SpecializesOver k w p := by
  set U := smallPolyRoots (σ (s + 122)) S
  have rel : HasSmallLinearRelations (σ (s + 72)) (smallPolyValues (σ (s + 108)) U)
      (smallPolyValues (σ (s + 72)) W) :=
    (h.hasSmallLinearRelations hσ le_self_add).mono (fun _ ↦ mem_smallPolyValues_of_mem) subset_rfl
  refine h.specializesOver_of_totalDegree_le (hw.trans Submodule.subset_span) fun R root deg ↦ ?_
  by_contra ne
  obtain ⟨Q, small, Q_ne, zero⟩ := rel.exists_aeval_eq_zero (smallPolyValues_mono (by (focus open Size in ((try unfold smallPolysOver at *); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega))))) hw)
    card deg (root w rfl) (aeval p).toLinearMap ne
  exact Q_ne (hp Q small zero)
theorem Size.IsSmallFamily.mem_smallPolyValues_of_isIntegral (h : IsSmallFamily σ s S (insert a Y))
    (inverse : a⁻¹ ∈ Y) (ha : IsIntegral (Algebra.adjoin k Y) a) :
    a ∈ smallPolyValues (σ (s + 40)) (algebraMap k K '' univ ∪ Y) := by
  obtain ⟨m, card : m ≤ σ.dim s, w, rfl⟩ :=
    h.finite.exists_le_range_eq h.ncard_le (subset_insert ..)
  obtain ⟨n, c, free, integral⟩ := exists_linear_noetherNormalization k w
  set y := fun j ↦ ∑ l, c j l • w l
  let x (o : Option (Fin n)) := o.elim a y
  obtain ⟨Q, monic, relation : ∀ R, aeval x R = 0 ↔ Q ∣ R⟩ :=
    exists_monic_forall_aeval_eq_zero_iff_dvd free
      (ha.of_adjoin_of_forall_isIntegral (forall_mem_range.2 integral))
  have root : aeval x Q = 0 := (relation Q).2 dvd_rfl
  have linear : ∀ o, x o ∈ Submodule.span k (insert a (range w))
    | none => Submodule.subset_span (mem_insert ..)
    | some _ => Submodule.sum_smul_mem _ _ fun l _ ↦ Submodule.subset_span (.inr ⟨l, rfl⟩)
  obtain ⟨R, ne, degree, zero⟩ := h.exists_relation_of_not_algebraicIndependent linear
    fun independent ↦ monic.ne_zero (by simp [independent.eq_zero_of_aeval_eq_zero Q root])
  have low : Q.totalDegree ≤ σ (s + 23) :=
    (totalDegree_le_of_dvd_of_isDomain ((relation R).1 zero) ne).trans degree
  set P := optionEquivLeft k (Fin n) Q
  let p := P.map (aeval y).toRingHom
  have degree_le : p.natDegree ≤ σ (s + 23) := by
    grw [Polynomial.natDegree_map_le, natDegree_optionEquivLeft, degreeOf_le_totalDegree, low]
  let U := algebraMap k K '' univ ∪ range w
  have coeff (i) : p.coeff i ∈ smallPolyValues (σ (s + 25)) U := by
    let T := bind₁ (Matrix.of c).toMvPolynomial (P.coeff i)
    have degree : T.totalDegree ≤ σ (s + 23) := by
      refine (totalDegree_aeval_le_mul (Matrix.toMvPolynomial_totalDegree_le _) _).trans ?_
      grw [mul_one, totalDegree_coeff_optionEquivLeft_le, low]
    refine mem_smallPolyValues_iff_exists_aeval.2
      ⟨T, mem_smallPolysOver_univ (by (focus simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]; (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)) degree, ?_⟩
    simp [T, p, y, aeval_bind₁, Matrix.toMvPolynomial, aeval_monomial, Algebra.smul_def]
  obtain rfl | ne := eq_or_ne a 0
  · exact zero_mem_smallPolyValues
  have solved : a = -∑ i ∈ .range p.natDegree, p.coeff i * a⁻¹ ^ (p.natDegree - (i + 1)) :=
    (monic.map _).eq_neg_sum_coeff_mul_inv_pow ((aeval_optionElim ..).symm.trans root) ne
  rw [solved]
  (focus have := (show a⁻¹ ∈ U from .inr inverse); open Size in ((try unfold smallPolysOver at *); (with_reducible apply neg_mem_smallPolyValues); (with_reducible apply sum_mem_smallPolyValues); apply GrowthScale.le_two_pow_of_le; simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible intro _); (with_reducible intro _); (with_reducible apply mul_mem_smallPolyValues); (with_reducible apply mem_smallPolyValues_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply pow_mem_smallPolyValues); refine mem_smallPolyValues_of_mem ?_; assumption; (with_reducible refine (Nat.sub_le _ _).trans ?_); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
theorem Size.IsSmallFamily.mem_smallPolyValues_smallPolyRoots_of_isIntegral
    (h : IsSmallFamily σ s S (insert a Y)) (hσ : σ.Absorbs id) (inverse : a⁻¹ ∈ Y)
    (ha : IsIntegral (Algebra.adjoin k Y) a) {r : ℕ} (le : s + 70 ≤ r := by omega) :
    a ∈ smallPolyValues (σ (s + 44)) (algebraMap k K '' smallPolyRoots (σ r) S ∪ Y) :=
  h.mem_smallPolyValues_smallPolyRoots hσ (subset_insert ..)
    (mem_smallPolyValues_of_mem (.inr (mem_insert ..)))
    (h.mem_smallPolyValues_of_isIntegral inverse ha)
end
end

-- Lib.Elimination.Variety.Component
section
open MvPolynomial Set
section
namespace Size
end Size
open Size
def Ideal.IsCutOutBy {K κ : Type*} [Field K] (I : Ideal (MvPolynomial κ K))
    (A : Set (MvPolynomial κ K)) : Prop :=
  ∀ x, (∀ P ∈ I, P ∈ A → eval x P = 0) → x ∈ zeroLocus K I
theorem Ideal.IsCutOutBy.mem_zeroLocus {K L : Type*} {κ : Type} [Finite κ] [Field K]
    [IsAlgClosed K] [Field L] [Algebra K L] {I : Ideal (MvPolynomial κ K)}
    {A : Set (MvPolynomial κ K)} (cut : I.IsCutOutBy A) {w : κ → L}
    (zero : ∀ P ∈ I, P ∈ A → aeval w P = 0) : w ∈ zeroLocus L I := by
  refine fun F hF ↦ (vanishingIdeal_setOf_specializesOver K w).le fun x special ↦ ?_
  exact cut x (fun P mem hP ↦ special P (zero P mem hP)) F hF
variable {k : Type*} {κ : Type} [Field k] [Fintype κ] {σ : GrowthScale} {s : ℕ} {S : Set k}
theorem Size.isSmallFamily_of_mem_minimalPrimes {K : Type*} [Field K] [Algebra k K] {w : κ → K}
    {F : Set (MvPolynomial κ k)} (card : Fintype.card κ ≤ σ.dim s)
    (small : F ⊆ smallPolysOver (σ s) S κ)
    (minimal : RingHom.ker (aeval w : MvPolynomial κ k →ₐ[k] K) ∈ (Ideal.span F).minimalPrimes) :
    IsSmallFamily σ (s + 10) S (range w) := by
  refine .of_hasSmallRelation (finite_range w) (by (focus open Size in ((try unfold smallPolysOver at *); (with_reducible refine (Set.ncard_range_le_card _).trans ?_); (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))) fun _ _ x mem dependent ↦ ?_
  obtain ⟨e, rfl⟩ := range_subset_range_iff_exists_comp.1 mem
  exact (hasSmallRelation_of_mem_minimalPrimes card small minimal dependent).mono (by (focus open Size in ((try unfold smallPolysOver at *); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega))))) le_rfl
theorem Size.exists_isSmallFamily_aeval_eq_zero_iff {k L : Type} [Field k] [Field L] [Algebra k L]
    (card : Fintype.card κ ≤ σ.dim s) (S : Set k) (y : κ → L) :
    ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Algebra k Ω) (w : κ → Ω),
      IsSmallFamily σ (s + 10) S (range w) ∧
        ∀ P ∈ smallPolysOver (σ s) S κ, aeval y P = 0 ↔ aeval w P = 0 := by
  let E := {P ∈ smallPolysOver (σ s) S κ | aeval y P = 0}
  obtain ⟨w, minimal, below : SpecializesOver k w y⟩ :=
    exists_ker_mem_minimalPrimes (I := .span E) (Ideal.span_le.2 fun _ ↦ And.right)
  exact ⟨_, _, inferInstance, _, w, isSmallFamily_of_mem_minimalPrimes card (sep_subset ..) minimal,
    fun P hP ↦ ⟨fun zero ↦ minimal.le (Ideal.subset_span ⟨hP, zero⟩), below P⟩⟩
end
end

-- Lib.Elimination.Specialization.Evaluation
section
open MvPolynomial Set Size
section
namespace FunctionField
end FunctionField
open FunctionField
variable {K F ι : Type*} [Field K] [Field F] {g : ℕ}
theorem Size.image_smallPolyRoots_subset [Algebra K F] {S : Set K} {U : Set F} :
    algebraMap K F '' smallPolyRoots g S ⊆ smallPolyRoots g (algebraMap K F '' S ∪ U) :=
  image_subset_iff.2 fun _ ↦ map_mem_smallPolyRoots (algebraMap K F).injective subset_union_left
theorem Size.image_union_subset_smallPolyRoots [Algebra K F] {σ : GrowthScale} {s : ℕ}
    {S S' : Set K} (hS : S ⊆ smallPolyRoots (σ s) S') {U : Set F} :
    algebraMap K F '' S ∪ U ⊆ smallPolyRoots (σ s) (algebraMap K F '' S' ∪ U) :=
  union_subset ((image_mono hS).trans image_smallPolyRoots_subset) fun _ ha ↦
    mem_smallPolyRoots_of_mem (.inr ha)
section
namespace FunctionField.Specialization
end FunctionField.Specialization
open FunctionField.Specialization
variable {L E κ : Type*} [Field L] [Field E] {z : Specialization K F} {σ : GrowthScale} {s t : ℕ}
    {B Y : Set K} {a : K}
abbrev FunctionField.Specialization.ofRingHom (φ : K →+* F) : Specialization K F :=
  ⟨⟨⊤, φ⟩, φ.map_one, fun _ _ ↦ φ.map_add .., fun _ _ ↦ φ.map_mul ..⟩
theorem FunctionField.Specialization.exists_map_eq (z : Specialization K F) (φ : E →+* F) : ∃ z' : Specialization K E,
    (∀ a ∈ z'.domain, φ (z' a) = z a) ∧ ∀ a ∈ z.domain, z a ∈ range φ → a ∈ z'.domain := by
  let inverse : Specialization F E := ⟨⟨φ.range, Function.invFun φ⟩,
    .of_ringHom (RingEquiv.ofLeftInverse (Function.leftInverse_invFun φ.injective)).symm.toRingHom
      fun _ ↦ rfl⟩
  exact ⟨inverse.comp z, fun _ ha ↦ Function.invFun_eq ha.2, fun _ ↦ And.intro⟩
theorem FunctionField.Specialization.isGenericUpTo_ofRingHom (φ : K →+* F) : (ofRingHom φ).IsGenericUpTo g B := subset_univ _
theorem FunctionField.Specialization.IsGenericUpTo.comp (h : z.IsGenericUpTo (σ (s + 1)) B) {π : Specialization F E}
    (hπ : π.IsGenericUpTo (σ s) (z '' B)) : (π.comp z).IsGenericUpTo (σ s) B :=
  fun _ ha ↦ ⟨h (by (focus open Size in ((with_reducible apply mem_smallPolyRoots_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))), hπ (h.val_mem_smallPolyRoots ha)⟩
theorem IsRingHomOn.image_smallFractions {A : Type*} [CommRing A] [Nontrivial A]
    {R : Subring K} {f : K → A} (hf : IsRingHomOn f R) (roots : smallPolyRoots (σ (s + 1)) B ⊆ R) :
    f '' smallFractions (σ s) B = smallFractions (σ s) (f '' B) := by
  lift B to Set R using fun _ hb ↦ roots (mem_smallPolyRoots_of_mem hb)
  have unit := Subring.isUnit_of_smallPolyRoots_subset roots
  rw [← Subring.coe_subtype, ← Size.image_smallFractions _ unit, image_image, image_image]
  exact Size.image_smallFractions hf.toRingHom unit
theorem FunctionField.Specialization.IsGenericUpTo.map_mem_subfield (h : z.IsGenericUpTo (σ (s + 1)) B) {M : Subfield F}
    (values : z '' B ⊆ M) (ha : a ∈ smallFractions (σ s) B) : z a ∈ M := by
  obtain ⟨p, hp, q, hq, quotient : p / q = z a⟩ :=
    smallFractions_eq_div.le ((z.image_smallFractions h).le ⟨a, ha, rfl⟩)
  exact quotient ▸
    div_mem (smallPolyValues_subset_subring values hp) (smallPolyValues_subset_subring values hq)
theorem FunctionField.Specialization.IsGenericUpTo.smallFractions_pairs {u : ι → K}
    (h : z.IsGenericUpTo (σ (s + 1)) (range u)) (χ : K →+* L) :
    smallFractions (σ s) (pairs (z ∘ u) (χ ∘ u)) =
      (fun a ↦ (z a, χ a)) '' smallFractions (σ s) (range u) := by
  have hom : IsRingHomOn (fun a ↦ (z a, χ a)) z.domain :=
    .of_ringHom (z.toRingHom.prod (χ.comp z.domain.subtype)) fun _ ↦ rfl
  rw [hom.image_smallFractions h, ← range_comp]
  rfl
theorem FunctionField.Specialization.IsGenericUpTo.preservesIntegrality [Finite ι] {u : ι → K}
    (h : z.IsGenericUpTo (σ (s + 1)) (range u)) (hσ : σ.Absorbs id)
    {U : ValuationSubring F} {O : ValuationSubring K}
    (mem : ∀ a ∈ smallFractions (σ s) (range u), z a ∈ U → a ∈ O) :
    PreservesIntegrality σ s U O (pairs (z ∘ u) u) :=
  ⟨⟨hσ, finite_range _, by simpa [graphOn, ← range_comp'] using! h.sameSmallRelations.swap⟩,
    fun _ he ↦ by
      obtain ⟨a, ha, rfl⟩ := (h.smallFractions_pairs (.id K)).le he
      exact mem a ha⟩
variable [Algebra K L] [Algebra F E]
def FunctionField.Specialization.LiesOver (z' : Specialization L E) (z : Specialization K F) : Prop :=
  ∀ a ∈ z.domain, algebraMap K L a ∈ z'.domain ∧ z' (algebraMap K L a) = algebraMap F E (z a)
theorem FunctionField.Specialization.LiesOver.image {z' : Specialization L E} (h : z'.LiesOver z) (hY : Y ⊆ z.domain) :
    z' '' (algebraMap K L '' Y) = algebraMap F E '' (z '' Y) := by
  simpa only [image_image] using image_congr fun a ha ↦ (h a (hY ha)).2
theorem FunctionField.Specialization.liesOver_id_iff [Algebra K E] {z' : Specialization L E} :
    z'.LiesOver (ofRingHom (.id K)) ↔ IsAlgHomOn K z' z'.domain :=
  ⟨fun h ↦ ⟨z'.toIsRingHomOn, (h · trivial |>.1), (h · trivial |>.2)⟩,
    fun hom a _ ↦ ⟨hom.algebraMap_mem a, hom.map_algebraMap a⟩⟩
theorem FunctionField.Specialization.LiesOver.isAlgHomOn {R : Type*} [CommRing R] [Algebra R K] [Algebra R F]
    [Algebra R L] [Algebra R E]
    [IsScalarTower R K L] [IsScalarTower R F E] {z' : Specialization L E} (h : z'.LiesOver z)
    (hom : IsAlgHomOn R z z.domain) : IsAlgHomOn R z' z'.domain :=
  have constant (c) : algebraMap R L c ∈ z'.domain ∧ z' (algebraMap R L c) = algebraMap R E c := by
    simpa only [hom.map_algebraMap, ← IsScalarTower.algebraMap_apply] using
      h _ (hom.algebraMap_mem c)
  ⟨z'.toIsRingHomOn, (constant · |>.1), (constant · |>.2)⟩
open IntermediateField in
theorem FunctionField.Specialization.LiesOver.map_mem_adjoin [CharZero K] {π : Specialization L E} (above : π.LiesOver z)
    (hσ : σ.Absorbs id) {Y : Set L} {a : L} (family : IsSmallFamily σ s B (insert a Y))
    (tame : z.IsGenericUpTo (σ (s + 100)) B)
    (generic : π.IsGenericUpTo (σ (s + 100)) (algebraMap K L '' B ∪ Y)) (ha : a ∈ adjoin K Y) :
    π a ∈ adjoin F (π '' Y) := by
  let G := algebraMap K L '' smallPolyRoots (σ (s + 90)) B ∪ Y
  have on_G : π.IsGenericUpTo (σ (s + 63)) G :=
    generic.of_subset_smallPolyRoots hσ (image_union_subset_smallPolyRoots subset_rfl)
  have values : π '' G ⊆ adjoin F (π '' Y) := by
    rintro _ ⟨_, ⟨b, hb, rfl⟩ | mem, rfl⟩
    · simp [(above b (tame (by (focus open Size in ((with_reducible apply mem_smallPolyRoots_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))))).2]
    · exact subset_adjoin _ _ ⟨_, mem, rfl⟩
  exact on_G.map_mem_subfield (M := (adjoin F _).toSubfield) values
    (family.mem_smallFractions hσ ha)
theorem Size.IsSmallFamily.specializesOver_of_liesOver {L' : Type*} [CharZero K] [Field L']
    [Algebra K L'] {S : Set K} {u : ι → L} (h : IsSmallFamily σ s S (range u)) (hσ : σ.Absorbs id)
    [Fintype ι] (card : Fintype.card ι ≤ σ.dim (s + 70)) {w : ι → L'}
    {f : Specialization L E} {g : Specialization L' E}
    (base : z.IsGenericUpTo (σ (s + 122)) S) (hf : f.LiesOver z) (hg : g.LiesOver z)
    (defined : ∀ i, u i ∈ f.domain)
    (tame : g.IsGenericUpTo (σ (s + 150)) (algebraMap K L' '' S ∪ range w))
    (values : SpecializesOver F (f ∘ u) (g ∘ w)) : SpecializesOver K u w := by
  let R := z.domain
  algebraize [z.toRingHom, (algebraMap F E).comp z.toRingHom]
  have hom : IsAlgHomOn R z z.domain := ⟨z.toIsRingHomOn, Subtype.prop, fun _ ↦ rfl⟩
  have over_R : SpecializesOver R u (g ∘ w) :=
    ((hf.isAlgHomOn hom).specializesOver defined).trans (values.restrictScalars R)
  obtain ⟨A, hA⟩ : ∃ A : Set R, algebraMap R K '' A = smallPolyRoots (σ (s + 122)) S :=
    subset_range_iff_exists_image_eq.1 fun a ha ↦ ⟨⟨a, base ha⟩, rfl⟩
  have generic : g.IsGenericUpTo (σ (s + 111)) (algebraMap R L' '' A ∪ range w) := by
    simpa only [image_image] using!
      tame.of_subset_smallPolyRoots hσ (image_union_subset_smallPolyRoots hA.le)
  refine h.specializesOver hσ card le_rfl fun P small zero ↦ ?_
  rw [← hA, ← image_map_smallPolysOver] at small
  obtain ⟨Q, hQ, rfl⟩ := small
  rw [aeval_map_algebraMap] at zero ⊢
  exact generic.aeval_eq_zero (hg.isAlgHomOn hom) hQ (over_R Q zero)
theorem FunctionField.Specialization.IsGenericUpTo.exists_liesOver_of_not_hasSmallRelation [IsAlgClosed E]
    (tame : z.IsGenericUpTo (σ t) B) {u : ι → L} (hu : AlgebraicIndependent K u) {c : ι → E}
    (free : ¬ HasSmallRelation (σ s) (algebraMap F E '' (z '' B)) c) (lt : s < t := by omega) :
    ∃ π : Specialization L E, π.LiesOver z ∧ π ∘ u = c ∧
      π.IsGenericUpTo (σ s) (algebraMap K L '' B ∪ range u) := by
  let R := z.domain
  let := ((algebraMap F E).comp z.toRingHom).toAlgebra
  lift B to Set R using tame.subset
  have special : SpecializesOver R u c := (hu.restrictScalars R.subtype_injective).specializesOver c
  have constants (a) (ha : a ∈ smallPolyValues (σ s) B) (zero : algebraMap F E (z a) = 0) : a = 0 :=
    Subtype.ext <| tame.eq_zero_of_map_eq_zero
      (Size.map_mem_smallPolyValues R.subtype (mapsTo_image ..) ha) (by simpa using zero)
      (σ.strictMono lt)
  rw [image_image, image_image] at free
  obtain ⟨π, value, generic⟩ := special.exists_isGenericUpTo (T := id) free constants
  exact ⟨π.toSpecialization,
    fun a ha ↦ ⟨π.algebraMap_mem ⟨a, ha⟩, π.toSpecialization_algebraMap ⟨a, ha⟩⟩, value,
    by rwa [image_image]⟩
variable (L E) in
theorem FunctionField.Specialization.IsGenericUpTo.exists_liesOver [IsAlgClosed E] (tame : z.IsGenericUpTo (σ t) B)
    (lt : s < t := by omega) :
    ∃ π : Specialization L E, π.LiesOver z ∧ π.IsGenericUpTo (σ s) (algebraMap K L '' B) :=
  have ⟨π, above, _, generic⟩ := tame.exists_liesOver_of_not_hasSmallRelation (u := ![])
    algebraicIndependent_empty_type (not_hasSmallRelation_of_isEmpty ![]) lt
  ⟨π, above, generic.mono le_rfl subset_union_left⟩
end
end
end

-- Lib.Elimination.Arithmetic.Shadow
section
open Set NumberField Real Size Growth
theorem Set.Finite.exists_valuationSubring_isIntegral_of_mem (k : Type*) {K ι Γ : Type*} [Field k]
    [Field K] [Algebra k K] [LinearOrder Γ] {T : Set ι} (finite : T.Finite) {x : ι → K} {ν : ι → Γ}
    {Y : Set K} (div_mem : ∀ a ∈ T, ∀ b ∈ T, ν b ≤ ν a → x b / x a ∈ Y) : ∃ O : ValuationSubring K,
      O.IsOver k ∧ Y ⊆ O ∧ ∀ a ∈ T, x a ∈ O → IsIntegral (Algebra.adjoin k Y) (x a) := by
  by_cases! all : ∀ a ∈ T, IsIntegral (Algebra.adjoin k Y) (x a)
  · exact ⟨⊤, fun _ ↦ trivial, subset_univ _, fun a ha _ ↦ all a ha⟩
  obtain ⟨b, ⟨hb, pole⟩, least⟩ := exists_min_image _ ν (finite.sep _) all
  obtain ⟨O, hO, subset, notMem⟩ : ∃ O : ValuationSubring K, O.IsOver k ∧ Y ⊆ O ∧ x b ∉ O := by
    simpa [isIntegral_adjoin_iff_forall_valuationSubring] using pole
  refine ⟨O, hO, subset, fun a ha mem ↦ by_contra fun pole ↦ notMem ?_⟩
  have ne : x a ≠ 0 := fun zero ↦ pole (zero ▸ isIntegral_zero)
  simpa [ne] using mul_mem (subset (div_mem a ha b hb (least a ⟨ha, pole⟩))) mem
variable {K F : Type*} [Field K] [Field F] [NumberField F] {σ : GrowthScale} {s : ℕ}
namespace FunctionField.Specialization
variable {k : Type*} [Field k] [Algebra k K] {B T : Set K} {L : ℝ} {z : Specialization K F}
  {w : Place F} {O : ValuationSubring K} {a b : K}
theorem abs_log_abs_le (unit : IsUnitIn z.domain a) (le : w.abs (z a) ≤ exp L)
    (inv_le : w.abs (z a⁻¹) ≤ exp L) : |log (w.abs (z a))| ≤ L := by
  have pos : 0 < w.abs (z a) := w.abs.pos (z.map_ne_zero unit.mem unit.inv_mem unit.ne_zero)
  rw [z.map_inv unit.mem unit.inv_mem, map_inv₀] at inv_le
  rw [← exp_le_exp, exp_abs_log pos]
  exact max_le le inv_le
variable (z k T L w O) in
structure ApproximatesPlace : Prop where
  isOver : O.IsOver k
  subset_domain : T ⊆ z.domain
  mem : ∀ a ∈ T, w.abs (z a) ≤ 1 → a ∈ O
  abs_le : ∀ a ∈ T, a ∈ O → w.abs (z a) ≤ exp L
theorem exists_approximatesPlace_of_abs_le (finite : B.Finite)
    (tame : z.IsGenericUpTo (σ (s + 10)) B) (hL : 0 ≤ L)
    (bound : ∀ a Y, insert a Y ⊆ smallPolyRoots (σ (s + 10)) B → a⁻¹ ∈ Y →
      IsIntegral (Algebra.adjoin k Y) a → (∀ y ∈ Y, w.abs (z y) ≤ 1) → w.abs (z a) ≤ exp L) :
    ∃ O, z.ApproximatesPlace k (smallPolyRoots (σ s) B) L w O := by
  let Y := {y ∈ smallPolyRoots (σ (s + 10)) B | w.abs (z y) ≤ 1}
  have div_mem (a) (ha : a ∈ smallPolyRoots (σ s) B) (c) (hc : c ∈ smallPolyRoots (σ s) B)
      (le : w.abs (z c) ≤ w.abs (z a)) : c / a ∈ Y := by
    refine ⟨div_mem_smallPolyRoots hc ha, ?_⟩
    rw [z.map_div (tame (by (focus open Size in ((with_reducible apply mem_smallPolyRoots_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)))) (tame (by (focus open Size in ((with_reducible apply mem_smallPolyRoots_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)))) (tame (by (focus open Size in ((with_reducible apply inv_mem_smallPolyRoots); (with_reducible apply mem_smallPolyRoots_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)))), map_div₀]
    exact div_le_one_of_le₀ le (w.abs.nonneg _)
  obtain ⟨O, hO, subset, integral⟩ :=
    (finite_smallPolyRoots finite).exists_valuationSubring_isIntegral_of_mem k (x := id) div_mem
  refine ⟨O, hO, fun a ha ↦ tame (by (focus open Size in ((with_reducible apply mem_smallPolyRoots_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))), fun a ha le_one ↦ subset ⟨by (focus open Size in ((with_reducible apply mem_smallPolyRoots_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)), le_one⟩,
    fun a ha mem ↦ ?_⟩
  obtain le_one | one_le := le_total (w.abs (z a)) 1
  · exact le_one.trans (one_le_exp hL)
  have inverse : a⁻¹ ∈ Y := by
    simpa only [one_div] using div_mem a ha 1 one_mem_smallPolyRoots (by simpa)
  exact bound a Y (insert_subset (by (focus open Size in ((with_reducible apply mem_smallPolyRoots_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))) (sep_subset ..)) inverse (integral a ha mem)
    fun _ ↦ And.right
theorem exists_approximatesPlace [CharZero K] {ι : Type*} [Fintype ι] {τ : ι → K}
    (free : AlgebraicIndependent ℚ τ) (card : Fintype.card ι ≤ σ.dim s)
    (tame : z.IsGenericUpTo (σ (s + 10)) (range τ)) {G : ℕ} (hG : tower 3 (σ (s + 180)) ≤ G)
    (w : Place F) :
    ∃ O, z.ApproximatesPlace ℚ (smallPolyRoots (σ s) (range τ)) |log (w.abs G.factorial)| w O := by
  refine z.exists_approximatesPlace_of_abs_le (finite_range τ) tame (abs_nonneg _)
    fun a Y members inverse integral le_one ↦ ?_
  let R := smallPolyRoots (σ (s + 10)) (range τ)
  let ρ := (σ.exp 2).exp 2
  obtain ⟨finite, few⟩ : R.Finite ∧ R.ncard ≤ 2 ^ σ (s + 14) :=
    ncard_smallPolyRoots_le (finite_range τ) (by (focus (with_reducible refine (Set.ncard_range_le_card _).trans ?_); (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
  have card_le : Fintype.card ι ≤ 2 ^ σ (s + 14) := by (focus open Size in ((try unfold smallPolysOver at *); apply GrowthScale.le_two_pow_of_le; (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
  have size_le : σ (s + 10) ≤ ρ (s + 14) := (σ.mono (by omega)).trans (le_tower 2 _)
  have family : IsSmallFamily ρ (s + 14) (∅ : Set ℚ) (insert a Y) :=
    (IsSmallFamily.of_algebraicIndependent free card_le finite few
      (smallPolyRoots_mono size_le subset_union_right)).mono le_rfl le_rfl members
  let t := s + 14 + 40
  let b := ρ (t + 32)
  have rational : a ∈ smallPolyValues (ρ t) (algebraMap ℚ K '' univ ∪ Y) :=
    family.mem_smallPolyValues_of_isIntegral inverse integral
  obtain ⟨n, pos, n_le, polynomial⟩ :
      ∃ n > 0, n ≤ 2 ^ ρ (t + 30) ∧ n • a ∈ smallPolyValues b Y := by
    simpa only [nsmul_eq_mul] using family.exists_mul_mem_smallPolyValues le_self_add rational
  obtain ⟨a_mem, Y_subset⟩ := insert_subset_iff.1 (members.trans tame)
  have multiple : z (n • a) = n • z a := map_nsmul z.toRingHom n ⟨a, a_mem⟩
  have value_le : w.abs (z (n • a)) ≤ (2 ^ b : ℕ) ^ w.arch * 1 ^ b :=
    abs_le_of_mem_smallPolyValues w.abs le_rfl (forall_mem_image.2 le_one)
      (z.map_mem_smallPolyValues Y_subset polynomial)
  have loss_le : 2 ^ b * n ≤ 2 ^ ρ (s + 180) := by
    unfold b t at *
    (focus (with_reducible apply GrowthScale.mul_le_two_pow); (with_reducible exact GrowthScale.le_two_pow_of_le_two_pow le_rfl (by omega)); (with_reducible apply GrowthScale.le_two_pow_of_le_two_pow); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)
  calc w.abs (z a) = w.abs (z (n • a)) / w.abs n := by
        rw [multiple]
        simp [pos.ne']
    _ ≤ (2 ^ b : ℕ) ^ w.arch / w.abs n := by grw [value_le, one_pow, mul_one]
    _ ≤ exp |log (w.abs G.factorial)| := w.pow_arch_div_le_exp_abs_log_abs G.factorial_ne_zero
        (Nat.dvd_factorial (by positivity) (loss_le.trans hG))
namespace ApproximatesPlace
theorem of_inter_eq (h : z.ApproximatesPlace k T L w O) {T'} (subset : T' ⊆ T)
    {V : ValuationSubring K} (hV : V.IsOver k) (twin : T' ∩ V = T' ∩ O) :
    z.ApproximatesPlace k T' L w V where
  isOver := hV
  subset_domain := subset.trans h.subset_domain
  mem a ha le := (twin.ge ⟨ha, h.mem a (subset ha) le⟩).2
  abs_le a ha mem := h.abs_le a (subset ha) (twin.le ⟨ha, mem⟩).2
variable {t : ℕ}
theorem abs_le_mul_of_valuation_le (h : z.ApproximatesPlace k (smallPolyRoots (σ t) B) L w O)
    (ha : a ∈ smallPolyRoots (σ s) B) (hb : b ∈ smallPolyRoots (σ s) B)
    (le : O.valuation a ≤ O.valuation b)
    (hs : s + 10 ≤ t := by omega) : w.abs (z a) ≤ exp L * w.abs (z b) := by
  have quotient : a / b ∈ smallPolyRoots (σ t) B :=
    mem_smallPolyRoots_of_le (div_mem_smallPolyRoots ha hb) hs
  have a_eq : a / b * b = a := div_mul_cancel_of_imp fun zero ↦ by simpa [zero] using le
  grw [← h.abs_le _ quotient (O.div_mem_of_valuation_le le), ← map_mul,
    ← z.map_mul (h.subset_domain quotient) (h.subset_domain (by (focus open Size in ((with_reducible apply mem_smallPolyRoots_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)))), a_eq]
theorem abs_log_le_of_valuation_eq_one (h : z.ApproximatesPlace k (smallPolyRoots (σ t) B) L w O)
    (ha : a ∈ smallPolyRoots (σ s) B) (unit : O.valuation a = 1) (hs : s + 10 ≤ t := by omega) :
    |log (w.abs (z a))| ≤ L := by
  have small : a ∈ smallPolyRoots (σ t) B := mem_smallPolyRoots_of_le ha (by omega)
  have inv_small : a⁻¹ ∈ smallPolyRoots (σ t) B :=
    mem_smallPolyRoots_of_le (inv_mem_smallPolyRoots ha) (by omega)
  obtain ⟨ne, mem, inv_mem⟩ := O.valuation_eq_one_iff_isUnitIn.1 unit
  exact abs_log_abs_le ⟨ne, h.subset_domain small, h.subset_domain inv_small⟩
    (h.abs_le a small mem) (h.abs_le a⁻¹ inv_small inv_mem)
end ApproximatesPlace
end FunctionField.Specialization
end

-- Lib.Elimination.Ideal.ProjectiveNullstellensatz
alias Up0281_funext := funext
section
open Cartier
namespace MvPolynomial
variable {K ι κ μ : Type} [Field K] [Fintype ι] {m e : ℕ}
theorem eval_aeval_eq_aeval_eval {σ τ R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    (x : τ → S) (f : σ → MvPolynomial τ S) (p : MvPolynomial σ R) :
    eval x (aeval f p) = aeval (fun i => eval x (f i)) p :=
  comp_aeval_apply f ((aeval x).restrictScalars R) p
section Forms
variable {F : Set (MvPolynomial ι K)} {p : MvPolynomial ι K} {V : Submodule K (MvPolynomial ι K)}
omit [Fintype ι] in
theorem IsHomogeneous.mem_pow_idealOfVars (hp : p.IsHomogeneous e) {N : ℕ} (le : N ≤ e) :
    p ∈ idealOfVars ι K ^ N :=
  (mem_pow_idealOfVars_iff ..).2 fun _ hs ↦ le.trans (hp.degree_eq_sum_deg_support hs).le
theorem isIntegral_of_forall_eval_eq_zero [IsAlgClosed K]
    (hF : ∀ f ∈ F, ∃ d > 0, f.IsHomogeneous d) (hzero : ∀ x, (∀ f ∈ F, eval x f = 0) → x = 0) (p) :
    IsIntegral (Algebra.adjoin K F) (p : MvPolynomial ι K) := by
  have radical : idealOfVars ι K ≤ (Ideal.span F).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := K), zeroLocus_span]
    exact Ideal.span_le.2 (Set.forall_mem_range.2 fun l x hx ↦ by simp [hzero x hx])
  obtain ⟨N, large⟩ := Ideal.exists_pow_le_of_le_radical_of_fg radical (fg_idealOfVars ..)
  let M := Submodule.span (Algebra.adjoin K F) (restrictTotalDegree ι K N).carrier
  have form_mem (e p) (form : IsHomogeneous p e) : p ∈ M.restrictScalars K := by
    induction e using Nat.strong_induction_on generalizing p with | _ e ih
    obtain low | high := le_total e N
    · exact Submodule.subset_span ((mem_restrictTotalDegree ..).2 (form.totalDegree_le.trans low))
    have mem : p ∈ Ideal.span F := large (form.mem_pow_idealOfVars high)
    rw [← homogeneousComponent_eq_self form]
    refine homogeneousComponent_mem_of_mem_span mem fun f hf ↦ ?_
    obtain ⟨d, pos, f_form⟩ := hF f hf
    refine ⟨d, f_form, fun u _ ↦ ?_⟩
    have lower : monomial u 1 ∈ M := ih _ (by omega) _ (isHomogeneous_monomial 1 rfl)
    exact mul_comm f _ ▸ M.smul_mem ⟨f, Algebra.subset_adjoin hf⟩ lower
  have all : M = ⊤ := Submodule.eq_top_iff'.2 fun p ↦ p.sum_homogeneousComponent ▸
    sum_mem fun e _ ↦ form_mem e _ (homogeneousComponent_isHomogeneous ..)
  exact .of_mem_of_fg ⊤ (all ▸ .span (.of_finite ..) : Submodule.FG ⊤) p trivial
theorem X_pow_mem_span [IsAlgClosed K] [Fintype κ] {g : κ → MvPolynomial ι K}
    (forms : ∀ i, ∃ d ≤ m, (g i).IsHomogeneous (1 + d))
    (hzero : ∀ x, (∀ i, eval x (g i) = 0) → x = 0) (b : ι) :
    X b ^ ((Fintype.card ι + 1) * (m + 2)) ^ Fintype.card ι ∈ Ideal.span (.range g) := by
  choose d le forms using forms
  obtain ⟨r, c, indep, normalised⟩ := exists_linear_noetherNormalization K g
  set y := (∑ l, c · l • g l)
  have integral (i : ι) : IsIntegral (Algebra.adjoin K (.range y)) (X i) :=
    .of_adjoin_of_forall_isIntegral
      (isIntegral_of_forall_eval_eq_zero (by grind) (by simpa) _)
      (Set.forall_mem_range.2 normalised)
  obtain ⟨j, hj⟩ :=
    (algebraicIndependent_X ι K).exists_comp_of_isAlgebraic fun i ↦ (integral i).isAlgebraic
  have many := Fintype.card_le_of_injective j hj.injective.of_comp
  have low : ∀ o : Option (Fin r), (o.elim (X b) y).totalDegree ≤ m + 1
    | none => by simp
    | some _ => totalDegree_finsetSum_le fun l _ ↦ by
        grw [totalDegree_smul_le, (forms l).totalDegree_le, le, add_comm]
  obtain ⟨W, W_ne, W_le, root⟩ :=
    perron_exists_relation_totalDegree_le low (by simpa [Nat.lt_succ_iff] using many)
  obtain ⟨Q, monic, root_iff⟩ := exists_monic_forall_aeval_eq_zero_iff_dvd indep (integral b)
  let ρ := (Polynomial.mapAlgHom (aeval (0 : Fin r → K))).comp (optionEquivLeft K _).toAlgHom
  let q := ρ Q
  have q_monic : q.Monic := monic.map _
  have q_le : q.natDegree ≤ W.totalDegree := (monic.natDegree_map _).trans_le <| by
    grw [natDegree_optionEquivLeft, degreeOf_le_totalDegree,
      totalDegree_le_of_dvd_of_isDomain ((root_iff W).1 root) W_ne]
  set I := Ideal.span (.range g)
  let π := Ideal.Quotient.mkₐ K I
  have g_zero (l) : π (g l) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨l, rfl⟩)
  have same :
      π.comp ((Polynomial.aeval (X b)).comp ρ) = π.comp (aeval (Option.elim · (X b) y)) := by
    ext (_ | _) <;> simp [ρ, y, g_zero]
  have equation : q.aeval (X b) ∈ I := Ideal.Quotient.eq_zero_iff_mem.1 <| calc π (q.aeval (X b))
    _ = π (aeval (Option.elim · (X b) y) Q) := congr($same Q)
    _ = 0 := by rw [(root_iff Q).2 dvd_rfl, map_zero]
  have part : homogeneousComponent q.natDegree (q.aeval (X b)) ∈ I.restrictScalars K :=
    homogeneousComponent_mem_of_mem_span equation <| Set.forall_mem_range.2 fun l ↦
      ⟨_, forms l, fun _ _ ↦ I.mul_mem_left _ (Ideal.subset_span ⟨l, rfl⟩)⟩
  have highest : X b ^ q.natDegree ∈ I := by
    simpa [q.aeval_eq_sum_range, homogeneousComponent_of_mem (isHomogeneous_X_pow ..),
      q_monic.leadingCoeff] using part
  exact I.pow_mem_of_pow_mem highest (q_le.trans W_le)
theorem IsHomogeneous.mem_of_forall_eval_eq_zero [IsAlgClosed K] (hp : p.IsHomogeneous e)
    (he : ((Fintype.card ι + 1) * (m + 2)) ^ (Fintype.card ι + 1) ≤ e)
    (forms : ∀ f ∈ F, ∃ d ≤ m, f.IsHomogeneous d ∧ ∀ u, u.degree + d = e → monomial u 1 * f ∈ V)
    (hzero : ∀ x, (∀ f ∈ F, eval x f = 0) → x = 0) : p ∈ V := by
  suffices p ∈ Ideal.span F from homogeneousComponent_eq_self hp ▸
    homogeneousComponent_mem_of_mem_span this fun f hf ↦ (forms f hf).imp fun _ ↦ And.right
  obtain ⟨_, j, kept⟩ := exists_fin_forall_aeval_eq_zero fun q : ι × F ↦ X q.1 * q.2.1
  let g (i) := X (j i).1 * (j i).2.1
  have origin (x) (zero : ∀ i, eval x (g i) = 0) : x = 0 :=
    by_contra fun ne ↦ ne <| hzero x fun f hf ↦ by
      obtain ⟨l, hl : x l ≠ 0⟩ := Function.ne_iff.1 ne
      simpa [hl] using (kept x).1 zero (l, ⟨f, hf⟩)
  have g_form (i) : ∃ d ≤ m, (g i).IsHomogeneous (1 + d) :=
    (forms _ (j i).2.2).imp fun _ ⟨le, form, _⟩ ↦ ⟨le, (isHomogeneous_X ..).mul form⟩
  have powers (b) : X b ^ _ ∈ Ideal.span F := Ideal.span_le.2 (Set.forall_mem_range.2 fun i ↦
    Ideal.mul_mem_left _ _ (Ideal.subset_span (j i).2.2)) (X_pow_mem_span g_form origin b)
  have high : Fintype.card ι * ((Fintype.card ι + 1) * (m + 2)) ^ Fintype.card ι < e := by
    grw [← he, pow_succ']
    gcongr
    lia
  exact Ideal.span_le.2 (Set.range_subset_iff.2 powers)
    (Ideal.span_range_pow_le X high (hp.mem_pow_idealOfVars le_rfl))
end Forms
open Submodule in
theorem IsHomogeneous.exists_sum_mul_eq_eval {τ : Type} [IsAlgClosed K] [Fintype τ]
    {Z : Set (ι → K)} {Φ : τ → Module.Dual K (ι → K)} {p : MvPolynomial ι K} {d : ℕ}
    (hp : p.IsHomogeneous (d + 1))
    (hd : ((Fintype.card ι + 1) * (m + 3)) ^ (Fintype.card ι + 1) ≤ d)
    (free : ∀ ω, (∀ t, Φ t ω = 0) →
      (∀ f ∈ vanishingIdeal K Z, (∃ e ≤ m, f.IsHomogeneous e) → eval ω f = 0) → ω = 0) :
    ∃ L : (Fin d → ι) × τ → K, ∀ z ∈ Z, ∑ q, L q * ((∏ j, z (q.1 j)) * Φ q.2 z) = eval z p := by
  classical
  let g := (LinearMap.pi Φ).toMatrix'.toMvPolynomial
  have eval_g (t z) : eval z (g t) = Φ t z := by
    simp [g, Matrix.toMvPolynomial_eval_eq_apply]
  let V := homogeneousSubmodule ι K d * span K (.range g) ⊔ (vanishingIdeal K Z).restrictScalars K
  let F := .range g ∪ {f ∈ vanishingIdeal K Z | ∃ e ≤ m, f.IsHomogeneous e}
  have common (ω) (root : ∀ f ∈ F, eval ω f = 0) : ω = 0 :=
    free ω (fun t ↦ eval_g t ω ▸ root _ (.inl ⟨t, rfl⟩)) fun f zero low ↦ root f (.inr ⟨zero, low⟩)
  have mem : p ∈ V := by
    refine hp.mem_of_forall_eval_eq_zero (m := m + 1) (le_add_right hd) ?_ common
    rintro _ (⟨t, rfl⟩ | ⟨zero, e, le, form⟩)
    · exact ⟨1, le_add_self, Matrix.toMvPolynomial_isHomogeneous .., fun u _ ↦ mem_sup_left <|
        mul_mem_mul (isHomogeneous_monomial 1 (by omega)) (subset_span ⟨t, rfl⟩)⟩
    · exact ⟨e, le_add_right le, form, fun u _ ↦ mem_sup_right (Ideal.mul_mem_left _ _ zero)⟩
  unfold V at mem
  rw [← homogeneousSubmodule_one_pow, homogeneousSubmodule_one_eq_span_X, span_range_pow,
    span_mul_span, ← Set.image2_mul, Set.image2_range] at mem
  obtain ⟨_, combination, h, zero, eq⟩ := mem_sup.1 mem
  obtain ⟨L, rfl⟩ := (mem_span_range_iff_exists_fun K).1 combination
  exact ⟨L, fun z hz ↦ by
    simpa [eval_g, show eval z h = 0 from zero z hz] using congr(eval z $eq)⟩
theorem exists_macaulay_det_ne_zero {A : Type*} [CommRing A] [IsAlgClosed K] [DecidableEq ι]
    (φ : A →+* K) {f : κ → MvPolynomial ι A} (hf : ∀ i, ∃ d ≤ m, (f i).IsHomogeneous d)
    (hzero : ∀ x : ι → K, (∀ i, eval₂ φ x (f i) = 0) → x = 0)
    (he : ((Fintype.card ι + 1) * (m + 2)) ^ (Fintype.card ι + 1) ≤ e) :
    ∃ M : Matrix ((Finset.univ : Finset ι).finsuppAntidiag e) (Finset.univ.finsuppAntidiag e) A,
      (∀ s t, M s t = 0 ∨ ∃ i u, M s t = (f i).coeff u) ∧ φ M.det ≠ 0 ∧
      ∀ {F : Type} [Field F] (ψ : A →+* F), ∀ x ≠ 0, (∀ i, eval₂ ψ x (f i) = 0) → ψ M.det = 0 := by
  let S := (Finset.univ : Finset ι).finsuppAntidiag e
  have mem_S {s} : s ∈ S ↔ s.degree = e := by simp [S, Finsupp.degree_eq_sum]
  let J := {j : (ι →₀ ℕ) × κ // (monomial j.1 1 * f j.2).IsHomogeneous e}
  let g (j : J) := monomial j.1.1 1 * f j.1.2
  let row : MvPolynomial ι K →ₗ[K] S → K := .pi fun s ↦ lcoeff K s.1
  have spans : Submodule.span K (.range fun j (s : S) ↦ φ ((g j).coeff s)) = ⊤ := by
    refine (Submodule.eq_top_iff_forall_basis_mem (Pi.basisFun K S)).2 fun s ↦ ?_
    have form : (monomial s.1 (1 : K)).IsHomogeneous e := isHomogeneous_monomial 1 (mem_S.1 s.2)
    have unit : Pi.basisFun K S s = row (monomial s.1 1) := by
      ext
      simp [row, coeff_monomial, Pi.single_apply, eq_comm]
    rw [unit, ← Submodule.mem_comap]
    refine form.mem_of_forall_eval_eq_zero (F := .range fun i ↦ map φ (f i)) he ?_
      (by simpa only [Set.forall_mem_range, eval_map] using hzero)
    rintro _ ⟨i, rfl⟩
    obtain ⟨d, le, form⟩ := hf i
    refine ⟨d, le, form.map φ, fun u degree ↦ Submodule.subset_span
      ⟨⟨(u, i), degree ▸ (isHomogeneous_monomial 1 rfl).mul form⟩, ?_⟩⟩
    ext
    simp [g, row, ← coeff_map]
  obtain ⟨r, det_ne⟩ := Matrix.exists_det_ne_zero_of_span_eq_top spans
  let M : Matrix S S A := .of fun t s ↦ (g (r t)).coeff s
  have entries (s t) : M s t = 0 ∨ ∃ i u, M s t = (f i).coeff u := by
    simp only [M, g, Matrix.of_apply, coeff_monomial_mul', one_mul]
    split_ifs
    · exact .inr ⟨_, _, rfl⟩
    · exact .inl rfl
  refine ⟨M, entries, (φ.map_det M).trans_ne det_ne, fun ψ x ne zero ↦ ?_⟩
  let v (s : S) := ∏ i, x i ^ s.1 i
  obtain ⟨b, hb : x b ≠ 0⟩ := Function.ne_iff.1 ne
  have v_ne : v ≠ 0 :=
    Function.ne_iff.2 ⟨⟨.single b e, by simp [S]⟩, by simp [v, Finsupp.single_apply, hb]⟩
  have relation (t) : (M.map ψ).mulVec v t = 0 := by
    have support : (g (r t)).support ⊆ S :=
      fun s hs ↦ mem_S.2 ((r t).2.degree_eq_sum_deg_support hs).symm
    calc _ = ∑ s ∈ S, ψ ((g (r t)).coeff s) * ∏ i, x i ^ s i := S.sum_coe_sort _
      _ = eval₂ ψ x (g (r t)) := by
        rw [eval₂_eq', Finset.sum_subset support (by simp +contextual)]
      _ = 0 := by simp [g, zero]
  rw [ψ.map_det]
  exact Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, v_ne, Up0281_funext relation⟩
theorem card_finsuppAntidiag_le [DecidableEq ι] (e : ℕ) :
    ((Finset.univ : Finset ι).finsuppAntidiag e).card ≤ (e + 1) ^ Fintype.card ι := by
  grw [Finset.card_finsuppAntidiag_nat_eq_choose, Nat.choose_le_choose _ (Nat.sub_le _ 1),
    ← Nat.choose_symm_add, add_comm]
  exact Nat.choose_add_le_add_one_pow ..
theorem exists_common_zero_of_projection_equations [IsAlgClosed K] {d : ℕ}
    (he : ((Fintype.card ι + 1) * (d + 2)) ^ (Fintype.card ι + 1) < e)
    {F : κ → MvPolynomial ι (MvPolynomial μ K)}
    (degree : ∀ i, (F i).totalDegree ≤ d) (linear : ∀ i s, ((F i).coeff s).totalDegree ≤ 1)
    {a₀ : μ → K} (dense : Uniform.IsDenseUpToDegree K (e ^ Fintype.card ι) a₀
      {a | ∃ y ≠ 0, ∀ t ≠ (0 : K), ∀ i, eval₂ (eval a) (t • y) (F i) = 0}) :
    ∃ y ≠ 0, ∀ i, eval₂ (eval a₀) y (F i) = 0 := by
  classical
  by_contra! no_zero
  let part (p : κ × Fin (d + 1)) := homogeneousComponent p.2 (F p.1)
  have origin (y) (zero : ∀ p, eval₂ (eval a₀) y (part p) = 0) : y = 0 := by_contra fun hy ↦ by
    obtain ⟨i, ne⟩ := no_zero y hy
    rw [← (F i).sum_homogeneousComponent, eval₂_sum] at ne
    exact ne (Finset.sum_eq_zero fun e he ↦ zero (i, ⟨e, by grind⟩))
  obtain ⟨M, entries, det_ne, vanishes⟩ := exists_macaulay_det_ne_zero (eval a₀) (f := part)
    (fun p ↦ ⟨p.2, p.2.is_le, homogeneousComponent_isHomogeneous ..⟩) origin le_rfl
  have entry_le (s t) : (M s t).totalDegree ≤ 1 := by
    obtain zero | ⟨p, α, eq⟩ := entries s t <;>
      simp [*, part, coeff_homogeneousComponent, apply_ite totalDegree, apply_ite (· ≤ 1)]
  have small : M.det.totalDegree ≤ e ^ Fintype.card ι := by
    grw [totalDegree_det_le entry_le, one_mul, Fintype.card_coe,
      card_finsuppAntidiag_le, Nat.add_one_le_of_lt he]
  refine det_ne (dense M.det (fun a ⟨y, hy, zero⟩ ↦ vanishes (eval a) y hy fun p ↦ ?_) small)
  rw [← eval_map, map_homogeneousComponent]
  exact eval_homogeneousComponent_eq_zero_of_smul (fun t ht ↦ (eval_map ..).trans (zero t ht _)) _
end MvPolynomial
end

-- Lib.Field.Automorphism.GenericPoint
alias Up0324_funext := funext
section
open MeasureTheory MvPolynomial Set
variable (K : Type) {ι β : Type} [Field K] [Countable K] [Algebra K ℂ] [Fintype ι] [Countable β]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E]
  [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
theorem ae_specializesOver {f : β → E → ℂ} (hf : ∀ i z, AnalyticAt ℝ (f i) z) (σ : ℂ ≃+* ℂ) :
    ∀ᵐ z, ∀ y, SpecializesOver K (σ <| f · z) (σ <| f · y) := by
  let g (q : MvPolynomial β K) (z) := σ.symm (q.aeval (σ <| f · z))
  have analytic (q z) : AnalyticAt ℝ (g q) z := by
    induction q using induction_on <;>
      simp_all [g, analyticAt_const, AnalyticAt.fun_add, AnalyticAt.fun_mul]
  filter_upwards [ae_all_iff.2 fun q ↦ SeveralVariables.ae_eq_zero_of_apply_eq_zero (analytic q)]
    with z generic y q zero
  simpa [g] using congrFun (generic q (by simp [g, zero])) y
variable (ι) in
theorem ae_algebraicIndependent : ∀ᵐ z : ι → ℂ, AlgebraicIndependent K z := by
  have coordinate (i) (z : ι → ℂ) : AnalyticAt ℝ (· i) z := (analyticAt_pi_iff.1 analyticAt_id) i
  filter_upwards [ae_specializesOver K coordinate (.refl ℂ)] with z
    (generic : ∀ y, SpecializesOver K z y)
  refine algebraicIndependent_iff.2 fun q zero ↦ ?_
  have vanishes : q.map (algebraMap K ℂ) = 0 :=
    MvPolynomial.funext fun y ↦ by simpa [aeval_def] using generic y q zero
  rwa [map_eq_zero_iff _ (map_injective _ (algebraMap K ℂ).injective)] at vanishes
theorem ae_exists_proportional_algEquiv_comp {f f' : E → ι → ℂ}
    (hf : ∀ z, AnalyticAt ℝ f z) (hf' : ∀ z, AnalyticAt ℝ f' z)
    {σ : ℂ ≃+* ℂ} (total : Relator.BiTotal fun y y' ↦ Proportional (f' y') (σ ∘ f y)) :
    ∀ᵐ y, ∀ᵐ y', ∃ z, Proportional (f' y') (σ ∘ f z) ∧
      ∃ ρ : Gal(ℂ/K), Proportional (f z) (ρ ∘ f y) := by
  have generic {g : E → ι → ℂ} (hg : ∀ z, AnalyticAt ℝ g z) (τ : ℂ ≃+* ℂ) :
      ∀ᵐ y, ∃ x, Proportional (g y) x ∧
        ∀ z x', Proportional (g z) x' → SpecializesOver K (τ ∘ x) (τ ∘ x') := by
    have analytic (i q) : AnalyticAt ℝ (fun q : E × ℂ ↦ q.2 * g q.1 i) q :=
      analyticAt_snd.mul ((analyticAt_pi_iff.1 (hg _) i).comp analyticAt_fst)
    have : (volume : Measure (E × ℂ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure ..
    filter_upwards [Measure.ae_ae_of_ae_prod (ae_specializesOver K analytic τ)] with y hy
    obtain ⟨t, ne, special⟩ := ((volume.ae_ne 0).and hy).exists
    refine ⟨t • g y, ⟨t, ne, rfl⟩, ?_⟩
    rintro z _ ⟨s, -, rfl⟩
    exact special (z, s)
  filter_upwards [generic hf (.refl ℂ)] with y ⟨x, at_y, forth⟩
  filter_upwards [generic hf' σ.symm] with y' ⟨x', at_y', back⟩
  obtain ⟨z', rel'⟩ := total.1 y
  obtain ⟨z, rel⟩ := total.2 y'
  have at_z : Proportional (f z) (σ.symm ∘ x') := by
    simpa [Function.comp_def] using! (rel.symm.trans at_y').map σ.symm
  have down : SpecializesOver K (σ.symm ∘ x') x := by
    simpa [Function.comp_def] using! back z' _ (rel'.trans (at_y.map σ))
  obtain ⟨ρ, eq : ρ ∘ x = σ.symm ∘ x'⟩ := (forth z _ at_z).exists_algEquiv_comp_eq down
  exact ⟨z, rel, ρ, at_z.trans (eq ▸ (at_y.map ρ).symm)⟩
omit [Countable K] [Countable β]
variable {R : Type} [CommRing R] [Algebra ℂ R] [Algebra K R] [IsScalarTower K ℂ R] {x : β → ℂ}
  {y : β → R} {F : MvPolynomial β ℂ}
theorem MvPolynomial.exists_aeval_ne_zero_forall_conjugate_imp (ne : aeval y F ≠ 0) :
    ∃ G : MvPolynomial β K, G.support ⊆ F.support ∧ aeval y G ≠ 0 ∧
      ∀ x : β → ℂ, (∀ τ : Gal(ℂ/K), eval (τ ∘ x) F = 0) → aeval x G = 0 := by
  let φ : ℂ →ₐ[K] Gal(ℂ/K) → ℂ := .pi fun τ ↦ τ
  obtain ⟨G, support, G_ne, descends⟩ := exists_aeval_ne_zero_of_linearIndependent K φ
    (FixedPoints.linearIndependent_smul (Module.Basis.ofVectorSpace K ℂ).linearIndependent) ne
  refine ⟨G, support, G_ne, fun x root ↦ descends x (Up0324_funext fun τ ↦ ?_)⟩
  simpa [φ, eval_eq, eval₂_eq] using congrArg τ (root τ.symm)
variable {K}
theorem SpecializesOver.aeval_eq_zero_of_forall_conjugate (h : SpecializesOver K x y)
    (root : ∀ τ : Gal(ℂ/K), eval (τ ∘ x) F = 0) : F.aeval y = 0 := by
  by_contra ne
  obtain ⟨G, -, G_ne, zero⟩ := exists_aeval_ne_zero_forall_conjugate_imp K ne
  exact G_ne (h G (zero x root))
open Algebra.TensorProduct in
theorem isPrime_vanishingIdeal_conjugates [IsAlgClosed K] :
    (vanishingIdeal ℂ (range fun τ : Gal(ℂ/K) ↦ τ ∘ x)).IsPrime := by
  let ξ : β → TensorProduct K ℂ ℂ := includeRight (R := K) (A := ℂ) ∘ x
  have forth : SpecializesOver K x ξ := .algHom_comp x _
  have back (τ : Gal(ℂ/K)) : SpecializesOver ℂ ξ (τ ∘ x) := by
    simpa [ξ, Function.comp_def] using
      SpecializesOver.algHom_comp ξ (productLeftAlgHom (.id ℂ ℂ) τ.toAlgHom)
  convert RingHom.ker_isPrime (aeval (R := ℂ) ξ)
  exact Ideal.ext fun F ↦
    forall_mem_range.trans ⟨forth.aeval_eq_zero_of_forall_conjugate, fun zero τ ↦ back τ F zero⟩
end

-- Lib.Definable.Basic
section
open MvPolynomial Set
namespace Size
variable {Ω ι : Type*} [Field Ω] {σ : GrowthScale} {s g g' : ℕ} {S T : Set Ω} {A : Set (ι → Ω)}
  {x y : ι → Ω}
def IsConstructibleOfSize (g : ℕ) (S : Set Ω) (A : Set (ι → Ω)) : Prop :=
  ∀ x y, SameSmallRelations g (graphOn id S ∪ pairs x y) → x ∈ A → y ∈ A
namespace IsConstructibleOfSize
variable (hA : IsConstructibleOfSize g S A)
include hA
theorem mono (hg : g ≤ g') (hST : S ⊆ T := by rfl) : IsConstructibleOfSize g' T A :=
  fun x y alike => hA x y (alike.mono hg (union_subset_union_left _ (image_mono hST)))
theorem mem_iff_of_sameSmallRelations (alike : SameSmallRelations g (graphOn id S ∪ pairs x y)) :
    x ∈ A ↔ y ∈ A :=
  ⟨hA x y alike, hA y x <| sameSmallRelations_graph_id_union_pairs_iff.2 fun P hP =>
    (sameSmallRelations_graph_id_union_pairs_iff.1 alike P hP).symm⟩
theorem ringHom_comp_mem (τ : Ω →+* Ω) (hτ : ∀ c ∈ S, τ c = c) (hy : y ∈ A) : τ ∘ y ∈ A := by
  refine hA y (τ ∘ y) ((sameSmallRelations_graph_of_injective τ.injective univ).mono le_rfl ?_) hy
  rintro _ (⟨c, hc, rfl⟩ | ⟨i, rfl⟩)
  · exact ⟨c, trivial, by simp [hτ c hc]⟩
  · exact ⟨y i, trivial, rfl⟩
end IsConstructibleOfSize
variable {Ω κ : Type} [Field Ω] [IsAlgClosed Ω] [Fintype κ] {S : Set Ω}
    {A : Set (κ → Ω)} {y : κ → Ω}
theorem IsConstructibleOfSize.exists_mem_smallPolyRoots (hA : IsConstructibleOfSize (σ s) S A)
    (hS : S.Finite) (hσ : σ.Absorbs id) (card : S.ncard + Fintype.card κ ≤ σ s)
    (nonempty : A.Nonempty) : ∃ y ∈ A, ∀ i, y i ∈ smallPolyRoots (σ (s + 42)) S :=
  have ⟨x, hx⟩ := nonempty
  have ⟨y, small, keeps⟩ := exists_preservesIntegrality_smallPolyRoots ⊤ hσ hS card x
  ⟨y, hA x y keeps.sameSmallRelations hx, range_subset_iff.1 small⟩
end Size
end

-- Lib.Lie.Grading.Raising
section
open Matrix
namespace LieLattice.IsGradingElement
variable {n : ℕ} {L : LieLattice n} {K : Type} [Field K] [CharZero K] {h m : Fin n → K}
  {S : Set ℤ} (graded : L.IsGradingElement h S)
include graded
theorem exists_mulVec_eq_add (hm : m ∈ L.degreeGE h 1) :
    ∃ u ∈ L.elementaryGroup (L.degreeGE h 1), u.1 *ᵥ h = h + m := by
  obtain ⟨c, bounded⟩ := graded.exists_isBoundedGrading
  let F (d : ℕ) := L.degreeGE h (d + 1)
  have anti : Antitone F := fun _ _ _ ↦ degrees_mono (by grind)
  have bot : F c = ⊥ := bounded.degreeGE_eq_bot (by simp)
  have nilpotent (y) (hy : y ∈ F 0) : L.ad K y ^ n = 0 :=
    ad_pow_eq_zero (graded.isNilpotent_ad_of_mem_degreeGE_one hy)
  have raises (y) (hy : y ∈ F 0) (d w) (hw : w ∈ F d) : ⁅y, w⁆ ∈ F (d + 1) := lie_mem_degrees hy hw
  have onto : F 0 ≤ (F 0).map (L.ad K h).mulVecLin := degrees_le_map_ad
  exact exists_mem_elementaryGroup_mulVec_eq_add (F := F) (by simp [Nat.factorial_ne_zero])
    anti bot nilpotent raises onto hm
theorem add (hm : m ∈ L.degreeGE h 1) : L.IsGradingElement (h + m) S := by
  obtain ⟨u, hu, eq⟩ := graded.exists_mulVec_eq_add hm
  exact eq ▸ graded.map (elementaryGroup_le_autGroup hu)
theorem degreeGE_add (hm : m ∈ L.degreeGE h 1) (j : ℤ) :
    L.degreeGE (h + m) j = L.degreeGE h j := by
  obtain ⟨u, hu, eq⟩ := graded.exists_mulVec_eq_add hm
  rw [← eq, degreeGE, ← map_degrees (elementaryGroup_le_autGroup hu)]
  exact map_eq_of_mem_elementaryGroup hu fun _ ha _ hw ↦ lie_mem_degrees ha hw
end LieLattice.IsGradingElement
end

-- Lib.Height.Discriminant
section
open Module Real IntermediateField Submodule
namespace NumberField
variable {L : Type*} [Field L] [NumberField L]
theorem abs_discr_le_of_span_eq_top {B : ℝ}
    (spans : span ℚ {y : L | IsIntegral ℤ y ∧ house y ≤ B} = ⊤) :
    |(discr L : ℝ)| ≤ (finrank ℚ L * B) ^ (2 * finrank ℚ L) := by
  classical
  obtain ⟨b, hb⟩ := (integralBasis L).exists_forall_mem_of_span_eq_top spans
  let ω := RingOfIntegers.basis L
  let x i : 𝓞 L := ⟨b i, (hb i).1⟩
  have det_eq : (ω.det x : ℚ) = (integralBasis L).det b :=
    (Int.cast_det _).trans <| congrArg _ <|
      Matrix.ext fun i j ↦ (integralBasis_repr_apply L (x j) i).symm
  have ne : ω.det x ≠ 0 := by simpa [← det_eq] using (integralBasis L).isUnit_det b
  calc |(discr L : ℝ)| ≤ ω.det x ^ 2 * |(discr L : ℝ)| := by
        grw [← sq_abs, ← Int.cast_abs (a := ω.det x), ← Int.one_le_abs ne]
        simp
    _ ≤ _ := det_sq_mul_abs_discr_le ω fun i ↦ (hb i).2
theorem log_abs_discr_le_of_generators_height_le {T : Set L} (hT : adjoin ℚ T = ⊤) {H : ℝ}
    (hH : 0 ≤ H) (height_le : ∀ t ∈ T, absLogHeight₁ t ≤ H) :
    log |(discr L : ℝ)| ≤ 4 * finrank ℚ L ^ 4 * (H + 1) := by
  set d := finrank ℚ L
  have : Fintype T := ((finite_setOf_absLogHeight₁_le L H).subset height_le).fintype
  obtain ⟨b, mem : ∀ i : Fin d, b i ∈ span ℚ T ^ (i : ℕ)⟩ :=
    Field.exists_basis_mem_graded (F := ℚ) (x := ((↑) : T → L)) (span ℚ T ^ ·)
      (by simpa using hT) fun t ↦ by simpa using subset_span t.2
  let B := exp (d * (d * H))
  have spans : span ℚ {y : L | IsIntegral ℤ y ∧ house y ≤ B * B} = ⊤ := by
    rw [eq_top_iff, ← b.span_eq, span_le, Set.range_subset_iff]
    refine fun i ↦ span_le.2 (fun y hy ↦ ?_) ((span_pow ..).le (mem i))
    have y_le : absLogHeight₁ y ≤ d * H := by
      obtain ⟨t, ht, rfl⟩ := Set.mem_pow_iff_prod.1 hy
      grw [absLogHeight₁_prod_le, height_le _ (ht _), Fin.sum_const, nsmul_eq_mul, i.2.le]
    obtain ⟨a, ne, a_le : a ≤ Height.mulHeight₁ y, integral⟩ := exists_nat_le_mulHeight₁ y
    replace a_le : a ≤ B := a_le.trans <| le_exp_of_log_le <| by
      grw [← y_le, finrank_mul_absLogHeight₁, Height.logHeight₁_eq_log_mulHeight₁]
    have house_le : house y ≤ B := house_le_iff_forall_embedding.2 fun σ ↦ le_exp_of_log_le <| by
      grw [← y_le, ← abs_log_norm_le_finrank_mul_absLogHeight₁ y σ, ← le_abs_self]
    rw [SetLike.mem_coe, ← smul_mem_iff _ (mod_cast ne : (a : ℚ) ≠ 0), Nat.cast_smul_eq_nsmul,
      nsmul_eq_mul]
    exact subset_span ⟨integral, by grw [house_nat_mul, house_le, a_le]⟩
  have one_le : (1 : ℝ) ≤ d := mod_cast finrank_pos
  calc log |(discr L : ℝ)| ≤ log ((exp d * (B * B)) ^ (2 * d)) := by
        grw [abs_discr_le_of_span_eq_top spans, ← add_one_le_exp, ← zero_le_one' ℝ, add_zero]
        simpa using discr_ne_zero L
    _ = 4 * d ^ 3 * H + 2 * d ^ 2 := by
        simp [B, ← exp_add]
        ring
    _ ≤ 4 * d ^ 4 * H + 4 * d ^ 4 := by gcongr <;> norm_num
    _ = _ := by ring
end NumberField
end
