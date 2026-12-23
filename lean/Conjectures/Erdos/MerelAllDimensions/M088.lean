import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M078
import Conjectures.Erdos.MerelAllDimensions.M085
import Conjectures.Erdos.MerelAllDimensions.M086

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- Lib.Abelian.Variety.BasePointFree
section
abbrev sourceTypeUp0034.{u} {α : Sort u} (_ : α) : Sort u := α
open AlgebraicGeometry FunctionField IsScalarTower MvPolynomial
noncomputable section
section Normal
variable {R F S ι : Type*} [CommRing R] [IsIntegrallyClosed R] [Field F] [Algebra R F]
  [IsFractionRing R F] [CommRing S] [Algebra R S]
theorem MvPolynomial.exists_map_eq_C_mul_and_ne_zero_of_dvd {Φ : MvPolynomial ι F}
    {Ψ : MvPolynomial ι R} (dvd : Φ ∣ Ψ.map (algebraMap R F)) (ev : MvPolynomial ι R →ₐ[R] S)
    (ne : ev Ψ ≠ 0) : ∃ m G, map (algebraMap R F) G = C m * Φ ∧ ev G ≠ 0 := by
  obtain ⟨M, eq⟩ := dvd
  have lifts (ν) : C (M.coeff ν) * Φ ∈ Set.range (map (algebraMap R F)) := by
    refine mem_range_map_iff_coeffs_subset.2 fun _ mem ↦ ?_
    obtain ⟨μ, -, rfl⟩ := mem_coeffs_iff.1 mem
    rw [coeff_C_mul]
    exact IsIntegrallyClosed.isIntegral_iff.1 <| AddMonoidAlgebra.isIntegral_coeff_mul_coeff
      (fun κ ↦ by simpa only [mul_comm M, ← eq, coeff_map] using isIntegral_algebraMap) ν μ
  choose G map_eq using lifts
  have sum_eq : Ψ = ∑ ν ∈ M.support, G ν * monomial ν 1 := by
    refine map_injective _ (IsFractionRing.injective R F) ?_
    simp [eq, map_eq, mul_right_comm _ Φ, C_mul_monomial, ← Finset.sum_mul, mul_comm Φ]
  by_contra! zero
  have vanishes (ν) : ev (G ν) = 0 := zero _ _ (map_eq ν)
  simp [sum_eq, vanishes] at ne
end Normal
theorem IsTranscendenceBasis.finite_setOf_comp_eq {K F E : Type} [Field K] [Field F]
    [Field E] [Algebra K F]
    [Algebra K E] [Algebra.EssFiniteType K F] {g : ℕ} {x : Fin g → F}
    (hx : IsTranscendenceBasis K x)
    (c : Fin g → E) : {χ : F →ₐ[K] E | χ ∘ x = c}.Finite := by
  by_contra infinite
  obtain ⟨χ₀, rfl⟩ := Set.Infinite.nonempty infinite
  let M := IntermediateField.adjoin K (Set.range x)
  have := hx.finiteDimensional_adjoin
  algebraize [(χ₀.comp M.val).toRingHom]
  have agree (χ : F →ₐ[K] E) (eq : χ ∘ x = χ₀ ∘ x) : χ.comp M.val = χ₀.comp M.val :=
    IntermediateField.adjoin_algHom_ext K fun _ ⟨j, mem⟩ ↦ mem ▸ congrFun eq j
  exact infinite <| (Set.finite_range fun χ : F →ₐ[M] E ↦ χ.restrictScalars K).subset
    fun χ eq ↦ ⟨⟨χ, AlgHom.congr_fun (agree χ eq)⟩, rfl⟩
theorem IsTranscendenceBasis.exists_algHom_of_placeOver {K F L E ι : Type} [Field K] [Field F]
    [Field L] [Field E] [Algebra K F] [Algebra K L] [Algebra K E] {x : ι → F} {T : ι → E}
    (hx : IsTranscendenceBasis K x) (hT : AlgebraicIndependent K T) {χ : F →ₐ[K] L}
    (φ : PlaceOver K L E) (value : ∀ j, χ (x j) ∈ φ.ring ∧ φ.toSpecialization (χ (x j)) = T j) :
    ∃ χ' : F →ₐ[K] E, χ' ∘ x = T ∧ ∀ f, χ f ∈ φ.ring ∧ φ.toSpecialization (χ f) = χ' f := by
  let O := φ.isAlgHomOn.subalgebra.comap χ
  let ρ : O →ₐ[K] E :=
    (φ.isAlgHomOn.toAlgHom subset_rfl).comp ((χ.comp O.val).codRestrict _ Subtype.property)
  let t (j) : O := ⟨x j, (value j).1⟩
  have basis : IsTranscendenceBasis K t := .of_comp O.val Subtype.val_injective hx
  have image : ρ ∘ t = T := funext fun j ↦ (value j).2
  have injective : Function.Injective ρ :=
    basis.injective_of_algebraicIndependent_comp (by rwa [image])
  have finite (f) : χ f ∈ φ.ring := by
    by_contra pole
    obtain ⟨mem, zero⟩ : χ f⁻¹ ∈ φ.ring ∧ φ.toSpecialization (χ f⁻¹) = 0 := by
      simpa using φ.inv_mem_and_eq_zero pole
    have inv_eq : (⟨f⁻¹, mem⟩ : O) = 0 := (map_eq_zero_iff ρ injective).1 zero
    obtain rfl : f = 0 := inv_eq_zero.1 congr(($inv_eq).1)
    simp at pole
  exact ⟨ρ.comp ((AlgHom.id K F).codRestrict O finite), image, fun f ↦ ⟨finite f, rfl⟩⟩
theorem AlgebraicIndependent.exists_forall_aeval_eq_zero_iff_dvd {F L : Type} [Field F] [Field L]
    [Algebra F L] {g : ℕ} {t : Fin g → L} (ht : AlgebraicIndependent F t) (s : L) :
    ∃ Φ, ∀ Ψ, aeval (R := F) (Option.elim · s t) Ψ = 0 ↔ Φ ∣ Ψ := by
  by_cases free : AlgebraicIndependent F (Option.elim · s t)
  · exact ⟨0, by simp [map_eq_zero_iff _ free]⟩
  · exact (ht.exists_prime_forall_aeval_eq_zero_iff_dvd free (.refl _)).imp fun _ ↦ And.right
namespace AbelianVariety
variable {K E L : Type} [Field K] [Field E] [Field L] [Algebra K E] [Algebra K L]
  {A : AbelianVariety K}
variable (A) in
structure FiniteMorphismToProj where
  ι : Type
  [fintype : Fintype ι]
  coord {i : K →+* ℂ} (P : A.points i) : ι → ℂ
  regular {i : K →+* ℂ} (P : A.points i) : ∃ V, ∃ r : ι → Γ(A.toOver.left, V),
    PointMem P V ∧ pointValue P V ∘ r ≠ 0 ∧ ∀ {i'} {Q : A.points i'},
      PointMem Q V → pointValue Q V ∘ r ≠ 0 → Proportional (coord Q) (pointValue Q V ∘ r)
  finite_fibre {i} (P : A.points i) : {Q : A.points i | Proportional (coord P) (coord Q)}.Finite
namespace FiniteMorphismToProj
instance srcUp00341 : sourceTypeUp0034 (@fintype) := @fintype
variable (f : A.FiniteMorphismToProj) {i i' : K →+* ℂ}
theorem proportional_coord_pointsMap {σ : ℂ ≃+* ℂ} (hσ : (σ : ℂ →+* ℂ).comp i = i')
    (P : A.points i) : Proportional (f.coord (A.pointsMap _ hσ P)) (σ ∘ f.coord P) := by
  obtain ⟨V, r, mem, ne, value⟩ := f.regular P
  have conjugate : pointValue (A.pointsMap _ hσ P) V ∘ r = σ ∘ pointValue P V ∘ r :=
    funext fun j ↦ pointValue_pointsMap mem _ hσ (r j)
  have ne' : σ ∘ pointValue P V ∘ r ≠ 0 := by simpa [funext_iff] using ne
  refine (value (mem.pointsMap _ hσ) (conjugate.trans_ne ne')).trans ?_
  rw [conjugate]
  exact ((value mem ne).map σ).symm
end FiniteMorphismToProj
theorem reduction_pointOfEmbedding_eq_iff (π : PlaceOver K L E) {ψ : A.functionField →ₐ[K] L}
    {ψ' : A.functionField →ₐ[K] E} :
    A.reduction π (A.pointOfEmbedding ψ) = A.pointOfEmbedding ψ' ↔
      ∀ f, ψ f ∈ π.ring ∧ π.toSpecialization (ψ f) = ψ' f := by
  refine ⟨fun reduces f ↦ ?_, fun values ↦ reduction_mapPoints _ values _⟩
  obtain ⟨U, -, _, s, rfl⟩ := A.exists_germToFunctionField_eq f
  have mem := pointMem_pointOfEmbedding (U := U) ψ'
  simp only [← pointValue_pointOfEmbedding, ← reduces] at mem ⊢
  exact mem.of_reduction.2 s
section Translate
variable {x : Fin A.dim → A.functionField} (hx : IsTranscendenceBasis K x)
  {ψ : A.functionField →ₐ[K] L} {t : Fin A.dim → L} [Algebra K ℂ] [Algebra ℂ E]
  [IsScalarTower K ℂ E] {T : Fin A.dim → E} {P : A.points (algebraMap K ℂ)}
variable (x T) in
def IsTranslate {R : Type} [CommRing R] [Algebra K R] [Algebra R E] [IsScalarTower K R E]
    (P : A.points (algebraMap K R)) (ψ : A.functionField →ₐ[K] E) : Prop :=
  ∃ χ : _ →ₐ[K] E, χ ∘ x = T ∧
    A.pointOfEmbedding ψ = A.mapPoints (toAlgHom K R E) P + A.pointOfEmbedding χ
include hx
theorem finite_setOf_isTranslate {Z : Set E} (hZ : Z.Finite) :
    {P : A.points (algebraMap K ℂ) | ∃ ψ, IsTranslate x T P ψ ∧ ∀ j, ψ (x j) ∈ Z}.Finite := by
  have sums : {ψ : _ →ₐ[K] E | ∀ j, ψ (x j) ∈ Z}.Finite :=
    (Set.Finite.pi' fun _ ↦ hZ).preimage' (f := fun ψ : _ →ₐ[K] E ↦ ψ ∘ x)
      fun c _ ↦ hx.finite_setOf_comp_eq c
  have differences :=
    sums.image2 (A.pointOfEmbedding · - A.pointOfEmbedding ·) (hx.finite_setOf_comp_eq T)
  refine (differences.preimage (A.mapPoints_injective (toAlgHom K ℂ E)).injOn).subset ?_
  rintro P ⟨ψ, ⟨χ, above, sum⟩, mem⟩
  exact ⟨ψ, mem, χ, above, sub_eq_of_eq_add sum⟩
variable (hT : AlgebraicIndependent ℂ T)
include hT
section Specialization
variable {R : Type} [CommRing R] [Algebra K R] [Algebra R L] [Algebra R ℂ] [Algebra R E]
  [IsScalarTower K R L] [IsScalarTower K R ℂ] [IsScalarTower K R E] [IsScalarTower R ℂ E]
  {Q : A.points (algebraMap K R)} (translate : IsTranslate x t Q ψ)
  (special : A.mapPoints (toAlgHom K R ℂ) Q = P)
include translate special
theorem exists_isTranslate_of_placeOver (φ : PlaceOver R L E)
    (value : ∀ j, t j ∈ φ.ring ∧ φ.toSpecialization (t j) = T j) :
    ∃ ψ', IsTranslate x T P ψ' ∧ ∀ f, ψ f ∈ φ.ring ∧ φ.toSpecialization (ψ f) = ψ' f := by
  obtain ⟨χ, rfl, sum⟩ := translate
  have over_K := φ.isAlgHomOn.restrictScalars K
  let π : PlaceOver K L E :=
    { φ with
      algebraMap_mem := over_K.algebraMap_mem
      hom_algebraMap c := (φ.toSpecialization_coe _).symm.trans (over_K.map_algebraMap c) }
  obtain ⟨χ', image, reduced⟩ :=
    hx.exists_algHom_of_placeOver (hT.restrictScalars (algebraMap K ℂ).injective) π value
  obtain ⟨ψ', sum'⟩ := add_mem_range_pointOfEmbedding P (χ := χ') (by rwa [image])
  have reduces : A.reduction π (A.pointOfEmbedding ψ) = A.pointOfEmbedding ψ' := by
    rw [sum, sum', ← special, A.mapPoints_mapPoints, map_add]
    congr 1
    · exact reduction_mapPoints _ (fun a ↦ ⟨φ.algebraMap_mem a,
        (φ.toSpecialization_algebraMap a).trans (algebraMap_apply R ℂ E a)⟩) Q
    · exact (reduction_pointOfEmbedding_eq_iff π).2 reduced
  exact ⟨ψ', ⟨χ', image, sum'⟩, (reduction_pointOfEmbedding_eq_iff π).1 reduces⟩
variable [IsAlgClosed E]
theorem exists_relation_aeval_ne_zero (j) : ∃ Ψ : MvPolynomial _ R,
    aeval (Option.elim · (ψ (x j)) t) Ψ = 0 ∧ aeval (Option.elim · 0 T) Ψ ≠ 0 := by
  by_contra! specializes
  obtain ⟨φ, value⟩ := SpecializesOver.exists_placeOver specializes
  obtain ⟨ψ', -, image⟩ :=
    exists_isTranslate_of_placeOver hx hT translate special φ (value <| some ·)
  have zero : ψ' (x j) = 0 := (image (x j)).2.symm.trans (value none).2
  exact hx.1.ne_zero j ((map_eq_zero ψ').1 zero)
theorem exists_isTranslate_specializesOver (free : AlgebraicIndependent R t) :
    ∃ ψ', IsTranslate x T P ψ' ∧ ∀ j,
      SpecializesOver R (Option.elim · (ψ (x j)) t) (Option.elim · (ψ' (x j)) T) := by
  obtain ⟨φ, value⟩ := (free.specializesOver T).exists_placeOver
  obtain ⟨ψ', translate', image⟩ := exists_isTranslate_of_placeOver hx hT translate special φ value
  exact ⟨ψ', translate', fun j ↦
    φ.isAlgHomOn.specializesOver_of_apply_eq (Option.forall.2 ⟨image (x j), value⟩)⟩
end Specialization
theorem exists_regular_multiple_isTranslate_root [IsAlgClosed E] [Algebra A.functionField L]
    [IsScalarTower K A.functionField L]
    (translate : IsTranslate x t (A.pointOfEmbedding (.id K _)) ψ)
    (free : AlgebraicIndependent A.functionField t)
    {Φ : Fin A.dim → MvPolynomial _ A.functionField}
    (dvd_iff : ∀ j Ψ, aeval (Option.elim · (ψ (x j)) t) Ψ = 0 ↔ Φ j ∣ Ψ) :
    ∃ (V : A.toOver.left.Opens) (_ : Nonempty V), PointMem P V ∧ ∃ G m,
      map (algebraMap Γ(A.toOver.left, V) _) G = C m * ∏ j, Φ j ∧ ∃ p : MvPolynomial _ ℂ,
      (∀ μ, p.coeff μ = pointValue P V (G.coeff μ)) ∧ aeval (Option.elim · 0 T) p ≠ 0 ∧
        ∃ ψ', IsTranslate x T P ψ' ∧ ∀ j, aeval (Option.elim · (ψ' (x j)) T) p = 0 := by
  obtain ⟨V, hV, hP⟩ := P.exists_isAffineOpen_pointMem
  have := hP.nonempty
  let F := A.functionField
  let R := Γ(A.toOver.left, V)
  have : Algebra.Smooth K R := (Curve.AffineChart.ofIsAffineOpen _ hV).smooth
  have : IsIntegrallyClosed R := .of_formallySmooth K _
  have := functionField_isFractionRing_of_isAffineOpen _ _ hV
  have generic := pointMem_pointOfEmbedding (U := V) (toAlgHom K F L)
  algebraize [(valueAlgHom generic).toRingHom, (valueAlgHom hP).toRingHom,
    ((toAlgHom K ℂ E).comp (valueAlgHom hP)).toRingHom]
  have : IsScalarTower R F L := .of_algebraMap_eq fun b ↦
    (valueAlgHom_apply ..).trans (pointValue_pointOfEmbedding ..)
  have : IsScalarTower R ℂ E := .of_algebraMap_eq' rfl
  have special : A.mapPoints (toAlgHom K R ℂ) (universalPoint hV) = P :=
    mapPoints_universalPoint hV hP
  replace translate : IsTranslate x t (universalPoint hV) ψ := by
    obtain ⟨χ, above, sum⟩ := translate
    rw [A.mapPoints_pointOfEmbedding, AlgHom.comp_id, ← mapPoints_universalPoint hV generic] at sum
    exact ⟨χ, above, sum⟩
  choose Ψ root ne using exists_relation_aeval_ne_zero (R := R) hx hT translate special
  have dvd : ∏ j, Φ j ∣ (∏ j, Ψ j).map (algebraMap R F) := by
    rw [map_prod]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun j _ ↦ by rw [← dvd_iff, aeval_map_algebraMap, root]
  obtain ⟨m, G, map_eq, G_ne⟩ :
      ∃ m G, map (algebraMap R F) G = C m * ∏ j, Φ j ∧ aeval (Option.elim · 0 T) G ≠ 0 :=
    exists_map_eq_C_mul_and_ne_zero_of_dvd dvd _ (by simpa [Finset.prod_eq_zero_iff] using ne)
  have relation (j) : aeval (Option.elim · (ψ (x j)) t) G = 0 := by
    rw [← aeval_map_algebraMap F, map_eq, dvd_iff]
    exact (Finset.dvd_prod_of_mem Φ (Finset.mem_univ j)).mul_left _
  obtain ⟨ψ', translate' : IsTranslate x T P ψ', specializes⟩ :=
    exists_isTranslate_specializesOver hx hT translate special
      (free.restrictScalars (IsFractionRing.injective R F))
  refine ⟨V, inferInstance, hP, G, m, map_eq, G.map (algebraMap R ℂ),
    fun μ ↦ (coeff_map ..).trans (valueAlgHom_apply ..), ?_⟩
  simp only [aeval_map_algebraMap]
  exact ⟨G_ne, ψ', translate', fun j ↦ specializes j G (relation j)⟩
end Translate
variable (A) in
theorem exists_finiteMorphismToProj [CharZero K] : Nonempty A.FiniteMorphismToProj := by
  let F := A.functionField
  obtain ⟨x, hx⟩ := exists_isTranscendenceBasis_of_trdeg_eq A.trdeg_functionField
  have general (k : Type) [Field k] : ∃ t, AlgebraicIndependent k t :=
    ⟨_, algebraicIndependent_X_algebraicClosure (Fin A.dim) k⟩
  obtain ⟨T, hT⟩ := general ℂ
  obtain ⟨t, ht⟩ := general F
  obtain ⟨χ, rfl⟩ :=
    hx.exists_algHom_comp_eq (ht.restrictScalars (algebraMap K F).injective)
  obtain ⟨ψ, sum⟩ := add_mem_range_pointOfEmbedding (A.pointOfEmbedding (.id K F)) ht
  choose equation dvd_iff using fun j ↦ ht.exists_forall_aeval_eq_zero_iff_dvd (ψ (x j))
  let Φ := ∏ j, equation j
  have near (i : K →+* ℂ) (P : A.points i) : letI := i.toAlgebra
      ∃ (V : A.toOver.left.Opens) (_ : Nonempty V), PointMem P V ∧ ∃ G m,
        map (algebraMap Γ(A.toOver.left, V) F) G = C m * Φ ∧ ∃ p : MvPolynomial _ ℂ,
          (∀ μ, p.coeff μ = pointValue P V (G.coeff μ)) ∧ aeval (Option.elim · 0 T) p ≠ 0 ∧
            ∃ ψ', IsTranslate x T P ψ' ∧ ∀ j, aeval (Option.elim · (ψ' (x j)) T) p = 0 :=
    letI := i.toAlgebra
    exists_regular_multiple_isTranslate_root (P := P) hx hT ⟨χ, rfl, sum⟩ ht dvd_iff
  choose V _ mem G m map_eq p coeff_p ne roots using near
  let coord {i} (P : A.points i) (μ : Φ.support) := (p i P).coeff μ
  have multiple (i P μ) : algebraMap _ F ((G i P).coeff μ) = m i P * Φ.coeff μ := by
    rw [← coeff_map, map_eq, coeff_C_mul]
  have outside {i} (P : A.points i) {μ} (notMem : μ ∉ Φ.support) : (p i P).coeff μ = 0 := by
    have zero : (G i P).coeff μ = 0 := by simpa [notMem_support_iff.1 notMem] using multiple i P μ
    let := i.toAlgebra
    rw [coeff_p, zero, ← valueAlgHom_apply (mem i P), map_zero]
  have p_eq {i} {P Q : A.points i} {a : ℂ} (eq : coord Q = a • coord P) : p i Q = a • p i P := by
    ext μ
    by_cases mem : μ ∈ Φ.support
    · simpa [coord] using congrFun eq ⟨μ, mem⟩
    · simp [outside _ mem]
  have coord_ne {i} (P : A.points i) : coord P ≠ 0 := fun zero ↦ ne i P <| by
    rw [p_eq (P := P) (a := 0) (by simp [zero]), zero_smul, map_zero]
  refine ⟨{ ι := Φ.support, coord, regular := fun {i} P ↦ ?_, finite_fibre := fun {i} P ↦ ?_ }⟩
  ·
    have coord_eq {i} (P : A.points i) :
        coord P = pointValue P _ ∘ fun μ : Φ.support ↦ (G i P).coeff μ :=
      funext fun μ ↦ coeff_p i P μ
    refine ⟨V i P, _, mem i P, coord_eq P ▸ coord_ne P, fun {i' Q} hQ ne ↦ ?_⟩
    refine (proportional_iff_forall_mul_eq (coord_ne Q)).2 ⟨ne, fun μ ν ↦ ?_⟩
    rw [coord_eq]
    exact pointValue_mul_eq_of_algebraMap_mul_eq (by simp only [F, multiple]; ring) (mem i' Q) hQ
  ·
    let := i.toAlgebra
    have finite : {z | aeval (Option.elim · z T) (p i P) = 0}.Finite := by
      have at_zero := ne i P
      simp only [aeval_optionElim] at at_zero ⊢
      exact Polynomial.finite_setOfPred_isRoot fun eq ↦ at_zero (by rw [eq, Polynomial.eval_zero])
    refine (finite_setOf_isTranslate (T := T) hx finite).subset fun Q ⟨a, a_ne, eq⟩ ↦ ?_
    simpa [p_eq eq, a_ne] using roots i Q
end AbelianVariety
end
end

-- Lib.Abelian.Theta.Chart
section
open AlgebraicGeometry Filter Heisenberg Matrix SeveralVariables Topology
noncomputable section
namespace AbelianVariety
variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K} (f : A.FiniteMorphismToProj)
namespace FiniteMorphismToProj
theorem exists_isLiftAt (z) : ∃ q, IsLiftAt (fun y ↦ f.coord (A.exp y)) q z := by
  obtain ⟨V, r, mem, ne, value⟩ := f.regular (A.exp z)
  have analytic : AnalyticAt ℂ (fun y ↦ pointValue (A.exp y) V ∘ r) z :=
    .pi fun j ↦ ((A.hasLogDerivAt_exp z).analyticAt_and_fderiv_eq mem (r j)).1
  refine ⟨_, analytic, ne, ?_⟩
  filter_upwards [(A.hasLogDerivAt_exp z).eventually_pointMem mem,
    analytic.continuousAt.eventually_ne ne] with y mem ne using value mem ne
theorem eq_zero_of_line_subset_fibre (w) (same : ∀ t : ℝ,
    Proportional (f.coord (A.expRealCoord 0)) (f.coord (A.expRealCoord (t • w)))) : w = 0 := by
  let H := (LinearMap.toSpanSingleton ℝ _ w).toAddMonoidHom.range
  have : Finite (H.map A.expRealCoord) := (f.finite_fibre _).subset <| by
    rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    exact same t
  refine eq_zero_of_relIndex_intVectors_ne_zero (H := H) ?_ fun t ↦ ⟨t, rfl⟩
  rw [← A.ker_expRealCoord, AddSubgroup.relIndex_ker]
  exact Nat.card_pos.ne'
theorem exists_isAmpleFamily : ∃ E χ ϑ, IsAmpleFamily A.periodMap.complexStructure E ϑ χ ∧
    ∀ x, Proportional (f.coord (A.expRealCoord x)) (ϑ x) := by
  have period (l : _ → ℤ) : A.expRealCoord ((↑) ∘ l) = 0 := A.ker_expRealCoord.ge ⟨l, rfl⟩
  have periodic (l : _ → ℤ) : (f.coord ∘ A.expRealCoord).Periodic ((↑) ∘ l) := by simp [period]
  exact ComplexTorus.exists_isAmpleFamily (e := A.periodMap) f.exists_isLiftAt
    periodic f.eq_zero_of_line_subset_fibre
def riemannForm : Matrix A.PeriodIndex A.PeriodIndex ℤ := f.exists_isAmpleFamily.choose
def semicharacter : (A.PeriodIndex → ℤ) → Circle := f.exists_isAmpleFamily.choose_spec.choose
def theta : (A.PeriodIndex → ℝ) → f.ι → ℂ :=
  f.exists_isAmpleFamily.choose_spec.choose_spec.choose
theorem ample :
    IsAmpleFamily A.periodMap.complexStructure f.riemannForm f.theta f.semicharacter :=
  f.exists_isAmpleFamily.choose_spec.choose_spec.choose_spec.1
theorem lifts (x) : Proportional (f.coord (A.expRealCoord x)) (f.theta x) :=
  f.exists_isAmpleFamily.choose_spec.choose_spec.choose_spec.2 x
end FiniteMorphismToProj
end AbelianVariety
end
end

-- Lib.Automorphic.Holomorphic.DualBasis
section
open Matrix Complex Cocharacter
noncomputable section
section
namespace HermitianDatum
end HermitianDatum
open HermitianDatum
variable {n : ℕ} {D : HermitianDatum n}
namespace HermitianDatum.Chart
variable (c : D.Chart)
def dualBasis :
    Matrix (Fin n) (Fin D.dim) ℂ := (c.exists_leftInverse_basis.choose * (D.killing ℂ)⁻¹)ᵀ
theorem transpose_dualBasis_mul_killing_mul_basis :
    c.dualBasisᵀ * D.killing ℂ * c.basis = 1 := by
  have := (D.isKilling.isUnit_killing ℂ).invertible
  rw [dualBasis, transpose_transpose, inv_mul_cancel_right_of_invertible]
  exact c.exists_leftInverse_basis.choose_spec.1
end HermitianDatum.Chart
variable {R S : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]
theorem HermitianDatum.isShort_base : IsShort ((algebraMap ℂ R) ∘ hodgeCocharacter D.base) := fun a ↦ by
  simpa [pow_three, ← mulVec_mulVec, D.map_ad] using
    (have eqStep1 := D.ad_hodgeCocharacter_pow_three D.base_mem; congr(($eqStep1).map (algebraMap ℂ R) *ᵥ a))
theorem Derivation.comp_lie (δ : Derivation ℂ R R) (a b : Fin n → R) :
    δ ∘ ⁅a, b⁆ = ⁅δ ∘ a, b⁆ + ⁅a, δ ∘ b⁆ := by
  simp only [← D.ad_mulVec, δ.comp_mulVec, D.map_derivation_ad]
namespace HermitianDatum.Chart
variable (c : D.Chart) (z : Fin D.dim → R) {y : Fin n → ℝ}
def grading : Fin n → R := (algebraMap ℂ R) ∘ hodgeCocharacter D.base + c.basis.map (algebraMap ℂ R) *ᵥ z
def plusBasis : Matrix (Fin n) (Fin D.dim) R :=
  D.hodgeProj (-c.grading z) * c.dualBasis.map (algebraMap ℂ R)
theorem map_plusBasis (f : R →ₐ[ℂ] S) : ((plusBasis c z)).map f = c.plusBasis (f ∘ z) := by
  have grading : f ∘ (-(grading c z)) = -c.grading (f ∘ z) := funext (by simp [grading, mulVec, dotProduct])
  have constant : (c.dualBasis.map (algebraMap ℂ R)).map f = c.dualBasis.map (algebraMap ℂ S) := by
    ext
    simp
  rw [plusBasis, plusBasis, Matrix.map_mul, D.map_hodgeProj, grading, constant]
theorem plusBasis_mem {z} {A : Subalgebra ℂ R} (mem : ∀ q, z q ∈ A) (a p) :
    c.plusBasis z a p ∈ A := by
  let z' (q) : A := ⟨z q, mem q⟩
  rw [show z = A.val ∘ z' from rfl, ← map_plusBasis, map_apply]
  exact (c.plusBasis z' a p).2
theorem tangent_neg_grading_coord (hy : y ∈ D.domain) :
    tangent (-c.grading (c.coord y)) = D.pPlus y := by
  rw [← tangent_neg_add_harishChandraCoord hy base_mem_domain,
    ← c.basis_mulVec_harishChandraCoord hy]
  rfl
theorem mem_tangent_base_iff {v} :
    v ∈ tangent ((algebraMap ℂ R) ∘ hodgeCocharacter D.base) ↔ ∃ a, (Matrix.map (basis c) (algebraMap ℂ R)) *ᵥ a = v := by
  have span : c.basis.mulVecLin.range = (D.ad ℂ (hodgeCocharacter D.base) + 1).mulVecLin.ker :=
    c.range_basis.trans (Submodule.ext (by simp [mem_tangent_iff, add_eq_zero_iff_eq_neg]))
  have extended : ((Matrix.map (basis c) (algebraMap ℂ R))).mulVecLin.range =
      ((D.ad ℂ (hodgeCocharacter D.base) + 1).map (algebraMap ℂ R)).mulVecLin.ker := by
    rw [← Submodule.piBaseChange_range, span, Submodule.piBaseChange_ker]
  simpa [mem_tangent_iff, Matrix.map_add, D.map_ad, add_eq_zero_iff_eq_neg] using
    congr(v ∈ $extended).symm
theorem isShort_grading : IsShort (grading c z) :=
  isShort_base.add_of_mem_tangent (c.mem_tangent_base_iff.2 ⟨z, rfl⟩)
theorem mem_tangent_grading_iff {v} : v ∈ tangent (grading c z) ↔ ∃ a, (Matrix.map (basis c) (algebraMap ℂ R)) *ᵥ a = v := by
  rw [grading, isShort_base.tangent_add (c.mem_tangent_base_iff.2 ⟨z, rfl⟩), c.mem_tangent_base_iff]
theorem basis_mulVec_mem_tangent (a) : (Matrix.map (basis c) (algebraMap ℂ R)) *ᵥ a ∈ tangent (grading c z) :=
  (c.mem_tangent_grading_iff z).2 ⟨a, rfl⟩
theorem plusBasis_mulVec_mem_tangent (a) : (plusBasis c z) *ᵥ a ∈ tangent (-(grading c z)) := by
  rw [plusBasis, ← mulVec_mulVec, D.hodgeProj_mulVec]
  exact (c.isShort_grading z).neg.tangentProj_mem_tangent _
theorem plusBasis_coord (hy : y ∈ D.domain) :
    c.plusBasis (c.coord y) = D.hodgeFrame y * (D.coframe * c.dualBasis) := by
  have scalar (Z) (mem : Z ∈ D.pMinus D.base) : ⁅c.grading (c.coord y), Z⁆ = (-1 : ℂ) • Z := by
    rwa [neg_one_smul, ← Cocharacter.mem_tangent_iff, c.mem_tangent_grading_iff,
      ← c.mem_tangent_base_iff]
  have fixed : D.coframe * D.ad ℂ (c.grading (c.coord y)) = D.coframe := by
    simpa using coframe_mul_ad scalar
  have projection : D.coframe * D.hodgeProj (-c.grading (c.coord y)) = D.coframe := by
    simp [LieLattice.hodgeProj, ← Matrix.mul_assoc, Matrix.mul_add, Matrix.mul_sub,
      fixed, ← two_smul ℂ, smul_smul]
  have columns (v) : c.plusBasis (c.coord y) *ᵥ v ∈ D.pPlus y :=
    c.tangent_neg_grading_coord hy ▸ c.plusBasis_mulVec_mem_tangent _ v
  calc _ = D.hodgeFrame y * (D.coframe * c.plusBasis (c.coord y)) :=
        ((hodgeFrame_mul_eq_iff hy).2 columns).symm
    _ = _ := by simp [plusBasis, ← Matrix.mul_assoc D.coframe, projection]
theorem transpose_plusBasis_mulVec {v a} (eq : tangentProj (grading c z) v = (Matrix.map (basis c) (algebraMap ℂ R)) *ᵥ a) :
    (plusBasis c z)ᵀ *ᵥ D.killing R *ᵥ v = a := by
  calc _ = (c.dualBasis.map (algebraMap ℂ R))ᵀ *ᵥ ((D.hodgeProj (-(grading c z)))ᵀ * D.killing R) *ᵥ v := by
        simp [plusBasis, Matrix.mul_assoc]
    _ = (c.dualBasisᵀ * D.killing ℂ * c.basis).map (algebraMap ℂ R) *ᵥ a := by
        rw [D.transpose_hodgeProj_neg_mul_killing, ← mulVec_mulVec, D.hodgeProj_mulVec, eq]
        simp [D.map_killing, transpose_map, Matrix.mul_assoc]
    _ = a := by simp [c.transpose_dualBasis_mul_killing_mul_basis]
theorem transpose_plusBasis_mul_killing_mul_basis : (plusBasis c z)ᵀ * D.killing R * (Matrix.map (basis c) (algebraMap ℂ R)) = 1 :=
  ext_iff_mulVec.2 fun a ↦ by
    simpa [← mulVec_mulVec] using
      c.transpose_plusBasis_mulVec z (tangentProj_of_mem_tangent (c.basis_mulVec_mem_tangent z a))
theorem transpose_basis_mul_killing_mul_plusBasis : (c.basisᵀ * D.killing ℂ).map (algebraMap ℂ R) * (plusBasis c z) = 1 := by
  simpa [D.isSymm_killing.eq, Matrix.mul_assoc, transpose_map, D.map_killing] using
    (have eqStep1 := c.transpose_plusBasis_mul_killing_mul_basis z; congr(($eqStep1)ᵀ))
theorem hodgeProj_grading : D.hodgeProj (grading c z) = (Matrix.map (basis c) (algebraMap ℂ R)) * (plusBasis c z)ᵀ * D.killing R := ext_iff_mulVec.2 fun v ↦ by
  obtain ⟨a, eq : (Matrix.map (basis c) (algebraMap ℂ R)) *ᵥ a = tangentProj (grading c z) v⟩ :=
    (c.mem_tangent_grading_iff z).1 ((c.isShort_grading z).tangentProj_mem_tangent v)
  have coefficients : (plusBasis c z)ᵀ *ᵥ D.killing R *ᵥ v = a := c.transpose_plusBasis_mulVec z eq.symm
  rw [← mulVec_mulVec, ← mulVec_mulVec, coefficients, eq, D.hodgeProj_mulVec]
theorem hodgeProj_neg_grading [Algebra ℚ R] : D.hodgeProj (-(grading c z)) = (plusBasis c z) * (Matrix.map (basis c) (algebraMap ℂ R))ᵀ * D.killing R := by
  have adjoint := calc (D.hodgeProj (-(grading c z)))ᵀ * D.killing R
    _ = D.killing R * D.hodgeProj (grading c z) := D.transpose_hodgeProj_neg_mul_killing _
    _ = ((plusBasis c z) * (Matrix.map (basis c) (algebraMap ℂ R))ᵀ * D.killing R)ᵀ * D.killing R := by
      simp [hodgeProj_grading, D.isSymm_killing.eq, Matrix.mul_assoc]
  exact transpose_injective ((D.isKilling.isUnit_killing R).mul_right_cancel adjoint)
theorem transpose_plusBasis_mulVec_base :
    (plusBasis c z)ᵀ *ᵥ D.killing R *ᵥ (-(algebraMap ℂ R) ∘ hodgeCocharacter D.base) = z := by
  refine c.transpose_plusBasis_mulVec z ?_
  rw [show -(algebraMap ℂ R) ∘ hodgeCocharacter D.base = (Matrix.map (basis c) (algebraMap ℂ R)) *ᵥ z - (grading c z) by simp [grading], map_sub,
    tangentProj_of_mem_tangent (c.basis_mulVec_mem_tangent z z)]
  simp [tangentProj_apply]
theorem dotProduct_killing_eq_zero {a b} (ha : a ∈ tangent (-(grading c z))) (hb : b ∈ tangent (-(grading c z))) :
    (a ⬝ᵥ D.killing R *ᵥ b) = 0 := calc
  (a ⬝ᵥ D.killing R *ᵥ b) = ((grading c z) ⬝ᵥ D.killing R *ᵥ (⁅a, b⁆)) := by rw [← D.killing_assoc, Cocharacter.mem_tangent_neg_iff.1 ha]
  _ = 0 := by simp [(c.isShort_grading z).neg.lie_eq_zero_of_mem_tangent ha hb]
variable (δ : Derivation ℂ R R)
theorem derivation_comp_grading : δ ∘ (grading c z) = (Matrix.map (basis c) (algebraMap ℂ R)) *ᵥ (δ ∘ z) :=
  funext (by simp [grading, mulVec, dotProduct])
theorem comp_sub_lie_mem_tangent {a} (mem : a ∈ tangent (-(grading c z))) :
    δ ∘ a - ⁅δ ∘ (grading c z), a⁆ ∈ tangent (-(grading c z)) := by
  rw [Cocharacter.mem_tangent_neg_iff] at mem ⊢
  have derivative : ⁅(grading c z), δ ∘ a⁆ = δ ∘ a - ⁅δ ∘ (grading c z), a⁆ := by
    rw [eq_sub_iff_add_eq', ← δ.comp_lie, mem]
  have zero : ⁅(grading c z), ⁅δ ∘ (grading c z), a⁆⁆ = 0 := by
    rw [derivation_comp_grading, lie_lie_of_mem_tangent (c.basis_mulVec_mem_tangent ..), mem,
      sub_self]
  rw [lie_sub, zero, sub_zero, derivative]
theorem dotProduct_killing_comp_eq_zero {a b} (ha : a ∈ tangent (-(grading c z))) (hb : b ∈ tangent (-(grading c z))) :
    (a ⬝ᵥ D.killing R *ᵥ (δ ∘ b)) = 0 := calc
  (a ⬝ᵥ D.killing R *ᵥ (δ ∘ b)) = (a ⬝ᵥ D.killing R *ᵥ (δ ∘ b - ⁅δ ∘ (grading c z), b⁆)) + ((δ ∘ (grading c z)) ⬝ᵥ D.killing R *ᵥ (⁅b, a⁆)) := by
    simp [mulVec_sub, ← D.killing_assoc, D.killing_comm _ a]
  _ = 0 := by
    rw [c.dotProduct_killing_eq_zero z ha (c.comp_sub_lie_mem_tangent z δ hb),
      (c.isShort_grading z).neg.lie_eq_zero_of_mem_tangent hb ha]
    simp
end HermitianDatum.Chart
end
end
end

-- Lib.Lie.Padic.Group
section
open Filter Matrix NormedSpace Topology Padic
open scoped Matrix.Norms.Elementwise
noncomputable section
variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] {K : Subgroup Γ} {γ : Γ}
theorem IsCompact.exists_pos_pow_mem (compact : IsCompact (K : Set Γ)) (mem : γ ∈ K) {V : Set Γ}
    (hV : V ∈ 𝓝 1) : ∃ m > 0, γ ^ m ∈ V := by
  have := isCompact_iff_compactSpace.1 compact
  have returns : ∃ᶠ m in atTop, γ ^ m ∈ V :=
    (mapClusterPt_one_atTop_pow (⟨γ, mem⟩ : K)).frequently (continuous_subtype_val.tendsto 1 hV)
  exact ((eventually_gt_atTop 0).and_frequently returns).exists
theorem IsCompact.exists_conj_pow_mem (compact : IsCompact (K : Set Γ)) (mem : γ ∈ K)
    {U : Subgroup Γ} (hU : IsOpen (U : Set Γ)) (δ) : ∃ m > 0, δ⁻¹ * γ ^ m * δ ∈ U :=
  compact.exists_pos_pow_mem mem (V := {x | δ⁻¹ * x * δ ∈ U})
    ((hU.preimage (by fun_prop)).mem_nhds (by simp))
namespace Padic
variable {l : ℕ} [Fact l.Prime] {A : Type*} [NormedRing A] [NormedAlgebra ℚ_[l] A]
  [IsUltrametricDist A] [CompleteSpace A] {G : Submonoid A} (closed : IsClosed (G : Set A))
include closed
theorem exp_smul_mem {x : A} (small : ‖x‖ < 1 / l) (mem : exp x ∈ G) (t : ℤ_[l]) :
    exp ((t : ℚ_[l]) • x) ∈ G := by
  have continuous : Continuous fun c : ℤ_[l] ↦ exp ((c : ℚ_[l]) • x) :=
    continuousOn_exp.comp_continuous (continuous_subtype_val.smul continuous_const) fun c ↦
      mem_eball_expSeries (by grw [norm_smul, PadicInt.norm_coe, c.norm_le_one, one_mul, small])
  refine PadicInt.denseRange_natCast.induction_on t (closed.preimage continuous) fun j ↦ ?_
  rw [PadicInt.coe_natCast, Nat.cast_smul_eq_nsmul, exp_nsmul small]
  exact pow_mem mem j
theorem eventually_exp_mem [FiniteDimensional ℚ_[l] A] :
    ∀ᶠ a in 𝓝[Submodule.span ℚ_[l] {x | ‖x‖ < 1 / l ∧ exp x ∈ G}] 0,
      ‖a‖ < 1 / l ∧ exp a ∈ G := by
  set L := {x : A | ‖x‖ < 1 / l ∧ exp x ∈ G}
  set V := Submodule.span ℚ_[l] L
  obtain ⟨x, hx, spans : _ = V, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ_[l] L
  let f (t : _ → ℚ_[l]) := ((List.finRange _).map fun i ↦ exp (t i • x i)).prod
  let term (i) := (ContinuousLinearMap.proj i : (Fin _ → ℚ_[l]) →L[ℚ_[l]] ℚ_[l]).smulRight (x i)
  have factor (i) : HasStrictFDerivAt (fun t ↦ exp (t i • x i)) (term i) 0 :=
    HasStrictFDerivAt.comp (g' := .id ℚ_[l] A) 0 (by simpa using! hasStrictFDerivAt_exp_zero l A)
      (term i).hasStrictFDerivAt
  have derivative : HasStrictFDerivAt f (∑ i, term i) 0 :=
    (HasStrictFDerivAt.list_prod' fun i _ ↦ factor i).congr_fderiv <| by
      simpa using Fin.sum_congr' term List.length_finRange
  obtain ⟨y, y_zero, y_deriv, exp_y⟩ := exists_hasStrictFDerivAt_exp_eq derivative (by simp [f])
  have close : ∀ᶠ t in 𝓝 0, ‖y t‖ < 1 / l :=
    y_deriv.continuousAt.norm.eventually_lt_const (by simpa [y_zero] using NeZero.pos l)
  obtain ⟨P, project⟩ : V.ClosedComplemented :=
    .of_finiteDimensional_quotient V.isClosed_of_finiteDimensional
  have y_mem : ∀ᶠ t in 𝓝 0, (P (y t)).1 ∈ L := by
    filter_upwards [close, exp_y, Metric.closedBall_mem_nhds 0 one_pos] with t near exp_eq small
    have mem : f t ∈ G := G.list_prod_mem <| List.forall_mem_map.2 fun i _ ↦ exp_smul_mem closed
      (hx i).1 (hx i).2 ⟨t i, (norm_le_pi_norm t i).trans (mem_closedBall_zero_iff.1 small)⟩
    have log_mem : y t ∈ L := ⟨near, by rwa [exp_eq]⟩
    rwa [project ⟨_, Submodule.subset_span log_mem⟩]
  have covers : map (fun t ↦ P (y t)) (𝓝 0) = 𝓝 (P (y 0)) := by
    have := FiniteDimensional.completeSpace ℚ_[l] V
    refine (P.hasStrictFDerivAt.comp 0 y_deriv).map_nhds_eq_of_surj ?_
    refine LinearMap.range_eq_top.2 fun v ↦ ?_
    obtain ⟨t, eq : ∑ i, t i • x i = v⟩ :=
      (Submodule.mem_span_range_iff_exists_fun _).1 (spans.ge v.2)
    exact ⟨t, by simp [term, eq, project]⟩
  rw [y_zero, map_zero] at covers
  rw [nhdsWithin_eq_map_subtype_coe V.zero_mem]
  exact covers.ge y_mem
end Padic
section LieAlgebra
variable {l : ℕ} [Fact l.Prime] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℚ_[l] 𝔸]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℚ_[l] V] (G : Subgroup 𝔸ˣ)
  (f : V →ₗ[ℚ_[l]] 𝔸) {g : 𝔸ˣ} {a : V}
def Subgroup.padicLie : Submodule ℚ_[l] V :=
  .span ℚ_[l] {a | ∃ g ∈ G, HasPadicLog l g.1 (f a)}
variable {G f}
theorem Subgroup.mem_padicLie (hg : g ∈ G) (ha : HasPadicLog l g.1 (f a)) : a ∈ G.padicLie f :=
  Submodule.subset_span ⟨g, hg, ha⟩
theorem Subgroup.padicLie_mono {G' : Subgroup 𝔸ˣ} (le : G ≤ G') : G.padicLie f ≤ G'.padicLie f :=
  Submodule.span_mono fun _ ⟨g, hg, ha⟩ ↦ ⟨g, le hg, ha⟩
theorem Subgroup.map_mem_padicLie {P : 𝔸ˣ} (T : V →ₗ[ℚ_[l]] V)
    (conj : ∀ a, f (T a) = P * f a * P⁻¹.1) (hP : ∀ g ∈ G, ∃ m > 0, P * g ^ m * P⁻¹ ∈ G)
    (ha : a ∈ G.padicLie f) : T a ∈ G.padicLie f := by
  refine Submodule.span_le (p := (G.padicLie f).comap T).2 ?_ ha
  rintro b ⟨g, hg, hb⟩
  obtain ⟨m, pos, mem⟩ := hP g hg
  have log : HasPadicLog l (P * g ^ m * P⁻¹).1 (f ((m : ℚ_[l]) • T b)) := by
    simpa [conj, Nat.cast_smul_eq_nsmul, -nsmul_eq_mul] using (hb.pow m).conj P
  exact ((G.padicLie f).smul_mem_iff (mod_cast pos.ne')).1 (mem_padicLie mem log)
variable [IsUltrametricDist 𝔸] [CompleteSpace 𝔸]
theorem IsCompact.exists_hasPadicLog (compact : IsCompact (K : Set Γ)) (mem : γ ∈ K)
    {ρ : Γ →* 𝔸ˣ} (continuous : Continuous fun γ ↦ (ρ γ).1) : ∃ A, HasPadicLog l (ρ γ).1 A := by
  have near : ∀ᶠ δ in 𝓝 1, ‖(ρ δ).1 - 1‖ < 1 / l :=
    (continuous.tendsto' 1 1 (by simp)).eventually (eventually_norm_sub_lt 1 one_div_prime_pos)
  obtain ⟨m, pos, small : ‖(ρ (γ ^ m)).1 - 1‖ < 1 / l⟩ := compact.exists_pos_pow_mem mem near
  exact exists_hasPadicLog_of_pow pos (by simpa using small)
variable [FiniteDimensional ℚ_[l] 𝔸] [FiniteDimensional ℚ_[l] V]
variable (G f) in
theorem Padic.eventually_exp_mem_closure :
    ∀ᶠ a in 𝓝 0, a ∈ G.padicLie f → ‖f a‖ < 1 / l ∧ exp (f a) ∈ closure (Units.val '' G) := by
  let S := {X : 𝔸 | ‖X‖ < 1 / l ∧ exp X ∈ closure (Units.val '' G)}
  have near : ∀ᶠ X in 𝓝 0, X ∈ Submodule.span ℚ_[l] S → X ∈ S :=
    eventually_nhdsWithin_iff.1 <| eventually_exp_mem
      (G := (G.toSubmonoid.map (Units.coeHom 𝔸)).topologicalClosure) isClosed_closure
  have le : G.padicLie f ≤ (Submodule.span ℚ_[l] S).comap f := by
    refine Submodule.span_le.2 fun a ⟨g, hg, (ha : HasPadicLog l g.1 (f a))⟩ ↦ ?_
    obtain ⟨m, pos, small, exp_eq : exp (m • f a) = g.1 ^ m⟩ := ha.exists_exp_nsmul_eq
    have mem : m • f a ∈ S := ⟨small, subset_closure ⟨g ^ m, pow_mem hg m, exp_eq.symm⟩⟩
    rw [← Nat.cast_smul_eq_nsmul ℚ_[l]] at mem
    simpa [Submodule.smul_mem_iff, pos.ne'] using Submodule.mem_span_of_mem (R := ℚ_[l]) mem
  filter_upwards [(f.continuous_of_finiteDimensional.tendsto' 0 0 f.map_zero).eventually near]
    with a mem ha using mem (le ha)
theorem Padic.exists_exp_smul_mem_closure (ha : a ∈ G.padicLie f) :
    ∃ t : ℚ_[l], t ≠ 0 ∧ ‖t • f a‖ < 1 / l ∧ exp (t • f a) ∈ closure (Units.val '' G) := by
  have absorbent := absorbent_nhds_zero (𝕜 := ℚ_[l]) (eventually_exp_mem_closure G f)
  obtain ⟨t, ne, near : t • a ∈ G.padicLie f → _⟩ :=
    (eventually_mem_nhdsWithin.and (absorbent.eventually_nhdsNE_zero a)).exists
  exact ⟨t, ne, by simpa using near (Submodule.smul_mem _ t ha)⟩
end LieAlgebra
namespace LieLattice
variable {n : ℕ} {L : LieLattice n} {l : ℕ} [Fact l.Prime]
theorem IsKilling.exists_hasPadicLog_ad (hL : L.IsKilling) {g} (hg : g ∈ L.autGroup ℚ_[l])
    (log : ∃ A, HasPadicLog l g.1 A) : ∃ a, HasPadicLog l g.1 (L.ad ℚ_[l] a) := by
  obtain ⟨A, hA⟩ := log
  refine (exists_ad_eq (δ := A) (hL.isUnit_killing _) Submodule.span_univ fun x _ y _ ↦ ?_).imp
    fun a eq ↦ by rwa [eq]
  have quotients (c : ℚ_[l]) {u} (hu : L.IsEndomorphism u) : (c • (u - 1)) *ᵥ ⁅x, y⁆ =
      ⁅(c • (u - 1)) *ᵥ x, u *ᵥ y⁆ + ⁅x, (c • (u - 1)) *ᵥ y⁆ := by
    simp [smul_mulVec, sub_mulVec, hu.mulVec_lie, ← smul_add]
  have closed : IsClosed {p : Matrix (Fin n) (Fin n) ℚ_[l] × Matrix (Fin n) (Fin n) ℚ_[l] |
      p.1 *ᵥ ⁅x, y⁆ = ⁅p.1 *ᵥ x, p.2 *ᵥ y⁆ + ⁅x, p.1 *ᵥ y⁆} := by
    simp only [← ad_mulVec]
    exact isClosed_eq (by fun_prop) (by fun_prop)
  simpa using! closed.mem_of_tendsto (hA.prodMk_nhds hA.tendsto_pow_factorial_nhds_one)
    (.of_forall fun k ↦ quotients _ (pow_mem hg _))
variable {G : Subgroup (GL (Fin n) ℚ_[l])}
theorem padicLie_le_normalizer {W : Submodule ℚ_[l] (Fin n → ℚ_[l])}
    (stable : ∀ g ∈ G, ∀ b ∈ W, g.1 *ᵥ b ∈ W) : G.padicLie (L.ad _) ≤ W.normalizer :=
  Submodule.span_le.2 fun _ ⟨g, hg, log⟩ ↦
    mulVec_mem_of_mem_adjoin_singleton log.mem_adjoin (stable g hg)
variable (aut : G ≤ L.autGroup ℚ_[l])
include aut
theorem mulVec_mem_padicLie :
    ∀ g ∈ G, ∀ a ∈ G.padicLie (L.ad _), g.1 *ᵥ a ∈ G.padicLie (L.ad _) :=
  fun g hg _ ↦ G.map_mem_padicLie g.1.mulVecLin
    (fun b ↦ (aut hg).ad_mulVec_eq_conj b g.mul_inv)
    fun δ hδ ↦ ⟨1, one_pos, by simpa using mul_mem (mul_mem hg hδ) (inv_mem hg)⟩
theorem isSubalgebra_padicLie : (G.padicLie (L.ad _)).IsSubalgebra :=
  padicLie_le_normalizer (mulVec_mem_padicLie aut)
end LieLattice
end
end
