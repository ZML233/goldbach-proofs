import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M032
import Conjectures.Erdos.MerelAllDimensions.M075

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- Lib.Hermitian.BoundedDomain.CompactForm
section
open Matrix Complex Submodule
open scoped ComplexOrder
noncomputable section
namespace LieLattice
variable {n : ℕ} {L : LieLattice n} {y : Fin n → ℝ} {a : Fin n → ℂ}
variable (L y) in
def compactConj : (Fin n → ℂ) →ₗ⋆[ℂ] (Fin n → ℂ) :=
  ((L.cartanInvolution y).map ofReal).mulVecLin ∘ₛₗ (starLinearEquiv ℂ).toLinearMap
theorem killing_compactConj (x z : Fin n → ℂ) :
    (compactConj L y) x ⬝ᵥ L.killing ℂ *ᵥ z = -(star x ⬝ᵥ (L.hodgeForm y).map ofReal *ᵥ z) := by
  rw [killing_comm, ((L.isSymm_hodgeForm y).map _).dotProduct_mulVec_comm]
  simp [compactConj, map_ofReal_hodgeForm, neg_mulVec]
variable (hy : y ∈ L.periodPoints)
include hy
theorem compactConj_lie (a b : Fin n → ℂ) : (compactConj L y) ⁅a, b⁆ = ⁅(compactConj L y) a, (compactConj L y) b⁆ :=
  (congrArg _ (L.comp_lie a b (starRingEnd ℂ))).trans
    (((isAutomorphism_cartanInvolution hy.1).isHom.map ofRealHom).mulVec_lie ..)
theorem compactConj_compactConj (a : Fin n → ℂ) : (compactConj L y) ((compactConj L y) a) = a := by
  let θ := (L.cartanInvolution y).map ofRealHom
  have real : star ((compactConj L y) a) = θ *ᵥ a := funext (by simp [θ, compactConj, mulVec, dotProduct])
  calc θ *ᵥ star ((compactConj L y) a) = (θ * θ) *ᵥ a := by rw [real, mulVec_mulVec]
    _ = a := by simp [θ, ← Matrix.map_mul, cartanInvolution_mul_self hy]
theorem eq_zero_of_killing_compactConj {x} (zero : (compactConj L y) x ⬝ᵥ L.killing ℂ *ᵥ x = 0) : x = 0 := by
  rw [killing_compactConj, neg_eq_zero] at zero
  exact by_contra fun ne ↦ (hy.2.map_ofReal.dotProduct_mulVec_pos ne).ne' zero
theorem exists_isCompl (S : Submodule ℂ (Fin n → ℂ)) :
    ∃ S', IsCompl S S' ∧ ∀ a, (compactConj L y) a ∈ S.normalizer → a ∈ S'.normalizer := by
  let := toNormedAddCommGroup _ hy.2.map_ofReal
  let := toInnerProductSpace _ hy.2.map_ofReal.posSemidef
  have inner_eq (x z : Fin n → ℂ) : inner ℂ x z = -((compactConj L y) x ⬝ᵥ L.killing ℂ *ᵥ z) := by
    rw [killing_compactConj, neg_neg, dotProduct_comm]
    rfl
  have adjoint (a x z : Fin n → ℂ) : inner ℂ x ⁅a, z⁆ = -inner ℂ ⁅(compactConj L y) a, x⁆ z := by
    simp [inner_eq, compactConj_lie hy, compactConj_compactConj hy, lie_dotProduct_killing]
  have isCompl : IsCompl S Sᗮ :=
    (isCompl_iff_disjoint _ _ S.finrank_add_finrank_orthogonal.ge).2 S.orthogonal_disjoint
  exact ⟨Sᗮ, isCompl, fun a keeps z perp x hx ↦ by rw [adjoint, perp _ (keeps x hx), neg_zero]⟩
theorem isSemisimple_ad_of_compactConj_eq (fixed : (compactConj L y) a = a) :
    Module.End.IsSemisimple (L.ad ℂ a).mulVecLin := Module.End.isSemisimple_iff.2 fun S stable ↦
  have ⟨S', isCompl, keeps⟩ := exists_isCompl hy S
  ⟨S', keeps a (by rwa [fixed]), isCompl⟩
end LieLattice
namespace HermitianDatum.IsNormalisedSubalgebra
variable {n : ℕ} {D : HermitianDatum n} {y : Fin n → ℝ} {U : Submodule ℚ (Fin n → ℚ)}
  {N S : Submodule ℂ (Fin n → ℂ)} (hU : D.IsNormalisedSubalgebra U y)
include hU
theorem compactConj_mem {a} (ha : a ∈ U.complexSpan) : D.compactConj y a ∈ U.complexSpan :=
  map_ofReal_mulVec_mem_piBaseChange hU.cartanInvolution_mulVec_mem
    (ringEquiv_comp_mem_complexSpan ha conjAe.toRingEquiv)
theorem exists_isCompl (stable : U.complexSpan ≤ S.normalizer) :
    ∃ S', IsCompl S S' ∧ U.complexSpan ≤ S'.normalizer :=
  have ⟨S', isCompl, keeps⟩ := D.exists_isCompl (mem_periodPoints hU.mem) S
  ⟨S', isCompl, fun a ha ↦ keeps a (stable (hU.compactConj_mem ha))⟩
theorem compactConj_mem_centralizer (ideal : S.IsIdeal U.complexSpan) {z}
    (hz : z ∈ S.centralizer) : D.compactConj y z ∈ S.centralizer := by
  have hy := mem_periodPoints hU.mem
  refine mem_centralizer_iff.2 fun b hb ↦ D.eq_zero_of_killing_compactConj hy ?_
  have central : ⁅D.compactConj y b, z⁆ ∈ S.centralizer :=
    lie_mem_centralizer (ideal.normalizes (hU.compactConj_mem (ideal.le hb))) hz
  rw [D.compactConj_lie hy, D.compactConj_compactConj hy, ← D.killing_assoc,
    mem_centralizer_iff'.1 central b hb, zero_dotProduct]
theorem centralizer_le_of_isSemisimple (ideal : S.IsIdeal U.complexSpan)
    (mem : ∀ z ∈ S.centralizer, Module.End.IsSemisimple (D.ad ℂ z).mulVecLin → z ∈ N) :
    S.centralizer ≤ N := fun z hz ↦ by
  have hy := mem_periodPoints hU.mem
  have compact {z} (hz : z ∈ S.centralizer) : z + D.compactConj y z ∈ N :=
    mem _ (add_mem hz (hU.compactConj_mem_centralizer ideal hz)) <|
      D.isSemisimple_ad_of_compactConj_eq hy (by simp [D.compactConj_compactConj hy, add_comm])
  simpa [smul_smul, ← two_smul ℂ z, smul_mem_iff] using
    sub_mem (compact hz) (smul_mem _ I (compact (smul_mem _ I hz)))
end HermitianDatum.IsNormalisedSubalgebra
end
end

-- Lib.Abelian.Analytic.Uniformization
section
open AlgebraicGeometry Filter FunctionField Topology
noncomputable section
namespace AbelianVariety
variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
variable (A) in
abbrev PeriodIndex : Type := Fin A.dim ⊕ Fin A.dim
protected def exp : (Fin A.dim → ℂ) →+ A.points (algebraMap K ℂ) := A.exists_exp.choose
theorem hasLogDerivAt_exp (z) : A.HasLogDerivAt A.exp z (.id ..) := A.exists_exp.choose_spec z
theorem HasLogDerivAt.nhds_le_map {p z} (moves : A.HasLogDerivAt p z (.id ..)) :
    𝓝 (p z) ≤ map p (𝓝 z) ∧ ∀ᶠ w in 𝓝[≠] z, p w ≠ p z := by
  have continuous : ContinuousAt p z := tendsto_nhds_iff.2 fun _ mem ↦
    ⟨moves.eventually_pointMem mem, fun s ↦ (moves.analyticAt_and_fderiv_eq mem s).1.continuousAt⟩
  obtain ⟨c⟩ := nonempty_etaleChart (p z)
  let x (P : A.points (algebraMap K ℂ)) (j) := pointValue P c.U (c.coord j)
  obtain ⟨T, near, injective : T.InjOn x⟩ := c.exists_injOn_coord
  choose analytic derivative using moves.analyticAt_and_fderiv_eq c.mem
  let D := fderiv ℂ (x <| p ·) z
  have det_eq : D.det =
      valueAlgHom c.mem (jacobian (A.invariantVectorFieldOn c.isAffineOpen) c.coord) :=
    (AnalyticAt.pi fun _ ↦ analytic _).differentiableAt.det_fderiv_eq _
      (by simp [derivative _ c.isAffineOpen, Pi.single_apply])
  have det_ne : D.det ≠ 0 := det_eq.trans_ne ((isUnit_jacobian _ c.etale).map _).ne_zero
  let e := D.toContinuousLinearEquivOfDetNeZero det_ne
  have strict : HasStrictFDerivAt (x <| p ·) e.toContinuousLinearMap z :=
    (AnalyticAt.pi fun _ ↦ analytic _).hasStrictFDerivAt
  have image : map x (𝓝 (p z)) ≤ map x (map p (𝓝 z)) :=
    calc map x (𝓝 (p z)) ≤ 𝓝 (x (p z)) :=
          tendsto_pi_nhds.2 fun j ↦ (tendsto_nhds_iff.1 tendsto_id _ c.mem).2 _
      _ = map x (map p (𝓝 z)) := strict.map_nhds_eq_of_equiv.symm
  refine ⟨(map_le_map_iff_of_injOn near (continuous near) injective).1 image, ?_⟩
  exact (strict.hasFDerivAt.eventually_ne ⟨_, e.antilipschitzWith⟩).mono fun _ ↦ ne_of_apply_ne x
theorem isOpenMap_add_exp (P) : IsOpenMap (P + A.exp ·) :=
  .of_nhds_le fun z ↦ ((A.hasLogDerivAt_exp z).const_add P).nhds_le_map.1
theorem exp_surjective : Function.Surjective A.exp := fun P ↦ by
  let H := A.exp.range
  have cosets : IsLocallyConstant (QuotientAddGroup.mk (s := H)) :=
    (IsLocallyConstant.iff_exists_open _).2 fun Q ↦
      ⟨_, (isOpenMap_add_exp Q).isOpen_range, ⟨0, by simp⟩, by simp [H]⟩
  have : Finite (_ ⧸ H) := by simpa [Set.finite_univ_iff] using cosets.range_finite
  obtain ⟨Q, rfl⟩ := exists_nsmul_eq H.index_ne_zero_of_finite P
  exact H.nsmul_index_mem Q
instance : DiscreteTopology A.exp.ker.toIntSubmodule :=
  discreteTopology_subtype_iff.2 fun z (zero : A.exp z = 0) ↦
    inf_principal_eq_bot.2 (by simpa [zero] using! (A.hasLogDerivAt_exp z).nhds_le_map.2)
instance isZLattice_ker_exp : IsZLattice ℝ A.exp.ker.toIntSubmodule := by
  refine ⟨by_contra fun ne_top ↦ ?_⟩
  obtain ⟨l, ne_zero, le_ker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 ne_top)
  obtain ⟨m, factors⟩ : ∃ m, ⇑l = m ∘ A.exp := (Function.factorsThrough_iff _).1 fun z w eq ↦
    LinearMap.sub_mem_ker_iff.1 (le_ker (Submodule.subset_span (by simp [eq])))
  have preimage (s) : m ⁻¹' s = (0 + A.exp ·) '' (l ⁻¹' s) := by
    simp [factors, Set.preimage_comp, exp_surjective]
  have continuous : Continuous m := ⟨fun s hs ↦
    preimage s ▸ isOpenMap_add_exp 0 _ (hs.preimage l.continuous_of_finiteDimensional)⟩
  have onto : (m ∘ A.exp).Surjective := factors ▸ LinearMap.surjective ne_zero
  exact (isCompact_range continuous).ne_univ onto.of_comp.range_eq
def periodMap : (A.PeriodIndex → ℝ) ≃L[ℝ] (Fin A.dim → ℂ) :=
  (ComplexTorus.exists_apply_mem_iff A.exp.ker.toIntSubmodule).choose
def expRealCoord : (A.PeriodIndex → ℝ) →+ A.points (algebraMap K ℂ) :=
  A.exp.comp A.periodMap.toLinearMap.toAddMonoidHom
theorem ker_expRealCoord : A.expRealCoord.ker = intVectors _ :=
  AddSubgroup.ext (ComplexTorus.exists_apply_mem_iff A.exp.ker.toIntSubmodule).choose_spec
theorem expRealCoord_surjective : Function.Surjective A.expRealCoord :=
  A.exp_surjective.comp A.periodMap.surjective
def covolume : ℝ := |(Complex.imReBasis _).det (A.periodMap <| Pi.single · 1)|
theorem covolume_pos : 0 < A.covolume := by
  simpa [covolume, Module.Basis.coe_ofEquivFun] using
    ((Complex.imReBasis _).isUnit_det (.ofEquivFun A.periodMap.symm.toLinearEquiv)).ne_zero
section Endomorphism
open CategoryTheory Matrix
variable (e : A.toOver ⟶ A.toOver) [IsMonHom e]
theorem exists_linear_lift_of_isMonHom : ∃ D : (Fin A.dim → ℂ) →L[ℂ] Fin A.dim → ℂ,
    ∀ z, A.exp (D z) = .ofMul ((A.exp z).toMul ≫ e) := by
  let g {R} [CommRing R] {i : K →+* R} : A.points i →+ A.points i :=
    open MonObj in (IsMonHom.monoidHom e _).toAdditive
  have natural {R S} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S] (ψ : R →ₐ[K] S) (P) :
      A.mapPoints ψ (g P) = g (A.mapPoints ψ P) := congrArg Additive.ofMul (Category.assoc ..).symm
  obtain ⟨Q, near, -⟩ := A.hasLogDerivAt_exp 0
  obtain ⟨D, moves⟩ : ∃ D, A.HasLogDerivAt (g ∘ A.exp) 0 D :=
    ⟨.pi _, g Q, near.mono fun w eq ↦ (natural ..).trans (congrArg g eq), rfl⟩
  have everywhere (z) : A.HasLogDerivAt (g ∘ A.exp) z D := by
    have shifted : A.HasLogDerivAt ((g ∘ A.exp) ∘ (· - z)) z D :=
      moves.comp (by simp) ((hasFDerivAt_id z).sub_const z)
    simpa using! shifted.const_add (g (A.exp z))
  have composite (z) : A.HasLogDerivAt (A.exp ∘ D) z D :=
    (A.hasLogDerivAt_exp _).comp rfl D.hasFDerivAt (D.analyticAt z)
  exact ⟨D, eq_of_hasLogDerivAt (q := g ∘ A.exp) composite everywhere (by simp)⟩
theorem exists_isComplexTorusHom_of_isMonHom :
    ∃ φ, IsComplexTorusHom A.periodMap.complexStructure A.periodMap.complexStructure φ ∧
      ∀ x, A.expRealCoord (φ.map (↑) *ᵥ x) = .ofMul ((A.expRealCoord x).toMul ≫ e) := by
  obtain ⟨D, lift⟩ := exists_linear_lift_of_isMonHom e
  let p := A.periodMap.toLinearEquiv
  let Φ := LinearMap.toMatrix' (p.symm.conj (D.toLinearMap.restrictScalars ℝ))
  have Φ_eq (y) : p (Φ *ᵥ y) = D (p y) := by simp [Φ]
  have J_eq (y) : p (A.periodMap.complexStructure *ᵥ y) = _ := p.apply_complexStructure_mulVec y
  have image (y) : A.expRealCoord (Φ *ᵥ y) = .ofMul ((A.expRealCoord y).toMul ≫ e) :=
    (congrArg A.exp (Φ_eq y)).trans (lift _)
  have periods (l) (hl : l ∈ intVectors _) : Φ *ᵥ l ∈ intVectors _ := by
    rw [← A.ker_expRealCoord, AddMonoidHom.mem_ker] at hl ⊢
    rw [image, hl]
    exact MonObj.one_comp e
  obtain ⟨φ, φ_eq : φ.map (↑) = Φ⟩ := exists_intCast_eq_of_mulVec_mem_intVectors periods
  refine ⟨φ, ext_iff_mulVec.2 fun y ↦ p.injective ?_, by simpa only [φ_eq] using image⟩
  simp [← mulVec_mulVec, φ_eq, Φ_eq, J_eq]
end Endomorphism
end AbelianVariety
end
end
