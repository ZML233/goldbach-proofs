import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M123

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- New.Shimura.CMTorsion.Main
section
open Matrix Module ProfiniteInt SiegelSpace
namespace AbelianVariety
variable {K : Type} [Field K] {A : AbelianVariety K} [Algebra K ℂ]
variable (A) in
noncomputable def pointsOverCMNumbers : AddSubgroup (A.points (algebraMap K ℂ)) :=
  FixedPoints.addSubgroup (fixingSubgroup Gal(ℂ/K) (Complex.cmNumbers : Set ℂ)) _
theorem smul_eq_smul_of_mem_pointsOverCMNumbers {g g' : Gal(ℂ/K)}
    (agree : ∀ x ∈ Complex.cmNumbers, g' x = g x) {P} (hP : P ∈ A.pointsOverCMNumbers) :
    g' • P = g • P := by
  have fixes : g⁻¹ * g' ∈ fixingSubgroup Gal(ℂ/K) (Complex.cmNumbers : Set ℂ) :=
    fun ⟨x, hx⟩ ↦ g.symm_apply_eq.2 (agree x hx)
  rw [← inv_smul_eq_iff, ← mul_smul]
  exact hP ⟨_, fixes⟩
theorem smul_mem_pointsOverCMNumbers (g : Gal(ℂ/K)) {P} (hP : P ∈ A.pointsOverCMNumbers) :
    g • P ∈ A.pointsOverCMNumbers := by
  rintro ⟨g', fixes⟩
  have conjugate {x} (hx : x ∈ Complex.cmNumbers) : g x ∈ Complex.cmNumbers :=
    fun φ ↦ hx g ▸ hx (φ * g)
  exact (mul_smul g' g P).symm.trans
    (smul_eq_smul_of_mem_pointsOverCMNumbers (fun x hx ↦ fixes ⟨_, conjugate hx⟩) hP)
section Scale
variable [NumberField K] {σ : GrowthScale} {s d : ℕ} (hσ : σ.DimAbsorbs (2 ^ ·))
  (dim_le : 16 * A.dim ≤ d) (ack_le : ack 5 (ack 5 (d + 80)) ≤ σ.dim s)
  (degree_le : finrank ℚ K ≤ σ s)
include hσ dim_le ack_le degree_le
theorem addOrderOf_le_of_mem_pointsOverCMNumbers {P} (hP : P ∈ A.pointsOverCMNumbers)
    (torsion : IsOfFinAddOrder P) :
    addOrderOf P ≤ σ (s + 140 * d + 1) := by
  obtain ⟨n, hn, killed⟩ := torsion.exists_nsmul_eq_zero
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨f⟩ := A.exists_finiteMorphismToProj
  let point := A.torsionPoint n
  have period (a) : point (n • a) = 0 :=
    (map_nsmul ..).trans (nsmul_eq_zero_iff_exists_eq_torsionPoint.2 ⟨a, rfl⟩)
  let D := A.pointsOverCMNumbers.comap point
  have multiple (a) : n • a ∈ D := by simp only [D, AddSubgroup.mem_comap, period, zero_mem]
  let U := A.tateRepresentation
  let H := (MulSemiringAction.toRingAut Gal(ℂ/K) ℂ).range
  let c := (MulAut.conj (starRingAut : ℂ ≃+* ℂ)).toMonoidHom
  have index_H : H.index ∈ Set.Icc 1 (σ s) :=
    Complex.index_range_toRingAut K ▸ ⟨finrank_pos, degree_le⟩
  have index_inf : (H ⊓ H.comap c).index ∈ Set.Icc 1 (σ s * σ s) :=
    Subgroup.index_inf_mem_Icc index_H (Subgroup.index_comap_mem_Icc c index_H)
  replace index_inf : (H ⊓ H.comap c).index ∈ Set.Icc 1 (σ (s + 1)) :=
    Set.Icc_subset_Icc_right (by (focus (with_reducible apply GrowthScale.mul_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)))) index_inf
  have rank_le : 8 * Fintype.card A.PeriodIndex ≤ d := by
    simpa [← two_mul, ← mul_assoc] using dim_le
  obtain ⟨N, ⟨pos, N_le⟩, kills⟩ : ∃ N ∈ Set.Icc 1 (σ _), ∀ a ∈ D, ∃ b, N • a = n • b := by
    refine f.ample.isRiemannForm.exists_exponent_le_of_conj_eq hσ index_inf
      (σ.le_dim_of_level_le ack_le le_self_add) rank_le multiple ?_
    rintro _ ⟨⟨g, rfl⟩, g', eq : g'.toRingEquiv = c g⟩
    have conjugate : IsTorusMarking (c g) _ f.riemannForm _ f.riemannForm (U g') :=
      eq ▸ f.isTorusMarking g'
    refine ⟨U g, U g', f.isTorusMarking g, conjugate, fun a mem ↦ ?_⟩
    have agree (x) (hx : x ∈ Complex.cmNumbers) : g' x = g x :=
      calc g' x = star (g (star x)) := congr($eq x)
        _ = star (star (g x)) := congrArg star (hx g)
        _ = g x := star_star _
    obtain ⟨a', image⟩ := exists_mulVecModEq n (U g) a
    have moved : g • point a = point a' := A.smul_torsionPoint_eq_iff.2 image
    have moved' : g' • point a = point a' :=
      (smul_eq_smul_of_mem_pointsOverCMNumbers agree mem).trans moved
    have stable : point a' ∈ A.pointsOverCMNumbers := moved ▸ smul_mem_pointsOverCMNumbers g mem
    exact ⟨a', stable, image, A.smul_torsionPoint_eq_iff.1 moved'⟩
  obtain ⟨a, rfl : P = point a⟩ := nsmul_eq_zero_iff_exists_eq_torsionPoint.1 killed
  obtain ⟨b, eq⟩ := kills a hP
  calc addOrderOf (point a) ≤ N :=
        addOrderOf_le_of_nsmul_eq_zero pos (by rw [← map_nsmul, eq, period])
    _ ≤ _ := N_le.trans (σ.mono (by omega))
theorem encard_torsion_pointsOverCMNumbers_le :
    {P ∈ A.pointsOverCMNumbers | IsOfFinAddOrder P}.encard ≤ σ (s + 140 * d + 3) := by
  let r := s + 140 * d + 1
  have rank_le : 2 * A.dim ≤ σ.dim s := le_of_ack_ack_le (by omega) ack_le
  have kernel_le (N) (hN : N ∈ Set.Icc 1 (σ r)) :
      {P : A.points (algebraMap K ℂ) | N • P = 0}.encard ≤ σ (r + 1) :=
    have : NeZero N := .of_pos hN.1
    calc _ ≤ (N ^ (2 * A.dim) : ℕ∞) := A.encard_setOf_nsmul_eq_zero_le N
      _ ≤ σ (r + 1) :=
        mod_cast σ.pow_le_size_succ_of_le_dim hN.2 (σ.le_dim_of_level_le rank_le (by omega))
  have subset :
      {P ∈ A.pointsOverCMNumbers | IsOfFinAddOrder P} ⊆ ⋃ N ∈ Set.Icc 1 (σ r), {P | N • P = 0} := by
    intro P ⟨hP, torsion⟩
    have order : addOrderOf P ∈ Set.Icc 1 (σ r) :=
      ⟨torsion.addOrderOf_pos,
        addOrderOf_le_of_mem_pointsOverCMNumbers hσ dim_le ack_le degree_le hP torsion⟩
    exact Set.mem_biUnion order (addOrderOf_nsmul_eq_zero P)
  have card_le : (Set.Icc 1 (σ r)).encard ≤ σ r := by simp [Set.encard_Icc]
  exact (Set.encard_le_encard subset).trans (σ.encard_biUnion_le card_le kernel_le r.le_succ)
end Scale
open IntermediateField in
theorem mem_pointsOverCMNumbers_iff {P} : P ∈ A.pointsOverCMNumbers ↔
    P ∈ (A.mapPoints (adjoin K (Complex.cmNumbers : Set ℂ)).val).range := by
  refine .trans ⟨fun fixed σ ↦ ?_, fun fixed ⟨σ, hσ⟩ ↦ ?_⟩
    (A.mem_range_mapPoints_iff (k := adjoin K (Complex.cmNumbers : Set ℂ))).symm
  · exact fixed ⟨σ.restrictScalars K, fun x ↦ σ.commutes ⟨x, subset_adjoin K _ x.2⟩⟩
  · have le : adjoin K (Complex.cmNumbers : Set ℂ) ≤ fixedField (.zpowers σ) :=
      adjoin_le_iff.2 fun x hx ⟨_, n, rfl⟩ ↦
        MulAction.mem_fixedBy_zpowers_iff_mem_fixedBy.2 (hσ ⟨x, hx⟩) n
    exact fixed (.ofRingEquiv (f := σ) fun x ↦ le x.2 ⟨σ, Subgroup.mem_zpowers σ⟩)
variable (A) [NumberField K] {g d : ℕ} (degree_le : finrank ℚ K ≤ d) (dim_le : A.dim ≤ g)
include degree_le dim_le
open IntermediateField in
theorem encard_torsion_adjoin_cmNumbers_le_pow :
    {P : A.points (algebraMap K (adjoin K (Complex.cmNumbers : Set ℂ))) |
      IsOfFinAddOrder P}.encard ≤ ((d + 1) ^ ack 6 (g + 9) : ℕ) := by
  set a := ack 6 (g + 9)
  have hd : 0 < d := finrank_pos.trans_le degree_le
  let σ := (GrowthScale.ackermann 4 le_rfl).polySameDim (d + 1)
  have hσ : σ.DimAbsorbs (ack 4) := (GrowthScale.absorbs_ackermann le_rfl).dimAbsorbs.polySameDim _
  let s := ack 5 (16 * g + 80)
  have degree_le' : finrank ℚ K ≤ σ s :=
    calc finrank ℚ K ≤ d + 1 := by omega
      _ ≤ σ s := GrowthScale.le_polySameDim ..
  let l := s + 140 * (16 * g) + 3
  have exponent_le : ack 5 (l + 2) ≤ a :=
    calc ack 5 (l + 2) = ack 5 (s + (140 * (16 * g) + 5)) := congrArg _ (by omega)
      _ ≤ ack 6 (g + 7 + 2) := Growth.ack_ack_add_le_ack_succ (by omega)
  have size_le : σ l ≤ (d + 1) ^ a :=
    calc σ l ≤ (d + 1) ^ ack 5 (l + 2) := GrowthScale.polySameDim_le_pow_size _ (by omega) l
      _ ≤ (d + 1) ^ a := Nat.pow_le_pow_right (by omega) exponent_le
  let f := A.mapPoints (adjoin K (Complex.cmNumbers : Set ℂ)).val
  calc _ ≤ {P ∈ A.pointsOverCMNumbers | IsOfFinAddOrder P}.encard :=
        Set.encard_le_encard_of_injOn (f := f)
          (fun P torsion ↦ ⟨mem_pointsOverCMNumbers_iff.2 ⟨P, rfl⟩, f.isOfFinAddOrder torsion⟩)
          (mapPoints_injective _).injOn
    _ ≤ σ l := encard_torsion_pointsOverCMNumbers_le hσ.two_pow_of_ack (by omega) le_rfl degree_le'
    _ ≤ _ := mod_cast size_le
omit [Algebra K ℂ] in
theorem encard_torsion_le_pow : {P : A.points (RingHom.id K) | IsOfFinAddOrder P}.encard ≤
    ((d + 1) ^ ack 6 (g + 9) : ℕ) := by
  have : Algebra K ℂ := (IsAlgClosed.lift : K →ₐ[ℚ] ℂ).toAlgebra
  let j := algebraMap K (IntermediateField.adjoin K (Complex.cmNumbers : Set ℂ))
  let f := A.pointsMap j j.comp_id
  refine le_trans ?_ (encard_torsion_adjoin_cmNumbers_le_pow A degree_le dim_le)
  have torsion ⦃P⦄ (hP : IsOfFinAddOrder P) : IsOfFinAddOrder (f P) := f.isOfFinAddOrder hP
  exact Set.encard_le_encard_of_injOn (f := f) torsion (pointsMap_injective j.injective _).injOn
end AbelianVariety
end

-- Theorems.Torsion
section
open CategoryTheory AlgebraicGeometry MonObj NumberField Module IntermediateField
namespace Theorems
theorem torsion_conjecture (g d : ℕ) :
    ∃ B : ℕ, ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ d →
      ∀ (A : Over (Spec (.of K))) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom],
        topologicalKrullDim A.left ≤ g →
        {P : Over.mk (𝟙 (Spec (.of K))) ⟶ A | IsOfFinOrder P}.encard ≤ B := by
  refine ⟨(d + 1) ^ ack 6 (g + 9), fun K _ _ degree_le A _ _ _ dim_le ↦ ?_⟩
  let A' : AbelianVariety K := ⟨A, ‹_›, ‹_›, ‹_›⟩
  have dim_le' : A'.dim ≤ g :=
    ENat.toNat_le_of_le_natCast ((WithBot.unbotD_le_iff fun _ ↦ zero_le).2 dim_le)
  refine le_trans ?_ (A'.encard_torsion_le_pow degree_le dim_le')
  rw [← Spec.map_id]
  have torsion ⦃P : Over.mk (Spec.map (𝟙 (.of K))) ⟶ A⦄ (hP : IsOfFinOrder P) :
      IsOfFinAddOrder (G := A'.points (.id K)) (.ofMul P) := isOfFinAddOrder_ofMul_iff.2 hP
  exact Set.encard_le_encard_of_injOn torsion Additive.ofMul.injective.injOn
theorem torsion_conjecture_explicit {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)
    {g d : ℕ} (degree_le : finrank ℚ K ≤ d) (dim_le : A.dim ≤ g) :
    {P : A.points (RingHom.id K) | IsOfFinAddOrder P}.encard ≤ ((d + 1) ^ ack 6 (g + 9) : ℕ) :=
  A.encard_torsion_le_pow degree_le dim_le
theorem torsion_conjecture_cm {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    (A : AbelianVariety K) {g d : ℕ} (degree_le : finrank ℚ K ≤ d) (dim_le : A.dim ≤ g) :
    {P : A.points (algebraMap K (adjoin K (Complex.cmNumbers : Set ℂ))) |
      IsOfFinAddOrder P}.encard ≤ ((d + 1) ^ ack 6 (g + 9) : ℕ) :=
  A.encard_torsion_adjoin_cmNumbers_le_pow degree_le dim_le
theorem mem_cmNumbers_of_isOfFinOrder {ζ : ℂ} (hζ : IsOfFinOrder ζ) : ζ ∈ Complex.cmNumbers := by
  intro σ
  have image : ‖σ ζ‖ = 1 := (σ.toMonoidHom.isOfFinOrder hζ).norm_eq_one
  rw [Complex.star_def, ← Complex.inv_eq_conj image, ← Complex.inv_eq_conj hζ.norm_eq_one, map_inv₀]
theorem mem_cmNumbers_of_isTotallyReal_or_isCMField {F : Type*} [Field F] [NumberField F]
    (hF : IsTotallyReal F ∨ IsCMField F) (e : F →+* ℂ) (x : F) : e x ∈ Complex.cmNumbers := by
  obtain ⟨y, conj⟩ : ∃ y, ∀ φ : F →+* ℂ, φ y = star (φ x) := by
    obtain real | cm := hF
    · exact ⟨x, fun φ ↦ (RingHom.congr_fun (IsTotallyReal.complexEmbedding_isReal φ) x).symm⟩
    · exact ⟨IsCMField.complexConj F x, fun φ ↦ IsCMField.complexEmbedding_complexConj F φ x⟩
  intro σ
  rw [← conj e]
  exact conj (σ.toRingHom.comp e)
end Theorems
end
