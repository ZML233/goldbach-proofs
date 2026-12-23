import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Quotient.Pi
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.FinitePresentation
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import Mathlib.RingTheory.Spectrum.Prime.RingHom
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.Tactic.Choose
import Conjectures.Erdos.MerelMaximalWeil.M012
import Conjectures.Erdos.MerelMaximalWeil.M020
import Conjectures.Erdos.MerelMaximalWeil.M021
import Conjectures.Erdos.MerelMaximalWeil.M030
import Conjectures.Erdos.MerelMaximalWeil.M031
import Conjectures.Erdos.MerelMaximalWeil.M033
import Conjectures.Erdos.MerelMaximalWeil.M034

section Src_DotTwoIdentityNYLL04

section ProofImplementation

namespace AlgebraicCurves.Geometry.AbelianSchemes.Theorems.Proofs
namespace RelativeGroupLaw_eq_of_mem_irreducibleComponents_of_apply_closedPoint_mem

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  TopologicalSpace

noncomputable section

universe u

namespace P2mGroupSchemeComponents

section Maps

variable {k : Type u} [Field k] {N : Scheme.{u}} {gN : N ⟶ Spec (CommRingCat.of k)}
  (LN : RelativeGroupLaw k gN)


def const {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (s : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) gN) :
    SchemeHomOver t gN :=
  GoodReductionJacobian.schemeHomOverComp t (Category.comp_id t) s
@[local simp]
theorem const_coe {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (s : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) gN) :
    (const t s).1 = t ≫ s.1 := rfl

theorem const_pt (s : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) gN) : const (𝟙 (Spec (CommRingCat.of k))) s = s :=
  Subtype.ext (Category.id_comp _)

theorem const_transition {T T' : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))
    (t' : T' ⟶ Spec (CommRingCat.of k)) (ψ : T' ⟶ T) (hψ : ψ ≫ t = t')
    (s : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) gN) :
    GoodReductionJacobian.schemeHomOverComp ψ hψ (const t s) = const t' s :=
  Subtype.ext (by
    change ψ ≫ (t ≫ s.1) = t' ≫ s.1
    rw [← Category.assoc, hψ])

theorem const_mul {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (s s' : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) gN) :
    const t (LN.mul (𝟙 (Spec (CommRingCat.of k))) s s') = LN.mul t (const t s) (const t s') :=
  LN.mul_natural (𝟙 (Spec (CommRingCat.of k))) t t (Category.comp_id t) s s'

theorem const_one {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) :
    const t (LN.one (𝟙 (Spec (CommRingCat.of k)))) = LN.one t :=
  LN.one_natural (𝟙 (Spec (CommRingCat.of k))) t t (Category.comp_id t)

theorem inv_natural {T T' : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))
    (t' : T' ⟶ Spec (CommRingCat.of k)) (ψ : T' ⟶ T) (hψ : ψ ≫ t = t')
    (x : SchemeHomOver t gN) :
    GoodReductionJacobian.schemeHomOverComp ψ hψ (LN.inv t x) =
      LN.inv t' (GoodReductionJacobian.schemeHomOverComp ψ hψ x) := by
  let := LN.pointGroup t'
  have h : GoodReductionJacobian.schemeHomOverComp ψ hψ (LN.inv t x) *
      GoodReductionJacobian.schemeHomOverComp ψ hψ x = 1 := by
    change LN.mul t' _ _ = LN.one t'
    rw [← LN.mul_natural t t' ψ hψ, LN.inv_mul_cancel, LN.one_natural]
  exact eq_inv_of_mul_eq_one_left h

theorem const_inv {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (s : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) gN) :
    const t (LN.inv (𝟙 (Spec (CommRingCat.of k))) s) = LN.inv t (const t s) :=
  inv_natural LN (𝟙 (Spec (CommRingCat.of k))) t t (Category.comp_id t) s

def transl (s : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) gN) : N ⟶ N :=
  (LN.mul gN (const gN s) RelativeGroupLaw.idPoint).1

theorem transl_over (s : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) gN) : transl LN s ≫ gN = gN :=
  (LN.mul gN (const gN s) RelativeGroupLaw.idPoint).2

theorem comp_transl {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)} (x : SchemeHomOver t gN)
    (s : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) gN) : x.1 ≫ transl LN s = (LN.mul t (const t s) x).1 := by
  have h := LN.mul_natural gN t x.1 x.2 (const gN s) RelativeGroupLaw.idPoint
  have h1 : GoodReductionJacobian.schemeHomOverComp x.1 x.2 (const gN s) = const t s :=
    const_transition gN t x.1 x.2 s
  have h2 : GoodReductionJacobian.schemeHomOverComp x.1 x.2
      (RelativeGroupLaw.idPoint : SchemeHomOver gN gN) = x :=
    Subtype.ext (Category.comp_id _)
  rw [h1, h2] at h
  exact congrArg Subtype.val h

theorem transl_point {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)} (x : SchemeHomOver t gN)
    (s : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) gN) :
    (⟨x.1 ≫ transl LN s, by rw [Category.assoc, transl_over, x.2]⟩ : SchemeHomOver t gN) =
      LN.mul t (const t s) x :=
  Subtype.ext (comp_transl LN x s)

theorem transl_one : transl LN (LN.one (𝟙 (Spec (CommRingCat.of k)))) = 𝟙 N := by
  have h := comp_transl LN (RelativeGroupLaw.idPoint : SchemeHomOver gN gN) (LN.one (𝟙 (Spec (CommRingCat.of k))))
  rw [const_one, LN.one_mul] at h
  simpa only [RelativeGroupLaw.idPoint, Category.id_comp] using h

theorem transl_comp (s s' : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) gN) :
    transl LN s ≫ transl LN s' = transl LN (LN.mul (𝟙 (Spec (CommRingCat.of k))) s' s) := by
  have h := comp_transl LN (LN.mul gN (const gN s) RelativeGroupLaw.idPoint) s'
  rw [← LN.mul_assoc, ← const_mul] at h
  exact h

scoped instance isIso_transl (s : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) gN) : IsIso (transl LN s) := by
  let := LN.pointGroup (𝟙 (Spec (CommRingCat.of k)))
  refine ⟨⟨transl LN (LN.inv (𝟙 (Spec (CommRingCat.of k))) s), ?_, ?_⟩⟩
  · rw [transl_comp, show LN.mul (𝟙 (Spec (CommRingCat.of k))) (LN.inv (𝟙 (Spec (CommRingCat.of k))) s) s = LN.one (𝟙 (Spec (CommRingCat.of k))) from LN.inv_mul_cancel (𝟙 (Spec (CommRingCat.of k))) s,
      transl_one]
  · rw [transl_comp, show LN.mul (𝟙 (Spec (CommRingCat.of k))) s (LN.inv (𝟙 (Spec (CommRingCat.of k))) s) = LN.one (𝟙 (Spec (CommRingCat.of k))) from LN.mul_inv_cancel (𝟙 (Spec (CommRingCat.of k))) s,
      transl_one]

abbrev clpt (x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) gN) : N := x.1 (IsLocalRing.closedPoint k)

theorem transl_clpt (x s : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) gN) :
    transl LN s (clpt x) = clpt (LN.mul (𝟙 (Spec (CommRingCat.of k))) s x) := by
  have h := comp_transl LN x s
  rw [const_pt] at h
  change (x.1 ≫ transl LN s) (IsLocalRing.closedPoint k) = _
  rw [h]

theorem transl_clpt_one (s : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) gN) :
    transl LN s (clpt (LN.one (𝟙 (Spec (CommRingCat.of k))))) = clpt s := by
  rw [transl_clpt, LN.mul_one]

end Maps

section Topology

variable {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]

theorem image_mem_irreducibleComponents (h : α ≃ₜ β) {Z : Set α}
    (hZ : Z ∈ irreducibleComponents α) : h '' Z ∈ irreducibleComponents β := by
  refine ⟨hZ.1.image h h.continuous.continuousOn, fun W hW hZW => ?_⟩
  have h1 : IsIrreducible (h.symm '' W) := hW.image h.symm h.symm.continuous.continuousOn
  have h2 : Z ⊆ h.symm '' W := by
    intro z hz
    exact ⟨h z, hZW ⟨z, hz, rfl⟩, h.symm_apply_apply z⟩
  have h3 : h.symm '' W ⊆ Z := hZ.2 h1 h2
  intro w hw
  refine ⟨h.symm w, h3 ⟨w, hw, rfl⟩, h.apply_symm_apply w⟩

theorem eq_of_mem_irreducibleComponents_of_subset {Z W : Set α} (hZ : Z ∈ irreducibleComponents α)
    (hW : IsIrreducible W) (hZW : Z ⊆ W) : W = Z :=
  Set.Subset.antisymm (hZ.2 hW hZW) hZW

end Topology

section Component

variable {k : Type u} [Field k] {N : Scheme.{u}} {gN : N ⟶ Spec (CommRingCat.of k)}

open AlgebraicGeometry.Scheme.IdealSheafData

abbrev redSub (Z : Closeds N) : Scheme.{u} := (vanishingIdeal Z).subscheme

abbrev redι (Z : Closeds N) : redSub Z ⟶ N := (vanishingIdeal Z).subschemeι

scoped instance isReduced_redSub (Z : Closeds N) : IsReduced (redSub Z) :=
  (AlgebraicGeometry.Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal_and_le_ker Z).1

theorem range_redι (Z : Closeds N) : Set.range (redι Z) = (Z : Set N) := by
  rw [range_subschemeι]
  rfl

theorem redι_apply_mem (Z : Closeds N) (a : redSub Z) : redι Z a ∈ (Z : Set N) := by
  rw [← range_redι Z]
  exact ⟨a, rfl⟩

def redLift (Z : Closeds N) {T : Scheme.{u}} [IsReduced T] (f : T ⟶ N)
    (hf : Set.range f ⊆ Z) : T ⟶ redSub Z :=
  IsClosedImmersion.lift (redι Z) f (by
    rw [ker_subschemeι]
    exact (AlgebraicGeometry.Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal_and_le_ker
      Z).2 f hf)
@[simp]
theorem redLift_ι (Z : Closeds N) {T : Scheme.{u}} [IsReduced T] (f : T ⟶ N)
    (hf : Set.range f ⊆ Z) : redLift Z f hf ≫ redι Z = f :=
  IsClosedImmersion.lift_fac _ _ _

@[simp]
theorem redLift_ι_assoc (Z : Closeds N) {T : Scheme.{u}} [IsReduced T] (f : T ⟶ N)
    (hf : Set.range f ⊆ Z) {Zᵣ : Scheme.{u}} (hᵣ : _ ⟶ Zᵣ) :
    redLift Z f hf ≫ redι Z ≫ hᵣ = f ≫ hᵣ := by
  rw [← Category.assoc, redLift_ι] <;> simp only [Category.assoc]

theorem irreducibleSpace_redSub {Z : Closeds N} (hZ : IsIrreducible (Z : Set N)) :
    IrreducibleSpace (redSub Z) := by
  have h : IsIrreducible (Set.range (redι Z)) := by rwa [range_redι]
  have e : Set.range (redι Z) ≃ₜ redSub Z :=
    ((redι Z).isEmbedding.toHomeomorph).symm
  have := Subtype.irreducibleSpace h
  exact e.irreducibleSpace_iff.mp inferInstance

theorem isIntegral_redSub {Z : Closeds N} (hZ : IsIrreducible (Z : Set N)) :
    IsIntegral (redSub Z) := by
  have := irreducibleSpace_redSub hZ
  exact isIntegral_of_irreducibleSpace_of_isReduced (redSub Z)

end Component

section Identity

variable {k : Type u} [Field k] {N : Scheme.{u}} {gN : N ⟶ Spec (CommRingCat.of k)}
  (LN : RelativeGroupLaw k gN)


def ratLift (Z : Closeds N) (s : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) gN) (hs : clpt s ∈ (Z : Set N)) :
    Spec (CommRingCat.of k) ⟶ redSub Z :=
  redLift Z s.1 (by
    rintro _ ⟨p, rfl⟩
    have : p = IsLocalRing.closedPoint k := Subsingleton.elim _ _
    rw [this]; exact hs)
@[simp]
theorem ratLift_ι (Z : Closeds N) (s : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) gN) (hs : clpt s ∈ (Z : Set N)) :
    ratLift Z s hs ≫ redι Z = s.1 :=
  redLift_ι _ _ _

@[simp]
theorem ratLift_ι_assoc (Z : Closeds N) (s : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) gN) (hs : clpt s ∈ (Z : Set N)) {Zᵣ : Scheme.{u}} (hᵣ : _ ⟶ Zᵣ) :
    ratLift Z s hs ≫ redι Z ≫ hᵣ = s.1 ≫ hᵣ := by
  rw [← Category.assoc, ratLift_ι] <;> simp only [Category.assoc]

theorem ratLift_over (Z : Closeds N) (s : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) gN) (hs : clpt s ∈ (Z : Set N)) :
    ratLift Z s hs ≫ redι Z ≫ gN = 𝟙 _ := by
  rw [ratLift_ι_assoc, s.2]

def mulMap (C₁ C₂ : Closeds N) : pullback (redι C₁ ≫ gN) (redι C₂ ≫ gN) ⟶ N :=
  (LN.mul (pullback.fst (redι C₁ ≫ gN) (redι C₂ ≫ gN) ≫ redι C₁ ≫ gN)
    ⟨pullback.fst _ _ ≫ redι C₁, Category.assoc _ _ _⟩
    ⟨pullback.snd _ _ ≫ redι C₂, by simpa only [Category.assoc] using pullback.condition.symm⟩).1

theorem lift_mulMap (C₁ C₂ : Closeds N) {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))
    (a : T ⟶ redSub C₁) (b : T ⟶ redSub C₂) (ha : a ≫ redι C₁ ≫ gN = t)
    (hb : b ≫ redι C₂ ≫ gN = t) :
    pullback.lift a b (ha.trans hb.symm) ≫ mulMap LN C₁ C₂ =
      (LN.mul t ⟨a ≫ redι C₁, by simpa only [Category.assoc] using ha⟩
        ⟨b ≫ redι C₂, by simpa only [Category.assoc] using hb⟩).1 := by
  have hψ : pullback.lift a b (ha.trans hb.symm) ≫
      (pullback.fst (redι C₁ ≫ gN) (redι C₂ ≫ gN) ≫ redι C₁ ≫ gN) = t := by
    rw [pullback.lift_fst_assoc, ha]
  have hnat := LN.mul_natural _ t (pullback.lift a b (ha.trans hb.symm)) hψ
    ⟨pullback.fst _ _ ≫ redι C₁, Category.assoc _ _ _⟩
    ⟨pullback.snd _ _ ≫ redι C₂, by simpa only [Category.assoc] using pullback.condition.symm⟩
  have h1 : GoodReductionJacobian.schemeHomOverComp (pullback.lift a b (ha.trans hb.symm)) hψ
      (⟨pullback.fst _ _ ≫ redι C₁, Category.assoc _ _ _⟩ : SchemeHomOver _ gN) =
      ⟨a ≫ redι C₁, by simpa only [Category.assoc] using ha⟩ :=
    Subtype.ext (by rw [GoodReductionJacobian.schemeHomOverComp_coe, ← Category.assoc,
      pullback.lift_fst])
  have h2 : GoodReductionJacobian.schemeHomOverComp (pullback.lift a b (ha.trans hb.symm)) hψ
      (⟨pullback.snd _ _ ≫ redι C₂, by simpa only [Category.assoc] using pullback.condition.symm⟩ :
        SchemeHomOver _ gN) =
      ⟨b ≫ redι C₂, by simpa only [Category.assoc] using hb⟩ :=
    Subtype.ext (by rw [GoodReductionJacobian.schemeHomOverComp_coe, ← Category.assoc,
      pullback.lift_snd])
  rw [h1, h2] at hnat
  exact congrArg Subtype.val hnat

theorem subset_range_mulMap_left (C₁ C₂ : Closeds N) (e₂ : clpt (LN.one (𝟙 (Spec (CommRingCat.of k)))) ∈ (C₂ : Set N)) :
    (C₁ : Set N) ⊆ Set.range (mulMap LN C₁ C₂) := by
  let e₂' : Spec (CommRingCat.of k) ⟶ redSub C₂ := ratLift C₂ (LN.one (𝟙 (Spec (CommRingCat.of k)))) e₂
  have hb : ((redι C₁ ≫ gN) ≫ e₂') ≫ redι C₂ ≫ gN = redι C₁ ≫ gN := by
    simp only [Category.assoc, e₂']
    rw [ratLift_over, Category.comp_id]
  have hj := lift_mulMap LN C₁ C₂ (redι C₁ ≫ gN) (𝟙 _) ((redι C₁ ≫ gN) ≫ e₂')
    (Category.id_comp _) hb
  have hone : (⟨((redι C₁ ≫ gN) ≫ e₂') ≫ redι C₂, by simpa only [Category.assoc] using hb⟩ :
      SchemeHomOver (redι C₁ ≫ gN) gN) = LN.one (redι C₁ ≫ gN) := by
    apply Subtype.ext
    rw [← const_one LN, const_coe]
    simp only [e₂', Category.assoc, ratLift_ι]
  rw [hone, LN.mul_one] at hj
  have hj' : pullback.lift (𝟙 _) ((redι C₁ ≫ gN) ≫ e₂') ((Category.id_comp _).trans hb.symm) ≫
      mulMap LN C₁ C₂ = redι C₁ := hj.trans (Category.id_comp _)
  intro z hz
  have hz' : z ∈ Set.range (redι C₁) := by rw [range_redι]; exact hz
  obtain ⟨a, rfl⟩ := hz'
  exact ⟨pullback.lift (𝟙 _) ((redι C₁ ≫ gN) ≫ e₂') ((Category.id_comp _).trans hb.symm) a,
    by rw [← Scheme.Hom.comp_apply, hj']⟩

theorem subset_range_mulMap_right (C₁ C₂ : Closeds N) (e₁ : clpt (LN.one (𝟙 (Spec (CommRingCat.of k)))) ∈ (C₁ : Set N)) :
    (C₂ : Set N) ⊆ Set.range (mulMap LN C₁ C₂) := by
  let e₁' : Spec (CommRingCat.of k) ⟶ redSub C₁ := ratLift C₁ (LN.one (𝟙 (Spec (CommRingCat.of k)))) e₁
  have ha : ((redι C₂ ≫ gN) ≫ e₁') ≫ redι C₁ ≫ gN = redι C₂ ≫ gN := by
    simp only [Category.assoc, e₁']
    rw [ratLift_over, Category.comp_id]
  have hj := lift_mulMap LN C₁ C₂ (redι C₂ ≫ gN) ((redι C₂ ≫ gN) ≫ e₁') (𝟙 _)
    ha (Category.id_comp _)
  have hone : (⟨((redι C₂ ≫ gN) ≫ e₁') ≫ redι C₁, by simpa only [Category.assoc] using ha⟩ :
      SchemeHomOver (redι C₂ ≫ gN) gN) = LN.one (redι C₂ ≫ gN) := by
    apply Subtype.ext
    rw [← const_one LN, const_coe]
    simp only [e₁', Category.assoc, ratLift_ι]
  rw [hone, LN.one_mul] at hj
  have hj' : pullback.lift ((redι C₂ ≫ gN) ≫ e₁') (𝟙 _) (ha.trans (Category.id_comp _).symm) ≫
      mulMap LN C₁ C₂ = redι C₂ := hj.trans (Category.id_comp _)
  intro z hz
  have hz' : z ∈ Set.range (redι C₂) := by rw [range_redι]; exact hz
  obtain ⟨b, rfl⟩ := hz'
  exact ⟨pullback.lift ((redι C₂ ≫ gN) ≫ e₁') (𝟙 _) (ha.trans (Category.id_comp _).symm) b,
    by rw [← Scheme.Hom.comp_apply, hj']⟩

variable [IsAlgClosed k] [LocallyOfFiniteType gN]

theorem isIrreducible_range_mulMap (C₁ C₂ : Closeds N) (h₁ : IsIrreducible (C₁ : Set N))
    (h₂ : IsIrreducible (C₂ : Set N)) : IsIrreducible (Set.range (mulMap LN C₁ C₂)) := by
  have : IsIntegral (redSub C₁) := isIntegral_redSub h₁
  have : IsIntegral (redSub C₂) := isIntegral_redSub h₂
  have : GeometricallyIntegral (redι C₁ ≫ gN) :=
    AlgebraicGeometry.geometricallyIntegral_of_isAlgClosed _
  have : IsLocallyNoetherian (redSub C₂) := LocallyOfFiniteType.isLocallyNoetherian (redι C₂ ≫ gN)
  have : IsIntegral (pullback (redι C₁ ≫ gN) (redι C₂ ≫ gN)) := inferInstance
  rw [← Set.image_univ]
  exact (IrreducibleSpace.isIrreducible_univ _).image _ (mulMap LN C₁ C₂).continuous.continuousOn

theorem eq_of_one_mem {Z₁ Z₂ : Set N} (h₁ : Z₁ ∈ irreducibleComponents N)
    (h₂ : Z₂ ∈ irreducibleComponents N) (e₁ : clpt (LN.one (𝟙 (Spec (CommRingCat.of k)))) ∈ Z₁)
    (e₂ : clpt (LN.one (𝟙 (Spec (CommRingCat.of k)))) ∈ Z₂) : Z₁ = Z₂ := by
  let C₁ : Closeds N := ⟨Z₁, isClosed_of_mem_irreducibleComponents _ h₁⟩
  let C₂ : Closeds N := ⟨Z₂, isClosed_of_mem_irreducibleComponents _ h₂⟩
  have hirr := isIrreducible_range_mulMap LN C₁ C₂ h₁.1 h₂.1
  obtain ⟨W, hW, hμW⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible _ hirr
  have hZ₁ : Z₁ ⊆ Set.range (mulMap LN C₁ C₂) := subset_range_mulMap_left LN C₁ C₂ e₂
  have hZ₂ : Z₂ ⊆ Set.range (mulMap LN C₁ C₂) := subset_range_mulMap_right LN C₁ C₂ e₁
  have hW1 : W = Z₁ := eq_of_mem_irreducibleComponents_of_subset h₁ hW.1 (hZ₁.trans hμW)
  have hW2 : W = Z₂ := eq_of_mem_irreducibleComponents_of_subset h₂ hW.1 (hZ₂.trans hμW)
  rw [← hW1, hW2]

include LN in
theorem eq_of_clpt_mem (x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) gN) {Z Z' : Set N}
    (hZ : Z ∈ irreducibleComponents N) (hZ' : Z' ∈ irreducibleComponents N)
    (hx : clpt x ∈ Z) (hx' : clpt x ∈ Z') : Z = Z' := by
  let := LN.pointGroup (𝟙 (Spec (CommRingCat.of k)))
  let s : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) gN := LN.inv (𝟙 (Spec (CommRingCat.of k))) x
  let h : N ≃ₜ N := (transl LN s).homeomorph
  have hs : h (clpt x) = clpt (LN.one (𝟙 (Spec (CommRingCat.of k)))) := by
    change transl LN s (clpt x) = _
    rw [transl_clpt, show LN.mul (𝟙 (Spec (CommRingCat.of k))) (LN.inv (𝟙 (Spec (CommRingCat.of k))) x) x = LN.one (𝟙 (Spec (CommRingCat.of k))) from LN.inv_mul_cancel (𝟙 (Spec (CommRingCat.of k))) x]
  have h1 := image_mem_irreducibleComponents h hZ
  have h2 := image_mem_irreducibleComponents h hZ'
  have e1 : clpt (LN.one (𝟙 (Spec (CommRingCat.of k)))) ∈ h '' Z := ⟨_, hx, hs⟩
  have e2 : clpt (LN.one (𝟙 (Spec (CommRingCat.of k)))) ∈ h '' Z' := ⟨_, hx', hs⟩
  have := eq_of_one_mem LN h1 h2 e1 e2
  exact h.injective.image_injective this

end Identity

end P2mGroupSchemeComponents

end
end RelativeGroupLaw_eq_of_mem_irreducibleComponents_of_apply_closedPoint_mem
end AlgebraicCurves.Geometry.AbelianSchemes.Theorems.Proofs
end ProofImplementation

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open AlgebraicCurves.Geometry.AbelianSchemes.Theorems.Proofs
open RelativeGroupLaw_eq_of_mem_irreducibleComponents_of_apply_closedPoint_mem
open P2mGroupSchemeComponents
namespace GoodReductionJacobian.RelativeGroupLaw

theorem eq_of_mem_irreducibleComponents_of_apply_closedPoint_mem
    (k : Type u) [Field k] [IsAlgClosed k] {N : Scheme.{u}} {gN : N ⟶ Spec (CommRingCat.of k)}
    [LocallyOfFiniteType gN] (LN : RelativeGroupLaw k gN)
    (x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) gN)
    {Z Z' : Set N} (hZ : Z ∈ irreducibleComponents N) (hZ' : Z' ∈ irreducibleComponents N)
    (hx : x.1 (IsLocalRing.closedPoint k) ∈ Z) (hx' : x.1 (IsLocalRing.closedPoint k) ∈ Z') :
    Z = Z' :=
  eq_of_clpt_mem LN x hZ hZ' hx hx'

end GoodReductionJacobian.RelativeGroupLaw
end

end Src_DotTwoIdentityNYLL04

section Src_DotTwoNeronPort055

section AffinePullbackSectionTensor

open CategoryTheory CategoryTheory.Limits Opposite TensorProduct

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.TwoAffineOpenCover.AffineBaseChange

variable {R : Type u} [CommRing R] {X : Scheme.{u}} (c : X ⟶ Spec (.of R))
variable (A : Type u) [CommRing A] [Algebra R A]

abbrev XA : Scheme.{u} := Limits.pullback c (specMap R A)

abbrev fst : XA c A ⟶ X
  := Limits.pullback.fst c (specMap R A)

abbrev snd : XA c A ⟶
  Spec (.of A) := Limits.pullback.snd c (specMap R A)

variable (U : X.Opens) (hU : IsAffineOpen U)

theorem specMap_algebraMap_eq :
    letI := algebraOfHom c U
    Spec.map (CommRingCat.ofHom (algebraMap R Γ(X, U))) = hU.fromSpec ≫ c := by
  let := algebraOfHom c U
  have halg : (algebraMap R Γ(X, U)) = ((Scheme.ΓSpecIso (.of R)).inv ≫ c.appLE ⊤ U le_top).hom :=
    rfl
  rw [halg, CommRingCat.ofHom_hom, Spec.map_comp, ← Scheme.isoSpec_Spec_inv, ←
    IsAffineOpen.fromSpec_top,
    IsAffineOpen.SpecMap_appLE_fromSpec c (isAffineOpen_top (Spec (.of R))) hU (le_top : U ≤ c ⁻¹ᵁ
      ⊤)]

def pullbackAffineOpenIsoSpecTensor :
    letI := algebraOfHom c U
    ((fst c A) ⁻¹ᵁ U).toScheme ≅ Spec (.of (Γ(X, U) ⊗[R] A)) :=
  letI := algebraOfHom c U
  (pullbackRestrictIsoRestrict (fst c A) U).symm
    ≪≫ pullbackSymmetry _ _
    ≪≫ pullbackRightPullbackFstIso c (specMap R A) U.ι
    ≪≫ asIso (pullback.map (U.ι ≫ c) (specMap R A)
        (Spec.map (CommRingCat.ofHom (algebraMap R Γ(X, U)))) (specMap R A)
        hU.isoSpec.hom (𝟙 _) (𝟙 _)
        (by
          rw [Category.comp_id, specMap_algebraMap_eq c U hU,
            ← hU.isoSpec_inv_ι_assoc, Iso.hom_inv_id_assoc])
        (by rw [Category.id_comp, Category.comp_id]))
    ≪≫ pullbackSpecIso R Γ(X, U) A

def sigma :
    letI := algebraOfHom c U
    (Γ(X, U) ⊗[R] A) ≃+* Γ(XA c A, (fst c A) ⁻¹ᵁ U) :=
  letI := algebraOfHom c U
  ((Scheme.ΓSpecIso (.of (Γ(X, U) ⊗[R] A))).symm
    ≪≫ Scheme.Γ.mapIso (pullbackAffineOpenIsoSpecTensor c A U hU).op
    ≪≫ ((fst c A) ⁻¹ᵁ U).topIso).commRingCatIsoToRingEquiv

theorem sigma_apply (x : letI := algebraOfHom c U; Γ(X, U) ⊗[R] A) :
    letI := algebraOfHom c U
    sigma c A U hU x = ((Scheme.ΓSpecIso (.of (Γ(X, U) ⊗[R] A))).inv
      ≫ (pullbackAffineOpenIsoSpecTensor c A U hU).hom.appTop ≫ ((fst c A) ⁻¹ᵁ U).topIso.hom).hom x
        :=
  rfl

theorem iso_hom_comp_sndLeg :
    letI := algebraOfHom c U
    ((fst c A) ⁻¹ᵁ U).ι ≫ snd c A
      = (pullbackAffineOpenIsoSpecTensor c A U hU).hom
        ≫ Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : A →ₐ[R] Γ(X, U) ⊗[R]
          A)) := by
  let := algebraOfHom c U
  rw [pullbackAffineOpenIsoSpecTensor, ← pullbackSpecIso_inv_snd R Γ(X, U) A]
  simp only [Iso.trans_hom, Iso.symm_hom, asIso_hom, Category.assoc, Iso.hom_inv_id_assoc,
    pullback.lift_snd, Category.comp_id, pullbackRightPullbackFstIso_hom_snd,
    pullbackSymmetry_hom_comp_snd_assoc, pullbackRestrictIsoRestrict_inv_fst_assoc]

theorem iso_hom_comp_fstLeg :
    letI := algebraOfHom c U
    (pullbackAffineOpenIsoSpecTensor c A U hU).hom
        ≫ Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : Γ(X, U) →+* Γ(X,
          U) ⊗[R] A))
      = ((fst c A) ∣_ U) ≫ hU.isoSpec.hom := by
  let := algebraOfHom c U
  rw [pullbackAffineOpenIsoSpecTensor, ← pullbackSpecIso_inv_fst R Γ(X, U) A]
  simp only [Iso.trans_hom, Iso.symm_hom, asIso_hom, Category.assoc, Iso.hom_inv_id_assoc,
    pullback.lift_fst, pullbackRightPullbackFstIso_hom_fst_assoc,
      pullbackSymmetry_hom_comp_fst_assoc]
  rfl

omit [CommRing R] in
theorem opens_ι_appTop_topIso_hom {Y : Scheme.{u}} (V : Y.Opens) :
    V.ι.appTop ≫ V.topIso.hom = Y.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op := by
  rw [Scheme.Opens.ι_appTop, Scheme.Opens.topIso_hom]
  exact (Y.presheaf.map_comp _ _).symm.trans (congrArg Y.presheaf.map (Subsingleton.elim _ _))

omit [CommRing R] in
theorem topIso_morphismRestrict_appTop_topIso {Y Z : Scheme.{u}} (g : Y ⟶ Z) (W : Z.Opens) :
    W.topIso.inv ≫ (g ∣_ W).appTop ≫ (g ⁻¹ᵁ W).topIso.hom = g.app W := by
  rw [← Scheme.Hom.resLE_eq_morphismRestrict g (U := W)]
  apply (W.topIso.inv_comp_eq).mpr
  have h := (arrowResLEAppIso g W (g ⁻¹ᵁ W) le_rfl).hom.w.symm
  change (g.resLE W (g ⁻¹ᵁ W) le_rfl).appTop ≫ (g ⁻¹ᵁ W).topIso.hom =
    W.topIso.hom ≫ g.appLE W (g ⁻¹ᵁ W) le_rfl at h
  simpa only [Scheme.Hom.appLE_eq_app] using h

theorem sigma_tmul_one (s : Γ(X, U)) :
    letI := algebraOfHom c U
    sigma c A U hU (s ⊗ₜ[R] (1 : A)) = ((fst c A).app U).hom s := by
  let := algebraOfHom c U
  rw [sigma_apply]
  have hiL : s ⊗ₜ[R] (1 : A)
      = (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : Γ(X, U) →+* Γ(X, U) ⊗[R]
        A)).hom s := rfl
  rw [hiL, ← CommRingCat.comp_apply, ← Category.assoc, Scheme.ΓSpecIso_inv_naturality,
    Category.assoc,
    ← Category.assoc _ _ (((fst c A) ⁻¹ᵁ U).topIso.hom), ← Scheme.Hom.comp_appTop,
    iso_hom_comp_fstLeg c A U hU, Scheme.Hom.comp_appTop, IsAffineOpen.isoSpec_hom_appTop]
  have hΓ : (Scheme.ΓSpecIso (CommRingCat.of Γ(X, U))).inv ≫ (Scheme.ΓSpecIso Γ(X, U)).hom = 𝟙 _ :=
    Iso.inv_hom_id _
  simp only [← Category.assoc]
  rw [hΓ, Category.id_comp, Category.assoc, topIso_morphismRestrict_appTop_topIso]

theorem sigma_one_tmul (a : A) :
    letI := algebraOfHom c U
    sigma c A U hU ((1 : Γ(X, U)) ⊗ₜ[R] a)
      = ((XA c A).presheaf.map (homOfLE (le_top : (fst c A) ⁻¹ᵁ U ≤ ⊤)).op).hom
          (((Scheme.ΓSpecIso (.of A)).inv ≫ (snd c A).appTop).hom a) := by
  let := algebraOfHom c U
  rw [sigma_apply]
  have hiR : (1 : Γ(X, U)) ⊗ₜ[R] a
      = (CommRingCat.ofHom (R := A) (S := Γ(X, U) ⊗[R] A)
          (Algebra.TensorProduct.includeRight : A →ₐ[R] Γ(X, U) ⊗[R] A)).hom a := rfl
  rw [hiR, ← CommRingCat.comp_apply, ← Category.assoc, Scheme.ΓSpecIso_inv_naturality,
    Category.assoc,
    ← Category.assoc _ _ (((fst c A) ⁻¹ᵁ U).topIso.hom), ← Scheme.Hom.comp_appTop,
    ← iso_hom_comp_sndLeg c A U hU, Scheme.Hom.comp_appTop, Category.assoc,
    opens_ι_appTop_topIso_hom ((fst c A) ⁻¹ᵁ U)]
  rfl

theorem algebraMap_sndAlgebra (a : A) :
    (algebraOfHom (snd c A) ((fst c A) ⁻¹ᵁ U)).algebraMap a
      = ((XA c A).presheaf.map (homOfLE (le_top : (fst c A) ⁻¹ᵁ U ≤ ⊤)).op).hom
          (((Scheme.ΓSpecIso (.of A)).inv ≫ (snd c A).appTop).hom a) := by
  rw [algebraMap_algebraOfHom]
  rfl

def algEquiv :
    letI := algebraOfHom c U; letI := algebraOfHom (snd c A) ((fst c A) ⁻¹ᵁ U)
    (A ⊗[R] Γ(X, U)) ≃ₐ[A] Γ(XA c A, (fst c A) ⁻¹ᵁ U) :=
  letI := algebraOfHom c U; letI := algebraOfHom (snd c A) ((fst c A) ⁻¹ᵁ U)
  AlgEquiv.ofRingEquiv (f := (Algebra.TensorProduct.comm R A Γ(X, U)).toRingEquiv.trans (sigma c A
    U hU))
    (fun a => by
      change sigma c A U hU ((Algebra.TensorProduct.comm R A Γ(X, U)) (algebraMap A (A ⊗[R] Γ(X,
        U)) a)) = _
      rw [Algebra.TensorProduct.algebraMap_apply, show algebraMap A A a = a from rfl,
        Algebra.TensorProduct.comm_tmul, sigma_one_tmul, algebraMap_sndAlgebra])

theorem algEquiv_one_tmul (s : Γ(X, U)) :
    letI := algebraOfHom c U; letI := algebraOfHom (snd c A) ((fst c A) ⁻¹ᵁ U)
    algEquiv c A U hU ((1 : A) ⊗ₜ[R] s) = ((fst c A).app U).hom s := by
  let := algebraOfHom c U; let := algebraOfHom (snd c A) ((fst c A) ⁻¹ᵁ U)
  change sigma c A U hU ((Algebra.TensorProduct.comm R A Γ(X, U)) ((1 : A) ⊗ₜ[R] s)) = _
  rw [Algebra.TensorProduct.comm_tmul, sigma_tmul_one]

end AlgebraicGeometry.Scheme.TwoAffineOpenCover.AffineBaseChange

namespace AlgebraicGeometry.Scheme

theorem exists_algEquiv_tensor_sections_pullback_fst_preimage_of_isAffineOpen
    {R : Type u} [CommRing R] {X : Scheme.{u}}
    (c : X ⟶ Spec (.of R)) (U : X.Opens) (hU : IsAffineOpen U) (A : Type u) [CommRing A] [Algebra R
      A] :
    letI := Scheme.TwoAffineOpenCover.algebraOfHom c U
    letI := Scheme.TwoAffineOpenCover.algebraOfHom (Limits.pullback.snd c
      (Scheme.TwoAffineOpenCover.specMap R A))
      ((Limits.pullback.fst c (Scheme.TwoAffineOpenCover.specMap R A)) ⁻¹ᵁ U)
    ∃ e : (A ⊗[R] Γ(X, U)) ≃ₐ[A]
        Γ(Limits.pullback c (Scheme.TwoAffineOpenCover.specMap R A),
          (Limits.pullback.fst c (Scheme.TwoAffineOpenCover.specMap R A)) ⁻¹ᵁ U),
      ∀ s : Γ(X, U), e ((1 : A) ⊗ₜ[R] s) =
        ((Limits.pullback.fst c (Scheme.TwoAffineOpenCover.specMap R A)).app U).hom s :=
  ⟨TwoAffineOpenCover.AffineBaseChange.algEquiv c A U hU,
    TwoAffineOpenCover.AffineBaseChange.algEquiv_one_tmul c A U hU⟩

end AlgebraicGeometry.Scheme

end

end AffinePullbackSectionTensor

section AffinePullbackTensorSections

section ProofImplementation

namespace AlgebraicCurves.Geometry.Schemes.Proofs
namespace exists_algEquiv_sections_pullback_fst_preimage_tensor_of_isAffineOpen

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

universe u

end exists_algEquiv_sections_pullback_fst_preimage_tensor_of_isAffineOpen
end Proofs
end Schemes
end Geometry
end AlgebraicCurves
section
open AlgebraicCurves AlgebraicCurves.Geometry AlgebraicCurves.Geometry.Schemes AlgebraicCurves.Geometry.Schemes.Proofs AlgebraicCurves.Geometry.Schemes.Proofs.exists_algEquiv_sections_pullback_fst_preimage_tensor_of_isAffineOpen
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct
universe u
theorem
  AlgebraicGeometry.exists_algEquiv_sections_pullback_fst_preimage_tensor_of_isAffineOpen
    (K : Type u) [CommRing K] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of K))
    (H : Type u) [CommRing H] [Algebra K H] :
    letI _instK : ∀ V : A.Opens, Algebra K Γ(A, V) := fun V =>
      Scheme.TwoAffineOpenCover.algebraOfHom f V
    letI _instKP : ∀ W : (pullback f (Spec.map (CommRingCat.ofHom (algebraMap K H)))).Opens,
        Algebra K Γ(pullback f (Spec.map (CommRingCat.ofHom (algebraMap K H))), W) := fun W =>
      Scheme.TwoAffineOpenCover.algebraOfHom (pullback.fst f (Spec.map (CommRingCat.ofHom
        (algebraMap K H))) ≫ f) W
    ∃ ε : ∀ (V : A.Opens) (_ : IsAffineOpen V),
        Γ(pullback f (Spec.map (CommRingCat.ofHom (algebraMap K H))),
            (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap K H)))) ⁻¹ᵁ V) ≃ₐ[K] Γ(A, V)
              ⊗[K] H,
      (∀ (V : A.Opens) (_ : IsAffineOpen V),
          IsAffineOpen ((pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap K H)))) ⁻¹ᵁ V)) ∧
      (∀ (V : A.Opens) (hV : IsAffineOpen V) (a : Γ(A, V)),
          ε V hV (((pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap K H)))).app V).hom a) =
            a ⊗ₜ[K] (1 : H)) ∧
      (∀ (V : A.Opens) (hV : IsAffineOpen V) (h : H),
          ε V hV (((pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap K H)))).appLE ⊤
              ((pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap K H)))) ⁻¹ᵁ V) le_top).hom
            ((Scheme.ΓSpecIso (CommRingCat.of H)).inv.hom h)) = (1 : Γ(A, V)) ⊗ₜ[K] h) ∧
      (∀ (V V' : A.Opens) (hV : IsAffineOpen V) (hV' : IsAffineOpen V') (hle : V' ≤ V)
          (s : Γ(pullback f (Spec.map (CommRingCat.ofHom (algebraMap K H))),
            (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap K H)))) ⁻¹ᵁ V)),
          Algebra.TensorProduct.map (Scheme.TwoAffineOpenCover.restrictAlgHom f hle) (AlgHom.id K
            H) (ε V hV s) =
            ε V' hV' (((pullback f (Spec.map (CommRingCat.ofHom (algebraMap K H)))).presheaf.map
              (homOfLE ((pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap K
                H)))).preimage_mono hle)).op).hom s)) := by
  let SKH := Spec.map (CommRingCat.ofHom (algebraMap K H))
  let P := pullback f SKH
  let p₁ := pullback.fst f SKH
  let p₂ := pullback.snd f SKH
  let instK : ∀ V : A.Opens, Algebra K Γ(A, V) := fun V => Scheme.TwoAffineOpenCover.algebraOfHom f
    V
  let instKP : ∀ W : P.Opens, Algebra K Γ(P, W) := fun W => Scheme.TwoAffineOpenCover.algebraOfHom
    (p₁ ≫ f) W
  let instHP : ∀ W : P.Opens, Algebra H Γ(P, W) := fun W => Scheme.TwoAffineOpenCover.algebraOfHom
    p₂ W
  have towerP : ∀ W : P.Opens, IsScalarTower K H Γ(P, W) := by
    intro W
    refine IsScalarTower.of_algebraMap_eq fun k => ?_
    change ((p₁ ≫ f).appLE ⊤ W le_top).hom ((Scheme.ΓSpecIso (.of K)).inv.hom k) =
      (p₂.appLE ⊤ W le_top).hom ((Scheme.ΓSpecIso (.of H)).inv.hom (algebraMap K H k))
    have h1 : (p₁ ≫ f).appLE ⊤ W le_top = (p₂ ≫ SKH).appLE ⊤ W le_top := by
      simp only [p₁, p₂, pullback.condition]
    rw [h1, ← Scheme.Hom.appLE_comp_appLE p₂ SKH ⊤ ⊤ W le_top le_top]
    change (p₂.appLE ⊤ W le_top).hom ((SKH.appLE ⊤ ⊤ le_top).hom ((Scheme.ΓSpecIso (.of K)).inv.hom
      k)) = _
    congr 1
    have h2 := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap K H))
    have h3 : SKH.appLE ⊤ ⊤ le_top = SKH.appTop := by
      rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
      rfl
    rw [h3]
    exact (congrArg (fun φ => φ.hom k) h2).symm
  have key : ∀ (V : A.Opens) (hV : IsAffineOpen V),
      ∃ ε : Γ(P, p₁ ⁻¹ᵁ V) ≃ₐ[K] Γ(A, V) ⊗[K] H,
        (∀ a : Γ(A, V), ε ((p₁.app V).hom a) = a ⊗ₜ[K] (1 : H)) ∧
        (∀ h : H, ε ((p₂.appLE ⊤ (p₁ ⁻¹ᵁ V) le_top).hom ((Scheme.ΓSpecIso (.of H)).inv.hom h)) = (1
          : Γ(A, V)) ⊗ₜ[K] h) := by
    intro V hV
    obtain ⟨e, he⟩ := Scheme.exists_algEquiv_tensor_sections_pullback_fst_preimage_of_isAffineOpen
      f V hV H
    let ε : Γ(P, p₁ ⁻¹ᵁ V) ≃ₐ[K] Γ(A, V) ⊗[K] H :=
      ((e.restrictScalars K).symm).trans (Algebra.TensorProduct.comm K H Γ(A, V))
    refine ⟨ε, fun a => ?_, fun h => ?_⟩
    · change Algebra.TensorProduct.comm K H Γ(A, V) (e.symm ((p₁.app V).hom a)) = a ⊗ₜ[K] 1
      rw [← he a, e.symm_apply_apply, Algebra.TensorProduct.comm_tmul]
    · change Algebra.TensorProduct.comm K H Γ(A, V) (e.symm (algebraMap H Γ(P, p₁ ⁻¹ᵁ V) h)) = 1
        ⊗ₜ[K] h
      rw [AlgEquiv.commutes, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
        RingHom.id_apply,
        Algebra.TensorProduct.comm_tmul]
  choose ε hε₁ hε₂ using key
  have : IsAffineHom p₁ := Scheme.TwoAffineOpenCover.isAffineHom_fst f H
  refine ⟨ε, fun V hV => hV.preimage p₁, fun V hV a => hε₁ V hV a, fun V hV h => hε₂ V hV h, ?_⟩
  intro V V' hV hV' hle s
  obtain ⟨t, rfl⟩ := (ε V hV).symm.surjective s
  rw [AlgEquiv.apply_symm_apply]
  let F₁ : Γ(A, V) ⊗[K] H →ₐ[K] Γ(A, V') ⊗[K] H :=
    Algebra.TensorProduct.map (Scheme.TwoAffineOpenCover.restrictAlgHom f hle) (AlgHom.id K H)
  let res : Γ(P, p₁ ⁻¹ᵁ V) →ₐ[K] Γ(P, p₁ ⁻¹ᵁ V') := Scheme.TwoAffineOpenCover.restrictAlgHom (p₁ ≫
    f) (p₁.preimage_mono hle)
  let F₂ : Γ(A, V) ⊗[K] H →ₐ[K] Γ(A, V') ⊗[K] H :=
    ((ε V' hV').toAlgHom.comp res).comp (ε V hV).symm.toAlgHom
  have hF : F₁ = F₂ := by
    apply Algebra.TensorProduct.ext'
    intro a h
    change Algebra.TensorProduct.map _ _ (a ⊗ₜ[K] h) = ε V' hV' (res ((ε V hV).symm (a ⊗ₜ[K] h)))
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    have hsplit : a ⊗ₜ[K] h = (a ⊗ₜ[K] (1 : H)) * ((1 : Γ(A, V)) ⊗ₜ[K] h) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [hsplit, ← hε₁ V hV a, ← hε₂ V hV h, ← map_mul, AlgEquiv.symm_apply_apply, map_mul, map_mul]
    have hr₁ : res ((p₁.app V).hom a) = (p₁.app V').hom ((A.presheaf.map (homOfLE hle).op).hom a)
      := by
      change (p₁.appLE V (p₁ ⁻¹ᵁ V') (p₁.preimage_mono hle)).hom a = (A.presheaf.map (homOfLE
        hle).op ≫ p₁.app V').hom a
      rw [Scheme.Hom.app_eq_appLE p₁ (U := V'), Scheme.Hom.map_appLE]
    have hr₂ : res ((p₂.appLE ⊤ (p₁ ⁻¹ᵁ V) le_top).hom ((Scheme.ΓSpecIso (.of H)).inv.hom h)) =
        (p₂.appLE ⊤ (p₁ ⁻¹ᵁ V') le_top).hom ((Scheme.ΓSpecIso (.of H)).inv.hom h) := by
      change (P.presheaf.map (homOfLE (p₁.preimage_mono hle)).op).hom ((p₂.appLE ⊤ (p₁ ⁻¹ᵁ V)
        le_top).hom _) = _
      rw [← CommRingCat.comp_apply]
      erw [Scheme.Hom.appLE_map]
    rw [hr₁, hr₂, hε₁ V' hV', hε₂ V' hV', Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rfl
  exact congrArg (fun F : Γ(A, V) ⊗[K] H →ₐ[K] Γ(A, V') ⊗[K] H => F t) hF
end
end ProofImplementation

end AffinePullbackTensorSections

end Src_DotTwoNeronPort055

section Src_DotTwoNeronPort135

universe u v w

open TensorProduct

noncomputable section

namespace FaithfullyFlatFiniteType

section Model

variable {R₀ A B : Type*} [CommRing R₀] [CommRing A] [CommRing B]
  [Algebra R₀ A] [Algebra A B] {n : ℕ}
  (J₀ : Ideal (MvPolynomial (Fin n) R₀)) (f : MvPolynomial (Fin n) A →ₐ[A] B)

theorem algebraTensorAlgEquiv_comp_includeRight :
    ((MvPolynomial.algebraTensorAlgEquiv (σ := Fin n) R₀ A :
        A ⊗[R₀] MvPolynomial (Fin n) R₀ ≃ₐ[A] MvPolynomial (Fin n) A) :
        A ⊗[R₀] MvPolynomial (Fin n) R₀ →+* MvPolynomial (Fin n) A).comp
      (Algebra.TensorProduct.includeRight (R := R₀) (A := A) (B := MvPolynomial (Fin n) R₀) :
        MvPolynomial (Fin n) R₀ →+* A ⊗[R₀] MvPolynomial (Fin n) R₀)
      = MvPolynomial.map (algebraMap R₀ A) := by
  apply RingHom.ext
  intro p
  change MvPolynomial.algebraTensorAlgEquiv R₀ A (1 ⊗ₜ p) = _
  rw [MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul]

theorem ker_eq_map_map (hJ : J₀.map (MvPolynomial.map (algebraMap R₀ A)) = RingHom.ker f) :
    RingHom.ker f = (J₀.map (Algebra.TensorProduct.includeRight (R := R₀) (A := A))).map
      ((MvPolynomial.algebraTensorAlgEquiv (σ := Fin n) R₀ A :
        A ⊗[R₀] MvPolynomial (Fin n) R₀ ≃ₐ[A] MvPolynomial (Fin n) A) :
        A ⊗[R₀] MvPolynomial (Fin n) R₀ →+* MvPolynomial (Fin n) A) := by
  rw [← hJ, ← algebraTensorAlgEquiv_comp_includeRight (R₀ := R₀) (A := A) (n := n),
    ← Ideal.map_map]
  rfl

def modelEquiv (hf : Function.Surjective f)
    (hJ : J₀.map (MvPolynomial.map (algebraMap R₀ A)) = RingHom.ker f) :
    A ⊗[R₀] (MvPolynomial (Fin n) R₀ ⧸ J₀) ≃ₐ[A] B :=
  (Algebra.TensorProduct.tensorQuotientEquiv (R := R₀) A (MvPolynomial (Fin n) R₀) A J₀).trans
    ((Ideal.quotientEquivAlg (J₀.map (Algebra.TensorProduct.includeRight (R := R₀) (A := A)))
        (RingHom.ker f) (MvPolynomial.algebraTensorAlgEquiv (σ := Fin n) R₀ A)
        (ker_eq_map_map J₀ f hJ)).trans
      (Ideal.quotientKerAlgEquivOfSurjective hf))

theorem modelEquiv_tmul_mk (hf : Function.Surjective f)
    (hJ : J₀.map (MvPolynomial.map (algebraMap R₀ A)) = RingHom.ker f)
    (a : A) (g₀ : MvPolynomial (Fin n) R₀) :
    modelEquiv J₀ f hf hJ (a ⊗ₜ Ideal.Quotient.mk J₀ g₀)
      = algebraMap A B a * f (MvPolynomial.map (algebraMap R₀ A) g₀) := by
  change Ideal.quotientKerAlgEquivOfSurjective hf
      (Ideal.quotientEquivAlg _ _ (MvPolynomial.algebraTensorAlgEquiv (σ := Fin n) R₀ A)
        (ker_eq_map_map J₀ f hJ)
        (Algebra.TensorProduct.tensorQuotientEquiv (R := R₀) A (MvPolynomial (Fin n) R₀) A J₀
          (a ⊗ₜ Ideal.Quotient.mk J₀ g₀))) = _
  rw [Algebra.TensorProduct.tensorQuotientEquiv_apply_tmul]
  change Ideal.quotientKerAlgEquivOfSurjective hf
      (Ideal.quotientEquivAlg _ _ (MvPolynomial.algebraTensorAlgEquiv (σ := Fin n) R₀ A)
        (ker_eq_map_map J₀ f hJ) (Ideal.Quotient.mk _ (a ⊗ₜ g₀))) = _
  rw [Ideal.quotientEquivAlg_mk, Ideal.quotientKerAlgEquivOfSurjective_mk,
    MvPolynomial.algebraTensorAlgEquiv_tmul, map_smul, Algebra.smul_def]

theorem modelEquiv_one_tmul_mk (hf : Function.Surjective f)
    (hJ : J₀.map (MvPolynomial.map (algebraMap R₀ A)) = RingHom.ker f)
    (g₀ : MvPolynomial (Fin n) R₀) :
    modelEquiv J₀ f hf hJ (1 ⊗ₜ Ideal.Quotient.mk J₀ g₀)
      = f (MvPolynomial.map (algebraMap R₀ A) g₀) := by
  rw [modelEquiv_tmul_mk, map_one, one_mul]

end Model

section PrimeLift

variable {R₀ S S' C : Type*} [CommRing R₀] [CommRing S] [CommRing S'] [CommRing C]
  [Algebra R₀ S] [Algebra R₀ S'] [Algebra R₀ C]

theorem mem_range_comap_of_comap_mem (h : S →ₐ[R₀] S') (𝔮' : PrimeSpectrum S')
    (h𝔮 : PrimeSpectrum.comap (h : S →+* S') 𝔮' ∈
      Set.range (PrimeSpectrum.comap (algebraMap S (S ⊗[R₀] C)))) :
    𝔮' ∈ Set.range (PrimeSpectrum.comap (algebraMap S' (S' ⊗[R₀] C))) := by
  let 𝔮 : PrimeSpectrum S := PrimeSpectrum.comap h.toRingHom 𝔮'
  let κ := 𝔮.asIdeal.ResidueField
  let κ' := 𝔮'.asIdeal.ResidueField
  let φ : κ →ₐ[R₀] κ' := Ideal.ResidueField.mapₐ 𝔮.asIdeal 𝔮'.asIdeal h rfl
  let : Algebra κ κ' := φ.toRingHom.toAlgebra
  have : IsScalarTower R₀ κ κ' :=
    IsScalarTower.of_algebraMap_eq fun r => (φ.commutes r).symm
  have : Nontrivial (κ ⊗[S] (S ⊗[R₀] C)) :=
    (PrimeSpectrum.nontrivial_iff_mem_rangeComap 𝔮).mpr h𝔮
  have : Nontrivial (κ ⊗[R₀] C) :=
    (Algebra.TensorProduct.cancelBaseChange R₀ S κ κ C).symm.toEquiv.nontrivial
  have : Nontrivial (κ' ⊗[κ] (κ ⊗[R₀] C)) :=
    (Module.FaithfullyFlat.nontrivial_tensorProduct_iff_right
      (R := κ) (M := κ') (N := κ ⊗[R₀] C)).mpr inferInstance
  have : Nontrivial (κ' ⊗[R₀] C) :=
    (Algebra.TensorProduct.cancelBaseChange R₀ κ κ' κ' C).symm.toEquiv.nontrivial
  have hfiber : Nontrivial (κ' ⊗[S'] (S' ⊗[R₀] C)) :=
    (Algebra.TensorProduct.cancelBaseChange R₀ S' κ' κ' C).toEquiv.nontrivial
  exact (PrimeSpectrum.nontrivial_iff_mem_rangeComap 𝔮').mp hfiber

end PrimeLift

section Final

variable {R₀ A : Type*} [CommRing R₀] [CommRing A] [Algebra R₀ A]

theorem eq_top_of_faithfullyFlat_of_surjective (E : Subalgebra R₀ A) (C : Type*) [CommRing C]
    [Algebra E C] [Module.FaithfullyFlat E C]
    (hs : Function.Surjective (fun c : C => (1 : A) ⊗ₜ[E] c)) : E = ⊤ := by
  have hsurj : Function.Surjective ((Algebra.linearMap E A).lTensor C) := by
    intro z
    obtain ⟨c, hc⟩ := hs (TensorProduct.comm E C A z)
    refine ⟨c ⊗ₜ (1 : E), ?_⟩
    apply (TensorProduct.comm E C A).injective
    rw [LinearMap.lTensor_tmul, Algebra.linearMap_apply, map_one, TensorProduct.comm_tmul]
    exact hc
  rw [Module.FaithfullyFlat.lTensor_surjective_iff_surjective] at hsurj
  refine eq_top_iff.mpr fun x _ => ?_
  obtain ⟨e, rfl⟩ := hsurj x
  exact e.2

end Final

section Core

variable {R₀ A : Type*} [CommRing R₀] [CommRing A] [Algebra R₀ A]
  (Bq : Type*) [CommRing Bq] [Algebra R₀ Bq]

def toTop (E : Subalgebra R₀ A) : E ⊗[R₀] Bq →ₐ[R₀] A ⊗[R₀] Bq :=
  Algebra.TensorProduct.map E.val (AlgHom.id R₀ Bq)

theorem toTop_tmul (E : Subalgebra R₀ A) (e : E) (b : Bq) :
    toTop Bq E (e ⊗ₜ b) = (e : A) ⊗ₜ b :=
  Algebra.TensorProduct.map_tmul E.val (AlgHom.id R₀ Bq) e b

theorem toTop_comp_algebraMap (E : Subalgebra R₀ A) :
    (toTop Bq E : E ⊗[R₀] Bq →+* A ⊗[R₀] Bq).comp (algebraMap E (E ⊗[R₀] Bq))
      = (algebraMap A (A ⊗[R₀] Bq)).comp (algebraMap E A) := by
  apply RingHom.ext
  intro e
  simp only [RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply,
    Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, toTop_tmul]
  rfl

theorem toTop_surjective
    (hgen : Function.Surjective
      (Algebra.TensorProduct.includeRight : Bq →ₐ[R₀] A ⊗[R₀] Bq))
    (E : Subalgebra R₀ A) : Function.Surjective (toTop Bq E) := by
  intro z
  obtain ⟨b, rfl⟩ := hgen z
  refine ⟨1 ⊗ₜ b, ?_⟩
  rw [toTop_tmul, Algebra.TensorProduct.includeRight_apply]
  rfl

theorem one_tmul_surjective
    (hgen : Function.Surjective
      (Algebra.TensorProduct.includeRight : Bq →ₐ[R₀] A ⊗[R₀] Bq))
    (E : Subalgebra R₀ A) :
    Function.Surjective (fun c : E ⊗[R₀] Bq => (1 : A) ⊗ₜ[E] c) := by
  intro z
  let ψ := Algebra.TensorProduct.cancelBaseChange R₀ E E A Bq
  have hψ : ∀ c : E ⊗[R₀] Bq, ψ ((1 : A) ⊗ₜ[E] c) = toTop Bq E c := by
    intro c
    induction c using TensorProduct.inductionOn with
    | tmul e b =>
      rw [toTop_tmul, Algebra.TensorProduct.cancelBaseChange_tmul, Algebra.smul_def, mul_one]
      rfl
    | add x y hx hy => rw [TensorProduct.tmul_add, map_add, hx, hy, map_add]
  obtain ⟨c, hc⟩ := toTop_surjective Bq hgen E (ψ z)
  refine ⟨c, ψ.injective ?_⟩
  change ψ ((1 : A) ⊗ₜ[E] c) = ψ z
  rw [hψ, hc]

variable [Algebra.FinitePresentation R₀ Bq]

theorem isOpen_range_comap (E : Subalgebra R₀ A) [Module.Flat E (E ⊗[R₀] Bq)] :
    IsOpen (Set.range (PrimeSpectrum.comap (algebraMap E (E ⊗[R₀] Bq)))) :=
  (PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation).isOpen_range

theorem fg_top_of_faithfullyFlat [Module.FaithfullyFlat A (A ⊗[R₀] Bq)]
    (hgen : Function.Surjective
      (Algebra.TensorProduct.includeRight : Bq →ₐ[R₀] A ⊗[R₀] Bq)) :
    (⊤ : Subalgebra R₀ A).FG := by
  classical
  obtain ⟨E, hEfg, -, hEflat⟩ :=
    Module.Flat.exists_fg_subalgebra_flat_tensorProduct (R₀ := R₀) (R := A) (B₀ := Bq) ∅
  have := hEflat
  set U : Set (PrimeSpectrum E) :=
    Set.range (PrimeSpectrum.comap (algebraMap E (E ⊗[R₀] Bq)))
  have hUo : IsOpen U := isOpen_range_comap Bq E
  let J : Ideal E := PrimeSpectrum.vanishingIdeal Uᶜ
  have hZ : PrimeSpectrum.zeroLocus (J : Set E) = Uᶜ := by
    rw [PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure, hUo.isClosed_compl.closure_eq]
  have hland : ∀ 𝔭 : PrimeSpectrum A, PrimeSpectrum.comap (algebraMap E A) 𝔭 ∈ U := by
    intro 𝔭
    obtain ⟨𝔔, h𝔔⟩ :=
      PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := A) (B := A ⊗[R₀] Bq) 𝔭
    refine ⟨PrimeSpectrum.comap (toTop Bq E : E ⊗[R₀] Bq →+* A ⊗[R₀] Bq) 𝔔, ?_⟩
    apply PrimeSpectrum.ext
    rw [← h𝔔]
    simp only [PrimeSpectrum.comap_asIdeal, Ideal.comap_comap, toTop_comp_algebraMap]
  have hJA : J.map (algebraMap E A) = ⊤ := by
    by_contra hne
    obtain ⟨𝔪, h𝔪, hle⟩ := Ideal.exists_le_maximal _ hne
    have hmem := hland ⟨𝔪, h𝔪.isPrime⟩
    have hzero : PrimeSpectrum.comap (algebraMap E A) ⟨𝔪, h𝔪.isPrime⟩
        ∈ PrimeSpectrum.zeroLocus (J : Set E) := by
      rw [PrimeSpectrum.mem_zeroLocus]
      intro j hj
      exact Ideal.map_le_iff_le_comap.mp hle hj
    rw [hZ] at hzero
    exact hzero hmem
  have h1 : (1 : A) ∈ Submodule.span A ((algebraMap E A) '' (J : Set E)) := by
    change (1 : A) ∈ J.map (algebraMap E A)
    rw [hJA]
    exact Submodule.mem_top
  rw [Submodule.mem_span_iff_exists_finset_subset] at h1
  obtain ⟨cf, t, hts, -, hsum⟩ := h1
  obtain ⟨gE, hgE⟩ := hEfg
  obtain ⟨E', hE'fg, hsub, hE'flat⟩ :=
    Module.Flat.exists_fg_subalgebra_flat_tensorProduct (R₀ := R₀) (R := A) (B₀ := Bq)
      (gE ∪ t.image cf)
  have := hE'flat
  have hEE' : E ≤ E' := by
    rw [← hgE]
    refine Algebra.adjoin_le fun x hx => hsub ?_
    simp only [Finset.coe_union, Finset.coe_image, Set.mem_union, Finset.mem_coe]
    exact Or.inl hx
  have hcf : ∀ a ∈ t, cf a ∈ E' := fun a ha => hsub (by
    simp only [Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image, Finset.mem_coe]
    exact Or.inr ⟨a, ha, rfl⟩)
  have hU' : ∀ 𝔮' : PrimeSpectrum E',
      PrimeSpectrum.comap (Subalgebra.inclusion hEE' : E →+* E') 𝔮' ∈ U := by
    intro 𝔮'
    by_contra hnot
    have hz : PrimeSpectrum.comap (Subalgebra.inclusion hEE' : E →+* E') 𝔮'
        ∈ PrimeSpectrum.zeroLocus (J : Set E) := by
      rw [hZ]; exact hnot
    rw [PrimeSpectrum.mem_zeroLocus] at hz
    have key : ∀ a ∈ t, ∃ x : E', (x : A) = cf a • a ∧ x ∈ 𝔮'.asIdeal := by
      intro a ha
      obtain ⟨j, hj, rfl⟩ := hts ha
      refine ⟨⟨cf _, hcf _ ha⟩ * Subalgebra.inclusion hEE' j, ?_, ?_⟩
      · simp only [Subalgebra.coe_mul, smul_eq_mul]
        rfl
      · exact Ideal.mul_mem_left _ _ (hz hj)
    choose x hx hx' using key
    apply 𝔮'.isPrime.ne_top
    rw [Ideal.eq_top_iff_one]
    have hone : (1 : E') = ∑ a ∈ t.attach, x a.1 a.2 := by
      apply Subtype.ext
      rw [OneMemClass.coe_one, AddSubmonoidClass.coe_finsetSum]
      simp_rw [hx]
      rw [Finset.sum_attach t (fun a => cf a • a), hsum]
    rw [hone]
    exact Ideal.sum_mem _ (fun a _ => hx' a.1 a.2)
  have hsurj' : Function.Surjective (PrimeSpectrum.comap (algebraMap E' (E' ⊗[R₀] Bq))) :=
    fun 𝔮' => mem_range_comap_of_comap_mem (Subalgebra.inclusion hEE') 𝔮' (hU' 𝔮')
  have : Module.FaithfullyFlat E' (E' ⊗[R₀] Bq) :=
    Module.FaithfullyFlat.of_comap_surjective hsurj'
  have htop : E' = ⊤ :=
    eq_top_of_faithfullyFlat_of_surjective E' (E' ⊗[R₀] Bq) (one_tmul_surjective Bq hgen E')
  rw [← htop]
  exact hE'fg

end Core

section Assembly

variable {R : Type*} {R₀ A B : Type*} [CommRing R] [CommRing R₀] [CommRing A] [CommRing B]
  [Algebra R R₀] [Algebra R A] [Algebra R B] [Algebra R₀ A] [Algebra A B]
  [IsScalarTower R R₀ A] [IsScalarTower R A B]

theorem map_span_range_lift {n : ℕ} (tk : Finset (MvPolynomial (Fin n) A))
    (g₀ : tk → MvPolynomial (Fin n) R₀)
    (hg₀ : ∀ g, MvPolynomial.map (algebraMap R₀ A) (g₀ g) = g) :
    (Ideal.span (Set.range g₀)).map (MvPolynomial.map (algebraMap R₀ A))
      = Ideal.span (↑tk : Set (MvPolynomial (Fin n) A)) := by
  rw [Ideal.map_span, ← Set.range_comp]
  congr 1
  ext g
  simp only [Set.mem_range, Function.comp_apply, Finset.mem_coe]
  constructor
  · rintro ⟨g', rfl⟩
    rw [hg₀]
    exact g'.2
  · intro hg
    exact ⟨⟨g, hg⟩, hg₀ ⟨g, hg⟩⟩

theorem finiteType_of_lifts [Module.FaithfullyFlat A B] [Algebra.FiniteType R R₀]
    {n : ℕ} (f : MvPolynomial (Fin n) A →ₐ[A] B) (hf : Function.Surjective f)
    (tk : Finset (MvPolynomial (Fin n) A))
    (htk : Ideal.span (↑tk : Set (MvPolynomial (Fin n) A)) = RingHom.ker f)
    (g₀ : tk → MvPolynomial (Fin n) R₀)
    (hg₀ : ∀ g, MvPolynomial.map (algebraMap R₀ A) (g₀ g) = g)
    (sB : Finset B) (hsB : Algebra.adjoin R (↑sB : Set B) = ⊤)
    (P₀ : sB → MvPolynomial (Fin n) R₀)
    (hP₀ : ∀ b, f (MvPolynomial.map (algebraMap R₀ A) (P₀ b)) = b) :
    Algebra.FiniteType R A := by
  classical
  let J₀ : Ideal (MvPolynomial (Fin n) R₀) := Ideal.span (Set.range g₀)
  have hJ : J₀.map (MvPolynomial.map (algebraMap R₀ A)) = RingHom.ker f := by
    rw [← htk]
    exact map_span_range_lift tk g₀ hg₀
  have hfp : Algebra.FinitePresentation R₀ (MvPolynomial (Fin n) R₀ ⧸ J₀) :=
    Algebra.FinitePresentation.quotient (Submodule.fg_span (Set.finite_range g₀))
  let Φ : A ⊗[R₀] (MvPolynomial (Fin n) R₀ ⧸ J₀) ≃ₐ[A] B := modelEquiv J₀ f hf hJ
  have hΦ : ∀ p : MvPolynomial (Fin n) R₀,
      Φ ((1 : A) ⊗ₜ Ideal.Quotient.mk J₀ p) = f (MvPolynomial.map (algebraMap R₀ A) p) :=
    modelEquiv_one_tmul_mk J₀ f hf hJ
  have : Module.FaithfullyFlat A (A ⊗[R₀] (MvPolynomial (Fin n) R₀ ⧸ J₀)) :=
    Module.FaithfullyFlat.of_linearEquiv (R := A) (M := B) Φ.toLinearEquiv
  have hgen : Function.Surjective (Algebra.TensorProduct.includeRight :
      (MvPolynomial (Fin n) R₀ ⧸ J₀) →ₐ[R₀] A ⊗[R₀] (MvPolynomial (Fin n) R₀ ⧸ J₀)) := by
    let S := (Algebra.TensorProduct.includeRight :
      (MvPolynomial (Fin n) R₀ ⧸ J₀) →ₐ[R₀] A ⊗[R₀] (MvPolynomial (Fin n) R₀ ⧸ J₀)).range
    have hall : ∀ y : B, Φ.symm y ∈ S := by
      intro y
      have hy : y ∈ Algebra.adjoin R (↑sB : Set B) := by rw [hsB]; exact Algebra.mem_top
      induction hy using Algebra.adjoin_induction with
      | mem b hb =>
        refine (AlgHom.mem_range _).mpr ⟨Ideal.Quotient.mk J₀ (P₀ ⟨b, hb⟩), ?_⟩
        apply Φ.injective
        rw [AlgEquiv.apply_symm_apply, Algebra.TensorProduct.includeRight_apply, hΦ, hP₀]
      | algebraMap r =>
        have h1 : Φ.symm (algebraMap R B r) = algebraMap R₀ A (algebraMap R R₀ r) ⊗ₜ 1 := by
          rw [IsScalarTower.algebraMap_apply R A B, AlgEquiv.commutes,
            Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
            ← IsScalarTower.algebraMap_apply R R₀ A]
        have h2 := S.algebraMap_mem (algebraMap R R₀ r)
        rw [Algebra.TensorProduct.algebraMap_apply] at h2
        rwa [h1]
      | add x y _ _ hx hy => rw [map_add]; exact S.add_mem hx hy
      | mul x y _ _ hx hy => rw [map_mul]; exact S.mul_mem hx hy
    intro z
    obtain ⟨b, hb⟩ := (AlgHom.mem_range _).mp (hall (Φ z))
    exact ⟨b, by rw [hb, AlgEquiv.symm_apply_apply]⟩
  have htop : (⊤ : Subalgebra R₀ A).FG :=
    fg_top_of_faithfullyFlat (MvPolynomial (Fin n) R₀ ⧸ J₀) hgen
  have : Algebra.FiniteType R₀ A := ⟨htop⟩
  exact Algebra.FiniteType.trans ‹Algebra.FiniteType R R₀› ‹Algebra.FiniteType R₀ A›

end Assembly

theorem finiteType_of_faithfullyFlat_of_finitePresentation
    (R : Type u) (A : Type v) (B : Type w) [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
    [Module.FaithfullyFlat A B] [Algebra.FinitePresentation A B] [Algebra.FiniteType R B] :
    Algebra.FiniteType R A := by
  classical
  obtain ⟨n, f, hf, hker⟩ := (‹Algebra.FinitePresentation A B›).out
  obtain ⟨tk, htk⟩ := hker
  obtain ⟨sB, hsB⟩ := (‹Algebra.FiniteType R B›).out
  obtain ⟨P, hP⟩ : ∃ P : B → MvPolynomial (Fin n) A, ∀ b, f (P b) = b :=
    ⟨fun b => (hf b).choose, fun b => (hf b).choose_spec⟩
  let c : Finset A := tk.biUnion MvPolynomial.coeffs ∪ sB.biUnion fun b => (P b).coeffs
  let R₀ : Subalgebra R A := Algebra.adjoin R (↑c : Set A)
  have : Algebra.FiniteType R R₀ := ⟨(Subalgebra.fg_top R₀).mpr (Subalgebra.fg_adjoin_finset c)⟩
  have hck : ∀ g ∈ tk, (g.coeffs : Set A) ⊆ Set.range (algebraMap R₀ A) := by
    intro g hg a ha
    refine ⟨⟨a, Algebra.subset_adjoin ?_⟩, rfl⟩
    simp only [c, Finset.coe_union, Finset.coe_biUnion, Finset.mem_coe, Set.mem_union,
      Set.mem_iUnion]
    exact Or.inl ⟨g, hg, ha⟩
  have hcP : ∀ b ∈ sB, ((P b).coeffs : Set A) ⊆ Set.range (algebraMap R₀ A) := by
    intro b hb a ha
    refine ⟨⟨a, Algebra.subset_adjoin ?_⟩, rfl⟩
    simp only [c, Finset.coe_union, Finset.coe_biUnion, Finset.mem_coe, Set.mem_union,
      Set.mem_iUnion]
    exact Or.inr ⟨b, hb, ha⟩
  choose g₀ hg₀ using fun g : tk =>
    (MvPolynomial.mem_range_map_iff_coeffs_subset).mpr (hck g g.2)
  choose P₀ hP₀ using fun b : sB =>
    (MvPolynomial.mem_range_map_iff_coeffs_subset).mpr (hcP b b.2)
  exact finiteType_of_lifts (R := R) (R₀ := R₀) f hf tk htk g₀ hg₀ sB hsB P₀
    (fun b => by rw [hP₀, hP])

end FaithfullyFlatFiniteType

end

theorem Algebra.FiniteType.of_faithfullyFlat_of_finitePresentation
    (R : Type u) (A : Type v) (B : Type w) [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
    [Module.FaithfullyFlat A B] [Algebra.FinitePresentation A B] [Algebra.FiniteType R B] :
    Algebra.FiniteType R A :=
  FaithfullyFlatFiniteType.finiteType_of_faithfullyFlat_of_finitePresentation R A B

end Src_DotTwoNeronPort135

section Src_DotTwoNeronPort247

section ProofImplementation

namespace AlgebraicCurves.Cohomology.Cech.Proofs.ProjSpaceCech_GradedModule_nonempty_HEquiv_pi
open ProjSpaceCech

universe u

noncomputable section

open Finset Function MvPolynomial

namespace ProjSpaceCech

section PiHelpers

variable {R : Type u} [CommRing R]

namespace GradedModule
open GradedModule
end GradedModule
open scoped GradedModule in

def GradedModule.piComm {α : Type*} {β : Type*} (M : α → β → Type*)
    [∀ a b, AddCommMonoid (M a b)] [∀ a b, Module R (M a b)] :
    (∀ a, ∀ b, M a b) ≃ₗ[R] (∀ b, ∀ a, M a b) where
  toFun f b a := f a b
  invFun g a b := g b a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

open scoped GradedModule in
theorem GradedModule.piComm_apply {α : Type*} {β : Type*} (M : α → β → Type*)
    [∀ a b, AddCommMonoid (M a b)] [∀ a b, Module R (M a b)]
    (f : ∀ a, ∀ b, M a b) (b : β) (a : α) :
    GradedModule.piComm (R := R) M f b a = f a b := by
  rfl

open scoped GradedModule in

def GradedModule.piSubmodEquiv {ι : Type*} {M : ι → Type*}
    [∀ k, AddCommMonoid (M k)] [∀ k, Module R (M k)] (p : ∀ k, Submodule R (M k)) :
    ↥(Submodule.pi Set.univ p) ≃ₗ[R] (∀ k, ↥(p k)) where
  toFun f k := ⟨f.1 k, f.2 k (Set.mem_univ k)⟩
  invFun g := ⟨fun k => (g k).1, fun k _ => (g k).2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

open scoped GradedModule in
theorem GradedModule.piSubmodEquiv_apply_coe {ι : Type*} {M : ι → Type*}
    [∀ k, AddCommMonoid (M k)] [∀ k, Module R (M k)] (p : ∀ k, Submodule R (M k))
    (f : ↥(Submodule.pi Set.univ p)) (k : ι) :
    ((GradedModule.piSubmodEquiv (R := R) p f k : M k)) = (f : ∀ k, M k) k := by
  rfl

end PiHelpers

section PiEquiv

variable {R : Type u} [CommRing R] {n : ℕ}
variable {ι : Type} [Fintype ι] (D : ι → GradedModule R n)

open scoped GradedModule in
theorem GradedModule.pi_monMul_apply (a : Fin (n + 1) → ℕ)
    (m : ∀ k, (D k).M) (k : ι) :
    GradedModule.monMul (GradedModule.pi D) a m k = GradedModule.monMul (D k) a (m k) := by
  suffices h : ∀ (s : Finset (Fin (n + 1))) (hc : _) (hc' : _),
      (s.noncommProd (fun j => (GradedModule.pi D).xMul j ^ a j) hc) m k
        = (s.noncommProd (fun j => (D k).xMul j ^ a j) hc') (m k) from h Finset.univ _ _
  intro s
  induction s using Finset.induction with
  | empty => intro _ _; erw [Finset.noncommProd_empty, Finset.noncommProd_empty]; rfl
  | insert j s hj ih =>
    intro hc hc'
    erw [Finset.noncommProd_insert_of_notMem _ _ _ _ hj,
      Finset.noncommProd_insert_of_notMem _ _ _ _ hj, mul_apply_eq_comp, mul_apply_eq_comp]
    have hih := ih (hc.mono (fun _ hi => Finset.mem_insert_of_mem hi))
      (hc'.mono (fun _ hi => Finset.mem_insert_of_mem hi))
    induction a j with
    | zero => simpa using hih
    | succ p ihp =>
      erw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
      exact congrArg ((D k).xMul j) ihp

open scoped GradedModule in

def GradedModule.secPiProj (I : Finset (Fin (n + 1))) (k : ι) :
    GradedModule.sec (GradedModule.pi D) I →ₗ[R] GradedModule.sec (D k) I where
  toFun := Quotient.map
    (fun x => ⟨x.denExp, x.hden, x.num k, x.hnum k (Set.mem_univ k)⟩)
    (fun _ _ ⟨c, hc, heq⟩ => ⟨c, hc, by
      have h1 := congrFun heq k
      erw [GradedModule.pi_monMul_apply, GradedModule.pi_monMul_apply] at h1
      exact h1⟩)
  map_add' := by
    rintro ⟨x⟩ ⟨y⟩
    refine (GradedModule.sec_mk_eq _ I).mpr ⟨0, fun _ _ => rfl, ?_⟩
    have hnum : ((GradedModule.monMul (GradedModule.pi D) y.denExp) x.num
            + (GradedModule.monMul (GradedModule.pi D) x.denExp) y.num) k
          = (GradedModule.monMul (D k) y.denExp) (x.num k)
            + (GradedModule.monMul (D k) x.denExp) (y.num k) := by
      change (_ : (D k).M) + _ = _
      erw [GradedModule.pi_monMul_apply, GradedModule.pi_monMul_apply]
    simp only [zero_add, hnum, map_add]
  map_smul' := by
    rintro r ⟨x⟩
    refine (GradedModule.sec_mk_eq _ I).mpr ⟨0, fun _ _ => rfl, ?_⟩
    have hnum : (r • x.num) k = r • (x.num k : (D k).M) := rfl
    simp only [zero_add, hnum, map_smul, RingHom.id_apply]

open scoped GradedModule in

def GradedModule.secPiFwd (I : Finset (Fin (n + 1))) :
    GradedModule.sec (GradedModule.pi D) I
      →ₗ[R] (∀ k, GradedModule.sec (D k) I) :=
  LinearMap.pi (GradedModule.secPiProj D I)

open scoped GradedModule in
theorem GradedModule.secPiFwd_incl {I J : Finset (Fin (n + 1))} (hIJ : I ⊆ J) :
    (LinearMap.pi (fun k => (GradedModule.secIncl (D k) hIJ).comp (LinearMap.proj k))).comp
        (GradedModule.secPiFwd D I)
      = (GradedModule.secPiFwd D J).comp
          (GradedModule.secIncl (GradedModule.pi D) hIJ) := by
  refine LinearMap.ext fun z => funext fun k => ?_
  obtain ⟨x⟩ := z; rfl

open scoped GradedModule in
theorem GradedModule.secPiFwd_injective (I : Finset (Fin (n + 1))) :
    Function.Injective (GradedModule.secPiFwd D I) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro z hz
  obtain ⟨x⟩ := z
  have hk : ∀ k, ∃ (c : Fin (n + 1) → ℕ),
      (∀ j ∉ I, c j = 0) ∧ GradedModule.monMul (D k) c (x.num k) = 0 := by
    intro k
    have hzk := congrFun hz k
    simp only [GradedModule.secPiFwd, Pi.zero_apply] at hzk
    have hrel := (GradedModule.sec_mk_eq (D k) I).mp hzk
    obtain ⟨c, hc, heq⟩ := hrel
    exact ⟨c, hc, by simpa using heq⟩
  classical
  choose c hc hcz using hk
  refine (GradedModule.sec_mk_eq _ I).mpr ⟨∑ k, c k, ?_, ?_⟩
  · intro j hj; simp only [Finset.sum_apply]
    exact Finset.sum_eq_zero fun k _ => hc k j hj
  · simp only [add_zero, map_zero]
    funext k
    erw [GradedModule.pi_monMul_apply]
    change (GradedModule.monMul (D k) (∑ k', c k')) (x.num k) = 0
    have heq : (∑ k', c k') = (∑ k' ∈ Finset.univ.erase k, c k') + c k := by
      ext j; simp only [Pi.add_apply, Finset.sum_apply]
      exact (Finset.sum_erase_add _ _ (Finset.mem_univ k)).symm
    rw [heq, GradedModule.monMul_add_apply, hcz, map_zero]

open scoped GradedModule in
theorem GradedModule.secPiFwd_surjective (I : Finset (Fin (n + 1))) :
    Function.Surjective (GradedModule.secPiFwd D I) := by
  intro z
  classical
  have hk : ∀ k, ∃ x : GradedModule.Frac (D k) I, z k = GradedModule.sec.mk (D k) I x :=
    fun k => Quotient.exists_rep (z k) |>.imp fun x hx => hx.symm
  choose x hx using hk
  set a : Fin (n + 1) → ℕ := ∑ k, (x k).denExp with ha_def
  have haI : ∀ j ∉ I, a j = 0 := fun j hj => by
    simp only [ha_def, Finset.sum_apply]
    exact Finset.sum_eq_zero fun k _ => (x k).hden j hj
  have hax : ∀ k, ∃ (c : Fin (n + 1) → ℕ), (∀ j ∉ I, c j = 0) ∧ c + (x k).denExp = a := by
    intro k
    refine ⟨∑ k' ∈ Finset.univ.erase k, (x k').denExp, fun j hj => ?_, ?_⟩
    · simp only [Finset.sum_apply]
      exact Finset.sum_eq_zero fun k' _ => (x k').hden j hj
    · ext j; simp only [Pi.add_apply, Finset.sum_apply, ha_def]
      exact Finset.sum_erase_add _ _ (Finset.mem_univ k)
  choose c hc hca using hax
  refine ⟨GradedModule.sec.mk _ I ⟨a, haI,
    fun k => GradedModule.monMul (D k) (c k) ((x k).num), fun k _ => ?_⟩, ?_⟩
  · have h := GradedModule.monMul_mem_grade (D k) (c k) _ (x k).num (x k).hnum
    have hgrade : (∑ j, (a j : ℤ))
        = (∑ j, ((x k).denExp j : ℤ)) + (∑ j, ((c k) j : ℤ)) := by
      have hsum := congrArg (fun f => ∑ j, (f j : ℤ)) (hca k).symm
      simp only [Pi.add_apply, Nat.cast_add, Finset.sum_add_distrib] at hsum
      linarith
    rwa [← hgrade] at h
  · funext k
    simp only [GradedModule.secPiFwd, GradedModule.secPiProj, LinearMap.pi_apply,
      LinearMap.coe_mk, hx]
    refine ((GradedModule.sec_mk_eq (D k) I).mpr ⟨0, fun _ _ => rfl, ?_⟩)
    change GradedModule.monMul (D k) (0 + (x k).denExp)
        (GradedModule.monMul (D k) (c k) ((x k).num))
      = GradedModule.monMul (D k) (0 + a) ((x k).num)
    rw [zero_add, zero_add, ← GradedModule.monMul_add_apply, add_comm, hca k]

open scoped GradedModule in

def GradedModule.secPiEquiv (I : Finset (Fin (n + 1))) :
    GradedModule.sec (GradedModule.pi D) I ≃ₗ[R] (∀ k, GradedModule.sec (D k) I) :=
  LinearEquiv.ofBijective (GradedModule.secPiFwd D I)
    ⟨GradedModule.secPiFwd_injective D I, GradedModule.secPiFwd_surjective D I⟩

open scoped GradedModule in

def GradedModule.cochainPiEquiv (i : ℕ) :
    GradedModule.cochain (GradedModule.pi D) i
      ≃ₗ[R] (∀ k, GradedModule.cochain (D k) i) :=
  (LinearEquiv.piCongrRight fun s => GradedModule.secPiEquiv D (Idx.img n s)).trans
    (GradedModule.piComm (R := R) _)

open scoped GradedModule in
theorem GradedModule.cochainPiEquiv_apply (i : ℕ)
    (f : GradedModule.cochain (GradedModule.pi D) i)
    (k : ι) (s : Idx n i) :
    GradedModule.cochainPiEquiv D i f k s
      = GradedModule.secPiFwd D (Idx.img n s) (f s) k := by
  rfl

open scoped GradedModule in

def GradedModule.piAltd (i : ℕ) :
    (∀ k, GradedModule.cochain (D k) i) →ₗ[R] (∀ k, GradedModule.cochain (D k) (i + 1)) :=
  LinearMap.pi fun k => (GradedModule.d (D k) i).comp (LinearMap.proj k)

open scoped GradedModule in
theorem GradedModule.cochainPiEquiv_comm (i : ℕ) :
    (GradedModule.piAltd D i).comp (GradedModule.cochainPiEquiv D i).toLinearMap
      = (GradedModule.cochainPiEquiv D (i + 1)).toLinearMap.comp
          (GradedModule.d (GradedModule.pi D) i) := by
  refine LinearMap.ext fun f => funext fun k => funext fun s => ?_
  simp only [LinearMap.comp_apply, GradedModule.piAltd, LinearMap.pi_apply, LinearMap.proj_apply,
    LinearEquiv.coe_toLinearMap, GradedModule.cochainPiEquiv_apply,
    GradedModule.d_apply, map_sum, map_smul,
    GradedModule.secPiFwd, GradedModule.faceRes]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact congrArg (((-1 : R) ^ (j : ℕ)) • ·)
    (congrFun (LinearMap.congr_fun
      (GradedModule.secPiFwd_incl D (Idx.img_face_subset n s j))
      (f (Idx.face n s j))) k)

open scoped GradedModule in
theorem GradedModule.cochainPiEquiv_ker (i : ℕ) :
    (LinearMap.ker (GradedModule.d (GradedModule.pi D) i)).map
        (GradedModule.cochainPiEquiv D i).toLinearMap
      = LinearMap.ker (GradedModule.piAltd D i) := by
  have hcomm := GradedModule.cochainPiEquiv_comm D i
  have hcomap : (LinearMap.ker (GradedModule.piAltd D i)).comap
      (GradedModule.cochainPiEquiv D i).toLinearMap
        = LinearMap.ker (GradedModule.d (GradedModule.pi D) i) := by
    rw [← LinearMap.ker_comp, hcomm, LinearMap.ker_comp, LinearEquiv.ker, Submodule.comap_bot]
  rw [← hcomap, Submodule.map_comap_eq_of_surjective
    (GradedModule.cochainPiEquiv D i).surjective]

open scoped GradedModule in
theorem GradedModule.cochainPiEquiv_range (i : ℕ) :
    (LinearMap.range (GradedModule.d (GradedModule.pi D) i)).map
        (GradedModule.cochainPiEquiv D (i + 1)).toLinearMap
      = LinearMap.range (GradedModule.piAltd D i) := by
  rw [LinearMap.range_eq_map, ← Submodule.map_comp,
    ← GradedModule.cochainPiEquiv_comm D i, Submodule.map_comp, Submodule.map_top,
    LinearEquiv.range, Submodule.map_top]

open scoped GradedModule in
omit [Fintype ι] in
theorem GradedModule.ker_piAltd (i : ℕ) :
    LinearMap.ker (GradedModule.piAltd D i)
      = Submodule.pi Set.univ (fun k => LinearMap.ker (GradedModule.d (D k) i)) := by
  ext f
  simp only [LinearMap.mem_ker, GradedModule.piAltd, LinearMap.pi_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, Submodule.mem_pi, Set.mem_univ, forall_true_left, funext_iff,
    Pi.zero_apply]

open scoped GradedModule in
omit [Fintype ι] in
theorem GradedModule.range_piAltd (i : ℕ) :
    LinearMap.range (GradedModule.piAltd D i)
      = Submodule.pi Set.univ (fun k => LinearMap.range (GradedModule.d (D k) i)) := by
  refine le_antisymm ?_ ?_
  · rintro g ⟨f, rfl⟩ k _; exact ⟨f k, rfl⟩
  · intro g hg
    classical
    have hk : ∀ k, ∃ f, GradedModule.d (D k) i f = g k :=
      fun k => hg k (Set.mem_univ k)
    choose f hf using hk
    exact ⟨f, funext hf⟩

open scoped GradedModule in

def GradedModule.kerPiEquiv (i : ℕ) :
    ↥(LinearMap.ker (GradedModule.d (GradedModule.pi D) i))
      ≃ₗ[R] (∀ k, ↥(LinearMap.ker (GradedModule.d (D k) i))) :=
  (((GradedModule.cochainPiEquiv D i).submoduleMap _).trans
    (LinearEquiv.ofEq _ _
      ((GradedModule.cochainPiEquiv_ker D i).trans (GradedModule.ker_piAltd D i)))).trans
    (GradedModule.piSubmodEquiv (R := R) _)

open scoped GradedModule in
theorem GradedModule.kerPiEquiv_apply_coe (i : ℕ)
    (x : ↥(LinearMap.ker (GradedModule.d (GradedModule.pi D) i))) (k : ι) :
    (GradedModule.kerPiEquiv D i x k).1
      = GradedModule.cochainPiEquiv D i x.1 k := by
  have hstep := LinearEquiv.coe_ofEq_apply (M := ∀ k, GradedModule.cochain (D k) i)
    ((GradedModule.cochainPiEquiv_ker D i).trans (GradedModule.ker_piAltd D i))
    (((GradedModule.cochainPiEquiv D i).submoduleMap
      (LinearMap.ker (GradedModule.d (GradedModule.pi D) i))) x)
  simp only [GradedModule.kerPiEquiv, LinearEquiv.trans_apply]
  calc (GradedModule.piSubmodEquiv (R := R)
          (fun k => LinearMap.ker (GradedModule.d (D k) i)) _ k).1
      = (((LinearEquiv.ofEq _ _ _)
          (((GradedModule.cochainPiEquiv D i).submoduleMap _) x)
            : ↥(Submodule.pi Set.univ _)).1 : ∀ k, GradedModule.cochain (D k) i) k := rfl
    _ = (((GradedModule.cochainPiEquiv D i).submoduleMap _) x
            : ∀ k, GradedModule.cochain (D k) i) k := by rw [hstep]
    _ = GradedModule.cochainPiEquiv D i x.1 k := by
          rw [LinearEquiv.submoduleMap_apply]

open scoped GradedModule in
theorem GradedModule.kerPiEquiv_comap_range (j : ℕ) :
    Submodule.map (GradedModule.kerPiEquiv D (j + 1)).toLinearMap
        ((LinearMap.range (GradedModule.d (GradedModule.pi D) j)).comap
          (LinearMap.ker (GradedModule.d (GradedModule.pi D) (j + 1))).subtype)
      = Submodule.pi Set.univ (fun k =>
          (LinearMap.range (GradedModule.d (D k) j)).comap
            (LinearMap.ker (GradedModule.d (D k) (j + 1))).subtype) := by
  have hmain : ∀ (y : GradedModule.cochain (GradedModule.pi D) (j + 1)),
      y ∈ LinearMap.range (GradedModule.d (GradedModule.pi D) j)
        ↔ ∀ k, GradedModule.cochainPiEquiv D (j + 1) y k
            ∈ LinearMap.range (GradedModule.d (D k) j) := by
    intro y
    have hstep : (∀ k, GradedModule.cochainPiEquiv D (j + 1) y k
        ∈ LinearMap.range (GradedModule.d (D k) j))
          ↔ GradedModule.cochainPiEquiv D (j + 1) y
              ∈ LinearMap.range (GradedModule.piAltd D j) := by
      rw [GradedModule.range_piAltd]
      exact ⟨fun h k _ => h k, fun h k => h k (Set.mem_univ k)⟩
    rw [hstep, ← GradedModule.cochainPiEquiv_range D j, Submodule.mem_map_equiv,
      LinearEquiv.symm_apply_apply]
  refine le_antisymm ?_ ?_
  · rw [Submodule.map_le_iff_le_comap]
    rintro ⟨y, hy⟩ hyr
    simp only [Submodule.mem_comap, Submodule.coe_subtype] at hyr
    simp only [Submodule.mem_comap, LinearEquiv.coe_coe, Submodule.mem_pi, Set.mem_univ,
      forall_true_left]
    intro k
    change (GradedModule.kerPiEquiv D (j + 1) ⟨y, hy⟩ k).1
      ∈ LinearMap.range (GradedModule.d (D k) j)
    rw [GradedModule.kerPiEquiv_apply_coe]
    exact (hmain y).mp hyr k
  · intro z hz
    obtain ⟨⟨y, hy⟩, hyz⟩ := (GradedModule.kerPiEquiv D (j + 1)).surjective z
    refine ⟨⟨y, hy⟩, ?_, hyz⟩
    change y ∈ LinearMap.range (GradedModule.d (GradedModule.pi D) j)
    refine (hmain y).mpr fun k => ?_
    rw [← GradedModule.kerPiEquiv_apply_coe D (j + 1) ⟨y, hy⟩ k]
    have hzk := hz k (Set.mem_univ k)
    rw [← hyz] at hzk
    simp only at hzk
    exact hzk

open scoped GradedModule in

def GradedModule.HPiEquiv (i : ℕ) :
    GradedModule.H (GradedModule.pi D) i ≃ₗ[R] (∀ k, GradedModule.H (D k) i) := by
  classical
  rcases i with _ | j
  · exact GradedModule.kerPiEquiv D 0
  · exact (Submodule.Quotient.equiv _ _ (GradedModule.kerPiEquiv D (j + 1))
        (GradedModule.kerPiEquiv_comap_range D j)).trans
      (Submodule.quotientPi (R := R)
        (fun k => (LinearMap.range (GradedModule.d (D k) j)).comap
          (LinearMap.ker (GradedModule.d (D k) (j + 1))).subtype))

end PiEquiv

end ProjSpaceCech

end
end ProjSpaceCech_GradedModule_nonempty_HEquiv_pi
end Proofs
end Cech
end Cohomology
end AlgebraicCurves
noncomputable section
open AlgebraicCurves AlgebraicCurves.Cohomology AlgebraicCurves.Cohomology.Cech AlgebraicCurves.Cohomology.Cech.Proofs AlgebraicCurves.Cohomology.Cech.Proofs.ProjSpaceCech_GradedModule_nonempty_HEquiv_pi
universe u
open Finset Function MvPolynomial
theorem ProjSpaceCech.GradedModule.nonempty_HEquiv_pi {R : Type u} [CommRing R] {n : ℕ} {ι
    : Type} [Fintype ι] (D : ι → ProjSpaceCech.GradedModule R n) (i : ℕ) :
    Nonempty (ProjSpaceCech.GradedModule.H (ProjSpaceCech.GradedModule.pi D) i ≃ₗ[R] (∀ k,
      ProjSpaceCech.GradedModule.H (D k) i)) :=
  ⟨ProjSpaceCech.GradedModule.HPiEquiv D i⟩
end
end ProofImplementation

end Src_DotTwoNeronPort247

section Src_DotTwoNeronPort249

section ProofImplementation

namespace AlgebraicCurves.Cohomology.Cech.Proofs.ProjSpaceCech_GradedModule_nonempty_HEquiv_FD
open ProjSpaceCech

universe u

noncomputable section

open Finset Function MvPolynomial

namespace ProjSpaceCech

section Bridge

variable {R : Type u} [CommRing R] {n : ℕ}
variable (d₀ : ℤ)

namespace GradedModule
open GradedModule
end GradedModule
open scoped GradedModule in
theorem GradedModule.toNat_sub_neg_toNat (b : ℤ) :
    ((b.toNat : ℤ) - ((-b).toNat : ℤ)) = b := by
  omega

open scoped GradedModule in

def GradedModule.Xprod (e : Fin (n + 1) → ℕ) : MvPolynomial (Fin (n + 1)) R :=
  ∏ j, X j ^ e j

open scoped GradedModule in
theorem GradedModule.Xprod_mem_freeGrade (e : Fin (n + 1) → ℕ) {d : ℤ}
    (hd : d = ∑ j, (e j : ℤ)) :
    (GradedModule.Xprod (R := R) e) ∈ GradedModule.freeGrade R n d := by
  rw [hd]; exact GradedModule.prod_X_pow_mem_freeGrade e

open scoped GradedModule in

def GradedModule.twistFrac {I : Finset (Fin (n + 1))}
    (b : Twist.Mon n d₀ I) : GradedModule.Frac (GradedModule.FD R n d₀) I where
  denExp j := (- b.1 j).toNat
  hden j hj := by
    have hbj : 0 ≤ b.1 j := by
      by_contra h; exact hj (b.2.2 ((Twist.mem_negSupp n).mpr (not_le.mp h)))
    omega
  num := GradedModule.Xprod (R := R) (fun j => (b.1 j).toNat)
  hnum := by
    refine GradedModule.Xprod_mem_freeGrade _ ?_
    have hb := b.2.1
    have hsum : ∑ j, (((b.1 j).toNat : ℤ) - (((- b.1 j).toNat : ℤ))) = d₀ := by
      simp_rw [GradedModule.toNat_sub_neg_toNat]; exact hb
    rw [Finset.sum_sub_distrib] at hsum
    linarith

open scoped GradedModule in

def GradedModule.twistToGradSec (I : Finset (Fin (n + 1))) :
    Twist.Sec R n d₀ I →ₗ[R] GradedModule.sec (GradedModule.FD R n d₀) I :=
  Finsupp.linearCombination R
    (fun b => GradedModule.sec.mk _ I (GradedModule.twistFrac d₀ b))

open scoped GradedModule in
theorem GradedModule.twistToGradSec_single (I : Finset (Fin (n + 1)))
    (b : Twist.Mon n d₀ I) (r : R) :
    GradedModule.twistToGradSec d₀ I (Finsupp.single b r)
      = r • GradedModule.sec.mk _ I (GradedModule.twistFrac d₀ b) := by
  simp [GradedModule.twistToGradSec, Finsupp.linearCombination_single]

open scoped GradedModule in
theorem GradedModule.twistToGradSec_incl {I J : Finset (Fin (n + 1))} (hIJ : I ⊆ J) :
    (GradedModule.secIncl (GradedModule.FD R n d₀) hIJ).comp
        (GradedModule.twistToGradSec d₀ I)
      = (GradedModule.twistToGradSec d₀ J).comp
          (Finsupp.lmapDomain R R (Twist.Mon.incl n d₀ hIJ)) := by
  refine Finsupp.lhom_ext fun b r => ?_
  simp only [LinearMap.comp_apply, GradedModule.twistToGradSec_single, map_smul,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  refine congrArg (r • ·) ?_
  rw [GradedModule.secIncl_mk]
  rfl

open scoped GradedModule in
theorem GradedModule.sec_mk_enlarge (I : Finset (Fin (n + 1)))
    (x : GradedModule.Frac (GradedModule.FD R n d₀) I) (c : Fin (n + 1) → ℕ)
    (hc : ∀ j ∉ I, c j = 0) :
    GradedModule.sec.mk _ I x
      = GradedModule.sec.mk _ I
          ⟨c + x.denExp, GradedModule.Frac.supp_add I hc x.hden,
            GradedModule.monMul _ c x.num, by
              have h := GradedModule.monMul_mem_grade (GradedModule.FD R n d₀) c _ x.num x.hnum
              convert h using 2
              simp only [Pi.add_apply, Nat.cast_add, Finset.sum_add_distrib]; ring⟩ := by
  refine (GradedModule.sec_mk_eq _ I).mpr ⟨0, fun _ _ => rfl, ?_⟩
  simp only [zero_add, ← GradedModule.monMul_add_apply]
  exact GradedModule.monMul_congr _ (fun j => by simp [add_comm]) _

open scoped GradedModule in
theorem GradedModule.FD_monMul_apply (c : Fin (n + 1) → ℕ)
    (p : MvPolynomial (Fin (n + 1)) R) :
    GradedModule.monMul (GradedModule.FD R n d₀) c p
      = (∏ j, X j ^ c j) * p := by
  exact GradedModule.free_monMul_apply c p

open scoped GradedModule in
theorem GradedModule.Xprod_mul (c e : Fin (n + 1) → ℕ) :
    (GradedModule.Xprod (R := R) c) * (GradedModule.Xprod e)
      = GradedModule.Xprod (c + e) := by
  unfold GradedModule.Xprod
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun j _ => (pow_add _ _ _).symm)

open scoped GradedModule in
theorem GradedModule.coeff_Xprod (e : Fin (n + 1) → ℕ) (s : Fin (n + 1) →₀ ℕ) :
    (GradedModule.Xprod (R := R) e).coeff s
      = if s = ∑ j, Finsupp.single j (e j) then 1 else 0 := by
  unfold GradedModule.Xprod
  rw [show (∏ j, (X j : MvPolynomial (Fin (n+1)) R) ^ e j)
      = MvPolynomial.monomial (∑ j, Finsupp.single j (e j)) 1 from by
    rw [MvPolynomial.monomial_sum_one]
    exact Finset.prod_congr rfl fun j _ => MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.coeff_monomial]
  simp only [eq_comm]

open scoped GradedModule in
theorem GradedModule.sec_mk_Xprod_eq_twistFrac (I : Finset (Fin (n + 1)))
    (a e : Fin (n + 1) → ℕ) (ha : ∀ j ∉ I, a j = 0)
    (hdeg : (GradedModule.Xprod (R := R) e) ∈ (GradedModule.FD R n d₀).grade (∑ j, (a j : ℤ)))
    (b : Twist.Mon n d₀ I) (hb : ∀ j, b.1 j = (e j : ℤ) - (a j : ℤ)) :
    GradedModule.sec.mk (GradedModule.FD R n d₀) I ⟨a, ha, GradedModule.Xprod e, hdeg⟩
      = GradedModule.sec.mk _ I (GradedModule.twistFrac d₀ b) := by
  refine (GradedModule.sec_mk_eq _ I).mpr ⟨0, fun _ _ => rfl, ?_⟩
  have key : (GradedModule.Xprod (R := R) (fun j => (- b.1 j).toNat)) * GradedModule.Xprod e
      = (GradedModule.Xprod (R := R) a) * GradedModule.Xprod (fun j => (b.1 j).toNat) := by
    rw [GradedModule.Xprod_mul, GradedModule.Xprod_mul]
    congr 1; ext j; simp only [Pi.add_apply, hb]; omega
  simp only [zero_add, GradedModule.FD_monMul_apply, GradedModule.twistFrac]
  exact key

open scoped GradedModule in
theorem GradedModule.secMkAt_FD_injective (I : Finset (Fin (n + 1)))
    (a : Fin (n + 1) → ℕ) (ha : ∀ j ∉ I, a j = 0) :
    Function.Injective (GradedModule.secMkAt (GradedModule.FD R n d₀) I a ha) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  rintro ⟨p, hp⟩ hker
  refine Subtype.ext ?_
  simp only [GradedModule.secMkAt, LinearMap.mem_ker, LinearMap.coe_mk, AddHom.coe_mk] at hker
  have hrel := (GradedModule.sec_mk_eq _ I).mp hker
  obtain ⟨c, _hc, heq⟩ := hrel
  simp only [map_zero] at heq
  have := GradedModule.free_monMul_injective (R := R) (n := n) (c + 0)
    (heq.trans (map_zero _).symm)
  exact this

open scoped GradedModule in
theorem GradedModule.twistToGradSec_injective (I : Finset (Fin (n + 1))) :
    Function.Injective (GradedModule.twistToGradSec (R := R) (n := n) d₀ I) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro f hf
  classical
  set a₀ : Fin (n + 1) → ℕ := fun j => f.support.sup (fun b => (- b.1 j).toNat) with ha₀_def
  have ha₀I : ∀ j ∉ I, a₀ j = 0 := by
    intro j hj
    exact Nat.le_zero.mp (Finset.sup_le fun b _ =>
      Nat.le_zero.mpr ((GradedModule.twistFrac (R := R) d₀ b).hden j hj))
  have ha₀b_nn : ∀ b ∈ f.support, ∀ j, (0:ℤ) ≤ (a₀ j : ℤ) + b.1 j := by
    intro b hb j
    have hle : (- b.1 j).toNat ≤ a₀ j := Finset.le_sup (f := fun b => (- b.1 j).toNat) hb
    omega
  have habdeg : ∀ b ∈ f.support, (∑ j, (a₀ j : ℤ)) + d₀
      = ∑ j, (((a₀ j : ℤ) + b.1 j).toNat : ℤ) := by
    intro b hb
    have hsb := b.2.1
    calc (∑ j, (a₀ j : ℤ)) + d₀ = ∑ j, ((a₀ j : ℤ) + b.1 j) := by
          rw [Finset.sum_add_distrib, hsb]
      _ = ∑ j, (((a₀ j : ℤ) + b.1 j).toNat : ℤ) :=
          Finset.sum_congr rfl fun j _ => (Int.toNat_of_nonneg (ha₀b_nn b hb j)).symm
  have hXpm : ∀ b ∈ f.support,
      (GradedModule.Xprod (R := R) (fun j => ((a₀ j : ℤ) + b.1 j).toNat))
        ∈ (GradedModule.FD R n d₀).grade (∑ j, (a₀ j : ℤ)) :=
    fun b hb => GradedModule.Xprod_mem_freeGrade _ (habdeg b hb)
  have hrew : ∀ b (hb : b ∈ f.support),
      GradedModule.sec.mk _ I (GradedModule.twistFrac d₀ b)
        = GradedModule.secMkAt (GradedModule.FD R n d₀) I a₀ ha₀I
            ⟨GradedModule.Xprod (fun j => ((a₀ j : ℤ) + b.1 j).toNat), hXpm b hb⟩ := by
    intro b hb
    refine (GradedModule.sec_mk_Xprod_eq_twistFrac d₀ I a₀ _ ha₀I (hXpm b hb) b
      (fun j => ?_)).symm
    rw [Int.toNat_of_nonneg (ha₀b_nn b hb j)]; ring
  simp only [LinearMap.mem_ker, GradedModule.twistToGradSec,
    Finsupp.linearCombination_apply, Finsupp.sum] at hf
  rw [← Finset.sum_attach] at hf
  have hf' : GradedModule.secMkAt (GradedModule.FD R n d₀) I a₀ ha₀I
      (∑ e ∈ f.support.attach, f e.1 •
        ⟨GradedModule.Xprod (fun j => ((a₀ j : ℤ) + e.1.1 j).toNat), hXpm e.1 e.2⟩) = 0 := by
    rw [map_sum]; simp_rw [LinearMap.map_smul]
    rw [← hf]; exact Finset.sum_congr rfl fun e _ => congrArg (f e.1 • ·) (hrew e.1 e.2).symm
  have hpz := GradedModule.secMkAt_FD_injective d₀ I a₀ ha₀I
    (hf'.trans (map_zero _).symm)
  rw [Subtype.ext_iff] at hpz
  simp only [Submodule.coe_sum, SetLike.val_smul, Submodule.coe_zero] at hpz
  change (∑ x ∈ f.support.attach, f x.1 •
    GradedModule.Xprod (R := R) (fun j => ((a₀ j : ℤ) + x.1.1 j).toNat))
      = (0 : MvPolynomial (Fin (n + 1)) R) at hpz
  have hcoeffs : ∀ s : Fin (n + 1) →₀ ℕ,
      ∑ e ∈ f.support.attach,
        f e.1 * (if s = ∑ j, Finsupp.single j ((a₀ j : ℤ) + e.1.1 j).toNat then (1:R) else 0)
          = 0 := by
    intro s
    have hc := congrArg (fun p : MvPolynomial (Fin (n + 1)) R => p.coeff s) hpz
    rw [AddMonoidAlgebra.coeff_zero, MvPolynomial.coeff_sum] at hc
    refine Eq.trans (Finset.sum_congr rfl fun e _ => ?_) hc
    rw [MvPolynomial.coeff_smul, GradedModule.coeff_Xprod, smul_eq_mul]
  ext b₀
  by_cases hb₀ : b₀ ∈ f.support
  · have hkey := hcoeffs (∑ j, Finsupp.single j ((a₀ j : ℤ) + b₀.1 j).toNat)
    rw [Finset.sum_eq_single (⟨b₀, hb₀⟩ : {x // x ∈ f.support})] at hkey
    · simpa using hkey
    · rintro ⟨b, hb⟩ _ hne
      rw [ite_eq_right, mul_zero]
      intro heq
      refine hne (Subtype.ext (Subtype.ext (funext fun j => ?_)))
      have hj := Finsupp.ext_iff.mp heq j
      simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true] at hj
      have hnn := ha₀b_nn b hb j; have hnn₀ := ha₀b_nn b₀ hb₀ j
      change b.1 j = b₀.1 j
      omega
    · intro hne; exact absurd (Finset.mem_attach _ _) hne
  · exact (Finsupp.notMem_support_iff.mp hb₀).trans rfl

open scoped GradedModule in
theorem GradedModule.twistToGradSec_surjective (I : Finset (Fin (n + 1))) :
    Function.Surjective (GradedModule.twistToGradSec (R := R) (n := n) d₀ I) := by
  rw [← LinearMap.range_eq_top, eq_top_iff]
  rintro z -
  obtain ⟨⟨a, ha, m, hm⟩⟩ := z
  change GradedModule.secMkAt (GradedModule.FD R n d₀) I a ha ⟨m, hm⟩
    ∈ LinearMap.range (GradedModule.twistToGradSec d₀ I)
  by_cases hsign : (0 : ℤ) ≤ (∑ j, (a j : ℤ)) + d₀
  · have hmh : m.IsHomogeneous (((∑ j, (a j : ℤ)) + d₀).toNat) :=
      (mem_homogeneousSubmodule _ _).mp ((GradedModule.freeGrade_of_nonneg R n hsign) ▸ hm)
    have hedeg : ∀ e ∈ m.support, (∑ j, (a j : ℤ)) + d₀ = ∑ j, (e j : ℤ) := by
      intro e he
      have hk : e.degree = ((∑ j, (a j : ℤ)) + d₀).toNat := by
        by_contra hne; exact (MvPolynomial.mem_support_iff.mp he) (hmh.coeff_eq_zero hne)
      calc (∑ j, (a j : ℤ)) + d₀ = ((((∑ j, (a j : ℤ)) + d₀).toNat : ℤ)) :=
            (Int.toNat_of_nonneg hsign).symm
        _ = (e.degree : ℤ) := by rw [hk]
        _ = ∑ j ∈ e.support, (e j : ℤ) := by rw [Finsupp.degree_apply, Nat.cast_sum]
        _ = ∑ j, (e j : ℤ) := Finset.sum_subset (Finset.subset_univ _)
              (fun j _ hj => by simp [Finsupp.notMem_support_iff.mp hj])
    have hXpm : ∀ e ∈ m.support,
        (GradedModule.Xprod (R := R) (fun j => e j))
          ∈ (GradedModule.FD R n d₀).grade (∑ j, (a j : ℤ)) :=
      fun e he => GradedModule.Xprod_mem_freeGrade _ (hedeg e he)
    have hmdecomp : (⟨m, hm⟩ : (GradedModule.FD R n d₀).grade (∑ j, (a j : ℤ)))
        = ∑ e ∈ m.support.attach,
            m.coeff e.1 • ⟨GradedModule.Xprod (fun j => e.1 j), hXpm e.1 e.2⟩ := by
      refine Subtype.ext ?_
      simp only [Submodule.coe_sum, SetLike.val_smul, GradedModule.Xprod]
      conv_lhs => rw [m.as_sum]
      rw [← Finset.sum_attach]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        MvPolynomial.C_mul']
      rfl
    rw [hmdecomp, map_sum]
    refine Submodule.sum_mem _ fun e _ => ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ ?_
    set b : Twist.Mon n d₀ I :=
      ⟨fun j => (e.1 j : ℤ) - (a j : ℤ), by
        rw [Finset.sum_sub_distrib, ← hedeg e.1 e.2]; ring, fun j hj => by
        rw [Twist.mem_negSupp] at hj
        by_contra hjI; have := ha j hjI; omega⟩
    refine ⟨Finsupp.single b 1, ?_⟩
    rw [GradedModule.twistToGradSec_single, one_smul]
    exact (GradedModule.sec_mk_Xprod_eq_twistFrac d₀ I a _ ha (hXpm e.1 e.2) b
      (fun j => rfl)).symm
  · have hm0 : m = 0 := by
      have : (GradedModule.FD R n d₀).grade (∑ j, (a j : ℤ)) = ⊥ := by
        change GradedModule.freeGrade R n _ = ⊥
        rw [GradedModule.freeGrade, ite_eq_right hsign]
      rw [this] at hm; exact hm
    rw [show (⟨m, hm⟩ : (GradedModule.FD R n d₀).grade _) = 0 from Subtype.ext hm0, map_zero]
    exact Submodule.zero_mem _

open scoped GradedModule in

def GradedModule.secTwistEquiv (I : Finset (Fin (n + 1))) :
    Twist.Sec R n d₀ I ≃ₗ[R] GradedModule.sec (GradedModule.FD R n d₀) I :=
  LinearEquiv.ofBijective (GradedModule.twistToGradSec d₀ I)
    ⟨GradedModule.twistToGradSec_injective d₀ I,
      GradedModule.twistToGradSec_surjective d₀ I⟩

open scoped GradedModule in

def GradedModule.cochainTwistEquiv (i : ℕ) :
    Twist.cochain R n d₀ i
      ≃ₗ[R] GradedModule.cochain (GradedModule.FD R n d₀) i :=
  LinearEquiv.piCongrRight (fun s => GradedModule.secTwistEquiv d₀ (Idx.img n s))

open scoped GradedModule in
theorem GradedModule.cochainTwistEquiv_comm (i : ℕ) :
    (GradedModule.d (GradedModule.FD R n d₀) i).comp
        (GradedModule.cochainTwistEquiv (R := R) (n := n) d₀ i).toLinearMap
      = (GradedModule.cochainTwistEquiv (R := R) (n := n) d₀ (i + 1)).toLinearMap.comp
          (Twist.d R n d₀ i) := by
  refine LinearMap.ext fun f => funext fun s => ?_
  simp only [LinearMap.comp_apply, GradedModule.d_apply, Twist.d_apply,
    GradedModule.cochainTwistEquiv, LinearEquiv.coe_toLinearMap,
    LinearEquiv.piCongrRight_apply, map_sum, map_zsmul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Int.cast_smul_eq_zsmul R ((-1 : ℤ) ^ (j : ℕ)),
    show (((-1 : ℤ) ^ (j : ℕ) : ℤ) : R) = (-1 : R) ^ (j : ℕ) from by push_cast; ring]
  refine congrArg (((-1 : R) ^ (j : ℕ)) • ·) ?_
  simp only [GradedModule.faceRes, Twist.faceRes, GradedModule.secTwistEquiv]
  exact LinearMap.congr_fun
    (GradedModule.twistToGradSec_incl d₀ (Idx.img_face_subset n s j))
    (f (Idx.face n s j))

open scoped GradedModule in
theorem GradedModule.cochainTwistEquiv_ker (k : ℕ) :
    (LinearMap.ker (Twist.d R n d₀ k)).map
        (GradedModule.cochainTwistEquiv (R := R) (n := n) d₀ k).toLinearMap
      = LinearMap.ker (GradedModule.d (GradedModule.FD R n d₀) k) := by
  have hcomm := GradedModule.cochainTwistEquiv_comm (R := R) (n := n) d₀ k
  have hcomap : (LinearMap.ker (GradedModule.d (GradedModule.FD R n d₀) k)).comap
      (GradedModule.cochainTwistEquiv (R := R) (n := n) d₀ k).toLinearMap
        = LinearMap.ker (Twist.d R n d₀ k) := by
    rw [← LinearMap.ker_comp, hcomm, LinearMap.ker_comp, LinearEquiv.ker, Submodule.comap_bot]
  rw [← hcomap, Submodule.map_comap_eq_of_surjective
    (GradedModule.cochainTwistEquiv d₀ k).surjective]

open scoped GradedModule in
theorem GradedModule.cochainTwistEquiv_range (k : ℕ) :
    (LinearMap.range (Twist.d R n d₀ k)).map
        (GradedModule.cochainTwistEquiv (R := R) (n := n) d₀ (k + 1)).toLinearMap
      = LinearMap.range (GradedModule.d (GradedModule.FD R n d₀) k) := by
  rw [LinearMap.range_eq_map, ← Submodule.map_comp,
    ← GradedModule.cochainTwistEquiv_comm, Submodule.map_comp, Submodule.map_top,
    LinearEquiv.range, Submodule.map_top]

open scoped GradedModule in

def GradedModule.HTwistEquiv (i : ℕ) :
    Twist.H R n d₀ i ≃ₗ[R] GradedModule.H (GradedModule.FD R n d₀) i := by
  rcases i with _ | j
  · exact ((GradedModule.cochainTwistEquiv d₀ 0).submoduleMap _).trans
      (LinearEquiv.ofEq _ _ (GradedModule.cochainTwistEquiv_ker d₀ 0))
  · set E := GradedModule.cochainTwistEquiv (R := R) (n := n) d₀ (j + 1)
    set Eker : LinearMap.ker (Twist.d R n d₀ (j + 1))
        ≃ₗ[R] LinearMap.ker (GradedModule.d (GradedModule.FD R n d₀) (j + 1)) :=
      (E.submoduleMap _).trans
        (LinearEquiv.ofEq _ _ (GradedModule.cochainTwistEquiv_ker d₀ (j + 1))) with hEker
    refine Submodule.Quotient.equiv _ _ Eker ?_
    have hEker_apply : ∀ y hy,
        ((Eker ⟨y, hy⟩ : _) : GradedModule.cochain (GradedModule.FD R n d₀) (j + 1)) = E y := by
      intro y hy
      simp only [hEker, LinearEquiv.trans_apply, LinearEquiv.submoduleMap_apply,
        LinearEquiv.coe_ofEq_apply]
    ext ⟨x, hx⟩
    simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype]
    constructor
    · rintro ⟨⟨y, hy⟩, hyr, hyx⟩
      have hxy : E y = x := (hEker_apply y hy).symm.trans (congrArg Subtype.val hyx)
      rw [← hxy, ← GradedModule.cochainTwistEquiv_range d₀ j]
      exact Submodule.mem_map_of_mem hyr
    · intro hxr
      rw [← GradedModule.cochainTwistEquiv_range (R := R) (n := n) d₀ j] at hxr
      obtain ⟨y, hyr, hyx⟩ := hxr
      have hyk : y ∈ LinearMap.ker (Twist.d R n d₀ (j + 1)) := by
        obtain ⟨z, hz⟩ := hyr
        exact LinearMap.mem_ker.mpr
          (hz ▸ LinearMap.congr_fun (Twist.d_sq R n d₀ j) z)
      exact ⟨⟨y, hyk⟩, hyr, Subtype.ext ((hEker_apply y hyk).trans hyx)⟩

end Bridge

end ProjSpaceCech

end
end ProjSpaceCech_GradedModule_nonempty_HEquiv_FD
end Proofs
end Cech
end Cohomology
end AlgebraicCurves
noncomputable section
open AlgebraicCurves AlgebraicCurves.Cohomology AlgebraicCurves.Cohomology.Cech AlgebraicCurves.Cohomology.Cech.Proofs AlgebraicCurves.Cohomology.Cech.Proofs.ProjSpaceCech_GradedModule_nonempty_HEquiv_FD
universe u
open Finset Function MvPolynomial
theorem ProjSpaceCech.GradedModule.nonempty_HEquiv_FD (R : Type u) [CommRing R] (n : ℕ) (d₀
    : ℤ) (i : ℕ) :
    Nonempty (ProjSpaceCech.Twist.H R n d₀ i ≃ₗ[R] ProjSpaceCech.GradedModule.H
      (ProjSpaceCech.GradedModule.FD R n d₀) i) :=
  ⟨ProjSpaceCech.GradedModule.HTwistEquiv (R := R) (n := n) d₀ i⟩
end
end ProofImplementation

end Src_DotTwoNeronPort249

section Src_DotTwoTamePort064

noncomputable section

open scoped Polynomial

namespace AlgebraicNumberTheory
namespace Valuations

theorem henselFactorization_update_sub_eq_initial_error_add
    {R : Type*} [CommRing R] {π : R} {n : ℕ} {g g0 p : R[X]} :
    g + Polynomial.C (π ^ n) * p - g0 =
      (g - g0) + Polynomial.C (π ^ n) * p := by
  ring

theorem henselFactorization_update_preserves_reduction_of_mem
    {R : Type*} [CommRing R] [IsLocalRing R] {π : R} {n : ℕ} (hn : 1 ≤ n)
    (hπ : π ∈ IsLocalRing.maximalIdeal R)
    {g g0 p : R[X]}
    (hg : ∀ i : ℕ, (g - g0).coeff i ∈ IsLocalRing.maximalIdeal R) :
    ∀ i : ℕ,
      (g + Polynomial.C (π ^ n) * p - g0).coeff i ∈
        IsLocalRing.maximalIdeal R := by
  intro i
  rw [henselFactorization_update_sub_eq_initial_error_add, Polynomial.coeff_add]
  refine (IsLocalRing.maximalIdeal R).add_mem (hg i) ?_
  rw [Polynomial.coeff_C_mul]
  have hspan :
      π ^ n * p.coeff i ∈ Ideal.span ({π} : Set R) :=
    henselFactorization_pow_mul_mem_span_singleton_of_pos
      (π := π) (x := p.coeff i) hn
  exact
    (henselFactorization_span_singleton_le_ideal_of_mem
      (IsLocalRing.maximalIdeal R) hπ) hspan

theorem henselFactorization_update_preserves_span_singleton
    {R : Type*} [CommRing R] {π : R} {n : ℕ} (hn : 1 ≤ n)
    {g g0 p : R[X]}
    (hg : ∀ i : ℕ, (g - g0).coeff i ∈ Ideal.span ({π} : Set R)) :
    ∀ i : ℕ,
      (g + Polynomial.C (π ^ n) * p - g0).coeff i ∈
        Ideal.span ({π} : Set R) := by
  intro i
  rw [henselFactorization_update_sub_eq_initial_error_add, Polynomial.coeff_add]
  refine (Ideal.span ({π} : Set R)).add_mem (hg i) ?_
  rw [Polynomial.coeff_C_mul]
  exact henselFactorization_pow_mul_mem_span_singleton_of_pos
    (π := π) (x := p.coeff i) hn

theorem henselFactorization_one_step_update_from_division_data_of_mem_le
    {R : Type*} [CommRing R] [IsLocalRing R] {π : R} {n : ℕ} (hn : 1 ≤ n)
    (hπmem : π ∈ IsLocalRing.maximalIdeal R)
    (hπle : IsLocalRing.maximalIdeal R ≤ Ideal.span ({π} : Set R))
    {f g0 h0 g h fn a b qdiv p : R[X]} {m d : ℕ}
    (hfactor : f - g * h = Polynomial.C (π ^ n) * fn)
    (hg : ∀ i : ℕ, (g - g0).coeff i ∈ IsLocalRing.maximalIdeal R)
    (hh : ∀ i : ℕ, (h - h0).coeff i ∈ IsLocalRing.maximalIdeal R)
    (hgdeg : (g0.map (IsLocalRing.residue R)).natDegree = m)
    (hgnonzero : g0.map (IsLocalRing.residue R) ≠ 0)
    (hbez : (a * g0 + b * h0).map (IsLocalRing.residue R) = 1)
    (hdiv : b * fn = g0 * qdiv + p)
    (hfn : (fn.map (IsLocalRing.residue R)).natDegree ≤ d)
    (hh0 : (h0.map (IsLocalRing.residue R)).natDegree ≤ d - m)
    (hp : (p.map (IsLocalRing.residue R)).natDegree ≤ m)
    (hmd : m ≤ d) :
    (henselFactorization_lowPart (d - m) (a * fn + h0 * qdiv)).natDegree ≤ d - m ∧
      (∀ i : ℕ,
        (g + Polynomial.C (π ^ n) * p - g0).coeff i ∈
          IsLocalRing.maximalIdeal R) ∧
        (∀ i : ℕ,
          (h + Polynomial.C (π ^ n) *
              henselFactorization_lowPart (d - m) (a * fn + h0 * qdiv) - h0).coeff i ∈
            IsLocalRing.maximalIdeal R) ∧
          ∃ fnNext : R[X],
            f - (g + Polynomial.C (π ^ n) * p) *
                (h + Polynomial.C (π ^ n) *
                  henselFactorization_lowPart (d - m) (a * fn + h0 * qdiv)) =
              Polynomial.C (π ^ (n + 1)) * fnNext := by
  rcases henselFactorization_correction_after_division_degree_truncation
      (g0 := g0) (h0 := h0) (fn := fn)
      (a := a) (b := b) (q := qdiv) (p := p)
      (m := m) (d := d)
      hgdeg hgnonzero hbez hdiv hfn hh0 hp hmd with
    ⟨hqdeg, hcorrInitial⟩
  have hcorrCurrent :
      ∀ i : ℕ,
        (g * henselFactorization_lowPart (d - m) (a * fn + h0 * qdiv) +
            h * p - fn).coeff i ∈ IsLocalRing.maximalIdeal R :=
    henselFactorization_correction_congruence_replace_initial_factors
      (g0 := g0) (h0 := h0) (g := g) (h := h)
      (fn := fn) (p := p)
      (q := henselFactorization_lowPart (d - m) (a * fn + h0 * qdiv))
      hg hh hcorrInitial
  refine ⟨hqdeg, ?_, ?_, ?_⟩
  · exact henselFactorization_update_preserves_reduction_of_mem
      (π := π) hn hπmem hg
  · exact henselFactorization_update_preserves_reduction_of_mem
      (π := π) hn hπmem hh
  · exact
      henselFactorization_power_update_error_factor_exists_of_maximalIdeal_correction_le
        (π := π) hn hπle hfactor hcorrCurrent

theorem henselFactorization_one_step_update_from_division_data_of_mem_span
    {R : Type*} [CommRing R] [IsLocalRing R] {π : R} {n : ℕ} (hn : 1 ≤ n)
    (hπmem : π ∈ IsLocalRing.maximalIdeal R)
    {f g0 h0 g h fn a b qdiv p e : R[X]} {m d : ℕ}
    (hfactor : f - g * h = Polynomial.C (π ^ n) * fn)
    (hg : ∀ i : ℕ, (g - g0).coeff i ∈ Ideal.span ({π} : Set R))
    (hh : ∀ i : ℕ, (h - h0).coeff i ∈ Ideal.span ({π} : Set R))
    (hgunit : IsUnit g0.leadingCoeff)
    (hg0nat : g0.natDegree = m)
    (hbezFactor : a * g0 + b * h0 - 1 = Polynomial.C π * e)
    (hdiv : b * fn = g0 * qdiv + p)
    (hfn : fn.natDegree ≤ d)
    (hh0 : h0.natDegree ≤ d - m)
    (hp : p.natDegree ≤ m)
    (hmd : m ≤ d) :
    (henselFactorization_lowPart (d - m) (a * fn + h0 * qdiv)).natDegree ≤ d - m ∧
      (∀ i : ℕ,
        (g + Polynomial.C (π ^ n) * p - g0).coeff i ∈
          Ideal.span ({π} : Set R)) ∧
        (∀ i : ℕ,
          (h + Polynomial.C (π ^ n) *
              henselFactorization_lowPart (d - m) (a * fn + h0 * qdiv) - h0).coeff i ∈
            Ideal.span ({π} : Set R)) ∧
          (∀ i : ℕ,
            (g + Polynomial.C (π ^ n) * p - g0).coeff i ∈
              IsLocalRing.maximalIdeal R) ∧
            (∀ i : ℕ,
              (h + Polynomial.C (π ^ n) *
                  henselFactorization_lowPart (d - m) (a * fn + h0 * qdiv) - h0).coeff i ∈
                IsLocalRing.maximalIdeal R) ∧
              ∃ fnNext : R[X],
                f - (g + Polynomial.C (π ^ n) * p) *
                    (h + Polynomial.C (π ^ n) *
                      henselFactorization_lowPart (d - m) (a * fn + h0 * qdiv)) =
                  Polynomial.C (π ^ (n + 1)) * fnNext := by
  rcases henselFactorization_correction_after_division_degree_truncation_span_singleton
      (π := π) hπmem hgunit hg0nat hbezFactor hdiv hfn hh0 hp hmd with
    ⟨hqdeg, hcorrInitial⟩
  have hcorrCurrent :
      ∀ i : ℕ,
        (g * henselFactorization_lowPart (d - m) (a * fn + h0 * qdiv) +
            h * p - fn).coeff i ∈ Ideal.span ({π} : Set R) :=
    henselFactorization_correction_congruence_replace_initial_factors_span_singleton
      (π := π) (g0 := g0) (h0 := h0) (g := g) (h := h)
      (fn := fn) (p := p)
      (q := henselFactorization_lowPart (d - m) (a * fn + h0 * qdiv))
      hg hh hcorrInitial
  have hgNext :
      ∀ i : ℕ,
        (g + Polynomial.C (π ^ n) * p - g0).coeff i ∈
          Ideal.span ({π} : Set R) :=
    henselFactorization_update_preserves_span_singleton (π := π) hn hg
  have hhNext :
      ∀ i : ℕ,
        (h + Polynomial.C (π ^ n) *
            henselFactorization_lowPart (d - m) (a * fn + h0 * qdiv) - h0).coeff i ∈
          Ideal.span ({π} : Set R) :=
    henselFactorization_update_preserves_span_singleton (π := π) hn hh
  have hspan_le :
      Ideal.span ({π} : Set R) ≤ IsLocalRing.maximalIdeal R :=
    henselFactorization_span_singleton_le_ideal_of_mem
      (IsLocalRing.maximalIdeal R) hπmem
  refine ⟨hqdeg, hgNext, hhNext, ?_, ?_, ?_⟩
  · intro i
    exact hspan_le (hgNext i)
  · intro i
    exact hspan_le (hhNext i)
  · exact henselFactorization_power_update_error_factor_exists
      (π := π) hn hfactor hcorrCurrent

theorem henselFactorization_one_step_update_from_division_degree_lt_of_mem_le
    {R : Type*} [CommRing R] [IsLocalRing R] {π : R} {n : ℕ} (hn : 1 ≤ n)
    (hπmem : π ∈ IsLocalRing.maximalIdeal R)
    (hπle : IsLocalRing.maximalIdeal R ≤ Ideal.span ({π} : Set R))
    {f g0 h0 g h fn a b qdiv p : R[X]} {m d : ℕ}
    (hfactor : f - g * h = Polynomial.C (π ^ n) * fn)
    (hg : ∀ i : ℕ, (g - g0).coeff i ∈ IsLocalRing.maximalIdeal R)
    (hh : ∀ i : ℕ, (h - h0).coeff i ∈ IsLocalRing.maximalIdeal R)
    (hgdeg : (g0.map (IsLocalRing.residue R)).natDegree = m)
    (hg0nat : g0.natDegree = m)
    (hgnonzero : g0.map (IsLocalRing.residue R) ≠ 0)
    (hbez : (a * g0 + b * h0).map (IsLocalRing.residue R) = 1)
    (hdiv : b * fn = g0 * qdiv + p)
    (hpdeg : p.degree < g0.degree)
    (hfn : (fn.map (IsLocalRing.residue R)).natDegree ≤ d)
    (hh0 : (h0.map (IsLocalRing.residue R)).natDegree ≤ d - m)
    (hmd : m ≤ d) :
    (henselFactorization_lowPart (d - m) (a * fn + h0 * qdiv)).natDegree ≤ d - m ∧
      (∀ i : ℕ,
        (g + Polynomial.C (π ^ n) * p - g0).coeff i ∈
          IsLocalRing.maximalIdeal R) ∧
        (∀ i : ℕ,
          (h + Polynomial.C (π ^ n) *
              henselFactorization_lowPart (d - m) (a * fn + h0 * qdiv) - h0).coeff i ∈
            IsLocalRing.maximalIdeal R) ∧
          ∃ fnNext : R[X],
            f - (g + Polynomial.C (π ^ n) * p) *
                (h + Polynomial.C (π ^ n) *
                  henselFactorization_lowPart (d - m) (a * fn + h0 * qdiv)) =
              Polynomial.C (π ^ (n + 1)) * fnNext := by
  exact henselFactorization_one_step_update_from_division_data_of_mem_le
    (π := π) hn hπmem hπle hfactor hg hh hgdeg hgnonzero hbez hdiv hfn hh0
    (henselFactorization_residue_remainder_natDegree_le_of_degree_lt
      (R := R) (g0 := g0) (p := p) hg0nat hpdeg)
    hmd

theorem henselFactorization_exists_one_step_update_of_mem_le
    {R : Type*} [CommRing R] [IsLocalRing R] [NoZeroDivisors R]
    {π : R} {n : ℕ} (hn : 1 ≤ n) (hπn : π ^ n ≠ 0)
    (hπmem : π ∈ IsLocalRing.maximalIdeal R)
    (hπle : IsLocalRing.maximalIdeal R ≤ Ideal.span ({π} : Set R))
    {f g0 h0 g h fn a b : R[X]}
    {gbar : (IsLocalRing.ResidueField R)[X]} {m d : ℕ}
    (hf : f.natDegree ≤ d)
    (hg : ∀ i : ℕ, (g - g0).coeff i ∈ IsLocalRing.maximalIdeal R)
    (hh : ∀ i : ℕ, (h - h0).coeff i ∈ IsLocalRing.maximalIdeal R)
    (hgdeg : g.natDegree ≤ m)
    (hhdeg : h.natDegree ≤ d - m)
    (hg0map : g0.map (IsLocalRing.residue R) = gbar)
    (hg0nat : g0.natDegree = m)
    (hgbar_nat : gbar.natDegree = m)
    (hglead : gbar.leadingCoeff ≠ 0)
    (hh0 : (h0.map (IsLocalRing.residue R)).natDegree ≤ d - m)
    (hbez : (a * g0 + b * h0).map (IsLocalRing.residue R) = 1)
    (hfactor : f - g * h = Polynomial.C (π ^ n) * fn)
    (hmd : m ≤ d) :
    ∃ p q fnNext : R[X],
      p.natDegree ≤ m ∧ q.natDegree ≤ d - m ∧
        (∀ i : ℕ,
          (g + Polynomial.C (π ^ n) * p - g0).coeff i ∈
            IsLocalRing.maximalIdeal R) ∧
          (∀ i : ℕ,
            (h + Polynomial.C (π ^ n) * q - h0).coeff i ∈
              IsLocalRing.maximalIdeal R) ∧
            f - (g + Polynomial.C (π ^ n) * p) *
                (h + Polynomial.C (π ^ n) * q) =
              Polynomial.C (π ^ (n + 1)) * fnNext := by
  have hdegree : g0.natDegree = gbar.natDegree := by
    rw [hg0nat, hgbar_nat]
  rcases henselFactorization_division_by_lifted_factor_degree_lt
      (g0 := g0) (gbar := gbar) hg0map hdegree hglead (b * fn) with
    ⟨qdiv, p, hdiv, hpdeg⟩
  have hpNat : p.natDegree ≤ m :=
    henselFactorization_remainder_natDegree_le_of_degree_lt
      (R := R) (g0 := g0) (p := p) hg0nat hpdeg
  have hgnonzero : g0.map (IsLocalRing.residue R) ≠ 0 := by
    rw [hg0map]
    exact (Polynomial.leadingCoeff_ne_zero).1 hglead
  have hg0resdeg : (g0.map (IsLocalRing.residue R)).natDegree = m := by
    rw [hg0map, hgbar_nat]
  have hfn :
      (fn.map (IsLocalRing.residue R)).natDegree ≤ d :=
    henselFactorization_error_factor_residue_natDegree_le
      (π := π) hπn hf hgdeg hhdeg hmd hfactor
  rcases henselFactorization_one_step_update_from_division_degree_lt_of_mem_le
      (π := π) hn hπmem hπle hfactor hg hh hg0resdeg hg0nat hgnonzero
      hbez hdiv hpdeg hfn hh0 hmd with
    ⟨hqdeg, hgNext, hhNext, hnext⟩
  rcases hnext with ⟨fnNext, hfactorNext⟩
  exact ⟨p, henselFactorization_lowPart (d - m) (a * fn + h0 * qdiv), fnNext,
    hpNat, hqdeg, hgNext, hhNext, hfactorNext⟩

theorem henselFactorization_exists_one_step_update_of_mem_span
    {R : Type*} [CommRing R] [IsLocalRing R] [NoZeroDivisors R]
    {π : R} {n : ℕ} (hn : 1 ≤ n) (hπn : π ^ n ≠ 0)
    (hπmem : π ∈ IsLocalRing.maximalIdeal R)
    {f g0 h0 g h fn a b e : R[X]}
    {gbar : (IsLocalRing.ResidueField R)[X]} {m d : ℕ}
    (hf : f.natDegree ≤ d)
    (hg : ∀ i : ℕ, (g - g0).coeff i ∈ Ideal.span ({π} : Set R))
    (hh : ∀ i : ℕ, (h - h0).coeff i ∈ Ideal.span ({π} : Set R))
    (hgdeg : g.natDegree ≤ m)
    (hhdeg : h.natDegree ≤ d - m)
    (hg0map : g0.map (IsLocalRing.residue R) = gbar)
    (hg0nat : g0.natDegree = m)
    (hgbar_nat : gbar.natDegree = m)
    (hglead : gbar.leadingCoeff ≠ 0)
    (hh0 : h0.natDegree ≤ d - m)
    (hbezFactor : a * g0 + b * h0 - 1 = Polynomial.C π * e)
    (hfactor : f - g * h = Polynomial.C (π ^ n) * fn)
    (hmd : m ≤ d) :
    ∃ p q fnNext : R[X],
      p.natDegree ≤ m ∧ q.natDegree ≤ d - m ∧
        (∀ i : ℕ,
          (g + Polynomial.C (π ^ n) * p - g0).coeff i ∈
            Ideal.span ({π} : Set R)) ∧
          (∀ i : ℕ,
            (h + Polynomial.C (π ^ n) * q - h0).coeff i ∈
              Ideal.span ({π} : Set R)) ∧
            (∀ i : ℕ,
              (g + Polynomial.C (π ^ n) * p - g0).coeff i ∈
                IsLocalRing.maximalIdeal R) ∧
              (∀ i : ℕ,
                (h + Polynomial.C (π ^ n) * q - h0).coeff i ∈
                  IsLocalRing.maximalIdeal R) ∧
                f - (g + Polynomial.C (π ^ n) * p) *
                    (h + Polynomial.C (π ^ n) * q) =
                  Polynomial.C (π ^ (n + 1)) * fnNext := by
  have hdegree : g0.natDegree = gbar.natDegree := by
    rw [hg0nat, hgbar_nat]
  rcases henselFactorization_division_by_lifted_factor_degree_lt
      (g0 := g0) (gbar := gbar) hg0map hdegree hglead (b * fn) with
    ⟨qdiv, p, hdiv, hpdeg⟩
  have hpNat : p.natDegree ≤ m :=
    henselFactorization_remainder_natDegree_le_of_degree_lt
      (R := R) (g0 := g0) (p := p) hg0nat hpdeg
  have hgunit : IsUnit g0.leadingCoeff :=
    henselFactorization_lift_leadingCoeff_isUnit_of_natDegree_eq
      hg0map hdegree hglead
  have hfn : fn.natDegree ≤ d :=
    henselFactorization_error_factor_natDegree_le
      (π := π) hπn hf hgdeg hhdeg hmd hfactor
  rcases henselFactorization_one_step_update_from_division_data_of_mem_span
      (π := π) hn hπmem hfactor hg hh hgunit hg0nat
      hbezFactor hdiv hfn hh0 hpNat hmd with
    ⟨hqdeg, hgNext, hhNext, hgNextMax, hhNextMax, hnext⟩
  rcases hnext with ⟨fnNext, hfactorNext⟩
  exact ⟨p, henselFactorization_lowPart (d - m) (a * fn + h0 * qdiv), fnNext,
    hpNat, hqdeg, hgNext, hhNext, hgNextMax, hhNextMax, hfactorNext⟩

theorem henselFactorization_exists_one_step_update_with_degree_bounds_of_mem_span
    {R : Type*} [CommRing R] [IsLocalRing R] [NoZeroDivisors R]
    {π : R} {n : ℕ} (hn : 1 ≤ n) (hπn : π ^ n ≠ 0)
    (hπmem : π ∈ IsLocalRing.maximalIdeal R)
    {f g0 h0 g h fn a b e : R[X]}
    {gbar : (IsLocalRing.ResidueField R)[X]} {m d : ℕ}
    (hf : f.natDegree ≤ d)
    (hg : ∀ i : ℕ, (g - g0).coeff i ∈ Ideal.span ({π} : Set R))
    (hh : ∀ i : ℕ, (h - h0).coeff i ∈ Ideal.span ({π} : Set R))
    (hgdeg : g.natDegree ≤ m)
    (hhdeg : h.natDegree ≤ d - m)
    (hg0map : g0.map (IsLocalRing.residue R) = gbar)
    (hg0nat : g0.natDegree = m)
    (hgbar_nat : gbar.natDegree = m)
    (hglead : gbar.leadingCoeff ≠ 0)
    (hh0 : h0.natDegree ≤ d - m)
    (hbezFactor : a * g0 + b * h0 - 1 = Polynomial.C π * e)
    (hfactor : f - g * h = Polynomial.C (π ^ n) * fn)
    (hmd : m ≤ d) :
    ∃ p q fnNext : R[X],
      p.natDegree ≤ m ∧ q.natDegree ≤ d - m ∧
        (g + Polynomial.C (π ^ n) * p).natDegree ≤ m ∧
          (h + Polynomial.C (π ^ n) * q).natDegree ≤ d - m ∧
            (∀ i : ℕ,
              (g + Polynomial.C (π ^ n) * p - g0).coeff i ∈
                Ideal.span ({π} : Set R)) ∧
              (∀ i : ℕ,
                (h + Polynomial.C (π ^ n) * q - h0).coeff i ∈
                  Ideal.span ({π} : Set R)) ∧
                (∀ i : ℕ,
                  (g + Polynomial.C (π ^ n) * p - g0).coeff i ∈
                    IsLocalRing.maximalIdeal R) ∧
                  (∀ i : ℕ,
                    (h + Polynomial.C (π ^ n) * q - h0).coeff i ∈
                      IsLocalRing.maximalIdeal R) ∧
                    f - (g + Polynomial.C (π ^ n) * p) *
                        (h + Polynomial.C (π ^ n) * q) =
                      Polynomial.C (π ^ (n + 1)) * fnNext := by
  rcases henselFactorization_exists_one_step_update_of_mem_span
      (π := π) hn hπn hπmem hf hg hh hgdeg hhdeg
      hg0map hg0nat hgbar_nat hglead hh0 hbezFactor hfactor hmd with
    ⟨p, q, fnNext, hpdeg, hqdeg, hgNext, hhNext,
      hgNextMax, hhNextMax, hfactorNext⟩
  have hgNextDeg :
      (g + Polynomial.C (π ^ n) * p).natDegree ≤ m := by
    have hterm : (Polynomial.C (π ^ n) * p).natDegree ≤ m :=
      (Polynomial.natDegree_C_mul_le (π ^ n) p).trans hpdeg
    exact Polynomial.natDegree_add_le_of_degree_le hgdeg hterm
  have hhNextDeg :
      (h + Polynomial.C (π ^ n) * q).natDegree ≤ d - m := by
    have hterm : (Polynomial.C (π ^ n) * q).natDegree ≤ d - m :=
      (Polynomial.natDegree_C_mul_le (π ^ n) q).trans hqdeg
    exact Polynomial.natDegree_add_le_of_degree_le hhdeg hterm
  exact ⟨p, q, fnNext, hpdeg, hqdeg, hgNextDeg, hhNextDeg,
    hgNext, hhNext, hgNextMax, hhNextMax, hfactorNext⟩

theorem henselFactorization_exists_one_step_update_with_degree_bounds_of_mem_le
    {R : Type*} [CommRing R] [IsLocalRing R] [NoZeroDivisors R]
    {π : R} {n : ℕ} (hn : 1 ≤ n) (hπn : π ^ n ≠ 0)
    (hπmem : π ∈ IsLocalRing.maximalIdeal R)
    (hπle : IsLocalRing.maximalIdeal R ≤ Ideal.span ({π} : Set R))
    {f g0 h0 g h fn a b : R[X]}
    {gbar : (IsLocalRing.ResidueField R)[X]} {m d : ℕ}
    (hf : f.natDegree ≤ d)
    (hg : ∀ i : ℕ, (g - g0).coeff i ∈ IsLocalRing.maximalIdeal R)
    (hh : ∀ i : ℕ, (h - h0).coeff i ∈ IsLocalRing.maximalIdeal R)
    (hgdeg : g.natDegree ≤ m)
    (hhdeg : h.natDegree ≤ d - m)
    (hg0map : g0.map (IsLocalRing.residue R) = gbar)
    (hg0nat : g0.natDegree = m)
    (hgbar_nat : gbar.natDegree = m)
    (hglead : gbar.leadingCoeff ≠ 0)
    (hh0 : (h0.map (IsLocalRing.residue R)).natDegree ≤ d - m)
    (hbez : (a * g0 + b * h0).map (IsLocalRing.residue R) = 1)
    (hfactor : f - g * h = Polynomial.C (π ^ n) * fn)
    (hmd : m ≤ d) :
    ∃ p q fnNext : R[X],
      p.natDegree ≤ m ∧ q.natDegree ≤ d - m ∧
        (g + Polynomial.C (π ^ n) * p).natDegree ≤ m ∧
          (h + Polynomial.C (π ^ n) * q).natDegree ≤ d - m ∧
            (∀ i : ℕ,
              (g + Polynomial.C (π ^ n) * p - g0).coeff i ∈
                IsLocalRing.maximalIdeal R) ∧
              (∀ i : ℕ,
                (h + Polynomial.C (π ^ n) * q - h0).coeff i ∈
                  IsLocalRing.maximalIdeal R) ∧
                f - (g + Polynomial.C (π ^ n) * p) *
                    (h + Polynomial.C (π ^ n) * q) =
                  Polynomial.C (π ^ (n + 1)) * fnNext := by
  rcases henselFactorization_exists_one_step_update_of_mem_le
      (π := π) hn hπn hπmem hπle hf hg hh hgdeg hhdeg
      hg0map hg0nat hgbar_nat hglead hh0 hbez hfactor hmd with
    ⟨p, q, fnNext, hpdeg, hqdeg, hgNext, hhNext, hfactorNext⟩
  have hgNextDeg :
      (g + Polynomial.C (π ^ n) * p).natDegree ≤ m := by
    have hterm : (Polynomial.C (π ^ n) * p).natDegree ≤ m :=
      (Polynomial.natDegree_C_mul_le (π ^ n) p).trans hpdeg
    exact Polynomial.natDegree_add_le_of_degree_le hgdeg hterm
  have hhNextDeg :
      (h + Polynomial.C (π ^ n) * q).natDegree ≤ d - m := by
    have hterm : (Polynomial.C (π ^ n) * q).natDegree ≤ d - m :=
      (Polynomial.natDegree_C_mul_le (π ^ n) q).trans hqdeg
    exact Polynomial.natDegree_add_le_of_degree_le hhdeg hterm
  exact ⟨p, q, fnNext, hpdeg, hqdeg, hgNextDeg, hhNextDeg,
    hgNext, hhNext, hfactorNext⟩

end Valuations
end AlgebraicNumberTheory

end

end Src_DotTwoTamePort064
