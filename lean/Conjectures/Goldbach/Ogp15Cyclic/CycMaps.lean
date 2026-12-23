import Conjectures.Goldbach.Ogp15Cyclic.CycOrbit

noncomputable section
namespace Cyc
open CategoryTheory AlgebraicGeometry AbelianVariety MonObj
open scoped Classical

variable {F : Type} [Field F] {A : AbelianVariety F}

theorem self_base : (specOver (algebraMap F F)).hom = 𝟙 (Spec (.of F)) := by
  change Spec.map (CommRingCat.ofHom (RingHom.id F)) = _
  rw [CommRingCat.ofHom_id, Spec.map_id]

def tr (a : FP A) : A.toOver ⟶ A.toOver :=
  (Over.homMk (U := A.toOver) (V := specOver (algebraMap F F)) A.toOver.hom
    (by rw [self_base]; exact Category.comp_id _) ≫ Additive.toMul a) * 𝟙 _

theorem tr_eval {E : Type} [Field E] [Algebra F E] (a : FP A)
    (x : A.points (algebraMap F E)) :
    Additive.toMul x ≫ tr a =
    Additive.toMul (A.mapPoints (IsScalarTower.toAlgHom F F E) a + x) := by
  unfold tr
  rw [comp_mul, Category.comp_id, ← Category.assoc]
  congr 2
  exact Over.OverMorphism.ext (Over.w _)

theorem tr_eval_self (a x : FP A) :
    Additive.toMul x ≫ tr a = Additive.toMul (a+x) := by
  rw [tr_eval]
  have eq : IsScalarTower.toAlgHom F F F = AlgHom.id F F := AlgHom.ext fun _ ↦ rfl
  rw [eq, mapPoints_id]

theorem abs_sep (A : AbelianVariety F) : A.toOver.left.IsSeparated := by
  constructor
  rw [← Limits.terminal.comp_from A.toOver.hom]
  infer_instance

def closedPt [IsAlgClosed F] (x : A.toOver.left) (hx : IsClosed {x}) : FP A :=
  Additive.ofMul (Over.homMk (U := specOver (algebraMap F F)) (V := A.toOver)
    (pointOfClosedPoint A.toOver.hom x hx) ((pointOfClosedPoint_comp ..).trans self_base.symm))

theorem closedPt_eval [IsAlgClosed F] (x : A.toOver.left) (hx : IsClosed {x})
    (c : Spec (.of F)) : (Additive.toMul (closedPt (A := A) x hx)).left c = x :=
  pointOfClosedPoint_apply A.toOver.hom _ _ _

variable [Algebra F ℂ]

theorem generic_arrow (χ : embC A) :
    (Additive.toMul (A.pointOfEmbedding χ)).left =
      Spec.map (CommRingCat.ofHom χ.toRingHom) ≫
        A.toOver.left.fromSpecStalk (genericPoint A.toOver.left) := rfl

theorem gen_ext (χ : embC A) (u v : A.toOver ⟶ A.toOver)
    (eq : Additive.toMul (A.pointOfEmbedding χ) ≫ u =
      Additive.toMul (A.pointOfEmbedding χ) ≫ v) : u = v := by
  let _ := abs_sep A
  have t := congrArg Over.Hom.left eq
  rw [Over.comp_left, Over.comp_left, generic_arrow] at t
  rw [Category.assoc, Category.assoc] at t
  apply Over.OverMorphism.ext
  exact ext_of_isDominant (A.toOver.left.fromSpecStalk (genericPoint A.toOver.left))
    ((cancel_epi (Spec.map (CommRingCat.ofHom χ.toRingHom))).mp t)

theorem tr_generic [CharZero F] [Countable F] (a : FP A) :
    ∃ χ ψ : embC A, Additive.toMul (A.pointOfEmbedding χ) ≫ tr a =
      Additive.toMul (A.pointOfEmbedding ψ) := by
  obtain ⟨χ, ψ, h⟩ := generic_with A F a
  exact ⟨χ, ψ, by rw [tr_eval, h]⟩

end Cyc
end
