import Conjectures.Goldbach.Ogp15Cyclic.CycRational

noncomputable section
namespace Cyc
open CategoryTheory AlgebraicGeometry AbelianVariety MonObj
open scoped Classical

variable {F : Type} [Field F] {A : AbelianVariety F}

open MonoidalCategory CartesianMonoidalCategory

def Preserves (w : A.toOver ⟶ A.toOver) : Prop :=
  ∀ (Y : Over (Spec (.of F))) (x y : Y ⟶ A.toOver),
    (x * y) ≫ w = (x ≫ w) * (y ≫ w)

theorem ext_FP [IsAlgClosed F] (Z : Over (Spec (.of F)))
    [LocallyOfFiniteType Z.hom] [AlgebraicGeometry.IsReduced Z.left] (u v : Z ⟶ A.toOver)
    (he : ∀ x : specOver (algebraMap F F) ⟶ Z, x ≫ u = x ≫ v) : u = v := by
  apply Over.OverMorphism.ext
  have : LocallyOfFiniteType (u.left ≫ A.toOver.hom) := by rw [Over.w]; infer_instance
  refine ext_of_apply_eq A.toOver.hom Set.univ isOpen_univ.isLocallyClosed dense_univ ?_
    ((Over.w u).trans (Over.w v).symm)
  intro p _ hp
  let c : specOver (algebraMap F F) ⟶ Z := Over.homMk (pointOfClosedPoint Z.hom p hp)
    ((pointOfClosedPoint_comp ..).trans self_base.symm)
  have H := congrArg Over.Hom.left (he c)
  have ep : c.left (IsLocalRing.closedPoint F) = p := pointOfClosedPoint_apply Z.hom _ _ _
  exact (congrArg u.left ep.symm).trans
    ((congrArg (fun f : (specOver (algebraMap F F)).left ⟶ A.toOver.left ↦ f
      (IsLocalRing.closedPoint F)) H).trans (congrArg v.left ep))

theorem preserves_FP [IsAlgClosed F] (w : A.toOver ⟶ A.toOver)
    (h : ∀ x y : specOver (algebraMap F F) ⟶ A.toOver, (x*y) ≫ w = (x ≫ w) * (y ≫ w)) :
    Preserves (A := A) w := by
  have := LocallyOfFiniteType.isLocallyNoetherian A.toOver.hom
  have : IsIntegral (A.toOver ⊗ A.toOver).left := by dsimp; infer_instance
  have : LocallyOfFiniteType (A.toOver ⊗ A.toOver).hom := by dsimp; infer_instance
  let l := fst A.toOver A.toOver
  let r := snd A.toOver A.toOver
  have eq : (l*r) ≫ w = (l ≫ w) * (r ≫ w) := by
    refine ext_FP (A := A) _ _ _ fun z ↦ ?_
    rw [← Category.assoc, comp_mul, comp_mul, ← Category.assoc, ← Category.assoc]
    apply h
  intro Y x y
  have hh := congrArg (lift x y ≫ ·) eq
  simpa only [← Category.assoc, comp_mul, l, r, lift_fst, lift_snd] using hh

variable [Algebra F ℂ] [CharZero F] [Countable F]

theorem tr_intertwines {e : CP A →+ CP A} {v : A.toOver ⟶ A.toOver}
    (hv : ∀ χ : embC A,
      Additive.toMul (A.pointOfEmbedding χ) ≫ v = Additive.toMul (e (A.pointOfEmbedding χ)))
    (a b : FP A) (hb : constC A b = e (constC A a)) : tr a ≫ v = v ≫ tr b := by
  obtain ⟨χ, ψ, hχ⟩ := tr_generic a
  apply gen_ext χ
  rw [← Category.assoc, hχ, hv, ← Category.assoc, hv, tr_eval]
  rw [tr_eval] at hχ
  have h : constC A a + A.pointOfEmbedding χ = A.pointOfEmbedding ψ :=
    congrArg Additive.ofMul hχ
  rw [← h, map_add, ← hb]

def actF (v : A.toOver ⟶ A.toOver) (x : FP A) : FP A :=
  Additive.ofMul (Additive.toMul x ≫ v)

theorem shift_formula {e : CP A →+ CP A} (he : Equivariant A e) {v : A.toOver ⟶ A.toOver}
    (hv : ∀ χ : embC A,
      Additive.toMul (A.pointOfEmbedding χ) ≫ v = Additive.toMul (e (A.pointOfEmbedding χ)))
    (a : FP A) : ∃ b : FP A, ∀ x : FP A, actF v (a+x) = b + actF v x := by
  obtain ⟨b, hb⟩ := fixed_over A e he (IsScalarTower.toAlgHom F F ℂ) a
  refine ⟨b, fun x ↦ ?_⟩
  have eq := congrArg (Additive.toMul x ≫ ·) (tr_intertwines hv a b hb)
  rw [← Category.assoc, tr_eval_self, ← Category.assoc] at eq
  exact congrArg Additive.ofMul (eq.trans (tr_eval_self b (actF v x)))

variable [IsAlgClosed F]

theorem geometric_hom (e : CP A →+ CP A) (he : Equivariant A e) :
    ∃ w : A.toOver ⟶ A.toOver, Preserves (A := A) w ∧
      ∀ x : CP A, Additive.toMul x ≫ w = Additive.toMul (e x) := by
  obtain ⟨v,hv⟩ := total_morphism he
  let c := -actF v 0
  let w := v ≫ tr c
  have hw : Preserves (A := A) w := by
    apply preserves_FP
    intro u u'
    let x : FP A := Additive.ofMul u
    let y : FP A := Additive.ofMul u'
    have hw' (z : FP A) : actF w z = c + actF v z :=
      congrArg Additive.ofMul ((Category.assoc _ _ _).symm.trans (tr_eval_self c (actF v z)))
    change Additive.toMul (actF w (x+y)) = Additive.toMul (actF w x + actF w y)
    obtain ⟨b,hb⟩ := shift_formula he hv x
    have hb0 := hb 0
    rw [add_zero] at hb0
    rw [hw', hw', hw', hb, hb0]
    dsimp only [c]
    congr 1
    abel
  refine ⟨w, hw, fun x ↦ ?_⟩
  let V (z : CP A) : CP A := Additive.ofMul (Additive.toMul z ≫ w)
  have gen (χ : embC A) : V (A.pointOfEmbedding χ) =
      constC A c + e (A.pointOfEmbedding χ) := by
    unfold V w
    rw [← Category.assoc, hv, tr_eval]
    rfl
  obtain ⟨χ, ψ, h⟩ := generic_sum A x
  have eq := gen ψ
  rw [h, map_add, show V (x + A.pointOfEmbedding χ) =
    V x + V (A.pointOfEmbedding χ) from congrArg Additive.ofMul (hw _ _ _), gen] at eq
  have eq' : V x = e x := by
    apply add_right_cancel (b := constC A c + e (A.pointOfEmbedding χ))
    rw [eq]
    abel
  exact congrArg Additive.toMul eq'

end Cyc
end
