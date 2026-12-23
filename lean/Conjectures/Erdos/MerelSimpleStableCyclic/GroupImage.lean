import Conjectures.Goldbach.Ogp15Cyclic.CycBase

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory CategoryTheory.MonObj CategoryTheory.GrpObj
open AlgebraicGeometry

noncomputable section

namespace Cyc.DivCase

section Schemes

variable {S : Scheme.{0}} {X Y : Over S}

def imageObj (f : X ⟶ Y) : Over S :=
  Over.mk (f.left.imageι ≫ Y.hom)

def imageIncl (f : X ⟶ Y) : imageObj f ⟶ Y :=
  Over.homMk f.left.imageι rfl

def imageQuot (f : X ⟶ Y) : X ⟶ imageObj f :=
  Over.homMk f.left.toImage (by
    change f.left.toImage ≫ f.left.imageι ≫ Y.hom = X.hom
    rw [← Category.assoc, Scheme.Hom.toImage_imageι, Over.w])

lemma image_fac (f : X ⟶ Y) : imageQuot f ≫ imageIncl f = f := by
  ext1
  exact f.left.toImage_imageι

lemma image_closed (f : X ⟶ Y) : IsClosedImmersion (imageIncl f).left :=
  inferInstanceAs (IsClosedImmersion f.left.imageι)

lemma image_proper (f : X ⟶ Y) [IsProper Y.hom] : IsProper (imageObj f).hom :=
  inferInstanceAs (IsProper (f.left.imageι ≫ Y.hom))

lemma proper_left (f : X ⟶ Y) [IsProper X.hom] [IsSeparated Y.hom] : IsProper f.left := by
  have : IsProper (f.left ≫ Y.hom) := by rw [Over.w]; infer_instance
  exact IsProper.of_comp f.left Y.hom

lemma image_quot_dominant (f : X ⟶ Y) : IsSchemeTheoreticallyDominant (imageQuot f).left := by
  change IsSchemeTheoreticallyDominant f.left.toImage
  rw [isSchemeTheoreticallyDominant_iff, ← Scheme.isIso_subschemeι_iff_eq_bot]
  apply IsClosedImmersion.isIso_of_ker_eq (f.left.toImage.imageι ≫ f.left.imageι)
    f.left.imageι f.left.toImage.imageι rfl
  refine le_antisymm ?_ (Scheme.Hom.le_ker_comp _ _)
  refine (Scheme.Hom.le_ker_comp f.left.toImage.toImage _).trans ?_
  rw [← Category.assoc, Scheme.Hom.toImage_imageι, Scheme.Hom.toImage_imageι]
  exact (Scheme.IdealSheafData.ker_subschemeι f.left.ker).symm.le

lemma image_quot_surjective (f : X ⟶ Y) [IsProper X.hom] [IsProper Y.hom] :
    Surjective (imageQuot f).left := by
  have := image_proper f
  have := proper_left (imageQuot f)
  have := image_quot_dominant f
  infer_instance

lemma lift_of_dominant {T I : Over S} (i : I ⟶ Y) [IsClosedImmersion i.left]
    (p : X ⟶ T) [IsSchemeTheoreticallyDominant p.left]
    (u : T ⟶ Y) (v : X ⟶ I) (he : p ≫ u = v ≫ i) :
    ∃ w : T ⟶ I, w ≫ i = u := by
  have h : i.left.ker ≤ u.left.ker := by
    have h' : p.left ≫ u.left = v.left ≫ i.left := congr(($he).left)
    refine (Scheme.Hom.le_ker_comp v.left i.left).trans ?_
    rw [← h', Scheme.Hom.ker_comp, Scheme.Hom.ker_eq_bot, Scheme.IdealSheafData.map_bot]
  refine ⟨Over.homMk (IsClosedImmersion.lift i.left u.left h) ?_, ?_⟩
  · rw [← Over.w i, ← Category.assoc, IsClosedImmersion.lift_fac, Over.w]
  · ext1
    exact IsClosedImmersion.lift_fac _ _ _

end Schemes

variable {F : Type} [Field F]

section OverField

variable {X Y : Over (Spec (.of F))}

lemma image_integral (f : X ⟶ Y) [IsProper X.hom] [IsProper Y.hom]
    [GeometricallyIntegral X.hom] : GeometricallyIntegral (imageObj f).hom := by
  have := image_proper f
  have := proper_left (imageQuot f)
  have := image_quot_surjective f
  have := image_quot_dominant f
  constructor
  intro k _ u T p q sq
  have hp : Flat p := MorphismProperty.of_isPullback (P := @Flat) sq.flip inferInstance
  have pasted := (IsPullback.of_hasPullback (imageQuot f).left p).paste_vert sq
  rw [Over.w] at pasted
  have : IsIntegral (pullback (imageQuot f).left p) :=
    GeometricallyIntegral.geometrically_isIntegral _ _ _ pasted
  rw [isIntegral_iff_irreducibleSpace_and_isReduced]
  exact ⟨Function.Surjective.irreducibleSpace (pullback.snd (imageQuot f).left p).continuous
    (Scheme.Hom.surjective _), IsSchemeTheoreticallyDominant.isReduced (pullback.snd (imageQuot f).left p)⟩

lemma tensor_dominant (e : X ⟶ Y) [IsSchemeTheoreticallyDominant e.left]
    [QuasiCompact e.left] : IsSchemeTheoreticallyDominant (e ⊗ₘ e).left := by
  have hr : IsPullback (pullback.fst X.hom X.hom) (e ▷ X).left
      e.left (pullback.fst Y.hom X.hom) := by
    apply IsPullback.of_bot _ (Over.whiskerRight_left_fst e).symm
      (IsPullback.of_hasPullback Y.hom X.hom)
    rw [Over.whiskerRight_left_snd, Over.w]
    exact .of_hasPullback _ _
  have hl : IsPullback (pullback.snd Y.hom X.hom) (Y ◁ e).left
      e.left (pullback.snd Y.hom Y.hom) := by
    apply IsPullback.of_bot _ (Over.whiskerLeft_left_snd e).symm
      (IsPullback.of_hasPullback Y.hom Y.hom).flip
    rw [Over.whiskerLeft_left_fst, Over.w]
    exact (IsPullback.of_hasPullback _ _).flip
  have := IsSchemeTheoreticallyDominant.of_isPullback hr
  have := IsSchemeTheoreticallyDominant.of_isPullback hl
  rw [MonoidalCategory.tensorHom_def, Over.comp_left]
  infer_instance

end OverField

section Groups

variable {C : Type*} [Category* C] [CartesianMonoidalCategory C] {I Y : C} [GrpObj Y]

lemma subgroup_of_closed_ops (i : I ⟶ Y)
    (u : 𝟙_ C ⟶ I) (hu : u ≫ i = 1)
    (m : I ⊗ I ⟶ I) (hm : m ≫ i = (fst I I ≫ i) * (snd I I ≫ i))
    (v : I ⟶ I) (hv : v ≫ i = i⁻¹)
    (T : C) : ∃ D : Subgroup (T ⟶ Y), ∀ x, x ∈ D ↔ ∃ y : T ⟶ I, y ≫ i = x := by
  let D : Subgroup (T ⟶ Y) :=
    { carrier := Set.range (fun y : T ⟶ I => y ≫ i)
      one_mem' := ⟨toUnit T ≫ u, by simp [hu]⟩
      mul_mem' := by
        rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
        exact ⟨lift a b ≫ m, by simp [hm, MonObj.comp_mul]⟩
      inv_mem' := by
        rintro _ ⟨a, rfl⟩
        exact ⟨a ≫ v, by simp [hv, GrpObj.comp_inv]⟩ }
  exact ⟨D, fun _ => Iff.rfl⟩

lemma group_of_closed_ops (i : I ⟶ Y) [Mono i]
    (u : 𝟙_ C ⟶ I) (hu : u ≫ i = 1)
    (m : I ⊗ I ⟶ I) (hm : m ≫ i = (fst I I ≫ i) * (snd I I ≫ i))
    (v : I ⟶ I) (hv : v ≫ i = i⁻¹) :
    Nonempty (GrpObj I) := by
  refine ⟨{ one := u
            mul := m
            inv := v
            one_mul := ?_
            mul_one := ?_
            mul_assoc := ?_
            left_inv := ?_
            right_inv := ?_ }⟩
  all_goals
    rw [← cancel_mono i]
    simp [hu, hm, hv, MonObj.comp_mul, CartesianMonoidalCategory.leftUnitor_hom,
      CartesianMonoidalCategory.rightUnitor_hom, Semigroup.mul_assoc]

end Groups

variable (B : AbelianVariety F) (f : B.toOver ⟶ B.toOver)

lemma image_unit [IsMonHom f] : ∃ u : 𝟙_ (Over (Spec (.of F))) ⟶ imageObj f, u ≫ imageIncl f = 1 := by
  exact ⟨1 ≫ imageQuot f, by rw [Category.assoc, image_fac, MonObj.one_comp]⟩

lemma image_inv [IsMonHom f] : ∃ v : imageObj f ⟶ imageObj f, v ≫ imageIncl f = (imageIncl f)⁻¹ := by
  have := image_closed f
  have := image_quot_dominant f
  refine lift_of_dominant (imageIncl f) (imageQuot f) _ ((𝟙 B.toOver)⁻¹ ≫ imageQuot f) ?_
  rw [GrpObj.comp_inv, image_fac, Category.assoc, image_fac, GrpObj.inv_comp, Category.id_comp]

lemma image_mul [IsMonHom f] :
    ∃ m : imageObj f ⊗ imageObj f ⟶ imageObj f,
      m ≫ imageIncl f = (fst _ _ ≫ imageIncl f) * (snd _ _ ≫ imageIncl f) := by
  have := image_closed f
  have := image_proper f
  have := proper_left (imageQuot f)
  have := image_quot_dominant f
  have := tensor_dominant (imageQuot f)
  refine lift_of_dominant (imageIncl f) (imageQuot f ⊗ₘ imageQuot f) _
    ((fst B.toOver B.toOver * snd B.toOver B.toOver) ≫ imageQuot f) ?_
  simp [MonObj.comp_mul, image_fac, MonObj.mul_comp]

theorem image_data [IsMonHom f] :
    IsProper (imageObj f).hom ∧ Smooth (imageObj f).hom ∧ GeometricallyConnected (imageObj f).hom ∧
    IsClosedImmersion (imageIncl f).left ∧
    ∀ T : Over (Spec (.of F)), ∃ D : Subgroup (T ⟶ B.toOver),
      ∀ x, x ∈ D ↔ ∃ y : T ⟶ imageObj f, y ≫ imageIncl f = x := by
  have hc := image_closed f
  have hp := image_proper f
  have hi := image_integral f
  have hm : Mono (imageIncl f) := Over.mono_of_mono_left _
  obtain ⟨u, hu⟩ := image_unit B f
  obtain ⟨m, hm'⟩ := image_mul B f
  obtain ⟨v, hv⟩ := image_inv B f
  refine ⟨hp, ?_, ?_, hc, subgroup_of_closed_ops _ u hu m hm' v hv⟩
  · let : GrpObj (Over.mk (imageObj f).hom) :=
      (group_of_closed_ops _ u hu m hm' v hv).some
    exact smooth_of_grpObj _
  · constructor
    intro k _ a T p q sq
    have : IsIntegral T := GeometricallyIntegral.geometrically_isIntegral a p q sq
    infer_instance

lemma unique_of_dim_zero {Y : Over (Spec (.of F))} [IsProper Y.hom]
    [GeometricallyIntegral Y.hom] (u : 𝟙_ (Over (Spec (.of F))) ⟶ Y)
    (hd : topologicalKrullDim Y.left ≤ 0) {Z : Over (Spec (.of F))} (a b : Z ⟶ Y) : a = b := by
  have : IsLocallyNoetherian Y.left := LocallyOfFiniteType.isLocallyNoetherian Y.hom
  have : IsIntegral Y.left := GeometricallyIntegral.isIntegral_of_subsingleton Y.hom
  have : IsLocallyArtinian Y.left := IsLocallyArtinian.of_topologicalKrullDim_le_zero hd
  have : Subsingleton Y.left := subsingleton_of_preconnected_totallyDisconnected
  have hu : u.left ≫ Y.hom = 𝟙 _ := Over.w u
  have : IsClosedImmersion u.left := isClosedImmersion_of_comp_eq_id Y.hom u.left hu
  have : Surjective u.left :=
    ⟨fun _ => ⟨IsLocalRing.closedPoint F, Subsingleton.elim _ _⟩⟩
  have : IsIso u.left := isIso_of_isClosedImmersion_of_surjective _
  have : IsIso (u.left ≫ Y.hom) := by rw [hu]; infer_instance
  have : IsIso Y.hom := IsIso.of_isIso_comp_left u.left Y.hom
  ext1
  rw [← cancel_mono Y.hom, Over.w, Over.w]

theorem trivial_of_zero [IsMonHom f] (hd : topologicalKrullDim f.left.image ≤ 0) : f = 1 := by
  have := image_proper f
  have := image_integral f
  obtain ⟨u, hu⟩ := image_unit B f
  rw [← image_fac f, unique_of_dim_zero u hd (imageQuot f) (toUnit B.toOver ≫ u),
    Category.assoc, hu, MonObj.comp_one]

lemma dim_to_nat : topologicalKrullDim B.toOver.left = B.dim :=
  B.isModel_functionField.topologicalKrullDim_eq B.trdeg_functionField

open TopologicalSpace in
lemma surjective_of_full_embedding {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [IrreducibleSpace X] [IrreducibleSpace Y] (i : X → Y) (hi : Topology.IsClosedEmbedding i)
    (hfin : topologicalKrullDim Y < ⊤) (hd : topologicalKrullDim Y ≤ topologicalKrullDim X) :
    Function.Surjective i := by
  let : OrderTop (IrreducibleCloseds X) :=
    { top := ⟨Set.univ, IrreducibleSpace.isIrreducible_univ _, isClosed_univ⟩, le_top := fun _ => Set.subset_univ _ }
  let : OrderTop (IrreducibleCloseds Y) :=
    { top := ⟨Set.univ, IrreducibleSpace.isIrreducible_univ _, isClosed_univ⟩, le_top := fun _ => Set.subset_univ _ }
  have hmono := IrreducibleCloseds.map_strictMono_of_isInducing hi.isInducing
  rw [topologicalKrullDim, ← Order.height_top_eq_krullDim] at hfin
  rw [topologicalKrullDim, topologicalKrullDim, ← Order.height_top_eq_krullDim,
    ← Order.height_top_eq_krullDim] at hd
  have ht : IrreducibleCloseds.map i hi.continuous ⊤ = ⊤ := by
    by_contra hn
    have hx := Order.height_le_height_apply_of_strictMono _ hmono ⊤
    have hl := Order.height_strictMono (lt_top_iff_ne_top.mpr hn)
      ((Order.height_mono le_top).trans_lt (WithBot.coe_lt_coe.mp hfin))
    exact (not_lt_of_ge (WithBot.coe_le_coe.mp hd)) (hx.trans_lt hl)
  rw [← Set.range_eq_univ]
  have he := congrArg (fun z : IrreducibleCloseds Y => (z : Set Y)) ht
  change closure (i '' Set.univ) = Set.univ at he
  rwa [Set.image_univ, hi.isClosed_range.closure_eq] at he

lemma surjective_of_full
    (hd : topologicalKrullDim B.toOver.left ≤ topologicalKrullDim f.left.image) :
    Surjective f.left := by
  have := image_integral f
  have hi : IsIntegral (imageObj f).left :=
    GeometricallyIntegral.isIntegral_of_subsingleton (imageObj f).hom
  have : IsIntegral f.left.image := hi
  have hfin : topologicalKrullDim B.toOver.left < ⊤ := by
    rw [dim_to_nat B]
    exact WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top _)
  have hs := surjective_of_full_embedding f.left.imageι f.left.imageι.isClosedEmbedding hfin hd
  constructor
  intro y
  obtain ⟨z, rfl⟩ := hs y
  have := image_quot_surjective f
  obtain ⟨x, hx⟩ := (imageQuot f).left.surjective z
  exact ⟨x, (congrArg (fun g : B.toOver.left ⟶ B.toOver.left => g x) f.left.toImage_imageι.symm).trans
    (congrArg f.left.imageι hx)⟩

lemma lift_geom_point {X Y : Scheme.{0}} (e : X ⟶ Y) [Surjective e] [LocallyOfFiniteType e]
    {L : Type} [Field L] [IsAlgClosed L] (x : Spec (.of L) ⟶ Y) :
    ∃ y : Spec (.of L) ⟶ X, y ≫ e = x := by
  have : Nonempty (pullback e x : Scheme) :=
    let ⟨z, _⟩ := (pullback.snd e x).surjective (IsLocalRing.closedPoint L)
    ⟨z⟩
  have : JacobsonSpace (pullback e x : Scheme) := LocallyOfFiniteType.jacobsonSpace (pullback.snd e x)
  obtain ⟨z, _, hz⟩ := nonempty_inter_closedPoints (Set.univ_nonempty (α := (pullback e x : Scheme)))
    isClosed_univ.isLocallyClosed
  change IsClosed {z} at hz
  refine ⟨pointOfClosedPoint (pullback.snd e x) z hz ≫ pullback.fst e x, ?_⟩
  rw [Category.assoc, pullback.condition, ← Category.assoc, pointOfClosedPoint_comp, Category.id_comp]

theorem points_surjective_of_full
    (hd : topologicalKrullDim B.toOver.left ≤ topologicalKrullDim f.left.image)
    {L : Type} [Field L] [IsAlgClosed L] (j : F →+* L) :
    Function.Surjective (fun x : B.points j => (Additive.ofMul ((Additive.toMul x) ≫ f) : B.points j)) := by
  have := proper_left f
  have := surjective_of_full B f hd
  intro x
  obtain ⟨y, hy⟩ := lift_geom_point f.left (Additive.toMul x).left
  have hw : y ≫ B.toOver.hom = (AbelianVariety.specOver j).hom := by
    calc
      _ = y ≫ f.left ≫ B.toOver.hom := by rw [Over.w]
      _ = _ := by rw [← Category.assoc, hy, Over.w]
  refine ⟨Additive.ofMul (Over.homMk y hw), ?_⟩
  change Additive.ofMul ((Over.homMk y hw) ≫ f) = Additive.ofMul (Additive.toMul x)
  congr 1
  ext1
  exact hy

def NoSmall (B : AbelianVariety F) : Prop :=
  ¬ ∃ (Y : Over (Spec (.of F))) (i : Y ⟶ B.toOver), IsProper Y.hom ∧ Smooth Y.hom ∧
    GeometricallyConnected Y.hom ∧ 0 < topologicalKrullDim Y.left ∧
    topologicalKrullDim Y.left < topologicalKrullDim B.toOver.left ∧ Mono i ∧
    ∀ T : Over (Spec (.of F)), ∃ D : Subgroup (T ⟶ B.toOver),
      ∀ x, x ∈ D ↔ ∃ y : T ⟶ Y, y ≫ i = x

theorem zero_or_surjective (B : AbelianVariety F) (h : NoSmall B)
    (f : B.toOver ⟶ B.toOver) [IsMonHom f] {L : Type} [Field L] [IsAlgClosed L] (j : F →+* L) :
    f = 1 ∨ Function.Surjective (fun x : B.points j => (Additive.ofMul ((Additive.toMul x) ≫ f) : B.points j)) := by
  rcases le_or_gt (topologicalKrullDim f.left.image) 0 with hd | hd
  · exact Or.inl (trivial_of_zero B f hd)
  right
  apply points_surjective_of_full B f _ j
  by_contra! lt
  obtain ⟨hp, hs, hc, hi, hd'⟩ := image_data B f
  exact h ⟨imageObj f, imageIncl f, hp, hs, hc, hd, lt, Over.mono_of_mono_left _, hd'⟩

end Cyc.DivCase
end
