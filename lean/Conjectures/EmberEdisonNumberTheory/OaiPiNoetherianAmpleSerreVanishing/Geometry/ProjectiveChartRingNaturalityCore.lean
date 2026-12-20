import Conjectures.EmberEdisonNumberTheory.OaiPiStandardProjectiveCharts.Geometry.ProjectiveChartOverlaps

namespace OAI

namespace PiExponentSeshadri.Projective
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite MvPolynomial

local instance projectiveChartRingNaturalityCoreGradedAlgebra (σ R : Type*) [CommSemiring R] :
    GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) :=
  MvPolynomial.gradedAlgebra (σ := σ) (R := R)

variable {R σ : Type*} [CommRing R] (i : σ)

lemma away_chart_preimage_self :
    Proj.awayι (PolyGrade R σ) (X (R := R) i) (poly_X_mem (R := R) i) Nat.zero_lt_one ⁻¹ᵁ
      Proj.basicOpen (PolyGrade R σ) (X (R := R) i) = ⊤ := by
  let f := Proj.awayι (PolyGrade R σ) (X (R := R) i) (poly_X_mem (R := R) i) Nat.zero_lt_one
  have h : f.opensRange = Proj.basicOpen (PolyGrade R σ) (X (R := R) i) :=
    Proj.opensRange_awayι (PolyGrade R σ) (X (R := R) i) (poly_X_mem (R := R) i) Nat.zero_lt_one
  exact (congrArg (fun U : (Proj (PolyGrade R σ)).Opens => f ⁻¹ᵁ U) h.symm).trans
    (Scheme.Hom.preimage_opensRange f)

lemma away_chart_appLE_top :
    (Proj.awayι (PolyGrade R σ) (X (R := R) i) (poly_X_mem (R := R) i) Nat.zero_lt_one).appLE
      (Proj.basicOpen (PolyGrade R σ) (X (R := R) i)) ⊤
      (away_chart_preimage_self (R := R) i).ge =
    (Proj.basicOpen (PolyGrade R σ) (X (R := R) i)).topIso.inv ≫
      (Proj.basicOpenIsoSpec (PolyGrade R σ) (X (R := R) i)
        (poly_X_mem (R := R) i) Nat.zero_lt_one).inv.appTop := by
  let U := Proj.basicOpen (PolyGrade R σ) (X (R := R) i)
  let e := Proj.basicOpenIsoSpec (PolyGrade R σ) (X (R := R) i)
    (poly_X_mem (R := R) i) Nat.zero_lt_one
  change (e.inv ≫ U.ι).appLE U ⊤ _ = U.topIso.inv ≫ e.inv.appTop
  have hι : U.ι.appLE U ⊤ U.ι_preimage_self.ge = U.topIso.inv := by
    simp only [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv] <;>
      congr 1 <;> exact Subsingleton.elim _ _
  have hInv : e.inv.appLE ⊤ ⊤ e.inv.preimage_top.ge = e.inv.appTop :=
    e.inv.appLE_eq_app
  rw [← Scheme.Hom.appLE_comp_appLE e.inv U.ι U ⊤ ⊤
    U.ι_preimage_self.ge e.inv.preimage_top.ge, hι, hInv]

private lemma chartIso_pullback_top {X : Scheme} (U : X.Opens) (A : CommRingCat)
    (e : U.toScheme ≅ Spec A) (g : A ⟶ Γ(X,U))
    (he : e.hom.appTop = (Scheme.ΓSpecIso A).hom ≫ g ≫ U.topIso.inv) :
    g ≫ U.topIso.inv ≫ e.inv.appTop = (Scheme.ΓSpecIso A).inv := by
  apply (cancel_epi (Scheme.ΓSpecIso A).hom).mp
  rw [Iso.hom_inv_id]
  calc
    _ = e.hom.appTop ≫ e.inv.appTop := by rw [he]; simp only [Category.assoc]
    _ = 𝟙 _ := by rw [← Scheme.Hom.comp_appTop, e.inv_hom_id, Scheme.Hom.id_appTop]

lemma awayToSection_pullback_top :
    Proj.awayToSection (PolyGrade R σ) (X (R := R) i) ≫
      (Proj.awayι (PolyGrade R σ) (X (R := R) i) (poly_X_mem (R := R) i) Nat.zero_lt_one).appLE
        (Proj.basicOpen (PolyGrade R σ) (X (R := R) i)) ⊤
        (away_chart_preimage_self (R := R) i).ge =
      (Scheme.ΓSpecIso (CommRingCat.of (PolyChart (R := R) i))).inv := by
  rw [away_chart_appLE_top (R := R) i]
  exact chartIso_pullback_top
    (Proj.basicOpen (PolyGrade R σ) (X (R := R) i)) (CommRingCat.of (PolyChart (R := R) i))
    (Proj.basicOpenIsoSpec (PolyGrade R σ) (X (R := R) i) (poly_X_mem (R := R) i) Nat.zero_lt_one)
    (Proj.awayToSection (PolyGrade R σ) (X (R := R) i))
    (Proj.basicOpenToSpec_app_top (PolyGrade R σ) (X (R := R) i))

local instance chartOpenAlgebra
    (V : (Spec (CommRingCat.of (PolyChart (R := R) i))).Opens) :
    Algebra (PolyChart (R := R) i) Γ(Spec (CommRingCat.of (PolyChart (R := R) i)),V) :=
  AlgebraicGeometry.StructureSheaf.openAlgebra (PolyChart (R := R) i) (op V)

lemma awayToSection_pullback_open (V : (Spec (CommRingCat.of (PolyChart (R := R) i))).Opens)
    (hV : V ≤ Proj.awayι (PolyGrade R σ) (X (R := R) i)
      (poly_X_mem (R := R) i) Nat.zero_lt_one ⁻¹ᵁ Proj.basicOpen (PolyGrade R σ) (X (R := R) i)) :
    Proj.awayToSection (PolyGrade R σ) (X (R := R) i) ≫
      (Proj.awayι (PolyGrade R σ) (X (R := R) i) (poly_X_mem (R := R) i) Nat.zero_lt_one).appLE
        (Proj.basicOpen (PolyGrade R σ) (X (R := R) i)) V hV =
      CommRingCat.ofHom (algebraMap (PolyChart (R := R) i)
        Γ(Spec (CommRingCat.of (PolyChart (R := R) i)),V)) := by
  let A := CommRingCat.of (PolyChart (R := R) i)
  let U := Proj.basicOpen (PolyGrade R σ) (X (R := R) i)
  let f : Spec A ⟶ Proj (PolyGrade R σ) :=
    Proj.awayι (PolyGrade R σ) (X (R := R) i) (poly_X_mem (R := R) i) Nat.zero_lt_one
  let restriction : Γ(Spec A,⊤) ⟶ Γ(Spec A,V) :=
    (Spec A).presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op
  calc
    _ = (Proj.awayToSection (PolyGrade R σ) (X (R := R) i) ≫
          f.appLE U ⊤ (away_chart_preimage_self (R := R) i).ge) ≫ restriction := by
      dsimp only [restriction]
      rw [Category.assoc, f.appLE_map]
    _ = (Scheme.ΓSpecIso A).inv ≫ restriction := by
      rw [awayToSection_pullback_top (R := R) i]
    _ = CommRingCat.ofHom (algebraMap (PolyChart (R := R) i) Γ(Spec A,V)) := by
      exact (Scheme.toOpen_eq A V).symm

private def relabeledSectionIso {Y Z : Scheme} (f : Y ⟶ Z) [IsOpenImmersion f]
    (V U : Z.Opens) (W : Y.Opens) (hU : f.opensRange = U) (hW : f ⁻¹ᵁ V = W) :
    Γ(Y,W) ≅ Γ(Z,U ⊓ V) := by
  have e := IsOpenImmersion.ΓIso f V
  rw [hU, hW] at e
  exact e

private lemma relabeledSectionIso_inv {Y Z : Scheme} (f : Y ⟶ Z) [IsOpenImmersion f]
    (V U : Z.Opens) (W : Y.Opens) (hU : f.opensRange = U) (hW : f ⁻¹ᵁ V = W) :
    (relabeledSectionIso f V U W hU hW).inv = f.appLE (U ⊓ V) W (by
      rw [← hU, ← hW, ← f.image_preimage_eq_opensRange_inf, f.preimage_image_eq]) := by
  subst U
  subst W
  exact IsOpenImmersion.ΓIso_inv f V

lemma chartFiniteSectionRingEquiv_restrict (s : Finset σ) (a : PolyChart (R := R) i) :
    chartFiniteSectionRingEquiv (R := R) i s
      ((Proj (PolyGrade R σ)).presheaf.map (homOfLE inf_le_left).op
        (Proj.awayToSection (PolyGrade R σ) (X (R := R) i) a)) =
      algebraMap (PolyChart (R := R) i) _ a := by
  let A := CommRingCat.of (PolyChart (R := R) i)
  let P := Proj (PolyGrade R σ)
  let U : P.Opens := Proj.basicOpen (PolyGrade R σ) (X (R := R) i)
  let V : P.Opens := s.inf fun j => Proj.basicOpen (PolyGrade R σ) (X (R := R) j)
  let z : PolyChart (R := R) i := ∏ j ∈ s, chartCoordinate (R := R) i j
  let W : (Spec A).Opens := PrimeSpectrum.basicOpen z
  let f : Spec A ⟶ P :=
    Proj.awayι (PolyGrade R σ) (X (R := R) i) (poly_X_mem (R := R) i) Nat.zero_lt_one
  have hU : f.opensRange = U :=
    Proj.opensRange_awayι (PolyGrade R σ) (X (R := R) i) (poly_X_mem (R := R) i) Nat.zero_lt_one
  have hW : f ⁻¹ᵁ V = W := coordinate_finset_preimage (R := R) i s
  letI : Algebra (PolyChart (R := R) i) Γ(Spec A,W) :=
    AlgebraicGeometry.StructureSheaf.openAlgebra (PolyChart (R := R) i) (op W)
  letI : IsLocalization.Away z Γ(Spec A,W) :=
    AlgebraicGeometry.StructureSheaf.IsLocalization.to_basicOpen (PolyChart (R := R) i) z
  let E := IsLocalization.algEquiv (Submonoid.powers z) Γ(Spec A,W) (Localization.Away z)
  let restriction : Γ(P,U) ⟶ Γ(P,U ⊓ V) :=
    P.presheaf.map (homOfLE (show U ⊓ V ≤ U from inf_le_left)).op
  let sections : A ⟶ Γ(P,U) := Proj.awayToSection (PolyGrade R σ) (X (R := R) i)
  let overlap := relabeledSectionIso f V U W hU hW
  have hPullback : sections ≫ restriction ≫ overlap.inv =
      CommRingCat.ofHom (algebraMap (PolyChart (R := R) i) Γ(Spec A,W)) := by
    dsimp only [restriction, overlap]
    rw [relabeledSectionIso_inv f V U W hU hW, f.map_appLE]
    exact awayToSection_pullback_open (R := R) i W _
  change E (overlap.inv (restriction (sections a))) = _
  calc
    _ = E (algebraMap (PolyChart (R := R) i) Γ(Spec A,W) a) := by
      apply congrArg E
      have happly := congrArg (fun g : A ⟶ Γ(Spec A,W) => g a) hPullback
      simp only [CommRingCat.comp_apply] at happly
      exact happly.trans (CommRingCat.ofHom_apply
        (algebraMap (PolyChart (R := R) i) Γ(Spec A,W)) a)
    _ = _ := E.commutes a

lemma chartFinitePolynomialRingEquiv_restrict (s : Finset σ) (a : PolyChart (R := R) i) :
    chartFinitePolynomialRingEquiv (R := R) i s
      ((Proj (PolyGrade R σ)).presheaf.map (homOfLE inf_le_left).op
        (Proj.awayToSection (PolyGrade R σ) (X (R := R) i) a)) =
      algebraMap (MvPolynomial (ChartVariables i) R) _ (chartToPoly (R := R) i a) := by
  rw [chartFinitePolynomialRingEquiv, RingEquiv.trans_apply,
    chartFiniteSectionRingEquiv_restrict (R := R) i s a]
  exact IsLocalization.ringEquivOfRingEquiv_eq _ a

lemma chartFinitePolynomialRingEquiv_restrict_poly (s : Finset σ)
    (p : MvPolynomial (ChartVariables i) R) :
    chartFinitePolynomialRingEquiv (R := R) i s
      ((Proj (PolyGrade R σ)).presheaf.map (homOfLE inf_le_left).op
        (Proj.awayToSection (PolyGrade R σ) (X (R := R) i) (polyToChart (R := R) i p))) =
      algebraMap (MvPolynomial (ChartVariables i) R) _ p := by
  rw [chartFinitePolynomialRingEquiv_restrict (R := R) i s]
  have h := RingHom.congr_fun (chartToPoly_comp_polyToChart (R := R) i) p
  change chartToPoly (R := R) i (polyToChart (R := R) i p) = p at h
  rw [h]

end
end PiExponentSeshadri.Projective

end OAI
