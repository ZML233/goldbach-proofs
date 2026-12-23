import Mathlib

/-!
A direct transfer of the *rational* torsion statement in
lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
The uniform bound is stated explicitly as an input. No assumption
on CM fields, descent from a chosen algebraic closure, or coordinates
of individual abelian varieties is needed for the transfer.
-/

/-!
A smooth, geometrically connected morphism is geometrically integral.

For a smooth affine algebra over an algebraically closed field, center the
coordinates of a presentation at a closed point. Formal smoothness splits
the quotient map after completion at the relations. Passage to the power
series ring gives a prime ideal of the affine algebra. Krull intersection
provides a single element outside the point annihilating the entire prime,
so the point has a reduced irreducible open neighborhood. We then use
connectedness and descend from the algebraic closure.
-/

noncomputable section

namespace MerelBridge

universe w

open AdicCompletion (AdicCauchySequence evalₐ evalOneₐ mk mk_surjective liftRingHom evalₐ_liftRingHom evalₐ_mk kerProj)

section Comparison

variable {R : Type*} [CommRing R] {I J : Ideal R}

private def evalAt (h : I ≤ J) (n : ℕ) :
    AdicCompletion I R →+* R ⧸ J ^ n :=
  (Ideal.Quotient.factor (Ideal.pow_right_mono h n)).comp
    (evalₐ I n).toRingHom

private theorem evalAt_mk (h : I ≤ J) (n : ℕ) (x : AdicCauchySequence I R) :
    evalAt h n (mk I R x) = Ideal.Quotient.mk _ (x.val n) := by
  simp [evalAt]

private theorem evalAt_compat (h : I ≤ J) {m n : ℕ} (hmn : m ≤ n) :
    (Ideal.Quotient.factorPow J hmn).comp (evalAt h n) = evalAt h m := by
  apply RingHom.ext
  intro x
  obtain ⟨x, rfl⟩ := mk_surjective I R x
  rw [RingHom.comp_apply, evalAt_mk, evalAt_mk]
  exact congrArg (Ideal.Quotient.factor (Ideal.pow_right_mono h m))
    (AdicCompletion.Ideal.mk_eq_mk I hmn x)

private def compareCompletion (h : I ≤ J) : AdicCompletion I R →+* AdicCompletion J R :=
  liftRingHom J (evalAt h) (evalAt_compat h)

private theorem small_of_compare_eq_zero {k A : Type*} [CommRing k] [CommRing A]
    [Algebra k R] [Algebra k A] {f : R →ₐ[k] A} (hf : Function.Surjective f)
    (h : RingHom.ker f ≤ J) (x : AdicCompletion (RingHom.ker f) R)
    (hx : compareCompletion h x = 0) (n : ℕ) :
    kerProj hf x ∈ (J.map f) ^ n := by
  obtain ⟨x, rfl⟩ := mk_surjective (RingHom.ker f) R x
  have aux := congrArg (evalₐ J (n + 1)) hx
  rw [map_zero, compareCompletion, evalₐ_liftRingHom, evalAt_mk,
    Ideal.Quotient.eq_zero_iff_mem] at aux
  have h1 : kerProj hf (mk _ _ x) = f (x.val (n+1)) := by
    change (Ideal.quotientKerAlgEquivOfSurjective hf) (evalOneₐ _ (mk _ _ x)) = _
    rw [evalOneₐ, AlgHom.comp_apply, evalₐ_mk, ← AdicCompletion.Ideal.mk_eq_mk _
      (Nat.le_add_left 1 n)]
    rfl
  rw [h1, ← Ideal.map_pow]
  exact Ideal.mem_map_of_mem f (Ideal.pow_le_pow_right n.le_succ aux)

end Comparison

section Center

open MvPolynomial

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]

private theorem origin_ideal (σ : Type*) :
    vanishingIdeal k ({fun _ : σ => (0 : k)} : Set (σ → k)) = idealOfVars σ k := by
  classical
  rw [idealOfVars, ← Set.image_univ, span_X_image_eq_ker_aeval_ite_mem]
  have h : (aeval (fun x : σ => if x ∈ (Set.univ : Set σ)ᶜ then X x else 0) :
        MvPolynomial σ k →ₐ[k] MvPolynomial σ k) =
      (Algebra.ofId k (MvPolynomial σ k)).comp (aeval (fun _ : σ => (0 : k))) := by
    ext
    simp
  ext p
  rw [mem_vanishingIdeal_singleton_iff, RingHom.mem_ker, h, AlgHom.comp_apply]
  simp

private theorem centered [IsAlgClosed k] [Algebra.FiniteType k A]
    (m : Ideal A) (hm : m.IsMaximal) :
    ∃ (n : ℕ) (f : MvPolynomial (Fin n) k →ₐ[k] A), Function.Surjective f ∧
      m.comap f = idealOfVars (Fin n) k := by
  obtain ⟨n, f, hf⟩ := (Algebra.FiniteType.iff_quotient_mvPolynomial'' (R := k)
    (S := A)).mp inferInstance
  obtain ⟨z, hz⟩ := eq_vanishingIdeal_singleton_of_isMaximal k
    (show (m.comap f).IsMaximal from Ideal.comap_isMaximal_of_surjective f hf)
  let t : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k :=
    aeval fun i => X i - C (z i)
  have ht : Function.Surjective t := by
    let u : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k :=
      aeval fun i => X i + C (z i)
    have heq : t.comp u = AlgHom.id _ _ := by ext; simp [t, u]
    exact fun x => ⟨u x, DFunLike.congr_fun heq x⟩
  have ht0 : (aeval z).comp t = aeval (fun _ => (0 : k)) := by ext; simp [t]
  refine ⟨n, f.comp t, hf.comp ht, ?_⟩
  rw [← origin_ideal]
  ext p
  change t p ∈ m.comap f ↔ _
  rw [hz, mem_vanishingIdeal_singleton_iff, mem_vanishingIdeal_singleton_iff]
  exact iff_of_eq (congrArg (· = 0) (DFunLike.congr_fun ht0 p))

end Center

section Kernel

open MvPolynomial

private theorem prime_under (k : Type*) [Field k] [IsAlgClosed k]
    {A : Type*} [CommRing A] [Algebra k A] [Algebra.Smooth k A]
    (p : Ideal A) (hp : p ≠ ⊤) :
    ∃ q : Ideal A, q.IsPrime ∧ ∃ s ∉ p, ∀ x ∈ q, s * x = 0 := by
  obtain ⟨m, hm, hpm⟩ := Ideal.exists_le_maximal p hp
  obtain ⟨n, f, hf, hfm⟩ := centered (k := k) m hm
  have h : RingHom.ker f ≤ idealOfVars (Fin n) k := by
    rw [← hfm]
    intro a ha
    rw [Ideal.mem_comap, RingHom.mem_ker.mp ha]
    exact m.zero_mem
  obtain ⟨g, hg⟩ := Algebra.FormallySmooth.exists_kerProj_comp_eq_id f hf
  let φ := ((MvPowerSeries.toAdicCompletionAlgEquiv (Fin n) k).symm.toRingHom.comp
    (compareCompletion h)).comp g.toRingHom
  let N : Submodule A A := ⨅ i : ℕ, m ^ i • ⊤
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k _
  have hN : N ≤ m • N := by
    intro x hx
    obtain ⟨r, hr⟩ := (m.mem_iInf_smul_pow_eq_bot_iff x).mp hx
    exact hr ▸ (show r.val • x ∈ m • N from Submodule.smul_mem_smul r.property hx)
  obtain ⟨r, hr, hr'⟩ :=
    Submodule.exists_mem_and_smul_eq_self_of_fg_of_le_smul m N (IsNoetherian.noetherian N) hN
  refine ⟨RingHom.ker φ, RingHom.ker_isPrime _, 1 - r, ?_, ?_⟩
  · intro he
    exact hm.isPrime.one_notMem (by simpa using m.add_mem (hpm he) hr)
  intro x hx
  have hx0 : compareCompletion h (g x) = 0 := by
    apply (MvPowerSeries.toAdicCompletionAlgEquiv (Fin n) k).symm.injective
    rw [map_zero]
    exact RingHom.mem_ker.mp hx
  have hxN : x ∈ N := by
    simp only [N, Submodule.mem_iInf]
    intro i
    have hi := small_of_compare_eq_zero hf h (g x) hx0 i
    have hge : kerProj hf (g x) = x := DFunLike.congr_fun hg x
    rw [hge, ← hfm, Ideal.map_comap_of_surjective _ hf] at hi
    simpa using hi
  rw [sub_mul, one_mul, ← smul_eq_mul, hr' x hxN, sub_self]

end Kernel

section Neighborhoods

private def HasPatches (T : Type*) [TopologicalSpace T] :=
  ∀ x : T, ∃ U : Set T, IsOpen U ∧ x ∈ U ∧ IsPreirreducible U

private lemma connected_patches {T : Type*} [TopologicalSpace T] [ConnectedSpace T]
    (h : HasPatches T) : IrreducibleSpace T := by
  have : PreirreducibleSpace T := by
    rw [preirreducibleSpace_iff_open_dense]
    intro U hu hne
    have ho : IsOpen (closure U) := by
      apply isOpen_iff_forall_mem_open.mpr
      intro x hx
      obtain ⟨V, hv, xv, hir⟩ := h x
      have hint := (mem_closure_iff.mp hx) V hv xv
      exact ⟨V, (subset_closure_inter_of_isPreirreducible_of_isOpen hir hu hint).trans
        (closure_mono Set.inter_subset_right), hv, xv⟩
    exact dense_iff_closure_eq.mpr (IsClopen.eq_univ ⟨isClosed_closure, ho⟩
      (hne.mono subset_closure))
  exact { toNonempty := inferInstance }

open AlgebraicGeometry CategoryTheory

private theorem affine_piece {k : Type w} [Field k] [IsAlgClosed k] {R : CommRingCat.{w}}
    (f : Spec R ⟶ Spec (.of k)) [Smooth f] :
    AlgebraicGeometry.IsReduced (Spec R) ∧ HasPatches (Spec R) := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective f
  let _ : Algebra k R := φ.hom.toAlgebra
  have : Algebra.Smooth k R :=
    (HasRingHomProperty.Spec_iff (P := @Smooth)).mp ‹Smooth (Spec.map φ)›
  constructor
  · rw [affine_isReduced_iff]
    constructor
    rintro x ⟨n, hn⟩
    apply eq_zero_of_localization
    intro m hm
    obtain ⟨q, hq, s, hs, h⟩ := prime_under k m hm.ne_top
    exact (IsLocalization.map_eq_zero_iff m.primeCompl (Localization.AtPrime m) x).mpr
      ⟨⟨s, hs⟩, h x (hq.mem_of_pow_mem n (hn.symm ▸ q.zero_mem))⟩
  · change HasPatches (PrimeSpectrum R)
    intro p
    obtain ⟨q, hq, s, hs, h⟩ := prime_under k p.asIdeal p.isPrime.ne_top
    let y : PrimeSpectrum R := ⟨q, hq⟩
    let U := PrimeSpectrum.basicOpen s
    refine ⟨U, U.isOpen, hs, (isPreirreducible_singleton (x := y)).closure.open_subset
      U.isOpen ?_⟩
    rw [PrimeSpectrum.closure_singleton]
    intro z hz
    exact fun x hx => (z.isPrime.mem_or_mem
      (show s * x ∈ z.asIdeal by rw [h x hx]; exact z.asIdeal.zero_mem)).resolve_left hz

end Neighborhoods

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

theorem integral_over_closed {k : Type w} [Field k] [IsAlgClosed k]
    {X : Scheme} (f : X ⟶ Spec (.of k)) [Smooth f] [ConnectedSpace X] :
    AlgebraicGeometry.IsIntegral X := by
  have aux (i : X.affineCover.I₀) :
      AlgebraicGeometry.IsReduced (X.affineCover.X i) ∧ HasPatches (X.affineCover.X i) :=
    @affine_piece k _ _ _ (X.affineCover.f i ≫ f) (smooth_comp (X.affineCover.f i) f)
  have : ∀ i, AlgebraicGeometry.IsReduced (X.affineCover.X i) := fun i => (aux i).1
  have : AlgebraicGeometry.IsReduced X := .of_openCover X X.affineCover
  have : IrreducibleSpace X := by
    apply connected_patches
    intro x
    obtain ⟨i, y, rfl⟩ := X.affineCover.exists_eq x
    obtain ⟨U, hu, hy, hir⟩ := (aux i).2 y
    exact ⟨X.affineCover.f i '' U, (X.affineCover.f i).isOpenMap U hu,
      ⟨y, hy, rfl⟩, hir.image _ (X.affineCover.f i).continuous.continuousOn⟩
  exact isIntegral_of_irreducibleSpace_of_isReduced _

theorem integral_over_field {k : Type w} [Field k]
    {X : Scheme} (f : X ⟶ Spec (.of k)) [Smooth f] [GeometricallyConnected f] :
    AlgebraicGeometry.IsIntegral X := by
  let L := AlgebraicClosure k
  let g : Spec (.of L) ⟶ Spec (.of k) :=
    Spec.map (CommRingCat.ofHom (algebraMap k L))
  have : Surjective g := ⟨fun _ => ⟨Classical.arbitrary _, Subsingleton.elim _ _⟩⟩
  have : IsSchemeTheoreticallyDominant g := IsSchemeTheoreticallyDominant.of_isDominant g
  have : ConnectedSpace ↥(pullback f g) :=
    GeometricallyConnected.connectedSpace_of_subsingleton (pullback.snd f g)
  have : AlgebraicGeometry.IsIntegral (pullback f g) :=
    integral_over_closed (pullback.snd f g)
  have : IrreducibleSpace X := Function.Surjective.irreducibleSpace
    (pullback.fst f g).continuous ((surjective_iff _).mp inferInstance)
  have : AlgebraicGeometry.IsReduced X :=
    IsSchemeTheoreticallyDominant.isReduced (pullback.fst f g)
  exact isIntegral_of_irreducibleSpace_of_isReduced _

theorem geom_integral {X Y : Scheme.{w}} (f : X ⟶ Y) [Smooth f] [GeometricallyConnected f] :
    GeometricallyIntegral f := by
  constructor
  intro k _ u Z f' g' sq
  have : Smooth g' := MorphismProperty.of_isPullback (P := @Smooth) sq inferInstance
  have : GeometricallyConnected g' :=
    MorphismProperty.of_isPullback (P := @GeometricallyConnected) sq inferInstance
  exact integral_over_field g'

end MerelBridge

end

/-!
A bridge between additive point functors and the group objects used in the
AAC torsion formulation. No uniform boundedness hypothesis is proved here.
-/

noncomputable section

namespace MerelBridge

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj

universe v u

section Internal

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
    (X : C) (G : ∀ Y : C, AddCommGroup (Y ⟶ X))

abbrev Natural : Prop :=
  ∀ (Y Z : C) (f : Y ⟶ Z) (u v : Z ⟶ X),
    f ≫ (@Add.add _ (G Z).toAdd u v) = @Add.add _ (G Y).toAdd (f ≫ u) (f ≫ v)

def toGrp (h : Natural X G) : Grp C := by
  letI (Y : C) : AddCommGroup (Y ⟶ X) := G Y
  have ha : ∀ (Y Z : C) (f : Y ⟶ Z) (u v : Z ⟶ X), f ≫ (u + v) = f ≫ u + f ≫ v := h
  have hz : ∀ {Y Z : C} (f : Y ⟶ Z), f ≫ (0 : Z ⟶ X) = 0 := by
    intro Y Z f
    exact (AddMonoidHom.mk' (fun g : Z ⟶ X ↦ f ≫ g) (h Y Z f)).map_zero
  exact @Grp.mk C _ _ X {
    one := 0
    mul := fst X X + snd X X
    inv := -(𝟙 X)
    one_mul := by
      rw [ha, whiskerRight_fst, whiskerRight_snd, hz, zero_add,
        CartesianMonoidalCategory.leftUnitor_hom]
    mul_one := by
      rw [ha, whiskerLeft_fst, whiskerLeft_snd, hz, add_zero,
        CartesianMonoidalCategory.rightUnitor_hom]
    mul_assoc := by
      simp only [ha, whiskerRight_fst, whiskerRight_snd, whiskerLeft_fst, whiskerLeft_snd,
        associator_hom_fst, associator_hom_snd_fst, associator_hom_snd_snd, add_assoc]
    left_inv := by rw [ha, lift_fst, lift_snd, neg_add_cancel, hz]
    right_inv := by rw [ha, lift_fst, lift_snd, add_neg_cancel, hz]
  }

variable (h : Natural X G)

theorem toGrp_mul (Y : C) (x y : Y ⟶ (toGrp X G h).X) :
    x * y = @Add.add _ (G Y).toAdd x y := by
  change Y ⟶ X at x y
  exact (h Y (X ⊗ X) (lift x y) (fst X X) (snd X X)).trans
    (congrArg₂ (@Add.add _ (G Y).toAdd) (lift_fst x y) (lift_snd x y))

theorem toGrp_one (Y : C) :
    letI := G Y
    (1 : Y ⟶ (toGrp X G h).X) = (0 : Y ⟶ X) := by
  let (Z : C) : AddCommGroup (Z ⟶ X) := G Z
  exact (AddMonoidHom.mk' (fun g : 𝟙_ C ⟶ X ↦ toUnit Y ≫ g)
    (h Y (𝟙_ C) (toUnit Y))).map_zero

theorem toGrp_pow (Y : C) (x : Y ⟶ (toGrp X G h).X) (n : ℕ) :
    letI := G Y
    x ^ n = n • (@id (Y ⟶ X) x) := by
  let _ := G Y
  induction n with
  | zero => rw [pow_zero, zero_smul]; exact toGrp_one X G h Y
  | succ n ih =>
    rw [pow_succ, toGrp_mul, succ_nsmul]
    exact congrArg (fun y => @Add.add _ (G Y).toAdd y x) ih

def torsion (A : Grp C) (Y : C) : Set (Y ⟶ A.X) := {x | IsOfFinOrder x}

def additiveTorsion (Y : C) : Set (Y ⟶ X) :=
  letI := G Y
  {x | IsOfFinAddOrder x}

theorem toGrp_torsion (Y : C) :
    torsion (toGrp X G h) Y = additiveTorsion X G Y := by
  let _ := G Y
  ext x
  change IsOfFinOrder (x : Y ⟶ (toGrp X G h).X) ↔ IsOfFinAddOrder (@id (Y ⟶ X) x)
  rw [isOfFinOrder_iff_pow_eq_one, isOfFinAddOrder_iff_nsmul_eq_zero]
  exact exists_congr fun n => and_congr_right fun _ =>
    iff_of_eq (congrArg₂ Eq (toGrp_pow X G h Y x n) (toGrp_one X G h Y))

end Internal

open AlgebraicGeometry

section Points

variable {K : Type} [Field K]

abbrev rationalSource (K : Type) [Field K] : Over (Spec (.of K)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (RingHom.id K)))

theorem rationalSource_eq (K : Type) [Field K] :
    rationalSource K = Over.mk (𝟙 (Spec (.of K))) :=
  congrArg (fun f : Spec (.of K) ⟶ Spec (.of K) => Over.mk f) (Spec.map_id _)

theorem torsion_count (X : Over (Spec (.of K))) (G : ∀ Y, AddCommGroup (Y ⟶ X))
    (h : Natural X G) :
    (torsion (toGrp X G h) (rationalSource K)).encard =
      (additiveTorsion X G (Over.mk (𝟙 (Spec (.of K))))).encard := by
  rw [toGrp_torsion, rationalSource_eq]
  rfl

def torsion_equiv (X : Over (Spec (.of K))) (G : ∀ Y, AddCommGroup (Y ⟶ X))
    (h : Natural X G) :
    ↥(torsion (toGrp X G h) (rationalSource K)) ≃
      ↥(additiveTorsion X G (Over.mk (𝟙 (Spec (.of K))))) :=
  Equiv.cast (by rw [toGrp_torsion, rationalSource_eq]; rfl)

end Points

theorem order_le_torsion {H : Type*} [AddCommGroup H] (x : H) (hx : IsOfFinAddOrder x) :
    (addOrderOf x : ENat) ≤ ({y : H | IsOfFinAddOrder y} : Set H).encard := by
  have e := Set.encard_le_encard_of_injOn (s := Set.univ) (t := {y : H | IsOfFinAddOrder y})
    (f := fun i : Fin (addOrderOf x) => i.val • x)
    (fun _ _ => hx.nsmul) (by
      intro i _ j _ hij
      exact Fin.ext <| (Nat.mod_eq_of_lt i.isLt).symm.trans
        ((show i.val % addOrderOf x = j.val % addOrderOf x from
          nsmul_eq_nsmul_iff_modEq.mp hij).trans (Nat.mod_eq_of_lt j.isLt)))
  simpa [Set.encard_univ, ENat.card_eq_coe_fintype_card] using e



end MerelBridge
end

open CategoryTheory AlgebraicGeometry MonObj NumberField Module
open MerelBridge

namespace DirectTransfer

/-- Same type as Theorems.torsion_conjecture after generalizing g and d. -/
def RationalTorsion : Prop :=
  ∀ g d : ℕ,
    ∃ B : ℕ, ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ d →
      ∀ (A : Over (Spec (.of K))) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom],
        topologicalKrullDim A.left ≤ g →
        {P : Over.mk (𝟙 (Spec (.of K))) ⟶ A | IsOfFinOrder P}.encard ≤ B

/-- L-goldbach-ogp15-merel. -/
def Merel : Prop := by
  classical
  exact
    ∀ d : ℕ, 1 ≤ d → ∃ B : ℕ, ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K ≤ d →
    let S := AlgebraicGeometry.Spec (CommRingCat.of K)
    let O := CategoryTheory.Over S
    let H := fun X Y : O => Quiver.Hom X Y
    let m := fun {X Y Z : O} (f : H X Y) (g : H Y Z) => CategoryTheory.CategoryStruct.comp f g
    let pt : O := CategoryTheory.Over.mk (CategoryTheory.CategoryStruct.id S)
    let AV := fun (X : O) (G : ∀ Y : O, AddCommGroup (H Y X)) =>
      AlgebraicGeometry.IsProper X.hom ∧ AlgebraicGeometry.Smooth X.hom ∧ AlgebraicGeometry.GeometricallyConnected X.hom ∧
      ∀ (Y Z : O) (f : H Y Z) (u v : H Z X), m f (@Add.add _ (G Z).toAdd u v) = @Add.add _ (G Y).toAdd (m f u) (m f v)
    ∀ (X : O) (G : ∀ Y : O, AddCommGroup (H Y X)), AV X G →
    topologicalKrullDim X.left = 2 →
    letI : AddCommGroup (H pt X) := G pt
    Set.encard {x : H pt X | IsOfFinAddOrder x} ≤ (B : ENat)

/-- L-goldbach-ogp15-merel-order. -/
def MerelOrder : Prop := by
  classical
  exact
    ∀ d : ℕ, 1 ≤ d → ∃ B : ℕ, ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K ≤ d →
    let S := AlgebraicGeometry.Spec (CommRingCat.of K)
    let O := CategoryTheory.Over S
    let H := fun X Y : O => Quiver.Hom X Y
    let m := fun {X Y Z : O} (f : H X Y) (g : H Y Z) => CategoryTheory.CategoryStruct.comp f g
    let pt : O := CategoryTheory.Over.mk (CategoryTheory.CategoryStruct.id S)
    let AV := fun (X : O) (G : ∀ Y : O, AddCommGroup (H Y X)) =>
      AlgebraicGeometry.IsProper X.hom ∧ AlgebraicGeometry.Smooth X.hom ∧ AlgebraicGeometry.GeometricallyConnected X.hom ∧
      ∀ (Y Z : O) (f : H Y Z) (u v : H Z X), m f (@Add.add _ (G Z).toAdd u v) = @Add.add _ (G Y).toAdd (m f u) (m f v)
    ∀ (X : O) (G : ∀ Y : O, AddCommGroup (H Y X)), AV X G →
    topologicalKrullDim X.left = 2 →
    letI : AddCommGroup (H pt X) := G pt
    ∀ x : H pt X, IsOfFinAddOrder x → addOrderOf x ≤ B

/-- L-goldbach-ogp15-rational. -/
def Rational : Prop := by
  classical
  exact
    ∀ g d : ℕ, 2 ≤ g → 1 ≤ d → ∃ B : ℕ, ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K ≤ d →
    let S := AlgebraicGeometry.Spec (CommRingCat.of K)
    let O := CategoryTheory.Over S
    let H := fun X Y : O => Quiver.Hom X Y
    let m := fun {X Y Z : O} (f : H X Y) (g : H Y Z) => CategoryTheory.CategoryStruct.comp f g
    let pt : O := CategoryTheory.Over.mk (CategoryTheory.CategoryStruct.id S)
    let AV := fun (X : O) (G : ∀ Y : O, AddCommGroup (H Y X)) =>
      AlgebraicGeometry.IsProper X.hom ∧ AlgebraicGeometry.Smooth X.hom ∧ AlgebraicGeometry.GeometricallyConnected X.hom ∧
      ∀ (Y Z : O) (f : H Y Z) (u v : H Z X), m f (@Add.add _ (G Z).toAdd u v) = @Add.add _ (G Y).toAdd (m f u) (m f v)
    let Sbar := AlgebraicGeometry.Spec (CommRingCat.of (AlgebraicClosure K))
    let π := AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))
    let geom : O := CategoryTheory.Over.mk π
    let aut := H geom geom
    let action := fun (σ : aut) (X : O) (x : H geom X) => m σ x
    let Scalar := fun (X : O) (G : ∀ Y : O, AddCommGroup (H Y X)) =>
      ∀ e : ∀ (Y : O), H Y geom → H Y X → H Y X,
        (∀ (Y : O) (h : H Y geom) (u v : H Y X), e Y h (@Add.add _ (G Y).toAdd u v) = @Add.add _ (G Y).toAdd (e Y h u) (e Y h v)) →
        (∀ (Y Z : O) (f : H Y Z) (h : H Z geom) (u : H Z X), m f (e Z h u) = e Y (m f h) (m f u)) →
        ∃ n : ℤ, ∀ (Y : O) (h : H Y geom) (u : H Y X), letI := G Y; e Y h u = n • u
    ∀ (X : O) (G : ∀ Y : O, AddCommGroup (H Y X)), AV X G →
    topologicalKrullDim X.left = (g : WithBot ENat) → Scalar X G →
    letI := G pt
    Set.encard {x : H pt X | IsOfFinAddOrder x} ≤ (B : ENat)

/-- L-erdos-merel-all-dimensions. -/
def AllDimensions : Prop := by
  classical
  exact
    ∀ g d : ℕ, 1 ≤ g → 1 ≤ d → ∃ B : ℕ, ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K ≤ d →
    let S := AlgebraicGeometry.Spec (CommRingCat.of K)
    let O := CategoryTheory.Over S
    let H := fun X Y : O => Quiver.Hom X Y
    let m := fun {X Y Z : O} (f : H X Y) (g : H Y Z) => CategoryTheory.CategoryStruct.comp f g
    let pt : O := CategoryTheory.Over.mk (CategoryTheory.CategoryStruct.id S)
    let AV := fun (X : O) (G : ∀ Y : O, AddCommGroup (H Y X)) =>
      AlgebraicGeometry.IsProper X.hom ∧ AlgebraicGeometry.Smooth X.hom ∧ AlgebraicGeometry.GeometricallyConnected X.hom ∧
      ∀ (Y Z : O) (f : H Y Z) (u v : H Z X), m f (@Add.add _ (G Z).toAdd u v) = @Add.add _ (G Y).toAdd (m f u) (m f v)
    ∀ (X : O) (G : ∀ Y : O, AddCommGroup (H Y X)), AV X G →
    topologicalKrullDim X.left = g →
    letI : AddCommGroup (H pt X) := G pt
    Set.encard {x : H pt X | IsOfFinAddOrder x} ≤ (B : ENat)

/-- L-erdos-merel-simple-annihilator. -/
def SimpleAnnihilator : Prop := by
  classical
  exact
    ∀ g d : ℕ, 1 ≤ g → 1 ≤ d → ∃ N : ℕ, 1 ≤ N ∧
    ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K ≤ d →
    let S := AlgebraicGeometry.Spec (CommRingCat.of K)
    let O := CategoryTheory.Over S
    let H := fun X Y : O => Quiver.Hom X Y
    let m := fun {X Y Z : O} (f : H X Y) (g : H Y Z) => CategoryTheory.CategoryStruct.comp f g
    let pt : O := CategoryTheory.Over.mk (CategoryTheory.CategoryStruct.id S)
    let AV := fun (X : O) (G : ∀ Y : O, AddCommGroup (H Y X)) =>
      AlgebraicGeometry.IsProper X.hom ∧ AlgebraicGeometry.Smooth X.hom ∧ AlgebraicGeometry.GeometricallyConnected X.hom ∧
      ∀ (Y Z : O) (f : H Y Z) (u v : H Z X), m f (@Add.add _ (G Z).toAdd u v) = @Add.add _ (G Y).toAdd (m f u) (m f v)
    ∀ (X : O) (G : ∀ Y : O, AddCommGroup (H Y X)), AV X G →
    topologicalKrullDim X.left = g →
    let q : O := CategoryTheory.Over.mk (AlgebraicGeometry.Spec.map
      (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))
    letI : AddCommGroup (H q X) := G q
    let sub := ∃ (h : ℕ), 1 ≤ h ∧ h < g ∧
      ∃ (Y : O) (p : H Y q) (i : H Y X),
        AlgebraicGeometry.IsProper p.left ∧ AlgebraicGeometry.Smooth p.left ∧
        AlgebraicGeometry.GeometricallyConnected p.left ∧ topologicalKrullDim Y.left = h ∧
        (∀ T : O, Function.Injective (fun y : H T Y => (m y p, m y i))) ∧
        ∀ (T : O) (t : H T q),
          letI := G T
          ∃ D : AddSubgroup (H T X), ∀ x, (x ∈ D ↔ ∃ y : H T Y, m y p = t ∧ m y i = x)
    ¬ sub →
    letI := G pt
    ∀ x : H pt X, IsOfFinAddOrder x → N • x = 0

/-- A bound uniform in dimension and degree transfers to the additive point functor. -/
theorem all_of_torsion (input : RationalTorsion) : AllDimensions := by
  intro g d _ _
  obtain ⟨B, hB⟩ := input g d
  refine ⟨B, ?_⟩
  intro K _ _ hK
  dsimp only
  intro X G hv hd
  have hp : IsProper X.hom := hv.1
  have hs : Smooth X.hom := hv.2.1
  have hc : GeometricallyConnected X.hom := hv.2.2.1
  have hi : GeometricallyIntegral X.hom := geom_integral X.hom
  let A := toGrp X G hv.2.2.2
  have ht : (torsion A (Over.mk (𝟙 (Spec (.of K))))).encard ≤ B :=
    @hB K _ _ hK A.X inferInstance hp hi hd.le
  rw [toGrp_torsion] at ht
  exact ht

theorem merel_order_of_count (h : Merel) : MerelOrder := by
  intro d hd
  obtain ⟨B, hB⟩ := h d hd
  refine ⟨B, ?_⟩
  intro K _ _ hdim
  dsimp only
  intro X G hX hdX x hx
  let _ := G (Over.mk (𝟙 (Spec (.of K))))
  exact_mod_cast (order_le_torsion x hx).trans (hB K hdim X G hX hdX)

theorem simple_of_all (h : AllDimensions) : SimpleAnnihilator := by
  intro g d hg hd
  obtain ⟨B, hB⟩ := h g d hg hd
  refine ⟨Nat.factorial B, Nat.factorial_pos B, ?_⟩
  intro K _ _ hK
  dsimp only
  intro X G hX hdim _ x hx
  let _ := G (Over.mk (𝟙 (Spec (.of K))))
  have le : addOrderOf x ≤ B := by
    exact_mod_cast (order_le_torsion x hx).trans (hB K hK X G hX hdim)
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mp
    (Nat.dvd_factorial (addOrderOf_pos_iff.mpr hx) le)

theorem merel_of_all (h : AllDimensions) : Merel :=
  fun d hd => h 2 d (by decide) hd

theorem rational_of_all (h : AllDimensions) : Rational := by
  intro g d hg hd
  obtain ⟨B, hB⟩ := h g d (by omega) hd
  refine ⟨B, ?_⟩
  intro K _ _ hK
  dsimp only
  intro X G hX hdim _
  exact hB K hK X G hX hdim

end DirectTransfer
