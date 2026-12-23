import Conjectures.Goldbach.Ogp16DarmonImage.ImageInput

/- Adapted from RMPeriods and DarmonGeom in Ogp16DarmonIndex,
   and the transfer of points in Ogp15Cyclic.
   Uses the point and period theorems of lsernau/abc-lean,
   6b1a33c1a32933e35fb9584b09ac00f74f4eea16,
   Copyright 2026 Anthropic, PBC, Apache-2.0. -/

noncomputable section
namespace Large
open CategoryTheory AlgebraicGeometry MonObj Cyc Cyc.FunctorTransfer RM
open scoped Classical

section
variable {K : Type} [Field K] [Algebra K ℂ] [NumberField K] (A : AbelianVariety K) {R : Type}

theorem ring_with_action [CommRing R] (e : R → (A.toOver ⟶ A.toOver))
    (hinj : Function.Injective e)
    (hmul : ∀ a b, e (a*b) = e a ≫ e b)
    (hadd : ∀ a b, e (a+b) = e a * e b)
    (hact : ∀ a, Preserves (A := A) (e a))
    (hall : AllGeometric A e) :
    ∃ φ : R ≃+* RM.End A.periodMap.complexStructure, ∀ a, Acts A (e a) (φ a) := by
  choose φ hφ using fun a ↦ acts_exists A (e a) (hact a)
  have inj : Function.Injective φ := by
    intro a b hab
    exact hinj (acts_faithful A ((congrArg (Acts A (e a)) hab).mp (hφ a)) (hφ b))
  have surj : Function.Surjective φ := by
    intro z
    obtain ⟨a, ha⟩ := acts_full A hall z
    exact ⟨a, acts_unique A (hφ a) ha⟩
  refine ⟨RingEquiv.mk (Equiv.ofBijective φ ⟨inj,surj⟩) ?_ ?_, hφ⟩
  · intro a b
    apply acts_unique A (hφ (a*b))
    rw [mul_comm a b, hmul]
    exact acts_mul A (hφ a) (hφ b)
  · intro a b
    apply acts_unique A (hφ (a+b))
    rw [hadd]
    exact acts_add A (hφ a) (hφ b)

end

theorem chosen_action {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    {R : Type} [CommRing R] (X : Over (Spec (.of K)))
    (G : ∀ Y, AddCommGroup (Y ⟶ X)) (v : Suitable X G) (e : R → (X ⟶ X))
    (hinj : Function.Injective e)
    (hmul : ∀ a b, e (a*b) = e a ≫ e b)
    (hadd : ∀ a b (Y : Over (Spec (.of K))) (x : Y ⟶ X), letI := G Y
      x ≫ e (a+b) = x ≫ e a + x ≫ e b)
    (hact : ∀ a (Y : Over (Spec (.of K))) (x y : Y ⟶ X), letI := G Y
      (x+y) ≫ e a = x ≫ e a + y ≫ e a)
    (hall : ∀ u : ∀ Y, (Y ⟶ geom K) → (Y ⟶ X) → (Y ⟶ X),
      (∀ Y (t : Y ⟶ geom K) (x y : Y ⟶ X), letI := G Y
        u Y t (x+y) = u Y t x + u Y t y) →
      (∀ Y Z (f : Y ⟶ Z) (t : Z ⟶ geom K) (x : Z ⟶ X),
        f ≫ u Z t x = u Y (f ≫ t) (f ≫ x)) →
      ∃ a, ∀ Y (t : Y ⟶ geom K) (x : Y ⟶ X), u Y t x = x ≫ e a) :
    ∃ φ : R ≃+* RM.End (variety X G v).periodMap.complexStructure,
      ∀ a, Acts (variety X G v) (e a) (φ a) := by
  let B := variety X G v
  let φ : R → (B.toOver ⟶ B.toOver) := e
  have add (Y : Over (Spec (.of K))) (x y : Y ⟶ B.toOver) :
      x * y = @Add.add _ (G Y).toAdd x y :=
    MerelBridge.toGrp_mul X G v.2.2.2 Y x y
  refine ring_with_action B φ hinj hmul ?_ ?_ ?_
  · intro a b
    rw [add]
    have h := hadd a b X (𝟙 X)
    simp only [Category.id_comp] at h
    exact h
  · intro a Y x y
    rw [add, add]
    exact hact a Y x y
  · intro u hu
    let q := geom K
    let t (Y : Over (Spec (.of K))) (p : Y ⟶ q) (x : Y ⟶ X) : Y ⟶ X :=
      (u Y p (Additive.ofMul x)).toMul
    have ht (Y : Over (Spec (.of K))) (p : Y ⟶ q) (x y : Y ⟶ X) :
        t Y p (@Add.add _ (G Y).toAdd x y) = @Add.add _ (G Y).toAdd (t Y p x) (t Y p y) := by
      let _ := G Y
      let b := naturalEquiv X G v Y
      apply b.injective
      change b (t Y p (x+y)) = b (t Y p x + t Y p y)
      rw [map_add]
      change u Y p (b (x+y)) = u Y p (b x) + u Y p (b y)
      rw [map_add, map_add]
    obtain ⟨a, ha⟩ := hall t ht (fun Y Z f p x ↦ congrArg Additive.toMul (hu Y Z f p x))
    exact ⟨a, fun Y p x ↦ congrArg Additive.ofMul (ha Y p x.toMul)⟩

def ImageTarget : Prop := by
  classical
  exact
    ∀ (L : Type) [Field L] [NumberField L] [NumberField.IsTotallyReal L] (d : ℕ), 1 ≤ d →
    ∃ N : ℕ, ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K ≤ d →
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
    ∀ (X : O) (G : ∀ Y : O, AddCommGroup (H Y X)), AV X G →
    topologicalKrullDim X.left = (Module.finrank ℚ L : WithBot ENat) →
    let A := NumberField.RingOfIntegers L
    ∀ (R : Subring A) (e : R → H X X),
    (∃ n : ℕ, 0 < n ∧ ∀ a : A, n • a ∈ R) → Function.Injective e →
    e 1 = CategoryTheory.CategoryStruct.id X → (∀ a b, e (a*b) = m (e a) (e b)) →
    (∀ a b (Y : O) (x : H Y X), letI := G Y; m x (e (a+b)) = m x (e a) + m x (e b)) →
    (∀ a (Y : O) (x y : H Y X), letI := G Y; m (x+y) (e a) = m x (e a) + m y (e a)) →
    (∀ u : ∀ Y : O, H Y geom → H Y X → H Y X,
     (∀ (Y : O) (t : H Y geom) (x y : H Y X), letI := G Y; u Y t (x+y) = u Y t x + u Y t y) →
     (∀ (Y Z : O) (f : H Y Z) (t : H Z geom) (x : H Z X), m f (u Z t x) = u Y (m f t) (m f x)) →
     ∃ a, ∀ (Y : O) (t : H Y geom) (x : H Y X), u Y t x = m x (e a)) →
    ∀ p : ℕ, Nat.Prime p → N < p →
    ∀ (k : Type) [Field k] [Finite k] [CharP k p] (π₀ : A →+* k), Function.Surjective π₀ →
    letI := G geom
    let W := fun x : H geom X => ∀ a : R, π₀ a.val = 0 → m x (e a) = 0
    ∃ v : H geom X → (Fin 2 → k),
    (∀ x y, W x → W y → v (x+y) = v x + v y) ∧
    (∀ x y, W x → W y → v x = v y → x = y) ∧
    (∀ u, ∃ x, W x ∧ v x = u) ∧
    (∀ x, W x → ∀ a : R, v (m x (e a)) = π₀ a.val • v x) ∧
    ∀ M : Matrix (Fin 2) (Fin 2) k, M.det = 1 → ∃ σ : aut, ∀ x, W x → v (action σ X x) = M.mulVec (v x)

section
variable {K : Type} [Field K] [Algebra K ℂ] (A : AbelianVariety K)

theorem action_nat (p : ℕ) (f : A.toOver ⟶ A.toOver)
    (h : RM.Acts A f (p : RM.PeriodRing A)) (P : A.points (algebraMap K ℂ)) :
    Additive.ofMul (Additive.toMul P ≫ f) = p • P := by
  obtain ⟨t, rfl⟩ := A.expRealCoord_surjective P
  rw [← h]
  have eq : (p : RM.PeriodRing A).val.map (Int.cast : ℤ → ℝ) =
      (p : Matrix A.PeriodIndex A.PeriodIndex ℝ) :=
    map_natCast (Int.castRingHom ℝ).mapMatrix p
  rw [eq, Matrix.natCast_mulVec, Nat.cast_smul_eq_nsmul, map_nsmul]

variable [Algebra (AlgebraicClosure K) ℂ] [IsScalarTower K (AlgebraicClosure K) ℂ]

theorem torsion_descends {p : ℕ} [NeZero p] (P : A.points (algebraMap K ℂ)) (h : p • P = 0) :
    ∃ x, A.mapPoints (IsScalarTower.toAlgHom K (AlgebraicClosure K) ℂ) x = P := by
  apply AddMonoidHom.mem_range.mp
  apply A.mem_range_mapPoints_iff.mpr
  intro σ
  apply AbelianVariety.smul_eq_self_iff.mpr
  intro U hU hP s
  exact Cyc.fixes_alg (K := K) σ _ (AbelianVariety.isIntegral_pointValue h hU hP s).isAlgebraic

theorem action_natural (x : A.points (algebraMap K (AlgebraicClosure K)))
    (f : A.toOver ⟶ A.toOver) :
    let b := A.mapPoints (IsScalarTower.toAlgHom K (AlgebraicClosure K) ℂ)
    b (Additive.ofMul (x.toMul ≫ f)) = Additive.ofMul ((b x).toMul ≫ f) := by
  apply Additive.toMul.injective
  exact (Category.assoc (overC K (AlgebraicClosure K)) x.toMul f).symm

theorem restrict_action (σ : Gal(ℂ/K)) (x : A.points (algebraMap K (AlgebraicClosure K))) :
    let b := A.mapPoints (IsScalarTower.toAlgHom K (AlgebraicClosure K) ℂ)
    b (σ.restrictNormal (AlgebraicClosure K) • x) = σ • b x := by
  let f := IsScalarTower.toAlgHom K (AlgebraicClosure K) ℂ
  let τ := σ.restrictNormal (AlgebraicClosure K)
  have comm : f.comp τ.toAlgHom = σ.toAlgHom.comp f :=
    AlgHom.ext fun z => σ.restrictNormal_commutes (AlgebraicClosure K) z
  change A.mapPoints f (A.mapPoints τ.toAlgHom x) = A.mapPoints σ.toAlgHom (A.mapPoints f x)
  rw [A.mapPoints_mapPoints, A.mapPoints_mapPoints, comm]

end

theorem image_of_input (h : ImageInput) : ImageTarget := by
  intro L _ _ _ d _
  obtain ⟨N, hN⟩ := h L d
  refine ⟨N, ?_⟩
  intro K _ _ hd S O H m pt AV Sbar π q aut action X G v hdim A R f hR hi _ hm ha hl hu
  let j : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let _ : Algebra K ℂ := j.toAlgebra
  let t : AlgebraicClosure K →ₐ[K] ℂ := IsAlgClosed.lift
  let _ : Algebra (AlgebraicClosure K) ℂ := t.toAlgebra
  let _ : IsScalarTower K (AlgebraicClosure K) ℂ :=
    IsScalarTower.of_algebraMap_eq' t.comp_algebraMap.symm
  let v' : Suitable X G := v
  let B := variety X G v'
  have he : B.dim = Module.finrank ℚ L := by
    have hz : (B.dim : WithBot ENat) = Module.finrank ℚ L :=
      (B.isModel_functionField.topologicalKrullDim_eq B.trdeg_functionField).symm.trans hdim
    exact_mod_cast hz
  obtain ⟨e, hacts⟩ := chosen_action X G v' f hi hm ha hl hu
  intro p hp hnp k _ _ _ π₀ hπ₀ W
  let _ := G q
  let _ : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨w, hwadd, hwinj, hwsur, hwr, hwgal⟩ :=
    hN K hd B he R hR f e hacts p hp hnp k π₀ hπ₀
  let E := FunctorTransfer.pointEquiv X G v'
  let b := B.mapPoints (IsScalarTower.toAlgHom K (AlgebraicClosure K) ℂ)
  let c := b.comp E.toAddMonoidHom
  let P (x : B.points (algebraMap K ℂ)) := ∀ a : R, π₀ a.val = 0 →
    Additive.ofMul (x.toMul ≫ f a) = (0 : B.points (algebraMap K ℂ))
  have cinj : Function.Injective c := (B.mapPoints_injective _).comp E.injective
  have nat (x : q ⟶ X) (a : R) :
      c (x ≫ f a) = Additive.ofMul ((c x).toMul ≫ f a) :=
    action_natural B (E x) (f a)
  have mem (x : q ⟶ X) : W x ↔ P (c x) := by
    constructor
    · intro hx a hzero
      rw [← nat, show x ≫ f a = 0 from hx a hzero, map_zero]
    · intro hx a hzero
      apply cinj
      rw [nat, map_zero]
      exact hx a hzero
  refine ⟨fun x => w (c x), ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hx hy
    exact (congrArg w (map_add c x y)).trans (hwadd _ _ ((mem _).mp hx) ((mem _).mp hy))
  · intro x y hx hy eq
    exact cinj (hwinj _ _ ((mem _).mp hx) ((mem _).mp hy) eq)
  · intro u
    obtain ⟨z, hz, eq⟩ := hwsur u
    have hpz : p • z = 0 := by
      have hact := hacts (p : R)
      rw [map_natCast] at hact
      rw [← action_nat B p _ hact z]
      apply hz
      rw [Subring.coe_natCast, map_natCast, CharP.cast_eq_zero]
    obtain ⟨y, hy⟩ := torsion_descends B z hpz
    obtain ⟨x, rfl⟩ := E.surjective y
    change c x = z at hy
    refine ⟨x, (mem x).mpr ?_, ?_⟩
    · rwa [hy]
    · exact (congrArg w hy).trans eq
  · intro x hx a
    change w (c (x ≫ f a)) = _
    rw [nat]
    exact hwr _ ((mem _).mp hx) a
  · intro M hM
    obtain ⟨σ, hσ⟩ := hwgal M hM
    let τ := σ.restrictNormal (AlgebraicClosure K)
    refine ⟨geomEnd τ, ?_⟩
    intro x hx
    have comm : c (geomEnd τ ≫ x) = σ • c x := by
      change b (E (geomEnd τ ≫ x)) = σ • b (E x)
      rw [← pointEquiv_action]
      exact restrict_action B σ (E x)
    change w (c (geomEnd τ ≫ x)) = _
    rw [comm]
    exact hσ _ ((mem _).mp hx)

end Large
end
