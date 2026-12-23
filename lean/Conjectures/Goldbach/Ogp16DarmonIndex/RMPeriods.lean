import Conjectures.Goldbach.Ogp16DarmonIndex.RealBase

/- Uses Ogp15Cyclic, in particular the equivariance and geometric
   realization theorems, and the period lifting theorem from
   lsernau/abc-lean, 6b1a33c1a32933e35fb9584b09ac00f74f4eea16,
   Copyright 2026 Anthropic, PBC, Apache-2.0. -/
noncomputable section
namespace RM
open CategoryTheory AlgebraicGeometry MonObj Matrix Cyc
open scoped Classical

variable {K : Type} [Field K] {R : Type}

open MonoidalCategory CartesianMonoidalCategory

theorem action_mon {A : AbelianVariety K} {f : A.toOver ⟶ A.toOver}
    (h : Preserves (A := A) f) : IsMonHom f where
  one_hom := by
    rw [one_eq_one]
    have eq := h (𝟙_ (Over (Spec (.of K)))) 1 1
    simp at eq
    exact eq
  mul_hom := by rw [mul_eq_mul, h, comp_mul, tensorHom_fst, tensorHom_snd]

def AllGeometric (A : AbelianVariety K) (e : R → (A.toOver ⟶ A.toOver)) : Prop :=
  let q := AbelianVariety.specOver (algebraMap K (AlgebraicClosure K))
  ∀ u : ∀ Y : Over (Spec (.of K)), (Y ⟶ q) →
      (Additive (Y ⟶ A.toOver) →+ Additive (Y ⟶ A.toOver)),
    (∀ (Y Z : Over (Spec (.of K))) (f : Y ⟶ Z) (h : Z ⟶ q) (x : Z ⟶ A.toOver),
      Additive.ofMul (f ≫ (u Z h (.ofMul x)).toMul) =
        u Y (f ≫ h) (.ofMul (f ≫ x))) →
    ∃ a : R, ∀ (Y : Over (Spec (.of K))) (h : Y ⟶ q) (x : Additive (Y ⟶ A.toOver)),
      u Y h x = Additive.ofMul (x.toMul ≫ e a)

variable [Algebra K ℂ] (A : AbelianVariety K)

abbrev PeriodRing := RM.End A.periodMap.complexStructure

def Acts (f : A.toOver ⟶ A.toOver) (z : PeriodRing A) : Prop :=
  ∀ x, A.expRealCoord (z.val.map (Int.cast : ℤ → ℝ) *ᵥ x) =
    Additive.ofMul (Additive.toMul (A.expRealCoord x) ≫ f)

theorem acts_exists (f : A.toOver ⟶ A.toOver) (h : Preserves (A := A) f) :
    ∃ z, Acts A f z := by
  have := action_mon h
  obtain ⟨z, hz, he⟩ := AbelianVariety.exists_isComplexTorusHom_of_isMonHom (A := A) f
  exact ⟨⟨z,hz⟩,he⟩

theorem acts_unique {f : A.toOver ⟶ A.toOver} {x y : PeriodRing A}
    (hx : Acts A f x) (hy : Acts A f y) : x = y := by
  apply Subtype.ext
  apply Matrix.map_injective (Int.cast_injective (α := ℝ))
  apply sub_eq_zero.mp
  apply Matrix.eq_zero_of_forall_mulVec_mem_intVectors
  intro z
  rw [sub_mulVec, ← A.ker_expRealCoord, AddMonoidHom.sub_mem_ker_iff, hx, hy]

theorem acts_faithful [NumberField K] {f g : A.toOver ⟶ A.toOver} {z : PeriodRing A}
    (hf : Acts A f z) (hg : Acts A g z) : f = g := by
  obtain ⟨χ, _, _⟩ := generic_sum A (0 : CP A)
  apply gen_ext χ
  obtain ⟨v,hv⟩ := A.expRealCoord_surjective (A.pointOfEmbedding χ)
  rw [← hv]
  exact Additive.ofMul.injective ((hf v).symm.trans (hg v))

theorem acts_add {f g : A.toOver ⟶ A.toOver} {x y : PeriodRing A}
    (hx : Acts A f x) (hy : Acts A g y) : Acts A (f * g) (x+y) := by
  intro t
  change A.expRealCoord ((x.val + y.val).map (Int.cast : ℤ → ℝ) *ᵥ t) = _
  rw [Matrix.map_add _ (fun _ _ ↦ Int.cast_add ..), add_mulVec, map_add, hx, hy, comp_mul]
  rfl

theorem acts_mul {f g : A.toOver ⟶ A.toOver} {x y : PeriodRing A}
    (hx : Acts A f x) (hy : Acts A g y) : Acts A (g ≫ f) (x*y) := by
  intro t
  change A.expRealCoord ((x.val * y.val).map (Int.cast : ℤ → ℝ) *ᵥ t) = _
  rw [map_mul_intCast, ← mulVec_mulVec, hx, hy, ← Category.assoc]
  rfl

variable [NumberField K]

theorem realizes_equivariant [Algebra (AlgebraicClosure K) ℂ]
    [IsScalarTower K (AlgebraicClosure K) ℂ] {e : R → (A.toOver ⟶ A.toOver)}
    (hall : AllGeometric A e) (u : CP A →+ CP A)
    (hu : ∀ σ : Gal(ℂ/K), (∀ a : ℂ, IsAlgebraic K a → σ a = a) →
      ∀ x, σ • u x = u (σ • x)) :
    ∃ a : R, ∀ x : CP A, u x = Additive.ofMul (Additive.toMul x ≫ e a) := by
  let L := AlgebraicClosure K
  let b := pointEquiv A L
  let g := b.toAddMonoidHom.comp (u.comp b.symm.toAddMonoidHom)
  have trans (x : CP A) : g (b x) = b (u x) := by
    change b (u (b.symm (b x))) = _
    rw [b.symm_apply_apply]
  have acts : Equivariant (changeField A L) g := by
    intro σ y
    obtain ⟨x,rfl⟩ := b.surjective y
    rw [trans, ← pointEquiv_smul, ← pointEquiv_smul, trans, hu _ (fixes_alg σ)]
  obtain ⟨w, hw, ew⟩ := geometric_hom g acts
  obtain ⟨a, ha⟩ := hall (onFiber A w hw) (onFiber_natural A w hw)
  refine ⟨a, fun x ↦ ?_⟩
  apply Eq.trans _ (ha _ (overC K L) x)
  apply b.injective
  rw [← trans]
  apply Additive.toMul.injective
  exact ((lift_fiber A w hw (overC K L) x).trans (ew (b x))).symm

theorem acts_full {e : R → (A.toOver ⟶ A.toOver)} (hall : AllGeometric A e)
    (z : PeriodRing A) : ∃ a, Acts A (e a) z := by
  let j : AlgebraicClosure K →ₐ[K] ℂ := IsAlgClosed.lift
  let _ : Algebra (AlgebraicClosure K) ℂ := j.toAlgebra
  let _ : IsScalarTower K (AlgebraicClosure K) ℂ :=
    IsScalarTower.of_algebraMap_eq' j.comp_algebraMap.symm
  obtain ⟨u, hu⟩ := matrix_on_points A z.val
  have eq : ∀ σ : Gal(ℂ/K), (∀ t : ℂ, IsAlgebraic K t → σ t = t) →
      ∀ x, σ • u x = u (σ • x) := by
    intro σ hσ x
    obtain ⟨s, rfl⟩ := A.expRealCoord_surjective x
    obtain ⟨t, ht⟩ := A.expRealCoord_surjective (σ • A.expRealCoord s)
    rw [hu, ← ht, hu]
    exact matrix_commutes A z.property σ hσ ht.symm
  obtain ⟨a,ha⟩ := realizes_equivariant A hall u eq
  exact ⟨a,fun s ↦ (hu s).symm.trans (ha _)⟩

theorem ring_iso [CommRing R] (e : R → (A.toOver ⟶ A.toOver))
    (hinj : Function.Injective e)
    (hmul : ∀ a b, e (a*b) = e a ≫ e b)
    (hadd : ∀ a b, e (a+b) = e a * e b)
    (hact : ∀ a, Preserves (A := A) (e a))
    (hall : AllGeometric A e) :
    Nonempty (R ≃+* RM.End A.periodMap.complexStructure) := by
  choose φ hφ using fun a ↦ acts_exists A (e a) (hact a)
  have inj : Function.Injective φ := by
    intro a b hab
    exact hinj (acts_faithful A ((congrArg (Acts A (e a)) hab).mp (hφ a)) (hφ b))
  have surj : Function.Surjective φ := by
    intro z
    obtain ⟨a, ha⟩ := acts_full A hall z
    exact ⟨a, acts_unique A (hφ a) ha⟩
  refine ⟨RingEquiv.mk (Equiv.ofBijective φ ⟨inj,surj⟩) ?_ ?_⟩
  · intro a b
    apply acts_unique A (hφ (a*b))
    rw [mul_comm a b, hmul]
    exact acts_mul A (hφ a) (hφ b)
  · intro a b
    apply acts_unique A (hφ (a+b))
    rw [hadd]
    exact acts_add A (hφ a) (hφ b)

end RM
end
