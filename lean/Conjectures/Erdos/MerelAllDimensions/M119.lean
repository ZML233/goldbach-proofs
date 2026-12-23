import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M100
import Conjectures.Erdos.MerelAllDimensions.M116

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- New.Shimura.GaloisOrbit.Families.AlgebraicCover
section
open MvPolynomial Size Set Filter Topology Ramification
namespace UniformizedModel.PairChart
variable {Pt : Type} [TopologicalSpace Pt] {M : UniformizedModel Pt}
  {x : Bool → Pt} {d X Z : ℕ} {C : M.PairChart x}
namespace FamilyThroughPair
variable {𝓜 : SmallVarietyThrough (C.affinePoint x) d X Z} (R : C.FamilyThroughPair 𝓜) (Λ : M.Cover)
theorem coverCoordinates_smul (γ : R.G) (q) : R.coverCoordinates Λ (γ • q) =
    R.coverCoordinates Λ q ∘ reindex fun j ↦ Λ.twist ((R.point j).monodromy γ) := by
  ext (i | ⟨j, a⟩)
  · exact congrFun (R.coord_smul γ q) i
  · simp [coverCoordinates, reindex, Lift.map_smul, Λ.value_smul]
theorem exists_comp_coverCoordinates_eq {τ : ℂ ≃+* ℂ} {q q'}
    (carries : ∀ i, τ (R.coord q i) = R.coord q' i) :
    ∃ u : Bool → Λ.twists,
      τ ∘ R.coverCoordinates Λ q = R.coverCoordinates Λ q' ∘ reindex fun j ↦ (u j).1 := by
  choose π mem twist using fun j ↦ Λ.exists_map_value (R.isConjugate_point carries j)
  use fun j ↦ ⟨π j, mem j⟩
  ext (i | ⟨j, a⟩)
  · exact carries i
  · show τ (Λ.value C.i₀ (R.point j q) a) = Λ.value C.i₀ (R.point j q') (π j a)
    exact twist j _ a
namespace GenericMember
variable {R} (𝔮 : R.GenericMember)
theorem range_ξ_subset : range 𝓜.ξ ⊆ range (R.coverCoordinates Λ 𝔮) :=
  range_subset_iff.2 fun i ↦ ⟨.inl i, congrFun 𝔮.coord_eq i⟩
theorem isUnramified_coverCoordinates {A : Set ℂ} (model : IsUnramified A (range 𝓜.ξ))
    (inv_mem : ∀ i, (𝓜.ξ i)⁻¹ ∈ integralOver ℤ A) (N_mem : ((Λ.N : ℕ) : ℂ)⁻¹ ∈ A) :
    IsUnramified A (range (R.coverCoordinates Λ 𝔮)) := by
  rw [← 𝔮.coord_eq] at model inv_mem
  set q := 𝔮.1
  have integral (i) : R.coverCoordinates Λ q i ∈ integralOver ℤ A :=
    integralOver_le model.subset (R.isIntegralOfGrowth_coverCoordinates Λ q i).isIntegral
  refine ⟨range_subset_iff.2 integral, fun τ fixes O hO close ↦ ?_⟩
  replace close : ∀ i,
      O.valuation (τ (R.coverCoordinates Λ q i) - R.coverCoordinates Λ q i) < 1 :=
    forall_mem_range.1 close
  have ratios (j) : HasRatiosIn O (M.θ (R.point j q)) := fun c c' ↦ by
    rw [← div_div_div_cancel_right₀ (R.θ_ne_zero j q), div_eq_mul_inv]
    exact integralOver_subset hO (mul_mem (model.subset ⟨(j, some c), rfl⟩) (inv_mem (j, some c')))
  have off (j) : IsOffZeroLocus M.boundary (M.θ (R.point j q)) O :=
    (ratios j).isOffZeroLocus (M.isOffZeroLocus _)
  have N_unit : O.valuation (Λ.N : ℕ) = 1 :=
    O.valuation_eq_one_iff_isUnitIn.2 ⟨NeZero.ne _, natCast_mem .., hO N_mem⟩
  have fixed : ∀ i, τ (R.coord q i) = R.coord q i := forall_mem_range.1 <|
    model.apply_eq τ fixes O hO (forall_mem_range.2 (close <| .inl ·))
  have conjugate (j) : Λ.IsConjugate τ (R.point j q) (R.point j q) :=
    Λ.isConjugate_of_valuation_sub_lt_one (R.isConjugate_point fixed j) (R.θ_ne_zero j q)
      (off j) N_unit (close <| .inr ⟨j, ·⟩)
  rintro _ ⟨i | ⟨j, a⟩, rfl⟩
  · exact fixed i
  · exact (conjugate j).map_value _ a
noncomputable abbrev coverRing (k : Type) [Field k] [Algebra k ℂ] : Subalgebra k ℂ :=
  regularOff k 𝓜.t 𝓜.disc (R.coverCoordinates Λ 𝔮)
theorem finiteEtaleAway (k : Type) [Field k] [Algebra k ℂ] [Algebra ℚ k] [Algebra.IsAlgebraic ℚ k] :
    Algebra.FiniteEtaleAway (regularOff.base : _ → 𝔮.coverRing Λ k)
      (𝓜.disc.map (Int.castRingHom k)) := by
  let A := Algebra.adjoin k (coordinatesOff 𝓜.t 𝓜.disc)
  have N_mem : ((Λ.N : ℕ) : ℂ)⁻¹ ∈ A := by simpa using A.algebraMap_mem (Λ.N : ℕ)⁻¹
  have subset : coordinatesOff 𝓜.t 𝓜.disc ⊆ A := Algebra.subset_adjoin
  have model : IsUnramified A (range 𝓜.ξ) := 𝓜.isDiscriminant.isUnramified subset
  have inv_mem (i) : (𝓜.ξ i)⁻¹ ∈ integralOver ℤ (A : Set ℂ) :=
    𝓜.isDiscriminant.mem_integralOver subset (𝓜.isDiscriminant.mul_inv i)
  exact (𝔮.isUnramified_coverCoordinates Λ model inv_mem N_mem).finiteEtaleAway
    𝓜.isDiscriminant.ne (𝓜.algebraicIndependent.extendScalars k)
theorem ring_le_coverRing : 𝓜.ring ≤ 𝔮.coverRing Λ AlgebraicNumber :=
  Algebra.adjoin_mono (union_subset_union_right _ (𝔮.range_ξ_subset Λ))
theorem exists_branch_comp_coord_eq :
    ∃ c : R.p.Branch (𝔮.finiteEtaleAway Λ AlgebraicNumber).etale.domain, Function.Surjective c ∧
      ComplexPoint.restrict (𝔮.ring_le_coverRing Λ) ∘ c = R.branch ∧
        ∀ q, c q ∘ regularOff.coord = R.coverCoordinates Λ q := by
  have etale := 𝔮.finiteEtaleAway Λ AlgebraicNumber
  obtain ⟨c, -, start : c 𝔮 = Subalgebra.val _⟩ :=
    (ComplexPoint.bijOn_branch etale R.discr_eq 𝔮).surjOn (a := Subalgebra.val _)
      𝔮.p_eq.symm
  have generic (i) : c 𝔮 (regularOff.coord i) = R.coverCoordinates Λ 𝔮 i := by
    rw [start]
    rfl
  let projection := ComplexPoint.restrict (𝔮.ring_le_coverRing Λ)
  let c' : R.p.Branch R.finiteEtale.etale.domain := ⟨projection.comp c.1, c.2⟩
  have same : projection (c 𝔮) = R.branch 𝔮 := by
    rw [start, 𝔮.2]
    rfl
  have above : c' = R.branch := UniversalCover.Branch.eq_of_apply_eq same
  have affine (q i) : c q (regularOff.coord (.inl i)) = R.coord q i := calc
    _ = c' q (𝓜.coord i) := congrArg (c q) (Subtype.ext (congrFun 𝔮.coord_eq i))
    _ = R.coord q i := by rw [above, R.branch_coord]
  let f (j q a) := c q (regularOff.coord (.inr (j, a)))
  have twisted (j q) (injective : Function.Injective (c q)) :
      ∃ π : Λ.twists, f j q = Λ.value C.i₀ (R.point j q) ∘ π.1 := by
    obtain ⟨τ, eq : ∀ a, τ a.1 = c q a⟩ := ComplexPoint.exists_algEquiv injective
    replace eq (i) : τ (R.coverCoordinates Λ 𝔮 i) = c q (regularOff.coord i) :=
      eq (regularOff.coord i)
    obtain ⟨u, moves : τ ∘ _ = R.coverCoordinates Λ q ∘ reindex fun j ↦ (u j).1⟩ :=
      R.exists_comp_coverCoordinates_eq Λ (τ := τ) fun i ↦ (eq (.inl i)).trans (affine q i)
    exact ⟨u j, funext fun a ↦ (eq _).symm.trans (congrFun moves (.inr (j, a)))⟩
  have dense : Dense (c ⁻¹' {z | Function.Injective z}) :=
    ComplexPoint.dense_injective.preimage c.isLocalHomeomorph.isOpenMap
  have continuous (j) : Continuous (f j) :=
    continuous_pi fun _ ↦ (ComplexPoint.continuous_apply _).comp c.1.continuous
  have untwisted (j) : f j 𝔮 = Λ.value C.i₀ (R.point j 𝔮) :=
    funext fun a ↦ generic (.inr (j, a))
  have values (j) : ∀ q, f j q = Λ.value C.i₀ (R.point j q) :=
    Λ.eq_value_of_dense (R.point j).continuous (continuous j) (R.θ_ne_zero j)
      (dense.mono fun q hq ↦ mem_iUnion.2 (twisted j q hq)) (untwisted j)
  refine ⟨c, ComplexPoint.surjective_branch etale R.discr_eq c, congr(⇑$above), fun q ↦ ?_⟩
  ext (i | ⟨j, a⟩)
  · exact affine q i
  · exact congrFun (values j q) a
theorem coverCoordinates_mem_integralOver (i) :
    R.coverCoordinates Λ 𝔮 i ∈ integralOver ℤ (coordinatesOff 𝓜.t 𝓜.disc) :=
  integralOver_le (𝔮.coord_eq ▸ range_subset_iff.2 𝓜.ξ_mem_integralOver)
    (R.isIntegralOfGrowth_coverCoordinates Λ _ i).isIntegral
end GenericMember
theorem exists_toSpecialization_eq : ∃ 𝔮 : R.GenericMember, ∀ i,
    𝓜.place.toSpecialization (R.coverCoordinates Λ 𝔮 i) = R.coverCoordinates Λ R.basePoint i := by
  obtain ⟨𝔮⟩ := R.nonempty_genericMember
  obtain ⟨c, onto, above, c_eq⟩ := 𝔮.exists_branch_comp_coord_eq Λ
  obtain ⟨q, place⟩ := onto (𝓜.pointOn (𝔮.coverCoordinates_mem_integralOver Λ))
  have below : R.branch q = 𝓜.point :=
    calc R.branch q = ComplexPoint.restrict (𝔮.ring_le_coverRing Λ) (c q) := (congrFun above q).symm
      _ = 𝓜.point := place ▸ rfl
  obtain ⟨γ, translate : γ • q = R.basePoint⟩ :=
    R.isQuotientCoveringMap.apply_eq_iff_mem_orbit.1 (R.branch_base.trans below.symm)
  have generic : R.branch (γ • 𝔮.1) = 𝓜.ring.val :=
    (R.isQuotientCoveringMap.apply_eq_iff_mem_orbit.2 ⟨γ, rfl⟩).trans 𝔮.2
  refine ⟨⟨_, generic⟩, fun i ↦ ?_⟩
  rw [← translate, R.coverCoordinates_smul, R.coverCoordinates_smul, ← c_eq q, place]
  rfl
end FamilyThroughPair
end UniformizedModel.PairChart
end

-- New.Shimura.GaloisOrbit.Families.Degeneration
section
open MvPolynomial Size Set Filter Topology Complex Metric Function.Periodic
open UpperHalfPlane hiding I
noncomputable section
namespace UniformizedModel.PairChart.FamilyThroughPair
variable {Pt : Type} [TopologicalSpace Pt] {M : UniformizedModel Pt}
  {x : Bool → Pt} {d X Z : ℕ} {C : M.PairChart x} {𝓜 : SmallVarietyThrough (C.affinePoint x) d X Z}
  (R : C.FamilyThroughPair 𝓜) {j : Bool} {f : ℂ → Pt}
structure Degeneration where
  branch : C(ℍ, R.Y)
  localMonodromy : R.G
  disc : ℂ → Bool → M.κ → ℂ
  isHolomorphicAt : ∀ u ∈ upperHalfPlaneSet, R.p.IsHolomorphicAt (branch ∘ ofComplex) u
  vadd_one (u) : branch ((1 : ℝ) +ᵥ u) = localMonodromy • branch u
  differentiableOn (j : Bool) : DifferentiableOn ℂ (disc · j) (ball 0 1)
  extendsOverPuncture (j : Bool) :
    ExtendsOverPuncture (disc · j) (M.ratio C.i₀ ∘ R.point j ∘ branch)
  degenerates : C.IsDegenerate (disc 0)
variable {R}
namespace Degeneration
variable (𝔡 : R.Degeneration)
theorem θ_ne_zero_and_proportional (hf : ExtendsOverPuncture f (R.point j ∘ 𝔡.branch)) {q : ℂ}
    (mem : q ∈ ball 0 1) : M.θ (f q) C.i₀ ≠ 0 ∧ Proportional (M.θ (f q)) (𝔡.disc q j) := by
  let scaled (q) := M.θ (f q) C.i₀ • 𝔡.disc q j
  have off_centre : EqOn (M.θ ∘ f) scaled (ball 0 1 ∩ {0}ᶜ) := fun q hq ↦ by
    obtain ⟨u, rfl⟩ := exists_qParam_eq one_pos hq.1 hq.2
    simp only [scaled, Function.comp_apply, hf.apply_qParam, (𝔡.extendsOverPuncture j).apply_qParam]
    exact funext fun c ↦ (mul_div_cancel₀ _ (R.θ_ne_zero j _)).symm
  have left : ContinuousOn (M.θ ∘ f) (ball 0 1) := (hf.comp M.continuous_θ).continuousOn
  have right : ContinuousOn scaled (ball 0 1) :=
    (continuousOn_pi.1 left _).smul (𝔡.extendsOverPuncture j).continuousOn
  have eq : M.θ (f q) = scaled q := off_centre.of_subset_closure left right inter_subset_left
    ((dense_compl_singleton 0).open_subset_closure_inter isOpen_ball) mem
  have ne : M.θ (f q) C.i₀ ≠ 0 := fun zero ↦ M.ne_zero _ (by simpa [scaled, zero] using eq)
  exact ⟨ne, .symm ⟨_, ne, eq⟩⟩
theorem isHolomorphicOn_of_extendsOverPuncture
    (hf : ExtendsOverPuncture f (R.point j ∘ 𝔡.branch)) :
    IsProjectivelyHolomorphicOn M.θ f (ball 0 1) where
  continuousAt _ mem := hf.continuousOn.continuousAt (isOpen_ball.mem_nhds mem)
  exists_analyticAt _ mem :=
    have near := isOpen_ball.mem_nhds mem
    ⟨(𝔡.disc · j), (𝔡.differentiableOn j).analyticAt near,
      eventually_of_mem near fun _ mem ↦ (𝔡.θ_ne_zero_and_proportional hf mem).2⟩
theorem exists_extendsOverPuncture_iff (j : Bool) :
    (∃ f, ExtendsOverPuncture f (R.point j ∘ 𝔡.branch)) ↔ C.diagonal := by
  have interior_iff : C.diagonal ↔ IsOffZeroLocus M.boundary (𝔡.disc 0 j) := by
    cases j <;> simpa [𝔡.degenerates.eq] using 𝔡.degenerates.diagonal_iff
  rw [interior_iff]
  constructor
  ·
    rintro ⟨f, hf⟩
    have above : Proportional (M.θ (f 0)) (𝔡.disc 0 j) :=
      (𝔡.θ_ne_zero_and_proportional hf (mem_ball_self one_pos)).2
    exact M.isBoundary.isOffZeroLocus_of_mem ⟨f 0, trivial, above⟩
  ·
    intro interior
    let y := (R.point j).toContinuousMap.comp 𝔡.branch
    have above (u) : Proportional (M.θ (y u)) (M.ratio C.i₀ (y u)) := .div (R.θ_ne_zero j _)
    exact M.exists_extendsOverPuncture y.continuous (𝔡.extendsOverPuncture j) above interior
theorem exists_centre_eq_smul (diagonal : C.diagonal) : ∃ (a : M.Γ) (f : Bool → ℂ → Pt),
    (∀ j, ExtendsOverPuncture (f j) (R.point j ∘ 𝔡.branch)) ∧ f false 0 = a • f true 0 := by
  choose f hf using fun j ↦ (𝔡.exists_extendsOverPuncture_iff j).2 diagonal
  have centre (j) : Proportional (M.θ (f j 0)) (𝔡.disc 0 j) :=
    (𝔡.θ_ne_zero_and_proportional (hf j) (mem_ball_self one_pos)).2
  obtain ⟨a, meet⟩ := (M.isUniformization.proportional_iff ..).1
      ((centre true).trans (𝔡.degenerates.eq ▸ centre false).symm)
  exact ⟨a, f, hf, meet⟩
def toPartner : M.Γ :=
  if diagonal : C.diagonal then (𝔡.exists_centre_eq_smul diagonal).choose else 1
theorem meets (diagonal : C.diagonal) :
    ∃ f : Bool → ℂ → Pt, (∀ j, ExtendsOverPuncture (f j) (R.point j ∘ 𝔡.branch)) ∧
      f false 0 = 𝔡.toPartner • f true 0 := by
  simpa only [toPartner, dite_eq_left diagonal] using (𝔡.exists_centre_eq_smul diagonal).choose_spec
theorem toPartner_eq_one (boundary : ¬ C.diagonal) : 𝔡.toPartner = 1 := dite_eq_right boundary
def ExhaustionLE (g : ℕ) : Prop := ∀ u : ℍ, u.im < 4 → R.p (𝔡.branch u) ∈ R.p.sublevelSet g
def partner : M.Lift R.toCover := (R.point C.diagonal).smul 𝔡.toPartner
theorem partner_eq (boundary : ¬ C.diagonal) : 𝔡.partner = R.point false := by
  simp [partner, Lift.smul, boundary, 𝔡.toPartner_eq_one]
  rfl
abbrev turn : M.Γ := (R.point false).monodromy 𝔡.localMonodromy
def monodromyQuotient : ℕ × R.G → M.Γ
  | (k, γ) => 𝔡.partner.monodromy γ * 𝔡.turn ^ k * ((R.point false).monodromy γ)⁻¹
def ActsAsGaloisConjugation (Λ Λ' : M.Cover) (γ : R.G) : Prop :=
  ∀ k : ℕ, ∃ c ∈ range 𝔡.monodromyQuotient,
    (𝔡.monodromyQuotient (k, γ))⁻¹ * c ∈ Λ.group ∧
    ∃ τ : ℂ ≃+* ℂ, Λ'.IsConjugate τ (x false) (c⁻¹ • 𝔡.partner R.basePoint)
theorem vadd_natCast (n : ℕ) (u) :
    𝔡.branch ((n : ℝ) +ᵥ u) = 𝔡.localMonodromy ^ n • 𝔡.branch u := by
  simpa using Function.Semiconj.iterate_right 𝔡.vadd_one n u
theorem point_vadd_one (u) :
    R.point false (𝔡.branch ((1 : ℝ) +ᵥ u)) = 𝔡.turn • R.point false (𝔡.branch u) := by
  rw [𝔡.vadd_one, Lift.map_smul]
theorem turn_eq_one (diagonal : C.diagonal) : 𝔡.turn = 1 :=
  have ⟨_, hf⟩ := (𝔡.exists_extendsOverPuncture_iff false).2 diagonal
  M.monodromy_eq_one hf 𝔡.point_vadd_one
theorem exists_tendsto_smul (diagonal : C.diagonal) (γ : R.G) : ∃ z : Bool → Pt,
    (∀ j, M.θ (z j) C.i₀ ≠ 0) ∧
    (∀ j, Tendsto (fun u ↦ R.point j (γ • 𝔡.branch u)) atImInfty (𝓝 (z j))) ∧
    ∀ k, 𝔡.monodromyQuotient (k, γ) • z false = 𝔡.toPartner • z true := by
  obtain ⟨f, hf, centre⟩ := 𝔡.meets diagonal
  refine ⟨fun j ↦ (R.point j).monodromy γ • f j 0, fun j ↦ ?_, fun j ↦ ?_, fun k ↦ ?_⟩
  · exact θ_smul_ne_zero (𝔡.θ_ne_zero_and_proportional (hf j) (by simp)).1 _
  · simpa only [Lift.map_smul] using! ((hf j).comp (continuous_const_smul _)).tendsto
  · simp [monodromyQuotient, partner, 𝔡.turn_eq_one diagonal, diagonal, centre, mul_smul]
theorem monodromyQuotient_mul (k δ γ) : 𝔡.monodromyQuotient (k, δ * γ) =
    𝔡.partner.monodromy δ * 𝔡.monodromyQuotient (k, γ) * ((R.point false).monodromy δ)⁻¹ := by
  simp [monodromyQuotient, mul_assoc]
theorem monodromyQuotient_eq (boundary : ¬ C.diagonal) (k γ) :
    𝔡.monodromyQuotient (k, γ) = (R.point false).monodromy (γ * 𝔡.localMonodromy ^ k * γ⁻¹) := by
  simp [monodromyQuotient, 𝔡.partner_eq boundary]
section
variable {𝕜 ι : Type} [Field 𝕜] [Fintype ι] [DecidableEq ι] (ρ : M.Γ →* Matrix ι ι 𝕜)
abbrev monodromyAlgebra : Subalgebra 𝕜 (Matrix ι ι 𝕜) :=
  Algebra.adjoin 𝕜 (range (ρ ∘ 𝔡.monodromyQuotient))
open Matrix in
theorem span_quotients_le (i) : Submodule.span 𝕜 (range fun δ ↦
      ρ (𝔡.partner.monodromy δ) *
        ρ (((R.point false).smul (𝔡.monodromyQuotient i)).monodromy δ⁻¹)) ≤
      (𝔡.monodromyAlgebra ρ).toSubmodule := by
  obtain ⟨k, γ⟩ := i
  let A := 𝔡.monodromyAlgebra ρ
  have mem (i) : ρ (𝔡.monodromyQuotient i) ∈ A := Algebra.subset_adjoin ⟨i, rfl⟩
  have quotient (δ) : 𝔡.partner.monodromy δ *
      ((R.point false).smul (𝔡.monodromyQuotient (k, γ))).monodromy δ⁻¹ =
      𝔡.monodromyQuotient (k, δ * γ) * (𝔡.monodromyQuotient (k, γ))⁻¹ := by
    simp [monodromyQuotient_mul, mul_assoc]
  have inverse : ρ (𝔡.monodromyQuotient (k, γ))⁻¹ ∈ A :=
    Algebra.adjoin_singleton_le (mem (k, γ)) (GeneralLinearGroup.inv_mem_adjoin (ρ.toHomUnits _))
  refine Submodule.span_le.2 (range_subset_iff.2 fun δ ↦ ?_)
  rw [← map_mul, quotient, map_mul]
  exact A.mul_mem (mem (k, δ * γ)) inverse
end
theorem exists_sub_mem_and_smul_sub_mem {E S : Type} [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [SetLike S E] [AddSubgroupClass S E] {W : S}
    (isClosed : IsClosed (W : Set E)) {K : Pt → E} (continuous : Continuous K)
    (constant : ∀ i q q', K (𝔡.partner q) - K (𝔡.monodromyQuotient i • R.point false q) -
      (K (𝔡.partner q') - K (𝔡.monodromyQuotient i • R.point false q')) ∈ W)
    (boundary : ¬ C.diagonal →
      𝔡.turn ≠ 1 ∧ ∀ i, K (𝔡.monodromyQuotient i • x false) - K (x false) ∈ W) :
    (∃ p ≠ x false, K p - K (x false) ∈ W) ∧
      ∀ i, K (𝔡.monodromyQuotient i • x false) - K (x false) ∈ W := by
  set y := x false
  obtain not_diagonal | diagonal := em' C.diagonal
  ·
    obtain ⟨turn_ne, moved⟩ := boundary not_diagonal
    have turn_eq : 𝔡.monodromyQuotient (1, 1) = 𝔡.turn := by simp [monodromyQuotient]
    have ne : 𝔡.turn • y ≠ y := mt IsCancelSMul.eq_one_of_smul turn_ne
    exact ⟨⟨𝔡.turn • y, ne, by simpa only [turn_eq] using moved (1, 1)⟩, moved⟩
  let y' := 𝔡.toPartner • x true
  have zero (k γ) : K y' - K (𝔡.monodromyQuotient (k, γ) • y) ∈ W := by
    let c := 𝔡.monodromyQuotient (k, γ)
    obtain ⟨z, -, centre, meet⟩ := 𝔡.exists_tendsto_smul diagonal γ
    have first : Tendsto (fun u ↦ c • R.point false (γ • 𝔡.branch u)) atImInfty (𝓝 (c • z false)) :=
      (centre false).const_smul c
    have second : Tendsto (fun u ↦ 𝔡.partner (γ • 𝔡.branch u)) atImInfty (𝓝 (c • z false)) := by
      simpa [partner, diagonal, c, meet] using (centre true).const_smul 𝔡.toPartner
    let D (q) := K (𝔡.partner q) - K (c • R.point false q)
    have vanishes : Tendsto (fun u ↦ D (γ • 𝔡.branch u)) atImInfty (𝓝 0) := by
      simpa [D] using! ((continuous.tendsto _).comp second).sub ((continuous.tendsto _).comp first)
    have limit : D R.basePoint - 0 ∈ W := isClosed.mem_of_tendsto (tendsto_const_nhds.sub vanishes)
      (.of_forall fun _ ↦ constant (k, γ) R.basePoint _)
    simpa [D, partner, diagonal, R.point_base] using limit
  have partner_mem : K y' - K y ∈ W := by simpa [monodromyQuotient] using zero 0 1
  refine ⟨⟨y', C.smul_ne diagonal _, partner_mem⟩, fun (k, γ) ↦ ?_⟩
  simpa only [sub_sub_sub_cancel_left] using sub_mem partner_mem (zero k γ)
end Degeneration
end UniformizedModel.PairChart.FamilyThroughPair
end
end

-- New.Shimura.GaloisOrbit.Families.CoverField
section
open MvPolynomial Size Set Filter Topology IntermediateField AffineBranch Ramification LaurentSeries
namespace UniformizedModel
variable {Pt : Type} [TopologicalSpace Pt] {M : UniformizedModel Pt} {x : Bool → Pt} {d X Z e : ℕ}
  {C : M.PairChart x} {Λ Λ' : M.Cover} {τ : ℂ ≃+* ℂ} {μ : ℂˣ}
  {ρ : (Bool × Option M.κ) ⊕ Bool × Λ.Index → ℂ⸨X⸩}
variable (Λ e ρ) in
def Cover.Glues (g : M.Γ) : Bool → Prop
  | true => ∀ a, (ρ (.inr (false, a))).coeff 0 = (ρ (.inr (true, (Λ.twist g).1 a))).coeff 0
  | false => ∃ ζ : ℂˣ, ζ ^ e = 1 ∧
      ∀ a, rescale ζ (ρ (.inr (false, (Λ.twist g).1 a))) = ρ (.inr (false, a))
theorem Cover.glues_twist_iff {g} :
    ∀ {b}, Λ.Glues e (LaurentSeries.twist τ.toRingHom μ ∘ ρ) g b ↔ Λ.Glues e ρ g b
  | true => by simp [Glues]
  | false => (Units.mapEquiv τ.toMulEquiv).surjective.exists.trans <| by
    simp [Glues, rotate_twist_eq_iff, ← map_pow, -AlgHom.coe_mk]
namespace PairChart
variable (C Λ e ρ) in
structure GluesConjugates : Prop where
  regular : ∀ i, 0 ≤ (ρ i).orderTop
  degenerates : C.IsDegenerate fun j c ↦ (ρ (.inl (j, some c))).coeff 0
  exists_isConjugate : ∀ g, Λ.Glues e ρ g C.diagonal →
    ∃ τ, Λ.IsConjugate τ (x false) (g • x C.diagonal)
theorem GluesConjugates.twist (h : C.GluesConjugates e Λ ρ) (τ : ℂ ≃+* ℂ) (μ : ℂˣ) :
    C.GluesConjugates e Λ (twist τ.toRingHom μ ∘ ρ) where
  regular i := le_orderTop_of_coeff_eq_zero (h.regular i)
  degenerates :=
    { eq := by simpa [funext_iff] using h.degenerates.eq
      diagonal_iff := by simpa [IsOffZeroLocus] using h.degenerates.diagonal_iff }
  exists_isConjugate g glues := h.exists_isConjugate g (Cover.glues_twist_iff.1 glues)
theorem GluesConjugates.of_dvd (h : C.GluesConjugates e Λ ρ) {n} (dvd : n ∣ e) :
    C.GluesConjugates n Λ ρ where
  __ := h
  exists_isConjugate g glues := h.exists_isConjugate g <| by
    generalize C.diagonal = b at glues
    cases b
    · exact glues.imp fun _ ↦ .imp_left (rootsOfUnity_le_of_dvd dvd ·)
    · exact glues
namespace FamilyThroughPair
variable {𝓜 : SmallVarietyThrough (C.affinePoint x) d X Z} {R : C.FamilyThroughPair 𝓜}
  (𝔮 : R.GenericMember) (Λ) {σ : GrowthScale} {s : ℕ}
namespace GenericMember
noncomputable def functionField : IntermediateField 𝓜.baseField ℂ :=
  adjoin 𝓜.baseField (range (R.coverCoordinates Λ 𝔮))
noncomputable def generator (i : (Bool × Option M.κ) ⊕ Bool × Λ.Index) : 𝔮.functionField Λ :=
  ⟨R.coverCoordinates Λ 𝔮 i, subset_adjoin _ _ ⟨i, rfl⟩⟩
variable (Λ') in
theorem functionField_le_fiberProduct : 𝔮.functionField Λ ≤ 𝔮.functionField (Λ.fiberProduct Λ') :=
  adjoin.mono _ _ _ <| range_subset_iff.2 fun i ↦ ⟨reindex (fun _ ↦ .inl) i, by cases i <;> rfl⟩
theorem union_subset_functionField :
    coordinatesOff 𝓜.t 𝓜.disc ∪ range (R.coverCoordinates Λ 𝔮) ⊆ 𝔮.functionField Λ :=
  union_subset (coordinatesOff_subset (range_subset_iff.2 (generator_mem_intermediateField _)))
    (subset_adjoin ..)
instance : FiniteDimensional 𝓜.baseField (𝔮.functionField Λ) :=
  𝓜.finiteDimensional_adjoin_range (𝔮.coverCoordinates_mem_integralOver Λ)
variable {Λ}
theorem algHom_ext {F : Type} [Field F] [Algebra 𝓜.baseField F]
    {φ ψ : 𝔮.functionField Λ →ₐ[𝓜.baseField] F}
    (eq : ∀ i, φ (𝔮.generator Λ i) = ψ (𝔮.generator Λ i)) : φ = ψ :=
  algHom_ext_of_eq_adjoin _ rfl fun _ ⟨i, hi⟩ ↦ hi ▸ eq i
theorem finrank_functionField_le :
    Module.finrank 𝓜.baseField (𝔮.functionField Λ) ≤ X * Λ.size ^ 2 := by
  let E := adjoin 𝓜.baseField (range 𝓜.ξ)
  have le : E ≤ adjoin 𝓜.baseField (range (R.coverCoordinates Λ 𝔮)) :=
    adjoin.mono _ _ _ (𝔮.range_ξ_subset Λ)
  let permute (u : Bool → Λ.twists) := R.coverCoordinates Λ 𝔮 ∘ reindex fun j ↦ (u j).1
  have conjugates : MulAction.orbit Gal(ℂ/E) (R.coverCoordinates Λ 𝔮) ⊆ range permute := by
    rintro _ ⟨τ, rfl⟩
    exact (R.exists_comp_coverCoordinates_eq Λ (τ := τ) fun i ↦
      τ.commutes ⟨_, subset_adjoin _ _ ⟨i, congrFun 𝔮.coord_eq.symm i⟩⟩).imp fun _ ↦ .symm
  calc Module.finrank 𝓜.baseField (𝔮.functionField Λ)
    _ = Module.finrank 𝓜.baseField E * Module.finrank E (extendScalars le) := by
        rw [← relfinrank_eq_finrank_of_le, finrank_bot_mul_relfinrank le, functionField]
    _ ≤ X * Nat.card (Bool → Λ.twists) := by
        grw [𝓜.finrank_le, extendScalars_adjoin le, finrank_adjoin_eq_ncard_orbit E Gal(ℂ/E),
          ncard_le_ncard conjugates]
        exact Nat.mul_le_mul_left _ (Finite.card_range_le permute)
    _ ≤ X * Λ.size ^ 2 := by
        grw [Nat.card_fun, Nat.card_coe_set_eq, Λ.ncard_twists_le, Nat.card_eq_fintype_card,
          Fintype.card_bool]
theorem exists_primitive_element (size : Λ.size ≤ σ s) (hX : X ≤ σ s) : ∃ u : 𝔮.functionField Λ,
    𝓜.baseField⟮u⟯ = ⊤ ∧ IsIntegralOfGrowth (σ (s + 9)) (σ (s + 9)) 𝓜.t (u : ℂ) := by
  set g := σ (s + 5) with g_eq
  let S := {a : 𝔮.functionField Λ | IsIntegralOfGrowth g g 𝓜.t a.1}
  obtain ⟨x, growth : ∀ i, x i ∈ S, span_eq, -⟩ :=
    Submodule.exists_fun_fin_finrank_span_eq 𝓜.baseField S
  have degree : Module.finrank 𝓜.baseField (𝔮.functionField Λ) ≤ 2 ^ g :=
    GrowthScale.le_two_pow_of_le (𝔮.finrank_functionField_le.trans (by (focus (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; exact GrowthScale.le_dim_of_le_add_two (by omega))))
  let h : 𝓜.baseField :=
    ⟨aeval 𝓜.t 𝓜.disc, eval₂_mem (by simp) (range_subset_iff.1 (subset_adjoin ℚ _))⟩
  have h_ne : h ^ Λ.size ≠ 0 := by simp [h, Subtype.ext_iff, 𝓜.isDiscriminant.ne]
  have spans (i) : 𝔮.generator Λ i ∈ Submodule.span 𝓜.baseField (range x) := by
    have integral : IsIntegralOfGrowth Λ.size Λ.size 𝓜.ξ (𝔮.generator Λ i : ℂ) :=
      𝔮.coord_eq ▸ R.isIntegralOfGrowth_coverCoordinates Λ _ i
    rw [span_eq, ← Submodule.smul_mem_iff _ h_ne]
    exact Submodule.subset_span ((𝓜.isDiscriminant.pow_mul integral).mono (by (focus (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)) (by (focus (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)))
  have top : adjoin 𝓜.baseField (range x) = ⊤ := by
    refine top_unique ((adjoin_range_coord_eq_top ..).ge.trans (adjoin_le_iff.2 ?_))
    rintro _ ⟨i, rfl⟩
    exact algebra_adjoin_le_adjoin _ _ (Algebra.span_le_adjoin _ _ (spans i))
  obtain ⟨c, c_le, primitive⟩ := exists_primitive_element_coeff_le_finrank top
  rw [finrank_top'] at c_le
  have term (i) : IsIntegralOfGrowth (g + g) g 𝓜.t (c i * x i : ℂ) := by
    simpa using (IntegrallyDominates.natCast ((c_le i).trans degree)).mul (growth i)
  have sum : IsIntegralOfGrowth (g + g + g) g 𝓜.t (∑ i, c i * x i : ℂ) :=
    .sum (by grw [Finset.card_fin, Submodule.finrank_le, degree]) fun i _ ↦ term i
  exact ⟨_, primitive, by simpa using sum.mono (by (focus have := (g_eq.le); open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))) (by (focus have := (g_eq.le); open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)))⟩
variable (Λ) in
theorem exists_algHom_apply_generator (γ : R.G) :
    ∃ η : 𝔮.functionField Λ →ₐ[𝓜.baseField] 𝔮.functionField Λ,
      ∀ i, (η (𝔮.generator Λ i) : ℂ) = R.coverCoordinates Λ (γ • 𝔮.1) i := by
  obtain ⟨c, -, -, c_eq⟩ := 𝔮.exists_branch_comp_coord_eq Λ
  have above : c (γ • 𝔮.1) ∘ regularOff.base = 𝓜.t :=
    calc _ = R.p (γ • 𝔮.1) := c.apply_eq _
      _ = 𝓜.t := (R.p.apply_smul γ _).trans 𝔮.p_eq
  obtain ⟨η, conjugate⟩ :=
    regularOff.exists_conjugate_eq_comp_coord (𝔮.finiteEtaleAway Λ AlgebraicNumber).etale above
  have eq : η.toAlgHom ∘ R.coverCoordinates Λ 𝔮 = R.coverCoordinates Λ (γ • 𝔮.1) :=
    conjugate.trans (c_eq _)
  have maps : (𝔮.functionField Λ).map η.toAlgHom ≤ 𝔮.functionField Λ := by
    rw [functionField, adjoin_map, ← range_comp, eq, R.coverCoordinates_smul]
    exact adjoin.mono _ _ _ (range_comp_subset_range ..)
  exact ⟨(IntermediateField.inclusion maps).comp (equivMap _ _).toAlgHom, congrFun eq⟩
variable (Λ) in
noncomputable def deckHom (γ : R.G) : 𝔮.functionField Λ →ₐ[𝓜.baseField] 𝔮.functionField Λ :=
  (𝔮.exists_algHom_apply_generator Λ γ).choose
theorem coe_deckHom_generator (γ : R.G) (i) :
    (𝔮.deckHom Λ γ (𝔮.generator Λ i) : ℂ) = R.coverCoordinates Λ (γ • 𝔮.1) i :=
  (𝔮.exists_algHom_apply_generator Λ γ).choose_spec i
theorem deckHom_generator (γ : R.G) (i) : 𝔮.deckHom Λ γ (𝔮.generator Λ i) =
    𝔮.generator Λ (reindex (fun j ↦ Λ.twist ((R.point j).monodromy γ)) i) :=
  Subtype.ext ((𝔮.coe_deckHom_generator γ i).trans (congrFun (R.coverCoordinates_smul Λ γ _) i))
theorem ncard_mul_le_finrank_of_isSparse {B : Set (𝔮.functionField Λ →+* ℂ⸨X⸩)} {b y}
    (expansion : ∀ φ ∈ B, IsPuiseuxBranch e b y φ)
    {K : ℕ} (rare : ∀ φ ∈ B, IsSparse K fun γ ↦ φ.comp (𝔮.deckHom Λ γ) ∈ B) :
    B.ncard * K ≤ Module.finrank 𝓜.baseField (𝔮.functionField Λ) := by
  let η := 𝔮.deckHom Λ
  have one : η 1 = .id .. :=
    𝔮.algHom_ext fun i ↦ Subtype.ext (by rw [coe_deckHom_generator, one_smul]; rfl)
  have mul (γ δ) : η (γ * δ) = (η δ).comp (η γ) := 𝔮.algHom_ext fun i ↦ Subtype.ext <| by
    rw [AlgHom.comp_apply, 𝔮.deckHom_generator γ, coe_deckHom_generator, coe_deckHom_generator,
      mul_smul, R.coverCoordinates_smul, Function.comp_apply]
  let Ω := {φ : 𝔮.functionField Λ →+* ℂ⸨X⸩ // IsPuiseuxBranch e b y φ}
  obtain ⟨_, card_le⟩ : Finite Ω ∧ Nat.card Ω ≤ _ := finite_and_card_isPuiseuxBranch_le_finrank
  let _ : MulAction R.G Ω :=
    { smul γ φ := ⟨φ.1.comp (η γ), φ.2.comp (η γ)⟩
      one_smul φ := Subtype.ext congr(φ.1.comp ($one).toRingHom)
      mul_smul γ δ φ := Subtype.ext (have eqStep1 := mul γ δ; congr(φ.1.comp (($eqStep1)).toRingHom)) }
  calc B.ncard * K = ((↑) ⁻¹' B : Set Ω).ncard * K := by
        rw [ncard_preimage_of_injective_subset_range Subtype.val_injective
          (by simpa using! expansion)]
    _ ≤ _ := (IsSparse.ncard_mul_le fun φ : Ω ↦ rare φ).trans card_le
end GenericMember
variable {𝔮 Λ}
noncomputable def gluingBranches (le : 𝔮.functionField Λ ≤ 𝔮.functionField Λ') (e : ℕ)
    (b : Fin d → ℕ) : Finset (𝔮.functionField Λ →+* ℂ⸨X⸩) :=
  have finite : Set.Finite
      {χ | IsPuiseuxBranch e b 𝓜.t χ ∧ C.GluesConjugates e Λ' (χ ∘ 𝔮.generator Λ')} :=
    .subset finite_and_card_isPuiseuxBranch_le_finrank.1 fun _ ↦ And.left
  (finite.image (·.comp (IntermediateField.inclusion le).toRingHom)).toFinset
theorem mem_gluingBranches {le : 𝔮.functionField Λ ≤ 𝔮.functionField Λ'} {b φ} :
    φ ∈ gluingBranches le e b ↔
      ∃ χ, (IsPuiseuxBranch e b 𝓜.t χ ∧ C.GluesConjugates e Λ' (χ ∘ 𝔮.generator Λ')) ∧
        χ.comp (IntermediateField.inclusion le).toRingHom = φ :=
  Finite.mem_toFinset _
theorem isPuiseuxBranch_of_mem_gluingBranches {le : 𝔮.functionField Λ ≤ 𝔮.functionField Λ'} {b φ}
    (hφ : φ ∈ gluingBranches le e b) : IsPuiseuxBranch e b 𝓜.t φ := by
  obtain ⟨χ, ⟨branch, -⟩, rfl⟩ := mem_gluingBranches.1 hφ
  exact branch.comp _
end FamilyThroughPair
end PairChart
end UniformizedModel
end

-- New.Shimura.GaloisOrbit.Families.FewBranches
alias Up1048_funext := funext
alias Up1048_deck := deck
section
open MvPolynomial Size Set Filter Topology Complex Ramification AffineBranch LaurentSeries
open Modular (HasQExpansion)
open IntermediateField (adjoin adjoin_adjoin_left)
open UpperHalfPlane hiding I
noncomputable section
namespace UniformizedModel.PairChart.FamilyThroughPair
variable {Pt : Type} [TopologicalSpace Pt] {M : UniformizedModel Pt}
  {x : Bool → Pt} {d X Z : ℕ} {C : M.PairChart x} {𝓜 : SmallVarietyThrough (C.affinePoint x) d X Z}
  {R : C.FamilyThroughPair 𝓜} {𝔮 : R.GenericMember} {Λ Λ' : M.Cover} {β : C(ℍ, R.Y)}
  {σ : GrowthScale} {r K : ℕ} {b : Fin d → ℕ} {y : Fin d → ℂ}
section Branches
variable {γ γ' : R.G} {e : ℕ} [NeZero e] {φ : 𝔮.functionField Λ →+* ℂ⸨X⸩}
  {le : 𝔮.functionField Λ ≤ 𝔮.functionField Λ'}
omit [NeZero e] in
variable (R) in
theorem exists_lift_monomialDisc (misses : ∀ u : ℍ, aeval (monomialDisc b y u) 𝓜.disc ≠ 0) :
    ∃ β : C(ℍ, R.Y), ∀ u, R.p (β u) = monomialDisc b y u := by
  let g : C(ℍ, _) := ⟨(monomialDisc b y ·), by unfold monomialDisc weightedSMul; fun_prop⟩
  have base (u) : g u ∈ R.p.base := (R.eval_discr _).trans_ne (misses u)
  obtain ⟨q, above⟩ := R.p.range_eq.ge (base .I)
  obtain ⟨β, -, lifts⟩ := (R.p.isCoveringMapOn.existsUnique_continuousMap_lifts g above base).exists
  exact ⟨β, congrFun lifts⟩
omit [NeZero e] in
theorem exists_vadd_one_eq_smul (lifts : ∀ u, R.p (β u) = monomialDisc b y u)
    (periodic : ∀ u, R.coord (β ((1 : ℝ) +ᵥ u)) = R.coord (β u)) :
    ∃ loop : R.G, ∀ u, β ((1 : ℝ) +ᵥ u) = loop • β u := by
  have closes (u) : R.branch (β ((1 : ℝ) +ᵥ u)) = R.branch (β u) :=
    regularOff.point_ext 𝓜.isDiscriminant.ne
      (by simp [R.branch_comp_base, lifts, monomialDisc, add_comm, qParam_add_one])
      (by simpa only [Function.comp_def, R.branch_coord] using! periodic u)
  exact R.isQuotientCoveringMap.exists_eq_smul_of_comp_eq β.continuous
    (β.continuous.comp (isometry_real_vadd 1).continuous) (Up1048_funext closes)
theorem exists_hasQExpansion (misses : ∀ u : ℍ, aeval (monomialDisc b y u) 𝓜.disc ≠ 0)
    {k : Type} [Field k] [Algebra k ℂ]
    [Algebra ℚ k] [Algebra.IsAlgebraic ℚ k] {ψ : 𝔮.coverRing Λ k →+* ℂ⸨X⸩}
    (curve : ∀ i, ψ (regularOff.base i) = .single (e * b i : ℤ) (y i))
    (constants : ∀ c, ψ (algebraMap k _ c) = .C (algebraMap k ℂ c)) :
    ∃ s : C(ℍ, ComplexPoint k (𝔮.coverRing Λ k)),
      (𝔮.finiteEtaleAway Λ k).etale.domain ∘ s = (fun u : ℍ ↦ monomialDisc b y u) ∧
        ∀ a, HasQExpansion e (s · a) (ψ a) := by
  have expands (i) : HasQExpansion e (monomialDisc b y · i) (ψ (regularOff.base i)) := by
    simpa only [curve] using! hasQExpansion_weightedSMul i
  exact ComplexPoint.exists_hasQExpansion_apply
    (φ := ⟨ψ, by simp [constants, algebraMap_eq_hahnSeriesC]⟩) (𝔮.finiteEtaleAway Λ k) expands
    fun u ↦ (aeval_map_algebraMap ..).trans_ne (misses u)
theorem norm_coeff_le {a : 𝔮.functionField Λ} {D g : ℕ}
    (hφ : IsPuiseuxBranch e b y φ) (misses : ∀ u : ℍ, aeval (monomialDisc b y u) 𝓜.disc ≠ 0)
    (growth : IsIntegralOfGrowth g D 𝓜.t (a : ℂ)) (n : ℕ) :
    ‖(φ a).coeff n‖ ≤ 2 ^ g * (1 + ‖y‖) ^ D := by
  let B := 𝔮.coverRing Λ ℚ
  have mem : ↑a ∈ B := regularOff.mem_of_mem_adjoin_of_mem_integralOver
    (𝔮.finiteEtaleAway Λ ℚ).etale ((adjoin_adjoin_left ..).le a.2)
    (integralOver_le ((subset_insert ..).trans subset_integralOver) growth.isIntegral)
  have le : B ≤ ((𝔮.functionField Λ).restrictScalars ℚ).toSubalgebra :=
    Algebra.adjoin_le (𝔮.union_subset_functionField Λ)
  let ψ := φ.comp (Subalgebra.inclusion le).toRingHom
  obtain ⟨s, lifts, expands⟩ := exists_hasQExpansion misses (ψ := ψ) hφ
    fun c ↦ by simp [-HahnSeries.C_apply]
  have base_le (u j) : ‖s u (regularOff.base j)‖ ≤ 1 + ‖y‖ := by
    have above : s u (regularOff.base j) = monomialDisc b y u j := congr($lifts u j)
    grw [above, norm_le_pi_norm _ j,
      norm_weightedSMul_le (Function.Periodic.norm_qParam_lt_one one_pos u.im_pos).le]
    simp
  have growth_B : IsIntegralOfGrowth g D regularOff.base (⟨a, mem⟩ : B) :=
    growth.subring (A := B.toSubring) _ mem
  exact (expands ⟨a, mem⟩).norm_coeff_le
    (fun u ↦ growth_B.norm_map_le (s u).toRingHom (by simp) (base_le u)) n
theorem exists_ramificationIndex_le (hφ : IsPuiseuxBranch e b y φ) :
    ∃ k ≤ X, ∃ (n : ℕ) (_ : NeZero n), e = k * n ∧ IsPuiseuxBranch n (k • b) y φ ∧
      ∀ c, ∃ g, substXPow n g = φ (𝔮.generator Λ (.inl c)) := by
  let E := adjoin 𝓜.baseField (range 𝓜.ξ)
  have le : E ≤ 𝔮.functionField Λ := adjoin.mono _ _ _ (𝔮.range_ξ_subset Λ)
  let ι := IntermediateField.inclusion le
  obtain ⟨k, k_le, n, ne, ψ, rfl, -, eq : ∀ a : E, substXPow n (ψ a) = φ (ι a)⟩ :=
    (hφ.comp ι).exists_substXPow_eq
  refine ⟨k, k_le.trans 𝓜.finrank_le, n, ne, rfl, fun i ↦ ?_, fun c ↦ ?_⟩
  ·
    simp [hφ i, mul_assoc, mul_left_comm]
  ·
    have mem : ↑(𝔮.generator Λ (.inl c)) ∈ E :=
      IntermediateField.subset_adjoin _ _ ⟨c, congrFun 𝔮.coord_eq.symm c⟩
    exact ⟨_, eq ⟨_, mem⟩⟩
variable (β e φ) in
def IsExpansionAlong : Prop := ∃ τ : ℂ ≃+* ℂ, ∀ c,
  HasQExpansion e (fun u ↦ R.coverCoordinates Λ (β u) c) (twist τ.toRingHom 1 (φ (𝔮.generator Λ c)))
omit [NeZero e] in
theorem exists_ringHom_coverRing (hy : AlgebraicIndependent ℚ y) (hφ : IsPuiseuxBranch e b 𝓜.t φ) :
    ∃ (τ : ℂ ≃+* ℂ) (ψ : 𝔮.coverRing Λ AlgebraicNumber →+* ℂ⸨X⸩),
      (∀ i, ψ (regularOff.base i) = .single (e * b i : ℤ) (y i)) ∧
      (∀ c, ψ (algebraMap AlgebraicNumber _ c) = .C (algebraMap _ ℂ c)) ∧
      ∀ c, ψ (regularOff.coord c) = twist τ.toRingHom 1 (φ (𝔮.generator Λ c)) := by
  let k := AlgebraicNumber
  let F := IntermediateField.adjoin (𝔮.functionField Λ) (algebraicClosure ℚ ℂ : Set ℂ)
  obtain ⟨τ, ψ' : F →+* ℂ⸨X⸩, moves : τ ∘ 𝓜.t = y, extension, constants⟩ :=
    φ.exists_twist_extension 𝓜.algebraicIndependent hy
  let φ' := (twist τ.toRingHom 1).comp φ
  change ∀ a, ψ' (algebraMap _ F a) = φ' a at extension
  have hφ' : IsPuiseuxBranch e b y φ' := hφ.twist τ 1 (by simpa)
  have le : (𝔮.coverRing Λ k).toSubring ≤ F.toSubring := by
    rw [GenericMember.coverRing, regularOff, Algebra.adjoin_eq_ring_closure, Subring.closure_le]
    exact union_subset (range_subset_iff.2 fun c ↦ IntermediateField.subset_adjoin _ _ c.2)
      fun a mem ↦ F.algebraMap_mem ⟨a, 𝔮.union_subset_functionField Λ mem⟩
  exact ⟨τ, ψ'.comp (Subring.inclusion le), fun i ↦ (extension ⟨𝓜.t i, _⟩).trans (hφ' i),
    constants, fun c ↦ extension (𝔮.generator Λ c)⟩
theorem exists_isExpansionAlong (hy : AlgebraicIndependent ℚ y)
    (lifts : ∀ u, R.p (β u) = monomialDisc b y u)
    (hφ : IsPuiseuxBranch e b 𝓜.t φ) : ∃ δ : Up1048_deck R.p, IsExpansionAlong (δ⁻¹ • β) e φ := by
  obtain ⟨τ, ψ, curve : ∀ i, ψ (regularOff.base i) = .single (e * b i : ℤ) (y i), constants,
      ψ_coord : ∀ c, ψ (regularOff.coord c) = twist τ.toRingHom 1 (φ (𝔮.generator Λ c))⟩ :=
    exists_ringHom_coverRing hy hφ
  have misses (u : ℍ) : aeval (monomialDisc b y u) 𝓜.disc ≠ 0 := by
    simp [← lifts, ← R.eval_discr, R.p.eval_discr_ne_zero]
  let π := (𝔮.finiteEtaleAway Λ AlgebraicNumber).etale.domain
  obtain ⟨s, above : π ∘ s = fun u : ℍ ↦ monomialDisc b y u,
      expands : ∀ a, HasQExpansion e (s · a) (ψ a)⟩ := exists_hasQExpansion misses curve constants
  obtain ⟨c, onto, -, c_eq : ∀ q, c q ∘ regularOff.coord = R.coverCoordinates Λ q⟩ :=
    𝔮.exists_branch_comp_coord_eq Λ
  obtain ⟨q₀, meet : c q₀ = s .I⟩ := onto _
  have fibre : R.p (β .I) = R.p q₀ := by
    rw [lifts, ← c.apply_eq, meet, ← congrFun above .I, Function.comp]
  obtain ⟨δ, moves : δ • q₀ = β .I⟩ := R.p.exists_smul_eq fibre
  let s' := c.1.comp (δ⁻¹ • β)
  have both : π ∘ s = π ∘ s' := above.trans (by simp [π, s', Function.comp_def, c.apply_eq, lifts])
  have same : ⇑s = s' := (T2Space.isSeparatedMap π).eq_of_comp_eq
    π.isLocalHomeomorph.isLocallyInjective s.2 s'.2 both .I (by simp [s', ← moves, meet])
  have values (u i) : s u (regularOff.coord i) = R.coverCoordinates Λ (δ⁻¹ • β u) i := by
    rw [same]
    exact congrFun (c_eq _) i
  exact ⟨δ, τ, fun i ↦ by simpa only [values, ψ_coord] using! expands (regularOff.coord i)⟩
namespace IsExpansionAlong
variable {χ : 𝔮.functionField (Λ.fiberProduct Λ') →+* ℂ⸨X⸩}
  {le : 𝔮.functionField Λ ≤ 𝔮.functionField (Λ.fiberProduct Λ')}
omit [NeZero e] in
theorem of_fiberProduct (h : IsExpansionAlong β e χ) :
    IsExpansionAlong β e (χ.comp (IntermediateField.inclusion le).toRingHom) :=
  h.imp fun _ h ↦ Sum.rec (h <| .inl ·) fun (j, a) ↦ h (.inr (j, .inl a))
omit [NeZero e] in
theorem smul (h : IsExpansionAlong β e φ) (γ : R.G) :
    IsExpansionAlong (γ • β) e (φ.comp (𝔮.deckHom Λ γ).toRingHom) :=
  h.imp fun _ h c ↦ by simpa [R.coverCoordinates_smul, 𝔮.deckHom_generator] using h _
theorem exists_degeneration (h : IsExpansionAlong (γ • β) e φ)
    (unramified : ∀ c, ∃ g, substXPow e g = φ (𝔮.generator Λ (.inl c)))
    {n} (respects : C.GluesConjugates n Λ (φ ∘ 𝔮.generator Λ))
    (lifts : ∀ u, R.p (β u) = monomialDisc b y u) :
    ∃ 𝔡 : R.Degeneration, 𝔡.branch = β := by
  obtain ⟨τ, h⟩ := h
  let ψ := twist τ.toRingHom 1 ∘ φ ∘ 𝔮.generator Λ
  replace respects : C.GluesConjugates n Λ ψ := respects.twist τ 1
  choose g₀ g₀_eq using unramified
  let g (c) := twist τ.toRingHom 1 (g₀ c)
  have g_eq (c) : substXPow e (g c) = ψ (.inl c) := by
    ext
    simp [g, ψ, ← g₀_eq, coeff_substXPow_eq_ite, apply_ite τ]
  have regular (c) : 0 ≤ (g c).orderTop :=
    (le_orderTop_substXPow_iff (e := e)).1 (by simpa [g_eq] using respects.regular (.inl c))
  have expands (c) : HasQExpansion 1 (fun u ↦ R.coord (β u) c) (g c) := by
    have along : HasQExpansion e (fun u ↦ R.coord (γ • β u) c) (ψ (.inl c)) := h (.inl c)
    rw [← Modular.hasQExpansion_substXPow_iff (one_mul e), g_eq]
    simpa only [R.coord_smul] using along
  let disc (q j c) := LaurentSeries.eval (g (j, some c)) q
  have differentiableOn (j) : DifferentiableOn ℂ (disc · j) (Metric.ball 0 1) :=
    differentiableOn_pi.2 fun _ ↦
      differentiableOn_eval_of_zero_le_orderTop (expands _).mem_convergent (regular _)
  have extendsOverPuncture (j) : ExtendsOverPuncture (disc · j) (M.ratio C.i₀ ∘ R.point j ∘ β) :=
    ⟨(differentiableOn j).continuousOn, fun u ↦ Up1048_funext fun c ↦ by
      simpa using! (expands (j, some c)).eval_qParam u⟩
  have centre : (fun j c ↦ (ψ (.inl (j, some c))).coeff 0) = disc 0 := by
    simp [disc, ← g_eq, eval_zero_right, coeff_substXPow_eq_ite]
  have degenerates : C.IsDegenerate (disc 0) := centre ▸ respects.degenerates
  obtain ⟨loop, vadd_one⟩ := exists_vadd_one_eq_smul lifts fun u ↦ Up1048_funext fun c ↦ by
    simpa using (expands c).vadd_eq u
  have analytic : AnalyticOnNhd ℂ (R.p ∘ β ∘ ofComplex) upperHalfPlaneSet :=
    .congr isOpen_upperHalfPlaneSet (fun u _ ↦ analyticAt_monomialDisc (b := b) (y := y) u)
      fun u hu ↦ by simp [lifts, ofComplex_apply_of_im_pos hu]
  have isHolomorphicAt u (hu : u ∈ upperHalfPlaneSet) : R.p.IsHolomorphicAt (β ∘ ofComplex) u :=
    ⟨β.continuous.continuousAt.comp (mdifferentiableAt_ofComplex hu).continuousAt, analytic u hu⟩
  exact ⟨{ branch := β, localMonodromy := loop, disc, isHolomorphicAt, vadd_one, differentiableOn,
            extendsOverPuncture, degenerates }, rfl⟩
variable {𝔡 : R.Degeneration}
theorem glues_iff_exists_monodromyQuotient_mem_group (h : IsExpansionAlong (γ • 𝔡.branch) e φ)
    {g : M.Γ} : Λ.Glues e (φ ∘ 𝔮.generator Λ) (g * 𝔡.toPartner) C.diagonal ↔
      ∃ k, g * 𝔡.monodromyQuotient (k, γ) ∈ Λ.group := by
  obtain ⟨τ, h⟩ := h
  rw [← Cover.glues_twist_iff (τ := τ) (μ := 1)]
  set ψ := twist τ.toRingHom 1 ∘ φ ∘ 𝔮.generator Λ
  have expands (j a) : HasQExpansion e (fun u ↦ Λ.value C.i₀ (R.point j (γ • 𝔡.branch u)) a)
      (ψ (.inr (j, a))) := h (.inr (j, a))
  set g' := g * 𝔡.toPartner
  let π := (Λ.twist g').1
  have group_iff {z z'} (ne : M.θ z C.i₀ ≠ 0) {k}
      (meet : 𝔡.monodromyQuotient (k, γ) • z = 𝔡.toPartner • z') :
      (∀ a, Λ.value C.i₀ z' (π a) = Λ.value C.i₀ z a) ↔
        g * 𝔡.monodromyQuotient (k, γ) ∈ Λ.group := by
    simp only [Λ.mem_group_iff ne, π, g', mul_smul, meet, ← Λ.value_smul, eq_comm]
  cases diagonal : C.diagonal
  case true =>
    obtain ⟨z, z_ne, limit, meet⟩ := 𝔡.exists_tendsto_smul diagonal γ
    have constant (j a) : (ψ (.inr (j, a))).coeff 0 = Λ.value C.i₀ (z j) a :=
      (expands j a).coeff_zero_eq_of_tendsto
        ((Λ.continuousAt_value (z_ne j) a).tendsto.comp (limit j))
    have mem_iff (k) : Λ.Glues e ψ g' true ↔ g * 𝔡.monodromyQuotient (k, γ) ∈ Λ.group := by
      simp only [Cover.Glues, constant, ← group_iff (z_ne false) (meet k), π, eq_comm]
    exact ⟨fun glues => ⟨0, (mem_iff 0).1 glues⟩, fun ⟨k, mem⟩ => (mem_iff k).2 mem⟩
  case false =>
    let y (u : ℍ) := R.point false (γ • 𝔡.branch u)
    have meet (n : ℕ) (u) : 𝔡.monodromyQuotient (n, γ) • y u = 𝔡.toPartner • y ((n : ℝ) +ᵥ u) := by
      simp [y, Degeneration.monodromyQuotient, Degeneration.partner, 𝔡.vadd_natCast, Lift.map_smul,
        𝔡.toPartner_eq_one, diagonal, mul_smul]
    calc Λ.Glues e ψ g' false
      _ ↔ ∃ n : ℕ, ∀ u a, Λ.value C.i₀ (y ((n : ℝ) +ᵥ u)) (π a) = Λ.value C.i₀ (y u) a :=
        Modular.exists_rescale_eq_iff_exists_vadd (expands false <| π ·) (expands false)
      _ ↔ ∃ n, g * 𝔡.monodromyQuotient (n, γ) ∈ Λ.group := by
        simp only [y, group_iff (R.θ_ne_zero false _) (meet ..), forall_const]
theorem actsAsGaloisConjugation (deep : IsExpansionAlong (γ' • 𝔡.branch) e χ)
    (respects : C.GluesConjugates e _ (χ ∘ 𝔮.generator _))
    (h : IsExpansionAlong (γ • 𝔡.branch) e (χ.comp (IntermediateField.inclusion le).toRingHom)) :
    𝔡.ActsAsGaloisConjugation Λ Λ' γ := fun k => by
  let c := 𝔡.monodromyQuotient (k, γ)
  have glues := (h.glues_iff_exists_monodromyQuotient_mem_group (g := c⁻¹)).2 ⟨k, by simp [c]⟩
  obtain ⟨k', alike⟩ : ∃ k', c⁻¹ * 𝔡.monodromyQuotient (k', γ') ∈ Λ.group :=
    deep.of_fiberProduct.glues_iff_exists_monodromyQuotient_mem_group.1 glues
  let c' := 𝔡.monodromyQuotient (k', γ')
  have glues' : Cover.Glues e _ (χ ∘ 𝔮.generator _) (c'⁻¹ * 𝔡.toPartner) C.diagonal :=
    deep.glues_iff_exists_monodromyQuotient_mem_group.2 ⟨k', by simp [c']⟩
  obtain ⟨τ, conjugate⟩ := respects.exists_isConjugate _ glues'
  refine ⟨c', ⟨(k', γ'), rfl⟩, alike, τ, ?_⟩
  simpa [mul_smul, Degeneration.partner, R.point_base] using conjugate.of_fiberProduct.2
end IsExpansionAlong
theorem card_gluingBranches_mul_le {I : Type} [Finite I] {𝔡 : I → R.Degeneration} {n : I → ℕ}
    (complete : ∀ φ : 𝔮.functionField (Λ.fiberProduct Λ') →+* ℂ⸨X⸩,
      IsPuiseuxBranch e b 𝓜.t φ → C.GluesConjugates e _ (φ ∘ 𝔮.generator _) →
        ∃ i, n i ∣ e ∧ ∃ γ : R.G, IsExpansionAlong (γ • (𝔡 i).branch) (n i) φ)
    (sparse : ∀ i, IsSparse K ((𝔡 i).ActsAsGaloisConjugation Λ Λ')) :
    (gluingBranches (𝔮.functionField_le_fiberProduct Λ Λ') e b).card * K ≤
      Nat.card I * Module.finrank 𝓜.baseField (𝔮.functionField Λ) := by
  classical
  have := Fintype.ofFinite I
  set S := gluingBranches (𝔮.functionField_le_fiberProduct Λ Λ') e b
  let Along (i) (φ : 𝔮.functionField Λ →+* ℂ⸨X⸩) (γ : R.G) :=
    IsExpansionAlong (γ • (𝔡 i).branch) (n i) φ
  let B (i) := S.filter fun φ ↦
    (∃ δ, Along i φ δ) ∧ ∀ γ, Along i φ γ → (𝔡 i).ActsAsGaloisConjugation Λ Λ' γ
  have share (i) : (B i).card * K ≤ Module.finrank 𝓜.baseField (𝔮.functionField Λ) := by
    rw [← ncard_coe_finset, Finset.coe_filter]
    refine 𝔮.ncard_mul_le_finrank_of_isSparse
      (fun _ ↦ isPuiseuxBranch_of_mem_gluingBranches ∘ And.left) ?_
    rintro φ ⟨-, ⟨δ, along⟩, -⟩
    refine .of_mul_right δ⁻¹ ((sparse i).mono fun γ ⟨_, _, acts⟩ ↦ acts γ ?_)
    simpa only [Along, mul_smul, inv_smul_smul] using! along.smul (γ * δ⁻¹)
  have cover : S ⊆ Finset.univ.biUnion B := fun _ mem ↦ by
    obtain ⟨χ, ⟨branch, respects⟩, rfl⟩ := mem_gluingBranches.1 mem
    obtain ⟨i, dvd, γ, deep⟩ := complete χ branch respects
    have := NeZero.mk (ne_zero_of_dvd_ne_zero (NeZero.ne e) dvd)
    exact Finset.subset_biUnion_of_mem B (Finset.mem_univ i) <| Finset.mem_filter.2
      ⟨mem, ⟨γ, deep.of_fiberProduct⟩, fun _ ↦ deep.actsAsGaloisConjugation (respects.of_dvd dvd)⟩
  grw [Finset.card_le_card cover, Finset.card_biUnion_le, Finset.sum_mul, share]
  simp
end Branches
variable (R) in
theorem exists_card_gluingBranches_mul_le (hb : ∀ i, b i ≤ σ r) (hX : X ≤ σ r)
    {Λ' : ℕ → M.Cover} (sparse : ∀ 𝔡 : R.Degeneration, 𝔡.ExhaustionLE (σ (r + 21)) →
      ∀ᶠ j in atTop, IsSparse K (𝔡.ActsAsGaloisConjugation Λ (Λ' j))) :
    ∃ j, ∀ (𝔮 : R.GenericMember) (e) [NeZero e],
      (gluingBranches (𝔮.functionField_le_fiberProduct Λ (Λ' j)) e b).card * K ≤
        (X + 1) * X * Module.finrank 𝓜.baseField (𝔮.functionField Λ) := by
  choose y hy far using fun k : Fin (X + 1) ↦
    exists_forall_exhaustion_le (b := k.1 • b) (𝓜.isDiscriminant.polySizeLE.mono (by (focus (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)))
      𝓜.disc_ne_zero fun i ↦ σ.mul_le (k.is_le.trans hX) (hb i)
  choose β lifts using fun k ↦ R.exists_lift_monomialDisc fun u ↦ (far k u).1
  let translate (κ : Fin (X + 1) × (Up1048_deck R.p ⧸ R.group)) := κ.2.out⁻¹ • β κ.1
  have above (κ u) : R.p (translate κ u) = monomialDisc (κ.1.1 • b) (y κ.1) u :=
    (R.p.apply_smul ..).trans (lifts κ.1 u)
  let I := {κ // ∃ 𝔡 : R.Degeneration, 𝔡.branch = translate κ}
  choose 𝔡 branch_eq using fun κ : I ↦ κ.2
  have few : Nat.card I ≤ (X + 1) * X :=
    (Finite.card_subtype_le _).trans (by simpa using! Nat.mul_le_mul_left (X + 1) R.degree_le)
  have low (κ) : (𝔡 κ).ExhaustionLE (σ (r + 21)) := fun u lt ↦ ⟨R.p.eval_discr_ne_zero _, by
    simpa only [branch_eq, above, MvPolynomial.exhaustion, ← R.eval_discr] using! (far _ u).2 lt⟩
  obtain ⟨j, rare : ∀ κ, IsSparse K ((𝔡 κ).ActsAsGaloisConjugation Λ (Λ' j))⟩ :=
    (eventually_all.2 fun κ ↦ sparse _ (low κ)).exists
  refine ⟨j, fun 𝔮 e _ ↦ ?_⟩
  let order (κ : I) : ℕ := κ.1.1
  suffices complete : ∀ φ, IsPuiseuxBranch e b 𝓜.t φ →
      C.GluesConjugates e _ (φ ∘ 𝔮.generator (Λ.fiberProduct (Λ' j))) →
      ∃ κ, e / order κ ∣ e ∧ ∃ γ : R.G, IsExpansionAlong (γ • (𝔡 κ).branch) (e / order κ) φ from
    (card_gluingBranches_mul_le complete rare).trans (by grw [few])
  intro φ hφ respects
  obtain ⟨k, k_le, n, _, rfl, branch, unramified⟩ := exists_ramificationIndex_le hφ
  lift k to Fin (X + 1) using Nat.lt_succ_of_le k_le
  obtain ⟨δ, along⟩ := exists_isExpansionAlong (hy k) (lifts k) branch
  obtain ⟨γ, out_eq⟩ := QuotientGroup.mk_out_eq_mul R.group δ
  have same : δ⁻¹ • β k = γ • translate (k, (QuotientGroup.mk δ : _ ⧸ R.group)) := by
    simp only [translate, out_eq]
    let g : Up1048_deck R.p := γ.val
    change δ⁻¹ • β k = g • (δ * g)⁻¹ • β k
    rw [← mul_smul, mul_inv_rev, mul_inv_cancel_left]
  rw [same] at along
  let κ : I := ⟨(k, (QuotientGroup.mk δ : _ ⧸ R.group)), along.exists_degeneration unramified respects (above _)⟩
  have n_eq : k * n / order κ = n :=
    Nat.mul_div_cancel_left n (Nat.pos_of_mul_pos_right (NeZero.pos (k * n)))
  refine ⟨κ, ?_⟩
  rw [n_eq, branch_eq]
  exact ⟨dvd_mul_left .., γ, along⟩
end UniformizedModel.PairChart.FamilyThroughPair
end
end

-- New.Shimura.GaloisOrbit.Families.MonodromyCongruence
section
open Matrix Module Set
namespace UniformizedModel
variable {Pt ι : Type} [TopologicalSpace Pt] [Fintype ι] [DecidableEq ι] {M : UniformizedModel Pt}
  {d X Z N s : ℕ} {σ : GrowthScale}
variable (M ι) in
structure LevelLattice where
  φ : M.Γ →* Matrix ι ι ℤ
  frames : Subgroup (GL ι ℤ)
  exists_sublattice : ∃ D : Matrix ι ι ℤ, D.det ≠ 0 ∧
    ∀ g, ∃ u : Matrix ι ι ℤ, u.map ((↑) : ℤ → ZMod 4) = 1 ∧ D * φ g = u * D
  IsConjugateMod (r : ℕ) [NeZero r] : (ℂ ≃+* ℂ) → Pt → Pt → Prop
  map_eq_one {r : ℕ} [NeZero r] {g} :
    (∀ p, IsConjugateMod r (.refl ℂ) p (g • p)) → (φ g).map ((↑) : ℤ → ZMod r) = 1
abbrev LevelLattice.ρ (L : M.LevelLattice ι) (k : Type) [Field k] : M.Γ →* Matrix ι ι k :=
  (Int.castRingHom k).mapMatrix.toMonoidHom.comp L.φ
theorem LevelLattice.isSparse_two_pow_mul_dvd (L : M.LevelLattice ι) {G : Type} [Group G]
    {c : G → M.Γ} (moves : ∀ g, ∃ l r, ∀ γ, c (g * γ) = l * c γ * r)
    {ψ : Matrix ι ι ℤ →ₗ[ℤ] ℤ_[2]} {δ : G} (ne : ψ (L.φ (c δ)) ≠ 0)
    (card : Fintype.card (ι × ι) ≤ σ.dim s) (pos : 0 < N) (le : N ≤ σ s) {m : ℕ}
    (large : σ (s + 20) < 2 ^ m) :
    IsSparse (σ s) fun γ ↦ 2 ^ m * ψ (L.φ (c δ)) ∣ N * ψ (L.φ (c γ)) := by
  obtain ⟨D, det_ne, exists_eq⟩ := L.exists_sublattice
  choose u congruent (basis : ∀ h, D * L.φ h = u h * D) using exists_eq
  choose w (u_eq : ∀ h, u h = 1 + 4 • w h) using fun h ↦ map_zmod_eq_one_iff.1 (congruent h)
  have regular : IsRegular D := isRegular_of_isLeftRegular_det (IsRegular.of_ne_zero det_ne).left
  have mul (l r) : u (l * r) = u l * u r :=
    regular.right (by simp [← basis, mul_assoc (u l), ← mul_assoc])
  have level (g) : ∃ Z : End ℤ (Matrix ι ι ℤ), ∀ γ, u (c (g * γ)) = 4 • Z (u (c γ)) + u (c γ) := by
    obtain ⟨l, r, product⟩ := moves g
    refine ⟨.mulLeftRight ℤ (w l, u r) + .mulRight ℤ (w r), fun γ ↦ ?_⟩
    calc u (c (g * γ)) = u l * u (c γ) * u r := by rw [product, mul, mul]
      _ = 4 • (w l * u (c γ) * u r + u (c γ) * w r) + u (c γ) := by
        rw [u_eq l, u_eq r]
        noncomm_ring
  have back (h) : D.adjugate * u h * D = D.det • L.φ h := by
    rw [mul_assoc, ← basis, ← mul_assoc, adjugate_mul, smul_one_mul]
  let χ := N • ψ ∘ₗ LinearMap.mulLeftRight ℤ (D.adjugate, D)
  have χ_eq (h) : χ (u h) = D.det * (N * ψ (L.φ h)) := calc
    _ = N • ψ (D.det • L.φ h) := congrArg (fun z => N • ψ z) (back h)
    _ = _ := by
      rw [map_zsmul]
      ring
  let r := σ.dim (s + 2)
  have enough : 2 * Fintype.card (ι × ι) < r :=
    σ.add_le_dim (b := 1) (σ.two_pow_mul_le_dim card 1) (by (focus exact GrowthScale.le_dim_of_le_add_two (by omega)))
  obtain ⟨a, lt : σ (s + 4) < 2 ^ a, pow_le : 2 ^ a ≤ σ (s + 5)⟩ := σ.exists_lt_two_pow_le (s + 4)
  have above : σ s * r ≤ 2 ^ a := lt.le.trans' (by (focus (with_reducible apply GrowthScale.mul_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible exact GrowthScale.le_size_of_le_dim le_rfl (by omega))))
  let e := (a + 3) * r
  have rare : IsSparse (σ s) fun γ ↦ χ (u (c δ)) * 2 ^ e ∣ χ (u (c γ)) :=
    isSparse_mul_pow_dvd (p := 2) (f := fun γ ↦ u (c γ)) level
      (by simp [χ_eq, ne, det_ne, pos.ne']) (by simpa [finrank_matrix] using enough) above
  have below : N * 2 ^ e < 2 ^ m :=
    calc N * 2 ^ e = N * (2 ^ a * 2 ^ 3) ^ r := by rw [pow_mul, pow_add]
      _ ≤ σ s * (σ (s + 5) * 2 ^ 3) ^ σ.dim (s + 2) := by grw [pow_le, le]
      _ ≤ σ (s + 20) := by (focus (with_reducible apply GrowthScale.mul_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); (with_reducible apply GrowthScale.mul_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible exact GrowthScale.le_dim_of_level_le le_rfl (by omega)))
      _ < 2 ^ m := large
  have loss : (N * 2 ^ e : ℤ_[2]) ∣ 2 ^ m := mod_cast PadicInt.intCast_dvd_pow (x := N * 2 ^ e)
    (mod_cast Nat.not_dvd_of_pos_of_lt (by positivity) below)
  refine rare.mono fun γ multiple ↦ ?_
  calc χ (u (c δ)) * 2 ^ e = D.det * (N * 2 ^ e * ψ (L.φ (c δ))) := by
        rw [χ_eq]
        ring
    _ ∣ D.det * (N * ψ (L.φ (c γ))) :=
      mul_dvd_mul_left _ ((mul_dvd_mul_right loss _).trans multiple)
    _ = χ (u (c γ)) := (χ_eq _).symm
namespace PairChart.FamilyThroughPair.Degeneration
variable {x : Bool → Pt} {C : M.PairChart x} {𝓜 : Size.SmallVarietyThrough (C.affinePoint x) d X Z}
  {R : C.FamilyThroughPair 𝓜} (𝔡 : R.Degeneration) (φ : M.Γ →* Matrix ι ι ℤ) (a : GL ι ℤ)
noncomputable abbrev monodromyLattice : Submodule ℤ (Matrix ι ι ℤ) :=
  .span ℤ (range (φ ∘ 𝔡.monodromyQuotient))
variable (N) in
def smallMatrices : Set (Matrix ι ι ℤ) :=
  {z ∈ 𝔡.monodromyLattice φ | ∀ i j, ((a * z * a⁻¹.1) i j).natAbs ≤ N}
def HasSmallMonodromy (L : M.LevelLattice ι) (N : ℕ) : Prop :=
  ∃ a ∈ L.frames, ∃ D ∈ Icc 1 N, ∀ z, ∀ n ≠ 0, n • z ∈ 𝔡.monodromyLattice L.φ →
    D • z ∈ Submodule.span ℤ (𝔡.smallMatrices N L.φ a)
variable {𝔡} {L : M.LevelLattice ι}
theorem HasSmallMonodromy.mono {N'} (small : 𝔡.HasSmallMonodromy L N) (le : N ≤ N') :
    𝔡.HasSmallMonodromy L N' := by
  unfold HasSmallMonodromy smallMatrices
  grw [← le]
  exact small
theorem HasSmallMonodromy.dvd_of_not_isSparse (small : 𝔡.HasSmallMonodromy L (σ s))
    (card : Fintype.card (ι × ι) ≤ σ.dim s) {m : ℕ}
    (large : σ (s + 20) < 2 ^ m) {Λ Λ' : M.Cover} {ψ : Matrix ι ι ℤ →ₗ[ℤ] ℤ_[2]}
    (level : ∀ g ∈ Λ.group, (L.φ g).map ((↑) : ℤ → ZMod (2 ^ m)) = 1) {n : ℤ_[2]}
    (acting : ∀ τ g, Λ'.IsConjugate τ (x false) (g⁻¹ • 𝔡.partner R.basePoint) → n ∣ ψ (L.φ g))
    (often : ¬ IsSparse (σ s) (𝔡.ActsAsGaloisConjugation Λ Λ')) :
    ∀ i, n ∣ 2 ^ m * ψ (L.φ (𝔡.monodromyQuotient i)) := by
  let c := L.φ ∘ 𝔡.monodromyQuotient
  obtain ⟨⟨k, δ⟩, dvd⟩ : ∃ j, ∀ i, ψ (c j) ∣ ψ (c i) := PadicInt.exists_forall_dvd _
  set ε := ψ (c (k, δ))
  suffices n ∣ 2 ^ m * ε from fun i ↦ this.trans (mul_dvd_mul_left _ (dvd i))
  by_contra not_dvd
  have ne : ε ≠ 0 := fun zero ↦ by simp [zero] at not_dvd
  have deep : 2 ^ m * ε ∣ n := (ValuationRing.dvd_total ..).resolve_left not_dvd
  obtain ⟨a, -, D, ⟨D_pos, D_le⟩, generated⟩ := small
  have saturated (z) (q : ℕ) (ne : q ≠ 0) (mem : q • z ∈ 𝔡.monodromyLattice L.φ) :
      D • z ∈ 𝔡.monodromyLattice L.φ := Submodule.span_le.2 (sep_subset ..) (generated z q ne mem)
  have rare : IsSparse (σ s) fun γ ↦ 2 ^ m * ε ∣ D * ψ (c (k, γ)) :=
    L.isSparse_two_pow_mul_dvd (fun g ↦ ⟨_, _, 𝔡.monodromyQuotient_mul k g⟩) ne card D_pos
      D_le large
  refine often (rare.mono fun γ acts ↦ ?_)
  obtain ⟨_, ⟨j, rfl⟩, alike, τ, conjugate⟩ := acts k
  obtain ⟨w, hw : _ = 1 + 2 ^ m • w⟩ := map_zmod_eq_one_iff.1 (level _ alike)
  let u := c (k, γ) * w
  have eq : c j - c (k, γ) = 2 ^ m • u := by
    simpa [u, c, ← map_mul, mul_add, sub_eq_iff_eq_add', -nsmul_eq_mul] using
      congr(c (k, γ) * $hw)
  have lattice : 𝔡.monodromyLattice L.φ ≤ .comap ψ ((Ideal.span {ε}).restrictScalars ℤ) :=
    Submodule.span_le.2 (range_subset_iff.2 fun i ↦ Ideal.mem_span_singleton.2 (dvd i))
  have member (i) : c i ∈ 𝔡.monodromyLattice L.φ := Submodule.subset_span ⟨i, rfl⟩
  have multiple_mem : 2 ^ m • u ∈ 𝔡.monodromyLattice L.φ := eq ▸ sub_mem (member _) (member _)
  have u_mem : D • u ∈ 𝔡.monodromyLattice L.φ := saturated u _ (NeZero.ne _) multiple_mem
  have u_dvd : ε ∣ ψ (D • u) := Ideal.mem_span_singleton.1 (lattice u_mem)
  have galois : 2 ^ m * ε ∣ ψ (c j) := deep.trans (acting τ _ conjugate)
  calc 2 ^ m * ε
    _ ∣ D * ψ (c j) - 2 ^ m * ψ (D • u) :=
      dvd_sub (galois.mul_left D) (mul_dvd_mul_left _ u_dvd)
    _ = D * ψ (c (k, γ)) := by
      rw [eq_add_of_sub_eq eq, map_add, map_nsmul, map_nsmul]
      grind [nsmul_eq_mul]
end PairChart.FamilyThroughPair.Degeneration
end UniformizedModel
end

-- New.Shimura.GaloisOrbit.Families.SmallMonodromy
section
open Matrix Metric Set Complex Function.Periodic Submodule
open UpperHalfPlane (ofComplex ofComplex_apply_of_im_pos)
open scoped Kronecker UpperHalfPlane
noncomputable section
theorem Matrix.pow_mem_of_forall_lt {ι : Type} [Fintype ι] [DecidableEq ι] {a : Matrix ι ι ℤ}
    {B : Submodule ℤ (Matrix ι ι ℤ)} (mem : ∀ j < Fintype.card ι, a ^ j ∈ B) (k : ℕ) : a ^ k ∈ B :=
  span_le.2 (by simpa [subset_def] using mem) <|
    (span_range_natDegree_eq_adjoin a.charpoly_monic a.aeval_self_charpoly).ge
      (pow_mem (Algebra.self_mem_adjoin_singleton ℤ a) k)
namespace UniformizedModel
variable {Pt ι : Type} [TopologicalSpace Pt] [Fintype ι] [DecidableEq ι] {M : UniformizedModel Pt}
  {L : M.LevelLattice ι} {H : Pt → Matrix ι ι ℝ} {T N : ℕ}
variable (L H T N) in
abbrev LevelLattice.IsLatticeMetric : Prop :=
  IsNearlyHodgeMetric 8 T N L.φ H
    (fun f ↦ IsProjectivelyHolomorphicOn M.θ f (ball 0 1) ∧ ∀ j, M.θ (f 0) j ≠ 0 →
      ∀ u ∈ ball 0 1, InChart (M.θ (f u)) j (closedBall 0 (Real.exp T))) L.frames
variable {x : Bool → Pt} {d X Z s t r w : ℕ} {σ : GrowthScale} {C : M.PairChart x}
  {𝓜 : Size.SmallVarietyThrough (C.affinePoint x) d X Z} {R : C.FamilyThroughPair 𝓜} {j : Bool}
  {q : R.Y} (f : M.Lift R.toCover)
theorem Lift.hasRatiosIn_closedBall (hX : X ≤ σ s) (low : R.p q ∈ R.p.sublevelSet (σ s)) :
    HasRatiosIn (closedBall 0 (Real.exp (σ (s + 10)))) (M.θ (f q)) := fun c c' ↦ by
  have two_le := R.p.discr.two_le_exhaustion (R.p q)
  rw [mem_closedBall_zero_iff]
  calc _ ≤ (2 ^ σ s : ℝ) ^ (4 * X + 2) := by grw [f.norm_θ_div_le_exhaustion_pow, low.2]
    _ ≤ 2 ^ σ (s + 10) := mod_cast by (focus (with_reducible apply GrowthScale.pow_le_two_pow); (with_reducible exact GrowthScale.le_two_pow_of_le_two_pow le_rfl (by omega)); (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.mul_le); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl)
    _ ≤ Real.exp (σ (s + 10)) := by grw [← Real.exp_one_pow, ← Real.exp_one_gt_two]
variable (metric : L.IsLatticeMetric H (σ (s + 10)) N) (hX : X ≤ σ s)
include metric hX
theorem Lift.isNearlyHodgeMetric : IsNearlyHodgeMetric 8 (σ (s + 10)) N (L.φ.comp f.monodromy)
    (H ∘ f) (R.p.IsDiscBelow (σ s)) L.frames :=
  metric.comp f.continuous f.map_smul fun _ hc ↦
    ⟨f.isHolomorphicOn hc.isHolomorphicAt, fun i ne _ hu ↦
      ⟨f.θ_ne_zero_of_ne_zero ne _, (f.hasRatiosIn_closedBall hX (hc.2 hu) · i)⟩⟩
namespace PairChart.FamilyThroughPair
variable {𝔡 : R.Degeneration}
section
variable (strip : 𝔡.ExhaustionLE (σ s)) {u : ℍ} (hu : u.im = 2)
include strip hu
theorem isComparable_centre {f : ℂ → Pt} (hf : ExtendsOverPuncture f (R.point j ∘ 𝔡.branch)) :
    IsComparable (6 ^ 8) (H (R.point j (𝔡.branch u))) (H (f 0)) := by
  have high (u : ℂ) (le : 2 ≤ u.im) : ‖qParam 1 u‖ < 2⁻¹ :=
    (norm_qParam_le (by linarith)).trans_lt (by norm_num)
  have nowhere {c} (ne : M.θ (f 0) c ≠ 0) (v) (hv : v ∈ ball 0 1) : M.θ (f v) c ≠ 0 := by
    obtain ⟨u₀, u₀_ne⟩ : ∃ u, M.θ (R.point j (𝔡.branch u)) c ≠ 0 :=
      (((hf.comp M.continuous_θ).tendsto.apply_nhds c).eventually_ne ne).exists
    obtain rfl | off := eq_or_ne v 0
    · exact ne
    · obtain ⟨z, rfl⟩ := exists_qParam_eq one_pos hv off
      exact hf.apply_qParam z ▸ (R.point j).θ_ne_zero_of_ne_zero u₀_ne _
  have holomorphic := 𝔡.isHolomorphicOn_of_extendsOverPuncture hf
  have chart (c) (ne : M.θ (f 0) c ≠ 0) (v) (hv : v ∈ ball 0 1) :
      InChart (M.θ (f v)) c (closedBall 0 (Real.exp (σ (s + 10)))) := by
    let ρ := max ‖v‖ 2⁻¹
    have inside : closedBall (0 : ℂ) ρ ⊆ ball 0 1 :=
      closedBall_subset_ball (max_lt (mem_ball_zero_iff.1 hv) two_inv_lt_one)
    refine ⟨nowhere ne v hv, fun i ↦ mem_closedBall_zero_iff.2 ?_⟩
    have analytic : AnalyticOnNhd ℂ (fun w ↦ M.ratio c (f w) i) (closedBall 0 ρ) :=
      (holomorphic.analyticOnNhd_div (nowhere ne) i).mono inside
    refine SeveralVariables.norm_le_of_forall_mem_sphere analytic (fun w hw ↦ ?_) v (by simp [ρ])
    obtain ⟨z, rfl⟩ := exists_qParam_eq one_pos (inside (sphere_subset_closedBall hw))
      (ne_of_mem_sphere hw (by positivity))
    have low : z.im < 2 :=
      lt_of_not_ge fun le ↦ (high z le).not_ge (by simp [mem_sphere_zero_iff_norm.1 hw, ρ])
    simpa [hf.apply_qParam, ratio] using
      (R.point j).hasRatiosIn_closedBall hX (strip z (by linarith)) i c
  have near : IsComparable (6 ^ 8) (H (f (qParam 1 u))) (H (f 0)) :=
    (metric.disc f ⟨holomorphic, chart⟩).1.isComparable
      (mem_closedBall_zero_iff.2 (high u hu.ge).le)
  rwa [hf.apply_qParam] at near
theorem isComparable_partner : IsComparable ((6 ^ 8) ^ 2)
    (H (𝔡.partner (𝔡.branch u))) (H (R.point false (𝔡.branch u))) := by
  by_cases diagonal : C.diagonal
  ·
    obtain ⟨f, hf, meet⟩ := 𝔡.meets diagonal
    have centre (j) := isComparable_centre metric hX strip hu (hf j)
    have second : IsComparable (6 ^ 8) (H (𝔡.partner (𝔡.branch u))) (H (f false 0)) := by
      simpa [Degeneration.partner, diagonal, meet] using
        metric.isComparable_smul (centre true) 𝔡.toPartner
    exact sq (6 ^ 8 : ℝ) ▸ second.trans (centre false).symm
  ·
    rw [𝔡.partner_eq diagonal]
    exact .refl (metric.posDef _) (by bound)
theorem isComparable_turn : IsComparable (6 ^ 8) (H (R.point false (𝔡.branch u)))
    (H (𝔡.turn • R.point false (𝔡.branch u))) := by
  have mem (v : ℂ) (hv : v ∈ ball 0 1) : (2 * v + u).im ∈ Ioo 0 4 := by
    obtain ⟨_, _⟩ := abs_lt.1 ((abs_im_le_norm v).trans_lt (mem_ball_zero_iff.1 hv))
    constructor <;> simp <;> linarith
  let c := (𝔡.branch ∘ ofComplex) ∘ fun v : ℂ ↦ 2 * v + u
  have disc : R.p.IsDiscBelow (σ s) c :=
    { isHolomorphicAt v hv := (𝔡.isHolomorphicAt _ (mem v hv).1).comp (by fun_prop)
      mapsTo v hv := strip _ (ofComplex_apply_of_im_pos (mem v hv).1 ▸ (mem v hv).2) }
  have hodge : IsNearlyHodge 8 (σ (s + 10)) ((H ∘ R.point false) ∘ c) :=
    (((R.point false).isNearlyHodgeMetric metric hX).disc c disc).1
  have centre : c 0 = 𝔡.branch u := by simp [c]
  have shift : ofComplex (1 + u) = (1 : ℝ) +ᵥ u := ((1 : ℝ) +ᵥ u).ofComplex_apply
  have turned : R.point false (c 2⁻¹) = 𝔡.turn • R.point false (𝔡.branch u) := by
    simp [c, shift, 𝔡.point_vadd_one]
  simpa [centre, turned] using (hodge.isComparable (u := 2⁻¹) (by simp)).symm
theorem isComparable_partner_turn_pow (k : ℕ) : IsComparable (σ (k + 24))
    (H (𝔡.partner (𝔡.branch u))) (H (𝔡.turn ^ k • R.point false (𝔡.branch u))) := by
  refine ((isComparable_partner metric hX strip hu).trans
    (metric.isComparable_pow_smul (isComparable_turn metric hX strip hu) k)).mono ?_
  have k_le : k ≤ σ.dim k := σ.le_dim_of_le_add_two le_self_add
  calc ((6 : ℝ) ^ 8) ^ 2 * (6 ^ 8) ^ k = (6 ^ 8) ^ (2 + k) := (pow_add ..).symm
    _ ≤ (σ (k + 24) : ℝ) := by (focus have := (k_le); open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.pow_le_cast); (with_reducible apply GrowthScale.pow_le_cast); (with_reducible apply GrowthScale.ofNat_le); refine GrowthScale.le_size_of_le_dim ?_ le_rfl; (with_reducible apply GrowthScale.le_dim_add_of_le_two_pow); norm_num; exact GrowthScale.le_dim_of_le_add_two (by omega); positivity; exact GrowthScale.le_dim_of_le_add_two (by omega); positivity))
end
omit metric hX in
theorem Degeneration.map_monodromyLattice_eq_span (φ : M.Γ →* Matrix ι ι ℤ) {τ}
    (hτ : τ = (φ.comp (R.point false).monodromy).onMatrices (φ.comp 𝔡.partner.monodromy)) :
    (𝔡.monodromyLattice φ).map (vecEquiv ι ℤ).toLinearMap =
      span ℤ {τ γ *ᵥ vec (φ 𝔡.turn ^ k.1) | (γ) (k : Fin (Fintype.card ι))} := by
  have orbit (k : ℕ) (γ) : τ γ *ᵥ vec (φ 𝔡.turn ^ k) = vec (φ (𝔡.monodromyQuotient (k, γ))) :=
    hτ ▸ MonoidHom.onMatrices_mulVec_vec_of_mul_eq
      (by simp [Degeneration.monodromyQuotient, ← map_pow, ← map_mul])
  rw [map_span]
  refine le_antisymm (span_le.2 ?_) (span_mono ?_)
  ·
    rintro _ ⟨_, ⟨⟨k, γ⟩, rfl⟩, rfl⟩
    let Λ := span ℤ {τ γ *ᵥ vec (φ 𝔡.turn ^ k.1) | (γ) (k : Fin (Fintype.card ι))}
    have power : τ γ *ᵥ vec (φ 𝔡.turn ^ k) ∈ Λ :=
      pow_mem_of_forall_lt (B := Λ.comap ((τ γ).mulVecLin ∘ₗ (vecEquiv ι ℤ).toLinearMap))
        (fun j lt ↦ subset_span ⟨γ, ⟨j, lt⟩, rfl⟩) k
    exact (orbit k γ).subst power
  · rintro _ ⟨γ, k, rfl⟩
    exact ⟨_, ⟨(k, γ), rfl⟩, (orbit k γ).symm⟩
omit metric hX in
theorem Degeneration.shortVectors_subset_image_smallMatrices {φ : M.Γ →* Matrix ι ι ℤ}
    {Q : Matrix (ι × ι) (ι × ι) ℝ} {a : GL ι ℤ} {c B : ℝ} {N : ℕ}
    (frame : IsComparable c Q (gramCols 1 (a⁻¹.1ᵀ ⊗ₖ a.1))) (le : c * B ≤ N) :
    Q.shortVectors B ((𝔡.monodromyLattice φ).map (vecEquiv ι ℤ).toLinearMap) ⊆
      vec '' 𝔡.smallMatrices N φ a := by
  intro _ short
  obtain ⟨z, mem, rfl⟩ := short.1
  refine ⟨z, ⟨mem, fun i j ↦ Int.natAbs_le_iff_abs_cast_le.2 ?_⟩, rfl⟩
  simpa [kronecker_mulVec_vec, -coe_units_inv] using (frame.abs_mulVec_le short (j, i)).trans le
omit metric hX in
theorem Degeneration.ExhaustionLE.hasSmallMonodromy (strip : 𝔡.ExhaustionLE (σ s))
    (metric : L.IsLatticeMetric H (σ (t + 10)) (σ r))
    (hX : X ≤ σ s) (hd : d ≤ σ.dim s) {n} (card : Fintype.card (ι × ι) < n)
    (ht : s + 68 * n ≤ t) (hr : t ≤ r) (hw : r + 50 * n ≤ w) : 𝔡.HasSmallMonodromy L (σ w) := by
  have X_le : X ≤ σ t := hX.trans (σ.mono (by omega))
  have wide : 𝔡.ExhaustionLE (σ t) := fun u hu ↦
    UniversalCover.sublevelSet_mono (by omega) (strip u hu)
  have along := (R.point false).isNearlyHodgeMetric metric X_le
  have rank_le : Fintype.card ι ≤ n := (Nat.le_mul_self _).trans (by simpa using card.le)
  obtain ⟨u, hu⟩ : ∃ u : ℍ, u.im = 2 := ⟨⟨2 * I, by simp⟩, by simp⟩
  let q := 𝔡.branch u
  let y := R.point false q
  have near (k) (le : k ≤ n) : IsComparable (σ r) (H (𝔡.partner q)) (H (𝔡.turn ^ k • y)) :=
    (isComparable_partner_turn_pow metric X_le wide hu k).mono (mod_cast σ.mono (by omega))
  obtain ⟨a, ha, first⟩ : ∃ a ∈ L.frames, IsComparable (σ r) (H y) (gramCols 1 a.1) :=
    (along.disc _ (.const (wide u (by linarith)))).2
  have second : IsComparable (σ r * σ r) (H (𝔡.partner q)) (gramCols 1 a.1) :=
    (near 0 n.zero_le).trans (by simpa using first)
  let Q (q) := (H (R.point false q))⁻¹ ⊗ₖ H (𝔡.partner q)
  have frame : IsComparable (σ (r + 3)) (Q q) (gramCols 1 (a⁻¹.1ᵀ ⊗ₖ a.1)) :=
    (first.inv_kronecker second).mono (by (focus (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible exact Nat.cast_nonneg _); positivity))
  let τ := (L.φ.comp (R.point false).monodromy).onMatrices (L.φ.comp 𝔡.partner.monodromy)
  have pairs : IsNearlyHodgeMetric 32 (σ (t + 10)) (σ (r + 3)) τ Q (R.p.IsDiscBelow (σ t)) ⊤ :=
    along.hom (𝔡.partner.isNearlyHodgeMetric metric X_le) (by (focus (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible exact Nat.cast_nonneg _)))
  let e := (vecEquiv ι ℤ).toLinearMap
  let Λ := (𝔡.monodromyLattice L.φ).map e
  let b (k : Fin (Fintype.card ι)) := vec (L.φ 𝔡.turn ^ k.1)
  have generated : Λ = span ℤ {τ γ *ᵥ b k | (γ) (k)} := 𝔡.map_monodromyLattice_eq_span L.φ rfl
  have short (k) : (↑) ∘ b k ⬝ᵥ Q q *ᵥ (↑) ∘ b k ≤ σ (r + 3) := by
    simpa [b] using (metric.dotProduct_vec_le (near k (by omega))).trans (by (focus (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.cast_le); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; positivity))
  let B := σ (r + 3 + 20 * n)
  obtain ⟨D, ⟨pos, D_le⟩, spanned⟩ :
      ∃ D ∈ Icc 1 B, ∀ z, ∀ c ≠ 0, c • z ∈ Λ → D • z ∈ span ℤ ((Q q).shortVectors B Λ) :=
    pairs.exists_smul_mem_span_shortVectors
      (bounded := R.discr_p ▸ Size.map_mem_smallPolysOver _ (𝓜.isDiscriminant.polySizeLE.mono hX))
      (base_le := by simpa) (degree_le := R.degree_le.trans hX) card ht
      (hr := by omega) (strip u (by linarith)) short generated
  have budget : (σ (r + 3) * B : ℝ) ≤ σ w :=
    σ.le_cast_size_of_level_le (s := r + 3 + 20 * n + 1) (by (focus open Size in ((with_reducible refine of_forall_level (x := _ + _) (P := fun t ↦ (_ : ℝ) ≤ (GrowthScale.size _ t : ℕ)) fun _ _ ↦ ?_); beta_reduce; (try unfold smallPolysOver at *); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible refine of_forall_level (x := _ + _) (P := fun t ↦ (_ : ℝ) ≤ (GrowthScale.size _ t : ℕ)) fun _ _ ↦ ?_); beta_reduce; (try unfold smallPolysOver at *); (with_reducible exact Nat.cast_nonneg _)))) (by omega)
  refine ⟨a, ha, D, ⟨pos, D_le.trans (σ.mono (by omega))⟩, fun z c ne mem ↦ ?_⟩
  have vector : e (D • z) ∈ span ℤ (e '' 𝔡.smallMatrices (σ w) L.φ a) :=
    span_mono (𝔡.shortVectors_subset_image_smallMatrices frame budget)
      (spanned (e z) c ne (mem_map_of_mem mem))
  exact (apply_mem_span_image_iff_mem_span (vecEquiv ι ℤ).injective).1 vector
end PairChart.FamilyThroughPair
end UniformizedModel
end
end

-- Lib.Abelian.Galois.TorsionField
section
open Matrix Module ProfiniteInt SiegelSpace Heisenberg
theorem thirtyTwo_dvd_two_mul_sq {M : ℕ} (dvd : 4 ∣ M) : 32 ∣ 2 * M ^ 2 :=
  mul_dvd_mul_left 2 (pow_dvd_pow_of_dvd dvd 2)
namespace AbelianVariety
variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K} {σ : Gal(ℂ/K)} {N : ℕ} [NeZero N]
variable (A N) in
theorem finrank_torsionField_mem_Icc :
    finrank K (A.torsionField N) ∈ Set.Icc 1 (N ^ (4 * A.dim ^ 2)) := by
  rw [IntermediateField.finrank_eq_index_fixingSubgroup Gal(ℂ/K)]
  let f : Gal(ℂ/K) →* Matrix A.PeriodIndex A.PeriodIndex (ZMod N) :=
    (reduce N).mapMatrix.toMonoidHom.comp A.tateRepresentation
  have kernel : portFixingSubgroup Gal(ℂ/K) (A.torsionField N : Set ℂ) = f.ker :=
    Subgroup.ext fun _ ↦ A.mem_fixingSubgroup_torsionField_iff
  have count : Nat.card (Matrix A.PeriodIndex A.PeriodIndex (ZMod N)) = N ^ (4 * A.dim ^ 2) := by
    simp [Matrix, ← pow_mul, ← two_mul, ← sq, mul_pow]
  rw [kernel, ← f.ker_toHomUnits, Subgroup.index_ker, ← count]
  exact ⟨Nat.card_pos, Nat.card_le_card_of_injective _
    (Units.val_injective.comp Subtype.val_injective)⟩
instance : FiniteDimensional K (A.torsionField N) :=
  .of_finrank_pos (A.finrank_torsionField_mem_Icc N).1
instance [NumberField K] : NumberField (A.torsionField N) := .of_module_finite K _
theorem isIntegral_pointValue {P : A.points (algebraMap K ℂ)} (hP : N • P = 0) {U}
    (hU : AlgebraicGeometry.IsAffineOpen U) (mem : PointMem P U) (s) :
    IsIntegral K (pointValue P U s) :=
  (IsIntegral.of_finite K
    (⟨_, pointValue_mem_torsionField hP hU mem s⟩ : A.torsionField N)).algebraMap
instance [NumberField K] : NumberField ((A.torsionField N).restrictScalars ℚ) :=
  inferInstanceAs (NumberField (A.torsionField N))
omit [NeZero N] in
theorem exists_mem_fixingSubgroup_torsionField {γ}
    (hγ : γ ∈ fixingSubgroup (ℂ ≃+* ℂ) (A.torsionField N : Set ℂ)) :
    ∃ σ ∈ (A.torsionField N).fixingSubgroup, σ.toRingEquiv = γ :=
  ⟨.ofRingEquiv fun c ↦ hγ ⟨_, IntermediateField.algebraMap_mem _ c⟩, hγ, rfl⟩
namespace FiniteMorphismToProj
variable (f : A.FiniteMorphismToProj)
variable (σ) in
theorem isTorusMarking : IsTorusMarking σ.toRingEquiv A.periodMap.complexStructure f.riemannForm
    A.periodMap.complexStructure f.riemannForm (A.tateRepresentation σ) := by
  set E := f.riemannForm
  obtain ⟨τ, b, M, _, dvd : 4 ∣ M, hb, det_ne, order : bᵀ * 2 • E * b = M ^ 2 • -J _ ℤ⟩ :=
    (f.ample.isRiemannForm.nsmul two_ne_zero).exists_isogeny_pullback_eq_smul_principal
  obtain ⟨τ', v, hv⟩ := exists_isMarking σ.toRingEquiv τ
  have over_K : (σ.toRingEquiv : ℂ →+* ℂ).comp _ = _ := σ.toAlgHom.comp_algebraMap
  obtain ⟨b', hb', image : ∀ ⦃y y'⦄, IsConjugatePoint σ.toRingEquiv τ τ' v y y' →
      σ • A.expRealCoord (b.map (↑) *ᵥ y) = A.expRealCoord (b'.map (↑) *ᵥ y')⟩ :=
    A.exists_isComplexTorusHom_conjugate over_K hv hb
  let g (x) := segreProduct (f.theta x) (f.theta (-x))
  have ample : IsAmpleFamily A.periodMap.complexStructure (2 • E) g := by
    simpa using f.ample.add_mul_sub 0
  have along {x x'} (eq : σ • A.expRealCoord x = A.expRealCoord x') :
      Proportional (g x') (σ.toRingEquiv ∘ g x) := by
    have neg : σ • A.expRealCoord (-x) = A.expRealCoord (-x') := by simp [eq]
    rw [comp_segreProduct]
    exact (f.proportional_comp over_K eq).segreProduct (f.proportional_comp over_K neg)
  have pullback (i) : (fun y ↦ g (b.map (↑) *ᵥ y) i) ∈ τ.thetaSpace (M ^ 2) := by
    simpa only [order, Pi.one_comp] using comp_mem_thetaFunctions hb (ample.mem i)
  choose G G_mem G_conj using fun i ↦ hv.exists_mem_thetaFunctions (by grind) _ (pullback i)
  have same (y') : Proportional (g (b'.map (↑) *ᵥ y')) (G · y') := by
    obtain ⟨y, hy⟩ := hv.exists_isConjugatePoint_left y'
    obtain ⟨a, a_ne, values⟩ := hy.exists_map_nsmul_eq hv dvd
    have multiple : Proportional (G · y') (σ ∘ g (b.map (↑) *ᵥ y)) :=
      ⟨a, a_ne, funext fun i ↦ by simpa using values 1 _ (pullback i) _ (G_mem i) (G_conj i)⟩
    exact (along (image hy)).trans multiple.symm
  have order' : M ^ 2 • -J _ ℤ = b'ᵀ * 2 • E * b' :=
    type_eq_of_proportional G_mem (fun i ↦ comp_mem_thetaFunctions hb' (ample.mem i))
      (fun _ ↦ ample.ne_zero _) same
  have riemann : IsRiemannForm τ'.complexStructure (b'ᵀ * 2 • E * b') :=
    order' ▸ τ'.isRiemannForm_neg_J.nsmul (NeZero.ne _)
  have cover : IsTorusMarking σ.toRingEquiv τ.complexStructure (bᵀ * 2 • E * b)
      τ'.complexStructure (b'ᵀ * 2 • E * b') v := by
    rwa [order, ← order', IsTorusMarking.nsmul_iff]
  exact (IsTorusMarking.nsmul_iff 2).1 (cover.of_comap hb hb' det_ne
    riemann.det_ne_zero_of_pullback (A.tateRepresentation_mul_eq_mul hv image))
variable (σ) in
theorem exists_isMarking : ∃ w, IsMarking σ.toRingEquiv (ZarhinModel.periodMatrix (zarhinModel f)) (ZarhinModel.periodMatrix (zarhinModel f)) w ∧
    (∀ x x', IsConjugatePoint σ.toRingEquiv (ZarhinModel.periodMatrix (zarhinModel f)) (ZarhinModel.periodMatrix (zarhinModel f)) w (Matrix.map (ZarhinModel.incl (zarhinModel f)) Int.cast *ᵥ x) (Matrix.map (ZarhinModel.incl (zarhinModel f)) Int.cast *ᵥ x') ↔
      σ • A.expRealCoord x = A.expRealCoord x') ∧
    ∀ (N : ℕ) [NeZero N], σ ∈ (A.torsionField N).fixingSubgroup → w.map (reduce N) = 1 := by
  let Z := f.zarhinModel
  let a := Z.incl
  let b := Z.proj
  let e : ℤ → ProfiniteInt := (↑)
  let ρ := A.tateRepresentation σ
  obtain ⟨w, hw, restricts : w * a.map e = a.map e * ρ, level⟩ :=
    Z.exists_isMarking (f.isTorusMarking σ)
  refine ⟨w, hw, fun x x' ↦ ?_, fun N _ hσ ↦ level N (mem_fixingSubgroup_torsionField_iff.1 hσ)⟩
  obtain ⟨b', hb', image : ∀ ⦃z z'⦄, IsConjugatePoint σ.toRingEquiv (ZarhinModel.periodMatrix (zarhinModel f)) (ZarhinModel.periodMatrix (zarhinModel f)) w z z' →
      σ • A.expRealCoord (b.map (↑) *ᵥ z) = A.expRealCoord (b'.map (↑) *ᵥ z')⟩ :=
    A.exists_isComplexTorusHom_conjugate σ.toAlgHom.comp_algebraMap hw Z.isComplexTorusHom_proj
  have projects : ρ * b.map e = b'.map e * w := A.tateRepresentation_mul_eq_mul hw image
  have comm : w * (a * b).map e = (a * b').map e * w := by
    simp only [e, map_mul_intCast]
    rw [← Matrix.mul_assoc, restricts, Matrix.mul_assoc, projects, Matrix.mul_assoc]
  obtain ⟨z, hz⟩ := hw.exists_isConjugatePoint (Matrix.map (ZarhinModel.incl (zarhinModel f)) Int.cast *ᵥ x)
  let y := b'.map (↑) *ᵥ z
  have on_A : σ • A.expRealCoord x = A.expRealCoord y := by
    rw [← image hz, Z.proj_mulVec_incl_mulVec]
  have on_W : IsConjugatePoint σ.toRingEquiv (ZarhinModel.periodMatrix (zarhinModel f)) (ZarhinModel.periodMatrix (zarhinModel f)) w (Matrix.map (ZarhinModel.incl (zarhinModel f)) Int.cast *ᵥ (b.map (↑) *ᵥ (Matrix.map (ZarhinModel.incl (zarhinModel f)) Int.cast *ᵥ x))) (Matrix.map (ZarhinModel.incl (zarhinModel f)) Int.cast *ᵥ y) := by
    simpa only [map_mul_intCast, ← mulVec_mulVec] using
      hz.mulVec hw (Z.isComplexTorusHom_incl.mul Z.isComplexTorusHom_proj)
        (Z.isComplexTorusHom_incl.mul hb') comm
  rw [Z.proj_mulVec_incl_mulVec] at on_W
  calc _ ↔ (Matrix.map (ZarhinModel.incl (zarhinModel f)) Int.cast *ᵥ x') - (Matrix.map (ZarhinModel.incl (zarhinModel f)) Int.cast *ᵥ y) ∈ intVectors _ := on_W.iff_sub_mem_intVectors hw
    _ ↔ A.expRealCoord x' = A.expRealCoord y := Z.incl_sub_mem_iff
    _ ↔ _ := by rw [on_A, eq_comm]
theorem fixingSubgroup_torsionField_le :
    fixingSubgroup (ℂ ≃+* ℂ) (A.torsionField N : Set ℂ) ≤ ((ZarhinModel.periodMatrix (zarhinModel f))).levelStabilizer N := fun _ hγ ↦ by
  obtain ⟨σ, fixes, rfl⟩ := exists_mem_fixingSubgroup_torsionField hγ
  obtain ⟨w, hw, -, level⟩ := f.exists_isMarking σ
  exact ⟨w, hw, level N fixes⟩
theorem fieldOfModuli_le :
    ((ZarhinModel.periodMatrix (zarhinModel f))).fieldOfModuli N ≤ (A.torsionField N).restrictScalars ℚ :=
  fixedPoints_le_of_fixingSubgroup_le f.fixingSubgroup_torsionField_le
theorem hasRatiosIn_torsionField :
    HasRatiosIn (A.torsionField (2 * N ^ 2)) (f.zarhinModel.periodMatrix.thetaNull N) :=
  fun c c' ↦ f.fieldOfModuli_le (hasRatiosIn_fieldOfModuli c c')
theorem hasAlgebraicModuli [NumberField K] : f.zarhinModel.periodMatrix.HasAlgebraicModuli :=
  hasAlgebraicModuli_of_fixingSubgroup_le (k := (A.torsionField 1).restrictScalars ℚ)
    (f.fixingSubgroup_torsionField_le (N := 1))
end FiniteMorphismToProj
end AbelianVariety
end
