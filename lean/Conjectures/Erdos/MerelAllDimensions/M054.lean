import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M029
import Conjectures.Erdos.MerelAllDimensions.M030
import Conjectures.Erdos.MerelAllDimensions.M052
import Conjectures.Erdos.MerelAllDimensions.M053

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- Lib.Complex.Multivalued.Galois
section
open AlgHom MvPolynomial Set MulAction UniversalCover
open scoped TensorProduct
variable {σ : Type} {p : UniversalCover σ}
namespace UniversalCover.Branch
variable {X : Type*} [TopologicalSpace X] [T2Space X] {q : RiemannDomain X (σ → ℂ)}
  {e c : p.Branch q} {x y : p.Y}
theorem eq_of_apply_eq (meet : e y = c y) : e = c :=
  Subtype.ext <| DFunLike.ext' <| (T2Space.isSeparatedMap q).eq_of_comp_eq
    q.isLocalHomeomorph.isLocallyInjective e.1.continuous c.1.continuous (e.2.trans c.2.symm) y meet
theorem exists_smul_eq (same : e x = c y) : ∃ γ : deck p, γ • x = y ∧ γ • e = c := by
  have fibre : p y = p x := by rw [← c.apply_eq, ← same, e.apply_eq]
  obtain ⟨γ, rfl : γ • x = y⟩ := p.exists_smul_eq fibre
  have meet : (γ • e) (γ • x) = c (γ • x) := by simpa using same
  exact ⟨γ, rfl, eq_of_apply_eq meet⟩
omit [T2Space X] in
theorem apply_smul {γ : deck p} (fixes : γ • e = e) (y : p.Y) : e (γ • y) = e y :=
  (have eqStep1 := inv_smul_eq_iff.2 fixes.symm; congr(($eqStep1) y))
theorem extend_comp_mem_moderateGrowth [Fintype σ] {f : p.Y → ℂ} (hf : f ∈ p.moderateGrowth)
    (factors : f.FactorsThrough e) (c : p.Branch q) :
    Function.extend e f 0 ∘ c ∈ p.moderateGrowth := by
  by_cases! meets : ∃ y x, e x = c y
  ·
    obtain ⟨γ, -, rfl⟩ := exists_smul_eq meets.choose_spec.choose_spec
    simpa [Function.comp_def, factors.extend_apply] using p.comp_smul_mem_moderateGrowth hf γ⁻¹
  ·
    simp [Function.comp_def, Function.extend_apply', meets, ← Pi.zero_def]
end UniversalCover.Branch
namespace ComplexPoint
variable [Fintype σ] {k B : Type*} [Field k] [Algebra k ℂ] [CommRing B] [Algebra k B]
  {z : σ → B} {Δ : MvPolynomial σ k}
  (hz : Algebra.FiniteEtaleAway z Δ)
variable (eq : p.discr = Δ.map (algebraMap k ℂ))
include eq
omit [Fintype σ] in
theorem base_eq : p.base = {ξ | aeval ξ Δ ≠ 0} := by simp [UniversalCover.base, eq, aeval_def]
theorem bijOn_branch (y : p.Y) : BijOn (fun e : (UniversalCover.Branch p (Algebra.IsEtaleCoordinates.domain (Algebra.FiniteEtaleAway.etale hz))) ↦ e y) univ (hz.etale.domain ⁻¹' {p y}) :=
  p.bijOn_branch (base_eq eq ▸ isCoveringMapOn hz) y
theorem finite_branch : Finite (UniversalCover.Branch p (Algebra.IsEtaleCoordinates.domain (Algebra.FiniteEtaleAway.etale hz))) :=
  p.finite_branch (base_eq eq ▸ isCoveringMapOn hz) (finite_fiber hz)
theorem exists_branch_apply_eq (x : ComplexPoint k B) : ∃ (e : (UniversalCover.Branch p (Algebra.IsEtaleCoordinates.domain (Algebra.FiniteEtaleAway.etale hz)))) (y : p.Y), e y = x :=
  p.exists_branch_apply_eq (base_eq eq ▸ isCoveringMapOn hz)
    ((base_eq eq).ge (aeval_ne_zero hz x))
theorem branch_mem_moderateGrowth (e : (UniversalCover.Branch p (Algebra.IsEtaleCoordinates.domain (Algebra.FiniteEtaleAway.etale hz)))) (b : B) : (e · b) ∈ p.moderateGrowth :=
  have above (y) : e y ∘ z = p y := e.apply_eq y
  have holomorphic : p.Holomorphic (e · b) :=
    (holomorphic_apply hz.etale b).comp e.1.continuous e.holomorphic
  have same (y) : Δ.exhaustion (e y ∘ z) = p.discr.exhaustion (p y) := by
    simp only [above, eq, exhaustion, aeval_map_algebraMap]
  ⟨holomorphic, (isPolyBounded_apply hz b).comp (by simpa only [same] using! isPolyBounded_self)⟩
include hz in
theorem exists_liftEquiv_eq_of_invariant {f : p.Y → ℂ} (hf : f ∈ p.moderateGrowth)
    (invariant : ∀ (γ : deck p) y, f (γ • y) = f y) :
    ∃ a : ℂ ⊗[k] B, ∀ (x : ComplexPoint k B) y, x ∘ z = p y → liftEquiv k ℂ B ℂ x a = f y := by
  obtain ⟨N, P, rational⟩ := p.exists_mul_pow_eq_eval hf invariant
  obtain ⟨u, inverse : aeval z Δ * u = 1⟩ := hz.isUnit.exists_right_inv
  refine ⟨aeval (1 ⊗ₜ z ·) P * 1 ⊗ₜ (u ^ N), fun x y above ↦ ?_⟩
  have unit : eval (p y) p.discr * x u = 1 := by
    simpa [eq, ← above, comp_aeval_apply] using! congr(x $inverse)
  calc _ = eval (p y) P * x u ^ N := by simp [comp_aeval_apply, ← above, Function.comp_def]
    _ = f y := by rw [← rational, mul_assoc, ← mul_pow, unit, one_pow, mul_one]
theorem exists_eq_of_mem_moderateGrowth {F : ComplexPoint k B → ℂ}
    (hF : ∀ e : (UniversalCover.Branch p (Algebra.IsEtaleCoordinates.domain (Algebra.FiniteEtaleAway.etale hz))), F ∘ e ∈ p.moderateGrowth) :
    ∃ a : ℂ ⊗[k] B, ∀ x, liftEquiv k ℂ B ℂ x a = F x := by
  classical
  have := finite_branch hz eq
  have := Fintype.ofFinite (UniversalCover.Branch p (Algebra.IsEtaleCoordinates.domain (Algebra.FiniteEtaleAway.etale hz)))
  let T (b y) := ∑ c : (UniversalCover.Branch p (Algebra.IsEtaleCoordinates.domain (Algebra.FiniteEtaleAway.etale hz))), c y b * F (c y)
  have moderate (b) : T b ∈ p.moderateGrowth := by
    simpa only [Finset.sum_fn] using!
      sum_mem (t := .univ) fun c _ ↦ mul_mem (branch_mem_moderateGrowth hz eq c b) (hF c)
  have invariant (b) (γ : deck p) (y) : T b (γ • y) = T b y :=
    (Fintype.sum_equiv (toPerm γ) _ _ (by simp)).symm
  choose t trace using fun b ↦ exists_liftEquiv_eq_of_invariant hz eq (moderate b) (invariant b)
  obtain ⟨S, diagonal⟩ := exists_sum_mul_eq_indicator_diagonal hz.etale
  refine ⟨∑ s ∈ S, 1 ⊗ₜ s.1 * t s.2, fun x ↦ ?_⟩
  obtain ⟨e, y, rfl⟩ := exists_branch_apply_eq hz eq x
  have indicator (c : (UniversalCover.Branch p (Algebra.IsEtaleCoordinates.domain (Algebra.FiniteEtaleAway.etale hz)))) : ∑ s ∈ S, e y s.1 * c y s.2 = if c = e then 1 else 0 := by
    rw [diagonal _ _ ((c.apply_eq y).trans (e.apply_eq y).symm)]
    simp [(bijOn_branch hz eq y).injOn.eq_iff]
  calc _ = ∑ s ∈ S, e y s.1 * T s.2 y := by simp [trace _ (e y) y (e.apply_eq y)]
    _ = ∑ c : (UniversalCover.Branch p (Algebra.IsEtaleCoordinates.domain (Algebra.FiniteEtaleAway.etale hz))), (∑ s ∈ S, e y s.1 * c y s.2) * F (c y) := by
        simpa [T, Finset.sum_mul, Finset.mul_sum, mul_assoc] using Finset.sum_comm
    _ = F (e y) := by simp [indicator]
theorem surjective_branch [IsDomain (ℂ ⊗[k] B)] (e : (UniversalCover.Branch p (Algebra.IsEtaleCoordinates.domain (Algebra.FiniteEtaleAway.etale hz)))) : Function.Surjective e := by
  classical
  obtain ⟨a, value⟩ : ∃ a, ∀ x, liftEquiv k ℂ B ℂ x a = if x ∈ range e then 1 else 0 := by
    simpa [Function.extend_def] using exists_eq_of_mem_moderateGrowth hz eq
      (Branch.extend_comp_mem_moderateGrowth (one_mem _) fun _ _ _ ↦ rfl)
  have := hz.etale.smooth
  have idempotent : IsIdempotentElem a := sub_eq_zero.1 <|
    IsAlgClosed.eq_zero_of_forall_algHom_eq_zero <|
      (liftEquiv k ℂ B ℂ).surjective.forall.2 (by simp +contextual [value])
  obtain rfl | rfl := IsIdempotentElem.iff_eq_zero_or_one.1 idempotent
  · simpa using value (e (Classical.arbitrary p.Y))
  · exact fun x ↦ by simpa using (value x).symm
omit eq
variable (z Δ) in
structure Cover extends p : UniversalCover σ where
  finiteEtale : Algebra.FiniteEtaleAway z Δ
  discr_eq : p.discr = Δ.map (algebraMap k ℂ)
  branch : p.Branch finiteEtale.etale.domain
  surjective : Function.Surjective branch.1
include hz in
theorem nonempty_cover [IsDomain (ℂ ⊗[k] B)] : Nonempty (Cover z Δ) := by
  have := hz.etale.smooth
  obtain ⟨x⟩ : Nonempty (ComplexPoint k B) := (liftEquiv k ℂ B ℂ).nonempty
  have ne : Δ.map (algebraMap k ℂ) ≠ 0 :=
    ne_zero_of_map ((aeval_map_algebraMap ..).trans_ne (aeval_ne_zero hz x))
  obtain ⟨p, eq⟩ := exists_universalCover ne
  obtain ⟨e, -⟩ := exists_branch_apply_eq hz eq x
  exact ⟨⟨p, hz, eq, e, surjective_branch hz eq e⟩⟩
namespace Cover
variable (c : Cover z Δ)
instance : CoeFun (Cover z Δ) fun c ↦ c.Y → ComplexPoint k B := ⟨(·.branch)⟩
noncomputable def group : Subgroup (deck c.p) := stabilizer _ c.branch
instance : c.group.FiniteIndex :=
  have := finite_branch c.finiteEtale c.discr_eq
  finite_orbit_iff.1 (toFinite _)
theorem exists_pow_mem_group : ∃ N : ℕ+, ∀ γ : deck c.p, γ ^ (N : ℕ) ∈ c.group :=
  let H := c.group.normalCore
  ⟨⟨H.index, Subgroup.FiniteIndex.index_ne_zero.pos⟩,
    fun γ ↦ c.group.normalCore_le (H.pow_index_mem γ)⟩
@[simp] theorem apply_smul (h : c.group) (y : c.Y) : c (h • y) = c y :=
  c.branch.apply_smul h.2 y
theorem isQuotientCoveringMap : IsQuotientCoveringMap c c.group where
  __ := c.branch.isLocalHomeomorph.isOpenMap.isQuotientMap c.branch.1.continuous c.surjective
  apply_eq_iff_mem_orbit {x y} := by
    refine ⟨fun same ↦ ?_, fun ⟨h, moves⟩ ↦ moves ▸ c.apply_smul h y⟩
    obtain ⟨γ, rfl, fixes⟩ := Branch.exists_smul_eq same.symm
    exact ⟨⟨γ, fixes⟩, rfl⟩
  disjoint y :=
    have ⟨U, hU, apart⟩ := c.p.isQuotientCoveringMap.disjoint y
    ⟨U, hU, fun h meets ↦ Subtype.ext (apart h meets)⟩
theorem factorsThrough {V : Type*} (f : c.Y → V) (invariant : ∀ (h : c.group) y, f (h • y) = f y) :
    f.FactorsThrough c := fun _ y same ↦ by
  obtain ⟨h, rfl⟩ := c.isQuotientCoveringMap.apply_eq_iff_mem_orbit.1 same
  exact invariant h y
theorem apply_mem_moderateGrowth (b : B) : (c · b) ∈ c.p.moderateGrowth :=
  branch_mem_moderateGrowth c.finiteEtale c.discr_eq c.branch b
theorem holomorphic_comp {ν : Type*} [Fintype ν] (f : ν → B) : c.p.Holomorphic (c · ∘ f) :=
  fun y ↦ .pi fun i ↦ (c.apply_mem_moderateGrowth (f i)).1 y
noncomputable instance : Algebra B c.p.holomorphic :=
  ((RingHom.pi fun y ↦ (c y).toRingHom).codRestrict _ fun b ↦
    (c.apply_mem_moderateGrowth b).1).toAlgebra
@[simp] theorem algebraMap_apply (b : B) (y : c.Y) : (algebraMap B c.p.holomorphic b).1 y = c y b :=
  rfl
theorem mem_span_of_invariant {f : c.p.holomorphic} (hf : f.1 ∈ c.p.moderateGrowth)
    (invariant : ∀ h : c.group, h • f = f) :
    f ∈ Submodule.span ℂ (range (algebraMap B c.p.holomorphic)) := by
  have factors : f.1.FactorsThrough c :=
    c.factorsThrough _ fun h y ↦ (have eqStep1 := invariant h⁻¹; congr(($eqStep1).1 y))
  obtain ⟨a, value⟩ := exists_eq_of_mem_moderateGrowth c.finiteEtale c.discr_eq
    (Branch.extend_comp_mem_moderateGrowth hf factors)
  obtain ⟨S, rfl⟩ := TensorProduct.exists_finsupp_right a
  refine Finsupp.mem_span_range_iff_exists_finsupp.2 ⟨S, Subtype.ext (funext fun y ↦ ?_)⟩
  simpa [Finsupp.sum, factors.extend_apply] using value (c y)
end Cover
include hz in
theorem connectedSpace [IsDomain (ℂ ⊗[k] B)] : ConnectedSpace (ComplexPoint k B) :=
  have ⟨c⟩ := nonempty_cover hz
  c.surjective.connectedSpace c.branch.isLocalHomeomorph.continuous
end ComplexPoint
end

-- Lib.Complex.Variety.Irreducible
section
open MvPolynomial
namespace ComplexPoint
open scoped TensorProduct
theorem isDomain_tensorProduct (k A K : Type*) [Field k] [Algebra k ℂ] [CommRing A] [Field K]
    [Algebra k A] [Algebra k K] [Algebra A K] [IsScalarTower k A K] [FaithfulSMul A K]
    [IsIntegrallyClosedIn k K] : IsDomain (ℂ ⊗[k] A) :=
  let j := IsScalarTower.toAlgHom k A K
  Function.Injective.isDomain (Algebra.TensorProduct.map (.id k ℂ) j)
    (Module.Flat.lTensor_preserves_injective_linearMap j.toLinearMap
      (FaithfulSMul.algebraMap_injective A K))
instance {k A : Type*} [Field k] [IsAlgClosed k] [Algebra k ℂ] [CommRing A] [IsDomain A]
    [Algebra k A] : IsDomain (ℂ ⊗[k] A) := isDomain_tensorProduct k A (FractionRing A)
variable {A : Type} [CommRing A] [IsDomain A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
theorem isConnected_of_ne_zero_subset {g : A} (hg : g ≠ 0) {Y : Set (ComplexPoint ℂ A)}
    (subset : {x | x g ≠ 0} ⊆ Y) : IsConnected Y := by
  obtain ⟨T, basis⟩ := exists_isTranscendenceBasis ℂ A
  lift T to Finset A using Cardinal.lt_aleph0_iff_set_finite.1
    (basis.cardinalMk_eq_trdeg.trans_lt trdeg_lt_aleph0_of_finiteType)
  obtain ⟨Δ, ne, dvd, finiteEtale⟩ := basis.exists_finiteEtaleAway hg
  let c := aeval (fun i : T ↦ (i : A)) Δ
  let B := Localization.Away c
  have : IsDomain B := Localization.Away.isDomain ne
  have := connectedSpace (finiteEtale B)
  have connected : IsConnected {x : ComplexPoint ℂ A | x c ≠ 0} :=
    range_domRestrict_away (k := ℂ) (B := B) c ▸ isConnected_range (continuous_comp _)
  exact connected.subset_closure
    (fun x off ↦ subset (ne_zero_of_dvd_ne_zero off (map_dvd x dvd))) fun x _ ↦ dense_ne_zero ne x
end ComplexPoint
end

-- Lib.Complex.Multivalued.Model
section
open Set
variable {k K σ : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K] [Fintype σ]
  {ξ : σ → K} {M : EtaleModel k ξ}
variable (M) in
abbrev EtaleModel.Cover := ComplexPoint.Cover M.coord M.discr
instance [IsIntegrallyClosedIn k K] : Nonempty M.Cover :=
  have := ComplexPoint.isDomain_tensorProduct k M.ring K
  ComplexPoint.nonempty_cover M.finiteEtale
theorem ComplexPoint.Cover.exists_map (B : M.Cover) {k' K' σ' : Type} [Field k']
    [Algebra k' ℂ] [Field K'] [Algebra k' K'] [Algebra k k'] [Algebra K K'] [Algebra k K']
    [IsScalarTower k k' ℂ] [IsScalarTower k k' K'] [IsScalarTower k K K'] [Fintype σ']
    {ξ' : σ' → K'} {M' : EtaleModel k' ξ'} (B' : M'.Cover)
    (le : MapsTo (algebraMap K K') M.ring M'.ring)
    {y y'} (start : B y = restrict le (B' y')) :
    ∃ (F : C(B'.Y, B.Y)) (π : B'.group →* B.group), F y' = y ∧ B ∘ F = restrict le ∘ B' ∧
      (∀ h y, F (h • y) = π h • F y) ∧ B'.p.Holomorphic (B.p ∘ F) := by
  obtain ⟨F, π, rfl, lifts, moves⟩ := B.isQuotientCoveringMap.exists_equivariant_lift
    ((restrict le).comp B'.branch.1) (fun h y ↦ congrArg (restrict le) (B'.apply_smul h y)) start
  have base (y l) : B.p (F y) l = B' y ⟨_, le (M.coord_mem l)⟩ :=
    calc B.p (F y) l = B (F y) (M.coord l) := (have eqStep1 := B.branch.apply_eq (F y); congr(($eqStep1) l)).symm
      _ = restrict le (B' y) (M.coord l) := congr($lifts y (M.coord l))
  have holomorphic : B'.p.Holomorphic (B.p ∘ F) := by
    rw [show B.p ∘ F = _ from funext₂ base]
    exact B'.holomorphic_comp _
  exact ⟨F, π, rfl, lifts, moves, holomorphic⟩
end

-- Lib.Complex.Variety.ZeroLocus
alias Up0239_funext := funext
section
abbrev sourceTypeUp0239.{u} {α : Sort u} (_ : α) : Sort u := α
open Topology
namespace AlgHom
variable {κ B : Type*} [CommRing B] [Algebra ℂ B] (φ : MvPolynomial κ ℂ →ₐ[ℂ] B)
noncomputable abbrev coords (x : ComplexPoint ℂ B) : κ → ℂ := x ∘ φ ∘ .X
theorem eval_coords (x : ComplexPoint ℂ B) (f : MvPolynomial κ ℂ) :
    f.eval (φ.coords x) = x (φ f) :=
  (MvPolynomial.comp_aeval_apply _ (x.comp φ) f).symm.trans (by simp)
end AlgHom
namespace MvPolynomial
open Ideal.Quotient (mkₐ)
variable {κ ι : Type*} {P : Ideal (MvPolynomial κ ℂ)} {h : MvPolynomial κ ℂ}
theorem adjoin_range_mk_X : Algebra.adjoin ℂ (Set.range fun i ↦ Ideal.Quotient.mk P (X i)) = ⊤ := by
  rw [Algebra.adjoin_range_eq_range_aeval, ← mkₐ_eq_aeval, AlgHom.range_eq_top]
  exact Ideal.Quotient.mkₐ_surjective ℂ P
theorem range_coords_mkₐ : Set.range (mkₐ ℂ P).coords = zeroLocus ℂ P := by
  refine subset_antisymm (Set.range_subset_iff.2 fun x f hf ↦ ?_) fun u hu ↦
    ⟨Ideal.Quotient.liftₐ P (aeval u) hu, Up0239_funext (aeval_X u)⟩
  simp [AlgHom.eval_coords, Ideal.Quotient.eq_zero_iff_mem.2 hf]
theorem image_coords_mkₐ_ne_zero :
    (mkₐ ℂ P).coords '' {x | x (mkₐ ℂ P h) ≠ 0} = {u ∈ zeroLocus ℂ P | eval u h ≠ 0} := by
  simp only [← AlgHom.eval_coords, ← range_coords_mkₐ]
  exact Set.image_preimage_eq_range_inter (t := {u | eval u h ≠ 0})
variable [Fintype κ]
theorem isEmbedding_coords_mkₐ : IsEmbedding (mkₐ ℂ P).coords :=
  (ComplexPoint.isClosedEmbedding_generators adjoin_range_mk_X).isEmbedding
variable [P.IsPrime]
theorem zeroLocus_subset_closure (hh : h ∉ P) :
    zeroLocus ℂ P ⊆ closure {u ∈ zeroLocus ℂ P | eval u h ≠ 0} := by
  rw [← image_coords_mkₐ_ne_zero, ← range_coords_mkₐ]
  exact isEmbedding_coords_mkₐ.continuous.range_subset_closure_image_dense
    (ComplexPoint.dense_ne_zero (Ideal.Quotient.eq_zero_iff_mem.not.2 hh))
variable (P) in
theorem exists_mem_zeroLocus_forall_mem {𝓕 : Set (MvPolynomial κ ℂ)} (countable : 𝓕.Countable) :
    ∃ x ∈ zeroLocus ℂ P, ∀ F ∈ 𝓕, eval x F = 0 → F ∈ P := by
  obtain ⟨x, general⟩ :=
    (ComplexPoint.dense_forall_eq_zero (k := ℂ) (countable.image (mkₐ ℂ P))).nonempty
  exact ⟨_, range_coords_mkₐ.le ⟨x, rfl⟩,
    by simpa [AlgHom.eval_coords, Ideal.Quotient.eq_zero_iff_mem] using general⟩
variable [Fintype ι]
open PrimeSpectrum in
theorem zeroLocus_ker_subset_closure {B : Type*} [CommRing B] [IsDomain B] [Algebra ℂ B]
    [Algebra.FiniteType ℂ B] (φ : MvPolynomial ι ℂ →ₐ[ℂ] B) :
    zeroLocus ℂ (RingHom.ker φ) ⊆ closure (.range φ.coords) := by
  have finite : φ.toRingHom.FinitePresentation := by
    algebraize [φ.toRingHom]
    exact Algebra.FinitePresentation.of_finiteType.1 (.of_restrictScalars_finiteType ℂ _ _)
  obtain ⟨pieces, range_eq : ⋃ T ∈ pieces, T.toSet = .range (PrimeSpectrum.comap φ.toRingHom)⟩ :=
    exists_constructibleSetData_iff.2 (isConstructible_range_comap finite)
  obtain ⟨T, mem, equations : Set.range T.g ⊆ RingHom.ker φ, ne⟩ :=
    Set.mem_iUnion₂.1 (range_eq.ge ⟨⊥, rfl⟩)
  have := RingHom.ker_isPrime φ
  replace ne : T.f ∉ RingHom.ker φ := by simpa using ne
  refine (zeroLocus_subset_closure ne).trans (closure_mono fun v ⟨hv, off⟩ ↦ ?_)
  have in_piece : ⟨_, RingHom.ker_isPrime (eval v)⟩ ∈ T.toSet := ⟨equations.trans hv, by simpa⟩
  obtain ⟨𝔮, above⟩ := range_eq.le (Set.mem_biUnion mem in_piece)
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_algHom_le_ker ℂ ℂ 𝔮.2.ne_top
  have equation (i) : φ (X i - .C (v i)) ∈ 𝔮.asIdeal := (congrArg asIdeal above).ge (by simp)
  exact ⟨u, Up0239_funext fun i ↦ by simpa [sub_eq_zero] using hu (equation i)⟩
theorem zeroLocus_image_subset_closure {C : Set (κ → ℂ)} (prime : (vanishingIdeal ℂ C).IsPrime)
    (dense : zeroLocus ℂ (vanishingIdeal ℂ C) ⊆ closure C) (F : ι → MvPolynomial κ ℂ) :
    zeroLocus ℂ (vanishingIdeal ℂ ((eval · ∘ F) '' C)) ⊆ closure ((eval · ∘ F) '' C) := by
  let π := mkₐ ℂ (vanishingIdeal ℂ C)
  let φ := π.comp (bind₁ F)
  have ideal_eq : vanishingIdeal ℂ ((eval · ∘ F) '' C) = RingHom.ker φ := by
    ext q
    simp [π, φ, Ideal.Quotient.eq_zero_iff_mem, aeval_bind₁, ← aeval_eq_eval, Function.comp_def]
  rw [ideal_eq]
  refine (zeroLocus_ker_subset_closure φ).trans (closure_minimal ?_ isClosed_closure)
  rintro _ ⟨u, rfl⟩
  have value : φ.coords u = eval (π.coords u) ∘ F := by
    ext
    simp [φ, π.eval_coords]
  exact value ▸ mem_closure_image (continuous_pi fun i ↦ (F i).continuous_eval).continuousAt
    (dense (range_coords_mkₐ.le ⟨u, rfl⟩))
structure EtaleChart.{u} {κ : Type u} [Fintype κ] (P : Ideal (MvPolynomial κ ℂ)) where
  d : ℕ
  j : Fin d → κ
  B : Type u
  [commRing : CommRing B]
  [isDomain : IsDomain B]
  [algebra : Algebra ℂ B]
  φ : MvPolynomial κ ℂ →ₐ[ℂ] B
  ker_eq : RingHom.ker φ = P
  Δ : MvPolynomial (Fin d) ℂ
  finiteEtale : Algebra.FiniteEtaleAway (φ ∘ X ∘ j) Δ
  isEmbedding : IsEmbedding φ.coords
  range_eq : Set.range φ.coords = {u ∈ zeroLocus ℂ P | eval u (rename j Δ) ≠ 0}
instance srcUp02391 : sourceTypeUp0239 (@EtaleChart.commRing) := @EtaleChart.commRing
instance srcUp02392 : sourceTypeUp0239 (@EtaleChart.isDomain) := @EtaleChart.isDomain
instance srcUp02393 : sourceTypeUp0239 (@EtaleChart.algebra) := @EtaleChart.algebra
open ComplexPoint in
theorem exists_etaleChart (hh : h ∉ P) : ∃ c : EtaleChart P, IsUnit (c.φ h) := by
  let A := MvPolynomial κ ℂ ⧸ P
  let x (i) : A := mkₐ ℂ P (X i)
  have : Algebra.IsAlgebraic (Algebra.adjoin ℂ (Set.range x)) A :=
    ⟨fun _ ↦ .of_mem (adjoin_range_mk_X.ge trivial)⟩
  have : FaithfulSMul ℂ A := (faithfulSMul_iff_algebraMap_injective ℂ A).2 (algebraMap ℂ A).injective
  obtain ⟨T, basis⟩ := exists_isTranscendenceBasis_restrict ℂ x
  let j (i) : κ := (Finite.equivFin T).symm i
  let z := x ∘ j
  replace basis : IsTranscendenceBasis ℂ z := basis.comp_equiv (Finite.equivFin T).symm
  obtain ⟨Δ, ne : aeval z Δ ≠ 0, dvd : mkₐ ℂ P h ∣ aeval z Δ, finiteEtale⟩ :=
    basis.exists_finiteEtaleAway (Ideal.Quotient.eq_zero_iff_mem.not.2 hh)
  have mk_eq : mkₐ ℂ P (rename j Δ) = aeval z Δ := by
    rw [rename_eq_aeval]
    exact comp_aeval_apply ..
  let B := Localization.Away (aeval z Δ)
  have : IsDomain B := Localization.Away.isDomain ne
  let ι := IsScalarTower.toAlgHom ℂ A B
  have injective : Function.Injective ι :=
    IsLocalization.injective B (powers_le_nonZeroDivisors_of_noZeroDivisors ne)
  let c : EtaleChart P :=
    { d := Nat.card T, j, B, Δ
      φ := ι.comp (mkₐ ℂ P)
      ker_eq := (RingHom.ker_comp_of_injective _ injective).trans Ideal.mk_ker
      finiteEtale := finiteEtale B
      isEmbedding := isEmbedding_coords_mkₐ.comp (isEmbedding_domRestrict (.powers (aeval z Δ)))
      range_eq := (Set.range_comp (mkₐ ℂ P).coords (AlgHom.domRestrict A)).trans <| by
        rw [range_domRestrict_away (aeval z Δ), ← mk_eq, image_coords_mkₐ_ne_zero] }
  exact ⟨c, IsLocalization.Away.isUnit_of_dvd (aeval z Δ) dvd⟩
namespace EtaleChart
variable (c : EtaleChart P)
noncomputable abbrev domain := c.finiteEtale.etale.domain
omit [P.IsPrime]
theorem coords_mem_zeroLocus (x : ComplexPoint ℂ c.B) : c.φ.coords x ∈ zeroLocus ℂ P :=
  (c.range_eq.le ⟨x, rfl⟩).1
theorem eq_zero {Q : MvPolynomial (Fin c.d) ℂ} (relation : rename c.j Q ∈ P) : Q = 0 := by
  have zero : c.φ (rename c.j Q) = 0 := c.ker_eq.ge relation
  rw [rename_eq_aeval, comp_aeval_apply] at zero
  exact c.finiteEtale.etale.isTranscendenceBasis.1.eq_zero_of_aeval_eq_zero Q zero
theorem d_le_pointDim {K : Type*} [Field K] [Algebra ℂ K] {w : κ → K}
    (le : RingHom.ker (aeval w) ≤ P) : c.d ≤ pointDim ℂ w := by
  have free : AlgebraicIndependent ℂ (w ∘ c.j) := algebraicIndependent_iff.2 fun R zero ↦
    c.eq_zero (le ((aeval_rename ..).trans zero))
  simpa using free.card_le_pointDim
theorem rename_notMem : rename c.j c.Δ ∉ P := fun mem ↦
  c.finiteEtale.isUnit.ne_zero (by simp [c.eq_zero mem])
theorem eventually_coords_sheet_eq (x : ComplexPoint ℂ c.B) :
    ∀ᶠ u in 𝓝[zeroLocus ℂ P] c.φ.coords x, c.φ.coords (c.domain.sheet x (u ∘ c.j)) = u := by
  have off : ∀ᶠ u in 𝓝 (c.φ.coords x), eval u (rename c.j c.Δ) ≠ 0 :=
    (continuous_eval _).continuousAt.eventually_ne (c.range_eq.le ⟨x, rfl⟩).2
  have near : Filter.map c.φ.coords (𝓝 x) = 𝓝[zeroLocus ℂ P] c.φ.coords x := by
    rw [c.isEmbedding.map_nhds_eq, c.range_eq]
    exact (nhdsWithin_restrict' _ off).symm
  rw [← near]
  exact (c.domain.eventually_sheet_apply x).mono fun _ ↦ congrArg c.φ.coords
end EtaleChart
end MvPolynomial
end

-- Lib.Complex.Multivalued.Germ
section
open Complex Filter meromorphicGerms MvPolynomial Set Topology
variable {σ G : Type} [Fintype σ] [Group G] {c : ℂ → σ → ℂ} {γ : G}
  (hc : ∀ i, MeromorphicAt (c · i) 0)
include hc
theorem IsArcLift.eventually_isHolomorphicAt {Y : Type} [TopologicalSpace Y] [MulAction G Y]
    {q : RiemannDomain Y (σ → ℂ)} {τ : ℂ → Y} (lift : IsArcLift q c γ τ) :
    ∀ᶠ ζ in comap re atBot, q.IsHolomorphicAt τ ζ := by
  have arc : ∀ᶠ s in 𝓝[≠] 0, ∀ i, AnalyticAt ℂ (c · i) s :=
    eventually_all.2 fun i ↦ (hc i).eventually_analyticAt
  filter_upwards [eventually_nhds_of_comap_re lift.lifts, map_exp_comap_re_atBot.le arc]
    with ζ near arc
  exact ⟨lift.continuous.continuousAt,
    ((AnalyticAt.pi arc).comp analyticAt_cexp).congr (.symm near)⟩
variable {p : UniversalCover σ} {τ : ℂ → p.Y}
omit hc in
theorem UniversalCover.exists_isArcLift {η : σ → meromorphicGerms}
    (hc : ∀ i, (η i).val.HasSumNearZero (c · i)) (ne : aeval η p.discr ≠ 0) :
    ∃ (γ : deck p) (τ : _), IsArcLift p c γ τ := by
  have points : ∀ᶠ s in 𝓝[≠] 0, ∃ x : p.base, x = c s :=
    ((hasSumNearZero_aeval hc _).eventually_ne_zero (by simpa)).mono fun s hs ↦ ⟨⟨_, hs⟩, rfl⟩
  obtain ⟨c', eq⟩ := points.choice
  have continuous : ∀ᶠ s in 𝓝[≠] 0, ContinuousAt c' s := by
    filter_upwards [eventually_nhdsNE_eventually_nhds_iff.2 eq,
      eventually_all.2 fun i ↦ (hc i).meromorphicAt.eventually_analyticAt] with s eq analytic
    exact IsInducing.subtypeVal.continuousAt_iff.2
      ((AnalyticAt.pi analytic).continuousAt.congr (.symm eq))
  obtain ⟨γ, τ, hτ, turn, lifts⟩ := p.isQuotientCoveringMap.exists_isArcLift continuous
  exact ⟨γ, τ, hτ, turn, (lifts.fun_comp Subtype.val).trans (map_exp_comap_re_atBot.le eq)⟩
theorem IsArcLift.meromorphicAt {γ : deck p} (lift : IsArcLift p c γ τ) {f : p.Y → ℂ}
    (hf : f ∈ p.moderateGrowth) (fixed : ∀ y, f (γ • y) = f y) : MeromorphicAt (f ∘ τ ∘ log) 0 := by
  have analytic : ∀ᶠ s in 𝓝[≠] 0, AnalyticAt ℂ (f ∘ τ ∘ log) s := by
    suffices ∀ᶠ ζ in comap re atBot, AnalyticAt ℂ (f ∘ τ ∘ log) (exp ζ) by
      rwa [← map_exp_comap_re_atBot, eventually_map]
    have single_valued : (f ∘ τ ∘ log) ∘ exp = f ∘ τ := lift.comp_log_exp fixed
    filter_upwards [lift.eventually_isHolomorphicAt hc] with ζ holomorphic
    have along : AnalyticAt ℂ (f ∘ τ) ζ := hf.1.analyticAt_comp holomorphic
    rwa [← analyticAt_comp_iff_of_deriv_ne_zero analyticAt_cexp (by simp), single_valued]
  have discr : MeromorphicAt (fun s ↦ (eval (c s) p.discr)⁻¹) 0 := by
    simp only [eval_eq']
    fun_prop
  have exhaustion : IsPolyBounded (𝓝[≠] 0) (p.discr.exhaustion ∘ c) (·⁻¹) := by
    simpa only [norm_inv] using!
      ((isPolyBounded_const 2).add (IsPolyBounded.pi fun i ↦ (hc i).isPolyBounded).norm).add
        discr.isPolyBounded.norm
  have growth : IsPolyBounded (𝓝[≠] 0) (f ∘ τ ∘ log) (·⁻¹) :=
    hf.2.comp (exhaustion.congr (lift.eventuallyEq_log.symm.fun_comp _))
  exact growth.meromorphicAt analytic
omit hc in
theorem IsArcLift.exists_algHom_cover {k K : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K]
    {ξ : σ → K} {M : EtaleModel k ξ} {B : M.Cover} {h : B.group} {τ : ℂ → B.Y}
    (lift : IsArcLift B.p c h.1 τ) {η : σ → meromorphicGerms}
    (independent : AlgebraicIndependent k η) (hc : ∀ i, (η i).val.HasSumNearZero (c · i)) :
    ∃ φ : K →ₐ[k] meromorphicGerms, (∀ i, φ (ξ i) = η i) ∧
      ∀ b : M.ring, (φ b).val.HasSumNearZero fun s ↦ B (τ (log s)) b := by
  have meromorphic (b) : MeromorphicAt (fun s ↦ B (τ (log s)) b) 0 :=
    lift.meromorphicAt (fun i ↦ (hc i).meromorphicAt) (B.apply_mem_moderateGrowth b)
      fun y ↦ (have eqStep1 := B.apply_smul h y; congr(($eqStep1) b))
  obtain ⟨χ, hχ⟩ := exists_algHom_represents meromorphic
  have coord (i) : χ (M.coord i) = η i := eq_of_eventuallyEq (hχ _) (hc i) <|
    lift.eventuallyEq_log.mono fun s above ↦ congrFun ((B.branch.apply_eq _).trans above) i
  have injective : Function.Injective χ :=
    M.etale.isTranscendenceBasis.injective_of_algebraicIndependent_comp
      (by rwa [← funext coord] at independent)
  obtain ⟨φ, extension⟩ : ∃ φ : K →ₐ[k] meromorphicGerms, ∀ a : M.ring, φ a = χ a :=
    ⟨IsFractionRing.liftAlgHom injective, IsFractionRing.lift_algebraMap injective⟩
  exact ⟨φ, fun i ↦ (extension _).trans (coord i), by simpa only [extension] using! hχ⟩
end

-- Lib.Complex.Germ.Puiseux
section
open UpperHalfPlane LaurentSeries Modular Filter Set
open Function.Periodic (qParam)
open scoped Manifold Topology
namespace LaurentSeries
variable {R : Type*} [CommRing R]
@[simp] theorem substXPow_single (e : ℕ) [NeZero e] (n : ℤ) (c : R) :
    substXPow e (.single n c) = .single (e * n) c :=
  HahnSeries.embDomain_single
theorem mem_meromorphicGerms_of_substXPow {N : ℕ} [NeZero N] {φ : ℂ⸨X⸩}
    (mem : substXPow N φ ∈ meromorphicGerms) : φ ∈ meromorphicGerms :=
  have ⟨_, sum⟩ := mem
  ⟨φ.eval, (Complex.map_pow_nhdsNE_zero N).ge
    (sum.mono fun _ sum ↦ (hasSum_substXPow_iff.1 sum).summable.hasSum)⟩
theorem HasSumNearZero.hasQExpansion {e : ℕ} [NeZero e] {φ : ℂ⸨X⸩} {g : ℂ → ℂ} {f : ℍ → ℂ}
    (sum : φ.HasSumNearZero g) (hf : MDiff f) (periodic : ∀ τ, f ((e : ℝ) +ᵥ τ) = f τ)
    (eq : ∀ᶠ τ : ℍ in atImInfty, g (qParam e τ) = f τ) : HasQExpansion e f φ := by
  have limit : Tendsto (fun τ : ℍ ↦ qParam e τ ^ (-φ.order) * f τ) atImInfty
      (𝓝 (φ.coeff φ.order)) :=
    ((sum.tendsto_zpow_mul (startsWith_order φ)).comp (tendsto_qParam e)).congr'
      (eq.mono (by simp +contextual))
  obtain ⟨ψ, hψ, -⟩ := exists_hasQExpansion hf periodic (limit.isBigO_one ℝ)
  obtain rfl : ψ = φ := by
    by_contra ne
    have apart : ∀ᶠ q in 𝓝[≠] 0, ψ.eval q - g q ≠ 0 :=
      ((hasSumNearZero_eval hψ.mem_convergent).sub sum).eventually_ne_zero (sub_ne_zero.2 ne)
    obtain ⟨τ, apart, eq⟩ := (((tendsto_qParam e).eventually apart).and eq).exists
    simp [eq, hψ.eval_qParam] at apart
  exact hψ
end LaurentSeries
namespace meromorphicGerms
open IntermediateField Polynomial
theorem exists_algHom_apply_eq_expand {K σ : Type} [Field K] [Algebra ℂ K]
    [Algebra.EssFiniteType ℂ K] [Fintype σ] {z : σ → K} (basis : IsTranscendenceBasis ℂ z)
    {η : σ → meromorphicGerms} (independent : AlgebraicIndependent ℂ η) :
    ∃ (N : ℕ+) (ψ : K →ₐ[ℂ] meromorphicGerms), ∀ i, ψ (z i) = expand N (η i) := by
  obtain ⟨M, -⟩ := EtaleModel.exists_of_isTranscendenceBasis basis ∅
  obtain ⟨B⟩ : Nonempty M.Cover := inferInstance
  choose c hc using fun i ↦ (η i).2
  obtain ⟨γ, τ, lift : IsArcLift B.p (fun s i ↦ c i s) γ τ⟩ :=
    B.p.exists_isArcLift hc (mt (independent.eq_zero_of_aeval_eq_zero _) B.p.discr_ne_zero)
  obtain ⟨N, closes : ∀ γ, γ ^ (N : ℕ) ∈ B.group⟩ := B.exists_pow_mem_group
  obtain ⟨ψ, coord, -⟩ := (lift.pow N).exists_algHom_cover (h := ⟨_, closes γ⟩)
    (independent.map' (expand N).injective) fun i ↦ (hc i).substXPow N
  exact ⟨N, ψ, coord⟩
theorem exists_splits_map_expand (P : meromorphicGerms[X]) :
    ∃ N : ℕ+, (P.map (expand N).toRingHom).Splits := by
  obtain ⟨K, _, _, _, φ, P, rfl⟩ : ∃ (K : Type) (_ : Field K) (_ : Algebra ℂ K) (_ : FinTrdeg ℂ K)
      (φ : K →ₐ[ℂ] meromorphicGerms), P ∈ lifts φ.toRingHom :=
    ⟨adjoin ℂ (P.coeffs : Set meromorphicGerms), _, _, inferInstance, val _,
      (lifts_iff_coeffs_subset_range P).2 fun a ha ↦ ⟨⟨a, subset_adjoin _ _ ha⟩, rfl⟩⟩
  obtain rfl | ne := eq_or_ne P 0
  · simp
  obtain ⟨ξ, basis⟩ := exists_finset_isTranscendenceBasis ℂ K
  let F := adjoin ℂ (range ((↑) : ξ → K))
  have : Algebra.IsAlgebraic F K := basis.isAlgebraic_field
  obtain ⟨Q, Q_ne, dvd⟩ : ∃ Q ≠ (0 : F[X]), P ∣ Q.map (algebraMap F K) :=
    exists_dvd_map_of_isAlgebraic ne
  let E := Q.SplittingField
  let z (i : ξ) : F := ⟨i, subset_adjoin _ _ ⟨i, rfl⟩⟩
  have : Algebra.EssFiniteType ℂ E := .comp ℂ F E
  have basis_E : IsTranscendenceBasis ℂ (algebraMap F E ∘ z) :=
    (basis.of_comp (x := z) F.val F.val.injective).algebraMap_comp
  obtain ⟨N, ψ, coord⟩ := exists_algHom_apply_eq_expand basis_E (basis.1.map' φ.injective)
  let χ := (expand N).comp φ
  have agree : ψ.comp (IsScalarTower.toAlgHom ℂ F E) = χ.comp F.val :=
    adjoin_algHom_ext ℂ <| by
      rintro _ ⟨i, rfl⟩
      exact coord i
  have splits : (Q.map (χ.comp F.val).toRingHom).Splits := by
    simpa only [← agree, Polynomial.map_map] using! (SplittingField.splits Q).map ψ.toRingHom
  refine ⟨N, splits.of_dvd (by simpa) ?_⟩
  simpa [Polynomial.map_map] using! map_dvd χ.toRingHom dvd
theorem exists_comp_algebraMap_eq_expand {K : Type*} [Field K] (φ : K →+* meromorphicGerms)
    (E : Type*) [Field E] [Algebra K E] [FiniteDimensional K E] :
    ∃ (N : ℕ+) (ψ : E →+* meromorphicGerms),
      ψ.comp (algebraMap K E) = (expand N).toRingHom.comp φ := by
  have : CharZero K := φ.charZero
  obtain ⟨a, primitive⟩ := Field.exists_primitive_element K E
  obtain ⟨N, splits⟩ := exists_splits_map_expand ((minpoly K a).map φ)
  let := ((expand N).toRingHom.comp φ).toAlgebra
  obtain ⟨ψ⟩ : Nonempty (E →ₐ[K] meromorphicGerms) := nonempty_algHom_of_adjoin_splits
    (by simpa [Algebra.IsIntegral.isIntegral, Polynomial.map_map] using! splits) primitive
  exact ⟨N, ψ, ψ.comp_algebraMap⟩
theorem map_mem_of_isIntegralElem {R A : Type*} [CommRing R] [CommRing A] {f : R →+* A}
    {χ : A →+* ℂ⸨X⸩} (mem : ∀ r, χ (f r) ∈ meromorphicGerms) {a : A}
    (integral : f.IsIntegralElem a) : χ a ∈ meromorphicGerms := by
  obtain ⟨P, monic, root⟩ := integral
  let g := (χ.comp f).codRestrict _ mem
  obtain ⟨N, splits⟩ := exists_splits_map_expand (P.map g)
  let χ' := (substXPow N).toRingHom.comp χ
  replace root : P.eval₂ (χ'.comp f) (χ' a) = 0 := by rw [← hom_eval₂, root, map_zero]
  obtain ⟨ψ, eq : ψ.val = χ' a⟩ := splits.mem_range_of_isRoot ((monic.map _).map _).ne_zero
    (i := algebraMap _ ℂ⸨X⸩) (by simpa only [IsRoot, eval_map, eval₂_map] using! root)
  exact mem_meromorphicGerms_of_substXPow (N := N) (eq.subst ψ.2)
end meromorphicGerms
open MvPolynomial meromorphicGerms
variable {k σ B : Type} [Field k] [Algebra k ℂ] [CommRing B] [Algebra k B] {z : σ → B}
  {Δ : MvPolynomial σ k} {φ : B →ₐ[k] ℂ⸨X⸩}
theorem Algebra.FiniteEtaleAway.map_mem_meromorphicGerms (hz : FiniteEtaleAway z Δ)
    (mem : ∀ i, φ (z i) ∈ meromorphicGerms) (b : B) : φ b ∈ meromorphicGerms := by
  let C := (meromorphicGerms.toSubalgebra.restrictScalars k).comap φ
  have polynomial (P : MvPolynomial σ k) : φ (aeval z P) ∈ meromorphicGerms :=
    adjoin_le (S := C) (range_subset_iff.2 mem) ((adjoin_range_eq_range_aeval k z).ge ⟨P, rfl⟩)
  obtain ⟨n, integral⟩ := hz.exists_isIntegralElem b
  have quotient : φ b = φ (aeval z Δ ^ n * b) / φ (aeval z Δ) ^ n := by
    rw [map_mul, map_pow, mul_div_cancel_left₀ _ (pow_ne_zero n (hz.isUnit.map φ).ne_zero)]
  rw [quotient]
  exact div_mem (map_mem_of_isIntegralElem (χ := φ.toRingHom) polynomial integral)
    (pow_mem (polynomial Δ) n)
theorem UpperHalfPlane.isPreconnected_le_im (A : ℝ) : IsPreconnected {τ : ℍ | A ≤ τ.im} := by
  rw [← isOpenEmbedding_coe.isInducing.isPreconnected_image]
  convert ((convex_halfSpace_im_ge A).inter (convex_halfSpace_im_gt 0)).isPreconnected
  exact (image_preimage_eq_inter_range (t := {w : ℂ | A ≤ w.im})).trans (by simp)
theorem ComplexPoint.exists_hasQExpansion_apply [Fintype σ] (hz : Algebra.FiniteEtaleAway z Δ)
    {e : ℕ} [NeZero e] {a : ℍ → σ → ℂ} (expands : ∀ i, HasQExpansion e (a · i) (φ (z i)))
    (off : ∀ τ, aeval (a τ) Δ ≠ 0) : ∃ g : C(ℍ, ComplexPoint k B),
      hz.etale.domain ∘ g = a ∧ ∀ b, HasQExpansion e (g · b) (φ b) := by
  have converges : ∀ b, φ b ∈ meromorphicGerms := hz.map_mem_meromorphicGerms
    fun i ↦ ⟨_, hasSumNearZero_eval (expands i).mem_convergent⟩
  have := hz.etale.smooth
  obtain ⟨x, sums : ∀ b, (φ b).HasSumNearZero (x · b), continuous⟩ :=
    exists_complexPoint_family_represents
      (φ.codRestrict (meromorphicGerms.toSubalgebra.restrictScalars k) converges)
  let π := hz.etale.domain
  let q (τ : ℍ) := qParam e τ
  have above : ∀ᶠ τ in atImInfty, π (x (q τ)) = a τ :=
    ((tendsto_qParam e).eventually (eventually_all.2 fun i ↦ (sums (z i)).eval_eq)).mono
      fun τ sum ↦ funext fun i ↦ (sum i).symm.trans ((expands i).eval_qParam τ)
  obtain ⟨A, high : ∀ τ : ℍ, A ≤ τ.im → π (x (q τ)) = a τ ∧ ContinuousAt x (q τ)⟩ :=
    (atImInfty_mem _).1 (above.and ((tendsto_qParam e).eventually continuous))
  let U := {τ : ℍ | A ≤ τ.im}
  have hU : U ∈ atImInfty := (atImInfty_mem _).2 ⟨A, fun _ ↦ id⟩
  have moves : ContinuousOn (x ∘ q) U :=
    fun τ hτ ↦ ((high τ hτ).2.comp (f := q) (by fun_prop)).continuousWithinAt
  obtain ⟨τ₀, mem⟩ := Filter.nonempty_of_mem hU
  obtain ⟨g, ⟨meet, lifts⟩, unique⟩ : ∃! g : C(ℍ, ComplexPoint k B), g τ₀ = x (q τ₀) ∧ π ∘ g = a :=
    (isCoveringMapOn hz).existsUnique_continuousMap_lifts
      ⟨a, continuous_pi fun i ↦ (expands i).mdifferentiable.continuous⟩ (high τ₀ mem).1 off
  have same : EqOn (x ∘ q) g U :=
    (T2Space.isSeparatedMap π).eqOn_of_comp_eqOn π.isLocalHomeomorph.isLocallyInjective
      (isPreconnected_le_im A) moves g.continuous.continuousOn
      (fun τ hτ ↦ (high τ hτ).1.trans (congrFun lifts τ).symm) mem meet.symm
  let v : C(ℍ, ℍ) := ⟨_, (isometry_real_vadd e).continuous⟩
  have closes : g (v τ₀) = x (q τ₀) :=
    calc _ = x (q (v τ₀)) := (same (by simpa [U, v] using mem)).symm
      _ = _ := by simp [q, v, qParam, mul_add, add_div, Complex.exp_add, NeZero.ne e]
  have periodic : g.comp v = g :=
    unique _ ⟨closes, funext₂ fun τ i ↦ congr($lifts _ i).trans ((expands i).vadd_eq τ)⟩
  subst lifts
  have analytic (b) (τ : ℍ) : AnalyticAt ℂ ((· b) ∘ g ∘ ofComplex) τ :=
    (holomorphic_apply hz.etale b).analyticAt_comp
      ⟨g.continuous.continuousAt.comp (mdifferentiableAt_ofComplex τ.im_pos).continuousAt,
        .pi fun i ↦ analyticAt_ofComplex (expands i).mdifferentiable τ⟩
  exact ⟨g, rfl, fun b ↦ (sums b).hasQExpansion
    (fun τ ↦ mdifferentiableAt_iff.2 (analytic b τ).differentiableAt)
    (fun τ ↦ congr($periodic τ b)) (mem_of_superset hU fun τ mem ↦ (have eqStep1 := same mem; congr(($eqStep1) b)))⟩
end

-- New.ModP.Saturation.PencilFibre
section
open Function Set Discrete CatZeroCone ParabolicBundle OnePoint
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace ModP.CenteredFamily
open IsSelfAbsorbing
variable {p : ℕ} [Fact p.Prime] {G : GaussianModel (AlgebraicClosure (ZMod p))} {Γ : Type}
  [Fintype Γ] [AddCommGroup Γ] {f f' : CenteredFamily G.M.Filtration Γ}
variable (f) in
abbrev pencilFibre : CenteredFamily G.M.Filtration (Γ × Γ) := (hnFiltration (primeFieldPoint p) (translates (multiples p (-AddMonoidHom.id Γ)) (leastSaturating f) ((p : ℝ≥0) • restrict f (nsmulAddMonoidHom p)) (leastSaturating f))).fibre (artinSchreierRoot p)
variable [f.IsSelfAbsorbing]
theorem leAlong_zsmul_restrict {m : ℤ} (dvd : (m : ZMod p) = 0) :
    LeAlong (m • ·) f (f.restrict (nsmulAddMonoidHom p)) := by
  obtain ⟨k, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd m p).1 dvd
  exact (leAlong_joinAlong_left.zsmul k).congr (by simp [mul_comm, mul_smul])
theorem pencilFibre_mono [f'.IsSelfAbsorbing] (le : f ≤ f') : pencilFibre f ≤ pencilFibre f' := by
  have carry : f.restrict (nsmulAddMonoidHom p) ≤ f'.restrict (nsmulAddMonoidHom p) :=
    restrict_leAlong_iff.2 (.of_le_left le leAlong_joinAlong_left)
  have fibres : LeAlong _ (pencilFibre f) (pencilFibre f') := fibre_hnFiltration_translates_leAlong (χ := 0)
    le.leastSaturating (carry.smul p) le.leastSaturating (by simp)
  exact fibres.congr (by simp)
theorem pencilFibre_smul :
    pencilFibre ((p : ℝ≥0) • f) = (p : ℝ≥0) • (hnFiltration (primeFieldPoint p) (translates (multiples p (-AddMonoidHom.id Γ)) (leastSaturating f) ((p : ℝ≥0) • restrict f (nsmulAddMonoidHom p)) (leastSaturating f))).fibre ((artinSchreierRoot p) + 1 : (AlgebraicClosure (ZMod p))) := by
  have scaled : leastSaturating ((p : ℝ≥0) • f) = (p : ℝ≥0) • (leastSaturating f) := by
    simpa using leastSaturating_pow_smul (f := f) 1
  have frobenius : (RationalMap.pow (AlgebraicClosure (ZMod p)) (p ^ 1)).HasFibres (primeFieldPoint p) (primeFieldPoint p) id fun _ => p ^ 1 :=
    RationalMap.hasFibres_pow_char (map_pow_primeFieldPoint 1)
  calc pencilFibre ((p : ℝ≥0) • f)
    _ = (hnFiltration (primeFieldPoint p) ((p : ℝ≥0) • (translates (multiples p (-AddMonoidHom.id Γ)) (leastSaturating f) ((p : ℝ≥0) • restrict f (nsmulAddMonoidHom p)) (leastSaturating f)) ·)).fibre (artinSchreierRoot p) := by
      unfold pencilFibre
      congr! with s
      cases s <;> simp [translates, prod, smul_coneAdd, scaled, smul_joinAlong, ← comap_smul]
    _ = (p : ℝ≥0) • (hnFiltration (primeFieldPoint p) (translates (multiples p (-AddMonoidHom.id Γ)) (leastSaturating f) ((p : ℝ≥0) • restrict f (nsmulAddMonoidHom p)) (leastSaturating f))).fibre ((artinSchreierRoot p) ^ p : (AlgebraicClosure (ZMod p))) := by
      simpa [RationalMap.pow_apply] using! fibre_hnFiltration_pullback (translates (multiples p (-AddMonoidHom.id Γ)) (leastSaturating f) ((p : ℝ≥0) • restrict f (nsmulAddMonoidHom p)) (leastSaturating f)) (.some (artinSchreierRoot p)) frobenius
    _ = _ := by rw [artinSchreierRoot_pow]
set_option maxHeartbeats 850000 in
theorem pencilFibre_smul_leAlong : LeAlong (shearHom (AddMonoidHom.id Γ)) (pencilFibre ((p : ℝ≥0) • f)) ((p : ℝ≥0) • pencilFibre f) := by
  let e : OnePoint (ZMod p) ≃ OnePoint (ZMod p) := (Equiv.addRight 1).optionCongr
  have nodes : ∀ s, ((primeFieldPoint p) s).map (1 * · + 1) = (primeFieldPoint p) (e s) :=
    OnePoint.rec rfl fun s => congrArg OnePoint.some (by simp [-ZMod.castHom_apply])
  have moved : pencilFibre ((p : ℝ≥0) • f) = (p : ℝ≥0) • (hnFiltration (primeFieldPoint p) ((translates (multiples p (-AddMonoidHom.id Γ)) (leastSaturating f) ((p : ℝ≥0) • restrict f (nsmulAddMonoidHom p)) (leastSaturating f)) <| e ·)).fibre (artinSchreierRoot p) := by
    rw [pencilFibre_smul, fibre_hnFiltration_comp_equiv _ _ one_ne_zero 1 e nodes, one_mul]
  let κ := multiples p (-.id Γ)
  have carry (s : ZMod p) : (ModP.CenteredFamily.comap (ModP.CenteredFamily.prod (leastSaturating f) ((p : ℝ≥0) • restrict f (nsmulAddMonoidHom p))) _ (ModP.CenteredFamily.isBalanced_shear (κ (s + 1)))) = (ModP.CenteredFamily.comap (ModP.CenteredFamily.prod (leastSaturating f) ((p : ℝ≥0) • restrict f (nsmulAddMonoidHom p))) _ (ModP.CenteredFamily.isBalanced_shear (⇑(κ s - .id Γ)))) := by
    let m : ℤ := s.val + 1 - (s + 1).val
    have absorbs : LeAlong (m • ·) (leastSaturating f) ((p : ℝ≥0) • restrict f (nsmulAddMonoidHom p)) :=
      .of_le_left leastSaturating_le ((leAlong_zsmul_restrict (m := m) (f := f) (by simp [m])).smul p)
    refine (absorbs.congr fun B => ?_).shear_eq
    show m • B = (s + 1).val • -B - (s.val • -B - B)
    module
  let n' := translates (κ · - .id Γ) (leastSaturating f) ((p : ℝ≥0) • restrict f (nsmulAddMonoidHom p)) (leastSaturating f)
  have weights : ((translates (multiples p (-AddMonoidHom.id Γ)) (leastSaturating f) ((p : ℝ≥0) • restrict f (nsmulAddMonoidHom p)) (leastSaturating f)) <| e ·) = n' := funext (OnePoint.rec rfl carry)
  have back (s B) : (κ s - .id Γ) B + B = κ s B := sub_add_cancel ..
  have fibres : LeAlong (shearHom (AddMonoidHom.id Γ)) ((hnFiltration (primeFieldPoint p) n').fibre (artinSchreierRoot p)) (pencilFibre f) :=
    fibre_hnFiltration_translates_leAlong (π := .id Γ) (χ := .id Γ) (g := .id Γ) (ν := primeFieldPoint p) (s := artinSchreierRoot p) le_self le_self le_self back
  rw [moved, weights]
  exact fibres.smul p
set_option maxHeartbeats 450000 in
private theorem saturates_multiples_carry (m : ZMod p → ℤ) (zero : ∀ i, (m i : ZMod p) = 0)
    (ψ : ZMod p → Γ →+ Γ) (value : ∀ i y, m i • y = ψ i y) :
    Saturates (primeFieldPoint p) ψ f ((p : ℝ≥0) • f.restrict (nsmulAddMonoidHom p)) := by
  have visits (i) : LeAlong (ψ i) f (f.restrict (nsmulAddMonoidHom p)) :=
    (leAlong_zsmul_restrict (f := f) (zero i)).congr (value i)
  have h := Saturates.of_leAlong (ν := primeFieldPoint p) (φ := ψ) (f := f)
    (w := f.restrict (nsmulAddMonoidHom p)) visits
  rw [ZMod.card] at h
  exact h

set_option maxHeartbeats 500000 in
private theorem pencil_vertical (i : ZMod p) :
    Saturates (primeFieldPoint p) (fun j => multiples p (.fst Γ Γ) i + multiples p (.snd Γ Γ) j)
      f (prod 0 (leastSaturating f)) :=
  (saturates_leastSaturating (f := f)).mono_right (g := .snd Γ Γ) (χ := multiples p (.fst Γ Γ) i)
    (le_self (x := leastSaturating f)).prod_snd fun _ _ => add_comm ..

set_option maxHeartbeats 720000 in
private theorem pencil_sloped (s j : ZMod p) :
    Saturates (primeFieldPoint p)
      (fun i => multiples p (.fst Γ Γ) i + multiples p (.snd Γ Γ) (j - s * i)) f
      ((translates (multiples p (-AddMonoidHom.id Γ)) (leastSaturating f)
       ((p : ℝ≥0) • restrict f (nsmulAddMonoidHom p)) (leastSaturating f)) s) := by






    let m (i : ZMod p) : ℤ := (j - s * i).val - (j.val - s.val * i.val)
    have absorbed : Saturates (primeFieldPoint p) (m · • .id Γ) f ((p : ℝ≥0) • restrict f (nsmulAddMonoidHom p)) := by
      exact saturates_multiples_carry (f := f) m (by simp [m]) _ (by simp)

    have both : Saturates (primeFieldPoint p) (fun i => (multiples p (.id Γ) i).coprod (m i • .id Γ)) f (prod (leastSaturating f) ((p : ℝ≥0) • restrict f (nsmulAddMonoidHom p))) :=
      saturates_leastSaturating.prod absorbed
    let κ := multiples p (-.id Γ) s
    have sheared : LeAlong (shearHom κ) (prod (leastSaturating f) ((p : ℝ≥0) • restrict f (nsmulAddMonoidHom p))) ((translates (multiples p (-AddMonoidHom.id Γ)) (leastSaturating f) ((p : ℝ≥0) • restrict f (nsmulAddMonoidHom p)) (leastSaturating f)) s) := le_self.comap_right (isBalanced_shear κ)
    refine both.mono_right (g := shearHom κ) (χ := j.val • .snd Γ Γ) sheared fun i (A, B) => ?_
    show i.val • (A + s.val • -B) + m i • B + j.val • B = i.val • A + (j - s * i).val • B
    module
set_option maxHeartbeats 450000 in
theorem saturates_pencilFibre :
    Saturates (artinSchreierPoint p) (fun v => multiples p (.fst Γ Γ) v.1 + multiples p (.snd Γ Γ) v.2) f (pencilFibre f) := by
  exact .fibre_hnFiltration (OnePoint.rec (pencil_vertical (f := f)) (pencil_sloped (f := f)))
theorem smul_leastSaturating_le_im : (p : ℝ≥0) • (leastSaturating f) ≤ (pencilFibre f).im := by
  set r := (pencilFibre f).im
  have plane : Saturates (artinSchreierPoint p) (multiples p (.id Γ) ∘ Prod.fst) f r :=
    saturates_pencilFibre.mono_right (g := .inl Γ Γ) leAlong_joinAlong_left 0
      (by simp [-ZMod.natCast_val])
  let w := (p : ℝ≥0)⁻¹ • r
  have r_eq : (p : ℝ≥0) • w = r := by simp [w, NeZero.ne p]
  obtain ⟨_, cover⟩ := exists_hasFibres_artinSchreierPoint (p := p)
  have line : Saturates (primeFieldPoint p) (multiples p (.id Γ)) f w :=
    (saturates_iff_of_hasFibres cover).1 (by simpa [r_eq] using plane)
  have least : (leastSaturating f) ≤ w := line.leastSaturating_le
  rw [← r_eq]
  exact least.smul p
theorem ker_pencilFibre_le : (pencilFibre f).ker ≤ (ConeAdd.coneAdd (leastSaturating f) ((p : ℝ≥0) • ((p : ℝ≥0) • restrict f (nsmulAddMonoidHom p)))) := by
  have image : (Fintype.card (ZMod p) : ℝ≥0) • (leastSaturating f) ≤ (pencilFibre f).im := by
    simpa using smul_leastSaturating_le_im
  simpa using ker_le_iff_le_im.2 image
set_option maxHeartbeats 400000 in
private theorem pencil_reverse {x : CenteredFamily G.M.Filtration Γ} [x.IsSelfAbsorbing]
    (negative : Saturates (primeFieldPoint p) (multiples p (-.id Γ)) x x) :
    Saturates (primeFieldPoint p) (multiples p (.id Γ)) x x := by
  have hneg : LeAlong (-AddMonoidHom.id Γ) x x :=
    (le_self (x := x)).neg.congr (by simp)
  refine negative.mono_right (g := -AddMonoidHom.id Γ) hneg 0 ?_
  simp

set_option maxHeartbeats 850000 in
theorem leastSaturating_idem (killed : f.restrict (nsmulAddMonoidHom p) = 0) :
    leastSaturating (leastSaturating f) = (leastSaturating f) := by
  have negative : Saturates (primeFieldPoint p) (multiples p (-.id Γ)) (leastSaturating f) (leastSaturating f) := by
    have hl := smul_leastSaturating_le_im (f := f)
    unfold pencilFibre at hl
    rw [killed, smul_zero] at hl
    refine Saturates.of_le_im (s := artinSchreierRoot p) ?_
    rw [ZMod.card]
    exact hl
  have self := pencil_reverse negative
  exact eq_of_le_of_ge self.leastSaturating_le le_leastSaturating
end ModP.CenteredFamily
end
end

-- New.ModP.SpectralMeasure.Defs
section
open Function Topology Discrete CatZeroCone MetricLattice CompleteMetricLattice
  MeasureTheory
open Filter hiding map_inf map_sup map_bot map_top
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace ModP
namespace Indicator
variable {X : Type*} [CatZeroCone X] [EntropyCone X] {p : ℕ} [Fact p.Prime]
  {n k : ℕ} {e : Indicator X (ZMod (p ^ n))}
theorem restrict_pow_eq_bot (le : n ≤ k) : (ModP.Indicator.restrict e (nsmulAddMonoidHom (p ^ k))) = ⊥ :=
  restrict_eq_bot fun _ => by simp [ZMod.natCast_pow_eq_zero_of_le p le]
open CenteredFamily in
theorem preimage_bot_pow (le : k ≤ n) :
    (preimage ⊥ ((nsmulAddMonoidHom (p ^ k))) : Indicator X (ZMod (p ^ n))) = restrict ⊤ (reductionHom le) := by
  have onto := isBalanced_reduction (p := p) le
  apply Indicator.ext
  calc _ = comap (map 1 _ onto) _ onto := kernel_eq_comap_map onto (exact_nsmul_reductionHom le)
    _ = _ := by rw [one_map, ← restrict_eq_comap]; rfl
end Indicator
open Indicator
theorem DigitProfile.antitone_superlevel (a : DigitProfile) (θ : ℝ≥0) :
    Antitone fun i => (a i).superlevel θ :=
  fun _ _ le => Profile.superlevel_mono (a.antitone le) le_rfl
variable {p : ℕ} [Fact p.Prime]
variable (p) in
abbrev periodMeasure (𝔥 : ℝ≥0) : MeasureTheory.Measure ℝ :=
  Real.mulHaar.restrict (.Ioc (1 / 𝔥) (p / 𝔥))
instance {𝔥 : ℝ≥0} : MeasureTheory.IsFiniteMeasure (periodMeasure p 𝔥) := by
  obtain rfl | pos := eq_zero_or_pos 𝔥
  · exact ⟨by simp⟩
  · exact Real.isFiniteMeasure_mulHaar_restrict_Ioc (by simpa) _
structure SpectralMeasure (W : GaussianModel (AlgebraicClosure (ZMod p))) (𝔥 : ℝ≥0) where
  part (n : ℕ) :
    BoundedLatticeHom {U : Set ℝ // MeasurableSet U} (Indicator W.M.Filtration (ZMod (p ^ n)))
  val_part n U : val (part n U) = n * (periodMeasure p 𝔥).real U
  restrict_part_le {k n} (le : k ≤ n) U : (part k U).restrict (reductionHom le) ≤ part n U
  step_leastSaturating {n θ} {Y : Indicator W.M.Filtration (ZMod (p ^ n))} (pos : 0 < θ)
    (killed : (ModP.Indicator.restrict Y (nsmulAddMonoidHom p)) = ⊥) : Y.family.leastSaturating.step θ =
      part n ⟨{μ | θ ≤ 𝔥 * μ}, by measurability⟩ ⊓ Y
namespace SpectralMeasure
variable {W : GaussianModel (AlgebraicClosure (ZMod p))} {𝔥 : ℝ≥0} (S : SpectralMeasure W 𝔥) {i j k n : ℕ}
  {U U' : ℕ → {U : Set ℝ // MeasurableSet U}} {V : {U : Set ℝ // MeasurableSet U}}
theorem kernel_part (le : k ≤ n) (U) :
    (S.part n U).kernel ((nsmulAddMonoidHom (p ^ k))) = (S.part k U).restrict (reductionHom le) := by
  let e (V) := (S.part k V).restrict (reductionHom le)
  have torsion : preimage ⊥ ((nsmulAddMonoidHom (p ^ k))) = e U ⊔ e Uᶜ := by
    rw [← restrict_sup, ← map_sup, sup_compl_eq_top, map_top, preimage_bot_pow le]
  have disjoint : Disjoint (e Uᶜ) (S.part n U) :=
    (disjoint_compl_left.map (S.part n)).mono_left (S.restrict_part_le le Uᶜ)
  rw [Indicator.kernel, torsion, inf_comm, sup_inf_assoc_of_le _ (S.restrict_part_le le U),
    disjoint.eq_bot, sup_bot_eq]
theorem val_kernel_part (le : k ≤ n) (U) : val ((S.part n U).kernel ((nsmulAddMonoidHom (p ^ k)))) = k * (MeasureTheory.Measure.real (periodMeasure p 𝔥)) U := by
  rw [S.kernel_part le, val_restrict (isBalanced_reduction le), S.val_part]
theorem restrict_part_pow (le : j + k ≤ n) (U) :
    (ModP.Indicator.restrict ((S.part n U).kernel ((nsmulAddMonoidHom (p ^ (j + k))))) (nsmulAddMonoidHom (p ^ j))) = (S.part n U).kernel ((nsmulAddMonoidHom (p ^ k))) := by
  set e := (S.part n U).kernel ((nsmulAddMonoidHom (p ^ (j + k))))
  have killed : (ModP.Indicator.restrict (ModP.Indicator.restrict e (nsmulAddMonoidHom (p ^ j))) (nsmulAddMonoidHom (p ^ k))) = ⊥ := by
    rw [restrict_nsmul_restrict_nsmul, ← pow_add, restrict_kernel]
  have small : val (e.kernel ((nsmulAddMonoidHom (p ^ j)))) ≤ j * (MeasureTheory.Measure.real (periodMeasure p 𝔥)) U :=
    (val_mono (inf_le_inf_right _ inf_le_left)).trans_eq (S.val_kernel_part (by omega) U)
  have nullity : (j + k : ℕ) * (MeasureTheory.Measure.real (periodMeasure p 𝔥)) U ≤ j * (MeasureTheory.Measure.real (periodMeasure p 𝔥)) U + val ((ModP.Indicator.restrict e (nsmulAddMonoidHom (p ^ j)))) := by
    grw [← small, val_kernel_add, S.val_kernel_part le]
  exact eq_of_le_of_val_le (le_kernel_iff.2 ⟨(restrict_nsmul_le _).trans inf_le_left, killed⟩)
    (by simpa [S.val_kernel_part (le_add_self.trans le), add_mul] using nullity)
variable (n U) in
def digitPart : Indicator W.M.Filtration (ZMod (p ^ n)) :=
  ⨅ i, (S.part n (U i)).preimage ((nsmulAddMonoidHom (p ^ i)))
theorem le_digitPart_iff {e} : e ≤ S.digitPart n U ↔ ∀ i : ℕ, (ModP.Indicator.restrict e (nsmulAddMonoidHom (p ^ i))) ≤ S.part n (U i) := by
  simp only [digitPart, le_iInf_iff, (gc_restrict_preimage _ _).le_iff_le]
theorem restrict_digitPart_le (le : U i ≤ V) : (ModP.Indicator.restrict (S.digitPart n U) (nsmulAddMonoidHom (p ^ i))) ≤ S.part n V :=
  (S.le_digitPart_iff.1 le_rfl i).trans (OrderHomClass.mono _ le)
theorem digitPart_le_part (le : U 0 ≤ V) : S.digitPart n U ≤ S.part n V := by
  simpa using S.restrict_digitPart_le (n := n) le
theorem le_digitPart_iff_of_killed {e} (killed : (ModP.Indicator.restrict e (nsmulAddMonoidHom (p ^ k))) = ⊥) :
    e ≤ S.digitPart n U ↔ ∀ i < k, (ModP.Indicator.restrict e (nsmulAddMonoidHom (p ^ i))) ≤ S.part n (U i) := by
  refine S.le_digitPart_iff.trans ⟨fun le i _ => le i, fun low i => ?_⟩
  obtain lt | ⟨l, rfl⟩ := (lt_or_ge i k).imp_right exists_add_of_le
  · exact low i lt
  ·
    grw [pow_add, ← restrict_nsmul_restrict_nsmul, restrict_nsmul_le, killed, bot_le]
theorem digitPart_inf : S.digitPart n (U ⊓ U') = S.digitPart n U ⊓ S.digitPart n U' :=
  eq_of_forall_le_iff fun e => by
    simp only [le_inf_iff, le_digitPart_iff, Pi.inf_apply, map_inf, forall_and]
variable (n) in
theorem val_digitPart (anti : Antitone U) :
    val (S.digitPart n U) = ∑ i ∈ .range n, (MeasureTheory.Measure.real (periodMeasure p 𝔥)) (U i) := by
  set L := S.digitPart n U
  let v (k : ℕ) := val ((ModP.Indicator.restrict L (nsmulAddMonoidHom (p ^ k))))
  have step (k) (lt : k < n) : v k = (MeasureTheory.Measure.real (periodMeasure p 𝔥)) (U k) + v (k + 1) := by
    let e := S.part n (U k)
    have torsion : e.kernel ((nsmulAddMonoidHom (p ^ (k + 1)))) ≤ L :=
      (S.le_digitPart_iff_of_killed restrict_kernel).2 fun i lt => by
        grw [restrict_nsmul_le, Indicator.kernel, inf_le_left, ← anti (by omega : i ≤ k)]
    have lower : e.kernel ((nsmulAddMonoidHom (p ^ 1))) ≤ (ModP.Indicator.restrict L (nsmulAddMonoidHom (p ^ k))) :=
      (S.restrict_part_pow lt _).ge.trans (restrict_mono torsion)
    have kernel : ((ModP.Indicator.restrict L (nsmulAddMonoidHom (p ^ k)))).kernel ((nsmulAddMonoidHom (p ^ 1))) = e.kernel ((nsmulAddMonoidHom (p ^ 1))) :=
      (inf_le_inf_right _ (S.restrict_digitPart_le le_rfl)).antisymm (le_inf lower inf_le_right)
    calc _ = val (e.kernel ((nsmulAddMonoidHom (p ^ 1)))) + val ((ModP.Indicator.restrict (ModP.Indicator.restrict L (nsmulAddMonoidHom (p ^ k))) (nsmulAddMonoidHom (p ^ 1)))) := by rw [← kernel, val_kernel_add]
      _ = _ := by
        rw [S.val_kernel_part (by omega), restrict_nsmul_restrict_nsmul, ← pow_add]
        simp [v]
  calc val L = v 0 - v n := by simp [v, restrict_pow_eq_bot, val_bot]
    _ = ∑ k ∈ .range n, (v k - v (k + 1)) := (Finset.sum_range_sub' v n).symm
    _ = _ := Finset.sum_congr rfl fun k mem => by simp [step k (Finset.mem_range.1 mem)]
variable (n)
theorem exists_step_eq_digitPart (a : DigitProfile) :
    ∃ (x : CenteredFamily W.M.Filtration (ZMod (p ^ n))) (_ : x.IsSelfAbsorbing),
      x.step = fun θ => S.digitPart n fun i => (a i).superlevel θ := by
  let Z (θ) := S.digitPart n fun i => (a i).superlevel θ
  have anti : Antitone Z := fun _ _ le =>
    S.le_digitPart_iff.2 fun i => S.restrict_digitPart_le (Profile.superlevel_mono le_rfl le)
  have left (θ) : Tendsto Z (𝓝[<] θ) (𝓝 (Z θ)) := by
    simp only [anti.tendsto_iff_val, Z, comp_def, S.val_digitPart n (a.antitone_superlevel _)]
    exact tendsto_finsetSum _ fun i _ => (a i).tendsto_measureReal_superlevel _ θ
  have top : Z 0 = ⊤ := top_unique (S.le_digitPart_iff.2 (by simp [Profile.superlevel_eq_top]))
  obtain ⟨ϱ, le⟩ := (a 0).exists_upper_bound
  have empty : (a 0).superlevel (ϱ + 1) = ⊥ :=
    Profile.superlevel_eq_bot fun μ => (le μ).trans_lt (by simp)
  have zero : Z (ϱ + 1) = ⊥ := bot_unique ((S.digitPart_le_part empty.le).trans_eq (map_bot _))
  exact CenteredFamily.exists_step_eq anti left top zero
def filtration (a : DigitProfile) :
    CenteredFamily W.M.Filtration (ZMod (p ^ n)) := (S.exists_step_eq_digitPart n a).choose
instance isSelfAbsorbing_filtration (a : DigitProfile) : (S.filtration n a).IsSelfAbsorbing := by
  unfold filtration
  exact (S.exists_step_eq_digitPart n a).choose_spec.1
theorem step_filtration (a : DigitProfile) (θ) :
    (S.filtration n a).step θ = S.digitPart n fun i => (a i).superlevel θ := by
  unfold filtration
  exact congrFun (S.exists_step_eq_digitPart n a).choose_spec.2 θ
variable {σ : Type} [Fintype σ] (A : σ → DigitProfile)
def piFiltration : CenteredFamily W.M.Filtration (σ → ZMod (p ^ n)) :=
  coneSum .univ fun α => (S.filtration n (A α)).comap _ (isBalanced_eval α)
theorem piFiltration_eq_coneSum {E : SampleSpace → σ → ZMod (p ^ n)} (hE : Uniform E) :
    S.piFiltration n A E = coneSum Finset.univ fun α => S.filtration n (A α) (E · α) := by
  simp [piFiltration, CenteredFamily.coneSum_apply, hE, comp_def]
end SpectralMeasure
end ModP
end
end

-- New.ModP.SpectralMeasure.Orbit.Splitting
section
open Set Filter RankModule CatZeroCone ParabolicBundle OnePoint
open scoped NNReal RealInnerProductSpace
variable {p : ℕ} [Fact p.Prime] {M : RankModule (AlgebraicClosure (ZMod p))}
theorem ParabolicBundle.fibre_hnFiltration_triple_coneAdd {X : Type*} [CatZeroCone X]
    [WeightCone (AlgebraicClosure (ZMod p)) M X] {ν : Fin 3 ↪ OnePoint (AlgebraicClosure (ZMod p))} {x y z m n : X} {s}
    (splits : ∀ v, Splits m n (![x, y, z] v))
    (tight : ⟪(hnFiltration ν ![x, y, z]).fibre s, (ConeAdd.coneAdd m n)⟫ = ∑ v, ⟪![x, y, z] v, (ConeAdd.coneAdd m n)⟫) :
    (hnFiltration ν ![(ConeAdd.coneAdd x n), y, z]).fibre s = (ConeAdd.coneAdd ((hnFiltration ν ![x, y, z]).fibre s) n) := by
  set w := ![x, y, z]
  set f := (hnFiltration ν w).fibre s
  have less := calc ∑ v, ⟪w v, m⟫ + ⟪f, n⟫
    _ ≤ ⟪f, (ConeAdd.coneAdd m n)⟫ := by grw [sum_inner_le_inner_fibre_hnFiltration, inner_add_inner_le]
    _ = ∑ v, ⟪w v, m⟫ + ∑ v, ⟪w v, n⟫ := by simp only [tight, splits, Finset.sum_add_distrib]
  have data : ![(ConeAdd.coneAdd x n), y, z] = fun v => (ConeAdd.coneAdd (w v) ((![1, 0, 0] v : ℝ≥0) • n)) := by
    simp [w, funext_iff, Fin.forall_fin_succ]
  simp [data, f, fibre_hnFiltration_coneAdd_smul_of_inner_le _ _ (le_of_add_le_add_left less),
    Fin.sum_univ_three]
theorem ParabolicBundle.hnFiltration_triple_zero {X : Type*} [CatZeroCone X] [WeightCone (AlgebraicClosure (ZMod p)) M X]
    (ν : Fin 3 ↪ OnePoint (AlgebraicClosure (ZMod p))) (x z : X) : hnFiltration ν ![x, 0, z] = .const ((ConeAdd.coneAdd x z)) := by
  convert hnFiltration_smul_coneAdd_smul ν ![1, 0, 0] ![0, 0, 1] x z using 2 <;>
    simp [funext_iff, Fin.forall_fin_succ, Fin.sum_univ_three]
theorem OnePoint.eventually_eq_units : ∀ᶠ s : OnePoint (AlgebraicClosure (ZMod p)) in cofinite, ∃ t : (AlgebraicClosure (ZMod p))ˣ, s = (t : (AlgebraicClosure (ZMod p))) := by
  filter_upwards
    [eventually_cofinite_ne OnePoint.infty, eventually_cofinite_ne ((0 : (AlgebraicClosure (ZMod p))) : OnePoint (AlgebraicClosure (ZMod p)))]
    with s ne_infty ne
  obtain ⟨s, rfl⟩ := OnePoint.ne_infty_iff_exists.1 ne_infty
  exact ⟨.mk0 s (by grind), rfl⟩
namespace RealFiltration.Splitting
open LimitBundleFiltration
variable {ν : Fin 3 ↪ OnePoint (AlgebraicClosure (ZMod p))} {n n' : Splitting (M.Sub Unit)} {x y y' : M.Filtration}
theorem sum_inner_of_splits (h : n.Splits x) : ∑ v, ⟪![n.down, y, n.up] v, x⟫ = ⟪x, y⟫ := by
  simp [Fin.sum_univ_three, inner_comm _ x, h.inner_eq_neg n.isOpposite]
section Triple
variable (ν n y) in
theorem norm_sq_add_degree_le : ‖(hnFiltration ν ![n.down, y, n.up])‖ ^ 2 + ((hnFiltration ν ![n.down, y, n.up])).degree ≤ localParabolicDegree (ν 0) n.down (hnFiltration ν ![n.down, y, n.up]) +
    localParabolicDegree (ν 1) y (hnFiltration ν ![n.down, y, n.up]) + localParabolicDegree (ν 2) n.up (hnFiltration ν ![n.down, y, n.up]) := by
  simpa [parabolicDegree, Fin.sum_univ_three, le_sub_iff_add_le] using
    (isGradientOn_hnFiltration ν ![n.down, y, n.up]).norm_sq_le
theorem norm_sq_le_localParabolicDegree_triple : ‖(hnFiltration ν ![n.down, y, n.up])‖ ^ 2 ≤ localParabolicDegree (ν 1) y (hnFiltration ν ![n.down, y, n.up]) := by
  have ends : localParabolicDegree (ν 0) n.down (hnFiltration ν ![n.down, y, n.up]) + localParabolicDegree (ν 2) n.up (hnFiltration ν ![n.down, y, n.up]) ≤
      ((hnFiltration ν ![n.down, y, n.up])).degree := by
    simpa [parabolicDegree, Fin.sum_univ_three, localParabolicDegree_zero_left,
      hnFiltration_triple_zero, show (ConeAdd.coneAdd n.down n.up) = 0 from n.isOpposite.symm,
      LimitBundleFiltration.const_zero] using
      parabolicDegree_le_inner_hnFiltration ν ![n.down, 0, n.up] (isGradientOn_hnFiltration ..).mem
  linarith [norm_sq_add_degree_le ν n y]
theorem degreeLE_add_localParabolicDegree (fixed : ((hnFiltration ν ![n.down, y, n.up])).fibre (ν 1) = y) :
    ((hnFiltration ν ![n.down, y, n.up])).DegreeLE (localParabolicDegree (ν 0) n.down (hnFiltration ν ![n.down, y, n.up]) + localParabolicDegree (ν 2) n.up (hnFiltration ν ![n.down, y, n.up])) := by
  have middle : localParabolicDegree (ν 1) y (hnFiltration ν ![n.down, y, n.up]) ≤ ‖(hnFiltration ν ![n.down, y, n.up])‖ ^ 2 := by
    grw [localParabolicDegree_le_norm_mul_norm, ← norm_fibre_hnFiltration _ _ (ν 1), fixed, sq]
  exact (isGradientOn_hnFiltration ..).mem.degreeLE.mono (by linarith [norm_sq_add_degree_le ν n y])
theorem le_localParabolicDegree_triple (fixed : ((hnFiltration ν ![n.down, y, n.up])).fibre (ν 1) = y) (hx : n.Splits x) :
    ⟪(ConeAdd.coneAdd x n.up), y⟫ - ⟪n.up, y⟫ ≤ localParabolicDegree (ν 0) x (hnFiltration ν ![n.down, y, n.up]) := by
  have first : -⟪n.up, y⟫ ≤ localParabolicDegree (ν 0) n.down (hnFiltration ν ![n.down, y, n.up]) := by
    have seen : ⟪(hnFiltration ν ![n.down, y, n.up]), .const n.up⟫ ≤ ⟪n.up, y⟫ := by
      grw [inner_const_le_inner_fibre _ (ν 1), fixed, CatZeroCone.inner_comm]
    have finite : ((hnFiltration ν ![n.down, y, n.up])).HasFiniteDegree := (isGradientOn_hnFiltration ..).mem
    linarith [finite.localParabolicDegree_le (ν 2) n.up,
      (degreeLE_add_localParabolicDegree fixed).degree_le]
  have graded : n.Splits ((ConeAdd.coneAdd x n.up)) := hx.coneAdd n.isOpposite (splits_left ..)
  have split : ⟪(ConeAdd.coneAdd x n.up), y⟫ ≤ ⟪(hnFiltration ν ![n.down, y, n.up]), .const ((ConeAdd.coneAdd x n.up))⟫ :=
    (sum_inner_of_splits graded).ge.trans (sum_inner_le_inner_hnFiltration ..)
  calc _ ≤ localParabolicDegree (ν 0) n.down (hnFiltration ν ![n.down, y, n.up]) + ⟪(hnFiltration ν ![n.down, y, n.up]), .const ((ConeAdd.coneAdd x n.up))⟫ := by linarith
    _ ≤ localParabolicDegree (ν 0) ((ConeAdd.coneAdd n.down ((ConeAdd.coneAdd x n.up)))) (hnFiltration ν ![n.down, y, n.up]) := localParabolicDegree_add_inner_le ..
    _ = localParabolicDegree (ν 0) x (hnFiltration ν ![n.down, y, n.up]) := by
      rw [coneAdd_comm n.down, hx.coneAdd_coneAdd_eq_self n.isOpposite]
end Triple
variable (n y) in
noncomputable abbrev orbitHNFiltration : LimitBundleFiltration M.Filtration :=
  hnFiltration (zeroOneInfty (AlgebraicClosure (ZMod p))) ![n.down, y, n.up]
variable (n) in
noncomputable def orbitMap (t : (AlgebraicClosure (ZMod p))ˣ) (y : M.Filtration) : M.Filtration :=
  (n.orbitHNFiltration y).fibre (t : (AlgebraicClosure (ZMod p)))
variable (n y) in
def HasOrbit : Prop := n.orbitMap 1 y = y
theorem norm_orbitHNFiltration_le : ‖n.orbitHNFiltration y‖ ≤ ‖y‖ := by
  have between : ‖n.orbitHNFiltration y‖ ^ 2 ≤ ‖y‖ * ‖n.orbitHNFiltration y‖ :=
    norm_sq_le_localParabolicDegree_triple.trans (localParabolicDegree_le_norm_mul_norm ..)
  nlinarith [CatZeroCone.norm_nonneg y]
theorem hasOrbit_of_norm_sq_le (le : ‖y‖ ^ 2 ≤ ‖n.orbitMap 1 y‖ ^ 2) : n.HasOrbit y :=
  fibre_eq_of_le_localParabolicDegree norm_orbitHNFiltration_le <|
    calc ‖y‖ ^ 2
      _ ≤ ‖n.orbitHNFiltration y‖ ^ 2 := by rwa [orbitMap, norm_fibre_hnFiltration] at le
      _ ≤ _ := norm_sq_le_localParabolicDegree_triple
theorem orbitMap_eq_of_splits (h : n.Splits y) (t : (AlgebraicClosure (ZMod p))ˣ) : n.orbitMap t y = y := by
  have constant : n.orbitHNFiltration y = .const y :=
    hnFiltration_eq_const _ norm_orbitHNFiltration_le (by rw [sum_inner_of_splits h, inner_self])
  rw [orbitMap, constant, fibre_const]
theorem splits_of_forall_orbitMap_eq (fixed : ∀ t, n.orbitMap t y = y) : n.Splits y := by
  have constant : n.orbitHNFiltration y = .const y := by
    refine (hnFiltration_eq_of_eventually ?_).trans (hnFiltration_punit (.punit ∞) fun _ => y)
    filter_upwards [eventually_eq_units] with _ ⟨t, eq⟩
    rw [eq, ← orbitMap, fixed, hnFiltration_punit, fibre_const]
  have ends : 0 ≤ ⟪y, n.down⟫ + ⟪y, n.up⟫ := by
    simpa [constant, localParabolicDegree_const, inner_comm _ y] using
      (degreeLE_add_localParabolicDegree (ν := zeroOneInfty (AlgebraicClosure (ZMod p))) (fixed 1)).nonneg
  exact n.isOpposite.splits_of_nonneg (by linarith)
theorem HasOrbit.inner_sub_inner_le_localParabolicDegree [DecidableEq (AlgebraicClosure (ZMod p))] (h : n'.HasOrbit y')
    (γ : GL (Fin 2) (AlgebraicClosure (ZMod p)))
    (same : ∀ s t : (AlgebraicClosure (ZMod p))ˣ, γ • ((s : (AlgebraicClosure (ZMod p))) : OnePoint (AlgebraicClosure (ZMod p))) = (t : (AlgebraicClosure (ZMod p))) → n'.orbitMap s y' = n.orbitMap t y)
    (hx : n'.Splits x) :
    ⟪(ConeAdd.coneAdd x n'.up), y'⟫ - ⟪n'.up, y'⟫ ≤
      localParabolicDegree (γ • ((0 : (AlgebraicClosure (ZMod p))) : OnePoint (AlgebraicClosure (ZMod p)))) x (n.orbitHNFiltration y) := by
  let ν := (zeroOneInfty (AlgebraicClosure (ZMod p))).trans (MulAction.toPerm γ : Equiv.Perm (OnePoint (AlgebraicClosure (ZMod p)))).toEmbedding
  let z := ![n'.down, y', n'.up]
  have moved (s : (AlgebraicClosure (ZMod p))ˣ) : n'.orbitMap s y' = (hnFiltration ν z).fibre (γ • ((s : (AlgebraicClosure (ZMod p))) : OnePoint (AlgebraicClosure (ZMod p)))) :=
    fibre_hnFiltration_mobius ν z _ γ fun _ => rfl
  have bundle : n.orbitHNFiltration y = hnFiltration ν z := by
    refine hnFiltration_eq_of_eventually ?_
    filter_upwards [eventually_eq_units,
      (MulAction.injective γ⁻¹).tendsto_cofinite.eventually eventually_eq_units]
    rintro _ ⟨t, rfl⟩ ⟨s, eq⟩
    have image : γ • ((s : (AlgebraicClosure (ZMod p))) : OnePoint (AlgebraicClosure (ZMod p))) = (t : (AlgebraicClosure (ZMod p))) := (inv_smul_eq_iff.1 eq).symm
    calc _ = n'.orbitMap s y' := (same s t image).symm
      _ = _ := by rw [moved, image]
  have fixed : (hnFiltration ν z).fibre (ν 1) = y' := (moved 1).symm.trans h
  rw [bundle]
  exact le_localParabolicDegree_triple (ν := ν) (n := n') (y := y') (x := x) fixed hx
noncomputable instance : MulAction ℝ≥0 (Splitting (M.Sub Unit)) where
  smul c n := ⟨c • n.up, c • n.down, n.isOpposite.smul c⟩
  one_smul _ := Splitting.ext (one_smul ..) (one_smul ..)
  mul_smul _ _ _ := Splitting.ext (mul_smul ..) (mul_smul ..)
@[simp] theorem smul_up (c : ℝ≥0) : (c • n).up = c • n.up := rfl
@[simp] theorem smul_down (c : ℝ≥0) : (c • n).down = c • n.down := rfl
theorem orbitMap_shift (t : (AlgebraicClosure (ZMod p))ˣ) (b c : ℝ) :
    (n.shift c).orbitMap t (y.shift b) = (n.orbitMap t y).shift b := by
  have weights : ![(n.shift c).down, y.shift b, (n.shift c).up] =
      fun v => (![n.down, y, n.up] v).shift (![-c, b, c] v) :=
    funext fun | 0 | 1 | 2 => rfl
  rw [orbitMap, orbitHNFiltration, weights, fibre_hnFiltration_shift]
  simp [orbitMap, Fin.sum_univ_three]
namespace HasOrbit
variable (h : n.HasOrbit y)
include h
theorem coneAdd_of_commute (h' : n'.HasOrbit y) (splits_up : n.Splits n'.up)
    (splits_down : n.Splits n'.down) {N : Splitting (M.Sub Unit)}
    (up : N.up = (ConeAdd.coneAdd n.up n'.up)) (down : N.down = (ConeAdd.coneAdd n.down n'.down)) : N.HasOrbit y := by
  classical
  let ν := zeroOneInfty (AlgebraicClosure (ZMod p))
  let z (m : Splitting (M.Sub Unit)) := ![m.down, y, m.up]
  let cross := ⟪n'.down, n.down⟫ + ⟪n'.down, n.up⟫ + (⟪n'.up, n.down⟫ + ⟪n'.up, n.up⟫)
  have cancel : cross = 0 := by
    simp [cross, splits_up.inner_eq_neg n.isOpposite, splits_down.inner_eq_neg n.isOpposite]
  apply hasOrbit_of_norm_sq_le
  calc ‖y‖ ^ 2
    _ = ‖n'.orbitMap 1 y‖ ^ 2 + ‖n.orbitMap 1 y‖ ^ 2 + 2 * cross - ‖y‖ ^ 2 := by
      rw [h, h', cancel]
      ring
    _ ≤ ‖N.orbitMap 1 y‖ ^ 2 := by
      simpa [Finset.sum_filter, Fin.sum_univ_three, z] using!
        (norm_fibre_hnFiltration_sq_superadditive (ν := ν) (s := ν 1) (z n') (z n) (z N)
          (by simp [z]) (by simp [Fin.forall_fin_succ, z, up, down, coneAdd_comm])).1
theorem norm_sq_le_localParabolicDegree (t : (AlgebraicClosure (ZMod p))ˣ) :
    ‖n.orbitHNFiltration y‖ ^ 2 ≤ localParabolicDegree (t : (AlgebraicClosure (ZMod p))) (n.orbitMap t y)
      (n.orbitHNFiltration y) := by
  obtain rfl | ne := eq_or_ne t 1
  ·
    rw [show n.orbitMap 1 y = y from h]
    exact norm_sq_le_localParabolicDegree_triple
  ·
    have off : ((t : (AlgebraicClosure (ZMod p))) : OnePoint (AlgebraicClosure (ZMod p))) ∉ Set.range (zeroOneInfty (AlgebraicClosure (ZMod p))) := by simp [coe_zeroOneInfty, ne]
    have finite : {v | zeroOneInfty (AlgebraicClosure (ZMod p)) v ≠ ∞} = {0, 1} := by
      simp [Set.ext_iff, Fin.forall_fin_succ, coe_zeroOneInfty]
    have budget : (1 : ℝ≥0) * {v | zeroOneInfty (AlgebraicClosure (ZMod p)) v ≠ ∞}.ncard ≤ 1 + 1 := by norm_num [finite]
    have full : (1 : ℝ≥0) * ‖n.orbitHNFiltration y‖ ^ 2 ≤
        localParabolicDegree (t : (AlgebraicClosure (ZMod p))) ((1 : ℝ≥0) • n.orbitMap t y) (n.orbitHNFiltration y) :=
      mul_norm_sq_le_localParabolicDegree ![n.down, y, n.up] off budget
    simpa using full
open Polynomial in
theorem orbitMap_orbitMap (k : ℕ) (s t : (AlgebraicClosure (ZMod p))ˣ) :
    ((k : ℝ≥0) • n).orbitMap s (n.orbitMap t y) = n.orbitMap (t * s ^ k) y := by
  obtain rfl | _ := eq_zero_or_neZero k
  ·
    simpa using orbitMap_eq_of_splits (by simp [Splitting.Splits, CatZeroCone.Splits]) s
  obtain ⟨φ, degree_eq, at_infty, maps, multiplicity⟩ :=
    RationalMap.exists_of_eval_ne_zero (N := C t.1 * X ^ k) (D := 1) (by simp) k.pos_of_neZero
      (by simp)
  have value (u : (AlgebraicClosure (ZMod p))) : φ u = (t * u ^ k : (AlgebraicClosure (ZMod p))) := (maps ..).2 (by simp)
  let m := ![k, 1, k]
  have ramified : ∀ v, m v ≤ φ.multiplicity (zeroOneInfty (AlgebraicClosure (ZMod p)) v) (![.some 0, .some t, ∞] v) := by
    simp [m, Fin.forall_fin_succ, coe_zeroOneInfty, multiplicity, at_infty, value,
      ← RationalMap.apply_eq_iff_one_le_multiplicity]
  let N := (k : ℝ≥0) • n
  let η := n.orbitHNFiltration y
  let ξ := η.pullback φ
  set y' := n.orbitMap t y
  have tight : η.DegreeLE (localParabolicDegree (0 : (AlgebraicClosure (ZMod p))) n.down η + localParabolicDegree ∞ n.up η) :=
    degreeLE_add_localParabolicDegree h
  have finite : η.HasFiniteDegree := ⟨_, tight⟩
  have weights : (fun v => (m v : ℝ≥0) • ![n.down, y', n.up] v) = ![N.down, y', N.up] := by
    simp [m, N, funext_iff, Fin.forall_fin_succ]
  have full := calc ‖ξ‖ ^ 2
    _ ≤ localParabolicDegree (t : (AlgebraicClosure (ZMod p))) y' η := norm_pullback η φ ▸ h.norm_sq_le_localParabolicDegree t
    _ ≤ parabolicDegree (zeroOneInfty (AlgebraicClosure (ZMod p))) ![N.down, y', N.up] ξ := by
        grw [← weights, ← finite.sum_sub_le_parabolicDegree_pullback _ ramified, tight.degree_le]
        simp [m, Fin.sum_univ_three, degree_eq, mul_add]
  have norm_eq : ‖y'‖ = ‖ξ‖ := (norm_fibre_hnFiltration ..).trans (norm_pullback ..).symm
  have same : N.orbitHNFiltration y' = ξ :=
    (isGradientOn_hnFiltration ..).eq_of_norm_le (finite.pullback φ)
      (norm_orbitHNFiltration_le.trans_eq norm_eq) full
  calc (N.orbitHNFiltration y').fibre (s : (AlgebraicClosure (ZMod p))) = ξ.fibre (s : (AlgebraicClosure (ZMod p))) := by rw [same]
    _ = η.fibre (t * s ^ k : (AlgebraicClosure (ZMod p))ˣ) := by simp [ξ, fibre_pullback, value]
end HasOrbit
end RealFiltration.Splitting
end

-- New.Lift.FibreHeight.Poles
section
open Finset NumberField ParabolicBundle PowerSeries
open scoped NNReal House
noncomputable section
variable {K P : Type} [Field K] [NumberField K] [Fintype P]
structure PoleDiscs (π : P → OnePoint (𝓞 K)) (r : P → ℝ≥0) where
  numerator : P → (MvPolynomial (Fin 2) (𝓞 K))
  disc : P → (MvPolynomial (Fin 2) (𝓞 K)) →ₐ[𝓞 K] (𝓞 K)⟦X⟧
  injective : π.Injective
  pos v : 0 < r v
  isHomogeneous_numerator v : (numerator v).IsHomogeneous (Fintype.card P)
  valueAt_numerator_ne_zero v : valueAt (π v) (numerator v) ≠ 0
  constantCoeff_disc_X w i : constantCoeff (disc w (.X i)) = valueAt (π w) (.X i)
  exists_sizeLE_disc w F : ∃ a, SizeLE (r w) (disc w F) a
  exists_sizeLE v w : ∃ χ, SizeLE (r w) χ (r w / r v) ∧
    disc w (numerator v) * X = disc w (∏ u, localParameter (π u)) * χ
namespace PoleDiscs
variable {π : P → OnePoint (𝓞 K)} {r : P → ℝ≥0} (Λ : PoleDiscs π r) {c : ℕ}
open scoped Classical
theorem constantCoeff_disc (w F) : constantCoeff (Λ.disc w F) = valueAt (π w) F := by
  induction F using MvPolynomial.induction_on <;> simp [*, Λ.constantCoeff_disc_X]
variable (c) in
def principalPart : P × Fin c → (MvPolynomial (Fin 2) (𝓞 K))
  | (v, j) => ((∏ w ∈ ({v}ᶜ : Finset P), localParameter (π w))) * Λ.numerator v ^ j.1 * (∏ w, (localParameter (π w))) ^ j.rev.1
theorem isSection_principalPart (k) : IsSection ((Fintype.card P * c)) (Λ.principalPart c k) := by
  obtain ⟨v, j⟩ := k
  have product (I : Finset P) : (∏ w ∈ I, (localParameter (π w))).IsHomogeneous #I := by
    simpa using isHomogeneous_prod_localParameter π 1 I
  have degree := calc #{v}ᶜ + Fintype.card P * j + Fintype.card P * j.rev + #{v}
    _ = Fintype.card P * (j + j.rev + 1) := by linarith [card_compl_add_card {v}]
    _ = (Fintype.card P * c) := by grind
  exact ⟨_, degree, ((product _).mul ((Λ.isHomogeneous_numerator v).pow j)).mul ((product _).pow _)⟩
variable (c) in
theorem exists_inverse_coeffMatrix : ∃ A : Matrix (P × Fin c) (Fin ((Fintype.card P * c))) K, ((Matrix.mapAlgebraMap K (coeffMatrix ((Fintype.card P * c)) (Λ.principalPart c)))) * A = 1 := by
  have exact : ∀ k : P × Fin c, ∃ G,
      Λ.principalPart c k = (localParameter (π k.1)) ^ k.2.rev.1 * G ∧ valueAt (π k.1) G ≠ 0 := by
    refine fun (v, j) => ⟨((∏ w ∈ ({v}ᶜ : Finset P), localParameter (π w))) * Λ.numerator v ^ j.1 * ((∏ w ∈ ({v}ᶜ : Finset P), localParameter (π w))) ^ j.rev.1, ?_, ?_⟩
    · rw [principalPart, Fintype.prod_eq_mul_prod_compl v]
      ring
    · simp [prod_eq_zero_iff, Λ.injective.eq_iff, Λ.valueAt_numerator_ne_zero]
  have higher : ∀ i k : P × Fin c, k ≠ i → i.2.rev.1 ≤ k.2.rev.1 →
      (localParameter (π i.1)) ^ (i.2.rev.1 + 1) ∣ Λ.principalPart c k := by
    rintro ⟨v, i⟩ ⟨u, j⟩ ne le
    have power {n} (le : n ≤ j.rev.1) : (localParameter (π v)) ^ n ∣ (∏ w, (localParameter (π w))) ^ j.rev.1 :=
      pow_dvd_pow_of_dvd_of_le (dvd_prod_of_mem _ (mem_univ _)) le
    obtain rfl | other := eq_or_ne v u
    ·
      exact (power (by grind)).mul_left _
    ·
      have lagrange : (localParameter (π v)) ∣ (∏ w ∈ ({u}ᶜ : Finset P), localParameter (π w)) := dvd_prod_of_mem _ (by simpa)
      exact pow_succ' ((localParameter (π v))) _ ▸ mul_dvd_mul (lagrange.mul_right _) (power le)
  obtain ⟨J, ne⟩ : ∃ J : Matrix (P × Fin c) (Fin ((Fintype.card P * c))) (𝓞 K),
      (J * coeffMatrix ((Fintype.card P * c)) (Λ.principalPart c)).det ≠ 0 :=
    ⟨_, formRows_mul_coeffMatrix _ Λ.isSection_principalPart ▸ det_jets_ne_zero exact higher⟩
  have unit : IsUnit (J.mapAlgebraMap K * (Matrix.mapAlgebraMap K (coeffMatrix ((Fintype.card P * c)) (Λ.principalPart c)))) := by
    simpa [← Matrix.map_mul, Matrix.isUnit_iff_isUnit_det, ← RingHom.mapMatrix_apply,
      ← RingHom.map_det]
  obtain ⟨A, inverse⟩ := unit.exists_left_inv
  use A * J.mapAlgebraMap K
  rwa [Matrix.mul_eq_one_comm_of_card_eq _ _ _ (by simp), Matrix.mul_assoc]
theorem exists_isSmallOnDisc : letI s (v) := Real.log (r v)
    ∃ b : ℝ, ∀ c w, ∃ g, IsSmallOnDisc (Λ.principalPart c) ((π w).map (algebraMap _ K)) (r w)
      (fun k => b - (k.2 + 1 / 2) * s k.1 + (c - 1 / 2) * s w) g := by
  let s (v) := Real.log (r v)
  choose a lagrange_le using fun v w => Λ.exists_sizeLE_disc w ((∏ w ∈ ({v}ᶜ : Finset P), localParameter (π w)))
  obtain ⟨b, le_b⟩ := Finite.exists_le fun (v, w) => Real.log (a v w) + (s v - s w) / 2
  refine ⟨b, fun c w => ?_⟩
  let ε := Λ.disc w
  obtain ⟨t, param⟩ : X ∣ ε ((localParameter (π w))) := X_dvd_iff.2 (by simp [ε, Λ.constantCoeff_disc])
  let V := t * ε ((∏ w ∈ ({w}ᶜ : Finset P), localParameter (π w)))
  have denominator : ε (∏ u, (localParameter (π u))) = X * V := by
    rw [Fintype.prod_eq_mul_prod_compl w, map_mul, param, mul_assoc]
  choose χ χ_le quotient using (Λ.exists_sizeLE · w)
  have numerator (v) : ε (Λ.numerator v) = V * χ v :=
    mul_right_cancel₀ X_ne_zero (by linear_combination quotient v + χ v * denominator)
  have pole : constantCoeff (V * χ w) ≠ 0 := by
    simpa only [← numerator, ε, Λ.constantCoeff_disc] using Λ.valueAt_numerator_ne_zero w
  obtain ⟨hV, ht⟩ : constantCoeff V ≠ 0 ∧ constantCoeff t ≠ 0 := by grind
  have units : constantCoeff (V ^ (c - 1) * ε (localUnit (π w))) ≠ 0 := by
    simp [hV, ε, Λ.constantCoeff_disc]
  let g : P × Fin c → _ := fun (v, j) => ε ((∏ w ∈ ({v}ᶜ : Finset P), localParameter (π w))) * χ v ^ j.1 * X ^ j.rev.1
  have expand : ∀ k, ε (Λ.principalPart c k) = V ^ (c - 1) * g k := fun (v, j) => by
    simp only [principalPart, map_mul, map_pow, numerator, denominator,
      show c - 1 = j + j.rev by grind]
    ring
  let f := algebraMap (𝓞 K) K
  let x (i) := (ε (.X i)).map f
  have restrict (F : (MvPolynomial (Fin 2) (𝓞 K))) : F.aeval x = (ε F).map f := by
    induction F using MvPolynomial.induction_on <;>
      simp [*, x, f, IsScalarTower.algebraMap_apply (𝓞 K) K K⟦X⟧]
  have forms : (localParameter ((π w).map f)).aeval x = (ε ((localParameter (π w)))).map f ∧
      (localUnit ((π w).map f)).aeval x = (ε (localUnit (π w))).map f := by
    cases π w <;> simp [localParameter, localUnit, x]
  refine ⟨g, Λ.pos w, ?disc, fun (v, j) => ?_⟩
  case disc =>
    refine ⟨x, (V ^ (c - 1)).map f, ?_, ?_, fun k => by rw [restrict, expand, map_mul]⟩
    · have simple : constantCoeff (t.map f) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.2 ht
      exact forms.1 ▸ order_eq_nat.2 (by simp [param, coeff_one_mul, simple])
    · rw [forms.2, ← map_mul]
      exact RingOfIntegers.coe_ne_zero_iff.2 units
  have radius_eq (v) : (r v : ℝ) = Real.exp (s v) := (Real.exp_log (Λ.pos v)).symm
  have orders : (j + j.rev + 1 : ℝ) = c := mod_cast by grind
  refine (((lagrange_le v w).mul ((χ_le v).pow j)).mul ((sizeLE_X _).pow j.rev)).mono ?_
  calc a v w * (r w / r v) ^ j.1 * r w ^ j.rev.1
    _ ≤ Real.exp (Real.log (a v w)) * (r w / r v) ^ j.1 * r w ^ j.rev.1 := by
        grw [← Real.le_exp_log]
    _ = Real.exp (Real.log (a v w) + j * (s w - s v) + j.rev * s w) := by
        simp only [radius_eq, Real.exp_add, Real.exp_nat_mul, Real.exp_sub]
    _ ≤ Real.exp (b - (j + 1 / 2) * s v + (c - 1 / 2) * s w) :=
        Real.exp_le_exp.2 (by linear_combination le_b (v, w) + s w * orders)
theorem exists_sizeLE_localUnit_div_localParameter {p q : OnePoint (𝓞 K)} (ne : p ≠ q) {H : ℝ}
    (one_le : 1 ≤ H) (hp : ‖p.elim 0 id‖ ≤ H) (hq : ‖q.elim 0 id‖ ≤ H) {r}
    {y t : (𝓞 K)⟦X⟧} (y_le : SizeLE r y (2 * H)⁻¹) (zero : constantCoeff y = 0)
    (t_eq : t = C (valueAt q (localParameter p)) * y) :
    letI disc (F) := (localExpansion q F).aeval t
    ∃ χ, SizeLE r χ 1 ∧ t * disc (localUnit p) = disc (localParameter p) * χ := by
  have small {c : 𝓞 K} (le : ‖c‖ ≤ H) : SizeLE r (C c * y) 2⁻¹ :=
    ((sizeLE_C c).mul y_le).mono (by grw [le]; simp [field])
  have half : SizeLE r y 2⁻¹ := by simpa using small (norm_one.trans_le one_le)
  subst t_eq
  cases p <;> cases q
  case infty.infty => exact absurd rfl ne
  case infty.coe q =>
    exact ⟨_, ((half.mul half).add (small hq)).mono (by norm_num),
      by simp [localParameter, localUnit, mul_add, mul_comm]⟩
  case coe.infty p =>
    obtain ⟨χ, χ_le, eq⟩ :=
      (half.mul half).exists_div_one_sub (small hp) (by simp [zero]) two_inv_lt_one
    exact ⟨χ, χ_le.mono (by norm_num), by simpa [localParameter, localUnit] using eq.symm⟩
  case coe.coe p q =>
    obtain ⟨χ, χ_le, eq⟩ := half.exists_div_one_sub half.neg (by simp [zero]) two_inv_lt_one
    refine ⟨χ, χ_le.mono (by norm_num), ?_⟩
    simp [localParameter, localUnit]
    linear_combination (C p - C q) * eq
theorem nonempty_of_injective (injective : π.Injective) {H : ℝ≥0} (one_le : 1 ≤ H)
    (le : ∀ v, ‖(π v).elim 0 id‖ ≤ H) :
    Nonempty (PoleDiscs π fun _ => ((2 * H) ^ Fintype.card P ^ 2)⁻¹) := by
  let unit (v) := localUnit (π v)
  let δ (p : P × P) := valueAt (π p.2) ((localParameter (π p.1)))
  let n := ∏ p ∈ univ.offDiag, δ p
  have n_ne : n ≠ 0 := prod_ne_zero_iff.2 fun (v, w) => by simpa [δ, injective.eq_iff] using Ne.symm
  let disc (w) := (Polynomial.aeval (C n * X)).comp (localExpansion (π w))
  set G := 2 * H
  set r := (G ^ Fintype.card P ^ 2)⁻¹
  have one_le_G : (1 : ℝ) ≤ G := mod_cast one_le_mul_of_one_le_of_one_le one_le_two one_le
  have δ_le : ∀ p, ‖δ p‖ ≤ G := fun (v, w) => by
    have sub_le := (norm_sub_le ..).trans (add_le_add (le w) (le v))
    cases hv : π v <;> cases hw : π w <;> simp_all [δ, G, localParameter, two_mul]
  have bounds (v w) : ∃ χ, SizeLE r χ 1 ∧ C n * X * disc w (unit v) = disc w ((localParameter (π v))) * χ := by
    obtain rfl | ne := eq_or_ne v w
    ·
      exact ⟨1, sizeLE_one, by simp [disc, unit]⟩
    have mem : (v, w) ∈ univ.offDiag := by simpa
    let I := univ.offDiag.erase (v, w)
    have card_le : #I + 1 ≤ Fintype.card P ^ 2 :=
      (card_erase_lt_of_mem mem).trans_le ((card_le_univ _).trans_eq (by simp [sq]))
    have m_le : ‖∏ p ∈ I, δ p‖ * r ≤ (G : ℝ)⁻¹ := by
      grw [I.norm_prod_le, δ_le, prod_const, NNReal.coe_inv, NNReal.coe_pow, ← card_le]
      simp [pow_succ, field]
    exact exists_sizeLE_localUnit_div_localParameter (injective.ne ne) one_le (le v) (le w)
      (((sizeLE_C _).mul (sizeLE_X r)).mono m_le) (by simp)
      (by rw [← mul_assoc, ← map_mul, mul_prod_erase _ δ mem])
  exact ⟨{
    numerator v := .C n * (((∏ w ∈ ({v}ᶜ : Finset P), localParameter (π w))) * unit v)
    disc
    injective
    pos _ := by positivity
    isHomogeneous_numerator v := by
      simpa [← card_compl_add_card {v}] using
        ((isHomogeneous_prod_localParameter π 1 {v}ᶜ).mul (isHomogeneous_localUnit _)).C_mul n
    valueAt_numerator_ne_zero := by simp [unit, n_ne, prod_eq_zero_iff, injective.eq_iff]
    constantCoeff_disc_X v := by cases h : π v <;> simp [disc, h]
    exists_sizeLE_disc _ _ := ((sizeLE_C n).mul (sizeLE_X _)).exists_aeval _
    exists_sizeLE v w := by
      obtain ⟨χ, χ_le, quotient⟩ := bounds v w
      refine ⟨χ, χ_le.mono (div_self (by positivity)).ge, ?_⟩
      simp only [Fintype.prod_eq_mul_prod_compl v, map_mul, MvPolynomial.algHom_C, algebraMap_eq]
      linear_combination disc w ((∏ w ∈ ({v}ᶜ : Finset P), localParameter (π w))) * quotient }⟩
end PoleDiscs
end
end

-- New.Lift.Pencil.DiscPairing
section
open ParabolicBundle RankModule ValuedModule CatZeroCone RealFiltration PlaceModule
  MetricLattice Filter Topology Subbundle BundleFiltration NumberField IntegralStructure
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace AdelicModel
variable {F : Type} [Field F] [NumberField F] (A : AdelicModel F)
  (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) (s : 𝓞 F) (z : A.M.Filtration)
def discPairing : FiltrationPairing (Subbundle A.M) 1 :=
  jetPairing (((LocalLattices.toIntegralStructure (A.lattices v))).reduction ·) ((adicFiltration (𝓞 F) _ (LocalLattices.place (A.lattices v))) ·) s
theorem discPairing_congr {s t} (congr : v.toResidue s = v.toResidue t) :
    A.discPairing v t = A.discPairing v s := by
  have mem : s - t ∈ v.asIdeal := by rwa [← v.ker_toResidue, RingHom.sub_mem_ker_iff]
  have kills (n) := (A.lattices v).pow_le_annihilator n (Ideal.pow_mem_pow mem n)
  unfold discPairing jetPairing
  simp only [jetFiltration_eq_of_map_step_le _ fun n => map_step_adicFiltration_le _ (kills n)]
theorem reesFiltration_jetFiltration (e n : ℕ) [NeZero n] :
    ((LocalLattices.toIntegralStructure (A.lattices v))).reesFiltration ((jetFiltration (M := A.M) (s : F)) e z) n = jetFiltration s e (((LocalLattices.toIntegralStructure (A.lattices v))).reesFiltration z n) :=
  calc _ = (ConeAdd.coneAdd (jetFiltration s e (z.map (((LocalLattices.toIntegralStructure (A.lattices v))).reduction n).subspaceHom)) (Filtration.pow ((adicFiltration (𝓞 F) _ (LocalLattices.place (A.lattices v))) n) _)) := by
        rw [reesFiltration, coneAdd_comm, adicFiltration_eq_pow]
        exact congrArg ((ConeAdd.coneAdd · _)) ((((LocalLattices.toIntegralStructure (A.lattices v))).reduction _).map_jetFiltration s e z)
    _ = _ := by rw [← jetFiltration_coneAdd, coneAdd_comm, reesFiltration]
theorem localDegree_indicator_add_quotientDegree_le {x} (hx : x ∈ finiteDegree A.M) :
    localDegree (s : F) z (indicator x) + (((A.reductionAt v)).subbundleHom x).quotientDegree ≤
      (A.discPairing v s).pair (indicator x) (z.map (const _)) + x.quotientDegree := by
  let y (e : ℕ+) := indicator (x.sections e)
  let y' (e : ℕ+) := (y e).map (((LocalLattices.toIntegralStructure (A.lattices v))).reduction e).subspaceHom
  let gain (e w) := ⟪y' e, ((LocalLattices.toIntegralStructure (A.lattices v))).reesFiltration ((jetFiltration (M := A.M) (s : F)) e w) e⟫ - ⟪y' e, (adicFiltration (𝓞 F) _ (LocalLattices.place (A.lattices v))) e⟫
  have lower (e : ℕ+) : ⟪y e, (jetFiltration (M := A.M) (s : F)) e z⟫ ≤ gain e z := calc
    _ ≤ ⟪y' e, ((jetFiltration (M := A.M) (s : F)) e z).map (((LocalLattices.toIntegralStructure (A.lattices v))).reduction e).subspaceHom⟫ :=
        (isNormPreservingContraction_map _).inner_le_inner_map ..
    _ ≤ gain e z := le_sub_iff_add_le'.2 (inner_add_inner_le ..)
  have upper (e : ℕ+) : gain e 0 ≤ ∑ j ∈ .range e, dim ((((A.reductionAt v)).subbundleHom x).sections j) := by
    let o := jetFiltration (M := (A.fibre v).M) (v.toResidue s) e 0
    have reduced : ((jetFiltration (M := A.M) (s : F)) e 0).map ((A.reductionAt v)).subspaceHom = o := by
      simpa [RealFiltration.map_zero] using ((A.reductionAt v)).map_jetFiltration s e 0
    have nonneg : o.step 0 = ⊤ := step_jetFiltration_eq_top_of_step_eq_top (by simp [step_zero])
    calc gain e 0 ≤ ⟪indicator (((A.reductionAt v)).subspaceHom (x.sections e)), o⟫ := by
          rw [← reduced, ← RealFiltration.map_indicator]
          exact ((LocalLattices.toIntegralStructure (A.lattices v))).inner_reesFiltration_sub_le ..
      _ ≤ ⟪indicator ((((A.reductionAt v)).subbundleHom x).sections e), o⟫ :=
          monotone_inner_indicator nonneg (((A.reductionAt v)).app_le_sections x e)
      _ = _ := (isSaturatedAt_sections _ _).inner_jetFiltration_zero e
  have level (e : ℕ+) : ⟪y e, (jetFiltration (M := A.M) (s : F)) e z⟫ - ⟪y e, (jetFiltration (M := A.M) (s : F)) e 0⟫ - (gain e z - gain e 0) ≤
      ∑ j ∈ .range e, (x.sectionDeficit j - (((A.reductionAt v)).subbundleHom x).sectionDeficit j) := by
    have order : ⟪y e, (jetFiltration (M := A.M) (s : F)) e 0⟫ = ∑ j ∈ .range e, dim (x.sections j) :=
      (x.isSaturatedAt_sections _).inner_jetFiltration_zero e
    simp only [sectionDeficit, MetricLatticeHom.val_map, Finset.sum_sub_distrib]
    linarith [lower e, upper e]
  have point : Tendsto (fun e : ℕ+ => (e : ℝ)⁻¹ * (⟪y e, (jetFiltration (M := A.M) (s : F)) e z⟫ - ⟪y e, (jetFiltration (M := A.M) (s : F)) e 0⟫)) (hyperfilter ℕ+)
      (𝓝 (localDegree (s : F) z (indicator x))) :=
    tendsto_localDegree_indicator _ z le_rfl hx
  have disc : Tendsto (fun e : ℕ+ => (e : ℝ)⁻¹ * (gain e z - gain e 0)) (hyperfilter ℕ+)
      (𝓝 ((A.discPairing v s).pair (indicator x) (z.map (const _)))) := by
    simp only [gain, sub_sub_sub_cancel_right, reesFiltration_jetFiltration]
    simpa only [reesFiltration, RealFiltration.map_zero, coneAdd_zero, y', y,
      RealFiltration.map_indicator] using!
      tendsto_jetPairing_indicator z (((LocalLattices.toIntegralStructure (A.lattices v))).reduction ·) ((adicFiltration (𝓞 F) _ (LocalLattices.place (A.lattices v))) ·) s le_rfl hx
  have degrees : Tendsto (fun e : ℕ => (e : ℝ)⁻¹ *
      ∑ j ∈ .range e, (x.sectionDeficit j - (((A.reductionAt v)).subbundleHom x).sectionDeficit j)) atTop
      (𝓝 (x.quotientDegree - (((A.reductionAt v)).subbundleHom x).quotientDegree)) :=
    ((tendsto_sectionDeficit hx).sub (tendsto_sectionDeficit (((A.reductionAt v)).subbundleHom_mem hx))).cesaro
  rw [add_comm _ x.quotientDegree, ← sub_le_sub_iff]
  refine le_of_tendsto_of_tendsto' (point.sub disc) (degrees.comp PNat.tendsto_hyperfilter_atTop)
    fun e => ?_
  grw [← mul_sub, level, Function.comp_apply]
theorem localDegree_add_quotientDegree_le {ξ : BundleFiltration A.M} (hξ : ξ.HasFiniteDegreeSteps) :
    ξ.localDegree (s : F) z +
        BundleFiltration.quotientDegree (ξ.map ((A.reductionAt v)).subbundleHom) ≤
      (A.discPairing v s).pair ξ (z.map (const _)) + ξ.quotientDegree := by
  let point (x) := localDegree (s : F) z (indicator x) + (((A.reductionAt v)).subbundleHom x).quotientDegree
  let disc (x) := (A.discPairing v s).pair (indicator x) (z.map (const _)) + x.quotientDegree
  have finite := hξ.isFinite
  have bot : point ⊥ = disc ⊥ := by
    simp [-OrderHom.toFun_eq_coe, point, disc, BoundedOrderHom.map_bot']
  have top : point ⊤ = disc ⊤ := by
    simp [-OrderHom.toFun_eq_coe, point, disc, BoundedOrderHom.map_top', mean_map]
  calc _ = lovasz point ξ := by
        rw [localDegree, (localPairing _).eq_lovasz finite, BundleFiltration.quotientDegree,
          lovasz_map]
        exact (finite.lovasz_add ..).symm
    _ ≤ lovasz disc ξ := finite.lovasz_mono bot top fun a =>
        A.localDegree_indicator_add_quotientDegree_le v s z (hξ.stepsIn a)
    _ = _ := by
        rw [(A.discPairing v s).eq_lovasz finite]
        exact finite.lovasz_add ..
end AdelicModel
end
end

-- New.WittVanishing.CriticalValue.Defs
section
open NumberField MvPolynomial IsDedekindDomain
noncomputable section
namespace WittVanishing
open IntegerVarPolynomial
variable {F : Type} [Field F] {S : Finset (𝓞 F)} {k m n : ℕ} {x : 𝓞 F}
  {P : MvPolynomial (𝓞 F) (𝓞 F)}
variable (F n) in
def intCoeffsToOrder : Subring (MvPolynomial (𝓞 F) (𝓞 F)) :=
  ((Ideal.Quotient.mk (vanishingIdealAt ^ n)).comp (map (algebraMap ℤ F))).range.comap
    ((Ideal.Quotient.mk _).comp (map (algebraMap _ F)))
theorem mem_intCoeffsToOrder : P ∈ intCoeffsToOrder F n ↔
    ∃ c, map (algebraMap ℤ F) c - map (algebraMap _ F) P ∈ vanishingIdealAt ^ n := by
  simp [intCoeffsToOrder, Ideal.Quotient.eq]
theorem X_mem_intCoeffsToOrder : X x ∈ intCoeffsToOrder F n := mem_intCoeffsToOrder.2 ⟨X x, by simp⟩
def IsCriticalValue (n : ℕ) (x : 𝓞 F) : Prop := C x ∈ intCoeffsToOrder F n
section
variable (presented : ∀ a : 𝓞 F, ∃ c ∈ ofDegreeLE ℤ S k, value c = a)
include presented
theorem ofDegreeLE_add_le_sup_pow (n : ℕ) : ofDegreeLE ℤ S (2 * n * k + k) ≤
    ofDegreeLE ℤ S (2 * n * k) ⊔ (vanishingIdealAt ^ n).restrictScalars ℤ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) * k + k = 2 * k + (2 * n * k + k) by ring, ofDegreeLE_add]
    refine Submodule.mul_le.2 fun u hu v hv => ?_
    obtain ⟨a, ha⟩ := exists_coe_eq_value hu
    obtain ⟨u', hu', value_eq⟩ := presented a
    obtain ⟨v', hv', w, hw, eq⟩ := Submodule.mem_sup.1 (ih hv)
    have difference : u - u' ∈ ofDegreeLE ℤ S (2 * k) :=
      sub_mem hu (ofDegreeLE_mono hu')
    have low : u' * v + (u - u') * v' ∈ ofDegreeLE ℤ S (2 * (n + 1) * k) := add_mem (ofDegreeLE_mono (SetLike.mul_mem_graded hu' hv) (by linarith))
        (ofDegreeLE_mono (SetLike.mul_mem_graded difference hv') (by linarith))
    have high : w * (u - u') ∈ vanishingIdealAt ^ (n + 1) :=
      Ideal.mul_mem_mul hw (by simp [value_eq, ha])
    exact Submodule.mem_sup.2 ⟨_, low, _, high, by linear_combination (u - u') * eq⟩
theorem IsCriticalValue.exists_mem_ofDegreeLE (hx : IsCriticalValue n x) :
    ∃ c ∈ ofDegreeLE ℤ S (2 * n * k), c.Interpolates (↑) n x := by
  have lower := ofDegreeLE_add_le_sup_pow presented n
  choose T hT value_T using presented
  obtain ⟨c, hc⟩ := mem_intCoeffsToOrder.1 hx
  have interpolates : (map (algebraMap ℤ F) c).Interpolates (↑) n x := by simpa using! hc
  have near : (aeval T c).Interpolates (↑) n x :=
    aeval_map_algebraMap F T c ▸ interpolates.comp value_T
  have reduced (P : MvPolynomial (𝓞 F) ℤ) :
      aeval T P ∈ ofDegreeLE ℤ S (2 * n * k) ⊔ (vanishingIdealAt ^ n).restrictScalars ℤ := by
    induction P using MvPolynomial.induction_on with
    | C z => exact Submodule.mem_sup_left (aeval_C T z ▸ C_mem_ofDegreeLE z)
    | add P P' hP hP' => simpa using add_mem hP hP'
    | mul_X P b hP =>
      obtain ⟨u, hu, w, hw, eq⟩ := Submodule.mem_sup.1 hP
      rw [map_mul, aeval_X, ← eq, add_mul]
      exact add_mem (lower (SetLike.mul_mem_graded hu (hT b)))
        (Submodule.mem_sup_right (Ideal.mul_mem_right _ _ hw))
  obtain ⟨u, hu, w, hw, eq⟩ := Submodule.mem_sup.1 (reduced c)
  exact ⟨u, hu, by simpa [Interpolates, ← eq, sub_right_comm] using! sub_mem near hw⟩
end
theorem map_mem_vanishingIdealAt_pow (hP : P ∈ vanishingIdealAt ^ n) :
    map (algebraMap _ F) P ∈ vanishingIdealAt ^ n :=
  (map_mem_ker_eval_pow_iff (x := id) RingOfIntegers.coe_injective).2 hP
theorem C_mem_comap_pow {I : Ideal (𝓞 F)} (hx : x ∈ I ^ n) :
    C x ∈ I.comap (value (F := F)) ^ n :=
  Ideal.le_comap_pow C n (Ideal.pow_right_mono (fun a => by simp) n hx)
theorem mem_intCoeffsToOrder_of_mem_vanishingIdealAt_pow (hP : P ∈ vanishingIdealAt ^ n) :
    P ∈ intCoeffsToOrder F n :=
  mem_intCoeffsToOrder.2 ⟨0, by simpa using map_mem_vanishingIdealAt_pow hP⟩
variable [NumberField F]
theorem mem_intCoeffsToOrder_of_mem_map_different_pow_sup {i : ℕ} (hi : (m + 1) * m ≤ i + 1)
    (hP : P ∈ (differentIdeal (𝓞 ℚ) (𝓞 F) ^ i).map C ⊔ vanishingIdealAt ^ (m + 1))
    (zero : value P = 0) : P ∈ intCoeffsToOrder F (m + 1) := by
  obtain ⟨P, coeff_mem, ν, hν, rfl⟩ := Submodule.mem_sup.1 hP
  refine add_mem ?_ (mem_intCoeffsToOrder_of_mem_vanishingIdealAt_pow hν)
  replace zero : value P = 0 := by simpa using sub_mem zero (Ideal.pow_le_self m.succ_ne_zero hν)
  obtain ⟨E, E_mem, hE, value_eq⟩ := exists_separatesConjugates_mem_coeffsIn_inverseDifferent F
  set I := inverseDifferent ℚ F
  let Q := map (algebraMap _ F) P
  let R := 1 - (1 - E ^ (m + 1)) ^ m
  have near : trace (Q * R) - Q ∈ vanishingIdealAt ^ (m + 1) :=
    hE.trace_hermite_interpolation value_eq (map_mem_vanishingIdealAt_pow (by simpa)) (add_comm m 1)
  let M := coeffsIn (𝓞 F) I
  have one_le : 1 ≤ M := by simpa [M] using Submodule.one_le_traceDual_one
  have one_mem (j : ℕ) : 1 ∈ M ^ j := Submodule.one_le.1 (one_le_pow_of_one_le' one_le j)
  have power : (1 - E ^ (m + 1)) ^ m ∈ M ^ ((m + 1) * m) :=
    pow_mul M .. ▸ Submodule.pow_mem_pow _ (sub_mem (one_mem _) (M.pow_mem_pow E_mem _)) m
  have R_mem : R ∈ M ^ (i + 1) := pow_le_pow_right' one_le hi (sub_mem (one_mem _) power)
  have Q_mem : Q ∈ coeffsIn (𝓞 F) ((1 / I) ^ i) := fun a => by
    rw [coeff_map, ← coeSubmodule_differentIdeal (𝓞 ℚ) ℚ]
    exact (Submodule.map_pow _ (Algebra.ofId _ F) _).le
      (Submodule.mem_map_of_mem (mem_map_C_iff.1 coeff_mem a))
  have cleared : (1 / I) ^ i * I ^ (i + 1) ≤ I := by
    grw [pow_succ, ← mul_assoc, ← mul_pow, mul_comm (1 / I), Submodule.mul_one_div_le_one, one_pow,
      one_mul]
  have product : Q * R ∈ coeffsIn (𝓞 F) ((1 / I) ^ i * I ^ (i + 1)) :=
    (coeffsIn_mul ..).ge (Submodule.mul_mem_mul Q_mem (le_coeffsIn_pow R_mem))
  obtain ⟨c, hc⟩ : trace (Q * R) ∈ Set.range (map (algebraMap ℤ F)) :=
    mem_range_map_iff_coeffs_subset.2 fun z hz => by
      obtain ⟨a, -, rfl⟩ := mem_coeffs_iff.1 hz
      exact (mem_inverseDifferent.1 (cleared (product a)) 1).imp fun c hc => by simp_all
  exact mem_intCoeffsToOrder.2 ⟨c, by rwa [hc]⟩
variable (n) in
def criticalValueExponent (v : HeightOneSpectrum (𝓞 F)) : ℕ :=
  if v.differentExponent ℚ = 0 then 0 else v.differentExponent ℚ * (n * (n - 1) - 1) + (n - 1)
theorem criticalValueExponent_le (v : HeightOneSpectrum (𝓞 F)) :
    criticalValueExponent n v ≤ n ^ 2 * v.differentExponent ℚ := by
  rw [criticalValueExponent]
  set δ := v.differentExponent ℚ
  split_ifs with unramified
  · simp
  have le_mul : n ≤ δ * n := Nat.le_mul_of_pos_left n (Nat.pos_of_ne_zero unramified)
  calc δ * (n * (n - 1) - 1) + (n - 1)
    _ ≤ δ * (n * (n - 1)) + δ * n := by gcongr <;> omega
    _ = n ^ 2 * δ := by cases n <;> grind
theorem exists_mul_mem_intCoeffsToOrder (v : HeightOneSpectrum (𝓞 F))
    (hP : P ∈ v.asIdeal.comap value ^ criticalValueExponent (m + 1) v)
    (zero : value P = 0) : ∃ s ∈ intCoeffsToOrder F (m + 1),
      value s ∉ v.asIdeal ∧ s * P ∈ intCoeffsToOrder F (m + 1) := by
  set δ := v.differentExponent ℚ
  obtain ⟨J, split, not_dvd⟩ : ∃ J, differentIdeal (𝓞 ℚ) (𝓞 F) = v.asIdeal ^ δ * J ∧
      ¬ v.asIdeal ∣ J :=
    (FiniteMultiplicity.of_prime_left v.prime differentIdeal_ne_bot).exists_eq_pow_mul_and_not_dvd
  obtain ⟨z, hz, notMem⟩ := IsConcreteLE.not_le_iff_exists.1 (mt Ideal.dvd_iff_le.2 not_dvd)
  let i := (m + 1) * m - 1
  refine ⟨X z ^ (i + m), pow_mem X_mem_intCoeffsToOrder _,
    by simpa using mt (v.isPrime.mem_of_pow_mem _) notMem, ?_⟩
  let W (I : Ideal (𝓞 F)) := I.map C ⊔ vanishingIdealAt (F := F) ^ (m + 1)
  have taylor (I : Ideal (𝓞 F)) (j) : I.comap (value (F := F)) ^ (j + m) ≤ W (I ^ j) :=
    Ideal.comap_pow_le_map_sup_ker_pow value I j m
  have s_mem : X z ^ (i + m) ∈ W (J ^ i) := taylor J i (Ideal.pow_mem_pow (by simpa) _)
  have P_mem : P ∈ W (v.asIdeal ^ (δ * i)) := by
    by_cases unramified : δ = 0
    · simp [W, unramified, Ideal.map_top]
    · exact taylor _ _ ((ite_eq_right unramified : criticalValueExponent (m + 1) v = _) ▸ hP)
  have product : W (v.asIdeal ^ (δ * i)) * W (J ^ i) ≤ W (differentIdeal (𝓞 ℚ) (𝓞 F) ^ i) := by
    rw [split, mul_pow, ← pow_mul]
    simp only [W, Ideal.map_mul, Ideal.sup_mul, Ideal.mul_sup, sup_assoc]
    gcongr
    simp [Ideal.mul_le_left, Ideal.mul_le_right]
  exact mem_intCoeffsToOrder_of_mem_map_different_pow_sup (by omega)
    (product (Ideal.mul_mem_mul_rev P_mem s_mem)) (by simp [zero])
theorem isCriticalValue_of_locally_intCoeffsToOrder
    (near : ∀ v : HeightOneSpectrum (𝓞 F), ∃ Q ∈ intCoeffsToOrder F n, C x - Q ∈
      v.asIdeal.comap value ^ criticalValueExponent n v) :
    IsCriticalValue n x := by
  obtain _ | m := n
  · simp [IsCriticalValue, mem_intCoeffsToOrder]
  set R := intCoeffsToOrder F (m + 1)
  let π := value.toRingHom.comp R.subtype
  have onto : Function.Surjective π := fun a => ⟨⟨_, X_mem_intCoeffsToOrder⟩, value_X a⟩
  refine Subring.mem_of_forall_exists_mul_mem onto
    (fun _ => mem_intCoeffsToOrder_of_mem_vanishingIdealAt_pow) fun 𝔭 maximal => ?_
  let v : HeightOneSpectrum (𝓞 F) := ⟨𝔭, maximal.isPrime, NeZero.ne 𝔭⟩
  obtain ⟨Q, hQ, close⟩ := near v
  set e := criticalValueExponent (m + 1) v
  obtain ⟨c, hc, value_eq⟩ : ∃ c ∈ 𝔭.comap π ^ e, π c = value (C x - Q) := by
    rw [← Ideal.mem_map_iff_of_surjective π onto, Ideal.map_pow, 𝔭.map_comap_of_surjective π onto]
    exact Ideal.le_comap_pow _ e close
  have error : C x - Q - c.1 ∈ 𝔭.comap value ^ e :=
    sub_mem close (Ideal.le_comap_pow R.subtype (K := 𝔭.comap value) e hc)
  obtain ⟨s, hs, unit, mem⟩ :=
    exists_mul_mem_intCoeffsToOrder v error (by rw [map_sub, ← value_eq]; simp [π])
  exact ⟨s, hs, unit, by simpa [← mul_add, sub_sub] using add_mem mem (mul_mem hs (add_mem hQ c.2))⟩
theorem isCriticalValue_of_forall_sub_mem
    (near : ∀ v : HeightOneSpectrum (𝓞 F), ∃ y, IsCriticalValue n y ∧
    x - y ∈ v.asIdeal ^ criticalValueExponent n v) :
    IsCriticalValue n x :=
  isCriticalValue_of_locally_intCoeffsToOrder fun v =>
    have ⟨y, hy, close⟩ := near v
    ⟨C y, hy, by simpa using C_mem_comap_pow close⟩
structure FewSmallIntegers (S : Finset (𝓞 F)) (k : ℕ) (Y : ℝ) : Prop where
  card_le : S.card ≤ k
  house_le : ∀ x ∈ S, house (x : F) ≤ Y
namespace FewSmallIntegers
variable {S' : Finset (𝓞 F)} {k' : ℕ} {Y Y' : ℝ} (h : FewSmallIntegers S k Y)
include h
theorem mono (hk : k ≤ k') (hY : Y ≤ Y') : FewSmallIntegers S k' Y' :=
  ⟨h.card_le.trans hk, fun x hx => (h.house_le x hx).trans hY⟩
theorem union [DecidableEq (𝓞 F)] (h' : FewSmallIntegers S' k' Y) :
    FewSmallIntegers (S ∪ S') (k + k') Y :=
  ⟨by grw [Finset.card_union_le, h.card_le, h'.card_le],
    Finset.forall_mem_union.2 ⟨h.house_le, h'.house_le⟩⟩
end FewSmallIntegers
def HasInterpolantIn (S : Finset (𝓞 F)) (n k : ℕ) (x : F) (B : ℝ) : Prop :=
  ∃ c ∈ ofDegreeLE ℤ S k, c.Interpolates (↑) n x ∧ houseNorm c ≤ B
end WittVanishing
end
end
