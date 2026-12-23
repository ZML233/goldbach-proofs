import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M103

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- New.Lift.FullNorm.Rules
section
open Function Discrete CatZeroCone NumberField ModP ModP.DigitProfile Module
  LatticeBox
open scoped NNReal RealInnerProductSpace
noncomputable section
section
namespace FiltrationCone
end FiltrationCone
open FiltrationCone
theorem Discrete.DependsOnFinite.exists_sqrt_entropy_add_sub_le {Λ α : Type} [AddCommGroup Λ]
    [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {V : SampleSpace → Λ} {Z : SampleSpace → α}
    (hZ : DependsOnFinite Z) (hV : V.FactorsThrough Z) {δ : ℝ} (pos : 0 < δ) :
    ∃ D S : SampleSpace → Λ, Independent D Z ∧ Independent S Z ∧ √(entropy (D + V - S)) ≤ δ := by
  let ω := finBasis ℤ Λ
  obtain ⟨B, short⟩ := exists_coordLE ω (hZ.of_factorsThrough hV).finite_range
  obtain ⟨K, one_le, large⟩ : ∃ K : ℕ, 1 ≤ K ∧ 2 * √(finrank ℤ Λ) / K ≤ δ :=
    ((Filter.eventually_ge_atTop 1).and
      ((tendsto_const_div_atTop_nhds_zero_nat _).eventually_le_const pos)).exists
  let q := K ^ 4 * B + 1
  obtain ⟨E, hE, apart⟩ := hZ.exists_uniform_independent (Fin (finrank ℤ Λ) → ZMod q)
  let D := boxRep ω ∘ E
  let S := boxRep ω ∘ coordMod ω q ∘ (D + V)
  have flat : UniformMod q (D + V) Z := (uniformMod_boxRep ω hE apart).add hV
  have fills : FillsBox ω q B (D + V) :=
    (fillsBox_boxRep ω hE).add (apart.mono (.comp_left .rfl _) hV) short
  refine ⟨D, S, apart.comp_left _, flat.independent.comp_left (boxRep ω), ?_⟩
  calc √(entropy (D + V - S)) ≤ 2 * √(Fintype.card (Fin (finrank ℤ Λ))) / K :=
        fills.sqrt_entropy_sub_boxRep_le (mod_cast one_le) (by simp [q])
    _ ≤ δ := by rwa [Fintype.card_fin]
variable {F : Type} [Field F] [NumberField F] {κ κ' ι α β : Type} [Fintype κ] [Fintype κ']
  {a b : κ → DigitProfile} {a' : κ' → DigitProfile} {V V' : SampleSpace → κ → 𝓞 F}
  {U : SampleSpace → κ' → 𝓞 F} {Z : SampleSpace → α} {Z' : SampleSpace → β} {ϱ : ℝ≥0}
  {X : FiltrationCone F}
namespace FiltrationCone.HasFullNorm
theorem inner_digitPoint_of_le (h : HasFullNorm X a V) {c} (le : b ≤ a) (le' : c ≤ a) :
    ⟪X.digitPoint b V, X.digitPoint c V⟫ = profileInner b c := by
  rw [← X.isConeEmbedding_reduce.map_inner, (h.of_le le).reduce_digitPoint,
    (h.of_le le').reduce_digitPoint, h.inner_limitDigitFiltration le le']
theorem norm_sq_eq (h : HasFullNorm X a V) : ‖X.digitPoint a V‖ ^ 2 = profileInner a a :=
  (inner_self _).symm.trans (h.inner_digitPoint_of_le le_rfl le_rfl)
theorem norm_eq (h : HasFullNorm X a V) : ‖X.digitPoint a V‖ = profileNorm a := by
  rw [profileNorm, ← h.norm_sq_eq, Real.sqrt_sq (CatZeroCone.norm_nonneg _)]
theorem of_norm_eq (h : HasFullNorm X a V) (hV' : DependsOnFinite V')
    (eq : ‖X.digitPoint a V'‖ = ‖X.digitPoint a V‖) : HasFullNorm X a V' :=
  (hasFullNorm_and_reduce_eq h.isCompactlySupported hV' (by rw [eq, h.norm_sq_eq])).1
theorem absorbsTranslation (h : HasFullNorm X a V) :
    X.AbsorbsTranslation a V (X.reduce (X.digitPoint a V)) :=
  h.reduce_digitPoint ▸ X.absorbsTranslation_limitDigitFiltration h.dependsOnFinite
theorem digitPoint_eq_info_of_isPeriodSum (h : HasFullNorm X a V) {p : ℕ} {e : κ → ℕ}
    (fills : ∀ k, IsPeriodSum p (e k) (a k)) {E : SampleSpace → ∀ k, ZMod (p ^ e k)}
    (flat : Uniform E) (hV : V.FactorsThrough E) : digitPoint a V = info X E := by
  have long : ‖info X E‖ ^ 2 = profileInner a a :=
    norm_info_sq_eq_profileInner X fills flat (by simp [Nat.card_pi])
  have seen : ⟪digitPoint a V, info X E⟫ = profileInner a a := by
    rw [h.inner_digitPoint_info flat hV, profileInner_eq_profileMass fun k => (fills k).eq_one]
  exact eq_of_norm_sq_add_norm_sq_le_two_mul_inner (by linarith [h.norm_sq_eq])
theorem digitPoint_add_coneAdd_of_absorbsTranslation (h : HasFullNorm X a V) {y : X}
    (absorbs : X.AbsorbsTranslation a V' (X.reduce y)) (hV' : DependsOnFinite V')
    (obtuse : ⟪X.digitPoint a V, y⟫ ≤ 0) :
    (ConeAdd.coneAdd (X.digitPoint a (V + V')) y) = (ConeAdd.coneAdd (X.digitPoint a V) y) := by
  have embeds := X.isConeEmbedding_reduce
  replace obtuse : ⟪X.reduce y, X.limitDigitFiltration a V⟫ ≤ 0 := by
    rwa [← h.reduce_digitPoint, embeds.map_inner, inner_comm]
  obtain ⟨sum : HasFullNorm X a (V + V'), limits⟩ :=
    h.add_and_coneAdd_eq_of_absorbsTranslation absorbs hV' obtuse
  refine embeds.isometry.injective ?_
  rw [embeds.map_coneAdd, embeds.map_coneAdd, sum.reduce_digitPoint, h.reduce_digitPoint, limits]
theorem digitPoint_add_coneAdd_info (h : HasFullNorm X a V) (indep : Independent V Z)
    (hV' : V'.FactorsThrough Z) (le : a ≤ ϱ • 1) :
    (ConeAdd.coneAdd (X.digitPoint a (V + V')) (ϱ • info X Z)) = (ConeAdd.coneAdd (X.digitPoint a V) (ϱ • info X Z)) :=
  h.digitPoint_add_coneAdd_of_absorbsTranslation (X.absorbsTranslation_info indep.right hV' le)
    (indep.right.of_factorsThrough hV')
    (indep.inner_nonpos dependsOnVar_digitPoint (dependsOnVar_info.nnreal_smul ϱ))
theorem add_of_independent (h : HasFullNorm X a V) (indep : Independent V V') :
    HasFullNorm X a (V + V') := by
  obtain ⟨ϱ, le⟩ := exists_le_smul_one a
  let ξ := X.reduce (ϱ • info X V')
  have absorbs : X.AbsorbsTranslation a V' ξ := X.absorbsTranslation_info indep.right .rfl le
  have orthogonal : ⟪ξ, X.limitDigitFiltration a V⟫ = 0 :=
    X.inner_limitDigitFiltration_info indep.symm
  exact (h.add_and_coneAdd_eq_of_absorbsTranslation absorbs indep.right orthogonal.le).1
theorem inner_digitPoint_add_nonpos (h : HasFullNorm X a V) (indep : Independent V Z)
    (hV' : V'.FactorsThrough Z) {x : X} (hx : DependsOnVar x Z) :
    ⟪x, digitPoint a (V + V')⟫ ≤ 0 := by
  obtain ⟨ϱ, le⟩ := exists_le_smul_one a
  have on_Z : DependsOnVar (ϱ • info X Z) Z := dependsOnVar_info.nnreal_smul ϱ
  set f := ϱ • info X Z
  rw [← add_le_iff_nonpos_left (b := ⟪x, f⟫)]
  calc ⟪x, digitPoint a (V + V')⟫ + ⟪x, f⟫ ≤ ⟪x, (ConeAdd.coneAdd (digitPoint a V) f)⟫ := by
        grw [inner_add_inner_le, h.digitPoint_add_coneAdd_info indep hV' le]
    _ ≤ ⟪x, f⟫ := by
        simpa only [inner_comm x] using indep.inner_coneAdd_le dependsOnVar_digitPoint on_Z hx
theorem linearMap {γ : DigitProfile} (h : HasFullNorm X (fun _ => γ) V)
    {T : (κ → 𝓞 F) →ₗ[𝓞 F] κ → 𝓞 F} (hT : T.det ≠ 0) : HasFullNorm X (fun _ => γ) (T ∘ V) :=
  h.of_norm_eq (h.dependsOnFinite.comp T)
    (by rw [X.digitPoint_linearMap h.dependsOnFinite hT (by simp)])
theorem chart_comp {γ : DigitProfile} (h : HasFullNorm X (fun _ => γ) V)
    {P : SpectralMeasure.PolynomialCoords κ} (s) : HasFullNorm X (fun _ => γ) (P.chart s ∘ V) :=
  h.linearMap (T := (P.chart s).toLinearMap) (P.chart s).isUnit_det'.ne_zero
theorem isLocalDegreeCondition_digitPoint {P : SpectralMeasure.PolynomialCoords κ} {s}
    (h : HasFullNorm X b (P.chart s ∘ V)) (small : P.HasSmallGaps b) :
    IsLocalDegreeCondition P a V s (profileInner a b) (X.digitPoint b (P.chart s ∘ V)) :=
  ⟨b, _, h.isCompactlySupported, h.absorbsTranslation,
    by simpa using small.forcesLocalParabolicDegree⟩
open ParabolicBundle in
theorem le_inner_fibre_hnFiltration [Fintype ι] {P : SpectralMeasure.PolynomialCoords κ} {u : 𝓞 F}
    (h : HasFullNorm X a (P.chart u ∘ V)) {node : ι → OnePoint (𝓞 F)} {ν : ι ↪ OnePoint F}
    (nodes : ∀ i, ν i = (node i).map (algebraMap _ F)) (off : ↑(u : F) ∉ Set.range ν)
    (interlaced : P.IsChain Interlaced a) {y : ι → X} {d : ι → ℝ}
    (test : ∀ i, IsLocalDegreeCondition P a V (node i) (d i) (y i)) :
    ∑ i, d i - P.orbitDegreeBound a ≤
      ⟪X.digitPoint a (P.chart u ∘ V), (hnFiltration ν y).fibre (u : F)⟫ := by
  rw [← X.isConeEmbedding_reduce.map_inner, h.reduce_digitPoint]
  exact le_inner_reduce_fibre_hnFiltration nodes off interlaced h test
theorem inner_digitPoint (h : HasFullNorm X (a + b) V) :
    ⟪X.digitPoint a V, digitPoint b V⟫ = profileInner a b :=
  h.inner_digitPoint_of_le (by simp) (by simp)
theorem digitPoint_add (h : HasFullNorm X (a + b) V) :
    X.digitPoint (a + b) V = (ConeAdd.coneAdd (digitPoint a V) (digitPoint b V)) := by
  refine X.isConeEmbedding_reduce.isometry.injective ?_
  rw [X.isConeEmbedding_reduce.map_coneAdd, h.reduce_digitPoint, h.limitDigitFiltration_add,
    (h.of_le (by simp)).reduce_digitPoint, (h.of_le (by simp)).reduce_digitPoint]
theorem digitPoint_sumElim (h : HasFullNorm X (Sum.elim a a') (concat V U)) :
    X.digitPoint (Sum.elim a a') (concat V U) = (ConeAdd.coneAdd (digitPoint a V) (digitPoint a' U)) := by
  have split : Sum.elim a a' = Sum.elim a (0 : κ' → _) + Sum.elim (0 : κ → _) a' := by
    simp [← Sum.elim_add_add]
  rw [split] at h ⊢
  rw [h.digitPoint_add, ← X.digitPoint_comp .inl h.dependsOnFinite (by simp),
    ← X.digitPoint_comp .inr h.dependsOnFinite (by simp)]
  rfl
theorem digitPoint_sum {I : Finset ι} {a : ι → κ → DigitProfile}
    (h : HasFullNorm X (∑ i ∈ I, a i) V) :
    X.digitPoint (∑ i ∈ I, a i) V = coneSum I fun i => digitPoint (a i) V := by
  symm
  refine coneSum_induction_on
    (P := fun J x => HasFullNorm X (∑ i ∈ J, a i) V → x = digitPoint (∑ i ∈ J, a i) V) I
    (fun _ => X.digitPoint_zero.symm) (fun i _ J hi x ih full => ?_) h
  rw [Finset.sum_cons] at full ⊢
  rw [ih (full.of_le (by simp)), full.digitPoint_add]
theorem condProj_digitPoint_add_coneAdd_info (h : HasFullNorm X a V') (indep : Independent Z Z')
    (hV : V.FactorsThrough Z) (hV' : V'.FactorsThrough Z') (le : a ≤ ϱ • 1) :
    condProj Z' ((ConeAdd.coneAdd (digitPoint a (V + V')) (ϱ • info X Z))) = digitPoint a V' := by
  rw [add_comm, h.digitPoint_add_coneAdd_info (indep.symm.mono hV' .rfl) hV le, coneAdd_comm]
  exact indep.condProj_coneAdd_eq_right (dependsOnVar_info.nnreal_smul ϱ)
    (dependsOnVar_digitPoint.mono hV')
theorem inner_digitPoint_nonneg (h : HasFullNorm X a V) {x : X} [IsCentered x]
    (hx : IsFinitelySupported x) : 0 ≤ ⟪x, digitPoint a V⟫ := by
  obtain ⟨I, hI⟩ := hx
  let Z := pair (pattern I) V
  have hZ : DependsOnFinite Z := (dependsOnFinite_pattern I).prodMk h.dependsOnFinite
  replace hI : DependsOnVar x Z := hI.pair_left V
  obtain ⟨ϱ, bounded⟩ := exists_le_smul_one a
  suffices ∀ δ > 0, 0 ≤ ⟪digitPoint a V, x⟫ + 2 * ϱ * δ * ‖x‖ by
    simpa [inner_comm] using le_apply_zero this
  intro δ δ_pos
  obtain ⟨D, S, fresh : Independent D Z, indep : Independent S Z, carry⟩ :=
    hZ.exists_sqrt_entropy_add_sub_le (factorsThrough_pair_right ..) δ_pos
  have near : dist (X.digitPoint a (D + V)) (digitPoint a S) ≤ 2 * ϱ * δ := by
    grw [X.dist_digitPoint_le_mul_sqrt_entropy
      (fresh.left.add h.dependsOnFinite) indep.left bounded, carry]
  let n := ϱ • info X D
  have on_D : DependsOnVar n D := dependsOnVar_info.nnreal_smul ϱ
  have absorbed := calc ⟪x, digitPoint a (D + V)⟫
    _ = ⟪x, digitPoint a (D + V)⟫ + ⟪x, n⟫ := by rw [fresh.symm.inner_eq_zero hI on_D, add_zero]
    _ ≤ ⟪x, (ConeAdd.coneAdd (digitPoint a V) n)⟫ := by
        grw [inner_add_inner_le, add_comm D,
          h.digitPoint_add_coneAdd_info fresh.of_pair_right.symm .rfl bounded]
    _ = ⟪digitPoint a V, x⟫ := by
        rw [inner_comm, coneAdd_comm,
          fresh.inner_coneAdd_left on_D (dependsOnVar_digitPoint.pair_right _) hI]
  calc 0 = ⟪digitPoint a S, x⟫ := (indep.inner_eq_zero dependsOnVar_digitPoint hI).symm
    _ ≤ ⟪digitPoint a (D + V), x⟫ + 2 * ϱ * δ * ‖x‖ := inner_le_inner_add_of_dist_le near x
    _ ≤ _ := by grw [inner_comm, absorbed]
theorem digitPoint_add_coneAdd_coneAdd_info (h : HasFullNorm X a V) (indep : Independent V Z)
    (hV' : V'.FactorsThrough Z) (le : a ≤ ϱ • 1) {y : X} [IsCentered y] (hy : DependsOnVar y Z) :
    (ConeAdd.coneAdd (ConeAdd.coneAdd (X.digitPoint a (V + V')) y) (ϱ • info X Z)) = (ConeAdd.coneAdd (X.digitPoint a V) ((ConeAdd.coneAdd y (ϱ • info X Z)))) := by
  have absorbs := h.digitPoint_add_coneAdd_info indep hV' le
  have on_V : DependsOnVar (X.digitPoint a V) V := dependsOnVar_digitPoint
  have hn : DependsOnVar (ϱ • info X Z) Z := dependsOnVar_info.nnreal_smul ϱ
  set x := X.digitPoint a (V + V')
  set n := ϱ • info X Z
  have acute : 0 ≤ ⟪y, x⟫ := (h.add_of_independent (indep.mono .rfl hV')).inner_digitPoint_nonneg
    (hy.isFinitelySupported indep.right)
  have splits : Splits n x y := .of_le <|
    calc ⟪y, (ConeAdd.coneAdd n x)⟫ = ⟪(ConeAdd.coneAdd (digitPoint a V) n), y⟫ := by rw [coneAdd_comm, absorbs, inner_comm]
      _ ≤ ⟪n, y⟫ := indep.inner_coneAdd_le on_V hn hy
      _ ≤ ⟪y, n⟫ + ⟪y, x⟫ := by grw [← acute, add_zero, inner_comm]
  calc (ConeAdd.coneAdd (ConeAdd.coneAdd x y) n) = (ConeAdd.coneAdd (ConeAdd.coneAdd n x) y) := by rw [splits.coneAdd_assoc, coneAdd_comm]
    _ = (ConeAdd.coneAdd (ConeAdd.coneAdd (digitPoint a V) n) y) := by rw [coneAdd_comm n, absorbs]
    _ = (ConeAdd.coneAdd (digitPoint a V) ((ConeAdd.coneAdd y n))) := by rw [indep.coneAdd_assoc on_V hn hy, coneAdd_comm n]
end FiltrationCone.HasFullNorm
variable {R : Type} [CommRing R] {C : SplittingHoms F R κ} {U V T : SampleSpace → R} {p q r : ℕ}
theorem FiltrationCone.HasFullNorm.digitPoint_prod (h : HasFullNorm X (Sum.elim a b) (C.prod ∘ pair V U)) :
    X.digitPoint (Sum.elim a b) (C.prod ∘ pair V U) =
      (ConeAdd.coneAdd (X.digitPoint a (C ∘ V)) (X.digitPoint b (C ∘ U))) :=
  digitPoint_sumElim (V := C ∘ V) h
theorem FiltrationCone.SplittingHoms.digitPoint_add_smul_coneAdd_info (h : HasFullNorm X a (C ∘ V))
    (indep : Independent V Z) (hT : T.FactorsThrough Z) (hq : q ≠ 0) (le : a ≤ 1) :
    (ConeAdd.coneAdd (X.digitPoint a (C ∘ (T + q • V))) (info X Z)) = (ConeAdd.coneAdd (X.digitPoint a (C ∘ V)) (info X Z)) := by
  let W := (q : 𝓞 F) • C ∘ V
  have apart : Independent W Z := indep.comp_left ((q : 𝓞 F) • C ·)
  have same : X.digitPoint a W = X.digitPoint a (C ∘ V) :=
    digitPoint_smul_right h.dependsOnFinite (mod_cast hq)
  have full : HasFullNorm X a W := h.of_norm_eq apart.left congr(‖$same‖)
  have image : C ∘ (T + q • V) = W + C ∘ T := by simp [W, funext_iff, add_comm]
  calc (ConeAdd.coneAdd (X.digitPoint a (C ∘ (T + q • V))) (info X Z))
    _ = (ConeAdd.coneAdd (X.digitPoint a (W + C ∘ T)) (info X Z)) := by rw [image]
    _ = (ConeAdd.coneAdd (X.digitPoint a W) (info X Z)) := by
        simpa using full.digitPoint_add_coneAdd_info (ϱ := 1) apart (hT.comp_left _) (by simpa)
    _ = (ConeAdd.coneAdd (X.digitPoint a (C ∘ V)) (info X Z)) := by rw [same]
namespace FiltrationCone.IsPeriodSum
variable {θ : DigitProfile}
theorem red_digitPoint {𝔭 : IsDedekindDomain.HeightOneSpectrum (𝓞 F)} (h : IsPeriodSum 𝔭.p r θ)
    (hV : UniformMod (𝔭.p ^ r) V Z) :
    𝔭.red (X.digitPoint (fun _ => θ) (C ∘ V)) =
      𝔭.red (info X (coordMod C.basis (𝔭.p ^ r) ∘ V)) := by
  classical
  let ω := C.basis
  let T := (Matrix.of fun k j => C (ω j) k).toLin'
  let N (o k) : 𝓞 F := ω.repr (V o) k
  have det : T.det ≠ 0 := by simpa [T] using C.det_ne_zero
  have image (o k) : C (V o) k = T (N o) k :=
    calc _ = C (∑ j, ω.repr (V o) j • ω j) k := by rw [ω.sum_repr]
      _ = _ := by simp [T, N, Matrix.mulVec, dotProduct, mul_comm]
  have local_N : DependsOnFinite N := hV.dependsOnFinite.comp fun x k => (ω.repr x k : 𝓞 F)
  calc _ = 𝔭.red (X.digitPoint (fun _ => θ) (T ∘ N)) :=
        congrArg (fun U => 𝔭.red (X.digitPoint (fun _ => θ) U)) (funext₂ image)
    _ = 𝔭.red (X.digitPoint (fun _ => θ) N) := by rw [X.digitPoint_linearMap local_N det (by simp)]
    _ = _ := X.red_digitPoint_pi (ZMod.ker_intCastRingHom_pow _) (fun _ => h)
        (hV.dependsOnFinite.comp ω.equivFun) hV.uniform
variable (h : IsPeriodSum p r θ)
include h
theorem hasFullNorm_hom (hV : UniformMod (p ^ r) V Z) :
    HasFullNorm X (fun _ => θ) (C ∘ V) := by
  have := Fact.mk h.prime
  obtain ⟨v, rfl⟩ := exists_prime_above F p
  exact (hasFullNorm_and_reduce_eq_of_red_eq (fun _ => h) (hV.dependsOnFinite.comp _) hV.uniform
    (by simp [Nat.card_fun]) (h.red_digitPoint hV)).1
theorem digitPoint_eq_info {E : SampleSpace → κ → ZMod (p ^ r)} (hE : Uniform E) :
    X.digitPoint (fun _ => θ) (C ∘ boxRep C.basis ∘ E) = info X E :=
  have full := h.hasFullNorm_hom (uniformMod_boxRep _ hE hE.dependsOnFinite.independent_unit)
  full.digitPoint_eq_info_of_isPeriodSum (fun _ => h) hE (.comp_left .rfl (C ∘ boxRep _))
theorem hasFullNorm_val {E : SampleSpace → κ → ZMod (p ^ r)} (hE : Uniform E) :
    HasFullNorm X (fun _ => θ) fun o k => (E o k).val := by
  have := Fact.mk h.prime
  let V := boxRep (Pi.basisFun ℤ κ) ∘ E
  have flat : UniformMod (p ^ r) V := uniformMod_boxRep _ hE hE.dependsOnFinite.independent_unit
  have image : SplittingHoms.intCoordinates F κ ∘ V = fun o k => ((E o k).val : 𝓞 F) := by
    simp [V, funext_iff, boxRep, SplittingHoms.intCoordinates]
  exact image ▸ h.hasFullNorm_hom flat
variable (ha : ∀ k, (a k).IsSupportedIn θ)
include ha
theorem hasFullNorm (hV : UniformMod (p ^ r) V Z) : HasFullNorm X a (C ∘ V) :=
  (h.hasFullNorm_hom hV).of_isSupportedIn ha
theorem digitPoint_add_coneAdd (le : b ≤ a) (uniform : UniformMod (p ^ r) (pair V U)) :
    (ConeAdd.coneAdd (X.digitPoint b (C ∘ (U + V))) (X.digitPoint a (C ∘ V))) =
      (ConeAdd.coneAdd (X.digitPoint b (C ∘ U)) (X.digitPoint a (C ∘ V))) := by
  have hV : HasFullNorm X a (C ∘ V) := h.hasFullNorm ha uniform.fst
  have hb (k) : (b k).IsSupportedIn θ := (ha k).of_le (le k)
  have hU : HasFullNorm X b (C ∘ U) := h.hasFullNorm hb uniform.snd
  have both : HasFullNorm X (Sum.elim a b) (C.prod ∘ pair V U) :=
    h.hasFullNorm (Sum.rec ha hb) uniform
  set x := X.digitPoint a (C ∘ V)
  set y := X.digitPoint b (C ∘ U)
  have pythagoras : ‖(ConeAdd.coneAdd x y)‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
    rw [← both.digitPoint_prod, both.norm_sq_eq, profileInner_sumElim, hV.norm_sq_eq,
      hU.norm_sq_eq]
  have orthogonal : ⟪y, x⟫ = 0 := by linarith [norm_coneAdd_sq x y, inner_comm x y]
  have absorbed : (ConeAdd.coneAdd (X.digitPoint b (C ∘ U + C ∘ V)) x) = (ConeAdd.coneAdd y x) :=
    hU.digitPoint_add_coneAdd_of_absorbsTranslation (hV.absorbsTranslation.of_le le)
      hV.dependsOnFinite orthogonal.le
  rwa [← map_comp_add] at absorbed
variable (hb : ∀ k, (b k).IsSupportedIn θ)
include hb
theorem digitPoint_add (hV : UniformMod (p ^ r) V Z) :
    X.digitPoint (a + b) (C ∘ V) = (ConeAdd.coneAdd (X.digitPoint a (C ∘ V)) (X.digitPoint b (C ∘ V))) :=
  (h.hasFullNorm (fun k => (ha k).add (hb k)) hV).digitPoint_add
theorem inner_digitPoint_eq_profileInner (hV : UniformMod (p ^ r) V Z) :
    ⟪X.digitPoint a (C ∘ V), X.digitPoint b (C ∘ V)⟫ = profileInner a b :=
  (h.hasFullNorm (fun k => (ha k).add (hb k)) hV).inner_digitPoint
end FiltrationCone.IsPeriodSum
end
end
end

-- New.Lift.Height.DigitPoints
section
open NumberField Discrete CatZeroCone ModP
open scoped NNReal
namespace FiltrationCone
variable {F α : Type} [Field F] [NumberField F] {A : FiltrationCone F} {Λ : ℝ≥0} {T : A → ℝ} {y : A}
theorem lipschitzHeight_le_of_independent [hT : IsLocalSum Λ T] {κ β : Type} [Fintype κ]
    {a : κ → DigitProfile} {V W} {U : SampleSpace → β} {Z : SampleSpace → α} (h : A.HasFullNorm a V)
    (known : V.FactorsThrough U) (indep : Independent U Z) (hW : W.FactorsThrough Z)
    [IsCentered y] (hy : DependsOnVar y Z)
    (invariant : ∀ g : LocalPerm, g • U = U → ∀ x, T (g • x) = T x := by simp)
    (acute : 0 ≤ T (info A Z) := by simp) :
    (@lipschitzHeight _ _ _ _) Λ (A.digitPoint a V) T ≤ (@lipschitzHeight _ _ _ _) Λ ((ConeAdd.coneAdd (A.digitPoint a (V + W)) y)) T := by
  obtain ⟨ϱ, bounded⟩ := exists_le_smul_one a
  set ξ := A.digitPoint a V
  set s := (ConeAdd.coneAdd (A.digitPoint a (V + W)) y)
  let o := ϱ • info A Z
  have on_Z : DependsOnVar o Z := dependsOnVar_info.nnreal_smul ϱ
  have on_U : DependsOnVar ξ U := dependsOnVar_digitPoint.mono known
  have projection : condProj U ((ConeAdd.coneAdd s o)) = ξ := by
    rw [h.digitPoint_add_coneAdd_coneAdd_info (indep.mono known .rfl) hW bounded hy, coneAdd_comm,
      indep.symm.condProj_coneAdd_eq_right (hy.coneAdd on_Z) on_U]
  have free : (@lipschitzHeight _ _ _ _) Λ (info A Z) T ≤ -T (info A Z) := by
    simpa [lipschitzHeight_info] using hT.lipschitzHeight_le_sub (Λ := 0) (x := info A Z)
  calc (@lipschitzHeight _ _ _ _) Λ ξ T ≤ (@lipschitzHeight _ _ _ _) Λ ((ConeAdd.coneAdd s o)) T := projection ▸ lipschitzHeight_condProj_le _ invariant
    _ ≤ (@lipschitzHeight _ _ _ _) Λ s T := by
      grw [lipschitzHeight_coneAdd_le, lipschitzHeight_smul, free, ← acute]
      simp
theorem HasFullNorm.lipschitzHeight_coneAdd_le_of_cut {κ : Type} [Fintype κ]
    {a b : κ → DigitProfile} {V W} {θ : ℝ≥0} (h : A.HasFullNorm a V) (hb : A.HasFullNorm b W)
    (sum : A.HasFullNorm (b + a) (V + W)) (level : ∀ k, b k = (b k + a k) ⊓ θ • 1)
    (indep : Independent V W) : (@lipschitzHeight _ _ _ _) Λ ((ConeAdd.coneAdd (A.digitPoint b W) (A.digitPoint a V))) ≤
      (@lipschitzHeight _ _ _ _) Λ (A.digitPoint (b + a) (V + W)) := by
  obtain ⟨_, _, U, E, u, e, joint, rfl, rfl⟩ := indep
  have apart : Independent U E := joint.independent
  obtain ⟨C, le⟩ := exists_le_smul_one (b + a)
  set x := A.digitPoint a (u ∘ U)
  set y := A.digitPoint b (e ∘ E)
  set z := A.digitPoint (b + a) (u ∘ U + e ∘ E)
  have cut : (ConeAdd.coneAdd (ConeAdd.coneAdd z (θ • info A U)) ((θ + C) • info A E)) =
      (ConeAdd.coneAdd ((ConeAdd.coneAdd x (θ • info A U))) ((ConeAdd.coneAdd y ((θ + C) • info A E)))) :=
    (h.lifts_and_coneAdd_info_eq hb sum level (le.trans (by simp [add_smul])) joint
      (.comp_left .rfl u) (.comp_left .rfl e) sum.reduce_digitPoint).2
  have hx : DependsOnVar x U := dependsOnVar_digitPoint_comp
  have hy : DependsOnVar y E := dependsOnVar_digitPoint_comp
  have on_U (θ : ℝ≥0) : DependsOnVar (θ • info A U) U := dependsOnVar_info.nnreal_smul θ
  have on_E : DependsOnVar ((θ + C) • info A E) E := dependsOnVar_info.nnreal_smul _
  have padded := calc (ConeAdd.coneAdd (ConeAdd.coneAdd (ConeAdd.coneAdd z (θ • info A U)) ((θ + C) • info A E)) (C • info A U))
    _ = (ConeAdd.coneAdd ((ConeAdd.coneAdd x ((θ + C) • info A U))) ((ConeAdd.coneAdd y ((θ + C) • info A E)))) := by
        rw [cut, apart.coneAdd_right_comm (hx.coneAdd (on_U _)) (hy.coneAdd on_E) (on_U _),
          coneAdd_smul_coneAdd_smul]
    _ = (ConeAdd.coneAdd (ConeAdd.coneAdd x y) ((θ + C) • info A (pair U E))) := by
        rw [info_pair apart, smul_coneAdd, apart.coneAdd_coneAdd_coneAdd_comm hx hy (on_U _) on_E]
  calc (@lipschitzHeight _ _ _ _) Λ ((ConeAdd.coneAdd y x)) ≤ (@lipschitzHeight _ _ _ _) Λ ((ConeAdd.coneAdd (ConeAdd.coneAdd x y) ((θ + C) • info A (pair U E)))) := by
        rw [coneAdd_comm y]
        exact lipschitzHeight_le_coneAdd_smul_info joint
          ((hx.pair_left E).coneAdd (hy.pair_right U)) _
    _ ≤ (@lipschitzHeight _ _ _ _) Λ z := by
        grw [← padded, lipschitzHeight_coneAdd_le, lipschitzHeight_coneAdd_le,
          lipschitzHeight_coneAdd_le]
        simp [lipschitzHeight_smul, lipschitzHeight_info]
end FiltrationCone
end

-- New.Lift.FullNorm.Interpolation
section
open NumberField Discrete CatZeroCone ModP ParabolicBundle DigitProfile MeasureTheory
  SpectralMeasure
open FiltrationCone Set
open scoped NNReal RealInnerProductSpace
variable {κ : Type} [Fintype κ] {P : PolynomialCoords κ} {a C : κ → DigitProfile}
namespace ModP.SpectralMeasure.PolynomialCoords
variable (P a) in
structure IsInterlacedWithSmallGaps : Prop where
  interlacedWithSmallGaps : P.IsChain Interlaced a
  hasSmallGaps : P.HasSmallGaps a
variable (P a C) in
def IsDegreeBalancedBy : Prop :=
  ∃ (ω : DigitProfile) (d : P.β → ℕ), (∀ x j μ, a x j μ ≠ 0 → μ ≤ ω j μ) ∧
    ∀ x, C (P.coord x) = (x.2 + d x.1 : ℝ≥0) • ω
omit [Fintype κ] in
theorem IsDegreeBalancedBy.rises (h : P.IsDegreeBalancedBy a C) : P.IsChain (· ≤ ·) C := fun i => by
  obtain ⟨ω, d, -, eq⟩ := h
  rw [eq, eq]
  exact smul_le_smul_of_nonneg_right (by simp) zero_le
theorem IsDegreeBalancedBy.forcesLocalParabolicDegree (h : P.IsDegreeBalancedBy a C)
    (compact : IsCompactlySupported a) :
    P.ForcesLocalParabolicDegree a (C ∘ P.rev) (P.orbitDegreeBound a + profileInner a C) := by
  obtain ⟨ω, d, le_step, eq⟩ := h
  obtain @⟨n, l, T, pos, inside⟩ := id compact
  let ω' := ω ⊓ onAllDigits (.ramp T.toNNReal)
  let low (x) := (P.order (P.rev x) : ℝ≥0) • ω'
  let D (x) :=
    (P.order x : ℝ≥0) • ω.excessOver (.ramp T.toNNReal) + (d (P.coord.symm x).1 : ℝ≥0) • ω
  have split : C = low ∘ P.rev + D := by
    ext1 x
    obtain ⟨x, rfl⟩ := P.coord.surjective x
    simp [eq, low, ω', D, ← add_assoc, ← smul_add, inf_add_excessOver, add_smul]
  have gaps : P.HasSmallGaps low := fun i j μ pos => by
    simp [low, ω', Fin.rev_castSucc, Fin.rev_succ, -Fin.val_rev, add_mul, Profile.ramp, pos.le]
  have D_rises : P.IsChain (· ≤ ·) D := fun i => add_le_add (smul_le_smul_of_nonneg_right (by simp) zero_le) (by simp)
  have linear (x j μ) (ne : a x j μ ≠ 0) : (ω' j μ : ℝ) = μ := by
    simpa [ω', (inside x).ramp_eq pos j μ ne] using le_step x j μ ne
  have degree_eq : P.orbitDegreeBound a = profileInner a low - profileInner a (low ∘ P.rev) := by
    simp [orbitDegreeBound_eq linear, low, Function.comp_def]
  refine ⟨low, D, funext fun x => by simp [split], gaps, D_rises, ?_⟩
  rw [degree_eq, split, profileInner_add_right compact]
  linarith
end ModP.SpectralMeasure.PolynomialCoords
namespace FiltrationCone
variable {F : Type} [Field F] [NumberField F] {A : FiltrationCone F}
  {W : SampleSpace → κ → 𝓞 F} {s : 𝓞 F}
theorem fibre_hnFiltration_eq_coneAdd
    (full : ∀ t : 𝓞 F, A.HasFullNorm a (P.chart t ∘ W)) (ha : P.IsInterlacedWithSmallGaps a)
    (hC : P.IsDegreeBalancedBy a C) (compact : IsCompactlySupported C) {u : A}
    (absorbs : A.AbsorbsTranslation C W (A.reduce u))
    (le : ⟪A.digitPoint a (P.chart s ∘ W), u⟫ ≤ profileInner a C) {ι : Type} [Fintype ι]
    {node : ι → 𝓞 F} {ν : Option ι ↪ OnePoint F}
    (integral : ∀ v, ν v = (v.elim .infty (node ·) : OnePoint (𝓞 F)).map (algebraMap _ F))
    (off : ↑(s : F) ∉ range ν) : letI ζ (t : 𝓞 F) := A.digitPoint a (P.chart t ∘ W)
    (hnFiltration ν (·.elim u (ζ <| node ·))).fibre (s : F) = (ConeAdd.coneAdd u ((Fintype.card ι : ℝ≥0) • ζ s)) := by
  let ζ (t : 𝓞 F) := A.digitPoint a (P.chart t ∘ W)
  let y (v : Option ι) := v.elim u (ζ <| node ·)
  set m := Fintype.card ι
  let d := P.orbitDegreeBound a
  let b (v : Option ι) := v.elim (d + profileInner a C) fun _ => profileInner a a
  have reversed : A.AbsorbsTranslation (C ∘ P.rev) (P.chart .infty ∘ W) (A.reduce u) :=
    absorbs.comp (P.chart .infty).toLinearMap (by simp [Pi.single_apply])
  have tests : ∀ v, IsLocalDegreeCondition P a W (v.elim .infty (node ·)) (b v) (y v)
    | none => by
      have contact : P.ForcesLocalParabolicDegree a (C ∘ P.rev) (d + profileInner a C) :=
        hC.forcesLocalParabolicDegree (full s).isCompactlySupported
      exact ⟨C ∘ P.rev, _, compact.comp P.rev, reversed, by simpa [b, y]⟩
    | some i =>
      (full (node i)).isLocalDegreeCondition_digitPoint ha.hasSmallGaps
  have norm_eq (t) : ‖ζ t‖ = profileNorm a := (full t).norm_eq
  let h := (hnFiltration ν y).fibre (s : F)
  have gain := calc ⟪ζ s, u⟫ + m * ‖ζ s‖ ^ 2
    _ ≤ profileInner a C + m * profileInner a a := by grw [le, (full s).norm_sq_eq]
    _ = ∑ v, b v - d := by simp [b, m, add_assoc]
    _ ≤ ⟪ζ s, h⟫ :=
      (full s).le_inner_fibre_hnFiltration integral off ha.interlacedWithSmallGaps tests
  have near : dist h u ≤ m * ‖ζ s‖ := by
    simpa [m, norm_eq] using dist_fibre_hnFiltration_elim_le (ζ <| node ·) (s : F) ν u
  exact eq_coneAdd_smul_of_dist_le near gain
theorem HasFullNorm.fibre_hnFiltration_eq_digitPoint {γ} (full : A.HasFullNorm (fun _ => γ) W)
    (le : ∀ x, a x ≤ γ) (C_le : ∀ x, C x ≤ γ) (ha : P.IsInterlacedWithSmallGaps a)
    (hC : P.IsDegreeBalancedBy a C) {ι : Type} [Fintype ι] {node : ι → 𝓞 F}
    {ν : Option ι ↪ OnePoint F}
    (integral : ∀ v, ν v = (v.elim .infty (node ·) : OnePoint (𝓞 F)).map (algebraMap _ F))
    (off : ↑(s : F) ∉ range ν) :
    (hnFiltration ν (fun v => A.digitPoint (v.elim C fun _ => a)
      (P.chart (v.elim 0 node : 𝓞 F) ∘ W))).fibre (s : F) =
      A.digitPoint (C + (Fintype.card ι : ℝ≥0) • a) (P.chart s ∘ W) := by
  let u := A.digitPoint C W
  let ζ (t : 𝓞 F) := A.digitPoint a (P.chart t ∘ W)
  set m := (Fintype.card ι : ℝ≥0)
  have shifted (t : 𝓞 F) : A.digitPoint C (P.chart t ∘ W) = u :=
    A.digitPoint_linearMap full.dependsOnFinite (P.chart (.some t)).isUnit_det'.ne_zero
      (P.le_of_chart_ne_zero t hC.rises)
  have data : ∀ v : Option ι, A.digitPoint (v.elim C fun _ => a)
      (P.chart (v.elim 0 node : 𝓞 F) ∘ W) = v.elim u fun i => ζ (node i)
    | none => shifted _
    | some _ => rfl
  have full_a (t : 𝓞 F) : A.HasFullNorm a (P.chart t ∘ W) := (full.chart_comp _).of_le le
  have full_C : A.HasFullNorm C W := full.of_le C_le
  have sum_le (x) : C x + m • a x ≤ (1 + m) • γ := by grw [C_le, le, add_smul, one_smul]
  have full_sum : A.HasFullNorm (C + m • a) (P.chart s ∘ W) :=
    (full.chart_comp _).of_le_smul sum_le
  have product : ⟪ζ s, u⟫ = profileInner a C :=
    shifted s ▸ (full.chart_comp _).inner_digitPoint_of_le le C_le
  simp only [data]
  calc _ = (ConeAdd.coneAdd u (m • ζ s)) := fibre_hnFiltration_eq_coneAdd full_a ha hC full_C.isCompactlySupported
        full_C.absorbsTranslation product.le integral off
    _ = _ := by rw [full_sum.digitPoint_add, A.digitPoint_smul, shifted]
end FiltrationCone
end

-- New.WittVanishing.DigitHeight.DivisorPairing
section
open NumberField Discrete CatZeroCone CatZeroCone.Ultralimit ModP Filter
  Topology ParabolicBundle Finset MetricLattice
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace FiltrationCone
variable {F : Type} [Field F] [NumberField F] {A : FiltrationCone F} {Λ G : ℝ≥0}
    {x y y' z w η : A}
variable (A) in
def divisorPairing (u : 𝓞 F) : BusemannPairing A ((normalizedLogAbsNorm ((u : 𝓞 F) : F))) :=
  (A.pairing u).atScales NNReal.factorial_pos
theorem divisorPairing_pair {u : 𝓞 F} {s} (subset : (divisor u).support ⊆ s) (y x : A) :
    (A.divisorPairing u).pair y x =
      ∑ 𝔭 ∈ s, 𝔭.normalizedLogNorm * 𝔭.pairing.pair y (divisor u 𝔭 • x) := by
  let global (k : ℕ) :=
    (A.pairing u).pair (y.out k) ((k.factorial : ℝ≥0) • x.out k) / (k.factorial : ℝ≥0)
  let atPrime (𝔭) (k : ℕ) := (A.lattices 𝔭).pairing.pair (y.out k)
    ((k.factorial : ℝ≥0) • divisor u 𝔭 • x.out k) / (k.factorial : ℝ≥0)
  have global_limit : Tendsto global _ (𝓝 ((A.divisorPairing u).pair y x)) :=
    (A.pairing u).tendsto_atScales NNReal.factorial_pos y.represents_out x.represents_out
  have prime_limit (𝔭) : Tendsto (atPrime 𝔭) _ (𝓝 (𝔭.pairing.pair y (divisor u 𝔭 • x))) :=
    (A.lattices 𝔭).pairing.tendsto_atScales NNReal.factorial_pos y.represents_out
      (x.represents_out.smul _)
  have terms (k) : global k = ∑ 𝔭 ∈ s, 𝔭.normalizedLogNorm * atPrime 𝔭 k := by
    simp only [global, atPrime, A.pair_eq_of_subset subset, GlobalLattices.pair, sum_div,
      RankModule.Filtration.pow_unit, mul_div_assoc, smul_comm (divisor u _)]
  exact tendsto_nhds_unique (global_limit.congr terms)
    (tendsto_finsetSum _ fun 𝔭 _ => (prime_limit 𝔭).const_mul _)
theorem divisorPairing_localPerm_smul (v : 𝓞 F) {g : LocalPerm} (fixed : g • x = x) (y) :
    (A.divisorPairing v).pair (g • y) x = (A.divisorPairing v).pair y x := by
  simp only [divisorPairing_pair subset_rfl, ← pairing_localPerm_smul _ g y,
    smul_comm g, fixed]
theorem excess_shift_left (v : 𝓞 F) (c : ℝ) :
    (A.divisorPairing v).excess (y.shift c) η = (A.divisorPairing v).excess y η := by
  simp only [BusemannPairing.excess, divisorPairing, FiltrationPairing.atScales_shift_left,
    inner_comm _ η, inner_shift]
  ring
theorem excess_add_excess {u v v' : 𝓞 F} (coprime : IsCoprime v v')
    (ne : u * v * v' ≠ 0) (y x : A) :
    letI e (c) := (A.divisorPairing c).excess y x
    e (u * v) + e (u * v') = e u + e (u * v * v') := by
  classical
  let C : Finset (𝓞 F) := {u * v, u * v', u, u * v * v'}
  let s := C.biUnion (divisor · |>.support)
  have excess (c) (mem : c ∈ C) : (A.divisorPairing c).excess y x =
      ∑ 𝔭 ∈ s, 𝔭.normalizedLogNorm * 𝔭.pairing.excess y (divisor c 𝔭 • x) := by
    have subset : _ ⊆ s := subset_biUnion_of_mem _ mem
    simp [BusemannPairing.excess, divisorPairing_pair subset,
      normalizedLogAbsNorm_eq_sum_of_subset subset,
      CatZeroCone.inner_smul_right, mul_sub, sum_mul, mul_assoc]
  simp (disch := simp [C]) only [excess, ← sum_add_distrib]
  obtain ⟨⟨hu, hv⟩, hv'⟩ : (u ≠ 0 ∧ v ≠ 0) ∧ v' ≠ 0 := by simpa [not_or] using ne
  refine sum_congr rfl fun 𝔭 _ => ?_
  obtain zero | zero := coprime.divisor_eq_zero_or 𝔭 <;> simp [divisor_mul, add_comm, *]
theorem mul_relVal_le_submodularGap_inner {c c' : ℝ} (le : y ≤ z.shift c)
    (inf_le : (y ⊔ y') ⊓ z.shift c' ≤ y') :
    (c' - c) * relVal y y' ≤ submodularGap (⟪·, z⟫) y y' := by
  let b := BusemannPairing.ofPoint (0 : A)
  have pair (x w) : b.pair x w = ⟪x, w⟫ := by simp [b, BusemannPairing.ofPoint]
  have slope := b.mul_relVal_le_submodularGap
    (mono := fun le => by simpa only [pair] using monotone_inner_sub le)
    (shift := by simp [pair, inner_shift]) le (sup_le := le_rfl) inf_le
  simpa [BusemannPairing.excess, BusemannPairing.defect, pair, inner_self] using slope
theorem isLocalSum_divisorPairing_add {v v' : 𝓞 F} (coprime : IsCoprime v v') {x' : A}
    (le : (normalizedLogAbsNorm ((v : 𝓞 F) : F)) * ‖x‖ + (normalizedLogAbsNorm ((v' : 𝓞 F) : F)) * ‖x'‖ ≤ G) :
    IsLocalSum G fun y => (A.divisorPairing v).pair y x + (A.divisorPairing v').pair y x' := by
  classical
  let s := (divisor v).support ∪ (divisor v').support
  obtain ⟨left, right⟩ : _ ⊆ s ∧ _ ⊆ s := union_subset_iff.1 subset_rfl
  let ζ (𝔭) := (ConeAdd.coneAdd (divisor v 𝔭 • x) (divisor v' 𝔭 • x'))
  have additive (f : A → ℝ) (zero : f 0 = 0) (𝔭) :
      f (ζ 𝔭) = f (divisor v 𝔭 • x) + f (divisor v' 𝔭 • x') := by
    obtain unit | unit := coprime.divisor_eq_zero_or 𝔭 <;> simp [ζ, unit, zero, zero_smul]
  have norms : ∑ 𝔭 ∈ s, 𝔭.normalizedLogNorm * ‖ζ 𝔭‖ = (normalizedLogAbsNorm ((v : 𝓞 F) : F)) * ‖x‖ + (normalizedLogAbsNorm ((v' : 𝓞 F) : F)) * ‖x'‖ := by
    rw [normalizedLogAbsNorm_eq_sum_of_subset left, normalizedLogAbsNorm_eq_sum_of_subset right]
    simp [additive norm, CatZeroCone.norm_smul, mul_add, sum_add_distrib, sum_mul, mul_assoc]
  have pairs (y) : (A.divisorPairing v).pair y x + (A.divisorPairing v').pair y x' =
      ∑ 𝔭 ∈ s, 𝔭.normalizedLogNorm * 𝔭.pairing.pair y (ζ 𝔭) := by
    rw [divisorPairing_pair left, divisorPairing_pair right]
    simp only [additive _ (BusemannPairing.zero_right ..), mul_add, sum_add_distrib]
  exact ⟨s, ζ, norms.trans_le le, funext pairs⟩
theorem isLocalSum_divisorPairing {v : 𝓞 F} (le : (normalizedLogAbsNorm ((v : 𝓞 F) : F)) * ‖x‖ ≤ G) :
    IsLocalSum G ((A.divisorPairing v).pair · x) := by
  simpa [BusemannPairing.zero_right] using
    isLocalSum_divisorPairing_add isCoprime_one_right (x' := 0) (by simpa)
theorem excess_le_add_sqrt {v : 𝓞 F} (le : 2 * ((normalizedLogAbsNorm ((v : 𝓞 F) : F)) * ‖z‖) ≤ Λ) :
    (A.divisorPairing v).excess y z ≤
      lipschitzHeight Λ y + ‖y‖ * √((normalizedLogAbsNorm ((v : 𝓞 F) : F)) * (2 * lipschitzHeight Λ z)) := by
  set b := A.divisorPairing v
  let H (w : A) := lipschitzHeight Λ w
  have moved : IsLocalSum (Λ / 2) (b.pair · z) :=
    isLocalSum_divisorPairing ((le_div_iff₀' two_pos).2 le)
  have quadratic (w) : b.excess w z ≤ H w + H z + (normalizedLogAbsNorm ((v : 𝓞 F) : F)) * (‖w‖ ^ 2 / 2) := by
    have product : lipschitzHeight 0 ((ConeAdd.coneAdd w z)) - b.pair ((ConeAdd.coneAdd w z)) z ≤
        H w - b.pair w z + (H z - b.pair z z) := by
      simpa [H, mul_div_cancel₀] using moved.lipschitzHeight_coneAdd_sub_le (Λ := 0)
    have growth : b.pair ((ConeAdd.coneAdd w z)) z ≤ b.pair z z + (normalizedLogAbsNorm ((v : 𝓞 F) : F)) * (⟪w, z⟫ + ‖w‖ ^ 2 / 2) :=
      b.pair_coneAdd_le w z
    unfold BusemannPairing.excess
    linarith [lipschitzHeight_nonneg (Λ := 0) (x := (ConeAdd.coneAdd w z))]
  have scaled (t : ℝ≥0) : t * b.excess y z ≤ t * H y + H z + (normalizedLogAbsNorm ((v : 𝓞 F) : F)) * ((t * ‖y‖) ^ 2 / 2) := by
    simpa [H, BusemannPairing.excess, b.smul_left, CatZeroCone.inner_smul_left, mul_sub,
      lipschitzHeight_smul, CatZeroCone.norm_smul, mul_left_comm] using quadratic (t • y)
  have height_nonneg : 0 ≤ 2 * H z := mul_nonneg zero_le_two lipschitzHeight_nonneg
  have squares (t : ℝ≥0) :
      2 * (t * (b.excess y z - H y)) ≤ (t * (‖y‖ * √((normalizedLogAbsNorm ((v : 𝓞 F) : F))))) ^ 2 + √(2 * H z) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt b.weight_nonneg, Real.sq_sqrt height_nonneg]
    linarith [scaled t]
  rw [← sub_le_iff_le_add', Real.sqrt_mul b.weight_nonneg, ← mul_assoc]
  exact Real.le_mul_of_forall_two_mul_le_sq_add_sq (by positivity [CatZeroCone.norm_nonneg y])
    (by positivity) squares
end FiltrationCone
end
end

-- New.WittVanishing.DigitHeight.ProjectionsAndTails
section
open NumberField Discrete CatZeroCone CatZeroCone.Ultralimit ModP Filter
  Topology ParabolicBundle Finset
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace ModP
theorem monotone_condProj {X : Type*} {α : Type} [CatZeroCone X] [Lattice X]
    [IsSortingLattice X 2] [MulAction LocalPerm X] [IsIsometricSMul LocalPerm X]
    [SMulCommClass LocalPerm ℝ≥0 X] (mono : ∀ g : LocalPerm, Monotone (g • · : X → X))
    (Z : SampleSpace → α) : Monotone (condProj Z : X → X) := by
  intro u v le
  set p := condProj Z u
  set q := condProj Z v
  obtain ⟨join, meet⟩ : DependsOnVar (p ⊔ q) Z ∧ DependsOnVar (p ⊓ q) Z :=
    forall₂_and.1 fun g hg => by
      simpa only [p, q, dependsOnVar_condProj Z _ g hg] using IsSortingLattice.map_sup_and_inf
        (mono g) (fun _ _ => (dist_smul ..).le) (dist_smul g p q).ge
  have sorted : dist u (p ⊓ q) ^ 2 + dist v (p ⊔ q) ^ 2 ≤ dist u p ^ 2 + dist v q ^ 2 := by
    simpa only [inf_of_le_left le, sup_of_le_right le] using
      IsSortingLattice.sort u p v q
  have nearer : dist u (p ⊓ q) ^ 2 ≤ dist u p ^ 2 := by
    grw [join.dist_condProj_le v] at sorted
    linarith
  exact inf_eq_left.1 (meet.eq_condProj_of_dist_le (le_of_sq_le_sq nearer dist_nonneg))
open RealFiltration in
theorem condProj_shift {K α : Type} [Field K] {G : GaussianModel K} (Z : SampleSpace → α)
    (x : G.M.Filtration) (c : ℝ) : condProj Z (x.shift c) = (condProj Z x).shift c := by
  suffices condProj Z ((ConeAdd.coneAdd x (const c))) = (ConeAdd.coneAdd (condProj Z x) (const c)) by simpa only [coneAdd_const]
  have fixed (c) : DependsOnVar (const c : G.M.Filtration) Z := fun _ _ => map_const _ c
  exact (fixed c).condProj_coneAdd_of_inner_eq_neg (fixed (-c)) (by simp [inner_const_right])
end ModP
namespace FiltrationCone
variable {F α κ : Type} [Field F] [NumberField F] [Fintype κ] {A : FiltrationCone F}
  {a : κ → DigitProfile} {V : SampleSpace → κ → 𝓞 F} {Z : SampleSpace → α}
open RealFiltration
theorem monotone_localPerm_smul (g : LocalPerm) : Monotone (g • · : A → A) :=
  monotone_of_represents (·.group_smul g) fun _ _ le i => map_mono _ (le i)
theorem dist_condProj_coneAdd_truncate_le {u f f' : A} (zero : condProj Z u = 0) {R : ℝ≥0}
    (mem : f' ∈ Set.Icc (ofConst _ (const (-R))) (ofConst _ (const R))) :
    dist (condProj Z ((ConeAdd.coneAdd u f))) ((condProj Z ((ConeAdd.coneAdd u f))).truncate R) ≤ 2 * dist f f' := by
  set x := condProj Z ((ConeAdd.coneAdd u f))
  let y := condProj Z ((ConeAdd.coneAdd u f'))
  let γ (c) : A := ofConst _ (const c)
  have fixed (c) : DependsOnVar (γ c) Z := fun g _ => by
    rw [← ofConst_group_smul, show g • const c = const c from map_const _ c]
  have linear (w : A) (c) : ⟪w, γ c⟫ = c * w.mean := by
    simpa [Ultralimit.shift] using w.inner_shift 0 c
  have constant (c) : condProj Z ((ConeAdd.coneAdd u (γ c))) = γ c := by
    rw [(fixed c).condProj_coneAdd_of_inner_eq_neg (fixed (-c)) (by simp [linear]), zero,
      zero_coneAdd]
  have between {g g' : A} (le : g ≤ g') : condProj Z ((ConeAdd.coneAdd u g)) ≤ condProj Z ((ConeAdd.coneAdd u g')) :=
    monotone_condProj monotone_localPerm_smul Z (Ultralimit.monotone_coneAdd u le)
  have upper : y ≤ γ R := constant R ▸ between mem.2
  have lower : γ (-R) ≤ y := constant (-R) ▸ between mem.1
  have bounded : y.truncate R = y := by
    rw [Ultralimit.truncate, inf_of_le_left upper, sup_of_le_left lower]
  have near : dist x y ≤ dist f f' := by
    grw [dist_condProj_condProj_le, dist_coneAdd_coneAdd_le]
    simp
  calc dist x (x.truncate R) ≤ dist x y + dist (x.truncate R) (y.truncate R) := by
        grw [bounded, dist_triangle_right x _ y]
    _ ≤ _ := by grw [Ultralimit.dist_truncate_le, near, two_mul]
theorem dist_info_truncate_le (hZ : Uniform Z) (r : ℝ≥0) :
    dist (info A Z) ((info A Z).truncate r) ≤
      Real.exp ((2 ^ 17 * Real.log (Nat.card α) + 5 - r) / 2) := by
  obtain ⟨g, I, reads⟩ := hZ.exists_ker_eq_ker_smul
  let x := A.filtration (g • .block 1 I)
  have limit : Represents (fun _ => x) (info A Z) := info_eq_point (X := A) reads ▸ .const x
  have norm_eq : ‖x‖ ^ 2 = Real.log (Nat.card α) := by
    simpa [hZ.norm_info_sq] using limit.tendsto_norm.pow 2
  have tail : dist x (x.truncate r) ^ 2 ≤ Real.exp (2 ^ 17 * ‖x‖ ^ 2 + 5 - r) :=
    A.dist_truncate_sq_le _ r
  rw [← norm_eq, Real.exp_half]
  exact le_of_tendsto' (limit.tendsto_dist (limit.truncate r)) fun _ => Real.le_sqrt_of_sq_le tail
theorem HasFullNorm.dist_truncate_le (h : A.HasFullNorm a V) {n : ℕ} {ϱ R : ℝ≥0}
    (bounded : ∀ k, a k ≤ ϱ • .window n 2⁻¹ (3 / 2)) (t : ℕ)
    (le : ϱ * (2 ^ 18 * (Fintype.card κ * n) + 5 + 2 * t) ≤ (R : ℝ)) :
    dist (A.digitPoint a V) ((A.digitPoint a V).truncate R) ≤ 2 * ϱ * Real.exp (-t) := by
  classical
  obtain ⟨E, hE, fresh⟩ := h.dependsOnFinite.exists_uniform_independent (κ → ZMod (3 ^ n))
  let φ (e : κ → ZMod (3 ^ n)) (k) : 𝓞 F := (e k).val
  have noise : A.HasFullNorm a (φ ∘ E) :=
    ((isPeriodSum_period Nat.prime_three (t := 2⁻¹) (by simp) n).hasFullNorm_val hE).of_le_smul
      (by simpa using! bounded)
  have entropy_le := calc Real.log (Nat.card (κ → ZMod (3 ^ n)))
    _ = Fintype.card κ * (n * Real.log 3) := by simp
    _ ≤ Fintype.card κ * (n * (3 - 1)) := by grw [Real.log_le_sub_one_of_pos three_pos]
  let u := A.digitPoint a (φ ∘ E + V)
  let f := info A E
  have obtuse := calc ‖condProj V u‖ ^ 2
    _ = ⟪condProj V u, u⟫ := by rw [inner_comm, inner_condProj_self]
    _ ≤ 0 := noise.inner_digitPoint_add_nonpos (fresh.comp_left φ) .rfl (dependsOnVar_condProj V u)
  have hidden : condProj V u = 0 := by simpa [norm_def] using obtuse
  have le_const : a ≤ ϱ • 1 := fun k => by
    grw [bounded, DigitProfile.window_le_one]
    rfl
  have recovered : condProj V ((ConeAdd.coneAdd u (ϱ • f))) = A.digitPoint a V :=
    h.condProj_digitPoint_add_coneAdd_info fresh (.comp_left .rfl φ) .rfl le_const
  let r : ℝ≥0 := 2 ^ 18 * (Fintype.card κ * n) + 5 + 2 * t
  have tail : dist f (f.truncate r) ≤ Real.exp (-t) :=
    (dist_info_truncate_le hE r).trans (Real.exp_le_exp.2 (by push_cast [r]; linarith))
  rw [← recovered]
  calc _ ≤ 2 * dist (ϱ • f) (ϱ • f.truncate r) :=
        dist_condProj_coneAdd_truncate_le hidden (f.smul_truncate_mem_Icc le)
    _ ≤ _ := by grw [dist_smul_smul, tail, mul_assoc]
end FiltrationCone
end
end

-- New.WittVanishing.DigitHeight.Scales
section
open NumberField Module ModP Finset ParabolicBundle CatZeroCone Discrete
open Real (exp log)
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace DigitHeight
variable {F : Type} [Field F] [NumberField F] {n : ℕ}
variable (F n) in
structure HeightScales extends FiltrationCone F where
  L : ℕ
  J : ℝ
  depth_pos : 0 < n
  le_L : 1000 * n ≤ L
  log_finrank_le : log (finrank ℚ F) ≤ L
  J_le_exp : J ≤ exp (L ^ 2)
  le_J : L ^ (2 ^ 21 * n) ≤ J
theorem exists_heightScales {z : ℕ} {J : ℝ} (hn : 0 < n) (hz : 2 ^ 21 * n ≤ z)
    (hJ : (z * (1 + log (finrank ℚ F))) ^ (2 ^ 21 * n) ≤ J) :
    ∃ S : HeightScales F n, z ≤ S.L ∧ S.J = J := by
  set N := 2 ^ 21 * n
  let L := N.nthRoot ⌊J⌋₊
  have le : L ^ N ≤ J := mod_cast
    (Nat.le_floor_iff (hJ.trans' (by positivity))).1 (Nat.pow_nthRoot_le (by omega))
  have lt : J < (L + 1) ^ N := mod_cast Nat.lt_of_floor_lt (Nat.lt_pow_nthRoot_add_one (by omega) _)
  have mul_lt : z * (1 + log (finrank ℚ F)) < L + 1 :=
    lt_of_pow_lt_pow_left₀ N (by positivity) (hJ.trans_lt lt)
  have z_le : z ≤ L := by
    grw [← one_le_one_add_log_finrank, mul_one] at mul_lt
    exact Nat.le_of_lt_succ (mod_cast mul_lt)
  have log_le : log (finrank ℚ F) ≤ L := by
    grw [← show 1 ≤ z by omega, Nat.cast_one] at mul_lt
    linarith
  have J_le := calc J
    _ ≤ exp L ^ N := by grw [lt, Real.add_one_le_exp]
    _ ≤ exp (L ^ 2) := by grw [← Real.exp_nat_mul, show N ≤ L from hz.trans z_le, sq]
  have ⟨A⟩ := AdelicModel.nonempty F
  exact ⟨⟨⟨A⟩, L, J, hn, by omega, log_le, J_le, le⟩, z_le, rfl⟩
namespace HeightScales
variable (S : HeightScales F n)
def W : ℕ := S.L ^ (32 * n)
def U : ℕ := S.W ^ 16
def θ : ℝ := S.J / S.U ^ 8
theorem L_pos : 0 < S.L := by lia [S.le_L, S.depth_pos]
theorem W_pos : 0 < S.W := pow_pos S.L_pos _
theorem U_pos : 0 < S.U := pow_pos S.W_pos _
theorem pow_le_W {y : ℝ} (le : y ≤ S.L ^ 32) (nonneg : 0 ≤ y := by positivity) : y ^ n ≤ S.W := by
  grw [le, W, Nat.cast_pow, pow_mul]
def scales : Magnitudes ![1000, 1, 1] where
  var := ![S.L, S.W / S.L ^ 32, S.J / (S.U ^ 64) ^ 64]
  le_var := by
    have L_pos := S.L_pos
    have U_pos := S.U_pos
    have le_W : (S.L : ℝ) ^ 32 ≤ S.W :=
      mod_cast Nat.pow_le_pow_right L_pos (Nat.le_mul_of_pos_right 32 S.depth_pos)
    have le_J : ((S.U : ℝ) ^ 64) ^ 64 ≤ S.J := by
      simp only [U, W, Nat.cast_pow, ← pow_mul]
      exact S.le_J.trans_eq' (congrArg _ (by ring))
    have le_L : 1000 ≤ S.L := by lia [S.le_L, S.depth_pos]
    simpa (disch := positivity) [Fin.forall_fin_succ, le_div_iff₀, le_W, le_J] using le_L
instance : S.scales.IsMonomial S.L 1 (Pi.single 0 1) := S.scales.isMonomial_var 0
instance {c e} [S.scales.IsBoundedBy (S.L / 1000) c e] : S.scales.IsBoundedBy n c e :=
  S.scales.boundedBy_of_nonneg_of_le (x := S.L / 1000)
    ((le_div_iff₀' (by norm_num)).2 (mod_cast S.le_L))
instance : S.scales.IsMonomial S.W 1 ![32, 1, 0] := S.scales.isMonomial_of_var_eq 1 (S.L ^ 32)
instance : S.scales.IsMonomial S.U 1 (16 • ![32, 1, 0]) := by
  simpa only [U, Nat.cast_pow, one_pow] using
    (inferInstance : S.scales.IsMonomial ((S.W : ℝ) ^ 16) _ _)
instance : S.scales.IsMonomial S.J 1 ![2 ^ 21, 2 ^ 16, 1] :=
  S.scales.isMonomial_of_var_eq 2 ((S.U ^ 64) ^ 64)
instance {c e} [h : S.scales.IsMonomial (S.J / S.U ^ 8) c e] : S.scales.IsMonomial S.θ c e := h
theorem J_pos : 0 < S.J := S.scales.pos_of_isMonomial
theorem pos_of_le_mul_log {t₀ : ℕ} (le : S.J ≤ S.W ^ 4 * log t₀) : 0 < t₀ :=
  t₀.pos_of_ne_zero fun zero => S.J_pos.not_ge (by simpa [zero] using le)
def Λ : ℝ≥0 := ⟨S.U ^ 32 * S.J, by positivity [S.J_pos]⟩
instance {c e} [h : S.scales.IsMonomial (S.U ^ 32 * S.J) c e] : S.scales.IsMonomial S.Λ c e := h
theorem sq_le_exp {y : ℝ} (le : 2 * S.L ^ 2 ≤ y) : S.J ^ 2 ≤ exp y := by
  have J_pos := S.J_pos
  grw [S.J_le_exp, ← Real.exp_nat_mul, ← le, Nat.cast_two]
theorem exists_isCoprime_mul_log_mem_Icc {M : 𝓞 F} (hM : M ≠ 0)
    (le : house (M : F) ≤ exp (S.J ^ 2)) :
    ∃ t₀ : ℕ, IsCoprime (t₀ : 𝓞 F) M ∧ S.W ^ 4 * log t₀ ∈ Set.Icc S.J (2 * S.J) := by
  have large := calc 100
    _ ≤ S.J ^ 2 := S.scales.le_monomial
    _ ≤ exp (S.J / S.W ^ 4) := S.sq_le_exp S.scales.le_monomial
  have small := calc finrank ℚ F * log (exp (S.J ^ 2))
    _ ≤ exp S.L * exp (2 * S.L ^ 2) := by
        grw [Real.log_exp, Real.le_exp_of_log_le S.log_finrank_le, S.sq_le_exp le_rfl]
    _ ≤ exp (S.J / S.W ^ 4) := by
        rw [← Real.exp_add, Real.exp_le_exp]
        exact S.scales.le_monomial
  obtain ⟨t₀, coprime, lower, upper⟩ := exists_isCoprime_mem_Ioc hM le large small
  have W_pos : (0 : ℝ) < S.W ^ 4 := S.scales.pos_of_isMonomial
  refine ⟨t₀, coprime, ?_, ?_⟩
  · grw [← lower, Real.log_exp, mul_div_cancel₀ _ W_pos.ne']
  · grw [upper, Real.log_pow, Real.log_exp, mul_left_comm, mul_div_cancel₀ _ W_pos.ne',
      Nat.cast_two]
    linarith
abbrev ht (x : S.toFiltrationCone) : ℝ := FiltrationCone.lipschitzHeight S.Λ x
variable {S} {w η : S.toFiltrationCone} {u : 𝓞 F}
variable (η) in
structure HasNegligibleHeight : Prop where
  ht_le : S.ht η ≤ S.J / S.U ^ 24
  norm_le : ‖η‖ ≤ S.U ^ 2
open FiltrationCone in
theorem HasNegligibleHeight.excess_le (low : HasNegligibleHeight η)
    (hu : normalizedLogAbsNorm (u : F) ≤ S.U * S.J) {Λ : ℝ≥0} (hΛ : S.U ^ 4 * S.J ≤ Λ) :
    (S.divisorPairing u).excess w η ≤ lipschitzHeight Λ w + S.J / S.U ^ 11 * ‖w‖ := by
  have J_pos := S.J_pos
  let M : ℝ≥0 := ⟨S.U ^ 4 * S.J, by positivity⟩
  have lipschitz : 2 * (normalizedLogAbsNorm (u : F) * ‖η‖) ≤ M := by
    have nonneg := norm_nonneg η
    grw [hu, low.norm_le]
    exact S.scales.le_monomial (y := S.U ^ 4 * S.J)
  have root : √(normalizedLogAbsNorm (u : F) * (2 * lipschitzHeight M η)) ≤ S.J / S.U ^ 11 := by
    have nonneg : 0 ≤ lipschitzHeight M η := lipschitzHeight_nonneg
    rw [Real.sqrt_le_left (by positivity)]
    grw [hu, (lipschitzHeight_mono (S.scales.le_monomial (y := S.Λ))).trans low.ht_le]
    exact S.scales.le_monomial
  grw [excess_le_add_sqrt lipschitz, lipschitzHeight_mono (Λ := M) hΛ,
    mul_le_mul_of_nonneg_left root (norm_nonneg w), mul_comm]
end HeightScales
end DigitHeight
end
end

-- New.WittVanishing.DigitHeight.DigitUniformTuple
section
open NumberField Discrete CatZeroCone Finset ModP FiltrationCone
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace DigitHeight
namespace HeightScales
open DigitWeight
variable {F : Type} [Field F] [NumberField F] {n : ℕ} (S : HeightScales F n) {σ τ β : Type}
  [Fintype σ] [Fintype τ] {Z : SampleSpace → β}
variable (σ) in
structure DigitUniformTuple where
  toFun : SampleSpace → σ → 𝓞 F
  hasFullNorm : S.HasFullNorm (fun _ => .window n 2⁻¹ (3 / 2)) toFun
variable {S} in
theorem DigitUniformTuple.ext  {x y : S.DigitUniformTuple σ}
    (hp0 : x.toFun = y.toFun) : x = y := by
  cases x
  cases y
  cases hp0
  rfl
instance :
    CoeFun (S.DigitUniformTuple σ) fun _ => SampleSpace → σ → 𝓞 F := ⟨DigitUniformTuple.toFun⟩
variable (σ) in
theorem exists_independent (hZ : DependsOnFinite Z) : ∃ T : S.DigitUniformTuple σ, Independent T Z ∧
    S.HasFullNorm (fun _ => .window n 2⁻¹ (9 / 2)) T ∧
    ∀ ω x, T ω x ∈ Subring.logHouseBall ⊥ S.U := by
  classical
  obtain ⟨B, hB, fresh⟩ := hZ.exists_uniform_independent (σ → ZMod (3 ^ (n * 2)))
  let T ω x : 𝓞 F := (B ω x).val
  have full : S.HasFullNorm (fun _ => .window n 2⁻¹ (9 / 2)) T := by
    rw [show (9 / 2 : ℝ) = (3 : ℕ) ^ 2 * 2⁻¹ by norm_num]
    exact (isPeriodSum_window Nat.prime_three (by norm_num) n 2).hasFullNorm_val hB
  have uniform : S.HasFullNorm (fun _ => .window n 2⁻¹ (3 / 2)) T :=
    full.of_le fun _ => DigitProfile.window_mono le_rfl (by norm_num)
  have independent : Independent T Z := fresh.comp_left fun k x => ((k x).val : 𝓞 F)
  refine ⟨⟨T, uniform⟩, independent, full, fun ω x => Subring.natCast_mem_logHouseBall ?_⟩
  calc ((B ω x).val : ℝ)
    _ ≤ 3 ^ (n * 2) := mod_cast (B ω x).val_le
    _ ≤ S.W := (pow_mul' ..).trans_le (S.pow_le_W S.scales.le_monomial)
    _ ≤ S.U := S.scales.le_monomial
    _ ≤ Real.exp S.U := by linarith [Real.add_one_le_exp S.U]
structure IsModerate (A : σ → DigitWeight n) : Prop where
  card_le : Fintype.card σ ≤ S.U
  le : ∀ α, A α ≤ (S.U : ℝ≥0) • low n n
namespace DigitUniformTuple
variable {S} (E : S.DigitUniformTuple σ) {A A' : σ → DigitWeight n}
theorem dependsOnFinite : DependsOnFinite E := E.hasFullNorm.dependsOnFinite
def map (T : (σ → 𝓞 F) →ₗ[𝓞 F] σ → 𝓞 F) (det : T.det ≠ 0) : S.DigitUniformTuple σ :=
  ⟨T ∘ E, E.hasFullNorm.linearMap det⟩
def mapLeft [DecidableEq σ] [DecidableEq τ] (E : S.DigitUniformTuple (σ ⊕ τ))
    (N : Matrix σ (σ ⊕ τ) (𝓞 F)) (det : N.toCols₁.det ≠ 0) : S.DigitUniformTuple (σ ⊕ τ) :=
  E.map (N.fromRows (.fromCols 0 1)).toLin' <| by
    rw [← N.fromCols_toCols, Matrix.fromRows_fromCols_eq_fromBlocks]
    simpa
section
variable [DecidableEq σ] [DecidableEq τ] {E : S.DigitUniformTuple (σ ⊕ τ)} {N det} (ω : SampleSpace)
theorem mapLeft_inl (α) : E.mapLeft N det ω (.inl α) = ∑ x, N α x * E ω x := rfl
@[simp] theorem mapLeft_inr (β) : E.mapLeft N det ω (.inr β) = E ω (.inr β) := by
  simp [mapLeft, map]
end
def restrict (i : τ ↪ σ) : S.DigitUniformTuple τ :=
  ⟨(E · ∘ i), E.hasFullNorm.comp_of_le i.injective le_rfl⟩
variable (A) in
def point : S.toFiltrationCone := S.digitPoint (A ·) E
instance : IsCentered (E.point A) := inferInstanceAs (IsCentered (S.digitPoint ..))
variable (A) in
theorem hasFullNorm_weight : S.HasFullNorm (A ·) E :=
  E.hasFullNorm.of_isSupportedIn (isSupportedIn <| A ·)
theorem point_smul (t : ℝ≥0) : E.point (t • A) = t • E.point A := S.digitPoint_smul (a := (A ·)) t
theorem point_zero : E.point 0 = 0 := by
  simpa using E.point_smul (A := 0) 0
theorem point_add : E.point (A + A') = (ConeAdd.coneAdd (E.point A) (E.point A')) :=
  HasFullNorm.digitPoint_add (a := (A ·)) (b := (A' ·)) (E.hasFullNorm_weight (A + A'))
theorem inner_point : ⟪E.point A, E.point A'⟫ = profileInner (A ·) (A' ·) :=
  HasFullNorm.inner_digitPoint (E.hasFullNorm_weight (A + A'))
theorem norm_point_sq : ‖E.point A‖ ^ 2 = profileInner (A ·) (A ·) :=
  (E.hasFullNorm_weight A).norm_sq_eq
theorem point_restrict_comp (i : τ ↪ σ) (zero : ∀ α ∉ Set.range i, A α = 0) :
    (E.restrict i).point (A ∘ i) = E.point A :=
  S.digitPoint_comp (a := (A ·)) i E.dependsOnFinite fun α off => congrArg _ (zero α off)
theorem point_map {T : (σ → 𝓞 F) →ₗ[𝓞 F] σ → 𝓞 F} {det}
    (h : DependsOnHeavier T A A) : (E.map T det).point A = E.point A :=
  S.digitPoint_linearMap E.dependsOnFinite det h
theorem point_mapLeft [DecidableEq σ] [DecidableEq τ] {E : S.DigitUniformTuple (σ ⊕ τ)} {N det}
    {A : σ ⊕ τ → DigitWeight n} (reads : ∀ α x, N α x ≠ 0 → A (.inl α) ≤ A x) :
    (E.mapLeft N det).point A = E.point A := by
  refine E.point_map (Sum.rec (fun α => ?_) fun β => ?_)
  · simpa using reads α
  · simp +contextual [Matrix.one_apply]
theorem point_congr {E E' : S.DigitUniformTuple σ}
    (h : ∀ α, A α ≠ 0 → ∃ c ≠ 0, ∀ ω, E ω α = c * E' ω α) : E.point A = E'.point A := by
  classical
  choose c ne eq using h
  let i : {α // A α ≠ 0} ↪ σ := .subtype _
  let g := (Matrix.diagonal fun α : {α // A α ≠ 0} => c α α.2).toLin'
  have det : g.det ≠ 0 := by simpa [g, prod_eq_zero_iff] using ne
  have image : E.restrict i = (E'.restrict i).map g det := DigitUniformTuple.ext <|
    funext₂ fun ω α => (eq α α.2 ω).trans (by simp [map, restrict, g, i, Matrix.mulVec_diagonal])
  rw [← E.point_restrict_comp i (by simp [i]), ← E'.point_restrict_comp i (by simp [i]), image,
    point_map _ (by simp +contextual [g])]
theorem point_single [DecidableEq σ] (α : σ) (a : DigitWeight n) :
    E.point (Pi.single α a) = (E.restrict (.punit α)).point fun _ => a := by
  rw [← E.point_restrict_comp (.punit α) fun β off => by
    simp [show β ≠ α from fun eq => off ⟨(), eq.symm⟩]]
  simp [Function.comp_def, Function.Embedding.punit]
theorem dependsOnVar_point : DependsOnVar (E.point A) E := dependsOnVar_digitPoint
theorem norm_point_le_sqrt_mul {t : ℝ≥0} (le : ∀ α, A α ≤ t • low n n) :
    ‖E.point A‖ ≤ √n * (Fintype.card σ * t) := by
  refine le_of_sq_le_sq ?_ (by positivity)
  grw [norm_point_sq, profileInner_self_le_card_mul le,
    Nat.le_self_pow two_ne_zero (Fintype.card σ)]
  simp [mul_pow, mul_left_comm]
theorem norm_point_le (h : S.IsModerate A) : ‖E.point A‖ ≤ S.U ^ 2 := by
  refine le_of_sq_le_sq ?_ (by positivity)
  grw [norm_point_sq, profileInner_self_le_card_mul h.le, h.card_le, NNReal.coe_natCast]
  exact S.scales.le_monomial
theorem dist_point_truncate_le (h : S.IsModerate A) :
    dist (E.point A) ((E.point A).truncate (S.U ^ 3)) ≤ 4 * S.U * Real.exp (-S.U) := by
  have bounded (x) : (A x).1 ≤ (S.U * 2 : ℝ≥0) • .window n 2⁻¹ (3 / 2) := by
    grw [show (A x).1 ≤ (S.U : ℝ≥0) • (low n n).1 from h.le x, low_le_smul_window, smul_smul]
  refine ((E.hasFullNorm_weight A).dist_truncate_le bounded S.U ?_).trans_eq (by push_cast; ring)
  grw [h.card_le]
  push_cast
  exact S.scales.le_monomial
end DigitUniformTuple
end HeightScales
end DigitHeight
end
end

-- New.WittVanishing.DigitHeight.OneMoreDigit
section
open NumberField Discrete CatZeroCone Finset ParabolicBundle FiltrationCone ModP
  LatticeBox DigitProfile Function
open scoped NNReal House
noncomputable section
namespace DigitHeight.HeightScales
variable {F : Type} [Field F] [NumberField F] {n j : ℕ} (S : HeightScales F n)
def sideRatio : ℕ := 3 ^ S.U ^ 3
instance : NeZero S.sideRatio := ⟨by simp [sideRatio]⟩
theorem exp_le_sideRatio : Real.exp (S.U ^ 3) ≤ S.sideRatio := by
  grw [sideRatio, Nat.cast_pow 3, ← Nat.cast_pow S.U, ← Real.exp_one_pow, Real.exp_one_lt_three]
  rfl
theorem J_le_sideRatio : S.J ≤ S.sideRatio :=
  (S.J_le_exp.trans (Real.exp_le_exp.2 S.scales.le_monomial)).trans S.exp_le_sideRatio
variable {S} {l : ℝ≥0} {X Y : SampleSpace → ℤ}
variable (hl : l ∈ Set.Icc 2⁻¹ (3 / 2))
include hl
theorem isOneDigitExtension_window : IsOneDigitExtension 3 j l ((fun _ : Unit => window (j + 1) l (3 * l))) ((fun _ : Unit => window j l (3 * l))) := by
  have pos : 0 < l := hl.1.trans_lt' (by norm_num)
  have fills (i) : IsPeriodSum 3 i (window i l (3 * l)) :=
    isPeriodSum_period Nat.prime_three (NNReal.coe_pos.2 pos) i
  exact
    { interlaced _ := interlaced_onLowDigits _ j.le_succ le_rfl
      left _ := fills _
      right _ := fills _
      lo_pos := pos
      gap := by grind [window_apply] }
section
variable (hj : j < n)
include hj
theorem hasScales_window :
    HasScales Unit 3 j l S.sideRatio (S.U ^ 189) (S.U ^ 3) 0 (1 / (S.U ^ 64 * S.Λ)) where
  sizes := by
    have le : (10 + 3 + n + 1 : ℝ) ≤ S.U ^ 3 := S.scales.le_monomial
    calc 10 + 3 + j + 1 ≤ 10 + 3 + n + 1 := by omega
      _ ≤ S.U ^ 3 := mod_cast le
  eq_pow := by rw [sideRatio]
  pos := pow_pos S.U_pos _
  large := by
    grw [Nat.cast_pow, ← S.J_le_sideRatio]
    exact (S.scales.le_monomial : 2 * (S.U ^ 189) ^ 8 ≤ S.J)
  small := by simp
  cheap := by
    grw [show (l : ℝ) ≤ 3 / 2 from hl.2]
    push_cast
    exact (S.scales.le_monomial : (1 / (S.U ^ 64 * S.Λ) * (3 / 2) : ℝ) ≤ 1 / (S.U ^ 189) ^ 18)
theorem exists_ht_taylorCoordsAt_le (box : IsBoxPair (Module.Basis.singleton Unit ℤ) S.sideRatio X Y)
    (full : ∀ s : 𝓞 F, S.HasFullNorm (Sum.elim ((fun _ : Unit => window (j + 1) l (3 * l))) ((fun _ : Unit => window j l (3 * l)))) (taylorCoordsAt s ∘ concat ((algebraMap ℤ (Unit → 𝓞 F)) ∘ X) ((algebraMap ℤ (Unit → 𝓞 F)) ∘ Y))) :
    ∃ s : 𝓞 F, S.ht (S.digitPoint (Sum.elim ((fun _ : Unit => window (j + 1) l (3 * l))) ((fun _ : Unit => window j l (3 * l)))) (taylorCoordsAt s ∘ concat ((algebraMap ℤ (Unit → 𝓞 F)) ∘ X) ((algebraMap ℤ (Unit → 𝓞 F)) ∘ Y))) ≤
      3 * S.ht (S.digitPoint ((fun _ : Unit => window j l (3 * l))) ((algebraMap ℤ (Unit → 𝓞 F)) ∘ Y)) + S.J / S.U ^ 32 := by
  obtain ⟨𝔭, three : 𝔭.p = 3⟩ := exists_prime_above F 3
  have step : IsOneDigitExtension 𝔭.p j l ((fun _ : Unit => window (j + 1) l (3 * l))) ((fun _ : Unit => window j l (3 * l))) := three ▸ isOneDigitExtension_window hl
  set h := S.ht (S.digitPoint ((fun _ : Unit => window j l (3 * l))) ((algebraMap ℤ (Unit → 𝓞 F)) ∘ Y))
  obtain ⟨κ, κ_eq⟩ : ∃ κ : ℝ≥0, κ = 1 / (S.U ^ 64 * S.Λ) := exists_eq
  have scales : HasScales Unit 𝔭.p j l S.sideRatio (S.U ^ 189) (S.U ^ 3) 0 κ := by
    rw [three, κ_eq]
    exact hasScales_window hl hj
  let 𝔮 := Ideal.span {(𝔭.p : ℤ)}
  let π (i) := Int.castRingHom (ZMod (𝔭.p ^ i))
  have ker (i) : RingHom.ker (π i) = 𝔮 ^ i := ZMod.ker_intCastRingHom_pow 𝔭.p i
  have records {V} (hV : DependsOnFinite V) (uniform : Uniform (π j ∘ V)) :
      𝔭.red (S.digitPoint ((fun _ : Unit => window j l (3 * l))) ((algebraMap ℤ (Unit → 𝓞 F)) ∘ V)) = 𝔭.red (info _ (π j ∘ V)) :=
    (step.right ()).red_digitPoint_eq_red_info ker hV uniform
  have generate : Ideal.span {(S.sideRatio ^ 3 : ℤ), ↑𝔭.p} = 𝔮 :=
    Ideal.span_pair_eq_span_right_iff_dvd.2 (mod_cast scales.p_dvd.pow three_ne_zero)
  have near : ‖algebraMap ℤ (𝓞 F) 𝔭.p‖₊ ≤ S.sideRatio ^ 3 := by
    simpa using mod_cast scales.p_le.trans (Nat.le_self_pow (by simp) _)
  have short : CoordLE (Module.Basis.singleton Unit ℤ) ((𝔭.p : ℤ) • Y) (S.sideRatio ^ 5) := box.coordLE_natCast_smul scales.p_le
  let ρ := profileNorm (Sum.elim ((fun _ : Unit => window (j + 1) l (3 * l))) ((fun _ : Unit => window j l (3 * l))))
  let W (s : 𝓞 F) := taylorCoordsAt s ∘ concat ((algebraMap ℤ (Unit → 𝓞 F)) ∘ X) ((algebraMap ℤ (Unit → 𝓞 F)) ∘ Y)
  let y (s) := cheapestLift S.Λ κ (S.limitDigitFiltration (Sum.elim ((fun _ : Unit => window (j + 1) l (3 * l))) ((fun _ : Unit => window j l (3 * l)))) (W s))
  obtain ⟨s, long⟩ :
      ∃ s, 0 ≤ ‖y s‖ ^ 2 - ρ ^ 2 + 2 * (3 * (κ * h + (S.U ^ 3) ^ 20 / S.U ^ 189)) := by
    obtain ⟨_, ⟨s, close⟩, -⟩ := scales.exists_dist_sq_le (Λ := S.Λ) step box
      (ker := by rw [ker j, ker (j + 1), pow_succ']) generate short near full records
    exact ⟨s, (sq_nonneg _).trans (mod_cast close)⟩
  let x := S.digitPoint (Sum.elim ((fun _ : Unit => window (j + 1) l (3 * l))) ((fun _ : Unit => window j l (3 * l)))) (W s)
  have cheap : 2 * (κ * S.ht x) ≤ ρ ^ 2 - ‖y s‖ ^ 2 + (κ * S.Λ) ^ 2 := by
    rw [profileNorm_sq, ← (full s).norm_sq_eq]
    exact two_mul_lipschitzHeight_le (full s).reduce_digitPoint
  have errors : 6 * ((S.U ^ 3) ^ 20 / S.U ^ 189) + (κ * S.Λ) ^ 2 ≤ 2 * (κ * (S.J / S.U ^ 32)) := by
    push_cast [κ_eq]
    exact S.scales.le_monomial
  have κ_pos : (0 : ℝ) < κ := by
    push_cast [κ_eq]
    positivity [S.U_pos, (S.scales.pos_of_isMonomial : (0 : ℝ) < S.Λ)]
  have sum : κ * S.ht x ≤ κ * (3 * h + S.J / S.U ^ 32) := by
    linarith only [cheap, long, errors]
  exact ⟨s, le_of_mul_le_mul_left sum κ_pos⟩
theorem exists_ht_digitPoint_succ_le {V} (small : CoordLE (Module.Basis.singleton Unit ℤ) V (S.sideRatio ^ 4))
    (full : S.HasFullNorm ((fun _ : Unit => window (j + 1) l (3 * l))) ((algebraMap ℤ (Unit → 𝓞 F)) ∘ V)) :
    ∃ Y, CoordLE (Module.Basis.singleton Unit ℤ) Y (S.sideRatio ^ 4) ∧ S.HasFullNorm ((fun _ : Unit => window j l (3 * l))) ((algebraMap ℤ (Unit → 𝓞 F)) ∘ Y) ∧
      S.ht (S.digitPoint ((fun _ : Unit => window (j + 1) l (3 * l))) ((algebraMap ℤ (Unit → 𝓞 F)) ∘ V)) ≤
        3 * S.ht (S.digitPoint ((fun _ : Unit => window j l (3 * l))) ((algebraMap ℤ (Unit → 𝓞 F)) ∘ Y)) + S.J / S.U ^ 32 := by
  have hV : DependsOnFinite V := full.dependsOnFinite.of_factorsThrough fun o o' eq =>
    Int.cast_injective (congrFun eq ())
  have short : CoordLE (Module.Basis.singleton Unit ℤ) V (S.sideRatio ^ 5) :=
    small.mono (Nat.pow_le_pow_right (NeZero.pos _) (Nat.le_succ 4))
  obtain ⟨T, Y, box, fresh : Independent (pair T Y) V⟩ := exists_isBoxPair hV short
  let N (s : 𝓞 F) := (algebraMap ℤ (Unit → 𝓞 F)) ∘ T + s • (algebraMap ℤ (Unit → 𝓞 F)) ∘ Y
  have split (s : 𝓞 F) :
      taylorCoordsAt s ∘ concat ((algebraMap ℤ (Unit → 𝓞 F)) ∘ (V + T)) ((algebraMap ℤ (Unit → 𝓞 F)) ∘ Y) = concat ((algebraMap ℤ (Unit → 𝓞 F)) ∘ V + N s) ((algebraMap ℤ (Unit → 𝓞 F)) ∘ Y) := by
    ext _ (_ | _) <;> simp [N, add_assoc]
  have apart (s) : Independent ((algebraMap ℤ (Unit → 𝓞 F)) ∘ V) (pair (N s) ((algebraMap ℤ (Unit → 𝓞 F)) ∘ Y)) :=
    fresh.symm.mono (.comp_left .rfl _) (by simp +contextual [FactorsThrough, N])
  have dvd : 3 ^ j ∣ S.sideRatio := (hasScales_window hl hj).pow_dvd j.le_succ
  have right : S.HasFullNorm ((fun _ : Unit => window j l (3 * l))) ((algebraMap ℤ (Unit → 𝓞 F)) ∘ Y) :=
    ((isOneDigitExtension_window hl).right ()).hasFullNorm_hom
      (C := ⟨(algebraMap ℤ (Unit → 𝓞 F)), injective_of_subsingleton _, (Module.Basis.singleton Unit ℤ)⟩) (box.uniformMod_right.mono (dvd.pow four_ne_zero))
  have whole (s) : S.HasFullNorm (Sum.elim ((fun _ : Unit => window (j + 1) l (3 * l))) ((fun _ : Unit => window j l (3 * l)))) (concat ((algebraMap ℤ (Unit → 𝓞 F)) ∘ V + N s) ((algebraMap ℤ (Unit → 𝓞 F)) ∘ Y)) :=
    full.sumElim right (apart s) (by simp)
  obtain ⟨s, cheap⟩ := exists_ht_taylorCoordsAt_le hl hj box fun s => split s ▸ whole s
  rw [split, (whole s).digitPoint_sumElim] at cheap
  have removed : S.ht (S.digitPoint ((fun _ : Unit => window (j + 1) l (3 * l))) ((algebraMap ℤ (Unit → 𝓞 F)) ∘ V)) ≤
      S.ht ((ConeAdd.coneAdd (S.digitPoint ((fun _ : Unit => window (j + 1) l (3 * l))) ((algebraMap ℤ (Unit → 𝓞 F)) ∘ V + N s)) (S.digitPoint ((fun _ : Unit => window j l (3 * l))) ((algebraMap ℤ (Unit → 𝓞 F)) ∘ Y)))) :=
    lipschitzHeight_le_of_independent full .rfl (apart s) (factorsThrough_pair_left ..)
      (dependsOnVar_digitPoint.pair_right _)
  exact ⟨Y, box.right.coordLE, right, removed.trans cheap⟩
end
theorem ht_digitPoint_window_le_pow (hj : j ≤ n) {V : SampleSpace → ℤ}
    (small : CoordLE (Module.Basis.singleton Unit ℤ) V (S.sideRatio ^ 4)) (full : S.HasFullNorm ((fun _ : Unit => window j l (3 * l))) ((algebraMap ℤ (Unit → 𝓞 F)) ∘ V)) :
    S.ht (S.digitPoint ((fun _ : Unit => window j l (3 * l))) ((algebraMap ℤ (Unit → 𝓞 F)) ∘ V)) ≤ 4 ^ j * (S.J / S.U ^ 32) := by
  have J_pos := S.J_pos
  induction j generalizing V with
  | zero =>
    have zero : ((fun _ : Unit => window 0 l (3 * l))) = 0 := by
      refine funext fun _ => DigitProfile.ext fun i => MeasureTheory.Profile.ext fun μ => ?_
      simp [window_apply]
    rw [zero, S.digitPoint_zero]
    exact lipschitzHeight_zero.trans_le (by positivity)
  | succ j ih =>
    obtain ⟨Y, small_Y, full_Y, le⟩ := exists_ht_digitPoint_succ_le hl hj small full
    calc _ ≤ 3 * (4 ^ j * (S.J / S.U ^ 32)) + 4 ^ j * (S.J / S.U ^ 32) := by
          grw [le, ih (by omega) small_Y full_Y, add_le_add_iff_left]
          exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
      _ = _ := by ring
end DigitHeight.HeightScales
end
end

-- New.WittVanishing.DigitHeight.SmallIntegers
section
open NumberField Discrete CatZeroCone Finset DigitHeight.DigitWeight MeasureTheory
  ParabolicBundle FiltrationCone Subring ModP
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace DigitHeight.HeightScales
variable {F σ : Type} [Field F] [NumberField F] [Fintype σ] {n j : ℕ}
  (S : HeightScales F n)
theorem ht_digitPoint_window_le {l : ℝ} (hl : l ∈ Set.Icc 2⁻¹ (3 / 2)) (hj : j ≤ n)
    {V : SampleSpace → Unit → 𝓞 F} (full : S.HasFullNorm (fun _ => .window j l (3 * l)) V)
    (small : ∀ ω, V ω () ∈ logHouseBall ⊥ (4 * S.U ^ 3)) :
    S.ht (S.digitPoint (fun _ => .window j l (3 * l)) V) ≤ S.J / S.U ^ 29 := by
  lift l to ℝ≥0 using hl.1.trans' (by norm_num)
  choose k k_le eq using fun ω => exists_intCast_eq (small ω)
  obtain rfl : V = algebraMap ℤ (Unit → 𝓞 F) ∘ k := funext₂ fun ω _ => (eq ω).symm
  have short (ω) : |k ω| ≤ (S.sideRatio ^ 4 : ℕ) := by
    rify
    grw [k_le, ← S.exp_le_sideRatio, ← Real.exp_nat_mul, Nat.cast_ofNat]
  calc _ ≤ 4 ^ j * (S.J / S.U ^ 32) :=
        ht_digitPoint_window_le_pow hl hj (fun ω _ => by simpa using short ω) full
    _ ≤ S.W * (S.J / S.U ^ 32) := by
        have J_pos := S.J_pos
        grw [pow_le_pow_right₀ (by norm_num) hj, S.pow_le_W S.scales.le_monomial]
    _ ≤ S.J / S.U ^ 29 := S.scales.le_monomial
open DigitProfile in
theorem ht_digitPoint_window_three_halves_le {l : ℝ} (hl : l ∈ Set.Icc 2⁻¹ (3 / 2)) (hj : j ≤ n)
    (X : S.DigitUniformTuple Unit) (small : ∀ ω, X ω () ∈ logHouseBall ⊥ (S.U ^ 3)) :
    S.ht (S.digitPoint (fun _ => .window j l (3 / 2)) X) ≤ 2 * (S.J / S.U ^ 29) := by
  obtain ⟨T, indep, noise, T_small⟩ := S.exists_independent Unit X.dependsOnFinite
  have small_sum (ω) : X ω () + T ω () ∈ logHouseBall ⊥ (4 * S.U ^ 3) :=
    logHouseBall_mono _ S.scales.le_monomial <| add_mem_logHouseBall (small ω)
      (logHouseBall_mono _ S.scales.le_monomial (T_small ω _))
  let w (lo hi : ℝ) : Unit → DigitProfile := fun _ => window j lo hi
  have inside {lo hi hi'} (left : 2⁻¹ ≤ lo) (right : hi ≤ hi') (k) :
      (w lo hi k).IsSupportedIn (window n 2⁻¹ hi') := (isSupportedIn_window ..).mono hj left right
  have end_mem : 3 * l ∈ Set.Icc (3 / 2) (9 / 2) := ⟨by linarith [hl.1], by linarith [hl.2]⟩
  let a := w l (3 / 2)
  let b := w 2⁻¹ (3 * l)
  have full_X : S.HasFullNorm a X := X.hasFullNorm.of_isSupportedIn (inside hl.1 le_rfl)
  have full_T : S.HasFullNorm b T := noise.of_isSupportedIn (inside le_rfl end_mem.2)
  have noisy : S.HasFullNorm (fun _ => window n 2⁻¹ (9 / 2)) (⇑X + ⇑T) := add_comm (⇑T) X ▸ noise.add_of_independent indep
  have both : S.HasFullNorm (b + a) (X + T) := noisy.of_isSupportedIn fun k =>
    (inside le_rfl end_mem.2 k).add (inside hl.1 (by norm_num) k)
  have level (k) : b k = (b k + a k) ⊓ (1 : ℝ≥0) • 1 := window_eq_add_inf hl.1 end_mem.1
  calc S.ht (S.digitPoint a X)
    _ = S.ht (condProj X ((ConeAdd.coneAdd (S.digitPoint b T) (S.digitPoint a X)))) := by
        rw [indep.condProj_coneAdd_eq_right dependsOnVar_digitPoint dependsOnVar_digitPoint]
    _ ≤ S.ht ((ConeAdd.coneAdd (S.digitPoint b T) (S.digitPoint a X))) := lipschitzHeight_condProj_le _
    _ ≤ S.ht (S.digitPoint (b + a) (X + T)) :=
        full_X.lipschitzHeight_coneAdd_le_of_cut full_T both level indep.symm
    _ ≤ 2 * (S.J / S.U ^ 29) := by
        have periods : b + a = w 2⁻¹ (3 * 2⁻¹) + w l (3 * l) :=
          funext fun _ => window_add_window hl.1 hl.2 end_mem.1
        rw [periods] at both ⊢
        grw [both.digitPoint_add, ht, lipschitzHeight_coneAdd_le, two_mul]
        exact add_le_add
          (S.ht_digitPoint_window_le (by norm_num) hj (both.of_le (by simp [w])) small_sum)
          (S.ht_digitPoint_window_le hl hj (both.of_le (by simp [w])) small_sum)
open DigitProfile in
theorem indicator_lt_ramp_smul_window (t : ℝ≥0) :
    (Profile.indicator 1 {μ | t < Profile.ramp 2 μ} (measurableSet_lt measurable_const (Profile.ramp 2).measurable) : Profile) • window j 2⁻¹ (3 / 2) =
      window j (max 2⁻¹ (min t (3 / 2))) (3 / 2) := by
  have on_band {μ : ℝ} (band : μ ∈ Set.Ioc 2⁻¹ (3 / 2)) : (Profile.ramp 2 μ : ℝ) = μ := by
    simp [Profile.ramp]
    grind
  have meet (μ : ℝ) : μ ∈ Set.Ioc 2⁻¹ (3 / 2) ∧ t < Profile.ramp 2 μ ↔
      μ ∈ Set.Ioc (max 2⁻¹ (min (t : ℝ) (3 / 2))) (3 / 2) := by
    rw [← NNReal.coe_lt_coe]
    grind
  apply ModP.DigitProfile.ext
  intro d
  apply MeasureTheory.Profile.ext
  intro μ
  simp [window_apply, Set.indicator_apply, ← meet, ← ite_and, and_assoc, -Set.mem_Ioc]
open DigitProfile in
theorem ht_point_low_le_of_small (hj : j ≤ n) (X : S.DigitUniformTuple Unit)
    (small : ∀ ω, X ω () ∈ logHouseBall ⊥ (S.U ^ 3)) :
    S.ht (X.point fun _ => low n j) ≤ S.J / S.U ^ 28 := by
  let a (γ : MeasureTheory.Profile) := γ • fun _ : Unit => window j 2⁻¹ (3 / 2)
  let p (γ) := S.ht (S.digitPoint (a γ) X)
  have full (γ) : S.HasFullNorm (a γ) X :=
    X.hasFullNorm.of_isSupportedIn fun _ => isSupportedIn_smul_window hj γ
  have add (γ δ) : p (γ + δ) ≤ p γ + p δ := by
    have sum : S.HasFullNorm (a γ + a δ) X := add_smul γ δ (_ : Unit → DigitProfile) ▸ full _
    simpa only [p, a, add_smul, sum.digitPoint_add] using lipschitzHeight_coneAdd_le
  have smul (c : ℝ≥0) (γ) : p (c • γ) = c * p γ := by
    simp only [p, a, ht, smul_assoc, digitPoint_smul, lipschitzHeight_smul]
  have bounded (δ) (le : δ ≤ 1) := calc p δ
    _ ≤ S.Λ * ‖S.digitPoint (a δ) X‖ := by
        simpa [lipschitzHeight_zero, norm_def] using
          lipschitzHeight_le_add_dist (Λ := S.Λ) (y := (0 : S.toFiltrationCone)) (T := 0)
    _ ≤ S.Λ * profileNorm (a 1) := by
        have mono : a δ ≤ a 1 := smul_le_smul_of_nonneg_right le zero_le
        grw [S.norm_digitPoint_le (full δ).isCompactlySupported, profileNorm,
          profileInner_mono (full 1).isCompactlySupported mono mono]
  have level (t : ℝ≥0) : p (.indicator 1 {μ | t < Profile.ramp 2 μ} (measurableSet_lt measurable_const (Profile.ramp 2).measurable)) ≤ 2 * (S.J / S.U ^ 29) := by
    have weight : a (.indicator 1 {μ | t < Profile.ramp 2 μ} (measurableSet_lt measurable_const (Profile.ramp 2).measurable)) =
        fun _ => window j (max 2⁻¹ (min t (3 / 2))) (3 / 2) :=
      funext fun _ => indicator_lt_ramp_smul_window t
    simpa only [p, weight] using S.ht_digitPoint_window_three_halves_le (by norm_num) hj X small
  have ramp_le (μ) : Profile.ramp 2 μ ≤ (2 : ℕ) := by simp [Profile.ramp]
  calc S.ht (X.point fun _ => low n j)
    _ = p (.ramp 2) := by
        simp only [p, DigitUniformTuple.point, coe_low hj, onLowDigits_band]
        rfl
    _ ≤ (2 : ℕ) * (2 * (S.J / S.U ^ 29)) :=
        Profile.le_mul_of_superlevel add smul bounded ramp_le level
    _ ≤ S.J / S.U ^ 28 := S.scales.le_monomial
variable {S} in
theorem hasNegligibleHeight_point {E : S.DigitUniformTuple σ} {A} (h : S.IsModerate A)
    (small : ∀ α ω, E ω α ∈ logHouseBall ⊥ (S.U ^ 3)) : HasNegligibleHeight (E.point A) := by
  classical
  refine ⟨?_, E.norm_point_le h⟩
  let p (A) := S.ht (E.point A)
  have zero : p 0 = 0 := by simp [p, E.point_zero, lipschitzHeight_zero]
  have add (A B) : p (A + B) ≤ p A + p B := by
    simpa only [p, E.point_add] using lipschitzHeight_coneAdd_le
  have lowest {j} (pos : 0 < j) (hj : j ≤ n) : (low n j).1 0 1 = 1 := by
    norm_num [coe_low hj, pos, ← NNReal.coe_inj, band_apply]
  have linear (α) (a : DigitWeight n) :
      p (Pi.single α a) ≤ a.1 0 1 * (S.J / S.U ^ 28) := by
    induction a using induction with
    | low j hj =>
      obtain rfl | pos := j.eq_zero_or_pos
      · simp [zero]
      · simpa [p, E.point_single, lowest pos hj] using
          S.ht_point_low_le_of_small hj _ (small α)
    | add a b ha hb =>
      grw [Pi.single_add, add, ha, hb]
      simp [add_mul]
    | smul t a ha =>
      simpa [p, Pi.single_smul, E.point_smul, lipschitzHeight_smul, mul_assoc] using
        mul_le_mul_of_nonneg_left ha t.coe_nonneg
  have J_pos := S.J_pos
  have entry (α) : p (Pi.single α (A α)) ≤ S.U * (S.J / S.U ^ 28) := by
    have le : (A α).1 0 1 ≤ S.U := by simpa [lowest S.depth_pos] using h.le α 0 1
    grw [linear, le, NNReal.coe_natCast]
  calc p A ≤ ∑ _α : σ, S.U * (S.J / S.U ^ 28) := by
        grw [← univ_sum_single A, le_sum_of_subadditive p zero.le add, entry]
    _ ≤ S.J / S.U ^ 24 := by
        grw [sum_const, card_univ, nsmul_eq_mul, h.card_le]
        exact S.scales.le_monomial
end DigitHeight.HeightScales
end
end

-- New.WittVanishing.FractionHeight.Basic
section
open NumberField Discrete Finset DigitHeight DigitHeight.DigitWeight ModP DigitProfile
  SpectralMeasure FiltrationCone
open scoped NNReal RealInnerProductSpace CatZeroCone
noncomputable section
namespace FractionHeight
variable {κ : Type} {P : PolynomialCoords κ} {n : ℕ}
theorem isInterlacedWithSmallGaps_low {k : κ → ℕ}
    (step : P.IsChain (fun j j' => j ∈ Set.Icc j' (j' + 1)) k) :
    P.IsInterlacedWithSmallGaps (low n <| k ·) := by
  simp only [low]
  have near {j j'} (mem : j ∈ Set.Icc j' (j' + 1)) :
      Interlaced (onLowDigits (min j n) band) (onLowDigits (min j' n) band) :=
    interlaced_onLowDigits _ (by grind) (by grind)
  have le (j l μ) (pos : 0 < μ) : (onLowDigits j band l μ : ℝ) ≤ μ := by
    by_cases lt : l < j <;> simp [lt, band_apply, Set.indicator_apply, apply_ite (· ≤ μ), pos.le]
  exact
    { interlacedWithSmallGaps i := near (step i)
      hasSmallGaps i l μ pos := le_add_of_nonneg_of_le (by positivity) (le _ l μ pos) }
theorem isDegreeBalancedBy_of_eq_smul_low {A C : κ → DigitWeight n} (d : P.β → ℕ)
    (eq : ∀ x, C (P.coord x) = (x.2 + d x.1 : ℝ≥0) • low n n) :
    P.IsDegreeBalancedBy (A ·) (C ·) := by
  have value (x l μ) (ne : (A x).1 l μ ≠ 0) : μ ≤ (low n n).1 l μ := by
    obtain ⟨lt : l < n, mem : μ ∈ Set.Ioc 2⁻¹ (3 / 2)⟩ := (isSupportedIn (A x)).mem_box ne
    simp [coe_low, lt, band_apply, mem, -Set.mem_Ioc]
  exact ⟨low n n, d, value, fun x => congrArg _ (eq x)⟩
end FractionHeight
end
end

-- New.WittVanishing.Interpolant.Defs
section
open NumberField Discrete DigitHeight Finset Function Matrix ParabolicBundle MvPolynomial
noncomputable section
namespace FractionHeight
variable {R ι : Type} [CommRing R] {n k : ℕ} {τ : ι → R} {y : R} {B : ℝ}
variable (n k τ y B) in
def HasInterpolant : Prop :=
  ∃ P : MvPolynomial ι ℤ, (P.map (Int.castRingHom R)).Interpolates τ n y ∧ P.totalDegree ≤ k ∧
    ∀ e, |(P.coeff e : ℝ)| ≤ B
theorem HasInterpolant.mono (h : HasInterpolant n k τ y B) {k' B'} (hk : k ≤ k') (hB : B ≤ B') :
    HasInterpolant n k' τ y B' :=
  h.imp fun _ => .imp_right (.imp (·.trans hk) fun le e => (le e).trans hB)
end FractionHeight
namespace DigitHeight.HeightScales
variable {F ι : Type} [Field F] [NumberField F] {n : ℕ} (S : HeightScales F n)
structure IsFarChain (t : ι → 𝓞 F) (q : ι → ℕ) : Prop where
  far i : HasDominantDenominator (t i) (q i)
  exists_base : ∃ ℓ o, (∀ i, ℓ ∣ q i) ∧ ∀ j ≠ o, q j ∈ Submonoid.powers ℓ
  log_le i : Real.log (q i) ≤ S.W ^ 3 * S.J
variable {S} in
theorem IsFarChain.induction [DecidableEq ι] {t q} (h : S.IsFarChain t q) {p : Finset ι → Prop}
    (empty : p ∅)
    (insert : ∀ i I, i ∉ I → (∃ m : ℕ, ∏ l ∈ I, q l ∣ q i ^ m) → p I → p (insert i I)) (I) :
    p I := by
  obtain ⟨ℓ, o, dvd, mem⟩ := h.exists_base
  refine I.induction_on_max_value (fun l => if l = o then 1 else 0) empty
    fun i I notMem last => insert i I notMem ?_
  obtain ⟨m, eq⟩ : ∏ l ∈ I, q l ∈ Submonoid.powers ℓ :=
    prod_mem fun l hl => mem l (by grind [last l hl])
  exact ⟨m, eq.symm.dvd.trans (pow_dvd_pow_of_dvd (dvd i) m)⟩
end DigitHeight.HeightScales
end
end
