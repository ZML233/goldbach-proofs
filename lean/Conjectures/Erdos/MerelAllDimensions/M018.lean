import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M017

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- Lib.LinearAlgebra.Spectrum.MinimalDegree
section
open Polynomial Module
noncomputable section
namespace Matrix
variable {ι K K' : Type} [Fintype ι] [DecidableEq ι] [Field K] [Field K']
    {A B : Matrix ι ι K} {m : ℕ}
abbrev minpolyDegree (A : Matrix ι ι K) : ℕ := (minpoly K A).natDegree
theorem minpolyDegree_le_card : A.minpolyDegree ≤ Fintype.card ι := by
  simpa using natDegree_le_of_dvd A.minpoly_dvd_charpoly A.charpoly_monic.ne_zero
theorem minpolyDegree_conj (W : GL ι K) : (W.1 * A * W⁻¹.1).minpolyDegree = A.minpolyDegree :=
  congrArg natDegree
    (minpoly.algEquiv_eq (MulSemiringAction.toAlgEquiv K _ (ConjAct.toConjAct W)) A)
theorem finrank_adjoin_singleton : finrank K (Algebra.adjoin K {A}) = A.minpolyDegree := by
  have iso : (K[X] ⧸ Ideal.span {minpoly K A}) ≃ₐ[K] (aeval A).range :=
    (Ideal.quotientEquivAlgOfEq K (minpoly.ker_aeval_eq_span_minpoly K A)).symm.trans
      (Ideal.quotientKerEquivRange _)
  rw [Algebra.adjoin_singleton_eq_range_aeval, ← iso.toLinearEquiv.finrank_eq,
    finrank_quotient_span_eq_natDegree]
theorem minpolyDegree_le_of_mem_adjoin (mem : B ∈ Algebra.adjoin K {A}) :
    B.minpolyDegree ≤ A.minpolyDegree := by
  simpa only [← finrank_adjoin_singleton] using! Submodule.finrank_mono
    (s := (Algebra.adjoin K {B}).toSubmodule) (t := (Algebra.adjoin K {A}).toSubmodule)
      (Algebra.adjoin_singleton_le mem)
theorem le_minpolyDegree_iff :
    m ≤ A.minpolyDegree ↔ ∃ r : Fin m → ι × ι, det (of fun i j ↦ (A ^ i.1).vec (r j)) ≠ 0 := by
  have independent_iff : m ≤ A.minpolyDegree ↔ LinearIndependent K fun i : Fin m ↦ A ^ i.1 := by
    refine ⟨fun le ↦ (linearIndependent_pow (K := K) A).comp _ (Fin.castLE_injective le),
      fun independent ↦ ?_⟩
    let a : Algebra.adjoin K {A} := ⟨A, Algebra.self_mem_adjoin_singleton K A⟩
    have inside : LinearIndependent K fun i : Fin m ↦ a ^ i.1 :=
      .of_comp (Subalgebra.val _).toLinearMap independent
    simpa [finrank_adjoin_singleton] using inside.fintype_card_le_finrank
  rw [independent_iff, ← (vecEquiv ι K).toLinearMap.linearIndependent_iff (by simp)]
  exact linearIndependent_iff_exists_det_ne_zero
theorem minpolyDegree_map (φ : K →+* K') : (A.map φ).minpolyDegree = A.minpolyDegree := by
  refine eq_of_forall_le_iff fun m ↦ ?_
  simp only [le_minpolyDegree_iff, ← Matrix.map_pow, ← map_ne_zero φ (a := det _), φ.map_det]
  rfl
theorem minpoly_map (φ : K →+* K') : minpoly K' (A.map φ) = (minpoly K A).map φ :=
  .symm <| eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (isIntegral _))
    ((minpoly.monic A.isIntegral).map φ) (minpoly.dvd _ _ (by simp [← map_aeval]))
    (by simpa using (minpolyDegree_map φ).ge)
section Forms
open MvPolynomial hiding X C eval aeval
variable {κ : Type} [Fintype κ] (g : (κ → K) →ₗ[K] Matrix ι ι K) (x : κ → K)
theorem exists_isHomogeneous_forall_minpolyDegree_le :
    ∃ d ≤ Fintype.card ι ^ 2, ∃ P : MvPolynomial κ K, P.IsHomogeneous d ∧ P.eval x ≠ 0 ∧
      ∀ y, P.eval y ≠ 0 → (g x).minpolyDegree ≤ (g y).minpolyDegree := by
  classical
  set m := (g x).minpolyDegree
  obtain ⟨r, ne⟩ := le_minpolyDegree_iff.1 (le_refl m)
  let M := LinearMap.toMatrix' ((vecEquiv ι K).toLinearMap ∘ₗ g)
  let G := of fun a b ↦ M.toMvPolynomial (b, a)
  let P := det (of fun i j ↦ (G ^ i.1).vec (r j))
  have value (y) : P.eval y = det (of fun i j ↦ (g y ^ i.1).vec (r j)) := by
    have generic : (MvPolynomial.eval y).mapMatrix G = g y :=
      ext (by simp [G, M, toMvPolynomial_eval_eq_apply])
    simp only [P, RingHom.map_det, ← generic, ← map_pow]
    rfl
  have degree_le := calc ∑ i : Fin m, i.1
    _ ≤ m * m := by simpa using Finset.sum_le_card_nsmul .univ _ _ fun (i : Fin m) _ ↦ i.is_le'
    _ ≤ Fintype.card ι ^ 2 := by grw [sq, show m ≤ _ from minpolyDegree_le_card]
  exact ⟨_, degree_le, P, isHomogeneous_det_of_rows fun i j ↦
    isHomogeneous_pow_apply (fun _ _ ↦ M.toMvPolynomial_isHomogeneous _) .., value x ▸ ne,
    fun y ne ↦ le_minpolyDegree_iff.2 ⟨r, value y ▸ ne⟩⟩
theorem exists_grid_point_le_minpolyDegree [CharZero K] (x₀ : κ → K) :
    ∃ k : κ → ℕ, (∀ j, k j ≤ Fintype.card ι ^ 2) ∧
      (g x).minpolyDegree ≤ (g fun j ↦ x₀ j + k j).minpolyDegree := by
  obtain ⟨d, d_le, P, form, ne, detects⟩ := exists_isHomogeneous_forall_minpolyDegree_le g x
  obtain ⟨k, k_le, value_ne⟩ := exists_eval_add_natCast_ne_zero (ne_zero_of_map ne)
    (form.totalDegree_le.trans d_le) Nat.cast_injective.injOn x₀
  exact ⟨k, k_le, detects _ value_ne⟩
theorem exists_apply_tensorPower_ne_zero (A : Matrix ι ι K) :
    ∃ d ≤ Fintype.card ι ^ 2, ∃ f : Matrix (Fin d → ι) (Fin d → ι) K →ₗ[K] K,
      f (tensorPower _ A) ≠ 0 ∧
      ∀ B : Matrix ι ι K, f (tensorPower _ B) ≠ 0 → A.minpolyDegree ≤ B.minpolyDegree := by
  obtain ⟨d, d_le, P, form, ne, detects⟩ :=
    exists_isHomogeneous_forall_minpolyDegree_le (vecEquiv ι K).symm.toLinearMap A.vec
  obtain ⟨c, eq⟩ : ∃ c : (Fin d → ι × ι) → K, ∑ s, c s • ∏ i, .X (s i) = P := by
    rw [← Submodule.mem_span_range_iff_exists_fun, ← Submodule.span_range_pow]
    exact Submodule.mem_span_range_pow_iff.2 ⟨P, form, by simp⟩
  let f := ∑ s, c s • entryLinearMap K K (fun i ↦ (s i).2) fun i ↦ (s i).1
  have value (B) : f (tensorPower _ B) = P.eval B.vec := by simp [f, ← eq, piKronecker]
  have member (B) : (vecEquiv ι K).symm B.vec = B := (vecEquiv ι K).symm_apply_apply B
  exact ⟨d, d_le, f, value A ▸ ne, fun B ↦ by simpa [value, member] using detects B.vec⟩
end Forms
theorem isSemisimple_mulVecLin_iff [PerfectField K] :
    End.IsSemisimple A.mulVecLin ↔ (minpoly K A).Separable := by
  rw [PerfectField.separable_iff_squarefree, ← minpoly_toLin' A]
  exact ⟨fun h ↦ h.minpoly_squarefree,
    fun h ↦ End.isSemisimple_of_squarefree_aeval_eq_zero h (minpoly.aeval K _)⟩
theorem isSemisimple_map_iff [PerfectField K] [PerfectField K'] (φ : K →+* K') :
    End.IsSemisimple (A.map φ).mulVecLin ↔ End.IsSemisimple A.mulVecLin := by
  simp only [isSemisimple_mulVecLin_iff, minpoly_map, separable_map]
variable [CharZero K]
theorem IsDiagonalizable.exists_mem_adjoin_smul_add_of_commute [IsAlgClosed K]
    (hA : A.IsDiagonalizable) (commute : Commute A B) :
    ∃ c : ℕ, A ∈ Algebra.adjoin K {(c : K) • A + B} := by
  let T := spectrum K A ×ˢ spectrum K B
  have finite : T.Finite := A.finite_spectrum.prod B.finite_spectrum
  obtain ⟨c, general⟩ : ∃ c : ℕ, ↑c ∉ T.image2 (fun p q ↦ (q.2 - p.2) / (p.1 - q.1)) T :=
    ((finite.image2 _ finite).preimage Nat.cast_injective.injOn).exists_notMem
  let C := (c : K) • A + B
  have pair {a μ : K} : (∃ v ≠ 0, A *ᵥ v = a • v ∧ C *ᵥ v = μ • v) → (a, μ - c * a) ∈ T := by
    rintro ⟨v, ne, eigen, eigen'⟩
    have eigen_B : B *ᵥ v = (μ - c * a) • v := by
      simp [C, sub_smul, ← eigen', add_mulVec, smul_mulVec, eigen, mul_smul]
    exact ⟨mem_spectrum_iff_exists_mulVec_eq.2 ⟨v, ne, eigen⟩,
      mem_spectrum_iff_exists_mulVec_eq.2 ⟨v, ne, eigen_B⟩⟩
  have commute' : Commute A C := ((Commute.refl A).smul_right _).add_right commute
  refine ⟨c, hA.mem_adjoin_of_commute commute' fun μ a ha b hb ↦ by_contra fun ne ↦ ?_⟩
  exact general ⟨_, pair ha, _, pair hb, div_eq_of_eq_mul (sub_ne_zero.2 ne) (by ring)⟩
theorem mem_adjoin_of_minpolyDegree_smul_add_le (hA : End.IsSemisimple A.mulVecLin)
    (commute : Commute A B)
    (largest : ∀ c : K, (c • A + B).minpolyDegree ≤ A.minpolyDegree) :
    B ∈ Algebra.adjoin K {A} := by
  let φ := algebraMap K (AlgebraicClosure K)
  obtain ⟨c, mem⟩ := IsDiagonalizable.exists_mem_adjoin_smul_add_of_commute
    ((isSemisimple_map_iff φ).2 hA).isDiagonalizable (commute.map φ.mapMatrix)
  let C := (c : K) • A + B
  have le : Algebra.adjoin K {A} ≤ Algebra.adjoin K {C} := Algebra.adjoin_singleton_le <|
    mem_adjoin_of_map_mem (AlgebraicClosure K) (by simpa [C, Matrix.map_add, Matrix.map_smul'])
  have eq : Algebra.adjoin K {A} = Algebra.adjoin K {C} :=
    Subalgebra.eq_of_le_of_finrank_le le (by simpa only [finrank_adjoin_singleton] using largest c)
  simpa [C] using sub_mem (eq.ge (Algebra.self_mem_adjoin_singleton K C))
    (Subalgebra.smul_mem _ (Algebra.self_mem_adjoin_singleton K A) c)
end Matrix
end
end

-- Lib.Complex.ChartedSet
section
open Complex Filter Set Topology
noncomputable section
namespace ChartedSet
variable {P P' : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup P']
  [NormedSpace ℝ P'] {E E' V V' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup V'] [NormedSpace ℂ V']
section Definitions
variable (X : Set P) (c : P → P → V)
structure IsHolomorphicMap (f : E → P) (Ω : Set E) : Prop where
  eventually_mem : ∀ z ∈ Ω, ∀ᶠ w in 𝓝 z, f w ∈ X
  analyticOnNhd : AnalyticOnNhd ℝ f Ω
  analyticAt_coord : ∀ z ∈ Ω, AnalyticAt ℂ (c (f z) ∘ f) z
structure IsHolomorphic (F : P → V') : Prop where
  analyticOnNhd_comp {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → P} {Ω : Set E} :
    IsHolomorphicMap X c f Ω → AnalyticOnNhd ℂ (F ∘ f) Ω
structure Chart (d : ℕ) where
  target : Set (Fin d → ℂ)
  point : (Fin d → ℂ) → P
  coord : P → Fin d → ℂ
  isOpen_target : IsOpen target
  convex_target : Convex ℝ target
  isHolomorphicMap_point : IsHolomorphicMap X c point target
  coord_mem {p} : p ∈ X → coord p ∈ target
  coord_point {v} : v ∈ target → coord (point v) = v
  point_coord {p} : p ∈ X → point (coord p) = p
  analyticOnNhd_coord : AnalyticOnNhd ℝ coord X
  isHolomorphic_coord : IsHolomorphic X c coord
class HasGlobalChart (X : Set P) (c : P → P → V) : Prop where
  exists_globalChart (X c) : ∃ d, Nonempty (Chart X c d)
end Definitions
variable {X S : Set P} {c : P → P → V} {X' : Set P'} {c' : P' → P' → V'} {f : E → P}
  {Ω : Set E} {z : E} {F G : P → ℂ} {o p : P}
theorem isHolomorphicMap_const (hp : p ∈ X) : IsHolomorphicMap X c (fun _ : E => p) Ω where
  eventually_mem _ _ := .of_forall fun _ => hp
  analyticOnNhd := analyticOnNhd_const
  analyticAt_coord _ _ := analyticAt_const
namespace IsHolomorphicMap
theorem mapsTo (hf : IsHolomorphicMap X c f Ω) : MapsTo f Ω X :=
  fun z hz => (hf.eventually_mem z hz).self_of_nhds
theorem mono_right (hf : IsHolomorphicMap S c f Ω) (subset : S ⊆ X) : IsHolomorphicMap X c f Ω :=
  { hf with eventually_mem z hz := (hf.eventually_mem z hz).mono fun _ => @subset _ }
theorem restrict (hf : IsHolomorphicMap X c f Ω) (hΩ : IsOpen Ω) (mapsTo : MapsTo f Ω S) :
    IsHolomorphicMap S c f Ω :=
  { hf with eventually_mem _ hz := eventually_of_mem (hΩ.mem_nhds hz) mapsTo }
theorem of_locally (h : ∀ z ∈ Ω, ∃ φ, IsHolomorphicMap X c φ {z} ∧ φ =ᶠ[𝓝 z] f) :
    IsHolomorphicMap X c f Ω := by
  choose φ hφ eq using h
  exact
    { eventually_mem z hz := (eq z hz).rw (fun _ p => p ∈ X) ((hφ z hz).eventually_mem z rfl)
      analyticOnNhd z hz := ((hφ z hz).analyticOnNhd z rfl).congr (eq z hz)
      analyticAt_coord z hz := (eq z hz).eq_of_nhds ▸
        ((hφ z hz).analyticAt_coord z rfl).congr ((eq z hz).fun_comp _) }
theorem continuousOn (hf : IsHolomorphicMap X c f Ω) : ContinuousOn f Ω :=
  hf.analyticOnNhd.continuousOn
theorem comp {β : E → P} (hβ : IsHolomorphicMap X c β Ω) {f : E' → E} {Ω' : Set E'}
    (hf : AnalyticOnNhd ℂ f Ω') (mapsTo : MapsTo f Ω' Ω) : IsHolomorphicMap X c (β ∘ f) Ω' where
  eventually_mem z hz := (hf z hz).continuousAt.eventually (hβ.eventually_mem _ (mapsTo hz))
  analyticOnNhd := hβ.analyticOnNhd.comp hf.restrictScalars mapsTo
  analyticAt_coord z hz := (hβ.analyticAt_coord _ (mapsTo hz)).comp (hf z hz)
theorem tendsto (hf : IsHolomorphicMap X c f Ω) (hz : z ∈ Ω) : Tendsto f (𝓝 z) (𝓝[X] f z) :=
  tendsto_nhdsWithin_iff.2 ⟨(hf.analyticOnNhd z hz).continuousAt, hf.eventually_mem z hz⟩
theorem vanishesToOrder_comp (hf : IsHolomorphicMap X c f Ω) (hz : z ∈ Ω) {t : ℕ}
    (order : VanishesToOrder F (f z) t (𝓝[X] f z)) : VanishesToOrder (F ∘ f) z t :=
  order.comp (hf.tendsto hz) (hf.analyticOnNhd z hz).differentiableAt.isBigO_sub
theorem linear_comp (hf : IsHolomorphicMap X c f Ω) {φ : P → P'} (hφ : AnalyticOnNhd ℝ φ X)
    (mapsTo : MapsTo φ X X') (A : V →L[ℂ] V')
    (linear : ∀ o ∈ X, ∀ p ∈ X, c' (φ o) (φ p) = A (c o p)) : IsHolomorphicMap X' c' (φ ∘ f) Ω where
  eventually_mem z hz := (hf.eventually_mem z hz).mono fun _ => @mapsTo _
  analyticOnNhd := hφ.comp hf.analyticOnNhd hf.mapsTo
  analyticAt_coord z hz := ((A.analyticAt _).comp (hf.analyticAt_coord z hz)).congr <|
    (hf.eventually_mem z hz).mono fun _ hw => (linear _ (hf.mapsTo hz) _ hw).symm
end IsHolomorphicMap
theorem isHolomorphic_const (a : ℂ) : IsHolomorphic X c fun _ => a :=
  ⟨fun _ => analyticOnNhd_const⟩
namespace IsHolomorphic
theorem congr {F G : P → V'} (hF : IsHolomorphic X c F) (eq : EqOn F G X) : IsHolomorphic X c G :=
  ⟨fun hf z hz => (hF.analyticOnNhd_comp hf z hz).congr
    ((hf.eventually_mem z hz).mono fun _ => @eq _)⟩
theorem mono {F : P → V'} (hF : IsHolomorphic X c F) (subset : S ⊆ X) : IsHolomorphic S c F :=
  ⟨fun hf => hF.analyticOnNhd_comp (hf.mono_right subset)⟩
theorem linear_comp [FiniteDimensional ℂ E] {F : P → E} (hF : IsHolomorphic X c F)
    (φ : E →ₗ[ℂ] E') : IsHolomorphic X c (φ ∘ F) :=
  ⟨fun hf => φ.toContinuousLinearMap.comp_analyticOnNhd (hF.analyticOnNhd_comp hf)⟩
theorem add (hF : IsHolomorphic X c F) (hG : IsHolomorphic X c G) : IsHolomorphic X c (F + G) :=
  ⟨fun hf => (hF.analyticOnNhd_comp hf).add (hG.analyticOnNhd_comp hf)⟩
theorem mul (hF : IsHolomorphic X c F) (hG : IsHolomorphic X c G) : IsHolomorphic X c (F * G) :=
  ⟨fun hf => (hF.analyticOnNhd_comp hf).mul (hG.analyticOnNhd_comp hf)⟩
theorem holomorphic_comp {Y : Type} [TopologicalSpace Y] {q : RiemannDomain Y E} {g : Y → P}
    (hF : IsHolomorphic X c F) (hg : ∀ y, IsHolomorphicMap X c (g ∘ q.sheet y) (q.sheet y).source) :
    q.Holomorphic (F ∘ g) :=
  fun y => hF.analyticOnNhd_comp (hg y) _ (q.mem_sheet_source y)
theorem exp (hF : IsHolomorphic X c F) : IsHolomorphic X c fun p => Complex.exp (F p) :=
  ⟨fun hf => (hF.analyticOnNhd_comp hf).cexp⟩
end IsHolomorphic
theorem isHolomorphic_eval {κ : Type*} {θ : P → κ → ℂ} (hθ : ∀ i, IsHolomorphic X c fun p => θ p i)
    (F : MvPolynomial κ ℂ) : IsHolomorphic X c fun p => MvPolynomial.eval (θ p) F :=
  ⟨fun hf => .aeval_mvPolynomial (fun i => (hθ i).analyticOnNhd_comp hf) F⟩
namespace Chart
variable {d : ℕ} (χ : Chart S c d)
theorem point_mem {v} (hv : v ∈ χ.target) : χ.point v ∈ S := χ.isHolomorphicMap_point.mapsTo hv
theorem invOn : InvOn χ.coord χ.point χ.target S :=
  ⟨fun _ => χ.coord_point, fun _ => χ.point_coord⟩
theorem bijOn_point : BijOn χ.point χ.target S :=
  χ.invOn.bijOn (fun _ => χ.point_mem) fun _ => χ.coord_mem
theorem bijOn_coord : BijOn χ.coord S χ.target := χ.bijOn_point.symm χ.invOn.symm
theorem eqOn_comp : EqOn F ((F ∘ χ.point) ∘ χ.coord) S :=
  fun _ hp => congrArg F (χ.point_coord hp).symm
theorem tendsto_point (hp : p ∈ S) : Tendsto χ.point (𝓝 (χ.coord p)) (𝓝[S] p) := by
  simpa only [χ.point_coord hp] using χ.isHolomorphicMap_point.tendsto (χ.coord_mem hp)
theorem vanishesToOrder_of_comp_point (hp : p ∈ S) {t : ℕ}
    (order : VanishesToOrder (F ∘ χ.point) (χ.coord p) t) : VanishesToOrder F p t (𝓝[S] p) :=
  have coord : DifferentiableWithinAt ℝ χ.coord S p :=
    (χ.analyticOnNhd_coord p hp).differentiableWithinAt
  χ.eqOn_comp.eventuallyEq_nhdsWithin.trans_isBigO
    (order.comp coord.continuousWithinAt coord.isBigO_sub)
theorem injective_fderiv_point {v : Fin d → ℂ} (hv : v ∈ χ.target) :
    Function.Injective (fderiv ℝ χ.point v) := by
  have leftInverse : χ.coord ∘ χ.point =ᶠ[𝓝 v] id :=
    eventuallyEq_of_mem (χ.isOpen_target.mem_nhds hv) fun _ => χ.coord_point
  have chain : fderiv ℝ χ.coord (χ.point v) ∘L fderiv ℝ χ.point v = .id ℝ _ := by
    rw [← fderiv_comp v
      (χ.analyticOnNhd_coord _ (χ.point_mem hv)).differentiableAt
      (χ.isHolomorphicMap_point.analyticOnNhd v hv).differentiableAt,
      leftInverse.fderiv_eq, fderiv_id]
  exact Function.LeftInverse.injective (g := fderiv ℝ χ.coord _) (DFunLike.congr_fun chain)
theorem isHolomorphic_comp_coord {A : (Fin d → ℂ) → ℂ} (hA : AnalyticOnNhd ℂ A χ.target) :
    IsHolomorphic S c (A ∘ χ.coord) :=
  ⟨fun hf => hA.comp (χ.isHolomorphic_coord.analyticOnNhd_comp hf) fun _ hz =>
    χ.coord_mem (hf.mapsTo hz)⟩
theorem isHolomorphic_iff : IsHolomorphic S c F ↔ AnalyticOnNhd ℂ (F ∘ χ.point) χ.target :=
  ⟨fun hF => hF.analyticOnNhd_comp χ.isHolomorphicMap_point, fun hF =>
    (χ.isHolomorphic_comp_coord hF).congr χ.eqOn_comp.symm⟩
include χ
theorem analyticOn (hF : IsHolomorphic S c F) : AnalyticOn ℝ F S :=
  ((χ.isHolomorphic_iff.1 hF).restrictScalars.comp χ.analyticOnNhd_coord
    fun _ => χ.coord_mem).analyticOn.congr χ.eqOn_comp
theorem eqOn_zero (hF : IsHolomorphic S c F) (hp : p ∈ S) (zero : ∀ᶠ q in 𝓝[S] p, F q = 0) :
    EqOn F 0 S := by
  have near : F ∘ χ.point =ᶠ[𝓝 (χ.coord p)] 0 := (χ.tendsto_point hp).eventually zero
  rw [← χ.bijOn_point.image_eq, EqOn, forall_mem_image]
  exact (χ.isHolomorphic_iff.1 hF).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    χ.convex_target.isPreconnected (χ.coord_mem hp) near
end Chart
theorem IsHolomorphic.of_differentiableOn [HasGlobalChart X c]
    (h : ∀ {m} {f : (Fin m → ℂ) → P} {Ω}, IsOpen Ω → IsHolomorphicMap X c f Ω →
      DifferentiableOn ℂ (F ∘ f) Ω) : IsHolomorphic X c F :=
  have ⟨_, ⟨χ⟩⟩ := HasGlobalChart.exists_globalChart X c
  χ.isHolomorphic_iff.2 <|
    (h χ.isOpen_target χ.isHolomorphicMap_point).analyticOnNhd_of_finiteDimensional χ.isOpen_target
theorem IsHolomorphic.analyticOn_comp {G : P → E} (hG : IsHolomorphic X c G) {φ : E → ℂ} {A}
    (hφ : AnalyticOn ℂ φ A) (maps : MapsTo G X A) : IsHolomorphic X c (φ ∘ G) where
  analyticOnNhd_comp {_ _ _ f _} hf z hz :=
    have within : AnalyticWithinAt ℂ (φ ∘ G ∘ f) (f ⁻¹' X) z :=
      (hφ _ (maps (hf.mapsTo hz))).comp (f := G ∘ f)
        (hG.analyticOnNhd_comp hf z hz).analyticWithinAt fun _ => @maps _
    analyticWithinAt_univ.1 <|
      within.mono_of_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (hf.eventually_mem z hz))
theorem IsHolomorphic.differentiableOn [HasGlobalChart X c] (hF : IsHolomorphic X c F) :
    DifferentiableOn ℝ F X :=
  have ⟨_, ⟨χ⟩⟩ := HasGlobalChart.exists_globalChart X c
  (χ.analyticOn hF).differentiableOn
theorem IsHolomorphic.continuousOn [HasGlobalChart X c] (hF : IsHolomorphic X c F) :
    ContinuousOn F X :=
  hF.differentiableOn.continuousOn
theorem isHolomorphic_tsum [HasGlobalChart X c] {ι : Type*} {F : ι → P → ℂ} {b : P → ℝ}
    (hF : ∀ i, IsHolomorphic X c (F i)) (hb : ContinuousOn b X)
    (le : ∀ p ∈ X, ∀ S : Finset ι, ∑ i ∈ S, ‖F i p‖ ≤ b p) :
    IsHolomorphic X c (∑' i, F i ·) ∧ ∀ {d} (χ : Chart X c d), ∀ z ∈ χ.target, ∀ v,
      HasSum (fun i => fderiv ℂ (F i ∘ χ.point) z v) (fderiv ℂ ((∑' i, F i ·) ∘ χ.point) z v) := by
  have chart {d} (χ : Chart X c d) z (hz : z ∈ χ.target) :
      AnalyticAt ℂ ((∑' i, F i ·) ∘ χ.point) z ∧ _ :=
    SeveralVariables.analyticAt_tsum (χ.isOpen_target.mem_nhds hz)
      (fun i => (χ.isHolomorphic_iff.1 (hF i)).differentiableOn)
      (hb.comp χ.isHolomorphicMap_point.continuousOn fun _ => χ.point_mem)
      fun _ mem => le _ (χ.point_mem mem)
  obtain ⟨_, ⟨χ⟩⟩ := HasGlobalChart.exists_globalChart X c
  exact ⟨χ.isHolomorphic_iff.2 fun z hz => (chart χ z hz).1, fun χ z hz => (chart χ z hz).2⟩
end ChartedSet
end
end

-- Lib.Complex.Plurisubharmonic.SubMean
section
open Filter Topology Set Metric MeasureTheory Real
open scoped Polynomial
noncomputable instance : MeasureSpace Circle := ⟨.haarMeasure ⊤⟩
instance : IsProbabilityMeasure (volume : Measure Circle) := ⟨Measure.haarMeasure_self⟩
instance : (volume : Measure Circle).IsHaarMeasure := Measure.isHaarMeasure_haarMeasure ⊤
theorem Continuous.integrable_circle {f : Circle → ℝ} (hf : Continuous f) : Integrable f :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)
theorem AnalyticOnNhd.continuous_circle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) : Continuous fun z : Circle ↦ f z :=
  hf.continuousOn.comp_continuous (by fun_prop) (by simp)
theorem Continuous.integral_circle {T : Type*} [TopologicalSpace T] [FirstCountableTopology T]
    [LocallyCompactSpace T] {f : T → Circle → ℝ} (hf : Continuous f.uncurry) :
    Continuous (∫ z, f · z) := by
  simpa using continuous_parametric_integral_of_continuous (μ := volume) hf isCompact_univ
theorem Metric.mul_mem_ball {t z : ℂ} {ρ : ℝ} (ht : t ∈ ball 0 ρ) (hz : z ∈ closedBall 0 1) :
    t * z ∈ ball 0 ρ :=
  mul_comm t z ▸ balanced_ball_zero.smul_mem (mem_closedBall_zero_iff.1 hz) ht
theorem Polynomial.integral_re_eval_circle (p : ℂ[X]) :
    ∫ z : Circle, (p.eval ↑z).re = (p.eval 0).re := by
  simp only [eval_eq_sum_range, Complex.re_sum]
  rw [integral_finsetSum _ fun _ _ ↦ Continuous.integrable_circle (by fun_prop)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  obtain rfl | ne := eq_or_ne k 0
  · simp
  have turn : (Circle.exp (π / k) : ℂ) ^ k = -1 := by
    simp [← Complex.exp_nat_mul, ← mul_assoc, mul_div_cancel₀, ne]
  have zero : ∫ z : Circle, (p.coeff k * z ^ k).re = 0 :=
    integral_eq_zero_of_mul_left_eq_neg (g := Circle.exp (π / k)) fun z ↦ by
      rw [Circle.coe_mul, mul_pow, turn, neg_one_mul, mul_neg, Complex.neg_re]
  simpa [ne] using zero
namespace SeveralVariables
theorem exists_polynomial_re_mem_Ioo {g : Circle → ℝ} (hg : Continuous g) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℂ[X], ∀ z : Circle, (p.eval ↑z).re ∈ Ioo (g z) (g z + ε) := by
  have monomial (c : ℂ) (n : ℤ) : ∃ p : ℂ[X],
      ∀ x : UnitAddCircle, (p.eval ↑x.toCircle).re = (c * fourier n x).re := by
    obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
    · exact ⟨.monomial m c, fun x ↦ by simp [AddCircle.toCircle_nsmul]⟩
    · refine ⟨.monomial m (starRingEnd ℂ c), fun x ↦ ?_⟩
      rw [fourier_neg]
      simp [AddCircle.toCircle_nsmul, -map_pow]
  choose p re_eq using monomial
  let G : C(UnitAddCircle, ℂ) := ⟨fun x ↦ (g x.toCircle + ε / 2 : ℝ), by fun_prop⟩
  obtain ⟨f, hf, close : dist G f < ε / 2⟩ :=
    (Submodule.dense_iff_topologicalClosure_eq_top.mpr span_fourier_closure_eq_top).exists_dist_lt
      G (half_pos hε)
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hf
  refine ⟨∑ n ∈ c.support, p (c n) n,
    (AddCircle.homeomorphCircle one_ne_zero).surjective.forall.2 fun x ↦ ?_⟩
  grw [← ContinuousMap.dist_apply_le_dist x, dist_eq_norm, ← Complex.abs_re_le_norm] at close
  simp [G, Finsupp.sum, AddCircle.homeomorphCircle_apply, Polynomial.eval_finsetSum, re_eq, abs_lt]
    at close ⊢
  constructor <;> linarith [close.1, close.2]
theorem exists_entire_re_mem_Ioo {c : ℂ} {R : ℝ} (hR : 0 < R) {g : sphere c R → ℝ}
    (hg : Continuous g) {ε : ℝ} (hε : 0 < ε) :
    ∃ H : ℂ → ℂ, Differentiable ℂ H ∧ ∀ t : sphere c R, (H t).re ∈ Ioo (g t) (g t + ε) := by
  let point (z : Circle) : sphere c R := ⟨c + R * z, by simp [abs_of_pos hR]⟩
  obtain ⟨p, between⟩ := exists_polynomial_re_mem_Ioo (g := (g <| point ·)) (by fun_prop) hε
  refine ⟨fun t ↦ p.eval ((t - c) / R), by fun_prop, fun ⟨t, ht⟩ ↦ ?_⟩
  let z : Circle := ⟨(t - c) / R, by simp_all [Submonoid.unitSphere, abs_of_pos hR, hR.ne']⟩
  simpa [point, z, mul_div_cancel₀, hR.ne'] using between z
theorem exists_entire_re_mem_interval_on_sphere {c : ℂ} {R : ℝ} (hR : 0 < R)
    {S : sphere c R → Set ℝ} (isOpen : IsOpen {q : _ × ℝ | q.2 ∈ S q.1})
    (interval : ∀ t, (S t).OrdConnected) (nonempty : ∀ t, ∃ σ ≤ 0, σ ∈ S t) :
    ∃ H : ℂ → ℂ, Differentiable ℂ H ∧ ∀ t : sphere c R, (H t).re ∈ Iic 0 ∩ S t := by
  have constant (z) : ∃ σ, ∀ᶠ t in 𝓝 z, σ ∈ Iic 0 ∩ S t :=
    have ⟨σ, nonpos, mem⟩ := nonempty z
    ⟨σ, .and (.of_forall fun _ ↦ nonpos) ((isOpen.preimage (.prodMk_left σ)).mem_nhds mem)⟩
  obtain ⟨σ, mem⟩ : ∃ σ : C(sphere c R, ℝ), ∀ z, σ z ∈ Iic 0 ∩ S z :=
    exists_continuous_forall_mem_convex_of_local_const
      (fun z ↦ (convex_Iic 0).inter (interval z).convex) constant
  obtain ⟨ε, hε, tube⟩ : ∃ ε > 0, thickening ε (range fun z ↦ (z, σ z)) ⊆ {q | q.2 ∈ S q.1} :=
    (isCompact_range (by fun_prop)).exists_thickening_subset_open isOpen
      (range_subset_iff.2 fun z ↦ (mem z).2)
  obtain ⟨H, hH, between⟩ := exists_entire_re_mem_Ioo hR (g := (σ · - ε)) (by fun_prop) hε
  refine ⟨H, hH, fun z ↦ ⟨by grind, ?_⟩⟩
  have close : dist (z, (H z).re) (z, σ z) < ε := by grind [dist_prod_same_left, Real.dist_eq]
  exact tube (mem_thickening_iff.2 ⟨_, mem_range_self z, close⟩)
theorem PlurisubharmonicOn.le_integral {u : ℂ → EReal} {g : Circle → ℝ}
    (hu : PlurisubharmonicOn u (closedBall 0 1)) (hg : Continuous g)
    (le : ∀ z : Circle, u z ≤ g z) : u 0 ≤ ∫ z, g z := by
  refine EReal.le_coe_of_forall_pos_le_add_mul 1 fun ε hε ↦ ?_
  obtain ⟨p, between⟩ := exists_polynomial_re_mem_Ioo hg hε
  have on_circle (z : Circle) : u z < (p.eval ↑z).re :=
    (le z).trans_lt (EReal.coe_lt_coe (between z).1)
  have centre : u 0 < (p.eval 0).re := hu.lt_of_lt_on_frontier (isCompact_closedBall ..)
    (fun t _ ↦ (p.differentiable.analyticAt t).harmonicAt_re.superharmonicAt)
    (fun t ht ↦ on_circle ⟨t, frontier_closedBall_subset_sphere ht⟩) (by simp)
  have mean := calc (p.eval 0).re
    _ = ∫ z : Circle, (p.eval ↑z).re := p.integral_re_eval_circle.symm
    _ ≤ ∫ z, g z + ε := integral_mono (Continuous.integrable_circle (by fun_prop))
        (hg.integrable_circle.add (integrable_const _)) fun z ↦ (between z).2.le
    _ = (∫ z, g z) + ε * 1 := by simp [integral_add hg.integrable_circle (integrable_const _)]
  grw [centre, mean]
theorem integral_circle_le_add_of_leviForm_le {u : ℂ → ℝ} {b ρ : ℝ} {v : ℂ} (hv : v ∈ ball 0 ρ)
    (hu : ∀ t ∈ ball (0 : ℂ) ρ, ContDiffAt ℝ 2 u t ∧ leviFormDiag u t 1 ≤ b) {g : Circle → ℝ}
    (hg : Continuous g) (g_le : ∀ z, g z ≤ u (v * z)) : ∫ z, g z ≤ u 0 + b * ‖v‖ ^ 2 := by
  let w (t : ℂ) : ℝ := b * ‖t‖ ^ 2 - u t
  have subharmonic : PlurisubharmonicOn (fun t ↦ w (v * t)) (closedBall 0 1) := fun t ht ↦
    ((hu _ (mul_mem_ball hv ht)).elim plurisubharmonicAt_mul_norm_sq_sub).comp (by fun_prop)
  have majorant (z : Circle) : w (v * z) ≤ b * ‖v‖ ^ 2 - g z := by
    simpa [w] using sub_le_sub_left (g_le z) (b * ‖v‖ ^ 2)
  have mean : (w (v * 0) : EReal) ≤ ∫ z, b * ‖v‖ ^ 2 - g z :=
    subharmonic.le_integral (by fun_prop) fun z ↦ EReal.coe_le_coe (majorant z)
  simpa [w, integral_sub (integrable_const _) hg.integrable_circle, le_sub_iff_add_le]
    using EReal.coe_le_coe_iff.1 mean
end SeveralVariables
end

-- Lib.Complex.RiemannDomain.Holomorphic
alias Up0222_fderiv := fderiv
alias Up0222_fderiv_comp := fderiv_comp
section
open Filter Set Topology
section
namespace RiemannDomain
end RiemannDomain
open RiemannDomain
variable {X E F G : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedAddCommGroup G] {p : RiemannDomain X E} {f g : X → F} {x : X}
section Field
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E] [NormedSpace 𝕜 F]
  [NormedSpace 𝕜 G]
theorem RiemannDomain.IsSectionOn.analyticAt_comp {s : E → X} {B : Set E} {ξ : E} (hs : p.IsSectionOn s B)
    (hξ : B ∈ 𝓝 ξ) (hf : AnalyticAt 𝕜 (f ∘ p.sheet (s ξ)) (p (s ξ))) : AnalyticAt 𝕜 (f ∘ s) ξ :=
  (hs.apply_eq ξ (mem_of_mem_nhds hξ) ▸ hf).congr ((hs.eventuallyEq_sheet hξ).fun_comp f).symm
theorem RiemannDomain.IsSectionOn.fderiv_eq {s : E → X} {B : Set E} {ξ : E} (hs : p.IsSectionOn s B)
    (hξ : B ∈ 𝓝 ξ) : p.fderiv 𝕜 f (s ξ) = Up0222_fderiv 𝕜 (f ∘ s) ξ := by
  rw [RiemannDomain.fderiv, hs.apply_eq ξ (mem_of_mem_nhds hξ)]
  exact ((hs.eventuallyEq_sheet hξ).fun_comp f).fderiv_eq.symm
variable (𝕜) in
theorem RiemannDomain.eventually_fderiv_eq (f : X → F) (x : X) :
    (fun ξ ↦ p.fderiv 𝕜 f (p.sheet x ξ)) =ᶠ[𝓝 (p x)] Up0222_fderiv 𝕜 (f ∘ p.sheet x) :=
  (eventually_mem_nhds_iff.2 (p.sheet_source_mem_nhds x)).mono fun _ ↦
    (p.isSectionOn_sheet x).fderiv_eq
theorem RiemannDomain.fderiv_prodMk {g : X → G} (hf : AnalyticAt 𝕜 (f ∘ p.sheet x) (p x))
    (hg : AnalyticAt 𝕜 (g ∘ p.sheet x) (p x)) (w : E) :
    p.fderiv 𝕜 (fun y ↦ (f y, g y)) x w = (p.fderiv 𝕜 f x w, p.fderiv 𝕜 g x w) :=
  (have eqStep1 := hf.differentiableAt.fderiv_prodMk hg.differentiableAt; congr(($eqStep1) w))
namespace RiemannDomain.Analytic
theorem continuous (hf : p.Analytic 𝕜 f) : Continuous f :=
  continuous_iff_continuousAt.2 fun x ↦ p.continuousAt_of_comp_sheet (hf x).continuousAt
theorem analyticAt_comp_sheet (hf : p.Analytic 𝕜 f) {ξ : E} (hξ : ξ ∈ (p.sheet x).source) :
    AnalyticAt 𝕜 (f ∘ p.sheet x) ξ :=
  (p.isSectionOn_sheet x).analyticAt_comp ((p.sheet x).open_source.mem_nhds hξ) (hf _)
variable [NormedSpace ℝ E]
theorem isLocallyConstant [IsRCLikeNormedField 𝕜] (hf : p.Analytic 𝕜 f)
    (zero : ∀ y, p.fderiv 𝕜 f y = 0) : IsLocallyConstant f := by
  refine (IsLocallyConstant.iff_eventually_eq f).2 fun x ↦
    p.eventually_nhds_iff_eventually_sheet.2 ?_
  let s := p.sheet x
  have isOpen : IsOpen (s.source ∩ f ∘ s ⁻¹' {f x}) :=
    s.open_source.isOpen_inter_preimage_of_fderiv_eq_zero
      (fun _ hξ ↦ (hf.analyticAt_comp_sheet hξ).differentiableWithinAt)
      (fun _ hξ ↦ ((p.isSectionOn_sheet x).fderiv_eq (s.open_source.mem_nhds hξ)).symm.trans
        (zero _)) _
  exact mem_of_superset (isOpen.mem_nhds ⟨p.mem_sheet_source x, by simp [s]⟩) inter_subset_right
theorem eq_of_eventually_eq [PreconnectedSpace X] [CompleteSpace F] (hf : p.Analytic 𝕜 f) {c : F}
    (near : ∀ᶠ y in 𝓝 x, f y = c) (y : X) : f y = c := by
  let S := {y | ∀ᶠ z in 𝓝 y, f z = c}
  suffices closed : IsClosed S by
    have everywhere : S = univ :=
      IsClopen.eq_univ ⟨closed, isOpen_setOfPred_eventually_nhds⟩ ⟨x, near⟩
    exact (eq_univ_iff_forall.1 everywhere y).self_of_nhds
  refine isClosed_of_closure_subset fun w limit ↦ p.eventually_nhds_iff_eventually_sheet.2 <|
    (hf w).eventuallyEq_of_frequently_eventuallyEq analyticAt_const ?_
  have meets : ∃ᶠ ξ in 𝓝 (p w), p.sheet w ξ ∈ S := by
    rwa [mem_closure_iff_frequently, ← p.map_sheet_nhds] at limit
  exact (meets.and_eventually (p.sheet_source_mem_nhds w)).mono
    fun ξ ⟨mem, source⟩ ↦ (p.sheet w).continuousAt source mem
theorem dense_ne_zero [PreconnectedSpace X] [CompleteSpace F] (hf : p.Analytic 𝕜 f) (ne : f ≠ 0) :
    Dense {y | f y ≠ 0} := fun _ ↦
  mem_closure_iff_frequently.2 <| not_eventually.1 fun near ↦
    ne (funext (hf.eq_of_eventually_eq near))
end RiemannDomain.Analytic
end Field
namespace RiemannDomain.Analytic
variable {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] [NormedSpace 𝕜 G]
  [FiniteDimensional 𝕜 F] (hf : p.Analytic 𝕜 f) (L : F →ₗ[𝕜] G)
include hf
theorem map : p.Analytic 𝕜 (L <| f ·) := (L.analyticAt_comp <| hf ·)
theorem fderiv_map (x : X) (w : E) : p.fderiv 𝕜 (L <| f ·) x w = L (p.fderiv 𝕜 f x w) :=
  L.fderiv_comp_apply (hf x) w
end RiemannDomain.Analytic
variable [NormedSpace ℂ E] [NormedSpace ℂ F] [NormedSpace ℂ G]
theorem RiemannDomain.holomorphic_const (c : F) : p.Holomorphic (fun _ ↦ c) :=
  fun _ ↦ analyticAt_const
theorem RiemannDomain.holomorphic_comp_proj {g : E → F} (hg : ∀ x, AnalyticAt ℂ g (p x)) :
    p.Holomorphic (g ∘ p) :=
  fun x ↦ (hg x).congr (p.comp_comp_sheet g x).symm
theorem RiemannDomain.holomorphic_proj : p.Holomorphic p :=
  holomorphic_comp_proj (g := id) fun _ ↦ analyticAt_id
def IsOpen.riemannDomain {B : Set E} (hB : IsOpen B) : RiemannDomain B E :=
  ⟨(↑), hB.isOpenEmbedding_subtypeVal.isLocalHomeomorph⟩
theorem IsOpen.holomorphic_iff {B : Set E} (hB : IsOpen B) {g : E → F} :
    hB.riemannDomain.Holomorphic (g ·) ↔ AnalyticOnNhd ℂ g B :=
  ⟨fun h ξ hξ ↦ (h ⟨ξ, hξ⟩).congr (hB.riemannDomain.comp_comp_sheet g _),
    fun h ↦ holomorphic_comp_proj fun ξ ↦ h ξ ξ.2⟩
theorem RiemannDomain.fderiv_proj (x : X) : p.fderiv ℂ p x = .id ℂ E :=
  (p.comp_comp_sheet id x).fderiv_eq.trans fderiv_id
variable (p) in
structure RiemannDomain.IsHolomorphicAt (β : G → X) (w : G) : Prop where
  continuousAt : ContinuousAt β w
  analyticAt : AnalyticAt ℂ (p ∘ β) w
variable (p) in
theorem RiemannDomain.isHolomorphicAt_sheet (x : X) (ξ : E) (hξ : ξ ∈ (p.sheet x).source) :
    p.IsHolomorphicAt (p.sheet x) ξ :=
  ⟨(p.sheet x).continuousAt hξ, holomorphic_proj.analyticAt_comp_sheet hξ⟩
theorem RiemannDomain.IsHolomorphicAt.comp {β : G → X} {γ : F → G} {z : F} (hβ : p.IsHolomorphicAt β (γ z))
    (hγ : AnalyticAt ℂ γ z) : p.IsHolomorphicAt (β ∘ γ) z :=
  ⟨hβ.continuousAt.comp hγ.continuousAt, hβ.analyticAt.comp hγ⟩
namespace RiemannDomain.Holomorphic
theorem comp_left {h : F → G} (hf : p.Holomorphic f) (hh : ∀ x, AnalyticAt ℂ h (f x)) :
    p.Holomorphic (fun y ↦ h (f y)) :=
  fun x ↦ AnalyticAt.comp (g := h) (f := f ∘ p.sheet x) (by simpa using hh x) (hf x)
theorem add (hf : p.Holomorphic f) (hg : p.Holomorphic g) :
    p.Holomorphic (fun y ↦ f y + g y) :=
  fun x ↦ (hf x).add (hg x)
theorem sub (hf : p.Holomorphic f) (hg : p.Holomorphic g) :
    p.Holomorphic (fun y ↦ f y - g y) :=
  fun x ↦ (hf x).sub (hg x)
theorem sum {ι : Type*} {s : Finset ι} {f : ι → X → F} (hf : ∀ i ∈ s, p.Holomorphic (f i)) :
    p.Holomorphic (fun y ↦ ∑ i ∈ s, f i y) :=
  fun x ↦ s.analyticAt_fun_sum fun i hi ↦ hf i hi x
theorem mul {a b : X → ℂ} (ha : p.Holomorphic a) (hb : p.Holomorphic b) :
    p.Holomorphic (fun y ↦ a y * b y) :=
  fun x ↦ (ha x).mul (hb x)
theorem smul {a : X → ℂ} (ha : p.Holomorphic a) (hf : p.Holomorphic f) :
    p.Holomorphic (fun y ↦ a y • f y) :=
  fun x ↦ (ha x).smul (hf x)
theorem inv {a : X → ℂ} (ha : p.Holomorphic a) (h₀ : ∀ x, a x ≠ 0) :
    p.Holomorphic (fun y ↦ (a y)⁻¹) :=
  ha.comp_left fun x ↦ analyticAt_inv (h₀ x)
theorem analyticOnNhd_comp_section (hf : p.Holomorphic f) {s : E → X} {B : Set E}
    (hs : p.IsSectionOn s B) (hB : IsOpen B) : AnalyticOnNhd ℂ (f ∘ s) B :=
  fun _ hξ ↦ hs.analyticAt_comp (hB.mem_nhds hξ) (hf _)
theorem analyticAt_comp {β : G → X} {w : G} (hf : p.Holomorphic f) (hβ : p.IsHolomorphicAt β w) :
    AnalyticAt ℂ (f ∘ β) w :=
  ((hf (β w)).comp (f := p ∘ β) hβ.analyticAt).congr
    ((p.eventuallyEq_sheet_comp hβ.continuousAt .rfl).fun_comp f).symm
theorem comp {T : Type*} [TopologicalSpace T] {q : RiemannDomain T G} {β : T → X}
    (hf : p.Holomorphic f) (hβ : Continuous β) (hβ' : q.Holomorphic (p ∘ β)) :
    q.Holomorphic (f ∘ β) :=
  fun t ↦ hf.analyticAt_comp ⟨hβ.continuousAt.comp (q.continuousAt_sheet t), hβ' t⟩
protected theorem fderiv_comp {β : G → X} {w : G} (hf : p.Holomorphic f)
    (hβ : p.IsHolomorphicAt β w) :
    Up0222_fderiv ℂ (f ∘ β) w = p.fderiv ℂ f (β w) ∘L Up0222_fderiv ℂ (p ∘ β) w :=
  ((p.eventuallyEq_sheet_comp hβ.continuousAt .rfl).fun_comp f).fderiv_eq.trans
    (Up0222_fderiv_comp w (hf (β w)).differentiableAt hβ.analyticAt.differentiableAt)
theorem deriv_comp_sheet (hf : p.Holomorphic f) {γ : ℂ → E} (hγ : AnalyticAt ℂ γ 0)
    (centre : γ 0 = p x) :
    deriv (fun t ↦ f (p.sheet x (γ t))) 0 = p.fderiv ℂ f x (deriv γ 0) :=
  ((hf x).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    hγ.differentiableAt.hasDerivAt centre.symm).deriv
theorem fderiv_apply [CompleteSpace F] (hf : p.Holomorphic f) (v : E) :
    p.Holomorphic (fun y ↦ p.fderiv ℂ f y v) := fun x ↦
  ((hf x).fderiv_apply v).congr ((p.eventually_fderiv_eq ℂ f x).symm.fun_comp (· v))
protected theorem fderiv_fderiv_comm [CompleteSpace F] (hf : p.Holomorphic f)
    (v w : E) : p.fderiv ℂ (fun y ↦ p.fderiv ℂ f y w) x v =
      p.fderiv ℂ (fun y ↦ p.fderiv ℂ f y v) x w := by
  have second (v w) : p.fderiv ℂ (p.fderiv ℂ f · w) x v =
      Up0222_fderiv ℂ (Up0222_fderiv ℂ (f ∘ p.sheet x)) (p x) v w := by
    have near : (p.fderiv ℂ f · w) ∘ p.sheet x =ᶠ[𝓝 (p x)] (Up0222_fderiv ℂ (f ∘ p.sheet x) · w) :=
      (p.eventually_fderiv_eq ℂ f x).fun_comp (· w)
    rw [RiemannDomain.fderiv]
    unfold Up0221_fderiv Up0222_fderiv
    unfold Up0222_fderiv at near
    rw [near.fderiv_eq]
    simp [fderiv_clm_apply (hf x).fderiv.differentiableAt]
  rw [second, second]
  exact (hf x).contDiffAt.isSymmSndFDerivAt_of_omega.eq v w
end RiemannDomain.Holomorphic
def RiemannDomain.overLine (p : RiemannDomain X (Unit → ℂ)) : RiemannDomain X ℂ :=
  ⟨(p · ()), (Homeomorph.funUnique Unit ℂ).isLocalHomeomorph.comp p.isLocalHomeomorph⟩
theorem RiemannDomain.holomorphic_overLine_iff {p : RiemannDomain X (Unit → ℂ)} :
    p.overLine.Holomorphic f ↔ p.Holomorphic f :=
  ⟨(·.comp continuous_id <| p.holomorphic_proj.map (.proj ())),
    (·.comp continuous_id fun x ↦ .pi fun _ ↦ p.overLine.holomorphic_proj x)⟩
theorem RiemannDomain.exists_holomorphic_extension [PreconnectedSpace X] [FiniteDimensional ℂ E] [CompleteSpace F]
    {δ : X → ℂ} (hδ : p.Holomorphic δ) (nonzero : δ ≠ 0)
    (hf : ∀ y, δ y ≠ 0 → AnalyticAt ℂ (f ∘ p.sheet y) (p y))
    {B : X → ℝ} (hB : Continuous B) (bound : ∀ y, δ y ≠ 0 → ‖f y‖ ≤ B y) :
    ∃ g, p.Holomorphic g ∧ (∀ y, δ y ≠ 0 → g y = f y) ∧ ∀ y, ‖g y‖ ≤ B y := by
  let A := {y | δ y ≠ 0}
  have dense : Dense A := hδ.dense_ne_zero nonzero
  let g := extendFrom A f
  have extend : ∀ y ∈ A, g y = f y := extendFrom_extends
    fun y ne ↦ (p.continuousAt_of_comp_sheet (hf y ne).continuousAt).continuousWithinAt
  suffices hg : p.Holomorphic g from ⟨g, hg, extend, dense.induction
    (fun y ne ↦ (congrArg norm (extend y ne)).trans_le (bound y ne))
    (isClosed_le hg.continuous.norm hB)⟩
  intro x
  let s := p.sheet x
  have often : ∃ᶠ ξ in 𝓝 (p x), δ (s ξ) ≠ 0 := by
    simpa [mem_closure_iff_frequently, ← p.map_sheet_nhds] using! dense x
  have bounded : ∀ᶠ ξ in 𝓝 (p x), δ (s ξ) ≠ 0 → AnalyticAt ℂ (f ∘ s) ξ ∧ ‖f (s ξ)‖ ≤ B x + 1 := by
    filter_upwards [eventually_mem_nhds_iff.2 (p.sheet_source_mem_nhds x),
      p.eventually_nhds_iff_eventually_sheet.1 ((hB.tendsto x).eventually_le_const (lt_add_one _))]
      with ξ near le ne
    exact ⟨(p.isSectionOn_sheet x).analyticAt_comp near (hf _ ne), (bound _ ne).trans le⟩
  obtain ⟨h, hh, eq⟩ := SeveralVariables.exists_analyticAt_extension_of_norm_le (hδ x) often bounded
  refine hh.congr ?_
  filter_upwards [p.sheet_source_mem_nhds x, hh.eventually_continuousAt, eq.eventually_nhds]
    with ξ hξ limit eq
  refine (extendFrom_eq (dense _) ?_).symm
  rw [← s.map_nhdsWithin_preimage_eq hξ, tendsto_map'_iff]
  exact limit.continuousWithinAt.tendsto.congr' (eventually_nhdsWithin_iff.2 eq)
variable (p) in
def RiemannDomain.holomorphic : Subalgebra ℂ (X → ℂ) where
  carrier := {f | p.Holomorphic f}
  mul_mem' := Holomorphic.mul; add_mem' := Holomorphic.add
  algebraMap_mem' := holomorphic_const
variable (p) in
noncomputable def RiemannDomain.derivation (v : E) : Derivation ℂ p.holomorphic p.holomorphic :=
  .mk'
    { toFun f := ⟨(p.fderiv ℂ f.1 · v), f.2.fderiv_apply v⟩
      map_add' f g := Subtype.ext <| funext fun x ↦
        (have eqStep1 := fderiv_add (f.2 x).differentiableAt (g.2 x).differentiableAt; congr(($eqStep1) v))
      map_smul' c f := Subtype.ext <| funext fun x ↦
        (have eqStep1 := fderiv_const_smul (f.2 x).differentiableAt c; congr(($eqStep1) v)) }
    fun f g ↦ Subtype.ext <| funext fun x ↦ by
      simpa using! (have eqStep1 := fderiv_mul (f.2 x).differentiableAt (g.2 x).differentiableAt; congr(($eqStep1) v))
end
end

-- Lib.Complex.Plurisubharmonic.Harnack
section
open Metric Real Set SeveralVariables InnerProductSpace
def IsNearlySuperharmonic (η : ℝ) (g : ℂ → ℝ) : Prop := ∃ φ : ℂ → ℝ, ∀ u ∈ closedBall 0 2⁻¹,
  SuperharmonicAt φ u ∧ φ u ∈ Icc (g u) ((1 + ‖u‖ + η) * g 0)
namespace IsNearlySuperharmonic
variable {η a : ℝ} {F g : ℂ → ℝ}
theorem of_le_mul_centre (nonneg : 0 ≤ F 0) (le : ∀ u ∈ closedBall 0 2⁻¹, F u ≤ (1 + η) * F 0) :
    IsNearlySuperharmonic η F :=
  ⟨fun _ ↦ (1 + η) * F 0, fun u hu ↦
    ⟨(harmonicAt_const _).superharmonicAt, le u hu, by grw [← norm_nonneg u, add_zero]⟩⟩
theorem add (hg : IsNearlySuperharmonic η g) (hF : IsNearlySuperharmonic η F) :
    IsNearlySuperharmonic η (g + F) := by
  choose φ φ_superharmonic le_φ φ_le using hg
  choose ψ ψ_superharmonic le_ψ ψ_le using hF
  refine ⟨φ + ψ, fun u hu ↦ ⟨(φ_superharmonic u hu).add (ψ_superharmonic u hu), add_le_add (le_φ u hu) (le_ψ u hu), ?_⟩⟩
  simpa [mul_add] using add_le_add (φ_le u hu) (ψ_le u hu)
theorem sum {I : Type*} {A : Finset I} {g : I → ℂ → ℝ}
    (h : ∀ i ∈ A, IsNearlySuperharmonic η (g i)) :
    IsNearlySuperharmonic η (∑ i ∈ A, g i ·) :=
  A.sum_fn g ▸ A.sum_induction g _ (fun _ _ ↦ add) (of_le_mul_centre le_rfl (by simp)) h
variable (h : IsNearlySuperharmonic η g)
include h
theorem le_mul_centre {u : ℂ} (hu : u ∈ closedBall 0 2⁻¹) : g u ≤ (1 + ‖u‖ + η) * g 0 :=
  h.elim fun φ between ↦ nonempty_Icc.1 ⟨φ u, (between u hu).2⟩
theorem of_le_add (hη : 0 ≤ η) (ha : 0 ≤ a) (le : ∀ u ∈ closedBall 0 2⁻¹, F u ≤ g u + (1 + η) * a)
    (centre : g 0 + a ≤ F 0) : IsNearlySuperharmonic η F := by
  have rest : IsNearlySuperharmonic η (F - g) :=
    of_le_mul_centre (sub_nonneg.2 (by linarith)) fun u hu ↦ by
      grw [Pi.sub_apply, Pi.sub_apply, le u hu, ← centre, add_sub_cancel_left, add_sub_cancel_left]
  simpa using h.add rest
theorem min_const (hη : 0 ≤ η) (ha : 0 ≤ a) : IsNearlySuperharmonic η fun u ↦ min (g u) a := by
  obtain le | ge := le_total (g 0) a
  · exact h.of_le_add hη le_rfl (by simp) (by simpa)
  · refine of_le_mul_centre (by simpa [ge]) fun u _ ↦ ?_
    grw [min_le_right, min_eq_right ge, ← hη, add_zero, one_mul]
omit h
theorem iSup_add_three {I : Type*} [Nonempty I] {g : I → ℂ → ℝ}
    (h : ∀ i, IsNearlySuperharmonic η (g i)) (hη : η ∈ Icc 0 1) (nonneg : ∀ i u, 0 ≤ g i u)
    (unique : ∀ i k, η ≤ g i 0 → η ≤ g k 0 → ∀ u, g i u = g k u) :
    IsNearlySuperharmonic η fun u ↦ (⨆ i, g i u) + 3 := by
  choose! k reaches using fun some : ∃ i, η ≤ g i 0 ↦ some
  obtain ⟨η_nonneg, η_le⟩ := hη
  have le {u} (hu : u ∈ closedBall 0 2⁻¹) (i) : g i u ≤ g k u + 3 * η := by
    obtain small | large := le_total (g i 0) η
    · calc g i u ≤ (1 + ‖u‖ + η) * η := by grw [(h i).le_mul_centre hu, small]
        _ ≤ 3 * η := by
          gcongr
          linarith [mem_closedBall_zero_iff.1 hu]
        _ ≤ g k u + 3 * η := le_add_of_nonneg_left (nonneg k u)
    · exact le_add_of_le_of_nonneg (unique i k large (reaches ⟨i, large⟩) u).le (by positivity)
  have centre : g k 0 ≤ ⨆ i, g i 0 := le_ciSup ⟨_, forall_mem_range.2 (le (by simp))⟩ k
  exact (h k).of_le_add η_nonneg zero_le_three (fun u hu ↦ by linarith [ciSup_le (le hu)])
    (by simpa)
variable {U : Set ℂ} (along : ∀ g, AnalyticOnNhd ℂ g (ball 0 1) → MapsTo g (ball 0 1) U →
  IsNearlySuperharmonic η fun z ↦ F (g z))
include along
theorem isSubharmonicUpTo_const_sub {ε : ℝ} (error : ∀ z, η * F z ≤ ε) :
    IsSubharmonicUpTo ε (fun z ↦ (a - F z : ℝ)) U := by
  intro g hg maps k hk lt
  simp only [EReal.coe_le_coe_iff, EReal.coe_lt_coe_iff] at lt ⊢
  obtain ⟨φ, between⟩ := along g hg maps
  choose superharmonic above below using between
  have centre : (a : EReal) ≤ (φ 0 + k 0 + 0 : ℝ) := PlurisubharmonicOn.isSubharmonicUpTo
    (fun _ _ ↦ plurisubharmonicAt_const (EReal.coe_ne_top a)) g hg maps _
    (fun z hz ↦ (superharmonic z hz).add (hk z hz))
    fun z hz ↦ EReal.coe_lt_coe (by linarith [lt z hz, above z hz.le])
  grw [EReal.coe_le_coe_iff.1 centre, below 0 (by simp), norm_zero]
  linarith [error (g 0)]
theorem harnack {G : ℂ → ℂ} {n : ℕ} {R ρ : ℝ} (two_le : 2 ≤ n) (pos : 0 < η)
    (mem : ∀ v, F v ∈ Icc 0 (n : ℝ)) (centre : ball 0 (3 * n) ⊆ U)
    (hG : AnalyticOnNhd ℂ G U) (one_lt : 1 < R) (hρ : ρ ∈ Ioc 0 1)
    (large : ∀ v ∈ U \ ball 0 1, ‖v‖ ≤ ‖G v‖ ∧ (‖G v‖ ≤ R → ball v ρ ⊆ U))
    (error : η * n * (64 * (log (R / ρ) + 2) ^ 2 + 1) ≤ 1)
    {w} (hw : w ∈ U \ ball 0 1) (small : ‖G w‖ ^ n ≤ R) : F 0 ≤ F w + 3 := by
  let a := F 0 - (1 + η * n)
  rify at two_le
  choose nonneg le using mem
  have near {v : ℂ} (lt : ‖v‖ < 2) : a ≤ F v := by
    let g (u : ℂ) := v - n * u * v
    have maps : MapsTo g (ball 0 1) U := fun u hu ↦ centre <| mem_ball_zero_iff.2 <| by
      grw [norm_sub_le, norm_mul, norm_mul, Complex.norm_natCast, (mem_ball_zero_iff.1 hu).le]
      nlinarith [lt, two_le]
    have inner : (n : ℂ)⁻¹ ∈ closedBall 0 2⁻¹ := by simpa using inv_anti₀ two_pos two_le
    refine sub_le_iff_le_add.2 ?_
    calc F 0 ≤ F v + ((n : ℝ)⁻¹ + η) * F v := by
          simpa [g, Nat.ne_zero_of_lt (mod_cast two_le), add_mul, add_assoc] using
            (along g (fun _ _ ↦ by fun_prop) maps).le_mul_centre inner
      _ ≤ F v + ((n : ℝ)⁻¹ + η) * n := by
          gcongr
          exact le v
      _ = F v + (1 + η * n) := by field
  set V := U \ ball 0 1
  let β (v) := n * logb R ‖G v‖
  have one_le (v) (hv : v ∈ V) : 1 ≤ ‖G v‖ := (large v hv).1.trans' (by simpa using hv.2)
  have harmonic : HarmonicOnNhd β V := fun v hv ↦ by
    simpa [β, logb, div_eq_inv_mul] using! ((hG v hv.1).harmonicAt_log_norm
      (norm_pos_iff.1 (by linarith [one_le v hv]))).const_smul.const_smul
  have β_nonneg (v) (hv : v ∈ V) : 0 ≤ β v := by positivity [logb_nonneg one_lt (one_le v hv)]
  have β_le : β w ≤ 1 := by
    have := one_le w hw
    grw [← logb_self_eq_one one_lt, ← logb_le_logb_of_le one_lt (by positivity) small, logb_pow]
  have inside (v) (hv : v ∈ V) (lt : β v < a - F v) : infDist v Vᶜ ∈ Icc ρ R := by
    have far : 2 ≤ ‖v‖ := le_of_not_gt fun lt ↦ by linarith [near lt, β_nonneg v hv]
    have G_le : ‖G v‖ ≤ R := le_of_not_gt fun gt ↦ by
      have le_β : n * logb R R ≤ β v := by grw [gt]
      rw [logb_self_eq_one one_lt] at le_β
      linarith [near (v := 0) (by simp), le 0, nonneg v]
    have room : ball v ρ ⊆ V := subset_sdiff.2
      ⟨(large v hv).2 G_le, ball_disjoint_ball (by simpa using by linarith [hρ.2])⟩
    have origin : 0 ∈ Vᶜ := by simp [V]
    exact ⟨(le_infDist ⟨0, origin⟩).2 fun e he ↦ le_of_not_gt (he <| room <| mem_ball'.2 ·),
      by grw [infDist_le_dist_of_mem origin, dist_zero_right, (large v hv).1, G_le]⟩
  have discs : IsSubharmonicUpTo (η * n) (fun v ↦ (a - F v : ℝ)) V :=
    isSubharmonicUpTo_const_sub (fun g hg maps ↦ along g hg (maps.mono_right sdiff_subset))
      fun v ↦ by grw [le v]
  have upper (v) (hv : v ∈ V) : a - F v ≤ β v + a := by linarith [nonneg v, β_nonneg v hv]
  have maximum : a - F w ≤ β w + η * n * (64 * (log (R / ρ) + 2) ^ 2) :=
    EReal.coe_le_coe_iff.1 <| Complex.le_add_of_disc_comparison (by positivity) discs harmonic
      (bounded := mod_cast upper) hρ.1 (mod_cast inside) hw
  linarith
end IsNearlySuperharmonic
end

-- Lib.Complex.Holomorphic.Section
section
open Set Topology Filter Metric Function
variable {T E F : Type} [NormedAddCommGroup T] [NormedSpace ℂ T] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] {f : E → F} {u : T → F} {t : T} {e : E}
variable (f u t e) in
def SolvableNear : Prop := Tendsto u (𝓝 t) (map f (𝓝 e))
theorem AnalyticAt.eventually_solvableNear {v : T → E} (hv : AnalyticAt ℂ v t)
    (lifts : f ∘ v =ᶠ[𝓝 t] u) : ∀ᶠ x in 𝓝 t, SolvableNear f u x (v x) := by
  filter_upwards [hv.eventually_analyticAt, lifts.eventually_nhds] with x hv lifts
  exact (tendsto_map.comp hv.continuousAt).congr' lifts
variable [NormedAddCommGroup F] [NormedSpace ℂ F]
omit [FiniteDimensional ℂ E] in
theorem SolvableNear.eq (h : SolvableNear f u t e) (hf : AnalyticAt ℂ f e) (hu : AnalyticAt ℂ u t) :
    f e = u t :=
  tendsto_nhds_unique (h.mono_right hf.continuousAt) hu.continuousAt
variable [FiniteDimensional ℂ F]
namespace AnalyticAt
variable (hf : AnalyticAt ℂ f e) (immersion : Injective (fderiv ℂ f e))
include hf immersion
theorem exists_injOn : ∃ N ∈ 𝓝 e, InjOn f N :=
  have ⟨_, _, inverse⟩ := hf.exists_leftInverse immersion
  ⟨_, inverse, LeftInvOn.injOn fun _ ↦ id⟩
theorem exists_lift (hu : AnalyticAt ℂ u t) (eq : f e = u t)
    (solvable : ∃ᶠ p in 𝓝 (t, e), SolvableNear f u p.1 p.2) :
    ∃ v, AnalyticAt ℂ v t ∧ v t = e ∧ f ∘ v =ᶠ[𝓝 t] u := by
  obtain ⟨Ψ, hΨ, inverse : ∀ᶠ z in 𝓝 e, Ψ (f z) = z⟩ := hf.exists_leftInverse immersion
  have hv := hΨ.comp_of_eq hu eq.symm
  have through : Ψ (u t) = e := eq ▸ inverse.self_of_nhds
  have lifts : ∃ᶠ x in 𝓝 t, f ∘ Ψ ∘ u =ᶠ[𝓝 x] u := by
    refine continuousAt_fst.frequently (solvable.mp ?_)
    filter_upwards [continuousAt_snd inverse.eventually_nhds] with p inverse solvable
    have on_image : ∀ᶠ w in map f (𝓝 p.2), f (Ψ w) = w := inverse.mono fun _ ↦ congrArg f
    exact solvable on_image
  have := FiniteDimensional.completeSpace ℂ F
  exact ⟨_, hv, through,
    (hf.comp_of_eq hv through).eventuallyEq_of_frequently_eventuallyEq hu lifts⟩
end AnalyticAt
variable {Ω : Set T} (isOpen : IsOpen Ω) (hf : ∀ e, AnalyticAt ℂ f e) (hu : AnalyticOnNhd ℂ u Ω)
  {M : T → ℝ} (hM : ContinuousOn M Ω)
  (fibre : ∀ x ∈ Ω, ∀ e, f e = u x → Injective (fderiv ℂ f e) ∧ ‖e‖ ≤ M x)
include isOpen hf hu hM fibre
theorem isCoveringMapOn_solvableNear :
    IsCoveringMapOn ({p : T × E | p.1 ∈ Ω ∧ SolvableNear f u p.1 p.2}.domRestrict Prod.fst) Ω := by
  let S := {p : T × E | p.1 ∈ Ω ∧ SolvableNear f u p.1 p.2}
  let π : C(S, T) := ⟨_, continuous_subtype_val.fst⟩
  let ε : C(S, E) := ⟨_, continuous_subtype_val.snd⟩
  have mem (p : S) : π p ∈ Ω := p.prop.left
  have solves (p : S) : f (ε p) = u (π p) := p.prop.right.eq (hf _) (hu _ (mem p))
  choose immersion norm_le using fun p ↦ fibre (π p) (mem p) (ε p) (solves p)
  have injective : IsLocallyInjective π := isLocallyInjective_iff_nhds.2 fun p ↦ by
    obtain ⟨N, hN, injOn⟩ := (hf (ε p)).exists_injOn (immersion p)
    refine ⟨ε ⁻¹' N, ε.continuousAt p hN, fun a ha b hb (same_base : π a = π b) ↦ ?_⟩
    have same_image : f (ε a) = f (ε b) := by rw [solves, solves, same_base]
    exact Subtype.ext (Prod.ext same_base (injOn ha hb same_image))
  have isOpenMap : IsOpenMap π := .of_nhds_le fun p ↦ by
    obtain ⟨v, hv, through : v (π p) = ε p, lifts⟩ := (hf _).exists_lift (immersion p)
      (hu _ (mem p)) (solves p) fun never ↦ never.self_of_nhds p.prop.right
    have value : Tendsto v (𝓝 (π p)) (𝓝 (ε p)) := through ▸ hv.continuousAt
    have graph : Tendsto (fun x ↦ (x, v x)) (𝓝 (π p)) (𝓝[S] p) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_id.prodMk_nhds value,
        (isOpen.eventually_mem (mem p)).and (hv.eventually_solvableNear lifts)⟩
    rw [← map_nhds_subtype_val] at graph
    exact (le_map_of_right_inverse (mab := Prod.fst) .rfl graph).trans_eq map_map
  have proper : IsProperMap (Ω.codRestrict π mem) := by
    refine isProperMap_iff_ultrafilter_of_t2.2 ⟨by fun_prop, fun 𝒰 ⟨x, hx⟩ base ↦ ?_⟩
    replace base : Tendsto π 𝒰 (𝓝 x) := tendsto_subtype_rng.1 base
    obtain ⟨C, M_le : ∀ᶠ p in 𝒰, M (π p) ≤ C⟩ :=
      ((hM.continuousAt (isOpen.mem_nhds hx)).tendsto.comp base).isBoundedUnder_le
    have bounded : ∀ᶠ p in 𝒰, ‖ε p‖ ≤ C := M_le.mono fun p ↦ (norm_le p).trans
    obtain ⟨e, value⟩ : ∃ e, Tendsto ε 𝒰 (𝓝 e) := ⟨_, 𝒰.tendsto_limUnder_of_norm_le bounded⟩
    have eq : f e = u x := tendsto_nhds_unique
      (((hf e).continuousAt.tendsto.comp value).congr solves)
        ((hu x hx).continuousAt.tendsto.comp base)
    obtain ⟨v, hv, rfl, lifts⟩ := (hf e).exists_lift (fibre x hx e eq).1 (hu x hx) eq
      ((base.prodMk_nhds value).frequently (.of_forall (·.prop.right)))
    exact ⟨⟨(x, v x), hx, (hv.eventually_solvableNear lifts).self_of_nhds⟩,
      (tendsto_subtype_rng (f := id)).2 (base.prodMk_nhds value)⟩
  exact (injective.isLocalHomeomorph π.continuous isOpenMap).isCoveringMapOn_of_isProperMap isOpen
    mem proper
theorem AnalyticAt.exists_analyticOnNhd_lift {φ : T → E} (hφ : AnalyticAt ℂ φ t)
    (lifts : f ∘ φ =ᶠ[𝓝 t] u) (mem : t ∈ Ω) (convex : Convex ℝ Ω) :
    ∃ v, AnalyticOnNhd ℂ v Ω ∧ v t = φ t ∧ EqOn (f ∘ v) u Ω := by
  obtain ⟨τ, hτ, above : ∀ x ∈ Ω, (τ x).1.1 = x, start⟩ :=
    (isCoveringMapOn_solvableNear isOpen hf hu hM fibre).exists_continuousOn_lift convex
      continuousOn_id (mapsTo_id Ω) mem
      (y := ⟨(t, φ t), mem, (hφ.eventually_solvableNear lifts).self_of_nhds⟩) rfl
  let v (x) := (τ x).1.2
  have hv : ContinuousOn v Ω := continuous_subtype_val.snd.comp_continuousOn hτ
  have solves (x) (hx : x ∈ Ω) : f (v x) = u x := by
    simpa [above x hx] using (τ x).prop.right.eq (hf _) (hu _ (τ x).prop.left)
  refine ⟨v, fun x hx ↦ ?_, congr($start.1.2), solves⟩
  obtain ⟨Ψ, hΨ, inverse⟩ := (hf _).exists_leftInverse (fibre x hx _ (solves x hx)).1
  refine (hΨ.comp_of_eq (hu x hx) (solves x hx).symm).congr ?_
  have near := isOpen.mem_nhds hx
  filter_upwards [near, (hv.continuousAt near).eventually inverse] with y hy eq
  rwa [solves y hy] at eq
end

-- Lib.Complex.Curvature.Griffiths
section
open Filter Topology Submodule Matrix Real InnerProductSpace SeveralVariables
open scoped InnerProductSpace ComplexOrder Matrix.Norms.Frobenius
variable {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
  {A G : ℂ → Matrix n n ℂ} {κ μ : Matrix n n ℂ}
inductive IsNormalFrame (G : ℂ → Matrix n n ℂ) (κ : Matrix n n ℂ) : Prop
  | intro {k : ℂ → Matrix n n ℂ} (zero : G 0 = 1) (hk : ContinuousAt k 0) (centre : k 0 = κ)
    (gram : ∀ᶠ t in 𝓝 0, (G t)ᴴ * G t = 1 - (‖t‖ ^ 2 : ℝ) • k t)
namespace IsNormalFrame
theorem inv (hG : IsNormalFrame G κ) : IsNormalFrame (fun t ↦ (G t)⁻¹ᴴ) (-κ) := by
  obtain @⟨k, zero, hk, rfl, gram⟩ := hG
  let H (t : ℂ) := 1 - (‖t‖ ^ 2 : ℝ) • k t
  have hH : ContinuousAt H 0 := by fun_prop
  obtain ⟨unit, inverse⟩ := hH.matrix_inv (by simp [H])
  refine ⟨by simp [zero], (inverse.mul hk).neg, by simp [H], ?_⟩
  filter_upwards [gram, unit] with t gram ne
  calc _ = ((G t)ᴴ * G t)⁻¹ := by simp [Matrix.mul_inv_rev, conjTranspose_nonsing_inv]
    _ = (H t)⁻¹ * (H t + (‖t‖ ^ 2 : ℝ) • k t) := by simp [gram, H]
    _ = _ := by simp [mul_add, ne]
theorem laplacianGE_add_log_norm_sq (hG : IsNormalFrame G κ) {δ : ℂ → ℂ}
    (hδ : AnalyticAt ℂ (fun t ↦ (G t)⁻¹.det * δ t) 0) {u c} (hu : LaplacianGE u c) :
    LaplacianGE (fun t ↦ u t + ENNReal.log ‖‖δ t‖ ^ 2‖ₑ) (c - κ.trace.re) := by
  obtain @⟨l, zero, hl, centre, gram⟩ := hG.inv
  have continuous : ContinuousAt (fun t ↦ (l t).trace.re) 0 := by fun_prop
  have below : ∀ᶠ t in 𝓝 0,
      ‖((G t)⁻¹.det * δ t) ^ 2‖ ≤ exp (-(‖t‖ ^ 2 * (l t).trace.re)) * ‖δ t‖ ^ 2 := by
    filter_upwards [gram] with t gram
    set A := (G t)⁻¹
    calc _ = ‖(Aᴴᴴ * Aᴴ).det‖ * ‖δ t‖ ^ 2 := by simp [mul_pow, ← sq]
      _ ≤ exp ((Aᴴᴴ * Aᴴ).trace.re - Fintype.card n) * ‖δ t‖ ^ 2 := by
          grw [(posSemidef_conjTranspose_mul_self Aᴴ).norm_det_le_exp_trace_sub_card]
      _ = _ := by
          rw [gram]
          simp [-Complex.ofReal_pow]
  exact (hu.add_log_of_minorant (hδ.pow 2) continuous
    (by simp [conjTranspose_eq_one.1 zero, -det_nonsing_inv]) below).mono
    (by simp [centre, sub_eq_add_neg])
theorem laplacianGE_log_gramDet (hG : IsNormalFrame G κ) (hA : IsNormalFrame (fun t ↦ (A t)ᴴ) μ)
    {y : ι → ℂ → Matrix n n ℂ} (hy : ∀ b, AnalyticAt ℂ (fun t ↦ A t * y b t * G t) 0)
    (curvature : ∀ e ∈ span ℂ (Set.range (y · 0)), 0 ≤ (⟪e, μ * e + e * κ⟫_ℂ).re)
    {u} (hu : u ∈ span ℂ (Set.range (y · 0))) :
    LaplacianGE (fun t ↦ ENNReal.log ‖gramDet (y · t)‖ₑ)
      ((⟪u, μ * u + u * κ⟫_ℂ).re / ‖u‖ ^ 2) := by
  obtain @⟨k, G_zero, hk, rfl, source⟩ := hG
  obtain @⟨l, A_zero, hl, rfl, target⟩ := hA
  obtain zero | pos := (gramDet_nonneg (y · 0)).eq_or_lt
  · exact .of_eq_bot (by simp [← zero])
  obtain ⟨e, he, mem, through⟩ := exists_orthonormal_mem_span (gramDet_pos_iff.1 pos) hu
  let ζ (a t) := (A t)ᴴ * e a * (G t)ᴴ
  let r (a t) := (⟪e a, l t * e a + e a * k t - (‖t‖ ^ 2 : ℝ) • (l t * e a * k t)⟫_ℂ).re
  have continuous (a) : ContinuousAt (r a) 0 :=
    Complex.continuous_re.continuousAt.comp (continuousAt_const.inner (by fun_prop))
  have length : ∀ᶠ t in 𝓝 0, ∀ a, ‖ζ a t‖ ^ 2 = 1 - ‖t‖ ^ 2 * r a t := by
    filter_upwards [target, source] with t target source a
    calc ‖ζ a t‖ ^ 2 = (⟪e a, (A t)ᴴᴴ * (A t)ᴴ * e a * ((G t)ᴴ * G t)⟫_ℂ).re := by
          rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_mul_mul]
          simp [ζ, mul_assoc]
      _ = _ := by
          rw [source, target]
          simp [r, mul_sub, sub_mul, he.norm_eq_one, -Complex.ofReal_pow]
          ring
  let m (t : ℂ) := (of fun a b ↦ ⟪ζ a t, y b t⟫_ℂ).det
  have pairing (a b) : AnalyticAt ℂ (fun t ↦ ⟪ζ a t, y b t⟫_ℂ) 0 := by
    simp only [ζ, ← inner_mul_mul]
    exact ((innerSL ℂ (e a)).analyticAt _).comp (hy b)
  have touches : ‖m 0‖ ^ 2 = gramDet (y · 0) := by
    simpa [m, ζ, A_zero, G_zero, gramDet, gram_eq_one_iff_orthonormal.2 he] using
      norm_det_inner_sq_eq_of_mem_span mem
  have below : ∀ᶠ t in 𝓝 0, ‖m t‖ ^ 2 ≤ exp (-(‖t‖ ^ 2 * ∑ a, r a t)) * gramDet (y · t) :=
    length.mono fun t length ↦ (norm_det_inner_sq_le ..).trans_eq (by simp [length, Finset.mul_sum])
  have trace : (⟪u, l 0 * u + u * k 0⟫_ℂ).re / ‖u‖ ^ 2 ≤ ∑ a, r a 0 := by
    have terms (a) (_ : a ∈ Finset.univ) : 0 ≤ r a 0 := by
      simpa [r] using curvature _ (mem a)
    obtain rfl | ne := eq_or_ne u 0
    · simpa using Finset.sum_nonneg terms
    obtain ⟨a, eq⟩ := through ne
    grw [← Finset.single_le_sum terms (Finset.mem_univ a)]
    simp [r, eq, ← Complex.ofReal_inv, field]
  refine .mono ?_ trace
  simpa only [zero_add] using (laplacianGE_const 0).add_log_of_minorant (m := m ^ 2)
    ((analyticAt_det pairing).pow 2) (tendsto_finsetSum _ fun a _ ↦ continuous a)
    (by simpa) (by simpa)
end IsNormalFrame
end

-- New.ModP.DigitProfile.DigitWeight
section
open ModP DigitProfile FiltrationCone Finset MeasureTheory
open scoped NNReal
noncomputable section
namespace DigitHeight
def band : MeasureTheory.Profile := (MeasureTheory.Profile.ramp 2).indicator (.Ioc 2⁻¹ (3 / 2))
theorem band_apply (μ : ℝ) : (band μ : ℝ) = (Set.Ioc 2⁻¹ (3 / 2)).indicator id μ := by
  by_cases mem : μ ∈ Set.Ioc (2⁻¹ : ℝ) (3 / 2)
  · have bounds : 0 ≤ μ ∧ μ ≤ 2 := by grind
    simp [band, Profile.ramp, mem, bounds, -Set.mem_Ioc]
  · simp [band, mem, -Set.mem_Ioc]
theorem onLowDigits_band (j : ℕ) :
    onLowDigits j band = Profile.ramp 2 • window j 2⁻¹ (3 / 2) := by
  apply ModP.DigitProfile.ext
  intro i
  apply MeasureTheory.Profile.ext
  intro μ
  by_cases i < j <;> simp [band, window, Set.indicator_apply, *]
theorem integral_band_sq : ∫ μ, (band μ : ℝ) ^ 2 ∂Real.mulHaar = 1 := by
  have inside : Set.Ioc (2⁻¹ : ℝ) (3 / 2) ⊆ Set.Ioi 0 := by grind
  have value (μ) : (band μ : ℝ) ^ 2 / μ = (Set.Ioc 2⁻¹ (3 / 2)).indicator id μ := by
    simp [band_apply, Set.indicator_apply, sq, ite_div]
  simp only [Real.integral_mulHaar, value, setIntegral_indicator measurableSet_Ioc,
    Set.inter_eq_right.2 inside]
  rw [← intervalIntegral.integral_of_le (by norm_num)]
  norm_num
def DigitWeight (n : ℕ) : Submodule ℝ≥0 DigitProfile :=
  .span ℝ≥0 {onLowDigits j band | j ≤ n}
namespace DigitWeight
variable {n j : ℕ} {σ : Type}
instance : IsBotZeroClass (DigitWeight n) := ⟨fun _ => zero_le (α := DigitProfile)⟩
theorem smul_mono {s t : ℝ≥0} {a b : DigitWeight n} (le : s ≤ t) (le' : a ≤ b) :
    s • a ≤ t • b :=
  smul_le_smul' (β := DigitProfile) le le' zero_le zero_le
def low (n j : ℕ) : DigitWeight n := ⟨_, Submodule.subset_span ⟨min j n, by simp, rfl⟩⟩
theorem coe_low (hj : j ≤ n) : (low n j : DigitProfile) = onLowDigits j band :=
  congrArg (onLowDigits · band) (min_eq_left hj)
@[simp] theorem low_zero : low n 0 = 0 := by
  apply Subtype.ext
  apply ModP.DigitProfile.ext
  intro i
  apply MeasureTheory.Profile.ext
  intro μ
  simp [low]
theorem low_le_smul {t : ℝ≥0} (one_le : 1 ≤ t) : low n j ≤ t • low n n := by
  have le : low n j ≤ low n n := monotone_onLowDigits _ (by simp)
  simpa using smul_mono one_le le
abbrev rightWeight {τ : Type} (κ : τ → ℝ≥0) (α : σ ⊕ τ) : DigitWeight n :=
  Sum.elim (fun _ => 0) κ α • low n n
theorem low_le_smul_window : (low n j).1 ≤ (2 : ℝ≥0) • window j 2⁻¹ (3 / 2) :=
  calc (low n j).1 ≤ onLowDigits j band := monotone_onLowDigits _ (min_le_left ..)
    _ = Profile.ramp 2 • window j 2⁻¹ (3 / 2) := onLowDigits_band j
    _ ≤ _ := fun _ _ => mul_le_mul_left (min_le_right ..) _
theorem induction {p : DigitWeight n → Prop} (low : ∀ j ≤ n, p (low n j))
    (add : ∀ a b, p a → p b → p (a + b)) (smul : ∀ (t : ℝ≥0) a, p a → p (t • a)) (a) : p a := by
  obtain ⟨a, mem⟩ := a
  induction mem using Submodule.span_induction with
  | mem _ gen =>
    obtain ⟨j, le, rfl⟩ := gen
    simpa [DigitWeight.low, le] using low j le
  | zero => simpa only [low_zero] using! low 0 n.zero_le
  | add _ _ _ _ ha hb => exact add _ _ ha hb
  | smul t _ _ ha => exact smul t _ ha
theorem isSupportedIn (a : DigitWeight n) : a.1.IsSupportedIn (window n 2⁻¹ (3 / 2)) := by
  induction a using induction with
  | low j hj => simpa only [coe_low hj, onLowDigits_band] using isSupportedIn_smul_window hj _
  | add _ _ left right => exact left.add right
  | smul t _ h => exact h.smul t
theorem isCompactlySupported (A : σ → DigitWeight n) : IsCompactlySupported fun α => (A α).1 :=
  ⟨by norm_num, fun α => isSupportedIn (A α)⟩
theorem logInner_low (hj : j ≤ n) : logInner (low n j) (low n j) = j :=
  calc _ = ∫ μ, j * (band μ : ℝ) ^ 2 ∂Real.mulHaar := by
        simp +contextual [coe_low hj, logInner_onLowDigits, sum_congr rfl, sq, mul_left_comm]
    _ = _ := by rw [integral_const_mul, integral_band_sq, mul_one]
theorem profileInner_self_le_card_mul [Fintype σ] {A : σ → DigitWeight n} {t : ℝ≥0}
    (le : ∀ α, A α ≤ t • low n n) : profileInner (A ·) (A ·) ≤ Fintype.card σ * (n * t ^ 2) := by
  grw [profileInner_self_le_of_le_smul (isCompactlySupported fun _ => low n n) le]
  simp [profileInner, logInner_low, mul_comm (_ ^ 2), mul_assoc]
end DigitWeight
end DigitHeight
end
end

-- Lib.Padic.Ring.Completeness
section
variable {p : ℕ} {A S : Type} [CommRing A] [CommRing S] {q : A}
def tailDifference (q : A) : (ℕ → A) →ₗ[A] ℕ → A := .id - q • .funLeft A A Nat.succ
@[simp] theorem tailDifference_apply (a : ℕ → A) (n : ℕ) :
    tailDifference q a n = a n - q * a (n + 1) := rfl
theorem RingHom.tailDifference_comp (ρ : A →+* S) (a : ℕ → A) :
    tailDifference (ρ q) (ρ ∘ a) = ρ ∘ tailDifference q a := funext (by simp)
namespace IsAdicComplete
theorem tailDifference_bijective {I : Ideal A} [IsAdicComplete I A] (mem : q ∈ I) :
    Function.Bijective (tailDifference q) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun a zero ↦ ?_, fun c ↦ ?_⟩
  ·
    refine funext (IsHausdorff.eq_zero_of_mem_mul_span I fun n ↦ ?_)
    rw [show a n = q * a (n + 1) from sub_eq_zero.1 (congrFun zero n)]
    exact Ideal.mul_mem_mul mem Ideal.mem_span_range_self
  ·
    let T (a : ℕ → A) (n) := c n + q * a (n + 1)
    obtain ⟨a, fixed⟩ : ∃ a, T a = a := exists_isFixedPt I fun _ _ m near n ↦ by
      simpa [T, ← mul_sub, pow_succ'] using Ideal.mul_mem_mul mem (near (n + 1))
    exact ⟨a, funext fun n ↦ sub_eq_of_eq_add congr($fixed n).symm⟩
theorem of_tailDifference_bijective (regular : IsRegular q)
    (bijective : Function.Bijective (tailDifference q)) : IsAdicComplete (.span {q}) A := by
  refine .of_pow_dvd (fun a dvd ↦ ?_) fun a cauchy ↦ ?_
  ·
    choose b hb using dvd
    have zero : b = 0 := (injective_iff_map_eq_zero _).1 bijective.1 b <| funext fun n ↦
      (regular.pow n).left (by simp [mul_sub, ← hb, ← mul_assoc, ← pow_succ])
    simp [hb 0, zero]
  ·
    choose c hc using fun n ↦ cauchy n (n + 1) n.le_succ
    obtain ⟨s, rfl⟩ := bijective.2 c
    refine ⟨a 0 - s 0, fun n ↦ ⟨s n, ?_⟩⟩
    induction n with
    | zero => simp
    | succ n ih => linear_combination ih - hc n - q ^ n * tailDifference_apply s n
theorem span_singleton_of_mem {I : Ideal A} [IsAdicComplete I A] (regular : IsRegular q)
    (mem : q ∈ I) : IsAdicComplete (.span {q}) A :=
  of_tailDifference_bijective regular (tailDifference_bijective mem)
end IsAdicComplete
open IsAdicComplete Ideal
instance [NeZero p] {ι : Type} {A : ι → Type} [∀ i, CommRing (A i)] [∀ i, IsPadicRing p (A i)] :
    IsPadicRing p (∀ i, A i) where
  toIsAdicComplete := .of_tailDifference_bijective (.natCast p) <| ((Equiv.piComm _).bijective.comp
    (.piMap fun i ↦ tailDifference_bijective (mem_span_singleton_self (p : A i)))).comp
      (Equiv.piComm _).bijective
instance [NeZero p] {σ : Type} [Finite σ] [IsPadicRing p A] : IsPadicRing p (MvPowerSeries σ A) :=
  have : IsAddTorsionFree (MvPowerSeries σ A) := inferInstanceAs (IsAddTorsionFree ((σ →₀ ℕ) → A))
  { toIsAdicComplete := span_singleton_of_mem
      (I := (span {(p : A)}).comap MvPowerSeries.constantCoeff) (.natCast p) (by simp) }
instance [NeZero p] [IsPadicRing p A] : IsPadicRing p (PowerSeries A) :=
  inferInstanceAs (IsPadicRing p (MvPowerSeries Unit A))
theorem AddMonoidHom.mem_range_of_eq_add_mul [IsPadicRing p A] [IsPadicRing p S] (f : A →+ S)
    {P : S → Prop} (step : ∀ y, P y → ∃ x z, P z ∧ y = f x + p * z) {y : S} (mem : P y) :
    ∃ x, f x = y := by
  choose! x z hz eq using step
  have mem (n : ℕ) : P (z^[n] y) := Function.Iterate.rec P mem hz n
  obtain ⟨s, hs⟩ :=
    (tailDifference_bijective (mem_span_singleton_self (p : A))).2 fun n ↦ x (z^[n] y)
  have same : f ∘ s = (z^[·] y) :=
    (tailDifference_bijective (mem_span_singleton_self (p : S))).1 <| funext fun n ↦
    calc f (s n) - p * f (s (n + 1)) = f (tailDifference (p : A) s n) := by simp [← nsmul_eq_mul]
      _ = z^[n] y - p * z^[n + 1] y := by
        rw [hs, Function.iterate_succ_apply', eq_sub_iff_add_eq, ← eq _ (mem n)]
  exact ⟨s 0, congr($same 0)⟩
variable (p) in
theorem AddMonoidHom.exists_eq_add_mul [IsPadicRing p A] (L : A →+ A) (y : A) :
    ∃ x, x = y + p * L x := by
  let f := .id A - p • L
  have step (z) : z = f z + p * L z := by simp [f]
  obtain ⟨x, rfl⟩ : ∃ x, f x = y := f.mem_range_of_eq_add_mul (p := p) (P := fun _ ↦ True)
    (fun z _ ↦ ⟨z, L z, trivial, step z⟩) trivial
  exact ⟨x, step x⟩
theorem IsRegular.isAdicComplete_quotient [IsAdicComplete (.span {q}) A] (regular : IsRegular q)
    {f : A} (cancel : ∀ a, q ∣ f * a → q ∣ a) {ρ : A →+* S}
    (onto : Function.Surjective ρ) (ker : ∀ a, ρ a = 0 ↔ f ∣ a) :
    IsRegular (ρ q) ∧ IsAdicComplete (.span {ρ q}) S := by
  have swap (a) : f ∣ q * a → f ∣ a := by
    rintro ⟨b, hb⟩
    obtain ⟨c, rfl⟩ := cancel b ⟨a, hb.symm⟩
    exact ⟨c, regular.left (hb.trans (mul_left_comm ..))⟩
  have regular' : IsRegular (ρ q) := by
    rw [← isLeftRegular_iff_isRegular, isLeftRegular_iff_right_eq_zero_of_mul, onto.forall]
    simpa only [← map_mul, ker] using swap
  obtain ⟨injective, surjective⟩ := tailDifference_bijective (mem_span_singleton_self q)
  refine ⟨regular', .of_tailDifference_bijective regular' ⟨?_, ?_⟩⟩
  ·
    refine (injective_iff_map_eq_zero _).2 (onto.comp_left.forall.2 fun a zero ↦ ?_)
    rw [ρ.tailDifference_comp] at zero
    choose b eq using fun n ↦ (ker _).1 (congrFun zero n)
    obtain ⟨c, rfl⟩ := surjective b
    obtain rfl : a = f • c := injective (by rw [map_smul]; exact funext eq)
    exact funext fun n ↦ (ker _).2 (dvd_mul_right f (c n))
  · exact onto.comp_left.forall.2 <| surjective.forall.2 fun a ↦ ⟨ρ ∘ a, ρ.tailDifference_comp a⟩
theorem IsAdicComplete.of_reduction [NeZero p] [IsPadicRing p A] {ρ : A →+* S}
    (onto : Function.Surjective ρ) (ker : ∀ a, ρ a = 0 ↔ ↑p ∣ a) (regular : IsRegular q)
    [IsAdicComplete (.span {ρ q}) S] : IsAdicComplete (.span {q}) A := by
  let D := (tailDifference q).toAddMonoidHom
  obtain ⟨injective, surjective⟩ := tailDifference_bijective (mem_span_singleton_self (ρ q))
  have dvd_iff {a : ℕ → A} : ↑p ∣ a ↔ ρ ∘ a = 0 := by simp [pi_dvd_iff, funext_iff, ker]
  have reflects (a) (dvd : ↑p ∣ D a) : ↑p ∣ a :=
    dvd_iff.2 (injective (by rw [ρ.tailDifference_comp, map_zero]; exact dvd_iff.1 dvd))
  have injective' : Function.Injective D := IsHausdorff.injective_of_dvd_apply
    (by simpa only [nsmul_eq_mul] using map_nsmul D p) (.natCast p) reflects
  have surjective' (c) : ∃ a, D a = c := by
    refine D.mem_range_of_eq_add_mul (p := p) (P := fun _ ↦ True) (fun c _ ↦ ?_) trivial
    obtain ⟨a, ha⟩ := onto.comp_left.exists.1 (surjective (ρ ∘ c))
    obtain ⟨z, hz⟩ : ↑p ∣ c - D a := by
      rw [dvd_iff, map_comp_sub, ← ha, ρ.tailDifference_comp]
      exact sub_self _
    exact ⟨a, z, trivial, eq_add_of_sub_eq' hz⟩
  exact .of_tailDifference_bijective regular ⟨injective', surjective'⟩
end

-- Lib.PowerSeries.Jets
section
open Module
theorem Submodule.codisjoint_pow_add {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {V : Submodule R A} {W : Set A} (one : 1 ∈ V) (subset : W ⊆ V) {N : ℕ}
    (spans : Codisjoint (V ^ N) ((Ideal.span W).restrictScalars R)) (l : ℕ) :
    Codisjoint (V ^ (N + l)) ((Ideal.span W ^ l).restrictScalars R) := by
  induction l with
  | zero => simp
  | succ l ih =>
    set I := Ideal.span W
    have ideal_le := calc I.restrictScalars R
      _ = (V ^ (N + l) ⊔ (I ^ l).restrictScalars R) * span R W := by
        rw [ih.eq_top, mul_def]
        exact ((span_smul_of_span_eq_top (by simp) _).trans
          (congrArg _ (span_span_of_tower R A W))).symm
      _ ≤ V ^ (N + l) * V ⊔ (I ^ l).restrictScalars R * I.restrictScalars R := by
        rw [sup_mul]
        gcongr
        · exact span_le.2 subset
        · exact span_le_restrictScalars ..
      _ = V ^ (N + (l + 1)) ⊔ (I ^ (l + 1)).restrictScalars R := by simp [pow_add, mul_assoc]
    have pow_le : V ^ N ≤ V ^ (N + (l + 1)) := pow_le_pow_right' (one_le.2 one) le_self_add
    grw [codisjoint_iff_le_sup, spans.top_le, ideal_le, pow_le, ← sup_assoc, sup_idem]
namespace MvPowerSeries
variable {σ C : Type*} [Field C] {μ : ℕ} {V : Submodule C (MvPowerSeries σ C)}
theorem exists_valuation_le_exp_neg_iff_mem_pow (σ C : Type*) [Finite σ] [CommRing C] [IsDomain C] :
    ∃ w : Valuation (MvPowerSeries σ C) NNReal, w.supp = ⊥ ∧
      ∀ s (m : ℕ), w s ≤ Real.exp (-m) ↔ s ∈ idealOfVars σ C ^ m := by
  let e (a : ℕ∞) : NNReal := if a = ⊤ then 0 else (Real.exp (-a.toNat)).toNNReal
  have le_iff (a : ℕ∞) (m : ℕ) : e a ≤ Real.exp (-m) ↔ m ≤ a := by
    cases a <;> simp [e, Real.exp_nonneg]
  have anti {a b : ℕ∞} (le : a ≤ b) : e b ≤ e a := by
    cases a <;> cases b <;> simp_all [e, Real.exp_nonneg]
  have map_add (a b : ℕ∞) : e (a + b) = e a * e b := by
    cases a <;> cases b <;>
      simp [e, ENat.toNat_add, Real.exp_add, Real.toNNReal_mul, Real.exp_nonneg, mul_comm]
  let w : Valuation (MvPowerSeries σ C) NNReal :=
    { toFun s := e s.order
      map_zero' := by simp [e]
      map_one' := by simp [e, order, weightedOrder_one]
      map_mul' s t := by rw [order_mul, map_add]
      map_add_le_max' s t := le_max_iff.2 ((min_le_iff.1 min_order_le_add).imp anti anti) }
  have support : w.supp = ⊥ := Ideal.ext fun s ↦
    show e s.order = 0 ↔ s = 0 by simp [e, (Real.exp_pos _).not_ge]
  exact ⟨w, support, fun s m ↦ (le_iff s.order m).trans mem_idealOfVars_pow_iff_le_order.symm⟩
noncomputable def baseIdeal (V : Submodule C (MvPowerSeries σ C)) (μ : ℕ) :
    Ideal (MvPowerSeries σ C) :=
  .span (V ∩ ↑(idealOfVars σ C ^ μ))
structure IsIsolatedOrigin (V : Submodule C (MvPowerSeries σ C)) (μ : ℕ) : Prop where
  one_mem : 1 ∈ V
  X_mem (i) : X i ∈ V
  mem_radical (i) : X i ∈ (baseIdeal V μ).radical
theorem IsIsolatedOrigin.exists_codisjoint_pow [Finite σ] (isolated : IsIsolatedOrigin V μ) :
    ∃ N : ℕ, ∀ l : ℕ,
      Codisjoint (V ^ (N + l)) ((idealOfVars σ C ^ (l * μ)).restrictScalars C) := by
  let 𝔪 : Ideal (MvPowerSeries σ C) := .span (.range X)
  obtain ⟨N, pow_le⟩ : ∃ N : ℕ, 𝔪 ^ N ≤ baseIdeal V μ :=
    Ideal.exists_pow_le_of_le_radical_of_fg
      (Ideal.span_le.2 (Set.range_subset_iff.2 isolated.mem_radical)) (IsNoetherian.noetherian _)
  have constants : Codisjoint (V ^ 0) (𝔪.restrictScalars C) := by
    refine codisjoint_iff.2 (Submodule.eq_top_iff'.2 fun f ↦ ?_)
    have vanishes : f - constantCoeff f • 1 ∈ 𝔪 :=
      idealOfVars_le_iff.2 (fun i ↦ Ideal.subset_span (Set.mem_range_self i)) (by simp)
    exact Submodule.mem_sup.2 ⟨_, Submodule.smul_mem _ _ (by simp), _, vanishes, add_sub_cancel ..⟩
  have base : Codisjoint (V ^ N) ((baseIdeal V μ).restrictScalars C) := by
    simpa using (Submodule.codisjoint_pow_add isolated.one_mem
      (Set.range_subset_iff.2 isolated.X_mem) constants N).mono_right
      (Submodule.restrictScalars_mono _ pow_le)
  refine ⟨N, fun l ↦
    (Submodule.codisjoint_pow_add isolated.one_mem Set.inter_subset_left base l).mono_right ?_⟩
  rw [pow_mul']
  exact Ideal.pow_right_mono (Ideal.span_le.2 Set.inter_subset_right) l
theorem IsIsolatedOrigin.map [Finite σ] {C' : Type*} [Field C']
    {V' : Submodule C' (MvPowerSeries σ C')} (isolated : IsIsolatedOrigin V μ) (φ : C →+* C')
    (maps : ∀ s ∈ V, map φ s ∈ V') : IsIsolatedOrigin V' μ := by
  have ideal : baseIdeal V μ ≤ (baseIdeal V' μ).comap (MvPowerSeries.map φ) :=
    Ideal.span_le.2 fun s ⟨mem, order⟩ ↦
      Ideal.subset_span ⟨maps s mem, by simp_all [mem_idealOfVars_pow_iff]⟩
  refine ⟨by simpa using maps _ isolated.one_mem, fun i ↦ by simpa using maps _ (isolated.X_mem i),
    fun i ↦ ?_⟩
  simpa [← Ideal.comap_radical] using Ideal.radical_mono ideal (isolated.mem_radical i)
variable (σ C μ) [Fintype σ]
theorem finrank_quotient_idealOfVars_pow :
    finrank C (_ ⧸ (idealOfVars σ C ^ (μ + 1)).restrictScalars C) =
      (μ + Fintype.card σ).choose (Fintype.card σ) := by
  let T := truncTotal (σ := σ) (R := C) (μ + 1)
  have ker : T.ker = (idealOfVars σ C ^ (μ + 1)).restrictScalars C := by
    ext
    simp [T, mem_idealOfVars_pow_iff, MvPolynomial.ext_iff, coeff_truncTotal_eq_ite]
  have range : T.range = MvPolynomial.restrictTotalDegree σ C μ := by
    ext P
    rw [MvPolynomial.mem_restrictTotalDegree, ← Nat.lt_add_one_iff]
    exact ⟨fun ⟨f, eq⟩ ↦ eq ▸ totalDegree_truncTotal_lt f μ.add_one_ne_zero,
      fun lt ↦ ⟨P, (truncTotal_coe_eq_self_iff P μ.add_one_ne_zero).2 lt⟩⟩
  rw [← ker, T.quotKerEquivRange.finrank_eq, range, MvPolynomial.finrank_restrictTotalDegree]
instance : Module.Finite C (_ ⧸ (idealOfVars σ C ^ μ).restrictScalars C) :=
  Submodule.CoFG.of_le (S := (idealOfVars σ C ^ (μ + 1)).restrictScalars C)
    (Ideal.pow_le_pow_right μ.le_succ)
    (finite_of_finrank_pos (by simp [finrank_quotient_idealOfVars_pow, Nat.choose_pos]))
end MvPowerSeries
end

-- Lib.Valuation.Derivation.LogDual
section
section
namespace FunctionField
end FunctionField
open FunctionField
variable {k K : Type*} [Field k] [Field K] [Algebra k K]
theorem Valuation.logDeriv_le_iff {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {D : Derivation k K K} {a : K} {γ : Γ} :
    v (D a / a) ≤ γ ↔ v (D a) ≤ γ * v a := by
  obtain rfl | ha := eq_or_ne a 0
  · simp
  · rw [map_div₀, div_le_iff₀ (v.pos_iff.2 ha)]
theorem ValuationSubring.logDeriv_mem_iff {O : ValuationSubring K}
    {D : Derivation k K K} {a : K} :
    D a / a ∈ O ↔ O.valuation (D a) ≤ O.valuation a := by
  rw [← O.valuation_le_one_iff, Valuation.logDeriv_le_iff, one_mul]
theorem Derivation.div_self_mul_self (δ : Derivation k K K) (a : K) : δ a / a * a = δ a :=
  div_mul_cancel_of_imp fun zero => by simp [zero]
section LocalAt
variable {R : Type*} [CommRing R] [Algebra R K] {A B : Subalgebra R K} {O : ValuationSubring K}
theorem FunctionField.derivation_mem_of_localAt_eq (eq : (localAt A O : Set K) = O) {D : Derivation k K K}
    (hD : ∀ a ∈ A, D a ∈ O) {a : K} (ha : a ∈ O) : D a ∈ O :=
  have : Algebra.FormallyUnramified A (localAt A O) := .of_isLocalization (valueOneSubmonoid A O)
  D.map_mem_of_formallyUnramified A (localAt A O).val.toRingHom
    (fun b _ ↦ O.mul_mem _ _ (eq.le b.2)) (fun a ↦ hD a a.2) ⟨a, eq.ge ha⟩
theorem FunctionField.exists_subset_adjoin_and_mapsTo {S : Finset K} {L : Subalgebra k K}
    (eq : localAt (Algebra.adjoin k S) O = L) {κ : Type*} [Finite κ] {D : κ → Derivation k K K}
    (preserves : ∀ i, Set.MapsTo (D i) L L) {F : Set K} (hF : F.Finite) (subset : F ⊆ L) :
    ∃ y : Finset K, (y : Set K) ⊆ L ∧ F ⊆ Algebra.adjoin k (y : Set K) ∧
      ∀ i, Set.MapsTo (D i) (Algebra.adjoin k (y : Set K)) (Algebra.adjoin k (y : Set K)) := by
  classical
  subst eq
  obtain ⟨u, hu, unit, clears⟩ :=
    exists_forall_mul_mem (hF.union (Set.image2 (D ·) .univ S).toFinite) <| Set.union_subset subset
      (Set.image2_subset_iff.2 fun i _ _ hs ↦ preserves i (subset_localAt_adjoin hs))
  use insert u⁻¹ S
  rw [Finset.coe_insert]
  set B := Algebra.adjoin k (insert u⁻¹ S : Set K)
  have inverse : u⁻¹ ∈ B := Algebra.subset_adjoin (by simp)
  have le : Algebra.adjoin k S ≤ B := Algebra.adjoin_mono (by simp)
  have fraction {t} (ht : u * t ∈ Algebra.adjoin k S) : t ∈ B := by
    simpa [O.ne_zero_of_valuation_eq_one unit] using mul_mem inverse (le ht)
  have generator (i) (s) (hs : s ∈ S) : D i s ∈ B :=
    fraction (clears _ (.inr (Set.mem_image2_of_mem trivial hs)))
  refine ⟨Set.insert_subset (inv_mem_localAt hu unit) subset_localAt_adjoin,
    fun t ht ↦ fraction (clears t (.inl ht)), fun i t ↦ (D i).apply_mem_of_mem_adjoin
      Algebra.subset_adjoin (Set.forall_mem_insert.2 ⟨?_, generator i⟩)⟩
  rw [(D i).leibniz_inv]
  exact mul_mem (neg_mem (pow_mem inverse 2))
    ((D i).apply_mem_of_mem_adjoin (Algebra.adjoin_le_iff.1 le) (generator i) hu)
open KaehlerDifferential
variable {κ : Type*}
theorem FunctionField.span_range_D_localAt {u : κ → A}
    (span : Submodule.span A (.range fun i ↦ D R A (u i)) = ⊤) :
    Submodule.span (localAt A O) (.range fun i ↦ D R _ (algebraMap A (localAt A O) (u i))) = ⊤ := by
  simpa [← Set.range_comp, Function.comp_def] using span_eq_top_of_isLocalizedModule
    (localAt A O) (valueOneSubmonoid A O) (map R R A (localAt A O)) span
theorem FunctionField.span_range_eq_top_of_eq_localAt {y : κ → B}
    (eq : B = localAt (Algebra.adjoin R (.range (B.val ∘ y))) O) :
    Submodule.span B (.range fun i ↦ D R B (y i)) = ⊤ := by
  generalize hA : Algebra.adjoin R (.range (B.val ∘ y)) = A at eq
  subst eq
  let u (i) : A := ⟨y i, hA.le (Algebra.subset_adjoin ⟨i, rfl⟩)⟩
  have span : Submodule.span A (.range fun i ↦ D R A (u i)) = ⊤ := by
    refine eq_top_of_eq_adjoin hA.symm ?_
    rintro ⟨_, _⟩ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨i, rfl⟩
  exact span_range_D_localAt (u := u) span
end LocalAt
variable {ι : Type*} {z : ι → K}
variable (k) in
noncomputable def FunctionField.logPartials (z : ι → K) (i : ι) : Derivation k K K :=
  z i • partials k z i
variable [CharZero k]
theorem AlgebraicIndependent.logPartials_apply [DecidableEq ι]
    (hz : AlgebraicIndependent k z) (i j : ι) :
    logPartials k z i (z j) = if i = j then z j else 0 := by
  simp +contextual [logPartials, hz.partials_apply]
section
variable (hz : IsTranscendenceBasis k z)
include hz
theorem IsTranscendenceBasis.logPartials_algHom [Fintype ι] {L : Type*} [Field L]
    [Algebra k L] (j : K →ₐ[k] L) (i : ι) (a : K) :
    logPartials k (j ∘ z) i (j a) = j (logPartials k z i a) := by
  simp [logPartials, hz.partials_algHom (hz.1.map' j.injective)]
theorem IsTranscendenceBasis.logPartials_div_self_mem {S : Type*} [SetLike S K]
    [SubringClass S K] (O : S) (i j : ι) : logPartials k z i (z j) / z j ∈ O := by
  classical
  simp [hz.1.logPartials_apply, hz.1.ne_zero, ite_div, ite_mem]
variable [Fintype ι]
theorem IsTranscendenceBasis.jacobianMatrix_eq_mul {σ κ : Type*}
    (D : κ → Derivation k K K) (y : σ → K) : Derivation.jacobian D y =
      Derivation.jacobian (logPartials k z) y * Matrix.of fun l j ↦ D j (z l) / z l := by
  ext i j
  simpa [Matrix.mul_apply, logPartials, mul_comm, mul_div_cancel₀, ← mul_assoc, hz.1.ne_zero] using
    hz.apply_eq_sum_smul (D j) (y i)
variable [DecidableEq ι]
theorem IsTranscendenceBasis.jacobian_eq_mul_logJacobian (D : ι → Derivation k K K)
    (y : ι → K) : jacobian D y = jacobian (logPartials k z) y * logJacobian D z :=
  (congrArg Matrix.det (hz.jacobianMatrix_eq_mul D y)).trans (Matrix.det_mul ..)
theorem IsTranscendenceBasis.div_logJacobian_pow {u : ι → K}
    (hu : IsTranscendenceBasis k u) (f : K) (m : ℕ) :
    f / logJacobian (partials k z) u ^ m = f * jacobian (logPartials k u) z ^ m := by
  have inverse : jacobian (logPartials k u) z * logJacobian (partials k z) u = 1 :=
    (hu.jacobian_eq_mul_logJacobian _ z).symm.trans hz.jacobian_self
  rw [eq_inv_of_mul_eq_one_left inverse, inv_pow, div_eq_mul_inv]
theorem IsTranscendenceBasis.valuation_le_logJacobian_pow_iff {u : ι → K}
    (hu : IsTranscendenceBasis k u) (O : ValuationSubring K) {f : K} {m : ℕ} :
    O.valuation f ≤ O.valuation (logJacobian (partials k z) u ^ m) ↔
      f * jacobian (logPartials k u) z ^ m ∈ O := by
  have ne := hz.logJacobian_ne_zero_of_isTranscendenceBasis hu
  rw [O.valuation_le_iff_div_mem (pow_ne_zero m ne), hz.div_logJacobian_pow hu]
end
variable [Fintype ι]
section
variable {σ : Type*} [Fintype σ] [DecidableEq σ] {τ : σ → K}
open Matrix in
theorem IsTranscendenceBasis.jacobian_eq_sum_logPartials (hz : IsTranscendenceBasis k z)
    (D : σ → Derivation k K K) (τ : σ → K) : jacobian D τ =
      ∑ l : σ → ι, (∏ i, D i (z (l i)) / z (l i)) * jacobian (logPartials k z ∘ l) τ :=
  (congrArg det (hz.jacobianMatrix_eq_mul D τ)).trans (det_mul_eq_sum ..)
theorem IsTranscendenceBasis.exists_jacobian_ne_zero (hz : IsTranscendenceBasis k z)
    (hτ : AlgebraicIndependent k τ) : ∃ j : σ → ι, jacobian (logPartials k z ∘ j) τ ≠ 0 := by
  by_contra! zero
  simpa [zero, jacobian_eq_one hτ.partials_apply] using
    hz.jacobian_eq_sum_logPartials (partials k τ) τ
end
theorem IsTranscendenceBasis.exists_forall_logPartials_div_mem
    (basis : IsTranscendenceBasis k z) {T : Set K} (finite : T.Finite)
    (hz : ∀ E : Derivation k K K, (∀ t ∈ T, E t = 0) → ∀ i, E (z i) = 0) (O : ValuationSubring K) :
    ∃ u : ι → K, (∀ i, u i ∈ T) ∧ IsTranscendenceBasis k u ∧
      ∀ i, ∀ t ∈ T, logPartials k u i t / t ∈ O := by
  classical
  have := finite.to_subtype
  have detect (E : Derivation k K K) (kills : ∀ t : T, E t / t = 0) : E = 0 :=
    derivation_ext basis <| hz E fun t ht ↦ by
      rw [← E.div_self_mul_self, kills ⟨t, ht⟩, zero_mul]
  obtain ⟨u, hu, mem⟩ := basis.exists_comp_forall_apply_div_mem O _ _ detect
  exact ⟨_, fun i ↦ (u i).2, hu, fun i t ht ↦ mem i ⟨t, ht⟩⟩
end
end

-- Lib.Valuation.Derivation.Modulo
section
open Set
namespace FunctionField
variable {L B : Type*} [Field L] [Field B] {W : Set L} {φ : L →+* B} {A : AddSubgroup B}
  {δ : L → B}
variable (W φ A δ) in
structure IsDerivationMod : Prop where
  mul_mem : ∀ r ∈ W, ∀ x ∈ A, φ r * x ∈ A
  sub_mem : ∀ a ∈ W, ∀ b ∈ W, δ (a + b) - (δ a + δ b) ∈ A
  leibniz (a b : L) : δ (a * b) = φ a * δ b + φ b * δ a
theorem isDerivationMod {R : Type*} [CommRing R] [Algebra R L] {W : ValuationSubring L}
    (D : Derivation R L L) :
    IsDerivationMod W (.id L) W.toAddSubgroup D :=
  ⟨fun _ hr _ ↦ W.mul_mem _ _ hr, by simp, D.leibniz⟩
namespace IsDerivationMod
variable (h : IsDerivationMod W φ A δ)
include h
def log : Lˣ →* Multiplicative B := .mk' (fun a ↦ .ofAdd (δ a / φ a)) fun a b ↦
  congrArg Multiplicative.ofAdd (by simp [h.leibniz, field, add_comm])
theorem div_mem_of_inv_mem {a : L} (inv_mem : a⁻¹ ∈ W) (mem : δ a ∈ A) : δ a / φ a ∈ A := by
  simpa [div_eq_inv_mul] using h.mul_mem _ inv_mem _ mem
theorem apply_rat_mem (g : ℚ →+* L) (inside : ∀ q, g q ∈ W) (q : ℚ) : δ (g q) ∈ A := by
  let := (φ.comp g).toAlgebra
  let A' : Submodule ℚ B := { A with smul_mem' a := h.mul_mem _ (inside a) _ }
  let d : ℚ →+ B ⧸ A' := .mk' (fun a ↦ A'.mkQ (δ (g a))) fun a b ↦
    (Submodule.Quotient.eq _).2 (map_add g a b ▸ h.sub_mem _ (inside a) _ (inside b))
  have one : δ 1 = 0 := by simpa using h.leibniz 1 1
  have linear : d (q • 1) = q • d 1 := map_rat_smul d q 1
  exact (Submodule.Quotient.mk_eq_zero A').1 (by simpa [d, one] using linear)
theorem apply_mem_of_span_eq_top {R S ι : Type} [CommRing R] [CommRing S] [Algebra R S] {t : ι → S}
    (span : Submodule.span S (range fun i ↦ KaehlerDifferential.D R S (t i)) = ⊤) (g : S →+* L)
    (inside : ∀ a, g a ∈ W) (constants : ∀ c, δ (g (algebraMap R S c)) ∈ A)
    (coordinates : ∀ i, δ (g (t i)) ∈ A)
    (a : S) : δ (g a) ∈ A :=
  KaehlerDifferential.apply_mem_of_leibniz (δ := δ ∘ g) span (φ.comp g)
    (stable := fun b ↦ h.mul_mem _ (inside b))
    (add := fun a b ↦ by simpa using h.sub_mem _ (inside a) _ (inside b))
    (leibniz := by simp [h.leibniz]) constants coordinates a
theorem apply_mem_of_isTranscendenceBasis {F ι : Type} [Field F] [CharZero F] {t : ι → F}
    (ht : IsTranscendenceBasis ℚ t) (g : F →+* L) (inside : ∀ a, g a ∈ W)
    (mem : ∀ i, δ (g (t i)) ∈ A) : ∀ a, δ (g a) ∈ A :=
  h.apply_mem_of_span_eq_top ht.span_range_kaehlerDifferential_eq_top g inside
    (h.apply_rat_mem (g.comp (algebraMap ℚ F)) fun _ ↦ inside _) mem
end IsDerivationMod
end FunctionField
end

-- Lib.CommAlg.Submodule.DegreeFiltration
section
section
namespace Cartier
end Cartier
open Cartier
open Module Set Submodule
variable {κ L : Type} [Field κ] [CommRing L] [Algebra κ L]
variable (κ) in
def Cartier.affineForms (x : Set L) : Submodule κ L := span κ (insert 1 x)
variable {x y : Set L} {a b : L} {m n k : ℕ}
theorem Cartier.one_mem_affineForms : 1 ∈ affineForms κ x :=
  subset_span (mem_insert _ _)
theorem Cartier.mem_affineForms (ha : a ∈ x) : a ∈ affineForms κ x :=
  subset_span (mem_insert_of_mem _ ha)
theorem Cartier.affineForms_pow_mono (subset : x ⊆ y) (le : m ≤ n) :
    affineForms κ x ^ m ≤ affineForms κ y ^ n :=
  pow_le_pow (span_mono (insert_subset_insert subset)) (one_le.2 one_mem_affineForms) le
theorem Cartier.mul_mem_affineForms_pow (ha : a ∈ affineForms κ x ^ m) (hb : b ∈ affineForms κ x ^ n)
    (le : m + n ≤ k) : a * b ∈ affineForms κ x ^ k :=
  affineForms_pow_mono subset_rfl le (pow_add (affineForms κ x) m n ▸ mul_mem_mul ha hb)
theorem Cartier.pow_mem_affineForms_pow (ha : a ∈ x) (n : ℕ) : a ^ n ∈ affineForms κ x ^ n :=
  pow_mem_pow _ (mem_affineForms ha) n
theorem Cartier.prod_pow_mem_affineForms_pow {ι : Type} {I : Finset ι} {z : ι → L} {d : ι → ℕ}
    (hz : ∀ i, z i ∈ x) (le : ∑ i ∈ I, d i ≤ n) :
    ∏ i ∈ I, z i ^ d i ∈ affineForms κ x ^ n :=
  affineForms_pow_mono subset_rfl le <|
    SetLike.prod_mem_graded (affineForms κ x ^ ·) d _ fun i _ ↦ pow_mem_affineForms_pow (hz i) _
theorem Cartier.prod_pow_mem_affineForms_pow_card_mul {ι : Type} [Fintype ι] {z : ι → L} {d : ι → ℕ}
    (hz : ∀ i, z i ∈ x) (le : ∀ i, d i ≤ n) :
    ∏ i, z i ^ d i ∈ affineForms κ x ^ (Fintype.card ι * n) :=
  prod_pow_mem_affineForms_pow hz (Finset.sum_le_card_nsmul _ _ n fun i _ ↦ le i)
open MvPolynomial in
theorem Cartier.affineForms_pow_range_eq_map {ι : Type} (z : ι → L) (n : ℕ) :
    affineForms κ (range z) ^ n = (restrictTotalDegree ι κ n).map (aeval z).toLinearMap := by
  have factors : aeval (Option.elim · 1 z) = (aeval (R := κ) z).comp dehomogenize :=
    AlgHom.ext fun F ↦ (aeval_dehomogenize (x := (Option.elim · 1 z)) rfl F).symm
  rw [affineForms, ← Option.range_elim, ← map_homogeneousSubmodule_aeval, factors,
    AlgHom.comp_toLinearMap, map_comp, map_dehomogenize_homogeneousSubmodule]
theorem Cartier.mem_affineForms_pow_range_iff_exists_aeval {ι : Type} {z : ι → L} :
    a ∈ affineForms κ (range z) ^ n ↔
      ∃ P : MvPolynomial ι κ, P.totalDegree ≤ n ∧ P.aeval z = a := by
  simp [affineForms_pow_range_eq_map, MvPolynomial.mem_restrictTotalDegree]
theorem Submodule.rank_mul_le (V W : Submodule κ L) :
    Module.rank κ ↥(V * W) ≤ Module.rank κ V * Module.rank κ W := by
  rw [← mulMap_range, ← rank_tensorProduct']
  exact rank_range_le _
open MvPolynomial in
theorem Cartier.rank_affineForms_pow_le {ι : Type} [Fintype ι] (z : ι → L) (m : ℕ) :
    Module.rank κ ↥(affineForms κ (range z) ^ m) ≤ ((m + 1) ^ Fintype.card ι : ℕ) := by
  grw [affineForms_pow_range_eq_map, rank_map_le, ← finrank_eq_rank,
    finrank_restrictTotalDegree_le]
theorem Cartier.rank_affineForms_range_pow_le {S : Type} [AddCommGroup S] [Module κ S]
    [FiniteDimensional κ S] (T : S →ₗ[κ] L) (m : ℕ) :
    Module.rank κ ↥(affineForms κ (range T) ^ m) ≤ ((m + 1) ^ finrank κ S : ℕ) := by
  have basis : affineForms κ (range T) = affineForms κ (range (T ∘ finBasis κ S)) := by
    simp [affineForms, span_insert, range_comp, ← LinearMap.coe_range]
  grw [basis, rank_affineForms_pow_le, Fintype.card_fin]
theorem Cartier.eventually_mem_affineForms_pow (ha : a ∈ Algebra.adjoin κ x) :
    ∀ᶠ n : ℕ in Filter.atTop, a ∈ affineForms κ x ^ n := by
  obtain ⟨P, rfl⟩ := (Algebra.adjoin_eq_range κ x).le ha
  filter_upwards [Filter.eventually_ge_atTop P.totalDegree] with n le
  simpa using (mem_affineForms_pow_range_iff_exists_aeval (z := Subtype.val)).2 ⟨P, le, rfl⟩
end
end
