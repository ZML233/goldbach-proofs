import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M028

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- Lib.Complex.Plurisubharmonic.BernsteinWalsh
section
open Filter Metric MvPolynomial Real Set Topology SeveralVariables
namespace RiemannDomain
variable {σ : Type} [Fintype σ] {q : UniversalCover σ} {w : q.Y → EReal} {ξ : σ → ℂ} {C M δ r : ℝ}
theorem Plurisubharmonic.bernstein_walsh (hw : q.Plurisubharmonic w) (hδ : 0 ≤ δ)
    (growth : ∀ x, w x ≤ (C + δ * log (1 + ‖q x‖) : ℝ)) (hr : 0 < r)
    (near : ∀ x, q x ∈ ball ξ r → w x ≤ M) (y) :
    w y ≤ (M + δ * log (max 1 (‖q y - ξ‖ / r)) : ℝ) := by
  set η := q y
  set ρ := max 1 (‖η - ξ‖ / r)
  have limit : ContinuousAt (fun R ↦ ((M + δ * log R : ℝ) : EReal)) ρ :=
    continuous_coe_real_ereal.continuousAt.comp (by fun_prop (disch := positivity))
  refine ge_of_tendsto (x := 𝓝[>] ρ) limit.continuousWithinAt
    (eventually_nhdsWithin_of_forall fun R (lt : ρ < R) ↦ ?_)
  let Δ := q.discr
  let γ (t : ℂ) := ξ + t⁻¹ • (η - ξ)
  let u (t) := ⨆ x : {x // q x = γ t}, w x + (δ * log ‖t‖ : ℝ)
  let E := insert 0 {t | eval (γ t) Δ = 0}
  have off : eval η Δ ≠ 0 := q.eval_discr_ne_zero y
  have line : onLine ξ (η - ξ) Δ ≠ 0 := fun zero ↦ by
    simpa [eval_onLine, off] using congr(($zero).eval 1)
  have finite : E.Finite := by
    simpa [E, eval_onLine] using
      (Polynomial.finite_setOfPred_isRoot line).preimage inv_injective.injOn
  let U := ball 0 R \ E
  have bounded (t) (ht : t ∈ U) : u t ≤ (C + δ * log ((1 + ‖ξ‖) * R + ‖η - ξ‖) : ℝ) := by
    have pos : 0 < ‖t‖ := norm_pos_iff.2 (ht.2 ∘ .inl)
    have le : (1 + ‖γ t‖) * ‖t‖ ≤ (1 + ‖ξ‖) * R + ‖η - ξ‖ := by
      grw [norm_add_le, norm_smul, norm_inv, ← mem_ball_zero_iff.1 ht.1]
      exact le_of_eq (by field)
    refine iSup_le fun x ↦ ?_
    grw [growth, x.2, ← le, log_mul (by positivity) pos.ne', mul_add, ← add_assoc, ← EReal.coe_add]
  have edge (t) (ht : t ∈ U) (far : ρ < ‖t‖) : u t ≤ (M + δ * log R : ℝ) := iSup_le fun x ↦ by
    obtain ⟨one_lt, far⟩ := max_lt_iff.1 far
    have mem : q x ∈ ball ξ r := by
      rwa [x.2, add_mem_ball_iff_norm, norm_smul, norm_inv, inv_mul_lt_iff₀ (by positivity),
        ← div_lt_iff₀ hr]
    grw [near x mem, mem_ball_zero_iff.1 ht.1, EReal.coe_add]
  have one_mem : 1 ∈ U := ⟨by simpa using (le_max_left ..).trans_lt lt, by simpa [E, γ]⟩
  have le_u : w y ≤ u 1 := le_iSup_of_le ⟨y, by simp [γ, η]⟩ (by simp)
  suffices IsSubharmonicUpTo 0 u U from le_u.trans <|
    Complex.le_of_disc_comparison finite rfl this bounded lt edge one_mem
  refine fun g hg maps k hk exceeds ↦ iSup_le fun ⟨x, above⟩ ↦ ?_
  choose ne off using fun z (hz : z ∈ ball 0 1) ↦ not_or.1 (maps hz).2
  have hγ : AnalyticOnNhd ℂ (γ ∘ g) (ball 0 1) :=
    fun z hz ↦ .comp (by fun_prop (disch := exact ne z hz)) (hg z hz)
  obtain ⟨β, hβ, lifts, rfl⟩ :=
    UniversalCover.exists_lift isOpen_ball (convex_ball ..) hγ off (by simp) above
  have subharmonic (z) (hz : z ∈ ball 0 1) :
      PlurisubharmonicAt (fun z ↦ w (β z) + (δ * log ‖g z‖ : ℝ)) z :=
    (hw.plurisubharmonicAt_comp (hβ z hz)).add_mul_log_norm δ (hg z hz) (ne z hz)
  refine PlurisubharmonicOn.isSubharmonicUpTo subharmonic id analyticOnNhd_id (mapsTo_id _) k hk
    fun z hz ↦ ?_
  calc w (β z) + (δ * log ‖g z‖ : ℝ) ≤ u (g z) :=
        le_iSup_of_le ⟨β z, lifts (sphere_subset_ball two_inv_lt_one hz)⟩ le_rfl
    _ < k z := exceeds z hz
theorem Plurisubharmonic.liouville (hw : q.Plurisubharmonic w) (bounded : ∀ x, w x ≤ C)
    (near : ∀ᶠ x in (𝓝 ξ).comap q, w x ≤ M) (y) : w y ≤ M := by
  obtain ⟨r, hr, near⟩ := (nhds_basis_ball.comap q).eventually_iff.1 near
  simpa using hw.bernstein_walsh le_rfl (by simpa using bounded) hr (@near) y
theorem Plurisubharmonic.eq_bot_of_le_log_add (hw : q.Plurisubharmonic w) (bounded : ∀ x, w x ≤ C)
    {i} (decay : ∀ x, w x ≤ ENNReal.log ‖q x i‖ₑ + M) (y) : w y = ⊥ := by
  refine le_bot_iff.1 (EReal.le_of_forall_lt_iff_le.1 fun a _ ↦ hw.liouville (ξ := 0) bounded ?_ y)
  have small : ∀ᶠ η : σ → ℂ in 𝓝 0, ENNReal.log ‖η i‖ₑ ≤ (a - M : ℝ) :=
    ((ENNReal.continuous_log.comp (continuous_apply i).eNorm).tendsto 0).eventually_le_const
      (by simpa using EReal.bot_lt_coe (a - M))
  exact (small.comap q).mono fun x le ↦ by grw [decay, le, ← EReal.coe_add, sub_add_cancel]
end RiemannDomain
end

-- Lib.Complex.Multivalued.Liouville
section
open Asymptotics Filter Metric MvPolynomial Real Set SeveralVariables Topology
namespace UniversalCover
variable {σ : Type} [Fintype σ] (p : UniversalCover σ)
theorem bernstein_walsh {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : p.Y → F} (hf : p.Holomorphic f) {ξ : σ → ℂ} {M r δ : ℝ}
    (hδ : 0 ≤ δ) (growth : f =O[⊤] fun y ↦ (1 + ‖p y‖) ^ δ)
    (hr : 0 < r) (hM : 0 ≤ M) (near : ∀ y, p y ∈ ball ξ r → ‖f y‖ ≤ M) (y : p.Y) :
    ‖f y‖ ≤ M * max 1 (‖p y - ξ‖ / r) ^ δ := by
  refine le_mul_of_forall_lt₀ fun M' lt b far ↦ ?_
  obtain ⟨m, rfl : exp m = M'⟩ := range_exp.ge (hM.trans_lt lt)
  let w (x) := ENNReal.log ‖f x‖ₑ
  have hw : p.Plurisubharmonic w := fun x ↦ plurisubharmonicAt_log_enorm (hf x)
  have le_iff {x} {B t : ℝ} (ht : 0 < t) : w x ≤ (B + δ * log t : ℝ) ↔ ‖f x‖ ≤ exp B * t ^ δ := by
    rw [ENNReal.log_enorm_le_coe_iff, exp_add, rpow_def_of_pos ht, mul_comm δ]
  obtain ⟨C, f_le⟩ := isBigO_top.1 growth
  have slow (x) : w x ≤ (log C + δ * log (1 + ‖p x‖) : ℝ) := by
    grw [le_iff (by positivity), f_le, norm_of_nonneg (by positivity), ← le_exp_log]
  have small (x) (hx : p x ∈ ball ξ r) : w x ≤ m :=
    ENNReal.log_enorm_le_coe_iff.2 ((near x hx).trans lt.le)
  grw [← far.le, ← le_iff (by positivity)]
  exact hw.bernstein_walsh hδ slow hr small y
theorem exists_norm_le_mul_of_fibre {δ : ℝ} {n : ℕ} (hδ : 0 ≤ δ) (lt : δ < n) (o : p.Y) :
    ∃ h : C(p.Y, ℝ), ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : p.Y → F} {M : ℝ},
      p.Holomorphic f → (f =O[⊤] fun y ↦ (1 + ‖p y‖) ^ δ) → (∀ γ : deck p, ‖f (γ • o)‖ ≤ M) →
      (∀ γ : deck p, VanishesToOrder (fun η ↦ f (γ • p.sheet o η) - f (γ • o)) (p o) n) →
      ∀ y, ‖f y‖ ≤ M * h y := by
  obtain ⟨t, ht, gain⟩ : ∃ t : ℝ, 1 < t ∧ 4 ≤ t ^ (n - δ) :=
    ((eventually_gt_atTop 1).and ((tendsto_rpow_atTop (sub_pos.2 lt)).eventually_ge_atTop 4)).exists
  let ξ := p o
  let s := p.sheet o
  obtain ⟨R, hR, subset⟩ := Metric.mem_nhds_iff.1 (p.sheet_source_mem_nhds o)
  have hs : p.IsSectionOn s (ball ξ R) := (p.isSectionOn_sheet o).mono subset
  let r := R / t
  have hr : 0 < r := by positivity
  have := p.continuous
  refine ⟨⟨fun y ↦ 2 * max 1 (‖p y - ξ‖ / r) ^ δ, by fun_prop (disch := assumption)⟩,
    fun {F _ _ f M} hf growth centre order y ↦ ?_⟩
  have nonneg : 0 ≤ M * 2 := by positivity [(norm_nonneg _).trans (centre 1)]
  suffices near : ∀ x ∈ p ⁻¹' ball ξ r, ‖f x‖ ≤ M * 2 from
    (p.bernstein_walsh hf hδ growth hr nonneg near y).trans_eq (mul_assoc ..)
  obtain ⟨C, hC, f_le⟩ := growth.exists_nonneg
  have bounded (x) (hx : p x ∈ ball ξ r) : ‖f x‖ ≤ C * (1 + (‖ξ‖ + r)) ^ δ := by
    grw [isBigOWith_top.1 f_le, norm_of_nonneg (by positivity), norm_lt_of_mem_ball hx]
  refine le_of_forall_le_half ⟨_, bounded⟩ fun μ le le_μ x (hx : p x ∈ ball ξ r) ↦ ?_
  replace nonneg : 0 ≤ μ := nonneg.trans le
  have large (x) (hx : p x ∈ ball ξ R) : ‖f x‖ ≤ μ * t ^ δ := by
    grw [p.bernstein_walsh hf hδ growth hr nonneg le_μ, mem_ball_iff_norm.1 hx,
      div_div_cancel₀ hR.ne', max_eq_right ht.le]
  have mem : p x ∈ ball ξ R := ball_subset_ball (div_lt_self hR ht).le hx
  obtain ⟨γ, through : γ • s (p x) = x⟩ := p.exists_smul_eq (hs.apply_eq _ mem).symm
  have analytic := (p.holomorphic_comp_smul hf γ).analyticOnNhd_comp_section hs isOpen_ball
  have change (η) (hη : η ∈ ball ξ R) : ‖f (γ • s η) - f (γ • o)‖ ≤ μ * t ^ δ + μ * t ^ δ :=
    norm_sub_le_of_le (large _ (by simpa [hs.apply_eq η hη])) (large _ (by simpa [ξ]))
  have schwarz : ‖f (γ • s (p x)) - f (γ • o)‖ ≤ (μ * t ^ δ + μ * t ^ δ) * (‖p x - ξ‖ / R) ^ n :=
    (order γ).norm_le (analytic.differentiableOn.sub_const _) change mem
  calc ‖f x‖ ≤ ‖f (γ • o)‖ + ‖f (γ • s (p x)) - f (γ • o)‖ := through.symm ▸ norm_le_insert' ..
    _ ≤ M + (μ * t ^ δ + μ * t ^ δ) * (r / R) ^ n := by
        grw [centre, schwarz, mem_ball_iff_norm.1 hx]
    _ = M + 2 * μ / t ^ (n - δ) := by
        rw [rpow_sub (by positivity), rpow_natCast, div_div_cancel_left₀ hR.ne', inv_pow]
        field
    _ ≤ (M * 2 + μ) / 2 := by
        grw [← gain]
        linarith
variable {f : p.Y → ℂ} {N : ℕ}
theorem eq_zero_of_vanishesToOrder (hf : p.Holomorphic f)
    (growth : f =O[⊤] fun y ↦ (1 + ‖p y‖) ^ N) {o}
    (order : ∀ γ : deck p, VanishesToOrder (f <| γ • p.sheet o ·) (p o) (N + 1)) : f = 0 := by
  obtain ⟨h, bound⟩ := p.exists_norm_le_mul_of_fibre (n := N + 1) N.cast_nonneg (by simp) o
  have zero (γ : deck p) : f (γ • o) = 0 := by
    simpa using IsBigO.eq_zero_of_norm_pow (order γ) N.succ_ne_zero
  have le : ∀ y, ‖f y‖ ≤ 0 * h y :=
    bound hf (mod_cast growth) (by simp [zero]) (by simpa only [zero, sub_zero])
  exact funext (by simpa using le)
theorem exists_eq_eval (hf : p.Holomorphic f) (growth : f =O[⊤] fun y ↦ (1 + ‖p y‖) ^ N)
    (invariant : ∀ (γ : deck p) y, f (γ • y) = f y) :
    ∃ P : MvPolynomial σ ℂ, P.totalDegree ≤ N ∧ ∀ y, f y = eval (p y) P := by
  obtain ⟨o⟩ : Nonempty p.Y := inferInstance
  obtain ⟨P, degree, taylor⟩ := (hf o).exists_vanishesToOrder_sub_eval N
  let r (y) := f y - eval (p y) P
  have order (γ : deck p) : VanishesToOrder (r <| γ • p.sheet o ·) (p o) (N + 1) :=
    taylor.congr' ((p.eventually_apply_sheet o).mono (by simp +contextual [r, invariant])) .rfl
  have zero : r = 0 := p.eq_zero_of_vanishesToOrder (hf.sub (p.holomorphic_aeval P))
    (growth.sub (isBigO_eval degree p)) order
  exact ⟨P, degree, fun y ↦ sub_eq_zero.1 (congrFun zero y)⟩
theorem exists_mul_pow_eq_eval (hf : f ∈ p.moderateGrowth)
    (invariant : ∀ (γ : deck p) y, f (γ • y) = f y) :
    ∃ (N : ℕ) (P : MvPolynomial σ ℂ), ∀ y, f y * eval (p y) p.discr ^ N = eval (p y) P := by
  obtain ⟨N, m, growth⟩ := p.discr.exists_isPolyBounded_mul_pow hf.2
  obtain ⟨P, -, eq⟩ := p.exists_eq_eval (f := fun y ↦ f y * eval (p y) p.discr ^ N)
    (mul_mem hf (pow_mem (p.eval_mem_moderateGrowth _) N)).1 (.of_norm_left (by simpa using growth))
    (by simp [invariant])
  exact ⟨N, P, eq⟩
end UniversalCover
end

-- Lib.Complex.RiemannDomain.Ring
section
open Filter Polynomial Set Topology
namespace RiemannDomain
variable {Y E : Type*} [TopologicalSpace Y] [NormedAddCommGroup E] [NormedSpace ℂ E]
  {p : RiemannDomain Y E}
theorem continuous_holomorphic (f : p.holomorphic) : Continuous f.1 :=
  f.2.continuous
variable [ConnectedSpace Y]
instance : IsDomain p.holomorphic :=
  have : NoZeroDivisors p.holomorphic := ⟨fun {f g} product ↦ or_iff_not_imp_right.2 fun hg ↦
    have dense := g.2.dense_ne_zero (Subtype.coe_ne_coe.2 hg)
    Subtype.ext <| (continuous_holomorphic f).ext_on dense continuous_const
      fun y hy ↦ eq_zero_of_ne_zero_of_mul_right_eq_zero hy congr(p.holomorphic.eval y $product)⟩
  NoZeroDivisors.to_isDomain _
variable [FiniteDimensional ℂ E]
instance : IsIntegrallyClosed p.holomorphic := by
  refine .of_dvd ℂ fun a b P hb monic root ↦ ?_
  have cauchy (y : Y) (hy : b.1 y ≠ 0) :
      ‖a.1 y / b.1 y‖ ≤ ∑ i ∈ Finset.range (P.natDegree + 1), ‖(P.coeff i).1 y‖ := by
    have isRoot : P.eval₂ (p.holomorphic.eval y).toRingHom (a.1 y / b.1 y) = 0 := root _ hy
    simpa using Polynomial.norm_le_sum_norm_coeff _ (by simp [monic.leadingCoeff]) isRoot
  have quotient (y) (ne : b.1 y ≠ 0) : AnalyticAt ℂ ((a.1 / b.1) ∘ p.sheet y) (p y) :=
    (a.2 y).div (b.2 y) (by simpa)
  have nonzero : b.1 ≠ 0 := Subtype.coe_ne_coe.2 hb
  obtain ⟨c, hc, c_eq, -⟩ := exists_holomorphic_extension b.2 nonzero quotient
    (continuous_finsetSum _ fun i _ => (continuous_holomorphic (P.coeff i)).norm) cauchy
  exact Dvd.intro_left ⟨c, hc⟩ <| Subtype.ext <| (continuous_holomorphic _).ext_on
    (b.2.dense_ne_zero nonzero) (continuous_holomorphic _) fun y ne ↦ (eq_div_iff ne).1 (c_eq y ne)
end RiemannDomain
end

-- Lib.Complex.Variety.EtaleModel
section
abbrev sourceTypeUp0231.{u} {α : Sort u} (_ : α) : Sort u := α
open MvPolynomial Topology
open FunctionField (partials)
structure EtaleModel (k : Type*) {K σ : Type*} [Field k] [Field K] [Algebra k K] (ξ : σ → K) where
  ring : Subalgebra k K
  [isFractionRing : IsFractionRing ring K]
  coord_mem (i : σ) : ξ i ∈ ring
  discr : MvPolynomial σ k
  finiteEtale : Algebra.FiniteEtaleAway (fun i ↦ (⟨ξ i, coord_mem i⟩ : ring)) discr
namespace EtaleModel
instance srcUp02311 : sourceTypeUp0231 (@isFractionRing) := @isFractionRing
variable {k K σ : Type*} [Field k] [Field K] [Algebra k K] {ξ : σ → K}
  (M : EtaleModel k ξ)
abbrev coord (i : σ) : M.ring := ⟨ξ i, M.coord_mem i⟩
theorem etale : Algebra.IsEtaleCoordinates k M.coord :=
  M.finiteEtale.etale
instance [Finite σ] : Algebra.Smooth k M.ring := M.etale.smooth
include M in
theorem fg_field [Finite σ] : Algebra.EssFiniteType k K :=
  have : Algebra.EssFiniteType M.ring K := .of_isLocalization K (nonZeroDivisors M.ring)
  .comp k M.ring K
include M in
theorem isTranscendenceBasis : IsTranscendenceBasis k ξ :=
  have : Algebra.IsAlgebraic M.ring K := IsLocalization.isAlgebraic K (nonZeroDivisors M.ring)
  M.etale.isTranscendenceBasis.algebraMap_comp (A := K)
theorem coe_partials [CharZero k] [Fintype σ] (r : σ) (a : M.ring) :
    partials k M.coord r a = partials k ξ r a := by
  classical
  set δ := partials k ξ r
  have chain : δ a = ∑ i, (partials k M.coord i a : K) • δ (ξ i) :=
    M.etale.apply_algHom M.ring.val δ a
  simp [chain, δ, M.isTranscendenceBasis.1.partials_apply]
variable [Algebra k ℂ]
abbrev Point : Type _ := ComplexPoint k M.ring
variable [Fintype σ]
theorem holomorphic_comp {ν : Type*} [Fintype ν] (y : ν → M.ring) :
    M.etale.domain.Holomorphic (· ∘ y) :=
  fun x ↦ .pi fun i ↦ ComplexPoint.holomorphic_apply M.etale (y i) x
theorem fderiv_comp {ν : Type*} [Fintype ν] (y : ν → M.ring) (x : M.Point) (v : σ → ℂ) :
    M.etale.domain.fderiv ℂ (· ∘ y) x v = ∑ r, v r • x ∘ partials k M.coord r ∘ y := by
  have coords (i) : M.etale.domain.fderiv ℂ (· (M.coord i)) x v = v i := by
    simpa [RiemannDomain.fderiv_proj] using!
      M.etale.domain.holomorphic_proj.fderiv_map (.proj i) x v
  ext c
  calc _ = M.etale.domain.fderiv ℂ (· (y c)) x v :=
        ((M.holomorphic_comp y).fderiv_map (.proj c) x v).symm
    _ = _ := by
        rw [ComplexPoint.fderiv_apply M.etale (ComplexPoint.holomorphic_apply M.etale)]
        simp [coords, mul_comm]
end EtaleModel
end

-- Lib.Complex.Variety.EtaleModelExistence
section
open MvPolynomial
theorem IsTranscendenceBasis.exists_subalgebra_finiteEtaleAway {k K σ : Type*} [Field k]
    [CharZero k] [Field K] [Algebra k K] [Finite σ] {ξ : σ → K} (hξ : IsTranscendenceBasis k ξ)
    {T : Set K} (hT : T.Finite) : ∃ (B : Subalgebra k K) (z : σ → B) (Δ : MvPolynomial σ k),
      (↑) ∘ z = ξ ∧ T ⊆ B ∧ Algebra.FiniteEtaleAway z Δ := by
  let A := Algebra.adjoin k (.range ξ ∪ T)
  have : Algebra.FiniteType k A := .adjoin_of_finite ((Set.finite_range ξ).union hT)
  let z (i : σ) : A := ⟨ξ i, Algebra.subset_adjoin (by simp)⟩
  obtain ⟨Δ, ne, -, finiteEtale⟩ :=
    (hξ.of_comp (x := z) A.val Subtype.val_injective).exists_finiteEtaleAway one_ne_zero
  let B := Algebra.adjoin k (insert (aeval z Δ).1⁻¹ (A : Set K))
  have le : A ≤ B := fun _ ha ↦ Algebra.subset_adjoin (.inr ha)
  let f : A →ₐ[k] B := Subalgebra.inclusion le
  algebraize [f.toRingHom]
  have : IsLocalization.Away (aeval z Δ) B := Subalgebra.isLocalization_away f
    (Subalgebra.inclusion_injective _) (Subtype.coe_ne_coe.2 ne) (by simp [f, B])
  exact ⟨B, f ∘ z, Δ, rfl, fun a ha ↦ le (Algebra.subset_adjoin (.inr ha)), finiteEtale B⟩
section
namespace EtaleModel
end EtaleModel
open EtaleModel
variable {k K σ : Type*} [Field k] [Field K] [CharZero k] [Algebra k K] [Finite σ]
  [Algebra.EssFiniteType k K] {ξ : σ → K}
theorem EtaleModel.exists_of_isTranscendenceBasis (hξ : IsTranscendenceBasis k ξ) (T : Set K) [Finite T] :
    ∃ M : EtaleModel k ξ, T ⊆ M.ring := by
  obtain ⟨S, generates⟩ := IntermediateField.fg_top k K
  obtain ⟨B, z, Δ, rfl, subset, finiteEtale⟩ :=
    hξ.exists_subalgebra_finiteEtaleAway (S.finite_toSet.union T.toFinite)
  have := B.isFractionRing_of_adjoin_eq_top generates fun _ ha ↦ subset (.inl ha)
  exact ⟨⟨B, fun i ↦ (z i).2, Δ, finiteEtale⟩, fun _ ha ↦ subset (.inr ha)⟩
theorem Subalgebra.exists_etaleModel {k₀ K₀ : Type*} [Field k₀] [Field K₀] [Algebra k₀ K₀]
    [Algebra k₀ k] [Algebra K₀ K] [Algebra k₀ K] [IsScalarTower k₀ k K] [IsScalarTower k₀ K₀ K]
    (R : Subalgebra k₀ K₀) [Algebra.FiniteType k₀ R]
    (hξ : IsTranscendenceBasis k ξ) (T : Set K) [Finite T] :
    ∃ M : EtaleModel k ξ, T ⊆ M.ring ∧ Set.MapsTo (algebraMap K₀ K) R M.ring := by
  obtain ⟨S, generates⟩ := R.fg_iff_finiteType.2 ‹_›
  obtain ⟨M, subset⟩ := exists_of_isTranscendenceBasis hξ (T ∪ algebraMap K₀ K '' S)
  have le : R ≤ (M.ring.restrictScalars k₀).comap (IsScalarTower.toAlgHom k₀ K₀ K) :=
    generates ▸ Algebra.adjoin_le fun a ha ↦ subset (.inr ⟨a, ha, rfl⟩)
  exact ⟨M, fun _ ha ↦ subset (.inl ha), le⟩
end
end

-- Lib.Hermitian.HodgeSys.CoverLift
section
open MvPolynomial Set Filter Topology Complex SeveralVariables Pointwise
namespace UniversalCover
variable {σ : Type} [Fintype σ]
  {p : UniversalCover σ} {G : Subgroup (deck p)} {F : Type} [NormedAddCommGroup F]
  [NormedSpace ℝ F]
theorem forall_eq_iff_fderiv_eq_zero {φ : p.Y → F} (hφ : p.Analytic ℝ φ) :
    (∀ x x', φ x = φ x') ↔ ∀ x w, p.fderiv ℝ φ x w = 0 := by
  refine ⟨fun const x w => ?_, fun zero => ?_⟩
  · simp [RiemannDomain.fderiv, Up0221_fderiv, Function.comp_def, const _ x]
  · exact (hφ.isLocallyConstant fun y =>
      ContinuousLinearMap.ext (zero y)).apply_eq_of_preconnectedSpace
theorem forall_map_eq_iff [FiniteDimensional ℝ F] {φ : p.Y → F} (hφ : p.Analytic ℝ φ) {F' : Type}
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] (L : F →ₗ[ℝ] F') :
    (∀ x x', L (φ x) = L (φ x')) ↔ ∀ x w, L (p.fderiv ℝ φ x w) = 0 := by
  simpa only [hφ.fderiv_map] using forall_eq_iff_fderiv_eq_zero (hφ.map L)
theorem forall_sub_mem_iff_fderiv_mem [FiniteDimensional ℝ F] {φ : p.Y → F} (hφ : p.Analytic ℝ φ)
    (W : Submodule ℝ F) : (∀ x x', φ x - φ x' ∈ W) ↔ ∀ x w, p.fderiv ℝ φ x w ∈ W := by
  have : IsClosed (W : Set F) := W.isClosed_of_finiteDimensional
  simpa [Submodule.Quotient.eq] using forall_map_eq_iff hφ W.mkQ
variable [G.FiniteIndex] {φ : p.Y → ℝ} (analytic : p.Analytic ℝ φ)
  (invariant : ∀ (γ : G) x, φ (γ • x) = φ x)
include analytic invariant
theorem eq_of_bounds_extend (extend : ∀ o M, (∀ᶠ x in comap p (𝓝 (p o)), φ x ≤ M) → ∀ y, φ y ≤ M)
    (x x' : p.Y) : φ x = φ x' := by
  have continuous : Continuous φ := analytic.continuous
  let Z := ⋂ z, {y | φ z ≤ φ y}
  have closed : IsClosed Z := isClosed_iInter fun _ => isClosed_le continuous_const continuous
  have reached (y) : ∃ c : deck p ⧸ G, y ∈ c.out • Z :=
    (p.exists_eventually_lt_of_invariant continuous invariant y).imp fun c near =>
      mem_smul_set_iff_inv_smul_mem.2 <| mem_iInter.2 fun z => le_of_forall_gt_imp_ge_of_dense
        fun M lt => extend y M ((near M lt).mono fun _ => le_of_lt) z
  obtain ⟨y, inside⟩ : (interior Z).Nonempty := by
    simpa [interior_smul] using
      nonempty_interior_of_iUnion_of_closed (fun _ => closed.smul _) (iUnion_eq_univ_iff.2 reached)
  have locally : ∀ᶠ z in 𝓝 y, φ z = φ y := eventually_of_mem (mem_interior_iff_mem_nhds.1 inside)
    fun z hz => le_antisymm (mem_iInter.1 (interior_subset inside) z) (mem_iInter.1 hz y)
  have constant : ∀ z, φ z = φ y := analytic.eq_of_eventually_eq locally
  rw [constant, constant x']
theorem eq_of_leviFormDiag_nonpos (nonpos : ∀ x w, leviFormDiag (φ ∘ p.sheet x) (p x) w ≤ 0)
    (nonneg : ∀ x, 0 ≤ φ x) (x x' : p.Y) : φ x = φ x' := by
  have levi (x w) : 0 ≤ leviFormDiag (-φ ∘ p.sheet x) (p x) w :=
    (neg_nonneg.2 (nonpos x w)).trans_eq (by simpa using! (leviFormDiag_const_mul (-1) ..).symm)
  have psh : p.Plurisubharmonic fun x => (-φ x : ℝ) :=
    fun x => plurisubharmonicAt_coe (analytic x).neg.contDiffAt (levi x)
  have extend (o M) (near : ∀ᶠ x in comap p (𝓝 (p o)), -φ x ≤ M) (y) : -φ y ≤ M :=
    mod_cast psh.liouville (M := M) (C := 0) (by simpa using nonneg) (mod_cast near) y
  exact neg_injective <| eq_of_bounds_extend (φ := -φ) (analytic · |>.neg)
    (congrArg Neg.neg <| invariant · ·) extend x x'
end UniversalCover
end

-- Lib.Hermitian.HodgeSys.Basic
section
open Matrix Set
open scoped Kronecker Matrix.Norms.Operator
noncomputable section
namespace Matrix
open Submodule
variable {ι μ : Type} [Fintype μ] [DecidableEq μ] {B : Matrix μ ι ℤ}
def rowSaturation (B : Matrix μ ι ℤ) : Submodule ℤ (ι → ℤ) :=
  let W : Submodule ℝ (ι → ℝ) := span ℝ (range (B.map (↑)).row)
  (W.restrictScalars ℤ).comap ((Algebra.linearMap ℤ ℝ).compLeft ι)
omit [Fintype μ] [DecidableEq μ] in
theorem mem_rowSaturation {v} :
    v ∈ B.rowSaturation ↔ ((↑) ∘ v : ι → ℝ) ∈ span ℝ (range (B.map (↑)).row) :=
  .rfl
theorem maximalMinor_intCast : (B.map ((↑) : ℤ → ℝ)).maximalMinor = (↑) ∘ B.maximalMinor :=
  maximalMinor_map (Int.castRingHom ℝ) B
variable [Fintype ι]
def pluckerNormSq (Q : Matrix ι ι ℝ) (B : Matrix μ ι ℤ) : ℝ :=
  (B.map (↑)).maximalMinor ⬝ᵥ Q.tensorPower μ *ᵥ (B.map (↑)).maximalMinor
theorem pluckerNormSq_mul {κ : Type} [Fintype κ] (Q : Matrix κ κ ℝ) (a : Matrix κ ι ℤ) :
    Q.pluckerNormSq (B * aᵀ) = (Q.gramCols a).pluckerNormSq B := by
  rw [pluckerNormSq, map_mul_intCast, transpose_map, ← tensorPower_mulVec_maximalMinor,
    ← dotProduct_transpose_mul_mul_mulVec]
  simp only [pluckerNormSq, gramCols, piKronecker_mul]
  rfl
theorem pluckerNormSq_one [DecidableEq ι] :
    pluckerNormSq 1 B = ∑ I, (B.maximalMinor I : ℝ) ^ 2 := by
  simp [pluckerNormSq, piKronecker_one, maximalMinor_intCast, dotProduct, sq]
theorem pluckerNormSq_pos [DecidableEq ι] {m} {B : Matrix (Fin m) ι ℤ} {Q : Matrix ι ι ℝ}
    (pos : Q.PosDef) (ne : (B.map ((↑) : ℤ → ℝ)).maximalMinor ≠ 0) : 0 < Q.pluckerNormSq B :=
  (pos.tensorPower m).dotProduct_mulVec_pos ne
end Matrix
section
variable {G ι κ : Type} [Group G] [Fintype ι] [DecidableEq ι] [Fintype κ] (Q : Matrix ι ι ℝ)
    (Q' : Matrix κ κ ℝ)
def MonoidHom.onMatrices [DecidableEq κ] {A : Type} [CommRing A]
    (ρ : G →* Matrix ι ι A) (ρ' : G →* Matrix κ κ A) :
    G →* Matrix (ι × κ) (ι × κ) A where
  toFun γ := (ρ γ⁻¹)ᵀ ⊗ₖ ρ' γ
  map_one' := by simp
  map_mul' := by simp [← mul_kronecker_mul]
theorem MonoidHom.onMatrices_mulVec_vec_of_mul_eq [DecidableEq κ] {A : Type} [CommRing A]
    {ρ : G →* Matrix ι ι A} {ρ' : G →* Matrix κ κ A} {z z' : Matrix κ ι A} {γ}
    (eq : ρ' γ * z = z' * ρ γ) :
    ρ.onMatrices ρ' γ *ᵥ vec z = vec z' := by
  simp [onMatrices, kronecker_mulVec_vec, eq, Matrix.mul_assoc, ← map_mul]
def Matrix.commutatorAction [DecidableEq κ] :
    Matrix ι ι ℝ × Matrix κ κ ℝ →ₗ[ℝ] Matrix (ι × κ) (ι × κ) ℝ where
  toFun a := (-a.1ᵀ) ⊗ₖ 1 + 1 ⊗ₖ a.2
  map_add' := by simp [← ext_iff, add_mul, mul_add, add_assoc, add_comm, add_left_comm]
  map_smul' := by simp [← ext_iff, mul_assoc, mul_left_comm]
@[simp] theorem Matrix.commutatorAction_apply [DecidableEq κ]
    (a : Matrix ι ι ℝ × Matrix κ κ ℝ) :
    Matrix.commutatorAction a = (-a.1ᵀ) ⊗ₖ 1 + 1 ⊗ₖ a.2 := rfl
theorem Matrix.kronecker_mul_commutatorAction [DecidableEq κ] {g a b : Matrix ι ι ℝ}
    {g' a' b' : Matrix κ κ ℝ} (left : g * b = a * g) (right : g' * a' = b' * g') :
    gᵀ ⊗ₖ g' * commutatorAction (a, a') = commutatorAction (b, b') * gᵀ ⊗ₖ g' := by
  simp [mul_add, add_mul, ← mul_kronecker_mul, ← transpose_mul, left, right]
open Submodule in
theorem Matrix.mul_sub_mul_mem_span {π π' : G →* Matrix ι ι ℝ} {z z'}
    (mem : commutatorAction (z, z') ∈ span ℝ (range (π.onMatrices π' · - 1)))
    {A : Type} [CommRing A] [Algebra ℝ A] (b : Matrix ι ι A) :
    z'.map (algebraMap ℝ A) * b - b * z.map (algebraMap ℝ A) ∈ span A
      (range fun γ => (π' γ).map (algebraMap ℝ A) * b * (π γ⁻¹).map (algebraMap ℝ A)) := by
  refine span_le_restrictScalars ℝ A _ ?_
  let j : Matrix (ι × ι) (ι × ι) ℝ →ₗ[ℝ] Matrix ι ι A :=
    { toFun X := of fun k i ↦ ∑ q, X (i, k) q • vec b q
      map_add' := by simp [funext_iff, add_smul, Finset.sum_add_distrib]
      map_smul' := by simp [funext_iff, mul_smul, Finset.smul_sum] }
  have hj (g g') : j (g ⊗ₖ g') = g'.map (algebraMap ℝ A) * b * gᵀ.map (algebraMap ℝ A) := by
    simp [j, ← ext_iff, Matrix.mul_apply, Fintype.sum_prod_type, Finset.mul_sum, Algebra.smul_def,
      mul_comm, mul_left_comm]
  let ρ := π.onMatrices π'
  have le : span ℝ (range (ρ · - 1)) ≤ span ℝ (range ρ) := span_le.2 <| range_subset_iff.2 fun γ ↦
    sub_mem (subset_span ⟨γ, rfl⟩) (subset_span ⟨1, map_one ρ⟩)
  simpa [ρ, ← range_comp', MonoidHom.onMatrices, hj, neg_add_eq_sub, Matrix.map_neg] using
    apply_mem_span_image_of_mem_span j (le mem)
theorem Matrix.transpose_mul_inv_kronecker_mul {a b} (inv : b * a = 1) (a' : Matrix κ κ ℝ) :
    (bᵀ ⊗ₖ a')ᵀ * Q⁻¹ ⊗ₖ Q' * bᵀ ⊗ₖ a' = (aᵀ * Q * a)⁻¹ ⊗ₖ (a'ᵀ * Q' * a') := by
  simp only [← inv_eq_left_inv inv, Matrix.mul_inv_rev, ← kroneckerMap_transpose,
    ← mul_kronecker_mul,
    transpose_transpose, transpose_nonsing_inv, mul_assoc]
theorem Matrix.gramCols_kronecker (a : GL ι ℤ) (a' : Matrix κ κ ℤ) :
    (Q⁻¹ ⊗ₖ Q').gramCols (a⁻¹.1ᵀ ⊗ₖ a') = (Q.gramCols a.1)⁻¹ ⊗ₖ Q'.gramCols a' := by
  have map_eq (b : Matrix ι ι ℤ) : (bᵀ ⊗ₖ a').map ((↑) : ℤ → ℝ) = (b.map (↑))ᵀ ⊗ₖ a'.map (↑) :=
    ext fun _ _ ↦ Int.cast_mul ..
  have inv : (a⁻¹.1.map (↑) : Matrix ι ι ℝ) * a.1.map (↑) = 1 := by simp [← map_mul_intCast]
  simp only [gramCols, map_eq, transpose_mul_inv_kronecker_mul Q Q' inv]
open Submodule
theorem Matrix.exists_maximalMinor_mul_eq_smul {m} {π : G →* Matrix ι ι ℝ} {A : Matrix (Fin m) ι ℝ}
    (ne : A.maximalMinor ≠ 0) (integral : ∀ δ i j, (A * (π δ)ᵀ) i j ∈ (Int.castRingHom ℝ).range) {γ}
    (mem : ∀ i, (A * (π γ)ᵀ).row i ∈ span ℝ (range A.row)) :
    ∃ c : ℤˣ, (A * (π γ)ᵀ).maximalMinor = c • A.maximalMinor := by
  obtain ⟨c, eigen⟩ := exists_maximalMinor_eq_smul mem
  let ω (δ) := (A * (π δ)ᵀ).maximalMinor
  have moves (δ δ') : (π δ).tensorPower _ *ᵥ ω δ' = ω (δ * δ') := by
    simp [ω, tensorPower_mulVec_maximalMinor, Matrix.mul_assoc]
  let Δ (δ) := ω δ ⬝ᵥ ω δ
  have one_le (δ) : 1 ≤ Δ δ := by
    have minor (I) : ω δ I ∈ (Int.castRingHom ℝ).range :=
      det_mem_of_forall_mem fun _ _ ↦ integral ..
    choose n eq using minor
    replace eq : Int.cast ∘ n = ω δ := funext eq
    have nonzero : n ≠ 0 := fun zero ↦ ne (by simpa [← eq, zero, ω] using (moves δ⁻¹ δ).symm)
    simpa only [eq] using one_le_intCast_dotProduct_self nonzero
  have scales (δ) : Δ (δ * γ) = c ^ 2 * Δ δ := by
    have scaled : ω (δ * γ) = c • ω δ := by
      simp only [← moves, ω, eigen, mulVec_smul, tensorPower_mulVec_maximalMinor]
    simp [Δ, scaled, sq, mul_assoc]
  have infimum : c ^ 2 * ⨅ δ, Δ δ = ⨅ δ, Δ δ := by
    simp_rw [Real.mul_iInf_of_nonneg (sq_nonneg c), ← scales]
    exact (mul_right_surjective γ).iInf_comp Δ
  have sign : c ^ 2 = 1 := (mul_eq_right₀ (one_pos.trans_le (le_ciInf one_le)).ne').1 infimum
  obtain rfl | rfl := sq_eq_one_iff.1 sign
  · exact ⟨1, by simpa using eigen⟩
  · exact ⟨-1, by simpa using eigen⟩
theorem Matrix.exists_mulVec_eq_zero_iff_mem_span {π : G →* Matrix ι ι ℝ} {S : Set (ι → ℝ)}
    (integral : ∀ γ, ∀ a ∈ S, ∀ i, (π γ *ᵥ a) i ∈ (Int.castRingHom ℝ).range)
    (stable : ∀ γ, ∀ a ∈ S, π γ *ᵥ a ∈ span ℝ S) :
    ∃ (n : ℕ) (χ : G →* ℤˣ) (Ψ : Matrix (Fin n → ι) ι ℝ), (∀ v, Ψ *ᵥ v = 0 ↔ v ∈ span ℝ S) ∧
      ∀ γ, χ γ • (π γ).tensorPower (Fin n) * Ψ = Ψ * π γ := by
  obtain ⟨m, B, mem, spans, independent⟩ : ∃ m, ∃ B : Matrix (Fin m) ι ℝ, (∀ i, B.row i ∈ S) ∧
      span ℝ (range B.row) = span ℝ S ∧ LinearIndependent ℝ B.row :=
    ⟨_, exists_fun_fin_finrank_span_eq ℝ S⟩
  have ne : B.maximalMinor ≠ 0 := maximalMinor_ne_zero_iff.2 independent
  have rows (γ i) : (B * (π γ)ᵀ) i = π γ *ᵥ B.row i := vecMul_transpose ..
  have sign (γ) : ∃ c : ℤˣ, (B * (π γ)ᵀ).maximalMinor = c • B.maximalMinor :=
    exists_maximalMinor_mul_eq_smul ne (by simp only [rows, integral, mem, implies_true])
      fun i ↦ spans.ge (mem_of_eq_of_mem (rows γ i) (stable γ _ (mem i)))
  choose χ eigen using sign
  have χ_mul (γ δ) : χ (γ * δ) • B.maximalMinor = (χ γ * χ δ) • B.maximalMinor := by
    simp only [← tensorPower_mulVec_maximalMinor] at eigen
    rw [← eigen]
    simp [piKronecker_mul, ← mulVec_mulVec, eigen, mulVec_smul, smul_smul, mul_comm]
  let wedge (v) (B : Matrix (Fin m) ι ℝ) := (of (Fin.cons v B : Fin (m + 1) → _)).maximalMinor
  have laplace (v B J) : wedge v B J =
      ∑ j : Fin (m + 1), (-1) ^ j.1 * v (J j) * B.maximalMinor (J ∘ j.succAbove) :=
    det_succ_row_zero _
  have linear : IsLinearMap ℝ (wedge · B) := by
    constructor <;> intros <;> ext <;>
      simp [laplace, add_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm,
        mul_assoc]
  refine ⟨_, .mk' χ fun γ δ ↦ Units.ext (smul_left_injective ℤ ne (χ_mul γ δ)),
    linear.mk'.toMatrix', fun v ↦ ?_, fun γ ↦ ext_iff_mulVec.2 fun v ↦ ?_⟩
  ·
    have ne_iff : wedge v B ≠ 0 ↔ v ∉ span ℝ (range B.row) := maximalMinor_ne_zero_iff.trans
      (linearIndependent_finCons.trans (and_iff_right independent))
    simpa [spans] using not_iff_not.1 ne_iff
  have moved := calc (π γ).tensorPower _ *ᵥ wedge v B
    _ = wedge (π γ *ᵥ v) (B * (π γ)ᵀ) := by
        refine (tensorPower_mulVec_maximalMinor ..).trans (congrArg _ (funext fun i ↦ ?_))
        cases i using Fin.cases
        exacts [vecMul_transpose .., rfl]
    _ = χ γ • wedge (π γ *ᵥ v) B :=
        funext fun J ↦ by simp [laplace, eigen, Finset.smul_sum, mul_smul_comm]
  simp [← mulVec_mulVec, smul_mulVec, moved, smul_smul]
theorem Matrix.pluckerNormSq_mul_of_mem_rowSaturation {m} {B : Matrix (Fin m) ι ℤ}
    {τ : G →* Matrix ι ι ℤ} {γ}
    (ne : (B.map ((↑) : ℤ → ℝ)).maximalMinor ≠ 0)
    (mem : ∀ i, (B * (τ γ)ᵀ).row i ∈ B.rowSaturation) :
    Q.pluckerNormSq (B * (τ γ)ᵀ) = Q.pluckerNormSq B := by
  let π := (Int.castRingHom ℝ).mapMatrix.toMonoidHom.comp τ
  let A := B.map ((↑) : ℤ → ℝ)
  have cast (δ) : (B * (τ δ)ᵀ).map (↑) = A * (π δ)ᵀ := map_mul_intCast ..
  replace mem : ∀ i, (A * (π γ)ᵀ).row i ∈ span ℝ (range A.row) := by rwa [← cast]
  obtain ⟨c, eigen⟩ :=
    exists_maximalMinor_mul_eq_smul ne (fun δ i j ↦ ⟨_, congrFun₂ (cast δ) i j⟩) mem
  simp [pluckerNormSq, cast, A, eigen, mulVec_smul, smul_smul]
end
namespace UniversalCover
variable {σ : Type} [Fintype σ]
  {p : UniversalCover σ} {G : Subgroup (deck p)} {ι κ : Type} [Fintype ι] [Fintype κ]
variable (p G) in
structure HodgeLocalSystem (ι : Type) [Fintype ι] [DecidableEq ι] where
  ρ : G →* Matrix ι ι ℝ
  K : p.Y → Matrix ι ι ℝ
  H : p.Y → Matrix ι ι ℝ
  k : ℕ
  isHodgeMetricAt : ∀ x, ∀ ξ ∈ (p.sheet x).source,
  IsHodgeMetricAt k (K ∘ p.sheet x) (H ∘ p.sheet x) ξ
  invariant : ∀ γ x, (ρ γ)ᵀ * H (γ • x) * ρ γ = H x
  integral : ∀ γ i j, ρ γ i j ∈ (Int.castRingHom ℝ).range
namespace HodgeLocalSystem
variable [DecidableEq ι] [DecidableEq κ] (R : p.HodgeLocalSystem G ι) (R' : p.HodgeLocalSystem G κ)
theorem posDef (x : p.Y) : (R.H x).PosDef := by
  simpa using (R.isHodgeMetricAt x _ (p.mem_sheet_source x)).posDef.self_of_nhds
instance (x : p.Y) : Invertible (R.H x) := (R.posDef x).isUnit.invertible
theorem analytic_H : p.Analytic ℝ R.H :=
  fun x => (R.isHodgeMetricAt x _ (p.mem_sheet_source x)).analyticAt_H
theorem analytic_K : p.Analytic ℝ R.K :=
  fun x => (R.isHodgeMetricAt x _ (p.mem_sheet_source x)).analyticAt_K
abbrev normSq (x : p.Y) (a : ι → ℝ) : ℝ := a ⬝ᵥ R.H x *ᵥ a
theorem normSq_nonneg (x : p.Y) (a : ι → ℝ) : 0 ≤ R.normSq x a :=
  (R.posDef x).posSemidef.dotProduct_mulVec_nonneg a
theorem normSq_sub (x : p.Y) (a b : ι → ℝ) :
    R.normSq x (a - b) = R.normSq x a - 2 * b ⬝ᵥ R.H x *ᵥ a + R.normSq x b :=
  IsSymm.sub_dotProduct_mulVec_sub (R.posDef x).isHermitian a b
theorem normSq_eq_zero {x : p.Y} {a : ι → ℝ} : R.normSq x a = 0 ↔ a = 0 :=
  ⟨not_imp_not.1 fun ne => ((R.posDef x).dotProduct_mulVec_pos ne).ne', by simp +contextual⟩
theorem dotProduct_H_smul (γ : G) (x : p.Y) (v v' : ι → ℝ) :
    R.ρ γ *ᵥ v ⬝ᵥ R.H (γ • x) *ᵥ R.ρ γ *ᵥ v' = v ⬝ᵥ R.H x *ᵥ v' := by
  rw [← R.invariant γ x, dotProduct_transpose_mul_mul_mulVec]
variable (ι) in
def ofSign (χ : G →* ℤˣ) : p.HodgeLocalSystem G ι where
  ρ := { toFun γ := χ γ • 1, map_one' := by simp, map_mul' := by simp [smul_smul, mul_comm] }
  K := 0
  H := 1
  k := 1
  isHodgeMetricAt _ _ _ := .const .one
  invariant := by simp [smul_smul]
  integral _ _ _ := zsmul_mem (ite_mem.2 (by simp)) _
variable (ι) in
@[simp] theorem ofSign_ρ_apply (χ : G →* ℤˣ) (γ : G) :
    (ofSign ι χ).ρ γ = χ γ • 1 := rfl
variable (ι) in
@[simp] theorem ofSign_K (χ : G →* ℤˣ) (x : p.Y) : (ofSign ι χ).K x = 0 := rfl
variable (ι) in
@[simp] theorem ofSign_H (χ : G →* ℤˣ) (x : p.Y) : (ofSign ι χ).H x = 1 := rfl
variable (ι) in
@[simp] theorem ofSign_k (χ : G →* ℤˣ) : (ofSign ι χ).k = 1 := rfl
def hom : p.HodgeLocalSystem G (ι × κ) where
  ρ := R.ρ.onMatrices R'.ρ
  K x := commutatorAction (R.K x, R'.K x)
  H x := (R.H x)⁻¹ ⊗ₖ R'.H x
  k := _
  isHodgeMetricAt x ξ hξ :=
    ((R.isHodgeMetricAt x ξ hξ).mono le_sup_left).inv.kronecker
      ((R'.isHodgeMetricAt x ξ hξ).mono le_sup_right)
  invariant γ x := (transpose_mul_inv_kronecker_mul _ _ (by simp [← map_mul]) _).trans
    (have eqStep1 := R.invariant γ x; have eqStep2 := R'.invariant γ x; congr(($eqStep1)⁻¹ ⊗ₖ ($eqStep2)))
  integral _ _ _ := mul_mem (R.integral ..) (R'.integral ..)
theorem fderiv_hom_K (x w) :
    p.fderiv ℝ (R.hom R').K x w = commutatorAction (p.fderiv ℝ R.K x w, p.fderiv ℝ R'.K x w) :=
  have hK := R.analytic_K x
  have hK' := R'.analytic_K x
  have he := p.fderiv_prodMk hK hK' w
  ((commutatorAction (ι := ι) (κ := κ)).fderiv_comp_apply (hK.prod hK') w).trans
    congr(commutatorAction $he)
end HodgeLocalSystem
end UniversalCover
end
end

-- Lib.Hermitian.HodgeSys.GaugeSys
section
open Matrix MonoidHom Set Submodule SeveralVariables
open Complex (I)
open scoped Kronecker Matrix.Norms.Operator
noncomputable section
namespace UniversalCover
variable {σ : Type} [Fintype σ] {p : UniversalCover σ} {G : Subgroup (deck p)}
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
namespace HodgeLocalSystem
variable (R : p.HodgeLocalSystem G ι) [G.FiniteIndex] {v : ι → ℝ} (fixed : ∀ γ, R.ρ γ *ᵥ v = v)
include fixed in
theorem fderiv_K_mulVec_of_invariant (y w) : p.fderiv ℝ R.K y w *ᵥ v = 0 := by
  obtain rfl | ne := eq_or_ne v 0
  · simp
  have near (y) := Filter.eventually_of_mem (p.sheet_source_mem_nhds y) (R.isHodgeMetricAt y)
  let N := (R.normSq · v)
  have invariant (γ : G) (y) : N (γ • y) = N y := by
    simpa only [fixed] using R.dotProduct_H_smul γ y v v
  have pos (y) : 0 < N y := (R.posDef y).dotProduct_mulVec_pos ne
  obtain ⟨ε, hε, small⟩ := exists_pos_mul_lt one_pos (R.k : ℝ)
  have power : ∀ y y', N y ^ (-ε) = N y' ^ (-ε) := eq_of_leviFormDiag_nonpos (G := G)
    (fun y => (near y).self_of_nhds.analyticAt_rpow ne _) (by simp [invariant])
    (fun y w => IsHodgeMetricAt.leviFormDiag_rpow_nonpos (near y) w ne hε.le (by linarith))
    fun y => Real.rpow_nonneg (pos y).le _
  have const (x) : v ⬝ᵥ R.H x *ᵥ v = N y :=
    Real.rpow_left_injOn (neg_ne_zero.2 hε.ne') (pos x).le (pos y).le (power x y)
  let a (w) := p.fderiv ℝ R.K y w *ᵥ v
  have squares : 0 = R.normSq y (a (I • w)) + R.normSq y (a w) := by
    simpa [const, -mulVec_mulVec] using!
      IsHodgeMetricAt.leviFormDiag_normSq_eq_sum_sq (near y) v w
  exact R.normSq_eq_zero.1
    ((add_eq_zero_iff_of_nonneg (R.normSq_nonneg ..) (R.normSq_nonneg ..)).1 squares.symm).2
include fixed in
theorem H_mulVec_eq_of_invariant (x x' : p.Y) : R.H x *ᵥ v = R.H x' *ᵥ v := by
  have zero (y w) : p.fderiv ℝ R.H y w *ᵥ v = 0 := by
    have equation : p.fderiv ℝ R.H y w = R.H y * p.fderiv ℝ R.K y (I • w) := by
      simpa using! (R.isHodgeMetricAt y _ (p.mem_sheet_source y)).fderiv_eq w
    rw [equation, ← mulVec_mulVec, R.fderiv_K_mulVec_of_invariant fixed, mulVec_zero]
  exact (forall_map_eq_iff R.analytic_H ((mulVecBilin ℝ ℝ).flip v)).2 zero x x'
variable {R} in
theorem H_mulVec_eq_of_intertwines {R' : p.HodgeLocalSystem G κ} {L : Matrix κ ι ℝ}
    (hL : ∀ γ, R'.ρ γ * L = L * R.ρ γ) {x y d t}
    (eq : R.H x *ᵥ d = R.H y *ᵥ t) : R'.H x *ᵥ L *ᵥ d = R'.H y *ᵥ L *ᵥ t := by
  let M (x) := R'.H x * L * (R.H x)⁻¹
  have constant : M x = M y := by
    simpa [hom, kronecker_mulVec_vec, vec_inj, (R.posDef _).inv.isHermitian.isSymm.eq] using
      (R.hom R').H_mulVec_eq_of_invariant (fun γ => onMatrices_mulVec_vec_of_mul_eq (hL γ)) x y
  have factor (x a) : R'.H x *ᵥ L *ᵥ a = M x *ᵥ R.H x *ᵥ a := by simp [M, Matrix.mul_assoc]
  rw [factor, factor, constant, eq]
end HodgeLocalSystem
variable {V : Type} [AddCommGroup V] [Module ℝ V] {Λ : G → V → V}
  {A : p.Y → (σ → ℂ) → (σ → ℂ) → V}
variable (Λ A) in
def IsRigidForm : Prop :=
  ∀ ⦃κ : Type⦄ [Fintype κ] [DecidableEq κ] (R : p.HodgeLocalSystem G κ)
    (L : V →ₗ[ℝ] κ → ℝ) (u : p.Y → κ → ℝ)
    (_intertwines : ∀ γ b, R.ρ γ *ᵥ L b = L (Λ γ b))
    (_analytic : p.Analytic ℝ u)
    (_equivariant : ∀ γ x, u (γ • x) = R.ρ γ *ᵥ u x)
    (_primitive : ∀ x w, p.fderiv ℝ u x w = L (A x w (I • w))),
    ∀ x b c, L (A x b c) = 0
variable (Λ A) in
structure GaugeSystem (ι : Type) [Fintype ι] [DecidableEq ι] where
  gr : p.HodgeLocalSystem G ι
  π : G →* Matrix ι ι ℝ
  θ : V →ₗ[ℝ] Matrix ι ι ℝ
  degree : ι → ℤ
  U : p.Y → Matrix ι ι ℝ
  integral : ∀ γ i j, π γ i j ∈ (Int.castRingHom ℝ).range
  ρ_mul_θ : ∀ γ a, gr.ρ γ * θ a = θ (Λ γ a) * gr.ρ γ
  degree_eq : ∀ γ i j, gr.ρ γ i j ≠ 0 → degree i = degree j
  θ_eq_zero : ∀ a i j, degree i ≤ degree j → θ a i j = 0
  isUnit : ∀ x, IsUnit (U x)
  analyticAt : p.Analytic ℝ U
  U_smul : ∀ γ x, U (γ • x) * π γ = gr.ρ γ * U x
  fderiv_U : ∀ x w, p.fderiv ℝ U x w = θ (A x w (I • w)) * U x
namespace GaugeSystem
variable (S : GaugeSystem Λ A ι) (S' : GaugeSystem Λ A κ)
instance (x : p.Y) : Invertible (S.U x) := (S.isUnit x).invertible
def ofHodge (R : p.HodgeLocalSystem G ι) : GaugeSystem Λ A ι where
  gr := R
  π := R.ρ
  θ := 0
  degree := 0
  U := 1
  integral := R.integral
  ρ_mul_θ := by simp
  degree_eq := by simp
  θ_eq_zero := by simp
  isUnit := by simp
  analyticAt _ := analyticAt_const
  U_smul := by simp
  fderiv_U x w := by simp [RiemannDomain.fderiv, Up0221_fderiv, Function.comp_def]
@[simp] theorem ofHodge_gr (R : p.HodgeLocalSystem G ι) :
    (ofHodge (Λ := Λ) (A := A) R).gr = R := rfl
@[simp] theorem ofHodge_π (R : p.HodgeLocalSystem G ι) :
    (ofHodge (Λ := Λ) (A := A) R).π = R.ρ := rfl
@[simp] theorem ofHodge_θ (R : p.HodgeLocalSystem G ι) :
    (ofHodge (Λ := Λ) (A := A) R).θ = 0 := rfl
@[simp] theorem ofHodge_U (R : p.HodgeLocalSystem G ι) (x : p.Y) :
    (ofHodge (Λ := Λ) (A := A) R).U x = 1 := rfl
def hom : GaugeSystem Λ A (ι × κ) where
  gr := S.gr.hom S'.gr
  π := S.π.onMatrices S'.π
  θ := commutatorAction ∘ₗ S.θ.prod S'.θ
  degree i := S'.degree i.2 - S.degree i.1
  U x := (S.U x)⁻¹ᵀ ⊗ₖ S'.U x
  integral _ _ _ := mul_mem (S.integral ..) (S'.integral ..)
  ρ_mul_θ γ a := kronecker_mul_commutatorAction
    (SemiconjBy.units_inv_symm_left (a := S.gr.ρ.toHomUnits γ) (S.ρ_mul_θ γ a)) (S'.ρ_mul_θ γ a)
  degree_eq γ i j ne := by
    obtain ⟨left, right⟩ := mul_ne_zero_iff.1 ne
    rw [S.degree_eq _ _ _ left, S'.degree_eq _ _ _ right]
  θ_eq_zero a i j le := by
    have left (eq : i.2 = j.2) : S.θ a j.1 i.1 = 0 := S.θ_eq_zero _ _ _ (by grind)
    have right (eq : i.1 = j.1) : S'.θ a i.2 j.2 = 0 := S'.θ_eq_zero _ _ _ (by grind)
    simp +contextual [Matrix.one_apply, left, right]
  isUnit x :=
    ((isUnit_transpose _).2 (isUnit_nonsing_inv_iff.2 (S.isUnit x))).kronecker (S'.isUnit x)
  analyticAt x :=
    have inverse := (S.analyticAt x).matrix_inv (by simpa using S.isUnit x)
    inverse.matrix_transpose.matrix_kronecker (S'.analyticAt x)
  U_smul γ x := by
    have left : S.π γ⁻¹ * (S.U (γ • x))⁻¹ = (S.U x)⁻¹ * S.gr.ρ γ⁻¹ := by
      simpa [mul_assoc] using (have eqStep1 := S.U_smul γ⁻¹ (γ • x); congr((S.U x)⁻¹ * ($eqStep1) * (S.U (γ • x))⁻¹))
    simp [HodgeLocalSystem.hom, MonoidHom.onMatrices, ← mul_kronecker_mul, ← transpose_mul, left,
      S'.U_smul]
  fderiv_U x w := by
    have unit : IsUnit ((S.U ∘ p.sheet x) (p x)) := by simpa using S.isUnit x
    have inverse := (S.analyticAt x).matrix_inv unit
    refine (fderiv_kronecker inverse.matrix_transpose (S'.analyticAt x) w).trans ?_
    rw [fderiv_transpose inverse, fderiv_matrix_inv (S.analyticAt x) unit]
    erw [S.fderiv_U, S'.fderiv_U]
    simp [add_mul, ← mul_kronecker_mul, ← transpose_mul, mul_assoc]
@[simp] theorem hom_gr : (S.hom S').gr = S.gr.hom S'.gr := rfl
@[simp] theorem hom_π : (S.hom S').π = S.π.onMatrices S'.π := rfl
@[simp] theorem hom_θ : (S.hom S').θ = commutatorAction ∘ₗ S.θ.prod S'.θ := rfl
@[simp] theorem hom_U (x : p.Y) :
    (S.hom S').U x = (S.U x)⁻¹ᵀ ⊗ₖ S'.U x := rfl
theorem exists_tensorPower (χ : G →* ℤˣ) (m : ℕ) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (e : κ ≃ (Fin m → ι))
      (T : GaugeSystem Λ A κ), ∀ γ, T.π γ = (χ γ • (S.π γ).tensorPower _).submatrix e e := by
  induction m with
  | zero =>
    exact ⟨Fin 0 → ι, _, _, .refl _, ofHodge (.ofSign _ χ), fun _ => rfl⟩
  | succ m ih =>
    obtain ⟨κ, _, _, e, T, π_eq⟩ := ih
    let dual := S.hom (ofHodge (.ofSign Unit 1))
    have tensor (γ i j k l) :
        (dual.hom T).π γ ((i, ()), k) ((j, ()), l) = S.π γ i j * T.π γ k l := by
      simp [dual, onMatrices]
    let cons := ((Equiv.prodPUnit ι).prodCongr e).trans (Fin.consEquiv fun _ => ι)
    refine ⟨_, _, _, cons, dual.hom T, fun γ => ext fun _ _ => (tensor ..).trans ?_⟩
    simp [cons, π_eq, piKronecker, Fin.prod_univ_succ, mul_smul_comm]
abbrev matrices : GaugeSystem Λ A (ι × ι) := (ofHodge (.ofSign ι 1)).hom S
theorem exists_kernel_eq_span :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (T : GaugeSystem Λ A κ)
      (Φ : Matrix κ (ι × ι) ℝ), (∀ m, Φ *ᵥ vec m = 0 ↔ m ∈ span ℝ (range (S.π · - 1))) ∧
        ∀ γ, T.π γ * Φ = Φ * S.matrices.π γ := by
  let d (δ) := vec (S.π δ - 1)
  have image (γ δ) : S.matrices.π γ *ᵥ d δ = vec (S.π (γ * δ) - S.π γ) := by
    simp [d, onMatrices, kronecker_mulVec_vec, mul_sub, -vec_sub]
  have mem_iff (m) : vec m ∈ span ℝ (range d) ↔ m ∈ span ℝ (range (S.π · - 1)) := by
    simp [d, ← range_comp', ← apply_mem_span_image_iff_mem_span (vecEquiv ι ℝ).injective]
  have integral (γ δ i) : (S.matrices.π γ *ᵥ d δ) i ∈ (Int.castRingHom ℝ).range :=
    image γ δ ▸ sub_mem (S.integral ..) (S.integral ..)
  have stable (γ δ) : S.matrices.π γ *ᵥ d δ ∈ span ℝ (range d) := by
    rw [image, mem_iff, ← sub_sub_sub_cancel_right _ _ 1]
    exact sub_mem (subset_span ⟨_, rfl⟩) (subset_span ⟨_, rfl⟩)
  obtain ⟨n, χ, Ψ, kernel, equivariant⟩ := exists_mulVec_eq_zero_iff_mem_span
    (forall_mem_range.2 <| integral ·) (forall_mem_range.2 <| stable ·)
  obtain ⟨κ, _, _, e, T, T_eq⟩ := S.matrices.exists_tensorPower χ n
  refine ⟨κ, _, _, T, Ψ.submatrix e id, fun m => ?_, fun γ => ?_⟩
  · simp [← mem_iff, ← kernel, funext_iff, e.surjective.forall, mulVec]
  · rw [T_eq, submatrix_mul_equiv, equivariant]
    rfl
def variation (x : p.Y) (a b c : σ → ℂ) : Matrix ι ι ℝ :=
  (S.U x)⁻¹ * (S.θ (A x b c) + p.fderiv ℝ S.gr.K x a) * S.U x
theorem variation_hom (x a b c) : (S.hom S').variation x a b c =
    commutatorAction (S.variation x a b c, S'.variation x a b c) := by
  rw [variation, mul_assoc, inv_mul_eq_iff_eq_mul_of_invertible, hom_gr,
    HodgeLocalSystem.fderiv_hom_K, hom_θ, LinearMap.comp_apply, ← map_add]
  exact (kronecker_mul_commutatorAction (by simp [variation]) (by simp [variation, mul_assoc])).symm
variable (rigid : IsRigidForm Λ A)
include rigid
theorem θ_mulVec_eq_zero {u : p.Y → ι → ℝ} (analytic : p.Analytic ℝ u)
    (equivariant : ∀ γ y, u (γ • y) = S.gr.ρ γ *ᵥ u y)
    (deriv : ∀ y w, p.fderiv ℝ u y w = S.θ (A y w (I • w)) *ᵥ u y) (x b c) :
    S.θ (A x b c) *ᵥ u x = 0 := by
  ext i
  have weights : WellFounded (S.degree · < S.degree ·) :=
    wellFoundedOn_range.1 (finite_range S.degree).wellFoundedOn
  induction i using weights.induction generalizing x b c with | _ i lower
  let E : Matrix ι ι ℝ := diagonal fun j => if S.degree j = S.degree i then 1 else 0
  have commute (γ) : S.gr.ρ γ * E = E * S.gr.ρ γ := ext fun j l => by
    by_cases ne : S.gr.ρ γ j l = 0 <;> simp [E, ne, S.degree_eq γ j l]
  have flat (l) (lt : S.degree l < S.degree i) : ∀ x y, u x l = u y l :=
    (forall_map_eq_iff analytic (.proj l)).2 fun x w => deriv x w ▸ lower l lt ..
  let L := (mulVecBilin ℝ ℝ).flip (u x) ∘ₗ .mulLeft ℝ E ∘ₗ S.θ
  have L_eq (y b) : L b = (E * S.θ b) *ᵥ u y := by
    refine funext fun j => Finset.sum_congr rfl fun l _ => ?_
    obtain lt | le := lt_or_ge (S.degree l) (S.degree i)
    · exact congrArg _ (flat l lt x y)
    · by_cases eq : S.degree j = S.degree i <;> simp [E, eq, S.θ_eq_zero b j l, le]
  have intertwines (γ b) : S.gr.ρ γ *ᵥ L b = L (Λ γ b) :=
    calc _ = (E * (S.gr.ρ γ * S.θ b)) *ᵥ u x := by
          rw [L_eq x, mulVec_mulVec, ← mul_assoc, commute, mul_assoc]
      _ = (E * S.θ (Λ γ b)) *ᵥ u (γ • x) := by simp [S.ρ_mul_θ, equivariant, mul_assoc]
      _ = _ := (L_eq ..).symm
  have primitive (y w) : p.fderiv ℝ (E.mulVecLin <| u ·) y w = L (A y w (I • w)) := by
    rw [analytic.fderiv_map, deriv, L_eq y, mulVecLin_apply, mulVec_mulVec]
  have zero : L (A x b c) = 0 := rigid S.gr L _ intertwines (analytic.map _)
    (by simp [equivariant, commute]) primitive ..
  simpa [L_eq x, E, mulVec_diagonal, ← mulVec_mulVec] using congrFun zero i
variable [G.FiniteIndex]
theorem variation_mulVec_of_invariant {v : ι → ℝ} (invariant : ∀ γ, S.π γ *ᵥ v = v) (x a b c) :
    S.variation x a b c *ᵥ v = 0 := by
  let u (y) := S.U y *ᵥ v
  have analytic : p.Analytic ℝ u := fun y => (S.analyticAt y).mulVec analyticAt_const
  have equivariant (γ : G) (y) : u (γ • y) = S.gr.ρ γ *ᵥ u y := by
    rw [mulVec_mulVec, ← S.U_smul, ← mulVec_mulVec, invariant]
  have deriv (y w) := calc p.fderiv ℝ u y w
    _ = p.fderiv ℝ S.U y w *ᵥ v := S.analyticAt.fderiv_map ((mulVecBilin ℝ ℝ).flip v) y w
    _ = S.θ (A y w (I • w)) *ᵥ u y := by rw [S.fderiv_U, mulVec_mulVec]
  have killed := S.θ_mulVec_eq_zero rigid analytic equivariant deriv
  have constant : ∀ y y', u y = u y' :=
    (forall_eq_iff_fderiv_eq_zero analytic).2 (by simp [deriv, killed])
  have fixed (γ) : S.gr.ρ γ *ᵥ u x = u x := by rw [← equivariant, constant]
  simp [variation, ← mulVec_mulVec, add_mulVec, killed, S.gr.fderiv_K_mulVec_of_invariant fixed, u]
theorem variation_mem_span (x a b c) : S.variation x a b c ∈ span ℝ (range (S.π · - 1)) := by
  obtain ⟨κ, _, _, T, Φ, kernel, intertwines⟩ := S.exists_kernel_eq_span
  let E := S.matrices
  have commutes : Φ * E.variation x a b c = T.variation x a b c * Φ := by
    simpa [E.variation_hom, add_mulVec, kronecker_mulVec_vec, ← vec_add, neg_add_eq_zero] using
      (E.hom T).variation_mulVec_of_invariant rigid
        (fun γ => onMatrices_mulVec_vec_of_mul_eq (intertwines γ)) x a b c
  have invariant (γ) : T.π γ *ᵥ Φ *ᵥ vec 1 = Φ *ᵥ vec 1 := by
    rw [mulVec_mulVec, intertwines]
    simpa [onMatrices, ← mulVec_mulVec, kronecker_mulVec_vec, mulVec_sub, sub_eq_zero] using
      (kernel _).2 (subset_span ⟨γ, rfl⟩)
  rw [← kernel]
  calc Φ *ᵥ vec (S.variation x a b c) = Φ *ᵥ E.variation x a b c *ᵥ vec 1 := by
        rw [variation_hom]
        simp [variation, RiemannDomain.fderiv, Up0221_fderiv, Function.comp_def, ← mulVec_mulVec, kronecker_mulVec_vec]
    _ = T.variation x a b c *ᵥ Φ *ᵥ vec 1 := by rw [mulVec_mulVec, commutes, mulVec_mulVec]
    _ = 0 := T.variation_mulVec_of_invariant rigid invariant ..
end GaugeSystem
end UniversalCover
end
end

-- Lib.Hermitian.HodgeSys.NearlyHodge
section
open Matrix Metric Real Set Topology SeveralVariables
open scoped Kronecker Matrix.Norms.Operator
variable {ι : Type} [Fintype ι] {k T N N' : ℕ} {H H' : ℂ → Matrix ι ι ℝ}
variable (k T H) in
def IsNearlyHodge : Prop :=
  ∃ K H₀, (∀ u ∈ ball 0 1, IsHodgeMetricAt k K H₀ u) ∧
    (∀ u ∈ closedBall 0 2⁻¹, IsComparable ((1 + ‖u‖) ^ k) (H₀ 0) (H₀ u)) ∧
    ∀ u ∈ closedBall 0 2⁻¹, IsComparable ((1 + (T : ℝ)⁻¹) ^ k) (H u) (H₀ u)
namespace IsNearlyHodge
variable [DecidableEq ι] (h : IsNearlyHodge k T H)
include h
theorem inv_kronecker (h' : IsNearlyHodge k T H') :
    IsNearlyHodge (4 * k) T fun u ↦ (H u)⁻¹ ⊗ₖ H' u := by
  obtain ⟨⟨K, H₀, hodge, slow, close⟩, K', H₀', hodge', slow', close'⟩ := And.intro h h'
  have square {a : ℝ} (ha : 1 ≤ a) : a ^ k * a ^ k ≤ a ^ (4 * k) :=
    pow_add a k k ▸ pow_le_pow_right₀ ha (by omega)
  exact ⟨_, _, fun u hu ↦ (hodge u hu).inv.kronecker (hodge' u hu),
    fun u hu ↦ ((slow u hu).inv.kronecker (slow' u hu)).mono (square (by simp)),
    fun u hu ↦ ((close u hu).inv.kronecker (close' u hu)).mono (square (by simp))⟩
omit [DecidableEq ι] in
theorem isComparable {u : ℂ} (hu : u ∈ closedBall 0 2⁻¹) : IsComparable (6 ^ k) (H u) (H 0) := by
  obtain ⟨K, H₀, -, slow, close⟩ := h
  refine (((close u hu).trans (slow u hu).symm).trans (close 0 (by simp)).symm).mono ?_
  have error : 1 + (T : ℝ)⁻¹ ≤ 2 := by linarith [T.cast_inv_le_one (α := ℝ)]
  calc _ ≤ (2 ^ k * (1 + 2⁻¹) ^ k * 2 ^ k : ℝ) := by
        grw [error, error, mem_closedBall_zero_iff.1 hu]
    _ = 6 ^ k := by norm_num [← mul_pow]
theorem isNearlySuperharmonic_tensorPower {r : ℕ} {v : (Fin r → ι) → ℝ} (ne : v ≠ 0) {ε η c : ℝ}
    (hε : 0 ≤ ε) (small : ε * (4 ^ r * k : ℕ) ≤ 1)
    (hη : (T : ℝ)⁻¹ ≤ η) (hc : 0 ≤ c) :
    IsNearlySuperharmonic η fun u ↦ c * (v ⬝ᵥ (H u).tensorPower (Fin r) *ᵥ v) ^ (-ε) := by
  let g (Q : Matrix ι ι ℝ) := c * (v ⬝ᵥ Q.tensorPower (Fin r) *ᵥ v) ^ (-ε)
  have g_le {Q Q' : Matrix ι ι ℝ} {b : ℝ} (near : IsComparable b Q Q') :
      g Q' ≤ (b ^ r) ^ ε * g Q := by
    unfold g
    grw [(near.tensorPower r).rpow_neg_le ne hε, mul_left_comm]
  obtain ⟨K, H₀, hodge, slow, close⟩ := h
  set a := 1 + (T : ℝ)⁻¹
  refine ⟨fun u ↦ ((a ^ k) ^ r) ^ ε * g (H₀ u), fun u hu ↦
    ⟨?superharmonic, g_le (close u hu).symm, ?slow⟩⟩
  case superharmonic =>
    obtain ⟨_, power⟩ := IsHodgeMetricAt.tensorPower hodge r
    replace power :=
      (isOpen_ball.eventually_mem (closedBall_subset_ball (by norm_num) hu)).mono power
    have nonpos := IsHodgeMetricAt.leviFormDiag_rpow_nonpos power 1 ne hε small
    simp only [SuperharmonicAt, g, ← mul_assoc, leviFormDiag_const_mul]
    exact ⟨contDiffAt_const.mul (power.self_of_nhds.analyticAt_rpow ne _).contDiffAt,
      mul_nonpos_of_nonneg_of_nonpos (by positivity) nonpos⟩
  case slow =>
    have near : IsComparable (a ^ k * (1 + ‖u‖) ^ k) (H 0) (H₀ u) :=
      (close 0 (by simp)).trans (slow u hu)
    have pos : 0 < v ⬝ᵥ (H 0).tensorPower (Fin r) *ᵥ v :=
      (near.left.tensorPower r).dotProduct_mulVec_pos ne
    set w := 1 + ‖u‖ + η
    have error : a ≤ w := by linarith [norm_nonneg u]
    have rate : 1 + ‖u‖ ≤ w := le_add_of_nonneg_right (hη.trans' (by positivity))
    have one_le : 1 ≤ w := rate.trans' (by simp)
    have factors := calc (a ^ k) ^ r * (a ^ k * (1 + ‖u‖) ^ k) ^ r
      _ ≤ (w ^ k) ^ r * (w ^ k * w ^ k) ^ r := by gcongr
      _ = w ^ (3 * r * k) := by ring
      _ ≤ w ^ (4 ^ r * k) := by grw [← Nat.mul_le_pow (show 4 ≠ 1 by norm_num), Nat.le_succ 3]
    calc ((a ^ k) ^ r) ^ ε * g (H₀ u) ≤ (w ^ (4 ^ r * k)) ^ ε * g (H 0) := by
          grw [g_le near, ← mul_assoc, ← mul_rpow (by positivity) (by positivity), factors]
      _ = w ^ (ε * (4 ^ r * k : ℕ)) * g (H 0) := by
        rw [mul_comm ε, rpow_natCast_mul (by positivity)]
      _ ≤ w * g (H 0) := by grw [small, rpow_one]
end IsNearlyHodge
variable {Γ X : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X] [DecidableEq ι]
  {τ τ' : Γ →* Matrix ι ι ℤ} {H H' : X → Matrix ι ι ℝ} {𝒟 : (ℂ → X) → Prop}
  {𝓐 : Subgroup (GL ι ℤ)}
theorem Matrix.IsComparable.inv_kronecker {Q Q' : Matrix ι ι ℝ} {a a' : GL ι ℤ} {c c' : ℝ}
    (h : IsComparable c Q (gramCols 1 a.1)) (h' : IsComparable c' Q' (gramCols 1 a'.1)) :
    IsComparable (c * c') (Q⁻¹ ⊗ₖ Q') (gramCols 1 (a⁻¹.1ᵀ ⊗ₖ a'.1)) := by
  simpa [← gramCols_kronecker] using h.inv.kronecker h'
variable (k T N τ H 𝒟 𝓐) in
structure IsNearlyHodgeMetric : Prop where
  continuous : Continuous H
  posDef x : (H x).PosDef
  invariant γ x : (H (γ • x)).gramCols (τ γ) = H x
  disc c : 𝒟 c → IsNearlyHodge k T (H ∘ c) ∧ ∃ a ∈ 𝓐, IsComparable N (H (c 0)) (gramCols 1 a.1)
namespace IsNearlyHodgeMetric
variable (metric : IsNearlyHodgeMetric k T N τ H 𝒟 𝓐) {p p' : X} {c : ℝ}
include metric
theorem comp {G Y : Type} [Group G] [TopologicalSpace Y] [MulAction G Y] {f : Y → X}
    (hf : Continuous f) {ρ : G →* Γ} (equivariant : ∀ γ y, f (γ • y) = ρ γ • f y)
    {𝒟' : (ℂ → Y) → Prop} (maps : ∀ c, 𝒟' c → 𝒟 (f ∘ c)) :
    IsNearlyHodgeMetric k T N (τ.comp ρ) (H ∘ f) 𝒟' 𝓐 where
  continuous := metric.continuous.comp hf
  posDef _ := metric.posDef _
  invariant γ y := by simpa [equivariant] using metric.invariant (ρ γ) (f y)
  disc c hc := metric.disc _ (maps c hc)
theorem hom (metric' : IsNearlyHodgeMetric k T N τ' H' 𝒟 𝓐) (hN : (N * N : ℝ) ≤ N') :
    IsNearlyHodgeMetric (4 * k) T N' (τ.onMatrices τ') (fun x ↦ (H x)⁻¹ ⊗ₖ H' x) 𝒟 ⊤ where
  continuous :=
    have inverse := metric.continuous.matrix_inv fun _ ↦ (metric.posDef _).det_pos.ne'
    continuous_matrix fun _ _ ↦ (inverse.matrix_elem ..).mul (metric'.continuous.matrix_elem ..)
  posDef _ := (metric.posDef _).inv.kronecker (metric'.posDef _)
  invariant γ x := (gramCols_kronecker _ _ (τ.toHomUnits γ) _).trans
    (have eqStep1 := metric.invariant γ x; have eqStep2 := metric'.invariant γ x; congr(($eqStep1)⁻¹ ⊗ₖ ($eqStep2)))
  disc c hc := by
    obtain ⟨hodge, a, -, frame⟩ := metric.disc c hc
    obtain ⟨hodge', a', -, frame'⟩ := metric'.disc c hc
    exact ⟨hodge.inv_kronecker hodge',
      (((isUnit_transpose _).2 a⁻¹.isUnit).kronecker a'.isUnit).unit, trivial,
      (frame.inv_kronecker frame').mono hN⟩
theorem isComparable_smul (near : IsComparable c (H p) (H p')) (g : Γ) :
    IsComparable c (H (g • p)) (H (g • p')) := by
  simpa only [← metric.invariant g⁻¹ (g • _), inv_smul_smul] using!
    near.of_gramCols_eq (a := τ.toHomUnits g⁻¹) rfl
theorem isComparable_pow_smul {g : Γ} (near : IsComparable c (H p) (H (g • p))) (k : ℕ) :
    IsComparable (c ^ k) (H p) (H (g ^ k • p)) := by
  induction k with
  | zero => simpa using .refl (metric.posDef p) le_rfl
  | succ k ih => simpa only [pow_succ, mul_smul] using ih.trans (metric.isComparable_smul near _)
theorem dotProduct_vec_le {g : Γ} (near : IsComparable c (H p') (H (g • p))) :
    (↑) ∘ vec (τ g) ⬝ᵥ ((H p)⁻¹ ⊗ₖ H p') *ᵥ (↑) ∘ vec (τ g) ≤ c * Fintype.card ι := by
  have isometry : (↑) ∘ vec (τ g) ⬝ᵥ ((H p)⁻¹ ⊗ₖ H (g • p)) *ᵥ (↑) ∘ vec (τ g) =
      Fintype.card ι := by
    rw [← vec_map, (metric.posDef p).vec_dotProduct_kronecker, ← gramCols, metric.invariant,
      nonsing_inv_mul _ (metric.posDef p).det_pos.ne'.isUnit, trace_one]
  simpa [← isometry] using (IsComparable.refl (metric.posDef p).inv le_rfl).kronecker_le near _
end IsNearlyHodgeMetric
end

-- Lib.Curve.Divisor.Basic
section
open IntermediateField Module Polynomial WithZero
noncomputable section
theorem Finsupp.finsum_single_apply {α M : Type*} [AddCommMonoid M] {n : α → M}
    (hn : n.support.Finite) (a : α) : (∑ᶠ b, single b (n b)) a = n a := by
  have finite : (fun b ↦ single b (n b)).support.Finite := by simpa [Function.support] using hn
  rw [← applyAddHom_apply, AddMonoidHom.map_finsum _ finite, finsum_eq_single _ a] <;> simp_all
namespace Curve
variable {k K : Type*} [Field k] [Field K] [Algebra k K]
namespace Divisor
variable {D E : Divisor k K} {f g : K}
theorem mem_sections : f ∈ D.sections ↔ ∀ P : Place k K, P.1 f ≤ exp (D P) := Iff.rfl
@[simp] theorem one_mem_sections_iff : 1 ∈ D.sections ↔ 0 ≤ D :=
  forall_congr' fun P ↦ by simp [← exp_zero]
theorem sections_mono (hDE : D ≤ E) : D.sections ≤ E.sections :=
  fun _ hf P ↦ (hf P).trans (exp_le_exp.mpr (hDE P))
theorem pow_mem_sections (hf : f ∈ D.sections) (n : ℕ) : f ^ n ∈ (n • D).sections := fun P ↦ by
  rw [map_pow, Finsupp.smul_apply, exp_nsmul]
  exact pow_le_pow_left' (hf P) n
theorem mul_mem_sections (hf : f ∈ D.sections) (hg : g ∈ E.sections) :
    f * g ∈ (D + E).sections := by
  intro P
  rw [map_mul, Finsupp.add_apply, exp_add]
  exact mul_le_mul' (hf P) (hg P)
theorem mem_sections_sub_single {P : Place k K} (hf : f ∈ D.sections) (ne : P.1 f ≠ exp (D P)) :
    f ∈ (D - Finsupp.single P 1).sections := by
  intro Q
  rcases eq_or_ne Q P with rfl | hQ
  · simpa using lt_exp_iff_le_exp_sub_one.1 ((hf Q).lt_of_ne ne)
  · simpa [hQ] using hf Q
theorem single_le (hD : 0 ≤ D) {P : Place k K} {n : ℤ} (le : n ≤ D P) : .single P n ≤ D :=
  fun Q ↦ by
    obtain rfl | ne := eq_or_ne P Q
    · simpa
    · simpa [ne] using hD Q
theorem exists_add_single_le (lt : D < E) : ∃ P, D + .single P 1 ≤ E :=
  have ⟨P, (hP : D P < E P)⟩ := (Finsupp.lt_def.1 lt).2
  ⟨P, le_sub_iff_add_le'.1 (single_le (sub_nonneg.2 lt.le) (sub_pos.2 hP))⟩
@[simp] theorem deg_single (P : Place k K) (n : ℤ) : deg (Finsupp.single P n) = n * P.deg :=
  Finsupp.weight_single ..
theorem deg_eq_sum (D : Divisor k K) : D.deg = ∑ P ∈ D.support, D P * P.deg := rfl
theorem deg_nonneg (hD : 0 ≤ D) : 0 ≤ D.deg := by
  rw [deg_eq_sum]
  exact Finset.sum_nonneg fun P _ ↦ mul_nonneg (hD P) (Int.natCast_nonneg P.deg)
theorem deg_mono (hDE : D ≤ E) : D.deg ≤ E.deg :=
  (monotone_iff_map_nonneg deg).2 (fun _ ↦ deg_nonneg) hDE
end Divisor
theorem poles_nonneg (f : K) : 0 ≤ poles k f :=
  negPart_nonneg _
variable [IsFunctionField k K]
instance (P : Place k K) : FiniteDimensional k P.ResidueField := by
  have : Algebra.EssFiniteType k P.ResidueField := .comp k P.ring _
  suffices Algebra.IsAlgebraic k P.ResidueField from Algebra.finite_of_essFiniteType_of_isAlgebraic
  refine ⟨fun y ↦ by_contra fun hy ↦ IsDiscreteValuationRing.not_a_field P.ring ?_⟩
  have dim : Algebra.trdeg k P.ring ≤ 1 :=
    (trdeg_le_of_injective (IsScalarTower.toAlgHom ..) Subtype.val_injective).trans_eq
      (IsFunctionField.trdeg_eq k K)
  rw [← IsLocalRing.ker_residue, ← RingHom.injective_iff_ker_eq_bot]
  exact (IsScalarTower.toAlgHom k P.ring P.ResidueField).injective_of_algebraicIndependent
    (y := ![y]) (by simpa) (fun _ ↦ IsLocalRing.residue_surjective _) (mod_cast dim)
open KaehlerDifferential in
theorem Place.span_D_eq_top [PerfectField k] (P : Place k K) {u : P.ring} (hu : P.ord u = 1) :
    Submodule.span P.ring (Set.range fun _ : Unit ↦ D k P.ring u) = ⊤ := by
  have : IsLocalHom (algebraMap P.ring P.ResidueField) :=
    inferInstanceAs (IsLocalHom (IsLocalRing.residue P.ring))
  refine span_range_D_eq_top_of_separates_tangents (F := P.ResidueField) fun δ kills ↦ ?_
  have : Algebra.FormallyUnramified k (P.ring ⧸ Ideal.span {u}) := by
    rw [← P.maximalIdeal_eq_span hu]
    exact .of_isSeparable k P.ResidueField
  exact δ.eq_zero_of_formallyUnramified_span (s := {u}) (by simp [P.maximalIdeal_eq_span hu])
    (by simpa using kills ())
theorem Place.isLocalCoordinates [PerfectField k] (P : Place k K) {u : K} (hu : P.ord u = 1) :
    FunctionField.IsLocalCoordinates
      (ValuationSubring.IsOver.toSubalgebra P.algebraMap_mem_ring) fun _ : Unit ↦ u where
  essFiniteType := P.essFiniteType
  isFractionRing := inferInstanceAs (IsFractionRing P.ring K)
  independent := algebraicIndependent_unique_type_iff.2 (P.transcendental_of_ord_ne_zero (by omega))
  mem _ := P.mem_ring_of_ord_eq_one hu
  span_eq_top := P.span_D_eq_top hu
theorem Place.deg_pos (P : Place k K) : 0 < P.deg :=
  Module.finrank_pos
theorem Divisor.exists_lt_deg_add_single (D : Divisor k K) (P : Place k K) (N : ℤ) :
    ∃ m : ℕ, N < (D + Finsupp.single P (m : ℤ)).deg := by
  obtain ⟨m, large⟩ : ∃ m : ℕ, N - D.deg < m • (P.deg : ℤ) :=
    exists_lt_nsmul (mod_cast P.deg_pos) _
  exact ⟨m, by simpa [sub_lt_iff_lt_add'] using large⟩
variable (k K) in
theorem Divisor.exists_lt_deg (N : ℤ) : ∃ D : Divisor k K, N < D.deg :=
  let ⟨_, large⟩ := exists_lt_deg_add_single 0 (Classical.arbitrary _) N
  ⟨_, large⟩
theorem Place.deg_eq_one [IsAlgClosed k] (P : Place k K) : P.deg = 1 :=
  Module.finrank_of_bijective_algebraMap IsAlgClosed.algebraMap_bijective_of_isIntegral
theorem Divisor.deg_eq_degree [IsAlgClosed k] (D : Divisor k K) : D.deg = D.degree := by
  simp [Divisor.deg_eq_sum, Place.deg_eq_one, Finsupp.degree_apply]
theorem Divisor.deg_filter [IsAlgClosed k] (D : Divisor k K) (p : Place k K → Prop)
    [DecidablePred p] : Divisor.deg (D.filter p) = ∑ᶠ (P : Place k K) (_ : p P), D P := by
  rw [Divisor.deg_eq_degree, Finsupp.degree_apply,
    ← finsum_eq_sum_of_support_subset _ (Finsupp.fun_support_eq _).subset]
  simp only [Finsupp.filter_apply, finsum_eq_if]
theorem Divisor.apply_le_deg {D : Divisor k K} (hD : 0 ≤ D) (P : Place k K) : D P ≤ D.deg := by
  grw [← deg_mono (single_le hD le_rfl), deg_single]
  exact le_mul_of_one_le_right (hD P) (mod_cast P.deg_pos)
theorem Divisor.card_support_le_deg {D : Divisor k K} (hD : 0 ≤ D) : D.support.card ≤ D.deg := by
  have pos (P) (hP : P ∈ D.support) : 1 ≤ D P * P.deg :=
    mul_pos ((hD P).lt_of_ne' (Finsupp.mem_support_iff.1 hP)) (mod_cast P.deg_pos)
  simpa [deg_eq_sum] using D.support.card_nsmul_le_sum _ 1 pos
theorem Divisor.eq_of_le_of_deg_le {D D' : Divisor k K} (le : D ≤ D') (deg_le : D'.deg ≤ D.deg) :
    D = D' :=
  le.antisymm <| sub_nonpos.1 fun P ↦
    (apply_le_deg (sub_nonneg.2 le) P).trans (by simpa using deg_le)
theorem Divisor.exists_eq_single_of_deg_eq_one {D : Divisor k K} (effective : 0 ≤ D)
    (hD : D.deg = 1) : ∃ Q : Place k K, Q.deg = 1 ∧ D = Finsupp.single Q 1 := by
  obtain ⟨Q, le⟩ := exists_add_single_le (effective.lt_of_ne fun eq ↦ by simp [← eq] at hD)
  rw [zero_add] at le
  obtain rfl : Finsupp.single Q 1 = D := eq_of_le_of_deg_le le (by simpa [hD] using! Q.deg_pos)
  exact ⟨Q, by simpa using hD, rfl⟩
namespace Divisor
variable {S : Set (Place k K)}
omit [IsFunctionField k K]
variable (S) in
def ofSet : Divisor k K := ∑ᶠ P ∈ S, .single P 1
open Classical in
theorem ofSet_apply (hS : S.Finite) (P) : ofSet S P = if P ∈ S then 1 else 0 := by
  simp [ofSet, finsum_mem_eq_finite_toFinset_sum _ hS, Finsupp.single_apply]
open Classical in
@[simp]
theorem ofSet_coe_apply (T : Finset (Place k K)) (P) :
    ofSet (T : Set (Place k K)) P = if P ∈ T then 1 else 0 := by
  simp [ofSet_apply]
@[simp]
theorem ofSet_empty : ofSet (∅ : Set (Place k K)) = 0 := finsum_mem_empty
@[simp]
theorem ofSet_nonneg : 0 ≤ ofSet S :=
  finsum_nonneg fun _ ↦ finsum_nonneg fun _ ↦ by simp
theorem deg_ofSet [IsFunctionField k K] [IsAlgClosed k] (hS : S.Finite) :
    (ofSet S).deg = S.ncard := by
  simp [ofSet, finsum_mem_eq_finite_toFinset_sum _ hS, Place.deg_eq_one,
    Set.ncard_eq_toFinset_card _ hS]
end Divisor
variable (k) in
theorem finite_support_ord (f : K) : (Function.support fun P : Place k K ↦ P.ord f).Finite := by
  refine ((finite_setOf_one_lt_valuation f).union (finite_setOf_one_lt_valuation f⁻¹)).subset
    fun P (hP : P.ord f ≠ 0) ↦ ?_
  show 1 < P.1 f ∨ 1 < P.1 f⁻¹
  simpa only [P.one_lt_valuation_iff, P.1.ord_inv, neg_lt_zero] using hP.lt_or_gt
variable {f g : K}
@[simp] theorem div_apply (f : K) (P : Place k K) : div k f P = P.ord f :=
  Finsupp.finsum_single_apply (finite_support_ord k f) P
theorem poles_apply (f : K) (P : Place k K) : poles k f P = max (-P.ord f) 0 := by
  simp [poles, negPart_def]
theorem exp_poles (f : K) (P : Place k K) : exp (poles k f P) = max (P.1 f) 1 := by
  obtain rfl | hf := eq_or_ne f 0
  · simp [poles_apply]
  · rw [poles_apply, P.valuation_eq_exp_neg_ord hf]
    exact Monotone.map_max fun _ _ ↦ exp_le_exp.2
theorem div_mul (hf : f ≠ 0) (hg : g ≠ 0) : div k (f * g) = div k f + div k g := by
  ext P
  simp [P.1.ord_mul hf hg]
@[simp] theorem div_inv (f : K) : div k f⁻¹ = -div k f := by
  ext P
  simp
theorem Divisor.finite_setOf_valuation_ne (D : Divisor k K) (hf : f ≠ 0) :
    {P : Place k K | P.1 f ≠ exp (D P)}.Finite :=
  (div k f + D).support.finite_toSet.subset fun P hP ↦ by
    simpa [P.valuation_eq_exp_neg_ord hf, neg_eq_iff_add_eq_zero] using hP
variable (k) in
theorem eventually_value_ne_zero [IsAlgClosed k] (hf : f ≠ 0) :
    ∀ᶠ P : Place k K in .cofinite, P.value f ≠ 0 :=
  have unit : ∀ᶠ P : Place k K in .cofinite, P.1 f = 1 := Divisor.finite_setOf_valuation_ne 0 hf
  unit.mono fun P ↦ P.value_ne_zero P.deg_eq_one
theorem mem_sections_poles (f : K) : f ∈ (poles k f).sections :=
  fun P ↦ (le_max_left _ _).trans (exp_poles f P).ge
theorem eventually_mem_sections (f : K) : ∀ᶠ D : Divisor k K in Filter.atTop, f ∈ D.sections :=
  (Filter.eventually_ge_atTop _).mono fun _ le ↦ Divisor.sections_mono le (mem_sections_poles f)
theorem poles_le_of_mem_sections {D : Divisor k K} (hD : 0 ≤ D) (hf : f ∈ D.sections) :
    poles k f ≤ D :=
  fun P ↦ exp_le_exp.1 ((exp_poles f P).trans_le (max_le (hf P) (exp_le_exp.2 (hD P))))
theorem eventually_mem_sections_smul_poles {t : K}
    (hf : ∀ P : Place k K, P.1 t ≤ 1 → P.1 f ≤ 1) :
    ∀ᶠ n : ℕ in Filter.atTop, f ∈ (n • poles k t).sections := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (poles k f).deg] with n large P
  obtain finite | pole := le_or_gt (P.1 t) 1
  · exact (hf P finite).trans (exp_le_exp.2 (nsmul_nonneg (poles_nonneg t) n P))
  · grw [mem_sections_poles f P, exp_le_exp, Divisor.apply_le_deg (poles_nonneg f), large]
    exact le_mul_of_one_le_right n.cast_nonneg (by grind [poles_apply, P.one_lt_valuation_iff])
namespace Divisor
variable {D E : Divisor k K}
theorem mul_mem_sections_iff (hf : f ≠ 0) : f * g ∈ D.sections ↔ g ∈ (div k f + D).sections :=
  forall_congr' fun P ↦ by
    rw [mul_comm, P.valuation_mul_le_exp_iff hf, Finsupp.add_apply, div_apply]
theorem mem_sections_iff_div_add_nonneg (hf : f ≠ 0) : f ∈ D.sections ↔ 0 ≤ div k f + D := by
  rw [← one_mem_sections_iff, ← mul_mem_sections_iff hf, mul_one]
theorem sections_neg_single (P : Place k K) : sections (-.single P 1) = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun f hf ↦ by_contra fun f_ne ↦ ?_
  have algebraic : IsAlgebraic k f :=
    isAlgebraic_iff_valuation_le_one.2 (sections_mono (E := 0) (by simp) hf)
  simpa [P.ord_eq_zero_of_isAlgebraic algebraic] using (P.valuation_le_exp_iff f_ne).1 (hf P)
end Divisor
variable (k K) in
def repartitions : Submodule K (Place k K → K) where
  carrier := {α | ∀ᶠ P : Place k K in .cofinite, P.1 (α P) ≤ 1}; add_mem' hα hβ := by
    rw [Set.mem_ofPred_eq] at *
    filter_upwards [hα, hβ] with P using P.1.map_add_le
  zero_mem' := by simp
  smul_mem' f α hα := by
    rw [Set.mem_ofPred_eq] at *
    filter_upwards [eventually_valuation_le_one k f, hα] with P using P.ring.mul_mem f (α P)
theorem Divisor.mem_repartitions (D : Divisor k K) {α : Place k K → K}
    (bounded : ∀ P, P.1 (α P) ≤ exp (D P)) : α ∈ repartitions k K :=
  D.support.eventually_cofinite_notMem.mono fun P zero ↦ by
    simpa [Finsupp.notMem_support_iff.1 zero] using bounded P
namespace Repartition
def principal : K →ₗ[K] repartitions k K :=
  LinearMap.codRestrict _ (LinearMap.pi fun _ ↦ .id) (eventually_valuation_le_one k (K := K))
@[simp] theorem principal_apply (f : K) (P : Place k K) : (principal f).1 P = f := rfl
def oneOn (S : Set (Place k K)) : repartitions k K :=
  ⟨S.indicator 1, Filter.Eventually.of_forall (f := .cofinite) fun P ↦ by
    by_cases hP : P ∈ S <;> simp [hP]⟩
open Classical in
@[simp] theorem oneOn_apply (S : Set (Place k K)) (P : Place k K) :
    (oneOn S).1 P = if P ∈ S then 1 else 0 := rfl
end Repartition
namespace Divisor
open Repartition LinearMap
variable {D E : Divisor k K}
def boundedRepartitions (D : Divisor k K) : Submodule k (repartitions k K) where
  carrier := {α | ∀ P : Place k K, P.1 (α.1 P) ≤ exp (D P)}; add_mem' hα hβ P := P.1.map_add_le (hα P) (hβ P)
  zero_mem' P := by simp
  smul_mem' a α hα P := (P.valuation_smul_le a _).trans (hα P)
theorem boundedRepartitions_mono (hDE : D ≤ E) : D.boundedRepartitions ≤ E.boundedRepartitions :=
  fun _ hα P ↦ (hα P).trans (exp_le_exp.mpr (hDE P))
@[simp] theorem principal_mem_boundedRepartitions :
    principal f ∈ D.boundedRepartitions ↔ f ∈ D.sections := .rfl
theorem smul_mem_boundedRepartitions (hf : f ∈ D.sections) {α : repartitions k K}
    (hα : α ∈ E.boundedRepartitions) :
    f • α ∈ (D + E).boundedRepartitions := fun P ↦ by
  simpa [exp_add] using mul_le_mul' (hf P) (hα P)
theorem smul_oneOn_mem_boundedRepartitions {S : Set (Place k K)} :
    f • oneOn S ∈ D.boundedRepartitions ↔ ∀ P ∈ S, P.1 f ≤ exp (D P) :=
  forall_congr' fun P ↦ by by_cases hP : P ∈ S <;> simp [hP]
theorem eventually_mem_boundedRepartitions (α : repartitions k K) :
    ∀ᶠ D : Divisor k K in Filter.atTop, α ∈ D.boundedRepartitions := by
  have zero : ∀ᶠ P in .cofinite, poles k (α.1 P) P = 0 := by
    filter_upwards [α.2] with P regular
    simpa [poles_apply] using P.valuation_le_one_iff.1 regular
  filter_upwards [Filter.eventually_ge_atTop (Finsupp.ofSupportFinite _ zero)] with D le
  exact boundedRepartitions_mono le fun P ↦ mem_sections_poles (α.1 P) P
abbrev polarParts (D E : Divisor k K) : Submodule k (repartitions k K ⧸ D.boundedRepartitions) :=
  E.boundedRepartitions.map D.boundedRepartitions.mkQ
theorem rank_polarParts_single (D : Divisor k K) (P : Place k K) :
    Module.rank k (polarParts D (D + .single P 1)) = P.deg := by
  obtain ⟨u, hu : P.1 u = exp (D P + 1)⟩ := P.2.1 _
  let ι := (IsScalarTower.toAlgHom k P.ring K).toLinearMap
  let scale := D.boundedRepartitions.mkQ ∘ₗ (mulLeft k u ∘ₗ ι).smulRight (oneOn {P})
  have range_eq : range scale = polarParts D (D + .single P 1) := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      exact Submodule.mem_map_of_mem
        (smul_oneOn_mem_boundedRepartitions.2 (by simpa [ι, hu] using P.mem_ring_iff.1 x.2))
    ·
      rintro _ ⟨α, hα, rfl⟩
      obtain ⟨x, hx⟩ : u ∣ α.1 P := (P.ne_zero_of_valuation_eq hu).isUnit.dvd
      have regular : P.1 x ≤ 1 := by simpa [hx, hu] using hα P
      refine ⟨⟨x, regular⟩, (Submodule.Quotient.eq _).2 fun Q ↦ ?_⟩
      obtain rfl | ne := eq_or_ne Q P
      · simp [ι, hx]
      · simpa [ne] using hα Q
  have ker_eq : ker scale = (IsLocalRing.maximalIdeal P.ring).restrictScalars k := by
    ext x
    calc scale x = 0 ↔ P.1 (u * x) ≤ exp (D P) := by
          simp [scale, ι, smul_oneOn_mem_boundedRepartitions]
      _ ↔ P.1 x < 1 := by simp [hu, ← lt_mul_exp_iff_le]
      _ ↔ x ∈ IsLocalRing.maximalIdeal P.ring := P.1.mem_maximalIdeal_iff.symm
  rw [← range_eq, ← scale.quotKerEquivRange.rank_eq, ker_eq]
  exact (finrank_eq_rank k P.ResidueField).symm
open Submodule in
theorem rank_polarParts_add {F : Divisor k K} (hDE : D ≤ E) (hEF : E ≤ F) :
    Module.rank k (polarParts D F) = Module.rank k (polarParts E F) +
      Module.rank k (polarParts D E) := by
  let q := factor (boundedRepartitions_mono hDE)
  have map_eq : (polarParts D F).map q = polarParts E F := by
    rw [← Submodule.map_comp, factor_comp_mk]
  have ker_eq : ker q = polarParts D E := ker_mapQ ..
  rw [← q.rank_map_add_rank_inf_ker, map_eq, ker_eq,
    inf_eq_right.2 (map_mono (boundedRepartitions_mono hEF))]
theorem rank_polarParts (hDE : D ≤ E) : Module.rank k (polarParts D E) = (E - D).deg.toNat := by
  induction deg_eq : (E - D).deg.toNat using Nat.strong_induction_on generalizing D with | _ n ih
  obtain rfl | lt := hDE.eq_or_lt
  · simp [polarParts, ← deg_eq]
  obtain ⟨P, le⟩ := exists_add_single_le lt
  obtain rfl : n = (E - (D + .single P 1)).deg.toNat + P.deg := by
    grind [deg_mono le, deg_single]
  rw [rank_polarParts_add (le_add_of_nonneg_right (by simp)) le, rank_polarParts_single,
    ih _ (lt_add_of_pos_right _ P.deg_pos) le rfl, Nat.cast_add]
instance (D E : Divisor k K) : FiniteDimensional k (polarParts D E) :=
  have := finite_of_rank_eq_nat (rank_polarParts (le_sup_left : D ≤ D ⊔ E))
  Submodule.finiteDimensional_of_le
    (Submodule.map_mono (boundedRepartitions_mono (le_sup_right : E ≤ D ⊔ E)))
theorem finrank_polarParts (hDE : D ≤ E) : finrank k (polarParts D E) = (E - D).deg := by
  rw [finrank_eq_of_rank_eq (rank_polarParts hDE),
    Int.toNat_of_nonneg (deg_nonneg (sub_nonneg.mpr hDE))]
def polarPart (D : Divisor k K) : K →ₗ[k] repartitions k K ⧸ D.boundedRepartitions :=
  D.boundedRepartitions.mkQ ∘ₗ principal.restrictScalars k
theorem ker_polarPart (D : Divisor k K) : ker D.polarPart = D.sections :=
  Submodule.ext fun _ ↦ Submodule.Quotient.mk_eq_zero _
instance (D : Divisor k K) : FiniteDimensional k D.sections := by
  let N : Divisor k K := -Finsupp.single (Classical.arbitrary _) 1
  have : FiniteDimensional k (ker N.polarPart) := by
    rw [ker_polarPart, sections_neg_single]
    infer_instance
  exact Submodule.finiteDimensional_of_le (S₂ := (polarParts N D).comap N.polarPart)
    fun f hf ↦ ⟨principal f, hf, rfl⟩
theorem ell_eq_zero_iff : D.ell = 0 ↔ D.sections = ⊥ :=
  Submodule.finrank_eq_zero
theorem card_le_ell_of_linearIndependent {σ : Type*} [Fintype σ] {b : σ → K}
    (independent : LinearIndependent k b) (mem : ∀ j, b j ∈ D.sections) : Fintype.card σ ≤ D.ell :=
  (independent.codRestrict _ mem).fintype_card_le_finrank (M := D.sections)
theorem ell_mono (hDE : D ≤ E) : D.ell ≤ E.ell :=
  Submodule.finrank_mono (sections_mono hDE)
theorem sections_eq_of_ell_le (hDE : D ≤ E) (hell : E.ell ≤ D.ell) : D.sections = E.sections :=
  Submodule.eq_of_le_of_finrank_le (sections_mono hDE) hell
theorem ell_sub_single_lt_iff {P : Place k K} :
    (D - Finsupp.single P 1).ell < D.ell ↔ ∃ f ∈ D.sections, P.1 f = exp (D P) := by
  contrapose!
  refine ⟨fun le f hf eq ↦ ?_,
    fun ne ↦ Submodule.finrank_mono fun f hf ↦ mem_sections_sub_single hf (ne f hf)⟩
  simpa [eq, -exp_sub] using (sections_eq_of_ell_le (by simp) le).ge hf P
@[simp] theorem ell_zero [IsIntegrallyClosedIn k K] : (0 : Divisor k K).ell = 1 := by
  have constants : (0 : Divisor k K).sections = 1 := le_antisymm
    (fun f hf ↦ Submodule.mem_one.2 (exists_algebraMap_eq_of_valuation_le_one hf)) (by simp)
  rw [ell, constants, Submodule.one_eq_span, finrank_span_singleton one_ne_zero]
end Divisor
end Curve
end
end

-- Lib.Curve.Divisor.Riemann
section
open IntermediateField IsDedekindDomain Module Polynomial WithZero
noncomputable section
namespace Curve
variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsFunctionField k K]
  {D E : Divisor k K} {t : K}
omit [IsFunctionField k K] in
theorem exists_valuation_aeval_sub_le_one (r : k⟮t⟯) :
    ∃ q : k[X], ∀ P : Place k K, 1 < P.1 t → P.1 (aeval t q - r) ≤ 1 := by
  obtain ⟨a, b, eq⟩ := (mem_adjoin_simple_iff k r.1).1 r.2
  obtain zero | ne := eq_or_ne (aeval t b) 0
  · exact ⟨0, by simp [eq, zero]⟩
  have b_ne : b ≠ 0 := ne_zero_of_map ne
  have remainder : aeval t (a / b) - r = -aeval t (a % b) / aeval t b := by
    simp [eq, EuclideanDomain.mod_eq_sub_mul_div, field]
  refine ⟨a / b, fun P pole ↦ ?_⟩
  obtain zero | ne := eq_or_ne (a % b) 0
  · simp [remainder, zero]
  rw [remainder, map_div₀, P.1.map_neg, P.valuation_aeval_of_one_lt pole b_ne,
    P.valuation_aeval_of_one_lt pole ne]
  exact div_le_one_of_le₀
    (pow_le_pow_right₀ pole.le (natDegree_le_natDegree (degree_mod_lt a b_ne).le)) zero_le
theorem IsSeparating.exists_valuation_sub_le (ht : IsSeparating k t) (α : repartitions k K)
    (D : Divisor k K) : ∃ f, ∀ P : Place k K, P.1 t ≤ 1 → P.1 (f - α.1 P) ≤ exp (D P) := by
  obtain ⟨-, finite, separable⟩ := ht
  let π : HeightOneSpectrum (integralOver k {t}) → Place k K := Place.ofPrime
  have injective : π.Injective :=
    fun _ _ eq ↦ HeightOneSpectrum.valuation_injective K (congrArg Subtype.val eq)
  obtain ⟨f, hf⟩ : ∃ f, ∀ p, (π p).1 (f - α.1 (π p)) ≤ exp (D (π p)) :=
    HeightOneSpectrum.exists_valuation_sub_le (D.hasFiniteSupport.preimage injective.injOn)
      (injective.tendsto_cofinite.eventually α.2)
  refine ⟨f, fun P hP ↦ ?_⟩
  obtain ⟨p, rfl : π p = P⟩ := P.exists_ofPrime_eq hP
  exact hf p
namespace Divisor
open Repartition LinearMap
def approximable (D : Divisor k K) : Submodule k (repartitions k K) :=
  D.boundedRepartitions ⊔ principal.range.restrictScalars k
theorem mem_approximable {α : repartitions k K} :
    α ∈ D.approximable ↔ ∃ f : K, ∀ P : Place k K, P.1 (f - α.1 P) ≤ exp (D P) := by
  rw [approximable, ← Submodule.comap_map_mkQ]
  exact Set.exists_range_iff.trans (exists_congr fun f ↦ Submodule.Quotient.eq _)
theorem approximable_mono (le : D ≤ E) : D.approximable ≤ E.approximable :=
  sup_le_sup_right (boundedRepartitions_mono le) _
theorem smul_mem_approximable {x : K} {α : repartitions k K} (hx : x ∈ E.sections)
    (hα : α ∈ D.approximable) :
    x • α ∈ (E + D).approximable := by
  obtain ⟨β, hβ, γ, hγ, rfl⟩ := Submodule.mem_sup.1 hα
  rw [smul_add]
  exact Submodule.add_mem_sup (smul_mem_boundedRepartitions hx hβ) (principal.range.smul_mem x hγ)
theorem approximable_eq_top_of_span_eq_top (ht : IsSeparating k t)
    (spans : Submodule.span k⟮t⟯ (D.sections : Set K) = ⊤) : D.approximable = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun α ↦ mem_approximable.2 ?_
  obtain ⟨f, hf⟩ := ht.exists_valuation_sub_le α D
  obtain ⟨g, hg⟩ := ht.inv.exists_valuation_sub_le α D
  obtain ⟨n, r, b, eq⟩ := Submodule.mem_span_set'.1 (spans.ge trivial : g - f ∈ _)
  choose q hq using fun i ↦ exists_valuation_aeval_sub_le_one (r i)
  let p := ∑ i, aeval t (q i) * b i
  refine ⟨f + p, fun P ↦ ?_⟩
  have bound {c : Fin n → K} (regular : ∀ i, P.1 (c i) ≤ 1) :
      P.1 (∑ i, c i * b i) ≤ exp (D P) :=
    P.1.map_sum_le fun i _ ↦ by grw [map_mul, regular, (b i).2 P, one_mul]
  obtain finite | pole := le_or_gt (P.1 t) 1
  · have small : P.1 p ≤ exp (D P) := bound fun i ↦ P.valuation_aeval_le_one finite (q i)
    simpa [sub_add_eq_add_sub] using P.1.map_add_le (hf P finite) small
  · have close : P.1 (p - (g - f)) ≤ exp (D P) := by
      simpa [p, ← eq, smul_def, sub_mul] using bound fun i ↦ hq i P pole
    convert P.1.map_add_le (hg P ((P.ring.mem_or_inv_mem t).resolve_left pole.not_ge)) close using 2
    ring
theorem eventually_span_sections_eq_top (ht : Transcendental k t) :
    ∀ᶠ D : Divisor k K in Filter.atTop, Submodule.span k⟮t⟯ (D.sections : Set K) = ⊤ := by
  have := finiteDimensional_adjoin ht
  let b := finBasis k⟮t⟯ K
  filter_upwards [Filter.eventually_all.2 fun i ↦ eventually_mem_sections (b i)] with D mem
  exact eq_top_mono (Submodule.span_mono (Set.range_subset_iff.2 mem)) b.span_eq
theorem eventually_approximable_eq_top : ∀ᶠ D : Divisor k K in Filter.atTop,
    D.approximable = ⊤ :=
  have ⟨_, ht⟩ := IsFunctionField.exists_isSeparating (k := k) (K := K)
  (eventually_span_sections_eq_top ht.1).mono fun _ ↦ approximable_eq_top_of_span_eq_top ht
instance (D : Divisor k K) : FiniteDimensional k (repartitions k K ⧸ D.approximable) := by
  obtain ⟨E, top⟩ := (eventually_approximable_eq_top (k := k) (K := K)).exists
  have onto : (polarParts D E).map
    (Submodule.factor (le_sup_left : D.boundedRepartitions ≤ D.approximable)) = ⊤ := by
    rw [← Submodule.map_comp, Submodule.factor_comp_mk, Submodule.map_mkQ_eq_top, eq_top_iff, ← top]
    exact sup_le le_sup_right (le_sup_of_le_left le_sup_right)
  exact (LinearEquiv.ofTop _ onto).finiteDimensional
def speciality (D : Divisor k K) : ℕ := finrank k (repartitions k K ⧸ D.approximable)
theorem speciality_eq_zero_iff : D.speciality = 0 ↔ D.approximable = ⊤ :=
  finrank_zero_iff.trans Submodule.Quotient.subsingleton_iff
theorem range_polarPart (D : Divisor k K) :
    range D.polarPart = D.approximable.map D.boundedRepartitions.mkQ := by
  rw [approximable, Submodule.map_sup, Submodule.mkQ_map_self, bot_sup_eq]
  exact range_comp ..
theorem index_polarPart (D : Divisor k K) : D.polarPart.index = D.ell - D.speciality := by
  rw [index_eq_finrank_sub, ker_polarPart, range_polarPart,
    (Submodule.quotientQuotientEquivQuotient _ _ le_sup_left).finrank_eq, ell, speciality]
theorem ell_sub_speciality_sub_deg_eq (D E : Divisor k K) :
    (D.ell : ℤ) - D.speciality - D.deg = E.ell - E.speciality - E.deg := by
  wlog le : D ≤ E generalizing D E
  · rw [this D _ le_sup_left, this E _ le_sup_right]
  let q := Submodule.factor (boundedRepartitions_mono le)
  have ker_eq : ker q = polarParts D E := Submodule.ker_mapQ ..
  have onto : Function.Surjective q := Submodule.factor_surjective _
  have : FiniteDimensional k (_ ⧸ range D.polarPart) := D.range_polarPart ▸
    (Submodule.quotientQuotientEquivQuotient _ _ le_sup_left).symm.finiteDimensional
  have : FiniteDimensional k (ker D.polarPart) := D.ker_polarPart ▸ inferInstance
  have : FiniteDimensional k (ker q) := ker_eq ▸ inferInstance
  have : FiniteDimensional k (_ ⧸ range q) := range_eq_top.2 onto ▸ inferInstance
  have additive : E.polarPart.index = q.index + D.polarPart.index := index_comp q D.polarPart
  rw [index_polarPart, index_polarPart, index_of_surjective onto, ker_eq, finrank_polarParts le,
    map_sub] at additive
  omega
theorem ell_le_ell_add_deg_sub (le : D ≤ E) : (E.ell : ℤ) ≤ D.ell + (E - D).deg := by
  have anti : E.speciality ≤ D.speciality :=
    finrank_le_finrank_of_surjective (Submodule.factor_surjective (approximable_mono le))
  grind [D.ell_sub_speciality_sub_deg_eq E]
theorem ell_le_deg_add_one [IsIntegrallyClosedIn k K] (hD : 0 ≤ D) : (D.ell : ℤ) ≤ D.deg + 1 := by
  simpa [add_comm] using ell_le_ell_add_deg_sub hD
theorem finrank_span_sections (ht : Transcendental k t) (top : D.approximable = ⊤) :
    ((poles k t + D).sections : Set K).finrank k⟮t⟯ = (poles k t).deg := by
  let U := (poles k t + D).sections
  have le : D ≤ poles k t + D := le_add_of_nonneg_left (poles_nonneg t)
  have divide_le (f) (hf : f ∈ U.colonBy t) (P : Place k K) : P.1 f ≤ exp (D P) := by
    have bound : max (P.1 t) 1 * P.1 f ≤ exp (poles k t P + D P) :=
      P.1.max_mul_le_of_mem_colonBy hf fun _ hg ↦ hg P
    rwa [exp_add, exp_poles, mul_le_mul_iff_right₀ (lt_max_of_lt_right one_pos)] at bound
  have divide_eq : U.colonBy t = D.sections :=
    le_antisymm divide_le fun f hf ↦
      ⟨Submodule.subset_span (sections_mono le hf), mul_mem_sections (mem_sections_poles t) hf⟩
  have riemann : ((poles k t + D).ell : ℤ) = D.ell + (poles k t).deg := by
    grind [speciality_eq_zero_iff, eq_top_mono (approximable_mono le) top,
      D.ell_sub_speciality_sub_deg_eq (poles k t + D)]
  rw [ell, ← U.finrank_colonBy_add ht, divide_eq, Nat.cast_add, ell] at riemann
  exact add_left_cancel riemann
end Divisor
theorem Divisor.exists_approximable_add_single_eq_top (E : Divisor k K) (Q : Place k K) :
    ∃ m, (E + .single Q m).approximable = ⊤ := by
  obtain ⟨C, top⟩ := (eventually_approximable_eq_top (k := k) (K := K)).exists
  obtain ⟨m, large⟩ := E.exists_lt_deg_add_single Q (2 * C.deg)
  refine ⟨m, Submodule.eq_top_iff'.2 fun α ↦ ?_⟩
  set D := E + .single Q m
  have riemann : ((D - C).ell : ℤ) - (D - C).speciality - (D.deg - C.deg) = C.ell - C.deg := by
    simpa [speciality_eq_zero_iff.2 top] using (D - C).ell_sub_speciality_sub_deg_eq C
  obtain ⟨f, mem, ne⟩ := (D - C).sections.ne_bot_iff.1 (mt ell_eq_zero_iff.2 (by omega))
  simpa [ne] using smul_mem_approximable mem (α := f⁻¹ • α) (top.ge trivial)
theorem strong_approximation (α : repartitions k K) (D : Divisor k K) (Q : Place k K) :
    ∃ f, ∀ P ≠ Q, P.1 (f - α.1 P) ≤ exp (D P) := by
  obtain ⟨m, top⟩ := D.exists_approximable_add_single_eq_top Q
  obtain ⟨f, close⟩ := Divisor.mem_approximable.1 (top.ge trivial : α ∈ _)
  exact ⟨f, fun P ne ↦ by simpa [ne] using close P⟩
theorem exists_valuation_eq {S : Set (Place k K)} (hS : S.Finite) {Q : Place k K} (hQ : Q ∉ S)
    (n : Place k K → ℤ) : ∃ f, (0 ≤ n → f ∈ Q.affineRing) ∧ ∀ P ∈ S, P.1 f = exp (-n P) := by
  choose a size using fun P : Place k K ↦ P.2.1 (exp (-n P))
  obtain ⟨f, close : ∀ P ≠ Q, P.1 (f - S.indicator a P) ≤ exp (S.indicator (-n - 1) P)⟩ :=
    strong_approximation ⟨S.indicator a, hS.eventually_cofinite_notMem.mono (by simp +contextual)⟩
      (.ofSupportFinite _ (hS.subset Set.support_indicator_subset)) Q
  have order (P) (hP : P ∈ S) : P.1 f = exp (-n P) := (P.1.map_eq_of_sub_lt <| by
    simpa [hP, size, lt_exp_iff_le_exp_sub_one] using close P (by grind)).trans (size P)
  refine ⟨f, fun nonneg P ne ↦ ?_, order⟩
  by_cases hP : P ∈ S
  · simpa [order P hP, ← exp_zero] using nonneg P
  · simpa [hP] using close P ne
theorem exists_ord_eq {S : Set (Place k K)} (hS : S.Finite) (n : Place k K → ℤ) :
    ∃ f : K, ∀ P ∈ S, P.ord f = n P :=
  have ⟨f, _, order⟩ := exists_valuation_eq hS hS.exists_notMem.choose_spec n
  ⟨f, fun P hP ↦ by simpa using P.ord_eq_neg_of_valuation_eq_exp (order P hP)⟩
theorem Place.exists_mem_affineRing_ord_eq_one {P Q : Place k K} (hQ : Q ≠ P) :
    ∃ t ∈ P.affineRing, Q.ord t = 1 :=
  have ⟨t, regular, at_Q⟩ := exists_valuation_eq (Set.finite_singleton Q) hQ.symm 1
  ⟨t, regular zero_le_one, Q.ord_eq_neg_of_valuation_eq_exp (at_Q Q rfl)⟩
theorem poles_eq_zero {f : K} (hf : IsAlgebraic k f) : poles k f = 0 :=
  Finsupp.ext fun P ↦ by simp [poles_apply, P.ord_eq_zero_of_isAlgebraic hf]
theorem finrank_adjoin_eq_zero (ht : IsAlgebraic k t) : finrank k⟮t⟯ K = 0 :=
  finrank_of_not_finite fun finite ↦ by
    have := adjoin.finiteDimensional ht.isIntegral
    have : FiniteDimensional k K := .trans k k⟮t⟯ K
    simpa [trdeg_eq_zero] using IsFunctionField.trdeg_eq k K
theorem deg_poles_eq_finrank (t : K) : (poles k t).deg = finrank k⟮t⟯ K := by
  by_cases ht : IsAlgebraic k t
  · simp [poles_eq_zero ht, finrank_adjoin_eq_zero ht]
  replace ht : Transcendental k t := ht
  obtain ⟨D, top, spans : Submodule.span k⟮t⟯ ((poles k t + D).sections : Set K) = ⊤⟩ :=
    (Divisor.eventually_approximable_eq_top.and <|
      (OrderIso.addLeft _).tendsto_atTop (Divisor.eventually_span_sections_eq_top ht)).exists
  rw [← Divisor.finrank_span_sections ht top, Set.finrank, spans, finrank_top]
theorem deg_poles_pos {t : K} (ht : Transcendental k t) : 0 < (poles k t).deg := by
  have := finiteDimensional_adjoin ht
  simp [deg_poles_eq_finrank, finrank_pos]
theorem finrank_adjoin_pow (f : K) (n : ℕ) : finrank k⟮f ^ n⟯ K = n * finrank k⟮f⟯ K := by
  have poles_pow : poles k (f ^ n) = n • poles k f :=
    Finsupp.ext fun P ↦ by simp [poles_apply, mul_max_of_nonneg]
  zify
  simp [← deg_poles_eq_finrank, poles_pow]
theorem deg_posPart_div (f : K) : (div k f)⁺.deg = finrank k⟮f⟯ K := by
  rw [← adjoin_simple_inv f, ← deg_poles_eq_finrank, poles, div_inv, negPart_neg]
theorem deg_posPart_div_sub_algebraMap (t : K) (a : k) :
    (div k (t - algebraMap k K a))⁺.deg = finrank k⟮t⟯ K := by
  rw [deg_posPart_div, adjoin_simple_sub_algebraMap]
@[simp] theorem deg_div (f : K) : (div k f).deg = 0 := by
  rw [← posPart_sub_negPart (div k f), map_sub, deg_posPart_div, sub_eq_zero]
  exact (deg_poles_eq_finrank f).symm
theorem Divisor.finrank_le_deg {f : K} (hD : 0 ≤ D) (hf : f ∈ D.sections) :
    finrank k⟮f⟯ K ≤ D.deg :=
  (deg_poles_eq_finrank f).ge.trans (deg_mono (poles_le_of_mem_sections hD hf))
theorem Divisor.finrank_le_deg_of_mul_mem {q u : K} (ne : q ≠ 0) (hq : q ∈ D.sections)
    (mul_mem : q * u ∈ D.sections) : finrank k⟮u⟯ K ≤ D.deg := by
  have effective : 0 ≤ div k q + D := (mem_sections_iff_div_add_nonneg ne).1 hq
  simpa using finrank_le_deg effective ((mul_mem_sections_iff ne).1 mul_mem)
theorem Divisor.deg_nonneg_of_mem_sections {f : K} (hf : f ∈ D.sections) (ne : f ≠ 0) :
    0 ≤ D.deg := by
  simpa using deg_nonneg ((mem_sections_iff_div_add_nonneg ne).1 hf)
theorem Divisor.sections_eq_bot_of_deg_neg (hD : D.deg < 0) : D.sections = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun _ hf ↦ by_contra fun ne ↦
    hD.not_ge (deg_nonneg_of_mem_sections hf ne)
theorem Divisor.ell_eq_zero_of_deg_neg (hD : D.deg < 0) : D.ell = 0 :=
  Divisor.ell_eq_zero_iff.mpr (Divisor.sections_eq_bot_of_deg_neg hD)
namespace Place
variable (P : Place k K) (hP : P.deg = 1) {n : ℕ}
include hP
theorem finrank_adjoin_eq (regular : t ∈ P.affineRing) (pole : P.1 t = exp (n : ℤ)) :
    finrank k⟮t⟯ K = n := by
  have divisor : poles k t = .single P n := Finsupp.ext fun Q ↦ by
    obtain rfl | ne := eq_or_ne Q P
    · simp [poles_apply, Q.ord_eq_neg_of_valuation_eq_exp pole]
    · simpa [poles_apply, ne, valuation_le_one_iff] using regular Q ne
  simpa [divisor, hP] using (deg_poles_eq_finrank (k := k) t).symm
theorem mem_affineRing_of_finrank_le (pole : P.ord t ≤ -n) (degree : finrank k⟮t⟯ K ≤ n) :
    t ∈ P.affineRing := fun Q ne ↦ by
  have divisor : .single P (n : ℤ) = poles k t := Divisor.eq_of_le_of_deg_le
    (Divisor.single_le (poles_nonneg t) (by grind [poles_apply]))
    (by simpa [hP, deg_poles_eq_finrank])
  simpa [← divisor, ne] using mem_sections_poles t Q
end Place
theorem Place.abs_ord_le_finrank (P : Place k K) (f : K) : |P.ord f| ≤ finrank k⟮f⟯ K := by
  refine abs_le'.2 ⟨?_, ?_⟩
  · grw [← deg_posPart_div, ← Divisor.apply_le_deg (posPart_nonneg _) P, ← le_posPart (div k f) P,
      div_apply]
  · grw [← deg_poles_eq_finrank, ← Divisor.apply_le_deg (poles_nonneg f) P, poles_apply,
      ← le_max_left]
end Curve
end
end

-- Lib.Valuation.Divisorial.Krull
section
section
namespace FunctionField
end FunctionField
open FunctionField
open Set
variable {k K ι : Type*} [Field k] [Field K] [Algebra k K] {O : ValuationSubring K} {a : K}
theorem FunctionField.valuation_le_of_one_le_valuation_apply {D : Derivation k K K} (stable : ∀ b ∈ O, D b ∈ O)
    (unit : 1 ≤ O.valuation (D a)) {b : K} (hb : O.valuation b < 1) :
    O.valuation b ≤ O.valuation a := by
  have small {b c} (hb : O.valuation b < 1) (hc : O.valuation c < 1) :
      O.valuation (D c * b) < 1 :=
    O.valuation_mul_lt_one (stable c (O.mem_of_valuation_le_one c hc.le)) hb
  by_contra! larger
  obtain ⟨c, rfl : c * b = a⟩ := (O.valuation_le_iff ..).1 larger.le
  have hc : O.valuation c < 1 :=
    lt_of_mul_lt_mul_right' (a := O.valuation b) (by simpa using larger)
  exact unit.not_gt (by simpa [mul_comm] using O.valuation.map_add_lt (small hb hc) (small hc hb))
theorem FunctionField.exists_forall_valuation_lt_one [Nonempty ι] {D : ι → Derivation k K K}
    (stable : ∀ j, ∀ b ∈ O, D j b ∈ O) :
    ∃ i, ∀ a, O.valuation a < 1 → D i a = 0 → ∀ j, O.valuation (D j a) < 1 := by
  by_contra! exception
  obtain ⟨π, lt, -, i, unit : 1 ≤ O.valuation (D i π)⟩ := exception (Classical.arbitrary ι)
  obtain ⟨a, ha, zero : D i a = 0, j, large : 1 ≤ O.valuation (D j a)⟩ := exception i
  obtain ⟨b, rfl : b * a = π⟩ :=
    (O.valuation_le_iff ..).1 (valuation_le_of_one_le_valuation_apply (stable j) large lt)
  exact unit.not_gt (by simpa [zero, mul_comm] using O.valuation_mul_lt_one (stable i b b.2) ha)
variable {k K ι : Type} [Field k] [CharZero k] [Field K] [Algebra k K] [Fintype ι]
  {R : Subalgebra k K} {O : ValuationSubring K} {a : K} {z : ι → K}
open MvPolynomial in
theorem IsTranscendenceBasis.exists_isGaussFamily_of_partials_mem [Nonempty ι]
    (hz : IsTranscendenceBasis k z) (hO : O.IsOver k) (regular : ∀ j, z j ∈ O)
    (stable : ∀ j, ∀ a ∈ O, partials k z j a ∈ O) :
    ∃ i : ι, O.valuation.IsGaussFamily k fun j : {j // j ≠ i} ↦ z j := by
  classical
  obtain ⟨i, keeps⟩ := exists_forall_valuation_lt_one stable
  let x (j : {j // j ≠ i}) := z j
  have derivative (j) (P : MvPolynomial _ k) (lt : O.valuation (aeval x P) < 1) :
      O.valuation (aeval x (pderiv j P)) < 1 := by
    have others (l : {j // j ≠ i}) : i ≠ l := l.2.symm
    have killed : partials k z i (aeval x P) = 0 := by
      simp [Derivation.map_aeval_eq_sum_pderiv, x, hz.1.partials_apply, others]
    simpa [Derivation.map_aeval_eq_sum_pderiv, x, hz.1.partials_apply, Subtype.coe_inj] using
      keeps _ lt killed j
  have constant (c) (lt : O.valuation (aeval x (C c : MvPolynomial _ k)) < 1) : c = 0 :=
    by_contra fun ne ↦ by simp [hO.valuation_algebraMap ne] at lt
  refine ⟨i, hO.isGaussFamily_iff.2 fun P ne ↦ le_antisymm ?_ (not_lt.1 fun lt ↦ ne ?_)⟩
  · exact (O.valuation_le_one_iff _).2 (eval₂_mem (fun _ _ ↦ hO _) (by simp [regular]))
  · exact eq_zero_of_pderiv_stable derivative constant lt
theorem IsTranscendenceBasis.isDivisorial (hz : IsTranscendenceBasis k z)
    (hO : O.IsOver k) (ne_top : O ≠ ⊤) (regular : ∀ j, z j ∈ O)
    (stable : ∀ j, ∀ a ∈ O, partials k z j a ∈ O) : IsDivisorial k O := by
  obtain _ | _ := isEmpty_or_nonempty ι
  · exact .of_curve k hO ne_top (by simp [hz.trdeg_eq_fintypeCard])
  obtain ⟨i, free⟩ := hz.exists_isGaussFamily_of_partials_mem hO regular stable
  exact ⟨ne_top, _, free.isOver_adjoin hO, by simp [(hz.adjoin_ne i).trdeg_eq_fintypeCard]⟩
namespace FunctionField.IsLocalCoordinates
omit [Fintype ι] in
theorem valuationSubring {A : Type} [CommRing A] [Algebra A K] {R : Subalgebra A K}
    (hz : IsLocalCoordinates R z) (eq : (localAt R O : Set K) = O) :
    IsLocalCoordinates (ValuationSubring.IsOver.of_subalgebra_subset eq.le).toSubalgebra z := by
  convert hz.localAt O
  exact SetLike.ext' eq.symm
theorem isDivisorial [IsDiscreteValuationRing O] (hz : IsLocalCoordinates R z)
    (eq : (localAt R O : Set K) = O) : IsDivisorial k O := by
  have ne_top : O ≠ ⊤ := by
    rintro rfl
    exact IsDiscreteValuationRing.not_isField (⊤ : ValuationSubring K) (Field.toIsField _)
  have chart := hz.valuationSubring eq
  exact hz.basis.isDivisorial (.of_subalgebra_subset eq.le) ne_top chart.mem
    fun j _ ↦ chart.partials_mem j
theorem mem_of_forall_isDiscreteValuationRing {A : Type} [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [IsIntegrallyClosed A] [Algebra A K] {R : Subalgebra A K}
    (hz : IsLocalCoordinates R z)
    (regular : ∀ O : ValuationSubring K,
      (localAt R O : Set K) = O → IsDiscreteValuationRing O → a ∈ O) : a ∈ R := by
  obtain ⟨_, _⟩ := id hz
  have := hz.isIntegrallyClosed
  have := Algebra.EssFiniteType.isNoetherianRing A R
  by_contra notMem
  obtain ⟨O, eq, pole⟩ := exists_coe_localAt_eq_and_notMem notMem
  have : IsNoetherianRing O := (hz.valuationSubring eq).essFiniteType.isNoetherianRing
  have notField : ¬IsField O := fun field ↦ by
    obtain ⟨b, rfl⟩ := IsFractionRing.surjective_iff_isField.2 field a
    exact pole b.2
  exact pole (regular O eq ⟨mt IsLocalRing.isField_iff_maximalIdeal_eq.2 notField⟩)
end FunctionField.IsLocalCoordinates
end
end

-- Lib.Pluricanonical.Basic
section
namespace FunctionField
open MvPolynomial
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {ι ρ : Type*}
section
variable {R : Type*} [CommRing R] [Algebra R K] {x : ι → K} {b : ι} {O : ValuationSubring K}
  {B : ρ → MvPolynomial ι R} {e : ρ → ℕ}
theorem valuationSubring_mem_commonZeroValuations {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} :
    v.valuationSubring ∈ commonZeroValuations x B e ↔
      ∀ j, ∃ b, v (aeval x (B j)) < v (x b) ^ e j := by
  simp only [commonZeroValuations, Set.mem_ofPred, ← map_pow,
    v.isEquiv_valuation_valuationSubring.lt_iff_lt]
theorem commonZeroValuations_div (hB : ∀ j, (B j).IsHomogeneous (e j)) {c : K} (hc : c ≠ 0) :
    commonZeroValuations (x · / c) B e = commonZeroValuations x B e := by
  have pos (O : ValuationSubring K) (j) : 0 < O.valuation c ^ e j :=
    pow_pos (O.valuation.pos_iff.2 hc) _
  simp [commonZeroValuations, (hB _).aeval_div, div_pow, div_lt_div_iff_of_pos_right (pos _ _)]
theorem notMem_commonZeroValuations_iff (hx : x ≠ 0) : O ∉ commonZeroValuations x B e ↔
    ∃ j, aeval x (B j) ≠ 0 ∧ ∀ b, x b ^ e j / aeval x (B j) ∈ O := by
  obtain ⟨b, hb : x b ≠ 0⟩ := Function.ne_iff.1 hx
  simp only [commonZeroValuations, Set.mem_ofPred, not_forall, not_exists, not_lt, ← map_pow]
  refine exists_congr fun j ↦ ?_
  obtain zero | ne := eq_or_ne (aeval x (B j)) 0
  · simpa [zero] using ⟨b, by simp [hb]⟩
  · simp only [O.valuation_le_iff_div_mem ne, ne, ne_eq, not_false_eq_true, true_and]
end
def HasPolesAlong (T : Set K) (Δ : Set (ValuationSubring K)) : Prop :=
  ∀ V : ValuationSubring K, T ⊆ V → V ∉ Δ
theorem HasPolesAlong.mono {T T' : Set K} {Δ : Set (ValuationSubring K)} (poles : HasPolesAlong T Δ)
    (le : T ⊆ T') : HasPolesAlong T' Δ :=
  fun V hV ↦ poles V (le.trans hV)
variable (k K) in
structure AffineModel (ν : Type) [Finite ν] (𝔠 : Finset k := ∅) where
  n : ℕ
  x : ν → K
  basisIndex : Fin n → ν
  adjoin_x : IntermediateField.adjoin k (Set.range x) = ⊤
  basis : IsTranscendenceBasis k (x ∘ basisIndex)
namespace AffineModel
variable {ν : Type} [Finite ν] {𝔠 : Finset k}
theorem fg (X : AffineModel k K ν 𝔠) : Algebra.EssFiniteType k K :=
  .of_adjoin_eq_top (Set.finite_range _) X.adjoin_x
theorem n_le_card (X : AffineModel k K ν 𝔠) : X.n ≤ Nat.card ν := by
  simpa using Nat.card_le_card_of_injective X.basisIndex X.basis.1.injective.of_comp
abbrev parameters (X : AffineModel k K ν 𝔠) : Fin X.n → K :=
  X.x ∘ X.basisIndex
noncomputable abbrev D (X : AffineModel k K ν 𝔠) : Fin X.n → Derivation k K K :=
  partials k X.parameters
theorem exists_x_eq {x : ν → K}
    (adjoin_x : IntermediateField.adjoin k (Set.range x) = ⊤) (𝔠 : Finset k := ∅) :
    ∃ X : AffineModel k K ν 𝔠, X.x = x := by
  have := Algebra.isAlgebraic_adjoin_of_adjoin_eq_top adjoin_x
  obtain ⟨T, basis⟩ := exists_isTranscendenceBasis_restrict k x
  let e := (Finite.equivFin T).symm
  exact ⟨⟨_, x, fun i ↦ e i, adjoin_x, basis.comp_equiv e⟩, rfl⟩
end AffineModel
theorem trdeg_le_of_adjoin_eq_top {ν : Type} [Finite ν] {x : ν → K}
    (top : IntermediateField.adjoin k (Set.range x) = ⊤) {s : ℕ} (card : Nat.card ν ≤ s) :
    Algebra.trdeg k K ≤ s :=
  have ⟨X, _⟩ := AffineModel.exists_x_eq top
  X.basis.trdeg_eq_fintypeCard.trans_le (by simpa using X.n_le_card.trans card)
def IsLogFormAt [Fintype ι] [DecidableEq ι] (D : ι → Derivation k K K)
    (Δ : Set (ValuationSubring K)) (O : ValuationSubring K) (m : ℕ) (f : K) : Prop :=
  ∃ u : ι → K, logJacobian D u ≠ 0 ∧ f / logJacobian D u ^ m ∈ O ∧
    (O ∉ Δ → ∀ l, O.valuation (u l) = 1)
end FunctionField
end

-- Lib.Valuation.Divisorial.Tower
section
section
namespace FunctionField
end FunctionField
open FunctionField
open IntermediateField Set
variable {k F K L : Type} [Field k] [Field F] [Field K] [Field L] {O : ValuationSubring L}
section Constants
variable [Algebra k F] [Algebra k L] [Algebra F L] [IsScalarTower k F L]
theorem FunctionField.IsDivisorial.extendScalars [Algebra.IsAlgebraic k F] (h : IsDivisorial k O) :
    IsDivisorial F O := by
  obtain ⟨E, constants, curve⟩ := h.exists_curve
  let C := algebraicClosure E L
  have mem (c : F) : algebraMap F L c ∈ C :=
    mem_algebraicClosure_iff.2 ((Algebra.IsAlgebraic.isAlgebraic (R := k) c).algebraMap.tower_top E)
  have inside : O.IsOver C := constants.of_isIntegral C
  exact ⟨h.ne_top, C.toSubfield.toIntermediateField mem, inside, C.trdeg_le.trans curve⟩
end Constants
theorem ValuationSubring.IsOver.ord_algebraMap [Algebra K L] [IsDiscreteValuationRing O]
    (hO : O.IsOver K) (c : K) : ord O (algebraMap K L c) = 0 := by
  obtain rfl | ne := eq_or_ne c 0
  · simp
  · exact ord_eq_zero (hO.valuation_algebraMap ne)
variable [Algebra k K] [Algebra k L]
theorem FunctionField.IsDivisorial.comap_algHom [FinTrdeg k L] (j : K →ₐ[k] L) (hO : IsDivisorial k O)
    (ne : O.comap j.toRingHom ≠ ⊤) : IsDivisorial k (O.comap j.toRingHom) := by
  obtain ⟨n, hL⟩ := Cardinal.lt_aleph0.1 (trdeg_lt_aleph0 k L)
  obtain ⟨p, hK⟩ :=
    Cardinal.lt_aleph0.1 ((trdeg_le_of_injective j j.injective).trans_lt (trdeg_lt_aleph0 k L))
  obtain ⟨-, -, u, hu⟩ := (isDivisorial_iff hL).1 hO
  obtain ⟨v, gauss⟩ : ∃ v : Fin (p - 1) → K, (O.valuation.comap j.toRingHom).IsGaussFamily k v :=
    hu.exists_comap j hK.ge hL.le (by grind [Fintype.card_fin])
  exact (isDivisorial_iff hK).2 ⟨(O.isOver_comap_iff j).2 hO.isOver, ne, v,
    gauss.of_isEquiv (O.isEquiv_valuation_comap _).symm⟩
end
end
