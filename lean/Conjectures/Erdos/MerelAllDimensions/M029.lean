import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M013
import Conjectures.Erdos.MerelAllDimensions.M019
import Conjectures.Erdos.MerelAllDimensions.M026
import Conjectures.Erdos.MerelAllDimensions.M027

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- Lib.Modular.Expansions.Holomorphic
section
open UpperHalfPlane Function.Periodic Filter Topology Derivative LaurentSeries
open scoped Manifold MatrixGroups Real
section
namespace Modular
end Modular
open Modular
variable {N : ℕ} {f g : ℍ → ℂ} {φ ψ : ℂ⸨X⸩}
theorem Modular.orderAt_eq (f : ℍ → ℂ) (τ : ℍ) :
    orderAt f τ = analyticOrderAt (fun z => f (ofComplex z)) τ := rfl
theorem Modular.orderAt_comp_smul (f : ℍ → ℂ) (γ : SL(2, ℤ)) (τ : ℍ) :
    orderAt (fun τ => f (γ • τ)) τ = orderAt f (γ • τ) := by
  have det_pos : 0 < (γ : GL (Fin 2) ℝ).det.val := by simp
  simpa [orderAt_eq, Function.comp_def] using
    analyticOrderAt_comp_of_deriv_ne_zero (f := fun z => f (ofComplex z))
      (analyticAt_smul det_pos τ) (deriv_smul_ne_zero det_pos τ)
theorem Modular.orderAt_mul (hf : MDiff f) (hg : MDiff g) (τ : ℍ) :
    orderAt (f * g) τ = orderAt f τ + orderAt g τ :=
  (hf.contMDiff τ).orderAt_mul (hg.contMDiff τ)
theorem Modular.orderAt_eq_zero_iff (hf : MDiff f) (τ : ℍ) : orderAt f τ = 0 ↔ f τ ≠ 0 :=
  (hf.contMDiff τ).orderAt_eq_zero_iff
theorem Modular.orderAt_mul_of_ne_zero {τ : ℍ} (hf : MDiff f) (hg : MDiff g) (ne_zero : f τ ≠ 0) :
    orderAt (f * g) τ = orderAt g τ := by
  rw [orderAt_mul hf hg, orderAt_of_ne_zero ne_zero, zero_add]
theorem Modular.orderAt_pow (hf : MDiff f) (n : ℕ) (τ : ℍ) : orderAt (f ^ n) τ = n * orderAt f τ := by
  rw [← nsmul_eq_mul]
  exact analyticOrderAt_pow (analyticAt_ofComplex hf τ) n
theorem Modular.orderAt_coe_sub (τ z : ℍ) :
    orderAt (fun z : ℍ => (z - τ : ℂ)) z = Set.indicator {τ} 1 z :=
  orderAt_chartAt_sub trivial
theorem Modular.mdifferentiable_coe_sub (τ : ℍ) : MDiff fun z : ℍ => (z - τ : ℂ) :=
  mdifferentiable_coe.sub mdifferentiable_const
theorem Modular.exists_eq_mul_of_orderAt_le (hf : MDiff f) (hg : MDiff g)
    (le : ∀ τ, orderAt g τ ≤ orderAt f τ) : ∃ K : ℍ → ℂ, MDiff K ∧ f = g * K := by
  choose K hK eq using exists_forall_eq_mul_of_orderAt_le (K := Set.univ)
    (fun τ _ => hf.contMDiff τ) (fun τ _ => hg.contMDiff τ) fun τ _ => le τ
  exact ⟨K, fun τ => (hK τ trivial).mdifferentiableAt (by simp), funext (eq · trivial)⟩
theorem Modular.exists_eq_sub_pow_mul {μ : ℕ} {τ : ℍ} (hf : MDiff f) (le_order : μ ≤ orderAt f τ) :
    ∃ K : ℍ → ℂ, MDiff K ∧ f = (fun z : ℍ => (z - τ : ℂ)) ^ μ * K := by
  have holo := mdifferentiable_coe_sub τ
  refine exists_eq_mul_of_orderAt_le hf (holo.pow μ) fun z => ?_
  by_cases h : z = τ <;> simp [orderAt_pow holo, orderAt_coe_sub, h, le_order]
theorem Modular.orderAt_normalizedDeriv_add_one (hf : MDiff f) (τ : ℍ) :
    orderAt (normalizedDerivOfComplex f) τ + 1 = orderAt (fun z => f z - f τ) τ := by
  have analytic := analyticAt_ofComplex hf τ
  have deriv_eq : (fun z => normalizedDerivOfComplex f (ofComplex z)) =ᶠ[𝓝 (τ : ℂ)]
      (fun _ => (2 * π * Complex.I)⁻¹) * deriv fun z => f (ofComplex z) := by
    filter_upwards [eventuallyEq_coe_comp_ofComplex τ.im_pos] with z (hz : (ofComplex z : ℂ) = z)
    simp [normalizedDerivOfComplex, hz, Function.comp_def]
  simpa [orderAt_eq, analyticOrderAt_congr deriv_eq, analyticOrderAt_const_mul analytic.deriv] using
    analytic.analyticOrderAt_deriv_add_one
def Modular.HasQExpansion (N : ℕ) (f : ℍ → ℂ) (φ : ℂ⸨X⸩) : Prop :=
  ∀ τ : ℍ, HasSum (fun n : ℤ => φ.coeff n * qParam N τ ^ n) (f τ)
theorem Modular.qParam_mem_puncturedDisc [NeZero N] (τ : ℍ) :
    qParam N τ ∈ Complex.puncturedDisc :=
  ⟨mem_ball_zero_iff.2 (norm_qParam_lt_one N τ), qParam_ne_zero _⟩
theorem Modular.tendsto_qParam (N : ℕ) [NeZero N] :
    Tendsto (fun τ : ℍ => qParam N τ) atImInfty (𝓝[≠] 0) :=
  (qParam_tendsto (mod_cast NeZero.pos N)).comp tendsto_coe_atImInfty
theorem Modular.exists_qParam_eq_of_mem_sphere [NeZero N] {w : ℍ} {q : ℂ}
    (hq : q ∈ Metric.sphere 0 ‖qParam N w‖) : ∃ z : ℍ, z.im = w.im ∧ qParam N z = q := by
  obtain ⟨z, rfl⟩ := Complex.exists_qParam_eq (Nat.cast_pos.2 (NeZero.pos N))
    (Metric.sphere_subset_ball (norm_qParam_lt_one N w) hq)
    (Metric.ne_of_mem_sphere hq (by simp [qParam]))
  exact ⟨z, by simpa [norm_qParam, NeZero.ne N] using hq, rfl⟩
theorem Modular.hasDerivAt_qParam (h : ℝ) (z : ℂ) :
    HasDerivAt (qParam h) (qParam h z * (2 * π * Complex.I / h)) z :=
  ((hasDerivAt_const_mul _).div_const _).cexp
theorem hasSum_ite_dvd_iff {α : Type*} [CommMonoidWithZero α] [IsCancelMulZero α] {a : α}
    [∀ m, Decidable (a ∣ m)] (ha : a ≠ 0) {u : α → ℂ} {s : ℂ} :
    HasSum (fun m => if a ∣ m then u m else 0) s ↔ HasSum (fun n => u (a * n)) s := by
  rw [← (mul_right_injective₀ ha).hasSum_iff]
  · simp [Function.comp_def]
  · exact fun m hm => ite_eq_right fun ⟨n, hn⟩ => hm ⟨n, hn.symm⟩
namespace Modular.HasQExpansion
variable (hf : HasQExpansion N f φ)
include hf
theorem add (hg : HasQExpansion N g ψ) : HasQExpansion N (f + g) (φ + ψ) := fun τ => by
  simpa [add_mul] using (hf τ).add (hg τ)
theorem mul (hg : HasQExpansion N g ψ) : HasQExpansion N (f * g) (φ * ψ) :=
  fun τ => hasSum_coeff_mul_mul_zpow (qParam_ne_zero _) (hf τ) (hg τ)
theorem eval_qParam (τ : ℍ) : φ.eval (qParam N τ) = f τ :=
  (hf τ).tsum_eq
theorem eq (hg : HasQExpansion N g φ) : f = g :=
  funext fun τ => (hf τ).unique (hg τ)
end Modular.HasQExpansion
theorem Modular.hasQExpansion_single (n : ℤ) (c : ℂ) :
    HasQExpansion N (fun τ => c * qParam N τ ^ n) (HahnSeries.single n c) :=
  fun _ => hasSum_coeff_single_mul_zpow n c _
theorem Modular.hasQExpansion_const (c : ℂ) : HasQExpansion N (fun _ => c) (HahnSeries.C c) := by
  simpa using hasQExpansion_single (N := N) 0 c
variable (N) in
def Modular.qExpansionPairs : Subalgebra ℂ ((ℍ → ℂ) × ℂ⸨X⸩) where
  carrier := {x | HasQExpansion N x.1 x.2}; add_mem' := .add
  mul_mem' := .mul
  algebraMap_mem' c := (algebraMap_eq_hahnSeriesC c).symm.subst (hasQExpansion_const c)
noncomputable section
def Modular.QSeriesFunction (N : ℕ) : Type := qExpansionPairs N
deriving CommRing, Algebra ℂ
section
namespace Modular.QSeriesFunction
end Modular.QSeriesFunction
open Modular.QSeriesFunction
def Modular.QSeriesFunction.toFun : QSeriesFunction N →ₐ[ℂ] ℍ → ℂ := (AlgHom.fst ..).comp (qExpansionPairs N).val
instance : CoeFun (QSeriesFunction N) fun _ => ℍ → ℂ := ⟨toFun⟩
def Modular.QSeriesFunction.value (τ : ℍ) : QSeriesFunction N →+* ℂ := (Pi.evalRingHom _ τ).comp toFun.toRingHom
def Modular.QSeriesFunction.series : QSeriesFunction N →+* ℂ⸨X⸩ := (RingHom.snd ..).comp (qExpansionPairs N).val.toRingHom
def Modular.HasQExpansion.toQSeriesFunction (hf : HasQExpansion N f φ) : QSeriesFunction N :=
  ⟨(f, φ), hf⟩
@[simp] theorem Modular.QSeriesFunction.coe_toQSeriesFunction (hf : HasQExpansion N f φ) : hf.toQSeriesFunction = f := (rfl)
@[simp] theorem Modular.QSeriesFunction.series_toQSeriesFunction (hf : HasQExpansion N f φ) :
    hf.toQSeriesFunction.series = φ := (rfl)
@[simp] theorem Modular.QSeriesFunction.series_algebraMap (c : ℂ) : (algebraMap ℂ (QSeriesFunction N) c).series = .C c :=
  algebraMap_eq_hahnSeriesC c
variable (F : QSeriesFunction N)
theorem Modular.QSeriesFunction.hasQExpansion : HasQExpansion N F F.series := F.2
@[simp] theorem Modular.QSeriesFunction.series_smul (c : ℂ) : (c • F).series = c • F.series :=
  (smul_eq_algebraMap_mul ..).symm
@[simp] theorem Modular.QSeriesFunction.aeval_apply (P : Polynomial ℂ) (τ : ℍ) : P.aeval F τ = P.eval (F τ) := by
  simp [Polynomial.aeval_eq_sum_range, Polynomial.eval_eq_sum_range]
theorem Modular.QSeriesFunction.series_injective : Function.Injective (series (N := N)) := fun F G eq =>
  Subtype.ext (Prod.ext (F.hasQExpansion.eq (eq ▸ G.hasQExpansion)) eq)
@[simp] theorem Modular.QSeriesFunction.series_eq_zero {F : QSeriesFunction N} : F.series = 0 ↔ F = 0 :=
  map_eq_zero_iff _ series_injective
end
end
theorem Modular.HasQExpansion.pow (hf : HasQExpansion N f φ) (k : ℕ) : HasQExpansion N (f ^ k) (φ ^ k) :=
  (hf.toQSeriesFunction ^ k).hasQExpansion
instance : IsDomain (QSeriesFunction N) := QSeriesFunction.series_injective.isDomain
theorem Modular.hasQExpansion_ofPowerSeries_iff {P : PowerSeries ℂ} :
    HasQExpansion N f (HahnSeries.ofPowerSeries ℤ ℂ P) ↔
      ∀ τ : ℍ, HasSum (fun n : ℕ => P.coeff n * qParam N τ ^ n) (f τ) :=
  forall_congr' fun _ => by
    rw [hasSum_coeff_mul_zpow_iff_nat (zero_le_orderTop_coe _)]
    simp
theorem LaurentSeries.hasSum_substXPow_iff {e : ℕ} [NeZero e] {s a : ℂ} :
    HasSum (fun n : ℤ ↦ (substXPow e φ).coeff n * s ^ n) a ↔
      HasSum (fun n : ℤ ↦ φ.coeff n * (s ^ e) ^ n) a := by
  simp [coeff_substXPow_eq_ite, hasSum_ite_dvd_iff, NeZero.ne e, zpow_mul]
theorem Modular.qParam_pow_of_mul_eq {n M : ℕ} [NeZero n] (level : N * n = M) (z : ℂ) :
    qParam M z ^ n = qParam N z := by
  simp [← level, qParam, ← Complex.exp_nat_mul, ← mul_div_assoc, mul_comm (N : ℂ),
    mul_div_mul_left, NeZero.ne n]
theorem Modular.hasQExpansion_substXPow_iff {n M : ℕ} [NeZero n] (level : N * n = M) :
    HasQExpansion M f (substXPow n φ) ↔ HasQExpansion N f φ := by
  simp only [HasQExpansion, hasSum_substXPow_iff, qParam_pow_of_mul_eq level]
variable [NeZero N]
theorem Modular.hasQExpansion_eval (hφ : φ ∈ convergent 1) :
    HasQExpansion N (fun τ => φ.eval (qParam N τ)) φ :=
  fun τ => hasSum_eval hφ (qParam_mem_puncturedDisc τ)
namespace Modular.HasQExpansion
variable (hf : HasQExpansion N f φ)
include hf
theorem mem_convergent : φ ∈ convergent 1 := by
  intro q hq
  obtain ⟨τ, rfl⟩ := Complex.exists_qParam_eq (Nat.cast_pos.2 (NeZero.pos N)) hq.1 hq.2
  exact (hf τ).summable
theorem vadd_eq (τ : ℍ) : f ((N : ℝ) +ᵥ τ) = f τ := by
  simp [← hf.eval_qParam, qParam, mul_add, add_div, Complex.exp_add, NeZero.ne N]
theorem tendsto_zpow_mul {n : ℤ} {c : ℂ} (start : StartsWith φ n c) :
    Tendsto (fun τ : ℍ => qParam N τ ^ (-n) * f τ) atImInfty (𝓝 c) := by
  simpa [Function.comp_def, hf.eval_qParam] using
    ((hasSumNearZero_eval hf.mem_convergent).tendsto_zpow_mul start).comp (tendsto_qParam N)
theorem tendsto_coeff_zero (regular : 0 ≤ φ.orderTop) : Tendsto f atImInfty (𝓝 (φ.coeff 0)) := by
  simpa using hf.tendsto_zpow_mul ⟨regular, rfl⟩
theorem norm_coeff_mul_le {w : ℍ} {M : ℝ} (le : ∀ z : ℍ, z.im = w.im → ‖f z‖ ≤ M) (n : ℤ) :
    ‖φ.coeff n * qParam N w ^ n‖ ≤ M := by
  refine LaurentSeries.norm_coeff_mul_le (fun q hq ↦ ?_) n
  obtain ⟨z, im_eq, rfl⟩ := exists_qParam_eq_of_mem_sphere hq
  exact ⟨_, hf z, le z im_eq⟩
theorem eq_zero_iff : f = 0 ↔ φ = 0 := by
  constructor <;> rintro rfl
  ·
    ext n
    have term_le : ‖φ.coeff n * qParam N I ^ n‖ ≤ 0 := hf.norm_coeff_mul_le (by simp) n
    simpa [zpow_ne_zero, qParam_ne_zero] using norm_le_zero_iff.1 term_le
  ·
    exact hf.eq fun _ => by simp
theorem unique (hψ : HasQExpansion N f ψ) : φ = ψ :=
  sub_eq_zero.1
    ((hf.toQSeriesFunction - hψ.toQSeriesFunction).hasQExpansion.eq_zero_iff.1 (sub_self f))
theorem hasDerivAt (τ : ℍ) : HasDerivAt (f ∘ ofComplex)
    ((derivative ℂ φ).eval (qParam N τ) * (qParam N τ * (2 * π * Complex.I / N))) τ := by
  refine ((hasDerivAt_eval hf.mem_convergent (qParam_mem_puncturedDisc τ)).comp (τ : ℂ)
    (hasDerivAt_qParam N τ)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with z hz
  simpa [ofComplex_apply_of_im_pos hz] using (hf.eval_qParam ⟨z, hz⟩).symm
theorem mdifferentiable : MDiff f :=
  fun τ => UpperHalfPlane.mdifferentiableAt_iff.2 (hf.hasDerivAt τ).differentiableAt
theorem normalizedDeriv :
    HasQExpansion N (normalizedDerivOfComplex f) (.single 1 (N⁻¹ : ℂ) * derivative ℂ φ) := by
  have deriv_eq : normalizedDerivOfComplex f =
      (fun τ : ℍ => (N⁻¹ : ℂ) * qParam N τ ^ (1 : ℤ)) *
        fun τ : ℍ => (derivative ℂ φ).eval (qParam N τ) := by
    ext τ
    simp only [Pi.mul_apply, normalizedDerivOfComplex, (hf.hasDerivAt τ).deriv]
    field_simp
  rw [deriv_eq]
  exact (hasQExpansion_single 1 _).mul
    (hasQExpansion_eval (derivative_mem_convergent hf.mem_convergent))
theorem mul_right_cancel {g' : ℍ → ℂ} (hφ : φ ≠ 0) (hg : MDiff g) (hg' : MDiff g')
    (mul_eq : g * f = g' * f) : g = g' := by
  rw [← sub_eq_zero, ← sub_mul, UpperHalfPlane.mul_eq_zero_iff (hg.sub hg') hf.mdifferentiable,
    hf.eq_zero_iff] at mul_eq
  exact sub_eq_zero.1 (mul_eq.resolve_right hφ)
open Metric in
theorem exists_norm_le (regular : 0 ≤ φ.orderTop) (c : ℍ) :
    ∃ u : ℍ, u.im = c.im ∧ ∀ z : ℍ, c.im ≤ z.im → ‖f z‖ ≤ ‖f u‖ := by
  have pos : 0 < ‖qParam N c‖ := norm_pos_iff.2 (qParam_ne_zero _)
  obtain ⟨q, hq, largest⟩ := Complex.exists_mem_frontier_isMaxOn_norm isBounded_ball
    (nonempty_ball.2 pos) <| (differentiableOn_eval_of_zero_le_orderTop hf.mem_convergent
      regular).diffContOnCl_ball (closedBall_subset_ball (norm_qParam_lt_one N c))
  obtain ⟨u, im_eq, rfl⟩ := exists_qParam_eq_of_mem_sphere (frontier_ball_subset_sphere hq)
  refine ⟨u, im_eq, fun z hz ↦ ?_⟩
  have inside : qParam N z ∈ closure (ball 0 ‖qParam N c‖) := by
    rw [closure_ball _ pos.ne', mem_closedBall_zero_iff]
    simp only [norm_qParam, coe_im, neg_mul, neg_div]
    gcongr
  simpa [hf.eval_qParam] using largest inside
omit [NeZero N] in
theorem comp_of_qParam_eq {v : ℍ → ℍ} {ζ : ℂˣ} (hv : ∀ τ, qParam N (v τ) = ζ * qParam N τ) :
    HasQExpansion N (fun τ => f (v τ)) (rescale ζ φ) := fun τ => by
  simpa [hv, mul_zpow, mul_assoc, mul_left_comm] using hf (v τ)
omit [NeZero N] in
theorem vadd {b : ℝ} {ζ : ℂˣ} (root : ζ = qParam N b) :
    HasQExpansion N (fun τ => f (b +ᵥ τ)) (rescale ζ φ) :=
  hf.comp_of_qParam_eq (by simp [root, Complex.qParam_add])
theorem coeff_eq_of_T_zpow_smul (hg : HasQExpansion N g ψ) {b : ℤ}
    (eq : ∀ τ, f (ModularGroup.T ^ b • τ) = g τ) (m : ℤ) :
    ψ.coeff m = ZMod.stdAddChar (b * m : ZMod N) * φ.coeff m := by
  let ζ := (ZMod.stdAddChar.val_isUnit (b : ZMod N)).unit
  have root : ζ = qParam N (b : ℝ) := by simp [ζ, ZMod.stdAddChar_coe, qParam]
  obtain rfl : ψ = rescale ζ φ :=
    hg.unique (by simpa only [← modular_T_zpow_smul, eq] using hf.vadd root)
  simp [ζ, ← AddChar.map_zsmul_eq_zpow, mul_comm]
theorem coeff_eq_zero_of_not_dvd (periodic : ∀ τ, f (ModularGroup.T • τ) = f τ) {m : ℤ}
    (hm : ¬(N : ℤ) ∣ m) : φ.coeff m = 0 :=
  eq_zero_of_eq_stdAddChar_mul ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).not.2 hm)
    (by simpa using hf.coeff_eq_of_T_zpow_smul hf (b := 1) periodic m)
end Modular.HasQExpansion
theorem Modular.exists_hasQExpansion (hf : MDiff f) (periodic : ∀ τ, f ((N : ℝ) +ᵥ τ) = f τ) {A : ℤ}
    (bounded : IsBoundedAtImInfty fun τ : ℍ => qParam N τ ^ A * f τ) :
    ∃ φ, HasQExpansion N f φ ∧ (-A : ℤ) ≤ φ.orderTop := by
  have monomial : HasQExpansion N (fun τ => qParam N τ ^ A) (HahnSeries.single A 1) := by
    simpa only [one_mul] using hasQExpansion_single (N := N) A 1
  let g (τ : ℍ) := qParam N τ ^ A * f τ
  have series : HasQExpansion N g (qExpansion N g) := hasQExpansion_ofPowerSeries_iff.2 <|
    hasSum_qExpansion (mod_cast NeZero.pos N)
      (periodic_comp_ofComplex fun τ => (have eqStep1 := monomial.vadd_eq τ; have eqStep2 := periodic τ; congr(($eqStep1) * ($eqStep2))))
      (monomial.mdifferentiable.mul hf) bounded
  exact ⟨_, by simpa [g, Pi.mul_def, zpow_ne_zero, qParam_ne_zero] using
    (hasQExpansion_single (-A) 1).mul series,
    ((startsWith_single (-A) 1).mul (startsWith_ofPowerSeries _)).le_orderTop⟩
namespace Modular.QSeriesFunction
variable {F G : QSeriesFunction N}
theorem ext (eq : ∀ τ, F τ = G τ) : F = G :=
  series_injective (F.hasQExpansion.unique (funext eq ▸ G.hasQExpansion :))
theorem mdifferentiable (F : QSeriesFunction N) : MDiff F :=
  F.hasQExpansion.mdifferentiable
theorem orderAt_prod {ι : Type*} (s : Finset ι) (F : ι → QSeriesFunction N) (τ : ℍ) :
    orderAt (∏ i ∈ s, F i :) τ = ∑ i ∈ s, orderAt (F i) τ := by
  induction s using Finset.cons_induction with
  | empty => exact orderAt_of_ne_zero one_ne_zero
  | cons i s hi ih => simp [orderAt_mul, mdifferentiable, ih, -map_prod]
noncomputable def deriv : QSeriesFunction N →ₗ[ℂ] QSeriesFunction N where
  toFun F := F.hasQExpansion.normalizedDeriv.toQSeriesFunction
  map_add' _ _ := series_injective (by simp [mul_add])
  map_smul' _ _ := series_injective (by ext; simp [HahnSeries.coeff_single_mul, mul_left_comm])
@[simp] theorem coe_deriv (F : QSeriesFunction N) : F.deriv = normalizedDerivOfComplex F := (rfl)
@[simp] theorem coeff_series_deriv (F : QSeriesFunction N) (n : ℤ) :
    F.deriv.series.coeff n = n / N * F.series.coeff n := by
  simp [deriv, HahnSeries.coeff_single_mul, field]
theorem dvd_of_coe_eq_mul {h : ℍ → ℂ} (hh : MDiff h) (ne : G.series ≠ 0) (eq : F = h * G) :
    G ∣ F := by
  have periodic : (fun τ : ℍ => h ((N : ℝ) +ᵥ τ)) = h := by
    have cancel := G.hasQExpansion.mul_right_cancel ne (hh.comp_smul (ModularGroup.T ^ (N : ℤ))) hh
    simp only [modular_T_zpow_smul, Int.cast_natCast] at cancel
    exact cancel (funext fun τ => by
      simpa [eq, G.hasQExpansion.vadd_eq] using F.hasQExpansion.vadd_eq τ)
  have leading : G.series.coeff G.series.order ≠ 0 := by simpa using ne
  have limit : Tendsto (fun τ : ℍ => qParam N τ ^ (G.series.order - F.series.order) * h τ)
      atImInfty (𝓝 (F.series.coeff F.series.order / G.series.coeff G.series.order)) := by
    rw [← tendsto_mul_iff_of_ne_zero (G.hasQExpansion.tendsto_zpow_mul (startsWith_order _))
      leading]
    convert F.hasQExpansion.tendsto_zpow_mul (startsWith_order _) using 2 <;>
      simp [eq, zpow_sub₀, qParam_ne_zero, leading, field]
  obtain ⟨χ, hχ, -⟩ := exists_hasQExpansion hh (congrFun periodic) (limit.isBigO_one ℝ)
  exact Dvd.intro_left hχ.toQSeriesFunction (ext (congrFun eq.symm))
theorem dvd_of_orderAt_le (ne : G.series ≠ 0) (le_order : ∀ τ, orderAt G τ ≤ orderAt F τ) :
    G ∣ F := by
  obtain ⟨K, hK, eq⟩ := exists_eq_mul_of_orderAt_le F.mdifferentiable G.mdifferentiable le_order
  exact dvd_of_coe_eq_mul hK ne (eq.trans (mul_comm ..))
theorem isUnit_of_ne_zero (ne_zero : ∀ τ, F τ ≠ 0) : IsUnit F := by
  have ne : F.series ≠ 0 := fun zero => ne_zero I (by simp [series_eq_zero.1 zero])
  exact isUnit_of_dvd_one (dvd_of_orderAt_le ne fun τ => by simp [orderAt_of_ne_zero (ne_zero τ)])
end Modular.QSeriesFunction
theorem Modular.HasQExpansion.zpow (hf : HasQExpansion N f φ) (ne_zero : ∀ τ, f τ ≠ 0) (n : ℤ) :
    HasQExpansion N (f ^ n) (φ ^ n) := by
  let u := (hf.toQSeriesFunction.isUnit_of_ne_zero ne_zero).unit
  have values : ⇑(u ^ n).val = f ^ n := funext fun τ => map_units_zpow (QSeriesFunction.value τ) u n
  simpa [values, map_units_zpow, u] using (u ^ n).val.hasQExpansion
end
end

-- Lib.Complex.Germ.Basic
section
open Asymptotics Filter LaurentSeries Metric MvPolynomial Set Topology
noncomputable section
theorem MeromorphicAt.isPolyBounded {f : ℂ → ℂ} (hf : MeromorphicAt f 0) :
    IsPolyBounded (𝓝[≠] 0) f (·⁻¹) := by
  obtain ⟨n, analytic⟩ := hf
  have bounded : IsPolyBounded (𝓝[≠] 0) (fun s ↦ s ^ n * f s) (·⁻¹) :=
    ⟨0, by simpa using! (analytic.continuousAt.isBigO_one ℝ).mono nhdsWithin_le_nhds⟩
  exact ((isPolyBounded_self.pow n).mul bounded).congr
    (eventually_mem_nhdsWithin.mono fun s (ne : s ≠ 0) ↦ by simp [ne])
theorem IsPolyBounded.meromorphicAt {f : ℂ → ℂ} (growth : IsPolyBounded (𝓝[≠] 0) f (·⁻¹))
    (analytic : ∀ᶠ s in 𝓝[≠] 0, AnalyticAt ℂ f s) : MeromorphicAt f 0 := by
  obtain ⟨n, growth⟩ := growth
  have small : Tendsto (fun s : ℂ ↦ ‖s‖ * (‖s‖ + 1) ^ n) (𝓝[≠] 0) (𝓝 0) :=
    (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  have lim : Tendsto (fun s ↦ s ^ (n + 1) * f s) (𝓝[≠] 0) (𝓝 0) := IsBigO.trans_tendsto
    (calc (fun s ↦ s ^ (n + 1) * f s)
      _ =O[𝓝[≠] 0] fun s ↦ ‖s‖ ^ (n + 1) * (1 + ‖s⁻¹‖) ^ n :=
          ((isBigO_refl ..).norm_right.pow _).mul growth
      _ =ᶠ[𝓝[≠] 0] _ := eventually_mem_nhdsWithin.mono fun s (ne : s ≠ 0) ↦ by
          simp [pow_succ', mul_assoc, ← mul_pow, mul_add, ne]) small
  exact ⟨n + 1, Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    (analytic.mono fun s _ ↦ by fun_prop) (continuousAt_iff_punctured_nhds.2 (by simpa using lim))⟩
theorem LaurentSeries.HasSumNearZero.substXPow {f : ℂ → ℂ} {φ : ℂ⸨X⸩} (h : φ.HasSumNearZero f)
    (N : ℕ) [NeZero N] : (substXPow N φ).HasSumNearZero fun s ↦ f (s ^ N) :=
  mem_of_superset ((Complex.map_pow_nhdsNE_zero N).le h) fun _ ↦ hasSum_substXPow_iff.2
def meromorphicGerms : IntermediateField ℂ ℂ⸨X⸩ where
  carrier := {φ | ∃ f, φ.HasSumNearZero f}; add_mem' := fun ⟨_, hf⟩ ⟨_, hg⟩ ↦ ⟨_, hf.add hg⟩
  mul_mem' := fun ⟨_, hf⟩ ⟨_, hg⟩ ↦ ⟨_, hf.mul hg⟩
  algebraMap_mem' c := ⟨_, hasSumNearZero_const c⟩
  inv_mem' := fun _ ⟨_, hf⟩ ↦ ⟨_, hf.inv⟩
namespace meromorphicGerms
variable {f g : ℂ → ℂ} {φ ψ : meromorphicGerms}
theorem hasSumNearZero_val (φ : meromorphicGerms) : φ.val.HasSumNearZero φ.val.eval :=
  φ.2.elim fun _ h ↦ h.congr h.eval_eq.symm
theorem eq_of_eventuallyEq (hf : φ.val.HasSumNearZero f) (hg : ψ.val.HasSumNearZero g)
    (eq : f =ᶠ[𝓝[≠] 0] g) : φ = ψ :=
  Subtype.ext ((hf.eq_iff hg).2 eq)
theorem hasSumNearZero_aeval {ι k : Type*} [CommRing k] [Algebra k ℂ] {f : ℂ → ι → ℂ}
    {φ : ι → meromorphicGerms} (h : ∀ i, (φ i).val.HasSumNearZero (f · i)) (P : MvPolynomial ι k) :
    (aeval φ P).val.HasSumNearZero fun s ↦ aeval (f s) P := by
  induction P using induction_on with
  | C c => simpa [IsScalarTower.algebraMap_apply k ℂ meromorphicGerms] using
      hasSumNearZero_const (algebraMap k ℂ c)
  | add P Q hP hQ => simpa using hP.add hQ
  | mul_X P i hP => simpa using hP.mul (h i)
def param : meromorphicGerms := ⟨_, _, hasSumNearZero_single 1 1⟩
@[simp] theorem val_param : param.val = .single 1 1 := rfl
theorem transcendental_param : Transcendental ℂ param :=
  mt (·.algHom meromorphicGerms.val) ((startsWith_single 1 1).transcendental one_ne_zero)
theorem hasSumNearZero_param_zpow (n : ℤ) : (param ^ n).val.HasSumNearZero (· ^ n) := by
  have power : (param ^ n).val = param.val ^ n := map_zpow₀ meromorphicGerms.val param n
  simpa [power, ← RatFunc.single_zpow] using hasSumNearZero_single n 1
def expand (N : ℕ+) : meromorphicGerms →ₐ[ℂ] meromorphicGerms :=
  ((substXPow N).comp meromorphicGerms.val).codRestrict meromorphicGerms.toSubalgebra fun φ ↦
    φ.2.elim fun _ h ↦ ⟨_, h.substXPow N⟩
@[simp] theorem val_expand (N : ℕ+) : (expand N φ).val = substXPow N φ.val := rfl
theorem exists_complexPoint_family_represents {k A : Type} [Field k] [Algebra k ℂ] [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] (φ : A →ₐ[k] meromorphicGerms) :
    ∃ z : ℂ → ComplexPoint k A,
      (∀ a, (φ a).val.HasSumNearZero (z · a)) ∧ ∀ᶠ s in 𝓝[≠] 0, ContinuousAt z s := by
  obtain ⟨S, generates⟩ := Algebra.FiniteType.out (R := k) (A := A)
  obtain ⟨r, pos, disc⟩ :=
    mem_nhdsWithin_iff.1 (S.eventually_all.2 fun a _ ↦ hasSumNearZero_val (φ a))
  let χ : A →ₐ[k] ℂ⸨X⸩ := (meromorphicGerms.val.restrictScalars k).comp φ
  let C := (convergent r).restrictScalars k
  have converges (a) : χ a ∈ C :=
    Algebra.adjoin_le (S := C.comap χ) (fun a ha s hs ↦ (disc hs a ha).summable)
      (generates.ge trivial)
  have near : ball 0 r \ {0} ∈ 𝓝[≠] (0 : ℂ) := sdiff_mem_nhdsWithin_compl (ball_mem_nhds 0 pos) _
  have points : ∀ᶠ s in 𝓝[≠] 0, ∃ x : ComplexPoint k A, ∀ a, (χ a).eval s = x a :=
    eventually_of_mem near
    fun s hs ↦ ⟨((evalHom hs).restrictScalars k).comp (χ.codRestrict C converges),
      fun _ ↦ rfl⟩
  obtain ⟨z, hz⟩ := points.choice
  refine ⟨z, fun a ↦ (hasSumNearZero_val (φ a)).congr (hz.mono fun _ eq ↦ eq a), ?_⟩
  filter_upwards [near, eventually_nhdsNE_eventually_nhds_iff.2 hz] with s mem sums
  exact ComplexPoint.tendsto_iff.2 fun a ↦
    (analyticOnNhd_eval (converges a) s mem).continuousAt.congr (sums.mono fun _ eq ↦ eq a)
theorem exists_algHom_represents {k A : Type*} [CommRing k] [Algebra k ℂ] [CommRing A] [Algebra k A]
    {z : ℂ → A →ₐ[k] ℂ} (meromorphic : ∀ a, MeromorphicAt (z · a) 0) :
    ∃ χ : A →ₐ[k] meromorphicGerms, ∀ a, (χ a).val.HasSumNearZero (z · a) := by
  choose φ hχ using fun a ↦ (meromorphic a).exists_hasSumNearZero
  let χ (a) : meromorphicGerms := ⟨φ a, _, hχ a⟩
  have const (r : k) : χ (algebraMap k A r) = algebraMap ℂ _ (algebraMap k ℂ r) :=
    eq_of_eventuallyEq (hχ _) (hasSumNearZero_const _) (by simp)
  exact ⟨{ toFun := χ
           map_one' := by simpa using const 1
           map_mul' a b := eq_of_eventuallyEq (hχ _) ((hχ a).mul (hχ b)) (by simp)
           map_zero' := by simpa using const 0
           map_add' a b := eq_of_eventuallyEq (hχ _) ((hχ a).add (hχ b)) (by simp)
           commutes' r := by rw [const, ← IsScalarTower.algebraMap_apply] }, hχ⟩
end meromorphicGerms
end
end

-- Lib.Valuation.AbsoluteValue.ValuativeCriteria
section
open Pointwise Submodule
open scoped NNReal nonZeroDivisors
section KrullAkizuki
variable {R E : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R] [Ring.KrullDimLE 1 R]
  [Field E] [Algebra R E] [IsFractionRing R E]
open Order in
theorem Ring.lt_ord_of_chain {a : R} (ha : a ∈ R⁰) {J : ℕ → Ideal R} {n : ℕ}
    (chain : ∀ i ≤ n, J i < J (i + 1)) (le : a • J (n + 1) ≤ J 0) :
    n < ord R a := by
  have steps (i) (hi : i ≤ n + 1) : coheight (J i) + i ≤ coheight (J 0) := by
    induction i with
    | zero => simp
    | succ i ih =>
      grw [← ih (by omega), ← coheight_add_one_le (chain i (by omega))]
      simp [add_assoc, add_comm]
  set I := J (n + 1)
  obtain ⟨s, mem, ne⟩ := I.exists_mem_ne_zero_of_ne_bot (chain n le_rfl).ne_bot
  have finite := calc coheight I
    _ ≤ coheight (Ideal.span {s}) := coheight_anti (by simpa)
    _ < ⊤ := Module.length_quotient.symm.trans_lt (ord_lt_top (by simpa))
  have count := calc coheight I + (n + 1)
    _ ≤ coheight (J 0) := steps _ le_rfl
    _ ≤ coheight (a • I) := coheight_anti le
    _ = coheight I + ord R a := by
      simpa only [ord, Module.length_quotient] using Module.length_eq_add_of_exact _ _
        (I.mulQuot_injective ha) I.quotOfMul_surjective I.exact_mulQuot_quotOfMul
  exact ENat.natCast_add_one_le_iff.1 ((ENat.add_le_add_iff_left finite.ne).1 count)
theorem Subalgebra.isNoetherianRing_of_krullDimLE_one (A : Subalgebra R E) :
    IsNoetherianRing A := by
  refine isNoetherian_iff.2 <| wellFounded_iff_isEmpty_descending_chain.2 ⟨fun ⟨I, chain⟩ ↦ ?_⟩
  choose x mem notMem using fun i ↦ IsConcreteLE.exists_of_lt (chain i)
  have denominator (r) : ∃ s : R⁰, ∀ i ≤ r, ∃ u, algebraMap R A u = (s : R) • x i := by
    simpa [Subtype.ext_iff] using! IsLocalization.exist_integer_multiples R⁰ (.Iic r) (x · : ℕ → E)
  obtain ⟨b, numerator⟩ := denominator 0
  obtain ⟨a, a_eq⟩ := numerator 0 le_rfl
  have a_mem : algebraMap R A a ∈ I 1 := a_eq ▸ smul_of_tower_mem _ _ (mem 0)
  have x_ne : x 0 ≠ 0 := fun zero ↦ notMem 0 (by simp [zero])
  have ha : a ∈ R⁰ := by simpa [← a_eq] using smul_ne_zero (nonZeroDivisors.coe_ne_zero b) x_ne
  obtain ⟨r, r_eq⟩ := ENat.ne_top_iff_exists.1 (Ring.ord_ne_top ha)
  obtain ⟨s, integral⟩ := denominator (r + 1)
  let J (i) : Ideal R := Ideal.under R ((s : R) • I (i + 1))
  have mem_iff {u i} : u ∈ J i ↔ ∃ z ∈ I (i + 1), (s : R) • z = algebraMap R A u := .rfl
  have strict (i) (le : i ≤ r) : J i < J (i + 1) := by
    obtain ⟨u, eq⟩ := integral (i + 1) (by omega)
    exact IsConcreteLE.lt_iff_le_and_exists.2
      ⟨Ideal.comap_mono (smul_mono_right _ (chain _).le), u, by simp [mem_iff, eq, mem, notMem]⟩
  have below : a • J (r + 1) ≤ J 0 := by
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨z, -, eq⟩ := mem_iff.1 hu
    exact mem_iff.2 ⟨_, Ideal.mul_mem_right z _ a_mem, by simp [← eq]⟩
  exact (Ring.lt_ord_of_chain ha strict below).ne r_eq
end KrullAkizuki
open FunctionField in
theorem Subalgebra.exists_isNoetherianRing_of_not_isUnit {k K : Type*} [CommRing k] [Field K]
    [Algebra k K] (R : Subalgebra k K) [IsNoetherianRing R] {t : R} (nonunit : ¬IsUnit t) :
    ∃ (E : Subfield K) (W : ValuationSubring K), IsNoetherianRing (W.comap E.subtype) ∧
      (∀ r ∈ R, r ∈ E ∧ r ∈ W) ∧ W.valuation t < 1 := by
  obtain ⟨𝔭, h𝔭⟩ := Ideal.nonempty_minimalPrimes (Ideal.span_singleton_ne_top nonunit)
  have := h𝔭.isPrime
  obtain ⟨W, hW, rfl⟩ := exists_eq_centre 𝔭
  have t_mem : t ∈ centre R W hW := h𝔭.1.2 (Ideal.mem_span_singleton_self t)
  let A := localAt R W
  have := IsLocalization.isNoetherianRing (centre R W hW).primeCompl A inferInstance
  have : Ring.KrullDimLE 1 A := Ring.krullDimLE_iff.2 <| by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height (centre R W hW) A]
    exact mod_cast Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ h𝔭
  let E := Subfield.closure (A.toSubring : Set K)
  have A_le : A.toSubring ≤ E.toSubring := Subfield.subset_closure
  let : Algebra A E := (Subring.inclusion A_le).toAlgebra
  have : FaithfulSMul A E :=
    (faithfulSMul_iff_algebraMap_injective ..).2 (Subring.inclusion_injective A_le)
  have : IsFractionRing A E := .of_field _ _ fun z ↦ by
    obtain ⟨x, hx, y, hy, eq⟩ := Subfield.mem_closure_iff.1 z.2
    rw [Subring.closure_eq] at hx hy
    exact ⟨⟨x, hx⟩, ⟨y, hy⟩, Subtype.ext eq.symm⟩
  have above : (W.comap E.subtype).IsOver A := fun a ↦ (dominates_localAt hW).subset a.2
  have noetherian : IsNoetherianRing (W.comap E.subtype) :=
    above.toSubalgebra.isNoetherianRing_of_krullDimLE_one
  exact ⟨E, W, noetherian, fun r hr ↦ ⟨A_le (le_localAt R W hr), hW hr⟩, (mem_centre hW).1 t_mem⟩
theorem ValuationSubring.IsOver.exists_isNoetherianRing {k K : Type*} [CommRing k]
    [IsNoetherianRing k] [Field K] [Algebra k K] {O : ValuationSubring K} (hO : O.IsOver k)
    {T : Set K} (finite : T.Finite) :
    ∃ (E : Subfield K) (W : ValuationSubring K), IsNoetherianRing (W.comap E.subtype) ∧
      (∀ c, algebraMap k K c ∈ E ∧ algebraMap k K c ∈ W) ∧ T ⊆ E ∧
      ∀ a ∈ T, ∀ b ∈ T, W.valuation a ≤ W.valuation b ↔ O.valuation a ≤ O.valuation b := by
  let S := {0, 1} ∪ T ∪ T / T
  have finite_S : S.Finite := ((Set.toFinite _).union finite).union (finite.div finite)
  have one : 1 ∈ S := by simp [S]
  have subset : T ⊆ S := fun a ha ↦ .inl (.inr ha)
  let R := Algebra.adjoin k (S / S ∩ O)
  have : IsNoetherianRing R := isNoetherianRing_of_fg <|
    Subalgebra.fg_def.2 ⟨_, (finite_S.div finite_S).inter_of_left _, rfl⟩
  have R_le : R ≤ hO.toSubalgebra := Algebra.adjoin_le Set.inter_subset_right
  have quotient {x y} (hx : x ∈ S) (hy : y ∈ S) (le : O.valuation x ≤ O.valuation y) : x / y ∈ R :=
    Algebra.subset_adjoin ⟨Set.div_mem_div hx hy, O.div_mem_of_valuation_le le⟩
  obtain ⟨δ, ⟨hδ, small⟩, largest⟩ :=
    Set.exists_max_image {x ∈ S | O.valuation x < 1} O.valuation (finite_S.sep _) ⟨0, by simp [S]⟩
  have δ_mem : δ ∈ R := by simpa using quotient hδ one (by simpa using small.le)
  have nonunit : ¬IsUnit (⟨δ, δ_mem⟩ : R) := fun unit ↦
    small.ne ((isUnitIn_iff_isUnit.2 unit).valuation_eq_one R_le)
  obtain ⟨E, W, noetherian, contains, lt_one⟩ := R.exists_isNoetherianRing_of_not_isUnit nonunit
  have keeps_le {x y} (hx : x ∈ S) (hy : y ∈ S) (le : O.valuation x ≤ O.valuation y) :
      W.valuation x ≤ W.valuation y := by
    obtain rfl | ne := eq_or_ne y 0
    · simpa using le
    · exact (W.valuation_le_iff_div_mem ne).2 (contains _ (quotient hx hy le)).2
  have keeps_lt {a b} (ha : a ∈ T) (hb : b ∈ T) (lt : O.valuation a < O.valuation b) :
      W.valuation a < W.valuation b := by
    have ne : b ≠ 0 := by simpa using lt.ne_zero
    have mem : a / b ∈ S := .inr (Set.div_mem_div ha hb)
    have le : W.valuation (a / b) ≤ W.valuation δ :=
      keeps_le mem hδ (largest _ ⟨mem, by simpa [div_lt_one₀, zero_lt_iff, ne]⟩)
    simpa [div_lt_one₀, zero_lt_iff, ne] using le.trans_lt lt_one
  refine ⟨E, W, noetherian, fun c ↦ contains _ (R.algebraMap_mem c), fun a ha ↦ ?_,
    fun a ha b hb ↦ ⟨le_imp_le_of_lt_imp_lt (keeps_lt hb ha), keeps_le (subset ha) (subset hb)⟩⟩
  obtain le | le := le_total (O.valuation a) (O.valuation 1)
  · simpa using (contains _ (quotient (subset ha) one le)).1
  · simpa using (contains _ (quotient one (subset ha) le)).1
instance {K : Type*} [Field K] {O : ValuationSubring K} [IsNoetherianRing O] :
    MulArchimedean O.ValueGroup := by
  refine ⟨O.valuation_surjective.forall₂.2 fun x y large ↦ ?_⟩
  by_contra! small
  have mem (n : ℕ) : y ^ n ∈ O ∙ x :=
    mem_span_singleton.2 ((O.valuation_le_iff _ _).1 (by simpa using (small n).le))
  obtain ⟨n, largest⟩ :=
    O.valuation.exists_forall_le_of_fg (fg_span_singleton x) O.valuation_le_one mem
  exact (largest (n + 1)).not_gt (by simpa using pow_lt_pow_right₀ large n.lt_succ_self)
theorem IsValuativelyDominated.of_real_valuation {k K ι : Type*} [CommRing k]
    [IsNoetherianRing k] [Field K] [Algebra k K] [Finite ι] {a : K} {b : ι → K}
    (h : ∀ v : Valuation K ℝ≥0, (∀ c, v (algebraMap k K c) ≤ 1) → ∃ j, v a ≤ v (b j)) :
    IsValuativelyDominated k a b := by
  intro O hO
  let T := insert a (Set.range b)
  obtain ⟨E, W, noetherian, constants, subset, same⟩ := hO.exists_isNoetherianRing T.toFinite
  obtain ⟨u, equiv⟩ := (W.comap E.subtype).valuation.exists_isEquiv_real
  obtain ⟨v, rfl⟩ := FunctionField.exists_valuation_comap_eq K u
  have le_iff {x y} (hx : x ∈ E) (hy : y ∈ E) : v x ≤ v y ↔ W.valuation x ≤ W.valuation y :=
    equiv.trans (W.isEquiv_valuation_comap _) ⟨x, hx⟩ ⟨y, hy⟩
  obtain ⟨j, le⟩ := h v fun c ↦ by simpa [constants c] using le_iff (constants c).1 E.one_mem
  have ⟨ha, hb⟩ : a ∈ T ∧ b j ∈ T := by simp [T]
  exact ⟨j, by rwa [le_iff (subset ha) (subset hb), same _ ha _ hb] at le⟩
theorem Ideal.mem_integralClosure_of_forall_valuation {R : Type*} (S : Type*) [CommRing R]
    [IsNoetherianRing R] [CommRing S] [IsDomain S] [Algebra R S] [FaithfulSMul R S] {J : Ideal R}
    {a : R} (bound : ∀ v : Valuation S ℝ≥0, (∀ c, v (algebraMap R S c) ≤ 1) →
      ∃ b ∈ J, v (algebraMap R S a) ≤ v (algebraMap R S b)) : a ∈ J.integralClosure := by
  let φ := Algebra.ofId R (FractionRing S)
  obtain ⟨n, t, rfl⟩ : ∃ (n : ℕ) (t : Fin (n + 1) → R), span (Set.range t) = J := by
    obtain ⟨n, t, rfl⟩ := fg_iff_exists_fin_generating_family.1 J.fg_of_isNoetherianRing
    exact ⟨n, Fin.cons 0 t, by simp⟩
  have dominated : IsValuativelyDominated R (φ a) (φ ∘ t) := by
    refine .of_real_valuation fun v integral ↦ ?_
    obtain ⟨b, hb, le : v (φ a) ≤ v (φ b)⟩ := bound (v.comap (algebraMap S _)) integral
    obtain ⟨l, largest⟩ := Finite.exists_max fun l ↦ v (φ (t l))
    refine ⟨l, le.trans ?_⟩
    exact (v.comap φ.toRingHom).le_of_mem_span hb integral (Set.forall_mem_range.2 largest)
  set J := span (Set.range t)
  let image := Submodule.map φ.toLinearMap
  obtain ⟨_, criterion⟩ := dominated.exists_isReduction
  obtain ⟨-, N, eq⟩ : (image J).IsReduction ((R ∙ φ a) ⊔ image J) :=
    criterion _ fun l _ ↦ ⟨_, subset_span ⟨l, rfl⟩, rfl⟩
  have reduction : J.IsReduction (span {a} ⊔ J) :=
    ⟨le_sup_right, N, map_injective_of_injective (f := φ.toLinearMap)
      (FaithfulSMul.algebraMap_injective ..) <| by
        simpa [Submodule.map_pow, Submodule.map_mul, span, Submodule.map_span] using eq⟩
  exact le_integralClosure_of_isReduction reduction (mem_sup_left (mem_span_singleton_self a))
end

-- Lib.Theta.SiegelSpace.BergmanCurvature
section
open Complex Matrix Filter Topology Submodule SeveralVariables
open scoped InnerProductSpace Matrix.Norms.Frobenius
variable {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
theorem IsNormalFrame.laplacianGE_log_gramDet_of_isSymm {F : ℂ → Matrix ι ι ℂ} {c : Matrix ι ι ℂ}
    (frame : IsNormalFrame F (cᴴ * c)) {y : σ → ℂ → Matrix ι ι ℂ}
    (hy : ∀ s, AnalyticAt ℂ (fun t ↦ (F t)ᵀ * y s t * F t) 0) (symm : c.IsSymm)
    (mem : c ∈ span ℂ (Set.range (y · 0))) :
    LaplacianGE (fun t ↦ Fintype.card ι * ENNReal.log ‖gramDet (y · t)‖ₑ) (2 * ‖c‖ ^ 2) := by
  have swap : (cᴴ * c)ᵀ = c * cᴴ := by rw [transpose_mul, symm.eq, symm.conjTranspose.eq]
  have conjugate : IsNormalFrame (fun t ↦ (F t)ᵀᴴ) (c * cᴴ) := by
    obtain @⟨k, start, hk, centre, gram⟩ := frame
    refine .intro (k := fun t ↦ (k t)ᵀ) (by simp [start]) (by fun_prop) (by rw [centre, swap]) ?_
    filter_upwards [gram] with t gram
    simpa using! congr($gramᵀ)
  let Q (e) := (⟪e, c * cᴴ * e + e * (cᴴ * c)⟫_ℂ).re
  have Q_eq (e) : Q e = ‖cᴴ * e‖ ^ 2 + ‖e * cᴴ‖ ^ 2 := by
    simp [Q, frobenius_norm_sq_eq_trace, inner_eq_trace, mul_assoc, trace_mul_comm c]
  have griffiths : LaplacianGE (fun t ↦ ENNReal.log ‖gramDet (y · t)‖ₑ) (Q c / ‖c‖ ^ 2) :=
    frame.laplacianGE_log_gramDet conjugate hy (fun e _ ↦ (Q_eq e).ge.trans' (by positivity)) mem
  have le : 2 * ‖c‖ ^ 2 ≤ Fintype.card ι * (Q c / ‖c‖ ^ 2) := by
    rw [Q_eq, ← frobenius_norm_transpose (cᴴ * c), swap]
    linear_combination 2 * norm_sq_le_card_mul_norm_mul_conjTranspose c
  exact (griffiths.const_mul (Fintype.card ι).cast_nonneg).mono le
theorem IsNormalFrame.mul_inv_one_add {ρ W : ℂ → Matrix ι ι ℂ} {c} (start : ρ 0 = 1)
    (zero : W 0 = 0) (hW : HasDerivAt W c 0) (gram : ∀ t, (ρ t)ᴴ * ρ t = 1 + (W t)ᴴ + W t) :
    IsNormalFrame (fun t ↦ ρ t * (1 + W t)⁻¹) (cᴴ * c) := by
  let Λ (t) := 1 + W t
  let u (t) := dslope W 0 t * (Λ t)⁻¹
  have hΛ : ContinuousAt Λ 0 := hW.continuousAt.const_add 1
  obtain ⟨unit : ∀ᶠ t in 𝓝 0, (Λ t).det ≠ 0, inverse⟩ := hΛ.matrix_inv (by simp [Λ, zero])
  have hu : ContinuousAt u 0 := (continuousAt_dslope_same.2 hW.differentiableAt).mul inverse
  refine .intro (k := fun t ↦ (u t)ᴴ * u t) (by simp [start, zero]) (hu.star.mul hu)
    (by simp [u, Λ, zero, hW.deriv]) (unit.mono fun t ne ↦ ?_)
  have square : (ρ t)ᴴ * ρ t = (Λ t)ᴴ * Λ t - (W t)ᴴ * W t := by
    simp [gram, Λ, mul_add, add_mul, ← add_assoc]
  have slope : W t * (Λ t)⁻¹ = t • u t := by
    simpa [zero] using (have eqStep1 := sub_smul_dslope W 0 t; congr(($eqStep1) * (Λ t)⁻¹)).symm
  calc _ = (Λ t)⁻¹ᴴ * ((ρ t)ᴴ * ρ t) * (Λ t)⁻¹ := by simp only [Λ, conjTranspose_mul, mul_assoc]
    _ = 1 - (W t * (Λ t)⁻¹)ᴴ * (W t * (Λ t)⁻¹) := by
        simp [square, mul_sub, sub_mul, mul_assoc, conjTranspose_nonsing_inv, ne]
    _ = _ := by simp [slope, smul_smul, mul_conj', ← Complex.coe_smul]
namespace SiegelSpace
theorem conjTranspose_sqrtIm_mul_inv_mul_self (τ₀ τ : SiegelSpace ι) :
    letI V := τ₀.bergmanCoord ((2 * I)⁻¹ • (τ.coord - τ₀.coord))
    letI ρ := τ.sqrtIm * τ₀.sqrtIm⁻¹
    ρᴴ * ρ = 1 + Vᴴ + V := by
  rw [bergmanCoord_apply]
  set Z := ofSym2 ((2 * I)⁻¹ • (τ.coord - τ₀.coord))
  have im_eq : τ₀.sqrtIm * τ₀.sqrtIm + Zᴴ + Z = τ.sqrtIm * τ.sqrtIm := by
    ext j k
    simp [sqrtIm_mul_self, show Z = (2 * I)⁻¹ • (τ.val - τ₀.val) from rfl, imPart, Complex.ext_iff,
      (isSymm _).apply j k]
    ring
  calc _ = τ₀.sqrtIm⁻¹ * (τ₀.sqrtIm * τ₀.sqrtIm + Zᴴ + Z) * τ₀.sqrtIm⁻¹ := by
        simp [im_eq, conjTranspose_nonsing_inv, mul_assoc]
    _ = _ := by simp [conjTranspose_nonsing_inv, mul_add, add_mul, mul_assoc]
noncomputable def bergmanDensity (τ : SiegelSpace ι) (B : σ → Sym2 ι → ℂ) : ℝ :=
  (gramDet fun s ↦ τ.bergmanCoord (B s)) ^ Fintype.card ι * τ.imPart.det ^ 2
theorem laplacianGE_log_bergmanDensity {τ : ℂ → SiegelSpace ι}
    (hτ : AnalyticAt ℂ (fun t ↦ (τ t).coord) 0) {B : σ → ℂ → Sym2 ι → ℂ}
    (hB : ∀ s, AnalyticAt ℂ (B s) 0)
    (tangent : deriv (fun t ↦ (τ t).coord) 0 ∈ span ℂ (Set.range (B · 0))) :
    LaplacianGE (fun t ↦ ENNReal.log ‖(τ t).bergmanDensity (B · t)‖ₑ) 0 := by
  set γ := fun t ↦ (τ t).coord
  let θ := (τ 0).bergmanCoord
  let W (t : ℂ) := θ ((2 * I)⁻¹ • (γ t - γ 0))
  let c := θ ((2 * I)⁻¹ • deriv γ 0)
  let Λ (t : ℂ) := 1 + W t
  let F (t : ℂ) := (τ t).sqrtIm * (τ 0).sqrtIm⁻¹ * (Λ t)⁻¹
  have hW : HasDerivAt W c 0 := θ.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
    ((hτ.differentiableAt.hasDerivAt.sub_const _).fun_const_smul _)
  have frame : IsNormalFrame F (cᴴ * c) := .mul_inv_one_add (by simp) (by simp [W]) hW
    fun t ↦ conjTranspose_sqrtIm_mul_inv_mul_self (τ 0) (τ t)
  have hΛ : AnalyticAt ℂ Λ 0 :=
    analyticAt_const.add (θ.analyticAt_comp (hτ.sub analyticAt_const).fun_const_smul)
  have det : AnalyticAt ℂ (fun t ↦ (F t)⁻¹.det * (τ t).sqrtIm.det) 0 := by
    have det_Λ : AnalyticAt ℂ (fun t ↦ (Λ t).det) 0 :=
      analyticAt_det fun j k ↦ (entryLinearMap ℂ ℂ j k).analyticAt_comp hΛ
    simpa [F, mul_assoc, det_sqrtIm_ne_zero] using! det_Λ.mul analyticAt_const
  have forms (s) : AnalyticAt ℂ (fun t ↦ (F t)ᵀ * (τ t).bergmanCoord (B s t) * F t) 0 := by
    have inverse : AnalyticAt ℂ (fun t ↦ (Λ t)⁻¹) 0 := by
      simp only [nonsing_inv_eq_ringInverse]
      exact (analyticAt_inverse 1).comp_of_eq hΛ (by simp [Λ, W])
    refine ((inverse.mul (θ.analyticAt_comp (hB s))).mul inverse).congr (.of_forall fun t ↦ ?_)
    have symm : (Λ t)ᵀ = Λ t := isSymm_one.add (isSymm_bergmanCoord ..)
    simp [F, θ, symm, bergmanCoord_apply, transpose_nonsing_inv, mul_assoc]
  have mem : c ∈ span ℂ (Set.range fun s ↦ θ (B s 0)) := by
    simpa [c, ← Set.range_comp'] using
      smul_mem _ (2 * I)⁻¹ (apply_mem_span_image_of_mem_span θ tangent)
  let G (t) := gramDet fun s ↦ (τ t).bergmanCoord (B s t)
  have gain : LaplacianGE (fun t ↦ Fintype.card ι * ENNReal.log ‖G t‖ₑ) (2 * ‖c‖ ^ 2) :=
    frame.laplacianGE_log_gramDet_of_isSymm forms (isSymm_bergmanCoord ..) mem
  have loss {u a} (hu : LaplacianGE u a) :
      LaplacianGE (fun t ↦ u t + ENNReal.log ‖(τ t).imPart.det‖ₑ) (a - ‖c‖ ^ 2) := by
    simpa only [← frobenius_norm_sq_eq_trace, norm_det_sqrtIm_sq] using
      frame.laplacianGE_add_log_norm_sq det hu
  have log_eq (t) : ENNReal.log ‖(τ t).bergmanDensity (B · t)‖ₑ =
      Fintype.card ι * ENNReal.log ‖G t‖ₑ + ENNReal.log ‖(τ t).imPart.det‖ₑ +
        ENNReal.log ‖(τ t).imPart.det‖ₑ := by
    simp [G, bergmanDensity, ENNReal.log_mul_add, ENNReal.log_pow, sq, add_assoc]
  simp only [log_eq]
  exact (loss (loss gain)).mono (le_of_eq (by ring))
theorem plurisubharmonic_log_bergmanDensity {X : Type} [TopologicalSpace X]
    {p : RiemannDomain X (σ → ℂ)} {τ : X → SiegelSpace ι} (hτ : p.Holomorphic fun x ↦ (τ x).coord) :
    letI B x s := p.fderiv ℂ (fun x ↦ (τ x).coord) x (Pi.single s 1)
    p.Plurisubharmonic fun x ↦ ENNReal.log ‖(τ x).bergmanDensity (B x)‖ₑ := by
  let B x s := p.fderiv ℂ (fun x ↦ (τ x).coord) x (Pi.single s 1)
  have hB (s) : p.Holomorphic (B · s) := hτ.fderiv_apply _
  have point : Continuous τ := isOpenEmbedding_coord.isInducing.continuous_iff.2 hτ.continuous
  have inverse : Continuous fun x ↦ (τ x).sqrtIm⁻¹ :=
    (continuous_sqrtIm.matrix_inv det_sqrtIm_ne_zero).comp point
  have density : Continuous fun x ↦ (τ x).bergmanDensity (B x) := by
    have fields (s) := continuous_ofSym2.comp (hB s).continuous
    have him : Continuous fun x ↦ (τ x).imPart := continuous_imPart.comp point
    simp only [bergmanDensity, gramDet, gram, bergmanCoord_apply]
    fun_prop
  have continuous : Continuous fun x ↦ ENNReal.log ‖(τ x).bergmanDensity (B x)‖ₑ :=
    ENNReal.continuous_log.comp density.eNorm
  refine fun x ↦
    { upperSemicontinuousAt := (continuous.upperSemicontinuous _).comp (p.continuousAt_sheet x)
      ne_top := by simp
      laplacianGE γ hγ centre := ?_ }
  have velocity : ∑ s, deriv γ 0 s • B x s = deriv (fun t ↦ (τ (p.sheet x (γ t))).coord) 0 := by
    simp only [B, ← map_smul, ← map_sum, ← pi_eq_sum_univ', hτ.deriv_comp_sheet hγ centre]
  exact laplacianGE_log_bergmanDensity ((hτ x).comp_of_eq hγ centre)
    (fun s ↦ (hB s x).comp_of_eq hγ centre)
    ((mem_span_range_iff_exists_fun ℂ).2 ⟨deriv γ 0, by simpa [centre] using velocity⟩)
end SiegelSpace
end
