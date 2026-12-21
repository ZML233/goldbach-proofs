import Conjectures.Bsd.LfunctionRational.Part02
import Conjectures.Bsd.LfunctionRational.Part03
import Conjectures.Bsd.LfunctionRational.Part04
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.NumberTheory.ModularForms.Derivative
import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Mathlib.NumberTheory.ModularForms.QExpansion
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-
Adapted from OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics.
-/

/- @MOD OAI.NumberTheory.Transcendence.Exponential.ME.Ramanujan -/
section
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.ME.Modular

open Complex Derivative EisensteinSeries Filter ModularForm
open UpperHalfPlane hiding I
open scoped Manifold MatrixGroups Real Topology



def qmap : ℂ → ℂ := Function.Periodic.qParam 1

lemma qmap_apply (z : ℂ) : qmap z = exp ((2 * π * I) * z) := by
  simp [qmap, Function.Periodic.qParam]

lemma norm_qmap_lt (z : ℍ) : ‖qmap z‖ < 1 :=
  Function.Periodic.norm_qParam_lt_one one_pos z.im_pos

lemma exists_qmap {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) : ∃ z : ℍ, qmap z = q :=
  ⟨⟨_, Function.Periodic.im_invQParam_pos_of_norm_lt_one one_pos hq hq0⟩,
    Function.Periodic.qParam_right_inv one_ne_zero hq0⟩

lemma hasDerivAt_qmap (z : ℂ) : HasDerivAt qmap ((2 * π * I) * qmap z) z := by
  rw [funext qmap_apply]
  simpa [mul_comm ((2 * π * I))] using ((hasDerivAt_id' z).const_mul ((2 * π * I))).cexp


lemma tendsto_qmap : Tendsto (fun z : ℍ => qmap z) atImInfty (𝓝 0) :=
  qParam_tendsto_atImInfty one_pos


structure InQ (f : ℍ → ℂ) (g : ℂ → ℂ) : Prop where
  an {q : ℂ} : ‖q‖ < 1 → AnalyticAt ℂ g q
  eq (z : ℍ) : f z = g (qmap z)

namespace InQ

variable {f : ℍ → ℂ} {g : ℂ → ℂ}

lemma tendsto (h : InQ f g) : Tendsto f atImInfty (𝓝 (g 0)) := by
  rw [funext h.eq]
  exact (h.an (by simp)).continuousAt.tendsto.comp tendsto_qmap

lemma diff (h : InQ f g) : InQ (D f) (fun q => q * deriv g q) := by
  refine ⟨fun hq => analyticAt_id.mul (h.an hq).deriv, fun z => ?_⟩
  have he : f ∘ ofComplex =ᶠ[𝓝 (z : ℂ)] g ∘ qmap := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    rw [Function.comp_apply, h.eq, ofComplex_apply_of_im_pos hw]
    rfl
  rw [normalizedDerivOfComplex, he.deriv_eq,
    ((h.an (norm_qmap_lt z)).differentiableAt.hasDerivAt.comp _ (hasDerivAt_qmap z)).deriv]
  rw [← div_eq_inv_mul, div_eq_iff two_pi_I_ne_zero]
  ring

lemma tendsto_diff (h : InQ f g) : Tendsto (D f) atImInfty (𝓝 0) := by
  simpa only [zero_mul] using h.diff.tendsto

end InQ

lemma inQ_ofHasSum {f : ℍ → ℂ} {a : ℕ → ℂ}
    (h : ∀ z : ℍ, HasSum (fun n => a n * qmap z ^ n) (f z)) :
    InQ f (fun q => ∑' n, a n * q ^ n) := by
  refine ⟨?_, fun z => (h z).tsum_eq.symm⟩
  intro q hq
  simp only [← smul_eq_mul, ← FormalMultilinearSeries.ofScalars_sum_eq]
  apply FormalMultilinearSeries.analyticOnNhd
  obtain ⟨r,hqr,hr⟩ := exists_between hq
  have hr0 : 0 < r := (norm_nonneg q).trans_lt hqr
  obtain ⟨z,hz⟩ := exists_qmap (q := (r : ℂ)) (by simpa [abs_of_pos hr0]) (by exact_mod_cast hr0.ne')
  have hed : edist q 0 < (r.toNNReal : ENNReal) := by
    change edist q 0 < ENNReal.ofReal r
    rwa [edist_dist, dist_zero_right, ENNReal.ofReal_lt_ofReal_iff hr0]
  refine lt_of_lt_of_le hed (FormalMultilinearSeries.le_radius_of_summable _ ?_)
  simpa [hz, norm_mul, abs_of_pos hr0, hr0.le, FormalMultilinearSeries.ofScalars_norm]
    using (h z).summable.norm

lemma sum_E2 (z : ℍ) :
    HasSum (fun n => (eisCoeff 1 (-24) n : ℂ) * qmap z ^ n) (E2 z) := by
  simpa [qmap_apply, eisCoeff] using hasSum_qExpansion_E2 z

lemma sum_modular {k : ℤ} (f : ModularForm 𝒮ℒ k) (z : ℍ) :
    HasSum (fun n => (qExpansion 1 f).coeff n * qmap z ^ n) (f z) :=
  UpperHalfPlane.hasSum_qExpansion one_pos
    (SlashInvariantFormClass.periodic_comp_ofComplex f one_mem_strictPeriods_SL)
    (ModularFormClass.holo f) (ModularFormClass.bdd_at_infty f) z

lemma qexp_E4 (n : ℕ) :
    (qExpansion 1 E₄).coeff n = (eisCoeff 3 240 n : ℂ) := by
  rw [E_qExpansion_coeff _ ⟨2,rfl⟩]
  norm_num [eisCoeff, show bernoulli 4 = -1 / 30 by decide +kernel]

lemma qexp_E6 (n : ℕ) :
    (qExpansion 1 E₆).coeff n = (eisCoeff 5 (-504) n : ℂ) := by
  rw [E_qExpansion_coeff _ ⟨3,rfl⟩]
  norm_num [eisCoeff, show bernoulli 6 = 1 / 42 by decide +kernel]

lemma sum_E4 (z : ℍ) :
    HasSum (fun n => (eisCoeff 3 240 n : ℂ) * qmap z ^ n) (E₄ z) := by
  simpa only [qexp_E4] using sum_modular E₄ z

lemma sum_E6 (z : ℍ) :
    HasSum (fun n => (eisCoeff 5 (-504) n : ℂ) * qmap z ^ n) (E₆ z) := by
  simpa only [qexp_E6] using sum_modular E₆ z

lemma eis_zero (p : ℕ) (c : ℤ) : eis p c 0 = 1 := by
  rw [eis, tsum_eq_single 0 (by intros; rw [zero_pow (by assumption), mul_zero])]
  simp [eisCoeff]

lemma inQ_E2 : InQ E2 eq2 := inQ_ofHasSum sum_E2
lemma tendsto_E2 : Tendsto E2 atImInfty (𝓝 1) := by
  simpa only [eq2, eis_zero] using inQ_E2.tendsto

lemma inQ_E4 : InQ E₄ eq4 := inQ_ofHasSum sum_E4
lemma tendsto_E4 : Tendsto E₄ atImInfty (𝓝 1) := by
  simpa only [eq4, eis_zero] using inQ_E4.tendsto

lemma inQ_E6 : InQ E₆ eq6 := inQ_ofHasSum sum_E6
lemma tendsto_E6 : Tendsto E₆ atImInfty (𝓝 1) := by
  simpa only [eq6, eis_zero] using inQ_E6.tendsto

lemma modular_slash {k : ℤ} (f : ModularForm 𝒮ℒ k) (γ : SL(2,ℤ)) :
    ⇑f ∣[k] γ = ⇑f :=
  SlashInvariantForm.slash_action_eqn f _ ⟨γ,rfl⟩

lemma sub_slash (k : ℤ) (γ : SL(2,ℤ)) (f g : ℍ → ℂ) :
    (f - g) ∣[k] γ = f ∣[k] γ - g ∣[k] γ := by
  ext z
  simp [SL_slash_apply, sub_mul]

private lemma low {k : ℤ} (hk : k < 12) {f : ℍ → ℂ} {a : ℂ}
    (g : ModularForm 𝒮ℒ k) (hg : Tendsto g atImInfty (𝓝 1))
    (hf : MDiff f) (hs : ∀ γ : SL(2,ℤ), f ∣[k] γ = f)
    (ha : Tendsto f atImInfty (𝓝 a)) (z : ℍ) : f z = a * g z := by
  have s (γ : SL(2,ℤ)) : (f - a • ⇑g) ∣[k] γ = f - a • ⇑g := by
    rw [sub_slash, hs, SL_smul_slash, modular_slash]
  let F : CuspForm 𝒮ℒ k :=
    { toFun := f - a • ⇑g
      slash_action_eq' := fun _ ⟨γ,hγ⟩ => hγ ▸ s γ
      holo' := hf.sub ((ModularFormClass.holo g).const_smul _)
      zero_at_cusps' := by
        intro _ hc
        apply (OnePoint.isZeroAt_iff_forall_SL2Z hc).mpr
        intro γ _
        rw [s]
        change Tendsto _ atImInfty (𝓝 (0 : ℂ))
        simpa using! ha.sub (hg.const_mul a) }
  apply sub_eq_zero.mp
  change F z = 0
  rw [rank_zero_iff_forall_zero.mp (CuspForm.rank_eq_zero_of_weight_lt_twelve hk) F]
  rfl

private lemma low_serre {k : ℤ} (hk : k + 2 < 12)
    (f : ModularForm 𝒮ℒ k) (hf : Tendsto f atImInfty (𝓝 1))
    (hf' : Tendsto (D f) atImInfty (𝓝 0))
    (g : ModularForm 𝒮ℒ (k + 2)) (hg : Tendsto g atImInfty (𝓝 1))
    (z : ℍ) :
    serreDerivative k f z = (-(k : ℂ) * 12⁻¹) * g z := by
  have hd := ModularFormClass.holo f
  refine low hk g hg (serreDerivative_mdifferentiable _ hd)
    (fun γ => serreDerivative_slash_invariant hd (modular_slash f γ)) ?_ z
  rw [serreDerivative_eq]
  simpa using hf'.sub ((tendsto_E2.const_mul ((k : ℂ) * 12⁻¹)).mul hf)

theorem diff_E4 (z : ℍ) : D E₄ z = (E2 z * E₄ z - E₆ z) / 3 := by
  have h := low_serre (k := 4) (by decide) E₄ tendsto_E4 inQ_E4.tendsto_diff E₆ tendsto_E6 z
  rw [serreDerivative_apply] at h
  push_cast at h
  linear_combination h

theorem diff_E6 (z : ℍ) : D E₆ z = (E2 z * E₆ z - E₄ z ^ 2) / 2 := by
  have hg : Tendsto (fun z => E₄ z * E₄ z) atImInfty (𝓝 1) := by simpa using tendsto_E4.mul tendsto_E4
  have h := low_serre (k := 6) (by decide) E₆ tendsto_E6 inQ_E6.tendsto_diff (E₄.mul E₄) hg z
  change _ = _ * (E₄ z * E₄ z) at h
  rw [serreDerivative_apply] at h
  push_cast at h
  linear_combination h

lemma denom_SL (γ : SL(2,ℤ)) (z : ℂ) :
    denom γ z = (γ 1 0 : ℂ) * z + (γ 1 1 : ℂ) := by
  simp [denom]

lemma E2_slash (γ : SL(2,ℤ)) (z : ℍ) :
    (E2 ∣[(2 : ℤ)] γ) z = E2 z + 12 * ((2 * π * I))⁻¹ * ((γ 1 0 : ℂ) / denom γ z) := by
  rw [E2_slash_action, riemannZeta_two, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, D2]
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [denom_ne_zero, hπ, I_ne_zero]
  ring_nf
  rw [I_sq]
  ring

private lemma diff_E2_slash (γ : SL(2,ℤ)) (z : ℍ) :
    D (E2 ∣[(2 : ℤ)] γ) z = D E2 z - 12 * (((2 * π * I))⁻¹ * ((γ 1 0 : ℂ) / denom γ z)) ^ 2 := by
  have he : (E2 ∣[(2 : ℤ)] γ) ∘ ofComplex =ᶠ[𝓝 (z : ℂ)]
      fun w => (E2 ∘ ofComplex) w + 12 * ((2 * π * I))⁻¹ * ((γ 1 0 : ℂ) / denom γ w) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    rw [Function.comp_apply, E2_slash, Function.comp_apply, ofComplex_apply_of_im_pos hw]
  have hd : HasDerivAt (denom γ) (γ 1 0 : ℂ) z := by
    rw [funext (denom_SL γ)]
    simpa using ((hasDerivAt_id' (z : ℂ)).const_mul (γ 1 0 : ℂ)).add_const (γ 1 1 : ℂ)
  have he2 := (mdifferentiableAt_iff.mp (E2_mdifferentiable z)).hasDerivAt
  rw [normalizedDerivOfComplex, normalizedDerivOfComplex, he.deriv_eq,
    (he2.fun_add (((hasDerivAt_const _ (γ 1 0 : ℂ)).fun_div hd (denom_ne_zero γ z)).const_mul _)).deriv]
  ring

theorem diff_E2 (z : ℍ) : D E2 z = (E2 z ^ 2 - E₄ z) / 12 := by
  have hd := E2_mdifferentiable
  let f := D E2 - ((12 : ℂ)⁻¹) • (E2 * E2)
  have hfd : MDiff f :=
    (normalizedDerivOfComplex_mdifferentiable hd).sub ((hd.mul hd).const_smul _)
  have hs (γ : SL(2,ℤ)) : f ∣[(4 : ℤ)] γ = f := by
    funext w
    have h := diff_E2_slash γ w
    rw [normalizedDerivOfComplex_SL_slash hd, Pi.sub_apply, E2_slash] at h
    push_cast at h
    change (f ∣[(2 + 2 : ℤ)] γ) w = f w
    dsimp only [f]
    rw [sub_slash, SL_smul_slash, mul_slash_SL2]
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, E2_slash]
    rw [show (2 + 2 : ℤ) = 4 by decide]
    linear_combination h
  have ht : Tendsto f atImInfty (𝓝 (-(12 : ℂ)⁻¹)) := by
    simpa using! inQ_E2.tendsto_diff.sub ((tendsto_E2.mul tendsto_E2).const_mul (12 : ℂ)⁻¹)
  have h := low (by decide) E₄ tendsto_E4 hfd hs ht z
  change D E2 z - 12⁻¹ * (E2 z * E2 z) = _ at h
  linear_combination h

lemma hasDerivAt_normalized {f : ℍ → ℂ} (hf : MDiff f) (z : ℍ) :
    HasDerivAt (f ∘ ofComplex) ((2 * π * I) * D f z) z := by
  rw [normalizedDerivOfComplex, mul_inv_cancel_left₀ two_pi_I_ne_zero]
  exact (mdifferentiableAt_iff.mp (hf z)).hasDerivAt

theorem hasDerivAt_E2 (z : ℍ) :
    HasDerivAt (E2 ∘ ofComplex) ((2 * π * I) * ((E2 z ^ 2 - E₄ z) / 12)) z := by
  rw [← diff_E2]
  exact hasDerivAt_normalized E2_mdifferentiable _

theorem hasDerivAt_E4 (z : ℍ) :
    HasDerivAt (E₄ ∘ ofComplex) ((2 * π * I) * ((E2 z * E₄ z - E₆ z) / 3)) z := by
  rw [← diff_E4]
  exact hasDerivAt_normalized (ModularFormClass.holo _) _

theorem hasDerivAt_E6 (z : ℍ) :
    HasDerivAt (E₆ ∘ ofComplex) ((2 * π * I) * ((E2 z * E₆ z - E₄ z ^ 2) / 2)) z := by
  rw [← diff_E6]
  exact hasDerivAt_normalized (ModularFormClass.holo _) _

end OAI.NumberTheory.Transcendence.Exponential.ME.Modular
end
end
end

/- @MOD OAI.NumberTheory.Transcendence.Exponential.ME.Order -/
section
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.ME.Modular

open Complex Derivative EisensteinSeries Filter ModularForm
open UpperHalfPlane hiding I
open scoped Manifold MatrixGroups Real Topology



def ord (z : ℍ) (f : ℍ → ℂ) : ℕ∞ := analyticOrderAt (f ∘ ofComplex) z

section

variable {f g : ℍ → ℂ}

lemma anOn (hf : MDiff f) : AnalyticOnNhd ℂ (f ∘ ofComplex) upperHalfPlaneSet :=
  (UpperHalfPlane.mdifferentiable_iff.mp hf).analyticOnNhd isOpen_upperHalfPlaneSet

lemma an (hf : MDiff f) (z : ℍ) : AnalyticAt ℂ (f ∘ ofComplex) (z : ℂ) := anOn hf _ z.im_pos

variable {z : ℍ}

lemma ord_eq_zero (hf : MDiff f) : ord z f = 0 ↔ f z ≠ 0 := by
  rw [ord, (an hf z).analyticOrderAt_eq_zero, Function.comp_apply, ofComplex_apply]

lemma ord_zero (z : ℍ) : ord z 0 = ⊤ := analyticOrderAt_eq_top.mpr (.of_forall fun _ => rfl)

lemma ord_eq_top (hf : MDiff f) : ord z f = ⊤ ↔ f = 0 := by
  constructor
  · intro h
    have he := (anOn hf).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_halfSpace_im_gt 0).isPreconnected z.im_pos (analyticOrderAt_eq_top.mp h)
    funext w
    simpa only [Function.comp_apply, ofComplex_apply, Pi.zero_apply] using he w.im_pos
  · rintro rfl
    exact ord_zero z

lemma le_ord_add : min (ord z f) (ord z g) ≤ ord z (f + g) :=
  le_analyticOrderAt_add

lemma ord_add_of_lt (h : ord z f < ord z g) : ord z (f + g) = ord z f :=
  analyticOrderAt_add_eq_left_of_lt h

lemma ord_mul (hf : MDiff f) (hg : MDiff g) :
    ord z (f * g) = ord z f + ord z g :=
  analyticOrderAt_mul (an hf z) (an hg z)

lemma ord_pow (hf : MDiff f) (n : ℕ) : ord z (f ^ n) = n • ord z f :=
  analyticOrderAt_pow (an hf z) n

lemma D_germ (f : ℍ → ℂ) (z : ℍ) :
    D f ∘ ofComplex =ᶠ[𝓝 (z : ℂ)] (fun _ => ((2 * π * I))⁻¹) * deriv (f ∘ ofComplex) := by
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
  rw [Function.comp_apply, normalizedDerivOfComplex, ofComplex_apply_of_im_pos hw]
  rfl

lemma ord_D (hf : MDiff f) (hz : f z = 0) : ord z (D f) + 1 = ord z f := by
  have h₀ : (f ∘ ofComplex) z = 0 := by rw [Function.comp_apply, ofComplex_apply, hz]
  unfold ord
  rw [analyticOrderAt_congr (D_germ f z),
    analyticOrderAt_mul analyticAt_const (an hf z).deriv,
    analyticAt_const.analyticOrderAt_eq_zero.mpr (inv_ne_zero two_pi_I_ne_zero), zero_add]
  simpa only [h₀, sub_zero] using (an hf z).analyticOrderAt_deriv_add_one

lemma serre_zero (k : ℂ) : serreDerivative k 0 = 0 := by
  rw [serreDerivative_eq,
    show D 0 = 0 from normalizedDerivOfComplex_const 0]
  ext
  simp

lemma serre_as_add (k : ℂ) (f : ℍ → ℂ) :
    serreDerivative k f = D f + ((fun _ => -(k * 12⁻¹)) * E2) * f := by
  ext
  simp [sub_eq_add_neg]

lemma ord_serre (k : ℂ) (hf : MDiff f) (hz : f z = 0) :
    ord z (serreDerivative k f) + 1 = ord z f := by
  have h := ord_D hf hz
  by_cases htop : ord z (D f) = ⊤
  · have h0 : f = 0 := (ord_eq_top (z := z) hf).mp (by rw [← h, htop]; rfl)
    rw [h0, serre_zero, ord_zero]
    rfl
  rw [serre_as_add, ord_add_of_lt, h]
  rw [ord_mul (mdifferentiable_const.mul E2_mdifferentiable) hf, ← h]
  exact ((ENat.lt_add_one_iff htop).mpr le_rfl).trans_le le_add_self

end

namespace InQ

variable {f f' : ℍ → ℂ} {g g' : ℂ → ℂ}

lemma holo (h : InQ f g) : MDiff f := by
  intro z
  rw [UpperHalfPlane.mdifferentiableAt_iff]
  have he : f ∘ ofComplex =ᶠ[𝓝 (z : ℂ)] g ∘ qmap := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    rw [Function.comp_apply, h.eq, ofComplex_apply_of_im_pos hw]
    rfl
  exact ((h.an (norm_qmap_lt z)).differentiableAt.comp _
    (hasDerivAt_qmap z).differentiableAt).congr_of_eventuallyEq he

lemma const (c : ℂ) : InQ (fun _ => c) (fun _ => c) :=
  ⟨fun _ => analyticAt_const, fun _ => rfl⟩

lemma add (h : InQ f g) (h' : InQ f' g') : InQ (f + f') (g + g') :=
  ⟨fun hq => (h.an hq).add (h'.an hq), fun z => congrArg₂ (· + ·) (h.eq z) (h'.eq z)⟩

lemma mul (h : InQ f g) (h' : InQ f' g') : InQ (f * f') (g * g') :=
  ⟨fun hq => (h.an hq).mul (h'.an hq), fun z => congrArg₂ (· * ·) (h.eq z) (h'.eq z)⟩

lemma pow (h : InQ f g) (n : ℕ) : InQ (f ^ n) (g ^ n) :=
  ⟨fun hq => (h.an hq).pow n, fun z => congrArg (· ^ n) (h.eq z)⟩

end InQ


lemma D_coe : D (UpperHalfPlane.coe) = fun _ => ((2 * π * I))⁻¹ := by
  ext z
  have he : (UpperHalfPlane.coe) ∘ ofComplex =ᶠ[𝓝 (z : ℂ)] id := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    rw [Function.comp_apply, ofComplex_apply_of_im_pos hw]
    rfl
  rw [normalizedDerivOfComplex, he.deriv_eq, deriv_id, mul_one]



inductive LogQ (n : ℕ) : (ℍ → ℂ) → Prop
| base {f : ℍ → ℂ} {g : ℂ → ℂ} (h : InQ f g) (ho : n ≤ analyticOrderAt g 0) : LogQ n f
| add {f g : ℍ → ℂ} (hf : LogQ n f) (hg : LogQ n g) : LogQ n (f + g)
| logMul {f : ℍ → ℂ} (hf : LogQ n f) : LogQ n ((UpperHalfPlane.coe) * f)

namespace LogQ

variable {f g : ℍ → ℂ} {m n : ℕ}

lemma holo (h : LogQ n f) : MDiff f := by
  induction h with
  | base h _ => exact h.holo
  | add _ _ ih ih' => exact ih.add ih'
  | logMul _ ih => exact mdifferentiable_coe.mul ih

lemma of_le (hmn : m ≤ n) (h : LogQ n f) : LogQ m f := by
  induction h with
  | base h ho => exact .base h (le_trans (by exact_mod_cast hmn) ho)
  | add _ _ ih ih' => exact ih.add ih'
  | logMul _ ih => exact ih.logMul

lemma of_inQ {a : ℂ → ℂ} (h : InQ f a) : LogQ 0 f := .base h (by simp)

lemma const (c : ℂ) : LogQ 0 (fun _ => c) := of_inQ (.const c)

lemma coe : LogQ 0 (UpperHalfPlane.coe) := by
  simpa only [mul_one] using (show LogQ 0 ((UpperHalfPlane.coe) * 1) from (const 1).logMul)

lemma zero : LogQ n 0 :=
  .base (.const 0) (by rw [analyticOrderAt_eq_top.mpr (.of_forall fun _ => rfl)]; exact le_top)

lemma mul (h : LogQ m f) (h' : LogQ n g) : LogQ (m + n) (f * g) := by
  induction h with
  | base h ho =>
    induction h' with
    | base h' ho' =>
      refine .base (h.mul h') ?_
      rw [analyticOrderAt_mul (h.an (by simp)) (h'.an (by simp)), Nat.cast_add]
      exact add_le_add ho ho'
    | add _ _ ih ih' => rw [mul_add]; exact ih.add ih'
    | logMul _ ih => rw [mul_left_comm]; exact ih.logMul
  | add _ _ ih ih' => rw [add_mul]; exact ih.add ih'
  | logMul _ ih => rw [mul_assoc]; exact ih.logMul

lemma mul' (h : LogQ 0 f) (h' : LogQ n g) : LogQ n (f * g) := by
  simpa only [zero_add] using h.mul h'

lemma diff (h : LogQ n f) : LogQ n (D f) := by
  induction h with
  | @base f a h ho =>
    refine .base h.diff ?_
    change _ ≤ analyticOrderAt (id * deriv a) 0
    have ha := h.an (by simp : ‖(0 : ℂ)‖ < 1)
    rw [analyticOrderAt_mul analyticAt_id ha.deriv, analyticOrderAt_id]
    apply le_trans ho
    by_cases haz : a 0 = 0
    · rw [add_comm, ha.analyticOrderAt_deriv_add_one]
      simp [haz]
    · rw [ha.analyticOrderAt_eq_zero.mpr haz]
      exact zero_le
  | add hf hg ih ih' =>
    rw [normalizedDerivOfComplex_add _ _ hf.holo hg.holo]
    exact ih.add ih'
  | logMul hf ih =>
    rw [normalizedDerivOfComplex_mul _ _ mdifferentiable_coe hf.holo, D_coe]
    exact ((const _).mul' hf).add ih.logMul

lemma serre (k : ℂ) (h : LogQ n f) : LogQ n (serreDerivative k f) := by
  rw [serre_as_add]
  exact h.diff.add (((const _).mul (of_inQ inQ_E2)).mul' h)

open Polynomial


private lemma fiber (h : LogQ n f) :
    ∃ a : ℂ → ℂ, (∀ {q}, ‖q‖ < 1 → AnalyticAt ℂ a q) ∧ n ≤ analyticOrderAt a 0 ∧
      ∀ q, ∃ p : Polynomial ℂ, p.eval 0 = a q ∧ ∀ z : ℍ, qmap z = q → f z = p.eval (z : ℂ) := by
  induction h with
  | @base f a h ho =>
    refine ⟨a, fun hq => h.an hq, ho, fun q =>
      ⟨C (a q), eval_C, fun z hz => ?_⟩⟩
    rw [h.eq, hz, eval_C]
  | add _ _ ih ih' =>
    obtain ⟨a, ha, hao, hh⟩ := ih
    obtain ⟨b, hb, hbo, hh'⟩ := ih'
    refine ⟨a + b, fun hq => (ha hq).add (hb hq),
      (le_min hao hbo).trans le_analyticOrderAt_add, fun q => ?_⟩
    obtain ⟨p, hp, hpz⟩ := hh q
    obtain ⟨r, hr, hrz⟩ := hh' q
    exact ⟨p + r, by rw [eval_add, hp, hr, Pi.add_apply],
      fun z hz => by rw [eval_add, Pi.add_apply, hpz z hz, hrz z hz]⟩
  | logMul _ ih =>
    obtain ⟨_, _, _, hh⟩ := ih
    refine ⟨fun _ => 0, fun _ => analyticAt_const, ?_, fun q => ?_⟩
    · rw [analyticOrderAt_eq_top.mpr (.of_forall fun _ => rfl)]
      exact le_top
    · obtain ⟨p, _, hp⟩ := hh q
      exact ⟨X * p, by simp, fun z hz => by rw [Pi.mul_apply, hp z hz, eval_mul, eval_X]⟩

lemma descend (h : LogQ n f) (hp : Function.Periodic (f ∘ ofComplex) 1) :
    ∃ a, InQ f a ∧ n ≤ analyticOrderAt a 0 := by
  have hq : Function.Periodic qmap 1 := by
    intro z
    rw [qmap_apply, qmap_apply, mul_add, mul_one, exp_add, exp_two_pi_mul_I, mul_one]
  obtain ⟨a, ha, hao, hh⟩ := h.fiber
  refine ⟨a, ⟨fun hq => ha hq, fun z => ?_⟩, hao⟩
  obtain ⟨p, hp0, he⟩ := hh (qmap z)
  suffices p = C (f z) by rw [← hp0, this, eval_C]
  refine eq_of_infinite_eval_eq _ _ ((Set.infinite_range_of_injective
    (f := fun k : ℕ => (z : ℂ) + k)
    (fun _ _ he => by exact_mod_cast add_left_cancel he)).mono ?_)
  rintro _ ⟨k, rfl⟩
  change p.eval _ = (C _).eval _
  let w : ℍ := ⟨(z : ℂ) + k, by simpa using z.im_pos⟩
  have hw : qmap w = qmap z := by simpa using hq.nat_mul k z
  change p.eval (w : ℂ) = _
  rw [eval_C, ← he w hw]
  have hpe : (f ∘ ofComplex) w = (f ∘ ofComplex) z := by
    simpa only [mul_one] using hp.nat_mul k z
  simpa only [Function.comp_apply, ofComplex_apply] using hpe

end LogQ


def Vanish (v : Option ℍ) (n : ℕ) (f : ℍ → ℂ) : Prop :=
  match v with
  | none => LogQ n f
  | some z => MDiff f ∧ n ≤ ord z f

namespace Vanish

variable {v : Option ℍ} {m n : ℕ} {f g : ℍ → ℂ}

lemma of_le (hmn : m ≤ n) (h : Vanish v n f) : Vanish v m f := by
  cases v with
  | none => exact LogQ.of_le hmn h
  | some _ => exact ⟨h.1, le_trans (by exact_mod_cast hmn) h.2⟩

lemma of_log (v : Option ℍ) (h : LogQ 0 f) : Vanish v 0 f := by
  cases v
  · exact h
  · exact ⟨h.holo, by simp⟩

lemma const (c : ℂ) : Vanish v 0 (fun _ => c) := of_log _ (.const _)

lemma zero : Vanish v n 0 := by
  cases v
  · exact LogQ.zero
  · exact ⟨mdifferentiable_const, by rw [ord_zero]; exact le_top⟩

lemma add (h : Vanish v n f) (h' : Vanish v n g) : Vanish v n (f + g) := by
  cases v
  · exact LogQ.add h h'
  · exact ⟨h.1.add h'.1, (le_min h.2 h'.2).trans le_ord_add⟩

lemma mul (h : Vanish v m f) (h' : Vanish v n g) : Vanish v (m + n) (f * g) := by
  cases v
  · exact LogQ.mul h h'
  · refine ⟨h.1.mul h'.1, ?_⟩
    rw [ord_mul h.1 h'.1, Nat.cast_add]
    exact add_le_add h.2 h'.2

lemma smul (c : ℂ) (h : Vanish v n f) : Vanish v n (c • f) := by
  simpa only [zero_add] using! (const c).mul h

lemma pow (h : Vanish v n f) (k : ℕ) : Vanish v (n * k) (f ^ k) := by
  induction k with
  | zero => rw [mul_zero, pow_zero]; exact const 1
  | succ k ih => rw [Nat.mul_succ, pow_succ]; exact ih.mul h

lemma serre (k : ℂ) (h : Vanish v n f) : Vanish v (n - 1) (serreDerivative k f) := by
  cases v with
  | none => exact LogQ.of_le (Nat.sub_le ..) (LogQ.serre k h)
  | some z =>
    refine ⟨serreDerivative_mdifferentiable _ h.1, ?_⟩
    cases n with
    | zero => simp
    | succ n =>
      have hpos : 0 < ord z f := lt_of_lt_of_le (by simp) h.2
      have h0 : f z = 0 := by
        by_contra he
        exact hpos.ne' ((ord_eq_zero h.1).mpr he)
      have hh := h.2
      rw [← ord_serre k h.1 h0, Nat.cast_add, Nat.cast_one] at hh
      exact (WithTop.add_le_add_iff_right (by simp : (1 : ℕ∞) ≠ ⊤)).mp hh

variable {α : Type*}

lemma sum (s : Finset α) (F : α → ℍ → ℂ) (h : ∀ i, Vanish v n (F i)) :
    Vanish v n (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (v := v) (n := n))
  | insert i s hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

lemma prod (s : Finset α) (F : α → ℍ → ℂ) (N : α → ℕ)
    (h : ∀ i, Vanish v (N i) (F i)) :
    Vanish v (∑ i ∈ s, N i) (∏ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact const 1
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i).mul ih

lemma det [DecidableEq α] [Fintype α] (M : Matrix α α (ℍ → ℂ)) (N : α → ℕ)
    (h : ∀ i j, Vanish v (N j) (M i j)) :
    Vanish v (∑ j, N j) M.det := by
  rw [Matrix.det_apply']
  refine sum _ _ fun σ => ?_
  have hp := prod Finset.univ (fun j => M (σ j) j) N (fun j => h _ j)
  let a : ℤ := (Equiv.Perm.sign σ : ℤ)
  have ha : Vanish v 0 (a : ℍ → ℂ) := by
    simpa only [Pi.intCast_def] using (const (v := v) (a : ℂ))
  simpa only [zero_add] using ha.mul hp

end Vanish

section LevelOne

lemma periodic_one {f : ℍ → ℂ} {k : ℤ} (hs : ∀ γ : SL(2, ℤ), f ∣[k] γ = f) :
    Function.Periodic (f ∘ ofComplex) 1 := by
  let F : SlashInvariantForm 𝒮ℒ k := ⟨f, fun _ ⟨γ, hγ⟩ => hγ ▸ hs γ⟩
  simpa only [ofReal_one] using!
    SlashInvariantFormClass.periodic_comp_ofComplex F one_mem_strictPeriods_SL

def ofBounded (f : ℍ → ℂ) {k : ℤ} (hf : MDiff f) (hb : IsBoundedAtImInfty f)
    (hs : ∀ γ : SL(2, ℤ), f ∣[k] γ = f) : ModularForm 𝒮ℒ k where
  toFun := f
  slash_action_eq' := fun _ ⟨γ, hγ⟩ => hγ ▸ hs γ
  holo' := hf
  bdd_at_cusps' hc := (OnePoint.isBoundedAt_iff_forall_SL2Z hc).mpr fun γ _ => by rwa [hs]

def ofLogQ (f : ℍ → ℂ) {k : ℤ} (h : LogQ 0 f)
    (hs : ∀ γ : SL(2, ℤ), f ∣[k] γ = f) : ModularForm 𝒮ℒ k :=
  ofBounded f h.holo
    (by
      obtain ⟨_, ha, _⟩ := h.descend (periodic_one hs)
      exact ha.tendsto.isBigO_one ℝ)
    hs

lemma InQ.an_zero {f : ℍ → ℂ} {g : ℂ → ℂ} (h : InQ f g) :
    AnalyticAt ℂ g 0 := h.an (by simp)

lemma InQ.unique {f : ℍ → ℂ} {g g' : ℂ → ℂ}
    (h : InQ f g) (h' : InQ f g') : g =ᶠ[𝓝 0] g' := by
  apply (h.an_zero.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
    h'.an_zero.continuousAt).mp
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with q hq hq'
  obtain ⟨z, rfl⟩ := exists_qmap (mem_ball_zero_iff.mp hq') hq
  rw [← h.eq, ← h'.eq]

lemma inQ_cuspFunction {k : ℤ} (F : ModularForm 𝒮ℒ k) :
    InQ F (cuspFunction 1 F) := by
  have hp := SlashInvariantFormClass.periodic_comp_ofComplex F one_mem_strictPeriods_SL
  exact
    { an := fun hq =>
        (differentiableOn_cuspFunction_ball one_pos hp
            (ModularFormClass.holo F) (ModularFormClass.bdd_at_infty F)).analyticOnNhd
          Metric.isOpen_ball _ (mem_ball_zero_iff.mpr hq)
      eq := fun z => (eq_cuspFunction z one_ne_zero hp).symm }

lemma order_le {k : ℤ} (F : ModularForm 𝒮ℒ k) (hne : F ≠ 0)
    {n : ℕ} (h : LogQ n F) : n ≤ k.toNat / 12 := by
  obtain ⟨a, ha, hao⟩ := h.descend (periodic_one (modular_slash F))
  have hc := inQ_cuspFunction F
  rw [analyticOrderAt_congr (ha.unique hc),
    natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hc.an_zero] at hao
  have ho : n ≤ (qExpansion 1 F).order := by
    refine PowerSeries.le_order _ _ fun i hi => ?_
    rw [qExpansion_coeff, hao i (by exact_mod_cast hi), mul_zero]
  by_contra! hn
  exact hne (sturm_bound_levelOne (lt_of_lt_of_le (by exact_mod_cast hn) ho))

end LevelOne

end OAI.NumberTheory.Transcendence.Exponential.ME.Modular
end
end
end

/- @MOD OAI.NumberTheory.Transcendence.Exponential.ME.QOver -/
section
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.ME.Modular

open Complex Derivative EisensteinSeries Filter ModularForm
open UpperHalfPlane hiding I
open scoped Manifold MatrixGroups Real Topology


def QOver (R : Subring ℂ) (f : ℍ → ℂ) : Prop :=
  ∃ a : ℕ → ℂ, (∀ n, a n ∈ R) ∧
    ∀ z : ℍ, HasSum (fun n => a n * qmap z ^ n) (f z)

namespace QOver

variable {R : Subring ℂ} {f g : ℍ → ℂ}

lemma iff_coeff {w : ℤ} (F : ModularForm 𝒮ℒ w) :
    QOver R F ↔ ∀ n, (qExpansion 1 F).coeff n ∈ R := by
  constructor
  · rintro ⟨a, ha, h⟩ n
    rw [← ModularFormClass.qExpansion_coeff_unique (f := F)
      one_pos one_mem_strictPeriods_SL h]
    exact ha _
  · exact fun h => ⟨_, h, sum_modular F⟩

lemma log (hf : QOver R f) : LogQ 0 f := by
  obtain ⟨_, _, h⟩ := hf
  exact LogQ.of_inQ (inQ_ofHasSum h)

private lemma const_sum (c : ℂ) (z : ℍ) :
    HasSum (fun n : ℕ => (if n = 0 then c else 0) * qmap z ^ n) c := by
  simpa using hasSum_single (f := fun n : ℕ => (if n = 0 then c else 0) * qmap z ^ n)
    0 (by simp +contextual)

lemma const {c : ℂ} (hc : c ∈ R) : QOver R (fun _ => c) :=
  ⟨_, (fun _ => by split; exact hc; exact R.zero_mem), const_sum c⟩

lemma add (hf : QOver R f) (hg : QOver R g) : QOver R (f + g) := by
  obtain ⟨a, ha, h⟩ := hf
  obtain ⟨b, hb, h'⟩ := hg
  refine ⟨fun n => a n + b n, (fun n => R.add_mem (ha n) (hb n)), fun z => ?_⟩
  simp_rw [add_mul]
  exact (h z).add (h' z)

lemma mul (hf : QOver R f) (hg : QOver R g) : QOver R (f * g) := by
  obtain ⟨a, ha, h⟩ := hf
  obtain ⟨b, hb, h'⟩ := hg
  refine ⟨fun n => ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, a p.1 * b p.2,
    (fun _ => R.sum_mem fun _ _ => R.mul_mem (ha _) (hb _)), fun z => ?_⟩
  have hs := (h z).summable.norm
  have hs' := (h' z).summable.norm
  rw [Pi.mul_apply, ← (h z).tsum_eq, ← (h' z).tsum_eq,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hs hs']
  refine (summable_norm_sum_mul_antidiagonal_of_summable_norm hs hs').of_norm.hasSum.congr_fun
    (fun n => ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hp, pow_add]
  ring

lemma smul {c : ℂ} (hc : c ∈ R) (hf : QOver R f) : QOver R (c • f) :=
  (const hc).mul hf

lemma sub (hf : QOver R f) (hg : QOver R g) : QOver R (f - g) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ]
  exact hf.add (hg.smul (R.neg_mem R.one_mem))

lemma pow (hf : QOver R f) (n : ℕ) : QOver R (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact const R.one_mem
  | succ n ih => rw [pow_succ]; exact ih.mul hf

lemma sum {ι : Type*} (s : Finset ι) (f : ι → ℍ → ℂ) (h : ∀ i, QOver R (f i)) :
    QOver R (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact const R.zero_mem
  | insert i s hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

variable (R)

lemma eisen2 : QOver R E2 := ⟨_, (fun _ => intCast_mem R _), sum_E2⟩
lemma eisen4 : QOver R E₄ := ⟨_, (fun _ => intCast_mem R _), sum_E4⟩
lemma eisen6 : QOver R E₆ := ⟨_, (fun _ => intCast_mem R _), sum_E6⟩

open ArithmeticFunction

private lemma sum_sigma (p : ℕ) (c : ℤ) (hc : c ≠ 0) (z : ℍ) (E : ℂ)
    (h : HasSum (fun n => (eisCoeff p c n : ℂ) * qmap z ^ n) E) :
    HasSum (fun n => (sigma p n : ℂ) * qmap z ^ n) ((E - 1) / c) := by
  refine ((h.sub (const_sum 1 z)).div_const (c : ℂ)).congr_fun fun n => ?_
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  by_cases hn : n = 0
  · simp [hn, eisCoeff]
  · simp [hn, eisCoeff, mul_assoc, hc']

private lemma sigma_div (n : ℕ) : 12 ∣ 5 * sigma 3 n + 7 * sigma 5 n := by
  rw [sigma_apply, sigma_apply, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.dvd_sum fun d _ => Nat.modEq_zero_iff_dvd.mp ?_
  have h := (Nat.mod_modEq d 12).symm
  refine (((h.pow 3).mul_left 5).add ((h.pow 5).mul_left 7)).trans ?_
  exact (by decide : ∀ i : Fin 12, 5 * (i : ℕ)^3 + 7 * (i : ℕ)^5 ≡ 0 [MOD 12])
    ⟨d % 12, Nat.mod_lt _ (by decide)⟩


lemma discr : QOver R discriminant := by
  let a (z : ℍ) := (E₄ z - 1) / 240
  let b (z : ℍ) := (E₆ z - 1) / (-504)
  let c (z : ℍ) := (5 * a z + 7 * b z) / 12
  have ha (z : ℍ) : HasSum (fun n => (sigma 3 n : ℂ) * qmap z ^ n) (a z) := by
    simpa using sum_sigma _ _ (by decide : (240 : ℤ) ≠ 0) z _ (sum_E4 z)
  have hb (z : ℍ) : HasSum (fun n => (sigma 5 n : ℂ) * qmap z ^ n) (b z) := by
    simpa using sum_sigma _ _ (by decide : (-504 : ℤ) ≠ 0) z _ (sum_E6 z)

  have hqa : QOver R a := ⟨_, (fun _ => natCast_mem _ _), ha⟩
  have hqb : QOver R b := ⟨_, (fun _ => natCast_mem _ _), hb⟩
  have hqc : QOver R c := by
    choose k hk using sigma_div
    refine ⟨fun n => k n, (fun _ => natCast_mem _ _), fun z => ?_⟩
    refine ((((ha z).mul_left 5).add ((hb z).mul_left 7)).div_const 12).congr_fun fun n => ?_
    have h : 5 * (sigma 3 n : ℂ) + 7 * (sigma 5 n : ℂ) = 12 * k n := by exact_mod_cast hk n
    simp only [← mul_assoc, ← add_mul, h]
    ring
  have he : discriminant =
      c + (100 : ℂ) • a ^ 2 + (8000 : ℂ) • a ^ 3 - (147 : ℂ) • b ^ 2 := by
    ext z
    simp only [discriminant_eq_E₄_cube_sub_E₆_sq, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, Pi.pow_apply, smul_eq_mul, c, a, b]
    ring
  rw [he]
  refine ((hqc.add ((hqa.pow 2).smul ?_)).add ((hqa.pow 3).smul ?_)).sub
    ((hqb.pow 2).smul ?_)
  all_goals exact ofNat_mem _ _

end QOver
end OAI.NumberTheory.Transcendence.Exponential.ME.Modular
end
end
end

/- @MOD OAI.NumberTheory.Transcendence.Exponential.ME.Level -/
section
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.ME.Modular

open Complex Derivative EisensteinSeries Filter ModularForm
open UpperHalfPlane hiding I
open scoped Manifold MatrixGroups Real Topology


inductive LevelPoly (R : Subring ℂ) (w : ℤ) : (ℍ → ℂ) → Prop
| zero : LevelPoly R w 0
| add {f g : ℍ → ℂ} (hf : LevelPoly R w f) (hg : LevelPoly R w g) :
    LevelPoly R w (f + g)
| term (a b c : ℕ) (hb : b ≤ 1) (hw : w = 4 * a + 6 * b + 12 * c)
    (t : ℂ) (ht : t ∈ R) : LevelPoly R w
      (fun z => t * E₄ z ^ a * E₆ z ^ b * discriminant z ^ c)

variable {R : Subring ℂ} {w : ℤ}

lemma LevelPoly.raise {f : ℍ → ℂ} (hf : LevelPoly R (w - 12) f) :
    LevelPoly R w (discriminant * f) := by
  induction hf with
  | zero => rw [mul_zero]; exact .zero
  | add _ _ ih ih' => rw [mul_add]; exact ih.add ih'
  | term a b c hb hw t ht =>
    convert LevelPoly.term (w := w) a b (c+1) hb (by omega) t ht using 1
    ext
    simp only [Pi.mul_apply, pow_succ]
    ring

open PowerSeries

private lemma divide (a b : PowerSeries ℂ)
    (h0 : a.coeff 0 = 0) (h1 : a.coeff 1 = 1)
    (ha : ∀ n, a.coeff n ∈ R) (hab : ∀ n, (a*b).coeff n ∈ R)
    (n : ℕ) : b.coeff n ∈ R := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hm : (1, n) ∈ Finset.HasAntidiagonal.antidiagonal (1+n) := Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
    specialize hab (1+n)
    rw [coeff_mul, ← Finset.sum_erase_add _ _ hm] at hab
    dsimp only at hab
    rw [h1, one_mul] at hab
    have hh {x y : ℂ} (h : x + y ∈ R) (hx : x ∈ R) : y ∈ R := by simpa using R.sub_mem h hx
    apply hh hab
    refine R.sum_mem ?_
    rintro ⟨i, j⟩ hij
    obtain ⟨hne, he⟩ := Finset.mem_erase.mp hij
    have : i + j = 1 + n := Finset.HasAntidiagonal.mem_antidiagonal.mp he
    cases i with
    | zero => simp only [h0, zero_mul]; exact R.zero_mem
    | succ i =>
      simp only [Ne, Prod.mk.injEq] at hne
      exact R.mul_mem (ha _) (ih j (by omega))

private lemma divide_delta (F : ModularForm 𝒮ℒ w)
    (h0 : (qExpansion 1 F).coeff 0 = 0) (hF : QOver R F) :
    QOver R (CuspForm.discriminantEquiv (toCuspForm F h0)) := by
  rw [QOver.iff_coeff]
  rw [QOver.iff_coeff, qExpansion_eq_qExpansion_discriminant_mul F h0] at hF
  refine divide _ _ (CuspFormClass.qExpansion_coeff_zero CuspForm.discriminant one_pos
    one_mem_strictPeriods_SL) discriminant_qExpansion_coeff_one ?_ hF
  exact (QOver.iff_coeff (CuspForm.discriminant : ModularForm 𝒮ℒ 12)).mp (QOver.discr R)

private lemma decompose_weight (F : ModularForm 𝒮ℒ w) (hF : F ≠ 0) :
    ∃ a b : ℕ, b ≤ 1 ∧ w = a * 4 + b * 6 := by
  have hw : 0 ≤ w := by
    by_contra! hw
    exact hF (rank_zero_iff_forall_zero.mp (levelOne_neg_weight_rank_zero hw) F)
  have hne : w ≠ 2 := by
    rintro rfl
    exact hF (rank_zero_iff_forall_zero.mp levelOne_weight_two_rank_zero F)
  rcases Int.even_or_odd w with ⟨u, hu⟩|ho
  · by_cases h : w % 4 = 0
    · exact ⟨(w/4).toNat, 0, by omega⟩
    · exact ⟨((w-6)/4).toNat, 1, by omega⟩
  · exact (hF (levelOne_odd_weight_eq_zero ho F)).elim

private lemma lead_form (a b : ℕ) (hb : b ≤ 1) (hw : w = a * 4 + b * 6)
    (t : ℂ) (ht : t ∈ R) :
    ∃ G : ModularForm 𝒮ℒ w, LevelPoly R w G ∧ QOver R G ∧ (qExpansion 1 G).coeff 0 = t := by
  subst w
  refine ⟨t • ((E₄.pow a).mul (E₆.pow b)), ?_, ?_, ?_⟩
  · rw [FunLike.coe_smul, ModularForm.coe_mul, ModularForm.coe_pow, ModularForm.coe_pow]
    convert LevelPoly.term (w := a * 4 + b * 6) a b 0 hb (by omega) t ht using 1
    ext z
    change t * (E₄ z ^ a * E₆ z ^ b) = _
    ring
  · rw [FunLike.coe_smul, ModularForm.coe_mul, ModularForm.coe_pow, ModularForm.coe_pow]
    exact (((QOver.eisen4 R).pow a).mul ((QOver.eisen6 R).pow b)).smul ht
  · rw [FunLike.coe_smul,
      ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,
      ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL,
      ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
      ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
      PowerSeries.coeff_smul, coeff_zero_eq_constantCoeff, map_mul, map_pow, map_pow,
      ← coeff_zero_eq_constantCoeff, qexp_E4, qexp_E6]
    simp [eisCoeff]

theorem level_poly (F : ModularForm 𝒮ℒ w) (hF : QOver R F) : LevelPoly R w F := by
  induction hn : (w + 1).toNat using Nat.strong_induction_on generalizing w with
  | ind n ih =>
    by_cases h : F = 0
    · rw [h]; exact .zero
    obtain ⟨a, b, hb, hw⟩ := decompose_weight F h
    obtain ⟨G, hPG, hG, hg⟩ := lead_form a b hb hw _ ((QOver.iff_coeff F).mp hF 0)
    have hz : (qExpansion 1 ⇑(F - G)).coeff 0 = 0 := by
      rw [FunLike.coe_sub, ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
        map_sub, hg, sub_self]
    have hdiv := divide_delta (F - G) hz (hF.sub hG)
    have hd := ih (w - 12 + 1).toNat (by omega) _ hdiv rfl
    have hp : LevelPoly R w (⇑F - ⇑G) := by
      change LevelPoly R w ⇑(toCuspForm (F - G) hz)
      rw [← discriminant_mul_discriminantEquiv]
      exact hd.raise
    simpa using hp.add hPG

end OAI.NumberTheory.Transcendence.Exponential.ME.Modular
end
end
end

/- @MOD OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurveLevel -/
section
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve

open UpperHalfPlane ModularForm LaurentSeries


def Over (R : Subring ℂ) (s : ℂ⸨X⸩) : Prop := ∀ n, s.coeff n ∈ R


def rats : Subring ℂ := (algebraMap ℚ ℂ).range

lemma mem_rats {z : ℂ} : z ∈ rats ↔ ∃ q : ℚ, (q : ℂ) = z := by
  simp [rats]

variable {R : Subring ℂ} {s t : ℂ⸨X⸩}

lemma over_iff : Over R s ↔ s ∈ (mapHom R.subtype).range := by
  change _ ↔ s ∈ Set.range (mapHom R.subtype)
  rw [mem_range_mapHom]
  simp [Over]

lemma Over.add (hs : Over R s) (ht : Over R t) : Over R (s + t) :=
  over_iff.mpr (add_mem (over_iff.mp hs) (over_iff.mp ht))

lemma Over.mul (hs : Over R s) (ht : Over R t) : Over R (s * t) :=
  over_iff.mpr (mul_mem (over_iff.mp hs) (over_iff.mp ht))

lemma Over.pow (hs : Over R s) (n : ℕ) : Over R (s ^ n) :=
  over_iff.mpr (pow_mem (over_iff.mp hs) n)

lemma Over.expand (hs : Over R s) (d : ℕ+) : Over R (LaurentSeries.expand d s) := by
  intro i
  rw [coeff_expand]
  split
  · exact hs _
  · exact R.zero_mem

lemma over_coe {p : PowerSeries ℂ} :
    Over R p ↔ ∀ n, p.coeff n ∈ R := by
  refine ⟨fun h n => ?_, fun h n => ?_⟩
  · rw [← coeff_coe_powerSeries]; exact h _
  · rcases lt_or_ge n 0 with hn | hn
    · rw [(hasOrder_coe p).coeff_eq_zero hn]
      exact R.zero_mem
    · lift n to ℕ using hn
      rw [coeff_coe_powerSeries]
      exact h _

lemma Over.inv_monic (hs : Over R s) {n : ℤ} (ho : s.HasOrder n) (h : s.coeff n = 1) :
    Over R s⁻¹ := by
  rw [over_iff] at hs ⊢
  obtain ⟨x, rfl⟩ := hs
  have ho' := (hasOrder_mapHom_iff (show Function.Injective R.subtype from
    Subtype.val_injective)).mp ho
  rw [coeff_mapHom] at h
  have hx : x.coeff n = 1 := Subtype.ext h
  obtain ⟨u, rfl⟩ := ho'.isUnit (hx ▸ isUnit_one)
  exact ⟨↑(u⁻¹), eq_inv_of_mul_eq_one_left (by rw [← map_mul, Units.inv_mul, map_one])⟩

variable {k : ℤ} {f : ℍ → ℂ}

open scoped MatrixGroups

lemma weakE4 : Weak 1 4 E₄ := weak_level_one _
lemma weakE6 : Weak 1 6 E₆ := weak_level_one _

lemma weakD : Weak 1 12 discriminant := weak_level_one CuspForm.discriminant

lemma weakDinv : Weak 1 (-12) discriminant⁻¹ := weakD.inv discriminant_ne_zero

lemma j_eq : j = (⇑E₄)^3 * discriminant⁻¹ := by
  funext z
  rw [j, div_eq_mul_inv]; rfl

lemma weakJ : Weak 1 0 j := by
  rw [j_eq]
  exact (weakE4.pow 3).mul weakDinv

lemma zeroD : IsZeroAtImInfty discriminant := by
  simpa only [SlashAction.slash_one] using! decays CuspForm.discriminant 1

lemma Weak.clear (hf : Weak 1 k f) : ∃ (n : ℕ) (g : ModularForm 𝒮ℒ (k + 12 * n)),
    ⇑g = f * discriminant ^ n := by
  obtain ⟨n, hn⟩ := hf.expands.mul_pow weakD.expands zeroD
  exact ⟨n, (hf.mul (weakD.pow n)).bundleOne hn, rfl⟩

open OAI.NumberTheory.Transcendence.Exponential.ME.Modular

private lemma over_iff_q (f : ModularForm 𝒮ℒ k) :
    Over R (expansion 1 f) ↔ QOver R f := by
  rw [(has_level_one f).eq, over_coe, QOver.iff_coeff]

section
variable (R)

lemma overE4 : Over R (expansion 1 E₄) :=
  (over_iff_q E₄).mpr (.eisen4 R)

lemma overE6 : Over R (expansion 1 E₆) :=
  (over_iff_q E₆).mpr (.eisen6 R)

lemma overD : Over R (expansion 1 discriminant) :=
  (over_iff_q (CuspForm.discriminant : ModularForm 𝒮ℒ 12)).mpr (QOver.discr R)

lemma overDinv : Over R (expansion 1 discriminant⁻¹) := by
  rw [weakD.has.inv.eq]
  refine (overD R).inv_monic (n := 1) ?_ ?_
  · have h := weakD.has.zero_iff.mp zeroD
    unfold HasOrder
    generalize (expansion 1 discriminant).orderTop = m at h ⊢
    induction m with
    | top => simp
    | coe m =>
      rw [WithTop.coe_le_coe]
      rw [WithTop.coe_pos] at h
      omega
  · rw [show expansion 1 discriminant = qExpansion 1 discriminant
        from (has_level_one CuspForm.discriminant).eq,
      show (1:ℤ) = ↑(1:ℕ) by rfl, coeff_coe_powerSeries, discriminant_qExpansion_coeff_one]

lemma overJ : Over R (expansion 1 j) := by
  rw [j_eq, ((weakE4.has.pow 3).mul weakDinv.has).eq]
  exact ((overE4 R).pow 3).mul (overDinv R)

end

private lemma Weak.clear_level (hf : Weak 1 k f) (hr : Over R (expansion 1 f)) :
    ∃ n : ℕ, LevelPoly R (k + 12 * n) (f * discriminant ^ n) := by
  obtain ⟨n, g, hg⟩ := hf.clear
  use n
  rw [← hg]
  apply level_poly
  rw [← over_iff_q, hg, (hf.has.mul (weakD.has.pow n)).eq]
  exact hr.mul ((overD R).pow n)

theorem Closed.base {P : ℤ → (ℍ → ℂ) → Prop} (h : Closed P)
    (h4 : P 4 E₄) (h6 : P 6 E₆) (hd : P 12 discriminant) (hi : P (-12) discriminant⁻¹)
    (k : ℤ) (f : ℍ → ℂ) (hf : Weak 1 k f) :
    P k f := by
  have key (k) (g : ℍ → ℂ) (p : LevelPoly ⊤ k g) : P k g := by
    induction p with
    | zero => exact h.zero
    | add _ _ ih ih' => exact h.add ih ih'
    | term a b c _ hw t _ =>
      rw [hw]
      exact h.mul (h.mul (h.smul t (h.pow h4 a)) (h.pow h6 b)) (h.pow hd c)
  obtain ⟨n, p⟩ := hf.clear_level (R := ⊤) (by intro; trivial)
  convert! h.mul (key _ _ p) (h.pow hi n) using 1
  · omega
  · funext z
    change f z = f z * _ * (discriminant z)⁻¹ ^ n
    rw [inv_pow, mul_assoc]
    simp [discriminant_ne_zero]

theorem Closed.base_int {P : ℤ → (ℍ → ℂ) → Prop} (h : Closed P)
    (p : ∀ k f, Weak 1 k f → Over ⊥ (expansion 1 f) → P k f)
    (k : ℤ) (f : ℍ → ℂ) (hf : Weak 1 k f) :
    P k f :=
  h.base (p _ _ weakE4 (overE4 _)) (p _ _ weakE6 (overE6 _)) (p _ _ weakD (overD _))
    (p _ _ weakDinv (overDinv _)) k f hf

open Polynomial

private lemma rational_poly {w : ℕ} (hf : LevelPoly rats (12 * w) f) :
    ∃ p : ℚ[X], f = aeval j p * discriminant ^ w := by
  induction hf with
  | zero => exact ⟨0, by simp⟩
  | add _ _ ih ih' =>
    obtain ⟨p, hp⟩ := ih
    obtain ⟨p', hp'⟩ := ih'
    exact ⟨p+p', by rw [hp, hp', map_add, add_mul]⟩
  | term a b c hb hw t ht =>
    obtain rfl : b = 0 := by omega
    obtain ⟨m, rfl, rfl⟩ : ∃ m : ℕ, a = 3 * m ∧ w = m+c := ⟨a/3, by omega⟩
    obtain ⟨t, rfl⟩ := mem_rats.mp ht
    refine ⟨C t * X ^ m, ?_⟩
    rw [map_mul, aeval_C, map_pow, aeval_X]
    funext z
    simp [j, div_pow, pow_add, pow_mul]
    field_simp [discriminant_ne_zero]

theorem Weak.polynomial_j (hf : Weak 1 0 f) (hr : Over rats (expansion 1 f)) :
    ∃ p : ℚ[X], f = aeval j p := by
  obtain ⟨n, hn⟩ := hf.clear_level hr
  rw [zero_add] at hn
  obtain ⟨p, hp⟩ := rational_poly hn
  exact ⟨p, funext fun z =>
    mul_right_cancel₀ (pow_ne_zero n (discriminant_ne_zero z)) (congrFun hp z)⟩

lemma Over.level {N : ℕ} [NeZero N] (hf : Weak 1 k f) (hr : Over R (expansion 1 f)) :
    Over R (expansion N f) := by
  rw [(hf.has.expand_one N).eq]; exact hr.expand _

lemma Over.of_level {N : ℕ} [NeZero N] (hf : Weak 1 k f) (hr : Over R (expansion N f)) :
    Over R (expansion 1 f) := by
  intro i
  rw [← hf.has.expand_coeff N]
  exact hr _

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve
end
end
end

/- @MOD OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurveArithmeticSpec -/
section
section

open UpperHalfPlane ModularForm CongruenceSubgroup MatrixGroups

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve








class TorsionPad : Prop where
  forms (N : ℕ) [NeZero N] (k : ℕ) (hk : k = 2 ∨ k = 3) :
    ∃ (f : ℂ → ModularForm (Gamma1 N) k) (P : ℕ → Polynomial ℤ),
      (∀ n : ℕ, (P n).eval 1 = if n = 0 then (if k = 2 then 12 else 24) else 0) ∧
      ∀ (T : ℂ), T ^ N = 1 → T ≠ 1 →
        (∀ γ : SL(2, ℤ), γ ∈ Gamma0 N →
          (f T : ℍ → ℂ) ∣[(k : ℤ)] γ = (f (T ^ γ.1 1 1) : ℍ → ℂ)) ∧
        (∀ n, Polynomial.aeval T (P n) = (1 - T) ^ k * (qExpansion 1 (f T)).coeff n)



class WeakArithmetic : Prop where
  bounded {N : ℕ} [NeZero N] {k : ℤ} (f : ModularForm (Gamma N) k) :
    ∃ L : Submodule ℤ ℂ, L.FG ∧ ∀ n, (qExpansion N f).coeff n ∈ L

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve
end
end

/- @MOD OAI.NumberTheory.Transcendence.MixedTate.Elliptic.BoundedDen -/
section
open UpperHalfPlane ModularForm CongruenceSubgroup

section

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic


class BoundedDen : Prop where
  bounded {N : ℕ} [NeZero N] {k : ℤ} (f : ModularForm (Gamma1 N) k)
      (halg : ∀ n, (qExpansion 1 f).coeff n ∈ qbar) :
    ∃ D : ℕ, 0 < D ∧ ∀ n, IsIntegral ℤ ((D : ℂ) * (qExpansion 1 f).coeff n)

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic
end
end

/- @MOD OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurveTorsion -/
section
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve

open UpperHalfPlane ModularForm CongruenceSubgroup MatrixGroups OAI.NumberTheory.Transcendence.MixedTate.Modular
open scoped Matrix Manifold

variable {N k : ℕ}


abbrev Row (N : ℕ) := Fin 2 → ZMod N

variable {v w : Row N}

def arg (v : Row N) (z : ℍ) : ℂ := ((v 0).val * (z : ℂ) + (v 1).val) / N


def torsion (k : ℕ) (v : Row N) (z : ℍ) : ℂ :=
  coord k (weierX z (arg v z)) (weierY z (arg v z))

lemma row_ext (h : v 0 = w 0) (h' : v 1 = w 1) : v = w := by
  funext i; fin_cases i <;> assumption

lemma deck_ne (hv : v ≠ 0) (α : Deck N) : v ᵥ* α.val ≠ 0 := by
  intro h
  apply hv
  rw [← Matrix.vecMul_one v]
  have e : α.val * α⁻¹.val = 1 :=
    congrArg (fun α : Deck N => α.val) (mul_inv_cancel α)
  rw [← e, ← Matrix.vecMul_vecMul, h, Matrix.zero_vecMul]

variable [NeZero N]

private lemma in_lat (z : ℍ) (a b : ℤ) :
    (a * (z : ℂ) + b) / N ∈ lat z ↔ (a : ZMod N) = 0 ∧ (b : ZMod N) = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd]
  simpa using tors_mem z a b N (by exact_mod_cast NeZero.ne N)

lemma arg_not_mem (hv : v ≠ 0) (z : ℍ) : arg v z ∉ lat z := by
  have h := in_lat (N := N) z (v 0).val (v 1).val
  simp only [Int.cast_natCast, ZMod.natCast_zmod_val] at h
  rw [arg, h]
  exact fun ⟨a,b⟩ => hv (row_ext a b)

lemma diff_arg (z : ℍ) (a b : ℤ) :
    (a * (z : ℂ) + b) / N - arg w z ∈ lat z ↔ (a : ZMod N) = w 0 ∧ (b : ZMod N) = w 1 := by
  have h := in_lat (N := N) z (a - (w 0).val) (b - (w 1).val)
  push_cast at h
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, sub_eq_zero, sub_eq_zero] at h
  rw [arg, ← h, ← sub_div, add_sub_add_comm, ← sub_mul]

lemma arg_sub (z : ℍ) : arg v z - arg w z ∈ lat z ↔ v = w := by
  have h := diff_arg (w := w) z (v 0).val (v 1).val
  simp only [Int.cast_natCast, ZMod.natCast_zmod_val] at h
  exact h.trans ⟨fun ⟨a,b⟩ => row_ext a b, fun e => by simp [e]⟩

lemma arg_add (z : ℍ) : arg v z + arg w z ∈ lat z ↔ v + w = 0 := by
  have h := in_lat (N := N) z ((v 0).val + (w 0).val) ((v 1).val + (w 1).val)
  simp only [Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val] at h
  rw [arg, arg, ← add_div, add_add_add_comm, ← add_mul, h]
  exact ⟨fun ⟨a,b⟩ => row_ext a b, fun e => ⟨congrFun e 0, congrFun e 1⟩⟩

lemma torsionX_eq (hv : v ≠ 0) (hw : w ≠ 0) (z : ℍ) :
    torsion 2 v z = torsion 2 w z ↔ v = w ∨ v + w = 0 := by
  change _ / tatePeriod ^ 2 = _ / tatePeriod ^ 2 ↔ _
  rw [div_left_inj₀ (pow_ne_zero _ tatePeriod_ne_zero),
    X_eq_iff (arg_not_mem hv z) (arg_not_mem hw z), arg_sub, arg_add]

lemma torsionY_zero (z : ℍ) : torsion 3 v z = 0 ↔ v + v = 0 := by
  change _ / tatePeriod ^ 3 = 0 ↔ _
  rw [div_eq_iff (pow_ne_zero _ tatePeriod_ne_zero), zero_mul, Y_zero, two_mul, arg_add]

lemma torsion_ext (hv : v ≠ 0) (hw : w ≠ 0) {z : ℍ}
    (hx : torsion 2 v z = torsion 2 w z) (hy : torsion 3 v z = torsion 3 w z) :
    v = w :=
  (arg_sub _).mp (cubic_inj (arg_not_mem hv z) (arg_not_mem hw z)
    ((div_left_inj₀ (pow_ne_zero 2 tatePeriod_ne_zero)).mp hx)
    ((div_left_inj₀ (pow_ne_zero 3 tatePeriod_ne_zero)).mp hy))

lemma denom_arg (γ : SL(2, ℤ)) (z : ℍ) :
    denom γ z * arg v (γ • z) - arg (v ᵥ* (red N γ).val) z ∈ lat z := by
  have h := denom_linv γ z (fun i => (v i).val)
  simp only [Int.cast_natCast] at h
  rw [arg, ← mul_div_assoc, h, diff_arg]
  suffices ∀ i, (((((fun j => ((v j).val : ℤ)) ᵥ* γ.val) i) : ℤ) : ZMod N) =
      (v ᵥ* (red N γ).val) i from ⟨this _, this _⟩
  intro i
  simp only [Matrix.vecMul, dotProduct, Int.cast_sum, Int.cast_mul,
    Int.cast_natCast, ZMod.natCast_zmod_val, red_apply]

lemma slash_torsion (hk : k = 2 ∨ k = 3) (v : Row N) (γ : SL(2, ℤ)) :
    torsion k v ∣[(k : ℤ)] γ = torsion k (v ᵥ* (red N γ).val) := by
  funext z
  rw [SL_slash_apply, zpow_neg, zpow_natCast]
  rcases hk with rfl | rfl
  · simp only [torsion, coord, ite_true, weierX]
    rw [← X_eq (denom_arg (v := v) γ z), (std_scale γ z).X]
    ring
  · simp only [torsion, coord, show (3:ℕ) ≠ 2 by decide, ite_false, weierY]
    rw [← Y_eq (denom_arg (v := v) γ z), (std_scale γ z).Y]
    ring

lemma fixed_torsion (hk : k = 2 ∨ k = 3) (v : Row N) : InvAt k Γ(N) (torsion k v) := by
  intro γ hγ
  rw [slash_torsion hk, show red N γ = 1 from hγ, Matrix.SpecialLinearGroup.coe_one,
    Matrix.vecMul_one]

lemma act_torsion (hk : k = 2 ∨ k = 3) (v : Row N) (α : Deck N) :
    act k α (torsion k v) = torsion k (v ᵥ* α.val) := by
  rw [act, slash_torsion hk, red_rep]

lemma holo_torsion [Weighted] (k : ℕ) (hv : v ≠ 0) : MDiff (torsion k v) := by
  intro z
  have ha : AnalyticAt ℂ (fun x => (ofComplex x : ℂ)) (z : ℂ) :=
    analyticAt_id.congr (eventuallyEq_coe_comp_ofComplex z.im_pos).symm
  have hu : AnalyticAt ℂ (arg v ∘ ofComplex) (z : ℂ) :=
    ((analyticAt_const.mul ha).add analyticAt_const).div_const
  have hpair := analyticAt_id.prod hu
  rw [UpperHalfPlane.mdifferentiableAt_iff]
  have hn : arg v (ofComplex z) ∉ lat z := by
    rw [ofComplex_apply]
    exact arg_not_mem hv z
  unfold torsion coord
  by_cases hk : k = 2
  · simp only [ite_eq_left hk]
    exact ((Weighted.analytic_X hn).comp (f := fun x => (x, arg v (ofComplex x))) hpair).differentiableAt
  · simp only [ite_eq_right hk]
    exact ((Weighted.analytic_Y hn).comp (f := fun x => (x, arg v (ofComplex x))) hpair).differentiableAt



open ZMod (stdAddChar)

lemma char_primitive (N : ℕ) [NeZero N] :
    IsPrimitiveRoot (stdAddChar (1 : ZMod N)) N := by
  rw [← Int.cast_one, ZMod.stdAddChar_coe, Int.cast_one, mul_one]
  exact Complex.isPrimitiveRoot_exp _ (NeZero.ne N)

lemma char_surj {A : ℂ} (hA : A ^ N = 1) : ∃ b : ZMod N, stdAddChar b = A := by
  obtain ⟨i, _, rfl⟩ := (char_primitive N).eq_pow_of_pow_eq_one hA
  exact ⟨_, AddChar.map_nsmul_eq_pow ..⟩

lemma char_pow (b : ZMod N) : stdAddChar b ^ N = 1 := by
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
    AddChar.map_zero_eq_one]

lemma char_ne_one (hv : v ≠ 0) (hm : (v 0).val = 0) : stdAddChar (v 1) ≠ 1 := by
  intro e
  apply hv
  exact row_ext ((ZMod.val_eq_zero _).mp hm)
    (ZMod.injective_stdAddChar (e.trans (AddChar.map_zero_eq_one _).symm))

lemma padFactor_ne (k : ℕ) (hv : v ≠ 0) :
    padFactor k (v 0).val (stdAddChar (v 1)) ≠ 0 := by
  unfold padFactor
  apply mul_ne_zero _ (by norm_num)
  split
  · rename_i hm; exact pow_ne_zero _ (sub_ne_zero.mpr (char_ne_one hv hm).symm)
  · exact one_ne_zero

lemma ex_arg (v : Row N) (z : ℍ) :
    ex (arg v z) = stdAddChar (v 1) * q N z ^ (v 0).val := by
  have h₁ : ex ((v 1).val / (N:ℂ)) = stdAddChar (v 1) := by
    have h := ZMod.stdAddChar_coe (N := N) (v 1).val
    rw [Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_natCast] at h
    rw [ex, h, ← mul_div_assoc]
    rfl
  have h₂ : ex ((z:ℂ) / N) = q N z := by simpa [q] using ex_q N z
  rw [arg, add_div, ex_add, h₁, mul_div_assoc, ex_nat, h₂, mul_comm]

def LambertFormula (N : ℕ) [NeZero N] (L : LambertData) : Prop :=
  ∀ v : Row N, v ≠ 0 → ∀ z : ℍ,
    let m := (v 0).val
    let A := stdAddChar (v 1)
    let t := q N z
    let u := A * t^m
    let u' := A^(N-1) * t^(N-m)
    LambertDomain (t^N) u ∧ ∀ k,
      torsion k v z = coord k (L.X (t^N) u u') (L.Y (t^N) u u')

lemma lambert_formula (N : ℕ) [NeZero N] [Weighted] : ∃ L, LambertFormula N L := by
  obtain ⟨L, h⟩ := Weighted.lambert
  refine ⟨L, ?_⟩
  intro v hv z m A t u u'
  have hA : ‖A‖ = 1 := by simp [A, ZMod.stdAddChar_apply]
  have ht : ‖t‖ < 1 := (q_mem _ z).2
  have he : ex z = t^N := by
    rw [q_pow]
    simpa [q] using ex_q (↑(1:ℕ)) z
  have ht' : ‖t^N‖ < 1 := he ▸ ex_lt z
  have hm : m < N := ZMod.val_lt _
  have hu : LambertDomain (t^N) u := by
    unfold u
    by_cases hm₀ : m = 0
    · rw [hm₀, pow_zero, mul_one]
      exact lambertDomain_unit ht' hA.le (char_ne_one hv hm₀)
    · apply lambertDomain_ball ht'
      rw [norm_mul, hA, one_mul, norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) ht hm₀
  have hu' : LambertDomain (t^N) u' := by
    apply lambertDomain_ball ht'
    unfold u'
    rw [norm_mul, norm_pow, hA, one_pow, one_mul, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) ht (by omega)
  have e : u * u' = t^N := by
    unfold u u'
    rw [mul_mul_mul_comm, ← pow_add, ← pow_succ', show N-1+1=N by omega,
      show m + (N-m)=N by omega, char_pow, one_mul]
  refine ⟨hu, fun k => ?_⟩
  obtain ⟨-, hx, hy⟩ := h z _ _ _ _ he (ex_arg v z) e hu hu'
  rw [torsion, hx, hy]

open Filter Topology

lemma LambertFormula.pad {L : LambertData} (h : LambertFormula N L)
    (hk : k = 2 ∨ k = 3) (hv : v ≠ 0) (z : ℍ) :
    padDisk L N k (v 0).val (stdAddChar (v 1)) (q N z) =
      padFactor k (v 0).val (stdAddChar (v 1)) * torsion k v z := by
  obtain ⟨hu, e⟩ := h v hv z
  rw [padDisk_eq L hk _ _ hu, e]

lemma bounded_torsion [Weighted] (hk : k = 2 ∨ k = 3) (hv : v ≠ 0) :
    Bounded k (torsion k v) := by
  obtain ⟨L, h⟩ := lambert_formula N
  intro γ
  rw [slash_torsion hk]
  have hn := deck_ne hv (red N γ)
  generalize v ᵥ* (red N γ).val = w at hn ⊢
  have ht := ((pad_integral L (ZMod.val_lt (w 0)) k).analytic (stdAddChar (w 1))).continuousAt
  have hu := (ht.tendsto.comp (tendsto_q_zero N)).const_mul
    (padFactor k (w 0).val (stdAddChar (w 1)))⁻¹
  exact (hu.congr (f₂ := torsion k w) (fun z => by
    rw [Function.comp_apply, h.pad hk hn, inv_mul_cancel_left₀ (padFactor_ne k hn)])).isBigO_one ℝ

lemma weak_torsion [Weighted] (hk : k = 2 ∨ k = 3) (hv : v ≠ 0) :
    Weak N k (torsion k v) :=
  (bounded_torsion hk hv).weak (fixed_torsion hk v) (holo_torsion k hv)

variable [Weighted]

open Polynomial LaurentSeries


theorem torsion_coeff (hk : k = 2 ∨ k = 3) (a : ZMod N) (n : ℤ) :
    ∃ p : Polynomial ℤ,
      (a = 0 → aeval (1:ℂ) p = if n = 0 then (if k = 2 then 12 else 24) else 0) ∧
      ∀ v : Row N, v ≠ 0 → v 0 = a →
        aeval (stdAddChar (v 1)) p = padFactor k a.val (stdAddChar (v 1)) *
          (expansion N (torsion k v)).coeff n := by
  obtain ⟨L, h⟩ := lambert_formula N
  have hp :
      ∃ p : Polynomial ℤ,
        (a = 0 → aeval (1:ℂ) p = if n = 0 then (if k = 2 then 12 else 24) else 0) ∧
        ∀ A, aeval A p = (taylorSeries 0 (padDisk L N k a.val A) : ℂ⸨X⸩).coeff n := by
    rcases lt_or_ge n 0 with hn | hn
    · exact ⟨0, by simp [hn.ne], fun A => by rw [map_zero, (hasOrder_coe _).coeff_eq_zero hn]⟩
    lift n to ℕ using hn
    obtain ⟨p, hp⟩ := pad_poly L (ZMod.val_lt a) k n
    refine ⟨p, ?_, fun A => by rw [coeff_coe_powerSeries, hp]⟩
    rintro rfl
    simp [hp, pad_one]
  obtain ⟨p, hone, hp⟩ := hp
  refine ⟨p, hone, ?_⟩
  rintro v hv rfl
  have series := HasExpansion.ofDisk_taylor (N := N)
    ((pad_integral L (ZMod.val_lt (v 0)) k).analytic (stdAddChar (v 1)))
  have eq : padDisk L N k (v 0).val (stdAddChar (v 1)) ∘ q N =
      padFactor k (v 0).val (stdAddChar (v 1)) • torsion k v :=
    funext (h.pad hk hv)
  rw [eq] at series
  rw [hp, series.unique ((weak_torsion hk hv).has.smul _), HahnSeries.coeff_smul, smul_eq_mul]


theorem Closed.generate_torsion {P : ℤ → (ℍ → ℂ) → Prop} (h : Closed P)
    (base : ∀ k f, Weak 1 k f → Over ⊥ (expansion 1 f) → P k f)
    (tor : ∀ k : ℕ, k = 2 ∨ k = 3 → ∀ v : Row N, v ≠ 0 → P k (torsion k v))
    {k : ℤ} {f : ℍ → ℂ} (hf : Weak N k f) :
    P k f := by
  refine h.generate (h.base_int base) ?_ hf
  intro α hα
  obtain ⟨v, hne⟩ : ∃ v, v ≠ v ᵥ* α.val := by
    by_contra! hab
    apply hα
    apply Subtype.ext
    ext i j
    have e := hab (Pi.single i 1)
    rw [Matrix.single_vecMul, one_smul] at e
    simpa [Pi.single_apply, Matrix.one_apply, eq_comm] using congrFun e.symm j
  have hv : v ≠ 0 := by rintro rfl; exact hne (Matrix.zero_vecMul _).symm
  have hw := deck_ne hv α
  by_cases hm : v + v ᵥ* α.val = 0
  · refine ⟨_, _, weak_torsion (.inr rfl) hv, tor _ (.inr rfl) _ hv, fun z => ?_⟩
    rw [act_torsion (.inr rfl)]
    exact fun hy => hne (torsion_ext hv hw ((torsionX_eq hv hw z).mpr (.inr hm)) hy)
  · refine ⟨_, _, weak_torsion (.inl rfl) hv, tor _ (.inl rfl) _ hv, fun z => ?_⟩
    rw [act_torsion (.inl rfl), Ne, torsionX_eq hv hw]; exact not_or.mpr ⟨hne, hm⟩



omit [Weighted] in
lemma fixed_torsion_gamma1 (hk : k = 2 ∨ k = 3) (hv₀ : v 0 = 0) :
    InvAt k (Gamma1 N) (torsion k v) := by
  intro γ hγ
  obtain ⟨-, hd, hc⟩ := (Gamma1_mem ..).mp hγ
  have e : v ᵥ* (red N γ).val = v := by
    apply row_ext <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, hv₀, hc, hd]
  rw [slash_torsion hk, e]

private lemma padForm_exists (N : ℕ) [NeZero N] (hk : k = 2 ∨ k = 3) (A : ℂ) :
    ∃ f : ModularForm (Gamma1 N) k, ∀ v : Row N, v ≠ 0 → v 0 = 0 → stdAddChar (v 1) = A →
      (f : ℍ → ℂ) = (12 : ℂ) • torsion k v := by
  by_cases h : ∃ v : Row N, v ≠ 0 ∧ v 0 = 0 ∧ stdAddChar (v 1) = A
  · obtain ⟨v, hv, hv₀, rfl⟩ := h
    refine ⟨(12 : ℂ) • bundle (fixed_torsion_gamma1 hk hv₀) (holo_torsion k hv)
      (bounded_torsion hk hv), ?_⟩
    intro w _ hw₀ e
    have : w = v := row_ext (hw₀.trans hv₀.symm) (ZMod.injective_stdAddChar e)
    subst w
    rfl
  · exact ⟨0, fun v h₁ h₂ h₃ => (h ⟨v, h₁, h₂, h₃⟩).elim⟩

theorem TorsionPad.assemblyStep : TorsionPad where
  forms N _ k hk := by
    choose f hf using padForm_exists N hk
    choose p hp using torsion_coeff hk (0 : ZMod N)
    refine ⟨f, fun n => p (N * n), ?_, ?_⟩
    · intro n
      have e := (hp (N * n)).1 rfl
      simp only [mul_eq_zero, Nat.cast_eq_zero, NeZero.ne, false_or] at e
      rw [← map_one (algebraMap ℤ ℂ), aeval_algebraMap_apply_eq_algebraMap_eval,
        algebraMap_int_eq, Int.coe_castRingHom] at e
      dsimp only at e
      exact_mod_cast e
    · intro A hA hne
      obtain ⟨v, hv₀, hv, rfl⟩ : ∃ v : Row N, v 0 = 0 ∧ v ≠ 0 ∧ stdAddChar (v 1) = A := by
        obtain ⟨b, hb⟩ := char_surj hA
        refine ⟨![0,b], rfl, fun e => hne ?_, hb⟩
        rw [← hb, show b = 0 from congrFun e 1, AddChar.map_zero_eq_one]
      constructor
      · intro γ hγ
        rw [hf _ _ hv hv₀ rfl, SL_smul_slash, slash_torsion hk]
        symm
        apply hf _ _ (deck_ne hv _)
        · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, hv₀, Gamma0_mem.mp hγ]
        · rw [← AddChar.map_zsmul_eq_zpow]
          simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, hv₀, mul_comm]
      · intro n
        have e := (has_gamma1 (f (stdAddChar (v 1)))).expand_coeff N n
        rw [coeff_coe_powerSeries] at e
        dsimp only
        rw [(hp _).2 v hv hv₀, ← e, hf _ _ hv hv₀ rfl,
          ((weak_torsion hk hv).has.smul _).eq, HahnSeries.coeff_smul]
        simp [padFactor, mul_assoc]




def Small (s : ℂ⸨X⸩) : Prop := ∃ L : Submodule ℤ ℂ, L.FG ∧ ∀ n, s.coeff n ∈ L

variable {s t : ℂ⸨X⸩}

omit [Weighted] in section

lemma Over.small (hs : Over ⊥ s) : Small s := by
  refine ⟨ℤ ∙ (1 : ℂ), Submodule.fg_span_singleton _, fun n => ?_⟩
  obtain ⟨i, hi⟩ := Subring.mem_bot.mp (hs n)
  exact Submodule.mem_span_singleton.mpr ⟨i, by simp [hi]⟩

lemma Small.C (c : ℂ) : Small (HahnSeries.C c) := by
  refine ⟨ℤ ∙ c, Submodule.fg_span_singleton _, fun n => ?_⟩
  rw [HahnSeries.C_apply, HahnSeries.coeff_single]
  split
  · exact Submodule.mem_span_singleton_self _
  · exact Submodule.zero_mem _

lemma Small.sub (hs : Small s) (ht : Small t) : Small (s - t) := by
  obtain ⟨L, h, m⟩ := hs
  obtain ⟨L', h', m'⟩ := ht
  refine ⟨_, h.sup h', fun n => ?_⟩
  rw [HahnSeries.coeff_sub]
  exact sub_mem (Submodule.mem_sup_left (m _)) (Submodule.mem_sup_right (m' _))

lemma Small.mul (hs : Small s) (ht : Small t) : Small (s * t) := by
  obtain ⟨L, h, m⟩ := hs
  obtain ⟨L', h', m'⟩ := ht
  refine ⟨_, h.mul h', fun n => ?_⟩
  rw [HahnSeries.coeff_mul]
  exact Submodule.sum_mem _ (fun _ _ => Submodule.mul_mem_mul (m _) (m' _))

lemma smallClosed (N : ℕ) [NeZero N] :
    Closed (fun k f => Weak N k f ∧ Small (expansion N f)) where
  zero := by
    rw [HasExpansion.zero.eq]
    exact ⟨Weak.zero, by simpa using Small.C 0⟩
  sub := by
    rintro k f g ⟨hf, hs⟩ ⟨hg, ht⟩
    rw [(hf.has.sub hg.has).eq]
    exact ⟨hf.sub hg, hs.sub ht⟩
  mul := by
    rintro k l f g ⟨hf, hs⟩ ⟨hg, ht⟩
    rw [(hf.has.mul hg.has).eq]
    exact ⟨hf.mul hg, hs.mul ht⟩
  const c := by
    rw [(HasExpansion.C c).eq]
    exact ⟨Weak.const _, Small.C c⟩

end

lemma small_torsion (hk : k = 2 ∨ k = 3) (hv : v ≠ 0) :
    Small (expansion N (torsion k v)) := by
  have ha : IsIntegral ℤ (stdAddChar (v 1)) :=
    .of_pow (NeZero.pos N) (by rw [char_pow]; exact isIntegral_one)
  let c := padFactor k (v 0).val (stdAddChar (v 1))
  refine ⟨_, (Submodule.fg_span_singleton c⁻¹).mul ha.fg_adjoin_singleton, fun n => ?_⟩
  obtain ⟨p, _, hp⟩ := torsion_coeff hk (v 0) n
  rw [← inv_mul_cancel_left₀ (padFactor_ne k hv) ((expansion N _).coeff n), ← hp v hv rfl]
  apply Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _)
  rw [Algebra.adjoin_singleton_eq_range_aeval]
  exact ⟨p, rfl⟩

lemma Weak.small {l : ℤ} {f : ℍ → ℂ} (hf : Weak N l f) : Small (expansion N f) :=
  ((smallClosed N).generate_torsion
    (fun _ _ h e => ⟨h.of_one, (e.level h).small⟩)
    (fun _ hk _ hv => ⟨weak_torsion hk hv, small_torsion hk hv⟩) hf).2

theorem WeakArithmetic.assemblyStep : WeakArithmetic where
  bounded f := by
    obtain ⟨L, h, m⟩ := (weak_gamma f).small
    refine ⟨_, h, fun n => ?_⟩
    rw [← coeff_coe_powerSeries, ← (has_gamma f).eq]
    exact m _

omit [Weighted] in section

private lemma common {M : Submodule ℤ ℂ} {L : Submodule ℤ ℂ} (hL : L.FG)
    (h : ∀ x ∈ L, ∃ d : ℤ, d ≠ 0 ∧ d • x ∈ M) :
    ∃ d : ℤ, d ≠ 0 ∧ ∀ x ∈ L, d • x ∈ M := by
  induction L, hL using Submodule.fg_induction with
  | singleton x =>
    obtain ⟨d, hd, hm⟩ := h x (Submodule.mem_span_singleton_self x)
    refine ⟨d, hd, fun y hy => ?_⟩
    obtain ⟨i, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [smul_comm]
    exact M.smul_mem _ hm
  | sup L L' _ _ ih ih' =>
    obtain ⟨d, hd, hm⟩ := ih (fun x hx => h x (Submodule.mem_sup_left hx))
    obtain ⟨d', hd', hm'⟩ := ih' (fun x hx => h x (Submodule.mem_sup_right hx))
    refine ⟨d' * d, mul_ne_zero hd' hd, fun x hx => ?_⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
    rw [mul_smul, smul_add, smul_add, smul_comm d' d b]
    exact add_mem (M.smul_mem _ (hm _ ha)) (M.smul_mem _ (hm' _ hb))

private theorem Small.common (hs : Small s) (S R : Subring ℂ)
    (h : ∀ x ∈ S, ∃ d : ℤ, d ≠ 0 ∧ d • x ∈ R) :
    ∃ D : ℕ, 0 < D ∧ ∀ i, s.coeff i ∈ S → D * s.coeff i ∈ R := by
  obtain ⟨L, hL, m⟩ := hs
  obtain ⟨d, hd, hm⟩ := MCurve.common (M := R.toAddSubgroup.toIntSubmodule)
    (hL.of_le (S := L ⊓ S.toAddSubgroup.toIntSubmodule) inf_le_left)
    (fun x hx => h x hx.2)
  refine ⟨(d^2).toNat, by have := sq_pos_of_ne_zero hd; omega, fun i hi => ?_⟩
  rw [← Int.cast_natCast, ← zsmul_eq_mul, Int.toNat_of_nonneg (sq_nonneg _), sq, mul_smul]
  exact R.toAddSubgroup.toIntSubmodule.smul_mem _ (hm _ ⟨m i, hi⟩)

lemma Small.algebraic (hs : Small s) :
    ∃ D : ℕ, 0 < D ∧ ∀ i, s.coeff i ∈ qbar → IsIntegral ℤ ((D:ℂ) * s.coeff i) := by
  apply hs.common qbar.toSubalgebra.toSubring (integralClosure ℤ ℂ).toSubring
  intro x hx
  have := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  exact ((mem_algebraicClosure_iff.mp (show x ∈ qbar from hx)).restrictScalars ℤ).exists_integral_multiple

lemma Small.rational (hs : Small s) :
    ∃ D : ℕ, 0 < D ∧ ∀ i, s.coeff i ∈ rats → D * s.coeff i ∈ (⊥ : Subring ℂ) := by
  apply hs.common
  intro x hx
  obtain ⟨q, rfl⟩ := mem_rats.mp hx
  refine ⟨q.den, by exact_mod_cast q.den_ne_zero, Subring.mem_bot.mpr ⟨q.num, ?_⟩⟩
  rw [zsmul_eq_mul, Int.cast_natCast]
  exact_mod_cast (Rat.den_mul_eq_num q).symm

lemma Small.good (hs : Small s) (hr : Over rats s) :
    ∃ D : ℕ, 0 < D ∧ Over (Algebra.adjoin ℤ {(D : ℂ)⁻¹}).toSubring s := by
  obtain ⟨D, hd, hm⟩ := hs.rational
  refine ⟨D, hd, fun i => ?_⟩
  rw [← inv_mul_cancel_left₀ (show (D:ℂ) ≠ 0 by exact_mod_cast hd.ne') (s.coeff i)]
  exact mul_mem (show _ ∈ Algebra.adjoin ℤ _ from Algebra.subset_adjoin (by simp))
    ((bot_le : ⊥ ≤ (Algebra.adjoin ℤ {(D : ℂ)⁻¹}).toSubring) (hm i (hr i)))

end

theorem assemblyStepBoundedDen : BoundedDen where
  bounded {N} _ _ f hf := by
    obtain ⟨D, hd, hm⟩ := (weak_gamma1 f).small.algebraic
    refine ⟨D, hd, fun n => ?_⟩
    have h := hm (N * n)
    rw [(has_gamma1 f).expand_coeff N, coeff_coe_powerSeries] at h
    exact h (hf n)

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Analytic.Passive -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

open FieldChart
open Nat (Primes)


def HasRoots (K : Subfield ℂ) (N : ℕ) : Prop := ∀ x : ℂ, x^N = 1 → x ∈ K

lemma HasRoots.mono {K L : Subfield ℂ} {N : ℕ} (h : HasRoots K N)
    (hle : K ≤ L) : HasRoots L N := fun x hx => hle (h x hx)

lemma HasRoots.of_dvd {K : Subfield ℂ} {m n : ℕ} (h : HasRoots K n) (d : m ∣ n) :
    HasRoots K m := by
  obtain ⟨t, rfl⟩ := d
  exact fun x hx => h x (by rw [pow_mul, hx, one_pow])

lemma HasRoots.top (N : ℕ) : HasRoots ⊤ N := fun _ _ => trivial

lemma HasRoots.of_primitive {K : Subfield ℂ} {N : ℕ} [NeZero N] {ζ : ℂ}
    (h : IsPrimitiveRoot ζ N) (hk : ζ ∈ K) : HasRoots K N := by
  intro x hx
  obtain ⟨i, _, rfl⟩ := h.eq_pow_of_pow_eq_one hx
  exact pow_mem hk i


def jX : X := shape OAI.NumberTheory.Transcendence.MixedTate.Elliptic.j


def Cusp (v : AbsoluteValue X ℝ) : Prop := 1 < v jX


def Pedestal (b : ℕ) : Prop := b = 3 ∨ b = 4

lemma Pedestal.large {b : ℕ} (h : Pedestal b) : 3 ≤ b := by
  rcases h with rfl | rfl <;> decide

namespace FieldChart

open OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve


abbrev Col (N : ℕ) := ZMod N × ZMod N


def asRow {N : ℕ} (P : Col N) : Row N := ![-P.2, P.1]

def tx {N : ℕ} (P : Col N) := torsion 2 (asRow P)


def ratio {N : ℕ} (P Q R S : Col N) : X :=
  shape ((tx P - tx Q) / (tx R - tx S))


def enlarge {N : ℕ} (M : ℕ) (P : Col N) : Col M :=
  let d : ZMod M := ↑(M / N)
  (d * (P.1.val : ZMod M), d * (P.2.val : ZMod M))

end FieldChart


def haupt : ℕ → X :=
  stopDelta fun b => @ratio b (1,1) (1,0) (1,1) (0,1)


def tips : ℕ → Set ℂ :=
  stopDelta fun b => {c | ∃ v, XPlace v ∧ Cusp v ∧ v (haupt b - constX c) < 1}

lemma mem_tips {b} {c} : c ∈ tips b ↔
    ∃ v, XPlace v ∧ Cusp v ∧ v (haupt b - constX c) < 1 := by
  rw [tips, stopDelta_eq]; rfl


def Edge (b : ℕ) (t : X) : Prop :=
  t = (haupt b)⁻¹ ∨ ∃ c ∈ tips b, t = haupt b - constX c

lemma Edge.tip {b} {c} (h : c ∈ tips b) : Edge b (haupt b - constX c) :=
  Or.inr ⟨c, h, rfl⟩

lemma Edge.inv_haupt {b} : Edge b (haupt b)⁻¹ := Or.inl rfl


structure Reduces (v : AbsoluteValue ℂ ℝ) (q : Primes) : Prop where
  nonarch : IsNonarchimedean v
  small : v q.val < 1


def FieldChart.OnShapes (v : AbsoluteValue ℂ ℝ) (w : AbsoluteValue X ℝ) : Prop :=
  IsNonarchimedean w ∧ ∀ g, Works g →
    IsGreatest (Set.range fun i => v ((qxp (shape g)).coeff i)) (w (shape g))



def gaussV (v : AbsoluteValue ℂ ℝ) : AbsoluteValue X ℝ := by
  classical
  letI : Nonempty (AbsoluteValue X ℝ) := ⟨AbsoluteValue.trivial⟩
  exact Classical.epsilon (OnShapes v)

lemma FieldChart.gaussV_spec {v} (h : ∃ w, OnShapes v w) : OnShapes v (gaussV v) :=
  Classical.epsilon_spec h

namespace FieldChart


def resCol (q : Primes) (n : ℕ) (T : ℤ_[q] × ℤ_[q]) : Col (q.val ^ n) :=
  (Auto.residue q n T.1, Auto.residue q n T.2)


def dewdrop {N : ℕ} [NeZero N] (P : Col N) : ℂ :=
  if P.2 = 0 then 1 - ZMod.stdAddChar P.1 else 1

end FieldChart




def tooth : ℕ → (q : Primes) → ℕ → (ℤ_[q] × ℤ_[q]) → X :=
  stopDelta fun b q n T =>
    let M := b * q.val ^ n
    let A := @enlarge b M (1,0)
    let D := @enlarge b M (0,1)
    ratio (A + enlarge M (resCol q n T)) A D A


def dew (q : Primes) (n : ℕ) (T : ℤ_[q] × ℤ_[q]) : ℂ :=
  dewdrop (resCol q n T)

lemma dew_eq (q : Primes) (n : ℕ) (T : ℤ_[q] × ℤ_[q]) :
    dew q n T =
      if Auto.residue q n T.2 = 0 then 1 - ZMod.stdAddChar (Auto.residue q n T.1) else 1 := rfl

lemma tooth_congr (b : ℕ) (q : Primes) (n : ℕ) {S T : ℤ_[q] × ℤ_[q]}
    (h₁ : Auto.residue q n S.1 = Auto.residue q n T.1)
    (h₂ : Auto.residue q n S.2 = Auto.residue q n T.2) :
    tooth b q n S = tooth b q n T := by
  have h : resCol q n S = resCol q n T := Prod.ext h₁ h₂
  rw [tooth, stopDelta_eq]
  simp only [h]

lemma dew_eq_zero {q : Primes} {n : ℕ} {T : ℤ_[q] × ℤ_[q]} :
    dew q n T = 0 ↔ Auto.residue q n T.1 = 0 ∧ Auto.residue q n T.2 = 0 := by
  rw [dew_eq]
  split
  next h =>
    rw [and_iff_left h, sub_eq_zero, eq_comm,
      ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := q.val ^ n)), ZMod.injective_stdAddChar.eq_iff]
  next h => simp [h]


def closedUnit (L : Subfield X) (v : AbsoluteValue X ℝ) : Set X :=
  {x | x ∈ L ∧ v x ≤ 1}



class Passive : Prop where
  based_fg (f : X) : ∃ s : Set ℂ, s.Finite ∧ f ∈ based (Subfield.closure s)
  jX_mem (K : Subfield ℂ) : jX ∈ fiber 1 K
  jX_transcendental : Transcendental ℂ jX

  residue {w} (hw : XPlace w) {f} (hf : w f ≤ 1) :
    ∃ c, w (f - constX c) < 1
  nontriv_full {w} (hw : XPlace w) (N : ℕ) : ∃ f ∈ full N, 1 < w f
  uniformizer {w} (hw : XPlace w) {N} (hN : 3 ≤ N) {K} (hK : HasRoots K N)
      (h : ∃ f ∈ fiber N K, 1 < w f) :
    ∃ t ∈ fiber N K, t ≠ 0 ∧ w t < 1 ∧
      ∀ f ∈ full N, f ≠ 0 → ∃ i : ℤ, w f = w t ^ i
  finite_support {f : X} (hf : f ≠ 0) {N} (hN : 0 < N) :
    (closedUnit (full N) '' {w | XPlace w ∧ w f ≠ 1}).Finite
  constant {f : X} (h : ∀ w, XPlace w → w f ≤ 1) : ∃ c, f = constX c

  gauss_nonarch {v : AbsoluteValue ℂ ℝ} (hv : IsNonarchimedean v) : IsNonarchimedean (gaussV v)
  gauss_const {v : AbsoluteValue ℂ ℝ} (hv : IsNonarchimedean v) (c : ℂ) : gaussV v (constX c) = v c
  gauss_value {v : AbsoluteValue ℂ ℝ} (hv : IsNonarchimedean v) {K f} (hf : f ∈ based K) :
    ∃ c ∈ K, gaussV v f = v c

  haupt_mem {b} (hb : Pedestal b) {K} (hK : HasRoots K b) :
    haupt b ∈ fiber b K
  tips_mem {b} (hb : Pedestal b) {K} (hK : HasRoots K b) {c} (hc : c ∈ tips b) : c ∈ K
  tips_zero {b} (hb : Pedestal b) : 0 ∈ tips b
  tips_finite {b} (hb : Pedestal b) : (tips b).Finite
  cusp_iff {b} (hb : Pedestal b) {w} (hw : XPlace w) :
    Cusp w ↔ ∃ t, Edge b t ∧ w t < 1

  edge_transcendental {b} (hb : Pedestal b) {t} (ht : Edge b t) : Transcendental ℂ t
  polynomial {b} (hb : Pedestal b) {t} (ht : Edge b t)
      {K} (hK : HasRoots K b) {f} (hf : f ∈ fiber b K)
      (h : ∀ w, XPlace w → w t ≤ 1 → w f ≤ 1) :
    ∃ P : Polynomial ℂ, (∀ i, P.coeff i ∈ K) ∧ f = Polynomial.aeval t P
  rational {b} (hb : Pedestal b) {t} (ht : Edge b t)
      {K} (hK : HasRoots K b) {f} (hf : f ∈ fiber b K) :
    ∃ P Q : Polynomial ℂ, (∀ i, P.coeff i ∈ K) ∧ (∀ i, Q.coeff i ∈ K) ∧ Q ≠ 0 ∧
      f = Polynomial.aeval t P / Polynomial.aeval t Q

  tips_diff {b} (hb : Pedestal b) {v q} (hv : Reduces v q) (hq : ¬ q.val ∣ b)
      {c d} (hc : c ∈ tips b) (hd : d ∈ tips b) (hne : c ≠ d) :
    v (c-d) = 1
  gauss_edge {b} (hb : Pedestal b) {v q} (hv : Reduces v q) (hq : ¬ q.val ∣ b)
      {t} (ht : Edge b t) :
    gaussV v t = 1 ∧ ∀ c, 1 ≤ gaussV v (t - constX c)

  tooth_mem {b} (hb : Pedestal b) {q : Primes} (hq : ¬ q.val ∣ b)
      (n : ℕ) {K} (hK : HasRoots K (b * q.val ^ n)) (T) :
    tooth b q n T ∈ fiber (b * q.val ^ n) K
  tooth_zero {b} (hb : Pedestal b) {q : Primes} (hq : ¬ q.val ∣ b) (n : ℕ) :
    tooth b q n 0 = 0
  tooth_step {b} (hb : Pedestal b) {q : Primes} (hq : ¬ q.val ∣ b) (n : ℕ) (T) :
    tooth b q (n+1) (q.val • T) = tooth b q n T
  gauss_tooth {b} (hb : Pedestal b) {v q} (hv : Reduces v q) (hq : ¬ q.val ∣ b)
      (n : ℕ) (S T) :
    gaussV v (tooth b q n S - tooth b q n T) = v (dew q n (S - T))
  tooth_unit {b} (hb : Pedestal b) {q : Primes} (hq : ¬ q.val ∣ b)
      (n : ℕ) (S T) (h : dew q n (S - T) ≠ 0) {w} (hw : XPlace w) (hc : ¬ Cusp w) :
    w (tooth b q n S - tooth b q n T) = 1

variable [Passive]

lemma haupt_edge {b} (hb : Pedestal b) : Edge b (haupt b) := by
  simpa only [map_zero, sub_zero] using Edge.tip (Passive.tips_zero hb)

namespace Edge

variable {b : ℕ} {t : X}

lemma mem_fiber (ht : Edge b t) (hb : Pedestal b) {K} (hK : HasRoots K b) :
    t ∈ fiber b K := by
  have h := Passive.haupt_mem hb hK
  rcases ht with rfl | ⟨c, hc, rfl⟩
  · exact inv_mem h
  · exact sub_mem h (constX_mem_fiber.mpr (Passive.tips_mem hb hK hc))

lemma ne_zero (ht : Edge b t) (hb : Pedestal b) : t ≠ 0 :=
  fun e => Passive.edge_transcendental hb ht (e.symm ▸ isAlgebraic_zero)

lemma unit (ht : Edge b t) (hb : Pedestal b) {w} (hw : XPlace w) (hc : ¬ Cusp w) :
    w t = 1 := by
  have h (x) (hx : Edge b x) : 1 ≤ w x :=
    not_lt.mp fun e => hc ((Passive.cusp_iff hb hw).mpr ⟨x, hx, e⟩)
  have hj : w (haupt b) = 1 := by
    have hi := h _ inv_haupt
    rw [map_inv₀, one_le_inv_iff₀] at hi
    exact hi.2.antisymm (h _ (haupt_edge hb))
  refine le_antisymm ?_ (h _ ht)
  rcases ht with rfl | ⟨c, _, rfl⟩
  · rw [map_inv₀, hj, inv_one]
  rw [sub_eq_add_neg]
  refine (hw.nonarch _ _).trans (max_le hj.le ?_)
  rw [w.map_neg]
  by_cases hn : c = 0
  · simp [hn]
  exact (hw.trivial _ hn).le

end Edge

lemma Horiz.to_fiber {N n : ℕ} {K} {f : X} (h : Horiz (full N) n f)
    (hN : 3 ≤ N) (hK : HasRoots K N) (hf : f ∈ based K) :
    Horiz (fiber N K) n f := by
  have hm := mem_fiber.mpr ⟨h.mem, hf⟩
  refine ⟨hm, h.ne, fun w hw => ?_⟩
  by_cases h₁ : w f = 1
  · exact ⟨1, one_mem _, by simpa only [one_pow, div_one]⟩
  have hn : ∃ x ∈ fiber N K, 1 < w x := by
    rcases lt_or_gt_of_ne h₁ with hh | hh
    · exact ⟨f⁻¹, inv_mem hm, by rw [map_inv₀, one_lt_inv₀ (w.pos h.ne)]; exact hh⟩
    exact ⟨f, hm, hh⟩
  obtain ⟨z, hz, hu⟩ := h.unit w hw
  by_cases hz₀ : z = 0
  · exact ⟨z, hz₀.symm ▸ zero_mem _, hu⟩
  obtain ⟨t, ht, _, _, hgen⟩ := Passive.uniformizer hw hN hK hn
  obtain ⟨i, hi⟩ := hgen z hz hz₀
  refine ⟨t ^ i, zpow_mem ht i, ?_⟩
  rw [map_div₀, map_pow] at hu ⊢
  rw [map_zpow₀, ← hi, hu]

end OAI.NumberTheory.RankCircuits.XL.Analytic
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Analytic.Far -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

namespace FieldChart
open UpperHalfPlane OAI.NumberTheory.Transcendence.MixedTate.Elliptic MCurve
open scoped LaurentSeries

open HahnSeries


def mag : WithTop ℚ → ℝ := WithTop.recTopCoe 0 (fun x => Real.exp (-x))

lemma mag_top : mag ⊤ = 0 := rfl
lemma mag_coe (x : ℚ) : mag x = Real.exp (-x) := rfl

lemma mag_strictAnti : StrictAnti mag := by
  intro a b h
  cases a <;> cases b
  · exact not_top_lt h |>.elim
  · exact not_top_lt h |>.elim
  · exact Real.exp_pos _
  · rw [mag_coe, mag_coe, Real.exp_lt_exp, neg_lt_neg_iff, Rat.cast_lt]
    exact WithTop.coe_lt_coe.mp h

lemma mag_zero : mag 0 = 1 := by
  rw [← WithTop.coe_zero, mag_coe, Rat.cast_zero, neg_zero, Real.exp_zero]

lemma mag_add (a b) : mag (a+b) = mag a * mag b := by
  cases a <;> cases b <;> simp [← WithTop.coe_add, mag_top, mag_coe, mul_comm, Real.exp_add]

lemma mag_nonneg (a) : 0 ≤ mag a := mag_strictAnti.antitone (le_top (a := a))

lemma far_na : IsNonarchimedean (fun x => mag (qxp x).orderTop) := by
  intro x y
  change mag (qxp (x+y)).orderTop ≤ _
  rw [map_add, ← mag_strictAnti.antitone.map_min]
  exact mag_strictAnti.antitone min_orderTop_le_orderTop_add

def far : AbsoluteValue X ℝ where
        toFun x := mag (qxp x).orderTop
        map_mul' x y := by rw [map_mul, orderTop_mul, mag_add]
        nonneg' _ := mag_nonneg _
        eq_zero' _ := by
          rw [← mag_top, mag_strictAnti.injective.eq_iff]; simp
  /- -/ add_le' x y :=
          (far_na x y).trans (max_le (le_add_of_nonneg_right (mag_nonneg _))
            (le_add_of_nonneg_left (mag_nonneg _)))

lemma far_def (x) : far x = mag (qxp x).orderTop := rfl

lemma far_nonarch : IsNonarchimedean far := far_na

lemma far_const {c} (hc : c ≠ 0) : far (constX c) = 1 := by
  rw [far_def, qxp_constX, C_apply, orderTop_single hc, WithTop.coe_zero, mag_zero]

lemma far_one_coeff {x : X} (h : far x = 1) :
    (qxp x).coeff 0 ≠ 0 ∧ (qxp x).coeff 0 = (qxp x).leadingCoeff := by
  have hx : qxp x ≠ 0 := by
    rw [map_ne_zero]
    rintro rfl
    simp at h
  rw [far_def, ← mag_zero, mag_strictAnti.injective.eq_iff,
    ← order_eq_orderTop_of_ne_zero hx, ← WithTop.coe_zero, WithTop.coe_eq_coe] at h
  rw [← h, leadingCoeff_eq]
  exact ⟨coeff_order_eq_zero.not.mpr hx, rfl⟩

lemma far_sub_coeff {x} (hx : far x ≤ 1) :
    far (x - constX ((qxp x).coeff 0)) < 1 := by
  generalize he : (qxp x).coeff 0 = c
  refine lt_of_le_of_ne ?_ ?_
  · rw [sub_eq_add_neg]
    refine (far_nonarch ..).trans (max_le hx ?_)
    rw [far.map_neg]
    by_cases hc : c = 0
    · simp [hc]
    exact (far_const hc).le
  intro h
  apply (far_one_coeff h).1
  rw [map_sub, qxp_constX, coeff_sub, he, C_apply, coeff_single_same, sub_self]


def notch (N : ℕ) := Real.exp ((N : ℝ)⁻¹)

lemma notch_gt (N : ℕ) [NeZero N] : 1 < notch N :=
  Real.one_lt_exp_iff.mpr (inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N)))

variable {N : ℕ} [NeZero N] {x : X}

lemma Reads.far_eq {s} (h : Reads N x s) (hx : x ≠ 0) :
    far x = notch N ^ (-s.order) := by
  rw [far_def, h, widen_orderTop, ← order_eq_orderTop_of_ne_zero (h.ne.mpr hx),
    WithTop.map_coe, mag_coe, expn_apply, notch, ← Real.rpow_intCast, ← Real.exp_mul]
  push_cast
  ring_nf

lemma far_range (hx : x ∈ full N) (hn : x ≠ 0) : ∃ i : ℤ, far x = notch N ^ i := by
  obtain ⟨s, hs⟩ := reads hx
  exact ⟨_, hs.far_eq hn⟩

lemma Reads.far_le_one {s} (h : Reads N x s) :
    far x ≤ 1 ↔ 0 ≤ s.orderTop := by
  rw [far_def, h, widen_orderTop, ← mag_zero, mag_strictAnti.le_iff_ge]
  cases s.orderTop with
  | top => simp
  | coe i =>
      rw [WithTop.map_coe, WithTop.coe_nonneg, WithTop.coe_nonneg,
        ← (expn_strictMono N).le_iff_le (a := 0) (b := i), map_zero]

lemma far_step (hx : x ∈ full N) (n : ℕ)
    (h : far x < notch N ^ (n+1)) : far x ≤ notch N ^ n := by
  by_cases hn : x = 0
  · rw [hn, map_zero]
    exact pow_nonneg (Real.exp_pos _).le _
  obtain ⟨i, hi⟩ := far_range hx hn
  rw [hi, ← zpow_natCast, zpow_lt_zpow_iff_right₀ (notch_gt N)] at h
  rw [hi, ← zpow_natCast, zpow_le_zpow_iff_right₀ (notch_gt N)]
  omega

open Polynomial hiding X C



lemma polynomial_pole (P : X → Prop) (t : X) (ht : far t = notch N)
    (level : ∀ x, P x → x ∈ full N)
    (sub : ∀ x, P x → ∀ (c : ℂ) (n : ℕ), P (x - constX c * t ^ n))
    (base : ∀ x, P x → far x ≤ 1 → ∃ c, constX c = x)
    (hx : P x) : ∃ p : Polynomial ℂ, aeval t p = x := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (far x) (notch_gt N)
  replace hk := hk.le
  induction k generalizing x with
  | zero =>
      rw [pow_zero] at hk
      obtain ⟨c, rfl⟩ := base x hx hk
      exact ⟨Polynomial.C c, aeval_C _ _⟩
  | succ k ih =>
      have hpos : 0 < far t := ht.symm ▸ Real.exp_pos _
      have hp : 0 < far t ^ (k+1) := pow_pos hpos _
      have hn : t ^ (k+1) ≠ 0 := pow_ne_zero _ (far.pos_iff.mp hpos)
      let c := (qxp (x / t ^ (k+1))).coeff 0
      have h₁ : far (x / t ^ (k+1)) ≤ 1 := by
        rw [map_div₀, map_pow, div_le_one hp, ht]; exact hk
      have h₂ : far (x - constX c * t ^ (k+1)) < notch N ^ (k+1) := by
        rw [← ht, ← div_lt_one hp, ← map_pow, ← map_div₀, sub_div,
          mul_div_cancel_right₀ _ hn]
        exact far_sub_coeff h₁
      have h₃ := sub x hx c (k+1)
      obtain ⟨p, he⟩ := ih h₃ (far_step (level _ h₃) k h₂)
      exact ⟨p + Polynomial.C c * Polynomial.X ^ (k+1), by
        rw [map_add, he, map_mul, aeval_C, map_pow, aeval_X, sub_add_cancel]⟩

open ModularForm

lemma order_D : (expansion 1 discriminant).orderTop = ((1 : ℤ) : WithTop ℤ) := by
  apply le_antisymm
  · apply orderTop_le_of_coeff_ne_zero
    have he : expansion 1 discriminant = qExpansion 1 discriminant :=
      (has_level_one CuspForm.discriminant).eq
    rw [he, show (1 : ℤ) = ↑(1 : ℕ) by rfl, LaurentSeries.coeff_coe_powerSeries,
      discriminant_qExpansion_coeff_one]
    exact one_ne_zero
  · have h := weakD.has.zero_iff.mp zeroD
    cases e : (expansion 1 discriminant).orderTop with
    | top => exact le_top
    | coe i =>
        rw [e, WithTop.coe_pos] at h
        rw [WithTop.coe_le_coe]
        omega

lemma order_E4 : (expansion 1 E₄).orderTop = 0 := by
  rw [(has_level_one E₄).eq, ← WithTop.coe_zero]
  refine le_antisymm (orderTop_le_of_coeff_ne_zero ?_) (LaurentSeries.hasOrder_coe _)
  have h : (qExpansion 1 E₄).coeff 0 = 1 :=
    EisensteinSeries.E_qExpansion_coeff_zero (show 3 ≤ 4 by decide) ⟨2, rfl⟩
  rw [show (0 : ℤ) = ↑(0 : ℕ) by rfl, LaurentSeries.coeff_coe_powerSeries, h]
  exact one_ne_zero

lemma order_j : (expansion 1 j).orderTop = ((-1 : ℤ) : WithTop ℤ) := by
  have he : j * discriminant = (⇑E₄)^3 := by
    funext τ
    rw [Pi.mul_apply, Pi.pow_apply, OAI.NumberTheory.Transcendence.MixedTate.Elliptic.j]
    exact div_mul_cancel₀ _ (discriminant_ne_zero τ)
  have h := (weakJ.has.mul weakD.has).eq
  rw [he, (weakE4.has.pow 3).eq] at h
  have e := congrArg orderTop h
  rw [orderTop_mul, orderTop_pow, order_E4, smul_zero, order_D] at e
  generalize (expansion 1 j).orderTop = m at e
  cases m with
  | top => simp at e
  | coe m =>
      rw [← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_eq_coe] at e
      exact WithTop.coe_eq_coe.mpr (by omega)

lemma read_jX : Reads 1 jX (expansion 1 j) := .of_shape weakJ

lemma far_jX : far jX = notch 1 := by
  rw [far_def, read_jX, widen_orderTop, order_j, WithTop.map_coe, mag_coe, expn_apply, notch]
  norm_num

lemma far_place : XPlace far :=
  ⟨far_nonarch, fun _ => far_const, jX, by rw [far_jX]; exact notch_gt _⟩

lemma jX_light : Light jX := (works weakJ).light

lemma face_jX : face jX = j := (works weakJ).face_shape

lemma jX_full : jX ∈ full 1 := shape_full weakJ

lemma jX_mem (K : Subfield ℂ) : jX ∈ fiber 1 K :=
  ⟨jX_full, (read_jX.based_iff _).mpr (overJ K.toSubring)⟩

lemma const_of_alg (h : IsAlgebraic ℂ x) : ∃ c, constX c = x := by
  have := mem_algebraicClosure_iff.mpr h
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure ℂ X)] at this
  exact this

lemma transc_of_pole (h : 1 < far x) : Transcendental ℂ x := by
  intro ha
  obtain ⟨c, rfl⟩ := const_of_alg ha
  by_cases hc : c = 0
  · norm_num [hc] at h
  · rw [far_const hc] at h; exact lt_irrefl _ h

lemma jX_transc : Transcendental ℂ jX :=
  transc_of_pole (by rw [far_jX]; exact notch_gt _)

lemma Light.read (hx : Light x) (hm : x ∈ full N) :
    Reads N x (expansion N (face x)) := by
  have h := Reads.of_shape (hx.weak hm)
  rwa [hx.shape_face] at h

lemma Light.constant_level_one (hx : Light x) (hm : x ∈ full 1) (h : far x ≤ 1) :
    ∃ c, constX c = x := by
  have hw := hx.weak hm
  obtain ⟨c, e⟩ := ModularFormClass.levelOne_weight_zero_const (hw.bundleOne
    (hw.has.bounded_iff.mpr ((hx.read hm).far_le_one.mp h)))
  exact ⟨c, hx.eq (.const _) (by rw [face_const]; exact e) |>.symm⟩

lemma Light.polynomial_level_one (hx : Light x) (hm : x ∈ full 1) :
    ∃ p : Polynomial ℂ, aeval jX p = x :=
  polynomial_pole (fun x => Light x ∧ x ∈ full 1) jX far_jX
    (fun _ h => h.2)
    (fun _ h c n =>
      ⟨h.1.sub ((Light.const c).mul (jX_light.pow n)),
       sub_mem h.2 (mul_mem (constX_mem_full 1 c) (pow_mem jX_full n))⟩)
    (fun _ h => h.1.constant_level_one h.2) ⟨hx, hm⟩

lemma denom_poly (x : X) : ∃ p : Polynomial ℂ, aeval jX p ≠ 0 ∧ Light (x * aeval jX p) := by
  obtain ⟨d, hd, hl, hn, h⟩ := denominator_one x
  obtain ⟨p, rfl⟩ := hl.polynomial_level_one hd
  exact ⟨p, hn, h⟩

lemma rational_level_one (hm : x ∈ full 1) :
    ∃ p q : Polynomial ℂ, aeval jX q ≠ 0 ∧ x = aeval jX p / aeval jX q := by
  obtain ⟨d, hd, hl, hn, h⟩ := denominator_one x
  obtain ⟨q, rfl⟩ := hl.polynomial_level_one hd
  obtain ⟨p, hp⟩ := h.polynomial_level_one (mul_mem hm hd)
  exact ⟨p, q, hn, (eq_div_iff hn).mpr hp.symm⟩

lemma Light.inv (hx : Light x) (hn : ∀ τ, face x τ ≠ 0) : Light x⁻¹ := by
  obtain ⟨n, _, hw⟩ := hx.works.level
  have h : Weak n 0 (face x)⁻¹ := hw.inv hn
  have w := FieldChart.works h
  refine ⟨_, w, eq_inv_of_mul_eq_one_left ?_⟩
  have e := w.shape_mul hx.works
  rw [hx.shape_face] at e
  have e' : (face x)⁻¹ * face x = 1 := funext fun τ => inv_mul_cancel₀ (hn τ)
  rw [← e, e', shape_one]

lemma far_const_le (c) : far (constX c) ≤ 1 := by
  by_cases h : c = 0
  · simp [h]
  exact (far_const h).le

lemma j_surj : Function.Surjective j := by
  intro c
  by_contra! h
  let x := jX - constX c
  have hm := sub_mem jX_full (constX_mem_full 1 c)
  have hp : 1 < far x := by
    by_contra! e
    have h' := (far_nonarch x (constX c)).trans (max_le e (far_const_le _))
    rw [show x + constX c = jX from sub_add_cancel .., far_jX] at h'
    exact (not_le.mpr (notch_gt _)) h'
  have hx : Light x⁻¹ := (jX_light.sub (.const c)).inv (by
    intro τ
    rw [jX_light.face_sub (.const c), face_const, face_jX]
    change j τ - c ≠ 0
    exact sub_ne_zero.mpr (h τ))
  obtain ⟨d, hd⟩ := hx.constant_level_one (inv_mem hm)
    (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ hp.le)
  exact (not_le.mpr hp) (by simpa only [map_inv₀, hd, inv_inv] using far_const_le d⁻¹)

end FieldChart
end OAI.NumberTheory.RankCircuits.XL.Analytic
end
end
end

/- @MOD OAI.NumberTheory.Transcendence.MixedTate.Elliptic.QGalois -/
section
open UpperHalfPlane ModularForm CongruenceSubgroup MatrixGroups

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic





def QConjugates (σ : ℂ ≃+* ℂ) (N : ℕ) (k : ℤ) (f g : ℍ → ℂ) : Prop :=
  (∀ n, (qExpansion 1 g).coeff n = σ ((qExpansion 1 f).coeff n)) ∧
  ∀ u : (ZMod N)ˣ, (∀ z : ℂ, z ^ N = 1 → σ z = z ^ (u : ZMod N).val) →
    let D := Matrix.diagonal ![1, (u : ZMod N)]
    ∀ γ δ : SL(2, ℤ),
      (γ.1.map (Int.castRingHom (ZMod N))) * D = D * (δ.1.map (Int.castRingHom (ZMod N))) →
      ∀ n, (qExpansion N (g ∣[k] δ)).coeff n = σ ((qExpansion N (f ∣[k] γ)).coeff n)

class QGalois : Prop where
  modular {N : ℕ} [NeZero N] {k : ℤ} (σ : ℂ ≃+* ℂ) (f : ModularForm (Gamma1 N) k) :
    ∃ g : ModularForm (Gamma1 N) k, QConjugates σ N k f g
  cusp {N : ℕ} [NeZero N] {k : ℤ} (σ : ℂ ≃+* ℂ) (f : CuspForm (Gamma1 N) k) :
    ∃ g : CuspForm (Gamma1 N) k, QConjugates σ N k f g
  span (N : ℕ) [NeZero N] (k : ℤ) :
    Submodule.span ℂ {f : ModularForm (Gamma1 N) k |
      ∀ n, ∃ r : ℚ, (r : ℂ) = (qExpansion 1 f).coeff n} = ⊤
  span_cusp (N : ℕ) [NeZero N] (k : ℤ) :
    Submodule.span ℂ {f : CuspForm (Gamma1 N) k |
      ∀ n, ∃ r : ℚ, (r : ℂ) = (qExpansion 1 f).coeff n} = ⊤

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic
end
end
end

/- @MOD OAI.NumberTheory.Transcendence.Fields.Core -/
section
section
noncomputable section

universe u v w

open Set Function Cardinal

variable {F : Type*} {E : Type u} [Field F] [Field E] [Algebra F E]
  {K L M N : IntermediateField F E} {x : E} {s t : Set E}
  {E' : Type*} [Field E'] [Algebra F E']

namespace IntermediateField




def adjoinSet (K : IntermediateField F E) (s : Set E) : IntermediateField F E :=
  (adjoin K s).restrictScalars F

section

variable (K s)

theorem adjoinSet_eq : K.adjoinSet s = K ⊔ adjoin F s := by
  rw [adjoinSet, restrictScalars_adjoin, adjoin_union, adjoin_self]

theorem le_adjoinSet : K ≤ K.adjoinSet s := by rw [adjoinSet_eq]; exact le_sup_left

theorem subset_adjoinSet : s ⊆ K.adjoinSet s := subset_adjoin K s

@[simp] theorem adjoinSet_empty : K.adjoinSet ∅ = K := by simp [adjoinSet_eq]

@[simp] theorem adjoinSet_bot : (⊥ : IntermediateField F E).adjoinSet s = adjoin F s := by
  simp [adjoinSet_eq]

@[simp] theorem adjoinSet_coe (L : IntermediateField F E) :
    K.adjoinSet (L : Set E) = K ⊔ L := by simp [adjoinSet_eq]

theorem map_adjoinSet (f : E →ₐ[F] E') :
    (K.adjoinSet s).map f = (K.map f).adjoinSet (f '' s) := by
  rw [adjoinSet_eq, adjoinSet_eq, map_sup, adjoin_map]

end

theorem adjoinSet_le_iff : K.adjoinSet s ≤ L ↔ K ≤ L ∧ s ⊆ L := by
  rw [adjoinSet_eq, sup_le_iff, adjoin_le_iff]

theorem adjoinSet_mono (h : K ≤ L) (hst : s ⊆ t) : K.adjoinSet s ≤ L.adjoinSet t :=
  adjoinSet_le_iff.mpr ⟨h.trans (le_adjoinSet ..), hst.trans (subset_adjoinSet ..)⟩

theorem adjoinSet_union (K : IntermediateField F E) (s t : Set E) :
    K.adjoinSet (s ∪ t) = (K.adjoinSet s).adjoinSet t := by
  simp only [adjoinSet_eq, adjoin_union, sup_assoc]



section

variable {I J : Type*} {a : I → E} {b : J → E}

variable {F' B : Type*} [Field F'] [Field B] [Algebra F' B] (g : E →+* B) (e : F ≃+* F')

theorem ai_of_ringHom (f : F →+* F')
    (he : ∀ x, g (algebraMap F E x) = algebraMap F' B (f x))
    (h : AlgebraicIndependent F' (g ∘ a)) : AlgebraicIndependent F a := by
  let := f.toAlgebra
  let := ((algebraMap F' B).comp f).toAlgebra
  have : IsScalarTower F F' B := .of_algebraMap_eq fun _ => rfl
  let j : E →ₐ[F] B := { g with commutes' := he }
  exact (h.restrictScalars (algebraMap F F').injective).of_comp j

theorem ai_ringHom_iff
    (he : ∀ x, g (algebraMap F E x) = algebraMap F' B (e x)) :
    AlgebraicIndependent F' (g ∘ a) ↔ AlgebraicIndependent F a := by
  refine ⟨ai_of_ringHom g e.toRingHom he, fun h => ?_⟩
  let := (g.comp (algebraMap F E)).toAlgebra
  let j : E →ₐ[F] B := { g with commutes' := fun _ => rfl }
  apply ai_of_ringHom (RingHom.id B) e.symm.toRingHom _ (h.map' j.injective)
  intro x
  change algebraMap F' B x = g (algebraMap F E (e.symm x))
  rw [he, RingEquiv.apply_symm_apply]

theorem isAlgebraic_ringHom_iff
    (he : ∀ x, g (algebraMap F E x) = algebraMap F' B (e x)) :
    IsAlgebraic F' (g x) ↔ IsAlgebraic F x := by
  have h := ai_ringHom_iff (a := fun _ : Unit => x) g e he
  rw [algebraicIndependent_singleton_iff (), algebraicIndependent_singleton_iff ()] at h
  exact not_iff_not.mp h

theorem ai_bot : AlgebraicIndependent (⊥ : IntermediateField F E) a ↔
    AlgebraicIndependent F a :=
  ai_ringHom_iff (RingHom.id E) (botEquiv F E).symm.toRingEquiv (fun _ => rfl)

theorem ai_map_iff (f : E →ₐ[F] E') :
    AlgebraicIndependent (K.map f) (f ∘ a) ↔ AlgebraicIndependent K a :=
  ai_ringHom_iff f.toRingHom (K.equivMap f).toRingEquiv (fun _ => rfl)

end
end IntermediateField
open IntermediateField in
theorem AlgebraicIndependent.mono_base {I : Type*} {a : I → E} (h : AlgebraicIndependent L a) (hKL : K ≤ L) :
    AlgebraicIndependent K a :=
  ai_of_ringHom (RingHom.id E) (IntermediateField.inclusion hKL).toRingHom (fun _ => rfl) h
namespace IntermediateField
section
variable {I J : Type*} {a : I → E} {b : J → E}

theorem ai_sum_comm : AlgebraicIndependent F (Sum.elim a b) ↔
    AlgebraicIndependent F (Sum.elim b a) :=
  algebraicIndependent_equiv' (Equiv.sumComm ..) (by ext (_ | _) <;> rfl)

theorem ai_sum_iff : AlgebraicIndependent F (Sum.elim a b) ↔
    AlgebraicIndependent F a ∧ AlgebraicIndependent (adjoin F (range a)) b := by
  rw [ai_sum_comm, AlgebraicIndependent.sumElim_iff, algebraicIndependent_adjoin_iff]

theorem ai_sum_iff' : AlgebraicIndependent K (Sum.elim a b) ↔
    AlgebraicIndependent K a ∧ AlgebraicIndependent (K.adjoinSet (range a)) b :=
  ai_sum_iff

end




def acl (K : IntermediateField F E) : IntermediateField F E :=
  (algebraicClosure K E).restrictScalars F

theorem mem_acl : x ∈ K.acl ↔ IsAlgebraic K x :=
  mem_algebraicClosure_iff

theorem le_acl (K : IntermediateField F E) : K ≤ K.acl :=
  fun x hx => (algebraicClosure K E).algebraMap_mem ⟨x, hx⟩

theorem acl_mono (h : K ≤ L) : K.acl ≤ L.acl :=
  algebraicClosure.le_restrictScalars K (extendScalars h) E

end IntermediateField
open IntermediateField in
theorem IsAlgebraic.mono_base (hx : IsAlgebraic K x) (h : K ≤ L) : IsAlgebraic L x :=
  mem_acl.mp (acl_mono h (mem_acl.mpr hx))
namespace IntermediateField

theorem ai_acl_iff {ι : Type*} {a : ι → E} :
    AlgebraicIndependent K.acl a ↔ AlgebraicIndependent K a :=
  ⟨fun h => h.mono_base K.le_acl, fun h => h.algebraicClosure⟩

@[simp] theorem acl_acl (K : IntermediateField F E) : K.acl.acl = K.acl := by
  ext x
  rw [mem_acl, mem_acl]
  exact not_iff_not.mp (algebraicIndependent_iff_transcendental.symm.trans <|
    ai_acl_iff.trans algebraicIndependent_iff_transcendental)

theorem acl_le_acl : K.acl ≤ L.acl ↔ K ≤ L.acl :=
  ⟨le_trans K.le_acl, fun h => L.acl_acl ▸ acl_mono h⟩

theorem map_mem_acl (f : E →ₐ[F] E') :
    f x ∈ (K.map f).acl ↔ x ∈ K.acl :=
  mem_acl.trans ((isAlgebraic_ringHom_iff f.toRingHom (K.equivMap f).toRingEquiv
    (fun _ => rfl)).trans mem_acl.symm)

theorem map_acl_le (f : E →ₐ[F] E') (K : IntermediateField F E) :
    K.acl.map f ≤ (K.map f).acl :=
  map_le_iff_le_comap.mpr fun _ h => (map_mem_acl f).mpr h

theorem acl_eq_self (K : IntermediateField F E) [IsAlgClosed K] : K.acl = K := by
  refine le_antisymm ?_ K.le_acl
  rw [acl, eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure K E)]
  rintro _ ⟨x, rfl⟩
  exact x.2

theorem isAlgebraic_iff_mem [IsAlgClosed K] : IsAlgebraic K x ↔ x ∈ K := by
  rw [← mem_acl, acl_eq_self]

instance (K : IntermediateField F E) [IsAlgClosed E] : IsAlgClosed K.acl :=
  show IsAlgClosed (algebraicClosure K E) from IsAlgClosure.isAlgClosed K


theorem isAlgClosed_transfer {A B : Type*} [Field A] [Field B] [IsAlgClosed A] (e : A ≃+* B) :
    IsAlgClosed B := by
  constructor
  intro p
  have := (IsAlgClosed.splits (p.map e.symm.toRingHom)).map e.toRingHom
  simpa [Polynomial.map_map] using this

theorem isAlgClosed_map (f : E →ₐ[F] E') (K : IntermediateField F E) [IsAlgClosed K] :
    IsAlgClosed (K.map f) :=
  isAlgClosed_transfer (K.equivMap f).toRingEquiv

theorem map_acl (f : E →ₐ[F] E') (K : IntermediateField F E) [IsAlgClosed E] :
    K.acl.map f = (K.map f).acl := by
  have := isAlgClosed_map f K.acl
  exact le_antisymm (map_acl_le f K)
    ((acl_mono (map_mono f K.le_acl)).trans_eq (acl_eq_self _))

theorem acl_bot : (⊥ : IntermediateField F E).acl = algebraicClosure F E := by
  ext x
  rw [mem_acl, mem_algebraicClosure_iff]
  exact isAlgebraic_ringHom_iff (RingHom.id E) (botEquiv F E).symm.toRingEquiv (fun _ => rfl)



section
variable {ι : Type*} [Nonempty ι] {A : ι → IntermediateField F E} (hA : Directed (· ≤ ·) A)
include hA

theorem mem_directed_iSup : x ∈ iSup A ↔ ∃ i, x ∈ A i := by
  rw [← SetLike.mem_coe, coe_iSup_of_directed hA, mem_iUnion]
  rfl

theorem exists_of_finite_mem {J : Type*} [Finite J] (a : J → E) (h : ∀ j, a j ∈ iSup A) :
    ∃ i, ∀ j, a j ∈ A i := by
  choose f hf using fun j => (mem_directed_iSup hA).mp (h j)
  obtain ⟨i, hi⟩ := hA.finite_le f
  exact ⟨i, fun j => hi j (hf j)⟩

theorem ai_iSup {J : Type*} {a : J → E} :
    AlgebraicIndependent ↥(iSup A) a ↔ ∀ i, AlgebraicIndependent (A i) a := by
  refine ⟨fun h i => h.mono_base (le_iSup ..), fun h => algebraicIndependent_iff.mpr ?_⟩
  intro p hp
  obtain ⟨i, hi⟩ := exists_of_finite_mem hA (fun x : p.coeffs => x.1.1) (fun x => x.1.2)
  let f := (inclusion (le_iSup A i)).toRingHom
  have hm : p ∈ range (MvPolynomial.map f) :=
    MvPolynomial.mem_range_map_iff_coeffs_subset.mpr fun x hx => ⟨⟨x, hi ⟨x, hx⟩⟩, rfl⟩
  obtain ⟨q, rfl⟩ := hm
  rw [(h i).eq_zero_of_aeval_eq_zero q
    ((MvPolynomial.eval₂_map f a (algebraMap _ E) q).symm.trans hp), map_zero]

theorem mem_acl_iSup : x ∈ (iSup A).acl ↔ ∃ i, x ∈ (A i).acl := by
  rw [← not_iff_not, not_exists]
  simp only [mem_acl, ← Transcendental.eq_def, ← algebraicIndependent_iff_transcendental,
    ai_iSup hA]

end

section

variable {ι : Type*} {a : ι → E}

theorem adjoinSet_finite (K : IntermediateField F E) (a : ι → E) :
    K.adjoinSet (range a) = ⨆ t : Finset ι, K.adjoinSet (a '' t) := by
  let f := fun t : Finset ι => K.adjoinSet (a '' t)
  refine le_antisymm (adjoinSet_le_iff.mpr
    ⟨(le_adjoinSet ..).trans (le_iSup f ∅), ?_⟩)
    (iSup_le fun t => adjoinSet_mono le_rfl (image_subset_range ..))
  rintro _ ⟨i, rfl⟩
  exact le_iSup f {i} (subset_adjoinSet _ _ ⟨i, Finset.mem_singleton_self _, rfl⟩)

theorem mem_acl_adjoinSet_range : x ∈ (K.adjoinSet (range a)).acl ↔
    ∃ t : Finset ι, x ∈ (K.adjoinSet (a '' t)).acl := by
  rw [adjoinSet_finite]
  exact mem_acl_iSup (Monotone.directed_le fun _ _ h =>
    adjoinSet_mono le_rfl (image_mono h))

end


open AlgebraicIndependent


def relDegree (K L : IntermediateField F E) : Cardinal.{u} :=
  Algebra.trdeg K (adjoin K (L : Set E))

variable {I : Type u} {a : I → E}

theorem matroid_indep : (matroid F E).Indep s ↔ AlgebraicIndependent F ((↑) : s → E) :=
  matroid_indep_iff

theorem matroid_closure : (matroid F E).closure s = ((adjoin F s).acl : Set E) := by
  ext
  rw [matroid_closure_eq, SetLike.mem_coe, Subalgebra.mem_algebraicClosure,
    SetLike.mem_coe, mem_acl, isAlgebraic_adjoin_iff]

theorem matroid_closure' :
    (matroid K E).closure s = ((K.adjoinSet s).acl : Set E) :=
  matroid_closure

theorem mk_le_cRk (h : AlgebraicIndependent F a) (hs : ∀ i, a i ∈ s) :
    Cardinal.mk I ≤ (matroid F E).cRk s := by
  rw [mk_congr (Equiv.ofInjective a h.injective)]
  exact (matroid_indep.mpr h.coe_range).cardinalMk_le_cRk_of_subset
    (range_subset_iff.mpr hs)

theorem trdeg_eq_cRk (K : IntermediateField F E) :
    Algebra.trdeg F K = (matroid F E).cRk K := by
  apply le_antisymm
  · obtain ⟨s, hs⟩ := exists_isTranscendenceBasis F K
    rw [← hs.cardinalMk_eq_trdeg]
    exact mk_le_cRk (hs.1.map' K.val.injective) fun i => i.1.2
  · apply Matroid.cRk_le_iff.mpr
    intro s hs
    let a : s → K := fun x => ⟨x, hs.subset x.2⟩
    exact (of_comp (x := a) K.val (matroid_indep.mp hs.indep)).cardinalMk_le_trdeg

theorem trdeg_adjoin_eq_cRk (F : Type*) [Field F] [Algebra F E] (s : Set E) :
    Algebra.trdeg F (adjoin F s) = (matroid F E).cRk s := by
  rw [trdeg_eq_cRk]
  refine le_antisymm ?_ ((matroid F E).cRk_mono (subset_adjoin F s))
  rw [← Matroid.cRk_closure _ s, matroid_closure]
  exact (matroid F E).cRk_mono (le_acl _)

theorem relDegree_eq_cRk (K L : IntermediateField F E) :
    K.relDegree L = (matroid K E).cRk L := by
  rw [relDegree, trdeg_adjoin_eq_cRk]

theorem relDegree_le (h : L ≤ (K ⊔ M).acl) : K.relDegree L ≤ K.relDegree M := by
  rw [relDegree_eq_cRk, relDegree_eq_cRk, ← Matroid.cRk_closure _ (M : Set E),
    matroid_closure', adjoinSet_coe]
  exact (matroid K E).cRk_mono h

theorem relDegree_mono (h : L ≤ M) : K.relDegree L ≤ K.relDegree M :=
  relDegree_le (h.trans (le_sup_right.trans (le_acl _)))

@[simp] theorem relDegree_sup (K L : IntermediateField F E) :
    K.relDegree (K ⊔ L) = K.relDegree L :=
  le_antisymm (relDegree_le (le_acl _)) (relDegree_mono le_sup_right)

@[simp] theorem relDegree_acl (K L : IntermediateField F E) :
    K.relDegree L.acl = K.relDegree L :=
  le_antisymm (relDegree_le (acl_mono le_sup_right)) (relDegree_mono L.le_acl)

theorem relDegree_adjoinSet (K : IntermediateField F E) (s : Set E) :
    K.relDegree (K.adjoinSet s) = Algebra.trdeg K (adjoin K s) := by
  rw [relDegree_eq_cRk, trdeg_eq_cRk]; rfl

theorem relDegree_top (K : IntermediateField F E) :
    K.relDegree ⊤ = Algebra.trdeg K E := by
  rw [relDegree_eq_cRk, ← matroid_cRank_eq, ← Matroid.cRk_ground,
    matroid_e, coe_top]

theorem relDegree_anti (h : K ≤ L.acl) : L.relDegree M ≤ K.relDegree M := by
  rw [relDegree_eq_cRk, relDegree_eq_cRk]
  exact Matroid.cRk_le_iff.mpr fun _ hs =>
    mk_le_cRk ((ai_acl_iff.mpr (matroid_indep.mp hs.indep)).mono_base h)
      (fun i => hs.subset i.2)

@[simp] theorem acl_relDegree (K L : IntermediateField F E) :
    K.acl.relDegree L = K.relDegree L :=
  le_antisymm (relDegree_anti (K.le_acl.trans (le_acl _))) (relDegree_anti le_rfl)

theorem relDegree_eq_zero : K.relDegree L = 0 ↔ L ≤ K.acl := by
  rw [relDegree, trdeg_eq_zero_iff, isAlgebraic_adjoin_iff_isAlgebraic]
  simp only [← mem_acl]
  exact forall₂_congr fun _ _ => .rfl

@[simp] theorem relDegree_self (K : IntermediateField F E) : K.relDegree K = 0 :=
  relDegree_eq_zero.mpr K.le_acl

theorem bot_relDegree (L : IntermediateField F E) :
    relDegree ⊥ L = Algebra.trdeg F L := by
  rw [relDegree_eq_cRk, trdeg_eq_cRk]
  exact le_antisymm
    (Matroid.cRk_le_iff.mpr fun _ hs =>
      mk_le_cRk (ai_bot.mp (matroid_indep.mp hs.indep)) (fun i => hs.subset i.2))
    (Matroid.cRk_le_iff.mpr fun _ hs =>
      mk_le_cRk (ai_bot.mpr (matroid_indep.mp hs.indep)) (fun i => hs.subset i.2))

theorem relDegree_of_le (h : K ≤ L) :
    K.relDegree L = Algebra.trdeg K (extendScalars h) := by
  rw [relDegree_eq_cRk, trdeg_eq_cRk, coe_extendScalars]

set_option synthInstance.maxHeartbeats 80000 in
private theorem tower_aux (h : K ≤ L) :
    Algebra.trdeg F K + K.relDegree L = Algebra.trdeg F L := by
  rw [relDegree_of_le h, trdeg_add_eq]
  rfl

theorem relDegree_tower (h : K ≤ L) (h' : L ≤ M) :
    K.relDegree L + L.relDegree M = K.relDegree M := by
  rw [relDegree_of_le h, relDegree_of_le (h.trans h')]
  have hr : (extendScalars h).relDegree (extendScalars (h.trans h')) = L.relDegree M := by
    rw [relDegree_eq_cRk, relDegree_eq_cRk, coe_extendScalars]
    rfl
  rw [← hr]
  exact tower_aux (show extendScalars h ≤ extendScalars (h.trans h') from h')

theorem relDegree_add (K L M : IntermediateField F E) :
    K.relDegree L + (K ⊔ L).relDegree M = K.relDegree (L ⊔ M) := by
  have := relDegree_tower (show K ≤ K ⊔ L from le_sup_left)
    (show K ⊔ L ≤ K ⊔ L ⊔ M from le_sup_left)
  rwa [relDegree_sup, relDegree_sup, sup_assoc, relDegree_sup] at this

theorem relDegree_triangle (K L M : IntermediateField F E) :
    K.relDegree (L ⊔ M) ≤ K.relDegree L + L.relDegree M := by
  rw [← relDegree_add]
  exact add_le_add le_rfl (relDegree_anti (le_sup_right.trans (le_acl _)))

theorem relDegree_sup_le (K L M : IntermediateField F E) :
    K.relDegree (L ⊔ M) ≤ K.relDegree L + K.relDegree M := by
  rw [← relDegree_add]
  exact add_le_add le_rfl (relDegree_anti (le_sup_left.trans (le_acl _)))

theorem le_acl_of_relDegree_le (h : K.relDegree (L ⊔ M) ≤ K.relDegree L)
    (fin : K.relDegree L < ℵ₀) : M ≤ (K ⊔ L).acl := by
  rw [← relDegree_add] at h
  rw [← relDegree_eq_zero]
  refine nonpos_iff_eq_zero.mp ((add_le_add_iff_of_lt_aleph0 fin).mp ?_)
  rwa [zero_add, add_comm]



theorem exists_ai_of_le_cRk (h : #I ≤ (matroid F E).cRk s) :
    ∃ a : I → E, AlgebraicIndependent F a ∧ ∀ i, a i ∈ s := by
  obtain ⟨t, ht⟩ := (matroid F E).exists_isBasis s
  rw [← ht.cardinalMk_eq_cRk] at h
  obtain ⟨f⟩ := h
  exact ⟨_, (matroid_indep.mp ht.indep).comp f f.injective, fun i => ht.subset (f i).2⟩

theorem trdeg_adjoin_le (F : Type*) [Field F] [Algebra F E] (a : I → E) :
    Algebra.trdeg F (adjoin F (range a)) ≤ #I := by
  rw [trdeg_adjoin_eq_cRk]
  exact ((matroid F E).cRk_le_cardinalMk _).trans mk_range_le

theorem trdeg_adjoin_of_ai (h : AlgebraicIndependent F a) :
    Algebra.trdeg F (adjoin F (range a)) = #I :=
  le_antisymm (trdeg_adjoin_le ..) (by
    rw [trdeg_adjoin_eq_cRk]; exact mk_le_cRk h (mem_range_self))

theorem ai_of_le_trdeg [Finite I] (h : #I ≤ Algebra.trdeg F (adjoin F (range a))) :
    AlgebraicIndependent F a := by
  rw [trdeg_adjoin_eq_cRk] at h
  obtain ⟨b, hb, hb'⟩ := exists_ai_of_le_cRk h
  choose f hf using hb'
  have he : a ∘ f = b := funext hf
  subst b
  have hi := hb.injective.of_comp
  exact (algebraicIndependent_equiv
    (Equiv.ofBijective f ⟨hi, Finite.surjective_of_injective hi⟩)).mp hb

theorem le_relDegree_iff :
    Cardinal.mk I ≤ K.relDegree L ↔ ∃ a : I → E, AlgebraicIndependent K a ∧ ∀ i, a i ∈ L := by
  rw [relDegree_eq_cRk]
  exact ⟨exists_ai_of_le_cRk, fun ⟨_, h, hm⟩ => mk_le_cRk h hm⟩

theorem relDegree_adjoinSet_le (K : IntermediateField F E) (a : I → E) :
    K.relDegree (K.adjoinSet (range a)) ≤ #I := by
  rw [relDegree_adjoinSet]
  exact trdeg_adjoin_le ..

theorem relDegree_adjoinSet_of_ai (h : AlgebraicIndependent K a) :
    K.relDegree (K.adjoinSet (range a)) = #I := by
  rw [relDegree_adjoinSet]
  exact trdeg_adjoin_of_ai h

theorem ai_of_le_relDegree [Finite I] (h : #I ≤ K.relDegree (K.adjoinSet (range a))) :
    AlgebraicIndependent K a := by
  rw [relDegree_adjoinSet] at h
  exact ai_of_le_trdeg h

theorem mk_le_relDegree (ha : AlgebraicIndependent K a)
    (hr : ∀ i, a i ∈ (K ⊔ L).acl) : #I ≤ K.relDegree L := by
  rw [← relDegree_sup, ← relDegree_acl]
  exact le_relDegree_iff.mpr ⟨a, ha, hr⟩

theorem relDegree_le_mk (h : L ≤ (K.adjoinSet (range a)).acl) : K.relDegree L ≤ #I :=
  (relDegree_mono h).trans (by rw [relDegree_acl]; exact relDegree_adjoinSet_le ..)

theorem relDegree_of_basis (ha : AlgebraicIndependent K a)
    (hr : ∀ i, a i ∈ (K ⊔ L).acl)
    (hs : L ≤ (K.adjoinSet (range a)).acl) : K.relDegree L = #I :=
  le_antisymm (relDegree_le_mk hs) (mk_le_relDegree ha hr)

theorem exists_basis_subset (F : Type*) [Field F] [Algebra F E] (s : Set E) :
    ∃ t ⊆ s, AlgebraicIndependent F ((↑) : t → E) ∧ s ⊆ (adjoin F t).acl := by
  obtain ⟨t, h⟩ := (matroid F E).exists_isBasis s
  refine ⟨t, h.subset, matroid_indep.mp h.indep, ?_⟩
  rw [← matroid_closure]
  exact h.subset_closure

theorem exists_basis_subset' (K : IntermediateField F E) (s : Set E) :
    ∃ t ⊆ s, AlgebraicIndependent K ((↑) : t → E) ∧ s ⊆ (K.adjoinSet t).acl :=
  exists_basis_subset K s

theorem exists_rel_basis (K L : IntermediateField F E) :
    ∃ (I : Type u) (a : I → E), AlgebraicIndependent K a ∧ (∀ i, a i ∈ L) ∧
      L ≤ (K.adjoinSet (range a)).acl ∧ K.relDegree L = #I := by
  obtain ⟨t, ht, hi, hs⟩ := exists_basis_subset' K L
  have he : L ≤ (K.adjoinSet (range ((↑) : t → E))).acl := by rw [Subtype.range_coe]; exact hs
  exact ⟨t, _, hi, fun x => ht x.2, he, relDegree_of_basis hi
    (fun x => (show L ≤ (K ⊔ L).acl from le_sup_right.trans (le_acl _)) (ht x.2)) he⟩

theorem tb_iff {J : Type*} {b : J → E} :
    IsTranscendenceBasis F b ↔ AlgebraicIndependent F b ∧ (adjoin F (range b)).acl = ⊤ := by
  rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic,
    ← isAlgebraic_adjoin_iff_top]
  refine and_congr_right fun _ => ?_
  rw [eq_top_iff]
  exact ⟨fun h x _ => mem_acl.mpr (h.1 x), fun h => ⟨fun _ => mem_acl.mp (h trivial)⟩⟩

theorem exists_tb_sum {J : Type*} {b : J → E} (h : AlgebraicIndependent F b) :
    ∃ s : Set E, IsTranscendenceBasis F (Sum.elim b ((↑) : s → E)) := by
  obtain ⟨s, _, hi, hs⟩ := exists_basis_subset' (adjoin F (range b)) univ
  refine ⟨s, tb_iff.mpr ⟨ai_sum_iff.mpr ⟨h, hi⟩, ?_⟩⟩
  rw [Set.Sum.elim_range, Subtype.range_coe, adjoin_union, ← adjoinSet_eq]
  exact top_unique hs

theorem relDegree_map {B : Type u} [Field B] [Algebra F B]
    (f : E →ₐ[F] B) (K L : IntermediateField F E) :
    (K.map f).relDegree (L.map f) = K.relDegree L := by
  obtain ⟨I, a, ha,hm,hs,hr⟩ := exists_rel_basis K L
  rw [hr]
  apply relDegree_of_basis ((ai_map_iff f).mpr ha)
  · intro i
    apply le_acl
    exact (show L.map f ≤ _ from le_sup_right) ⟨a i, hm i, rfl⟩
  rw [range_comp, ← map_adjoinSet]
  exact (map_mono f hs).trans (map_acl_le ..)



end IntermediateField
section
open IntermediateField
theorem AlgebraicIndependent.replace_finite {I : Type u} {a : I → E} [Finite I] {b : I → E}
    (ha : AlgebraicIndependent F a)
    (h : ∀ i, IsAlgebraic (adjoin F (range b)) (a i)) :
    AlgebraicIndependent F b := by
  apply ai_of_le_trdeg
  rw [← bot_relDegree]
  apply mk_le_relDegree (ai_bot.mpr ha)
  rw [bot_sup_eq]
  exact fun i => mem_acl.mpr (h i)


theorem AlgebraicIndependent.replace_blocks {I : Type u} {a : I → E} {b : I → E}
    (ha : AlgebraicIndependent F a)
    (h : ∀ s : Set I, s.Finite → ∃ t, s ⊆ t ∧ t.Finite ∧
      ∀ i ∈ t, IsAlgebraic (adjoin F (b '' t)) (a i)) :
    AlgebraicIndependent F b := by
  refine algebraicIndependent_of_finite_type fun s hs => ?_
  obtain ⟨t, ht, hf, hm⟩ := h s hs
  have := hf.to_subtype
  have hb : AlgebraicIndependent F (fun i : t => b i) :=
    (ha.comp ((↑) : t → I) Subtype.val_injective).replace_finite (by
      rw [← image_eq_range]; exact fun i => hm i i.2)
  exact hb.comp (Set.inclusion ht) (Set.inclusion_injective ht)

theorem AlgebraicIndependent.replace_singletons {I : Type u} {a : I → E} {b : I → E}
    (ha : AlgebraicIndependent F a)
    (h : ∀ i, IsAlgebraic F⟮b i⟯ (a i)) :
    AlgebraicIndependent F b :=
  ha.replace_blocks fun s hs => ⟨s, subset_rfl, hs, fun i hi =>
    (h i).mono_base (adjoin.mono _ _ _ (singleton_subset_iff.mpr (mem_image_of_mem _ hi)))⟩
end
end
end
end

