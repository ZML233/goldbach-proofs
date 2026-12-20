import Conjectures.PaperProblems.PlanarHotspotsExclusive.Geometry
import Conjectures.PaperProblems.PlanarHotspotsExclusive.Tests

/- SPDX-License-Identifier: Apache-2.0
A Poincaré inequality for global smooth functions on a bounded convex domain.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped ContDiff
namespace PlanarHotspotsExclusiveProof.Domain

variable (D : Domain)

lemma pair_variance {f : ℂ → ℝ} (hf : Continuous f) (hm : (∫ x in D.U, f x) = 0) :
    volume.real D.U * (∫ x in D.U, (f x)^2) ≤
      ∫ p : ℂ × ℂ, (f p.2 - f p.1)^2 ∂D.m.prod D.m := by
  let := D.fin
  have hi : Integrable (fun p : ℂ × ℂ => (f p.2 - f p.1)^2) (D.m.prod D.m) :=
    D.prod_int (by fun_prop)
  have hfi : Integrable f D.m := D.int hf.continuousOn
  have hf2 : Integrable (fun x => (f x) ^ 2) D.m := D.int (by fun_prop)
  rw [← integral_const_mul, integral_prod _ hi]
  apply integral_mono (hf2.const_mul _) hi.integral_prod_left
  intro x
  have h : (∫ y in D.U, (f x)^2 - 2*f x*f y) = volume.real D.U * (f x)^2 := by
    rw [integral_sub (integrable_const _) (hfi.const_mul _),integral_const_mul,hm,
      setIntegral_const,smul_eq_mul,mul_zero,sub_zero]
  change volume.real D.U * (f x)^2 ≤ ∫ y in D.U, (f y - f x)^2
  rw [← h]
  have hxi : Integrable (fun y => (f y - f x)^2) D.m := D.int (((hf.sub continuous_const).pow 2).continuousOn)
  apply integral_mono ((integrable_const _).sub (hfi.const_mul _)) hxi
  intro y
  change (f x)^2 - 2*f x*f y ≤ (f y - f x)^2
  nlinarith [sq_nonneg (f y)]

lemma pair_chord_bound {g : ℂ → ℝ} (hg : Continuous g) (hn : ∀ z, 0 ≤ g z) :
    (∫ p : ℂ × ℂ, (∫ t in Icc (0:ℝ) 1, g (chord p.1 p.2 t)) ∂D.m.prod D.m) ≤
      volume.real D.U * (4 * ∫ z in D.U, g z) := by
  let := D.fin
  let J := Icc (0:ℝ) 1
  let C := volume.real D.U * (4 * ∫ z in D.U, g z)
  have hi : Integrable (Function.uncurry (fun p : ℂ × ℂ => fun t => g (chord p.1 p.2 t)))
      ((D.m.prod D.m).prod (volume.restrict J)) :=
    D.triple_int (hg.comp (by unfold chord; fun_prop))
  have hJ : (∫ _t in J, C) = C := by simp [J,Measure.real]
  rw [integral_integral_swap hi]
  refine le_trans ?_ hJ.le
  exact setIntegral_mono_on hi.integral_prod_right (integrable_const C) measurableSet_Icc
    (fun t ht => D.chords_int ht hg hn)

def pc : ℝ := (diam D.U + 1) ^ 2 * 4

lemma pc_pos : 0 < D.pc := by
  unfold pc
  have h := diam_nonneg (s := D.U)
  positivity

lemma poincare {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (hm : (∫ x in D.U, f x) = 0) :
    (∫ x in D.U, (f x)^2) ≤ D.pc * ∫ x in D.U, ‖gradient f x‖ ^ 2 := by
  let g := fun x => ‖gradient f x‖ ^ 2
  let K := diam D.U + 1
  have hg : Continuous g := (continuous_grad hf).norm.pow 2
  have hi : Integrable (Function.uncurry (fun p : ℂ × ℂ => fun t => g (chord p.1 p.2 t)))
      ((D.m.prod D.m).prod (volume.restrict (Icc (0:ℝ) 1))) :=
    D.triple_int (hg.comp (by unfold chord; fun_prop))
  have h : (∫ p : ℂ × ℂ, (f p.2 - f p.1)^2 ∂D.m.prod D.m) ≤
      K ^ 2 * ∫ p : ℂ × ℂ, (∫ t in Icc (0:ℝ) 1, g (chord p.1 p.2 t)) ∂D.m.prod D.m := by
    rw [← integral_const_mul]
    apply integral_mono_ae (D.prod_int (by have := hf.continuous; fun_prop))
      (hi.integral_prod_left.const_mul _)
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (D.ms.prod D.ms)] with p hp
    exact chord_sq hf _ _ ((dist_le_diam_of_mem D.bd hp.2 hp.1).trans (le_add_of_nonneg_right zero_le_one))
  have hbound := mul_le_mul_of_nonneg_left (D.pair_chord_bound hg (fun _ => sq_nonneg _)) (sq_nonneg K)
  apply le_of_mul_le_mul_left _ D.area_pos
  exact ((D.pair_variance hf.continuous hm).trans (h.trans hbound)).trans (by
    unfold pc
    dsimp only [K,g]
    exact le_of_eq (by ring))

end PlanarHotspotsExclusiveProof.Domain
end

/- SPDX-License-Identifier: Apache-2.0
The scalar variational value defined using globally smooth tests.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff Topology
namespace PlanarHotspotsExclusiveProof

def lin (k : ℂ) (x : ℂ) := inner ℝ k x

lemma lin_sm (k : ℂ) : ContDiff ℝ ∞ (lin k) := (innerSL ℝ k).contDiff

lemma grad_lin (k x : ℂ) : gradient (lin k) x = k := by
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left]
  change fderiv ℝ (innerSL ℝ k) x v = _
  rw [(innerSL ℝ k).hasFDerivAt.fderiv,innerSL_apply_apply]

lemma grad_add_mul {u v : ℂ → ℝ} {x : ℂ} (hu : DifferentiableAt ℝ u x)
    (hv : DifferentiableAt ℝ v x) (t : ℝ) :
    gradient (fun y => u y + t * v y) x = gradient u x + t • gradient v x := by
  change gradient (fun y => u y + (t • v) y) x = _
  unfold gradient
  rw [fderiv_fun_add hu (hv.const_smul t), fderiv_const_smul hv, map_add,
    map_smul]

lemma mass_pos {f : ℂ → ℝ} {m : Measure ℂ} (hf : MemLp f 2 m) (hn : ¬ f =ᵐ[m] 0) :
    0 < ∫ x, f x ^ 2 ∂m := by
  refine lt_of_le_of_ne (integral_nonneg (fun _ => sq_nonneg _)) ?_
  intro he
  have hz := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (f x))
    hf.integrable_sq).mp he.symm
  apply hn
  filter_upwards [hz] with x hx
  exact eq_zero_of_pow_eq_zero hx

namespace Domain
variable (D : Domain)

def avg (f : ℂ → ℝ) := (∫ x in D.U, f x) / volume.real D.U

def center (f : ℂ → ℝ) (x : ℂ) := f x - D.avg f

lemma center_grad (f : ℂ → ℝ) (x : ℂ) : gradient (D.center f) x = gradient f x := by
  unfold gradient center
  rw [fderiv_sub_const]

lemma center_sm {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (D.center f) := hf.sub contDiff_const

lemma center_mean {f : ℂ → ℝ} (hf : Continuous f) : (∫ x in D.U, D.center f x) = 0 := by
  let := D.fin
  unfold center
  rw [integral_sub (D.int hf.continuousOn) (integrable_const _),integral_const,
    measureReal_restrict_apply_univ,smul_eq_mul]
  unfold avg
  rw [mul_div_cancel₀ _ D.area_pos.ne',sub_self]

lemma center_lin_ne {k : ℂ} (hk : k ≠ 0) : ¬ D.center (lin k) =ᵐ[D.m] 0 := by
  intro he
  have hh := Measure.eqOn_open_of_ae_eq he D.op
    (D.center_sm (lin_sm k)).continuous.continuousOn continuousOn_const
  have heq : D.center (lin k) =ᶠ[𝓝 D.p] Function.const ℂ (0:ℝ) :=
    Filter.mem_of_superset (D.nhds D.mem) fun _ hx => hh hx
  have h := heq.gradient_eq
  rw [D.center_grad,grad_lin,gradient_const] at h
  exact hk h

def values : Set ℝ :=
  {q | ∃ f : ℂ → ℝ, ContDiff ℝ ∞ f ∧ (∫ x in D.U, f x) = 0 ∧ ¬ f =ᵐ[D.m] 0 ∧
    q = (∫ x in D.U, ‖gradient f x‖^2) / (∫ x in D.U, (f x)^2)}

def mu := sInf D.values

lemma values_ne : D.values.Nonempty :=
  ⟨_,D.center (lin 1),D.center_sm (lin_sm 1),D.center_mean (lin_sm 1).continuous,
    D.center_lin_ne one_ne_zero,rfl⟩

lemma lower : 1/D.pc ∈ lowerBounds D.values := by
  rintro q ⟨f,hf,hm,hn,rfl⟩
  have hp := mass_pos (D.lp hf.continuous.continuousOn) hn
  rw [le_div_iff₀ hp,div_mul_eq_mul_div,one_mul,div_le_iff₀ D.pc_pos,mul_comm]
  exact D.poincare hf hm

lemma mu_pos : 0 < D.mu :=
  lt_of_lt_of_le (div_pos one_pos D.pc_pos) (le_csInf D.values_ne (fun _ h => D.lower h))

lemma rayleigh {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (hm : (∫ x in D.U, f x) = 0) :
    D.mu * (∫ x in D.U, (f x)^2) ≤ ∫ x in D.U, ‖gradient f x‖ ^ 2 := by
  by_cases hz : f =ᵐ[D.m] 0
  · have he : (∫ x in D.U, (f x)^2) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hz] with x hx using by simp [hx]
    rw [he,mul_zero]
    exact integral_nonneg (fun _ => sq_nonneg _)
  · apply (le_div_iff₀ (mass_pos (D.lp hf.continuous.continuousOn) hz)).mp
    exact csInf_le ⟨_,D.lower⟩ ⟨f,hf,hm,hz,rfl⟩

end Domain
end PlanarHotspotsExclusiveProof
end

/- SPDX-License-Identifier: Apache-2.0
Quadratic variations in the global smooth test space.
Adapted from OpenAI, OAI-369, Variational.lean, at
d8a83e95f2784780115951f4e26343f0de305676. See LICENSE and NOTICE.
-/
noncomputable section
open MeasureTheory Filter
open scoped ContDiff
namespace PlanarHotspotsExclusiveProof
lemma integrable_inner_of_memLp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure ℂ} {f g : ℂ → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => inner ℝ (f x) (g x)) μ := by
  exact (hf.norm.integrable_mul hg.norm).mono' (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x => norm_inner_le_norm _ _)

lemma integral_norm_add_smul_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure ℂ} {f g : ℂ → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (t : ℝ) :
    (∫ x, ‖f x + t • g x‖ ^ 2 ∂μ) = (∫ x, ‖f x‖ ^ 2 ∂μ) +
      2 * t * (∫ x, inner ℝ (f x) (g x) ∂μ) + t ^ 2 * (∫ x, ‖g x‖ ^ 2 ∂μ) := by
  have hf2 : Integrable (fun x => ‖f x‖ ^ 2) μ := hf.integrable_norm_pow (by norm_num)
  have hg2 : Integrable (fun x => ‖g x‖ ^ 2) μ := hg.integrable_norm_pow (by norm_num)
  have hfg := integrable_inner_of_memLp hf hg
  calc
    _ = ∫ x, ‖f x‖ ^ 2 + 2 * t * inner ℝ (f x) (g x) + t ^ 2 * ‖g x‖ ^ 2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with x
      simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_comm (g x) (f x)]
      ring
    _ = _ := by
      have hi12 : Integrable (fun x => ‖f x‖ ^ 2 + 2 * t * inner ℝ (f x) (g x)) μ :=
        hf2.add (hfg.const_mul (2 * t))
      rw [integral_add hi12 (hg2.const_mul (t ^ 2)),
        integral_add hf2 (hfg.const_mul (2 * t)), integral_const_mul, integral_const_mul]

lemma integral_sq_add_mul {μ : Measure ℂ} {v w : ℂ → ℝ}
    (hv : MemLp v 2 μ) (hw : MemLp w 2 μ) (t : ℝ) :
    (∫ x, (v x + t * w x) ^ 2 ∂μ) = (∫ x, (v x) ^ 2 ∂μ) +
      2 * t * (∫ x, v x * w x ∂μ) + t ^ 2 * (∫ x, (w x) ^ 2 ∂μ) := by
  simpa only [smul_eq_mul, Real.norm_eq_abs, sq_abs, RCLike.inner_apply, starRingEnd_apply, star_trivial, mul_comm] using
    integral_norm_add_smul_sq hv hw t


namespace Domain
variable (D : Domain)

lemma var_mean {u v : ℂ → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hmu : (∫ x in D.U, u x) = 0) (hmv : (∫ x in D.U, v x) = 0)
    (he : D.mu * (∫ x in D.U, (u x)^2) = ∫ x in D.U, ‖gradient u x‖ ^ 2) :
    (∫ x in D.U, inner ℝ (gradient u x) (gradient v x)) =
      D.mu * (∫ x in D.U, u x * v x) := by
  have hui := D.int hu.continuous.continuousOn
  have hvi := D.int hv.continuous.continuousOn
  have hvar (t : ℝ) := D.rayleigh (hu.add (contDiff_const.mul hv) :
      ContDiff ℝ ∞ (fun x => u x + t * v x)) (by
    rw [integral_add hui (hvi.const_mul t), integral_const_mul, hmu, hmv]
    ring)
  have hpoly : ∀ t : ℝ, 0 ≤
      ((∫ x in D.U, ‖gradient v x‖ ^ 2) - D.mu * (∫ x in D.U, (v x) ^ 2)) * (t * t) +
      (2 * ((∫ x in D.U, inner ℝ (gradient u x) (gradient v x)) -
        D.mu * (∫ x in D.U, u x * v x))) * t + 0 := by
    intro t
    have ht := hvar t
    have hg (x : ℂ) := grad_add_mul (hu.differentiable (by simp) x)
      (hv.differentiable (by simp) x) t
    simp only [hg] at ht
    rw [integral_norm_add_smul_sq (D.lp (continuous_grad hu).continuousOn)
      (D.lp (continuous_grad hv).continuousOn) t, integral_sq_add_mul
      (D.lp hu.continuous.continuousOn) (D.lp hv.continuous.continuousOn) t, ← he] at ht
    nlinarith
  have hd := discrim_le_zero hpoly
  simp only [discrim, mul_zero, sub_zero] at hd
  nlinarith [sq_nonneg ((∫ x in D.U, inner ℝ (gradient u x) (gradient v x)) -
    D.mu * (∫ x in D.U, u x * v x))]

lemma variation {u v : ℂ → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hmu : (∫ x in D.U, u x) = 0)
    (he : D.mu * (∫ x in D.U, (u x)^2) = ∫ x in D.U, ‖gradient u x‖ ^ 2) :
    (∫ x in D.U, inner ℝ (gradient u x) (gradient v x)) =
      D.mu * (∫ x in D.U, u x * v x) := by
  have hh := D.var_mean hu (D.center_sm hv) hmu (D.center_mean hv.continuous) he
  have hui := D.int hu.continuous.continuousOn
  have huv : Integrable (fun x => u x * v x) D.m :=
    D.int (hu.continuous.mul hv.continuous).continuousOn
  have hi : (∫ x in D.U, u x * D.center v x) = (∫ x in D.U, u x * v x) := by
    simp only [center,mul_sub]
    rw [integral_sub huv (hui.mul_const _),integral_mul_const,hmu,zero_mul,sub_zero]
  simpa only [hi,D.center_grad] using hh

end Domain
end PlanarHotspotsExclusiveProof
end

/- SPDX-License-Identifier: Apache-2.0
Comparison with the Dirichlet Rayleigh quotient by plane waves.
Adapted from OpenAI, OAI-369, Variational.lean, at
d8a83e95f2784780115951f4e26343f0de305676. See LICENSE and NOTICE.
-/
noncomputable section
open MeasureTheory Filter
open scoped ContDiff
namespace PlanarHotspotsExclusiveProof

def cosine (k : ℂ) (x : ℂ) : ℝ := Real.cos (inner ℝ k x)
def sine (k : ℂ) (x : ℂ) : ℝ := Real.sin (inner ℝ k x)

lemma cosine_smooth (k : ℂ) : ContDiff ℝ ∞ (cosine k) :=
  (innerSL ℝ k).contDiff.cos
lemma sine_smooth (k : ℂ) : ContDiff ℝ ∞ (sine k) :=
  (innerSL ℝ k).contDiff.sin

lemma fderiv_cosine (k x : ℂ) :
    fderiv ℝ (cosine k) x = (-sine k x) • innerSL ℝ k := by
  exact ((innerSL ℝ k).hasFDerivAt.cos).fderiv
lemma fderiv_sine (k x : ℂ) :
    fderiv ℝ (sine k) x = cosine k x • innerSL ℝ k := by
  exact ((innerSL ℝ k).hasFDerivAt.sin).fderiv

lemma gradient_cosine (k x : ℂ) : gradient (cosine k) x = (-sine k x) • k := by
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left,real_inner_smul_left,fderiv_cosine]
  rfl
lemma gradient_sine (k x : ℂ) : gradient (sine k) x = cosine k x • k := by
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left,real_inner_smul_left,fderiv_sine]
  rfl


namespace Domain
variable (D : Domain)

lemma pair_cos {g : ℂ → ℝ} (hg : Test D.U g) (k : ℂ) :
    (∫ x in D.U, inner ℝ (gradient (cosine k) x) (gradient g x)) =
      ‖k‖^2 * (∫ x in D.U, cosine k x * g x) := by
  simp only [gradient_cosine,real_inner_smul_left,
    real_inner_comm (gradient g _) k,inner_gradient_left,neg_mul,integral_neg]
  rw [hg.ibp D.op (sine_smooth k).contDiffOn k,neg_neg,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [fderiv_sine,smul_apply,smul_eq_mul,innerSL_apply_apply,
    real_inner_self_eq_norm_sq]
  ring

lemma pair_sin {g : ℂ → ℝ} (hg : Test D.U g) (k : ℂ) :
    (∫ x in D.U, inner ℝ (gradient (sine k) x) (gradient g x)) =
      ‖k‖^2 * (∫ x in D.U, sine k x * g x) := by
  simp only [gradient_sine,real_inner_smul_left,
    real_inner_comm (gradient g _) k,inner_gradient_left]
  rw [hg.ibp D.op (cosine_smooth k).contDiffOn k,← integral_neg,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [fderiv_cosine,smul_apply,smul_eq_mul,innerSL_apply_apply,
    real_inner_self_eq_norm_sq]
  ring

lemma waves_eq (k : ℂ) :
    (∫ x in D.U, ‖gradient (cosine k) x‖ ^ 2) + (∫ x in D.U, ‖gradient (sine k) x‖ ^ 2) =
    ‖k‖ ^ 2 * (∫ x in D.U, cosine k x ^ 2) + ‖k‖ ^ 2 * (∫ x in D.U, sine k x ^ 2) := by
  have hi {f : ℂ → ℝ} (h : ContDiff ℝ ∞ f) : Integrable (fun x => ‖gradient f x‖ ^ 2) D.m :=
    D.int (((continuous_grad h).norm.pow 2).continuousOn)
  have hj {f : ℂ → ℝ} (h : ContDiff ℝ ∞ f) : Integrable (fun x => f x ^ 2) D.m :=
    D.int ((h.continuous.pow 2).continuousOn)
  rw [← integral_add (hi (cosine_smooth k)) (hi (sine_smooth k)),← mul_add,
    ← integral_add (hj (cosine_smooth k)) (hj (sine_smooth k)),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [gradient_cosine,gradient_sine,norm_smul,norm_neg,Real.norm_eq_abs,mul_pow,sq_abs]
  ring

lemma wave_bound {g f : ℂ → ℝ} {l : ℝ} (hg : ContDiff ℝ ∞ g) (hf : ContDiff ℝ ∞ f)
    (hl : l < D.mu) (hm : (∫ x in D.U, g x) ≠ 0)
    (hg' : (∫ x in D.U, ‖gradient g x‖ ^ 2) < l * (∫ x in D.U, (g x)^2))
    (hpair : (∫ x in D.U, inner ℝ (gradient f x) (gradient g x)) =
      l * (∫ x in D.U, f x * g x))
    (hf' : (∫ x in D.U, ‖gradient f x‖ ^ 2) ≤ l * (∫ x in D.U, (f x)^2)) :
    (∫ x in D.U, ‖gradient f x‖ ^ 2) = l * (∫ x in D.U, (f x)^2) ∧ f D.p = 0 := by
  let t := -(∫ x in D.U, f x)/(∫ x in D.U, g x)
  have hb := D.rayleigh (hf.add (contDiff_const.mul hg) :
      ContDiff ℝ ∞ (fun x => f x + t * g x)) (by
    rw [integral_add (D.int hf.continuous.continuousOn)
      ((D.int hg.continuous.continuousOn).const_mul t), integral_const_mul]
    rw [show t * (∫ x in D.U, g x) = -(∫ x in D.U, f x) from div_mul_cancel₀ _ hm,add_neg_cancel])
  have hn : 0 ≤ ∫ x in D.U, (f x + t * g x)^2 := integral_nonneg (fun _ => sq_nonneg _)
  have h := (mul_le_mul_of_nonneg_right hl.le hn).trans hb
  have hd (x : ℂ) := grad_add_mul (hf.differentiable (by simp) x)
    (hg.differentiable (by simp) x) t
  simp only [hd] at h
  rw [integral_norm_add_smul_sq (D.lp (continuous_grad hf).continuousOn)
    (D.lp (continuous_grad hg).continuousOn) t,integral_sq_add_mul
    (D.lp hf.continuous.continuousOn) (D.lp hg.continuous.continuousOn) t,hpair] at h
  have ht : t = 0 := by
    by_contra hne
    linarith [mul_lt_mul_of_pos_left hg' (sq_pos_of_ne_zero hne)]
  simp only [ht,zero_mul,add_zero] at hb
  have hn' : 0 ≤ ∫ x in D.U, (f x)^2 := integral_nonneg (fun _ => sq_nonneg _)
  refine ⟨le_antisymm hf' ((mul_le_mul_of_nonneg_right hl.le hn').trans hb),?_⟩
  by_contra hne
  have hz : ¬ f =ᵐ[D.m] 0 := fun e =>
    hne (Measure.eqOn_open_of_ae_eq e D.op hf.continuous.continuousOn continuousOn_const D.mem)
  exact (mul_lt_mul_of_pos_right hl (mass_pos (D.lp hf.continuous.continuousOn) hz)).not_ge
    (hb.trans hf')

lemma dirichlet {g : ℂ → ℝ} (hg : Test D.U g) :
    D.mu * (∫ x in D.U, (g x)^2) ≤ ∫ x in D.U, ‖gradient g x‖ ^ 2 := by
  by_cases hm : (∫ x in D.U, g x) = 0
  · exact D.rayleigh hg.sm hm
  by_contra! h
  have hn : ¬ g =ᵐ[D.m] 0 := fun he => hm (integral_eq_zero_of_ae he)
  have hp := mass_pos hg.lp hn
  obtain ⟨l,h₁,h₂⟩ := exists_between ((div_lt_iff₀ hp).mpr h)
  have hl := (div_lt_iff₀ hp).mp h₁
  have h0 : 0 < l := lt_of_le_of_lt
    (div_nonneg (integral_nonneg (fun _ => sq_nonneg _)) hp.le) h₁
  let k : ℂ := ↑(Real.sqrt l)
  have hk : ‖k‖ ^ 2 = l := by
    rw [show k = ↑(Real.sqrt l) from rfl,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt h0.le]
  have hc := D.pair_cos hg k
  have hs := D.pair_sin hg k
  have he := D.waves_eq k
  rw [hk] at hc hs he
  have ac := D.wave_bound hg.sm (cosine_smooth k) h₂ hm hl hc
  have asn := D.wave_bound hg.sm (sine_smooth k) h₂ hm hl hs
  have hc' : (∫ x in D.U, ‖gradient (cosine k) x‖ ^ 2) ≤ l * ∫ x in D.U, cosine k x ^ 2 := by
    by_contra! h'
    linarith [(asn (by linarith)).1]
  obtain ⟨hc₁,hc₂⟩ := ac hc'
  have hs' := (asn (by linarith)).2
  have hid : cosine k D.p ^ 2 + sine k D.p ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  rw [hc₂,hs'] at hid
  norm_num at hid

end Domain
end PlanarHotspotsExclusiveProof
end
