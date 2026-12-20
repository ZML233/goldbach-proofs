import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.TaylorSeries
import Conjectures.Erdos.P114.M0351
import Conjectures.Erdos.P114.M0055
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Conjectures.Erdos.P114.M0630
import Conjectures.Erdos.P114.M0637
import Conjectures.Erdos.P114.M0684
import Conjectures.Erdos.P114.M0399
import Conjectures.Erdos.P114.M0201
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
section
noncomputable section
open Complex Filter Set
open Metric hiding mem_nhds_iff
open scoped Topology ContDiff
namespace EHP
theorem analytic_scalar_implicit_function
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (f : E × ℂ → ℂ) (u : E × ℂ) (d : ℂ)
    (hf : AnalyticAt ℂ f u)
    (hd : HasDerivAt (fun y => f (u.1, y)) d u.2) (hd0 : d ≠ 0) :
    ∃ ψ : E → ℂ, AnalyticAt ℂ ψ u.1 ∧ ψ u.1 = u.2 ∧
      (∀ᶠ x in 𝓝 u.1, f (x, ψ x) = f u) ∧
      (∀ᶠ v in 𝓝 u, f v = f u ↔ ψ v.1 = v.2) := by
  have hpair : HasFDerivAt (fun y : ℂ => (u.1, y))
      (ContinuousLinearMap.inr ℂ E ℂ) u.2 := by
    convert! (hasFDerivAt_const u.1 u.2).prodMk (hasFDerivAt_id u.2) using 1
  have he : fderiv ℂ f u ∘L ContinuousLinearMap.inr ℂ E ℂ =
      d • (ContinuousLinearMap.id ℂ ℂ) := by
    have hc := hf.differentiableAt.hasFDerivAt.comp u.2 hpair
    convert! hc.unique hd.hasFDerivAt using 1
    ext
    simp [mul_comm]
  have hi : (fderiv ℂ f u ∘L ContinuousLinearMap.inr ℂ E ℂ).IsInvertible := by
    rw [he]
    apply ContinuousLinearMap.IsInvertible.of_inverse
      (g := d⁻¹ • (ContinuousLinearMap.id ℂ ℂ)) <;>
      ext <;> simp [smul_smul, hd0]
  have hc : ContDiffAt ℂ ω f u := hf.contDiffAt
  let ψ := hc.implicitFunction (by simp) hi
  exact ⟨ψ, (hc.contDiffAt_implicitFunction (by simp) hi).analyticAt,
    hc.implicitFunction_apply_self (by simp) hi,
    hc.eventually_apply_implicitFunction (by simp) hi,
    hc.eventually_apply_eq_iff_implicitFunction (by simp) hi⟩
theorem normalized_implicit_family_germ
    (f : (ℂ × ℂ) × ℂ → ℂ) (b c v d : ℂ) (g : ℂ → ℂ → ℂ)
    (hf : AnalyticAt ℂ f ((b, 0), c))
    (hf0 : f ((b, 0), c) = v)
    (hd : HasDerivAt (fun y => f ((b, 0), y)) d c) (hd0 : d ≠ 0)
    (hg : ∀ᶠ β in 𝓝 b, ContinuousAt (g β) 0 ∧ g β 0 = c ∧
      ∀ᶠ t in 𝓝 (0 : ℂ), f ((β, t), g β t) = v) :
    ∃ ψ : ℂ × ℂ → ℂ, AnalyticAt ℂ ψ (b, 0) ∧
      ∀ᶠ β in 𝓝 b, (fun t => ψ (β, t)) =ᶠ[𝓝 (0 : ℂ)] g β := by
  obtain ⟨ψ, hψ, hψ0, _, huniq⟩ :=
    analytic_scalar_implicit_function f ((b, 0), c) d hf hd hd0
  obtain ⟨V, hVU, hVo, huV⟩ := mem_nhds_iff.mp huniq
  have hbV : ∀ᶠ β in 𝓝 b, ((β, (0 : ℂ)), c) ∈ V :=
    (show ContinuousAt (fun β : ℂ => ((β, (0 : ℂ)), c)) b by fun_prop)
      (hVo.mem_nhds huV)
  refine ⟨ψ, hψ, ?_⟩
  filter_upwards [hg, hbV] with β hβ hβV
  have htV : ∀ᶠ t in 𝓝 (0 : ℂ), ((β, t), g β t) ∈ V := by
    have hc : ContinuousAt (fun t : ℂ => ((β, t), g β t)) 0 :=
      (continuousAt_const.prodMk continuousAt_id).prodMk hβ.1
    apply hc
    simpa only [hβ.2.1] using hVo.mem_nhds hβV
  filter_upwards [htV, hβ.2.2] with t ht he
  exact (hVU ht).mp (he.trans hf0.symm)
end EHP
end
end
section
noncomputable section
open Complex Filter Metric Set
open scoped Topology ContDiff
namespace EHP
def fiberDerivative (f : ℂ × ℂ → ℂ) (z : ℂ × ℂ) : ℂ :=
  fderiv ℂ f z (0, 1)
def fiberIteratedDerivative (j : ℕ) (f : ℂ × ℂ → ℂ) : ℂ × ℂ → ℂ :=
  fiberDerivative^[j] f
theorem fiberDerivative_analyticAt (f : ℂ × ℂ → ℂ) (z : ℂ × ℂ)
    (hf : AnalyticAt ℂ f z) : AnalyticAt ℂ (fiberDerivative f) z := by
  exact ((hf.fderiv.contDiffAt : ContDiffAt ℂ ω (fderiv ℂ f) z).clm_apply
    contDiffAt_const).analyticAt
theorem fiberIteratedDerivative_analyticAt (j : ℕ) (f : ℂ × ℂ → ℂ) (z : ℂ × ℂ)
    (hf : AnalyticAt ℂ f z) : AnalyticAt ℂ (fiberIteratedDerivative j f) z := by
  induction j with
  | zero => exact hf
  | succ j ih =>
      simpa only [fiberIteratedDerivative, Function.iterate_succ_apply'] using
        fiberDerivative_analyticAt _ z ih
theorem fiberDerivative_eq_deriv (f : ℂ × ℂ → ℂ) (b t : ℂ)
    (hf : AnalyticAt ℂ f (b, t)) :
    fiberDerivative f (b, t) = deriv (fun s => f (b, s)) t := by
  have hpair : HasFDerivAt (fun s : ℂ => (b, s))
      (ContinuousLinearMap.inr ℂ ℂ ℂ) t := by
    convert! (hasFDerivAt_const b t).prodMk (hasFDerivAt_id t) using 1
  have hd := hf.differentiableAt.hasFDerivAt.comp t hpair
  simpa only [fiberDerivative, Function.comp_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inr_apply] using hd.hasDerivAt.deriv.symm
theorem fiberIteratedDerivative_eq_iteratedDeriv
    (j : ℕ) (f : ℂ × ℂ → ℂ) (b t : ℂ) (hf : AnalyticAt ℂ f (b, t)) :
    fiberIteratedDerivative j f (b, t) = iteratedDeriv j (fun s => f (b, s)) t := by
  induction j generalizing t with
  | zero => rfl
  | succ j ih =>
      simp only [fiberIteratedDerivative, Function.iterate_succ_apply']
      change fiberDerivative (fiberIteratedDerivative j f) (b, t) = _
      rw [fiberDerivative_eq_deriv _ b t (fiberIteratedDerivative_analyticAt j f _ hf),
        iteratedDeriv_succ]
      apply Filter.EventuallyEq.deriv_eq
      have ha : ∀ᶠ s in 𝓝 t, AnalyticAt ℂ f (b, s) :=
        (continuousAt_const.prodMk continuousAt_id).tendsto hf.eventually_analyticAt
      filter_upwards [ha] with s hs
      exact ih s hs
theorem analyticAt_fiber_iteratedDeriv (f : ℂ × ℂ → ℂ) (b t : ℂ)
    (hf : AnalyticAt ℂ f (b, t)) (j : ℕ) :
    AnalyticAt ℂ (fun β => iteratedDeriv j (fun s => f (β, s)) t) b := by
  have ha : AnalyticAt ℂ (fun β => fiberIteratedDerivative j f (β, t)) b :=
    (fiberIteratedDerivative_analyticAt j f (b, t) hf).comp
      (f := fun β : ℂ => (β, t)) (x := b)
      (by exact (contDiffAt_id.prodMk contDiffAt_const :
        ContDiffAt ℂ ω (fun β : ℂ => (β, t)) b).analyticAt)
  apply ha.congr
  have he : ∀ᶠ β in 𝓝 b, AnalyticAt ℂ f (β, t) :=
    (continuousAt_id.prodMk continuousAt_const).tendsto hf.eventually_analyticAt
  filter_upwards [he] with β hβ
  exact fiberIteratedDerivative_eq_iteratedDeriv j f β t hβ
end EHP
end
end
section
noncomputable section
open Polynomial Complex Filter Metric Set
open scoped Topology BigOperators ContDiff
namespace EHP
def homogenizedFamily (n : ℕ) (F : ℂ → ℂ[X]) (u : (ℂ × ℂ) × ℂ) : ℂ :=
  ∑ j ∈ Finset.range (n + 1), (F u.1.1).coeff j * u.1.2 ^ (n - j) * u.2 ^ j
theorem homogenizedFamily_eq (n : ℕ) (F : ℂ → ℂ[X]) (β t y : ℂ)
    (hn : (F β).natDegree = n) :
    homogenizedFamily n F ((β, t), y) =
      bivariateEval (homogenizedPolynomial (F β)) t y := by
  rw [homogenizedPolynomial_eval, eval_eq_sum_range]
  simp only [natDegree_scaleRoots, coeff_scaleRoots, hn, homogenizedFamily]
theorem homogenizedFamily_analyticAt (n : ℕ) (F : ℂ → ℂ[X]) (β t y : ℂ)
    (hF : ∀ j ≤ n, AnalyticAt ℂ (fun b => (F b).coeff j) β) :
    AnalyticAt ℂ (homogenizedFamily n F) ((β, t), y) := by
  unfold homogenizedFamily
  apply Finset.analyticAt_fun_sum
  intro j hj
  have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hβ : AnalyticAt ℂ (fun u : (ℂ × ℂ) × ℂ => u.1.1) ((β, t), y) := by
    exact (show ContDiffAt ℂ ω (fun u : (ℂ × ℂ) × ℂ => u.1.1) ((β,t),y)
      from contDiffAt_fst.fst).analyticAt
  have ht : AnalyticAt ℂ (fun u : (ℂ × ℂ) × ℂ => u.1.2) ((β, t), y) := by
    exact (show ContDiffAt ℂ ω (fun u : (ℂ × ℂ) × ℂ => u.1.2) ((β,t),y)
      from contDiffAt_fst.snd).analyticAt
  have hy : AnalyticAt ℂ (fun u : (ℂ × ℂ) × ℂ => u.2) ((β, t), y) := by
    exact (contDiffAt_snd : ContDiffAt ℂ ω Prod.snd ((β,t),y)).analyticAt
  exact ((hF j hjn).comp (f := fun u : (ℂ × ℂ) × ℂ => u.1.1) hβ).mul
    (ht.pow (n-j)) |>.mul (hy.pow j)
theorem exterior_multiplier_parameter_germ
    (n : ℕ) (hn : 0 < n) (F : ℂ → ℂ[X]) (g : ℂ → ℂ → ℂ) (b : ℂ)
    (hF : ∀ j ≤ n, AnalyticAt ℂ (fun β => (F β).coeff j) b)
    (hdata : ∀ᶠ β in 𝓝 b, (F β).Monic ∧ (F β).natDegree = n ∧
      g β 0 = 1 ∧ AnalyticAt ℂ (g β) 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℂ),
        bivariateEval (homogenizedPolynomial (F β)) t (g β t) = 1) :
    ∃ ψ : ℂ × ℂ → ℂ, AnalyticAt ℂ ψ (b, 0) ∧
      ∀ᶠ β in 𝓝 b, (fun t => ψ (β, t)) =ᶠ[𝓝 (0 : ℂ)] g β := by
  have hb := hdata.self_of_nhds
  have he (y : ℂ) : homogenizedFamily n F ((b, 0), y) = y ^ n := by
    rw [homogenizedFamily_eq n F b 0 y hb.2.1,
      homogenizedPolynomial_eval_zero _ hb.1, hb.2.1]
  apply normalized_implicit_family_germ (homogenizedFamily n F) b 1 1 (n : ℂ) g
  · exact homogenizedFamily_analyticAt n F b 0 1 hF
  · rw [he, one_pow]
  · convert! (hasDerivAt_id (1 : ℂ)).pow n using 1 <;>
      simp only [he, id_eq, mul_one, one_pow]; rfl
  · exact Nat.cast_ne_zero.mpr hn.ne'
  · filter_upwards [hdata] with β hβ
    refine ⟨hβ.2.2.2.1.continuousAt, hβ.2.2.1, ?_⟩
    filter_upwards [hβ.2.2.2.2] with t ht
    rwa [homogenizedFamily_eq n F β t (g β t) hβ.2.1]
theorem exterior_multiplier_coefficient_analyticAt
    (n : ℕ) (hn : 0 < n) (F : ℂ → ℂ[X]) (g : ℂ → ℂ → ℂ) (b : ℂ)
    (hF : ∀ j ≤ n, AnalyticAt ℂ (fun β => (F β).coeff j) b)
    (hdata : ∀ᶠ β in 𝓝 b, (F β).Monic ∧ (F β).natDegree = n ∧
      g β 0 = 1 ∧ AnalyticAt ℂ (g β) 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℂ),
        bivariateEval (homogenizedPolynomial (F β)) t (g β t) = 1) (j : ℕ) :
    AnalyticAt ℂ (fun β => iteratedDeriv j (g β) 0 / (j.factorial : ℂ)) b := by
  obtain ⟨ψ, hψ, he⟩ := exterior_multiplier_parameter_germ n hn F g b hF hdata
  have hcoef : AnalyticAt ℂ (fun β =>
      iteratedDeriv j (fun t => ψ (β,t)) 0 / (j.factorial : ℂ)) b :=
    (analyticAt_fiber_iteratedDeriv ψ b 0 hψ j).div_const
  apply hcoef.congr
  filter_upwards [he] with β hβ
  rw [hβ.iteratedDeriv_eq j]
end EHP
end
end
section
noncomputable section
open Polynomial Complex Filter Metric Set
open scoped Topology BigOperators ContDiff
namespace EHP
def jointExteriorJacobian (ψ : ℂ × ℂ → ℂ) (z : ℂ × ℂ) : ℂ :=
  ψ z - z.2 * fiberDerivative ψ z
theorem jointExteriorJacobian_analyticAt (ψ : ℂ × ℂ → ℂ) (z : ℂ × ℂ)
    (hψ : AnalyticAt ℂ ψ z) : AnalyticAt ℂ (jointExteriorJacobian ψ) z := by
  exact hψ.sub (((contDiffAt_snd : ContDiffAt ℂ ω Prod.snd z).analyticAt).mul
    (fiberDerivative_analyticAt ψ z hψ))
theorem jointExteriorJacobian_germ
    (ψ : ℂ × ℂ → ℂ) (g : ℂ → ℂ) (b : ℂ)
    (hψ : AnalyticAt ℂ ψ (b, 0))
    (he : (fun t => ψ (b, t)) =ᶠ[𝓝 (0 : ℂ)] g) :
    (fun t => jointExteriorJacobian ψ (b, t)) =ᶠ[𝓝 (0 : ℂ)] exteriorJacobian g := by
  have ha : ∀ᶠ t in 𝓝 (0 : ℂ), AnalyticAt ℂ ψ (b, t) :=
    (continuousAt_const.prodMk continuousAt_id).tendsto hψ.eventually_analyticAt
  filter_upwards [he, he.deriv, ha] with t ht hd hta
  simp only [jointExteriorJacobian, exteriorJacobian, ht,
    fiberDerivative_eq_deriv ψ b t hta, hd]
theorem exterior_jacobian_square_root_parameter_germ
    (n : ℕ) (hn : 0 < n) (F : ℂ → ℂ[X]) (g H : ℂ → ℂ → ℂ) (b : ℂ)
    (hF : ∀ j ≤ n, AnalyticAt ℂ (fun β => (F β).coeff j) b)
    (hg : ∀ᶠ β in 𝓝 b, (F β).Monic ∧ (F β).natDegree = n ∧
      g β 0 = 1 ∧ AnalyticAt ℂ (g β) 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℂ),
        bivariateEval (homogenizedPolynomial (F β)) t (g β t) = 1)
    (hH : ∀ᶠ β in 𝓝 b, H β 0 = 1 ∧ ContinuousAt (H β) 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℂ), H β t ^ 2 = exteriorJacobian (g β) t) :
    ∃ Ψ : ℂ × ℂ → ℂ, AnalyticAt ℂ Ψ (b, 0) ∧
      ∀ᶠ β in 𝓝 b, (fun t => Ψ (β, t)) =ᶠ[𝓝 (0 : ℂ)] H β := by
  obtain ⟨ψ, hψ, he⟩ := exterior_multiplier_parameter_germ n hn F g b hF hg
  let f : (ℂ × ℂ) × ℂ → ℂ := fun u => u.2 ^ 2 - jointExteriorJacobian ψ u.1
  have hψ0 : ψ (b, 0) = 1 :=
    (he.self_of_nhds.self_of_nhds).trans hg.self_of_nhds.2.2.1
  have hJ0 : jointExteriorJacobian ψ (b, 0) = 1 := by
    simp only [jointExteriorJacobian, zero_mul, sub_zero, hψ0]
  have hf : AnalyticAt ℂ f ((b, 0), 1) := by
    have hs := (contDiffAt_snd : ContDiffAt ℂ ω Prod.snd (((b,0),1) : (ℂ × ℂ) × ℂ)).analyticAt
    have ht := (contDiffAt_fst : ContDiffAt ℂ ω Prod.fst (((b,0),1) : (ℂ × ℂ) × ℂ)).analyticAt
    exact (hs.pow 2).sub ((jointExteriorJacobian_analyticAt ψ _ hψ).comp
      (f := fun u : (ℂ × ℂ) × ℂ => u.1) (x := ((b,0),1)) ht)
  have hd : HasDerivAt (fun y => f ((b,0),y)) 2 1 := by
    convert! ((hasDerivAt_id (1 : ℂ)).pow 2).sub_const
      (jointExteriorJacobian ψ (b,0)) using 1; norm_num
  apply normalized_implicit_family_germ f b 1 0 2 H hf
    (by simp only [f, hJ0, one_pow, sub_self]) hd (by norm_num)
  have ha : ∀ᶠ β in 𝓝 b, AnalyticAt ℂ ψ (β,0) :=
    (continuousAt_id.prodMk continuousAt_const).tendsto hψ.eventually_analyticAt
  filter_upwards [he, ha, hH] with β hβ hβa hβH
  refine ⟨hβH.2.1, hβH.1, ?_⟩
  filter_upwards [hβH.2.2, jointExteriorJacobian_germ ψ (g β) β hβa hβ] with t ht hJ
  change H β t ^ 2 - jointExteriorJacobian ψ (β,t) = 0
  rw [ht, hJ, sub_self]
theorem exterior_jacobian_coefficient_analyticAt
    (n : ℕ) (hn : 0 < n) (F : ℂ → ℂ[X]) (g H : ℂ → ℂ → ℂ) (b : ℂ)
    (hF : ∀ j ≤ n, AnalyticAt ℂ (fun β => (F β).coeff j) b)
    (hg : ∀ᶠ β in 𝓝 b, (F β).Monic ∧ (F β).natDegree = n ∧
      g β 0 = 1 ∧ AnalyticAt ℂ (g β) 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℂ),
        bivariateEval (homogenizedPolynomial (F β)) t (g β t) = 1)
    (hH : ∀ᶠ β in 𝓝 b, H β 0 = 1 ∧ ContinuousAt (H β) 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℂ), H β t ^ 2 = exteriorJacobian (g β) t) (j : ℕ) :
    AnalyticAt ℂ (fun β => iteratedDeriv j (H β) 0 / (j.factorial : ℂ)) b := by
  obtain ⟨Ψ, hΨ, he⟩ := exterior_jacobian_square_root_parameter_germ n hn F g H b hF hg hH
  have hcoef : AnalyticAt ℂ (fun β =>
      iteratedDeriv j (fun t => Ψ (β,t)) 0 / (j.factorial : ℂ)) b :=
    (analyticAt_fiber_iteratedDeriv Ψ b 0 hΨ j).div_const
  apply hcoef.congr
  filter_upwards [he] with β hβ
  rw [hβ.iteratedDeriv_eq j]
end EHP
end
end
section
noncomputable section
open Complex Filter Metric Set
open scoped Topology BigOperators
namespace EHP
theorem analytic_family_value_of_coefficient_bound
    (H : ℂ → ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U) (B : ℝ)
    (hHa : ∀ β ∈ U, AnalyticOnNhd ℂ (H β) (ball (0 : ℂ) 1))
    (hcoef : ∀ j : ℕ, AnalyticOnNhd ℂ
      (fun β => iteratedDeriv j (H β) 0 / (j.factorial : ℂ)) U)
    (hbound : ∀ β ∈ U, ∀ j : ℕ, ‖iteratedDeriv j (H β) 0 / (j.factorial : ℂ)‖ ≤ B)
    (t : ℂ) (ht : ‖t‖ < 1) : AnalyticOnNhd ℂ (fun β => H β t) U := by
  let a : ℕ → ℂ → ℂ := fun j β => t ^ j * (iteratedDeriv j (H β) 0 / (j.factorial : ℂ))
  have hs : Summable (fun j : ℕ => ‖t‖ ^ j * B) :=
    (summable_geometric_of_lt_one (norm_nonneg t) ht).mul_right B
  have hd : ∀ j, DifferentiableOn ℂ (a j) U := by
    intro j
    exact (analyticOnNhd_const.mul (hcoef j)).differentiableOn
  have hb : ∀ j β, β ∈ U → ‖a j β‖ ≤ ‖t‖ ^ j * B := by
    intro j β hβ
    dsimp only [a]
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (hbound β hβ j) (pow_nonneg (norm_nonneg t) j)
  have hsum := differentiableOn_tsum_of_summable_norm hs hd hU hb
  have he : EqOn (fun β => ∑' j, a j β) (fun β => H β t) U := by
    intro β hβ
    obtain ⟨r, htr, hr1⟩ := exists_between ht
    have hr : 0 < r := (norm_nonneg t).trans_lt htr
    have ha : AnalyticOnNhd ℂ (H β) (closedBall (0 : ℂ) r) :=
      (hHa β hβ).mono (closedBall_subset_ball hr1)
    exact (analytic_taylor_hasSum_on_disk (H β) r hr ha t htr).tsum_eq
  exact (hsum.congr he.symm).analyticOnNhd hU
end EHP
end
end
section
noncomputable section
open Polynomial Complex Filter Metric Set MeasureTheory
open scoped Topology BigOperators ENNReal
namespace EHP
theorem exterior_coefficient_uniform_bound (p : ℂ[X]) (hp : p.Monic)
    (hn : 2 ≤ p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (g H : ℂ → ℂ) (hg0 : g 0 = 1)
    (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1))
    (hH : ∀ t ∈ ball (0 : ℂ) 1, H t ^ 2 = exteriorJacobian g t) (j : ℕ) :
    ‖iteratedDeriv j H 0 / (j.factorial : ℂ)‖ ≤
      mobiusUniversalBound p.natDegree / (2 * Real.pi) + 1 := by
  let u : ℕ → ℂ := fun j => iteratedDeriv j H 0 / (j.factorial : ℂ)
  have he := exterior_length_parseval p hp (by omega) hcv g hg0 hga hg H hHa hH
  obtain ⟨hs, hsum⟩ := square_coefficients_summable_of_parseval u (length p)
    (length_lt_top p (by omega)).ne he
  have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (length_le_mobiusUniversalBound p.natDegree hn p hp rfl)
  rw [ENNReal.toReal_ofReal (mobiusUniversalBound_nonneg p.natDegree hn)] at hle
  have htotal : (∑' k : ℕ, ‖u k‖ ^ 2) ≤ mobiusUniversalBound p.natDegree / (2 * Real.pi) := by
    rw [le_div_iff₀ Real.two_pi_pos]
    nlinarith [hsum]
  have hsingle : ‖u j‖ ^ 2 ≤ ∑' k : ℕ, ‖u k‖ ^ 2 :=
    hs.le_tsum j (fun k _ => sq_nonneg ‖u k‖)
  change ‖u j‖ ≤ _
  nlinarith [sq_nonneg (‖u j‖ - 1/2)]
theorem exterior_square_root_analytic_in_parameter
    (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X]) (g H : ℂ → ℂ → ℂ)
    (U : Set ℂ) (hU : IsOpen U)
    (hFa : ∀ j ≤ n, AnalyticOnNhd ℂ (fun β => (F β).coeff j) U)
    (hF : ∀ β ∈ U, (F β).Monic ∧ (F β).natDegree = n ∧
      ∀ ζ, IsCriticalPoint (F β) ζ → ‖(F β).eval ζ‖ ≤ 1)
    (hg : ∀ β ∈ U, g β 0 = 1 ∧ AnalyticOnNhd ℂ (g β) (ball (0 : ℂ) 1) ∧
      ∀ t ∈ ball (0 : ℂ) 1,
        bivariateEval (homogenizedPolynomial (F β)) t (g β t) = 1)
    (hH : ∀ β ∈ U, H β 0 = 1 ∧ AnalyticOnNhd ℂ (H β) (ball (0 : ℂ) 1) ∧
      ∀ t ∈ ball (0 : ℂ) 1, H β t ^ 2 = exteriorJacobian (g β) t)
    (t : ℂ) (ht : ‖t‖ < 1) : AnalyticOnNhd ℂ (fun β => H β t) U := by
  have h0 : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have hcoef (j : ℕ) : AnalyticOnNhd ℂ
      (fun β => iteratedDeriv j (H β) 0 / (j.factorial : ℂ)) U := by
    intro b hb
    apply exterior_jacobian_coefficient_analyticAt n (by omega) F g H b
      (fun j hj => hFa j hj b hb) _ _ j
    · filter_upwards [hU.mem_nhds hb] with β hβ
      refine ⟨(hF β hβ).1, (hF β hβ).2.1, (hg β hβ).1, (hg β hβ).2.1 0 h0, ?_⟩
      filter_upwards [isOpen_ball.mem_nhds h0] with s hs
      exact (hg β hβ).2.2 s hs
    · filter_upwards [hU.mem_nhds hb] with β hβ
      refine ⟨(hH β hβ).1, ((hH β hβ).2.1 0 h0).continuousAt, ?_⟩
      filter_upwards [isOpen_ball.mem_nhds h0] with s hs
      exact (hH β hβ).2.2 s hs
  apply analytic_family_value_of_coefficient_bound H U hU
    (mobiusUniversalBound n / (2 * Real.pi) + 1)
    (fun β hβ => (hH β hβ).2.1) hcoef _ t ht
  intro β hβ j
  have hb := exterior_coefficient_uniform_bound (F β) (hF β hβ).1
    (by simpa only [(hF β hβ).2.1] using hn) (hF β hβ).2.2
    (g β) (H β) (hg β hβ).1 (hg β hβ).2.1 (hg β hβ).2.2
    (hH β hβ).2.1 (hH β hβ).2.2 j
  simpa only [(hF β hβ).2.1] using hb
end EHP
end
end
section
noncomputable section
open Polynomial Complex Filter Metric Set MeasureTheory
open scoped Topology BigOperators
namespace EHP
theorem exterior_square_root_coefficients_analytic
    (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X]) (g H : ℂ → ℂ → ℂ)
    (U : Set ℂ) (hU : IsOpen U)
    (hFa : ∀ j ≤ n, AnalyticOnNhd ℂ (fun β => (F β).coeff j) U)
    (hF : ∀ β ∈ U, (F β).Monic ∧ (F β).natDegree = n)
    (hg : ∀ β ∈ U, g β 0 = 1 ∧ AnalyticOnNhd ℂ (g β) (ball (0 : ℂ) 1) ∧
      ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial (F β)) t (g β t) = 1)
    (hH : ∀ β ∈ U, H β 0 = 1 ∧ AnalyticOnNhd ℂ (H β) (ball (0 : ℂ) 1) ∧
      ∀ t ∈ ball (0 : ℂ) 1, H β t^2 = exteriorJacobian (g β) t) :
    ∀ j, AnalyticOnNhd ℂ (fun β => iteratedDeriv j (H β) 0 / (j.factorial : ℂ)) U := by
  have hzero : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  intro j b hb
  apply exterior_jacobian_coefficient_analyticAt n (by omega) F g H b
    (fun i hi => hFa i hi b hb) _ _ j
  · filter_upwards [hU.mem_nhds hb] with β hβ
    refine ⟨(hF β hβ).1, (hF β hβ).2, (hg β hβ).1, (hg β hβ).2.1 0 hzero, ?_⟩
    filter_upwards [isOpen_ball.mem_nhds hzero] with t ht
    exact (hg β hβ).2.2 t ht
  · filter_upwards [hU.mem_nhds hb] with β hβ
    refine ⟨(hH β hβ).1, ((hH β hβ).2.1 0 hzero).continuousAt, ?_⟩
    filter_upwards [isOpen_ball.mem_nhds hzero] with t ht
    exact (hH β hβ).2.2 t ht
theorem exterior_straight_family_variation
    (n : ℕ) (hn : 2 ≤ n) [NeZero (2*n)]
    (F : ℂ → ℂ[X]) (g H : ℂ → ℂ → ℂ) (b R : ℝ) (hb : 0 < b) (hR : 1 < R)
    (hFa : ∀ j ≤ n, AnalyticOnNhd ℂ (fun β => (F β).coeff j) (ball (0 : ℂ) b))
    (hF : ∀ β ∈ ball (0 : ℂ) b, (F β).Monic ∧ (F β).natDegree = n ∧
      ∀ ζ, IsCriticalPoint (F β) ζ → ‖(F β).eval ζ‖ ≤ 1)
    (hg : ∀ β ∈ ball (0 : ℂ) b,
      g β 0 = 1 ∧ AnalyticOnNhd ℂ (g β) (ball (0 : ℂ) 1) ∧
      ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial (F β)) t (g β t) = 1)
    (hH : ∀ β ∈ ball (0 : ℂ) b,
      H β 0 = 1 ∧ deriv (H β) 0 = 0 ∧ AnalyticOnNhd ℂ (H β) (ball (0 : ℂ) 1) ∧
      ∀ t ∈ ball (0 : ℂ) 1, H β t^2 = exteriorJacobian (g β) t)
    (β : ℂ) (hβ : ‖β‖ < b) :
    let x : ℝ := (n : ℝ)⁻¹
    let E := mobiusUniversalBound n/(2*Real.pi)-1
    (∫ r in Ioi R, twoRayRelativeDensity (F β) r) -
      (∫ r in Ioi R, twoRayRelativeDensity (F 0) r) ≤
        (4*(Real.sqrt E*R^x*(1/R)^2/((2-x)*Real.sqrt (1-(1/R)^4))) +
          2*(2*E*R^(-3*x)/(3*x*(1-(1/R)^4))))*‖β‖/(b-‖β‖) := by
  dsimp only
  have hcoeff := exterior_square_root_coefficients_analytic n hn F g H _ isOpen_ball hFa
    (fun t ht => ⟨(hF t ht).1, (hF t ht).2.1⟩) hg
    (fun t ht => ⟨(hH t ht).1, (hH t ht).2.2.1, (hH t ht).2.2.2⟩)
  have hparam := exterior_square_root_analytic_in_parameter n hn F g H _ isOpen_ball
    hFa hF hg (fun t ht => ⟨(hH t ht).1, (hH t ht).2.2.1, (hH t ht).2.2.2⟩)
  have he (t : ℂ) (ht : t ∈ ball (0 : ℂ) b) :=
    exterior_coefficient_square_sum_bound (F t) (hF t ht).1
      (by simpa only [(hF t ht).2.1] using hn) (hF t ht).2.2 (g t) (H t)
      (hg t ht).1 (hg t ht).2.1 (hg t ht).2.2
      (hH t ht).1 (hH t ht).2.1 (hH t ht).2.2.1 (hH t ht).2.2.2
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have hx2 : (n : ℝ)⁻¹ < 2 := by
    have hh := (inv_le_one₀ hn0).mpr (by linarith : (1 : ℝ) ≤ n)
    linarith
  have hmx : (2*n : ℕ)*(n : ℝ)⁻¹ = 2 := by push_cast; field_simp
  have hv := radialRootExcess_variation (2*n) (by omega) H b 1 (n : ℝ)⁻¹ R
    (mobiusUniversalBound n/(2*Real.pi)-1) hb zero_lt_one (inv_pos.mpr hn0) hx2 hmx hR
    (fun t ht => (hH t ht).2.2.1)
    (fun t ht => hparam t (by simpa only [mem_ball, dist_zero_right] using ht)) hcoeff
    (fun t ht => (hH t ht).1) (fun t ht => (hH t ht).2.1)
    (fun t ht => (summable_nat_add_iff 2).mpr (he t ht).1)
    (fun t ht => by simpa only [(hF t ht).2.1] using (he t ht).2) β hβ
  have hi (t : ℂ) (ht : t ∈ ball (0 : ℂ) b) :
      (∫ r in Ioi R, twoRayRelativeDensity (F t) r) =
        ∫ r in Ioi R, radialRootExcess (2*n) (H t) 1 (n : ℝ)⁻¹ r := by
    have hdeg := (hF t ht).2.1
    let : NeZero (2*(F t).natDegree) := ⟨by rw [hdeg]; omega⟩
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hh := twoRayRelativeDensity_eq (F t) (by rw [hdeg]; omega)
      (hF t ht).2.2 (g t) (H t) (hg t ht).1 (hg t ht).2.1 (hg t ht).2.2
      (hH t ht).2.2.2 (hF t ht).1 r (hR.trans hr)
    simpa only [hdeg] using hh
  rw [hi β (by simpa only [mem_ball, dist_zero_right] using hβ), hi 0 (mem_ball_self hb)]
  simpa only [Real.one_rpow, mul_one] using hv
theorem exists_exterior_family_data (n : ℕ) (hn : 0 < n)
    (F : ℂ → ℂ[X]) (U : Set ℂ)
    (hF : ∀ β ∈ U, (F β).Monic ∧ (F β).natDegree = n ∧
      ∀ ζ, IsCriticalPoint (F β) ζ → ‖(F β).eval ζ‖ ≤ 1) :
    ∃ g H : ℂ → ℂ → ℂ,
      (∀ β ∈ U, g β 0 = 1 ∧ AnalyticOnNhd ℂ (g β) (ball (0 : ℂ) 1) ∧
        ∀ t ∈ ball (0 : ℂ) 1,
          bivariateEval (homogenizedPolynomial (F β)) t (g β t) = 1) ∧
      (∀ β ∈ U, H β 0 = 1 ∧ deriv (H β) 0 = 0 ∧
        AnalyticOnNhd ℂ (H β) (ball (0 : ℂ) 1) ∧
        ∀ t ∈ ball (0 : ℂ) 1, H β t^2 = exteriorJacobian (g β) t) := by
  classical
  have hex (β : ℂ) : ∃ g H : ℂ → ℂ, β ∈ U →
      (g 0 = 1 ∧ AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) ∧
        ∀ t ∈ ball (0 : ℂ) 1,
          bivariateEval (homogenizedPolynomial (F β)) t (g t) = 1) ∧
      (H 0 = 1 ∧ deriv H 0 = 0 ∧ AnalyticOnNhd ℂ H (ball (0 : ℂ) 1) ∧
        ∀ t ∈ ball (0 : ℂ) 1, H t^2 = exteriorJacobian g t) := by
    by_cases hβ : β ∈ U
    · have hdeg : 0 < (F β).natDegree := by rw [(hF β hβ).2.1]; exact hn
      obtain ⟨g, hg0, hga, hg⟩ := exists_exterior_multiplier_on_unitDisk
        (F β) (hF β hβ).1 hdeg (hF β hβ).2.2
      obtain ⟨H, hH0, hH1, hHa, hH⟩ := exists_exterior_jacobian_square_root
        (F β) hdeg g hg0 hga (fun t ht => (hg t ht).1)
      exact ⟨g, H, fun _ => ⟨⟨hg0, hga, fun t ht => (hg t ht).1⟩,
        ⟨hH0, hH1, hHa, fun t ht => (hH t ht).1⟩⟩⟩
    · exact ⟨fun _ => 1, fun _ => 1, fun h => (hβ h).elim⟩
  choose g H h using hex
  exact ⟨g, H, (fun β hβ => (h β hβ).1), (fun β hβ => (h β hβ).2)⟩
theorem exterior_straight_family_bound
    (n : ℕ) (hn : 2 ≤ n) [NeZero (2*n)]
    (F : ℂ → ℂ[X]) (b R : ℝ) (hb : 0 < b) (hR : 1 < R)
    (hFa : ∀ j ≤ n, AnalyticOnNhd ℂ (fun β => (F β).coeff j) (ball (0 : ℂ) b))
    (hF : ∀ β ∈ ball (0 : ℂ) b, (F β).Monic ∧ (F β).natDegree = n ∧
      ∀ ζ, IsCriticalPoint (F β) ζ → ‖(F β).eval ζ‖ ≤ 1)
    (β : ℂ) (hβ : ‖β‖ < b) :
    let x : ℝ := (n : ℝ)⁻¹
    let E := mobiusUniversalBound n/(2*Real.pi)-1
    (∫ r in Ioi R, twoRayRelativeDensity (F β) r) -
      (∫ r in Ioi R, twoRayRelativeDensity (F 0) r) ≤
        (4*(Real.sqrt E*R^x*(1/R)^2/((2-x)*Real.sqrt (1-(1/R)^4))) +
          2*(2*E*R^(-3*x)/(3*x*(1-(1/R)^4))))*‖β‖/(b-‖β‖) := by
  obtain ⟨g, H, hg, hH⟩ := exists_exterior_family_data n (by omega) F _ hF
  exact exterior_straight_family_variation n hn F g H b R hb hR hFa hF hg hH β hβ
end EHP
end
end
section
noncomputable section
open Polynomial Complex Set
open scoped ENNReal NNReal BigOperators
namespace EHP
theorem inverseSpeed_scaleRoots (p : ℂ[X]) (s w : ℂ) (hs : s ≠ 0) :
    inverseSpeed (p.scaleRoots s) (s^p.natDegree*w) =
      ENNReal.ofReal (‖s‖/‖s‖^p.natDegree) * inverseSpeed p w := by
  classical
  have hsn : 0 < ‖s‖ := norm_pos_iff.mpr hs
  have hsp : 0 < ‖s‖^p.natDegree := pow_pos hsn _
  have hder (z : ℂ) : (p.scaleRoots s).derivative.eval (s*z) =
      (s^p.natDegree/s)*p.derivative.eval z := by
    have h := scaleRoots_derivative_eval_mul p s z
    apply (mul_right_cancel₀ hs)
    rw [h]
    field_simp
  have hnorm (z : ℂ) :
      (‖(p.scaleRoots s).derivative.eval (s*z)‖₊ : ℝ≥0∞) =
        ENNReal.ofReal (‖s‖^p.natDegree/‖s‖) *
          (‖p.derivative.eval z‖₊ : ℝ≥0∞) := by
    rw [hder, nnNorm_mul, ENNReal.coe_mul]
    congr 1
    rw [← ENNReal.ofReal_coe_nnreal]
    simp only [coe_nnNorm, norm_div, norm_pow]
  simp only [inverseSpeed_eq_indicator_sum]
  rw [← (Equiv.mulLeft₀ s hs).tsum_eq]
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro z
  simp only [Equiv.mulLeft₀_apply, scaleRoots_eval_mul,
    show s^p.natDegree * p.eval z = s^p.natDegree * w ↔ p.eval z = w from
      ⟨fun eq => mul_left_cancel₀ (pow_ne_zero _ hs) eq,
       fun eq => congrArg (fun x : ℂ => s^p.natDegree * x) eq⟩]
  by_cases hz : p.eval z = w
  · simp only [hz, ite_true]
    rw [hnorm, ENNReal.mul_inv (Or.inr ENNReal.coe_ne_top)
      (Or.inl ENNReal.ofReal_ne_top)]
    congr 1
    rw [← ENNReal.ofReal_inv_of_pos (div_pos hsp hsn), inv_div]
  · simp only [hz, ite_false, mul_zero]
end EHP
end
end
section
noncomputable section
open Polynomial Complex Set MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace EHP
theorem twoRayRelativeDensity_scaleRoots (p : ℂ[X]) (hn : 0 < p.natDegree)
    (s r : ℝ) (hs : 0 < s) (hr : 0 < r) :
    twoRayRelativeDensity (p.scaleRoots (s : ℂ)) (s^p.natDegree*r) =
      (s/s^p.natDegree)*twoRayRelativeDensity p r := by
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hsN : ‖(s : ℂ)‖ = s := by simp [abs_of_pos hs]
  have hnR : 0 < (p.natDegree : ℝ) := by exact_mod_cast hn
  have hf : 0 ≤ s/s^p.natDegree := (div_pos hs (pow_pos hs _)).le
  have hplus := inverseSpeed_scaleRoots p (s : ℂ) (r : ℂ) hsC
  have hminus := inverseSpeed_scaleRoots p (s : ℂ) (-(r : ℂ)) hsC
  simp only [hsN, ← Complex.ofReal_pow, ← Complex.ofReal_mul, mul_neg] at hplus hminus
  have hpower : (s^p.natDegree*r)^((p.natDegree : ℝ)⁻¹-1) =
      (s/s^p.natDegree)*r^((p.natDegree : ℝ)⁻¹-1) := by
    rw [Real.mul_rpow (pow_pos hs _).le hr.le]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le,
      mul_sub, mul_inv_cancel₀ hnR.ne', mul_one, Real.rpow_sub hs,
      Real.rpow_one, Real.rpow_natCast]
  unfold twoRayRelativeDensity
  rw [natDegree_scaleRoots, hplus, hminus, ← mul_add, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hf, hpower]
  ring
theorem twoRayRelativeDensity_integral_scaleRoots (p : ℂ[X])
    (hn : 0 < p.natDegree) (s R : ℝ) (hs : 0 < s) (hR : 0 < R) :
    (∫ r in Ioi (s^p.natDegree*R), twoRayRelativeDensity (p.scaleRoots (s : ℂ)) r) =
      s*(∫ r in Ioi R, twoRayRelativeDensity p r) := by
  have he : (fun r => twoRayRelativeDensity (p.scaleRoots (s : ℂ)) (s^p.natDegree*r))
      =ᵐ[volume.restrict (Ioi R)]
        (fun r => (s/s^p.natDegree)*twoRayRelativeDensity p r) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact twoRayRelativeDensity_scaleRoots p hn s r hs (hR.trans hr)
  rw [← integral_comp_mul_left_Ioi' (twoRayRelativeDensity (p.scaleRoots (s : ℂ)))
    R (pow_pos hs p.natDegree), integral_congr_ae he, integral_const_mul]
  simp only [smul_eq_mul]
  field_simp
theorem twoRayRelativeDensity_integrable_scaleRoots (p : ℂ[X])
    (hn : 0 < p.natDegree) (s R : ℝ) (hs : 0 < s) (hR : 0 < R) :
    IntegrableOn (twoRayRelativeDensity (p.scaleRoots (s : ℂ)))
      (Ioi (s^p.natDegree*R)) ↔ IntegrableOn (twoRayRelativeDensity p) (Ioi R) := by
  have he : (fun r => twoRayRelativeDensity (p.scaleRoots (s : ℂ)) (s^p.natDegree*r))
      =ᵐ[volume.restrict (Ioi R)]
        (fun r => (s/s^p.natDegree)*twoRayRelativeDensity p r) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact twoRayRelativeDensity_scaleRoots p hn s r hs (hR.trans hr)
  rw [← integrableOn_Ioi_comp_mul_left_iff _ R (pow_pos hs p.natDegree)]
  unfold IntegrableOn
  rw [integrable_congr he]
  exact integrable_const_mul_iff (isUnit_iff_ne_zero.mpr
    (div_ne_zero hs.ne' (pow_ne_zero _ hs.ne'))) (twoRayRelativeDensity p)
end EHP
end
end
