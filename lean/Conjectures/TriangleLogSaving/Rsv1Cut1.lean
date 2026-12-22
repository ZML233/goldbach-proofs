import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.Deriv.Star

namespace Rsv
open scoped Topology ComplexConjugate

def IsLogGamma (G : ℂ → ℂ) : Prop :=
  G (1 / 4) = (Real.log ‖Complex.Gamma (1 / 4)‖ : ℂ) ∧
  ∀ w : ℂ, 0 < w.re → DifferentiableAt ℂ G w ∧ Complex.exp (G w) = Complex.Gamma w
noncomputable def th (G : ℂ → ℂ) : ℂ → ℂ :=
  fun z => (G (1 / 4 + Complex.I * z / 2) - G (1 / 4 - Complex.I * z / 2)) / (2 * Complex.I)
    - z * (Real.log Real.pi : ℂ) / 2

theorem existG : ∃ G : ℂ → ℂ, IsLogGamma G := by
  let S := {z : ℂ | 0 < z.re}
  have ho : IsOpen S := isOpen_lt continuous_const Complex.continuous_re
  have hq : (1 / 4 : ℂ) ∈ S := by change 0 < (1 / 4 : ℂ).re; norm_num
  have : ContractibleSpace S := (convex_halfSpace_re_gt 0).contractibleSpace ⟨_, hq⟩
  have hd : ∀ w ∈ S, DifferentiableAt ℂ Complex.Gamma w := by
    intro w hw
    apply Complex.differentiableAt_Gamma
    intro m hm
    change 0 < w.re at hw
    rw [hm, Complex.neg_re, Complex.natCast_re] at hw
    exact (not_lt_of_ge (neg_nonpos.mpr (Nat.cast_nonneg m))) hw
  obtain ⟨f, hf, he⟩ := Complex.exists_continuousOn_eqOn_exp_comp
    (show IsSimplyConnected S from inferInstanceAs (SimplyConnectedSpace S)) ho
    (show ContinuousOn Complex.Gamma S from fun w hw => (hd w hw).continuousAt.continuousWithinAt)
    (by rintro ⟨w, hw, h⟩; exact Complex.Gamma_ne_zero_of_re_pos hw h)
  have he' : ∀ w ∈ S, Complex.exp (f w) = Complex.Gamma w := fun _ hw => he hw
  refine ⟨fun w => f w - f (1 / 4) + (Real.log ‖Complex.Gamma (1 / 4)‖ : ℂ), by simp, ?_⟩
  intro w hw
  constructor
  · suffices hf' : DifferentiableAt ℂ f w from (hf'.sub_const _).add_const _
    have hcont : ContinuousAt (fun z => (f z - f w).im) w :=
      Complex.continuous_im.continuousAt.comp ((hf.continuousAt (ho.mem_nhds hw)).sub continuousAt_const)
    have hm := hcont.eventually (isOpen_Ioo.mem_nhds (show (f w - f w).im ∈
      Set.Ioo (-Real.pi) Real.pi by simp [Real.pi_pos]))
    refine DifferentiableAt.congr_of_eventuallyEq
      (((hd w hw).div_const (Complex.Gamma w)).clog (by
        simp [div_self (Complex.Gamma_ne_zero_of_re_pos hw)]) |>.add_const (f w)) ?_
    filter_upwards [hm, ho.mem_nhds (show w ∈ S from hw)] with z hz hzs
    change f z = Complex.log (Complex.Gamma z / Complex.Gamma w) + f w
    rw [← he' z hzs, ← he' w hw, ← Complex.exp_sub, Complex.log_exp hz.1 hz.2.le, sub_add_cancel]
  · have ha : Complex.exp (Real.log ‖Complex.Gamma (1 / 4)‖ : ℂ) = Complex.Gamma (1 / 4) := by
      have hp : 0 < Real.Gamma (1 / 4) := Real.Gamma_pos_of_pos (by norm_num)
      rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num, Complex.Gamma_ofReal,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp, ← Complex.ofReal_exp, Real.exp_log hp]
    rw [Complex.exp_add, Complex.exp_sub, he' w hw, he' _ hq, ha,
      div_mul_cancel₀ _ (Complex.Gamma_ne_zero_of_re_pos hq)]

theorem uniqueG (G₁ G₂ : ℂ → ℂ) (h₁ : IsLogGamma G₁) (h₂ : IsLogGamma G₂)
    (w : ℂ) (hw : 0 < w.re) : G₁ w = G₂ w := by
  let S := {z : ℂ | 0 < z.re}
  have ho : IsOpen S := isOpen_lt continuous_const Complex.continuous_re
  have hc : IsPreconnected S := (convex_halfSpace_re_gt 0).isPreconnected
  have hf : DifferentiableOn ℂ G₁ S :=
    fun z hz => (h₁.2 z hz).1.differentiableWithinAt
  have hg : DifferentiableOn ℂ G₂ S :=
    fun z hz => (h₂.2 z hz).1.differentiableWithinAt
  have he (z : ℂ) (hz : z ∈ S) : Complex.exp (G₁ z) = Complex.exp (G₂ z) :=
    (h₁.2 z hz).2.trans (h₂.2 z hz).2.symm
  have hd : S.EqOn (deriv G₁) (deriv G₂) := by
    intro z hz
    have hp : (fun t => Complex.exp (G₁ t)) =ᶠ[𝓝 z] (fun t => Complex.exp (G₂ t)) :=
      Filter.eventually_of_mem (ho.mem_nhds hz) fun t ht => he t ht
    have h := hp.deriv_eq
    rw [deriv_cexp (h₁.2 z hz).1,deriv_cexp (h₂.2 z hz).1,he z hz] at h
    exact mul_left_cancel₀ (Complex.exp_ne_zero _) h
  have hq : (1 / 4 : ℂ) ∈ S := by
    change 0 < (1 / 4 : ℂ).re
    norm_num [Complex.div_re]
  exact ho.eqOn_of_deriv_eq hc hf hg hd hq (h₁.1.trans h₂.1.symm) hw


theorem theta_analytic (G : ℂ → ℂ) (h : IsLogGamma G) (z : ℂ) (hz : |z.im| < 1/2) :
    AnalyticAt ℂ (th G) z := by
  have ho : IsOpen {w : ℂ | |w.im| < 1/2} :=
    isOpen_lt Complex.continuous_im.abs continuous_const
  refine DifferentiableOn.analyticAt ?_ (ho.mem_nhds hz)
  intro w hw
  obtain ⟨hl, hu⟩ := abs_lt.mp (show |w.im| < 1/2 from hw)
  have hp : 0 < (1 / 4 + Complex.I * w / 2).re := by
    simp [Complex.mul_re]
    linarith
  have hm : 0 < (1 / 4 - Complex.I * w / 2).re := by
    simp [Complex.mul_re]
    linarith
  have h₁ : DifferentiableAt ℂ (fun v : ℂ => G (1 / 4 + Complex.I * v / 2)) w :=
    (h.2 _ hp).1.comp w (f := fun v : ℂ => 1 / 4 + Complex.I * v / 2) (by fun_prop)
  have h₂ : DifferentiableAt ℂ (fun v : ℂ => G (1 / 4 - Complex.I * v / 2)) w :=
    (h.2 _ hm).1.comp w (f := fun v : ℂ => 1 / 4 - Complex.I * v / 2) (by fun_prop)
  exact ((((h₁.sub h₂).div_const (2 * Complex.I)).sub
    ((differentiableAt_id.mul_const (Real.log Real.pi : ℂ)).div_const 2))).differentiableWithinAt

theorem theta_real (G : ℂ → ℂ) (h : IsLogGamma G) (x : ℝ) : (th G (x : ℂ)).im = 0 := by
  have hj : IsLogGamma (conj ∘ G ∘ conj) := by
    constructor
    · simp only [Function.comp_apply, map_div₀, map_one, map_ofNat, h.1, Complex.conj_ofReal]
    · intro w hw
      obtain ⟨hd,he⟩ := h.2 (conj w) (by simpa using hw)
      refine ⟨differentiableAt_conj_conj_iff.mpr hd, ?_⟩
      change Complex.exp (conj (G (conj w))) = _
      rw [Complex.exp_conj, he, Complex.Gamma_conj, starRingEnd_self_apply]
  have heq : conj (G (1 / 4 - Complex.I * (x:ℂ) / 2)) =
      G (1 / 4 + Complex.I * (x:ℂ) / 2) := by
    have hh := uniqueG _ G hj h (1 / 4 + Complex.I * (x:ℂ) / 2) (by norm_num)
    simpa only [Function.comp_apply, map_add, map_mul, map_div₀, map_one, map_ofNat,
      Complex.conj_I, Complex.conj_ofReal, neg_mul, neg_div, sub_eq_add_neg] using hh
  have heq' : conj (G (1 / 4 + Complex.I * (x:ℂ) / 2)) =
      G (1 / 4 - Complex.I * (x:ℂ) / 2) := by
    rw [← heq, starRingEnd_self_apply]
  apply Complex.conj_eq_iff_im.mp
  unfold th
  rw [map_sub, map_div₀, map_sub, heq', heq]
  simp only [map_mul, map_div₀, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
  rw [mul_neg, div_neg, ← neg_div, neg_sub]

end Rsv

theorem Conjectures.TriangleLogSaving.Rsv1Cut1 : (
let IsLogGamma (G : ℂ → ℂ) : Prop :=
  G (1 / 4) = (Real.log ‖Complex.Gamma (1 / 4)‖ : ℂ) ∧
  ∀ w : ℂ, 0 < w.re → DifferentiableAt ℂ G w ∧ Complex.exp (G w) = Complex.Gamma w
let th (G : ℂ → ℂ) : ℂ → ℂ :=
  fun z => (G (1 / 4 + Complex.I * z / 2) - G (1 / 4 - Complex.I * z / 2)) / (2 * Complex.I)
    - z * (Real.log Real.pi : ℂ) / 2
(∃ G : ℂ → ℂ, IsLogGamma G) ∧
(∀ G₁ G₂ : ℂ → ℂ, IsLogGamma G₁ → IsLogGamma G₂ →
  ∀ w : ℂ, 0 < w.re → G₁ w = G₂ w) ∧
(∀ G : ℂ → ℂ, IsLogGamma G →
  (∀ z : ℂ, |z.im| < 1 / 2 → AnalyticAt ℂ (th G) z) ∧
  (∀ x : ℝ, (th G (x : ℂ)).im = 0))) := by
  intro IsLogGamma th
  exact ⟨Rsv.existG, Rsv.uniqueG, fun G h => ⟨Rsv.theta_analytic G h, Rsv.theta_real G h⟩⟩
