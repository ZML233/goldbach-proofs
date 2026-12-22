import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Ld
open Metric

theorem primitive {f : ℂ → ℂ} {a : ℂ} {R M : ℝ} (hr : 0 < R)
    (hd : DifferentiableOn ℂ f (Metric.ball a (4*R)))
    (hn : ∀ w ∈ Metric.ball a (4*R), f w ≠ 0)
    (hb : ∀ w ∈ Metric.ball a (4*R), ‖f w‖ ≤ ‖f a‖ * Real.exp M) :
    ∃ g : ℂ → ℂ, g a = 0 ∧
      (∀ w ∈ Metric.ball a (4*R), HasDerivAt g (logDeriv f w) w) ∧
      (∀ w ∈ Metric.ball a (4*R), (g w).re ≤ M) := by
  have ha : a ∈ ball a (4*R) := mem_ball_self (mul_pos (by norm_num) hr)
  have hlog : DifferentiableOn ℂ (logDeriv f) (ball a (4*R)) :=
    (hd.deriv isOpen_ball).div hd hn
  obtain ⟨g,hga,hg⟩ := hlog.isExactOn_ball.with_val_at a 0
  refine ⟨g,hga,hg,?_⟩
  let e : ℂ → ℂ := fun w => Complex.exp (g w)
  have he : DifferentiableOn ℂ e (ball a (4*R)) :=
    fun w hw => (hg w hw).cexp.differentiableAt.differentiableWithinAt
  have hz : ∀ w ∈ ball a (4*R), e w ≠ 0 := fun _ _ => Complex.exp_ne_zero _
  have heq : Set.EqOn (logDeriv f) (logDeriv e) (ball a (4*R)) := by
    intro w hw
    rw [logDeriv_apply e, show deriv e w = e w * logDeriv f w from (hg w hw).cexp.deriv]
    exact (mul_div_cancel_left₀ _ (hz w hw)).symm
  obtain ⟨c,_,hc⟩ := (logDeriv_eqOn_iff hd he isOpen_ball
    (convex_ball a (4*R)).isPreconnected hz hn).mp heq
  have hca : f a = c := by simpa [e,hga] using hc ha
  intro w hw
  have hfw : f w = f a * Complex.exp (g w) := by
    rw [hca]
    exact hc hw
  have hbw := hb w hw
  rw [hfw,norm_mul,Complex.norm_exp] at hbw
  exact Real.exp_le_exp.mp (le_of_mul_le_mul_left hbw (norm_pos_iff.mpr (hn a ha)))
end Ld

namespace Ld

theorem borel {g : ℂ → ℂ} {a : ℂ} {R M : ℝ} (hr : 0 < R) (hm : 0 < M)
    (hd : DifferentiableOn ℂ g (Metric.ball a (4*R))) (h0 : g a = 0)
    (hb : ∀ w ∈ Metric.ball a (4*R), (g w).re ≤ M) :
    ∀ w ∈ Metric.ball a (3*R), ‖g w‖ ≤ 6*M := by
  intro w hw
  have hw' : ‖w - a‖ < 3*R := by rwa [Metric.mem_ball, dist_eq_norm] at hw
  have hm' : Set.MapsTo (fun z : ℂ => z+a) (Metric.ball 0 (4*R)) (Metric.ball a (4*R)) := by
    intro z hz
    simpa only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right, sub_zero] using hz
  have hd' : DifferentiableOn ℂ (fun z => g (z+a)) (Metric.ball 0 (4*R)) :=
    hd.comp (differentiableOn_id.add_const a) hm'
  have hw4 : w-a ∈ Metric.ball (0:ℂ) (4*R) := by
    rw [Metric.mem_ball,dist_eq_norm,sub_zero]
    linarith
  have h := Complex.borelCaratheodory_zero hm hd' (fun z hz => hb _ (hm' hz))
    (by linarith) hw4 (by simpa using h0)
  rw [sub_add_cancel] at h
  refine h.trans ((div_le_iff₀ (by linarith : 0 < 4*R - ‖w-a‖)).mpr ?_)
  linarith only [mul_lt_mul_of_pos_left hw' hm]

end Ld

namespace Ld
theorem cauchy {g : ℂ → ℂ} {a : ℂ} {R M : ℝ} (hr : 0 < R)
    (hd : DifferentiableOn ℂ g (Metric.ball a (4*R)))
    (hb : ∀ w ∈ Metric.ball a (3*R), ‖g w‖ ≤ 6*M) :
    ∀ w ∈ Metric.ball a (2*R), ‖deriv g w‖ ≤ 6*M/R := by
  intro w hw
  have hsub : Metric.closedBall w R ⊆ Metric.ball a (3*R) := by
    intro z hz
    exact Metric.mem_ball.mpr ((dist_triangle z w a).trans_lt (by
      linarith [Metric.mem_ball.mp hw, Metric.mem_closedBall.mp hz]))
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
    (hd.diffContOnCl_ball (hsub.trans (Metric.ball_subset_ball (by linarith))))
    (fun z hz => hb z (hsub (Metric.sphere_subset_closedBall hz)))
end Ld


namespace Ld
theorem schwarz {g : ℂ → ℂ} {a z : ℂ} {R M : ℝ}
    (hr : 0 < R) (hm : 0 < M) (hd : DifferentiableOn ℂ g (Metric.ball a (2*R)))
    (hb : ∀ w ∈ Metric.ball a (2*R), ‖g w‖ ≤ 6*M/R) (hz : dist z a < R) :
    dist (g z) (g a) ≤ 8*M/R^2 * dist z a := by
  have hmap : Set.MapsTo g (Metric.ball a (2*R)) (Metric.closedBall (g a) (16*M/R)) := by
    intro w hw
    rw [Metric.mem_closedBall, dist_eq_norm_sub]
    refine (norm_sub_le _ _).trans ((add_le_add (hb w hw)
      (hb a (Metric.mem_ball_self (by positivity)))).trans ?_)
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hr.le
  have hz' : z ∈ Metric.ball a (2*R) := Metric.mem_ball.mpr (by linarith)
  have he : (16*M/R)/(2*R) = 8*M/R^2 := by field_simp <;> ring
  exact (Complex.dist_le_div_mul_dist_of_mapsTo_ball hd hmap hz').trans_eq
    (congrArg (fun t => t * dist z a) he)
end Ld

open Ld Finset in
set_option maxHeartbeats 2000000 in
theorem Conjectures.Bsd.ClosureLogDerivDist : (by classical exact ∀ {f : ℂ → ℂ} {a z : ℂ} {R M : ℝ}, 0 < R → 0 < M → DifferentiableOn ℂ f (Metric.ball a (4 * R)) → (∀ w ∈ Metric.ball a (4 * R), f w ≠ 0) → (∀ w ∈ Metric.ball a (4 * R), ‖f w‖ ≤ ‖f a‖ * Real.exp M) → dist z a < R → dist (logDeriv f z) (logDeriv f a) ≤ 8 * M / R ^ 2 * dist z a) := by
  classical
  intro f a z R M hr hm hd hn hb hz
  obtain ⟨g,h0,hg,he⟩ := Ld.primitive hr hd hn hb
  have hgd : DifferentiableOn ℂ g (Metric.ball a (4*R)) :=
    fun w h => (hg w h).differentiableAt.differentiableWithinAt
  have bd := Ld.borel hr hm hgd h0 he
  have bc := Ld.cauchy hr hgd bd
  have dd : DifferentiableOn ℂ (deriv g) (Metric.ball a (2*R)) :=
    (hgd.deriv Metric.isOpen_ball).mono (Metric.ball_subset_ball (by linarith))
  have result := Ld.schwarz hr hm dd bc hz
  rw [(hg z (Metric.mem_ball.mpr (by linarith))).deriv,
      (hg a (Metric.mem_ball_self (by positivity))).deriv] at result
  exact result
