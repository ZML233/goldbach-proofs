import Conjectures.Erdos.P114.M0293
noncomputable section
open Metric Set Filter
open scoped Topology
namespace EHP
theorem scalar_flow_differentiableAt_regular (V : ℂ → ℂ) (Φ : ℂ → ℂ → ℂ)
    (U : Set ℂ) (hU : IsOpen U) (R : ℝ) (hR : 0 < R)
    (hV : AnalyticOnNhd ℂ V U)
    (h0 : ∀ z ∈ U, Φ 0 z = z)
    (hflow : ∀ z ∈ U, ∀ t ∈ ball (0 : ℂ) R,
      HasDerivAt (fun s => Φ s z) (V (Φ t z)) t)
    (β z : ℂ) (hβ : β ∈ ball (0 : ℂ) R) (hz : z ∈ U) (hne : V z ≠ 0) :
    DifferentiableAt ℂ (Φ β) z := by
  let f : ℂ → ℂ := fun t => Φ t z
  have hfa : AnalyticOnNhd ℂ f (ball (0 : ℂ) R) :=
    (show DifferentiableOn ℂ f (ball (0 : ℂ) R) from
      fun t ht => (hflow z hz t ht).differentiableAt.differentiableWithinAt).analyticOnNhd isOpen_ball
  have hf0 : f 0 = z := h0 z hz
  have hd0 : deriv f 0 = V z := by
    simpa only [f, h0 z hz] using (hflow z hz 0 (mem_ball_self hR)).deriv
  have hs : HasStrictDerivAt f (V z) 0 := by
    simpa only [hd0] using (hfa 0 (mem_ball_self hR)).hasStrictDerivAt
  let g : ℂ → ℂ := hs.localInverse f (V z) 0 hne
  have hg : HasStrictDerivAt g (V z)⁻¹ z := by
    simpa only [hf0] using hs.to_localInverse hne
  have hg0 : g z = 0 := by
    simpa only [hf0] using hs.eventually_left_inverse hne |>.self_of_nhds
  have hright : ∀ᶠ w in 𝓝 z, f (g w) = w := by
    simpa only [hf0] using hs.eventually_right_inverse hne
  have hgsmall : ∀ᶠ w in 𝓝 z, g w ∈ ball (0 : ℂ) R := by
    apply hg.hasDerivAt.continuousAt.tendsto.eventually
    change ball (0 : ℂ) R ∈ 𝓝 (g z)
    rw [hg0]
    exact isOpen_ball.mem_nhds (mem_ball_self hR)
  have hβgsmall : ∀ᶠ w in 𝓝 z, β + g w ∈ ball (0 : ℂ) R := by
    apply (continuousAt_const.add hg.hasDerivAt.continuousAt).tendsto.eventually
    change ball (0 : ℂ) R ∈ 𝓝 (β + g z)
    simpa only [hg0, add_zero] using isOpen_ball.mem_nhds hβ
  have heq : Φ β =ᶠ[𝓝 z] fun w => f (β + g w) := by
    filter_upwards [hU.mem_nhds hz, hright, hgsmall, hβgsmall] with w hw hr hgs hβgs
    let α := g w
    let T : Set ℂ := ball (0 : ℂ) R ∩ ball (-α) R
    have hT : IsOpen T := isOpen_ball.inter isOpen_ball
    have hTc : IsPreconnected T :=
      ((convex_ball (0 : ℂ) R).inter (convex_ball (-α) R)).isPreconnected
    have hT0 : (0 : ℂ) ∈ T := by
      refine ⟨mem_ball_self hR, ?_⟩
      simpa only [mem_ball, dist_eq_norm, zero_sub, neg_neg, α, sub_zero] using hgs
    have hTβ : β ∈ T := by
      refine ⟨hβ, ?_⟩
      simpa only [mem_ball, dist_eq_norm, sub_neg_eq_add, α, sub_zero] using hβgs
    have hshift (t : ℂ) (ht : t ∈ T) : t + α ∈ ball (0 : ℂ) R := by
      simpa only [mem_ball, dist_eq_norm, sub_neg_eq_add, sub_zero] using ht.2
    have H := holomorphic_ode_unique V w (hV w hw)
      (fun t => Φ t w) (fun t => f (t + α)) T hT hTc hT0
      (fun t ht => hflow w hw t ht.1) (fun t ht => by
        simpa only [mul_one] using!
          (hflow z hz (t + α) (hshift t ht)).comp t ((hasDerivAt_id t).add_const α))
      (h0 w hw) (by simpa only [zero_add, α] using hr)
    simpa only [α, add_comm] using H hTβ
  have H : DifferentiableAt ℂ (fun w => f (β + g w)) z := by
    have hf : DifferentiableAt ℂ f (β + g z) := by
      simpa only [hg0, add_zero] using (hfa β hβ).differentiableAt
    exact hf.comp z (hg.hasDerivAt.const_add β).differentiableAt
  exact H.congr_of_eventuallyEq heq
theorem scalar_flow_analyticOnNhd (V : ℂ → ℂ) (Φ : ℂ → ℂ → ℂ)
    (U : Set ℂ) (hU : IsOpen U) (R : ℝ) (hR : 0 < R)
    (hV : AnalyticOnNhd ℂ V U)
    (h0 : ∀ z ∈ U, Φ 0 z = z)
    (hflow : ∀ z ∈ U, ∀ t ∈ ball (0 : ℂ) R,
      HasDerivAt (fun s => Φ s z) (V (Φ t z)) t)
    (hzeros : {z ∈ U | V z = 0}.Countable)
    (β : ℂ) (hβ : β ∈ ball (0 : ℂ) R) (hc : ContinuousOn (Φ β) U) :
    AnalyticOnNhd ℂ (Φ β) U := by
  apply analyticOnNhd_of_continuous_differentiable_off_countable (Φ β) U
    {z ∈ U | V z = 0} hU hzeros hc
  intro z hz
  exact scalar_flow_differentiableAt_regular V Φ U hU R hR hV h0 hflow β z hβ hz.1
    (fun H => hz.2 ⟨hz.1, H⟩)
end EHP
