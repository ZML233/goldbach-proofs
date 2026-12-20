import Conjectures.Erdos.P114.M0259
noncomputable section
open Polynomial Complex Set Metric
open scoped Topology
namespace EHP
theorem mobius_flow_restart (n : ℕ) (hn : 2 ≤ n) (F H : ℂ → ℂ[X])
    (hF : ∀ β ∈ ball (0:ℂ) 1, (F β).Monic ∧ (F β).natDegree = n)
    (hH : ∀ β ∈ ball (0:ℂ) 1, (H β).Monic ∧ (H β).natDegree = n)
    (hdF : ∀ j β, β ∈ ball (0:ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hdH : ∀ j β, β ∈ ball (0:ℂ) 1 → HasDerivAt (fun t => (H t).coeff j)
      ((deformationRemainder (H β)).coeff j) β)
    (b : ℂ) (hb : ‖b‖ < 1) (hinit : F 0 = H (-b)) : F b = H 0 := by
  let U : Set ℂ := ball 0 1 ∩ ball b 1
  have hU : IsOpen U := isOpen_ball.inter isOpen_ball
  have hUc : IsPreconnected U := ((convex_ball (0:ℂ) 1).inter (convex_ball b 1)).isPreconnected
  have h0 : (0:ℂ) ∈ U := ⟨mem_ball_self zero_lt_one, by simpa only [mem_ball, dist_zero_left] using hb⟩
  have hbU : b ∈ U := ⟨by simpa only [mem_ball, dist_zero_right] using hb, mem_ball_self zero_lt_one⟩
  have hshift (z : ℂ) (hz : z ∈ U) : z-b ∈ ball (0:ℂ) 1 := by
    simpa only [mem_ball, dist_zero_right, dist_eq_norm, sub_zero] using hz.2
  have he := polynomial_flows_unique n (by omega) (X^2) F (fun z => H (z-b)) U hU hUc h0
    (fun z hz => hF z hz.1) (fun z hz => hH (z-b) (hshift z hz))
    (fun j z hz => by
      simpa only [targetRemainder, pow_comp, X_comp, deformationRemainder] using hdF j z hz.1)
    (by
      intro j z hz
      have hh := (hdH j (z-b) (hshift z hz)).comp z ((hasDerivAt_id z).sub_const b)
      simpa only [Function.comp_def, id_eq, mul_one, targetRemainder, pow_comp, X_comp,
        deformationRemainder] using! hh)
    (by simpa only [zero_sub] using hinit)
  simpa only [sub_self] using he hbU
end EHP
