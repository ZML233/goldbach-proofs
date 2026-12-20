import Conjectures.Erdos.P114.M0107
import Conjectures.Erdos.P114.M0142
noncomputable section
open Metric Set
namespace EHP
theorem autonomous_flow_add (V : ℂ → ℂ) (Φ : ℂ → ℂ → ℂ)
    (U : Set ℂ) (hV : AnalyticOnNhd ℂ V U) (R : ℝ)
    (h0 : ∀ z ∈ U, Φ 0 z = z)
    (hflow : ∀ z ∈ U, ∀ t ∈ ball (0 : ℂ) R,
      HasDerivAt (fun u => Φ u z) (V (Φ t z)) t)
    (s t z : ℂ) (hs : s ∈ ball (0 : ℂ) R) (ht : t ∈ ball (0 : ℂ) R)
    (hst : t + s ∈ ball (0 : ℂ) R) (hz : z ∈ U) (hsz : Φ s z ∈ U) :
    Φ t (Φ s z) = Φ (t + s) z := by
  let T : Set ℂ := ball (0 : ℂ) R ∩ ball (-s) R
  have hR : 0 < R := lt_of_le_of_lt (dist_nonneg : 0 ≤ dist s 0) hs
  have hT0 : (0 : ℂ) ∈ T := by
    refine ⟨mem_ball_self hR, ?_⟩
    simpa only [mem_ball, dist_eq_norm, zero_sub, neg_neg, sub_zero] using hs
  have hTt : t ∈ T := by
    refine ⟨ht, ?_⟩
    simpa only [mem_ball, dist_eq_norm, sub_neg_eq_add, sub_zero] using hst
  have hshift (u : ℂ) (hu : u ∈ T) : u + s ∈ ball (0 : ℂ) R := by
    simpa only [mem_ball, dist_eq_norm, sub_neg_eq_add, sub_zero] using hu.2
  apply holomorphic_ode_unique V (Φ s z) (hV _ hsz)
    (fun u => Φ u (Φ s z)) (fun u => Φ (u + s) z) T
    (isOpen_ball.inter isOpen_ball)
    ((convex_ball (0 : ℂ) R).inter (convex_ball (-s) R)).isPreconnected
    hT0 (fun u hu => hflow _ hsz u hu.1) _ (h0 _ hsz) (by rw [zero_add]) hTt
  intro u hu
  simpa only [mul_one] using!
    (hflow z hz (u + s) (hshift u hu)).comp u ((hasDerivAt_id u).add_const s)
theorem autonomous_flow_inverse (V : ℂ → ℂ) (Φ : ℂ → ℂ → ℂ)
    (U : Set ℂ) (hV : AnalyticOnNhd ℂ V U) (R : ℝ)
    (h0 : ∀ z ∈ U, Φ 0 z = z)
    (hflow : ∀ z ∈ U, ∀ t ∈ ball (0 : ℂ) R,
      HasDerivAt (fun u => Φ u z) (V (Φ t z)) t)
    (t z : ℂ) (ht : t ∈ ball (0 : ℂ) R) (hz : z ∈ U) (htz : Φ (-t) z ∈ U) :
    Φ t (Φ (-t) z) = z := by
  have hR : 0 < R := lt_of_le_of_lt (dist_nonneg : 0 ≤ dist t 0) ht
  have hneg : -t ∈ ball (0 : ℂ) R := by simpa only [mem_ball, dist_zero_right, norm_neg] using ht
  have H := autonomous_flow_add V Φ U hV R h0 hflow (-t) t z hneg ht
    (by simpa only [add_neg_cancel] using mem_ball_self hR) hz htz
  simpa only [add_neg_cancel, h0 z hz] using H
end EHP
