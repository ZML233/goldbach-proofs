import Conjectures.Erdos.P114.M0228
import Conjectures.Erdos.P114.M0217
noncomputable section
open Polynomial Complex Filter Metric Set Asymptotics
open scoped Topology
namespace EHP
theorem exterior_inverse_level_image (p : ℂ[X]) (hn : 0 < p.natDegree)
    (f : ℂ → ℂ) (hinj : InjOn f {w : ℂ | 1 < ‖w‖})
    (hpower : ∀ w, 1 < ‖w‖ → p.eval (f w) = w ^ p.natDegree)
    (r : ℝ) (hr : 1 < r) :
    {z : ℂ | ‖p.eval z‖ = r ^ p.natDegree} = f '' sphere (0 : ℂ) r := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hi : InjOn f {w : ℂ | r ≤ ‖w‖} := hinj.mono (fun _ hw => hr.trans_le hw)
  have hpw : ∀ w, r ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree :=
    fun w hw => hpower w (hr.trans_le hw)
  ext z
  constructor
  · intro hz
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (p.eval z) hn
    have hnorm : ‖w‖ ^ p.natDegree = r ^ p.natDegree := by
      rw [← norm_pow, hw]
      exact hz
    have hwr : ‖w‖ = r := le_antisymm
      (le_of_pow_le_pow_left₀ hn.ne' hr0.le hnorm.le)
      (le_of_pow_le_pow_left₀ hn.ne' (norm_nonneg w) hnorm.ge)
    have hzfiber : z ∈ {z : ℂ | p.eval z = w ^ p.natDegree} := hw.symm
    rw [exterior_inverse_fiber p hn f r hr0 hi hpw w hwr.ge] at hzfiber
    obtain ⟨u, hu, hzu⟩ := hzfiber
    have hunorm := Complex.norm_eq_one_of_pow_eq_one ((mem_nthRootsFinset hn 1).mp hu) hn.ne'
    refine ⟨u * w, ?_, hzu⟩
    simp only [mem_sphere, dist_zero_right, norm_mul, hunorm, one_mul, hwr]
  · rintro ⟨w, hw, rfl⟩
    have hwr : ‖w‖ = r := by simpa only [mem_sphere, dist_zero_right] using hw
    change ‖p.eval (f w)‖ = r ^ p.natDegree
    rw [hpower w (by simpa only [hwr] using hr), norm_pow, hwr]
theorem exterior_multiplier_asymptotics (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (hcenter : IsCentered p) (g : ℂ → ℂ) (hg0 : g 0 = 1)
    (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1) :
    (fun w => inverseFromMultiplier g w - w) =O[Bornology.cobounded ℂ] (fun w : ℂ => w⁻¹) ∧
    (fun w => deriv (inverseFromMultiplier g) w - 1) =O[Bornology.cobounded ℂ]
      (fun w : ℂ => (w⁻¹)^2) := by
  obtain ⟨A, hAa, hA⟩ := exterior_multiplier_centered_remainder p hp hn hcenter g hg0 hga hg
  have hi : Tendsto (fun w : ℂ => w⁻¹) (Bornology.cobounded ℂ) (𝓝 0) := tendsto_inv₀_cobounded
  have hne : ∀ᶠ w : ℂ in Bornology.cobounded ℂ, w ≠ 0 :=
    eventually_ne_of_tendsto_norm_atTop tendsto_norm_cobounded_atTop 0
  have heq : ∀ᶠ w : ℂ in Bornology.cobounded ℂ,
      inverseFromMultiplier g =ᶠ[𝓝 w] inverseFromRemainder A := by
    filter_upwards [hi.eventually (eventually_eventually_nhds.mpr hA), hne] with w hw hw0
    have hlocal := (continuousAt_inv₀ hw0).tendsto.eventually hw
    filter_upwards [hlocal, eventually_ne_nhds hw0] with u hu hu0
    simp only [inverseFromMultiplier, inverseFromRemainder, hu]
    field_simp
  have hO := inverseFromRemainder_asymptotics A hAa
  constructor
  · apply hO.1.congr' _ (Filter.Eventually.of_forall fun _ => rfl)
    filter_upwards [heq] with w hw
    rw [hw.self_of_nhds]
  · apply hO.2.congr' _ (Filter.Eventually.of_forall fun _ => rfl)
    filter_upwards [heq] with w hw
    rw [hw.deriv_eq]
end EHP
