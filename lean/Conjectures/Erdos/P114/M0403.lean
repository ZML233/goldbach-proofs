import Conjectures.Erdos.P114.M0398
import Mathlib.Topology.Order.LocalExtr
noncomputable section
open Polynomial Set Filter
open scoped Topology
namespace EHP
theorem critical_values_on_unit_circle_of_local_maximal
    (n : ℕ) (hn : 2 ≤ n) (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = n)
    (hc : IsCentered p)
    (hmax : IsLocalMaxOn (fun a : Fin n → ℂ => length (monicFromCoefficients n a))
      {a | IsCentered (monicFromCoefficients n a)} (Polynomial.toFn n p)) :
    ∀ v ∈ criticalValues p, ‖v‖ = 1 := by
  have hrec := monicFromCoefficients_toFn_of_degree p n hp hd
  have hnear : ∀ᶠ a in 𝓝 (Polynomial.toFn n p),
      IsCentered (monicFromCoefficients n a) →
        length (monicFromCoefficients n a) ≤ length p := by
    change ∀ᶠ a in 𝓝[{a | IsCentered (monicFromCoefficients n a)}] (Polynomial.toFn n p),
      length (monicFromCoefficients n a) ≤ length (monicFromCoefficients n (Polynomial.toFn n p)) at hmax
    simpa only [hrec, Set.mem_ofPred_eq] using eventually_nhdsWithin_iff.mp hmax
  rintro v ⟨ζ, hζ, rfl⟩
  by_contra hoff
  obtain ⟨q, hq, hdq, hcq, hs, hlong⟩ := exists_longer_centered_near_of_off_circle_critical
    n hn p hp hd hc ζ hζ hoff
      {a | IsCentered (monicFromCoefficients n a) →
        length (monicFromCoefficients n a) ≤ length p} hnear
  have hrecq := monicFromCoefficients_toFn_of_degree q n hq hdq
  have hle : length q ≤ length p := by
    simpa only [hrecq] using hs (by simpa only [hrecq] using hcq)
  exact (not_lt_of_ge hle) hlong
end EHP
