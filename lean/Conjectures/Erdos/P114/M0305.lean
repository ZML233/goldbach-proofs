import Conjectures.Erdos.P114.M0297
import Conjectures.Erdos.P114.M0139
noncomputable section
open Polynomial Filter
open scoped Topology
namespace EHP
theorem coeff_comp_eq_sum_of_degree_le (p q : ℂ[X]) (d j : ℕ) (hp : p.natDegree ≤ d) :
    (p.comp q).coeff j = ∑ i ∈ Finset.range (d + 1), p.coeff i * (q ^ i).coeff j := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow' (hp.trans_lt (Nat.lt_succ_self d))]
  simp only [sum_comp, mul_comp, C_comp, pow_comp, X_comp, finsetSum_coeff, coeff_C_mul]
theorem tendsto_coeff_comp_fixed (P : ℕ → ℂ[X]) (p q : ℂ[X]) (d : ℕ)
    (hP : ∀ k, (P k).natDegree ≤ d) (hp : p.natDegree ≤ d)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j))) (j : ℕ) :
    Tendsto (fun k => ((P k).comp q).coeff j) atTop (𝓝 ((p.comp q).coeff j)) := by
  simp_rw [coeff_comp_eq_sum_of_degree_le _ q d j (hP _),
    coeff_comp_eq_sum_of_degree_le p q d j hp]
  exact tendsto_finsetSum _ (fun i _ => (hc i).mul tendsto_const_nhds)
theorem tendsto_circleSlice_coeff (P : ℕ → ℂ[X]) (p : ℂ[X]) (d : ℕ)
    (hP : ∀ k, (P k).natDegree ≤ d) (hp : p.natDegree ≤ d)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (u : ℂ) (h : ℝ) (j : ℕ) :
    Tendsto (fun k => (circleSlice (P k) u h).coeff j) atTop
      (𝓝 ((circleSlice p u h).coeff j)) := by
  let q := C u * X + C (u * (h : ℂ) * Complex.I)
  have hr (i : ℕ) := Complex.continuous_re.tendsto ((p.comp q).coeff i) |>.comp
    (tendsto_coeff_comp_fixed P p q d hP hp hc i)
  have hi (i : ℕ) := Complex.continuous_im.tendsto ((p.comp q).coeff i) |>.comp
    (tendsto_coeff_comp_fixed P p q d hP hp hc i)
  simp only [circleSlice, pow_two, coeff_sub, coeff_add, coeff_mul,
    realPart_coeff, imaginaryPart_coeff]
  apply Filter.Tendsto.sub _ tendsto_const_nhds
  apply Filter.Tendsto.add
  · exact tendsto_finsetSum _ (fun k _ => (hr k.1).mul (hr k.2))
  · exact tendsto_finsetSum _ (fun k _ => (hi k.1).mul (hi k.2))
end EHP
