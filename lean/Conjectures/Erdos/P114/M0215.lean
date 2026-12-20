import Conjectures.Erdos.P114.M0208
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
noncomputable section
open Polynomial Set Filter
open scoped Topology
namespace EHP
theorem sourceSqrtJet_iteratedDeriv (n : ℕ) (Q : ℂ → ℂ[X]) (U : Set ℂ)
    (hU : IsOpen U) (hdeg : ∀ t ∈ U, (Q t).natDegree ≤ n + 1)
    (hQ : ∀ j, AnalyticOnNhd ℂ (fun t => (Q t).coeff j) U)
    (φ H : ℂ → ℂ)
    (hφ : ∀ t ∈ U, HasDerivAt φ ((Q t).eval (φ t)) t)
    (hH : ∀ t ∈ U, HasDerivAt H ((Q t).derivative.eval (φ t) / 2 * H t) t)
    (k : ℕ) (t : ℂ) (ht : t ∈ U) :
    iteratedDeriv k H t = (sourceSqrtJet n Q k t).eval (φ t) * H t := by
  induction k generalizing t with
  | zero => simp [sourceSqrtJet]
  | succ k ih =>
    have he : iteratedDeriv k H =ᶠ[𝓝 t]
        fun u => (sourceSqrtJet n Q k u).eval (φ u) * H u := by
      filter_upwards [hU.mem_nhds ht] with u hu
      exact ih u hu
    have hp := polynomialFamilyDeriv_eval_hasDerivAt (n * k) (sourceSqrtJet n Q k)
      U hU (sourceSqrtJet_natDegree n Q U hdeg k)
      (sourceSqrtJet_analytic n Q U hQ k) φ ((Q t).eval (φ t)) t ht (hφ t ht)
    rw [iteratedDeriv_succ, he.deriv_eq]
    exact (hp.mul (hH t ht)).deriv.trans (by
      simp only [sourceSqrtJet, sourceSqrtTransport, eval_add, eval_mul, eval_C]
      ring)
def sourceSqrtCoefficient (n : ℕ) (Q : ℂ → ℂ[X]) (k : ℕ) : ℂ[X] :=
  C ((k.factorial : ℂ)⁻¹) * sourceSqrtJet n Q k 0
theorem sourceSqrtCoefficient_eval (n : ℕ) (Q : ℂ → ℂ[X]) (U : Set ℂ)
    (hU : IsOpen U) (h0 : 0 ∈ U) (hdeg : ∀ t ∈ U, (Q t).natDegree ≤ n + 1)
    (hQ : ∀ j, AnalyticOnNhd ℂ (fun t => (Q t).coeff j) U)
    (φ H : ℂ → ℂ) (z : ℂ) (hφ0 : φ 0 = z) (hH0 : H 0 = 1)
    (hφ : ∀ t ∈ U, HasDerivAt φ ((Q t).eval (φ t)) t)
    (hH : ∀ t ∈ U, HasDerivAt H ((Q t).derivative.eval (φ t) / 2 * H t) t)
    (k : ℕ) :
    iteratedDeriv k H 0 / (k.factorial : ℂ) = (sourceSqrtCoefficient n Q k).eval z := by
  rw [sourceSqrtJet_iteratedDeriv n Q U hU hdeg hQ φ H hφ hH k 0 h0, hφ0, hH0, mul_one]
  simp only [sourceSqrtCoefficient, eval_mul, eval_C, div_eq_mul_inv, mul_comm]
theorem ascPochhammer_complex_ofReal (k : ℕ) (a : ℝ) :
    (ascPochhammer ℂ k).eval (a : ℂ) = Complex.ofReal ((ascPochhammer ℝ k).eval a) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ih]
    push_cast
    rfl
def modelSourceCoefficient (n k : ℕ) : ℝ :=
  (ascPochhammer ℝ k).eval (((n : ℝ) + 1) / (2 * n)) / (k.factorial : ℝ)
theorem modelSourceCoefficient_pos (n k : ℕ) (hn : 0 < n) :
    0 < modelSourceCoefficient n k := by
  unfold modelSourceCoefficient
  exact div_pos (ascPochhammer_pos k _ (by positivity)) (by positivity)
theorem sourceSqrtCoefficient_top_coeff (n : ℕ) (hn : 0 < n)
    (Q : ℂ → ℂ[X]) (U : Set ℂ) (h0 : 0 ∈ U)
    (hdeg : ∀ t ∈ U, (Q t).natDegree ≤ n + 1)
    (hlead : ∀ t ∈ U, (Q t).coeff (n + 1) = (n : ℂ)⁻¹) (k : ℕ) :
    (sourceSqrtCoefficient n Q k).coeff (n * k) = (modelSourceCoefficient n k : ℂ) := by
  rw [sourceSqrtCoefficient, coeff_C_mul, sourceSqrtJet_top_coeff n hn Q U hdeg hlead k 0 h0]
  have ha : ((n : ℂ) + 1) / (2 * n) = ((((n : ℝ) + 1) / (2 * n) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [ha, ascPochhammer_complex_ofReal]
  unfold modelSourceCoefficient
  push_cast
  ring
theorem sourceSqrtCoefficient_natDegree (n : ℕ) (hn : 0 < n)
    (Q : ℂ → ℂ[X]) (U : Set ℂ) (h0 : 0 ∈ U)
    (hdeg : ∀ t ∈ U, (Q t).natDegree ≤ n + 1)
    (hlead : ∀ t ∈ U, (Q t).coeff (n + 1) = (n : ℂ)⁻¹) (k : ℕ) :
    (sourceSqrtCoefficient n Q k).natDegree = n * k := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · exact (natDegree_C_mul_le _ _).trans (sourceSqrtJet_natDegree n Q U hdeg k 0 h0)
  · rw [sourceSqrtCoefficient_top_coeff n hn Q U h0 hdeg hlead k]
    exact Complex.ofReal_ne_zero.mpr (modelSourceCoefficient_pos n k hn).ne'
theorem sourceSqrtCoefficient_leadingCoeff (n : ℕ) (hn : 0 < n)
    (Q : ℂ → ℂ[X]) (U : Set ℂ) (h0 : 0 ∈ U)
    (hdeg : ∀ t ∈ U, (Q t).natDegree ≤ n + 1)
    (hlead : ∀ t ∈ U, (Q t).coeff (n + 1) = (n : ℂ)⁻¹) (k : ℕ) :
    (sourceSqrtCoefficient n Q k).leadingCoeff = (modelSourceCoefficient n k : ℂ) := by
  rw [← coeff_natDegree, sourceSqrtCoefficient_natDegree n hn Q U h0 hdeg hlead k]
  exact sourceSqrtCoefficient_top_coeff n hn Q U h0 hdeg hlead k
end EHP
