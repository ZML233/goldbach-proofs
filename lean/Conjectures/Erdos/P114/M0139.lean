import Conjectures.Erdos.P114.M0121
import Mathlib.Analysis.Normed.Field.Approximation
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Normed.Group.FunctionSeries
noncomputable section
open Polynomial Filter
open scoped Topology
namespace EHP
theorem exists_tendsto_roots_of_coeff_tendsto (p : ℂ[X]) (P : ℕ → ℂ[X])
    (hp : p.Monic) (hP : ∀ k, (P k).Monic)
    (hdeg : ∀ k, (P k).natDegree = p.natDegree)
    (hcoeff : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    {a : ℂ} (ha : p.eval a = 0) :
    ∃ z : ℕ → ℂ, (∀ k, (P k).eval (z k) = 0) ∧ Tendsto z atTop (𝓝 a) := by
  classical
  let e : ℕ → (Fin (p.natDegree + 1) → ℂ) :=
    fun k j => (P k).coeff j - p.coeff j
  let δ : ℕ → ℝ := fun k => ‖e k‖ + 1 / ((k : ℝ) + 1)
  have hδpos : ∀ k, 0 < δ k := by
    intro k
    dsimp [δ]
    positivity
  have he : Tendsto e atTop (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro j
    simpa [e] using (hcoeff j).sub (tendsto_const_nhds (x := p.coeff j))
  have hδ : Tendsto δ atTop (𝓝 0) := by
    simpa [δ] using he.norm.add tendsto_one_div_add_atTop_nhds_zero_nat
  have hclose : ∀ k j, ‖(P k).coeff j - p.coeff j‖ < δ k := by
    intro k j
    by_cases hj : j < p.natDegree + 1
    · have hle : ‖(P k).coeff j - p.coeff j‖ ≤ ‖e k‖ :=
        norm_le_pi_norm (e k) ⟨j, hj⟩
      exact hle.trans_lt (lt_add_of_pos_right _ (by positivity))
    · have hlt : p.natDegree < j := by omega
      rw [coeff_eq_zero_of_natDegree_lt (by rw [hdeg k]; exact hlt),
        coeff_eq_zero_of_natDegree_lt hlt, sub_self, norm_zero]
      exact hδpos k
  have hx : ∀ k, ∃ z ∈ (P k).roots,
      ‖a - z‖ < ((p.natDegree + 1) * δ k) ^ (p.natDegree : ℝ)⁻¹ * max ‖a‖ 1 := by
    intro k
    exact exists_roots_norm_sub_lt_of_norm_coeff_sub_lt (hδpos k) ha hp (hP k)
      (hdeg k) (hclose k) (IsAlgClosed.splits _)
  choose z hz hb using hx
  refine ⟨z, fun k => (mem_roots (hP k).ne_zero).mp (hz k), ?_⟩
  have hn : p.natDegree ≠ 0 := by
    intro h
    have hp1 := (hp.natDegree_eq_zero).mp h
    simp [hp1] at ha
  have hpow : 0 < (p.natDegree : ℝ)⁻¹ := by positivity
  have hbzero : Tendsto
      (fun k => ((p.natDegree + 1) * δ k) ^ (p.natDegree : ℝ)⁻¹ * max ‖a‖ 1)
      atTop (𝓝 0) := by
    have hm : Tendsto (fun k => ((p.natDegree : ℝ) + 1) * δ k) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (p.natDegree : ℝ) + 1)).mul hδ
    have h := (Real.continuousAt_rpow_const 0 (p.natDegree : ℝ)⁻¹
      (Or.inr hpow.le)).tendsto.comp hm
    simpa [Real.zero_rpow hpow.ne'] using h.mul_const (max ‖a‖ 1)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun k => norm_nonneg _) (fun k => by simpa [norm_sub_rev] using (hb k).le)
    hbzero
theorem tendsto_eval_of_coeff_tendsto (P : ℕ → ℂ[X]) (p : ℂ[X]) (n : ℕ)
    (hP : ∀ k, (P k).natDegree ≤ n) (hp : p.natDegree ≤ n)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (z : ℕ → ℂ) (a : ℂ) (hz : Tendsto z atTop (𝓝 a)) :
    Tendsto (fun k => (P k).eval (z k)) atTop (𝓝 (p.eval a)) := by
  have he : ∀ k, (P k).eval (z k) =
      ∑ j ∈ Finset.range (n + 1), (P k).coeff j * z k ^ j :=
    fun k => eval_eq_sum_range' ((hP k).trans_lt (Nat.lt_succ_self n)) _
  simp_rw [he, eval_eq_sum_range' (hp.trans_lt (Nat.lt_succ_self n))]
  exact tendsto_finsetSum _ fun j _ => (hc j).mul (hz.pow j)
def normalizedDerivative (p : ℂ[X]) : ℂ[X] :=
  C (p.natDegree : ℂ)⁻¹ * p.derivative
theorem normalizedDerivative_monic (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree) :
    (normalizedDerivative p).Monic := by
  have hnz : (p.natDegree : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [normalizedDerivative, Monic, leadingCoeff_mul, hp.leadingCoeff, hnz]
theorem normalizedDerivative_natDegree (p : ℂ[X]) (hn : 0 < p.natDegree) :
    (normalizedDerivative p).natDegree = p.natDegree - 1 := by
  have hnz : (p.natDegree : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [normalizedDerivative, natDegree_C_mul (inv_ne_zero hnz), natDegree_derivative]
theorem normalizedDerivative_eval_zero_iff (p : ℂ[X]) (hn : 0 < p.natDegree) (ζ : ℂ) :
    (normalizedDerivative p).eval ζ = 0 ↔ IsCriticalPoint p ζ := by
  have hnz : (p.natDegree : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [normalizedDerivative, IsCriticalPoint, hnz]
theorem exists_tendsto_criticalPoints_of_coeff_tendsto (p : ℂ[X]) (P : ℕ → ℂ[X])
    (hp : p.Monic) (hn : 0 < p.natDegree) (hP : ∀ k, (P k).Monic)
    (hd : ∀ k, (P k).natDegree = p.natDegree)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    {ζ : ℂ} (hζ : IsCriticalPoint p ζ) :
    ∃ z : ℕ → ℂ, (∀ k, IsCriticalPoint (P k) (z k)) ∧ Tendsto z atTop (𝓝 ζ) := by
  have hkn : ∀ k, 0 < (P k).natDegree := fun k => by rw [hd k]; exact hn
  obtain ⟨z, hz, hlim⟩ := exists_tendsto_roots_of_coeff_tendsto
    (normalizedDerivative p) (fun k => normalizedDerivative (P k))
    (normalizedDerivative_monic p hp hn)
    (fun k => normalizedDerivative_monic (P k) (hP k) (hkn k))
    (fun k => by rw [normalizedDerivative_natDegree _ (hkn k),
      normalizedDerivative_natDegree _ hn, hd k])
    (fun j => by
      simp only [normalizedDerivative, coeff_C_mul, coeff_derivative, hd]
      exact tendsto_const_nhds.mul ((hc (j + 1)).mul tendsto_const_nhds))
    ((normalizedDerivative_eval_zero_iff p hn ζ).mpr hζ)
  exact ⟨z, fun k => (normalizedDerivative_eval_zero_iff (P k) (hkn k) (z k)).mp (hz k),
    hlim⟩
theorem critical_value_bound_of_coeff_tendsto (p : ℂ[X]) (P : ℕ → ℂ[X])
    (hp : p.Monic) (hn : 0 < p.natDegree) (hP : ∀ k, (P k).Monic)
    (hd : ∀ k, (P k).natDegree = p.natDegree)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (M : ℝ) (hM : ∀ k ζ, IsCriticalPoint (P k) ζ → ‖(P k).eval ζ‖ ≤ M)
    {ζ : ℂ} (hζ : IsCriticalPoint p ζ) : ‖p.eval ζ‖ ≤ M := by
  obtain ⟨z, hz, hlim⟩ := exists_tendsto_criticalPoints_of_coeff_tendsto
    p P hp hn hP hd hc hζ
  have he := tendsto_eval_of_coeff_tendsto P p p.natDegree
    (fun k => (hd k).le) le_rfl hc z ζ hlim
  exact le_of_tendsto he.norm (Filter.Eventually.of_forall (fun k => hM k (z k) (hz k)))
theorem critical_value_bound_of_coeff_tendsto_variable (p : ℂ[X]) (P : ℕ → ℂ[X])
    (hp : p.Monic) (hn : 0 < p.natDegree) (hP : ∀ k, (P k).Monic)
    (hd : ∀ k, (P k).natDegree = p.natDegree)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (M : ℕ → ℝ) (m : ℝ) (hlimM : Tendsto M atTop (𝓝 m))
    (hM : ∀ k ζ, IsCriticalPoint (P k) ζ → ‖(P k).eval ζ‖ ≤ M k)
    {ζ : ℂ} (hζ : IsCriticalPoint p ζ) : ‖p.eval ζ‖ ≤ m := by
  obtain ⟨z, hz, hlim⟩ := exists_tendsto_criticalPoints_of_coeff_tendsto
    p P hp hn hP hd hc hζ
  have he := tendsto_eval_of_coeff_tendsto P p p.natDegree
    (fun k => (hd k).le) le_rfl hc z ζ hlim
  exact le_of_tendsto_of_tendsto he.norm hlimM
    (Filter.Eventually.of_forall (fun k => hM k (z k) (hz k)))
theorem eq_power_of_critical_values_vanish (p : ℂ[X]) (P : ℕ → ℂ[X])
    (hp : p.Monic) (hn : 2 ≤ p.natDegree) (hcenter : IsCentered p)
    (hP : ∀ k, (P k).Monic) (hd : ∀ k, (P k).natDegree = p.natDegree)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (M : ℕ → ℝ) (hlimM : Tendsto M atTop (𝓝 0))
    (hM : ∀ k ζ, IsCriticalPoint (P k) ζ → ‖(P k).eval ζ‖ ≤ M k) :
    p = X ^ p.natDegree := by
  have hcrit : ∀ ζ, IsCriticalPoint p ζ → p.eval ζ = 0 := by
    intro ζ hζ
    exact norm_eq_zero.mp (le_antisymm
      (critical_value_bound_of_coeff_tendsto_variable p P hp (by omega) hP hd hc M 0
        hlimM hM hζ) (norm_nonneg _))
  simpa using single_critical_value_centered p hp hn hcenter 0 hcrit
end EHP
