import Conjectures.Erdos.P114.M0189
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.RingTheory.Polynomial.Pochhammer
section
noncomputable section
open Polynomial Set Filter
open scoped Topology
namespace EHP
def polynomialFamilyDeriv (N : ℕ) (P : ℂ → ℂ[X]) (t : ℂ) : ℂ[X] :=
  ∑ j ∈ Finset.range (N + 1), monomial j (deriv (fun u => (P u).coeff j) t)
theorem polynomialFamilyDeriv_coeff (N : ℕ) (P : ℂ → ℂ[X]) (t : ℂ) (j : ℕ) :
    (polynomialFamilyDeriv N P t).coeff j =
      if j ≤ N then deriv (fun u => (P u).coeff j) t else 0 := by
  classical
  simp [polynomialFamilyDeriv, coeff_monomial, Finsupp.single_apply]
theorem polynomialFamilyDeriv_natDegree (N : ℕ) (P : ℂ → ℂ[X]) (t : ℂ) :
    (polynomialFamilyDeriv N P t).natDegree ≤ N := by
  apply natDegree_sum_le_of_forall_le
  intro j hj
  exact (natDegree_monomial_le _).trans (by simpa only [Finset.mem_range,
    Nat.lt_succ_iff] using hj)
theorem polynomialFamilyDeriv_analytic (N : ℕ) (P : ℂ → ℂ[X]) (U : Set ℂ)
    (hP : ∀ j, AnalyticOnNhd ℂ (fun t => (P t).coeff j) U) (j : ℕ) :
    AnalyticOnNhd ℂ (fun t => (polynomialFamilyDeriv N P t).coeff j) U := by
  simp only [polynomialFamilyDeriv_coeff]
  split_ifs
  · exact (hP j).deriv
  · exact analyticOnNhd_const
theorem polynomialFamilyDeriv_hasDerivAt (N : ℕ) (P : ℂ → ℂ[X])
    (U : Set ℂ) (hU : IsOpen U)
    (hdeg : ∀ t ∈ U, (P t).natDegree ≤ N)
    (hP : ∀ j, AnalyticOnNhd ℂ (fun t => (P t).coeff j) U)
    (t : ℂ) (ht : t ∈ U) (j : ℕ) :
    HasDerivAt (fun u => (P u).coeff j) (polynomialFamilyDeriv N P t |>.coeff j) t := by
  rw [polynomialFamilyDeriv_coeff]
  split_ifs with hj
  · exact (hP j t ht).differentiableAt.hasDerivAt
  · apply (hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq
    filter_upwards [hU.mem_nhds ht] with u hu
    exact coeff_eq_zero_of_natDegree_lt ((hdeg u hu).trans_lt (by omega))
theorem polynomialFamilyDeriv_eval_hasDerivAt (N : ℕ) (P : ℂ → ℂ[X])
    (U : Set ℂ) (hU : IsOpen U)
    (hdeg : ∀ t ∈ U, (P t).natDegree ≤ N)
    (hP : ∀ j, AnalyticOnNhd ℂ (fun t => (P t).coeff j) U)
    (φ : ℂ → ℂ) (φ' t : ℂ) (ht : t ∈ U) (hφ : HasDerivAt φ φ' t) :
    HasDerivAt (fun u => (P u).eval (φ u))
      ((polynomialFamilyDeriv N P t).eval (φ t) +
        (P t).derivative.eval (φ t) * φ') t := by
  apply polynomial_family_eval_hasDerivAt P (polynomialFamilyDeriv N P t)
    φ φ' t (N + 1)
  · filter_upwards [hU.mem_nhds ht] with u hu
    exact Nat.lt_succ_of_le (hdeg u hu)
  · exact Nat.lt_succ_of_le (polynomialFamilyDeriv_natDegree N P t)
  · intro j _
    exact polynomialFamilyDeriv_hasDerivAt N P U hU hdeg hP t ht j
  · exact hφ
end EHP
end
end
section
noncomputable section
open Polynomial Set
namespace EHP
def sourceSqrtTransport (Q P : ℂ[X]) : ℂ[X] :=
  Q * P.derivative + C (1 / 2 : ℂ) * Q.derivative * P
theorem sourceSqrtTransport_natDegree (Q P : ℂ[X]) (n m : ℕ)
    (hQ : Q.natDegree ≤ n + 1) (hP : P.natDegree ≤ m) :
    (sourceSqrtTransport Q P).natDegree ≤ n + m := by
  have hQ' : Q.derivative.natDegree ≤ n := by
    have H := natDegree_derivative_le Q
    omega
  apply natDegree_add_le_of_degree_le
  · by_cases hm : m = 0
    · subst m
      rw [eq_C_of_natDegree_le_zero hP, derivative_C, mul_zero, natDegree_zero]
      omega
    · have H := natDegree_mul_le (p := Q) (q := P.derivative)
      have H' := natDegree_derivative_le P
      omega
  · exact (natDegree_mul_le (p := C (1 / 2 : ℂ) * Q.derivative) (q := P)).trans
      (by simpa only [natDegree_C_mul (by norm_num : (1 / 2 : ℂ) ≠ 0)] using
        Nat.add_le_add hQ' hP)
theorem sourceSqrtTransport_coeff (Q P : ℂ[X]) (n m : ℕ)
    (hQ : Q.natDegree ≤ n + 1) (hP : P.natDegree ≤ m) :
    (sourceSqrtTransport Q P).coeff (n + m) =
      Q.coeff (n + 1) * P.coeff m * ((m : ℂ) + ((n : ℂ) + 1) / 2) := by
  have hfirst : (Q * P.derivative).coeff (n + m) =
      Q.coeff (n + 1) * (P.coeff m * (m : ℂ)) := by
    by_cases hm : m = 0
    · subst m
      rw [eq_C_of_natDegree_le_zero hP, derivative_C]
      simp
    · have hPd : P.derivative.natDegree ≤ m - 1 :=
        (natDegree_derivative_le P).trans (Nat.sub_le_sub_right hP 1)
      rw [show n + m = (n + 1) + (m - 1) by omega,
        coeff_mul_add_eq_of_natDegree_le hQ hPd, coeff_derivative,
        Nat.sub_add_cancel (by omega : 1 ≤ m)]
      have hmcast : ((m - 1 : ℕ) : ℂ) + 1 = (m : ℂ) := by
        exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ m)
      rw [hmcast]
  have hQ' : Q.derivative.natDegree ≤ n := by
    have H := natDegree_derivative_le Q
    omega
  rw [sourceSqrtTransport, coeff_add, hfirst, mul_assoc, coeff_C_mul,
    coeff_mul_add_eq_of_natDegree_le hQ' hP, coeff_derivative]
  ring
theorem polynomialFamily_mul_analytic (P Q : ℂ → ℂ[X]) (U : Set ℂ)
    (hP : ∀ j, AnalyticOnNhd ℂ (fun t => (P t).coeff j) U)
    (hQ : ∀ j, AnalyticOnNhd ℂ (fun t => (Q t).coeff j) U) (j : ℕ) :
    AnalyticOnNhd ℂ (fun t => (P t * Q t).coeff j) U := by
  simp only [coeff_mul]
  exact Finset.analyticOnNhd_fun_sum _ (fun k _ => (hP k.1).mul (hQ k.2))
theorem polynomialFamily_derivative_analytic (P : ℂ → ℂ[X]) (U : Set ℂ)
    (hP : ∀ j, AnalyticOnNhd ℂ (fun t => (P t).coeff j) U) (j : ℕ) :
    AnalyticOnNhd ℂ (fun t => (P t).derivative.coeff j) U := by
  simp only [coeff_derivative]
  exact (hP (j + 1)).mul analyticOnNhd_const
theorem sourceSqrtTransport_analytic (Q P : ℂ → ℂ[X]) (U : Set ℂ)
    (hQ : ∀ j, AnalyticOnNhd ℂ (fun t => (Q t).coeff j) U)
    (hP : ∀ j, AnalyticOnNhd ℂ (fun t => (P t).coeff j) U) (j : ℕ) :
    AnalyticOnNhd ℂ (fun t => (sourceSqrtTransport (Q t) (P t)).coeff j) U := by
  have hPd := polynomialFamily_derivative_analytic P U hP
  have hQd := polynomialFamily_derivative_analytic Q U hQ
  simp only [sourceSqrtTransport, coeff_add, mul_assoc, coeff_C_mul]
  exact (polynomialFamily_mul_analytic Q (fun t => (P t).derivative) U hQ hPd j).add
    (analyticOnNhd_const.mul
      (polynomialFamily_mul_analytic (fun t => (Q t).derivative) P U hQd hP j))
def sourceSqrtJet (n : ℕ) (Q : ℂ → ℂ[X]) : ℕ → ℂ → ℂ[X]
  | 0, _ => 1
  | k + 1, t => polynomialFamilyDeriv (n * k) (sourceSqrtJet n Q k) t +
      sourceSqrtTransport (Q t) (sourceSqrtJet n Q k t)
theorem sourceSqrtJet_natDegree (n : ℕ) (Q : ℂ → ℂ[X]) (U : Set ℂ)
    (hQ : ∀ t ∈ U, (Q t).natDegree ≤ n + 1) (k : ℕ) (t : ℂ) (ht : t ∈ U) :
    (sourceSqrtJet n Q k t).natDegree ≤ n * k := by
  induction k with
  | zero => simp [sourceSqrtJet]
  | succ k ih =>
    apply natDegree_add_le_of_degree_le
    · exact (polynomialFamilyDeriv_natDegree (n * k) _ t).trans
        (by simp only [Nat.mul_succ]; omega)
    · simpa only [Nat.mul_succ, Nat.add_comm] using
        sourceSqrtTransport_natDegree (Q t) (sourceSqrtJet n Q k t) n (n * k) (hQ t ht) ih
theorem sourceSqrtJet_analytic (n : ℕ) (Q : ℂ → ℂ[X]) (U : Set ℂ)
    (hQ : ∀ j, AnalyticOnNhd ℂ (fun t => (Q t).coeff j) U) (k j : ℕ) :
    AnalyticOnNhd ℂ (fun t => (sourceSqrtJet n Q k t).coeff j) U := by
  induction k generalizing j with
  | zero => exact analyticOnNhd_const
  | succ k ih =>
    simp only [sourceSqrtJet, coeff_add]
    exact (polynomialFamilyDeriv_analytic (n * k) _ U ih j).add
      (sourceSqrtTransport_analytic Q (sourceSqrtJet n Q k) U hQ ih j)
theorem sourceSqrtJet_top_coeff (n : ℕ) (hn : 0 < n) (Q : ℂ → ℂ[X]) (U : Set ℂ)
    (hQ : ∀ t ∈ U, (Q t).natDegree ≤ n + 1)
    (hlead : ∀ t ∈ U, (Q t).coeff (n + 1) = (n : ℂ)⁻¹)
    (k : ℕ) (t : ℂ) (ht : t ∈ U) :
    (sourceSqrtJet n Q k t).coeff (n * k) =
      (ascPochhammer ℂ k).eval (((n : ℂ) + 1) / (2 * n)) := by
  induction k with
  | zero => simp [sourceSqrtJet]
  | succ k ih =>
    have hd : (sourceSqrtJet n Q k t).natDegree ≤ n * k :=
      sourceSqrtJet_natDegree n Q U hQ k t ht
    rw [sourceSqrtJet, coeff_add,
      coeff_eq_zero_of_natDegree_lt
        ((polynomialFamilyDeriv_natDegree (n * k) _ t).trans_lt
          (by nlinarith : n * k < n * (k + 1))), zero_add,
      show n * (k + 1) = n + n * k by ring,
      sourceSqrtTransport_coeff _ _ n (n * k) (hQ t ht) hd,
      hlead t ht, ih, ascPochhammer_succ_eval]
    have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    push_cast
    field_simp
    ring
end EHP
end
end
