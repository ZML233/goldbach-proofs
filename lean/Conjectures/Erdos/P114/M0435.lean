import Conjectures.Erdos.P114.M0424
noncomputable section
open Polynomial Complex Filter Metric Set
open scoped Topology BigOperators
namespace EHP
def weightedExteriorAtDegree (B:ℂ[X]) (m:ℕ) (g H:ℂ→ℂ) (t:ℂ) : ℂ :=
  (∑ j∈Finset.range (m+1), B.coeff j*t^(m-j)*(g t)^j)*H t
theorem weightedExteriorAtDegree_analytic (B:ℂ[X]) (m:ℕ) (g H:ℂ→ℂ)
    (hga:AnalyticOnNhd ℂ g (ball (0:ℂ) 1))
    (hHa:AnalyticOnNhd ℂ H (ball (0:ℂ) 1)) :
    AnalyticOnNhd ℂ (weightedExteriorAtDegree B m g H) (ball (0:ℂ) 1) := by
  intro t ht
  apply AnalyticAt.mul _ (hHa t ht)
  apply Finset.analyticAt_fun_sum
  intro j hj
  simpa only [Pi.mul_apply,Pi.pow_apply,id_eq] using!
    (analyticAt_const.mul (analyticAt_id.pow (m-j))).mul ((hga t ht).pow j)
theorem weightedExteriorAtDegree_nonzero (B:ℂ[X]) (m:ℕ) (hB:B.natDegree≤m)
    (g H:ℂ→ℂ) (t:ℂ) (ht:t≠0) :
    weightedExteriorAtDegree B m g H t=t^m*B.eval (g t/t)*H t := by
  rw [weightedExteriorAtDegree,eval_eq_sum_range' (by omega : B.natDegree<m+1),
    Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hjm : j≤m := by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hj
  rw [div_pow,pow_sub₀ t ht hjm]
  ring
theorem weightedExteriorAtDegree_zero (B:ℂ[X]) (m:ℕ) (g H:ℂ→ℂ)
    (hg0:g 0=1) (hH0:H 0=1) :
    weightedExteriorAtDegree B m g H 0=B.coeff m := by
  classical
  rw [weightedExteriorAtDegree,hg0,hH0,mul_one,Finset.sum_eq_single m]
  · simp
  · intro j hj hjm
    have hlt : j<m := by have := Finset.mem_range.mp hj; omega
    simp [zero_pow (show m-j≠0 by omega)]
  · simp
theorem weightedExteriorAtDegree_add (A B:ℂ[X]) (m:ℕ) (g H:ℂ→ℂ) :
    weightedExteriorAtDegree (A+B) m g H=
      fun t=>weightedExteriorAtDegree A m g H t+weightedExteriorAtDegree B m g H t := by
  funext t
  simp only [weightedExteriorAtDegree,coeff_add,add_mul,Finset.sum_add_distrib]
theorem weightedExteriorAtDegree_C_mul (B:ℂ[X]) (c:ℂ) (m:ℕ) (g H:ℂ→ℂ) :
    weightedExteriorAtDegree (C c*B) m g H=
      fun t=>c*weightedExteriorAtDegree B m g H t := by
  funext t
  simp only [weightedExteriorAtDegree,coeff_C_mul,mul_assoc,←Finset.mul_sum]
theorem weightedExteriorAtDegree_eq (B:ℂ[X]) (g H:ℂ→ℂ) :
    weightedExteriorAtDegree B B.natDegree g H=weightedExteriorFunction B g H := by
  funext t
  rw [weightedExteriorAtDegree,weightedExteriorFunction]
  congr 1
  by_cases ht:t=0
  · subst t
    classical
    rw [homogenizedPolynomial_eval,scaleRoots_zero,eval_smul,eval_pow,eval_X,
      smul_eq_mul,←coeff_natDegree,Finset.sum_eq_single B.natDegree]
    · simp
    · intro j hj hjd
      have hlt : j<B.natDegree := by have := Finset.mem_range.mp hj; omega
      simp [zero_pow (show B.natDegree-j≠0 by omega)]
    · simp
  · rw [homogenizedPolynomial_eval_nonzero B t (g t) ht,
      eval_eq_sum_range' (by omega : B.natDegree<B.natDegree+1),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hjd : j≤B.natDegree := by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hj
    rw [div_pow,pow_sub₀ t ht hjd]
    ring
theorem weightedExteriorAtDegree_raise (B:ℂ[X]) (m n:ℕ) (hB:B.natDegree≤m)
    (g H:ℂ→ℂ) :
    weightedExteriorAtDegree B (n+m) g H=
      fun t=>t^n*weightedExteriorAtDegree B m g H t := by
  funext t
  by_cases ht:t=0
  · subst t
    by_cases hn:n=0
    · subst n; simp
    · have hz (k:ℕ) (hk:B.natDegree<k) :
          (∑ j∈Finset.range (k+1),B.coeff j*(0:ℂ)^(k-j)*(g 0)^j)=0 := by
        apply Finset.sum_eq_zero
        intro j hj
        by_cases hjk:j=k
        · subst j; rw [coeff_eq_zero_of_natDegree_lt hk]; simp
        · have hjlt:j<k := by have := Finset.mem_range.mp hj; omega
          simp [zero_pow (show k-j≠0 by omega)]
      simp only [weightedExteriorAtDegree,zero_pow hn,zero_mul,hz (n+m) (by omega)]
  · rw [weightedExteriorAtDegree_nonzero B (n+m) (by omega) g H t ht,
      weightedExteriorAtDegree_nonzero B m hB g H t ht,pow_add]
    ring
end EHP
