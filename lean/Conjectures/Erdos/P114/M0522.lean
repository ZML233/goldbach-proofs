import Conjectures.Erdos.P114.M0053
import Conjectures.Erdos.P114.M0217
import Conjectures.Erdos.P114.M0351
import Conjectures.Erdos.P114.M0440
import Conjectures.Erdos.P114.M0506
noncomputable section
open Polynomial Complex Filter Metric Set Finset
open scoped Topology BigOperators
namespace EHP
theorem taylor_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (h : ∀ i, AnalyticAt ℂ (f i) 0) :
    analyticTaylorSeries (fun z => ∑ i ∈ s, f i z) = ∑ i ∈ s, analyticTaylorSeries (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [analyticTaylorSeries_add (f i) (fun z => ∑ j ∈ s, f j z) (h i)
      (Finset.analyticAt_fun_sum _ (fun j _ => h j)), ih]
theorem exterior_inverse_jet_equations (p : ℂ[X]) (n : ℕ) (hp : p.Monic)
    (hd : p.natDegree=n) (hn : 0<n) (hc : IsCentered p)
    (g H : ℂ → ℂ) (hg0 : g 0=1) (hga : AnalyticOnNhd ℂ g (ball (0:ℂ) 1))
    (hg : ∀ t∈ball (0:ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t)=1)
    (hH0 : H 0=1) (hHa : AnalyticOnNhd ℂ H (ball (0:ℂ) 1))
    (hH : ∀ t∈ball (0:ℂ) 1, H t^2=exteriorJacobian g t) :
    let G := analyticTaylorSeries g
    let U := analyticTaylorSeries H
    PowerSeries.coeff 0 G=1 ∧ PowerSeries.coeff 1 G=0 ∧ PowerSeries.coeff 0 U=1 ∧
    (∀ k, PowerSeries.coeff k (U^2) = (1-(k:ℂ))*PowerSeries.coeff k G) ∧
    (∀ k, (∑ j∈range (n+1), p.coeff j *
      (if n-j ≤ k then PowerSeries.coeff (k-(n-j)) (G^j) else 0)) =
      PowerSeries.coeff k (1:PowerSeries ℂ)) := by
  classical
  dsimp only
  have h0 : (0:ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have hag := hga 0 h0
  have haH := hHa 0 h0
  have hnext : p.nextCoeff=0 := by rw [nextCoeff_of_natDegree_pos (by omega)]; exact hc
  have hg1 := (exterior_multiplier_derivative_zero p hp (by omega) g hg0 hga hg).deriv
  refine ⟨by simpa using hg0,by simpa [analyticTaylorSeries_coeff,iteratedDeriv_one,hnext] using hg1,
    by simpa using hH0,?_,?_⟩
  · intro k
    have he := analyticTaylorSeries_congr _ _
      (Filter.mem_of_superset (isOpen_ball.mem_nhds h0) hH)
    rw [analyticTaylorSeries_pow H haH 2] at he
    rw [he]
    change PowerSeries.coeff k (analyticTaylorSeries (fun t => g t-t*deriv g t))=_
    rw [analyticTaylorSeries_sub g (fun t => t*deriv g t) hag (analyticAt_id.mul hag.deriv),
      map_sub,analyticTaylorSeries_id_mul_deriv g hag]
    ring
  · let f (j : ℕ) (t : ℂ) : ℂ := p.coeff j*t^(n-j)*g t^j
    have hf (j : ℕ) : AnalyticAt ℂ (f j) 0 :=
      (analyticAt_const.mul (analyticAt_id.pow _)).mul (hag.pow _)
    have he : (fun t => ∑ j∈range (n+1), f j t) =ᶠ[𝓝 (0:ℂ)] (fun _ => 1) := by
      filter_upwards [isOpen_ball.mem_nhds h0] with t ht
      have hh := hg t ht
      simp only [homogenizedPolynomial,bivariateEval,map_sum,map_mul,map_pow,
        MvPolynomial.eval_C,MvPolynomial.eval_X,Matrix.cons_val_zero,Matrix.cons_val_one,hd] at hh
      calc
        _ = ∑ j∈p.support, f j t := by
          symm
          apply Finset.sum_subset
          · intro j hj
            exact mem_range.mpr (by have := p.le_natDegree_of_mem_supp j hj; omega)
          · intro j _ hj
            have hz := notMem_support_iff.mp hj
            simp [f,hz]
        _ = 1 := hh
    have hseries := analyticTaylorSeries_congr _ _ he
    rw [taylor_finset_sum _ f hf,analyticTaylorSeries_const,map_one] at hseries
    have hj (j : ℕ) : analyticTaylorSeries (f j) =
        PowerSeries.C (p.coeff j) * (PowerSeries.X^(n-j) * (analyticTaylorSeries g)^j) := by
      change analyticTaylorSeries (fun t => p.coeff j*t^(n-j)*g t^j)=_
      rw [analyticTaylorSeries_mul (fun t : ℂ => p.coeff j*t^(n-j)) (fun t : ℂ => g t^j)
          (analyticAt_const.mul (analyticAt_id.pow _)) (hag.pow _),
        analyticTaylorSeries_mul (fun _ : ℂ => p.coeff j) (fun t : ℂ => t^(n-j))
          analyticAt_const (analyticAt_id.pow _),
        analyticTaylorSeries_const,analyticTaylorSeries_pow g hag,
        analyticTaylorSeries_pow (fun t:ℂ => t) analyticAt_id,analyticTaylorSeries_id,mul_assoc]
    intro k
    have hcoef := congrArg (PowerSeries.coeff k) hseries
    simpa only [map_sum,hj,PowerSeries.coeff_C_mul,PowerSeries.coeff_X_pow_mul'] using hcoef
theorem exists_critical_value_first_moment (p : ℂ[X]) (n : ℕ) (hn : 2≤n)
    (hp : p.Monic) (hd : p.natDegree=n) :
    ∃ (ζ : Fin (n-1) → ℂ) (S : ℕ → ℂ), (∀ i, IsCriticalPoint p (ζ i)) ∧
      (∀ k, 0<k → S k= -(k:ℂ)*criticalNewtonCoeff p n k -
        ∑ j∈range (k-1), criticalNewtonCoeff p n (j+1)*S (k-(j+1))) ∧
      (∑ i, p.eval (ζ i)) = ((n-1:ℕ):ℂ)*p.coeff 0+
        ∑ j∈Ico 1 n, reducedCriticalCoeff p n j*S j := by
  classical
  let P := monicIteratedDerivative p 1
  have hP : P.Monic := monicIteratedDerivative_monic p hp 1 (by omega)
  have hdeg : P.natDegree=n-1 := (monicIteratedDerivative_natDegree p hp 1 (by omega)).trans (by rw [hd])
  have hh := exists_root_enumeration P
  rw [hdeg] at hh
  obtain ⟨ζ,hζ⟩ := hh
  let S (k : ℕ) : ℂ := ∑ i, ζ i^k
  have hcrit (i : Fin (n-1)) : IsCriticalPoint p (ζ i) := by
    have h := root_enumeration_eval_eq_zero P ζ hζ i
    have hpos : (n:ℂ)≠0 := by exact_mod_cast (by omega : n≠0)
    simpa [P,monicIteratedDerivative,hd,hpos,IsCriticalPoint] using h
  refine ⟨ζ,S,hcrit,?_,?_⟩
  · intro k hk
    have h := signed_root_power_sum P hP (n-1) hdeg ζ hζ k hk
    simpa only [P,S,descendingCoeff_monic_derivative p n (by omega) hd] using h
  · have h := (polynomial_sample_power_sums ζ (fun i => p.eval (ζ i)-p.coeff 0)
      (Ico 1 n) (reducedCriticalCoeff p n)
      (fun i => critical_value_as_reduced_sum p (by omega) hd _ (hcrit i))).1
    rw [Finset.sum_sub_distrib] at h
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
    change _ = _ + ∑ j∈Ico 1 n, reducedCriticalCoeff p n j * ∑ i, ζ i^j
    linear_combination h
end EHP
