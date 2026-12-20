import Conjectures.Erdos.P114.M0053
import Conjectures.Erdos.P114.M0351
import Conjectures.Erdos.P114.M0011
import Conjectures.Erdos.P114.M0217
section
noncomputable section
open Complex Filter Metric Set
open scoped Topology
namespace EHP
theorem unit_disk_mul_mem {a t : ℂ} (ha : ‖a‖≤1) (ht : t∈ball (0:ℂ) 1) :
    a*t∈ball (0:ℂ) 1 := by
  rw [mem_ball, dist_zero_right] at ht ⊢
  rw [norm_mul]
  simpa only [one_mul] using mul_lt_mul' ha ht (norm_nonneg _) (by norm_num : (0:ℝ)<1)
theorem iteratedDeriv_unit_disk_dilation (f : ℂ → ℂ)
    (hf : AnalyticOnNhd ℂ f (ball (0:ℂ) 1)) (a : ℂ) (ha : ‖a‖≤1) (j : ℕ) :
    iteratedDeriv j (fun t => f (a*t)) 0 = a^j * iteratedDeriv j f 0 := by
  have h0 : (0:ℂ)∈ball 0 1 := mem_ball_self zero_lt_one
  have hdiff : ContDiffOn ℂ j f (ball (0:ℂ) 1) :=
    fun t ht => (hf t ht).contDiffAt.contDiffWithinAt
  have hh := iteratedDerivWithin_comp_const_smul h0 isOpen_ball.uniqueDiffOn hdiff a
    (fun _ ht => unit_disk_mul_mem ha ht)
  rw [mul_zero, iteratedDerivWithin_of_isOpen isOpen_ball h0,
    iteratedDerivWithin_of_isOpen isOpen_ball h0] at hh
  exact hh
theorem exterior_sqrt_coefficient_of_contact (n : ℕ) (hn : 0<n)
    (g k H J K : ℂ → ℂ) (hg : AnalyticAt ℂ g 0) (hk : AnalyticAt ℂ k 0)
    (hH : AnalyticAt ℂ H 0) (hJ : AnalyticAt ℂ J 0) (hK : AnalyticAt ℂ K 0)
    (hH0 : H 0=1) (hJ0 : J 0=1)
    (hsH : (fun t => H t^2) =ᶠ[𝓝 0] exteriorJacobian g)
    (hsJ : (fun t => J t^2) =ᶠ[𝓝 0] exteriorJacobian k)
    (he : (fun t => g t-k t) =ᶠ[𝓝 0] (fun t => t^n*K t)) :
    iteratedDeriv n H 0/(n.factorial:ℂ) - iteratedDeriv n J 0/(n.factorial:ℂ) =
      (1-(n:ℂ))*K 0/2 := by
  let L : ℂ → ℂ := fun t => ((1-(n:ℂ))*K t-t*deriv K t)/(H t+J t)
  have hden : H 0+J 0≠0 := by rw [hH0,hJ0]; norm_num
  have hL : AnalyticAt ℂ L 0 :=
    ((analyticAt_const.mul hK).sub (analyticAt_id.mul hK.deriv)).div (hH.add hJ) hden
  have hnear : ∀ᶠ t in 𝓝 0, H t+J t≠0 := (hH.add hJ).continuousAt.eventually_ne hden
  have hLid : (fun t => H t-J t) =ᶠ[𝓝 0] (fun t => t^n*L t) := by
    filter_upwards [he, he.deriv, hsH, hsJ, hnear, hg.eventually_analyticAt,
      hk.eventually_analyticAt, hK.eventually_analyticAt] with t hval hd hsq₁ hsq₂ hd₀ hgt hkt hKt
    have hd₁ := (hgt.differentiableAt.hasDerivAt.sub hkt.differentiableAt.hasDerivAt).deriv
    have hd₂ := (((hasDerivAt_id t).pow n).mul hKt.differentiableAt.hasDerivAt).deriv
    change deriv (fun w => g w-k w) t = deriv (fun w => w^n*K w) t at hd
    change deriv (fun w => g w-k w) t = deriv g t-deriv k t at hd₁
    rw [hd₁] at hd
    change deriv (fun w : ℂ => w^n*K w) t = _ at hd₂
    rw [hd₂] at hd
    simp only [Pi.pow_apply,id_eq, mul_one] at hd
    have hpower : t*t^(n-1)=t^n := by
      obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      simp [pow_succ,mul_comm]
    dsimp only [exteriorJacobian] at hsq₁ hsq₂
    dsimp only [L]
    rw [← mul_div_assoc, eq_div_iff hd₀]
    calc
      (H t-J t)*(H t+J t) = H t^2-J t^2 := by ring
      _ = (g t-k t)-t*(deriv g t-deriv k t) := by rw [hsq₁,hsq₂]; ring
      _ = t^n*((1-(n:ℂ))*K t-t*deriv K t) := by
        rw [hval,hd]
        linear_combination -(n:ℂ)*K t*hpower
  have hc := congrArg (PowerSeries.coeff n) (analyticTaylorSeries_congr _ _ hLid)
  rw [analyticTaylorSeries_sub H J hH hJ, map_sub,
    analyticTaylorSeries_mul (fun t : ℂ => t^n) L (analyticAt_id.pow n) hL,
    analyticTaylorSeries_pow (fun t : ℂ => t) analyticAt_id n, analyticTaylorSeries_id] at hc
  have hx := PowerSeries.coeff_X_pow_mul (analyticTaylorSeries L) n 0
  simp only [zero_add, analyticTaylorSeries_coeff_zero] at hx
  rw [hx] at hc
  simpa only [analyticTaylorSeries_coeff, L, zero_mul, sub_zero, hH0,hJ0,
    show (1:ℂ)+1=2 by norm_num] using hc
end EHP
end
end
section
noncomputable section
open MvPolynomial Complex
namespace EHP
theorem bivariate_analytic_divided_difference (P : MvPolynomial (Fin 2) ℂ)
    (g h : ℂ → ℂ) (hg : AnalyticAt ℂ g 0) (hh : AnalyticAt ℂ h 0) (h0 : g 0=h 0) :
    ∃ D : ℂ → ℂ, AnalyticAt ℂ D 0 ∧ D 0=bivariateEval (pderiv 1 P) 0 (g 0) ∧
      ∀ t, bivariateEval P t (g t)-bivariateEval P t (h t)=(g t-h t)*D t := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    exact ⟨fun _=>0,analyticAt_const,by simp [bivariateEval],fun t=>by simp [bivariateEval]⟩
  | add P Q hP hQ =>
    obtain ⟨D,hDa,hD0,hD⟩ := hP
    obtain ⟨E,hEa,hE0,hE⟩ := hQ
    refine ⟨fun t => D t+E t,hDa.add hEa,by simp [hD0,hE0,bivariateEval],?_⟩
    intro t
    have a := hD t
    have b := hE t
    simp only [bivariateEval,map_add] at *
    linear_combination a+b
  | mul_X P i hP =>
    obtain ⟨D,hDa,hD0,hD⟩ := hP
    fin_cases i
    · refine ⟨fun t => D t*t,hDa.mul analyticAt_id,?_,?_⟩
      · simp [bivariateEval]
      · intro t
        have e := hD t
        simp only [bivariateEval,map_mul,eval_X]
        change bivariateEval P t (g t)*t - bivariateEval P t (h t)*t=(g t-h t)*(D t*t)
        linear_combination t*e
    · refine ⟨fun t => D t*g t + bivariateEval P t (h t),
        (hDa.mul hg).add (bivariateEval_analyticAt P id h 0 analyticAt_id hh),?_,?_⟩
      · simp [bivariateEval,hD0,h0]; ring
      · intro t
        have e := hD t
        simp only [bivariateEval,map_mul,eval_X]
        change bivariateEval P t (g t)*g t-bivariateEval P t (h t)*h t =
          (g t-h t)*(D t*g t+bivariateEval P t (h t))
        linear_combination (g t)*e
end EHP
end
end
section
noncomputable section
open Complex Polynomial Filter Metric Set
open scoped Topology
namespace EHP
theorem affine_exterior_nth_coefficient (n : ℕ) (hn : 0<n)
    (p q : ℂ[X]) (hp : p.Monic) (hdp : p.natDegree=n) (hdq : q.natDegree=n)
    (a c : ℂ) (ha : a≠0) (has : ‖a‖≤1)
    (hq : ∀ z, q.eval z=(a^n)⁻¹*(p.eval (a*z)-c))
    (g H gq Hq : ℂ → ℂ)
    (hg0 : g 0=1) (hga : AnalyticOnNhd ℂ g (ball (0:ℂ) 1))
    (hg : ∀ t∈ball (0:ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t)=1)
    (hH0 : H 0=1) (hHa : AnalyticOnNhd ℂ H (ball (0:ℂ) 1))
    (hH : ∀ t∈ball (0:ℂ) 1, H t^2=exteriorJacobian g t)
    (hgq0 : gq 0=1) (hgqa : AnalyticOnNhd ℂ gq (ball (0:ℂ) 1))
    (hgq : ∀ t∈ball (0:ℂ) 1, bivariateEval (homogenizedPolynomial q) t (gq t)=1)
    (hHq0 : Hq 0=1) (hHqa : AnalyticOnNhd ℂ Hq (ball (0:ℂ) 1))
    (hHq : ∀ t∈ball (0:ℂ) 1, Hq t^2=exteriorJacobian gq t) :
    iteratedDeriv n H 0/(n.factorial:ℂ) =
      ((1-(n:ℂ)⁻¹)/2)*c+a^n*(iteratedDeriv n Hq 0/(n.factorial:ℂ)) := by
  let k : ℂ → ℂ := fun t => gq (a*t)
  let J : ℂ → ℂ := fun t => Hq (a*t)
  have h0 : (0:ℂ)∈ball 0 1 := mem_ball_self zero_lt_one
  have hk0 : k 0=1 := by simp [k,hgq0]
  have hJ0 : J 0=1 := by simp [J,hHq0]
  have hka : AnalyticAt ℂ k 0 :=
    (hgqa _ (unit_disk_mul_mem has h0)).comp (analyticAt_const.mul analyticAt_id)
  have hJa : AnalyticAt ℂ J 0 :=
    (hHqa _ (unit_disk_mul_mem has h0)).comp (analyticAt_const.mul analyticAt_id)
  have hkp (t : ℂ) (ht : t∈ball 0 1) :
      bivariateEval (homogenizedPolynomial p) t (k t)=1+c*t^n := by
    by_cases ht₀ : t=0
    · simp [ht₀,hk0,homogenizedPolynomial_eval_zero p hp,hn.ne']
    have e := hgq (a*t) (unit_disk_mul_mem has ht)
    rw [homogenizedPolynomial_eval_nonzero _ _ _ (mul_ne_zero ha ht₀),hdq,hq,mul_pow] at e
    have e' : a*(gq (a*t)/(a*t))=k t/t := by dsimp only [k]; field_simp
    rw [e'] at e
    have he : t^n*(p.eval (k t/t)-c)=1 := by
      calc
        _ = (a^n*t^n)*((a^n)⁻¹*(p.eval (k t/t)-c)) := by field_simp
        _ = 1 := e
    rw [homogenizedPolynomial_eval_nonzero _ _ _ ht₀,hdp]
    linear_combination he
  have hsJ : (fun t => J t^2) =ᶠ[𝓝 0] exteriorJacobian k := by
    filter_upwards [isOpen_ball.mem_nhds h0] with t ht
    have hqt := hHq (a*t) (unit_disk_mul_mem has ht)
    have hder : deriv k t=deriv gq (a*t)*a := by
      simpa only [k,Function.comp_def,id_eq,mul_one] using
        ((hgqa _ (unit_disk_mul_mem has ht)).differentiableAt.hasDerivAt.comp t
          ((hasDerivAt_id t).const_mul a)).deriv
    change Hq (a*t)^2=k t-t*deriv k t
    rw [hqt,exteriorJacobian,hder]
    dsimp only [k]
    ring
  obtain ⟨D,hDa,hD0,hD⟩ := bivariate_analytic_divided_difference (homogenizedPolynomial p)
    g k (hga 0 h0) hka (hg0.trans hk0.symm)
  rw [hg0,homogenizedPolynomial_partial_y_origin p hp,hdp] at hD0
  have hn₀ : (n:ℂ)≠0 := Nat.cast_ne_zero.mpr hn.ne'
  have hD₀ : D 0≠0 := hD0 ▸ hn₀
  let K : ℂ → ℂ := fun t => -c/D t
  have hKa : AnalyticAt ℂ K 0 := analyticAt_const.div hDa hD₀
  have he : (fun t => g t-k t) =ᶠ[𝓝 0] (fun t => t^n*K t) := by
    filter_upwards [isOpen_ball.mem_nhds h0,hDa.continuousAt.eventually_ne hD₀] with t ht hdt
    have hsub := hD t
    rw [hg t ht,hkp t ht] at hsub
    dsimp only [K]
    rw [←mul_div_assoc,eq_div_iff hdt]
    linear_combination -hsub
  have hc := exterior_sqrt_coefficient_of_contact n hn g k H J K
    (hga 0 h0) hka (hHa 0 h0) hJa hKa hH0 hJ0
    (Filter.mem_of_superset (isOpen_ball.mem_nhds h0) hH) hsJ he
  dsimp only [J,K] at hc
  rw [iteratedDeriv_unit_disk_dilation Hq hHqa a has n,hD0] at hc
  have hfac : (1-(n:ℂ))*(-c/(n:ℂ))/2=((1-(n:ℂ)⁻¹)/2)*c := by field_simp; ring
  rw [hfac] at hc
  linear_combination hc
end EHP
end
end
