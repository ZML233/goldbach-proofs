import Conjectures.Erdos.P114.M0382
import Conjectures.Erdos.P114.M0392
import Conjectures.Erdos.P114.M0669
import Mathlib.Algebra.Polynomial.EraseLead
section
noncomputable section
open Complex Polynomial Filter Metric Set Finset
open scoped Topology BigOperators
namespace EHP
theorem homogenized_comp_eval (p Q : ℂ[X]) (hp : p.Monic) (hQ : Q.Monic)
    (hn : 0 < p.natDegree) (t y : ℂ) :
    bivariateEval (homogenizedPolynomial (Q.comp p)) t y =
    bivariateEval (homogenizedPolynomial Q) (t^p.natDegree)
      (bivariateEval (homogenizedPolynomial p) t y) := by
  by_cases ht : t = 0
  · subst t
    rw [zero_pow hn.ne', homogenizedPolynomial_eval_zero p hp,
      homogenizedPolynomial_eval_zero Q hQ,
      homogenizedPolynomial_eval_zero _ (hQ.comp hp hn.ne'), natDegree_comp,
      Nat.mul_comm Q.natDegree p.natDegree, pow_mul]
  · rw [homogenizedPolynomial_eval_nonzero _ _ _ ht,
      homogenizedPolynomial_eval_nonzero _ _ _ (pow_ne_zero _ ht),
      homogenizedPolynomial_eval_nonzero _ _ _ ht, eval_comp, natDegree_comp,
      Nat.mul_comm Q.natDegree p.natDegree, pow_mul,
      mul_div_cancel_left₀ _ (pow_ne_zero _ ht)]
theorem centered_target_composition (p Q : ℂ[X]) (hp : p.Monic) (hQ : Q.Monic)
    (hn : 2 ≤ p.natDegree) (hm : 0 < Q.natDegree) (hc : IsCentered p) :
    IsCentered (Q.comp p) := by
  have htop : Q.eraseLead + X^Q.natDegree = Q := by
    simpa only [hQ.leadingCoeff, C_1, one_mul] using Q.eraseLead_add_C_mul_X_pow
  have hcomp : Q.comp p = Q.eraseLead.comp p + p^Q.natDegree := by
    conv_lhs => rw [← htop]
    rw [add_comp, pow_comp, X_comp]
  have hgap : (Q.eraseLead.comp p).natDegree < Q.natDegree*p.natDegree-1 := by
    rw [natDegree_comp]
    have hprev := Nat.mul_le_mul_right p.natDegree Q.eraseLead_natDegree_le
    have hprod : (Q.natDegree-1)*p.natDegree+p.natDegree =
        Q.natDegree*p.natDegree := by
      rw [← Nat.succ_mul, show (Q.natDegree-1).succ = Q.natDegree by omega]
    omega
  have hnext : p.nextCoeff = 0 := (nextCoeff_of_natDegree_pos (by omega)).trans hc
  unfold IsCentered
  rw [natDegree_comp, hcomp, coeff_add, coeff_eq_zero_of_natDegree_lt hgap, zero_add,
    ← natDegree_pow p Q.natDegree,
    ← nextCoeff_of_natDegree_pos (by rw [natDegree_pow]; exact Nat.mul_pos hm (by omega)),
    hp.nextCoeff_pow, hnext, nsmul_zero]
theorem exterior_multiplier_composition_coeff (p Q : ℂ[X])
    (hp : p.Monic) (hQ : Q.Monic) (hn : 0 < p.natDegree) (hm : 0 < Q.natDegree)
    (g k : ℂ → ℂ) (hg0 : g 0 = 1) (hk0 : k 0 = 1)
    (hga : AnalyticAt ℂ g 0) (hka : AnalyticAt ℂ k 0)
    (hg : ∀ᶠ t in 𝓝 (0:ℂ), bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (hk : ∀ᶠ t in 𝓝 (0:ℂ), bivariateEval (homogenizedPolynomial (Q.comp p)) t (k t) = 1)
    {j : ℕ} (hj : j < p.natDegree) :
    PowerSeries.coeff j (analyticTaylorSeries g) =
      PowerSeries.coeff j (analyticTaylorSeries k) := by
  obtain ⟨D, hDa, hD0, hD⟩ := bivariate_analytic_divided_difference
    (homogenizedPolynomial (Q.comp p)) g k hga hka (hg0.trans hk0.symm)
  rw [hg0, homogenizedPolynomial_partial_y_origin _ (hQ.comp hp hn.ne'), natDegree_comp] at hD0
  have hDne : D 0 ≠ 0 := hD0 ▸ Nat.cast_ne_zero.mpr (Nat.mul_pos hm hn).ne'
  let B : ℂ → ℂ := fun t => Q.reverse.divX.eval (t^p.natDegree)
  have hB : AnalyticAt ℂ B 0 :=
    (AnalyticOnNhd.eval_polynomial Q.reverse.divX _ (Set.mem_univ _)).comp (analyticAt_id.pow _)
  have hQ0 : Q.reverse.coeff 0 = 1 := by rw [coeff_zero_reverse, hQ.leadingCoeff]
  have hrev (t : ℂ) : Q.reverse.eval (t^p.natDegree) =
      t^p.natDegree * B t + 1 := by
    have he := congrArg (fun q : ℂ[X] => q.eval (t^p.natDegree)) Q.reverse.X_mul_divX_add
    simpa only [eval_add, eval_mul, eval_X, eval_C, hQ0] using he.symm
  have he : (fun t => g t-k t) =ᶠ[𝓝 (0:ℂ)] (fun t => t^p.natDegree*(B t/D t)) := by
    filter_upwards [hg, hk, hDa.continuousAt.eventually_ne hDne] with t hg' hk' hdt
    have hd := hD t
    rw [hk', homogenized_comp_eval p Q hp hQ hn, hg', homogenizedPolynomial_eval_one Q hQ,
      hrev] at hd
    rw [← mul_div_assoc, eq_div_iff hdt]
    linear_combination -hd
  have hs := analyticTaylorSeries_congr _ _ he
  rw [analyticTaylorSeries_sub g k hga hka,
    analyticTaylorSeries_mul (fun t : ℂ => t^p.natDegree) (fun t => B t/D t)
      (analyticAt_id.pow _) (hB.div hDa hDne),
    analyticTaylorSeries_pow (fun t : ℂ => t) analyticAt_id, analyticTaylorSeries_id] at hs
  have h := congrArg (PowerSeries.coeff j) hs
  simpa only [map_sub, PowerSeries.coeff_X_pow_mul', ite_eq_right (Nat.not_le_of_lt hj),
    sub_eq_zero] using h
end EHP
end
end
section
noncomputable section
open Complex Polynomial Filter Metric Set Finset
open scoped Topology BigOperators
namespace EHP
theorem exterior_area_of_target_composition (p Q : ℂ[X])
    (hp : p.Monic) (hQ : Q.Monic) (hn : 2 ≤ p.natDegree) (hm : 0 < Q.natDegree)
    (hc : IsCentered p) (a : ℝ) (ha : 0<a) (ha1 : a≤1)
    (hcv : ∀ ζ, IsCriticalPoint (Q.comp p) ζ →
      ‖(Q.comp p).eval ζ‖ ≤ a^(Q.natDegree*p.natDegree))
    (g : ℂ → ℂ) (hg0 : g 0=1) (hga : AnalyticAt ℂ g 0)
    (hg : ∀ᶠ t in 𝓝 (0:ℂ), bivariateEval (homogenizedPolynomial p) t (g t)=1)
    (N : ℕ) (hN : N+1 < p.natDegree) :
    ∑ j∈range N, (j+1:ℝ)*(‖PowerSeries.coeff (j+2) (analyticTaylorSeries g)‖/a^(j+2))^2 ≤ 1 := by
  let D := Q.comp p
  let q := affineNormalizedPolynomial D (a:ℂ) 0
  have ha₀ : (a:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have ha_norm : ‖(a:ℂ)‖=a := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha]
  have hd : D.natDegree = Q.natDegree * p.natDegree := natDegree_comp
  have hD : D.Monic := hQ.comp hp (by omega)
  have hdq : q.natDegree=D.natDegree := affineNormalizedPolynomial_natDegree D _ _ ha₀
  have hq : q.Monic := affineNormalizedPolynomial_monic D hD _ _ ha₀
  have hqn : 0 < q.natDegree := hdq ▸ hd ▸ Nat.mul_pos hm (by omega)
  have hcq : IsCentered q := affineNormalizedPolynomial_centered_zero D
    (centered_target_composition p Q hp hQ hn hm hc) _ ha₀
  have hv (ζ : ℂ) (hζ : IsCriticalPoint q ζ) : ‖q.eval ζ‖ ≤ 1 := by
    have hz := (affineNormalizedPolynomial_critical D (a:ℂ) 0 ζ ha₀).mp hζ
    rw [add_zero] at hz
    change ‖(affineNormalizedPolynomial D (a:ℂ) 0).eval ζ‖ ≤ 1
    rw [affineNormalizedPolynomial_eval, add_zero, norm_mul, norm_inv, norm_pow, ha_norm,
      ← div_eq_inv_mul, div_le_one (pow_pos ha _), hd]
    exact hcv _ hz
  obtain ⟨gq,hgq0,hgqa,hgqp⟩ := exists_exterior_multiplier_on_unitDisk q hq hqn hv
  have hgq (t : ℂ) (ht : t∈ball 0 1) := (hgqp t ht).1
  let k : ℂ → ℂ := fun t => gq ((a:ℂ)*t)
  have hk0 : k 0=1 := by simp [k,hgq0]
  have h0 : (0:ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have has : ‖(a:ℂ)‖≤1 := ha_norm.le.trans ha1
  have hka : AnalyticAt ℂ k 0 :=
    (hgqa _ (unit_disk_mul_mem has h0)).comp (analyticAt_const.mul analyticAt_id)
  have hk : ∀ᶠ t in 𝓝 (0:ℂ), bivariateEval (homogenizedPolynomial D) t (k t)=1 := by
    filter_upwards [isOpen_ball.mem_nhds h0] with t ht
    by_cases ht₀ : t=0
    · simp [ht₀,hk0,homogenizedPolynomial_eval_zero D hD]
    have he := hgq ((a:ℂ)*t) (unit_disk_mul_mem has ht)
    rw [homogenizedPolynomial_eval_nonzero _ _ _ (mul_ne_zero ha₀ ht₀),hdq] at he
    change ((a:ℂ)*t)^D.natDegree*(affineNormalizedPolynomial D (a:ℂ) 0).eval
      (gq ((a:ℂ)*t)/((a:ℂ)*t))=1 at he
    rw [affineNormalizedPolynomial_eval,add_zero,mul_pow] at he
    have e : (a:ℂ)*(gq ((a:ℂ)*t)/((a:ℂ)*t))=k t/t := by dsimp only [k]; field_simp
    rw [e] at he
    rw [homogenizedPolynomial_eval_nonzero _ _ _ ht₀]
    convert he using 1
    field_simp
  have hcoeff (j : ℕ) (hj : j<p.natDegree) :
      ‖PowerSeries.coeff j (analyticTaylorSeries g)‖/a^j =
      ‖PowerSeries.coeff j (analyticTaylorSeries gq)‖ := by
    rw [exterior_multiplier_composition_coeff p Q hp hQ (by omega) hm g k
      hg0 hk0 hga hka hg hk hj]
    have he : PowerSeries.coeff j (analyticTaylorSeries k) =
        (a:ℂ)^j*PowerSeries.coeff j (analyticTaylorSeries gq) := by
      rw [analyticTaylorSeries_coeff,analyticTaylorSeries_coeff]
      dsimp only [k]
      rw [iteratedDeriv_unit_disk_dilation gq hgqa (a:ℂ) has j]
      ring
    rw [he,norm_mul,norm_pow,ha_norm,mul_div_cancel_left₀ _ (pow_ne_zero _ ha.ne')]
  calc
    _ = ∑ j∈range N, (j+1:ℝ)*‖PowerSeries.coeff (j+2) (analyticTaylorSeries gq)‖^2 := by
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := mem_range.mp hj
      rw [hcoeff (j+2) (by omega)]
    _ ≤ 1 := polynomial_exterior_area_bound q hq hqn hcq hv gq hgq0 hgqa hgq N
end EHP
end
end
