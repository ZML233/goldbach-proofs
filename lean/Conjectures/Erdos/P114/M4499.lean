import Conjectures.Erdos.P114.M0537
import Conjectures.Erdos.P114.M4385
import Conjectures.Erdos.P114.M0630
import Conjectures.Erdos.P114.M0646
noncomputable section
open Complex Polynomial Metric Set Finset
open scoped Topology InnerProductSpace BigOperators
namespace EHP
open Certificates.ExteriorTrace
theorem nonic_exterior_first_moment (q : ℂ[X]) (hq : q.Monic) (hd : q.natDegree=9)
    (hc : IsCentered q) (g H : ℂ → ℂ)
    (hg0 : g 0=1) (hga : AnalyticOnNhd ℂ g (ball (0:ℂ) 1))
    (hg : ∀ t∈ball (0:ℂ) 1, bivariateEval (homogenizedPolynomial q) t (g t)=1)
    (hH0 : H 0=1) (hHa : AnalyticOnNhd ℂ H (ball (0:ℂ) 1))
    (hH : ∀ t∈ball (0:ℂ) 1, H t^2=exteriorJacobian g t) :
    let h := fun j => iteratedDeriv j H 0/(j.factorial:ℂ)
    ∃ ζ : Fin 8 → ℂ, (∀ i, IsCriticalPoint q (ζ i)) ∧
      h 9 = (∑ i, q.eval (ζ i))/18 + remainder9 h := by
  obtain ⟨g0,g1,u0,hsqrt,he⟩ := exterior_inverse_jet_equations q 9 hq hd (by decide)
    hc g H hg0 hga hg hH0 hHa hH
  obtain ⟨ζ,S,hζ,hs,hmean⟩ := exists_critical_value_first_moment q 9 (by decide) hq hd
  refine ⟨ζ,hζ,?_⟩
  have hc8 : q.coeff 8=0 := by simpa [IsCentered,hd] using hc
  have hh := identity9 q hq hd hc8 _ _ S g0 g1 u0 hsqrt he hs
  simp only [Nat.reduceSub,Nat.cast_ofNat] at hmean
  rw [←hmean] at hh
  simpa only [analyticTaylorSeries_coeff] using hh
private theorem nonic_remainder_norm (h : ℕ → ℂ) :
    ‖remainder9 h‖ ≤ nonicLogMajorant ‖h 2‖ ‖h 3‖ ‖h 4‖ ‖h 5‖ ‖h 6‖ ‖h 7‖ := by
  have ha {x y : ℂ} {A : ℝ} (hx : ‖x‖≤A) : ‖x+y‖≤A+‖y‖ :=
    (norm_add_le _ _).trans (add_le_add hx le_rfl)
  have hs {x y : ℂ} {A : ℝ} (hx : ‖x‖≤A) : ‖x-y‖≤A+‖y‖ :=
    (norm_sub_le _ _).trans (add_le_add hx le_rfl)
  have hh : ‖remainder9 h‖ ≤ ‖h 2*h 7‖+‖h 3*h 6‖+‖h 4*h 5‖+
      ‖(h 2)^2*h 5‖+‖2*h 2*h 3*h 4‖+‖(h 3)^3/3‖+‖(h 2)^3*h 3‖ :=
    ha (hs (hs (hs (ha (norm_add_le _ _)))))
  simpa [nonicLogMajorant,norm_mul,norm_pow,norm_div] using hh
theorem nonic_normalized_exterior_projection (q : ℂ[X]) (hq : q.Monic)
    (hd : q.natDegree=9) (hc : IsCentered q) (u : ℂ) (hu : ‖u‖=1)
    (hcv : ∀ ζ, IsCriticalPoint q ζ → ‖q.eval ζ‖≤1)
    (hproj : ∀ ζ, IsCriticalPoint q ζ → -(10/27)≤⟪q.eval ζ,u⟫_ℝ)
    (g H : ℂ → ℂ) (hg0 : g 0=1) (hga : AnalyticOnNhd ℂ g (ball (0:ℂ) 1))
    (hg : ∀ t∈ball (0:ℂ) 1, bivariateEval (homogenizedPolynomial q) t (g t)=1)
    (hH0 : H 0=1) (hH1 : deriv H 0=0) (hHa : AnalyticOnNhd ℂ H (ball (0:ℂ) 1))
    (hH : ∀ t∈ball (0:ℂ) 1, H t^2=exteriorJacobian g t) :
    -(292/243) ≤ ⟪iteratedDeriv 9 H 0/((9:ℕ).factorial:ℂ),u⟫_ℝ := by
  let h (j : ℕ) := iteratedDeriv j H 0/(j.factorial:ℂ)
  obtain ⟨ζ,hζ,ht⟩ := nonic_exterior_first_moment q hq hd hc g H hg0 hga hg hH0 hHa hH
  change h 9 = (∑ i, q.eval (ζ i))/18 + remainder9 h at ht
  have hinner (z : ℂ) : -‖z‖ ≤ ⟪z,u⟫_ℝ := by
    have hx := abs_real_inner_le_norm z u
    rw [hu,mul_one] at hx
    exact (abs_le.mp hx).1
  by_contra! hbad
  change ⟪h 9,u⟫_ℝ < -(292/243) at hbad
  have hlow : 292/243 < ‖h 9‖ := by linarith only [hbad,hinner (h 9)]
  have hsq := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤292/243) hlow.le 2
  obtain ⟨hs,hsum⟩ := exterior_coefficient_square_sum_bound q hq (by omega) hcv
    g H hg0 hga hg hH0 hH1 hHa hH
  have htail : Summable (fun j => ‖h (j+2)‖^2) := (summable_nat_add_iff 2).mpr hs
  have ht8 := (htail.sum_le_tsum (range 8) (fun j _ => sq_nonneg ‖h (j+2)‖)).trans hsum
  rw [hd] at ht8
  have hb := ht8.trans nonic_universal_energy
  norm_num only [sum_range_succ,sum_range_zero,Nat.reduceAdd,zero_add] at hb
  have henergy : ‖h 2‖^2+‖h 3‖^2+‖h 4‖^2+‖h 5‖^2+‖h 6‖^2+‖h 7‖^2 ≤ 1 := by
    linarith only [hb,hsq,sq_nonneg ‖h 8‖]
  have hr := (nonic_remainder_norm h).trans
    (nonicLogMajorant_le (norm_nonneg _) (norm_nonneg _) henergy)
  have hm := sum_le_sum (s:=Finset.univ) (fun i _ => hproj (ζ i) (hζ i))
  simp only [sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hm
  have ht' : h 9 = (1/18:ℝ) • (∑ i, q.eval (ζ i)) + remainder9 h := by
    rw [ht,Complex.real_smul]; push_cast; ring
  rw [ht',inner_add_left,real_inner_smul_left,sum_inner] at hbad
  linarith only [hm,hr,hbad,hinner (remainder9 h)]
end EHP
