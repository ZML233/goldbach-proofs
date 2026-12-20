import Conjectures.Erdos.P114.M1373
import Conjectures.Erdos.P114.M0001
import Conjectures.Erdos.P114.M0100
section
noncomputable section
open Polynomial Complex
namespace EHP
theorem quartic_sum_critical_values (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree = 4) (hc : IsCentered p) :
    (p.derivative.roots.map p.eval).sum = 3 * p.coeff 0 - (p.coeff 2) ^ 2 / 2 := by
  classical
  have hc3 : p.coeff 3 = 0 := by simpa only [IsCentered, hd, Nat.reduceSub] using hc
  have hpoly := monic_quartic_expansion p hp hd
  rw [hc3, C_0, zero_mul, add_zero] at hpoly
  have hder : p.derivative = C 4 * X ^ 3 + C (2 * p.coeff 2) * X + C (p.coeff 1) := by
    conv_lhs => rw [hpoly]
    simp only [derivative_add, derivative_C, derivative_C_mul, derivative_X_pow,
      derivative_X, mul_one, add_zero, C_mul]
    norm_num
    ring
  have hdeg : p.derivative.natDegree = 3 := by rw [natDegree_derivative, hd]
  have hcard : p.derivative.roots.card = 3 := by
    rw [← (IsAlgClosed.splits p.derivative).natDegree_eq_card_roots, hdeg]
  obtain ⟨ζ₁, ζ₂, ζ₃, hroots⟩ := Multiset.card_eq_three.mp hcard
  have hlc : p.derivative.leadingCoeff = 4 := by
    rw [← coeff_natDegree, hdeg, hder]
    simp
  have hprod := (IsAlgClosed.splits p.derivative).eq_prod_roots
  rw [hroots, hlc] at hprod
  simp at hprod
  have hexp : p.derivative = C 4 * X ^ 3 - C (4 * (ζ₁ + ζ₂ + ζ₃)) * X ^ 2 +
      C (4 * (ζ₁ * ζ₂ + ζ₁ * ζ₃ + ζ₂ * ζ₃)) * X - C (4 * ζ₁ * ζ₂ * ζ₃) := by
    rw [hprod]
    simp only [map_add, map_mul]
    ring
  have he2 := congrArg (fun q : ℂ[X] => q.coeff 2) (hder.symm.trans hexp)
  have he1 := congrArg (fun q : ℂ[X] => q.coeff 1) (hder.symm.trans hexp)
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at he2 he1
  norm_num at he2 he1
  have hz : ζ₃ = -ζ₁ - ζ₂ := by linear_combination he2
  have hA : p.coeff 2 = -2 * (ζ₁ ^ 2 + ζ₁ * ζ₂ + ζ₂ ^ 2) := by
    rw [hz] at he1
    linear_combination he1 / 2
  rw [hroots]
  simp
  conv_lhs => rw [hpoly]
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]
  rw [hz, hA]
  ring
theorem quartic_exterior_coefficient_critical_sum (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree = 4) (hc : IsCentered p)
    (g H : ℂ → ℂ) (hg0 : g 0 = 1)
    (hga : AnalyticOnNhd ℂ g (Metric.ball (0 : ℂ) 1))
    (hg : ∀ t ∈ Metric.ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (hH0 : H 0 = 1) (hHa : AnalyticOnNhd ℂ H (Metric.ball (0 : ℂ) 1))
    (hH : ∀ t ∈ Metric.ball (0 : ℂ) 1, H t ^ 2 = exteriorJacobian g t) :
    iteratedDeriv 4 H 0 / ((4 : ℕ).factorial : ℂ) =
      (p.derivative.roots.map p.eval).sum / 8 + (-p.coeff 2 / 4) ^ 2 / 8 := by
  rw [quartic_exterior_sqrt_coefficient p hp hd hc g H hg0 hga hg hH0 hHa hH,
    quartic_sum_critical_values p hp hd hc]
  ring
end EHP
end
end
section
noncomputable section
open Polynomial Complex
namespace EHP
theorem centered_quartic_critical_parameters (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree = 4) (hc : IsCentered p) :
    ∃ s t : ℂ, p.derivative.roots = {s, t, -s - t} ∧
      p.coeff 2 = -2 * (s ^ 2 + s * t + t ^ 2) ∧
      p.coeff 1 = 4 * s * t * (s + t) := by
  classical
  have hc3 : p.coeff 3 = 0 := by simpa only [IsCentered, hd, Nat.reduceSub] using hc
  have hpoly := monic_quartic_expansion p hp hd
  rw [hc3, C_0, zero_mul, add_zero] at hpoly
  have hder : p.derivative = C 4 * X ^ 3 + C (2 * p.coeff 2) * X + C (p.coeff 1) := by
    conv_lhs => rw [hpoly]
    simp only [derivative_add, derivative_C, derivative_C_mul, derivative_X_pow,
      derivative_X, mul_one, add_zero, C_mul]
    norm_num
    ring
  have hdeg : p.derivative.natDegree = 3 := by rw [natDegree_derivative, hd]
  have hcard : p.derivative.roots.card = 3 := by
    rw [← (IsAlgClosed.splits p.derivative).natDegree_eq_card_roots, hdeg]
  obtain ⟨s, t, u, hroots⟩ := Multiset.card_eq_three.mp hcard
  have hlc : p.derivative.leadingCoeff = 4 := by
    rw [← coeff_natDegree, hdeg, hder]
    simp
  have hprod := (IsAlgClosed.splits p.derivative).eq_prod_roots
  rw [hroots, hlc] at hprod
  simp at hprod
  have hexp : p.derivative = C 4 * X ^ 3 - C (4 * (s + t + u)) * X ^ 2 +
      C (4 * (s * t + s * u + t * u)) * X - C (4 * s * t * u) := by
    rw [hprod]
    simp only [map_add, map_mul]
    ring
  have he2 := congrArg (fun q : ℂ[X] => q.coeff 2) (hder.symm.trans hexp)
  have he1 := congrArg (fun q : ℂ[X] => q.coeff 1) (hder.symm.trans hexp)
  have he0 := congrArg (fun q : ℂ[X] => q.coeff 0) (hder.symm.trans hexp)
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at he2 he1 he0
  norm_num at he2 he1 he0
  have hu : u = -s - t := by linear_combination he2
  have hA : p.coeff 2 = -2 * (s ^ 2 + s * t + t ^ 2) := by
    rw [hu] at he1
    linear_combination he1 / 2
  have hB : p.coeff 1 = 4 * s * t * (s + t) := by
    rw [hu] at he0
    linear_combination he0
  exact ⟨s, t, by simpa only [hu] using hroots, hA, hB⟩
end EHP
end
end
section
noncomputable section
open Complex
namespace EHP
theorem quartic_critical_invariant_identity (s t A B C : ℂ)
    (hA : A = -2 * (s ^ 2 + s * t + t ^ 2))
    (hB : B = 4 * s * t * (s + t)) :
    let V : ℂ → ℂ := fun z => z ^ 4 + A * z ^ 2 + B * z + C
    let m := C - A ^ 2 / 6
    let v₁ := V s - m
    let v₂ := V t - m
    let v₃ := V (-s - t) - m
    let x := v₁ * v₂ + v₁ * v₃ + v₂ * v₃
    let y := v₁ * v₂ * v₃
    3 * A ^ 8 + 96 * A ^ 4 * x - 768 * A ^ 2 * y - 256 * x ^ 2 = 0 := by
  dsimp only
  rw [hA, hB]
  ring
theorem quartic_invariant_real_bound (a δ : ℝ) (ha : 0 ≤ a) (hδ : 0 ≤ δ)
    (h : 3 * a ^ 4 ≤ 192 * a ^ 2 * δ ^ 2 +
      (16384 / 9) * a * δ ^ 3 + 1024 * δ ^ 4) : a ≤ 12 * δ := by
  by_cases hδ0 : δ = 0
  · subst δ
    norm_num at h
    have hz : a ^ 4 = 0 := le_antisymm (by linarith) (by positivity)
    have := (pow_eq_zero_iff (by norm_num : (4 : ℕ) ≠ 0)).mp hz
    simp [this]
  have hδp : 0 < δ := lt_of_le_of_ne hδ (Ne.symm hδ0)
  by_contra hn
  have hgt : 12 < a / δ := (lt_div_iff₀ hδp).mpr (lt_of_not_ge hn)
  have hnrm : 3 * (a / δ) ^ 4 ≤ 192 * (a / δ) ^ 2 + (16384 / 9) * (a / δ) + 1024 := by
    have h' := (div_le_div_iff_of_pos_right (pow_pos hδp 4)).mpr h
    convert! h' using 1 <;> field_simp
  have hp3 := pow_nonneg (sub_nonneg.mpr hgt.le) 3
  have hp4 := pow_nonneg (sub_nonneg.mpr hgt.le) 4
  have hp2 := sq_nonneg (a / δ - 12)
  nlinarith
theorem quartic_coefficient_bound_of_invariants (A x y : ℂ) (δ : ℝ)
    (hδ : 0 ≤ δ) (hx : ‖x‖ ≤ 2 * δ ^ 2) (hy : ‖y‖ ≤ (64 / 27) * δ ^ 3)
    (he : 3 * A ^ 8 + 96 * A ^ 4 * x - 768 * A ^ 2 * y - 256 * x ^ 2 = 0) :
    ‖A‖ ^ 2 ≤ 12 * δ := by
  have he' : (3 : ℂ) * A ^ 8 = -96 * A ^ 4 * x + 768 * A ^ 2 * y + 256 * x ^ 2 := by
    linear_combination he
  have hnorm : 3 * ‖A‖ ^ 8 ≤ 96 * ‖A‖ ^ 4 * ‖x‖ + 768 * ‖A‖ ^ 2 * ‖y‖ + 256 * ‖x‖ ^ 2 := by
    calc
      3 * ‖A‖ ^ 8 = ‖(3 : ℂ) * A ^ 8‖ := by simp
      _ = ‖-96 * A ^ 4 * x + 768 * A ^ 2 * y + 256 * x ^ 2‖ := congrArg norm he'
      _ ≤ ‖-96 * A ^ 4 * x + 768 * A ^ 2 * y‖ + ‖256 * x ^ 2‖ := norm_add_le _ _
      _ ≤ (‖-96 * A ^ 4 * x‖ + ‖768 * A ^ 2 * y‖) + ‖256 * x ^ 2‖ := add_le_add (norm_add_le _ _) (le_refl _)
      _ = _ := by norm_num [norm_mul, norm_pow]
  have hx2 : ‖x‖ ^ 2 ≤ (2 * δ ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hx 2
  have h1 := mul_le_mul_of_nonneg_left hx (show 0 ≤ 96 * ‖A‖ ^ 4 by positivity)
  have h2 := mul_le_mul_of_nonneg_left hy (show 0 ≤ 768 * ‖A‖ ^ 2 by positivity)
  apply quartic_invariant_real_bound (‖A‖ ^ 2) δ (by positivity) hδ
  nlinarith
end EHP
end
end
section
noncomputable section
open Complex
namespace EHP
theorem distance_from_three_value_mean (v₁ v₂ v₃ : ℂ) (δ : ℝ)
    (h12 : ‖v₁ - v₂‖ ≤ 2 * δ) (h13 : ‖v₁ - v₃‖ ≤ 2 * δ) :
    ‖v₁ - (v₁ + v₂ + v₃) / 3‖ ≤ 4 * δ / 3 := by
  have he : v₁ - (v₁ + v₂ + v₃) / 3 = ((v₁ - v₂) + (v₁ - v₃)) / 3 := by ring
  rw [he, norm_div]
  norm_num only [norm_ofNat]
  have H := norm_add_le (v₁ - v₂) (v₁ - v₃)
  linarith
theorem three_value_invariant_bounds (v₁ v₂ v₃ : ℂ) (δ : ℝ) (hδ : 0 ≤ δ)
    (h12 : ‖v₁ - v₂‖ ≤ 2 * δ) (h13 : ‖v₁ - v₃‖ ≤ 2 * δ)
    (h23 : ‖v₂ - v₃‖ ≤ 2 * δ) :
    let m := (v₁ + v₂ + v₃) / 3
    let u₁ := v₁ - m
    let u₂ := v₂ - m
    let u₃ := v₃ - m
    ‖u₁ * u₂ + u₁ * u₃ + u₂ * u₃‖ ≤ 2 * δ ^ 2 ∧
      ‖u₁ * u₂ * u₃‖ ≤ (64 / 27) * δ ^ 3 := by
  dsimp only
  let m := (v₁ + v₂ + v₃) / 3
  have h21 : ‖v₂ - v₁‖ ≤ 2 * δ := by simpa only [norm_sub_rev] using h12
  have h31 : ‖v₃ - v₁‖ ≤ 2 * δ := by simpa only [norm_sub_rev] using h13
  have h32 : ‖v₃ - v₂‖ ≤ 2 * δ := by simpa only [norm_sub_rev] using h23
  have hu1 : ‖v₁ - m‖ ≤ 4 * δ / 3 := distance_from_three_value_mean v₁ v₂ v₃ δ h12 h13
  have hu2 : ‖v₂ - m‖ ≤ 4 * δ / 3 := by
    have H := distance_from_three_value_mean v₂ v₁ v₃ δ h21 h23
    simpa only [m, add_comm v₂ v₁] using H
  have hu3 : ‖v₃ - m‖ ≤ 4 * δ / 3 := by
    have H := distance_from_three_value_mean v₃ v₁ v₂ δ h31 h32
    have he : (v₃ + v₁ + v₂) / 3 = m := by dsimp only [m]; ring
    simpa only [he] using H
  constructor
  · have he : (v₁ - m) * (v₂ - m) + (v₁ - m) * (v₃ - m) + (v₂ - m) * (v₃ - m) =
        -((v₁ - v₂) ^ 2 + (v₁ - v₃) ^ 2 + (v₂ - v₃) ^ 2) / 6 := by dsimp only [m]; ring
    change ‖(v₁ - m) * (v₂ - m) + (v₁ - m) * (v₃ - m) + (v₂ - m) * (v₃ - m)‖ ≤ _
    rw [he, norm_div, norm_neg]
    norm_num only [norm_ofNat]
    have H := (norm_add_le ((v₁ - v₂) ^ 2 + (v₁ - v₃) ^ 2) ((v₂ - v₃) ^ 2)).trans
      (add_le_add (norm_add_le ((v₁ - v₂) ^ 2) ((v₁ - v₃) ^ 2)) (le_refl _))
    simp only [norm_pow] at H
    have H12 := pow_le_pow_left₀ (norm_nonneg _) h12 2
    have H13 := pow_le_pow_left₀ (norm_nonneg _) h13 2
    have H23 := pow_le_pow_left₀ (norm_nonneg _) h23 2
    nlinarith
  · change ‖(v₁ - m) * (v₂ - m) * (v₃ - m)‖ ≤ _
    rw [norm_mul, norm_mul]
    calc
      ‖v₁ - m‖ * ‖v₂ - m‖ * ‖v₃ - m‖ ≤ (4 * δ / 3) * (4 * δ / 3) * (4 * δ / 3) := by
        gcongr
      _ = (64 / 27) * δ ^ 3 := by ring
end EHP
end
end
section
noncomputable section
open Polynomial Complex Metric Set
namespace EHP
theorem quartic_quadratic_coefficient_diameter (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree = 4) (hc : IsCentered p) :
    ‖p.coeff 2‖ ^ 2 ≤ 12 * (Metric.diam (criticalValues p) / 2) := by
  obtain ⟨s, t, hroots, hA, hB⟩ := centered_quartic_critical_parameters p hp hd hc
  have hne : p.derivative ≠ 0 := derivative_ne_zero.mpr (by omega)
  have hmem (ζ : ℂ) (hζ : ζ ∈ ({s, t, -s - t} : Multiset ℂ)) :
      p.eval ζ ∈ criticalValues p := by
    refine ⟨ζ, ?_, rfl⟩
    change p.derivative.eval ζ = 0
    exact (mem_roots hne).mp (by simpa only [hroots] using hζ)
  have hs : p.eval s ∈ criticalValues p := hmem s (by simp)
  have ht : p.eval t ∈ criticalValues p := hmem t (by simp)
  have hu : p.eval (-s - t) ∈ criticalValues p := hmem (-s - t) (by simp)
  let δ := Metric.diam (criticalValues p) / 2
  have hδ : 0 ≤ δ := by dsimp only [δ]; positivity
  have hbound (v w : ℂ) (hv : v ∈ criticalValues p) (hw : w ∈ criticalValues p) :
      ‖v - w‖ ≤ 2 * δ := by
    have H := Metric.dist_le_diam_of_mem
      (criticalValues_finite p (by omega)).isBounded hv hw
    rw [dist_eq_norm] at H
    dsimp only [δ]
    linarith
  obtain ⟨hx, hy⟩ := three_value_invariant_bounds (p.eval s) (p.eval t) (p.eval (-s - t)) δ hδ
    (hbound _ _ hs ht) (hbound _ _ hs hu) (hbound _ _ ht hu)
  apply quartic_coefficient_bound_of_invariants (p.coeff 2) _ _ δ hδ hx hy
  have Hsum := quartic_sum_critical_values p hp hd hc
  rw [hroots] at Hsum
  simp at Hsum
  have hm : (p.eval s + p.eval t + p.eval (-s - t)) / 3 =
      p.coeff 0 - (p.coeff 2) ^ 2 / 6 := by linear_combination Hsum / 3
  have hc3 : p.coeff 3 = 0 := by simpa only [IsCentered, hd, Nat.reduceSub] using hc
  have hpoly := monic_quartic_expansion p hp hd
  rw [hc3, C_0, zero_mul, add_zero] at hpoly
  have heval (z : ℂ) : p.eval z = z ^ 4 + p.coeff 2 * z ^ 2 + p.coeff 1 * z + p.coeff 0 := by
    conv_lhs => rw [hpoly]
    simp
  have H := quartic_critical_invariant_identity s t (p.coeff 2) (p.coeff 1) (p.coeff 0) hA hB
  dsimp only at H
  rw [← heval s, ← heval t, ← heval (-s - t), ← hm] at H
  exact H
end EHP
end
end
