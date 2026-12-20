import Conjectures.Erdos.P114.M0026
noncomputable section
open Finset Complex
namespace EHP
def centeredValueVariance {m : ℕ} (v : Fin m → ℂ) : ℂ :=
  ∑ i, (v i - (∑ j, v j)/(m:ℂ))^2
private theorem real_pair_sq_le_twice_sum {m : ℕ} (x : Fin m → ℝ)
    (i j : Fin m) (y : ℝ) : (x i-x j)^2 ≤ 2*(∑ l, (x l-y)^2) := by
  by_cases hij : i=j
  · subst j
    have h := sum_nonneg (s:=univ) fun l _ => sq_nonneg (x l-y)
    simpa using h
  have hsub := sum_le_sum_of_subset_of_nonneg (subset_univ ({i,j} : Finset (Fin m)))
    (fun l _ _ => sq_nonneg (x l-y))
  have hpair : (x i-y)^2+(x j-y)^2 ≤ ∑ l, (x l-y)^2 := by simpa [hij] using hsub
  nlinarith only [hpair,sq_nonneg (x i+x j-2*y)]
theorem collinear_variance_pair_lower {m : ℕ} (hm : 0<m) (v : Fin m → ℂ)
    (a b : ℂ) (x : Fin m → ℝ) (hv : ∀ i, v i=a+b*(x i:ℂ)) (i j : Fin m) :
    ‖v i-v j‖^2 ≤ 2*‖centeredValueVariance v‖ := by
  let y := (∑ k, x k)/(m:ℝ)
  have hm₀ : (m:ℂ)≠0 := by exact_mod_cast hm.ne'
  have hmean : (∑ k, v k)/(m:ℂ) = a+b*(y:ℂ) := by
    simp only [hv,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_sum,
      y,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_natCast]
    field_simp
  have hV : centeredValueVariance v = b^2 * ((∑ k, (x k-y)^2 : ℝ) : ℂ) := by
    unfold centeredValueVariance
    rw [hmean]
    simp only [Complex.ofReal_sum,mul_sum,Complex.ofReal_pow,Complex.ofReal_sub]
    apply sum_congr rfl
    intro k _
    rw [hv]
    ring
  have hdiff : v i-v j = b*((x i-x j:ℝ):ℂ) := by rw [hv,hv,Complex.ofReal_sub]; ring
  rw [hdiff,hV,norm_mul,norm_mul,norm_pow,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,sq_abs,
    abs_of_nonneg (sum_nonneg (fun k _ => sq_nonneg (x k-y)))]
  have h := mul_le_mul_of_nonneg_left (real_pair_sq_le_twice_sum x i j y) (sq_nonneg ‖b‖)
  linarith only [h]
theorem centeredValueVariance_eq {m : ℕ} (v : Fin m → ℂ) (hm : 0<m) :
    centeredValueVariance v = (∑ i, (v i)^2) - (∑ i, v i)^2/(m:ℂ) := by
  let y := (∑ i, v i)/(m:ℂ)
  have he (i : Fin m) : (v i-y)^2 = (v i)^2 - (2*y)*v i + y^2 := by ring
  change (∑ i, (v i-y)^2) = _
  simp only [he,sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul]
  have hm₀ : (m:ℂ)≠0 := by exact_mod_cast hm.ne'
  dsimp only [y]
  field_simp
  ring
theorem polynomial_sample_power_sums {m : ℕ} (ξ v : Fin m → ℂ)
    (s : Finset ℕ) (b : ℕ → ℂ) (hv : ∀ i, v i=∑ j∈s, b j*ξ i^j) :
    (∑ i, v i) = (∑ j∈s, b j*(∑ i, ξ i^j)) ∧
    (∑ i, (v i)^2) = ∑ j∈s, ∑ k∈s, (b j*b k)*(∑ i, ξ i^(j+k)) := by
  constructor
  ·
    simp only [hv,mul_sum]
    rw [sum_comm]
  · have he (i : Fin m) : (v i)^2 = ∑ j∈s, ∑ k∈s, (b j*b k)*ξ i^(j+k) := by
      rw [hv,sq,sum_mul]
      apply sum_congr rfl
      intro j _
      rw [mul_sum]
      exact sum_congr rfl fun k _ => by rw [pow_add]; ring
    simp_rw [he]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    rw [mul_sum]
theorem variance_of_polynomial_root_samples {m : ℕ} (hm : 0<m) (ξ v : Fin m → ℂ)
    (s : Finset ℕ) (b : ℕ → ℂ) (hv : ∀ i, v i=∑ j∈s, b j*ξ i^j)
    (A M : ℕ → ℝ) (hA : ∀ j∈s, ‖b j‖≤A j)
    (hfirst : ∀ j∈s, ‖∑ i, ξ i^j‖≤M j)
    (hsecond : ∀ j∈s, ∀ k∈s, ‖∑ i, ξ i^(j+k)‖≤M (j+k)) :
    ‖centeredValueVariance v‖ ≤
      (∑ j∈s, ∑ k∈s, A j*A k*M (j+k)) + (∑ j∈s, A j*M j)^2/(m:ℝ) := by
  obtain ⟨h₁,h₂⟩ := polynomial_sample_power_sums ξ v s b hv
  have hb₁ : ‖∑ i, v i‖ ≤ ∑ j∈s, A j*M j := by
    rw [h₁]
    apply (norm_sum_le _ _).trans
    exact sum_le_sum fun j hj => by
      rw [norm_mul]
      exact mul_le_mul (hA j hj) (hfirst j hj) (norm_nonneg _) ((norm_nonneg _).trans (hA j hj))
  have hb₂ : ‖∑ i, (v i)^2‖ ≤ ∑ j∈s, ∑ k∈s, A j*A k*M (j+k) := by
    rw [h₂]
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro j hj
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro k hk
    simp only [norm_mul]
    have hj₀ := (norm_nonneg _).trans (hA j hj)
    have hk₀ := (norm_nonneg _).trans (hA k hk)
    exact mul_le_mul (mul_le_mul (hA j hj) (hA k hk) (norm_nonneg _) hj₀)
      (hsecond j hj k hk) (norm_nonneg _) (mul_nonneg hj₀ hk₀)
  rw [centeredValueVariance_eq v hm]
  apply (norm_sub_le _ _).trans (add_le_add hb₂ ?_)
  rw [norm_div,norm_pow,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hb₁ 2) (Nat.cast_nonneg m)
end EHP
