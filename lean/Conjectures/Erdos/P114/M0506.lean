import Conjectures.Erdos.P114.M0159
import Conjectures.Erdos.P114.M0071
import Conjectures.Erdos.P114.M0470
import Conjectures.Erdos.P114.M0098
import Conjectures.Erdos.P114.M0427
import Conjectures.Erdos.P114.M0493
noncomputable section
open Finset Polynomial Complex Metric
namespace EHP
def reducedCriticalCoeff (F : ℂ[X]) (n j : ℕ) : ℂ :=
  (1-(j:ℂ)/(n:ℂ))*F.coeff j
theorem critical_value_as_reduced_sum (F : ℂ[X]) {n : ℕ} (hn : 0<n) (hd : F.natDegree=n)
    (ζ : ℂ) (hζ : IsCriticalPoint F ζ) :
    F.eval ζ-F.coeff 0 = ∑ j∈Ico 1 n, reducedCriticalCoeff F n j * ζ^j := by
  rw [sum_Ico_eq_sum_range]
  simpa only [reducedCriticalCoeff,Nat.add_comm 1] using
    eval_sub_constant_at_critical_point F n hn hd.le ζ hζ
private theorem first_derivative_eval_zero_iff (F : ℂ[X]) {n : ℕ} (hn : 0<n)
    (hd : F.natDegree=n) (ζ : ℂ) :
    (monicIteratedDerivative F 1).eval ζ=0 ↔ IsCriticalPoint F ζ := by
  have hn₀ : (n:ℂ)≠0 := by exact_mod_cast hn.ne'
  simp [monicIteratedDerivative,hd,hn₀,IsCriticalPoint]
private theorem critical_sample_coordinates (F : ℂ[X]) {n m : ℕ}
    (hn : 0<n) (hd : F.natDegree=n) (ξ : Fin m → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=(monicIteratedDerivative F 1).roots)
    (v₀ u : ℂ) (hcol : criticalValues F ⊆ Set.range (fun t : ℝ => v₀+u*(t:ℂ))) :
    ∃ x : Fin m → ℝ, ∀ i, F.eval (ξ i)-F.coeff 0=(v₀-F.coeff 0)+u*(x i:ℂ) := by
  have h (i : Fin m) := (first_derivative_eval_zero_iff F hn hd (ξ i)).mp
    (root_enumeration_eval_eq_zero _ ξ hξ i)
  have h' (i : Fin m) := hcol (show F.eval (ξ i)∈criticalValues F from ⟨_,h i,rfl⟩)
  choose x hx using h'
  exact ⟨x,fun i => by rw [←hx i]; ring⟩
theorem normalized_critical_gram_test (F : ℂ[X]) (n : ℕ) (hn : 3≤n)
    (hF : F.Monic) (hd : F.natDegree=n) (hc : IsCentered F)
    (hlin : ‖F.coeff 1‖=(n:ℝ)) (v₀ u : ℂ)
    (hcol : criticalValues F ⊆ Set.range (fun t : ℝ => v₀+u*(t:ℂ)))
    (D M A : ℕ → ℝ) (r B : ℝ) (hr : 0<r) (hB : 0≤B)
    (hD₀ : ∀ j, 0≤D j)
    (hD : ∀ j, 0<j → j≤n-1 → ‖(monicIteratedDerivative F 1).coeff (n-1-j)‖≤D j)
    (hdom : (∑ i∈range (n-1), D (n-1-i)*r^i)<r^(n-1))
    (henergy : (∑ j∈range (n-1-1), D (n-1-(j+1))^2)≤B^2)
    (hrec : ∀ k, 0<k → k≤n →
      (k:ℝ)*D k+(∑ j∈range (k-1), D (j+1)*M (k-(j+1)))≤M k)
    (hA : ∀ j∈Ico 2 n, ‖reducedCriticalCoeff F n j‖≤A j) :
    ((n:ℝ)-1)*(((n:ℝ)-1)-M 2) ≤ ∑ j∈Ico 2 n, A j*
      (M (j-1)+M (j+1)+B*(1+(r+1)^2*r^(j-1)/4)) := by
  classical
  let P := monicIteratedDerivative F 1
  have hmon : P.Monic := monicIteratedDerivative_monic F hF 1 (by omega)
  have hdeg : P.natDegree=n-1 := (monicIteratedDerivative_natDegree F hF 1 (by omega)).trans (by rw [hd])
  have hn₀ : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
  have hnz : (n:ℂ)≠0 := by exact_mod_cast (by omega : n≠0)
  have hconst : ‖P.coeff 0‖=1 := by
    simp only [P,monicIteratedDerivative,Nat.descFactorial_one,hd,Function.iterate_one,
      coeff_C_mul,coeff_derivative,zero_add,Nat.cast_zero,mul_one,norm_mul,norm_inv,
      Complex.norm_natCast,hlin]
    simp [hn₀.ne']
  have hh := exists_root_enumeration P
  rw [hdeg] at hh
  obtain ⟨ξ,hξ⟩ := hh
  have hcrit (i) := (first_derivative_eval_zero_iff F (by omega) hd (ξ i)).mp
    (root_enumeration_eval_eq_zero P ξ hξ i)
  have hcent : ∑ i, ξ i=0 := by
    have h := (isCentered_iff_sum_roots P hmon (by omega)).mp
      (monicIteratedDerivative_centered F hF hc 1 (by omega))
    rw [←hξ] at h
    simpa only [Multiset.sum_coe,List.sum_ofFn] using h
  obtain ⟨x,hx⟩ := critical_sample_coordinates F (by omega) hd ξ hξ v₀ u hcol
  let a := reducedCriticalCoeff F n 1
  have ha : ‖a‖=(n:ℝ)-1 := by
    have hnn : 0≤1-(1:ℝ)/(n:ℝ) := sub_nonneg.mpr ((div_le_one hn₀).mpr (by exact_mod_cast (by omega : 1≤n)))
    have he : (1-(1:ℂ)/(n:ℂ))=(((1-(1:ℝ)/(n:ℝ)):ℝ):ℂ) := by push_cast; rfl
    simp only [a,reducedCriticalCoeff,Nat.cast_one,he,norm_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg hnn,hlin]
    field_simp
  have hw (i) : F.eval (ξ i)-F.coeff 0 =
      a*ξ i+∑ j∈Ico 2 n, reducedCriticalCoeff F n j*ξ i^j := by
    rw [critical_value_as_reduced_sum F (by omega) hd _ (hcrit i),
      sum_eq_sum_Ico_succ_bot (by omega : 1<n)]
    simp only [a,pow_one]
  have hloc (i) : ‖ξ i‖≤r := by
    apply le_of_lt
    apply root_radius_of_coefficient_sum P (n-1) hdeg.le (fun i => D (n-1-i)) ?_ r hr ?_ (ξ i)
      (root_enumeration_eval_eq_zero _ ξ hξ i)
    · intro j hj
      simpa only [Nat.sub_sub_self hj.le] using hD (n-1-j) (by omega) (by omega)
    · simpa only [←hdeg,coeff_natDegree,hmon.leadingCoeff,norm_one,one_mul] using hdom
  have hE : (∑ j∈range (n-1-1), ‖P.coeff (j+1)‖^2)≤B^2 := by
    apply le_trans _ henergy
    apply sum_le_sum
    intro j hj
    have hj' := mem_range.mp hj
    apply pow_le_pow_left₀ (norm_nonneg _)
    simpa only [Nat.sub_sub_self (by omega : j+1≤n-1)] using hD (n-1-(j+1)) (by omega) (by omega)
  have h := collinear_root_gram_bound P (by omega) hmon hdeg hconst ξ _ hξ hcent
    (v₀-F.coeff 0) u x hx a (Ico 2 n) (reducedCriticalCoeff F n) hw r B hr.le hloc hB hE
    D M A n (by omega) (fun j hj => by obtain ⟨hl,hh⟩ := mem_Ico.mp hj; exact ⟨hl,by omega⟩)
    hD₀ hD hrec hA
  simpa only [ha,Nat.cast_sub (by omega : 1≤n),Nat.cast_one] using h
theorem critical_sample_variance_lower (F : ℂ[X]) (n : ℕ) (hn : 2≤n)
    (hF : F.Monic) (hd : F.natDegree=n) (hdiam : diam (criticalValues F)=2)
    (v₀ u : ℂ) (hu : u≠0)
    (hcol : criticalValues F ⊆ Set.range (fun t : ℝ => v₀+u*(t:ℂ)))
    (ξ : Fin (n-1) → ℂ) (hξ : (List.ofFn ξ : Multiset ℂ)=(monicIteratedDerivative F 1).roots) :
    2 ≤ ‖centeredValueVariance (fun i => F.eval (ξ i)-F.coeff 0)‖ := by
  classical
  let P := monicIteratedDerivative F 1
  change (List.ofFn ξ : Multiset ℂ)=P.roots at hξ
  have hp : P.Monic := monicIteratedDerivative_monic F hF 1 (by omega)
  have hreached (ζ) (h : IsCriticalPoint F ζ) : ∃ i, ξ i=ζ := by
    have hz : ζ∈P.roots := (Polynomial.mem_roots hp.ne_zero).mpr
      ((first_derivative_eval_zero_iff F (by omega) hd ζ).mpr h)
    simpa only [←hξ,Multiset.mem_coe,List.mem_ofFn,Set.mem_range] using hz
  have hpair : ∃ w∈criticalValues F, ∃ y∈criticalValues F, w≠y := by
    by_contra h
    push Not at h
    have hzero := diam_subsingleton (show (criticalValues F).Subsingleton from fun a ha b hb => h a ha b hb)
    linarith only [hzero,hdiam]
  obtain ⟨ζ₁,ζ₂,hζ₁,hζ₂,_,_,he,_⟩ :=
    collinear_critical_extremes F (by omega) hpair v₀ u hu hcol
  obtain ⟨i,rfl⟩ := hreached ζ₁ hζ₁
  obtain ⟨j,rfl⟩ := hreached ζ₂ hζ₂
  let v (k : Fin (n-1)) := F.eval (ξ k)-F.coeff 0
  obtain ⟨x,hx⟩ := critical_sample_coordinates F (by omega) hd ξ hξ v₀ u hcol
  have hlow := collinear_variance_pair_lower (by omega : 0<n-1) v (v₀-F.coeff 0) u x hx i j
  have hpdist : ‖v i-v j‖=2 := by
    dsimp only [v]
    rw [sub_sub_sub_cancel_right,←dist_eq_norm,←he,hdiam]
  rw [hpdist] at hlow
  change 2 ≤ ‖centeredValueVariance v‖
  linarith only [hlow]
theorem collinear_critical_variance_test (F : ℂ[X]) (n : ℕ) (hn : 2≤n)
    (hF : F.Monic) (hd : F.natDegree=n) (hdiam : diam (criticalValues F)=2)
    (v₀ u : ℂ) (hu : u≠0)
    (hcol : criticalValues F ⊆ Set.range (fun t : ℝ => v₀+u*(t:ℂ)))
    (D M A : ℕ → ℝ) (hD₀ : ∀ j, 0≤D j)
    (hD : ∀ j, 0<j → j≤n-1 → ‖(monicIteratedDerivative F 1).coeff (n-1-j)‖≤D j)
    (hrec : ∀ k, 0<k → k≤2*n →
      (k:ℝ)*D k+(∑ j∈range (k-1), D (j+1)*M (k-(j+1)))≤M k)
    (hA : ∀ j∈Ico 1 n, ‖reducedCriticalCoeff F n j‖≤A j) :
    2 ≤ (∑ j∈Ico 1 n, ∑ k∈Ico 1 n, A j*A k*M (j+k)) +
      (∑ j∈Ico 1 n, A j*M j)^2/((n:ℝ)-1) := by
  classical
  let P := monicIteratedDerivative F 1
  have hp : P.Monic := monicIteratedDerivative_monic F hF 1 (by omega)
  have hm : P.natDegree=n-1 := (monicIteratedDerivative_natDegree F hF 1 (by omega)).trans (by rw [hd])
  have hh := exists_root_enumeration P
  rw [hm] at hh
  obtain ⟨ξ,hξ⟩ := hh
  have hcrit (i) := (first_derivative_eval_zero_iff F (by omega) hd (ξ i)).mp
    (root_enumeration_eval_eq_zero P ξ hξ i)
  let v (i : Fin (n-1)) := F.eval (ξ i)-F.coeff 0
  have hlow : 2 ≤ ‖centeredValueVariance v‖ :=
    critical_sample_variance_lower F n hn hF hd hdiam v₀ u hu hcol ξ hξ
  have hpow := monic_root_power_majorant P hp hm ξ hξ D M (2*n) hD₀ hD hrec
  have hupper := variance_of_polynomial_root_samples (by omega : 0<n-1) ξ v (Ico 1 n)
    (reducedCriticalCoeff F n) (fun k => critical_value_as_reduced_sum F (by omega) hd _ (hcrit k))
    A M hA (fun k hk => by obtain ⟨hl,hu'⟩ := mem_Ico.mp hk; exact hpow k (by omega) (by omega))
    (fun k hk l hl => by
      obtain ⟨ha,hb⟩ := mem_Ico.mp hk
      obtain ⟨hc,hd'⟩ := mem_Ico.mp hl
      exact hpow (k+l) (by omega) (by omega))
  rw [Nat.cast_sub (by omega : 1≤n),Nat.cast_one] at hupper
  linarith only [hlow,hupper]
end EHP
