import Mathlib.Analysis.Polynomial.Fourier
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Conjectures.Erdos.P114.M0026
import Conjectures.Erdos.P114.M0145
section
noncomputable section
open Complex Polynomial Finset Metric
open scoped ComplexConjugate
namespace EHP
private def reflectedRootFactor (ξ : ℂ) : ℂ[X] :=
  if 1 < ‖ξ‖ then 1 - C (conj ξ) * X else X - C ξ
private theorem reflectedRootFactor_degree (ξ : ℂ) : (reflectedRootFactor ξ).natDegree ≤ 1 := by
  unfold reflectedRootFactor
  split
  · exact (natDegree_sub_le _ _).trans (max_le (by simp) (by simpa using natDegree_C_mul_le (conj ξ) (X : ℂ[X])))
  · simp
private theorem reflectedRootFactor_endpoints (ξ : ℂ) :
    ‖(reflectedRootFactor ξ).coeff 0‖ = min 1 ‖ξ‖ ∧
    ‖(reflectedRootFactor ξ).coeff 1‖ = max 1 ‖ξ‖ := by
  by_cases h : 1 < ‖ξ‖
  · simp [reflectedRootFactor,h,min_eq_left h.le,max_eq_right h.le,coeff_one]
  · have h' := le_of_not_gt h
    simp [reflectedRootFactor,h,min_eq_right h',max_eq_left h']
private theorem reflectedRootFactor_on_circle (ξ z : ℂ) (hz : ‖z‖ = 1) :
    ‖(reflectedRootFactor ξ).eval z‖ = ‖z - ξ‖ := by
  unfold reflectedRootFactor
  split
  · simp only [eval_sub,eval_one,eval_mul,eval_C,eval_X]
    have h := Complex.mul_conj' z
    rw [hz] at h
    have he : 1 - conj ξ * z = z * conj (z - ξ) := by
      rw [map_sub,mul_sub,h]
      push_cast
      ring
    rw [he,norm_mul,hz,one_mul,norm_conj]
  · simp
private theorem square_sum_on_range (P : ℂ[X]) (m : ℕ) (hm : P.natDegree ≤ m) :
    (∑ j ∈ range (m+1), ‖P.coeff j‖^2) = Real.circleAverage (fun z => ‖P.eval z‖^2) 0 1 := by
  have he := P.sum_over_range' (f := fun _ c => ‖c‖^2) (by simp) (m+1) (by omega)
  change (∑ j ∈ P.support, ‖P.coeff j‖^2) = _ at he
  exact he.symm.trans P.sum_sq_norm_coeff_eq_circleAverage
private theorem square_sum_endpoints (m : ℕ) (hm : 0<m) (f : ℕ → ℝ) :
    (∑ j ∈ range (m+1), f j) = f 0 + (∑ j ∈ range (m-1), f (j+1)) + f m := by
  rw [sum_range_succ]
  congr 1
  conv_lhs => rw [show m=(m-1)+1 by omega,sum_range_succ']
  exact add_comm _ _
theorem goncalves_root_product (P : ℂ[X]) {m : ℕ} (hm : 0 < m)
    (hmonic : P.Monic) (hdeg : P.natDegree = m) (hconst : ‖P.coeff 0‖ = 1)
    (ξ : Fin m → ℂ) (hξ : (List.ofFn ξ : Multiset ℂ) = P.roots) :
    let J := ∏ i, max 1 ‖ξ i‖
    J^2 + (J⁻¹)^2 ≤ 2 + ∑ j ∈ range (m-1), ‖P.coeff (j+1)‖^2 := by
  classical
  let J := ∏ i, max 1 ‖ξ i‖
  let Q := ∏ i, reflectedRootFactor (ξ i)
  change J^2 + (J⁻¹)^2 ≤ _
  have hfac := (IsAlgClosed.splits P).coeff_zero_eq_prod_roots_of_monic hmonic
  rw [← hξ] at hfac
  have hprod : (∏ i, ‖ξ i‖) = 1 := by
    rw [hfac] at hconst
    simpa only [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,
      Multiset.prod_coe,List.prod_ofFn,norm_prod] using hconst
  have hj : 0 < J := prod_pos fun i _ => lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hmin : (∏ i, min 1 ‖ξ i‖) = J⁻¹ := by
    have he : (∏ i, min 1 ‖ξ i‖) * J = 1 := by
      dsimp [J]
      rw [←prod_mul_distrib]
      refine Eq.trans ?_ hprod
      apply prod_congr rfl
      intro i _
      rcases le_total 1 ‖ξ i‖ with h|h
      · rw [min_eq_left h,max_eq_right h,one_mul]
      · rw [min_eq_right h,max_eq_left h,mul_one]
    apply (mul_right_cancel₀ hj.ne')
    simpa [hj.ne'] using he
  have hQ0 : ‖Q.coeff 0‖ = J⁻¹ := by
    change ‖(∏ i, reflectedRootFactor (ξ i)).coeff 0‖ = _
    rw [coeff_zero_prod,norm_prod,←hmin]
    exact prod_congr rfl fun i _ => (reflectedRootFactor_endpoints (ξ i)).1
  have hQm : ‖Q.coeff m‖ = J := by
    have he := coeff_prod_of_natDegree_le (s:=univ) (fun i => reflectedRootFactor (ξ i)) 1
      (fun i _ => reflectedRootFactor_degree (ξ i))
    simp only [card_univ,Fintype.card_fin,mul_one] at he
    change ‖(∏ i, reflectedRootFactor (ξ i)).coeff m‖ = _
    rw [he,norm_prod]
    exact prod_congr rfl fun i _ => (reflectedRootFactor_endpoints (ξ i)).2
  have hQdeg : Q.natDegree ≤ m := by
    apply (natDegree_prod_le (s:=univ) (fun i => reflectedRootFactor (ξ i))).trans
    exact (sum_le_sum (fun i _ => reflectedRootFactor_degree (ξ i))).trans_eq (by simp)
  have he : (∑ j ∈ range (m+1), ‖Q.coeff j‖^2) = ∑ j ∈ range (m+1), ‖P.coeff j‖^2 := by
    rw [square_sum_on_range _ _ hQdeg,square_sum_on_range _ _ hdeg.le]
    apply Real.circleAverage_congr_sphere
    intro z hz
    have hz' : ‖z‖ = 1 := by simpa using (mem_sphere_zero_iff_norm.mp hz)
    have hEval := (IsAlgClosed.splits P).eval_eq_prod_roots_of_monic hmonic z
    rw [←hξ] at hEval
    change ‖(∏ i, reflectedRootFactor (ξ i)).eval z‖^2 = ‖P.eval z‖^2
    simp only [eval_prod,hEval,Multiset.map_coe,List.map_ofFn,Multiset.prod_coe,List.prod_ofFn,
      Function.comp_apply,norm_prod,reflectedRootFactor_on_circle _ _ hz']
  have hpTop : ‖P.coeff m‖ = 1 := by
    rw [←hdeg,coeff_natDegree,hmonic.leadingCoeff,norm_one]
  rw [square_sum_endpoints m hm,square_sum_endpoints m hm,hQ0,hQm,hconst,hpTop] at he
  have hnon : 0 ≤ ∑ j ∈ range (m-1), ‖Q.coeff (j+1)‖^2 := sum_nonneg fun _ _ => sq_nonneg _
  linarith only [he,hnon]
end EHP
end
end
section
noncomputable section
open Finset Complex Polynomial
open scoped ComplexConjugate
namespace EHP
theorem norm_product_of_monic_roots (P : ℂ[X]) (hp : P.Monic) {m : ℕ}
    (ξ : Fin m → ℂ) (hξ : (List.ofFn ξ : Multiset ℂ) = P.roots) :
    (∏ i, ‖ξ i‖) = ‖P.coeff 0‖ := by
  rw [(IsAlgClosed.splits P).coeff_zero_eq_prod_roots_of_monic hp,←hξ]
  simp only [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,Multiset.prod_coe,
    List.prod_ofFn,norm_prod]
private theorem radius_pos_of_prod_one {m : ℕ} (ξ : Fin m → ℂ) (hprod : (∏ i, ‖ξ i‖)=1)
    (i : Fin m) : 0<‖ξ i‖ := by
  apply lt_of_le_of_ne (norm_nonneg _)
  intro he
  have hz : (∏ j, ‖ξ j‖) = 0 := prod_eq_zero (mem_univ i) he.symm
  linarith only [hz,hprod]
theorem root_square_sum_of_unit_product {m : ℕ} (ξ : Fin m → ℂ) (hprod : (∏ i, ‖ξ i‖)=1) :
    (m : ℝ) ≤ ∑ i, ‖ξ i‖^2 := by
  have hsum : ∑ i, Real.log ‖ξ i‖ = 0 := by
    rw [←Real.log_prod (fun i _ => (radius_pos_of_prod_one ξ hprod i).ne'),hprod,Real.log_one]
  have hbound (i : Fin m) : 2 * Real.log ‖ξ i‖ ≤ ‖ξ i‖^2 - 1 := by
    have h := Real.log_le_sub_one_of_pos (pow_pos (radius_pos_of_prod_one ξ hprod i) 2)
    simpa only [Real.log_pow,Nat.cast_ofNat] using h
  have h := sum_le_sum (s:=univ) fun i _ => hbound i
  simpa [←mul_sum,hsum,sum_sub_distrib] using h
private theorem log_ge_symmetric_quotient (s : ℝ) (hs : 1≤s) :
    2*(s-1)/(s+1) ≤ Real.log s := by
  have hd : 0<s+1 := by linarith
  let t := (s-1)/(s+1)
  have ht : 0≤t := div_nonneg (sub_nonneg.mpr hs) hd.le
  have ht' : t<1 := (div_lt_one hd).mpr (by linarith)
  have he : (1+t)/(1-t)=s := by
    apply (div_eq_iff (by linarith only [ht'] : 1-t≠0)).mpr
    dsimp [t]
    field_simp
    ring
  have h := Real.sum_range_le_log_div ht ht' 1
  simp only [sum_range_one,mul_zero,zero_add,pow_one,Nat.cast_zero,div_one,he] at h
  calc
    2*(s-1)/(s+1) = 2*t := by dsimp [t]; ring
    _ ≤ _ := by linarith only [h]
private theorem mixed_term_bound (z : ℂ) (r : ℝ) (k : ℕ) (hs : 0<‖z‖) (hr : ‖z‖≤r) :
    ‖conj z*z^(k+1)-z^k‖ ≤
      (-2)*Real.log (min 1 ‖z‖) + (r^k*(r+1)^2/2)*Real.log (max 1 ‖z‖) := by
  have he : conj z*z^(k+1)-z^k = ((‖z‖^2-1 : ℝ):ℂ)*z^k := by
    rw [pow_succ',←mul_assoc,Complex.conj_mul']
    push_cast
    ring
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_pow]
  rcases le_total ‖z‖ 1 with h|h
  · have hs2 : ‖z‖^2 ≤ 1 := by simpa using pow_le_pow_left₀ hs.le h 2
    rw [min_eq_right h,max_eq_left h,Real.log_one,mul_zero,add_zero,abs_of_nonpos (sub_nonpos.mpr hs2)]
    have hlog := Real.log_le_sub_one_of_pos (pow_pos hs 2)
    rw [Real.log_pow] at hlog
    have hpow : ‖z‖^k≤1 := by simpa using pow_le_pow_left₀ hs.le h k
    calc
      _ ≤ -(‖z‖^2-1)*1 := mul_le_mul_of_nonneg_left hpow (by linarith only [hs2])
      _ ≤ _ := by norm_num at hlog ⊢; linarith only [hlog]
  · have hs2 : 1 ≤ ‖z‖^2 := by simpa using pow_le_pow_left₀ zero_le_one h 2
    rw [min_eq_left h,max_eq_right h,Real.log_one,mul_zero,zero_add,abs_of_nonneg (sub_nonneg.mpr hs2)]
    have hsplus : 0<‖z‖+1 := by positivity
    have he := (div_le_iff₀ hsplus).mp (log_ge_symmetric_quotient ‖z‖ h)
    have hh := mul_le_mul_of_nonneg_right he hsplus.le
    have h1 : ‖z‖^2-1 ≤ (‖z‖+1)^2/2 * Real.log ‖z‖ := by linarith only [hh]
    have h2 : 0≤Real.log ‖z‖ := Real.log_nonneg h
    have h3 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hsplus.le (by linarith only [hr] : ‖z‖+1≤r+1) 2) h2
    have h4 : ‖z‖^2-1 ≤ (r+1)^2/2*Real.log ‖z‖ := by linarith only [h1,h3]
    calc
      _ ≤ ((r+1)^2/2*Real.log ‖z‖)*r^k := mul_le_mul h4 (pow_le_pow_left₀ hs.le hr k)
        (pow_nonneg hs.le k) (by positivity)
      _ = _ := by ring
theorem mixed_moment_of_root_log {m : ℕ} (ξ : Fin m → ℂ) (hprod : (∏ i, ‖ξ i‖)=1)
    (r B : ℝ) (hr : ∀ i, ‖ξ i‖≤r) (hr₀ : 0≤r)
    (hlog : 2*Real.log (∏ i, max 1 ‖ξ i‖)≤B) (k : ℕ) :
    ‖∑ i, conj (ξ i)*(ξ i)^(k+1)‖ ≤
      ‖∑ i, (ξ i)^k‖ + B*(1+(r+1)^2*r^k/4) := by
  let J := ∏ i, max 1 ‖ξ i‖
  let A := r^k*(r+1)^2/2
  have hup : (∑ i, Real.log (max 1 ‖ξ i‖)) = Real.log J :=
    (Real.log_prod (fun i _ => (lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖ξ i‖)).ne')).symm
  have hsum : ∑ i, Real.log ‖ξ i‖=0 := by
    rw [←Real.log_prod (fun i _ => (radius_pos_of_prod_one ξ hprod i).ne'),hprod,Real.log_one]
  have hsplit (i : Fin m) : Real.log ‖ξ i‖ =
      Real.log (min 1 ‖ξ i‖) + Real.log (max 1 ‖ξ i‖) := by
    rcases le_total 1 ‖ξ i‖ with h|h
    · simp [min_eq_left h,max_eq_right h]
    · simp [min_eq_right h,max_eq_left h]
  have hlow : (∑ i, Real.log (min 1 ‖ξ i‖)) = -Real.log J := by
    simp_rw [hsplit] at hsum
    rw [sum_add_distrib,hup] at hsum
    linarith only [hsum]
  have hdiff := (norm_sum_le univ (fun i => conj (ξ i)*ξ i^(k+1)-ξ i^k)).trans
    (sum_le_sum (fun i _ => mixed_term_bound (ξ i) r k (radius_pos_of_prod_one ξ hprod i) (hr i)))
  change _ ≤ ∑ i, ((-2)*Real.log (min 1 ‖ξ i‖)+A*Real.log (max 1 ‖ξ i‖)) at hdiff
  rw [sum_sub_distrib,sum_add_distrib,←mul_sum,←mul_sum,hlow,hup] at hdiff
  have hA : 0≤1+(r+1)^2*r^k/4 := by positivity
  change 2*Real.log J≤B at hlog
  have hbound := mul_le_mul_of_nonneg_right hlog hA
  have htri := norm_sub_norm_le (∑ i, conj (ξ i)*ξ i^(k+1)) (∑ i, ξ i^k)
  dsimp only [A] at hdiff
  linarith only [htri,hdiff,hbound]
theorem root_log_of_coefficient_energy (P : ℂ[X]) {m : ℕ} (hm : 0<m)
    (hp : P.Monic) (hd : P.natDegree=m) (hc : ‖P.coeff 0‖=1)
    (ξ : Fin m → ℂ) (hξ : (List.ofFn ξ : Multiset ℂ)=P.roots) (B : ℝ) (hB : 0≤B)
    (henergy : (∑ j ∈ range (m-1), ‖P.coeff (j+1)‖^2)≤B^2) :
    2*Real.log (∏ i, max 1 ‖ξ i‖)≤B := by
  let J := ∏ i, max 1 ‖ξ i‖
  have hj : 1≤J := one_le_prod₀ fun i _ => le_max_left _ _
  have hj₀ := zero_lt_one.trans_le hj
  have h := goncalves_root_product P hm hp hd hc ξ hξ
  change J^2 + (J⁻¹)^2 ≤ _ at h
  have hmul := mul_inv_cancel₀ hj₀.ne'
  have hsq : (J-J⁻¹)^2≤B^2 := by nlinarith only [h,henergy,hmul]
  have habs := (sq_le_sq.mp hsq)
  rw [abs_of_nonneg hB] at habs
  have hx := Real.self_le_sinh_iff.mpr (Real.log_nonneg hj)
  rw [Real.sinh_eq,Real.exp_log hj₀,Real.exp_neg,Real.exp_log hj₀] at hx
  change 2*Real.log J ≤ B
  linarith only [hx,le_abs_self (J-J⁻¹),habs]
end EHP
end
end
section
noncomputable section
open Finset Complex Polynomial
open scoped ComplexConjugate
namespace EHP
theorem collinear_root_gram_bound (P : ℂ[X]) {m : ℕ} (hm : 0<m)
    (hp : P.Monic) (hd : P.natDegree=m) (hc : ‖P.coeff 0‖=1)
    (ξ w : Fin m → ℂ) (hξ : (List.ofFn ξ : Multiset ℂ)=P.roots)
    (hcent : ∑ i, ξ i=0)
    (w₀ u : ℂ) (x : Fin m → ℝ) (hline : ∀ i, w i=w₀+u*(x i:ℂ))
    (a : ℂ) (s : Finset ℕ) (b : ℕ → ℂ)
    (hw : ∀ i, w i=a*ξ i+∑ j∈s, b j*ξ i^j)
    (r B : ℝ) (hr₀ : 0≤r) (hr : ∀ i, ‖ξ i‖≤r) (hB : 0≤B)
    (henergy : (∑ j∈range (m-1), ‖P.coeff (j+1)‖^2)≤B^2)
    (D M A : ℕ → ℝ) (L : ℕ) (hL : 2≤L)
    (hs : ∀ j∈s, 2≤j ∧ j+1≤L)
    (hD₀ : ∀ j, 0≤D j) (hD : ∀ j, 0<j → j≤m → ‖P.coeff (m-j)‖≤D j)
    (hrec : ∀ k, 0<k → k≤L →
      (k:ℝ)*D k+(∑ j∈range (k-1), D (j+1)*M (k-(j+1)))≤M k)
    (hA : ∀ j∈s, ‖b j‖≤A j) :
    ‖a‖*((m:ℝ)-M 2) ≤ ∑ j∈s, A j*
      (M (j-1)+M (j+1)+B*(1+(r+1)^2*r^(j-1)/4)) := by
  have hprod := (norm_product_of_monic_roots P hp ξ hξ).trans hc
  have hrad := root_square_sum_of_unit_product ξ hprod
  have hlog := root_log_of_coefficient_energy P hm hp hd hc ξ hξ B hB henergy
  have hpow := monic_root_power_majorant P hp hd ξ hξ D M L hD₀ hD hrec
  have hraw := collinear_linear_coefficient_bound ξ w hcent w₀ u x hline a s b hw
  apply (mul_le_mul_of_nonneg_left (sub_le_sub hrad (hpow 2 (by decide) hL)) (norm_nonneg a)).trans
  apply hraw.trans
  apply sum_le_sum
  intro j hj
  obtain ⟨hjlo,hjhi⟩ := hs j hj
  have hmix := mixed_moment_of_root_log ξ hprod r B hr hr₀ hlog (j-1)
  rw [show j-1+1=j by omega] at hmix
  have hlo := hpow (j-1) (by omega) (by omega)
  have hhi := hpow (j+1) (by omega) hjhi
  exact mul_le_mul (hA j hj) (by linarith only [hmix,hlo,hhi])
    (add_nonneg (norm_nonneg _) (norm_nonneg _)) ((norm_nonneg _).trans (hA j hj))
end EHP
end
end
