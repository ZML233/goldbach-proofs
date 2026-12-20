import Conjectures.Erdos.P114.M0146
import Conjectures.Erdos.P114.M0602
import Conjectures.Erdos.P114.M0603
import Conjectures.Erdos.P114.M0493
import Conjectures.Erdos.P114.M0065
noncomputable section
open Polynomial Finset Complex
open scoped ENNReal
namespace EHP
open Certificates
def PeeledCoefficientBounds (m : ℕ) (g : Array ℕ) : Prop :=
  ∀ (ξ : Fin m → ℂ) (A : ℝ), 0<A → (∑ i, ξ i)=0 →
    weightedRootEnergy ξ (fun _ => 1)≤ENNReal.ofReal (2*equalPairConstant*A) →
    ∀ j, j≤m → ‖(labeledPolynomial ξ).coeff (m-j)‖≤(peelCap g j:ℝ)*A^j
theorem peelCap_nonneg (g : Array ℕ) (j : ℕ) : 0≤(peelCap g j:ℝ) := by
  unfold peelCap
  positivity
private theorem enumeration_sum_eq {m k : ℕ} {V : Type*} [AddCommMonoid V]
    (ξ : Fin m → ℂ) (η : Fin k → ℂ) (f : ℂ → V)
    (h : (List.ofFn ξ : Multiset ℂ)=(List.ofFn η : Multiset ℂ)) :
    (∑ i, f (ξ i))=∑ i, f (η i) := by
  have hs := congrArg (fun r : Multiset ℂ => (r.map f).sum) h
  simpa only [Multiset.map_coe,List.map_ofFn,Multiset.sum_coe,List.sum_ofFn,
    Function.comp_apply] using hs
theorem labeled_coefficient_mean {m : ℕ} (hm : 0<m) (ξ : Fin m → ℂ) (j : ℕ) (hj : j≤m) :
    ‖(labeledPolynomial ξ).coeff (m-j)‖≤(m.choose j:ℝ)*((∑ i, ‖ξ i‖)/(m:ℝ))^j := by
  let P := labeledPolynomial ξ
  have hd : P.natDegree=m := labeledPolynomial_degree ξ
  obtain ⟨η,hη⟩ := exists_root_enumeration P
  have he := enumeration_sum_eq η ξ (fun z => ‖z‖) (hη.trans (labeledPolynomial_roots ξ))
  have h := monic_coefficient_root_mean_bound P (labeledPolynomial_monic ξ) (by omega) η hη j (by omega)
  simpa only [hd,he] using h
theorem labeled_coefficient_newton {m : ℕ} (ξ : Fin m → ℂ) (j : ℕ) (hj : j≤m) :
    (j:ℝ)*‖(labeledPolynomial ξ).coeff (m-j)‖≤
      ∑ q∈range j, ‖(labeledPolynomial ξ).coeff (m-q)‖*‖∑ i, ξ i^(j-q)‖ := by
  let P := labeledPolynomial ξ
  have hd : P.natDegree=m := labeledPolynomial_degree ξ
  obtain ⟨η,hη⟩ := exists_root_enumeration P
  have he (s : ℕ) : (∑ i, η i^s)=∑ i, ξ i^s :=
    enumeration_sum_eq η ξ (fun z => z^s) (hη.trans (labeledPolynomial_roots ξ))
  have h := monic_newton_coefficient_bound P (labeledPolynomial_monic ξ) η hη j (by omega)
  simpa only [he,hd] using h
theorem peeled_total_radius {m : ℕ} (ξ : Fin m → ℂ) (A : ℝ) (hA : 0<A)
    (hc : ∑ i, ξ i=0)
    (hU : weightedRootEnergy ξ (fun _ => 1)≤ENNReal.ofReal (2*equalPairConstant*A)) :
    (∑ i, ‖ξ i‖)≤(1000/433)*A := by
  have hC : 0<equalPairConstant := (by norm_num : (0:ℝ)<913/1000).trans equalPairConstant_gt
  have hl := centered_weighted_first_absolute_moment ξ (fun _ => 1) (fun _=>by norm_num)
    (by simpa only [one_smul] using hc)
  simp only [one_mul] at hl
  have h := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) hA.le)).mp (hl.trans hU)
  have h' : Real.sqrt 3/2*(∑ i, ‖ξ i‖)≤2*A := by
    apply (mul_le_mul_iff_right₀ hC).mp
    linarith only [h]
  have hs : (433/250:ℝ)<Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hnn : 0≤∑ i, ‖ξ i‖ := sum_nonneg (fun i _ => norm_nonneg (ξ i))
  linarith only [h',mul_le_mul_of_nonneg_right hs.le hnn]
theorem peeled_mean_bound {m : ℕ} (hm : 0<m) (ξ : Fin m → ℂ) (A : ℝ) (_hA : 0<A)
    (hr : (∑ i, ‖ξ i‖)≤(1000/433)*A) (j : ℕ) (hj : j≤m) :
    ‖(labeledPolynomial ξ).coeff (m-j)‖≤(peelMean m j:ℝ)*A^j := by
  apply (labeled_coefficient_mean hm ξ j hj).trans
  have hq : (∑ i, ‖ξ i‖)/(m:ℝ) ≤ ((1000/433)/(m:ℝ))*A := by
    convert div_le_div_of_nonneg_right hr (by positivity : 0≤(m:ℝ)) using 1; ring
  unfold peelMean
  push_cast [←Nat.choose_eq_fast_choose]
  rw [mul_assoc,←mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hq j) (by positivity)
theorem peeled_power_bound {m : ℕ} (ξ : Fin m → ℂ) (A h : ℝ) (hA : 0<A) (hh : 0≤h)
    (hmax : ∀ i, ‖ξ i‖≤h*A) (hr : (∑ i, ‖ξ i‖)≤(1000/433)*A)
    (s : ℕ) (hs : 1≤s) : ‖∑ i, ξ i^s‖≤(1000/433)*h^(s-1)*A^s := by
  have hp (i) : ‖ξ i‖^s=‖ξ i‖*‖ξ i‖^(s-1) := by
    conv_lhs => rw [←Nat.sub_add_cancel hs,pow_succ']
  calc
    _ ≤ ∑ i, ‖ξ i‖^s := by simpa only [norm_pow] using norm_sum_le univ (fun i => ξ i^s)
    _ ≤ ∑ i, ‖ξ i‖*(h*A)^(s-1) := sum_le_sum (fun i _ => by
      rw [hp]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hmax i) _) (norm_nonneg _))
    _ ≤ ((1000/433)*A)*(h*A)^(s-1) := by rw [←sum_mul]; gcongr
    _ = _ := by
      have ha : A^s=A^(s-1)*A := by conv_lhs => rw [←Nat.sub_add_cancel hs,pow_succ]
      rw [mul_pow,ha]; ring
theorem peeled_newton_bound {m : ℕ} (ξ : Fin m → ℂ) (A : ℝ) (hA : 0<A)
    (g : Array ℕ) (h : ℚ) (hh : 0≤h) (hc : ∑ i, ξ i=0)
    (hmax : ∀ i, ‖ξ i‖≤(h:ℝ)*A) (hr : (∑ i, ‖ξ i‖)≤(1000/433)*A)
    (j : ℕ) (hj : 2≤j) (hjm : j≤m)
    (hprev : ∀ q, q<j → ‖(labeledPolynomial ξ).coeff (m-q)‖≤(peelCap g q:ℝ)*A^q) :
    ‖(labeledPolynomial ξ).coeff (m-j)‖≤(peelNewton g j h:ℝ)*A^j := by
  let B (q : ℕ) := if j-q=1 then (0:ℚ) else peelCap g q*(1000/433)*h^(j-q-1)
  have hb (q : ℕ) (hq : q<j) :
      ‖(labeledPolynomial ξ).coeff (m-q)‖*‖∑ i, ξ i^(j-q)‖≤(B q:ℝ)*A^j := by
    by_cases he : j-q=1
    · simp [B,he,hc]
    have hP := peeled_power_bound ξ A h hA (Rat.cast_nonneg.mpr hh) hmax hr (j-q) (by omega)
    have he' := mul_le_mul (hprev q hq) hP (norm_nonneg _) (mul_nonneg (peelCap_nonneg _ _) (pow_pos hA _).le)
    dsimp only [B]
    rw [ite_eq_right he]
    push_cast
    apply he'.trans_eq
    have hpow : A^q*A^(j-q)=A^j := by rw [←pow_add,Nat.add_sub_of_le hq.le]
    linear_combination ((peelCap g q:ℝ)*(1000/433)*(h:ℝ)^(j-q-1))*hpow
  have ht := (labeled_coefficient_newton ξ j hjm).trans (sum_le_sum (fun q hq => hb q (mem_range.mp hq)))
  rw [←sum_mul] at ht
  have hj' : 0<(j:ℝ) := by positivity
  apply (mul_le_mul_iff_right₀ hj').mp
  apply ht.trans_eq
  change _=(j:ℝ)*((((∑ q∈range j,B q)/(j:ℚ):ℚ):ℝ)*A^j)
  push_cast
  field_simp [hj'.ne']
end EHP
