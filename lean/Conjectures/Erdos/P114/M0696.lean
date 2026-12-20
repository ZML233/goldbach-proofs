import Conjectures.Erdos.P114.M0687
import Conjectures.Erdos.P114.M0279
import Conjectures.Erdos.P114.M0098
import Conjectures.Erdos.P114.M0665
section
noncomputable section
open Polynomial Finset Complex
open scoped ENNReal
namespace EHP
open Certificates
theorem descent_coefficient_bounds (F : ℂ[X]) (hF : F.Monic) (hc : IsCentered F)
    (n k : ℕ) (hd : F.natDegree=n) (hk : k+5≤n)
    (ξ : Fin (monicIteratedDerivative F k).natDegree→ℂ)
    (hξ : (List.ofFn ξ:Multiset ℂ)=(monicIteratedDerivative F k).roots)
    (A : ℝ) (hA : 0<A)
    (he : weightedRootEnergy ξ (fun _ => 1)≤ENNReal.ofReal (2*equalPairConstant*A))
    (g : ℕ→ℝ) (h₀ : 1≤g 0) (h₁ : 0≤g 1)
    (hrec : ∀ j, 2≤j → j≤n-k →
      min (((n-k).choose j:ℝ)*((1000/433)/((n-k:ℕ):ℝ))^j)
        ((∑ l∈range j, g l*(descentPowerBound (n-k) (j-l):ℝ))/(j:ℝ)) ≤ g j) :
    ∀ j, j≤n-k → ‖(monicIteratedDerivative F k).coeff (n-k-j)‖≤g j*A^j := by
  let m := n-k
  let S := 1000*A/433
  let D := (S+A)/((m:ℝ)-1)
  let P (h : ℕ) := if h=1 then (0:ℝ) else A^h+(S-A)*D^(h-1)
  have hP (h : ℕ) (hh : 0<h) : P h=(descentPowerBound m h:ℝ)*A^h := by
    by_cases hh₁ : h=1
    · simp [P,descentPowerBound,hh₁]
    · have hD : D=((1000/433+1)/((m:ℝ)-1))*A := by dsimp [D,S]; ring
      have hp : A^h=A^(h-1)*A := by conv_lhs => rw [←Nat.sub_add_cancel (by omega : 1≤h),pow_succ]
      simp only [P,descentPowerBound,ite_eq_right hh₁]
      push_cast
      rw [hD,mul_pow,hp]
      dsimp only [S]
      ring
  have hr (j : ℕ) (hj : 2≤j) (hjm : j≤m) :
      min ((m.choose j:ℝ)*(S/(m:ℝ))^j)
        ((∑ l∈range j, (g l*A^l)*P (j-l))/(j:ℝ)) ≤ g j*A^j := by
    have hsum : (∑ l∈range j, (g l*A^l)*P (j-l)) =
        (∑ l∈range j, g l*(descentPowerBound m (j-l):ℝ))*A^j := by
      rw [sum_mul]
      apply sum_congr rfl
      intro l hl
      have hl' := mem_range.mp hl
      rw [hP _ (by omega)]
      have hpow : A^l*A^(j-l)=A^j := by rw [←pow_add,Nat.add_sub_of_le hl'.le]
      linear_combination (g l*(descentPowerBound m (j-l):ℝ))*hpow
    have hmean : S/(m:ℝ)=((1000/433)/(m:ℝ))*A := by dsimp [S]; ring
    rw [hsum,hmean,mul_pow]
    calc
      _ = min ((m.choose j:ℝ)*((1000/433)/(m:ℝ))^j*A^j)
          (((∑ l∈range j, g l*(descentPowerBound m (j-l):ℝ))/(j:ℝ))*A^j) := by
          congr 1 <;> ring
      _ = _ := (min_mul_of_nonneg _ _ (pow_pos hA j).le).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (hrec j hj hjm) (pow_pos hA _).le
  have h := finite_enclosed_high_coefficients F hF hc n k hd hk ξ hξ A hA he (fun i => g i*A^i)
    (by simpa only [pow_zero,mul_one] using h₀)
    (by simpa only [pow_one] using mul_nonneg h₁ hA.le) hr
  exact fun j hj => (h.2.2.2 j hj).1
end EHP
end
end
section
noncomputable section
open Polynomial Finset
open scoped ENNReal
namespace EHP
open Certificates
theorem root_normalized_coefficient_sum (G : ℂ[X]) (hG : G.Monic) (m : ℕ)
    (hd : G.natDegree=m) (z : ℂ) (hz : z≠0) (hr : G.eval z=0) :
    1 ≤ ∑ i∈range m, ‖G.coeff i‖/‖z‖^(m-i) := by
  by_contra! h
  have hz' := norm_pos_iff.mpr hz
  have hsum : (∑ i∈range m, ‖G.coeff i‖/‖z‖^(m-i))*‖z‖^m =
      ∑ i∈range m, ‖G.coeff i‖*‖z‖^i := by
    rw [sum_mul]
    apply sum_congr rfl
    intro i hi
    have he : ‖z‖^m=‖z‖^(m-i)*‖z‖^i := by rw [←pow_add,Nat.sub_add_cancel (mem_range.mp hi).le]
    rw [he]
    field_simp
  have hh := mul_lt_mul_of_pos_right h (pow_pos hz' m)
  rw [hsum,one_mul] at hh
  have hg : ‖G.coeff m‖=1 := by rw [←hd,coeff_natDegree,hG.leadingCoeff,norm_one]
  have hlt := root_radius_of_coefficient_sum G m hd.le (fun i => ‖G.coeff i‖)
    (fun _ _ => le_rfl) ‖z‖ hz' (by simpa only [hg,one_mul] using hh) z hr
  exact (lt_irrefl _) hlt
theorem descent_choose_ratio_pos (n m j : ℕ) (hm : m≤n) (hj : j≤m) :
    0<(descentChooseRatio n m j:ℝ) := by
  simp only [descentChooseRatio,←Nat.choose_eq_fast_choose,Rat.cast_div,Rat.cast_natCast]
  exact div_pos (by exact_mod_cast Nat.choose_pos (hj.trans hm)) (by exact_mod_cast Nat.choose_pos hj)
theorem descent_derivative_ratio (F : ℂ[X]) (n k j : ℕ) (hd : F.natDegree=n)
    (hk : k≤n) (hj : j≤n-k) :
    ‖F.coeff (n-j)‖=(descentChooseRatio n (n-k) j:ℝ)*
      ‖(monicIteratedDerivative F k).coeff (n-k-j)‖ := by
  have h := congrArg norm (monicIteratedDerivative_coefficient_ratio F k j (by omega) (by omega))
  simp only [hd,norm_mul,norm_div,Complex.norm_natCast] at h
  simpa only [descentChooseRatio,←Nat.choose_eq_fast_choose,Rat.cast_div,Rat.cast_natCast] using h.symm
theorem descent_root_fraction (L e R r g t : ℝ) (j : ℕ) (hL : 0<L) (he : 0≤e)
    (hr : 0<r) (hR : r≤R) (hg : 0≤g)
    (ht : t≤g*((L+e*R)/(913/500))^j) :
    t/R^j≤g*((L/r+e)/(913/500))^j := by
  have hR₀ := hr.trans_le hR
  have hid : ((L+e*R)/(913/500))/R=(L/R+e)/(913/500) := by field_simp
  have hcmp := div_le_div_of_nonneg_left hL.le hr hR
  have hdiv : (L/R+e)/(913/500)≤(L/r+e)/(913/500) :=
    div_le_div_of_nonneg_right (add_le_add hcmp (le_refl e)) (by norm_num : (0:ℝ)≤913/500)
  calc
    _ ≤ (g*((L+e*R)/(913/500))^j)/R^j := div_le_div_of_nonneg_right ht (pow_pos hR₀ _).le
    _ = g*(((L+e*R)/(913/500))/R)^j := by
      rw [div_pow ((L+e*R)/(913/500)) R j,mul_div_assoc]
    _ = g*((L/R+e)/(913/500))^j := by rw [hid]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (div_nonneg (add_nonneg (div_nonneg hL.le hR₀.le) he) (by norm_num)) hdiv j) hg
end EHP
end
end
