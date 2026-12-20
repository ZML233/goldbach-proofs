import Conjectures.Erdos.P114.M0657
import Conjectures.Erdos.P114.M0681
import Conjectures.Erdos.P114.M0127
import Conjectures.Erdos.P114.M0495
section
noncomputable section
namespace EHP
theorem sampledErrorBound_seven (m k : ℕ) (hk : 7≤k) (hn : 28≤m+k) :
    sampledErrorBound m k ≤ (17/10:ℝ)*m/(k:ℝ)^2 := by
  let K : ℝ := k
  let x := Real.pi/(2*K)
  let A := K*Real.sin x
  let α := 1/A-2/Real.pi
  let β := 2/Real.pi-Real.cos x/A
  have hK : (7:ℝ)≤K := by
    dsimp only [K]
    exact_mod_cast hk
  have hKp : 0<K := by linarith
  have hx : 0<x := by dsimp only [x]; positivity
  have hxK : x*K=Real.pi/2 := by dsimp only [x]; field_simp
  have hsq : x^2*K^2=Real.pi^2/4 := by rw [←mul_pow,hxK]; ring
  have hp2 : Real.pi^2<10 := by nlinarith [Real.pi_lt_d4,Real.pi_pos]
  have hx2 : x^2≤6/100 := by
    nlinarith only [hsq,hp2,mul_nonneg (sq_nonneg x) (show 0≤K^2-49 by nlinarith only [hK])]
  have hA : 0<A := sampledSine_denominator_pos k (by omega)
  have hupper : A≤Real.pi/2 := by
    dsimp only [A]; nlinarith only [mul_le_mul_of_nonneg_left (Real.sin_le hx.le) hKp.le,hxK]
  have hlower : (Real.pi/2)*(1-x^2/6)≤A := by
    have hh := mul_le_mul_of_nonneg_left (Real.sin_ge_sub_cube hx.le) hKp.le
    have he : K*(x-x^3/6)=(Real.pi/2)*(1-x^2/6) := by rw [←hxK]; ring
    exact he ▸ hh
  have hA99 : Real.pi/2*(99/100:ℝ)≤A := by
    apply le_trans _ hlower
    exact mul_le_mul_of_nonneg_left (by linarith only [hx2]) (by positivity)
  have hα : 2*Real.pi*α*K^2≤169/100 := by
    have hnum : K^2*(Real.pi-2*A)≤Real.pi^3/24 := by
      have hh : Real.pi-2*A≤Real.pi*(x^2/6) := by nlinarith only [hlower]
      have h := mul_le_mul_of_nonneg_left hh (sq_nonneg K)
      nlinarith only [h,congrArg (fun a:ℝ => Real.pi*a/6) hsq]
    have he : 2*Real.pi*α*K^2=2*(K^2*(Real.pi-2*A))/A := by dsimp [α]; field_simp
    rw [he]
    apply (div_le_iff₀ hA).mpr
    have hp' := mul_le_mul_of_nonneg_left hp2.le (show 0≤Real.pi by positivity)
    nlinarith only [hnum,hA99,hp',Real.pi_pos]
  have hcos := Real.one_sub_sq_div_two_le_cos (x:=x)
  have hcos₀ : 0≤Real.cos x := by linarith only [hcos,hx2]
  have hβ : β*K^2≤Real.pi/4 := by
    have ht := div_le_div_of_nonneg_left hcos₀ hA hupper
    have hbase : 2/Real.pi-Real.cos x/(Real.pi/2)≤x^2/Real.pi := by
      apply (le_of_mul_le_mul_right (a:=Real.pi) _ Real.pi_pos)
      field_simp
      nlinarith only [hcos]
    have hh : β≤x^2/Real.pi := by dsimp [β]; linarith only [ht,hbase]
    have h := mul_le_mul_of_nonneg_right hh (sq_nonneg K)
    have he : x^2/Real.pi*K^2=Real.pi/4 := by field_simp; nlinarith only [hsq]
    rwa [he] at h
  have hβ₀ : 0≤β := sampledSine_lower_error_nonneg k (by omega)
  let D := 2*((m+k:ℕ):ℝ)-1
  have hD : (55:ℝ)≤D := by
    dsimp only [D]
    have h : (28:ℝ)≤(m+k:ℕ) := by exact_mod_cast hn
    linarith only [h]
  have hD₀ : 0<D := by linarith
  have hpow : (95/117:ℝ)^(m+k)≤1/100 := (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn).trans (by norm_num)
  have htail : 2*Real.pi*(4*β/D*(95/117:ℝ)^(m+k))*K^2≤1/100 := by
    have hpre : 0≤4*β/D := by positivity
    have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hpre)
      (show 0≤2*Real.pi*K^2 by positivity)
    have hreduce : 2*Real.pi*K^2*(4*β/D*(1/100))≤1/100 := by
      have h := mul_le_mul_of_nonneg_left hβ (show 0≤8*Real.pi by positivity)
      field_simp
      nlinarith only [h,hD,hp2]
    calc
      _ = 2*Real.pi*K^2*(4*β/D*(95/117:ℝ)^(m+k)) := by ring
      _ ≤ _ := hh.trans hreduce
  change 2*Real.pi*(m:ℝ)*(α+4*β/D*(95/117:ℝ)^(m+k))≤(17/10:ℝ)*m/K^2
  apply (le_div_iff₀ (sq_pos_of_pos hKp)).mpr
  have h := mul_le_mul_of_nonneg_right (add_le_add hα htail) (Nat.cast_nonneg (α:=ℝ) m)
  nlinarith only [h]
end EHP
end
end
section
noncomputable section
open Complex Polynomial Finset
open scoped ENNReal
namespace EHP
theorem finite_enclosed_root_energy (F : ℂ[X]) (hF : F.Monic) (hc : IsCentered F)
    (n k : ℕ) (hn : F.natDegree=n) (hn₀ : 28≤n) (hk : 7≤k) (hkn : k+5≤n)
    (ξ : Fin (monicIteratedDerivative F k).natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=(monicIteratedDerivative F k).roots)
    (A : ℝ) (hA : 0<A) (hcap : (4/5:ℝ)≤(2*(913/1000:ℝ)-(17/10:ℝ)*(n-k:ℕ)/(k:ℝ)^2)*A)
    (hδ : lineDeficit F≤4/5) :
    weightedRootEnergy ξ (fun _ => 1)≤ENNReal.ofReal (2*equalPairConstant*A) := by
  have hk' := sampledErrorBound_seven (n-k) k hk (by omega)
  have hden : 0<2*(913/1000:ℝ)-sampledErrorBound (n-k) k := by
    by_contra! hh
    have hh' : 2*(913/1000:ℝ)-(17/10:ℝ)*(n-k:ℕ)/(k:ℝ)^2≤0 := by linarith
    linarith only [hcap,mul_nonpos_of_nonpos_of_nonneg hh' hA.le]
  have hm : (4/5:ℝ)/(2*(913/1000:ℝ)-sampledErrorBound (n-k) k) ≤ A :=
    (div_le_iff₀ hden).mpr (by
      linarith only [hcap,mul_le_mul_of_nonneg_left hk' hA.le])
  have h := (finite_derivative_root_energy_cap F hF hc k (by omega) (by omega)
    ξ hξ 0 1 (by norm_num) (4/5) (by rwa [←lineDeficit_eq_affine_zero_one])
    (by rw [hn]; exact sub_pos.mp hden)).2
  rw [hn] at h
  exact h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hm
    (mul_nonneg (by norm_num) equalPairConstant_nonneg)))
theorem finite_enclosed_high_coefficients (F : ℂ[X]) (hF : F.Monic) (hc : IsCentered F)
    (n k : ℕ) (hn : F.natDegree=n) (hkn : k+5≤n)
    (ξ : Fin (monicIteratedDerivative F k).natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=(monicIteratedDerivative F k).roots)
    (A : ℝ) (hA : 0<A)
    (he : weightedRootEnergy ξ (fun _ => 1)≤ENNReal.ofReal (2*equalPairConstant*A))
    (g : ℕ → ℝ) (hg₀ : 1≤g 0) (hg₁ : 0≤g 1) :
    let m := n-k
    let S := 1000*A/433
    let D := (S+A)/((m:ℝ)-1)
    let P (j : ℕ) := if j=1 then 0 else A^j+(S-A)*D^(j-1)
    (∀ j, 2≤j → j≤m → min ((m.choose j:ℝ)*(S/(m:ℝ))^j)
      ((∑ l∈range j, g l*P (j-l))/(j:ℝ))≤g j) →
    (∑ i, ξ i)=0 ∧ (∑ i, ‖ξ i‖)≤S ∧ (∑ i, ‖ξ i‖^2)≤A^2+(S-A)*D ∧
    ∀ i, i≤m → ‖(monicIteratedDerivative F k).coeff (m-i)‖≤g i ∧
      ‖(polynomialHighPart F k).coeff (n-i)‖≤((n.choose i:ℝ)/(m.choose i:ℝ))*g i := by
  dsimp only
  let G := monicIteratedDerivative F k
  let m := n-k
  have hdeg : G.natDegree=m := (monicIteratedDerivative_natDegree F hF k (by omega)).trans
    (by rw [hn])
  have hG := monicIteratedDerivative_monic F hF k (by omega)
  have hGc := monicIteratedDerivative_centered F hF hc k (by omega)
  have hcent : ∑ i, ξ i=0 := by
    have h := (isCentered_iff_sum_roots G hG (by dsimp only [m] at hdeg; omega)).mp hGc
    rw [←hξ] at h
    simpa only [Multiset.sum_coe,List.sum_ofFn] using h
  have hm : 5≤G.natDegree := by dsimp only [m] at hdeg; omega
  obtain ⟨hs,hp⟩ := centered_root_newton_inputs hm ξ hcent A hA he
  obtain ⟨_,hpow⟩ := ordered_root_radii hm ξ hcent A hA he
  have hp₂ := hpow 2 (by norm_num)
  simp only [hdeg] at hp hs hp₂
  norm_num only [Real.rpow_two,show (2:ℝ)-1=1 by norm_num,Real.rpow_one] at hp₂
  intro hrec
  refine ⟨hcent,hs,hp₂,?_⟩
  intro i hi
  have hb : ‖G.coeff (m-i)‖≤g i := by
    rw [←hdeg]
    let P (j : ℕ) := if j=1 then 0 else A^j+(1000*A/433-A)*
      ((1000*A/433+A)/((m:ℝ)-1))^(j-1)
    apply centered_monic_coefficient_majorant G hG hGc (by omega) ξ hξ _ hs P g ?_ hg₀ hg₁ ?_ i (by omega)
    · exact fun j hj _ => hp j hj
    · simpa only [hdeg,m] using hrec
  refine ⟨hb,?_⟩
  rw [polynomialHighPart_coeff F k _ (by omega),ite_eq_left (by omega),←hn,
    ←monicIteratedDerivative_coefficient_ratio F k i (by omega) (by omega),norm_mul,norm_div,
    Complex.norm_natCast,Complex.norm_natCast]
  rw [hn]
  exact mul_le_mul_of_nonneg_left hb (by positivity)
end EHP
end
end
