import Conjectures.Erdos.P114.M0592
import Conjectures.Erdos.P114.M0587
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Slope
import Mathlib.Tactic
import Conjectures.Erdos.P114.M0603
import Conjectures.Erdos.P114.M0128
import Conjectures.Erdos.P114.M0673
import Conjectures.Erdos.P114.M0456
section
noncomputable section
open Complex Set
open scoped ENNReal
namespace EHP
theorem marked_root_prefix {m : ℕ} (hm : 2≤m) (ξ : Fin m → ℂ)
    (hc : ∑ i, ξ i=0) (s : Finset (Fin m)) (hs : s.Nonempty) (ht : sᶜ.Nonempty)
    (A : ℝ) (hA : 0≤A)
    (hU : weightedRootEnergy ξ (fun _ => 1)≤ENNReal.ofReal (2*equalPairConstant*A)) :
    (∑ i ∈ s, ‖ξ i‖) ≤ A*((m:ℝ)+(s.card:ℝ)-2)/(sᶜ.card:ℝ) := by
  classical
  let t := sᶜ
  let v : ℂ := (t.card:ℂ)⁻¹*(∑ j ∈ t, ξ j)
  let y (i : Fin m) := ξ i-v
  have hk : (0:ℝ)<t.card := by exact_mod_cast Finset.card_pos.mpr ht
  have hkC : (t.card:ℂ)≠0 := by exact_mod_cast (Finset.card_pos.mpr ht).ne'
  have hmR : (2:ℝ)≤m := by exact_mod_cast hm
  have hm₀ : 0<(m:ℝ) := by linarith
  have hms : (s.card:ℂ)+(t.card:ℂ)=m := by exact_mod_cast s.card_add_card_compl.trans (Fintype.card_fin m)
  have htv : (t.card:ℂ)*v=∑ j ∈ t, ξ j := by dsimp [v]; rw [mul_inv_cancel_left₀ hkC]
  have hsc : (∑ i ∈ s, ξ i)= -((t.card:ℂ)*v) := by
    rw [htv]
    exact eq_neg_of_add_eq_zero_left ((s.sum_add_sum_compl ξ).trans hc)
  have hy : (∑ i ∈ s, y i)= -(m:ℂ)*v := by
    simp only [y,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,hsc,←hms]
    ring
  let P := ∑ i ∈ s, ‖ξ i‖
  let Y := ∑ i ∈ s, ‖y i‖
  let D := ∑ i ∈ s, ∑ j ∈ t, ‖ξ i-ξ j‖
  have hD : 0≤D := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _))
  have hC : 0<2*equalPairConstant/(m:ℝ) :=
    div_pos (mul_pos (by norm_num) ((by norm_num : (0:ℝ)<913/1000).trans equalPairConstant_gt)) hm₀
  have hh := (marked_root_energy_lower s hs ht ξ).trans hU
  change ENNReal.ofReal ((2*equalPairConstant/(m:ℝ))*D)≤_ at hh
  have hcross := ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
  rw [ENNReal.toReal_ofReal (mul_nonneg hC.le hD),
    ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (by norm_num) equalPairConstant_nonneg) hA)] at hcross
  have hDA : D≤(m:ℝ)*A := by
    apply (mul_le_mul_iff_right₀ hC).mp
    convert hcross using 1; field_simp
  have hyi (i : Fin m) : (t.card:ℝ)*‖y i‖≤∑ j ∈ t, ‖ξ i-ξ j‖ := by
    have hid : (∑ j ∈ t, (ξ i-ξ j))=(t.card:ℂ)*y i := by
      rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,←htv]
      dsimp only [y]
      ring
    have h := norm_sum_le t (fun j => ξ i-ξ j)
    rw [hid,norm_mul] at h
    simpa using h
  have hY : (t.card:ℝ)*Y≤D := by
    dsimp only [Y,D]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => hyi i)
  have hpi (i : Fin m) (hi : i∈s) :
      (m:ℝ)*‖ξ i‖≤((m:ℝ)-2)*‖y i‖+Y := by
    have he := Finset.sum_erase_add s y hi
    rw [hy] at he
    have hid : (m:ℂ)*ξ i=((m:ℂ)-1)*y i-(∑ j ∈ s.erase i, y j) := by
      rw [eq_sub_of_add_eq he]
      dsimp only [y]
      ring
    have hn := norm_sub_le (((m:ℂ)-1)*y i) (∑ j ∈ s.erase i, y j)
    rw [←hid,norm_mul,norm_mul,show (m:ℂ)-1=(((m:ℝ)-1:ℝ):ℂ) by push_cast; rfl,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0≤(m:ℝ)-1)] at hn
    have hn' : (m:ℝ)*‖ξ i‖≤((m:ℝ)-1)*‖y i‖+‖∑ j ∈ s.erase i, y j‖ := by simpa using hn
    have ha := Finset.sum_erase_add s (fun j => ‖y j‖) hi
    change _+_=Y at ha
    linarith only [hn',norm_sum_le (s.erase i) y,ha]
  have hP := Finset.sum_le_sum hpi
  rw [←Finset.mul_sum,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at hP
  change (m:ℝ)*P≤((m:ℝ)-2)*Y+(s.card:ℝ)*Y at hP
  have hcoef : 0≤(m:ℝ)+(s.card:ℝ)-2 := by linarith only [hmR,Nat.cast_nonneg (α:=ℝ) s.card]
  apply (le_div_iff₀ hk).mpr
  apply (mul_le_mul_iff_right₀ hm₀).mp
  change (m:ℝ)*(P*(t.card:ℝ))≤_
  calc
    _ ≤ ((m:ℝ)+(s.card:ℝ)-2)*((t.card:ℝ)*Y) := by
      nlinarith only [mul_le_mul_of_nonneg_right hP hk.le]
    _ ≤ ((m:ℝ)+(s.card:ℝ)-2)*((m:ℝ)*A) := mul_le_mul_of_nonneg_left (hY.trans hDA) hcoef
    _ = _ := by ring
end EHP
end
end
section
noncomputable section
open Finset Set
namespace EHP
private theorem rpow_split_at_one {x q : ℝ} (hx : 0≤x) (hq : 1≤q) :
    x^q=x*x^(q-1) := by
  rcases hx.eq_or_lt with h|h
  · rw [←h,Real.zero_rpow (by linarith : q≠0),zero_mul]
  · calc
      x^q=x^((q-1)+1) := by rw [sub_add_cancel]
      _ = _ := by rw [Real.rpow_add_one h.ne',mul_comm]
theorem sum_rpow_of_total_and_excess {m : ℕ} (b : Fin m → ℝ) (S A D q : ℝ)
    (hD : 0<D) (hDA : D<A) (hq : 1≤q) (hb : ∀ i, 0≤b i) (hA : ∀ i, b i≤A)
    (htotal : ∑ i, b i≤S) (hexcess : ∑ i, max (b i-D) 0≤A-D) :
    ∑ i, (b i)^q ≤ A^q+(S-A)*D^(q-1) := by
  let H := D^(q-1)
  let K := (A^q-A*H)/(A-D)
  have hden : 0<A-D := sub_pos.mpr hDA
  have hA₀ := hD.trans hDA
  have hH : 0≤H := Real.rpow_nonneg hD.le _
  have hHA : H≤A^(q-1) := Real.rpow_le_rpow hD.le hDA.le (sub_nonneg.mpr hq)
  have hK : 0≤K := by
    apply div_nonneg _ hden.le
    rw [rpow_split_at_one hA₀.le hq]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left hHA hA₀.le)
  have hpoint (i) : (b i)^q≤ H*b i+K*max (b i-D) 0 := by
    let y := b i
    by_cases hy : y≤D
    · rw [max_eq_right (sub_nonpos.mpr hy),mul_zero,add_zero]
      rw [rpow_split_at_one (hb i) hq,mul_comm H]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hb i) hy (sub_nonneg.mpr hq)) (hb i)
    · have hyD : D≤y := (lt_of_not_ge hy).le
      have hyA := hA i
      have hw : (A-y)/(A-D)+(y-D)/(A-D)=1 := by field_simp [hden.ne']; ring
      have hmix : ((A-y)/(A-D)) • D+((y-D)/(A-D)) • A=y := by
        simp only [smul_eq_mul]; field_simp [hden.ne']; ring
      have hh := (convexOn_rpow hq).2 (x:=D) (y:=A) hD.le hA₀.le
        (div_nonneg (sub_nonneg.mpr hyA) hden.le) (div_nonneg (sub_nonneg.mpr hyD) hden.le) hw
      rw [hmix] at hh
      change y^q≤(A-y)/(A-D)*D^q+(y-D)/(A-D)*A^q at hh
      change y^q≤H*y+K*max (y-D) 0
      rw [max_eq_left (sub_nonneg.mpr hyD)]
      apply hh.trans_eq
      rw [rpow_split_at_one hD.le hq]
      change (A-y)/(A-D)*(D*H)+(y-D)/(A-D)*A^q=H*y+(A^q-A*H)/(A-D)*(y-D)
      field_simp [hden.ne']; ring
  have hk : K*(A-D)=A^q-A*H := div_mul_cancel₀ _ hden.ne'
  calc
    _ ≤ ∑ i, (H*b i+K*max (b i-D) 0) := Finset.sum_le_sum (fun i _ => hpoint i)
    _ = H*(∑ i, b i)+K*(∑ i, max (b i-D) 0) := by rw [Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum]
    _ ≤ H*S+K*(A-D) := add_le_add (mul_le_mul_of_nonneg_left htotal hH)
      (mul_le_mul_of_nonneg_left hexcess hK)
    _ = A^q+(S-A)*D^(q-1) := by rw [hk]; dsimp only [H]; ring
end EHP
end
end
section
noncomputable section
open Finset
open scoped ENNReal
namespace EHP
theorem ordered_root_radii {m : ℕ} (hm : 5≤m) (ξ : Fin m → ℂ)
    (hc : ∑ i, ξ i=0) (A : ℝ) (hA : 0<A)
    (hU : weightedRootEnergy ξ (fun _ => 1)≤ENNReal.ofReal (2*equalPairConstant*A)) :
    let S := 1000*A/433
    let D := (S+A)/((m:ℝ)-1)
    (∀ i, ‖ξ i‖≤A) ∧ ∀ q : ℝ, 1≤q → ∑ i, ‖ξ i‖^q ≤ A^q+(S-A)*D^(q-1) := by
  let S := 1000*A/433
  let D := (S+A)/((m:ℝ)-1)
  let b (i : Fin m) := ‖ξ i‖
  have hb (i) : 0≤b i := norm_nonneg _
  have hc₀ : 0<equalPairConstant := lt_trans (by norm_num : (0:ℝ)<913/1000) equalPairConstant_gt
  have hmul : 0<2*equalPairConstant := mul_pos (by norm_num) hc₀
  have hbound : 0≤2*equalPairConstant*A := (mul_pos hmul hA).le
  have hmax (i) : b i≤A := by
    have h := (centered_root_sharp_radius (by omega : 2≤m) ξ hc i).trans hU
    exact (mul_le_mul_iff_right₀ hmul).mp ((ENNReal.ofReal_le_ofReal_iff hbound).mp h)
  have hcent := centered_weighted_first_absolute_moment ξ (fun _ => 1) (fun _ => by norm_num)
    (by simpa only [one_smul] using hc)
  simp only [one_mul] at hcent
  have hfirst := (ENNReal.ofReal_le_ofReal_iff hbound).mp (hcent.trans hU)
  have hfirst' : Real.sqrt 3/2*(∑ i, b i) ≤ 2*A := by
    apply (mul_le_mul_iff_right₀ hc₀).mp
    change equalPairConstant*(Real.sqrt 3/2*(∑ i, ‖ξ i‖))≤equalPairConstant*(2*A)
    linarith only [hfirst]
  have hsqrt : (433/250:ℝ)<Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have htotal : ∑ i, b i≤S := by
    dsimp only [S]
    linarith only [hfirst',mul_le_mul_of_nonneg_right hsqrt.le
      (show 0≤∑ i, b i from Finset.sum_nonneg (fun i _ => hb i))]
  have hmR : (5:ℝ)≤m := by exact_mod_cast hm
  have hm₀ : 0<(m:ℝ)-1 := by linarith only [hmR]
  have hS : 0<S := by dsimp only [S]; positivity
  have hD : 0<D := div_pos (add_pos hS hA) hm₀
  have hDA : D<A := by
    apply (div_lt_iff₀ hm₀).mpr
    dsimp only [S]
    nlinarith only [mul_le_mul_of_nonneg_right hmR hA.le,hA]
  have hDS : D*((m:ℝ)-1)=S+A := div_mul_cancel₀ _ hm₀.ne'
  let s := univ.filter (fun i => D<b i)
  have hmem (i) : i∈s ↔ D<b i := by simp [s]
  have hexid : ∑ i, max (b i-D) 0 = (∑ i∈s, b i)-(s.card:ℝ)*D := by
    calc
      _ = ∑ i∈s, max (b i-D) 0 := (Finset.sum_subset (Finset.subset_univ s) (by
        intro i _ hi
        exact max_eq_right (sub_nonpos.mpr (le_of_not_gt (mt (hmem _).mpr hi))))).symm
      _ = ∑ i∈s, (b i-D) := Finset.sum_congr rfl (fun i hi =>
        max_eq_left (sub_nonneg.mpr ((hmem _).mp hi).le))
      _ = _ := by simp only [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
  have hexcess : ∑ i, max (b i-D) 0 ≤ A-D := by
    rw [hexid]
    by_cases hs : s.Nonempty
    · have hcount : (1:ℝ)≤s.card := by exact_mod_cast Finset.card_pos.mpr hs
      suffices hpre : (∑ i∈s, b i) ≤ A+((s.card:ℝ)-1)*D by linarith only [hpre]
      by_cases hcase : S≤A+((s.card:ℝ)-1)*D
      · exact ((Finset.sum_le_univ_sum_of_nonneg (fun i => hb i)).trans htotal).trans hcase
      · have hsc : (s.card:ℝ)+(sᶜ.card:ℝ)=m := by exact_mod_cast s.card_add_card_compl.trans (Fintype.card_fin m)
        have hwide : 2*A<(sᶜ.card:ℝ)*D := by
          have he : (sᶜ.card:ℝ)=(m:ℝ)-s.card := by linarith only [hsc]
          rw [he]
          linarith only [hDS,lt_of_not_ge hcase]
        have ht : 0<(sᶜ.card:ℝ) := by
          by_contra! h
          linarith only [mul_nonpos_of_nonpos_of_nonneg h hD.le,hwide,hA]
        have hcomp : sᶜ.Nonempty := Finset.card_pos.mp (by exact_mod_cast ht)
        apply (marked_root_prefix (by omega : 2≤m) ξ hc s hs hcomp A hA.le hU).trans
        apply (div_le_iff₀ ht).mpr
        rw [←hsc]
        linarith only [mul_le_mul_of_nonneg_right hwide.le (sub_nonneg.mpr hcount)]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      simpa using hDA.le
  exact ⟨hmax, fun q hq => sum_rpow_of_total_and_excess b S A D q hD hDA hq hb hmax htotal hexcess⟩
end EHP
end
end
section
noncomputable section
open Polynomial Finset Complex
open scoped ENNReal
namespace EHP
theorem centered_root_newton_inputs {m : ℕ} (hm : 5≤m) (ξ : Fin m → ℂ)
    (hc : ∑ i, ξ i=0) (A : ℝ) (hA : 0<A)
    (hU : weightedRootEnergy ξ (fun _ => 1)≤ENNReal.ofReal (2*equalPairConstant*A)) :
    let S := 1000*A/433
    let D := (S+A)/((m:ℝ)-1)
    (∑ i, ‖ξ i‖)≤S ∧ ∀ h : ℕ, 1≤h →
      ‖∑ i, ξ i^h‖ ≤ if h=1 then 0 else A^h+(S-A)*D^(h-1) := by
  let S := 1000*A/433
  let D := (S+A)/((m:ℝ)-1)
  obtain ⟨_,hpow⟩ := ordered_root_radii hm ξ hc A hA hU
  constructor
  · simpa only [Real.rpow_one,sub_self,Real.rpow_zero,mul_one,add_sub_cancel] using hpow 1 le_rfl
  · intro h hh
    by_cases he : h=1
    · subst h
      simp [hc]
    · rw [ite_eq_right he]
      apply (norm_sum_le _ _).trans
      simp only [norm_pow]
      have hβ := hpow (h:ℝ) (by exact_mod_cast hh)
      have hexp : (h:ℝ)-1=((h-1:ℕ):ℝ) := by rw [Nat.cast_sub hh,Nat.cast_one]
      simpa only [hexp,Real.rpow_natCast] using hβ
theorem finite_interpolation_high_coefficients (F : ℂ[X]) (hF : F.Monic) (hc : IsCentered F)
    (k : ℕ) (hk : 0<k) (hkn : k+5≤F.natDegree)
    (ξ : Fin (monicIteratedDerivative F k).natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=(monicIteratedDerivative F k).roots)
    (w₀ u : ℂ) (hu : ‖u‖=1) (L : ℝ) (hL : 0<L) (hδ : affineLineDeficit F w₀ u≤L)
    (hK : sampledErrorBound (F.natDegree-k) k < 2*(913/1000:ℝ))
    (B : ℕ → ℝ) (h₀ : 1≤B 0) (h₁ : 0≤B 1) :
    let m := F.natDegree-k
    let A := L/(2*(913/1000:ℝ)-sampledErrorBound m k)
    let S := 1000*A/433
    let D := (S+A)/((m:ℝ)-1)
    let P (h : ℕ) := if h=1 then 0 else A^h+(S-A)*D^(h-1)
    (∀ j, 2≤j → j≤m →
      min ((m.choose j:ℝ)*(S/(m:ℝ))^j) ((∑ l∈range j, B l*P (j-l))/(j:ℝ)) ≤ B j) →
    ∀ j, j≤m →
      ‖(monicIteratedDerivative F k).coeff (m-j)‖≤B j ∧
      ‖(polynomialHighPart F k).coeff (F.natDegree-j)‖ ≤
        ((F.natDegree.choose j:ℝ)/(m.choose j:ℝ))*B j := by
  dsimp only
  let G := monicIteratedDerivative F k
  let m := F.natDegree-k
  let A := L/(2*(913/1000:ℝ)-sampledErrorBound m k)
  let S := 1000*A/433
  let D := (S+A)/((m:ℝ)-1)
  let P (h : ℕ) := if h=1 then 0 else A^h+(S-A)*D^(h-1)
  have hdeg : G.natDegree=m := monicIteratedDerivative_natDegree F hF k (by omega)
  have hm : 5≤m := by dsimp [m]; omega
  have hG := monicIteratedDerivative_monic F hF k (by omega)
  have hGc := monicIteratedDerivative_centered F hF hc k (by omega)
  have hcent : ∑ i, ξ i=0 := by
    have h := (isCentered_iff_sum_roots G hG (by omega)).mp hGc
    rw [←hξ] at h
    simpa only [Multiset.sum_coe,List.sum_ofFn] using h
  have hA : 0<A := div_pos hL (sub_pos.mpr hK)
  have he := (finite_derivative_root_energy_cap F hF hc k hk (by omega) ξ hξ w₀ u hu L hδ hK).2
  obtain ⟨hs,hp⟩ := centered_root_newton_inputs (by omega : 5≤G.natDegree) ξ hcent A hA he
  intro hrec j hj
  have hbnd : ‖G.coeff (m-j)‖≤B j := by
    rw [←hdeg]
    apply centered_monic_coefficient_majorant G hG hGc (by omega) ξ hξ S hs P B ?_ h₀ h₁ ?_ j (by omega)
    · intro h hh _
      simpa only [hdeg] using hp h hh
    · simpa only [hdeg] using hrec
  refine ⟨hbnd,?_⟩
  rw [polynomialHighPart_coeff F k _ (by omega),ite_eq_left (by omega),
    ←monicIteratedDerivative_coefficient_ratio F k j (by omega) hj,norm_mul,norm_div,
    Complex.norm_natCast,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left hbnd (by positivity)
end EHP
end
end
