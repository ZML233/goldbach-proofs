import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic
import Conjectures.Erdos.P114.M0127
section
noncomputable section
open Finset Complex
namespace EHP
private theorem product_one_sub_pair_bound {ι : Type*} (y : ι → ℝ) (c : ℝ)
    (_hc₀ : 0≤c) (hc : c≤1) (hy₀ : ∀ i, 0≤y i) (hy : ∀ i, y i≤c) (s : Finset ι) :
    1-(∑ i∈s,y i)≤∏ i∈s,(1-y i) ∧
    (1-c)*(1+c-(∑ i∈s,y i))≤∏ i∈s,(1-y i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty,prod_empty,sub_zero]
    exact ⟨le_rfl,by nlinarith only [sq_nonneg c]⟩
  | insert i s hi ih =>
    rw [sum_insert hi,prod_insert hi]
    let T := ∑ j∈s,y j
    have hT : 0≤T := sum_nonneg fun j _ => hy₀ j
    have hfac : 0≤1-y i := sub_nonneg.mpr ((hy i).trans hc)
    have h₁ := mul_le_mul_of_nonneg_left ih.1 hfac
    have h₂ := mul_le_mul_of_nonneg_left ih.2 hfac
    change (1-y i)*(1-T)≤_ at h₁
    change (1-y i)*((1-c)*(1+c-T))≤_ at h₂
    change 1-(y i+T)≤_ ∧ (1-c)*(1+c-(y i+T))≤_
    constructor
    · exact le_trans (by nlinarith only [mul_nonneg (hy₀ i) hT]) h₁
    · rcases le_total T c with ht|ht
      · exact le_trans (by nlinarith only [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr (hy i))]) h₁
      · have hpos := mul_nonneg (mul_nonneg (sub_nonneg.mpr hc) (hy₀ i)) (sub_nonneg.mpr ht)
        exact le_trans (by nlinarith only [hpos]) h₂
private theorem one_sub_sq_le_norm_mul_exp (w : ℂ) (hw : ‖w‖≤1) :
    1-‖w‖^2≤‖1-w‖*Real.exp w.re := by
  have habs := Complex.abs_re_le_norm w
  have hre : w.re≤1 := (Complex.re_le_norm w).trans hw
  have hneg : -1≤w.re := (abs_le.mp (habs.trans hw)).1
  have hnorm : 1-w.re≤‖1-w‖ := by simpa using Complex.re_le_norm (1-w)
  have hexp : 1+w.re≤Real.exp w.re := by simpa only [add_comm] using Real.add_one_le_exp w.re
  calc
    _ ≤ (1-w.re)*(1+w.re) := by
      have hs := pow_le_pow_left₀ (abs_nonneg w.re) habs 2
      rw [sq_abs] at hs
      nlinarith only [hs]
    _ ≤ _ := mul_le_mul hnorm hexp (by linarith only [hneg]) (norm_nonneg _)
theorem centered_root_product_lower {m : ℕ} (w : Fin m → ℂ)
    (hcent : ∑ i,w i=0) (c X : ℝ) (hc₀ : 0≤c) (hc : c≤1)
    (hw : ∀ i, ‖w i‖^2≤c) (hX : (∑ i,‖w i‖^2)≤X) :
    (1-c)*(1+c-X)≤‖∏ i,(1-w i)‖ := by
  have hreal : ∑ i,(w i).re=0 := by simp only [←Complex.re_sum,hcent,Complex.zero_re]
  have hprod := (product_one_sub_pair_bound (fun i => ‖w i‖^2) c hc₀ hc
    (fun i => sq_nonneg _) hw univ).2
  apply (mul_le_mul_of_nonneg_left (sub_le_sub_left hX (1+c)) (sub_nonneg.mpr hc)).trans
  apply hprod.trans
  have hp : (∏ i,(1-‖w i‖^2))≤∏ i,(‖1-w i‖*Real.exp (w i).re) := by
    apply Finset.prod_le_prod₀
    · exact fun i _ => sub_nonneg.mpr ((hw i).trans hc)
    · intro i _
      apply one_sub_sq_le_norm_mul_exp
      nlinarith only [(hw i).trans hc,sq_nonneg (‖w i‖-1)]
  simpa only [prod_mul_distrib,←Real.exp_sum,hreal,Real.exp_zero,mul_one,norm_prod] using hp
end EHP
end
end
section
noncomputable section
open Polynomial Complex Finset
namespace EHP
theorem eval_div_power_eq_reverse_sum (P : ℂ[X]) (d : ℕ) (hd : P.natDegree≤d)
    (z : ℂ) (hz : z≠0) :
    P.eval z/z^d=∑ i∈range (d+1), P.coeff (d-i)/z^i := by
  rw [Polynomial.eval_eq_sum_range' (p:=P) (hd.trans_lt (Nat.lt_succ_self d)),
    Finset.sum_div,←Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i≤d := by simpa only [mem_range,Nat.lt_succ_iff] using hi
  change P.coeff (d-i)*z^(d-i)/z^d=P.coeff (d-i)/z^i
  apply (div_eq_div_iff (pow_ne_zero _ hz) (pow_ne_zero _ hz)).mpr
  rw [mul_assoc,←pow_add,Nat.sub_add_cancel hi']
theorem dilated_root_product_expansion (G : ℂ[X]) (hG : G.Monic)
    (ξ : Fin G.natDegree → ℂ) (hξ : (List.ofFn ξ : Multiset ℂ)=G.roots)
    (a z : ℂ) (ha : a≠0) (hz : z≠0) :
    (∏ i,(1-(a/z)*ξ i))=∑ i∈range (G.natDegree+1), G.coeff (G.natDegree-i)*a^i/z^i := by
  let y := z/a
  have hy : y≠0 := div_ne_zero hz ha
  have he : G.eval y=∏ i,(y-ξ i) := by
    rw [(IsAlgClosed.splits G).eval_eq_prod_roots_of_monic hG,←hξ]
    simp only [Multiset.map_coe,List.map_ofFn,Multiset.prod_coe,List.prod_ofFn,Function.comp_apply]
  calc
    _ = ∏ i,((y-ξ i)/y) := by
      apply prod_congr rfl
      intro i _
      dsimp only [y]
      field_simp
    _ = G.eval y/y^G.natDegree := by simp only [prod_div_distrib,prod_const,card_univ,Fintype.card_fin,he]
    _ = _ := by
      rw [eval_div_power_eq_reverse_sum G G.natDegree le_rfl y hy]
      apply sum_congr rfl
      intro i _
      dsimp only [y]
      rw [div_pow,div_div_eq_mul_div]
theorem dilated_root_product_lower {m : ℕ} (ξ : Fin m → ℂ) (hcent : ∑ i,ξ i=0)
    (a r A P₂ : ℝ) (ha : 0≤a) (hr : 0<r) (hA : ∀ i,‖ξ i‖≤A)
    (hP₂ : (∑ i,‖ξ i‖^2)≤P₂) (hsep : (a/r*A)^2≤1)
    (z : ℂ) (hz : r≤‖z‖) :
    (1-(a/r*A)^2)*(1+(a/r*A)^2-(a/r)^2*P₂)≤‖∏ i,(1-((a:ℂ)/z)*ξ i)‖ := by
  let u := (a:ℂ)/z
  have hu : ‖u‖≤a/r := by
    rw [show ‖u‖=a/‖z‖ by simp [u,abs_of_nonneg ha]]
    exact div_le_div_of_nonneg_left ha hr hz
  have haq : 0≤a/r := div_nonneg ha hr.le
  apply centered_root_product_lower (fun i => u*ξ i) (by rw [←mul_sum,hcent,mul_zero])
    _ _ (sq_nonneg _) hsep
  · intro i
    rw [norm_mul]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul hu (hA i) (norm_nonneg _) haq) 2
  · simp only [norm_mul,mul_pow,←Finset.mul_sum]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hu 2) hP₂ (sum_nonneg (fun i _ => sq_nonneg _))
      (sq_nonneg _)
end EHP
end
end
section
noncomputable section
open Complex Polynomial Finset
namespace EHP
theorem root_radius_of_reverse_comparison (P : ℂ[X]) (d : ℕ) (hd : P.natDegree≤d)
    (scale : ℂ) (b : ℕ → ℂ) (e : ℕ → ℝ) (r K : ℝ) (hr : 0<r)
    (hc : ∀ i, i≤d → ‖b i-P.coeff (d-i)/scale‖≤e i)
    (hmodel : ∀ z : ℂ, r≤‖z‖ → K≤‖∑ i∈range (d+1), b i/z^i‖)
    (herr : (∑ i∈range (d+1), e i/r^i)<K) (z : ℂ) (hz : P.eval z=0) :
    ‖z‖<r := by
  by_contra! hout
  have hz₀ : z≠0 := norm_pos_iff.mp (hr.trans_le hout)
  have hsum : (∑ i∈range (d+1), (P.coeff (d-i)/scale)/z^i)=0 := by
    calc
      _ = (∑ i∈range (d+1), P.coeff (d-i)/z^i)/scale := by
        rw [sum_div]
        apply sum_congr rfl
        intro i _
        ring
      _ = 0 := by rw [←eval_div_power_eq_reverse_sum P d hd z hz₀,hz,zero_div,zero_div]
  have hmod := hmodel z hout
  have heq : (∑ i∈range (d+1), (b i-P.coeff (d-i)/scale)/z^i)=∑ i∈range (d+1), b i/z^i := by
    simp only [sub_div,sum_sub_distrib,hsum,sub_zero]
  rw [←heq] at hmod
  apply herr.not_ge
  apply hmod.trans ((norm_sum_le _ _).trans _)
  apply sum_le_sum
  intro i hi
  have hi' : i≤d := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have hbound := hc i hi'
  rw [norm_div,norm_pow]
  apply (div_le_div_of_nonneg_right hbound (pow_nonneg (norm_nonneg _) _)).trans
  exact div_le_div_of_nonneg_left ((norm_nonneg _).trans hbound) (pow_pos hr _)
    (pow_le_pow_left₀ hr.le hout _)
theorem sum_supported_prefix {α : Type*} [AddCommMonoid α] (f : ℕ → α) (m n : ℕ) (hm : m<n) :
    (∑ i∈range n, if i≤m then f i else 0)=∑ i∈range (m+1), f i := by
  rw [←sum_filter]
  have hs : (range n).filter (fun i => i≤m)=range (m+1) := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  rw [hs]
end EHP
end
end
