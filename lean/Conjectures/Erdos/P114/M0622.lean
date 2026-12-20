import Conjectures.Erdos.P114.M0611
section
noncomputable section
open Polynomial Finset Complex
open scoped ENNReal
namespace EHP
open Certificates
theorem peelWeight_cast (m k d : ℕ) :
    (peelWeight m k d:ℝ)=‖(peelBinomial m k d:ℂ)‖ := by
  rw [Complex.norm_intCast]
  by_cases hd : d=0 <;> simp [peelWeight,peelBinomial,hd,←Nat.choose_eq_fast_choose,
    Rat.cast_abs]
theorem peeled_translation_bound {m : ℕ} (hm : 0<m) (ξ : Fin (m+1) → ℂ)
    (hc : ∑ j, ξ j=0) (i : Fin (m+1)) (A : ℝ) (hA : 0<A)
    (hU : weightedRootEnergy ξ (fun _ => 1)≤ENNReal.ofReal (2*equalPairConstant*A))
    (prev : Array ℕ) (hprev : PeeledCoefficientBounds m prev)
    (lo hi b s : ℚ) (hx₀ : (lo:ℝ)*A≤‖ξ i‖) (hx₁ : ‖ξ i‖≤(hi:ℝ)*A)
    (_hhi : 0≤hi) (hb : 0≤b) (hb₁ : b<1) (hs : 0<s)
    (hnum : 1≤((m:ℚ)+1)*(b/(1+(m:ℚ)*b))*lo+(1-b)*s)
    (j : ℕ) (hj : j≤m+1) :
    ‖(labeledPolynomial ξ).coeff (m+1-j)‖≤(peelTranslated m j prev hi s:ℝ)*A^j := by
  let a := ξ i/(m:ℂ)
  let η (k : Fin m) := ξ (i.succAbove k)+a
  let J := labeledPolynomial η
  have hm' : 0<(m:ℝ) := by exact_mod_cast hm
  have hmC : (m:ℂ)≠0 := by exact_mod_cast hm.ne'
  have ha : (m:ℂ)*a=ξ i := by dsimp [a]; field_simp
  have hη : ∑ k, η k=0 := by
    rw [Fin.sum_univ_succAbove ξ i] at hc
    simp only [η,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,ha]
    rwa [add_comm]
  have hnum' := (Rat.cast_le (K:=ℝ)).mpr hnum
  push_cast at hnum'
  have hE := centered_peeled_root_energy hm ξ hc i A lo b s hA hx₀ (Rat.cast_nonneg.mpr hb)
    (by exact_mod_cast hb₁ : (b:ℝ)<1) (Rat.cast_nonneg.mpr hs.le) hnum' hU
  have hJ := hprev η ((s:ℝ)*A) (mul_pos (Rat.cast_pos.mpr hs) hA) hη hE
  have hav : ‖a‖≤((hi:ℝ)/(m:ℝ))*A := by
    simp only [a,norm_div,Complex.norm_natCast]
    convert div_le_div_of_nonneg_right hx₁ hm'.le using 1; ring
  change ‖(labeledPolynomial ξ).coeff (m+1-j)‖≤_
  rw [show labeledPolynomial ξ=(X-C ((m:ℂ)*a))*J.comp (X+C a) from labeledPolynomial_remove hm ξ i,
    coeff_peeled_polynomial J m (labeledPolynomial_degree η)]
  apply (norm_sum_le _ _).trans
  unfold peelTranslated
  push_cast only [Rat.cast_sum,Rat.cast_mul,Rat.cast_pow,Rat.cast_div,Rat.cast_natCast]
  rw [sum_mul]
  apply sum_le_sum
  intro q hq
  have hqm : q≤m := Nat.le_of_lt_succ (mem_range.mp hq)
  rw [peelWeight_cast,norm_mul,norm_mul,norm_pow]
  by_cases hqj : q≤j
  · have hex : m-q+1-(m+1-j)=j-q := by omega
    rw [hex]
    have hh := mul_le_mul (mul_le_mul_of_nonneg_right (hJ q hqm)
      (norm_nonneg (peelBinomial m (m-q) (m+1-j):ℂ)))
      (pow_le_pow_left₀ (norm_nonneg _) hav (j-q)) (pow_nonneg (norm_nonneg _) _)
      (mul_nonneg (mul_nonneg (peelCap_nonneg prev q)
        (pow_nonneg (mul_nonneg (Rat.cast_nonneg.mpr hs.le) hA.le) _)) (norm_nonneg _))
    apply hh.trans_eq
    rw [mul_pow,mul_pow]
    have hp : A^q*A^(j-q)=A^j := by rw [←pow_add,Nat.add_sub_of_le hqj]
    linear_combination ((peelCap prev q:ℝ)*(s:ℝ)^q*((hi:ℝ)/(m:ℝ))^(j-q)*
      ‖(peelBinomial m (m-q) (m+1-j):ℂ)‖)*hp
  · rw [peelBinomial_zero (by omega : (m-q)+1<m+1-j)]
    simp
end EHP
end
end
section
noncomputable section
open Polynomial Finset Complex
open scoped ENNReal
namespace EHP
open Certificates
private theorem labeled_centered_coeff {m : ℕ} (hm : 0<m) (ξ : Fin m → ℂ)
    (hc : ∑ k, ξ k=0) : (labeledPolynomial ξ).coeff (m-1)=0 := by
  have h := Polynomial.prod_X_sub_C_coeff_card_pred (univ : Finset (Fin m)) ξ (by simpa using hm)
  simpa only [labeledPolynomial,card_univ,Fintype.card_fin,hc,neg_zero] using h
private theorem labeled_leading_coeff {m : ℕ} (ξ : Fin m → ℂ) :
    (labeledPolynomial ξ).coeff m=1 := by
  simpa only [←coeff_natDegree,labeledPolynomial_degree] using (labeledPolynomial_monic ξ).leadingCoeff
private theorem normalized_maximum_radius {m : ℕ} (hm : 2≤m) (ξ : Fin m → ℂ)
    (hc : ∑ k, ξ k=0) (i : Fin m) (A : ℝ) (hA : 0<A)
    (hU : weightedRootEnergy ξ (fun _ => 1)≤ENNReal.ofReal (2*equalPairConstant*A)) :
    ‖ξ i‖≤A := by
  have hC : 0<2*equalPairConstant := by linarith only [equalPairConstant_gt]
  have hh := (centered_root_sharp_radius hm ξ hc i).trans hU
  exact (mul_le_mul_iff_right₀ hC).mp ((ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC.le hA.le)).mp hh)
theorem certify_peeled_quadratic (g : Array ℕ) (h₀ : 1≤peelCap g 0) (h₂ : 1≤peelCap g 2) :
    PeeledCoefficientBounds 2 g := by
  intro ξ A hA hc hU j hj
  have hr (i : Fin 2) := normalized_maximum_radius (by decide : 2≤2) ξ hc i A hA hU
  interval_cases j
  · simpa only [Nat.sub_zero,labeled_leading_coeff,norm_one,pow_zero,mul_one] using
      (show (1:ℝ)≤(peelCap g 0:ℝ) by exact_mod_cast h₀)
  · rw [labeled_centered_coeff (by decide : 0<2) ξ hc,norm_zero]
    exact mul_nonneg (peelCap_nonneg _ _) (pow_pos hA _).le
  · have hm := labeled_coefficient_mean (by decide : 0<2) ξ 2 le_rfl
    have hs : (∑ i, ‖ξ i‖)/(2:ℝ)≤A := by
      rw [Fin.sum_univ_two]
      linarith only [hr 0,hr 1]
    norm_num only [Nat.choose_self,Nat.cast_one,one_mul,Nat.cast_ofNat] at hm
    apply (hm.trans (pow_le_pow_left₀ (by positivity) hs 2)).trans
    exact le_mul_of_one_le_left (pow_pos hA _).le (by exact_mod_cast h₂)
private theorem interval_from_cover (m j : ℕ) (prev curr : Array ℕ) (lo : ℚ)
    (cs : List PeelInterval) (hc : peelCover m j prev curr lo cs=true)
    (r : ℝ) (hr₀ : 0≤r) (hr₁ : r≤1) (hlo : (lo:ℝ)<r ∨ lo=0) :
    ∃ l : ℚ, ∃ c : PeelInterval, c.valid m j prev curr l ∧ (l:ℝ)≤r ∧ r≤(c.upper:ℝ) := by
  induction cs generalizing lo with
  | nil =>
    simp only [peelCover,decide_eq_true_eq] at hc
    rcases hlo with hl|hl
    · have ha : (1:ℝ)≤(lo:ℝ) := by exact_mod_cast hc
      linarith
    · subst lo; norm_num at hc
  | cons c cs ih =>
    simp only [peelCover,Bool.and_eq_true,decide_eq_true_eq] at hc
    by_cases ht : r≤(c.upper:ℝ)
    · refine ⟨lo,c,hc.1,?_,ht⟩
      rcases hlo with hh|rfl
      · exact hh.le
      · simpa using hr₀
    · exact ih c.upper hc.2 (Or.inl (lt_of_not_ge ht))
theorem certify_peeled_row (m : ℕ) (hm : 2≤m) (prev curr : Array ℕ)
    (hprev : PeeledCoefficientBounds m prev) (h₀ : 1≤peelCap curr 0)
    (proofs : ℕ → PeelCoefficientProof)
    (hcert : ∀ j, 2≤j → j≤m+1 → (proofs j).valid m j prev curr) :
    PeeledCoefficientBounds (m+1) curr := by
  intro ξ A hA hc hU
  have hr := peeled_total_radius ξ A hA hc hU
  obtain ⟨i,_,hmax⟩ := exists_max_image (univ : Finset (Fin (m+1))) (fun i => ‖ξ i‖)
    (by exact univ_nonempty)
  let r := ‖ξ i‖/A
  have hr₀ : 0≤r := div_nonneg (norm_nonneg _) hA.le
  have hr₁ : r≤1 := (div_le_one hA).mpr (normalized_maximum_radius (by omega) ξ hc i A hA hU)
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    by_cases hz : j=0
    · subst j
      simpa only [Nat.sub_zero,labeled_leading_coeff,norm_one,pow_zero,mul_one] using
        (show (1:ℝ)≤(peelCap curr 0:ℝ) by exact_mod_cast h₀)
    by_cases ho : j=1
    · subst j
      rw [labeled_centered_coeff (by omega) ξ hc,norm_zero]
      exact mul_nonneg (peelCap_nonneg _ _) (pow_pos hA _).le
    have hj₂ : 2≤j := by omega
    have hproof := hcert j hj₂ hj
    cases he : proofs j with
    | mean =>
      rw [he] at hproof
      exact (peeled_mean_bound (by omega) ξ A hA hr j hj).trans
        (mul_le_mul_of_nonneg_right ((Rat.cast_le (K:=ℝ)).mpr hproof) (pow_pos hA _).le)
    | intervals cs =>
      rw [he] at hproof
      obtain ⟨lo,c,hval,hl,hu⟩ := interval_from_cover m j prev curr 0 cs hproof r hr₀ hr₁ (Or.inr rfl)
      have hx₀ : (lo:ℝ)*A≤‖ξ i‖ := (le_div_iff₀ hA).mp hl
      have hx₁ : ‖ξ i‖≤(c.upper:ℝ)*A := (div_le_iff₀ hA).mp hu
      have hhi : 0≤c.upper := Rat.cast_nonneg.mp (hr₀.trans hu)
      cases c with
      | newton h =>
        have hn := peeled_newton_bound ξ A hA curr h hhi hc
          (fun k => (hmax k (mem_univ _)).trans hx₁) hr j hj₂ hj
          (fun q hq => ih q hq (by omega))
        exact hn.trans (mul_le_mul_of_nonneg_right
          ((Rat.cast_le (K:=ℝ)).mpr hval.2.2) (pow_pos hA _).le)
      | translated h b s =>
        obtain ⟨_,_,hb,hb₁,hs,hnum,hcap⟩ := hval
        have ht := peeled_translation_bound (by omega) ξ hc i A hA hU prev hprev
          lo h b s hx₀ hx₁ hhi hb hb₁ hs hnum j hj
        exact ht.trans (mul_le_mul_of_nonneg_right
          ((Rat.cast_le (K:=ℝ)).mpr hcap) (pow_pos hA _).le)
end EHP
end
end
