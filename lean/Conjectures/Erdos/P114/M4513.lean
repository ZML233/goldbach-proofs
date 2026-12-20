import Conjectures.Erdos.P114.M4321
import Conjectures.Erdos.P114.M0687
import Conjectures.Erdos.P114.M4495
import Conjectures.Erdos.P114.M0493
import Conjectures.Erdos.P114.M4508
import Conjectures.Erdos.P114.M0098
import Conjectures.Erdos.P114.M4398
section
noncomputable section
open Polynomial Complex Finset Set Metric MeasureTheory
namespace EHP.Certificates.AveragedInterpolationRow
theorem rootData (w : AveragedInterpolationRow) (n : ℕ) (hw : w.validBounds n)
    (F : ℂ[X]) (hF : F.Monic) (hc : IsCentered F) (hd : F.natDegree=n)
    (ξ : Fin (monicIteratedDerivative F w.k).natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=(monicIteratedDerivative F w.k).roots)
    (hδ : lineDeficit F≤4/5) :
    (∑ i, ξ i)=0 ∧ (∀ i, ‖ξ i‖≤w.A) ∧ (∑ i, ‖ξ i‖)≤w.mass ∧
    (∑ i, ‖ξ i‖^2)≤w.secondMoment n ∧
    ∀ i, i≤n-w.k → ‖(monicIteratedDerivative F w.k).coeff (n-w.k-i)‖≤w.root i ∧
      ‖(polynomialHighPart F w.k).coeff (n-i)‖≤w.high n i := by
  obtain ⟨hn,hk,hkn,hA,_,_,_,_,_,_,_,hcap,_,hg₀,hg₁,hrec,_⟩ := hw
  have hA' : (0:ℝ)<w.A := by exact_mod_cast hA
  have hcap' := Rat.cast_le (K:=ℝ) |>.mpr hcap
  push_cast at hcap'
  have he := finite_enclosed_root_energy F hF hc n w.k hd hn hk hkn ξ hξ w.A hA' hcap' hδ
  have hm : (monicIteratedDerivative F w.k).natDegree=n-w.k := by
    rw [monicIteratedDerivative_natDegree F hF w.k (by omega),hd]
  obtain ⟨hcent,hS,h₂,hg⟩ := finite_enclosed_high_coefficients F hF hc n w.k hd hkn ξ hξ w.A hA' he
    (fun j => (w.root j:ℝ)) (by exact_mod_cast hg₀) (by exact_mod_cast hg₁) (by
      intro i hi him
      obtain ⟨j,rfl⟩ : ∃ j, i=j+2 := ⟨i-2,by omega⟩
      have hh := Rat.cast_le (K:=ℝ) |>.mpr (hrec (⟨j,by omega⟩ : Fin (n-w.k-1)))
      push_cast [Rat.cast_min,apply_ite,←Nat.choose_eq_fast_choose] at hh
      simpa only [mul_ite,Nat.cast_add,Nat.cast_ofNat] using hh)
  refine ⟨hcent,(ordered_root_radii (by omega) ξ hcent _ hA' he).1,?_,?_,?_⟩
  · simpa [mass] using hS
  · simpa [secondMoment,mass] using h₂
  · intro i hi
    simpa [high,←Nat.choose_eq_fast_choose] using hg i hi
theorem derivative_disk_bound (w : AveragedInterpolationRow) (n : ℕ) (hw : w.validBounds n)
    (G : ℂ[X]) (hG : G.Monic) (hm : G.natDegree=n-w.k)
    (ξ : Fin G.natDegree → ℂ) (hξ : (List.ofFn ξ : Multiset ℂ)=G.roots)
    (hcent : ∑ i,ξ i=0) (hS : (∑ i,‖ξ i‖)≤w.mass) (h₂ : (∑ i,‖ξ i‖^2)≤w.secondMoment n)
    (hg : ∀ i, i≤n-w.k → ‖G.coeff (n-w.k-i)‖≤w.root i)
    (z : ℂ) (hz : ‖z‖≤Real.sqrt ((w.s:ℝ)^2+(w.H:ℝ)^2)) : ‖G.eval z‖≤w.B := by
  obtain ⟨_,_,hkn,_,_,_,_,_,_,hv,hB,_,_,_,_,_,hrad,hdisk,_⟩ := hw
  have hv' : (0:ℝ)≤w.v := by exact_mod_cast hv
  have hB' : (0:ℝ)≤w.B := by exact_mod_cast hB
  have hrad' := Rat.cast_le (K:=ℝ) |>.mpr hrad
  push_cast at hrad'
  have h := finite_monic_root_disk_growth G hG (by omega) ξ hξ hcent w.v w.mass (w.secondMoment n)
    hv' hS h₂ (fun i => (w.root i:ℝ)) (by rwa [hm]) z (hz.trans ((Real.sqrt_le_iff).mpr ⟨hv',hrad'⟩))
  rw [hm] at h
  rcases hdisk with h₁|h₂'|h₃
  · have h₁' := Rat.cast_le (K:=ℝ) |>.mpr h₁
    push_cast at h₁'
    exact h.trans ((min_le_left _ _).trans h₁')
  · have h₂r := Rat.cast_le (K:=ℝ) |>.mpr h₂'
    push_cast at h₂r
    apply (h.trans ((min_le_right _ _).trans (min_le_left _ _))).trans
    simpa [mass] using h₂r
  · have h₃r := Rat.cast_le (K:=ℝ) |>.mpr h₃
    push_cast at h₃r
    apply (h.trans ((min_le_right _ _).trans (min_le_right _ _))).trans
    have hpos : (0:ℝ)≤w.secondMoment n := (sum_nonneg (fun i _ => sq_nonneg ‖ξ i‖)).trans h₂
    apply (sq_le_sq₀ (pow_nonneg (Real.sqrt_nonneg _) _) hB').mp
    rw [←pow_mul,mul_comm (n-w.k) 2,pow_mul,Real.sq_sqrt (by positivity)]
    simpa [secondMoment,mass] using h₃r
theorem parallel_counts (w : AveragedInterpolationRow) (n : ℕ) (hw : w.validBounds n)
    (F : ℂ[X]) (hF : F.Monic) (hd : F.natDegree=n)
    (ξ : Fin (monicIteratedDerivative F w.k).natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=(monicIteratedDerivative F w.k).roots)
    (hS : (∑ i,‖ξ i‖)≤w.mass) (hδ : lineDeficit F≤4/5) :
    ∃ θ : ℝ, ∃ E : Set ℝ, E⊆Ioo 0 (w.H:ℝ) ∧ ENNReal.ofReal ((w.γ:ℝ)*w.H)≤volume E ∧
      ∀ h∈E, ∀ j<w.k, w.M+j≤realRootCountIn
        (derivative^[j] (realSlice F (Complex.exp ((θ:ℂ)*I)) h)) (Icc (-(w.s:ℝ)) w.s) := by
  obtain ⟨hn,_,hkn,hA,hs,hH,hγ,hγ₁,_,_,_,_,hcount,_⟩ := hw
  let m := n-w.k
  let C := ((m:ℝ)*(w.H:ℝ)^2/(w.s:ℝ)+2*(w.mass:ℝ)+4/5)/(157/50)
  have hs' : (0:ℝ)<w.s := by exact_mod_cast hs
  have hS' : (0:ℝ)≤w.mass := (sum_nonneg fun i _ => norm_nonneg (ξ i)).trans hS
  have hC : 0<C := by dsimp only [C]; positivity
  apply finite_averaged_interpolation_counts F hF (by omega) w.k w.M (by omega) ξ hξ w.s w.H w.γ C
    hs' (by exact_mod_cast hH) (by exact_mod_cast hγ.le) (by exact_mod_cast hγ₁) hC
  · rw [hd]
    have hπ := mul_le_mul_of_nonneg_right Real.pi_gt_d2.le hC.le
    have he : (157/50)*C=(m:ℝ)*(w.H:ℝ)^2/(w.s:ℝ)+2*(w.mass:ℝ)+4/5 := by dsimp only [C]; ring
    have he' : (m:ℝ)*(2*(w.H:ℝ)^2/(w.s:ℝ))=2*((m:ℝ)*(w.H:ℝ)^2/(w.s:ℝ)) := by ring
    change (m:ℝ)*_+_+_≤_
    rw [he']
    linarith only [hπ,he,hS,hδ]
  · have hh := Rat.cast_lt (K:=ℝ) |>.mpr hcount
    push_cast at hh
    rw [hd]
    simpa [C,m,mass] using hh
end EHP.Certificates.AveragedInterpolationRow
end
end
section
noncomputable section
open Complex Polynomial Finset Set Metric MeasureTheory
namespace EHP.Certificates.AveragedInterpolationRow
private theorem validBlocks_sound (M j : ℕ) (ls : List ℕ)
    (h : validBlocks M j ls=true) : admissibleInterpolationBlocks M j ls := by
  induction ls generalizing j with
  | nil => trivial
  | cons l ls ih =>
    simp only [validBlocks,Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨h.1.1,h.1.2,ih _ h.2⟩
private theorem tail_cast (w : AveragedInterpolationRow) (j : ℕ) :
    (w.tail j:ℝ)=higherCoefficientTail w.k j (w.H:ℝ) (fun i => (w.low i:ℝ)) := by
  simp [tail,higherCoefficientTail,←Nat.choose_eq_fast_choose]
theorem coefficient_bounds (w : AveragedInterpolationRow) (n : ℕ) (hw : w.validBounds n)
    (F : ℂ[X]) (hF : F.Monic) (hc : IsCentered F) (hd : F.natDegree=n)
    (hδ : lineDeficit F≤4/5) :
    ∀ j, 0<j → j<n → ‖F.coeff j‖≤w.coeffBound n j := by
  let G := monicIteratedDerivative F w.k
  obtain ⟨ξ,hξ⟩ := exists_root_enumeration G
  obtain ⟨hcent,_,hS,h₂,hg⟩ := w.rootData n hw F hF hc hd ξ hξ hδ
  obtain ⟨θ,E,hsub,hvol,hcnt⟩ := w.parallel_counts n hw F hF hd ξ hξ hS hδ
  have hrow := hw
  obtain ⟨_,hk,hkn,_,hs,hH,hγ,_,_,_,hB,_,_,_,_,_,_,_,hblocks,hrec⟩ := hrow
  have hm : G.natDegree=n-w.k := by
    dsimp only [G]
    rw [monicIteratedDerivative_natDegree F hF w.k (by omega),hd]
  have hdisk := w.derivative_disk_bound n hw G (monicIteratedDerivative_monic F hF w.k (by omega))
    hm ξ hξ hcent hS h₂ (fun i hi => (hg i hi).1)
  have hT (i : ℕ) (hi : i≤F.natDegree-w.k) :
      ‖(polynomialHighPart F w.k).coeff (F.natDegree-i)‖≤w.high n i := by
    rw [hd] at hi ⊢
    exact (hg i hi).2
  have hlow := finite_low_coefficients_from_many_slices F w.k w.M (by omega) (by omega) θ
    w.s w.H ((w.γ:ℝ)*w.H) w.B (by exact_mod_cast hs.le)
    (mul_pos (by exact_mod_cast hγ) (by exact_mod_cast hH))
    (by exact_mod_cast hB) hdisk
    (fun i => (w.high n i:ℝ)) (fun j => (w.sliceBound n j:ℝ)) (fun j => (w.low j:ℝ))
    hT E hsub hvol hcnt (by
      intro j hj
      have ⟨hne,hsum,hok⟩ := hblocks (⟨j,hj⟩ : Fin w.k)
      change w.blocks j≠[] at hne
      change j+(w.blocks j).sum=w.k at hsum
      change validBlocks w.M j (w.blocks j)=true at hok
      rcases he : w.blocks j with _|⟨l,bs⟩
      · exact False.elim (hne he)
      · rw [he] at hsum hok
        refine ⟨l,bs,?_,validBlocks_sound _ _ _ hok,?_⟩
        · simpa only [List.sum_cons] using hsum
        · simp [sliceBound,he,hd,←Nat.choose_eq_fast_choose,Function.comp_def]
    ) (by
      intro j hj
      have hh := Rat.cast_le (K:=ℝ) |>.mpr (hrec (⟨j,by omega⟩ : Fin (w.k-1)))
      push_cast [tail_cast] at hh
      simpa only [Nat.cast_succ] using hh)
  intro j hj hjn
  by_cases hjk : j<w.k
  · have hh := hlow j hj hjk
    simpa only [coeffBound,ite_eq_left hjk,coeff_sub,polynomialHighPart_coeff F w.k j (by omega),
      ite_eq_right (by omega : ¬ w.k≤j),sub_zero] using hh
  · have hh := (hg (n-j) (by omega)).2
    rw [show n-(n-j)=j by omega,polynomialHighPart_coeff _ _ _ (by omega),ite_eq_left (by omega)] at hh
    simpa only [coeffBound,ite_eq_right hjk] using hh
theorem line_deficit (w : AveragedInterpolationRow) (n : ℕ) (hw : w.validBounds n)
    (hdom : w.leadingDominates n) (hval : w.valueSumSmall n)
    (F : ℂ[X]) (hF : F.Monic) (hd : F.natDegree=n) (hc : IsCentered F)
    (hD : diam (criticalValues F)=2) : 4/5<lineDeficit F := by
  by_contra! hδ
  have hcoef := w.coefficient_bounds n hw F hF hc hd hδ
  have hn := hw.1
  obtain ⟨_,_,_,_,_,_,_,_,hr,_⟩ := hw
  unfold leadingDominates at hdom
  unfold valueSumSmall at hval
  have hdomR := Rat.cast_lt (K:=ℝ) |>.mpr hdom
  have hvalR := Rat.cast_lt (K:=ℝ) |>.mpr hval
  push_cast at hdomR hvalR
  apply (ne_of_lt (critical_value_diameter_of_coefficient_sums F n (by omega) hF hd _
    hcoef w.r (by exact_mod_cast hr) ?_ ?_)) hD
  · simpa only [Nat.cast_succ] using hdomR
  · simpa only [Nat.cast_succ] using hvalR
end EHP.Certificates.AveragedInterpolationRow
end
end
section
noncomputable section
open Polynomial Complex Finset Set Metric
namespace EHP.Certificates.AveragedInterpolationRow
private def modelCoeff (G : ℂ[X]) (m : ℕ) (a : ℚ) (i : ℕ) : ℂ :=
  if i≤m then G.coeff (m-i)*(a:ℂ)^i else 0
private theorem derivative_difference (w : AveragedInterpolationRow) (n : ℕ) (F : ℂ[X])
    (hd : F.natDegree=n) (_hk : 0<w.k) (hkn : w.k≤n) (a : ℚ)
    (hG : ∀ i, i≤n-w.k → ‖(monicIteratedDerivative F w.k).coeff (n-w.k-i)‖≤w.root i)
    (hcoef : ∀ j, 0<j → j<n → ‖F.coeff j‖≤w.coeffBound n j) (i : ℕ) (hi : i<n) :
    ‖modelCoeff (monicIteratedDerivative F w.k) (n-w.k) a i-F.derivative.coeff (n-1-i)/(n:ℂ)‖
      ≤w.dilationError n a i := by
  let G := monicIteratedDerivative F w.k
  let t : ℚ := ((n-i:ℕ):ℚ)/(n:ℚ)
  have ht : 0≤t := by dsimp [t]; positivity
  have ht₀ : ((t:ℚ):ℂ)=((n-i:ℕ):ℂ)/(n:ℂ) := by simp [t]
  have hdc : F.derivative.coeff (n-1-i)/(n:ℂ)=(t:ℂ)*F.coeff (n-i) := by
    rw [coeff_derivative,←Nat.cast_succ,show n-1-i+1=n-i by omega,
      show (n-1-i).succ=n-i by omega,ht₀]
    ring
  rw [hdc]
  by_cases him : i≤n-w.k
  · let q := (Nat.fast_choose n i:ℚ)/(Nat.fast_choose (n-w.k) i:ℚ)
    have hq : (q:ℂ)*G.coeff (n-w.k-i)=F.coeff (n-i) := by
      have h := monicIteratedDerivative_coefficient_ratio F w.k i (by omega) (by omega)
      simpa [q,G,hd,←Nat.choose_eq_fast_choose] using h
    change ‖modelCoeff G (n-w.k) a i-(t:ℂ)*F.coeff (n-i)‖≤_
    rw [modelCoeff,ite_eq_left him,←hq]
    have he : G.coeff (n-w.k-i)*(a:ℂ)^i-(t:ℂ)*((q:ℂ)*G.coeff (n-w.k-i))=
        -(G.coeff (n-w.k-i)*((t*q-a^i:ℚ):ℂ)) := by push_cast; ring
    rw [he,norm_neg,norm_mul,Complex.norm_ratCast]
    apply (mul_le_mul_of_nonneg_right (hG i him) (abs_nonneg _)).trans_eq
    simp only [dilationError,ite_eq_left him,Rat.cast_mul,Rat.cast_abs]
    rfl
  · rw [modelCoeff,ite_eq_right him,zero_sub,norm_neg,norm_mul,Complex.norm_ratCast,abs_of_nonneg
      (show (0:ℝ)≤t by exact_mod_cast ht)]
    have hh := mul_le_mul_of_nonneg_left (hcoef (n-i) (by omega) (by omega))
      (show (0:ℝ)≤t by exact_mod_cast ht)
    simpa only [dilationError,ite_eq_right him,Rat.cast_mul] using hh
theorem product_line_deficit (w : AveragedInterpolationRow) (n : ℕ) (hw : w.validBounds n)
    (a : ℚ) (hproduct : w.productDominates n a) (hval : w.valueSumSmall n)
    (F : ℂ[X]) (hF : F.Monic) (hd : F.natDegree=n) (hc : IsCentered F)
    (hD : diam (criticalValues F)=2) : 4/5<lineDeficit F := by
  by_contra! hδ
  let G := monicIteratedDerivative F w.k
  let m := n-w.k
  obtain ⟨ξ,hξ⟩ := exists_root_enumeration G
  obtain ⟨hcent,hA,_,hP₂,hg⟩ := w.rootData n hw F hF hc hd ξ hξ hδ
  have hb := w.coefficient_bounds n hw F hF hc hd hδ
  have ⟨hn,hk,hkn,_,_,_,_,_,hr,_⟩ := hw
  obtain ⟨ha,hsep,herr⟩ := hproduct
  have hr' : (0:ℝ)<w.r := by exact_mod_cast hr
  have ha' : (0:ℝ)<a := by exact_mod_cast ha
  have hsep' := Rat.cast_le (K:=ℝ) |>.mpr hsep
  have herr' := Rat.cast_lt (K:=ℝ) |>.mpr herr
  push_cast at hsep' herr'
  let K := (1-((a:ℝ)/w.r*w.A)^2)*(1+((a:ℝ)/w.r*w.A)^2-((a:ℝ)/w.r)^2*w.secondMoment n)
  have hgm : G.natDegree=m := (monicIteratedDerivative_natDegree F hF w.k (by omega)).trans
    (by rw [hd])
  have hloc (z : ℂ) (hz : IsCriticalPoint F z) : ‖z‖<w.r := by
    apply root_radius_of_reverse_comparison F.derivative (n-1) (hd ▸ natDegree_derivative_le F)
      (n:ℂ) (modelCoeff G m a) (fun i => (w.dilationError n a i:ℝ)) w.r K hr'
      (fun i hi => derivative_difference w n F hd (by omega) (by omega) a (fun j hj => (hg j hj).1)
        hb i (by omega)) ?_ ?_ z hz
    · intro x hx
      have hx₀ := norm_pos_iff.mp (hr'.trans_le hx)
      have hp := dilated_root_product_lower ξ hcent (a:ℝ) w.r w.A (w.secondMoment n)
        ha'.le hr' hA hP₂ hsep' x hx
      have he := dilated_root_product_expansion G (monicIteratedDerivative_monic F hF w.k (by omega))
        ξ hξ (a:ℂ) x (by exact_mod_cast ha.ne') hx₀
      change K≤‖∏ i,(1-((a:ℂ)/x)*ξ i)‖ at hp
      rw [he,hgm] at hp
      rw [show n-1+1=n by omega]
      have hs : (∑ i∈range n, modelCoeff G m a i/x^i)=
          ∑ i∈range n, if i≤m then G.coeff (m-i)*(a:ℂ)^i/x^i else 0 := by
        apply sum_congr rfl
        intro i _
        by_cases hi : i≤m <;> simp [modelCoeff,hi]
      rw [hs,sum_supported_prefix _ m n (by dsimp only [m]; omega)]
      exact hp
    · rw [show n-1+1=n by omega]
      exact herr'
  unfold valueSumSmall at hval
  have hy := Rat.cast_lt (K:=ℝ) |>.mpr hval
  push_cast at hy
  apply (ne_of_lt (critical_value_diameter_of_critical_radius F n (by omega) hd _ hb w.r hr' hloc ?_)) hD
  simpa only [Nat.cast_succ] using hy
end EHP.Certificates.AveragedInterpolationRow
end
end
