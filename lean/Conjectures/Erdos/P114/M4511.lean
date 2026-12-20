import Conjectures.Erdos.P114.M0013
import Conjectures.Erdos.P114.M0687
import Conjectures.Erdos.P114.M4493
import Conjectures.Erdos.P114.M4508
import Conjectures.Erdos.P114.M0098
import Conjectures.Erdos.P114.M0493
open Polynomial Complex Finset Set Metric MeasureTheory
namespace EHP
noncomputable section
private theorem interpolation_root_recurrence (m : ℕ) (A : ℝ) (j : ℕ) (hj : 2≤j) :
    let S := 1000*A/433
    let D := (S+A)/((m:ℝ)-1)
    let P (t : ℕ) := if t=1 then 0 else A^t+(S-A)*D^(t-1)
    min ((m.choose j:ℝ)*(S/(m:ℝ))^j)
      ((∑ l∈range j, interpolationRootCoefficient m A l*P (j-l))/(j:ℝ)) ≤
        interpolationRootCoefficient m A j := by
  dsimp only
  by_cases h : j<4
  · interval_cases j
    all_goals
      apply (min_le_right _ _).trans_eq
      norm_num [sum_range_succ,interpolationRootCoefficient]
  · obtain ⟨b,hb⟩ : ∃ b, j=b+4 := ⟨j-4,by omega⟩
    subst j
    simpa only [interpolationRootCoefficient,←Nat.choose_eq_fast_choose] using
      (min_le_left ((m.choose (b+4):ℝ)*(1000*A/433/(m:ℝ))^(b+4)) _)
theorem normalized_line_deficit_of_interpolation_bounds
    (n k : ℕ) (hn : 28≤n) (hk : 7≤k) (hkn : k+5≤n)
    (A s H γ r v : ℝ) (hA : 0<A) (hH : 0<H) (hHs : H≤s)
    (hγ : 0<γ) (hγ₁ : γ<1) (hr : 0<r) (hv : 0≤v)
    (hcap : (4/5:ℝ)≤(2*(913/1000:ℝ)-(17/10:ℝ)*(n-k:ℕ)/(k:ℝ)^2)*A)
    (U : ℕ → ℝ) :
    let m := n-k
    let S := 1000*A/433
    let D := (S+A)/((m:ℝ)-1)
    let c := (2*S+4/5)/(157/50)
    let K := interpolationSliceBound n k A s H v
    let J := interpolationCoefficientBound n k A U
    0<(m:ℝ)*max (1/2:ℝ) (1-2*H/((157/50)*s))-k-1-S/s-c/((1-γ)*H) →
    s^2+H^2+(A^2+(S-A)*D)/(m:ℝ)≤v^2 →
    (∀ j, j+1<k → K (j+1)+2*K j/(γ*H*(j+1:ℕ))+2*higherCoefficientTail k (j+1) H U≤U (j+1)) →
    (∑ j∈range (n-1), (j+1:ℕ)*J (j+1)*r^j)<(n:ℝ)*r^(n-1) →
    (∑ j∈range (n-1), (1-((j+1:ℕ):ℝ)/(n:ℝ))*J (j+1)*r^(j+1))<1 →
    ∀ F : ℂ[X], F.Monic → F.natDegree=n → IsCentered F → diam (criticalValues F)=2 →
      4/5<lineDeficit F := by
  dsimp only
  intro hcount hrad hrec hdom hval F hF hdeg hc hdiam
  by_contra! hδ
  let G := monicIteratedDerivative F k
  let m := n-k
  let S := 1000*A/433
  let D := (S+A)/((m:ℝ)-1)
  let c := (2*S+4/5)/(157/50)
  have hs := hH.trans_le hHs
  have hm : 5≤m := by dsimp only [m]; omega
  have hm₀ : (0:ℝ)<m := by exact_mod_cast (by omega : 0<m)
  have hgm : G.natDegree=m := (monicIteratedDerivative_natDegree F hF k (by omega)).trans (by rw [hdeg])
  have hS₀ : 0<S := by dsimp [S]; positivity
  have hc₀ : 0<c := by dsimp [c]; positivity
  obtain ⟨ξ,hξ⟩ := exists_root_enumeration G
  have he := finite_enclosed_root_energy F hF hc n k hdeg hn hk hkn ξ hξ A hA hcap hδ
  let g := interpolationRootCoefficient m A
  obtain ⟨hcent,hS,h₂,hg⟩ := finite_enclosed_high_coefficients F hF hc n k hdeg hkn ξ hξ A hA he g
    (by simp [g,interpolationRootCoefficient]) (by simp [g,interpolationRootCoefficient])
    (fun j hj _ => interpolation_root_recurrence m A j hj)
  have hg' (i : ℕ) (hi : i≤G.natDegree) : ‖G.coeff (G.natDegree-i)‖≤g i := by
    rw [hgm] at hi ⊢
    exact (hg i hi).1
  have hdisk (z : ℂ) (hz : ‖z‖≤Real.sqrt (s^2+H^2)) : ‖G.eval z‖≤v^m := by
    have h := finite_monic_root_disk_growth G (monicIteratedDerivative_monic F hF k (by omega))
      (by omega) ξ hξ hcent _ S (A^2+(S-A)*D) (Real.sqrt_nonneg _) hS h₂ g hg' z hz
    rw [hgm,Real.sq_sqrt (by positivity : 0≤s^2+H^2)] at h
    exact ((h.trans (min_le_right _ _)).trans (min_le_right _ _)).trans
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) ((Real.sqrt_le_iff).mpr ⟨hv,hrad⟩) m)
  have hcost : 2*S+4/5≤Real.pi*c := by
    have hh : c*(157/50)=2*S+4/5 := by dsimp only [c]; ring
    linarith only [hh,mul_le_mul_of_nonneg_left Real.pi_gt_d2.le hc₀.le]
  obtain ⟨θ,E,hsub,hvol,hcounts⟩ := finite_parallel_interpolation_counts F hF (by omega) k 1
    (by omega) ξ hξ s H γ S (4/5) c hs hH hγ.le hγ₁ hc₀ hS hδ hcost (by
      rw [hdeg]; norm_num only [Nat.cast_one,sub_self]
      exact hcount.trans_le (by
        have h := mul_le_mul_of_nonneg_left (finite_slice_angle_lower s H hH hHs) hm₀.le
        dsimp only [m,S,c] at h ⊢
        linarith only [h]))
  let T (i : ℕ) := (n.choose i:ℝ)*(S/(m:ℝ))^i
  have hT (i : ℕ) (hi : i≤F.natDegree-k) : ‖(polynomialHighPart F k).coeff (F.natDegree-i)‖≤T i := by
    rw [polynomialHighPart_coeff _ _ _ (by omega),ite_eq_left (by omega)]
    apply (high_coefficient_root_bound F hF k (by omega) ξ hξ i hi).trans
    rw [hdeg]
    dsimp only [T,m]
    gcongr
  let K := interpolationSliceBound n k A s H v
  have hlow := finite_low_coefficients_from_many_slices F k 1 (by omega) (by omega)
    θ s H (γ*H) (v^m) hs.le (mul_pos hγ hH) (pow_nonneg hv _) hdisk T K U hT E hsub hvol
    hcounts (by
      intro j hj
      let b := k-(j+1)
      refine ⟨1,List.replicate b 1,?_,?_,?_⟩
      · simp [b]; omega
      · exact ⟨by omega,by omega,admissible_unit_interpolation_blocks _ _⟩
      · simp only [List.sum_replicate,nsmul_eq_mul,mul_one,List.map_replicate,Nat.factorial_one,
          List.prod_replicate,one_pow,Nat.cast_one,pow_one,div_one,hdeg]
        have hh := finite_slice_binomial_sum n m j (by dsimp only [m]; omega)
          (S/(m:ℝ)) H (div_nonneg hS₀.le hm₀.le) hH.le
        change _ ≤ interpolationSliceBound n k A s H v j
        dsimp only [T,K,interpolationSliceBound,b,m,S] at hh ⊢
        rw [←Nat.choose_eq_fast_choose]
        apply add_le_add _ hh
        simp only [Nat.cast_id]
        exact le_of_eq (by ring)
    ) hrec
  apply (ne_of_lt (critical_value_diameter_of_coefficient_sums F n (by omega) hF hdeg
    (interpolationCoefficientBound n k A U) ?_ r hr hdom hval)) hdiam
  intro j hj hjn
  by_cases hjk : j<k
  · have h := hlow j hj hjk
    simpa only [interpolationCoefficientBound,ite_eq_left hjk,coeff_sub,
      polynomialHighPart_coeff F k j (by omega),ite_eq_right (by omega : ¬ k≤j),sub_zero] using h
  · have hj' : n-(n-j)=j := by omega
    have h := (hg (n-j) (by omega)).2
    rw [hj',polynomialHighPart_coeff _ _ _ (by omega),ite_eq_left (by omega)] at h
    simpa only [interpolationCoefficientBound,ite_eq_right hjk,←Nat.choose_eq_fast_choose] using h
end
end EHP
