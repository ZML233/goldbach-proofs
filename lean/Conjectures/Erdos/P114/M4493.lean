import Conjectures.Erdos.P114.M4483
import Conjectures.Erdos.P114.M4386
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
section
noncomputable section
open Complex Polynomial Set MeasureTheory
namespace EHP
theorem segmentPhaseDrop_lower {m : ℕ} (ξ : Fin m → ℂ) (θ h s : ℝ)
    (hs : 0<s) (hh : 0<h) (hex : ∀ i, normalProjection θ (ξ i)≠h) :
    (m:ℝ)*(2/Real.pi)*Real.arctan (s/h) - (∑ i, ‖ξ i‖)/s -
      2*(rootsAboveHeight ξ θ h:ℝ) ≤ segmentPhaseDrop ξ (exp ((θ:ℂ)*I)) h s := by
  classical
  let u := exp ((θ:ℂ)*I)
  let ζ (i : Fin m) := u⁻¹*ξ i
  have him (i) : (ζ i).im=normalProjection θ (ξ i) := by
    simp only [ζ,u,normalProjection,neg_mul,Complex.exp_neg]
  have hn (i) : ‖ζ i‖=‖ξ i‖ := by simp [ζ,u]
  have hsum := Finset.sum_le_sum (fun i (_ : i∈Finset.univ) =>
    horizontalRootArgument_loss (ζ i) s h hs hh (by rw [him]; exact hex i))
  have hind : (∑ i, if h<(ζ i).im then 2*Real.pi else 0)=
      2*Real.pi*(rootsAboveHeight ξ θ h:ℝ) := by
    simp only [him,rootsAboveHeight,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    ring
  have hnorm : (∑ i, Real.pi*‖ζ i‖/s)=Real.pi*(∑ i, ‖ξ i‖)/s := by
    simp only [hn,div_eq_mul_inv,←Finset.sum_mul,←Finset.mul_sum]
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    hnorm,hind] at hsum
  apply (le_div_iff₀ Real.pi_pos).mpr
  change _≤∑ i, (horizontalRootArgument (ζ i) h (-s)-horizontalRootArgument (ζ i) h s)
  rw [Finset.sum_sub_distrib]
  convert hsum using 1
  field_simp [Real.pi_ne_zero,hs.ne']
theorem finite_parallel_interpolation_counts (F : ℂ[X]) (hF : F.Monic) (hn : 0<F.natDegree)
    (k M : ℕ) (hk : k≤F.natDegree) (ξ : Fin (monicIteratedDerivative F k).natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=(monicIteratedDerivative F k).roots)
    (s H γ S L c : ℝ) (hs : 0<s) (hH : 0<H) (hγ : 0≤γ) (hγ₁ : γ<1) (hc : 0<c)
    (hS : (∑ i, ‖ξ i‖)≤S) (hL : lineDeficit F≤L) (hbudget : 2*S+L≤Real.pi*c)
    (hcount : (M:ℝ)-1 < ((F.natDegree-k:ℕ):ℝ)*(2/Real.pi)*Real.arctan (s/H)-
      k-1-S/s-c/((1-γ)*H)) :
    ∃ θ : ℝ, ∃ E : Set ℝ, E⊆Ioo 0 H ∧ ENNReal.ofReal (γ*H)≤volume E ∧
      ∀ h∈E, ∀ j<k, M+j≤realRootCountIn
        (derivative^[j] (realSlice F (exp ((θ:ℂ)*I)) h)) (Icc (-s) s) := by
  classical
  have hb : 2*(2*(∑ i, ‖ξ i‖)+lineDeficit F)≤2*Real.pi*c := by linarith only [hS,hL,hbudget]
  obtain ⟨θ,_,hdir,E,_,hsub,hvol,hgood⟩ :=
    exists_parallel_slices_cost_le F hF hn ξ H γ c hH hγ hγ₁ hc hb
  refine ⟨θ,E,hsub,hvol,?_⟩
  intro h hh j hj
  let u := exp ((θ:ℂ)*I)
  obtain ⟨hex,hcost⟩ := hgood h hh
  have h₀ := (hsub hh).1
  have hH' := (hsub hh).2
  have hangle := Real.arctan_mono (div_le_div_of_nonneg_left hs.le h₀ hH'.le)
  have hscaled := mul_le_mul_of_nonneg_left hangle
    (show 0≤((F.natDegree-k:ℕ):ℝ)*(2/Real.pi) by positivity)
  have hphase := segmentPhaseDrop_lower ξ θ h s hs h₀ hex
  have hdegree : ((monicIteratedDerivative F k).natDegree:ℝ)=((F.natDegree-k:ℕ):ℝ) := by
    exact_mod_cast monicIteratedDerivative_natDegree F hF k hk
  rw [hdegree] at hphase
  have hupper := ENNReal.toReal_le_of_le_ofReal
    (div_nonneg hc.le (mul_nonneg (sub_nonneg.mpr hγ₁.le) hH.le)) hcost
  rw [parallelSliceCost_toReal F hF ξ θ h hdir] at hupper
  have hroots := finite_slice_counts_from_phase F hF k hk ξ hξ u (Complex.norm_exp_ofReal_mul_I θ)
    h s hs hdir (fun i => by simpa [u,normalProjection,neg_mul,Complex.exp_neg] using hex i) j hj.le
  have hSS := div_le_div_of_nonneg_right hS hs.le
  have hnat : ((M+j:ℕ):ℝ)<(realRootCountIn (derivative^[j] (realSlice F u h)) (Icc (-s) s):ℝ)+1 := by
    push_cast
    dsimp only [u] at hroots ⊢
    linarith only [hcount,hscaled,hphase,hupper,hroots,hSS]
  exact Nat.lt_succ_iff.mp (by exact_mod_cast hnat)
end EHP
end
end
section
noncomputable section
open Finset
namespace EHP
theorem finite_slice_angle_lower (s H : ℝ) (hH : 0<H) (hHs : H≤s) :
    max (1/2:ℝ) (1-2*H/((157/50)*s)) ≤ (2/Real.pi)*Real.arctan (s/H) := by
  have hs : 0<s := hH.trans_le hHs
  have hp : (157/50:ℝ)<Real.pi := by linarith only [Real.pi_gt_d2]
  have h₁ := Real.arctan_mono ((one_le_div hH).mpr hHs)
  rw [Real.arctan_one] at h₁
  have h₂ := Real.arctan_le_self (div_nonneg hH.le hs.le)
  have hi := Real.arctan_inv_of_pos (div_pos hH hs)
  rw [inv_div] at hi
  apply max_le
  · calc
      (1/2:ℝ) = (2/Real.pi)*(Real.pi/4) := by field_simp; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left h₁ (by positivity)
  · have ha : Real.pi/2-H/s≤Real.arctan (s/H) := by linarith only [hi,h₂]
    have hq := div_le_div_of_nonneg_left (show 0≤2*H/s by positivity)
      (by norm_num : (0:ℝ)<157/50) hp.le
    calc
      _ ≤ 1-(2*H/s)/Real.pi := by
        rw [show 2*H/((157/50)*s)=(2*H/s)/(157/50) by ring]
        linarith only [hq]
      _ = (2/Real.pi)*(Real.pi/2-H/s) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left ha (by positivity)
theorem finite_slice_binomial_sum (n m j : ℕ) (hm : m+j≤n) (u H : ℝ) (hu : 0≤u) (hH : 0≤H) :
    (∑ i∈range (m+1), (n.choose i:ℝ)*u^i*((n-i).choose j:ℝ)*H^(n-i-j)) ≤
      (n.choose j:ℝ)*(H+u)^(n-j) := by
  have he (i : ℕ) (hi : i≤n-j) :
      (n.choose i:ℝ)*((n-i).choose j:ℝ)=(n.choose j:ℝ)*((n-j).choose i:ℝ) := by
    have hj : j≤n-i := by omega
    have h := Nat.choose_mul (n:=n) (k:=n-i) (s:=j) hj
    rw [Nat.choose_symm (by omega : i≤n),show n-i-j=n-j-i by omega,
      Nat.choose_symm hi] at h
    exact_mod_cast h
  calc
    _ ≤ ∑ i∈range (n-j+1), (n.choose i:ℝ)*u^i*((n-i).choose j:ℝ)*H^(n-i-j) := by
      apply sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
      intros
      positivity
    _ = _ := by
      rw [add_comm H,add_pow,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hi' : i≤n-j := by have := mem_range.mp hi; omega
      have hpow : n-i-j=n-j-i := by omega
      rw [hpow]
      linear_combination u^i*H^(n-j-i)*(he i hi')
theorem admissible_unit_interpolation_blocks (j b : ℕ) :
    admissibleInterpolationBlocks 1 j (List.replicate b 1) := by
  induction b generalizing j with
  | zero => trivial
  | succ b ih =>
    rw [List.replicate_succ]
    exact ⟨by omega,by omega,ih _⟩
end EHP
end
end
