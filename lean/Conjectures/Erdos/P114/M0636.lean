import Conjectures.Erdos.P114.M0516
import Conjectures.Erdos.P114.M0464
import Conjectures.Erdos.P114.M0028
import Conjectures.Erdos.P114.M0630
section
noncomputable section
open Complex Set MeasureTheory
open scoped Topology BigOperators ComplexConjugate
namespace EHP
theorem inversePairTerm_integrable (a : ℕ → ℂ) (x θ R : ℝ) (jk : ℕ × ℕ)
    (hR : 0 < R) (hv : 0 < ((jk.1 : ℝ)+(jk.2 : ℝ)-1)*x) :
    IntegrableOn (fun r => inversePairTerm a x r θ jk) (Ioi R) := by
  let C : ℂ := a jk.1*conj (a jk.2)*
    Complex.exp (((-((jk.1 : ℝ)-(jk.2 : ℝ))*x*θ : ℝ) : ℂ)*I)
  have he : (fun r => inversePairTerm a x r θ jk) =
      fun r => C*((r^(-1-((jk.1 : ℝ)+(jk.2 : ℝ)-1)*x) : ℝ) : ℂ) := by
    funext r
    exact inversePairTerm_factor a x θ r jk
  rw [he]
  exact ((integrableOn_Ioi_rpow_of_lt (by linarith) hR).ofReal).const_mul C
theorem curvedTailPairChange_low_diagonal (n : ℕ) (a : ℕ → ℂ) (x τ R : ℝ)
    (hx : 0 < x) (hτ : 0 < τ) (hR : 0 < R) (j : ℕ)
    (hv1 : ((2 : ℝ)*j-1)*x ≤ 1) : curvedTailPairChange n a x τ R (j,j) ≤ 0 := by
  by_cases hj : j = 0
  · subst j
    rw [curvedTailPairChange_zero]
  have hj0 : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  have hv : 0 < ((2 : ℝ)*j-1)*x := mul_pos (by linarith) hx
  have hp := diagonal_pair_change_nonpos n a x τ 0 1 R j hτ hR hv hv1
  have hm := diagonal_pair_change_nonpos n a x τ Real.pi (-1) R j hτ hR hv hv1
  unfold curvedTailPairChange
  simp only [relativeCurvedPairTerm, straightPairTerm,
    show (j,j) ≠ (0,0) by simp [hj], ite_false, ite_true, Complex.add_re]
  exact add_nonpos hp hm
theorem integral_four_re {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f₁ f₂ f₃ f₄ : α → ℂ) (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ)
    (h₃ : Integrable f₃ μ) (h₄ : Integrable f₄ μ) :
    (∫ r, (f₁ r+f₂ r+(f₃ r+f₄ r)).re ∂μ) =
      ((∫ r, f₁ r ∂μ)+(∫ r, f₂ r ∂μ)+((∫ r, f₃ r ∂μ)+(∫ r, f₄ r ∂μ))).re := by
  have hh : (∫ r, (f₁ r+f₂ r+(f₃ r+f₄ r)).re ∂μ) =
      (∫ r, f₁ r+f₂ r+(f₃ r+f₄ r) ∂μ).re :=
    Complex.reCLM.integral_comp_comm ((h₁.add h₂).add (h₃.add h₄))
  have hsplit := integral_add (h₁.add h₂) (h₃.add h₄)
  simp only [Pi.add_apply] at hsplit
  rw [hsplit, integral_add h₁ h₂, integral_add h₃ h₄] at hh
  exact hh
theorem curvedTailPairChange_first_pair_sum (n : ℕ) (a : ℕ → ℂ) (x τ R : ℝ)
    (hn : 2 ≤ n) (ha0 : a 0 = 1) (hnx : (n : ℝ)*x = 1)
    (hx : 0 < x) (hx1 : x < 1) (hτ : 0 < τ) (hR : 0 < R) :
    curvedTailPairChange n a x τ R (n,0)+curvedTailPairChange n a x τ R (0,n) =
      ∫ r in Ioo (curvedRayStart τ R) (1/τ), firstCurvedPairContribution n a x τ r := by
  let s := curvedRayStart τ R
  have hs := curvedRayStart_mem τ R hτ hR
  have hc (θ ε : ℝ) (jk : ℕ × ℕ) :=
    curvedPairTerm_integrable n a x τ θ ε s hx hτ hs.1 hs.2 jk
  have hv : 0 < ((n : ℝ)-1)*x := by nlinarith only [hnx, hx1]
  have hi (θ : ℝ) (jk : ℕ × ℕ) (hh : jk = (n,0) ∨ jk = (0,n)) :
      IntegrableOn (fun r => inversePairTerm a x r θ jk) (Ioi R) := by
    apply inversePairTerm_integrable a x θ R jk hR
    rcases hh with rfl | rfl <;> simpa using hv
  have hcurved := integral_four_re (volume.restrict (Ioo s (1/τ)))
    (curvedPairTerm n a x τ 0 1 (n,0)) (curvedPairTerm n a x τ 0 1 (0,n))
    (curvedPairTerm n a x τ Real.pi (-1) (n,0)) (curvedPairTerm n a x τ Real.pi (-1) (0,n))
    (hc 0 1 (n,0)) (hc 0 1 (0,n)) (hc Real.pi (-1) (n,0)) (hc Real.pi (-1) (0,n))
  have hstraight := integral_four_re (volume.restrict (Ioi R))
    (fun r => inversePairTerm a x r 0 (n,0)) (fun r => inversePairTerm a x r 0 (0,n))
    (fun r => inversePairTerm a x r Real.pi (n,0)) (fun r => inversePairTerm a x r Real.pi (0,n))
    (hi 0 (n,0) (Or.inl rfl)) (hi 0 (0,n) (Or.inr rfl))
    (hi Real.pi (n,0) (Or.inl rfl)) (hi Real.pi (0,n) (Or.inr rfl))
  simp_rw [first_inverse_pairs_straight_cancel n a x _ ha0 hnx] at hstraight
  rw [integral_zero] at hstraight
  unfold curvedTailPairChange
  have hn0 : n ≠ 0 := by omega
  simp only [relativeCurvedPairTerm, straightPairTerm, Prod.mk.injEq, hn0,
    false_and, and_false, ite_false, ZMod.natCast_self, Nat.cast_zero, ite_true,
    intervalIntegral.integral_of_le hs.2.le, integral_Ioc_eq_integral_Ioo,
    Complex.add_re, Complex.sub_re]
  change (∫ r in Ioo s (1/τ), curvedPairTerm n a x τ 0 1 (n,0) r).re -
      (∫ r in Ioi R, inversePairTerm a x r 0 (n,0)).re +
      ((∫ r in Ioo s (1/τ), curvedPairTerm n a x τ Real.pi (-1) (n,0) r).re -
        (∫ r in Ioi R, inversePairTerm a x r Real.pi (n,0)).re) +
    ((∫ r in Ioo s (1/τ), curvedPairTerm n a x τ 0 1 (0,n) r).re -
      (∫ r in Ioi R, inversePairTerm a x r 0 (0,n)).re +
      ((∫ r in Ioo s (1/τ), curvedPairTerm n a x τ Real.pi (-1) (0,n) r).re -
        (∫ r in Ioi R, inversePairTerm a x r Real.pi (0,n)).re)) = _
  change (∫ r in Ioo s (1/τ), firstCurvedPairContribution n a x τ r) = _ at hcurved
  simp only [Complex.add_re] at hcurved hstraight
  linarith only [hcurved, hstraight]
theorem curvedTailPairChange_first_pair_bound (n : ℕ) (a : ℕ → ℂ) (x τ R : ℝ)
    (hn : 2 ≤ n) (ha0 : a 0 = 1) (hnx : (n : ℝ)*x = 1)
    (hx : 0 < x) (hx1 : x < 1) (hτ : 0 < τ) (hR : 0 < R) :
    curvedTailPairChange n a x τ R (n,0)+curvedTailPairChange n a x τ R (0,n) ≤
      2*max 0 (a n).im*realBetaIntegral (x/2) (1/2)*τ^(1-x) := by
  rw [curvedTailPairChange_first_pair_sum n a x τ R hn ha0 hnx hx hx1 hτ hR]
  have hs := curvedRayStart_mem τ R hτ hR
  exact (first_curved_pair_integral_bound n a x τ (curvedRayStart τ R)
    ha0 hnx hx hτ hs.1 hs.2).2
end EHP
end
end
section
noncomputable section
open scoped BigOperators
namespace EHP
theorem highPairKernel_zero_row_support (n k : ℕ) (x s : ℝ)
    (hx : 0 < x) (hnx : (n : ℝ)*x = 1)
    (h : highPairKernel n x s 0 k ≠ 0) : ∃ q : ℕ, k = n*(q+2) := by
  unfold highPairKernel at h
  split_ifs at h with hc
  · have hdiv : n ∣ k := (ZMod.natCast_eq_zero_iff k n).mp (by simpa using hc.1.symm)
    obtain ⟨q, rfl⟩ := hdiv
    have he : ((0 : ℝ)+(n*q : ℕ)-1)*x = (q : ℝ)-x := by
      push_cast
      linear_combination (q : ℝ)*hnx
    simp only [Nat.cast_zero] at hc
    rw [he] at hc
    have hqR : (1 : ℝ) < q := by linarith [hc.2]
    have hq : 2 ≤ q := by exact_mod_cast hqR
    exact ⟨q-2, by rw [Nat.sub_add_cancel hq]⟩
  · exact (h rfl).elim
theorem highPairKernel_zero_row_multiple (n q : ℕ) (x s : ℝ)
    (hx : x < 1) (hnx : (n : ℝ)*x = 1) :
    highPairKernel n x s 0 (n*(q+2)) = curvedLinearWeight x s q := by
  have hnxq : (n*(q+2) : ℕ)*x = (q : ℝ)+2 := by
    push_cast
    linear_combination ((q : ℝ)+2)*hnx
  have he : ((0 : ℝ)+(n*(q+2) : ℕ)-1)*x = (q : ℝ)+2-x := by
    nlinarith only [hnxq]
  have hm : |((0 : ℝ)-(n*(q+2) : ℕ))*x| = (q : ℝ)+2 := by
    rw [zero_sub, neg_mul, abs_neg, hnxq, abs_of_nonneg (by positivity)]
  have hp : -((0 : ℝ)+(n*(q+2) : ℕ))*x = -((q : ℝ)+2) := by
    nlinarith only [hnxq]
  have hc : ((0 : ℕ) : ZMod n) = ((n*(q+2) : ℕ) : ZMod n) := by simp
  have hv : 1 < ((0 : ℝ)+(n*(q+2) : ℕ)-1)*x := by
    rw [he]
    have hq := Nat.cast_nonneg (α := ℝ) q
    linarith
  unfold highPairKernel
  simp only [Nat.cast_zero] at hc ⊢
  rw [ite_eq_left ⟨hc, hv⟩, he, hm, hp]
  rfl
theorem high_pair_zero_row_sum (n : ℕ) (hn : 0 < n) (x s : ℝ) (a : ℕ → ℂ)
    (ha0 : a 0 = 1) (hx : 0 < x) (hx1 : x < 1) (hnx : (n : ℝ)*x = 1)
    (hw : Summable (fun q => ‖a (n*(q+2))‖*curvedLinearWeight x s q)) :
    Summable (fun k => highPairKernel n x s 0 k*‖a 0‖*‖a k‖) ∧
      (∑' k, highPairKernel n x s 0 k*‖a 0‖*‖a k‖) =
        ∑' q, ‖a (n*(q+2))‖*curvedLinearWeight x s q := by
  let f : ℕ → ℕ := fun q => n*(q+2)
  let w : ℕ → ℝ := fun k => highPairKernel n x s 0 k*‖a 0‖*‖a k‖
  have hf : Function.Injective f := by
    intro q r h
    have hh : q+2 = r+2 := mul_left_cancel₀ hn.ne' h
    omega
  have hzero (k : ℕ) (hk : k ∉ Set.range f) : w k = 0 := by
    have hK : highPairKernel n x s 0 k = 0 := by
      by_contra hK
      obtain ⟨q, hq⟩ := highPairKernel_zero_row_support n k x s hx hnx hK
      exact hk ⟨q, hq.symm⟩
    simp only [w, hK, zero_mul]
  have he (q : ℕ) : w (f q) = ‖a (n*(q+2))‖*curvedLinearWeight x s q := by
    simp only [w, f, highPairKernel_zero_row_multiple n q x s hx1 hnx,
      ha0, norm_one, mul_one, mul_comm]
  have hh : HasSum (w ∘ f) (∑' q, ‖a (n*(q+2))‖*curvedLinearWeight x s q) := by
    change HasSum (fun q => w (f q)) _
    simpa only [he] using hw.hasSum
  have hs : HasSum w (∑' q, ‖a (n*(q+2))‖*curvedLinearWeight x s q) :=
    (hf.hasSum_iff hzero).mp hh
  exact ⟨hs.summable, hs.tsum_eq⟩
end EHP
end
end
section
noncomputable section
open scoped BigOperators
namespace EHP
theorem nonnegative_matrix_decomposition (w : ℕ → ℕ → ℝ)
    (hw : ∀ j k, 0 ≤ w j k) (hsym : ∀ j k, w j k = w k j)
    (h00 : w 0 0 = 0) (h1 : ∀ k, w 1 k = 0)
    (hr : Summable (w 0))
    (ht : Summable (fun jk : ℕ × ℕ => w (jk.1+2) (jk.2+2))) :
    Summable (fun jk : ℕ × ℕ => w jk.1 jk.2) ∧
      (∑' jk : ℕ × ℕ, w jk.1 jk.2) =
        2*(∑' k, w 0 k)+(∑' jk : ℕ × ℕ, w (jk.1+2) (jk.2+2)) := by
  obtain ⟨htrow, htouter⟩ := (summable_prod_of_nonneg (fun jk : ℕ × ℕ => hw _ _)).mp ht
  have h01 : w 0 1 = 0 := by rw [hsym, h1]
  have hrall (j : ℕ) : Summable (w j) := by
    rcases j with _ | (_ | j)
    · exact hr
    · change Summable (fun k => w 1 k)
      simpa only [h1] using (summable_zero : Summable (fun _ : ℕ => (0 : ℝ)))
    · apply (summable_nat_add_iff 2).mp
      exact htrow j
  have hsplit (j : ℕ) : (∑' k, w (j+2) k) = w (j+2) 0+∑' k, w (j+2) (k+2) := by
    have hh := (hrall (j+2)).sum_add_tsum_nat_add 2
    have hj1 : w (j+2) 1 = 0 := by rw [hsym, h1]
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      hj1, add_zero] using hh.symm
  have hcol : Summable (fun j => w (j+2) 0) := by
    simpa only [hsym _ 0] using (summable_nat_add_iff 2).mpr hr
  have houter : Summable (fun j => ∑' k, w j k) := by
    apply (summable_nat_add_iff 2).mp
    simpa only [hsplit] using hcol.add htouter
  have hsum : Summable (fun jk : ℕ × ℕ => w jk.1 jk.2) :=
    (summable_prod_of_nonneg (fun jk : ℕ × ℕ => hw _ _)).mpr ⟨hrall, houter⟩
  have hcolsum : (∑' j, w (j+2) 0) = ∑' j, w 0 j := by
    have hh := hr.sum_add_tsum_nat_add 2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, h00, h01, add_zero, zero_add] at hh
    simpa only [hsym _ 0] using hh
  have ho := houter.sum_add_tsum_nat_add 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, h1, tsum_zero,
    zero_add, add_zero, hsplit] at ho
  rw [hcol.tsum_add htouter, hcolsum] at ho
  refine ⟨hsum, ?_⟩
  rw [hsum.tsum_prod, ht.tsum_prod]
  linarith only [ho]
end EHP
end
end
section
noncomputable section
open scoped BigOperators
namespace EHP
theorem high_pair_total_bound (n : ℕ) (hn : 0 < n) (x s T H A : ℝ) (a : ℕ → ℂ)
    (hx : 0 < x) (hx1 : x < 1) (hnx : (n : ℝ)*x = 1) (hs : 0 ≤ s)
    (hT0 : 0 ≤ T) (hH : 0 ≤ H) (hA : 0 ≤ A)
    (ha0 : a 0 = 1) (ha1 : a 1 = 0)
    (hrow : ∀ j, Summable (fun k => highPairKernel n x s (j+2) (k+2)))
    (hT : ∀ j, (∑' k, highPairKernel n x s (j+2) (k+2)) ≤ T)
    (ha : Summable (fun j => ‖a (j+2)‖^2))
    (haH : (∑' j, ‖a (j+2)‖^2) ≤ H^2)
    (hw : Summable (fun q => (curvedLinearWeight x s q)^2))
    (hwA : (∑' q, (curvedLinearWeight x s q)^2) ≤ A^2) :
    Summable (fun jk : ℕ × ℕ => highPairKernel n x s jk.1 jk.2*‖a jk.1‖*‖a jk.2‖) ∧
      (∑' jk : ℕ × ℕ, highPairKernel n x s jk.1 jk.2*‖a jk.1‖*‖a jk.2‖) ≤
        T*H^2+2*H*A := by
  let w : ℕ → ℕ → ℝ := fun j k => highPairKernel n x s j k*‖a j‖*‖a k‖
  obtain ⟨hlin, hlinB⟩ := high_pair_linear_bound n hn x s H A a hx1 hs hH hA ha haH hw hwA
  obtain ⟨hr, hrB⟩ := high_pair_zero_row_sum n hn x s a ha0 hx hx1 hnx hlin
  obtain ⟨ht, htB⟩ := high_pair_quadratic_bound n x s T H a hs hT0 hrow hT ha haH
  have hw0 (j k : ℕ) : 0 ≤ w j k := by
    exact mul_nonneg (mul_nonneg (highPairKernel_nonneg n x s hs j k) (norm_nonneg _)) (norm_nonneg _)
  have hsym (j k : ℕ) : w j k = w k j := by
    dsimp only [w]
    rw [highPairKernel_symm n x s j k]
    ring
  have h00 : w 0 0 = 0 := by
    have hh : ¬ (1 : ℝ) < ((0 : ℝ)+0-1)*x := by linarith
    simp only [w, highPairKernel, Nat.cast_zero, hh, and_false, ite_false, zero_mul]
  have h1 (k : ℕ) : w 1 k = 0 := by simp only [w, ha1, norm_zero, mul_zero, zero_mul]
  obtain ⟨hS, hSB⟩ := nonnegative_matrix_decomposition w hw0 hsym h00 h1 hr ht
  refine ⟨hS, ?_⟩
  change (∑' jk : ℕ × ℕ, w jk.1 jk.2) ≤ _
  rw [hSB]
  change 2*(∑' k, highPairKernel n x s 0 k*‖a 0‖*‖a k‖)+
    (∑' jk : ℕ × ℕ, highPairKernel n x s (jk.1+2) (jk.2+2)*‖a (jk.1+2)‖*‖a (jk.2+2)‖) ≤ _
  rw [hrB]
  linarith only [hlinB, htB]
end EHP
end
end
section
noncomputable section
open Complex Set MeasureTheory
open scoped Topology BigOperators
namespace EHP
theorem curvedTailPairChange_remainder_bound (n : ℕ) (hn : 2 ≤ n)
    (a : ℕ → ℂ) (x τ R : ℝ) (hx : 0 < x) (hnx : (n : ℝ)*x = 1)
    (hτ : 0 < τ) (hR : 0 < R) (hsmall : τ*R ≤ 1/2)
    (jk : ℕ × ℕ) (hleft : jk ≠ (n,0)) (hright : jk ≠ (0,n)) :
    curvedTailPairChange n a x τ R jk ≤
      2*τ*(curvedRayStart τ R)^(1+x)*
        (highPairKernel n x (curvedRayStart τ R) jk.1 jk.2*‖a jk.1‖*‖a jk.2‖) := by
  by_cases hc : (jk.1 : ZMod n) = (jk.2 : ZMod n)
  · by_cases hv : 1 < ((jk.1 : ℝ)+(jk.2 : ℝ)-1)*x
    · exact curvedTailPairChange_high_bound n a x τ R hx hτ hR hsmall jk hc hv
    · have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      have hxval : x = (n : ℝ)⁻¹ := by
        apply mul_left_cancel₀ hnR
        rw [hnx, mul_inv_cancel₀ hnR]
      have hs : jk.1+jk.2 ≤ n+1 :=
        (pair_exponent_le_one_iff n jk.1 jk.2 (by omega)).mp (by simpa only [← hxval] using not_lt.mp hv)
      rcases low_congruent_pair_classification n jk.1 jk.2 hn hc hs with he | he | he
      · have hjk : jk = (jk.1,jk.1) := Prod.ext rfl he.symm
        have hdiag := curvedTailPairChange_low_diagonal n a x τ R hx hτ hR jk.1
          (by have hh := not_lt.mp hv; rw [← he] at hh; nlinarith only [hh])
        have hvdiag : ¬ 1 < ((jk.1 : ℝ)+(jk.1 : ℝ)-1)*x := by
          simpa only [← he] using hv
        rw [hjk, highPairKernel, ite_eq_right (fun h => hvdiag h.2), zero_mul, zero_mul, mul_zero]
        exact hdiag
      · exact (hright (Prod.ext he.1 he.2)).elim
      · exact (hleft (Prod.ext he.1 he.2)).elim
  · rw [curvedTailPairChange_noncongruent n a x τ R jk hc]
    simp only [highPairKernel, hc, false_and, ite_false, zero_mul, mul_zero, le_refl]
theorem curved_tail_bound_from_pair_sum (n : ℕ) (hn : 2 ≤ n)
    (a : ℕ → ℂ) (x τ R T H A S : ℝ)
    (hx : 0 < x) (hx1 : x < 1) (hnx : (n : ℝ)*x = 1)
    (hτ : 0 < τ) (hR : 0 < R) (hsmall : τ*R ≤ 1/2)
    (hT0 : 0 ≤ T) (hH : 0 ≤ H) (hA : 0 ≤ A) (ha0 : a 0 = 1) (ha1 : a 1 = 0)
    (hrow : ∀ j, Summable (fun k => highPairKernel n x (curvedRayStart τ R) (j+2) (k+2)))
    (hT : ∀ j, (∑' k, highPairKernel n x (curvedRayStart τ R) (j+2) (k+2)) ≤ T)
    (ha : Summable (fun j => ‖a (j+2)‖^2))
    (haH : (∑' j, ‖a (j+2)‖^2) ≤ H^2)
    (hw : Summable (fun q => (curvedLinearWeight x (curvedRayStart τ R) q)^2))
    (hwA : (∑' q, (curvedLinearWeight x (curvedRayStart τ R) q)^2) ≤ A^2)
    (hS : HasSum (curvedTailPairChange n a x τ R) S) :
    S ≤ 2*max 0 (a n).im*realBetaIntegral (x/2) (1/2)*τ^(1-x) +
      2*τ*(curvedRayStart τ R)^(1+x)*(T*H^2+2*H*A) := by
  let B : ℕ × ℕ → ℝ := fun jk => highPairKernel n x (curvedRayStart τ R) jk.1 jk.2*
    ‖a jk.1‖*‖a jk.2‖
  let D : ℝ := 2*τ*(curvedRayStart τ R)^(1+x)
  have hs := (curvedRayStart_mem τ R hτ hR).1
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hB0 (jk : ℕ × ℕ) : 0 ≤ B jk := by
    exact mul_nonneg (mul_nonneg (highPairKernel_nonneg n x (curvedRayStart τ R) hs.le _ _)
      (norm_nonneg _)) (norm_nonneg _)
  obtain ⟨hB, hBT⟩ := high_pair_total_bound n (by omega) x (curvedRayStart τ R) T H A a
    hx hx1 hnx hs.le hT0 hH hA ha0 ha1 hrow hT ha haH hw hwA
  have hdistinct : (0,n) ≠ (n,0) := by simp [show n ≠ 0 by omega]
  have hrem := hasSum_ite_sub_hasSum (hasSum_ite_sub_hasSum hS (n,0)) (0,n)
  simp only [hdistinct, ite_false] at hrem
  have hpoint (jk : ℕ × ℕ) :
      (if jk = (0,n) then 0 else if jk = (n,0) then 0 else curvedTailPairChange n a x τ R jk) ≤
        D*B jk := by
    by_cases hr : jk = (0,n)
    · simp only [hr, ite_true]
      exact mul_nonneg hD (hB0 _)
    by_cases hl : jk = (n,0)
    · simp only [hl, ite_true, ite_self]
      exact mul_nonneg hD (hB0 _)
    simp only [hr, hl, ite_false]
    exact curvedTailPairChange_remainder_bound n hn a x τ R hx hnx hτ hR hsmall jk hl hr
  have hb := Summable.tsum_le_tsum hpoint hrem.summable (hB.mul_left D)
  rw [hrem.tsum_eq, tsum_mul_left] at hb
  have hbT := mul_le_mul_of_nonneg_left hBT hD
  have hfirst := curvedTailPairChange_first_pair_bound n a x τ R hn ha0 hnx hx hx1 hτ hR
  change S ≤ _+D*(T*H^2+2*H*A)
  linarith only [hb, hbT, hfirst]
end EHP
end
end
section
noncomputable section
open Polynomial Complex Metric Set MeasureTheory
open scoped Topology BigOperators
namespace EHP
theorem exterior_curved_tail_bound (p : ℂ[X]) (hp : p.Monic)
    (hn : 2 ≤ p.natDegree) [NeZero p.natDegree]
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (g H : ℂ → ℂ) (hg0 : g 0 = 1)
    (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (hH0 : H 0 = 1) (hH1 : deriv H 0 = 0)
    (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1))
    (hH : ∀ t ∈ ball (0 : ℂ) 1, H t^2 = exteriorJacobian g t)
    (τ R T E A : ℝ) (hτ : 0 < τ) (hR : 1 < R)
    (hs : 1 < curvedRayStart τ R) (hsmall : τ*R ≤ 1/2)
    (hT0 : 0 ≤ T) (hE : 0 ≤ E) (hA : 0 ≤ A)
    (henergy : mobiusUniversalBound p.natDegree/(2*Real.pi)-1 ≤ E^2)
    (hrow : ∀ j, Summable (fun k => highPairKernel p.natDegree
      (p.natDegree : ℝ)⁻¹ (curvedRayStart τ R) (j+2) (k+2)))
    (hT : ∀ j, (∑' k, highPairKernel p.natDegree
      (p.natDegree : ℝ)⁻¹ (curvedRayStart τ R) (j+2) (k+2)) ≤ T)
    (hw : Summable (fun q => (curvedLinearWeight
      (p.natDegree : ℝ)⁻¹ (curvedRayStart τ R) q)^2))
    (hwA : (∑' q, (curvedLinearWeight
      (p.natDegree : ℝ)⁻¹ (curvedRayStart τ R) q)^2) ≤ A^2) :
    curvedTailRelativeChange p τ R ≤
      2*max 0 (iteratedDeriv p.natDegree H 0/(p.natDegree.factorial : ℂ)).im*
        realBetaIntegral ((p.natDegree : ℝ)⁻¹/2) (1/2)*τ^(1-(p.natDegree : ℝ)⁻¹) +
      2*τ*(curvedRayStart τ R)^(1+(p.natDegree : ℝ)⁻¹)*(T*E^2+2*E*A) := by
  have hnR : 1 < (p.natDegree : ℝ) := by exact_mod_cast (show 1 < p.natDegree by omega)
  have hx : 0 < (p.natDegree : ℝ)⁻¹ := inv_pos.mpr (zero_lt_one.trans hnR)
  have hx1 : (p.natDegree : ℝ)⁻¹ < 1 := (inv_lt_one₀ (zero_lt_one.trans hnR)).mpr hnR
  have hnx : (p.natDegree : ℝ)*(p.natDegree : ℝ)⁻¹ = 1 :=
    mul_inv_cancel₀ (zero_lt_one.trans hnR).ne'
  let a : ℕ → ℂ := fun j => iteratedDeriv j H 0/(j.factorial : ℂ)
  have ha0 : a 0 = 1 := by simp [a, hH0]
  have ha1 : a 1 = 0 := by simp [a, iteratedDeriv_one, hH1]
  obtain ⟨hall, hsum⟩ := exterior_coefficient_square_sum_bound p hp hn hcv g H hg0 hga hg
    hH0 hH1 hHa hH
  have ha : Summable (fun j => ‖a (j+2)‖^2) :=
    (summable_nat_add_iff 2).mpr hall
  have hS := exterior_curved_tail_change_hasSum p hp hn hcv g H hg0 hga hg
    hHa hH0 hH τ R hτ hR hs
  exact curved_tail_bound_from_pair_sum p.natDegree hn a (p.natDegree : ℝ)⁻¹ τ R T E A
    (curvedTailRelativeChange p τ R) hx hx1 hnx hτ (zero_lt_one.trans hR) hsmall
    hT0 hE hA ha0 ha1 hrow hT ha (hsum.trans henergy) hw hwA hS
end EHP
end
end
