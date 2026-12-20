import Conjectures.Erdos.P114.M0464
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecificLimits.Normed
section
noncomputable section
namespace EHP
def curvedRowWeight (m : ℤ) : ℝ :=
  (1+(m.natAbs:ℝ))*(2/5:ℝ)^m.natAbs
theorem curvedRowWeight_hasSum : HasSum curvedRowWeight (41/9:ℝ) := by
  let f (k : ℕ) : ℝ := (1+(k:ℝ))*(2/5:ℝ)^k
  have h₀ := hasSum_geometric_of_lt_one (by norm_num : 0≤(2/5:ℝ)) (by norm_num : (2/5:ℝ)<1)
  have h₁ := hasSum_coe_mul_geometric_of_norm_lt_one (by norm_num : ‖(2/5:ℝ)‖<1)
  have hp : HasSum f (25/9:ℝ) := by
    convert h₀.add h₁ using 1
    · funext k
      dsimp [f]
      ring
    · norm_num
  have ht : HasSum (fun k : ℕ => f (k+1)) (16/9:ℝ) := by
    apply (hasSum_nat_add_iff 1).mpr
    convert hp using 1
    norm_num [f,Finset.sum_range_one]
  have ha : HasSum (fun k : ℕ => curvedRowWeight k) (25/9:ℝ) := by
    simpa only [curvedRowWeight,Int.natAbs_natCast] using hp
  have hb : HasSum (fun k : ℕ => curvedRowWeight (-(k+1:ℤ))) (16/9:ℝ) := by
    change HasSum (fun k : ℕ => curvedRowWeight (Int.negSucc k)) _
    exact ht
  convert HasSum.of_nat_of_neg_add_one ha hb using 1; norm_num
theorem curvedRayKernelBound_large (v m N : ℝ) (hN : 2≤N) (hv : 1<v)
    (hstep : N⁻¹≤v-1) (hm : 0≤m) :
    curvedRayKernelBound v m ≤ 2*N*(1+m) := by
  have hN₀ : 0<N := by linarith
  have hinv : N⁻¹≤1 := (inv_le_one₀ hN₀).mpr (by linarith)
  have hd : N⁻¹ ≤ min (v-1) 1 := le_min hstep hinv
  have hnm : 0 ≤ 1+Real.pi*m/2 := by positivity
  have he := div_le_div_of_nonneg_left hnm (inv_pos.mpr hN₀) hd
  rw [div_inv_eq_mul] at he
  have hpi := mul_le_mul_of_nonneg_right (show Real.pi ≤ 4 by linarith [Real.pi_lt_d4]) hm
  have hA : 1+Real.pi*m/2 ≤ 1+2*m := by linarith
  have hh := he.trans (mul_le_mul_of_nonneg_right hA hN₀.le)
  have hv' : 1/v ≤ 1 := (div_le_one (by linarith)).mpr hv.le
  unfold curvedRayKernelBound
  linarith only [hv',hh,hN]
theorem highPairKernel_le_row_weight (n j k : ℕ) (hn : 2≤n) (s : ℝ) (hs : 5/2≤s)
    (m : ℤ) (hm : (k:ℤ)-(j:ℤ) = m*(n:ℤ)) :
    highPairKernel n (n:ℝ)⁻¹ s j k ≤ 2*(n:ℝ)*curvedRowWeight m := by
  have hnR : (2:ℝ)≤n := by exact_mod_cast hn
  have hn₀ : 0<(n:ℝ) := by linarith
  have hs₀ : 0<s := by linarith
  have hmr : (k:ℝ)-(j:ℝ) = (m:ℝ)*(n:ℝ) := by exact_mod_cast hm
  have habs : |((j:ℝ)-(k:ℝ))*(n:ℝ)⁻¹| = (m.natAbs:ℝ) := by
    have hdiff : ((j:ℝ)-(k:ℝ))*(n:ℝ)⁻¹ = -(m:ℝ) := by
      rw [show (j:ℝ)-(k:ℝ) = -((k:ℝ)-(j:ℝ)) by ring,hmr]
      field_simp
    rw [hdiff,abs_neg,Nat.cast_natAbs,Int.cast_abs]
  have hweight : 0 ≤ curvedRowWeight m := by unfold curvedRowWeight; positivity
  unfold highPairKernel
  split_ifs with h
  · have hsum := (lt_div_iff₀ hn₀).mp (by simpa only [div_eq_mul_inv] using h.2)
    have hadd : n+1 < j+k := by
      exact_mod_cast (show (n:ℝ)+1<(j:ℝ)+k by linarith)
    have h₂ : (n:ℝ)+2 ≤ (j:ℝ)+k := by exact_mod_cast (show n+2≤j+k by omega)
    have hstep : (n:ℝ)⁻¹ ≤ ((j:ℝ)+k-1)*(n:ℝ)⁻¹-1 := by
      apply (mul_le_mul_iff_of_pos_right hn₀).mp
      field_simp
      linarith only [h₂]
    have hker := curvedRayKernelBound_large _ |((j:ℝ)-(k:ℝ))*(n:ℝ)⁻¹| _ hnR h.2 hstep (abs_nonneg _)
    have hab : (m.natAbs:ℝ) ≤ ((j:ℝ)+k)*(n:ℝ)⁻¹ := by
      rw [← habs,abs_mul, abs_of_pos (inv_pos.mpr hn₀)]
      apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr hn₀.le)
      exact abs_sub _ _ |>.trans_eq (by rw [abs_of_nonneg (Nat.cast_nonneg j),abs_of_nonneg (Nat.cast_nonneg k)])
    have hp : s^(-((j:ℝ)+k)*(n:ℝ)⁻¹) ≤ (2/5:ℝ)^m.natAbs := by
      calc
        _ ≤ s^(-(m.natAbs:ℝ)) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ = (s⁻¹)^m.natAbs := by rw [Real.rpow_neg hs₀.le, Real.rpow_natCast,inv_pow]
        _ ≤ _ := pow_le_pow_left₀ (inv_nonneg.mpr hs₀.le)
          (by rw [← one_div]; exact (div_le_iff₀ hs₀).mpr (by linarith)) _
    rw [habs] at hker ⊢
    calc
      _ ≤ (2*(n:ℝ)*(1+(m.natAbs:ℝ))) * (2/5:ℝ)^m.natAbs :=
        mul_le_mul hker hp (Real.rpow_nonneg hs₀.le _) (by positivity)
      _ = 2*(n:ℝ)*curvedRowWeight m := by unfold curvedRowWeight; ring
  · exact mul_nonneg (by positivity) hweight
end EHP
end
end
section
noncomputable section
open scoped BigOperators
namespace EHP
theorem high_pair_rows_of_offset_bound (n : ℕ) (s A : ℝ) (hs₀ : 0≤s) (hA : 0≤A)
    (hentry : ∀ j k : ℕ, 2≤j → 2≤k → ∀ m : ℤ, (k:ℤ)-(j:ℤ)=m*(n:ℤ) →
      highPairKernel n (n:ℝ)⁻¹ s j k ≤ A*curvedRowWeight m) :
    (∀ j, Summable (fun k => highPairKernel n (n:ℝ)⁻¹ s (j+2) (k+2))) ∧
    (∀ j, (∑' k, highPairKernel n (n:ℝ)⁻¹ s (j+2) (k+2)) ≤ A*(41/9)) := by
  classical
  have hmajor := curvedRowWeight_hasSum.mul_left A
  have hrow (j : ℕ) : Summable (fun k => highPairKernel n (n:ℝ)⁻¹ s (j+2) (k+2)) ∧
      (∑' k, highPairKernel n (n:ℝ)⁻¹ s (j+2) (k+2)) ≤ A*(41/9) := by
    let f (k : ℕ) := highPairKernel n (n:ℝ)⁻¹ s (j+2) (k+2)
    let m (k : ℕ) := ((k:ℤ)-(j:ℤ))/(n:ℤ)
    have hoff (k : ℕ) (hk : f k ≠ 0) : (k:ℤ)-(j:ℤ) = m k*(n:ℤ) := by
      have hc : ((j+2:ℕ):ZMod n)=((k+2:ℕ):ZMod n) := by
        by_contra h
        exact hk (by simp only [f,highPairKernel,h,false_and,ite_false])
      have hc₀ : (j:ZMod n)=(k:ZMod n) := by push_cast at hc; exact add_right_cancel hc
      have hdiv := (ZMod.intCast_eq_intCast_iff_dvd_sub (j:ℤ) (k:ℤ) n).mp
        (by simpa only [Int.cast_natCast] using hc₀)
      exact (Int.ediv_mul_cancel hdiv).symm
    have hsum (S : Finset ℕ) : ∑ k∈S, f k ≤ A*(41/9) := by
      let T := S.filter (fun k => f k≠0)
      have he : ∑ k∈S,f k = ∑ k∈T,f k := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro k hk hnT
        by_contra h
        exact hnT (Finset.mem_filter.mpr ⟨hk,h⟩)
      have hm (k : ℕ) (hk : k∈T) := hoff k (Finset.mem_filter.mp hk).2
      rw [he]
      calc
        _ ≤ ∑ k∈T, A*curvedRowWeight (m k) := by
          apply Finset.sum_le_sum
          intro k hk
          apply hentry (j+2) (k+2) (by omega) (by omega) (m k)
          push_cast
          linarith only [hm k hk]
        _ = ∑ t∈T.image m, A*curvedRowWeight t := by
          symm
          apply Finset.sum_image
          intro k hk l hl hkl
          have e := hm k hk
          rw [hkl, ← hm l hl] at e
          omega
        _ ≤ ∑' t, A*curvedRowWeight t :=
          hmajor.summable.sum_le_tsum _ (fun t _ => by unfold curvedRowWeight; positivity)
        _ = A*(41/9) := hmajor.tsum_eq
    have h := summable_of_sum_le (fun k => highPairKernel_nonneg n _ s hs₀ (j+2) (k+2)) hsum
    exact ⟨h,h.tsum_le_of_sum_le hsum⟩
  exact ⟨fun j => (hrow j).1, fun j => (hrow j).2⟩
theorem large_high_pair_rows (n : ℕ) (hn : 2≤n) (s : ℝ) (hs : 5/2≤s) :
    (∀ j, Summable (fun k => highPairKernel n (n:ℝ)⁻¹ s (j+2) (k+2))) ∧
    (∀ j, (∑' k, highPairKernel n (n:ℝ)⁻¹ s (j+2) (k+2)) ≤ 10*(n:ℝ)) := by
  have h := high_pair_rows_of_offset_bound n s (2*n) (by linarith) (by positivity)
    (fun j k _ _ m hm => highPairKernel_le_row_weight n j k hn s hs m hm)
  exact ⟨h.1,fun j => (h.2 j).trans (by linarith [Nat.cast_nonneg (α:=ℝ) n])⟩
end EHP
end
end
