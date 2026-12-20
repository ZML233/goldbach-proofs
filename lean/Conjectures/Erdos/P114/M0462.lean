import Conjectures.Erdos.P114.M0020
import Conjectures.Erdos.P114.M0328
import Conjectures.Erdos.P114.M0445
noncomputable section
open Polynomial Complex Finset
namespace EHP
theorem derivative_slice_coefficient_bounds (p : ℂ[X]) (hp : p.Monic) (m : ℕ) (hm : 2 ≤ m)
    (hd : p.natDegree = m+1) (u : ℂ) (hu : ‖u‖ = 1) (h H X S : ℝ) (hh : |h| ≤ H)
    (caps : ℕ → ℝ) (hcap : ∀ j, 2 ≤ j → j ≤ m+1 → ‖p.coeff j‖ ≤ caps j)
    (hX : X ≤ |(u^(m+1)).im|) (hS : S ≤ |(p.coeff 1*u).im|)
    (hXpos : 0 < X) :
    let B := derivativeSliceCaps m caps
    let q := normalizedSliceDerivative p u h
    q.natDegree=m ∧ X≤|q.leadingCoeff| ∧
    S/((m+1:ℕ):ℝ)-sliceHeightTail m 0 B H≤|q.coeff 0| ∧
    |q.coeff 1|≤B 1+sliceHeightTail m 1 B H ∧
    2*|q.coeff 2|≤2*(B 2+sliceHeightTail m 2 B H) ∧
    ∀ j, 0<j → j≤m → ‖(rotatedFirstDerivative p u).coeff j‖≤B j := by
  let B := derivativeSliceCaps m caps
  let G := rotatedFirstDerivative p u
  let q := normalizedSliceDerivative p u h
  let D := S/((m+1 : ℕ):ℝ)-sliceHeightTail m 0 B H
  have hden : (0:ℝ) < ((m+1:ℕ):ℝ) := by positivity
  have hmon : p.coeff (m+1) = 1 := hd ▸ hp.coeff_natDegree
  have hGm : G.coeff m = u^(m+1) := by
    dsimp only [G]
    rw [rotatedFirstDerivative_coeff,hd,hmon,div_self (by exact_mod_cast Nat.succ_ne_zero m)]
    simp
  have htop : q.coeff m = (u^(m+1)).im := by
    have he := normalizedSliceDerivative_coeff_sum p u h m 0 (by omega)
    change q.coeff m = (∑ l ∈ range (0+1), (((l+m).choose m:ℂ) * G.coeff (l+m))*((h:ℂ)*I)^l).im at he
    simpa only [zero_add,sum_range_one,Nat.choose_self,Nat.cast_one,one_mul,pow_zero,mul_one,hGm] using he
  have hdeg : q.natDegree = m := by
    have he := Polynomial.natDegree_iterate_derivative (realSlice p u h) 1
    rw [Function.iterate_one] at he
    have hr := realSlice_natDegree_le p u h
    exact le_antisymm ((natDegree_C_mul_le _ _).trans (by omega))
      (le_natDegree_of_ne_zero (htop ▸ abs_pos.mp (hXpos.trans_le hX)))
  have hl : X ≤ |q.leadingCoeff| := by rwa [leadingCoeff,hdeg,htop]
  have hB (j : ℕ) (hj : 0 < j) (hj' : j ≤ m) : ‖G.coeff j‖ ≤ B j := by
    dsimp only [G,B,derivativeSliceCaps]
    rw [rotatedFirstDerivative_coeff,hd,norm_mul,norm_mul,norm_pow,hu,one_pow,mul_one,
      norm_div,Complex.norm_natCast,Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (hcap _ (by omega) (by omega)) (by positivity)
  have err (j : ℕ) (hj : j ≤ m) :
      |q.coeff j - (G.coeff j).im| ≤ sliceHeightTail m j B H := by
    simpa only [hd,Nat.add_one_sub_one,sliceHeightTail] using
      normalizedSliceDerivative_coeff_error p u h H hh j (by omega) B
        (fun t h₁ h₂ => hB t (by omega) (by omega))
  have hupp (j : ℕ) (hj : 0 < j) (hj' : j ≤ m) :
      |q.coeff j| ≤ B j + sliceHeightTail m j B H := by
    calc
      _ = |(G.coeff j).im + (q.coeff j-(G.coeff j).im)| := by rw [add_sub_cancel]
      _ ≤ _ := (abs_add_le ..).trans (add_le_add ((abs_im_le_norm _).trans (hB j hj hj')) (err j hj'))
  have hG₀ : (G.coeff 0).im = (p.coeff 1*u).im/((m+1 : ℕ):ℝ) := by
    dsimp only [G]
    rw [rotatedFirstDerivative_coeff,hd]
    push_cast
    simp only [one_div,pow_one]
    rw [mul_assoc, ← Complex.ofReal_one, ← Complex.ofReal_natCast m, ← Complex.ofReal_add,
      ← Complex.ofReal_inv, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hd₀ : D ≤ |q.coeff 0| := by
    have h := (abs_sub_abs_le_abs_sub (G.coeff 0).im (q.coeff 0)).trans
      (by simpa only [abs_sub_comm (G.coeff 0).im (q.coeff 0)] using err 0 (Nat.zero_le _))
    rw [hG₀,abs_div,abs_of_pos hden] at h
    dsimp only [D]
    linarith only [h, div_le_div_of_nonneg_right hS hden.le]
  exact ⟨hdeg,hl,hd₀,hupp 1 (by decide) (by omega),
    mul_le_mul_of_nonneg_left (hupp 2 (by decide) hm) (by norm_num),hB⟩
theorem nonsplit_of_sliceProductTest (p : ℂ[X]) (hp : p.Monic) (m : ℕ) (hm : 2 ≤ m)
    (hd : p.natDegree = m+1) (u : ℂ) (hu : ‖u‖ = 1) (h H X S : ℝ) (hh : |h| ≤ H)
    (caps : ℕ → ℝ) (hcap : ∀ j, 2 ≤ j → j ≤ m+1 → ‖p.coeff j‖ ≤ caps j)
    (hX : X ≤ |(u^(m+1)).im|) (hS : S ≤ |(p.coeff 1*u).im|)
    (ht : sliceProductTest m caps H X S) : ¬(normalizedSliceDerivative p u h).Splits := by
  obtain ⟨hXpos,hD,htest⟩ := ht
  obtain ⟨hdeg,hl,hd₀,ha,hz,_⟩ := derivative_slice_coefficient_bounds p hp m hm hd
    u hu h H X S hh caps hcap hX hS hXpos
  apply not_splits_of_reciprocal_product_test _ (by omega) hXpos.le hl hD hd₀ ha hz
  simpa only [hdeg] using htest
theorem sliceProductTest_cast (m : ℕ) (caps : ℕ → ℚ) (H X S : ℚ)
    (ht : sliceProductTest m caps H X S) :
    sliceProductTest m (fun j => (caps j:ℝ)) (H:ℝ) (X:ℝ) (S:ℝ) := by
  have hc : (fun j => ((derivativeSliceCaps m caps j : ℚ) : ℝ)) =
      derivativeSliceCaps m (fun j => (caps j:ℝ)) := by
    funext j
    simp [derivativeSliceCaps]
  have hf (B : ℕ → ℚ) (j : ℕ) :
      ((sliceHeightTail m j B H:ℚ):ℝ) = sliceHeightTail m j (fun k => (B k:ℝ)) (H:ℝ) := by
    simp [sliceHeightTail,Rat.cast_sum]
  unfold sliceProductTest at ht ⊢
  dsimp only at ht ⊢
  rw [←hc]
  simp only [←hf]
  obtain ⟨hx,hd,he⟩ := ht
  refine ⟨by exact_mod_cast hx, by exact_mod_cast hd, ?_⟩
  have h := (Rat.cast_lt (K:=ℝ)).mpr he
  push_cast at h ⊢
  exact h
end EHP
