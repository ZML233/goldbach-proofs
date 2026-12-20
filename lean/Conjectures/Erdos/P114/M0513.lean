import Conjectures.Erdos.P114.M0496
import Conjectures.Erdos.P114.M0446
noncomputable section
open Polynomial Complex Finset
open EHP.Certificates
namespace EHP
theorem nonic_line_deficit_of_grid (caps : ℕ → ℚ) (linear : ℚ)
    (den : ℕ) (hden : 0 < den) (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree = 9) (hc : IsCentered p) (hU : (linear:ℝ) ≤ ‖p.coeff 1‖)
    (hfull : ∀ j, 2 ≤ j → j ≤ 9 → ‖p.coeff j‖ ≤ (caps j:ℝ))
    (height : ℕ → ℕ → ℕ) (m : ℕ)
    (hcheck : ∀ k < 36, ∀ i < 144,
      NonicGridHeight caps linear den (stripGridX i) (stripGridY k i) (height k i))
    (hsum : ∀ k < 36, m ≤ ∑ i ∈ range 144, height k i) :
    2 * (Real.pi/144) * ((m:ℝ)/den) ≤ lineDeficit p := by
  obtain ⟨γ,hγ,hphase⟩ := exists_absolute_sine_phase (p.coeff 1)
  obtain ⟨k,hk,hklo,hkhi⟩ := exists_closed_strip_cell 36 (by decide) (Real.pi/36) γ hγ.1
    (by convert hγ.2 using 1; norm_num; ring)
  let H (i : ℕ) : ℝ := (height k i : ℝ)/den
  have hbad (i : ℕ) (hi : i<144) (hH : 0 < H i)
      (θ : ℝ) (hθ : θ ∈ Set.Icc ((i:ℝ)*(Real.pi/144)) ((i+1:ℕ)*(Real.pi/144)))
      (h : ℝ) (hh : |h| ≤ H i) :
      ¬(normalizedSliceDerivative p (Complex.exp ((θ:ℂ)*I)) h).Splits := by
    let u := Complex.exp ((θ:ℂ)*I)
    have hu : ‖u‖=1 := Complex.norm_exp_ofReal_mul_I θ
    have hpow : (u^9).im = Real.sin (9*θ) := by
      have he : u^9 = Complex.exp (((9*θ:ℝ):ℂ)*I) := by
        dsimp only [u]
        rw [←Complex.exp_nat_mul]; congr 1; push_cast; ring
      rw [he,Complex.exp_ofReal_mul_I_im]
    have hξ : (stripSineLower 16 (stripGridX i) : ℝ) ≤ |(u^9).im| := by
      rw [hpow]
      apply stripSineLower_le (start:=i) (width:=1) (by decide) le_rfl
      · have hl := hθ.1
        norm_num at hl ⊢
        linarith only [hl]
      · have hr := hθ.2
        push_cast at hr ⊢
        linarith only [hr]
    have hy : (stripSineLower 144 (2*stripGridY k i) : ℝ) ≤ |Real.sin (θ+γ)| := by
      apply stripSineLower_le (start:=i+4*k) (width:=5) (by decide)
        (by dsimp [stripGridY]; omega)
      · have hl := hθ.1
        push_cast
        linarith only [hl,hklo]
      · have hr := hθ.2
        push_cast at hr hkhi ⊢
        linarith only [hr,hkhi]
    have hs : (linear:ℝ)*(stripSineLower 144 (2*stripGridY k i) : ℝ) ≤ |(p.coeff 1*u).im| := by
      rw [hphase]
      exact mul_le_mul hU hy (by exact_mod_cast stripSineLower_nonneg 144 (2*stripGridY k i))
        (norm_nonneg _)
    have hb : 0 < height k i := by
      change 0 < (height k i : ℝ)/den at hH
      by_contra! hzero
      simp [Nat.eq_zero_of_le_zero hzero] at hH
    have ht := nonicStripTest_cast _ _ _ _ (hcheck k hk i hi hb)
    push_cast at ht
    exact nonic_derivative_slice_not_splits p hp hd hc u hu h (H i) _ _ hh _ hfull hξ hs ht
  have ha := nonsplit_grid_height_sum_le_lineDeficit p hp (by omega) hc 144 (by decide) H
    (fun i _ => by dsimp [H]; positivity) (by simpa only [Nat.cast_ofNat] using hbad)
  have hr : (m:ℝ) ≤ ∑ i ∈ range 144, (height k i : ℝ) := by exact_mod_cast hsum k hk
  calc
    _ ≤ (2*(Real.pi/144)) * ((∑ i ∈ range 144, (height k i:ℝ))/den) := by gcongr
    _ = (2*(Real.pi/(144:ℕ))) * ∑ i ∈ range 144, H i := by rw [Finset.sum_div]; rfl
    _ ≤ _ := ha
theorem nonic_line_deficit_of_strip_heights (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree = 9) (hc : IsCentered p)
    (hU : (1/3:ℝ) ≤ ‖p.coeff 1‖)
    (hcap : ∀ j, 2 ≤ j → j ≤ 7 → ‖p.coeff j‖ ≤ (nonicStripCaps j : ℝ))
    (height : ℕ → ℕ → ℕ) (m : ℕ)
    (hcheck : ∀ k < 36, ∀ i < 144,
      CheckedStripHeight (stripGridX i) (stripGridY k i) (height k i))
    (hsum : ∀ k < 36, m ≤ ∑ i ∈ range 144, height k i) :
    2 * (Real.pi/144) * ((m:ℝ)/256) ≤ lineDeficit p := by
  have hfull (j : ℕ) (hl : 2 ≤ j) (hu : j ≤ 9) : ‖p.coeff j‖ ≤ (nonicStripCaps j : ℝ) := by
    by_cases hj : j ≤ 7
    · exact hcap j hl hj
    · have h₈ : p.coeff 8=0 := by simpa [IsCentered,hd] using hc
      have h₉ : p.coeff 9=1 := hd ▸ hp.coeff_natDegree
      rcases (by omega : j=8 ∨ j=9) with rfl|rfl <;> norm_num [nonicStripCaps,h₈,h₉]
  simpa only [Nat.cast_ofNat,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using
    nonic_line_deficit_of_grid nonicStripCaps (1/3) 256 (by decide) p hp hd hc
      (by simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using hU) hfull
      height m hcheck hsum
end EHP
