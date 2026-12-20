import Conjectures.Erdos.P114.M4393
import Conjectures.Erdos.P114.M0446
import Conjectures.Erdos.P114.M0462
import Conjectures.Erdos.P114.M4518
import Conjectures.Erdos.P114.M0069
import Conjectures.Erdos.P114.M0676
noncomputable section
open Polynomial Complex Finset Metric Set
open EHP.Certificates
namespace EHP
theorem octic_line_deficit_from_strips (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree=8) (hc : IsCentered p) (hU : 271/500 ≤ ‖p.coeff 1‖)
    (hfull : ∀ j, 2 ≤ j → j ≤ 8 → ‖p.coeff j‖ ≤ (octicStripCaps j:ℝ)) :
    2*(Real.pi/256)*((16250:ℝ)/512) ≤ lineDeficit p := by
  obtain ⟨γ,hγ,hphase⟩ := exists_absolute_sine_phase (p.coeff 1)
  obtain ⟨k,hk,hklo,hkhi⟩ := exists_closed_strip_cell 64 (by decide) (Real.pi/64) γ hγ.1
    (by convert hγ.2 using 1; norm_num; ring)
  let H (i : ℕ) : ℝ := (OcticProductStrips.cellHeight k i : ℝ)/512
  have hbad (i : ℕ) (hi : i<256) (hH : 0 < H i)
      (θ : ℝ) (hθ : θ ∈ Set.Icc ((i:ℝ)*(Real.pi/256)) ((i+1:ℕ)*(Real.pi/256)))
      (h : ℝ) (hh : |h| ≤ H i) :
      ¬(normalizedSliceDerivative p (Complex.exp ((θ:ℂ)*I)) h).Splits := by
    let u := Complex.exp ((θ:ℂ)*I)
    have hu : ‖u‖=1 := Complex.norm_exp_ofReal_mul_I θ
    have hpow : (u^8).im = Real.sin (8*θ) := by
      have he : u^8 = Complex.exp (((8*θ:ℝ):ℂ)*I) := by
        dsimp only [u]
        rw [←Complex.exp_nat_mul]; congr 1; push_cast; ring
      rw [he,Complex.exp_ofReal_mul_I_im]
    have hξ : (stripSineLower 32 (octicGridX i) : ℝ) ≤ |(u^8).im| := by
      rw [hpow]
      apply stripSineLower_le (start:=i) (width:=1) (by decide) le_rfl
      · have hl := hθ.1
        norm_num at hl ⊢
        linarith only [hl]
      · have hr := hθ.2
        push_cast at hr ⊢
        linarith only [hr]
    have hy : (stripSineLower 256 (2*octicGridY k i) : ℝ) ≤ |Real.sin (θ+γ)| := by
      apply stripSineLower_le (start:=i+4*k) (width:=5) (by decide)
        (by dsimp [octicGridY]; omega)
      · have hl := hθ.1
        push_cast
        linarith only [hl,hklo]
      · have hr := hθ.2
        push_cast at hr hkhi ⊢
        linarith only [hr,hkhi]
    have hs : (271/500:ℝ)*(stripSineLower 256 (2*octicGridY k i) : ℝ) ≤ |(p.coeff 1*u).im| := by
      rw [hphase]
      exact mul_le_mul hU hy (by exact_mod_cast stripSineLower_nonneg 256 (2*octicGridY k i))
        (norm_nonneg _)
    have hb : 0 < OcticProductStrips.cellHeight k i := by
      change 0 < (OcticProductStrips.cellHeight k i : ℝ)/512 at hH
      by_contra! hzero
      simp [Nat.eq_zero_of_le_zero hzero] at hH
    have ht := sliceProductTest_cast 7 octicStripCaps _ _ _
      (OcticProductStrips.height_checked _ _ (octicGridX_lt i) (octicGridY_lt k i) hb)
    push_cast at ht
    exact nonsplit_of_sliceProductTest p hp 7 (by decide) hd u hu h (H i) _ _
      hh _ hfull hξ hs ht
  have ha := nonsplit_grid_height_sum_le_lineDeficit p hp (by omega) hc 256 (by decide) H
    (fun i _ => by dsimp [H]; positivity) (by simpa only [Nat.cast_ofNat] using hbad)
  have hr : (16250:ℝ) ≤ ∑ i ∈ Finset.range 256, (OcticProductStrips.cellHeight k i : ℝ) := by
    exact_mod_cast OcticProductStrips.area_checked ⟨k,hk⟩
  calc
    _ ≤ (2*(Real.pi/256))*((∑ i ∈ Finset.range 256, (OcticProductStrips.cellHeight k i:ℝ))/512) := by gcongr
    _ = (2*(Real.pi/(256:ℕ)))*∑ i ∈ Finset.range 256, H i := by rw [Finset.sum_div]; rfl
    _ ≤ _ := ha
theorem octic_affine_line_comparison (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=8)
    (hc : IsCentered p) (hdiam : diam (criticalValues p)=2)
    (v a : ℂ) (ha : a≠0) (hcol : criticalValues p ⊆ Set.range (fun t : ℝ => v+a*(t:ℂ)))
    (w u : ℂ) (hu : ‖u‖=1) : 77/100 < affineLineDeficit p w u := by
  by_contra! hsmall
  have hcap := octic_rescaled_coefficients p hp hd hc w u hu hsmall
  have h₁ := octic_linear_coefficient_for_strips p hp hd hc hdiam v a ha hcol
    (fun j hj hj' => hcap j hj (by omega))
  obtain ⟨q,hq,hdq,hcq,hnorm,_,_,hline⟩ :=
    exists_centered_polynomial_for_target_line p hp (by omega) hc w u hu
  have hq₁ : (271/500:ℝ) ≤ ‖q.coeff 1‖ := by rw [hnorm 1 (by decide)]; exact h₁.le
  have hqcap (j : ℕ) (hj : 2≤j) (hj' : j≤8) : ‖q.coeff j‖ ≤ (octicStripCaps j:ℝ) :=
    (hnorm j (by omega)).le.trans (hcap j hj hj')
  have h := octic_line_deficit_from_strips q hq (hdq.trans hd) hcq hq₁ hqcap
  rw [hline] at h
  linarith only [h, hsmall, Real.pi_gt_d2]
theorem collinear_line_bound_eight : CollinearLineBound 8 (77/100) := by
  intro p hp hd hc hdiam w u hu hcol
  exact octic_affine_line_comparison p hp hd hc hdiam w u
    (norm_ne_zero_iff.mp (by rw [hu]; norm_num)) hcol w u hu
end EHP
