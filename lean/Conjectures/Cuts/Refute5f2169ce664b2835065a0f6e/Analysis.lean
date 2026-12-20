import Conjectures.Cuts.Refute5f2169ce664b2835065a0f6e.Samples
import Conjectures.Cuts.Refute5f2169ce664b2835065a0f6e.Envelope
import Conjectures.Cuts.Refute5f2169ce664b2835065a0f6e.Magnitude
import Conjectures.Cuts.Refute5f2169ce664b2835065a0f6e.Morse
import Conjectures.Cuts.Refute5f2169ce664b2835065a0f6e.NonStationary

namespace Winding
open Real WrapScan
noncomputable section

variable {X L ω r : ℝ}

lemma width_lo (xp : 0 < X) : X ≤ width X :=
  le_mul_of_one_le_left xp.le (by linarith [pi_gt_three])

lemma station_size (s : Size X L ω r) {C : ℝ} (hp : 0 < C) (hc : 8000*C ≤ L) :
    X / width X ^ 2 + 1/X ≤ 1/4 ∧
    C * (X / width X ^ 2 + 1/X) ≤ 1/(4000*L) := by
  have xp := s.xp
  have lp := s.lp
  have h : X / width X ^ 2 + 1/X ≤ 2/X := calc
    _ ≤ X/X^2 + 1/X := add_le_add_left (div_le_div_of_nonneg_left xp.le
      (by positivity) (pow_le_pow_left₀ xp.le (width_lo xp) 2)) _
    _ = 2/X := by field_simp; ring
  constructor
  · exact h.trans ((div_le_iff₀ xp).mpr (by linarith [s.xl]))
  apply (mul_le_mul_of_nonneg_left h hp.le).trans
  rw [← mul_div_assoc, div_le_div_iff₀ xp (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hc lp.le,s.low (j := 2) (by decide)]

lemma nonstation_size (s : Size X L ω r) {C : ℝ} (hp : 0 < C) (hc : 4*C ≤ L) :
    C * width X * X^(-(2+1:ℝ)) ≤ 1/L := by
  have xp := s.xp
  have lp := s.lp
  have ht : width X ≤ 4*X := mul_le_mul_of_nonneg_right pi_le_four xp.le
  rw [Real.rpow_neg xp.le,show (2+1:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast,
    ← div_eq_mul_inv,div_le_div_iff₀ (by positivity) lp]
  calc
    _ ≤ C*(4*X)*L := by gcongr
    _ = 4*C*L*X := by ring
    _ ≤ L*L*X := by gcongr
    _ ≤ X*X*X := by gcongr <;> exact s.lx
    _ = 1*X^3 := by ring

lemma convert_error {k : ℕ} {m : ℝ} (s : Size X L ω r) (hk : X/2 ≤ (k:ℝ))
    (hm : 0 ≤ m)
    (he : ‖sample X L ω k - (m:ℂ)*e (theta X L ω k - π/4)‖ ≤ 1/(4000*L)*√X) :
    mass X L ω k * deviation X L ω k ≤ 1/(1000*L) := by
  have xp := s.xp
  have lp := s.lp
  have kp : 0 < (k:ℝ) := by linarith
  have hsq : √X ≤ 2*√(k:ℝ) := by
    rw [Real.sqrt_le_iff,mul_pow,Real.sq_sqrt kp.le]
    exact ⟨by positivity,by linarith⟩
  unfold mass deviation beta
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  apply (polar_loss _ _ hm).trans
  apply (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2)).trans
  calc
    _ ≤ 2 * (1/(4000*L) * (2*√(k:ℝ))) := by gcongr
    _ = 1/(1000*L) * √(k:ℝ) := by ring

theorem analytic (D : ℕ → ℝ) (hD : ∀ j, 0 < D j) :
    ∃ H : ℝ, ∀ {X L ω r : ℝ}, Size X L ω r → Slow X L ω → Fits D X L ω →
      H ≤ L → Estimates X L ω := by
  obtain ⟨C,hC,hst⟩ := stationary_phase_inW win D win_smooth win_zero hD
  obtain ⟨A,hA,hns⟩ := nonstationary_integral_bound 2 (by norm_num) win D win_smooth
    win_zero hD (1/4) (by norm_num) (by norm_num)
  refine ⟨max (8000*C) (4*A), ?_⟩
  intro X L ω r s hs hf hL
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hL
  have xp := s.xp
  have lp := s.lp
  have hx : 2 ≤ X := by linarith [s.xl]
  have ht := width_pos xp
  have hb := B_smooth X L ω
  have hd := speed xp hs
  obtain ⟨hu,hv⟩ := edges s
  obtain ⟨he,he'⟩ := station_size s hC h₁
  have hsmall : 1/(4000*L) ≤ 1/8 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [s.ll])
  have hcurv := (scan_deriv_bounds hb xp ht hd hu hv).2.2.1
  have interior (k : ℕ) (hk : (k:ℝ) ∈ scan X) :
      mass X L ω k ≤ 34 ∧ (k ∈ core X → 1/16 ≤ mass X L ω k) ∧
      mass X L ω k * deviation X L ω k ≤ 1/(1000*L) := by
    obtain ⟨hl,hh⟩ := scan_box xp hk
    obtain ⟨hy,hy'⟩ := inv_scan s hk
    have hky := hk
    rw [scan_eq s] at hky
    let y := invY X L ω k
    let b := iteratedDeriv 2 (B X L ω) y
    let m := W X ω y * √(2*π/|b|)
    have hraw := hst X (start X ω) (width X) (B X L ω) k y hx ht he hb hd hf hu hv
      hy hy' hky.1 hky.2
    have hm : ‖sample X L ω k - (m:ℂ)*e (theta X L ω k - π/4)‖ ≤ 1/(4000*L)*√X := by
      apply hraw.trans
      exact le_trans (le_of_eq (by ring : C * √X * (X/width X^2 + 1/X) =
        C * (X/width X^2 + 1/X) * √X)) (mul_le_mul_of_nonneg_right he' (sqrt_nonneg _))
    have hw : 0 ≤ W X ω y ∧ W X ω y ≤ 1 := win_bounds _
    obtain ⟨hc,hc'⟩ := hcurv y hy
    obtain ⟨hm1,hm2⟩ := magnitude xp hl hh hc hc' hw.1 hw.2 (e_norm _) hsmall hm
    refine ⟨hm1,?_,convert_error s hl (mul_nonneg hw.1 (sqrt_nonneg _)) hm⟩
    intro h
    apply hm2
    apply (win_scan s hs _ hy).mpr
    rw [hy']
    exact core_bounds xp h
  have tail (k : ℕ) (hk : 1 ≤ k) (ho : (k:ℝ) ∉ scan X) : mass X L ω k ≤ 1/L := by
    have hp : X^((1/2:ℝ)+1/4) ≤ width X := by
      apply le_trans _ (width_lo xp)
      exact (Real.rpow_le_rpow_of_exponent_le s.x1 (by norm_num : (1/2:ℝ)+1/4 ≤ 1)).trans_eq
        (Real.rpow_one _)
    rw [scan_eq s,Set.mem_Icc,not_and_or,not_le,not_le] at ho
    have hraw := hns X (start X ω) (width X) (B X L ω) k hx hp hb hd hf hu hv hk ho
    have hsq : 1 ≤ √(k:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hk)
    exact (div_le_self (norm_nonneg _) hsq).trans (hraw.trans (nonstation_size s hA h₂))
  refine ⟨?_,?_,fun k hk => (interior k (core_scan xp hk)).2.1 hk,
    fun k hk => (interior k hk).2.2,tail⟩
  · have eq : area X ω = width X * ∫ x : ℝ, win x := WrapModel.scaled_w_integral ht
    rw [eq]
    exact mul_pos ht (WrapModel.w_integral_pos win_smooth win_pos win_zero).1
  intro k hk
  by_cases h : (k:ℝ) ∈ scan X
  · exact (interior k h).1
  exact (tail k hk h).trans (by linarith [s.margin,s.rs])

end
end Winding
