import Conjectures.Erdos.P114.M0446
import Conjectures.Erdos.P114.M0069
noncomputable section
open Polynomial Complex Finset Set
open EHP.Certificates
namespace EHP
theorem line_lower_of_coefficient_strip_grid
    (p : ℂ[X]) (hp : p.Monic) (m : ℕ) (hm : 2 ≤ m)
    (hd : p.natDegree = m+1) (hc : IsCentered p)
    (P N den total : ℕ) (hP : 0 < P) (hN : N = (m+1)*P) (hden : 0 < den)
    (linear : ℚ) (hl : (linear : ℝ) ≤ ‖p.coeff 1‖)
    (height : ℕ → ℕ → ℕ)
    (ht : ∀ x y : ℕ, x < P → y < N → 0 < height x y →
      ∀ (u : ℂ), ‖u‖ = 1 → ∀ h : ℝ, |h| ≤ (height x y : ℝ)/den →
        (stripSineLower P x : ℝ) ≤ |(u^(m+1)).im| →
        (linear:ℝ)*(stripSineLower N y : ℝ) ≤ |(p.coeff 1*u).im| →
        ¬(normalizedSliceDerivative p u h).Splits)
    (hsum : ∀ k : Fin N, total ≤ ∑ i ∈ range N,
      height (stripAngleMargin P i 1) (stripAngleMargin N (i+k.val) 2)) :
    2*(Real.pi/(N:ℝ))*((total:ℝ)/den) ≤ lineDeficit p := by
  have hNpos : 0 < N := hN ▸ Nat.mul_pos (Nat.succ_pos _) hP
  have hwidth : ((m+1:ℕ):ℝ)*(Real.pi/(N:ℝ)) = Real.pi/(P:ℝ) := by
    rw [hN,Nat.cast_mul]
    field_simp
  obtain ⟨γ,hγ,hphase⟩ := exists_absolute_sine_phase (p.coeff 1)
  obtain ⟨k,hk,hklo,hkhi⟩ := exists_closed_strip_cell N hNpos (Real.pi/N) γ hγ.1 (by
    calc γ ≤ Real.pi := hγ.2
         _ = _ := by field_simp [show (N:ℝ) ≠ 0 by exact_mod_cast hNpos.ne'])
  let htAt (i : ℕ) := height (stripAngleMargin P i 1) (stripAngleMargin N (i+k) 2)
  let H (i : ℕ) : ℝ := (htAt i : ℝ)/den
  have hbad (i : ℕ) (_ : i < N) (hpos : 0 < H i) (θ : ℝ)
      (hθ : θ ∈ Icc ((i:ℝ)*(Real.pi/N)) (((i+1:ℕ):ℝ)*(Real.pi/N)))
      (h : ℝ) (hh : |h| ≤ H i) :
      ¬(normalizedSliceDerivative p (Complex.exp ((θ:ℂ)*I)) h).Splits := by
    let u := Complex.exp ((θ:ℂ)*I)
    have hpwr : (u^(m+1)).im = Real.sin (((m+1:ℕ):ℝ)*θ) := by
      have he : u^(m+1) = Complex.exp (((((m+1:ℕ):ℝ)*θ:ℝ):ℂ)*I) := by
        dsimp only [u]
        rw [←Complex.exp_nat_mul]
        congr 1
        push_cast
        ring
      rw [he,Complex.exp_ofReal_mul_I_im]
    have hx : (stripSineLower P (stripAngleMargin P i 1) : ℝ) ≤ |(u^(m+1)).im| := by
      rw [hpwr]
      apply stripSineLower_le (start:=i) (width:=1) hP le_rfl
      · calc
          _ = ((m+1:ℕ):ℝ)*((i:ℝ)*(Real.pi/N)) := by rw [←hwidth]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hθ.1 (by positivity)
      · calc
          _ ≤ ((m+1:ℕ):ℝ)*(((i+1:ℕ):ℝ)*(Real.pi/N)) :=
            mul_le_mul_of_nonneg_left hθ.2 (by positivity)
          _ = _ := by rw [←hwidth]; ring
    have hy : (stripSineLower N (stripAngleMargin N (i+k) 2) : ℝ) ≤ |Real.sin (θ+γ)| := by
      apply stripSineLower_le (start:=i+k) (width:=2) hNpos le_rfl
      · have hlo := hθ.1
        push_cast at *
        linarith only [hlo,hklo]
      · have hhi := hθ.2
        push_cast at *
        linarith only [hhi,hkhi]
    have hs : (linear:ℝ)*(stripSineLower N (stripAngleMargin N (i+k) 2):ℝ) ≤
        |(p.coeff 1*u).im| := by
      rw [hphase]
      exact mul_le_mul hl hy (by exact_mod_cast stripSineLower_nonneg N _) (norm_nonneg _)
    have hsize : 0 < htAt i := by
      by_contra! hzero
      simp [H,Nat.eq_zero_of_le_zero hzero] at hpos
    exact ht _ _ ((min_le_left ..).trans_lt (Nat.mod_lt _ hP))
      ((min_le_left ..).trans_lt (Nat.mod_lt _ hNpos)) hsize u
      (Complex.norm_exp_ofReal_mul_I _) h hh hx hs
  have ha := nonsplit_grid_height_sum_le_lineDeficit p hp (by omega) hc N hNpos H
    (fun _ _ => by dsimp only [H]; positivity) hbad
  have hs : (total:ℝ) ≤ ∑ i ∈ range N, (htAt i:ℝ) := by
    exact_mod_cast hsum ⟨k,hk⟩
  calc
    _ ≤ 2*(Real.pi/N)*((∑ i ∈ range N, (htAt i:ℝ))/den) := by gcongr
    _ = (2*(Real.pi/N))*∑ i ∈ range N, H i := by rw [Finset.sum_div]
    _ ≤ _ := ha
end EHP
