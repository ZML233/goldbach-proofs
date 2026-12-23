import Conjectures.CenterManuscripts.EpsCollisionAsymptotic.V1Vendor040
import Conjectures.CenterManuscripts.EpsCollisionAsymptotic.V1Vendor028
import Conjectures.CenterManuscripts.EpsCollisionAsymptotic.V1Vendor045

-- ===== Vendored from Conjectures.Goldbach.Ogp00Additive.GraphRowsPrefix =====

-- Adapted from OurGoldbachProofs/anon-manuscript aeb26a667, Apache-2.0.
-- AllScalesEPSElliott.Stage2Elliott.GraphRowsPrefix with local module paths and explicit expressions.

namespace AllScalesEPSElliott.Stage2Graph.Data

open Finset Real
open scoped Classical
noncomputable section

theorem cut_prefix_row (G : Stage2Graph.Data) {A : ℝ} (hA : G.Admissible A)
    (hW : 0 < G.W) (j n : ℕ) (hn : 0 < n) (a : ℕ → ℕ → ℂ)
    (f g : ℕ → ℂ) (ha : ∀ d q, ‖a d q‖ ≤ 1)
    (hf : ∀ n, 0 < n → ‖f n‖ ≤ 1) (hg : ∀ n, 0 < n → ‖g n‖ ≤ 1) :
    ∑ e ∈ G.binPairs j, ‖if G.keepPair j n e.1 e.2 then G.summand a f g n e.1 e.2 else 0‖ ≤
      (G.K/G.L) * (5:ℝ)^(400*log G.L) * (8*G.W)^G.J := by
  have hL := zero_lt_one.trans_le hA.1
  have hK := exp_nonneg (4*G.J)
  let C (e : ℕ × ℕ) := ‖if G.keepPair j n e.1 e.2 then G.summand a f g n e.1 e.2 else 0‖
  have hc (d : ℕ) (e : ℕ × ℕ) :
      (if e.1 = d then C e else 0) ≤
        G.rowPadding j d n e * |centered d n| * (G.siteWeight n / G.L) := by
    have hb := G.rowPadding_nonneg hA j d n e
    have hw := G.siteWeight_pos n
    have H := mul_nonneg (mul_nonneg hb (abs_nonneg (centered d n))) (div_nonneg hw.le hL.le)
    by_cases he : e.1 = d
    · subst d
      by_cases hk : G.keepPair j n e.1 e.2
      · by_cases h : e.2 ∣ n ∧ G.congruent n e.1 e.2
        · have hd := hk.1.1
          have hu : 0 ≤ u e.2 := pow_nonneg (by norm_num) _
          simp only [C,hk,summand,h,hd,rowPadding,and_self,↓reduceIte,
            norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hu]
          calc
            _ ≤ (u e.2 * |centered e.1 n|)*1*1*1 := by
              gcongr
              · exact ha _ _
              · exact hf n hn
              · exact hg _ (Nat.add_pos_left hn _)
            _ = _ := by field_simp
        · simpa [C,hk,summand,h] using H
      · simpa [C,hk] using H
    · simpa [he] using H
  by_cases hdeg : (degree G.P n:ℝ) ≤ 6*G.W*G.J ∧ (degree G.Q n:ℝ) ≤ 400*log G.L
  · have hw := G.siteWeight_pos n
    have hwB : G.siteWeight n ≤ (5:ℝ)^(400*log G.L) := by
      rw [siteWeight,← rpow_natCast]
      exact rpow_le_rpow_of_exponent_le (by norm_num) hdeg.2
    have hD : ∑ e ∈ G.binPairs j, C e = ∑ d ∈ G.D, ∑ e ∈ G.binPairs j,
        if e.1 = d then C e else 0 := by
      rw [sum_comm]
      apply sum_congr rfl
      intro e he
      simp [(mem_product.mp (mem_filter.mp he).1).1]
    change ∑ e ∈ G.binPairs j, C e ≤ _
    rw [hD]
    calc
      _ ≤ ∑ d ∈ G.D, (G.K*|centered d n|)*(G.siteWeight n/G.L) := by
        apply sum_le_sum
        intro d _
        refine (sum_le_sum fun e _ => hc d e).trans ?_
        rw [← sum_mul,← sum_mul]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (G.rowPadding_sum hA j d n)
          (abs_nonneg _)) (div_nonneg hw.le hL.le)
      _ = (G.K/G.L)*G.siteWeight n * ∑ d ∈ G.D, |centered d n| := by
        rw [← sum_mul,← mul_sum]; ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hwB (div_nonneg hK hL.le))
        (G.centered_abs_degree hA hW n hdeg.1) (sum_nonneg fun _ _ => abs_nonneg _) (mul_nonneg (div_nonneg hK hL.le) (rpow_nonneg (by norm_num) _))
  · have hz (e : ℕ × ℕ) : ¬ G.keepPair j n e.1 e.2 :=
      fun h => hdeg ⟨h.1.2,h.1.1.1⟩
    simp only [hz,↓reduceIte,norm_zero,sum_const_zero]
    exact mul_nonneg (mul_nonneg (div_nonneg hK hL.le) (rpow_nonneg (by norm_num) _))
      (pow_nonneg (by positivity) _)

end
end AllScalesEPSElliott.Stage2Graph.Data

-- ===== Vendored from Conjectures.Goldbach.Ogp00Additive.SpectralBin =====

-- Adapted from OurGoldbachProofs/anon-manuscript aeb26a667, Apache-2.0.
-- AllScalesEPSElliott.Stage2Elliott.SpectralBin with local module paths and explicit expressions.

namespace AllScalesEPSElliott.Stage2Graph.Data
open Real Finset DirectedSpectral
open scoped Classical NNReal
noncomputable section
variable (G : Stage2Graph.Data)

private theorem good_compression {A C₂ : ℝ} (ha : G.Admissible A) (hW : 10 ≤ G.W)
    (hc : 0 < C₂) (j t : ℕ) (minus : Bool) (a : G.binPairs j → ℂ) (ha' : ∀ e, ‖a e‖ ≤ 1)
    (hok : ¬G.exceptional j t minus a (exp 1*(G.K*(C₂*sqrt G.W)^G.J))) :
    ‖G.compressedOp j t minus a‖ ≤ 6 * exp 1 * G.K * (max 3 C₂ * sqrt G.W)^G.J := by
  let c := max 3 C₂
  let m : ℝ := 2 * exp 1 * G.K * (c * sqrt G.W)^G.J
  have hc3 : 3 ≤ c := le_max_left ..
  have hce : C₂ ≤ c := le_max_right ..
  have hc0 := hc.trans_le hce
  have hw0 : 0 < G.W := by linarith
  have hk : 0 < G.K := exp_pos _
  have hs : 1 ≤ sqrt G.W := one_le_sqrt.mpr (by linarith)
  have he : 1 ≤ exp 1 := one_le_exp (by norm_num)
  have hb1 : 1 ≤ (c * sqrt G.W)^G.J := one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by linarith) hs)
  have hm : 0 ≤ m := by dsimp [m]; positivity
  let mn : ℝ≥0 := ⟨m,hm⟩
  have hlo : 2*G.K ≤ m := by
    calc
      _ ≤ 2*exp 1*G.K*1 := by linarith only [mul_le_mul_of_nonneg_right he hk.le]
      _ ≤ _ := mul_le_mul_of_nonneg_left hb1 (by positivity)
  have hz : exp 1*(G.K*(C₂*sqrt G.W)^G.J) ≤ m := by
    dsimp [m]; rw [← mul_assoc (exp 1), show 2 * exp 1 * G.K = 2*(exp 1*G.K) by ring]
    apply mul_le_mul _ (pow_le_pow_left₀ (mul_nonneg hc.le (sqrt_nonneg _))
      (mul_le_mul_of_nonneg_right hce (sqrt_nonneg _)) _) (by positivity) (by positivity)
    linarith only [mul_nonneg (exp_nonneg 1) hk.le]
  have hp : (8*G.W)^G.J ≤ ((c * sqrt G.W)^G.J)^2 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul,mul_pow c _ 2,sq_sqrt hw0.le]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right
      (by nlinarith only [hc3,sq_nonneg (c-3)] : (8:ℝ) ≤ c^2) hw0.le) _
  have hsquare : (2*G.K)^2*(8*G.W)^G.J ≤ m^2 := by
    apply (mul_le_mul_of_nonneg_left hp (sq_nonneg _)).trans
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    dsimp [m]
    gcongr
    linarith only [he]
  have hcomp := G.compressedOp_le j t minus a mn (fun ⟨z,hz',v,hv,he'⟩ =>
    hok ⟨z,hz.trans hz',v,hv,he'⟩) (G.schurWeight t) (G.level t)
    (fun i => sqrt_pos.mpr (G.siteWeight_pos _))
    (fun d i => by unfold level; positivity) (fun d i => (G.level_le t d i).trans hlo)
    (G.labelMatrix_level j t minus a) (G.labelMatrix_row ha j t minus a ha')
    (fun i hi => (G.level_sum_sq ha hw0 t i (mem_filter.mp hi).2).trans hsquare)
  change _ ≤ 3*m at hcomp
  exact hcomp.trans_eq (by dsimp [m,c]; ring)

theorem regular_bin_estimate {A C₂ : ℝ} (ha : G.Admissible A) (hW : 10 ≤ G.W)
    (hc : 0 < C₂) (j : ℕ) (a : ℕ → ℕ → ℂ) (f g : ℕ → ℂ)
    (hph : ∀ d q, ‖a d q‖ ≤ 1) (hf : ∀ n, 0 < n → ‖f n‖ ≤ 1) (hg : ∀ n, 0 < n → ‖g n‖ ≤ 1)
    (htrace : G.wordMoment j ≤ (G.K*(C₂*sqrt G.W)^G.J)^(2*⌊G.L⌋₊))
    (hwt : ∀ i : Fin G.M, let N := ⌊G.T j⌋₊
      (∑ t ∈ range N, let n : ℤ := blockSite t i.val
        if (degree G.Q n : ℝ) ≤ 400 * log G.L then G.siteWeight n else 0) ≤
          2 * (N : ℝ) * G.S)
    {R : ℕ} (hR : ∀ e ∈ G.binPairs j, G.h*e.2*e.1 ≤ R) (hN : G.M ≤ ⌊G.T j⌋₊) :
    ‖G.binCorrelation j a f g true‖ ≤
      12*exp 1*G.S/G.L*G.K*(max 3 C₂ * sqrt G.W)^G.J +
      (G.K/G.L*(5:ℝ)^(400*log G.L)*(8*G.W)^G.J) *
      (R/G.M + 2*(G.M:ℝ)/⌊G.T j⌋₊ + 1/G.T j + 2*exp (-(2*⌊G.L⌋₊ : ℕ) : ℝ)) := by
  have hL := zero_lt_one.trans_le ha.1
  have hK : 0 < G.K := exp_pos _
  have hw : 0 < G.W := by linarith
  have ht : 0 < G.T j := mul_pos ((exp_pos _).trans_le ha.2.1) (exp_pos _)
  have hc' : 0 < max 3 C₂ := hc.trans_le (le_max_right ..)
  have H := G.averaged_correlation j a f g hL (Nat.ceil_pos.mpr (exp_pos _)) hN hR
    (D := G.K/G.L*(5:ℝ)^(400*log G.L)*(8*G.W)^G.J) (by positivity) (by positivity)
    (fun n hn => G.cut_prefix_row ha hw j n hn a f g hph hf hg) ht hf hg hwt
    (fun s => G.exceptional_fraction j s _ (fun e => hph e.val.1 e.val.2) (by positivity) htrace)
    (fun t _ s => G.good_compression ha hW hc j t s _ (fun e => hph e.val.1 e.val.2))
  exact H.trans_eq (by ring)

end
end AllScalesEPSElliott.Stage2Graph.Data
