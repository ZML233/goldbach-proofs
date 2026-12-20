import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
import Conjectures.Erdos.P114.M0122
import Conjectures.Erdos.P114.M0213
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Conjectures.Erdos.P114.M0356
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
section
noncomputable section
namespace EHP
theorem power_difference_lower (n : ℕ) (hn : 0 < n) (r s : ℝ)
    (hr : 0 ≤ r) (hs : 0 ≤ s) :
    |r - s| * r ^ (n - 1) ≤ |r ^ n - s ^ n| := by
  let A := ∑ j ∈ Finset.range n, s ^ j * r ^ (n - 1 - j)
  have hnonneg : 0 ≤ A := Finset.sum_nonneg (fun j _ => mul_nonneg (pow_nonneg hs _) (pow_nonneg hr _))
  have hterm : r ^ (n - 1) ≤ A := by
    have H := Finset.single_le_sum (f := fun j => s ^ j * r ^ (n - 1 - j))
      (fun j _ => mul_nonneg (pow_nonneg hs _) (pow_nonneg hr _)) (Finset.mem_range.mpr hn)
    simpa only [pow_zero, Nat.sub_zero, one_mul] using H
  have he : A * (r - s) = r ^ n - s ^ n := by
    have H := geom_sum₂_mul s r n
    dsimp [A]
    linear_combination -H
  rw [← he, abs_mul, abs_of_nonneg hnonneg, mul_comm A]
  exact mul_le_mul_of_nonneg_left hterm (abs_nonneg _)
theorem power_distance_bound (n : ℕ) (hn : 2 ≤ n) (r s K : ℝ)
    (hr : 0 < r) (hs : 0 ≤ s)
    (he : |r ^ n - s ^ n| ≤ K * r ^ (n - 2)) :
    |r - s| * r ≤ K := by
  have H := (power_difference_lower n (by omega) r s hr.le hs).trans he
  have hp : 0 < r ^ (n - 2) := pow_pos hr _
  have hpow : r ^ (n - 1) = r * r ^ (n - 2) := by
    rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']
  rw [hpow, ← mul_assoc] at H
  exact (mul_le_mul_iff_left₀ hp).mp H
theorem power_scale_comparison (n : ℕ) (hn : 2 ≤ n) (r s K : ℝ)
    (hr : 0 < r) (hs : 0 ≤ s) (_hK : 0 ≤ K)
    (hlarge : 4 * K ≤ r ^ 2)
    (he : |r ^ n - s ^ n| ≤ K * r ^ (n - 2)) :
    0 < s ∧ r ≤ 2 * s ∧ s ≤ 2 * r ∧ |r - s| ≤ 2 * K / s := by
  have Hd := power_distance_bound n hn r s K hr hs he
  have hd : |r - s| ≤ r / 4 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
    apply (mul_le_mul_iff_left₀ hr).mp
    nlinarith
  have hab := abs_le.mp hd
  have hs0 : 0 < s := by linarith
  refine ⟨hs0, by linarith, by linarith, ?_⟩
  apply (le_div_iff₀ hs0).mpr
  have hsr : s ≤ 2 * r := by linarith
  have H := mul_le_mul_of_nonneg_left hsr (abs_nonneg (r - s))
  nlinarith
end EHP
end
end
section
noncomputable section
namespace EHP
theorem inverse_speed_error_from_product (r d V E : ℝ)
    (hr : 0 < r) (hV : 0 < V) (hE : 0 ≤ E) (hsmall : 2 * E ≤ V)
    (he : |r * d - V| ≤ E) :
    0 < d ∧ |1 / d - r / V| ≤ 2 * r * E / V ^ 2 := by
  have hab := abs_le.mp he
  have hrd : V ≤ 2 * (r * d) := by linarith
  have hd : 0 < d := by nlinarith
  refine ⟨hd, ?_⟩
  have hform : |1 / d - r / V| = |r * d - V| / (d * V) := by
    have H : 1 / d - r / V = -(r * d - V) / (d * V) := by
      field_simp
      ring
    rw [H, abs_div, abs_neg, abs_of_pos (mul_pos hd hV)]
  have hden : V ^ 2 / (2 * r) ≤ d * V := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * r)).mpr
    nlinarith [mul_le_mul_of_nonneg_right hrd hV.le]
  rw [hform]
  calc
    _ ≤ E / (d * V) := div_le_div_of_nonneg_right he (mul_pos hd hV).le
    _ ≤ E / (V ^ 2 / (2 * r)) :=
      div_le_div_of_nonneg_left hE (by positivity) hden
    _ = _ := by field_simp
theorem inverse_speed_error_power (n : ℕ) (hn : 2 ≤ n) (r s d K : ℝ)
    (hr : 0 < r) (hs : 0 ≤ s) (hK : 0 ≤ K) (hlarge : 4 * K ≤ r ^ 2)
    (he : |r ^ n - s ^ n| ≤ K * r ^ (n - 2))
    (hd : |r * d - (n : ℝ) * s ^ n| ≤ (n : ℝ) * K * r ^ (n - 2)) :
    0 < s ∧ 0 < d ∧
      |1 / d - 1 / ((n : ℝ) * s ^ (n - 1))| ≤
        ((2 : ℝ) ^ n + 2) * K / ((n : ℝ) * s ^ (n + 1)) := by
  obtain ⟨hs0, hrs, hsr, hdist⟩ := power_scale_comparison n hn r s K hr hs hK hlarge he
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnR : (n : ℝ) ≠ 0 := hn0.ne'
  have hsR : s ≠ 0 := hs0.ne'
  have hrpow : r ^ n = r ^ 2 * r ^ (n - 2) := by
    rw [← pow_add, Nat.add_sub_of_le hn]
  have hlow : 2 * K * r ^ (n - 2) ≤ s ^ n := by
    have H := (abs_le.mp he).2
    rw [hrpow] at H
    have H' := mul_le_mul_of_nonneg_right hlarge (pow_nonneg hr.le (n - 2))
    nlinarith [mul_nonneg hK (pow_nonneg hr.le (n - 2))]
  obtain ⟨hd0, herr⟩ := inverse_speed_error_from_product r d
    ((n : ℝ) * s ^ n) ((n : ℝ) * K * r ^ (n - 2)) hr (by positivity)
    (by positivity) (by nlinarith [mul_le_mul_of_nonneg_left hlow hn0.le]) hd
  have hshift : s / ((n : ℝ) * s ^ n) = 1 / ((n : ℝ) * s ^ (n - 1)) := by
    have hsn : s ^ n = s ^ (n - 1) * s := by
      rw [← pow_succ]; congr 1; omega
    rw [hsn]
    field_simp
  have hdist' : |r / ((n : ℝ) * s ^ n) - s / ((n : ℝ) * s ^ n)| ≤
      2 * K / ((n : ℝ) * s ^ (n + 1)) := by
    rw [← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < n * s ^ n)]
    calc
      _ ≤ (2 * K / s) / ((n : ℝ) * s ^ n) :=
        div_le_div_of_nonneg_right hdist (by positivity)
      _ = _ := by rw [pow_succ]; field_simp
  have hpowbound : r ^ (n - 1) ≤ (2 : ℝ) ^ (n - 1) * s ^ (n - 1) := by
    simpa only [mul_pow] using pow_le_pow_left₀ hr.le hrs (n - 1)
  have htail : 2 * r * ((n : ℝ) * K * r ^ (n - 2)) / ((n : ℝ) * s ^ n) ^ 2 ≤
      (2 : ℝ) ^ n * K / ((n : ℝ) * s ^ (n + 1)) := by
    have hrp : r * r ^ (n - 2) = r ^ (n - 1) := by
      rw [← pow_succ']; congr 1; omega
    have H := mul_le_mul_of_nonneg_left hpowbound (show 0 ≤ 2 * (n : ℝ) * K by positivity)
    have hnp : (2 : ℝ) ^ n = 2 * 2 ^ (n - 1) := by
      rw [← pow_succ']; congr 1; omega
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    rw [hnp]
    have hsn : s ^ n = s ^ (n - 1) * s := by
      rw [← pow_succ]; congr 1; omega
    have hsn1 : s ^ (n + 1) = s ^ (n - 1) * s ^ 2 := by
      rw [← pow_add]; congr 1; omega
    calc
      _ = (2 * (n : ℝ) * K * r ^ (n - 1)) *
          ((n : ℝ) * s ^ (n + 1)) := by rw [← hrp]; ring
      _ ≤ (2 * (n : ℝ) * K * ((2 : ℝ) ^ (n - 1) * s ^ (n - 1))) *
          ((n : ℝ) * s ^ (n + 1)) :=
        mul_le_mul_of_nonneg_right H (by positivity)
      _ = _ := by rw [hsn, hsn1]; ring
  refine ⟨hs0, hd0, ?_⟩
  rw [← hshift]
  calc
    _ ≤ |1 / d - r / ((n : ℝ) * s ^ n)| +
        |r / ((n : ℝ) * s ^ n) - s / ((n : ℝ) * s ^ n)| := abs_sub_le _ _ _
    _ ≤ (2 : ℝ) ^ n * K / ((n : ℝ) * s ^ (n + 1)) +
        2 * K / ((n : ℝ) * s ^ (n + 1)) := add_le_add (herr.trans htail) hdist'
    _ = _ := by ring
end EHP
end
end
section
noncomputable section
open Polynomial
namespace EHP
theorem norm_eval_le_on_ball (q : ℂ[X]) (d : ℕ) (hd : q.natDegree ≤ d)
    (C₀ B : ℝ) (hC : 0 ≤ C₀) (hB : 1 ≤ B)
    (hc : ∀ j ≤ d, ‖q.coeff j‖ ≤ C₀)
    (z : ℂ) (hz : ‖z‖ ≤ B) :
    ‖q.eval z‖ ≤ (d + 1 : ℝ) * C₀ * B ^ d := by
  rw [eval_eq_sum_range' (hd.trans_lt (Nat.lt_succ_self d))]
  calc
    _ ≤ ∑ j ∈ Finset.range (d + 1), ‖q.coeff j * z ^ j‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range (d + 1), C₀ * B ^ d := by
      apply Finset.sum_le_sum
      intro j hj
      have hjd : j ≤ d := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hj
      rw [norm_mul, norm_pow]
      exact mul_le_mul (hc j hjd)
        ((pow_le_pow_left₀ (norm_nonneg z) hz j).trans (pow_le_pow_right₀ hB hjd))
        (by positivity) hC
    _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add,
        Nat.cast_one]; ring
theorem monic_norm_eval_on_ball (p : ℂ[X]) (hp : p.Monic)
    (C₀ B : ℝ) (hC : 0 ≤ C₀) (hB : 1 ≤ B)
    (hc : ∀ j < p.natDegree, ‖p.coeff j‖ ≤ C₀)
    (z : ℂ) (hz : ‖z‖ ≤ B) :
    ‖p.eval z‖ ≤ (p.natDegree + 1 : ℝ) * (C₀ + 1) * B ^ p.natDegree := by
  apply norm_eval_le_on_ball p p.natDegree le_rfl (C₀ + 1) B (by positivity) hB
    (fun j hj => ?_) z hz
  rcases hj.eq_or_lt with he | he
  · rw [he, hp.coeff_natDegree, norm_one]
    linarith
  · exact (hc j he).trans (by linarith)
theorem inverse_derivative_norm_error (p : ℂ[X]) (hp : p.Monic)
    (hn : 2 ≤ p.natDegree) (hcenter : IsCentered p)
    (C₀ : ℝ) (hC : 0 ≤ C₀) (hc : ∀ j < p.natDegree, ‖p.coeff j‖ ≤ C₀)
    (z : ℂ) (hz : 1 ≤ ‖z‖)
    (hlarge : 4 * ((p.natDegree - 1 : ℝ) * C₀) ≤ ‖z‖ ^ 2)
    (s : ℝ) (hs : 0 ≤ s) (hspow : s ^ p.natDegree = ‖p.eval z‖) :
    0 < s ∧ 0 < ‖p.derivative.eval z‖ ∧
      |1 / ‖p.derivative.eval z‖ - 1 / ((p.natDegree : ℝ) * s ^ (p.natDegree - 1))| ≤
        ((2 : ℝ) ^ p.natDegree + 2) * ((p.natDegree - 1 : ℝ) * C₀) /
          ((p.natDegree : ℝ) * s ^ (p.natDegree + 1)) := by
  have hnR : (2 : ℝ) ≤ p.natDegree := by exact_mod_cast hn
  obtain ⟨H₁, H₂⟩ := centered_polynomial_tail_bounds p hp hn hcenter C₀ hC hc z hz
  apply inverse_speed_error_power p.natDegree hn ‖z‖ s ‖p.derivative.eval z‖
    ((p.natDegree - 1 : ℝ) * C₀) (by linarith) hs (mul_nonneg (by linarith) hC) hlarge
  · have H := abs_norm_sub_norm_le (z ^ p.natDegree) (p.eval z)
    rw [norm_pow, ← hspow, norm_sub_rev] at H
    exact H.trans H₁
  · have H := abs_norm_sub_norm_le (z * p.derivative.eval z)
      ((p.natDegree : ℂ) * p.eval z)
    simp only [norm_mul, Complex.norm_natCast, ← hspow] at H
    exact H.trans (by simpa only [mul_assoc] using H₂)
theorem inverse_derivative_error_outside_target (p : ℂ[X]) (hp : p.Monic)
    (hn : 2 ≤ p.natDegree) (hcenter : IsCentered p)
    (C₀ : ℝ) (hC : 0 ≤ C₀) (hc : ∀ j < p.natDegree, ‖p.coeff j‖ ≤ C₀)
    (w z : ℂ) (hw : (p.natDegree + 1 : ℝ) * (C₀ + 1) *
      (2 * ((p.natDegree - 1 : ℝ) * C₀) + 2) ^ p.natDegree < ‖w‖)
    (hz : p.eval z = w) (s : ℝ) (hs : 0 ≤ s) (hspow : s ^ p.natDegree = ‖w‖) :
    0 < s ∧ 0 < ‖p.derivative.eval z‖ ∧
      |1 / ‖p.derivative.eval z‖ - 1 / ((p.natDegree : ℝ) * s ^ (p.natDegree - 1))| ≤
        ((2 : ℝ) ^ p.natDegree + 2) * ((p.natDegree - 1 : ℝ) * C₀) /
          ((p.natDegree : ℝ) * s ^ (p.natDegree + 1)) := by
  have hnR : (2 : ℝ) ≤ p.natDegree := by exact_mod_cast hn
  let K := (p.natDegree - 1 : ℝ) * C₀
  have hK : 0 ≤ K := mul_nonneg (by linarith) hC
  have hr : 2 * K + 2 < ‖z‖ := by
    by_contra hnot
    have H := monic_norm_eval_on_ball p hp C₀ (2 * K + 2) hC (by linarith)
      hc z (le_of_not_gt hnot)
    rw [hz] at H
    exact (not_lt_of_ge H) hw
  apply inverse_derivative_norm_error p hp hn hcenter C₀ hC hc z (by linarith)
    (by change 4 * K ≤ ‖z‖ ^ 2; nlinarith) s hs
  rwa [hz]
end EHP
end
end
section
noncomputable section
open Polynomial MeasureTheory Set
open scoped Topology ENNReal NNReal Classical
namespace EHP
theorem inverseSpeed_uniform_error (p : ℂ[X]) (hp : p.Monic)
    (hn : 2 ≤ p.natDegree) (hcenter : IsCentered p)
    (C₀ : ℝ) (hC : 0 ≤ C₀) (hc : ∀ j < p.natDegree, ‖p.coeff j‖ ≤ C₀)
    (w : ℂ) (hw : (p.natDegree + 1 : ℝ) * (C₀ + 1) *
      (2 * ((p.natDegree - 1 : ℝ) * C₀) + 2) ^ p.natDegree < ‖w‖)
    (s : ℝ) (hs : 0 < s) (hspow : s ^ p.natDegree = ‖w‖) :
    w ∉ criticalValues p ∧ inverseSpeed p w < ⊤ ∧
      |(inverseSpeed p w).toReal - 1 / s ^ (p.natDegree - 1)| ≤
        ((2 : ℝ) ^ p.natDegree + 2) * ((p.natDegree - 1 : ℝ) * C₀) /
          s ^ (p.natDegree + 1) := by
  have hpos : 0 < p.natDegree := by omega
  have hnR : (p.natDegree : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hsR : s ≠ 0 := hs.ne'
  have H (z : ℂ) (hz : p.eval z = w) :=
    inverse_derivative_error_outside_target p hp hn hcenter C₀ hC hc w z hw hz s hs.le hspow
  have hregular : w ∉ criticalValues p := by
    rintro ⟨z, hz, he⟩
    have hnorm := (H z he).2.1
    change p.derivative.eval z = 0 at hz
    simp only [hz, norm_zero, lt_self_iff_false] at hnorm
  have hI : (p.eval ⁻¹' {w}).Finite := fiber_finite p hpos w
  let : Fintype (p.eval ⁻¹' {w}) := hI.fintype
  have hcard : Fintype.card (p.eval ⁻¹' {w}) = p.natDegree := by
    rw [Set.fintypeCard_eq_ncard]
    exact regular_fiber_ncard p hpos w hregular
  have hterm (z : p.eval ⁻¹' {w}) :
      ((‖p.derivative.eval z.1‖₊ : ℝ≥0∞)⁻¹) ≠ ⊤ := by
    apply ENNReal.inv_ne_top.mpr
    have hd := (H z.1 z.2).2.1.ne'
    simpa using (norm_ne_zero_iff.mp hd)
  have hfinite : inverseSpeed p w < ⊤ := by
    rw [inverseSpeed, tsum_fintype]
    exact ENNReal.sum_lt_top.mpr (fun z _ => (hterm z).lt_top)
  have hsum : (inverseSpeed p w).toReal =
      ∑ z : p.eval ⁻¹' {w}, 1 / ‖p.derivative.eval z.1‖ := by
    rw [inverseSpeed, tsum_fintype, ENNReal.toReal_sum (fun z _ => hterm z)]
    simp only [ENNReal.toReal_inv, ENNReal.coe_toReal, coe_nnNorm, one_div]
  refine ⟨hregular, hfinite, ?_⟩
  let b := 1 / ((p.natDegree : ℝ) * s ^ (p.natDegree - 1))
  let E := ((2 : ℝ) ^ p.natDegree + 2) * ((p.natDegree - 1 : ℝ) * C₀) /
    ((p.natDegree : ℝ) * s ^ (p.natDegree + 1))
  have hsumerr := (Finset.abs_sum_le_sum_abs
    (fun z : p.eval ⁻¹' {w} => 1 / ‖p.derivative.eval z.1‖ - b) Finset.univ).trans
    (Finset.sum_le_sum (fun z _ => (H z.1 z.2).2.2))
  have hb : (∑ _z : p.eval ⁻¹' {w}, b) = 1 / s ^ (p.natDegree - 1) := by
    simp only [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, b]
    field_simp
  have hE : (∑ _z : p.eval ⁻¹' {w}, E) =
      ((2 : ℝ) ^ p.natDegree + 2) * ((p.natDegree - 1 : ℝ) * C₀) / s ^ (p.natDegree + 1) := by
    simp only [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, E]
    field_simp
  rw [Finset.sum_sub_distrib, hb, ← hsum] at hsumerr
  exact hsumerr.trans_eq hE
end EHP
end
end
section
noncomputable section
open Polynomial MeasureTheory
open scoped ENNReal NNReal
namespace EHP
theorem inverseSpeed_uniform_rpow_error (p : ℂ[X]) (hp : p.Monic)
    (hn : 2 ≤ p.natDegree) (hcenter : IsCentered p)
    (C₀ : ℝ) (hC : 0 ≤ C₀) (hc : ∀ j < p.natDegree, ‖p.coeff j‖ ≤ C₀)
    (w : ℂ) (hw : (p.natDegree + 1 : ℝ) * (C₀ + 1) *
      (2 * ((p.natDegree - 1 : ℝ) * C₀) + 2) ^ p.natDegree < ‖w‖) :
    w ∉ criticalValues p ∧ inverseSpeed p w < ⊤ ∧
      |(inverseSpeed p w).toReal - ‖w‖ ^ ((p.natDegree : ℝ)⁻¹ - 1)| ≤
        (((2 : ℝ) ^ p.natDegree + 2) * ((p.natDegree - 1 : ℝ) * C₀)) *
          ‖w‖ ^ (-1 - (p.natDegree : ℝ)⁻¹) := by
  have hn0 : p.natDegree ≠ 0 := by omega
  have hnR : (p.natDegree : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  have hn1 : 1 ≤ p.natDegree := by omega
  have hnR2 : (2 : ℝ) ≤ p.natDegree := by exact_mod_cast hn
  have hK : 0 ≤ (p.natDegree - 1 : ℝ) * C₀ := mul_nonneg (by linarith) hC
  have hw0 : 0 < ‖w‖ := lt_of_le_of_lt (by positivity) hw
  let s := ‖w‖ ^ (p.natDegree : ℝ)⁻¹
  have hs : 0 < s := Real.rpow_pos_of_pos hw0 _
  have hspow : s ^ p.natDegree = ‖w‖ := Real.rpow_inv_natCast_pow hw0.le hn0
  obtain ⟨hr, hf, H⟩ := inverseSpeed_uniform_error p hp hn hcenter C₀ hC hc w hw s hs hspow
  refine ⟨hr, hf, ?_⟩
  have hm : 1 / s ^ (p.natDegree - 1) = ‖w‖ ^ ((p.natDegree : ℝ)⁻¹ - 1) := by
    rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg hs.le]
    dsimp only [s]
    rw [← Real.rpow_mul hw0.le]
    congr 1
    rw [Nat.cast_sub hn1, Nat.cast_one]
    field_simp
    ring
  have he : (s ^ (p.natDegree + 1))⁻¹ = ‖w‖ ^ (-1 - (p.natDegree : ℝ)⁻¹) := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg hs.le]
    dsimp only [s]
    rw [← Real.rpow_mul hw0.le]
    congr 1
    push_cast
    field_simp
    ring
  simpa only [hm, div_eq_mul_inv, he] using H
end EHP
end
end
section
noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal NNReal
namespace EHP
theorem power_tail_lintegral_le (μ : Measure ℂ) (C₀ : ℝ) (hC : 0 ≤ C₀)
    (hgrowth : ∀ r > 0, μ (closedBall 0 r) ≤ ENNReal.ofReal (C₀ * r))
    (x R : ℝ) (hx : 0 < x) (hR : 0 < R) :
    (∫⁻ w in {w : ℂ | R ≤ ‖w‖}, ENNReal.ofReal (‖w‖ ^ (-1 - x)) ∂μ) ≤
      ENNReal.ofReal (2 * C₀ * R ^ (-x) / (1 - (2 : ℝ) ^ (-x))) := by
  let A : ℕ → Set ℂ := fun k =>
    {w | (2 : ℝ) ^ k * R ≤ ‖w‖ ∧ ‖w‖ < 2 ^ (k + 1) * R}
  have hA (k : ℕ) : MeasurableSet (A k) :=
    (isClosed_le continuous_const continuous_norm).measurableSet.inter
      (isOpen_lt continuous_norm continuous_const).measurableSet
  have hcover : {w : ℂ | R ≤ ‖w‖} ⊆ ⋃ k, A k := by
    intro w hw
    obtain ⟨k, hk, hk'⟩ := exists_nat_pow_near
      ((le_div_iff₀ hR).mpr (by simpa using hw)) (by norm_num : (1 : ℝ) < 2)
    exact mem_iUnion.mpr ⟨k, (le_div_iff₀ hR).mp hk, (div_lt_iff₀ hR).mp hk'⟩
  let q : ℝ := 2 ^ (-x)
  have hq0 : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hterm (k : ℕ) :
      (∫⁻ w in A k, ENNReal.ofReal (‖w‖ ^ (-1 - x)) ∂μ) ≤
        ENNReal.ofReal (2 * C₀ * R ^ (-x) * q ^ k) := by
    have hrk : 0 < (2 : ℝ) ^ k * R := by positivity
    have hrk' : 0 < (2 : ℝ) ^ (k + 1) * R := by positivity
    calc
      (∫⁻ w in A k, ENNReal.ofReal (‖w‖ ^ (-1 - x)) ∂μ) ≤
          ∫⁻ _w in A k, ENNReal.ofReal (((2 : ℝ) ^ k * R) ^ (-1 - x)) ∂μ := by
        apply setLIntegral_mono' (hA k)
        intro w hw
        exact ENNReal.ofReal_le_ofReal
          (Real.rpow_le_rpow_of_nonpos hrk hw.1 (by linarith))
      _ ≤ ENNReal.ofReal (((2 : ℝ) ^ k * R) ^ (-1 - x)) *
          ENNReal.ofReal (C₀ * (2 ^ (k + 1) * R)) := by
        rw [setLIntegral_const]
        apply mul_le_mul_of_nonneg_left _ zero_le
        exact (measure_mono (fun w hw =>
          show w ∈ closedBall (0 : ℂ) (2 ^ (k + 1) * R) by
            simpa only [mem_closedBall, dist_zero_right] using hw.2.le)).trans
              (hgrowth _ hrk')
      _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hexp : -1 - x = -1 + (-x) := by ring
        rw [Real.mul_rpow (by positivity) hR.le, hexp,
          Real.rpow_add (by positivity : (0 : ℝ) < 2 ^ k),
          Real.rpow_add hR, Real.rpow_neg_one, Real.rpow_neg_one,
          ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2),
          mul_comm (k : ℝ) (-x), Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
          pow_succ]
        dsimp only [q]
        field_simp
  have hs : Summable (fun k : ℕ => 2 * C₀ * R ^ (-x) * q ^ k) :=
    (summable_geometric_of_abs_lt_one (by rwa [abs_of_pos hq0])).mul_left _
  calc
    (∫⁻ w in {w : ℂ | R ≤ ‖w‖}, ENNReal.ofReal (‖w‖ ^ (-1 - x)) ∂μ) ≤
        ∫⁻ w in ⋃ k, A k, ENNReal.ofReal (‖w‖ ^ (-1 - x)) ∂μ :=
      lintegral_mono_set hcover
    _ ≤ ∑' k, ∫⁻ w in A k, ENNReal.ofReal (‖w‖ ^ (-1 - x)) ∂μ :=
      lintegral_iUnion_le _ _
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (2 * C₀ * R ^ (-x) * q ^ k) :=
      tsum_le_tsum hterm
    _ = _ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs,
        tsum_mul_left, tsum_geometric_of_abs_lt_one (by rwa [abs_of_pos hq0])]
      rfl
end EHP
end
end
section
noncomputable section
open Polynomial MeasureTheory Set Metric
open scoped ENNReal NNReal
namespace EHP
theorem inverseSpeed_pair_rpow_error (p q : ℂ[X]) (hp : p.Monic) (hq : q.Monic)
    (hn : 2 ≤ p.natDegree) (hd : q.natDegree = p.natDegree)
    (hcp : IsCentered p) (hcq : IsCentered q)
    (C₀ : ℝ) (hC : 0 ≤ C₀)
    (hpc : ∀ j < p.natDegree, ‖p.coeff j‖ ≤ C₀)
    (hqc : ∀ j < q.natDegree, ‖q.coeff j‖ ≤ C₀)
    (w : ℂ) (hw : (p.natDegree + 1 : ℝ) * (C₀ + 1) *
      (2 * ((p.natDegree - 1 : ℝ) * C₀) + 2) ^ p.natDegree < ‖w‖) :
    |(inverseSpeed p w).toReal - (inverseSpeed q w).toReal| ≤
      2 * (((2 : ℝ) ^ p.natDegree + 2) * ((p.natDegree - 1 : ℝ) * C₀)) *
        ‖w‖ ^ (-1 - (p.natDegree : ℝ)⁻¹) := by
  have Hp := (inverseSpeed_uniform_rpow_error p hp hn hcp C₀ hC hpc w hw).2.2
  have Hq := (inverseSpeed_uniform_rpow_error q hq (by rwa [hd]) hcq C₀ hC hqc w
    (by simpa only [hd] using hw)).2.2
  rw [hd] at Hq
  calc
    |(inverseSpeed p w).toReal - (inverseSpeed q w).toReal| ≤
        |(inverseSpeed p w).toReal - ‖w‖ ^ ((p.natDegree : ℝ)⁻¹ - 1)| +
        |(inverseSpeed q w).toReal - ‖w‖ ^ ((p.natDegree : ℝ)⁻¹ - 1)| := by
      simpa only [abs_sub_comm (‖w‖ ^ ((p.natDegree : ℝ)⁻¹ - 1))] using
        abs_sub_le (inverseSpeed p w).toReal
          (‖w‖ ^ ((p.natDegree : ℝ)⁻¹ - 1)) (inverseSpeed q w).toReal
    _ ≤ _ := by linarith
theorem inverseSpeed_pair_circle_tail (p q : ℂ[X]) (hp : p.Monic) (hq : q.Monic)
    (hn : 2 ≤ p.natDegree) (hd : q.natDegree = p.natDegree)
    (hcp : IsCentered p) (hcq : IsCentered q)
    (C₀ : ℝ) (hC : 0 ≤ C₀)
    (hpc : ∀ j < p.natDegree, ‖p.coeff j‖ ≤ C₀)
    (hqc : ∀ j < q.natDegree, ‖q.coeff j‖ ≤ C₀)
    (a : ℂ) (ha : ‖a‖ = 1) (t : ℝ) (ht : t ≠ 0)
    (R : ℝ) (hR : 0 < R)
    (hlarge : (p.natDegree + 1 : ℝ) * (C₀ + 1) *
      (2 * ((p.natDegree - 1 : ℝ) * C₀) + 2) ^ p.natDegree < R) :
    (∫⁻ w in {w : ℂ | R ≤ ‖w‖},
      ENNReal.ofReal |(inverseSpeed p w).toReal - (inverseSpeed q w).toReal|
        ∂((μH[1] : Measure ℂ).restrict (circleThroughZero a t))) ≤
      ENNReal.ofReal (8 * Real.pi *
        (((2 : ℝ) ^ p.natDegree + 2) * ((p.natDegree - 1 : ℝ) * C₀)) *
        R ^ (-(p.natDegree : ℝ)⁻¹) / (1 - (2 : ℝ) ^ (-(p.natDegree : ℝ)⁻¹))) := by
  let K := ((2 : ℝ) ^ p.natDegree + 2) * ((p.natDegree - 1 : ℝ) * C₀)
  have hnR : (2 : ℝ) ≤ p.natDegree := by exact_mod_cast hn
  have hK : 0 ≤ K := mul_nonneg (by positivity) (mul_nonneg (by linarith) hC)
  have hx : 0 < (p.natDegree : ℝ)⁻¹ := inv_pos.mpr (by linarith)
  have H := power_tail_lintegral_le
    ((μH[1] : Measure ℂ).restrict (circleThroughZero a t))
    (2 * Real.pi) (by positivity) (circleThroughZero_measure_growth a ha t ht)
    (p.natDegree : ℝ)⁻¹ R hx hR
  calc
    (∫⁻ w in {w : ℂ | R ≤ ‖w‖},
      ENNReal.ofReal |(inverseSpeed p w).toReal - (inverseSpeed q w).toReal|
        ∂((μH[1] : Measure ℂ).restrict (circleThroughZero a t))) ≤
        ∫⁻ w in {w : ℂ | R ≤ ‖w‖},
          ENNReal.ofReal (2 * K) * ENNReal.ofReal (‖w‖ ^ (-1 - (p.natDegree : ℝ)⁻¹))
            ∂((μH[1] : Measure ℂ).restrict (circleThroughZero a t)) := by
      apply setLIntegral_mono' (isClosed_le continuous_const continuous_norm).measurableSet
      intro w hw
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal
        (inverseSpeed_pair_rpow_error p q hp hq hn hd hcp hcq C₀ hC hpc hqc w
          (hlarge.trans_le hw))
    _ ≤ ENNReal.ofReal (2 * K) *
        ENNReal.ofReal (2 * (2 * Real.pi) * R ^ (-(p.natDegree : ℝ)⁻¹) /
          (1 - (2 : ℝ) ^ (-(p.natDegree : ℝ)⁻¹))) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul_of_nonneg_left H zero_le
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      dsimp only [K]
      ring
end EHP
end
end
section
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace EHP
theorem abs_toReal_lintegral_sub_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f g : α → ℝ≥0∞)
    (hfm : AEMeasurable f μ) (hgm : AEMeasurable g μ)
    (hf : (∫⁻ z, f z ∂μ) ≠ ⊤) (hg : (∫⁻ z, g z ∂μ) ≠ ⊤) :
    |(∫⁻ z, f z ∂μ).toReal - (∫⁻ z, g z ∂μ).toReal| ≤
      (∫⁻ z, ENNReal.ofReal |(f z).toReal - (g z).toReal| ∂μ).toReal := by
  rw [← integral_toReal hfm (ae_lt_top' hfm hf),
    ← integral_toReal hgm (ae_lt_top' hgm hg),
    ← integral_sub (integrable_toReal_of_lintegral_ne_top hfm hf)
      (integrable_toReal_of_lintegral_ne_top hgm hg)]
  simpa only [Real.norm_eq_abs] using
    (norm_integral_le_lintegral_norm (μ := μ) (fun z => (f z).toReal - (g z).toReal))
end EHP
end
end
section
noncomputable section
open Polynomial MeasureTheory Set Metric
open scoped ENNReal NNReal ComplexConjugate
namespace EHP
theorem inverse_circleThroughZero_length_lt_top (p : ℂ[X]) (hn : 0 < p.natDegree)
    (a : ℂ) (ha : ‖a‖ = 1) (t : ℝ) (ht : t ≠ 0) :
    μH[1] (p.eval ⁻¹' circleThroughZero a t) < ⊤ := by
  rw [inverse_circleThroughZero_eq_lemniscate p a ha t ht]
  apply length_lt_top
  simpa only [natDegree_sub_C, natDegree_C_mul (Complex.ofReal_ne_zero.mpr ht)] using hn
theorem clippedCircleInverse_eq_preimage (p : ℂ[X]) (a : ℂ) (t R : ℝ) :
    clippedCircleInverse p a t R = p.eval ⁻¹' (closedBall 0 R ∩ circleThroughZero a t) := by
  ext z
  simp only [clippedCircleInverse, mem_ofPred_eq, mem_preimage, mem_inter_iff,
    mem_closedBall, dist_zero_right, and_comm]
theorem inverse_circleThroughZero_length_split (p : ℂ[X]) (hn : 0 < p.natDegree)
    (a : ℂ) (ha : ‖a‖ = 1) (t : ℝ) (ht : t ≠ 0) (R : ℝ) :
    (μH[1] (p.eval ⁻¹' circleThroughZero a t)).toReal =
      (μH[1] (clippedCircleInverse p a t R)).toReal +
      (μH[1] (p.eval ⁻¹' ((closedBall 0 R)ᶜ ∩ circleThroughZero a t))).toReal := by
  let S := p.eval ⁻¹' circleThroughZero a t
  let A := p.eval ⁻¹' closedBall (0 : ℂ) R
  have hfinite : μH[1] S < ⊤ := inverse_circleThroughZero_length_lt_top p hn a ha t ht
  have hA : MeasurableSet A := p.continuous.measurable isClosed_closedBall.measurableSet
  have H := measure_inter_add_sdiff (μ := μH[1]) S hA
  have h₁ : μH[1] (S ∩ A) ≠ ⊤ := ((measure_mono inter_subset_left).trans_lt hfinite).ne
  have h₂ : μH[1] (S \ A) ≠ ⊤ := ((measure_mono sdiff_subset).trans_lt hfinite).ne
  have he₁ : S ∩ A = clippedCircleInverse p a t R := by
    rw [clippedCircleInverse_eq_preimage]
    ext z
    exact and_comm
  have he₂ : S \ A = p.eval ⁻¹' ((closedBall 0 R)ᶜ ∩ circleThroughZero a t) := by
    ext z
    exact and_comm
  have Hr := congrArg ENNReal.toReal H
  rw [ENNReal.toReal_add h₁ h₂, he₁, he₂] at Hr
  exact Hr.symm
theorem circle_tail_length_difference_le (p q : ℂ[X]) (hp : p.Monic) (hq : q.Monic)
    (hn : 2 ≤ p.natDegree) (hd : q.natDegree = p.natDegree)
    (hcp : IsCentered p) (hcq : IsCentered q)
    (C₀ : ℝ) (hC : 0 ≤ C₀)
    (hpc : ∀ j < p.natDegree, ‖p.coeff j‖ ≤ C₀)
    (hqc : ∀ j < q.natDegree, ‖q.coeff j‖ ≤ C₀)
    (a : ℂ) (ha : ‖a‖ = 1) (t : ℝ) (ht : t ≠ 0)
    (R : ℝ) (hR : 0 < R)
    (hlarge : (p.natDegree + 1 : ℝ) * (C₀ + 1) *
      (2 * ((p.natDegree - 1 : ℝ) * C₀) + 2) ^ p.natDegree < R) :
    |(μH[1] (p.eval ⁻¹' ((closedBall 0 R)ᶜ ∩ circleThroughZero a t))).toReal -
      (μH[1] (q.eval ⁻¹' ((closedBall 0 R)ᶜ ∩ circleThroughZero a t))).toReal| ≤
      8 * Real.pi * (((2 : ℝ) ^ p.natDegree + 2) * ((p.natDegree - 1 : ℝ) * C₀)) *
        R ^ (-(p.natDegree : ℝ)⁻¹) / (1 - (2 : ℝ) ^ (-(p.natDegree : ℝ)⁻¹)) := by
  have hnp : 0 < p.natDegree := by omega
  have hnq : 0 < q.natDegree := by rwa [hd]
  let S := (closedBall (0 : ℂ) R)ᶜ ∩ circleThroughZero a t
  let μ := (μH[1] : Measure ℂ).restrict S
  have hclosed : MeasurableSet (closedBall (0 : ℂ) R) := isClosed_closedBall.measurableSet
  have hpint : μH[1] (p.eval ⁻¹' S) = ∫⁻ w, inverseSpeed p w ∂μ :=
    inverse_length_compact_inter p hnp _ (isCompact_circleThroughZero a ha t ht)
      (circleThroughZero_length_lt_top a ha t ht) _ hclosed.compl
  have hqint : μH[1] (q.eval ⁻¹' S) = ∫⁻ w, inverseSpeed q w ∂μ :=
    inverse_length_compact_inter q hnq _ (isCompact_circleThroughZero a ha t ht)
      (circleThroughZero_length_lt_top a ha t ht) _ hclosed.compl
  have hpf : (∫⁻ w, inverseSpeed p w ∂μ) ≠ ⊤ := by
    rw [← hpint]
    exact ((measure_mono (preimage_mono inter_subset_right)).trans_lt
      (inverse_circleThroughZero_length_lt_top p hnp a ha t ht)).ne
  have hqf : (∫⁻ w, inverseSpeed q w ∂μ) ≠ ⊤ := by
    rw [← hqint]
    exact ((measure_mono (preimage_mono inter_subset_right)).trans_lt
      (inverse_circleThroughZero_length_lt_top q hnq a ha t ht)).ne
  have H := abs_toReal_lintegral_sub_le μ (inverseSpeed p) (inverseSpeed q)
    (inverseSpeed_measurable p hnp).aemeasurable (inverseSpeed_measurable q hnq).aemeasurable hpf hqf
  have Hinter : (∫⁻ w, ENNReal.ofReal
      |(inverseSpeed p w).toReal - (inverseSpeed q w).toReal| ∂μ) ≤
      ∫⁻ w in {w : ℂ | R ≤ ‖w‖}, ENNReal.ofReal
        |(inverseSpeed p w).toReal - (inverseSpeed q w).toReal|
          ∂((μH[1] : Measure ℂ).restrict (circleThroughZero a t)) := by
    change (∫⁻ w in S, _ ∂(μH[1] : Measure ℂ)) ≤ _
    rw [show S = (closedBall (0 : ℂ) R)ᶜ ∩ circleThroughZero a t from rfl,
      ← Measure.restrict_restrict hclosed.compl]
    apply lintegral_mono_set
    intro w hw
    exact (lt_of_not_ge (by simpa only [mem_compl_iff, mem_closedBall, dist_zero_right] using hw)).le
  have Hbound := Hinter.trans
    (inverseSpeed_pair_circle_tail p q hp hq hn hd hcp hcq C₀ hC hpc hqc a ha t ht R hR hlarge)
  have Hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top Hbound
  rw [ENNReal.toReal_ofReal] at Hreal
  · simpa only [← hpint, ← hqint, S] using H.trans Hreal
  · have hnR : (2 : ℝ) ≤ p.natDegree := by exact_mod_cast hn
    have hx : 0 < (p.natDegree : ℝ)⁻¹ := inv_pos.mpr (by linarith)
    have hden : 0 < 1 - (2 : ℝ) ^ (-(p.natDegree : ℝ)⁻¹) :=
      sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hx))
    have hK : 0 ≤ (p.natDegree - 1 : ℝ) * C₀ := mul_nonneg (by linarith) hC
    positivity
end EHP
end
end
