import Conjectures.BrownianBuriedPoints.Exposed.MultiBallLoop
import Conjectures.BrownianBuriedPoints.Exposed.MeanWiggly
import Mathlib.Analysis.Real.Pi.Bounds

namespace Conjectures.BrownianBuriedPoints.ExposedMeanWigglyBM

noncomputable section

open MeasureTheory ProbabilityTheory Set Topology
open Conjectures.BrownianBuriedPoints.ExcursionsBrownianBase
open Conjectures.BrownianBuriedPoints.ExcursionsGridLoop
open Conjectures.BrownianBuriedPoints.ExcursionsPosLoop
open Conjectures.BrownianBuriedPoints.ExposedMultiBall
open Conjectures.BrownianBuriedPoints.ExposedMeanWiggly
open scoped ENNReal NNReal Classical

/-! ### Part 1: Quantized directions, dyadic spatial grids, and nested ancestors -/

def βVal (B : ℕ) : ℝ := (2 : ℝ) ^ (-(B : ℤ))

def Qdir (B : ℕ) : ℕ := 2 ^ (B + 4)

def Mballs (B : ℕ) : ℕ := 2 ^ (B - 14)

def scaleR (k : ℤ) : ℝ := (2 : ℝ) ^ (-k)

def gridStep (B : ℕ) (k : ℤ) : ℝ := βVal B * scaleR k

lemma βVal_pos (B : ℕ) : 0 < βVal B := by unfold βVal; positivity

lemma βVal_le_inv_1048576 {B : ℕ} (hB : 20 ≤ B) : βVal B ≤ (2 : ℝ) ^ (-20 : ℤ) := by
  unfold βVal
  exact zpow_le_zpow_right₀ (by norm_num) (by omega)

lemma βVal_le_sixteenth {B : ℕ} (hB : 20 ≤ B) : βVal B ≤ 1 / 16 := by
  have h1 := βVal_le_inv_1048576 hB
  have h2 : (2 : ℝ) ^ (-20 : ℤ) ≤ 1 / 16 := by norm_num
  exact h1.trans h2

lemma scaleR_pos (k : ℤ) : 0 < scaleR k := by unfold scaleR; positivity

lemma gridStep_pos (B : ℕ) (k : ℤ) : 0 < gridStep B k :=
  mul_pos (βVal_pos B) (scaleR_pos k)

lemma Qdir_pos (B : ℕ) : 0 < Qdir B := by unfold Qdir; positivity

lemma Mballs_pos (B : ℕ) : 0 < Mballs B := by unfold Mballs; positivity

def dirVec (B : ℕ) (j : Fin (Qdir B)) : ℂ :=
  Complex.exp ((((2 * Real.pi * (j.1 : ℝ) / (Qdir B : ℝ)) : ℝ) : ℂ) * Complex.I)

lemma norm_dirVec (B : ℕ) (j : Fin (Qdir B)) : ‖dirVec B j‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private lemma norm_exp_mul_I_sub_le (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ ≤ |a - b| := by
  have hfac : Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I) =
      Complex.exp ((b : ℂ) * Complex.I) * (Complex.exp (((a - b : ℝ) : ℂ) * Complex.I) - 1) := by
    have hexp_sum : Complex.exp ((b : ℂ) * Complex.I) * Complex.exp (((a - b : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((a : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; rw [Complex.ofReal_sub]; ring
    rw [mul_sub, mul_one, hexp_sum]
  rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  set t : ℝ := a - b
  have hsq : ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ^ 2 ≤ t ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hre : (Complex.exp ((t : ℂ) * Complex.I) - 1).re = Real.cos t - 1 := by
      simp [Complex.exp_ofReal_mul_I_re]
    have him : (Complex.exp ((t : ℂ) * Complex.I) - 1).im = Real.sin t := by
      simp [Complex.exp_ofReal_mul_I_im]
    rw [hre, him]
    have htrig : (Real.cos t - 1) * (Real.cos t - 1) + Real.sin t * Real.sin t =
        4 * (Real.sin (t / 2)) ^ 2 := by
      have hsc : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq t
      have hdouble : Real.cos t = 1 - 2 * (Real.sin (t / 2)) ^ 2 := by
        have h1 := Real.cos_two_mul' (t / 2)
        have h2 : 2 * (t / 2) = t := by ring
        rw [h2] at h1
        have h3 := Real.cos_sq_add_sin_sq (t / 2)
        linarith
      nlinarith
    rw [htrig]
    have hsin : |Real.sin (t / 2)| ≤ |t / 2| := Real.abs_sin_le_abs
    have hsin2 : (Real.sin (t / 2)) ^ 2 ≤ (t / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (t / 2)), ← sq_abs (t / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
    nlinarith
  have hsq' : ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ^ 2 ≤ |t| ^ 2 := by
    rwa [sq_abs]
  nlinarith [norm_nonneg (Complex.exp ((t : ℂ) * Complex.I) - 1), abs_nonneg t]

lemma exists_dirVec_close (B : ℕ) {e : ℂ} (he : ‖e‖ = 1) :
    ∃ j : Fin (Qdir B), ‖e - dirVec B j‖ ≤ βVal B / 2 := by
  have hexp_arg : Complex.exp ((Complex.arg e : ℂ) * Complex.I) = e := by
    have h := Complex.norm_mul_exp_arg_mul_I e
    rw [he, Complex.ofReal_one, one_mul] at h
    exact h
  set θ : ℝ := if 0 ≤ Complex.arg e then Complex.arg e else Complex.arg e + 2 * Real.pi
  have hθ_lo : 0 ≤ θ := by
    dsimp only [θ]
    split_ifs with h
    · exact h
    · linarith [Complex.neg_pi_lt_arg e]
  have hθ_hi : θ ≤ 2 * Real.pi := by
    dsimp only [θ]
    split_ifs with h
    · linarith [Complex.arg_le_pi e, Real.pi_pos]
    · push Not at h; linarith [Real.pi_pos]
  have hexp_θ : Complex.exp ((θ : ℂ) * Complex.I) = e := by
    dsimp only [θ]
    split_ifs with h
    · exact hexp_arg
    · rw [Complex.ofReal_add, add_mul, Complex.exp_add]
      have h2pi : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
        push_cast; exact Complex.exp_two_pi_mul_I
      rw [h2pi, mul_one, hexp_arg]
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hQ_pos : (0 : ℝ) < (Qdir B : ℝ) := by exact_mod_cast Qdir_pos B
  set m : ℕ := Nat.floor ((θ / (2 * Real.pi)) * (Qdir B : ℝ))
  by_cases hm : m < Qdir B
  · refine ⟨⟨m, hm⟩, ?_⟩
    rw [← hexp_θ]
    have h1 := norm_exp_mul_I_sub_le θ (2 * Real.pi * (m : ℝ) / (Qdir B : ℝ))
    have hfl1 : (m : ℝ) ≤ (θ / (2 * Real.pi)) * (Qdir B : ℝ) :=
      Nat.floor_le (mul_nonneg (div_nonneg hθ_lo h2pi_pos.le) hQ_pos.le)
    have hfl2 : (θ / (2 * Real.pi)) * (Qdir B : ℝ) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have habs : |θ - 2 * Real.pi * (m : ℝ) / (Qdir B : ℝ)| ≤ 2 * Real.pi / (Qdir B : ℝ) := by
      rw [abs_le]
      have ha1 : 2 * Real.pi * (m : ℝ) / (Qdir B : ℝ) ≤ θ := by
        rw [div_le_iff₀ hQ_pos]
        have := mul_le_mul_of_nonneg_left hfl1 h2pi_pos.le
        have heq : 2 * Real.pi * (θ / (2 * Real.pi) * (Qdir B : ℝ)) = θ * (Qdir B : ℝ) := by
          field_simp [h2pi_pos.ne']
        linarith
      have ha2 : θ - 2 * Real.pi * (m : ℝ) / (Qdir B : ℝ) ≤ 2 * Real.pi / (Qdir B : ℝ) := by
        have := mul_lt_mul_of_pos_left hfl2 h2pi_pos
        have heq : 2 * Real.pi * (θ / (2 * Real.pi) * (Qdir B : ℝ)) = θ * (Qdir B : ℝ) := by
          field_simp [h2pi_pos.ne']
        rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hQ_pos]
        linarith
      constructor <;> linarith [div_pos h2pi_pos hQ_pos]
    have hbd : 2 * Real.pi / (Qdir B : ℝ) ≤ βVal B / 2 := by
      unfold Qdir βVal
      rw [zpow_neg, zpow_natCast, div_eq_mul_inv, div_eq_mul_inv, Nat.cast_pow, Nat.cast_ofNat,
        pow_add]
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
      have hpi : Real.pi < 4 := Real.pi_lt_four
      rw [mul_inv, ← mul_assoc]
      have h16 : (2 * Real.pi) * ((2 : ℝ) ^ 4)⁻¹ ≤ 2⁻¹ := by norm_num; linarith
      have hcomm : (2 * Real.pi) * ((2 : ℝ) ^ B)⁻¹ * ((2 : ℝ) ^ 4)⁻¹ =
          ((2 * Real.pi) * ((2 : ℝ) ^ 4)⁻¹) * ((2 : ℝ) ^ B)⁻¹ := by ring
      rw [hcomm]
      have hcomm2 : ((2 : ℝ) ^ B)⁻¹ * 2⁻¹ = 2⁻¹ * ((2 : ℝ) ^ B)⁻¹ := mul_comm _ _
      rw [hcomm2]
      exact mul_le_mul_of_nonneg_right h16 (inv_nonneg.mpr hpow_pos.le)
    exact h1.trans (habs.trans hbd)
  · refine ⟨⟨0, Qdir_pos B⟩, ?_⟩
    have hm_ge : (Qdir B : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_of_not_gt hm
    have hfl1 : (m : ℝ) ≤ (θ / (2 * Real.pi)) * (Qdir B : ℝ) :=
      Nat.floor_le (mul_nonneg (div_nonneg hθ_lo h2pi_pos.le) hQ_pos.le)
    have hθ_eq : θ = 2 * Real.pi := by
      have hge : 2 * Real.pi ≤ θ := by
        have h1 : (Qdir B : ℝ) ≤ (θ / (2 * Real.pi)) * (Qdir B : ℝ) := hm_ge.trans hfl1
        have h2 : 1 ≤ θ / (2 * Real.pi) := by nlinarith
        exact (one_le_div h2pi_pos).mp h2
      linarith
    have he1 : e = 1 := by
      rw [← hexp_θ, hθ_eq]; push_cast; exact Complex.exp_two_pi_mul_I
    have hd0 : dirVec B ⟨0, Qdir_pos B⟩ = 1 := by simp [dirVec]
    rw [he1, hd0, sub_self, norm_zero]
    exact half_pos (βVal_pos B) |>.le

def gridPair (B : ℕ) (k : ℤ) (x : ℂ) : ℤ × ℤ :=
  (Int.floor (x.re / gridStep B k), Int.floor (x.im / gridStep B k))

def gridPt (B : ℕ) (k : ℤ) (g : ℤ × ℤ) : ℂ :=
  ((g.1 : ℝ) * gridStep B k : ℂ) + ((g.2 : ℝ) * gridStep B k : ℂ) * Complex.I

def ancestorGrid (k N : ℤ) (gN : ℤ × ℤ) : ℤ × ℤ :=
  (gN.1 / ((2 ^ (N - k).toNat : ℕ) : ℤ), gN.2 / ((2 ^ (N - k).toNat : ℕ) : ℤ))

private lemma int_floor_div_natCast_eq (a : ℝ) {d : ℕ} (hd : 0 < d) :
    Int.floor (a / (d : ℝ)) = Int.floor a / (d : ℤ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hd_zpos : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd
  set q : ℤ := Int.floor a / (d : ℤ)
  set r : ℤ := Int.floor a % (d : ℤ)
  have hdiv : (d : ℤ) * q + r = Int.floor a := Int.mul_ediv_add_emod (Int.floor a) (d : ℤ)
  have hr0 : 0 ≤ r := Int.emod_nonneg _ hd_zpos.ne'
  have hrd : r < (d : ℤ) := Int.emod_lt_of_pos _ hd_zpos
  rw [Int.floor_eq_iff]
  constructor
  · rw [le_div_iff₀ hd_pos]
    have h1 : (q : ℝ) * (d : ℝ) ≤ (Int.floor a : ℝ) := by
      have : (d : ℤ) * q ≤ Int.floor a := by omega
      have h2 : (((d : ℤ) * q : ℤ) : ℝ) ≤ (Int.floor a : ℝ) := by exact_mod_cast this
      push_cast at h2; linarith
    exact h1.trans (Int.floor_le a)
  · rw [div_lt_iff₀ hd_pos]
    have h1 : (Int.floor a : ℝ) + 1 ≤ ((q : ℝ) + 1) * (d : ℝ) := by
      have : Int.floor a + 1 ≤ (q + 1) * (d : ℤ) := by
        have : (q + 1) * (d : ℤ) = (d : ℤ) * q + (d : ℤ) := by ring
        omega
      have h2 : ((Int.floor a + 1 : ℤ) : ℝ) ≤ (((q + 1) * (d : ℤ) : ℤ) : ℝ) := by exact_mod_cast this
      push_cast at h2; linarith
    exact (Int.lt_floor_add_one a).trans_le h1

lemma gridStep_eq_pow_mul {B : ℕ} {k N : ℤ} (hkN : k ≤ N) :
    gridStep B k = ((2 ^ (N - k).toNat : ℕ) : ℝ) * gridStep B N := by
  unfold gridStep scaleR
  have hsub : ((N - k).toNat : ℤ) = N - k := Int.toNat_of_nonneg (sub_nonneg.mpr hkN)
  have hpow : (((2 ^ (N - k).toNat : ℕ) : ℝ)) = (2 : ℝ) ^ (N - k) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, hsub]
  rw [hpow]
  have hmul : (2 : ℝ) ^ (N - k) * (2 : ℝ) ^ (-N) = (2 : ℝ) ^ (-k) := by
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1; ring
  calc βVal B * (2 : ℝ) ^ (-k)
      = βVal B * ((2 : ℝ) ^ (N - k) * (2 : ℝ) ^ (-N)) := by rw [hmul]
    _ = (2 : ℝ) ^ (N - k) * (βVal B * (2 : ℝ) ^ (-N)) := by ring

lemma gridPair_eq_ancestorGrid {B : ℕ} {k N : ℤ} (hkN : k ≤ N) (x : ℂ) :
    gridPair B k x = ancestorGrid k N (gridPair B N x) := by
  have hd_pos : 0 < 2 ^ (N - k).toNat := by positivity
  have hstep := gridStep_eq_pow_mul (B := B) hkN
  have hdiv_re : x.re / gridStep B k = (x.re / gridStep B N) / ((2 ^ (N - k).toNat : ℕ) : ℝ) := by
    rw [hstep, div_div, mul_comm]
  have hdiv_im : x.im / gridStep B k = (x.im / gridStep B N) / ((2 ^ (N - k).toNat : ℕ) : ℝ) := by
    rw [hstep, div_div, mul_comm]
  unfold gridPair ancestorGrid
  rw [hdiv_re, hdiv_im, int_floor_div_natCast_eq _ hd_pos, int_floor_div_natCast_eq _ hd_pos]

lemma norm_sub_gridPt_le (B : ℕ) (k : ℤ) (x : ℂ) :
    ‖x - gridPt B k (gridPair B k x)‖ ≤ 2 * gridStep B k := by
  have hh := gridStep_pos B k
  have hre : |(x - gridPt B k (gridPair B k x)).re| ≤ gridStep B k := by
    have h1 : (x - gridPt B k (gridPair B k x)).re =
        x.re - (Int.floor (x.re / gridStep B k) : ℝ) * gridStep B k := by
      simp [gridPt, gridPair]
    rw [h1, abs_le]
    have hf1 : (Int.floor (x.re / gridStep B k) : ℝ) * gridStep B k ≤ x.re :=
      (le_div_iff₀ hh).mp (Int.floor_le _)
    have hf2 : x.re < ((Int.floor (x.re / gridStep B k) : ℝ) + 1) * gridStep B k :=
      (div_lt_iff₀ hh).mp (Int.lt_floor_add_one _)
    constructor <;> linarith
  have him : |(x - gridPt B k (gridPair B k x)).im| ≤ gridStep B k := by
    have h1 : (x - gridPt B k (gridPair B k x)).im =
        x.im - (Int.floor (x.im / gridStep B k) : ℝ) * gridStep B k := by
      simp [gridPt, gridPair]
    rw [h1, abs_le]
    have hf1 : (Int.floor (x.im / gridStep B k) : ℝ) * gridStep B k ≤ x.im :=
      (le_div_iff₀ hh).mp (Int.floor_le _)
    have hf2 : x.im < ((Int.floor (x.im / gridStep B k) : ℝ) + 1) * gridStep B k :=
      (div_lt_iff₀ hh).mp (Int.lt_floor_add_one _)
    constructor <;> linarith
  exact (complex_norm_le_abs_re_add_abs_im _).trans (by linarith)

lemma norm_gridPt_ancestor_sub_le {B : ℕ} {k N : ℤ} (hkN : k ≤ N) (gN : ℤ × ℤ) :
    ‖gridPt B k (ancestorGrid k N gN) - gridPt B N gN‖ ≤ 2 * gridStep B k := by
  set d : ℕ := 2 ^ (N - k).toNat
  have hd_pos : 0 < d := by positivity
  have hd_zpos : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd_pos
  have hstep : gridStep B k = (d : ℝ) * gridStep B N := gridStep_eq_pow_mul hkN
  have hcoord : ∀ a : ℤ, |((a / (d : ℤ) : ℤ) : ℝ) * gridStep B k - (a : ℝ) * gridStep B N| ≤
      gridStep B k := fun a => by
    have hdiv : (d : ℤ) * (a / (d : ℤ)) + a % (d : ℤ) = a := Int.mul_ediv_add_emod a (d : ℤ)
    have hr0 : 0 ≤ a % (d : ℤ) := Int.emod_nonneg _ hd_zpos.ne'
    have hrd : a % (d : ℤ) < (d : ℤ) := Int.emod_lt_of_pos _ hd_zpos
    have hdiff : ((a / (d : ℤ) : ℤ) : ℝ) * gridStep B k - (a : ℝ) * gridStep B N =
        -(((a % (d : ℤ) : ℤ) : ℝ) * gridStep B N) := by
      rw [hstep]
      have hcast : ((d : ℤ) : ℝ) * ((a / (d : ℤ) : ℤ) : ℝ) + ((a % (d : ℤ) : ℤ) : ℝ) = (a : ℝ) := by
        exact_mod_cast hdiv
      push_cast at hcast
      linear_combination hcast * gridStep B N
    rw [hdiff, abs_neg, abs_mul, abs_of_nonneg (by exact_mod_cast hr0),
      abs_of_pos (gridStep_pos B N), hstep]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hrd.le) (gridStep_pos B N).le
  have hre : |(gridPt B k (ancestorGrid k N gN) - gridPt B N gN).re| ≤ gridStep B k := by
    have h1 : (gridPt B k (ancestorGrid k N gN) - gridPt B N gN).re =
        (((gN.1 / (d : ℤ) : ℤ) : ℝ) * gridStep B k - (gN.1 : ℝ) * gridStep B N) := by
      simp [gridPt, ancestorGrid, d]
    rw [h1]; exact hcoord gN.1
  have him : |(gridPt B k (ancestorGrid k N gN) - gridPt B N gN).im| ≤ gridStep B k := by
    have h1 : (gridPt B k (ancestorGrid k N gN) - gridPt B N gN).im =
        (((gN.2 / (d : ℤ) : ℤ) : ℝ) * gridStep B k - (gN.2 : ℝ) * gridStep B N) := by
      simp [gridPt, ancestorGrid, d]
    rw [h1]; exact hcoord gN.2
  exact (complex_norm_le_abs_re_add_abs_im _).trans (by linarith)

/-! ### Part 2: Balls along quantized rays and annulus disjointness -/

def ballCenter (B : ℕ) (k : ℤ) (g : ℤ × ℤ) (j : Fin (Qdir B)) (m : Fin (Mballs B)) : ℂ :=
  gridPt B k g +
    (((scaleR k / 4 + (m.1 : ℝ) * (4096 * gridStep B k)) : ℝ) : ℂ) * dirVec B j

def ballSpecOf (B : ℕ) (k : ℤ) (g : ℤ × ℤ) (j : Fin (Qdir B)) (m : Fin (Mballs B)) : BallSpec where
  c := ballCenter B k g j m
  r_in := 7 * gridStep B k
  r_mid := 8 * gridStep B k
  r_out := 1536 * gridStep B k
  ρ := 64 * gridStep B k
  hr_in := by linarith [gridStep_pos B k]
  hgap := by linarith [gridStep_pos B k]
  hρ_pos := by linarith [gridStep_pos B k]
  hstay := by linarith [gridStep_pos B k]

lemma ray_offset_lt_half {B : ℕ} (hB : 20 ≤ B) (k : ℤ) (m : Fin (Mballs B)) :
    scaleR k / 4 + (m.1 : ℝ) * (4096 * gridStep B k) < scaleR k / 2 := by
  have hm : (m.1 : ℝ) < (Mballs B : ℝ) := by exact_mod_cast m.2
  have hMB : (Mballs B : ℝ) * (4096 * βVal B) = 1 / 4 := by
    unfold Mballs βVal
    rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast]
    have h4096 : (4096 : ℝ) = (2 : ℝ) ^ (12 : ℤ) := by norm_num
    rw [h4096, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    have hexp : ((B - 14 : ℕ) : ℤ) + (12 + -(B : ℤ)) = -2 := by omega
    rw [hexp]; norm_num
  have h1 : (m.1 : ℝ) * (4096 * gridStep B k) < (1 / 4) * scaleR k := by
    unfold gridStep
    have hlt := mul_lt_mul_of_pos_right hm (mul_pos (by norm_num : (0 : ℝ) < 4096) (βVal_pos B))
    rw [hMB] at hlt
    have hmul := mul_lt_mul_of_pos_right hlt (scaleR_pos k)
    linarith
  linarith

lemma ballSpec_annulus {B : ℕ} (hB : 20 ≤ B) {k N : ℤ} (hkN : k ≤ N)
    (gN : ℤ × ℤ) (j : Fin (Qdir B)) (m : Fin (Mballs B))
    {z : ℂ} (hz : z ∈ Metric.closedBall (ballCenter B k (ancestorGrid k N gN) j m) (1536 * gridStep B k)) :
    (3 / 16) * scaleR k < ‖z - gridPt B N gN‖ ∧ ‖z - gridPt B N gN‖ < (9 / 16) * scaleR k := by
  set pN := gridPt B N gN
  set pk := gridPt B k (ancestorGrid k N gN)
  set s : ℝ := scaleR k / 4 + (m.1 : ℝ) * (4096 * gridStep B k)
  have hs_lo : scaleR k / 4 ≤ s := by
    dsimp only [s]; linarith [mul_nonneg (Nat.cast_nonneg m.1) (by linarith [gridStep_pos B k] : 0 ≤ 4096 * gridStep B k)]
  have hs_hi : s < scaleR k / 2 := ray_offset_lt_half hB k m
  have hs_pos : 0 < s := lt_of_lt_of_le (by linarith [scaleR_pos k]) hs_lo
  have hpk : ‖pk - pN‖ ≤ 2 * gridStep B k := norm_gridPt_ancestor_sub_le hkN gN
  have hz_c : ‖z - ballCenter B k (ancestorGrid k N gN) j m‖ ≤ 1536 * gridStep B k := by
    rwa [Metric.mem_closedBall, Complex.dist_eq] at hz
  have hvec : z - pN = (s : ℂ) * dirVec B j +
      ((pk - pN) + (z - ballCenter B k (ancestorGrid k N gN) j m)) := by
    dsimp only [ballCenter, pN, pk, s]; ring
  have herr : ‖(pk - pN) + (z - ballCenter B k (ancestorGrid k N gN) j m)‖ ≤ 1538 * gridStep B k := by
    exact (norm_add_le _ _).trans (by linarith)
  have hmain : ‖(s : ℂ) * dirVec B j‖ = s := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs_pos, norm_dirVec, mul_one]
  have hβ_sm : 1538 * gridStep B k < (1 / 16) * scaleR k := by
    unfold gridStep
    have h1 : 1538 * βVal B < 1 / 16 :=
      (mul_le_mul_of_nonneg_left (βVal_le_inv_1048576 hB) (by norm_num)).trans_lt (by norm_num)
    have := mul_lt_mul_of_pos_right h1 (scaleR_pos k)
    linarith
  constructor
  · have htri := norm_add_le (z - pN) (-((pk - pN) + (z - ballCenter B k (ancestorGrid k N gN) j m)))
    have hrew : (z - pN) + -((pk - pN) + (z - ballCenter B k (ancestorGrid k N gN) j m)) =
        (s : ℂ) * dirVec B j := by rw [hvec]; ring
    rw [hrew, hmain, norm_neg] at htri
    linarith
  · rw [hvec]
    have htri := norm_add_le ((s : ℂ) * dirVec B j)
      ((pk - pN) + (z - ballCenter B k (ancestorGrid k N gN) j m))
    rw [hmain] at htri
    linarith

lemma ballSpec_disjoint_same_parity {B : ℕ} (hB : 20 ≤ B) {N : ℤ} (gN : ℤ × ℤ)
    {k₁ k₂ : ℤ} (hk₁N : k₁ ≤ N) (hk₂N : k₂ ≤ N) (hpar : k₁ % 2 = k₂ % 2)
    {j₁ j₂ : Fin (Qdir B)} (hj_eq : k₁ = k₂ → j₁ = j₂)
    {m₁ m₂ : Fin (Mballs B)} (hne : k₁ ≠ k₂ ∨ m₁ ≠ m₂) :
    Disjoint
      (Metric.closedBall (ballSpecOf B k₁ (ancestorGrid k₁ N gN) j₁ m₁).c
        (ballSpecOf B k₁ (ancestorGrid k₁ N gN) j₁ m₁).r_out)
      (Metric.closedBall (ballSpecOf B k₂ (ancestorGrid k₂ N gN) j₂ m₂).c
        (ballSpecOf B k₂ (ancestorGrid k₂ N gN) j₂ m₂).r_out) := by
  rw [Set.disjoint_left]
  intro z hz₁ hz₂
  dsimp only [ballSpecOf] at hz₁ hz₂
  by_cases hk : k₁ = k₂
  · subst hk
    have hj : j₁ = j₂ := hj_eq rfl
    subst hj
    have hm_ne : m₁ ≠ m₂ := hne.resolve_left (fun h => h rfl)
    have hdiff : ballCenter B k₁ (ancestorGrid k₁ N gN) j₁ m₁ -
        ballCenter B k₁ (ancestorGrid k₁ N gN) j₁ m₂ =
        ((((m₁.1 : ℝ) - (m₂.1 : ℝ)) * (4096 * gridStep B k₁) : ℝ) : ℂ) * dirVec B j₁ := by
      unfold ballCenter; push_cast; ring
    have hdist_c : 4096 * gridStep B k₁ ≤
        dist (ballCenter B k₁ (ancestorGrid k₁ N gN) j₁ m₁)
          (ballCenter B k₁ (ancestorGrid k₁ N gN) j₁ m₂) := by
      rw [Complex.dist_eq, hdiff, norm_mul, norm_dirVec, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_mul, abs_of_pos (by linarith [gridStep_pos B k₁] : 0 < 4096 * gridStep B k₁)]
      have hge1 : (1 : ℝ) ≤ |(m₁.1 : ℝ) - (m₂.1 : ℝ)| := by
        have hne_nat : m₁.1 ≠ m₂.1 := fun h => hm_ne (Fin.ext h)
        rcases lt_or_gt_of_ne hne_nat with hlt | hgt
        · have : (m₁.1 : ℝ) + 1 ≤ (m₂.1 : ℝ) := by exact_mod_cast hlt
          rw [abs_of_neg (by linarith)]; linarith
        · have : (m₂.1 : ℝ) + 1 ≤ (m₁.1 : ℝ) := by exact_mod_cast hgt
          rw [abs_of_pos (by linarith)]; linarith
      nlinarith [gridStep_pos B k₁]
    have h1 := Metric.mem_closedBall.mp hz₁
    have h2 := Metric.mem_closedBall.mp hz₂
    have htri := dist_triangle (ballCenter B k₁ (ancestorGrid k₁ N gN) j₁ m₁) z
      (ballCenter B k₁ (ancestorGrid k₁ N gN) j₁ m₂)
    rw [dist_comm (ballCenter B k₁ (ancestorGrid k₁ N gN) j₁ m₁) z] at htri
    linarith [gridStep_pos B k₁]
  · have h1 := ballSpec_annulus hB hk₁N gN j₁ m₁ hz₁
    have h2 := ballSpec_annulus hB hk₂N gN j₂ m₂ hz₂
    rcases lt_or_gt_of_ne hk with hlt | hgt
    · have hgap : k₁ + 2 ≤ k₂ := by omega
      have hscale : scaleR k₂ ≤ (1 / 4) * scaleR k₁ := by
        unfold scaleR
        have hpow : (2 : ℝ) ^ (-k₂) ≤ (2 : ℝ) ^ (-(k₁ + 2)) :=
          zpow_le_zpow_right₀ (by norm_num) (by omega)
        have heq : (2 : ℝ) ^ (-(k₁ + 2)) = (1 / 4) * (2 : ℝ) ^ (-k₁) := by
          rw [show -(k₁ + 2) = (-2 : ℤ) + -k₁ by ring, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          norm_num
        linarith
      linarith
    · have hgap : k₂ + 2 ≤ k₁ := by omega
      have hscale : scaleR k₁ ≤ (1 / 4) * scaleR k₂ := by
        unfold scaleR
        have hpow : (2 : ℝ) ^ (-k₁) ≤ (2 : ℝ) ^ (-(k₂ + 2)) :=
          zpow_le_zpow_right₀ (by norm_num) (by omega)
        have heq : (2 : ℝ) ^ (-(k₂ + 2)) = (1 / 4) * (2 : ℝ) ^ (-k₂) := by
          rw [show -(k₂ + 2) = (-2 : ℤ) + -k₂ by ring, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          norm_num
        linarith
      linarith

/-! ### Part 3: `FlatBox`, `FlatAt`, and geometric implication from `IsFlat` -/

def FlatBox (B : ℕ) (f : Ω) (k : ℤ) (g : ℤ × ℤ) (j : Fin (Qdir B)) : Prop :=
  (∀ m : Fin (Mballs B),
    ∃ t ∈ Set.Icc (0 : ℝ) 1,
      X f t ∈ Metric.closedBall (ballCenter B k g j m) (7 * gridStep B k)) ∧
  (∀ m : Fin (Mballs B), ∀ t₀ : ℝ≥0,
    (t₀ : ℝ) + (64 * gridStep B k) ^ 2 ≤ 1 →
    X f (t₀ : ℝ) ∈ Metric.closedBall (ballCenter B k g j m) (8 * gridStep B k) →
    scaleMap2 (((64 * gridStep B k) ^ 2).toNNReal) (shiftMap2 t₀ f) ∉ GoodLoop)

def FlatAt (B : ℕ) (f : Ω) (x : ℂ) (k : ℤ) : Prop :=
  ∃ j : Fin (Qdir B), FlatBox B f k (gridPair B k x) j

/-- Any compact connected `βVal B`-flat subset `K` of `X f '' [0, 1] ∩ frontier U` whose points
have a witness in `U` at distance `≥ 1024 * gridStep B (scaleIdx (diam K))` satisfies `FlatAt`
at every `x ∈ K`. -/
lemma flat_continuum_imp_flatAt {B : ℕ} (hB : 20 ≤ B) {f : Ω} {U K : Set ℂ}
    (hU_conn : IsConnected U) (hU_disj : Disjoint U (X f '' Set.Icc (0 : ℝ) 1))
    (hK_sub : K ⊆ (X f '' Set.Icc (0 : ℝ) 1) ∩ frontier U)
    (hK_conn : IsConnected K) (hK_pos : 0 < Metric.diam K)
    (hK_flat : IsFlat K (βVal B))
    (hfar : ∀ z ∈ K, ∃ y ∈ U, 1024 * gridStep B (scaleIdx (Metric.diam K)) ≤ dist y z) :
    ∀ x ∈ K, FlatAt B f x (scaleIdx (Metric.diam K)) := by
  set d : ℝ := Metric.diam K
  set k : ℤ := scaleIdx d
  set rk : ℝ := scaleR k
  set h : ℝ := gridStep B k
  have ⟨hrk_lt, hd_le⟩ := scaleIdx_bounds hK_pos
  have hrk_pos : 0 < rk := scaleR_pos k
  have hh_pos : 0 < h := gridStep_pos B k
  obtain ⟨u, huK, v, hvK, hduv, hperp⟩ := hK_flat
  have hvu_norm : ‖v - u‖ = d := by
    rw [← Complex.dist_eq, dist_comm, hduv]
  let e₁ : ℂ := (v - u) / (d : ℂ)
  have he₁_norm : ‖e₁‖ = 1 := by
    dsimp only [e₁]
    rw [norm_div, hvu_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hK_pos,
      div_self hK_pos.ne']
  have hstar_e₁ : star e₁ = star (v - u) / (d : ℂ) := by
    dsimp only [e₁]
    rw [star_div₀, Complex.star_def, Complex.conj_ofReal]
  have horth₁ : ∀ w : ℂ, |((w - u) * star e₁).im| = perpDist u v w := fun w => by
    rw [hstar_e₁, ← mul_div_assoc, Complex.div_ofReal_im, abs_div, abs_of_pos hK_pos]
    unfold perpDist; rw [hvu_norm]
  have hproj₁_v : ((v - u) * star e₁).re = d := by
    rw [hstar_e₁, ← mul_div_assoc, Complex.div_ofReal_re]
    change ((v - u) * starRingEnd ℂ (v - u)).re / d = d
    rw [Complex.mul_conj, Complex.ofReal_re, ← Complex.sq_norm, hvu_norm, sq,
      mul_div_cancel_right₀ d hK_pos.ne']
  intro x hxK
  -- Choose direction `e₀ = ± e₁` and endpoint `w_end ∈ {v, u}` so `((w_end - x) * star e₀).re ≥ d / 2`:
  have hchoice : ∃ (e₀ : ℂ) (w_end : ℂ), ‖e₀‖ = 1 ∧ w_end ∈ K ∧
      d / 2 ≤ ((w_end - x) * star e₀).re ∧
      ∀ w ∈ K, |((w - x) * star e₀).im| < 4 * h := by
    by_cases hpx : ((x - u) * star e₁).re ≤ d / 2
    · refine ⟨e₁, v, he₁_norm, hvK, ?_, fun w hwK => ?_⟩
      · have hsub : (v - x) * star e₁ = (v - u) * star e₁ - (x - u) * star e₁ := by ring
        rw [hsub, Complex.sub_re, hproj₁_v]; linarith
      · have hsub : (w - x) * star e₁ = (w - u) * star e₁ - (x - u) * star e₁ := by ring
        rw [hsub, Complex.sub_im]
        have htri : |((w - u) * star e₁).im - ((x - u) * star e₁).im| ≤
            |((w - u) * star e₁).im| + |((x - u) * star e₁).im| := abs_sub _ _
        rw [horth₁ w, horth₁ x] at htri
        have hw := hperp w hwK
        have hx := hperp x hxK
        have hβd : βVal B * d ≤ 2 * h := by
          dsimp only [h, gridStep, scaleR]; nlinarith [βVal_pos B, hd_le]
        linarith
    · push Not at hpx
      refine ⟨-e₁, u, by rw [norm_neg, he₁_norm], huK, ?_, fun w hwK => ?_⟩
      · have hsub : (u - x) * star (-e₁) = (x - u) * star e₁ := by rw [star_neg]; ring
        rw [hsub]; linarith
      · have hsub : (w - x) * star (-e₁) = -((w - u) * star e₁ - (x - u) * star e₁) := by
          rw [star_neg]; ring
        rw [hsub, Complex.neg_im, abs_neg, Complex.sub_im]
        have htri : |((w - u) * star e₁).im - ((x - u) * star e₁).im| ≤
            |((w - u) * star e₁).im| + |((x - u) * star e₁).im| := abs_sub _ _
        rw [horth₁ w, horth₁ x] at htri
        have hw := hperp w hwK
        have hx := hperp x hxK
        have hβd : βVal B * d ≤ 2 * h := by
          dsimp only [h, gridStep, scaleR]; nlinarith [βVal_pos B, hd_le]
        linarith
  obtain ⟨e₀, w_end, he₀_norm, hw_endK, hend_re, horth₀⟩ := hchoice
  obtain ⟨j, hj_close⟩ := exists_dirVec_close B he₀_norm
  refine ⟨j, ?_⟩
  -- For every ball `m`, produce a point `z ∈ K ∩ closedBall (ballCenter B k (gridPair B k x) j m) (7 * h)`:
  have hball_hit : ∀ m : Fin (Mballs B), ∃ z ∈ K,
      z ∈ Metric.closedBall (ballCenter B k (gridPair B k x) j m) (7 * h) := by
    intro m
    set s : ℝ := rk / 4 + (m.1 : ℝ) * (4096 * h)
    have hs_lo : 0 ≤ s := by
      dsimp only [s]; linarith [hrk_pos, mul_nonneg (Nat.cast_nonneg m.1) (by linarith [hh_pos] : 0 ≤ 4096 * h)]
    have hs_hi : s < rk / 2 := ray_offset_lt_half hB k m
    let ψ : ℂ → ℝ := fun w => ((w - x) * star e₀).re
    have hψ_cont : Continuous ψ :=
      Complex.continuous_re.comp ((continuous_id.sub continuous_const).mul continuous_const)
    have hψ_pre : IsPreconnected (ψ '' K) := hK_conn.isPreconnected.image ψ hψ_cont.continuousOn
    have h0_mem : (0 : ℝ) ∈ ψ '' K := ⟨x, hxK, by simp [ψ]⟩
    have hend_mem : ψ w_end ∈ ψ '' K := ⟨w_end, hw_endK, rfl⟩
    have hs_in_Icc : s ∈ Set.Icc (0 : ℝ) (ψ w_end) := by
      refine ⟨hs_lo, ?_⟩
      have hrk_d : rk < d := by dsimp only [rk, scaleR]; exact hrk_lt
      dsimp only [ψ]; linarith
    obtain ⟨z, hzK, hz_proj⟩ := hψ_pre.Icc_subset h0_mem hend_mem hs_in_Icc
    refine ⟨z, hzK, ?_⟩
    rw [Metric.mem_closedBall, Complex.dist_eq]
    have he₀_mul : star e₀ * e₀ = 1 := by
      rw [mul_comm]
      change e₀ * starRingEnd ℂ e₀ = 1
      rw [Complex.mul_conj, ← Complex.sq_norm, he₀_norm]; norm_num
    have hdecomp : z - (x + (s : ℂ) * e₀) =
        ((((z - x) * star e₀).im : ℂ) * Complex.I) * e₀ := by
      have h1 : z - x = ((z - x) * star e₀) * e₀ := by rw [mul_assoc, he₀_mul, mul_one]
      have h2 : (z - x) * star e₀ = (s : ℂ) + (((z - x) * star e₀).im : ℂ) * Complex.I := by
        have hre : ((z - x) * star e₀).re = s := hz_proj
        rw [← hre]
        exact (Complex.re_add_im _).symm
      calc z - (x + (s : ℂ) * e₀)
          = (z - x) - (s : ℂ) * e₀ := by ring
        _ = ((z - x) * star e₀) * e₀ - (s : ℂ) * e₀ := congrArg (fun w => w - (s : ℂ) * e₀) h1
        _ = ((s : ℂ) + (((z - x) * star e₀).im : ℂ) * Complex.I) * e₀ - (s : ℂ) * e₀ :=
            congrArg (fun w => w * e₀ - (s : ℂ) * e₀) h2
        _ = ((((z - x) * star e₀).im : ℂ) * Complex.I) * e₀ := by ring
    have hpart1 : ‖z - (x + (s : ℂ) * e₀)‖ < 4 * h := by
      rw [hdecomp, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_I, mul_one, he₀_norm, mul_one]
      exact horth₀ z hzK
    have hpart2 : ‖x - gridPt B k (gridPair B k x)‖ ≤ 2 * h := norm_sub_gridPt_le B k x
    have hpart3 : ‖(s : ℂ) * (e₀ - dirVec B j)‖ ≤ (1 / 4) * h := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs_lo]
      have h1 : s * ‖e₀ - dirVec B j‖ ≤ (rk / 2) * (βVal B / 2) :=
        mul_le_mul hs_hi.le hj_close (norm_nonneg _) (by positivity)
      have h2 : (rk / 2) * (βVal B / 2) = (1 / 4) * h := by
        unfold h gridStep rk; ring
      linarith
    have hsplit : z - ballCenter B k (gridPair B k x) j m =
        (z - (x + (s : ℂ) * e₀)) +
        ((x - gridPt B k (gridPair B k x)) + (s : ℂ) * (e₀ - dirVec B j)) := by
      dsimp only [ballCenter, rk, h, s]; ring
    rw [hsplit]
    have htri1 := norm_add_le (z - (x + (s : ℂ) * e₀))
      ((x - gridPt B k (gridPair B k x)) + (s : ℂ) * (e₀ - dirVec B j))
    have htri2 := norm_add_le (x - gridPt B k (gridPair B k x)) ((s : ℂ) * (e₀ - dirVec B j))
    linarith
  refine ⟨fun m => ?_, fun m t₀ ht1 hmid hgood => ?_⟩
  · obtain ⟨z, hzK, hz_ball⟩ := hball_hit m
    obtain ⟨t, ht_Icc, hXt⟩ := (hK_sub hzK).1
    exact ⟨t, ht_Icc, hXt.symm ▸ hz_ball⟩
  · obtain ⟨z, hzK, hz_ball⟩ := hball_hit m
    obtain ⟨y, hyU, hyz⟩ := hfar z hzK
    have hclose : dist (X f (t₀ : ℝ)) z < (64 * h) / 4 := by
      have h1 := Metric.mem_closedBall.mp hmid
      have h2 := Metric.mem_closedBall.mp hz_ball
      have htri := dist_triangle (X f (t₀ : ℝ)) (ballCenter B k (gridPair B k x) j m) z
      rw [dist_comm (ballCenter B k (gridPair B k x) j m) z] at htri
      linarith
    have hfar_ρ : 16 * (64 * h) ≤ dist y z := by linarith
    exact goodLoop_contradicts_exposed hU_conn hU_disj (hK_sub hzK).2 hyU
      (by linarith : 0 < 64 * h) hfar_ρ ht1 hclose hgood

/-! ### Part 4: Choosing `B`, union bound, and Borel–Cantelli on `[0, 1]` -/

lemma exists_B_good {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsPreBrownianReal (fun t (x : F) => x t) P) :
    ∃ B : ℕ, 20 ≤ B ∧
      (Qdir B : ℝ≥0∞) * ((P.prod P) GoodLoopᶜ) ^ (2 ^ (B - 15)) ≤ (2 : ℝ≥0∞)⁻¹ ^ 240 := by
  let μ := P.prod P
  set q : ℝ≥0∞ := μ GoodLoopᶜ
  have hpos : 0 < μ GoodLoop := pos_prob_goodLoop hB
  have hq_lt1 : q < 1 := by
    have hadd : μ GoodLoop + q = 1 := by
      rw [measure_add_measure_compl measurableSet_GoodLoop, measure_univ]
    by_contra hge; push Not at hge
    have : 1 < μ GoodLoop + q := by
      calc (1 : ℝ≥0∞) = 0 + 1 := (zero_add 1).symm
        _ < μ GoodLoop + q := ENNReal.add_lt_add_of_lt_of_le (by norm_num) hpos hge
    exact this.ne hadd.symm
  by_cases hq0 : q = 0
  · refine ⟨20, le_rfl, ?_⟩
    rw [hq0, zero_pow (by positivity : 2 ^ (20 - 15) ≠ 0), mul_zero]
    exact zero_le
  · set qr : ℝ := q.toReal
    have hqr_pos : 0 < qr := ENNReal.toReal_pos hq0 (hq_lt1.trans ENNReal.one_lt_top).ne
    have hqr_lt1 : qr < 1 := by
      have := (ENNReal.toReal_lt_toReal (hq_lt1.trans ENNReal.one_lt_top).ne ENNReal.one_ne_top).mpr hq_lt1
      simpa using this
    set a : ℝ := qr⁻¹ - 1
    have ha_pos : 0 < a := sub_pos.mpr (one_lt_inv₀ hqr_pos |>.mpr hqr_lt1)
    set m : ℕ := max 5 (Nat.ceil ((2 : ℝ) ^ (260 : ℕ) / a ^ 2) + 2)
    have hm5 : 5 ≤ m := le_max_left _ _
    set B : ℕ := m + 15
    have hB20 : 20 ≤ B := by omega
    refine ⟨B, hB20, ?_⟩
    have hBm : B - 15 = m := by omega
    rw [hBm]
    -- Real inequality `(Qdir B : ℝ) * qr ^ (2 ^ m) ≤ (2 : ℝ)⁻¹ ^ 240`:
    set k : ℕ := 2 ^ (m - 1)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hN_eq : 2 ^ m = 2 * k := by
      dsimp only [k]
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ m)]
    have hbern : (k : ℝ) * a ≤ (1 + a) ^ k := by
      have h1 : 1 + (k : ℝ) * a ≤ (1 + a) ^ k := one_add_mul_le_pow (by linarith) k
      linarith
    have hqinv_eq : 1 + a = qr⁻¹ := by dsimp only [a]; ring
    have hpow_ge : ((k : ℝ) * a) ^ 2 ≤ (qr⁻¹) ^ (2 ^ m) := by
      rw [hN_eq, mul_comm 2 k, pow_mul, ← hqinv_eq]
      exact pow_le_pow_left₀ (by positivity) hbern 2
    have hqr_pow_le : qr ^ (2 ^ m) ≤ (((k : ℝ) * a) ^ 2)⁻¹ := by
      have h1 : (qr ^ (2 ^ m))⁻¹ = (qr⁻¹) ^ (2 ^ m) := by rw [inv_pow]
      rw [← inv_inv (qr ^ (2 ^ m)), h1]
      exact inv_anti₀ (by positivity) hpow_ge
    have hQ_eq : (Qdir B : ℝ) = (2 : ℝ) ^ (20 : ℕ) * (k : ℝ) := by
      unfold Qdir
      have hexp : B + 4 = 20 + (m - 1) := by omega
      rw [hexp, pow_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
    have hk_ge : (2 : ℝ) ^ (260 : ℕ) / a ^ 2 ≤ (k : ℝ) := by
      have h1 : Nat.ceil ((2 : ℝ) ^ (260 : ℕ) / a ^ 2) ≤ m - 1 := by
        have := le_max_right 5 (Nat.ceil ((2 : ℝ) ^ (260 : ℕ) / a ^ 2) + 2)
        omega
      have h2 : m - 1 ≤ 2 ^ (m - 1) := (Nat.lt_two_pow_self (n := m - 1)).le
      have h3 : (Nat.ceil ((2 : ℝ) ^ (260 : ℕ) / a ^ 2) : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast h1.trans h2
      exact (Nat.le_ceil _).trans h3
    have hreal : (Qdir B : ℝ) * qr ^ (2 ^ m) ≤ (2 : ℝ)⁻¹ ^ (240 : ℕ) := by
      calc (Qdir B : ℝ) * qr ^ (2 ^ m)
          ≤ ((2 : ℝ) ^ (20 : ℕ) * (k : ℝ)) * (((k : ℝ) * a) ^ 2)⁻¹ := by
            rw [hQ_eq]; exact mul_le_mul_of_nonneg_left hqr_pow_le (by positivity)
        _ = (2 : ℝ) ^ (20 : ℕ) / ((k : ℝ) * a ^ 2) := by
            field_simp [hk_pos.ne', ha_pos.ne']
        _ ≤ (2 : ℝ) ^ (20 : ℕ) / ((2 : ℝ) ^ (260 : ℕ)) := by
            refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
            exact (div_le_iff₀ (sq_pos_of_pos ha_pos)).mp hk_ge
        _ = (2 : ℝ)⁻¹ ^ (240 : ℕ) := by
            rw [show (260 : ℕ) = 20 + 240 by norm_num, pow_add, inv_pow, div_eq_mul_inv,
              mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity : (2 : ℝ) ^ (20 : ℕ) ≠ 0),
              one_mul]
    have hcast : ENNReal.ofReal ((Qdir B : ℝ) * qr ^ (2 ^ m)) = (Qdir B : ℝ≥0∞) * q ^ (2 ^ m) := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
        ENNReal.ofReal_pow hqr_pos.le, ENNReal.ofReal_toReal (hq_lt1.trans ENNReal.one_lt_top).ne]
    have hrhs : ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (240 : ℕ)) = (2 : ℝ≥0∞)⁻¹ ^ (240 : ℕ) := by
      rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num),
        ENNReal.ofReal_ofNat]
    rw [← hcast, ← hrhs]
    exact ENNReal.ofReal_le_ofReal hreal

def TooManyFlat (B : ℕ) (R : ℕ) (k₀ : ℤ) (D : ℕ) : Set Ω :=
  {f : Ω | ∃ x ∈ Metric.closedBall (0 : ℂ) (R : ℝ),
    D < ((Finset.Icc k₀ (k₀ + (D : ℤ))).filter (fun k => FlatAt B f x k)).card * 12}

lemma measure_tooManyFlat_le {P : Measure F} [IsProbabilityMeasure P]
    (hB_bm : IsPreBrownianReal (fun t (x : F) => x t) P)
    {B : ℕ} (hB20 : 20 ≤ B)
    (hB_good : (Qdir B : ℝ≥0∞) * ((P.prod P) GoodLoopᶜ) ^ (2 ^ (B - 15)) ≤ (2 : ℝ≥0∞)⁻¹ ^ 240)
    (R : ℕ) (k₀ : ℤ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ D : ℕ, 24 ≤ D →
      (P.prod P) (TooManyFlat B R k₀ D) ≤ C * ((2 : ℝ≥0∞)⁻¹ ^ 7) ^ D := by
  let μ := P.prod P
  set q_prob : ℝ≥0∞ := μ GoodLoopᶜ
  set C₀ : ℕ := Nat.ceil ((R : ℝ) * (2 : ℝ) ^ ((B : ℤ) + k₀)) + 1
  have hC₀_pos : 1 ≤ C₀ := by dsimp only [C₀]; omega
  refine ⟨((64 * C₀ ^ 2 : ℕ) : ℝ≥0∞), ENNReal.natCast_ne_top _, fun D hD24 => ?_⟩
  set N : ℤ := k₀ + (D : ℤ)
  set q : ℕ := D / 24 + 1
  have hq_pos : 1 ≤ q := by omega
  set Gbound : ℕ := Nat.ceil ((R : ℝ) * (2 : ℝ) ^ ((B : ℤ) + N)) + 1
  let Gbox : Finset (ℤ × ℤ) :=
    Finset.Icc (-(Gbound : ℤ)) (Gbound : ℤ) ×ˢ Finset.Icc (-(Gbound : ℤ)) (Gbound : ℤ)
  let ParScales : Fin 2 → Finset (Finset ℤ) := fun b =>
    ((Finset.Icc k₀ N).filter (fun k => k % 2 = (b.1 : ℤ))).powersetCard q
  let divA : Fin (q * Mballs B) → Fin q := fun ℓ =>
    ⟨ℓ.1 / Mballs B, Nat.div_lt_of_lt_mul (mul_comm q (Mballs B) ▸ ℓ.2)⟩
  let modM : Fin (q * Mballs B) → Fin (Mballs B) := fun ℓ =>
    ⟨ℓ.1 % Mballs B, Nat.mod_lt _ (Mballs_pos B)⟩
  -- For each `(b, gN, S, dir)`, define the corresponding `BallSpec` array of length `q * Mballs B`:
  let mkSpec : (b : Fin 2) → (gN : ℤ × ℤ) → (S : Finset ℤ) → (hS : S.card = q) →
      (dir : Fin q → Fin (Qdir B)) → Fin (q * Mballs B) → BallSpec :=
    fun _ gN S hS dir ℓ =>
      let a : Fin q := divA ℓ
      let m : Fin (Mballs B) := modM ℓ
      let k := (S.orderEmbOfFin hS) a
      ballSpecOf B k (ancestorGrid k N gN) (dir a) m
  -- Cover `TooManyFlat B R k₀ D` by finite union of `BadMultiBall`:
  have hcov : TooManyFlat B R k₀ D ⊆
      ⋃ b : Fin 2, ⋃ gN ∈ Gbox, ⋃ S ∈ ParScales b, ⋃ dir : Fin q → Fin (Qdir B),
        if hS : S.card = q then BadMultiBall (mkSpec b gN S hS dir) else ∅ := by
    intro f ⟨x, hxR, hcard_gt⟩
    set Fset := (Finset.Icc k₀ N).filter (fun k => FlatAt B f x k)
    set F0 := Fset.filter (fun k => k % 2 = 0)
    set F1 := Fset.filter (fun k => k % 2 = 1)
    have hsplit_card : Fset.card = F0.card + F1.card := by
      have hunion : Fset = F0 ∪ F1 := by
        ext k
        simp only [F0, F1, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hk
          have h0 : 0 ≤ k % 2 := Int.emod_nonneg k (by norm_num)
          have h2 : k % 2 < 2 := Int.emod_lt_of_pos k (by norm_num)
          have hor : k % 2 = 0 ∨ k % 2 = 1 := by omega
          rcases hor with h | h
          · exact Or.inl ⟨hk, h⟩
          · exact Or.inr ⟨hk, h⟩
        · rintro (⟨hk, _⟩ | ⟨hk, _⟩) <;> exact hk
      have hdisj : Disjoint F0 F1 := by
        rw [Finset.disjoint_left]
        intro k hk0 hk1
        have h0 := (Finset.mem_filter.mp hk0).2
        have h1 := (Finset.mem_filter.mp hk1).2
        omega
      rw [hunion, Finset.card_union_of_disjoint hdisj]
    have hex_par : ∃ b : Fin 2, q ≤ (Fset.filter (fun k => k % 2 = (b.1 : ℤ))).card := by
      by_contra hall; push Not at hall
      have h0 := hall ⟨0, by norm_num⟩
      have h1 := hall ⟨1, by norm_num⟩
      change F0.card < q at h0
      change F1.card < q at h1
      omega
    obtain ⟨b, hb_card⟩ := hex_par
    obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hb_card
    have hS_par : S ∈ ParScales b := by
      rw [Finset.mem_powersetCard]
      refine ⟨fun k hk => ?_, hS_card⟩
      have hmem := Finset.mem_filter.mp (hS_sub hk)
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hmem.1).1, hmem.2⟩
    set gN : ℤ × ℤ := gridPair B N x
    have hgN_mem : gN ∈ Gbox := by
      have hx_norm : ‖x‖ ≤ (R : ℝ) := by simpa [Metric.mem_closedBall] using hxR
      have hre_abs : |x.re| ≤ (R : ℝ) := (Complex.abs_re_le_norm x).trans hx_norm
      have him_abs : |x.im| ≤ (R : ℝ) := (Complex.abs_im_le_norm x).trans hx_norm
      have hinv : (gridStep B N)⁻¹ = (2 : ℝ) ^ ((B : ℤ) + N) := by
        unfold gridStep βVal scaleR
        rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← zpow_neg]
        congr 1; ring
      have hfl_bd : ∀ t : ℝ, |t| ≤ (R : ℝ) →
          -(Gbound : ℤ) ≤ Int.floor (t / gridStep B N) ∧
          Int.floor (t / gridStep B N) ≤ (Gbound : ℤ) := fun t ht => by
        have habs : |t / gridStep B N| ≤ (R : ℝ) * (2 : ℝ) ^ ((B : ℤ) + N) := by
          rw [abs_div, abs_of_pos (gridStep_pos B N), div_eq_mul_inv, hinv]
          exact mul_le_mul_of_nonneg_right ht (by positivity)
        have hle_G : (R : ℝ) * (2 : ℝ) ^ ((B : ℤ) + N) ≤ (Gbound : ℝ) - 1 := by
          dsimp only [Gbound]
          have := Nat.le_ceil ((R : ℝ) * (2 : ℝ) ^ ((B : ℤ) + N))
          push_cast; linarith
        constructor
        · rw [Int.le_floor]; push_cast; linarith [(abs_le.mp habs).1]
        · have hlt : t / gridStep B N < (Gbound : ℝ) := by linarith [(abs_le.mp habs).2]
          have : (Int.floor (t / gridStep B N) : ℝ) < (Gbound : ℝ) := (Int.floor_le _).trans_lt hlt
          have h1 : Int.floor (t / gridStep B N) < (Gbound : ℤ) := by exact_mod_cast this
          omega
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (hfl_bd x.re hre_abs),
        Finset.mem_Icc.mpr (hfl_bd x.im him_abs)⟩
    have hex_dir : ∀ a : Fin q, ∃ j : Fin (Qdir B),
        FlatBox B f ((S.orderEmbOfFin hS_card) a)
          (ancestorGrid ((S.orderEmbOfFin hS_card) a) N gN) j := fun a => by
      have hkS : (S.orderEmbOfFin hS_card) a ∈ S := Finset.orderEmbOfFin_mem S hS_card a
      have hkF := (Finset.mem_filter.mp (hS_sub hkS)).1
      have hkIcc : (S.orderEmbOfFin hS_card) a ∈ Finset.Icc k₀ N := (Finset.mem_filter.mp hkF).1
      have hkN : (S.orderEmbOfFin hS_card) a ≤ N := (Finset.mem_Icc.mp hkIcc).2
      have hflat : FlatAt B f x ((S.orderEmbOfFin hS_card) a) := (Finset.mem_filter.mp hkF).2
      obtain ⟨j, hj⟩ := hflat
      refine ⟨j, ?_⟩
      rwa [← gridPair_eq_ancestorGrid hkN x]
    choose dir hdir using hex_dir
    refine Set.mem_iUnion.mpr ⟨b, Set.mem_iUnion₂.mpr ⟨gN, hgN_mem,
      Set.mem_iUnion₂.mpr ⟨S, hS_par, Set.mem_iUnion.mpr ⟨dir, ?_⟩⟩⟩⟩
    rw [dite_eq_left hS_card]
    refine ⟨fun ℓ => ?_, fun ℓ t₀ ht1 hmid => ?_⟩
    · exact (hdir (divA ℓ)).1 (modM ℓ)
    · exact (hdir (divA ℓ)).2 (modM ℓ) t₀ ht1 hmid
  -- Bound each `BadMultiBall` by `(q_prob ^ (2 ^ (B - 15))) ^ q`:
  have hsingle : ∀ (b : Fin 2) (gN : ℤ × ℤ) (S : Finset ℤ) (_ : S ∈ ParScales b)
      (hS : S.card = q) (dir : Fin q → Fin (Qdir B)),
      μ (BadMultiBall (mkSpec b gN S hS dir)) ≤ (q_prob ^ (2 ^ (B - 15))) ^ q := by
    intro b gN S hS_par hS dir
    have hL_pos : 1 ≤ q * Mballs B := Nat.mul_pos hq_pos (Mballs_pos B)
    have hS_sub_par : S ⊆ (Finset.Icc k₀ N).filter (fun k => k % 2 = (b.1 : ℤ)) :=
      (Finset.mem_powersetCard.mp hS_par).1
    have hk_props : ∀ a : Fin q, (S.orderEmbOfFin hS) a ≤ N ∧
        (S.orderEmbOfFin hS) a % 2 = (b.1 : ℤ) := fun a => by
      have hm := Finset.mem_filter.mp (hS_sub_par (Finset.orderEmbOfFin_mem S hS a))
      exact ⟨(Finset.mem_Icc.mp hm.1).2, hm.2⟩
    have hdisj : ∀ ℓ₁ ℓ₂ : Fin (q * Mballs B), ℓ₁ ≠ ℓ₂ →
        Disjoint (Metric.closedBall (mkSpec b gN S hS dir ℓ₁).c (mkSpec b gN S hS dir ℓ₁).r_out)
          (Metric.closedBall (mkSpec b gN S hS dir ℓ₂).c (mkSpec b gN S hS dir ℓ₂).r_out) := by
      intro ℓ₁ ℓ₂ hne
      set a₁ : Fin q := divA ℓ₁
      set a₂ : Fin q := divA ℓ₂
      set m₁ : Fin (Mballs B) := modM ℓ₁
      set m₂ : Fin (Mballs B) := modM ℓ₂
      have hne_am : (S.orderEmbOfFin hS) a₁ ≠ (S.orderEmbOfFin hS) a₂ ∨ m₁ ≠ m₂ := by
        by_cases ha : a₁ = a₂
        · right; intro hm
          apply hne; apply Fin.ext
          have hd : ℓ₁.1 / Mballs B = ℓ₂.1 / Mballs B := congrArg Fin.val ha
          have hr : ℓ₁.1 % Mballs B = ℓ₂.1 % Mballs B := congrArg Fin.val hm
          have h1 := Nat.div_add_mod ℓ₁.1 (Mballs B)
          have h2 := Nat.div_add_mod ℓ₂.1 (Mballs B)
          rw [← h1, ← h2, hd, hr]
        · left; intro heq; exact ha ((S.orderEmbOfFin hS).injective heq)
      exact ballSpec_disjoint_same_parity hB20 gN (hk_props a₁).1 (hk_props a₂).1
        ((hk_props a₁).2.trans (hk_props a₂).2.symm)
        (fun heq => congrArg dir ((S.orderEmbOfFin hS).injective heq))
        hne_am
    have hdyadic : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ ℓ : Fin (q * Mballs B), ∃ d : ℕ, 0 < d ∧
        ((mkSpec b gN S hS dir ℓ).ρ) ^ 2 = (d : ℝ) / (2 : ℝ) ^ n := by
      refine ⟨(max 0 (2 * (B : ℤ) + 2 * N - 12)).toNat, fun n hn ℓ => ?_⟩
      set a : Fin q := divA ℓ
      set k : ℤ := (S.orderEmbOfFin hS) a
      have hkN : k ≤ N := (hk_props a).1
      have hn_z : 2 * (B : ℤ) + 2 * N - 12 ≤ (n : ℤ) := by
        have h1 : max 0 (2 * (B : ℤ) + 2 * N - 12) ≤ (n : ℤ) := by
          have := Int.ofNat_le.mpr hn
          rwa [Int.toNat_of_nonneg (le_max_left 0 _)] at this
        exact (le_max_right _ _).trans h1
      set e : ℕ := ((n : ℤ) + 12 - 2 * (B : ℤ) - 2 * k).toNat
      have he_z : (e : ℤ) = (n : ℤ) + 12 - 2 * (B : ℤ) - 2 * k :=
        Int.toNat_of_nonneg (by omega)
      refine ⟨2 ^ e, by positivity, ?_⟩
      change (64 * gridStep B k) ^ 2 = ((2 ^ e : ℕ) : ℝ) / (2 : ℝ) ^ n
      unfold gridStep βVal scaleR
      have h64 : (64 : ℝ) = (2 : ℝ) ^ (6 : ℤ) := by norm_num
      have hnum : ((2 ^ e : ℕ) : ℝ) = (2 : ℝ) ^ (e : ℤ) := by norm_cast
      have hden : (2 : ℝ) ^ n = (2 : ℝ) ^ (n : ℤ) := (zpow_natCast (2 : ℝ) n).symm
      rw [h64, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
        ← zpow_natCast ((2 : ℝ) ^ _), ← zpow_mul, hnum, hden,
        ← zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), he_z]
      congr 1; ring
    have hmb := measure_badMultiBall_le hB_bm hL_pos (mkSpec b gN S hS dir) hdisj hdyadic
    have hexp_le : q * 2 ^ (B - 15) ≤ q * Mballs B - 1 := by
      have hM : Mballs B = 2 * 2 ^ (B - 15) := by
        unfold Mballs; rw [← pow_succ', show B - 15 + 1 = B - 14 by omega]
      have h2pos : 1 ≤ 2 ^ (B - 15) := Nat.one_le_two_pow
      have hqM : q * Mballs B = q * 2 ^ (B - 15) + q * 2 ^ (B - 15) := by rw [hM]; ring
      have hge1 : 1 ≤ q * 2 ^ (B - 15) := Nat.mul_pos hq_pos h2pos
      omega
    have hq_le1 : q_prob ≤ 1 := prob_le_one
    calc μ (BadMultiBall (mkSpec b gN S hS dir))
        ≤ q_prob ^ (q * Mballs B - 1) := hmb
      _ ≤ q_prob ^ (q * 2 ^ (B - 15)) := pow_le_pow_of_le_one zero_le hq_le1 hexp_le
      _ = (q_prob ^ (2 ^ (B - 15))) ^ q := by rw [mul_comm, pow_mul]
  -- Cardinality bounds for the union:
  have hGbox_card : Gbox.card ≤ 16 * C₀ ^ 2 * 2 ^ (2 * D) := by
    have hIcc : (Finset.Icc (-(Gbound : ℤ)) (Gbound : ℤ)).card = 2 * Gbound + 1 := by
      rw [Int.card_Icc]; omega
    have hGb_le : 2 * Gbound + 1 ≤ 4 * C₀ * 2 ^ D := by
      have hpow_eq : (2 : ℝ) ^ ((B : ℤ) + N) = (2 : ℝ) ^ ((B : ℤ) + k₀) * (2 : ℝ) ^ D := by
        dsimp only [N]
        rw [show (B : ℤ) + (k₀ + (D : ℤ)) = ((B : ℤ) + k₀) + (D : ℤ) by ring,
          zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
      have hprod_le : (R : ℝ) * (2 : ℝ) ^ ((B : ℤ) + N) ≤ ((C₀ * 2 ^ D : ℕ) : ℝ) := by
        rw [hpow_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        have hC₀_ge : (R : ℝ) * (2 : ℝ) ^ ((B : ℤ) + k₀) ≤ (C₀ : ℝ) := by
          dsimp only [C₀]
          have := Nat.le_ceil ((R : ℝ) * (2 : ℝ) ^ ((B : ℤ) + k₀))
          push_cast; linarith
        have := mul_le_mul_of_nonneg_right hC₀_ge (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ D)
        linarith
      have hceil_le : Nat.ceil ((R : ℝ) * (2 : ℝ) ^ ((B : ℤ) + N)) ≤ C₀ * 2 ^ D :=
        Nat.ceil_le.mpr hprod_le
      have h2D_ge2 : 2 ≤ C₀ * 2 ^ D := by
        calc 2 = 1 * 2 ^ 1 := by norm_num
          _ ≤ C₀ * 2 ^ D := Nat.mul_le_mul hC₀_pos (Nat.pow_le_pow_right (by norm_num) (by omega))
      have h4eq : 4 * C₀ * 2 ^ D = 4 * (C₀ * 2 ^ D) := by ring
      dsimp only [Gbound]
      rw [h4eq]
      omega
    calc Gbox.card = (2 * Gbound + 1) * (2 * Gbound + 1) := by rw [Finset.card_product, hIcc]
      _ ≤ (4 * C₀ * 2 ^ D) * (4 * C₀ * 2 ^ D) := Nat.mul_le_mul hGb_le hGb_le
      _ = 16 * C₀ ^ 2 * 2 ^ (2 * D) := by rw [two_mul, pow_add]; ring
  have hPar_card : ∀ b : Fin 2, (ParScales b).card ≤ 2 * 2 ^ D := fun b => by
    have hsub : ParScales b ⊆ (Finset.Icc k₀ N).powerset := fun S hS =>
      Finset.mem_powerset.mpr ((Finset.mem_powersetCard.mp hS).1.trans (Finset.filter_subset _ _))
    have hcard_Icc : (Finset.Icc k₀ N).card = D + 1 := by
      rw [Int.card_Icc]; dsimp only [N]; omega
    calc (ParScales b).card ≤ (Finset.Icc k₀ N).powerset.card := Finset.card_le_card hsub
      _ = 2 ^ (D + 1) := by rw [Finset.card_powerset, hcard_Icc]
      _ = 2 * 2 ^ D := by rw [pow_succ']
  -- Combine union bound in `ℝ≥0∞`:
  have hunion : μ (TooManyFlat B R k₀ D) ≤
      (2 : ℝ≥0∞) * (Gbox.card : ℝ≥0∞) * (2 * 2 ^ D : ℕ) *
        ((Qdir B : ℝ≥0∞) * q_prob ^ (2 ^ (B - 15))) ^ q := by
    calc μ (TooManyFlat B R k₀ D)
        ≤ μ (⋃ b : Fin 2, ⋃ gN ∈ Gbox, ⋃ S ∈ ParScales b, ⋃ dir : Fin q → Fin (Qdir B),
            if hS : S.card = q then BadMultiBall (mkSpec b gN S hS dir) else ∅) := measure_mono hcov
      _ ≤ ∑ b : Fin 2, μ (⋃ gN ∈ Gbox, ⋃ S ∈ ParScales b, ⋃ dir : Fin q → Fin (Qdir B),
            if hS : S.card = q then BadMultiBall (mkSpec b gN S hS dir) else ∅) :=
          measure_iUnion_fintype_le _ _
      _ ≤ ∑ b : Fin 2, ∑ gN ∈ Gbox, μ (⋃ S ∈ ParScales b, ⋃ dir : Fin q → Fin (Qdir B),
            if hS : S.card = q then BadMultiBall (mkSpec b gN S hS dir) else ∅) :=
          Finset.sum_le_sum fun _ _ => measure_biUnion_finset_le _ _
      _ ≤ ∑ b : Fin 2, ∑ gN ∈ Gbox, ∑ S ∈ ParScales b,
            μ (⋃ dir : Fin q → Fin (Qdir B),
              if hS : S.card = q then BadMultiBall (mkSpec b gN S hS dir) else ∅) :=
          Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => measure_biUnion_finset_le _ _
      _ ≤ ∑ b : Fin 2, ∑ gN ∈ Gbox, ∑ S ∈ ParScales b,
            ∑ dir : Fin q → Fin (Qdir B),
              μ (if hS : S.card = q then BadMultiBall (mkSpec b gN S hS dir) else ∅) :=
          Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
            Finset.sum_le_sum fun _ _ => measure_iUnion_fintype_le _ _
      _ ≤ ∑ b : Fin 2, ∑ _gN ∈ Gbox, ∑ _S ∈ ParScales b,
            ∑ _dir : Fin q → Fin (Qdir B), (q_prob ^ (2 ^ (B - 15))) ^ q := by
          refine Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun gN _ =>
            Finset.sum_le_sum fun S hS_par => Finset.sum_le_sum fun dir _ => ?_
          have hS : S.card = q := (Finset.mem_powersetCard.mp hS_par).2
          rw [dite_eq_left hS]
          exact hsingle b gN S hS_par hS dir
      _ = ∑ b : Fin 2, (Gbox.card : ℝ≥0∞) * ((ParScales b).card : ℝ≥0∞) *
            (((Qdir B) ^ q : ℕ) : ℝ≥0∞) * (q_prob ^ (2 ^ (B - 15))) ^ q := by
          refine Finset.sum_congr rfl fun b _ => ?_
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
            Fintype.card_fin, nsmul_eq_mul]
          ring
      _ ≤ ∑ _b : Fin 2, (Gbox.card : ℝ≥0∞) * ((2 * 2 ^ D : ℕ) : ℝ≥0∞) *
            ((Qdir B : ℝ≥0∞) * q_prob ^ (2 ^ (B - 15))) ^ q := by
          refine Finset.sum_le_sum fun b _ => ?_
          have hmul_pow : (((Qdir B) ^ q : ℕ) : ℝ≥0∞) * (q_prob ^ (2 ^ (B - 15))) ^ q =
              ((Qdir B : ℝ≥0∞) * q_prob ^ (2 ^ (B - 15))) ^ q := by
            rw [Nat.cast_pow, mul_pow]
          rw [mul_assoc, mul_assoc, hmul_pow, ← mul_assoc]
          gcongr
          exact_mod_cast hPar_card b
      _ = (2 : ℝ≥0∞) * (Gbox.card : ℝ≥0∞) * ((2 * 2 ^ D : ℕ) : ℝ≥0∞) *
            ((Qdir B : ℝ≥0∞) * q_prob ^ (2 ^ (B - 15))) ^ q := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
  -- Simplify powers of 2:
  have hpow_decay : ((Qdir B : ℝ≥0∞) * q_prob ^ (2 ^ (B - 15))) ^ q ≤
      (2 : ℝ≥0∞)⁻¹ ^ (10 * D) := by
    have h1 : ((Qdir B : ℝ≥0∞) * q_prob ^ (2 ^ (B - 15))) ^ q ≤ ((2 : ℝ≥0∞)⁻¹ ^ 240) ^ q :=
      pow_le_pow_left' hB_good q
    rw [← pow_mul] at h1
    have h240q : 10 * D ≤ 240 * q := by dsimp only [q]; omega
    have hinv_le1 : (2 : ℝ≥0∞)⁻¹ ≤ 1 := by
      rw [ENNReal.inv_le_one]; norm_num
    exact h1.trans (pow_le_pow_of_le_one zero_le hinv_le1 h240q)
  have hpref : (2 : ℝ≥0∞) * (Gbox.card : ℝ≥0∞) * ((2 * 2 ^ D : ℕ) : ℝ≥0∞) ≤
      ((64 * C₀ ^ 2 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞) ^ (3 * D) := by
    have h1 : 2 * Gbox.card * (2 * 2 ^ D) ≤ 64 * C₀ ^ 2 * 2 ^ (3 * D) := by
      have h2 := Nat.mul_le_mul_right (2 * 2 ^ D) (Nat.mul_le_mul_left 2 hGbox_card)
      calc 2 * Gbox.card * (2 * 2 ^ D)
          ≤ 2 * (16 * C₀ ^ 2 * 2 ^ (2 * D)) * (2 * 2 ^ D) := h2
        _ = 64 * C₀ ^ 2 * (2 ^ (2 * D) * 2 ^ D) := by ring
        _ = 64 * C₀ ^ 2 * 2 ^ (3 * D) := by rw [← pow_add, show 2 * D + D = 3 * D by omega]
    have hcast : ((2 * Gbox.card * (2 * 2 ^ D) : ℕ) : ℝ≥0∞) ≤
        ((64 * C₀ ^ 2 * 2 ^ (3 * D) : ℕ) : ℝ≥0∞) := by exact_mod_cast h1
    simpa [Nat.cast_mul, Nat.cast_pow] using hcast
  have hcancel : (2 : ℝ≥0∞) ^ (3 * D) * (2 : ℝ≥0∞)⁻¹ ^ (10 * D) = ((2 : ℝ≥0∞)⁻¹ ^ 7) ^ D := by
    rw [show 10 * D = 3 * D + 7 * D by omega, pow_add, ← mul_assoc, ← mul_pow,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow, one_mul, pow_mul]
  calc μ (TooManyFlat B R k₀ D)
      ≤ (2 : ℝ≥0∞) * (Gbox.card : ℝ≥0∞) * ((2 * 2 ^ D : ℕ) : ℝ≥0∞) *
          ((Qdir B : ℝ≥0∞) * q_prob ^ (2 ^ (B - 15))) ^ q := hunion
    _ ≤ (((64 * C₀ ^ 2 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞) ^ (3 * D)) * (2 : ℝ≥0∞)⁻¹ ^ (10 * D) :=
        mul_le_mul' hpref hpow_decay
    _ = ((64 * C₀ ^ 2 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ (3 * D) * (2 : ℝ≥0∞)⁻¹ ^ (10 * D)) := mul_assoc _ _ _
    _ = ((64 * C₀ ^ 2 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹ ^ 7) ^ D := by rw [hcancel]

/-- Almost surely for planar Brownian motion on `[0, 1]`, for every ball `closedBall 0 R` and
every starting scale `k₀ : ℤ`, eventually all scales `N ≥ N₀` have at most `1/12` fraction of
`FlatAt B f x k` scales in `[k₀, N]`. -/
theorem ae_mean_wiggly_unit {P : Measure F} [IsProbabilityMeasure P]
    (hB_bm : IsPreBrownianReal (fun t (x : F) => x t) P) :
    ∃ B : ℕ, 20 ≤ B ∧
      ∀ᵐ f ∂(P.prod P), ∀ (R : ℕ) (k₀ : ℤ), ∃ N₀ : ℤ, k₀ ≤ N₀ ∧
        ∀ x ∈ Metric.closedBall (0 : ℂ) (R : ℝ), ∀ N : ℤ, N₀ ≤ N →
          ((Finset.Icc k₀ N).filter (fun k => FlatAt B f x k)).card * 12 ≤ (N - k₀).toNat := by
  obtain ⟨B, hB20, hB_good⟩ := exists_B_good hB_bm
  refine ⟨B, hB20, ?_⟩
  rw [ae_all_iff]
  intro R
  rw [ae_all_iff]
  intro k₀
  obtain ⟨C, hC_ne_top, hbd⟩ := measure_tooManyFlat_le hB_bm hB20 hB_good R k₀
  set r : ℝ≥0∞ := (2 : ℝ≥0∞)⁻¹ ^ 7
  have hr_lt1 : r < 1 := by
    dsimp only [r]
    have hinv : (2 : ℝ≥0∞)⁻¹ < 1 := by
      rw [ENNReal.inv_lt_one]; norm_num
    exact pow_lt_one₀ zero_le hinv (by norm_num)
  -- Borel–Cantelli: `μ (⋂ M, ⋃ j, TooManyFlat B R k₀ (max 24 M + j)) = 0`
  set BadInf : Set Ω := ⋂ M : ℕ, ⋃ j : ℕ, TooManyFlat B R k₀ (max 24 M + j)
  have hBad_zero : (P.prod P) BadInf = 0 := by
    have hsum_tail : ∀ M : ℕ, (P.prod P) BadInf ≤
        C * (r ^ (max 24 M) * (1 - r)⁻¹) := fun M => by
      have hsub : BadInf ⊆ ⋃ j : ℕ, TooManyFlat B R k₀ (max 24 M + j) :=
        Set.iInter_subset _ M
      calc (P.prod P) BadInf
          ≤ (P.prod P) (⋃ j : ℕ, TooManyFlat B R k₀ (max 24 M + j)) := measure_mono hsub
        _ ≤ ∑' j : ℕ, (P.prod P) (TooManyFlat B R k₀ (max 24 M + j)) :=
            measure_iUnion_le _
        _ ≤ ∑' j : ℕ, C * r ^ (max 24 M + j) :=
            tsum_le_tsum fun j => hbd (max 24 M + j) (by omega)
        _ = C * (r ^ (max 24 M) * (1 - r)⁻¹) := by
            have h1 : (fun j : ℕ => C * r ^ (max 24 M + j)) =
                fun j => (C * r ^ (max 24 M)) * r ^ j := by
              ext j; rw [pow_add, mul_assoc]
            rw [h1, ENNReal.tsum_mul_left, ENNReal.tsum_geometric, mul_assoc]
    have htend : Filter.Tendsto (fun M : ℕ => C * (r ^ (max 24 M) * (1 - r)⁻¹)) Filter.atTop (𝓝 0) := by
      have hr_tend : Filter.Tendsto (fun M : ℕ => r ^ M) Filter.atTop (𝓝 0) :=
        ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hr_lt1
      have hmax_tend : Filter.Tendsto (fun M : ℕ => r ^ (max 24 M)) Filter.atTop (𝓝 0) :=
        hr_tend.comp (Filter.tendsto_atTop_mono (fun M => le_max_right 24 M) Filter.tendsto_id)
      have hinv_ne_top : (1 - r)⁻¹ ≠ ⊤ := by
        rw [ENNReal.inv_ne_top]
        exact (tsub_pos_of_lt hr_lt1).ne'
      have h1 := ENNReal.Tendsto.mul_const hmax_tend (Or.inr hinv_ne_top)
      rw [zero_mul] at h1
      have h2 := ENNReal.Tendsto.const_mul h1 (Or.inr hC_ne_top)
      rwa [mul_zero] at h2
    have hle0 : (P.prod P) BadInf ≤ 0 :=
      ge_of_tendsto htend (Filter.Eventually.of_forall hsum_tail)
    exact le_antisymm hle0 zero_le
  have hae : ∀ᵐ f ∂(P.prod P), f ∉ BadInf := by
    rw [ae_iff]; simpa using hBad_zero
  filter_upwards [hae] with f hf
  simp only [BadInf, Set.mem_iInter, Set.mem_iUnion, not_forall, not_exists] at hf
  obtain ⟨M, hM⟩ := hf
  refine ⟨k₀ + (max 24 M : ℤ), by omega, fun x hxR N hN => ?_⟩
  set D : ℕ := (N - k₀).toNat
  have hD_ge : max 24 M ≤ D := by
    have h24 : 24 ≤ D := by dsimp only [D]; omega
    have hM_le : M ≤ D := by dsimp only [D]; omega
    exact max_le h24 hM_le
  have hN_eq : k₀ + (D : ℤ) = N := by
    have : (D : ℤ) = N - k₀ := Int.toNat_of_nonneg (by omega)
    omega
  have hnot := hM (D - max 24 M)
  rw [Nat.add_sub_cancel' hD_ge] at hnot
  dsimp only [TooManyFlat, Set.mem_ofPred_eq] at hnot
  push Not at hnot
  rw [← hN_eq]
  exact hnot x hxR

end

end Conjectures.BrownianBuriedPoints.ExposedMeanWigglyBM
