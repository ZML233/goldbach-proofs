import Conjectures.TriangleLogSaving.By22.Explicit

namespace Conjectures.TriangleLogSaving.By22

open MeasureTheory Set Filter Finset AM110Seed AnalyticNumberTheory.RiemannZeta
open Conjectures.TriangleLogSaving.Pc04.ZeroBlocks
open scoped Interval

noncomputable section

private lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] {s t : Finset α} {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ (∑ x ∈ s, f x) + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hnn : 0 ≤ ∑ x ∈ s ∩ t, f x := Finset.sum_nonneg fun x _ => hf x
  linarith

/-! ### Part 1: Global compactly-supported zero wave and Parseval on `AddCircle (2π)` -/

def waveFn (F : Finset ℝ) (u v : ℝ) : ℂ :=
  (g v : ℂ) * ∑ y ∈ F, ((AM110Seed.ord y : ℕ) : ℂ) *
    Complex.exp (Complex.I * (y : ℂ) * ((u + v : ℝ) : ℂ))

def omegaFn (F : Finset ℝ) (T v : ℝ) : ℝ :=
  Complex.normSq (∑ y ∈ F, ((AM110Seed.ord y : ℕ) : ℂ) *
    Complex.exp (Complex.I * (y : ℂ) * (v : ℂ))) /
    (T * Real.log T / (2 * Real.pi))

def zeroEnergyH (F : Finset ℝ) (T u : ℝ) : ℝ :=
  (∫ v : ℝ in Set.Icc (-b) b, (g v) ^ 2 * omegaFn F T (u - v)) / ig

def primeEnergy (T u : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 ⌊T⌋₊, Complex.normSq (∑ p ∈ window u, zTerm T u p k)

lemma neg_pi_lt_pi : -Real.pi < Real.pi := by
  linarith [Real.pi_pos]

private lemma continuous_sum_complex {ι : Type*} (S : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ S, Continuous (f i)) : Continuous (fun v : ℝ => ∑ i ∈ S, f i v) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous (fun _ : ℝ => (0 : ℂ)))
  | insert a S ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a S)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma waveFn_cont (F : Finset ℝ) (u : ℝ) : Continuous (waveFn F u) := by
  unfold waveFn
  refine (Complex.continuous_ofReal.comp g_cont).mul ?_
  refine continuous_sum_complex F _ fun y _ => ?_
  exact continuous_const.mul (Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.add continuous_id))))

lemma waveFn_out (F : Finset ℝ) (u : ℝ) {v : ℝ} (hv : b ≤ |v|) : waveFn F u v = 0 := by
  unfold waveFn
  rw [g_out hv, Complex.ofReal_zero, zero_mul]

lemma waveFn_hasCompactSupport (F : Finset ℝ) (u : ℝ) : HasCompactSupport (waveFn F u) := by
  refine HasCompactSupport.of_support_subset_isCompact (K := Set.Icc (-b) b) isCompact_Icc ?_
  intro v hv
  by_contra hnot
  have habs : b ≤ |v| := by
    rw [Set.mem_Icc, not_and_or] at hnot
    rcases hnot with h1 | h2
    · exact (show b ≤ -v by linarith).trans (neg_le_abs v)
    · exact (show b ≤ v by linarith).trans (le_abs_self v)
  exact hv (waveFn_out F u habs)

lemma waveFn_memLp (F : Finset ℝ) (u : ℝ) :
    MemLp (waveFn F u) 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) :=
  (waveFn_cont F u).memLp_of_hasCompactSupport (waveFn_hasCompactSupport F u)

lemma intervalIntegral_pi_eq_b_complex {h : ℝ → ℂ} (hc : Continuous h)
    (hout : ∀ v : ℝ, b ≤ |v| → h v = 0) :
    (∫ v in (-Real.pi)..Real.pi, h v) = ∫ v in (-b)..b, h v := by
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) (-Real.pi) (-b))
    (hc.intervalIntegrable (μ := volume) (-b) Real.pi)
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) (-b) b)
    (hc.intervalIntegrable (μ := volume) b Real.pi)
  have hL : (∫ v in (-Real.pi)..(-b), h v) = 0 := by
    rw [← intervalIntegral.integral_zero]
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [uIcc_of_le (by linarith [b_lt_pi] : -Real.pi ≤ -b)] at hv
    exact hout v ((show b ≤ -v by linarith [hv.2]).trans (neg_le_abs v))
  have hR : (∫ v in b..Real.pi, h v) = 0 := by
    rw [← intervalIntegral.integral_zero]
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [uIcc_of_le b_lt_pi.le] at hv
    exact hout v (hv.1.trans (le_abs_self v))
  rw [← h1, ← h2, hL, hR, zero_add, add_zero]

lemma intervalIntegral_pi_eq_b_real {h : ℝ → ℝ} (hc : Continuous h)
    (hout : ∀ v : ℝ, b ≤ |v| → h v = 0) :
    (∫ v in (-Real.pi)..Real.pi, h v) = ∫ v in (-b)..b, h v := by
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) (-Real.pi) (-b))
    (hc.intervalIntegrable (μ := volume) (-b) Real.pi)
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) (-b) b)
    (hc.intervalIntegrable (μ := volume) b Real.pi)
  have hL : (∫ v in (-Real.pi)..(-b), h v) = 0 := by
    rw [← intervalIntegral.integral_zero]
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [uIcc_of_le (by linarith [b_lt_pi] : -Real.pi ≤ -b)] at hv
    exact hout v ((show b ≤ -v by linarith [hv.2]).trans (neg_le_abs v))
  have hR : (∫ v in b..Real.pi, h v) = 0 := by
    rw [← intervalIntegral.integral_zero]
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [uIcc_of_le b_lt_pi.le] at hv
    exact hout v (hv.1.trans (le_abs_self v))
  rw [← h1, ← h2, hL, hR, zero_add, add_zero]

lemma fourierCoeffOn_waveFn (F : Finset ℝ) (u : ℝ) (n : ℤ) :
    ((2 * Real.pi : ℝ) : ℂ) * fourierCoeffOn neg_pi_lt_pi (waveFn F u) n =
      zeroMainRaw F u n := by
  rw [fourierCoeffOn_eq_integral, Complex.real_smul, ← mul_assoc]
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hpref : ((2 * Real.pi : ℝ) : ℂ) * ((1 / (Real.pi - -Real.pi) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul]
    have hne : Real.pi - -Real.pi ≠ 0 := by linarith [Real.pi_pos]
    have heq : (2 * Real.pi) * (1 / (Real.pi - -Real.pi)) = 1 := by
      field_simp [hne]; ring
    rw [heq, Complex.ofReal_one]
  rw [hpref, one_mul]
  have hfour : ∀ v : ℝ,
      fourier (-n) (v : AddCircle (Real.pi - -Real.pi)) • waveFn F u v =
        Complex.exp (-(n : ℂ) * Complex.I * (v : ℂ)) * waveFn F u v := by
    intro v
    rw [smul_eq_mul, fourier_coe_apply]
    congr 2
    have hden : ((Real.pi - -Real.pi : ℝ) : ℂ) = 2 * (Real.pi : ℂ) := by push_cast; ring
    rw [hden, Int.cast_neg]
    field_simp [hpi_ne]
  simp_rw [hfour]
  have hcont_int : Continuous (fun v : ℝ =>
      Complex.exp (-(n : ℂ) * Complex.I * (v : ℂ)) * waveFn F u v) :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      (waveFn_cont F u)
  rw [intervalIntegral_pi_eq_b_complex hcont_int (fun v hv => by rw [waveFn_out F u hv, mul_zero])]
  have hpt : ∀ v : ℝ,
      Complex.exp (-(n : ℂ) * Complex.I * (v : ℂ)) * waveFn F u v =
      ∑ y ∈ F, (((AM110Seed.ord y : ℕ) : ℂ) * Complex.exp (Complex.I * (y : ℂ) * (u : ℂ))) *
        ((g v : ℂ) * MEdge.jet (((y - (n : ℝ) : ℝ) : ℂ) * Complex.I) v) := by
    intro v
    unfold waveFn MEdge.jet
    rw [← mul_assoc, mul_comm (Complex.exp _) (g v : ℂ), mul_assoc, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hexp : Complex.exp (-(n : ℂ) * Complex.I * (v : ℂ)) *
        Complex.exp (Complex.I * (y : ℂ) * ((u + v : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (y : ℂ) * (u : ℂ)) *
          Complex.exp ((((y - (n : ℝ) : ℝ) : ℂ) * Complex.I) * (v : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    calc
      (g v : ℂ) * (Complex.exp (-(n : ℂ) * Complex.I * (v : ℂ)) *
          (((AM110Seed.ord y : ℕ) : ℂ) * Complex.exp (Complex.I * (y : ℂ) * ((u + v : ℝ) : ℂ))))
        = ((AM110Seed.ord y : ℕ) : ℂ) * (g v : ℂ) *
            (Complex.exp (-(n : ℂ) * Complex.I * (v : ℂ)) *
              Complex.exp (Complex.I * (y : ℂ) * ((u + v : ℝ) : ℂ))) := by ring
      _ = (((AM110Seed.ord y : ℕ) : ℂ) * Complex.exp (Complex.I * (y : ℂ) * (u : ℂ))) *
            ((g v : ℂ) * Complex.exp ((((y - (n : ℝ) : ℝ) : ℂ) * Complex.I) * (v : ℂ))) := by
          rw [hexp]; ring
  simp_rw [hpt]
  unfold zeroMainRaw
  have hsum_int : ∀ S : Finset ℝ,
      (∫ v in (-b)..b, ∑ y ∈ S,
        (((AM110Seed.ord y : ℕ) : ℂ) * Complex.exp (Complex.I * (y : ℂ) * (u : ℂ))) *
          ((g v : ℂ) * MEdge.jet (((y - (n : ℝ) : ℝ) : ℂ) * Complex.I) v)) =
      ∑ y ∈ S, ((AM110Seed.ord y : ℕ) : ℂ) *
        Complex.exp (Complex.I * (y : ℂ) * (u : ℂ)) *
        phi (((y - (n : ℝ) : ℝ) : ℂ) * Complex.I) := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert y₀ S hy₀ ih =>
      simp_rw [Finset.sum_insert hy₀]
      have hc1 : Continuous (fun v : ℝ =>
          (((AM110Seed.ord y₀ : ℕ) : ℂ) * Complex.exp (Complex.I * (y₀ : ℂ) * (u : ℂ))) *
            ((g v : ℂ) * MEdge.jet (((y₀ - (n : ℝ) : ℝ) : ℂ) * Complex.I) v)) :=
        continuous_const.mul ((Complex.continuous_ofReal.comp g_cont).mul (MEdge.jet_cont _))
      have hc2 : Continuous (fun v : ℝ => ∑ y ∈ S,
          (((AM110Seed.ord y : ℕ) : ℂ) * Complex.exp (Complex.I * (y : ℂ) * (u : ℂ))) *
            ((g v : ℂ) * MEdge.jet (((y - (n : ℝ) : ℝ) : ℂ) * Complex.I) v)) :=
        continuous_sum_complex S _ fun y _ =>
          continuous_const.mul ((Complex.continuous_ofReal.comp g_cont).mul (MEdge.jet_cont _))
      rw [intervalIntegral.integral_add (hc1.intervalIntegrable (μ := volume) (-b) b)
            (hc2.intervalIntegrable (μ := volume) (-b) b),
          ih, intervalIntegral.integral_const_mul, ← phi_eq_intervalIntegral]
  exact hsum_int F

lemma integral_waveFn_norm_sq (F : Finset ℝ) {T : ℝ} (hT : 3 ≤ T) (u : ℝ) :
    (2 * Real.pi / (T * Real.log T * ig)) *
      (∫ v in (-Real.pi)..Real.pi, ‖waveFn F u v‖ ^ 2) =
      zeroEnergyH F T u := by
  have hT_pos : 0 < T := by linarith
  have hL_pos : 0 < Real.log T := Real.log_pos (by linarith)
  have hig : 0 < ig := ig_pos
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcont_sq : Continuous (fun v : ℝ => ‖waveFn F u v‖ ^ 2) :=
    ((waveFn_cont F u).norm).pow 2
  rw [intervalIntegral_pi_eq_b_real hcont_sq (fun v hv => by rw [waveFn_out F u hv]; simp)]
  have hneg := intervalIntegral.integral_comp_neg
    (fun v : ℝ => ‖waveFn F u v‖ ^ 2) (a := -b) (b := b)
  rw [neg_neg] at hneg
  rw [← hneg]
  have hpt : ∀ v : ℝ,
      ‖waveFn F u (-v)‖ ^ 2 =
        (T * Real.log T / (2 * Real.pi)) * ((g v) ^ 2 * omegaFn F T (u - v)) := by
    intro v
    unfold waveFn omegaFn
    rw [g_even, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        ← Complex.normSq_eq_norm_sq]
    have huv : ((u + -v : ℝ) : ℂ) = ((u - v : ℝ) : ℂ) := congrArg Complex.ofReal (by ring)
    rw [huv]
    have hnormT_ne : T * Real.log T / (2 * Real.pi) ≠ 0 := by positivity
    set S : ℝ := Complex.normSq (∑ y ∈ F, ((AM110Seed.ord y : ℕ) : ℂ) *
      Complex.exp (Complex.I * (y : ℂ) * ((u - v : ℝ) : ℂ)))
    change (g v) ^ 2 * S = (T * Real.log T / (2 * Real.pi)) * ((g v) ^ 2 * (S / (T * Real.log T / (2 * Real.pi))))
    field_simp [hnormT_ne]
  simp_rw [hpt]
  rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le (by linarith [b_pos] : -b ≤ b),
      ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  unfold zeroEnergyH
  field_simp [hT_pos.ne', hL_pos.ne', hig.ne', hpi.ne']

lemma hasSum_scaled_zeroMain (F : Finset ℝ) {T : ℝ} (hT : 3 ≤ T) (u : ℝ) :
    HasSum (fun n : ℤ =>
        ‖zeroMainRaw F u n / ((Real.sqrt (T * Real.log T * ig) : ℝ) : ℂ)‖ ^ 2)
      (zeroEnergyH F T u) := by
  have hL_pos : 0 < Real.log T := Real.log_pos (by linarith)
  have hTL_pos : 0 < T * Real.log T * ig := by have := ig_pos; positivity
  have hsq_pos : 0 < Real.sqrt (T * Real.log T * ig) := Real.sqrt_pos.mpr hTL_pos
  have hp := hasSum_sq_fourierCoeffOn neg_pi_lt_pi (waveFn_memLp F u)
  rw [smul_eq_mul] at hp
  have hmul := hp.mul_left ((2 * Real.pi) ^ 2 / (T * Real.log T * ig))
  have hfun : (fun i : ℤ =>
      ((2 * Real.pi) ^ 2 / (T * Real.log T * ig)) * ‖fourierCoeffOn neg_pi_lt_pi (waveFn F u) i‖ ^ 2) =
      fun n : ℤ => ‖zeroMainRaw F u n / ((Real.sqrt (T * Real.log T * ig) : ℝ) : ℂ)‖ ^ 2 := by
    ext n
    have hf := fourierCoeffOn_waveFn F u n
    have hnorm := congrArg (fun z : ℂ => ‖z‖ ^ 2) hf
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity : 0 < 2 * Real.pi)] at hnorm
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsq_pos,
        div_pow, Real.sq_sqrt hTL_pos.le, ← hnorm]
    ring
  have hval : ((2 * Real.pi) ^ 2 / (T * Real.log T * ig)) *
      ((Real.pi - -Real.pi)⁻¹ * ∫ x in (-Real.pi)..Real.pi, ‖waveFn F u x‖ ^ 2) =
      zeroEnergyH F T u := by
    have h2pi_ne : 2 * Real.pi ≠ 0 := by positivity
    have hcoef : ((2 * Real.pi) ^ 2 / (T * Real.log T * ig)) * (Real.pi - -Real.pi)⁻¹ =
        2 * Real.pi / (T * Real.log T * ig) := by
      rw [show Real.pi - -Real.pi = 2 * Real.pi by ring]
      field_simp [h2pi_ne, hTL_pos.ne']
    rw [← mul_assoc, hcoef]
    exact integral_waveFn_norm_sq F hT u
  rwa [hfun, hval] at hmul

/-! ### Part 2: Pointwise, in-window, and out-of-window bounds for `zeroMainRaw` -/

lemma zeroMainRaw_le_posNum_cauchy (Z : ZetaZeroEnumeration) (hRH : RiemannHypothesis)
    (T u : ℝ) (n : ℤ) :
    ‖zeroMainRaw (AM110Seed.positiveOrdinates hRH T) u n‖ ≤
      (9 / 2 : ℝ) * ∑ m ∈ posNum Z T, 4 / (4 + ((Z.zero m).im - (n : ℝ)) ^ 2) := by
  let F := AM110Seed.positiveOrdinates hRH T
  have hfull := posNum_sum_eq_full Z hRH (AM110Seed.positiveOrdinates_spec hRH T)
    (fun y : ℝ => 4 / (4 + (y - (n : ℝ)) ^ 2))
  rw [hfull, Finset.mul_sum]
  unfold zeroMainRaw
  refine (norm_sum_le F _).trans ?_
  refine Finset.sum_le_sum fun y _ => ?_
  rw [nsmul_eq_mul, norm_mul, norm_mul, Complex.norm_natCast]
  have hexp1 : ‖Complex.exp (Complex.I * (y : ℂ) * (u : ℂ))‖ = 1 := by
    rw [show Complex.I * (y : ℂ) * (u : ℂ) = (((y * u : ℝ) : ℂ) * Complex.I) by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [hexp1, mul_one]
  have hphi : ‖phi (((y - (n : ℝ) : ℝ) : ℂ) * Complex.I)‖ ≤
      (9 / 2 : ℝ) * (4 / (4 + (y - (n : ℝ)) ^ 2)) :=
    (phi_imag_bound (y - (n : ℝ))).trans_eq (by ring)
  calc
    (AM110Seed.ord y : ℝ) * ‖phi (((y - (n : ℝ) : ℝ) : ℂ) * Complex.I)‖
      ≤ (AM110Seed.ord y : ℝ) * ((9 / 2 : ℝ) * (4 / (4 + (y - (n : ℝ)) ^ 2))) :=
        mul_le_mul_of_nonneg_left hphi (Nat.cast_nonneg _)
    _ = (9 / 2 : ℝ) * ((AM110Seed.ord y : ℝ) * (4 / (4 + (y - (n : ℝ)) ^ 2))) := by ring

lemma zeroMain_in_and_tail_bounds (hRH : RiemannHypothesis) :
    ∃ Cmain Ctail : ℝ, 0 < Cmain ∧ 0 < Ctail ∧
      ∀ T : ℝ, 3 ≤ T → ∀ u : ℝ,
        let L := Real.log T
        let F := AM110Seed.positiveOrdinates hRH T
        let sF : ℤ → ℂ := fun n =>
          zeroMainRaw F u n / ((Real.sqrt (T * L * ig) : ℝ) : ℂ)
        (∑ k ∈ Finset.Icc 1 ⌊T⌋₊, ‖sF (k : ℤ)‖ ^ 2 ≤ Cmain * L) ∧
        |(∑ k ∈ Finset.Icc 1 ⌊T⌋₊, ‖sF (k : ℤ)‖ ^ 2) - zeroEnergyH F T u| ≤
          Ctail * L / T := by
  obtain ⟨Z, _⟩ := exists_centered_logDeriv_riemannZeta
  obtain ⟨Cz, hCz, hCauchy⟩ := zero_cauchy_sum_le Z hRH
  obtain ⟨Cin, hCin, hIn⟩ := in_cauchy_outside_pointwise Z hRH
  let Cmain : ℝ := ((36 * Cz) ^ 2 + 1) / ig
  let Ctail : ℝ := ((36 * Cz) ^ 2 + 4 * (9 * Cin) ^ 2 + 1) / ig
  refine ⟨Cmain, Ctail, div_pos (by positivity) ig_pos, div_pos (by positivity) ig_pos, ?_⟩
  intro T hT u L F sF
  have hT_pos : 0 < T := by linarith
  have hT2 : 2 ≤ T := by linarith
  have hL_ge1 : 1 ≤ L := by
    have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    exact (Real.le_log_iff_exp_le hT_pos).mpr (he3.trans hT)
  have hL_pos : 0 < L := by linarith
  have hTL_pos : 0 < T * L * ig := by have := ig_pos; positivity
  have hsq_pos : 0 < Real.sqrt (T * L * ig) := Real.sqrt_pos.mpr hTL_pos
  have hlogT3 : Real.log (T + 3) ≤ 2 * L := by
    have hsq : T + 3 ≤ T ^ 2 := by nlinarith
    calc
      Real.log (T + 3) ≤ Real.log (T ^ 2) := Real.log_le_log (by linarith) hsq
      _ = 2 * L := by dsimp only [L]; rw [Real.log_pow]; norm_num
  have hsF_sq : ∀ n : ℤ, ‖sF n‖ ^ 2 = ‖zeroMainRaw F u n‖ ^ 2 / (T * L * ig) := by
    intro n
    dsimp only [sF]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsq_pos,
        div_pow, Real.sq_sqrt hTL_pos.le]
  have hin_pt : ∀ n : ℤ, |(n : ℝ)| ≤ T → ‖zeroMainRaw F u n‖ ≤ 36 * Cz * L := by
    intro n hn_abs
    obtain ⟨hsum, hbd⟩ := hCauchy (n : ℝ)
    have hfin_le := hsum.sum_le_tsum (posNum Z T) (fun _ _ => by positivity)
    have h4 : ∑ m ∈ posNum Z T, 4 / (4 + ((Z.zero m).im - (n : ℝ)) ^ 2) ≤
        4 * (Cz * Real.log (|(n : ℝ)| + 3)) := by
      have heq : ∑ m ∈ posNum Z T, 4 / (4 + ((Z.zero m).im - (n : ℝ)) ^ 2) =
          4 * ∑ m ∈ posNum Z T, (1 : ℝ) / (4 + ((Z.zero m).im - (n : ℝ)) ^ 2) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left (hfin_le.trans hbd) (by norm_num)
    have hlog_n : Real.log (|(n : ℝ)| + 3) ≤ 2 * L :=
      (Real.log_le_log (by positivity) (by linarith)).trans hlogT3
    have hraw := zeroMainRaw_le_posNum_cauchy Z hRH T u n
    dsimp only [F]
    nlinarith
  have hmain_bd : ∑ k ∈ Finset.Icc 1 ⌊T⌋₊, ‖sF (k : ℤ)‖ ^ 2 ≤ Cmain * L := by
    have hpt : ∀ k ∈ Finset.Icc 1 ⌊T⌋₊,
        ‖sF (k : ℤ)‖ ^ 2 ≤ (36 * Cz * L) ^ 2 / (T * L * ig) := by
      intro k hk
      rw [hsF_sq]
      have hk_le : (k : ℝ) ≤ T :=
        (by exact_mod_cast (Finset.mem_Icc.mp hk).2 : (k : ℝ) ≤ (⌊T⌋₊ : ℝ)).trans
          (Nat.floor_le hT_pos.le)
      have habs : |((k : ℤ) : ℝ)| ≤ T := by
        rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg k)]
        exact hk_le
      exact div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hin_pt (k : ℤ) habs) 2) hTL_pos.le
    calc
      ∑ k ∈ Finset.Icc 1 ⌊T⌋₊, ‖sF (k : ℤ)‖ ^ 2
        ≤ ∑ _k ∈ Finset.Icc 1 ⌊T⌋₊, ((36 * Cz * L) ^ 2 / (T * L * ig)) := Finset.sum_le_sum hpt
      _ = (⌊T⌋₊ : ℝ) * ((36 * Cz * L) ^ 2 / (T * L * ig)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; simp
      _ ≤ T * ((36 * Cz * L) ^ 2 / (T * L * ig)) :=
          mul_le_mul_of_nonneg_right (Nat.floor_le hT_pos.le) (by positivity)
      _ = ((36 * Cz) ^ 2 / ig) * L := by
          field_simp [hT_pos.ne', hL_pos.ne', ig_pos.ne']
      _ ≤ Cmain * L := by
          dsimp only [Cmain]
          have : (36 * Cz) ^ 2 / ig ≤ ((36 * Cz) ^ 2 + 1) / ig :=
            div_le_div_of_nonneg_right (by linarith) ig_pos.le
          exact mul_le_mul_of_nonneg_right this hL_pos.le
  refine ⟨hmain_bd, ?_⟩
  -- Parseval tail bound
  let K : Finset ℤ := (Finset.Icc 1 ⌊T⌋₊).image Nat.cast
  have hK_sum : (∑ n ∈ K, ‖sF n‖ ^ 2) = ∑ k ∈ Finset.Icc 1 ⌊T⌋₊, ‖sF (k : ℤ)‖ ^ 2 :=
    Finset.sum_image (fun a _ b _ h => Nat.cast_injective h)
  let α : ℤ → ℝ := fun n => ‖sF n‖ ^ 2
  let α_in : ℤ → ℝ := fun n => if n ∈ K then α n else 0
  let α_out : ℤ → ℝ := fun n => if n ∈ K then 0 else α n
  have hα : HasSum α (zeroEnergyH F T u) := hasSum_scaled_zeroMain F hT u
  have hα_in : HasSum α_in (∑ n ∈ K, α n) := by
    have h : HasSum α_in (∑ n ∈ K, α_in n) :=
      hasSum_sum_of_ne_finset_zero (fun n hn => ite_eq_right hn)
    have heq : (∑ n ∈ K, α_in n) = ∑ n ∈ K, α n :=
      Finset.sum_congr rfl fun n hn => ite_eq_left hn
    rwa [heq] at h
  have hα_out_eq : α_out = fun n => α n - α_in n := by
    ext n; dsimp only [α_out, α_in]; split_ifs <;> ring
  have hα_out : HasSum α_out (zeroEnergyH F T u - ∑ n ∈ K, α n) := by
    rw [hα_out_eq]; exact hα.sub hα_in
  have hdiff_eq : zeroEnergyH F T u - ∑ k ∈ Finset.Icc 1 ⌊T⌋₊, ‖sF (k : ℤ)‖ ^ 2 =
      ∑' n : ℤ, α_out n := by
    rw [← hK_sum]; exact hα_out.tsum_eq.symm
  have hdiff_nn : 0 ≤ zeroEnergyH F T u - ∑ k ∈ Finset.Icc 1 ⌊T⌋₊, ‖sF (k : ℤ)‖ ^ 2 := by
    rw [← hK_sum]
    exact hα_out.nonneg fun n => by dsimp only [α_out, α]; split_ifs <;> positivity
  rw [abs_sub_comm, abs_of_nonneg hdiff_nn, hdiff_eq]
  -- Pointwise bounds outside K
  have hneg_pt : ∀ j : ℕ,
      ‖zeroMainRaw F u (-((j + 1 : ℕ) : ℤ))‖ ^ 2 ≤
        (9 * Cin * L) ^ 2 * ((1 : ℝ) / (1 + 0 + (j : ℝ)) ^ 2) := by
    intro j
    let n : ℤ := -((j + 1 : ℕ) : ℤ)
    have hnr : (n : ℝ) = -((j : ℝ) + 1) := by dsimp [n]; push_cast; ring
    have hn_lt : (n : ℝ) < 0 := by rw [hnr]; linarith [Nat.cast_nonneg (α := ℝ) j]
    have hraw := zeroMainRaw_le_posNum_cauchy Z hRH T u n
    have hin_bd := (hIn T hT2).1 (n : ℝ) hn_lt
    have hden : 1 + (j : ℝ) ≤ 1 + -(n : ℝ) := by rw [hnr]; linarith
    have h1 : ‖zeroMainRaw F u n‖ ≤ (9 * Cin * L) / (1 + (j : ℝ)) := by
      calc
        ‖zeroMainRaw F u n‖
          ≤ (9 / 2 : ℝ) * (Cin * Real.log (T + 3) / (1 + -(n : ℝ))) :=
            hraw.trans (mul_le_mul_of_nonneg_left hin_bd (by norm_num))
        _ ≤ (9 / 2 : ℝ) * (Cin * (2 * L) / (1 + -(n : ℝ))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hlogT3 hCin.le) (by linarith)
        _ = (9 * Cin * L) / (1 + -(n : ℝ)) := by ring
        _ ≤ (9 * Cin * L) / (1 + (j : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq ?_
    rw [div_pow]; ring
  have hhi_pt : ∀ j : ℕ,
      ‖zeroMainRaw F u ((⌊T⌋₊ + 1 : ℤ) + (j : ℤ))‖ ^ 2 ≤
        (9 * Cin * L) ^ 2 * ((1 : ℝ) / (1 + 0 + (j : ℝ)) ^ 2) := by
    intro j
    let n : ℤ := (⌊T⌋₊ + 1 : ℤ) + (j : ℤ)
    have hnr : (n : ℝ) = (⌊T⌋₊ : ℝ) + 1 + (j : ℝ) := by dsimp [n]; push_cast; ring
    have hfl_gt : T < (⌊T⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one T
    have hn_gt : T < (n : ℝ) := by rw [hnr]; linarith [Nat.cast_nonneg (α := ℝ) j]
    have hraw := zeroMainRaw_le_posNum_cauchy Z hRH T u n
    have hin_bd := (hIn T hT2).2 (n : ℝ) hn_gt
    have hden : 1 + (j : ℝ) ≤ 1 + ((n : ℝ) - T) := by rw [hnr]; linarith
    have h1 : ‖zeroMainRaw F u n‖ ≤ (9 * Cin * L) / (1 + (j : ℝ)) := by
      calc
        ‖zeroMainRaw F u n‖
          ≤ (9 / 2 : ℝ) * (Cin * Real.log (T + 3) / (1 + ((n : ℝ) - T))) :=
            hraw.trans (mul_le_mul_of_nonneg_left hin_bd (by norm_num))
        _ ≤ (9 / 2 : ℝ) * (Cin * (2 * L) / (1 + ((n : ℝ) - T))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hlogT3 hCin.le) (by linarith)
        _ = (9 * Cin * L) / (1 + ((n : ℝ) - T)) := by ring
        _ ≤ (9 * Cin * L) / (1 + (j : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq ?_
    rw [div_pow]; ring
  -- Bound every finite sum of α_out
  refine Real.tsum_le_of_sum_le (fun n => by dsimp only [α_out, α]; split_ifs <;> positivity) ?_
  intro S
  let M : ℕ := S.sup Int.natAbs + 1
  let A0 : Finset ℤ := {0}
  let Aneg : Finset ℤ := (Finset.range M).image (fun j : ℕ => -((j + 1 : ℕ) : ℤ))
  let Ahi : Finset ℤ := (Finset.range M).image (fun j : ℕ => (⌊T⌋₊ + 1 : ℤ) + (j : ℤ))
  have hsub : S.filter (fun n : ℤ => n ∉ K) ⊆ (A0 ∪ Aneg) ∪ Ahi := by
    intro n hn
    obtain ⟨hnS, hnK⟩ := Finset.mem_filter.mp hn
    have hna : n.natAbs < M := Nat.lt_succ_of_le (Finset.le_sup (f := Int.natAbs) hnS)
    rw [Finset.mem_union, Finset.mem_union]
    rcases lt_trichotomy n 0 with hlt | rfl | hgt
    · left; right
      refine Finset.mem_image.mpr ⟨(-n - 1).toNat, Finset.mem_range.mpr (by omega), by omega⟩
    · left; left; exact Finset.mem_singleton_self 0
    · right
      have hge_T : (⌊T⌋₊ + 1 : ℤ) ≤ n := by
        by_contra hlt_T
        apply hnK
        refine Finset.mem_image.mpr ⟨n.toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      refine Finset.mem_image.mpr
        ⟨(n - (⌊T⌋₊ + 1 : ℤ)).toNat, Finset.mem_range.mpr (by omega), by omega⟩
  have hS_eq : ∑ n ∈ S, α_out n =
      (1 / (T * L * ig)) * ∑ n ∈ S.filter (fun n : ℤ => n ∉ K), ‖zeroMainRaw F u n‖ ^ 2 := by
    have h1 : ∑ n ∈ S, α_out n = ∑ n ∈ S.filter (fun n : ℤ => n ∉ K), α n := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      dsimp only [α_out]; split_ifs <;> rfl
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    dsimp only [α]; rw [hsF_sq]; ring
  rw [hS_eq]
  have hraw_sum : ∑ n ∈ S.filter (fun n : ℤ => n ∉ K), ‖zeroMainRaw F u n‖ ^ 2 ≤
      ((36 * Cz) ^ 2 + 4 * (9 * Cin) ^ 2) * L ^ 2 := by
    have h0_bd : ∑ n ∈ A0, ‖zeroMainRaw F u n‖ ^ 2 ≤ (36 * Cz) ^ 2 * L ^ 2 := by
      simp only [A0, Finset.sum_singleton]
      have habs0 : |((0 : ℤ) : ℝ)| ≤ T := by simp [hT_pos.le]
      exact (pow_le_pow_left₀ (norm_nonneg _) (hin_pt 0 habs0) 2).trans_eq (by ring)
    have hneg_bd : ∑ n ∈ Aneg, ‖zeroMainRaw F u n‖ ^ 2 ≤ 2 * (9 * Cin) ^ 2 * L ^ 2 := by
      have hinj : ∀ a ∈ Finset.range M, ∀ b ∈ Finset.range M,
          -((a + 1 : ℕ) : ℤ) = -((b + 1 : ℕ) : ℤ) → a = b := by
        intro a _ b _ h; omega
      rw [Finset.sum_image hinj]
      calc
        ∑ j ∈ Finset.range M, ‖zeroMainRaw F u (-((j + 1 : ℕ) : ℤ))‖ ^ 2
          ≤ ∑ j ∈ Finset.range M, (9 * Cin * L) ^ 2 * ((1 : ℝ) / (1 + 0 + (j : ℝ)) ^ 2) :=
            Finset.sum_le_sum fun j _ => hneg_pt j
        _ = (9 * Cin * L) ^ 2 * ∑ j ∈ Finset.range M, (1 : ℝ) / (1 + 0 + (j : ℝ)) ^ 2 := by
            rw [← Finset.mul_sum]
        _ ≤ (9 * Cin * L) ^ 2 * (2 / (1 + 0)) :=
            mul_le_mul_of_nonneg_left (sum_inv_sq_shift_le 0 le_rfl M) (by positivity)
        _ = 2 * (9 * Cin) ^ 2 * L ^ 2 := by ring
    have hhi_bd : ∑ n ∈ Ahi, ‖zeroMainRaw F u n‖ ^ 2 ≤ 2 * (9 * Cin) ^ 2 * L ^ 2 := by
      have hinj : ∀ a ∈ Finset.range M, ∀ b ∈ Finset.range M,
          (⌊T⌋₊ + 1 : ℤ) + (a : ℤ) = (⌊T⌋₊ + 1 : ℤ) + (b : ℤ) → a = b := by
        intro a _ b _ h; omega
      rw [Finset.sum_image hinj]
      calc
        ∑ j ∈ Finset.range M, ‖zeroMainRaw F u ((⌊T⌋₊ + 1 : ℤ) + (j : ℤ))‖ ^ 2
          ≤ ∑ j ∈ Finset.range M, (9 * Cin * L) ^ 2 * ((1 : ℝ) / (1 + 0 + (j : ℝ)) ^ 2) :=
            Finset.sum_le_sum fun j _ => hhi_pt j
        _ = (9 * Cin * L) ^ 2 * ∑ j ∈ Finset.range M, (1 : ℝ) / (1 + 0 + (j : ℝ)) ^ 2 := by
            rw [← Finset.mul_sum]
        _ ≤ (9 * Cin * L) ^ 2 * (2 / (1 + 0)) :=
            mul_le_mul_of_nonneg_left (sum_inv_sq_shift_le 0 le_rfl M) (by positivity)
        _ = 2 * (9 * Cin) ^ 2 * L ^ 2 := by ring
    have hu1 := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun n _ _ => (sq_nonneg ‖zeroMainRaw F u n‖))
    have hu2 := sum_union_le_of_nonneg (s := A0 ∪ Aneg) (t := Ahi)
      (fun n => sq_nonneg ‖zeroMainRaw F u n‖)
    have hu3 := sum_union_le_of_nonneg (s := A0) (t := Aneg)
      (fun n => sq_nonneg ‖zeroMainRaw F u n‖)
    linarith
  calc
    (1 / (T * L * ig)) * ∑ n ∈ S.filter (fun n : ℤ => n ∉ K), ‖zeroMainRaw F u n‖ ^ 2
      ≤ (1 / (T * L * ig)) * (((36 * Cz) ^ 2 + 4 * (9 * Cin) ^ 2) * L ^ 2) :=
        mul_le_mul_of_nonneg_left hraw_sum (by positivity)
    _ = (((36 * Cz) ^ 2 + 4 * (9 * Cin) ^ 2) / ig) * L / T := by
        field_simp [hT_pos.ne', hL_pos.ne', ig_pos.ne']
    _ ≤ Ctail * L / T := by
        dsimp only [Ctail]
        refine div_le_div_of_nonneg_right ?_ hT_pos.le
        refine mul_le_mul_of_nonneg_right ?_ hL_pos.le
        exact div_le_div_of_nonneg_right (by linarith) ig_pos.le

/-! ### Part 3: Final `T^{-1/8} (log T)^3` energy assembly -/

lemma positiveOrdinates_mem_iff_zeta_zero (hRH : RiemannHypothesis) (T y : ℝ) :
    y ∈ AM110Seed.positiveOrdinates hRH T ↔
      0 < y ∧ y ≤ T ∧ riemannZeta (AM110Seed.critPt y) = 0 := by
  rw [AM110Seed.positiveOrdinates_spec, Set.mem_Ioc, AM110Seed.ord_pos_iff,
      mem_criticalStripZeros, AM110Seed.critPt_re]
  constructor
  · rintro ⟨⟨hy1, hy2⟩, hz, _, _⟩
    exact ⟨hy1, hy2, hz⟩
  · rintro ⟨hy1, hy2, hz⟩
    exact ⟨⟨hy1, hy2⟩, hz, by norm_num, by norm_num⟩

theorem by22_main (hRH : RiemannHypothesis) (A : ℝ) (hA : 1 < A) :
    ∃ B T₀ : ℝ, 0 < B ∧ 3 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
      let L := Real.log T
      ∃ F : Finset ℝ,
        (∀ y : ℝ, y ∈ F ↔ 0 < y ∧ y ≤ T ∧ riemannZeta (AM110Seed.critPt y) = 0) ∧
        (∀ y ∈ F, 0 < AM110Seed.ord y) ∧
        ∀ u : ℝ, L / 2 ≤ u → u ≤ A * L →
          |primeEnergy T u - zeroEnergyH F T u| ≤ B * L ^ 3 / T ^ (1 / 8 : ℝ) := by
  obtain ⟨Cerr, hCerr, hErr⟩ := total_error_energy_le hRH hA
  obtain ⟨Cmain, Ctail, hCmain, hCtail, hZero⟩ := zeroMain_in_and_tail_bounds hRH
  let B : ℝ := Cmain + 9 * Cerr + Ctail
  refine ⟨B, 64, by dsimp [B]; positivity, by norm_num, ?_⟩
  intro T hT L
  let F := AM110Seed.positiveOrdinates hRH T
  refine ⟨F, fun y => positiveOrdinates_mem_iff_zeta_zero hRH T y,
    fun y hy => ((AM110Seed.positiveOrdinates_spec hRH T y).mp hy).2, ?_⟩
  intro u hu_lo hu_hi
  have hT3 : 3 ≤ T := by linarith
  have hT_pos : 0 < T := by linarith
  have hL_ge1 : 1 ≤ L := by
    have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    exact (Real.le_log_iff_exp_le hT_pos).mpr (he3.trans hT3)
  have hL_pos : 0 < L := by linarith
  have hT18_pos : 0 < T ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hT_pos _
  have hT18_le_T : T ^ (1 / 8 : ℝ) ≤ T := by
    have h1 := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ T)
      (by norm_num : (1 / 8 : ℝ) ≤ 1)
    rwa [Real.rpow_one] at h1
  have hT14_eq : T ^ (1 / 4 : ℝ) = T ^ (1 / 8 : ℝ) * T ^ (1 / 8 : ℝ) := by
    rw [← Real.rpow_add hT_pos]; norm_num
  have hL_le_8T18 : L ≤ 8 * T ^ (1 / 8 : ℝ) := by
    have hexp_eq : Real.exp (L * (1 / 8 : ℝ)) = T ^ (1 / 8 : ℝ) := by
      rw [Real.rpow_def_of_pos hT_pos]
    have h1 : L * (1 / 8 : ℝ) ≤ Real.exp (L * (1 / 8 : ℝ)) :=
      (by linarith : L * (1 / 8 : ℝ) ≤ L * (1 / 8 : ℝ) + 1).trans
        (Real.add_one_le_exp (L * (1 / 8 : ℝ)))
    rw [hexp_eq] at h1
    linarith
  let sF : ℤ → ℂ := fun n => zeroMainRaw F u n / ((Real.sqrt (T * L * ig) : ℝ) : ℂ)
  let zP : ℕ → ℂ := fun k => ∑ p ∈ window u, zTerm T u p k
  obtain ⟨hmain_le, htail_le⟩ := hZero T hT3 u
  have herr_le := hErr T hT u hu_lo hu_hi
  let r : ℝ := L ^ 2 / T ^ (1 / 8 : ℝ)
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hdiff1 : |primeEnergy T u - ∑ k ∈ Finset.Icc 1 ⌊T⌋₊, ‖sF (k : ℤ)‖ ^ 2| ≤
      (Cmain + 9 * Cerr) * L ^ 3 / T ^ (1 / 8 : ℝ) := by
    have hpe : primeEnergy T u = ∑ k ∈ Finset.Icc 1 ⌊T⌋₊, ‖zP k‖ ^ 2 := by
      unfold primeEnergy
      refine Finset.sum_congr rfl fun k _ => Complex.normSq_eq_norm_sq _
    rw [hpe, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hstep_sum : ∑ k ∈ Finset.Icc 1 ⌊T⌋₊, |‖zP k‖ ^ 2 - ‖sF (k : ℤ)‖ ^ 2| ≤
        r * (∑ k ∈ Finset.Icc 1 ⌊T⌋₊, ‖sF (k : ℤ)‖ ^ 2) +
          (1 + 1 / r) * (∑ k ∈ Finset.Icc 1 ⌊T⌋₊, ‖sF (k : ℤ) + zP k‖ ^ 2) := by
      calc
        ∑ k ∈ Finset.Icc 1 ⌊T⌋₊, |‖zP k‖ ^ 2 - ‖sF (k : ℤ)‖ ^ 2|
          ≤ ∑ k ∈ Finset.Icc 1 ⌊T⌋₊,
              (r * ‖sF (k : ℤ)‖ ^ 2 + (1 + 1 / r) * ‖sF (k : ℤ) + zP k‖ ^ 2) :=
            Finset.sum_le_sum fun k _ => MEdge.energy_step (sF (k : ℤ)) (zP k) hr_pos
        _ = r * (∑ k ∈ Finset.Icc 1 ⌊T⌋₊, ‖sF (k : ℤ)‖ ^ 2) +
              (1 + 1 / r) * (∑ k ∈ Finset.Icc 1 ⌊T⌋₊, ‖sF (k : ℤ) + zP k‖ ^ 2) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    refine hstep_sum.trans ?_
    have hpart1 : r * (∑ k ∈ Finset.Icc 1 ⌊T⌋₊, ‖sF (k : ℤ)‖ ^ 2) ≤
        Cmain * L ^ 3 / T ^ (1 / 8 : ℝ) := by
      calc
        r * (∑ k ∈ Finset.Icc 1 ⌊T⌋₊, ‖sF (k : ℤ)‖ ^ 2)
          ≤ (L ^ 2 / T ^ (1 / 8 : ℝ)) * (Cmain * L) :=
            mul_le_mul_of_nonneg_left hmain_le hr_pos.le
        _ = Cmain * L ^ 3 / T ^ (1 / 8 : ℝ) := by ring
    have hpart2 : (1 + 1 / r) * (∑ k ∈ Finset.Icc 1 ⌊T⌋₊, ‖sF (k : ℤ) + zP k‖ ^ 2) ≤
        9 * Cerr * L ^ 3 / T ^ (1 / 8 : ℝ) := by
      have hm1 : (1 + 1 / r) * (∑ k ∈ Finset.Icc 1 ⌊T⌋₊, ‖sF (k : ℤ) + zP k‖ ^ 2) ≤
          (1 + 1 / r) * (Cerr * L ^ 4 / T ^ (1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left herr_le (by positivity)
      refine hm1.trans ?_
      have halg : (1 + 1 / r) * (Cerr * L ^ 4 / T ^ (1 / 4 : ℝ)) =
          Cerr * (L / T ^ (1 / 8 : ℝ)) * (L ^ 3 / T ^ (1 / 8 : ℝ)) +
            Cerr * L ^ 2 / T ^ (1 / 8 : ℝ) := by
        dsimp only [r]
        rw [hT14_eq]
        field_simp [hL_pos.ne', hT18_pos.ne']
      rw [halg]
      have ha1 : Cerr * (L / T ^ (1 / 8 : ℝ)) * (L ^ 3 / T ^ (1 / 8 : ℝ)) ≤
          8 * Cerr * L ^ 3 / T ^ (1 / 8 : ℝ) := by
        have hdiv8 : L / T ^ (1 / 8 : ℝ) ≤ 8 := (div_le_iff₀ hT18_pos).mpr hL_le_8T18
        calc
          Cerr * (L / T ^ (1 / 8 : ℝ)) * (L ^ 3 / T ^ (1 / 8 : ℝ))
            ≤ Cerr * 8 * (L ^ 3 / T ^ (1 / 8 : ℝ)) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hdiv8 hCerr.le) (by positivity)
          _ = 8 * Cerr * L ^ 3 / T ^ (1 / 8 : ℝ) := by ring
      have ha2 : Cerr * L ^ 2 / T ^ (1 / 8 : ℝ) ≤ Cerr * L ^ 3 / T ^ (1 / 8 : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ hT18_pos.le
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL_ge1 (by omega)) hCerr.le
      linarith [show 8 * Cerr * L ^ 3 / T ^ (1 / 8 : ℝ) + Cerr * L ^ 3 / T ^ (1 / 8 : ℝ) =
        9 * Cerr * L ^ 3 / T ^ (1 / 8 : ℝ) by ring]
    linarith [show Cmain * L ^ 3 / T ^ (1 / 8 : ℝ) + 9 * Cerr * L ^ 3 / T ^ (1 / 8 : ℝ) =
      (Cmain + 9 * Cerr) * L ^ 3 / T ^ (1 / 8 : ℝ) by ring]
  have hdiff2 : |(∑ k ∈ Finset.Icc 1 ⌊T⌋₊, ‖sF (k : ℤ)‖ ^ 2) - zeroEnergyH F T u| ≤
      Ctail * L ^ 3 / T ^ (1 / 8 : ℝ) := by
    refine htail_le.trans ?_
    have hL13 : L ≤ L ^ 3 := by
      simpa only [pow_one] using pow_le_pow_right₀ hL_ge1 (by omega : 1 ≤ 3)
    calc
      Ctail * L / T ≤ Ctail * L ^ 3 / T :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hL13 hCtail.le) hT_pos.le
      _ ≤ Ctail * L ^ 3 / T ^ (1 / 8 : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hT18_pos hT18_le_T
  have htri : |primeEnergy T u - zeroEnergyH F T u| ≤
      |primeEnergy T u - ∑ k ∈ Finset.Icc 1 ⌊T⌋₊, ‖sF (k : ℤ)‖ ^ 2| +
        |(∑ k ∈ Finset.Icc 1 ⌊T⌋₊, ‖sF (k : ℤ)‖ ^ 2) - zeroEnergyH F T u| := by
    have hsplit : primeEnergy T u - zeroEnergyH F T u =
        (primeEnergy T u - ∑ k ∈ Finset.Icc 1 ⌊T⌋₊, ‖sF (k : ℤ)‖ ^ 2) +
          ((∑ k ∈ Finset.Icc 1 ⌊T⌋₊, ‖sF (k : ℤ)‖ ^ 2) - zeroEnergyH F T u) := by ring
    rw [hsplit]
    exact abs_add_le _ _
  refine htri.trans ?_
  dsimp only [B]
  linarith [show (Cmain + 9 * Cerr) * L ^ 3 / T ^ (1 / 8 : ℝ) +
      Ctail * L ^ 3 / T ^ (1 / 8 : ℝ) =
      (Cmain + 9 * Cerr + Ctail) * L ^ 3 / T ^ (1 / 8 : ℝ) by ring]

end

end Conjectures.TriangleLogSaving.By22
