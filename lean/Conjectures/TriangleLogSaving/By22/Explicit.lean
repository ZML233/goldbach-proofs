import Conjectures.TriangleLogSaving.By22.PrimePower

namespace Conjectures.TriangleLogSaving.By22

open MeasureTheory Set Filter Finset AM110Seed AnalyticNumberTheory.RiemannZeta
open Conjectures.TriangleLogSaving.Pc04.ZeroBlocks
open scoped Interval ArithmeticFunction.vonMangoldt

noncomputable section

def fc (u s x : ℝ) : ℝ := g (x - u) * Real.cos (s * (x - u))

def fs (u s x : ℝ) : ℝ := g (x - u) * Real.sin (s * (x - u))

def shiftPlot (u s : ℝ) (w : ℂ) : ℂ :=
  Complex.exp ((w - 1 / 2) * (u : ℂ)) * phi (w - 1 / 2 + MEdge.cz s)

lemma fc_cont (u s : ℝ) : Continuous (fc u s) := by
  unfold fc; exact (g_cont.comp (continuous_id.sub continuous_const)).mul (by fun_prop)

lemma fs_cont (u s : ℝ) : Continuous (fs u s) := by
  unfold fs; exact (g_cont.comp (continuous_id.sub continuous_const)).mul (by fun_prop)

lemma fc_out (u s x : ℝ) (hx : b ≤ |x - u|) : fc u s x = 0 := by
  unfold fc; rw [g_out hx, zero_mul]

lemma fs_out (u s x : ℝ) (hx : b ≤ |x - u|) : fs u s x = 0 := by
  unfold fs; rw [g_out hx, zero_mul]

lemma fc_nonpos_zero {u : ℝ} (hu : b ≤ u) (s : ℝ) {x : ℝ} (hx : x ≤ 0) : fc u s x = 0 := by
  apply fc_out
  exact (show b ≤ -(x - u) by linarith).trans (neg_le_abs _)

lemma fs_nonpos_zero {u : ℝ} (hu : b ≤ u) (s : ℝ) {x : ℝ} (hx : x ≤ 0) : fs u s x = 0 := by
  apply fs_out
  exact (show b ≤ -(x - u) by linarith).trans (neg_le_abs _)

lemma shift_lap_eq_interval {f : ℝ → ℝ} (u : ℝ)
    (hout : ∀ x : ℝ, b ≤ |x - u| → f x = 0) (z : ℂ) :
    AM110Seed.lap f z = ∫ x in (u - b)..(u + b), (f x : ℂ) * MEdge.jet z x := by
  rw [intervalIntegral.integral_of_le (by linarith [b_pos] : u - b ≤ u + b)]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have habs : b ≤ |x - u| := by
    by_contra hlt
    push Not at hlt
    obtain ⟨h1, h2⟩ := abs_lt.mp hlt
    exact hx ⟨by linarith, by linarith⟩
  rw [hout x habs, Complex.ofReal_zero, zero_mul]

lemma shift_pole_eq_lap {f : ℝ → ℝ} (hn : ∀ x : ℝ, x ≤ 0 → f x = 0) (w : ℂ) :
    AM110Seed.physicalPole f w = AM110Seed.lap f (w - 1 / 2) := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  rw [hn x (le_of_not_gt hx), Complex.ofReal_zero, zero_mul]

lemma lap_shift_mix (u s : ℝ) (z : ℂ) :
    AM110Seed.lap (fc u s) z + AM110Seed.lap (fs u s) z * Complex.I =
      Complex.exp (z * (u : ℂ)) * phi (z + MEdge.cz s) := by
  have hc : Continuous (fun x : ℝ => (fc u s x : ℂ) * MEdge.jet z x) :=
    (Complex.continuous_ofReal.comp (fc_cont u s)).mul (MEdge.jet_cont z)
  have hs : Continuous (fun x : ℝ => (fs u s x : ℂ) * MEdge.jet z x * Complex.I) :=
    ((Complex.continuous_ofReal.comp (fs_cont u s)).mul (MEdge.jet_cont z)).mul continuous_const
  rw [shift_lap_eq_interval u (fc_out u s) z, shift_lap_eq_interval u (fs_out u s) z,
      ← intervalIntegral.integral_mul_const,
      ← intervalIntegral.integral_add (hc.intervalIntegrable _ _) (hs.intervalIntegrable _ _)]
  have hpoint : ∀ x : ℝ,
      (fc u s x : ℂ) * MEdge.jet z x + (fs u s x : ℂ) * MEdge.jet z x * Complex.I =
      Complex.exp (z * (u : ℂ)) * ((g (x - u) : ℂ) * MEdge.jet (z + MEdge.cz s) (x - u)) := by
    intro x
    unfold fc fs MEdge.jet MEdge.cz
    have hcs : ((Real.cos (s * (x - u)) : ℝ) : ℂ) +
        ((Real.sin (s * (x - u)) : ℝ) : ℂ) * Complex.I =
        Complex.exp (((s * (x - u) : ℝ) : ℂ) * Complex.I) :=
      (Complex.exp_ofReal_mul_I (s * (x - u))).symm
    calc
      (g (x - u) * Real.cos (s * (x - u)) : ℝ) * Complex.exp (z * (x : ℂ)) +
          (g (x - u) * Real.sin (s * (x - u)) : ℝ) * Complex.exp (z * (x : ℂ)) * Complex.I
        = (g (x - u) : ℂ) * Complex.exp (z * (x : ℂ)) *
            (((Real.cos (s * (x - u)) : ℝ) : ℂ) +
              ((Real.sin (s * (x - u)) : ℝ) : ℂ) * Complex.I) := by
            push_cast; ring
      _ = (g (x - u) : ℂ) *
            (Complex.exp (z * (x : ℂ)) * Complex.exp (((s * (x - u) : ℝ) : ℂ) * Complex.I)) := by
            rw [hcs]; ring
      _ = Complex.exp (z * (u : ℂ)) *
            ((g (x - u) : ℂ) * Complex.exp ((z + (s : ℂ) * Complex.I) * ((x - u : ℝ) : ℂ))) := by
            rw [← Complex.exp_add, mul_left_comm (Complex.exp (z * (u : ℂ))), ← Complex.exp_add]
            congr 2; push_cast; ring
  simp_rw [hpoint, intervalIntegral.integral_const_mul]
  congr 1
  have hcomp := intervalIntegral.integral_comp_sub_right
    (fun v : ℝ => (g v : ℂ) * MEdge.jet (z + MEdge.cz s) v) u (a := u - b) (b := u + b)
  rw [show u - b - u = -b by ring, show u + b - u = b by ring] at hcomp
  rw [hcomp, phi_eq_intervalIntegral]

lemma lap_shift_diff (u s : ℝ) (z : ℂ) :
    AM110Seed.lap (fc u s) z - AM110Seed.lap (fs u s) z * Complex.I =
      Complex.exp (z * (u : ℂ)) * phi (z + MEdge.cz (-s)) := by
  have hfc : fc u (-s) = fc u s := by ext x; simp [fc]
  have hfs : fs u (-s) = fun x => -(fs u s x) := by ext x; simp [fs]
  have hlap : AM110Seed.lap (fs u (-s)) z = -AM110Seed.lap (fs u s) z := by
    simp [AM110Seed.lap, hfs, integral_neg]
  have hm := lap_shift_mix u (-s) z
  rw [hfc, hlap, neg_mul, ← sub_eq_add_neg] at hm
  exact hm

def shiftCeiling (u s : ℝ) : ℝ := Real.exp ((3 / 2 : ℝ) * u) * (99 * (1 + |s|) ^ 2)

lemma shiftCeiling_nonneg (u s : ℝ) : 0 ≤ shiftCeiling u s := by
  unfold shiftCeiling; positivity

lemma shift_lines_est (u s t : ℝ) :
    ‖AM110Seed.linefun (fc u s) t‖ ≤ shiftCeiling u s / (1 + |t|) ^ 2 ∧
    ‖AM110Seed.linefun (fs u s) t‖ ≤ shiftCeiling u s / (1 + |t|) ^ 2 := by
  have hexp : ‖Complex.exp (AM110Seed.line t * (u : ℂ))‖ = Real.exp ((3 / 2 : ℝ) * u) := by
    rw [Complex.norm_exp, Complex.mul_re, AM110Seed.line_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero]
  have hp : ‖AM110Seed.linefun (fc u s) t + AM110Seed.linefun (fs u s) t * Complex.I‖ ≤
      shiftCeiling u s / (1 + |t|) ^ 2 := by
    unfold AM110Seed.linefun
    rw [lap_shift_mix, norm_mul, hexp]
    refine (mul_le_mul_of_nonneg_left (phi_line_bound s t) (Real.exp_pos _).le).trans_eq ?_
    unfold shiftCeiling; ring
  have hm : ‖AM110Seed.linefun (fc u s) t - AM110Seed.linefun (fs u s) t * Complex.I‖ ≤
      shiftCeiling u s / (1 + |t|) ^ 2 := by
    unfold AM110Seed.linefun
    rw [lap_shift_diff, norm_mul, hexp]
    refine (mul_le_mul_of_nonneg_left (phi_line_bound (-s) t) (Real.exp_pos _).le).trans_eq ?_
    unfold shiftCeiling; rw [abs_neg]; ring
  simpa only [norm_mul, Complex.norm_I, mul_one] using MEdge.half_norm hp hm

lemma shift_formula_base (Z : ZetaZeroEnumeration) {u : ℝ} (hu : b ≤ u) {f : ℝ → ℝ}
    (hc : Continuous f) (hout : ∀ x : ℝ, b ≤ |x - u| → f x = 0)
    (s : ℝ) (hb : ∀ t : ℝ, ‖AM110Seed.linefun f t‖ ≤ shiftCeiling u s / (1 + |t|) ^ 2) :
    MEdge.Formula Z f := by
  have h0 : ∀ x : ℝ, x ≤ 0 → f x = 0 := fun x hx =>
    hout x ((show b ≤ -(x - u) by linarith).trans (neg_le_abs _))
  have hi : Integrable (AM110Seed.lineWeight f) := by
    refine AM110Tent.integrable_compact_lap hc (r := u + b) ?_ _
    intro x hx
    by_cases hx0 : x ≤ 0
    · exact h0 x hx0
    · rw [abs_of_pos (not_le.mp hx0)] at hx
      exact hout x ((show b ≤ x - u by linarith).trans (le_abs_self _))
  have hC : Continuous (AM110Seed.lineWeight f) := by unfold AM110Seed.lineWeight; fun_prop
  exact AM110Tent.compare_L1 Z hC hi
    (MEdge.line_integrable hi (shiftCeiling_nonneg u s) hb)
    (h0 0 le_rfl) (shiftCeiling u s) (shiftCeiling_nonneg u s) hb

lemma primeTerm_shift_mix (u s : ℝ) (n : ℕ) :
    AM110Seed.primeTerm (fc u s) n + AM110Seed.primeTerm (fs u s) n * Complex.I =
      mangWave u s n := by
  by_cases hn : n = 0
  · simp [hn, AM110Seed.primeTerm, mangWave]
  unfold AM110Seed.primeTerm mangWave fc fs
  rw [ite_eq_right hn, ite_eq_right hn, ite_eq_right hn]
  have hexp : Complex.exp ((s : ℂ) * Complex.I * ((Real.log (n : ℝ) - u : ℝ) : ℂ)) =
      ((Real.cos (s * (Real.log (n : ℝ) - u)) : ℝ) : ℂ) +
      ((Real.sin (s * (Real.log (n : ℝ) - u)) : ℝ) : ℂ) * Complex.I := by
    rw [show (s : ℂ) * Complex.I * ((Real.log (n : ℝ) - u : ℝ) : ℂ) =
      ((s * (Real.log (n : ℝ) - u) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I]
  rw [hexp]
  push_cast; ring

lemma primeTerm_tsum_finite (u : ℝ) {f : ℝ → ℝ} (hout : ∀ x : ℝ, b ≤ |x - u| → f x = 0) :
    (∑' n : ℕ, AM110Seed.primeTerm f n) =
      ∑ n ∈ Finset.range (⌈2 * Real.exp u⌉₊ + 1), AM110Seed.primeTerm f n := by
  apply tsum_eq_sum
  intro n hn
  by_cases h0 : n = 0
  · simp [AM110Seed.primeTerm, h0]
  have hge : ⌈2 * Real.exp u⌉₊ + 1 ≤ n := not_lt.mp (by simpa [Finset.mem_range] using hn)
  have hgt : 2 * Real.exp u < (n : ℝ) := by
    have h1 : 2 * Real.exp u ≤ (⌈2 * Real.exp u⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈2 * Real.exp u⌉₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hge
    linarith
  have habs : b ≤ |Real.log (n : ℝ) - u| := by
    by_contra hlt
    push Not at hlt
    have := (log_sub_abs_lt_b_iff h0 u).mp hlt
    linarith
  simp [AM110Seed.primeTerm, h0, hout (Real.log (n : ℝ)) habs]

lemma shiftPlot_mix {u : ℝ} (hu : b ≤ u) (s : ℝ) (w : ℂ) :
    AM110Seed.physicalPole (fc u s) w + AM110Seed.physicalPole (fs u s) w * Complex.I =
      shiftPlot u s w := by
  rw [shift_pole_eq_lap (fun x hx => fc_nonpos_zero hu s hx),
      shift_pole_eq_lap (fun x hx => fs_nonpos_zero hu s hx),
      lap_shift_mix]
  rfl

lemma explicit_shift (Z : ZetaZeroEnumeration) {u : ℝ} (hu : b ≤ u) (s : ℝ) :
    Summable (fun n => shiftPlot u s (Z.zero n)) ∧
    Summable (fun n => shiftPlot u s (trivialZetaZero n)) ∧
    (∑ p ∈ window u, primeWave u s p) + ppSum u s =
      shiftPlot u s 1 -
        (∑' n, shiftPlot u s (Z.zero n)) -
        (∑' n, shiftPlot u s (trivialZetaZero n)) := by
  obtain ⟨zc, tc, hc⟩ := shift_formula_base Z hu (fc_cont u s) (fc_out u s) s
    (fun t => (shift_lines_est u s t).1)
  obtain ⟨zs, ts, hs⟩ := shift_formula_base Z hu (fs_cont u s) (fs_out u s) s
    (fun t => (shift_lines_est u s t).2)
  have hp : (∑ p ∈ window u, primeWave u s p) + ppSum u s =
      (∑' n, AM110Seed.primeTerm (fc u s) n) +
      (∑' n, AM110Seed.primeTerm (fs u s) n) * Complex.I := by
    rw [← tsum_mangWave_eq u s, tsum_eq_sum (s := Finset.range (⌈2 * Real.exp u⌉₊ + 1))
          (fun n hn => mangWave_eq_zero_of_out hn),
        primeTerm_tsum_finite u (fc_out u s), primeTerm_tsum_finite u (fs_out u s),
        Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ => (primeTerm_shift_mix u s n).symm
  have hz_sum : Summable (fun n => shiftPlot u s (Z.zero n)) := by
    simp_rw [← shiftPlot_mix hu s]
    exact zc.add (zs.mul_right Complex.I)
  have ht_sum : Summable (fun n => shiftPlot u s (trivialZetaZero n)) := by
    simp_rw [← shiftPlot_mix hu s]
    exact tc.add (ts.mul_right Complex.I)
  have hz_eq : (∑' n, shiftPlot u s (Z.zero n)) =
      (∑' n, AM110Seed.physicalPole (fc u s) (Z.zero n)) +
      (∑' n, AM110Seed.physicalPole (fs u s) (Z.zero n)) * Complex.I := by
    simp_rw [← shiftPlot_mix hu s]
    rw [zc.tsum_add (zs.mul_right Complex.I), tsum_mul_right]
  have ht_eq : (∑' n, shiftPlot u s (trivialZetaZero n)) =
      (∑' n, AM110Seed.physicalPole (fc u s) (trivialZetaZero n)) +
      (∑' n, AM110Seed.physicalPole (fs u s) (trivialZetaZero n)) * Complex.I := by
    simp_rw [← shiftPlot_mix hu s]
    rw [tc.tsum_add (ts.mul_right Complex.I), tsum_mul_right]
  refine ⟨hz_sum, ht_sum, ?_⟩
  rw [hp, hc, hs, hz_eq, ht_eq, ← shiftPlot_mix hu s 1]
  ring

/-! ### Pole cancellation and truncated zero decomposition -/

def zTerm (T u : ℝ) (p k : ℕ) : ℂ :=
  let v := Real.log ((p : ℝ) / Real.exp u)
  let d := Real.log (p : ℝ) * g v / Real.sqrt ((p : ℝ) * T * Real.log T * ig)
  (d : ℂ) * (Complex.exp (-(k : ℂ) * Complex.I * (v : ℂ)) - coeff k / coeff 0)

def zeroMainRaw (F : Finset ℝ) (u : ℝ) (n : ℤ) : ℂ :=
  ∑ y ∈ F, ((AM110Seed.ord y : ℕ) : ℂ) *
    Complex.exp (Complex.I * (y : ℂ) * (u : ℂ)) *
    phi (((y - (n : ℝ) : ℝ) : ℂ) * Complex.I)

def zeroOut (Z : ZetaZeroEnumeration) (T u : ℝ) (k : ℕ) : ℂ :=
  ∑' n : ℕ, if n ∈ posNum Z T then 0 else shiftPlot u (-(k : ℝ)) (Z.zero n)

lemma shiftPlot_one_neg_nat (u : ℝ) (k : ℕ) :
    shiftPlot u (-(k : ℝ)) 1 = Complex.exp ((1 / 2 : ℂ) * (u : ℂ)) * coeff k := by
  unfold shiftPlot MEdge.cz
  rw [coeff_eq_phi]
  have h1 : ((1 : ℂ) - 1 / 2) * (u : ℂ) = (1 / 2 : ℂ) * (u : ℂ) := by ring
  have h2 : (1 : ℂ) - 1 / 2 + (((-(k : ℝ) : ℝ) : ℂ)) * Complex.I =
      (1 / 2 : ℂ) - (k : ℂ) * Complex.I := by push_cast; ring
  rw [h1, h2]

lemma shiftPlot_zero_on_rh (hRH : RiemannHypothesis) (u : ℝ) (k : ℕ)
    {ρ : ℂ} (hρ : ρ ∈ CriticalStripZeros) :
    shiftPlot u (-(k : ℝ)) ρ =
      Complex.exp (Complex.I * (ρ.im : ℂ) * (u : ℂ)) *
        phi (((ρ.im - (k : ℝ) : ℝ) : ℂ) * Complex.I) := by
  have hre : ρ.re = 1 / 2 := AM110Seed.root_re hRH hρ
  have hρ_eq : ρ = AM110Seed.critPt ρ.im := (AM110Seed.critPt_eta hre).symm
  have hsub : ρ - 1 / 2 = (ρ.im : ℂ) * Complex.I := by
    conv_lhs => rw [hρ_eq]
    unfold AM110Seed.critPt
    ring
  unfold shiftPlot MEdge.cz
  rw [hsub]
  have h1 : (ρ.im : ℂ) * Complex.I * (u : ℂ) = Complex.I * (ρ.im : ℂ) * (u : ℂ) := by ring
  have h2 : (ρ.im : ℂ) * Complex.I + (((-(k : ℝ) : ℝ) : ℂ)) * Complex.I =
      (((ρ.im - (k : ℝ) : ℝ) : ℂ)) * Complex.I := by push_cast; ring
  rw [h1, h2]

lemma scale_zTerm_sum {T : ℝ} (hT : 3 ≤ T) (u : ℝ) (k : ℕ) :
    ((Real.sqrt (T * Real.log T * ig) : ℝ) : ℂ) * (∑ p ∈ window u, zTerm T u p k) =
      (∑ p ∈ window u, primeWave u (-(k : ℝ)) p) -
        (coeff k / coeff 0) * (∑ p ∈ window u, primeWave u 0 p) := by
  have hL_pos : 0 < Real.log T := Real.log_pos (by linarith)
  have hTL_pos : 0 < T * Real.log T * ig := by
    have := ig_pos; positivity
  have hsq_ne : Real.sqrt (T * Real.log T * ig) ≠ 0 := (Real.sqrt_pos.mpr hTL_pos).ne'
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpP : Nat.Prime p := (Finset.mem_filter.mp hp).2.1
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpP.pos
  have hv : Real.log ((p : ℝ) / Real.exp u) = Real.log (p : ℝ) - u := by
    rw [Real.log_div hp_pos.ne' (Real.exp_pos u).ne', Real.log_exp]
  have hsqrt : Real.sqrt ((p : ℝ) * T * Real.log T * ig) =
      Real.sqrt (p : ℝ) * Real.sqrt (T * Real.log T * ig) := by
    rw [show (p : ℝ) * T * Real.log T * ig = (p : ℝ) * (T * Real.log T * ig) by ring]
    exact Real.sqrt_mul hp_pos.le _
  unfold zTerm primeWave
  dsimp only
  rw [hv, hsqrt]
  have hd_eq : ((Real.sqrt (T * Real.log T * ig) : ℝ) : ℂ) *
      ((Real.log (p : ℝ) * g (Real.log (p : ℝ) - u) /
        (Real.sqrt (p : ℝ) * Real.sqrt (T * Real.log T * ig)) : ℝ) : ℂ) =
      ((Real.log (p : ℝ) * g (Real.log (p : ℝ) - u) / Real.sqrt (p : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]
    congr 1
    have hsqp_ne : Real.sqrt (p : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hp_pos).ne'
    field_simp [hsq_ne, hsqp_ne]
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
  rw [← mul_assoc, hd_eq]
  have hexp_eq : Complex.exp (-(k : ℂ) * Complex.I * ((Real.log (p : ℝ) - u : ℝ) : ℂ)) =
      Complex.exp (((-(k : ℝ) : ℝ) : ℂ) * Complex.I * ((Real.log (p : ℝ) - u : ℝ) : ℂ)) :=
    congrArg Complex.exp (by push_cast; ring)
  rw [hexp_eq]
  ring

lemma zero_split_eq (Z : ZetaZeroEnumeration) (hRH : RiemannHypothesis)
    {u : ℝ} (_hu : b ≤ u) (T : ℝ) (k : ℕ)
    (hz : Summable (fun n => shiftPlot u (-(k : ℝ)) (Z.zero n))) :
    (∑' n : ℕ, shiftPlot u (-(k : ℝ)) (Z.zero n)) =
      zeroMainRaw (AM110Seed.positiveOrdinates hRH T) u (k : ℤ) + zeroOut Z T u k := by
  let keep : ℕ → ℂ := fun n => if n ∈ posNum Z T then shiftPlot u (-(k : ℝ)) (Z.zero n) else 0
  have hkeep_sum : Summable keep :=
    summable_of_ne_finset_zero (s := posNum Z T) (fun n hn => ite_eq_right hn)
  have hout_eq : (fun n => if n ∈ posNum Z T then 0 else shiftPlot u (-(k : ℝ)) (Z.zero n)) =
      fun n => shiftPlot u (-(k : ℝ)) (Z.zero n) - keep n := by
    ext n; dsimp only [keep]; split_ifs <;> ring
  have hout_sum : Summable (fun n => if n ∈ posNum Z T then 0 else shiftPlot u (-(k : ℝ)) (Z.zero n)) := by
    rw [hout_eq]; exact hz.sub hkeep_sum
  have htsum : (∑' n : ℕ, shiftPlot u (-(k : ℝ)) (Z.zero n)) =
      (∑ n ∈ posNum Z T, shiftPlot u (-(k : ℝ)) (Z.zero n)) + zeroOut Z T u k := by
    unfold zeroOut
    have h1 : (∑ n ∈ posNum Z T, shiftPlot u (-(k : ℝ)) (Z.zero n)) = ∑' n, keep n := by
      rw [tsum_eq_sum (s := posNum Z T) (fun n hn => ite_eq_right hn)]
      exact Finset.sum_congr rfl fun n hn => (ite_eq_left hn).symm
    rw [h1, ← hkeep_sum.tsum_add hout_sum]
    refine tsum_congr fun n => ?_
    dsimp only [keep]; split_ifs <;> ring
  rw [htsum]
  congr 1
  have hpt : ∀ n ∈ posNum Z T,
      shiftPlot u (-(k : ℝ)) (Z.zero n) =
        Complex.exp (Complex.I * (((Z.zero n).im : ℝ) : ℂ) * (u : ℂ)) *
          phi ((((Z.zero n).im - (k : ℝ) : ℝ) : ℂ) * Complex.I) := fun n _ =>
    shiftPlot_zero_on_rh hRH u k (Z.mem_strip n)
  rw [Finset.sum_congr rfl hpt]
  have hfull := posNum_sum_eq_full Z hRH (AM110Seed.positiveOrdinates_spec hRH T)
    (fun y : ℝ => Complex.exp (Complex.I * (y : ℂ) * (u : ℂ)) *
      phi (((y - (k : ℝ) : ℝ) : ℂ) * Complex.I))
  rw [hfull]
  unfold zeroMainRaw
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [nsmul_eq_mul, Int.cast_natCast]
  ring

lemma error_identity (Z : ZetaZeroEnumeration) (hRH : RiemannHypothesis)
    {T : ℝ} (hT : 3 ≤ T) {u : ℝ} (hu : b ≤ u) (k : ℕ) :
    ((Real.sqrt (T * Real.log T * ig) : ℝ) : ℂ) * (∑ p ∈ window u, zTerm T u p k) +
      zeroMainRaw (AM110Seed.positiveOrdinates hRH T) u (k : ℤ) =
      -ppSum u (-(k : ℝ)) +
      (coeff k / coeff 0) * ppSum u 0 -
      zeroOut Z T u k +
      (coeff k / coeff 0) * (∑' n, shiftPlot u 0 (Z.zero n)) -
      (∑' n, shiftPlot u (-(k : ℝ)) (trivialZetaZero n)) +
      (coeff k / coeff 0) * (∑' n, shiftPlot u 0 (trivialZetaZero n)) := by
  obtain ⟨hzk, htk, hfk⟩ := explicit_shift Z hu (-(k : ℝ))
  obtain ⟨hz0, ht0, hf0⟩ := explicit_shift Z hu 0
  have hscale := scale_zTerm_sum hT u k
  have hpole_k := shiftPlot_one_neg_nat u k
  have hpole_0 : shiftPlot u 0 1 = Complex.exp ((1 / 2 : ℂ) * (u : ℂ)) * coeff 0 := by
    simpa using shiftPlot_one_neg_nat u 0
  have hc0 : coeff 0 ≠ 0 := coeff_zero_ne_zero
  have hpole_cancel : shiftPlot u (-(k : ℝ)) 1 - (coeff k / coeff 0) * shiftPlot u 0 1 = 0 := by
    rw [hpole_k, hpole_0]
    field_simp [hc0]; ring
  have hz_sp := zero_split_eq Z hRH hu T k hzk
  rw [hscale]
  linear_combination hfk - (coeff k / coeff 0) * hf0 + hpole_cancel - hz_sp

/-! ### L2 error energy bound across `k ∈ Icc 1 ⌊T⌋₊` -/

lemma sum_coeff_ratio_sq_le (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, ‖coeff k / coeff 0‖ ^ 2 ≤ 1152 := by
  have hpt : ∀ k ∈ Finset.Icc 1 N,
      ‖coeff k / coeff 0‖ ^ 2 ≤ 576 * ((1 : ℝ) / (1 + (((k - 1 : ℕ) : ℝ))) ^ 2) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have h1 := coeff_ratio_norm_le k
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
    refine hsq.trans ?_
    have hk_eq : 1 + (((k - 1 : ℕ) : ℝ)) = (k : ℝ) := by
      rw [Nat.cast_sub hk1, Nat.cast_one]; ring
    rw [hk_eq, div_pow, show (24 : ℝ) ^ 2 = 576 by norm_num, mul_one_div]
    refine div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast Nat.pow_pos (by omega : 0 < k)) ?_
    have hle : (k : ℝ) ≤ 1 + (k : ℝ) ^ 2 := by nlinarith
    exact pow_le_pow_left₀ (by positivity) hle 2
  calc
    ∑ k ∈ Finset.Icc 1 N, ‖coeff k / coeff 0‖ ^ 2
      ≤ ∑ k ∈ Finset.Icc 1 N, 576 * ((1 : ℝ) / (1 + (((k - 1 : ℕ) : ℝ))) ^ 2) :=
        Finset.sum_le_sum hpt
    _ = 576 * ∑ j ∈ Finset.range N, (1 : ℝ) / (1 + 0 + (j : ℝ)) ^ 2 := by
        rw [← Finset.mul_sum]
        congr 1
        refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
        · intro k hk; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk; exact Finset.mem_range.mpr (by omega)
        · intro a ha b hb h
          have h1 := (Finset.mem_Icc.mp ha).1; have h2 := (Finset.mem_Icc.mp hb).1; omega
        · intro j hj
          exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩, by omega⟩
        · intro k hk; simp
    _ ≤ 576 * (2 / (1 + 0)) :=
        mul_le_mul_of_nonneg_left (sum_inv_sq_shift_le 0 le_rfl N) (by norm_num)
    _ = 1152 := by norm_num

lemma zeroOut_l2_le (Z : ZetaZeroEnumeration) (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ T u : ℝ, 3 ≤ T →
      ∑ k ∈ Finset.Icc 1 ⌊T⌋₊, ‖zeroOut Z T u k‖ ^ 2 ≤ C * (Real.log T) ^ 2 := by
  obtain ⟨Cz, hCz, hCauchy⟩ := zero_cauchy_sum_le Z hRH
  obtain ⟨Co, hCo, hOut⟩ := out_cauchy_pointwise Z hRH
  refine ⟨1500 * Co ^ 2 + 1, by positivity, fun T u hT => ?_⟩
  have hT2 : 2 ≤ T := by linarith
  have hL_ge1 : 1 ≤ Real.log T := by
    have he3 : Real.exp 1 ≤ 3 := by
      have := Real.exp_one_lt_d9
      linarith
    exact (Real.le_log_iff_exp_le (by linarith)).mpr (he3.trans hT)
  have hlogT3 : Real.log (T + 3) ≤ 2 * Real.log T := by
    have hsq : T + 3 ≤ T ^ 2 := by nlinarith
    calc
      Real.log (T + 3) ≤ Real.log (T ^ 2) := Real.log_le_log (by linarith) hsq
      _ = 2 * Real.log T := by rw [Real.log_pow]; norm_num
  have hpt : ∀ k ∈ Finset.Icc 1 ⌊T⌋₊,
      ‖zeroOut Z T u k‖ ^ 2 ≤
        61 * Co ^ 2 * ((Real.log (T + 3)) ^ 2 * ((1 : ℝ) / (1 + (k : ℝ)) ^ 2) +
          (Real.log (T + 3)) ^ 2 * ((1 : ℝ) / (1 + (T - (k : ℝ))) ^ 2) +
          1 / T) := by
    intro k hk
    obtain ⟨hk1, hkT⟩ := Finset.mem_Icc.mp hk
    have hk_le_T : (k : ℝ) ≤ T := (by exact_mod_cast hkT : (k : ℝ) ≤ (⌊T⌋₊ : ℝ)).trans (Nat.floor_le (by linarith))
    have hk_mem : (k : ℝ) ∈ Set.Icc (0 : ℝ) T := ⟨Nat.cast_nonneg k, hk_le_T⟩
    let g_dom : ℕ → ℝ := fun n =>
      if 0 < (Z.zero n).im ∧ (Z.zero n).im ≤ T then (0 : ℝ)
      else (9 / 2 : ℝ) * (4 / (4 + ((Z.zero n).im - (k : ℝ)) ^ 2))
    have hg_sum : Summable g_dom := by
      obtain ⟨hs, _⟩ := hCauchy (k : ℝ)
      refine Summable.of_nonneg_of_le (fun n => by dsimp [g_dom]; split_ifs <;> positivity) ?_ (hs.mul_left 18)
      intro n
      dsimp only [g_dom]
      split_ifs
      · positivity
      · linarith [show (9 / 2 : ℝ) * (4 / (4 + ((Z.zero n).im - (k : ℝ)) ^ 2)) =
          18 * ((1 : ℝ) / (4 + ((Z.zero n).im - (k : ℝ)) ^ 2)) by ring]
    have hterm_le : ∀ n : ℕ,
        ‖if n ∈ posNum Z T then (0 : ℂ) else shiftPlot u (-(k : ℝ)) (Z.zero n)‖ ≤ g_dom n := by
      intro n
      dsimp only [g_dom]
      by_cases hm : n ∈ posNum Z T
      · have hm' : 0 < (Z.zero n).im ∧ (Z.zero n).im ≤ T := (mem_posNum_iff Z T n).mp hm
        rw [ite_eq_left hm, ite_eq_left hm', norm_zero]
      · have hm' : ¬ (0 < (Z.zero n).im ∧ (Z.zero n).im ≤ T) :=
          fun h => hm ((mem_posNum_iff Z T n).mpr h)
        rw [ite_eq_right hm, ite_eq_right hm',
            shiftPlot_zero_on_rh hRH u k (Z.mem_strip n), norm_mul]
        have hexp1 : ‖Complex.exp (Complex.I * (((Z.zero n).im : ℝ) : ℂ) * (u : ℂ))‖ = 1 := by
          rw [show Complex.I * (((Z.zero n).im : ℝ) : ℂ) * (u : ℂ) =
            ((((Z.zero n).im * u : ℝ) : ℂ) * Complex.I) by push_cast; ring]
          exact Complex.norm_exp_ofReal_mul_I _
        rw [hexp1, one_mul]
        exact (phi_imag_bound ((Z.zero n).im - (k : ℝ))).trans_eq (by ring)
    have hnorm_le : ‖zeroOut Z T u k‖ ≤
        (9 / 2 : ℝ) * Co * (Real.log (T + 3) / (1 + (k : ℝ)) +
          Real.log (T + 3) / (1 + (T - (k : ℝ))) + 1 / Real.sqrt T) := by
      unfold zeroOut
      refine (MEdge.zsum_le hg_sum hterm_le).trans ?_
      have hfactor : g_dom = fun n => (9 / 2 : ℝ) *
          (if 0 < (Z.zero n).im ∧ (Z.zero n).im ≤ T then (0 : ℝ)
           else 4 / (4 + ((Z.zero n).im - (k : ℝ)) ^ 2)) := by
        ext n; dsimp [g_dom]; split_ifs <;> ring
      rw [hfactor, tsum_mul_left, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hOut T hT2 (k : ℝ) hk_mem) (by norm_num)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    refine hsq.trans ?_
    set a := Real.log (T + 3) / (1 + (k : ℝ))
    set c := Real.log (T + 3) / (1 + (T - (k : ℝ)))
    set d := 1 / Real.sqrt T
    have h3sq : (a + c + d) ^ 2 ≤ 3 * (a ^ 2 + c ^ 2 + d ^ 2) := by
      nlinarith [sq_nonneg (a - c), sq_nonneg (a - d), sq_nonneg (c - d)]
    have hd2 : d ^ 2 = 1 / T := by
      dsimp only [d]; rw [div_pow, one_pow, Real.sq_sqrt (by linarith)]
    have ha2 : a ^ 2 = (Real.log (T + 3)) ^ 2 * ((1 : ℝ) / (1 + (k : ℝ)) ^ 2) := by
      dsimp only [a]; rw [div_pow]; ring
    have hc2 : c ^ 2 = (Real.log (T + 3)) ^ 2 * ((1 : ℝ) / (1 + (T - (k : ℝ))) ^ 2) := by
      dsimp only [c]; rw [div_pow]; ring
    have h61 : ((9 / 2 : ℝ) * Co) ^ 2 * 3 ≤ 61 * Co ^ 2 := by nlinarith [sq_nonneg Co]
    calc
      ((9 / 2 : ℝ) * Co * (a + c + d)) ^ 2
        = ((9 / 2 : ℝ) * Co) ^ 2 * (a + c + d) ^ 2 := by ring
      _ ≤ ((9 / 2 : ℝ) * Co) ^ 2 * (3 * (a ^ 2 + c ^ 2 + d ^ 2)) :=
          mul_le_mul_of_nonneg_left h3sq (by positivity)
      _ = (((9 / 2 : ℝ) * Co) ^ 2 * 3) * (a ^ 2 + c ^ 2 + d ^ 2) := by ring
      _ ≤ (61 * Co ^ 2) * (a ^ 2 + c ^ 2 + d ^ 2) :=
          mul_le_mul_of_nonneg_right h61 (by positivity)
      _ = _ := by rw [ha2, hc2, hd2]
  have hsum1 : ∑ k ∈ Finset.Icc 1 ⌊T⌋₊, (1 : ℝ) / (1 + (k : ℝ)) ^ 2 ≤ 2 := by
    calc
      ∑ k ∈ Finset.Icc 1 ⌊T⌋₊, (1 : ℝ) / (1 + (k : ℝ)) ^ 2
        ≤ ∑ k ∈ Finset.range (⌊T⌋₊ + 1), (1 : ℝ) / (1 + 0 + (k : ℝ)) ^ 2 := by
          have hsub : Finset.Icc 1 ⌊T⌋₊ ⊆ Finset.range (⌊T⌋₊ + 1) := by
            intro k hk; exact Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hk).2; omega)
          simpa using Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ 2 / (1 + 0) := sum_inv_sq_shift_le 0 le_rfl (⌊T⌋₊ + 1)
      _ = 2 := by norm_num
  have hsum2 : ∑ k ∈ Finset.Icc 1 ⌊T⌋₊, (1 : ℝ) / (1 + (T - (k : ℝ))) ^ 2 ≤ 2 := by
    let u0 : ℝ := T - (⌊T⌋₊ : ℝ)
    have hu0 : 0 ≤ u0 := sub_nonneg.mpr (Nat.floor_le (by linarith))
    calc
      ∑ k ∈ Finset.Icc 1 ⌊T⌋₊, (1 : ℝ) / (1 + (T - (k : ℝ))) ^ 2
        = ∑ j ∈ Finset.range ⌊T⌋₊, (1 : ℝ) / (1 + u0 + (j : ℝ)) ^ 2 := by
          refine Finset.sum_bij (fun k _ => ⌊T⌋₊ - k) ?_ ?_ ?_ ?_
          · intro k hk; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk; exact Finset.mem_range.mpr (by omega)
          · intro a ha b hb h
            obtain ⟨a1, a2⟩ := Finset.mem_Icc.mp ha
            obtain ⟨b1, b2⟩ := Finset.mem_Icc.mp hb
            omega
          · intro j hj
            have hlt := Finset.mem_range.mp hj
            exact ⟨⌊T⌋₊ - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro k hk
            have hk_le := (Finset.mem_Icc.mp hk).2
            dsimp only [u0]
            rw [Nat.cast_sub hk_le]
            congr 2; ring
      _ ≤ 2 / (1 + u0) := sum_inv_sq_shift_le u0 hu0 ⌊T⌋₊
      _ ≤ 2 := by
          rw [div_le_iff₀ (by linarith)]
          linarith
  have hsum3 : ∑ _k ∈ Finset.Icc 1 ⌊T⌋₊, (1 : ℝ) / T ≤ 1 := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have hc : ((Finset.Icc 1 ⌊T⌋₊).card : ℝ) = (⌊T⌋₊ : ℝ) := by simp
    rw [hc, mul_one_div, div_le_one (by linarith)]
    exact Nat.floor_le (by linarith)
  calc
    ∑ k ∈ Finset.Icc 1 ⌊T⌋₊, ‖zeroOut Z T u k‖ ^ 2
      ≤ ∑ k ∈ Finset.Icc 1 ⌊T⌋₊,
          61 * Co ^ 2 * ((Real.log (T + 3)) ^ 2 * ((1 : ℝ) / (1 + (k : ℝ)) ^ 2) +
            (Real.log (T + 3)) ^ 2 * ((1 : ℝ) / (1 + (T - (k : ℝ))) ^ 2) + 1 / T) :=
        Finset.sum_le_sum hpt
    _ = 61 * Co ^ 2 * ((Real.log (T + 3)) ^ 2 * (∑ k ∈ Finset.Icc 1 ⌊T⌋₊, (1 : ℝ) / (1 + (k : ℝ)) ^ 2) +
          (Real.log (T + 3)) ^ 2 * (∑ k ∈ Finset.Icc 1 ⌊T⌋₊, (1 : ℝ) / (1 + (T - (k : ℝ))) ^ 2) +
          ∑ _k ∈ Finset.Icc 1 ⌊T⌋₊, (1 : ℝ) / T) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ 61 * Co ^ 2 * ((Real.log (T + 3)) ^ 2 * 2 + (Real.log (T + 3)) ^ 2 * 2 + 1) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hnn : 0 ≤ (Real.log (T + 3)) ^ 2 := sq_nonneg _
        linarith [mul_le_mul_of_nonneg_left hsum1 hnn, mul_le_mul_of_nonneg_left hsum2 hnn]
    _ ≤ 61 * Co ^ 2 * (4 * (2 * Real.log T) ^ 2 + (Real.log T) ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hlog_sq : (Real.log (T + 3)) ^ 2 ≤ (2 * Real.log T) ^ 2 :=
          pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlogT3 2
        have h1_sq : (1 : ℝ) ≤ (Real.log T) ^ 2 := by nlinarith
        linarith
    _ ≤ (1500 * Co ^ 2 + 1) * (Real.log T) ^ 2 := by
        nlinarith [sq_nonneg Co, sq_nonneg (Real.log T)]

lemma triv_tsum_norm_le {u : ℝ} (hu : b ≤ u) (s : ℝ) :
    ‖∑' n : ℕ, shiftPlot u s (trivialZetaZero n)‖ ≤
      5 * Real.exp (-2 * (u - b)) * MEdge.J2 := by
  have hg : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (2 : ℕ))))
  refine (MEdge.zsum_le (hg.mul_left (5 * Real.exp (-2 * (u - b))))
    (fun n => trivial_phi_bound hu s n)).trans_eq ?_
  rw [tsum_mul_left]
  rfl

lemma norm_sum6_sq_le (a₁ a₂ a₃ a₄ a₅ a₆ : ℂ) :
    ‖a₁ + a₂ + a₃ + a₄ + a₅ + a₆‖ ^ 2 ≤
      6 * (‖a₁‖ ^ 2 + ‖a₂‖ ^ 2 + ‖a₃‖ ^ 2 + ‖a₄‖ ^ 2 + ‖a₅‖ ^ 2 + ‖a₆‖ ^ 2) := by
  have h1 : ‖a₁ + a₂ + a₃ + a₄ + a₅ + a₆‖ ≤
      ‖a₁‖ + ‖a₂‖ + ‖a₃‖ + ‖a₄‖ + ‖a₅‖ + ‖a₆‖ := by
    have t1 := norm_add_le (a₁ + a₂ + a₃ + a₄ + a₅) a₆
    have t2 := norm_add_le (a₁ + a₂ + a₃ + a₄) a₅
    have t3 := norm_add_le (a₁ + a₂ + a₃) a₄
    have t4 := norm_add_le (a₁ + a₂) a₃
    have t5 := norm_add_le a₁ a₂
    linarith
  refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
  nlinarith [sq_nonneg (‖a₁‖ - ‖a₂‖), sq_nonneg (‖a₁‖ - ‖a₃‖), sq_nonneg (‖a₁‖ - ‖a₄‖),
    sq_nonneg (‖a₁‖ - ‖a₅‖), sq_nonneg (‖a₁‖ - ‖a₆‖), sq_nonneg (‖a₂‖ - ‖a₃‖),
    sq_nonneg (‖a₂‖ - ‖a₄‖), sq_nonneg (‖a₂‖ - ‖a₅‖), sq_nonneg (‖a₂‖ - ‖a₆‖),
    sq_nonneg (‖a₃‖ - ‖a₄‖), sq_nonneg (‖a₃‖ - ‖a₅‖), sq_nonneg (‖a₃‖ - ‖a₆‖),
    sq_nonneg (‖a₄‖ - ‖a₅‖), sq_nonneg (‖a₄‖ - ‖a₆‖), sq_nonneg (‖a₅‖ - ‖a₆‖)]

lemma total_error_energy_le (hRH : RiemannHypothesis) {A : ℝ} (hA : 1 < A) :
    ∃ Cerr : ℝ, 0 < Cerr ∧ ∀ T : ℝ, 64 ≤ T →
      let L := Real.log T
      let F := AM110Seed.positiveOrdinates hRH T
      ∀ u : ℝ, L / 2 ≤ u → u ≤ A * L →
        ∑ k ∈ Finset.Icc 1 ⌊T⌋₊,
          ‖zeroMainRaw F u (k : ℤ) / ((Real.sqrt (T * L * ig) : ℝ) : ℂ) +
            (∑ p ∈ window u, zTerm T u p k)‖ ^ 2 ≤
          Cerr * L ^ 4 / T ^ (1 / 4 : ℝ) := by
  obtain ⟨Z, _⟩ := exists_centered_logDeriv_riemannZeta
  obtain ⟨Cz, hCz, hCauchy⟩ := zero_cauchy_sum_le Z hRH
  obtain ⟨Co, hCo, hOutL2⟩ := zeroOut_l2_le Z hRH
  have hj2 := MEdge.J2_nonneg
  let Kraw : ℝ :=
    6 * (7200 * A ^ 5 + 663552 * A ^ 4 + Co +
      1152 * (18 * Cz * Real.log 3) ^ 2 + (20 * MEdge.J2) ^ 2 +
      1152 * (5 * MEdge.J2) ^ 2 + 1)
  refine ⟨Kraw / ig, div_pos (by unfold Kraw; positivity) ig_pos, ?_⟩
  intro T hT L F u hu_lo hu_hi
  have hT3 : 3 ≤ T := by linarith
  have hT_pos : 0 < T := by linarith
  have hL_ge : 6 * b ≤ L := by
    have h64 : (64 : ℝ) = 2 ^ (6 : ℕ) := by norm_num
    have hl := Real.log_le_log (by norm_num) hT
    rw [h64, Real.log_pow] at hl
    dsimp only [L]; unfold b at *; norm_num at hl; linarith
  have hL_ge1 : 1 ≤ L := by linarith [b_gt_half]
  have hu_ge_b : b ≤ u := by linarith [b_pos]
  have hu_ge1 : 1 ≤ u := by linarith [b_gt_half]
  have hTL_pos : 0 < T * L * ig := by have := ig_pos; positivity
  have hsq_pos : 0 < Real.sqrt (T * L * ig) := Real.sqrt_pos.mpr hTL_pos
  have hT34_ge1 : 1 ≤ T ^ (3 / 4 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hL_pow : ∀ {m : ℕ}, m ≤ 5 → L ^ m ≤ L ^ 5 := fun {m} hm =>
    pow_le_pow_right₀ hL_ge1 hm
  have hfactor : ∀ k ∈ Finset.Icc 1 ⌊T⌋₊,
      ‖zeroMainRaw F u (k : ℤ) / ((Real.sqrt (T * L * ig) : ℝ) : ℂ) +
        (∑ p ∈ window u, zTerm T u p k)‖ ^ 2 =
      (1 / (T * L * ig)) *
        ‖((Real.sqrt (T * L * ig) : ℝ) : ℂ) * (∑ p ∈ window u, zTerm T u p k) +
          zeroMainRaw F u (k : ℤ)‖ ^ 2 := by
    intro k _
    have hsc_ne : ((Real.sqrt (T * L * ig) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hsq_pos.ne'
    have halg : zeroMainRaw F u (k : ℤ) / ((Real.sqrt (T * L * ig) : ℝ) : ℂ) +
        (∑ p ∈ window u, zTerm T u p k) =
        (((Real.sqrt (T * L * ig) : ℝ) : ℂ) * (∑ p ∈ window u, zTerm T u p k) +
          zeroMainRaw F u (k : ℤ)) / ((Real.sqrt (T * L * ig) : ℝ) : ℂ) := by
      field_simp [hsc_ne]; ring
    rw [halg, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsq_pos,
        div_pow, Real.sq_sqrt hTL_pos.le]
    ring
  rw [Finset.sum_congr rfl hfactor, ← Finset.mul_sum]
  -- Bound each of the 6 L2 sums
  have h1_sum : ∑ k ∈ Finset.Icc 1 ⌊T⌋₊, ‖-ppSum u (-(k : ℝ))‖ ^ 2 ≤
      7200 * A ^ 5 * T ^ (3 / 4 : ℝ) * L ^ 5 := by
    have hns : ∀ k : ℕ, ‖-ppSum u (-(k : ℝ))‖ ^ 2 = Complex.normSq (ppSum u (-(k : ℝ))) := by
      intro k; rw [norm_neg, ← Complex.normSq_eq_norm_sq]
    simp_rw [hns]
    refine (ppSum_l2_le hu_ge1 ⌊T⌋₊).trans ?_
    have hN_le : (⌊T⌋₊ : ℝ) ≤ T := Nat.floor_le hT_pos.le
    have hexp_le : Real.exp (-u / 2) ≤ T ^ (-(1 / 4 : ℝ)) := by
      rw [Real.rpow_def_of_pos hT_pos]
      exact Real.exp_le_exp.mpr (by dsimp only [L] at hu_lo ⊢; linarith)
    have hT_prod : T * T ^ (-(1 / 4 : ℝ)) = T ^ (3 / 4 : ℝ) := by
      nth_rw 1 [← Real.rpow_one T]
      rw [← Real.rpow_add hT_pos]
      norm_num
    have hu4 : u ^ 4 ≤ (A * L) ^ 4 := pow_le_pow_left₀ (by linarith) hu_hi 4
    have hu5 : u ^ 5 ≤ (A * L) ^ 5 := pow_le_pow_left₀ (by linarith) hu_hi 5
    have hA45 : A ^ 4 ≤ A ^ 5 := pow_le_pow_right₀ hA.le (by omega)
    have hL45 : L ^ 4 ≤ L ^ 5 := hL_pow (by omega)
    have hpart1 : 288 * (⌊T⌋₊ : ℝ) * u ^ 4 * Real.exp (-u / 2) ≤
        288 * A ^ 5 * T ^ (3 / 4 : ℝ) * L ^ 5 := by
      calc
        288 * (⌊T⌋₊ : ℝ) * u ^ 4 * Real.exp (-u / 2)
          ≤ 288 * T * (A * L) ^ 4 * T ^ (-(1 / 4 : ℝ)) := by
            have m1 : (⌊T⌋₊ : ℝ) * u ^ 4 ≤ T * (A * L) ^ 4 :=
              mul_le_mul hN_le hu4 (by positivity) hT_pos.le
            have m2 := mul_le_mul m1 hexp_le (Real.exp_pos _).le (by positivity)
            linarith
        _ = 288 * A ^ 4 * (T * T ^ (-(1 / 4 : ℝ))) * L ^ 4 := by ring
        _ = 288 * A ^ 4 * T ^ (3 / 4 : ℝ) * L ^ 4 := by rw [hT_prod]
        _ ≤ 288 * A ^ 5 * T ^ (3 / 4 : ℝ) * L ^ 5 := by
            have m1 : A ^ 4 * L ^ 4 ≤ A ^ 5 * L ^ 5 :=
              mul_le_mul hA45 hL45 (by positivity) (by positivity)
            have m2 := mul_le_mul_of_nonneg_right m1 (show 0 ≤ 288 * T ^ (3 / 4 : ℝ) by positivity)
            linarith
    have hpart2 : 6912 * u ^ 5 ≤ 6912 * A ^ 5 * T ^ (3 / 4 : ℝ) * L ^ 5 := by
      calc
        6912 * u ^ 5 ≤ 6912 * (A * L) ^ 5 := mul_le_mul_of_nonneg_left hu5 (by norm_num)
        _ = (6912 * A ^ 5 * L ^ 5) * 1 := by ring
        _ ≤ (6912 * A ^ 5 * L ^ 5) * T ^ (3 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_left hT34_ge1 (by positivity)
        _ = 6912 * A ^ 5 * T ^ (3 / 4 : ℝ) * L ^ 5 := by ring
    linarith
  have h2_sum : ∑ k ∈ Finset.Icc 1 ⌊T⌋₊, ‖(coeff k / coeff 0) * ppSum u 0‖ ^ 2 ≤
      663552 * A ^ 4 * T ^ (3 / 4 : ℝ) * L ^ 5 := by
    have hnm : ∀ k : ℕ, ‖(coeff k / coeff 0) * ppSum u 0‖ ^ 2 =
        ‖coeff k / coeff 0‖ ^ 2 * ‖ppSum u 0‖ ^ 2 := fun k => by rw [norm_mul, mul_pow]
    simp_rw [hnm]
    rw [← Finset.sum_mul]
    have hp0 : ‖ppSum u 0‖ ^ 2 ≤ (24 * A ^ 2 * L ^ 2) ^ 2 := by
      have h1 : ‖ppSum u 0‖ ≤ 24 * (A * L) ^ 2 :=
        (ppSum_zero_norm_le hu_ge1).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hu_hi 2) (by norm_num))
      exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (by ring)
    have hL45 : L ^ 4 ≤ L ^ 5 := hL_pow (by omega)
    calc
      (∑ k ∈ Finset.Icc 1 ⌊T⌋₊, ‖coeff k / coeff 0‖ ^ 2) * ‖ppSum u 0‖ ^ 2
        ≤ 1152 * (24 * A ^ 2 * L ^ 2) ^ 2 :=
          mul_le_mul (sum_coeff_ratio_sq_le ⌊T⌋₊) hp0 (sq_nonneg _) (by norm_num)
      _ = (663552 * A ^ 4) * 1 * L ^ 4 := by ring
      _ ≤ (663552 * A ^ 4) * T ^ (3 / 4 : ℝ) * L ^ 5 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hT34_ge1 (by positivity)) hL45
            (by positivity) (by positivity)
      _ = 663552 * A ^ 4 * T ^ (3 / 4 : ℝ) * L ^ 5 := by ring
  have h3_sum : ∑ k ∈ Finset.Icc 1 ⌊T⌋₊, ‖-zeroOut Z T u k‖ ^ 2 ≤
      Co * T ^ (3 / 4 : ℝ) * L ^ 5 := by
    simp_rw [norm_neg]
    calc
      ∑ k ∈ Finset.Icc 1 ⌊T⌋₊, ‖zeroOut Z T u k‖ ^ 2
        ≤ Co * L ^ 2 := hOutL2 T u hT3
      _ = Co * 1 * L ^ 2 := by ring
      _ ≤ Co * T ^ (3 / 4 : ℝ) * L ^ 5 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hT34_ge1 hCo.le) (hL_pow (by omega))
            (by positivity) (by positivity)
  have hz0_bd : ‖∑' n, shiftPlot u 0 (Z.zero n)‖ ≤ 18 * Cz * Real.log 3 := by
    obtain ⟨hs, hbd⟩ := hCauchy 0
    simp only [sub_zero, abs_zero, zero_add] at hs hbd
    refine (MEdge.zsum_le (hs.mul_left 18) ?_).trans ?_
    · intro n
      have h0eq := shiftPlot_zero_on_rh hRH u 0 (Z.mem_strip n)
      simp only [Nat.cast_zero, sub_zero, neg_zero] at h0eq
      rw [h0eq, norm_mul]
      have hexp1 : ‖Complex.exp (Complex.I * (((Z.zero n).im : ℝ) : ℂ) * (u : ℂ))‖ = 1 := by
        rw [show Complex.I * (((Z.zero n).im : ℝ) : ℂ) * (u : ℂ) =
          ((((Z.zero n).im * u : ℝ) : ℂ) * Complex.I) by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      rw [hexp1, one_mul]
      exact (phi_imag_bound (Z.zero n).im).trans_eq (by ring)
    · rw [tsum_mul_left]
      linarith [mul_le_mul_of_nonneg_left hbd (by norm_num : (0 : ℝ) ≤ 18)]
  have h4_sum : ∑ k ∈ Finset.Icc 1 ⌊T⌋₊,
      ‖(coeff k / coeff 0) * (∑' n, shiftPlot u 0 (Z.zero n))‖ ^ 2 ≤
      1152 * (18 * Cz * Real.log 3) ^ 2 * T ^ (3 / 4 : ℝ) * L ^ 5 := by
    have hnm : ∀ k : ℕ, ‖(coeff k / coeff 0) * (∑' n, shiftPlot u 0 (Z.zero n))‖ ^ 2 =
        ‖coeff k / coeff 0‖ ^ 2 * ‖∑' n, shiftPlot u 0 (Z.zero n)‖ ^ 2 :=
      fun k => by rw [norm_mul, mul_pow]
    simp_rw [hnm]
    rw [← Finset.sum_mul]
    have h1L5 : 1 ≤ T ^ (3 / 4 : ℝ) * L ^ 5 :=
      one_le_mul_of_one_le_of_one_le hT34_ge1 (one_le_pow₀ hL_ge1)
    calc
      (∑ k ∈ Finset.Icc 1 ⌊T⌋₊, ‖coeff k / coeff 0‖ ^ 2) *
          ‖∑' n, shiftPlot u 0 (Z.zero n)‖ ^ 2
        ≤ 1152 * (18 * Cz * Real.log 3) ^ 2 :=
          mul_le_mul (sum_coeff_ratio_sq_le ⌊T⌋₊)
            (pow_le_pow_left₀ (norm_nonneg _) hz0_bd 2) (sq_nonneg _) (by norm_num)
      _ ≤ 1152 * (18 * Cz * Real.log 3) ^ 2 * (T ^ (3 / 4 : ℝ) * L ^ 5) :=
          le_mul_of_one_le_right (by positivity) h1L5
      _ = 1152 * (18 * Cz * Real.log 3) ^ 2 * T ^ (3 / 4 : ℝ) * L ^ 5 := by ring
  have h5_sum : ∑ k ∈ Finset.Icc 1 ⌊T⌋₊,
      ‖-(∑' n, shiftPlot u (-(k : ℝ)) (trivialZetaZero n))‖ ^ 2 ≤
      (20 * MEdge.J2) ^ 2 * T ^ (3 / 4 : ℝ) * L ^ 5 := by
    have hexp_T : 5 * Real.exp (-2 * (u - b)) * MEdge.J2 ≤ 20 * MEdge.J2 / T := by
      have h1 : Real.exp (-2 * (u - b)) ≤ 4 / T := by
        have hle : -2 * (u - b) ≤ 2 * b - L := by linarith
        calc
          Real.exp (-2 * (u - b)) ≤ Real.exp (2 * b - L) := Real.exp_le_exp.mpr hle
          _ = Real.exp (2 * b) / Real.exp L := Real.exp_sub (2 * b) L
          _ = 4 / T := by
              have hb2 : Real.exp (2 * b) = 4 := by
                rw [show 2 * b = (2 : ℕ) * b by push_cast; ring, Real.exp_nat_mul, exp_b]
                norm_num
              rw [hb2, show Real.exp L = T from Real.exp_log hT_pos]
      calc
        5 * Real.exp (-2 * (u - b)) * MEdge.J2
          ≤ 5 * (4 / T) * MEdge.J2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) hj2
        _ = 20 * MEdge.J2 / T := by ring
    have hpt5 : ∀ k ∈ Finset.Icc 1 ⌊T⌋₊,
        ‖-(∑' n, shiftPlot u (-(k : ℝ)) (trivialZetaZero n))‖ ^ 2 ≤
        (20 * MEdge.J2) ^ 2 / T ^ 2 := by
      intro k _
      rw [norm_neg]
      have hb1 := (triv_tsum_norm_le hu_ge_b (-(k : ℝ))).trans hexp_T
      exact (pow_le_pow_left₀ (norm_nonneg _) hb1 2).trans_eq (div_pow _ _ 2)
    have h1L5 : 1 ≤ T ^ (3 / 4 : ℝ) * L ^ 5 :=
      one_le_mul_of_one_le_of_one_le hT34_ge1 (one_le_pow₀ hL_ge1)
    calc
      ∑ k ∈ Finset.Icc 1 ⌊T⌋₊, ‖-(∑' n, shiftPlot u (-(k : ℝ)) (trivialZetaZero n))‖ ^ 2
        ≤ ∑ _k ∈ Finset.Icc 1 ⌊T⌋₊, ((20 * MEdge.J2) ^ 2 / T ^ 2) := Finset.sum_le_sum hpt5
      _ = (⌊T⌋₊ : ℝ) * ((20 * MEdge.J2) ^ 2 / T ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]; simp
      _ ≤ T * ((20 * MEdge.J2) ^ 2 / T ^ 2) :=
          mul_le_mul_of_nonneg_right (Nat.floor_le hT_pos.le) (by positivity)
      _ = (20 * MEdge.J2) ^ 2 / T := by field_simp [hT_pos.ne']
      _ ≤ (20 * MEdge.J2) ^ 2 := div_le_self (by positivity) (by linarith)
      _ ≤ (20 * MEdge.J2) ^ 2 * (T ^ (3 / 4 : ℝ) * L ^ 5) :=
          le_mul_of_one_le_right (by positivity) h1L5
      _ = (20 * MEdge.J2) ^ 2 * T ^ (3 / 4 : ℝ) * L ^ 5 := by ring
  have h6_sum : ∑ k ∈ Finset.Icc 1 ⌊T⌋₊,
      ‖(coeff k / coeff 0) * (∑' n, shiftPlot u 0 (trivialZetaZero n))‖ ^ 2 ≤
      1152 * (5 * MEdge.J2) ^ 2 * T ^ (3 / 4 : ℝ) * L ^ 5 := by
    have hnm : ∀ k : ℕ, ‖(coeff k / coeff 0) * (∑' n, shiftPlot u 0 (trivialZetaZero n))‖ ^ 2 =
        ‖coeff k / coeff 0‖ ^ 2 * ‖∑' n, shiftPlot u 0 (trivialZetaZero n)‖ ^ 2 :=
      fun k => by rw [norm_mul, mul_pow]
    simp_rw [hnm]
    rw [← Finset.sum_mul]
    have ht0_bd : ‖∑' n, shiftPlot u 0 (trivialZetaZero n)‖ ≤ 5 * MEdge.J2 := by
      refine (triv_tsum_norm_le hu_ge_b 0).trans ?_
      have he1 : Real.exp (-2 * (u - b)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      nlinarith
    have h1L5 : 1 ≤ T ^ (3 / 4 : ℝ) * L ^ 5 :=
      one_le_mul_of_one_le_of_one_le hT34_ge1 (one_le_pow₀ hL_ge1)
    calc
      (∑ k ∈ Finset.Icc 1 ⌊T⌋₊, ‖coeff k / coeff 0‖ ^ 2) *
          ‖∑' n, shiftPlot u 0 (trivialZetaZero n)‖ ^ 2
        ≤ 1152 * (5 * MEdge.J2) ^ 2 :=
          mul_le_mul (sum_coeff_ratio_sq_le ⌊T⌋₊)
            (pow_le_pow_left₀ (norm_nonneg _) ht0_bd 2) (sq_nonneg _) (by norm_num)
      _ ≤ 1152 * (5 * MEdge.J2) ^ 2 * (T ^ (3 / 4 : ℝ) * L ^ 5) :=
          le_mul_of_one_le_right (by positivity) h1L5
      _ = 1152 * (5 * MEdge.J2) ^ 2 * T ^ (3 / 4 : ℝ) * L ^ 5 := by ring
  have hsum_all : ∑ k ∈ Finset.Icc 1 ⌊T⌋₊,
      ‖((Real.sqrt (T * L * ig) : ℝ) : ℂ) * (∑ p ∈ window u, zTerm T u p k) +
        zeroMainRaw F u (k : ℤ)‖ ^ 2 ≤
      Kraw * T ^ (3 / 4 : ℝ) * L ^ 5 := by
    have hpt_all : ∀ k ∈ Finset.Icc 1 ⌊T⌋₊,
        ‖((Real.sqrt (T * L * ig) : ℝ) : ℂ) * (∑ p ∈ window u, zTerm T u p k) +
          zeroMainRaw F u (k : ℤ)‖ ^ 2 ≤
        6 * (‖-ppSum u (-(k : ℝ))‖ ^ 2 +
          ‖(coeff k / coeff 0) * ppSum u 0‖ ^ 2 +
          ‖-zeroOut Z T u k‖ ^ 2 +
          ‖(coeff k / coeff 0) * (∑' n, shiftPlot u 0 (Z.zero n))‖ ^ 2 +
          ‖-(∑' n, shiftPlot u (-(k : ℝ)) (trivialZetaZero n))‖ ^ 2 +
          ‖(coeff k / coeff 0) * (∑' n, shiftPlot u 0 (trivialZetaZero n))‖ ^ 2) := by
      intro k _
      have hid := error_identity Z hRH hT3 hu_ge_b k
      dsimp only [F, L]
      rw [hid]
      have hsub_add : -ppSum u (-(k : ℝ)) + (coeff k / coeff 0) * ppSum u 0 - zeroOut Z T u k +
          (coeff k / coeff 0) * (∑' n, shiftPlot u 0 (Z.zero n)) -
          (∑' n, shiftPlot u (-(k : ℝ)) (trivialZetaZero n)) +
          (coeff k / coeff 0) * (∑' n, shiftPlot u 0 (trivialZetaZero n)) =
          (-ppSum u (-(k : ℝ))) + ((coeff k / coeff 0) * ppSum u 0) + (-zeroOut Z T u k) +
          ((coeff k / coeff 0) * (∑' n, shiftPlot u 0 (Z.zero n))) +
          (-(∑' n, shiftPlot u (-(k : ℝ)) (trivialZetaZero n))) +
          ((coeff k / coeff 0) * (∑' n, shiftPlot u 0 (trivialZetaZero n))) := by ring
      rw [hsub_add]
      exact norm_sum6_sq_le _ _ _ _ _ _
    calc
      ∑ k ∈ Finset.Icc 1 ⌊T⌋₊,
          ‖((Real.sqrt (T * L * ig) : ℝ) : ℂ) * (∑ p ∈ window u, zTerm T u p k) +
            zeroMainRaw F u (k : ℤ)‖ ^ 2
        ≤ 6 * ((∑ k ∈ Finset.Icc 1 ⌊T⌋₊, ‖-ppSum u (-(k : ℝ))‖ ^ 2) +
            (∑ k ∈ Finset.Icc 1 ⌊T⌋₊, ‖(coeff k / coeff 0) * ppSum u 0‖ ^ 2) +
            (∑ k ∈ Finset.Icc 1 ⌊T⌋₊, ‖-zeroOut Z T u k‖ ^ 2) +
            (∑ k ∈ Finset.Icc 1 ⌊T⌋₊, ‖(coeff k / coeff 0) * (∑' n, shiftPlot u 0 (Z.zero n))‖ ^ 2) +
            (∑ k ∈ Finset.Icc 1 ⌊T⌋₊, ‖-(∑' n, shiftPlot u (-(k : ℝ)) (trivialZetaZero n))‖ ^ 2) +
            (∑ k ∈ Finset.Icc 1 ⌊T⌋₊, ‖(coeff k / coeff 0) * (∑' n, shiftPlot u 0 (trivialZetaZero n))‖ ^ 2)) := by
          refine (Finset.sum_le_sum hpt_all).trans_eq ?_
          rw [← Finset.mul_sum]
          simp only [Finset.sum_add_distrib]
      _ ≤ Kraw * T ^ (3 / 4 : ℝ) * L ^ 5 := by
          have hpos_TL : 0 ≤ T ^ (3 / 4 : ℝ) * L ^ 5 := by positivity
          dsimp only [Kraw]
          nlinarith
  calc
    (1 / (T * L * ig)) * ∑ k ∈ Finset.Icc 1 ⌊T⌋₊,
        ‖((Real.sqrt (T * L * ig) : ℝ) : ℂ) * (∑ p ∈ window u, zTerm T u p k) +
          zeroMainRaw F u (k : ℤ)‖ ^ 2
      ≤ (1 / (T * L * ig)) * (Kraw * T ^ (3 / 4 : ℝ) * L ^ 5) :=
        mul_le_mul_of_nonneg_left hsum_all (by positivity)
    _ = (Kraw / ig) * L ^ 4 / T ^ (1 / 4 : ℝ) := by
        have hT_split : T = T ^ (3 / 4 : ℝ) * T ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_add hT_pos]
          norm_num
        have hL_ne : L ≠ 0 := (by linarith : 0 < L).ne'
        have hig_ne : ig ≠ 0 := ig_pos.ne'
        have h34_ne : T ^ (3 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hT_pos _).ne'
        have h14_ne : T ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hT_pos _).ne'
        have halg2 : (1 / (T * L * ig)) * (Kraw * T ^ (3 / 4 : ℝ) * L ^ 5) =
            (Kraw / ig) * L ^ 4 * (T ^ (3 / 4 : ℝ) / T) := by
          field_simp [hT_pos.ne', hL_ne, hig_ne]
        have hT_div : T ^ (3 / 4 : ℝ) / T = 1 / T ^ (1 / 4 : ℝ) := by
          nth_rw 2 [hT_split]
          field_simp [h34_ne, h14_ne]
        rw [halg2, hT_div]
        ring

end

end Conjectures.TriangleLogSaving.By22
