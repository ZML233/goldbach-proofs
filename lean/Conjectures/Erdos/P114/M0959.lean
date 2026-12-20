import Conjectures.Erdos.P114.M0892
import Conjectures.Erdos.P114.M0755
import Conjectures.Erdos.P114.M0754
open Inclusion
open Inclusion.IntervalDyadicReal
namespace EHP.ComplexDyadicInterval
def add (I J : ComplexDyadicInterval) : ComplexDyadicInterval :=
  ⟨I.re.add J.re, I.im.add J.im⟩
def sub (I J : ComplexDyadicInterval) : ComplexDyadicInterval :=
  ⟨I.re.sub J.re, I.im.sub J.im⟩
def neg (I : ComplexDyadicInterval) : ComplexDyadicInterval := ⟨I.re.neg, I.im.neg⟩
def real (I : Interval Dyadic) : ComplexDyadicInterval := ⟨I, .singleton 0⟩
def scale (I : ComplexDyadicInterval) (a : Interval Dyadic) : ComplexDyadicInterval :=
  ⟨a.mul I.re, a.mul I.im⟩
def norm (I : ComplexDyadicInterval) (prec : ℕ) : Interval Dyadic :=
  sqrtDyadicInterval ((I.re.pow 2).add (I.im.pow 2)) prec
theorem add_correct (I J : ComplexDyadicInterval) (z w : ℂ)
    (hz : I.Contains z) (hw : J.Contains w) : (I.add J).Contains (z + w) :=
  ⟨IntervalDyadicReal.add_mem hz.1 hw.1, IntervalDyadicReal.add_mem hz.2 hw.2⟩
theorem sub_correct (I J : ComplexDyadicInterval) (z w : ℂ)
    (hz : I.Contains z) (hw : J.Contains w) : (I.sub J).Contains (z - w) :=
  ⟨IntervalDyadicReal.sub_mem hz.1 hw.1, IntervalDyadicReal.sub_mem hz.2 hw.2⟩
theorem neg_correct (I : ComplexDyadicInterval) (z : ℂ)
    (hz : I.Contains z) : I.neg.Contains (-z) :=
  ⟨IntervalDyadicReal.neg_mem hz.1, IntervalDyadicReal.neg_mem hz.2⟩
theorem real_correct (I : Interval Dyadic) (x : ℝ) (hx : x ∈ I) :
    (real I).Contains (x : ℂ) := by
  refine ⟨hx, ?_⟩
  change (0 : ℝ) ∈ (Interval.singleton (0 : Dyadic)).map Dyadic.toReal
  convert Interval.mem_map_singleton (0 : Dyadic) Dyadic.toReal using 1; norm_num [Dyadic.toReal]
theorem parts_correct (I J : Interval Dyadic) (x y : ℝ) (hx : x ∈ I) (hy : y ∈ J) :
    (ComplexDyadicInterval.mk I J).Contains ((x : ℂ) + Complex.I * (y : ℂ)) := by
  simpa only [Contains, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul,
    one_mul, sub_zero, add_zero, zero_add] using And.intro hx hy
theorem scale_correct (I : ComplexDyadicInterval) (J : Interval Dyadic) (z : ℂ) (x : ℝ)
    (hz : I.Contains z) (hx : x ∈ J) : (I.scale J).Contains ((x : ℂ) * z) := by
  simpa only [Contains, scale, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, add_zero] using
    And.intro (IntervalDyadicReal.mul_mem hx hz.1) (IntervalDyadicReal.mul_mem hx hz.2)
theorem norm_correct (I : ComplexDyadicInterval) (z : ℂ) (hz : I.Contains z) (prec : ℕ) :
    ‖z‖ ∈ I.norm prec := by
  have H := sqrtDyadicInterval_correct ((I.re.pow 2).add (I.im.pow 2)) prec
    (z.re ^ 2 + z.im ^ 2)
    (IntervalDyadicReal.add_mem (IntervalDyadicReal.pow_mem 2 hz.1)
      (IntervalDyadicReal.pow_mem 2 hz.2))
  have hs : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
    simpa only [Complex.normSq_apply, pow_two] using (Complex.sq_norm z).symm
  rw [hs, Real.sqrt_sq (norm_nonneg z)] at H
  exact H
end EHP.ComplexDyadicInterval
