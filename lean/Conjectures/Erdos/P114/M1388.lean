import Conjectures.Erdos.P114.M0761
import Conjectures.Erdos.P114.M0429
open Inclusion
namespace EHP
def scaledCubicInterval (er ei ji zr zi c h : Interval Dyadic) : Interval Dyadic :=
  let nat (k : ℕ) := Interval.singleton (k : Dyadic)
  ((nat 27).mul (((h.mul zi).add (ei.mul c)).pow 2)).add
    (((nat 4).mul ei).mul (ji.pow 3)) |>.add
      ((h.pow 2).mul
        (((((nat 108).mul h).mul er).mul c).sub ((nat 36).mul (ji.pow 2)) |>.add
          (((nat 108).mul (h.pow 2)).mul (zr.sub (h.pow 2)))))
theorem scaledCubicInterval_correct (E J : ℂ) (c h : ℝ)
    (er ei ji zr zi ci hi : Interval Dyadic)
    (her : E.re ∈ er) (hei : E.im ∈ ei) (hji : J.im ∈ ji)
    (hzr : (E * star J).re ∈ zr) (hzi : (E * star J).im ∈ zi)
    (hc : c ∈ ci) (hh : h ∈ hi) :
    27 * cubicSliceTest E J c h ∈ scaledCubicInterval er ei ji zr zi ci hi := by
  have hnat (k : ℕ) := IntervalDyadicReal.natCast_mem k
  have hmain := IntervalDyadicReal.add_mem
    (IntervalDyadicReal.add_mem
      (IntervalDyadicReal.mul_mem (hnat 27)
        (IntervalDyadicReal.pow_mem 2 (IntervalDyadicReal.add_mem
          (IntervalDyadicReal.mul_mem hh hzi) (IntervalDyadicReal.mul_mem hei hc))))
      (IntervalDyadicReal.mul_mem (IntervalDyadicReal.mul_mem (hnat 4) hei)
        (IntervalDyadicReal.pow_mem 3 hji)))
    (IntervalDyadicReal.mul_mem (IntervalDyadicReal.pow_mem 2 hh)
      (IntervalDyadicReal.add_mem
        (IntervalDyadicReal.sub_mem
          (IntervalDyadicReal.mul_mem
            (IntervalDyadicReal.mul_mem (IntervalDyadicReal.mul_mem (hnat 108) hh) her) hc)
          (IntervalDyadicReal.mul_mem (hnat 36) (IntervalDyadicReal.pow_mem 2 hji)))
        (IntervalDyadicReal.mul_mem
          (IntervalDyadicReal.mul_mem (hnat 108) (IntervalDyadicReal.pow_mem 2 hh))
          (IntervalDyadicReal.sub_mem hzr (IntervalDyadicReal.pow_mem 2 hh)))))
  convert hmain using 1 <;> first | rfl | (norm_num [cubicSliceTest]; ring)
def cubicVertexCheck (er ei ji zr zi c h bound : Interval Dyadic) : Bool :=
  (bound.lt (scaledCubicInterval er ei ji zr zi c h)).isTrue
theorem cubicVertexCheck_sound (E J : ℂ) (c h m : ℝ)
    (er ei ji zr zi ci hi bound : Interval Dyadic)
    (her : E.re ∈ er) (hei : E.im ∈ ei) (hji : J.im ∈ ji)
    (hzr : (E * star J).re ∈ zr) (hzi : (E * star J).im ∈ zi)
    (hc : c ∈ ci) (hh : h ∈ hi) (hm : 27 * m ∈ bound)
    (hcheck : cubicVertexCheck er ei ji zr zi ci hi bound = true) :
    m < cubicSliceTest E J c h := by
  have hD := scaledCubicInterval_correct E J c h er ei ji zr zi ci hi her hei hji hzr hzi hc hh
  have hlt : 27 * m < 27 * cubicSliceTest E J c h :=
    true_of_mem_intervalBool_eq_true (IntervalDyadicReal.lt_mem hm hD)
      (IntervalBool.eq_true_of_isTrue_eq_true hcheck)
  linarith
end EHP
