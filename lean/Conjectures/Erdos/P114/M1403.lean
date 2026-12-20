import Conjectures.Erdos.P114.M1388
import Conjectures.Erdos.P114.M0892
import Conjectures.Erdos.P114.M1397
open Inclusion
namespace EHP
def cubicGridVertexCheck (n k : ℕ) (E₀ J₀ C₀ Z₀ : ComplexDyadicInterval)
    (height bound : Interval Dyadic) : Bool :=
  let E := E₀.mul (ComplexDyadicInterval.expGrid (n * k))
  let J := J₀.mul (ComplexDyadicInterval.expGrid ((n - 2) * k))
  let C := C₀.mul (ComplexDyadicInterval.expGrid ((n - 3) * k))
  let Z := Z₀.mul (ComplexDyadicInterval.expGrid (2 * k))
  cubicVertexCheck E.re E.im J.im Z.re Z.im C.im height bound
theorem cubicGridVertexCheck_sound (n k : ℕ) (hn : 3 ≤ n) (A B u : ℂ)
    (hu : ‖u‖ = 1) (h m : ℝ) (E₀ J₀ C₀ Z₀ : ComplexDyadicInterval)
    (height bound : Interval Dyadic)
    (hE₀ : E₀.Contains u⁻¹) (hJ₀ : J₀.Contains (u⁻¹ * A))
    (hC₀ : C₀.Contains (u⁻¹ * B)) (hZ₀ : Z₀.Contains (star A))
    (hh : h ∈ height) (hm : 27 * m ∈ bound)
    (hcheck : cubicGridVertexCheck n k E₀ J₀ C₀ Z₀ height bound = true) :
    m < cubicCoordinateTest n A B u ((k : ℝ) * Real.pi / 256) h := by
  let θ : ℝ := (k : ℝ) * Real.pi / 256
  let v := Complex.exp ((θ : ℂ) * Complex.I)
  have hpow (j : ℕ) : (ComplexDyadicInterval.expGrid (j * k)).Contains (v ^ j) :=
    ComplexDyadicInterval.expGrid_pow_correct j k
  have hE := E₀.mul_correct _ u⁻¹ (v ^ n) hE₀ (hpow n)
  have hJ := J₀.mul_correct _ (u⁻¹ * A) (v ^ (n - 2)) hJ₀ (hpow (n - 2))
  have hC := C₀.mul_correct _ (u⁻¹ * B) (v ^ (n - 3)) hC₀ (hpow (n - 3))
  have hZ := Z₀.mul_correct _ (star A) (v ^ 2) hZ₀ (hpow 2)
  have heq : (u⁻¹ * v ^ n) * star (u⁻¹ * A * v ^ (n - 2)) = star A * v ^ 2 :=
    cubicCoordinate_product n (by omega) A u v hu (Complex.norm_exp_ofReal_mul_I θ)
  rw [← heq] at hZ
  exact cubicVertexCheck_sound _ _ _ _ m _ _ _ _ _ _ _ _
    hE.1 hE.2 hJ.2 hZ.1 hZ.2 hC.2 hh hm hcheck
end EHP
