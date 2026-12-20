import Conjectures.Erdos.P114.M0090
import Conjectures.Erdos.P114.M0110
noncomputable section
open Real MeasureTheory Set Filter
namespace EHP
theorem exterior_inverse_power_integral (N : ℕ) (hN : 0 < N) :
    IntegrableOn (fun r : ℝ => (2/r)^(2*N)) (Ioi 2) ∧
      (∫ r : ℝ in Ioi 2, (2/r)^(2*N))=2/(2*(N:ℝ)-1) := by
  have hsucc : N-1+1=N := by omega
  have he : radialLinearKernel 2 1 (N-1)=(fun r : ℝ => (2/r)^(2*N)) := by
    ext r
    simp only [radialLinearKernel,sub_self,Real.rpow_zero,one_mul,hsucc]
  have h := radialLinearKernel_integral 2 1 2 (N-1) (by norm_num) (by norm_num)
  rw [he] at h
  refine ⟨h.1,?_⟩
  rw [h.2]
  simp [linearTailWeight,hsucc,div_eq_mul_inv]
def exteriorModeMajorant (m : ℝ) (N : ℕ) (r : ℝ) : ℝ :=
  4*Real.pi*m*((95/117:ℝ)*(2/r)^2)^N
theorem exteriorModeMajorant_integral (m : ℝ) (N : ℕ) (hN : 0 < N) :
    IntegrableOn (exteriorModeMajorant m N) (Ioi 2) ∧
      (∫ r : ℝ in Ioi 2, exteriorModeMajorant m N r)=
        8*Real.pi*m*(95/117:ℝ)^N/(2*(N:ℝ)-1) := by
  have h := exterior_inverse_power_integral N hN
  have he : exteriorModeMajorant m N=(fun r : ℝ =>
      (4*Real.pi*m*(95/117:ℝ)^N)*(2/r)^(2*N)) := by
    ext r
    simp only [exteriorModeMajorant,mul_pow,pow_mul]
    ring
  rw [he]
  refine ⟨h.1.const_mul _,?_⟩
  rw [integral_const_mul,h.2]
  ring
end EHP
