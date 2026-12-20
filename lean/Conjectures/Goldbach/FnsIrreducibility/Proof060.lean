import Conjectures.Goldbach.FnsIrreducibility.Proof056
import Conjectures.Goldbach.FnsIrreducibility.Proof058
import Conjectures.Goldbach.FnsIrreducibility.Proof059

/- OrbitGeom13 -/
section
noncomputable section
namespace FNSBridge.Mod13
open WeierstrassCurve WeierstrassCurve.Affine FNS29
open Conjectures.Goldbach.FnsTwistsAtTwoAux
open scoped Classical

variable {a b : ℤ} {P : GeometricPoint (frey a b)}
set_option maxHeartbeats 1600000 in

def step (P : GeometricPoint (frey a b)) := ax (2 • P)-ax P
set_option maxHeartbeats 1600000 in
def ratio (P : GeometricPoint (frey a b)) (i : ℕ) := (ax (i • P)-ax P)/step P
set_option maxHeartbeats 1600000 in
def coeff (P : GeometricPoint (frey a b)) := 4*ay P^2/step P^3
set_option maxHeartbeats 1600000 in

theorem step_ne (ho : addOrderOf P=13) : step P ≠ 0 := by
  apply sub_ne_zero.mpr
  simpa using ax_distinct ho (i:=2) (j:=1) (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxHeartbeats 1600000 in

theorem ratio_ne (ho : addOrderOf P=13) {i : ℕ} (hi : 3 ≤ i) (hj : i ≤ 6) :
    ratio P i ≠ 0 ∧ ratio P i ≠ 1 := by
  have hn : ax (i • P) ≠ ax P := by
    simpa using ax_distinct ho (i:=i) (j:=1) (by omega) (by decide) hj (by decide) (by omega)
  refine ⟨div_ne_zero (sub_ne_zero.mpr hn) (step_ne ho),fun e => ?_⟩
  rw [ratio,div_eq_one_iff_eq (step_ne ho),step,sub_left_inj] at e
  exact ax_distinct ho (i:=i) (j:=2) (by omega) (by decide) hj (by decide) (by omega) e
set_option maxHeartbeats 1600000 in

theorem ratio_rec (ho : addOrderOf P=13) {i : ℕ} (hi : 3 ≤ i) (hj : i ≤ 6) :
    ratio P i ^2*ratio P (i+1)*ratio P (i-1) = coeff P*(1-ratio P i) := by
  have hp : P ≠ 0 := by simpa using mult_ne_zero ho (i:=1) (by decide) (by decide)
  have hn : ax (i • P) ≠ ax P := by
    simpa using ax_distinct ho (i:=i) (j:=1) (by omega) (by decide) hj (by decide) (by omega)
  have e := abscissa_rec hp (mult_ne_zero ho (i:=2) (by decide) (by decide))
    (mult_ne_zero ho (i:=i) (by omega) (by omega)) hn
  rw [← succ_nsmul,show i • P-P=(i-1) • P from
    (by rw [sub_eq_iff_eq_add,← succ_nsmul,show i-1+1=i by omega])] at e
  unfold ratio coeff
  field_simp [step_ne ho]
  unfold step
  linear_combination e
set_option maxHeartbeats 1600000 in

theorem ratio_cycle (ho : addOrderOf P=13) :
    cycleProd P / step P ^6 =
      -(1-ratio P 4)*(ratio P 4-ratio P 5)*(ratio P 5-ratio P 3)*
        (ratio P 3-ratio P 6)*ratio P 6 := by
  unfold cycleProd ratio
  rw [ax_mult ho (i:=8) (j:=5) (by decide),ax_mult ho (i:=16) (j:=3) (by decide),
    ax_mult ho (i:=32) (j:=6) (by decide)]
  field_simp [step_ne ho]
  unfold step
  ring
set_option maxHeartbeats 1600000 in

theorem geometric_rec (ho : addOrderOf P=13) :
    coeff P = ratio P 4 * ratio P 3 ^ 2 / (1-ratio P 3) ∧
    curve (ratio P 4) (ratio P 3) = 0 ∧
    cycleProd P / step P ^6 = orbitQ (ratio P 4) (ratio P 3) := by
  have h2 : ratio P 2 = 1 := div_self (step_ne ho)
  have h7 : ratio P 7=ratio P 6 := by unfold ratio; rw [ax_mult ho (i:=7) (j:=6) (by decide)]
  have h3 := ratio_ne ho (i:=3) (by decide) (by decide)
  have h4 := ratio_ne ho (i:=4) (by decide) (by decide)
  have h5 := ratio_ne ho (i:=5) (by decide) (by decide)
  rw [ratio_cycle ho]
  apply close_rec h3.1 h3.2 h4.1 h4.2 h5.1
  · simpa only [show 3-1=2 by rfl,h2,mul_one] using ratio_rec ho (i:=3) (by decide) (by decide)
  · exact ratio_rec ho (i:=4) (by decide) (by decide)
  · exact ratio_rec ho (i:=5) (by decide) (by decide)
  · simpa only [show 6+1=7 by rfl,h7] using ratio_rec ho (i:=6) (by decide) (by decide)

end FNSBridge.Mod13
end
end

/- OrbitModel13 -/
section
noncomputable section
namespace FNSBridge.Mod13
open WeierstrassCurve WeierstrassCurve.Affine FNS29
open Conjectures.Goldbach.FnsTwistsAtTwoAux
open scoped Classical

variable {a b : ℤ} {P : GeometricPoint (frey a b)}
set_option maxHeartbeats 1600000 in

theorem invariants {c : ℤ} (he : a^2+b^3=c^13) (ho : addOrderOf P=13) :
    -144*(b:(AlgebraicClosure ℚ)) / step P^2 = fourQ (ratio P 4) (ratio P 3) ∧
    -1728*(c:(AlgebraicClosure ℚ))^13 / step P^6 = discQ (ratio P 4) (ratio P 3) := by
  have hp : P ≠ 0 := by simpa using mult_ne_zero ho (i:=1) (by decide) (by decide)
  have h2 := mult_ne_zero ho (i:=2) (by decide) (by decide)
  have hd := step_ne ho
  have h3 := ratio_ne ho (i:=3) (by decide) (by decide)
  have h4 := ratio_ne ho (i:=4) (by decide) (by decide)
  have hf := compute_invariants (X:=ax P/step P) (A:=3*(b:(AlgebraicClosure ℚ))/step P^2)
    (B:= -2*(a:(AlgebraicClosure ℚ))/step P^3) h4.1 h3.1 h3.2 (geometric_rec ho).1
  have et := triple_eq hp h2 (sub_ne_zero.mp hd)
  have ex := (tangent_eq hp h2).1
  have eb := on_curve hp
  rw [show ax (2 • P)-ax P=step P from rfl] at et ex
  specialize hf (by unfold ratio coeff; field_simp; linear_combination et)
    (by unfold coeff; field_simp; linear_combination ex)
    (by unfold coeff; field_simp; linear_combination eb)
  rw [← hf.1,← hf.2]
  have e : (a:(AlgebraicClosure ℚ))^2+(b:(AlgebraicClosure ℚ))^3=(c:(AlgebraicClosure ℚ))^13 := by exact_mod_cast he
  rw [← e]
  constructor <;> field_simp <;> ring
set_option maxHeartbeats 1600000 in

theorem equations {c : ℤ} (he : a^2+b^3=c^13) (ho : addOrderOf P=13) :
    ∃ h : (AlgebraicClosure ℚ), -1728*(c:(AlgebraicClosure ℚ))^13 = h*cycleProd P ∧
      (-144*(b:(AlgebraicClosure ℚ)))^3 = cycleProd P * (h^2+5*h+13)*(h^4+7*h^3+20*h^2+19*h+1)^3 := by
  have h3 := ratio_ne ho (i:=3) (by decide) (by decide)
  have h4 := ratio_ne ho (i:=4) (by decide) (by decide)
  obtain ⟨_,hg,hr⟩ := geometric_rec ho
  obtain ⟨hf,hd⟩ := invariants he ho
  obtain ⟨e,f⟩ := orbit_factor h4.1 h4.2 h3.2 hg
  rw [← hd,← hr] at e
  rw [← hf,← hr] at f
  refine ⟨hauptQ (ratio P 4) (ratio P 3),?_,?_⟩
  · field_simp [step_ne ho] at e
    linear_combination e
  · field_simp [step_ne ho] at f
    linear_combination f

end FNSBridge.Mod13
end
end
