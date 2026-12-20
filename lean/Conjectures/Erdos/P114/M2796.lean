import Conjectures.Erdos.P114.M2793
import Conjectures.Erdos.P114.M0471
import Conjectures.Erdos.P114.M0579
noncomputable section
open Polynomial Complex Set MeasureTheory
open scoped ENNReal
namespace EHP
private theorem cubicPhaseTest_cartesian (n α β f g t h : ℝ) :
    cubicPhaseTest n α β f g t h =
      quinticCartesianTest (Real.sin (n*t+α)) (Real.cos (n*t+α))
        (f*Real.sin (2*t)) (f*Real.cos (2*t)) (g*Real.sin ((n-3)*t+α+β)) h := by
  have sub : Real.sin (n*t+α)*(f*Real.cos (2*t)) -
      Real.cos (n*t+α)*(f*Real.sin (2*t)) = f*Real.sin ((n-2)*t+α) := by
    rw [show (n-2)*t+α = (n*t+α)-2*t by ring, Real.sin_sub]
    ring
  dsimp only [quinticCartesianTest]
  rw [sub]
  unfold cubicPhaseTest
  ring
theorem cubicCoordinateTest_cartesian (n : ℕ) (hn : 3≤n) (A B u : ℂ)
    (hu : ‖u‖=1) (θ h : ℝ) :
    cubicCoordinateTest n A B u θ h =
      quinticCartesianTest (Real.sin (n*θ-u.arg)) (Real.cos (n*θ-u.arg))
        (‖A‖*Real.sin (2*θ-A.arg)) (‖A‖*Real.cos (2*θ-A.arg))
        (‖B‖*Real.sin (((n:ℝ)-3)*θ+B.arg-u.arg)) h := by
  have H := cubicCoordinate_phase n hn A B u hu (θ-A.arg/2) h
  rw [sub_add_cancel, cubicPhaseTest_cartesian] at H
  rw [show (n:ℝ)*(θ-A.arg/2) + ((n:ℝ)*(A.arg/2)-u.arg) = n*θ-u.arg by ring,
      show 2*(θ-A.arg/2) = 2*θ-A.arg by ring,
      show ((n:ℝ)-3)*(θ-A.arg/2) + ((n:ℝ)*(A.arg/2)-u.arg) +
        (B.arg-3*(A.arg/2)) = ((n:ℝ)-3)*θ+B.arg-u.arg by ring] at H
  exact H
theorem missingSlicePair_of_cubicLineTest (p : ℂ[X]) (hp : p.Monic)
    (hn : 3≤p.natDegree) (hc : IsCentered p) (θ h : ℝ)
    (test : 0<cubicLineTest p 1 θ h) : missingSlicePair p θ h=1 := by
  let v := exp ((θ:ℂ)*I)
  let d := p.natDegree-3
  let A := 3*p.coeff (p.natDegree-2)/(p.natDegree.choose 2:ℂ)
  let B := p.coeff d/(p.natDegree.choose 3:ℂ)
  let L : ℝ := p.natDegree.descFactorial d
  have hL : L≠0 := Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr (by dsimp [d]; omega)).ne'
  have der : derivative^[d] p = C (L:ℂ)*(X^3+C A*X+C B) := by
    simpa only [L,d,A,B,ofReal_natCast] using centered_cubic_derivative_choose p hp hn hc
  let E := v^d*v^3
  let J := v^d*A*v
  let c := (v^d*B).im
  have e : E=v^p.natDegree := by
    dsimp only [E]
    rw [←pow_add, show d+3=p.natDegree by dsimp [d]; omega]
  have j : J=A*v^(p.natDegree-2) := by
    rw [show p.natDegree-2=d+1 by dsimp [d]; omega,pow_succ]
    dsimp only [J]
    ring
  have pos : 0<cubicSliceTest E J c h := by
    rw [e,j]
    simpa only [cubicLineTest,inv_one,one_mul,v,A,B,d,c,mul_comm (v^d) B] using test
  let Q : Cubic ℝ := ⟨E.im, 3*h*E.re, J.im-3*h^2*E.im, c+h*J.re-h^3*E.re⟩
  have normE : ‖E‖=1 := by rw [e]; simp [v,norm_pow,norm_exp_ofReal_mul_I]
  have disc : Q.discr < 0 := by
    rw [show Q.discr = -27*cubicSliceTest E J c h from
      cubicSliceTest_discriminant E J c h normE]
    exact mul_neg_of_neg_of_pos (by norm_num) pos
  have nonzero : realSlice p v h ≠ 0 := by
    intro hz
    have deriv : derivative^[d] (realSlice p v h)=C L*Q.toPoly :=
      realSlice_normalized_cubic_derivative p v h d L A B der
    rw [hz,iterate_map_zero] at deriv
    have hzQ : Q=0 := (Cubic.toPoly_eq_zero_iff Q).mp
      ((mul_eq_zero.mp deriv.symm).resolve_left (fun h => hL (C_eq_zero.mp h)))
    rw [hzQ] at disc
    change (Cubic.mk (0:ℝ) 0 0 0).discr < 0 at disc
    norm_num [Cubic.discr] at disc
  apply ite_eq_left
  rw [polynomialAngularCount_zero_eq]
  exact intersection_bound_of_cubicSliceTest p θ h hn L A B hL der nonzero pos
end EHP
