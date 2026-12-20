import Mathlib.Tactic
noncomputable section
namespace EHP
def nonicLogMajorant (a b c d e f : ℝ) : ℝ :=
  a*f + b*e + c*d + a^2*d + 2*a*b*c + b^3/3 + a^3*b
def nonicLogEnvelope {R : Type*} [Field R] (l u v w m : R) : R :=
  w^3/3 + u^3*w + m*(1-l^2-v^2) + (u^2+w^2)/(4*m) +
    (m*(4*u^2*w^2+u^4)+2*u^3*w)/(4*m^2-1)
private theorem linear_quadratic_upper (m x y : ℝ) (hm : 0 < m) :
    x*y ≤ m*y^2 + x^2/(4*m) := by
  have h : 0 ≤ (2*m*y-x)^2/(4*m) := by positivity
  calc
    x*y ≤ x*y+(2*m*y-x)^2/(4*m) := le_add_of_nonneg_right h
    _ = _ := by field_simp; ring
private theorem coupled_quadratic_upper (m u v c d : ℝ) (hm : 1/2 < m) :
    c*d + u*c + v*d ≤ m*(c^2+d^2) +
      (m*(u^2+v^2)+u*v)/(4*m^2-1) := by
  have hp : 0 < m-1/2 := by linarith
  have hq : 0 < m+1/2 := by linarith
  have hD : 0 < 4*m^2-1 := by nlinarith only [mul_pos hp hq]
  have hplus := linear_quadratic_upper (m-1/2) (u+v) (c+d) hp
  have hminus := linear_quadratic_upper (m+1/2) (u-v) (c-d) hq
  have he :
      ((u+v)^2/(4*(m-1/2))+(u-v)^2/(4*(m+1/2)))/2 =
      (m*(u^2+v^2)+u*v)/(4*m^2-1) := by
    rw [show 4*(m-1/2) = 2*(2*m-1) by ring,
      show 4*(m+1/2) = 2*(2*m+1) by ring,
      show 4*m^2-1 = (2*m-1)*(2*m+1) by ring]
    have hp' : 2*m-1 ≠ 0 := by linarith
    have hq' : 2*m+1 ≠ 0 := by linarith
    field_simp [hp',hq']
    ring
  rw [←he]
  linarith only [hplus,hminus]
theorem nonicLogMajorant_le_envelope {a b c d e f l u v w m : ℝ}
    (henergy : a^2+b^2+c^2+d^2+e^2+f^2 ≤ 1)
    (hl : 0 ≤ l) (hv : 0 ≤ v) (hla : l ≤ a) (hau : a ≤ u)
    (hvb : v ≤ b) (hbw : b ≤ w) (hm : 1/2 < m) :
    nonicLogMajorant a b c d e f ≤ nonicLogEnvelope l u v w m := by
  have hm₀ : 0 < m := by linarith
  have hab : 0 ≤ a := hl.trans hla
  have hbb : 0 ≤ b := hv.trans hvb
  have hu : 0 ≤ u := hab.trans hau
  have hw : 0 ≤ w := hbb.trans hbw
  have hD : 0 < 4*m^2-1 := by
    nlinarith only [mul_pos (show 0<m-1/2 by linarith) (show 0<m+1/2 by linarith)]
  have hcd := coupled_quadratic_upper m (2*a*b) (a^2) c d hm
  have hbe := linear_quadratic_upper m b e hm₀
  have haf := linear_quadratic_upper m a f hm₀
  have he' : c^2+d^2+e^2+f^2 ≤ 1-l^2-v^2 := by
    linarith only [henergy,pow_le_pow_left₀ hl hla 2,pow_le_pow_left₀ hv hvb 2]
  have hnum : (m*((2*a*b)^2+(a^2)^2)+(2*a*b)*a^2)/(4*m^2-1) ≤
      (m*(4*u^2*w^2+u^4)+2*u^3*w)/(4*m^2-1) := by
    apply div_le_div_of_nonneg_right _ hD.le
    calc
      _ = m*(4*a^2*b^2+a^4)+2*a^3*b := by ring
      _ ≤ _ := by gcongr
  have hab' : (a^2+b^2)/(4*m) ≤ (u^2+w^2)/(4*m) := by gcongr
  have hb3 : b^3/3+a^3*b ≤ w^3/3+u^3*w := by gcongr
  rw [add_div] at hab'
  unfold nonicLogMajorant nonicLogEnvelope
  linarith only [hcd,hbe,haf,hnum,hab',hb3,mul_le_mul_of_nonneg_left he' hm₀.le]
end EHP
