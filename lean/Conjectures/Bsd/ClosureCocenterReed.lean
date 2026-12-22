import Mathlib
namespace RecurFB
variable {R : Type*} [Ring R] [Algebra ℂ R] {M : Type*} [AddCommGroup M]
set_option maxHeartbeats 1500000 in
private lemma reduce (e f t u z d w s : R) (r q : ℂ) (hr : r ≠ 0) (sq : r ^ 2 = q)
    (hz : ∀ x, Commute z x) (ee : e * e = e) (ef : e * f = e) (fe : f * e = e)
    (ff : f * f = f) (fw : Commute f w) (ww : w * w = z) (sw : s * w = d)
    (es : e * s = e) (ut : u = r • (f * d * f)) (tt : t = (r + r⁻¹) • (e * d * e))
    (cosets : (q + 1) • e = f + q • (f * s * f)) :
    u * f = u ∧ t * e = t ∧ (1+q⁻¹) • (e*u*e) = t ∧
    e*u^2 = t*(e*u)-z*e ∧ u = (1+q⁻¹) • (e*u) - r⁻¹ • (f*w) ∧
    r⁻¹ • (u*(f*w)) = (1+q⁻¹) • (z*e) - q⁻¹ • (z*f) := by
  have wf : w*f = f*w := fw.eq.symm
  have ewf : e*w*f = e*w := by rw [mul_assoc,wf,← mul_assoc,ef]
  have fwf : f*w*f = f*w := by rw [mul_assoc,wf,← mul_assoc,ff]
  have uf : u*f = u := by rw [ut,smul_mul_assoc,mul_assoc,ff]
  have te : t*e = t := by rw [tt,smul_mul_assoc,mul_assoc,ee]
  have teq : t = (r+r⁻¹) • (e*w*e) := by rw [tt,← sw,← mul_assoc,es]
  have eu : e*u = r • (e*w) := by
    rw [ut,mul_smul_comm,← mul_assoc,← mul_assoc,ef,← sw,← mul_assoc,es,ewf]
  have a : (1+q⁻¹)*r = r+r⁻¹ := by rw [← sq];field_simp
  have dec : u = (r+r⁻¹) • (e*w) - r⁻¹ • (f*w) := by
    have g := congrArg (fun x : R => r⁻¹ • (x*w)) cosets
    change r⁻¹ • ((q+1) • e * w) = r⁻¹ • ((f+q • (f*s*f))*w) at g
    rw [add_mul,smul_mul_assoc,smul_mul_assoc,smul_add,smul_smul,smul_smul,
      show r⁻¹*(q+1) = r+r⁻¹ by rw [← sq];field_simp,
      show r⁻¹*q = r by rw [← sq];field_simp] at g
    have fds : f*s*f*w = f*d*f := by rw [mul_assoc,fw.eq,← mul_assoc,mul_assoc f s,sw]
    rw [fds,← ut] at g
    rw [g];abel
  have e2 : e*w*(f*w)=z*e := by rw [← mul_assoc,ewf,mul_assoc,ww,(hz e).eq]
  have f2 : f*w*(f*w)=z*f := by rw [← mul_assoc,fwf,mul_assoc,ww,(hz f).eq]
  have e3 : e*w*e*(e*w)=e*w*(e*w) := by rw [← mul_assoc,mul_assoc (e*w) e e,ee,mul_assoc]
  refine ⟨uf,te,?_,?_,?_,?_⟩
  · rw [eu,smul_mul_assoc,smul_smul,a,teq]
  · rw [pow_two,← mul_assoc,eu,teq]
    conv_lhs => rhs;rw [dec]
    rw [mul_sub,mul_smul_comm,mul_smul_comm,smul_mul_assoc,smul_mul_assoc,smul_smul,smul_smul,
      smul_mul_assoc,mul_smul_comm,smul_smul,inv_mul_cancel₀ hr,one_smul,
      e2,e3]
  · rw [eu,smul_smul,a,dec]
  · rw [dec,sub_mul,smul_mul_assoc,smul_mul_assoc,e2,f2,smul_sub,smul_smul,smul_smul,
      show r⁻¹*(r+r⁻¹) = 1+q⁻¹ by rw [← sq];field_simp,
      show r⁻¹*r⁻¹ = q⁻¹ by rw [← sq,pow_two,mul_inv]]
set_option maxHeartbeats 1500000 in
private lemma compare (t z e : R) (b : ℂ) (Q A : ℕ → R) (tz : t*z=z*t) (te : t*e=t)
    (q0 : Q 0 = (1+b) • e) (q1 : Q 1 = t)
    (qr : ∀ n, Q (n+2) = t*Q (n+1)-z*Q n)
    (a0 : A 0 = 2*e) (a1 : A 1 = t)
    (ar : ∀ n, A (n+2) = t*A (n+1)-z*A n) :
    ∀ n, Q (n+2) - z*Q n = A (n+2) - b • (z*A n) := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [qr 0,ar 0,q1,q0,a1,a0,add_smul,one_smul,two_mul,mul_add,mul_add,mul_smul_comm,smul_add]
    abel
  | one =>
    rw [qr 1,ar 1,qr 0,ar 0,q1,q0,a1,a0,add_smul,one_smul,two_mul]
    simp only [mul_add,mul_sub,mul_smul_comm,← mul_assoc,tz,show z*t*e = z*t by rw [mul_assoc,te]]
    abel
  | more n i j =>
    have step (Q : ℕ → R) (s : ℂ) (r : ∀ n, Q (n+2) = t*Q (n+1)-z*Q n) :
        Q (n+2+2)-s • (z*Q (n+2)) =
        t*(Q (n+1+2)-s • (z*Q (n+1)))-z*(Q (n+2)-s • (z*Q n)) := by
      rw [r (n+2),r n]
      simp only [mul_sub,mul_smul_comm,smul_sub,← mul_assoc,tz]
      abel
    have left := step Q 1 qr
    simp only [one_smul] at left
    rw [left,j,i,← step A b ar]
set_option maxHeartbeats 1800000 in
private lemma trStep (τ : R →+ M) (e f u z w : R) (r b : ℂ)
    (hz : ∀ x, Commute z x) (ee : e*e=e) (uf : u*f=u)
    (dec : u = (1+b) • (e*u) - r • (f*w))
    (dec2 : r • (u*(f*w)) = (1+b) • (z*e) - b • (z*f))
    (cyce : ∀ x, τ (e*x) = τ (x*e)) (cycu : ∀ x, τ (u*x) = τ (x*u))
    (A : ℕ → R) (n j : ℕ) (a : ℂ)
    (h : (1+b) • (e*u^(n+2)*e) - z*((1+b) • (e*u^n*e)) =
         A (n+2) - b • (z*A n)) :
    τ (a • (z^j * (u^(n+2)*f))) - τ (a • (z^j*A (n+2))) =
    τ ((a*b) • (z^(j+1) * (u^n*f))) - τ ((a*b) • (z^(j+1)*A n)) := by
  have rot (x y : R) (cy : ∀ p, τ (x*p) = τ (p*x)) (s : ℂ) :
      τ (s • (z^j * (x*y))) = τ (s • (z^j * (y*x))) := by
    have g := cy (s • (z^j*y))
    rw [mul_smul_comm,smul_mul_assoc,← mul_assoc x,← ((hz x).pow_left j).eq,
      mul_assoc,mul_assoc] at g
    exact g
  have cyc (y : R) (s : ℂ) : τ (s • (z^j*(e*y*e))) = τ (s • (z^j*(y*e))) := by
    rw [mul_assoc e y e,rot e (y*e) cyce, mul_assoc y e e,ee]
  have alg : u^(n+2)*f - b • (z*(u^n*f)) =
      (1+b) • (u^(n+1)*e*u) - (1+b) • (z*u^n*e) := by
    rw [pow_succ u (n+1),mul_assoc,uf]
    conv_lhs => lhs;rhs;rw [dec]
    rw [mul_sub,mul_smul_comm,mul_smul_comm,← mul_assoc (u^(n+1)) e u,
      pow_succ u n,mul_assoc (u^n) u (f*w),show r • (u^n*(u*(f*w))) = u^n * (r • (u*(f*w))) by rw [mul_smul_comm],dec2,
      mul_sub,mul_smul_comm,mul_smul_comm,← mul_assoc (u^n) z e,← mul_assoc (u^n) z f,
      ← (hz (u^n)).eq,mul_assoc z (u^n) f]
    abel
  have eq : τ (a • (z^j*(u^(n+2)*f - b • (z*(u^n*f))))) =
      τ (a • (z^j*(A (n+2)-b • (z*A n)))) := by
    rw [alg,← h]
    simp only [mul_sub,smul_sub,mul_smul_comm,smul_smul,map_sub]
    rw [← rot u (u^(n+1)*e) cycu,← mul_assoc u (u^(n+1)) e,← pow_succ',cyc,
        ← mul_assoc z (e*u^n) e,← mul_assoc z e, (hz e).eq,mul_assoc e z (u^n),cyc]
  simp only [mul_sub,smul_sub,mul_smul_comm,smul_smul,map_sub,← mul_assoc (z^j) z,← pow_succ] at eq
  rw [← sub_eq_zero] at eq ⊢
  convert eq using 1 <;> abel
end RecurFB
open RecurFB
set_option maxHeartbeats 1800000 in

theorem Conjectures.Bsd.ClosureCocenterReed : (by classical exact ∀ {R : Type*} [Ring R] [Algebra ℂ R] {M : Type*} [AddCommGroup M], (let adams : ℕ → R → R → R := fun n x z => (Nat.rec (motive := fun _ => R × R) (2, x) (fun _ p => (p.2, x * p.2 - z * p.1)) n).1; ∀ (τ : R →+ M) (e f t u z d w s : R) (r q : ℂ) (hr : r ≠ 0) (sq : r ^ 2 = q) (hz : ∀ x, Commute z x) (ee : e * e = e) (ef : e * f = e) (fe : f * e = e) (ff : f * f = f) (fw : Commute f w) (ww : w * w = z) (sw : s * w = d) (es : e * s = e) (ut : u = r • (f * d * f)) (tt : t = (r + r⁻¹) • (e * d * e)) (cosets : (q + 1) • e = f + q • (f * s * f)) (cyce : ∀ x, τ (e * x) = τ (x * e)) (cycu : ∀ x, τ (u * x) = τ (x * u)) (k n : ℕ), τ ((u ^ (k * (n + 2)) - q⁻¹ ^ k • (z ^ k * u ^ (k * n))) * f) = τ ((adams (k * (n + 2)) t z - q⁻¹ ^ k • (z ^ k * adams (k * n) t z)) * e))) := by
  intro R _ _ M _ adams τ e f t u z d w s r q hr sq hz ee ef fe ff fw ww sw es ut tt cosets cyce cycu k n
  obtain ⟨uf,te,eu,eu2,dec,dec2⟩ := RecurFB.reduce e f t u z d w s r q hr sq hz ee ef fe ff fw ww sw es ut tt cosets
  let A := fun i => adams i t z * e
  let Q := fun i : ℕ => (1+q⁻¹) • (e*u^i*e)
  have qr (i) : Q (i+2) = t * Q (i+1) - z * Q i := by
    unfold Q
    rw [Nat.add_comm i 2,pow_add,← mul_assoc e (u^2),eu2,sub_mul,sub_mul,
      mul_smul_comm,mul_smul_comm,← smul_sub,pow_succ' u i]
    simp only [mul_assoc]
  have ar (i) : A (i+2) = t*A (i+1)-z*A i := by
    have a : adams (i+2) t z = t * adams (i+1) t z - z * adams i t z := rfl
    unfold A
    rw [a,sub_mul,mul_assoc,mul_assoc]
  have co := RecurFB.compare t z e q⁻¹ Q A (hz t).eq.symm te
    (by simp [Q,ee]) (by simpa [Q] using eu) qr rfl (show t*e=t from te) ar
  let diff := fun (i j : ℕ) =>
    τ (q⁻¹^j • (z^j * (u^i*f))) - τ (q⁻¹^j • (z^j * A i))
  have step (i j) : diff (i+2) j = diff i (j+1) := by
    unfold diff
    rw [pow_succ q⁻¹ j]
    exact RecurFB.trStep τ e f u z w r⁻¹ q⁻¹ hz ee uf dec dec2 cyce cycu A i j (q⁻¹^j) (co i)
  have loop (i m j : ℕ) : diff (i+2*m) j = diff i (j+m) := by
    induction m generalizing j with
    | zero => simp
    | succ m ih =>
      rw [show i+2*(m+1) = (i+2*m)+2 by omega,step,ih,show j+1+m=j+(m+1) by omega]
  have res := loop (k*n) k 0
  simp only [diff,pow_zero,one_mul,one_smul,Nat.zero_add,A] at res
  rw [Nat.mul_add,Nat.mul_comm k 2,sub_mul,sub_mul,smul_mul_assoc,smul_mul_assoc,
    mul_assoc (z^k) _ f,mul_assoc (z^k) _ e,map_sub,map_sub]
  rw [← sub_eq_zero] at res ⊢
  convert res using 1 <;> abel
