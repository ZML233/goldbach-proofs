import Conjectures.Bsd.LfunctionRational.Part01
import Conjectures.Bsd.LfunctionRational.Part09
import Conjectures.Bsd.LfunctionRational.Part11
import Conjectures.Bsd.LfunctionRational.Part12
import Conjectures.Bsd.LfunctionRational.Part15
import Conjectures.Bsd.LfunctionRational.Part20
import Conjectures.Bsd.LfunctionRational.Part48
import Conjectures.Bsd.LfunctionRational.Part57
import Mathlib.RingTheory.Valuation.LocalSubring

/-
Adapted from OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics.
-/

/- @MOD OAI.NumberTheory.RankCircuits.XL.Reef.JettyProof -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Reef

open Analytic Auto Gal Filter

private lemma puff [Fiber.Spec] (p : Nat.Primes) :
    ∀ᶠ q in cofinite, Tack.Puff p (Sect (V p)) q (Zq q) := by
  filter_upwards [eventually_cofinite_ne p] with q hq
  obtain ⟨b,h⟩ := Fiber.Spec.holds p q hq.symm
  exact ⟨b,Nat.cast_ne_zero.mpr h.pos.ne',fun x hx => by
    rw [Nat.cast_smul_eq_nsmul]; exact h.es x hx⟩

theorem jetty [Geometry] [Ledge] [Germs] [Sparks] [Sys.Bell] [Fiber.Spec] :
    Jetty where
  signal {E} _ P hP {p} hp W hr hi := by
    obtain ⟨c⟩ := Jet.cruise P hP
    obtain ⟨A,ha,_⟩ := Ledge.matchPoly E
    have he := ha p hp W hr
    obtain ⟨r⟩ := hr
    exact (c.braid r).signal hi (Sys.Bell.diagnostic W hp hi)
      he (puff p) scalar_V (Sparks.law p)
end OAI.NumberTheory.RankCircuits.XL.Reef
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.EC.Biquad -/
section
section

namespace OAI.NumberTheory.RankCircuits.EC.Curve

section
variable {R : Type*} [CommRing R] (a b : ℤ)

def kxx (x s y t : R) := (x*y - a*(s*t))^2 - 4*b*((s*t)*(x*t+y*s))
def kmid (x s y t : R) := (x*y + a*(s*t))*(x*t+y*s) + 2*b*(s*t)^2
def kss (x s y t : R) := (x*t-y*s)^2
end

variable {a b : ℤ} {F G : Type*} [Field F] [AddCommGroup G]
  (E : Curve a b F G)

structure Lift (P : G) (X S : F) : Prop where
  zero : S = 0 ↔ P = 0
  x : P ≠ 0 → X = E.x P * S
  nz : S = 0 → X ≠ 0

namespace Lift
variable {E} {P : G} {X S Y T : F}

lemma inf (h : X ≠ 0) : E.Lift 0 X 0 := ⟨by simp, by simp, fun _ => h⟩

lemma rat (hp : P ≠ 0) (hs : S ≠ 0) : E.Lift P (E.x P * S) S :=
  ⟨by simp [hp, hs], fun _ => rfl, fun h => (hs h).elim⟩

lemma aff (E : Curve a b F G) (hp : P ≠ 0) : E.Lift P (E.x P) 1 := by
  simpa using rat (E := E) hp one_ne_zero

lemma neg (h : E.Lift P X S) : E.Lift (-P) X S :=
  ⟨by simpa using h.zero, by simpa using h.x, h.nz⟩

lemma scale (h : E.Lift P X S) {c} (hc : c ≠ 0) : E.Lift P (X*c) (S*c) := by
  rcases eq_or_ne S 0 with rfl|hs
  · rw [h.zero.mp rfl,zero_mul]
    exact inf (mul_ne_zero (h.nz rfl) hc)
  · have hp := h.zero.not.mp hs
    rw [h.x hp,mul_assoc]
    exact rat hp (mul_ne_zero hs hc)

lemma match_scale (h : E.Lift P X S) (g : E.Lift P Y T) :
    ∃ c, c ≠ 0 ∧ X = Y*c ∧ S = T*c := by
  rcases eq_or_ne P 0 with rfl|hp
  · have hx := h.nz (h.zero.mpr rfl)
    have hy := g.nz (g.zero.mpr rfl)
    exact ⟨X/Y,div_ne_zero hx hy,(mul_div_cancel₀ _ hy).symm,
      by rw [h.zero.mpr rfl,g.zero.mpr rfl,zero_mul]⟩
  · have hs := h.zero.not.mpr hp
    have ht := g.zero.not.mpr hp
    rw [h.x hp,g.x hp]
    exact ⟨S/T,div_ne_zero hs ht,by rw [mul_assoc,mul_div_cancel₀ _ ht],
      (mul_div_cancel₀ _ ht).symm⟩

lemma recover (h : E.Lift P X S) {u v} (hv : v ≠ 0)
    (hx : Y*u = X*v) (hs : T*u = S*v) : E.Lift P Y T := by
  have hu : u ≠ 0 := by
    rintro rfl
    simp [hv] at hx hs
    exact h.nz hs hx
  rw [←eq_div_iff hu,mul_div_assoc] at hx hs
  rw [hx,hs]
  exact h.scale (div_ne_zero hv hu)
end Lift

def Tensor (P Q : G) (A B C D : F) : Prop :=
  ∃ x s y t, E.Lift P x s ∧ E.Lift Q y t ∧ A = x*y ∧ B = x*t ∧ C = s*y ∧ D = s*t

namespace Tensor
variable {E} {P Q : G} {A B C D x s y t : F}

lemma swap (h : E.Tensor P Q A B C D) : E.Tensor Q P A C B D := by
  obtain ⟨_,_,_,_,p,q,rfl,rfl,rfl,rfl⟩ := h
  exact ⟨_,_,_,_,q,p,mul_comm ..,mul_comm ..,mul_comm ..,mul_comm ..⟩

lemma det (h : E.Tensor P Q A B C D) : A*D = B*C := by
  obtain ⟨_,_,_,_,-,-,rfl,rfl,rfl,rfl⟩ := h
  ring

lemma left (h : E.Tensor P Q (x*y) (x*t) (s*y) (s*t)) : E.Lift P x s := by
  obtain ⟨X,S,Y,T,p,q,a',b',c',d'⟩ := h
  rcases eq_or_ne T 0 with rfl|ht
  · exact p.recover (q.nz rfl) a' c'
  · exact p.recover ht b' d'

lemma right (h : E.Tensor P Q (x*y) (x*t) (s*y) (s*t)) : E.Lift Q y t :=
  left (Q := P) (y := x) (t := s) (by simpa [mul_comm] using h.swap)

end Tensor

variable {P Q : G}

lemma k_chord (hp : P ≠ 0) (hq : Q ≠ 0) (hr : P+Q ≠ 0) :
    kmid a b (E.x P) 1 (E.x Q) 1 - 2*E.y P*E.y Q =
      E.x (P+Q)*kss (E.x P) 1 (E.x Q) 1 := by
  obtain ⟨m,h⟩ := E.add hp hq hr
  rw [h.sum]
  have p := E.on hp
  have q := E.on hq
  unfold On at *
  unfold kmid kss
  linear_combination -(m*(E.x P-E.x Q)+E.y P-E.y Q)*h.slope - p - q

lemma k_diag (hp : P ≠ 0) :
    E.Tensor (P+P) 0
      (kxx a b (E.x P) 1 (E.x P) 1)
      (kmid a b (E.x P) 1 (E.x P) 1 - 2*E.y P*E.y P)
      (kmid a b (E.x P) 1 (E.x P) 1 + 2*E.y P*E.y P)
      (kss (E.x P) 1 (E.x P) 1) := by
  let d := 3*E.x P^2 + a
  let x := d^2 - 2*E.x P*(2*E.y P)^2
  have on := E.on hp
  have h : E.Lift (P+P) x ((2*E.y P)^2) := by
    rcases eq_or_ne (P+P) 0 with r|r
    · have z := (E.y_eq_zero P).mpr r
      have nd := (on.smooth E.smooth).resolve_right (by simp [z])
      simp [x,z,r]
      exact Lift.inf (pow_ne_zero _ nd)

    · obtain ⟨m,c⟩ := E.add hp hp r
      have md : m*(2*E.y P) = d := by unfold d; linear_combination c.dual
      rw [show x = E.x (P+P)*(2*E.y P)^2 by unfold x; rw [c.sum,←md]; ring]
      exact Lift.rat r (pow_ne_zero _ (mul_ne_zero E.smooth.two
        ((E.y_eq_zero P).not.mpr r)))
  refine ⟨_,_,_,_,h,Lift.inf one_ne_zero,?_,?_,?_,by simp [kss]⟩
  all_goals unfold On at on
  · unfold x d kxx; linear_combination 8*E.x P*on
  · unfold kmid; linear_combination -2*on
  · unfold kmid; linear_combination -2*on

lemma k_det {x y u v : F} (p : On a b x y) (q : On a b u v) :
    kxx a b x 1 u 1 * kss x 1 u 1 =
      (kmid a b x 1 u 1 - 2*y*v) * (kmid a b x 1 u 1 + 2*y*v) := by
  rw [mul_comm (_-_),←sq_sub_sq,mul_pow,mul_pow,p,q]
  unfold kxx kss kmid
  ring

lemma k_tensor (hp : P ≠ 0) (hq : Q ≠ 0) :
    E.Tensor (P+Q) (P-Q)
      (kxx a b (E.x P) 1 (E.x Q) 1)
      (kmid a b (E.x P) 1 (E.x Q) 1 - 2*E.y P*E.y Q)
      (kmid a b (E.x P) 1 (E.x Q) 1 + 2*E.y P*E.y Q)
      (kss (E.x P) 1 (E.x Q) 1) := by
  rcases eq_or_ne (P-Q) 0 with m|m
  · rw [m,sub_eq_zero.mp m]; exact E.k_diag hq
  rcases eq_or_ne (P+Q) 0 with u|u
  · rw [eq_neg_of_add_eq_zero_right u]
    simpa [sub_eq_add_neg] using (E.k_diag hp).swap
  have ne := (E.x_eq_iff hp hq).not.mpr (not_or.mpr ⟨mt sub_eq_zero.mpr m,
    mt eq_neg_iff_add_eq_zero.mp u⟩)
  have d : kss (E.x P) 1 (E.x Q) 1 ≠ 0 := by simp [kss,sub_ne_zero.mpr ne]
  have b' := E.k_chord hp hq u
  have c := E.k_chord hp (neg_ne_zero.mpr hq) (by rwa [←sub_eq_add_neg])
  rw [x_neg,y_neg,mul_neg,sub_neg_eq_add,←sub_eq_add_neg] at c
  refine ⟨_,_,_,_,Lift.aff E u,Lift.rat m d,?_,b',by rw [c,one_mul],by rw [one_mul]⟩
  apply mul_right_cancel₀ d
  rw [k_det (E.on hp) (E.on hq),b',c]; ring

lemma k_sym {x s y t} (p : E.Lift P x s) (q : E.Lift Q y t) :
    ∃ X S Y T, E.Lift (P+Q) X S ∧ E.Lift (P-Q) Y T ∧
      kxx a b x s y t = X*Y ∧ 2*kmid a b x s y t = X*T+S*Y ∧ kss x s y t = S*T := by
  rcases eq_or_ne P 0 with rfl|hp
  · have z := p.zero.mpr rfl
    have nx := p.nz z
    rw [z,zero_add,zero_sub]
    exact ⟨_,_,_,_,q.scale nx, q.neg.scale nx, by unfold kxx; ring,
      by unfold kmid; ring, by unfold kss; ring⟩
  rcases eq_or_ne Q 0 with rfl|hq
  · have z := q.zero.mpr rfl
    have ny := q.nz z
    rw [z,add_zero,sub_zero]
    exact ⟨_,_,_,_,p.scale ny,p.scale ny,by unfold kxx; ring,
      by unfold kmid; ring, by unfold kss; ring⟩
  obtain ⟨_,_,_,_,u,v,e,f,g,h⟩ := E.k_tensor hp hq
  have ne := mul_ne_zero (p.zero.not.mpr hp) (q.zero.not.mpr hq)
  rw [p.x hp,q.x hq]
  refine ⟨_,_,_,_,u.scale ne,v.scale ne,?_,?_,?_⟩
  · unfold kxx at *
    linear_combination (s*t)^2*e
  · unfold kmid at *
    linear_combination (s*t)^2*f + (s*t)^2*g
  · unfold kss at *
    linear_combination (s*t)^2*h

lemma k_reflect {x s y t m n} (p : E.Lift P x s) (q : E.Lift Q y t) (r : E.Lift (P-Q) m n) :
    ∃ X S, E.Lift (P+Q) X S ∧
      kxx a b x s y t = X*m ∧ 2*kmid a b x s y t = X*n+S*m ∧ kss x s y t = S*n := by
  obtain ⟨_,_,_,_,u,v,A,C,D⟩ := E.k_sym p q
  obtain ⟨c,hc,rfl,rfl⟩ := v.match_scale r
  rw [A,C,D]
  exact ⟨_,_,u.scale hc,by ring,by ring,by ring⟩

end OAI.NumberTheory.RankCircuits.EC.Curve
end
end

/- @MOD OAI.NumberTheory.RankCircuits.EC.Head -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC.Curve
open Polynomial

variable {F : Type*} [Field F]

structure Head (p : F[X]) (n : ℕ) (c : F) : Prop where
  le : p.natDegree ≤ n
  coeff : p.coeff n = c

namespace Head

variable {p q : F[X]} {n m : ℕ} {c d : F}

lemma ne (h : Head p n c) (hc : c ≠ 0) : p ≠ 0 := by
  rintro rfl
  exact hc (h.coeff.symm.trans (coeff_zero _))

lemma natDegree (h : Head p n c) (hc : c ≠ 0) : p.natDegree = n :=
  le_antisymm h.le (le_natDegree_of_ne_zero (by rwa [h.coeff]))

lemma leading (h : Head p n c) (hc : c ≠ 0) : p.leadingCoeff = c := by
  rw [leadingCoeff,h.natDegree hc,h.coeff]

lemma monic (h : Head p n 1) : p.Monic := h.leading one_ne_zero

lemma of_monic (h : p.Monic) : Head p p.natDegree 1 := ⟨le_rfl,h⟩

lemma of_lt (h : p.natDegree < n) : Head p n 0 :=
  ⟨h.le,coeff_eq_zero_of_natDegree_lt h⟩

lemma lt (h : Head p n 0) (hp : p ≠ 0) : p.natDegree < n := by
  apply lt_of_le_of_ne h.le
  rintro rfl
  exact hp (leadingCoeff_eq_zero.mp h.coeff)

lemma nil (h : Head p 0 c) : p = C c := by
  rw [← h.coeff]
  exact eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h.le)

lemma const (c : F) : Head (C c) 0 c := ⟨by simp,by simp⟩

lemma zero : Head (0:F[X]) n 0 := ⟨by simp,by simp⟩

lemma one : Head (1:F[X]) 0 1 := ⟨by simp,by simp⟩

lemma var : Head (X:F[X]) 1 1 := ⟨by simp,by simp⟩

lemma map (h : Head p n c) (f : F →+* F) : Head (p.map f) n (f c) :=
  ⟨natDegree_map_le.trans h.le, by rw [coeff_map,h.coeff]⟩

lemma add (h : Head p n c) (g : Head q n d) : Head (p+q) n (c+d) :=
  ⟨natDegree_add_le_of_degree_le h.le g.le,by rw [coeff_add,h.coeff,g.coeff]⟩

lemma sub (h : Head p n c) (g : Head q n d) : Head (p-q) n (c-d) :=
  ⟨(natDegree_sub_le ..).trans (max_le h.le g.le),by rw [coeff_sub,h.coeff,g.coeff]⟩

lemma mul (h : Head p n c) (g : Head q m d) : Head (p*q) (n+m) (c*d) :=
  ⟨natDegree_mul_le.trans (add_le_add h.le g.le),
    by rw [coeff_mul_add_eq_of_natDegree_le h.le g.le,h.coeff,g.coeff]⟩

lemma cancel (h : Head (p*q) (n+m) c) (g : Head q m 1) : Head p n c := by
  have hp : p.natDegree ≤ n := by
    rcases eq_or_ne p 0 with rfl|nz
    · simp
    simpa [natDegree_mul nz g.monic.ne_zero,g.natDegree one_ne_zero] using h.le
  exact ⟨hp,by rw [←h.coeff,coeff_mul_add_eq_of_natDegree_le hp g.le,g.coeff,mul_one]⟩

lemma scale (h : Head p n c) (d : F) : Head (C d*p) n (d*c) := by
  simpa using (const d).mul h

lemma pow (h : Head p n c) (k : ℕ) : Head (p^k) (k*n) (c^k) := by
  induction k with
  | zero => simpa using (one (F := F))
  | succ k ih =>
    rw [pow_succ,pow_succ,Nat.succ_mul]
    exact ih.mul h


lemma compose {A B : F[X]} (h : Head p n c) (a : Head A m 1) (b : Head B m 0) :
    ∃ q : F[X], Head q (n*m) c ∧
      (∀ x y, A.eval x = y * B.eval x → q.eval x = p.eval y * B.eval x ^ n) ∧
      ∀ x, B.eval x = 0 → q.eval x = c * A.eval x ^ n := by
  induction n generalizing p with
  | zero =>
    rw [h.nil,zero_mul]
    exact ⟨_,const c,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨q,hq,fin,inf⟩ := ih (p := p.divX) ⟨by
      rw [natDegree_divX_eq_natDegree_tsub_one]; exact Nat.sub_le_iff_le_add.mpr h.le,
      by rw [coeff_divX,h.coeff]⟩
    refine ⟨q*A + C (p.coeff 0)*B^(n+1), ?_, ?_, ?_⟩
    · rw [Nat.succ_mul]
      have h1 := (b.pow (n+1)).scale (p.coeff 0)
      rw [Nat.succ_mul] at h1
      simpa using (hq.mul a).add h1
    · intro x y e
      conv_rhs => rw [←p.divX_mul_X_add]
      simp only [eval_add,eval_mul,eval_C,eval_pow,fin x y e,e,eval_X]
      ring
    · intro x e
      rw [eval_add,eval_mul,inf x e,eval_mul,eval_pow,e]
      ring

end Head

variable (a b : ℤ) {x s y t : F[X]} {n m : ℕ}

lemma kxx_head (hx : Head x n 1) (hs : Head s n 0) (hy : Head y m 1) (ht : Head t m 0) :
    Head (kxx a b x s y t) (2*(n+m)) 1 := by
  have h := hy.mul hs
  rw [add_comm] at h
  have g := ((hs.mul ht).mul ((hx.mul ht).add h)).scale (4*b)
  rw [←two_mul] at g
  simpa [map_ofNat,kxx] using (((hx.mul hy).sub ((hs.mul ht).scale a)).pow 2).sub g

lemma kmid_head (hx : Head x n 1) (hs : Head s n 0) (hy : Head y m 1) (ht : Head t m 0) :
    Head (kmid a b x s y t) (2*(n+m)) 0 := by
  have h := hy.mul hs
  rw [add_comm] at h
  have g := ((hx.mul hy).add ((hs.mul ht).scale a)).mul ((hx.mul ht).add h)
  rw [←two_mul] at g
  simpa [map_ofNat,kmid] using g.add (((hs.mul ht).pow 2).scale (2*b))

lemma eval_kxx (z : F) : (kxx a b x s y t).eval z =
    kxx a b (x.eval z) (s.eval z) (y.eval z) (t.eval z) := by simp [kxx]

lemma eval_kmid (z : F) : (kmid a b x s y t).eval z =
    kmid a b (x.eval z) (s.eval z) (y.eval z) (t.eval z) := by simp [kmid]

lemma eval_kss (z : F) : (kss x s y t).eval z =
    kss (x.eval z) (s.eval z) (y.eval z) (t.eval z) := by simp [kss]

end OAI.NumberTheory.RankCircuits.EC.Curve
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.EC.Kummer -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC.Curve
open Polynomial

variable {a b : ℤ} {F G : Type*} [Field F] [AddCommGroup G] (E : Curve a b F G)

structure Represents (f : G → G) (A B : F[X]) (d : ℕ) : Prop where
  num : Head A d 1
  den : Head B d 0
  eval : ∀ {P}, P ≠ 0 → E.Lift (f P) (A.eval (E.x P)) (B.eval (E.x P))

def HasDegree (f : G → G) (n : ℤ) : Prop :=
  f 0 = 0 ∧ ∃ (A B : F[X]) (d : ℕ), n = d ∧ E.Represents f A B d

lemma exists_x [IsAlgClosed F] (x : F) : ∃ P, P ≠ 0 ∧ E.x P = x := by
  obtain ⟨y,h⟩ := IsAlgClosed.exists_pow_nat_eq (x^3+a*x+b) (by decide : 0 < 2)
  exact ⟨E.mkPt (show On a b x y from h),by simp⟩

lemma poly_ext [IsAlgClosed F] {A B : F[X]}
    (h : ∀ P, P ≠ 0 → A.eval (E.x P) = B.eval (E.x P)) : A = B :=
  Polynomial.funext fun x => by obtain ⟨P,p,rfl⟩ := E.exists_x x; exact h P p

variable {E} {f g : G → G} {A B : F[X]} {d : ℕ}

lemma Represents.coprime [IsAlgClosed F] (h : E.Represents f A B d) :
    IsCoprime A B := by
  rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed F F]
  intro x
  obtain ⟨P,p,rfl⟩ := E.exists_x x
  exact or_iff_not_imp_right.mpr (fun e => (h.eval p).nz (not_not.mp e))

lemma Represents.unique [IsAlgClosed F] (h : E.Represents f A B d)
    {A' B' d'} (h' : E.Represents f A' B' d') : A = A' ∧ B = B' := by
  have cross : A*B' = A'*B := E.poly_ext fun _ p => by
    obtain ⟨c,-,x,s⟩ := (h.eval p).match_scale (h'.eval p)
    rw [eval_mul,eval_mul,x,s]
    ring
  have m := h.num.monic
  have dvd : A ∣ A' := h.coprime.dvd_of_dvd_mul_right (cross ▸ dvd_mul_right _ _)
  have dvd' : A' ∣ A := h'.coprime.dvd_of_dvd_mul_right (cross.symm ▸ dvd_mul_right _ _)
  have := eq_of_monic_of_dvd_of_natDegree_le m h'.num.monic dvd
    (natDegree_le_of_dvd dvd' m.ne_zero)
  subst A'
  exact ⟨rfl,mul_left_cancel₀ m.ne_zero cross.symm⟩

namespace HasDegree

variable {n m : ℤ}

lemma nonneg (h : E.HasDegree f n) : 0 ≤ n := by
  obtain ⟨-,_,_,_,rfl,-⟩ := h
  positivity

lemma zero (E : Curve a b F G) : E.HasDegree (fun _ => 0) 0 :=
  ⟨rfl,1,0,0,rfl,.one,.zero,fun _ => by simpa using Lift.inf (E := E) one_ne_zero⟩

lemma eq_zero (h : E.HasDegree f 0) (P : G) : f P = 0 := by
  rcases eq_or_ne P 0 with rfl|p
  · exact h.1
  obtain ⟨-,U,V,d,hd,r⟩ := h
  obtain rfl : d = 0 := by omega
  exact (r.eval p).zero.mp (by simp [r.den.nil])

lemma id (E : Curve a b F G) : E.HasDegree (fun P => P) 1 :=
  ⟨rfl,X,1,1,rfl,.var,.of_lt (by simp),fun p => by simpa using Lift.aff E p⟩

lemma neg (h : E.HasDegree f n) : E.HasDegree (fun P => -f P) n := by
  obtain ⟨h0,_,_,_,rfl,r⟩ := h
  exact ⟨by simp [h0],_,_,_,rfl,r.num,r.den,fun p => (r.eval p).neg⟩

lemma comp (h : E.HasDegree f n) (k : E.HasDegree g m) :
    E.HasDegree (fun P => f (g P)) (n*m) := by
  obtain ⟨h0,_,_,d,rfl,r⟩ := h
  obtain ⟨k0,_,_,_,rfl,s⟩ := k
  obtain ⟨_,hx,xf,xi⟩ := r.num.compose s.num s.den
  obtain ⟨_,hy,yf,yi⟩ := r.den.compose s.num s.den
  refine ⟨by simp [k0,h0],_,_,_,(Int.natCast_mul ..).symm,hx,hy,?_⟩
  intro P p
  have l := s.eval p

  rcases eq_or_ne (g P) 0 with e|e
  · have z := l.zero.mpr e
    rw [e,h0,xi _ z,yi _ z,one_mul,zero_mul]
    exact Lift.inf (pow_ne_zero _ (l.nz z))
  · rw [xf _ _ (l.x e),yf _ _ (l.x e)]
    exact (r.eval e).scale (pow_ne_zero _ (l.zero.not.mpr e))

lemma extract {Y T : F[X]} (cop : IsCoprime Y T) (L M D : F[X]) :
    ∃ A B : F[X], ∀ z x s,
      L.eval z = x * Y.eval z →
      M.eval z = x * T.eval z + s * Y.eval z →
      D.eval z = s * T.eval z →
      A.eval z = x ∧ B.eval z = s := by
  obtain ⟨u,v,e⟩ := cop
  let q := L*u^2 + M*u*v + D*v^2
  refine ⟨L*u+L*u+M*v-Y*q, M*u+D*v+D*v-T*q,?_⟩
  intro z x s l m d
  have h := congrArg (eval z) e
  have hq : q.eval z = x*u.eval z + s*v.eval z := by
    simp only [eval_add,eval_mul,eval_pow,q,l,m,d]
    simp only [eval_add,eval_mul,eval_one] at h
    linear_combination (x*u.eval z + s*v.eval z)*h
  simp only [eval_add,eval_mul,eval_sub,eval_one,l,m,d,hq] at h ⊢
  exact ⟨by linear_combination x*h, by linear_combination s*h⟩







lemma reflect [IsAlgClosed F] (h : E.HasDegree f n) (k : E.HasDegree g m)
    {t} (q : E.HasDegree (fun P => f P - g P) t) :
    E.HasDegree (fun P => f P + g P) (2*(n+m) - t) := by
  obtain ⟨h0,x,s,i,rfl,h⟩ := h
  obtain ⟨k0,y,u,j,rfl,k⟩ := k
  obtain ⟨-,Y,T,l,rfl,q⟩ := q
  let L := kxx a b x s y u
  let M := 2 * kmid a b x s y u
  let D := kss x s y u
  obtain ⟨A',B',ex⟩ := extract q.coprime L M D
  have val (P) (p : P ≠ 0) :
      E.Lift (f P+g P) (A'.eval (E.x P)) (B'.eval (E.x P)) ∧
      (A'*Y).eval (E.x P) = L.eval (E.x P) ∧
      (B'*Y).eval (E.x P) = (M-A'*T).eval (E.x P) := by
    obtain ⟨x',s',lift,e,f',g'⟩ := E.k_reflect (h.eval p) (k.eval p) (q.eval p)
    specialize ex (E.x P) x' s'
    simp only [L,M,D,eval_kxx,eval_kmid,eval_kss,eval_sub,eval_mul,eval_ofNat] at ex ⊢
    obtain ⟨r,t'⟩ := ex e f' g'
    simp [r,t',lift,e,f']

  have eqA := E.poly_ext fun P p => (val P p).2.1
  have eqB := E.poly_ext fun P p => (val P p).2.2
  have xx : Head (A'*Y) (2*(i+j)) 1 := by
    rw [eqA]
    exact kxx_head a b h.num h.den k.num k.den
  have deg := xx.natDegree one_ne_zero
  rw [natDegree_mul (left_ne_zero_of_mul xx.monic.ne_zero) q.num.monic.ne_zero,
    q.num.natDegree one_ne_zero] at deg
  rw [←deg] at xx
  have num := xx.cancel q.num
  refine ⟨by simp [h0,k0],_,B',_,by omega,num,?_,fun p => (val _ p).1⟩
  apply Head.cancel _ q.num
  rw [eqB]
  have mid : Head M (A'.natDegree+l) 0 := by
    rw [deg]
    simpa [map_ofNat,M] using (kmid_head a b h.num h.den k.num k.den).scale 2
  simpa using mid.sub (num.mul q.den)

end HasDegree
end OAI.NumberTheory.RankCircuits.EC.Curve
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.EC.World -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC.World

variable (w : World) (g : ℂ ≃+* ℂ) {p : Nat.Primes} (e : ℂ ≃+* Cp p)

lemma v_inf (x) : (inf g).v x = ‖g x‖ := rfl

lemma v_fin (x) : (fin e).v x = ‖e x‖ := rfl

instance : Mist.Ultra (fin e).v :=
  ⟨fun x y ↦ by simp only [v_fin,map_add]; exact PadicComplex.isNonarchimedean ..⟩

lemma inf_nat (n : ℕ) : (inf g).v (n:ℂ) = n := by rw [v_inf]; simp

lemma inf_num (n : ℕ) [n.AtLeastTwo] :
    (inf g).v (OfNat.ofNat n) = n := inf_nat g n

lemma inf_int (n : ℤ) : (inf g).v (n:ℂ) = |(n:ℝ)| := by rw [v_inf]; simp

lemma not_ultra : ¬ Mist.Ultra (inf g).v := by
  intro h
  have h1 := h.na 1 1
  rw [show (1 : ℂ) + 1 = (2 : ℕ) by norm_num, inf_nat, (inf g).v.map_one, max_self] at h1
  norm_num at h1

lemma v_rat_inf (q : ℚ) : (inf g).v (q:ℂ) = |(q:ℝ)| := by rw [v_inf]; simp

lemma v_rat_fin (q : ℚ) : (fin e).v (q:ℂ) = ‖(q:ℚ_[p.val])‖ := by
  rw [v_fin,map_ratCast,←PadicComplex.norm_extends']
  congr 1
  exact (map_ratCast (algebraMap ℚ_[p.val] (Cp p)) _).symm

lemma v_int_fin (n : ℤ) : (fin e).v (n:ℂ) = ‖(n:ℚ_[p.val])‖ := by
  simpa using v_rat_fin e n

lemma v_nat_fin (n : ℕ) : (fin e).v (n:ℂ) = ‖(n:ℚ_[p.val])‖ := by
  simpa using v_rat_fin e n

lemma v_int_unit (n : ℤ) : (fin e).v (n:ℂ) = 1 ↔ ¬(p.val:ℤ) ∣ n := by
  open scoped OAI.NumberTheory.RankCircuits.Tropic in exact (Classical.byContradiction fun h ↦ let _d0 := Tropic.Basis.mk 9 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h ↦ Tropic.Op.sub Mist.kit (Real.log ((fin e).v ↑n)) (Real.log (Tropic.Step.one Mist.kit))) fun h ↦ Real.log (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 2 (fun h ↦ Real.log ((fin e).v ↑n)) fun h ↦ Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log ((fin e).v ↑n)))); have _d1 := Tropic.Lin.finish Mist.kit _d0 true; have _d2 := Tropic.spot_intro Mist.kit _d0; have _d3 := _d2 0 (Tropic.Op.sub Mist.kit (Real.log ((fin e).v ↑n)) (Real.log (Tropic.Step.one Mist.kit))) 9 (Eq.refl (Tropic.Op.sub Mist.kit (Real.log ((fin e).v ↑n)) (Real.log (Tropic.Step.one Mist.kit)))) (Eq.refl 9); have _d4 := Tropic.Lin.plus Mist.kit _d0 true; have _d5 := Tropic.Lin.ofZero Mist.kit _d0 true; have _d6 := Tropic.Lin.rzPlus Mist.kit _d0; have _d7 := Tropic.Lin.radd Mist.kit _d0; have _d8 := _d2 1 (Real.log (Tropic.Step.one Mist.kit)) 9 (Eq.refl (Real.log (Tropic.Step.one Mist.kit))) (Eq.refl 9); have _d9 := _d2 2 (Real.log ((fin e).v ↑n)) 9 (Eq.refl (Real.log ((fin e).v ↑n))) (Eq.refl 9); have _d10 := _d7 (Tropic.Op.sub Mist.kit (Real.log ((fin e).v ↑n)) (Real.log (Tropic.Step.one Mist.kit))) (Tropic.Pack.spot (Nat.pow 9 0)) _d3 (Real.log (Tropic.Step.one Mist.kit)) (Tropic.Pack.spot (Nat.pow 9 1)) _d8 (Real.log ((fin e).v ↑n)) (Tropic.Pack.spot (Nat.pow 9 2)) _d9 (Tropic.Op.subRow Mist.kit (Real.log ((fin e).v ↑n)) (Real.log (Tropic.Step.one Mist.kit))); have _d11 := _d2 3 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log ((fin e).v ↑n))) 9 (Eq.refl (Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log ((fin e).v ↑n)))) (Eq.refl 9); have _d12 := _d7 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log ((fin e).v ↑n))) (Tropic.Pack.spot (Nat.pow 9 3)) _d11 (Real.log ((fin e).v ↑n)) (Tropic.Pack.spot (Nat.pow 9 2)) _d9 (Real.log (Tropic.Step.one Mist.kit)) (Tropic.Pack.spot (Nat.pow 9 1)) _d8 (Tropic.Op.subRow Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log ((fin e).v ↑n))); have _d13 := Tropic.Lin.ofGood Mist.kit _d0 true; have _d14 := Tropic.checked Mist.kit _d0; have _d15 := Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) ((fin e).v ↑n); have _d16 := @Iff.mpr ((fin e).v ↑n < 1); have _d17 := Tropic.Op.ltNot Mist.kit ((fin e).v ↑n) (Tropic.Step.one Mist.kit); have _d18 := @Iff.mp ((fin e).v ↑n < 1); have _d19 := Tropic.Lin.rzNeg Mist.kit _d0; have _d20 := Tropic.Op.eqSub Mist.kit ((fin e).v ↑n) (Tropic.Step.one Mist.kit); have _d21 := Iff.refl ¬↑↑p ∣ n; have _d22 := _d15.mp ((fun h ↦ Classical.byContradiction fun h_1 ↦ h (_d16 _d17 h_1)) ((fun h h_1 h_2 ↦ h_1 (_d18 h h_2)) (have this := Eq.mpr (id (congrArg (fun _a ↦ _a < 1 ↔ ↑↑p ∣ n) (v_int_fin e n))) (Eq.mpr (id (congrArg (fun _a ↦ _a ↔ ↑↑p ∣ n) (propext Padic.norm_intCast_lt_one_iff))) Iff.rfl); this) fun h_1 ↦ (fun h_2 ↦ (fun h h_3 ↦ _d1 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log ((fin e).v ↑n))) true (Tropic.Pack.spot (Nat.pow 9 3)) _d11 (((((Tropic.Pack.spot (Nat.pow 9 0)).plus (Tropic.Pack.spot (Nat.pow 9 1))).plus (Tropic.Pack.spot (Nat.pow 9 2)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 9 3)).plus (Tropic.Pack.spot (Nat.pow 9 2))).plus (Tropic.Pack.spot (Nat.pow 9 1)).swap).swap).plus (Tropic.Pack.spot (Nat.pow 9 0))) (_d4 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log ((fin e).v ↑n))) ((((Tropic.Pack.spot (Nat.pow 9 0)).plus (Tropic.Pack.spot (Nat.pow 9 1))).plus (Tropic.Pack.spot (Nat.pow 9 2)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 9 3)).plus (Tropic.Pack.spot (Nat.pow 9 2))).plus (Tropic.Pack.spot (Nat.pow 9 1)).swap).swap) (_d5 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log ((fin e).v ↑n))) ((((Tropic.Pack.spot (Nat.pow 9 0)).plus (Tropic.Pack.spot (Nat.pow 9 1))).plus (Tropic.Pack.spot (Nat.pow 9 2)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 9 3)).plus (Tropic.Pack.spot (Nat.pow 9 2))).plus (Tropic.Pack.spot (Nat.pow 9 1)).swap).swap) (_d6 (((Tropic.Pack.spot (Nat.pow 9 0)).plus (Tropic.Pack.spot (Nat.pow 9 1))).plus (Tropic.Pack.spot (Nat.pow 9 2)).swap).swap (_d19 (((Tropic.Pack.spot (Nat.pow 9 0)).plus (Tropic.Pack.spot (Nat.pow 9 1))).plus (Tropic.Pack.spot (Nat.pow 9 2)).swap) _d10) (((Tropic.Pack.spot (Nat.pow 9 3)).plus (Tropic.Pack.spot (Nat.pow 9 2))).plus (Tropic.Pack.spot (Nat.pow 9 1)).swap).swap (_d19 (((Tropic.Pack.spot (Nat.pow 9 3)).plus (Tropic.Pack.spot (Nat.pow 9 2))).plus (Tropic.Pack.spot (Nat.pow 9 1)).swap) _d12))) (Tropic.Pack.spot (Nat.pow 9 0)) (_d13 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log ((fin e).v ↑n))) false (Tropic.Op.sub Mist.kit (Real.log ((fin e).v ↑n)) (Real.log (Tropic.Step.one Mist.kit))) (Tropic.Pack.spot (Nat.pow 9 0)) _d3 h)) 0 (_d14 ((((((Tropic.Pack.spot (Nat.pow 9 0)).plus (Tropic.Pack.spot (Nat.pow 9 1))).plus (Tropic.Pack.spot (Nat.pow 9 2)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 9 3)).plus (Tropic.Pack.spot (Nat.pow 9 2))).plus (Tropic.Pack.spot (Nat.pow 9 1)).swap).swap).plus (Tropic.Pack.spot (Nat.pow 9 0))).plus ((Tropic.Pack.spot (Nat.pow 9 3)).swap.times 1).swap) 9 (Eq.refl 9) (Eq.refl true)) h_3) (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log ((fin e).v ↑n)) (Real.log (Tropic.Step.one Mist.kit))) false (Mist.Rule.bridge_eq ((fin e).v ↑n) (Tropic.Step.one Mist.kit) (_d20.mp ((fun h h_3 ↦ Classical.byContradiction fun h_4 ↦ h_3 (Tropic.Op.iffNeg ((fin e).v ↑n = 1) (¬↑↑p ∣ n) h_4 h)) ((fun h h_3 ↦ _d21.mp h_3 h) h_2) h)))) (Mist.Rule.bridge_s (Tropic.Step.one Mist.kit) ((fin e).v ↑n) false ((fun h h_3 ↦ h (_d15.mpr h_3)) (_d18 _d17 (_d16 (have this := Eq.mpr (id (congrArg (fun _a ↦ _a < 1 ↔ ↑↑p ∣ n) (v_int_fin e n))) (Eq.mpr (id (congrArg (fun _a ↦ _a ↔ ↑↑p ∣ n) (propext Padic.norm_intCast_lt_one_iff))) Iff.rfl); this) h_2))) (Mist.Rule.bridge_np ((fin e).v ↑n) (Tropic.Step.one Mist.kit) false (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit ((fin e).v ↑n) (Tropic.Step.one Mist.kit)) false (_d20.mp ((fun h h_3 ↦ Classical.byContradiction fun h_4 ↦ h_3 (Tropic.Op.iffNeg ((fin e).v ↑n = 1) (¬↑↑p ∣ n) h_4 h)) ((fun h h_3 ↦ _d21.mp h_3 h) h_2) h))) (Tropic.Step.pos_one Mist.kit)))) h_1)); (fun h h_1 ↦ _d1 (Tropic.Op.sub Mist.kit (Real.log ((fin e).v ↑n)) (Real.log (Tropic.Step.one Mist.kit))) false (Tropic.Pack.spot (Nat.pow 9 0)) _d3 (((((Tropic.Pack.spot (Nat.pow 9 0)).plus (Tropic.Pack.spot (Nat.pow 9 1))).plus (Tropic.Pack.spot (Nat.pow 9 2)).swap).plus (((Tropic.Pack.spot (Nat.pow 9 3)).plus (Tropic.Pack.spot (Nat.pow 9 2))).plus (Tropic.Pack.spot (Nat.pow 9 1)).swap)).plus (Tropic.Pack.spot (Nat.pow 9 3)).swap) (_d4 (Tropic.Op.sub Mist.kit (Real.log ((fin e).v ↑n)) (Real.log (Tropic.Step.one Mist.kit))) ((((Tropic.Pack.spot (Nat.pow 9 0)).plus (Tropic.Pack.spot (Nat.pow 9 1))).plus (Tropic.Pack.spot (Nat.pow 9 2)).swap).plus (((Tropic.Pack.spot (Nat.pow 9 3)).plus (Tropic.Pack.spot (Nat.pow 9 2))).plus (Tropic.Pack.spot (Nat.pow 9 1)).swap)) (_d5 (Tropic.Op.sub Mist.kit (Real.log ((fin e).v ↑n)) (Real.log (Tropic.Step.one Mist.kit))) ((((Tropic.Pack.spot (Nat.pow 9 0)).plus (Tropic.Pack.spot (Nat.pow 9 1))).plus (Tropic.Pack.spot (Nat.pow 9 2)).swap).plus (((Tropic.Pack.spot (Nat.pow 9 3)).plus (Tropic.Pack.spot (Nat.pow 9 2))).plus (Tropic.Pack.spot (Nat.pow 9 1)).swap)) (_d6 (((Tropic.Pack.spot (Nat.pow 9 0)).plus (Tropic.Pack.spot (Nat.pow 9 1))).plus (Tropic.Pack.spot (Nat.pow 9 2)).swap) _d10 (((Tropic.Pack.spot (Nat.pow 9 3)).plus (Tropic.Pack.spot (Nat.pow 9 2))).plus (Tropic.Pack.spot (Nat.pow 9 1)).swap) _d12)) (Tropic.Pack.spot (Nat.pow 9 3)).swap (_d13 (Tropic.Op.sub Mist.kit (Real.log ((fin e).v ↑n)) (Real.log (Tropic.Step.one Mist.kit))) true (Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log ((fin e).v ↑n))) (Tropic.Pack.spot (Nat.pow 9 3)) _d11 h)) 0 (_d14 ((((((Tropic.Pack.spot (Nat.pow 9 0)).plus (Tropic.Pack.spot (Nat.pow 9 1))).plus (Tropic.Pack.spot (Nat.pow 9 2)).swap).plus (((Tropic.Pack.spot (Nat.pow 9 3)).plus (Tropic.Pack.spot (Nat.pow 9 2))).plus (Tropic.Pack.spot (Nat.pow 9 1)).swap)).plus (Tropic.Pack.spot (Nat.pow 9 3)).swap).plus ((Tropic.Pack.spot (Nat.pow 9 0)).times 1).swap) 9 (Eq.refl 9) (Eq.refl true)) h_1) (Mist.Rule.bridge_lr (Tropic.Step.one Mist.kit) ((fin e).v ↑n) false _d22 (Tropic.Step.pos_one Mist.kit)) (Mist.Rule.bridge_sr ((fin e).v ↑n) (Tropic.Step.one Mist.kit) false ((fun h h_1 h_2 ↦ h_1 (Tropic.Step.sign_zero Mist.kit (Tropic.Op.sub Mist.kit ((fin e).v ↑n) (Tropic.Step.one Mist.kit)) h_2 h)) ((Tropic.Op.leSub Mist.kit ((fin e).v ↑n) (Tropic.Step.one Mist.kit)).mp (Mist.Ultra.int (fin e).v n)) ((fun h h_1 ↦ h (_d20.mpr h_1)) ((fun h h_1 h_2 ↦ h_1 (Tropic.Op.iffPos ((fin e).v ↑n = 1) (¬↑↑p ∣ n) h_2 h)) (_d21.mpr fun h_1 ↦ (fun h_2 ↦ (fun h h_3 ↦ _d1 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log ((fin e).v ↑n))) true (Tropic.Pack.spot (Nat.pow 9 3)) _d11 (((((Tropic.Pack.spot (Nat.pow 9 0)).plus (Tropic.Pack.spot (Nat.pow 9 1))).plus (Tropic.Pack.spot (Nat.pow 9 2)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 9 3)).plus (Tropic.Pack.spot (Nat.pow 9 2))).plus (Tropic.Pack.spot (Nat.pow 9 1)).swap).swap).plus (Tropic.Pack.spot (Nat.pow 9 0))) (_d4 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log ((fin e).v ↑n))) ((((Tropic.Pack.spot (Nat.pow 9 0)).plus (Tropic.Pack.spot (Nat.pow 9 1))).plus (Tropic.Pack.spot (Nat.pow 9 2)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 9 3)).plus (Tropic.Pack.spot (Nat.pow 9 2))).plus (Tropic.Pack.spot (Nat.pow 9 1)).swap).swap) (_d5 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log ((fin e).v ↑n))) ((((Tropic.Pack.spot (Nat.pow 9 0)).plus (Tropic.Pack.spot (Nat.pow 9 1))).plus (Tropic.Pack.spot (Nat.pow 9 2)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 9 3)).plus (Tropic.Pack.spot (Nat.pow 9 2))).plus (Tropic.Pack.spot (Nat.pow 9 1)).swap).swap) (_d6 (((Tropic.Pack.spot (Nat.pow 9 0)).plus (Tropic.Pack.spot (Nat.pow 9 1))).plus (Tropic.Pack.spot (Nat.pow 9 2)).swap).swap (_d19 (((Tropic.Pack.spot (Nat.pow 9 0)).plus (Tropic.Pack.spot (Nat.pow 9 1))).plus (Tropic.Pack.spot (Nat.pow 9 2)).swap) _d10) (((Tropic.Pack.spot (Nat.pow 9 3)).plus (Tropic.Pack.spot (Nat.pow 9 2))).plus (Tropic.Pack.spot (Nat.pow 9 1)).swap).swap (_d19 (((Tropic.Pack.spot (Nat.pow 9 3)).plus (Tropic.Pack.spot (Nat.pow 9 2))).plus (Tropic.Pack.spot (Nat.pow 9 1)).swap) _d12))) (Tropic.Pack.spot (Nat.pow 9 0)) (_d13 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log ((fin e).v ↑n))) false (Tropic.Op.sub Mist.kit (Real.log ((fin e).v ↑n)) (Real.log (Tropic.Step.one Mist.kit))) (Tropic.Pack.spot (Nat.pow 9 0)) _d3 h)) 0 (_d14 ((((((Tropic.Pack.spot (Nat.pow 9 0)).plus (Tropic.Pack.spot (Nat.pow 9 1))).plus (Tropic.Pack.spot (Nat.pow 9 2)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 9 3)).plus (Tropic.Pack.spot (Nat.pow 9 2))).plus (Tropic.Pack.spot (Nat.pow 9 1)).swap).swap).plus (Tropic.Pack.spot (Nat.pow 9 0))).plus ((Tropic.Pack.spot (Nat.pow 9 3)).swap.times 1).swap) 9 (Eq.refl 9) (Eq.refl true)) h_3) (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log ((fin e).v ↑n)) (Real.log (Tropic.Step.one Mist.kit))) false (Mist.Rule.bridge_eq ((fin e).v ↑n) (Tropic.Step.one Mist.kit) (_d20.mp ((fun h h_3 ↦ Classical.byContradiction fun h_4 ↦ h_3 (Tropic.Op.iffNeg ((fin e).v ↑n = 1) (¬↑↑p ∣ n) h_4 h)) ((fun h h_3 ↦ _d21.mp h_3 h) h_2) h)))) (Mist.Rule.bridge_s (Tropic.Step.one Mist.kit) ((fin e).v ↑n) false ((fun h h_3 ↦ h (_d15.mpr h_3)) (_d18 _d17 (_d16 (have this := Eq.mpr (id (congrArg (fun _a ↦ _a < 1 ↔ ↑↑p ∣ n) (v_int_fin e n))) (Eq.mpr (id (congrArg (fun _a ↦ _a ↔ ↑↑p ∣ n) (propext Padic.norm_intCast_lt_one_iff))) Iff.rfl); this) h_2))) (Mist.Rule.bridge_np ((fin e).v ↑n) (Tropic.Step.one Mist.kit) false (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit ((fin e).v ↑n) (Tropic.Step.one Mist.kit)) false (_d20.mp ((fun h h_3 ↦ Classical.byContradiction fun h_4 ↦ h_3 (Tropic.Op.iffNeg ((fin e).v ↑n = 1) (¬↑↑p ∣ n) h_4 h)) ((fun h h_3 ↦ _d21.mp h_3 h) h_2) h))) (Tropic.Step.pos_one Mist.kit)))) h_1) h))) ((fun h h_1 h_2 ↦ h_1 (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) ((fin e).v ↑n) true h h_2)) _d22 (Tropic.Step.pos_one Mist.kit))))

lemma v_nat_unit (n : ℕ) : (fin e).v (n:ℂ) = 1 ↔ ¬p.val ∣ n := by exact_mod_cast v_int_unit e n

lemma v_p : (fin e).v (p.val:ℂ) = (p.val:ℝ)⁻¹ := by
  rw [v_nat_fin,Padic.norm_p]

lemma v_int_both (n : ℤ) (h : n ≠ 0) :
    1 ≤ |(n:ℝ)| ∧ |(n:ℝ)|⁻¹ ≤ w.v (n:ℂ) ∧ w.v (n:ℂ) ≤ |(n:ℝ)| := by
  have one : 1 ≤ |(n:ℝ)| := by exact_mod_cast show (1:ℤ) ≤ |n| by have := abs_pos.mpr h; omega
  cases w with
  | inf => focus (rename_i _ri0; open scoped OAI.NumberTheory.RankCircuits.Tropic in exact (Classical.byContradiction fun h ↦ let _d0 := Tropic.Basis.mk 21 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h ↦ Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log (Tropic.Op.sup Mist.kit (↑n) (Tropic.Op.neg Mist.kit ↑n)))) fun h ↦ Real.log (Tropic.Op.sup Mist.kit (↑n) (Tropic.Op.neg Mist.kit ↑n))) (Tropic.fork Mist.kit 2 (fun h ↦ Real.log (Tropic.Step.one Mist.kit)) fun h ↦ Real.log (Tropic.Op.inv Mist.kit (Tropic.Op.sup Mist.kit (↑n) (Tropic.Op.neg Mist.kit ↑n))))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h ↦ Tropic.Step.zero Mist.kit) fun h ↦ Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.inv Mist.kit (Tropic.Op.sup Mist.kit (↑n) (Tropic.Op.neg Mist.kit ↑n)))) (Real.log ((inf _ri0).v ↑n))) (Tropic.fork Mist.kit 6 (fun h ↦ Real.log ((inf _ri0).v ↑n)) fun h ↦ Tropic.Op.sub Mist.kit (Real.log ((inf _ri0).v ↑n)) (Real.log (Tropic.Op.sup Mist.kit (↑n) (Tropic.Op.neg Mist.kit ↑n)))))); have _d1 := Tropic.Lin.finish Mist.kit _d0 true; have _d2 := Tropic.spot_intro Mist.kit _d0; have _d3 := _d2 5 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.inv Mist.kit (Tropic.Op.sup Mist.kit (↑n) (Tropic.Op.neg Mist.kit ↑n)))) (Real.log ((inf _ri0).v ↑n))) 21 (Eq.refl (Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.inv Mist.kit (Tropic.Op.sup Mist.kit (↑n) (Tropic.Op.neg Mist.kit ↑n)))) (Real.log ((inf _ri0).v ↑n)))) (Eq.refl 21); have _d4 := Tropic.Lin.plus Mist.kit _d0 true (Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.inv Mist.kit (Tropic.Op.sup Mist.kit (↑n) (Tropic.Op.neg Mist.kit ↑n)))) (Real.log ((inf _ri0).v ↑n))); have _d5 := Tropic.Lin.ofZero Mist.kit _d0 true; have _d6 := Tropic.Lin.rzPlus Mist.kit _d0; have _d7 := Tropic.Lin.radd Mist.kit _d0; have _d8 := _d2 0 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log (Tropic.Op.sup Mist.kit (↑n) (Tropic.Op.neg Mist.kit ↑n)))) 21 (Eq.refl (Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log (Tropic.Op.sup Mist.kit (↑n) (Tropic.Op.neg Mist.kit ↑n))))) (Eq.refl 21); have _d9 := _d2 1 (Real.log (Tropic.Op.sup Mist.kit (↑n) (Tropic.Op.neg Mist.kit ↑n))) 21 (Eq.refl (Real.log (Tropic.Op.sup Mist.kit (↑n) (Tropic.Op.neg Mist.kit ↑n)))) (Eq.refl 21); have _d10 := _d2 2 (Real.log (Tropic.Step.one Mist.kit)) 21 (Eq.refl (Real.log (Tropic.Step.one Mist.kit))) (Eq.refl 21); have _d11 := Tropic.Lin.rzNeg Mist.kit _d0; have _d12 := _d2 3 (Real.log (Tropic.Op.inv Mist.kit (Tropic.Op.sup Mist.kit (↑n) (Tropic.Op.neg Mist.kit ↑n)))) 21 (Eq.refl (Real.log (Tropic.Op.inv Mist.kit (Tropic.Op.sup Mist.kit (↑n) (Tropic.Op.neg Mist.kit ↑n))))) (Eq.refl 21); have _d13 := _d2 4 (Tropic.Step.zero Mist.kit) 21 (Eq.refl (Tropic.Step.zero Mist.kit)) (Eq.refl 21); have _d14 := _d2 6 (Real.log ((inf _ri0).v ↑n)) 21 (Eq.refl (Real.log ((inf _ri0).v ↑n))) (Eq.refl 21); have _d15 := Tropic.Lin.req Mist.kit _d0 (Real.log ((inf _ri0).v ↑n)) (Tropic.Pack.spot (Nat.pow 21 6)) _d14 (Real.log (Tropic.Op.sup Mist.kit (↑n) (Tropic.Op.neg Mist.kit ↑n))) (Tropic.Pack.spot (Nat.pow 21 1)) _d9 (Mist.Rule.eq_log ((inf _ri0).v ↑n) (Tropic.Op.sup Mist.kit (↑n) (Tropic.Op.neg Mist.kit ↑n)) (inf_int _ri0 n)); have _d16 := Tropic.Lin.ofGood Mist.kit _d0 true (Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.inv Mist.kit (Tropic.Op.sup Mist.kit (↑n) (Tropic.Op.neg Mist.kit ↑n)))) (Real.log ((inf _ri0).v ↑n))); have _d17 := _d16 true; have _d18 := Tropic.Lin.times Mist.kit _d0 true (Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.inv Mist.kit (Tropic.Op.sup Mist.kit (↑n) (Tropic.Op.neg Mist.kit ↑n)))) (Real.log ((inf _ri0).v ↑n))); have _d19 := Tropic.checked Mist.kit _d0; have _d20 := (Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) (Tropic.Op.sup Mist.kit (↑n) (Tropic.Op.neg Mist.kit ↑n))).mp one; have _d21 := (fun h h_1 h_2 ↦ h_1 (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) (Tropic.Op.sup Mist.kit (↑n) (Tropic.Op.neg Mist.kit ↑n)) true h h_2)) _d20 (Tropic.Step.pos_one Mist.kit); have _d22 := _d2 7 (Tropic.Op.sub Mist.kit (Real.log ((inf _ri0).v ↑n)) (Real.log (Tropic.Op.sup Mist.kit (↑n) (Tropic.Op.neg Mist.kit ↑n)))) 21 (Eq.refl (Tropic.Op.sub Mist.kit (Real.log ((inf _ri0).v ↑n)) (Real.log (Tropic.Op.sup Mist.kit (↑n) (Tropic.Op.neg Mist.kit ↑n))))) (Eq.refl 21); (fun h h_1 h_2 h_3 ↦ _d1 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.inv Mist.kit (Tropic.Op.sup Mist.kit (↑n) (Tropic.Op.neg Mist.kit ↑n)))) (Real.log ((inf _ri0).v ↑n))) true (Tropic.Pack.spot (Nat.pow 21 5)) _d3 ((((((((Tropic.Pack.spot (Nat.pow 21 0)).plus (Tropic.Pack.spot (Nat.pow 21 1))).plus (Tropic.Pack.spot (Nat.pow 21 2)).swap).times 2).plus (((Tropic.Pack.spot (Nat.pow 21 3)).plus (Tropic.Pack.spot (Nat.pow 21 1))).plus (Tropic.Pack.spot (Nat.pow 21 4)).swap).swap).plus ((((Tropic.Pack.spot (Nat.pow 21 5)).plus (Tropic.Pack.spot (Nat.pow 21 6))).plus (Tropic.Pack.spot (Nat.pow 21 3)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 21 6)).plus (Tropic.Pack.spot (Nat.pow 21 1)).swap))).plus (Tropic.Pack.spot (Nat.pow 21 4)).swap).plus (((Tropic.Pack.spot (Nat.pow 21 2)).times 2).plus ((Tropic.Pack.spot (Nat.pow 21 0)).swap.times 2))) (_d4 (((((((Tropic.Pack.spot (Nat.pow 21 0)).plus (Tropic.Pack.spot (Nat.pow 21 1))).plus (Tropic.Pack.spot (Nat.pow 21 2)).swap).times 2).plus (((Tropic.Pack.spot (Nat.pow 21 3)).plus (Tropic.Pack.spot (Nat.pow 21 1))).plus (Tropic.Pack.spot (Nat.pow 21 4)).swap).swap).plus ((((Tropic.Pack.spot (Nat.pow 21 5)).plus (Tropic.Pack.spot (Nat.pow 21 6))).plus (Tropic.Pack.spot (Nat.pow 21 3)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 21 6)).plus (Tropic.Pack.spot (Nat.pow 21 1)).swap))).plus (Tropic.Pack.spot (Nat.pow 21 4)).swap) (_d4 ((((((Tropic.Pack.spot (Nat.pow 21 0)).plus (Tropic.Pack.spot (Nat.pow 21 1))).plus (Tropic.Pack.spot (Nat.pow 21 2)).swap).times 2).plus (((Tropic.Pack.spot (Nat.pow 21 3)).plus (Tropic.Pack.spot (Nat.pow 21 1))).plus (Tropic.Pack.spot (Nat.pow 21 4)).swap).swap).plus ((((Tropic.Pack.spot (Nat.pow 21 5)).plus (Tropic.Pack.spot (Nat.pow 21 6))).plus (Tropic.Pack.spot (Nat.pow 21 3)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 21 6)).plus (Tropic.Pack.spot (Nat.pow 21 1)).swap))) (_d5 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.inv Mist.kit (Tropic.Op.sup Mist.kit (↑n) (Tropic.Op.neg Mist.kit ↑n)))) (Real.log ((inf _ri0).v ↑n))) ((((((Tropic.Pack.spot (Nat.pow 21 0)).plus (Tropic.Pack.spot (Nat.pow 21 1))).plus (Tropic.Pack.spot (Nat.pow 21 2)).swap).times 2).plus (((Tropic.Pack.spot (Nat.pow 21 3)).plus (Tropic.Pack.spot (Nat.pow 21 1))).plus (Tropic.Pack.spot (Nat.pow 21 4)).swap).swap).plus ((((Tropic.Pack.spot (Nat.pow 21 5)).plus (Tropic.Pack.spot (Nat.pow 21 6))).plus (Tropic.Pack.spot (Nat.pow 21 3)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 21 6)).plus (Tropic.Pack.spot (Nat.pow 21 1)).swap))) (_d6 (((((Tropic.Pack.spot (Nat.pow 21 0)).plus (Tropic.Pack.spot (Nat.pow 21 1))).plus (Tropic.Pack.spot (Nat.pow 21 2)).swap).times 2).plus (((Tropic.Pack.spot (Nat.pow 21 3)).plus (Tropic.Pack.spot (Nat.pow 21 1))).plus (Tropic.Pack.spot (Nat.pow 21 4)).swap).swap) (_d6 ((((Tropic.Pack.spot (Nat.pow 21 0)).plus (Tropic.Pack.spot (Nat.pow 21 1))).plus (Tropic.Pack.spot (Nat.pow 21 2)).swap).times 2) (Tropic.Lin.rzTimes Mist.kit _d0 (((Tropic.Pack.spot (Nat.pow 21 0)).plus (Tropic.Pack.spot (Nat.pow 21 1))).plus (Tropic.Pack.spot (Nat.pow 21 2)).swap) (_d7 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log (Tropic.Op.sup Mist.kit (↑n) (Tropic.Op.neg Mist.kit ↑n)))) (Tropic.Pack.spot (Nat.pow 21 0)) _d8 (Real.log (Tropic.Op.sup Mist.kit (↑n) (Tropic.Op.neg Mist.kit ↑n))) (Tropic.Pack.spot (Nat.pow 21 1)) _d9 (Real.log (Tropic.Step.one Mist.kit)) (Tropic.Pack.spot (Nat.pow 21 2)) _d10 (Tropic.Op.subRow Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log (Tropic.Op.sup Mist.kit (↑n) (Tropic.Op.neg Mist.kit ↑n))))) 2) (((Tropic.Pack.spot (Nat.pow 21 3)).plus (Tropic.Pack.spot (Nat.pow 21 1))).plus (Tropic.Pack.spot (Nat.pow 21 4)).swap).swap (_d11 (((Tropic.Pack.spot (Nat.pow 21 3)).plus (Tropic.Pack.spot (Nat.pow 21 1))).plus (Tropic.Pack.spot (Nat.pow 21 4)).swap) (_d7 (Real.log (Tropic.Op.inv Mist.kit (Tropic.Op.sup Mist.kit (↑n) (Tropic.Op.neg Mist.kit ↑n)))) (Tropic.Pack.spot (Nat.pow 21 3)) _d12 (Real.log (Tropic.Op.sup Mist.kit (↑n) (Tropic.Op.neg Mist.kit ↑n))) (Tropic.Pack.spot (Nat.pow 21 1)) _d9 (Tropic.Step.zero Mist.kit) (Tropic.Pack.spot (Nat.pow 21 4)) _d13 (Mist.Rule.log_inv (Tropic.Op.sup Mist.kit (↑n) (Tropic.Op.neg Mist.kit ↑n)))))) ((((Tropic.Pack.spot (Nat.pow 21 5)).plus (Tropic.Pack.spot (Nat.pow 21 6))).plus (Tropic.Pack.spot (Nat.pow 21 3)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 21 6)).plus (Tropic.Pack.spot (Nat.pow 21 1)).swap)) (_d6 (((Tropic.Pack.spot (Nat.pow 21 5)).plus (Tropic.Pack.spot (Nat.pow 21 6))).plus (Tropic.Pack.spot (Nat.pow 21 3)).swap).swap (_d11 (((Tropic.Pack.spot (Nat.pow 21 5)).plus (Tropic.Pack.spot (Nat.pow 21 6))).plus (Tropic.Pack.spot (Nat.pow 21 3)).swap) (_d7 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.inv Mist.kit (Tropic.Op.sup Mist.kit (↑n) (Tropic.Op.neg Mist.kit ↑n)))) (Real.log ((inf _ri0).v ↑n))) (Tropic.Pack.spot (Nat.pow 21 5)) _d3 (Real.log ((inf _ri0).v ↑n)) (Tropic.Pack.spot (Nat.pow 21 6)) _d14 (Real.log (Tropic.Op.inv Mist.kit (Tropic.Op.sup Mist.kit (↑n) (Tropic.Op.neg Mist.kit ↑n)))) (Tropic.Pack.spot (Nat.pow 21 3)) _d12 (Tropic.Op.subRow Mist.kit (Real.log (Tropic.Op.inv Mist.kit (Tropic.Op.sup Mist.kit (↑n) (Tropic.Op.neg Mist.kit ↑n)))) (Real.log ((inf _ri0).v ↑n))))) ((Tropic.Pack.spot (Nat.pow 21 6)).plus (Tropic.Pack.spot (Nat.pow 21 1)).swap) _d15))) (Tropic.Pack.spot (Nat.pow 21 4)).swap (_d17 (Tropic.Step.zero Mist.kit) (Tropic.Pack.spot (Nat.pow 21 4)) _d13 h)) (((Tropic.Pack.spot (Nat.pow 21 2)).times 2).plus ((Tropic.Pack.spot (Nat.pow 21 0)).swap.times 2)) (_d4 ((Tropic.Pack.spot (Nat.pow 21 2)).times 2) (_d18 (Tropic.Pack.spot (Nat.pow 21 2)) (_d16 false (Real.log (Tropic.Step.one Mist.kit)) (Tropic.Pack.spot (Nat.pow 21 2)) _d10 h_1) 2) ((Tropic.Pack.spot (Nat.pow 21 0)).swap.times 2) (_d18 (Tropic.Pack.spot (Nat.pow 21 0)).swap (_d17 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log (Tropic.Op.sup Mist.kit (↑n) (Tropic.Op.neg Mist.kit ↑n)))) (Tropic.Pack.spot (Nat.pow 21 0)) _d8 h_2) 2))) 0 (_d19 (((((((((Tropic.Pack.spot (Nat.pow 21 0)).plus (Tropic.Pack.spot (Nat.pow 21 1))).plus (Tropic.Pack.spot (Nat.pow 21 2)).swap).times 2).plus (((Tropic.Pack.spot (Nat.pow 21 3)).plus (Tropic.Pack.spot (Nat.pow 21 1))).plus (Tropic.Pack.spot (Nat.pow 21 4)).swap).swap).plus ((((Tropic.Pack.spot (Nat.pow 21 5)).plus (Tropic.Pack.spot (Nat.pow 21 6))).plus (Tropic.Pack.spot (Nat.pow 21 3)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 21 6)).plus (Tropic.Pack.spot (Nat.pow 21 1)).swap))).plus (Tropic.Pack.spot (Nat.pow 21 4)).swap).plus (((Tropic.Pack.spot (Nat.pow 21 2)).times 2).plus ((Tropic.Pack.spot (Nat.pow 21 0)).swap.times 2))).plus ((Tropic.Pack.spot (Nat.pow 21 5)).swap.times 1).swap) 21 (Eq.refl 21) (Eq.refl true)) h_3) (Tropic.Step.of_zero Mist.kit (Tropic.Step.zero Mist.kit) true (Eq.refl (Tropic.Step.zero Mist.kit))) (Tropic.Step.of_zero Mist.kit (Real.log (Tropic.Step.one Mist.kit)) false Real.log_one) (Mist.Rule.bridge_lr (Tropic.Step.one Mist.kit) (Tropic.Op.sup Mist.kit (↑n) (Tropic.Op.neg Mist.kit ↑n)) false _d20 (Tropic.Step.pos_one Mist.kit)) (Mist.Rule.bridge_s (Tropic.Op.inv Mist.kit (Tropic.Op.sup Mist.kit (↑n) (Tropic.Op.neg Mist.kit ↑n))) ((inf _ri0).v ↑n) false ((fun h h_1 ↦ h ((Tropic.Op.leSub Mist.kit (Tropic.Op.inv Mist.kit (Tropic.Op.sup Mist.kit (↑n) (Tropic.Op.neg Mist.kit ↑n))) ((inf _ri0).v ↑n)).mpr h_1)) ((fun h h_1 h_2 ↦ h_1 (And.intro h_2 h)) ((Tropic.Op.leSub Mist.kit ((inf _ri0).v ↑n) (Tropic.Op.sup Mist.kit (↑n) (Tropic.Op.neg Mist.kit ↑n))).mpr ((fun h h_1 ↦ Classical.byContradiction fun h_2 ↦ Mist.Rule.bridge_s ((inf _ri0).v ↑n) (Tropic.Op.sup Mist.kit (↑n) (Tropic.Op.neg Mist.kit ↑n)) false h_2 h h_1) _d21 (Classical.byContradiction fun h ↦ (fun h ↦ (fun h ↦ _d1 (Tropic.Op.sub Mist.kit (Real.log ((inf _ri0).v ↑n)) (Real.log (Tropic.Op.sup Mist.kit (↑n) (Tropic.Op.neg Mist.kit ↑n)))) true (Tropic.Pack.spot (Nat.pow 21 7)) _d22 ((((Tropic.Pack.spot (Nat.pow 21 7)).plus (Tropic.Pack.spot (Nat.pow 21 1))).plus (Tropic.Pack.spot (Nat.pow 21 6)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 21 6)).plus (Tropic.Pack.spot (Nat.pow 21 1)).swap).swap) (_d5 (Tropic.Op.sub Mist.kit (Real.log ((inf _ri0).v ↑n)) (Real.log (Tropic.Op.sup Mist.kit (↑n) (Tropic.Op.neg Mist.kit ↑n)))) ((((Tropic.Pack.spot (Nat.pow 21 7)).plus (Tropic.Pack.spot (Nat.pow 21 1))).plus (Tropic.Pack.spot (Nat.pow 21 6)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 21 6)).plus (Tropic.Pack.spot (Nat.pow 21 1)).swap).swap) (_d6 (((Tropic.Pack.spot (Nat.pow 21 7)).plus (Tropic.Pack.spot (Nat.pow 21 1))).plus (Tropic.Pack.spot (Nat.pow 21 6)).swap).swap (_d11 (((Tropic.Pack.spot (Nat.pow 21 7)).plus (Tropic.Pack.spot (Nat.pow 21 1))).plus (Tropic.Pack.spot (Nat.pow 21 6)).swap) (_d7 (Tropic.Op.sub Mist.kit (Real.log ((inf _ri0).v ↑n)) (Real.log (Tropic.Op.sup Mist.kit (↑n) (Tropic.Op.neg Mist.kit ↑n)))) (Tropic.Pack.spot (Nat.pow 21 7)) _d22 (Real.log (Tropic.Op.sup Mist.kit (↑n) (Tropic.Op.neg Mist.kit ↑n))) (Tropic.Pack.spot (Nat.pow 21 1)) _d9 (Real.log ((inf _ri0).v ↑n)) (Tropic.Pack.spot (Nat.pow 21 6)) _d14 (Tropic.Op.subRow Mist.kit (Real.log ((inf _ri0).v ↑n)) (Real.log (Tropic.Op.sup Mist.kit (↑n) (Tropic.Op.neg Mist.kit ↑n)))))) ((Tropic.Pack.spot (Nat.pow 21 6)).plus (Tropic.Pack.spot (Nat.pow 21 1)).swap).swap (_d11 ((Tropic.Pack.spot (Nat.pow 21 6)).plus (Tropic.Pack.spot (Nat.pow 21 1)).swap) _d15))) 0 (_d19 (((((Tropic.Pack.spot (Nat.pow 21 7)).plus (Tropic.Pack.spot (Nat.pow 21 1))).plus (Tropic.Pack.spot (Nat.pow 21 6)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 21 6)).plus (Tropic.Pack.spot (Nat.pow 21 1)).swap).swap).plus ((Tropic.Pack.spot (Nat.pow 21 7)).swap.times 1).swap) 21 (Eq.refl 21) (Eq.refl true)) h) h) h))) ((fun h h_1 h_2 ↦ h_1 (And.intro h h_2)) one h))) ((fun h h_1 ↦ h ((Mist.Rule.eq_sign ((inf _ri0).v ↑n) (Tropic.Op.sup Mist.kit (↑n) (Tropic.Op.neg Mist.kit ↑n)) true (inf_int _ri0 n)).mp h_1)) _d21))))
  | @fin p e =>
    refine ⟨one,?_,(Mist.Ultra.int _ n).trans one⟩
    let k := padicValInt p.val n
    rw [v_int_fin,Padic.norm_eq_zpow_neg_valuation (Int.cast_ne_zero.mpr h),Padic.valuation_intCast,
      zpow_neg,zpow_natCast]
    have pp : 0 < (p.val:ℝ) := by exact_mod_cast p.prop.pos
    apply inv_anti₀ (pow_pos pp k)
    exact_mod_cast Int.le_of_dvd (abs_pos.mpr h) ((dvd_abs _ _).mpr (show (p.val:ℤ)^k ∣ n from padicValInt_dvd _))

lemma v_nat_both (n : ℕ) (h : n ≠ 0) :
    1 ≤ (n:ℝ) ∧ (n:ℝ)⁻¹ ≤ w.v (n:ℂ) ∧ w.v (n:ℂ) ≤ n := by
  simpa using w.v_int_both n (by exact_mod_cast h)

lemma v_of_pow {z : ℂ} {n : ℕ} (hn : 0 < n) (h : z^n = 1) : w.v z = 1 := by
  apply pow_left_inj₀ (w.v.nonneg z) zero_le_one hn.ne' |>.mp
  rw [← map_pow,h,map_one,one_pow]

@[simp] lemma v_phase (x y) : w.v (phase x y) = 1 := by
  obtain ⟨_,h,d⟩ := phase_tors x y
  exact w.v_of_pow h d

@[simp] lemma v_chi {n} (x y : Grid n) : w.v (Grid.chi n x y) = 1 := by simp [Grid.chi_def]


def loss : World → ℝ → ℝ
  | .inf _, r => r
  | .fin _, _ => 1

@[simp] lemma loss_inf (r) : (inf g).loss r = r := rfl

lemma loss_ultra [Mist.Ultra w.v] (r) : w.loss r = 1 := by
  cases w with
  | inf g => exact (not_ultra g inferInstance).elim
  | fin => rfl

@[simp] lemma loss_fin (r) : (fin e).loss r = 1 := rfl

lemma loss_cases (r) :
    (w.loss r = r ∧ ¬Mist.Ultra w.v) ∨ (w.loss r = 1 ∧ Mist.Ultra w.v) := by
  cases w with
  | inf => exact .inl ⟨rfl, not_ultra _⟩
  | fin => exact .inr ⟨rfl,inferInstance⟩

lemma v_add (x y) : w.v (x+y) ≤ w.loss 2 * max (w.v x) (w.v y) := by
  cases w with
  | inf g => rw [loss_inf]; grind [(inf g).v.add_le x y]
  | fin => rw [loss_fin, one_mul]; exact Mist.Ultra.na x y

lemma v_sub (x y) : w.v (x-y) ≤ w.loss 2 * max (w.v x) (w.v y) := by
  simpa [sub_eq_add_neg] using w.v_add x (-y)

lemma v_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) {r : ℝ}
    (hr : 0 ≤ r) (h : ∀ i ∈ s, w.v (f i) ≤ r) :
    w.v (∑ i ∈ s, f i) ≤ w.loss s.card * r := by
  cases w with
  | inf =>
    simp only [v_inf,map_sum,loss_inf] at *
    exact norm_sum_le_of_le s (n := fun _ ↦ r) h |>.trans (by simp)
  | fin e =>
    simp only [loss_fin,one_mul]
    rcases s.eq_empty_or_nonempty with rfl|sn
    · simpa
    exact (Mist.Ultra.na.apply_sum_le_sup sn).trans (Finset.sup'_le _ _ h)

end OAI.NumberTheory.RankCircuits.EC.World
end
end
end


/- @MOD OAI.NumberTheory.RankCircuits.EC.Residue -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC

open Polynomial IsLocalRing

lemma residue_closed {K : Type*} [Field K] [IsAlgClosed K] (R : ValuationSubring K) :
    IsAlgClosed (ResidueField R) := by
  apply IsAlgClosed.of_exists_root
  intro f mf irr
  have liftsF : f ∈ lifts (residue R) := Polynomial.map_surjective _ residue_surjective f
  obtain ⟨g,e,d,m⟩ := lifts_and_degree_eq_and_monic liftsF mf
  have d0 : g.degree ≠ 0 := by rw [d]; exact irr.degree_pos.ne'
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root (g.map (algebraMap R K)) (by rw [m.degree_map]; exact d0)
  rw [IsRoot,eval_map] at hx
  obtain ⟨y,rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp (show IsIntegral R x from ⟨g,m,hx⟩)
  rw [eval₂_at_apply, map_eq_zero_iff _ (IsFractionRing.injective ..)] at hx
  exact ⟨residue R y,by rw [←e,eval_map,eval₂_at_apply,hx,map_zero]⟩

def residueBall (p : Nat.Primes) : ValuationSubring (Cp p) where
        carrier := {z | ‖z‖ ≤ 1}
        zero_mem' := by simp
        one_mem' := by simp
        neg_mem' := by simp
  /- -/ add_mem' hx hy := (PadicComplex.isNonarchimedean _ _ _).trans (max_le hx hy)
        mul_mem' {x y} hx hy := by
          change ‖x*y‖ ≤ 1
          rw [norm_mul]
          exact OAI.OrderedMultiplication.mul_le_one_of_nonneg_right hx (norm_nonneg _) hy
        mem_or_inv_mem' x := by simp; open scoped OAI.NumberTheory.RankCircuits.Tropic in exact (Classical.byContradiction fun h ↦ let _d0 := Tropic.Basis.mk 15 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h ↦ Tropic.Op.sub Mist.kit (Real.log ‖x‖) (Real.log (Tropic.Step.one Mist.kit))) (Tropic.fork Mist.kit 1 (fun h ↦ Real.log (Tropic.Step.one Mist.kit)) fun h ↦ Real.log ‖x‖)) (Tropic.fork Mist.kit 3 (fun h ↦ Real.log (Tropic.Op.inv Mist.kit ‖x‖)) (Tropic.fork Mist.kit 4 (fun h ↦ Tropic.Step.zero Mist.kit) fun h ↦ Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.inv Mist.kit ‖x‖)) (Real.log (Tropic.Step.one Mist.kit))))); have _d1 := Tropic.spot_intro Mist.kit _d0; have _d2 := _d1 0 (Tropic.Op.sub Mist.kit (Real.log ‖x‖) (Real.log (Tropic.Step.one Mist.kit))) 15 (Eq.refl (Tropic.Op.sub Mist.kit (Real.log ‖x‖) (Real.log (Tropic.Step.one Mist.kit)))) (Eq.refl 15); have _d3 := Tropic.Lin.plus Mist.kit _d0 true (Tropic.Op.sub Mist.kit (Real.log ‖x‖) (Real.log (Tropic.Step.one Mist.kit))); have _d4 := Tropic.Lin.rzPlus Mist.kit _d0; have _d5 := Tropic.Lin.rzNeg Mist.kit _d0; have _d6 := Tropic.Lin.radd Mist.kit _d0; have _d7 := _d1 1 (Real.log (Tropic.Step.one Mist.kit)) 15 (Eq.refl (Real.log (Tropic.Step.one Mist.kit))) (Eq.refl 15); have _d8 := _d1 2 (Real.log ‖x‖) 15 (Eq.refl (Real.log ‖x‖)) (Eq.refl 15); have _d9 := _d1 3 (Real.log (Tropic.Op.inv Mist.kit ‖x‖)) 15 (Eq.refl (Real.log (Tropic.Op.inv Mist.kit ‖x‖))) (Eq.refl 15); have _d10 := _d1 4 (Tropic.Step.zero Mist.kit) 15 (Eq.refl (Tropic.Step.zero Mist.kit)) (Eq.refl 15); have _d11 := _d1 5 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.inv Mist.kit ‖x‖)) (Real.log (Tropic.Step.one Mist.kit))) 15 (Eq.refl (Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.inv Mist.kit ‖x‖)) (Real.log (Tropic.Step.one Mist.kit)))) (Eq.refl 15); have _d12 := Tropic.Lin.ofGood Mist.kit _d0 true (Tropic.Op.sub Mist.kit (Real.log ‖x‖) (Real.log (Tropic.Step.one Mist.kit))); have _d13 := _d12 false; (fun h h_1 h_2 h_3 ↦ Tropic.Lin.finish Mist.kit _d0 true (Tropic.Op.sub Mist.kit (Real.log ‖x‖) (Real.log (Tropic.Step.one Mist.kit))) true (Tropic.Pack.spot (Nat.pow 15 0)) _d2 ((((((Tropic.Pack.spot (Nat.pow 15 0)).plus (Tropic.Pack.spot (Nat.pow 15 1))).plus (Tropic.Pack.spot (Nat.pow 15 2)).swap).swap.plus ((((Tropic.Pack.spot (Nat.pow 15 3)).plus (Tropic.Pack.spot (Nat.pow 15 2))).plus (Tropic.Pack.spot (Nat.pow 15 4)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 15 5)).plus (Tropic.Pack.spot (Nat.pow 15 1))).plus (Tropic.Pack.spot (Nat.pow 15 3)).swap).swap)).plus (Tropic.Pack.spot (Nat.pow 15 4)).swap).plus (((Tropic.Pack.spot (Nat.pow 15 1)).times 2).plus (Tropic.Pack.spot (Nat.pow 15 5)))) (_d3 (((((Tropic.Pack.spot (Nat.pow 15 0)).plus (Tropic.Pack.spot (Nat.pow 15 1))).plus (Tropic.Pack.spot (Nat.pow 15 2)).swap).swap.plus ((((Tropic.Pack.spot (Nat.pow 15 3)).plus (Tropic.Pack.spot (Nat.pow 15 2))).plus (Tropic.Pack.spot (Nat.pow 15 4)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 15 5)).plus (Tropic.Pack.spot (Nat.pow 15 1))).plus (Tropic.Pack.spot (Nat.pow 15 3)).swap).swap)).plus (Tropic.Pack.spot (Nat.pow 15 4)).swap) (_d3 ((((Tropic.Pack.spot (Nat.pow 15 0)).plus (Tropic.Pack.spot (Nat.pow 15 1))).plus (Tropic.Pack.spot (Nat.pow 15 2)).swap).swap.plus ((((Tropic.Pack.spot (Nat.pow 15 3)).plus (Tropic.Pack.spot (Nat.pow 15 2))).plus (Tropic.Pack.spot (Nat.pow 15 4)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 15 5)).plus (Tropic.Pack.spot (Nat.pow 15 1))).plus (Tropic.Pack.spot (Nat.pow 15 3)).swap).swap)) (Tropic.Lin.ofZero Mist.kit _d0 true (Tropic.Op.sub Mist.kit (Real.log ‖x‖) (Real.log (Tropic.Step.one Mist.kit))) ((((Tropic.Pack.spot (Nat.pow 15 0)).plus (Tropic.Pack.spot (Nat.pow 15 1))).plus (Tropic.Pack.spot (Nat.pow 15 2)).swap).swap.plus ((((Tropic.Pack.spot (Nat.pow 15 3)).plus (Tropic.Pack.spot (Nat.pow 15 2))).plus (Tropic.Pack.spot (Nat.pow 15 4)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 15 5)).plus (Tropic.Pack.spot (Nat.pow 15 1))).plus (Tropic.Pack.spot (Nat.pow 15 3)).swap).swap)) (_d4 (((Tropic.Pack.spot (Nat.pow 15 0)).plus (Tropic.Pack.spot (Nat.pow 15 1))).plus (Tropic.Pack.spot (Nat.pow 15 2)).swap).swap (_d5 (((Tropic.Pack.spot (Nat.pow 15 0)).plus (Tropic.Pack.spot (Nat.pow 15 1))).plus (Tropic.Pack.spot (Nat.pow 15 2)).swap) (_d6 (Tropic.Op.sub Mist.kit (Real.log ‖x‖) (Real.log (Tropic.Step.one Mist.kit))) (Tropic.Pack.spot (Nat.pow 15 0)) _d2 (Real.log (Tropic.Step.one Mist.kit)) (Tropic.Pack.spot (Nat.pow 15 1)) _d7 (Real.log ‖x‖) (Tropic.Pack.spot (Nat.pow 15 2)) _d8 (Tropic.Op.subRow Mist.kit (Real.log ‖x‖) (Real.log (Tropic.Step.one Mist.kit))))) ((((Tropic.Pack.spot (Nat.pow 15 3)).plus (Tropic.Pack.spot (Nat.pow 15 2))).plus (Tropic.Pack.spot (Nat.pow 15 4)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 15 5)).plus (Tropic.Pack.spot (Nat.pow 15 1))).plus (Tropic.Pack.spot (Nat.pow 15 3)).swap).swap) (_d4 (((Tropic.Pack.spot (Nat.pow 15 3)).plus (Tropic.Pack.spot (Nat.pow 15 2))).plus (Tropic.Pack.spot (Nat.pow 15 4)).swap).swap (_d5 (((Tropic.Pack.spot (Nat.pow 15 3)).plus (Tropic.Pack.spot (Nat.pow 15 2))).plus (Tropic.Pack.spot (Nat.pow 15 4)).swap) (_d6 (Real.log (Tropic.Op.inv Mist.kit ‖x‖)) (Tropic.Pack.spot (Nat.pow 15 3)) _d9 (Real.log ‖x‖) (Tropic.Pack.spot (Nat.pow 15 2)) _d8 (Tropic.Step.zero Mist.kit) (Tropic.Pack.spot (Nat.pow 15 4)) _d10 (Mist.Rule.log_inv ‖x‖))) (((Tropic.Pack.spot (Nat.pow 15 5)).plus (Tropic.Pack.spot (Nat.pow 15 1))).plus (Tropic.Pack.spot (Nat.pow 15 3)).swap).swap (_d5 (((Tropic.Pack.spot (Nat.pow 15 5)).plus (Tropic.Pack.spot (Nat.pow 15 1))).plus (Tropic.Pack.spot (Nat.pow 15 3)).swap) (_d6 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.inv Mist.kit ‖x‖)) (Real.log (Tropic.Step.one Mist.kit))) (Tropic.Pack.spot (Nat.pow 15 5)) _d11 (Real.log (Tropic.Step.one Mist.kit)) (Tropic.Pack.spot (Nat.pow 15 1)) _d7 (Real.log (Tropic.Op.inv Mist.kit ‖x‖)) (Tropic.Pack.spot (Nat.pow 15 3)) _d9 (Tropic.Op.subRow Mist.kit (Real.log (Tropic.Op.inv Mist.kit ‖x‖)) (Real.log (Tropic.Step.one Mist.kit)))))))) (Tropic.Pack.spot (Nat.pow 15 4)).swap (_d12 true (Tropic.Step.zero Mist.kit) (Tropic.Pack.spot (Nat.pow 15 4)) _d10 h)) (((Tropic.Pack.spot (Nat.pow 15 1)).times 2).plus (Tropic.Pack.spot (Nat.pow 15 5))) (_d3 ((Tropic.Pack.spot (Nat.pow 15 1)).times 2) (Tropic.Lin.times Mist.kit _d0 true (Tropic.Op.sub Mist.kit (Real.log ‖x‖) (Real.log (Tropic.Step.one Mist.kit))) (Tropic.Pack.spot (Nat.pow 15 1)) (_d13 (Real.log (Tropic.Step.one Mist.kit)) (Tropic.Pack.spot (Nat.pow 15 1)) _d7 h_1) 2) (Tropic.Pack.spot (Nat.pow 15 5)) (_d13 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.inv Mist.kit ‖x‖)) (Real.log (Tropic.Step.one Mist.kit))) (Tropic.Pack.spot (Nat.pow 15 5)) _d11 h_2))) 0 (Tropic.checked Mist.kit _d0 (((((((Tropic.Pack.spot (Nat.pow 15 0)).plus (Tropic.Pack.spot (Nat.pow 15 1))).plus (Tropic.Pack.spot (Nat.pow 15 2)).swap).swap.plus ((((Tropic.Pack.spot (Nat.pow 15 3)).plus (Tropic.Pack.spot (Nat.pow 15 2))).plus (Tropic.Pack.spot (Nat.pow 15 4)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 15 5)).plus (Tropic.Pack.spot (Nat.pow 15 1))).plus (Tropic.Pack.spot (Nat.pow 15 3)).swap).swap)).plus (Tropic.Pack.spot (Nat.pow 15 4)).swap).plus (((Tropic.Pack.spot (Nat.pow 15 1)).times 2).plus (Tropic.Pack.spot (Nat.pow 15 5)))).plus ((Tropic.Pack.spot (Nat.pow 15 0)).swap.times 1).swap) 15 (Eq.refl 15) (Eq.refl true)) h_3) (Tropic.Step.of_zero Mist.kit (Tropic.Step.zero Mist.kit) true (Eq.refl (Tropic.Step.zero Mist.kit))) (Tropic.Step.of_zero Mist.kit (Real.log (Tropic.Step.one Mist.kit)) false Real.log_one) (Mist.Rule.bridge_l (Tropic.Op.inv Mist.kit ‖x‖) (Tropic.Step.one Mist.kit) false ((fun h ↦ Classical.byContradiction fun h_1 ↦ h (Tropic.Step.sign_cover Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.inv Mist.kit ‖x‖) (Tropic.Step.one Mist.kit)) h_1)) ((fun h h_1 ↦ h ((Tropic.Op.leSub Mist.kit (Tropic.Op.inv Mist.kit ‖x‖) (Tropic.Step.one Mist.kit)).mpr h_1)) ((fun h h_1 ↦ h (Or.inr h_1)) h))) (Tropic.Step.pos_one Mist.kit)) (Mist.Rule.bridge_s ‖x‖ (Tropic.Step.one Mist.kit) false ((fun h h_1 ↦ h ((Tropic.Op.leSub Mist.kit ‖x‖ (Tropic.Step.one Mist.kit)).mpr h_1)) ((fun h h_1 ↦ h (Or.inl h_1)) h)) (Tropic.Step.pos_one Mist.kit)))

def RF (p : Nat.Primes) := ResidueField (residueBall p)

instance (p) : Field (RF p) := inferInstanceAs (Field (ResidueField (residueBall p)))
instance (p) : IsAlgClosed (RF p) := residue_closed _

variable {p : Nat.Primes}

def residueProject (p) : residueBall p →+* RF p := residue _

def liftBall (e : ℂ ≃+* Cp p) : residueBall p →+* ℂ :=
  e.symm.toRingHom.comp (residueBall p).toSubring.subtype


def Red (e : ℂ ≃+* Cp p) (x : ℂ) (r : RF p) : Prop :=
  ∃ z, liftBall e z = x ∧ residueProject p z = r

namespace Red

variable (e : ℂ ≃+* Cp p)

lemma lift_apply (z) : e (liftBall e z) = z := e.apply_symm_apply _

lemma of_int {x} (hx : (World.fin e).v x ≤ 1) : ∃ r, Red e x r :=
  ⟨_, ⟨e x,hx⟩,e.symm_apply_apply _,rfl⟩

lemma surj (r) : ∃ x, Red e x r := by
  obtain ⟨z,h⟩ := residue_surjective (R := ↥(residueBall p)) r
  exact ⟨_,z,rfl,h⟩

lemma zero : Red e 0 0 := ⟨0,map_zero _,map_zero _⟩
lemma one : Red e 1 1 := ⟨1,map_one _,map_one _⟩
lemma nat (n : ℕ) : Red e n n := ⟨n,map_natCast ..,map_natCast ..⟩
lemma int (n : ℤ) : Red e n n := ⟨n,map_intCast ..,map_intCast ..⟩

variable {e} {x y : ℂ} {r s : RF p}

lemma add (hx : Red e x r) (hy : Red e y s) : Red e (x+y) (r+s) := by
  obtain ⟨u,rfl,rfl⟩ := hx
  obtain ⟨v,rfl,rfl⟩ := hy
  exact ⟨u+v,map_add ..,map_add ..⟩

lemma sub (hx : Red e x r) (hy : Red e y s) : Red e (x-y) (r-s) := by
  obtain ⟨u,rfl,rfl⟩ := hx
  obtain ⟨v,rfl,rfl⟩ := hy
  exact ⟨u-v,map_sub ..,map_sub ..⟩

lemma mul (hx : Red e x r) (hy : Red e y s) : Red e (x*y) (r*s) := by
  obtain ⟨u,rfl,rfl⟩ := hx
  obtain ⟨v,rfl,rfl⟩ := hy
  exact ⟨u*v,map_mul ..,map_mul ..⟩

lemma neg (hx : Red e x r) : Red e (-x) (-r) := by simpa using (zero e).sub hx

lemma pow (hx : Red e x r) (n : ℕ) : Red e (x^n) (r^n) := by
  obtain ⟨u,rfl,rfl⟩ := hx
  exact ⟨u^n,map_pow ..,map_pow ..⟩

lemma bound (hx : Red e x r) : (World.fin e).v x ≤ 1 := by
  obtain ⟨u,rfl,-⟩ := hx
  rw [World.v_fin, lift_apply]
  exact u.property

lemma unique (hx : Red e x r) (hy : Red e x s) : r = s := by
  obtain ⟨u,rfl,rfl⟩ := hx
  obtain ⟨v,h,rfl⟩ := hy
  exact congrArg _ (Subtype.ext (e.symm.injective h.symm))

lemma transfer (hx : Red e x r) (hy : Red e y s) (h : x = y) : r = s :=
  hx.unique (h.symm ▸ hy)

lemma unit (hx : Red e x r) : r ≠ 0 ↔ (World.fin e).v x = 1 := by
  constructor
  · have b := hx.bound
    obtain ⟨z,rfl,rfl⟩ := hx
    intro ne
    obtain ⟨u,h⟩ := ((residue_ne_zero_iff_isUnit z).mp ne).exists_right_inv
    have hu : Red e (liftBall e u) (residueProject p u) := ⟨_,rfl,rfl⟩
    have hz : liftBall e z * liftBall e u = 1 := by rw [←map_mul,h,map_one]
    have hv := congrArg (World.fin e).v hz
    rw [map_mul, map_one] at hv
    exact le_antisymm b (hv ▸ mul_le_of_le_one_right ((World.fin e).v.nonneg _) hu.bound)
  · intro h
    obtain ⟨s,hs⟩ := of_int e (x := x⁻¹) (by simp [h])
    have nx : x ≠ 0 := by grind
    have eq := (hx.mul hs).transfer (one e) (mul_inv_cancel₀ nx)
    exact left_ne_zero_of_mul (by rw [eq]; exact one_ne_zero)

lemma zero_iff (hx : Red e x r) : r = 0 ↔ (World.fin e).v x < 1 := by
  grind [hx.unit,hx.bound]

lemma eq_iff (hx : Red e x r) (hy : Red e y s) :
    r = s ↔ (World.fin e).v (x-y) < 1 := by rw [←(hx.sub hy).zero_iff, sub_eq_zero]

lemma close (hx : Red e x r) (h : (World.fin e).v (y-x) < 1) : Red e y r := by
  obtain ⟨s,hs⟩ := of_int e (x := y) (by open scoped OAI.NumberTheory.RankCircuits.Tropic in exact (Classical.byContradiction fun h_1 ↦ let _d0 := Tropic.Basis.mk 13 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h ↦ Tropic.Op.sub Mist.kit (Real.log ((World.fin e).v y)) (Real.log (Tropic.Step.one Mist.kit))) fun h ↦ Real.log (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 2 (fun h ↦ Real.log ((World.fin e).v y)) fun h ↦ Tropic.Op.sub Mist.kit (Real.log ((World.fin e).v (y - x))) (Real.log ((World.fin e).v y)))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h ↦ Real.log ((World.fin e).v (y - x))) fun h ↦ Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log ((World.fin e).v (y - x)))) (Tropic.fork Mist.kit 6 (fun h ↦ Tropic.Op.sub Mist.kit (Real.log ((World.fin e).v x)) (Real.log (Tropic.Step.one Mist.kit))) (Tropic.fork Mist.kit 7 (fun h ↦ Real.log ((World.fin e).v x)) fun h ↦ Tropic.Op.sub Mist.kit (Real.log ((World.fin e).v y)) (Real.log ((World.fin e).v x)))))); have _d1 := Tropic.Lin.finish Mist.kit _d0 true; have _d2 := Tropic.spot_intro Mist.kit _d0; have _d3 := _d2 0 (Tropic.Op.sub Mist.kit (Real.log ((World.fin e).v y)) (Real.log (Tropic.Step.one Mist.kit))) 13 (Eq.refl (Tropic.Op.sub Mist.kit (Real.log ((World.fin e).v y)) (Real.log (Tropic.Step.one Mist.kit)))) (Eq.refl 13); have _d4 := _d1 (Tropic.Op.sub Mist.kit (Real.log ((World.fin e).v y)) (Real.log (Tropic.Step.one Mist.kit))) true (Tropic.Pack.spot (Nat.pow 13 0)) _d3; have _d5 := Tropic.Lin.plus Mist.kit _d0 true; have _d6 := _d5 (Tropic.Op.sub Mist.kit (Real.log ((World.fin e).v y)) (Real.log (Tropic.Step.one Mist.kit))); have _d7 := Tropic.Lin.ofZero Mist.kit _d0 true; have _d8 := _d7 (Tropic.Op.sub Mist.kit (Real.log ((World.fin e).v y)) (Real.log (Tropic.Step.one Mist.kit))); have _d9 := Tropic.Lin.rzPlus Mist.kit _d0; have _d10 := Tropic.Lin.rzNeg Mist.kit _d0; have _d11 := Tropic.Lin.radd Mist.kit _d0; have _d12 := _d2 1 (Real.log (Tropic.Step.one Mist.kit)) 13 (Eq.refl (Real.log (Tropic.Step.one Mist.kit))) (Eq.refl 13); have _d13 := _d2 2 (Real.log ((World.fin e).v y)) 13 (Eq.refl (Real.log ((World.fin e).v y))) (Eq.refl 13); have _d14 := Tropic.Op.subRow Mist.kit (Real.log ((World.fin e).v y)); have _d15 := _d9 (((Tropic.Pack.spot (Nat.pow 13 0)).plus (Tropic.Pack.spot (Nat.pow 13 1))).plus (Tropic.Pack.spot (Nat.pow 13 2)).swap).swap (_d10 (((Tropic.Pack.spot (Nat.pow 13 0)).plus (Tropic.Pack.spot (Nat.pow 13 1))).plus (Tropic.Pack.spot (Nat.pow 13 2)).swap) (_d11 (Tropic.Op.sub Mist.kit (Real.log ((World.fin e).v y)) (Real.log (Tropic.Step.one Mist.kit))) (Tropic.Pack.spot (Nat.pow 13 0)) _d3 (Real.log (Tropic.Step.one Mist.kit)) (Tropic.Pack.spot (Nat.pow 13 1)) _d12 (Real.log ((World.fin e).v y)) (Tropic.Pack.spot (Nat.pow 13 2)) _d13 (_d14 (Real.log (Tropic.Step.one Mist.kit))))); have _d16 := _d2 3 (Tropic.Op.sub Mist.kit (Real.log ((World.fin e).v (y - x))) (Real.log ((World.fin e).v y))) 13 (Eq.refl (Tropic.Op.sub Mist.kit (Real.log ((World.fin e).v (y - x))) (Real.log ((World.fin e).v y)))) (Eq.refl 13); have _d17 := _d2 4 (Real.log ((World.fin e).v (y - x))) 13 (Eq.refl (Real.log ((World.fin e).v (y - x)))) (Eq.refl 13); have _d18 := Tropic.Lin.ofGood Mist.kit _d0 true; have _d19 := _d18 (Tropic.Op.sub Mist.kit (Real.log ((World.fin e).v y)) (Real.log (Tropic.Step.one Mist.kit))); have _d20 := _d19 false; have _d21 := _d19 true; have _d22 := Tropic.checked Mist.kit _d0; have _d23 := _d2 5 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log ((World.fin e).v (y - x)))) 13 (Eq.refl (Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log ((World.fin e).v (y - x))))) (Eq.refl 13); have _d24 := _d5 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log ((World.fin e).v (y - x)))); have _d25 := _d18 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log ((World.fin e).v (y - x)))); have _d26 := (fun h h_2 ↦ h ((Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) ((World.fin e).v (y - x))).mpr h_2)) ((Tropic.Op.ltNot Mist.kit ((World.fin e).v (y - x)) (Tropic.Step.one Mist.kit)).mp h); have _d27 := Tropic.Op.leSub Mist.kit ((World.fin e).v y); have _d28 := _d2 6 (Tropic.Op.sub Mist.kit (Real.log ((World.fin e).v x)) (Real.log (Tropic.Step.one Mist.kit))) 13 (Eq.refl (Tropic.Op.sub Mist.kit (Real.log ((World.fin e).v x)) (Real.log (Tropic.Step.one Mist.kit)))) (Eq.refl 13); have _d29 := _d2 7 (Real.log ((World.fin e).v x)) 13 (Eq.refl (Real.log ((World.fin e).v x))) (Eq.refl 13); have _d30 := _d2 8 (Tropic.Op.sub Mist.kit (Real.log ((World.fin e).v y)) (Real.log ((World.fin e).v x))) 13 (Eq.refl (Tropic.Op.sub Mist.kit (Real.log ((World.fin e).v y)) (Real.log ((World.fin e).v x)))) (Eq.refl 13); have _d31 := (Tropic.Op.leSub Mist.kit ((World.fin e).v x) (Tropic.Step.one Mist.kit)).mp (bound hx); have _d32 := (fun h h_2 ↦ h ((_d27 (Tropic.Step.one Mist.kit)).mpr h_2)) h_1; have _d33 := Mist.Abs.basic (World.fin e).v; have _d34 := Mist.Rule.bridge_pn ((World.fin e).v y) (Tropic.Step.one Mist.kit) false _d32 ((fun h h_2 ↦ Classical.byContradiction fun h_3 ↦ Mist.Rule.bridge_np ((World.fin e).v x) (Tropic.Step.one Mist.kit) true h h_3 h_2) _d31 (_d33 x).left); have _d35 := Mist.Rule.bridge_s ((World.fin e).v y) (Tropic.Step.one Mist.kit) false _d32 (Mist.Rule.bridge_pn (Tropic.Step.one Mist.kit) ((World.fin e).v (y - x)) false _d26 (_d33 (y - x)).left); have _d36 := (Tropic.Op.eqSub Mist.kit ((World.fin e).v (y - x)) ((World.fin e).v y)).mp (Tropic.Op.orElim ((World.fin e).v y ≤ (World.fin e).v x) ((World.fin e).v (y - x) = (World.fin e).v y) (Mist.Ultra.sub (World.fin e).v y x).right.right ((fun h h_2 ↦ h ((_d27 ((World.fin e).v x)).mp h_2)) fun h ↦ (fun h ↦ (fun h h_2 h_3 ↦ _d4 (((((Tropic.Pack.spot (Nat.pow 13 0)).plus (Tropic.Pack.spot (Nat.pow 13 1))).plus (Tropic.Pack.spot (Nat.pow 13 2)).swap).swap.plus ((((Tropic.Pack.spot (Nat.pow 13 6)).plus (Tropic.Pack.spot (Nat.pow 13 1))).plus (Tropic.Pack.spot (Nat.pow 13 7)).swap).plus (((Tropic.Pack.spot (Nat.pow 13 8)).plus (Tropic.Pack.spot (Nat.pow 13 7))).plus (Tropic.Pack.spot (Nat.pow 13 2)).swap))).plus ((Tropic.Pack.spot (Nat.pow 13 6)).swap.plus (Tropic.Pack.spot (Nat.pow 13 8)).swap)) (_d6 ((((Tropic.Pack.spot (Nat.pow 13 0)).plus (Tropic.Pack.spot (Nat.pow 13 1))).plus (Tropic.Pack.spot (Nat.pow 13 2)).swap).swap.plus ((((Tropic.Pack.spot (Nat.pow 13 6)).plus (Tropic.Pack.spot (Nat.pow 13 1))).plus (Tropic.Pack.spot (Nat.pow 13 7)).swap).plus (((Tropic.Pack.spot (Nat.pow 13 8)).plus (Tropic.Pack.spot (Nat.pow 13 7))).plus (Tropic.Pack.spot (Nat.pow 13 2)).swap))) (_d8 ((((Tropic.Pack.spot (Nat.pow 13 0)).plus (Tropic.Pack.spot (Nat.pow 13 1))).plus (Tropic.Pack.spot (Nat.pow 13 2)).swap).swap.plus ((((Tropic.Pack.spot (Nat.pow 13 6)).plus (Tropic.Pack.spot (Nat.pow 13 1))).plus (Tropic.Pack.spot (Nat.pow 13 7)).swap).plus (((Tropic.Pack.spot (Nat.pow 13 8)).plus (Tropic.Pack.spot (Nat.pow 13 7))).plus (Tropic.Pack.spot (Nat.pow 13 2)).swap))) (_d15 ((((Tropic.Pack.spot (Nat.pow 13 6)).plus (Tropic.Pack.spot (Nat.pow 13 1))).plus (Tropic.Pack.spot (Nat.pow 13 7)).swap).plus (((Tropic.Pack.spot (Nat.pow 13 8)).plus (Tropic.Pack.spot (Nat.pow 13 7))).plus (Tropic.Pack.spot (Nat.pow 13 2)).swap)) (_d9 (((Tropic.Pack.spot (Nat.pow 13 6)).plus (Tropic.Pack.spot (Nat.pow 13 1))).plus (Tropic.Pack.spot (Nat.pow 13 7)).swap) (_d11 (Tropic.Op.sub Mist.kit (Real.log ((World.fin e).v x)) (Real.log (Tropic.Step.one Mist.kit))) (Tropic.Pack.spot (Nat.pow 13 6)) _d28 (Real.log (Tropic.Step.one Mist.kit)) (Tropic.Pack.spot (Nat.pow 13 1)) _d12 (Real.log ((World.fin e).v x)) (Tropic.Pack.spot (Nat.pow 13 7)) _d29 (Tropic.Op.subRow Mist.kit (Real.log ((World.fin e).v x)) (Real.log (Tropic.Step.one Mist.kit)))) (((Tropic.Pack.spot (Nat.pow 13 8)).plus (Tropic.Pack.spot (Nat.pow 13 7))).plus (Tropic.Pack.spot (Nat.pow 13 2)).swap) (_d11 (Tropic.Op.sub Mist.kit (Real.log ((World.fin e).v y)) (Real.log ((World.fin e).v x))) (Tropic.Pack.spot (Nat.pow 13 8)) _d30 (Real.log ((World.fin e).v x)) (Tropic.Pack.spot (Nat.pow 13 7)) _d29 (Real.log ((World.fin e).v y)) (Tropic.Pack.spot (Nat.pow 13 2)) _d13 (_d14 (Real.log ((World.fin e).v x))))))) ((Tropic.Pack.spot (Nat.pow 13 6)).swap.plus (Tropic.Pack.spot (Nat.pow 13 8)).swap) (_d6 (Tropic.Pack.spot (Nat.pow 13 6)).swap (_d21 (Tropic.Op.sub Mist.kit (Real.log ((World.fin e).v x)) (Real.log (Tropic.Step.one Mist.kit))) (Tropic.Pack.spot (Nat.pow 13 6)) _d28 h) (Tropic.Pack.spot (Nat.pow 13 8)).swap (_d21 (Tropic.Op.sub Mist.kit (Real.log ((World.fin e).v y)) (Real.log ((World.fin e).v x))) (Tropic.Pack.spot (Nat.pow 13 8)) _d30 h_2))) 0 (_d22 ((((((Tropic.Pack.spot (Nat.pow 13 0)).plus (Tropic.Pack.spot (Nat.pow 13 1))).plus (Tropic.Pack.spot (Nat.pow 13 2)).swap).swap.plus ((((Tropic.Pack.spot (Nat.pow 13 6)).plus (Tropic.Pack.spot (Nat.pow 13 1))).plus (Tropic.Pack.spot (Nat.pow 13 7)).swap).plus (((Tropic.Pack.spot (Nat.pow 13 8)).plus (Tropic.Pack.spot (Nat.pow 13 7))).plus (Tropic.Pack.spot (Nat.pow 13 2)).swap))).plus ((Tropic.Pack.spot (Nat.pow 13 6)).swap.plus (Tropic.Pack.spot (Nat.pow 13 8)).swap)).plus ((Tropic.Pack.spot (Nat.pow 13 0)).swap.times 1).swap) 13 (Eq.refl 13) (Eq.refl true)) h_3) (Mist.Rule.bridge_lr ((World.fin e).v x) (Tropic.Step.one Mist.kit) false _d31 ((fun h h_2 h_3 ↦ h_2 (Mist.Rule.bridge_nn ((World.fin e).v y) ((World.fin e).v x) true h h_3)) h _d34)) (Mist.Rule.bridge_lr ((World.fin e).v y) ((World.fin e).v x) false h _d34) _d35) h)); (fun h h_2 h_3 h_4 ↦ _d4 ((((((Tropic.Pack.spot (Nat.pow 13 0)).plus (Tropic.Pack.spot (Nat.pow 13 1))).plus (Tropic.Pack.spot (Nat.pow 13 2)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 13 3)).plus (Tropic.Pack.spot (Nat.pow 13 2))).plus (Tropic.Pack.spot (Nat.pow 13 4)).swap).swap).plus (Tropic.Pack.spot (Nat.pow 13 1))).plus ((Tropic.Pack.spot (Nat.pow 13 4)).swap.plus (Tropic.Pack.spot (Nat.pow 13 3)))) (_d6 (((((Tropic.Pack.spot (Nat.pow 13 0)).plus (Tropic.Pack.spot (Nat.pow 13 1))).plus (Tropic.Pack.spot (Nat.pow 13 2)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 13 3)).plus (Tropic.Pack.spot (Nat.pow 13 2))).plus (Tropic.Pack.spot (Nat.pow 13 4)).swap).swap).plus (Tropic.Pack.spot (Nat.pow 13 1))) (_d6 ((((Tropic.Pack.spot (Nat.pow 13 0)).plus (Tropic.Pack.spot (Nat.pow 13 1))).plus (Tropic.Pack.spot (Nat.pow 13 2)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 13 3)).plus (Tropic.Pack.spot (Nat.pow 13 2))).plus (Tropic.Pack.spot (Nat.pow 13 4)).swap).swap) (_d8 ((((Tropic.Pack.spot (Nat.pow 13 0)).plus (Tropic.Pack.spot (Nat.pow 13 1))).plus (Tropic.Pack.spot (Nat.pow 13 2)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 13 3)).plus (Tropic.Pack.spot (Nat.pow 13 2))).plus (Tropic.Pack.spot (Nat.pow 13 4)).swap).swap) (_d15 (((Tropic.Pack.spot (Nat.pow 13 3)).plus (Tropic.Pack.spot (Nat.pow 13 2))).plus (Tropic.Pack.spot (Nat.pow 13 4)).swap).swap (_d10 (((Tropic.Pack.spot (Nat.pow 13 3)).plus (Tropic.Pack.spot (Nat.pow 13 2))).plus (Tropic.Pack.spot (Nat.pow 13 4)).swap) (_d11 (Tropic.Op.sub Mist.kit (Real.log ((World.fin e).v (y - x))) (Real.log ((World.fin e).v y))) (Tropic.Pack.spot (Nat.pow 13 3)) _d16 (Real.log ((World.fin e).v y)) (Tropic.Pack.spot (Nat.pow 13 2)) _d13 (Real.log ((World.fin e).v (y - x))) (Tropic.Pack.spot (Nat.pow 13 4)) _d17 (Tropic.Op.subRow Mist.kit (Real.log ((World.fin e).v (y - x))) (Real.log ((World.fin e).v y))))))) (Tropic.Pack.spot (Nat.pow 13 1)) (_d20 (Real.log (Tropic.Step.one Mist.kit)) (Tropic.Pack.spot (Nat.pow 13 1)) _d12 h)) ((Tropic.Pack.spot (Nat.pow 13 4)).swap.plus (Tropic.Pack.spot (Nat.pow 13 3))) (_d6 (Tropic.Pack.spot (Nat.pow 13 4)).swap (_d21 (Real.log ((World.fin e).v (y - x))) (Tropic.Pack.spot (Nat.pow 13 4)) _d17 h_2) (Tropic.Pack.spot (Nat.pow 13 3)) (_d20 (Tropic.Op.sub Mist.kit (Real.log ((World.fin e).v (y - x))) (Real.log ((World.fin e).v y))) (Tropic.Pack.spot (Nat.pow 13 3)) _d16 h_3))) 0 (_d22 (((((((Tropic.Pack.spot (Nat.pow 13 0)).plus (Tropic.Pack.spot (Nat.pow 13 1))).plus (Tropic.Pack.spot (Nat.pow 13 2)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 13 3)).plus (Tropic.Pack.spot (Nat.pow 13 2))).plus (Tropic.Pack.spot (Nat.pow 13 4)).swap).swap).plus (Tropic.Pack.spot (Nat.pow 13 1))).plus ((Tropic.Pack.spot (Nat.pow 13 4)).swap.plus (Tropic.Pack.spot (Nat.pow 13 3)))).plus ((Tropic.Pack.spot (Nat.pow 13 0)).swap.times 1).swap) 13 (Eq.refl 13) (Eq.refl true)) h_4) (Tropic.Step.of_zero Mist.kit (Real.log (Tropic.Step.one Mist.kit)) false Real.log_one) (Tropic.Step.sign_cover Mist.kit (Real.log ((World.fin e).v (y - x))) ((fun h h_2 h_3 ↦ (fun h h_4 h_5 ↦ _d1 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log ((World.fin e).v (y - x)))) true (Tropic.Pack.spot (Nat.pow 13 5)) _d23 ((((Tropic.Pack.spot (Nat.pow 13 5)).plus (Tropic.Pack.spot (Nat.pow 13 4))).plus (Tropic.Pack.spot (Nat.pow 13 1)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 13 1)).swap.plus (Tropic.Pack.spot (Nat.pow 13 4)))) (_d24 (((Tropic.Pack.spot (Nat.pow 13 5)).plus (Tropic.Pack.spot (Nat.pow 13 4))).plus (Tropic.Pack.spot (Nat.pow 13 1)).swap).swap (_d7 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log ((World.fin e).v (y - x)))) (((Tropic.Pack.spot (Nat.pow 13 5)).plus (Tropic.Pack.spot (Nat.pow 13 4))).plus (Tropic.Pack.spot (Nat.pow 13 1)).swap).swap (_d10 (((Tropic.Pack.spot (Nat.pow 13 5)).plus (Tropic.Pack.spot (Nat.pow 13 4))).plus (Tropic.Pack.spot (Nat.pow 13 1)).swap) (_d11 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log ((World.fin e).v (y - x)))) (Tropic.Pack.spot (Nat.pow 13 5)) _d23 (Real.log ((World.fin e).v (y - x))) (Tropic.Pack.spot (Nat.pow 13 4)) _d17 (Real.log (Tropic.Step.one Mist.kit)) (Tropic.Pack.spot (Nat.pow 13 1)) _d12 (Tropic.Op.subRow Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log ((World.fin e).v (y - x))))))) ((Tropic.Pack.spot (Nat.pow 13 1)).swap.plus (Tropic.Pack.spot (Nat.pow 13 4))) (_d24 (Tropic.Pack.spot (Nat.pow 13 1)).swap (_d25 true (Real.log (Tropic.Step.one Mist.kit)) (Tropic.Pack.spot (Nat.pow 13 1)) _d12 h) (Tropic.Pack.spot (Nat.pow 13 4)) (_d25 false (Real.log ((World.fin e).v (y - x))) (Tropic.Pack.spot (Nat.pow 13 4)) _d17 h_4))) 0 (_d22 (((((Tropic.Pack.spot (Nat.pow 13 5)).plus (Tropic.Pack.spot (Nat.pow 13 4))).plus (Tropic.Pack.spot (Nat.pow 13 1)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 13 1)).swap.plus (Tropic.Pack.spot (Nat.pow 13 4)))).plus ((Tropic.Pack.spot (Nat.pow 13 5)).swap.times 1).swap) 13 (Eq.refl 13) (Eq.refl true)) h_5) h h_3 h_2) (Tropic.Step.of_zero Mist.kit (Real.log (Tropic.Step.one Mist.kit)) true Real.log_one) (Mist.Rule.bridge_s (Tropic.Step.one Mist.kit) ((World.fin e).v (y - x)) false _d26 (Mist.Rule.bridge_np ((World.fin e).v (y - x)) ((World.fin e).v y) false (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit ((World.fin e).v (y - x)) ((World.fin e).v y)) false _d36) _d34)))) (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log ((World.fin e).v (y - x))) (Real.log ((World.fin e).v y))) false (Mist.Rule.bridge_eq ((World.fin e).v (y - x)) ((World.fin e).v y) _d36)) _d35))
  exact (hs.eq_iff hx).mpr h ▸ hs

end Red

instance : CharP (RF p) p.val where
  cast_eq_zero_iff n := by
    obtain ⟨e⟩ := (inferInstance : Nonempty (ℂ ≃+* Cp p))
    exact not_iff_not.mp ((Red.nat e n).unit.trans (World.v_nat_unit e n))

end OAI.NumberTheory.RankCircuits.EC
end
end
end


/- @MOD OAI.NumberTheory.RankCircuits.EC.Good -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC.Model

variable (E : Model) {p : Nat.Primes}

lemma disc_ne : discriminant E.a E.b ≠ 0 := mul_ne_zero (by decide : (-16:ℤ) ≠ 0) E.disc

namespace Good

variable {E}

lemma not_dvd (h : E.Good p) : ¬(p.val:ℤ) ∣ discriminant E.a E.b := by
  have pr : Prime (p.val:ℤ) := Nat.prime_iff_prime_int.mp p.prop
  intro d
  have e : (p.val:ℤ) ∣ (2:ℤ)^4 := dvd_neg.mp ((pr.dvd_or_dvd d).resolve_right h.2)
  have n := Int.le_of_dvd (by decide : (0:ℤ) < 2) (pr.dvd_of_dvd_pow e)
  have := h.1
  omega

lemma unit (h : E.Good p) (e : ℂ ≃+* Cp p) :
    (World.fin e).v (discriminant E.a E.b) = 1 := (World.v_int_unit ..).mpr h.not_dvd

lemma smooth (h : E.Good p) (F : Type*) [Field F] [CharP F p.val] :
    Smooth E.a E.b F :=
  mt (CharP.intCast_eq_zero_iff F p.val _).mp h.not_dvd

end Good
end OAI.NumberTheory.RankCircuits.EC.Model
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.EC.Standard -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC

open WeierstrassCurve Affine

def standard (a b : ℤ) (F : Type*) [Field F] :=
  ((shortCurve a b).map (Int.castRingHom F)).toAffine

abbrev Points (a b : ℤ) (F : Type*) [Field F] := (standard a b F).Point

lemma shortCurve_delta (a b) : (shortCurve a b).Δ = discriminant a b := by
  simp [shortCurve,discriminant,Δ,b₂,b₄,b₆,b₈]
  ring

namespace standard

variable {a b : ℤ} {F : Type*} [Field F]

lemma nonsingular (s : Smooth a b F) (x y) :
    (standard a b F).Nonsingular x y ↔ On a b x y := by
  have h : (standard a b F).Δ ≠ 0 := by
    simp only [standard,toAffine,map_Δ,shortCurve_delta]
    exact s
  rw [←equation_iff_nonsingular_of_Δ_ne_zero h,equation_iff]
  simp [standard,toAffine,shortCurve,On]

lemma neg_y (x y) : (standard a b F).negY x y = -y := by
  simp [negY,standard,toAffine,shortCurve]

def x : Points a b F → F
  | .zero => 0
  | .some u _ _ => u

def y : Points a b F → F
  | .zero => 0
  | .some _ v _ => v

lemma some_ne (x y) (h : (standard a b F).Nonsingular x y) :
    Point.some x y h ≠ 0 := nofun

variable [DecidableEq F]

lemma slope {x y u v : F} (h : On a b x y) (h' : On a b u v)
    (ne : ¬ (x = u ∧ y = (standard a b F).negY u v)) :
    Slope a x y u v ((standard a b F).slope x u y v) := by
  rcases ne_or_eq x u with hx|rfl
  · rw [slope_of_X_ne hx]
    exact .of_ne h h' hx (div_mul_cancel₀ _ (sub_ne_zero.mpr hx))
  have ny := mt (And.intro rfl) ne
  have eq : y = v := (sq_eq_sq_iff_eq_or_eq_neg.mp
    ((show y^2 = _ from h).trans (show v^2 = _ from h').symm)).resolve_right
      (by rwa [neg_y] at ny)

  subst v
  rw [slope_of_Y_ne rfl ny]
  apply Slope.self
  rw [show 2*y = y - (standard a b F).negY x y by rw [neg_y]; ring,
    div_mul_cancel₀ _ (sub_ne_zero.mpr ny)]
  simp [standard,toAffine,shortCurve]

def curve (s : Smooth a b F) : Curve a b F (Points a b F) where
  smooth := s
  x := x
  y := y
  x0 := rfl
  y0 := rfl
  on := by
    rintro (_|⟨u,v,h⟩) hp
    · exact (hp rfl).elim
    exact (nonsingular s u v).mp h
  exists_pt := by
    intro u v h
    have ns := (nonsingular s u v).mpr h
    exact ⟨_,some_ne u v ns,rfl,rfl⟩
  inj := by
    rintro (_|⟨x,y,h⟩) (_|⟨u,v,h'⟩) hp hq e e'
    all_goals first | exact (hp rfl).elim | exact (hq rfl).elim | skip
    change x = u at e
    change y = v at e'
    subst u v; rfl
  x_neg := by
    rintro (_|_)
    · rfl
    rw [Point.neg_some]; rfl
  y_neg := by
    rintro (_|_)
    · exact (neg_zero).symm
    rw [Point.neg_some]
    exact neg_y ..
  add := by
    rintro (_|⟨x,y,h⟩) (_|⟨u,v,h'⟩) hp hq ne
    all_goals first | exact (hp rfl).elim | exact (hq rfl).elim | skip

    have nv : ¬ (x = u ∧ y = (standard a b F).negY u v) := by
      rintro ⟨rfl,rfl⟩
      exact ne (eq_neg_iff_add_eq_zero.mp (by rw [Point.neg_some]))
    rw [Point.add_some nv]
    simp only [standard.x,standard.y]
    refine ⟨_, slope ((nonsingular s ..).mp h) ((nonsingular s ..).mp h') nv, ?_, ?_⟩
    · simp [addX,standard,toAffine,shortCurve]
    · rw [addY,neg_y,negAddY]; ring

end standard

lemma Curve.finite {a b : ℤ} {F G : Type*} [Field F] [AddCommGroup G]
    (E : Curve a b F G) [Finite F] : Finite G := by
  classical
  refine Finite.of_injective (fun p ↦ (decide (p = 0), E.x p, E.y p)) ?_
  intro p q e
  simp only [Prod.mk.injEq,decide_eq_decide] at e
  exact E.ext e.1 e.2.1 e.2.2

end OAI.NumberTheory.RankCircuits.EC
end
end
end

