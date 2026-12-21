import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.QuadraticAlgebra.Int
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicative
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-
Adapted from Conjectures.Goldbach.FcxSquareLarge.FifteenGolden.
-/

/-
SPDX-License-Identifier: Apache-2.0
The case of exponent fifteen. Adapted from Conjectures.Goldbach.FctCube15
under a distinct namespace for this proof.
-/

/- GoldenBase -/
section
namespace LargeFifteen.Golden

abbrev R := QuadraticAlgebra ℤ 1 1

def phi : R := ⟨0,1⟩

def delta : R := 2*phi-1

def A : R := 3*delta

def B : R := 15-6*delta

def P (x d : R) : Prop := IsSquare (x*(x+A*d^2)*(x+B*d^2))

abbrev Rn (n : ℕ) := QuadraticAlgebra (ZMod n) 1 1

def red (n : ℕ) : R →+* Rn n where
  toFun x := ⟨x.re,x.im⟩
  map_one' := by ext <;> simp [QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp
  map_mul' x y := by ext <;> simp

theorem red_re (n : ℕ) (x : R) : (red n x).re = x.re := rfl
theorem red_im (n : ℕ) (x : R) : (red n x).im = x.im := rfl

def K (x : R) : Prop := ∃ r p q z : R, (r=1 ∨ r= -1 ∨ r=phi ∨ r= -phi) ∧
  (p=1 ∨ p=3) ∧ (q=1 ∨ q=delta) ∧ x=r*p*q*z^2

def IsSquareClass (x k : R) : Prop := ∃ z : R, x=k*z^2

def Small (x : R) : Prop := IsSquareClass x 1 ∨ IsSquareClass x (-3)

end LargeFifteen.Golden
end

/- GoldenEuclid -/
section
namespace LargeFifteen.Golden
open QuadraticAlgebra

theorem domain : IsDomain R := by
  apply QuadraticAlgebra.Int.isDomain_iff.mpr
  change ¬ IsSquare (5:ℤ)
  rintro ⟨a,h⟩
  have h1 : a < 3 := by nlinarith
  have h2 : -3 < a := by nlinarith
  interval_cases a <;> contradiction

theorem norm_ne {x : R} (h : x ≠ 0) : x.norm ≠ 0 := by
  let _ := domain
  rwa [← mem_nonZeroDivisors_iff_ne_zero, norm_mem_nonZeroDivisors_iff,
    mem_nonZeroDivisors_iff_ne_zero]

private theorem nearest (x n : ℤ) (hn : n ≠ 0) :
    ∃ q : ℤ, 4*(x-n*q)^2 ≤ n^2 := by
  let m := n.natAbs
  have hm : 0 < m := by unfold m; omega
  have h : 4*(x-(m:ℤ)*x.bdiv m)^2 ≤ (m:ℤ)^2 := by
    rw [← Int.bmod_eq_self_sub_mul_bdiv]
    have h1 := Int.le_bmod (x:=x) hm
    have h2 := Int.bmod_le (x:=x) hm
    nlinarith [mul_nonneg (by omega : 0 ≤ (m:ℤ)-2*x.bmod m) (by omega : 0 ≤ (m:ℤ)+2*x.bmod m)]
  rcases le_total 0 n with h'|h'
  · rw [show (m:ℤ)=n by unfold m; omega] at h
    exact ⟨_,h⟩
  · rw [show (m:ℤ)= -n by unfold m; omega] at h
    exact ⟨-(x.bdiv m),by simpa only [mul_neg,neg_mul,neg_sq] using h⟩

private theorem near_norm {x : R} {n : ℤ} (h : n ≠ 0)
    (hr : 4*x.re^2 ≤ n^2) (hi : 4*x.im^2 ≤ n^2) : |x.norm| < |n| * |n| := by
  rw [←abs_mul, abs_of_nonneg (mul_self_nonneg n),norm_def,abs_lt]
  constructor <;> nlinarith [sq_nonneg (x.re+x.im),sq_nonneg (x.re-x.im),sq_pos_of_ne_zero h]

theorem division (x y : R) (hy : y ≠ 0) :
    ∃ q : R, (x-y*q).norm.natAbs < y.norm.natAbs := by
  have hn := norm_ne hy
  obtain ⟨a,ha⟩ := nearest (x*star y).re y.norm hn
  obtain ⟨b,hb⟩ := nearest (x*star y).im y.norm hn
  let q : R := ⟨a,b⟩
  have h : (x-y*q)*star y = x*star y - y.norm • q := by
    rw [Algebra.smul_def,algebraMap_norm_eq_mul_star]
    ring
  have hlt : |((x-y*q)*star y).norm| < |y.norm| * |y.norm| := by
    rw [h]
    apply near_norm hn
    · simpa [q] using ha
    · simpa [q] using hb
  rw [map_mul,QuadraticAlgebra.norm_star,abs_mul] at hlt
  refine ⟨q,?_⟩
  rw [← Int.ofNat_lt,Int.natCast_natAbs,Int.natCast_natAbs]
  exact lt_of_mul_lt_mul_right hlt (abs_nonneg _)

noncomputable abbrev euclidean : EuclideanDomain R := by
  classical
  let f : R → R → R := fun x y => if h : y=0 then 0 else (division x y h).choose
  refine { quotient := f
           quotient_zero := fun x => by simp [f]
           remainder := fun x y => x-y*f x y
           quotient_mul_add_remainder_eq := fun x y => by ring
           r := fun x y => x.norm.natAbs < y.norm.natAbs
           r_wellFounded := (measure (fun x : R => x.norm.natAbs)).wf
           remainder_lt := ?_
           mul_left_not_lt := ?_ }
  · intro x y hy
    simp only [f,dite_eq_right hy]
    exact (division x y hy).choose_spec
  · intro x y hy
    rw [map_mul, Int.natAbs_mul]
    exact not_lt.mpr (Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr (norm_ne hy)))

theorem principal : IsPrincipalIdealRing R := by
  let _ := euclidean
  infer_instance

end LargeFifteen.Golden
end

/- GoldenRing -/
section
namespace LargeFifteen.Golden
open QuadraticAlgebra

private theorem inert (p : ℤ) (hp : Prime p) (h : ∀ a b : ZMod p.natAbs,
    a*a+a*b-b*b=0 → a=0 ∧ b=0) : Prime (p:R) := by
  have dvd {x : R} (h1 : p ∣ x.norm) : (p:R) ∣ x := by
    have hd : (x.norm : ZMod p.natAbs)=0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr (by rwa [Int.natCast_natAbs,abs_dvd])
    rw [norm_def] at hd
    push_cast at hd
    rw [one_mul,one_mul] at hd
    obtain ⟨h2,h3⟩ := h _ _ hd
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd,Int.natCast_natAbs,abs_dvd] at h2 h3
    obtain ⟨a,ha⟩ := h2
    obtain ⟨b,hb⟩ := h3
    exact ⟨⟨a,b⟩,by ext <;> simp [ha,hb]⟩
  refine ⟨?_,?_,?_⟩
  · intro h0
    have he := congrArg QuadraticAlgebra.re h0
    exact hp.ne_zero (by simpa using he)
  · intro hu
    have he := isUnit_iff_norm_isUnit.mp hu
    rw [norm_intCast] at he
    rw [sq] at he
    exact hp.not_isUnit (isUnit_of_mul_isUnit_left he)
  · intro x y hd
    have hxy : p^2 ∣ x.norm * y.norm := by
      rw [←map_mul,show p^2 = QuadraticAlgebra.norm (p:R) by simp]
      exact map_dvd QuadraticAlgebra.norm hd
    exact (hp.dvd_or_dvd ((dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)).trans hxy)).imp dvd dvd

theorem prime_two : Prime (2:R) := by
  simpa using inert 2 Int.prime_two (by decide +kernel)

theorem prime_three : Prime (3:R) := by
  simpa using inert 3 Int.prime_three (by decide +kernel)

theorem prime_delta : Prime delta := by
  let _ := domain
  let _ := principal
  have hn : Prime delta.norm := by
    rw [show delta.norm= -5 by decide]
    exact Int.prime_iff_natAbs_prime.mpr (by decide)
  apply Irreducible.prime
  refine ⟨fun h => hn.not_isUnit (isUnit_iff_norm_isUnit.mp h),?_⟩
  intro a b he
  rw [isUnit_iff_norm_isUnit,isUnit_iff_norm_isUnit]
  exact hn.irreducible.isUnit_or_isUnit (by rw [he,map_mul])

private def U (x : R) : Prop :=
  ∃ r z : R, (r=1 ∨ r= -1 ∨ r=phi ∨ r= -phi) ∧ x=r*z^2

private theorem phi_id : phi*(phi-1)=1 := by decide

private theorem times_phi {x : R} (h : U x) : U (phi*x) := by
  obtain ⟨r,z,hr,rfl⟩ := h
  rcases hr with rfl|rfl|rfl|rfl
  · exact ⟨phi,z,by tauto,by ring⟩
  · exact ⟨-phi,z,by tauto,by ring⟩
  · exact ⟨1,phi*z,by tauto,by ring⟩
  · exact ⟨-1,phi*z,by tauto,by ring⟩

private theorem back {x : R} (h : U (phi*x)) : U x := by
  obtain ⟨r,z,hr,he⟩ := times_phi h
  refine ⟨r,(phi-1)*z,hr,?_⟩
  rw [mul_pow,mul_left_comm,← he]
  linear_combination -(phi*(phi-1)+1)*x*phi_id

private theorem reduce {a b : ℤ} (h : a*a+a*b-b*b=1 ∨ a*a+a*b-b*b= -1)
    (hb : 1 < b.natAbs) : a.natAbs < b.natAbs ∨ (a+b).natAbs < b.natAbs := by
  by_contra! hn
  have ha : a.natAbs * (a+b).natAbs ≤ b.natAbs*b.natAbs+1 := by
    rw [← Int.natAbs_mul,← Int.natAbs_mul,show a*(a+b)=a*a+a*b by ring]
    have := mul_self_nonneg b
    omega
  have aux (x y : ℕ) (hx : b.natAbs < x) (hy : b.natAbs ≤ y) :
      b.natAbs*b.natAbs+1 < x*y := by nlinarith
  have ha' : a.natAbs ≤ b.natAbs := le_of_not_gt fun he => (aux _ _ he hn.2).not_ge ha
  have hb' : (a+b).natAbs ≤ b.natAbs := le_of_not_gt fun he =>
    (aux _ _ he hn.1).not_ge (by rwa [mul_comm (a+b).natAbs])
  omega

private theorem unit_step (x : R) (hu : IsUnit x) : U x := by
  have hn := Int.isUnit_iff.mp (isUnit_iff_norm_isUnit.mp hu)
  simp only [norm_def,one_mul] at hn
  by_cases hb : 1 < x.im.natAbs
  · rcases reduce hn hb with h|h
    · have h' : ((phi-1)*x).im.natAbs < x.im.natAbs := by simpa [phi] using h
      have hh := unit_step ((phi-1)*x) ((isUnit_of_mul_isUnit_right
        (show IsUnit (phi*(phi-1)) by rw [phi_id]; exact isUnit_one)).mul hu)
      simpa only [← mul_assoc,phi_id,one_mul] using times_phi hh
    · have h' : (phi*x).im.natAbs < x.im.natAbs := by simpa [phi] using h
      exact back (unit_step (phi*x) ((isUnit_of_mul_isUnit_left
        (show IsUnit (phi*(phi-1)) by rw [phi_id]; exact isUnit_one)).mul hu))
  · obtain ⟨a,b⟩ := x
    change ¬ 1 < b.natAbs at hb
    change a*a+a*b-b*b=1 ∨ a*a+a*b-b*b= -1 at hn
    have hs : -1 ≤ b ∧ b ≤ 1 := by omega
    have ha : -2 ≤ a ∧ a ≤ 2 := by
      have : b*b ≤ 1 := by nlinarith
      constructor <;> rcases hn with h|h <;> nlinarith [sq_nonneg (a+b)]
    obtain ⟨hb1,hb2⟩ := hs
    obtain ⟨ha1,ha2⟩ := ha
    interval_cases b <;> interval_cases a <;> norm_num at hn
    all_goals
      first
      | exact ⟨1,1,by tauto,by decide⟩
      | exact ⟨-1,1,by tauto,by decide⟩
      | exact ⟨phi,1,by tauto,by decide⟩
      | exact ⟨-phi,1,by tauto,by decide⟩
      | exact ⟨1,phi,by tauto,by decide⟩
      | exact ⟨-1,phi,by tauto,by decide⟩
      | exact ⟨phi,phi-1,by tauto,by decide⟩
      | exact ⟨-phi,phi-1,by tauto,by decide⟩
      | exact ⟨1,phi-1,by tauto,by decide⟩
      | exact ⟨-1,phi-1,by tauto,by decide⟩
termination_by x.im.natAbs

theorem unit_class {u : R} (hu : IsUnit u) :
    ∃ r z : R, (r=1 ∨ r= -1 ∨ r=phi ∨ r= -phi) ∧ u=r*z^2 :=
  unit_step u hu

end LargeFifteen.Golden
end

/- GoldenSigns -/
section
namespace LargeFifteen.Golden
open Real

private noncomputable def plus : R →ₐ[ℤ] ℝ :=
  QuadraticAlgebra.lift ⟨goldenRatio, by simp [←sq,goldenRatio_sq,add_comm]⟩

private noncomputable def minus : R →ₐ[ℤ] ℝ :=
  QuadraticAlgebra.lift ⟨goldenConj, by simp [←sq,goldenConj_sq,add_comm]⟩

private theorem non_zero (f : R →ₐ[ℤ] ℝ) {x : R} (hx : x≠0) : f x≠0 := by
  intro h
  have hh := congrArg f (QuadraticAlgebra.algebraMap_norm_eq_mul_star x)
  rw [map_mul,h,zero_mul,AlgHom.commutes] at hh
  apply norm_ne hx
  simpa using hh

private theorem phi_plus : plus phi = goldenRatio := by
  simp [plus,phi]

private theorem phi_minus : minus phi = goldenConj := by
  simp [minus,phi]

private theorem mapped (f : R →ₐ[ℤ] ℝ) {x d : R} (h : P x d)
    (h0 : x≠0) (h1 : x+A*d^2 ≠ 0) (h2 : x+B*d^2 ≠ 0) :
    0 < f x * f (x+A*d^2) * f (x+B*d^2) := by
  have m := IsSquare.nonneg (IsSquare.map f h)
  rw [map_mul,map_mul] at m
  exact m.lt_of_ne (mul_ne_zero (mul_ne_zero (non_zero f h0) (non_zero f h1))
    (non_zero f h2)).symm

private theorem signs {x d : R} (h : P x d) (h0 : x≠0) (h1 : x+A*d^2 ≠ 0) (h2 : x+B*d^2 ≠ 0) :
    0 < plus (x+A*d^2) ∧ 0 < minus (x+B*d^2) := by
  constructor
  · have ha : 0 < plus A := by
      norm_num [map_ofNat,A, delta, phi_plus]
      linarith [one_lt_goldenRatio]
    have hb : plus B < plus A := by
      norm_num [map_ofNat,A, B, delta, phi_plus]
      nlinarith [one_lt_goldenRatio, goldenRatio_sq]
    have hh := mapped plus h h0 h1 h2
    simp only [map_add,map_mul,map_pow] at hh ⊢
    by_contra! he
    have hle := (mul_le_mul_of_nonneg_right hb.le (sq_nonneg (plus d)))
    have hne := mul_nonneg ha.le (sq_nonneg (plus d))
    exact not_le.mpr hh (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg_of_nonpos_of_nonpos (by linarith) he) (by linarith))
  · have ha : 0 < minus B := by
      norm_num [map_ofNat,B, delta, phi_minus]
      linarith [goldenConj_neg]
    have hb : minus A < minus B := by
      norm_num [map_ofNat,A,B,delta,phi_minus]
      linarith [goldenConj_neg]
    have hh := mapped minus h h0 h1 h2
    simp only [map_add,map_mul,map_pow] at hh ⊢
    by_contra! he
    have hle := (mul_le_mul_of_nonneg_right hb.le (sq_nonneg (minus d)))
    have hne := mul_nonneg ha.le (sq_nonneg (minus d))
    exact not_le.mpr hh (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)) he)

private theorem class_pos (f : R →ₐ[ℤ] ℝ) {x k : R} (h : IsSquareClass x k)
    (hx : 0 < f x) : 0 < f k := by
  obtain ⟨z,hz⟩ := h
  rw [hz,map_mul,map_pow] at hx
  exact pos_of_mul_pos_left hx (sq_nonneg _)

private theorem small_pos (f : R →ₐ[ℤ] ℝ) {x : R} (h : Small x)
    (hx : 0 < f x) : IsSquareClass x 1 := by
  exact h.resolve_right (fun hk => by have := class_pos f hk hx; norm_num [map_ofNat] at this)

private theorem class_one {x : R} (h : IsSquareClass x 1) : IsSquare x := by
  obtain ⟨z,hz⟩ := h
  exact ⟨z,by rw [hz,one_mul,sq]⟩

theorem signs_main {x d : R} (h : P x d) (h0 : x≠0) (h1 : x+A*d^2 ≠ 0) (h2 : x+B*d^2 ≠ 0)
    (h0' : Small x) (h1' : Small (x+A*d^2)) (h2' : Small (x+B*d^2)) :
    IsSquare x ∧ IsSquare (x+A*d^2) ∧ IsSquare (x+B*d^2) := by
  obtain ⟨ha,hb⟩ := signs h h0 h1 h2
  have a := class_one (small_pos plus h1' ha)
  have b := class_one (small_pos minus h2' hb)
  have hb' := (b.map plus).nonneg
  have hx := pos_of_mul_pos_left (pos_of_mul_pos_left (mapped plus h h0 h1 h2) hb') ha.le
  exact ⟨class_one (small_pos plus h0' hx),a,b⟩

theorem signs_term {x d : R} (h : P x d) (h0 : x≠0) (h1 : x+A*d^2 ≠ 0) (h2 : x+B*d^2 ≠ 0)
    (h0' : IsSquareClass x (-phi) ∨ IsSquareClass x (3*phi))
    (h1' : Small (x+A*d^2) ∨ IsSquareClass (x+A*d^2) (-delta*phi) ∨ IsSquareClass (x+A*d^2) (3*delta*phi)) :
    IsSquareClass x (-phi) ∧ (IsSquareClass (x+A*d^2) 1 ∨ IsSquareClass (x+A*d^2) (3*delta*phi)) := by
  obtain ⟨ha,hb⟩ := signs h h0 h1 h2
  have ha' : IsSquareClass (x+A*d^2) 1 ∨ IsSquareClass (x+A*d^2) (3*delta*phi) := by
    rcases h1' with he|he|he
    · exact .inl (small_pos plus he ha)
    · have := class_pos plus he ha
      norm_num [map_ofNat,delta,phi_plus] at this
      nlinarith [one_lt_goldenRatio,goldenRatio_sq]
    · exact .inr he
  have hn : 0 ≤ minus (x+A*d^2) := by
    rcases ha' with he|⟨z,he⟩
    · exact ((class_one he).map minus).nonneg
    · rw [he,map_mul,map_pow]
      apply mul_nonneg _ (sq_nonneg _)
      norm_num [map_ofNat,delta,phi_minus]
      nlinarith [goldenConj_neg]
  have hx := pos_of_mul_pos_left (pos_of_mul_pos_left (mapped minus h h0 h1 h2) hb.le) hn
  refine ⟨h0'.resolve_right ?_,ha'⟩
  intro he
  have := class_pos minus he hx
  rw [map_mul,map_ofNat,phi_minus] at this
  exact not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos (by norm_num) goldenConj_neg.le) this

end LargeFifteen.Golden
end

/- GoldenThree -/
section
namespace LargeFifteen.Golden

private theorem divide_three {x : R} (h : red 3 x = 0) : (3:R) ∣ x := by
  change algebraMap ℤ R 3 ∣ x
  rw [QuadraticAlgebra.algebraMap_dvd_iff]
  have a := congrArg QuadraticAlgebra.re h
  have b := congrArg QuadraticAlgebra.im h
  rw [red_re,QuadraticAlgebra.re_zero,ZMod.intCast_zmod_eq_zero_iff_dvd] at a
  rw [red_im,QuadraticAlgebra.im_zero,ZMod.intCast_zmod_eq_zero_iff_dvd] at b
  exact ⟨a,b⟩

private theorem anisotropic (x y : Rn 3)
    (h : x^2+red 3 phi*y^2=0 ∨ red 3 delta*(x^2-red 3 phi*y^2)=0) :
    x=0 ∧ y=0 := by
  obtain ⟨a,b⟩ := x
  obtain ⟨c,d⟩ := y
  exact (by decide +kernel : ∀ a b c d : ZMod 3, let x : Rn 3 := ⟨a,b⟩
    let y : Rn 3 := ⟨c,d⟩
    x^2+red 3 phi*y^2=0 ∨ red 3 delta*(x^2-red 3 phi*y^2)=0 → x=0 ∧ y=0) a b c d h

private theorem term_three {x k : R} (hk : k=delta ∨ k=phi) (h : red 3 (k*x^2)=0) :
    (3:R) ∣ x := by
  apply divide_three
  rw [map_mul,map_pow] at h
  rcases hk with rfl|rfl
  · exact (anisotropic (red 3 x) 0 (.inr (by simpa using h))).1
  · exact (anisotropic 0 (red 3 x) (.inl (by simpa using h))).2

private theorem no_scaled {x y z k : R} (hz : z ≠ 0) (hk : k=delta ∨ k=phi)
    (h : x^2+phi*y^2=3*k*z^2 ∨ delta*(x^2-phi*y^2)=3*k*z^2) : False := by
  let _ := domain
  have h3 : (3:Rn 3)=0 := by decide
  have h0 : (3:R) ≠ 0 := by decide
  have hr : red 3 (3*k*z^2)=0 := by rw [map_mul,map_mul,map_ofNat,h3,zero_mul,zero_mul]
  have hd : red 3 x = 0 ∧ red 3 y = 0 := by
    apply anisotropic
    rcases h with h|h
    · rw [← h,map_add,map_mul,map_pow,map_pow] at hr
      exact .inl hr
    · rw [← h,map_mul,map_sub,map_mul,map_pow,map_pow] at hr
      exact .inr hr
  obtain ⟨a,rfl⟩ := divide_three hd.1
  obtain ⟨b,rfl⟩ := divide_three hd.2
  have hz3 : (3:R) ∣ z := by
    apply term_three hk
    rcases h with h|h
    · have e : k*z^2=3*(a^2+phi*b^2) := by
        apply mul_left_cancel₀ h0
        linear_combination -h
      rw [e,map_mul,map_ofNat,h3,zero_mul]
    · have e : k*z^2=3*(delta*(a^2-phi*b^2)) := by
        apply mul_left_cancel₀ h0
        linear_combination -h
      rw [e,map_mul,map_ofNat,h3,zero_mul]
  obtain ⟨c,rfl⟩ := hz3
  have hc : c ≠ 0 := right_ne_zero_of_mul hz
  have hn := norm_ne hc
  have hl : c.norm.natAbs < ((3:R)*c).norm.natAbs := by
    rw [map_mul,show (3:R).norm=9 by decide]
    omega
  refine no_scaled (x:=a) (y:=b) hc hk ?_
  rcases h with h|h
  · left
    apply mul_left_cancel₀ (pow_ne_zero 2 h0)
    linear_combination h
  · right
    apply mul_left_cancel₀ (pow_ne_zero 2 h0)
    linear_combination h
termination_by z.norm.natAbs

theorem no_three {x d : R} (hx : x≠0) (hd : d≠0) (h0 : IsSquareClass x (-phi))
    (h1 : IsSquareClass (x+A*d^2) 1 ∨ IsSquareClass (x+A*d^2) (3*delta*phi)) : False := by
  let _ := domain
  obtain ⟨u,rfl⟩ := h0
  rcases h1 with ⟨v,hv⟩|⟨v,hv⟩
  · unfold A at hv
    exact no_scaled (x:=v) (y:=u) (k:=delta) hd (.inl rfl) (.inl (by linear_combination -hv))
  · unfold A at hv
    have hu : (3:R) ∣ u := by
      apply term_three (k:=phi) (.inr rfl)
      rw [show phi*u^2=3*(delta*(d^2-phi*v^2)) by linear_combination -hv,
        map_mul,map_ofNat,show (3:Rn 3)=0 by decide,zero_mul]
    obtain ⟨a,rfl⟩ := hu
    have ha : a ≠ 0 := by intro e; rw [e] at hx; simp at hx
    refine no_scaled (x:=d) (y:=v) (k:=phi) ha (.inr rfl) (.inr ?_)
    apply mul_left_cancel₀ (by decide : (3:R)≠0)
    linear_combination hv

end LargeFifteen.Golden
end

/- GoldenClass -/
section
namespace LargeFifteen.Golden

section General
variable {T : Type} [CommRing T] [IsDomain T] [UniqueFactorizationMonoid T]

omit [IsDomain T] [UniqueFactorizationMonoid T] in
private theorem combine {x y u : T} (hx : x=1 ∨ x=u) (hy : y=1 ∨ y=u) :
    ∃ k z : T, (k=1 ∨ k=u) ∧ x*y=k*z^2 := by
  rcases hx with rfl|rfl
  · exact ⟨y,1,hy,by ring⟩
  rcases hy with rfl|rfl
  · exact ⟨x,1,.inr rfl,by ring⟩
  · exact ⟨1,y,.inl rfl,by ring⟩

private def Good (u v x : T) : Prop :=
  ∀ p : T, Prime p → ¬ p ∣ u → ¬ p ∣ v → multiplicity p x % 2=0

private def Extract (u v x : T) : Prop :=
  ∃ a b c z : T, IsUnit a ∧ (b=1 ∨ b=u) ∧ (c=1 ∨ c=v) ∧ x=a*b*c*z^2

private theorem good_left {u v x y : T} (h : Good u v (x*y)) (hc : IsRelPrime x y)
    (hxy : x*y ≠ 0) : Good u v x := by
  intro p hp hu hv
  by_cases hx : p ∣ x
  · have hy : ¬ p ∣ y := fun hy => hp.not_isUnit (hc hx hy)
    have hi := h p hp hu hv
    rwa [multiplicity_mul hp (.of_prime_left hp hxy),
      multiplicity_eq_zero_of_not_dvd hy,add_zero] at hi
  rw [multiplicity_eq_zero_of_not_dvd hx]

private theorem extract {u v : T} (hu : Prime u) (hv : Prime v) (x : T)
    (hx : x ≠ 0) (h : Good u v x) : Extract u v x := by
  induction x using UniqueFactorizationMonoid.induction_on_coprime with
  | h0 => contradiction
  | h1 hunit => exact ⟨_,1,1,1,hunit,.inl rfl,.inl rfl,by ring⟩
  | @hpr p i hp =>
    by_cases hi : i % 2 = 0
    · refine ⟨1,1,1,p^(i/2),isUnit_one,.inl rfl,.inl rfl,?_⟩
      rw [← pow_mul,show i/2*2=i by omega]; ring
    have hp' : p ∣ u ∨ p ∣ v := by
      by_contra! h'
      have H := h p hp h'.1 h'.2
      rw [multiplicity_pow_self_of_prime hp] at H
      contradiction
    have he : p^i=p*(p^(i/2))^2 := by
      rw [← pow_mul,← pow_succ',show i/2*2+1=i by omega]
    rcases hp' with hp'|hp'
    · obtain ⟨e,he'⟩ := (hp.irreducible.associated_of_dvd hu.irreducible hp').symm
      exact ⟨_,u,1,p^(i/2),e.isUnit,.inr rfl,.inl rfl,by rw [he,←he']; ring⟩
    · obtain ⟨e,he'⟩ := (hp.irreducible.associated_of_dvd hv.irreducible hp').symm
      exact ⟨_,1,v,p^(i/2),e.isUnit,.inl rfl,.inr rfl,by rw [he,←he']; ring⟩
  | @hcp x y hc ix iy =>
    obtain ⟨a,b,c,z,ha,hb,hc',he⟩ := ix (left_ne_zero_of_mul hx) (good_left h hc hx)
    rw [mul_comm] at h hx
    obtain ⟨e,f,g,w,hh,hf,hg,he'⟩ := iy (left_ne_zero_of_mul hx) (good_left h hc.symm hx)
    obtain ⟨b',s,hb',hs⟩ := combine hb hf
    obtain ⟨c',t,hc'',ht⟩ := combine hc' hg
    refine ⟨a*e,b',c',z*w*s*t,ha.mul hh,hb',hc'',?_⟩
    rw [he,he',show a*b*c*z^2*(e*f*g*w^2)=(a*e)*(b*f)*(c*g)*(z*w)^2 by ring,hs,ht]
    ring

private theorem pair {p a b k d : T} (hp : Prime p) (ha : a ≠ 0) (hb : b ≠ 0)
    (hk : ¬ p ∣ k) (hd : d ≠ 0) (he : a-b=k*d^2) :
    (multiplicity p a=multiplicity p b ∧ multiplicity p a ≤ 2*multiplicity p d) ∨
    (multiplicity p a=2*multiplicity p d ∧ 2*multiplicity p d ≤ multiplicity p b) ∨
    (multiplicity p b=2*multiplicity p d ∧ 2*multiplicity p d ≤ multiplicity p a) := by
  have hfa := FiniteMultiplicity.of_prime_left hp ha
  have hfb := FiniteMultiplicity.of_prime_left hp hb
  have hkd : k*d^2 ≠ 0 := mul_ne_zero (fun h => hk (h ▸ dvd_zero _)) (pow_ne_zero _ hd)
  have hfk := FiniteMultiplicity.of_prime_left hp hkd
  have val : multiplicity p (k*d^2) = 2*multiplicity p d := by
    rw [multiplicity_mul hp hfk, multiplicity_pow hp,multiplicity_eq_zero_of_not_dvd hk,zero_add]
  rcases lt_trichotomy (multiplicity p a) (multiplicity p b) with h|h|h
  · right; left
    have h' := multiplicity_sub_of_gt h hfa
    rw [show b-a= -1*(k*d^2) by linear_combination -he,
      multiplicity_mul hp (.of_prime_left hp (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) hkd)),
      multiplicity_of_isUnit_right isUnit_neg_one, val, zero_add] at h'
    omega
  · left
    have hh : p^(multiplicity p a) ∣ k*d^2 := by
      rw [← he]
      exact dvd_sub (pow_multiplicity_dvd _ _) (hfb.pow_dvd_iff_le_multiplicity.mpr h.le)
    have := hfk.le_multiplicity_of_pow_dvd hh
    omega
  · right; right
    have h' := multiplicity_sub_of_gt h hfb
    rw [he,val] at h'
    omega

private theorem orders {p a b c d k l n : T} (hp : Prime p)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hs : IsSquare (a*b*c))
    (hk : ¬ p ∣ k) (hl : ¬ p ∣ l) (hn : ¬ p ∣ n)
    (h1 : b-a=k*d^2) (h2 : c-a=l*d^2) (h3 : b-c=n*d^2) :
    multiplicity p a % 2=0 ∧ multiplicity p b % 2=0 ∧ multiplicity p c % 2=0 := by
  obtain ⟨z,hz⟩ := hs
  have h := congrArg (multiplicity p) hz
  rw [multiplicity_mul hp (.of_prime_left hp (mul_ne_zero (mul_ne_zero ha hb) hc)),
    multiplicity_mul hp (.of_prime_left hp (mul_ne_zero ha hb)),←sq,multiplicity_pow hp] at h
  by_cases hd : d=0
  · rw [hd,zero_pow (by decide),mul_zero,sub_eq_zero] at h1 h2
    rw [h1,h2] at h ⊢
    omega
  have v1 := pair hp hb ha hk hd h1
  have v2 := pair hp hc ha hl hd h2
  have v3 := pair hp hb hc hn hd h3
  omega

end General

private theorem good_coefficients {p : R} (hp : Prime p) (h2 : ¬ p ∣ 2)
    (h3 : ¬ p ∣ 3) (h5 : ¬ p ∣ delta) : ¬ p ∣ A ∧ ¬ p ∣ B ∧ ¬ p ∣ A-B := by
  have hA : ¬ p ∣ A := fun h => (hp.dvd_mul.mp h).elim h3 h5
  have hδ : delta^2=5 := by decide
  have hB : B*(delta+2)=A := by unfold A B; linear_combination -6*hδ
  have hAB : (A-B)*(3+delta)=2^2*A := by unfold A B; linear_combination 9*hδ
  refine ⟨hA,?_,?_⟩
  · intro h
    exact hA (hB ▸ dvd_mul_of_dvd_left h (delta+2))
  · intro h
    have hd : p ∣ 2^2*A := hAB ▸ dvd_mul_of_dvd_left h (3+delta)
    exact (hp.dvd_mul.mp hd).elim (fun t => h2 (hp.dvd_of_dvd_pow t)) hA

theorem squareclasses {x d : R} (h : P x d) (h0 : ¬ (2:R) ∣ x) (h1 : ¬ (2:R) ∣ x+A*d^2)
    (h2 : ¬ (2:R) ∣ x+B*d^2) : K x ∧ K (x+A*d^2) ∧ K (x+B*d^2) := by
  let _ := domain
  let _ := principal
  have hx : x ≠ 0 := fun e => h0 (e ▸ dvd_zero _)
  have hy : x+A*d^2 ≠ 0 := fun e => h1 (e ▸ dvd_zero _)
  have hz : x+B*d^2 ≠ 0 := fun e => h2 (e ▸ dvd_zero _)
  have hgood (p : R) (hp : Prime p) (hp3 : ¬ p ∣ 3) (hpδ : ¬ p ∣ delta) :
      multiplicity p x % 2=0 ∧ multiplicity p (x+A*d^2) % 2=0 ∧
        multiplicity p (x+B*d^2) % 2=0 := by
    by_cases hp2 : p ∣ 2
    · have ht := hp.irreducible.dvd_symm prime_two.irreducible hp2
      rw [multiplicity_eq_zero_of_not_dvd (fun H => h0 (ht.trans H)),
        multiplicity_eq_zero_of_not_dvd (fun H => h1 (ht.trans H)),
        multiplicity_eq_zero_of_not_dvd (fun H => h2 (ht.trans H))]
      decide
    obtain ⟨hA,hB,hAB⟩ := good_coefficients hp hp2 hp3 hpδ
    exact orders (d:=d) hp hx hy hz h hA hB hAB (by ring) (by ring) (by ring)
  have aux {y : R} (hn : y ≠ 0) (hg : Good 3 delta y) : K y := by
    obtain ⟨u,b,c,z,hu',hb,hc,he⟩ := extract prime_three prime_delta y hn hg
    obtain ⟨r,w,hr,hw⟩ := unit_class hu'
    exact ⟨r,b,c,w*z,hr,hb,hc,by rw [he,hw]; ring⟩
  exact ⟨aux hx (fun p hp u v => (hgood p hp u v).1),
    aux hy (fun p hp u v => (hgood p hp u v).2.1),
    aux hz (fun p hp u v => (hgood p hp u v).2.2)⟩

end LargeFifteen.Golden
end
