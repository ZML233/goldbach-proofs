import Conjectures.Bsd.LfunctionRational.Part01
import Conjectures.Bsd.LfunctionRational.Part12
import Conjectures.Bsd.LfunctionRational.Part20
import Conjectures.Bsd.LfunctionRational.Part57
import Conjectures.Bsd.LfunctionRational.Part80
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.NumberTheory.FLT.Polynomial
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-
Adapted from OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics.
-/

/- @MOD OAI.NumberTheory.RankCircuits.XL.EC.Astrolabe -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.EC

namespace Star

variable {R : Type*} [CommRing R]

def D (a b : R) := a*b*((b^5)^2-11*a^5*b^5-(a^5)^2)

def hForm (x y : R) := x^4-228*x^3*y+494*x^2*y^2+228*x*y^3+y^4
def gForm (x y : R) := x^6+522*x^5*y-10005*x^4*y^2-10005*x^2*y^4-522*x*y^5+y^6

def H (a b : R) := hForm (a^5) (b^5)
def G (a b : R) := gForm (a^5) (b^5)

lemma syzygy (a b : R) : (H a b)^3-(G a b)^2 = 1728*(D a b)^5 := by
  unfold H G D hForm gForm
  ring

lemma D_scale (t a b : R) : D (t*a) (t*b) = t^12 * D a b := by unfold D; ring

lemma H_scale (t a b : R) : H (t*a) (t*b) = t^20 * H a b := by
  unfold H hForm; ring

lemma G_scale (t a b : R) : G (t*a) (t*b) = t^30 * G a b := by
  unfold G gForm; ring

section
variable {S M : Type*} [CommRing S] [FunLike M R S] [RingHomClass M R S]
  (f : M) (a b : R)

lemma map_D : f (D a b) = D (f a) (f b) := by simp [D,map_ofNat]
lemma map_H : f (H a b) = H (f a) (f b) := by simp [H,hForm,map_ofNat]
lemma map_G : f (G a b) = G (f a) (f b) := by simp [G,gForm,map_ofNat]

end

open Reef

variable {F : Type*} [Field F] [CharZero F]

lemma no_base {a b : F} (d : D a b = 0) (h : H a b = 0) : a = 0 ∧ b = 0 := by
  have e : a^5*b^5*((b^5)^2-11*a^5*b^5-(a^5)^2) = 0 := by
    unfold D at d
    linear_combination a^4*b^4*d
  suffices a^5 = 0 ∧ b^5 = 0 by simpa using this
  unfold H hForm at h
  generalize a^5 = x, b^5 = y at *
  constructor <;> grind

open Polynomial in
lemma cover [IsAlgClosed F] (j : F) :
    ∃ x : F, D x 1 ≠ 0 ∧ (H x 1)^3 = j*(D x 1)^5 := by
  let p : F[X] := (H X 1)^3 - C j * (D X 1)^5
  have m (x : F) : aeval x p = (H x 1)^3-j*(D x 1)^5 := by
    unfold p
    rw [map_sub,map_pow,map_H,map_mul,map_pow,map_D]
    simp
  have n : p.degree ≠ 0 := by
    intro k
    have e (x : F) : (H x 1)^3-j*(D x 1)^5 = p.coeff 0 :=
      (m x).symm.trans ((congrArg _ (eq_C_of_degree_le_zero k.le)).trans (by simp))
    have v := e 0
    have w := e 1
    have z := e 2
    unfold H hForm D at v w z
    grind
  obtain ⟨x,h⟩ := IsAlgClosed.exists_aeval_eq_zero F p n
  rw [m,sub_eq_zero] at h
  refine ⟨x,fun d => one_ne_zero (no_base d ?_).2,h⟩
  simpa [d] using h

omit [CharZero F] in
private lemma fit [IsAlgClosed F] (u v h g : F)
    (ne : h^3-g^2 ≠ 0) (e : h^3*v^2 = u^3*g^2) :
    ∃ s : F, s^2*h = u ∧ s^3*g = v := by
  by_cases a : h = 0
  · have b : g ≠ 0 := by grind
    obtain ⟨s,k⟩ := IsAlgClosed.exists_pow_nat_eq (n := 3) (v/g) (by decide)
    exact ⟨s,by grind,(eq_div_iff b).mp k⟩
  obtain ⟨s,k⟩ := IsAlgClosed.exists_pow_nat_eq (n := 2) (u/h) (by decide)
  rw [eq_div_iff a] at k
  have r : s^3*g = v ∨ (-s)^3*g = v := by grind
  rcases r with r|r
  · exact ⟨_,k,r⟩
  · exact ⟨-s,by rwa [neg_sq],r⟩


structure Pose (E : WeierstrassCurve F) (a b : F) : Prop where
  h : H a b = -48 * E.a₄
  g : G a b = 864 * E.a₆

variable {E : WeierstrassCurve F} [E.IsShortNF]

variable {a b : F}

lemma Pose.disc (p : Pose E a b) : E.Δ = (D a b)^5 := by
  rw [E.Δ_of_isShortNF]
  grind [syzygy a b,p.h,p.g]

lemma Pose.ell (p : Pose E a b) (n : D a b ≠ 0) : E.IsElliptic :=
  ⟨isUnit_iff_ne_zero.mpr (p.disc.trans_ne (pow_ne_zero _ n))⟩

variable [E.IsElliptic]

lemma Pose.d (p : Pose E a b) : D a b ≠ 0 := by
  intro h
  exact edisc E (by rw [p.disc,h]; norm_num)

lemma Pose.j (p : Pose E a b) : E.j * (D a b)^5 = (H a b)^3 := by
  rw [← p.disc,jmul,p.h,E.c₄_of_isShortNF]

lemma pose [IsAlgClosed F] (E : WeierstrassCurve F) [E.IsShortNF] [E.IsElliptic] :
    ∃ a b, Pose E a b := by
  obtain ⟨x,n,y⟩ := cover E.j
  have sy := syzygy x 1
  obtain ⟨s,h,g⟩ := fit (-48 * E.a₄) (864 * E.a₆) (H x 1) (G x 1)
    (by rw [sy]; exact mul_ne_zero (by norm_num) (pow_ne_zero _ n))
    (by focus (rename_i _ri0 _ _ _ri3 _ri4; exact (Classical.byContradiction fun deny ↦ let _d0 := Kron.interpret 6 (Kron.push F (H x (OfNat.ofNat 1)) (Kron.push F E.a₆ (Kron.push F E.a₄ (Kron.push F (G x (OfNat.ofNat 1)) (Kron.push F E.j (Kron.push F (D x (OfNat.ofNat 1)) (Kron.fallback F))))))); have _d1 := _d0.add; have _d2 := Kron.Model.sub _d0; have _d3 := _d0.mul; have _d4 := Kron.Model.pow _d0; have _d5 := Kron.interpret_atom 6 (Kron.push F (H x (OfNat.ofNat 1)) (Kron.push F E.a₆ (Kron.push F E.a₄ (Kron.push F (G x (OfNat.ofNat 1)) (Kron.push F E.j (Kron.push F (D x (OfNat.ofNat 1)) (Kron.fallback F))))))); have _d6 := _d4 (H x (OfNat.ofNat 1)) (Kron.atom 0) Kron.Bin.one.plus (_d5 0 (Eq.refl true)); have _d7 := _d0.num; have _d8 := _d5 1 (Eq.refl true); have _d9 := _d0.neg; have _d10 := _d5 2 (Eq.refl true); have _d11 := _d4 (G x (OfNat.ofNat 1)) (Kron.atom 3) Kron.Bin.one.twice (_d5 3 (Eq.refl true)); have _d12 := _d7 16; have _d13 := _d3 E.j (Kron.atom 4); have _d14 := _d5 4 (Eq.refl true); have _d15 := _d4 E.a₄ (Kron.atom 2) Kron.Bin.one.plus _d10; have _d16 := _d4 E.a₆ (Kron.atom 1) Kron.Bin.one.twice _d8; have _d17 := _d4 (D x (OfNat.ofNat 1)) (Kron.atom 5) Kron.Bin.one.twice.plus (_d5 5 (Eq.refl true)); Wind.boom ((OfNat.ofNat 16 * G x (OfNat.ofNat 1) ^ 2 + -OfNat.ofNat 16 * H x (OfNat.ofNat 1) ^ 3) * (E.j * (OfNat.ofNat 4 * E.a₄ ^ OfNat.ofNat 3 + OfNat.ofNat 27 * E.a₆ ^ OfNat.ofNat 2) - OfNat.ofNat 6912 * E.a₄ ^ OfNat.ofNat 3) + ((OfNat.ofNat 432 * E.a₆ ^ 2 + OfNat.ofNat 64 * E.a₄ ^ 3) * E.j * (H x (OfNat.ofNat 1) ^ OfNat.ofNat 3 - G x (OfNat.ofNat 1) ^ OfNat.ofNat 2 - OfNat.ofNat 1728 * D x (OfNat.ofNat 1) ^ OfNat.ofNat 5) + (-OfNat.ofNat 746496 * E.a₆ ^ 2 + -OfNat.ofNat 110592 * E.a₄ ^ 3) * (H x (OfNat.ofNat 1) ^ OfNat.ofNat 3 - E.j * D x (OfNat.ofNat 1) ^ OfNat.ofNat 5))) (H x (OfNat.ofNat 1) ^ OfNat.ofNat 3 * (OfNat.ofNat 864 * E.a₆) ^ OfNat.ofNat 2 - (-OfNat.ofNat 48 * E.a₄) ^ OfNat.ofNat 3 * G x (OfNat.ofNat 1) ^ OfNat.ofNat 2) (Wind.eqSum ((OfNat.ofNat 16 * G x (OfNat.ofNat 1) ^ 2 + -OfNat.ofNat 16 * H x (OfNat.ofNat 1) ^ 3) * (E.j * (OfNat.ofNat 4 * E.a₄ ^ OfNat.ofNat 3 + OfNat.ofNat 27 * E.a₆ ^ OfNat.ofNat 2) - OfNat.ofNat 6912 * E.a₄ ^ OfNat.ofNat 3)) ((OfNat.ofNat 432 * E.a₆ ^ 2 + OfNat.ofNat 64 * E.a₄ ^ 3) * E.j * (H x (OfNat.ofNat 1) ^ OfNat.ofNat 3 - G x (OfNat.ofNat 1) ^ OfNat.ofNat 2 - OfNat.ofNat 1728 * D x (OfNat.ofNat 1) ^ OfNat.ofNat 5) + (-OfNat.ofNat 746496 * E.a₆ ^ 2 + -OfNat.ofNat 110592 * E.a₄ ^ 3) * (H x (OfNat.ofNat 1) ^ OfNat.ofNat 3 - E.j * D x (OfNat.ofNat 1) ^ OfNat.ofNat 5)) (Wind.eqScale (OfNat.ofNat 16 * G x (OfNat.ofNat 1) ^ 2 + -OfNat.ofNat 16 * H x (OfNat.ofNat 1) ^ 3) (E.j * (OfNat.ofNat 4 * E.a₄ ^ OfNat.ofNat 3 + OfNat.ofNat 27 * E.a₆ ^ OfNat.ofNat 2) - OfNat.ofNat 6912 * E.a₄ ^ OfNat.ofNat 3) (Wind.eqDifference (E.j * (OfNat.ofNat 4 * E.a₄ ^ OfNat.ofNat 3 + OfNat.ofNat 27 * E.a₆ ^ OfNat.ofNat 2)) (OfNat.ofNat 6912 * E.a₄ ^ OfNat.ofNat 3) (short_j E))) (Wind.eqSum ((OfNat.ofNat 432 * E.a₆ ^ 2 + OfNat.ofNat 64 * E.a₄ ^ 3) * E.j * (H x (OfNat.ofNat 1) ^ OfNat.ofNat 3 - G x (OfNat.ofNat 1) ^ OfNat.ofNat 2 - OfNat.ofNat 1728 * D x (OfNat.ofNat 1) ^ OfNat.ofNat 5)) ((-OfNat.ofNat 746496 * E.a₆ ^ 2 + -OfNat.ofNat 110592 * E.a₄ ^ 3) * (H x (OfNat.ofNat 1) ^ OfNat.ofNat 3 - E.j * D x (OfNat.ofNat 1) ^ OfNat.ofNat 5)) (Wind.eqScale ((OfNat.ofNat 432 * E.a₆ ^ 2 + OfNat.ofNat 64 * E.a₄ ^ 3) * E.j) (H x (OfNat.ofNat 1) ^ OfNat.ofNat 3 - G x (OfNat.ofNat 1) ^ OfNat.ofNat 2 - OfNat.ofNat 1728 * D x (OfNat.ofNat 1) ^ OfNat.ofNat 5) (Wind.eqDifference (H x (OfNat.ofNat 1) ^ OfNat.ofNat 3 - G x (OfNat.ofNat 1) ^ OfNat.ofNat 2) (OfNat.ofNat 1728 * D x (OfNat.ofNat 1) ^ OfNat.ofNat 5) sy)) (Wind.eqScale (-OfNat.ofNat 746496 * E.a₆ ^ 2 + -OfNat.ofNat 110592 * E.a₄ ^ 3) (H x (OfNat.ofNat 1) ^ OfNat.ofNat 3 - E.j * D x (OfNat.ofNat 1) ^ OfNat.ofNat 5) (Wind.eqDifference (H x (OfNat.ofNat 1) ^ OfNat.ofNat 3) (E.j * D x (OfNat.ofNat 1) ^ OfNat.ofNat 5) y)))) (Wind.neDifference (H x (OfNat.ofNat 1) ^ OfNat.ofNat 3 * (OfNat.ofNat 864 * E.a₆) ^ OfNat.ofNat 2) ((-OfNat.ofNat 48 * E.a₄) ^ OfNat.ofNat 3 * G x (OfNat.ofNat 1) ^ OfNat.ofNat 2) deny) (Kron.Model.finish _d0 (H x (OfNat.ofNat 1) ^ OfNat.ofNat 3 * (OfNat.ofNat 864 * E.a₆) ^ OfNat.ofNat 2 - (-OfNat.ofNat 48 * E.a₄) ^ OfNat.ofNat 3 * G x (OfNat.ofNat 1) ^ OfNat.ofNat 2 + ((OfNat.ofNat 16 * G x (OfNat.ofNat 1) ^ 2 + -OfNat.ofNat 16 * H x (OfNat.ofNat 1) ^ 3) * (E.j * (OfNat.ofNat 4 * E.a₄ ^ OfNat.ofNat 3 + OfNat.ofNat 27 * E.a₆ ^ OfNat.ofNat 2) - OfNat.ofNat 6912 * E.a₄ ^ OfNat.ofNat 3) + ((OfNat.ofNat 432 * E.a₆ ^ 2 + OfNat.ofNat 64 * E.a₄ ^ 3) * E.j * (H x (OfNat.ofNat 1) ^ OfNat.ofNat 3 - G x (OfNat.ofNat 1) ^ OfNat.ofNat 2 - OfNat.ofNat 1728 * D x (OfNat.ofNat 1) ^ OfNat.ofNat 5) + (-OfNat.ofNat 746496 * E.a₆ ^ 2 + -OfNat.ofNat 110592 * E.a₄ ^ 3) * (H x (OfNat.ofNat 1) ^ OfNat.ofNat 3 - E.j * D x (OfNat.ofNat 1) ^ OfNat.ofNat 5)))) (Kron.basic.add (Kron.basic.diff (Kron.basic.mul (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus) (Kron.basic.pow (Kron.basic.mul (Kron.basic.num 864) (Kron.atom 1)) Kron.Bin.one.twice)) (Kron.basic.mul (Kron.basic.pow (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 48)) (Kron.atom 2)) Kron.Bin.one.plus) (Kron.basic.pow (Kron.atom 3) Kron.Bin.one.twice))) (Kron.basic.add (Kron.basic.mul (Kron.basic.add (Kron.basic.mul (Kron.basic.num 16) (Kron.basic.pow (Kron.atom 3) Kron.Bin.one.twice)) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 16)) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus))) (Kron.basic.diff (Kron.basic.mul (Kron.atom 4) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 4) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.plus)) (Kron.basic.mul (Kron.basic.num 27) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice)))) (Kron.basic.mul (Kron.basic.num 6912) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.plus)))) (Kron.basic.add (Kron.basic.mul (Kron.basic.mul (Kron.basic.add (Kron.basic.mul (Kron.basic.num 432) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice)) (Kron.basic.mul (Kron.basic.num 64) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.plus))) (Kron.atom 4)) (Kron.basic.diff (Kron.basic.diff (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus) (Kron.basic.pow (Kron.atom 3) Kron.Bin.one.twice)) (Kron.basic.mul (Kron.basic.num 1728) (Kron.basic.pow (Kron.atom 5) Kron.Bin.one.twice.plus)))) (Kron.basic.mul (Kron.basic.add (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 746496)) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice)) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 110592)) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.plus))) (Kron.basic.diff (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus) (Kron.basic.mul (Kron.atom 4) (Kron.basic.pow (Kron.atom 5) Kron.Bin.one.twice.plus))))))) (OfNat.ofNat 0) (Kron.basic.num 0) (_d1 (H x (OfNat.ofNat 1) ^ OfNat.ofNat 3 * (OfNat.ofNat 864 * E.a₆) ^ OfNat.ofNat 2 - (-OfNat.ofNat 48 * E.a₄) ^ OfNat.ofNat 3 * G x (OfNat.ofNat 1) ^ OfNat.ofNat 2) (Kron.basic.diff (Kron.basic.mul (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus) (Kron.basic.pow (Kron.basic.mul (Kron.basic.num 864) (Kron.atom 1)) Kron.Bin.one.twice)) (Kron.basic.mul (Kron.basic.pow (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 48)) (Kron.atom 2)) Kron.Bin.one.plus) (Kron.basic.pow (Kron.atom 3) Kron.Bin.one.twice))) ((OfNat.ofNat 16 * G x (OfNat.ofNat 1) ^ 2 + -OfNat.ofNat 16 * H x (OfNat.ofNat 1) ^ 3) * (E.j * (OfNat.ofNat 4 * E.a₄ ^ OfNat.ofNat 3 + OfNat.ofNat 27 * E.a₆ ^ OfNat.ofNat 2) - OfNat.ofNat 6912 * E.a₄ ^ OfNat.ofNat 3) + ((OfNat.ofNat 432 * E.a₆ ^ 2 + OfNat.ofNat 64 * E.a₄ ^ 3) * E.j * (H x (OfNat.ofNat 1) ^ OfNat.ofNat 3 - G x (OfNat.ofNat 1) ^ OfNat.ofNat 2 - OfNat.ofNat 1728 * D x (OfNat.ofNat 1) ^ OfNat.ofNat 5) + (-OfNat.ofNat 746496 * E.a₆ ^ 2 + -OfNat.ofNat 110592 * E.a₄ ^ 3) * (H x (OfNat.ofNat 1) ^ OfNat.ofNat 3 - E.j * D x (OfNat.ofNat 1) ^ OfNat.ofNat 5))) (Kron.basic.add (Kron.basic.mul (Kron.basic.add (Kron.basic.mul (Kron.basic.num 16) (Kron.basic.pow (Kron.atom 3) Kron.Bin.one.twice)) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 16)) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus))) (Kron.basic.diff (Kron.basic.mul (Kron.atom 4) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 4) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.plus)) (Kron.basic.mul (Kron.basic.num 27) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice)))) (Kron.basic.mul (Kron.basic.num 6912) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.plus)))) (Kron.basic.add (Kron.basic.mul (Kron.basic.mul (Kron.basic.add (Kron.basic.mul (Kron.basic.num 432) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice)) (Kron.basic.mul (Kron.basic.num 64) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.plus))) (Kron.atom 4)) (Kron.basic.diff (Kron.basic.diff (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus) (Kron.basic.pow (Kron.atom 3) Kron.Bin.one.twice)) (Kron.basic.mul (Kron.basic.num 1728) (Kron.basic.pow (Kron.atom 5) Kron.Bin.one.twice.plus)))) (Kron.basic.mul (Kron.basic.add (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 746496)) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice)) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 110592)) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.plus))) (Kron.basic.diff (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus) (Kron.basic.mul (Kron.atom 4) (Kron.basic.pow (Kron.atom 5) Kron.Bin.one.twice.plus)))))) (_d2 (H x (OfNat.ofNat 1) ^ OfNat.ofNat 3 * (OfNat.ofNat 864 * E.a₆) ^ OfNat.ofNat 2) (Kron.basic.mul (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus) (Kron.basic.pow (Kron.basic.mul (Kron.basic.num 864) (Kron.atom 1)) Kron.Bin.one.twice)) ((-OfNat.ofNat 48 * E.a₄) ^ OfNat.ofNat 3 * G x (OfNat.ofNat 1) ^ OfNat.ofNat 2) (Kron.basic.mul (Kron.basic.pow (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 48)) (Kron.atom 2)) Kron.Bin.one.plus) (Kron.basic.pow (Kron.atom 3) Kron.Bin.one.twice)) (_d3 (H x (OfNat.ofNat 1) ^ OfNat.ofNat 3) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus) ((OfNat.ofNat 864 * E.a₆) ^ OfNat.ofNat 2) (Kron.basic.pow (Kron.basic.mul (Kron.basic.num 864) (Kron.atom 1)) Kron.Bin.one.twice) _d6 (_d4 (OfNat.ofNat 864 * E.a₆) (Kron.basic.mul (Kron.basic.num 864) (Kron.atom 1)) Kron.Bin.one.twice (_d3 (OfNat.ofNat 864) (Kron.basic.num 864) E.a₆ (Kron.atom 1) (_d7 864) _d8))) (_d3 ((-OfNat.ofNat 48 * E.a₄) ^ OfNat.ofNat 3) (Kron.basic.pow (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 48)) (Kron.atom 2)) Kron.Bin.one.plus) (G x (OfNat.ofNat 1) ^ OfNat.ofNat 2) (Kron.basic.pow (Kron.atom 3) Kron.Bin.one.twice) (_d4 (-OfNat.ofNat 48 * E.a₄) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 48)) (Kron.atom 2)) Kron.Bin.one.plus (_d3 (-OfNat.ofNat 48) (Kron.basic.neg (Kron.basic.num 48)) E.a₄ (Kron.atom 2) (_d9 (OfNat.ofNat 48) (Kron.basic.num 48) (_d7 48)) _d10)) _d11)) (_d1 ((OfNat.ofNat 16 * G x (OfNat.ofNat 1) ^ 2 + -OfNat.ofNat 16 * H x (OfNat.ofNat 1) ^ 3) * (E.j * (OfNat.ofNat 4 * E.a₄ ^ OfNat.ofNat 3 + OfNat.ofNat 27 * E.a₆ ^ OfNat.ofNat 2) - OfNat.ofNat 6912 * E.a₄ ^ OfNat.ofNat 3)) (Kron.basic.mul (Kron.basic.add (Kron.basic.mul (Kron.basic.num 16) (Kron.basic.pow (Kron.atom 3) Kron.Bin.one.twice)) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 16)) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus))) (Kron.basic.diff (Kron.basic.mul (Kron.atom 4) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 4) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.plus)) (Kron.basic.mul (Kron.basic.num 27) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice)))) (Kron.basic.mul (Kron.basic.num 6912) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.plus)))) ((OfNat.ofNat 432 * E.a₆ ^ 2 + OfNat.ofNat 64 * E.a₄ ^ 3) * E.j * (H x (OfNat.ofNat 1) ^ OfNat.ofNat 3 - G x (OfNat.ofNat 1) ^ OfNat.ofNat 2 - OfNat.ofNat 1728 * D x (OfNat.ofNat 1) ^ OfNat.ofNat 5) + (-OfNat.ofNat 746496 * E.a₆ ^ 2 + -OfNat.ofNat 110592 * E.a₄ ^ 3) * (H x (OfNat.ofNat 1) ^ OfNat.ofNat 3 - E.j * D x (OfNat.ofNat 1) ^ OfNat.ofNat 5)) (Kron.basic.add (Kron.basic.mul (Kron.basic.mul (Kron.basic.add (Kron.basic.mul (Kron.basic.num 432) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice)) (Kron.basic.mul (Kron.basic.num 64) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.plus))) (Kron.atom 4)) (Kron.basic.diff (Kron.basic.diff (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus) (Kron.basic.pow (Kron.atom 3) Kron.Bin.one.twice)) (Kron.basic.mul (Kron.basic.num 1728) (Kron.basic.pow (Kron.atom 5) Kron.Bin.one.twice.plus)))) (Kron.basic.mul (Kron.basic.add (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 746496)) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice)) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 110592)) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.plus))) (Kron.basic.diff (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus) (Kron.basic.mul (Kron.atom 4) (Kron.basic.pow (Kron.atom 5) Kron.Bin.one.twice.plus))))) (_d3 (OfNat.ofNat 16 * G x (OfNat.ofNat 1) ^ 2 + -OfNat.ofNat 16 * H x (OfNat.ofNat 1) ^ 3) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 16) (Kron.basic.pow (Kron.atom 3) Kron.Bin.one.twice)) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 16)) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus))) (E.j * (OfNat.ofNat 4 * E.a₄ ^ OfNat.ofNat 3 + OfNat.ofNat 27 * E.a₆ ^ OfNat.ofNat 2) - OfNat.ofNat 6912 * E.a₄ ^ OfNat.ofNat 3) (Kron.basic.diff (Kron.basic.mul (Kron.atom 4) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 4) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.plus)) (Kron.basic.mul (Kron.basic.num 27) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice)))) (Kron.basic.mul (Kron.basic.num 6912) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.plus))) (_d1 (OfNat.ofNat 16 * G x (OfNat.ofNat 1) ^ 2) (Kron.basic.mul (Kron.basic.num 16) (Kron.basic.pow (Kron.atom 3) Kron.Bin.one.twice)) (-OfNat.ofNat 16 * H x (OfNat.ofNat 1) ^ 3) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 16)) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus)) (_d3 (OfNat.ofNat 16) (Kron.basic.num 16) (G x (OfNat.ofNat 1) ^ 2) (Kron.basic.pow (Kron.atom 3) Kron.Bin.one.twice) _d12 _d11) (_d3 (-OfNat.ofNat 16) (Kron.basic.neg (Kron.basic.num 16)) (H x (OfNat.ofNat 1) ^ 3) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus) (_d9 (OfNat.ofNat 16) (Kron.basic.num 16) _d12) _d6)) (_d2 (E.j * (OfNat.ofNat 4 * E.a₄ ^ OfNat.ofNat 3 + OfNat.ofNat 27 * E.a₆ ^ OfNat.ofNat 2)) (Kron.basic.mul (Kron.atom 4) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 4) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.plus)) (Kron.basic.mul (Kron.basic.num 27) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice)))) (OfNat.ofNat 6912 * E.a₄ ^ OfNat.ofNat 3) (Kron.basic.mul (Kron.basic.num 6912) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.plus)) (_d13 (OfNat.ofNat 4 * E.a₄ ^ OfNat.ofNat 3 + OfNat.ofNat 27 * E.a₆ ^ OfNat.ofNat 2) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 4) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.plus)) (Kron.basic.mul (Kron.basic.num 27) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice))) _d14 (_d1 (OfNat.ofNat 4 * E.a₄ ^ OfNat.ofNat 3) (Kron.basic.mul (Kron.basic.num 4) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.plus)) (OfNat.ofNat 27 * E.a₆ ^ OfNat.ofNat 2) (Kron.basic.mul (Kron.basic.num 27) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice)) (_d3 (OfNat.ofNat 4) (Kron.basic.num 4) (E.a₄ ^ OfNat.ofNat 3) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.plus) (_d7 4) _d15) (_d3 (OfNat.ofNat 27) (Kron.basic.num 27) (E.a₆ ^ OfNat.ofNat 2) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice) (_d7 27) _d16))) (_d3 (OfNat.ofNat 6912) (Kron.basic.num 6912) (E.a₄ ^ OfNat.ofNat 3) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.plus) (_d7 6912) _d15))) (_d1 ((OfNat.ofNat 432 * E.a₆ ^ 2 + OfNat.ofNat 64 * E.a₄ ^ 3) * E.j * (H x (OfNat.ofNat 1) ^ OfNat.ofNat 3 - G x (OfNat.ofNat 1) ^ OfNat.ofNat 2 - OfNat.ofNat 1728 * D x (OfNat.ofNat 1) ^ OfNat.ofNat 5)) (Kron.basic.mul (Kron.basic.mul (Kron.basic.add (Kron.basic.mul (Kron.basic.num 432) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice)) (Kron.basic.mul (Kron.basic.num 64) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.plus))) (Kron.atom 4)) (Kron.basic.diff (Kron.basic.diff (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus) (Kron.basic.pow (Kron.atom 3) Kron.Bin.one.twice)) (Kron.basic.mul (Kron.basic.num 1728) (Kron.basic.pow (Kron.atom 5) Kron.Bin.one.twice.plus)))) ((-OfNat.ofNat 746496 * E.a₆ ^ 2 + -OfNat.ofNat 110592 * E.a₄ ^ 3) * (H x (OfNat.ofNat 1) ^ OfNat.ofNat 3 - E.j * D x (OfNat.ofNat 1) ^ OfNat.ofNat 5)) (Kron.basic.mul (Kron.basic.add (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 746496)) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice)) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 110592)) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.plus))) (Kron.basic.diff (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus) (Kron.basic.mul (Kron.atom 4) (Kron.basic.pow (Kron.atom 5) Kron.Bin.one.twice.plus)))) (_d3 ((OfNat.ofNat 432 * E.a₆ ^ 2 + OfNat.ofNat 64 * E.a₄ ^ 3) * E.j) (Kron.basic.mul (Kron.basic.add (Kron.basic.mul (Kron.basic.num 432) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice)) (Kron.basic.mul (Kron.basic.num 64) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.plus))) (Kron.atom 4)) (H x (OfNat.ofNat 1) ^ OfNat.ofNat 3 - G x (OfNat.ofNat 1) ^ OfNat.ofNat 2 - OfNat.ofNat 1728 * D x (OfNat.ofNat 1) ^ OfNat.ofNat 5) (Kron.basic.diff (Kron.basic.diff (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus) (Kron.basic.pow (Kron.atom 3) Kron.Bin.one.twice)) (Kron.basic.mul (Kron.basic.num 1728) (Kron.basic.pow (Kron.atom 5) Kron.Bin.one.twice.plus))) (_d3 (OfNat.ofNat 432 * E.a₆ ^ 2 + OfNat.ofNat 64 * E.a₄ ^ 3) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 432) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice)) (Kron.basic.mul (Kron.basic.num 64) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.plus))) E.j (Kron.atom 4) (_d1 (OfNat.ofNat 432 * E.a₆ ^ 2) (Kron.basic.mul (Kron.basic.num 432) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice)) (OfNat.ofNat 64 * E.a₄ ^ 3) (Kron.basic.mul (Kron.basic.num 64) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.plus)) (_d3 (OfNat.ofNat 432) (Kron.basic.num 432) (E.a₆ ^ 2) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice) (_d7 432) _d16) (_d3 (OfNat.ofNat 64) (Kron.basic.num 64) (E.a₄ ^ 3) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.plus) (_d7 64) _d15)) _d14) (_d2 (H x (OfNat.ofNat 1) ^ OfNat.ofNat 3 - G x (OfNat.ofNat 1) ^ OfNat.ofNat 2) (Kron.basic.diff (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus) (Kron.basic.pow (Kron.atom 3) Kron.Bin.one.twice)) (OfNat.ofNat 1728 * D x (OfNat.ofNat 1) ^ OfNat.ofNat 5) (Kron.basic.mul (Kron.basic.num 1728) (Kron.basic.pow (Kron.atom 5) Kron.Bin.one.twice.plus)) (_d2 (H x (OfNat.ofNat 1) ^ OfNat.ofNat 3) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus) (G x (OfNat.ofNat 1) ^ OfNat.ofNat 2) (Kron.basic.pow (Kron.atom 3) Kron.Bin.one.twice) _d6 _d11) (_d3 (OfNat.ofNat 1728) (Kron.basic.num 1728) (D x (OfNat.ofNat 1) ^ OfNat.ofNat 5) (Kron.basic.pow (Kron.atom 5) Kron.Bin.one.twice.plus) (_d7 1728) _d17))) (_d3 (-OfNat.ofNat 746496 * E.a₆ ^ 2 + -OfNat.ofNat 110592 * E.a₄ ^ 3) (Kron.basic.add (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 746496)) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice)) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 110592)) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.plus))) (H x (OfNat.ofNat 1) ^ OfNat.ofNat 3 - E.j * D x (OfNat.ofNat 1) ^ OfNat.ofNat 5) (Kron.basic.diff (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus) (Kron.basic.mul (Kron.atom 4) (Kron.basic.pow (Kron.atom 5) Kron.Bin.one.twice.plus))) (_d1 (-OfNat.ofNat 746496 * E.a₆ ^ 2) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 746496)) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice)) (-OfNat.ofNat 110592 * E.a₄ ^ 3) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 110592)) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.plus)) (_d3 (-OfNat.ofNat 746496) (Kron.basic.neg (Kron.basic.num 746496)) (E.a₆ ^ 2) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice) (_d9 (OfNat.ofNat 746496) (Kron.basic.num 746496) (_d7 746496)) _d16) (_d3 (-OfNat.ofNat 110592) (Kron.basic.neg (Kron.basic.num 110592)) (E.a₄ ^ 3) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.plus) (_d9 (OfNat.ofNat 110592) (Kron.basic.num 110592) (_d7 110592)) _d15)) (_d2 (H x (OfNat.ofNat 1) ^ OfNat.ofNat 3) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus) (E.j * D x (OfNat.ofNat 1) ^ OfNat.ofNat 5) (Kron.basic.mul (Kron.atom 4) (Kron.basic.pow (Kron.atom 5) Kron.Bin.one.twice.plus)) _d6 (_d13 (D x (OfNat.ofNat 1) ^ OfNat.ofNat 5) (Kron.basic.pow (Kron.atom 5) Kron.Bin.one.twice.plus) _d14 _d17)))))) (Kron.Model.zero _d0) (Eq.refl true)))))
  obtain ⟨t,rfl⟩ := IsAlgClosed.exists_pow_nat_eq (n := 10) s (by decide)
  rw [← pow_mul] at h g
  exact ⟨t*x,t*1,(H_scale ..).trans h,(G_scale ..).trans g⟩



def hop (a b : R) :=
  a^9*b-a^8*b^2+2*a^7*b^3-3*a^6*b^4+5*a^5*b^5+3*a^4*b^6+2*a^3*b^7+a^2*b^8+a*b^9

lemma hop_mul (a b : R) : hop a b * (b^2-a*b-a^2) = D a b := by
  unfold hop D; ring

def slot (a b : R) :=
  a^10-12*a^9*b+24*a^8*b^2-36*a^7*b^3+60*a^6*b^4-30*a^5*b^5+24*a^4*b^6+12*a^3*b^7+12*a^2*b^8+b^10

def slotY (a b : R) :=
  hop a b * (a^5-3*a^4*b+4*a^3*b^2-2*a^2*b^3+a*b^4)

lemma jump_y (a b : F) :
    (slotY a b / 2)^2 = (slot a b / 12)^3+
      (H a b / -48)*(slot a b / 12)+(G a b / 864) := by
  field_simp
  unfold slotY hop slot H hForm G gForm
  ring

lemma jump_x (a b : F) :
    Twice (H a b / -48) (G a b / 864) (slot a b / 12) (slot a b / 12 + hop a b) ∧
    Twice (H a b / -48) (G a b / 864) (slot a b / 12 + hop a b) (slot a b / 12) := by
  constructor <;>
    unfold Twice <;>
    field_simp <;>
    unfold hop slot H hForm G gForm <;>
    ring

def dex (P : Pt E) := (2 • P).x-P.x

lemma Pose.jump (p : Pose E a b) :
    ∃ P : Pt E, P ≠ 0 ∧ 5 • P = 0 ∧ dex P = hop a b := by
  have n : hop a b ≠ 0 := left_ne_zero_of_mul ((hop_mul a b).trans_ne p.d)
  have ah : H a b / -48 = E.a₄ := by rw [p.h]; field_simp
  have bg : G a b / 864 = E.a₆ := by rw [p.g]; field_simp
  have t := jump_x a b
  have y := jump_y a b
  rw [ah,bg] at t y
  let P := Pt.mk E (slot a b / 12) (slotY a b / 2) (by simpa)
  have ne : P ≠ 0 := Pt.mk_ne _ _ _ _
  change Twice _ _ P.x (P.x + hop a b) ∧ Twice _ _ (P.x+hop a b) P.x at t
  exact ⟨P,ne,five_of_turn ne (by simpa) t.1 t.2,by
    rw [dex,(of_twice ne t.1).2]; abel⟩

omit [CharZero F] [E.IsShortNF] [E.IsElliptic] in
lemma Pose.spin (p : Pose E a b) {z : F} (r : z^5 = 1) :
    Pose E (a*z) b :=
  ⟨(by simpa [H,mul_pow,r] using p.h), (by simpa [G,mul_pow,r] using p.g)⟩

lemma Pose.rotor (p : Pose E a b) {z : F} (r : z^5 = 1) :
    ∃ P : Pt E, P ≠ 0 ∧ 5 • P = 0 ∧
      dex P * (b^2-a*b*z-a^2*z^2) = D a b * z := by
  obtain ⟨P,n,t,x⟩ := (p.spin r).jump
  refine ⟨P,n,t,?_⟩
  rw [x,← mul_pow, mul_right_comm a b,hop_mul]
  unfold D
  rw [mul_pow,r,mul_one]
  ring

lemma Pose.a_ne (p : Pose E a b) : a ≠ 0 := fun e => p.d (by simp [e,D])
lemma Pose.b_ne (p : Pose E a b) : b ≠ 0 := fun e => p.d (by simp [e,D])
end Star
end OAI.NumberTheory.RankCircuits.XL.EC
end
end
end


/- @MOD OAI.NumberTheory.RankCircuits.XL.EC.Compass -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.EC

namespace Star

open Polynomial

variable {K L : Type} [Field K] [Field L]



def determinant (a b : K[X]) := a*(derivative b)-b*(derivative a)

structure Track (A B : K[X]) where
  a : K[X]
  b : K[X]
  straight : derivative ((derivative a)) = 0
  level : derivative ((derivative b)) = 0
  unit : IsUnit (determinant a b)
  h : H a b = -48*A
  g : G a b = 864*B

def Track.map {A B : K[X]} (t : Track A B) (f : K →+* L) :
    Track (A.map f) (B.map f) where
  a := t.a.map f
  b := t.b.map f
  straight := by rw [derivative_map,derivative_map,t.straight,Polynomial.map_zero]
  level := by rw [derivative_map,derivative_map,t.level,Polynomial.map_zero]
  unit := by
    unfold determinant
    rw [derivative_map,derivative_map,← Polynomial.map_mul,← Polynomial.map_mul,
      ← Polynomial.map_sub]
    exact t.unit.map (mapRingHom f)
  h := by
    simpa only [map_H,map_mul,map_neg,map_ofNat] using! congrArg (mapRingHom f) t.h
  g := by
    simpa only [map_G,map_mul,map_ofNat] using! congrArg (mapRingHom f) t.g

lemma polar (a b : K[X]) (ha : derivative ((derivative a)) = 0) (hb : derivative ((derivative b)) = 0) :
    12*D a b*derivative (derivative (D a b))-11*(derivative (D a b))^2 =
      -11*(determinant a b)^2*H a b := by
  unfold D determinant H hForm
  simp [derivative_mul,derivative_pow,map_ofNat,ha,hb]
  ring

private lemma helm (a b : K[X]) :
    12*D a b*derivative (H a b)-20*derivative (D a b)*H a b = 20*determinant a b*G a b := by
  unfold D determinant H hForm G gForm
  simp [derivative_mul,derivative_pow,map_ofNat]
  ring

private lemma tiller (a b : K[X]) :
    12*D a b*derivative (G a b)-30*derivative (D a b)*G a b = 30*determinant a b*(H a b)^2 := by
  unfold D determinant H hForm G gForm
  simp [derivative_mul,derivative_pow,map_ofNat]
  ring

section
variable [CharZero K]

private abbrev base := (Rat.castHom K).fieldRange


private def jets : ℕ → Subring K[X]
  | 0 => base.toSubring.comap (evalRingHom 0)
  | n+1 => {
      carrier := {p | p ∈ jets n ∧ (derivative p) ∈ jets n}
      zero_mem' := ⟨zero_mem _,by rw [map_zero]; exact zero_mem _⟩
      one_mem' := ⟨one_mem _,by rw [derivative_one]; exact zero_mem _⟩
/- -/ add_mem' := fun a b => ⟨add_mem a.1 b.1,by rw [map_add]; exact add_mem a.2 b.2⟩
      neg_mem' := fun a => ⟨neg_mem a.1,by rw [map_neg]; exact neg_mem a.2⟩
      mul_mem' := fun a b => ⟨mul_mem a.1 b.1,by
        rw [derivative_mul]
        exact add_mem (mul_mem a.2 b.1) (mul_mem a.1 b.2)⟩
    }

variable {p q : K[X]} {n : ℕ}

private lemma jets_zero : p ∈ jets 0 ↔ p.eval 0 ∈ base := Iff.rfl

private lemma jets_succ : p ∈ jets (n+1) ↔ p ∈ jets n ∧ (derivative p) ∈ jets n := Iff.rfl

private lemma clear {x y : K} (n : x ≠ 0) (h : x ∈ base) (m : y*x ∈ base) : y ∈ base :=
  (mul_div_cancel_right₀ y n) ▸ base.div_mem m h

private lemma peel (hp : p.eval 0 ≠ 0) (h : p ∈ jets n) (m : p*q ∈ jets n) : q ∈ jets n := by
  induction n generalizing q with
  | zero =>
    rw [jets_zero] at *
    rw [eval_mul,mul_comm] at m
    exact clear hp h m
  | succ n ih =>
    rw [jets_succ] at *
    have t := ih h.1 m.1
    refine ⟨t,ih h.1 ?_⟩
    rw [← add_sub_cancel_left ((derivative p)*q) (p*(derivative q)), ← derivative_mul]
    exact sub_mem m.2 (mul_mem h.2 t)

private lemma jet_coeff (hp : p ∈ jets n) : p.coeff n ∈ base := by
  induction n generalizing p with
  | zero => rw [coeff_zero_eq_eval_zero]; exact jets_zero.mp hp
  | succ n ih =>
    have t := ih (jets_succ.mp hp).2
    rw [coeff_derivative] at t
    exact clear (by exact_mod_cast Nat.succ_ne_zero n) (add_mem (natCast_mem ..) (one_mem _)) t

private lemma slip (hp : ∀ n, p ∈ jets n) :
    ∃ A : ℚ[X], A.map (Rat.castHom K) = p :=
  (mem_lifts p).mp ((lifts_iff_coeff_lifts p).mpr (fun n => jet_coeff (hp n)))

private lemma navigate (a b v : K[X]) (c : K)
    (ha : derivative ((derivative a)) = 0) (hb : derivative ((derivative b)) = 0)
    (nc : c ≠ 0) (det : determinant a b = C c)
    (d : D a b = C c * v)
    (v0 : v.eval 0 = 1) (w0 : ((derivative v)).eval 0 = 0)
    (h0 : (H a b).eval 0 ∈ base) (g0 : (G a b).eval 0 ∈ base) (n : ℕ) :
    v ∈ jets n ∧ (derivative v) ∈ jets n ∧ H a b ∈ jets n ∧ G a b ∈ jets n := by
  have pv := polar a b ha hb
  have ph := helm a b
  have pg := tiller a b
  simp only [det,d,derivative_C_mul] at pv ph pg
  induction n with
  | zero =>
    simp only [jets_zero,v0,w0]
    exact ⟨one_mem _,zero_mem _,h0,g0⟩
  | succ n ih =>
    obtain ⟨u,w,h,g⟩ := ih
    have e : (12*v).eval 0 ≠ 0 := by simp [v0]
    have k : 12*v ∈ jets n := mul_mem (ofNat_mem ..) u
    have ne : C c ≠ 0 := C_ne_zero.mpr nc
    simp only [jets_succ]
    refine ⟨⟨u,w⟩,⟨w,peel e k ?_⟩,⟨h,peel e k ?_⟩,⟨g,peel e k ?_⟩⟩
    · rw [show 12*v*derivative ((derivative v)) = 11 * (((derivative v))^2 - H a b) by focus (rename_i _ri0 _; exact (Classical.byContradiction fun deny ↦ have _d0 := Wind.neMul (DFunLike.coe C c); let _d1 := Kron.interpret 5 (Kron.push K[X] (DFunLike.coe C c) (Kron.push K[X] v (Kron.push K[X] (DFunLike.coe derivative (DFunLike.coe derivative v)) (Kron.push K[X] (DFunLike.coe derivative v) (Kron.push K[X] (H a b) (Kron.fallback K[X])))))); have _d2 := _d1.mul; have _d3 := _d2 (DFunLike.coe C c) (Kron.atom 0); have _d4 := Kron.interpret_atom 5 (Kron.push K[X] (DFunLike.coe C c) (Kron.push K[X] v (Kron.push K[X] (DFunLike.coe derivative (DFunLike.coe derivative v)) (Kron.push K[X] (DFunLike.coe derivative v) (Kron.push K[X] (H a b) (Kron.fallback K[X])))))); have _d5 := _d4 0 (Eq.refl true); have _d6 := Kron.Model.sub _d1; have _d7 := _d2 (OfNat.ofNat 12) (Kron.basic.num 12); have _d8 := _d1.num; have _d9 := _d8 12; have _d10 := _d4 1 (Eq.refl true); have _d11 := _d4 2 (Eq.refl true); have _d12 := _d2 (OfNat.ofNat 11) (Kron.basic.num 11); have _d13 := _d8 11; have _d14 := Kron.Model.pow _d1; have _d15 := _d4 3 (Eq.refl true); have _d16 := _d4 4 (Eq.refl true); have _d17 := _d1.neg; Wind.boom (-OfNat.ofNat 1 * (OfNat.ofNat 12 * (DFunLike.coe C c * v) * (DFunLike.coe C c * DFunLike.coe derivative (DFunLike.coe derivative v)) - OfNat.ofNat 11 * (DFunLike.coe C c * DFunLike.coe derivative v) ^ OfNat.ofNat 2 - -OfNat.ofNat 11 * DFunLike.coe C c ^ OfNat.ofNat 2 * H a b)) (DFunLike.coe C c * (DFunLike.coe C c * (OfNat.ofNat 12 * v * DFunLike.coe derivative (DFunLike.coe derivative v) - OfNat.ofNat 11 * (DFunLike.coe derivative v ^ OfNat.ofNat 2 - H a b)))) (Wind.eqScale (-OfNat.ofNat 1) (OfNat.ofNat 12 * (DFunLike.coe C c * v) * (DFunLike.coe C c * DFunLike.coe derivative (DFunLike.coe derivative v)) - OfNat.ofNat 11 * (DFunLike.coe C c * DFunLike.coe derivative v) ^ OfNat.ofNat 2 - -OfNat.ofNat 11 * DFunLike.coe C c ^ OfNat.ofNat 2 * H a b) (Wind.eqDifference (OfNat.ofNat 12 * (DFunLike.coe C c * v) * (DFunLike.coe C c * DFunLike.coe derivative (DFunLike.coe derivative v)) - OfNat.ofNat 11 * (DFunLike.coe C c * DFunLike.coe derivative v) ^ OfNat.ofNat 2) (-OfNat.ofNat 11 * DFunLike.coe C c ^ OfNat.ofNat 2 * H a b) pv)) (_d0 (DFunLike.coe C c * (OfNat.ofNat 12 * v * DFunLike.coe derivative (DFunLike.coe derivative v) - OfNat.ofNat 11 * (DFunLike.coe derivative v ^ OfNat.ofNat 2 - H a b))) ne (_d0 (OfNat.ofNat 12 * v * DFunLike.coe derivative (DFunLike.coe derivative v) - OfNat.ofNat 11 * (DFunLike.coe derivative v ^ OfNat.ofNat 2 - H a b)) ne (Wind.neDifference (OfNat.ofNat 12 * v * DFunLike.coe derivative (DFunLike.coe derivative v)) (OfNat.ofNat 11 * (DFunLike.coe derivative v ^ OfNat.ofNat 2 - H a b)) deny))) (Kron.Model.finish _d1 (DFunLike.coe C c * (DFunLike.coe C c * (OfNat.ofNat 12 * v * DFunLike.coe derivative (DFunLike.coe derivative v) - OfNat.ofNat 11 * (DFunLike.coe derivative v ^ OfNat.ofNat 2 - H a b))) + -OfNat.ofNat 1 * (OfNat.ofNat 12 * (DFunLike.coe C c * v) * (DFunLike.coe C c * DFunLike.coe derivative (DFunLike.coe derivative v)) - OfNat.ofNat 11 * (DFunLike.coe C c * DFunLike.coe derivative v) ^ OfNat.ofNat 2 - -OfNat.ofNat 11 * DFunLike.coe C c ^ OfNat.ofNat 2 * H a b)) (Kron.basic.add (Kron.basic.mul (Kron.atom 0) (Kron.basic.mul (Kron.atom 0) (Kron.basic.diff (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 12) (Kron.atom 1)) (Kron.atom 2)) (Kron.basic.mul (Kron.basic.num 11) (Kron.basic.diff (Kron.basic.pow (Kron.atom 3) Kron.Bin.one.twice) (Kron.atom 4)))))) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 1)) (Kron.basic.diff (Kron.basic.diff (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 12) (Kron.basic.mul (Kron.atom 0) (Kron.atom 1))) (Kron.basic.mul (Kron.atom 0) (Kron.atom 2))) (Kron.basic.mul (Kron.basic.num 11) (Kron.basic.pow (Kron.basic.mul (Kron.atom 0) (Kron.atom 3)) Kron.Bin.one.twice))) (Kron.basic.mul (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 11)) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice)) (Kron.atom 4))))) (OfNat.ofNat 0) (Kron.basic.num 0) (_d1.add (DFunLike.coe C c * (DFunLike.coe C c * (OfNat.ofNat 12 * v * DFunLike.coe derivative (DFunLike.coe derivative v) - OfNat.ofNat 11 * (DFunLike.coe derivative v ^ OfNat.ofNat 2 - H a b)))) (Kron.basic.mul (Kron.atom 0) (Kron.basic.mul (Kron.atom 0) (Kron.basic.diff (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 12) (Kron.atom 1)) (Kron.atom 2)) (Kron.basic.mul (Kron.basic.num 11) (Kron.basic.diff (Kron.basic.pow (Kron.atom 3) Kron.Bin.one.twice) (Kron.atom 4)))))) (-OfNat.ofNat 1 * (OfNat.ofNat 12 * (DFunLike.coe C c * v) * (DFunLike.coe C c * DFunLike.coe derivative (DFunLike.coe derivative v)) - OfNat.ofNat 11 * (DFunLike.coe C c * DFunLike.coe derivative v) ^ OfNat.ofNat 2 - -OfNat.ofNat 11 * DFunLike.coe C c ^ OfNat.ofNat 2 * H a b)) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 1)) (Kron.basic.diff (Kron.basic.diff (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 12) (Kron.basic.mul (Kron.atom 0) (Kron.atom 1))) (Kron.basic.mul (Kron.atom 0) (Kron.atom 2))) (Kron.basic.mul (Kron.basic.num 11) (Kron.basic.pow (Kron.basic.mul (Kron.atom 0) (Kron.atom 3)) Kron.Bin.one.twice))) (Kron.basic.mul (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 11)) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice)) (Kron.atom 4)))) (_d3 (DFunLike.coe C c * (OfNat.ofNat 12 * v * DFunLike.coe derivative (DFunLike.coe derivative v) - OfNat.ofNat 11 * (DFunLike.coe derivative v ^ OfNat.ofNat 2 - H a b))) (Kron.basic.mul (Kron.atom 0) (Kron.basic.diff (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 12) (Kron.atom 1)) (Kron.atom 2)) (Kron.basic.mul (Kron.basic.num 11) (Kron.basic.diff (Kron.basic.pow (Kron.atom 3) Kron.Bin.one.twice) (Kron.atom 4))))) _d5 (_d3 (OfNat.ofNat 12 * v * DFunLike.coe derivative (DFunLike.coe derivative v) - OfNat.ofNat 11 * (DFunLike.coe derivative v ^ OfNat.ofNat 2 - H a b)) (Kron.basic.diff (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 12) (Kron.atom 1)) (Kron.atom 2)) (Kron.basic.mul (Kron.basic.num 11) (Kron.basic.diff (Kron.basic.pow (Kron.atom 3) Kron.Bin.one.twice) (Kron.atom 4)))) _d5 (_d6 (OfNat.ofNat 12 * v * DFunLike.coe derivative (DFunLike.coe derivative v)) (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 12) (Kron.atom 1)) (Kron.atom 2)) (OfNat.ofNat 11 * (DFunLike.coe derivative v ^ OfNat.ofNat 2 - H a b)) (Kron.basic.mul (Kron.basic.num 11) (Kron.basic.diff (Kron.basic.pow (Kron.atom 3) Kron.Bin.one.twice) (Kron.atom 4))) (_d2 (OfNat.ofNat 12 * v) (Kron.basic.mul (Kron.basic.num 12) (Kron.atom 1)) (DFunLike.coe derivative (DFunLike.coe derivative v)) (Kron.atom 2) (_d7 v (Kron.atom 1) _d9 _d10) _d11) (_d12 (DFunLike.coe derivative v ^ OfNat.ofNat 2 - H a b) (Kron.basic.diff (Kron.basic.pow (Kron.atom 3) Kron.Bin.one.twice) (Kron.atom 4)) _d13 (_d6 (DFunLike.coe derivative v ^ OfNat.ofNat 2) (Kron.basic.pow (Kron.atom 3) Kron.Bin.one.twice) (H a b) (Kron.atom 4) (_d14 (DFunLike.coe derivative v) (Kron.atom 3) Kron.Bin.one.twice _d15) _d16))))) (_d2 (-OfNat.ofNat 1) (Kron.basic.neg (Kron.basic.num 1)) (OfNat.ofNat 12 * (DFunLike.coe C c * v) * (DFunLike.coe C c * DFunLike.coe derivative (DFunLike.coe derivative v)) - OfNat.ofNat 11 * (DFunLike.coe C c * DFunLike.coe derivative v) ^ OfNat.ofNat 2 - -OfNat.ofNat 11 * DFunLike.coe C c ^ OfNat.ofNat 2 * H a b) (Kron.basic.diff (Kron.basic.diff (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 12) (Kron.basic.mul (Kron.atom 0) (Kron.atom 1))) (Kron.basic.mul (Kron.atom 0) (Kron.atom 2))) (Kron.basic.mul (Kron.basic.num 11) (Kron.basic.pow (Kron.basic.mul (Kron.atom 0) (Kron.atom 3)) Kron.Bin.one.twice))) (Kron.basic.mul (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 11)) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice)) (Kron.atom 4))) (_d17 (OfNat.ofNat 1) (Kron.basic.num 1) (Kron.Model.one _d1)) (_d6 (OfNat.ofNat 12 * (DFunLike.coe C c * v) * (DFunLike.coe C c * DFunLike.coe derivative (DFunLike.coe derivative v)) - OfNat.ofNat 11 * (DFunLike.coe C c * DFunLike.coe derivative v) ^ OfNat.ofNat 2) (Kron.basic.diff (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 12) (Kron.basic.mul (Kron.atom 0) (Kron.atom 1))) (Kron.basic.mul (Kron.atom 0) (Kron.atom 2))) (Kron.basic.mul (Kron.basic.num 11) (Kron.basic.pow (Kron.basic.mul (Kron.atom 0) (Kron.atom 3)) Kron.Bin.one.twice))) (-OfNat.ofNat 11 * DFunLike.coe C c ^ OfNat.ofNat 2 * H a b) (Kron.basic.mul (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 11)) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice)) (Kron.atom 4)) (_d6 (OfNat.ofNat 12 * (DFunLike.coe C c * v) * (DFunLike.coe C c * DFunLike.coe derivative (DFunLike.coe derivative v))) (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 12) (Kron.basic.mul (Kron.atom 0) (Kron.atom 1))) (Kron.basic.mul (Kron.atom 0) (Kron.atom 2))) (OfNat.ofNat 11 * (DFunLike.coe C c * DFunLike.coe derivative v) ^ OfNat.ofNat 2) (Kron.basic.mul (Kron.basic.num 11) (Kron.basic.pow (Kron.basic.mul (Kron.atom 0) (Kron.atom 3)) Kron.Bin.one.twice)) (_d2 (OfNat.ofNat 12 * (DFunLike.coe C c * v)) (Kron.basic.mul (Kron.basic.num 12) (Kron.basic.mul (Kron.atom 0) (Kron.atom 1))) (DFunLike.coe C c * DFunLike.coe derivative (DFunLike.coe derivative v)) (Kron.basic.mul (Kron.atom 0) (Kron.atom 2)) (_d7 (DFunLike.coe C c * v) (Kron.basic.mul (Kron.atom 0) (Kron.atom 1)) _d9 (_d3 v (Kron.atom 1) _d5 _d10)) (_d3 (DFunLike.coe derivative (DFunLike.coe derivative v)) (Kron.atom 2) _d5 _d11)) (_d12 ((DFunLike.coe C c * DFunLike.coe derivative v) ^ OfNat.ofNat 2) (Kron.basic.pow (Kron.basic.mul (Kron.atom 0) (Kron.atom 3)) Kron.Bin.one.twice) _d13 (_d14 (DFunLike.coe C c * DFunLike.coe derivative v) (Kron.basic.mul (Kron.atom 0) (Kron.atom 3)) Kron.Bin.one.twice (_d3 (DFunLike.coe derivative v) (Kron.atom 3) _d5 _d15)))) (_d2 (-OfNat.ofNat 11 * DFunLike.coe C c ^ OfNat.ofNat 2) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 11)) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice)) (H a b) (Kron.atom 4) (_d2 (-OfNat.ofNat 11) (Kron.basic.neg (Kron.basic.num 11)) (DFunLike.coe C c ^ OfNat.ofNat 2) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice) (_d17 (OfNat.ofNat 11) (Kron.basic.num 11) _d13) (_d14 (DFunLike.coe C c) (Kron.atom 0) Kron.Bin.one.twice _d5)) _d16)))) (Kron.Model.zero _d1) (Eq.refl true))))]
      exact mul_mem (ofNat_mem ..) (sub_mem (pow_mem w _) h)
    · rw [show 12*v*derivative (H a b) = 20 * ((derivative v)*H a b + G a b) by focus (rename_i _ri0 _; exact (Classical.byContradiction fun deny ↦ let _d0 := Kron.interpret 6 (Kron.push K[X] (DFunLike.coe C c) (Kron.push K[X] v (Kron.push K[X] (DFunLike.coe derivative (H a b)) (Kron.push K[X] (DFunLike.coe derivative v) (Kron.push K[X] (H a b) (Kron.push K[X] (G a b) (Kron.fallback K[X]))))))); have _d1 := _d0.add; have _d2 := _d0.mul; have _d3 := _d2 (DFunLike.coe C c) (Kron.atom 0); have _d4 := Kron.interpret_atom 6 (Kron.push K[X] (DFunLike.coe C c) (Kron.push K[X] v (Kron.push K[X] (DFunLike.coe derivative (H a b)) (Kron.push K[X] (DFunLike.coe derivative v) (Kron.push K[X] (H a b) (Kron.push K[X] (G a b) (Kron.fallback K[X]))))))); have _d5 := _d4 0 (Eq.refl true); have _d6 := Kron.Model.sub _d0; have _d7 := _d2 (OfNat.ofNat 12) (Kron.basic.num 12); have _d8 := _d0.num; have _d9 := _d8 12; have _d10 := _d4 1 (Eq.refl true); have _d11 := _d4 2 (Eq.refl true); have _d12 := _d2 (OfNat.ofNat 20) (Kron.basic.num 20); have _d13 := _d8 20; have _d14 := _d4 3 (Eq.refl true); have _d15 := _d4 4 (Eq.refl true); have _d16 := _d4 5 (Eq.refl true); Wind.boom (-OfNat.ofNat 1 * (OfNat.ofNat 12 * (DFunLike.coe C c * v) * DFunLike.coe derivative (H a b) - OfNat.ofNat 20 * (DFunLike.coe C c * DFunLike.coe derivative v) * H a b - OfNat.ofNat 20 * DFunLike.coe C c * G a b)) (DFunLike.coe C c * (OfNat.ofNat 12 * v * DFunLike.coe derivative (H a b) - OfNat.ofNat 20 * (DFunLike.coe derivative v * H a b + G a b))) (Wind.eqScale (-OfNat.ofNat 1) (OfNat.ofNat 12 * (DFunLike.coe C c * v) * DFunLike.coe derivative (H a b) - OfNat.ofNat 20 * (DFunLike.coe C c * DFunLike.coe derivative v) * H a b - OfNat.ofNat 20 * DFunLike.coe C c * G a b) (Wind.eqDifference (OfNat.ofNat 12 * (DFunLike.coe C c * v) * DFunLike.coe derivative (H a b) - OfNat.ofNat 20 * (DFunLike.coe C c * DFunLike.coe derivative v) * H a b) (OfNat.ofNat 20 * DFunLike.coe C c * G a b) ph)) (Wind.neMul (DFunLike.coe C c) (OfNat.ofNat 12 * v * DFunLike.coe derivative (H a b) - OfNat.ofNat 20 * (DFunLike.coe derivative v * H a b + G a b)) ne (Wind.neDifference (OfNat.ofNat 12 * v * DFunLike.coe derivative (H a b)) (OfNat.ofNat 20 * (DFunLike.coe derivative v * H a b + G a b)) deny)) (Kron.Model.finish _d0 (DFunLike.coe C c * (OfNat.ofNat 12 * v * DFunLike.coe derivative (H a b) - OfNat.ofNat 20 * (DFunLike.coe derivative v * H a b + G a b)) + -OfNat.ofNat 1 * (OfNat.ofNat 12 * (DFunLike.coe C c * v) * DFunLike.coe derivative (H a b) - OfNat.ofNat 20 * (DFunLike.coe C c * DFunLike.coe derivative v) * H a b - OfNat.ofNat 20 * DFunLike.coe C c * G a b)) (Kron.basic.add (Kron.basic.mul (Kron.atom 0) (Kron.basic.diff (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 12) (Kron.atom 1)) (Kron.atom 2)) (Kron.basic.mul (Kron.basic.num 20) (Kron.basic.add (Kron.basic.mul (Kron.atom 3) (Kron.atom 4)) (Kron.atom 5))))) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 1)) (Kron.basic.diff (Kron.basic.diff (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 12) (Kron.basic.mul (Kron.atom 0) (Kron.atom 1))) (Kron.atom 2)) (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 20) (Kron.basic.mul (Kron.atom 0) (Kron.atom 3))) (Kron.atom 4))) (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 20) (Kron.atom 0)) (Kron.atom 5))))) (OfNat.ofNat 0) (Kron.basic.num 0) (_d1 (DFunLike.coe C c * (OfNat.ofNat 12 * v * DFunLike.coe derivative (H a b) - OfNat.ofNat 20 * (DFunLike.coe derivative v * H a b + G a b))) (Kron.basic.mul (Kron.atom 0) (Kron.basic.diff (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 12) (Kron.atom 1)) (Kron.atom 2)) (Kron.basic.mul (Kron.basic.num 20) (Kron.basic.add (Kron.basic.mul (Kron.atom 3) (Kron.atom 4)) (Kron.atom 5))))) (-OfNat.ofNat 1 * (OfNat.ofNat 12 * (DFunLike.coe C c * v) * DFunLike.coe derivative (H a b) - OfNat.ofNat 20 * (DFunLike.coe C c * DFunLike.coe derivative v) * H a b - OfNat.ofNat 20 * DFunLike.coe C c * G a b)) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 1)) (Kron.basic.diff (Kron.basic.diff (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 12) (Kron.basic.mul (Kron.atom 0) (Kron.atom 1))) (Kron.atom 2)) (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 20) (Kron.basic.mul (Kron.atom 0) (Kron.atom 3))) (Kron.atom 4))) (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 20) (Kron.atom 0)) (Kron.atom 5)))) (_d3 (OfNat.ofNat 12 * v * DFunLike.coe derivative (H a b) - OfNat.ofNat 20 * (DFunLike.coe derivative v * H a b + G a b)) (Kron.basic.diff (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 12) (Kron.atom 1)) (Kron.atom 2)) (Kron.basic.mul (Kron.basic.num 20) (Kron.basic.add (Kron.basic.mul (Kron.atom 3) (Kron.atom 4)) (Kron.atom 5)))) _d5 (_d6 (OfNat.ofNat 12 * v * DFunLike.coe derivative (H a b)) (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 12) (Kron.atom 1)) (Kron.atom 2)) (OfNat.ofNat 20 * (DFunLike.coe derivative v * H a b + G a b)) (Kron.basic.mul (Kron.basic.num 20) (Kron.basic.add (Kron.basic.mul (Kron.atom 3) (Kron.atom 4)) (Kron.atom 5))) (_d2 (OfNat.ofNat 12 * v) (Kron.basic.mul (Kron.basic.num 12) (Kron.atom 1)) (DFunLike.coe derivative (H a b)) (Kron.atom 2) (_d7 v (Kron.atom 1) _d9 _d10) _d11) (_d12 (DFunLike.coe derivative v * H a b + G a b) (Kron.basic.add (Kron.basic.mul (Kron.atom 3) (Kron.atom 4)) (Kron.atom 5)) _d13 (_d1 (DFunLike.coe derivative v * H a b) (Kron.basic.mul (Kron.atom 3) (Kron.atom 4)) (G a b) (Kron.atom 5) (_d2 (DFunLike.coe derivative v) (Kron.atom 3) (H a b) (Kron.atom 4) _d14 _d15) _d16)))) (_d2 (-OfNat.ofNat 1) (Kron.basic.neg (Kron.basic.num 1)) (OfNat.ofNat 12 * (DFunLike.coe C c * v) * DFunLike.coe derivative (H a b) - OfNat.ofNat 20 * (DFunLike.coe C c * DFunLike.coe derivative v) * H a b - OfNat.ofNat 20 * DFunLike.coe C c * G a b) (Kron.basic.diff (Kron.basic.diff (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 12) (Kron.basic.mul (Kron.atom 0) (Kron.atom 1))) (Kron.atom 2)) (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 20) (Kron.basic.mul (Kron.atom 0) (Kron.atom 3))) (Kron.atom 4))) (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 20) (Kron.atom 0)) (Kron.atom 5))) (_d0.neg (OfNat.ofNat 1) (Kron.basic.num 1) (Kron.Model.one _d0)) (_d6 (OfNat.ofNat 12 * (DFunLike.coe C c * v) * DFunLike.coe derivative (H a b) - OfNat.ofNat 20 * (DFunLike.coe C c * DFunLike.coe derivative v) * H a b) (Kron.basic.diff (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 12) (Kron.basic.mul (Kron.atom 0) (Kron.atom 1))) (Kron.atom 2)) (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 20) (Kron.basic.mul (Kron.atom 0) (Kron.atom 3))) (Kron.atom 4))) (OfNat.ofNat 20 * DFunLike.coe C c * G a b) (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 20) (Kron.atom 0)) (Kron.atom 5)) (_d6 (OfNat.ofNat 12 * (DFunLike.coe C c * v) * DFunLike.coe derivative (H a b)) (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 12) (Kron.basic.mul (Kron.atom 0) (Kron.atom 1))) (Kron.atom 2)) (OfNat.ofNat 20 * (DFunLike.coe C c * DFunLike.coe derivative v) * H a b) (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 20) (Kron.basic.mul (Kron.atom 0) (Kron.atom 3))) (Kron.atom 4)) (_d2 (OfNat.ofNat 12 * (DFunLike.coe C c * v)) (Kron.basic.mul (Kron.basic.num 12) (Kron.basic.mul (Kron.atom 0) (Kron.atom 1))) (DFunLike.coe derivative (H a b)) (Kron.atom 2) (_d7 (DFunLike.coe C c * v) (Kron.basic.mul (Kron.atom 0) (Kron.atom 1)) _d9 (_d3 v (Kron.atom 1) _d5 _d10)) _d11) (_d2 (OfNat.ofNat 20 * (DFunLike.coe C c * DFunLike.coe derivative v)) (Kron.basic.mul (Kron.basic.num 20) (Kron.basic.mul (Kron.atom 0) (Kron.atom 3))) (H a b) (Kron.atom 4) (_d12 (DFunLike.coe C c * DFunLike.coe derivative v) (Kron.basic.mul (Kron.atom 0) (Kron.atom 3)) _d13 (_d3 (DFunLike.coe derivative v) (Kron.atom 3) _d5 _d14)) _d15)) (_d2 (OfNat.ofNat 20 * DFunLike.coe C c) (Kron.basic.mul (Kron.basic.num 20) (Kron.atom 0)) (G a b) (Kron.atom 5) (_d12 (DFunLike.coe C c) (Kron.atom 0) _d13 _d5) _d16)))) (Kron.Model.zero _d0) (Eq.refl true))))]
      exact mul_mem (ofNat_mem ..) (add_mem (mul_mem w h) g)
    · rw [show 12*v*derivative (G a b) = 30 * ((derivative v)*G a b + (H a b)^2) by focus (rename_i _ri0 _; exact (Classical.byContradiction fun deny ↦ let _d0 := Kron.interpret 6 (Kron.push K[X] (DFunLike.coe C c) (Kron.push K[X] v (Kron.push K[X] (DFunLike.coe derivative (G a b)) (Kron.push K[X] (DFunLike.coe derivative v) (Kron.push K[X] (G a b) (Kron.push K[X] (H a b) (Kron.fallback K[X]))))))); have _d1 := _d0.add; have _d2 := _d0.mul; have _d3 := _d2 (DFunLike.coe C c) (Kron.atom 0); have _d4 := Kron.interpret_atom 6 (Kron.push K[X] (DFunLike.coe C c) (Kron.push K[X] v (Kron.push K[X] (DFunLike.coe derivative (G a b)) (Kron.push K[X] (DFunLike.coe derivative v) (Kron.push K[X] (G a b) (Kron.push K[X] (H a b) (Kron.fallback K[X]))))))); have _d5 := _d4 0 (Eq.refl true); have _d6 := Kron.Model.sub _d0; have _d7 := _d2 (OfNat.ofNat 12) (Kron.basic.num 12); have _d8 := _d0.num; have _d9 := _d8 12; have _d10 := _d4 1 (Eq.refl true); have _d11 := _d4 2 (Eq.refl true); have _d12 := _d2 (OfNat.ofNat 30) (Kron.basic.num 30); have _d13 := _d8 30; have _d14 := _d4 3 (Eq.refl true); have _d15 := _d4 4 (Eq.refl true); have _d16 := Kron.Model.pow _d0 (H a b) (Kron.atom 5) Kron.Bin.one.twice (_d4 5 (Eq.refl true)); Wind.boom (-OfNat.ofNat 1 * (OfNat.ofNat 12 * (DFunLike.coe C c * v) * DFunLike.coe derivative (G a b) - OfNat.ofNat 30 * (DFunLike.coe C c * DFunLike.coe derivative v) * G a b - OfNat.ofNat 30 * DFunLike.coe C c * H a b ^ OfNat.ofNat 2)) (DFunLike.coe C c * (OfNat.ofNat 12 * v * DFunLike.coe derivative (G a b) - OfNat.ofNat 30 * (DFunLike.coe derivative v * G a b + H a b ^ OfNat.ofNat 2))) (Wind.eqScale (-OfNat.ofNat 1) (OfNat.ofNat 12 * (DFunLike.coe C c * v) * DFunLike.coe derivative (G a b) - OfNat.ofNat 30 * (DFunLike.coe C c * DFunLike.coe derivative v) * G a b - OfNat.ofNat 30 * DFunLike.coe C c * H a b ^ OfNat.ofNat 2) (Wind.eqDifference (OfNat.ofNat 12 * (DFunLike.coe C c * v) * DFunLike.coe derivative (G a b) - OfNat.ofNat 30 * (DFunLike.coe C c * DFunLike.coe derivative v) * G a b) (OfNat.ofNat 30 * DFunLike.coe C c * H a b ^ OfNat.ofNat 2) pg)) (Wind.neMul (DFunLike.coe C c) (OfNat.ofNat 12 * v * DFunLike.coe derivative (G a b) - OfNat.ofNat 30 * (DFunLike.coe derivative v * G a b + H a b ^ OfNat.ofNat 2)) ne (Wind.neDifference (OfNat.ofNat 12 * v * DFunLike.coe derivative (G a b)) (OfNat.ofNat 30 * (DFunLike.coe derivative v * G a b + H a b ^ OfNat.ofNat 2)) deny)) (Kron.Model.finish _d0 (DFunLike.coe C c * (OfNat.ofNat 12 * v * DFunLike.coe derivative (G a b) - OfNat.ofNat 30 * (DFunLike.coe derivative v * G a b + H a b ^ OfNat.ofNat 2)) + -OfNat.ofNat 1 * (OfNat.ofNat 12 * (DFunLike.coe C c * v) * DFunLike.coe derivative (G a b) - OfNat.ofNat 30 * (DFunLike.coe C c * DFunLike.coe derivative v) * G a b - OfNat.ofNat 30 * DFunLike.coe C c * H a b ^ OfNat.ofNat 2)) (Kron.basic.add (Kron.basic.mul (Kron.atom 0) (Kron.basic.diff (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 12) (Kron.atom 1)) (Kron.atom 2)) (Kron.basic.mul (Kron.basic.num 30) (Kron.basic.add (Kron.basic.mul (Kron.atom 3) (Kron.atom 4)) (Kron.basic.pow (Kron.atom 5) Kron.Bin.one.twice))))) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 1)) (Kron.basic.diff (Kron.basic.diff (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 12) (Kron.basic.mul (Kron.atom 0) (Kron.atom 1))) (Kron.atom 2)) (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 30) (Kron.basic.mul (Kron.atom 0) (Kron.atom 3))) (Kron.atom 4))) (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 30) (Kron.atom 0)) (Kron.basic.pow (Kron.atom 5) Kron.Bin.one.twice))))) (OfNat.ofNat 0) (Kron.basic.num 0) (_d1 (DFunLike.coe C c * (OfNat.ofNat 12 * v * DFunLike.coe derivative (G a b) - OfNat.ofNat 30 * (DFunLike.coe derivative v * G a b + H a b ^ OfNat.ofNat 2))) (Kron.basic.mul (Kron.atom 0) (Kron.basic.diff (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 12) (Kron.atom 1)) (Kron.atom 2)) (Kron.basic.mul (Kron.basic.num 30) (Kron.basic.add (Kron.basic.mul (Kron.atom 3) (Kron.atom 4)) (Kron.basic.pow (Kron.atom 5) Kron.Bin.one.twice))))) (-OfNat.ofNat 1 * (OfNat.ofNat 12 * (DFunLike.coe C c * v) * DFunLike.coe derivative (G a b) - OfNat.ofNat 30 * (DFunLike.coe C c * DFunLike.coe derivative v) * G a b - OfNat.ofNat 30 * DFunLike.coe C c * H a b ^ OfNat.ofNat 2)) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 1)) (Kron.basic.diff (Kron.basic.diff (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 12) (Kron.basic.mul (Kron.atom 0) (Kron.atom 1))) (Kron.atom 2)) (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 30) (Kron.basic.mul (Kron.atom 0) (Kron.atom 3))) (Kron.atom 4))) (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 30) (Kron.atom 0)) (Kron.basic.pow (Kron.atom 5) Kron.Bin.one.twice)))) (_d3 (OfNat.ofNat 12 * v * DFunLike.coe derivative (G a b) - OfNat.ofNat 30 * (DFunLike.coe derivative v * G a b + H a b ^ OfNat.ofNat 2)) (Kron.basic.diff (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 12) (Kron.atom 1)) (Kron.atom 2)) (Kron.basic.mul (Kron.basic.num 30) (Kron.basic.add (Kron.basic.mul (Kron.atom 3) (Kron.atom 4)) (Kron.basic.pow (Kron.atom 5) Kron.Bin.one.twice)))) _d5 (_d6 (OfNat.ofNat 12 * v * DFunLike.coe derivative (G a b)) (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 12) (Kron.atom 1)) (Kron.atom 2)) (OfNat.ofNat 30 * (DFunLike.coe derivative v * G a b + H a b ^ OfNat.ofNat 2)) (Kron.basic.mul (Kron.basic.num 30) (Kron.basic.add (Kron.basic.mul (Kron.atom 3) (Kron.atom 4)) (Kron.basic.pow (Kron.atom 5) Kron.Bin.one.twice))) (_d2 (OfNat.ofNat 12 * v) (Kron.basic.mul (Kron.basic.num 12) (Kron.atom 1)) (DFunLike.coe derivative (G a b)) (Kron.atom 2) (_d7 v (Kron.atom 1) _d9 _d10) _d11) (_d12 (DFunLike.coe derivative v * G a b + H a b ^ OfNat.ofNat 2) (Kron.basic.add (Kron.basic.mul (Kron.atom 3) (Kron.atom 4)) (Kron.basic.pow (Kron.atom 5) Kron.Bin.one.twice)) _d13 (_d1 (DFunLike.coe derivative v * G a b) (Kron.basic.mul (Kron.atom 3) (Kron.atom 4)) (H a b ^ OfNat.ofNat 2) (Kron.basic.pow (Kron.atom 5) Kron.Bin.one.twice) (_d2 (DFunLike.coe derivative v) (Kron.atom 3) (G a b) (Kron.atom 4) _d14 _d15) _d16)))) (_d2 (-OfNat.ofNat 1) (Kron.basic.neg (Kron.basic.num 1)) (OfNat.ofNat 12 * (DFunLike.coe C c * v) * DFunLike.coe derivative (G a b) - OfNat.ofNat 30 * (DFunLike.coe C c * DFunLike.coe derivative v) * G a b - OfNat.ofNat 30 * DFunLike.coe C c * H a b ^ OfNat.ofNat 2) (Kron.basic.diff (Kron.basic.diff (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 12) (Kron.basic.mul (Kron.atom 0) (Kron.atom 1))) (Kron.atom 2)) (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 30) (Kron.basic.mul (Kron.atom 0) (Kron.atom 3))) (Kron.atom 4))) (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 30) (Kron.atom 0)) (Kron.basic.pow (Kron.atom 5) Kron.Bin.one.twice))) (_d0.neg (OfNat.ofNat 1) (Kron.basic.num 1) (Kron.Model.one _d0)) (_d6 (OfNat.ofNat 12 * (DFunLike.coe C c * v) * DFunLike.coe derivative (G a b) - OfNat.ofNat 30 * (DFunLike.coe C c * DFunLike.coe derivative v) * G a b) (Kron.basic.diff (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 12) (Kron.basic.mul (Kron.atom 0) (Kron.atom 1))) (Kron.atom 2)) (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 30) (Kron.basic.mul (Kron.atom 0) (Kron.atom 3))) (Kron.atom 4))) (OfNat.ofNat 30 * DFunLike.coe C c * H a b ^ OfNat.ofNat 2) (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 30) (Kron.atom 0)) (Kron.basic.pow (Kron.atom 5) Kron.Bin.one.twice)) (_d6 (OfNat.ofNat 12 * (DFunLike.coe C c * v) * DFunLike.coe derivative (G a b)) (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 12) (Kron.basic.mul (Kron.atom 0) (Kron.atom 1))) (Kron.atom 2)) (OfNat.ofNat 30 * (DFunLike.coe C c * DFunLike.coe derivative v) * G a b) (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 30) (Kron.basic.mul (Kron.atom 0) (Kron.atom 3))) (Kron.atom 4)) (_d2 (OfNat.ofNat 12 * (DFunLike.coe C c * v)) (Kron.basic.mul (Kron.basic.num 12) (Kron.basic.mul (Kron.atom 0) (Kron.atom 1))) (DFunLike.coe derivative (G a b)) (Kron.atom 2) (_d7 (DFunLike.coe C c * v) (Kron.basic.mul (Kron.atom 0) (Kron.atom 1)) _d9 (_d3 v (Kron.atom 1) _d5 _d10)) _d11) (_d2 (OfNat.ofNat 30 * (DFunLike.coe C c * DFunLike.coe derivative v)) (Kron.basic.mul (Kron.basic.num 30) (Kron.basic.mul (Kron.atom 0) (Kron.atom 3))) (G a b) (Kron.atom 4) (_d12 (DFunLike.coe C c * DFunLike.coe derivative v) (Kron.basic.mul (Kron.atom 0) (Kron.atom 3)) _d13 (_d3 (DFunLike.coe derivative v) (Kron.atom 3) _d5 _d14)) _d15)) (_d2 (OfNat.ofNat 30 * DFunLike.coe C c) (Kron.basic.mul (Kron.basic.num 30) (Kron.atom 0)) (H a b ^ OfNat.ofNat 2) (Kron.basic.pow (Kron.atom 5) Kron.Bin.one.twice) (_d12 (DFunLike.coe C c) (Kron.atom 0) _d13 _d5) _d16)))) (Kron.Model.zero _d0) (Eq.refl true))))]
      exact mul_mem (ofNat_mem ..) (add_mem (mul_mem w g) (pow_mem h _))

private lemma line (x y : K) :
    ∃ a b : K[X], a.eval 0 = x ∧ b.eval 0 = y ∧ derivative ((derivative a)) = 0 ∧ derivative ((derivative b)) = 0 ∧
      determinant a b = C (D x y) ∧ (derivative (D a b)).eval 0 = 0 := by
  let r := (-11*x*y^10+66*x^6*y^5+x^11)/12
  let s := (y^11-66*x^5*y^6-11*x^10*y)/12
  refine ⟨C x + X*C r, C y + X*C s,by simp,by simp,by simp,by simp,?_,?_⟩
  · have e : D x y = x*s-y*r := by unfold D s r; field_simp; ring
    simp [determinant,e]; ring
  · unfold D
    simp [derivative_mul,derivative_pow]
    dsimp [r,s]
    field_simp
    ring

private lemma descend (h : ∀ n, p ∈ jets n)
    (r t : ℚ) (nr : r ≠ 0) (e : p.eval 0 = r*(t:K)) :
    ∃ P : ℚ[X], P.eval 0 = t ∧ p = C (r:K)*P.map (Rat.castHom K) := by
  obtain ⟨Q,rfl⟩ := slip h
  refine ⟨C (r⁻¹)*Q,?_,?_⟩
  · rw [eval_mul,eval_C]
    have g : Q.eval 0 = r*t := (Rat.castHom K).injective (by
      rw [← eval_map_apply,map_zero,map_mul]; exact e)
    rw [g,inv_mul_cancel_left₀ nr]
  · rw [Polynomial.map_mul,map_C,← mul_assoc,← C_mul]
    simp [nr]

open Reef

private lemma chart (K : Type) [Field K] [CharZero K] [IsAlgClosed K]
    (E : WeierstrassCurve ℚ) [E.IsShortNF] [E.IsElliptic] :
    ∃ A B : ℚ[X], A.eval 0 = E.a₄ ∧ B.eval 0 = E.a₆ ∧
      Nonempty (Track (A.map (Rat.castHom K)) (B.map (Rat.castHom K))) := by
  obtain ⟨x,y,t⟩ := pose (spread E K)
  obtain ⟨a,b,u,w,ha,hb,det,stationary⟩ := line x y
  let c := D x y
  have d : (D a b).eval 0 = D x y :=
    (map_D (evalRingHom 0) a b).trans (congr (congrArg D u) w)
  let v := C (c⁻¹)*D a b
  have vd : D a b = C c * v := by
    unfold v; rw [← mul_assoc,← C_mul,mul_inv_cancel₀ t.d,C_1,one_mul]
  have v0 : v.eval 0 = 1 := by unfold v; rw [eval_mul,eval_C,d,inv_mul_cancel₀ t.d]
  have v1 : ((derivative v)).eval 0 = 0 := by
    unfold v; rw [derivative_C_mul,eval_mul,stationary,mul_zero]
  have h : (H a b).eval 0 = -48*E.a₄ :=
    (map_H (evalRingHom 0) a b).trans ((congr (congrArg H u) w).trans t.h)
  have g : (G a b).eval 0 = 864*E.a₆ :=
    (map_G (evalRingHom 0) a b).trans ((congr (congrArg G u) w).trans t.g)
  have m := navigate a b v c ha hb t.d det vd v0 v1
    (by rw [h]; exact mul_mem (neg_mem (ofNat_mem ..)) ⟨_,rfl⟩)
    (by rw [g]; exact mul_mem (ofNat_mem ..) ⟨_,rfl⟩)
  obtain ⟨A,hA,eA⟩ := descend (fun n => (m n).2.2.1) (-48) E.a₄ (by norm_num) (by simpa using h)
  obtain ⟨B,hB,eB⟩ := descend (fun n => (m n).2.2.2) 864 E.a₆ (by norm_num) (by simpa)
  refine ⟨A,B,hA,hB,⟨a,b,ha,hb,?_,?_,?_⟩⟩
  · rw [det]; exact (isUnit_iff_ne_zero.mpr t.d).map C
  · simpa [map_ofNat] using eA
  · simpa [map_ofNat] using eB

end
def Meridian (A B : ℚ[X]) : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K],
    Nonempty (Track (A.map (Rat.castHom K)) (B.map (Rat.castHom K)))

theorem compass (E : WeierstrassCurve ℚ) [E.IsShortNF] [E.IsElliptic] :
    ∃ A B : ℚ[X], A.eval 0 = E.a₄ ∧ B.eval 0 = E.a₆ ∧ Meridian A B := by
  obtain ⟨A,B,a,b,⟨t⟩⟩ := chart (AlgebraicClosure ℚ) E
  refine ⟨A,B,a,b,?_⟩
  intro K _ _ _
  let := (Rat.castHom K).toAlgebra
  let f := (IsAlgClosed.lift : AlgebraicClosure ℚ →ₐ[ℚ] K).toRingHom
  rw [show Rat.castHom K = f.comp (Rat.castHom _) from Subsingleton.elim ..,
    ← map_map,← map_map]
  exact ⟨t.map f⟩
end Star
end OAI.NumberTheory.RankCircuits.XL.EC
end
end
end


/- @MOD OAI.NumberTheory.RankCircuits.XL.EC.Coral -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.EC

open Reef



def psi {R : Type*} [CommRing R] (a b x : R) :=
  3 * x ^ 4 + 6 * a * x ^ 2 + 12 * b * x - a ^ 2

theorem map_psi {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (a b x : R) : f (psi a b x) = psi (f a) (f b) (f x) := by
  simp [psi,map_ofNat]

variable {K : Type*} [Field K] {E : WeierstrassCurve K}

theorem flex [E.IsShortNF] {P : Pt E} (h : P ≠ 0) (t : 3 • P = 0) :
    psi E.a₄ E.a₆ P.x = 0 := by
  have d : 2 • P = -P := by rwa [←add_eq_zero_iff_eq_neg,← succ_nsmul]
  have u := twice_of_point h (d ▸ neg_ne_zero.mpr h)
  rw [d,Pt.x_neg,Twice] at u
  unfold psi
  linear_combination -u

def Coral (E : WeierstrassCurve K) : Prop :=
  ∃ s : K, (-3 * s ^ 2 - 4 * E.a₄) ^ 3 = E.Δ

lemma coral [E.IsShortNF] {x y : K} (ne : x ≠ y)
    (h : psi E.a₄ E.a₆ x = 0) (k : psi E.a₄ E.a₆ y = 0) :
    (-3 * (x + y)^2 - 4 * E.a₄)^3 = E.Δ := by
  rw [E.Δ_of_isShortNF]
  unfold psi at h k
  grind

theorem Coral.embers [CharZero K] [E.IsShortNF] [E.IsElliptic]
    (c : Coral E) : ∃ g : K, g ^ 3 = E.j ∧
      (E.j ≠ 1728 → ∃ r : K, r ^ 2 = g ^ 2 + 12*g + 144) := by
  obtain ⟨s,h⟩ := c
  set d := -3 * s ^ 2 - 4 * E.a₄
  let g := E.c₄ / d
  have nd : d ≠ 0 := by focus (rename_i _ri0 _ _ _ri3; exact (Classical.byContradiction fun deny ↦ let _d0 := Kron.interpret 2 (Kron.push K E.Δ (Kron.push K d (Kron.fallback K))); have _d1 := _d0.add; have _d2 := Kron.interpret_atom 2 (Kron.push K E.Δ (Kron.push K d (Kron.fallback K))); have _d3 := _d2 0 (Eq.refl true); have _d4 := _d0.mul; have _d5 := Kron.Model.one _d0; have _d6 := Kron.Model.pow _d0 d (Kron.atom 1); have _d7 := _d2 1 (Eq.refl true); Wind.boom (OfNat.ofNat 1 * (d ^ OfNat.ofNat 3 - E.Δ) + -OfNat.ofNat 1 * d ^ 2 * d) E.Δ (Wind.eqSum (OfNat.ofNat 1 * (d ^ OfNat.ofNat 3 - E.Δ)) (-OfNat.ofNat 1 * d ^ 2 * d) (Wind.eqScale (OfNat.ofNat 1) (d ^ OfNat.ofNat 3 - E.Δ) (Wind.eqDifference (d ^ OfNat.ofNat 3) E.Δ h)) (Wind.eqScale (-OfNat.ofNat 1 * d ^ 2) d (Classical.byContradiction deny))) (edisc E) (Kron.Model.finish _d0 (E.Δ + (OfNat.ofNat 1 * (d ^ OfNat.ofNat 3 - E.Δ) + -OfNat.ofNat 1 * d ^ 2 * d)) (Kron.basic.add (Kron.atom 0) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 1) (Kron.basic.diff (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.plus) (Kron.atom 0))) (Kron.basic.mul (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 1)) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice)) (Kron.atom 1)))) (OfNat.ofNat 0) (Kron.basic.num 0) (_d1 E.Δ (Kron.atom 0) (OfNat.ofNat 1 * (d ^ OfNat.ofNat 3 - E.Δ) + -OfNat.ofNat 1 * d ^ 2 * d) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 1) (Kron.basic.diff (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.plus) (Kron.atom 0))) (Kron.basic.mul (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 1)) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice)) (Kron.atom 1))) _d3 (_d1 (OfNat.ofNat 1 * (d ^ OfNat.ofNat 3 - E.Δ)) (Kron.basic.mul (Kron.basic.num 1) (Kron.basic.diff (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.plus) (Kron.atom 0))) (-OfNat.ofNat 1 * d ^ 2 * d) (Kron.basic.mul (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 1)) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice)) (Kron.atom 1)) (_d4 (OfNat.ofNat 1) (Kron.basic.num 1) (d ^ OfNat.ofNat 3 - E.Δ) (Kron.basic.diff (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.plus) (Kron.atom 0)) _d5 (Kron.Model.sub _d0 (d ^ OfNat.ofNat 3) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.plus) E.Δ (Kron.atom 0) (_d6 Kron.Bin.one.plus _d7) _d3)) (_d4 (-OfNat.ofNat 1 * d ^ 2) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 1)) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice)) d (Kron.atom 1) (_d4 (-OfNat.ofNat 1) (Kron.basic.neg (Kron.basic.num 1)) (d ^ 2) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice) (_d0.neg (OfNat.ofNat 1) (Kron.basic.num 1) _d5) (_d6 Kron.Bin.one.twice _d7)) _d7))) (Kron.Model.zero _d0) (Eq.refl true))))
  have g1 : g*d = E.c₄ := div_mul_cancel₀ _ nd
  have g3 : g^3 = E.j := by
    apply mul_right_cancel₀ (edisc E)
    rw [jmul,← h,← mul_pow,g1]
  refine ⟨g,g3,fun ne => ?_⟩
  have key : E.c₆^2 = (6*s*d)^2 * (g^2+12*g+144) := by
    have a : (g-12)*d = 36*s^2 := by rw [sub_mul,g1,E.c₄_of_isShortNF]; dsimp [d]; ring
    calc
      _ = E.c₄^3 - 1728*E.Δ := by
        rw [E.c₆_of_isShortNF,E.c₄_of_isShortNF,E.Δ_of_isShortNF]
        ring
      _ = _ := by
        rw [←g1, ←h]
        linear_combination d^2*(g^2+12*g+144)*a
  have nz : E.c₆ ≠ 0 := by
    rw [E.c₆_of_isShortNF]
    exact mul_ne_zero (by norm_num) (short_jb.not.mp ne)
  refine ⟨E.c₆/(6*s*d), ?_⟩
  have h6 : (6*s*d : K) ≠ 0 := fun h0 => by rw [h0, zero_pow (by decide), zero_mul] at key; exact pow_ne_zero 2 nz key
  rw [div_pow, div_eq_iff (pow_ne_zero 2 h6), mul_comm]; exact key
end OAI.NumberTheory.RankCircuits.XL.EC
end
end
end


/- @MOD OAI.NumberTheory.RankCircuits.XL.EC.Cusp -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.EC

def shock {R : Type*} [CommRing R] (a b : R) := -16*(4*a^3+27*b^2)

lemma map_shock {R S M : Type*} [CommRing R] [CommRing S] [FunLike M R S]
    [RingHomClass M R S] (f : M) (a b : R) :
    f (shock a b) = shock (f a) (f b) := by simp [shock,map_ofNat]

namespace Star.Track
open OAI.NumberTheory.RankCircuits.XL.EC.Star Polynomial

variable {K : Type} [Field K] [CharZero K] {A B : K[X]} (t : Track A B)

lemma power : shock A B = D t.a t.b ^ 5 := by
  unfold shock
  have s := syzygy t.a t.b
  rw [t.h,t.g] at s
  grind

lemma sharp {x : K} (r : (D t.a t.b).eval x = 0) :
    A.eval x ≠ 0 ∧ (derivative (D t.a t.b)).eval x ≠ 0 := by
  let f := evalRingHom x
  change f _ = 0 at r
  have n := (t.unit.map f).ne_zero
  have h : f (H t.a t.b) ≠ 0 := by
    rw [map_H]
    rw [map_D] at r
    intro k
    obtain ⟨a,b⟩ := no_base r k
    apply n
    rw [determinant,map_sub,map_mul,map_mul,a,b]; ring
  constructor
  · rw [t.h,map_mul] at h
    exact right_ne_zero_of_mul h
  · have v := congrArg f (polar _ _ t.straight t.level)
    simp only [map_sub,map_mul,map_neg,map_pow,map_ofNat] at v
    change f _ ≠ 0
    grind

lemma sharp_ne : D t.a t.b ≠ 0 := by
  intro k
  exact (t.sharp (x := 0) (by simp [k])).2 (by simp [k])

include t in
lemma shock_ne : shock A B ≠ 0 :=
  t.power.trans_ne (pow_ne_zero _ t.sharp_ne)

omit [CharZero K] in
private lemma mult (x : K) {p : K[X]} (n : p ≠ 0) (k : ℕ) :
    rootMultiplicity x (p^k) = k * rootMultiplicity x p := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ,rootMultiplicity_mul
      (mul_ne_zero (pow_ne_zero _ n) n),ih, Nat.succ_mul]

include t

lemma cusp {x : K} (r : (shock A B).eval x = 0) :
    A.eval x ≠ 0 ∧ rootMultiplicity x (shock A B) = 5 := by
  rw [t.power,eval_pow] at r
  have d : (D t.a t.b).eval x = 0 := by simpa using r
  obtain ⟨n,m⟩ := t.sharp d
  obtain ⟨q,e⟩ := dvd_iff_isRoot.mpr d
  rw [e] at m
  simp [derivative_mul] at m
  refine ⟨n,?_⟩
  rw [t.power,mult x t.sharp_ne,e,
    rootMultiplicity_mul (e.symm.trans_ne t.sharp_ne),rootMultiplicity_X_sub_C_self,
    rootMultiplicity_eq_zero m]

lemma grows : 0 < (D t.a t.b).natDegree := by
  by_contra! k
  have a : t.a ∣ D t.a t.b := dvd_mul_of_dvd_left (dvd_mul_right ..) _
  have b : t.b ∣ D t.a t.b := dvd_mul_of_dvd_left (dvd_mul_left ..) _
  have da := derivative_of_natDegree_zero (Nat.eq_zero_of_le_zero
    ((natDegree_le_of_dvd a t.sharp_ne).trans k))
  have db := derivative_of_natDegree_zero (Nat.eq_zero_of_le_zero
    ((natDegree_le_of_dvd b t.sharp_ne).trans k))
  exact t.unit.ne_zero (by simp [determinant,da,db])

variable [IsAlgClosed K]

lemma wreck : ∃ x : K, (shock A B).eval x = 0 := by
  obtain ⟨x,h⟩ := IsAlgClosed.exists_root _
    (ne_of_gt (natDegree_pos_iff_degree_pos.mp t.grows))
  exact ⟨x,by rw [t.power,eval_pow,h]; simp⟩

lemma no_cube (p : K[X]) : p^3 ≠ shock A B := by
  intro e
  have n : p ≠ 0 := fun h => t.shock_ne (by simp [← e,h])
  obtain ⟨x,r⟩ := t.wreck
  have k := (t.cusp r).2
  rw [← e,mult x n] at k
  omega

omit [IsAlgClosed K] in
private lemma dry (p u b w : K[X]) (u' : u = 3*p) (b' : b = 3*p^2+A)
    (e : b^2 = 4*u*w)
    (v : shock A B = 8*b^3-432*w^2)
    (x : K) : w.eval x ≠ 0 := by
  intro r
  have i := congrArg (eval x) e
  simp [r] at i
  obtain ⟨a,k⟩ := t.cusp (x := x) (by rw [v]; simp [i,r])
  have y : u.eval x ≠ 0 := by
    rw [u']
    rw [b'] at i
    simp at i ⊢
    grind
  have z : (8*u^2-27*b).eval x ≠ 0 := by simp [i,y]
  have l : u^2 * shock A B = b^3*(8*u^2-27*b) := by grind
  have un : u ≠ 0 := fun h => y (by simp [h])
  have n := mul_ne_zero (pow_ne_zero 2 un) t.shock_ne
  have m := l.symm.trans_ne n
  have bn : b ≠ 0 := fun h => m (by simp [h])
  have o := congrArg (rootMultiplicity x) l
  rw [rootMultiplicity_mul n,rootMultiplicity_mul m,mult x un,mult x bn,k,
    rootMultiplicity_eq_zero y,rootMultiplicity_eq_zero z] at o
  omega

lemma no_flex (p : K[X]) : psi A B p ≠ 0 := by
  intro h
  let u := 3*p
  let b := 3*p^2+A
  let w := p^3+A*p+B
  unfold psi at h
  have e : b^2 = 4*u*w := by dsimp [b,u,w]; grind
  have v : shock A B = 8*b^3-432*w^2 := by
    unfold shock b w
    grind
  have y := dry t p u b w rfl rfl e v
  have bn : b ≠ 0 := by
    intro r
    obtain ⟨x,m⟩ := t.wreck
    rw [v,r] at m; simp [y] at m
  have d : w.degree = 0 := by
    by_contra n
    obtain ⟨x,g⟩ := IsAlgClosed.exists_root w n
    exact y x g
  let c := w.coeff 0
  have cn : c ≠ 0 := by unfold c; rw [coeff_zero_eq_eval_zero]; exact y _
  have cn2 : 432*c^2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ cn)
  have W : w = C c := eq_C_of_degree_le_zero d.le
  rw [W,t.power] at v
  have k := flt_catalan (p := 5) (q := 3) (r := 3)
    (by decide) (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num)
    t.sharp_ne one_ne_zero bn ⟨0,1,by simp⟩
    one_ne_zero cn2 (show (-8 : K) ≠ 0 by norm_num)
    (by rw [v]; simp [map_ofNat])
  exact t.grows.ne' k.1
end Star.Track
end OAI.NumberTheory.RankCircuits.XL.EC
end
end
end


/- @MOD OAI.NumberTheory.RankCircuits.XL.EC.Rig -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.EC

open North Gal Reef
open Nat (Primes)
open scoped Matrix

variable [Ledge] {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : Primes}

theorem hoist (r : GRes p) (b : Leaf p →+ Pt (spread E QB))
    (inj : Function.Injective b) (act : ∀ (g : GQ) x,
      Pt.act (g : QB →+* QB) (b x) = b (r.rho g *ᵥ x)) :
    ∃ V : GRep p, Realizes E V ∧ V.bar = r := by
  obtain ⟨V,t,e⟩ := Ledge.based b inj
  subst b
  refine ⟨V,⟨t⟩,Resid.ext fun g => ?_⟩
  have h (x) : V.bar.rho g *ᵥ x = r.rho g *ᵥ x :=
    inj ((t.residue_action g x).symm.trans (act g x))
  exact Matrix.ext_of_mulVec_single fun _ => h _

theorem rig (hp : 3 ≤ p.val) (nc : ¬Clear p E) :
    ∃ V : GRep p, Realizes E V ∧ Framed V.bar ∧ ¬V.Adequate := by
  obtain ⟨V,⟨t⟩⟩ := Ledge.tate E p
  obtain ⟨u,h⟩ := framedTilt hp V.bar
  suffices ∃ W : GRep p, Realizes E W ∧ W.bar = V.bar.tilt u by
    obtain ⟨W,w,e⟩ := this
    exact ⟨W,w,e.symm ▸ h,fun a => nc ⟨W,w,a⟩⟩
  refine hoist _ (t.residue.comp (Matrix.mulVecLin (u⁻¹).val).toAddMonoidHom) ?_ ?_
  · intro x y e
    have h0 : u.val *ᵥ ((u⁻¹).val *ᵥ x) = u.val *ᵥ ((u⁻¹).val *ᵥ y) :=
      congrArg (u.val *ᵥ ·) (t.residue_injective e)
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec, Matrix.one_mulVec] at h0
  · intro g x
    change Pt.act _ (t.residue ((u⁻¹).val *ᵥ x)) =
      t.residue ((u⁻¹).val *ᵥ turn u (V.bar.rho g) *ᵥ x)
    rw [t.residue_action, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      turn_def, ← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul]
end OAI.NumberTheory.RankCircuits.XL.EC
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.EC.Rein -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.EC

namespace Star

open Reef Polynomial

variable {F : Type*} [Field F] [CharZero F] {E : WeierstrassCurve F}
  [E.IsShortNF] [E.IsElliptic] {a b : F}

lemma Pose.another (p : Pose E a b) {z : F} (ρ : IsPrimitiveRoot z 5)
    (d : F) (n : d ≠ 0) :
    ∃ Q : Pt E, Q ≠ 0 ∧ 5 • Q = 0 ∧ dex Q ^ 2 ≠ d := by
  by_contra! h
  let g : Fin 5 → F := fun i => z^i.val
  let poly : F[X] :=
    C d * (C (b^2)-C (a*b)*X-C (a^2)*X^2)^2 - (C (D a b)*X)^2
  have inj : Function.Injective g := fun i j e => Fin.ext (ρ.pow_inj i.isLt j.isLt e)
  have zero : poly = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero poly inj
    · intro i
      obtain ⟨Q,q,t,e⟩ := p.rotor (z := g i) (by
        dsimp [g]; rw [pow_right_comm,ρ.pow_eq_one,one_pow])
      simp only [poly,eval_sub,eval_mul,eval_pow,eval_C,eval_X]
      rw [← h Q q t,← mul_pow,e,sub_self]
    · rw [Fintype.card_fin]
      rw [show 5 = Nat.succ 4 from rfl,Nat.lt_succ_iff]
      unfold poly
      compute_degree!
  have := congrArg (eval 0) zero
  simp [poly,n,p.b_ne] at this

section
omit [CharZero F] [E.IsShortNF] [E.IsElliptic]

lemma dex_neg (P : Pt E) : dex (-P) = dex P := by simp [dex]

lemma span {P : Pt E} (n : P ≠ 0) (t : 5 • P = 0) :
    ∃ f : ZMod 5 →+ Pt E, ∀ i ≠ 0, f i ≠ 0 ∧ dex (f i)^2 = dex P^2 := by
  let f := ZMod.lift 5 ⟨zmultiplesHom _ P,by simpa⟩
  have one : f 1 = P := by
    unfold f
    rw [← Int.cast_one (R := ZMod 5),ZMod.lift_coe]
    simp
  have two : f 2 = 2 • P := by rw [two_smul,← one,← map_add]; congr 1
  have d : dex (2 • P) = -dex P := by
    rw [dex,turn_twice t,Pt.x_neg,dex,neg_sub]
  have cases' : ∀ i : ZMod 5, i ≠ 0 → i = 1 ∨ i = 2 ∨ i = -1 ∨ i = -2 := by decide
  refine ⟨f,fun i k => ?_⟩
  rcases cases' i k with rfl|rfl|rfl|rfl <;> simp [one,two,n,dex_neg,d,turn_ne n t]

end

lemma Pose.grid (p : Pose E a b) {z : F} (ρ : IsPrimitiveRoot z 5) :
    ∃ f : ZMod 5 × ZMod 5 →+ Pt E, Function.Injective f := by
  obtain ⟨P,n,t,_⟩ := p.jump
  have h : dex P ≠ 0 := sub_ne_zero.mpr (turn_apart n t).symm
  obtain ⟨Q,m,u,k⟩ := p.another ρ _ (pow_ne_zero 2 h)
  obtain ⟨f,x⟩ := span n t
  obtain ⟨g,y⟩ := span m u
  refine ⟨f.coprod g,(injective_iff_map_eq_zero _).mpr ?_⟩
  rintro ⟨i,j⟩ e
  change f i + g j = 0 at e
  by_cases a : i = 0
  · rw [a,map_zero,zero_add] at e
    have b : j = 0 := by_contra fun r => (y _ r).1 e
    rw [a,b]; rfl
  have b : j ≠ 0 := by
    rintro rfl
    rw [map_zero,add_zero] at e
    exact (x _ a).1 e
  exfalso
  apply k
  rw [← (y _ b).2, ← (x _ a).2, add_eq_zero_iff_eq_neg.mp e,dex_neg]
end Star
end OAI.NumberTheory.RankCircuits.XL.EC
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.EC.Harbor -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.EC

namespace Harbor

open Reef Polynomial

variable {K : Type} [Field K]

abbrev float : K[X] →+* RatFunc K := algebraMap _ _

lemma float_inj : Function.Injective (float (K := K)) :=
  IsFractionRing.injective _ _

lemma afloat {p : K[X]} {t : K} (n : p.eval t ≠ 0) : float p ≠ 0 :=
  (map_ne_zero_iff _ float_inj).mpr (by rintro rfl; simp at n)

def port (t : K) : Lagoon (RatFunc K) K where
  Res x a := ∃ p q : K[X], q.eval t ≠ 0 ∧
    x = float p/float q ∧ a = p.eval t / q.eval t
  unique' := by
    rintro x a b ⟨p,q,n,rfl,rfl⟩ ⟨r,s,m,h,rfl⟩
    rw [div_eq_div_iff (afloat n) (afloat m),← map_mul,← map_mul,float_inj.eq_iff] at h
    rw [div_eq_div_iff n m,← eval_mul,h,eval_mul]
  one := ⟨1,1,by simp,by simp,by simp⟩
  sub' := by
    rintro x y a b ⟨p,q,n,rfl,rfl⟩ ⟨r,s,m,rfl,rfl⟩
    exact ⟨p*s-q*r,q*s,by rw [eval_mul]; exact mul_ne_zero n m,
      by rw [map_sub,map_mul,map_mul,map_mul,div_sub_div _ _ (afloat n) (afloat m)],
      by rw [eval_sub,eval_mul,eval_mul,eval_mul,div_sub_div _ _ n m]⟩
  mul' := by
    rintro x y a b ⟨p,q,n,rfl,rfl⟩ ⟨r,s,m,rfl,rfl⟩
    exact ⟨p*r,q*s,by rw [eval_mul]; exact mul_ne_zero n m,
      by rw [map_mul,map_mul,div_mul_div_comm],
      by rw [eval_mul,eval_mul,div_mul_div_comm]⟩
  huge_inv := by
    intro x n
    have d : x.denom.eval t = 0 := by
      by_contra m; exact n ⟨_,_,_,m,(x.num_div_denom).symm,rfl⟩
    obtain ⟨a,b,h⟩ := x.isCoprime_num_denom
    refine ⟨x.denom,x.num,?_,?_,by simp [d]⟩
    · intro k
      simpa [d,k] using congrArg (eval t) h
    · exact (congrArg Inv.inv x.num_div_denom.symm).trans (inv_div _ _)

lemma dock (t : K) (p : K[X]) : (port t).Res (float p) (p.eval t) :=
  ⟨p,1,by simp,by simp,by simp⟩

def drift (g : K →+* K) : RatFunc K →+* RatFunc K :=
  IsFractionRing.lift (g := float.comp (mapRingHom g))
    (float_inj.comp (map_injective g g.injective))

lemma drift_float (g : K →+* K) (p : K[X]) :
    drift g (float p) = float (p.map g) :=
  IsFractionRing.lift_algebraMap _ _

lemma moored (g : K →+* K) (t : K) (e : g t = t)
    {x : RatFunc K} {a : K} (h : (port t).Res x a) : (port t).Res (drift g x) (g a) := by
  obtain ⟨p,q,n,rfl,rfl⟩ := h
  have k (p : K[X]) : (p.map g).eval t = g (p.eval t) := by rw [← eval_map_apply,e]
  exact ⟨p.map g,q.map g,by rw [k]; exact fun h0 => n (g.injective (h0.trans g.map_zero.symm)),
    by rw [map_div₀,drift_float,drift_float],
    by rw [map_div₀,k,k]⟩

open OAI.NumberTheory.RankCircuits.XL.EC.Star North Gal

abbrev Fiber (A B : ℚ[X]) : WeierstrassCurve (RatFunc QB) :=
  short (float (A.map (Rat.castHom QB))) (float (B.map (Rat.castHom QB)))

variable {A B : ℚ[X]}

def breeze (g : QB →+* QB) : Pt (Fiber A B) →+ Pt (Fiber A B) :=
  Pt.map (drift g) (by
    apply short_ext <;>
      simp only [Fiber,WeierstrassCurve.map_a₄,WeierstrassCurve.map_a₆,short_a,short_b,
        drift_float,map_map,show g.comp (Rat.castHom _) = Rat.castHom QB from Subsingleton.elim ..])

variable {s : ℚ} {E : WeierstrassCurve ℚ} [E.IsElliptic]

abbrev Pier (A B : ℚ[X]) (s : ℚ) (E : WeierstrassCurve ℚ) :=
  (port (s : QB)).Coast (Fiber A B) (spread E QB)

omit [E.IsElliptic] in
lemma pier [E.IsShortNF] (a : A.eval s = E.a₄) (b : B.eval s = E.a₆) :
    Pier A B s E := by
  constructor
  · simp; exact Lagoon.zero _
  · simp; exact Lagoon.zero _
  · simp; exact Lagoon.zero _
  · change (port _).Res _ (Rat.castHom _ E.a₄)
    rw [← a, ← eval_map_apply]
    exact dock _ _
  · change (port _).Res _ (Rat.castHom _ E.a₆)
    rw [← b, ← eval_map_apply]
    exact dock _ _

lemma holds (c : Pier A B s E) (g : QB →+* QB) (P : Pt (Fiber A B)) :
    c.reduce (breeze g P) = Pt.act g (c.reduce P) := by
  apply c.reduce_map
  exact moored g _ (map_ratCast _ _)

lemma aboard [Geometry] (m : Meridian A B) (c : Pier A B s E)
    (Q : Pt (spread E QB)) (hq : 5 • Q = 0) :
    ∃ P, 5 • P = 0 ∧ c.reduce P = Q := by
  obtain ⟨t⟩ := m QB
  have := c.elliptic
  have p : Pose (Fiber A B) (float t.a) (float t.b) :=
    ⟨by rw [← map_H,t.h,map_mul,map_neg,map_ofNat]; rfl,
     by rw [← map_G,t.g,map_mul,map_ofNat]; rfl⟩
  obtain ⟨g,inj⟩ := p.grid ((primitive_zeta (by decide : 5 ≠ 0)).map_of_injective
    (algebraMap QB (RatFunc QB)).injective)
  have k (x) : 5 • g x = 0 := by
    have v : 5 • x = 0 := by
      rw [nsmul_eq_mul, show ((5:ℕ) : ZMod 5 × ZMod 5) = 0 by decide,zero_mul]
    rw [← map_nsmul,v,map_zero]
  obtain ⟨x,hx⟩ := (Geometry.fibrous _).fill (by decide : 5 ≠ 0)
    (fun x => c.reduce (g x)) (by rw [Nat.card_prod,Nat.card_zmod,sq])
    (fun x y e => inj (c.reduce_inj (by norm_num) (k x) (k y) e))
    (fun x => by rw [← map_nsmul,k,map_zero]) hq
  exact ⟨_,k x,hx⟩

open scoped Matrix in
theorem ferry [Geometry] [Ledge] (m : Meridian A B) (c : Pier A B s E)
    {V : GRep p5} (h : Realizes E V)
    {D : WeierstrassCurve ℚ} [D.IsElliptic] {t : ℚ} (d : Pier A B t D) :
    ∃ W : GRep p5, Realizes D W ∧ W.bar = V.bar := by
  obtain ⟨r⟩ := h
  choose f tor spec using fun x => aboard m c _ (r.residue_kill x)
  have n : ((5:ℕ) : QB) ≠ 0 := by norm_num
  let j : Leaf p5 →+ Pt (Fiber A B) :=
    { toFun := f
      map_zero' := c.reduce_inj n (tor 0) (smul_zero _) (by rw [spec,map_zero,map_zero])
      map_add' := fun x y => c.reduce_inj n (tor _) (by rw [smul_add,tor,tor,add_zero])
        (by rw [spec,map_add,map_add,spec,spec]) }
  apply hoist V.bar (d.reduce.comp j)
  · intro x y e
    have u := d.reduce_inj n (tor x) (tor y) e
    exact r.residue_injective (by rw [← spec,← spec,u])
  · intro g x
    have u : breeze g (f x) = f (V.bar.rho g *ᵥ x) :=
      c.reduce_inj n (by rw [← map_nsmul,tor,map_zero]) (tor _)
        (by rw [holds,spec,spec,r.residue_action])
    change Pt.act _ (d.reduce (f x)) = d.reduce (f _)
    rw [← holds,u]
end Harbor
end OAI.NumberTheory.RankCircuits.XL.EC
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.EC.Glow -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.EC

open Reef

variable {F : Type} [Field F] [CharZero F]

def Glow (a b : F) : Prop :=
  ∃ x y : F, Transcendental ℚ x ∧ y^2 = x^3+a*x+b

lemma Glow.scale {a b A B d : F} (h : Glow a b)
    (n : d ≠ 0) (k : IsAlgebraic ℚ d) (s : IsSquare d)
    (ea : A = d^2*a) (eb : B = d^3*b) : Glow A B := by
  obtain ⟨x,y,t,e⟩ := h
  obtain ⟨u,q⟩ := s
  refine ⟨d*x,d*u*y,?_,?_⟩
  · intro alg
    apply t
    rw [show x = (d*x)/d by rw [mul_div_cancel_left₀ _ n]]
    focus (rename_i _ri0 _ri1; exact (Prism.algDiv alg k))
  · rw [ea,eb,mul_pow,e,q]
    ring

lemma Lights.on (l : Lights F) (r : ℚ) : IsSquare (r : F) := by
  obtain ⟨x,e⟩ := l.sqrt r
  exact ⟨x,by rw [← e,sq]⟩

variable {E : WeierstrassCurve ℚ} [E.IsShortNF] [E.IsElliptic]

lemma Glow.spill (g : Glow (E.a₄ : F) E.a₆) : Spill E F := by
  obtain ⟨x,y,t,e⟩ := g
  exact ⟨Pt.mk _ x y (by simpa [spread]), t⟩

lemma ratio {K : Type} [Field K] [CharZero K] {D : WeierstrassCurve K}
    [D.IsShortNF] [D.IsElliptic] {a b : K} (u : a ≠ 0) (v : b ≠ 0)
    (e : D.j * (4*a^3+27*b^2) = 6912*a^3) :
    ∃ r : K, r ≠ 0 ∧ D.a₄ = r^2*a ∧ D.a₆ = r^3*b := by
  have k : D.a₄^3*b^2 = a^3*D.a₆^2 := by focus (rename_i _ri0 _ri1 _ri2 _ri3; exact (Classical.byContradiction fun deny ↦ let _d0 := Kron.interpret 5 (Kron.push K D.a₄ (Kron.push K b (Kron.push K a (Kron.push K D.a₆ (Kron.push K D.j (Kron.fallback K)))))); have _d1 := _d0.add; have _d2 := _d0.mul; have _d3 := Kron.Model.sub _d0; have _d4 := Kron.Model.pow _d0; have _d5 := Kron.interpret_atom 5 (Kron.push K D.a₄ (Kron.push K b (Kron.push K a (Kron.push K D.a₆ (Kron.push K D.j (Kron.fallback K)))))); have _d6 := _d4 D.a₄ (Kron.atom 0) Kron.Bin.one.plus (_d5 0 (Eq.refl true)); have _d7 := _d4 b (Kron.atom 1) Kron.Bin.one.twice (_d5 1 (Eq.refl true)); have _d8 := _d4 a (Kron.atom 2) Kron.Bin.one.plus (_d5 2 (Eq.refl true)); have _d9 := _d4 D.a₆ (Kron.atom 3) Kron.Bin.one.twice (_d5 3 (Eq.refl true)); have _d10 := _d0.num; have _d11 := _d0.neg; have _d12 := _d10 27; have _d13 := _d10 4; have _d14 := _d2 D.j (Kron.atom 4); have _d15 := _d5 4 (Eq.refl true); have _d16 := _d2 (OfNat.ofNat 4) (Kron.basic.num 4); have _d17 := _d2 (OfNat.ofNat 27) (Kron.basic.num 27); have _d18 := _d2 (OfNat.ofNat 6912) (Kron.basic.num 6912); have _d19 := _d10 6912; Wind.boom ((-OfNat.ofNat 27 * D.a₆ ^ 2 + -OfNat.ofNat 4 * D.a₄ ^ 3) * (D.j * (OfNat.ofNat 4 * a ^ OfNat.ofNat 3 + OfNat.ofNat 27 * b ^ OfNat.ofNat 2) - OfNat.ofNat 6912 * a ^ OfNat.ofNat 3) + (OfNat.ofNat 27 * b ^ 2 + OfNat.ofNat 4 * a ^ 3) * (D.j * (OfNat.ofNat 4 * D.a₄ ^ OfNat.ofNat 3 + OfNat.ofNat 27 * D.a₆ ^ OfNat.ofNat 2) - OfNat.ofNat 6912 * D.a₄ ^ OfNat.ofNat 3)) ((D.a₄ ^ OfNat.ofNat 3 * b ^ OfNat.ofNat 2 - a ^ OfNat.ofNat 3 * D.a₆ ^ OfNat.ofNat 2) * OfNat.ofNat 186624) (Wind.eqSum ((-OfNat.ofNat 27 * D.a₆ ^ 2 + -OfNat.ofNat 4 * D.a₄ ^ 3) * (D.j * (OfNat.ofNat 4 * a ^ OfNat.ofNat 3 + OfNat.ofNat 27 * b ^ OfNat.ofNat 2) - OfNat.ofNat 6912 * a ^ OfNat.ofNat 3)) ((OfNat.ofNat 27 * b ^ 2 + OfNat.ofNat 4 * a ^ 3) * (D.j * (OfNat.ofNat 4 * D.a₄ ^ OfNat.ofNat 3 + OfNat.ofNat 27 * D.a₆ ^ OfNat.ofNat 2) - OfNat.ofNat 6912 * D.a₄ ^ OfNat.ofNat 3)) (Wind.eqScale (-OfNat.ofNat 27 * D.a₆ ^ 2 + -OfNat.ofNat 4 * D.a₄ ^ 3) (D.j * (OfNat.ofNat 4 * a ^ OfNat.ofNat 3 + OfNat.ofNat 27 * b ^ OfNat.ofNat 2) - OfNat.ofNat 6912 * a ^ OfNat.ofNat 3) (Wind.eqDifference (D.j * (OfNat.ofNat 4 * a ^ OfNat.ofNat 3 + OfNat.ofNat 27 * b ^ OfNat.ofNat 2)) (OfNat.ofNat 6912 * a ^ OfNat.ofNat 3) e)) (Wind.eqScale (OfNat.ofNat 27 * b ^ 2 + OfNat.ofNat 4 * a ^ 3) (D.j * (OfNat.ofNat 4 * D.a₄ ^ OfNat.ofNat 3 + OfNat.ofNat 27 * D.a₆ ^ OfNat.ofNat 2) - OfNat.ofNat 6912 * D.a₄ ^ OfNat.ofNat 3) (Wind.eqDifference (D.j * (OfNat.ofNat 4 * D.a₄ ^ OfNat.ofNat 3 + OfNat.ofNat 27 * D.a₆ ^ OfNat.ofNat 2)) (OfNat.ofNat 6912 * D.a₄ ^ OfNat.ofNat 3) (short_j D)))) (Wind.neMul (D.a₄ ^ OfNat.ofNat 3 * b ^ OfNat.ofNat 2 - a ^ OfNat.ofNat 3 * D.a₆ ^ OfNat.ofNat 2) (OfNat.ofNat 186624) (Wind.neDifference (D.a₄ ^ OfNat.ofNat 3 * b ^ OfNat.ofNat 2) (a ^ OfNat.ofNat 3 * D.a₆ ^ OfNat.ofNat 2) deny) (Wind.neNat 186623)) (Kron.Model.finish _d0 ((D.a₄ ^ OfNat.ofNat 3 * b ^ OfNat.ofNat 2 - a ^ OfNat.ofNat 3 * D.a₆ ^ OfNat.ofNat 2) * OfNat.ofNat 186624 + ((-OfNat.ofNat 27 * D.a₆ ^ 2 + -OfNat.ofNat 4 * D.a₄ ^ 3) * (D.j * (OfNat.ofNat 4 * a ^ OfNat.ofNat 3 + OfNat.ofNat 27 * b ^ OfNat.ofNat 2) - OfNat.ofNat 6912 * a ^ OfNat.ofNat 3) + (OfNat.ofNat 27 * b ^ 2 + OfNat.ofNat 4 * a ^ 3) * (D.j * (OfNat.ofNat 4 * D.a₄ ^ OfNat.ofNat 3 + OfNat.ofNat 27 * D.a₆ ^ OfNat.ofNat 2) - OfNat.ofNat 6912 * D.a₄ ^ OfNat.ofNat 3))) (Kron.basic.add (Kron.basic.mul (Kron.basic.diff (Kron.basic.mul (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice)) (Kron.basic.mul (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.plus) (Kron.basic.pow (Kron.atom 3) Kron.Bin.one.twice))) (Kron.basic.num 186624)) (Kron.basic.add (Kron.basic.mul (Kron.basic.add (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 27)) (Kron.basic.pow (Kron.atom 3) Kron.Bin.one.twice)) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 4)) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus))) (Kron.basic.diff (Kron.basic.mul (Kron.atom 4) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 4) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.plus)) (Kron.basic.mul (Kron.basic.num 27) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice)))) (Kron.basic.mul (Kron.basic.num 6912) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.plus)))) (Kron.basic.mul (Kron.basic.add (Kron.basic.mul (Kron.basic.num 27) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice)) (Kron.basic.mul (Kron.basic.num 4) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.plus))) (Kron.basic.diff (Kron.basic.mul (Kron.atom 4) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 4) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus)) (Kron.basic.mul (Kron.basic.num 27) (Kron.basic.pow (Kron.atom 3) Kron.Bin.one.twice)))) (Kron.basic.mul (Kron.basic.num 6912) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus)))))) (OfNat.ofNat 0) (Kron.basic.num 0) (_d1 ((D.a₄ ^ OfNat.ofNat 3 * b ^ OfNat.ofNat 2 - a ^ OfNat.ofNat 3 * D.a₆ ^ OfNat.ofNat 2) * OfNat.ofNat 186624) (Kron.basic.mul (Kron.basic.diff (Kron.basic.mul (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice)) (Kron.basic.mul (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.plus) (Kron.basic.pow (Kron.atom 3) Kron.Bin.one.twice))) (Kron.basic.num 186624)) ((-OfNat.ofNat 27 * D.a₆ ^ 2 + -OfNat.ofNat 4 * D.a₄ ^ 3) * (D.j * (OfNat.ofNat 4 * a ^ OfNat.ofNat 3 + OfNat.ofNat 27 * b ^ OfNat.ofNat 2) - OfNat.ofNat 6912 * a ^ OfNat.ofNat 3) + (OfNat.ofNat 27 * b ^ 2 + OfNat.ofNat 4 * a ^ 3) * (D.j * (OfNat.ofNat 4 * D.a₄ ^ OfNat.ofNat 3 + OfNat.ofNat 27 * D.a₆ ^ OfNat.ofNat 2) - OfNat.ofNat 6912 * D.a₄ ^ OfNat.ofNat 3)) (Kron.basic.add (Kron.basic.mul (Kron.basic.add (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 27)) (Kron.basic.pow (Kron.atom 3) Kron.Bin.one.twice)) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 4)) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus))) (Kron.basic.diff (Kron.basic.mul (Kron.atom 4) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 4) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.plus)) (Kron.basic.mul (Kron.basic.num 27) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice)))) (Kron.basic.mul (Kron.basic.num 6912) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.plus)))) (Kron.basic.mul (Kron.basic.add (Kron.basic.mul (Kron.basic.num 27) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice)) (Kron.basic.mul (Kron.basic.num 4) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.plus))) (Kron.basic.diff (Kron.basic.mul (Kron.atom 4) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 4) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus)) (Kron.basic.mul (Kron.basic.num 27) (Kron.basic.pow (Kron.atom 3) Kron.Bin.one.twice)))) (Kron.basic.mul (Kron.basic.num 6912) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus))))) (_d2 (D.a₄ ^ OfNat.ofNat 3 * b ^ OfNat.ofNat 2 - a ^ OfNat.ofNat 3 * D.a₆ ^ OfNat.ofNat 2) (Kron.basic.diff (Kron.basic.mul (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice)) (Kron.basic.mul (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.plus) (Kron.basic.pow (Kron.atom 3) Kron.Bin.one.twice))) (OfNat.ofNat 186624) (Kron.basic.num 186624) (_d3 (D.a₄ ^ OfNat.ofNat 3 * b ^ OfNat.ofNat 2) (Kron.basic.mul (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice)) (a ^ OfNat.ofNat 3 * D.a₆ ^ OfNat.ofNat 2) (Kron.basic.mul (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.plus) (Kron.basic.pow (Kron.atom 3) Kron.Bin.one.twice)) (_d2 (D.a₄ ^ OfNat.ofNat 3) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus) (b ^ OfNat.ofNat 2) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice) _d6 _d7) (_d2 (a ^ OfNat.ofNat 3) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.plus) (D.a₆ ^ OfNat.ofNat 2) (Kron.basic.pow (Kron.atom 3) Kron.Bin.one.twice) _d8 _d9)) (_d10 186624)) (_d1 ((-OfNat.ofNat 27 * D.a₆ ^ 2 + -OfNat.ofNat 4 * D.a₄ ^ 3) * (D.j * (OfNat.ofNat 4 * a ^ OfNat.ofNat 3 + OfNat.ofNat 27 * b ^ OfNat.ofNat 2) - OfNat.ofNat 6912 * a ^ OfNat.ofNat 3)) (Kron.basic.mul (Kron.basic.add (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 27)) (Kron.basic.pow (Kron.atom 3) Kron.Bin.one.twice)) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 4)) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus))) (Kron.basic.diff (Kron.basic.mul (Kron.atom 4) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 4) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.plus)) (Kron.basic.mul (Kron.basic.num 27) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice)))) (Kron.basic.mul (Kron.basic.num 6912) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.plus)))) ((OfNat.ofNat 27 * b ^ 2 + OfNat.ofNat 4 * a ^ 3) * (D.j * (OfNat.ofNat 4 * D.a₄ ^ OfNat.ofNat 3 + OfNat.ofNat 27 * D.a₆ ^ OfNat.ofNat 2) - OfNat.ofNat 6912 * D.a₄ ^ OfNat.ofNat 3)) (Kron.basic.mul (Kron.basic.add (Kron.basic.mul (Kron.basic.num 27) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice)) (Kron.basic.mul (Kron.basic.num 4) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.plus))) (Kron.basic.diff (Kron.basic.mul (Kron.atom 4) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 4) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus)) (Kron.basic.mul (Kron.basic.num 27) (Kron.basic.pow (Kron.atom 3) Kron.Bin.one.twice)))) (Kron.basic.mul (Kron.basic.num 6912) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus)))) (_d2 (-OfNat.ofNat 27 * D.a₆ ^ 2 + -OfNat.ofNat 4 * D.a₄ ^ 3) (Kron.basic.add (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 27)) (Kron.basic.pow (Kron.atom 3) Kron.Bin.one.twice)) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 4)) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus))) (D.j * (OfNat.ofNat 4 * a ^ OfNat.ofNat 3 + OfNat.ofNat 27 * b ^ OfNat.ofNat 2) - OfNat.ofNat 6912 * a ^ OfNat.ofNat 3) (Kron.basic.diff (Kron.basic.mul (Kron.atom 4) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 4) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.plus)) (Kron.basic.mul (Kron.basic.num 27) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice)))) (Kron.basic.mul (Kron.basic.num 6912) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.plus))) (_d1 (-OfNat.ofNat 27 * D.a₆ ^ 2) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 27)) (Kron.basic.pow (Kron.atom 3) Kron.Bin.one.twice)) (-OfNat.ofNat 4 * D.a₄ ^ 3) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 4)) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus)) (_d2 (-OfNat.ofNat 27) (Kron.basic.neg (Kron.basic.num 27)) (D.a₆ ^ 2) (Kron.basic.pow (Kron.atom 3) Kron.Bin.one.twice) (_d11 (OfNat.ofNat 27) (Kron.basic.num 27) _d12) _d9) (_d2 (-OfNat.ofNat 4) (Kron.basic.neg (Kron.basic.num 4)) (D.a₄ ^ 3) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus) (_d11 (OfNat.ofNat 4) (Kron.basic.num 4) _d13) _d6)) (_d3 (D.j * (OfNat.ofNat 4 * a ^ OfNat.ofNat 3 + OfNat.ofNat 27 * b ^ OfNat.ofNat 2)) (Kron.basic.mul (Kron.atom 4) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 4) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.plus)) (Kron.basic.mul (Kron.basic.num 27) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice)))) (OfNat.ofNat 6912 * a ^ OfNat.ofNat 3) (Kron.basic.mul (Kron.basic.num 6912) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.plus)) (_d14 (OfNat.ofNat 4 * a ^ OfNat.ofNat 3 + OfNat.ofNat 27 * b ^ OfNat.ofNat 2) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 4) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.plus)) (Kron.basic.mul (Kron.basic.num 27) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice))) _d15 (_d1 (OfNat.ofNat 4 * a ^ OfNat.ofNat 3) (Kron.basic.mul (Kron.basic.num 4) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.plus)) (OfNat.ofNat 27 * b ^ OfNat.ofNat 2) (Kron.basic.mul (Kron.basic.num 27) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice)) (_d16 (a ^ OfNat.ofNat 3) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.plus) _d13 _d8) (_d17 (b ^ OfNat.ofNat 2) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice) _d12 _d7))) (_d18 (a ^ OfNat.ofNat 3) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.plus) _d19 _d8))) (_d2 (OfNat.ofNat 27 * b ^ 2 + OfNat.ofNat 4 * a ^ 3) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 27) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice)) (Kron.basic.mul (Kron.basic.num 4) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.plus))) (D.j * (OfNat.ofNat 4 * D.a₄ ^ OfNat.ofNat 3 + OfNat.ofNat 27 * D.a₆ ^ OfNat.ofNat 2) - OfNat.ofNat 6912 * D.a₄ ^ OfNat.ofNat 3) (Kron.basic.diff (Kron.basic.mul (Kron.atom 4) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 4) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus)) (Kron.basic.mul (Kron.basic.num 27) (Kron.basic.pow (Kron.atom 3) Kron.Bin.one.twice)))) (Kron.basic.mul (Kron.basic.num 6912) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus))) (_d1 (OfNat.ofNat 27 * b ^ 2) (Kron.basic.mul (Kron.basic.num 27) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice)) (OfNat.ofNat 4 * a ^ 3) (Kron.basic.mul (Kron.basic.num 4) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.plus)) (_d2 (OfNat.ofNat 27) (Kron.basic.num 27) (b ^ 2) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice) _d12 _d7) (_d2 (OfNat.ofNat 4) (Kron.basic.num 4) (a ^ 3) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.plus) _d13 _d8)) (_d3 (D.j * (OfNat.ofNat 4 * D.a₄ ^ OfNat.ofNat 3 + OfNat.ofNat 27 * D.a₆ ^ OfNat.ofNat 2)) (Kron.basic.mul (Kron.atom 4) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 4) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus)) (Kron.basic.mul (Kron.basic.num 27) (Kron.basic.pow (Kron.atom 3) Kron.Bin.one.twice)))) (OfNat.ofNat 6912 * D.a₄ ^ OfNat.ofNat 3) (Kron.basic.mul (Kron.basic.num 6912) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus)) (_d14 (OfNat.ofNat 4 * D.a₄ ^ OfNat.ofNat 3 + OfNat.ofNat 27 * D.a₆ ^ OfNat.ofNat 2) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 4) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus)) (Kron.basic.mul (Kron.basic.num 27) (Kron.basic.pow (Kron.atom 3) Kron.Bin.one.twice))) _d15 (_d1 (OfNat.ofNat 4 * D.a₄ ^ OfNat.ofNat 3) (Kron.basic.mul (Kron.basic.num 4) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus)) (OfNat.ofNat 27 * D.a₆ ^ OfNat.ofNat 2) (Kron.basic.mul (Kron.basic.num 27) (Kron.basic.pow (Kron.atom 3) Kron.Bin.one.twice)) (_d16 (D.a₄ ^ OfNat.ofNat 3) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus) _d13 _d6) (_d17 (D.a₆ ^ OfNat.ofNat 2) (Kron.basic.pow (Kron.atom 3) Kron.Bin.one.twice) _d12 _d9))) (_d18 (D.a₄ ^ OfNat.ofNat 3) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus) _d19 _d6))))) (Kron.Model.zero _d0) (Eq.refl true))))
  have x : D.a₄ ≠ 0 := by focus (rename_i _ri0 _ _ri2 _ri3; exact (Classical.byContradiction fun deny ↦ have _d0 := Wind.neMul; let _d1 := Kron.interpret 4 (Kron.push K a (Kron.push K D.a₄ (Kron.push K D.a₆ (Kron.push K b (Kron.fallback K))))); have _d2 := _d1.add; have _d3 := _d1.mul; have _d4 := Kron.interpret_atom 4 (Kron.push K a (Kron.push K D.a₄ (Kron.push K D.a₆ (Kron.push K b (Kron.fallback K))))); have _d5 := _d4 0 (Eq.refl true); have _d6 := _d3 (a ^ 2) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice); have _d7 := Kron.Model.pow _d1; have _d8 := _d7 a (Kron.atom 0); have _d9 := _d8 Kron.Bin.one.twice _d5; have _d10 := _d1.num; have _d11 := _d10 4; have _d12 := _d7 D.a₄ (Kron.atom 1); have _d13 := _d4 1 (Eq.refl true); have _d14 := _d12 Kron.Bin.one.plus _d13; have _d15 := _d10 27; have _d16 := _d7 D.a₆ (Kron.atom 2) Kron.Bin.one.twice (_d4 2 (Eq.refl true)); have _d17 := _d7 b (Kron.atom 3) Kron.Bin.one.twice (_d4 3 (Eq.refl true)); have _d18 := _d1.neg; Wind.boom (OfNat.ofNat 27 * (D.a₄ ^ OfNat.ofNat 3 * b ^ OfNat.ofNat 2 - a ^ OfNat.ofNat 3 * D.a₆ ^ OfNat.ofNat 2) + (-OfNat.ofNat 4 * (a ^ 2 * a) + -OfNat.ofNat 27 * b ^ 2) * D.a₄ ^ 2 * D.a₄) (a * (a ^ 2 * (OfNat.ofNat 4 * D.a₄ ^ OfNat.ofNat 3 + OfNat.ofNat 27 * D.a₆ ^ OfNat.ofNat 2))) (Wind.eqSum (OfNat.ofNat 27 * (D.a₄ ^ OfNat.ofNat 3 * b ^ OfNat.ofNat 2 - a ^ OfNat.ofNat 3 * D.a₆ ^ OfNat.ofNat 2)) ((-OfNat.ofNat 4 * (a ^ 2 * a) + -OfNat.ofNat 27 * b ^ 2) * D.a₄ ^ 2 * D.a₄) (Wind.eqScale (OfNat.ofNat 27) (D.a₄ ^ OfNat.ofNat 3 * b ^ OfNat.ofNat 2 - a ^ OfNat.ofNat 3 * D.a₆ ^ OfNat.ofNat 2) (Wind.eqDifference (D.a₄ ^ OfNat.ofNat 3 * b ^ OfNat.ofNat 2) (a ^ OfNat.ofNat 3 * D.a₆ ^ OfNat.ofNat 2) k)) (Wind.eqScale ((-OfNat.ofNat 4 * (a ^ 2 * a) + -OfNat.ofNat 27 * b ^ 2) * D.a₄ ^ 2) D.a₄ (Classical.byContradiction deny))) (_d0 a (a ^ 2 * (OfNat.ofNat 4 * D.a₄ ^ OfNat.ofNat 3 + OfNat.ofNat 27 * D.a₆ ^ OfNat.ofNat 2)) u (_d0 (a ^ 2) (OfNat.ofNat 4 * D.a₄ ^ OfNat.ofNat 3 + OfNat.ofNat 27 * D.a₆ ^ OfNat.ofNat 2) (Wind.nePow a 2 u) (short_nd D))) (Kron.Model.finish _d1 (a * (a ^ 2 * (OfNat.ofNat 4 * D.a₄ ^ OfNat.ofNat 3 + OfNat.ofNat 27 * D.a₆ ^ OfNat.ofNat 2)) + (OfNat.ofNat 27 * (D.a₄ ^ OfNat.ofNat 3 * b ^ OfNat.ofNat 2 - a ^ OfNat.ofNat 3 * D.a₆ ^ OfNat.ofNat 2) + (-OfNat.ofNat 4 * (a ^ 2 * a) + -OfNat.ofNat 27 * b ^ 2) * D.a₄ ^ 2 * D.a₄)) (Kron.basic.add (Kron.basic.mul (Kron.atom 0) (Kron.basic.mul (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 4) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.plus)) (Kron.basic.mul (Kron.basic.num 27) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.twice))))) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 27) (Kron.basic.diff (Kron.basic.mul (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.plus) (Kron.basic.pow (Kron.atom 3) Kron.Bin.one.twice)) (Kron.basic.mul (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.twice)))) (Kron.basic.mul (Kron.basic.mul (Kron.basic.add (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 4)) (Kron.basic.mul (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice) (Kron.atom 0))) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 27)) (Kron.basic.pow (Kron.atom 3) Kron.Bin.one.twice))) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice)) (Kron.atom 1)))) (OfNat.ofNat 0) (Kron.basic.num 0) (_d2 (a * (a ^ 2 * (OfNat.ofNat 4 * D.a₄ ^ OfNat.ofNat 3 + OfNat.ofNat 27 * D.a₆ ^ OfNat.ofNat 2))) (Kron.basic.mul (Kron.atom 0) (Kron.basic.mul (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 4) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.plus)) (Kron.basic.mul (Kron.basic.num 27) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.twice))))) (OfNat.ofNat 27 * (D.a₄ ^ OfNat.ofNat 3 * b ^ OfNat.ofNat 2 - a ^ OfNat.ofNat 3 * D.a₆ ^ OfNat.ofNat 2) + (-OfNat.ofNat 4 * (a ^ 2 * a) + -OfNat.ofNat 27 * b ^ 2) * D.a₄ ^ 2 * D.a₄) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 27) (Kron.basic.diff (Kron.basic.mul (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.plus) (Kron.basic.pow (Kron.atom 3) Kron.Bin.one.twice)) (Kron.basic.mul (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.twice)))) (Kron.basic.mul (Kron.basic.mul (Kron.basic.add (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 4)) (Kron.basic.mul (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice) (Kron.atom 0))) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 27)) (Kron.basic.pow (Kron.atom 3) Kron.Bin.one.twice))) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice)) (Kron.atom 1))) (_d3 a (Kron.atom 0) (a ^ 2 * (OfNat.ofNat 4 * D.a₄ ^ OfNat.ofNat 3 + OfNat.ofNat 27 * D.a₆ ^ OfNat.ofNat 2)) (Kron.basic.mul (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 4) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.plus)) (Kron.basic.mul (Kron.basic.num 27) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.twice)))) _d5 (_d6 (OfNat.ofNat 4 * D.a₄ ^ OfNat.ofNat 3 + OfNat.ofNat 27 * D.a₆ ^ OfNat.ofNat 2) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 4) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.plus)) (Kron.basic.mul (Kron.basic.num 27) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.twice))) _d9 (_d2 (OfNat.ofNat 4 * D.a₄ ^ OfNat.ofNat 3) (Kron.basic.mul (Kron.basic.num 4) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.plus)) (OfNat.ofNat 27 * D.a₆ ^ OfNat.ofNat 2) (Kron.basic.mul (Kron.basic.num 27) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.twice)) (_d3 (OfNat.ofNat 4) (Kron.basic.num 4) (D.a₄ ^ OfNat.ofNat 3) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.plus) _d11 _d14) (_d3 (OfNat.ofNat 27) (Kron.basic.num 27) (D.a₆ ^ OfNat.ofNat 2) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.twice) _d15 _d16)))) (_d2 (OfNat.ofNat 27 * (D.a₄ ^ OfNat.ofNat 3 * b ^ OfNat.ofNat 2 - a ^ OfNat.ofNat 3 * D.a₆ ^ OfNat.ofNat 2)) (Kron.basic.mul (Kron.basic.num 27) (Kron.basic.diff (Kron.basic.mul (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.plus) (Kron.basic.pow (Kron.atom 3) Kron.Bin.one.twice)) (Kron.basic.mul (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.twice)))) ((-OfNat.ofNat 4 * (a ^ 2 * a) + -OfNat.ofNat 27 * b ^ 2) * D.a₄ ^ 2 * D.a₄) (Kron.basic.mul (Kron.basic.mul (Kron.basic.add (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 4)) (Kron.basic.mul (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice) (Kron.atom 0))) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 27)) (Kron.basic.pow (Kron.atom 3) Kron.Bin.one.twice))) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice)) (Kron.atom 1)) (_d3 (OfNat.ofNat 27) (Kron.basic.num 27) (D.a₄ ^ OfNat.ofNat 3 * b ^ OfNat.ofNat 2 - a ^ OfNat.ofNat 3 * D.a₆ ^ OfNat.ofNat 2) (Kron.basic.diff (Kron.basic.mul (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.plus) (Kron.basic.pow (Kron.atom 3) Kron.Bin.one.twice)) (Kron.basic.mul (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.twice))) _d15 (Kron.Model.sub _d1 (D.a₄ ^ OfNat.ofNat 3 * b ^ OfNat.ofNat 2) (Kron.basic.mul (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.plus) (Kron.basic.pow (Kron.atom 3) Kron.Bin.one.twice)) (a ^ OfNat.ofNat 3 * D.a₆ ^ OfNat.ofNat 2) (Kron.basic.mul (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.twice)) (_d3 (D.a₄ ^ OfNat.ofNat 3) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.plus) (b ^ OfNat.ofNat 2) (Kron.basic.pow (Kron.atom 3) Kron.Bin.one.twice) _d14 _d17) (_d3 (a ^ OfNat.ofNat 3) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus) (D.a₆ ^ OfNat.ofNat 2) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.twice) (_d8 Kron.Bin.one.plus _d5) _d16))) (_d3 ((-OfNat.ofNat 4 * (a ^ 2 * a) + -OfNat.ofNat 27 * b ^ 2) * D.a₄ ^ 2) (Kron.basic.mul (Kron.basic.add (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 4)) (Kron.basic.mul (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice) (Kron.atom 0))) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 27)) (Kron.basic.pow (Kron.atom 3) Kron.Bin.one.twice))) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice)) D.a₄ (Kron.atom 1) (_d3 (-OfNat.ofNat 4 * (a ^ 2 * a) + -OfNat.ofNat 27 * b ^ 2) (Kron.basic.add (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 4)) (Kron.basic.mul (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice) (Kron.atom 0))) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 27)) (Kron.basic.pow (Kron.atom 3) Kron.Bin.one.twice))) (D.a₄ ^ 2) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice) (_d2 (-OfNat.ofNat 4 * (a ^ 2 * a)) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 4)) (Kron.basic.mul (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice) (Kron.atom 0))) (-OfNat.ofNat 27 * b ^ 2) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 27)) (Kron.basic.pow (Kron.atom 3) Kron.Bin.one.twice)) (_d3 (-OfNat.ofNat 4) (Kron.basic.neg (Kron.basic.num 4)) (a ^ 2 * a) (Kron.basic.mul (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice) (Kron.atom 0)) (_d18 (OfNat.ofNat 4) (Kron.basic.num 4) _d11) (_d6 a (Kron.atom 0) _d9 _d5)) (_d3 (-OfNat.ofNat 27) (Kron.basic.neg (Kron.basic.num 27)) (b ^ 2) (Kron.basic.pow (Kron.atom 3) Kron.Bin.one.twice) (_d18 (OfNat.ofNat 27) (Kron.basic.num 27) _d15) _d17)) (_d12 Kron.Bin.one.twice _d13)) _d13))) (Kron.Model.zero _d1) (Eq.refl true))))
  have y : D.a₆ ≠ 0 := by grind
  refine ⟨(a*D.a₆)/(b*D.a₄),div_ne_zero (mul_ne_zero u y) (mul_ne_zero v x),?_,?_⟩ <;>
    field_simp <;> grind

lemma glow_spill (l : Lights F) (a b : ℚ) (u : a ≠ 0) (v : b ≠ 0)
    (e : E.j * (4*a^3+27*b^2) = 6912*a^3)
    (g : Glow (a : F) b) : Spill E F := by
  obtain ⟨r,n,x,y⟩ := ratio u v e
  exact Glow.spill (g.scale (Rat.cast_ne_zero.mpr n) (by focus (rename_i _ri0 _ri1 _ _; exact (Prism.algRat F r)))
    (l.on r) (by exact_mod_cast x) (by exact_mod_cast y))

variable {D : WeierstrassCurve F} [D.IsShortNF] [D.IsElliptic]

omit [CharZero F] [D.IsShortNF] [D.IsElliptic] in
lemma Full.pair (f : Full D) (n : ℕ) [Fact (1 < n)] :
    ∃ P Q : Pt D, P ≠ 0 ∧ Q ≠ 0 ∧ n • P = 0 ∧ n • Q = 0 ∧ P.x ≠ Q.x := by
  obtain ⟨g,h⟩ := f n (Nat.ne_of_gt (lt_trans (by decide : 0 < 1) Fact.out))
  have p : g (1,0) ≠ 0 := fun e => by
    have := congrArg Prod.fst (h (e.trans (map_zero g).symm))
    exact one_ne_zero this
  have q : g (0,1) ≠ 0 := fun e => by
    have := congrArg Prod.snd (h (e.trans (map_zero g).symm))
    exact one_ne_zero this
  have t (z) : n • g z = 0 := by
    have m : n • z = 0 := by ext <;> simp [nsmul_eq_mul]
    rw [← map_nsmul,m,map_zero]
  refine ⟨_,_,p,q,t _,t _,(Pt.x_eq_iff p q).not.mpr ?_⟩
  rintro (e|e)
  · exact one_ne_zero (congrArg Prod.fst (h e))
  rw [← map_neg] at e
  simpa using congrArg Prod.fst (h e)

lemma Full.cube (f : Full D) : ∃ g : F, g^3 = D.j := by
  obtain ⟨P,Q,p,q,s,t,d⟩ := f.pair 3
  obtain ⟨g,e,_⟩ := Coral.embers ⟨_,coral d (flex p s) (flex q t)⟩
  exact ⟨g,e⟩

lemma Full.root (f : Full D) {a b : F} (u : a ≠ 0) (v : b ≠ 0)
    (e : D.j * (4*a^3+27*b^2) = 6912*a^3) :
    ∃ x : F, x^3+a*x+b = 0 := by
  obtain ⟨r,n,h,g⟩ := ratio u v e
  obtain ⟨P,_,p,_,s,_⟩ := f.pair 2
  rw [two_smul,← Pt.dy_eq_zero_iff p] at s
  have y : P.y = 0 := by simpa [Pt.dy] using s
  refine ⟨P.x / r,?_⟩
  have k := seqn p
  rw [y,h,g] at k
  field_simp
  grind

lemma Full.cubic (f : Full D) (t : Transcendental ℚ D.j)
    (u h b e g : F) (n : u ≠ 0)
    (p : D.j*u = h*b^3) (q : (D.j-1728)*u = e*g^2) :
    ∃ x : F, e*x^3-3*h*b*x+2*h*g = 0 := by
  have j0 : D.j ≠ 0 := fun r => t (by rw [r]; focus (rename_i _ri0 _ri1 _ _; exact (Prism.algZero F ())))
  have j1 : D.j ≠ 1728 := fun r => t (by rw [r]; focus (rename_i _ri0 _ri1 _ _; exact (Prism.algNum F 1728 ())))
  have nh : h ≠ 0 := by grind
  have ne : e ≠ 0 := by grind
  have A : -3*h*b*e ≠ 0 := by grind
  have B : 2*h*g*e^2 ≠ 0 := by grind
  obtain ⟨x,k⟩ := f.root A B (by grind)
  refine ⟨x/e,?_⟩
  field_simp
  grind
end OAI.NumberTheory.RankCircuits.XL.EC
end
end
end


