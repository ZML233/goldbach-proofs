import Conjectures.Bsd.LfunctionRational.Part12
import Conjectures.Bsd.LfunctionRational.Part20
import Conjectures.Bsd.LfunctionRational.Part80
import Conjectures.Bsd.LfunctionRational.Part81
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-
Adapted from OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics.
-/

/- @MOD OAI.NumberTheory.RankCircuits.XL.EC.Rudder -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.EC

open Reef

namespace Rudder

variable {F : Type} [Field F]


def H (t : F) := t^2+5*t+13
def L (t : F) := t^4+7*t^3+20*t^2+19*t+1
def E (t : F) := t^2+6*t+13
def G (t : F) := t^6+10*t^5+46*t^4+108*t^3+122*t^2+38*t-1

lemma split (t : F) : H t * L t ^ 3 = E t * G t ^ 2 + 1728*t := by
  unfold H L E G
  ring


def I (A B : F) := 16*(A^2-3*B)
def disc (A B c : F) := 16*A^2*B^2-64*B^3-16*A^3*c-27*c^2+72*A*B*c

variable [CharZero F]

private lemma invariant (A B c U V p t : F)
    (e : V = U+p)
    (quad : (p-1)*U^2 + (p^3+p-1)*U + p^4 = 0)
    (p0 : p ≠ 0) (p1 : p-1 ≠ 0)
    (t' : t = -(p^3+p^2-4*p+1)/(p*(p-1)))
    (u1 : U+1 ≠ 0) (v1 : V+1 ≠ 0)
    (c0 : c ≠ 0)
    (ec : c = (U^2*V)/((U+1)*(V+1)))
    (eb : B = (U/(U+1)-c)/2)
    (ea : A = B^2/c-1) :
    I A B ^ 3 * t = disc A B c * (H t * L t ^ 3) := by
  let W := U*(p-1)
  have r : W^2 = -(p^4*(p-1)) + (-(p^3+p-1))*W := by
    dsimp [W]; linear_combination (p-1)*quad
  have s : U = W/(p-1) := (eq_div_iff p1).mpr rfl
  have hWp1 : W + (p - 1) ≠ 0 := by
    intro h0; apply u1; rw [s]; field_simp; linear_combination h0
  have hWp2 : W + (p ^ 2 - 1) ≠ 0 := by
    intro h0; apply v1; rw [e, s]; field_simp; linear_combination h0
  have hU1 : U + 1 = (W + (p - 1)) / (p - 1) := by rw [s]; field_simp
  have hV1 : V + 1 = (W + (p ^ 2 - 1)) / (p - 1) := by rw [e, s]; field_simp; ring
  have hV : V = (W + p * (p - 1)) / (p - 1) := by rw [e, s]; field_simp
  let cN : F := p^5*W + 2*p^4*W - p^3*W - p^2*W - p*W + W + p^8 - p^6 - p^5 + p^4
  let BN : F := -p^5*W - 2*p^4*W + p^3*W + p^2*W + 2*p*W - W - p^8 + p^6 + 2*p^5 - p^4
  let AN : F := p^7*W - 4*p^5*W + 3*p^4*W - 2*p^3*W + 7*p^2*W - 5*p*W + W + p^10 - 2*p^9 - 5*p^7 + 18*p^6 - 17*p^5 + 7*p^4 - p^3
  let IN : F := p^17*W - 4*p^16*W - p^15*W + 31*p^14*W - 56*p^13*W + 117*p^11*W - 156*p^10*W + 65*p^9*W + 39*p^8*W - 65*p^7*W + 78*p^6*W - 130*p^5*W + 159*p^4*W - 116*p^3*W + 49*p^2*W - 11*p*W + W + p^20 - 5*p^19 + 5*p^18 + 22*p^17 - 78*p^16 + 104*p^15 - 39*p^14 - 91*p^13 + 195*p^12 - 234*p^11 + 247*p^10 - 247*p^9 + 208*p^8 - 127*p^7 + 50*p^6 - 11*p^5 + p^4
  let dN : F := -p^18*W + 3*p^17*W + 2*p^16*W - 24*p^15*W + 38*p^14*W + 2*p^13*W - 61*p^12*W + 38*p^11*W + 49*p^10*W - 50*p^9*W - 50*p^8*W + 102*p^7*W - 61*p^6*W + 30*p^5*W - 46*p^4*W + 53*p^3*W - 31*p^2*W + 9*p*W - W - p^21 + 4*p^20 - 2*p^19 - 23*p^18 + 63*p^17 - 58*p^16 - 22*p^15 + 87*p^14 - 36*p^13 - 59*p^12 + 66*p^11 - 9*p^10 - p^9 - 37*p^8 + 52*p^7 - 31*p^6 + 9*p^5 - p^4
  have hc : c = cN / (p ^ 4 * (p - 1)) := by
    have h1 : cN * (W + (p - 1)) * (W + (p ^ 2 - 1)) =
        p ^ 4 * W ^ 2 * (W + p * (p - 1)) := by
      dsimp only [cN]; linear_combination (p^5*W + p^4*W - p^3*W - p^2*W - p*W + W + p^6 - 2*p^4 - p^3 + 2*p^2 + p - 1) * r
    rw [ec, hU1, hV1, hV, s]; field_simp; linear_combination -h1
  have hB : B = BN / (2 * p ^ 4 * (p - 1)) := by
    have h2 : BN * (W + (p - 1)) = p ^ 4 * (p - 1) * W - cN * (W + (p - 1)) := by
      dsimp only [BN, cN]; linear_combination (p) * r
    have hUdiv : U / (U + 1) = W / (W + (p - 1)) := by rw [hU1, s]; field_simp
    rw [eb, hUdiv, hc]; field_simp; linear_combination -h2
  have hA : A = AN / (4 * p ^ 4 * (p - 1) ^ 3) := by
    have h3 : (AN + 4 * p ^ 4 * (p - 1) ^ 3) * cN = BN ^ 2 * (p - 1) ^ 2 := by
      dsimp only [AN, BN, cN]; linear_combination (p^7 + 2*p^6 - p^5 - 2*p^4 + p^3) * r
    have hAc : (A + 1) * c = B ^ 2 := by rw [ea]; field_simp; ring
    apply mul_right_cancel₀ c0
    have hgoal : (A + 1) * c = (AN / (4 * p ^ 4 * (p - 1) ^ 3) + 1) * c := by
      rw [hAc, hB, hc]
      calc (BN / (2 * p ^ 4 * (p - 1))) ^ 2
          = (BN ^ 2 * (p - 1) ^ 2) / (4 * p ^ 8 * (p - 1) ^ 4) := by field_simp; ring
        _ = ((AN + 4 * p ^ 4 * (p - 1) ^ 3) * cN) / (4 * p ^ 8 * (p - 1) ^ 4) := by rw [h3]
        _ = (AN / (4 * p ^ 4 * (p - 1) ^ 3) + 1) * (cN / (p ^ 4 * (p - 1))) := by field_simp
    linear_combination hgoal
  have hI : I A B = IN / (p ^ 8 * (p - 1) ^ 6) := by
    have h4 : IN = AN ^ 2 - 24 * BN * p ^ 4 * (p - 1) ^ 5 := by
      dsimp only [IN, AN, BN]; linear_combination (-p^14 + 8*p^12 - 6*p^11 - 12*p^10 + 10*p^9 - 15*p^8 + 66*p^7 - 86*p^6 + 66*p^5 - 75*p^4 + 74*p^3 - 39*p^2 + 10*p - 1) * r
    unfold I; rw [hA, hB]
    calc 16 * ((AN / (4 * p ^ 4 * (p - 1) ^ 3)) ^ 2 - 3 * (BN / (2 * p ^ 4 * (p - 1))))
        = (AN ^ 2 - 24 * BN * p ^ 4 * (p - 1) ^ 5) / (p ^ 8 * (p - 1) ^ 6) := by field_simp; ring
      _ = IN / (p ^ 8 * (p - 1) ^ 6) := by rw [h4]
  have hd : disc A B c = dN / (p ^ 11 * (p - 1) ^ 5) := by
    have h5 : 4 * dN * p ^ 5 * (p - 1) ^ 5 =
        AN ^ 2 * BN ^ 2 * (p - 1) ^ 2 - 32 * BN ^ 3 * p ^ 4 * (p - 1) ^ 7 -
        AN ^ 3 * cN - 108 * cN ^ 2 * p ^ 8 * (p - 1) ^ 8 +
        36 * AN * BN * cN * p ^ 4 * (p - 1) ^ 5 := by
      dsimp only [dN, AN, BN, cN]; linear_combination (p^21*W^2 + 2*p^20*W^2 - 9*p^19*W^2 - 12*p^18*W^2 + 33*p^17*W^2 + 24*p^16*W^2 - 37*p^15*W^2 - 44*p^14*W^2 - 29*p^13*W^2 + 132*p^12*W^2 + 4*p^11*W^2 - 96*p^10*W^2 + 34*p^9*W^2 - 74*p^8*W^2 + 165*p^7*W^2 - 140*p^6*W^2 + 58*p^5*W^2 - 12*p^4*W^2 + p^3*W^2 + 2*p^24*W - 14*p^22*W + 12*p^21*W + 14*p^20*W - 40*p^19*W + 54*p^18*W + 124*p^17*W - 346*p^16*W - 296*p^15*W + 1636*p^14*W - 2132*p^13*W + 1824*p^12*W - 1880*p^11*W + 2030*p^10*W - 1556*p^9*W + 772*p^8*W - 244*p^7*W + 46*p^6*W - 4*p^5*W + p^27 - 2*p^26 + 3*p^25 - 12*p^24 - 7*p^23 + 156*p^22 - 457*p^21 + 668*p^20 - 113*p^19 - 1872*p^18 + 4236*p^17 - 4440*p^16 + 2270*p^15 - 374*p^14 - 119*p^13 + 616*p^12 - 1722*p^11 + 2348*p^10 - 1871*p^9 + 936*p^8 - 292*p^7 + 52*p^6 - 4*p^5) * r
    unfold disc; rw [hA, hB, hc]
    calc 16 * (AN / (4 * p ^ 4 * (p - 1) ^ 3)) ^ 2 * (BN / (2 * p ^ 4 * (p - 1))) ^ 2 -
        64 * (BN / (2 * p ^ 4 * (p - 1))) ^ 3 -
        16 * (AN / (4 * p ^ 4 * (p - 1) ^ 3)) ^ 3 * (cN / (p ^ 4 * (p - 1))) -
        27 * (cN / (p ^ 4 * (p - 1))) ^ 2 +
        72 * (AN / (4 * p ^ 4 * (p - 1) ^ 3)) * (BN / (2 * p ^ 4 * (p - 1))) * (cN / (p ^ 4 * (p - 1)))
        = (AN ^ 2 * BN ^ 2 * (p - 1) ^ 2 - 32 * BN ^ 3 * p ^ 4 * (p - 1) ^ 7 -
           AN ^ 3 * cN - 108 * cN ^ 2 * p ^ 8 * (p - 1) ^ 8 +
           36 * AN * BN * cN * p ^ 4 * (p - 1) ^ 5) / (4 * p ^ 16 * (p - 1) ^ 10) := by field_simp; ring
      _ = (4 * dN * p ^ 5 * (p - 1) ^ 5) / (4 * p ^ 16 * (p - 1) ^ 10) := by rw [h5]
      _ = dN / (p ^ 11 * (p - 1) ^ 5) := by field_simp
  have h6 : IN ^ 3 * (-(p ^ 3 + p ^ 2 - 4 * p + 1)) =
      dN * ((-(p ^ 3 + p ^ 2 - 4 * p + 1)) ^ 2 + 5 * (-(p ^ 3 + p ^ 2 - 4 * p + 1)) * (p * (p - 1)) + 13 * (p * (p - 1)) ^ 2) *
      ((-(p ^ 3 + p ^ 2 - 4 * p + 1)) ^ 4 + 7 * (-(p ^ 3 + p ^ 2 - 4 * p + 1)) ^ 3 * (p * (p - 1)) +
        20 * (-(p ^ 3 + p ^ 2 - 4 * p + 1)) ^ 2 * (p * (p - 1)) ^ 2 +
        19 * (-(p ^ 3 + p ^ 2 - 4 * p + 1)) * (p * (p - 1)) ^ 3 + (p * (p - 1)) ^ 4) ^ 3 := by
    dsimp only [IN, dN]; linear_combination (-p^54*W + 11*p^53*W - 29*p^52*W - 147*p^51*W + 1096*p^50*W - 1510*p^49*W - 8140*p^48*W + 36343*p^47*W - 26533*p^46*W - 183549*p^45*W + 562847*p^44*W - 264476*p^43*W - 1938101*p^42*W + 4750445*p^41*W - 2238035*p^40*W - 10117993*p^39*W + 23074470*p^38*W - 14567166*p^37*W - 23621070*p^36*W + 61969617*p^35*W - 55666773*p^34*W - 1710345*p^33*W + 66301581*p^32*W - 96426690*p^31*W + 92792638*p^30*W - 68247806*p^29*W + 8641370*p^28*W + 96705004*p^27*W - 202354788*p^26*W + 231449292*p^25*W - 156334564*p^24*W + 22118276*p^23*W + 110180770*p^22*W - 210090730*p^21*W + 264000594*p^20*W - 254017194*p^19*W + 174551974*p^18*W - 53672246*p^17*W - 61729378*p^16*W + 138920320*p^15*W - 171485877*p^14*W + 168004911*p^13*W - 140231485*p^12*W + 100561517*p^11*W - 61380854*p^10*W + 31505836*p^9*W - 13443994*p^8*W + 4714177*p^7*W - 1339964*p^6*W + 303224*p^5*W - 53252*p^4*W + 6985*p^3*W - 643*p^2*W + 37*p*W - W - 2*p^57 + 25*p^56 - 96*p^55 - 147*p^54 + 2424*p^53 - 6787*p^52 - 5943*p^51 + 83287*p^50 - 184310*p^49 - 93089*p^48 + 1325121*p^47 - 2625806*p^46 - 83382*p^45 + 10476698*p^44 - 21095872*p^43 + 9715815*p^42 + 37369942*p^41 - 89537863*p^40 + 79659869*p^39 + 23301663*p^38 - 157835454*p^37 + 222296175*p^36 - 181815507*p^35 + 77887062*p^34 + 66431330*p^33 - 272858209*p^32 + 503003838*p^31 - 607287256*p^30 + 458909168*p^29 - 100472906*p^28 - 309955324*p^27 + 659380504*p^26 - 911602824*p^25 + 1017830758*p^24 - 903755576*p^23 + 565361918*p^22 - 108819368*p^21 - 332268496*p^20 + 681395442*p^19 - 913546204*p^18 + 1015330046*p^17 - 984506621*p^16 + 850108004*p^15 - 665297615*p^14 + 478418016*p^13 - 316669849*p^12 + 190440389*p^11 - 101780623*p^10 + 47220424*p^9 - 18623080*p^8 + 6128459*p^7 - 1652105*p^6 + 357230*p^5 - 60277*p^4 + 7629*p^3 - 680*p^2 + 38*p - 1) * r
  unfold H L; rw [hI, hd, t']; field_simp; linear_combination h6

def Route (j : F) : Prop :=
  ∃ t : F, j*t = H t * L t ^ 3 ∧ IsSquare (E t)

omit [CharZero F] in
private lemma splitRatio (u : F) (nu : u ≠ 0) (n : u ≠ 1) :
    ∃ U : F, U ≠ 0 ∧ U+1 ≠ 0 ∧ u = U/(U+1) := by
  let U := u/(1-u)
  have k : 1-u ≠ 0 := sub_ne_zero.mpr n.symm
  have e : U+1 = (1-u)⁻¹ := by unfold U; field_simp; ring
  exact ⟨U,div_ne_zero nu k,e.trans_ne (inv_ne_zero k),by
    rw [e,div_inv_eq_mul]; exact (div_mul_cancel₀ _ k).symm⟩

private lemma course (j A B c u v w z : F)
    (j' : j*disc A B c = I A B ^ 3) (d : disc A B c ≠ 0)
    (c0 : c ≠ 0)
    (a : A = B^2/c-1) (b : u = 2*B+c)
    (nu : u ≠ 0) (m : u ≠ 1)
    (nv : v ≠ 0) (l : v ≠ 1) (k : u ≠ v)
    (r : u^2*v*1 = c*(1-u))
    (s : v^2*w*u = c*(1-v))
    (t : w^2*z*v = c*(1-w))
    (h : z^2*z*w = c*(1-z)) :
    Route j := by
  obtain ⟨U,U0,U1,eu⟩ := splitRatio u nu m
  obtain ⟨V,V0,V1,ev⟩ := splitRatio v nv l
  let p := V-U
  have e : V = U+p := by dsimp [p]; ring
  have ec : c = U^2*V/((U+1)*(V+1)) := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr m.symm)
    rw [← r,eu,ev]
    field_simp; ring
  have ew : w = U/V := by
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 nv) nu)
    rw [mul_right_comm _ _ w,s,ec,eu,ev]
    field_simp; ring
  have ez : z = p*V/(U+1) := by
    have nw : w ≠ 0 := ew.trans_ne (div_ne_zero U0 V0)
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 nw) nv)
    rw [mul_right_comm _ _ z,t,ec,ew,ev]
    field_simp; dsimp [p]
  have quad : (p-1)*U^2 + (p^3+p-1)*U + p^4 = 0 := by
    have q : U*V/(U+1)^3 ≠ 0 := div_ne_zero (mul_ne_zero U0 V0) (pow_ne_zero _ U1)
    apply mul_left_cancel₀ q
    rw [mul_zero,← sub_eq_zero.mpr h,ez,ew,ec]
    field_simp; dsimp [p]; ring
  have p0 : p ≠ 0 := fun hp => k (by rw [eu,ev,e,hp,add_zero])
  have p1 : p-1 ≠ 0 := by grind
  let T := -(p^3+p^2-4*p+1)/(p*(p-1))
  refine ⟨T,?_,?_⟩
  · apply mul_left_cancel₀ d
    rw [← mul_assoc,mul_comm _ j,j']
    exact invariant A B c U V p T e quad p0 p1 rfl U1 V1 c0 ec
      (by rw [← eu,b]; field_simp; ring) a
  · use (2*(p-1)*U+(p^3+p-1))/(p*(p-1))
    unfold E T
    field_simp
    focus (rename_i _ri0 _; exact (Classical.byContradiction fun deny ↦ let _d0 := Kron.interpret 2 (Kron.push F p (Kron.push F U (Kron.fallback F))); have _d1 := _d0.add; have _d2 := Kron.Model.sub _d0; have _d3 := _d0.mul; have _d4 := _d3 p (Kron.atom 0); have _d5 := Kron.interpret_atom 2 (Kron.push F p (Kron.push F U (Kron.fallback F))); have _d6 := _d5 0 (Eq.refl true); have _d7 := Kron.Model.one _d0; have _d8 := _d0.num; have _d9 := _d8 4; have _d10 := _d1 (p * (p * (p + OfNat.ofNat 1) - OfNat.ofNat 4)) (Kron.basic.mul (Kron.atom 0) (Kron.basic.diff (Kron.basic.mul (Kron.atom 0) (Kron.basic.add (Kron.atom 0) (Kron.basic.num 1))) (Kron.basic.num 4))) (OfNat.ofNat 1) (Kron.basic.num 1) (_d4 (p * (p + OfNat.ofNat 1) - OfNat.ofNat 4) (Kron.basic.diff (Kron.basic.mul (Kron.atom 0) (Kron.basic.add (Kron.atom 0) (Kron.basic.num 1))) (Kron.basic.num 4)) _d6 (_d2 (p * (p + OfNat.ofNat 1)) (Kron.basic.mul (Kron.atom 0) (Kron.basic.add (Kron.atom 0) (Kron.basic.num 1))) (OfNat.ofNat 4) (Kron.basic.num 4) (_d4 (p + OfNat.ofNat 1) (Kron.basic.add (Kron.atom 0) (Kron.basic.num 1)) _d6 (_d1 p (Kron.atom 0) (OfNat.ofNat 1) (Kron.basic.num 1) _d6 _d7)) _d9)) _d7; have _d11 := _d0.neg; have _d12 := _d2 p (Kron.atom 0); have _d13 := _d12 (OfNat.ofNat 1) (Kron.basic.num 1) _d6 _d7; have _d14 := Kron.Model.pow _d0; have _d15 := _d14 p (Kron.atom 0); have _d16 := _d15 Kron.Bin.one.twice _d6; have _d17 := _d5 1 (Eq.refl true); Wind.boom ((-OfNat.ofNat 4 + OfNat.ofNat 4 * p) * ((p - OfNat.ofNat 1) * U ^ OfNat.ofNat 2 + (p ^ OfNat.ofNat 3 + p - OfNat.ofNat 1) * U + p ^ OfNat.ofNat 4)) ((p * (p * (p + OfNat.ofNat 1) - OfNat.ofNat 4) + OfNat.ofNat 1) * (p * (p * (p + OfNat.ofNat 1) - OfNat.ofNat 4) + OfNat.ofNat 1 + -(p * (p - OfNat.ofNat 1) * OfNat.ofNat 6)) + p ^ OfNat.ofNat 2 * (p - OfNat.ofNat 1) ^ OfNat.ofNat 2 * OfNat.ofNat 13 - ((p - OfNat.ofNat 1) * OfNat.ofNat 2 * U + (p * (p ^ OfNat.ofNat 2 + OfNat.ofNat 1) - OfNat.ofNat 1)) ^ OfNat.ofNat 2) (Wind.eqScale (-OfNat.ofNat 4 + OfNat.ofNat 4 * p) ((p - OfNat.ofNat 1) * U ^ OfNat.ofNat 2 + (p ^ OfNat.ofNat 3 + p - OfNat.ofNat 1) * U + p ^ OfNat.ofNat 4) quad) (Wind.neDifference ((p * (p * (p + OfNat.ofNat 1) - OfNat.ofNat 4) + OfNat.ofNat 1) * (p * (p * (p + OfNat.ofNat 1) - OfNat.ofNat 4) + OfNat.ofNat 1 + -(p * (p - OfNat.ofNat 1) * OfNat.ofNat 6)) + p ^ OfNat.ofNat 2 * (p - OfNat.ofNat 1) ^ OfNat.ofNat 2 * OfNat.ofNat 13) (((p - OfNat.ofNat 1) * OfNat.ofNat 2 * U + (p * (p ^ OfNat.ofNat 2 + OfNat.ofNat 1) - OfNat.ofNat 1)) ^ OfNat.ofNat 2) deny) (Kron.Model.finish _d0 ((p * (p * (p + OfNat.ofNat 1) - OfNat.ofNat 4) + OfNat.ofNat 1) * (p * (p * (p + OfNat.ofNat 1) - OfNat.ofNat 4) + OfNat.ofNat 1 + -(p * (p - OfNat.ofNat 1) * OfNat.ofNat 6)) + p ^ OfNat.ofNat 2 * (p - OfNat.ofNat 1) ^ OfNat.ofNat 2 * OfNat.ofNat 13 - ((p - OfNat.ofNat 1) * OfNat.ofNat 2 * U + (p * (p ^ OfNat.ofNat 2 + OfNat.ofNat 1) - OfNat.ofNat 1)) ^ OfNat.ofNat 2 + (-OfNat.ofNat 4 + OfNat.ofNat 4 * p) * ((p - OfNat.ofNat 1) * U ^ OfNat.ofNat 2 + (p ^ OfNat.ofNat 3 + p - OfNat.ofNat 1) * U + p ^ OfNat.ofNat 4)) (Kron.basic.add (Kron.basic.diff (Kron.basic.add (Kron.basic.mul (Kron.basic.add (Kron.basic.mul (Kron.atom 0) (Kron.basic.diff (Kron.basic.mul (Kron.atom 0) (Kron.basic.add (Kron.atom 0) (Kron.basic.num 1))) (Kron.basic.num 4))) (Kron.basic.num 1)) (Kron.basic.add (Kron.basic.add (Kron.basic.mul (Kron.atom 0) (Kron.basic.diff (Kron.basic.mul (Kron.atom 0) (Kron.basic.add (Kron.atom 0) (Kron.basic.num 1))) (Kron.basic.num 4))) (Kron.basic.num 1)) (Kron.basic.neg (Kron.basic.mul (Kron.basic.mul (Kron.atom 0) (Kron.basic.diff (Kron.atom 0) (Kron.basic.num 1))) (Kron.basic.num 6))))) (Kron.basic.mul (Kron.basic.mul (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice) (Kron.basic.pow (Kron.basic.diff (Kron.atom 0) (Kron.basic.num 1)) Kron.Bin.one.twice)) (Kron.basic.num 13))) (Kron.basic.pow (Kron.basic.add (Kron.basic.mul (Kron.basic.mul (Kron.basic.diff (Kron.atom 0) (Kron.basic.num 1)) (Kron.basic.num 2)) (Kron.atom 1)) (Kron.basic.diff (Kron.basic.mul (Kron.atom 0) (Kron.basic.add (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice) (Kron.basic.num 1))) (Kron.basic.num 1))) Kron.Bin.one.twice)) (Kron.basic.mul (Kron.basic.add (Kron.basic.neg (Kron.basic.num 4)) (Kron.basic.mul (Kron.basic.num 4) (Kron.atom 0))) (Kron.basic.add (Kron.basic.add (Kron.basic.mul (Kron.basic.diff (Kron.atom 0) (Kron.basic.num 1)) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice)) (Kron.basic.mul (Kron.basic.diff (Kron.basic.add (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus) (Kron.atom 0)) (Kron.basic.num 1)) (Kron.atom 1))) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice.twice)))) (OfNat.ofNat 0) (Kron.basic.num 0) (_d1 ((p * (p * (p + OfNat.ofNat 1) - OfNat.ofNat 4) + OfNat.ofNat 1) * (p * (p * (p + OfNat.ofNat 1) - OfNat.ofNat 4) + OfNat.ofNat 1 + -(p * (p - OfNat.ofNat 1) * OfNat.ofNat 6)) + p ^ OfNat.ofNat 2 * (p - OfNat.ofNat 1) ^ OfNat.ofNat 2 * OfNat.ofNat 13 - ((p - OfNat.ofNat 1) * OfNat.ofNat 2 * U + (p * (p ^ OfNat.ofNat 2 + OfNat.ofNat 1) - OfNat.ofNat 1)) ^ OfNat.ofNat 2) (Kron.basic.diff (Kron.basic.add (Kron.basic.mul (Kron.basic.add (Kron.basic.mul (Kron.atom 0) (Kron.basic.diff (Kron.basic.mul (Kron.atom 0) (Kron.basic.add (Kron.atom 0) (Kron.basic.num 1))) (Kron.basic.num 4))) (Kron.basic.num 1)) (Kron.basic.add (Kron.basic.add (Kron.basic.mul (Kron.atom 0) (Kron.basic.diff (Kron.basic.mul (Kron.atom 0) (Kron.basic.add (Kron.atom 0) (Kron.basic.num 1))) (Kron.basic.num 4))) (Kron.basic.num 1)) (Kron.basic.neg (Kron.basic.mul (Kron.basic.mul (Kron.atom 0) (Kron.basic.diff (Kron.atom 0) (Kron.basic.num 1))) (Kron.basic.num 6))))) (Kron.basic.mul (Kron.basic.mul (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice) (Kron.basic.pow (Kron.basic.diff (Kron.atom 0) (Kron.basic.num 1)) Kron.Bin.one.twice)) (Kron.basic.num 13))) (Kron.basic.pow (Kron.basic.add (Kron.basic.mul (Kron.basic.mul (Kron.basic.diff (Kron.atom 0) (Kron.basic.num 1)) (Kron.basic.num 2)) (Kron.atom 1)) (Kron.basic.diff (Kron.basic.mul (Kron.atom 0) (Kron.basic.add (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice) (Kron.basic.num 1))) (Kron.basic.num 1))) Kron.Bin.one.twice)) ((-OfNat.ofNat 4 + OfNat.ofNat 4 * p) * ((p - OfNat.ofNat 1) * U ^ OfNat.ofNat 2 + (p ^ OfNat.ofNat 3 + p - OfNat.ofNat 1) * U + p ^ OfNat.ofNat 4)) (Kron.basic.mul (Kron.basic.add (Kron.basic.neg (Kron.basic.num 4)) (Kron.basic.mul (Kron.basic.num 4) (Kron.atom 0))) (Kron.basic.add (Kron.basic.add (Kron.basic.mul (Kron.basic.diff (Kron.atom 0) (Kron.basic.num 1)) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice)) (Kron.basic.mul (Kron.basic.diff (Kron.basic.add (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus) (Kron.atom 0)) (Kron.basic.num 1)) (Kron.atom 1))) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice.twice))) (_d2 ((p * (p * (p + OfNat.ofNat 1) - OfNat.ofNat 4) + OfNat.ofNat 1) * (p * (p * (p + OfNat.ofNat 1) - OfNat.ofNat 4) + OfNat.ofNat 1 + -(p * (p - OfNat.ofNat 1) * OfNat.ofNat 6)) + p ^ OfNat.ofNat 2 * (p - OfNat.ofNat 1) ^ OfNat.ofNat 2 * OfNat.ofNat 13) (Kron.basic.add (Kron.basic.mul (Kron.basic.add (Kron.basic.mul (Kron.atom 0) (Kron.basic.diff (Kron.basic.mul (Kron.atom 0) (Kron.basic.add (Kron.atom 0) (Kron.basic.num 1))) (Kron.basic.num 4))) (Kron.basic.num 1)) (Kron.basic.add (Kron.basic.add (Kron.basic.mul (Kron.atom 0) (Kron.basic.diff (Kron.basic.mul (Kron.atom 0) (Kron.basic.add (Kron.atom 0) (Kron.basic.num 1))) (Kron.basic.num 4))) (Kron.basic.num 1)) (Kron.basic.neg (Kron.basic.mul (Kron.basic.mul (Kron.atom 0) (Kron.basic.diff (Kron.atom 0) (Kron.basic.num 1))) (Kron.basic.num 6))))) (Kron.basic.mul (Kron.basic.mul (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice) (Kron.basic.pow (Kron.basic.diff (Kron.atom 0) (Kron.basic.num 1)) Kron.Bin.one.twice)) (Kron.basic.num 13))) (((p - OfNat.ofNat 1) * OfNat.ofNat 2 * U + (p * (p ^ OfNat.ofNat 2 + OfNat.ofNat 1) - OfNat.ofNat 1)) ^ OfNat.ofNat 2) (Kron.basic.pow (Kron.basic.add (Kron.basic.mul (Kron.basic.mul (Kron.basic.diff (Kron.atom 0) (Kron.basic.num 1)) (Kron.basic.num 2)) (Kron.atom 1)) (Kron.basic.diff (Kron.basic.mul (Kron.atom 0) (Kron.basic.add (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice) (Kron.basic.num 1))) (Kron.basic.num 1))) Kron.Bin.one.twice) (_d1 ((p * (p * (p + OfNat.ofNat 1) - OfNat.ofNat 4) + OfNat.ofNat 1) * (p * (p * (p + OfNat.ofNat 1) - OfNat.ofNat 4) + OfNat.ofNat 1 + -(p * (p - OfNat.ofNat 1) * OfNat.ofNat 6))) (Kron.basic.mul (Kron.basic.add (Kron.basic.mul (Kron.atom 0) (Kron.basic.diff (Kron.basic.mul (Kron.atom 0) (Kron.basic.add (Kron.atom 0) (Kron.basic.num 1))) (Kron.basic.num 4))) (Kron.basic.num 1)) (Kron.basic.add (Kron.basic.add (Kron.basic.mul (Kron.atom 0) (Kron.basic.diff (Kron.basic.mul (Kron.atom 0) (Kron.basic.add (Kron.atom 0) (Kron.basic.num 1))) (Kron.basic.num 4))) (Kron.basic.num 1)) (Kron.basic.neg (Kron.basic.mul (Kron.basic.mul (Kron.atom 0) (Kron.basic.diff (Kron.atom 0) (Kron.basic.num 1))) (Kron.basic.num 6))))) (p ^ OfNat.ofNat 2 * (p - OfNat.ofNat 1) ^ OfNat.ofNat 2 * OfNat.ofNat 13) (Kron.basic.mul (Kron.basic.mul (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice) (Kron.basic.pow (Kron.basic.diff (Kron.atom 0) (Kron.basic.num 1)) Kron.Bin.one.twice)) (Kron.basic.num 13)) (_d3 (p * (p * (p + OfNat.ofNat 1) - OfNat.ofNat 4) + OfNat.ofNat 1) (Kron.basic.add (Kron.basic.mul (Kron.atom 0) (Kron.basic.diff (Kron.basic.mul (Kron.atom 0) (Kron.basic.add (Kron.atom 0) (Kron.basic.num 1))) (Kron.basic.num 4))) (Kron.basic.num 1)) (p * (p * (p + OfNat.ofNat 1) - OfNat.ofNat 4) + OfNat.ofNat 1 + -(p * (p - OfNat.ofNat 1) * OfNat.ofNat 6)) (Kron.basic.add (Kron.basic.add (Kron.basic.mul (Kron.atom 0) (Kron.basic.diff (Kron.basic.mul (Kron.atom 0) (Kron.basic.add (Kron.atom 0) (Kron.basic.num 1))) (Kron.basic.num 4))) (Kron.basic.num 1)) (Kron.basic.neg (Kron.basic.mul (Kron.basic.mul (Kron.atom 0) (Kron.basic.diff (Kron.atom 0) (Kron.basic.num 1))) (Kron.basic.num 6)))) _d10 (_d1 (p * (p * (p + OfNat.ofNat 1) - OfNat.ofNat 4) + OfNat.ofNat 1) (Kron.basic.add (Kron.basic.mul (Kron.atom 0) (Kron.basic.diff (Kron.basic.mul (Kron.atom 0) (Kron.basic.add (Kron.atom 0) (Kron.basic.num 1))) (Kron.basic.num 4))) (Kron.basic.num 1)) (-(p * (p - OfNat.ofNat 1) * OfNat.ofNat 6)) (Kron.basic.neg (Kron.basic.mul (Kron.basic.mul (Kron.atom 0) (Kron.basic.diff (Kron.atom 0) (Kron.basic.num 1))) (Kron.basic.num 6))) _d10 (_d11 (p * (p - OfNat.ofNat 1) * OfNat.ofNat 6) (Kron.basic.mul (Kron.basic.mul (Kron.atom 0) (Kron.basic.diff (Kron.atom 0) (Kron.basic.num 1))) (Kron.basic.num 6)) (_d3 (p * (p - OfNat.ofNat 1)) (Kron.basic.mul (Kron.atom 0) (Kron.basic.diff (Kron.atom 0) (Kron.basic.num 1))) (OfNat.ofNat 6) (Kron.basic.num 6) (_d4 (p - OfNat.ofNat 1) (Kron.basic.diff (Kron.atom 0) (Kron.basic.num 1)) _d6 _d13) (_d8 6))))) (_d3 (p ^ OfNat.ofNat 2 * (p - OfNat.ofNat 1) ^ OfNat.ofNat 2) (Kron.basic.mul (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice) (Kron.basic.pow (Kron.basic.diff (Kron.atom 0) (Kron.basic.num 1)) Kron.Bin.one.twice)) (OfNat.ofNat 13) (Kron.basic.num 13) (_d3 (p ^ OfNat.ofNat 2) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice) ((p - OfNat.ofNat 1) ^ OfNat.ofNat 2) (Kron.basic.pow (Kron.basic.diff (Kron.atom 0) (Kron.basic.num 1)) Kron.Bin.one.twice) _d16 (_d14 (p - OfNat.ofNat 1) (Kron.basic.diff (Kron.atom 0) (Kron.basic.num 1)) Kron.Bin.one.twice _d13)) (_d8 13))) (_d14 ((p - OfNat.ofNat 1) * OfNat.ofNat 2 * U + (p * (p ^ OfNat.ofNat 2 + OfNat.ofNat 1) - OfNat.ofNat 1)) (Kron.basic.add (Kron.basic.mul (Kron.basic.mul (Kron.basic.diff (Kron.atom 0) (Kron.basic.num 1)) (Kron.basic.num 2)) (Kron.atom 1)) (Kron.basic.diff (Kron.basic.mul (Kron.atom 0) (Kron.basic.add (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice) (Kron.basic.num 1))) (Kron.basic.num 1))) Kron.Bin.one.twice (_d1 ((p - OfNat.ofNat 1) * OfNat.ofNat 2 * U) (Kron.basic.mul (Kron.basic.mul (Kron.basic.diff (Kron.atom 0) (Kron.basic.num 1)) (Kron.basic.num 2)) (Kron.atom 1)) (p * (p ^ OfNat.ofNat 2 + OfNat.ofNat 1) - OfNat.ofNat 1) (Kron.basic.diff (Kron.basic.mul (Kron.atom 0) (Kron.basic.add (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice) (Kron.basic.num 1))) (Kron.basic.num 1)) (_d3 ((p - OfNat.ofNat 1) * OfNat.ofNat 2) (Kron.basic.mul (Kron.basic.diff (Kron.atom 0) (Kron.basic.num 1)) (Kron.basic.num 2)) U (Kron.atom 1) (_d3 (p - OfNat.ofNat 1) (Kron.basic.diff (Kron.atom 0) (Kron.basic.num 1)) (OfNat.ofNat 2) (Kron.basic.num 2) _d13 (_d8 2)) _d17) (_d2 (p * (p ^ OfNat.ofNat 2 + OfNat.ofNat 1)) (Kron.basic.mul (Kron.atom 0) (Kron.basic.add (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice) (Kron.basic.num 1))) (OfNat.ofNat 1) (Kron.basic.num 1) (_d4 (p ^ OfNat.ofNat 2 + OfNat.ofNat 1) (Kron.basic.add (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice) (Kron.basic.num 1)) _d6 (_d1 (p ^ OfNat.ofNat 2) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice) (OfNat.ofNat 1) (Kron.basic.num 1) _d16 _d7)) _d7)))) (_d3 (-OfNat.ofNat 4 + OfNat.ofNat 4 * p) (Kron.basic.add (Kron.basic.neg (Kron.basic.num 4)) (Kron.basic.mul (Kron.basic.num 4) (Kron.atom 0))) ((p - OfNat.ofNat 1) * U ^ OfNat.ofNat 2 + (p ^ OfNat.ofNat 3 + p - OfNat.ofNat 1) * U + p ^ OfNat.ofNat 4) (Kron.basic.add (Kron.basic.add (Kron.basic.mul (Kron.basic.diff (Kron.atom 0) (Kron.basic.num 1)) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice)) (Kron.basic.mul (Kron.basic.diff (Kron.basic.add (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus) (Kron.atom 0)) (Kron.basic.num 1)) (Kron.atom 1))) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice.twice)) (_d1 (-OfNat.ofNat 4) (Kron.basic.neg (Kron.basic.num 4)) (OfNat.ofNat 4 * p) (Kron.basic.mul (Kron.basic.num 4) (Kron.atom 0)) (_d11 (OfNat.ofNat 4) (Kron.basic.num 4) _d9) (_d3 (OfNat.ofNat 4) (Kron.basic.num 4) p (Kron.atom 0) _d9 _d6)) (_d1 ((p - OfNat.ofNat 1) * U ^ OfNat.ofNat 2 + (p ^ OfNat.ofNat 3 + p - OfNat.ofNat 1) * U) (Kron.basic.add (Kron.basic.mul (Kron.basic.diff (Kron.atom 0) (Kron.basic.num 1)) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice)) (Kron.basic.mul (Kron.basic.diff (Kron.basic.add (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus) (Kron.atom 0)) (Kron.basic.num 1)) (Kron.atom 1))) (p ^ OfNat.ofNat 4) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice.twice) (_d1 ((p - OfNat.ofNat 1) * U ^ OfNat.ofNat 2) (Kron.basic.mul (Kron.basic.diff (Kron.atom 0) (Kron.basic.num 1)) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice)) ((p ^ OfNat.ofNat 3 + p - OfNat.ofNat 1) * U) (Kron.basic.mul (Kron.basic.diff (Kron.basic.add (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus) (Kron.atom 0)) (Kron.basic.num 1)) (Kron.atom 1)) (_d3 (p - OfNat.ofNat 1) (Kron.basic.diff (Kron.atom 0) (Kron.basic.num 1)) (U ^ OfNat.ofNat 2) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice) (_d12 (OfNat.ofNat 1) (Kron.basic.num 1) _d6 _d7) (_d14 U (Kron.atom 1) Kron.Bin.one.twice _d17)) (_d3 (p ^ OfNat.ofNat 3 + p - OfNat.ofNat 1) (Kron.basic.diff (Kron.basic.add (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus) (Kron.atom 0)) (Kron.basic.num 1)) U (Kron.atom 1) (_d2 (p ^ OfNat.ofNat 3 + p) (Kron.basic.add (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus) (Kron.atom 0)) (OfNat.ofNat 1) (Kron.basic.num 1) (_d1 (p ^ OfNat.ofNat 3) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus) p (Kron.atom 0) (_d15 Kron.Bin.one.plus _d6) _d6) _d7) _d17)) (_d15 Kron.Bin.one.twice.twice _d6)))) (Kron.Model.zero _d0) (Eq.refl true))))

variable {D : WeierstrassCurve F} [D.IsShortNF] {P Q : Pt D}


private lemma moments (p : P ≠ 0) (q : Q ≠ 0)
    (u : Q+P ≠ 0) (v : Q-P ≠ 0) :
    let r := Q.x-P.x
    let s := (Q+P).x-P.x
    let t := (Q-P).x-P.x
    let A := 3*P.x
    let B := 3*P.x^2+D.a₄
    let c := 4*P.y^2
    r^2*(s+t) = 2*B*r+c ∧
    r^2*s*t = B^2-c*(A+r) := by
  obtain ⟨m,h⟩ := Pt.exists_chord q p u
  rw [sub_eq_add_neg Q] at v ⊢
  obtain ⟨n,k⟩ := Pt.exists_chord q (neg_ne_zero.mpr p) v
  have a := h.through
  have b := k.through
  rw [Pt.x_neg,sneg] at b
  constructor
  · rw [h.x_add,k.x_add]
    simp
    focus (rename_i _ri0 _ _ri2; exact (Classical.byContradiction fun deny ↦ let _d0 := Kron.interpret 8 (Kron.push F Q.x (Kron.push F P.x (Kron.push F m (Kron.push F n (Kron.push F D.a₄ (Kron.push F P.y (Kron.push F Q.y (Kron.push F D.a₆ (Kron.fallback F))))))))); have _d1 := _d0.add; have _d2 := Kron.Model.sub _d0; have _d3 := _d0.mul; have _d4 := Kron.Model.pow _d0; have _d5 := Kron.interpret_atom 8 (Kron.push F Q.x (Kron.push F P.x (Kron.push F m (Kron.push F n (Kron.push F D.a₄ (Kron.push F P.y (Kron.push F Q.y (Kron.push F D.a₆ (Kron.fallback F))))))))); have _d6 := _d5 0 (Eq.refl true); have _d7 := _d5 1 (Eq.refl true); have _d8 := _d2 Q.x (Kron.atom 0) P.x (Kron.atom 1) _d6 _d7; have _d9 := _d5 2 (Eq.refl true); have _d10 := _d5 3 (Eq.refl true); have _d11 := _d0.num; have _d12 := _d11 2; have _d13 := _d4 P.x (Kron.atom 1); have _d14 := _d5 4 (Eq.refl true); have _d15 := _d5 5 (Eq.refl true); have _d16 := _d4 P.y (Kron.atom 5) Kron.Bin.one.twice _d15; have _d17 := _d3 (-OfNat.ofNat 1) (Kron.basic.neg (Kron.basic.num 1)); have _d18 := _d0.neg; have _d19 := _d18 (OfNat.ofNat 1) (Kron.basic.num 1) (Kron.Model.one _d0); have _d20 := _d5 6 (Eq.refl true); have _d21 := _d17 Q.y (Kron.atom 6) _d19 _d20; have _d22 := _d3 (P.x + -OfNat.ofNat 1 * Q.x) (Kron.basic.add (Kron.atom 1) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 1)) (Kron.atom 0))); have _d23 := _d1 P.x (Kron.atom 1) (-OfNat.ofNat 1 * Q.x) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 1)) (Kron.atom 0)) _d7 (_d17 Q.x (Kron.atom 0) _d19 _d6); have _d24 := _d2 Q.y (Kron.atom 6); have _d25 := _d3 D.a₄ (Kron.atom 4); have _d26 := _d5 7 (Eq.refl true); Wind.boom ((P.y + -OfNat.ofNat 1 * Q.y + (P.x + -OfNat.ofNat 1 * Q.x) * m) * (m * (Q.x - P.x) - (Q.y - P.y)) + (-OfNat.ofNat 1 * P.y + -OfNat.ofNat 1 * Q.y + (P.x + -OfNat.ofNat 1 * Q.x) * n) * (n * (Q.x - P.x) - (Q.y - -P.y)) + (OfNat.ofNat 2 * (P.y ^ OfNat.ofNat 2 - (P.x ^ OfNat.ofNat 3 + D.a₄ * P.x + D.a₆)) + -OfNat.ofNat 2 * (Q.y ^ OfNat.ofNat 2 - (Q.x ^ OfNat.ofNat 3 + D.a₄ * Q.x + D.a₆)))) ((Q.x - P.x) ^ OfNat.ofNat 2 * (m ^ OfNat.ofNat 2 - Q.x - P.x - P.x + (n ^ OfNat.ofNat 2 - Q.x - P.x - P.x)) - (OfNat.ofNat 2 * (OfNat.ofNat 3 * P.x ^ OfNat.ofNat 2 + D.a₄) * (Q.x - P.x) + OfNat.ofNat 4 * P.y ^ OfNat.ofNat 2)) (Wind.eqSum ((P.y + -OfNat.ofNat 1 * Q.y + (P.x + -OfNat.ofNat 1 * Q.x) * m) * (m * (Q.x - P.x) - (Q.y - P.y)) + (-OfNat.ofNat 1 * P.y + -OfNat.ofNat 1 * Q.y + (P.x + -OfNat.ofNat 1 * Q.x) * n) * (n * (Q.x - P.x) - (Q.y - -P.y))) (OfNat.ofNat 2 * (P.y ^ OfNat.ofNat 2 - (P.x ^ OfNat.ofNat 3 + D.a₄ * P.x + D.a₆)) + -OfNat.ofNat 2 * (Q.y ^ OfNat.ofNat 2 - (Q.x ^ OfNat.ofNat 3 + D.a₄ * Q.x + D.a₆))) (Wind.eqSum ((P.y + -OfNat.ofNat 1 * Q.y + (P.x + -OfNat.ofNat 1 * Q.x) * m) * (m * (Q.x - P.x) - (Q.y - P.y))) ((-OfNat.ofNat 1 * P.y + -OfNat.ofNat 1 * Q.y + (P.x + -OfNat.ofNat 1 * Q.x) * n) * (n * (Q.x - P.x) - (Q.y - -P.y))) (Wind.eqScale (P.y + -OfNat.ofNat 1 * Q.y + (P.x + -OfNat.ofNat 1 * Q.x) * m) (m * (Q.x - P.x) - (Q.y - P.y)) (Wind.eqDifference (m * (Q.x - P.x)) (Q.y - P.y) a)) (Wind.eqScale (-OfNat.ofNat 1 * P.y + -OfNat.ofNat 1 * Q.y + (P.x + -OfNat.ofNat 1 * Q.x) * n) (n * (Q.x - P.x) - (Q.y - -P.y)) (Wind.eqDifference (n * (Q.x - P.x)) (Q.y - -P.y) b))) (Wind.eqSum (OfNat.ofNat 2 * (P.y ^ OfNat.ofNat 2 - (P.x ^ OfNat.ofNat 3 + D.a₄ * P.x + D.a₆))) (-OfNat.ofNat 2 * (Q.y ^ OfNat.ofNat 2 - (Q.x ^ OfNat.ofNat 3 + D.a₄ * Q.x + D.a₆))) (Wind.eqScale (OfNat.ofNat 2) (P.y ^ OfNat.ofNat 2 - (P.x ^ OfNat.ofNat 3 + D.a₄ * P.x + D.a₆)) (Wind.eqDifference (P.y ^ OfNat.ofNat 2) (P.x ^ OfNat.ofNat 3 + D.a₄ * P.x + D.a₆) (seqn p))) (Wind.eqScale (-OfNat.ofNat 2) (Q.y ^ OfNat.ofNat 2 - (Q.x ^ OfNat.ofNat 3 + D.a₄ * Q.x + D.a₆)) (Wind.eqDifference (Q.y ^ OfNat.ofNat 2) (Q.x ^ OfNat.ofNat 3 + D.a₄ * Q.x + D.a₆) (seqn q))))) (Wind.neDifference ((Q.x - P.x) ^ OfNat.ofNat 2 * (m ^ OfNat.ofNat 2 - Q.x - P.x - P.x + (n ^ OfNat.ofNat 2 - Q.x - P.x - P.x))) (OfNat.ofNat 2 * (OfNat.ofNat 3 * P.x ^ OfNat.ofNat 2 + D.a₄) * (Q.x - P.x) + OfNat.ofNat 4 * P.y ^ OfNat.ofNat 2) deny) (Kron.Model.finish _d0 ((Q.x - P.x) ^ OfNat.ofNat 2 * (m ^ OfNat.ofNat 2 - Q.x - P.x - P.x + (n ^ OfNat.ofNat 2 - Q.x - P.x - P.x)) - (OfNat.ofNat 2 * (OfNat.ofNat 3 * P.x ^ OfNat.ofNat 2 + D.a₄) * (Q.x - P.x) + OfNat.ofNat 4 * P.y ^ OfNat.ofNat 2) + ((P.y + -OfNat.ofNat 1 * Q.y + (P.x + -OfNat.ofNat 1 * Q.x) * m) * (m * (Q.x - P.x) - (Q.y - P.y)) + (-OfNat.ofNat 1 * P.y + -OfNat.ofNat 1 * Q.y + (P.x + -OfNat.ofNat 1 * Q.x) * n) * (n * (Q.x - P.x) - (Q.y - -P.y)) + (OfNat.ofNat 2 * (P.y ^ OfNat.ofNat 2 - (P.x ^ OfNat.ofNat 3 + D.a₄ * P.x + D.a₆)) + -OfNat.ofNat 2 * (Q.y ^ OfNat.ofNat 2 - (Q.x ^ OfNat.ofNat 3 + D.a₄ * Q.x + D.a₆))))) (Kron.basic.add (Kron.basic.diff (Kron.basic.mul (Kron.basic.pow (Kron.basic.diff (Kron.atom 0) (Kron.atom 1)) Kron.Bin.one.twice) (Kron.basic.add (Kron.basic.diff (Kron.basic.diff (Kron.basic.diff (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.twice) (Kron.atom 0)) (Kron.atom 1)) (Kron.atom 1)) (Kron.basic.diff (Kron.basic.diff (Kron.basic.diff (Kron.basic.pow (Kron.atom 3) Kron.Bin.one.twice) (Kron.atom 0)) (Kron.atom 1)) (Kron.atom 1)))) (Kron.basic.add (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 2) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 3) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice)) (Kron.atom 4))) (Kron.basic.diff (Kron.atom 0) (Kron.atom 1))) (Kron.basic.mul (Kron.basic.num 4) (Kron.basic.pow (Kron.atom 5) Kron.Bin.one.twice)))) (Kron.basic.add (Kron.basic.add (Kron.basic.mul (Kron.basic.add (Kron.basic.add (Kron.atom 5) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 1)) (Kron.atom 6))) (Kron.basic.mul (Kron.basic.add (Kron.atom 1) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 1)) (Kron.atom 0))) (Kron.atom 2))) (Kron.basic.diff (Kron.basic.mul (Kron.atom 2) (Kron.basic.diff (Kron.atom 0) (Kron.atom 1))) (Kron.basic.diff (Kron.atom 6) (Kron.atom 5)))) (Kron.basic.mul (Kron.basic.add (Kron.basic.add (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 1)) (Kron.atom 5)) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 1)) (Kron.atom 6))) (Kron.basic.mul (Kron.basic.add (Kron.atom 1) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 1)) (Kron.atom 0))) (Kron.atom 3))) (Kron.basic.diff (Kron.basic.mul (Kron.atom 3) (Kron.basic.diff (Kron.atom 0) (Kron.atom 1))) (Kron.basic.diff (Kron.atom 6) (Kron.basic.neg (Kron.atom 5)))))) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 2) (Kron.basic.diff (Kron.basic.pow (Kron.atom 5) Kron.Bin.one.twice) (Kron.basic.add (Kron.basic.add (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.plus) (Kron.basic.mul (Kron.atom 4) (Kron.atom 1))) (Kron.atom 7)))) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 2)) (Kron.basic.diff (Kron.basic.pow (Kron.atom 6) Kron.Bin.one.twice) (Kron.basic.add (Kron.basic.add (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus) (Kron.basic.mul (Kron.atom 4) (Kron.atom 0))) (Kron.atom 7))))))) (OfNat.ofNat 0) (Kron.basic.num 0) (_d1 ((Q.x - P.x) ^ OfNat.ofNat 2 * (m ^ OfNat.ofNat 2 - Q.x - P.x - P.x + (n ^ OfNat.ofNat 2 - Q.x - P.x - P.x)) - (OfNat.ofNat 2 * (OfNat.ofNat 3 * P.x ^ OfNat.ofNat 2 + D.a₄) * (Q.x - P.x) + OfNat.ofNat 4 * P.y ^ OfNat.ofNat 2)) (Kron.basic.diff (Kron.basic.mul (Kron.basic.pow (Kron.basic.diff (Kron.atom 0) (Kron.atom 1)) Kron.Bin.one.twice) (Kron.basic.add (Kron.basic.diff (Kron.basic.diff (Kron.basic.diff (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.twice) (Kron.atom 0)) (Kron.atom 1)) (Kron.atom 1)) (Kron.basic.diff (Kron.basic.diff (Kron.basic.diff (Kron.basic.pow (Kron.atom 3) Kron.Bin.one.twice) (Kron.atom 0)) (Kron.atom 1)) (Kron.atom 1)))) (Kron.basic.add (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 2) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 3) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice)) (Kron.atom 4))) (Kron.basic.diff (Kron.atom 0) (Kron.atom 1))) (Kron.basic.mul (Kron.basic.num 4) (Kron.basic.pow (Kron.atom 5) Kron.Bin.one.twice)))) ((P.y + -OfNat.ofNat 1 * Q.y + (P.x + -OfNat.ofNat 1 * Q.x) * m) * (m * (Q.x - P.x) - (Q.y - P.y)) + (-OfNat.ofNat 1 * P.y + -OfNat.ofNat 1 * Q.y + (P.x + -OfNat.ofNat 1 * Q.x) * n) * (n * (Q.x - P.x) - (Q.y - -P.y)) + (OfNat.ofNat 2 * (P.y ^ OfNat.ofNat 2 - (P.x ^ OfNat.ofNat 3 + D.a₄ * P.x + D.a₆)) + -OfNat.ofNat 2 * (Q.y ^ OfNat.ofNat 2 - (Q.x ^ OfNat.ofNat 3 + D.a₄ * Q.x + D.a₆)))) (Kron.basic.add (Kron.basic.add (Kron.basic.mul (Kron.basic.add (Kron.basic.add (Kron.atom 5) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 1)) (Kron.atom 6))) (Kron.basic.mul (Kron.basic.add (Kron.atom 1) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 1)) (Kron.atom 0))) (Kron.atom 2))) (Kron.basic.diff (Kron.basic.mul (Kron.atom 2) (Kron.basic.diff (Kron.atom 0) (Kron.atom 1))) (Kron.basic.diff (Kron.atom 6) (Kron.atom 5)))) (Kron.basic.mul (Kron.basic.add (Kron.basic.add (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 1)) (Kron.atom 5)) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 1)) (Kron.atom 6))) (Kron.basic.mul (Kron.basic.add (Kron.atom 1) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 1)) (Kron.atom 0))) (Kron.atom 3))) (Kron.basic.diff (Kron.basic.mul (Kron.atom 3) (Kron.basic.diff (Kron.atom 0) (Kron.atom 1))) (Kron.basic.diff (Kron.atom 6) (Kron.basic.neg (Kron.atom 5)))))) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 2) (Kron.basic.diff (Kron.basic.pow (Kron.atom 5) Kron.Bin.one.twice) (Kron.basic.add (Kron.basic.add (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.plus) (Kron.basic.mul (Kron.atom 4) (Kron.atom 1))) (Kron.atom 7)))) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 2)) (Kron.basic.diff (Kron.basic.pow (Kron.atom 6) Kron.Bin.one.twice) (Kron.basic.add (Kron.basic.add (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus) (Kron.basic.mul (Kron.atom 4) (Kron.atom 0))) (Kron.atom 7)))))) (_d2 ((Q.x - P.x) ^ OfNat.ofNat 2 * (m ^ OfNat.ofNat 2 - Q.x - P.x - P.x + (n ^ OfNat.ofNat 2 - Q.x - P.x - P.x))) (Kron.basic.mul (Kron.basic.pow (Kron.basic.diff (Kron.atom 0) (Kron.atom 1)) Kron.Bin.one.twice) (Kron.basic.add (Kron.basic.diff (Kron.basic.diff (Kron.basic.diff (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.twice) (Kron.atom 0)) (Kron.atom 1)) (Kron.atom 1)) (Kron.basic.diff (Kron.basic.diff (Kron.basic.diff (Kron.basic.pow (Kron.atom 3) Kron.Bin.one.twice) (Kron.atom 0)) (Kron.atom 1)) (Kron.atom 1)))) (OfNat.ofNat 2 * (OfNat.ofNat 3 * P.x ^ OfNat.ofNat 2 + D.a₄) * (Q.x - P.x) + OfNat.ofNat 4 * P.y ^ OfNat.ofNat 2) (Kron.basic.add (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 2) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 3) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice)) (Kron.atom 4))) (Kron.basic.diff (Kron.atom 0) (Kron.atom 1))) (Kron.basic.mul (Kron.basic.num 4) (Kron.basic.pow (Kron.atom 5) Kron.Bin.one.twice))) (_d3 ((Q.x - P.x) ^ OfNat.ofNat 2) (Kron.basic.pow (Kron.basic.diff (Kron.atom 0) (Kron.atom 1)) Kron.Bin.one.twice) (m ^ OfNat.ofNat 2 - Q.x - P.x - P.x + (n ^ OfNat.ofNat 2 - Q.x - P.x - P.x)) (Kron.basic.add (Kron.basic.diff (Kron.basic.diff (Kron.basic.diff (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.twice) (Kron.atom 0)) (Kron.atom 1)) (Kron.atom 1)) (Kron.basic.diff (Kron.basic.diff (Kron.basic.diff (Kron.basic.pow (Kron.atom 3) Kron.Bin.one.twice) (Kron.atom 0)) (Kron.atom 1)) (Kron.atom 1))) (_d4 (Q.x - P.x) (Kron.basic.diff (Kron.atom 0) (Kron.atom 1)) Kron.Bin.one.twice _d8) (_d1 (m ^ OfNat.ofNat 2 - Q.x - P.x - P.x) (Kron.basic.diff (Kron.basic.diff (Kron.basic.diff (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.twice) (Kron.atom 0)) (Kron.atom 1)) (Kron.atom 1)) (n ^ OfNat.ofNat 2 - Q.x - P.x - P.x) (Kron.basic.diff (Kron.basic.diff (Kron.basic.diff (Kron.basic.pow (Kron.atom 3) Kron.Bin.one.twice) (Kron.atom 0)) (Kron.atom 1)) (Kron.atom 1)) (_d2 (m ^ OfNat.ofNat 2 - Q.x - P.x) (Kron.basic.diff (Kron.basic.diff (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.twice) (Kron.atom 0)) (Kron.atom 1)) P.x (Kron.atom 1) (_d2 (m ^ OfNat.ofNat 2 - Q.x) (Kron.basic.diff (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.twice) (Kron.atom 0)) P.x (Kron.atom 1) (_d2 (m ^ OfNat.ofNat 2) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.twice) Q.x (Kron.atom 0) (_d4 m (Kron.atom 2) Kron.Bin.one.twice _d9) _d6) _d7) _d7) (_d2 (n ^ OfNat.ofNat 2 - Q.x - P.x) (Kron.basic.diff (Kron.basic.diff (Kron.basic.pow (Kron.atom 3) Kron.Bin.one.twice) (Kron.atom 0)) (Kron.atom 1)) P.x (Kron.atom 1) (_d2 (n ^ OfNat.ofNat 2 - Q.x) (Kron.basic.diff (Kron.basic.pow (Kron.atom 3) Kron.Bin.one.twice) (Kron.atom 0)) P.x (Kron.atom 1) (_d2 (n ^ OfNat.ofNat 2) (Kron.basic.pow (Kron.atom 3) Kron.Bin.one.twice) Q.x (Kron.atom 0) (_d4 n (Kron.atom 3) Kron.Bin.one.twice _d10) _d6) _d7) _d7))) (_d1 (OfNat.ofNat 2 * (OfNat.ofNat 3 * P.x ^ OfNat.ofNat 2 + D.a₄) * (Q.x - P.x)) (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 2) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 3) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice)) (Kron.atom 4))) (Kron.basic.diff (Kron.atom 0) (Kron.atom 1))) (OfNat.ofNat 4 * P.y ^ OfNat.ofNat 2) (Kron.basic.mul (Kron.basic.num 4) (Kron.basic.pow (Kron.atom 5) Kron.Bin.one.twice)) (_d3 (OfNat.ofNat 2 * (OfNat.ofNat 3 * P.x ^ OfNat.ofNat 2 + D.a₄)) (Kron.basic.mul (Kron.basic.num 2) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 3) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice)) (Kron.atom 4))) (Q.x - P.x) (Kron.basic.diff (Kron.atom 0) (Kron.atom 1)) (_d3 (OfNat.ofNat 2) (Kron.basic.num 2) (OfNat.ofNat 3 * P.x ^ OfNat.ofNat 2 + D.a₄) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 3) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice)) (Kron.atom 4)) _d12 (_d1 (OfNat.ofNat 3 * P.x ^ OfNat.ofNat 2) (Kron.basic.mul (Kron.basic.num 3) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice)) D.a₄ (Kron.atom 4) (_d3 (OfNat.ofNat 3) (Kron.basic.num 3) (P.x ^ OfNat.ofNat 2) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice) (_d11 3) (_d13 Kron.Bin.one.twice _d7)) _d14)) _d8) (_d3 (OfNat.ofNat 4) (Kron.basic.num 4) (P.y ^ OfNat.ofNat 2) (Kron.basic.pow (Kron.atom 5) Kron.Bin.one.twice) (_d11 4) _d16))) (_d1 ((P.y + -OfNat.ofNat 1 * Q.y + (P.x + -OfNat.ofNat 1 * Q.x) * m) * (m * (Q.x - P.x) - (Q.y - P.y)) + (-OfNat.ofNat 1 * P.y + -OfNat.ofNat 1 * Q.y + (P.x + -OfNat.ofNat 1 * Q.x) * n) * (n * (Q.x - P.x) - (Q.y - -P.y))) (Kron.basic.add (Kron.basic.mul (Kron.basic.add (Kron.basic.add (Kron.atom 5) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 1)) (Kron.atom 6))) (Kron.basic.mul (Kron.basic.add (Kron.atom 1) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 1)) (Kron.atom 0))) (Kron.atom 2))) (Kron.basic.diff (Kron.basic.mul (Kron.atom 2) (Kron.basic.diff (Kron.atom 0) (Kron.atom 1))) (Kron.basic.diff (Kron.atom 6) (Kron.atom 5)))) (Kron.basic.mul (Kron.basic.add (Kron.basic.add (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 1)) (Kron.atom 5)) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 1)) (Kron.atom 6))) (Kron.basic.mul (Kron.basic.add (Kron.atom 1) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 1)) (Kron.atom 0))) (Kron.atom 3))) (Kron.basic.diff (Kron.basic.mul (Kron.atom 3) (Kron.basic.diff (Kron.atom 0) (Kron.atom 1))) (Kron.basic.diff (Kron.atom 6) (Kron.basic.neg (Kron.atom 5)))))) (OfNat.ofNat 2 * (P.y ^ OfNat.ofNat 2 - (P.x ^ OfNat.ofNat 3 + D.a₄ * P.x + D.a₆)) + -OfNat.ofNat 2 * (Q.y ^ OfNat.ofNat 2 - (Q.x ^ OfNat.ofNat 3 + D.a₄ * Q.x + D.a₆))) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 2) (Kron.basic.diff (Kron.basic.pow (Kron.atom 5) Kron.Bin.one.twice) (Kron.basic.add (Kron.basic.add (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.plus) (Kron.basic.mul (Kron.atom 4) (Kron.atom 1))) (Kron.atom 7)))) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 2)) (Kron.basic.diff (Kron.basic.pow (Kron.atom 6) Kron.Bin.one.twice) (Kron.basic.add (Kron.basic.add (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus) (Kron.basic.mul (Kron.atom 4) (Kron.atom 0))) (Kron.atom 7))))) (_d1 ((P.y + -OfNat.ofNat 1 * Q.y + (P.x + -OfNat.ofNat 1 * Q.x) * m) * (m * (Q.x - P.x) - (Q.y - P.y))) (Kron.basic.mul (Kron.basic.add (Kron.basic.add (Kron.atom 5) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 1)) (Kron.atom 6))) (Kron.basic.mul (Kron.basic.add (Kron.atom 1) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 1)) (Kron.atom 0))) (Kron.atom 2))) (Kron.basic.diff (Kron.basic.mul (Kron.atom 2) (Kron.basic.diff (Kron.atom 0) (Kron.atom 1))) (Kron.basic.diff (Kron.atom 6) (Kron.atom 5)))) ((-OfNat.ofNat 1 * P.y + -OfNat.ofNat 1 * Q.y + (P.x + -OfNat.ofNat 1 * Q.x) * n) * (n * (Q.x - P.x) - (Q.y - -P.y))) (Kron.basic.mul (Kron.basic.add (Kron.basic.add (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 1)) (Kron.atom 5)) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 1)) (Kron.atom 6))) (Kron.basic.mul (Kron.basic.add (Kron.atom 1) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 1)) (Kron.atom 0))) (Kron.atom 3))) (Kron.basic.diff (Kron.basic.mul (Kron.atom 3) (Kron.basic.diff (Kron.atom 0) (Kron.atom 1))) (Kron.basic.diff (Kron.atom 6) (Kron.basic.neg (Kron.atom 5))))) (_d3 (P.y + -OfNat.ofNat 1 * Q.y + (P.x + -OfNat.ofNat 1 * Q.x) * m) (Kron.basic.add (Kron.basic.add (Kron.atom 5) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 1)) (Kron.atom 6))) (Kron.basic.mul (Kron.basic.add (Kron.atom 1) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 1)) (Kron.atom 0))) (Kron.atom 2))) (m * (Q.x - P.x) - (Q.y - P.y)) (Kron.basic.diff (Kron.basic.mul (Kron.atom 2) (Kron.basic.diff (Kron.atom 0) (Kron.atom 1))) (Kron.basic.diff (Kron.atom 6) (Kron.atom 5))) (_d1 (P.y + -OfNat.ofNat 1 * Q.y) (Kron.basic.add (Kron.atom 5) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 1)) (Kron.atom 6))) ((P.x + -OfNat.ofNat 1 * Q.x) * m) (Kron.basic.mul (Kron.basic.add (Kron.atom 1) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 1)) (Kron.atom 0))) (Kron.atom 2)) (_d1 P.y (Kron.atom 5) (-OfNat.ofNat 1 * Q.y) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 1)) (Kron.atom 6)) _d15 _d21) (_d22 m (Kron.atom 2) _d23 _d9)) (_d2 (m * (Q.x - P.x)) (Kron.basic.mul (Kron.atom 2) (Kron.basic.diff (Kron.atom 0) (Kron.atom 1))) (Q.y - P.y) (Kron.basic.diff (Kron.atom 6) (Kron.atom 5)) (_d3 m (Kron.atom 2) (Q.x - P.x) (Kron.basic.diff (Kron.atom 0) (Kron.atom 1)) _d9 _d8) (_d24 P.y (Kron.atom 5) _d20 _d15))) (_d3 (-OfNat.ofNat 1 * P.y + -OfNat.ofNat 1 * Q.y + (P.x + -OfNat.ofNat 1 * Q.x) * n) (Kron.basic.add (Kron.basic.add (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 1)) (Kron.atom 5)) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 1)) (Kron.atom 6))) (Kron.basic.mul (Kron.basic.add (Kron.atom 1) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 1)) (Kron.atom 0))) (Kron.atom 3))) (n * (Q.x - P.x) - (Q.y - -P.y)) (Kron.basic.diff (Kron.basic.mul (Kron.atom 3) (Kron.basic.diff (Kron.atom 0) (Kron.atom 1))) (Kron.basic.diff (Kron.atom 6) (Kron.basic.neg (Kron.atom 5)))) (_d1 (-OfNat.ofNat 1 * P.y + -OfNat.ofNat 1 * Q.y) (Kron.basic.add (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 1)) (Kron.atom 5)) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 1)) (Kron.atom 6))) ((P.x + -OfNat.ofNat 1 * Q.x) * n) (Kron.basic.mul (Kron.basic.add (Kron.atom 1) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 1)) (Kron.atom 0))) (Kron.atom 3)) (_d1 (-OfNat.ofNat 1 * P.y) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 1)) (Kron.atom 5)) (-OfNat.ofNat 1 * Q.y) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 1)) (Kron.atom 6)) (_d17 P.y (Kron.atom 5) _d19 _d15) _d21) (_d22 n (Kron.atom 3) _d23 _d10)) (_d2 (n * (Q.x - P.x)) (Kron.basic.mul (Kron.atom 3) (Kron.basic.diff (Kron.atom 0) (Kron.atom 1))) (Q.y - -P.y) (Kron.basic.diff (Kron.atom 6) (Kron.basic.neg (Kron.atom 5))) (_d3 n (Kron.atom 3) (Q.x - P.x) (Kron.basic.diff (Kron.atom 0) (Kron.atom 1)) _d10 _d8) (_d24 (-P.y) (Kron.basic.neg (Kron.atom 5)) _d20 (_d18 P.y (Kron.atom 5) _d15))))) (_d1 (OfNat.ofNat 2 * (P.y ^ OfNat.ofNat 2 - (P.x ^ OfNat.ofNat 3 + D.a₄ * P.x + D.a₆))) (Kron.basic.mul (Kron.basic.num 2) (Kron.basic.diff (Kron.basic.pow (Kron.atom 5) Kron.Bin.one.twice) (Kron.basic.add (Kron.basic.add (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.plus) (Kron.basic.mul (Kron.atom 4) (Kron.atom 1))) (Kron.atom 7)))) (-OfNat.ofNat 2 * (Q.y ^ OfNat.ofNat 2 - (Q.x ^ OfNat.ofNat 3 + D.a₄ * Q.x + D.a₆))) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 2)) (Kron.basic.diff (Kron.basic.pow (Kron.atom 6) Kron.Bin.one.twice) (Kron.basic.add (Kron.basic.add (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus) (Kron.basic.mul (Kron.atom 4) (Kron.atom 0))) (Kron.atom 7)))) (_d3 (OfNat.ofNat 2) (Kron.basic.num 2) (P.y ^ OfNat.ofNat 2 - (P.x ^ OfNat.ofNat 3 + D.a₄ * P.x + D.a₆)) (Kron.basic.diff (Kron.basic.pow (Kron.atom 5) Kron.Bin.one.twice) (Kron.basic.add (Kron.basic.add (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.plus) (Kron.basic.mul (Kron.atom 4) (Kron.atom 1))) (Kron.atom 7))) _d12 (_d2 (P.y ^ OfNat.ofNat 2) (Kron.basic.pow (Kron.atom 5) Kron.Bin.one.twice) (P.x ^ OfNat.ofNat 3 + D.a₄ * P.x + D.a₆) (Kron.basic.add (Kron.basic.add (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.plus) (Kron.basic.mul (Kron.atom 4) (Kron.atom 1))) (Kron.atom 7)) _d16 (_d1 (P.x ^ OfNat.ofNat 3 + D.a₄ * P.x) (Kron.basic.add (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.plus) (Kron.basic.mul (Kron.atom 4) (Kron.atom 1))) D.a₆ (Kron.atom 7) (_d1 (P.x ^ OfNat.ofNat 3) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.plus) (D.a₄ * P.x) (Kron.basic.mul (Kron.atom 4) (Kron.atom 1)) (_d13 Kron.Bin.one.plus _d7) (_d25 P.x (Kron.atom 1) _d14 _d7)) _d26))) (_d3 (-OfNat.ofNat 2) (Kron.basic.neg (Kron.basic.num 2)) (Q.y ^ OfNat.ofNat 2 - (Q.x ^ OfNat.ofNat 3 + D.a₄ * Q.x + D.a₆)) (Kron.basic.diff (Kron.basic.pow (Kron.atom 6) Kron.Bin.one.twice) (Kron.basic.add (Kron.basic.add (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus) (Kron.basic.mul (Kron.atom 4) (Kron.atom 0))) (Kron.atom 7))) (_d18 (OfNat.ofNat 2) (Kron.basic.num 2) _d12) (_d2 (Q.y ^ OfNat.ofNat 2) (Kron.basic.pow (Kron.atom 6) Kron.Bin.one.twice) (Q.x ^ OfNat.ofNat 3 + D.a₄ * Q.x + D.a₆) (Kron.basic.add (Kron.basic.add (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus) (Kron.basic.mul (Kron.atom 4) (Kron.atom 0))) (Kron.atom 7)) (_d4 Q.y (Kron.atom 6) Kron.Bin.one.twice _d20) (_d1 (Q.x ^ OfNat.ofNat 3 + D.a₄ * Q.x) (Kron.basic.add (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus) (Kron.basic.mul (Kron.atom 4) (Kron.atom 0))) D.a₆ (Kron.atom 7) (_d1 (Q.x ^ OfNat.ofNat 3) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus) (D.a₄ * Q.x) (Kron.basic.mul (Kron.atom 4) (Kron.atom 0)) (_d4 Q.x (Kron.atom 0) Kron.Bin.one.plus _d6) (_d25 Q.x (Kron.atom 0) _d14 _d6)) _d26)))))) (Kron.Model.zero _d0) (Eq.refl true))))
  · have i := h.symm.derivative
    have j := k.symm.derivative
    rw [add_comm] at i j
    simp [Pt.dx,Pt.dy,sneg] at i j
    have h' := h.cross
    simp at h'
    grind

lemma level [D.IsElliptic] (f : Full D) : Route D.j := by
  obtain ⟨g,hg⟩ := f 13 (by decide)
  let h : ZMod 13 →+ Pt D := g.comp (AddMonoidHom.inl _ _)
  have inj : Function.Injective h := fun _ _ e => congrArg Prod.fst (hg e)
  have n {i} (hi : i ≠ 0) : h i ≠ 0 := (map_eq_zero_iff _ inj).not.mpr hi
  have x (i j) (s : i ≠ 0 ∧ j ≠ 0 ∧ i ≠ j ∧ i ≠ -j) : (h i).x ≠ (h j).x := by
    apply (Pt.x_eq_iff (n s.1) (n s.2.1)).not.mpr
    rintro (e|e)
    · exact s.2.2.1 (inj e)
    rw [← map_neg] at e
    exact s.2.2.2 (inj e)
  let P := h 1
  let a := (h 2).x-P.x
  have an : a ≠ 0 := sub_ne_zero.mpr (x 2 1 (by decide))
  let A := 3*P.x/a
  let B := (3*P.x^2+D.a₄)/a^2
  let c := 4*P.y^2/a^3
  let X (i) := ((h i).x-P.x)/a
  have one : X 1 = 0 := by simp [X,P]
  have two : X 2 = 1 := div_self an
  have eq := seqn (show P ≠ 0 from n (by decide))
  have dd : disc A B c = D.Δ/a^6 := by
    rw [D.Δ_of_isShortNF]
    unfold disc A B c
    rw [eq]
    field_simp
    ring
  have ci : I A B = D.c₄/a^2 := by
    rw [D.c₄_of_isShortNF]
    unfold I A B
    field_simp
    ring
  have dn : disc A B c ≠ 0 := dd.trans_ne (div_ne_zero (edisc D) (pow_ne_zero _ an))
  have j : D.j * disc A B c = I A B ^ 3 := by
    rw [dd,ci,div_pow,← pow_mul,← mul_div_assoc,jmul]
  have m (i k r) (s : i ≠ 0 ∧ k ≠ 0 ∧ r ≠ 0 ∧ k = i+1 ∧ r = i-1) :
      X i ^ 2 * (X k + X r) = 2*B*X i+c ∧
      X i ^ 2 * X k * X r = B^2-c*(A+X i) := by
    have ek : h i + P = h k := by rw [s.2.2.2.1,map_add]
    have er : h i - P = h r := by rw [s.2.2.2.2,map_sub]
    have t := moments (P := P) (n (by decide)) (n s.1)
      (ek.trans_ne (n s.2.1)) (er.trans_ne (n s.2.2.1))
    rw [ek,er] at t
    dsimp only at t
    dsimp only [X,B,c,A]
    constructor
    · field_simp; grind
    · field_simp; grind
  have ne (i k) (s : i ≠ 0 ∧ k ≠ 0 ∧ i ≠ k ∧ i ≠ -k) : X i ≠ X k := by
    unfold X
    rw [Ne, div_left_inj₀ an, sub_left_inj]
    exact x _ _ s
  have seven : X 7 = X 6 := by
    unfold X; rw [show 7 = -(6 : ZMod 13) by decide, map_neg,Pt.x_neg]
  have t := m 2 3 1 (by decide)
  rw [one,two] at t
  have nc : c ≠ 0 := by
    unfold disc at dn
    focus (rename_i _ri0 _ _ _; exact (Classical.byContradiction fun deny ↦ let _d0 := Kron.interpret 4 (Kron.push F A (Kron.push F B (Kron.push F c (Kron.push F (X (OfNat.ofNat 3)) (Kron.fallback F))))); have _d1 := _d0.add; have _d2 := Kron.Model.sub _d0; have _d3 := _d0.mul; have _d4 := _d3 (OfNat.ofNat 16) (Kron.basic.num 16); have _d5 := _d0.num; have _d6 := _d5 16; have _d7 := Kron.Model.pow _d0; have _d8 := _d7 A (Kron.atom 0); have _d9 := Kron.interpret_atom 4 (Kron.push F A (Kron.push F B (Kron.push F c (Kron.push F (X (OfNat.ofNat 3)) (Kron.fallback F))))); have _d10 := _d9 0 (Eq.refl true); have _d11 := _d8 Kron.Bin.one.twice _d10; have _d12 := _d7 B (Kron.atom 1); have _d13 := _d9 1 (Eq.refl true); have _d14 := _d12 Kron.Bin.one.twice _d13; have _d15 := _d5 64; have _d16 := _d9 2 (Eq.refl true); have _d17 := _d5 27; have _d18 := _d0.neg; have _d19 := Kron.Model.one _d0; have _d20 := Kron.Model.zero _d0; Wind.boom ((OfNat.ofNat 16 * A ^ 2 + -OfNat.ofNat 64 * B) * (OfNat.ofNat 1 ^ OfNat.ofNat 2 * X (OfNat.ofNat 3) * OfNat.ofNat 0 - (B ^ OfNat.ofNat 2 - c * (A + OfNat.ofNat 1))) + (-OfNat.ofNat 16 * A ^ 2 + OfNat.ofNat 27 * c + (OfNat.ofNat 64 + -OfNat.ofNat 8 * A) * B) * c) (OfNat.ofNat 16 * A ^ OfNat.ofNat 2 * B ^ OfNat.ofNat 2 - OfNat.ofNat 64 * B ^ OfNat.ofNat 3 - OfNat.ofNat 16 * A ^ OfNat.ofNat 3 * c - OfNat.ofNat 27 * c ^ OfNat.ofNat 2 + OfNat.ofNat 72 * A * B * c) (Wind.eqSum ((OfNat.ofNat 16 * A ^ 2 + -OfNat.ofNat 64 * B) * (OfNat.ofNat 1 ^ OfNat.ofNat 2 * X (OfNat.ofNat 3) * OfNat.ofNat 0 - (B ^ OfNat.ofNat 2 - c * (A + OfNat.ofNat 1)))) ((-OfNat.ofNat 16 * A ^ 2 + OfNat.ofNat 27 * c + (OfNat.ofNat 64 + -OfNat.ofNat 8 * A) * B) * c) (Wind.eqScale (OfNat.ofNat 16 * A ^ 2 + -OfNat.ofNat 64 * B) (OfNat.ofNat 1 ^ OfNat.ofNat 2 * X (OfNat.ofNat 3) * OfNat.ofNat 0 - (B ^ OfNat.ofNat 2 - c * (A + OfNat.ofNat 1))) (Wind.eqDifference (OfNat.ofNat 1 ^ OfNat.ofNat 2 * X (OfNat.ofNat 3) * OfNat.ofNat 0) (B ^ OfNat.ofNat 2 - c * (A + OfNat.ofNat 1)) t.right)) (Wind.eqScale (-OfNat.ofNat 16 * A ^ 2 + OfNat.ofNat 27 * c + (OfNat.ofNat 64 + -OfNat.ofNat 8 * A) * B) c (Classical.byContradiction deny))) dn (Kron.Model.finish _d0 (OfNat.ofNat 16 * A ^ OfNat.ofNat 2 * B ^ OfNat.ofNat 2 - OfNat.ofNat 64 * B ^ OfNat.ofNat 3 - OfNat.ofNat 16 * A ^ OfNat.ofNat 3 * c - OfNat.ofNat 27 * c ^ OfNat.ofNat 2 + OfNat.ofNat 72 * A * B * c + ((OfNat.ofNat 16 * A ^ 2 + -OfNat.ofNat 64 * B) * (OfNat.ofNat 1 ^ OfNat.ofNat 2 * X (OfNat.ofNat 3) * OfNat.ofNat 0 - (B ^ OfNat.ofNat 2 - c * (A + OfNat.ofNat 1))) + (-OfNat.ofNat 16 * A ^ 2 + OfNat.ofNat 27 * c + (OfNat.ofNat 64 + -OfNat.ofNat 8 * A) * B) * c)) (Kron.basic.add (Kron.basic.add (Kron.basic.diff (Kron.basic.diff (Kron.basic.diff (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 16) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice)) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice)) (Kron.basic.mul (Kron.basic.num 64) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.plus))) (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 16) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus)) (Kron.atom 2))) (Kron.basic.mul (Kron.basic.num 27) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.twice))) (Kron.basic.mul (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 72) (Kron.atom 0)) (Kron.atom 1)) (Kron.atom 2))) (Kron.basic.add (Kron.basic.mul (Kron.basic.add (Kron.basic.mul (Kron.basic.num 16) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice)) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 64)) (Kron.atom 1))) (Kron.basic.diff (Kron.basic.mul (Kron.basic.mul (Kron.basic.pow (Kron.basic.num 1) Kron.Bin.one.twice) (Kron.atom 3)) (Kron.basic.num 0)) (Kron.basic.diff (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice) (Kron.basic.mul (Kron.atom 2) (Kron.basic.add (Kron.atom 0) (Kron.basic.num 1)))))) (Kron.basic.mul (Kron.basic.add (Kron.basic.add (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 16)) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice)) (Kron.basic.mul (Kron.basic.num 27) (Kron.atom 2))) (Kron.basic.mul (Kron.basic.add (Kron.basic.num 64) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 8)) (Kron.atom 0))) (Kron.atom 1))) (Kron.atom 2)))) (OfNat.ofNat 0) (Kron.basic.num 0) (_d1 (OfNat.ofNat 16 * A ^ OfNat.ofNat 2 * B ^ OfNat.ofNat 2 - OfNat.ofNat 64 * B ^ OfNat.ofNat 3 - OfNat.ofNat 16 * A ^ OfNat.ofNat 3 * c - OfNat.ofNat 27 * c ^ OfNat.ofNat 2 + OfNat.ofNat 72 * A * B * c) (Kron.basic.add (Kron.basic.diff (Kron.basic.diff (Kron.basic.diff (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 16) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice)) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice)) (Kron.basic.mul (Kron.basic.num 64) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.plus))) (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 16) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus)) (Kron.atom 2))) (Kron.basic.mul (Kron.basic.num 27) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.twice))) (Kron.basic.mul (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 72) (Kron.atom 0)) (Kron.atom 1)) (Kron.atom 2))) ((OfNat.ofNat 16 * A ^ 2 + -OfNat.ofNat 64 * B) * (OfNat.ofNat 1 ^ OfNat.ofNat 2 * X (OfNat.ofNat 3) * OfNat.ofNat 0 - (B ^ OfNat.ofNat 2 - c * (A + OfNat.ofNat 1))) + (-OfNat.ofNat 16 * A ^ 2 + OfNat.ofNat 27 * c + (OfNat.ofNat 64 + -OfNat.ofNat 8 * A) * B) * c) (Kron.basic.add (Kron.basic.mul (Kron.basic.add (Kron.basic.mul (Kron.basic.num 16) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice)) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 64)) (Kron.atom 1))) (Kron.basic.diff (Kron.basic.mul (Kron.basic.mul (Kron.basic.pow (Kron.basic.num 1) Kron.Bin.one.twice) (Kron.atom 3)) (Kron.basic.num 0)) (Kron.basic.diff (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice) (Kron.basic.mul (Kron.atom 2) (Kron.basic.add (Kron.atom 0) (Kron.basic.num 1)))))) (Kron.basic.mul (Kron.basic.add (Kron.basic.add (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 16)) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice)) (Kron.basic.mul (Kron.basic.num 27) (Kron.atom 2))) (Kron.basic.mul (Kron.basic.add (Kron.basic.num 64) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 8)) (Kron.atom 0))) (Kron.atom 1))) (Kron.atom 2))) (_d1 (OfNat.ofNat 16 * A ^ OfNat.ofNat 2 * B ^ OfNat.ofNat 2 - OfNat.ofNat 64 * B ^ OfNat.ofNat 3 - OfNat.ofNat 16 * A ^ OfNat.ofNat 3 * c - OfNat.ofNat 27 * c ^ OfNat.ofNat 2) (Kron.basic.diff (Kron.basic.diff (Kron.basic.diff (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 16) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice)) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice)) (Kron.basic.mul (Kron.basic.num 64) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.plus))) (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 16) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus)) (Kron.atom 2))) (Kron.basic.mul (Kron.basic.num 27) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.twice))) (OfNat.ofNat 72 * A * B * c) (Kron.basic.mul (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 72) (Kron.atom 0)) (Kron.atom 1)) (Kron.atom 2)) (_d2 (OfNat.ofNat 16 * A ^ OfNat.ofNat 2 * B ^ OfNat.ofNat 2 - OfNat.ofNat 64 * B ^ OfNat.ofNat 3 - OfNat.ofNat 16 * A ^ OfNat.ofNat 3 * c) (Kron.basic.diff (Kron.basic.diff (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 16) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice)) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice)) (Kron.basic.mul (Kron.basic.num 64) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.plus))) (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 16) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus)) (Kron.atom 2))) (OfNat.ofNat 27 * c ^ OfNat.ofNat 2) (Kron.basic.mul (Kron.basic.num 27) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.twice)) (_d2 (OfNat.ofNat 16 * A ^ OfNat.ofNat 2 * B ^ OfNat.ofNat 2 - OfNat.ofNat 64 * B ^ OfNat.ofNat 3) (Kron.basic.diff (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 16) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice)) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice)) (Kron.basic.mul (Kron.basic.num 64) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.plus))) (OfNat.ofNat 16 * A ^ OfNat.ofNat 3 * c) (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 16) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus)) (Kron.atom 2)) (_d2 (OfNat.ofNat 16 * A ^ OfNat.ofNat 2 * B ^ OfNat.ofNat 2) (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 16) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice)) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice)) (OfNat.ofNat 64 * B ^ OfNat.ofNat 3) (Kron.basic.mul (Kron.basic.num 64) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.plus)) (_d3 (OfNat.ofNat 16 * A ^ OfNat.ofNat 2) (Kron.basic.mul (Kron.basic.num 16) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice)) (B ^ OfNat.ofNat 2) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice) (_d4 (A ^ OfNat.ofNat 2) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice) _d6 _d11) _d14) (_d3 (OfNat.ofNat 64) (Kron.basic.num 64) (B ^ OfNat.ofNat 3) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.plus) _d15 (_d12 Kron.Bin.one.plus _d13))) (_d3 (OfNat.ofNat 16 * A ^ OfNat.ofNat 3) (Kron.basic.mul (Kron.basic.num 16) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus)) c (Kron.atom 2) (_d4 (A ^ OfNat.ofNat 3) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.plus) _d6 (_d8 Kron.Bin.one.plus _d10)) _d16)) (_d3 (OfNat.ofNat 27) (Kron.basic.num 27) (c ^ OfNat.ofNat 2) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.twice) _d17 (_d7 c (Kron.atom 2) Kron.Bin.one.twice _d16))) (_d3 (OfNat.ofNat 72 * A * B) (Kron.basic.mul (Kron.basic.mul (Kron.basic.num 72) (Kron.atom 0)) (Kron.atom 1)) c (Kron.atom 2) (_d3 (OfNat.ofNat 72 * A) (Kron.basic.mul (Kron.basic.num 72) (Kron.atom 0)) B (Kron.atom 1) (_d3 (OfNat.ofNat 72) (Kron.basic.num 72) A (Kron.atom 0) (_d5 72) _d10) _d13) _d16)) (_d1 ((OfNat.ofNat 16 * A ^ 2 + -OfNat.ofNat 64 * B) * (OfNat.ofNat 1 ^ OfNat.ofNat 2 * X (OfNat.ofNat 3) * OfNat.ofNat 0 - (B ^ OfNat.ofNat 2 - c * (A + OfNat.ofNat 1)))) (Kron.basic.mul (Kron.basic.add (Kron.basic.mul (Kron.basic.num 16) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice)) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 64)) (Kron.atom 1))) (Kron.basic.diff (Kron.basic.mul (Kron.basic.mul (Kron.basic.pow (Kron.basic.num 1) Kron.Bin.one.twice) (Kron.atom 3)) (Kron.basic.num 0)) (Kron.basic.diff (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice) (Kron.basic.mul (Kron.atom 2) (Kron.basic.add (Kron.atom 0) (Kron.basic.num 1)))))) ((-OfNat.ofNat 16 * A ^ 2 + OfNat.ofNat 27 * c + (OfNat.ofNat 64 + -OfNat.ofNat 8 * A) * B) * c) (Kron.basic.mul (Kron.basic.add (Kron.basic.add (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 16)) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice)) (Kron.basic.mul (Kron.basic.num 27) (Kron.atom 2))) (Kron.basic.mul (Kron.basic.add (Kron.basic.num 64) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 8)) (Kron.atom 0))) (Kron.atom 1))) (Kron.atom 2)) (_d3 (OfNat.ofNat 16 * A ^ 2 + -OfNat.ofNat 64 * B) (Kron.basic.add (Kron.basic.mul (Kron.basic.num 16) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice)) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 64)) (Kron.atom 1))) (OfNat.ofNat 1 ^ OfNat.ofNat 2 * X (OfNat.ofNat 3) * OfNat.ofNat 0 - (B ^ OfNat.ofNat 2 - c * (A + OfNat.ofNat 1))) (Kron.basic.diff (Kron.basic.mul (Kron.basic.mul (Kron.basic.pow (Kron.basic.num 1) Kron.Bin.one.twice) (Kron.atom 3)) (Kron.basic.num 0)) (Kron.basic.diff (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice) (Kron.basic.mul (Kron.atom 2) (Kron.basic.add (Kron.atom 0) (Kron.basic.num 1))))) (_d1 (OfNat.ofNat 16 * A ^ 2) (Kron.basic.mul (Kron.basic.num 16) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice)) (-OfNat.ofNat 64 * B) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 64)) (Kron.atom 1)) (_d3 (OfNat.ofNat 16) (Kron.basic.num 16) (A ^ 2) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice) _d6 _d11) (_d3 (-OfNat.ofNat 64) (Kron.basic.neg (Kron.basic.num 64)) B (Kron.atom 1) (_d18 (OfNat.ofNat 64) (Kron.basic.num 64) _d15) _d13)) (_d2 (OfNat.ofNat 1 ^ OfNat.ofNat 2 * X (OfNat.ofNat 3) * OfNat.ofNat 0) (Kron.basic.mul (Kron.basic.mul (Kron.basic.pow (Kron.basic.num 1) Kron.Bin.one.twice) (Kron.atom 3)) (Kron.basic.num 0)) (B ^ OfNat.ofNat 2 - c * (A + OfNat.ofNat 1)) (Kron.basic.diff (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice) (Kron.basic.mul (Kron.atom 2) (Kron.basic.add (Kron.atom 0) (Kron.basic.num 1)))) (_d3 (OfNat.ofNat 1 ^ OfNat.ofNat 2 * X (OfNat.ofNat 3)) (Kron.basic.mul (Kron.basic.pow (Kron.basic.num 1) Kron.Bin.one.twice) (Kron.atom 3)) (OfNat.ofNat 0) (Kron.basic.num 0) (_d3 (OfNat.ofNat 1 ^ OfNat.ofNat 2) (Kron.basic.pow (Kron.basic.num 1) Kron.Bin.one.twice) (X (OfNat.ofNat 3)) (Kron.atom 3) (_d7 (OfNat.ofNat 1) (Kron.basic.num 1) Kron.Bin.one.twice _d19) (_d9 3 (Eq.refl true))) _d20) (_d2 (B ^ OfNat.ofNat 2) (Kron.basic.pow (Kron.atom 1) Kron.Bin.one.twice) (c * (A + OfNat.ofNat 1)) (Kron.basic.mul (Kron.atom 2) (Kron.basic.add (Kron.atom 0) (Kron.basic.num 1))) _d14 (_d3 c (Kron.atom 2) (A + OfNat.ofNat 1) (Kron.basic.add (Kron.atom 0) (Kron.basic.num 1)) _d16 (_d1 A (Kron.atom 0) (OfNat.ofNat 1) (Kron.basic.num 1) _d10 _d19))))) (_d3 (-OfNat.ofNat 16 * A ^ 2 + OfNat.ofNat 27 * c + (OfNat.ofNat 64 + -OfNat.ofNat 8 * A) * B) (Kron.basic.add (Kron.basic.add (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 16)) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice)) (Kron.basic.mul (Kron.basic.num 27) (Kron.atom 2))) (Kron.basic.mul (Kron.basic.add (Kron.basic.num 64) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 8)) (Kron.atom 0))) (Kron.atom 1))) c (Kron.atom 2) (_d1 (-OfNat.ofNat 16 * A ^ 2 + OfNat.ofNat 27 * c) (Kron.basic.add (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 16)) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice)) (Kron.basic.mul (Kron.basic.num 27) (Kron.atom 2))) ((OfNat.ofNat 64 + -OfNat.ofNat 8 * A) * B) (Kron.basic.mul (Kron.basic.add (Kron.basic.num 64) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 8)) (Kron.atom 0))) (Kron.atom 1)) (_d1 (-OfNat.ofNat 16 * A ^ 2) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 16)) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice)) (OfNat.ofNat 27 * c) (Kron.basic.mul (Kron.basic.num 27) (Kron.atom 2)) (_d3 (-OfNat.ofNat 16) (Kron.basic.neg (Kron.basic.num 16)) (A ^ 2) (Kron.basic.pow (Kron.atom 0) Kron.Bin.one.twice) (_d18 (OfNat.ofNat 16) (Kron.basic.num 16) _d6) _d11) (_d3 (OfNat.ofNat 27) (Kron.basic.num 27) c (Kron.atom 2) _d17 _d16)) (_d3 (OfNat.ofNat 64 + -OfNat.ofNat 8 * A) (Kron.basic.add (Kron.basic.num 64) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 8)) (Kron.atom 0))) B (Kron.atom 1) (_d1 (OfNat.ofNat 64) (Kron.basic.num 64) (-OfNat.ofNat 8 * A) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 8)) (Kron.atom 0)) _d15 (_d3 (-OfNat.ofNat 8) (Kron.basic.neg (Kron.basic.num 8)) A (Kron.atom 0) (_d18 (OfNat.ofNat 8) (Kron.basic.num 8) (_d5 8)) _d10)) _d13)) _d16))) _d20 (Eq.refl true))))
  have step (i k r) (s : i ≠ 0 ∧ k ≠ 0 ∧ r ≠ 0 ∧ k = i+1 ∧ r = i-1) :
      X i ^ 2 * X k * X r = c*(1-X i) := by
    rw [(m i k r s).2]; grind
  exact course _ _ _ _ (X 3) (X 4) (X 5) (X 6) j dn nc
    (by focus (rename_i _ri0 _ _ _; exact (Classical.byContradiction fun deny ↦ have _d0 := Wind.Laurent.power B (Wind.Laurent.link B (Int.ofNat 1) (OfNat.ofNat 1)) 2 (Wind.Laurent.link B (Int.ofNat 2) (OfNat.ofNat 1)) (Wind.Laurent.single B) (Wind.Laurent.raised B (Int.ofNat 1) (OfNat.ofNat 1) (OfNat.ofNat 1) 2 (Wind.Laurent.raisedUnit 2)); have _d1 := Wind.Laurent.nilL (Wind.Laurent.link B (Int.ofNat 2) (OfNat.ofNat 1)); have _d2 := Wind.Laurent.pull A (Wind.Laurent.link A (Int.ofNat 1) (OfNat.ofNat 1)); have _d3 := Wind.Laurent.nilL (Wind.Laurent.link A (Int.ofNat 1) (OfNat.ofNat 1)); have _d4 := Wind.Laurent.pull (OfNat.ofNat 1) (OfNat.ofNat 1); have _d5 := Wind.Laurent.nilL (OfNat.ofNat 1); have _d6 := Wind.Laurent.nilL (Wind.Laurent.link (A + OfNat.ofNat 1) (Int.ofNat 1) (OfNat.ofNat 1)); have _d7 := Wind.Laurent.nilL (Wind.Laurent.link (B ^ 2 - c * (A + OfNat.ofNat 1)) (Int.ofNat 1) (OfNat.ofNat 1)); have _d8 := Wind.Laurent.cancel c (Int.negSucc 0) (OfNat.ofNat 1); have _d9 := Wind.Laurent.safe c 0 (OfNat.ofNat 1) (Wind.Laurent.advance c (Wind.Laurent.link c (Int.ofNat 1) (OfNat.ofNat 1)) nc (Wind.Laurent.single c)); have _d10 := Wind.Laurent.left c (Int.negSucc 0) (OfNat.ofNat 1); have _d11 := _d10 (Wind.Laurent.link (B ^ 2 - c) (Int.ofNat 1) (OfNat.ofNat 1)) (Wind.Laurent.link (B ^ 2 - c) (Int.ofNat 1) (OfNat.ofNat 1)) (Wind.Laurent.nilL (Wind.Laurent.link (B ^ 2 - c) (Int.ofNat 1) (OfNat.ofNat 1))); let _d12 := Kron.interpret 4 (Kron.push F c (Kron.push F A (Kron.push F B (Kron.push F (X (OfNat.ofNat 3)) (Kron.fallback F))))); have _d13 := _d12.add; have _d14 := Kron.Model.sub _d12; have _d15 := _d12.mul; have _d16 := _d15 c (Kron.atom 0); have _d17 := Kron.interpret_atom 4 (Kron.push F c (Kron.push F A (Kron.push F B (Kron.push F (X (OfNat.ofNat 3)) (Kron.fallback F))))); have _d18 := _d17 0 (Eq.refl true); have _d19 := _d17 1 (Eq.refl true); have _d20 := _d14 (B ^ 2) (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.twice); have _d21 := Kron.Model.pow _d12 B (Kron.atom 2) Kron.Bin.one.twice (_d17 2 (Eq.refl true)); have _d22 := Kron.Model.one _d12; have _d23 := Kron.Model.zero _d12; Wind.boom (-OfNat.ofNat 1 * ((X (OfNat.ofNat 3) * OfNat.ofNat 0 - (B ^ 2 - c * (A + OfNat.ofNat 1))) * OfNat.ofNat 1)) (c * A - (B ^ 2 - c)) (Wind.eqScale (-OfNat.ofNat 1) ((X (OfNat.ofNat 3) * OfNat.ofNat 0 - (B ^ 2 - c * (A + OfNat.ofNat 1))) * OfNat.ofNat 1) (Wind.Laurent.finalEq (OfNat.ofNat 1 ^ OfNat.ofNat 2 * X (OfNat.ofNat 3) * OfNat.ofNat 0 - (B ^ OfNat.ofNat 2 - c * (A + OfNat.ofNat 1))) (Wind.Laurent.link (X (OfNat.ofNat 3) * OfNat.ofNat 0 - (B ^ 2 - c * (A + OfNat.ofNat 1))) (Int.ofNat 1) (OfNat.ofNat 1)) ((X (OfNat.ofNat 3) * OfNat.ofNat 0 - (B ^ 2 - c * (A + OfNat.ofNat 1))) * OfNat.ofNat 1) (Wind.eqDifference (OfNat.ofNat 1 ^ OfNat.ofNat 2 * X (OfNat.ofNat 3) * OfNat.ofNat 0) (B ^ OfNat.ofNat 2 - c * (A + OfNat.ofNat 1)) t.right) (Wind.Laurent.minus (OfNat.ofNat 1 ^ OfNat.ofNat 2 * X (OfNat.ofNat 3) * OfNat.ofNat 0) (B ^ OfNat.ofNat 2 - c * (A + OfNat.ofNat 1)) (OfNat.ofNat 1) (X (OfNat.ofNat 3) * OfNat.ofNat 0) (B ^ 2 - c * (A + OfNat.ofNat 1)) (Wind.Laurent.link (X (OfNat.ofNat 3) * OfNat.ofNat 0 - (B ^ 2 - c * (A + OfNat.ofNat 1))) (Int.ofNat 1) (OfNat.ofNat 1)) (Wind.Laurent.pull (OfNat.ofNat 1 ^ OfNat.ofNat 2 * X (OfNat.ofNat 3) * OfNat.ofNat 0) (Wind.Laurent.link (X (OfNat.ofNat 3)) (Int.ofNat 1) (Wind.Laurent.link (OfNat.ofNat 0) (Int.ofNat 1) (OfNat.ofNat 1))) (OfNat.ofNat 1) (Wind.Laurent.link (X (OfNat.ofNat 3)) (Int.ofNat 1) (Wind.Laurent.link (OfNat.ofNat 0) (Int.ofNat 1) (OfNat.ofNat 1))) (X (OfNat.ofNat 3) * OfNat.ofNat 0) (Wind.Laurent.times (OfNat.ofNat 1 ^ OfNat.ofNat 2 * X (OfNat.ofNat 3)) (OfNat.ofNat 0) (Wind.Laurent.link (X (OfNat.ofNat 3)) (Int.ofNat 1) (OfNat.ofNat 1)) (Wind.Laurent.link (OfNat.ofNat 0) (Int.ofNat 1) (OfNat.ofNat 1)) (Wind.Laurent.link (X (OfNat.ofNat 3)) (Int.ofNat 1) (Wind.Laurent.link (OfNat.ofNat 0) (Int.ofNat 1) (OfNat.ofNat 1))) (Wind.Laurent.times (OfNat.ofNat 1 ^ OfNat.ofNat 2) (X (OfNat.ofNat 3)) (OfNat.ofNat 1) (Wind.Laurent.link (X (OfNat.ofNat 3)) (Int.ofNat 1) (OfNat.ofNat 1)) (Wind.Laurent.link (X (OfNat.ofNat 3)) (Int.ofNat 1) (OfNat.ofNat 1)) (Wind.Laurent.power (OfNat.ofNat 1) (OfNat.ofNat 1) 2 (OfNat.ofNat 1) Wind.Laurent.unit (Wind.Laurent.raisedUnit 2)) (Wind.Laurent.single (X (OfNat.ofNat 3))) (Wind.Laurent.nilL (Wind.Laurent.link (X (OfNat.ofNat 3)) (Int.ofNat 1) (OfNat.ofNat 1)))) (Wind.Laurent.single (OfNat.ofNat 0)) (Wind.Laurent.left (X (OfNat.ofNat 3)) (Int.ofNat 1) (OfNat.ofNat 1) (Wind.Laurent.link (OfNat.ofNat 0) (Int.ofNat 1) (OfNat.ofNat 1)) (Wind.Laurent.link (OfNat.ofNat 0) (Int.ofNat 1) (OfNat.ofNat 1)) (Wind.Laurent.nilL (Wind.Laurent.link (OfNat.ofNat 0) (Int.ofNat 1) (OfNat.ofNat 1))))) (Wind.Laurent.nilL (Wind.Laurent.link (X (OfNat.ofNat 3)) (Int.ofNat 1) (Wind.Laurent.link (OfNat.ofNat 0) (Int.ofNat 1) (OfNat.ofNat 1)))) (Wind.Laurent.polyMoreOne (X (OfNat.ofNat 3)) (Wind.Laurent.link (OfNat.ofNat 0) (Int.ofNat 1) (OfNat.ofNat 1)) (OfNat.ofNat 0) (Wind.Laurent.polyLastOne (OfNat.ofNat 0)))) (Wind.Laurent.pull (B ^ OfNat.ofNat 2 - c * (A + OfNat.ofNat 1)) (Wind.Laurent.link (B ^ 2 - c * (A + OfNat.ofNat 1)) (Int.ofNat 1) (OfNat.ofNat 1)) (OfNat.ofNat 1) (Wind.Laurent.link (B ^ 2 - c * (A + OfNat.ofNat 1)) (Int.ofNat 1) (OfNat.ofNat 1)) (B ^ 2 - c * (A + OfNat.ofNat 1)) (Wind.Laurent.minus (B ^ OfNat.ofNat 2) (c * (A + OfNat.ofNat 1)) (OfNat.ofNat 1) (B ^ 2) (c * (A + OfNat.ofNat 1)) (Wind.Laurent.link (B ^ 2 - c * (A + OfNat.ofNat 1)) (Int.ofNat 1) (OfNat.ofNat 1)) (Wind.Laurent.pull (B ^ OfNat.ofNat 2) (Wind.Laurent.link B (Int.ofNat 2) (OfNat.ofNat 1)) (OfNat.ofNat 1) (Wind.Laurent.link B (Int.ofNat 2) (OfNat.ofNat 1)) (B ^ 2) _d0 _d1 (Wind.Laurent.polyLast B 2)) (Wind.Laurent.pull (c * (A + OfNat.ofNat 1)) (Wind.Laurent.link c (Int.ofNat 1) (Wind.Laurent.link (A + OfNat.ofNat 1) (Int.ofNat 1) (OfNat.ofNat 1))) (OfNat.ofNat 1) (Wind.Laurent.link c (Int.ofNat 1) (Wind.Laurent.link (A + OfNat.ofNat 1) (Int.ofNat 1) (OfNat.ofNat 1))) (c * (A + OfNat.ofNat 1)) (Wind.Laurent.times c (A + OfNat.ofNat 1) (Wind.Laurent.link c (Int.ofNat 1) (OfNat.ofNat 1)) (Wind.Laurent.link (A + OfNat.ofNat 1) (Int.ofNat 1) (OfNat.ofNat 1)) (Wind.Laurent.link c (Int.ofNat 1) (Wind.Laurent.link (A + OfNat.ofNat 1) (Int.ofNat 1) (OfNat.ofNat 1))) (Wind.Laurent.single c) (Wind.Laurent.plus A (OfNat.ofNat 1) (OfNat.ofNat 1) A (OfNat.ofNat 1) (Wind.Laurent.link (A + OfNat.ofNat 1) (Int.ofNat 1) (OfNat.ofNat 1)) (_d2 (OfNat.ofNat 1) (Wind.Laurent.link A (Int.ofNat 1) (OfNat.ofNat 1)) A (Wind.Laurent.single A) _d3 (Wind.Laurent.polyLastOne A)) (_d4 (OfNat.ofNat 1) (OfNat.ofNat 1) (OfNat.ofNat 1) Wind.Laurent.unit _d5 Wind.Laurent.unit) _d6) (Wind.Laurent.left c (Int.ofNat 1) (OfNat.ofNat 1) (Wind.Laurent.link (A + OfNat.ofNat 1) (Int.ofNat 1) (OfNat.ofNat 1)) (Wind.Laurent.link (A + OfNat.ofNat 1) (Int.ofNat 1) (OfNat.ofNat 1)) _d6)) (Wind.Laurent.nilL (Wind.Laurent.link c (Int.ofNat 1) (Wind.Laurent.link (A + OfNat.ofNat 1) (Int.ofNat 1) (OfNat.ofNat 1)))) (Wind.Laurent.polyMoreOne c (Wind.Laurent.link (A + OfNat.ofNat 1) (Int.ofNat 1) (OfNat.ofNat 1)) (A + OfNat.ofNat 1) (Wind.Laurent.polyLastOne (A + OfNat.ofNat 1)))) _d7) _d7 (Wind.Laurent.polyLastOne (B ^ 2 - c * (A + OfNat.ofNat 1)))) (Wind.Laurent.nilL (Wind.Laurent.link (X (OfNat.ofNat 3) * OfNat.ofNat 0 - (B ^ 2 - c * (A + OfNat.ofNat 1))) (Int.ofNat 1) (OfNat.ofNat 1)))) (Wind.Laurent.keep (X (OfNat.ofNat 3) * OfNat.ofNat 0 - (B ^ 2 - c * (A + OfNat.ofNat 1))) (Int.ofNat 1) (OfNat.ofNat 1) (OfNat.ofNat 1) Wind.Laurent.stop))) (Wind.Laurent.safe (c * A - (B ^ 2 - c)) 0 (OfNat.ofNat 1) (Wind.Laurent.advanceTail c (Int.negSucc 0) (Wind.Laurent.link (c * A - (B ^ 2 - c)) (Int.ofNat 1) (OfNat.ofNat 1)) (Wind.Laurent.advance (A - (B ^ OfNat.ofNat 2 / c - OfNat.ofNat 1)) (Wind.Laurent.link c (Int.negSucc 0) (Wind.Laurent.link (c * A - (B ^ 2 - c)) (Int.ofNat 1) (OfNat.ofNat 1))) (Wind.neDifference A (B ^ OfNat.ofNat 2 / c - OfNat.ofNat 1) deny) (Wind.Laurent.minus A (B ^ OfNat.ofNat 2 / c - OfNat.ofNat 1) (Wind.Laurent.link c (Int.negSucc 0) (OfNat.ofNat 1)) (c * A) (B ^ 2 - c) (Wind.Laurent.link c (Int.negSucc 0) (Wind.Laurent.link (c * A - (B ^ 2 - c)) (Int.ofNat 1) (OfNat.ofNat 1))) (_d2 (Wind.Laurent.link c (Int.negSucc 0) (OfNat.ofNat 1)) (Wind.Laurent.link c (Int.ofNat 1) (Wind.Laurent.link A (Int.ofNat 1) (OfNat.ofNat 1))) (c * A) (Wind.Laurent.single A) (_d8 (Wind.Laurent.link A (Int.ofNat 1) (OfNat.ofNat 1)) (Wind.Laurent.link A (Int.ofNat 1) (OfNat.ofNat 1)) _d3 _d9) (Wind.Laurent.polyMoreOne c (Wind.Laurent.link A (Int.ofNat 1) (OfNat.ofNat 1)) A (Wind.Laurent.polyLastOne A))) (Wind.Laurent.pull (B ^ OfNat.ofNat 2 / c - OfNat.ofNat 1) (Wind.Laurent.link c (Int.negSucc 0) (Wind.Laurent.link (B ^ 2 - c) (Int.ofNat 1) (OfNat.ofNat 1))) (Wind.Laurent.link c (Int.negSucc 0) (OfNat.ofNat 1)) (Wind.Laurent.link (B ^ 2 - c) (Int.ofNat 1) (OfNat.ofNat 1)) (B ^ 2 - c) (Wind.Laurent.minus (B ^ OfNat.ofNat 2 / c) (OfNat.ofNat 1) (Wind.Laurent.link c (Int.negSucc 0) (OfNat.ofNat 1)) (B ^ 2) c (Wind.Laurent.link c (Int.negSucc 0) (Wind.Laurent.link (B ^ 2 - c) (Int.ofNat 1) (OfNat.ofNat 1))) (Wind.Laurent.pull (B ^ OfNat.ofNat 2 / c) (Wind.Laurent.link c (Int.negSucc 0) (Wind.Laurent.link B (Int.ofNat 2) (OfNat.ofNat 1))) (Wind.Laurent.link c (Int.negSucc 0) (OfNat.ofNat 1)) (Wind.Laurent.link B (Int.ofNat 2) (OfNat.ofNat 1)) (B ^ 2) (Wind.Laurent.divide (B ^ OfNat.ofNat 2) c (Wind.Laurent.link B (Int.ofNat 2) (OfNat.ofNat 1)) (Wind.Laurent.link c (Int.negSucc 0) (OfNat.ofNat 1)) (Wind.Laurent.link c (Int.negSucc 0) (Wind.Laurent.link B (Int.ofNat 2) (OfNat.ofNat 1))) _d0 (Wind.Laurent.invert c (Wind.Laurent.link c (Int.ofNat 1) (OfNat.ofNat 1)) (Wind.Laurent.link c (Int.negSucc 0) (OfNat.ofNat 1)) (Wind.Laurent.single c) (Wind.Laurent.invSafe c (Int.ofNat 1) (OfNat.ofNat 1) (OfNat.ofNat 1) (Wind.Laurent.link c (Int.negSucc 0) (OfNat.ofNat 1)) Wind.Laurent.invUnit (Wind.Laurent.nilR (Wind.Laurent.link c (Int.negSucc 0) (OfNat.ofNat 1))))) (Wind.Laurent.right c (Int.negSucc 0) (Wind.Laurent.link B (Int.ofNat 2) (OfNat.ofNat 1)) (OfNat.ofNat 1) (Wind.Laurent.link B (Int.ofNat 2) (OfNat.ofNat 1)) (Wind.Laurent.nilR (Wind.Laurent.link B (Int.ofNat 2) (OfNat.ofNat 1))))) (_d10 (Wind.Laurent.link B (Int.ofNat 2) (OfNat.ofNat 1)) (Wind.Laurent.link B (Int.ofNat 2) (OfNat.ofNat 1)) _d1) (Wind.Laurent.polyLast B 2)) (_d4 (Wind.Laurent.link c (Int.negSucc 0) (OfNat.ofNat 1)) (Wind.Laurent.link c (Int.ofNat 1) (OfNat.ofNat 1)) c Wind.Laurent.unit (_d8 (OfNat.ofNat 1) (OfNat.ofNat 1) _d5 _d9) (Wind.Laurent.polyLastOne c)) _d11) _d11 (Wind.Laurent.polyLastOne (B ^ 2 - c))) (_d10 (Wind.Laurent.link (c * A - (B ^ 2 - c)) (Int.ofNat 1) (OfNat.ofNat 1)) (Wind.Laurent.link (c * A - (B ^ 2 - c)) (Int.ofNat 1) (OfNat.ofNat 1)) (Wind.Laurent.nilL (Wind.Laurent.link (c * A - (B ^ 2 - c)) (Int.ofNat 1) (OfNat.ofNat 1)))))))) (Kron.Model.finish _d12 (c * A - (B ^ 2 - c) + -OfNat.ofNat 1 * ((X (OfNat.ofNat 3) * OfNat.ofNat 0 - (B ^ 2 - c * (A + OfNat.ofNat 1))) * OfNat.ofNat 1)) (Kron.basic.add (Kron.basic.diff (Kron.basic.mul (Kron.atom 0) (Kron.atom 1)) (Kron.basic.diff (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.twice) (Kron.atom 0))) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 1)) (Kron.basic.mul (Kron.basic.diff (Kron.basic.mul (Kron.atom 3) (Kron.basic.num 0)) (Kron.basic.diff (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.twice) (Kron.basic.mul (Kron.atom 0) (Kron.basic.add (Kron.atom 1) (Kron.basic.num 1))))) (Kron.basic.num 1)))) (OfNat.ofNat 0) (Kron.basic.num 0) (_d13 (c * A - (B ^ 2 - c)) (Kron.basic.diff (Kron.basic.mul (Kron.atom 0) (Kron.atom 1)) (Kron.basic.diff (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.twice) (Kron.atom 0))) (-OfNat.ofNat 1 * ((X (OfNat.ofNat 3) * OfNat.ofNat 0 - (B ^ 2 - c * (A + OfNat.ofNat 1))) * OfNat.ofNat 1)) (Kron.basic.mul (Kron.basic.neg (Kron.basic.num 1)) (Kron.basic.mul (Kron.basic.diff (Kron.basic.mul (Kron.atom 3) (Kron.basic.num 0)) (Kron.basic.diff (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.twice) (Kron.basic.mul (Kron.atom 0) (Kron.basic.add (Kron.atom 1) (Kron.basic.num 1))))) (Kron.basic.num 1))) (_d14 (c * A) (Kron.basic.mul (Kron.atom 0) (Kron.atom 1)) (B ^ 2 - c) (Kron.basic.diff (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.twice) (Kron.atom 0)) (_d16 A (Kron.atom 1) _d18 _d19) (_d20 c (Kron.atom 0) _d21 _d18)) (_d15 (-OfNat.ofNat 1) (Kron.basic.neg (Kron.basic.num 1)) ((X (OfNat.ofNat 3) * OfNat.ofNat 0 - (B ^ 2 - c * (A + OfNat.ofNat 1))) * OfNat.ofNat 1) (Kron.basic.mul (Kron.basic.diff (Kron.basic.mul (Kron.atom 3) (Kron.basic.num 0)) (Kron.basic.diff (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.twice) (Kron.basic.mul (Kron.atom 0) (Kron.basic.add (Kron.atom 1) (Kron.basic.num 1))))) (Kron.basic.num 1)) (_d12.neg (OfNat.ofNat 1) (Kron.basic.num 1) _d22) (_d15 (X (OfNat.ofNat 3) * OfNat.ofNat 0 - (B ^ 2 - c * (A + OfNat.ofNat 1))) (Kron.basic.diff (Kron.basic.mul (Kron.atom 3) (Kron.basic.num 0)) (Kron.basic.diff (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.twice) (Kron.basic.mul (Kron.atom 0) (Kron.basic.add (Kron.atom 1) (Kron.basic.num 1))))) (OfNat.ofNat 1) (Kron.basic.num 1) (_d14 (X (OfNat.ofNat 3) * OfNat.ofNat 0) (Kron.basic.mul (Kron.atom 3) (Kron.basic.num 0)) (B ^ 2 - c * (A + OfNat.ofNat 1)) (Kron.basic.diff (Kron.basic.pow (Kron.atom 2) Kron.Bin.one.twice) (Kron.basic.mul (Kron.atom 0) (Kron.basic.add (Kron.atom 1) (Kron.basic.num 1)))) (_d15 (X (OfNat.ofNat 3)) (Kron.atom 3) (OfNat.ofNat 0) (Kron.basic.num 0) (_d17 3 (Eq.refl true)) _d23) (_d20 (c * (A + OfNat.ofNat 1)) (Kron.basic.mul (Kron.atom 0) (Kron.basic.add (Kron.atom 1) (Kron.basic.num 1))) _d21 (_d16 (A + OfNat.ofNat 1) (Kron.basic.add (Kron.atom 1) (Kron.basic.num 1)) _d18 (_d13 A (Kron.atom 1) (OfNat.ofNat 1) (Kron.basic.num 1) _d19 _d22)))) _d22))) _d23 (Eq.refl true))))) (by grind)
    (one ▸ ne 3 1 (by decide)) (two ▸ ne 3 2 (by decide))
    (one ▸ ne 4 1 (by decide)) (two ▸ ne 4 2 (by decide))
    (ne 3 4 (by decide))
    (two ▸ step 3 4 2 (by decide))
    (step 4 5 3 (by decide)) (step 5 6 4 (by decide))
    (by simpa only [seven] using step 6 7 5 (by decide))
end Rudder
end OAI.NumberTheory.RankCircuits.XL.EC
end
end
end


/- @MOD OAI.NumberTheory.RankCircuits.XL.EC.Sextant -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.EC

open Reef

variable {F K : Type} [Field F] [Field K] [CharZero F] [CharZero K]
  {E : WeierstrassCurve F} [E.IsShortNF] [E.IsElliptic]

omit [CharZero F] [E.IsShortNF] in
lemma Full.fill [Geometry] [IsAlgClosed K] (h : Full E)
    (i : F →+* K) {n : ℕ} (ne : n ≠ 0) (Q : Pt (E.map i)) (t : n • Q = 0) :
    ∃ P : Pt E, Pt.map i rfl P = Q := by
  obtain ⟨g,hg⟩ := h n ne
  have card : Nat.card (ZMod n × ZMod n) = n^2 := by
    simp [Nat.card_prod,Nat.card_zmod,sq]
  have tor (z : ZMod n × ZMod n) : n • z = 0 := by ext <;> simp [nsmul_eq_mul]
  obtain ⟨z,ez⟩ := (Geometry.fibrous (E.map i)).fill ne
    (fun z => Pt.map i rfl (g z)) card ((Pt.map_injective i rfl).comp hg)
    (fun z => by rw [← map_nsmul,← map_nsmul,tor,map_zero,map_zero]) t
  exact ⟨g z,ez⟩

namespace Star

omit [CharZero F] [CharZero K] in
lemma triple (i : F →+* K) (A B C : K) (z : F) (r : IsPrimitiveRoot z 5)
    (h : ∀ u : F, u^5 = 1 → ∃ y, i y = A + B*i u + C*(i u)^2) :
    ∃ x y, i x = A ∧ i y = B := by
  have rz := r.pow_eq_one
  obtain ⟨v,e⟩ := h 1 (by simp)
  rw [map_one,one_pow,mul_one,mul_one] at e
  have step (u : F) (n : u ≠ 1) (t : u^5 = 1) :
      ∃ x, i x = B+C*(1+i u) := by
    obtain ⟨y,f⟩ := h u t
    refine ⟨(y-v)/(u-1),?_⟩
    rw [map_div₀,map_sub,e,f,div_eq_iff ((map_ne_zero i).mpr (sub_ne_zero.mpr n)),map_sub,map_one]
    ring
  have n := r.ne_one (by decide)
  have m : z^2 ≠ 1 := fun k => (by decide : ¬ 5 ∣ (2 : ℕ)) (r.dvd_of_pow_eq_one _ k)
  have d : z-z^2 ≠ 0 := by grind
  obtain ⟨x,f⟩ := step z n rz
  obtain ⟨y,g⟩ := step (z^2) m (by rw [pow_right_comm,rz,one_pow])
  let c := (x-y)/(z-z^2)
  have ec : i c = C := by
    rw [show c = _ from rfl,map_div₀,div_eq_iff ((map_ne_zero i).mpr d),
      map_sub,f,g,map_sub]
    ring
  exact ⟨v-x+c*z,x-c*(1+z),by simp [e,f,ec]; ring,by simp [f,ec]⟩

lemma bearing [Geometry] [IsAlgClosed K] (h : Full E) (l : Lights F)
    (i : F →+* K) {a b : K} (p : Pose (E.map i) a b) :
    ∃ r, i r = a/b := by
  obtain ⟨z,r⟩ := l 5 (by decide)
  have echo (u : F) (t : u^5 = 1) :
      ∃ w, i w = b^2/D a b + (-a*b/D a b)*i u + (-(a^2)/D a b)*(i u)^2 := by
    have k : (i u)^5 = 1 := by rw [← map_pow,t,map_one]
    obtain ⟨Q,_,tQ,e⟩ := p.rotor k
    obtain ⟨P,rfl⟩ := h.fill i (by decide) Q tQ
    have d : i (dex P) = dex (Pt.map i rfl P) := by
      simp [dex,← map_nsmul]
    refine ⟨u/dex P,?_⟩
    rw [map_div₀,d]
    have nz : i u ≠ 0 := by grind
    have nd := left_ne_zero_of_mul (e.trans_ne (mul_ne_zero p.d nz))
    field_simp [nd,p.d]
    grind
  obtain ⟨x,y,e,f⟩ := triple i _ _ _ z r echo
  refine ⟨-y/x,?_⟩
  rw [map_div₀,map_neg,e,f]
  field_simp [p.d,p.b_ne]

lemma coordinate [Geometry] (h : Full E) (l : Lights F) :
    ∃ r : F, D r 1 ≠ 0 ∧ E.j * (D r 1)^5 = (H r 1)^3 := by
  let i := algebraMap F (AlgebraicClosure F)
  obtain ⟨a,b,p⟩ := pose (E.map i)
  obtain ⟨r,t⟩ := bearing h l i p
  have e : b*(i r) = a := by rw [t,mul_div_cancel₀ _ p.b_ne]
  have d : D a b = b^12 * i (D r 1) := by rw [map_D,map_one,← D_scale,e,mul_one]
  have g : H a b = b^20 * i (H r 1) := by rw [map_H,map_one,← H_scale,e,mul_one]
  refine ⟨r,fun s => p.d (by rw [d,s,map_zero,mul_zero]),i.injective ?_⟩
  have j := p.j
  rw [d,g,mul_pow,mul_pow,← pow_mul,← pow_mul,(E.map_j i)] at j
  rw [map_mul,map_pow,map_pow]
  exact mul_left_cancel₀ (pow_ne_zero 60 p.b_ne) ((mul_left_comm ..).trans j)

lemma quintic [Geometry] (h : Full E) (l : Lights F) :
    ∃ z : F, E.j = z^3*(z^2+5*z+40) := by
  obtain ⟨r,d,j⟩ := coordinate h l
  refine ⟨(r^12+r^11-6*r^10-20*r^9+15*r^8-24*r^7+11*r^6+
    24*r^5+15*r^4+20*r^3-6*r^2-r+1)/D r 1,?_⟩
  rw [(eq_div_iff (pow_ne_zero _ d)).mpr j]
  field_simp [d]
  unfold H hForm D
  ring
end Star
end OAI.NumberTheory.RankCircuits.XL.EC
end
end
end


/- @MOD OAI.NumberTheory.RankCircuits.XL.EC.Pool -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.EC

variable {K : Type} [Field K]

def Bank (x : K) : Prop :=
  x = -25 ∨ x = -20 ∨ x = -16 ∨ x = 0 ∨ x = 20

def Isle (x : K) : Prop :=
  ∃ d : K, d ^ 2 = 5 ∧ (x = -10+6*d ∨ x = 50+30*d)

class LowTide : Prop where
  pool {K : Type} [Field K] [CharZero K] (G : Gold K) (x y : K)
    (e : y ^ 2 = x*(x+16)*(x+25)) : Bank x ∨ Isle x

variable [CharZero K] (G : Gold K)
include G

lemma fracture {x : K} (h : Isle x) (z : K) (k : z ^ 2 = x+25) : False := by
  let w := z * G.turn z
  have ww : G.turn w = w := by rw [show w = _ from rfl,map_mul,G.twice,mul_comm]
  have ws : w ^ 2 = (x+25)*(G.turn x + 25) := by
    dsimp [w]
    rw [mul_pow, ← map_pow,k,map_add,map_ofNat]
  obtain ⟨d,r,h⟩ := h
  have or : w = 3*d ∨ w = -(3*d) ∨ w = 15*d ∨ w = -(15*d) := by
    rcases h with rfl|rfl <;>
      rw [map_add,map_mul,G.flipRoot r] at ws
    · rw [map_neg,map_ofNat,map_ofNat] at ws
      grind
    · rw [map_ofNat,map_ofNat] at ws
      grind
  rcases or with e|e|e|e <;>
    simp only [e,map_neg,map_mul,map_ofNat,G.flipRoot r] at ww <;>
    grind
end OAI.NumberTheory.RankCircuits.XL.EC
end
end
end


