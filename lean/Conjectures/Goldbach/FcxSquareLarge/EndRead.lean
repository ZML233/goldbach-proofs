import Conjectures.Goldbach.FcxSquareLarge.EndLines

/-
SPDX-License-Identifier: Apache-2.0
Exact integral tests for the two height bounds, with the coefficients
of a direction stored in two fields.
-/
namespace EndGrid.Read
open SquareSmall SquareSmall.Verify

def unit : ℕ := 1125899906842624
def bias : ℕ := 562949953421312
def width : ℕ := 1267650600228229401496703205376
def r (a : ℕ) := a % unit
def s (a : ℕ) := a / unit % unit
def vec (a : ℕ) : ℤ × ℤ := (r a,↑(s a)-bias)

def enough (neg : Bool) (z D n F H : ℕ) :=
  if neg then
    decide (2^210*H^3 < z^3*n^6) || decide (16*(z*D^2)^4*H^9 < (z*n^2)^9)
  else
    decide (2*D^2*H^3+6*2^210*F^2 < z^2*n^6) ||
    (decide (2*D^2*H^3 ≤ z^2*n^6) &&
      decide ((6*F^2)^3*16*(z*D^2)^4 < (z^2*n^6-2*D^2*H^3)^3))

def valid (neg : Bool) (z D n F H a : ℕ) :=
  Nat.gcd (r a) (delta (s a) bias) == 1 && F != D && enough neg z D n F H

variable {neg : Bool} {z D n a : ℕ} {x : Raw} {g : Form} {F H : ℤ}

lemma enough_ok (h : enough neg z D n F.natAbs H.natAbs = true) : Limit neg z D n F H := by
  cases neg
  · simp only [enough,Limit,Bool.false_eq_true,ite_false,Bool.or_eq_true,Bool.and_eq_true,
      decide_eq_true_eq] at h ⊢
    rcases h with h|⟨hh,h⟩
    · exact .inl (by simpa only [Int.natCast_mul,Int.natCast_add,Int.natCast_pow,
        Int.natCast_natAbs,Nat.cast_ofNat,sq_abs] using Int.ofNat_lt.mpr h)
    exact .inr (by simpa only [Int.natCast_mul,Int.natCast_sub hh,Int.natCast_pow,
      Int.natCast_natAbs,Nat.cast_ofNat,sq_abs] using Int.ofNat_lt.mpr h)
  simp only [enough,Limit,ite_true,Bool.or_eq_true,decide_eq_true_eq] at h ⊢
  rcases h with h|h
  · exact .inl (by simpa only [Int.natCast_mul,Int.natCast_pow,Int.natCast_natAbs,
      Nat.cast_ofNat] using Int.ofNat_lt.mpr h)
  exact .inr (by simpa only [Int.natCast_mul,Int.natCast_pow,Int.natCast_natAbs,
    Nat.cast_ofNat] using Int.ofNat_lt.mpr h)

lemma valid_ok (hf : x.Fits g)
    (h : valid neg z D n (x.valF (r a) (s a) bias) (x.valH (r a) (s a) bias) a = true) :
    Witness neg z D n g (vec a).1 (vec a).2 := by
  rw [hf.valF,hf.valH] at h
  simp only [valid,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at h
  refine ⟨?_,?_,enough_ok h.2⟩
  · rw [Int.isCoprime_iff_nat_coprime,Nat.coprime_iff_gcd_eq_one]
    simp only [vec,Int.natAbs_natCast,← delta_eq (show (s a:ℤ)-bias=(s a:ℤ)-bias by rfl)]
    exact h.1.1
  rw [← Int.natCast_natAbs]
  exact_mod_cast h.1.2

def direct (neg : Bool) (z D : ℕ) (x : Raw) (a : ℕ) :=
  let F := x.valF (r a) (s a) bias
  let H := x.valH (r a) (s a) bias
  let n := HighGrid.Read.chooseMod true z D F H
  HighGrid.Read.useMod true z D n F H && valid neg z D n F H a

lemma direct_ok (hf : x.Fits g) (h : direct neg z D x a = true) :
    ¬Solves neg z D g := by
  intro hg
  simp only [direct,Bool.and_eq_true] at h
  apply ordinary hg (valid_ok hf h.2)
  have hh := h.1
  generalize HighGrid.Read.chooseMod true z D _ _ = n at hh ⊢
  rw [hf.valF,hf.valH] at hh
  rcases HighGrid.Read.legal_ok hh with hm|hm
  · exact hm
  cases hm.1

end EndGrid.Read
