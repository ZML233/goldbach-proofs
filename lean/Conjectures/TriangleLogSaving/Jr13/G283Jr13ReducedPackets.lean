import Conjectures.TriangleLogSaving.Jr13.G283Jr13ReducedData
import Conjectures.TriangleLogSaving.Jr13.G286Jr13LegacyResiduesPart08

namespace JR13

open Puncture (V normal)
open TLS09 (X Y modulus qNat part)

def reducedCoefficient (r : ℕ) : V := fun j =>
  if h : 1124 ≤ r ∧ r < 1132 then reducedExits ⟨r - 1124, by omega⟩ j
  else if r < 1124 then storedLegacyResidue r j
  else coefficient r j % modulus

private lemma reduced_coefficient_cast (r : ℕ) (j : Fin 4) :
    (reducedCoefficient r j : ZMod qNat) = (coefficient r j : ZMod qNat) := by
  unfold reducedCoefficient
  split
  · next hr =>
    rw [reducedExits_spec, show 1124 + (r - 1124) = r by omega]
    exact ZMod.intCast_mod _ _
  · split
    · next hr =>
      rw [storedLegacyResidue_spec hr]
      exact ZMod.intCast_mod _ _
    · exact ZMod.intCast_mod _ _

def reducedBV (r : ℕ) (paired : Bool) : V :=
  if paired then reducedCoefficient r + reducedCoefficient (par r) else reducedCoefficient r

private lemma reduced_bv_cast (r : ℕ) (u : Bool) (j : Fin 4) :
    (reducedBV r u j : ZMod qNat) = (bv r u j : ZMod qNat) := by
  cases u <;> simp [reducedBV,bv,reduced_coefficient_cast,Int.cast_add]

def reducedNormal (a b c : ℕ) (u v w : Bool) : V :=
  normal (reducedBV a u) (reducedBV b v) (reducedBV c w)

private lemma normal_cast_congr {m : ℕ} {a b c a' b' c' : V}
    (ha : ∀ j, (a j : ZMod m) = (a' j : ZMod m))
    (hb : ∀ j, (b j : ZMod m) = (b' j : ZMod m))
    (hc : ∀ j, (c j : ZMod m) = (c' j : ZMod m)) (j : Fin 4) :
    (normal a b c j : ZMod m) = (normal a' b' c' j : ZMod m) := by
  fin_cases j <;>
    simp [Puncture.normal,Puncture.minor,Int.cast_mul,Int.cast_sub,Int.cast_neg,ha,hb,hc]

private lemma reduced_normal_cast (a b c : ℕ) (u v w : Bool) (j : Fin 4) :
    (reducedNormal a b c u v w j : ZMod qNat) = (normal (bv a u) (bv b v) (bv c w) j : ZMod qNat) := by
  exact normal_cast_congr (reduced_bv_cast a u) (reduced_bv_cast b v) (reduced_bv_cast c w) j

private lemma part_eq_of_cast {a b : ℤ} (h : (a : ZMod qNat) = (b : ZMod qNat)) :
    part a = part b := by
  have e : (part a : ZMod qNat) = (part b : ZMod qNat) := by
    simpa only [TLS09.part_cast] using h
  have ev := congrArg ZMod.val e
  simpa only [ZMod.val_natCast_of_lt (TLS09.part_lt a),
    ZMod.val_natCast_of_lt (TLS09.part_lt b)] using ev

private lemma fit_congr {a b : V} (h : ∀ j, part (a j) = part (b j)) (m : ℕ) :
    TLS09.fitsWord a m = TLS09.fitsWord b m := by
  simp only [TLS09.fitsWord,TLS09.bright,TLS09.blend,h]

lemma reduced_packed (a b c : ℕ) (u v w : Bool) :
    packedLegacy a b c (reducedNormal a b c u v w) =
      packedLegacy a b c (normal (bv a u) (bv b v) (bv c w)) := by
  let x := reducedNormal a b c u v w
  let y := normal (bv a u) (bv b v) (bv c w)
  have h (j : Fin 4) : part (x j) = part (y j) :=
    part_eq_of_cast (reduced_normal_cast a b c u v w j)
  have h₁ : ∀ j, part (TLS09.removeLast x j) = part (TLS09.removeLast y j) := by
    intro j
    fin_cases j <;> simp [TLS09.removeLast,h]
  have h₂ : ∀ j, part (TLS09.onlyLast x j) = part (TLS09.onlyLast y j) := by
    intro j
    fin_cases j <;> simp [TLS09.onlyLast,h]
  change packedLegacy a b c x = packedLegacy a b c y
  simp only [packedLegacy,fit_congr h₁,fit_congr h₂,fit_congr h]

private lemma modulus_dvd_congr {x y : ℤ} (h : (x : ZMod qNat) = (y : ZMod qNat)) :
    (modulus ∣ x) ↔ (modulus ∣ y) := by
  change ((qNat : ℤ) ∣ x) ↔ ((qNat : ℤ) ∣ y)
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,← ZMod.intCast_zmod_eq_zero_iff_dvd,h]

lemma reduced_dvd_x {a b c r : ℕ} {u v w : Bool} :
    (modulus ∣ X (reducedNormal a b c u v w) (reducedCoefficient r)) ↔
      (modulus ∣ X (normal (bv a u) (bv b v) (bv c w)) (coefficient r)) := by
  apply modulus_dvd_congr
  simp only [TLS09.first_xy,Int.cast_add,Int.cast_mul,reduced_normal_cast,reduced_coefficient_cast]

lemma reduced_dvd_y {a b c r : ℕ} {u v w : Bool} :
    (modulus ∣ Y (reducedNormal a b c u v w) (reducedCoefficient r)) ↔
      (modulus ∣ Y (normal (bv a u) (bv b v) (bv c w)) (coefficient r)) := by
  apply modulus_dvd_congr
  simp only [TLS09.last_xy,Int.cast_mul,reduced_normal_cast,reduced_coefficient_cast]

lemma reduced_dvd_xy {a b c r : ℕ} {u v w : Bool} :
    (modulus ∣ X (reducedNormal a b c u v w) (reducedCoefficient r) +
        Y (reducedNormal a b c u v w) (reducedCoefficient r)) ↔
      (modulus ∣ X (normal (bv a u) (bv b v) (bv c w)) (coefficient r) +
        Y (normal (bv a u) (bv b v) (bv c w)) (coefficient r)) := by
  apply modulus_dvd_congr
  simp only [TLS09.first_xy,TLS09.last_xy,Int.cast_add,Int.cast_mul,reduced_normal_cast,
    reduced_coefficient_cast]

end JR13
