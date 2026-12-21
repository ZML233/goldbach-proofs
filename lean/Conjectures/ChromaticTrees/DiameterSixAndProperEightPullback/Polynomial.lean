module

public import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.PolynomialOperator
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.RingTheory.PowerSeries.Basic
public import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.WingPoolSignature
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

section

public section


noncomputable section

namespace DiameterSix

open Polynomial
open scoped BigOperators Polynomial


abbrev poleVariable {F : Type*} [Field F] : FractionRing F[X] :=
  algebraMap F[X] (FractionRing F[X]) X

abbrev poleConstant {F : Type*} [Field F] (a : F) : FractionRing F[X] :=
  algebraMap F[X] (FractionRing F[X]) (C a)

theorem algebraMap_poleVariable {F : Type*} [Field F] :
    algebraMap F[X] (FractionRing F[X]) X = poleVariable := rfl

theorem algebraMap_poleConstant {F : Type*} [Field F] (a : F) :
    algebraMap F[X] (FractionRing F[X]) (C a) = poleConstant a := rfl

theorem poleVariable_ne_zero {F : Type*} [Field F] : (poleVariable : FractionRing F[X]) ≠ 0 := by
  simpa only [poleVariable, map_zero] using
    (IsFractionRing.injective F[X] (FractionRing F[X])).ne (X_ne_zero (R := F))


theorem slope_source_iff {F : Type*} [Field F] {k : ℕ} {ζ : F}
    (hζ : IsPrimitiveRoot ζ k) (a m e : ℕ) :
    (poleConstant ζ / poleVariable ^ a : FractionRing F[X]) ^ m * (poleVariable ^ k) ^ e = 1 ↔
      k * e = a * m ∧ k ∣ m := by
  have monomial (c : F) (i j : ℕ) :
      poleConstant c * (poleVariable : FractionRing F[X]) ^ i = poleVariable ^ j ↔ i = j ∧ c = 1 := by
    constructor
    · intro h
      have hp : C c * X ^ i = (X : F[X]) ^ j :=
        IsFractionRing.injective (Polynomial F) (FractionRing F[X])
          (by simpa only [map_mul, map_pow, algebraMap_poleConstant, algebraMap_poleVariable] using h)
      have hc : c = 1 := by simpa [leadingCoeff_mul] using congrArg leadingCoeff hp
      exact ⟨by simpa [hc] using congrArg natDegree hp, hc⟩
    · rintro ⟨rfl, rfl⟩
      simp [poleConstant]
  have scale : (poleConstant ζ)^m = poleConstant (ζ^m) := by
    simp only [poleConstant, map_pow]
  rw [div_pow, div_mul_eq_mul_div,
    div_eq_one_iff_eq (pow_ne_zero _ (pow_ne_zero _ poleVariable_ne_zero)),
    scale, ← pow_mul, ← pow_mul, monomial, hζ.pow_eq_one_iff_dvd]


theorem wingRoot_injective {K : Type*} [Field K] {k eta : K}
    (hk : k ≠ 0) (heta : eta ≠ 1) :
    Function.Injective (fun b : K => (1 - (eta - 1) * b) / k) := by
  intro b b' h
  have hmul : (eta - 1) * b = (eta - 1) * b' :=
    sub_right_inj.mp ((div_left_inj' hk).mp h)
  exact mul_left_cancel₀ (sub_ne_zero.mpr heta) hmul


theorem recoverWingProfiles {K : Type*} [Field K] (embed : PowerSeries ℚ → K)
    (he : Function.Injective embed) (knownLeft knownRight : Multiset K)
    {k eta lam : K} (hk : k ≠ 0) (heta : eta ≠ 1) (hlam : lam ≠ 1) (delta : K) :
    Function.Injective (fun pools : Multiset (ℕ → ℕ) =>
      twoColourOperator (wingPolynomial knownLeft) (wingPolynomial knownRight) lam delta
        (wingPolynomial (pools.map (fun m => (1 - (eta - 1) * embed (clusterProfile m)) / k)))) := by
  apply (twoColourWings_injective knownLeft knownRight hlam delta).comp
  exact Multiset.map_injective ((wingRoot_injective hk heta).comp (he.comp clusterProfile_injective))


theorem recoverWingPools {K : Type*} [Field K] (embed : RationalField →+* K)
    (knownLeft knownRight : Multiset K) {k eta lam : K}
    (hk : k ≠ 0) (heta : eta ≠ 1) (hlam : lam ≠ 1) (delta : K) :
    Function.Injective (fun pools : Multiset (Multiset ℕ) =>
      twoColourOperator (wingPolynomial knownLeft) (wingPolynomial knownRight) lam delta
        (wingPolynomial (pools.map (fun p => (1 - (eta - 1) * embed (wingPoolSignature p)) / k)))) := by
  apply (twoColourWings_injective knownLeft knownRight hlam delta).comp
  exact Multiset.map_injective
    ((wingRoot_injective hk heta).comp (embed.injective.comp wingPoolSignature_injective))

private theorem parameter_pow_ne_one {K : Type*} [Field K] (embed : RationalField →+* K)
    {m : ℕ} (hm : 0 < m) : (embed rationalX) ^ m ≠ 1 := by
  intro h
  have hrat : (rationalX : RationalField) ^ m = 1 :=
    embed.injective (by simpa only [map_pow, map_one] using h)
  have hpol : (X : Polynomial ℚ) ^ m = 1 :=
    IsFractionRing.injective (Polynomial ℚ) (RationalField)
      (by simpa only [map_pow, algebraMap_rationalX, map_one] using hrat)
  have hd := congrArg Polynomial.natDegree hpol
  simp at hd
  omega


theorem recoverAtLeafySlope {K : Type*} [Field K] [CharZero K] (embed : RationalField →+* K)
    (knownLeft knownRight : Multiset K) {k a d : ℕ} (hk : 0 < k) (ha : 0 < a) (hd : 0 < d)
    (x : K) (hres : x ^ k * (embed rationalX) ^ a = 1) :
    let eta := embed rationalX / x
    Function.Injective (fun pools : Multiset (Multiset ℕ) =>
      twoColourOperator (wingPolynomial knownLeft) (wingPolynomial knownRight)
        (x ^ d) ((eta - 1) / k)
        (wingPolynomial (pools.map (fun p => (1 - (eta - 1) * embed (wingPoolSignature p)) / k)))) := by
  let z := embed rationalX
  have hx : x ≠ 0 := by
    rintro rfl
    simp only [zero_pow hk.ne', zero_mul, zero_ne_one] at hres
  have heta : z / x ≠ 1 := by
    intro he
    have hzx : z = x := (div_eq_one_iff_eq hx).mp he
    apply parameter_pow_ne_one embed (show 0 < k + a by omega)
    change z ^ (k + a) = 1
    rw [pow_add, hzx]
    simpa only [← hzx] using (show x ^ k * z ^ a = 1 from hres)
  have hlam : x ^ d ≠ 1 := by
    intro hl
    have hxpow : (x ^ k) ^ d = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul, hl, one_pow]
    have hp := congrArg (fun y : K => y ^ d) hres
    apply parameter_pow_ne_one embed (Nat.mul_pos ha hd)
    simpa only [mul_pow, hxpow, one_mul, ← pow_mul, one_pow] using hp
  exact recoverWingPools embed knownLeft knownRight (Nat.cast_ne_zero.mpr hk.ne')
    heta hlam ((z / x - 1) / k)

end DiameterSix
end
end
end
