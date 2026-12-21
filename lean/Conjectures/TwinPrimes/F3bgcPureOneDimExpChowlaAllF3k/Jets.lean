import Conjectures.TwinPrimes.F3bgcPureOneDimExpChowlaAllF3k.Packing

section
/-
SPDX-License-Identifier: Apache-2.0
Residues at infinity and the adjoint of a Wronskian.
Adapted for finite fields of characteristic three from the Goldbach-Proofs
contributors' F3ChowlaSmallSlopeLinearFormsAndGcdStripping proof.
-/

namespace PureThree
variable {𝕂 : Type} [Field 𝕂] [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3]

namespace Chowla02
open Polynomial

noncomputable def res3 (Q f : (Polynomial 𝕂)) : 𝕂 :=
  (f %ₘ Q).coeff (Q.natDegree - 1)

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem res3_smul (Q f : Polynomial 𝕂) (a : 𝕂) :
    res3 Q (a • f) = a * res3 Q f := by
  change (modByMonicHom Q (a • f)).coeff _ = _
  rw [map_smul,AddMonoidAlgebra.coeff_smul_apply]
  rfl

omit [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem std_ext {x y : 𝕂} (h : ∀ a : 𝕂, standard 𝕂 (a*x) = standard 𝕂 (a*y)) :
    x = y := by
  apply AddChar.to_mulShift_inj_of_isPrimitive (AddChar.IsPrimitive.of_ne_one (standard_ne 𝕂))
  ext a
  rw [AddChar.mulShift_apply,AddChar.mulShift_apply,mul_comm x,mul_comm y]
  exact h a

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem res3_add (Q f g : (Polynomial 𝕂)) : res3 Q (f + g) = res3 Q f + res3 Q g := by
  rw [res3, add_modByMonic, coeff_add]
  rfl

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem res3_sub (Q f g : (Polynomial 𝕂)) : res3 Q (f - g) = res3 Q f - res3 Q g := by
  rw [res3, sub_modByMonic, coeff_sub]
  rfl

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem res3_zero (Q : (Polynomial 𝕂)) : res3 Q 0 = 0 := by
  rw [res3, zero_modByMonic, coeff_zero]

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem res3_congr {Q f g : (Polynomial 𝕂)} (hq : Q.Monic) (h : Q ∣ f - g) :
    res3 Q f = res3 Q g := by
  unfold res3
  rw [modByMonic_eq_of_dvd_sub hq h]

omit [Fintype 𝕂] [CharP 𝕂 3] in
theorem res3_scale {Q R : (Polynomial 𝕂)} (hq : Q.Monic) (hr : R.Monic) (f : (Polynomial 𝕂)) :
    res3 (Q*R) (R*f) = res3 Q f := by
  let u := f %ₘ Q
  have he : (R*f) %ₘ (Q*R) = (R*u) %ₘ (Q*R) := by
    symm
    apply modByMonic_eq_of_dvd_sub (hq.mul hr)
    rw [← mul_sub, mul_comm Q R]
    exact mul_dvd_mul_left R (dvd_modByMonic_sub f Q)
  unfold res3
  rw [he]
  change ((R*u) %ₘ (Q*R)).coeff _ = u.coeff _
  by_cases hu : u = 0
  · rw [hu, mul_zero, zero_modByMonic, coeff_zero, coeff_zero]
  have hd : u.natDegree < Q.natDegree := by
    apply (natDegree_lt_iff_degree_lt hu).mpr
    rw [← degree_eq_natDegree hq.ne_zero]
    exact degree_modByMonic_lt f hq
  have hlt : (R*u).degree < (Q*R).degree := by
    rw [degree_eq_natDegree (hq.mul hr).ne_zero]
    apply (natDegree_lt_iff_degree_lt (mul_ne_zero hr.ne_zero hu)).mp
    rw [natDegree_mul hr.ne_zero hu, natDegree_mul hq.ne_zero hr.ne_zero]
    omega
  rw [(modByMonic_eq_self_iff (hq.mul hr)).mpr hlt, natDegree_mul hq.ne_zero hr.ne_zero,
    show Q.natDegree + R.natDegree - 1 = R.natDegree + (Q.natDegree - 1) by omega,
    coeff_mul_add_eq_of_natDegree_le le_rfl (by omega : u.natDegree ≤ Q.natDegree - 1),
    hr.coeff_natDegree, one_mul]

omit [Fintype 𝕂] [CharP 𝕂 3] in
theorem res3_split {Q R : (Polynomial 𝕂)} (hq : Q.Monic) (hr : R.Monic) (f g : (Polynomial 𝕂)) :
    res3 (Q*R) (R*f + Q*g) = res3 Q f + res3 R g := by
  rw [res3_add, res3_scale hq hr, mul_comm Q R, res3_scale hr hq]

end Chowla02

namespace Chowla02

open Polynomial Finset
open scoped Classical

variable {Q Z Y : (Polynomial 𝕂)}

omit [Fintype 𝕂] [CharP 𝕂 3] in
theorem res3_short (hQ : Q.Monic) {B : (Polynomial 𝕂)} (hb : B.degree < Q.degree) {j : ℕ}
    (h : ∀ t : (Polynomial 𝕂), t.degree < ↑j → res3 Q (B*t) = 0) :
    B = 0 ∨ B.natDegree + j < Q.natDegree := by
  by_cases hz : B = 0
  · exact Or.inl hz
  right
  have hd : B.natDegree < Q.natDegree := by
    rwa [degree_eq_natDegree hz, degree_eq_natDegree hQ.ne_zero, Nat.cast_lt] at hb
  by_contra! hs
  let k := Q.natDegree - 1 - B.natDegree
  have hk : B.natDegree + k = Q.natDegree - 1 := by unfold k; omega
  have ht := h (X^k) (by rw [degree_X_pow, Nat.cast_lt]; unfold k; omega)
  have he : (B * X^k).degree < Q.degree := by
    rw [degree_eq_natDegree (mul_ne_zero hz (pow_ne_zero _ X_ne_zero)),
      degree_eq_natDegree hQ.ne_zero, Nat.cast_lt, natDegree_mul hz (pow_ne_zero _ X_ne_zero), natDegree_X_pow]
    omega
  rw [res3, (modByMonic_eq_self_iff hQ).mpr he, ← hk, coeff_mul_X_pow] at ht
  exact (leadingCoeff_ne_zero.mpr hz) ht

omit [Fintype 𝕂] [CharP 𝕂 3] in
theorem res3_ext (hQ : Q.Monic) (A B : Polynomial.degreeLT 𝕂 Q.natDegree)
    (he : ∀ t : Polynomial.degreeLT 𝕂 Q.natDegree, res3 Q (A.val*t.val) = res3 Q (B.val*t.val)) :
    A = B := by
  have hd := mem_degreeLT.mp ((degreeLT 𝕂 Q.natDegree).sub_mem A.property B.property)
  have hd' : (A.val - B.val).degree < Q.degree := by rwa [degree_eq_natDegree hQ.ne_zero]
  have h (t : (Polynomial 𝕂)) (ht : t.degree < ↑Q.natDegree) : res3 Q ((A.val - B.val)*t) = 0 := by
    rw [sub_mul, res3_sub, sub_eq_zero]
    exact he ⟨t, mem_degreeLT.mpr ht⟩
  exact Subtype.ext (sub_eq_zero.mp ((res3_short hQ hd' h).resolve_right (by omega)))

abbrev RP (Z Y : (Polynomial 𝕂)) := Polynomial.degreeLT 𝕂 Z.natDegree × Polynomial.degreeLT 𝕂 Y.natDegree

noncomputable def resChar (Z Y : (Polynomial 𝕂)) (a : RP Z Y) : AddChar (RP Z Y) ℂ :=
  { toFun := fun x => (standard 𝕂)
      (res3 Z (a.1.val*x.1.val) + res3 Y (a.2.val*x.2.val))
    map_zero_eq_one' := by simp [res3_zero]
    map_add_eq_mul' := by
      intro x y
      simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, mul_add, res3_add,
        ← AddChar.map_add_eq_mul]
      congr 1
      abel }

omit [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem resChar_apply (hZ : Z.Monic) (hY : Y.Monic) (a : RP Z Y) (f g : (Polynomial 𝕂)) :
    resChar Z Y a (residue3 hZ f, residue3 hY g) =
      (standard 𝕂) (res3 Z (a.1.val*f) + res3 Y (a.2.val*g)) := by
  have hc {Q : (Polynomial 𝕂)} (hQ : Q.Monic) (u v : (Polynomial 𝕂)) :
      res3 Q (u * (residue3 hQ v).val) = res3 Q (u*v) := by
    apply res3_congr hQ
    rw [← mul_sub]
    exact (dvd_modByMonic_sub v Q).mul_left u
  exact congrArg (standard 𝕂) (congrArg₂ (·+·) (hc hZ _ _) (hc hY _ _))

omit [CharP 𝕂 3] in
theorem resChar_inj (hZ : Z.Monic) (hY : Y.Monic) :
    Function.Injective (resChar Z Y) := by
  intro a b he
  apply Prod.ext
  · apply res3_ext hZ
    intro t
    apply std_ext
    intro c
    simpa [resChar,res3_zero,mul_smul_comm,res3_smul] using DFunLike.congr_fun he (c • t,0)
  · apply res3_ext hY
    intro t
    apply std_ext
    intro c
    simpa [resChar,res3_zero,mul_smul_comm,res3_smul] using DFunLike.congr_fun he (0,c • t)

theorem resChar_bijective (hZ : Z.Monic) (hY : Y.Monic) :
    Function.Bijective (resChar Z Y) := by
  let _ := boxFintype (𝕂 := 𝕂) Z.natDegree
  let _ := boxFintype (𝕂 := 𝕂) Y.natDegree
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨resChar_inj hZ hY,
    (AddChar.card_eq (α := RP Z Y)).symm⟩

omit [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem resChar_zero (Z Y : (Polynomial 𝕂)) : resChar Z Y 0 = 0 := by
  ext x
  simp [resChar, res3_zero]

end Chowla02

namespace Chowla02
open Polynomial

omit [Fintype 𝕂] [CharP 𝕂 3] in
theorem res3_W_zero {Q : (Polynomial 𝕂)} (hQ : Q.Monic) (F : (Polynomial 𝕂)) :
    res3 (Q^2) (W Q F) = 0 := by
  let u := F %ₘ Q
  have hcong : res3 (Q^2) (W Q u) = res3 (Q^2) (W Q F) := by
    apply res3_congr (hQ.pow 2)
    obtain ⟨t, ht⟩ : Q ∣ u - F := dvd_modByMonic_sub F Q
    refine ⟨derivative t, ?_⟩
    rw [← Wlinear_apply, ← Wlinear_apply, ← map_sub, ht, Wlinear_apply]
    simp only [W, hasseDeriv_one, derivative_mul]
    ring
  rw [← hcong]
  by_cases hu : u = 0
  · simp only [hu, W, map_zero, mul_zero, sub_zero, res3_zero]
  have hd : u.natDegree < Q.natDegree := by
    apply (natDegree_lt_iff_degree_lt hu).mpr
    rw [← degree_eq_natDegree hQ.ne_zero]
    exact degree_modByMonic_lt F hQ
  apply coeff_eq_zero_of_natDegree_lt
  apply natDegree_modByMonic_le_left.trans_lt
  rw [natDegree_pow]
  have hw := W_natDegree_le Q u
  omega

omit [Fintype 𝕂] in
theorem res3_adjoint {Q : (Polynomial 𝕂)} (hQ : Q.Monic) (p A x : (Polynomial 𝕂)) :
    res3 Q (A * W p x) + res3 (Q^2) (W (Q*p) A * x) = 0 := by
  have h3 : (3 : (Polynomial 𝕂)) = 0 := by
    simpa only [Nat.cast_ofNat] using CharP.cast_eq_zero (Polynomial 𝕂) 3
  have he : Q * (A * W p x) + W (Q*p) A * x = W Q (A*p*x) := by
    calc
      _ = W Q (A*p*x) - 3 * (Q*A*derivative p*x) := by
        simp only [W, hasseDeriv_one, derivative_mul]
        ring
      _ = _ := by rw [h3, zero_mul, sub_zero]
  rw [← res3_scale hQ hQ, ← sq, ← res3_add, he, res3_W_zero hQ]

theorem res3_adjoint_reduce {Q : (Polynomial 𝕂)} (hQ : Q.Monic) (p A q v : (Polynomial 𝕂)) :
    res3 Q (A * W p (q^3*v)) +
      res3 (Q^2) (((q^3 * W (Q*p) A) %ₘ (Q^2))*v) = 0 := by
  have he : res3 (Q^2) (((q^3 * W (Q*p) A) %ₘ (Q^2))*v) =
      res3 (Q^2) (W (Q*p) A * (q^3*v)) := by
    apply res3_congr (hQ.pow 2)
    rw [← mul_assoc (W (Q*p) A), mul_comm (W (Q*p) A) (q^3), ← sub_mul]
    exact dvd_mul_of_dvd_left (dvd_modByMonic_sub _ _) _
  rw [he, res3_adjoint hQ]

end Chowla02

namespace Chowla02

open Polynomial

omit [Fintype 𝕂] [DecidableEq 𝕂] in
theorem res_hasse_cube (q F : (Polynomial 𝕂)) :
    hasseDeriv 2 (q ^ 3 * F) = q ^ 3 * hasseDeriv 2 F := by
  have htwo : (2 : (Polynomial 𝕂)) = -1 := by
    simpa only [map_ofNat, map_neg, map_one] using
      congrArg (C : 𝕂 →+* (Polynomial 𝕂)) (two_eq 𝕂)
  have hd (f : (Polynomial 𝕂)) : derivative (derivative f) = -hasseDeriv 2 f := by
    rw [← hasseDeriv_one, ← LinearMap.comp_apply, hasseDeriv_comp, LinearMap.smul_apply,
      show Nat.choose (1 + 1) 1 = 2 by decide, nsmul_eq_mul, Nat.cast_ofNat, htwo, neg_one_mul]
  apply neg_injective
  rw [← hd, ← mul_neg, ← hd]
  simp only [derivative_mul, jet_derivative_cube, zero_mul, zero_add]

omit [Fintype 𝕂] [DecidableEq 𝕂] in
theorem res_W_kernel (P A : (Polynomial 𝕂)) : hasseDeriv 2 (P * W P A) = 0 := by
  have h : P * W P A = derivative (P ^ 2 * A) := by
    rw [W, hasseDeriv_one, derivative_mul, derivative_sq,
      two_eq 𝕂, map_neg, map_one]
    ring
  rw [h, ← hasseDeriv_one, ← LinearMap.comp_apply, hasseDeriv_comp, LinearMap.smul_apply,
    show Nat.choose (2 + 1) 2 = 3 by decide, nsmul_eq_mul, CharP.cast_eq_zero (Polynomial 𝕂) 3, zero_mul]

omit [Fintype 𝕂] [DecidableEq 𝕂] in
theorem reduced_kernel_dvd {Q p B : (Polynomial 𝕂)} (q A : (Polynomial 𝕂))
    (hB : Q ^ 2 ∣ B - q ^ 3 * W (Q * p) A) :
    Q ^ 3 ∣ hasseDeriv 2 (Q * p * B) := by
  obtain ⟨T, hT⟩ := hB
  have h : Q * p * B = q ^ 3 * (Q * p * W (Q * p) A) + Q ^ 3 * (p * T) := by
    rw [sub_eq_iff_eq_add.mp hT]
    ring
  rw [h, map_add, res_hasse_cube, res_hasse_cube, res_W_kernel, mul_zero, zero_add]
  exact dvd_mul_right _ _

omit [Fintype 𝕂] in
theorem reduced_kernel {Q : (Polynomial 𝕂)} (hQ : Q.Monic) (p q A : (Polynomial 𝕂))
    (hd : p.natDegree + ((q ^ 3 * W (Q * p) A) %ₘ (Q ^ 2)).natDegree < 2 * Q.natDegree) :
    hasseDeriv 2 (Q * p * ((q ^ 3 * W (Q * p) A) %ₘ (Q ^ 2))) = 0 := by
  let B := (q ^ 3 * W (Q * p) A) %ₘ (Q ^ 2)
  change p.natDegree + B.natDegree < 2 * Q.natDegree at hd
  change hasseDeriv 2 (Q * p * B) = 0
  by_contra hn
  have hdvd : Q ^ 3 ∣ hasseDeriv 2 (Q * p * B) :=
    reduced_kernel_dvd q A (dvd_modByMonic_sub _ _)
  have hlow := (hQ.pow 3).natDegree_le_of_dvd hn hdvd
  rw [hQ.natDegree_pow] at hlow
  have h₁ : (Q * p).natDegree ≤ Q.natDegree + p.natDegree := natDegree_mul_le
  have h₂ : (Q * p * B).natDegree ≤ (Q * p).natDegree + B.natDegree := natDegree_mul_le
  have h₃ := natDegree_hasseDeriv_le (Q * p * B) 2
  omega

theorem reduced_kernel_pair {Z Y : (Polynomial 𝕂)} (hQ : (Z * Y).Monic) (p q A : (Polynomial 𝕂))
    (hd : p.natDegree + ((q ^ 3 * W (Z * Y * p) A) %ₘ ((Z * Y) ^ 2)).natDegree <
      2 * (Z * Y).natDegree) :
    let V := p * Y * ((q ^ 3 * W (Z * Y * p) A) %ₘ ((Z * Y) ^ 2))
    hasseDeriv 2 (Z * V) = 0 ∧ Y ∣ V := by
  let B := (q ^ 3 * W (Z * Y * p) A) %ₘ ((Z * Y) ^ 2)
  change hasseDeriv 2 (Z * (p * Y * B)) = 0 ∧ Y ∣ p * Y * B
  constructor
  · rw [show Z * (p * Y * B) = Z * Y * p * B by ring]
    exact reduced_kernel hQ p q A hd
  · exact ⟨p * B, by ring⟩

end Chowla02

namespace Chowla02
open Polynomial

noncomputable def resSlopeV (Z Y M L C₁ C₂ p q : (Polynomial 𝕂)) : (Polynomial 𝕂) :=
  let Q := Z * Y
  let A := (Y*M^2*C₁ + Z*L^2*C₂) %ₘ Q
  let B := (q^3 * W (Q*p) A) %ₘ (Q^2)
  p*Y*B

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
private theorem resSlope_quot_zero (Y f : (Polynomial 𝕂)) :
    Ideal.Quotient.mk (Ideal.span ({Y} : Set (Polynomial 𝕂))) f = 0 ↔ Y ∣ f :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem resSlope_dvd (Z Y M L C₁ C₂ p q : (Polynomial 𝕂)) :
    Y ∣ resSlopeV Z Y M L C₁ C₂ p q ∧
    Y ∣ derivative (resSlopeV Z Y M L C₁ C₂ p q) +
      q^3*(p*derivative Y)^2*Z^2*L^2*C₂ := by
  let π := Ideal.Quotient.mk (Ideal.span ({Y} : Set (Polynomial 𝕂)))
  have hy : π Y = 0 := (resSlope_quot_zero Y Y).mpr dvd_rfl
  let Q := Z*Y
  let A := (Y*M^2*C₁ + Z*L^2*C₂) %ₘ Q
  let B := (q^3 * W (Q*p) A) %ₘ (Q^2)
  have hA : π A = π Z * π L ^ 2 * π C₂ := by
    simp only [A, modByMonic_eq_sub_mul_div, Q, map_add, map_sub, map_mul, map_pow, hy,
      zero_mul, mul_zero, zero_add, sub_zero]
  have hB : π B = -(π q ^ 3 * π Z ^ 2 * π L ^ 2 * π C₂ * π p * π (derivative Y)) := by
    change π ((q^3 * W (Q*p) A) %ₘ (Q^2)) = _
    rw [modByMonic_eq_sub_mul_div, W, hasseDeriv_one, derivative_mul (f := Q) (g := p)]
    simp only [Q, derivative_mul (f := Z) (g := Y), map_add, map_sub, map_mul, map_pow, hy, hA]
    ring
  change Y ∣ p*Y*B ∧ Y ∣ derivative (p*Y*B) + _
  refine ⟨dvd_mul_of_dvd_left (dvd_mul_left Y p) B, (resSlope_quot_zero Y _).mp ?_⟩
  change π (derivative (p*Y*B) + _) = 0
  rw [derivative_mul, derivative_mul (f := p) (g := Y)]
  simp only [map_add, map_mul, map_pow, hy, hB]
  ring

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem resSlope_pair (Z Y M L C₁ C₂ p q J F₁ F₂ : (Polynomial 𝕂))
    (hJ : Y ∣ J*M^2 - 1) :
    Y ∣ (q^3*(p*derivative Y)^2*Z^2*L^2*M^2) * (C₂*(F₂-L^2*(J*F₁))) +
      derivative (resSlopeV Z Y M L C₁ C₂ p q) * (M^2*F₂-L^2*F₁) := by
  let D := q^3*(p*derivative Y)^2*Z^2*L^2
  let V := resSlopeV Z Y M L C₁ C₂ p q
  have hV : Y ∣ derivative V + D*C₂ := (resSlope_dvd Z Y M L C₁ C₂ p q).2
  have ht := dvd_sub (dvd_mul_of_dvd_left hV (M^2*F₂-L^2*F₁))
    (dvd_mul_of_dvd_left hJ (D*C₂*L^2*F₁))
  change Y ∣ (D*M^2) * (C₂*(F₂-L^2*(J*F₁))) + derivative V * (M^2*F₂-L^2*F₁)
  convert ht using 1
  ring

end Chowla02

namespace Chowla02
open Polynomial

variable {Z Y : (Polynomial 𝕂)}

omit [Fintype 𝕂] [CharP 𝕂 3] in
theorem resOffset (hZ : Z.Monic) (hY : Y.Monic) (M L C₁ C₂ J F₁ F₂ : (Polynomial 𝕂))
    (hJ : Z*Y ∣ J*M^2 - 1) :
    res3 Z (C₁*F₁) + res3 Y (C₂*F₂) =
      res3 (Z*Y) (((Y*M^2*C₁ + Z*L^2*C₂) %ₘ (Z*Y)) * (J*F₁)) +
      res3 Y (C₂*(F₂ - L^2*(J*F₁))) := by
  let T := Y*M^2*C₁ + Z*L^2*C₂
  have he : res3 (Z*Y) ((T %ₘ (Z*Y)) * (J*F₁)) =
      res3 Z (C₁*F₁) + res3 Y (C₂*(L^2*(J*F₁))) := by
    rw [← res3_split hZ hY]
    apply res3_congr (hZ.mul hY)
    have ht := dvd_add (dvd_mul_of_dvd_left (dvd_modByMonic_sub T (Z*Y)) (J*F₁))
      (dvd_mul_of_dvd_left hJ (Y*C₁*F₁))
    convert ht using 1
    unfold T
    ring
  rw [he, mul_sub C₂, res3_sub]
  ring

theorem resOffset_slope (hZ : Z.Monic) (hY : Y.Monic) (M L C₁ C₂ p q J I F₁ F₂ : (Polynomial 𝕂))
    (hJ : Z*Y ∣ J*M^2 - 1)
    (hI : Y ∣ I*(q^3*(p*derivative Y)^2*Z^2*L^2*M^2) - 1) :
    res3 Z (C₁*F₁) + res3 Y (C₂*F₂) =
      res3 (Z*Y) (((Y*M^2*C₁ + Z*L^2*C₂) %ₘ (Z*Y)) * (J*F₁)) -
      res3 Y (I*derivative (resSlopeV Z Y M L C₁ C₂ p q)*(M^2*F₂-L^2*F₁)) := by
  let D := q^3*(p*derivative Y)^2*Z^2*L^2*M^2
  let E := C₂*(F₂ - L^2*(J*F₁))
  let H := M^2*F₂-L^2*F₁
  let V := resSlopeV Z Y M L C₁ C₂ p q
  have hs : Y ∣ D*E + derivative V*H :=
    resSlope_pair Z Y M L C₁ C₂ p q J F₁ F₂ ((dvd_mul_left Y Z).trans hJ)
  have hi : Y ∣ I*D - 1 := hI
  have he : res3 Y E = res3 Y (0 - I*derivative V*H) := by
    apply res3_congr hY
    have ht := dvd_sub (dvd_mul_of_dvd_right hs I) (dvd_mul_of_dvd_left hi E)
    convert ht using 1
    ring
  rw [resOffset hZ hY M L C₁ C₂ J F₁ F₂ hJ, he, res3_sub, res3_zero]
  ring

end Chowla02

namespace Chowla02

open Polynomial

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem resSlope_numerator_dvd (Q p q U : (Polynomial 𝕂)) :
    Q ∣ p * ((q ^ 3 * W (Q * p) (U %ₘ Q)) %ₘ (Q ^ 2)) +
      q ^ 3 * derivative Q * p ^ 2 * U := by
  let π := Ideal.Quotient.mk (Ideal.span ({Q} : Set (Polynomial 𝕂)))
  have hz (f : (Polynomial 𝕂)) : π f = 0 ↔ Q ∣ f :=
    Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  have hQ : π Q = 0 := (hz Q).mpr dvd_rfl
  apply (hz _).mp
  rw [modByMonic_eq_sub_mul_div, W, hasseDeriv_one, derivative_mul (f := Q) (g := p)]
  simp only [modByMonic_eq_sub_mul_div, map_mul, map_add, map_sub, map_pow, hQ]
  ring

variable {Z Y M L p q : (Polynomial 𝕂)}

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem resSlopeV_pair_dvd (hY : Y ≠ 0)
    (hQ : IsCoprime (Z * Y) (derivative (Z * Y)))
    (hz : IsCoprime Z (Y * M)) (hy : IsCoprime Y (Z * L))
    (hu : IsCoprime (Z * Y) (p * q)) {a b c d : (Polynomial 𝕂)}
    (h : resSlopeV Z Y M L a b p q = resSlopeV Z Y M L c d p q) :
    Z ∣ a - c ∧ Y ∣ b - d := by
  let Q := Z * Y
  let U := Y * M ^ 2 * a + Z * L ^ 2 * b
  let U' := Y * M ^ 2 * c + Z * L ^ 2 * d
  let B (u : (Polynomial 𝕂)) := (q ^ 3 * W (Q * p) (u %ₘ Q)) %ₘ (Q ^ 2)
  change p * Y * B U = p * Y * B U' at h
  rw [mul_comm p Y, mul_assoc Y p, mul_assoc Y p] at h
  have hb := mul_left_cancel₀ hY h
  have ht := dvd_sub (resSlope_numerator_dvd Q p q U) (resSlope_numerator_dvd Q p q U')
  change Q ∣ p * B U + q ^ 3 * derivative Q * p ^ 2 * U -
    (p * B U' + q ^ 3 * derivative Q * p ^ 2 * U') at ht
  rw [hb, add_sub_add_left_eq_sub, ← mul_sub] at ht
  have hc : IsCoprime Q (q ^ 3 * derivative Q * p ^ 2) :=
    (hu.of_mul_right_right.pow_right.mul_right hQ).mul_right hu.of_mul_right_left.pow_right
  have hr := hc.dvd_of_dvd_mul_left ht
  rw [show U - U' = Y * M ^ 2 * (a - c) + Z * L ^ 2 * (b - d) by unfold U U'; ring] at hr
  have hcZ : IsCoprime Z (Y * M ^ 2) :=
    hz.of_mul_right_left.mul_right hz.of_mul_right_right.pow_right
  have hcY : IsCoprime Y (Z * L ^ 2) :=
    hy.of_mul_right_left.mul_right hy.of_mul_right_right.pow_right
  constructor
  · apply hcZ.dvd_of_dvd_mul_left
    have hd : Z ∣ Z * L ^ 2 * (b - d) := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    exact (dvd_add_left hd).mp ((dvd_mul_right Z Y).trans hr)
  · apply hcY.dvd_of_dvd_mul_left
    have hd : Y ∣ Y * M ^ 2 * (a - c) := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    exact (dvd_add_right hd).mp ((dvd_mul_left Y Z).trans hr)

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
private theorem resSlope_coord_eq {P : (Polynomial 𝕂)} (hP : P.Monic)
    {a b : Polynomial.degreeLT 𝕂 P.natDegree} (h : P ∣ a.val - b.val) : a = b := by
  have he := (modByMonic_eq_zero_iff_dvd hP).mpr h
  have hd : (a.val - b.val).degree < P.degree := by
    rw [degree_eq_natDegree hP.ne_zero]
    exact mem_degreeLT.mp (a - b).property
  rw [(modByMonic_eq_self_iff hP).mpr hd] at he
  exact Subtype.ext (sub_eq_zero.mp he)

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem resSlopeV_injective (hZ : Z.Monic) (hY : Y.Monic)
    (hQ : IsCoprime (Z * Y) (derivative (Z * Y)))
    (hz : IsCoprime Z (Y * M)) (hy : IsCoprime Y (Z * L))
    (hu : IsCoprime (Z * Y) (p * q)) :
    Function.Injective (fun a : Polynomial.degreeLT 𝕂 Z.natDegree × Polynomial.degreeLT 𝕂 Y.natDegree =>
      resSlopeV Z Y M L a.1.val a.2.val p q) := by
  intro a b h
  obtain ⟨h₁, h₂⟩ := resSlopeV_pair_dvd hY.ne_zero hQ hz hy hu h
  exact Prod.ext (resSlope_coord_eq hZ h₁) (resSlope_coord_eq hY h₂)

end Chowla02

namespace Chowla02

open Polynomial

variable {Z Y M L p q : (Polynomial 𝕂)}

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
private theorem resUnits_inverse {P D : (Polynomial 𝕂)} (hc : IsCoprime P D) :
    ∃ J : (Polynomial 𝕂), P ∣ J * D - 1 := by
  obtain ⟨u, v, h⟩ := hc
  refine ⟨v, -u, ?_⟩
  rw [← h]
  ring

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem resUnits_uniform (hQ : IsCoprime (Z * Y) (derivative (Z * Y)))
    (hM : IsCoprime (Z * Y) M) (hL : IsCoprime Y L)
    (hu : IsCoprime (Z * Y) (p * q)) :
    ∃ J I K : (Polynomial 𝕂), Z * Y ∣ J * M ^ 2 - 1 ∧
      Y ∣ I * (q ^ 3 * (p * derivative Y) ^ 2 * Z ^ 2 * L ^ 2 * M ^ 2) - 1 ∧
      (Z * Y) ^ 2 ∣ M * q ^ 3 * K - 1 ∧
      IsCoprime Z (Y * M) ∧ IsCoprime Y (Z * L) := by
  have hd : IsCoprime Y (Z * derivative Y) := by
    rw [derivative_mul] at hQ
    exact hQ.of_mul_left_right.of_mul_add_right_right
  have hYZ := hd.of_mul_right_left
  have hp : IsCoprime Y (p * derivative Y) :=
    hu.of_mul_left_right.of_mul_right_left.mul_right hd.of_mul_right_right
  have hD : IsCoprime Y (q ^ 3 * (p * derivative Y) ^ 2 * Z ^ 2 * L ^ 2 * M ^ 2) := by
    refine IsCoprime.mul_right ?_ hM.of_mul_left_right.pow_right
    refine IsCoprime.mul_right ?_ hL.pow_right
    refine IsCoprime.mul_right ?_ hYZ.pow_right
    exact hu.of_mul_left_right.of_mul_right_right.pow_right.mul_right hp.pow_right
  have hK' : IsCoprime ((Z * Y) ^ 2) (M * q ^ 3) :=
    (hM.mul_right hu.of_mul_right_right.pow_right).pow_left
  obtain ⟨J, hJ⟩ := resUnits_inverse (show IsCoprime (Z * Y) (M ^ 2) from hM.pow_right)
  obtain ⟨I, hI⟩ := resUnits_inverse hD
  obtain ⟨K, hK⟩ := resUnits_inverse hK'
  rw [mul_comm K] at hK
  exact ⟨J, I, K, hJ, hI, hK, hYZ.symm.mul_right hM.of_mul_left_left, hYZ.mul_right hL⟩

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem resUnits (hQ : IsCoprime (Z * Y) (derivative (Z * Y)))
    (hM : IsCoprime (Z * Y) M) (hL : IsCoprime Y L)
    (hu : IsCoprime (Z * Y) (p * q)) (f a : (Polynomial 𝕂)) :
    ∃ J I U : (Polynomial 𝕂), Z * Y ∣ J * M ^ 2 - 1 ∧
      Y ∣ I * (q ^ 3 * (p * derivative Y) ^ 2 * Z ^ 2 * L ^ 2 * M ^ 2) - 1 ∧
      (Z * Y) ^ 2 ∣ M * q ^ 3 * U - (M * f + a) ∧
      IsCoprime Z (Y * M) ∧ IsCoprime Y (Z * L) := by
  obtain ⟨J, I, K, hJ, hI, hK, hz, hy⟩ := resUnits_uniform hQ hM hL hu
  refine ⟨J, I, K * (M * f + a), hJ, hI, ?_, hz, hy⟩
  have h := dvd_mul_of_dvd_left hK (M * f + a)
  rwa [sub_mul, one_mul, mul_assoc (M * q ^ 3)] at h

end Chowla02

namespace Chowla02

open Polynomial

variable {r m k N n d e j : ℕ} {q : (Polynomial 𝕂)}

def resLength (r m k : ℕ) : ℕ := 3*m + (r-18*k-3)

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem resLength_dual (hr : 100 ≤ r) (hk : k = r / 1000) (hq : q.natDegree ≤ 6*k) :
    resLength r m k + 2*q.natDegree ≤ dualLength r m k := by
  unfold resLength dualLength
  omega

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem resLength_box (hr : 100 ≤ r) (hk : k = r / 1000) (hrN : r ≤ n-d-e)
    (hq : q.natDegree ≤ 6*k) :
    resLength r (Window.m n d e r) k + 3*q.natDegree ≤ n-d-e := by
  unfold resLength Window.m
  omega

theorem le_resLength (hrN : r + 18*k + 1 ≤ n-d-e) :
    r ≤ resLength r (Window.m n d e r) k := by
  unfold resLength Window.m
  omega

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem resLength_window (H : Window n d e r) (hr : 100 ≤ r) (hk : k = r / 1000)
    (hq : q.natDegree ≤ 6*k) :
    resLength r (Window.m n d e r) k + 2*q.natDegree ≤ dualLength r (Window.m n d e r) k ∧
    resLength r (Window.m n d e r) k + 3*q.natDegree ≤ n-d-e ∧
    r ≤ resLength r (Window.m n d e r) k := by
  have hb := H.budget
  exact ⟨resLength_dual hr hk hq, resLength_box hr hk (by omega) hq, le_resLength (by omega)⟩

omit [Fintype 𝕂] [CharP 𝕂 3] in
theorem resLength_cube (χ : AddChar (Polynomial.degreeLT 𝕂 N) ℂ)
    (hj : j + 2*q.natDegree ≤ dualLength r m k)
    (hχ : ∀ x : Polynomial.degreeLT 𝕂 N, (∃ v : (Polynomial 𝕂), v.degree < dualLength r m k ∧ x.val = q*v) → χ x = 1) :
    ∀ x : Polynomial.degreeLT 𝕂 N, (∃ v : (Polynomial 𝕂), v.degree < ↑j ∧ x.val = q^3*v) → χ x = 1 := by
  rintro x ⟨v, hv, hx⟩
  apply hχ x
  refine ⟨q^2*v, ?_, by rw [hx]; ring⟩
  by_cases hv₀ : v = 0
  · simp [hv₀]
  have hv' := (natDegree_lt_iff_degree_lt hv₀).mpr hv
  apply degree_le_natDegree.trans_lt
  apply WithBot.coe_lt_coe.mpr
  change (q^2*v).natDegree < dualLength r m k
  apply natDegree_mul_le.trans_lt
  have hp : (q^2).natDegree ≤ 2*q.natDegree := natDegree_pow_le
  omega

omit [Fintype 𝕂] [CharP 𝕂 3] in
theorem resLength_annihilator (hr : 100 ≤ r) (hk : k = r / 1000)
    (hq : q.natDegree ≤ 6*k) (χ : AddChar (Polynomial.degreeLT 𝕂 N) ℂ)
    (hχ : ∀ x : Polynomial.degreeLT 𝕂 N, (∃ v : (Polynomial 𝕂), v.degree < dualLength r m k ∧ x.val = q*v) → χ x = 1) :
    ∀ x : Polynomial.degreeLT 𝕂 N, (∃ v : (Polynomial 𝕂), v.degree < resLength r m k ∧ x.val = q^3*v) → χ x = 1 :=
  resLength_cube χ (resLength_dual hr hk hq) hχ

end Chowla02

namespace Chowla02

open Polynomial

variable {N j : ℕ} {q P Q : (Polynomial 𝕂)}

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem resSmall_irreducible (hq : q ≠ 0) (hp : Irreducible P)
    (hd : q.natDegree < P.natDegree) : IsCoprime P q := by
  apply hp.coprime_iff_not_dvd.mpr
  exact fun h => hd.not_ge (Polynomial.natDegree_le_of_dvd h hq)

end Chowla02

namespace Chowla02
open Polynomial

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem W_congr_sq {Q x y : (Polynomial 𝕂)} (P : (Polynomial 𝕂)) (h : Q^2 ∣ x - y) :
    Q ∣ W P x - W P y := by
  obtain ⟨t, ht⟩ := h
  rw [← Wlinear_apply, ← Wlinear_apply, ← map_sub, ht, Wlinear_apply, sq]
  refine ⟨P * (derivative Q * t + derivative Q * t + Q * derivative t) -
    derivative P * Q * t, ?_⟩
  simp only [W, hasseDeriv_one, derivative_mul]
  ring

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem W_mul_both (M p x : (Polynomial 𝕂)) : W (M*p) (M*x) = M^2 * W p x := by
  simp only [W, hasseDeriv_one, derivative_mul]
  ring

theorem res3_first {Q : (Polynomial 𝕂)} (hQ : Q.Monic) (p q M a f A J U : (Polynomial 𝕂))
    (hJ : Q ∣ J*M^2 - 1) (hU : Q^2 ∣ M*q^3*U - (M*f+a)) :
    res3 Q (A*(J*W (M*p) (M*f+a))) +
      res3 (Q^2) (((q^3 * W (Q*p) A) %ₘ (Q^2))*U) = 0 := by
  have hu := W_congr_sq (M*p) hU
  rw [mul_assoc M (q^3) U, W_mul_both] at hu
  have he : res3 Q (A * W p (q^3*U)) = res3 Q (A * (J * W (M*p) (M*f+a))) := by
    apply res3_congr hQ
    rw [← mul_sub]
    apply dvd_mul_of_dvd_right
    rw [show W p (q^3*U) - J * W (M*p) (M*f+a) =
      J * (M^2 * W p (q^3*U) - W (M*p) (M*f+a)) - (J*M^2-1) * W p (q^3*U) by ring]
    exact dvd_sub (dvd_mul_of_dvd_right hu J) (dvd_mul_of_dvd_left hJ _)
  rw [← he, res3_adjoint_reduce hQ]

end Chowla02

namespace Chowla02
open Polynomial
open scoped Classical

variable {Z Y : (Polynomial 𝕂)} {N j : ℕ}

noncomputable def resA (Z Y M L : (Polynomial 𝕂)) (c : RP Z Y) : (Polynomial 𝕂) :=
  (Y*M^2*c.1.val + Z*L^2*c.2.val) %ₘ (Z*Y)

noncomputable def resB (Z Y M L p q : (Polynomial 𝕂)) (c : RP Z Y) : (Polynomial 𝕂) :=
  (q^3 * W (Z*Y*p) (resA Z Y M L c)) %ₘ ((Z*Y)^2)

noncomputable def resV (Z Y M L p q : (Polynomial 𝕂)) (c : RP Z Y) : (Polynomial 𝕂) :=
  resSlopeV Z Y M L c.1.val c.2.val p q

def resCompatible (hZ : Z.Monic) (hY : Y.Monic) (p M L : (Polynomial 𝕂))
    (χ : AddChar (Polynomial.degreeLT 𝕂 N) ℂ) (c : RP Z Y) : Prop :=
  χ + (resChar Z Y c).compAddMonoidHom (witnessMap N hZ hY p M L).toAddMonoidHom = 0

theorem resChar_witness (hZ : Z.Monic) (hY : Y.Monic) (p M L : (Polynomial 𝕂))
    (c : RP Z Y) (x : Polynomial.degreeLT 𝕂 N) :
    resChar Z Y c (witnessMap N hZ hY p M L x) =
      (standard 𝕂) (res3 (Z*Y) (resA Z Y M L c * W p x.val)) := by
  rw [witnessMap_apply, resChar_apply hZ hY, ← res3_split hZ hY]
  congr 1
  symm
  apply res3_congr (hZ.mul hY)
  rw [show Y*(c.1.val*(M^2*W p x.val)) + Z*(c.2.val*(L^2*W p x.val)) =
      (Y*M^2*c.1.val + Z*L^2*c.2.val)*W p x.val by ring, ← sub_mul]
  exact dvd_mul_of_dvd_left (dvd_modByMonic_sub _ _) _

theorem resChar_trace (hZ : Z.Monic) (hY : Y.Monic) (p M L q : (Polynomial 𝕂))
    (χ : AddChar (Polynomial.degreeLT 𝕂 N) ℂ) (c : RP Z Y) (hc : resCompatible hZ hY p M L χ c)
    (v : (Polynomial 𝕂)) (hv : (q^3*v).degree < ↑N) :
    χ ⟨q^3*v, mem_degreeLT.mpr hv⟩ =
      (standard 𝕂) (res3 ((Z*Y)^2) (resB Z Y M L p q c * v)) := by
  let x : Polynomial.degreeLT 𝕂 N := ⟨q^3*v, mem_degreeLT.mpr hv⟩
  have he := DFunLike.congr_fun hc x
  rw [AddChar.add_apply, AddChar.compAddMonoidHom_apply, LinearMap.toAddMonoidHom_coe,
    AddChar.zero_apply, resChar_witness] at he
  have hr := res3_adjoint_reduce (hZ.mul hY) p (resA Z Y M L c) q v
  change res3 (Z*Y) (resA Z Y M L c * W p x.val) +
    res3 ((Z*Y)^2) (resB Z Y M L p q c * v) = 0 at hr
  change χ x = _
  rw [← mul_one (χ x), ← AddChar.map_zero_eq_one ((standard 𝕂) : AddChar 𝕂 ℂ), ← hr,
    AddChar.map_add_eq_mul, ← mul_assoc, he, one_mul]

theorem resB_short (hZ : Z.Monic) (hY : Y.Monic) (p M L q : (Polynomial 𝕂))
    (χ : AddChar (Polynomial.degreeLT 𝕂 N) ℂ) (c : RP Z Y) (hc : resCompatible hZ hY p M L χ c)
    (hj : j + 3*q.natDegree ≤ N)
    (hχ : ∀ x : Polynomial.degreeLT 𝕂 N, (∃ v : (Polynomial 𝕂), v.degree < ↑j ∧ x.val = q^3*v) → χ x = 1) :
    resB Z Y M L p q c = 0 ∨ (resB Z Y M L p q c).natDegree + j < 2*(Z*Y).natDegree := by
  have hQ := (hZ.mul hY).pow 2
  rw [← (hZ.mul hY).natDegree_pow]
  apply res3_short hQ (degree_modByMonic_lt _ hQ)
  intro v hv
  apply std_ext
  intro a
  have hv₁ := (degree_smul_le a v).trans_lt hv
  have hv' : (q^3*(a • v)).degree < ↑N := jet_mul_degree (by rw [natDegree_pow]; omega) hv₁
  have ht := resChar_trace hZ hY p M L q χ c hc (a • v) hv'
  rw [hχ _ ⟨a • v,hv₁,rfl⟩,mul_smul_comm,res3_smul] at ht
  rw [mul_zero,AddChar.map_zero_eq_one]
  exact ht.symm

end Chowla02

namespace Chowla02
open Polynomial
open scoped Classical

variable {Z Y M L p q : (Polynomial 𝕂)} {N j : ℕ}

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem resV_eq (Z Y M L p q : (Polynomial 𝕂)) (c : RP Z Y) :
    resV Z Y M L p q c = p*Y*resB Z Y M L p q c := rfl

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem resV_zero (Z Y M L p q : (Polynomial 𝕂)) : resV Z Y M L p q 0 = 0 := by
  simp [resV_eq, resB, resA, W, zero_modByMonic]

def resProfile (Z Y p : (Polynomial 𝕂)) (j : ℕ) (V : (Polynomial 𝕂)) : Prop :=
  V ≠ 0 ∧ p*Y ∣ V ∧ hasseDeriv 2 (Z*V) = 0 ∧
    V.natDegree + j < p.natDegree + Y.natDegree + 2*(Z*Y).natDegree

theorem resV_profile (hZ : Z.Monic) (hY : Y.Monic)
    (hQ : IsCoprime (Z*Y) (derivative (Z*Y)))
    (hz : IsCoprime Z (Y*M)) (hy : IsCoprime Y (Z*L))
    (hu : IsCoprime (Z*Y) (p*q))
    (χ : AddChar (Polynomial.degreeLT 𝕂 N) ℂ) (c : RP Z Y) (hc : resCompatible hZ hY p M L χ c)
    (hc₀ : c ≠ 0) (hp : p.natDegree ≤ j) (hj : j + 3*q.natDegree ≤ N)
    (hχ : ∀ x : Polynomial.degreeLT 𝕂 N, (∃ v : (Polynomial 𝕂), v.degree < ↑j ∧ x.val = q^3*v) → χ x = 1) :
    resProfile Z Y p j (resV Z Y M L p q c) := by
  have hv : resV Z Y M L p q c ≠ 0 := by
    intro he
    exact hc₀ (resSlopeV_injective hZ hY hQ hz hy hu (he.trans (resV_zero Z Y M L p q).symm))
  have hb : resB Z Y M L p q c ≠ 0 := by
    intro he
    exact hv (by rw [resV_eq, he, mul_zero])
  have hs := (resB_short hZ hY p M L q χ c hc hj hχ).resolve_left hb
  refine ⟨hv, dvd_mul_right _ _, ?_, ?_⟩
  · have hd : p.natDegree + (resB Z Y M L p q c).natDegree < 2*(Z*Y).natDegree := by omega
    exact (reduced_kernel_pair (hZ.mul hY) p q (resA Z Y M L c) hd).1
  · rw [resV_eq]
    have h₁ : (p*Y*resB Z Y M L p q c).natDegree ≤
        (p*Y).natDegree + (resB Z Y M L p q c).natDegree := natDegree_mul_le
    have h₂ : (p*Y).natDegree ≤ p.natDegree + Y.natDegree := natDegree_mul_le
    omega

end Chowla02

namespace Chowla02
open Polynomial

variable {Z Y : (Polynomial 𝕂)}

noncomputable def resPhase (Z Y M L a b p I U B : (Polynomial 𝕂)) : ℂ :=
  (standard 𝕂) (-res3 ((Z*Y)^2) (B*U) -
    res3 Y (I*derivative (p*Y*B)*W (M*L*p) (M*b-L*a)))

theorem resChar_target (N : ℕ) (hZ : Z.Monic) (hY : Y.Monic)
    (M L a b p q J I U : (Polynomial 𝕂)) (c : RP Z Y)
    (hJ : Z*Y ∣ J*M^2 - 1)
    (hI : Y ∣ I*(q^3*(p*derivative Y)^2*Z^2*L^2*M^2) - 1)
    (hU : (Z*Y)^2 ∣ M*q^3*U - (M*X^N+a)) :
    resChar Z Y c (pairTarget N hZ hY p M L a b) =
      resPhase Z Y M L a b p I U (resB Z Y M L p q c) := by
  have he := res3_first (hZ.mul hY) p q M a (X^N) (resA Z Y M L c) J U hJ hU
  unfold resA at he
  rw [pairTarget, resChar_apply, resOffset_slope hZ hY M L _ _ p q J I _ _ hJ hI,
    eq_neg_of_add_eq_zero_left he, W_pair_det,
    show M*(L*X^N+b)-L*(M*X^N+a) = M*b-L*a by ring]
  rfl

end Chowla02

namespace Chowla02
open Polynomial

omit [Fintype 𝕂] [CharP 𝕂 3] in
theorem res3_reciprocity {Q H : (Polynomial 𝕂)} (hQ : Q.Monic) (hH : H.Monic)
    (B U F K : (Polynomial 𝕂)) (hU : Q ∣ H*U-F) (hK : H ∣ Q*K-F) (hc : IsCoprime Q H) :
    res3 Q (B*U) = res3 (Q*H) (B*F) - res3 H (B*K) := by
  apply eq_sub_iff_add_eq.mpr
  rw [← res3_split hQ hH]
  apply res3_congr (hQ.mul hH)
  rw [show H*(B*U) + Q*(B*K) - B*F = B*(H*U + Q*K - F) by ring]
  apply dvd_mul_of_dvd_right
  apply hc.mul_dvd
  · rw [show H*U + Q*K - F = (H*U-F) + Q*K by ring]
    exact dvd_add hU (dvd_mul_right Q K)
  · rw [show H*U + Q*K - F = H*U + (Q*K-F) by ring]
    exact dvd_add (dvd_mul_right H U) hK

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem res3_zero_of_degree {P G : (Polynomial 𝕂)} (hd : G.natDegree + 1 < P.natDegree) :
    res3 P G = 0 := by
  apply coeff_eq_zero_of_natDegree_lt
  apply natDegree_modByMonic_le_left.trans_lt
  omega

omit [Fintype 𝕂] [CharP 𝕂 3] in
theorem res3_extend {Q H R : (Polynomial 𝕂)} (hQ : Q.Monic) (hH : H.Monic) (hR : R.Monic)
    (B F : (Polynomial 𝕂)) : res3 (Q*H) (B*F) = res3 (Q*H*R) ((R*B)*F) := by
  rw [mul_assoc R B F, res3_scale (hQ.mul hH) hR]

end Chowla02

namespace Chowla02

open Polynomial Finset
open scoped Classical

variable {Z Y M L p q : (Polynomial 𝕂)} {N j : ℕ}

section Reindex

variable [Fintype (Polynomial.degreeLT 𝕂 Z.natDegree)] [Fintype (Polynomial.degreeLT 𝕂 Y.natDegree)]

noncomputable def resIndices (hZ : Z.Monic) (hY : Y.Monic) (p M L : (Polynomial 𝕂))
    (χ : AddChar (Polynomial.degreeLT 𝕂 N) ℂ) : Finset (RP Z Y) :=
  (univ.erase 0).filter (resCompatible hZ hY p M L χ)

omit [CharP 𝕂 3] in
theorem resIndices_mem (hZ : Z.Monic) (hY : Y.Monic) (p M L : (Polynomial 𝕂))
    (χ : AddChar (Polynomial.degreeLT 𝕂 N) ℂ) (c : RP Z Y) :
    c ∈ resIndices hZ hY p M L χ ↔ c ≠ 0 ∧ resCompatible hZ hY p M L χ c := by
  simp [resIndices]

theorem offZero_resIndices (hZ : Z.Monic) (hY : Y.Monic) (p M L : (Polynomial 𝕂))
    (χ : AddChar (Polynomial.degreeLT 𝕂 N) ℂ) (b : RP Z Y) :
    offZero (witnessMap N hZ hY p M L).toAddMonoidHom b χ =
      ∑ c ∈ resIndices hZ hY p M L χ, resChar Z Y c b := by
  have hn (c : RP Z Y) : resChar Z Y c ≠ 0 ↔ c ≠ 0 := by
    rw [← resChar_zero Z Y, (resChar_inj hZ hY).ne_iff]
  unfold offZero
  rw [← sum_filter]
  symm
  apply sum_bij (fun c _ => resChar Z Y c)
  · intro c hc
    obtain ⟨hz, he⟩ := (resIndices_mem hZ hY p M L χ c).mp hc
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨(hn c).mpr hz, mem_univ _⟩, he⟩
  · exact fun c _ d _ he => resChar_inj hZ hY he
  · intro η hη
    obtain ⟨c, rfl⟩ := (resChar_bijective hZ hY).surjective η
    obtain ⟨hz, he⟩ := mem_filter.mp hη
    exact ⟨c, (resIndices_mem hZ hY p M L χ c).mpr
      ⟨(hn c).mp (mem_erase.mp hz).1, he⟩, rfl⟩
  · exact fun _ _ => rfl

end Reindex

noncomputable def resSupport (hZ : Z.Monic) (hY : Y.Monic) (p M L q : (Polynomial 𝕂))
    (χ : AddChar (Polynomial.degreeLT 𝕂 N) ℂ) : Finset (Polynomial 𝕂) :=
  let _ := boxFintype (𝕂 := 𝕂) Z.natDegree
  let _ := boxFintype (𝕂 := 𝕂) Y.natDegree
  (resIndices hZ hY p M L χ).image (resB Z Y M L p q)

omit [CharP 𝕂 3] in
theorem resSupport_mem (hZ : Z.Monic) (hY : Y.Monic) (p M L q : (Polynomial 𝕂))
    (χ : AddChar (Polynomial.degreeLT 𝕂 N) ℂ) (B : (Polynomial 𝕂)) :
    B ∈ resSupport hZ hY p M L q χ ↔
    ∃ c : RP Z Y, (c ≠ 0 ∧ resCompatible hZ hY p M L χ c) ∧ resB Z Y M L p q c = B := by
  simp only [resSupport, mem_image, resIndices_mem]

theorem resB_injective (hZ : Z.Monic) (hY : Y.Monic)
    (hQ : IsCoprime (Z*Y) (derivative (Z*Y)))
    (hz : IsCoprime Z (Y*M)) (hy : IsCoprime Y (Z*L))
    (hu : IsCoprime (Z*Y) (p*q)) : Function.Injective (resB Z Y M L p q) := by
  intro c d he
  exact resSlopeV_injective hZ hY hQ hz hy hu (congrArg (fun t => p*Y*t) he)

theorem dualRemainder_res (hZ : Z.Monic) (hY : Y.Monic)
    (hQ : IsCoprime (Z*Y) (derivative (Z*Y)))
    (hz : IsCoprime Z (Y*M)) (hy : IsCoprime Y (Z*L))
    (hu : IsCoprime (Z*Y) (p*q))
    (a b J I U : (Polynomial 𝕂)) (χ : AddChar (Polynomial.degreeLT 𝕂 N) ℂ)
    (hJ : Z*Y ∣ J*M^2 - 1)
    (hI : Y ∣ I*(q^3*(p*derivative Y)^2*Z^2*L^2*M^2) - 1)
    (hU : (Z*Y)^2 ∣ M*q^3*U - (M*X^N+a)) :
    dualRemainder p M L a b (⟨Z,hZ⟩, ⟨Y,hY⟩) χ =
      ∑ B ∈ resSupport hZ hY p M L q χ, resPhase Z Y M L a b p I U B := by
  let _ := boxFintype (𝕂 := 𝕂) Z.natDegree
  let _ := boxFintype (𝕂 := 𝕂) Y.natDegree
  unfold dualRemainder resSupport
  rw [offZero_resIndices, sum_image (resB_injective hZ hY hQ hz hy hu).injOn]
  exact sum_congr rfl fun c _ => resChar_target N hZ hY M L a b p q J I U c hJ hI hU

end Chowla02

namespace Chowla02
open Polynomial

variable {Z Y : (Polynomial 𝕂)} {N : ℕ}

def resTest (Q q B : (Polynomial 𝕂)) (χ : AddChar (Polynomial.degreeLT 𝕂 N) ℂ) : Prop :=
  ∀ (x : Polynomial.degreeLT 𝕂 N) (u : (Polynomial 𝕂)), Q^2 ∣ q^3*u - x.val →
    χ x = (standard 𝕂) (res3 (Q^2) (B*u))

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem resTest_lift {Q q : (Polynomial 𝕂)} (hq : IsCoprime Q q) (x : (Polynomial 𝕂)) :
    ∃ u : (Polynomial 𝕂), Q^2 ∣ q^3*u - x := by
  have hh : IsCoprime (Q^2) (q^3) := hq.pow_left.pow_right
  obtain ⟨a,b,he⟩ := hh
  refine ⟨b*x, -a*x, ?_⟩
  calc
    _ = q^3 * (b*x) - 1*x := by rw [one_mul]
    _ = _ := by rw [← he]; ring

theorem resB_lift (hZ : Z.Monic) (hY : Y.Monic) (p M L q : (Polynomial 𝕂))
    (c : RP Z Y) {x u : (Polynomial 𝕂)} (hu : (Z*Y)^2 ∣ q^3*u - x) :
    res3 (Z*Y) (resA Z Y M L c * W p x) +
      res3 ((Z*Y)^2) (resB Z Y M L p q c * u) = 0 := by
  have he : res3 (Z*Y) (resA Z Y M L c * W p (q^3*u)) =
      res3 (Z*Y) (resA Z Y M L c * W p x) := by
    apply res3_congr (hZ.mul hY)
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right (W_congr_sq p hu) _
  rw [← he]
  exact res3_adjoint_reduce (hZ.mul hY) p (resA Z Y M L c) q u

theorem resCompatible_iff_resTest (hZ : Z.Monic) (hY : Y.Monic) (p M L q : (Polynomial 𝕂))
    (χ : AddChar (Polynomial.degreeLT 𝕂 N) ℂ) (c : RP Z Y) (hq : IsCoprime (Z*Y) q) :
    resCompatible hZ hY p M L χ c ↔ resTest (Z*Y) q (resB Z Y M L p q c) χ := by
  constructor
  · intro hc x u hu
    have he := DFunLike.congr_fun hc x
    rw [AddChar.add_apply, AddChar.compAddMonoidHom_apply, LinearMap.toAddMonoidHom_coe,
      AddChar.zero_apply, resChar_witness] at he
    have hr := resB_lift hZ hY p M L q c hu
    rw [← mul_one (χ x), ← AddChar.map_zero_eq_one ((standard 𝕂) : AddChar 𝕂 ℂ),
      ← hr, AddChar.map_add_eq_mul, ← mul_assoc, he, one_mul]
  · intro hs
    apply DFunLike.ext
    intro x
    obtain ⟨u,hu⟩ := resTest_lift hq x.val
    have hr := resB_lift hZ hY p M L q c hu
    rw [AddChar.add_apply, AddChar.compAddMonoidHom_apply, LinearMap.toAddMonoidHom_coe,
      AddChar.zero_apply, resChar_witness, hs x u hu,
      ← AddChar.map_add_eq_mul, add_comm, hr, AddChar.map_zero_eq_one]

end Chowla02

namespace Chowla02
open Polynomial

variable {Q p q A B : (Polynomial 𝕂)}

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem resD2_square (Q T : (Polynomial 𝕂)) :
    Q ∣ hasseDeriv 2 (Q^2*T) - derivative Q ^ 2*T := by
  have hm (f g : (Polynomial 𝕂)) :
      hasseDeriv 2 (f*g) =
        f * hasseDeriv 2 g + (derivative f * derivative g + hasseDeriv 2 f * g) := by
    rw [hasseDeriv_mul, show Finset.HasAntidiagonal.antidiagonal (2 : ℕ) = {(0,2),(1,1),(2,0)} by decide]
    simp [hasseDeriv_one]
  rw [sq Q, hm, hm, derivative_mul]
  refine ⟨Q*hasseDeriv 2 T + 2*derivative Q*derivative T + 2*hasseDeriv 2 Q*T, ?_⟩
  ring

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem resConverse_unique (hQ : IsCoprime Q (derivative Q)) (hp : IsCoprime Q p)
    (hB : Q ∣ B) (hD : Q ∣ hasseDeriv 2 (Q*p*B)) : Q^2 ∣ B := by
  obtain ⟨T, rfl⟩ := hB
  rw [show Q*p*(Q*T) = Q^2*(p*T) by ring] at hD
  have ht := (dvd_sub_right hD).mp (resD2_square Q (p*T))
  have hQ' : IsCoprime Q (derivative Q ^ 2) := hQ.pow_right
  rw [sq]
  exact mul_dvd_mul (dvd_refl Q) (hp.dvd_of_dvd_mul_left (hQ'.dvd_of_dvd_mul_left ht))

theorem resConverse_lift (hQ : IsCoprime Q (derivative Q)) (hp : IsCoprime Q p)
    (hA : Q ∣ q^3 * W (Q*p) A - B) (hD : Q ∣ hasseDeriv 2 (Q*p*B)) :
    Q^2 ∣ q^3 * W (Q*p) A - B := by
  apply resConverse_unique hQ hp hA
  rw [mul_sub, map_sub, mul_left_comm (Q*p) (q^3), res_hasse_cube, res_W_kernel, mul_zero]
  exact dvd_sub (dvd_zero _) hD

theorem resConverse_dvd (hQ : IsCoprime Q (derivative Q)) (hu : IsCoprime Q (p*q))
    (hD : Q ∣ hasseDeriv 2 (Q*p*B)) :
    ∃ A : (Polynomial 𝕂), Q^2 ∣ q^3 * W (Q*p) A - B := by
  have hc : IsCoprime Q (q^3*p*derivative Q) :=
    (hu.of_mul_right_right.pow_right.mul_right hu.of_mul_right_left).mul_right hQ
  obtain ⟨u, v, huv⟩ := hc
  let F := -v*B
  refine ⟨F, resConverse_lift hQ hu.of_mul_right_left ?_ hD⟩
  let T := q^3*p*derivative F - q^3*derivative p*F - u*B
  refine ⟨T, ?_⟩
  rw [W, hasseDeriv_one, derivative_mul (f := Q) (g := p)]
  calc
    _ = Q*T + (u*Q + v*(q^3*p*derivative Q) - 1)*B := by unfold T F; ring
    _ = Q*T := by rw [huv, sub_self, zero_mul, add_zero]

theorem resConverse (hQ : IsCoprime Q (derivative Q)) (hu : IsCoprime Q (p*q))
    (hD : hasseDeriv 2 (Q*p*B) = 0) :
    ∃ A : (Polynomial 𝕂), Q^2 ∣ q^3 * W (Q*p) A - B :=
  resConverse_dvd hQ hu (by rw [hD]; exact dvd_zero _)

theorem resConverse_pair {Z Y V : (Polynomial 𝕂)}
    (hQ : IsCoprime (Z*Y) (derivative (Z*Y))) (hu : IsCoprime (Z*Y) (p*q))
    (hV : V = p*Y*B) (hD : hasseDeriv 2 (Z*V) = 0) :
    ∃ A : (Polynomial 𝕂), (Z*Y)^2 ∣ q^3 * W (Z*Y*p) A - B := by
  apply resConverse hQ hu
  rw [hV, show Z*(p*Y*B) = Z*Y*p*B by ring] at hD
  exact hD

end Chowla02

namespace Chowla02

open Polynomial

variable {Z Y M L : (Polynomial 𝕂)}

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
private theorem resA_coordinate {P D : (Polynomial 𝕂)} (hP : P.Monic) (hc : IsCoprime P D)
    (A : (Polynomial 𝕂)) : ∃ c : Polynomial.degreeLT 𝕂 P.natDegree, P ∣ D * c.val - A := by
  obtain ⟨u, v, h⟩ := hc
  refine ⟨residue3 hP (v * A), ?_⟩
  change P ∣ D * ((v * A) %ₘ P) - A
  rw [modByMonic_eq_sub_mul_div]
  refine ⟨-u * A - D * ((v * A) /ₘ P), ?_⟩
  calc
    _ = D * (v * A - P * ((v * A) /ₘ P)) - (u * P + v * D) * A := by rw [h, one_mul]
    _ = _ := by ring

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem resA_onto (hZ : Z.Monic) (hY : Y.Monic)
    (hz : IsCoprime Z (Y * M)) (hy : IsCoprime Y (Z * L)) (A : (Polynomial 𝕂)) :
    ∃ c : RP Z Y, Z * Y ∣ resA Z Y M L c - A := by
  have hz' : IsCoprime Z (Y * M ^ 2) :=
    hz.of_mul_right_left.mul_right hz.of_mul_right_right.pow_right
  have hy' : IsCoprime Y (Z * L ^ 2) :=
    hy.of_mul_right_left.mul_right hy.of_mul_right_right.pow_right
  obtain ⟨c₁, h₁⟩ := resA_coordinate hZ hz' A
  obtain ⟨c₂, h₂⟩ := resA_coordinate hY hy' A
  let T := Y * M ^ 2 * c₁.val + Z * L ^ 2 * c₂.val
  have ht : Z * Y ∣ T - A := by
    apply hz.of_mul_right_left.mul_dvd
    · unfold T
      rw [add_sub_right_comm]
      exact dvd_add h₁ (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    · unfold T
      rw [add_sub_assoc]
      exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) h₂
  refine ⟨(c₁, c₂), ?_⟩
  change Z * Y ∣ T %ₘ (Z * Y) - A
  have hh := dvd_add (dvd_modByMonic_sub T (Z * Y)) ht
  rwa [sub_add_sub_cancel] at hh

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem W_congr_mul {Q A A' : (Polynomial 𝕂)} (p : (Polynomial 𝕂)) (h : Q ∣ A - A') :
    Q ^ 2 ∣ W (Q * p) A - W (Q * p) A' := by
  obtain ⟨t, ht⟩ := h
  rw [← Wlinear_apply, ← Wlinear_apply, ← map_sub, ht, Wlinear_apply, W_mul_both]
  exact dvd_mul_right _ _

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem resB_onto (hZ : Z.Monic) (hY : Y.Monic)
    (hz : IsCoprime Z (Y * M)) (hy : IsCoprime Y (Z * L)) (p q A : (Polynomial 𝕂)) :
    ∃ c : RP Z Y, resB Z Y M L p q c =
      (q ^ 3 * W (Z * Y * p) A) %ₘ ((Z * Y) ^ 2) := by
  obtain ⟨c, hc⟩ := resA_onto hZ hY hz hy A
  refine ⟨c, ?_⟩
  unfold resB
  apply modByMonic_eq_of_dvd_sub ((hZ.mul hY).pow 2)
  rw [← mul_sub]
  exact dvd_mul_of_dvd_right (W_congr_mul p hc) _

end Chowla02

namespace Chowla02
open Polynomial Finset
open scoped Classical

variable {Z Y M L p q : (Polynomial 𝕂)} {N j : ℕ}

def resAdmissible (Z Y p q : (Polynomial 𝕂)) (j : ℕ) (χ : AddChar (Polynomial.degreeLT 𝕂 N) ℂ) (B : (Polynomial 𝕂)) : Prop :=
  B ≠ 0 ∧ B.natDegree + j < 2*(Z*Y).natDegree ∧
    hasseDeriv 2 (Z*(p*Y*B)) = 0 ∧ resTest (Z*Y) q B χ

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem resB_zero (Z Y M L p q : (Polynomial 𝕂)) : resB Z Y M L p q 0 = 0 := by
  simp [resB, resA, W, zero_modByMonic]

theorem resSupport_iff (hZ : Z.Monic) (hY : Y.Monic)
    (hQ : IsCoprime (Z*Y) (derivative (Z*Y)))
    (hz : IsCoprime Z (Y*M)) (hy : IsCoprime Y (Z*L))
    (hu : IsCoprime (Z*Y) (p*q))
    (χ : AddChar (Polynomial.degreeLT 𝕂 N) ℂ) (hp : p.natDegree ≤ j) (hj : j + 3*q.natDegree ≤ N)
    (hχ : ∀ x : Polynomial.degreeLT 𝕂 N, (∃ v : (Polynomial 𝕂), v.degree < ↑j ∧ x.val = q^3*v) → χ x = 1)
    (B : (Polynomial 𝕂)) :
    B ∈ resSupport hZ hY p M L q χ ↔ resAdmissible Z Y p q j χ B := by
  rw [resSupport_mem]
  constructor
  · rintro ⟨c, ⟨hc₀, hc⟩, rfl⟩
    have hv := resV_profile hZ hY hQ hz hy hu χ c hc hc₀ hp hj hχ
    have hb : resB Z Y M L p q c ≠ 0 := by
      intro he
      exact hv.1 (by rw [resV_eq, he, mul_zero])
    exact ⟨hb, (resB_short hZ hY p M L q χ c hc hj hχ).resolve_left hb, hv.2.2.1,
      (resCompatible_iff_resTest hZ hY p M L q χ c hu.of_mul_right_right).mp hc⟩
  · rintro ⟨hb, hdeg, hd, ht⟩
    obtain ⟨A, hA⟩ := resConverse_pair hQ hu rfl hd
    obtain ⟨c,hc⟩ := resB_onto hZ hY hz hy p q A
    have hQm := (hZ.mul hY).pow 2
    have hlt : B.degree < ((Z*Y)^2).degree := by
      rw [degree_eq_natDegree hb, degree_eq_natDegree hQm.ne_zero, Nat.cast_lt, natDegree_pow]
      omega
    rw [modByMonic_eq_of_dvd_sub hQm hA, (modByMonic_eq_self_iff hQm).mpr hlt] at hc
    refine ⟨c, ⟨?_, ?_⟩, hc⟩
    · intro he
      exact hb (hc.symm.trans (he ▸ resB_zero Z Y M L p q))
    · rw [resCompatible_iff_resTest hZ hY p M L q χ c hu.of_mul_right_right, hc]
      exact ht

noncomputable def resBox (Z Y p q : (Polynomial 𝕂)) (j : ℕ) (χ : AddChar (Polynomial.degreeLT 𝕂 N) ℂ) : Finset (Polynomial 𝕂) :=
  let _ := boxFintype (𝕂 := 𝕂) (2*(Z*Y).natDegree - j)
  (univ.image (fun u : Polynomial.degreeLT 𝕂 (2*(Z*Y).natDegree - j) => u.val)).filter
    (resAdmissible Z Y p q j χ)

omit [CharP 𝕂 3] in
theorem resBox_mem (Z Y p q : (Polynomial 𝕂)) (j : ℕ) (χ : AddChar (Polynomial.degreeLT 𝕂 N) ℂ) (B : (Polynomial 𝕂)) :
    B ∈ resBox Z Y p q j χ ↔ resAdmissible Z Y p q j χ B := by
  let _ := boxFintype (𝕂 := 𝕂) (2*(Z*Y).natDegree - j)
  unfold resBox
  rw [mem_filter]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  have hd : B.natDegree < 2*(Z*Y).natDegree - j := Nat.lt_sub_of_add_lt h.2.1
  exact mem_image.mpr ⟨⟨B, mem_degreeLT.mpr ((natDegree_lt_iff_degree_lt h.1).mp hd)⟩,
    mem_univ _, rfl⟩

theorem dualRemainder_short (hZ : Z.Monic) (hY : Y.Monic)
    (hQ : IsCoprime (Z*Y) (derivative (Z*Y))) (hM : IsCoprime (Z*Y) M)
    (hL : IsCoprime Y L) (hu : IsCoprime (Z*Y) (p*q))
    (a b : (Polynomial 𝕂)) (χ : AddChar (Polynomial.degreeLT 𝕂 N) ℂ)
    (hp : p.natDegree ≤ j) (hj : j + 3*q.natDegree ≤ N)
    (hχ : ∀ x : Polynomial.degreeLT 𝕂 N, (∃ v : (Polynomial 𝕂), v.degree < ↑j ∧ x.val = q^3*v) → χ x = 1) :
    ∃ I U : (Polynomial 𝕂), Y ∣ I*(q^3*(p*derivative Y)^2*Z^2*L^2*M^2) - 1 ∧
      (Z*Y)^2 ∣ M*q^3*U - (M*X^N+a) ∧
      dualRemainder p M L a b (⟨Z,hZ⟩, ⟨Y,hY⟩) χ =
        ∑ B ∈ resBox Z Y p q j χ, resPhase Z Y M L a b p I U B := by
  obtain ⟨J,I,U,hJ,hI,hU,hz,hy⟩ := resUnits hQ hM hL hu (X^N) a
  have he : resSupport hZ hY p M L q χ = resBox Z Y p q j χ := by
    ext B
    rw [resBox_mem, resSupport_iff hZ hY hQ hz hy hu χ hp hj hχ]
  exact ⟨I,U,hI,hU,by rw [← he]; exact dualRemainder_res hZ hY hQ hz hy hu a b J I U χ hJ hI hU⟩

end Chowla02

namespace Chowla02
open Polynomial

variable {Q q B B' : (Polynomial 𝕂)} {N : ℕ} {χ : AddChar (Polynomial.degreeLT 𝕂 N) ℂ}

end Chowla02

namespace Chowla02
open Polynomial

variable {Q q B B' : (Polynomial 𝕂)} {N j : ℕ}

end Chowla02

namespace Chowla02
open Polynomial

variable {Q q B B' : (Polynomial 𝕂)} {N : ℕ} {χ : AddChar (Polynomial.degreeLT 𝕂 N) ℂ}

end Chowla02

end PureThree
end


section
/-
SPDX-License-Identifier: Apache-2.0
Degree splits and a retained family of axes.
Adapted for finite fields of characteristic three from the Goldbach-Proofs
contributors' F3ChowlaSmallSlopeLinearFormsAndGcdStripping proof.
-/

namespace PureThree
variable {𝕂 : Type} [Field 𝕂] [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3]

namespace Chowla02

open Polynomial Finset
open scoped Classical

noncomputable def bandProducts (P : Finset (Polynomial 𝕂)) : Finset (Polynomial 𝕂) :=
  P.powerset.image fun S => ∏ p ∈ S, p

variable {j : ℕ} {P P₁ P₂ : Finset (Polynomial 𝕂)} {F G : (Polynomial 𝕂)}

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem band_prime_card (hj : 0 < j) (hF : F ≠ 0)
    (hP : ∀ p ∈ P, p.Monic ∧ Irreducible p ∧ j ≤ p.natDegree) :
    (P.filter fun p => p ∣ F).card ≤ F.natDegree / j := by
  let T := P.filter fun p => p ∣ F
  have ht (p : (Polynomial 𝕂)) (hp : p ∈ T) := hP p (mem_filter.mp hp).1
  have hprod : (∏ p ∈ T, p) ∣ F := by
    refine Finset.prod_dvd_of_coprime (fun p hp q hq hpq => ?_)
      (fun p hp => (mem_filter.mp hp).2)
    obtain ⟨hpm, hpi, _⟩ := ht p hp
    obtain ⟨hqm, hqi, _⟩ := ht q hq
    apply hpi.coprime_iff_not_dvd.mpr
    intro hd
    exact hpq (eq_of_monic_of_associated hpm hqm (hpi.associated_of_dvd hqi hd))
  apply (Nat.le_div_iff_mul_le hj).mpr
  calc
    T.card * j = ∑ _p ∈ T, j := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ p ∈ T, p.natDegree := sum_le_sum fun p hp => (ht p hp).2.2
    _ = (∏ p ∈ T, p).natDegree :=
      (natDegree_prod T (fun p => p) (fun p hp => (ht p hp).1.ne_zero)).symm
    _ ≤ F.natDegree := natDegree_le_of_dvd hprod hF

omit [Fintype 𝕂] [CharP 𝕂 3] in
theorem bandProducts_dvd_subset (P : Finset (Polynomial 𝕂)) (F : (Polynomial 𝕂)) :
    ((bandProducts P).filter fun Z => Z ∣ F) ⊆ bandProducts (P.filter fun p => p ∣ F) := by
  intro Z hZ
  obtain ⟨hm, hd⟩ := mem_filter.mp hZ
  obtain ⟨T, hT, rfl⟩ := mem_image.mp hm
  refine mem_image.mpr ⟨T, mem_powerset.mpr ?_, rfl⟩
  intro p hp
  exact mem_filter.mpr ⟨mem_powerset.mp hT hp, (dvd_prod_of_mem (fun q => q) hp).trans hd⟩

omit [Fintype 𝕂] [CharP 𝕂 3] in
theorem bandProducts_dvd_card (hj : 0 < j) (hF : F ≠ 0)
    (hP : ∀ p ∈ P, p.Monic ∧ Irreducible p ∧ j ≤ p.natDegree) :
    ((bandProducts P).filter fun Z => Z ∣ F).card ≤ 2 ^ (F.natDegree / j) := by
  let T := P.filter fun p => p ∣ F
  calc
    _ ≤ (bandProducts T).card := card_le_card (bandProducts_dvd_subset P F)
    _ ≤ T.powerset.card := card_image_le
    _ = 2 ^ T.card := card_powerset T
    _ ≤ _ := Nat.pow_le_pow_right (by decide : 0 < 2) (band_prime_card hj hF hP)

theorem band_pair_card (hj : 0 < j) (hF : F ≠ 0) (hG : G ≠ 0)
    (hP₁ : ∀ p ∈ P₁, p.Monic ∧ Irreducible p ∧ j ≤ p.natDegree)
    (hP₂ : ∀ p ∈ P₂, p.Monic ∧ Irreducible p ∧ j ≤ p.natDegree)
    (J : Finset (MonPair 𝕂))
    (hJ : ∀ z ∈ J, z.1.val ∈ bandProducts P₁ ∧ z.2.val ∈ bandProducts P₂) :
    (J.filter fun z => z.1.val ∣ F ∧ z.2.val ∣ G).card ≤
      2 ^ ((F.natDegree + G.natDegree) / j) := by
  let U := (bandProducts P₁).filter fun Z => Z ∣ F
  let V := (bandProducts P₂).filter fun Y => Y ∣ G
  calc
    _ ≤ (U ×ˢ V).card := by
      refine card_le_card_of_injOn (fun z : (MonPair 𝕂) => (z.1.val, z.2.val)) ?_ ?_
      · intro z hz
        obtain ⟨hm, h₁, h₂⟩ := mem_filter.mp hz
        exact mem_product.mpr ⟨mem_filter.mpr ⟨(hJ z hm).1, h₁⟩,
          mem_filter.mpr ⟨(hJ z hm).2, h₂⟩⟩
      · intro z _ y _ he
        exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (Subtype.ext (congrArg Prod.snd he))
    _ = U.card * V.card := card_product U V
    _ ≤ 2 ^ (F.natDegree / j) * 2 ^ (G.natDegree / j) :=
      Nat.mul_le_mul (bandProducts_dvd_card hj hF hP₁) (bandProducts_dvd_card hj hG hP₂)
    _ ≤ _ := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide : 0 < 2) Nat.div_add_div_le_add_div

end Chowla02

namespace Chowla02

open Polynomial Finset
open scoped Classical

variable {p M L F₁ F₂ h Z Y H : (Polynomial 𝕂)} {j : ℕ} {I S : Finset (Polynomial 𝕂)}

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem witness_det (p : (Polynomial 𝕂)) (hdet : M * F₂ - L * F₁ = h) :
    W (p * (M * L)) h =
      M ^ 2 * W (L * p) F₂ - L ^ 2 * W (M * p) F₁ := by
  rw [W_pair_det, hdet, mul_comm p (M * L)]

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem witness_avoids_zero (hdet : M * F₂ - L * F₁ = h)
    (hz : Z ∣ W (M * p) F₁) (hy : Y ∣ W (L * p) F₂)
    (hZ : ¬ Z ∣ W (p * (M * L)) h) (hY : ¬ Y ∣ W (p * (M * L)) h) :
    W (M * p) F₁ ≠ 0 ∧ W (L * p) F₂ ≠ 0 := by
  constructor
  · intro h₁
    apply hY
    rw [witness_det p hdet, h₁, mul_zero, sub_zero]
    exact hy.mul_left _
  · intro h₂
    apply hZ
    rw [witness_det p hdet, h₂, mul_zero]
    exact dvd_sub (dvd_zero _) (hz.mul_left _)

theorem witnessWeight_avoids_zero (hdet : M * F₂ - L * F₁ = h)
    (hZ : ¬ Z ∣ W (p * (M * L)) h) (hY : ¬ Y ∣ W (p * (M * L)) h)
    (hw : witnessWeight Z Y p (W (M * p) F₁) (W (L * p) F₂) ≠ 0) :
    W (M * p) F₁ ≠ 0 ∧ W (L * p) F₂ ≠ 0 := by
  unfold witnessWeight at hw
  split at hw
  · rename_i hd
    exact witness_avoids_zero hdet hd.1 hd.2 hZ hY
  · exact (hw rfl).elim

theorem witness_sum_avoids_zero {ι : Type*} (J : Finset ι) (z y : ι → (Polynomial 𝕂)) (c : ι → ℂ)
    (hdet : M * F₂ - L * F₁ = h)
    (hgood : ∀ i ∈ J, c i ≠ 0 →
      (¬ z i ∣ W (p * (M * L)) h) ∧ (¬ y i ∣ W (p * (M * L)) h))
    (hw : (∑ i ∈ J, c i * witnessWeight (z i) (y i) p (W (M * p) F₁) (W (L * p) F₂)) ≠ 0) :
    W (M * p) F₁ ≠ 0 ∧ W (L * p) F₂ ≠ 0 := by
  obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
  obtain ⟨hz, hy⟩ := hgood i hi (left_ne_zero_of_mul hne)
  exact witnessWeight_avoids_zero hdet hz hy (right_ne_zero_of_mul hne)

theorem pairMixture_avoids_zero (J : Finset (MonPair 𝕂)) (c : (Polynomial 𝕂) → (MonPair 𝕂) → ℂ)
    (hdet : M * F₂ - L * F₁ = h)
    (hgood : ∀ i ∈ J, c p i ≠ 0 →
      (¬ i.1.val ∣ W (p * (M * L)) h) ∧ (¬ i.2.val ∣ W (p * (M * L)) h))
    (hw : pairMixture J c p (W (M * p) F₁) (W (L * p) F₂) ≠ 0) :
    W (M * p) F₁ ≠ 0 ∧ W (L * p) F₂ ≠ 0 :=
  witness_sum_avoids_zero J (fun i => i.1.val) (fun i => i.2.val) (c p) hdet hgood hw

omit [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem axis_det_not_dvd (hp : Irreducible p) (ha : ¬ p ∣ M * L * h) :
    ¬ p ∣ W (p * (M * L)) h := by
  rw [mul_comm p (M * L), axis_dvd_W_iff_mul hp]
  exact ha

omit [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem axis_det_ne_zero (hp : Irreducible p) (ha : ¬ p ∣ M * L * h) :
    W (p * (M * L)) h ≠ 0 := by
  intro he
  exact axis_det_not_dvd hp ha (he.symm ▸ dvd_zero p)

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem axis_det_degree (p M L h : (Polynomial 𝕂)) :
    (W (p * (M * L)) h).natDegree ≤
      p.natDegree + M.natDegree + L.natDegree + h.natDegree - 1 := by
  apply (W_natDegree_le _ _).trans
  have h₁ : (p * (M * L)).natDegree ≤ p.natDegree + (M * L).natDegree := natDegree_mul_le
  have h₂ : (M * L).natDegree ≤ M.natDegree + L.natDegree := natDegree_mul_le
  omega

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem prime_band_loss (hj : 0 < j) (hH : H ≠ 0)
    (hI : ∀ q ∈ I, q.Monic ∧ Irreducible q ∧ j ≤ q.natDegree) :
    I.card ≤ (I.filter fun q => IsCoprime q H).card + H.natDegree / j := by
  have hbad : (I.filter fun q => ¬ IsCoprime q H) ⊆ I.filter fun q => q ∣ H := by
    intro q hq
    obtain ⟨hi, hn⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨hi, (hI q hi).2.1.dvd_iff_not_isCoprime.mpr hn⟩
  have hb := (card_le_card hbad).trans (band_prime_card hj hH hI)
  have hsum := Finset.card_filter_add_card_filter_not (s := I) (fun q => IsCoprime q H)
  omega

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem retained_product_avoids (hI : ∀ q ∈ I, Irreducible q)
    (hS : S ⊆ I.filter fun q => IsCoprime q H) (hne : S.Nonempty) :
    IsCoprime (∏ q ∈ S, q) H ∧ ¬ (∏ q ∈ S, q) ∣ H := by
  refine ⟨IsCoprime.prod_left (fun q hq => (mem_filter.mp (hS hq)).2), ?_⟩
  obtain ⟨q, hq⟩ := hne
  obtain ⟨hi, hc⟩ := mem_filter.mp (hS hq)
  exact fun hd => (hI q hi).coprime_iff_not_dvd.mp hc
    ((Finset.dvd_prod_of_mem (fun x => x) hq).trans hd)

end Chowla02

namespace Chowla02

open Polynomial Finset
open scoped Classical

noncomputable def primePool3 (r : ℕ) : Finset (Polynomial 𝕂) :=
  if h : r = 0 then ∅ else
  let _ : NeZero r := ⟨h⟩
  letI := Fintype.ofFinite (FiniteField.Extension 𝕂 3 r)
  ((univ : Finset (FiniteField.Extension 𝕂 3 r)).image (minpoly 𝕂)).filter
    (fun p => p.natDegree = r)

theorem primePool3_spec (r : ℕ) (p : (Polynomial 𝕂)) (hp : p ∈ primePool3 r) :
    p.Monic ∧ Irreducible p ∧ p.natDegree = r := by
  unfold primePool3 at hp
  by_cases hr : r = 0
  · simp [hr] at hp
  rw [dite_eq_right hr] at hp
  let _ : NeZero r := ⟨hr⟩
  obtain ⟨hm, hd⟩ := mem_filter.mp hp
  obtain ⟨x, _, rfl⟩ := mem_image.mp hm
  have hx : IsIntegral 𝕂 x := Algebra.IsIntegral.isIntegral _
  exact ⟨minpoly.monic hx, minpoly.irreducible hx, hd⟩

omit [DecidableEq 𝕂] in
private theorem primePool3_sum (r : ℕ) :
    2 * (∑ k ∈ range r, (Fintype.card 𝕂 : ℕ)^k) + 1 ≤ (Fintype.card 𝕂)^r := by
  induction r with
  | zero => simp
  | succ n ih =>
    have hh := Nat.mul_le_mul_left ((Fintype.card 𝕂)^n) (card_min 𝕂)
    rw [sum_range_succ, pow_succ]
    omega

theorem primePool3_card {r : ℕ} (hr : 0 < r) :
    (Fintype.card 𝕂)^r ≤ 2 * r * (primePool3 (𝕂 := 𝕂) r).card := by
  let _ : NeZero r := ⟨hr.ne'⟩
  let K := FiniteField.Extension 𝕂 3 r
  let _ : Fintype K := Fintype.ofFinite K
  let rootsOf := fun p : (Polynomial 𝕂) => (p.aroots K).toFinset
  let g := fun k : ℕ => (X^((Fintype.card 𝕂)^k) - X : (Polynomial 𝕂))
  have hroot (p : (Polynomial 𝕂)) : (rootsOf p).card ≤ p.natDegree :=
    (Multiset.toFinset_card_le _).trans ((card_roots' _).trans natDegree_map_le)
  let bad := (range r).biUnion (fun k => rootsOf (g k))
  let good := (primePool3 (𝕂 := 𝕂) r).biUnion rootsOf
  have hb : bad.card ≤ ∑ k ∈ range r, (Fintype.card 𝕂 : ℕ)^k := by
    refine card_biUnion_le.trans (sum_le_sum fun k _ => (hroot (g k)).trans ?_)
    by_cases h : k = 0
    · simp [g, h]
    · exact (natDegree_X_pow_sub_X (Nat.one_lt_pow h (Fintype.one_lt_card (α := 𝕂)))).le
  have hg : good.card ≤ (primePool3 (𝕂 := 𝕂) r).card * r := by
    apply card_biUnion_le_card_mul
    intro p hp
    exact (hroot p).trans (primePool3_spec r p hp).2.2.le
  have hall : (univ : Finset K) ⊆ bad ∪ good := by
    intro x _
    let p : (Polynomial 𝕂) := minpoly 𝕂 x
    have hx : IsIntegral 𝕂 x := Algebra.IsIntegral.isIntegral _
    have hpi : Irreducible p := minpoly.irreducible hx
    have hpx : aeval x p = 0 := minpoly.aeval _ _
    have hle : p.natDegree ≤ r :=
      (minpoly.natDegree_le x).trans (FiniteField.finrank_extension 𝕂 3 r).le
    rcases hle.eq_or_lt with he | hl
    · have hp : p ∈ primePool3 r := by
        rw [primePool3, dite_eq_right hr.ne']
        exact mem_filter.mpr ⟨mem_image.mpr ⟨x, mem_univ _, rfl⟩, he⟩
      exact mem_union_right _ (mem_biUnion.mpr ⟨p, hp,
        Multiset.mem_toFinset.mpr (mem_aroots.mpr ⟨hpi.ne_zero, hpx⟩)⟩)
    · have hd : p ∣ g p.natDegree := by
        simpa only [Nat.card_eq_fintype_card, g] using
          hpi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp (dvd_refl p.natDegree)
      have hn : g p.natDegree ≠ 0 :=
        X_pow_sub_X_ne_zero (Nat.one_lt_pow hpi.natDegree_pos.ne' (Fintype.one_lt_card (α := 𝕂)))
      exact mem_union_left _ (mem_biUnion.mpr ⟨_, mem_range.mpr hl,
        Multiset.mem_toFinset.mpr
          (mem_aroots.mpr ⟨hn, aeval_eq_zero_of_dvd_aeval_eq_zero hd hpx⟩)⟩)
  have hc := (card_le_card hall).trans (card_union_le bad good)
  rw [card_univ, Fintype.card_eq_nat_card, show Nat.card K = (Fintype.card 𝕂)^r by
    exact (FiniteField.natCard_extension 𝕂 3 r).trans (by rw [Nat.card_eq_fintype_card])] at hc
  have hs := primePool3_sum (𝕂 := 𝕂) r
  rw [mul_assoc, mul_comm r]
  omega

end Chowla02

namespace Chowla02

structure BandSplit (r A B : ℕ) where
  j₁ : ℕ
  j₂ : ℕ
  q₁ : ℕ
  q₂ : ℕ
  t₁ : ℕ
  t₂ : ℕ
  lower : r ≤ 10 * j₁
  step : j₂ = j₁ + 1
  gap : j₂ < q₁
  sep : q₁ < q₂
  upper : 2 * q₂ ≤ r
  pos₁ : 0 < t₁
  pos₂ : 0 < t₂
  left : A = t₁ * j₁ + q₁
  right : B = t₂ * j₂ + q₂

namespace BandSplit

variable {r A B : ℕ}

theorem reserve {j w c : ℕ} (hj : 0 < j) (hw : (c + 1) * j ≤ w) :
    0 < w / j - c ∧ w = (w / j - c) * j + (c * j + w % j) := by
  have h := (Nat.le_div_iff_mul_le hj).mpr hw
  refine ⟨by omega, ?_⟩
  have hc : c * j ≤ w / j * j := Nat.mul_le_mul_right j (by omega)
  rw [Nat.sub_mul, ← add_assoc, Nat.sub_add_cancel hc, mul_comm (w / j), Nat.div_add_mod]

def make (hr : 100 ≤ r) (hA : 3 * r ≤ A) (hB : 3 * r ≤ B) : BandSplit r A B := by
  let j₁ := (r + 9) / 10
  let j₂ := j₁ + 1
  have hj₁ : 0 < j₁ := by unfold j₁; omega
  have hj₂ : 0 < j₂ := by unfold j₂; omega
  have ha := reserve (c := 2) (w := A) hj₁ (by unfold j₁; omega)
  have hb := reserve (c := 3) (w := B) hj₂ (by unfold j₂ j₁; omega)
  have hmod₁ := Nat.mod_lt A hj₁
  have hmod₂ := Nat.mod_lt B hj₂
  refine ⟨j₁, j₂, 2 * j₁ + A % j₁, 3 * j₂ + B % j₂, A / j₁ - 2, B / j₂ - 3,
    ?_, rfl, ?_, ?_, ?_, ha.1, hb.1, ha.2, hb.2⟩ <;> omega

theorem ordered (b : BandSplit r A B) :
    r ≤ 10 * b.j₁ ∧ b.j₁ < b.j₂ ∧ b.j₂ < b.q₁ ∧ b.q₁ < b.q₂ ∧ 2 * b.q₂ ≤ r :=
  ⟨b.lower, by rw [b.step]; omega, b.gap, b.sep, b.upper⟩

theorem in_band (b : BandSplit r A B) {j : ℕ}
    (hj : j ∈ ({b.j₁, b.j₂, b.q₁, b.q₂} : Finset ℕ)) :
    r ≤ 10 * j ∧ 2 * j ≤ r := by
  obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := b.ordered
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  omega

theorem factor_count {j q t w : ℕ} (hj : r ≤ 10 * j) (hq : r ≤ 10 * q)
    (hw : w = t * j + q) : (t + 1) * r ≤ 10 * w := by
  calc
    _ = t * r + r := by rw [Nat.add_mul, one_mul]
    _ ≤ t * (10 * j) + 10 * q := Nat.add_le_add (Nat.mul_le_mul_left t hj) hq
    _ = _ := by rw [hw]; ring

theorem counts (b : BandSplit r A B) :
    (b.t₁ + 1) * r ≤ 10 * A ∧ (b.t₂ + 1) * r ≤ 10 * B ∧
      (b.t₁ + b.t₂ + 2) * r ≤ 10 * (A + B) := by
  have ha := factor_count b.lower (b.in_band (j := b.q₁) (by simp)).1 b.left
  have hb := factor_count (b.in_band (j := b.j₂) (by simp)).1
    (b.in_band (j := b.q₂) (by simp)).1 b.right
  refine ⟨ha, hb, ?_⟩
  rw [show b.t₁ + b.t₂ + 2 = (b.t₁ + 1) + (b.t₂ + 1) by omega, add_mul, mul_add]
  exact Nat.add_le_add ha hb

end BandSplit

namespace Window

variable {n d e r : ℕ}

end Window

end Chowla02

namespace Chowla02

open Polynomial Finset
open scoped Classical

variable {I S T : Finset (Polynomial 𝕂)} {H Z : (Polynomial 𝕂)} {j t : ℕ}

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem band_subset_of_prod_dvd
    (hI : ∀ q ∈ I, q.Monic ∧ Irreducible q) (hS : S ⊆ I) (hT : T ⊆ I)
    (hd : (∏ q ∈ S, q) ∣ (∏ q ∈ T, q)) : S ⊆ T := by
  intro p hp
  obtain ⟨hpm, hpi⟩ := hI p (hS hp)
  have hpd : p ∣ ∏ q ∈ T, q := (dvd_prod_of_mem (fun q => q) hp).trans hd
  obtain ⟨q, hq, hpq⟩ := hpi.prime.exists_mem_finset_dvd hpd
  obtain ⟨hqm, hqi⟩ := hI q (hT hq)
  have he := eq_of_monic_of_associated hpm hqm (hpi.associated_of_dvd hqi hpq)
  exact he.symm ▸ hq

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem band_prod_injOn (hI : ∀ q ∈ I, q.Monic ∧ Irreducible q) (t : ℕ) :
    Set.InjOn (fun S : Finset (Polynomial 𝕂) => ∏ q ∈ S, q) (I.powersetCard t : Set (Finset (Polynomial 𝕂))) := by
  intro S hS T hT he
  have hs := (mem_powersetCard.mp hS).1
  have ht := (mem_powersetCard.mp hT).1
  exact Subset.antisymm (band_subset_of_prod_dvd hI hs ht (dvd_of_eq he))
    (band_subset_of_prod_dvd hI ht hs (dvd_of_eq he.symm))

noncomputable def goodProducts (I : Finset (Polynomial 𝕂)) (H : (Polynomial 𝕂)) (t : ℕ) : Finset (Polynomial 𝕂) :=
  ((I.filter fun q => IsCoprime q H).powersetCard t).image fun S => ∏ q ∈ S, q

omit [Fintype 𝕂] [CharP 𝕂 3] in
theorem goodProducts_subset (I : Finset (Polynomial 𝕂)) (H : (Polynomial 𝕂)) (t : ℕ) :
    goodProducts I H t ⊆ bandProducts I := by
  intro Z hZ
  obtain ⟨S, hS, rfl⟩ := mem_image.mp hZ
  exact mem_image.mpr ⟨S, mem_powerset.mpr
    ((mem_powersetCard.mp hS).1.trans (filter_subset _ _)), rfl⟩

theorem goodProducts_card (hI : ∀ q ∈ I, q.Monic ∧ Irreducible q)
    (H : (Polynomial 𝕂)) (t : ℕ) :
    (goodProducts I H t).card = Nat.choose (I.filter fun q => IsCoprime q H).card t := by
  have hi : ∀ q ∈ I.filter (fun q => IsCoprime q H), q.Monic ∧ Irreducible q :=
    fun q hq => hI q (mem_filter.mp hq).1
  rw [goodProducts, card_image_of_injOn (band_prod_injOn hi t), card_powersetCard]

theorem goodProducts_card_lower (hj : 0 < j) (hH : H ≠ 0)
    (hI : ∀ q ∈ I, q.Monic ∧ Irreducible q ∧ q.natDegree = j) (t : ℕ) :
    Nat.choose (I.card - H.natDegree / j) t ≤ (goodProducts I H t).card := by
  have hlo := prime_band_loss hj hH (I := I) fun q hq =>
    ⟨(hI q hq).1, (hI q hq).2.1, (hI q hq).2.2.ge⟩
  rw [goodProducts_card (fun q hq => ⟨(hI q hq).1, (hI q hq).2.1⟩)]
  exact Nat.choose_le_choose t (by omega)

theorem goodProducts_primePool3_lower (hj : 0 < j) (hH : H ≠ 0) (t : ℕ) :
    Nat.choose ((Fintype.card 𝕂) ^ j / (2 * j) - H.natDegree / j) t ≤
      (goodProducts (primePool3 j) H t).card := by
  apply le_trans _ (goodProducts_card_lower hj hH (primePool3_spec j) t)
  apply Nat.choose_le_choose
  apply Nat.sub_le_sub_right
  have hp : 0 < 2 * j := by omega
  exact (Nat.div_le_div_right (primePool3_card (𝕂 := 𝕂) hj)).trans_eq
    (Nat.mul_div_cancel_left _ hp)

omit [Fintype 𝕂] [CharP 𝕂 3] in
theorem goodProducts_spec
    (hI : ∀ q ∈ I, q.Monic ∧ Irreducible q ∧ q.natDegree = j)
    (hZ : Z ∈ goodProducts I H t) :
    Z.Monic ∧ Z.natDegree = t * j ∧ Squarefree Z ∧ IsCoprime Z H ∧ (0 < t → ¬ Z ∣ H) := by
  obtain ⟨S, hS, rfl⟩ := mem_image.mp hZ
  obtain ⟨hs, hcard⟩ := mem_powersetCard.mp hS
  have hq (q : (Polynomial 𝕂)) (h : q ∈ S) := hI q (mem_filter.mp (hs h)).1
  refine ⟨monic_prod_of_monic S _ (fun q h => (hq q h).1), ?_, ?_,
    IsCoprime.prod_left (fun q h => (mem_filter.mp (hs h)).2), ?_⟩
  · rw [natDegree_prod S _ (fun q h => (hq q h).1.ne_zero)]
    calc
      _ = ∑ _q ∈ S, j := sum_congr rfl fun q h => (hq q h).2.2
      _ = _ := by rw [sum_const, hcard, smul_eq_mul]
  · refine Finset.squarefree_prod_of_pairwise_isCoprime (fun u hu v hv hne => ?_)
      (fun q h => (hq q h).2.1.squarefree)
    exact (hq u hu).2.1.isRelPrime_iff_not_dvd.mpr fun huv =>
      hne (eq_of_monic_of_associated (hq u hu).1 (hq v hv).1
        ((hq u hu).2.1.associated_of_dvd (hq v hv).2.1 huv))
  · intro ht
    exact (retained_product_avoids (fun q h => (hI q h).2.1) hs
      (card_pos.mp (hcard.symm ▸ ht))).2

omit [Fintype 𝕂] [CharP 𝕂 3] in
theorem goodProducts_coprime_of_ne {k u : ℕ} {Y K : (Polynomial 𝕂)} {J : Finset (Polynomial 𝕂)}
    (hne : j ≠ k)
    (hI : ∀ q ∈ I, q.Monic ∧ Irreducible q ∧ q.natDegree = j)
    (hJ : ∀ q ∈ J, q.Monic ∧ Irreducible q ∧ q.natDegree = k)
    (hZ : Z ∈ goodProducts I H t) (hY : Y ∈ goodProducts J K u) : IsCoprime Z Y := by
  obtain ⟨S, hS, rfl⟩ := mem_image.mp (goodProducts_subset I H t hZ)
  obtain ⟨T, hT, rfl⟩ := mem_image.mp (goodProducts_subset J K u hY)
  refine IsCoprime.prod_left fun p hp => IsCoprime.prod_right fun q hq => ?_
  obtain ⟨hpm, hpi, hpd⟩ := hI p (mem_powerset.mp hS hp)
  obtain ⟨hqm, hqi, hqd⟩ := hJ q (mem_powerset.mp hT hq)
  apply hpi.coprime_iff_not_dvd.mpr
  intro hd
  have he := eq_of_monic_of_associated hpm hqm (hpi.associated_of_dvd hqi hd)
  exact hne (hpd.symm.trans ((congrArg Polynomial.natDegree he).trans hqd))

theorem goodProducts_pair_card {k u : ℕ} {K : (Polynomial 𝕂)} {J : Finset (Polynomial 𝕂)}
    (hne : j ≠ k)
    (hI : ∀ q ∈ I, q.Monic ∧ Irreducible q ∧ q.natDegree = j)
    (hJ : ∀ q ∈ J, q.Monic ∧ Irreducible q ∧ q.natDegree = k) :
    ((goodProducts I H t ×ˢ goodProducts J K u).image fun z => z.1 * z.2).card =
      (goodProducts I H t).card * (goodProducts J K u).card := by
  rw [← card_product]
  apply card_image_of_injOn
  intro x hx y hy he
  obtain ⟨hx₁, hx₂⟩ := mem_product.mp hx
  obtain ⟨hy₁, hy₂⟩ := mem_product.mp hy
  change x.1 * x.2 = y.1 * y.2 at he
  have hxy : x.1 ∣ y.1 := (goodProducts_coprime_of_ne hne hI hJ hx₁ hy₂).dvd_of_dvd_mul_right
    (he ▸ dvd_mul_right x.1 x.2)
  have hyx : y.1 ∣ x.1 := (goodProducts_coprime_of_ne hne hI hJ hy₁ hx₂).dvd_of_dvd_mul_right
    (he.symm ▸ dvd_mul_right y.1 y.2)
  have hxm := (goodProducts_spec hI hx₁).1
  have h₁ := eq_of_monic_of_associated hxm (goodProducts_spec hI hy₁).1
    (associated_of_dvd_dvd hxy hyx)
  rw [← h₁] at he
  exact Prod.ext h₁ (mul_left_cancel₀ hxm.ne_zero he)

end Chowla02

namespace Chowla02
open Polynomial Finset
open scoped Classical

variable {j r n d e : ℕ} {P₁ P₂ : Finset (Polynomial 𝕂)} {J : Finset (MonPair 𝕂)}

structure BandFamily (J : Finset (MonPair 𝕂)) (P₁ P₂ : Finset (Polynomial 𝕂)) (j : ℕ) : Prop where
  pos : 0 < j
  left : ∀ p ∈ P₁, p.Monic ∧ Irreducible p ∧ j ≤ p.natDegree
  right : ∀ p ∈ P₂, p.Monic ∧ Irreducible p ∧ j ≤ p.natDegree
  pairs : ∀ z ∈ J, z.1.val ∈ bandProducts P₁ ∧ z.2.val ∈ bandProducts P₂

theorem band_amp {p F G : (Polynomial 𝕂)} (hF : F ≠ 0) (hG : G ≠ 0)
    (hband : BandFamily J P₁ P₂ j) (c : (Polynomial 𝕂) → (MonPair 𝕂) → ℂ)
    {B : ℝ} (hB : 0 ≤ B)
    (hc : ∀ z ∈ J, ‖c p z‖ * (Fintype.card 𝕂 : ℝ)^(z.1.val.natDegree + z.2.val.natDegree) ≤ B) :
    ‖pairMixture J c p F G‖ ≤ (2 : ℝ)^((F.natDegree+G.natDegree)/j) * B := by
  let D := J.filter fun z => z.1.val ∣ F ∧ z.2.val ∣ G
  have hD : D.card ≤ 2 ^ ((F.natDegree + G.natDegree) / j) :=
    band_pair_card hband.pos hF hG hband.left hband.right J hband.pairs
  have he : pairMixture J c p F G =
      ∑ z ∈ D, c p z * (Fintype.card 𝕂 : ℂ)^(z.1.val.natDegree + z.2.val.natDegree) := by
    simp only [pairMixture, witnessWeight, mul_ite, mul_zero, D, sum_filter]
  rw [he]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ B ?_).trans ?_)
  · intro z hz
    rw [norm_mul, norm_pow, Complex.norm_natCast]
    exact hc z (mem_filter.mp hz).1
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hD) hB

theorem active_pair_bound {p M L F₁ F₂ h : (Polynomial 𝕂)} (hdet : M * F₂ - L * F₁ = h)
    (hband : BandFamily J P₁ P₂ j) (c : (Polynomial 𝕂) → (MonPair 𝕂) → ℂ)
    (hgood : ∀ z ∈ J, c p z ≠ 0 →
      (¬ z.1.val ∣ W (p * (M * L)) h) ∧ (¬ z.2.val ∣ W (p * (M * L)) h))
    {B : ℝ} (hB : 0 ≤ B)
    (hc : ∀ z ∈ J, ‖c p z‖ * (Fintype.card 𝕂 : ℝ)^(z.1.val.natDegree + z.2.val.natDegree) ≤ B)
    (hdeg : (W (M*p) F₁).natDegree + (W (L*p) F₂).natDegree ≤ 2*n+2*r) :
    ‖pairMixture J c p (W (M*p) F₁) (W (L*p) F₂)‖ ≤ (2 : ℝ)^((2*n+2*r)/j) * B := by
  by_cases hz : pairMixture J c p (W (M*p) F₁) (W (L*p) F₂) = 0
  · rw [hz, norm_zero]
    positivity
  obtain ⟨h₁, h₂⟩ := pairMixture_avoids_zero J c hdet hgood hz
  exact (band_amp h₁ h₂ hband c hB hc).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num)
      (Nat.div_le_div_right hdeg)) hB)

noncomputable def goodWeight (ρ : (Polynomial 𝕂) → (Polynomial 𝕂) → (Polynomial 𝕂) → ℂ) (p F G : (Polynomial 𝕂)) : ℂ :=
  if p ∣ F ∨ p ∣ G then 0 else ρ p F G

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem goodWeight_le (ρ : (Polynomial 𝕂) → (Polynomial 𝕂) → (Polynomial 𝕂) → ℂ) (p F G : (Polynomial 𝕂)) :
    ‖goodWeight ρ p F G‖ ≤ ‖ρ p F G‖ := by
  unfold goodWeight
  split
  · rw [norm_zero]
    exact norm_nonneg _
  · exact le_rfl

omit [Fintype 𝕂] [CharP 𝕂 3] in
theorem cut_loss_at {M L a b x : (Polynomial 𝕂)} (I : Finset (Polynomial 𝕂)) (ρ : (Polynomial 𝕂) → (Polynomial 𝕂) → (Polynomial 𝕂) → ℂ)
    {A : ℝ} (hA : 0 ≤ A)
    (hw : ∀ p ∈ I, ‖weight M L a b ρ p x‖ ≤ A)
    (hbad : (badAxes I M (M*x+a) ∪ badAxes I L (L*x+b)).card ≤ 2*n/r) :
    ‖(∑ p ∈ I, weight M L a b ρ p x) - ∑ p ∈ I, weight M L a b (goodWeight ρ) p x‖ ≤
      ((2*n/r : ℕ) : ℝ) * A := by
  let D := badAxes I M (M*x+a) ∪ badAxes I L (L*x+b)
  have hD (p : (Polynomial 𝕂)) : p ∈ D ↔ p ∈ I ∧
      (p ∣ W (M*p) (M*x+a) ∨ p ∣ W (L*p) (L*x+b)) := by
    unfold D
    rw [mem_union, mem_badAxes, mem_badAxes, and_or_left]
  have he : D = I.filter (fun p =>
      p ∣ W (M*p) (M*x+a) ∨ p ∣ W (L*p) (L*x+b)) := by
    ext p
    rw [hD, mem_filter]
  have hid : (∑ p ∈ I, weight M L a b ρ p x) - ∑ p ∈ I, weight M L a b (goodWeight ρ) p x =
      ∑ p ∈ D, weight M L a b ρ p x := by
    rw [← sum_sub_distrib, he, sum_filter]
    refine sum_congr rfl fun p _ => ?_
    unfold weight goodWeight
    split <;> simp
  rw [hid]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ A (fun p hp =>
    hw p ((hD p).mp hp).1)).trans ?_)
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hbad) hA

end Chowla02

namespace Chowla02
open Finset Polynomial

variable {n d e r N j k : ℕ} {M L a b h : (Polynomial 𝕂)}
variable {I S P₁ P₂ : Finset (Polynomial 𝕂)} {J : Finset (MonPair 𝕂)}
variable {ρ : (Polynomial 𝕂) → (Polynomial 𝕂) → (Polynomial 𝕂) → ℂ} {A : ℝ}

structure BoxControl (n r : ℕ) (S I : Finset (Polynomial 𝕂)) (M L a b : (Polynomial 𝕂))
    (ρ : (Polynomial 𝕂) → (Polynomial 𝕂) → (Polynomial 𝕂) → ℂ) (A : ℝ) : Prop where
  nonneg : 0 ≤ A
  amp : ∀ x ∈ S, ∀ p ∈ I, ‖weight M L a b ρ p x‖ ≤ A
  bad : ∀ x ∈ S, (badAxes I M (M*x+a) ∪ badAxes I L (L*x+b)).card ≤ 2*n/r

theorem boxControl_of_bands (H : Window n d e r)
    (hi : ∀ p ∈ I, p.Monic ∧ Irreducible p ∧ p.natDegree = r)
    (hband : BandFamily J P₁ P₂ j) (c : (Polynomial 𝕂) → (MonPair 𝕂) → ℂ)
    (hM : M ≠ 0) (hL : L ≠ 0) (hm : M.natDegree = e) (hl : L.natDegree = d)
    (hab : M*b = L*a+h)
    (hbox : ∀ x ∈ S, Monic (M*x+a) ∧ (M*x+a).natDegree = n-d ∧
      Monic (L*x+b) ∧ (L*x+b).natDegree = n-e)
    (hgood : ∀ p ∈ I, ∀ z ∈ J, c p z ≠ 0 →
      (¬ z.1.val ∣ W (p * (M * L)) h) ∧ (¬ z.2.val ∣ W (p * (M * L)) h))
    {B : ℝ} (hB : 0 ≤ B)
    (hc : ∀ p ∈ I, ∀ z ∈ J, ‖c p z‖ * (Fintype.card 𝕂 : ℝ)^(z.1.val.natDegree + z.2.val.natDegree) ≤ B) :
    BoxControl n r S I M L a b (pairMixture J c) ((2 : ℝ)^((2*n+2*r)/j) * B) := by
  refine ⟨by positivity, ?_, ?_⟩
  · intro x hx p hp
    obtain ⟨_, hf, _, hg⟩ := hbox x hx
    have hdet : M*(L*x+b) - L*(M*x+a) = h := by rw [mul_add, hab]; ring
    apply active_pair_bound hdet hband c (hgood p hp) hB (hc p hp)
    have hF := W_natDegree_le (M*p) (M*x+a)
    have hG := W_natDegree_le (L*p) (L*x+b)
    have hmp := natDegree_mul_le_of_le hm.le (hi p hp).2.2.le
    have hlp := natDegree_mul_le_of_le hl.le (hi p hp).2.2.le
    have hde := H.degree_lt
    omega
  · intro x hx
    obtain ⟨hF, hf, hG, hg⟩ := hbox x hx
    exact badAxes_progression_card H.pos H.degree_lt.le hM hL hF.ne_zero hG.ne_zero hm hl hf hg hi

omit [Fintype 𝕂] [CharP 𝕂 3] in
theorem BoxControl.energy (Wc : BoxControl n r S I M L a b ρ A) :
    ∑ p ∈ I, (S.card : ℝ)⁻¹ * ∑ x ∈ S, ‖weight M L a b (goodWeight ρ) p x‖ ^ 2 ≤
      (I.card : ℝ) * A ^ 2 := by
  rw [← nsmul_eq_mul]
  apply sum_le_card_nsmul
  intro p hp
  by_cases hs : S.card = 0
  · simp [hs, sq_nonneg]
  apply (inv_mul_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs) : (0 : ℝ) < S.card)).mpr
  rw [← nsmul_eq_mul]
  apply sum_le_card_nsmul
  intro x hx
  exact pow_le_pow_left₀ (norm_nonneg _)
    ((goodWeight_le ρ p _ _).trans (Wc.amp x hx p hp)) 2

omit [CharP 𝕂 3] in
theorem BoxControl.loss (Wc : BoxControl n r S I M L a b ρ A)
    [Fintype (Polynomial.degreeLT 𝕂 N)] (hS : ∀ x, x ∈ S ↔ Monic x ∧ x.natDegree = N) :
    (Fintype.card (Polynomial.degreeLT 𝕂 N) : ℝ)⁻¹ *
      ∑ u : Polynomial.degreeLT 𝕂 N, ‖(∑ p ∈ I, boxWeight N M L a b ρ p u) -
        ∑ p ∈ I, boxWeight N M L a b (goodWeight ρ) p u‖ ≤ ((2*n/r : ℕ) : ℝ) * A := by
  let f (x : (Polynomial 𝕂)) := ‖(∑ p ∈ I, weight M L a b ρ p x) -
    ∑ p ∈ I, weight M L a b (goodWeight ρ) p x‖
  have he := energy_monic S hS f
  apply he.ge.trans
  have hpos : (0 : ℝ) < S.card := by rw [monicBoxCard hS]; positivity
  apply (inv_mul_le_iff₀ hpos).mpr
  rw [← nsmul_eq_mul]
  exact sum_le_card_nsmul S f _ (fun x hx => cut_loss_at I ρ Wc.nonneg (Wc.amp x hx) (Wc.bad x hx))

end Chowla02

namespace Chowla02
open Finset Polynomial

variable {n d e r k : ℕ} {M L a b : (Polynomial 𝕂)}
variable {I S : Finset (Polynomial 𝕂)} {J : Finset (MonPair 𝕂)} {c : (Polynomial 𝕂) → (MonPair 𝕂) → ℂ}

theorem axis_estimate_of_mixture
    (H : Window n d e r) (hr : 6*k + 3 ≤ r)
    [Fintype (Polynomial.degreeLT 𝕂 (n-d-e))]
    (hS : ∀ x, x ∈ S ↔ Monic x ∧ x.natDegree = n-d-e)
    (mu : (Polynomial 𝕂) → ℤ) (ψ : (Polynomial 𝕂) → ℂ) (B : Finset (Polynomial 𝕂))
    (hi : ∀ p ∈ I, p.Monic ∧ p.natDegree = r)
    (hB : B.Nonempty) (hz : ∀ z ∈ B, z.degree < Window.m n d e r)
    {A α ε : ℝ} (wc : BoxControl n r S I M L a b (pairMixture J c) A)
    (hc : ∑ p ∈ I, ∑ z ∈ J, c p z = 1)
    (hdual : ∀ χ : AddChar (Polynomial.degreeLT 𝕂 (n-d-e)) ℂ,
      (∃ q : (Polynomial 𝕂), q ≠ 0 ∧ q.natDegree ≤ 6*k ∧ ∀ x : Polynomial.degreeLT 𝕂 (n-d-e),
        (∃ v : (Polynomial 𝕂), v.degree < dualLength r (Window.m n d e r) k ∧ x.val = q*v) → χ x = 1) →
      ‖∑ p ∈ I, ∑ z ∈ J, c p z * dualRemainder p M L a b z χ‖ ≤ α)
    (hsave : (Fintype.card 𝕂 : ℝ)^(12*k+4) * (α + ((2*n/r : ℕ) : ℝ) * A)^2 +
        (Fintype.card 𝕂 : ℝ)^(r-k) * (I.card * A^2) ≤ ε^2)
    (hlocal : ∑ p ∈ I, ∑ x ∈ S, ‖weight M L a b (goodWeight (pairMixture J c)) p x‖ *
      ‖shortSum mu M L a b ψ B p x‖ ≤ (B.card : ℝ) * (S.card * ε)) :
    AxisEstimate (n-d-e) S mu M L a b ψ ε := by
  refine axis_estimate_from_spectrum H hr hS mu M L a b ψ I B hi hB hz _
    ?_ wc.energy hsave hlocal
  intro χ hχ
  exact mixture_truncate I J c hc M L a b _ χ (hdual χ hχ) (wc.loss hS)

end Chowla02

end PureThree
end


section
/-
SPDX-License-Identifier: Apache-2.0
Jet interpolation, box packing and torus sums.
Adapted for finite fields of characteristic three from the Goldbach-Proofs
contributors' F3ChowlaSmallSlopeLinearFormsAndGcdStripping proof.
-/

namespace PureThree
variable {𝕂 : Type} [Field 𝕂] [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3]

namespace Chowla02

open Finset

variable {X Y : Type*} {S : Finset X} {B : Finset Y}

end Chowla02

namespace Chowla02
open Polynomial Finset
open scoped Classical

variable {Q : (Polynomial 𝕂)}

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem jet_zero_iff_sq (hc : IsCoprime Q (derivative Q)) (f : (Polynomial 𝕂)) :
    Q ∣ f ∧ Q ∣ derivative f ↔ Q^2 ∣ f := by
  constructor
  · rintro ⟨⟨z, rfl⟩, hd⟩
    rw [derivative_mul] at hd
    have ht : Q ∣ derivative Q * z := by
      simpa only [add_sub_cancel_right] using dvd_sub hd (dvd_mul_right Q (derivative z))
    rw [sq]
    exact mul_dvd_mul (dvd_refl Q) (hc.dvd_of_dvd_mul_left ht)
  · rintro ⟨z, rfl⟩
    rw [sq, mul_assoc]
    refine ⟨dvd_mul_right _ _, ?_⟩
    rw [derivative_mul]
    exact dvd_add ((dvd_mul_right Q z).mul_left _) (dvd_mul_right Q _)

abbrev JetSpace (Q : (Polynomial 𝕂)) := Polynomial.degreeLT 𝕂 Q.natDegree × Polynomial.degreeLT 𝕂 Q.natDegree

noncomputable def oneJet (hQ : Q.Monic) : (Polynomial 𝕂) →ₗ[𝕂] JetSpace Q :=
  (residue3 hQ).prod ((residue3 hQ).comp derivative)

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem oneJet_zero_iff (hQ : Q.Monic) (hc : IsCoprime Q (derivative Q)) (f : (Polynomial 𝕂)) :
    oneJet hQ f = 0 ↔ Q^2 ∣ f := by
  change (residue3 hQ f, residue3 hQ (derivative f)) = ((0,0) : JetSpace Q) ↔ _
  rw [Prod.ext_iff, ← jet_zero_iff_sq hc f]
  exact and_congr (residue3_zero hQ _) (residue3_zero hQ _)

theorem oneJet_inj (hQ : Q.Monic) (hc : IsCoprime Q (derivative Q))
    {m : ℕ} (hm : m ≤ 2*Q.natDegree) :
    Function.Injective (fun x : Polynomial.degreeLT 𝕂 m => oneJet hQ x.val) := by
  intro x y he
  have hd : Q^2 ∣ x.val - y.val :=
    (oneJet_zero_iff hQ hc _).mp (by rw [map_sub, sub_eq_zero]; exact he)
  apply Subtype.ext
  apply sub_eq_zero.mp
  by_contra hn
  have hlow := natDegree_le_of_dvd hd hn
  rw [natDegree_pow] at hlow
  have hhi := (natDegree_lt_iff_degree_lt hn).mpr
    (mem_degreeLT.mp ((degreeLT 𝕂 m).sub_mem x.property y.property))
  omega

end Chowla02

namespace Chowla02
open Polynomial

variable {m n : ℕ} {Q : (Polynomial 𝕂)}

end Chowla02

namespace Chowla02
open Polynomial

omit [Fintype 𝕂] [DecidableEq 𝕂] in
theorem pack3_injective {a b c a' b' c' : (Polynomial 𝕂)} (h : pack3 a b c = pack3 a' b' c') :
    a = a' ∧ b = b' ∧ c = c' := by
  have dcube (z : (Polynomial 𝕂)) : derivative (z ^ 3) = 0 := by
    rw [derivative_pow, CharP.cast_eq_zero 𝕂 3, map_zero, zero_mul, zero_mul]
  have dx2 : derivative ((X : (Polynomial 𝕂)) ^ 2) = -X := by
    rw [derivative_sq, derivative_X, mul_one, two_eq 𝕂,
      map_neg, map_one, neg_one_mul]
  have diff (u v w : (Polynomial 𝕂)) : derivative (pack3 u v w) = v ^ 3 - X * w ^ 3 := by
    simp [pack3, derivative_mul, dcube, dx2, sub_eq_add_neg]
  have h₁ := congrArg derivative h
  rw [diff, diff] at h₁
  have h₂ := congrArg derivative h₁
  simp only [map_sub, dcube, derivative_mul, derivative_X, one_mul, mul_zero, add_zero,
    zero_sub, neg_inj] at h₂
  have hc : c = c' := frobenius_inj (Polynomial 𝕂) 3 h₂
  subst c'
  have hb : b = b' := frobenius_inj (Polynomial 𝕂) 3 (sub_left_inj.mp h₁)
  subst b'
  unfold pack3 at h
  exact ⟨frobenius_inj (Polynomial 𝕂) 3 (add_right_cancel (add_right_cancel h)), rfl, rfl⟩

omit [Fintype 𝕂] [CharP 𝕂 3] in
theorem pack3_mem {m : ℕ} (a b c : Polynomial.degreeLT 𝕂 m) :
    pack3 a.val b.val c.val ∈ Polynomial.degreeLT 𝕂 (3*m) := by
  have hterm (i : ℕ) (hi : i < 3) (z : Polynomial.degreeLT 𝕂 m) :
      (X : (Polynomial 𝕂)) ^ i * z.val ^ 3 ∈ Polynomial.degreeLT 𝕂 (3*m) := by
    by_cases hz : z.val = 0
    · simp only [hz, zero_pow (by decide : 3 ≠ 0), mul_zero]
      exact (Polynomial.degreeLT 𝕂 _).zero_mem
    have hd : z.val.natDegree < m :=
      (natDegree_lt_iff_degree_lt hz).mpr (mem_degreeLT.mp z.property)
    apply mem_degreeLT.mpr
    apply (natDegree_lt_iff_degree_lt (mul_ne_zero (pow_ne_zero i X_ne_zero)
      (pow_ne_zero 3 hz))).mp
    refine natDegree_mul_le.trans_lt ?_
    rw [natDegree_X_pow]
    have hp : (z.val ^ 3).natDegree ≤ 3 * z.val.natDegree := natDegree_pow_le
    omega
  unfold pack3
  refine (Polynomial.degreeLT 𝕂 _).add_mem ((Polynomial.degreeLT 𝕂 _).add_mem ?_ ?_) (hterm 2 (by decide) c)
  · simpa only [pow_zero, one_mul] using hterm 0 (by decide) a
  · simpa only [pow_one] using hterm 1 (by decide) b

noncomputable def pack3_box (m : ℕ) (b : Fin 3 → Polynomial.degreeLT 𝕂 m) : Polynomial.degreeLT 𝕂 (3*m) :=
  ⟨pack3 (b 0).val (b 1).val (b 2).val, pack3_mem (b 0) (b 1) (b 2)⟩

theorem pack3_box_bijective (m : ℕ) : Function.Bijective (pack3_box (𝕂 := 𝕂) m) := by
  let _ := boxFintype (𝕂 := 𝕂) m
  let _ := boxFintype (𝕂 := 𝕂) (3*m)
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro a b h
    obtain ⟨h₀, h₁, h₂⟩ := pack3_injective (a := (a 0).val) (b := (a 1).val)
      (c := (a 2).val) (a' := (b 0).val) (b' := (b 1).val) (c' := (b 2).val)
      (congrArg Subtype.val h)
    funext i
    fin_cases i
    · exact Subtype.ext h₀
    · exact Subtype.ext h₁
    · exact Subtype.ext h₂
  · rw [Fintype.card_fun, Fintype.card_fin, degreeLT_card_three, degreeLT_card_three,
      ← pow_mul, mul_comm m 3]

theorem pack3_box_surj (m : ℕ) (f : Polynomial.degreeLT 𝕂 (3*m)) :
    ∃ b : Fin 3 → Polynomial.degreeLT 𝕂 m, pack3 (b 0).val (b 1).val (b 2).val = f.val := by
  obtain ⟨b, hb⟩ := (pack3_box_bijective (𝕂 := 𝕂) m).2 f
  exact ⟨b, congrArg Subtype.val hb⟩

end Chowla02

namespace Chowla02

open Finset
open scoped Classical

variable {G H : Type} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]

theorem coeffHat_inverse (f : H → ℂ) (y : H) :
    f y = ∑ η : AddChar H ℂ, η y * coeffHat f (-η) := by
  have hc : (Fintype.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  symm
  calc
    _ = (Fintype.card H : ℂ)⁻¹ * ∑ η : AddChar H ℂ, ∑ z : H, η (y - z) * f z := by
      rw [mul_sum]
      refine sum_congr rfl fun η _ => ?_
      rw [coeffHat, mul_left_comm]
      simp only [mul_sum, sub_eq_add_neg, AddChar.neg_apply, η.map_add_eq_mul, mul_assoc]
    _ = f y := by
      rw [sum_comm]
      simp_rw [← sum_mul, AddChar.sum_apply_eq_ite, sub_eq_zero]
      rw [sum_eq_single y]
      · rw [ite_eq_left rfl, inv_mul_cancel_left₀ hc]
      · intro z _ hz
        simp [Ne.symm hz]
      · intro hy
        exact (hy (mem_univ y)).elim

end Chowla02

namespace Chowla02
open Polynomial Finset
open scoped Classical

variable {Q : (Polynomial 𝕂)} {m n : ℕ} [Fintype (Polynomial.degreeLT 𝕂 Q.natDegree)]

end Chowla02

namespace Chowla02
open Finset CubicJet

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

end Chowla02

namespace Chowla02
open Polynomial Finset
open scoped Classical

variable {A B : (Polynomial 𝕂)}

variable [Fintype (Polynomial.degreeLT 𝕂 A.natDegree)] [Fintype (Polynomial.degreeLT 𝕂 B.natDegree)]

end Chowla02

namespace Chowla02

end Chowla02

namespace Chowla02
open Finset CubicJet
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

end Chowla02

namespace Chowla02
open Polynomial Finset CubicJet

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

noncomputable def lineMode (ψ : AddChar K ℂ) (z k α β : K) : ℂ :=
  ∑ b ∈ nz K, ∑ c ∈ nz K, ∑ d : K, ψ (z*c/(-(c*b))^2 + k*b + α*c + β*d)

theorem lineMode_bound [CharP K 3] (ψ : AddChar K ℂ) (hp : ψ ≠ 1)
    (z k α β : K) (hz : z ≠ 0) :
    ‖lineMode ψ z k α β‖ ≤ 4 * (Fintype.card K : ℝ)^2 := by
  classical
  by_cases hb : β = 0
  · have he : lineMode ψ z k α β = Fintype.card K *
        ∑ b ∈ nz K, ∑ c ∈ nz K, ψ (z/(b^2*c) + k*b + α*c) := by
      rw [lineMode, mul_sum]
      refine sum_congr rfl fun b h₁ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun c h₂ => ?_
      have hbc : b ≠ 0 := (mem_filter.mp h₁).2
      have hcc : c ≠ 0 := (mem_filter.mp h₂).2
      have hd : z*c/(-(c*b))^2 = z/(b^2*c) := by field_simp
      rw [hd, hb]
      simp only [zero_mul, add_zero, sum_const, card_univ, nsmul_eq_mul]
    rw [he, norm_mul, Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_left (torus_uniform ψ hp z k α hz)
      (Nat.cast_nonneg _)).trans_eq (by ring)
  have hv : ∑ d : K, ψ (β*d) = 0 := by
    have hψ : ψ ≠ 0 := hp
    exact (Equiv.sum_comp (Equiv.mulLeft₀ β hb) ψ).trans
      ((AddChar.sum_eq_ite ψ).trans (ite_eq_right hψ))
  have he : lineMode ψ z k α β = 0 := by
    unfold lineMode
    refine sum_eq_zero fun b _ => sum_eq_zero fun c _ => ?_
    simp only [AddChar.map_add_eq_mul, ← mul_sum, hv, mul_zero]
  rw [he, norm_zero]
  positivity

end Chowla02

end PureThree
end
