import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleSignBStatements
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleSignBBerlekamp
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleSignBPowerful

/- SignBFibreBase -/
section
/-
Adapted from Zach Conn, char2-chowla-twin-primes, db019c0,
lean/New/Algebra/FourPowerFibre.lean. Copyright (c) 2026 Zach Conn, Apache-2.0.
For the source notices see SignBStatements.lean. License in the repository LICENSE.
Reorganized for this project with explicit dependencies and resource limits,
and updated for the pinned compiler and library.
-/

/-!
# Four-Power Fibres, Infinity Residue Stability, Char-2 Pole-Order-1 Cube Law, and `M`-Twisted Freezing

Develops the characteristic-2 algebraic engine on four-power fibres `f_w = r + fourPowComp w`
(for Chowla) and `M`-twisted four-power fibres `f_w = r + M * fourPowComp w` (for Twin Primes):

1. **§1. Four-Power Composition & Hasse-Derivative Invariance**:
   `fourPowComp w := (w.comp (X ^ 2)) ^ 2`, its coefficient, degree, ring-homomorphism, and
   `oddPart`/`evenPart` laws, together with vanishing of its 1st, 2nd, and 3rd Hasse derivatives.
2. **§2. Infinity Residue Stability & Even/Odd `n` Freezing**:
   `resInfty_sub_eq_zero_of_degree` (`resInfty_eq_of_degree_diff`) and its odd-`n` constancy
   (`resInfty_N12_const_odd`) and even-`n` top-`(g + 1)` freezing (`resInfty_N12_const_even`).
3. **§3. Exact Char-2 Lucas Pole-Order-1 Cube Law at Simple Roots of `B(u) = 0`**:
   Sub-fibre freezing at `R(T^2)^2` (`resInfty_R_const_on_subfibre`), exact local Taylor mod `z^4`
   cube law (`resInfty_S_eq_sum_simple_poles`), and the master untwisted sub-fibre freezing
   theorem (`moebius_fourPower_subfibre_eq_psi2`).
4. **§4. Universal `M`-Twisted Modular-Inverse Mimicry & `W₂`-Shift / `W₃`-Norm Freezing**:
   Coprimality `isCoprime_Q_good_M`, the exact Wronskian shift `W2_shift_fourPowComp`, the
   master `M`-twisted sub-fibre freezing theorem (`moebius_M_twisted_subfibre_eq_psi2`), and the
   Route (a) even-`m` split helper (`even_deg_split_odd`).
-/


namespace ChowlaAndTwinPrimeOverFqT

open Polynomial UniqueFactorizationMonoid
open scoped Polynomial

/-! ## §1. Four-Power Composition & Hasse-Derivative Invariance -/

section FourPowerComp

variable {F : Type*} [Field F]

set_option maxHeartbeats 4000000 in
/-- `evenPart (p.comp (X ^ 2)) = p` over any field. -/
@[simp]
lemma evenPart_comp_X_sq (p : F[X]) : evenPart (p.comp (X ^ 2)) = p := by
  ext j
  rw [coeff_evenPart, coeff_comp_X_sq]
  have he : Even (2 * j) := ⟨j, by omega⟩
  simp [he]

set_option maxHeartbeats 4000000 in
/-- `oddPart (p.comp (X ^ 2)) = 0` over any field. -/
@[simp]
lemma oddPart_comp_X_sq (p : F[X]) : oddPart (p.comp (X ^ 2)) = 0 := by
  ext j
  rw [coeff_oddPart, coeff_comp_X_sq, Polynomial.coeff_zero]
  have ho : ¬ Even (2 * j + 1) := by
    rintro ⟨m, hm⟩
    omega
  simp [ho]

set_option maxHeartbeats 4000000 in
/-- `p ↦ p.comp (X ^ 2)` is injective. -/
lemma comp_X_sq_injective : Function.Injective (fun p : F[X] ↦ p.comp (X ^ 2)) := by
  intro p q h
  have := congrArg evenPart h
  simpa using this

set_option maxHeartbeats 4000000 in
/-- `natDegree` of `p.comp (X ^ 2)` is `2 * p.natDegree`. -/
lemma natDegree_comp_X_sq (p : F[X]) : (p.comp (X ^ 2)).natDegree = 2 * p.natDegree := by
  rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_pow, mul_comm]

set_option maxHeartbeats 4000000 in
/-- `leadingCoeff` of `p.comp (X ^ 2)` equals `p.leadingCoeff`. -/
lemma leadingCoeff_comp_X_sq (p : F[X]) : (p.comp (X ^ 2)).leadingCoeff = p.leadingCoeff := by
  by_cases hp : p = 0
  · simp [hp]
  · rw [Polynomial.leadingCoeff, natDegree_comp_X_sq, coeff_comp_X_sq]
    have he : Even (2 * p.natDegree) := ⟨p.natDegree, by omega⟩
    have hdiv : 2 * p.natDegree / 2 = p.natDegree := by omega
    rw [ite_eq_left he, hdiv]
    rfl

set_option maxHeartbeats 4000000 in
lemma monic_comp_X_sq {p : F[X]} (hp : p.Monic) : (p.comp (X ^ 2)).Monic := by
  rw [Polynomial.Monic, leadingCoeff_comp_X_sq, hp.leadingCoeff]

/-- The four-power composition `w ↦ w(T^2)^2`. In characteristic 2, this equals
`∑_j w_j^2 T^{4j}`. -/
noncomputable def fourPowComp (w : F[X]) : F[X] :=
  (w.comp (X ^ 2)) ^ 2

set_option maxHeartbeats 4000000 in
@[simp]
lemma fourPowComp_zero : fourPowComp (0 : F[X]) = 0 := by
  simp [fourPowComp]

set_option maxHeartbeats 4000000 in
@[simp]
lemma fourPowComp_one : fourPowComp (1 : F[X]) = 1 := by
  simp [fourPowComp]

set_option maxHeartbeats 4000000 in
lemma fourPowComp_mul (w₁ w₂ : F[X]) :
    fourPowComp (w₁ * w₂) = fourPowComp w₁ * fourPowComp w₂ := by
  unfold fourPowComp
  rw [Polynomial.mul_comp, mul_pow]

set_option maxHeartbeats 4000000 in
lemma fourPowComp_eq_comp_sq (w : F[X]) :
    fourPowComp w = (w ^ 2).comp (X ^ 2) := by
  unfold fourPowComp
  rw [sq (w.comp _), sq w, Polynomial.mul_comp]

set_option maxHeartbeats 4000000 in
lemma fourPowComp_eq_zero_iff (w : F[X]) : fourPowComp w = 0 ↔ w = 0 := by
  constructor
  · intro h
    unfold fourPowComp at h
    have h1 : w.comp (X ^ 2) = 0 := by
      rw [sq, mul_eq_zero, or_self] at h
      exact h
    exact comp_X_sq_injective (by simpa using h1)
  · rintro rfl
    exact fourPowComp_zero

set_option maxHeartbeats 4000000 in
lemma natDegree_fourPowComp (w : F[X]) : (fourPowComp w).natDegree = 4 * w.natDegree := by
  unfold fourPowComp
  rw [Polynomial.natDegree_pow, natDegree_comp_X_sq]
  ring

set_option maxHeartbeats 4000000 in
lemma degree_fourPowComp (w : F[X]) (hw : w ≠ 0) :
    (fourPowComp w).degree = ((4 * w.natDegree : ℕ) : WithBot ℕ) := by
  have hne : fourPowComp w ≠ 0 := by rwa [ne_eq, fourPowComp_eq_zero_iff]
  rw [Polynomial.degree_eq_natDegree hne, natDegree_fourPowComp]

set_option maxHeartbeats 4000000 in
lemma degree_fourPowComp_lt {D : ℕ} {w : F[X]} (hw : w.degree < (D : ℕ)) :
    (fourPowComp w).degree < ((4 * D : ℕ) : WithBot ℕ) := by
  by_cases h0 : w = 0
  · simp only [h0, fourPowComp_zero, Polynomial.degree_zero]
    exact WithBot.bot_lt_coe _
  · rw [degree_fourPowComp w h0]
    rw [Polynomial.degree_eq_natDegree h0] at hw
    have hlt : w.natDegree < D := by exact_mod_cast hw
    have h4 : 4 * w.natDegree < 4 * D := by omega
    exact_mod_cast h4

set_option maxHeartbeats 4000000 in
lemma eval₂_fourPowComp {L : Type*} [CommRing L] (ι : F →+* L) (w : F[X]) (t : L) :
    (fourPowComp w).eval₂ ι t = (w.eval₂ ι (t ^ 2)) ^ 2 := by
  unfold fourPowComp
  rw [Polynomial.eval₂_pow, Polynomial.eval₂_comp]
  simp

variable [CharP F 2]

set_option maxHeartbeats 4000000 in
/-- In characteristic 2, the square of a polynomial has coefficients `(p.coeff (k/2))^2` at even
indices and `0` at odd indices. -/
lemma coeff_sq_char2 (p : F[X]) (k : ℕ) :
    (p ^ 2).coeff k = if Even k then (p.coeff (k / 2)) ^ 2 else 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [CharTwo.add_sq, Polynomial.coeff_add, hp, hq]
    split_ifs
    · rw [Polynomial.coeff_add, CharTwo.add_sq]
    · simp
  | monomial n a =>
    rw [sq, Polynomial.monomial_mul_monomial, Polynomial.coeff_monomial, Finsupp.single_apply, ← sq]
    split_ifs with h1 h2 h3
    · subst h1
      have hdiv : (n + n) / 2 = n := by omega
      simp [hdiv]
    · exfalso
      exact h2 ⟨n, h1.symm⟩
    · rcases h3 with ⟨m, rfl⟩
      have hne : n ≠ m := by omega
      have hdiv : (m + m) / 2 = m := by omega
      simp [hdiv, Polynomial.coeff_monomial, hne]
    · rfl

set_option maxHeartbeats 4000000 in
/-- In characteristic 2, `p ^ 2 = (evenPart (p ^ 2)).comp (X ^ 2)`. -/
lemma sq_eq_evenPart_comp_X_sq (p : F[X]) : p ^ 2 = (evenPart (p ^ 2)).comp (X ^ 2) := by
  ext k
  rw [coeff_sq_char2, coeff_comp_X_sq]
  split_ifs with hk
  · rw [coeff_evenPart, coeff_sq_char2]
    have he : Even (2 * (k / 2)) := ⟨k / 2, by omega⟩
    have hdiv : 2 * (k / 2) / 2 = k / 2 := by omega
    simp [he, hdiv]
  · rfl

set_option maxHeartbeats 4000000 in
lemma fourPowComp_add (w₁ w₂ : F[X]) :
    fourPowComp (w₁ + w₂) = fourPowComp w₁ + fourPowComp w₂ := by
  unfold fourPowComp
  rw [Polynomial.add_comp, CharTwo.add_sq]

set_option maxHeartbeats 4000000 in
lemma fourPowComp_sub (w₁ w₂ : F[X]) :
    fourPowComp (w₁ - w₂) = fourPowComp w₁ - fourPowComp w₂ := by
  rw [CharTwo.sub_eq_add, CharTwo.sub_eq_add, fourPowComp_add]

set_option maxHeartbeats 4000000 in
lemma coeff_fourPowComp (w : F[X]) (k : ℕ) :
    (fourPowComp w).coeff k = if 4 ∣ k then (w.coeff (k / 4)) ^ 2 else 0 := by
  rw [fourPowComp_eq_comp_sq, coeff_comp_X_sq]
  by_cases h4 : 4 ∣ k
  · rcases h4 with ⟨j, rfl⟩
    have he1 : Even (4 * j) := ⟨2 * j, by omega⟩
    have he2 : Even (4 * j / 2) := ⟨j, by omega⟩
    have hdiv : 4 * j / 2 / 2 = j := by omega
    have hdiv4 : 4 * j / 4 = j := by omega
    have hdvd : 4 ∣ 4 * j := ⟨j, rfl⟩
    simp [he1, he2, hdiv, hdiv4, hdvd, coeff_sq_char2]
  · simp only [h4, ↓reduceIte]
    split_ifs with he
    · rw [coeff_sq_char2]
      have hne2 : ¬ Even (k / 2) := by
        rintro ⟨m, hm⟩
        rcases he with ⟨j, rfl⟩
        apply h4
        refine ⟨m, ?_⟩
        omega
      simp [hne2]
    · rfl

set_option maxHeartbeats 4000000 in
@[simp]
lemma coeff_fourPowComp_four_mul (w : F[X]) (j : ℕ) :
    (fourPowComp w).coeff (4 * j) = (w.coeff j) ^ 2 := by
  rw [coeff_fourPowComp]
  have hdvd : 4 ∣ 4 * j := ⟨j, rfl⟩
  have hdiv : 4 * j / 4 = j := by omega
  simp [hdvd, hdiv]

set_option maxHeartbeats 4000000 in
lemma coeff_fourPowComp_of_not_dvd (w : F[X]) {k : ℕ} (hk : ¬ 4 ∣ k) :
    (fourPowComp w).coeff k = 0 := by
  rw [coeff_fourPowComp]
  simp [hk]

set_option maxHeartbeats 4000000 in
/-- In characteristic 2, `C(4*j, k) = 0` for `k = 1, 2, 3`. -/
private lemma cast_choose_four_mul_eq_zero (j : ℕ) {k : ℕ} (hk : k = 1 ∨ k = 2 ∨ k = 3) :
    ((Nat.choose (4 * j) k : ℕ) : F) = 0 := by
  rw [CharP.cast_eq_zero_iff F 2]
  rcases hk with rfl | rfl | rfl
  · rw [Nat.choose_one_right]
    exact ⟨2 * j, by omega⟩
  · rw [Nat.choose_two_right]
    rcases j with _ | j
    · simp
    · refine ⟨(j + 1) * (4 * (j + 1) - 1), ?_⟩
      have : 4 * (j + 1) * (4 * (j + 1) - 1) = 2 * (2 * ((j + 1) * (4 * (j + 1) - 1))) := by ring
      omega
  · rcases j with _ | j
    · simp
    · have hmul : Nat.choose (4 * (j + 1)) 3 * Nat.factorial 3 =
          4 * (j + 1) * (4 * (j + 1) - 1) * (4 * (j + 1) - 2) := by
        have h1 := Nat.descFactorial_eq_factorial_mul_choose (4 * (j + 1)) 3
        simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one, Nat.sub_zero] at h1
        linarith
      have hfac : Nat.factorial 3 = 6 := by decide
      rw [hfac] at hmul
      have h8 : 8 ∣ 4 * (j + 1) * (4 * (j + 1) - 1) * (4 * (j + 1) - 2) := by
        refine ⟨(j + 1) * (4 * (j + 1) - 1) * (2 * (j + 1) - 1), ?_⟩
        have hsub : 4 * (j + 1) - 2 = 2 * (2 * (j + 1) - 1) := by omega
        rw [hsub]
        ring
      rw [← hmul] at h8
      rcases h8 with ⟨m, hm⟩
      exact ⟨2 * m - Nat.choose (4 * (j + 1)) 3, by omega⟩

set_option maxHeartbeats 4000000 in
/-- Any polynomial supported on degrees divisible by `4` has vanishing 1st, 2nd, and 3rd
Hasse derivatives in characteristic 2. -/
lemma hasseDeriv_eq_zero_of_four_dvd_support {p : F[X]}
    (hp : ∀ m, ¬ 4 ∣ m → p.coeff m = 0) {k : ℕ} (hk : k = 1 ∨ k = 2 ∨ k = 3) :
    Polynomial.hasseDeriv k p = 0 := by
  ext m
  rw [Polynomial.hasseDeriv_coeff, Polynomial.coeff_zero]
  by_cases h4 : 4 ∣ m + k
  · rcases h4 with ⟨j, hj⟩
    rw [hj, cast_choose_four_mul_eq_zero j hk, zero_mul]
  · rw [hp (m + k) h4, mul_zero]

set_option maxHeartbeats 4000000 in
@[simp]
lemma hasseDeriv_one_fourPowComp (w : F[X]) :
    Polynomial.hasseDeriv 1 (fourPowComp w) = 0 :=
  hasseDeriv_eq_zero_of_four_dvd_support (fun _ hk ↦ coeff_fourPowComp_of_not_dvd w hk) (Or.inl rfl)

set_option maxHeartbeats 4000000 in
@[simp]
lemma hasseDeriv_two_fourPowComp (w : F[X]) :
    Polynomial.hasseDeriv 2 (fourPowComp w) = 0 :=
  hasseDeriv_eq_zero_of_four_dvd_support (fun _ hk ↦ coeff_fourPowComp_of_not_dvd w hk)
    (Or.inr (Or.inl rfl))

set_option maxHeartbeats 4000000 in
@[simp]
lemma hasseDeriv_three_fourPowComp (w : F[X]) :
    Polynomial.hasseDeriv 3 (fourPowComp w) = 0 :=
  hasseDeriv_eq_zero_of_four_dvd_support (fun _ hk ↦ coeff_fourPowComp_of_not_dvd w hk)
    (Or.inr (Or.inr rfl))

set_option maxHeartbeats 4000000 in
/-- In characteristic 2, `M ^ 4` is supported on degrees divisible by `4`, so its 1st, 2nd, and
3rd Hasse derivatives vanish. -/
lemma coeff_pow_four_of_not_dvd (M : F[X]) {k : ℕ} (hk : ¬ 4 ∣ k) : (M ^ 4).coeff k = 0 := by
  have h4 : M ^ 4 = (M ^ 2) ^ 2 := by ring
  rw [h4, coeff_sq_char2]
  split_ifs with he
  · rw [coeff_sq_char2]
    have hne2 : ¬ Even (k / 2) := by
      rintro ⟨m, hm⟩
      rcases he with ⟨j, rfl⟩
      exact hk ⟨m, by omega⟩
    simp [hne2]
  · rfl

set_option maxHeartbeats 4000000 in
lemma hasseDeriv_pow_four_eq_zero (M : F[X]) {k : ℕ} (hk : k = 1 ∨ k = 2 ∨ k = 3) :
    Polynomial.hasseDeriv k (M ^ 4) = 0 :=
  hasseDeriv_eq_zero_of_four_dvd_support (fun _ h ↦ coeff_pow_four_of_not_dvd M h) hk

omit [CharP F 2] in
set_option maxHeartbeats 4000000 in
@[simp]
lemma oddPart_add_fourPowComp (r w : F[X]) : oddPart (r + fourPowComp w) = oddPart r := by
  rw [oddPart_add, fourPowComp_eq_comp_sq, oddPart_comp_X_sq, add_zero]

omit [CharP F 2] in
set_option maxHeartbeats 4000000 in
@[simp]
lemma evenPart_add_fourPowComp (r w : F[X]) : evenPart (r + fourPowComp w) = evenPart r + w ^ 2 := by
  rw [evenPart_add, fourPowComp_eq_comp_sq, evenPart_comp_X_sq]

set_option maxHeartbeats 4000000 in
@[simp]
lemma hasseDeriv_one_add_fourPowComp (r w : F[X]) :
    Polynomial.hasseDeriv 1 (r + fourPowComp w) = Polynomial.hasseDeriv 1 r := by
  rw [map_add, hasseDeriv_one_fourPowComp, add_zero]

set_option maxHeartbeats 4000000 in
@[simp]
lemma hasseDeriv_two_add_fourPowComp (r w : F[X]) :
    Polynomial.hasseDeriv 2 (r + fourPowComp w) = Polynomial.hasseDeriv 2 r := by
  rw [map_add, hasseDeriv_two_fourPowComp, add_zero]

set_option maxHeartbeats 4000000 in
@[simp]
lemma hasseDeriv_three_add_fourPowComp (r w : F[X]) :
    Polynomial.hasseDeriv 3 (r + fourPowComp w) = Polynomial.hasseDeriv 3 r := by
  rw [map_add, hasseDeriv_three_fourPowComp, add_zero]

set_option maxHeartbeats 4000000 in
/-- In characteristic 2, `hasseDeriv 2 (B(X^2)) = (derivative B)(X^2)`. -/
lemma hasseDeriv_two_comp_X_sq (B : F[X]) :
    Polynomial.hasseDeriv 2 (B.comp (X ^ 2)) = (Polynomial.derivative B).comp (X ^ 2) := by
  ext k
  rw [Polynomial.hasseDeriv_coeff, coeff_comp_X_sq, coeff_comp_X_sq]
  rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
  · have he1 : Even (2 * j) := ⟨j, by omega⟩
    have he2 : Even (2 * j + 2) := ⟨j + 1, by omega⟩
    have hdiv1 : 2 * j / 2 = j := by omega
    have hdiv2 : (2 * j + 2) / 2 = j + 1 := by omega
    simp only [he1, he2, ↓reduceIte, hdiv1, hdiv2, Polynomial.coeff_derivative]
    have hchoose : ((Nat.choose (2 * j + 2) 2 : ℕ) : F) = ((j + 1 : ℕ) : F) := by
      have hval : Nat.choose (2 * j + 2) 2 = (j + 1) * (2 * j + 1) := by
        rw [Nat.choose_two_right]
        have : (2 * j + 2) * (2 * j + 2 - 1) = 2 * ((j + 1) * (2 * j + 1)) := by
          have : 2 * j + 2 - 1 = 2 * j + 1 := by omega
          rw [this]
          ring
        omega
      have hodd : ((2 * j + 1 : ℕ) : F) = 1 := by
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
          CharTwo.two_eq_zero, zero_mul, zero_add]
      rw [hval, Nat.cast_mul, hodd, mul_one]
    rw [hchoose, mul_comm]
    simp [Nat.cast_add]
  · have ho1 : ¬ Even (2 * j + 1) := by
      rintro ⟨m, hm⟩
      omega
    have ho2 : ¬ Even (2 * j + 1 + 2) := by
      rintro ⟨m, hm⟩
      omega
    simp [ho1, ho2]

omit [CharP F 2] in
set_option maxHeartbeats 4000000 in
/-- Composition identity for `hasseDeriv k (hasseDeriv l p)`. -/
lemma hasseDeriv_comp_apply (k l : ℕ) (p : F[X]) :
    Polynomial.hasseDeriv k (Polynomial.hasseDeriv l p) =
      C ((Nat.choose (k + l) k : ℕ) : F) * Polynomial.hasseDeriv (k + l) p := by
  have h := congrArg (fun f ↦ f p) (Polynomial.hasseDeriv_comp (R := F) k l)
  rw [LinearMap.comp_apply, LinearMap.smul_apply, nsmul_eq_mul, ← Polynomial.C_eq_natCast] at h
  exact h

set_option maxHeartbeats 4000000 in
/-- In characteristic 2, `hasseDeriv 3 r = (derivative (oddPart r))(X^2)`. -/
lemma hasseDeriv_three_eq_derivative_oddPart_comp_sq (r : F[X]) :
    Polynomial.hasseDeriv 3 r = (Polynomial.derivative (oddPart r)).comp (X ^ 2) := by
  have hcomp : Polynomial.hasseDeriv 2 (Polynomial.hasseDeriv 1 r) =
      Polynomial.hasseDeriv 3 r := by
    rw [hasseDeriv_comp_apply 2 1 r]
    have h3 : ((Nat.choose 3 2 : ℕ) : F) = 1 := by
      rw [show Nat.choose 3 2 = 3 by decide]
      have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
      change ((2 + 1 : ℕ) : F) = 1
      rw [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, h2, zero_add]
    rw [h3, map_one, one_mul]
  rw [← hcomp, Polynomial.hasseDeriv_one, derivative_eq_oddPart_comp_sq, hasseDeriv_two_comp_X_sq]

end FourPowerComp

/-! ## §2. Infinity Residue Stability & Even/Odd `n` Freezing -/

section ResInftyStability

variable {F : Type*} [Field F]

set_option maxHeartbeats 4000000 in
/-- Auxiliary top-coefficient extraction: if `deg u < deg A`, then
`(B * u).coeff (A.natDegree + B.natDegree - 1) = B.leadingCoeff * u.coeff (A.natDegree - 1)`
when `A.natDegree ≠ 0`. -/
private lemma coeff_mul_sub_one_of_degree_lt' {A B u : F[X]} (hA : A ≠ 0)
    (hu : u.degree < A.degree) (hdA : A.natDegree ≠ 0) :
    (B * u).coeff (A.natDegree + B.natDegree - 1) = B.leadingCoeff * u.coeff (A.natDegree - 1) := by
  rw [Polynomial.coeff_mul]
  have hmem : (B.natDegree, A.natDegree - 1) ∈
      Finset.antidiagonal (A.natDegree + B.natDegree - 1) := by
    rw [Finset.mem_antidiagonal]
    omega
  rw [Finset.sum_eq_single (B.natDegree, A.natDegree - 1)]
  · rw [Polynomial.coeff_natDegree]
  · intro p hp hne
    rw [Finset.mem_antidiagonal] at hp
    by_cases h1 : B.natDegree < p.1
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt h1, zero_mul]
    · have h2 : A.natDegree - 1 < p.2 := by
        by_contra hle
        apply hne
        ext <;> dsimp <;> omega
      have hu_coeff : u.coeff p.2 = 0 := by
        by_cases hu0 : u = 0
        · simp [hu0]
        · apply Polynomial.coeff_eq_zero_of_natDegree_lt
          rw [Polynomial.degree_eq_natDegree hu0, Polynomial.degree_eq_natDegree hA] at hu
          have hlt : u.natDegree < A.natDegree := WithBot.coe_lt_coe.mp hu
          omega
      rw [hu_coeff, mul_zero]
  · intro hnot
    exact absurd hmem hnot

set_option maxHeartbeats 4000000 in
/-- **Infinity Residue Stability**: if `Q₁, Q₂ ≠ 0` and either `P = 0`, `Q₁ = Q₂`, or
`deg P + deg (Q₁ - Q₂) + 2 ≤ deg Q₁ + deg Q₂`, then `resInfty P Q₁ = resInfty P Q₂`. -/
theorem resInfty_sub_eq_zero_of_degree {P Q₁ Q₂ : F[X]} (hQ₁ : Q₁ ≠ 0) (hQ₂ : Q₂ ≠ 0)
    (h : P = 0 ∨ Q₁ = Q₂ ∨ P.natDegree + (Q₁ - Q₂).natDegree + 2 ≤ Q₁.natDegree + Q₂.natDegree) :
    resInfty P Q₁ = resInfty P Q₂ := by
  rcases h with rfl | rfl | hdeg
  · simp
  · rfl
  · by_cases hP : P = 0
    · simp [hP]
    by_cases hQeq : Q₁ = Q₂
    · simp [hQeq]
    have hQ₁_pos : Q₁.natDegree ≠ 0 := by
      intro hd1
      have hQ₂_pos : 0 < Q₂.natDegree := by omega
      have hlt : Q₁.natDegree < Q₂.natDegree := by omega
      have hdiff_deg : (Q₁ - Q₂).natDegree = Q₂.natDegree := by
        rw [← neg_sub, Polynomial.natDegree_neg, Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt]
      omega
    have hQ₂_pos : Q₂.natDegree ≠ 0 := by
      intro hd2
      have hQ₁_pos' : 0 < Q₁.natDegree := by omega
      have hlt : Q₂.natDegree < Q₁.natDegree := by omega
      have hdiff_deg : (Q₁ - Q₂).natDegree = Q₁.natDegree :=
        Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt
      omega
    let q₁ := P / Q₁
    let r₁ := P % Q₁
    let q₂ := P / Q₂
    let r₂ := P % Q₂
    have hdiv₁ : Q₁ * q₁ + r₁ = P := EuclideanDomain.div_add_mod P Q₁
    have hdiv₂ : Q₂ * q₂ + r₂ = P := EuclideanDomain.div_add_mod P Q₂
    have hr₁_deg : r₁.degree < Q₁.degree := Polynomial.degree_mod_lt P hQ₁
    have hr₂_deg : r₂.degree < Q₂.degree := Polynomial.degree_mod_lt P hQ₂
    have hident : (q₂ - q₁) * (Q₁ * Q₂) = (r₁ * Q₂ - r₂ * Q₁) - P * (Q₂ - Q₁) := by
      linear_combination Q₁ * hdiv₂ - Q₂ * hdiv₁
    have hQ₁₂_ne : Q₁ * Q₂ ≠ 0 := mul_ne_zero hQ₁ hQ₂
    have hdeg_r₁Q₂ : (r₁ * Q₂).degree < (Q₁ * Q₂).degree := by
      by_cases hr₁0 : r₁ = 0
      · simp only [hr₁0, zero_mul, Polynomial.degree_zero]
        exact bot_lt_iff_ne_bot.mpr (Polynomial.degree_ne_bot.mpr hQ₁₂_ne)
      · rw [Polynomial.degree_mul, Polynomial.degree_mul]
        exact WithBot.add_lt_add_right (Polynomial.degree_ne_bot.mpr hQ₂) hr₁_deg
    have hdeg_r₂Q₁ : (r₂ * Q₁).degree < (Q₁ * Q₂).degree := by
      by_cases hr₂0 : r₂ = 0
      · simp only [hr₂0, zero_mul, Polynomial.degree_zero]
        exact bot_lt_iff_ne_bot.mpr (Polynomial.degree_ne_bot.mpr hQ₁₂_ne)
      · rw [Polynomial.degree_mul, Polynomial.degree_mul, add_comm Q₁.degree]
        exact WithBot.add_lt_add_right (Polynomial.degree_ne_bot.mpr hQ₁) hr₂_deg
    have hQdiff' : Q₂ - Q₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hQeq)
    have hdeg_PQdiff_nat : (P * (Q₂ - Q₁)).natDegree ≤ Q₁.natDegree + Q₂.natDegree - 2 := by
      rw [Polynomial.natDegree_mul hP hQdiff', ← neg_sub Q₁ Q₂, Polynomial.natDegree_neg]
      omega
    have hdeg_PQdiff : (P * (Q₂ - Q₁)).degree < (Q₁ * Q₂).degree := by
      rw [Polynomial.degree_eq_natDegree (mul_ne_zero hP hQdiff'),
        Polynomial.degree_eq_natDegree hQ₁₂_ne, Polynomial.natDegree_mul hQ₁ hQ₂]
      have hlt : (P * (Q₂ - Q₁)).natDegree < Q₁.natDegree + Q₂.natDegree := by omega
      exact_mod_cast hlt
    have hdeg_rhs : ((r₁ * Q₂ - r₂ * Q₁) - P * (Q₂ - Q₁)).degree < (Q₁ * Q₂).degree := by
      refine (Polynomial.degree_sub_le _ _).trans_lt (max_lt ?_ hdeg_PQdiff)
      exact (Polynomial.degree_sub_le _ _).trans_lt (max_lt hdeg_r₁Q₂ hdeg_r₂Q₁)
    have hq_eq : q₁ = q₂ := by
      by_contra hne
      have hsub_ne : q₂ - q₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
      have hge : (Q₁ * Q₂).degree ≤ ((q₂ - q₁) * (Q₁ * Q₂)).degree := by
        rw [Polynomial.degree_eq_natDegree hQ₁₂_ne,
          Polynomial.degree_eq_natDegree (mul_ne_zero hsub_ne hQ₁₂_ne),
          Polynomial.natDegree_mul hsub_ne hQ₁₂_ne]
        exact_mod_cast (Nat.le_add_left (Q₁ * Q₂).natDegree (q₂ - q₁).natDegree)
      rw [hident] at hge
      exact not_lt_of_ge hge hdeg_rhs
    have hr_eq : r₁ * Q₂ - r₂ * Q₁ = P * (Q₂ - Q₁) := by
      rw [hq_eq, sub_self, zero_mul] at hident
      exact sub_eq_zero.mp hident.symm
    have hcoeff0 : (r₁ * Q₂ - r₂ * Q₁).coeff (Q₁.natDegree + Q₂.natDegree - 1) = 0 := by
      rw [hr_eq]
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      omega
    rw [Polynomial.coeff_sub, mul_comm r₁ Q₂, mul_comm r₂ Q₁,
      coeff_mul_sub_one_of_degree_lt' hQ₁ hr₁_deg hQ₁_pos, add_comm Q₁.natDegree Q₂.natDegree,
      coeff_mul_sub_one_of_degree_lt' hQ₂ hr₂_deg hQ₂_pos, sub_eq_zero] at hcoeff0
    unfold resInfty
    simp only [hQ₁_pos, hQ₂_pos, ↓reduceIte]
    have hl₁ : Q₁.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ₁
    have hl₂ : Q₂.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ₂
    rw [div_eq_div_iff hl₁ hl₂]
    change r₁.coeff (Q₁.natDegree - 1) * Q₂.leadingCoeff = r₂.coeff (Q₂.natDegree - 1) * Q₁.leadingCoeff
    linear_combination hcoeff0

set_option maxHeartbeats 4000000 in
/-- Alias for `resInfty_sub_eq_zero_of_degree`. -/
lemma resInfty_eq_of_degree_diff {P Q₁ Q₂ : F[X]} (hQ₁ : Q₁ ≠ 0) (hQ₂ : Q₂ ≠ 0)
    (h : P = 0 ∨ Q₁ = Q₂ ∨ P.natDegree + (Q₁ - Q₂).natDegree + 2 ≤ Q₁.natDegree + Q₂.natDegree) :
    resInfty P Q₁ = resInfty P Q₂ :=
  resInfty_sub_eq_zero_of_degree hQ₁ hQ₂ h

set_option maxHeartbeats 4000000 in
/-- Canceling a common nonzero right factor inside `resInfty`. -/
lemma resInfty_mul_right_cancel {P Q C : F[X]} (hC : C ≠ 0) :
    resInfty (P * C) (Q * C) = resInfty P Q := by
  by_cases hQ : Q = 0
  · simp [hQ]
  by_cases hdQ : Q.natDegree = 0
  · have hQu : IsUnit Q := Polynomial.isUnit_iff_degree_eq_zero.mpr
      (by rw [Polynomial.degree_eq_natDegree hQ, hdQ]; rfl)
    obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp hQu
    have hQC_dvd : Q * C ∣ P * C := ⟨P * u, by linear_combination P * C * hu.symm⟩
    have hmod0 : (P * C) % (Q * C) = 0 := EuclideanDomain.mod_eq_zero.mpr hQC_dvd
    unfold resInfty
    simp [hdQ, hmod0]
  · have hmod : (P * C) % (Q * C) = (P % Q) * C := by
      have hdiv := EuclideanDomain.div_add_mod P Q
      have hdeg_lt : ((P % Q) * C).degree < (Q * C).degree := by
        by_cases hr0 : P % Q = 0
        · simp only [hr0, zero_mul, Polynomial.degree_zero]
          exact bot_lt_iff_ne_bot.mpr (Polynomial.degree_ne_bot.mpr (mul_ne_zero hQ hC))
        · rw [Polynomial.degree_mul, Polynomial.degree_mul]
          exact WithBot.add_lt_add_right (Polynomial.degree_ne_bot.mpr hC)
            (Polynomial.degree_mod_lt P hQ)
      have hdvd : Q * C ∣ P * C - (P % Q) * C := ⟨P / Q, by linear_combination C * hdiv.symm⟩
      have hsub0 : (P * C - (P % Q) * C) % (Q * C) = 0 := EuclideanDomain.mod_eq_zero.mpr hdvd
      rw [Polynomial.sub_mod, sub_eq_zero] at hsub0
      rw [hsub0, (Polynomial.mod_eq_self_iff (mul_ne_zero hQ hC)).mpr hdeg_lt]
    unfold resInfty
    have hdQC : Q.natDegree + C.natDegree ≠ 0 := by omega
    rw [Polynomial.natDegree_mul hQ hC, Polynomial.leadingCoeff_mul]
    simp only [hdQ, hdQC, ↓reduceIte, hmod]
    rw [mul_comm (P % Q) C, coeff_mul_sub_one_of_degree_lt' hQ (Polynomial.degree_mod_lt P hQ) hdQ]
    have hlC : C.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hC
    rw [mul_comm Q.leadingCoeff C.leadingCoeff, mul_div_mul_left _ _ hlC]

set_option maxHeartbeats 4000000 in
/-- `resInfty` commutes with field embeddings `ι : F →+* L`. -/
lemma resInfty_map {L : Type*} [Field L] (ι : F →+* L) (P Q : F[X]) :
    resInfty (P.map ι) (Q.map ι) = ι (resInfty P Q) := by
  by_cases hQ : Q = 0
  · simp [hQ]
  have hQmap : Q.map ι ≠ 0 := fun h0 ↦ hQ (Polynomial.map_injective ι ι.injective (by simpa using h0))
  have hmod : (P.map ι) % (Q.map ι) = (P % Q).map ι := by
    have hdiv := EuclideanDomain.div_add_mod P Q
    have hdeg_lt : ((P % Q).map ι).degree < (Q.map ι).degree := by
      rw [Polynomial.degree_map_eq_of_injective ι.injective,
        Polynomial.degree_map_eq_of_injective ι.injective]
      exact Polynomial.degree_mod_lt P hQ
    have hdvd : Q.map ι ∣ P.map ι - (P % Q).map ι := by
      refine ⟨(P / Q).map ι, ?_⟩
      have hm := congrArg (Polynomial.map ι) hdiv
      simp only [Polynomial.map_add, Polynomial.map_mul] at hm
      linear_combination -hm
    have hsub0 : (P.map ι - (P % Q).map ι) % (Q.map ι) = 0 := EuclideanDomain.mod_eq_zero.mpr hdvd
    rw [Polynomial.sub_mod, sub_eq_zero] at hsub0
    rw [hsub0, (Polynomial.mod_eq_self_iff hQmap).mpr hdeg_lt]
  unfold resInfty
  rw [Polynomial.natDegree_map_eq_of_injective ι.injective,
    Polynomial.leadingCoeff_map_of_injective ι.injective]
  split_ifs with h0
  · simp
  · rw [hmod, Polynomial.coeff_map, map_div₀]

set_option maxHeartbeats 4000000 in
/-- Partial-fraction additivity of `resInfty` over any finset of pairwise coprime denominators. -/
lemma resInfty_partial_fraction_finset {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (A U : ι → F[X]) (N : F[X])
    (hne : ∀ i ∈ s, A i ≠ 0)
    (hcop : (s : Set ι).Pairwise (fun i j ↦ IsCoprime (A i) (A j)))
    (hdvd : ∀ i ∈ s, A i ∣ (∏ j ∈ s.erase i, A j) * U i - N) :
    resInfty N (∏ i ∈ s, A i) = ∑ i ∈ s, resInfty (U i) (A i) := by
  induction s using Finset.induction_on generalizing N with
  | empty =>
    simp [resInfty]
  | insert a s ha ih =>
    have ha_ne : A a ≠ 0 := hne a (Finset.mem_insert_self a s)
    have hs_ne : ∀ i ∈ s, A i ≠ 0 := fun i hi ↦ hne i (Finset.mem_insert_of_mem hi)
    have hP_ne : (∏ j ∈ s, A j) ≠ 0 := Finset.prod_ne_zero_iff.mpr hs_ne
    have hcop_aP : IsCoprime (A a) (∏ j ∈ s, A j) :=
      IsCoprime.prod_right fun j hj ↦
        hcop (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hj) (fun h ↦ ha (h ▸ hj))
    have ⟨x, y, hxy⟩ := hcop_aP
    let V : F[X] := x * N
    have hV : (∏ j ∈ s, A j) ∣ A a * V - N := by
      refine ⟨-(y * N), ?_⟩
      have hmul := congrArg (· * N) hxy
      linear_combination hmul
    have hUa : A a ∣ (∏ j ∈ s, A j) * U a - N := by
      simpa [Finset.erase_insert ha] using hdvd a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      resInfty_partial_fraction hcop_aP ha_ne hP_ne hUa hV]
    congr 1
    refine ih V hs_ne (hcop.mono (by simp)) fun i hi ↦ ?_
    have hia : i ≠ a := fun h ↦ ha (h ▸ hi)
    have hAi_dvd_P : A i ∣ ∏ j ∈ s, A j := Finset.dvd_prod_of_mem A hi
    have hAi_V : A i ∣ A a * V - N := hAi_dvd_P.trans hV
    have hAi_Ui : A i ∣ A a * ((∏ j ∈ s.erase i, A j) * U i) - N := by
      have h1 := hdvd i (Finset.mem_insert_of_mem hi)
      have her : (insert a s).erase i = insert a (s.erase i) := Finset.erase_insert_of_ne hia.symm
      rw [her, Finset.prod_insert (fun h ↦ ha (Finset.mem_of_mem_erase h)), mul_assoc] at h1
      exact h1
    have hsub : A i ∣ A a * ((∏ j ∈ s.erase i, A j) * U i - V) := by
      have heq : A a * ((∏ j ∈ s.erase i, A j) * U i - V) =
          (A a * ((∏ j ∈ s.erase i, A j) * U i) - N) - (A a * V - N) := by ring
      rw [heq]
      exact dvd_sub hAi_Ui hAi_V
    have hcop_ia : IsCoprime (A i) (A a) :=
      hcop (Finset.mem_insert_of_mem hi) (Finset.mem_insert_self a s) hia
    exact hcop_ia.dvd_of_dvd_mul_left hsub

set_option maxHeartbeats 4000000 in
/-- Upper bound `(hasseDeriv k r).natDegree ≤ r.natDegree - k`. -/
lemma natDegree_hasseDeriv_le (k : ℕ) (r : F[X]) :
    (Polynomial.hasseDeriv k r).natDegree ≤ r.natDegree - k := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro m hm
  rw [Polynomial.hasseDeriv_coeff]
  have hgt : r.natDegree < m + k := by omega
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, mul_zero]

set_option maxHeartbeats 4000000 in
/-- If `r.natDegree < k`, then `hasseDeriv k r = 0`. -/
lemma hasseDeriv_eq_zero_of_natDegree_lt {k : ℕ} {r : F[X]} (h : r.natDegree < k) :
    Polynomial.hasseDeriv k r = 0 := by
  ext m
  rw [Polynomial.hasseDeriv_coeff, Polynomial.coeff_zero]
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : r.natDegree < m + k), mul_zero]

set_option maxHeartbeats 4000000 in
/-- Upper bound for `N12 = X^3 * (f2^3 + f1 * f2 * f3)` when `r` has degree `n ≥ 2`. -/
lemma natDegree_N12_le {r : F[X]} (hn : 2 ≤ r.natDegree) :
    (X ^ 3 * (Polynomial.hasseDeriv 2 r ^ 3 +
      Polynomial.hasseDeriv 1 r * Polynomial.hasseDeriv 2 r * Polynomial.hasseDeriv 3 r)).natDegree ≤
      3 * r.natDegree - 3 := by
  set n := r.natDegree
  set f1 := Polynomial.hasseDeriv 1 r
  set f2 := Polynomial.hasseDeriv 2 r
  set f3 := Polynomial.hasseDeriv 3 r
  have hf1 : f1.natDegree ≤ n - 1 := natDegree_hasseDeriv_le 1 r
  have hf2 : f2.natDegree ≤ n - 2 := natDegree_hasseDeriv_le 2 r
  have hf3 : f3.natDegree ≤ n - 3 := natDegree_hasseDeriv_le 3 r
  have hterm1 : (f2 ^ 3).natDegree ≤ 3 * n - 6 := by
    calc (f2 ^ 3).natDegree ≤ 3 * f2.natDegree := Polynomial.natDegree_pow_le
      _ ≤ 3 * (n - 2) := Nat.mul_le_mul_left 3 hf2
      _ = 3 * n - 6 := by omega
  have hterm2 : (f1 * f2 * f3).natDegree ≤ 3 * n - 6 := by
    by_cases h0 : f1 * f2 * f3 = 0
    · simp [h0]
    · have hf3_ne : f3 ≠ 0 := right_ne_zero_of_mul h0
      have hn3 : 3 ≤ n := by
        by_contra hlt
        exact hf3_ne (hasseDeriv_eq_zero_of_natDegree_lt (by omega))
      calc (f1 * f2 * f3).natDegree
          ≤ (f1 * f2).natDegree + f3.natDegree := Polynomial.natDegree_mul_le
        _ ≤ f1.natDegree + f2.natDegree + f3.natDegree :=
            Nat.add_le_add_right Polynomial.natDegree_mul_le _
        _ ≤ (n - 1) + (n - 2) + (n - 3) := by omega
        _ = 3 * n - 6 := by omega
  have hsum : (f2 ^ 3 + f1 * f2 * f3).natDegree ≤ 3 * n - 6 :=
    (Polynomial.natDegree_add_le _ _).trans (max_le hterm1 hterm2)
  calc (X ^ 3 * (f2 ^ 3 + f1 * f2 * f3)).natDegree
      ≤ (X ^ 3 : F[X]).natDegree + (f2 ^ 3 + f1 * f2 * f3).natDegree := Polynomial.natDegree_mul_le
    _ = 3 + (f2 ^ 3 + f1 * f2 * f3).natDegree := by rw [Polynomial.natDegree_X_pow]
    _ ≤ 3 + (3 * n - 6) := Nat.add_le_add_left hsum 3
    _ = 3 * n - 3 := by omega

variable [CharP F 2]

omit [CharP F 2] in
set_option maxHeartbeats 4000000 in
/-- For monic `r` of odd degree `n`, `oddPart r` is monic of degree `(n - 1) / 2`. -/
lemma monic_oddPart_of_odd_natDegree {r : F[X]} (hr : r.Monic) (hodd : Odd r.natDegree) :
    (oddPart r).Monic ∧ (oddPart r).natDegree = (r.natDegree - 1) / 2 := by
  rcases hodd with ⟨d, hd⟩
  have hdeg_le : (oddPart r).natDegree ≤ d := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [coeff_oddPart]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hcoeff_d : (oddPart r).coeff d = 1 := by
    rw [coeff_oddPart, ← hd]
    exact hr.coeff_natDegree
  have hdeg_eq : (oddPart r).natDegree = d := by
    refine le_antisymm hdeg_le (Polynomial.le_natDegree_of_ne_zero ?_)
    rw [hcoeff_d]
    exact one_ne_zero
  refine ⟨?_, by omega⟩
  rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg_eq, hcoeff_d]

set_option maxHeartbeats 4000000 in
lemma monic_hasseDeriv_one_of_odd_natDegree {r : F[X]} (hr : r.Monic) (hodd : Odd r.natDegree) :
    (Polynomial.hasseDeriv 1 r).Monic ∧ (Polynomial.hasseDeriv 1 r).natDegree = r.natDegree - 1 := by
  obtain ⟨hm, hd⟩ := monic_oddPart_of_odd_natDegree hr hodd
  rw [Polynomial.hasseDeriv_one, derivative_eq_oddPart_comp_sq]
  refine ⟨monic_comp_X_sq hm, ?_⟩
  rw [natDegree_comp_X_sq, hd]
  rcases hodd with ⟨d, hdeq⟩
  omega

omit [CharP F 2] in
set_option maxHeartbeats 4000000 in
/-- Adding `fourPowComp w` with `w.degree < (r.natDegree + 3) / 4` preserves monicity and degree
for any monic `r` of positive degree. -/
lemma monic_add_fourPowComp {r w : F[X]} (hr : r.Monic)
    (hw : w.degree < (((r.natDegree + 3) / 4 : ℕ) : WithBot ℕ)) :
    (r + fourPowComp w).Monic ∧ (r + fourPowComp w).natDegree = r.natDegree := by
  have hlt : (fourPowComp w).degree < r.degree := by
    by_cases hw0 : w = 0
    · simp only [hw0, fourPowComp_zero, Polynomial.degree_zero]
      exact bot_lt_iff_ne_bot.mpr (Polynomial.degree_ne_bot.mpr hr.ne_zero)
    · rw [degree_fourPowComp w hw0, Polynomial.degree_eq_natDegree hr.ne_zero]
      rw [Polynomial.degree_eq_natDegree hw0] at hw
      have hw_nat : w.natDegree < (r.natDegree + 3) / 4 := by exact_mod_cast hw
      have h4 : 4 * w.natDegree < r.natDegree := by omega
      exact_mod_cast h4
  refine ⟨hr.add_of_left hlt, ?_⟩
  have hne : r + fourPowComp w ≠ 0 := (hr.add_of_left hlt).ne_zero
  have hdeg := Polynomial.degree_add_eq_left_of_degree_lt hlt
  rw [Polynomial.degree_eq_natDegree hne, Polynomial.degree_eq_natDegree hr.ne_zero] at hdeg
  exact WithBot.coe_injective hdeg

set_option maxHeartbeats 4000000 in
/-- **Odd-`n` Infinity Constancy**: for monic `r` of odd degree `n` and `w` of degree
`< (n - 1) / 4 + 1`, `resInfty N12 ((r + fourPowComp w) * f1 ^ 2)` is constant in `w`. -/
theorem resInfty_N12_const_odd {r w : F[X]} (hr : r.Monic) (hodd : Odd r.natDegree)
    (hw : w.degree < (((r.natDegree - 1) / 4 + 1 : ℕ) : WithBot ℕ)) :
    resInfty
      (X ^ 3 * (Polynomial.hasseDeriv 2 r ^ 3 +
        Polynomial.hasseDeriv 1 r * Polynomial.hasseDeriv 2 r * Polynomial.hasseDeriv 3 r))
      ((r + fourPowComp w) * Polynomial.hasseDeriv 1 r ^ 2) =
    resInfty
      (X ^ 3 * (Polynomial.hasseDeriv 2 r ^ 3 +
        Polynomial.hasseDeriv 1 r * Polynomial.hasseDeriv 2 r * Polynomial.hasseDeriv 3 r))
      (r * Polynomial.hasseDeriv 1 r ^ 2) := by
  set n := r.natDegree
  set f1 := Polynomial.hasseDeriv 1 r
  set N12 := X ^ 3 * (Polynomial.hasseDeriv 2 r ^ 3 +
    f1 * Polynomial.hasseDeriv 2 r * Polynomial.hasseDeriv 3 r)
  by_cases hn1 : n = 1
  · have hf2 : Polynomial.hasseDeriv 2 r = 0 := hasseDeriv_eq_zero_of_natDegree_lt (by omega)
    have hN0 : N12 = 0 := by simp [N12, hf2]
    simp [hN0]
  have hn3 : 3 ≤ n := by
    rcases hodd with ⟨d, hd⟩
    omega
  have hw' : w.degree < (((n + 3) / 4 : ℕ) : WithBot ℕ) := by
    have : (n - 1) / 4 + 1 = (n + 3) / 4 := by omega
    rwa [← this]
  obtain ⟨hfw_mon, hfw_deg⟩ := monic_add_fourPowComp hr hw'
  obtain ⟨hf1_mon, hf1_deg⟩ := monic_hasseDeriv_one_of_odd_natDegree hr hodd
  have hQ₁_ne : (r + fourPowComp w) * f1 ^ 2 ≠ 0 := mul_ne_zero hfw_mon.ne_zero (hf1_mon.pow 2).ne_zero
  have hQ₂_ne : r * f1 ^ 2 ≠ 0 := mul_ne_zero hr.ne_zero (hf1_mon.pow 2).ne_zero
  apply resInfty_sub_eq_zero_of_degree hQ₁_ne hQ₂_ne
  by_cases hw0 : w = 0
  · exact Or.inr (Or.inl (by simp [hw0]))
  refine Or.inr (Or.inr ?_)
  have hN_deg : N12.natDegree ≤ 3 * n - 3 := natDegree_N12_le (by omega)
  have hQ₁_deg : ((r + fourPowComp w) * f1 ^ 2).natDegree = 3 * n - 2 := by
    rw [Polynomial.natDegree_mul hfw_mon.ne_zero (hf1_mon.pow 2).ne_zero,
      Polynomial.natDegree_pow, hfw_deg, hf1_deg]
    omega
  have hQ₂_deg : (r * f1 ^ 2).natDegree = 3 * n - 2 := by
    rw [Polynomial.natDegree_mul hr.ne_zero (hf1_mon.pow 2).ne_zero,
      Polynomial.natDegree_pow, hf1_deg]
    omega
  have hdiff_eq : (r + fourPowComp w) * f1 ^ 2 - r * f1 ^ 2 = fourPowComp w * f1 ^ 2 := by ring
  rw [Polynomial.degree_eq_natDegree hw0] at hw
  have hw_nat : w.natDegree < (n - 1) / 4 + 1 := by exact_mod_cast hw
  have hdiff_deg : ((r + fourPowComp w) * f1 ^ 2 - r * f1 ^ 2).natDegree ≤ 3 * n - 3 := by
    rw [hdiff_eq]
    calc (fourPowComp w * f1 ^ 2).natDegree
        ≤ (fourPowComp w).natDegree + (f1 ^ 2).natDegree := Polynomial.natDegree_mul_le
      _ = 4 * w.natDegree + 2 * f1.natDegree := by
          rw [natDegree_fourPowComp, Polynomial.natDegree_pow]
      _ ≤ (n - 1) + 2 * (n - 1) := by rw [hf1_deg]; omega
      _ = 3 * n - 3 := by omega
  omega

set_option maxHeartbeats 4000000 in
/-- **Even-`n` Top-`(g + 1)` Freezing**: for monic `r` of even degree `n = 2 * d` with
`B = oddPart r ≠ 0` of degree `d - 1 - g`, if `w₁, w₂` have degree `< D = (n + 3) / 4` and
`(w₁ - w₂).degree < D - (g + 1)`, then `resInfty N12 ((r + fourPowComp w₁) * f1 ^ 2) =
resInfty N12 ((r + fourPowComp w₂) * f1 ^ 2)`. -/
theorem resInfty_N12_const_even {r w₁ w₂ : F[X]} {d g : ℕ}
    (hr : r.Monic) (hdeg : r.natDegree = 2 * d) (hB : oddPart r ≠ 0)
    (hg : (oddPart r).natDegree = d - 1 - g)
    (hw₁ : w₁.degree < (((r.natDegree + 3) / 4 : ℕ) : WithBot ℕ))
    (hw₂ : w₂.degree < (((r.natDegree + 3) / 4 : ℕ) : WithBot ℕ))
    (hdiff : (w₁ - w₂).degree < (((r.natDegree + 3) / 4 - (g + 1) : ℕ) : WithBot ℕ)) :
    resInfty
      (X ^ 3 * (Polynomial.hasseDeriv 2 r ^ 3 +
        Polynomial.hasseDeriv 1 r * Polynomial.hasseDeriv 2 r * Polynomial.hasseDeriv 3 r))
      ((r + fourPowComp w₁) * Polynomial.hasseDeriv 1 r ^ 2) =
    resInfty
      (X ^ 3 * (Polynomial.hasseDeriv 2 r ^ 3 +
        Polynomial.hasseDeriv 1 r * Polynomial.hasseDeriv 2 r * Polynomial.hasseDeriv 3 r))
      ((r + fourPowComp w₂) * Polynomial.hasseDeriv 1 r ^ 2) := by
  set n := r.natDegree
  set f1 := Polynomial.hasseDeriv 1 r
  set N12 := X ^ 3 * (Polynomial.hasseDeriv 2 r ^ 3 +
    f1 * Polynomial.hasseDeriv 2 r * Polynomial.hasseDeriv 3 r)
  by_cases hw_eq : w₁ = w₂
  · rw [hw_eq]
  have hw_sub_ne : w₁ - w₂ ≠ 0 := sub_ne_zero.mpr hw_eq
  rw [Polynomial.degree_eq_natDegree hw_sub_ne] at hdiff
  have hdiff_nat : (w₁ - w₂).natDegree < (n + 3) / 4 - (g + 1) := by exact_mod_cast hdiff
  have hd_pos : 1 ≤ d := by
    by_contra hd0
    have hr1 : r = 1 := Polynomial.eq_one_of_monic_natDegree_zero hr (by omega)
    apply hB
    ext j
    simp [hr1, coeff_oddPart, Polynomial.coeff_one]
  have hf1_eq : f1 = (oddPart r).comp (X ^ 2) := by
    rw [show f1 = Polynomial.hasseDeriv 1 r from rfl, Polynomial.hasseDeriv_one,
      derivative_eq_oddPart_comp_sq]
  have hf1_ne : f1 ≠ 0 := by
    rw [hf1_eq]
    intro h0
    exact hB (comp_X_sq_injective (by simpa using h0))
  have hf1_deg : f1.natDegree = n - 2 - 2 * g := by
    rw [hf1_eq, natDegree_comp_X_sq, hg]
    omega
  obtain ⟨hf1w_mon, hf1w_deg⟩ := monic_add_fourPowComp hr hw₁
  obtain ⟨hf2w_mon, hf2w_deg⟩ := monic_add_fourPowComp hr hw₂
  have hQ₁_ne : (r + fourPowComp w₁) * f1 ^ 2 ≠ 0 :=
    mul_ne_zero hf1w_mon.ne_zero (pow_ne_zero 2 hf1_ne)
  have hQ₂_ne : (r + fourPowComp w₂) * f1 ^ 2 ≠ 0 :=
    mul_ne_zero hf2w_mon.ne_zero (pow_ne_zero 2 hf1_ne)
  apply resInfty_sub_eq_zero_of_degree hQ₁_ne hQ₂_ne
  refine Or.inr (Or.inr ?_)
  have hN_deg : N12.natDegree ≤ 3 * n - 3 := natDegree_N12_le (by omega)
  have hQ₁_deg : ((r + fourPowComp w₁) * f1 ^ 2).natDegree = 3 * n - 4 - 4 * g := by
    rw [Polynomial.natDegree_mul hf1w_mon.ne_zero (pow_ne_zero 2 hf1_ne),
      Polynomial.natDegree_pow, hf1w_deg, hf1_deg]
    omega
  have hQ₂_deg : ((r + fourPowComp w₂) * f1 ^ 2).natDegree = 3 * n - 4 - 4 * g := by
    rw [Polynomial.natDegree_mul hf2w_mon.ne_zero (pow_ne_zero 2 hf1_ne),
      Polynomial.natDegree_pow, hf2w_deg, hf1_deg]
    omega
  have hdiff_eq : (r + fourPowComp w₁) * f1 ^ 2 - (r + fourPowComp w₂) * f1 ^ 2 =
      fourPowComp (w₁ - w₂) * f1 ^ 2 := by
    rw [fourPowComp_sub]
    ring
  have hdiff_deg : ((r + fourPowComp w₁) * f1 ^ 2 - (r + fourPowComp w₂) * f1 ^ 2).natDegree ≤
      3 * n - 9 - 8 * g := by
    rw [hdiff_eq]
    calc (fourPowComp (w₁ - w₂) * f1 ^ 2).natDegree
        ≤ (fourPowComp (w₁ - w₂)).natDegree + (f1 ^ 2).natDegree := Polynomial.natDegree_mul_le
      _ = 4 * (w₁ - w₂).natDegree + 2 * f1.natDegree := by
          rw [natDegree_fourPowComp, Polynomial.natDegree_pow]
      _ ≤ (n - 5 - 4 * g) + 2 * (n - 2 - 2 * g) := by rw [hf1_deg]; omega
      _ = 3 * n - 9 - 8 * g := by omega
  omega

end ResInftyStability

end ChowlaAndTwinPrimeOverFqT
end
