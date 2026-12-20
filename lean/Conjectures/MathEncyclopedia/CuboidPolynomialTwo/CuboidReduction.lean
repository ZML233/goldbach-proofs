import Conjectures.MathEncyclopedia.CuboidPolynomialTwo.Defs
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Algebraic Reduction for Sharipov's Second Cuboid Polynomial

Proves `cuboid_irreducible_of_C_and_X`: assuming the rational points on the genus-2
hyperelliptic curve `C` and the horizontal-pair curve `X` are only the trivial ones,
Sharipov's second cuboid polynomial `Q_{x,y}(t) ∈ ℤ[t]` is irreducible for positive
coprime integers `x ≠ y`.
-/

namespace Conjectures.MathEncyclopedia.CuboidPolynomialTwo

open Polynomial

section DegreeAndNormalization

private lemma monic_add_of_natDegree_lt {R : Type*} [CommRing R] [Nontrivial R]
    {p q : Polynomial R} {n : ℕ} (hp : p.Monic) (hpn : p.natDegree = n) (hq : q.natDegree < n) :
    (p + q).Monic ∧ (p + q).natDegree = n := by
  by_cases hq0 : q = 0
  · subst hq0
    simp [hp, hpn]
  · have hdeg : q.degree < p.degree := by
      rw [Polynomial.degree_eq_natDegree hp.ne_zero, Polynomial.degree_eq_natDegree hq0, hpn]
      exact WithBot.coe_lt_coe.mpr hq
    exact ⟨hp.add_of_left hdeg, by rw [Polynomial.natDegree_add_eq_left_of_degree_lt hdeg, hpn]⟩

private lemma monic_sub_of_natDegree_lt {R : Type*} [CommRing R] [Nontrivial R]
    {p q : Polynomial R} {n : ℕ} (hp : p.Monic) (hpn : p.natDegree = n) (hq : q.natDegree < n) :
    (p - q).Monic ∧ (p - q).natDegree = n := by
  rw [sub_eq_add_neg]
  exact monic_add_of_natDegree_lt hp hpn (by rwa [Polynomial.natDegree_neg])

private lemma natDegree_C_mul_X_pow_lt {R : Type*} [CommRing R] (a : R) {k n : ℕ} (hkn : k < n) :
    (Polynomial.C a * Polynomial.X ^ k).natDegree < n :=
  lt_of_le_of_lt (Polynomial.natDegree_C_mul_X_pow_le a k) hkn

private lemma monic_poly5 {R : Type*} [CommRing R] [Nontrivial R] (a4 a3 a2 a1 a0 : R) :
    (Polynomial.X ^ 5 + Polynomial.C a4 * Polynomial.X ^ 4 + Polynomial.C a3 * Polynomial.X ^ 3 -
      Polynomial.C a2 * Polynomial.X ^ 2 - Polynomial.C a1 * Polynomial.X - Polynomial.C a0).Monic ∧
    (Polynomial.X ^ 5 + Polynomial.C a4 * Polynomial.X ^ 4 + Polynomial.C a3 * Polynomial.X ^ 3 -
      Polynomial.C a2 * Polynomial.X ^ 2 - Polynomial.C a1 * Polynomial.X - Polynomial.C a0).natDegree = 5 := by
  have h5 : (Polynomial.X ^ 5 : Polynomial R).Monic ∧ (Polynomial.X ^ 5 : Polynomial R).natDegree = 5 :=
    ⟨Polynomial.monic_X_pow 5, Polynomial.natDegree_X_pow 5⟩
  have h4 := monic_add_of_natDegree_lt h5.1 h5.2 (natDegree_C_mul_X_pow_lt a4 (by omega : 4 < 5))
  have h3 := monic_add_of_natDegree_lt h4.1 h4.2 (natDegree_C_mul_X_pow_lt a3 (by omega : 3 < 5))
  have h2 := monic_sub_of_natDegree_lt h3.1 h3.2 (natDegree_C_mul_X_pow_lt a2 (by omega : 2 < 5))
  have h1_lt : (Polynomial.C a1 * Polynomial.X).natDegree < 5 := by
    simpa [pow_one] using natDegree_C_mul_X_pow_lt a1 (by omega : 1 < 5)
  have h1 := monic_sub_of_natDegree_lt h2.1 h2.2 h1_lt
  exact monic_sub_of_natDegree_lt h1.1 h1.2 (by simp)

private lemma monic_poly10 {R : Type*} [CommRing R] [Nontrivial R] (a8 a6 a4 a2 a0 : R) :
    (Polynomial.X ^ 10 + Polynomial.C a8 * Polynomial.X ^ 8 + Polynomial.C a6 * Polynomial.X ^ 6 -
      Polynomial.C a4 * Polynomial.X ^ 4 - Polynomial.C a2 * Polynomial.X ^ 2 - Polynomial.C a0).Monic := by
  have h10 : (Polynomial.X ^ 10 : Polynomial R).Monic ∧ (Polynomial.X ^ 10 : Polynomial R).natDegree = 10 :=
    ⟨Polynomial.monic_X_pow 10, Polynomial.natDegree_X_pow 10⟩
  have h8 := monic_add_of_natDegree_lt h10.1 h10.2 (natDegree_C_mul_X_pow_lt a8 (by omega : 8 < 10))
  have h6 := monic_add_of_natDegree_lt h8.1 h8.2 (natDegree_C_mul_X_pow_lt a6 (by omega : 6 < 10))
  have h4 := monic_sub_of_natDegree_lt h6.1 h6.2 (natDegree_C_mul_X_pow_lt a4 (by omega : 4 < 10))
  have h2 := monic_sub_of_natDegree_lt h4.1 h4.2 (natDegree_C_mul_X_pow_lt a2 (by omega : 2 < 10))
  exact (monic_sub_of_natDegree_lt h2.1 h2.2 (by simp)).1

private lemma PQuintic_monic_and_natDegree (s : ℚ) :
    (PQuintic s).Monic ∧ (PQuintic s).natDegree = 5 :=
  monic_poly5 _ _ _ _ _

private lemma QPoly_monic (a b : ℤ) : (QPoly a b).Monic :=
  monic_poly10 _ _ _ _ _

private noncomputable def scaleEquiv (c : ℚ) (hc : c ≠ 0) : Polynomial ℚ ≃+* Polynomial ℚ where
  toFun p := p.comp (Polynomial.C c * Polynomial.X)
  invFun p := p.comp (Polynomial.C c⁻¹ * Polynomial.X)
  left_inv p := by
    dsimp only
    rw [Polynomial.comp_assoc]
    have h : (Polynomial.C c * Polynomial.X).comp (Polynomial.C c⁻¹ * Polynomial.X) = Polynomial.X := by
      simp [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp, ← mul_assoc, ← map_mul, hc]
    rw [h, Polynomial.comp_X]
  right_inv p := by
    dsimp only
    rw [Polynomial.comp_assoc]
    have h : (Polynomial.C c⁻¹ * Polynomial.X).comp (Polynomial.C c * Polynomial.X) = Polynomial.X := by
      simp [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp, ← mul_assoc, ← map_mul, hc]
    rw [h, Polynomial.comp_X]
  map_mul' p q := Polynomial.mul_comp p q _
  map_add' _ _ := Polynomial.add_comp

private lemma C_mul_C_X_pow (c b : ℚ) (k : ℕ) :
    Polynomial.C c * (Polynomial.C b * Polynomial.X ^ 2) ^ k =
      Polynomial.C (c * b ^ k) * Polynomial.X ^ (2 * k) := by
  rw [mul_pow, ← map_pow, ← pow_mul, ← mul_assoc, ← map_mul]

private lemma C_mul_C_mul_X_pow (c a b : ℚ) (k : ℕ) :
    Polynomial.C c * (Polynomial.C a * (Polynomial.C b * Polynomial.X ^ 2) ^ k) =
      Polynomial.C (c * a * b ^ k) * Polynomial.X ^ (2 * k) := by
  rw [mul_pow, ← map_pow, ← pow_mul, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]

private lemma C_mul_C_mul_X_sq (c a b : ℚ) :
    Polynomial.C c * (Polynomial.C a * (Polynomial.C b * Polynomial.X ^ 2)) =
      Polynomial.C (c * a * b) * Polynomial.X ^ 2 := by
  rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]

private lemma QPoly_map_eq_scale (a b : ℤ) (hb : (b : ℚ) ≠ 0) :
    (QPoly a b).map (Int.castRingHom ℚ) =
      Polynomial.C ((b : ℚ) ^ 20) *
        ((PQuintic ((a : ℚ) ^ 2 / (b : ℚ) ^ 2)).comp (Polynomial.X ^ 2)).comp
          (Polynomial.C (1 / (b : ℚ) ^ 2) * Polynomial.X) := by
  set aq : ℚ := (a : ℚ)
  set bq : ℚ := (b : ℚ)
  set s : ℚ := aq ^ 2 / bq ^ 2
  have hcompX : (Polynomial.X ^ 2 : Polynomial ℚ).comp (Polynomial.C (1 / bq ^ 2) * Polynomial.X) =
      Polynomial.C (1 / bq ^ 4) * Polynomial.X ^ 2 := by
    simp only [Polynomial.pow_comp, Polynomial.X_comp, mul_pow, ← map_pow]
    congr 1
    congr 1
    field_simp [hb]
  rw [Polynomial.comp_assoc, hcompX]
  simp only [QPoly, PQuintic, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X, Polynomial.sub_comp, Polynomial.add_comp,
    Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.C_comp, Polynomial.X_comp]
  conv_rhs =>
    rw [mul_sub, mul_sub, mul_sub, mul_add, mul_add]
    rw [C_mul_C_X_pow, C_mul_C_mul_X_pow, C_mul_C_mul_X_pow, C_mul_C_mul_X_pow,
      C_mul_C_mul_X_sq, ← map_mul]
  have hc10 : bq ^ 20 * (1 / bq ^ 4) ^ 5 = 1 := by field_simp [hb]
  have hc8 : bq ^ 20 * ((2 + s) * (3 - 2 * s)) * (1 / bq ^ 4) ^ 4 =
      (2 * bq ^ 2 + aq ^ 2) * (3 * bq ^ 2 - 2 * aq ^ 2) := by
    dsimp only [s]; field_simp [hb]
  have hc6 : bq ^ 20 * (1 + 10 * s + 4 * s ^ 2 - 14 * s ^ 3 + s ^ 4) * (1 / bq ^ 4) ^ 3 =
      bq ^ 8 + 10 * aq ^ 2 * bq ^ 6 + 4 * aq ^ 4 * bq ^ 4 - 14 * aq ^ 6 * bq ^ 2 + aq ^ 8 := by
    dsimp only [s]; field_simp [hb]
  have hc4 : bq ^ 20 * (s * (1 - 14 * s + 4 * s ^ 2 + 10 * s ^ 3 + s ^ 4)) * (1 / bq ^ 4) ^ 2 =
      aq ^ 2 * bq ^ 2 * (bq ^ 8 - 14 * aq ^ 2 * bq ^ 6 + 4 * aq ^ 4 * bq ^ 4 + 10 * aq ^ 6 * bq ^ 2 + aq ^ 8) := by
    dsimp only [s]; field_simp [hb]
  have hc2 : bq ^ 20 * (s ^ 3 * (1 + 2 * s) * (-2 + 3 * s)) * (1 / bq ^ 4) =
      aq ^ 6 * bq ^ 6 * (bq ^ 2 + 2 * aq ^ 2) * (-2 * bq ^ 2 + 3 * aq ^ 2) := by
    dsimp only [s]; field_simp [hb]
  have hc0 : bq ^ 20 * s ^ 5 = bq ^ 10 * aq ^ 10 := by
    dsimp only [s]; field_simp [hb]
  have hcast : ∀ z : ℤ, (Int.castRingHom ℚ) z = (z : ℚ) := fun _ => rfl
  simp only [hcast, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_ofNat]
  rw [hc10, hc8, hc6, hc4, hc2, hc0]
  simp only [map_one, one_mul, aq, bq]

end DegreeAndNormalization

section EvenOddAndFiveFiveSplit

private lemma coeff_comp_X_sq_even (p : Polynomial ℚ) (k : ℕ) :
    (p.comp (Polynomial.X ^ 2)).coeff (2 * k) = p.coeff k := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp [Polynomial.add_comp, ihp, ihq]
  | monomial n a =>
    have hmon : (Polynomial.monomial n a).comp (Polynomial.X ^ 2) =
        Polynomial.monomial (2 * n) a := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul, Polynomial.C_mul_X_pow_eq_monomial]
    rw [hmon, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
    by_cases h : n = k
    · subst h; simp
    · have h2 : 2 * n ≠ 2 * k := by omega
      simp [h, h2]

private lemma comp_X_sq_injective : Function.Injective (fun p : Polynomial ℚ => p.comp (Polynomial.X ^ 2)) := by
  intro p q h
  ext k
  have hk := congrArg (fun r => r.coeff (2 * k)) h
  simpa [coeff_comp_X_sq_even] using hk

private lemma exists_even_odd_decomp (g : Polynomial ℚ) :
    ∃ A B : Polynomial ℚ, g = A.comp (Polynomial.X ^ 2) + Polynomial.X * B.comp (Polynomial.X ^ 2) := by
  induction g using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rcases ihp with ⟨A1, B1, rfl⟩
    rcases ihq with ⟨A2, B2, rfl⟩
    refine ⟨A1 + A2, B1 + B2, ?_⟩
    simp only [Polynomial.add_comp]
    ring
  | monomial n a =>
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · refine ⟨Polynomial.C a * Polynomial.X ^ k, 0, ?_⟩
      simp [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul]
    · refine ⟨0, Polynomial.C a * Polynomial.X ^ k, ?_⟩
      simp only [Polynomial.zero_comp, zero_add, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul]
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      ring

private lemma comp_neg_X_comp_neg_X (p : Polynomial ℚ) :
    (p.comp (-Polynomial.X)).comp (-Polynomial.X) = p := by
  rw [Polynomial.comp_assoc]
  simp [Polynomial.neg_comp, Polynomial.X_comp]

private lemma comp_X_sq_comp_neg_X (p : Polynomial ℚ) :
    (p.comp (Polynomial.X ^ 2)).comp (-Polynomial.X) = p.comp (Polynomial.X ^ 2) := by
  rw [Polynomial.comp_assoc]
  simp [Polynomial.pow_comp, Polynomial.X_comp]

private lemma comp_neg_X_eq_self_iff (p : Polynomial ℚ) :
    p.comp (-Polynomial.X) = p ↔ ∃ A : Polynomial ℚ, p = A.comp (Polynomial.X ^ 2) := by
  constructor
  · intro hp
    rcases exists_even_odd_decomp p with ⟨A, B, rfl⟩
    have hneg : (A.comp (Polynomial.X ^ 2) + Polynomial.X * B.comp (Polynomial.X ^ 2)).comp (-Polynomial.X) =
        A.comp (Polynomial.X ^ 2) - Polynomial.X * B.comp (Polynomial.X ^ 2) := by
      simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.X_comp, comp_X_sq_comp_neg_X]
      ring
    rw [hneg] at hp
    have h2 : Polynomial.C (2 : ℚ) * (Polynomial.X * B.comp (Polynomial.X ^ 2)) = 0 := by
      have hsub : (A.comp (Polynomial.X ^ 2) + Polynomial.X * B.comp (Polynomial.X ^ 2)) -
          (A.comp (Polynomial.X ^ 2) - Polynomial.X * B.comp (Polynomial.X ^ 2)) = 0 := by
        rw [hp, sub_self]
      have h2eq : Polynomial.C (2 : ℚ) * (Polynomial.X * B.comp (Polynomial.X ^ 2)) =
          (A.comp (Polynomial.X ^ 2) + Polynomial.X * B.comp (Polynomial.X ^ 2)) -
          (A.comp (Polynomial.X ^ 2) - Polynomial.X * B.comp (Polynomial.X ^ 2)) := by
        simp only [map_ofNat]
        ring
      rw [h2eq, hsub]
    have hC2 : (Polynomial.C (2 : ℚ) : Polynomial ℚ) ≠ 0 := by simp
    have hXB : Polynomial.X * B.comp (Polynomial.X ^ 2) = 0 := (mul_eq_zero.mp h2).resolve_left hC2
    have hB0 : B.comp (Polynomial.X ^ 2) = 0 := (mul_eq_zero.mp hXB).resolve_left Polynomial.X_ne_zero
    rw [hB0, mul_zero, add_zero]
    exact ⟨A, rfl⟩
  · rintro ⟨A, rfl⟩
    exact comp_X_sq_comp_neg_X A

private lemma dvd_of_comp_X_sq_dvd {D P : Polynomial ℚ} (hD : D ≠ 0)
    (hdvd : D.comp (Polynomial.X ^ 2) ∣ P.comp (Polynomial.X ^ 2)) : D ∣ P := by
  rcases hdvd with ⟨r, hr⟩
  have hr_neg : P.comp (Polynomial.X ^ 2) = D.comp (Polynomial.X ^ 2) * r.comp (-Polynomial.X) := by
    have h := congrArg (fun q => q.comp (-Polynomial.X)) hr
    simpa [Polynomial.mul_comp, comp_X_sq_comp_neg_X] using h
  have hDsq : D.comp (Polynomial.X ^ 2) ≠ 0 := by
    intro h0
    apply hD
    apply comp_X_sq_injective
    simpa [Polynomial.zero_comp] using h0
  have hreq : r.comp (-Polynomial.X) = r :=
    mul_left_cancel₀ hDsq (hr_neg.symm.trans hr)
  rcases (comp_neg_X_eq_self_iff r).mp hreq with ⟨R, rfl⟩
  refine ⟨R, comp_X_sq_injective ?_⟩
  simpa [Polynomial.mul_comp] using hr

private lemma eval_PQuintic_zero (s : ℚ) : (PQuintic s).eval 0 = -s ^ 5 := by
  simp [PQuintic]

private lemma eval_PQuintic_neg_one (s : ℚ) :
    (PQuintic s).eval (-1) = 4 * (s - 1) ^ 4 * (s + 1) := by
  simp [PQuintic]
  ring

private lemma eval_PQuintic_neg_sq (s : ℚ) :
    (PQuintic s).eval (-(s ^ 2)) = -4 * s ^ 5 * (s - 1) ^ 4 * (s + 1) := by
  simp [PQuintic]
  ring

private lemma natDegree_comp_neg_X (p : Polynomial ℚ) :
    (p.comp (-Polynomial.X)).natDegree = p.natDegree := by
  rw [Polynomial.natDegree_comp]
  simp

private lemma isUnit_of_natDegree_zero {p : Polynomial ℚ} (hp0 : p ≠ 0) (hd : p.natDegree = 0) :
    IsUnit p := by
  rw [Polynomial.eq_C_of_natDegree_eq_zero hd]
  have hc : p.coeff 0 ≠ 0 := by
    intro hc0
    apply hp0
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd, hc0, map_zero]
  exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)

private lemma natDegree_pos_of_not_isUnit {p : Polynomial ℚ} (hp0 : p ≠ 0) (hnu : ¬IsUnit p) :
    1 ≤ p.natDegree := by
  by_contra h
  have hd : p.natDegree = 0 := by omega
  exact hnu (isUnit_of_natDegree_zero hp0 hd)

private lemma factor_mul_neg_dvd_Q {s : ℚ} (hs0 : 0 < s) (hP : Irreducible (PQuintic s))
    {f : Polynomial ℚ} (hf_dvd : f ∣ (PQuintic s).comp (Polynomial.X ^ 2))
    (hf_deg : f.natDegree ≤ 9) :
    f * f.comp (-Polynomial.X) ∣ (PQuintic s).comp (Polynomial.X ^ 2) := by
  set P := PQuintic s
  set Q := P.comp (Polynomial.X ^ 2)
  have hQ0 : Q ≠ 0 := by
    intro h0
    have hev := congrArg (fun p => p.eval 0) h0
    simp only [Q, P, Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X,
      zero_pow (by omega : 2 ≠ 0), eval_PQuintic_zero, Polynomial.eval_zero] at hev
    have : (0 : ℚ) < s ^ 5 := by positivity
    linarith
  have hf0 : f ≠ 0 := fun h => hQ0 (by rw [h, zero_dvd_iff] at hf_dvd; exact hf_dvd)
  set f_neg := f.comp (-Polynomial.X)
  set d := EuclideanDomain.gcd f f_neg
  have hd_f : d ∣ f := EuclideanDomain.gcd_dvd_left f f_neg
  have hd_fneg : d ∣ f_neg := EuclideanDomain.gcd_dvd_right f f_neg
  have hd0 : d ≠ 0 := fun h => hf0 (by rw [h, zero_dvd_iff] at hd_f; exact hd_f)
  have hdneg_fneg : d.comp (-Polynomial.X) ∣ f_neg := by
    rcases hd_f with ⟨u, hu⟩
    exact ⟨u.comp (-Polynomial.X), by simpa [f_neg, Polynomial.mul_comp] using congrArg (fun p => p.comp (-Polynomial.X)) hu⟩
  have hdneg_f : d.comp (-Polynomial.X) ∣ f := by
    rcases hd_fneg with ⟨u, hu⟩
    have h := congrArg (fun p => p.comp (-Polynomial.X)) hu
    simp only [f_neg, comp_neg_X_comp_neg_X, Polynomial.mul_comp] at h
    exact ⟨u.comp (-Polynomial.X), h⟩
  have hdneg_dvd_d : d.comp (-Polynomial.X) ∣ d := EuclideanDomain.dvd_gcd hdneg_f hdneg_fneg
  rcases hdneg_dvd_d with ⟨w, hw⟩
  have hw0 : w ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hw
    exact hd0 hw
  have hw_deg : w.natDegree = 0 := by
    have hdneg0 : d.comp (-Polynomial.X) ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hw
      exact hd0 hw
    have hnd := congrArg Polynomial.natDegree hw
    rw [Polynomial.natDegree_mul hdneg0 hw0, natDegree_comp_neg_X] at hnd
    omega
  set u : ℚ := w.coeff 0
  have hw_eq : w = Polynomial.C u := Polynomial.eq_C_of_natDegree_eq_zero hw_deg
  have hd_eq : d = Polynomial.C u * d.comp (-Polynomial.X) := by
    calc d = d.comp (-Polynomial.X) * w := hw
      _ = Polynomial.C u * d.comp (-Polynomial.X) := by rw [hw_eq, mul_comm]
  have hd_neg_eq : d.comp (-Polynomial.X) = Polynomial.C u * d := by
    have h := congrArg (fun p => p.comp (-Polynomial.X)) hd_eq
    rw [Polynomial.mul_comp, Polynomial.C_comp, comp_neg_X_comp_neg_X] at h
    exact h
  have hu_sq : u ^ 2 = 1 := by
    have h : d = Polynomial.C (u ^ 2) * d := by
      calc d = Polynomial.C u * d.comp (-Polynomial.X) := hd_eq
        _ = Polynomial.C u * (Polynomial.C u * d) := by rw [hd_neg_eq]
        _ = Polynomial.C (u ^ 2) * d := by rw [← mul_assoc, ← map_mul, sq]
    have h1 : (Polynomial.C (u ^ 2) - 1) * d = 0 := by
      calc (Polynomial.C (u ^ 2) - 1) * d = Polynomial.C (u ^ 2) * d - d := by ring
        _ = d - d := by rw [← h]
        _ = 0 := sub_self d
    have hC0 : Polynomial.C (u ^ 2) - 1 = 0 := (mul_eq_zero.mp h1).resolve_right hd0
    have hC1 : Polynomial.C (u ^ 2) = Polynomial.C (1 : ℚ) := by
      simpa [sub_eq_zero] using hC0
    exact Polynomial.C_injective hC1
  have hu_cases : u = 1 ∨ u = -1 := by
    have hfac : (u - 1) * (u + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · left; linarith
    · right; linarith
  have hd_unit : IsUnit d := by
    rcases hu_cases with hu1 | hum1
    · have hdeven : d.comp (-Polynomial.X) = d := by
        rw [hu1, map_one, one_mul] at hd_neg_eq
        exact hd_neg_eq
      rcases (comp_neg_X_eq_self_iff d).mp hdeven with ⟨D, hD_eq⟩
      have hD0 : D ≠ 0 := by
        intro h0
        apply hd0
        rw [hD_eq, h0, Polynomial.zero_comp]
      have hD_dvd_P : D ∣ P := dvd_of_comp_X_sq_dvd hD0 (by rw [← hD_eq]; exact dvd_trans hd_f hf_dvd)
      rcases hD_dvd_P with ⟨E, hE⟩
      rcases hP.isUnit_or_isUnit hE with hDu | hEu
      · have hDdeg : D.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hDu
        have hDsq : d.natDegree = 0 := by
          rw [hD_eq, Polynomial.natDegree_comp, hDdeg]; simp
        exact isUnit_of_natDegree_zero hd0 hDsq
      · exfalso
        have hEdeg : E.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hEu
        have hE0 : E ≠ 0 := hEu.ne_zero
        have hPdeg : P.natDegree = 5 := (PQuintic_monic_and_natDegree s).2
        have hDdeg : D.natDegree = 5 := by
          have hnd := congrArg Polynomial.natDegree hE
          rw [Polynomial.natDegree_mul hD0 hE0, hPdeg, hEdeg, add_zero] at hnd
          exact hnd.symm
        have hddeg : d.natDegree = 10 := by
          rw [hD_eq, Polynomial.natDegree_comp, hDdeg, Polynomial.natDegree_X_pow]
        have hle : d.natDegree ≤ f.natDegree :=
          Polynomial.natDegree_le_of_dvd hd_f hf0
        omega
    · exfalso
      have hd_ev : d.eval 0 = 0 := by
        rw [hum1] at hd_neg_eq
        have h := congrArg (fun p => p.eval 0) hd_neg_eq
        simp only [Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X, neg_zero,
          Polynomial.eval_mul, Polynomial.eval_C] at h
        linarith
      have hQ_ev : Q.eval 0 = 0 := by
        rcases dvd_trans hd_f hf_dvd with ⟨t, ht⟩
        rw [ht, Polynomial.eval_mul, hd_ev, zero_mul]
      simp only [Q, P, Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X,
        zero_pow (by omega : 2 ≠ 0), eval_PQuintic_zero] at hQ_ev
      have : (0 : ℚ) < s ^ 5 := by positivity
      linarith
  have hcop : IsCoprime f f_neg := by
    rcases hd_unit with ⟨u_unit, hu_unit⟩
    refine ⟨(↑u_unit⁻¹ : Polynomial ℚ) * EuclideanDomain.gcdA f f_neg,
            (↑u_unit⁻¹ : Polynomial ℚ) * EuclideanDomain.gcdB f f_neg, ?_⟩
    have hbez := EuclideanDomain.gcd_eq_gcd_ab f f_neg
    calc (↑u_unit⁻¹ : Polynomial ℚ) * EuclideanDomain.gcdA f f_neg * f +
          (↑u_unit⁻¹ : Polynomial ℚ) * EuclideanDomain.gcdB f f_neg * f_neg
        = (↑u_unit⁻¹ : Polynomial ℚ) * (f * EuclideanDomain.gcdA f f_neg +
            f_neg * EuclideanDomain.gcdB f f_neg) := by ring
      _ = (↑u_unit⁻¹ : Polynomial ℚ) * d := by rw [← hbez]
      _ = (↑u_unit⁻¹ : Polynomial ℚ) * (↑u_unit : Polynomial ℚ) := by rw [hu_unit]
      _ = 1 := by simp
  have hfneg_dvd : f_neg ∣ Q := by
    rcases hf_dvd with ⟨t, ht⟩
    have h := congrArg (fun p => p.comp (-Polynomial.X)) ht
    simp only [Q, comp_X_sq_comp_neg_X, Polynomial.mul_comp] at h
    exact ⟨t.comp (-Polynomial.X), h⟩
  exact hcop.mul_dvd hf_dvd hfneg_dvd

private lemma irreducible_comp_X_sq_of_irreducible {s : ℚ} (hs0 : 0 < s) (hs1 : s ≠ 1)
    (hP : Irreducible (PQuintic s)) :
    Irreducible ((PQuintic s).comp (Polynomial.X ^ 2)) := by
  set P := PQuintic s
  set Q := P.comp (Polynomial.X ^ 2)
  have hPdeg : P.natDegree = 5 := (PQuintic_monic_and_natDegree s).2
  have hQdeg : Q.natDegree = 10 := by
    simp only [Q, Polynomial.natDegree_comp, hPdeg, Polynomial.natDegree_X_pow]
  have hQ0 : Q ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hQdeg
    omega
  refine ⟨fun hQu => ?_, fun g h hgh => ?_⟩
  · have := Polynomial.natDegree_eq_zero_of_isUnit hQu
    omega
  · by_contra hboth
    push Not at hboth
    rcases hboth with ⟨hgu, hhu⟩
    have hg0 : g ≠ 0 := fun h0 => hQ0 (by rw [hgh, h0, zero_mul])
    have hh0 : h ≠ 0 := fun h0 => hQ0 (by rw [hgh, h0, mul_zero])
    have hg_pos : 1 ≤ g.natDegree := natDegree_pos_of_not_isUnit hg0 hgu
    have hh_pos : 1 ≤ h.natDegree := natDegree_pos_of_not_isUnit hh0 hhu
    have hsum : g.natDegree + h.natDegree = 10 := by
      have hnd := congrArg Polynomial.natDegree hgh
      rw [hQdeg, Polynomial.natDegree_mul hg0 hh0] at hnd
      exact hnd.symm
    have hg_le9 : g.natDegree ≤ 9 := by omega
    have hh_le9 : h.natDegree ≤ 9 := by omega
    have hgdvd : g * g.comp (-Polynomial.X) ∣ Q :=
      factor_mul_neg_dvd_Q hs0 hP ⟨h, hgh⟩ hg_le9
    have hhdvd : h * h.comp (-Polynomial.X) ∣ Q :=
      factor_mul_neg_dvd_Q hs0 hP ⟨g, by rw [mul_comm]; exact hgh⟩ hh_le9
    have hgneg0 : g.comp (-Polynomial.X) ≠ 0 := by
      intro h0
      have := congrArg (fun p => p.comp (-Polynomial.X)) h0
      rw [comp_neg_X_comp_neg_X, Polynomial.zero_comp] at this
      exact hg0 this
    have hhneg0 : h.comp (-Polynomial.X) ≠ 0 := by
      intro h0
      have := congrArg (fun p => p.comp (-Polynomial.X)) h0
      rw [comp_neg_X_comp_neg_X, Polynomial.zero_comp] at this
      exact hh0 this
    have hg_le5 : g.natDegree ≤ 5 := by
      have hle := Polynomial.natDegree_le_of_dvd hgdvd hQ0
      rw [Polynomial.natDegree_mul hg0 hgneg0, natDegree_comp_neg_X, hQdeg] at hle
      omega
    have hh_le5 : h.natDegree ≤ 5 := by
      have hle := Polynomial.natDegree_le_of_dvd hhdvd hQ0
      rw [Polynomial.natDegree_mul hh0 hhneg0, natDegree_comp_neg_X, hQdeg] at hle
      omega
    have hg5 : g.natDegree = 5 := by omega
    rcases hgdvd with ⟨w, hw⟩
    have hw0 : w ≠ 0 := fun h0 => hQ0 (by rw [hw, h0, mul_zero])
    have hw_deg : w.natDegree = 0 := by
      have hnd := congrArg Polynomial.natDegree hw
      rw [hQdeg, Polynomial.natDegree_mul (mul_ne_zero hg0 hgneg0) hw0,
        Polynomial.natDegree_mul hg0 hgneg0, natDegree_comp_neg_X, hg5] at hnd
      omega
    set c : ℚ := w.coeff 0
    have hw_eq : w = Polynomial.C c := Polynomial.eq_C_of_natDegree_eq_zero hw_deg
    rcases exists_even_odd_decomp g with ⟨A, B, rfl⟩
    have hmul : (A.comp (Polynomial.X ^ 2) + Polynomial.X * B.comp (Polynomial.X ^ 2)) *
        (A.comp (Polynomial.X ^ 2) + Polynomial.X * B.comp (Polynomial.X ^ 2)).comp (-Polynomial.X) =
        (A ^ 2 - Polynomial.X * B ^ 2).comp (Polynomial.X ^ 2) := by
      simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.sub_comp,
        Polynomial.pow_comp, Polynomial.X_comp, comp_X_sq_comp_neg_X]
      ring
    have hQeq : P.comp (Polynomial.X ^ 2) =
        (Polynomial.C c * (A ^ 2 - Polynomial.X * B ^ 2)).comp (Polynomial.X ^ 2) := by
      change Q = _
      rw [hw, hw_eq, hmul, Polynomial.mul_comp, Polynomial.C_comp, mul_comm]
    have hPeq : P = Polynomial.C c * (A ^ 2 - Polynomial.X * B ^ 2) := comp_X_sq_injective hQeq
    have hev0 : -s ^ 5 = c * (A.eval 0) ^ 2 := by
      have h0 := congrArg (fun p => p.eval 0) hPeq
      simp only [P, eval_PQuintic_zero, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, zero_mul, sub_zero] at h0
      exact h0
    have hc_neg : c < 0 := by
      have hs5 : (0 : ℚ) < s ^ 5 := by positivity
      have hsq : 0 ≤ (A.eval 0) ^ 2 := sq_nonneg _
      nlinarith
    have hevm1 : 4 * (s - 1) ^ 4 * (s + 1) = c * ((A.eval (-1)) ^ 2 + (B.eval (-1)) ^ 2) := by
      have h1 := congrArg (fun p => p.eval (-1)) hPeq
      simp only [P, eval_PQuintic_neg_one, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X] at h1
      linarith
    have hlhs_pos : 0 < 4 * (s - 1) ^ 4 * (s + 1) := by
      have hsm1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
      have hsm1_4 : 0 < (s - 1) ^ 4 := by
        have h2 : 0 < (s - 1) ^ 2 := sq_pos_of_ne_zero hsm1
        have h4 : (s - 1) ^ 4 = ((s - 1) ^ 2) ^ 2 := by ring
        rw [h4]
        exact sq_pos_of_pos h2
      nlinarith
    have hrhs_nonpos : c * ((A.eval (-1)) ^ 2 + (B.eval (-1)) ^ 2) ≤ 0 := by
      have hsq : 0 ≤ (A.eval (-1)) ^ 2 + (B.eval (-1)) ^ 2 := by
        linarith [sq_nonneg (A.eval (-1)), sq_nonneg (B.eval (-1))]
      nlinarith
    linarith

end EvenOddAndFiveFiveSplit

section SharedCurveIdentities

private lemma cleared_curveC_identity {R : Type*} [CommRing R] (φ : ℚ →+* R) (s : ℚ)
    (hs1 : s + 1 ≠ 0) (x z : R)
    (hz : z * ((x + 1) * (x + φ (s ^ 2))) = x * φ ((s - 1) ^ 2)) :
    φ ((s + 1) ^ 2) * ((x + 1) * (x + φ (s ^ 2))) ^ 5 *
      (-16 * z ^ 5 + 48 * z ^ 4 - 48 * z ^ 3 + 16 * z ^ 2 + z - φ (((s - 1) / (s + 1)) ^ 2)) =
      -(φ ((s - 1) ^ 2)) * (PQuintic s).eval₂ φ x * (RRecip s).eval₂ φ x := by
  set D : R := (x + 1) * (x + φ (s ^ 2))
  set S : R := φ s
  have hS2 : φ (s ^ 2) = S ^ 2 := map_pow φ s 2
  have hSm1 : φ ((s - 1) ^ 2) = (S - 1) ^ 2 := by simp [S]
  have hSp1 : φ ((s + 1) ^ 2) = (S + 1) ^ 2 := by simp [S]
  have hv : φ ((s + 1) ^ 2) * φ (((s - 1) / (s + 1)) ^ 2) = (S - 1) ^ 2 := by
    rw [← map_mul]
    have hq : (s + 1) ^ 2 * ((s - 1) / (s + 1)) ^ 2 = (s - 1) ^ 2 := by
      field_simp [hs1]
    rw [hq, hSm1]
  have hlhs :
      φ ((s + 1) ^ 2) * D ^ 5 *
        (-16 * z ^ 5 + 48 * z ^ 4 - 48 * z ^ 3 + 16 * z ^ 2 + z - φ (((s - 1) / (s + 1)) ^ 2)) =
      φ ((s + 1) ^ 2) * (-16 * (z * D) ^ 5 + 48 * (z * D) ^ 4 * D - 48 * (z * D) ^ 3 * D ^ 2 +
        16 * (z * D) ^ 2 * D ^ 3 + (z * D) * D ^ 4) -
      (φ ((s + 1) ^ 2) * φ (((s - 1) / (s + 1)) ^ 2)) * D ^ 5 := by
    ring
  rw [hlhs, hz, hv, hSm1, hSp1]
  simp only [D, hS2, PQuintic, RRecip, Polynomial.eval₂_sub, Polynomial.eval₂_add,
    Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
  simp only [map_sub, map_add, map_mul, map_pow, map_neg, map_ofNat, map_one]
  ring

private lemma recip_eval_identity {R : Type*} [CommRing R] (φ : ℚ →+* R) (s : ℚ) (x y : R)
    (hxy : x * y = φ (s ^ 2)) :
    -(φ (s ^ 5)) * (RRecip s).eval₂ φ x = x ^ 5 * (PQuintic s).eval₂ φ y := by
  set S : R := φ s
  have hxy' : x * y = S ^ 2 := by simpa [S, map_pow] using hxy
  simp only [PQuintic, RRecip, Polynomial.eval₂_sub, Polynomial.eval₂_add, Polynomial.eval₂_mul,
    Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
  simp only [map_sub, map_add, map_mul, map_pow, map_neg, map_ofNat, map_one]
  change -(S ^ 5) * _ = _
  have hrew :
      x ^ 5 * (y ^ 5 + (2 + S) * (3 - 2 * S) * y ^ 4 +
        (1 + 10 * S + 4 * S ^ 2 - 14 * S ^ 3 + S ^ 4) * y ^ 3 -
        S * (1 - 14 * S + 4 * S ^ 2 + 10 * S ^ 3 + S ^ 4) * y ^ 2 -
        S ^ 3 * (1 + 2 * S) * (-2 + 3 * S) * y - S ^ 5) =
      (x * y) ^ 5 + (2 + S) * (3 - 2 * S) * x * (x * y) ^ 4 +
        (1 + 10 * S + 4 * S ^ 2 - 14 * S ^ 3 + S ^ 4) * x ^ 2 * (x * y) ^ 3 -
        S * (1 - 14 * S + 4 * S ^ 2 + 10 * S ^ 3 + S ^ 4) * x ^ 3 * (x * y) ^ 2 -
        S ^ 3 * (1 + 2 * S) * (-2 + 3 * S) * x ^ 4 * (x * y) - S ^ 5 * x ^ 5 := by
    ring
  rw [hrew, hxy']
  ring

private lemma diff_P_R_eval_identity {R : Type*} [CommRing R] (φ : ℚ →+* R) (s : ℚ) (x : R) :
    (PQuintic s).eval₂ φ x - (RRecip s).eval₂ φ x =
      φ (8 * (1 - s ^ 2)) * x * (x + φ s) ^ 3 := by
  simp only [PQuintic, RRecip, Polynomial.eval₂_sub, Polynomial.eval₂_add, Polynomial.eval₂_mul,
    Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
  simp only [map_sub, map_add, map_mul, map_pow, map_neg, map_ofNat, map_one]
  ring

private lemma fCurve_mod_quad_identity {R : Type*} [CommRing R] (z E M V : R) :
    -16 * z ^ 5 + 48 * z ^ 4 - 48 * z ^ 3 + 16 * z ^ 2 + z - V ^ 2 =
      (z ^ 2 - E * z + M) *
        (-16 * z ^ 3 + (-16 * E + 48) * z ^ 2 + (-16 * E ^ 2 + 48 * E + 16 * M - 48) * z +
          (-16 * E ^ 3 + 48 * E ^ 2 + 32 * E * M - 48 * E - 48 * M + 16)) +
      (-16 * E ^ 4 + 48 * E ^ 3 + 48 * E ^ 2 * M - 48 * E ^ 2 - 96 * E * M + 16 * E -
        16 * M ^ 2 + 48 * M + 1) * z +
      (16 * E ^ 3 * M - 48 * E ^ 2 * M - 32 * E * M ^ 2 + 48 * E * M + 48 * M ^ 2 - 16 * M - V ^ 2) := by
  ring

end SharedCurveIdentities

section NoRationalRoot

private lemma no_rational_root_of_hC
    (hC : ∀ z y : ℚ, OnCurveC z y → y = 0 ∨ y = 1 ∨ y = -1)
    {s : ℚ} (hs0 : 0 < s) (hs1 : s ≠ 1) :
    ∀ x : ℚ, (PQuintic s).eval x ≠ 0 := by
  intro x hx
  have hsp1 : s + 1 ≠ 0 := by linarith
  have hsm1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hsm1_4 : (s - 1) ^ 4 ≠ 0 := pow_ne_zero 4 hsm1
  have hx1 : x + 1 ≠ 0 := by
    intro h0
    have hxm1 : x = -1 := by linarith
    rw [hxm1, eval_PQuintic_neg_one] at hx
    have hpos : 0 < 4 * (s - 1) ^ 4 * (s + 1) := by
      have h2 : 0 < (s - 1) ^ 2 := sq_pos_of_ne_zero hsm1
      have h4 : (s - 1) ^ 4 = ((s - 1) ^ 2) ^ 2 := by ring
      rw [h4]
      have : 0 < ((s - 1) ^ 2) ^ 2 := sq_pos_of_pos h2
      nlinarith
    linarith
  have hxs2 : x + s ^ 2 ≠ 0 := by
    intro h0
    have hxms2 : x = -(s ^ 2) := by linarith
    rw [hxms2, eval_PQuintic_neg_sq] at hx
    have hs5 : 0 < s ^ 5 := by positivity
    have h4 : 0 < (s - 1) ^ 4 := by
      have h2 : 0 < (s - 1) ^ 2 := sq_pos_of_ne_zero hsm1
      have h4eq : (s - 1) ^ 4 = ((s - 1) ^ 2) ^ 2 := by ring
      rw [h4eq]
      exact sq_pos_of_pos h2
    have hpos : 0 < 4 * s ^ 5 * (s - 1) ^ 4 * (s + 1) :=
      mul_pos (mul_pos (mul_pos (by norm_num) hs5) h4) (by linarith)
    linarith
  set den : ℚ := (x + 1) * (x + s ^ 2)
  have hden : den ≠ 0 := mul_ne_zero hx1 hxs2
  set z : ℚ := x * (s - 1) ^ 2 / den
  set y : ℚ := (s - 1) / (s + 1)
  have hz : z * ((x + 1) * (x + (RingHom.id ℚ) (s ^ 2))) = x * (RingHom.id ℚ) ((s - 1) ^ 2) := by
    change (x * (s - 1) ^ 2 / den) * den = x * (s - 1) ^ 2
    exact div_mul_cancel₀ _ hden
  have hid := cleared_curveC_identity (RingHom.id ℚ) s hsp1 x z hz
  simp only [RingHom.id_apply, Polynomial.eval₂_id] at hid
  rw [hx, mul_zero, zero_mul] at hid
  have hfac : (s + 1) ^ 2 * den ^ 5 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hsp1) (pow_ne_zero 5 hden)
  have hzero : -16 * z ^ 5 + 48 * z ^ 4 - 48 * z ^ 3 + 16 * z ^ 2 + z - y ^ 2 = 0 :=
    (mul_eq_zero.mp hid).resolve_left hfac
  have honC : OnCurveC z y := by
    dsimp only [OnCurveC, fEval]
    linarith
  rcases hC z y honC with hy0 | hy1 | hym1
  · have : s - 1 = 0 := by
      have := (div_eq_zero_iff.mp hy0).resolve_right hsp1
      exact this
    exact hsm1 this
  · have : s - 1 = s + 1 := (div_eq_iff hsp1).mp hy1 |>.trans (one_mul _)
    linarith
  · have : s - 1 = -(s + 1) := by
      have h := (div_eq_iff hsp1).mp hym1
      linarith
    linarith

end NoRationalRoot

section QuadraticAlgebraAndNoQuadFactor

/-- Concrete 2-dimensional `ℚ`-algebra `ℚ[ξ] / (ξ^2 - c₁ ξ + c₀)`. -/
private structure QuadAlg (c₁ c₀ : ℚ) where
  re : ℚ
  im : ℚ

namespace QuadAlg

variable {c₁ c₀ : ℚ}

private lemma ext {x y : QuadAlg c₁ c₀} (hre : x.re = y.re) (him : x.im = y.im) : x = y := by
  cases x; cases y; simp_all

private instance : Zero (QuadAlg c₁ c₀) := ⟨⟨0, 0⟩⟩
private instance : One (QuadAlg c₁ c₀) := ⟨⟨1, 0⟩⟩
private instance : Add (QuadAlg c₁ c₀) := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
private instance : Neg (QuadAlg c₁ c₀) := ⟨fun x => ⟨-x.re, -x.im⟩⟩
private instance : Sub (QuadAlg c₁ c₀) := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
private instance : Mul (QuadAlg c₁ c₀) :=
  ⟨fun x y => ⟨x.re * y.re - c₀ * x.im * y.im, x.re * y.im + x.im * y.re + c₁ * x.im * y.im⟩⟩

@[simp] private lemma zero_re : (0 : QuadAlg c₁ c₀).re = 0 := rfl
@[simp] private lemma zero_im : (0 : QuadAlg c₁ c₀).im = 0 := rfl
@[simp] private lemma one_re : (1 : QuadAlg c₁ c₀).re = 1 := rfl
@[simp] private lemma one_im : (1 : QuadAlg c₁ c₀).im = 0 := rfl
@[simp] private lemma add_re_eq (x y : QuadAlg c₁ c₀) : (x + y).re = x.re + y.re := rfl
@[simp] private lemma add_im_eq (x y : QuadAlg c₁ c₀) : (x + y).im = x.im + y.im := rfl
@[simp] private lemma neg_re (x : QuadAlg c₁ c₀) : (-x).re = -x.re := rfl
@[simp] private lemma neg_im (x : QuadAlg c₁ c₀) : (-x).im = -x.im := rfl
@[simp] private lemma sub_re (x y : QuadAlg c₁ c₀) : (x - y).re = x.re - y.re := rfl
@[simp] private lemma sub_im (x y : QuadAlg c₁ c₀) : (x - y).im = x.im - y.im := rfl
@[simp] private lemma mul_re (x y : QuadAlg c₁ c₀) :
    (x * y).re = x.re * y.re - c₀ * x.im * y.im := rfl
@[simp] private lemma mul_im (x y : QuadAlg c₁ c₀) :
    (x * y).im = x.re * y.im + x.im * y.re + c₁ * x.im * y.im := rfl

private instance : CommRing (QuadAlg c₁ c₀) :=
  { zero_add := fun a => by apply ext <;> simp
    , add_assoc := fun a b c => by apply ext <;> simp <;> ring
    , add_zero := fun a => by apply ext <;> simp
    , nsmul := nsmulRec
    , zsmul := zsmulRec
    , neg_add_cancel := fun a => by apply ext <;> simp
    , add_comm := fun a b => by apply ext <;> simp <;> ring
    , mul_assoc := fun a b c => by apply ext <;> simp <;> ring
    , one_mul := fun a => by apply ext <;> simp
    , mul_one := fun a => by apply ext <;> simp
    , left_distrib := fun a b c => by apply ext <;> simp <;> ring
    , right_distrib := fun a b c => by apply ext <;> simp <;> ring
    , zero_mul := fun a => by apply ext <;> simp
    , mul_zero := fun a => by apply ext <;> simp
    , mul_comm := fun a b => by apply ext <;> simp <;> ring
    , sub_eq_add_neg := fun a b => by apply ext <;> simp [sub_eq_add_neg] }

private def ofRat : ℚ →+* QuadAlg c₁ c₀ where
  toFun q := ⟨q, 0⟩
  map_one' := rfl
  map_mul' p q := by apply ext <;> simp
  map_zero' := rfl
  map_add' p q := by apply ext <;> simp

@[simp] private lemma ofRat_re (q : ℚ) : (ofRat q : QuadAlg c₁ c₀).re = q := rfl
@[simp] private lemma ofRat_im (q : ℚ) : (ofRat q : QuadAlg c₁ c₀).im = 0 := rfl

private def gen : QuadAlg c₁ c₀ := ⟨0, 1⟩

@[simp] private lemma gen_re : (gen : QuadAlg c₁ c₀).re = 0 := rfl
@[simp] private lemma gen_im : (gen : QuadAlg c₁ c₀).im = 1 := rfl

private def norm (x : QuadAlg c₁ c₀) : ℚ :=
  x.re ^ 2 + c₁ * x.re * x.im + c₀ * x.im ^ 2

private def conj (x : QuadAlg c₁ c₀) : QuadAlg c₁ c₀ :=
  ⟨x.re + c₁ * x.im, -x.im⟩

private lemma mul_conj (x : QuadAlg c₁ c₀) : x * conj x = ofRat (norm x) := by
  apply ext <;> simp only [conj, norm, mul_re, mul_im, ofRat_re, ofRat_im] <;> ring

private lemma norm_mul (x y : QuadAlg c₁ c₀) : norm (x * y) = norm x * norm y := by
  simp only [norm, mul_re, mul_im]
  ring

private lemma norm_ne_zero (hno : ∀ r : ℚ, r ^ 2 - c₁ * r + c₀ ≠ 0)
    {x : QuadAlg c₁ c₀} (hx : x ≠ 0) : norm x ≠ 0 := by
  by_cases him : x.im = 0
  · have hre : x.re ≠ 0 := fun h => hx (ext h him)
    simp only [norm, him, mul_zero, add_zero, zero_pow (by omega : 2 ≠ 0)]
    exact pow_ne_zero 2 hre
  · have hfac : norm x = x.im ^ 2 * ((-x.re / x.im) ^ 2 - c₁ * (-x.re / x.im) + c₀) := by
      dsimp only [norm]
      field_simp [him]
      ring
    rw [hfac]
    exact mul_ne_zero (pow_ne_zero 2 him) (hno (-x.re / x.im))

private lemma mul_eq_zero_iff (hno : ∀ r : ℚ, r ^ 2 - c₁ * r + c₀ ≠ 0)
    {x y : QuadAlg c₁ c₀} (h : x * y = 0) : x = 0 ∨ y = 0 := by
  by_contra hboth
  push Not at hboth
  have hn : norm (x * y) = 0 := by rw [h]; simp [norm]
  rw [norm_mul] at hn
  rcases mul_eq_zero.mp hn with h1 | h2
  · exact norm_ne_zero hno hboth.1 h1
  · exact norm_ne_zero hno hboth.2 h2

private lemma exists_inv (hno : ∀ r : ℚ, r ^ 2 - c₁ * r + c₀ ≠ 0)
    {x : QuadAlg c₁ c₀} (hx : x ≠ 0) : ∃ y : QuadAlg c₁ c₀, x * y = 1 := by
  have hn : norm x ≠ 0 := norm_ne_zero hno hx
  refine ⟨ofRat (norm x)⁻¹ * conj x, ?_⟩
  calc x * (ofRat (norm x)⁻¹ * conj x)
      = ofRat (norm x)⁻¹ * (x * conj x) := by ring
    _ = ofRat (norm x)⁻¹ * ofRat (norm x) := by rw [mul_conj]
    _ = ofRat ((norm x)⁻¹ * norm x) := by rw [← map_mul]
    _ = ofRat 1 := by rw [inv_mul_cancel₀ hn]
    _ = 1 := map_one ofRat

private lemma quad_eq_zero (x : QuadAlg c₁ c₀) :
    x ^ 2 - ofRat (2 * x.re + x.im * c₁) * x +
      ofRat (x.re ^ 2 + x.re * x.im * c₁ + x.im ^ 2 * c₀) = 0 := by
  rw [sq]
  apply ext <;>
    simp only [add_re_eq, add_im_eq, sub_re, sub_im, mul_re, mul_im, ofRat_re, ofRat_im,
      zero_re, zero_im] <;>
    ring

end QuadAlg

private lemma monic_deg2_eq (d : Polynomial ℚ) (hmon : d.Monic) (hdeg : d.natDegree = 2) :
    d = Polynomial.X ^ 2 - Polynomial.C (-(d.coeff 1)) * Polynomial.X + Polynomial.C (d.coeff 0) := by
  ext n
  have h2 : d.coeff 2 = 1 := by rw [← hdeg]; exact hmon.leadingCoeff
  match n with
  | 0 => simp [Polynomial.coeff_X_pow]
  | 1 => simp [Polynomial.coeff_X_pow]
  | 2 => simp [Polynomial.coeff_X_pow, h2]
  | n + 3 =>
    have hgt : d.natDegree < n + 3 := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
    simp [Polynomial.coeff_X_pow]

private lemma no_quad_factor_of_hX
    (hX : ∀ u Y v : ℚ, OnCurveX u Y v → v = 1 ∨ v = -1)
    {s : ℚ} (hs0 : 0 < s) (hs1 : s ≠ 1)
    (hnoRoot : ∀ r : ℚ, (PQuintic s).eval r ≠ 0) :
    ∀ D : Polynomial ℚ, D.natDegree = 2 → ¬(D ∣ PQuintic s) := by
  intro D hDdeg hDdvd
  have hD0 : D ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hDdeg
    omega
  have hDlc : D.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hD0
  set d : Polynomial ℚ := Polynomial.C (D.leadingCoeff)⁻¹ * D
  have hd_mon : d.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, inv_mul_cancel₀ hDlc]
  have hd_deg : d.natDegree = 2 := by
    dsimp only [d]
    rw [Polynomial.natDegree_C_mul (inv_ne_zero hDlc), hDdeg]
  have hd_dvd : d ∣ PQuintic s := by
    rcases hDdvd with ⟨H, hH⟩
    refine ⟨Polynomial.C D.leadingCoeff * H, ?_⟩
    dsimp only [d]
    calc PQuintic s = D * H := hH
      _ = Polynomial.C (D.leadingCoeff⁻¹ * D.leadingCoeff) * D * H := by
          rw [inv_mul_cancel₀ hDlc, map_one, one_mul]
      _ = Polynomial.C D.leadingCoeff⁻¹ * D * (Polynomial.C D.leadingCoeff * H) := by
          rw [map_mul]; ring
  set c₁ : ℚ := -(d.coeff 1)
  set c₀ : ℚ := d.coeff 0
  have hd_form : d = Polynomial.X ^ 2 - Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀ :=
    monic_deg2_eq d hd_mon hd_deg
  have hno : ∀ r : ℚ, r ^ 2 - c₁ * r + c₀ ≠ 0 := by
    intro r hr
    rcases hd_dvd with ⟨H, hH⟩
    apply hnoRoot r
    rw [hH, Polynomial.eval_mul, hd_form]
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C]
    rw [hr, zero_mul]
  set ξ : QuadAlg c₁ c₀ := QuadAlg.gen
  have hξ_d : d.eval₂ QuadAlg.ofRat ξ = 0 := by
    rw [hd_form]
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
      Polynomial.eval₂_X, Polynomial.eval₂_C, sq]
    apply QuadAlg.ext <;> simp [ξ]
  have hξ_P : (PQuintic s).eval₂ QuadAlg.ofRat ξ = 0 := by
    rcases hd_dvd with ⟨H, hH⟩
    rw [hH, Polynomial.eval₂_mul, hξ_d, zero_mul]
  have hc0_ne : c₀ ≠ s ^ 2 := by
    intro hc0
    set ξ' : QuadAlg c₁ c₀ := QuadAlg.ofRat c₁ - ξ
    have hξ'_d : d.eval₂ QuadAlg.ofRat ξ' = 0 := by
      rw [hd_form]
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
        Polynomial.eval₂_X, Polynomial.eval₂_C, sq]
      apply QuadAlg.ext <;> simp [ξ', ξ]
    have hξ'_P : (PQuintic s).eval₂ QuadAlg.ofRat ξ' = 0 := by
      rcases hd_dvd with ⟨H, hH⟩
      rw [hH, Polynomial.eval₂_mul, hξ'_d, zero_mul]
    have hprod : ξ * ξ' = QuadAlg.ofRat (s ^ 2) := by
      apply QuadAlg.ext <;>
        simp only [ξ', ξ, QuadAlg.mul_re, QuadAlg.mul_im, QuadAlg.sub_re, QuadAlg.sub_im,
          QuadAlg.ofRat_re, QuadAlg.ofRat_im, QuadAlg.gen_re, QuadAlg.gen_im, hc0] <;>
        ring
    have hrec := recip_eval_identity (QuadAlg.ofRat (c₁ := c₁) (c₀ := c₀)) s ξ ξ' hprod
    rw [hξ'_P, mul_zero] at hrec
    have hs5_ne : (-(QuadAlg.ofRat (s ^ 5) : QuadAlg c₁ c₀)) ≠ 0 := by
      intro h0
      have hre := congrArg QuadAlg.re h0
      simp only [QuadAlg.neg_re, QuadAlg.ofRat_re, QuadAlg.zero_re] at hre
      have : (0 : ℚ) < s ^ 5 := by positivity
      linarith
    have hξ_R : (RRecip s).eval₂ QuadAlg.ofRat ξ = 0 :=
      (QuadAlg.mul_eq_zero_iff hno hrec).resolve_left hs5_ne
    have hdiff := diff_P_R_eval_identity (QuadAlg.ofRat (c₁ := c₁) (c₀ := c₀)) s ξ
    rw [hξ_P, hξ_R, sub_self] at hdiff
    have h8_ne : (QuadAlg.ofRat (8 * (1 - s ^ 2)) : QuadAlg c₁ c₀) ≠ 0 := by
      intro h0
      have hre := congrArg QuadAlg.re h0
      simp only [QuadAlg.ofRat_re, QuadAlg.zero_re] at hre
      have : (1 - s) * (1 + s) = 0 := by linarith
      rcases mul_eq_zero.mp this with h1 | h2
      · exact hs1 (by linarith)
      · linarith
    have hξ_ne : ξ ≠ 0 := by
      intro h0
      have him := congrArg QuadAlg.im h0
      simp [ξ] at him
    have hξs_ne : ξ + QuadAlg.ofRat s ≠ 0 := by
      intro h0
      have him := congrArg QuadAlg.im h0
      simp [ξ] at him
    have hcube_ne : (ξ + QuadAlg.ofRat s) ^ 3 ≠ 0 := by
      intro h0
      have h3 : (ξ + QuadAlg.ofRat s) * ((ξ + QuadAlg.ofRat s) * (ξ + QuadAlg.ofRat s)) = 0 := by
        simpa [pow_succ, pow_zero, mul_assoc] using h0
      rcases QuadAlg.mul_eq_zero_iff hno h3 with h1 | h23
      · exact hξs_ne h1
      · rcases QuadAlg.mul_eq_zero_iff hno h23 with h2 | h3'
        · exact hξs_ne h2
        · exact hξs_ne h3'
    have hleft_ne : QuadAlg.ofRat (8 * (1 - s ^ 2)) * ξ ≠ 0 := by
      intro h0
      rcases QuadAlg.mul_eq_zero_iff hno h0 with h1 | h2
      · exact h8_ne h1
      · exact hξ_ne h2
    rcases QuadAlg.mul_eq_zero_iff hno hdiff.symm with h1 | h2
    · exact hleft_ne h1
    · exact hcube_ne h2
  set den : QuadAlg c₁ c₀ := (ξ + 1) * (ξ + QuadAlg.ofRat (s ^ 2))
  have hden1_ne : ξ + 1 ≠ 0 := by
    intro h0
    have him := congrArg QuadAlg.im h0
    simp [ξ] at him
  have hden2_ne : ξ + QuadAlg.ofRat (s ^ 2) ≠ 0 := by
    intro h0
    have him := congrArg QuadAlg.im h0
    simp only [ξ, QuadAlg.add_im_eq, QuadAlg.gen_im, QuadAlg.ofRat_im, QuadAlg.zero_im] at him
    linarith
  have hden_ne : den ≠ 0 := by
    intro h0
    rcases QuadAlg.mul_eq_zero_iff hno h0 with h1 | h2
    · exact hden1_ne h1
    · exact hden2_ne h2
  rcases QuadAlg.exists_inv hno hden_ne with ⟨den_inv, hden_inv⟩
  set z₁ : QuadAlg c₁ c₀ := ξ * QuadAlg.ofRat ((s - 1) ^ 2) * den_inv
  have hz₁_mul : z₁ * den = ξ * QuadAlg.ofRat ((s - 1) ^ 2) := by
    dsimp only [z₁]
    calc ξ * QuadAlg.ofRat ((s - 1) ^ 2) * den_inv * den
        = ξ * QuadAlg.ofRat ((s - 1) ^ 2) * (den * den_inv) := by ring
      _ = ξ * QuadAlg.ofRat ((s - 1) ^ 2) := by rw [hden_inv, mul_one]
  have hz₁_im_ne : z₁.im ≠ 0 := by
    intro hzim
    have hz₁_re : z₁ = QuadAlg.ofRat z₁.re := QuadAlg.ext rfl hzim
    have hmul' := hz₁_mul
    rw [hz₁_re] at hmul'
    have hre := congrArg QuadAlg.re hmul'
    have him := congrArg QuadAlg.im hmul'
    simp only [den, ξ, QuadAlg.mul_re, QuadAlg.mul_im, QuadAlg.add_re_eq, QuadAlg.add_im_eq,
      QuadAlg.gen_re, QuadAlg.gen_im, QuadAlg.one_re, QuadAlg.one_im, QuadAlg.ofRat_re,
      QuadAlg.ofRat_im] at hre him
    have hre' : z₁.re * (s ^ 2 - c₀) = 0 := by linarith
    have him' : z₁.re * (1 + s ^ 2 + c₁) = (s - 1) ^ 2 := by linarith
    have hzre_ne : z₁.re ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at him'
      exact pow_ne_zero 2 (sub_ne_zero.mpr hs1) him'.symm
    have hs2c0 : s ^ 2 - c₀ = 0 := (mul_eq_zero.mp hre').resolve_left hzre_ne
    exact hc0_ne (by linarith)
  have hsp1 : s + 1 ≠ 0 := by linarith
  set v : ℚ := (s - 1) / (s + 1)
  have hid := cleared_curveC_identity (QuadAlg.ofRat (c₁ := c₁) (c₀ := c₀)) s hsp1 ξ z₁ hz₁_mul
  rw [hξ_P, mul_zero, zero_mul] at hid
  have hden_pow_ne : ∀ k : ℕ, den ^ k ≠ 0 := by
    intro k
    induction k with
    | zero =>
      intro h0
      have hre := congrArg QuadAlg.re h0
      simp at hre
    | succ k ih =>
      rw [pow_succ]
      intro h0
      rcases QuadAlg.mul_eq_zero_iff hno h0 with h1 | h2
      · exact ih h1
      · exact hden_ne h2
  have hsp1_ne : (QuadAlg.ofRat ((s + 1) ^ 2) : QuadAlg c₁ c₀) ≠ 0 := by
    intro h0
    have hre := congrArg QuadAlg.re h0
    simp only [QuadAlg.ofRat_re, QuadAlg.zero_re] at hre
    exact pow_ne_zero 2 hsp1 hre
  have hpref_ne : QuadAlg.ofRat ((s + 1) ^ 2) * den ^ 5 ≠ 0 := by
    intro h0
    rcases QuadAlg.mul_eq_zero_iff hno h0 with h1 | h2
    · exact hsp1_ne h1
    · exact hden_pow_ne 5 h2
  have hz₁_curve :
      -16 * z₁ ^ 5 + 48 * z₁ ^ 4 - 48 * z₁ ^ 3 + 16 * z₁ ^ 2 + z₁ - QuadAlg.ofRat (v ^ 2) = 0 :=
    (QuadAlg.mul_eq_zero_iff hno hid).resolve_left hpref_ne
  set e : ℚ := 2 * z₁.re + z₁.im * c₁
  set m : ℚ := z₁.re ^ 2 + z₁.re * z₁.im * c₁ + z₁.im ^ 2 * c₀
  have hz₁_quad : z₁ ^ 2 - QuadAlg.ofRat e * z₁ + QuadAlg.ofRat m = 0 :=
    QuadAlg.quad_eq_zero z₁
  set C1 : ℚ :=
    -16 * e ^ 4 + 48 * e ^ 3 + 48 * e ^ 2 * m - 48 * e ^ 2 - 96 * e * m + 16 * e -
      16 * m ^ 2 + 48 * m + 1
  set C0 : ℚ :=
    16 * e ^ 3 * m - 48 * e ^ 2 * m - 32 * e * m ^ 2 + 48 * e * m + 48 * m ^ 2 - 16 * m - v ^ 2
  have hrem : QuadAlg.ofRat C1 * z₁ + QuadAlg.ofRat C0 = 0 := by
    have hmod := fCurve_mod_quad_identity z₁ (QuadAlg.ofRat e) (QuadAlg.ofRat m) (QuadAlg.ofRat v)
    have hV2 : (QuadAlg.ofRat v : QuadAlg c₁ c₀) ^ 2 = QuadAlg.ofRat (v ^ 2) := by
      rw [map_pow]
    have hC1 :
        -16 * (QuadAlg.ofRat e : QuadAlg c₁ c₀) ^ 4 + 48 * (QuadAlg.ofRat e) ^ 3 +
          48 * (QuadAlg.ofRat e) ^ 2 * QuadAlg.ofRat m - 48 * (QuadAlg.ofRat e) ^ 2 -
          96 * QuadAlg.ofRat e * QuadAlg.ofRat m + 16 * QuadAlg.ofRat e -
          16 * (QuadAlg.ofRat m) ^ 2 + 48 * QuadAlg.ofRat m + 1 = QuadAlg.ofRat C1 := by
      simp only [C1, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one]
    have hC0 :
        16 * (QuadAlg.ofRat e : QuadAlg c₁ c₀) ^ 3 * QuadAlg.ofRat m -
          48 * (QuadAlg.ofRat e) ^ 2 * QuadAlg.ofRat m -
          32 * QuadAlg.ofRat e * (QuadAlg.ofRat m) ^ 2 +
          48 * QuadAlg.ofRat e * QuadAlg.ofRat m +
          48 * (QuadAlg.ofRat m) ^ 2 - 16 * QuadAlg.ofRat m - (QuadAlg.ofRat v) ^ 2 =
        QuadAlg.ofRat C0 := by
      simp only [C0, map_add, map_sub, map_mul, map_pow, map_ofNat]
    rw [hC1, hC0, hV2, hz₁_curve, hz₁_quad, zero_mul, zero_add] at hmod
    exact hmod.symm
  have hC1_zero : C1 = 0 := by
    have him := congrArg QuadAlg.im hrem
    simp only [QuadAlg.add_im_eq, QuadAlg.mul_im, QuadAlg.ofRat_re, QuadAlg.ofRat_im,
      QuadAlg.zero_im, mul_zero, zero_mul, add_zero] at him
    exact (mul_eq_zero.mp him).resolve_right hz₁_im_ne
  have hC0_zero : C0 = 0 := by
    have hre := congrArg QuadAlg.re hrem
    simp only [QuadAlg.add_re_eq, QuadAlg.mul_re, QuadAlg.ofRat_re, QuadAlg.ofRat_im,
      QuadAlg.zero_re, mul_zero, zero_mul, sub_zero, hC1_zero, zero_add] at hre
    exact hre
  set u : ℚ := e - 1
  set Y : ℚ := 4 * m - 6 * u ^ 2
  have honX : OnCurveX u Y v := by
    constructor
    · have h1 : Y ^ 2 - (20 * u ^ 4 - 16 * u ^ 3 + 1) = -C1 := by
        dsimp only [Y, u, C1]
        ring
      linarith
    · have h2 : v ^ 2 - (1 - WPoly u Y) = (2 * e - 3) * C1 - C0 := by
        dsimp only [WPoly, Y, u, C1, C0]
        ring
      rw [hC1_zero, hC0_zero, mul_zero, sub_zero] at h2
      linarith
  rcases hX u Y v honX with hv1 | hvm1
  · have : s - 1 = s + 1 := (div_eq_iff hsp1).mp hv1 |>.trans (one_mul _)
    linarith
  · have : s - 1 = -(s + 1) := by
      have h := (div_eq_iff hsp1).mp hvm1
      linarith
    linarith

end QuadraticAlgebraAndNoQuadFactor

section QuinticIrreducibility

private lemma has_root_of_natDegree_one {f : Polynomial ℚ} (hdeg : f.natDegree = 1) :
    ∃ r : ℚ, f.eval r = 0 := by
  have hf0 : f ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hdeg
    omega
  set a : ℚ := f.coeff 1
  set b : ℚ := f.coeff 0
  have hlc : a ≠ 0 := by
    dsimp only [a]
    rw [← hdeg]
    exact Polynomial.leadingCoeff_ne_zero.mpr hf0
  refine ⟨-b / a, ?_⟩
  have hform : f = Polynomial.C a * Polynomial.X + Polynomial.C b := by
    ext n
    match n with
    | 0 => simp [a, b]
    | 1 => simp [a, b]
    | n + 2 =>
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
  rw [hform]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  field_simp [hlc]
  ring

private lemma irreducible_PQuintic_of_C_and_X
    (hC : ∀ z y : ℚ, OnCurveC z y → y = 0 ∨ y = 1 ∨ y = -1)
    (hX : ∀ u Y v : ℚ, OnCurveX u Y v → v = 1 ∨ v = -1)
    {s : ℚ} (hs0 : 0 < s) (hs1 : s ≠ 1) :
    Irreducible (PQuintic s) := by
  have hPdeg : (PQuintic s).natDegree = 5 := (PQuintic_monic_and_natDegree s).2
  have hP0 : PQuintic s ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hPdeg
    omega
  have hnoRoot := no_rational_root_of_hC hC hs0 hs1
  have hnoQuad := no_quad_factor_of_hX hX hs0 hs1 hnoRoot
  refine ⟨fun hPu => ?_, fun f g hfg => ?_⟩
  · have := Polynomial.natDegree_eq_zero_of_isUnit hPu
    omega
  · have hf0 : f ≠ 0 := fun h0 => hP0 (by rw [hfg, h0, zero_mul])
    have hg0 : g ≠ 0 := fun h0 => hP0 (by rw [hfg, h0, mul_zero])
    have hsum : f.natDegree + g.natDegree = 5 := by
      have hnd := congrArg Polynomial.natDegree hfg
      rw [hPdeg, Polynomial.natDegree_mul hf0 hg0] at hnd
      exact hnd.symm
    by_cases hf_deg0 : f.natDegree = 0
    · exact Or.inl (isUnit_of_natDegree_zero hf0 hf_deg0)
    · by_cases hg_deg0 : g.natDegree = 0
      · exact Or.inr (isUnit_of_natDegree_zero hg0 hg_deg0)
      · exfalso
        have hcases : f.natDegree = 1 ∨ g.natDegree = 1 ∨ f.natDegree = 2 ∨ g.natDegree = 2 := by
          omega
        rcases hcases with hf1 | hg1 | hf2 | hg2
        · rcases has_root_of_natDegree_one hf1 with ⟨r, hr⟩
          exact hnoRoot r (by rw [hfg, Polynomial.eval_mul, hr, zero_mul])
        · rcases has_root_of_natDegree_one hg1 with ⟨r, hr⟩
          exact hnoRoot r (by rw [hfg, Polynomial.eval_mul, hr, mul_zero])
        · exact hnoQuad f hf2 ⟨g, hfg⟩
        · exact hnoQuad g hg2 ⟨f, by rw [mul_comm]; exact hfg⟩

end QuinticIrreducibility

/-- Complete algebraic reduction for Sharipov's second cuboid polynomial:
if all affine rational points on `C` and `X` are trivial, then `Q_{x,y}(t) ∈ ℤ[t]`
is irreducible for every pair of positive coprime integers `x ≠ y`. -/
theorem cuboid_irreducible_of_C_and_X
    (hC : ∀ z y : ℚ, OnCurveC z y → y = 0 ∨ y = 1 ∨ y = -1)
    (hX : ∀ u Y v : ℚ, OnCurveX u Y v → v = 1 ∨ v = -1)
    (x y : ℕ) (hcop : x.Coprime y) (hx : 0 < x) (hy : 0 < y) (hne : x ≠ y) :
    Irreducible (QPoly (x : ℤ) (y : ℤ)) := by
  have _ := hcop
  have hxq : (0 : ℚ) < (x : ℚ) := Nat.cast_pos.mpr hx
  have hyq : (0 : ℚ) < (y : ℚ) := Nat.cast_pos.mpr hy
  have hy_ne : (y : ℚ) ≠ 0 := ne_of_gt hyq
  set s : ℚ := (x : ℚ) ^ 2 / (y : ℚ) ^ 2
  have hs0 : 0 < s := by positivity
  have hs1 : s ≠ 1 := by
    intro h1
    have hsq : (x : ℚ) ^ 2 = (y : ℚ) ^ 2 := (div_eq_iff (pow_ne_zero 2 hy_ne)).mp h1 |>.trans (one_mul _)
    have hdiff : ((x : ℚ) - (y : ℚ)) * ((x : ℚ) + (y : ℚ)) = 0 := by linarith
    rcases mul_eq_zero.mp hdiff with hsub | hadd
    · have hxy : (x : ℚ) = (y : ℚ) := by linarith
      exact hne (Nat.cast_injective hxy)
    · linarith
  have hP_irr : Irreducible (PQuintic s) :=
    irreducible_PQuintic_of_C_and_X hC hX hs0 hs1
  have hQ_irr : Irreducible ((PQuintic s).comp (Polynomial.X ^ 2)) :=
    irreducible_comp_X_sq_of_irreducible hs0 hs1 hP_irr
  have hc_ne : (1 / (y : ℚ) ^ 2) ≠ 0 := div_ne_zero one_ne_zero (pow_ne_zero 2 hy_ne)
  have hScaled_irr : Irreducible (((PQuintic s).comp (Polynomial.X ^ 2)).comp
      (Polynomial.C (1 / (y : ℚ) ^ 2) * Polynomial.X)) := by
    exact (MulEquiv.irreducible_iff (scaleEquiv (1 / (y : ℚ) ^ 2) hc_ne).toMulEquiv).mpr hQ_irr
  have hUnit : IsUnit (Polynomial.C ((y : ℚ) ^ 20)) :=
    Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (pow_ne_zero 20 hy_ne))
  have hMap_irr : Irreducible ((QPoly (x : ℤ) (y : ℤ)).map (Int.castRingHom ℚ)) := by
    have hEq := QPoly_map_eq_scale (x : ℤ) (y : ℤ) (by simpa using hy_ne)
    simp only [Int.cast_natCast] at hEq
    rw [hEq]
    exact (associated_unit_mul_left _ _ hUnit).symm.irreducible hScaled_irr
  exact (QPoly_monic (x : ℤ) (y : ℤ)).isPrimitive.irreducible_of_irreducible_map_of_injective
    Int.cast_injective hMap_irr

end Conjectures.MathEncyclopedia.CuboidPolynomialTwo
