import Conjectures.Cuts.Refute1c83ec0f1012b38d0190a112.BaseRingAndMonic
import Conjectures.Cuts.Refute1c83ec0f1012b38d0190a112.GradedRingB
import Conjectures.Cuts.Refute1c83ec0f1012b38d0190a112.InterpolationPoly
import Conjectures.Cuts.Refute1c83ec0f1012b38d0190a112.InterpolationWeights
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Frobenius Traces, Twisted Maps Modulo Powers of `t`, and Weak `F`-Regularity Criterion

Original formalization of Section 5 (`Frobenius maps modulo powers of t and weak F-regularity`:
`lem:frobenius-power`, `prop:map` for `j = 0`, and `thm:weak`) of the CC BY 4.0 paper:
Claude Fable 5.2, ChatGPT-6 Pro, GPT-6.2 Astra, GPT-6.3 Astra, and Tomoya Kobayashi,
*Weakly F-regular local domains that are not strongly F-regular* (December 2026),
specialized to characteristic `p = 2` over `A = (ZMod 2)[t]_{(t)}`.

This module constructs:
1. Explicit Frobenius traces `trPoly` on `(ZMod 2)[X]`, `trA` on `A = (ZMod 2)[X]_{(X)}`,
   and `trS` on `S = A[x, y, z]`, without introducing `F^e_*` module typeclasses.
2. Lemma `lem:frobenius-power`: `(f, g)^(q * n + q - 1) ≤ ((f, g)^n)^{[q]}` for `q = 2^e`.
3. Proposition `prop:map` (`j = 0`): for fixed `ell ≥ 1`, `M ≥ 1`, `E`, there exist `e ≥ E`
   and an additive map `PhiB : B →+ B ⧸ (tB ^ M)` with `PhiB (b ^ (2^e) * h) = mk b * PhiB h`
   and `PhiB (deltaB ^ ell) = 1`.
4. Localization of `PhiB` to `PhiR : R →+ R ⧸ (tR ^ M)` on `R = B_{m_B}`, yielding the
   tight-closure consequence `mem_sup_span_tR_pow_of_delta_tight`: if
   `(algebraMap B R deltaB) ^ ell * w ^ (2^e) ∈ I^{[2^e]}` for all `e ≥ E`, then
   `w ∈ I ⊔ (tR ^ M)` for every `M ≥ 1`.
-/

namespace Conjectures.Cuts.Refute1c83ec0f1012b38d0190a112

/-! ## Part 0: Characteristic-2 Frobenius Power Identities -/

private theorem two_eq_zero_of_char2 {T : Type*} [CommRing T] [CharP T 2] :
    (2 : T) = 0 := by
  exact_mod_cast CharP.cast_eq_zero T 2

private theorem add_pow_two_of_char2 {T : Type*} [CommRing T] [CharP T 2] (a b : T) :
    (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
  calc
    (a + b) ^ 2 = a ^ 2 + b ^ 2 + (2 : T) * (a * b) := by ring
    _ = a ^ 2 + b ^ 2 := by rw [two_eq_zero_of_char2, zero_mul, add_zero]

private theorem add_pow_two_pow {T : Type*} [CommRing T] [CharP T 2] (e : ℕ) (a b : T) :
    (a + b) ^ (2 ^ e) = a ^ (2 ^ e) + b ^ (2 ^ e) := by
  induction e with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, ih, pow_mul, pow_mul, add_pow_two_of_char2]

private theorem sum_pow_two_pow {T : Type*} [CommRing T] [CharP T 2] {ι : Type*}
    (e : ℕ) (s : Finset ι) (f : ι → T) :
    (∑ i ∈ s, f i) ^ (2 ^ e) = ∑ i ∈ s, (f i) ^ (2 ^ e) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [zero_pow (pow_ne_zero e (by decide : (2 : ℕ) ≠ 0))]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, add_pow_two_pow, ih, Finset.sum_insert ha]

private theorem zmod2_sq (c : ZMod 2) : c ^ 2 = c := by
  fin_cases c <;> rfl

private theorem zmod2_pow_two_pow (e : ℕ) (c : ZMod 2) : c ^ (2 ^ e) = c := by
  induction e with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, ih, zmod2_sq]

/-- Frobenius power `J^{[2^e]}` of an ideal `J` in a commutative ring. -/
noncomputable def frobIdeal {T : Type*} [CommRing T] (e : ℕ) (J : Ideal T) : Ideal T :=
  Ideal.span ((fun a : T => a ^ (2 ^ e)) '' (J : Set T))

/-! ## Part 1: Explicit Frobenius Traces `trPoly`, `trA`, and `trS` -/

/-! ### 1A. Frobenius trace `trPoly` on `P1 = (ZMod 2)[X]` -/

private theorem poly_ext_p1 {p q : P1} (h : ∀ k : ℕ, p.coeff k = q.coeff k) : p = q :=
  AddMonoidAlgebra.ext (Finsupp.ext h)

private noncomputable def trPolyFun (e : ℕ) (p : P1) : P1 :=
  ∑ k ∈ Finset.range (p.natDegree + 1),
    Polynomial.monomial k (p.coeff (2 ^ e * k + (2 ^ e - 1)))

private theorem trPolyFun_coeff (e : ℕ) (p : P1) (k : ℕ) :
    (trPolyFun e p).coeff k = p.coeff (2 ^ e * k + (2 ^ e - 1)) := by
  unfold trPolyFun
  rw [Polynomial.finsetSum_coeff]
  by_cases hk : k < p.natDegree + 1
  · rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hbk
      rw [Polynomial.coeff_monomial_apply, ite_eq_right hbk]
    · intro hnot
      exact absurd (Finset.mem_range.mpr hk) hnot
  · rw [Finset.sum_eq_zero]
    · symm
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      have hq : 1 ≤ 2 ^ e := Nat.one_le_two_pow
      have hle : k ≤ 2 ^ e * k := Nat.le_mul_of_pos_left k hq
      omega
    · intro b hb
      have hbk : b ≠ k := by
        have := Finset.mem_range.mp hb
        omega
      rw [Polynomial.coeff_monomial_apply, ite_eq_right hbk]

/-- Explicit Frobenius trace on `(ZMod 2)[X]` extracting the `X^(2^e - 1)` coordinate. -/
noncomputable def trPoly (e : ℕ) : P1 →+ P1 where
  toFun := trPolyFun e
  map_zero' := by
    apply poly_ext_p1
    intro k
    rw [trPolyFun_coeff]
    simp
  map_add' p q := by
    apply poly_ext_p1
    intro k
    simp only [Polynomial.coeff_add, trPolyFun_coeff]

theorem trPoly_coeff (e : ℕ) (p : P1) (k : ℕ) :
    (trPoly e p).coeff k = p.coeff (2 ^ e * k + (2 ^ e - 1)) :=
  trPolyFun_coeff e p k

private theorem coeff_pow_two_pow_P1 (e : ℕ) (a : P1) (m : ℕ) :
    (a ^ (2 ^ e)).coeff m =
      if 2 ^ e ∣ m then a.coeff (m / 2 ^ e) else 0 := by
  have ha : a = ∑ i ∈ Finset.range (a.natDegree + 1), Polynomial.monomial i (a.coeff i) :=
    a.as_sum_range
  have hpow : a ^ (2 ^ e) =
      ∑ i ∈ Finset.range (a.natDegree + 1), Polynomial.monomial (2 ^ e * i) (a.coeff i) := by
    conv_lhs => rw [ha]
    rw [sum_pow_two_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.monomial_pow, zmod2_pow_two_pow, mul_comm]
  rw [hpow, Polynomial.finsetSum_coeff]
  have hq : 0 < 2 ^ e := pow_pos (by decide) e
  split_ifs with hdvd
  · rcases hdvd with ⟨k, rfl⟩
    have hdiv : 2 ^ e * k / 2 ^ e = k := Nat.mul_div_right k hq
    rw [hdiv]
    by_cases hk : k < a.natDegree + 1
    · rw [Finset.sum_eq_single k]
      · simp
      · intro i _ hik
        have hne : 2 ^ e * i ≠ 2 ^ e * k := fun h => hik (Nat.eq_of_mul_eq_mul_left hq h)
        rw [Polynomial.coeff_monomial_apply, ite_eq_right hne]
      · intro hnot
        exact absurd (Finset.mem_range.mpr hk) hnot
    · rw [Finset.sum_eq_zero]
      · symm
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      · intro i hi
        have hik : i ≠ k := by
          have := Finset.mem_range.mp hi
          omega
        have hne : 2 ^ e * i ≠ 2 ^ e * k := fun h => hik (Nat.eq_of_mul_eq_mul_left hq h)
        rw [Polynomial.coeff_monomial_apply, ite_eq_right hne]
  · refine Finset.sum_eq_zero fun i _ => ?_
    have hne : 2 ^ e * i ≠ m := fun h => hdvd ⟨i, h.symm⟩
    rw [Polynomial.coeff_monomial_apply, ite_eq_right hne]

theorem trPoly_frob_mul (e : ℕ) (a b : P1) :
    trPoly e (a ^ (2 ^ e) * b) = a * trPoly e b := by
  set q := 2 ^ e
  have hq : 1 ≤ q := Nat.one_le_two_pow
  have hq0 : 0 < q := by omega
  apply poly_ext_p1
  intro k
  rw [trPoly_coeff, Polynomial.coeff_mul, Polynomial.coeff_mul]
  have hsub :
      ∑ p ∈ Finset.antidiagonal (q * k + (q - 1)), (a ^ q).coeff p.1 * b.coeff p.2 =
        ∑ p ∈ (Finset.antidiagonal (q * k + (q - 1))).filter (fun p => q ∣ p.1),
          (a ^ q).coeff p.1 * b.coeff p.2 := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun p _ hp => ?_
    have hndvd : ¬ q ∣ p.1 := fun hd => hp (Finset.mem_filter.mpr ⟨‹_›, hd⟩)
    rw [coeff_pow_two_pow_P1, ite_eq_right hndvd, zero_mul]
  rw [hsub]
  symm
  refine Finset.sum_bij (fun p _ => (q * p.1, q * p.2 + (q - 1))) ?_ ?_ ?_ ?_
  · intro p hp
    have hpk : p.1 + p.2 = k := Finset.mem_antidiagonal.mp hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr ?_, ⟨p.1, rfl⟩⟩
    calc
      q * p.1 + (q * p.2 + (q - 1)) = q * (p.1 + p.2) + (q - 1) := by ring
      _ = q * k + (q - 1) := by rw [hpk]
  · intro p₁ _ p₂ _ heq
    have h1 : q * p₁.1 = q * p₂.1 := congrArg Prod.fst heq
    have h2 : q * p₁.2 + (q - 1) = q * p₂.2 + (q - 1) := congrArg Prod.snd heq
    have hf : p₁.1 = p₂.1 := Nat.eq_of_mul_eq_mul_left hq0 h1
    have hs : p₁.2 = p₂.2 := Nat.eq_of_mul_eq_mul_left hq0 (by omega)
    exact Prod.ext hf hs
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hanti, ⟨i, hi⟩⟩
    have hsum : p.1 + p.2 = q * k + (q - 1) := Finset.mem_antidiagonal.mp hanti
    have hi_le : i ≤ k := by
      by_contra hlt
      have h1 : k + 1 ≤ i := by omega
      have h2 : q * (k + 1) ≤ q * i := Nat.mul_le_mul_left q h1
      have h3 : q * (k + 1) = q * k + q := by ring
      omega
    refine ⟨(i, k - i), Finset.mem_antidiagonal.mpr (by omega), ?_⟩
    refine Prod.ext hi.symm ?_
    dsimp only
    have hmul : q * (k - i) + q * i = q * k := by
      rw [← mul_add, Nat.sub_add_cancel hi_le]
    omega
  · intro p _
    rw [coeff_pow_two_pow_P1, ite_eq_left ⟨p.1, rfl⟩, Nat.mul_div_right p.1 hq0, trPoly_coeff]

theorem trPoly_X_pow_pred (e : ℕ) :
    trPoly e (Polynomial.X ^ (2 ^ e - 1)) = 1 := by
  have hq : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  apply poly_ext_p1
  intro k
  rw [trPoly_coeff, Polynomial.coeff_X_pow, Polynomial.coeff_one]
  by_cases hk : k = 0
  · subst hk
    simp
  · have hne : 2 ^ e * k + (2 ^ e - 1) ≠ 2 ^ e - 1 := by
      have hpos : 0 < 2 ^ e * k := Nat.mul_pos (by omega) (Nat.pos_of_ne_zero hk)
      omega
    rw [ite_eq_right hne, ite_eq_right hk]

theorem trPoly_X_pow_mul (e M : ℕ) (p : P1) :
    trPoly e (Polynomial.X ^ (M * 2 ^ e) * p) = Polynomial.X ^ M * trPoly e p := by
  rw [pow_mul, trPoly_frob_mul]

/-! ### 1B. Frobenius trace `trA` on `A = (ZMod 2)[X]_{(X)}` -/

private theorem localization_mk_pow {R₀ : Type*} [CommRing R₀] {M : Submonoid R₀}
    (a : R₀) (s : M) (n : ℕ) :
    Localization.mk a s ^ n = Localization.mk (a ^ n) (s ^ n) := by
  induction n with
  | zero =>
    simp [Localization.mk_one]
  | succ k ih =>
    rw [pow_succ, ih, Localization.mk_mul, pow_succ, pow_succ]

private theorem primeCompl_ne_zero_P1 (u : primeX.primeCompl) : (u : P1) ≠ 0 := by
  intro h0
  exact u.2 (h0 ▸ Ideal.zero_mem primeX)

private theorem trA_wellDef (e : ℕ) {p₁ p₂ : P1} {u₁ u₂ : primeX.primeCompl}
    (h : Localization.r primeX.primeCompl (p₁, u₁) (p₂, u₂)) :
    Localization.mk (trPoly e (p₁ * (u₁ : P1) ^ (2 ^ e - 1))) u₁ =
      Localization.mk (trPoly e (p₂ * (u₂ : P1) ^ (2 ^ e - 1))) u₂ := by
  set q := 2 ^ e
  have hq : 1 ≤ q := Nat.one_le_two_pow
  rw [Localization.r_iff_exists] at h
  rcases h with ⟨c, hc⟩
  have hrel : (u₂ : P1) * p₁ = (u₁ : P1) * p₂ :=
    mul_left_cancel₀ (primeCompl_ne_zero_P1 c) hc
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul]
  rw [← trPoly_frob_mul, ← trPoly_frob_mul]
  congr 1
  have hu1 : (u₁ : P1) ^ q = (u₁ : P1) * (u₁ : P1) ^ (q - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hq, pow_succ, mul_comm]
  have hu2 : (u₂ : P1) ^ q = (u₂ : P1) * (u₂ : P1) ^ (q - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hq, pow_succ, mul_comm]
  calc
    (u₂ : P1) ^ q * (p₁ * (u₁ : P1) ^ (q - 1))
      = ((u₂ : P1) * p₁) * ((u₁ : P1) ^ (q - 1) * (u₂ : P1) ^ (q - 1)) := by
          rw [hu2]; ring
    _ = ((u₁ : P1) * p₂) * ((u₁ : P1) ^ (q - 1) * (u₂ : P1) ^ (q - 1)) := by
          rw [hrel]
    _ = (u₁ : P1) ^ q * (p₂ * (u₂ : P1) ^ (q - 1)) := by
          rw [hu1]; ring

/-- Explicit Frobenius trace on the DVR `A = (ZMod 2)[X]_{(X)}`. -/
noncomputable def trA (e : ℕ) : A →+ A where
  toFun a :=
    Localization.liftOn a
      (fun p u => Localization.mk (trPoly e (p * (u : P1) ^ (2 ^ e - 1))) u)
      (trA_wellDef e)
  map_zero' := by
    rw [← Localization.mk_zero (1 : primeX.primeCompl), Localization.liftOn_mk]
    simp [Localization.mk_zero]
  map_add' x y := by
    induction x using Localization.induction_on with
    | H x =>
      induction y using Localization.induction_on with
      | H y =>
        rcases x with ⟨p₁, u₁⟩
        rcases y with ⟨p₂, u₂⟩
        set q := 2 ^ e
        have hq : 1 ≤ q := Nat.one_le_two_pow
        have hu1 : (u₁ : P1) ^ q = (u₁ : P1) * (u₁ : P1) ^ (q - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hq, pow_succ, mul_comm]
        have hu2 : (u₂ : P1) ^ q = (u₂ : P1) * (u₂ : P1) ^ (q - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hq, pow_succ, mul_comm]
        rw [Localization.add_mk, Localization.liftOn_mk, Localization.liftOn_mk,
          Localization.liftOn_mk, Localization.add_mk]
        dsimp only
        congr 1
        have hsplit :
            ((u₁ : P1) * p₂ + (u₂ : P1) * p₁) * ((u₁ * u₂ : primeX.primeCompl) : P1) ^ (q - 1) =
              (u₁ : P1) ^ q * (p₂ * (u₂ : P1) ^ (q - 1)) +
                (u₂ : P1) ^ q * (p₁ * (u₁ : P1) ^ (q - 1)) := by
          rw [Submonoid.coe_mul, mul_pow, hu1, hu2]
          ring
        rw [hsplit, map_add, trPoly_frob_mul, trPoly_frob_mul]

theorem trA_mk (e : ℕ) (p : P1) (u : primeX.primeCompl) :
    trA e (Localization.mk p u) =
      Localization.mk (trPoly e (p * (u : P1) ^ (2 ^ e - 1))) u := by
  simp only [trA, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Localization.liftOn_mk]

theorem trA_algebraMap (e : ℕ) (p : P1) :
    trA e (algebraMap P1 A p) = algebraMap P1 A (trPoly e p) := by
  rw [← Localization.mk_one_eq_algebraMap, trA_mk, ← Localization.mk_one_eq_algebraMap]
  simp

theorem trA_frob_mul (e : ℕ) (a b : A) :
    trA e (a ^ (2 ^ e) * b) = a * trA e b := by
  set q := 2 ^ e
  have hq : 1 ≤ q := Nat.one_le_two_pow
  induction a using Localization.induction_on with
  | H x =>
    induction b using Localization.induction_on with
    | H y =>
      rcases x with ⟨p₁, u₁⟩
      rcases y with ⟨p₂, u₂⟩
      rw [localization_mk_pow, Localization.mk_mul, trA_mk, trA_mk, Localization.mk_mul]
      have hexp :
          p₁ ^ q * p₂ * (((u₁ ^ q * u₂ : primeX.primeCompl) : P1) ^ (q - 1)) =
            (p₁ * (u₁ : P1) ^ (q - 1)) ^ q * (p₂ * (u₂ : P1) ^ (q - 1)) := by
        rw [Submonoid.coe_mul, SubmonoidClass.coe_pow, mul_pow, ← pow_mul, mul_pow, ← pow_mul,
          mul_comm q (q - 1)]
        ring
      rw [hexp, trPoly_frob_mul]
      rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      refine ⟨1, ?_⟩
      have hu1 : (u₁ : P1) ^ q = (u₁ : P1) * (u₁ : P1) ^ (q - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hq, pow_succ, mul_comm]
      simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, SubmonoidClass.coe_pow]
      rw [hu1]
      ring

theorem trA_tA_pow_pred (e : ℕ) :
    trA e (tA ^ (2 ^ e - 1)) = 1 := by
  rw [tA, ← map_pow, trA_algebraMap, trPoly_X_pow_pred, map_one]

theorem trA_tA_pow_mul (e M : ℕ) (a : A) :
    trA e (tA ^ (M * 2 ^ e) * a) = tA ^ M * trA e a := by
  rw [pow_mul, trA_frob_mul]

theorem ev0_trA_tA_pow_pred_mul (e : ℕ) (a : A) :
    ev0 (trA e (tA ^ (2 ^ e - 1) * a)) = ev0 a := by
  set q := 2 ^ e
  have hq : 1 ≤ q := Nat.one_le_two_pow
  let c : A := algebraMap P1 A (Polynomial.C (ev0 a))
  have hc_ev : ev0 c = ev0 a := by simp [c]
  have hdvd : tA ∣ a - c := by
    rw [tA_dvd_iff_ev0_eq_zero, map_sub, hc_ev, sub_self]
  rcases hdvd with ⟨b, hb⟩
  have ha_eq : a = c + tA * b := by
    calc
      a = c + (a - c) := by ring
      _ = c + tA * b := by rw [hb]
  have hc_pow : c ^ q = c := by
    dsimp only [c]
    rw [← map_pow, ← Polynomial.C_pow, zmod2_pow_two_pow]
  have htq : tA ^ (q - 1) * tA = tA ^ q := by
    conv_rhs => rw [← Nat.sub_add_cancel hq, pow_succ]
  have hterm1 : trA e (tA ^ (q - 1) * c) = c := by
    conv_lhs => rw [mul_comm, ← hc_pow]
    rw [trA_frob_mul, trA_tA_pow_pred, mul_one]
  have hterm2 : trA e (tA ^ (q - 1) * (tA * b)) = tA * trA e b := by
    rw [← mul_assoc, htq]
    have h1 : tA ^ q * b = tA ^ (1 * q) * b := by simp
    rw [h1, trA_tA_pow_mul, pow_one]
  conv_lhs => rw [ha_eq]
  rw [mul_add, map_add, hterm1, hterm2, map_add, map_mul, hc_ev, ev0_tA, zero_mul, add_zero]

/-! ### 1C. Frobenius trace `trS` on `S = A[x, y, z]` -/

/-- The shift exponent `(2^e - 1, 2^e - 1, 2^e - 1)` in `Fin 3 →₀ ℕ`. -/
noncomputable def shiftMon (e : ℕ) : Fin 3 →₀ ℕ :=
  mkMon (2 ^ e - 1) (2 ^ e - 1) (2 ^ e - 1)

@[simp]
theorem shiftMon_apply (e : ℕ) (i : Fin 3) : shiftMon e i = 2 ^ e - 1 := by
  fin_cases i <;> rfl

private theorem div_shift_eq (e : ℕ) (m : Fin 3 →₀ ℕ) :
    mkMon ((2 ^ e • m + shiftMon e) 0 / 2 ^ e)
          ((2 ^ e • m + shiftMon e) 1 / 2 ^ e)
          ((2 ^ e • m + shiftMon e) 2 / 2 ^ e) = m := by
  have hq : 0 < 2 ^ e := pow_pos (by decide) e
  have hlt : 2 ^ e - 1 < 2 ^ e := Nat.sub_lt hq Nat.one_pos
  have hcoord : ∀ i : Fin 3, (2 ^ e • m + shiftMon e) i / 2 ^ e = m i := fun i => by
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      shiftMon_apply]
    rw [Nat.mul_add_div hq, Nat.div_eq_of_lt hlt, add_zero]
  ext i
  fin_cases i
  · simpa using hcoord 0
  · simpa using hcoord 1
  · simpa using hcoord 2

private noncomputable def trSFun (e : ℕ) (f : S) : S :=
  ∑ m ∈ f.support.image (fun d => mkMon (d 0 / 2 ^ e) (d 1 / 2 ^ e) (d 2 / 2 ^ e)),
    MvPolynomial.monomial m (trA e (f.coeff (2 ^ e • m + shiftMon e)))

private theorem trSFun_coeff (e : ℕ) (f : S) (m : Fin 3 →₀ ℕ) :
    (trSFun e f).coeff m = trA e (f.coeff (2 ^ e • m + shiftMon e)) := by
  unfold trSFun
  rw [MvPolynomial.coeff_sum]
  set suppImg := f.support.image (fun d => mkMon (d 0 / 2 ^ e) (d 1 / 2 ^ e) (d 2 / 2 ^ e))
  by_cases hm : m ∈ suppImg
  · rw [Finset.sum_eq_single m]
    · simp
    · intro b _ hbm
      rw [MvPolynomial.coeff_monomial, ite_eq_right hbm]
    · intro hnot
      exact absurd hm hnot
  · rw [Finset.sum_eq_zero]
    · symm
      have h0 : f.coeff (2 ^ e • m + shiftMon e) = 0 := by
        by_contra hne
        have hsupp : 2 ^ e • m + shiftMon e ∈ f.support :=
          MvPolynomial.mem_support_iff.mpr hne
        apply hm
        exact Finset.mem_image.mpr ⟨2 ^ e • m + shiftMon e, hsupp, div_shift_eq e m⟩
      rw [h0, map_zero]
    · intro b hb
      have hbm : b ≠ m := fun h => hm (h ▸ hb)
      rw [MvPolynomial.coeff_monomial, ite_eq_right hbm]

/-- Explicit Frobenius trace on `S = A[x, y, z]` extracting the `(t x y z)^(2^e - 1)` coordinate. -/
noncomputable def trS (e : ℕ) : S →+ S where
  toFun := trSFun e
  map_zero' := by
    ext m
    rw [trSFun_coeff]
    simp
  map_add' f g := by
    ext m
    simp [trSFun_coeff]

theorem trS_coeff (e : ℕ) (f : S) (m : Fin 3 →₀ ℕ) :
    (trS e f).coeff m = trA e (f.coeff (2 ^ e • m + shiftMon e)) :=
  trSFun_coeff e f m

private theorem mv_monomial_pow (m : Fin 3 →₀ ℕ) (c : A) (n : ℕ) :
    (MvPolynomial.monomial m c) ^ n = MvPolynomial.monomial (n • m) (c ^ n) := by
  induction n with
  | zero =>
    simp [MvPolynomial.monomial_zero']
  | succ k ih =>
    rw [pow_succ, ih, MvPolynomial.monomial_mul_monomial, pow_succ, succ_nsmul]

private theorem smul_fin3_injective (e : ℕ) :
    Function.Injective (fun m : Fin 3 →₀ ℕ => 2 ^ e • m) := by
  have hq : 0 < 2 ^ e := pow_pos (by decide) e
  intro m₁ m₂ heq
  ext i
  have hi := congrArg (fun u : Fin 3 →₀ ℕ => u i) heq
  simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hi
  exact Nat.eq_of_mul_eq_mul_left hq hi

private theorem coeff_pow_two_pow_S (e : ℕ) (a : S) (d : Fin 3 →₀ ℕ) :
    (a ^ (2 ^ e)).coeff d =
      if ∀ i : Fin 3, 2 ^ e ∣ d i then
        (a.coeff (mkMon (d 0 / 2 ^ e) (d 1 / 2 ^ e) (d 2 / 2 ^ e))) ^ (2 ^ e)
      else 0 := by
  have ha : a = ∑ m ∈ a.support, MvPolynomial.monomial m (a.coeff m) := a.as_sum
  have hpow : a ^ (2 ^ e) =
      ∑ m ∈ a.support, MvPolynomial.monomial (2 ^ e • m) ((a.coeff m) ^ (2 ^ e)) := by
    conv_lhs => rw [ha]
    rw [sum_pow_two_pow]
    refine Finset.sum_congr rfl fun m _ => mv_monomial_pow m (a.coeff m) (2 ^ e)
  rw [hpow, MvPolynomial.coeff_sum]
  split_ifs with hdvd
  · set m0 : Fin 3 →₀ ℕ := mkMon (d 0 / 2 ^ e) (d 1 / 2 ^ e) (d 2 / 2 ^ e)
    have hm0 : 2 ^ e • m0 = d := by
      ext i
      fin_cases i
      · simpa [m0] using Nat.mul_div_cancel' (hdvd 0)
      · simpa [m0] using Nat.mul_div_cancel' (hdvd 1)
      · simpa [m0] using Nat.mul_div_cancel' (hdvd 2)
    by_cases hmem : m0 ∈ a.support
    · rw [Finset.sum_eq_single m0]
      · rw [hm0, MvPolynomial.coeff_monomial, ite_eq_left rfl]
      · intro m _ hmm0
        have hne : 2 ^ e • m ≠ d := fun h => hmm0 (smul_fin3_injective e (h.trans hm0.symm))
        rw [MvPolynomial.coeff_monomial, ite_eq_right hne]
      · intro hnot
        exact absurd hmem hnot
    · rw [Finset.sum_eq_zero]
      · have h0 : a.coeff m0 = 0 := MvPolynomial.notMem_support_iff.mp hmem
        rw [h0, zero_pow (pow_ne_zero e (by decide : (2 : ℕ) ≠ 0))]
      · intro m hm
        have hne : 2 ^ e • m ≠ d := fun h =>
          hmem (smul_fin3_injective e (h.trans hm0.symm) ▸ hm)
        rw [MvPolynomial.coeff_monomial, ite_eq_right hne]
  · refine Finset.sum_eq_zero fun m _ => ?_
    have hne : 2 ^ e • m ≠ d := by
      intro h
      apply hdvd
      intro i
      rw [← h]
      exact ⟨m i, rfl⟩
    rw [MvPolynomial.coeff_monomial, ite_eq_right hne]

theorem trS_frob_mul (e : ℕ) (a b : S) :
    trS e (a ^ (2 ^ e) * b) = a * trS e b := by
  set q := 2 ^ e
  have hq : 1 ≤ q := Nat.one_le_two_pow
  have hq0 : 0 < q := by omega
  ext m
  rw [trS_coeff, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul, map_sum]
  have hsub :
      ∑ p ∈ Finset.antidiagonal (q • m + shiftMon e),
          trA e ((a ^ q).coeff p.1 * b.coeff p.2) =
        ∑ p ∈ (Finset.antidiagonal (q • m + shiftMon e)).filter
            (fun p => ∀ i : Fin 3, q ∣ p.1 i),
          trA e ((a ^ q).coeff p.1 * b.coeff p.2) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot => ?_
    have hndvd : ¬ ∀ i : Fin 3, q ∣ p.1 i := fun hd => hnot (Finset.mem_filter.mpr ⟨hp, hd⟩)
    rw [coeff_pow_two_pow_S, ite_eq_right hndvd, zero_mul, map_zero]
  rw [hsub]
  symm
  refine Finset.sum_bij (fun p _ => (q • p.1, q • p.2 + shiftMon e)) ?_ ?_ ?_ ?_
  · intro p hp
    have hpm : p.1 + p.2 = m := Finset.mem_antidiagonal.mp hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr ?_, fun i => ⟨p.1 i, rfl⟩⟩
    rw [← add_assoc, ← smul_add, hpm]
  · intro p₁ _ p₂ _ heq
    have h1 : q • p₁.1 = q • p₂.1 := congrArg Prod.fst heq
    have h2 : q • p₁.2 + shiftMon e = q • p₂.2 + shiftMon e := congrArg Prod.snd heq
    have hf : p₁.1 = p₂.1 := smul_fin3_injective e h1
    have hs : p₁.2 = p₂.2 := smul_fin3_injective e (add_right_cancel h2)
    exact Prod.ext hf hs
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hanti, hdvd⟩
    have hsum : p.1 + p.2 = q • m + shiftMon e := Finset.mem_antidiagonal.mp hanti
    set m₁ : Fin 3 →₀ ℕ := mkMon (p.1 0 / q) (p.1 1 / q) (p.1 2 / q)
    have hp1 : q • m₁ = p.1 := by
      ext i
      fin_cases i
      · simpa [m₁] using Nat.mul_div_cancel' (hdvd 0)
      · simpa [m₁] using Nat.mul_div_cancel' (hdvd 1)
      · simpa [m₁] using Nat.mul_div_cancel' (hdvd 2)
    have hle : ∀ i : Fin 3, m₁ i ≤ m i := by
      intro i
      have hi := congrArg (fun u : Fin 3 →₀ ℕ => u i) hsum
      have hp1i := congrArg (fun u : Fin 3 →₀ ℕ => u i) hp1
      simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        shiftMon_apply] at hi hp1i
      by_contra hlt
      have h1 : m i + 1 ≤ m₁ i := by omega
      have h2 : q * (m i + 1) ≤ q * m₁ i := Nat.mul_le_mul_left q h1
      have h3 : q * (m i + 1) = q * m i + q := by ring
      omega
    set m₂ : Fin 3 →₀ ℕ := mkMon (m 0 - m₁ 0) (m 1 - m₁ 1) (m 2 - m₁ 2)
    have hm12 : m₁ + m₂ = m := by
      ext i
      fin_cases i
      · exact Nat.add_sub_of_le (hle 0)
      · exact Nat.add_sub_of_le (hle 1)
      · exact Nat.add_sub_of_le (hle 2)
    refine ⟨(m₁, m₂), Finset.mem_antidiagonal.mpr hm12, Prod.ext hp1 ?_⟩
    ext i
    have hi := congrArg (fun u : Fin 3 →₀ ℕ => u i) hsum
    have hp1i := congrArg (fun u : Fin 3 →₀ ℕ => u i) hp1
    have hm12i := congrArg (fun u : Fin 3 →₀ ℕ => u i) hm12
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      shiftMon_apply] at hi hp1i hm12i ⊢
    nlinarith
  · intro p _
    have hdiv_eq :
        mkMon ((q • p.1) 0 / q) ((q • p.1) 1 / q) ((q • p.1) 2 / q) = p.1 := by
      ext i
      fin_cases i
      · simpa using Nat.mul_div_right (p.1 0) hq0
      · simpa using Nat.mul_div_right (p.1 1) hq0
      · simpa using Nat.mul_div_right (p.1 2) hq0
    rw [coeff_pow_two_pow_S, ite_eq_left (fun i => ⟨p.1 i, rfl⟩), hdiv_eq, trA_frob_mul, trS_coeff]

theorem trS_tA_pow_mul (e M : ℕ) (f : S) :
    trS e (MvPolynomial.C (tA ^ (M * 2 ^ e)) * f) = MvPolynomial.C (tA ^ M) * trS e f := by
  have hC : MvPolynomial.C (tA ^ (M * 2 ^ e)) = (MvPolynomial.C (tA ^ M) : S) ^ (2 ^ e) := by
    rw [← map_pow, pow_mul]
  rw [hC, trS_frob_mul]

private theorem deltaVar_eq_monomial :
    (deltaVar : S) = MvPolynomial.monomial (mkMon 1 1 1) 1 := by
  have hx : (xVar : S) = MvPolynomial.monomial (mkMon 1 0 0) 1 := by
    unfold xVar MvPolynomial.X
    refine congrArg (fun d => MvPolynomial.monomial d (1 : A)) ?_
    ext i
    fin_cases i <;> simp
  have hy : (yVar : S) = MvPolynomial.monomial (mkMon 0 1 0) 1 := by
    unfold yVar MvPolynomial.X
    refine congrArg (fun d => MvPolynomial.monomial d (1 : A)) ?_
    ext i
    fin_cases i <;> simp
  have hz : (zVar : S) = MvPolynomial.monomial (mkMon 0 0 1) 1 := by
    unfold zVar MvPolynomial.X
    refine congrArg (fun d => MvPolynomial.monomial d (1 : A)) ?_
    ext i
    fin_cases i <;> simp
  rw [deltaVar, hx, hy, hz, MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial,
    mul_one, mul_one]
  refine congrArg (fun d => MvPolynomial.monomial d (1 : A)) ?_
  ext i
  fin_cases i <;> rfl

theorem trS_C_tA_mul_delta (e : ℕ) :
    trS e (MvPolynomial.C (tA ^ (2 ^ e - 1)) * deltaVar ^ (2 ^ e - 1)) = 1 := by
  have hpow : (deltaVar : S) ^ (2 ^ e - 1) = MvPolynomial.monomial (shiftMon e) 1 := by
    rw [deltaVar_eq_monomial, mv_monomial_pow, one_pow]
    refine congrArg (fun d => MvPolynomial.monomial d (1 : A)) ?_
    ext i
    fin_cases i <;> simp [shiftMon]
  have hmon :
      MvPolynomial.C (tA ^ (2 ^ e - 1)) * (deltaVar : S) ^ (2 ^ e - 1) =
        MvPolynomial.monomial (shiftMon e) (tA ^ (2 ^ e - 1)) := by
    rw [hpow, MvPolynomial.C_mul_monomial, mul_one]
  rw [hmon]
  ext m
  rw [trS_coeff, MvPolynomial.coeff_monomial, MvPolynomial.coeff_one]
  by_cases hm : m = 0
  · subst hm
    simp [trA_tA_pow_pred]
  · have hne : shiftMon e ≠ 2 ^ e • m + shiftMon e := by
      intro heq
      exact hm (by simpa using heq.symm)
    rw [ite_eq_right hne, map_zero, ite_eq_right (Ne.symm hm)]

theorem trS_isHomogeneous (e d : ℕ) {f : S}
    (hf : f.IsHomogeneous (2 ^ e * d + 3 * (2 ^ e - 1))) :
    (trS e f).IsHomogeneous d := by
  have hq : 0 < 2 ^ e := pow_pos (by decide) e
  intro m hm
  rw [trS_coeff] at hm
  have hf_ne : f.coeff (2 ^ e • m + shiftMon e) ≠ 0 := fun h0 => hm (by rw [h0, map_zero])
  have hdeg := hf hf_ne
  rw [weight_one_fin3] at hdeg ⊢
  simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    shiftMon_apply] at hdeg
  have heq : 2 ^ e * (m 0 + m 1 + m 2) = 2 ^ e * d := by nlinarith
  exact Nat.eq_of_mul_eq_mul_left hq heq

theorem trS_mem_of_mem_frobIdeal (e : ℕ) (J : Ideal S) {f : S} (hf : f ∈ frobIdeal e J) :
    trS e f ∈ J := by
  have hgen : ∀ x ∈ frobIdeal e J, ∀ r : S, trS e (r * x) ∈ J := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨a, ha, rfl⟩ r
      rw [mul_comm, trS_frob_mul]
      exact Ideal.mul_mem_right _ J ha
    · intro r
      rw [mul_zero, map_zero]
      exact Ideal.zero_mem J
    · intro x y _ _ hx hy r
      rw [mul_add, map_add]
      exact Ideal.add_mem J (hx r) (hy r)
    · intro c x _ hx r
      rw [smul_eq_mul, ← mul_assoc]
      exact hx (r * c)
  simpa only [one_mul] using hgen f hf 1

theorem trS_mem_ideal_sup_tA_pow (e M : ℕ) (J : Ideal S) {f : S}
    (hf : f ∈ frobIdeal e J ⊔ Ideal.span {MvPolynomial.C (tA ^ (M * 2 ^ e))}) :
    ∃ g : S, trS e f - tA ^ M • g ∈ J := by
  rcases Submodule.mem_sup.mp hf with ⟨u, hu, v, hv, rfl⟩
  rw [Ideal.mem_span_singleton] at hv
  rcases hv with ⟨q, rfl⟩
  refine ⟨trS e q, ?_⟩
  rw [map_add, trS_tA_pow_mul, MvPolynomial.smul_eq_C_mul, add_sub_cancel_right]
  exact trS_mem_of_mem_frobIdeal e J hu

/-! ## Part 2: Frobenius Power Inclusion (`lem:frobenius-power`) -/

private theorem span_pair_pow_le {T : Type*} [CommRing T] (f g : T) (N : ℕ) (K : Ideal T)
    (h : ∀ a b : ℕ, a + b = N → f ^ a * g ^ b ∈ K) :
    Ideal.span ({f, g} : Set T) ^ N ≤ K := by
  induction N generalizing K with
  | zero =>
    rw [pow_zero]
    have h1 : (1 : T) ∈ K := by simpa using h 0 0 rfl
    intro x _
    simpa only [mul_one] using Ideal.mul_mem_left K x h1
  | succ N ih =>
    rw [pow_succ]
    let Kf : Ideal T :=
      { carrier := {x : T | x * f ∈ K}, add_mem' := fun {x y} hx hy => by
          change (x + y) * f ∈ K
          rw [add_mul]
          exact Ideal.add_mem K hx hy
        zero_mem' := by
          change (0 : T) * f ∈ K
          rw [zero_mul]
          exact Ideal.zero_mem K
        smul_mem' := fun c x hx => by
          change c * x * f ∈ K
          rw [mul_assoc]
          exact Ideal.mul_mem_left K c hx }
    let Kg : Ideal T :=
      { carrier := {x : T | x * g ∈ K}, add_mem' := fun {x y} hx hy => by
          change (x + y) * g ∈ K
          rw [add_mul]
          exact Ideal.add_mem K hx hy
        zero_mem' := by
          change (0 : T) * g ∈ K
          rw [zero_mul]
          exact Ideal.zero_mem K
        smul_mem' := fun c x hx => by
          change c * x * g ∈ K
          rw [mul_assoc]
          exact Ideal.mul_mem_left K c hx }
    have hKf : Ideal.span ({f, g} : Set T) ^ N ≤ Kf := by
      apply ih Kf
      intro a b hab
      change f ^ a * g ^ b * f ∈ K
      have hre : f ^ a * g ^ b * f = f ^ (a + 1) * g ^ b := by rw [pow_succ]; ring
      rw [hre]
      exact h (a + 1) b (by omega)
    have hKg : Ideal.span ({f, g} : Set T) ^ N ≤ Kg := by
      apply ih Kg
      intro a b hab
      change f ^ a * g ^ b * g ∈ K
      have hre : f ^ a * g ^ b * g = f ^ a * g ^ (b + 1) := by rw [pow_succ]; ring
      rw [hre]
      exact h a (b + 1) (by omega)
    rw [Ideal.mul_le]
    intro x hx y hy
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · intro z hz
      rcases hz with rfl | rfl
      · exact hKf hx
      · exact hKg hx
    · rw [mul_zero]
      exact Ideal.zero_mem K
    · intro z₁ z₂ _ _ h1 h2
      rw [mul_add]
      exact Ideal.add_mem K h1 h2
    · intro c z _ hz
      rw [smul_eq_mul, mul_left_comm]
      exact Ideal.mul_mem_left K c hz

/-- Lemma `lem:frobenius-power`: for any 2-generated ideal `J = (f, g)`,
`J ^ (2^e * n + 2^e - 1) ≤ (J ^ n)^{[2^e]}`. -/
theorem span_pair_pow_le_frobIdeal {T : Type*} [CommRing T] (f g : T) (e n : ℕ) :
    Ideal.span ({f, g} : Set T) ^ (2 ^ e * n + 2 ^ e - 1) ≤
      frobIdeal e (Ideal.span ({f, g} : Set T) ^ n) := by
  set q := 2 ^ e
  have hq : 1 ≤ q := Nat.one_le_two_pow
  have hq0 : 0 < q := by omega
  apply span_pair_pow_le
  intro a b hab
  set a1 := a / q
  set r1 := Nat.mod a q
  set b1 := b / q
  set r2 := Nat.mod b q
  have ha : q * a1 + r1 = a := Nat.div_add_mod a q
  have hb : q * b1 + r2 = b := Nat.div_add_mod b q
  have hr1 : r1 < q := Nat.mod_lt a hq0
  have hr2 : r2 < q := Nat.mod_lt b hq0
  have hnle : n ≤ a1 + b1 := by
    by_contra hlt
    have h1 : a1 + b1 + 1 ≤ n := by omega
    have h2 : q * (a1 + b1 + 1) ≤ q * n := Nat.mul_le_mul_left q h1
    have h3 : q * (a1 + b1 + 1) = q * a1 + q * b1 + q := by ring
    omega
  have hfac : f ^ a * g ^ b = (f ^ r1 * g ^ r2) * (f ^ a1 * g ^ b1) ^ q := by
    rw [mul_pow, ← pow_mul, ← pow_mul]
    calc
      f ^ a * g ^ b = f ^ (r1 + a1 * q) * g ^ (r2 + b1 * q) := by
        rw [← ha, ← hb, mul_comm q a1, mul_comm q b1, add_comm r1, add_comm r2]
      _ = (f ^ r1 * g ^ r2) * (f ^ (a1 * q) * g ^ (b1 * q)) := by
        rw [pow_add, pow_add]; ring
  rw [hfac]
  have hfmem : f ∈ Ideal.span ({f, g} : Set T) := Ideal.subset_span (by simp)
  have hgmem : g ∈ Ideal.span ({f, g} : Set T) := Ideal.subset_span (by simp)
  have hbase : f ^ a1 * g ^ b1 ∈ Ideal.span ({f, g} : Set T) ^ n := by
    have hmul : f ^ a1 * g ^ b1 ∈ Ideal.span ({f, g} : Set T) ^ (a1 + b1) := by
      rw [pow_add]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hfmem a1) (Ideal.pow_mem_pow hgmem b1)
    exact Ideal.pow_le_pow_right hnle hmul
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨f ^ a1 * g ^ b1, hbase, rfl⟩)

/-! ## Part 3: Twisted Frobenius Map `PhiB` on `B` (`prop:map`, `j = 0`) -/

private theorem pow_mem_sup_of_mem_sup {T : Type*} [CommRing T] (I K : Ideal T) (k : ℕ)
    {a : T} (ha : a ∈ I ⊔ K) : a ^ k ∈ I ^ k ⊔ K := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero]
    exact Ideal.mem_sup_left (by simp)
  | succ k ih =>
    rcases Submodule.mem_sup.mp ih with ⟨u₁, hu₁, v₁, hv₁, h1⟩
    rcases Submodule.mem_sup.mp ha with ⟨u₂, hu₂, v₂, hv₂, h2⟩
    rw [pow_succ a k, pow_succ I k, ← h1, ← h2]
    have hexp : (u₁ + v₁) * (u₂ + v₂) = u₁ * u₂ + (u₁ * v₂ + v₁ * u₂ + v₁ * v₂) := by ring
    rw [hexp]
    refine Submodule.mem_sup.mpr ⟨u₁ * u₂, Ideal.mul_mem_mul hu₁ hu₂,
      u₁ * v₂ + v₁ * u₂ + v₁ * v₂, ?_, rfl⟩
    exact Ideal.add_mem K (Ideal.add_mem K (Ideal.mul_mem_left K u₁ hv₂)
      (Ideal.mul_mem_right u₂ K hv₁)) (Ideal.mul_mem_left K v₁ hv₂)

private theorem mul_mem_sup_of_mem_sup {T : Type*} [CommRing T] (I₁ I₂ K : Ideal T)
    {a b : T} (ha : a ∈ I₁ ⊔ K) (hb : b ∈ I₂) : a * b ∈ I₁ * I₂ ⊔ K := by
  rcases Submodule.mem_sup.mp ha with ⟨u, hu, v, hv, rfl⟩
  rw [add_mul]
  exact Submodule.mem_sup.mpr ⟨u * b, Ideal.mul_mem_mul hu hb, v * b, Ideal.mul_mem_right b K hv, rfl⟩

private theorem deltaVar_mem_Jx : (deltaVar : S) ∈ Jx tA := by
  have hx : (xVar : S) ∈ Jx tA := Ideal.subset_span (by simp)
  rw [deltaVar, mul_assoc]
  exact Ideal.mul_mem_right _ _ hx

private theorem deltaVar_mem_Jy : (deltaVar : S) ∈ Jy tA := by
  have hy : (yVar : S) ∈ Jy tA := Ideal.subset_span (by simp)
  have hre : (deltaVar : S) = yVar * (xVar * zVar) := by unfold deltaVar; ring
  rw [hre]
  exact Ideal.mul_mem_right _ _ hy

private theorem deltaVar_mem_Jz : (deltaVar : S) ∈ Jz tA := by
  have hz : (zVar : S) ∈ Jz tA := Ideal.subset_span (by simp)
  have hre : (deltaVar : S) = zVar * (xVar * yVar) := by unfold deltaVar; ring
  rw [hre]
  exact Ideal.mul_mem_right _ _ hz

private theorem deltaVar_isHomogeneous_S : (deltaVar : S).IsHomogeneous 3 := by
  unfold deltaVar xVar yVar zVar
  have hx := MvPolynomial.isHomogeneous_X A (0 : Fin 3)
  have hy := MvPolynomial.isHomogeneous_X A (1 : Fin 3)
  have hz := MvPolynomial.isHomogeneous_X A (2 : Fin 3)
  simpa using (hx.mul hy).mul hz

private theorem pow_add_C_mul {a b : S} (k : ℕ) :
    ∃ Q : S, (a + MvPolynomial.C tA * b) ^ k = a ^ k + MvPolynomial.C tA * Q := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    rcases ih with ⟨Q, hQ⟩
    refine ⟨Q * a + a ^ k * b + MvPolynomial.C tA * Q * b, ?_⟩
    rw [pow_succ, hQ, pow_succ]
    ring

private theorem eq_C_of_isHomogeneous_zero {f : S} (hf : f.IsHomogeneous 0) :
    f = MvPolynomial.C (f.coeff 0) := by
  ext d
  rw [MvPolynomial.coeff_C]
  split_ifs with hd
  · subst hd; rfl
  · by_contra hne
    have hdeg := hf hne
    rw [weight_one_fin3] at hdeg
    apply hd
    ext i
    fin_cases i <;> simp <;> omega

private theorem span_C_tA_pow_le {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    Ideal.span ({MvPolynomial.C (tA ^ k₂)} : Set S) ≤
      Ideal.span ({MvPolynomial.C (tA ^ k₁)} : Set S) := by
  rw [Ideal.span_singleton_le_span_singleton]
  refine ⟨MvPolynomial.C (tA ^ (k₂ - k₁)), ?_⟩
  rw [← map_mul, ← pow_add, Nat.add_sub_of_le hk]

private theorem twisted_G_mem_J_sup {H e ell M : ℕ} (hH : 3 ≤ H)
    (hbound : ell * (3 * tri H + 4) ≤ 2 ^ e - 1) (hGamma : M * 2 ^ e ≤ Gamma H)
    (J : Ideal S) (hPH : PH H hH ∈ J ^ (3 * tri H + 1) ⊔ Ideal.span {MvPolynomial.C (tA ^ Gamma H)})
    (hdelta : (deltaVar : S) ∈ J) :
    (PH H hH) ^ ell * deltaVar ^ (2 ^ e - 1 - ell * (3 * tri H + 4)) ∈
      J ^ (2 ^ e - 1 - 3 * ell) ⊔ Ideal.span {MvPolynomial.C (tA ^ (M * 2 ^ e))} := by
  set L := tri H
  set q := 2 ^ e
  set rem := q - 1 - ell * (3 * L + 4)
  have hPH' : PH H hH ∈ J ^ (3 * L + 1) ⊔ Ideal.span {MvPolynomial.C (tA ^ (M * q))} :=
    sup_le_sup_left (span_C_tA_pow_le hGamma) _ hPH
  have hPH_pow : (PH H hH) ^ ell ∈
      J ^ ((3 * L + 1) * ell) ⊔ Ideal.span {MvPolynomial.C (tA ^ (M * q))} := by
    have h := pow_mem_sup_of_mem_sup (J ^ (3 * L + 1)) (Ideal.span {MvPolynomial.C (tA ^ (M * q))})
      ell hPH'
    rwa [← pow_mul] at h
  have hmul := mul_mem_sup_of_mem_sup (J ^ ((3 * L + 1) * ell)) (J ^ rem)
    (Ideal.span {MvPolynomial.C (tA ^ (M * q))}) hPH_pow (Ideal.pow_mem_pow hdelta rem)
  rw [← pow_add] at hmul
  have hexp : (3 * L + 1) * ell + rem = q - 1 - 3 * ell := by
    dsimp only [rem]
    have hmul_eq : (3 * L + 1) * ell + 3 * ell = ell * (3 * L + 4) := by ring
    omega
  rwa [hexp] at hmul

private theorem twisted_trS_isHomogeneous {H e ell m : ℕ} (hH : 3 ≤ H)
    (hbound : ell * (3 * tri H + 4) ≤ 2 ^ e - 1)
    {h : S} (hh : h.IsHomogeneous (4 * (2 ^ e * m + 3 * ell))) :
    (trS e (MvPolynomial.C (tA ^ (2 ^ e - 1)) *
      ((PH H hH) ^ ell * deltaVar ^ (2 ^ e - 1 - ell * (3 * tri H + 4))) * h)).IsHomogeneous
      (4 * m) := by
  set L := tri H
  set q := 2 ^ e
  set rem := q - 1 - ell * (3 * L + 4)
  apply trS_isHomogeneous e (4 * m)
  have hC : (MvPolynomial.C (tA ^ (q - 1)) : S).IsHomogeneous 0 :=
    MvPolynomial.isHomogeneous_C (Fin 3) _
  have hP : ((PH H hH) ^ ell).IsHomogeneous (9 * L * ell) :=
    (PH_isHomogeneous H hH).pow ell
  have hD : ((deltaVar : S) ^ rem).IsHomogeneous (3 * rem) :=
    deltaVar_isHomogeneous_S.pow rem
  have htot := (hC.mul (hP.mul hD)).mul hh
  have hdeg :
      0 + (9 * L * ell + 3 * rem) + 4 * (q * m + 3 * ell) = q * (4 * m) + 3 * (q - 1) := by
    have hrem : ell * (3 * L + 4) + rem = q - 1 := by dsimp only [rem]; omega
    have hcalc : 9 * L * ell + 3 * rem + 12 * ell = 3 * (ell * (3 * L + 4) + rem) := by ring
    have hqm : 4 * (q * m + 3 * ell) = q * (4 * m) + 12 * ell := by ring
    omega
  rwa [hdeg] at htot

private theorem twisted_trS_mem_Bn_add {H e ell M m : ℕ} (hH : 3 ≤ H)
    (hbound : ell * (3 * tri H + 4) ≤ 2 ^ e - 1) (hGamma : M * 2 ^ e ≤ Gamma H)
    {h : S} (hh : h ∈ Bn (2 ^ e * m + 3 * ell)) :
    ∃ b ∈ Bn m, ∃ g : S4n m,
      trS e (MvPolynomial.C (tA ^ (2 ^ e - 1)) *
        ((PH H hH) ^ ell * deltaVar ^ (2 ^ e - 1 - ell * (3 * tri H + 4))) * h) =
        b + tA ^ M • (g : S) := by
  set L := tri H
  set q := 2 ^ e
  have hq : 1 ≤ q := Nat.one_le_two_pow
  set rem := q - 1 - ell * (3 * L + 4)
  set G : S := (PH H hH) ^ ell * deltaVar ^ rem
  have hhh := mem_Bn_iff.mp hh
  have hhom : (trS e (MvPolynomial.C (tA ^ (q - 1)) * G * h)).IsHomogeneous (4 * m) :=
    twisted_trS_isHomogeneous hH hbound hhh.2
  have hdir : ∀ (f₁ f₂ : S),
      let J := Ideal.span ({f₁, f₂} : Set S)
      PH H hH ∈ J ^ (3 * L + 1) ⊔ Ideal.span {MvPolynomial.C (tA ^ Gamma H)} →
      (deltaVar : S) ∈ J →
      h ∈ J ^ (q * m + 3 * ell) →
      ∃ g : S, trS e (MvPolynomial.C (tA ^ (q - 1)) * G * h) - tA ^ M • g ∈ J ^ m := by
    intro f₁ f₂ J hPH hdelta hhJ
    have hG := twisted_G_mem_J_sup hH hbound hGamma J hPH hdelta
    have hGh := mul_mem_sup_of_mem_sup (J ^ (q - 1 - 3 * ell)) (J ^ (q * m + 3 * ell))
      (Ideal.span {MvPolynomial.C (tA ^ (M * q))}) hG hhJ
    rw [← pow_add] at hGh
    have h4ell : 4 * ell ≤ q - 1 := by
      have : 4 * ell ≤ ell * (3 * L + 4) := by nlinarith
      omega
    have hexp : (q - 1 - 3 * ell) + (q * m + 3 * ell) = q * m + q - 1 := by omega
    rw [hexp] at hGh
    have htGh : MvPolynomial.C (tA ^ (q - 1)) * G * h ∈
        frobIdeal e (J ^ m) ⊔ Ideal.span {MvPolynomial.C (tA ^ (M * q))} := by
      rw [mul_assoc]
      have hle : J ^ (q * m + q - 1) ⊔ Ideal.span {MvPolynomial.C (tA ^ (M * q))} ≤
          frobIdeal e (J ^ m) ⊔ Ideal.span {MvPolynomial.C (tA ^ (M * q))} :=
        sup_le_sup_right (span_pair_pow_le_frobIdeal f₁ f₂ e m) _
      exact Ideal.mul_mem_left _ _ (hle hGh)
    exact trS_mem_ideal_sup_tA_pow e M (J ^ m) htGh
  exact mem_Bn_add_tA_pow_of_mem_J
    ⟨trS e (MvPolynomial.C (tA ^ (q - 1)) * G * h), hhom⟩
    (hdir xVar (Dx tA) (PH_mem_Jx_sup_tA H hH) deltaVar_mem_Jx hhh.1.1)
    (hdir yVar (Dy tA) (PH_mem_Jy_sup_tA H hH) deltaVar_mem_Jy hhh.1.2.1)
    (hdir zVar (Dz tA) (PH_mem_Jz_sup_tA H hH) deltaVar_mem_Jz hhh.1.2.2)

private noncomputable def phi0Term (e ell M : ℕ) (G : S)
    (hG_hom : ∀ m : ℕ, ∀ h : S, h.IsHomogeneous (4 * (2 ^ e * m + 3 * ell)) →
      (trS e (MvPolynomial.C (tA ^ (2 ^ e - 1)) * G * h)).IsHomogeneous (4 * m))
    (m : ℕ) (h : B) :
    B ⧸ Ideal.span {tB ^ M} :=
  let hc : S := MvPolynomial.homogeneousComponent (4 * (2 ^ e * m + 3 * ell)) (h : S)
  let trH : S4n m :=
    ⟨trS e (MvPolynomial.C (tA ^ (2 ^ e - 1)) * G * hc),
      hG_hom m hc (MvPolynomial.homogeneousComponent_isHomogeneous _ _)⟩
  Ideal.Quotient.mk (Ideal.span {tB ^ M}) ⟨piB m trH, mem_B_of_mem_Bn (piB_mem_Bn m trH)⟩

private theorem mk_B_eq_zero_of_val_eq_zero (M : ℕ) (x : B) (hx : (x : S) = 0) :
    Ideal.Quotient.mk (Ideal.span {tB ^ M}) x = 0 := by
  have hx0 : x = 0 := Subtype.ext hx
  rw [hx0]
  exact (Ideal.Quotient.mk (Ideal.span {tB ^ M})).map_zero

private theorem mk_B_congr (M : ℕ) {x y : B} (h : (x : S) = (y : S)) :
    Ideal.Quotient.mk (Ideal.span {tB ^ M}) x = Ideal.Quotient.mk (Ideal.span {tB ^ M}) y :=
  congrArg (Ideal.Quotient.mk (Ideal.span {tB ^ M})) (Subtype.ext h)

private theorem phi0Term_eq_zero_of_hc_zero (e ell M : ℕ) (G : S)
    (hG_hom : ∀ m : ℕ, ∀ h : S, h.IsHomogeneous (4 * (2 ^ e * m + 3 * ell)) →
      (trS e (MvPolynomial.C (tA ^ (2 ^ e - 1)) * G * h)).IsHomogeneous (4 * m))
    (m : ℕ) (h : B)
    (hc0 : MvPolynomial.homogeneousComponent (4 * (2 ^ e * m + 3 * ell)) (h : S) = 0) :
    phi0Term e ell M G hG_hom m h = 0 := by
  unfold phi0Term
  dsimp only
  apply mk_B_eq_zero_of_val_eq_zero
  change piB m _ = 0
  have hzero :
      (⟨trS e (MvPolynomial.C (tA ^ (2 ^ e - 1)) * G *
        MvPolynomial.homogeneousComponent (4 * (2 ^ e * m + 3 * ell)) (h : S)),
        hG_hom m _ (MvPolynomial.homogeneousComponent_isHomogeneous _ _)⟩ : S4n m) = 0 := by
    apply Subtype.ext
    change trS e (MvPolynomial.C (tA ^ (2 ^ e - 1)) * G *
      MvPolynomial.homogeneousComponent (4 * (2 ^ e * m + 3 * ell)) (h : S)) = 0
    rw [hc0, mul_zero, (trS e).map_zero]
  rw [hzero, (piB m).map_zero]

private theorem phi0Term_zero_of_lt (e ell M : ℕ) (G : S)
    (hG_hom : ∀ m : ℕ, ∀ h : S, h.IsHomogeneous (4 * (2 ^ e * m + 3 * ell)) →
      (trS e (MvPolynomial.C (tA ^ (2 ^ e - 1)) * G * h)).IsHomogeneous (4 * m))
    (m : ℕ) (h : B) (hlt : (h : S).totalDegree < m) :
    phi0Term e ell M G hG_hom m h = 0 := by
  have hq : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  have hdeg_lt : (h : S).totalDegree < 4 * (2 ^ e * m + 3 * ell) := by
    have : m ≤ 2 ^ e * m := Nat.le_mul_of_pos_left m hq
    omega
  exact phi0Term_eq_zero_of_hc_zero e ell M G hG_hom m h
    (MvPolynomial.homogeneousComponent_eq_zero _ _ hdeg_lt)

private theorem phi0Term_add (e ell M : ℕ) (G : S)
    (hG_hom : ∀ m : ℕ, ∀ h : S, h.IsHomogeneous (4 * (2 ^ e * m + 3 * ell)) →
      (trS e (MvPolynomial.C (tA ^ (2 ^ e - 1)) * G * h)).IsHomogeneous (4 * m))
    (m : ℕ) (h₁ h₂ : B) :
    phi0Term e ell M G hG_hom m (h₁ + h₂) =
      phi0Term e ell M G hG_hom m h₁ + phi0Term e ell M G hG_hom m h₂ := by
  unfold phi0Term
  dsimp only
  rw [← (Ideal.Quotient.mk (Ideal.span {tB ^ M})).map_add]
  apply mk_B_congr
  change piB m _ = piB m _ + piB m _
  rw [← (piB m).map_add]
  apply congrArg (piB m)
  apply Subtype.ext
  change trS e (MvPolynomial.C (tA ^ (2 ^ e - 1)) * G *
      MvPolynomial.homogeneousComponent _ ((h₁ : S) + (h₂ : S))) =
    trS e (MvPolynomial.C (tA ^ (2 ^ e - 1)) * G *
      MvPolynomial.homogeneousComponent _ (h₁ : S)) +
    trS e (MvPolynomial.C (tA ^ (2 ^ e - 1)) * G *
      MvPolynomial.homogeneousComponent _ (h₂ : S))
  rw [map_add, mul_add, (trS e).map_add]

private noncomputable def phi0Fun (e ell M : ℕ) (G : S)
    (hG_hom : ∀ m : ℕ, ∀ h : S, h.IsHomogeneous (4 * (2 ^ e * m + 3 * ell)) →
      (trS e (MvPolynomial.C (tA ^ (2 ^ e - 1)) * G * h)).IsHomogeneous (4 * m))
    (h : B) :
    B ⧸ Ideal.span {tB ^ M} :=
  ∑ m ∈ Finset.range ((h : S).totalDegree + 1), phi0Term e ell M G hG_hom m h

private theorem phi0Fun_eq_sum_range (e ell M : ℕ) (G : S)
    (hG_hom : ∀ m : ℕ, ∀ h : S, h.IsHomogeneous (4 * (2 ^ e * m + 3 * ell)) →
      (trS e (MvPolynomial.C (tA ^ (2 ^ e - 1)) * G * h)).IsHomogeneous (4 * m))
    (h : B) (N : ℕ) (hN : (h : S).totalDegree < N) :
    phi0Fun e ell M G hG_hom h =
      ∑ m ∈ Finset.range N, phi0Term e ell M G hG_hom m h := by
  unfold phi0Fun
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun m _ hnot => ?_
  rw [Finset.mem_range] at hnot
  exact phi0Term_zero_of_lt e ell M G hG_hom m h (by omega)

private noncomputable def phi0Map (e ell M : ℕ) (G : S)
    (hG_hom : ∀ m : ℕ, ∀ h : S, h.IsHomogeneous (4 * (2 ^ e * m + 3 * ell)) →
      (trS e (MvPolynomial.C (tA ^ (2 ^ e - 1)) * G * h)).IsHomogeneous (4 * m)) :
    B →+ B ⧸ Ideal.span {tB ^ M} where
  toFun := phi0Fun e ell M G hG_hom
  map_zero' := by
    unfold phi0Fun
    refine Finset.sum_eq_zero fun m _ => ?_
    apply phi0Term_eq_zero_of_hc_zero e ell M G hG_hom m 0
    simp
  map_add' h₁ h₂ := by
    set N := max ((h₁ + h₂ : B) : S).totalDegree
      (max ((h₁ : S).totalDegree) ((h₂ : S).totalDegree)) + 1
    rw [phi0Fun_eq_sum_range e ell M G hG_hom (h₁ + h₂) N (by omega),
      phi0Fun_eq_sum_range e ell M G hG_hom h₁ N (by omega),
      phi0Fun_eq_sum_range e ell M G hG_hom h₂ N (by omega),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => phi0Term_add e ell M G hG_hom m h₁ h₂

private theorem phi0Map_of_homog_eq (e ell M : ℕ) (G : S)
    (hG_hom : ∀ m : ℕ, ∀ h : S, h.IsHomogeneous (4 * (2 ^ e * m + 3 * ell)) →
      (trS e (MvPolynomial.C (tA ^ (2 ^ e - 1)) * G * h)).IsHomogeneous (4 * m))
    {m : ℕ} {h : B} (hh : (h : S) ∈ Bn (2 ^ e * m + 3 * ell)) :
    phi0Map e ell M G hG_hom h =
      Ideal.Quotient.mk (Ideal.span {tB ^ M})
        ⟨piB m ⟨trS e (MvPolynomial.C (tA ^ (2 ^ e - 1)) * G * (h : S)),
            hG_hom m (h : S) (mem_Bn_iff.mp hh).2⟩,
          mem_B_of_mem_Bn (piB_mem_Bn m _)⟩ := by
  set q := 2 ^ e
  have hq : 1 ≤ q := Nat.one_le_two_pow
  set N := max ((h : S).totalDegree) m + 1
  change phi0Fun e ell M G hG_hom h = _
  rw [phi0Fun_eq_sum_range e ell M G hG_hom h N (by omega)]
  have hhom : (h : S) ∈ MvPolynomial.homogeneousSubmodule (Fin 3) A (4 * (q * m + 3 * ell)) :=
    (mem_Bn_iff.mp hh).2
  rw [Finset.sum_eq_single m]
  · unfold phi0Term
    dsimp only
    apply mk_B_congr
    change piB m _ = piB m _
    apply congrArg (piB m)
    apply Subtype.ext
    change trS e (MvPolynomial.C (tA ^ (q - 1)) * G *
        MvPolynomial.homogeneousComponent (4 * (q * m + 3 * ell)) (h : S)) =
      trS e (MvPolynomial.C (tA ^ (q - 1)) * G * (h : S))
    rw [MvPolynomial.homogeneousComponent_of_mem hhom, ite_eq_left rfl]
  · intro k _ hkm
    have hne : 4 * (q * k + 3 * ell) ≠ 4 * (q * m + 3 * ell) := by
      intro heq
      have hqk : q * k = q * m := by omega
      exact hkm (Nat.eq_of_mul_eq_mul_left (by omega) hqk)
    apply phi0Term_eq_zero_of_hc_zero e ell M G hG_hom k h
    rw [MvPolynomial.homogeneousComponent_of_mem hhom, ite_eq_right hne]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (by omega)) hnot

private theorem phi0Map_of_homog_zero (e ell M : ℕ) (G : S)
    (hG_hom : ∀ m : ℕ, ∀ h : S, h.IsHomogeneous (4 * (2 ^ e * m + 3 * ell)) →
      (trS e (MvPolynomial.C (tA ^ (2 ^ e - 1)) * G * h)).IsHomogeneous (4 * m))
    {D : ℕ} {h : B} (hh : (h : S) ∈ Bn D) (hno : ∀ m : ℕ, D ≠ 2 ^ e * m + 3 * ell) :
    phi0Map e ell M G hG_hom h = 0 := by
  change phi0Fun e ell M G hG_hom h = 0
  unfold phi0Fun
  have hhom : (h : S) ∈ MvPolynomial.homogeneousSubmodule (Fin 3) A (4 * D) :=
    (mem_Bn_iff.mp hh).2
  refine Finset.sum_eq_zero fun k _ => ?_
  have hne : 4 * (2 ^ e * k + 3 * ell) ≠ 4 * D := by
    intro heq
    exact hno k (by omega)
  apply phi0Term_eq_zero_of_hc_zero e ell M G hG_hom k h
  rw [MvPolynomial.homogeneousComponent_of_mem hhom, ite_eq_right hne]

private theorem Bn_pow_mem {r : ℕ} {b : S} (hb : b ∈ Bn r) (k : ℕ) :
    b ^ k ∈ Bn (r * k) := by
  induction k with
  | zero =>
    rw [pow_zero, mul_zero]
    simpa using C_mem_Bn_zero 1
  | succ k ih =>
    rw [pow_succ, Nat.mul_succ]
    exact Bn_mul_mem ih hb

private theorem phi0Map_frob_mul_homog (e ell M : ℕ) (G : S)
    (h3ell : 3 * ell < 2 ^ e)
    (hG_hom : ∀ m : ℕ, ∀ h : S, h.IsHomogeneous (4 * (2 ^ e * m + 3 * ell)) →
      (trS e (MvPolynomial.C (tA ^ (2 ^ e - 1)) * G * h)).IsHomogeneous (4 * m))
    (hG_Bn : ∀ m : ℕ, ∀ h : S, h ∈ Bn (2 ^ e * m + 3 * ell) →
      ∃ b ∈ Bn m, ∃ g : S4n m,
        trS e (MvPolynomial.C (tA ^ (2 ^ e - 1)) * G * h) = b + tA ^ M • (g : S))
    {r D : ℕ} {b h : B} (hb : (b : S) ∈ Bn r) (hh : (h : S) ∈ Bn D) :
    phi0Map e ell M G hG_hom (b ^ (2 ^ e) * h) =
      Ideal.Quotient.mk (Ideal.span {tB ^ M}) b * phi0Map e ell M G hG_hom h := by
  set q := 2 ^ e
  have hq : 1 ≤ q := Nat.one_le_two_pow
  have hbq : ((b ^ q : B) : S) ∈ Bn (q * r) := by
    have h1 := Bn_pow_mem hb q
    rwa [mul_comm, ← Subalgebra.coe_pow] at h1
  have hbqh : ((b ^ q * h : B) : S) ∈ Bn (q * r + D) := by
    rw [Subalgebra.coe_mul]
    exact Bn_mul_mem hbq hh
  by_cases hmatch : ∃ m : ℕ, D = q * m + 3 * ell
  · rcases hmatch with ⟨m, rfl⟩
    have hdeg2 : q * r + (q * m + 3 * ell) = q * (r + m) + 3 * ell := by ring
    have hbqh' : ((b ^ q * h : B) : S) ∈ Bn (q * (r + m) + 3 * ell) := hdeg2 ▸ hbqh
    rw [phi0Map_of_homog_eq e ell M G hG_hom hbqh',
      phi0Map_of_homog_eq e ell M G hG_hom hh,
      ← (Ideal.Quotient.mk (Ideal.span {tB ^ M})).map_mul]
    rw [Ideal.Quotient.eq]
    set f₁ : S4n m :=
      ⟨trS e (MvPolynomial.C (tA ^ (q - 1)) * G * (h : S)),
        hG_hom m (h : S) (mem_Bn_iff.mp hh).2⟩
    set f₂ : S4n (r + m) :=
      ⟨trS e (MvPolynomial.C (tA ^ (q - 1)) * G * ((b ^ q * h : B) : S)),
        hG_hom (r + m) ((b ^ q * h : B) : S) (mem_Bn_iff.mp hbqh').2⟩
    have hf2_eq : (f₂ : S) = (b : S) * (f₁ : S) := by
      change trS e (MvPolynomial.C (tA ^ (q - 1)) * G * ((b : S) ^ q * (h : S))) =
        (b : S) * trS e (MvPolynomial.C (tA ^ (q - 1)) * G * (h : S))
      rw [← trS_frob_mul]
      apply congrArg (trS e)
      ring
    obtain ⟨k₁, hk₁⟩ := @piB_sub_mem_tA_pow m M f₁ (hG_Bn m (h : S) hh)
    obtain ⟨k₂, hk₂⟩ := @piB_sub_mem_tA_pow (r + m) M f₂ (hG_Bn (r + m) ((b ^ q * h : B) : S) hbqh')
    have hdiff_S : piB (r + m) f₂ - (b : S) * piB m f₁ =
        tA ^ M • ((k₂ : S) - (b : S) * (k₁ : S)) := by
      have h1 : piB m f₁ - (f₁ : S) = tA ^ M • (k₁ : S) := hk₁
      have h2 : piB (r + m) f₂ - (f₂ : S) = tA ^ M • (k₂ : S) := hk₂
      calc
        piB (r + m) f₂ - (b : S) * piB m f₁
          = (piB (r + m) f₂ - (f₂ : S)) - (b : S) * (piB m f₁ - (f₁ : S)) := by
              rw [hf2_eq]; ring
        _ = tA ^ M • (k₂ : S) - (b : S) * (tA ^ M • (k₁ : S)) := by rw [h1, h2]
        _ = tA ^ M • ((k₂ : S) - (b : S) * (k₁ : S)) := by
              simp only [MvPolynomial.smul_eq_C_mul]; ring
    have hdiff_Bn : piB (r + m) f₂ - (b : S) * piB m f₁ ∈ Bn (r + m) :=
      Submodule.sub_mem _ (piB_mem_Bn (r + m) f₂) (Bn_mul_mem hb (piB_mem_Bn m f₁))
    have hs_Bn : (k₂ : S) - (b : S) * (k₁ : S) ∈ Bn (r + m) :=
      Bn_inter_tA_pow (hdiff_S ▸ hdiff_Bn)
    rw [Ideal.mem_span_singleton]
    refine ⟨⟨(k₂ : S) - (b : S) * (k₁ : S), mem_B_of_mem_Bn hs_Bn⟩, ?_⟩
    apply Subtype.ext
    change piB (r + m) f₂ - (b : S) * piB m f₁ = (tB ^ M : S) * ((k₂ : S) - (b : S) * (k₁ : S))
    rw [hdiff_S, val_tB, ← map_pow, MvPolynomial.smul_eq_C_mul]
  · have hno1 : ∀ m : ℕ, D ≠ q * m + 3 * ell := fun m hm => hmatch ⟨m, hm⟩
    have hno2 : ∀ m' : ℕ, q * r + D ≠ q * m' + 3 * ell := by
      intro m' hm'
      have hrle : r ≤ m' := by
        by_contra hlt
        have h1 : m' + 1 ≤ r := by omega
        have h2 : q * (m' + 1) ≤ q * r := Nat.mul_le_mul_left q h1
        have h3 : q * (m' + 1) = q * m' + q := by ring
        omega
      apply hmatch
      refine ⟨m' - r, ?_⟩
      have hmul : q * (m' - r) + q * r = q * m' := by
        rw [← mul_add, Nat.sub_add_cancel hrle]
      omega
    rw [phi0Map_of_homog_zero e ell M G hG_hom hbqh hno2,
      phi0Map_of_homog_zero e ell M G hG_hom hh hno1, mul_zero]

private theorem phi0Map_frob_mul (e ell M : ℕ) (G : S)
    (h3ell : 3 * ell < 2 ^ e)
    (hG_hom : ∀ m : ℕ, ∀ h : S, h.IsHomogeneous (4 * (2 ^ e * m + 3 * ell)) →
      (trS e (MvPolynomial.C (tA ^ (2 ^ e - 1)) * G * h)).IsHomogeneous (4 * m))
    (hG_Bn : ∀ m : ℕ, ∀ h : S, h ∈ Bn (2 ^ e * m + 3 * ell) →
      ∃ b ∈ Bn m, ∃ g : S4n m,
        trS e (MvPolynomial.C (tA ^ (2 ^ e - 1)) * G * h) = b + tA ^ M • (g : S))
    (b h : B) :
    phi0Map e ell M G hG_hom (b ^ (2 ^ e) * h) =
      Ideal.Quotient.mk (Ideal.span {tB ^ M}) b * phi0Map e ell M G hG_hom h := by
  have hb_sum : b = ∑ r ∈ Finset.range ((b : S).totalDegree + 1),
      (⟨MvPolynomial.homogeneousComponent (4 * r) (b : S),
        mem_B_of_mem_Bn (homogeneousComponent_mem_Bn b.2 r)⟩ : B) := by
    apply Subtype.ext
    simpa using eq_sum_homogeneousComponent_mul_four b.2
  have hh_sum : h = ∑ D ∈ Finset.range ((h : S).totalDegree + 1),
      (⟨MvPolynomial.homogeneousComponent (4 * D) (h : S),
        mem_B_of_mem_Bn (homogeneousComponent_mem_Bn h.2 D)⟩ : B) := by
    apply Subtype.ext
    simpa using eq_sum_homogeneousComponent_mul_four h.2
  conv_lhs => rw [hb_sum, hh_sum]
  conv_rhs => rw [hb_sum, hh_sum]
  rw [sum_pow_two_pow, Finset.sum_mul, map_sum (phi0Map e ell M G hG_hom),
    map_sum (Ideal.Quotient.mk (Ideal.span {tB ^ M})),
    map_sum (phi0Map e ell M G hG_hom), Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum, map_sum (phi0Map e ell M G hG_hom), Finset.mul_sum]
  refine Finset.sum_congr rfl fun D _ => ?_
  exact phi0Map_frob_mul_homog e ell M G h3ell hG_hom hG_Bn
    (homogeneousComponent_mem_Bn b.2 r) (homogeneousComponent_mem_Bn h.2 D)

private theorem phi0Map_delta_pow (H e ell M : ℕ) (hH : 3 ≤ H)
    (hbound : ell * (3 * tri H + 4) ≤ 2 ^ e - 1) :
    ∃ u : A, IsUnit u ∧
      phi0Map e ell M ((PH H hH) ^ ell * deltaVar ^ (2 ^ e - 1 - ell * (3 * tri H + 4)))
        (fun _ _ hh => twisted_trS_isHomogeneous hH hbound hh) (deltaB ^ ell) =
        Ideal.Quotient.mk (Ideal.span {tB ^ M}) (algebraMap A B u) := by
  set L := tri H
  set q := 2 ^ e
  set rem := q - 1 - ell * (3 * L + 4)
  set G : S := (PH H hH) ^ ell * deltaVar ^ rem
  have hq : 1 ≤ q := Nat.one_le_two_pow
  have hdelta_Bn : ((deltaB ^ ell : B) : S) ∈ Bn (q * 0 + 3 * ell) := by
    have h1 := Bn_pow_mem deltaS_mem_Bn ell
    simpa only [mul_zero, zero_add, Subalgebra.coe_pow, val_deltaB] using h1
  rw [phi0Map_of_homog_eq e ell M G (fun _ _ hh => twisted_trS_isHomogeneous hH hbound hh)
    hdelta_Bn]
  obtain ⟨Q₀, hQ₀⟩ := PH_mod_tA H hH
  obtain ⟨Q₁, hQ₁⟩ := pow_add_C_mul (a := (deltaVar : S) ^ (3 * L)) (b := Q₀) ell
  have hP_pow : (PH H hH) ^ ell = deltaVar ^ (3 * L * ell) + MvPolynomial.C tA * Q₁ := by
    rw [hQ₀, hQ₁, ← pow_mul]
  have hG_delta : ∃ Q₂ : S, G * ((deltaB ^ ell : B) : S) =
      deltaVar ^ (q - 1) + MvPolynomial.C tA * Q₂ := by
    refine ⟨Q₁ * deltaVar ^ rem * deltaVar ^ (4 * ell), ?_⟩
    have hds : ((deltaB ^ ell : B) : S) = deltaVar ^ (4 * ell) := by
      rw [Subalgebra.coe_pow, val_deltaB, deltaS_eq_deltaVar_pow_four, ← pow_mul]
    rw [hds]
    dsimp only [G]
    rw [hP_pow, add_mul, add_mul, ← pow_add, ← pow_add]
    have hexp : 3 * L * ell + rem + 4 * ell = q - 1 := by
      have hrem : ell * (3 * L + 4) + rem = q - 1 := by dsimp only [rem]; omega
      have hcalc : 3 * L * ell + 4 * ell = ell * (3 * L + 4) := by ring
      omega
    rw [hexp]
    ring
  rcases hG_delta with ⟨Q₂, hQ₂⟩
  have htr_eq :
      trS e (MvPolynomial.C (tA ^ (q - 1)) * G * ((deltaB ^ ell : B) : S)) =
        1 + MvPolynomial.C tA * trS e Q₂ := by
    rw [mul_assoc, hQ₂, mul_add, map_add, trS_C_tA_mul_delta]
    congr 1
    have htq : MvPolynomial.C (tA ^ (q - 1)) * (MvPolynomial.C tA * Q₂) =
        MvPolynomial.C (tA ^ (1 * q)) * Q₂ := by
      rw [← mul_assoc, ← map_mul, one_mul]
      congr 2
      conv_rhs => rw [← Nat.sub_add_cancel hq, pow_succ]
    rw [htq, trS_tA_pow_mul, pow_one]
  set f0 : S := trS e (MvPolynomial.C (tA ^ (q - 1)) * G * ((deltaB ^ ell : B) : S))
  have hf0_hom : f0.IsHomogeneous 0 := by
    simpa only [mul_zero] using twisted_trS_isHomogeneous hH hbound (mem_Bn_iff.mp hdelta_Bn).2
  set u : A := f0.coeff 0
  have hf0_C : f0 = MvPolynomial.C u := eq_C_of_isHomogeneous_zero hf0_hom
  have hu_eq : u = 1 + tA * (trS e Q₂).coeff 0 := by
    have hc0 := congrArg (fun p : S => p.coeff 0) htr_eq
    simpa [u, f0] using hc0
  have hu_unit : IsUnit u := by
    rw [isUnit_iff_ev0_ne_zero, hu_eq, map_add, map_one, map_mul, ev0_tA, zero_mul, add_zero]
    exact one_ne_zero
  refine ⟨u, hu_unit, ?_⟩
  apply mk_B_congr
  have hf0_Bn : f0 ∈ Bn 0 := hf0_C ▸ C_mem_Bn_zero u
  change piB 0 ⟨f0, _⟩ = MvPolynomial.C u
  rw [piB_eq_self hf0_Bn]
  exact hf0_C

/-- Proposition `prop:map` (`j = 0`): for any `ell ≥ 1`, `M ≥ 1`, `E`, there exist `e ≥ E`
and a Frobenius-linear map `PhiB : B →+ B ⧸ (tB ^ M)` sending `deltaB ^ ell` to `1`. -/
theorem exists_frob_map_B (ell M E : ℕ) (hell : 1 ≤ ell) (hM : 1 ≤ M) :
    ∃ (e : ℕ) (PhiB : B →+ B ⧸ Ideal.span {tB ^ M}),
      E ≤ e ∧
      (∀ b h : B, PhiB (b ^ (2 ^ e) * h) = Ideal.Quotient.mk (Ideal.span {tB ^ M}) b * PhiB h) ∧
      PhiB (deltaB ^ ell) = 1 := by
  obtain ⟨H, e, hH, he, hbound, hGamma⟩ := exists_params_for_weak ell M E hell hM
  set G : S := (PH H hH) ^ ell * deltaVar ^ (2 ^ e - 1 - ell * (3 * tri H + 4))
  let hG_hom : ∀ m : ℕ, ∀ h : S, h.IsHomogeneous (4 * (2 ^ e * m + 3 * ell)) →
      (trS e (MvPolynomial.C (tA ^ (2 ^ e - 1)) * G * h)).IsHomogeneous (4 * m) :=
    fun _ _ hh => twisted_trS_isHomogeneous hH hbound hh
  let hG_Bn : ∀ m : ℕ, ∀ h : S, h ∈ Bn (2 ^ e * m + 3 * ell) →
      ∃ b ∈ Bn m, ∃ g : S4n m,
        trS e (MvPolynomial.C (tA ^ (2 ^ e - 1)) * G * h) = b + tA ^ M • (g : S) :=
    fun _ _ hh => twisted_trS_mem_Bn_add hH hbound hGamma hh
  have h3ell : 3 * ell < 2 ^ e := by
    have hq : 1 ≤ 2 ^ e := Nat.one_le_two_pow
    have : 4 * ell ≤ ell * (3 * tri H + 4) := by nlinarith
    omega
  obtain ⟨u, hu, hdelta⟩ := phi0Map_delta_pow H e ell M hH hbound
  rcases hu with ⟨uUnit, rfl⟩
  let uInv : A := (uUnit⁻¹ : Aˣ)
  let PhiB : B →+ B ⧸ Ideal.span {tB ^ M} :=
    { toFun := fun h =>
        Ideal.Quotient.mk (Ideal.span {tB ^ M}) (algebraMap A B uInv) *
          phi0Map e ell M G hG_hom h
      map_zero' := by simp
      map_add' := fun h₁ h₂ => by rw [(phi0Map e ell M G hG_hom).map_add, mul_add] }
  refine ⟨e, PhiB, he, ?_, ?_⟩
  · intro b h
    change Ideal.Quotient.mk (Ideal.span {tB ^ M}) (algebraMap A B uInv) *
        phi0Map e ell M G hG_hom (b ^ (2 ^ e) * h) =
      Ideal.Quotient.mk (Ideal.span {tB ^ M}) b *
        (Ideal.Quotient.mk (Ideal.span {tB ^ M}) (algebraMap A B uInv) *
          phi0Map e ell M G hG_hom h)
    rw [phi0Map_frob_mul e ell M G h3ell hG_hom hG_Bn b h]
    ring
  · change Ideal.Quotient.mk (Ideal.span {tB ^ M}) (algebraMap A B uInv) *
        phi0Map e ell M G hG_hom (deltaB ^ ell) = 1
    rw [hdelta, ← (Ideal.Quotient.mk (Ideal.span {tB ^ M})).map_mul, ← map_mul]
    have hinv : uInv * (uUnit : A) = 1 := Units.inv_mul uUnit
    rw [hinv, map_one, (Ideal.Quotient.mk (Ideal.span {tB ^ M})).map_one]

/-! ## Part 4: Localization of `PhiB` to `R = B_{m_B}` and Tight-Closure Consequence -/

private noncomputable def quotMapLoc {B₀ : Type*} [CommRing B₀]
    (P : Ideal B₀) [P.IsPrime] (t₀ : B₀) (M : ℕ) :
    B₀ ⧸ Ideal.span {t₀ ^ M} →+*
      Localization.AtPrime P ⧸ Ideal.span {(algebraMap B₀ (Localization.AtPrime P) t₀) ^ M} :=
  Ideal.Quotient.lift (Ideal.span {t₀ ^ M})
    ((Ideal.Quotient.mk (Ideal.span {(algebraMap B₀ (Localization.AtPrime P) t₀) ^ M})).comp
      (algebraMap B₀ (Localization.AtPrime P)))
    (fun b hb => by
      rw [Ideal.mem_span_singleton] at hb
      rcases hb with ⟨c, rfl⟩
      rw [RingHom.comp_apply, map_mul, map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))

private theorem quotMapLoc_mk {B₀ : Type*} [CommRing B₀]
    (P : Ideal B₀) [P.IsPrime] (t₀ : B₀) (M : ℕ) (b : B₀) :
    quotMapLoc P t₀ M (Ideal.Quotient.mk (Ideal.span {t₀ ^ M}) b) =
      Ideal.Quotient.mk (Ideal.span {(algebraMap B₀ (Localization.AtPrime P) t₀) ^ M})
        (algebraMap B₀ (Localization.AtPrime P) b) := rfl

private theorem primeCompl_ne_zero_gen {B₀ : Type*} [CommRing B₀]
    (P : Ideal B₀) [P.IsPrime] (s : P.primeCompl) : (s : B₀) ≠ 0 := by
  intro h0
  exact s.2 (h0 ▸ Ideal.zero_mem P)

private theorem loc_mk_one_mul_right_gen {B₀ : Type*} [CommRing B₀]
    (P : Ideal B₀) [P.IsPrime] (s₁ s₂ : P.primeCompl) :
    (Localization.mk (1 : B₀) (s₁ * s₂) : Localization.AtPrime P) *
        algebraMap B₀ (Localization.AtPrime P) s₂.1 =
      (Localization.mk (1 : B₀) s₁ : Localization.AtPrime P) := by
  rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul, one_mul, mul_one,
    Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp [mul_comm]

private theorem loc_mk_one_mul_left_gen {B₀ : Type*} [CommRing B₀]
    (P : Ideal B₀) [P.IsPrime] (s₁ s₂ : P.primeCompl) :
    (Localization.mk (1 : B₀) (s₁ * s₂) : Localization.AtPrime P) *
        algebraMap B₀ (Localization.AtPrime P) s₁.1 =
      (Localization.mk (1 : B₀) s₂ : Localization.AtPrime P) := by
  rw [mul_comm s₁ s₂]
  exact loc_mk_one_mul_right_gen P s₂ s₁

private theorem phiLoc_wellDef {B₀ : Type*} [CommRing B₀] [IsDomain B₀]
    (P : Ideal B₀) [P.IsPrime] (t₀ : B₀) (e M : ℕ)
    (PhiB : B₀ →+ B₀ ⧸ Ideal.span {t₀ ^ M})
    (hlin : ∀ b h : B₀, PhiB (b ^ (2 ^ e) * h) = Ideal.Quotient.mk (Ideal.span {t₀ ^ M}) b * PhiB h)
    {b₁ b₂ : B₀} {s₁ s₂ : P.primeCompl}
    (h : Localization.r P.primeCompl (b₁, s₁) (b₂, s₂)) :
    Ideal.Quotient.mk (Ideal.span {(algebraMap B₀ (Localization.AtPrime P) t₀) ^ M})
        (Localization.mk 1 s₁) *
        quotMapLoc P t₀ M (PhiB (b₁ * (s₁ : B₀) ^ (2 ^ e - 1))) =
      Ideal.Quotient.mk (Ideal.span {(algebraMap B₀ (Localization.AtPrime P) t₀) ^ M})
        (Localization.mk 1 s₂) *
        quotMapLoc P t₀ M (PhiB (b₂ * (s₂ : B₀) ^ (2 ^ e - 1))) := by
  set q := 2 ^ e
  have hq : 1 ≤ q := Nat.one_le_two_pow
  set qR := Ideal.Quotient.mk (Ideal.span {(algebraMap B₀ (Localization.AtPrime P) t₀) ^ M})
  rw [Localization.r_iff_exists] at h
  rcases h with ⟨c, hc⟩
  have hrel : (s₂ : B₀) * b₁ = (s₁ : B₀) * b₂ :=
    mul_left_cancel₀ (primeCompl_ne_zero_gen P c) hc
  have hs1 : (s₁ : B₀) ^ q = (s₁ : B₀) * (s₁ : B₀) ^ (q - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hq, pow_succ, mul_comm]
  have hs2 : (s₂ : B₀) ^ q = (s₂ : B₀) * (s₂ : B₀) ^ (q - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hq, pow_succ, mul_comm]
  rw [← loc_mk_one_mul_right_gen P s₁ s₂, ← loc_mk_one_mul_left_gen P s₁ s₂,
    qR.map_mul, qR.map_mul, mul_assoc, mul_assoc]
  apply congrArg (qR (Localization.mk 1 (s₁ * s₂)) * ·)
  rw [← quotMapLoc_mk P t₀ M s₂.1, ← quotMapLoc_mk P t₀ M s₁.1,
    ← (quotMapLoc P t₀ M).map_mul, ← (quotMapLoc P t₀ M).map_mul, ← hlin, ← hlin]
  apply congrArg (fun x => quotMapLoc P t₀ M (PhiB x))
  calc
    (s₂ : B₀) ^ q * (b₁ * (s₁ : B₀) ^ (q - 1))
      = ((s₂ : B₀) * b₁) * ((s₁ : B₀) ^ (q - 1) * (s₂ : B₀) ^ (q - 1)) := by rw [hs2]; ring
    _ = ((s₁ : B₀) * b₂) * ((s₁ : B₀) ^ (q - 1) * (s₂ : B₀) ^ (q - 1)) := by rw [hrel]
    _ = (s₁ : B₀) ^ q * (b₂ * (s₂ : B₀) ^ (q - 1)) := by rw [hs1]; ring

private noncomputable def localizePhiGen {B₀ : Type*} [CommRing B₀] [IsDomain B₀]
    (P : Ideal B₀) [P.IsPrime] (t₀ : B₀) (e M : ℕ)
    (PhiB : B₀ →+ B₀ ⧸ Ideal.span {t₀ ^ M})
    (hlin : ∀ b h : B₀, PhiB (b ^ (2 ^ e) * h) = Ideal.Quotient.mk (Ideal.span {t₀ ^ M}) b * PhiB h) :
    Localization.AtPrime P →+
      Localization.AtPrime P ⧸ Ideal.span {(algebraMap B₀ (Localization.AtPrime P) t₀) ^ M} where
  toFun r :=
    Localization.liftOn r
      (fun b s =>
        Ideal.Quotient.mk (Ideal.span {(algebraMap B₀ (Localization.AtPrime P) t₀) ^ M})
          (Localization.mk 1 s) *
          quotMapLoc P t₀ M (PhiB (b * (s : B₀) ^ (2 ^ e - 1))))
      (phiLoc_wellDef P t₀ e M PhiB hlin)
  map_zero' := by
    rw [← Localization.mk_zero (1 : P.primeCompl), Localization.liftOn_mk]
    simp
  map_add' x y := by
    set q := 2 ^ e
    have hq : 1 ≤ q := Nat.one_le_two_pow
    set qR := Ideal.Quotient.mk (Ideal.span {(algebraMap B₀ (Localization.AtPrime P) t₀) ^ M})
    induction x using Localization.induction_on with
    | H x =>
      induction y using Localization.induction_on with
      | H y =>
        rcases x with ⟨b₁, s₁⟩
        rcases y with ⟨b₂, s₂⟩
        have hs1 : (s₁ : B₀) ^ q = (s₁ : B₀) * (s₁ : B₀) ^ (q - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hq, pow_succ, mul_comm]
        have hs2 : (s₂ : B₀) ^ q = (s₂ : B₀) * (s₂ : B₀) ^ (q - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hq, pow_succ, mul_comm]
        rw [Localization.add_mk, Localization.liftOn_mk, Localization.liftOn_mk,
          Localization.liftOn_mk]
        dsimp only
        have hsplit :
            ((s₁ : B₀) * b₂ + (s₂ : B₀) * b₁) * ((s₁ * s₂ : P.primeCompl) : B₀) ^ (q - 1) =
              (s₁ : B₀) ^ q * (b₂ * (s₂ : B₀) ^ (q - 1)) +
                (s₂ : B₀) ^ q * (b₁ * (s₁ : B₀) ^ (q - 1)) := by
          rw [Submonoid.coe_mul, mul_pow, hs1, hs2]
          ring
        rw [hsplit, PhiB.map_add, hlin, hlin, (quotMapLoc P t₀ M).map_add,
          (quotMapLoc P t₀ M).map_mul, (quotMapLoc P t₀ M).map_mul,
          quotMapLoc_mk, quotMapLoc_mk, mul_add, ← mul_assoc, ← mul_assoc,
          ← qR.map_mul, ← qR.map_mul, loc_mk_one_mul_left_gen, loc_mk_one_mul_right_gen]
        exact add_comm _ _

private theorem localizePhiGen_mk {B₀ : Type*} [CommRing B₀] [IsDomain B₀]
    (P : Ideal B₀) [P.IsPrime] (t₀ : B₀) (e M : ℕ)
    (PhiB : B₀ →+ B₀ ⧸ Ideal.span {t₀ ^ M})
    (hlin : ∀ b h : B₀, PhiB (b ^ (2 ^ e) * h) = Ideal.Quotient.mk (Ideal.span {t₀ ^ M}) b * PhiB h)
    (b : B₀) (s : P.primeCompl) :
    localizePhiGen P t₀ e M PhiB hlin (Localization.mk b s) =
      Ideal.Quotient.mk (Ideal.span {(algebraMap B₀ (Localization.AtPrime P) t₀) ^ M})
        (Localization.mk 1 s) *
        quotMapLoc P t₀ M (PhiB (b * (s : B₀) ^ (2 ^ e - 1))) := by
  simp only [localizePhiGen, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Localization.liftOn_mk]

private theorem localizePhiGen_algebraMap {B₀ : Type*} [CommRing B₀] [IsDomain B₀]
    (P : Ideal B₀) [P.IsPrime] (t₀ : B₀) (e M : ℕ)
    (PhiB : B₀ →+ B₀ ⧸ Ideal.span {t₀ ^ M})
    (hlin : ∀ b h : B₀, PhiB (b ^ (2 ^ e) * h) = Ideal.Quotient.mk (Ideal.span {t₀ ^ M}) b * PhiB h)
    (b : B₀) :
    localizePhiGen P t₀ e M PhiB hlin (algebraMap B₀ (Localization.AtPrime P) b) =
      quotMapLoc P t₀ M (PhiB b) := by
  have hb : algebraMap B₀ (Localization.AtPrime P) b = Localization.mk b (1 : P.primeCompl) :=
    (Localization.mk_one_eq_algebraMap b).symm
  rw [hb, localizePhiGen_mk]
  simp [Localization.mk_one]

private theorem localizePhiGen_frob_mul {B₀ : Type*} [CommRing B₀] [IsDomain B₀]
    (P : Ideal B₀) [P.IsPrime] (t₀ : B₀) (e M : ℕ)
    (PhiB : B₀ →+ B₀ ⧸ Ideal.span {t₀ ^ M})
    (hlin : ∀ b h : B₀, PhiB (b ^ (2 ^ e) * h) = Ideal.Quotient.mk (Ideal.span {t₀ ^ M}) b * PhiB h)
    (r h : Localization.AtPrime P) :
    localizePhiGen P t₀ e M PhiB hlin (r ^ (2 ^ e) * h) =
      Ideal.Quotient.mk (Ideal.span {(algebraMap B₀ (Localization.AtPrime P) t₀) ^ M}) r *
        localizePhiGen P t₀ e M PhiB hlin h := by
  set q := 2 ^ e
  have hq : 1 ≤ q := Nat.one_le_two_pow
  set qR := Ideal.Quotient.mk (Ideal.span {(algebraMap B₀ (Localization.AtPrime P) t₀) ^ M})
  induction r using Localization.induction_on with
  | H x =>
    induction h using Localization.induction_on with
    | H y =>
      rcases x with ⟨b₁, s₁⟩
      rcases y with ⟨b₂, s₂⟩
      rw [localization_mk_pow, Localization.mk_mul, localizePhiGen_mk, localizePhiGen_mk]
      have hexp :
          b₁ ^ q * b₂ * ((s₁ ^ q * s₂ : P.primeCompl) : B₀) ^ (q - 1) =
            (b₁ * (s₁ : B₀) ^ (q - 1)) ^ q * (b₂ * (s₂ : B₀) ^ (q - 1)) := by
        rw [Submonoid.coe_mul, SubmonoidClass.coe_pow, mul_pow, ← pow_mul, mul_pow, ← pow_mul,
          mul_comm q (q - 1)]
        ring
      rw [hexp, hlin, (quotMapLoc P t₀ M).map_mul, quotMapLoc_mk, ← mul_assoc, ← mul_assoc]
      apply congrArg (· * quotMapLoc P t₀ M (PhiB (b₂ * (s₂ : B₀) ^ (q - 1))))
      rw [← qR.map_mul, ← qR.map_mul]
      apply congrArg qR
      rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul, Localization.mk_mul,
        one_mul, mul_one, mul_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      refine ⟨1, ?_⟩
      have hs1 : (s₁ : B₀) ^ q = (s₁ : B₀) * (s₁ : B₀) ^ (q - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hq, pow_succ, mul_comm]
      simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, SubmonoidClass.coe_pow]
      rw [hs1]
      ring

private theorem mem_sup_span_of_frob_map {R₀ : Type*} [CommRing R₀]
    (I : Ideal R₀) (t₀ delta₀ w : R₀) (ell M e : ℕ)
    (Phi : R₀ →+ R₀ ⧸ Ideal.span {t₀ ^ M})
    (hlin : ∀ r h : R₀, Phi (r ^ (2 ^ e) * h) = Ideal.Quotient.mk (Ideal.span {t₀ ^ M}) r * Phi h)
    (hnorm : Phi (delta₀ ^ ell) = 1)
    (hmem : delta₀ ^ ell * w ^ (2 ^ e) ∈
      Ideal.span ((fun a : R₀ => a ^ (2 ^ e)) '' (I : Set R₀))) :
    w ∈ I ⊔ Ideal.span {t₀ ^ M} := by
  set qR : R₀ →+* R₀ ⧸ Ideal.span {t₀ ^ M} := Ideal.Quotient.mk (Ideal.span {t₀ ^ M})
  have hImg :
      ∀ x ∈ Ideal.span ((fun a : R₀ => a ^ (2 ^ e)) '' (I : Set R₀)),
        ∀ h : R₀, ∃ u ∈ I, Phi (h * x) = qR u := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨a, ha, rfl⟩ h
      obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (Phi h)
      refine ⟨a * r, Ideal.mul_mem_right r I ha, ?_⟩
      rw [mul_comm, hlin, ← hr, qR.map_mul]
    · intro h
      refine ⟨0, Ideal.zero_mem I, ?_⟩
      rw [mul_zero, Phi.map_zero, qR.map_zero]
    · intro x y _ _ hx hy h
      obtain ⟨u₁, hu₁, h1⟩ := hx h
      obtain ⟨u₂, hu₂, h2⟩ := hy h
      refine ⟨u₁ + u₂, Ideal.add_mem I hu₁ hu₂, ?_⟩
      rw [mul_add, Phi.map_add, h1, h2, qR.map_add]
    · intro c x _ hx h
      rw [smul_eq_mul, ← mul_assoc]
      exact hx (h * c)
  obtain ⟨u, huI, huEq⟩ := hImg _ hmem 1
  have hlhs : Phi (1 * (delta₀ ^ ell * w ^ (2 ^ e))) = qR w := by
    rw [one_mul, mul_comm, hlin, hnorm, mul_one]
  have hquot : qR (w - u) = 0 := by
    rw [qR.map_sub, ← hlhs, huEq, sub_self]
  have hsub : w - u ∈ Ideal.span {t₀ ^ M} :=
    Ideal.Quotient.eq_zero_iff_mem.mp hquot
  have hw : u + (w - u) = w := by ring
  exact Submodule.mem_sup.mpr ⟨u, huI, w - u, hsub, hw⟩

private theorem localize_frob_map {B₀ : Type*} [CommRing B₀] [IsDomain B₀]
    (P : Ideal B₀) [P.IsPrime] (t₀ d₀ : B₀) (t₁ : Localization.AtPrime P)
    (ht : t₁ = algebraMap B₀ (Localization.AtPrime P) t₀) (ell M e : ℕ)
    (PhiB : B₀ →+ B₀ ⧸ Ideal.span {t₀ ^ M})
    (hlin : ∀ b h : B₀, PhiB (b ^ (2 ^ e) * h) = Ideal.Quotient.mk (Ideal.span {t₀ ^ M}) b * PhiB h)
    (hnorm : PhiB (d₀ ^ ell) = 1) :
    ∃ PhiR : Localization.AtPrime P →+ Localization.AtPrime P ⧸ Ideal.span {t₁ ^ M},
      (∀ r h : Localization.AtPrime P,
        PhiR (r ^ (2 ^ e) * h) = Ideal.Quotient.mk (Ideal.span {t₁ ^ M}) r * PhiR h) ∧
      PhiR ((algebraMap B₀ (Localization.AtPrime P) d₀) ^ ell) = 1 := by
  subst ht
  refine ⟨localizePhiGen P t₀ e M PhiB hlin, localizePhiGen_frob_mul P t₀ e M PhiB hlin, ?_⟩
  have hd : (algebraMap B₀ (Localization.AtPrime P) d₀) ^ ell =
      algebraMap B₀ (Localization.AtPrime P) (d₀ ^ ell) :=
    ((algebraMap B₀ (Localization.AtPrime P)).map_pow d₀ ell).symm
  rw [hd, localizePhiGen_algebraMap, hnorm, (quotMapLoc P t₀ M).map_one]

/-- Localized version of Proposition `prop:map` (`j = 0`) on `R = B_{m_B}`. -/
theorem exists_frob_map_R (ell M E : ℕ) (hell : 1 ≤ ell) (hM : 1 ≤ M) :
    ∃ (e : ℕ) (PhiR : R →+ R ⧸ Ideal.span {tR ^ M}),
      E ≤ e ∧
      (∀ r h : R, PhiR (r ^ (2 ^ e) * h) = Ideal.Quotient.mk (Ideal.span {tR ^ M}) r * PhiR h) ∧
      PhiR ((algebraMap B R deltaB) ^ ell) = 1 := by
  obtain ⟨e, PhiB, he, hlin, hnorm⟩ := exists_frob_map_B ell M E hell hM
  obtain ⟨PhiR, hlinR, hnormR⟩ := localize_frob_map mB tB deltaB tR rfl ell M e PhiB hlin hnorm
  exact ⟨e, PhiR, he, hlinR, hnormR⟩

/-- Tight-closure consequence (`thm:weak` via `prop:map`):
if `(algebraMap B R deltaB) ^ ell * w ^ (2^e) ∈ I^{[2^e]}` for all `e ≥ E`,
then `w ∈ I ⊔ (tR ^ M)` for every `M ≥ 1`. -/
theorem mem_sup_span_tR_pow_of_delta_tight
    (I : Ideal R) (w : R) (ell E : ℕ) (hell : 1 ≤ ell)
    (htight : ∀ e : ℕ, E ≤ e →
      (algebraMap B R deltaB) ^ ell * w ^ (2 ^ e) ∈
        Ideal.span ((fun a : R => a ^ (2 ^ e)) '' (I : Set R))) :
    ∀ M : ℕ, 1 ≤ M → w ∈ I ⊔ Ideal.span {tR ^ M} := by
  intro M hM
  obtain ⟨e, PhiR, he, hlin, hnorm⟩ := exists_frob_map_R ell M E hell hM
  exact mem_sup_span_of_frob_map I tR (algebraMap B R deltaB) w ell M e PhiR hlin hnorm
    (htight e he)

end Conjectures.Cuts.Refute1c83ec0f1012b38d0190a112
