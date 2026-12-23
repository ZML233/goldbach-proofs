import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M096
import Conjectures.Erdos.MerelAllDimensions.M104
import Conjectures.Erdos.MerelAllDimensions.M107

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- New.WittVanishing.Interpolant.Fractions
section
open NumberField DigitHeight WittVanishing Finset ParabolicBundle Real Subring MvPolynomial
noncomputable section
namespace MvPolynomial
variable {ι : Type*}
theorem exists_pow_dvd_one_sub_mul_pow {Y : MvPolynomial ι ℤ} (hY : Y.totalDegree ≤ 1) (n r : ℕ) :
    ∃ b : MvPolynomial ι ℤ, b.totalDegree ≤ r ∧ Y ^ r ∣ 1 - b * (1 - Y) ^ n := by
  induction n, r using Nat.pincerRecursion with
  | zero_right n => exact ⟨0, by simp⟩
  | zero_left r => exact ⟨1, by simp⟩
  | ind n r ih' ih =>
    simp only [Nat.succ_eq_add_one] at *
    obtain ⟨b, hb, a, eq⟩ := ih
    obtain ⟨b', hb', a', eq'⟩ := ih'
    refine ⟨Y * b + b', ?_, a + (1 - Y) * a', ?_⟩
    · grw [totalDegree_add, totalDegree_mul, hY, hb, hb', add_comm, max_self]
    · linear_combination Y * eq + (1 - Y) * eq'
end MvPolynomial
namespace FractionHeight
variable {F ι : Type} [Field F] [NumberField F] {n k m : ℕ} {τ : ι → F} {B : ℝ}
variable (n τ) in
def AllowsDivision (E j : ℕ) (c : ℝ) : Prop :=
  ∀ ⦃k y B⦄, HasInterpolant n k τ (E * y) (E * B) → HasInterpolant n (k + j) τ y (B + c)
omit [NumberField F] in
theorem AllowsDivision.mul {E E' j j' : ℕ} {c c' : ℝ} (h : AllowsDivision n τ E j c)
    (h' : AllowsDivision n τ E' j' c') (le : c ≤ E') :
    AllowsDivision n τ (E * E') (j + j') (1 + c') := by
  intro k y B hy
  have first : HasInterpolant n (k + j) τ (E' * y) (E' * (B + 1)) :=
    (h (B := E' * B) (by simpa [mul_assoc] using hy)).mono le_rfl (by linarith)
  simpa only [add_assoc] using h' first
theorem allowsDivision_pow {q r : ℕ} (two_le : 2 ≤ q) (centre : 1 / (q : F) ∈ Set.range τ) :
    AllowsDivision n τ (q ^ r) (r + n) (q ^ (2 * n)) := by
  have pos : 0 < q := by omega
  obtain ⟨i, centre⟩ := centre
  intro k y B ⟨P, hP, degree_le, P_le⟩
  rw [Nat.cast_pow] at hP P_le
  have linear : (C (q : ℤ) * X i).totalDegree ≤ 1 := (isHomogeneous_C_mul_X ..).totalDegree_le
  obtain ⟨b, hb, inverse⟩ := exists_pow_dvd_one_sub_mul_pow linear n r
  set x : MvPolynomial ι ℤ := 1 - C (q : ℤ) * X i with x_eq
  set N : ℤ := q ^ r
  have N_pos : 0 < N := by positivity
  replace inverse : C N ∣ 1 - b * x ^ n := by
    rw [mul_pow, ← C_pow] at inverse
    exact dvd_of_mul_right_dvd inverse
  let R : MvPolynomial ι ℤ := AddMonoidAlgebra.ofCoeff ((P * b).coeff.mapRange (· % N) (by simp))
  have R_le (e) : |(R.coeff e : ℝ)| ≤ N := mod_cast
    ((abs_of_nonneg (Int.emod_nonneg _ N_pos.ne')).trans_lt (Int.emod_lt_of_pos _ N_pos)).le
  have reduced : C N ∣ P * b - R := (C_dvd_iff_dvd_coeff ..).2 fun e => Int.dvd_self_sub_emod
  obtain ⟨f, eq⟩ : C N ∣ P - R * x ^ n := by
    convert dvd_add (inverse.mul_left P) (reduced.mul_right (x ^ n)) using 1
    ring
  rw [eq_comm, C_mul'] at eq
  refine ⟨f, ?order, ?degree, fun e => ?size⟩
  case order =>
    let φ := MvPolynomial.map (σ := ι) (Int.castRingHom F)
    have root : φ x ∈ RingHom.ker (eval τ) := by simp [φ, x, centre, pos.ne']
    have ne : (q ^ r : F) ≠ 0 := by simp [pos.ne']
    have scaled : C (q ^ r : F) * (φ f - C y) = φ P - C (q ^ r * y) - φ R * φ x ^ n := by
      rw [mul_sub, ← C_mul, sub_right_comm]
      simpa [N] using congr(φ $eq)
    rw [Interpolates, ← Ideal.unit_mul_mem_iff_mem _ (ne.isUnit.map C), scaled]
    exact sub_mem hP (Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow root n))
  case degree =>
    have x_degree : x.totalDegree ≤ 1 := (totalDegree_sub ..).trans (by simpa using linear)
    have R_degree := calc R.totalDegree
      _ ≤ (P * b).totalDegree :=
          totalDegree_le_of_support_subset (Finsupp.support_mapRange (hf := by simp))
      _ ≤ k + r := by grw [totalDegree_mul, degree_le, hb]
    calc f.totalDegree = (P - R * x ^ n).totalDegree := by
          rw [← eq, totalDegree, totalDegree, support_smul_eq N_pos.ne']
      _ ≤ max k (k + r + n * 1) := by
          grw [totalDegree_sub, totalDegree_mul, totalDegree_pow, degree_le, R_degree, x_degree]
      _ ≤ k + (r + n) := by omega
  case size =>
    have x_le := calc length ι x
      _ ≤ 1 + q := by
          grw [x_eq, map_sub_le_add, C_mul_X_eq_monomial, length_monomial, ← C_1, length_C]
          simp
      _ ≤ q ^ 2 := mod_cast by nlinarith [two_le]
    have error_le : |((R * x ^ n).coeff e : ℝ)| ≤ N * q ^ (2 * n) := by
      grw [abs_coeff_mul_le R_le, map_pow_le_pow' (by simpa using (length_C 1).le), x_le, pow_mul]
    refine le_of_mul_le_mul_left (a := (N : ℝ)) ?_ (by positivity)
    calc N * |(f.coeff e : ℝ)| = |(P.coeff e - (R * x ^ n).coeff e : ℝ)| := by
          rw_mod_cast [← coeff_sub, ← eq, coeff_smul, smul_eq_mul, abs_mul, abs_of_pos N_pos]
      _ ≤ q ^ r * B + N * q ^ (2 * n) := by grw [abs_sub, P_le, error_le]
      _ = N * (B + q ^ (2 * n)) := by simp [N, mul_add]
theorem allowsDivision_pow_two_pow {ℓ : ℕ} (two_le : 2 ≤ ℓ)
    (centre : ∀ j ≤ m, 1 / ((ℓ ^ 2 ^ j : ℕ) : F) ∈ Set.range τ) :
    AllowsDivision n τ ((ℓ ^ 2 ^ m) ^ (2 * n))
      ((m + 1) * (2 * n + n)) (m + ℓ ^ (2 * n)) := by
  induction m with
  | zero => simpa using allowsDivision_pow (by simpa) (centre 0 le_rfl)
  | succ m ih =>
    set q := ℓ ^ 2 ^ m
    rw [show ℓ ^ 2 ^ (m + 1) = q * q by rw [pow_succ, pow_mul, sq], mul_pow]
    have first : AllowsDivision n τ (q ^ (2 * n)) (2 * n + n) (q ^ (2 * n)) :=
      allowsDivision_pow (two_le.trans (Nat.le_self_pow (by simp) ℓ)) (centre m m.le_succ)
    convert first.mul (ih (centre · <| ·.trans m.le_succ)) (by simp) using 1 <;> push_cast <;> ring
open IntegerVarPolynomial in
theorem hasInterpolant_of_hasInterpolantIn {s : Finset (𝓞 F)} {x : F}
    (h : HasInterpolantIn s n k x B) {K : ℝ} (hK : 1 ≤ K)
    (centre : ∀ y ∈ s, ∃ φ : MvPolynomial ι ℤ,
      φ.totalDegree ≤ 1 ∧ eval τ (φ.map (Int.castRingHom F)) = y ∧
        length ι φ ≤ K * house (y : F)) :
    HasInterpolant n k τ x (B * K ^ k) := by
  classical
  obtain ⟨P, hP, interpolates, P_le⟩ := h
  choose! φ linear value_φ short using centre
  let Φ : IntegerVarPolynomial F →ₐ[F] MvPolynomial ι F :=
    aeval fun y => if y ∈ s then (φ y).map (Int.castRingHom F) else C (y : F)
  have moved : (Φ P).Interpolates τ n x :=
    interpolates.comp fun y => by by_cases mem : y ∈ s <;> simp [mem, value_φ, -eval_map]
  have term (c : ℤ) {m} (hm : m ∈ exponents s k) :
      ∃ Q : MvPolynomial ι ℤ, Φ (monomial m c) = Q.map (Int.castRingHom F) ∧ Q.totalDegree ≤ k ∧
        length ι Q ≤ houseNorm (monomial m (c : F)) * K ^ k := by
    refine exponents_induction (p := fun k m =>
      ∃ Q : MvPolynomial ι ℤ, Φ (monomial m c) = Q.map (Int.castRingHom F) ∧ Q.totalDegree ≤ k ∧
        length ι Q ≤ houseNorm (monomial m (c : F)) * K ^ k) hm ?one ?succ ?mul_X
    case one =>
      refine ⟨C c, by simp, (totalDegree_C c).le, ?_⟩
      rw [length_C, houseNorm_monomial]
      simp
    case succ =>
      rintro j m ⟨Q, image, degree_le, norm_le⟩
      exact ⟨Q, image, degree_le.trans j.le_succ, by grw [norm_le, pow_le_pow_right₀ hK j.le_succ]⟩
    case mul_X =>
      rintro j m - y hy ⟨Q, image, degree_le, norm_le⟩
      refine ⟨Q * φ y, ?_, by grw [totalDegree_mul, degree_le, linear y hy], ?_⟩
      · rw [monomial_add_single, map_mul, image]
        simp [Φ, hy]
      · calc length ι (Q * φ y) ≤ houseNorm (monomial m (c : F)) * K ^ j * (K * house (y : F)) := by
              grw [map_mul_le_mul, norm_le, short y hy]
          _ = houseNorm (monomial (m + .single y 1) (c : F)) * K ^ (j + 1) := by
              simp [houseNorm_monomial, Finsupp.prod_add_index', pow_add]
              ring
  obtain ⟨subset, coeffs⟩ := mem_ofDegreeLE.1 hP
  choose c c_eq using coeffs
  choose! Q image degree_le norm_le using fun m (hm : m ∈ P.support) => term (c m) (subset hm)
  simp only [show ∀ m, (c m : F) = P.coeff m from c_eq] at image norm_le
  refine ⟨∑ m ∈ P.support, Q m, ?order, totalDegree_finsetSum_le degree_le, fun e => ?size⟩
  case order =>
    rwa [map_sum, ← sum_congr rfl image, ← map_sum, ← P.as_sum]
  case size =>
    calc _ ≤ ∑ m ∈ P.support, length ι (Q m) := by grw [abs_coeff_le_length, map_sum_le_sum]
      _ ≤ ∑ m ∈ P.support, houseNorm (monomial m (P.coeff m)) * K ^ k := sum_le_sum norm_le
      _ = houseNorm P * K ^ k := by simp only [houseNorm_monomial, houseNorm_apply P, sum_mul]
      _ ≤ B * K ^ k := by gcongr
end FractionHeight
namespace DigitHeight.HeightScales
open FractionHeight IntegerVarPolynomial
variable {F : Type} [Field F] [NumberField F] {n : ℕ} (S : HeightScales F n)
structure SmallInterpolants (R : Subring (𝓞 F)) where
  s : Finset (𝓞 F)
  m : 𝓞 F
  few : FewSmallIntegers s (S.L ^ 3) (exp (S.W ^ 2 * S.J))
  m_ne : m ≠ 0
  interpolates : ∀ x ∈ R,
    HasInterpolantIn s n (S.L ^ 4) (m * x) (exp S.J * house (x : F) + exp (S.W ^ 2 * S.J))
def IsSmallFraction (R : Subring (𝓞 F)) (t₀ : ℕ) (κ : NNReal) (y : F) : Prop :=
  ∃ r : ℕ, r ≤ κ ∧ ∃ x ∈ R.logHouseBall (r * log t₀ + S.J), y = x / t₀ ^ r
def squarings : ℕ := Nat.log 2 ⌊2 * S.W ^ 2 * S.J⌋₊
theorem le_squarings_iff {j : ℕ} : j ≤ S.squarings ↔ 2 ^ j ≤ 2 * S.W ^ 2 * S.J := by
  have one_le : 1 ≤ 2 * S.W ^ 2 * S.J := S.scales.le_monomial
  rw [squarings, Nat.le_log_iff_pow_le one_lt_two (by simpa), Nat.le_floor_iff (by positivity)]
  simp
theorem squarings_le : S.squarings ≤ 4 * S.L ^ 2 :=
  (pow_le_pow_iff_right₀ one_lt_two).1 <|
    calc (2 : ℝ) ^ S.squarings ≤ S.J ^ 2 := (S.le_squarings_iff.1 le_rfl).trans S.scales.le_monomial
      _ ≤ exp (2 * S.L ^ 2) := S.sq_le_exp le_rfl
      _ ≤ 2 ^ (4 * S.L ^ 2) := exp_le_two_pow (by push_cast; linarith)
namespace SmallInterpolants
variable {S} {R : Subring (𝓞 F)} (P : S.SmallInterpolants R) {t₀ ℓ : ℕ}
abbrev Variable : Type := Option (Iic S.squarings ⊕ P.s)
theorem card_variable_le : (Fintype.card P.Variable : ℝ) ≤ S.L ^ 5 := by
  grw [Fintype.card_option, Fintype.card_sum, Fintype.card_coe, Nat.card_Iic, S.squarings_le,
    Fintype.card_coe, P.few.card_le]
  simpa using S.scales.le_monomial
variable (t₀ ℓ) in
structure IsCentre {ι : Type} (τ : ι → F) : Prop where
  first : 1 / ((t₀ * ℓ : ℕ) : F) ∈ Set.range τ
  bases : ∀ j ≤ S.squarings, 1 / ((ℓ ^ 2 ^ j : ℕ) : F) ∈ Set.range τ
  member : ∀ y ∈ P.s, ∃ a : ℕ, (ℓ : ℝ) ^ a ≤ 2 + 6 * house (y : F) ∧
    (1 + ℓ * y : F) / ℓ ^ (a + 1) ∈ Set.range τ
variable (hℓ : ℓ ∈ Set.Icc 2 3) (log_mem : S.W ^ 4 * log t₀ ∈ Set.Icc S.J (2 * S.J))
include hℓ log_mem
theorem log_mul_le : log (t₀ * ℓ : ℕ) ≤ S.J := by
  have pos := S.pos_of_le_mul_log log_mem.1
  grw [Nat.cast_mul, hℓ.2, log_mul (by positivity) (by positivity), log_le_self (Nat.cast_nonneg 3),
    (le_div_iff₀' S.scales.pos_of_isMonomial).2 log_mem.2]
  · exact S.scales.le_monomial
  · positivity [two_pos.trans_le hℓ.1]
theorem isFarChain_of_le_pow {ι : Type} {g : ι → 𝓞 F} {e : ι → ℕ} (e_pos : ∀ i, e i ≠ 0)
    (mem : ∀ i, (ℓ ^ e i : ℝ) ∈ Set.Icc (2 * house (1 + ℓ * g i : F)) (exp (S.W ^ 3 * S.J))) :
    S.IsFarChain (Option.elim' 1 (1 + ℓ * g ·)) (Option.elim' (t₀ * ℓ) (ℓ ^ e ·)) := by
  have ℓ_pos : 0 < ℓ := two_pos.trans_le hℓ.1
  have two_le : 2 ≤ t₀ * ℓ :=
    hℓ.1.trans (Nat.le_mul_of_pos_left ℓ (S.pos_of_le_mul_log log_mem.1))
  have first : HasDominantDenominator (1 : 𝓞 F) (t₀ * ℓ) :=
    { isCoprime := isCoprime_one_left
      pos := two_pos.trans_le two_le
      house_le := by simpa [house] using mod_cast two_le }
  have log_first : log (t₀ * ℓ : ℕ) ≤ S.W ^ 3 * S.J :=
    (log_mul_le hℓ log_mem).trans S.scales.le_monomial
  have other (i) : HasDominantDenominator (1 + ℓ * g i : 𝓞 F) (ℓ ^ e i) :=
    { isCoprime := by simpa using (isCoprime_one_left.add_mul_left_left (g i)).pow_right
      pos := pow_pos ℓ_pos _
      house_le := mod_cast (mem i).1 }
  have log_other (i) : log (ℓ ^ e i : ℕ) ≤ S.W ^ 3 * S.J :=
    (log_le_iff_le_exp (by positivity)).2 (mod_cast (mem i).2)
  exact
    { far := Option.rec first other
      log_le := Option.rec log_first log_other
      exists_base := ⟨ℓ, none, by simp [Option.forall, e_pos], by simp [Option.forall, pow_mem]⟩ }
theorem exists_isFarChain : ∃ (t : P.Variable → 𝓞 F) (q : P.Variable → ℕ) (M : ℕ),
    S.IsFarChain t q ∧ ∏ i, q i = t₀ * ℓ ^ M ∧ P.IsCentre t₀ ℓ fun i => t i / q i := by
  have base_mem (j) (hj : j ≤ S.squarings) :
      (ℓ ^ 2 ^ j : ℝ) ∈ Set.Icc 2 (exp (S.W ^ 3 * S.J)) := by
    refine ⟨mod_cast hℓ.1.trans (Nat.le_self_pow (by simp) ℓ), ?_⟩
    calc (ℓ ^ 2 ^ j : ℝ) ≤ exp (2 ^ j * ℓ) := by simpa using pow_le_exp_mul ℓ.cast_nonneg (2 ^ j)
      _ ≤ exp (2 * S.W ^ 2 * S.J * 3) := by grw [hℓ.2, Nat.cast_ofNat, S.le_squarings_iff.1 hj]
      _ ≤ exp (S.W ^ 3 * S.J) := exp_le_exp.2 S.scales.le_monomial
  have near (y : 𝓞 F) : ∃ a : ℕ, 2 + 6 * house (y : F) ∈ Set.Ico (ℓ ^ a : ℝ) (ℓ ^ (a + 1)) :=
    exists_nat_pow_near (by linarith [house_nonneg (y : F)]) (Nat.one_lt_cast.2 hℓ.1)
  choose a a_le lt_a using near
  have member_mem (y) (hy : y ∈ P.s) :
      (ℓ ^ (a y + 1) : ℝ) ∈ Set.Icc (2 * house (1 + ℓ * y : F)) (exp (S.W ^ 3 * S.J)) := by
    constructor
    · calc 2 * house (1 + ℓ * y : F) ≤ 2 * (1 + 3 * house (y : F)) := by
            have nonneg := house_nonneg (y : F)
            grw [house_add_le, house_nat_mul, hℓ.2]
            simp [house]
        _ ≤ ℓ ^ (a y + 1) := by linarith [lt_a y]
    · have one_le : 1 ≤ exp (S.W ^ 2 * S.J) := one_le_exp (by positivity [S.J_pos])
      calc (ℓ ^ (a y + 1) : ℝ) ≤ (2 + 6 * exp (S.W ^ 2 * S.J)) * 3 := by
            grw [pow_succ, a_le, P.few.house_le y hy, hℓ.2, Nat.cast_ofNat]
        _ ≤ exp (S.W ^ 2 * S.J) * (23 + 1) := by linarith
        _ ≤ exp (S.W ^ 2 * S.J + 23) := by grw [add_one_le_exp, exp_add]
        _ ≤ exp (S.W ^ 3 * S.J) := exp_le_exp.2 S.scales.le_monomial
  let g : Iic S.squarings ⊕ P.s → 𝓞 F := Sum.elim 0 (↑)
  let e : Iic S.squarings ⊕ P.s → ℕ := Sum.elim (2 ^ ·.1) (a · + 1)
  let t : P.Variable → 𝓞 F := Option.elim' 1 (1 + ℓ * g ·)
  let q : P.Variable → ℕ := Option.elim' (t₀ * ℓ) (ℓ ^ e ·)
  have chain : S.IsFarChain t q := isFarChain_of_le_pow hℓ log_mem (by simp [e]) fun
    | .inl j => by simpa [g, e, house] using base_mem j (mem_Iic.1 j.2)
    | .inr y => member_mem y y.2
  have product := calc ∏ i, q i
    _ = t₀ * ℓ * ∏ i, ℓ ^ e i := Fintype.prod_option _
    _ = t₀ * ℓ ^ (1 + ∑ i, e i) := by rw [prod_pow_eq_pow_sum, pow_add, pow_one, mul_assoc]
  have centre : P.IsCentre t₀ ℓ fun i => t i / q i :=
    { first := ⟨none, by simp [t, q]⟩
      bases j le := ⟨some (.inl ⟨j, mem_Iic.2 le⟩), by simp [t, q, g, e]⟩
      member y hy := ⟨a y, a_le y, some (.inr ⟨y, hy⟩), by simp [t, q, g, e]⟩ }
  exact ⟨t, q, _, chain, product, centre⟩
variable {P} {ι : Type} {τ : ι → F} (h : P.IsCentre t₀ ℓ τ)
include h
omit log_mem in
theorem IsCentre.hasInterpolant_mul {x} (hx : x ∈ R) : HasInterpolant n (S.L ^ 4) τ (P.m * x)
    (exp S.J * (exp S.J * house (x : F) + exp (S.W ^ 2 * S.J))) := by
  obtain ⟨o, value_o⟩ := h.bases 0 zero_le
  have linear (y) (hy : y ∈ P.s) : ∃ φ : MvPolynomial ι ℤ, φ.totalDegree ≤ 1 ∧
      eval τ (φ.map (Int.castRingHom F)) = y ∧ length ι φ ≤ 9 * house (y : F) := by
    by_cases zero : (y : F) = 0
    · exact ⟨0, by simp [zero, house]⟩
    obtain ⟨a, le, i, value_i⟩ := h.member y hy
    refine ⟨C (ℓ ^ a : ℤ) * X i - X o, ?degree, ?value, ?length⟩
    case degree => exact ((isHomogeneous_C_mul_X ..).sub (isHomogeneous_X ..)).totalDegree_le
    case value =>
      simp [value_i, value_o, pow_succ]
      field [(two_pos.trans_le hℓ.1).ne']
    case length =>
      calc _ ≤ (ℓ ^ a + 1 : ℝ) := by
            grw [map_sub_le_add, C_mul_X_eq_monomial, X, length_monomial, length_monomial]
            simp
        _ ≤ 9 * house (y : F) := by linarith [le, one_le_house_of_isIntegral y.isIntegral_coe zero]
  set B := exp S.J * house (x : F) + exp (S.W ^ 2 * S.J)
  have moved : HasInterpolant n (S.L ^ 4) τ (P.m * x) (B * 9 ^ S.L ^ 4) :=
    hasInterpolant_of_hasInterpolantIn (P.interpolates x hx) (by norm_num) linear
  have slack : (9 : ℝ) ^ S.L ^ 4 ≤ exp S.J :=
    calc _ ≤ exp (S.L ^ 4 * 9) := by grw [pow_le_exp_mul (by norm_num), Nat.cast_pow]
      _ ≤ exp S.J := exp_le_exp.2 S.scales.le_monomial
  have nonneg : 0 ≤ B := by positivity [house_nonneg (x : F)]
  exact moved.mono le_rfl (by grw [slack, mul_comm])
omit log_mem in
theorem IsCentre.exists_exp_le_and_allowsDivision :
    ∃ E : ℕ, exp (S.W ^ 2 * S.J) ≤ E ∧ AllowsDivision n τ E S.W (2 * S.W) := by
  set k := S.squarings
  have lt_pow : 2 * S.W ^ 2 * S.J < 2 ^ (k + 1) := not_le.1 (mt S.le_squarings_iff.2 (by omega))
  refine ⟨(ℓ ^ 2 ^ k) ^ (2 * n), ?large, fun d y B hy => ?divide⟩
  case large =>
    calc exp (S.W ^ 2 * S.J) ≤ 2 ^ 2 ^ (k + 1) := exp_le_two_pow (by push_cast; linarith)
      _ = ((2 ^ 2 ^ k) ^ (2 * 1) : ℕ) := mod_cast pow_mul 2 (2 ^ k) 2
      _ ≤ ((ℓ ^ 2 ^ k) ^ (2 * n) : ℕ) := by grw [← hℓ.1, ← S.depth_pos.nat_succ_le]
  case divide =>
    have divided : HasInterpolant n (d + (k + 1) * (2 * n + n)) τ y (B + (k + ℓ ^ (2 * n))) :=
      allowsDivision_pow_two_pow hℓ.1 h.bases hy
    have k_le : (k : ℝ) ≤ 4 * S.L ^ 2 := mod_cast S.squarings_le
    have k_bounded := S.scales.boundedBy_of_nonneg_of_le k_le
    have degree_le : (k + 1) * (2 * n + n) ≤ S.W := by
      rify
      exact S.scales.le_monomial
    refine divided.mono (by grw [degree_le]) (add_le_add_right ?_ B)
    calc (k + ℓ ^ (2 * n) : ℝ) ≤ k + ((3 : ℕ) ^ 2) ^ n := by grw [hℓ.2, pow_mul]
      _ ≤ k + S.W := by grw [S.pow_le_W S.scales.le_monomial]
      _ ≤ 2 * S.W := S.scales.le_monomial
theorem IsCentre.hasInterpolant_div {r : ℕ} {x} (hx : x ∈ R.logHouseBall (r * log t₀ + S.J)) :
    HasInterpolant n (r + 4 * S.W ^ 4) τ (P.m * (x / t₀ ^ r) / t₀ ^ (3 * S.W ^ 4)) S.U := by
  obtain ⟨E, le_E, divide⟩ := h.exists_exp_le_and_allowsDivision hℓ
  have pos := S.pos_of_le_mul_log log_mem.1
  have ℓ_pos : 0 < ℓ := two_pos.trans_le hℓ.1
  set y := P.m * (x / t₀ ^ r : F) / t₀ ^ (3 * S.W ^ 4)
  let k := r + 3 * S.W ^ 4
  let N := (t₀ * ℓ) ^ k * E
  have value_eq : (P.m * ((ℓ ^ k * E : ℕ) * x : 𝓞 F) : F) = N * y := by
    push_cast [y, N, k, mul_pow, pow_add]
    field [pos.ne']
  have exp_le : exp S.J ≤ t₀ ^ S.W ^ 4 :=
    le_pow_of_log_le (by positivity) (by simpa using log_mem.1)
  have house_le : house ((ℓ ^ k * E : ℕ) * x : F) ≤ (ℓ ^ k * E * t₀ ^ (r + S.W ^ 4) : ℕ) := by
    grw [house_nat_mul, hx.2, exp_add, exp_nat_mul, exp_log (by positivity), exp_le]
    simp [pow_add]
  have start : HasInterpolant n (S.L ^ 4) τ (N * y) (N * 2) := by
    rw [← value_eq]
    refine (h.hasInterpolant_mul hℓ (mul_mem (natCast_mem ..) hx.1)).mono le_rfl ?_
    have pow_le : t₀ ^ S.W ^ 4 ≤ (t₀ * ℓ) ^ k :=
      pow_le_pow (Nat.le_mul_of_pos_right t₀ ℓ_pos) (mul_pos pos ℓ_pos) (by omega)
    calc exp S.J * (exp S.J * house ((ℓ ^ k * E : ℕ) * x : F) + exp (S.W ^ 2 * S.J))
        ≤ t₀ ^ S.W ^ 4 * (t₀ ^ S.W ^ 4 * (ℓ ^ k * E * t₀ ^ (r + S.W ^ 4) : ℕ) + E) := by
          grw [house_le, le_E, exp_le, exp_le]
      _ = N + (t₀ ^ S.W ^ 4 * E : ℕ) := by push_cast [N, k]; ring
      _ ≤ N * 2 := by grw [pow_le, mul_two]
  have error_le := calc ((t₀ * ℓ : ℕ) : ℝ) ^ (2 * n)
    _ ≤ exp S.J ^ (2 * n) := by grw [le_exp_of_log_le (log_mul_le hℓ log_mem)]
    _ = exp (2 * n * S.J) := by simp [← exp_nat_mul]
    _ ≤ E := (exp_le_exp.2 S.scales.le_monomial).trans le_E
  have both : AllowsDivision n τ N (k + n + S.W) (1 + 2 * S.W) :=
    (allowsDivision_pow (hℓ.1.trans (Nat.le_mul_of_pos_left ℓ pos)) h.first).mul divide error_le
  have divided : HasInterpolant n (S.L ^ 4 + (k + n + S.W)) τ y (2 + (1 + 2 * S.W)) := both start
  have degree_le : S.L ^ 4 + n + S.W ≤ S.W ^ 4 := by
    rify
    exact S.scales.le_monomial
  exact divided.mono (by omega) S.scales.le_monomial
end SmallInterpolants
end DigitHeight.HeightScales
end
end

-- New.WittVanishing.FiltrationLiouville.Points
section
open Discrete NumberField DigitHeight DigitWeight WittJet Finset FiltrationCone RealFiltration
  MetricLattice
open scoped NNReal
noncomputable section
namespace WittVanishing
structure JetScales {F : Type} [Field F] [NumberField F] (R : Subring (𝓞 F)) (n : ℕ) (C : Type)
    [Fintype C] extends HeightScales F n where
  t₀ : ℕ
  log_mem : toHeightScales.W ^ 4 * Real.log t₀ ∈ Set.Icc J (2 * J)
  maxExponent : ℕ
  maxExponent_le : maxExponent ≤ toHeightScales.W ^ 5
  errorRatio : ℕ
  interpolants : toHeightScales.SmallInterpolants R
  nonempty_wittIndex : Nonempty (WittIndex C n)
  mul_le_errorRatio : 2 ^ 113 * (Fintype.card (WittIndex C n) * n) ≤ errorRatio
  pow_le : errorRatio ^ (20 * Fintype.card (WittIndex C n)) * toHeightScales.W ^ 4 ≤ maxExponent
namespace JetScales
variable {F : Type} [Field F] [NumberField F] {R : Subring (𝓞 F)} {n : ℕ} {C : Type} [Fintype C]
  (X : JetScales R n C)
theorem card_le_errorRatio : 1000 * Fintype.card (WittIndex C n) ≤ X.errorRatio := by
  grw [← X.mul_le_errorRatio, ← X.depth_pos.nat_succ_le]
  lia
include X in
theorem card_pos : 0 < Fintype.card (WittIndex C n) := Fintype.card_pos_iff.2 X.nonempty_wittIndex
theorem thousand_le_errorRatio : 1000 ≤ X.errorRatio := by
  linarith [X.card_le_errorRatio, X.card_pos]
theorem pow_mul_J_le {j : ℕ} (hj : j ≤ 20 * Fintype.card (WittIndex C n)) :
    X.errorRatio ^ j * X.J ≤ X.maxExponent * Real.log X.t₀ := by
  grw [X.log_mem.1, ← X.pow_le, ← Nat.pow_le_pow_right (by linarith [X.thousand_le_errorRatio]) hj]
  simp [mul_assoc]
theorem errorRatio_pow_le {j : ℕ} (hj : j ≤ 20 * Fintype.card (WittIndex C n)) :
    X.errorRatio ^ j ≤ X.W := by
  refine le_of_mul_le_mul_right ?_ (pow_pos X.W_pos 4)
  grw [Nat.pow_le_pow_right (by linarith [X.thousand_le_errorRatio]) hj, X.pow_le,
    X.maxExponent_le, ← pow_succ']
theorem errorRatio_le : X.errorRatio ≤ X.W := by
  simpa using X.errorRatio_pow_le (j := 1) (by lia [X.card_pos])
theorem one_le_maxExponent : (1 : ℝ≥0) ≤ X.maxExponent :=
  mod_cast X.pow_le.trans' (Nat.succ_le_of_lt (by positivity [X.thousand_le_errorRatio, X.W_pos]))
theorem card_sum_le_W : Fintype.card (WittIndex C n ⊕ WittIndex C n) ≤ X.W := by
  grw [Fintype.card_sum, ← X.errorRatio_le, ← X.card_le_errorRatio]
  omega
instance {c e} [X.scales.IsBoundedBy (X.W ^ 5) c e] : X.scales.IsBoundedBy X.maxExponent c e :=
  X.scales.boundedBy_of_nonneg_of_le (x := X.W ^ 5) (by exact_mod_cast X.maxExponent_le)
instance {c e} [X.scales.IsBoundedBy X.W c e] : X.scales.IsBoundedBy X.errorRatio c e :=
  X.scales.boundedBy_of_nonneg_of_le (x := X.W) (mod_cast X.errorRatio_le)
theorem log_t₀_le : Real.log X.t₀ ≤ 2 * X.J / X.W ^ 4 :=
  (le_div_iff₀' X.scales.pos_of_isMonomial).2 X.log_mem.2
theorem t₀_ne_zero : X.t₀ ≠ 0 := (X.pos_of_le_mul_log X.log_mem.1).ne'
theorem normalizedLogAbsNorm_t₀_le : normalizedLogAbsNorm ((X.t₀ : 𝓞 F) : F) ≤ X.U * X.J :=
  (normalizedLogAbsNorm_natCast _).trans_le (X.log_t₀_le.trans X.scales.le_monomial)
abbrev firstWittCoord (c : C) : WittIndex C n := ⟨c, 0, X.depth_pos⟩
abbrev lineWeight [DecidableEq C] (β : WittIndex C n) :
    WittIndex C n ⊕ WittIndex C n → DigitWeight n := Pi.single (.inl β) (low n (blockDepth β))
def smallIntegers : X.DigitUniformTuple (WittIndex C n ⊕ WittIndex C n) :=
  (X.exists_independent _ (DependsOnFinite.const ())).choose
theorem smallIntegers_mem (ω α) : X.smallIntegers ω α ∈ Subring.logHouseBall ⊥ X.U :=
  (X.exists_independent _ (DependsOnFinite.const ())).choose_spec.2.2 ω α
section
variable [DecidableEq C] (β : WittIndex C n) (i : ℕ) (N : 𝓞 F)
abbrev lineMap : Module.End (𝓞 F) (WittIndex C n ⊕ WittIndex C n → 𝓞 F) :=
  (Matrix.fromBlocks (.diagonal fun _ => (X.t₀ ^ i : 𝓞 F)) (.diagonal fun _ => N) 0 1).toLin'
theorem det_lineMap_ne_zero : (X.lineMap i N).det ≠ 0 := by simp [X.t₀_ne_zero]
def lineTuple := X.smallIntegers.map _ (X.det_lineMap_ne_zero i N)
@[simp] theorem lineTuple_inl (ω) : X.lineTuple i N ω (.inl β) =
    X.t₀ ^ i * X.smallIntegers ω (.inl β) + N * X.smallIntegers ω (.inr β) := by
  simp [lineTuple, HeightScales.DigitUniformTuple.map, Matrix.fromBlocks_mulVec]
@[simp] theorem lineTuple_inr (ω) : X.lineTuple i N ω (.inr β) = X.smallIntegers ω (.inr β) := by
  simp [lineTuple, HeightScales.DigitUniformTuple.map, Matrix.fromBlocks_mulVec]
def linePoint : X.toFiltrationCone := (X.lineTuple i N).point (lineWeight β)
end
def weightPoint (b : WittIndex C n → ℝ≥0) : X.toFiltrationCone :=
  X.smallIntegers.point (rightWeight b)
end JetScales
end WittVanishing
end
end

-- New.WittVanishing.FiltrationLiouville.Main
section
open NumberField CatZeroCone RealFiltration CatZeroCone.Ultralimit FiltrationCone
  MetricLattice
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace DigitHeight.HeightScales
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {S : HeightScales F n} {t₀ w : 𝓞 F}
  {η ζ ξ ξ' T T' Y K : S.toFiltrationCone}
variable (t₀ η T) in
def residualHeight : ℝ := S.ht T + S.J / S.U ^ 2 * ‖T‖ - (S.divisorPairing t₀).excess T η
theorem residualHeight_zero : (residualHeight t₀ 0) T = S.ht T + S.J / S.U ^ 2 * ‖T‖ := by
  simp [residualHeight, BusemannPairing.excess, BusemannPairing.zero_right]
theorem residualHeight_le_residualHeight_zero : (residualHeight t₀ η) T ≤ (residualHeight t₀ 0) T :=
  (sub_le_self _ (sub_nonneg.2 (BusemannPairing.inner_le ..))).trans_eq residualHeight_zero.symm
theorem residualHeight_sup_and_inf_le : (residualHeight t₀ 0) (T ⊔ T') ≤ (residualHeight t₀ 0) T + (residualHeight t₀ 0) T' ∧
    (residualHeight t₀ 0) (T ⊓ T') ≤ (residualHeight t₀ 0) T + (residualHeight t₀ 0) T' := by
  have J_pos := S.J_pos
  simp only [residualHeight_zero, ht]
  constructor
  · grw [lipschitzHeight_sup_le, norm_sup_le, mul_add, add_add_add_comm]
  · grw [lipschitzHeight_inf_le, norm_inf_le, mul_add, add_add_add_comm]
theorem residualHeight_shift_le {l : ℝ} (hl : |l| ≤ S.U ^ 2) :
    (residualHeight t₀ η) (T.shift l) ≤ (residualHeight t₀ η) T + S.J := by
  have J_pos := S.J_pos
  have norm_le : ‖T.shift l‖ ≤ ‖T‖ + S.U ^ 2 := by
    grw [Ultralimit.shift, norm_coneAdd_le, isConeEmbedding_ofConst.norm_map, norm_const, ← hl]
    simp
  have unit : S.J / S.U ^ 2 * S.U ^ 2 ≤ S.J := S.scales.le_monomial
  grw [residualHeight, excess_shift_left, ht, lipschitzHeight_shift_le, norm_le,
    residualHeight]
  linarith
variable (ht₀ : normalizedLogAbsNorm (t₀ : F) ≤ S.U * S.J) (low : HasNegligibleHeight η)
include ht₀ low
theorem mul_norm_le_residualHeight : S.J / S.U ^ 2 / 2 * ‖T‖ ≤ (residualHeight t₀ η) T := by
  have nonneg := norm_nonneg T
  grw [residualHeight, low.excess_le ht₀ (Λ := S.Λ) S.scales.le_monomial,
    (S.scales.le_monomial : S.J / S.U ^ 11 ≤ S.J / S.U ^ 2 / 2)]
  exact le_of_eq (by ring)
variable (coprime : IsCoprime t₀ w) (hw : normalizedLogAbsNorm (w : F) ≤ S.U * S.J)
include coprime hw
theorem residualHeight_inf_add_le (hξ : ‖ξ‖ ≤ S.U ^ 2) :
    (residualHeight t₀ η) (T ⊓ T') + submodularGap ((S.divisorPairing w).pair · ξ) T T' +
      (normalizedLogAbsNorm ((t₀ : 𝓞 F) : F)) * submodularGap (⟪·, η⟫) T T' ≤ 2 * ((residualHeight t₀ η) T + (residualHeight t₀ η) T') := by
  let B (y) := (S.divisorPairing t₀).pair y η + (S.divisorPairing w).pair y ξ
  let G := S.Λ / 5
  have J_pos := S.J_pos
  have size_le : (normalizedLogAbsNorm ((t₀ : 𝓞 F) : F)) * ‖η‖ + (normalizedLogAbsNorm ((w : 𝓞 F) : F)) * ‖ξ‖ ≤ G := by
    have η_nonneg := norm_nonneg η
    have ξ_nonneg := norm_nonneg ξ
    grw [ht₀, hw, low.norm_le, hξ]
    exact S.scales.le_monomial (y := S.Λ / 5)
  have moved : IsLocalSum G B := isLocalSum_divisorPairing_add coprime size_le
  let H (Λ) (y : S.toFiltrationCone) := lipschitzHeight Λ y
  have submodular : S.ht (T ⊓ T') + H G (T ⊔ T') + submodularGap B T T' ≤
      H (S.Λ + G + 3 * G) T + H (S.Λ + G + 3 * G) T' :=
    lipschitzHeight_inf_add_sup_le ..
  let e (y) := (S.divisorPairing t₀).excess y η
  let ε := S.J / S.U ^ 2
  have general (y) : e y - ε / 2 * ‖y‖ ≤ H G y := by
    have nonneg := norm_nonneg y
    grw [sub_le_iff_le_add, ← (S.scales.le_monomial : S.J / S.U ^ 11 ≤ S.J / S.U ^ 2 / 2)]
    exact low.excess_le ht₀ (S.scales.le_monomial (y := S.Λ / 5))
  have concave (y) : H (S.Λ + G + 3 * G) y + H G y ≤ 2 * S.ht y :=
    lipschitzHeight_add_le_two_mul (by push_cast [G]; ring)
  calc _ = S.ht (T ⊓ T') + e (T ⊔ T') + submodularGap B T T' + ε * ‖T ⊓ T'‖ - (e T + e T') := by
        simp only [residualHeight, submodularGap, B, e, BusemannPairing.excess]
        ring
    _ ≤ 2 * (S.ht T - e T) + 2 * (S.ht T' - e T') +
        (ε / 2 * (‖T‖ + ‖T'‖ + ‖T ⊔ T'‖) + ε * ‖T ⊓ T'‖) := by
        linarith only [submodular, general (T ⊔ T'), concave T, concave T', general T, general T']
    _ ≤ 2 * ((residualHeight t₀ η) T + (residualHeight t₀ η) T') := by
        grw [norm_sup_le, norm_inf_le, residualHeight, residualHeight]
        linarith
theorem liouville_inequality_filtration {r : ℝ≥0} (η_eq : η = r • ζ) (low' : HasNegligibleHeight ξ)
    (congruent : (S.divisorPairing w).defect ξ' ξ ≤ S.J / S.U ^ 7) {a l g γ γ' s ε : ℝ}
    (weights : T ≤ ζ.shift l) (below : T ≤ ξ'.shift a)
    (heavy : (T ⊔ Y) ⊓ ζ.shift (l - γ') ≤ Y) (K_le : K ≤ Y)
    (heavy' : Y ⊓ ζ.shift (l - γ) ≤ K) (order : Y ⊓ ξ.shift (a + g) ≤ K)
    (slope : s ≤ g * (normalizedLogAbsNorm ((w : 𝓞 F) : F)) - γ * (r * (normalizedLogAbsNorm ((t₀ : 𝓞 F) : F))))
    (tight : (residualHeight t₀ η) T ≤ ε) (Y_low : (residualHeight t₀ 0) Y ≤ ε) (K_low : (residualHeight t₀ 0) K ≤ ε) :
    s * (relVal T K - relVal T Y) ≤ 3 * (γ' * (r * (normalizedLogAbsNorm ((t₀ : 𝓞 F) : F)))) * relVal T Y + 15 * ε := by
  let P := S.divisorPairing w
  have cut {T K ξ γ} (hξ : ‖ξ‖ ≤ S.U ^ 2) (le : T ≤ ζ.shift l)
      (inf_le : (T ⊔ K) ⊓ ζ.shift (l - γ) ≤ K) : (residualHeight t₀ η) (T ⊓ K) + submodularGap (P.pair · ξ) T K ≤
        2 * ((residualHeight t₀ η) T + (residualHeight t₀ 0) K) + γ * (r * (normalizedLogAbsNorm ((t₀ : 𝓞 F) : F))) * relVal T K := by
    have cost : -γ * relVal T K ≤ submodularGap (⟪·, ζ⟫) T K := by
      simpa using mul_relVal_le_submodularGap_inner le inf_le
    have gap_eq : submodularGap (⟪·, η⟫) T K = r * submodularGap (⟪·, ζ⟫) T K := by
      simp only [η_eq, submodularGap, CatZeroCone.inner_smul_right, mul_add, mul_sub]
    have nonneg := normalizedLogAbsNorm_nonneg t₀
    calc _ ≤ 2 * ((residualHeight t₀ η) T + (residualHeight t₀ η) K) - (normalizedLogAbsNorm ((t₀ : 𝓞 F) : F)) * submodularGap (⟪·, η⟫) T K :=
          le_sub_iff_add_le.2 (residualHeight_inf_add_le ht₀ low coprime hw hξ)
      _ ≤ 2 * ((residualHeight t₀ η) T + (residualHeight t₀ 0) K) - (normalizedLogAbsNorm ((t₀ : 𝓞 F) : F)) * (r * (-γ * relVal T K)) := by
          grw [gap_eq, cost, residualHeight_le_residualHeight_zero (T := K)]
      _ = _ := by ring
  have first : (residualHeight t₀ η) (T ⊓ Y) ≤ 2 * ((residualHeight t₀ η) T + (residualHeight t₀ 0) Y) + γ' * (r * (normalizedLogAbsNorm ((t₀ : 𝓞 F) : F))) * relVal T Y := by
    simpa [submodularGap, BusemannPairing.zero_right] using cut (ξ := 0) (by simp) weights heavy
  set Z := T ⊓ Y
  have inside : Z ⊔ K ≤ Y := sup_le inf_le_right K_le
  have second : (residualHeight t₀ η) (Z ⊓ K) + submodularGap (P.pair · ξ) Z K ≤
      2 * ((residualHeight t₀ η) Z + (residualHeight t₀ 0) K) + γ * (r * (normalizedLogAbsNorm ((t₀ : 𝓞 F) : F))) * relVal Z K :=
    cut low'.norm_le (inf_le_of_left_le weights) ((inf_le_inf_right _ inside).trans heavy')
  have gain : g * (normalizedLogAbsNorm ((w : 𝓞 F) : F)) * relVal Z K ≤ submodularGap (P.pair · ξ) Z K + P.excess Y ξ +
      dist Z (Z ⊓ K) * √((normalizedLogAbsNorm ((w : 𝓞 F) : F)) * (2 * P.defect ξ' ξ)) := by
    simpa using P.mul_relVal_le_submodularGap ((S.pairing w).atScales_monotone_sub _)
      ((S.pairing w).atScales_shift_right _) (inf_le_of_left_le below) inside order
  have J_pos := S.J_pos
  have general : P.excess Y ξ ≤ (residualHeight t₀ 0) Y := by
    rw [residualHeight_zero, ← sub_nonneg]
    exact (mul_norm_le_residualHeight hw low').trans' (by positivity [norm_nonneg Y])
  have root_le : √((normalizedLogAbsNorm ((w : 𝓞 F) : F)) * (2 * P.defect ξ' ξ)) ≤ S.J / S.U ^ 2 / 2 := by
    have nonneg := P.defect_nonneg ξ' ξ
    rw [Real.sqrt_le_left (by positivity)]
    grw [hw, congruent]
    exact S.scales.le_monomial
  have moved : dist Z (Z ⊓ K) * √((normalizedLogAbsNorm ((w : 𝓞 F) : F)) * (2 * P.defect ξ' ξ)) ≤ (residualHeight t₀ η) Z + (residualHeight t₀ η) (Z ⊓ K) := by
    grw [root_le, dist_triangle_right _ _ 0, ← norm_def, ← norm_def, mul_comm, mul_add,
      mul_norm_le_residualHeight ht₀ low, mul_norm_le_residualHeight ht₀ low]
  have nonneg := relVal_nonneg Z K
  calc _ = s * relVal Z K := by simp [Z, relVal, inf_assoc, K_le]
    _ ≤ g * (normalizedLogAbsNorm ((w : 𝓞 F) : F)) * relVal Z K - γ * (r * (normalizedLogAbsNorm ((t₀ : 𝓞 F) : F))) * relVal Z K := by grw [slope, sub_mul]
    _ ≤ submodularGap (P.pair · ξ) Z K + (residualHeight t₀ 0) Y + ((residualHeight t₀ η) Z + (residualHeight t₀ η) (Z ⊓ K)) -
        γ * (r * (normalizedLogAbsNorm ((t₀ : 𝓞 F) : F))) * relVal Z K := by grw [gain, general, moved]
    _ ≤ 3 * (residualHeight t₀ η) Z + (residualHeight t₀ 0) Y + 2 * (residualHeight t₀ 0) K := by linear_combination second
    _ ≤ 3 * (2 * (ε + ε) + γ' * (r * (normalizedLogAbsNorm ((t₀ : 𝓞 F) : F))) * relVal T Y) + ε + 2 * ε := by
        grw [first, tight, Y_low, K_low]
    _ = _ := by ring
end DigitHeight.HeightScales
end
end

-- New.WittVanishing.FractionHeight.Jets
section
open NumberField Discrete CatZeroCone DigitHeight.DigitWeight Finset Function Matrix
  Subring FractionHeight FiltrationCone ModP SpectralMeasure
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace DigitHeight.HeightScales
variable {F ι γ : Type} [Field F] [NumberField F] {n j : ℕ} {S : HeightScales F n} [Fintype ι]
  [DecidableEq ι] [Fintype γ] [DecidableEq γ] {c : ℝ≥0}
variable {t : ι → 𝓞 F} {q : ι → ℕ} {Ψ : γ → MvPolynomial ι ℤ} {κ : γ → ℝ≥0}
  {T : S.DigitUniformTuple (LowExponent ι S.U j ⊕ γ)} {D : 𝓞 F} {z : γ → 𝓞 F}
def jetWeight : LowExponent ι S.U j ⊕ γ → DigitWeight n := Sum.elim (low n <| j - degree ·.1) 0
def flagWeight (κ : γ → ℝ≥0) (x : LowExponent ι S.U j ⊕ γ) : DigitWeight n :=
  x.elim (fun e => (degree e.1 : ℝ≥0)) κ • low n n
section
omit [DecidableEq ι] [Fintype γ] [DecidableEq γ]
theorem flagWeight_eq_add (κ) : (flagWeight : _ → LowExponent ι S.U j ⊕ γ → DigitWeight n) κ = rightWeight κ + (flagWeight : _ → LowExponent ι S.U j ⊕ γ → DigitWeight n) 0 :=
  funext (by simp [flagWeight, rightWeight])
theorem jetWeight_add_flagWeight_inl_le {k : ℕ} (e : LowExponent ι S.U j) (lt : degree e.1 < k) :
    ((jetWeight : LowExponent ι S.U j ⊕ γ → DigitWeight n) + (flagWeight : _ → LowExponent ι S.U j ⊕ γ → DigitWeight n) κ) (.inl e) ≤ (k : ℝ≥0) • low n n :=
  calc _ ≤ (1 + degree e.1 : ℝ≥0) • low n n :=
        (add_le_add_left (low_le_smul le_rfl) _).trans_eq (add_smul ..).symm
    _ ≤ _ := smul_mono (mod_cast by omega) le_rfl
theorem jetWeight_add_flagWeight_le (hj : j ≤ c) (hκ : ∀ β, κ β ≤ c) (x) :
    ((jetWeight : LowExponent ι S.U j ⊕ γ → DigitWeight n) + (flagWeight : _ → LowExponent ι S.U j ⊕ γ → DigitWeight n) κ) x ≤ c • low n n := by
  obtain e | β := x
  · exact (jetWeight_add_flagWeight_inl_le e e.2).trans (smul_mono hj le_rfl)
  · exact (zero_add _).trans_le (smul_mono (hκ β) le_rfl)
theorem jetWeight_add_flagWeight_mono (e e' : LowExponent ι S.U j) (le : degree e.1 ≤ degree e'.1) :
    ((jetWeight : LowExponent ι S.U j ⊕ γ → DigitWeight n) + (flagWeight : _ → LowExponent ι S.U j ⊕ γ → DigitWeight n) κ) (.inl e) ≤ ((jetWeight : LowExponent ι S.U j ⊕ γ → DigitWeight n) + (flagWeight : _ → LowExponent ι S.U j ⊕ γ → DigitWeight n) κ) (.inl e') := by
  obtain eq | lt := le.eq_or_lt
  · simp [jetWeight, flagWeight, eq]
  · exact (jetWeight_add_flagWeight_inl_le e lt).trans (le_add_of_nonneg_left zero_le)
end
omit [DecidableEq γ] in
theorem profileInner_jetWeight {b : BoxExponent ι S.U → _} {B : LowExponent ι S.U j ⊕ γ → _}
    (eq : ∀ e, B (.inl e) = b e.1) :
    profileInner (low n <| j - degree ·) b = profileInner ((jetWeight : LowExponent ι S.U j ⊕ γ → DigitWeight n) ·) B :=
  calc _ = ∑ e : LowExponent ι S.U j, logInner (low n (j - degree e.1)) (b e) :=
        (Fintype.sum_of_injective _ Subtype.val_injective _ _ (by simp +contextual [logInner])
          fun _ => rfl).symm
    _ = _ := by simp [profileInner, jetWeight, logInner, eq]
variable {B : LowExponent ι S.U j ⊕ γ → DigitWeight n}
abbrev DigitUniformTuple.addConstant (T : S.DigitUniformTuple (LowExponent ι S.U j ⊕ γ))
    (hD : D ≠ 0) (z : γ → 𝓞 F) :=
  T.mapLeft (fromCols (D • 1) (of fun e β => if e.1 = 0 then z β else 0)) (by simp [hD])
theorem DigitUniformTuple.addConstant_inl (hD : D ≠ 0) (o e) : T.addConstant hD z o (.inl e) =
    D * T o (.inl e) + if e.1 = 0 then ∑ β, z β * T o (.inr β) else 0 := by
  simp [mapLeft_inl, Matrix.one_apply]
theorem point_addConstant {hD : D ≠ 0} (zero : ∀ e, e.1 = 0 → B (.inl e) = 0) :
    (T.addConstant hD z).point B = T.point B := by
  apply T.point_mapLeft
  rintro e (e' | β) <;> simp +contextual [Matrix.one_apply, zero]
abbrev DigitUniformTuple.pointWithNoise (T : S.DigitUniformTuple (LowExponent ι S.U j ⊕ γ))
    (hD : D ≠ 0) (z : γ → 𝓞 F) : S.toFiltrationCone := (T.addConstant hD z).point ((jetWeight : LowExponent ι S.U j ⊕ γ → DigitWeight n) + (flagWeight : _ → LowExponent ι S.U j ⊕ γ → DigitWeight n) 0)
abbrev DigitUniformTuple.jetsAt (T : S.DigitUniformTuple (LowExponent ι S.U j ⊕ γ))
    (Ψ : γ → MvPolynomial ι ℤ) (pos : ∀ i, 0 < q i) (g : ι → 𝓞 F) :=
  T.mapLeft _ (det_jets_ne_zero q Ψ g pos)
variable (t q Ψ κ T D z) in
structure IsSmallSystem : Prop extends S.IsFarChain t q where
  order_le : j ≤ n
  card_variable_le : (Fintype.card ι : ℝ) ≤ S.L ^ 5
  card_le : Fintype.card γ ≤ S.W
  abs_le β e : |((Ψ β).coeff e : ℝ)| ≤ S.U
  degree_le β : (Ψ β).totalDegree ≤ κ β
  weight_le β : κ β ≤ S.U
  interpolates β : ((Ψ β).map (Int.castRingHom F)).Interpolates (fun i => t i / q i) j (z β / D)
  mem ω x : T ω x ∈ logHouseBall ⊥ S.U
namespace IsSmallSystem
variable (h : IsSmallSystem t q Ψ κ T D z)
include h
omit [DecidableEq γ] in
theorem pos (i) : 0 < q i := (h.far i).pos
section
omit [DecidableEq γ]
theorem card_le_two_mul : Fintype.card (LowExponent ι S.U j ⊕ γ) ≤ 2 * S.W := by
  have few := S.scales.boundedBy_of_nonneg_of_le h.card_variable_le
  have pow_le : (Fintype.card ι + 1) ^ n ≤ S.W :=
    mod_cast S.pow_le_W (y := Fintype.card ι + 1) S.scales.le_monomial
  grw [Fintype.card_sum, card_lowExponent_le, h.order_le, pow_le, h.card_le, two_mul]
theorem isModerate (le : B ≤ (jetWeight : LowExponent ι S.U j ⊕ γ → DigitWeight n) + (flagWeight : _ → LowExponent ι S.U j ⊕ γ → DigitWeight n) κ) : S.IsModerate B where
  card_le := by
    have scale : (2 * S.W : ℝ) ≤ S.U := S.scales.le_monomial
    exact h.card_le_two_mul.trans (mod_cast scale)
  le x := by
    have scale : (n : ℝ) ≤ S.U := S.scales.le_monomial
    have order_le : (j : ℝ≥0) ≤ S.U := mod_cast h.order_le.trans (mod_cast scale)
    exact (le x).trans (jetWeight_add_flagWeight_le order_le h.weight_le x)
theorem totalDegree_le (β) : (Ψ β).totalDegree ≤ S.U :=
  mod_cast (h.degree_le β).trans (h.weight_le β)
theorem log_prod_le (I : Finset ι) : Real.log (∏ i ∈ I, q i : ℕ) ≤ S.W ^ 4 * S.J := by
  have J_pos := S.J_pos
  calc _ ≤ S.L ^ 5 * (S.W ^ 3 * S.J) := by
        grw [Nat.cast_prod, Real.log_prod (by simp [(h.pos _).ne']), h.log_le, sum_const,
          nsmul_eq_mul, card_le_univ, h.card_variable_le]
    _ ≤ _ := S.scales.le_monomial
theorem hasNegligibleHeight (le : B ≤ (jetWeight : LowExponent ι S.U j ⊕ γ → DigitWeight n) + (flagWeight : _ → LowExponent ι S.U j ⊕ γ → DigitWeight n) κ) : HasNegligibleHeight (T.point B) :=
  hasNegligibleHeight_point (h.isModerate le) fun x o =>
    logHouseBall_mono _ S.scales.le_monomial (h.mem o x)
theorem jets_mulVec_mem_logHouseBall {N : ι → 𝓞 F} (hN : ∀ i, N i ∈ logHouseBall ⊥ S.U) (o)
    (e : BoxExponent ι S.U) : (jets 1 Ψ N *ᵥ T o) e ∈ logHouseBall ⊥ (S.U ^ 3) := by
  have U_le : (S.U : ℝ) ≤ Real.exp S.U := by linarith [Real.add_one_le_exp (S.U : ℝ)]
  have coeff : ∀ (x : LowExponent ι S.U j ⊕ γ) e, (generators Ψ x e : 𝓞 F) ∈ logHouseBall ⊥ S.U
    | .inl _, _ => intCast_mem_logHouseBall_of_le_exp <| le_trans
        (by simp [Pi.single_apply, apply_ite abs, ite_le_one]) (Real.one_le_exp (by positivity))
    | .inr β, _ => intCast_mem_logHouseBall_of_le_exp ((h.abs_le β _).trans U_le)
  have few : (Fintype.card (LowExponent ι S.U j ⊕ γ) : ℝ) ≤ Real.exp S.U := by
    grw [(h.isModerate le_rfl).card_le, U_le]
  let f (e) := ∑ x, generators Ψ x e * T o x
  have polynomial (e) : f e ∈ logHouseBall ⊥ (S.U + S.U + S.U) :=
    sum_mem_logHouseBall (fun x => mul_mem_logHouseBall _ (coeff x e) (h.mem o x)) few
  have expand : jets 1 Ψ N *ᵥ T o = taylorMatrix N *ᵥ f := by
    simp only [jets, jetDenominator_one, Nat.cast_one, one_mul, ← mulVec_mulVec]
    rfl
  have budget : (S.U + S.U + S.U + Fintype.card ι * S.U * (S.U + 2) : ℝ) ≤ S.U ^ 3 := by
    grw [h.card_variable_le]
    exact S.scales.le_monomial
  rw [expand]
  exact logHouseBall_mono _ budget (taylorMatrix_mulVec_mem_logHouseBall (by simp) hN polynomial e)
end
omit [DecidableEq γ] in
theorem smul_le_flagWeight {g : ι → 𝓞 F} (e : BoxExponent ι S.U) (x) (ne : jets q Ψ g e x ≠ 0) :
    (degree e : ℝ≥0) • low n n ≤ (flagWeight : _ → LowExponent ι S.U j ⊕ γ → DigitWeight n) κ x := by
  have le := Nat.cast_le (α := ℝ≥0).2 (degree_le_of_jets_ne_zero ne)
  obtain e' | β := x
  · exact smul_mono le le_rfl
  · exact smul_mono (le.trans (h.degree_le β)) le_rfl
theorem point_flagWeight (g) : ((DigitUniformTuple.jetsAt T Ψ (IsSmallSystem.pos h)) g).point ((flagWeight : _ → LowExponent ι S.U j ⊕ γ → DigitWeight n) κ) = (DigitUniformTuple.point T ((flagWeight : _ → LowExponent ι S.U j ⊕ γ → DigitWeight n) κ)) :=
  T.point_mapLeft fun e => h.smul_le_flagWeight e.1
theorem hasNegligibleHeight_jetsAt {g} (hg : ∀ i, ∃ N ∈ logHouseBall ⊥ S.U, g i = q i * N) :
    HasNegligibleHeight (((DigitUniformTuple.jetsAt T Ψ (IsSmallSystem.pos h)) g).point (jetWeight : LowExponent ι S.U j ⊕ γ → DigitWeight n)) := by
  choose N hN eq using hg
  let E' := T.jetsAt Ψ (q := 1) (fun _ => one_pos) N
  have small : ∀ x o, E' o x ∈ logHouseBall ⊥ (S.U ^ 3)
    | .inl e, o => h.jets_mulVec_mem_logHouseBall hN o e.1
    | .inr β, o => by simpa [E'] using logHouseBall_mono _ S.scales.le_monomial (h.mem o (.inr β))
  have multiple (e o) : (DigitUniformTuple.jetsAt T Ψ (IsSmallSystem.pos h)) g o (.inl e) = jetDenominator q e.1 * E' o (.inl e) := by
    have entry (x) : jets (n := j) q Ψ g e.1 x = jetDenominator q e.1 * jets 1 Ψ N e.1 x :=
      map_jets (.id _) eq
    simp [E', DigitUniformTuple.mapLeft_inl, entry, mul_sum, mul_assoc, -Fintype.sum_sum_type]
  have scaled : ((DigitUniformTuple.jetsAt T Ψ (IsSmallSystem.pos h)) g).point (jetWeight : LowExponent ι S.U j ⊕ γ → DigitWeight n) = E'.point (jetWeight : LowExponent ι S.U j ⊕ γ → DigitWeight n) := by
    apply DigitUniformTuple.point_congr
    rintro (e | β) ne
    · exact ⟨_, mod_cast (jetDenominator_pos q h.pos e.1).ne', multiple e⟩
    · exact absurd rfl ne
  rw [scaled]
  exact hasNegligibleHeight_point (h.isModerate (by simp)) small
theorem digitPoint_jets (g) :
    S.digitPoint (low n <| j - degree ·) ((jets q Ψ g).toLin' ∘ T) = ((DigitUniformTuple.jetsAt T Ψ (IsSmallSystem.pos h)) g).point (jetWeight : LowExponent ι S.U j ⊕ γ → DigitWeight n) := by
  rw [← S.digitPoint_comp
    (.subtype (degree · < j)) (T.dependsOnFinite.comp _) (by simp +contextual),
    ← ((DigitUniformTuple.jetsAt T Ψ (IsSmallSystem.pos h)) g).point_restrict_comp .inl (Sum.rec (by simp) fun _ _ => rfl)]
  rfl
theorem isInterpolable (g i) : IsInterpolable (t i) (q i) ((DigitUniformTuple.jetsAt T Ψ (IsSmallSystem.pos h)) <| update g i ·) (jetWeight : LowExponent ι S.U j ⊕ γ → DigitWeight n) ((flagWeight : _ → LowExponent ι S.U j ⊕ γ → DigitWeight n) κ) (DigitUniformTuple.point T ((flagWeight : _ → LowExponent ι S.U j ⊕ γ → DigitWeight n) κ)) := by
  let P := coordsAt S.U i
  let W := (jets q Ψ (update g i 0)).toLin' ∘ T
  let a (e : BoxExponent ι S.U) := low n (j - degree e)
  let b (e : BoxExponent ι S.U) := (degree e : ℝ≥0) • low n n
  have shift (s : 𝓞 F) : P.chart s ∘ W = (jets q Ψ (update g i s)).toLin' ∘ T := by
    funext o
    simp only [W, jets, Function.comp_apply, toLin'_apply, ← mulVec_mulVec]
    exact chart_taylorMatrix_mulVec g i s _
  let ξ (s : 𝓞 F) := ((DigitUniformTuple.jetsAt T Ψ (IsSmallSystem.pos h)) (update g i s)).point (jetWeight : LowExponent ι S.U j ⊕ γ → DigitWeight n)
  have member (s : 𝓞 F) : S.digitPoint (a ·) (P.chart s ∘ W) = ξ s := by
    rw [shift, h.digitPoint_jets]
  have interlaced : P.IsInterlacedWithSmallGaps (a ·) :=
    isInterlacedWithSmallGaps_low fun x => by grind [degree_coord]
  have saturated : P.IsDegreeBalancedBy (a ·) (b ·) :=
    isDegreeBalancedBy_of_eq_smul_low degree fun x => by rw [← Nat.cast_add, ← degree_coord]
  have flag : S.AbsorbsTranslation ((flagWeight : _ → LowExponent ι S.U j ⊕ γ → DigitWeight n) κ ·) T (S.reduce (DigitUniformTuple.point T ((flagWeight : _ → LowExponent ι S.U j ⊕ γ → DigitWeight n) κ))) :=
    (T.hasFullNorm_weight _).absorbsTranslation
  have graded : DependsOnHeavier (jets q Ψ (update g i 0)).toLin' (b ·) ((flagWeight : _ → LowExponent ι S.U j ⊕ γ → DigitWeight n) κ ·) := by
    simpa using! h.smul_le_flagWeight
  have absorbs : S.AbsorbsTranslation (b ·) W (S.reduce (DigitUniformTuple.point T ((flagWeight : _ → LowExponent ι S.U j ⊕ γ → DigitWeight n) κ))) := flag.comp _ graded
  have full (s : 𝓞 F) : S.HasFullNorm (a ·) (P.chart s ∘ W) := by
    refine (hasFullNorm_and_reduce_eq (isCompactlySupported a)
      ((T.dependsOnFinite.comp _).comp _) ?_).1
    rw [member, DigitUniformTuple.norm_point_sq]
    exact (profileInner_jetWeight fun _ => rfl).le
  have product : ⟪ξ (t i), (DigitUniformTuple.point T ((flagWeight : _ → LowExponent ι S.U j ⊕ γ → DigitWeight n) κ))⟫ = profileInner (a ·) (b ·) := by
    rw [← h.point_flagWeight (update g i (t i)), DigitUniformTuple.inner_point]
    exact (profileInner_jetWeight fun _ => rfl).symm
  have fibre : farFibre (t i) (q i) (markedPointWeights (q i) (DigitUniformTuple.point T ((flagWeight : _ → LowExponent ι S.U j ⊕ γ → DigitWeight n) κ)) ξ) = (ConeAdd.coneAdd (DigitUniformTuple.point T ((flagWeight : _ → LowExponent ι S.U j ⊕ γ → DigitWeight n) κ)) (((HeightScales.U S ^ 38) : ℝ≥0) • ξ (t i))) :=
    farFibre_eq_coneAdd (h.far i) member full interlaced saturated absorbs product.le
  exact
    { toHasNegligibleHeight := h.hasNegligibleHeight (by simp)
      far := h.far i
      log_le := (h.log_le i).trans S.scales.le_monomial
      point_eq _ := h.point_flagWeight _
      isModerate := h.isModerate (by simp)
      isModerate_flag := h.isModerate (by simp)
      farFibre_eq := fibre }
theorem htSubExcess_jetsAt_le (I : Finset ι) {g} (moved : ∀ i ∈ I, g i = t i)
    (small : ∀ i ∉ I, ∃ N ∈ logHouseBall ⊥ S.U, g i = q i * N)
    (le : c + #I * S.U ^ 11 ≤ S.U ^ 13) :
    htSubExcess c (∏ i ∈ I, q i) (DigitUniformTuple.point T ((flagWeight : _ → LowExponent ι S.U j ⊕ γ → DigitWeight n) κ)) (((DigitUniformTuple.jetsAt T Ψ (IsSmallSystem.pos h)) g).point ((jetWeight : LowExponent ι S.U j ⊕ γ → DigitWeight n) + (#I / (HeightScales.U S ^ 38) : ℝ≥0) • (flagWeight : _ → LowExponent ι S.U j ⊕ γ → DigitWeight n) κ)) ≤ (#I + 1) * S.θ := by
  induction I using h.toIsFarChain.induction generalizing g c with
  | empty =>
    simpa using htSubExcess_le_θ (h.hasNegligibleHeight_jetsAt (small · (notMem_empty _)))
      (le_self_add.trans le)
  | insert i I notMem a_dvd ih =>
    have budget : c + S.U ^ 11 + #I * S.U ^ 11 ≤ S.U ^ 13 := by
      simpa [notMem, add_mul, add_assoc, add_comm] using le
    let E' (s) := (DigitUniformTuple.jetsAt T Ψ (IsSmallSystem.pos h)) (update g i s)
    let a := ∏ l ∈ I, q l
    let B := (jetWeight : LowExponent ι S.U j ⊕ γ → DigitWeight n) + (#I / (HeightScales.U S ^ 38) : ℝ≥0) • (flagWeight : _ → LowExponent ι S.U j ⊕ γ → DigitWeight n) κ
    have near (s : 𝓞 F) (hs : s ∈ logHouseBall ⊥ S.U) :
        htSubExcess (c + S.U ^ 11) a (DigitUniformTuple.point T ((flagWeight : _ → LowExponent ι S.U j ⊕ γ → DigitWeight n) κ)) ((E' (q i * s)).point B) ≤ (#I + 1) * S.θ := by
      have small' : ∀ l ∉ I, ∃ N ∈ logHouseBall ⊥ (S.U : ℝ),
          update g i (q i * s) l = q l * (N : 𝓞 F) := by grind
      exact ih (moved := by grind) small' budget
    have share_le : (#I / (HeightScales.U S ^ 38) : ℝ) ≤ 1 := by
      grw [card_le_univ, h.card_variable_le]
      exact S.scales.le_monomial
    have family : IsInterpolable (t i) (q i) E' B ((flagWeight : _ → LowExponent ι S.U j ⊕ γ → DigitWeight n) κ) (DigitUniformTuple.point T ((flagWeight : _ → LowExponent ι S.U j ⊕ γ → DigitWeight n) κ)) :=
      (h.isInterpolable g i).add_smul <| h.isModerate fun x => add_le_add_right ((smul_mono share_le le_rfl).trans_eq (one_smul ..)) _
    let x := (E' (t i)).point (B + ((HeightScales.U S ^ 38) : ℝ≥0)⁻¹ • (flagWeight : _ → LowExponent ι S.U j ⊕ γ → DigitWeight n) κ)
    have step : htSubExcess c (a * q i) (DigitUniformTuple.point T ((flagWeight : _ → LowExponent ι S.U j ⊕ γ → DigitWeight n) κ)) x +
        (S.divisorPairing (t i + q i)).defect x ((E' (-q i)).point B) ≤ (#I + 1) * S.θ + S.θ :=
      family.htSubExcess_add_defect_le a_dvd ((h.log_prod_le I).trans S.scales.le_monomial)
        (le_self_add.trans budget) near
    have weights : (jetWeight : LowExponent ι S.U j ⊕ γ → DigitWeight n) + (#(insert i I) / (HeightScales.U S ^ 38) : ℝ≥0) • (flagWeight : _ → LowExponent ι S.U j ⊕ γ → DigitWeight n) κ = B + ((HeightScales.U S ^ 38) : ℝ≥0)⁻¹ • (flagWeight : _ → LowExponent ι S.U j ⊕ γ → DigitWeight n) κ := by
      simp [B, notMem, add_div, add_smul, add_assoc]
    calc _ = htSubExcess c (a * q i) (DigitUniformTuple.point T ((flagWeight : _ → LowExponent ι S.U j ⊕ γ → DigitWeight n) κ)) x := by
          simp only [x, E', a, prod_insert notMem, mul_comm (q i), weights,
            ← moved i (mem_insert_self ..), update_eq_self]
      _ ≤ (#I + 1) * S.θ + S.θ :=
          (le_add_of_nonneg_right (BusemannPairing.defect_nonneg ..)).trans step
      _ = _ := by simp [notMem, add_mul]
theorem point_jetsAt_eq {g} {d : 𝓞 F} {y : γ → 𝓞 F} (hd : d ≠ 0)
    (values : ∀ β, ((Ψ β).map (Int.castRingHom F)).Interpolates (fun i => g i / q i) j (y β / d))
    (mono : ∀ e e', degree e.1 ≤ degree e'.1 → B (.inl e) ≤ B (.inl e')) :
    ((DigitUniformTuple.jetsAt T Ψ (IsSmallSystem.pos h)) g).point B = (T.addConstant hd y).point B := by
  set T' := T.addConstant hd y
  let expanded := T'.jetsAt 0 h.pos g
  have multiple (e o) : expanded o (.inl e) = d * (DigitUniformTuple.jetsAt T Ψ (IsSmallSystem.pos h)) g o (.inl e) := by
    let c := jets (n := j) q Ψ g e.1
    let u : LowExponent ι S.U j := ⟨0, by simpa using e.2.pos⟩
    have constant (x : LowExponent ι S.U j) : x.1 = 0 ↔ x = u := (Subtype.ext_iff (a2 := u)).symm
    have value (β) : d * c (.inr β) = c (.inl u) * y β :=
      mul_jets_inr_of_interpolates (values β) h.pos hd (h.totalDegree_le β) e.2 rfl
    calc expanded o (.inl e)
      _ = ∑ x, c (.inl x) * T' o (.inl x) := by
          simp [expanded, DigitUniformTuple.mapLeft_inl, c, jets_inl, jets_zero_inr]
      _ = d * ∑ x, c (.inl x) * T o (.inl x) + c (.inl u) * ∑ β, y β * T o (.inr β) := by
          simp [T', T.addConstant_inl, mul_add, sum_add_distrib, mul_sum _ _ d, mul_left_comm d,
            constant]
      _ = d * ∑ x, c x * T o x := by simp [mul_add, mul_sum, ← mul_assoc, value]
  have scaled : expanded.point B = ((DigitUniformTuple.jetsAt T Ψ (IsSmallSystem.pos h)) g).point B := by
    apply DigitUniformTuple.point_congr
    rintro (e | β) -
    · exact ⟨d, hd, multiple e⟩
    · exact ⟨1, by simp [expanded, T']⟩
  have kept : expanded.point B = T'.point B := by
    apply T'.point_mapLeft
    rintro e (e' | β) ne
    · exact mono e e' (degree_le_of_jets_ne_zero ne)
    · simp [jets_zero_inr] at ne
  rw [← scaled, kept]
theorem htSubExcess_pointWithNoise_le (hD : D ≠ 0) :
    htSubExcess 3 (∏ i, q i) (DigitUniformTuple.point T ((flagWeight : _ → LowExponent ι S.U j ⊕ γ → DigitWeight n) κ)) (T.pointWithNoise hD z) ≤ S.J / S.U ^ 2 := by
  let s := ((DigitUniformTuple.jetsAt T Ψ (IsSmallSystem.pos h)) t).point ((jetWeight : LowExponent ι S.U j ⊕ γ → DigitWeight n) + (flagWeight : _ → LowExponent ι S.U j ⊕ γ → DigitWeight n) 0)
  have s_eq : s = T.pointWithNoise hD z :=
    h.point_jetsAt_eq hD h.interpolates jetWeight_add_flagWeight_mono
  have ω_eq : (DigitUniformTuple.point T ((flagWeight : _ → LowExponent ι S.U j ⊕ γ → DigitWeight n) κ)) = ((DigitUniformTuple.jetsAt T Ψ (IsSmallSystem.pos h)) t).point ((flagWeight : _ → LowExponent ι S.U j ⊕ γ → DigitWeight n) κ) := (h.point_flagWeight t).symm
  let r : ℝ≥0 := Fintype.card ι / (HeightScales.U S ^ 38)
  let x := ((DigitUniformTuple.jetsAt T Ψ (IsSmallSystem.pos h)) t).point ((jetWeight : LowExponent ι S.U j ⊕ γ → DigitWeight n) + r • (flagWeight : _ → LowExponent ι S.U j ⊕ γ → DigitWeight n) κ)
  let y := ((DigitUniformTuple.jetsAt T Ψ (IsSmallSystem.pos h)) t).point ((flagWeight : _ → LowExponent ι S.U j ⊕ γ → DigitWeight n) 0)
  have few := S.scales.boundedBy_of_nonneg_of_le h.card_variable_le
  have x_le : htSubExcess 5 (∏ i, q i) (DigitUniformTuple.point T ((flagWeight : _ → LowExponent ι S.U j ⊕ γ → DigitWeight n) κ)) x ≤ (Fintype.card ι + 1) * S.θ := by
    simpa using h.htSubExcess_jetsAt_le univ (fun _ _ => rfl) (by simp)
      (S.scales.le_monomial (x := 5 + Fintype.card ι * S.U ^ 11) (y := S.U ^ 13))
  have y_eq := calc y
    _ = (T.addConstant hD z).point ((flagWeight : _ → LowExponent ι S.U j ⊕ γ → DigitWeight n) 0) :=
        h.point_jetsAt_eq hD h.interpolates fun _ _ le => smul_mono (Nat.cast_le.2 le) le_rfl
    _ = T.point ((flagWeight : _ → LowExponent ι S.U j ⊕ γ → DigitWeight n) 0) := point_addConstant (by simp +contextual [flagWeight])
  have y_low : HasNegligibleHeight y :=
    y_eq ▸ h.hasNegligibleHeight (by simp [flagWeight_eq_add κ, ← add_assoc])
  have y_le : htSubExcess 5 (∏ i, q i) (DigitUniformTuple.point T ((flagWeight : _ → LowExponent ι S.U j ⊕ γ → DigitWeight n) κ)) y ≤ S.θ :=
    htSubExcess_le_θ y_low (S.scales.le_monomial (x := 5) (y := S.U ^ 13))
  have sum : (ConeAdd.coneAdd x y) = (ConeAdd.coneAdd s (r • (DigitUniformTuple.point T ((flagWeight : _ → LowExponent ι S.U j ⊕ γ → DigitWeight n) κ)))) := by
    simp only [x, y, s, ω_eq, ← DigitUniformTuple.point_smul, ← DigitUniformTuple.point_add, add_right_comm]
  have product : ⟪s, (DigitUniformTuple.point T ((flagWeight : _ → LowExponent ι S.U j ⊕ γ → DigitWeight n) κ))⟫ ≤ ⟪x, (DigitUniformTuple.point T ((flagWeight : _ → LowExponent ι S.U j ⊕ γ → DigitWeight n) κ))⟫ + ⟪y, (DigitUniformTuple.point T ((flagWeight : _ → LowExponent ι S.U j ⊕ γ → DigitWeight n) κ))⟫ := by
    simp only [s, x, y, ω_eq, ((DigitUniformTuple.jetsAt T Ψ (IsSmallSystem.pos h)) t).inner_point]
    rw [← profileInner_add_left (isCompactlySupported fun x => _ + _)]
    exact profileInner_mono (isCompactlySupported fun x => _ + _) (by simp [Pi.le_def]) le_rfl
  have ω_le : ‖(DigitUniformTuple.point T ((flagWeight : _ → LowExponent ι S.U j ⊕ γ → DigitWeight n) κ))‖ ≤ S.U ^ 2 := T.norm_point_le (h.isModerate (by simp))
  have near : dist s ((ConeAdd.coneAdd x y)) ≤ Fintype.card ι / (HeightScales.U S ^ 38) * S.U ^ 2 := by
    grw [sum, dist_self_coneAdd, CatZeroCone.norm_smul, ω_le]
    simp [r]
  have weight_le : Real.log (∏ i, q i : ℕ) * ‖(DigitUniformTuple.point T ((flagWeight : _ → LowExponent ι S.U j ⊕ γ → DigitWeight n) κ))‖ ≤ S.Λ := by
    grw [ω_le, h.log_prod_le]
    exact S.scales.le_monomial
  rw [← s_eq]
  calc _ ≤ htSubExcess 5 _ (DigitUniformTuple.point T ((flagWeight : _ → LowExponent ι S.U j ⊕ γ → DigitWeight n) κ)) x + htSubExcess 5 _ (DigitUniformTuple.point T ((flagWeight : _ → LowExponent ι S.U j ⊕ γ → DigitWeight n) κ)) y + 4 * S.Λ * dist s ((ConeAdd.coneAdd x y)) :=
        htSubExcess_le_add weight_le product
    _ ≤ (Fintype.card ι + 1) * S.θ + S.θ + 4 * S.Λ * (Fintype.card ι / (HeightScales.U S ^ 38) * S.U ^ 2) := by
        grw [x_le, y_le, near]
    _ ≤ S.J / S.U ^ 2 := S.scales.le_monomial
end IsSmallSystem
end DigitHeight.HeightScales
end
end

-- Lib.Optimal.Projective.Locus
section
open MvPolynomial Set
namespace QuasiProjectiveModel
variable {A : Type} {P : QuasiProjectiveModel A} {V W Z : Set A} {p q p' : A} {δ d : ℕ}
  {K : Subfield ℂ} {x y : P.κ → ℂ}
namespace IsGenericPoint
variable (generic : P.IsGenericPoint K W p x)
include generic
theorem exists_isConjugate (other : P.IsGenericPoint K W q y) :
    ∃ τ : Gal(ℂ/K), P.IsConjugate τ p q := by
  obtain ⟨τ, rfl⟩ := (generic.specializes y ⟨q, other.mem, other.above⟩).exists_algEquiv_comp_eq
    (other.specializes x ⟨p, generic.mem, generic.above⟩)
  exact ⟨τ, generic.mem_carrier, other.mem_carrier, (generic.above.map τ).trans other.above.symm⟩
theorem exists_algebraicIndependent :
    ∃ j : Fin (P.dim W + 1) → P.κ, AlgebraicIndependent K (x ∘ j) := by
  by_contra! dependent
  refine (generic.isSubvariety.coords_dependent_iff_dim_lt.1 fun j => ?_).false
  obtain ⟨R, root, ne⟩ : ∃ R : MvPolynomial _ K, aeval (x ∘ j) R = 0 ∧ R ≠ 0 := by
    simpa [algebraicIndependent_iff] using dependent j
  refine ⟨_, (map_ne_zero_iff _ (map_injective _ (algebraMap K ℂ).injective)).2 ne,
    fun y hy => ?_⟩
  simpa [aeval_rename] using! generic.specializes y hy (rename j R) (by rwa [aeval_rename])
theorem dim_lt_pointDim : P.dim W < pointDim K x :=
  have ⟨_, free⟩ := generic.exists_algebraicIndependent
  (Fintype.card_fin _).ge.trans free.card_le_pointDim
end IsGenericPoint
variable {τ : ℂ ≃+* ℂ}
variable (P τ) in
def conjugate (W : Set A) : Set A := {q | ∃ p ∈ W, P.IsConjugate τ p q}
theorem IsConjugate.symm (h : P.IsConjugate τ p p') : P.IsConjugate τ.symm p' p :=
  ⟨h.right_mem, h.left_mem,
    by simpa [Function.comp_def] using (h.comp_coords.map τ.symm).symm⟩
theorem IsConjugate.trans {p'' : A} {τ' : ℂ ≃+* ℂ} (h : P.IsConjugate τ p p')
    (h' : P.IsConjugate τ' p' p'') : P.IsConjugate (τ.trans τ') p p'' :=
  ⟨h.left_mem, h'.right_mem, (h.comp_coords.map τ').trans h'.comp_coords⟩
theorem IsConjugate.proportional_comp (h : P.IsConjugate τ p q) (hx : Proportional (P.coords p) x) :
    Proportional (P.coords q) (τ ∘ x) :=
  h.comp_coords.symm.trans (hx.map τ)
theorem IsConjugate.mapEquiv_mem_ideal_iff (h : P.IsConjugate τ p q) (F : MvPolynomial P.κ ℂ) :
    mapEquiv P.κ τ F ∈ P.ideal {q} ↔ F ∈ P.ideal {p} := by
  have line (x) : Proportional (P.coords q) (τ ∘ x) ↔ Proportional (P.coords p) x :=
    ⟨fun above => by simpa [Function.comp_def] using h.symm.proportional_comp above,
      h.proportional_comp⟩
  rw [ideal, mem_vanishingIdeal_iff, τ.surjective.comp_left.forall]
  simp [ideal, coneOver, line, eval_comp_map_eq_zero_iff, -eval_map]
theorem IsConjugate.proportional (h : P.IsConjugate τ p q) (h' : P.IsConjugate τ p p') :
    Proportional (P.coords q) (P.coords p') :=
  h.comp_coords.symm.trans h'.comp_coords
theorem IsCutOut.mem_of_isConjugate (hV : P.IsCutOut K δ V) {τ : Gal(ℂ/K)}
    (h : P.IsConjugate τ p q) (hp : p ∈ V) : q ∈ V := by
  have above : Proportional (P.coords q) (τ ∘ P.coords p) := h.comp_coords.symm
  refine hV.mem_of_forall_eval_eq_zero h.right_mem above fun F ⟨vanishes, _, coeffs⟩ => ?_
  exact specializesOver_iff_coeffs_subset.1 (.algHom_comp _ τ.toAlgHom) F coeffs
    (eval_eq_zero_of_mem_ideal vanishes hp)
theorem IsSubvariety.conjugate (hW : P.IsSubvariety W)
    (forth : ∀ p ∈ P.carrier, ∃ q, P.IsConjugate τ p q)
    (back : ∀ q ∈ P.carrier, ∃ p, P.IsConjugate τ.symm q p) :
    P.IsSubvariety (P.conjugate τ W) ∧ P.dim (P.conjugate τ W) = P.dim W := by
  replace back (q) (hq : q ∈ P.carrier) : ∃ p, P.IsConjugate τ p q :=
    (back q hq).imp fun _ => .symm
  set W' := P.conjugate τ W
  obtain ⟨closed, prime⟩ := isSubvariety_iff.1 hW
  let T {ι} := mapEquiv ι τ
  have equations (p q) (h : P.IsConjugate τ p q) (F) : T F ∈ P.ideal {q} ↔ F ∈ P.ideal {p} :=
    h.mapEquiv_mem_ideal_iff F
  have ideal_eq : (P.ideal W').comap T = P.ideal W := by
    ext F
    rw [Ideal.mem_comap, mem_ideal_iff, mem_ideal_iff]
    grind [closed.subset, QuasiProjectiveModel.conjugate]
  have closed' : P.IsClosed W' := by
    obtain ⟨𝒢, rfl⟩ := closed
    refine ⟨T '' 𝒢, ext fun q => ?_⟩
    simp only [W', QuasiProjectiveModel.conjugate, zeroSet, mem_ofPred, forall_mem_image]
    grind [IsConjugate]
  have hW' : P.IsSubvariety W' := by
    rw [isSubvariety_iff, ← Ideal.map_comap_of_surjective T T.surjective (P.ideal W'), ideal_eq]
    exact ⟨closed', inferInstance⟩
  have related {ι} (j : ι → P.κ) : (∃ F ≠ 0, rename j F ∈ P.ideal W') ↔
      ∃ F ≠ 0, rename j F ∈ P.ideal W := by
    refine T.surjective.exists.trans (exists_congr fun F => ?_)
    rw [T.map_ne_zero_iff, ← ideal_eq, Ideal.mem_comap, mapEquiv_apply, mapEquiv_apply, map_rename]
  have lt_iff (m) : P.dim W' < m ↔ P.dim W < m := by
    simp only [← hW.coords_dependent_iff_dim_lt, ← hW'.coords_dependent_iff_dim_lt, related]
  exact ⟨hW', eq_of_forall_gt_iff lt_iff⟩
open IntermediateField Module
variable {k : Type} [Field k] [Algebra k ℂ]
theorem PointDegreeLE.mono (h : P.PointDegreeLE k d p) {d' : ℕ} (le : d ≤ d') :
    P.PointDegreeLE k d' p :=
  h.imp fun _ ⟨finite, degree, mem⟩ => ⟨finite, degree.trans le, mem⟩
theorem pointDegreeLE_finrank_adjoin (above : Proportional (P.coords p) x)
    (algebraic : ∀ i, IsIntegral k (x i)) : P.PointDegreeLE k (finrank k (adjoin k (range x))) p :=
  ⟨_, finiteDimensional_adjoin (forall_mem_range.2 algebraic), le_rfl, above.hasRatiosIn_adjoin⟩
theorem PointDegreeLE.restrictScalars {K : IntermediateField k ℂ} [FiniteDimensional k K] {D : ℕ}
    (hK : finrank k K ≤ D) (h : P.PointDegreeLE K d p) : P.PointDegreeLE k (D * d) p := by
  obtain ⟨L, _, hL : finrank K L ≤ d, mem⟩ := h
  exact ⟨L.restrictScalars k, .trans k K L,
    (finrank_mul_finrank k K L).ge.trans (mul_le_mul' hK hL), mem⟩
theorem IsConjugate.pointDegreeLE {τ : Gal(ℂ/k)} (h : P.IsConjugate τ p p')
    (degree : P.PointDegreeLE k d p) : P.PointDegreeLE k d p' := by
  obtain ⟨L, _, le, mem⟩ := degree
  let e := (L.equivMap τ.toAlgHom).toLinearEquiv
  exact ⟨_, e.finiteDimensional, e.finrank_eq.ge.trans le,
    fun i j => ⟨_, mem i j, (map_div₀ τ ..).trans (h.comp_coords.div_eq i j).symm⟩⟩
open NumberField
variable (P) in
noncomputable def height (p : A) : ℝ := absLogHeight (P.coords p)
theorem height_nonneg : 0 ≤ P.height p := absLogHeight_nonneg _
theorem IsConjugate.height_eq (h : P.IsConjugate τ p p') : P.height p' = P.height p :=
  h.comp_coords.symm.absLogHeight_eq_of_comp
end QuasiProjectiveModel
end
