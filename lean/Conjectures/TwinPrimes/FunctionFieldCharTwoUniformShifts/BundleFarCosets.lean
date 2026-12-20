import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleFarHelpers
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleSignBFibreW

/- FarCosets -/
section
/-
Adapted from Zach Conn, char2-chowla-twin-primes, db019c0,
lean/New/TwinPrimes/Assembly.lean. Copyright (c) 2026 Zach Conn, Apache-2.0.
For the source notices see SignBStatements.lean. License in the repository LICENSE.
Split into modules, updated for the pinned compiler and library, and adapted
to estimates uniform in the nonzero polynomial shift.
-/

namespace ChowlaAndTwinPrimeOverFqT

open Polynomial UniqueFactorizationMonoid
open scoped Classical Polynomial

section FourPowerAndCosets

variable {F : Type*} [Field F]

set_option maxHeartbeats 4000000 in
lemma coeff_comp_X_pow_four' (p : F[X]) (k : ℕ) :
    (p.comp (Polynomial.X ^ 4)).coeff k = if 4 ∣ k then p.coeff (k / 4) else 0 := by
  have hcomp : p.comp (Polynomial.X ^ 4) = (p.comp (Polynomial.X ^ 2)).comp (Polynomial.X ^ 2) := by
    rw [Polynomial.comp_assoc]; congr 1; rw [Polynomial.pow_comp, Polynomial.X_comp]; ring
  rw [hcomp, coeff_comp_X_sq]
  by_cases h4 : 4 ∣ k
  · rcases h4 with ⟨j, rfl⟩
    have he1 : Even (4 * j) := ⟨2 * j, by omega⟩
    have he2 : Even (4 * j / 2) := ⟨j, by omega⟩
    have hdiv1 : 4 * j / 2 / 2 = j := by omega
    have hdiv4 : 4 * j / 4 = j := by omega
    have hdvd : 4 ∣ 4 * j := ⟨j, rfl⟩
    simp [he1, he2, coeff_comp_X_sq, hdiv1, hdiv4, hdvd]
  · simp only [h4, ↓reduceIte]
    split_ifs with he
    · rw [coeff_comp_X_sq]
      have hne2 : ¬ Even (k / 2) := by
        rintro ⟨m, hm⟩; rcases he with ⟨j, rfl⟩; exact h4 ⟨m, by omega⟩
      simp [hne2]
    · rfl

set_option maxHeartbeats 4000000 in
lemma coeff_X_sq_mul_comp_X_pow_four' (p : F[X]) (k : ℕ) :
    (Polynomial.X ^ 2 * p.comp (Polynomial.X ^ 4)).coeff k =
      if 2 ≤ k ∧ 4 ∣ (k - 2) then p.coeff ((k - 2) / 4) else 0 := by
  rw [Polynomial.coeff_X_pow_mul']
  by_cases h2 : 2 ≤ k
  · simp only [h2, ↓reduceIte, true_and, coeff_comp_X_pow_four']
  · simp only [h2, ↓reduceIte, false_and]

set_option maxHeartbeats 4000000 in
lemma coeff_X_mul_comp_X_sq' (B : F[X]) (k : ℕ) :
    (Polynomial.X * B.comp (Polynomial.X ^ 2)).coeff k =
      if Odd k then B.coeff ((k - 1) / 2) else 0 := by
  rcases k with _ | k
  · simp
  · rw [Polynomial.coeff_X_mul, coeff_comp_X_sq]
    have hodd : Odd (k + 1) ↔ Even k := ⟨fun ⟨m, hm⟩ ↦ ⟨m, by omega⟩, fun ⟨m, hm⟩ ↦ ⟨m, by omega⟩⟩
    simp only [hodd, Nat.add_sub_cancel]

set_option maxHeartbeats 4000000 in
lemma hasseDeriv_two_X_sq_mul_comp_X_pow_four' [CharP F 2] (a₁ : F[X]) :
    Polynomial.hasseDeriv 2 (Polynomial.X ^ 2 * a₁.comp (Polynomial.X ^ 4)) =
      a₁.comp (Polynomial.X ^ 4) := by
  rw [hasseDeriv_mul_two]
  have h1 : Polynomial.hasseDeriv 1 (Polynomial.X ^ 2 : F[X]) = 0 := by
    rw [Polynomial.hasseDeriv_one, Polynomial.derivative_X_pow]; simp [CharTwo.two_eq_zero]
  have h2 : Polynomial.hasseDeriv 2 (Polynomial.X ^ 2 : F[X]) = 1 := by
    ext m; rw [Polynomial.hasseDeriv_coeff, Polynomial.coeff_X_pow, Polynomial.coeff_one]
    rcases m with _ | m <;> simp
  have hp2 : Polynomial.hasseDeriv 2 (a₁.comp (Polynomial.X ^ 4)) = 0 := by
    apply hasseDeriv_eq_zero_of_four_dvd_support _ (Or.inr (Or.inl rfl))
    intro m hm; rw [coeff_comp_X_pow_four']; simp [hm]
  rw [h1, h2, hp2]; simp

set_option maxHeartbeats 4000000 in
/-- Canonical representative of a four-power fibre in `monicOfDegree F n`. -/
noncomputable def fibreRep' (n : ℕ) (B a₁ : F[X]) : F[X] :=
  (if Even n then Polynomial.X ^ n else 0) + Polynomial.X ^ 2 * a₁.comp (Polynomial.X ^ 4) +
    Polynomial.X * B.comp (Polynomial.X ^ 2)

set_option maxHeartbeats 4000000 in
/-- Domain of `B = oddPart f` for `f ∈ monicOfDegree F n`. -/
def Bset' (F : Type*) [Field F] (n : ℕ) : Set F[X] :=
  if Even n then {B : F[X] | B.degree < ((n / 2 : ℕ) : WithBot ℕ)}
  else monicOfDegree F ((n - 1) / 2)

set_option maxHeartbeats 4000000 in
/-- Domain of `a₁` for `f ∈ monicOfDegree F n`. -/
def A1set' (F : Type*) [Field F] (n : ℕ) : Set F[X] :=
  {a₁ : F[X] | a₁.degree < (((n + 1) / 4 : ℕ) : WithBot ℕ)}

set_option maxHeartbeats 4000000 in
/-- Domain of `w` for `f ∈ monicOfDegree F n`. -/
def Wset' (F : Type*) [Field F] (n : ℕ) : Set F[X] :=
  {w : F[X] | w.degree < (((n + 3) / 4 : ℕ) : WithBot ℕ)}

set_option maxHeartbeats 4000000 in
lemma Bset'_finite [Finite F] (n : ℕ) : (Bset' F n).Finite := by
  unfold Bset'; split_ifs
  · exact finite_degree_lt (n / 2)
  · exact monicOfDegree_finite ((n - 1) / 2)

set_option maxHeartbeats 4000000 in
lemma A1set'_finite [Finite F] (n : ℕ) : (A1set' F n).Finite :=
  finite_degree_lt ((n + 1) / 4)

set_option maxHeartbeats 4000000 in
lemma Wset'_finite [Finite F] (n : ℕ) : (Wset' F n).Finite :=
  finite_degree_lt ((n + 3) / 4)

set_option maxHeartbeats 4000000 in
lemma ncard_Bset' (n : ℕ) :
    Set.ncard (Bset' F n) = Nat.card F ^ (if Even n then n / 2 else (n - 1) / 2) := by
  unfold Bset'; split_ifs
  · exact ncard_degree_lt (n / 2)
  · exact ncard_monicOfDegree ((n - 1) / 2)

set_option maxHeartbeats 4000000 in
lemma ncard_A1set' (n : ℕ) : Set.ncard (A1set' F n) = Nat.card F ^ ((n + 1) / 4) :=
  ncard_degree_lt ((n + 1) / 4)

set_option maxHeartbeats 4000000 in
lemma ncard_Wset' (n : ℕ) : Set.ncard (Wset' F n) = Nat.card F ^ ((n + 3) / 4) :=
  ncard_degree_lt ((n + 3) / 4)

set_option maxHeartbeats 4000000 in
lemma ncard_Bset'_mul_A1set'_mul_Wset' {n : ℕ} (hn : 1 ≤ n) :
    Set.ncard (Bset' F n) * Set.ncard (A1set' F n) * Set.ncard (Wset' F n) = Nat.card F ^ n := by
  rw [ncard_Bset', ncard_A1set', ncard_Wset', ← pow_add, ← pow_add]; congr 1
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have he : Even (2 * m) := ⟨m, by omega⟩; simp only [he, ↓reduceIte]; omega
  · have ho : ¬ Even (2 * m + 1) := by rintro ⟨k, hk⟩; omega
    simp only [ho, ↓reduceIte]; omega

set_option maxHeartbeats 4000000 in
lemma oddPart_fibreRep' (n : ℕ) (B a₁ : F[X]) : oddPart (fibreRep' n B a₁) = B := by
  ext j
  rw [coeff_oddPart, fibreRep', Polynomial.coeff_add, Polynomial.coeff_add,
    coeff_X_sq_mul_comp_X_pow_four', coeff_X_mul_comp_X_sq']
  have hodd : Odd (2 * j + 1) := ⟨j, rfl⟩
  have hnot4 : ¬ (2 ≤ 2 * j + 1 ∧ 4 ∣ (2 * j + 1 - 2)) := by rintro ⟨_, ⟨m, hm⟩⟩; omega
  have hXn : (if Even n then (Polynomial.X ^ n : F[X]) else 0).coeff (2 * j + 1) = 0 := by
    split_ifs with he
    · rw [Polynomial.coeff_X_pow]; rcases he with ⟨m, hm⟩; simp [show 2 * j + 1 ≠ n by omega]
    · simp
  have hdiv : (2 * j + 1 - 1) / 2 = j := by omega
  rw [hXn, ite_eq_right hnot4, ite_eq_left hodd, hdiv, zero_add, zero_add]

set_option maxHeartbeats 4000000 in
lemma fibreRep'_eq_zero_add (n : ℕ) (B a₁ : F[X]) :
    fibreRep' n B a₁ = fibreRep' n B 0 + Polynomial.X ^ 2 * a₁.comp (Polynomial.X ^ 4) := by
  simp only [fibreRep', Polynomial.zero_comp, mul_zero, add_zero]; ring

set_option maxHeartbeats 4000000 in
lemma hasseDeriv_two_fibreRep' [CharP F 2] (n : ℕ) (B a₁ : F[X]) :
    Polynomial.hasseDeriv 2 (fibreRep' n B a₁) =
      Polynomial.hasseDeriv 2 (fibreRep' n B 0) + a₁.comp (Polynomial.X ^ 4) := by
  rw [fibreRep'_eq_zero_add, map_add, hasseDeriv_two_X_sq_mul_comp_X_pow_four']

set_option maxHeartbeats 4000000 in
lemma hasseDeriv_three_fibreRep' [CharP F 2] (n : ℕ) (B a₁ : F[X]) :
    Polynomial.hasseDeriv 3 (fibreRep' n B a₁) = (Polynomial.derivative B).comp (Polynomial.X ^ 2) := by
  rw [hasseDeriv_three_eq_derivative_oddPart_comp_sq, oddPart_fibreRep']

set_option maxHeartbeats 4000000 in
lemma fibreRep'_add_fourPowComp_mem_monicOfDegree [CharP F 2] {n : ℕ} (hn : 1 ≤ n)
    {B a₁ w : F[X]} (hB : B ∈ Bset' F n) (ha₁ : a₁ ∈ A1set' F n) (hw : w ∈ Wset' F n) :
    fibreRep' n B a₁ + fourPowComp w ∈ monicOfDegree F n := by
  have ha₁_zero : ∀ j, (n + 1) / 4 ≤ j → a₁.coeff j = 0 := fun j hj ↦
    Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le ha₁ (Nat.cast_le.mpr hj))
  have hw_zero : ∀ j, (n + 3) / 4 ≤ j → w.coeff j = 0 := fun j hj ↦
    Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hw (Nat.cast_le.mpr hj))
  set f : F[X] := fibreRep' n B a₁ + fourPowComp w
  have hf_coeff : ∀ k, f.coeff k =
      (if Even n then (Polynomial.X ^ n : F[X]) else 0).coeff k +
        (if 2 ≤ k ∧ 4 ∣ (k - 2) then a₁.coeff ((k - 2) / 4) else 0) +
        (if Odd k then B.coeff ((k - 1) / 2) else 0) +
        (if 4 ∣ k then (w.coeff (k / 4)) ^ 2 else 0) := fun k ↦ by
    simp only [f, fibreRep', Polynomial.coeff_add, coeff_X_sq_mul_comp_X_pow_four',
      coeff_X_mul_comp_X_sq', coeff_fourPowComp]
  have hf_n : f.coeff n = 1 := by
    rw [hf_coeff n]
    by_cases he : Even n
    · have hnotOdd : ¬ Odd n := Nat.not_odd_iff_even.mpr he
      have h1 : (if Even n then (Polynomial.X ^ n : F[X]) else 0).coeff n = 1 := by simp [he]
      have h2 : (if 2 ≤ n ∧ 4 ∣ (n - 2) then a₁.coeff ((n - 2) / 4) else 0) = 0 := by
        split_ifs with h
        · exact ha₁_zero _ (by omega)
        · rfl
      have h4 : (if 4 ∣ n then (w.coeff (n / 4)) ^ 2 else 0) = 0 := by
        split_ifs with h
        · rw [hw_zero _ (by omega)]; simp
        · rfl
      simp [h1, h2, hnotOdd, h4]
    · have ho : Odd n := Nat.not_even_iff_odd.mp he
      have hB_mon : B ∈ monicOfDegree F ((n - 1) / 2) := by simpa [Bset', he] using hB
      have h1 : (if Even n then (Polynomial.X ^ n : F[X]) else 0).coeff n = 0 := by simp [he]
      have h2 : ¬ (2 ≤ n ∧ 4 ∣ (n - 2)) := by rintro ⟨_, ⟨m, hm⟩⟩; rcases ho with ⟨r, hr⟩; omega
      have h4 : ¬ 4 ∣ n := by rintro ⟨m, hm⟩; rcases ho with ⟨r, hr⟩; omega
      have h3 : B.coeff ((n - 1) / 2) = 1 := by rw [← hB_mon.2]; exact hB_mon.1.leadingCoeff
      simp [h1, h2, ho, h3, h4]
  have hf_gt : ∀ k, n < k → f.coeff k = 0 := fun k hk ↦ by
    rw [hf_coeff k]
    have h1 : (if Even n then (Polynomial.X ^ n : F[X]) else 0).coeff k = 0 := by
      split_ifs with he
      · rw [Polynomial.coeff_X_pow]; simp [show k ≠ n by omega]
      · simp
    have h2 : (if 2 ≤ k ∧ 4 ∣ (k - 2) then a₁.coeff ((k - 2) / 4) else 0) = 0 := by
      split_ifs with h
      · exact ha₁_zero _ (by omega)
      · rfl
    have h3 : (if Odd k then B.coeff ((k - 1) / 2) else 0) = 0 := by
      split_ifs with ho
      · by_cases he : Even n
        · have hBdeg : B.degree < ((n / 2 : ℕ) : WithBot ℕ) := by simpa [Bset', he] using hB
          exact Polynomial.coeff_eq_zero_of_degree_lt
            (lt_of_lt_of_le hBdeg (Nat.cast_le.mpr (by rcases he with ⟨m, hm⟩; rcases ho with ⟨r, hr⟩; omega)))
        · have hBmon : B ∈ monicOfDegree F ((n - 1) / 2) := by simpa [Bset', he] using hB
          exact Polynomial.coeff_eq_zero_of_natDegree_lt
            (by rw [hBmon.2]; rcases Nat.not_even_iff_odd.mp he with ⟨m, hm⟩; rcases ho with ⟨r, hr⟩; omega)
      · rfl
    have h4 : (if 4 ∣ k then (w.coeff (k / 4)) ^ 2 else 0) = 0 := by
      split_ifs with h
      · rw [hw_zero _ (by omega)]; simp
      · rfl
    simp [h1, h2, h3, h4]
  have hle : f.natDegree ≤ n := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hf_gt
  have hge : n ≤ f.natDegree := Polynomial.le_natDegree_of_ne_zero (by rw [hf_n]; exact one_ne_zero)
  have hdeg : f.natDegree = n := le_antisymm hle hge
  exact ⟨by rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hf_n], hdeg⟩

set_option maxHeartbeats 4000000 in
lemma fibreRep'_mem_monicOfDegree [CharP F 2] {n : ℕ} (hn : 1 ≤ n)
    {B a₁ : F[X]} (hB : B ∈ Bset' F n) (ha₁ : a₁ ∈ A1set' F n) :
    fibreRep' n B a₁ ∈ monicOfDegree F n := by
  have h0 : (0 : F[X]) ∈ Wset' F n := by
    change (0 : F[X]).degree < (((n + 3) / 4 : ℕ) : WithBot ℕ)
    rw [Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
  simpa using fibreRep'_add_fourPowComp_mem_monicOfDegree hn hB ha₁ h0

set_option maxHeartbeats 4000000 in
lemma fibreRep'_add_fourPowComp_injective [CharP F 2] (n : ℕ) :
    Function.Injective (fun p : F[X] × F[X] × F[X] ↦ fibreRep' n p.1 p.2.1 + fourPowComp p.2.2) := by
  rintro ⟨B₁, a₁, w₁⟩ ⟨B₂, a₂, w₂⟩ heq
  dsimp only at heq
  have hB : B₁ = B₂ := by
    have hodd := congrArg oddPart heq
    simpa only [oddPart_add_fourPowComp, oddPart_fibreRep'] using hodd
  subst hB
  have hcancel : Polynomial.X ^ 2 * a₁.comp (Polynomial.X ^ 4) + fourPowComp w₁ =
      Polynomial.X ^ 2 * a₂.comp (Polynomial.X ^ 4) + fourPowComp w₂ := by
    simp only [fibreRep'] at heq; linear_combination heq
  have ha : a₁ = a₂ := by
    ext j
    have hc := congrArg (fun p : F[X] ↦ p.coeff (4 * j + 2)) hcancel
    simp only [Polynomial.coeff_add, coeff_X_sq_mul_comp_X_pow_four', coeff_fourPowComp] at hc
    have h2 : 2 ≤ 4 * j + 2 ∧ 4 ∣ (4 * j + 2 - 2) := ⟨by omega, ⟨j, by omega⟩⟩
    have hn4 : ¬ 4 ∣ (4 * j + 2) := by rintro ⟨m, hm⟩; omega
    have hdiv : (4 * j + 2 - 2) / 4 = j := by omega
    simpa [h2, hn4, hdiv] using hc
  subst ha
  have hw : w₁ = w₂ := by
    ext j
    have hc := congrArg (fun p : F[X] ↦ p.coeff (4 * j)) hcancel
    simp only [Polynomial.coeff_add, coeff_X_sq_mul_comp_X_pow_four',
      coeff_fourPowComp_four_mul] at hc
    exact sq_injective_char2 (add_left_cancel hc)
  subst hw; rfl

set_option maxHeartbeats 4000000 in
/-- Exact triple-sum decomposition of `monicOfDegree F n` into `(B, a₁, w)`. -/
lemma sum_monicOfDegree_eq_triple_sum' [Finite F] [CharP F 2] {n : ℕ} (hn : 1 ≤ n)
    {M : Type*} [AddCommMonoid M] (g : F[X] → M) :
    ∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset, g f =
      ∑ B ∈ (Bset'_finite (F := F) n).toFinset,
        ∑ a₁ ∈ (A1set'_finite (F := F) n).toFinset,
          ∑ w ∈ (Wset'_finite (F := F) n).toFinset,
            g (fibreRep' n B a₁ + fourPowComp w) := by
  set Bfin := (Bset'_finite (F := F) n).toFinset
  set Afin := (A1set'_finite (F := F) n).toFinset
  set Wfin := (Wset'_finite (F := F) n).toFinset
  set Mfin := (monicOfDegree_finite (F := F) n).toFinset
  let Φ : F[X] × F[X] × F[X] → F[X] := fun p ↦ fibreRep' n p.1 p.2.1 + fourPowComp p.2.2
  have himg_eq : (Bfin ×ˢ (Afin ×ˢ Wfin)).image Φ = Mfin := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro f hf
      obtain ⟨⟨B, a₁, w⟩, hp, rfl⟩ := Finset.mem_image.mp hf
      simp only [Finset.mem_product, Bfin, Afin, Wfin, Set.Finite.mem_toFinset] at hp
      exact (Set.Finite.mem_toFinset _).mpr
        (fibreRep'_add_fourPowComp_mem_monicOfDegree hn hp.1 hp.2.1 hp.2.2)
    · rw [Finset.card_image_of_injective _ (fibreRep'_add_fourPowComp_injective n),
        Finset.card_product, Finset.card_product]
      have hcardM : Mfin.card = Nat.card F ^ n := by
        rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_monicOfDegree]
      have hcardB : Bfin.card = Set.ncard (Bset' F n) := by
        rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
      have hcardA : Afin.card = Set.ncard (A1set' F n) := by
        rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
      have hcardW : Wfin.card = Set.ncard (Wset' F n) := by
        rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
      rw [hcardM, hcardB, hcardA, hcardW, ← mul_assoc, ncard_Bset'_mul_A1set'_mul_Wset' hn]
  rw [← himg_eq, Finset.sum_image (fun p₁ _ p₂ _ h ↦ fibreRep'_add_fourPowComp_injective n h),
    Finset.sum_product]
  refine Finset.sum_congr rfl fun B _ ↦ ?_
  rw [Finset.sum_product]

set_option maxHeartbeats 4000000 in
/-- Base representative `w0 = w_rem + Q_fr * (X ^ D' * q_top)` of a `Q_fr`-coset. -/
noncomputable def cosetBase' (Q_fr : F[X]) (D' : ℕ) (p : F[X] × F[X]) : F[X] :=
  p.1 + Q_fr * (Polynomial.X ^ D' * p.2)

set_option maxHeartbeats 4000000 in
lemma degree_cosetBase'_lt {Q_fr : F[X]} (hQ : Q_fr.Monic)
    {e_inf_max D' D : ℕ} (hsum : Q_fr.natDegree + e_inf_max + D' = D)
    {p : F[X] × F[X]} (hp1 : p.1.degree < (Q_fr.natDegree : ℕ))
    (hp2 : p.2.degree < (e_inf_max : ℕ)) :
    (cosetBase' Q_fr D' p).degree < (D : ℕ) := by
  unfold cosetBase'
  have h1 : p.1.degree < ((D : ℕ) : WithBot ℕ) := lt_of_lt_of_le hp1 (Nat.cast_le.mpr (by omega))
  have h2 : (Q_fr * (Polynomial.X ^ D' * p.2)).degree < ((D : ℕ) : WithBot ℕ) := by
    by_cases hp20 : p.2 = 0
    · simp only [hp20, mul_zero, Polynomial.degree_zero]; exact WithBot.bot_lt_coe D
    · have hne : Q_fr * (Polynomial.X ^ D' * p.2) ≠ 0 :=
        mul_ne_zero hQ.ne_zero (mul_ne_zero (pow_ne_zero D' Polynomial.X_ne_zero) hp20)
      rw [Polynomial.degree_eq_natDegree hne]
      rw [Polynomial.degree_eq_natDegree hp20] at hp2
      have hp2_nat : p.2.natDegree < e_inf_max := WithBot.coe_lt_coe.mp hp2
      have hdeg : (Q_fr * (Polynomial.X ^ D' * p.2)).natDegree = Q_fr.natDegree + D' + p.2.natDegree := by
        rw [Polynomial.natDegree_mul hQ.ne_zero (mul_ne_zero (pow_ne_zero D' Polynomial.X_ne_zero) hp20),
          Polynomial.natDegree_mul (pow_ne_zero D' Polynomial.X_ne_zero) hp20, Polynomial.natDegree_X_pow]
        omega
      rw [hdeg]; exact_mod_cast (show Q_fr.natDegree + D' + p.2.natDegree < D by omega)
  exact (Polynomial.degree_add_le _ _).trans_lt (max_lt h1 h2)

set_option maxHeartbeats 4000000 in
lemma degree_mul_lt_of_monic' {Q_fr v : F[X]} (hQ : Q_fr.Monic) {D' : ℕ}
    (hv : v.degree < (D' : ℕ)) :
    (Q_fr * v).degree < ((Q_fr.natDegree + D' : ℕ) : WithBot ℕ) := by
  by_cases hv0 : v = 0
  · simp only [hv0, mul_zero, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
  · have hne : Q_fr * v ≠ 0 := mul_ne_zero hQ.ne_zero hv0
    rw [Polynomial.degree_eq_natDegree hne, Polynomial.natDegree_mul hQ.ne_zero hv0]
    rw [Polynomial.degree_eq_natDegree hv0] at hv
    have hv_nat : v.natDegree < D' := WithBot.coe_lt_coe.mp hv
    exact_mod_cast (show Q_fr.natDegree + v.natDegree < Q_fr.natDegree + D' by omega)

set_option maxHeartbeats 4000000 in
/-- Exact partition of `{w | w.degree < D}` into `Q_fr`-cosets `cosetBase' Q_fr D' p + Q_fr * v`. -/
lemma sum_degree_lt_eq_coset_sum' [Finite F] {Q_fr : F[X]} (hQ : Q_fr.Monic)
    {e_inf_max D' D : ℕ} (hsum : Q_fr.natDegree + e_inf_max + D' = D)
    {M : Type*} [AddCommMonoid M] (g : F[X] → M) :
    ∑ w ∈ (finite_degree_lt (F := F) D).toFinset, g w =
      ∑ p ∈ (finite_degree_lt (F := F) Q_fr.natDegree).toFinset ×ˢ
            (finite_degree_lt (F := F) e_inf_max).toFinset,
        ∑ v ∈ (finite_degree_lt (F := F) D').toFinset,
          g (cosetBase' Q_fr D' p + Q_fr * v) := by
  set Wrem := (finite_degree_lt (F := F) Q_fr.natDegree).toFinset
  set Qtop := (finite_degree_lt (F := F) e_inf_max).toFinset
  set W0 := Wrem ×ˢ Qtop
  set Vfin := (finite_degree_lt (F := F) D').toFinset
  set Wfin := (finite_degree_lt (F := F) D).toFinset
  let Ψ : (F[X] × F[X]) × F[X] → F[X] := fun x ↦ cosetBase' Q_fr D' x.1 + Q_fr * x.2
  have hinj : Set.InjOn Ψ (W0 ×ˢ Vfin : Finset _) := by
    rintro ⟨⟨r₁, q₁⟩, v₁⟩ h₁ ⟨⟨r₂, q₂⟩, v₂⟩ h₂ heq
    simp only [Finset.mem_coe, Finset.mem_product, W0, Wrem, Qtop, Vfin,
      Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at h₁ h₂
    dsimp only [Ψ, cosetBase'] at heq
    have hrem_eq : r₁ - r₂ = Q_fr * (Polynomial.X ^ D' * q₂ + v₂ - (Polynomial.X ^ D' * q₁ + v₁)) := by
      linear_combination heq
    have hr_zero : r₁ - r₂ = 0 := by
      by_contra hne
      have hlt : (r₁ - r₂).degree < Q_fr.degree := by
        rw [Polynomial.degree_eq_natDegree hQ.ne_zero]
        exact (Polynomial.degree_sub_le r₁ r₂).trans_lt (max_lt h₁.1.1 h₂.1.1)
      exact not_le_of_gt hlt (Polynomial.degree_le_of_dvd ⟨_, hrem_eq⟩ hne)
    have hr : r₁ = r₂ := sub_eq_zero.mp hr_zero; subst hr
    have hmul_eq : Q_fr * (Polynomial.X ^ D' * q₁ + v₁) = Q_fr * (Polynomial.X ^ D' * q₂ + v₂) := by
      linear_combination heq
    have hq_add : Polynomial.X ^ D' * q₁ + v₁ = Polynomial.X ^ D' * q₂ + v₂ :=
      mul_left_cancel₀ hQ.ne_zero hmul_eq
    have hv_eq : v₁ - v₂ = Polynomial.X ^ D' * (q₂ - q₁) := by linear_combination hq_add
    have hv_zero : v₁ - v₂ = 0 := by
      by_contra hne
      have hlt : (v₁ - v₂).degree < (Polynomial.X ^ D' : F[X]).degree := by
        rw [Polynomial.degree_X_pow]
        exact (Polynomial.degree_sub_le v₁ v₂).trans_lt (max_lt h₁.2 h₂.2)
      exact not_le_of_gt hlt (Polynomial.degree_le_of_dvd ⟨_, hv_eq⟩ hne)
    have hv : v₁ = v₂ := sub_eq_zero.mp hv_zero; subst hv
    have hq_mul : Polynomial.X ^ D' * q₁ = Polynomial.X ^ D' * q₂ := by linear_combination hq_add
    have hq : q₁ = q₂ := mul_left_cancel₀ (pow_ne_zero D' Polynomial.X_ne_zero) hq_mul; subst hq
    rfl
  have himg_eq : (W0 ×ˢ Vfin).image Ψ = Wfin := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro w hw
      obtain ⟨⟨p, v⟩, hpv, rfl⟩ := Finset.mem_image.mp hw
      simp only [Finset.mem_product, W0, Wrem, Qtop, Vfin,
        Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hpv
      rw [Set.Finite.mem_toFinset]
      change (cosetBase' Q_fr D' p + Q_fr * v).degree < (D : ℕ)
      have h1 : (cosetBase' Q_fr D' p).degree < (D : ℕ) := degree_cosetBase'_lt hQ hsum hpv.1.1 hpv.1.2
      have h2 : (Q_fr * v).degree < (D : ℕ) :=
        lt_of_lt_of_le (degree_mul_lt_of_monic' hQ hpv.2) (Nat.cast_le.mpr (by omega))
      exact (Polynomial.degree_add_le _ _).trans_lt (max_lt h1 h2)
    · rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_product]
      have hcW : Wfin.card = Nat.card F ^ D := by
        rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_degree_lt]
      have hcR : Wrem.card = Nat.card F ^ Q_fr.natDegree := by
        rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_degree_lt]
      have hcQ : Qtop.card = Nat.card F ^ e_inf_max := by
        rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_degree_lt]
      have hcV : Vfin.card = Nat.card F ^ D' := by
        rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_degree_lt]
      rw [hcW, hcR, hcQ, hcV, ← pow_add, ← pow_add, hsum]
  rw [← himg_eq, Finset.sum_image (fun x hx y hy h ↦ hinj hx hy h), Finset.sum_product]

end FourPowerAndCosets

end ChowlaAndTwinPrimeOverFqT
end
