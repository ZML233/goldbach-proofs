import Mathlib
import Conjectures.TriangleLogSaving.Pr08.Core

namespace Conjectures.TriangleLogSaving.By08Proof

noncomputable section

open Finset
open scoped Classical

abbrev rows (n : ℕ) : Finset ℕ := BuyiPr08.PrimeMatrix.Community.rows n

def m (n : ℕ) : ℕ := (rows n).card

abbrev bit (q j : ℕ) : ℕ := BuyiPr08.PrimeMatrix.Community.bit q j

def inds (n : ℕ) : Finset ℕ := Finset.range (m n)

def tail (n : ℕ) : Finset ℕ := (inds n).filter fun j => 2 ≤ j

def eta (j : ℕ) : ℕ := if (Nat.nth Nat.Prime j) % 4 = 3 then (1 : ℕ) else 0

def b0 (q j : ℕ) : ℕ := (bit q j + bit q 1 * eta j) % 2

def ok (n : ℕ) (S : Finset ℕ) : Prop :=
  ∃ a b : ℕ, a ≤ 1 ∧ b ≤ 1 ∧ ∀ j ∈ tail n, (∑ q ∈ S, b0 q j) % 2 = (a + b * eta j) % 2

private lemma eta_le_one (j : ℕ) : eta j ≤ 1 := by
  unfold eta
  split_ifs <;> omega

theorem exists_zero_const_subset {n K : ℕ} {S T : Finset ℕ}
    (hS_sub : S ⊆ rows n) (hT_sub : T ⊆ rows n)
    (hS_ne : S.Nonempty) (hT_ne : T.Nonempty) (hne : S ≠ T)
    (hokS : ok n S) (hokT : ok n T) (hcard : (S ∪ T).card ≤ K) :
    ∃ W : Finset ℕ, W ⊆ rows n ∧ W.Nonempty ∧ W.card ≤ K ∧
      ∃ b : ℕ, b ≤ 1 ∧ ∀ j ∈ tail n, (∑ q ∈ W, b0 q j) % 2 = (b * eta j) % 2 := by
  obtain ⟨a₁, b₁, ha₁, hb₁, hS_eq⟩ := hokS
  obtain ⟨a₂, b₂, ha₂, hb₂, hT_eq⟩ := hokT
  by_cases ha₁0 : a₁ = 0
  · refine ⟨S, hS_sub, hS_ne, (Finset.card_le_card Finset.subset_union_left).trans hcard,
      b₁, hb₁, fun j hj => ?_⟩
    simpa [ha₁0] using hS_eq j hj
  · by_cases ha₂0 : a₂ = 0
    · refine ⟨T, hT_sub, hT_ne, (Finset.card_le_card Finset.subset_union_right).trans hcard,
        b₂, hb₂, fun j hj => ?_⟩
      simpa [ha₂0] using hT_eq j hj
    · have ha₁1 : a₁ = 1 := by omega
      have ha₂1 : a₂ = 1 := by omega
      let W : Finset ℕ := (S \ T) ∪ (T \ S)
      have hW_union : W ⊆ S ∪ T := by
        intro q hq
        rcases Finset.mem_union.mp hq with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mp h1).1
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mp h2).1
      have hW_ne : W.Nonempty := by
        by_contra hW_emp
        rw [Finset.not_nonempty_iff_eq_empty] at hW_emp
        apply hne
        ext q
        constructor
        · intro hqS
          by_contra hqT
          have hmem : q ∈ W := Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hqS, hqT⟩)
          rw [hW_emp] at hmem
          exact Finset.notMem_empty q hmem
        · intro hqT
          by_contra hqS
          have hmem : q ∈ W := Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hqT, hqS⟩)
          rw [hW_emp] at hmem
          exact Finset.notMem_empty q hmem
      refine ⟨W, hW_union.trans (Finset.union_subset hS_sub hT_sub), hW_ne,
        (Finset.card_le_card hW_union).trans hcard, (b₁ + b₂) % 2, by omega, fun j hj => ?_⟩
      have hdisj_W : Disjoint (S \ T) (T \ S) :=
        Finset.disjoint_left.mpr fun q h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
      have hsum_W : ∑ q ∈ W, b0 q j = (∑ q ∈ S \ T, b0 q j) + (∑ q ∈ T \ S, b0 q j) :=
        Finset.sum_union hdisj_W
      have hsum_S : ∑ q ∈ S, b0 q j = (∑ q ∈ S \ T, b0 q j) + (∑ q ∈ S ∩ T, b0 q j) := by
        conv_lhs => rw [← Finset.sdiff_union_inter S T]
        exact Finset.sum_union (Finset.disjoint_sdiff_inter S T)
      have hsum_T : ∑ q ∈ T, b0 q j = (∑ q ∈ T \ S, b0 q j) + (∑ q ∈ S ∩ T, b0 q j) := by
        conv_lhs => rw [← Finset.sdiff_union_inter T S]
        rw [← Finset.inter_comm T S]
        exact Finset.sum_union (Finset.disjoint_sdiff_inter T S)
      have h1 := hS_eq j hj
      have h2 := hT_eq j hj
      rw [ha₁1] at h1
      rw [ha₂1] at h2
      have he : eta j ≤ 1 := eta_le_one j
      rcases (show eta j = 0 ∨ eta j = 1 by omega) with he0 | he1 <;>
        rcases (show b₁ = 0 ∨ b₁ = 1 by omega) with hb10 | hb11 <;>
        rcases (show b₂ = 0 ∨ b₂ = 1 by omega) with hb20 | hb21
      all_goals
        try (rw [he0] at h1 h2 ⊢)
        try (rw [he1] at h1 h2 ⊢)
        try (rw [hb10] at h1 h2 ⊢)
        try (rw [hb11] at h1 h2 ⊢)
        try (rw [hb20] at h1 h2 ⊢)
        try (rw [hb21] at h1 h2 ⊢)
        omega

private def quadCharAt (Q q : ℕ) : DirichletCharacter ℂ Q :=
  if h : q.Prime ∧ q ∣ Q then
    haveI : Fact q.Prime := ⟨h.1⟩
    DirichletCharacter.changeLevel h.2 ((quadraticChar (ZMod q)).ringHomComp (Int.castRingHom ℂ))
  else 1

private def chi4At (Q : ℕ) (h4 : 4 ∣ Q) : DirichletCharacter ℂ Q :=
  DirichletCharacter.changeLevel h4 (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ))

private lemma finset_prod_mulChar_apply {α R R' : Type*} [CommMonoid R] [CommMonoidWithZero R']
    (s : Finset α) (f : α → MulChar R R') {x : R} (hx : IsUnit x) :
    (∏ i ∈ s, f i) x = ∏ i ∈ s, f i x := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty, MulChar.one_apply hx]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, MulChar.mul_apply, ih]

private lemma changeLevel_natCast_of_coprime {d Q : ℕ} (hd : d ∣ Q)
    (ψ : DirichletCharacter ℂ d) {k : ℕ} (hk : Nat.Coprime k Q) :
    (DirichletCharacter.changeLevel hd ψ) (k : ZMod Q) = ψ (k : ZMod d) := by
  rw [show (k : ZMod Q) = ((k : ℤ) : ZMod Q) from (Int.cast_natCast k).symm,
    DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ hd (Nat.isCoprime_iff_coprime.mpr hk),
    Int.cast_natCast]

private lemma ringChar_zmod_ne_two_of_odd_prime {q : ℕ} (hp : q.Prime) (ho : Odd q) :
    ringChar (ZMod q) ≠ 2 := by
  intro h2
  have h0 : ((2 : ℕ) : ZMod q) = 0 := by
    rw [← h2]
    exact ringChar.Nat.cast_ringChar
  have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h0
  have heq : q = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd
  obtain ⟨t, ht⟩ := ho
  omega

private lemma quadraticChar_prime_eq_bit {q j : ℕ} (hp : q.Prime)
    (hne : Nat.nth Nat.Prime j ≠ q) :
    haveI : Fact q.Prime := ⟨hp⟩
    quadraticChar (ZMod q) ((Nat.nth Nat.Prime j : ℕ) : ZMod q) = (-1 : ℤ) ^ (bit q j) := by
  have : Fact q.Prime := ⟨hp⟩
  let p := Nat.nth Nat.Prime j
  have hu : (p : ZMod q) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff, (Nat.prime_nth_prime j).dvd_iff_eq hp.ne_one]
    exact hne
  have he : (∃ x : ℕ, x < q ∧ (x * x) % q = p % q) ↔ IsSquare (p : ZMod q) := by
    constructor
    · rintro ⟨x, _, hx⟩
      exact ⟨(x : ZMod q), by
        rw [← Nat.cast_mul]
        exact (ZMod.natCast_eq_natCast_iff' _ _ q).mpr hx.symm⟩
    · rintro ⟨x, hx⟩
      refine ⟨x.val, x.val_lt, (ZMod.natCast_eq_natCast_iff' _ _ q).mp ?_⟩
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, hx]
  by_cases hsq : IsSquare (p : ZMod q)
  · have hex : ∃ x : ℕ, x < q ∧ (x * x) % q = p % q := he.mpr hsq
    have hbit : bit q j = 0 := by
      unfold bit BuyiPr08.PrimeMatrix.Community.bit
      exact ite_eq_left hex
    rw [hbit, pow_zero]
    exact (quadraticChar_one_iff_isSquare hu).mpr hsq
  · have hnex : ¬ ∃ x : ℕ, x < q ∧ (x * x) % q = p % q := fun h => hsq (he.mp h)
    have hbit : bit q j = 1 := by
      unfold bit BuyiPr08.PrimeMatrix.Community.bit
      exact ite_eq_right hnex
    rw [hbit, pow_one]
    exact quadraticChar_neg_one_iff_not_isSquare.mpr hsq

private lemma chi4_prime_eq_eta {j : ℕ} (hj : 2 ≤ j) :
    ZMod.χ₄ ((Nat.nth Nat.Prime j : ℕ) : ZMod 4) = (-1 : ℤ) ^ (eta j) := by
  have hp : (Nat.nth Nat.Prime j).Prime := Nat.prime_nth_prime j
  have hp_gt2 : 2 < Nat.nth Nat.Prime j := by
    rw [← Nat.nth_prime_zero_eq_two]
    exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime) (by omega : 0 < j)
  have hodd : (Nat.nth Nat.Prime j) % 2 = 1 :=
    Nat.odd_iff.mp (hp.odd_of_ne_two hp_gt2.ne')
  have hnot0 : (Nat.nth Nat.Prime j) % 2 ≠ 0 := by omega
  rw [ZMod.χ₄_nat_eq_if_mod_four, ite_eq_right hnot0]
  by_cases h3 : (Nat.nth Nat.Prime j) % 4 = 3
  · have heta : eta j = 1 := ite_eq_left h3
    have hnot1 : (Nat.nth Nat.Prime j) % 4 ≠ 1 := by omega
    rw [ite_eq_right hnot1, heta, pow_one]
  · have heta : eta j = 0 := ite_eq_right h3
    have h1 : (Nat.nth Nat.Prime j) % 4 = 1 := by omega
    rw [ite_eq_left h1, heta, pow_zero]

private lemma sum_b0_mod_two (W : Finset ℕ) (j : ℕ) :
    (∑ q ∈ W, b0 q j) % 2 = ((∑ q ∈ W, bit q j) + (∑ q ∈ W, bit q 1) * eta j) % 2 := by
  induction W using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, Nat.add_mod, ih]
    unfold b0
    have hmul : (bit a 1 + ∑ q ∈ s, bit q 1) * eta j =
        bit a 1 * eta j + (∑ q ∈ s, bit q 1) * eta j := Nat.add_mul _ _ _
    rw [hmul]
    omega

private lemma count_prime_mem_tail {n Y p : ℕ} (hYm : Y < m n) (_hp : p.Prime)
    (hp5 : 5 ≤ p) (hpY : p ≤ Y) :
    Nat.count Nat.Prime p ∈ tail n := by
  let j := Nat.count Nat.Prime p
  have hj_le_p : j ≤ p := by
    dsimp [j]
    rw [Nat.count_eq_card_filter_range]
    exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_range p)
  have hj_lt_m : j < m n := lt_of_le_of_lt (hj_le_p.trans hpY) hYm
  have hj_ge2 : 2 ≤ j := by
    dsimp [j]
    rw [Nat.count_eq_card_filter_range]
    have hsub : ({2, 3} : Finset ℕ) ⊆ (Finset.range p).filter Nat.Prime := by
      intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr3
      · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_two⟩
      · have rfl' : r = 3 := Finset.mem_singleton.mp hr3
        subst rfl'
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_three⟩
    have hcard2 : ({2, 3} : Finset ℕ).card = 2 := by decide
    rw [← hcard2]
    exact Finset.card_le_card hsub
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_lt_m, hj_ge2⟩

theorem exists_nontrivial_char_of_subset {n : ℕ} {W : Finset ℕ}
    (hW_sub : W ⊆ rows n) (hW_ne : W.Nonempty) {b : ℕ} (_hb : b ≤ 1)
    (hW_eq : ∀ j ∈ tail n, (∑ q ∈ W, b0 q j) % 2 = (b * eta j) % 2) :
    ∃ (Q : ℕ) (_ : NeZero Q) (χ : DirichletCharacter ℂ Q),
      Q ≤ 4 * n ^ W.card ∧ χ ≠ 1 ∧
      ∀ Y : ℕ, Y < m n → ∀ p : ℕ, p.Prime → 5 ≤ p → p ≤ Y → χ (p : ZMod Q) = 1 := by
  have hW_valid : ∀ q ∈ W, q.Prime ∧ Odd q ∧ q ≤ n :=
    fun q hq => BuyiPr08.Subtable.valid_rows n q (hW_sub hq)
  let M : ℕ := ∏ q ∈ W, q
  let Q : ℕ := 4 * M
  have hM_pos : 0 < M := Finset.prod_pos fun q hq => (hW_valid q hq).1.pos
  have hQ_ne : Q ≠ 0 := by dsimp [Q]; omega
  have : NeZero Q := ⟨hQ_ne⟩
  have hQ_le : Q ≤ 4 * n ^ W.card := by
    dsimp [Q, M]
    have hprod_le : ∏ q ∈ W, q ≤ ∏ _q ∈ W, n :=
      prod_le_prod fun q hq => (hW_valid q hq).2.2
    rw [Finset.prod_const] at hprod_le
    exact Nat.mul_le_mul_left 4 hprod_le
  have h4Q : 4 ∣ Q := dvd_mul_right 4 M
  let e4 : ℕ := (b + ∑ q ∈ W, bit q 1) % 2
  let χ : DirichletCharacter ℂ Q := (chi4At Q h4Q) ^ e4 * ∏ q ∈ W, quadCharAt Q q
  refine ⟨Q, inferInstance, χ, hQ_le, ?_, ?_⟩
  · -- Part 1: Show χ ≠ 1 using CRT at a single prime q₀ ∈ W.
    obtain ⟨q₀, hq₀W⟩ := hW_ne
    have hp₀ : q₀.Prime := (hW_valid q₀ hq₀W).1
    have hodd₀ : Odd q₀ := (hW_valid q₀ hq₀W).2.1
    have : Fact q₀.Prime := ⟨hp₀⟩
    obtain ⟨u, hu⟩ := quadraticChar_exists_neg_one' (ringChar_zmod_ne_two_of_odd_prime hp₀ hodd₀)
    let a : ℕ := (u : ZMod q₀).val
    have ha_cast : (a : ZMod q₀) = (u : ZMod q₀) := ZMod.natCast_zmod_val (u : ZMod q₀)
    let M' : ℕ := ∏ q ∈ W.erase q₀, q
    let Q' : ℕ := 4 * M'
    have hM_split : M = q₀ * M' := (Finset.mul_prod_erase W (fun q => q) hq₀W).symm
    have hQ_split : Q = q₀ * Q' := by
      dsimp [Q, Q']
      rw [hM_split]
      ring
    have hcop_q0_4 : Nat.Coprime q₀ 4 := by
      have hcop2 : Nat.Coprime q₀ 2 := (Nat.coprime_primes hp₀ Nat.prime_two).mpr (by
        obtain ⟨t, ht⟩ := hodd₀; omega)
      exact hcop2.pow_right 2
    have hcop_q0_M' : Nat.Coprime q₀ M' := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hne_q : q ≠ q₀ := (Finset.mem_erase.mp hq).1
      have hpq : q.Prime := (hW_valid q (Finset.mem_of_mem_erase hq)).1
      exact (Nat.coprime_primes hp₀ hpq).mpr hne_q.symm
    have hcop : Nat.Coprime q₀ Q' := hcop_q0_4.mul_right hcop_q0_M'
    let k := Nat.chineseRemainder hcop a 1
    have hk_q0_cast : (k.val : ZMod q₀) = (u : ZMod q₀) := by
      rw [← ha_cast]
      exact (ZMod.natCast_eq_natCast_iff k.val a q₀).mpr k.prop.1
    have hk_cop_q0 : Nat.Coprime k.val q₀ :=
      (ZMod.isUnit_iff_coprime k.val q₀).mp (hk_q0_cast ▸ u.isUnit)
    have hk_Q'_cast : (k.val : ZMod Q') = (1 : ZMod Q') := by
      simpa using (ZMod.natCast_eq_natCast_iff k.val 1 Q').mpr k.prop.2
    have hk_cop_Q' : Nat.Coprime k.val Q' :=
      (ZMod.isUnit_iff_coprime k.val Q').mp (hk_Q'_cast ▸ isUnit_one)
    have hk_cop_Q : Nat.Coprime k.val Q := by
      rw [hQ_split]
      exact hk_cop_q0.mul_right hk_cop_Q'
    have hk_unit : IsUnit (k.val : ZMod Q) := (ZMod.isUnit_iff_coprime k.val Q).mpr hk_cop_Q
    have hchi4_val : (chi4At Q h4Q) (k.val : ZMod Q) = 1 := by
      unfold chi4At
      rw [changeLevel_natCast_of_coprime h4Q _ hk_cop_Q]
      have hk4 : k.val ≡ 1 [MOD 4] := k.prop.2.of_dvd (dvd_mul_right 4 M')
      have hk4_cast : (k.val : ZMod 4) = 1 := by
        simpa using (ZMod.natCast_eq_natCast_iff k.val 1 4).mpr hk4
      rw [hk4_cast, map_one]
    have hquad_q0 : quadCharAt Q q₀ (k.val : ZMod Q) = -1 := by
      have hq0Q : q₀ ∣ Q := ⟨Q', hQ_split⟩
      unfold quadCharAt
      rw [dite_eq_left ⟨hp₀, hq0Q⟩, changeLevel_natCast_of_coprime hq0Q _ hk_cop_Q,
        MulChar.ringHomComp_apply, hk_q0_cast, hu, map_neg, map_one]
    have hquad_other : ∀ q ∈ W.erase q₀, quadCharAt Q q (k.val : ZMod Q) = 1 := by
      intro q hq
      have hqW : q ∈ W := Finset.mem_of_mem_erase hq
      have hpq : q.Prime := (hW_valid q hqW).1
      have hqM' : q ∣ M' := Finset.dvd_prod_of_mem (fun r => r) hq
      have hqQ' : q ∣ Q' := hqM'.trans (dvd_mul_left M' 4)
      have hqQ : q ∣ Q := hqQ'.trans ⟨q₀, by rw [hQ_split, mul_comm]⟩
      unfold quadCharAt
      rw [dite_eq_left ⟨hpq, hqQ⟩, changeLevel_natCast_of_coprime hqQ _ hk_cop_Q]
      have hkq : k.val ≡ 1 [MOD q] := k.prop.2.of_dvd hqQ'
      have hkq_cast : (k.val : ZMod q) = 1 := by
        simpa using (ZMod.natCast_eq_natCast_iff k.val 1 q).mpr hkq
      rw [hkq_cast, map_one]
    have hchi_k : χ (k.val : ZMod Q) = -1 := by
      dsimp [χ]
      rw [← hk_unit.unit_spec, MulChar.pow_apply_coe, hk_unit.unit_spec,
        hchi4_val, one_pow, one_mul, finset_prod_mulChar_apply W _ hk_unit,
        ← Finset.mul_prod_erase W _ hq₀W, hquad_q0,
        Finset.prod_eq_one hquad_other, mul_one]
    intro hχ1
    have h1 : χ (k.val : ZMod Q) = 1 := by
      rw [hχ1]
      exact MulChar.one_apply hk_unit
    rw [hchi_k] at h1
    norm_num at h1
  · -- Part 2: Show χ (p : ZMod Q) = 1 for all primes 5 ≤ p ≤ Y when Y < m n.
    intro Y hYm p hp hp5 hpY
    let j := Nat.count Nat.Prime p
    have hnth : Nat.nth Nat.Prime j = p := Nat.nth_count hp
    have hj_tail : j ∈ tail n := count_prime_mem_tail hYm hp hp5 hpY
    have hj_lt_m : j < (rows n).card := Finset.mem_range.mp (Finset.mem_filter.mp hj_tail).1
    have hj_ge2 : 2 ≤ j := (Finset.mem_filter.mp hj_tail).2
    have hp_cop_4 : Nat.Coprime p 4 :=
      ((Nat.coprime_primes hp Nat.prime_two).mpr (by omega)).pow_right 2
    have hp_cop_M : Nat.Coprime p M := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hp_lt_q : p < q := by
        rw [← hnth]
        exact BuyiPr08.Subtable.below (hW_sub hq) hj_lt_m
      exact (Nat.coprime_primes hp (hW_valid q hq).1).mpr hp_lt_q.ne
    have hp_cop_Q : Nat.Coprime p Q := hp_cop_4.mul_right hp_cop_M
    have hp_unit : IsUnit (p : ZMod Q) := (ZMod.isUnit_iff_coprime p Q).mpr hp_cop_Q
    have hchi4_p : (chi4At Q h4Q) (p : ZMod Q) = (-1 : ℂ) ^ (eta j) := by
      unfold chi4At
      rw [changeLevel_natCast_of_coprime h4Q _ hp_cop_Q, MulChar.ringHomComp_apply, ← hnth,
        chi4_prime_eq_eta hj_ge2]
      simp
    have hquad_p : ∀ q ∈ W, quadCharAt Q q (p : ZMod Q) = (-1 : ℂ) ^ (bit q j) := by
      intro q hq
      have hpq : q.Prime := (hW_valid q hq).1
      have hqM : q ∣ M := Finset.dvd_prod_of_mem (fun r => r) hq
      have hqQ : q ∣ Q := hqM.trans (dvd_mul_left M 4)
      have hlt : Nat.nth Nat.Prime j < q := BuyiPr08.Subtable.below (hW_sub hq) hj_lt_m
      unfold quadCharAt
      rw [dite_eq_left ⟨hpq, hqQ⟩, changeLevel_natCast_of_coprime hqQ _ hp_cop_Q,
        MulChar.ringHomComp_apply, ← hnth, quadraticChar_prime_eq_bit hpq hlt.ne]
      simp
    dsimp [χ]
    rw [← hp_unit.unit_spec, MulChar.pow_apply_coe, hp_unit.unit_spec,
      hchi4_p, ← pow_mul, mul_comm (eta j) e4,
      finset_prod_mulChar_apply W _ hp_unit,
      Finset.prod_congr rfl hquad_p, Finset.prod_pow_eq_pow_sum, ← pow_add]
    have hpar_eq := hW_eq j hj_tail
    rw [sum_b0_mod_two] at hpar_eq
    have he : eta j ≤ 1 := eta_le_one j
    have heven : Even (e4 * eta j + ∑ q ∈ W, bit q j) := by
      rw [Nat.even_iff]
      dsimp [e4]
      rcases (show eta j = 0 ∨ eta j = 1 by omega) with he0 | he1
      · rw [he0] at hpar_eq ⊢
        omega
      · rw [he1] at hpar_eq ⊢
        omega
    exact heven.neg_one_pow

end

end Conjectures.TriangleLogSaving.By08Proof
