import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

private lemma finset_sum_comm {α β : Type*} (s : Finset α) (t : Finset β) (f : α → β → ℕ) :
    (∑ a ∈ s, ∑ b ∈ t, f a b) = ∑ b ∈ t, ∑ a ∈ s, f a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha, ih, Finset.sum_add_distrib]

theorem Conjectures.TriangleLogSaving.By19 : (
open scoped Classical in
let primes := fun X : ℕ => (Finset.Ioc X (2*X)).filter Nat.Prime
let gaps := fun X H q : ℕ => (Finset.Icc 1 H).filter fun h => X+h < q
let C := fun X H : ℕ => ∑ q ∈ primes X, ((gaps X H q).filter fun h => Nat.Prime (q-h)).card
∀ X H Z : ℕ, 2 ≤ Z → H < Z → Z < X → Z^3 ≤ 2*X → 2*X < (Z+1)^3 →
let keep := fun q => (gaps X H q).filter fun h =>
  ∀ r ∈ Finset.Icc 2 Z, Nat.Prime r → ¬ r ∣ (q-h)
let K := ∑ q ∈ primes X, (keep q).card
let S := ∑ q ∈ primes X, ((keep q).filter fun h => ∃ a : ℕ, a^2 = q-h).card
let R := ∑ r ∈ (Finset.Ioc Z (2*X/(Z+1))).filter Nat.Prime,
  ((primes X).filter fun q => ∃ h ∈ keep q, r ∣ (q-h)).card
2*C X H + R + S = 2*K) := by
  classical
  dsimp only
  intro X H Z hZ2 hHZ hZX hZ3 hZ13
  let primes := (Finset.Ioc X (2 * X)).filter Nat.Prime
  let gaps := fun q : ℕ => (Finset.Icc 1 H).filter (fun h => X + h < q)
  let keep := fun q : ℕ => (gaps q).filter (fun h => ∀ r ∈ Finset.Icc 2 Z, Nat.Prime r → ¬ r ∣ (q - h))
  let P_mid := (Finset.Ioc Z (2 * X / (Z + 1))).filter Nat.Prime
  have hC_eq :
      (∑ q ∈ primes, ((gaps q).filter (fun h => Nat.Prime (q - h))).card) =
      ∑ q ∈ primes, ∑ h ∈ keep q, if Nat.Prime (q - h) then 1 else 0 := by
    apply Finset.sum_congr rfl
    intro q _
    have hfilt : (gaps q).filter (fun h => Nat.Prime (q - h)) =
        (keep q).filter (fun h => Nat.Prime (q - h)) := by
      ext h
      simp only [keep, gaps, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, hXhq⟩, hp⟩
        refine ⟨⟨⟨⟨h1, h2⟩, hXhq⟩, ?_⟩, hp⟩
        intro r hr hrp hrd
        have hr2 : 2 ≤ r := hr.1
        have hrZ : r ≤ Z := hr.2
        rcases (Nat.dvd_prime hp).mp hrd with rfl | heq
        · omega
        · omega
      · rintro ⟨⟨hg, _⟩, hp⟩
        exact ⟨hg, hp⟩
    rw [hfilt, Finset.card_filter]
  have hS_eq :
      (∑ q ∈ primes, ((keep q).filter (fun h => ∃ a : ℕ, a ^ 2 = q - h)).card) =
      ∑ q ∈ primes, ∑ h ∈ keep q, if ∃ a : ℕ, a ^ 2 = q - h then 1 else 0 := by
    apply Finset.sum_congr rfl
    intro q _
    rw [Finset.card_filter]
  have hK_eq :
      (∑ q ∈ primes, (keep q).card) = ∑ q ∈ primes, ∑ _h ∈ keep q, 1 := by
    apply Finset.sum_congr rfl
    intro q _; simp
  have hR_eq :
      (∑ r ∈ P_mid, (primes.filter (fun q => ∃ h ∈ keep q, r ∣ (q - h))).card) =
      ∑ q ∈ primes, ∑ h ∈ keep q, (P_mid.filter (fun r => r ∣ (q - h))).card := by
    have hstep1 : ∀ r ∈ P_mid,
        (primes.filter (fun q => ∃ h ∈ keep q, r ∣ (q - h))).card =
        ∑ q ∈ primes, ((keep q).filter (fun h => r ∣ (q - h))).card := by
      intro r hr
      have hrZ : Z < r := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hr).1).1
      rw [Finset.card_filter]
      apply Finset.sum_congr rfl
      intro q _
      by_cases hex : ∃ h ∈ keep q, r ∣ (q - h)
      · rw [if_pos hex]
        rcases hex with ⟨h0, hh0, hr0⟩
        have hsing : (keep q).filter (fun h => r ∣ (q - h)) = {h0} := by
          ext h
          simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨hh, hrh⟩
            have hh1 : 1 ≤ h := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hh).1).1).1
            have hhH : h ≤ H := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hh).1).1).2
            have hhlt : X + h < q := (Finset.mem_filter.mp (Finset.mem_filter.mp hh).1).2
            have h01 : 1 ≤ h0 := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hh0).1).1).1
            have h0H : h0 ≤ H := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hh0).1).1).2
            have h0lt : X + h0 < q := (Finset.mem_filter.mp (Finset.mem_filter.mp hh0).1).2
            rcases le_total h h0 with hle | hle
            · have hsub : (q - h) - (q - h0) = h0 - h := by omega
              have hd : r ∣ h0 - h := hsub ▸ Nat.dvd_sub hrh hr0
              by_cases hdiff : h0 - h = 0
              · omega
              · have := Nat.le_of_dvd (by omega) hd
                omega
            · have hsub : (q - h0) - (q - h) = h - h0 := by omega
              have hd : r ∣ h - h0 := hsub ▸ Nat.dvd_sub hr0 hrh
              by_cases hdiff : h - h0 = 0
              · omega
              · have := Nat.le_of_dvd (by omega) hd
                omega
          · rintro rfl; exact ⟨hh0, hr0⟩
        rw [hsing, Finset.card_singleton]
      · rw [if_neg hex]
        have hemp : (keep q).filter (fun h => r ∣ (q - h)) = ∅ := by
          ext h
          simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
          intro ⟨hh, hr⟩
          exact hex ⟨h, hh, hr⟩
        rw [hemp, Finset.card_empty]
    rw [Finset.sum_congr rfl hstep1, finset_sum_comm]
    apply Finset.sum_congr rfl
    intro q _
    have hinner : ∀ r ∈ P_mid,
        ((keep q).filter (fun h => r ∣ (q - h))).card =
        ∑ h ∈ keep q, if r ∣ (q - h) then 1 else 0 := fun r _ => Finset.card_filter _ _
    rw [Finset.sum_congr rfl hinner, finset_sum_comm]
    apply Finset.sum_congr rfl
    intro h _
    rw [Finset.card_filter]
  have hpointwise : ∀ q ∈ primes, ∀ h ∈ keep q,
      2 * (if Nat.Prime (q - h) then 1 else 0) +
      (P_mid.filter (fun r => r ∣ (q - h))).card +
      (if ∃ a : ℕ, a ^ 2 = q - h then 1 else 0) = 2 := by
    intro q hq h hh
    have hq_hi : q ≤ 2 * X := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).2
    have hh_gap := (Finset.mem_filter.mp hh).1
    have hnosmall := (Finset.mem_filter.mp hh).2
    have hXhq : X + h < q := (Finset.mem_filter.mp hh_gap).2
    set m := q - h
    have hm_gt_X : X < m := by omega
    have hm_le_2X : m ≤ 2 * X := by omega
    have hm2 : 2 ≤ m := by omega
    have hgtZ_of_prime_dvd : ∀ r : ℕ, r.Prime → r ∣ m → Z < r := by
      intro r hr hrm
      by_contra hle
      exact hnosmall r (Finset.mem_Icc.mpr ⟨hr.two_le, by omega⟩) hr hrm
    by_cases hmp : m.Prime
    · have hnsq : ¬ ∃ a : ℕ, a ^ 2 = m := by
        rintro ⟨a, ha⟩
        have ha_dvd : a ∣ m := ⟨a, by simpa [sq] using ha.symm⟩
        rcases (Nat.dvd_prime hmp).mp ha_dvd with rfl | rfl
        · norm_num at ha; omega
        · have : m * m = m := by simpa [sq] using ha
          nlinarith
      have hmid_empty : P_mid.filter (fun r => r ∣ m) = ∅ := by
        ext r
        simp only [P_mid, Finset.mem_filter, Finset.mem_Ioc, Finset.notMem_empty, iff_false]
        rintro ⟨⟨⟨hrZ, hrhi⟩, hrp⟩, hrm⟩
        rcases (Nat.dvd_prime hmp).mp hrm with rfl | rfl
        · exact hrp.ne_one rfl
        · have hle3 : 2 * X / (Z + 1) ≤ X := by
            have hdiv := Nat.div_mul_le_self (2 * X) (Z + 1)
            nlinarith
          omega
      rw [if_pos hmp, if_neg hnsq, hmid_empty, Finset.card_empty]
    · set p1 := m.minFac
      set p2 := m / p1
      have hp1 : p1.Prime := Nat.minFac_prime (by omega)
      have hp1m : p1 ∣ m := Nat.minFac_dvd m
      have hmul : p1 * p2 = m := Nat.mul_div_cancel' hp1m
      have hp1_gtZ : Z < p1 := hgtZ_of_prime_dvd p1 hp1 hp1m
      have hp1_le_p2 : p1 ≤ p2 := by
        have hsq : p1 ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hmp
        have : p1 * p1 ≤ p1 * p2 := by simpa [sq, hmul] using hsq
        exact Nat.le_of_mul_le_mul_left this hp1.pos
      have hp2_gtZ : Z < p2 := lt_of_lt_of_le hp1_gtZ hp1_le_p2
      have hp2 : p2.Prime := by
        by_contra hp2_np
        have hp2_2 : 2 ≤ p2 := by omega
        set r := p2.minFac
        have hr_p : r.Prime := Nat.minFac_prime (by omega)
        have hr_dvd : r ∣ p2 := Nat.minFac_dvd p2
        have hr_m : r ∣ m := dvd_trans hr_dvd (by rw [← hmul]; exact dvd_mul_left p2 p1)
        have hr_gtZ : Z < r := hgtZ_of_prime_dvd r hr_p hr_m
        have hr2 : r ^ 2 ≤ p2 := Nat.minFac_sq_le_self (by omega) hp2_np
        have hZ1_le_p1 : Z + 1 ≤ p1 := hp1_gtZ
        have hZ1_le_r : Z + 1 ≤ r := hr_gtZ
        have hZ1_sq : (Z + 1) ^ 2 ≤ p2 := le_trans (Nat.pow_le_pow_left hZ1_le_r 2) hr2
        have hZ1_cube : (Z + 1) ^ 3 ≤ m := by
          calc (Z + 1) ^ 3 = (Z + 1) * (Z + 1) ^ 2 := by ring
            _ ≤ p1 * p2 := Nat.mul_le_mul hZ1_le_p1 hZ1_sq
            _ = m := hmul
        omega
      have hp1_mid : p1 ∈ P_mid := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp1_gtZ, ?_⟩, hp1⟩
        exact (Nat.le_div_iff_mul_le (by omega)).mpr (by
          calc p1 * (Z + 1) ≤ p1 * p2 := Nat.mul_le_mul_left p1 hp2_gtZ
            _ = m := hmul
            _ ≤ 2 * X := hm_le_2X)
      have hp2_mid : p2 ∈ P_mid := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp2_gtZ, ?_⟩, hp2⟩
        exact (Nat.le_div_iff_mul_le (by omega)).mpr (by
          calc p2 * (Z + 1) ≤ p2 * p1 := Nat.mul_le_mul_left p2 hp1_gtZ
            _ = m := by rw [mul_comm, hmul]
            _ ≤ 2 * X := hm_le_2X)
      have hfilt_eq : P_mid.filter (fun r => r ∣ m) = {p1, p2} := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hrM, hrm⟩
          have hrp : r.Prime := (Finset.mem_filter.mp hrM).2
          rw [← hmul] at hrm
          rcases hrp.dvd_mul.mp hrm with h1 | h2
          · left
            rcases (Nat.dvd_prime hp1).mp h1 with h | h
            · exact absurd h hrp.ne_one
            · exact h
          · right
            rcases (Nat.dvd_prime hp2).mp h2 with h | h
            · exact absurd h hrp.ne_one
            · exact h
        · rintro (rfl | rfl)
          · exact ⟨hp1_mid, hp1m⟩
          · exact ⟨hp2_mid, by rw [← hmul]; exact dvd_mul_left p2 p1⟩
      by_cases hpeq : p1 = p2
      · have hsq : ∃ a : ℕ, a ^ 2 = m := ⟨p1, by rw [sq, ← hmul, ← hpeq]⟩
        rw [if_neg hmp, if_pos hsq, hfilt_eq, hpeq, Finset.pair_eq_singleton, Finset.card_singleton]
      · have hnsq : ¬ ∃ a : ℕ, a ^ 2 = m := by
          rintro ⟨a, ha⟩
          have hp1a : p1 ∣ a := hp1.dvd_mul.mp (by rw [← sq, ha]; exact hp1m) |>.elim id id
          rcases hp1a with ⟨t, rfl⟩
          have hdiv : p1 * (p1 * t ^ 2) = p1 * p2 := by
            calc p1 * (p1 * t ^ 2) = (p1 * t) ^ 2 := by ring
              _ = m := ha
              _ = p1 * p2 := hmul.symm
          have hp1_dvd_p2 : p1 ∣ p2 := ⟨t ^ 2, (mul_left_cancel₀ hp1.ne_zero hdiv).symm⟩
          rcases (Nat.dvd_prime hp2).mp hp1_dvd_p2 with h | h
          · exact hp1.ne_one h
          · exact hpeq h
        rw [if_neg hmp, if_neg hnsq, hfilt_eq, Finset.card_pair hpeq]
  change 2 * (∑ q ∈ primes, ((gaps q).filter (fun h => Nat.Prime (q - h))).card) +
      (∑ r ∈ P_mid, (primes.filter (fun q => ∃ h ∈ keep q, r ∣ (q - h))).card) +
      (∑ q ∈ primes, ((keep q).filter (fun h => ∃ a : ℕ, a ^ 2 = q - h)).card) =
    2 * (∑ q ∈ primes, (keep q).card)
  rw [hC_eq, hR_eq, hS_eq, hK_eq]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q hq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro h hh
  simpa using hpointwise q hq h hh
