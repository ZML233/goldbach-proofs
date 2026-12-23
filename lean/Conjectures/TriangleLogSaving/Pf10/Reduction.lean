import Mathlib
import Conjectures.TriangleLogSaving.Pf10.Defs
import Conjectures.TriangleLogSaving.Pf10.PrimeBounds

namespace Pf10
noncomputable section

open scoped BigOperators Classical
open Finset

private lemma pf10_pointwise_q {Y s M n q : ℕ} (hM1 : 1 ≤ M)
    (hY1025 : 1025 ≤ Y) (h100s : 100 * s ≤ Y) (hs_le_YM : s ≤ Y / M)
    (hnlo : Y ≤ n) (hnhi : n < Y + s)
    (hq : q ∈ (Ioc (Y / 2) Y).filter Nat.Prime) :
    let rough := fun n x : ℕ => ∀ p ∈ Icc 2 n, p.Prime → p ^ 3 ≤ n → ¬ p ∣ x
    let hit := fun n q : ℕ => ∃ l ∈ Icc 2 n, l.Prime ∧ n < l ^ 3 ∧ l ^ 5 ≤ n ^ 2 ∧ l ∣ n - q
    let a := (Y + s) / 2 + 1
    let b₀ := 3 * Y / 4
    let c := Y / 4 + s
    let d := Y / 2
    let badP := (Ioc ⌊(Y : ℝ) ^ (1 / 3 : ℝ)⌋₊ ⌊(Y : ℝ) ^ (1 / 3 : ℝ) * (1 + 1 / (M : ℝ))⌋₊).filter Nat.Prime
    let badL := (Ioc ⌊(Y : ℝ) ^ (2 / 5 : ℝ)⌋₊ ⌊(Y : ℝ) ^ (2 / 5 : ℝ) * (1 + 1 / (M : ℝ))⌋₊).filter Nat.Prime
    |(if n < 2 * q ∧ 4 * q ≤ 3 * n ∧ rough n (n - q) then
        (if ¬ (n - q).Prime then (1 : ℝ) else 0) - (if hit n q then (1 : ℝ) else 0) / kappa
      else 0) - (if q ∈ Ioc a b₀ ∧ n - q ∈ Ioc c d then fSub Y (n - q) else 0)| ≤
      8 * ((if ∃ p : ℕ, p.Prime ∧ n - q = p * p then (1 : ℝ) else 0) +
           (if ∃ p ∈ badP, p ∣ n - q then (1 : ℝ) else 0) +
           (if ∃ l ∈ badL, l ∣ n - q then (1 : ℝ) else 0) +
           (if q ∈ Ioc (Y / 2) a ∧ isD Y (n - q) then (1 : ℝ) else 0) +
           (if q ∈ Ioc b₀ (3 * (Y + s) / 4) ∧ isD Y (n - q) then (1 : ℝ) else 0) +
           (if n - q ∈ Ioc (Y / 4 - 1) c ∧ isD Y (n - q) then (1 : ℝ) else 0) +
           (if n - q ∈ Ioc d ((Y + s) / 2) ∧ isD Y (n - q) then (1 : ℝ) else 0)) := by
  classical
  dsimp only
  let rough := fun n x : ℕ => ∀ p ∈ Icc 2 n, p.Prime → p ^ 3 ≤ n → ¬ p ∣ x
  let hit := fun n q : ℕ => ∃ l ∈ Icc 2 n, l.Prime ∧ n < l ^ 3 ∧ l ^ 5 ≤ n ^ 2 ∧ l ∣ n - q
  set a := (Y + s) / 2 + 1
  set b₀ := 3 * Y / 4
  set c := Y / 4 + s
  set d := Y / 2
  set badP := (Ioc ⌊(Y : ℝ) ^ (1 / 3 : ℝ)⌋₊ ⌊(Y : ℝ) ^ (1 / 3 : ℝ) * (1 + 1 / (M : ℝ))⌋₊).filter Nat.Prime
  set badL := (Ioc ⌊(Y : ℝ) ^ (2 / 5 : ℝ)⌋₊ ⌊(Y : ℝ) ^ (2 / 5 : ℝ) * (1 + 1 / (M : ℝ))⌋₊).filter Nat.Prime
  have hY_pos : (0 : ℝ) < Y := by positivity
  have hqlo : Y / 2 < q := (mem_Ioc.mp (mem_filter.mp hq).1).1
  have hqhi : q ≤ Y := (mem_Ioc.mp (mem_filter.mp hq).1).2
  have hbadP_iff : ∀ p : ℕ, p.Prime → Y < p ^ 3 → p ^ 3 ≤ Y + s → p ∈ badP := by
    intro p hp h1 h2
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_, ?_⟩, hp⟩
    · refine (Nat.floor_lt (by positivity)).mpr ?_
      by_contra hc; push Not at hc
      have h3 := pow_le_pow_left₀ (by positivity) hc 3
      rw [← Real.rpow_natCast ((Y : ℝ) ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul hY_pos.le,
        show (1 / 3 : ℝ) * (3 : ℕ) = 1 by norm_num, Real.rpow_one] at h3
      linarith [show (p : ℝ) ^ 3 > (Y : ℝ) by exact_mod_cast h1]
    · refine Nat.le_floor ?_
      have hle : (p : ℝ) ≤ ((Y + Y / M : ℕ) : ℝ) ^ (1 / 3 : ℝ) := by
        have h3 : (p : ℝ) ^ 3 ≤ ((Y + Y / M : ℕ) : ℝ) := by exact_mod_cast (h2.trans (Nat.add_le_add_left hs_le_YM Y))
        have := Real.rpow_le_rpow (by positivity) h3 (by norm_num : (0 : ℝ) ≤ 1 / 3)
        rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          show ((3 : ℕ) : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one] at this
      exact hle.trans (rpow_third_mul_step hM1)
  have hbadL_iff : ∀ l : ℕ, l.Prime → Y ^ 2 < l ^ 5 → l ^ 5 ≤ (Y + s) ^ 2 → l ∈ badL := by
    intro l hl h1 h2
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_, ?_⟩, hl⟩
    · refine (Nat.floor_lt (by positivity)).mpr ?_
      by_contra hc; push Not at hc
      have h5' : (l : ℝ) ^ (5 : ℕ) ≤ (Y : ℝ) ^ (2 : ℕ) :=
        calc (l : ℝ) ^ (5 : ℕ) ≤ ((Y : ℝ) ^ (2 / 5 : ℝ)) ^ (5 : ℕ) := pow_le_pow_left₀ (by positivity) hc 5
          _ = (Y : ℝ) ^ (2 : ℕ) := by
              rw [← Real.rpow_natCast ((Y : ℝ) ^ (2 / 5 : ℝ)) 5, ← Real.rpow_mul hY_pos.le,
                show (2 / 5 : ℝ) * ((5 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have h1R : (Y : ℝ) ^ (2 : ℕ) < (l : ℝ) ^ (5 : ℕ) := by exact_mod_cast h1
      exact lt_irrefl _ (h1R.trans_le h5')
    · refine Nat.le_floor ?_
      have hle : (l : ℝ) ≤ ((Y + Y / M : ℕ) : ℝ) ^ (2 / 5 : ℝ) := by
        have h5 : (l : ℝ) ^ 5 ≤ ((Y + Y / M : ℕ) : ℝ) ^ 2 := by
          exact_mod_cast (h2.trans (Nat.pow_le_pow_left (Nat.add_le_add_left hs_le_YM Y) 2))
        have := Real.rpow_le_rpow (by positivity) h5 (by norm_num : (0 : ℝ) ≤ 1 / 5)
        rwa [← Real.rpow_natCast (l : ℝ) 5, ← Real.rpow_mul (by positivity),
          show ((5 : ℕ) : ℝ) * (1 / 5 : ℝ) = 1 by norm_num, Real.rpow_one,
          ← Real.rpow_natCast ((Y + Y / M : ℕ) : ℝ) 2, ← Real.rpow_mul (by positivity),
          show ((2 : ℕ) : ℝ) * (1 / 5 : ℝ) = 2 / 5 by norm_num] at this
      exact hle.trans (rpow_two_fifths_mul_step hM1)
  have hterm_le4 : ∀ P₁ P₂ : Prop,
      |(if P₁ then (1 : ℝ) else 0) - (if P₂ then (1 : ℝ) else 0) / kappa| ≤ 4 := by
    intro P₁ P₂
    have hk := kappa_pos
    have h1k : 0 < 1 / kappa := div_pos one_pos hk
    have hlt3 : 1 / kappa < 3 := inv_kappa_lt_three
    by_cases h1 : P₁ <;> by_cases h2 : P₂ <;> simp only [h1, h2, ite_true, ite_false]
    · rw [abs_le]; constructor <;> linarith
    · simp only [zero_div, sub_zero, abs_one]; norm_num
    · simp only [zero_sub, abs_neg, abs_of_pos h1k]; linarith
    · simp only [zero_div, sub_zero, abs_zero]; norm_num
  have hdiff8 : |(if n < 2 * q ∧ 4 * q ≤ 3 * n ∧ rough n (n - q) then
        (if ¬ (n - q).Prime then (1 : ℝ) else 0) - (if hit n q then (1 : ℝ) else 0) / kappa else 0) -
        (if q ∈ Ioc a b₀ ∧ n - q ∈ Ioc c d then fSub Y (n - q) else 0)| ≤ 8 := by
    have h1 : |(if n < 2 * q ∧ 4 * q ≤ 3 * n ∧ rough n (n - q) then
        (if ¬ (n - q).Prime then (1 : ℝ) else 0) - (if hit n q then (1 : ℝ) else 0) / kappa else 0)| ≤ 4 := by
      by_cases hc : n < 2 * q ∧ 4 * q ≤ 3 * n ∧ rough n (n - q)
      · rw [ite_eq_left hc]; convert hterm_le4 (¬ (n - q).Prime) (hit n q)
      · rw [ite_eq_right hc, abs_zero]; norm_num
    have h2 : |(if q ∈ Ioc a b₀ ∧ n - q ∈ Ioc c d then fSub Y (n - q) else 0)| ≤ 4 := by
      by_cases hc : q ∈ Ioc a b₀ ∧ n - q ∈ Ioc c d
      · rw [ite_eq_left hc]; exact (abs_fSub_le Y (n - q)).trans one_add_inv_kappa_le_four
      · rw [ite_eq_right hc, abs_zero]; norm_num
    exact (abs_sub _ _).trans (by linarith)
  have hite_nn : ∀ (P : Prop) [Decidable P], (0 : ℝ) ≤ if P then 1 else 0 := fun _ _ => by split_ifs <;> norm_num
  have hpos_slot : ∀ a1 a2 a3 a4 a5 a6 a7 : ℝ,
      0 ≤ a1 → 0 ≤ a2 → 0 ≤ a3 → 0 ≤ a4 → 0 ≤ a5 → 0 ≤ a6 → 0 ≤ a7 →
      (a1 = 1 ∨ a2 = 1 ∨ a3 = 1 ∨ a4 = 1 ∨ a5 = 1 ∨ a6 = 1 ∨ a7 = 1) →
      8 ≤ 8 * (a1 + a2 + a3 + a4 + a5 + a6 + a7) := by
    intro a1 a2 a3 a4 a5 a6 a7 h1 h2 h3 h4 h5 h6 h7 hor
    rcases hor with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> linarith
  by_cases hsq : ∃ p : ℕ, p.Prime ∧ n - q = p * p
  · refine hdiff8.trans ?_
    exact hpos_slot _ _ _ _ _ _ _ (hite_nn _) (hite_nn _) (hite_nn _)
      (hite_nn _) (hite_nn _) (hite_nn _) (hite_nn _) (Or.inl (by simp [hsq]))
  · by_cases hbp : ∃ p ∈ badP, p ∣ n - q
    · refine hdiff8.trans ?_
      exact hpos_slot _ _ _ _ _ _ _ (hite_nn _) (hite_nn _) (hite_nn _)
        (hite_nn _) (hite_nn _) (hite_nn _) (hite_nn _) (Or.inr (Or.inl (by simp [hbp])))
    · by_cases hbl : ∃ l ∈ badL, l ∣ n - q
      · refine hdiff8.trans ?_
        exact hpos_slot _ _ _ _ _ _ _ (hite_nn _) (hite_nn _) (hite_nn _)
          (hite_nn _) (hite_nn _) (hite_nn _) (hite_nn _) (Or.inr (Or.inr (Or.inl (by simp [hbl]))))
      · by_cases hrec : q ∈ Ioc a b₀ ∧ n - q ∈ Ioc c d
        · have hin : n < 2 * q ∧ 4 * q ≤ 3 * n := by
            have := (mem_Ioc.mp hrec.1).1; have := (mem_Ioc.mp hrec.1).2; omega
          have hrough_iff : rough n (n - q) ↔ rough Y (n - q) := by
            constructor
            · intro h p hp hpp hp3; exact h p (mem_Icc.mpr ⟨(mem_Icc.mp hp).1, (mem_Icc.mp hp).2.trans hnlo⟩) hpp (hp3.trans hnlo)
            · intro h p hp hpp hp3 hdvd
              by_cases hle : p ^ 3 ≤ Y
              · exact h p (mem_Icc.mpr ⟨hpp.two_le, by
                  have h1 : p ≤ p ^ 3 := Nat.le_self_pow (by norm_num : 3 ≠ 0) p
                  omega⟩) hpp hle hdvd
              · exact hbp ⟨p, hbadP_iff p hpp (by omega) (hp3.trans hnhi.le), hdvd⟩
          have hD_iff : (rough Y (n - q) ∧ ¬ (n - q).Prime) ↔ isD Y (n - q) := by
            constructor
            · rintro ⟨hr, hnp⟩
              exact rough_nonprime_decomp (by omega) le_rfl (by have := (mem_Ioc.mp hrec.2).1; omega) (by have := (mem_Ioc.mp hrec.2).2; omega) hr hnp hsq
            · rintro ⟨p₁, p₂, hp₁, hp₂, hp1Y, hp12, heq⟩
              refine ⟨?_, ?_⟩
              · intro p _ hpp hp3 hdvd
                rw [heq] at hdvd
                rcases hpp.dvd_mul.mp hdvd with h1 | h2
                · have hpeq := (Nat.prime_dvd_prime_iff_eq hpp hp₁).mp h1
                  rw [hpeq] at hp3; omega
                · have hpeq := (Nat.prime_dvd_prime_iff_eq hpp hp₂).mp h2
                  rw [hpeq] at hp3
                  have : p₁ ^ 3 ≤ p₂ ^ 3 := Nat.pow_le_pow_left hp12.le 3; omega
              · rw [heq]; intro hpr
                rcases Nat.prime_mul_iff.mp hpr with ⟨_, h1⟩ | ⟨_, h1⟩
                · exact hp₂.ne_one h1
                · exact hp₁.ne_one h1
          have hT_iff : (rough Y (n - q) ∧ hit n q) ↔ isT Y (n - q) := by
            constructor
            · rintro ⟨hr, l, hlI, hlp, hl3, hl5, hdvd⟩
              have hnp : ¬ (n - q).Prime := by
                intro hp
                have := (Nat.prime_dvd_prime_iff_eq hlp hp).mp hdvd; subst this
                have hl_ge : n ≤ 4 * (n - q) := by omega
                have h5le : n ^ 5 ≤ 1024 * n ^ 2 :=
                  calc n ^ 5 ≤ (4 * (n - q)) ^ 5 := Nat.pow_le_pow_left hl_ge 5
                    _ = 1024 * (n - q) ^ 5 := by ring
                    _ ≤ 1024 * n ^ 2 := Nat.mul_le_mul_left 1024 hl5
                have h3le : n ^ 3 ≤ 1024 := Nat.le_of_mul_le_mul_left
                  (by rw [← pow_add, show 2 + 3 = 5 by norm_num, mul_comm (n ^ 2) 1024]; exact h5le)
                  (Nat.pow_pos (by omega : 0 < n))
                have h3ge : 1025 ≤ n ^ 3 := (show 1025 ≤ n by omega).trans (Nat.le_self_pow (by norm_num : 3 ≠ 0) n)
                omega
              obtain ⟨p₁, p₂, hp₁, hp₂, hp1Y, hp12, heq⟩ :=
                rough_nonprime_decomp (by omega) le_rfl (by have := (mem_Ioc.mp hrec.2).1; omega) (by have := (mem_Ioc.mp hrec.2).2; omega) hr hnp hsq
              rw [heq] at hdvd
              have hp1_le_l : p₁ ≤ l := by
                rcases hlp.dvd_mul.mp hdvd with h1 | h2
                · rw [(Nat.prime_dvd_prime_iff_eq hlp hp₁).mp h1]
                · rw [(Nat.prime_dvd_prime_iff_eq hlp hp₂).mp h2]; exact hp12.le
              have hp1_5_le : p₁ ^ 5 ≤ Y ^ 2 := by
                by_contra hc; push Not at hc
                have hle_n2 : p₁ ^ 5 ≤ (Y + s) ^ 2 :=
                  (Nat.pow_le_pow_left hp1_le_l 5).trans (hl5.trans (Nat.pow_le_pow_left hnhi.le 2))
                exact hbl ⟨p₁, hbadL_iff p₁ hp₁ hc hle_n2, by rw [heq]; exact dvd_mul_right _ _⟩
              exact ⟨p₁, p₂, hp₁, hp₂, hp1Y, hp1_5_le, hp12, heq⟩
            · rintro ⟨p₁, p₂, hp₁, hp₂, hp1Y, hp15, hp12, heq⟩
              have hd : isD Y (n - q) := ⟨p₁, p₂, hp₁, hp₂, hp1Y, hp12, heq⟩
              have hr : rough Y (n - q) := (hD_iff.mpr hd).1
              have hp13_n : n < p₁ ^ 3 := by
                by_contra hc; push Not at hc
                exact hbp ⟨p₁, hbadP_iff p₁ hp₁ hp1Y (hc.trans hnhi.le), by rw [heq]; exact dvd_mul_right _ _⟩
              exact ⟨hr, p₁, mem_Icc.mpr ⟨hp₁.two_le, by
                have : p₁ < p₁ * p₂ := lt_mul_of_one_lt_right hp₁.pos hp₂.one_lt
                omega⟩, hp₁, hp13_n, hp15.trans (Nat.pow_le_pow_left hnlo 2), by rw [heq]; exact dvd_mul_right _ _⟩
          have heq_zero : (if n < 2 * q ∧ 4 * q ≤ 3 * n ∧ rough n (n - q) then
              (if ¬ (n - q).Prime then (1 : ℝ) else 0) - (if hit n q then (1 : ℝ) else 0) / kappa else 0) =
              (if q ∈ Ioc a b₀ ∧ n - q ∈ Ioc c d then fSub Y (n - q) else 0) := by
            rw [ite_eq_left hrec]
            by_cases hr : rough Y (n - q)
            · rw [ite_eq_left ⟨hin.1, hin.2, hrough_iff.mpr hr⟩]
              unfold fSub
              have h1 : (¬ (n - q).Prime) ↔ isD Y (n - q) := by
                rw [← hD_iff]; exact ⟨fun h => ⟨hr, h⟩, fun h => h.2⟩
              have h2 : hit n q ↔ isT Y (n - q) := by
                rw [← hT_iff]; exact ⟨fun h => ⟨hr, h⟩, fun h => h.2⟩
              simp only [h1, h2]
            · have hnot : ¬ (n < 2 * q ∧ 4 * q ≤ 3 * n ∧ rough n (n - q)) := fun hc => hr (hrough_iff.mp hc.2.2)
              rw [ite_eq_right hnot]
              unfold fSub
              have h1 : ¬ isD Y (n - q) := fun hd => hr (hD_iff.mpr hd).1
              have h2 : ¬ isT Y (n - q) := fun ht => hr (hT_iff.mpr ht).1
              rw [ite_eq_right h1, ite_eq_right h2, zero_div, sub_zero]
          rw [heq_zero, sub_self, abs_zero]
          refine mul_nonneg (by norm_num) ?_
          repeat first | apply add_nonneg | exact hite_nn _
        · rw [ite_eq_right hrec, sub_zero]
          by_cases horig : n < 2 * q ∧ 4 * q ≤ 3 * n ∧ rough n (n - q)
          · rw [ite_eq_left horig]
            by_cases hnp : (n - q).Prime
            · have hnhit : ¬ hit n q := by
                rintro ⟨l, _, hlp, _, hl5, hdvd⟩
                have hl_eq := (Nat.prime_dvd_prime_iff_eq hlp hnp).mp hdvd
                rw [hl_eq] at hl5
                have hl_ge : n ≤ 4 * (n - q) := by omega
                have h5le : n ^ 5 ≤ 1024 * n ^ 2 :=
                  calc n ^ 5 ≤ (4 * (n - q)) ^ 5 := Nat.pow_le_pow_left hl_ge 5
                    _ = 1024 * (n - q) ^ 5 := by ring
                    _ ≤ 1024 * n ^ 2 := Nat.mul_le_mul_left 1024 hl5
                have h3le : n ^ 3 ≤ 1024 := Nat.le_of_mul_le_mul_left
                  (by rw [← pow_add, show 2 + 3 = 5 by norm_num, mul_comm (n ^ 2) 1024]; exact h5le)
                  (Nat.pow_pos (by omega : 0 < n))
                have h3ge : 1025 ≤ n ^ 3 := (show 1025 ≤ n by omega).trans (Nat.le_self_pow (by norm_num : 3 ≠ 0) n)
                omega
              rw [ite_eq_right (not_not.mpr hnp), ite_eq_right hnhit, zero_div, sub_zero, abs_zero]
              refine mul_nonneg (by norm_num) ?_
              repeat first | apply add_nonneg | exact hite_nn _
            · have hisd : isD Y (n - q) :=
                rough_nonprime_decomp (by omega) hnlo (by omega) (by omega) horig.2.2 hnp hsq
              have hbdry : q ∈ Ioc (Y / 2) a ∨ q ∈ Ioc b₀ (3 * (Y + s) / 4) ∨
                  n - q ∈ Ioc (Y / 4 - 1) c ∨ n - q ∈ Ioc d ((Y + s) / 2) := by
                simp only [mem_Ioc, not_and_or, not_lt, not_le] at hrec ⊢
                rcases hrec with (h1 | h2) | (h3 | h4)
                · exact Or.inl ⟨hqlo, h1⟩
                · exact Or.inr (Or.inl ⟨h2, by omega⟩)
                · exact Or.inr (Or.inr (Or.inl ⟨by omega, h3⟩))
                · exact Or.inr (Or.inr (Or.inr ⟨h4, by omega⟩))
              have hle4 : |(if ¬ (n - q).Prime then (1 : ℝ) else 0) - (if hit n q then (1 : ℝ) else 0) / kappa| ≤ 4 := by
                convert hterm_le4 (¬ (n - q).Prime) (hit n q)
              have hle8 : |(if ¬ (n - q).Prime then (1 : ℝ) else 0) - (if hit n q then (1 : ℝ) else 0) / kappa| ≤ 8 :=
                hle4.trans (by norm_num)
              refine (by convert hle8 using 2 : _ ≤ (8 : ℝ)).trans ?_
              rcases hbdry with h1 | h2 | h3 | h4
              · exact hpos_slot _ _ _ _ _ _ _ (hite_nn _) (hite_nn _) (hite_nn _)
                  (hite_nn _) (hite_nn _) (hite_nn _) (hite_nn _) (Or.inr (Or.inr (Or.inr (Or.inl (ite_eq_left ⟨h1, hisd⟩)))))
              · exact hpos_slot _ _ _ _ _ _ _ (hite_nn _) (hite_nn _) (hite_nn _)
                  (hite_nn _) (hite_nn _) (hite_nn _) (hite_nn _) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ite_eq_left ⟨h2, hisd⟩))))))
              · exact hpos_slot _ _ _ _ _ _ _ (hite_nn _) (hite_nn _) (hite_nn _)
                  (hite_nn _) (hite_nn _) (hite_nn _) (hite_nn _) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ite_eq_left ⟨h3, hisd⟩)))))))
              · exact hpos_slot _ _ _ _ _ _ _ (hite_nn _) (hite_nn _) (hite_nn _)
                  (hite_nn _) (hite_nn _) (hite_nn _) (hite_nn _) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (ite_eq_left ⟨h4, hisd⟩)))))))
          · rw [ite_eq_right horig, abs_zero]
            refine mul_nonneg (by norm_num) ?_
            repeat first | apply add_nonneg | exact hite_nn _

private lemma pf10_pointwise_err {Y s M : ℕ} (hM1 : 1 ≤ M)
    (hY1025 : 1025 ≤ Y) (h100s : 100 * s ≤ Y) (hs_le_YM : s ≤ Y / M)
    {n : ℕ} (hn : n ∈ (Ico Y (Y + s)).filter Even) :
    let rough := fun n x : ℕ => ∀ p ∈ Icc 2 n, p.Prime → p ^ 3 ≤ n → ¬ p ∣ x
    let R := fun n : ℕ => (range n).filter fun q => n < 2 * q ∧ 4 * q ≤ 3 * n ∧ q.Prime ∧ rough n (n - q)
    let hit := fun n q : ℕ => ∃ l ∈ Icc 2 n, l.Prime ∧ n < l ^ 3 ∧ l ^ 5 ≤ n ^ 2 ∧ l ∣ n - q
    let T := fun n => ((R n).filter (hit n)).card
    let D := fun n => ((R n).filter fun q => ¬ (n - q).Prime).card
    let a := (Y + s) / 2 + 1
    let b₀ := 3 * Y / 4
    let c := Y / 4 + s
    let d := Y / 2
    let rectSum := ∑ q ∈ Ioc a b₀, (if q.Prime then (1 : ℝ) else 0) *
      (if n - q ∈ Ioc c d then fSub Y (n - q) else 0)
    let badP := (Ioc ⌊(Y : ℝ) ^ (1 / 3 : ℝ)⌋₊ ⌊(Y : ℝ) ^ (1 / 3 : ℝ) * (1 + 1 / (M : ℝ))⌋₊).filter Nat.Prime
    let badL := (Ioc ⌊(Y : ℝ) ^ (2 / 5 : ℝ)⌋₊ ⌊(Y : ℝ) ^ (2 / 5 : ℝ) * (1 + 1 / (M : ℝ))⌋₊).filter Nat.Prime
    let qAll := (Ioc (Y / 2) Y).filter Nat.Prime
    |(D n : ℝ) - (T n : ℝ) / kappa - rectSum| ≤
      8 * ((∑ q ∈ qAll, if ∃ p : ℕ, p.Prime ∧ n - q = p * p then (1 : ℝ) else 0) +
           (∑ q ∈ qAll, if ∃ p ∈ badP, p ∣ n - q then (1 : ℝ) else 0) +
           (∑ q ∈ qAll, if ∃ l ∈ badL, l ∣ n - q then (1 : ℝ) else 0) +
           (∑ q ∈ (Ioc (Y / 2) a).filter Nat.Prime, if isD Y (n - q) then (1 : ℝ) else 0) +
           (∑ q ∈ (Ioc b₀ (3 * (Y + s) / 4)).filter Nat.Prime, if isD Y (n - q) then (1 : ℝ) else 0) +
           (∑ q ∈ qAll, if n - q ∈ Ioc (Y / 4 - 1) c ∧ isD Y (n - q) then (1 : ℝ) else 0) +
           (∑ q ∈ qAll, if n - q ∈ Ioc d ((Y + s) / 2) ∧ isD Y (n - q) then (1 : ℝ) else 0)) := by
  classical
  dsimp only
  let rough := fun n x : ℕ => ∀ p ∈ Icc 2 n, p.Prime → p ^ 3 ≤ n → ¬ p ∣ x
  let R := fun n : ℕ => (range n).filter fun q => n < 2 * q ∧ 4 * q ≤ 3 * n ∧ q.Prime ∧ rough n (n - q)
  let hit := fun n q : ℕ => ∃ l ∈ Icc 2 n, l.Prime ∧ n < l ^ 3 ∧ l ^ 5 ≤ n ^ 2 ∧ l ∣ n - q
  let T := fun n => ((R n).filter (hit n)).card
  let D := fun n => ((R n).filter fun q => ¬ (n - q).Prime).card
  set a := (Y + s) / 2 + 1
  set b₀ := 3 * Y / 4
  set c := Y / 4 + s
  set d := Y / 2
  set rectSum := ∑ q ∈ Ioc a b₀, (if q.Prime then (1 : ℝ) else 0) *
    (if n - q ∈ Ioc c d then fSub Y (n - q) else 0)
  set badP := (Ioc ⌊(Y : ℝ) ^ (1 / 3 : ℝ)⌋₊ ⌊(Y : ℝ) ^ (1 / 3 : ℝ) * (1 + 1 / (M : ℝ))⌋₊).filter Nat.Prime
  set badL := (Ioc ⌊(Y : ℝ) ^ (2 / 5 : ℝ)⌋₊ ⌊(Y : ℝ) ^ (2 / 5 : ℝ) * (1 + 1 / (M : ℝ))⌋₊).filter Nat.Prime
  set qAll := (Ioc (Y / 2) Y).filter Nat.Prime
  have hY_pos : (0 : ℝ) < Y := by positivity
  have hnlo : Y ≤ n := (mem_Ico.mp (mem_filter.mp hn).1).1
  have hnhi : n < Y + s := (mem_Ico.mp (mem_filter.mp hn).1).2
  have hR_sub : R n ⊆ qAll := fun q hq => by
    rcases mem_filter.mp hq with ⟨hqn, h1, h2, hqp, _⟩
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, hqp⟩
  have hDT_eq : (D n : ℝ) - (T n : ℝ) / kappa =
      ∑ q ∈ qAll, if n < 2 * q ∧ 4 * q ≤ 3 * n ∧ rough n (n - q) then
        (if ¬ (n - q).Prime then (1 : ℝ) else 0) - (if hit n q then (1 : ℝ) else 0) / kappa
      else 0 := by
    have hD_sum : (D n : ℝ) = ∑ q ∈ qAll,
        if n < 2 * q ∧ 4 * q ≤ 3 * n ∧ rough n (n - q) then
          (if ¬ (n - q).Prime then (1 : ℝ) else 0) else 0 := by
      have hD_cast : (D n : ℝ) = ∑ q ∈ R n, if ¬ (n - q).Prime then (1 : ℝ) else 0 := by
        dsimp only [D]; rw [← sum_boole]
      rw [hD_cast, ← sum_subset hR_sub]
      · refine sum_congr rfl fun q hq => ?_
        rcases (mem_filter.mp hq).2 with ⟨h1, h2, _, h3⟩
        simp [h1, h2, h3]
      · intro q hq hnot
        have hqn := (mem_Ioc.mp (mem_filter.mp hq).1).2
        have hnotc : ¬ (n < 2 * q ∧ 4 * q ≤ 3 * n ∧ rough n (n - q)) :=
          fun ⟨h1, h2, h3⟩ => hnot (mem_filter.mpr ⟨mem_range.mpr (by omega), h1, h2, (mem_filter.mp hq).2, h3⟩)
        simp [hnotc]
    have hT_sum : (T n : ℝ) = ∑ q ∈ qAll,
        if n < 2 * q ∧ 4 * q ≤ 3 * n ∧ rough n (n - q) then
          (if hit n q then (1 : ℝ) else 0) else 0 := by
      have hT_cast : (T n : ℝ) = ∑ q ∈ R n, if hit n q then (1 : ℝ) else 0 := by
        dsimp only [T]; rw [← sum_boole]
      rw [hT_cast, ← sum_subset hR_sub]
      · refine sum_congr rfl fun q hq => ?_
        rcases (mem_filter.mp hq).2 with ⟨h1, h2, _, h3⟩
        simp [h1, h2, h3]
      · intro q hq hnot
        have hqn := (mem_Ioc.mp (mem_filter.mp hq).1).2
        have hnotc : ¬ (n < 2 * q ∧ 4 * q ≤ 3 * n ∧ rough n (n - q)) :=
          fun ⟨h1, h2, h3⟩ => hnot (mem_filter.mpr ⟨mem_range.mpr (by omega), h1, h2, (mem_filter.mp hq).2, h3⟩)
        simp [hnotc]
    rw [hD_sum, hT_sum, sum_div, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by split_ifs <;> ring
  have hrect_eq : rectSum =
      ∑ q ∈ qAll, if q ∈ Ioc a b₀ ∧ n - q ∈ Ioc c d then fSub Y (n - q) else 0 := by
    dsimp only [rectSum]
    have hsub_q : (Ioc a b₀).filter Nat.Prime ⊆ qAll := fun q hq =>
      mem_filter.mpr ⟨mem_Ioc.mpr ⟨by have := (mem_Ioc.mp (mem_filter.mp hq).1).1; omega,
        by have := (mem_Ioc.mp (mem_filter.mp hq).1).2; omega⟩, (mem_filter.mp hq).2⟩
    calc
      ∑ q ∈ Ioc a b₀, (if q.Prime then (1 : ℝ) else 0) * (if n - q ∈ Ioc c d then fSub Y (n - q) else 0)
        = ∑ q ∈ (Ioc a b₀).filter Nat.Prime, if n - q ∈ Ioc c d then fSub Y (n - q) else 0 := by
            rw [sum_filter]; exact sum_congr rfl fun _ _ => by split_ifs <;> ring
      _ = ∑ q ∈ qAll, if q ∈ Ioc a b₀ ∧ n - q ∈ Ioc c d then fSub Y (n - q) else 0 := by
            rw [← sum_subset hsub_q]
            · exact sum_congr rfl fun q hq => by simp [(mem_filter.mp hq).1]
            · intro q hq hnot
              have : q ∉ Ioc a b₀ := fun hm => hnot (mem_filter.mpr ⟨hm, (mem_filter.mp hq).2⟩)
              simp [this]
  have hq1_sub : (Ioc (Y / 2) a).filter Nat.Prime ⊆ qAll :=
    filter_subset_filter Nat.Prime fun q hq => mem_Ioc.mpr ⟨(mem_Ioc.mp hq).1, by have := (mem_Ioc.mp hq).2; omega⟩
  have hq2_sub : (Ioc b₀ (3 * (Y + s) / 4)).filter Nat.Prime ⊆ qAll :=
    filter_subset_filter Nat.Prime fun q hq => mem_Ioc.mpr ⟨by have := (mem_Ioc.mp hq).1; omega, by have := (mem_Ioc.mp hq).2; omega⟩
  have hrw1 : (∑ q ∈ (Ioc (Y / 2) a).filter Nat.Prime, if isD Y (n - q) then (1 : ℝ) else 0) =
      ∑ q ∈ qAll, if q ∈ Ioc (Y / 2) a ∧ isD Y (n - q) then (1 : ℝ) else 0 := by
    rw [← sum_subset hq1_sub]
    · exact sum_congr rfl fun q hq => by simp [(mem_Ioc.mp (mem_filter.mp hq).1)]
    · intro q hq hnot
      have : q ∉ Ioc (Y / 2) a := fun hm => hnot (mem_filter.mpr ⟨hm, (mem_filter.mp hq).2⟩)
      simp [this]
  have hrw2 : (∑ q ∈ (Ioc b₀ (3 * (Y + s) / 4)).filter Nat.Prime, if isD Y (n - q) then (1 : ℝ) else 0) =
      ∑ q ∈ qAll, if q ∈ Ioc b₀ (3 * (Y + s) / 4) ∧ isD Y (n - q) then (1 : ℝ) else 0 := by
    rw [← sum_subset hq2_sub]
    · exact sum_congr rfl fun q hq => by simp [(mem_Ioc.mp (mem_filter.mp hq).1)]
    · intro q hq hnot
      have : q ∉ Ioc b₀ (3 * (Y + s) / 4) := fun hm => hnot (mem_filter.mpr ⟨hm, (mem_filter.mp hq).2⟩)
      simp [this]
  rw [hDT_eq, hrect_eq, hrw1, hrw2, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp only [← sum_add_distrib, mul_sum]
  exact sum_le_sum fun q hq => pf10_pointwise_q hM1 hY1025 h100s hs_le_YM hnlo hnhi hq

private lemma pf10_sq_le {Y s M : ℕ} (hY1025 : 1025 ≤ Y) (hY_M4 : (100 * M) ^ 4 ≤ Y)
    (h100s : 100 * s ≤ Y) (hM100 : 100 ≤ M) :
    (∑ n ∈ (Ico Y (Y + s)).filter Even,
      ∑ q ∈ (Ioc (Y / 2) Y).filter Nat.Prime,
        if ∃ p : ℕ, p.Prime ∧ n - q = p * p then (1 : ℝ) else 0) ≤
      (s : ℝ) * (Y : ℝ) / ((M : ℝ) * (Real.log (Y : ℝ)) ^ 2) := by
  classical
  set I := (Ico Y (Y + s)).filter Even
  set qAll := (Ioc (Y / 2) Y).filter Nat.Prime
  have hY_pos : (0 : ℝ) < Y := by positivity
  have hlogY_pos : 0 < Real.log (Y : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
  have hlog_le_rpow : ∀ (x α : ℝ), 0 < x → 0 < α → Real.log x ≤ x ^ α / α := fun x α hx hα => by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx α)
    rw [Real.log_rpow hx] at h1
    exact (le_div_iff₀ hα).mpr (by linarith)
  have hper : ∀ n ∈ I, (∑ q ∈ qAll, if ∃ p : ℕ, p.Prime ∧ n - q = p * p then (1 : ℝ) else 0) ≤
      2 * Real.sqrt (Y : ℝ) := by
    intro n hn
    have hnhi : n < Y + s := (mem_Ico.mp (mem_filter.mp hn).1).2
    rw [sum_boole]
    have hsub : qAll.filter (fun q => ∃ p : ℕ, p.Prime ∧ n - q = p * p) ⊆
        (range (⌊Real.sqrt (2 * (Y : ℝ))⌋₊ + 1)).image (fun p => n - p * p) := by
      intro q hq
      rcases mem_filter.mp hq with ⟨hqA, p, _, hp_eq⟩
      have hqn : q ≤ n := by have := (mem_Ioc.mp (mem_filter.mp hqA).1).2; have := (mem_Ico.mp (mem_filter.mp hn).1).1; omega
      refine mem_image.mpr ⟨p, mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ?_)), by omega⟩
      rw [Real.le_sqrt (by positivity) (by positivity)]
      show (p : ℝ) ^ 2 ≤ 2 * (Y : ℝ)
      rw [sq]; exact_mod_cast (show p * p ≤ 2 * Y by omega)
    calc
      ((qAll.filter (fun q => ∃ p : ℕ, p.Prime ∧ n - q = p * p)).card : ℝ)
        ≤ (((range (⌊Real.sqrt (2 * (Y : ℝ))⌋₊ + 1)).image (fun p => n - p * p)).card : ℝ) := by
            exact_mod_cast card_le_card hsub
      _ ≤ (⌊Real.sqrt (2 * (Y : ℝ))⌋₊ : ℝ) + 1 := by
            have hci := (card_image_le (s := range (⌊Real.sqrt (2 * (Y : ℝ))⌋₊ + 1)) (f := fun p => n - p * p)).trans
              (by simp : (range (⌊Real.sqrt (2 * (Y : ℝ))⌋₊ + 1)).card ≤ ⌊Real.sqrt (2 * (Y : ℝ))⌋₊ + 1)
            exact_mod_cast hci
      _ ≤ Real.sqrt (2 * (Y : ℝ)) + 1 := by linarith [Nat.floor_le (by positivity : 0 ≤ Real.sqrt (2 * (Y : ℝ)))]
      _ ≤ 2 * Real.sqrt (Y : ℝ) := by
            have h2 : Real.sqrt (2 * (Y : ℝ)) ≤ 3 / 2 * Real.sqrt (Y : ℝ) := by
              rw [Real.sqrt_mul (by norm_num)]
              have : Real.sqrt 2 ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
              nlinarith [Real.sqrt_nonneg (Y : ℝ)]
            have h1 : (2 : ℝ) ≤ Real.sqrt (Y : ℝ) := by
              rw [Real.le_sqrt (by norm_num) hY_pos.le]; exact_mod_cast (show 4 ≤ Y by omega)
            linarith
  have hcardI : (I.card : ℝ) ≤ (s : ℝ) := by
    have hci := (card_filter_le (Ico Y (Y + s)) Even).trans (by simp : (Ico Y (Y + s)).card ≤ s)
    exact_mod_cast hci
  have h2sqrt : 2 * Real.sqrt (Y : ℝ) ≤ (Y : ℝ) / ((M : ℝ) * (Real.log (Y : ℝ)) ^ 2) := by
    have hM_pos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
    rw [le_div_iff₀ (by positivity)]
    have hl : Real.log (Y : ℝ) ≤ 16 * (Y : ℝ) ^ (1 / 16 : ℝ) := by
      have := hlog_le_rpow (Y : ℝ) (1 / 16) hY_pos (by norm_num); linarith
    have hlsq : (Real.log (Y : ℝ)) ^ 2 ≤ 256 * (Y : ℝ) ^ (1 / 8 : ℝ) := by
      have h1 := pow_le_pow_left₀ hlogY_pos.le hl 2
      have h2 : (16 * (Y : ℝ) ^ (1 / 16 : ℝ)) ^ (2 : ℕ) = 256 * (Y : ℝ) ^ (1 / 8 : ℝ) := by
        rw [mul_pow, ← Real.rpow_natCast ((Y : ℝ) ^ (1 / 16 : ℝ)) 2, ← Real.rpow_mul hY_pos.le,
          show (1 / 16 : ℝ) * ((2 : ℕ) : ℝ) = 1 / 8 by norm_num]; norm_num
      exact h1.trans_eq h2
    have hM_le : (M : ℝ) ≤ (Y : ℝ) ^ (1 / 4 : ℝ) / 100 := by
      have h4 : (100 * (M : ℝ)) ^ (4 : ℕ) ≤ (Y : ℝ) := by exact_mod_cast hY_M4
      have h1 := Real.rpow_le_rpow (by positivity) h4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← Real.rpow_natCast (100 * (M : ℝ)) 4, ← Real.rpow_mul (by positivity),
        show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at h1
      linarith
    have hY18_ge : (100 : ℝ) ≤ (Y : ℝ) ^ (1 / 8 : ℝ) := by
      have hbig : (100 : ℝ) ^ (8 : ℕ) ≤ (Y : ℝ) := by
        have hnat : 100 ^ 8 ≤ Y :=
          (calc 100 ^ 8 = (100 * 100) ^ 4 := by ring
            _ ≤ (100 * M) ^ 4 := Nat.pow_le_pow_left (Nat.mul_le_mul_left 100 hM100) 4).trans hY_M4
        exact_mod_cast hnat
      have h1 := Real.rpow_le_rpow (by positivity) hbig (by norm_num : (0 : ℝ) ≤ 1 / 8)
      rwa [← Real.rpow_natCast (100 : ℝ) 8, ← Real.rpow_mul (by positivity),
        show ((8 : ℕ) : ℝ) * (1 / 8 : ℝ) = 1 by norm_num, Real.rpow_one] at h1
    have hmul : (Y : ℝ) ^ (1 / 4 : ℝ) * (Y : ℝ) ^ (1 / 8 : ℝ) * Real.sqrt (Y : ℝ) * (Y : ℝ) ^ (1 / 8 : ℝ) = (Y : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hY_pos, ← Real.rpow_add hY_pos, ← Real.rpow_add hY_pos]; norm_num
    calc
      2 * Real.sqrt (Y : ℝ) * ((M : ℝ) * (Real.log (Y : ℝ)) ^ 2)
        ≤ 2 * Real.sqrt (Y : ℝ) * (((Y : ℝ) ^ (1 / 4 : ℝ) / 100) * (256 * (Y : ℝ) ^ (1 / 8 : ℝ))) := by gcongr
      _ = (512 / 100) * ((Y : ℝ) ^ (1 / 4 : ℝ) * (Y : ℝ) ^ (1 / 8 : ℝ) * Real.sqrt (Y : ℝ)) := by ring
      _ ≤ ((Y : ℝ) ^ (1 / 8 : ℝ)) * ((Y : ℝ) ^ (1 / 4 : ℝ) * (Y : ℝ) ^ (1 / 8 : ℝ) * Real.sqrt (Y : ℝ)) := by
          gcongr; linarith
      _ = (Y : ℝ) ^ (1 / 4 : ℝ) * (Y : ℝ) ^ (1 / 8 : ℝ) * Real.sqrt (Y : ℝ) * (Y : ℝ) ^ (1 / 8 : ℝ) := by ring
      _ = (Y : ℝ) := hmul
  calc
    ∑ n ∈ I, ∑ q ∈ qAll, (if ∃ p : ℕ, p.Prime ∧ n - q = p * p then (1 : ℝ) else 0)
      ≤ ∑ _n ∈ I, 2 * Real.sqrt (Y : ℝ) := sum_le_sum hper
    _ = (I.card : ℝ) * (2 * Real.sqrt (Y : ℝ)) := by simp [nsmul_eq_mul]
    _ ≤ (s : ℝ) * ((Y : ℝ) / ((M : ℝ) * (Real.log (Y : ℝ)) ^ 2)) := by gcongr
    _ = (s : ℝ) * (Y : ℝ) / ((M : ℝ) * (Real.log (Y : ℝ)) ^ 2) := by ring

private lemma pf10_bad_bound {Y s M : ℕ} (hM1 : 1 ≤ M) (hY1025 : 1025 ≤ Y)
    (hY_M4 : (100 * M) ^ 4 ≤ Y) (h100s : 100 * s ≤ Y)
    {U_short : ℝ} (hU_Y13 : U_short ≤ (Y : ℝ) ^ (1 / 3 : ℝ))
    (hshort : ∀ u : ℝ, U_short ≤ u →
      (∑ p ∈ (Ioc ⌊u⌋₊ ⌊u * (1 + 1 / (M : ℝ))⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
        2 / ((M : ℝ) * Real.log u))
    (hqAll_le : (((Ioc (Y / 2) Y).filter Nat.Prime).card : ℝ) ≤ 4 * (Y : ℝ) / Real.log (Y : ℝ))
    (hYM_s_half : (Y : ℝ) / (8 * (M : ℝ)) ≤ (s : ℝ))
    {u : ℝ} (hu_lo : (Y : ℝ) ^ (1 / 3 : ℝ) ≤ u) (hu_hi : u ≤ (Y : ℝ) ^ (2 / 5 : ℝ)) :
    (∑ n ∈ (Ico Y (Y + s)).filter Even,
      ∑ q ∈ (Ioc (Y / 2) Y).filter Nat.Prime,
        if ∃ p ∈ (Ioc ⌊u⌋₊ ⌊u * (1 + 1 / (M : ℝ))⌋₊).filter Nat.Prime, p ∣ n - q then (1 : ℝ) else 0) ≤
      28 * (s : ℝ) * (Y : ℝ) / ((M : ℝ) * (Real.log (Y : ℝ)) ^ 2) := by
  classical
  set I := (Ico Y (Y + s)).filter Even
  set qAll := (Ioc (Y / 2) Y).filter Nat.Prime
  have hY_pos : (0 : ℝ) < Y := by positivity
  have hlogY_pos : 0 < Real.log (Y : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
  have hlog_le_rpow : ∀ (x α : ℝ), 0 < x → 0 < α → Real.log x ≤ x ^ α / α := fun x α hx hα => by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx α)
    rw [Real.log_rpow hx] at h1
    exact (le_div_iff₀ hα).mpr (by linarith)
  have hU_u : U_short ≤ u := hU_Y13.trans hu_lo
  set P := (Ioc ⌊u⌋₊ ⌊u * (1 + 1 / (M : ℝ))⌋₊).filter Nat.Prime
  have hsum_inv : ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ≤ 6 / ((M : ℝ) * Real.log (Y : ℝ)) := by
    have h1 := hshort u hU_u
    have hlog_u : Real.log (Y : ℝ) / 3 ≤ Real.log u := by
      have h1 := Real.log_le_log (Real.rpow_pos_of_pos hY_pos _) hu_lo
      rw [Real.log_rpow hY_pos] at h1
      linarith
    calc
      ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ≤ 2 / ((M : ℝ) * Real.log u) := h1
      _ ≤ 2 / ((M : ℝ) * (Real.log (Y : ℝ) / 3)) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
      _ = 6 / ((M : ℝ) * Real.log (Y : ℝ)) := by ring
  have hP_card : (P.card : ℝ) ≤ (s : ℝ) / ((M : ℝ) * Real.log (Y : ℝ)) := by
    have hP_le : (P.card : ℝ) ≤ 2 * (Y : ℝ) ^ (2 / 5 : ℝ) := by
      have hu_nn : 0 ≤ u := le_trans (Real.rpow_nonneg hY_pos.le _) hu_lo
      have h1 : (P.card : ℝ) ≤ (⌊u * (1 + 1 / (M : ℝ))⌋₊ : ℝ) := by
        have hcf := (card_filter_le (Ioc ⌊u⌋₊ ⌊u * (1 + 1 / (M : ℝ))⌋₊) Nat.Prime).trans
          (by simp : (Ioc ⌊u⌋₊ ⌊u * (1 + 1 / (M : ℝ))⌋₊).card ≤ ⌊u * (1 + 1 / (M : ℝ))⌋₊)
        exact_mod_cast hcf
      have h2 := Nat.floor_le (by positivity : 0 ≤ u * (1 + 1 / (M : ℝ)))
      have h3 : 1 + 1 / (M : ℝ) ≤ 2 := by
        have : (1 : ℝ) / M ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hM1) (by positivity)
        linarith
      calc (P.card : ℝ) ≤ u * (1 + 1 / (M : ℝ)) := h1.trans h2
        _ ≤ (Y : ℝ) ^ (2 / 5 : ℝ) * 2 := mul_le_mul hu_hi h3 (by positivity) (by positivity)
        _ = 2 * (Y : ℝ) ^ (2 / 5 : ℝ) := by ring
    have hbound_s : 2 * (Y : ℝ) ^ (2 / 5 : ℝ) * ((M : ℝ) * Real.log (Y : ℝ)) ≤
        (Y : ℝ) / (8 * (M : ℝ)) := by
      have hl : Real.log (Y : ℝ) ≤ 10 * (Y : ℝ) ^ (1 / 10 : ℝ) := by
        have := hlog_le_rpow (Y : ℝ) (1 / 10) hY_pos (by norm_num); linarith
      have hM_le : 160 * (M : ℝ) ^ 2 ≤ (Y : ℝ) ^ (1 / 2 : ℝ) := by
        have h4 : (100 * (M : ℝ)) ^ (4 : ℕ) ≤ (Y : ℝ) := by exact_mod_cast hY_M4
        have h1 := Real.rpow_le_rpow (by positivity) h4 (by norm_num : (0 : ℝ) ≤ 1 / 2)
        rw [← Real.rpow_natCast (100 * (M : ℝ)) 4, ← Real.rpow_mul (by positivity),
          show ((4 : ℕ) : ℝ) * (1 / 2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h1
        have h2 : 160 * (M : ℝ) ^ 2 ≤ (100 * (M : ℝ)) ^ 2 := by
          have : 0 ≤ (M : ℝ) ^ 2 := sq_nonneg _
          linarith [show (100 * (M : ℝ)) ^ 2 = 10000 * (M : ℝ) ^ 2 by ring]
        exact h2.trans h1
      have hmul : (Y : ℝ) ^ (2 / 5 : ℝ) * (Y : ℝ) ^ (1 / 10 : ℝ) * (Y : ℝ) ^ (1 / 2 : ℝ) = (Y : ℝ) := by
        rw [← Real.rpow_add hY_pos, ← Real.rpow_add hY_pos]; norm_num
      rw [le_div_iff₀ (by positivity)]
      calc
        2 * (Y : ℝ) ^ (2 / 5 : ℝ) * ((M : ℝ) * Real.log (Y : ℝ)) * (8 * (M : ℝ))
          = 16 * (M : ℝ) ^ 2 * ((Y : ℝ) ^ (2 / 5 : ℝ) * Real.log (Y : ℝ)) := by ring
        _ ≤ ((Y : ℝ) ^ (1 / 2 : ℝ) / 10) * ((Y : ℝ) ^ (2 / 5 : ℝ) * (10 * (Y : ℝ) ^ (1 / 10 : ℝ))) := by gcongr; linarith
        _ = (Y : ℝ) ^ (2 / 5 : ℝ) * (Y : ℝ) ^ (1 / 10 : ℝ) * (Y : ℝ) ^ (1 / 2 : ℝ) := by ring
        _ = (Y : ℝ) := hmul
    rw [le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_right hP_le (by positivity)).trans (hbound_s.trans hYM_s_half)
  have hP_leY : (P.card : ℝ) ≤ (Y : ℝ) := by
    have hsR : (s : ℝ) ≤ (Y : ℝ) := by exact_mod_cast (show s ≤ Y by omega)
    have hlog1 : (1 : ℝ) ≤ Real.log (Y : ℝ) := by
      rw [Real.le_log_iff_exp_le hY_pos]
      have := Real.exp_one_lt_d9
      have : (1025 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY1025
      linarith
    have hM1R : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
    have hML : (1 : ℝ) ≤ (M : ℝ) * Real.log (Y : ℝ) := one_le_mul_of_one_le_of_one_le hM1R hlog1
    exact hP_card.trans ((div_le_self (by positivity) hML).trans hsR)
  have hbad := bad_count_div_le (show 16 ≤ Y by omega) (show s ≤ Y by omega) P
    (fun _ hp => (mem_filter.mp hp).2.pos) hP_leY hqAll_le
  calc
    ∑ n ∈ I, ∑ q ∈ qAll, (if ∃ p ∈ P, p ∣ n - q then (1 : ℝ) else 0)
      ≤ (4 * (Y : ℝ) / Real.log (Y : ℝ)) * ((s : ℝ) * (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) + (P.card : ℝ)) := hbad
    _ ≤ (4 * (Y : ℝ) / Real.log (Y : ℝ)) *
          ((s : ℝ) * (6 / ((M : ℝ) * Real.log (Y : ℝ))) + (s : ℝ) / ((M : ℝ) * Real.log (Y : ℝ))) := by gcongr
    _ = 28 * (s : ℝ) * (Y : ℝ) / ((M : ℝ) * (Real.log (Y : ℝ)) ^ 2) := by ring

private lemma pf10_bdry_q {Y s M Y_isD : ℕ} (_hM1 : 1 ≤ M) (hY1025 : 1025 ≤ Y)
    (h100s : 100 * s ≤ Y) (hY_isD : Y_isD ≤ Y) (hs_le_YM : s ≤ Y / M)
    (hs_le_YR : (s : ℝ) ≤ (Y : ℝ) / (M : ℝ))
    (hmax_2s : ((max s (Y / (2 * M)) : ℕ) : ℝ) ≤ 2 * (s : ℝ))
    (hisD : ∀ Y u w : ℕ, Y_isD ≤ Y →
      Y / 5 ≤ u → u ≤ Y → w ≤ 2 * (Y / M) →
      (((Ioc u (u + w)).filter (isD Y)).card : ℝ) ≤
        384 * ((max w (Y / (2 * M)) : ℕ) : ℝ) / Real.log (Y : ℝ))
    (hprime_short : ∀ u w : ℕ, Y / 5 ≤ u → u ≤ Y → w ≤ 2 * s →
      (((Ioc u (u + w)).filter Nat.Prime).card : ℝ) ≤ 8 * (s : ℝ) / Real.log (Y : ℝ))
    (u w : ℕ) (hu : Y / 2 ≤ u) (huw : u + w ≤ 3 * (Y + s) / 4) (hw : w ≤ s) :
    (∑ n ∈ (Ico Y (Y + s)).filter Even,
      ∑ q ∈ (Ioc u (u + w)).filter Nat.Prime, if isD Y (n - q) then (1 : ℝ) else 0) ≤
      6144 * (s : ℝ) * (Y : ℝ) / ((M : ℝ) * (Real.log (Y : ℝ)) ^ 2) := by
  classical
  set I := (Ico Y (Y + s)).filter Even
  have hY_pos : (0 : ℝ) < Y := by positivity
  have hlogY_pos : 0 < Real.log (Y : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
  have hswap : (∑ n ∈ I, ∑ q ∈ (Ioc u (u + w)).filter Nat.Prime, if isD Y (n - q) then (1 : ℝ) else 0) ≤
      ∑ q ∈ (Ioc u (u + w)).filter Nat.Prime, (((Ioc (Y - q - 1) (Y - q - 1 + s)).filter (isD Y)).card : ℝ) := by
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset Even _)
      (fun _ _ _ => sum_nonneg fun _ _ => by split_ifs <;> norm_num)).trans ?_
    rw [sum_comm]
    refine sum_le_sum fun q hq => ?_
    have hqhi : q ≤ 3 * (Y + s) / 4 := (mem_Ioc.mp (mem_filter.mp hq).1).2.trans huw
    rw [sum_boole]
    exact_mod_cast card_le_card_of_injOn (fun n => n - q)
      (fun n hn => by
        rcases mem_filter.mp hn with ⟨hnI, hd⟩
        dsimp only
        exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by have := (mem_Ico.mp hnI).1; omega,
          by have := (mem_Ico.mp hnI).2; omega⟩, hd⟩)
      (fun n₁ hn₁ n₂ hn₂ heq => by
        dsimp only at heq
        have := (mem_Ico.mp (mem_filter.mp hn₁).1).1
        have := (mem_Ico.mp (mem_filter.mp hn₂).1).1; omega)
  have hinner : ∀ q ∈ (Ioc u (u + w)).filter Nat.Prime,
      (((Ioc (Y - q - 1) (Y - q - 1 + s)).filter (isD Y)).card : ℝ) ≤
        768 * (s : ℝ) / Real.log (Y : ℝ) := by
    intro q hq
    have hqhi : q ≤ 3 * (Y + s) / 4 := (mem_Ioc.mp (mem_filter.mp hq).1).2.trans huw
    have h1 := hisD Y (Y - q - 1) s hY_isD (by omega) (by omega) (by omega)
    exact h1.trans (by
      calc
        384 * ((max s (Y / (2 * M)) : ℕ) : ℝ) / Real.log (Y : ℝ)
          ≤ 384 * (2 * (s : ℝ)) / Real.log (Y : ℝ) := by gcongr
        _ = 768 * (s : ℝ) / Real.log (Y : ℝ) := by ring)
  have hq_card := hprime_short u w (by omega) (by omega) (by omega)
  calc
    ∑ n ∈ I, ∑ q ∈ (Ioc u (u + w)).filter Nat.Prime, (if isD Y (n - q) then (1 : ℝ) else 0)
      ≤ ∑ _q ∈ (Ioc u (u + w)).filter Nat.Prime, 768 * (s : ℝ) / Real.log (Y : ℝ) :=
          hswap.trans (sum_le_sum hinner)
    _ = (((Ioc u (u + w)).filter Nat.Prime).card : ℝ) * (768 * (s : ℝ) / Real.log (Y : ℝ)) := by
          simp [nsmul_eq_mul]
    _ ≤ (8 * (s : ℝ) / Real.log (Y : ℝ)) * (768 * (s : ℝ) / Real.log (Y : ℝ)) := by gcongr
    _ = 6144 * (s : ℝ) * (s : ℝ) / (Real.log (Y : ℝ)) ^ 2 := by ring
    _ ≤ 6144 * (s : ℝ) * ((Y : ℝ) / (M : ℝ)) / (Real.log (Y : ℝ)) ^ 2 := by gcongr
    _ = 6144 * (s : ℝ) * (Y : ℝ) / ((M : ℝ) * (Real.log (Y : ℝ)) ^ 2) := by ring

private lemma pf10_bdry_x {Y s M Y_isD : ℕ} (_hM1 : 1 ≤ M) (hY1025 : 1025 ≤ Y)
    (h100s : 100 * s ≤ Y) (hY_isD : Y_isD ≤ Y) (hs_le_YM : s ≤ Y / M)
    (hs_le_YR : (s : ℝ) ≤ (Y : ℝ) / (M : ℝ))
    (h2s_max : ((max (2 * s) (Y / (2 * M)) : ℕ) : ℝ) ≤ 2 * (s : ℝ))
    (hisD : ∀ Y u w : ℕ, Y_isD ≤ Y →
      Y / 5 ≤ u → u ≤ Y → w ≤ 2 * (Y / M) →
      (((Ioc u (u + w)).filter (isD Y)).card : ℝ) ≤
        384 * ((max w (Y / (2 * M)) : ℕ) : ℝ) / Real.log (Y : ℝ))
    (hprime_short : ∀ u w : ℕ, Y / 5 ≤ u → u ≤ Y → w ≤ 2 * s →
      (((Ioc u (u + w)).filter Nat.Prime).card : ℝ) ≤ 8 * (s : ℝ) / Real.log (Y : ℝ))
    (u w : ℕ) (hu : Y / 5 ≤ u) (huw : u + w ≤ (Y + s) / 2) (hw : w ≤ 2 * s) :
    (∑ n ∈ (Ico Y (Y + s)).filter Even,
      ∑ q ∈ (Ioc (Y / 2) Y).filter Nat.Prime,
        if n - q ∈ Ioc u (u + w) ∧ isD Y (n - q) then (1 : ℝ) else 0) ≤
      6144 * (s : ℝ) * (Y : ℝ) / ((M : ℝ) * (Real.log (Y : ℝ)) ^ 2) := by
  classical
  set I := (Ico Y (Y + s)).filter Even
  set qAll := (Ioc (Y / 2) Y).filter Nat.Prime
  have hY_pos : (0 : ℝ) < Y := by positivity
  have hlogY_pos : 0 < Real.log (Y : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
  set Xset := (Ioc u (u + w)).filter (isD Y)
  have hswap : (∑ n ∈ I, ∑ q ∈ qAll, if n - q ∈ Ioc u (u + w) ∧ isD Y (n - q) then (1 : ℝ) else 0) ≤
      ∑ x ∈ Xset, (((Ioc (Y - x - 1) (Y - x - 1 + s)).filter Nat.Prime).card : ℝ) := by
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset Even _)
      (fun _ _ _ => sum_nonneg fun _ _ => by split_ifs <;> norm_num)).trans ?_
    calc
      ∑ n ∈ Ico Y (Y + s), ∑ q ∈ qAll, (if n - q ∈ Ioc u (u + w) ∧ isD Y (n - q) then (1 : ℝ) else 0)
        ≤ ∑ n ∈ Ico Y (Y + s), ∑ x ∈ Xset, (if n - x ∈ qAll then (1 : ℝ) else 0) := by
            refine sum_le_sum fun n hn => ?_
            have h1 : (∑ q ∈ qAll, if n - q ∈ Ioc u (u + w) ∧ isD Y (n - q) then (1 : ℝ) else 0) =
                ((qAll.filter (fun q => n - q ∈ Ioc u (u + w) ∧ isD Y (n - q))).card : ℝ) := by
              rw [sum_boole]
            have h2 : (∑ x ∈ Xset, if n - x ∈ qAll then (1 : ℝ) else 0) =
                ((Xset.filter (fun x => n - x ∈ qAll)).card : ℝ) := by rw [sum_boole]
            rw [h1, h2]
            exact_mod_cast card_le_card_of_injOn (fun q => n - q)
              (fun q hq => by
                rcases mem_filter.mp hq with ⟨hqA, hxI, hxD⟩
                have hqn := (mem_Ioc.mp (mem_filter.mp hqA).1).2
                have hnlo := (mem_Ico.mp hn).1
                exact mem_filter.mpr ⟨mem_filter.mpr ⟨hxI, hxD⟩, by rwa [show n - (n - q) = q by omega]⟩)
              (fun q₁ hq₁ q₂ hq₂ heq => by
                dsimp only at heq
                have := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hq₁).1).1).2
                have := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hq₂).1).1).2
                have := (mem_Ico.mp hn).1; omega)
      _ = ∑ x ∈ Xset, ∑ n ∈ Ico Y (Y + s), (if n - x ∈ qAll then (1 : ℝ) else 0) := sum_comm
      _ ≤ ∑ x ∈ Xset, (((Ioc (Y - x - 1) (Y - x - 1 + s)).filter Nat.Prime).card : ℝ) := by
            refine sum_le_sum fun x hx => ?_
            have hxhi : x ≤ (Y + s) / 2 := (mem_Ioc.mp (mem_filter.mp hx).1).2.trans huw
            rw [sum_boole]
            exact_mod_cast card_le_card_of_injOn (fun n => n - x)
              (fun n hn => by
                rcases mem_filter.mp hn with ⟨hnI, hqA⟩
                dsimp only
                exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by have := (mem_Ico.mp hnI).1; omega,
                  by have := (mem_Ico.mp hnI).2; omega⟩, (mem_filter.mp hqA).2⟩)
              (fun n₁ hn₁ n₂ hn₂ heq => by
                dsimp only at heq
                have := (mem_Ico.mp (mem_filter.mp hn₁).1).1
                have := (mem_Ico.mp (mem_filter.mp hn₂).1).1; omega)
  have hinner : ∀ x ∈ Xset,
      (((Ioc (Y - x - 1) (Y - x - 1 + s)).filter Nat.Prime).card : ℝ) ≤
        8 * (s : ℝ) / Real.log (Y : ℝ) := fun x hx => by
    have hxhi : x ≤ (Y + s) / 2 := (mem_Ioc.mp (mem_filter.mp hx).1).2.trans huw
    exact hprime_short (Y - x - 1) s (by omega) (by omega) (by omega)
  have hX_card : (Xset.card : ℝ) ≤ 768 * (s : ℝ) / Real.log (Y : ℝ) := by
    have h1 := hisD Y u w hY_isD hu (by omega) (by omega)
    refine h1.trans ?_
    have hm : ((max w (Y / (2 * M)) : ℕ) : ℝ) ≤ 2 * (s : ℝ) :=
      (by exact_mod_cast max_le_max_right (Y / (2 * M)) hw : _ ≤ ((max (2 * s) (Y / (2 * M)) : ℕ) : ℝ)).trans h2s_max
    calc
      384 * ((max w (Y / (2 * M)) : ℕ) : ℝ) / Real.log (Y : ℝ)
        ≤ 384 * (2 * (s : ℝ)) / Real.log (Y : ℝ) := by gcongr
      _ = 768 * (s : ℝ) / Real.log (Y : ℝ) := by ring
  calc
    ∑ n ∈ I, ∑ q ∈ qAll, (if n - q ∈ Ioc u (u + w) ∧ isD Y (n - q) then (1 : ℝ) else 0)
      ≤ ∑ _x ∈ Xset, 8 * (s : ℝ) / Real.log (Y : ℝ) := hswap.trans (sum_le_sum hinner)
    _ = (Xset.card : ℝ) * (8 * (s : ℝ) / Real.log (Y : ℝ)) := by simp [nsmul_eq_mul]
    _ ≤ (768 * (s : ℝ) / Real.log (Y : ℝ)) * (8 * (s : ℝ) / Real.log (Y : ℝ)) := by gcongr
    _ = 6144 * (s : ℝ) * (s : ℝ) / (Real.log (Y : ℝ)) ^ 2 := by ring
    _ ≤ 6144 * (s : ℝ) * ((Y : ℝ) / (M : ℝ)) / (Real.log (Y : ℝ)) ^ 2 := by gcongr
    _ = 6144 * (s : ℝ) * (Y : ℝ) / ((M : ℝ) * (Real.log (Y : ℝ)) ^ 2) := by ring

private lemma pf10_qall_and_short {Y s M : ℕ} (hM1 : 1 ≤ M) (hY1025 : 1025 ≤ Y) (h100s : 100 * s ≤ Y)
    (hY_M4 : (100 * M) ^ 4 ≤ Y) (hlogY_ge20 : 20 ≤ Real.log (Y : ℝ))
    (hlogY_sq : 32 * (M : ℝ) ≤ (Real.log (Y : ℝ)) ^ 2)
    (hYM_s : (Y : ℝ) / (4 * (M : ℝ)) - 1 ≤ (s : ℝ)) (hs_pos : 100 * M ≤ s)
    {U_pi : ℝ} (hU_pi : 16 ≤ U_pi) (hU_pi_Y13 : U_pi ≤ (Y : ℝ) ^ (1 / 3 : ℝ))
    (hpi : ∀ u h : ℝ, U_pi ≤ u → u / (Real.log u) ^ 2 ≤ h → h ≤ u →
      (((Ioc ⌊u⌋₊ ⌊u + h⌋₊).filter Nat.Prime).card : ℝ) ≤ 2 * h / Real.log u) :
    (∀ u w : ℕ, Y / 5 ≤ u → u ≤ Y → w ≤ 2 * s →
      (((Ioc u (u + w)).filter Nat.Prime).card : ℝ) ≤ 8 * (s : ℝ) / Real.log (Y : ℝ)) ∧
    ((((Ioc (Y / 2) Y).filter Nat.Prime).card : ℝ) ≤ 4 * (Y : ℝ) / Real.log (Y : ℝ)) := by
  classical
  have hY_pos : (0 : ℝ) < Y := by positivity
  have hlogY_pos : 0 < Real.log (Y : ℝ) := by linarith
  set qAll := (Ioc (Y / 2) Y).filter Nat.Prime
  have hlog_half : ∀ u : ℕ, Y / 5 ≤ u → u ≤ Y → Real.log (Y : ℝ) / 2 ≤ Real.log (u : ℝ) := by
    intro u hu huY
    have huR : (Y : ℝ) / 5 - 1 ≤ (u : ℝ) := by
      have : (Y : ℝ) ≤ 5 * ((Y / 5 : ℕ) : ℝ) + 4 := by exact_mod_cast (show Y ≤ 5 * (Y / 5) + 4 by omega)
      have : ((Y / 5 : ℕ) : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
      linarith
    have hsq : Real.sqrt (Y : ℝ) ≤ (u : ℝ) := by
      rw [Real.sqrt_le_left (by positivity)]
      have hY1025 : (1025 : ℝ) ≤ Y := by exact_mod_cast hY1025
      have h1 : (Y : ℝ) / 6 ≤ (u : ℝ) := by linarith
      have h2 : (Y : ℝ) ≤ ((Y : ℝ) / 6) ^ 2 :=
        calc (Y : ℝ) = (Y : ℝ) * 1 := by ring
          _ ≤ (Y : ℝ) * ((Y : ℝ) / 36) := mul_le_mul_of_nonneg_left (by linarith) hY_pos.le
          _ = ((Y : ℝ) / 6) ^ 2 := by ring
      exact h2.trans (pow_le_pow_left₀ (by linarith) h1 2)
    have h := Real.log_le_log (Real.sqrt_pos.mpr hY_pos) hsq
    rwa [Real.log_sqrt hY_pos.le] at h
  have hU_pi_q : ∀ u : ℕ, Y / 5 ≤ u → u ≤ Y → U_pi ≤ (u : ℝ) := by
    intro u hu _
    have hY13_le : (Y : ℝ) ^ (1 / 3 : ℝ) ≤ (Y : ℝ) / 6 := by
      have hY216 : (216 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast (show 216 ≤ Y by omega)
      by_contra hc; push Not at hc
      have h3 : ((Y : ℝ) / 6) ^ 3 < (Y : ℝ) := by
        have hlt := pow_lt_pow_left₀ hc (by positivity) (by norm_num : 3 ≠ 0)
        rwa [← Real.rpow_natCast ((Y : ℝ) ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul hY_pos.le,
          show (1 / 3 : ℝ) * (3 : ℕ) = 1 by norm_num, Real.rpow_one] at hlt
      have hsq : (216 : ℝ) ≤ (Y : ℝ) ^ 2 :=
        calc (216 : ℝ) ≤ (Y : ℝ) * 1 := by linarith
          _ ≤ (Y : ℝ) * (Y : ℝ) := mul_le_mul_of_nonneg_left (by linarith) hY_pos.le
          _ = (Y : ℝ) ^ 2 := by ring
      have hge : (Y : ℝ) ≤ ((Y : ℝ) / 6) ^ 3 :=
        calc (Y : ℝ) = (Y : ℝ) * 1 := by ring
          _ ≤ (Y : ℝ) * ((Y : ℝ) ^ 2 / 216) := mul_le_mul_of_nonneg_left (by linarith) hY_pos.le
          _ = ((Y : ℝ) / 6) ^ 3 := by ring
      linarith
    have huR : (Y : ℝ) / 5 - 1 ≤ (u : ℝ) := by
      have : (Y : ℝ) ≤ 5 * ((Y / 5 : ℕ) : ℝ) + 4 := by exact_mod_cast (show Y ≤ 5 * (Y / 5) + 4 by omega)
      have : ((Y / 5 : ℕ) : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
      linarith
    have hY1025R : (1025 : ℝ) ≤ Y := by exact_mod_cast hY1025
    linarith
  have hprime_short : ∀ u w : ℕ, Y / 5 ≤ u → u ≤ Y → w ≤ 2 * s →
      (((Ioc u (u + w)).filter Nat.Prime).card : ℝ) ≤ 8 * (s : ℝ) / Real.log (Y : ℝ) := by
    intro u w hu huY hw
    set h : ℕ := 2 * s
    have hsub : Ioc u (u + w) ⊆ Ioc u (u + h) := fun x hx =>
      mem_Ioc.mpr ⟨(mem_Ioc.mp hx).1, by have := (mem_Ioc.mp hx).2; omega⟩
    have hl : Real.log (Y : ℝ) / 2 ≤ Real.log (u : ℝ) := hlog_half u hu huY
    have hl_pos : 0 < Real.log (u : ℝ) := by linarith
    have hlo_w : (u : ℝ) / (Real.log (u : ℝ)) ^ 2 ≤ (h : ℝ) := by
      have huYR : (u : ℝ) ≤ (Y : ℝ) := by exact_mod_cast huY
      have hden : 8 * (M : ℝ) ≤ (Real.log (u : ℝ)) ^ 2 := by
        have := pow_le_pow_left₀ (by linarith) hl 2; linarith
      have h1 : (u : ℝ) / (Real.log (u : ℝ)) ^ 2 ≤ (Y : ℝ) / (8 * (M : ℝ)) :=
        div_le_div₀ hY_pos.le huYR (by positivity) hden
      have h2 : (Y : ℝ) / (8 * (M : ℝ)) ≤ 2 * (s : ℝ) := by
        have : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show 2 ≤ s by omega)
        have hY_big : (Y : ℝ) / (8 * (M : ℝ)) ≤ (Y : ℝ) / (4 * (M : ℝ)) - 1 := by
          have h8MY : 8 * M ≤ Y :=
            (le_trans (Nat.mul_le_mul_right M (by norm_num : 8 ≤ 100))
              (Nat.le_self_pow (by norm_num : 4 ≠ 0) (100 * M))).trans hY_M4
          have h8MYR : (8 * (M : ℝ)) ≤ (Y : ℝ) := by exact_mod_cast h8MY
          have h1MY : 1 ≤ (Y : ℝ) / (8 * (M : ℝ)) := by rwa [le_div_iff₀ (by positivity), one_mul]
          linarith [show (Y : ℝ) / (4 * (M : ℝ)) = 2 * ((Y : ℝ) / (8 * (M : ℝ))) by ring]
        linarith
      have hhR : (h : ℝ) = 2 * (s : ℝ) := by dsimp only [h]; push_cast; ring
      linarith
    have hhi_w : (h : ℝ) ≤ (u : ℝ) := by
      have huR : (Y : ℝ) / 5 - 1 ≤ (u : ℝ) := by
        have : (Y : ℝ) ≤ 5 * ((Y / 5 : ℕ) : ℝ) + 4 := by exact_mod_cast (show Y ≤ 5 * (Y / 5) + 4 by omega)
        have : ((Y / 5 : ℕ) : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
        linarith
      have h100sR : 100 * (s : ℝ) ≤ (Y : ℝ) := by exact_mod_cast h100s
      have hhR : (h : ℝ) = 2 * (s : ℝ) := by dsimp only [h]; push_cast; ring
      have : (1025 : ℝ) ≤ Y := by exact_mod_cast hY1025
      linarith
    have hc := hpi (u : ℝ) (h : ℝ) (hU_pi_q u hu huY) hlo_w hhi_w
    have hcast : (u : ℝ) + (h : ℝ) = ((u + h : ℕ) : ℝ) := by push_cast; ring
    rw [hcast, Nat.floor_natCast, Nat.floor_natCast] at hc
    calc
      (((Ioc u (u + w)).filter Nat.Prime).card : ℝ)
        ≤ (((Ioc u (u + h)).filter Nat.Prime).card : ℝ) := by
            exact_mod_cast card_le_card (filter_subset_filter Nat.Prime hsub)
      _ ≤ 2 * (h : ℝ) / Real.log (u : ℝ) := hc
      _ ≤ 2 * (2 * (s : ℝ)) / (Real.log (Y : ℝ) / 2) := by
          have hhR : (h : ℝ) = 2 * (s : ℝ) := by dsimp only [h]; push_cast; ring
          rw [hhR]
          exact div_le_div_of_nonneg_left (by positivity) (by linarith) hl
      _ = 8 * (s : ℝ) / Real.log (Y : ℝ) := by ring
  have hqAll_le : (qAll.card : ℝ) ≤ 4 * (Y : ℝ) / Real.log (Y : ℝ) := by
    have hsub : qAll ⊆ insert Y ((Ioc (Y / 2) (Y / 2 + Y / 2)).filter Nat.Prime) := by
      intro q hq
      rcases mem_filter.mp hq with ⟨hqI, hqp⟩
      by_cases hqY : q = Y
      · exact mem_insert.mpr (Or.inl hqY)
      · have hq_le := (mem_Ioc.mp hqI).2
        exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp hqI).1, by omega⟩, hqp⟩))
    have hl : Real.log (Y : ℝ) / 2 ≤ Real.log ((Y / 2 : ℕ) : ℝ) := hlog_half (Y / 2) (by omega) (by omega)
    have hstep : ((Y / 2 : ℕ) : ℝ) / (Real.log ((Y / 2 : ℕ) : ℝ)) ^ 2 ≤ ((Y / 2 : ℕ) : ℝ) :=
      div_le_self (by positivity) (one_le_pow₀ (by linarith : (1 : ℝ) ≤ Real.log ((Y / 2 : ℕ) : ℝ)))
    have hc := hpi ((Y / 2 : ℕ) : ℝ) ((Y / 2 : ℕ) : ℝ) (hU_pi_q (Y / 2) (by omega) (by omega)) hstep le_rfl
    have heq : ((Y / 2 : ℕ) : ℝ) + ((Y / 2 : ℕ) : ℝ) = ((Y / 2 + Y / 2 : ℕ) : ℝ) := by push_cast; ring
    rw [heq, Nat.floor_natCast, Nat.floor_natCast] at hc
    have hcard_ins : (qAll.card : ℝ) ≤ (((Ioc (Y / 2) (Y / 2 + Y / 2)).filter Nat.Prime).card : ℝ) + 1 := by
      have h1 := (card_le_card hsub).trans (card_insert_le Y _)
      exact_mod_cast h1
    have h1 : 2 * ((Y / 2 : ℕ) : ℝ) / Real.log ((Y / 2 : ℕ) : ℝ) ≤ 2 * (Y : ℝ) / Real.log (Y : ℝ) := by
      have : 2 * ((Y / 2 : ℕ) : ℝ) ≤ (Y : ℝ) := by exact_mod_cast (show 2 * (Y / 2) ≤ Y by omega)
      calc
        2 * ((Y / 2 : ℕ) : ℝ) / Real.log ((Y / 2 : ℕ) : ℝ)
          ≤ (Y : ℝ) / (Real.log (Y : ℝ) / 2) := div_le_div₀ (by positivity) this (by linarith) hl
        _ = 2 * (Y : ℝ) / Real.log (Y : ℝ) := by ring
    have h1_le : (1 : ℝ) ≤ 2 * (Y : ℝ) / Real.log (Y : ℝ) := by
      rw [le_div_iff₀ hlogY_pos, one_mul]
      linarith [Real.log_le_sub_one_of_pos hY_pos]
    linarith [show 4 * (Y : ℝ) / Real.log (Y : ℝ) =
      2 * (Y : ℝ) / Real.log (Y : ℝ) + 2 * (Y : ℝ) / Real.log (Y : ℝ) by ring]
  exact ⟨hprime_short, hqAll_le⟩

private lemma pf10_block_bound
    (M : ℕ) (hM100 : 100 ≤ M) (hM1 : 1 ≤ M)
    (ε₀ : ℝ) (hε₀ : 0 < ε₀)
    (Y_conv Y_isD : ℕ)
    (hY_conv : ∀ Y : ℕ, Y_conv ≤ Y →
      ∀ a b c d : ℕ, Y / 2 ≤ a → a ≤ b → b ≤ 2 * Y → Y / 4 ≤ c → c ≤ d → d ≤ Y →
        (∑ n ∈ (Ico Y (2 * Y)).filter Even,
          |∑ q ∈ Ioc a b, (if q.Prime then (1 : ℝ) else 0) *
            (if n - q ∈ Ioc c d then fSub Y (n - q) else 0)|)
          ≤ ε₀ * (Y : ℝ) ^ 2 / (Real.log Y) ^ 2)
    (U_short : ℝ) (hU_short : 16 ≤ U_short)
    (hshort : ∀ u : ℝ, U_short ≤ u →
      (∑ p ∈ (Ioc ⌊u⌋₊ ⌊u * (1 + 1 / (M : ℝ))⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
        2 / ((M : ℝ) * Real.log u))
    (hisD : ∀ Y u w : ℕ, Y_isD ≤ Y →
      Y / 5 ≤ u → u ≤ Y → w ≤ 2 * (Y / M) →
      (((Ioc u (u + w)).filter (isD Y)).card : ℝ) ≤
        384 * ((max w (Y / (2 * M)) : ℕ) : ℝ) / Real.log (Y : ℝ))
    (U_pi : ℝ) (hU_pi : 16 ≤ U_pi)
    (hpi : ∀ u h : ℝ, U_pi ≤ u → u / (Real.log u) ^ 2 ≤ h → h ≤ u →
      (((Ioc ⌊u⌋₊ ⌊u + h⌋₊).filter Nat.Prime).card : ℝ) ≤ 2 * h / Real.log u)
    (X s j : ℕ) (hjM : j ≤ M)
    (hX1025 : 1025 ≤ X) (hX_conv : Y_conv ≤ X) (hX_isD : Y_isD ≤ X)
    (hX_M4 : (100 * M) ^ 4 ≤ X) (hX_M3 : (100 * M) ^ 3 ≤ X)
    (hX_U : (max U_short U_pi) ^ 3 ≤ (X : ℝ))
    (hlogX : 20 ≤ Real.log (X : ℝ)) (hlogX_sq : 32 * (M : ℝ) ≤ (Real.log (X : ℝ)) ^ 2)
    (hs_lo : X / (2 * M) ≤ s) (hs_pos : 100 * M ≤ s) (hs_eq : s = X / M) :
    let rough := fun n x : ℕ => ∀ p ∈ Icc 2 n, p.Prime → p ^ 3 ≤ n → ¬ p ∣ x
    let R := fun n : ℕ => (range n).filter fun q => n < 2 * q ∧ 4 * q ≤ 3 * n ∧ q.Prime ∧ rough n (n - q)
    let hit := fun n q : ℕ => ∃ l ∈ Icc 2 n, l.Prime ∧ n < l ^ 3 ∧ l ^ 5 ≤ n ^ 2 ∧ l ∣ n - q
    let T := fun n => ((R n).filter (hit n)).card
    let D := fun n => ((R n).filter fun q => ¬ (n - q).Prime).card
    (∑ n ∈ (Ico (X + j * s) (X + j * s + s)).filter Even, |(D n : ℝ) - (T n : ℝ) / kappa|) ≤
      (400000 / (M : ℝ)) * (s : ℝ) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 +
        ε₀ * 4 * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 2 := by
  classical
  dsimp only
  let rough := fun n x : ℕ => ∀ p ∈ Icc 2 n, p.Prime → p ^ 3 ≤ n → ¬ p ∣ x
  let R := fun n : ℕ => (range n).filter fun q => n < 2 * q ∧ 4 * q ≤ 3 * n ∧ q.Prime ∧ rough n (n - q)
  let hit := fun n q : ℕ => ∃ l ∈ Icc 2 n, l.Prime ∧ n < l ^ 3 ∧ l ^ 5 ≤ n ^ 2 ∧ l ∣ n - q
  let T := fun n => ((R n).filter (hit n)).card
  let D := fun n => ((R n).filter fun q => ¬ (n - q).Prime).card
  let U_max : ℝ := max U_short U_pi
  have hX_pos : (0 : ℝ) < X := by positivity
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith
  set Y := X + j * s
  have hXY : X ≤ Y := by omega
  have hY2X : Y ≤ 2 * X :=
    calc Y = X + j * s := rfl
      _ ≤ X + M * s := Nat.add_le_add_left (Nat.mul_le_mul_right s hjM) X
      _ ≤ X + X := Nat.add_le_add_left ((by rw [hs_eq]; exact Nat.mul_div_le X M)) X
      _ = 2 * X := by ring
  have hs_le_YM : s ≤ Y / M := by rw [hs_eq]; exact Nat.div_le_div_right hXY
  have hs_ge_Y4M : Y / (4 * M) ≤ s := by
    have h1 : Y / (4 * M) ≤ (2 * X) / (4 * M) := Nat.div_le_div_right hY2X
    have h2 : (2 * X) / (4 * M) = X / (2 * M) := by
      rw [show 4 * M = 2 * (2 * M) by ring, Nat.mul_div_mul_left X (2 * M) (by norm_num)]
    omega
  have hY_pos : (0 : ℝ) < Y := by positivity
  have hlogY_ge : Real.log (X : ℝ) ≤ Real.log (Y : ℝ) := Real.log_le_log hX_pos (by exact_mod_cast hXY)
  have hlogY_pos : 0 < Real.log (Y : ℝ) := by linarith
  have hlogY_ge20 : 20 ≤ Real.log (Y : ℝ) := by linarith
  have hlogY_sq : 32 * (M : ℝ) ≤ (Real.log (Y : ℝ)) ^ 2 := by
    have := pow_le_pow_left₀ hlogX_pos.le hlogY_ge 2; linarith
  have hYM_s : (Y : ℝ) / (4 * (M : ℝ)) - 1 ≤ (s : ℝ) := by
    have hq : Y ≤ (4 * M) * (Y / (4 * M)) + (4 * M) := by
      have := Nat.div_add_mod Y (4 * M); have := Nat.mod_lt Y (by omega : 0 < 4 * M); omega
    have hqR : (Y : ℝ) ≤ (4 * (M : ℝ)) * ((Y / (4 * M) : ℕ) : ℝ) + (4 * (M : ℝ)) := by exact_mod_cast hq
    have hs' : ((Y / (4 * M) : ℕ) : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_ge_Y4M
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * M)).mpr
      (calc (Y : ℝ) ≤ (4 * (M : ℝ)) * ((Y / (4 * M) : ℕ) : ℝ) + (4 * (M : ℝ)) := hqR
        _ ≤ (4 * (M : ℝ)) * (s : ℝ) + (4 * (M : ℝ)) := by gcongr
        _ = ((s : ℝ) + 1) * (4 * (M : ℝ)) := by ring)
    linarith
  have hs_le_YR : (s : ℝ) ≤ (Y : ℝ) / (M : ℝ) :=
    (by exact_mod_cast hs_le_YM : (s : ℝ) ≤ ((Y / M : ℕ) : ℝ)).trans (Nat.cast_div_le (α := ℝ))
  have hY_M4 : (100 * M) ^ 4 ≤ Y := hX_M4.trans hXY
  have hY_M3 : (100 * M) ^ 3 ≤ Y := hX_M3.trans hXY
  have hU_Y13 : U_max ≤ (Y : ℝ) ^ (1 / 3 : ℝ) := by
    have hXYR : (X : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hXY
    have h := Real.rpow_le_rpow (by positivity) (hX_U.trans hXYR) (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by linarith [hU_short, le_max_left U_short U_pi]),
      show ((3 : ℕ) : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one] at h
  have hU_Y25 : U_max ≤ (Y : ℝ) ^ (2 / 5 : ℝ) :=
    hU_Y13.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ Y by omega)) (by norm_num))
  set a := (Y + s) / 2 + 1
  set b₀ := 3 * Y / 4
  set c := Y / 4 + s
  set d := Y / 2
  have h100s : 100 * s ≤ Y :=
    calc 100 * s ≤ M * s := Nat.mul_le_mul_right s hM100
      _ ≤ M * (Y / M) := Nat.mul_le_mul_left M hs_le_YM
      _ ≤ Y := Nat.mul_div_le Y M
  have hab : Y / 2 ≤ a ∧ a ≤ b₀ ∧ b₀ ≤ 2 * Y := by
    refine ⟨?_, ?_, ?_⟩
    · change Y / 2 ≤ (Y + s) / 2 + 1
      exact (Nat.div_le_div_right (Nat.le_add_right Y s)).trans (Nat.le_succ _)
    · change (Y + s) / 2 + 1 ≤ 3 * Y / 4
      have hY100 : 100 ≤ Y := by have := hX1025.trans hXY; omega
      exact Nat.le_div_iff_mul_le (by norm_num) |>.mpr (by
        have h1 : 2 * ((Y + s) / 2) ≤ Y + s := Nat.mul_div_le (Y + s) 2
        omega)
    · change 3 * Y / 4 ≤ 2 * Y
      exact Nat.div_le_of_le_mul (by omega)
  have hcd : Y / 4 ≤ c ∧ c ≤ d ∧ d ≤ Y := by
    refine ⟨Nat.le_add_right _ _, ?_, Nat.div_le_self _ _⟩
    change Y / 4 + s ≤ Y / 2
    have h1 : 4 * (Y / 4) ≤ Y := Nat.mul_div_le Y 4
    have h2 : Y ≤ 2 * (Y / 2) + 1 := by
      have := Nat.div_add_mod Y 2; have := Nat.mod_lt Y (by norm_num : 0 < 2); omega
    omega
  have hI_sub : (Ico Y (Y + s)).filter Even ⊆ (Ico Y (2 * Y)).filter Even :=
    filter_subset_filter Even fun n hn =>
      mem_Ico.mpr ⟨(mem_Ico.mp hn).1, lt_of_lt_of_le (mem_Ico.mp hn).2 (by omega)⟩
  let rectSum (n : ℕ) : ℝ :=
    ∑ q ∈ Ioc a b₀, (if q.Prime then (1 : ℝ) else 0) *
      (if n - q ∈ Ioc c d then fSub Y (n - q) else 0)
  have hrect_le : (∑ n ∈ (Ico Y (Y + s)).filter Even, |rectSum n|) ≤
      ε₀ * 4 * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 2 := by
    have h1 := (sum_le_sum_of_subset_of_nonneg hI_sub (fun _ _ _ => abs_nonneg _)).trans
      (hY_conv Y (hX_conv.trans hXY) a b₀ c d hab.1 hab.2.1 hab.2.2 hcd.1 hcd.2.1 hcd.2.2)
    refine h1.trans ?_
    have hY2 : (Y : ℝ) ^ 2 ≤ 4 * (X : ℝ) ^ 2 := by
      have : (Y : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hY2X
      nlinarith
    calc
      ε₀ * (Y : ℝ) ^ 2 / (Real.log (Y : ℝ)) ^ 2
        ≤ ε₀ * (4 * (X : ℝ) ^ 2) / (Real.log (X : ℝ)) ^ 2 :=
          div_le_div₀ (by positivity) (by nlinarith) (by positivity)
            (pow_le_pow_left₀ hlogX_pos.le hlogY_ge 2)
      _ = ε₀ * 4 * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 2 := by ring
  set badP := (Ioc ⌊(Y : ℝ) ^ (1 / 3 : ℝ)⌋₊ ⌊(Y : ℝ) ^ (1 / 3 : ℝ) * (1 + 1 / (M : ℝ))⌋₊).filter Nat.Prime
  set badL := (Ioc ⌊(Y : ℝ) ^ (2 / 5 : ℝ)⌋₊ ⌊(Y : ℝ) ^ (2 / 5 : ℝ) * (1 + 1 / (M : ℝ))⌋₊).filter Nat.Prime
  set qAll := (Ioc (Y / 2) Y).filter Nat.Prime
  obtain ⟨hprime_short, hqAll_le⟩ := pf10_qall_and_short hM1 (hX1025.trans hXY) h100s hY_M4 hlogY_ge20 hlogY_sq hYM_s hs_pos hU_pi ((le_max_right U_short U_pi).trans hU_Y13) hpi
  have hpt : ∀ n ∈ (Ico Y (Y + s)).filter Even,
      |(D n : ℝ) - (T n : ℝ) / kappa - rectSum n| ≤
        8 * ((∑ q ∈ qAll, if ∃ p : ℕ, p.Prime ∧ n - q = p * p then (1 : ℝ) else 0) +
             (∑ q ∈ qAll, if ∃ p ∈ badP, p ∣ n - q then (1 : ℝ) else 0) +
             (∑ q ∈ qAll, if ∃ l ∈ badL, l ∣ n - q then (1 : ℝ) else 0) +
             (∑ q ∈ (Ioc (Y / 2) a).filter Nat.Prime, if isD Y (n - q) then (1 : ℝ) else 0) +
             (∑ q ∈ (Ioc b₀ (3 * (Y + s) / 4)).filter Nat.Prime, if isD Y (n - q) then (1 : ℝ) else 0) +
             (∑ q ∈ qAll, if n - q ∈ Ioc (Y / 4 - 1) c ∧ isD Y (n - q) then (1 : ℝ) else 0) +
             (∑ q ∈ qAll, if n - q ∈ Ioc d ((Y + s) / 2) ∧ isD Y (n - q) then (1 : ℝ) else 0)) :=
    fun _ hn => pf10_pointwise_err hM1 (hX1025.trans hXY) h100s hs_le_YM hn
  set I := (Ico Y (Y + s)).filter Even
  have h2s_max : ((max (2 * s) (Y / (2 * M)) : ℕ) : ℝ) ≤ 2 * (s : ℝ) := by
    have h1 : Y / (2 * M) ≤ 2 * s := by
      have hle : Y / (2 * M) ≤ (2 * X) / (2 * M) := Nat.div_le_div_right hY2X
      have heq : (2 * X) / (2 * M) = X / M := Nat.mul_div_mul_left X M (by norm_num)
      rw [heq, ← hs_eq] at hle
      exact hle.trans (by omega)
    exact_mod_cast max_le (le_refl (2 * s)) h1
  have hmax_2s : ((max s (Y / (2 * M)) : ℕ) : ℝ) ≤ 2 * (s : ℝ) :=
    (by exact_mod_cast max_le_max_right (Y / (2 * M)) (by omega : s ≤ 2 * s) :
      _ ≤ ((max (2 * s) (Y / (2 * M)) : ℕ) : ℝ)).trans h2s_max
  have hlog_le_rpow : ∀ (x α : ℝ), 0 < x → 0 < α → Real.log x ≤ x ^ α / α := fun x α hx hα => by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx α)
    rw [Real.log_rpow hx] at h1
    exact (le_div_iff₀ hα).mpr (by linarith)
  have hYM_s_half : (Y : ℝ) / (8 * (M : ℝ)) ≤ (s : ℝ) := by
    have hM4 : 8 * M ≤ Y :=
      (le_trans (Nat.mul_le_mul_right M (by norm_num : 8 ≤ 100))
        (Nat.le_self_pow (by norm_num : 4 ≠ 0) (100 * M))).trans hY_M4
    have h8M : 8 * (M : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hM4
    have : 1 ≤ (Y : ℝ) / (8 * (M : ℝ)) := by rwa [le_div_iff₀ (by positivity), one_mul]
    linarith [show (Y : ℝ) / (4 * (M : ℝ)) = 2 * ((Y : ℝ) / (8 * (M : ℝ))) by ring]
  have hsq_le : (∑ n ∈ I, ∑ q ∈ qAll, if ∃ p : ℕ, p.Prime ∧ n - q = p * p then (1 : ℝ) else 0) ≤
      (s : ℝ) * (Y : ℝ) / ((M : ℝ) * (Real.log (Y : ℝ)) ^ 2) :=
    pf10_sq_le (hX1025.trans hXY) hY_M4 h100s hM100
  have hbad_bound : ∀ u : ℝ, (Y : ℝ) ^ (1 / 3 : ℝ) ≤ u → u ≤ (Y : ℝ) ^ (2 / 5 : ℝ) →
      (∑ n ∈ I, ∑ q ∈ qAll,
        if ∃ p ∈ (Ioc ⌊u⌋₊ ⌊u * (1 + 1 / (M : ℝ))⌋₊).filter Nat.Prime, p ∣ n - q then (1 : ℝ) else 0) ≤
        28 * (s : ℝ) * (Y : ℝ) / ((M : ℝ) * (Real.log (Y : ℝ)) ^ 2) :=
    fun _ h1 h2 => pf10_bad_bound hM1 (hX1025.trans hXY) hY_M4 h100s ((le_max_left U_short U_pi).trans hU_Y13) hshort hqAll_le hYM_s_half h1 h2
  have hbdry_q : ∀ u w : ℕ, Y / 2 ≤ u → u + w ≤ 3 * (Y + s) / 4 → w ≤ s →
      (∑ n ∈ I, ∑ q ∈ (Ioc u (u + w)).filter Nat.Prime, if isD Y (n - q) then (1 : ℝ) else 0) ≤
        6144 * (s : ℝ) * (Y : ℝ) / ((M : ℝ) * (Real.log (Y : ℝ)) ^ 2) :=
    fun u w hu huw hw => pf10_bdry_q hM1 (hX1025.trans hXY) h100s (hX_isD.trans hXY) hs_le_YM hs_le_YR hmax_2s hisD hprime_short u w hu huw hw
  have hbdry_x : ∀ u w : ℕ, Y / 5 ≤ u → u + w ≤ (Y + s) / 2 → w ≤ 2 * s →
      (∑ n ∈ I, ∑ q ∈ qAll, if n - q ∈ Ioc u (u + w) ∧ isD Y (n - q) then (1 : ℝ) else 0) ≤
        6144 * (s : ℝ) * (Y : ℝ) / ((M : ℝ) * (Real.log (Y : ℝ)) ^ 2) :=
    fun u w hu huw hw => pf10_bdry_x hM1 (hX1025.trans hXY) h100s (hX_isD.trans hXY) hs_le_YM hs_le_YR h2s_max hisD hprime_short u w hu huw hw
  have he1 := hsq_le
  have he2 := hbad_bound ((Y : ℝ) ^ (1 / 3 : ℝ)) le_rfl
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ Y by omega)) (by norm_num))
  have he3 := hbad_bound ((Y : ℝ) ^ (2 / 5 : ℝ))
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ Y by omega)) (by norm_num)) le_rfl
  have he4 := hbdry_q (Y / 2) (a - Y / 2) le_rfl (by omega) (by omega)
  rw [show Y / 2 + (a - Y / 2) = a by omega] at he4
  have he5 := hbdry_q b₀ (3 * (Y + s) / 4 - b₀) (by omega) (by omega) (by omega)
  rw [show b₀ + (3 * (Y + s) / 4 - b₀) = 3 * (Y + s) / 4 by omega] at he5
  have he6 := hbdry_x (Y / 4 - 1) (c - (Y / 4 - 1)) (by omega) (by omega) (by omega)
  rw [show (Y / 4 - 1) + (c - (Y / 4 - 1)) = c by omega] at he6
  have he7 := hbdry_x d ((Y + s) / 2 - d) (by omega) (by omega) (by omega)
  rw [show d + ((Y + s) / 2 - d) = (Y + s) / 2 by omega] at he7
  have herr_tot : (∑ n ∈ I, |(D n : ℝ) - (T n : ℝ) / kappa - rectSum n|) ≤
      (400000 / (M : ℝ)) * (s : ℝ) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
    have h1 : (∑ n ∈ I, |(D n : ℝ) - (T n : ℝ) / kappa - rectSum n|) ≤
        8 * ((s : ℝ) * (Y : ℝ) / ((M : ℝ) * (Real.log (Y : ℝ)) ^ 2) +
          28 * (s : ℝ) * (Y : ℝ) / ((M : ℝ) * (Real.log (Y : ℝ)) ^ 2) +
          28 * (s : ℝ) * (Y : ℝ) / ((M : ℝ) * (Real.log (Y : ℝ)) ^ 2) +
          6144 * (s : ℝ) * (Y : ℝ) / ((M : ℝ) * (Real.log (Y : ℝ)) ^ 2) +
          6144 * (s : ℝ) * (Y : ℝ) / ((M : ℝ) * (Real.log (Y : ℝ)) ^ 2) +
          6144 * (s : ℝ) * (Y : ℝ) / ((M : ℝ) * (Real.log (Y : ℝ)) ^ 2) +
          6144 * (s : ℝ) * (Y : ℝ) / ((M : ℝ) * (Real.log (Y : ℝ)) ^ 2)) := by
      refine (sum_le_sum hpt).trans ?_
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      simp only [sum_add_distrib]
      exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add he1 he2) he3) he4) he5) he6) he7
    refine h1.trans ?_
    have hYX : (Y : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hY2X
    have hlog2 : (Real.log (X : ℝ)) ^ 2 ≤ (Real.log (Y : ℝ)) ^ 2 := pow_le_pow_left₀ hlogX_pos.le hlogY_ge 2
    have hcoeff : 8 * (1 + 28 + 28 + 6144 + 6144 + 6144 + 6144 : ℝ) ≤ 200000 := by norm_num
    calc
      8 * ((s : ℝ) * (Y : ℝ) / ((M : ℝ) * (Real.log (Y : ℝ)) ^ 2) +
          28 * (s : ℝ) * (Y : ℝ) / ((M : ℝ) * (Real.log (Y : ℝ)) ^ 2) +
          28 * (s : ℝ) * (Y : ℝ) / ((M : ℝ) * (Real.log (Y : ℝ)) ^ 2) +
          6144 * (s : ℝ) * (Y : ℝ) / ((M : ℝ) * (Real.log (Y : ℝ)) ^ 2) +
          6144 * (s : ℝ) * (Y : ℝ) / ((M : ℝ) * (Real.log (Y : ℝ)) ^ 2) +
          6144 * (s : ℝ) * (Y : ℝ) / ((M : ℝ) * (Real.log (Y : ℝ)) ^ 2) +
          6144 * (s : ℝ) * (Y : ℝ) / ((M : ℝ) * (Real.log (Y : ℝ)) ^ 2))
        = (8 * (1 + 28 + 28 + 6144 + 6144 + 6144 + 6144 : ℝ)) *
            ((s : ℝ) * (Y : ℝ) / ((M : ℝ) * (Real.log (Y : ℝ)) ^ 2)) := by ring
      _ ≤ 200000 * ((s : ℝ) * (2 * (X : ℝ)) / ((M : ℝ) * (Real.log (X : ℝ)) ^ 2)) := by gcongr
      _ = (400000 / (M : ℝ)) * (s : ℝ) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by ring
  calc
    ∑ n ∈ I, |(D n : ℝ) - (T n : ℝ) / kappa|
      ≤ ∑ n ∈ I, (|(D n : ℝ) - (T n : ℝ) / kappa - rectSum n| + |rectSum n|) :=
          sum_le_sum fun n _ => by
            have := abs_add_le ((D n : ℝ) - (T n : ℝ) / kappa - rectSum n) (rectSum n)
            simpa using this
    _ = (∑ n ∈ I, |(D n : ℝ) - (T n : ℝ) / kappa - rectSum n|) + (∑ n ∈ I, |rectSum n|) :=
          sum_add_distrib
    _ ≤ (400000 / (M : ℝ)) * (s : ℝ) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 +
          ε₀ * 4 * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 2 := add_le_add herr_tot hrect_le

private lemma pf10_W_lower_bound {X X_ge : ℕ} (hX1025 : 1025 ≤ X) (hX_pge : X_ge ≤ X)
    (hX_ge : ∀ X : ℕ, X_ge ≤ X →
      (X : ℝ) / (10 * Real.log X) ≤ (((Ioc (3 * X / 4) X).filter Nat.Prime).card : ℝ) ∧
      (X : ℝ) / (10 * Real.log X) ≤ (((Ioc (X / 2) (3 * X / 4)).filter Nat.Prime).card : ℝ)) :
    let E := (Ico X (2 * X)).filter Even
    let rough := fun n x : ℕ => ∀ p ∈ Icc 2 n, p.Prime → p ^ 3 ≤ n → ¬ p ∣ x
    let R := fun n : ℕ => (range n).filter fun q => n < 2 * q ∧ 4 * q ≤ 3 * n ∧ q.Prime ∧ rough n (n - q)
    let W := ∑ n ∈ E, (R n).card
    (X : ℝ) ^ 2 / (100 * (Real.log (X : ℝ)) ^ 2) ≤ (W : ℝ) := by
  classical
  dsimp only
  set E := (Ico X (2 * X)).filter Even
  let rough := fun n x : ℕ => ∀ p ∈ Icc 2 n, p.Prime → p ^ 3 ≤ n → ¬ p ∣ x
  let R := fun n : ℕ => (range n).filter fun q => n < 2 * q ∧ 4 * q ≤ 3 * n ∧ q.Prime ∧ rough n (n - q)
  set W := ∑ n ∈ E, (R n).card
  have hX_pos : (0 : ℝ) < X := by positivity
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  obtain ⟨hP1, hP2⟩ := hX_ge X hX_pge
  set P₁ := (Ioc (3 * X / 4) X).filter Nat.Prime
  set P₂ := (Ioc (X / 2) (3 * X / 4)).filter Nat.Prime
  have hcard_le : P₁.card * P₂.card ≤ W := by
    have hsig : W = (E.sigma R).card := (card_sigma E R).symm
    rw [hsig, ← card_product]
    refine card_le_card_of_injOn (fun qp => ⟨qp.1 + qp.2, qp.1⟩) ?_ ?_
    · rintro ⟨q, p⟩ hqp
      rcases mem_product.mp hqp with ⟨hq, hp⟩
      rcases mem_filter.mp hq with ⟨hqI, hqp'⟩
      rcases mem_filter.mp hp with ⟨hpI, hpp'⟩
      have hqlo := (mem_Ioc.mp hqI).1
      have hqhi := (mem_Ioc.mp hqI).2
      have hplo := (mem_Ioc.mp hpI).1
      have hphi := (mem_Ioc.mp hpI).2
      have hqodd : Odd q := hqp'.odd_of_ne_two (by omega)
      have hpodd : Odd p := hpp'.odd_of_ne_two (by omega)
      have hqp_lo : X ≤ q + p := by omega
      have hqp_hi : q + p < 2 * X := by omega
      have h1_lt : q + p < 2 * q := by omega
      have h2_le : 4 * q ≤ 3 * (q + p) := by omega
      have hq_lt : q < q + p := Nat.lt_add_of_pos_right hpp'.pos
      dsimp only
      refine mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨hqp_lo, hqp_hi⟩, hqodd.add_odd hpodd⟩,
        mem_filter.mpr ⟨mem_range.mpr hq_lt, h1_lt, h2_le, hqp', ?_⟩⟩
      intro r hr hrp hr3 hdvd
      have hsub_eq : q + p - q = p := by omega
      rw [hsub_eq] at hdvd
      have hreq : r = p := (Nat.prime_dvd_prime_iff_eq hrp hpp').mp hdvd
      rw [hreq] at hr3
      have hp_lo : X / 2 ≤ p := by omega
      have h1 : (X / 2) ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left hp_lo 3
      have h2 : 2 * X ≤ (X / 2) ^ 3 := by
        have hq512 : 512 ≤ X / 2 := by omega
        calc 2 * X ≤ 4 * (X / 2) + 2 := by omega
          _ ≤ 5 * (X / 2) := by omega
          _ ≤ (X / 2) * (X / 2) := Nat.mul_le_mul_right _ (by omega)
          _ = (X / 2) ^ 2 := by ring
          _ ≤ (X / 2) ^ 2 * (X / 2) := Nat.le_mul_of_pos_right _ (by omega)
          _ = (X / 2) ^ 3 := by ring
      linarith
    · intro ⟨q₁, p₁⟩ _ ⟨q₂, p₂⟩ _ heq
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      ext <;> omega
  have hW_mul : (X : ℝ) / (10 * Real.log X) * ((X : ℝ) / (10 * Real.log X)) ≤ (W : ℝ) :=
    (mul_le_mul hP1 hP2 (by positivity) (by positivity)).trans (by exact_mod_cast hcard_le)
  linarith [show (X : ℝ) / (10 * Real.log X) * ((X : ℝ) / (10 * Real.log X)) =
    (X : ℝ) ^ 2 / (100 * (Real.log (X : ℝ)) ^ 2) by ring]

theorem pf10_of_conv_var_bound
    (hconv : ∀ ε : ℝ, 0 < ε → ∃ Y₀ : ℕ, 1025 ≤ Y₀ ∧ ∀ Y : ℕ, Y₀ ≤ Y →
      ∀ a b c d : ℕ, Y / 2 ≤ a → a ≤ b → b ≤ 2 * Y → Y / 4 ≤ c → c ≤ d → d ≤ Y →
        (∑ n ∈ (Ico Y (2 * Y)).filter Even,
          |∑ q ∈ Ioc a b, (if q.Prime then (1 : ℝ) else 0) *
            (if n - q ∈ Ioc c d then fSub Y (n - q) else 0)|)
          ≤ ε * (Y : ℝ) ^ 2 / (Real.log Y) ^ 2) :
    (open scoped Classical in
    let rough := fun n x : ℕ =>
     ∀ p ∈ Finset.Icc 2 n, Nat.Prime p → p^3 ≤ n → ¬ p ∣ x
    let R := fun n : ℕ => (Finset.range n).filter fun q =>
     n < 2*q ∧ 4*q ≤ 3*n ∧ Nat.Prime q ∧ rough n (n-q)
    let hit := fun n q : ℕ => ∃ l ∈ Finset.Icc 2 n,
     Nat.Prime l ∧ n < l^3 ∧ l^5 ≤ n^2 ∧ l ∣ n-q
    let T := fun n => ((R n).filter (hit n)).card
    let D := fun n => ((R n).filter fun q => ¬ Nat.Prime (n-q)).card
    let κ := Real.log (4/3) / Real.log 2
    ∀ ε : ℝ, 0 < ε → ∀ b : ℕ, ∃ X₀ : ℕ, 1025 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
    let E := (Finset.Ico X (2*X)).filter Even
    let W := ∑ n ∈ E, (R n).card
    b ≤ W ∧ (∑ n ∈ E, |(D n:ℝ) - (T n:ℝ)/κ|) < ε*W) := by
  classical
  dsimp only
  intro ε hε b
  let M : ℕ := ⌈200000000 / ε⌉₊ + 100
  have hM100 : 100 ≤ M := by omega
  have hM1 : 1 ≤ M := by omega
  have hM20 : 20 ≤ M := by omega
  let ε₀ : ℝ := ε / (5000 * ((M : ℝ) + 1))
  have hε₀ : 0 < ε₀ := by positivity
  obtain ⟨Y_conv, _, hY_conv⟩ := hconv ε₀ hε₀
  obtain ⟨X_ge, _, hX_ge⟩ := prime_interval_ge
  obtain ⟨U_short, hU_short, hshort⟩ := sum_inv_primes_short_le M hM1
  obtain ⟨Y_isD, _, hisD⟩ := card_isD_interval_le M hM20
  obtain ⟨U_pi, hU_pi, hpi⟩ := prime_interval_le
  let U_max : ℝ := max U_short U_pi
  let X₀ : ℕ := max 1025 (max (max Y_conv X_ge) (max (max Y_isD (400 * b + 100))
    (max (max ((100 * M) ^ 4) ⌈U_max ^ 3⌉₊)
      (max ⌈Real.exp 20⌉₊ ⌈Real.exp (Real.sqrt (32 * (M : ℝ)))⌉₊))))
  refine ⟨X₀, le_max_left _ _, ?_⟩
  intro X hX
  have hX1025 : 1025 ≤ X := (le_max_left _ _).trans hX
  have hX_conv : Y_conv ≤ X := ((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hX)
  have hX_pge : X_ge ≤ X := ((le_max_right _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hX)
  have hX_isD : Y_isD ≤ X := ((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hX))
  have hX_b : 400 * b + 100 ≤ X := ((le_max_right _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hX))
  have hX_M4 : (100 * M) ^ 4 ≤ X := ((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hX)))
  have hX_M3 : (100 * M) ^ 3 ≤ X :=
    (calc (100 * M) ^ 3 = (100 * M) ^ 3 * 1 := by ring
      _ ≤ (100 * M) ^ 3 * (100 * M) := Nat.mul_le_mul_left _ (by omega)
      _ = (100 * M) ^ 4 := by ring).trans hX_M4
  have hX_U : U_max ^ 3 ≤ (X : ℝ) := (Nat.le_ceil _).trans (by
    exact_mod_cast ((le_max_right _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hX))))
  have hX_e : Real.exp 20 ≤ (X : ℝ) := (Nat.le_ceil _).trans (by
    exact_mod_cast ((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hX))))
  have hX_logM : Real.exp (Real.sqrt (32 * (M : ℝ))) ≤ (X : ℝ) := (Nat.le_ceil _).trans (by
    exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hX))))
  have hX_pos : (0 : ℝ) < X := by positivity
  have hlogX : 20 ≤ Real.log (X : ℝ) := (Real.le_log_iff_exp_le hX_pos).mpr hX_e
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith
  have hlogX_sq : 32 * (M : ℝ) ≤ (Real.log (X : ℝ)) ^ 2 := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) ((Real.le_log_iff_exp_le hX_pos).mpr hX_logM) 2
    rwa [Real.sq_sqrt (by positivity)] at this
  set E := (Ico X (2 * X)).filter Even
  let rough := fun n x : ℕ => ∀ p ∈ Icc 2 n, p.Prime → p ^ 3 ≤ n → ¬ p ∣ x
  let R := fun n : ℕ => (range n).filter fun q => n < 2 * q ∧ 4 * q ≤ 3 * n ∧ q.Prime ∧ rough n (n - q)
  let hit := fun n q : ℕ => ∃ l ∈ Icc 2 n, l.Prime ∧ n < l ^ 3 ∧ l ^ 5 ≤ n ^ 2 ∧ l ∣ n - q
  let T := fun n => ((R n).filter (hit n)).card
  let D := fun n => ((R n).filter fun q => ¬ (n - q).Prime).card
  set W := ∑ n ∈ E, (R n).card
  -- Step 1: Lower bound on W
  have hW_lo : (X : ℝ) ^ 2 / (100 * (Real.log (X : ℝ)) ^ 2) ≤ (W : ℝ) :=
    pf10_W_lower_bound hX1025 hX_pge hX_ge
  have hb_le : b ≤ W := by
    have hlog_le : Real.log (X : ℝ) ≤ 2 * Real.sqrt (X : ℝ) := by
      have := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hX_pos)
      rw [Real.log_sqrt hX_pos.le] at this
      linarith
    have hlog_sq : (Real.log (X : ℝ)) ^ 2 ≤ 4 * (X : ℝ) := by
      have h := pow_le_pow_left₀ hlogX_pos.le hlog_le 2
      rw [mul_pow, Real.sq_sqrt hX_pos.le] at h
      linarith
    have hbR : (b : ℝ) ≤ (X : ℝ) ^ 2 / (100 * (Real.log (X : ℝ)) ^ 2) := by
      calc
        (b : ℝ) ≤ (X : ℝ) / 400 := by
          have : (400 * b : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 400 * b ≤ X by omega)
          linarith
        _ = (X : ℝ) ^ 2 / (100 * (4 * (X : ℝ))) := by field_simp; ring
        _ ≤ (X : ℝ) ^ 2 / (100 * (Real.log (X : ℝ)) ^ 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
    exact_mod_cast hbR.trans hW_lo
  -- Step 2: Partition E into M + 1 blocks of length s = X / M
  refine ⟨hb_le, ?_⟩
  set s : ℕ := X / M
  have hs_lo : X / (2 * M) ≤ s := Nat.div_le_div_left (by omega) (by omega)
  have hs_pos : 100 * M ≤ s := by
    have : 100 * M * M ≤ X :=
      (calc 100 * M * M ≤ 100 * M * (100 * M) := Nat.mul_le_mul_left _ (by omega)
        _ = (100 * M) ^ 2 := by ring
        _ ≤ (100 * M) ^ 2 * (100 * M) := Nat.le_mul_of_pos_right _ (by omega)
        _ = (100 * M) ^ 3 := by ring).trans hX_M3
    exact (Nat.le_div_iff_mul_le (by omega)).mpr this
  have hcover : E ⊆ (range (M + 1)).biUnion (fun j => (Ico (X + j * s) (X + j * s + s)).filter Even) := by
    intro n hn
    rcases mem_filter.mp hn with ⟨hnI, hnev⟩
    have hnlo := (mem_Ico.mp hnI).1
    have hnhi := (mem_Ico.mp hnI).2
    let j := (n - X) / s
    have hjs_le : j * s ≤ n - X := Nat.div_mul_le_self (n - X) s
    have hmod_lt : (n - X) % s < s := Nat.mod_lt (n - X) (by omega)
    have hmod_eq : s * j + (n - X) % s = n - X := Nat.div_add_mod (n - X) s
    have hj_le : j ≤ M := by
      have hjsX : j * s ≤ X := le_trans hjs_le (by omega)
      by_contra hj; push Not at hj
      have hM1s : X < (M + 1) * s := by
        have hmX : M * s + X % M = X := Nat.div_add_mod X M
        have hrem : X % M < M := Nat.mod_lt X (by omega)
        have h1 : X % M < s := lt_of_lt_of_le hrem (by omega)
        calc X = M * s + X % M := hmX.symm
          _ < M * s + s := Nat.add_lt_add_left h1 _
          _ = (M + 1) * s := by ring
      have : (M + 1) * s ≤ j * s := Nat.mul_le_mul_right s hj
      omega
    refine mem_biUnion.mpr ⟨j, mem_range.mpr (by omega), mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, ?_⟩, hnev⟩⟩
    rw [Nat.mul_comm] at hmod_eq
    omega
  -- Step 3: Bound each block j
  have hblock : ∀ j ∈ range (M + 1),
      (∑ n ∈ (Ico (X + j * s) (X + j * s + s)).filter Even, |(D n : ℝ) - (T n : ℝ) / kappa|) ≤
        (400000 / (M : ℝ)) * (s : ℝ) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 +
          ε₀ * 4 * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 2 := by
    intro j hj
    exact pf10_block_bound M hM100 hM1 ε₀ hε₀ Y_conv Y_isD hY_conv U_short hU_short hshort
      hisD U_pi hU_pi hpi X s j (Nat.lt_succ_iff.mp (mem_range.mp hj))
      hX1025 hX_conv hX_isD hX_M4 hX_M3 hX_U hlogX hlogX_sq hs_lo hs_pos rfl
  have hsum_all := (sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ => abs_nonneg _)).trans
    ((sum_biUnion_le_of_nonneg _ _ _ (fun _ => abs_nonneg _)).trans (sum_le_sum hblock))
  have hM_s : ((M + 1 : ℕ) : ℝ) * (s : ℝ) ≤ 2 * (X : ℝ) := by
    have h1 : M * s ≤ X := Nat.mul_div_le X M
    have h2 : s ≤ X := Nat.div_le_self X M
    exact_mod_cast (show (M + 1) * s ≤ 2 * X by nlinarith)
  have hsum_val : (∑ _j ∈ range (M + 1),
      ((400000 / (M : ℝ)) * (s : ℝ) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 +
        ε₀ * 4 * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 2)) < ε * (W : ℝ) := by
    rw [sum_const, card_range, nsmul_eq_mul, mul_add]
    have ht1 : ((M + 1 : ℕ) : ℝ) * ((400000 / (M : ℝ)) * (s : ℝ) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2) ≤
        (ε / 250) * ((X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 2) := by
      have hM_eps : 200000000 / ε ≤ (M : ℝ) := by
        have := Nat.le_ceil (200000000 / ε); push_cast [M]; linarith
      have h800 : 800000 / (M : ℝ) ≤ ε / 250 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have := (div_le_iff₀ hε).mp hM_eps
        linarith
      calc
        ((M + 1 : ℕ) : ℝ) * ((400000 / (M : ℝ)) * (s : ℝ) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2)
          = (400000 / (M : ℝ)) * (((M + 1 : ℕ) : ℝ) * (s : ℝ)) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by ring
        _ ≤ (400000 / (M : ℝ)) * (2 * (X : ℝ)) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by gcongr
        _ = (800000 / (M : ℝ)) * ((X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 2) := by ring
        _ ≤ (ε / 250) * ((X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 2) := by gcongr
    have ht2 : ((M + 1 : ℕ) : ℝ) * (ε₀ * 4 * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 2) =
        (ε / 1250) * ((X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 2) := by
      dsimp only [ε₀]; push_cast; field_simp; ring
    rw [ht2]
    have hX2_pos : 0 < (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 2 := by positivity
    have hW_mul : (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 2 ≤ 100 * (W : ℝ) := by
      linarith [show (X : ℝ) ^ 2 / (100 * (Real.log (X : ℝ)) ^ 2) =
        ((X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 2) / 100 by ring]
    calc ((M + 1 : ℕ) : ℝ) * ((400000 / (M : ℝ)) * (s : ℝ) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2) +
           (ε / 1250) * ((X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 2)
        ≤ (ε / 250) * ((X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 2) +
           (ε / 1250) * ((X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 2) := add_le_add ht1 le_rfl
      _ = (6 / 1250) * (ε * ((X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 2)) := by ring
      _ < (1 / 100) * (ε * ((X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 2)) :=
            mul_lt_mul_of_pos_right (by norm_num) (mul_pos hε hX2_pos)
      _ = ε * (((X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 2) / 100) := by ring
      _ ≤ ε * (W : ℝ) := mul_le_mul_of_nonneg_left (by linarith) hε.le
  exact lt_of_le_of_lt (by simpa only [kappa] using hsum_all) hsum_val

end
end Pf10
