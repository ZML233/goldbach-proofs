import Conjectures.Cuts.Refuted4ee50473d7ed48ab96b3f48.SmallWeight
import Mathlib.Tactic.FieldSimp

namespace Drift.Small
open Finset
noncomputable section

variable {q y H d r : ℕ} {B : ℕ → Finset ℕ} {Q : Finset ℕ}

/-- Only nonzero, reduced residues are relevant when all primes in the
window are strictly greater than the small sieving primes. -/
def bad (B : ℕ → Finset ℕ) (q : ℕ) : Finset ℕ :=
  (B q).filter fun b => 0 < b ∧ b < q

def rate (B : ℕ → Finset ℕ) (q : ℕ) : ℝ :=
  ((bad B q).card : ℝ) / q.totient

def clean (B : ℕ → Finset ℕ) (Q : Finset ℕ) : ℝ :=
  ∏ q ∈ Q, (1 - rate B q)

def vals (y H r d : ℕ) (B : ℕ → Finset ℕ) (Q : Finset ℕ) : Finset ℕ :=
  (Ioc y (y+H)).filter fun p => p.Prime ∧ p ≡ r [MOD d] ∧ ∀ q ∈ Q, p % q ∉ B q

def mass (y H r d : ℕ) (B : ℕ → Finset ℕ) (Q : Finset ℕ) :=
  ∑ p ∈ vals y H r d B Q, Real.log p

def model (H d : ℕ) (B : ℕ → Finset ℕ) (Q : Finset ℕ) : ℝ :=
  (H:ℝ) / d.totient * clean B Q

def dev (y H r d : ℕ) (B : ℕ → Finset ℕ) (Q : Finset ℕ) :=
  mass y H r d B Q - model H d B Q

theorem bad_le (B : ℕ → Finset ℕ) (q : ℕ) : (bad B q).card ≤ (B q).card :=
  card_le_card (filter_subset ..)

theorem rate_le (hq : q.Prime) (h₁ : 11 ≤ q) (hb : (B q).card ≤ 8) :
    0 ≤ rate B q ∧ rate B q ≤ 1 ∧
    1 + 2 * rate B q ≤ 1 + 64 / (q:ℝ) ∧
    1 ≤ (1 - rate B q) * (1 + 64 / (q:ℝ)) := by
  have hnn : 0 ≤ rate B q := by unfold rate; positivity
  have hq' : (11:ℝ) ≤ q := by exact_mod_cast h₁
  have hq0 : (0:ℝ) < q := by linarith
  have ht : (0:ℝ) < (q:ℝ) - 1 := by linarith
  have hu : rate B q ≤ 8 / ((q:ℝ) - 1) := by
    rw [rate, Nat.totient_prime hq, Nat.cast_sub (by omega), Nat.cast_one]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (bad_le B q).trans hb) ht.le
  refine ⟨hnn, hu.trans ((div_le_one ht).mpr (by linarith)), ?_, ?_⟩
  · have h : (2:ℝ) * (8 / ((q:ℝ)-1)) ≤ 64 / (q:ℝ) := by
      field_simp
      linarith
    linarith
  · have h : (1:ℝ) ≤ (1 - 8 / ((q:ℝ)-1)) * (1 + 64 / (q:ℝ)) := by
      field_simp
      linarith
    exact h.trans (mul_le_mul_of_nonneg_right (sub_le_sub_left hu _) (by positivity))

theorem clean_bounds (hp : ∀ q ∈ Q, q.Prime ∧ 11 ≤ q ∧ (B q).card ≤ 8) :
    0 ≤ clean B Q ∧ clean B Q ≤ 1 ∧ 1 ≤ clean B Q * cost Q := by
  have h (q : ℕ) (h : q ∈ Q) := rate_le (hp q h).1 (hp q h).2.1 (hp q h).2.2
  have h0 (q : ℕ) (hq : q ∈ Q) : 0 ≤ 1 - rate B q := sub_nonneg.mpr (h q hq).2.1
  refine ⟨prod_nonneg h0, prod_le_one₀ h0 (fun p t => sub_le_self _ (h p t).1), ?_⟩
  rw [clean, cost, ← prod_mul_distrib]
  calc
    _ = ∏ _ ∈ Q, (1:ℝ) := prod_const_one.symm
    _ ≤ _ := prod_le_prod₀ (by simp) (fun p t => (h p t).2.2.2)

theorem crt_coprime (hr : r.Coprime d) (hd : d.Coprime q) (hq : q.Prime)
    {b : ℕ} (hb : b ∈ bad B q) :
    (Nat.chineseRemainder hd r b).val.Coprime (d*q) := by
  have hc := (Nat.chineseRemainder hd r b).property
  obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hb
  have h : b.Coprime q := (hq.coprime_iff_not_dvd.mpr
    (fun h => (not_lt_of_ge (Nat.le_of_dvd h₁ h)) h₂)).symm
  exact Nat.Coprime.mul_right
    (Nat.coprime_iff_gcd_eq_one.mpr (hc.1.gcd_eq.trans hr.gcd_eq_one))
    (Nat.coprime_iff_gcd_eq_one.mpr (hc.2.gcd_eq.trans h.gcd_eq_one))

theorem mass_delete (hq : q.Prime) (hy : q ≤ y) (hd : d.Coprime q)
    (H r : ℕ) (B : ℕ → Finset ℕ) (Q : Finset ℕ) :
    mass y H r d B (insert q Q) = mass y H r d B Q -
      ∑ b ∈ bad B q, mass y H (Nat.chineseRemainder hd r b).val (d*q) B Q := by
  simp only [mass, vals, sum_filter]
  rw [sum_comm (s := bad B q), ← sum_sub_distrib]
  apply sum_congr rfl
  intro p hp
  let C := p.Prime ∧ p ≡ r [MOD d] ∧ ∀ u ∈ Q, p % u ∉ B u
  have he (b : ℕ) (hb : b ∈ bad B q) :
      (p.Prime ∧ p ≡ (Nat.chineseRemainder hd r b).val [MOD d*q] ∧
        ∀ u ∈ Q, p % u ∉ B u) ↔ C ∧ p % q = b := by
    have hn := (Nat.chineseRemainder hd r b).property
    have h₁ : p ≡ (Nat.chineseRemainder hd r b).val [MOD d] ↔ p ≡ r [MOD d] :=
      ⟨fun h => h.trans hn.1, fun h => h.trans hn.1.symm⟩
    have h₂ : p ≡ (Nat.chineseRemainder hd r b).val [MOD q] ↔ p % q = b := by
      have h : p ≡ (Nat.chineseRemainder hd r b).val [MOD q] ↔ p ≡ b [MOD q] :=
        ⟨fun h => h.trans hn.2, fun h => h.trans hn.2.symm⟩
      rw [h, Nat.ModEq, Nat.mod_eq_of_lt (mem_filter.mp hb).2.2]
    rw [← Nat.modEq_and_modEq_iff_modEq_mul hd, h₁, h₂]
    unfold C
    tauto
  have he' : (∑ b ∈ bad B q, if p.Prime ∧
      p ≡ (Nat.chineseRemainder hd r b).val [MOD d*q] ∧ ∀ u ∈ Q, p % u ∉ B u
      then Real.log p else 0) =
      if p % q ∈ bad B q then (if C then Real.log p else 0) else 0 := by
    rw [← sum_ite_eq (bad B q) (p % q) (fun _ => if C then Real.log p else 0)]
    apply sum_congr rfl
    intro b hb
    rw [if_congr (he b hb) rfl rfl]
    split_ifs <;> tauto
  rw [he']
  have hins : (p.Prime ∧ p ≡ r [MOD d] ∧ ∀ u ∈ insert q Q, p % u ∉ B u) ↔
      C ∧ p % q ∉ B q := by
    rw [forall_mem_insert]
    unfold C
    tauto
  rw [if_congr hins rfl rfl]
  by_cases hc : C
  · have hn : ¬q ∣ p := hq.coprime_iff_not_dvd.mp
      ((Nat.coprime_primes hq hc.1).mpr (ne_of_lt (hy.trans_lt (mem_Ioc.mp hp).1)))
    have hn' : 0 < p % q := Nat.pos_of_ne_zero (fun h => hn (Nat.dvd_of_mod_eq_zero h))
    have heq : p % q ∈ bad B q ↔ p % q ∈ B q := by
      simp [bad, hn', Nat.mod_lt p hq.pos]
    rw [if_congr heq rfl rfl]
    change _ = (if C then _ else _) - _
    by_cases hb : p % q ∈ B q <;> simp [hc, hb]
  · change _ = (if C then _ else _) - _
    simp [hc]

theorem dev_delete (hq : q.Prime) (hy : q ≤ y) (hd : d.Coprime q)
    (hQ : q ∉ Q) (H r : ℕ) (B : ℕ → Finset ℕ) :
    dev y H r d B (insert q Q) = dev y H r d B Q -
      ∑ b ∈ bad B q, dev y H (Nat.chineseRemainder hd r b).val (d*q) B Q := by
  unfold dev
  rw [mass_delete hq hy hd, sum_sub_distrib, sum_const, nsmul_eq_mul]
  unfold model clean
  rw [prod_insert hQ, Nat.totient_mul hd, Nat.cast_mul, rate]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end
end Drift.Small
