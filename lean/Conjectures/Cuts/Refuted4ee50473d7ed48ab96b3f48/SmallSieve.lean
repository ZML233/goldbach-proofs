import Conjectures.Cuts.Refuted4ee50473d7ed48ab96b3f48.SmallDelete

/-!
Stop at the first occurrence of j selected primes in the deletion tree.
Each deletion has one unchanged branch and at most eight CRT branches.
The former retain their depth and the latter spend one unit of it.
-/

namespace Drift.Small
open Finset
noncomputable section

variable {B : ℕ → Finset ℕ} {Q : Finset ℕ} {y H E R U j d q r : ℕ}

def errors (H E d j : ℕ) (Q : Finset ℕ) : ℝ :=
  (E:ℝ) * (1 + 8 * (Q.card:ℝ))^j +
    (H:ℝ) / d.totient * cost Q / 2^j

theorem errors_join (hq : q.Prime) (h₁ : 11 ≤ q) (hb : (B q).card ≤ 8)
    (hd : d.Coprime q) (hQ : q ∉ Q) (H E j : ℕ) :
    errors H E d (j+1) Q + ((bad B q).card:ℝ) * errors H E (d*q) j Q ≤
    errors H E d (j+1) (insert q Q) := by
  have h₀ : (1 + 8 * (Q.card:ℝ))^(j+1) + ((bad B q).card:ℝ) * (1 + 8 * (Q.card:ℝ))^j ≤
      (1 + 8 * ((insert q Q).card:ℝ))^(j+1) := by
    have hn : ((bad B q).card:ℝ) ≤ 8 := by exact_mod_cast (bad_le B q).trans hb
    rw [pow_succ', pow_succ' _ j, ← add_mul, card_insert_of_notMem hQ, Nat.cast_add, Nat.cast_one]
    exact mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity) (by linarith) j)
      (by positivity) (by positivity)
  have hc : 0 ≤ cost Q := zero_le_one.trans (cost_ge Q)
  calc
    _ = (E:ℝ) * ((1 + 8 * (Q.card:ℝ))^(j+1) +
          ((bad B q).card:ℝ) * (1 + 8 * (Q.card:ℝ))^j) +
        ((H:ℝ) / d.totient * cost Q / 2^(j+1)) * (1 + 2 * rate B q) := by
      unfold errors rate
      rw [Nat.totient_mul hd, Nat.cast_mul, pow_succ (2:ℝ)]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ ≤ (E:ℝ) * (1 + 8 * ((insert q Q).card:ℝ))^(j+1) +
        ((H:ℝ) / d.totient * cost Q / 2^(j+1)) * (1 + 64 / (q:ℝ)) := add_le_add
      (mul_le_mul_of_nonneg_left h₀ (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_left (rate_le hq h₁ hb).2.2.1 (by positivity))
    _ = _ := by
      unfold errors cost
      rw [prod_insert hQ]
      ring

theorem full_mass (hap : Windows.AP y H R E) (hd : 0 < d) (hu : d ≤ R)
    (hr : r.Coprime d) (B : ℕ → Finset ℕ) :
    |mass y H r d B ∅ - (H:ℝ)/d.totient| ≤ (E:ℝ) := by
  simpa only [mass, vals, notMem_empty, IsEmpty.forall_iff, implies_true, and_true]
    using hap d hd hu r hr

theorem errors_stop (hap : Windows.AP y H R E) (hd : 0 < d) (hu : d ≤ R)
    (hr : r.Coprime d) (hp : ∀ q ∈ Q, q.Prime ∧ 11 ≤ q ∧ (B q).card ≤ 8) :
    |dev y H r d B Q| ≤ errors H E d 0 Q := by
  have h₀ (p : ℕ) (h : p ∈ vals y H r d B ∅) : 0 ≤ Real.log p :=
    Real.log_nonneg (by exact_mod_cast (mem_filter.mp h).2.1.pos)
  have hsub : vals y H r d B Q ⊆ vals y H r d B ∅ := by
    intro p h
    obtain ⟨a,b,c,_⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨a,b,c,by simp⟩
  have hm : 0 ≤ mass y H r d B Q := sum_nonneg (fun p h => h₀ p (hsub h))
  have hw : mass y H r d B Q ≤ mass y H r d B ∅ :=
    sum_le_sum_of_subset_of_nonneg hsub (fun p h _ => h₀ p h)
  have hh := (abs_le.mp (full_mass hap hd hu hr B)).2
  obtain ⟨h₁,h₂,_⟩ := clean_bounds hp
  have ha : 0 ≤ (H:ℝ)/d.totient := by positivity
  have hc := le_mul_of_one_le_right ha (cost_ge Q)
  have hf := mul_le_of_le_one_right ha h₂
  have hn := mul_nonneg ha h₁
  rw [dev, model, errors, pow_zero, mul_one, pow_zero, div_one, abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) E]

theorem truncation (hap : Windows.AP y H R E) (hU : 1 ≤ U)
    (hd : 0 < d) (hsize : d*U^j ≤ R) (hr : r.Coprime d)
    (hp : ∀ q ∈ Q, q.Prime ∧ 11 ≤ q ∧ q ≤ y ∧ q ≤ U ∧ d.Coprime q ∧ (B q).card ≤ 8) :
    |dev y H r d B Q| ≤ errors H E d j Q := by
  induction Q using Finset.induction_on generalizing r d j with
  | empty =>
    have hu : d ≤ R := (Nat.le_mul_of_pos_right d (by positivity : 0 < U^j)).trans hsize
    have hh := full_mass hap hd hu hr B
    have hc : 0 ≤ (H:ℝ) / d.totient / 2^j := by positivity
    simpa [dev, model, errors, clean, cost] using
      hh.trans (le_add_of_nonneg_right hc)
  | @insert q Q hQ ih =>
    obtain ⟨hq,h₁,hy,hqU,hcop,hb⟩ := hp q (mem_insert_self ..)
    have hsub (p : ℕ) (h : p ∈ Q) := hp p (mem_insert_of_mem h)
    cases j with
    | zero =>
      exact errors_stop hap hd (by simpa using hsize) hr
        (fun p h => ⟨(hp p h).1, (hp p h).2.1, (hp p h).2.2.2.2.2⟩)
    | succ j =>
      have hmul : d*q*U^j ≤ R := by
        rw [mul_assoc]
        rw [pow_succ'] at hsize
        exact (Nat.mul_le_mul_left d (Nat.mul_le_mul_right _ hqU)).trans hsize
      have hrest (p : ℕ) (h : p ∈ Q) :
          p.Prime ∧ 11 ≤ p ∧ p ≤ y ∧ p ≤ U ∧ (d*q).Coprime p ∧ (B p).card ≤ 8 := by
        obtain ⟨a,b,c,e,f,g⟩ := hsub p h
        have hx := (Nat.coprime_primes hq a).mpr (by rintro rfl; exact hQ h)
        exact ⟨a,b,c,e,(f.symm.mul_right hx.symm).symm,g⟩
      have hbound (b : ℕ) (h : b ∈ bad B q) :=
        ih (Nat.mul_pos hd hq.pos) hmul (crt_coprime hr hcop hq h) hrest
      rw [dev_delete hq hy hcop hQ]
      refine (abs_sub _ _).trans ?_
      apply le_trans _ (errors_join hq h₁ hb hcop hQ H E j)
      refine add_le_add (ih hd hsize hr hsub) ?_
      apply (abs_sum_le_sum_abs _ _).trans
      simpa only [sum_const, nsmul_eq_mul] using
        (sum_le_sum hbound : _ ≤ ∑ _b ∈ bad B q, errors H E (d*q) j Q)

end
end Drift.Small
