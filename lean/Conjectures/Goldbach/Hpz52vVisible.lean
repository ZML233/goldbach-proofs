import Mathlib

open Finset

private theorem factorCases {p r s : ℕ} (hp : p.Prime) (hr : r.Prime) (hs : s.Prime)
    (hd : s ∣ p*r) : s = p ∨ s = r :=
  (hs.dvd_mul.mp hd).imp (Nat.prime_dvd_prime_iff_eq hs hp).mp
    (Nat.prime_dvd_prime_iff_eq hs hr).mp

private theorem invisiblePrime {V : Finset ℕ} (hv : ∀ p ∈ V, Nat.Prime p)
    {q p : ℕ} (hq : q.Prime) (hn : q ∉ V) (hp : p ∈ V) : ¬ p ∣ q :=
  fun hd => hn ((Nat.prime_dvd_prime_iff_eq (hv p hp) hq).mp hd ▸ hp)

private def visibleHits (V : Finset ℕ) (q s : ℕ) : ℕ :=
  (if s ∣ q then 1 else 0) + (if s ∣ q ∧ q/s ∉ V then 1 else 0) +
    (if q = s*s then 1 else 0)

private theorem noHit (V : Finset ℕ) {q s : ℕ} (h : ¬ s ∣ q) : visibleHits V q s = 0 := by
  have hn : q ≠ s*s := fun he => h (he.symm ▸ dvd_mul_right s s)
  simp [visibleHits,h,hn]

theorem Conjectures.Goldbach.Hpz52vVisible : (by
  classical
  exact
    ∀ (A V : Finset ℕ),
      (∀ p ∈ V, Nat.Prime p) →
      (∀ q ∈ A, (Nat.Prime q ∧ q ∉ V) ∨
        (∃ p ∈ V, ∃ r : ℕ, r.Prime ∧ q = p*r)) →
      2 * (A.filter Nat.Prime).card +
        (∑ p ∈ V, ((A.filter (fun q => p ∣ q)).card +
          (A.filter (fun q => p ∣ q ∧ q/p ∉ V)).card +
          (A.filter (fun q => q = p*p)).card)) = 2*A.card) := by
  classical
  intro A V hv ha
  have row (q : ℕ) (hq : q ∈ A) :
      2 * (if q.Prime then 1 else 0) + ∑ s ∈ V, visibleHits V q s = 2 := by
    rcases ha q hq with ⟨hp,hn⟩ | ⟨p,hp,r,hr,rfl⟩
    · rw [ite_eq_left hp, sum_eq_zero (fun s hs => noHit V (invisiblePrime hv hp hn hs)), mul_one, add_zero]
    · have h := hv p hp
      rw [ite_eq_right (Nat.not_prime_mul h.ne_one hr.ne_one), mul_zero, zero_add]
      by_cases he : p = r
      · subst r
        rw [sum_eq_single_of_mem p hp]
        · simp [visibleHits, Nat.mul_div_cancel_left _ h.pos, hp]
        · intro s hs hn
          apply noHit
          intro hd
          exact hn ((factorCases h h (hv s hs) hd).elim id id)
      have hsq : p*r ≠ p*p := fun eq => he (mul_left_cancel₀ h.ne_zero eq).symm
      by_cases hm : r ∈ V
      · have hx : p*r ≠ r*r := fun eq => he (mul_right_cancel₀ hr.ne_zero eq)
        have sub : ({p,r} : Finset ℕ) ⊆ V := insert_subset hp (singleton_subset_iff.mpr hm)
        rw [← sum_subset sub, sum_pair he]
        · simp [visibleHits, Nat.mul_div_cancel_left _ h.pos, Nat.mul_div_cancel _ hr.pos,
            hm, hp, hsq, hx]
        · intro s hs hn
          exact noHit V fun hd => hn (by simpa only [mem_insert, mem_singleton] using factorCases h hr (hv s hs) hd)
      · rw [sum_eq_single_of_mem p hp]
        · simp [visibleHits, Nat.mul_div_cancel_left _ h.pos, hm, hsq]
        · intro s hs hn
          apply noHit
          intro hd
          rcases factorCases h hr (hv s hs) hd with heq | heq
          · exact hn heq
          · exact hm (heq ▸ hs)
  calc
    _ = ∑ q ∈ A, (2 * (if q.Prime then 1 else 0) + ∑ s ∈ V, visibleHits V q s) := by
      rw [sum_add_distrib (s := A), ← mul_sum, sum_comm (s := A) (t := V)]
      simp only [visibleHits, sum_add_distrib, sum_boole, Nat.cast_id]
    _ = ∑ _q ∈ A, 2 := sum_congr rfl row
    _ = _ := by simp [mul_comm]
