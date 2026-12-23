import Mathlib

private theorem factorExit : (by
  classical
  exact ∀ N : ℕ, 16 ≤ N → Even N →
    let V := (Finset.range (N + 1)).filter (fun p => Nat.Prime p ∧ p ^ 2 ≤ N ∧ ¬ p ∣ N)
    let f := fun p : ℕ => Nat.minFac (N - p)
    ∀ p ∈ V, (f p ∉ V ↔ Nat.Prime (N - p))) := by
  classical
  intro N hN he V f p hp
  have hv : p ∈ (Finset.range (N+1)).filter
      (fun p => Nat.Prime p ∧ p^2 ≤ N ∧ ¬ p ∣ N) := hp
  obtain ⟨_, hpp, hsq, hnd⟩ := Finset.mem_filter.mp hv
  have h2p : 2*p ≤ N := by
    have h : 2*p ≤ p*p := Nat.mul_le_mul_right p hpp.two_le
    exact h.trans (by simpa only [pow_two] using hsq)
  have hm : 3 ≤ N-p := by omega
  constructor
  · intro hex
    by_contra hn
    apply hex
    have hq : (N-p).minFac.Prime := Nat.minFac_prime (by omega)
    have hq2 : (N-p).minFac^2 ≤ N :=
      (Nat.minFac_sq_le_self (by omega) hn).trans (Nat.sub_le _ _)
    have hql : (N-p).minFac ≤ N := by
      have h2 : (N-p).minFac * (N-p).minFac ≤ N := by
        simpa only [pow_two] using hq2
      exact (Nat.le_mul_of_pos_left _ hq.pos).trans h2
    have hqnd : ¬ (N-p).minFac ∣ N := by
      intro hd
      have hd' := Nat.dvd_sub hd (Nat.minFac_dvd (N-p))
      have heq : N-(N-p) = p := by omega
      rw [heq] at hd'
      rcases (Nat.dvd_prime hpp).mp hd' with h|h
      · exact hq.ne_one h
      · exact hnd (h ▸ hd)
    change (N-p).minFac ∈ (Finset.range (N+1)).filter
      (fun p => Nat.Prime p ∧ p^2 ≤ N ∧ ¬ p ∣ N)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hq,hq2,hqnd⟩
  · intro hprime hin
    have h : (N-p).minFac ∈ (Finset.range (N+1)).filter
      (fun p => Nat.Prime p ∧ p^2 ≤ N ∧ ¬ p ∣ N) := hin
    have hl := (Finset.mem_filter.mp h).2.2.1
    rw [hprime.minFac_eq] at hl
    have ht : 3*(N-p) ≤ (N-p)*(N-p) := Nat.mul_le_mul_right (N-p) hm
    have hh : 3*(N-p) ≤ N := ht.trans (by simpa only [pow_two] using hl)
    omega

theorem Conjectures.Goldbach.ExplorepGOrbitDescent : (by
  classical
  exact ∀ N : ℕ, 16 ≤ N → Even N →
    let V := (Finset.range (N + 1)).filter (fun p => Nat.Prime p ∧ p ^ 2 ≤ N ∧ ¬ p ∣ N)
    let f := fun p : ℕ => Nat.minFac (N - p)
    ∀ w : ℕ → ℕ, V.Nonempty → (∀ p ∈ V, f p ∈ V → w (f p) < w p) → ∃ p ∈ V, Nat.Prime (N - p) ∧ ∀ x ∈ V, w p ≤ w x) := by
  classical
  intro N hN he V f w hV hdrop
  obtain ⟨p,hp,hmin⟩ := Finset.exists_min_image V w hV
  have hx : f p ∉ V := fun hv => (not_lt_of_ge (hmin (f p) hv)) (hdrop p hp hv)
  exact ⟨p,hp,(factorExit N hN he p hp).mp hx,hmin⟩
