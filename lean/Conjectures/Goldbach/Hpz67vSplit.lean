import Mathlib

theorem Conjectures.Goldbach.Hpz67vSplit : (by
  classical
  exact
    ∀ (e : ℕ → ℚ) (p m : ℕ), Nat.Prime p → 0 < m → Nat.Coprime p m →
      let H := fun n : ℕ => ∑ d ∈ n.divisors, e d
      let R := ∑ d ∈ m.divisors.erase 1, e (p*d)
      H (p*m) = H m + e p + R ∧
      ((∀ a b n : ℕ, Nat.Prime a → Nat.Prime b → a ≠ b → a ∣ n → b ∣ n → e n = 0) → R = 0)) := by
  classical
  intro e p m hp hm hcop
  dsimp only
  set D : Finset ℕ := m.divisors with hD
  set Ip : Finset ℕ := D.image (fun d => p * d) with hIp
  have hpm : ¬ p ∣ m := hp.coprime_iff_not_dvd.mp hcop
  have hp0 : p ≠ 0 := hp.pos.ne'
  have hmne : m ≠ 0 := by omega
  have hpm0 : p * m ≠ 0 := Nat.mul_ne_zero hp0 hmne
  have hdiv : (p * m).divisors = D ∪ Ip := by
    ext x
    simp only [Finset.mem_union, hD, hIp, Finset.mem_image, Nat.mem_divisors]
    constructor
    · rintro ⟨hxdiv, -⟩
      by_cases hpx : p ∣ x
      · obtain ⟨k, rfl⟩ := hpx
        right
        refine ⟨k, ⟨?_, hmne⟩, rfl⟩
        obtain ⟨t, ht⟩ := hxdiv
        refine ⟨t, ?_⟩
        apply Nat.mul_left_cancel hp.pos
        calc p * m = p * k * t := ht
          _ = p * (k * t) := by ring
      · left
        have hcopxp : Nat.Coprime x p := (hp.coprime_iff_not_dvd.mpr hpx).symm
        have h2 : x ∣ m * p := by
          rw [mul_comm]
          exact hxdiv
        exact ⟨Nat.Coprime.dvd_of_dvd_mul_right hcopxp h2, hmne⟩
    · rintro (⟨hx, -⟩ | ⟨k, ⟨hk, -⟩, rfl⟩)
      · exact ⟨hx.trans (Nat.dvd_mul_left m p), hpm0⟩
      · obtain ⟨t, rfl⟩ := hk
        exact ⟨⟨t, by ring⟩, hpm0⟩
  have hdisj : Disjoint D Ip := by
    rw [Finset.disjoint_left]
    intro x hxD hxIp
    have hxd : x ∣ m := (Nat.mem_divisors.mp (hD ▸ hxD)).1
    simp only [hIp, Finset.mem_image] at hxIp
    obtain ⟨k, -, rfl⟩ := hxIp
    exact hpm (dvd_trans (dvd_mul_right p k) hxd)
  constructor
  · have hsum : (∑ x ∈ (p * m).divisors, e x) = (∑ x ∈ D, e x) + (∑ x ∈ Ip, e x) := by
      rw [hdiv]
      exact Finset.sum_union hdisj
    have himg : (∑ x ∈ Ip, e x) = ∑ d ∈ D, e (p * d) := by
      rw [hIp]
      exact Finset.sum_image (fun a _ b _ h => Nat.mul_left_cancel hp.pos h)
    have h1D : 1 ∈ D := by
      rw [hD]
      exact Nat.one_mem_divisors.mpr hmne
    have herase : (∑ d ∈ D, e (p * d)) = e p + ∑ d ∈ D.erase 1, e (p * d) := by
      have h := Finset.add_sum_erase D (fun d => e (p * d)) h1D
      simpa [Nat.mul_one] using h.symm
    rw [show (∑ x ∈ (p * m).divisors, e x) = ∑ x ∈ D, e x + ∑ x ∈ Ip, e x from hsum, himg, herase]
    ring
  · intro hzero
    apply Finset.sum_eq_zero
    intro d hd
    simp only [hD, Finset.mem_erase, Nat.mem_divisors] at hd
    obtain ⟨hdne, hdm, -⟩ := hd
    obtain ⟨q, hqprime, hqd⟩ := Nat.exists_prime_and_dvd hdne
    have hqm : q ∣ m := hqd.trans hdm
    have hqp : q ≠ p := by
      intro h
      exact hpm (h ▸ hqm)
    exact hzero p q (p * d) hp hqprime (Ne.symm hqp) (dvd_mul_right p d)
      (dvd_mul_of_dvd_right hqd p)
