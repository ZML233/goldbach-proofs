import Mathlib

theorem Conjectures.Goldbach.ExplorepGFiberSpacing : (by
  classical
  exact ∀ N : ℕ, 16 ≤ N → Even N →
    let V := (Finset.range (N + 1)).filter (fun p => Nat.Prime p ∧ p ^ 2 ≤ N ∧ ¬ p ∣ N)
    let f := fun p : ℕ => Nat.minFac (N - p)
    ∀ q ∈ V, ∀ p ∈ V, ∀ r ∈ V, p < r → f p = q → f r = q → 2 * q ∣ r - p ∧ 2 * q + p ≤ r) := by
  classical
  intro N hN he V f q hq p hp r hr hpr hfp hfr
  have hprop (x : ℕ) (hx : x ∈ V) : x ≤ N ∧ Nat.Prime x ∧ x ≠ 2 := by
    have hx' : x ∈ (Finset.range (N+1)).filter
      (fun x => Nat.Prime x ∧ x^2 ≤ N ∧ ¬ x ∣ N) := hx
    obtain ⟨hl,hprime,_,hnd⟩ := Finset.mem_filter.mp hx'
    refine ⟨by have := Finset.mem_range.mp hl; omega,hprime,?_⟩
    rintro rfl
    exact hnd (even_iff_two_dvd.mp he)
  obtain ⟨hpl,hpp,hp2⟩ := hprop p hp
  obtain ⟨hrl,hrp,hr2⟩ := hprop r hr
  obtain ⟨_,hqp,hq2⟩ := hprop q hq
  have hd₁ : q ∣ N-p := hfp ▸ (Nat.minFac_dvd (N-p) : f p ∣ N-p)
  have hd₂ : q ∣ N-r := hfr ▸ (Nat.minFac_dvd (N-r) : f r ∣ N-r)
  have hdq := Nat.dvd_sub hd₁ hd₂
  rw [show N-p-(N-r)=r-p by omega] at hdq
  have hpodd := hpp.odd_of_ne_two hp2
  have hrodd := hrp.odd_of_ne_two hr2
  have hd2 : 2 ∣ r-p := by
    rcases hpodd with ⟨a,ha⟩
    rcases hrodd with ⟨b,hb⟩
    refine ⟨b-a,?_⟩
    omega
  have hcop : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hqp).mpr (Ne.symm hq2)
  have hd := hcop.mul_dvd_of_dvd_of_dvd hd2 hdq
  have hl := Nat.le_of_dvd (show 0 < r-p by omega) hd
  exact ⟨hd,by omega⟩
