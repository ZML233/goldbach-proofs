import Mathlib

theorem Conjectures.Goldbach.RoughSharedPrimeLoss : (by
  classical
  exact ∀ (N k z : ℕ) (S : Finset ℕ),
    1 ≤ N → 1 ≤ k → 1 ≤ z → z^k ≤ N →
    S ⊆ Finset.Icc 2 N →
    (∀ n ∈ S, N < n.minFac^k) →
    z * (S.filter (fun n => 1 < Nat.gcd n N)).card ≤ (k-1) * N) := by
  intro N k z S hN hk hz hzN hS hr
  let T := N.primeFactors.filter (fun p => N < p^k)
  have ht : T.card ≤ k-1 := by
    by_contra! hc
    have hn : T.Nonempty := Finset.card_pos.mp (by omega)
    let p := T.min' hn
    have hp : p ∈ T := Finset.min'_mem T hn
    have hP := (Finset.mem_filter.mp hp).2
    have hpos : 0 < p := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos
    have hd : (∏ q ∈ T, q) ∣ N :=
      dvd_trans (Finset.prod_dvd_prod_of_subset T N.primeFactors (fun q => q)
        (Finset.filter_subset _ _)) (Nat.prod_primeFactors_dvd N)
    apply (not_le.mpr hP)
    calc
      p^k ≤ p^T.card := Nat.pow_le_pow_right hpos (by omega)
      _ = ∏ _q ∈ T, p := by simp
      _ ≤ ∏ q ∈ T, q := Finset.prod_le_prod (fun q hq => Finset.min'_le T q hq)
      _ ≤ N := Nat.le_of_dvd hN hd
  let M := fun p : ℕ => (Finset.Ioc 0 N).filter (fun n => p ∣ n)
  have hsub : S.filter (fun n => 1 < Nat.gcd n N) ⊆ T.biUnion M := by
    intro n hn
    obtain ⟨hs,hg⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn2,hnN⟩ := Finset.mem_Icc.mp (hS hs)
    let p := (Nat.gcd n N).minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hd : p ∣ Nat.gcd n N := Nat.minFac_dvd _
    have hpn := dvd_trans hd (Nat.gcd_dvd_left n N)
    have hpN := dvd_trans hd (Nat.gcd_dvd_right n N)
    refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨?_,?_⟩, ?_⟩
    · exact Nat.mem_primeFactors.mpr ⟨hp,hpN,by omega⟩
    · exact (hr n hs).trans_le (Nat.pow_le_pow_left (Nat.minFac_le_of_dvd hp.two_le hpn) k)
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega,hnN⟩,hpn⟩
  apply (Nat.mul_le_mul_left z ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)).trans
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ _p ∈ T, N := by
      apply Finset.sum_le_sum
      intro p hp
      have hzp : z ≤ p := by
        by_contra! hl
        exact (not_le.mpr (Finset.mem_filter.mp hp).2) ((Nat.pow_le_pow_left hl.le k).trans hzN)
      change z * ((Finset.Ioc 0 N).filter (fun n => p ∣ n)).card ≤ N
      rw [Nat.Ioc_filter_dvd_card_eq_div]
      exact (Nat.mul_le_mul_right _ hzp).trans (Nat.mul_div_le N p)
    _ = T.card * N := by simp
    _ ≤ _ := Nat.mul_le_mul_right N ht
