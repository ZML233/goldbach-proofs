import Mathlib

open scoped BigOperators

private abbrev ledgerRough (z m : ℕ) : Prop :=
  ∀ p ≤ z, Nat.Prime p → ¬p ∣ m

private theorem ledgerPrime {z m : ℕ} (hz : z < m) (hm : m.Prime) :
    ledgerRough z m := by
  intro p hp hpp hd
  have he := (hm.dvd_iff_eq hpp.ne_one).mp hd
  omega

private theorem ledgerPair {z m p : ℕ} (hm : 0 < m) (hpz : z < p) (hp : p.Prime)
    (hd : p ∣ m) (hsq : p^2 ≤ m) (hq : (m/p).Prime) :
    ledgerRough z m ∧ ¬m.Prime ∧ p = m.minFac := by
  have hpq : p ≤ m/p := (Nat.le_div_iff_mul_le hp.pos).2 (by simpa [pow_two] using hsq)
  have he : m/p*p = m := Nat.div_mul_cancel hd
  have hdiv (r : ℕ) (hr : r.Prime) (h : r ∣ m) : p ≤ r := by
    rw [← he] at h
    rcases hr.dvd_mul.mp h with h | h
    · have h' := (hq.dvd_iff_eq hr.ne_one).mp h
      omega
    · have h' := (hp.dvd_iff_eq hr.ne_one).mp h
      omega
  refine ⟨?_,?_,?_⟩
  · intro r hz hr hh
    have := hdiv r hr hh
    omega
  · intro hmp
    have hm' := (hmp.dvd_iff_eq hp.ne_one).mp hd
    have hmore : p < p^2 := by
      have h' := Nat.mul_lt_mul_of_pos_left hp.one_lt hp.pos
      simpa [pow_two] using h'
    omega
  · exact le_antisymm (hdiv _ (Nat.minFac_prime (by have hv := hp.two_le.trans (Nat.le_of_dvd hm hd); omega)) (Nat.minFac_dvd _))
      (Nat.minFac_le_of_dvd hp.two_le hd)

private theorem ledgerMin {z m : ℕ} (hz : 2 ≤ z) (hm : z < m)
    (hub : m < (z+1)^3) (hR : ledgerRough z m) (hN : ¬m.Prime) :
    z < m.minFac ∧ m.minFac.Prime ∧ m.minFac^2 ≤ m ∧ (m/m.minFac).Prime := by
  let p := m.minFac
  let q := m/p
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hd : p ∣ m := Nat.minFac_dvd _
  have hz' : z < p := lt_of_not_ge (fun h => hR _ h hp hd)
  have hm' : 0 < m := by omega
  have hqp : p ≤ q := Nat.minFac_le_div hm' hN
  have hsq : p^2 ≤ m := Nat.minFac_sq_le_self hm' hN
  have he : q * p = m := Nat.div_mul_cancel hd
  refine ⟨hz', hp, hsq, ?_⟩
  change q.Prime
  by_contra hnq
  have hq0 : 0 < q := lt_of_lt_of_le hp.pos hqp
  have hr : q.minFac.Prime := Nat.minFac_prime (by have := hp.two_le; omega)
  have hrd : q.minFac ∣ m := by
    rw [← he]
    exact dvd_mul_of_dvd_left (Nat.minFac_dvd _) _
  have hpr : p ≤ q.minFac := Nat.minFac_le_of_dvd hr.two_le hrd
  have hqr : q.minFac^2 ≤ q := Nat.minFac_sq_le_self hq0 hnq
  have hpp : p^2 ≤ q := (Nat.pow_le_pow_left hpr 2).trans hqr
  have hcube : (z+1)^3 ≤ m := calc
    _ ≤ p^3 := Nat.pow_le_pow_left (by omega) _
    _ = p^2*p := pow_succ _ _
    _ ≤ q*p := Nat.mul_le_mul_right p hpp
    _ = m := he
  omega

private theorem ledgerCard {α : Type*} (S : Finset α) (f : α → Prop) [DecidablePred f] :
    (S.filter f).card = ∑ a ∈ S, if f a then (1 : ℕ) else 0 := by
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]

theorem Conjectures.Goldbach.Hpj18sRoughLedger : (by
  classical
  exact
    ∀ (A : Finset ℕ) (n z : ℕ), 2 ≤ z →
    (∀ a ∈ A, z < n-a ∧ n-a < (z+1)^3) →

    let C := fun (n p : ℕ) => (A.filter (fun a =>
      p ∣ (n-a) ∧ p^2 ≤ n-a ∧ Nat.Prime ((n-a)/p))).card

    (A.filter (fun a => ∀ p ≤ z, Nat.Prime p → ¬ (p ∣ (n-a)))).card =
      (A.filter (fun a => Nat.Prime (n-a))).card +
        ∑ p ∈ (Finset.Ioc z n).filter Nat.Prime, C n p) := by
  classical
  intro A n z hz hA
  dsimp only
  let P := (Finset.Ioc z n).filter Nat.Prime
  let K := fun (a p : ℕ) => p ∣ n-a ∧ p^2 ≤ n-a ∧ Nat.Prime ((n-a)/p)
  change (A.filter (fun a => ledgerRough z (n-a))).card =
    (A.filter (fun a => Nat.Prime (n-a))).card + ∑ p ∈ P, (A.filter (fun a => K a p)).card
  have hsum : (∑ p ∈ P, (A.filter (fun a => K a p)).card) =
      ∑ a ∈ A, (P.filter (fun p => K a p)).card := by
    simp_rw [ledgerCard]
    exact Finset.sum_comm
  rw [hsum, ledgerCard, ledgerCard, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a ha
  let m := n-a
  have hm : z < m := (hA a ha).1
  have hM : m < (z+1)^3 := (hA a ha).2
  have hm0 : 0 < m := by omega
  have pair (p : ℕ) (hP : p ∈ P) (hK : K a p) :
      ledgerRough z m ∧ ¬m.Prime ∧ p = m.minFac := by
    obtain ⟨hI,hp⟩ := Finset.mem_filter.mp hP
    obtain ⟨hD,hSq,hPr⟩ := hK
    exact ledgerPair hm0 (Finset.mem_Ioc.mp hI).1 hp hD hSq hPr
  change (if ledgerRough z m then 1 else 0) =
    (if m.Prime then 1 else 0) + (P.filter (fun p => K a p)).card
  by_cases hpr : m.Prime
  · have hR := ledgerPrime hm hpr
    have he : P.filter (fun p => K a p) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      exact (pair p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2).2.1 hpr
    rw [if_pos hR]
    simp [hpr,he]
  · by_cases hR : ledgerRough z m
    · obtain ⟨hzp,hpp,hSq,hq⟩ := ledgerMin hz hm hM hR hpr
      have hminP : m.minFac ∈ P :=
        Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hzp, (Nat.minFac_le hm0).trans (Nat.sub_le n a)⟩, hpp⟩
      have hminK : K a m.minFac := ⟨Nat.minFac_dvd _, hSq, hq⟩
      have he : P.filter (fun p => K a p) = {m.minFac} := by
        ext p
        constructor
        · intro hp
          exact Finset.mem_singleton.mpr (pair p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2).2.2
        · intro hp
          rw [Finset.mem_singleton.mp hp]
          exact Finset.mem_filter.mpr ⟨hminP,hminK⟩
      rw [if_pos hR]
      simp [hpr,he]
    · have he : P.filter (fun p => K a p) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro p hp
        exact hR (pair p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2).1
      simp [hR,hpr,he]
