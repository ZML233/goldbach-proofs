import Mathlib

open scoped BigOperators

namespace ShortDivAux

private lemma sum_ite_one_eq_card_filter (s : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] :
    (∑ r ∈ s, if p r then (1 : ℕ) else 0) = (s.filter p).card := by
  rw [Finset.card_filter]

end ShortDivAux

theorem Conjectures.Goldbach.Hpm18sShortDivisors : (by
  classical
  exact
    ∀ (R : Finset ℕ) (z : ℕ), 2 ≤ z →
    (∀ r ∈ R, z < r ∧ r < (z+1)^4 ∧ ∀ p ≤ z, Nat.Prime p → ¬ (p ∣ r)) →
    let D := fun r : ℕ => r.primeFactors.filter (fun p => p^2 ≤ r)

    (∀ r ∈ R, (D r).card ≤ 3 ∧ ((D r).card = 3 → (∏ p ∈ D r, p) = r)) ∧
    (R.filter Nat.Prime).card + (∑ r ∈ R, (D r).card) +
      (R.filter (fun r => (D r).card = 3)).card =
      R.card + ∑ r ∈ R, Nat.choose (D r).card 2) := by
  classical
  intro R z hz hR
  let D : ℕ → Finset ℕ := fun r => r.primeFactors.filter (fun p => p^2 ≤ r)
  change (∀ r ∈ R, (D r).card ≤ 3 ∧ ((D r).card = 3 → (∏ p ∈ D r, p) = r)) ∧
    (R.filter Nat.Prime).card + (∑ r ∈ R, (D r).card) +
      (R.filter (fun r => (D r).card = 3)).card =
      R.card + ∑ r ∈ R, Nat.choose (D r).card 2
  have hDmem : ∀ r p, p ∈ D r ↔ p ∈ r.primeFactors ∧ p^2 ≤ r := by
    intro r p
    change p ∈ r.primeFactors.filter (fun p => p^2 ≤ r) ↔ _
    rw [Finset.mem_filter]
  have hDsub : ∀ r, D r ⊆ r.primeFactors := by
    intro r p hp
    exact (hDmem r p).1 hp |>.1
  have hrpos : ∀ r ∈ R, 0 < r := by
    intro r hr
    have h1 := (hR r hr).1
    omega
  have hrge3 : ∀ r ∈ R, 3 ≤ r := by
    intro r hr
    have h1 := (hR r hr).1
    omega
  have hgtR : ∀ r ∈ R, ∀ p ∈ r.primeFactors, z < p := by
    intro r hr p hp
    have hno := (hR r hr).2.2
    have hpP := Nat.prime_of_mem_primeFactors hp
    have hpdiv := Nat.dvd_of_mem_primeFactors hp
    by_contra hle
    exact hno p (by omega) hpP hpdiv
  have hge1 : ∀ r ∈ R, ∀ p ∈ r.primeFactors, z + 1 ≤ p := by
    intro r hr p hp
    have := hgtR r hr p hp
    omega
  have hprod_ge : ∀ (r : ℕ) (S : Finset ℕ), r ∈ R → S ⊆ r.primeFactors →
      (z + 1)^S.card ≤ ∏ p ∈ S, p := by
    intro r S hr hS
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
        have hS' : S ⊆ r.primeFactors := fun x hx => hS (Finset.mem_insert_of_mem hx)
        have haP : a ∈ r.primeFactors := hS (Finset.mem_insert_self a S)
        have hgea : z + 1 ≤ a := hge1 r hr a haP
        have ih' := ih hS'
        calc
          (z + 1)^(insert a S).card = (z + 1)^S.card * (z + 1) := by
            rw [Finset.card_insert_of_notMem ha, pow_succ]
          _ ≤ (∏ p ∈ S, p) * a := Nat.mul_le_mul ih' hgea
          _ = a * ∏ p ∈ S, p := by rw [Nat.mul_comm]
          _ = ∏ p ∈ insert a S, p := by rw [Finset.prod_insert ha]
  have hprod_dvd : ∀ (r : ℕ), ∀ S ⊆ r.primeFactors, (∏ p ∈ S, p) ∣ r := by
    intro r S hS
    exact (Finset.prod_dvd_prod_of_subset S r.primeFactors (fun p => p) hS).trans
      (Nat.prod_primeFactors_dvd r)
  have hpart1 : ∀ r ∈ R, (D r).card ≤ 3 ∧ ((D r).card = 3 → (∏ p ∈ D r, p) = r) := by
    intro r hr
    have hrp0 : 0 < r := hrpos r hr
    have hrub : r < (z + 1)^4 := (hR r hr).2.1
    have hDsubP : D r ⊆ r.primeFactors := hDsub r
    have hDle : (D r).card ≤ 3 := by
      by_contra hnot
      have h4 : 4 ≤ (D r).card := by omega
      obtain ⟨S, hSD, hScard⟩ := Finset.exists_subset_card_eq (s := D r) (n := 4) h4
      have hSP : S ⊆ r.primeFactors := fun p hp => hDsubP (hSD hp)
      have hge := hprod_ge r S hr hSP
      rw [hScard] at hge
      have hdvd := hprod_dvd r S hSP
      have hle : (∏ p ∈ S, p) ≤ r := Nat.le_of_dvd hrp0 hdvd
      omega
    refine ⟨hDle, ?_⟩
    intro hDcard
    have hDdvd : (∏ p ∈ D r, p) ∣ r := hprod_dvd r (D r) hDsubP
    have hprod_eq : (∏ p ∈ D r, p) * (r / (∏ p ∈ D r, p)) = r :=
      Nat.mul_div_cancel' hDdvd
    by_contra hne
    have hq_ne1 : r / (∏ p ∈ D r, p) ≠ 1 := by
      intro hq1
      apply hne
      rw [hq1, Nat.mul_one] at hprod_eq
      exact hprod_eq
    have hq_ne0 : r / (∏ p ∈ D r, p) ≠ 0 := by
      intro hq0
      rw [hq0, Nat.mul_zero] at hprod_eq
      omega
    have hqpos : 0 < r / (∏ p ∈ D r, p) := Nat.pos_of_ne_zero hq_ne0
    have hqgt1 : 1 < r / (∏ p ∈ D r, p) := by omega
    obtain ⟨t, htP, htq⟩ := Nat.exists_prime_and_dvd hq_ne1
    have htdiv : t ∣ r := by
      rw [← hprod_eq]
      exact dvd_mul_of_dvd_right htq (∏ p ∈ D r, p)
    have htmem : t ∈ r.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨htP, htdiv, ne_of_gt hrp0⟩
    have htge : z + 1 ≤ t := hge1 r hr t htmem
    have htleq : t ≤ r / (∏ p ∈ D r, p) := Nat.le_of_dvd hqpos htq
    have hge3 := hprod_ge r (D r) hr hDsubP
    rw [hDcard] at hge3
    have hmul1 : (z + 1)^3 * (z + 1) ≤ (∏ p ∈ D r, p) * t := Nat.mul_le_mul hge3 htge
    have hmul2 : (∏ p ∈ D r, p) * t ≤ (∏ p ∈ D r, p) * (r / (∏ p ∈ D r, p)) :=
      Nat.mul_le_mul_left _ htleq
    have hbig : (z + 1)^4 ≤ r := by
      calc
        (z + 1)^4 = (z + 1)^3 * (z + 1) := by rw [pow_succ]
        _ ≤ (∏ p ∈ D r, p) * t := hmul1
        _ ≤ (∏ p ∈ D r, p) * (r / (∏ p ∈ D r, p)) := hmul2
        _ = r := hprod_eq
    omega
  refine ⟨hpart1, ?_⟩
  have hpoint : ∀ r ∈ R,
      (if r.Prime then (1 : ℕ) else 0) + (D r).card +
        (if (D r).card = 3 then 1 else 0) =
      1 + Nat.choose (D r).card 2 := by
    intro r hr
    have hDsubP : D r ⊆ r.primeFactors := hDsub r
    have hDle : (D r).card ≤ 3 := (hpart1 r hr).1
    by_cases hrp : r.Prime
    · have hDempty : D r = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro p hp
        have hpmem := hDsubP hp
        have hpf : p = r := by
          have h := hpmem
          rw [hrp.primeFactors] at h
          simpa using h
        have hp2 : p^2 ≤ r := (hDmem r p).1 hp |>.2
        rw [hpf, pow_two] at hp2
        have hr3 := hrge3 r hr
        have hge := Nat.mul_le_mul_right r hr3
        have hlt : r < 3 * r := by omega
        omega
      rw [if_pos hrp, hDempty]
      simp [Nat.choose]
    · have hk1 : 1 ≤ (D r).card := by
        have hrne1 : r ≠ 1 := by have := hrge3 r hr; omega
        have hrne0 : r ≠ 0 := by have := hrge3 r hr; omega
        have hpP : Nat.Prime (Nat.minFac r) := Nat.minFac_prime hrne1
        have hpdvd : Nat.minFac r ∣ r := Nat.minFac_dvd r
        have hq_ne1 : r / Nat.minFac r ≠ 1 := by
          intro hq1
          have hmul := Nat.mul_div_cancel' hpdvd
          rw [hq1, Nat.mul_one] at hmul
          exact hrp (hmul ▸ hpP)
        obtain ⟨t, htP, htq⟩ := Nat.exists_prime_and_dvd hq_ne1
        have hq_ne0 : r / Nat.minFac r ≠ 0 := by
          intro hq0
          have hmul := Nat.mul_div_cancel' hpdvd
          rw [hq0, Nat.mul_zero] at hmul
          omega
        have hqpos : 0 < r / Nat.minFac r := Nat.pos_of_ne_zero hq_ne0
        have htdiv : t ∣ r := by
          rw [← Nat.mul_div_cancel' hpdvd]
          exact dvd_mul_of_dvd_right htq (Nat.minFac r)
        have hp_le_t : Nat.minFac r ≤ t := Nat.minFac_le_of_dvd htP.two_le htdiv
        have ht_le_q : t ≤ r / Nat.minFac r := Nat.le_of_dvd hqpos htq
        have hp2 : (Nat.minFac r)^2 ≤ r := by
          rw [pow_two]
          have hmul := Nat.mul_div_cancel' hpdvd
          have := Nat.mul_le_mul_left (Nat.minFac r) (Nat.le_trans hp_le_t ht_le_q)
          simpa [hmul] using this
        have hpmem : Nat.minFac r ∈ r.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hpP, hpdvd, hrne0⟩
        have hpD : Nat.minFac r ∈ D r := (hDmem r (Nat.minFac r)).mpr ⟨hpmem, hp2⟩
        exact Finset.card_pos.mpr ⟨Nat.minFac r, hpD⟩
      have hk123 : (D r).card = 1 ∨ (D r).card = 2 ∨ (D r).card = 3 := by omega
      rw [if_neg hrp]
      rcases hk123 with hk | hk | hk <;> rw [hk] <;> norm_num [Nat.choose]
  calc
    (R.filter Nat.Prime).card + (∑ r ∈ R, (D r).card) +
        (R.filter (fun r => (D r).card = 3)).card
        = (∑ r ∈ R, (if r.Prime then (1 : ℕ) else 0)) + (∑ r ∈ R, (D r).card) +
            (∑ r ∈ R, (if (D r).card = 3 then (1 : ℕ) else 0)) := by
          rw [← ShortDivAux.sum_ite_one_eq_card_filter R Nat.Prime,
            ← ShortDivAux.sum_ite_one_eq_card_filter R (fun r => (D r).card = 3)]
    _ = ∑ r ∈ R, ((if r.Prime then (1 : ℕ) else 0) + (D r).card +
            (if (D r).card = 3 then 1 else 0)) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    _ = ∑ r ∈ R, (1 + Nat.choose (D r).card 2) := by
          apply Finset.sum_congr rfl
          intro r hr
          exact hpoint r hr
    _ = R.card + ∑ r ∈ R, Nat.choose (D r).card 2 := by
          rw [Finset.sum_add_distrib]
          congr 1
          simp

