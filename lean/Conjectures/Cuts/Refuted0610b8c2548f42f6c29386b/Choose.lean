import Conjectures.Cuts.Refuted0610b8c2548f42f6c29386b.MaynardSieveBase
open Finset
namespace MidpointSieve
lemma choose_ap {K : ℕ} {h : Fin K → ℕ} (hadm : Admissible h) (D Q v : ℕ)
    (hQ : 0 < Q) (hc : ∀ i, Nat.Coprime (v+h i) Q) :
    ∃ v0 : ℕ, v0 ≡ v [MOD Q] ∧ ∀ i, Nat.Coprime (v0+h i) (sieveModulus D) := by
  have hgen : ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) →
      ∃ v : ℕ, v < ∏ p ∈ P, p ∧ ∀ p ∈ P, ∀ i : Fin K, ¬ (p ∣ v + h i) := by
    intro P hP
    induction P using Finset.induction_on with
    | empty =>
      refine ⟨0, by simp, fun p hp => absurd hp (Finset.notMem_empty p)⟩
    | insert q P hq ih =>
      have hqp : q.Prime := hP q (mem_insert_self q P)
      have hP' : ∀ p ∈ P, p.Prime := fun p hp => hP p (mem_insert_of_mem hp)
      obtain ⟨v1, _, hv1⟩ := ih hP'
      obtain ⟨r, hr⟩ := hadm q hqp
      set M := ∏ p ∈ P, p
      have hM_pos : 0 < M := Finset.prod_pos fun p hp => (hP' p hp).pos
      have hcop : Nat.Coprime q M :=
        Nat.Coprime.prod_right fun p hp => (Nat.coprime_primes hqp (hP' p hp)).mpr (fun heq => hq (heq ▸ hp))
      let res := Nat.chineseRemainder hcop r v1
      have hQM_pos : 0 < q * M := Nat.mul_pos hqp.pos hM_pos
      refine ⟨res.val % (q * M), ?_, ?_⟩
      · rw [Finset.prod_insert hq]; exact Nat.mod_lt _ hQM_pos
      intro p hp i
      have hmod_q : res.val % (q * M) ≡ r [MOD q] := by
        have h1 : res.val % (q * M) ≡ res.val [MOD q] :=
          (Nat.mod_modEq res.val (q * M)).of_dvd (dvd_mul_right q M)
        exact h1.trans res.property.1
      have hmod_M : res.val % (q * M) ≡ v1 [MOD M] := by
        have h1 : res.val % (q * M) ≡ res.val [MOD M] :=
          (Nat.mod_modEq res.val (q * M)).of_dvd (dvd_mul_left M q)
        exact h1.trans res.property.2
      rw [mem_insert] at hp
      rcases hp with rfl | hpP
      · intro hdvd
        have h0 : (res.val % (p * M) + h i) ≡ r + h i [MOD p] := hmod_q.add_right (h i)
        have hd2 : p ∣ r + h i := (Nat.ModEq.dvd_iff h0 (dvd_refl p)).mp hdvd
        exact hr i hd2
      · intro hdvd
        have hpM : p ∣ M := Finset.dvd_prod_of_mem id hpP
        have h0 : (res.val % (q * M) + h i) ≡ v1 + h i [MOD p] := (hmod_M.of_dvd hpM).add_right (h i)
        have hd2 : p ∣ v1 + h i := (Nat.ModEq.dvd_iff h0 (dvd_refl p)).mp hdvd
        exact hv1 p hpP i hd2

  let P := (Finset.Icc 2 D).filter fun p => Nat.Prime p ∧ ¬p ∣ Q
  have hprime (p) (hp : p ∈ P) := (mem_filter.mp hp).2.1
  obtain ⟨v1, _, hv1⟩ := hgen P hprime
  have hcop : Nat.Coprime Q (∏ p ∈ P, p) :=
    Nat.Coprime.prod_right fun p hp =>
      ((hprime p hp).coprime_iff_not_dvd.mpr (mem_filter.mp hp).2.2).symm
  let u := Nat.chineseRemainder hcop v v1
  refine ⟨u.val, u.property.1, fun i => coprime_sieveModulus_iff.mpr ?_⟩
  intro p hpp hd
  by_contra! hle
  by_cases hp : p ∣ Q
  · have hm := (u.property.1.of_dvd hp).add_right (h i)
    have hx : p ∣ v + h i := (Nat.ModEq.dvd_iff hm (dvd_refl p)).mp hd
    exact hpp.not_dvd_one (show p ∣ 1 by
      rw [← (hc i).gcd_eq_one]
      exact Nat.dvd_gcd hx hp)
  · have hpP : p ∈ P := mem_filter.mpr ⟨mem_Icc.mpr ⟨hpp.two_le, hle⟩, hpp, hp⟩
    have hpM : p ∣ ∏ q ∈ P, q := Finset.dvd_prod_of_mem id hpP
    have hm := (u.property.2.of_dvd hpM).add_right (h i)
    exact hv1 p hpP i ((Nat.ModEq.dvd_iff hm (dvd_refl p)).mp hd)
end MidpointSieve

-- Adapted from R32TaoZieglerPartialSumsets/MaynardSieveBase.lean (Apache-2.0).
-- Chinese remaindering now preserves the specified residue v modulo Q.
