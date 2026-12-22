import Mathlib

theorem Conjectures.QuadraticPrimes.AtgBlockPrimes : (by
  classical
  exact ∀ (X : ℕ) (A B C : Finset ℕ), 1 ≤ X →
      A ∪ B ∪ C = ((Finset.Icc 2 (2*X)).filter Nat.Prime) →
      let I := Finset.Ioc X (2*X)
      let H := fun (P : Finset ℕ) => I.filter fun n => ∃ p ∈ P, p ∣ n^2+1
      (I.filter fun n => Nat.Prime (n^2+1)).card + (H A).card + (H B).card +
        (H C).card + (H A ∩ H B ∩ H C).card =
        X + (H A ∩ H B).card + (H A ∩ H C).card + (H B ∩ H C).card) := by
  classical
  intro X A B C hX h I H
  have hu (D E : Finset ℕ) : H (D ∪ E) = H D ∪ H E := by
    ext n
    simp only [H,Finset.mem_filter,Finset.mem_union]
    constructor
    · rintro ⟨hn,p,hp|hp,d⟩
      · exact .inl ⟨hn,p,hp,d⟩
      · exact .inr ⟨hn,p,hp,d⟩
    · rintro (⟨hn,p,hp,d⟩|⟨hn,p,hp,d⟩)
      · exact ⟨hn,p,.inl hp,d⟩
      · exact ⟨hn,p,.inr hp,d⟩
  have eq : H A ∪ H B ∪ H C = I.filter (fun n => ¬ Nat.Prime (n^2+1)) := by
    rw [← hu,← hu,h]
    ext n
    simp only [H,Finset.mem_filter,Finset.mem_Icc]
    refine and_congr_right fun hn => ?_
    obtain ⟨l,u⟩ := Finset.mem_Ioc.mp hn
    constructor
    · rintro ⟨p,⟨⟨a,b⟩,hp⟩,d⟩ pr
      rcases pr.eq_one_or_self_of_dvd p d with e|e
      · omega
      nlinarith
    · intro np
      have pos : 1 < n^2+1 := by nlinarith
      have hp := Nat.minFac_prime (show n^2+1 ≠ 1 by omega)
      have hs := Nat.minFac_sq_le_self (by omega : 0 < n^2+1) np
      have le : (n^2+1).minFac ≤ n := by
        by_contra! e
        nlinarith
      exact ⟨_,⟨⟨hp.two_le,le.trans u⟩,hp⟩,Nat.minFac_dvd _⟩
  have t := Finset.card_filter_add_card_filter_not (s := I) (fun n => Nat.Prime (n^2+1))
  rw [← eq, show I.card = X by unfold I;rw [Nat.card_Ioc];omega] at t
  have a := Finset.card_union_add_card_inter (H A) (H B)
  have b := Finset.card_union_add_card_inter (H A ∪ H B) (H C)
  rw [Finset.union_inter_distrib_right] at b
  have c := Finset.card_union_add_card_inter (H A ∩ H C) (H B ∩ H C)
  rw [show H A ∩ H C ∩ (H B ∩ H C) = H A ∩ H B ∩ H C by ext; simp only [Finset.mem_inter];tauto] at c
  omega
