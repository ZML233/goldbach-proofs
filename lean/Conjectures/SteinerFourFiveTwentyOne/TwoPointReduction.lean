import Conjectures.SteinerFourFiveTwentyOne.TwoPointReduction.Base
import Conjectures.SteinerFourFiveTwentyOne.TwoPointReduction.Counting
import Conjectures.SteinerFourFiveTwentyOne.TwoPointReduction.Deletion
import Conjectures.SteinerFourFiveTwentyOne.TwoPointReduction.Triples
import Conjectures.SteinerFourFiveTwentyOne.TwoPointReduction.Pairs
import Conjectures.SteinerFourFiveTwentyOne.TwoPointReduction.Both
import Conjectures.SteinerFourFiveTwentyOne.TwoPointReduction.Single
import Conjectures.SteinerFourFiveTwentyOne.TwoPointReduction.Neither

open Reduction21

theorem Conjectures.SteinerFourFiveTwentyOne.TwoPointReduction : ∀ a b : Fin 21, a ≠ b →
    ((∃ blocks : Finset (Finset (Fin 21)),
        (∀ B ∈ blocks, B.card = 5) ∧
        (∀ T : Finset (Fin 21), T.card = 4 → ∃! B : Finset (Fin 21), B ∈ blocks ∧ T ⊆ B)) ↔
      ∃ P : Finset (Finset (Fin 21)),
        P.card = 684 ∧
        (∀ B ∈ P, B.card = 5 ∧ a ∉ B ∧ b ∉ B) ∧
        (∀ B ∈ P, ∀ C ∈ P, B ≠ C → (B ∩ C).card ≤ 3) ∧
        ∃ c : Finset (Fin 21) → Bool,
          ∀ Q R : Finset (Fin 21),
            Q.card = 4 → a ∉ Q → b ∉ Q → (∀ B ∈ P, ¬ Q ⊆ B) →
            R.card = 4 → a ∉ R → b ∉ R → (∀ B ∈ P, ¬ R ⊆ B) →
            (Q ∩ R).card = 3 → c Q ≠ c R) := by
  classical
  intro a b hab
  constructor
  · rintro ⟨D,hD⟩
    have hd : Design D := hD
    obtain ⟨hp,c,hc⟩ := forward hab hd
    refine ⟨kept a b D, countKept hab hd, hp.1, hp.2, c, ?_⟩
    exact fun Q R hq qa qb qe hr ra rb re =>
      hc Q R ⟨⟨hq,qa,qb⟩,qe⟩ ⟨⟨hr,ra,rb⟩,re⟩
  · rintro ⟨P, hn, h₁, h₂, c, hc⟩
    have hp : Packing a b P := ⟨h₁,h₂⟩
    have hcol : Color a b P c := fun Q R hq hr =>
      hc Q R hq.1.1 hq.1.2.1 hq.1.2.2 hq.2 hr.1.1 hr.1.2.1 hr.1.2.2 hr.2
    have ht := triples hab hp hcol
    have hr := pairs hab hp hn ht
    refine ⟨Finset.univ.filter (Built a b P c), ?_, ?_⟩
    · intro B hB
      rcases (Finset.mem_filter.mp hB).2 with h | ⟨Q, hq, rfl⟩ | ⟨T, hT, _, rfl⟩
      · exact (hp.1 B h).1
      · obtain ⟨⟨h,ha,hb⟩,_⟩ := hq
        split <;> simp [ha,hb,h]
      · obtain ⟨h,ha,hb⟩ := hT
        simp [hab,ha,hb,h]
    · intro Q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases ha : a ∈ Q
      · by_cases hb : b ∈ Q
        · exact both hab hp hr Q hq ha hb
        · exact single hab hp ht Q hq (.inl ⟨ha,hb⟩)
      · by_cases hb : b ∈ Q
        · exact single hab hp ht Q hq (.inr ⟨ha,hb⟩)
        · exact neither hab hp Q ⟨hq,ha,hb⟩
