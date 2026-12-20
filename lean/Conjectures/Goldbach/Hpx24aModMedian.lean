import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith

theorem Conjectures.Goldbach.Hpx24aModMedian : (by
  classical
  exact
    ∀ (Q G : Finset ℕ) (b : ℕ) (y : ℕ → ℤ) (m t : ℤ),
      G ⊆ Q → (Q \ G).card ≤ b →
      Q.card ≤ 2 * (Q.filter (fun i => y i ≤ m)).card →
      Q.card ≤ 2 * (Q.filter (fun i => m ≤ y i)).card →
      (((Q.card + 1) / 2 - b : ℕ) : ℤ) * |m-t| ≤ ∑ i ∈ G, |y i-t|) := by
  classical
  intro Q G b y m t hG hb hlo hhi
  have bound (P : ℕ → Prop) [DecidablePred P]
      (hP : Q.card ≤ 2 * (Q.filter P).card)
      (hterm : ∀ i, P i → |m - t| ≤ |y i - t|) :
      (((Q.card + 1) / 2 - b : ℕ) : ℤ) * |m-t| ≤ ∑ i ∈ G, |y i-t| := by
    let A := G.filter P
    have hsub : Q.filter P ⊆ A ∪ (Q \ G) := by
      intro i hi
      obtain ⟨hiQ, hiP⟩ := Finset.mem_filter.mp hi
      by_cases hiG : i ∈ G
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hiG, hiP⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hiQ, hiG⟩)
    have hc : (Q.filter P).card ≤ A.card + (Q \ G).card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hn : (Q.card + 1) / 2 - b ≤ A.card := by omega
    have hz : (((Q.card + 1) / 2 - b : ℕ) : ℤ) ≤ (A.card : ℤ) := by
      exact_mod_cast hn
    calc
      _ ≤ (A.card : ℤ) * |m-t| := mul_le_mul_of_nonneg_right hz (abs_nonneg _)
      _ = ∑ _i ∈ A, |m-t| := by simp
      _ ≤ ∑ i ∈ A, |y i-t| := Finset.sum_le_sum fun i hi => hterm i (Finset.mem_filter.mp hi).2
      _ ≤ ∑ i ∈ G, |y i-t| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by
          intro i _ _
          exact abs_nonneg _)
  rcases le_total m t with hm | hm
  · refine bound (fun i => y i ≤ m) hlo ?_
    intro i hi
    rw [abs_of_nonpos (sub_nonpos.mpr hm), abs_of_nonpos (sub_nonpos.mpr (hi.trans hm))]
    omega
  · refine bound (fun i => m ≤ y i) hhi ?_
    intro i hi
    rw [abs_of_nonneg (sub_nonneg.mpr hm), abs_of_nonneg (sub_nonneg.mpr (hm.trans hi))]
    omega
