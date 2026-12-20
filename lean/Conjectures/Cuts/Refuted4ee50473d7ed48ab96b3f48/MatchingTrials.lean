import Conjectures.Cuts.Refuted4ee50473d7ed48ab96b3f48.Bounded

namespace Drift.Matching

open Finset GN06.Translate GN06.Translate.Bounded
open scoped Classical
noncomputable section

variable {X S : Finset ℕ} {T F : ℕ → Finset ℕ} {w : ℕ → ℕ} {m : ℕ}

def active (S : Finset ℕ) (v : ℕ → ℕ) : Finset ℕ := S.filter fun q => v q = 0

def allowed (T F : Finset ℕ) (q u : ℕ) : Prop :=
  (q ∈ T → u = 0) ∧ (q ∈ F → u ≠ 0)

def eligible (T F A : Finset ℕ) : Prop := T ⊆ A ∧ Disjoint A F

def levels (m : ℕ) (_ : ℕ) : Finset ℕ := range m

/-- Use w copies of each item, with the same local acceptance test for each copy. -/
def trials (X : Finset ℕ) (w : ℕ → ℕ) (T F : ℕ → Finset ℕ) : Sheet (Σ _ : ℕ, ℕ) where
  items := X.sigma fun p => range (w p)
  ok := fun i => allowed (T i.1) (F i.1)

theorem ok_iff {U V : Finset ℕ} {v : ℕ → ℕ} (hU : U ⊆ S) :
    (∀ q ∈ S, allowed U V q (v q)) ↔ eligible U V (active S v) := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun h q hq => ⟨?_, ?_⟩⟩
  · intro q hq
    exact mem_filter.mpr ⟨hU hq, (h q (hU hq)).1 hq⟩
  · apply disjoint_left.mpr
    intro q hq hf
    obtain ⟨hs, he⟩ := mem_filter.mp hq
    exact (h q hs).2 hf he
  · intro ht
    exact (mem_filter.mp (h.1 ht)).2
  · intro hf he
    exact disjoint_left.mp h.2 (mem_filter.mpr ⟨hq,he⟩) hf

theorem copies_card (X : Finset ℕ) (w : ℕ → ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (((X.sigma (α := fun _ => ℕ) fun p => range (w p)).filter fun i => P i.1).card) =
    ∑ p ∈ X with P p, w p := by
  rw [card_filter, sum_sigma, sum_filter]
  apply sum_congr rfl
  intro p _
  by_cases h : P p <;> simp [h]

theorem trials_pass (hT : ∀ p ∈ X, T p ⊆ S) (v : ℕ → ℕ) :
    ((trials X w T F).pass S v).card =
    ∑ p ∈ X with eligible (T p) (F p) (active S v), w p := by
  unfold Sheet.pass trials
  rw [copies_card X w (fun p => ∀ q ∈ S, allowed (T p) (F p) q (v q))]
  congr 1
  exact filter_congr fun p hp => ok_iff (hT p hp)

theorem trials_cost (hw : ∀ p ∈ X, w p ≤ m^7)
    (hc : ∀ q, (X.filter fun p => q ∈ T p ∪ F p).card ≤ 101)
    (q u : ℕ) :
    (((trials X w T F).bad q u).card:ℝ) ≤ 101 * (m:ℝ)^7 := by
  let Y := X.filter fun p => ¬ allowed (T p) (F p) q u
  have hy : Y ⊆ (X.filter fun p => q ∈ T p ∪ F p) := by
    intro p hp
    obtain ⟨hx,hn⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨hx,?_⟩
    by_contra he
    exact hn ⟨fun ht => False.elim (he (mem_union_left _ ht)),
      fun hf => False.elim (he (mem_union_right _ hf))⟩
  have hs : ∑ p ∈ Y, w p ≤ 101 * m^7 := calc
    _ ≤ ∑ _p ∈ Y, m^7 := sum_le_sum fun p hp => hw p (mem_filter.mp hp).1
    _ = Y.card * m^7 := by rw [sum_const, smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ ((card_le_card hy).trans (hc q))
  unfold Sheet.bad trials
  rw [copies_card X w (fun p => ¬ allowed (T p) (F p) q u)]
  exact_mod_cast hs

end
end Drift.Matching
