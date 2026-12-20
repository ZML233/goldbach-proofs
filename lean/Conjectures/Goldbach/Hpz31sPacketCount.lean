import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Union
import Mathlib.Data.Int.Cast.Basic

open Finset
open scoped BigOperators

private theorem pc_alt (N : Finset ℕ) :
    (∑ J ∈ N.powerset, (-1 : ℤ)^J.card) = if N = ∅ then 1 else 0 := by
  classical
  induction N using Finset.induction_on with
  | empty => simp
  | @insert a S ha _ =>
    rw [Finset.sum_powerset_insert ha]
    have hn : (∑ F ∈ S.powerset, (-1 : ℤ)^(insert a F).card) =
        -(∑ F ∈ S.powerset, (-1 : ℤ)^F.card) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro F hF
      have h : a ∉ F := fun hf => ha (Finset.mem_powerset.mp hF hf)
      simp [Finset.card_insert_of_notMem h, pow_succ]
    rw [hn]
    simp

private theorem pc_ind (M S : Finset ℕ) (A : ℕ → Finset ℕ) :
    (if ∀ t ∈ M, (S ∩ A t).Nonempty then (1 : ℤ) else 0) =
      ∑ J ∈ M.powerset, if ∀ t ∈ J, ¬(S ∩ A t).Nonempty then (-1 : ℤ)^J.card else 0 := by
  classical
  rw [← Finset.sum_filter]
  have he : M.powerset.filter (fun J => ∀ t ∈ J, ¬(S ∩ A t).Nonempty) =
      (M.filter (fun t => ¬(S ∩ A t).Nonempty)).powerset := by
    ext J
    simp only [Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨hm, hn⟩ t ht
      exact Finset.mem_filter.mpr ⟨hm ht, hn t ht⟩
    · intro hj
      exact ⟨fun t ht => (Finset.mem_filter.mp (hj ht)).1,
        fun t ht => (Finset.mem_filter.mp (hj ht)).2⟩
  rw [he, pc_alt]
  have hh : (∀ t ∈ M, (S ∩ A t).Nonempty) ↔
      M.filter (fun t => ¬(S ∩ A t).Nonempty) = ∅ := by
    constructor
    · intro h
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro t ht
      obtain ⟨hm, hn⟩ := Finset.mem_filter.mp ht
      exact hn (h t hm)
    · intro h t ht
      by_contra hn
      exact (Finset.eq_empty_iff_forall_notMem.mp h t) (Finset.mem_filter.mpr ⟨ht, hn⟩)
  by_cases ha : ∀ t ∈ M, (S ∩ A t).Nonempty
  · simp only [if_pos ha, if_pos (hh.mp ha)]
  · simp only [if_neg ha, if_neg (mt hh.mpr ha)]

private theorem pc_avoid (Q J : Finset ℕ) (A : ℕ → Finset ℕ) (k : ℕ) :
    (Q.powersetCard k).filter (fun S => ∀ t ∈ J, ¬(S ∩ A t).Nonempty) =
      (Q \ J.biUnion A).powersetCard k := by
  classical
  ext S
  simp only [Finset.mem_filter, Finset.mem_powersetCard]
  constructor
  · rintro ⟨⟨hQ, hk⟩, hn⟩
    refine ⟨?_, hk⟩
    intro x hx
    refine Finset.mem_sdiff.mpr ⟨hQ hx, ?_⟩
    intro ht
    obtain ⟨t, hj, ha⟩ := Finset.mem_biUnion.mp ht
    exact hn t hj ⟨x, Finset.mem_inter.mpr ⟨hx, ha⟩⟩
  · rintro ⟨hQ, hk⟩
    refine ⟨⟨fun x hx => (Finset.mem_sdiff.mp (hQ hx)).1, hk⟩, ?_⟩
    rintro t hj ⟨x, hx⟩
    obtain ⟨hs, ha⟩ := Finset.mem_inter.mp hx
    exact (Finset.mem_sdiff.mp (hQ hs)).2 (Finset.mem_biUnion.mpr ⟨t, hj, ha⟩)


theorem Conjectures.Goldbach.Hpz31sPacketCount : (by
  classical
  exact
    ∀ (M Q : Finset ℕ) (A : ℕ → Finset ℕ) (k : ℕ),
      (((Q.powersetCard k).filter (fun S : Finset ℕ => ∀ t ∈ M, (S ∩ A t).Nonempty)).card : ℤ) =
        ∑ J ∈ M.powerset, (-1 : ℤ)^J.card * ((Q \ J.biUnion A).card.choose k : ℤ)) := by
  classical
  intro M Q A k
  calc
    _ = ∑ S ∈ Q.powersetCard k,
        if ∀ t ∈ M, (S ∩ A t).Nonempty then (1 : ℤ) else 0 := by
      rw [← Finset.sum_filter]; simp
    _ = ∑ S ∈ Q.powersetCard k, ∑ J ∈ M.powerset,
        if ∀ t ∈ J, ¬(S ∩ A t).Nonempty then (-1 : ℤ)^J.card else 0 := by
      exact Finset.sum_congr rfl fun S _ => pc_ind M S A
    _ = ∑ J ∈ M.powerset, ∑ S ∈ Q.powersetCard k,
        if ∀ t ∈ J, ¬(S ∩ A t).Nonempty then (-1 : ℤ)^J.card else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro J _
      rw [← Finset.sum_filter, pc_avoid, Finset.sum_const, Finset.card_powersetCard]
      simp [mul_comm]

