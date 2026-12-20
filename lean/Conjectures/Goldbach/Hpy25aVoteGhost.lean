import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

open Finset
open scoped BigOperators

namespace VoteGhost

private theorem bucket_sum (E : Finset ℕ) (x : ℕ → ℤ) (i q : ℕ)
    (hi : i ∈ E) (g : ℕ → ℤ) (hg : ∀ j, x j = 0 → g j = 0) :
    (∑ j ∈ E.filter (fun j => i % q = j % q), g j) =
      g i + ∑ j ∈ (E.filter (fun j => j ≠ i ∧ x j ≠ 0)).filter
        (fun j => i % q = j % q), g j := by
  classical
  let B := E.filter (fun j => i % q = j % q)
  have hiB : i ∈ B := by simp [B,hi]
  let C := (E.filter (fun j => j ≠ i ∧ x j ≠ 0)).filter
        (fun j => i % q = j % q)
  have hC : C = (B.erase i).filter (fun j => x j ≠ 0) := by
    ext j
    simp only [C,B,mem_filter,mem_erase]
    tauto
  change (∑ j ∈ B, g j) = g i + ∑ j ∈ C, g j
  have he : (∑ j ∈ B.erase i, if x j ≠ 0 then g j else 0) =
      ∑ j ∈ B.erase i, g j := by
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hx : x j = 0
    · simp [hx,hg j hx]
    · simp [hx]
  have hcEq : (∑ j ∈ (B.erase i).filter (fun j => x j ≠ 0), g j) =
      ∑ j ∈ B.erase i, g j := by rw [Finset.sum_filter,he]
  rw [hC,hcEq]
  exact (Finset.add_sum_erase _ _ hiB).symm

private theorem ghost_collision (E : Finset ℕ) (x : ℕ → ℤ) (i q : ℕ) (v : ℤ)
    (hi : i ∈ E) (hv : v ≠ x i)
    (h₀ : v = ∑ j ∈ E.filter (fun j => i % q = j % q), x j)
    (h₁ : (i:ℤ)*v = ∑ j ∈ E.filter (fun j => i % q = j % q), (j:ℤ)*x j) :
    2 ≤ ((E.filter (fun j => j ≠ i ∧ x j ≠ 0)).filter
        (fun j => i % q = j % q)).card := by
  classical
  let C := (E.filter (fun j => j ≠ i ∧ x j ≠ 0)).filter
        (fun j => i % q = j % q)
  have h0 : v = x i + ∑ j ∈ C, x j := h₀.trans (bucket_sum E x i q hi x (fun _ h => h))
  have h1 : (i:ℤ)*v = (i:ℤ)*x i + ∑ j ∈ C, (j:ℤ)*x j :=
    h₁.trans (bucket_sum E x i q hi (fun j => (j:ℤ)*x j) (fun j h => by simp [h]))
  change 2 ≤ C.card
  by_contra hh
  by_cases he : C.card = 0
  · have he' := Finset.card_eq_zero.mp he
    apply hv
    simpa [he'] using h0
  · have hc : C.card = 1 := by omega
    obtain ⟨j,hj⟩ := Finset.card_eq_one.mp hc
    have hjC : j ∈ C := by simp [hj]
    have hD := (Finset.mem_filter.mp (Finset.mem_filter.mp hjC).1).2
    rw [hj,Finset.sum_singleton] at h0 h1
    rw [h0,mul_add] at h1
    have hmul : ((j:ℤ)-(i:ℤ))*x j = 0 := by rw [sub_mul]; omega
    have hjneq : (j:ℤ) ≠ (i:ℤ) := by exact_mod_cast hD.1
    exact (mul_eq_zero.mp hmul).elim (fun h => hjneq (sub_eq_zero.mp h)) hD.2

private theorem incidence (D Q : Finset ℕ) (P : ℕ → ℕ → Prop) [DecidableRel P] :
    (∑ q ∈ Q, (D.filter (fun j => P j q)).card) =
      ∑ j ∈ D, (Q.filter (fun q => P j q)).card := by
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Finset.sum_comm

end VoteGhost

theorem Conjectures.Goldbach.Hpy25aVoteGhost : (by
  classical
  exact
    ∀ (E Q F : Finset ℕ) (r : ℕ) (x : ℕ → ℤ) (i : ℕ) (v : ℤ)
        (a b : ℕ → ℤ),
      i ∈ E → v ≠ 0 → F ⊆ Q →
      let D := E.filter (fun j => j ≠ i ∧ x j ≠ 0)
      let B := fun q => E.filter (fun j => i % q = j % q)
      let V := Q.filter (fun q => a q = v ∧ b q = (i : ℤ) * v)
      (∀ j ∈ D, (Q.filter (fun q => i % q = j % q)).card ≤ r) →
      (∀ q ∈ Q \ F, a q = (∑ j ∈ B q, x j) ∧ b q = (∑ j ∈ B q, (j : ℤ) * x j)) →
      v ≠ x i → 2 * V.card ≤ r * D.card + 2 * F.card) := by
  classical
  intro E Q F r x i v a b hi hv hF D B V hcol hex hghost
  let W := V \ F
  have hW : W ⊆ Q := by
    intro q hq
    exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hq).1).1
  have hW2 : ∀ q ∈ W, 2 ≤ (D.filter (fun j => i % q = j % q)).card := by
    intro q hq
    obtain ⟨hqV,hqF⟩ := Finset.mem_sdiff.mp hq
    obtain ⟨hqQ,ha,hb⟩ := Finset.mem_filter.mp hqV
    obtain ⟨ha',hb'⟩ := hex q (Finset.mem_sdiff.mpr ⟨hqQ,hqF⟩)
    exact VoteGhost.ghost_collision E x i q v hi hghost (ha.symm.trans ha') (hb.symm.trans hb')
  have hsum : 2 * W.card ≤ r * D.card := by
    calc
      2 * W.card = ∑ q ∈ W, 2 := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm] <;> rfl
      _ ≤ ∑ q ∈ W, (D.filter (fun j => i % q = j % q)).card := Finset.sum_le_sum hW2
      _ = ∑ j ∈ D, (W.filter (fun q => i % q = j % q)).card :=
        VoteGhost.incidence D W (fun j q => i % q = j % q)
      _ ≤ ∑ j ∈ D, r := by
        apply Finset.sum_le_sum
        intro j hj
        exact (Finset.card_le_card (Finset.filter_subset_filter _ hW)).trans (hcol j hj)
      _ = r * D.card := by rw [Finset.sum_const,nsmul_eq_mul,mul_comm] <;> rfl
  have hV : V.card ≤ W.card + F.card := by
    have he : (V \ (V ∩ F)).card + (V ∩ F).card = V.card :=
      Finset.card_sdiff_add_card_eq_card Finset.inter_subset_left
    have he' : V \ (V ∩ F) = W := by
      ext q
      simp [W]
    rw [he'] at he
    have hle := Finset.card_le_card (Finset.inter_subset_right (s₁ := V) (s₂ := F))
    omega
  omega
