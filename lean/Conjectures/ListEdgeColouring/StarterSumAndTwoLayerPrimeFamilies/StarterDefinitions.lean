import Mathlib

open scoped Classical BigOperators
open Finset

namespace StarterResearch

def isStarter (p : ℕ) (A : Finset (Sym2 (Fin (p-1)))) : Prop :=
  (∀ e ∈ A, ¬ e.IsDiag) ∧
  (∀ e ∈ A, ∀ f ∈ A, e ≠ f → ∀ v : Fin (p-1), ¬ (v ∈ e ∧ v ∈ f)) ∧
  (∀ v : Fin (p-1), ∃ e ∈ A, v ∈ e) ∧
  (∀ d : ZMod p, d ≠ 0 → ∃ a b : Fin (p-1),
    s(a, b) ∈ A ∧ ((a.val + 1 : ZMod p) - (b.val + 1 : ZMod p) = d))

noncomputable def starters (p : ℕ) : Finset (Finset (Sym2 (Fin (p-1)))) :=
  (univ : Finset (Finset (Sym2 (Fin (p-1))))).filter (isStarter p)

noncomputable def starterSign (p : ℕ) (A : Finset (Sym2 (Fin (p-1)))) : ℤ :=
  (-1 : ℤ) ^ ((A.powersetCard 2).filter (fun P =>
    ∃ a b c d : Fin (p-1), a < b ∧ b < c ∧ c < d ∧ s(a, c) ∈ P ∧ s(b, d) ∈ P)).card

noncomputable def signedStarterCount (p : ℕ) : ℤ :=
  ∑ A ∈ starters p, starterSign p A

@[simp] theorem mem_starters {p : ℕ} {A : Finset (Sym2 (Fin (p-1)))} :
    A ∈ starters p ↔ isStarter p A := by simp [starters]

theorem starter_vertices {p : ℕ} {A : Finset (Sym2 (Fin (p-1)))} (hA : isStarter p A) :
    A.biUnion Sym2.toFinset = univ := by
  ext v
  simpa only [Finset.mem_biUnion,Sym2.mem_toFinset,mem_univ,iff_true] using hA.2.2.1 v

theorem starter_double_card {p : ℕ} {A : Finset (Sym2 (Fin (p-1)))} (hA : isStarter p A) :
    2*A.card=p-1 := by
  have h := starter_vertices hA
  have hd : Set.PairwiseDisjoint (↑A : Set (Sym2 (Fin (p-1)))) (fun e => Sym2.toFinset e) := by
    intro e he f hf hne
    exact Finset.disjoint_left.mpr fun v hv hw =>
      hA.2.1 e he f hf hne v ⟨Sym2.mem_toFinset.mp hv, Sym2.mem_toFinset.mp hw⟩
  calc
    _ = ∑ e ∈ A, e.toFinset.card := by
      rw [Finset.sum_congr rfl (fun e he => Sym2.card_toFinset_of_not_isDiag e (hA.1 e he))]
      simp [Nat.mul_comm]
    _ = (A.biUnion Sym2.toFinset).card := (Finset.card_biUnion hd).symm
    _ = p-1 := by rw [h, Finset.card_univ,Fintype.card_fin]

theorem starter_card {p : ℕ} {A : Finset (Sym2 (Fin (p-1)))} (hA : isStarter p A) :
    A.card=(p-1)/2 := by
  have := starter_double_card hA
  omega


end StarterResearch
