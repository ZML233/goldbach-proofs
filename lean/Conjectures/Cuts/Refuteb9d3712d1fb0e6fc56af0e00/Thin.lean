import Conjectures.Cuts.Refuteb9d3712d1fb0e6fc56af0e00.Hit

/-!
SPDX-License-Identifier: Apache-2.0

Separate a bounded part of the basic neighborhoods by minimizing the
number of remaining ranks on an unbounded family. No ordering of the
points within a layer is needed.
-/

open Set Order

namespace Refute336HL
noncomputable section

def high (μ : Ω) (F : Finset TsabanPt) : Finset TsabanPt :=
  F.filter (fun y => μ ≤ rank y)

def ranks (μ : Ω) (F : Finset TsabanPt) : Finset Ω :=
  (high μ F).image rank

theorem mem_ranks {μ β : Ω} {F : Finset TsabanPt} :
    β ∈ ranks μ F ↔ ∃ y ∈ high μ F, rank y = β :=
  Finset.mem_image

theorem shrink_ranks {μ ν : Ω} {F : Finset TsabanPt}
    (h : ∃ β ∈ ranks μ F, β ≤ ν) : (ranks (succ ν) F).card < (ranks μ F).card := by
  obtain ⟨β, hβ, hβν⟩ := h
  obtain ⟨y, hy, he⟩ := mem_ranks.mp hβ
  have hμ : μ ≤ β := he ▸ (Finset.mem_filter.mp hy).2
  apply Finset.card_lt_card
  constructor
  · intro γ hγ
    obtain ⟨z, hz, rfl⟩ := mem_ranks.mp hγ
    obtain ⟨hzF, hzr⟩ := Finset.mem_filter.mp hz
    exact mem_ranks.mpr ⟨z, Finset.mem_filter.mpr
      ⟨hzF, (hμ.trans hβν).trans ((le_succ _).trans hzr)⟩, rfl⟩
  · intro hsub
    obtain ⟨z, hz, hr⟩ := mem_ranks.mp (hsub hβ)
    have ht : ν < rank z := (lt_succ _).trans_le (Finset.mem_filter.mp hz).2
    exact (ht.trans_le (hr.le.trans hβν)).false

/-- After deleting a bounded initial segment of ranks, even the smallest
remaining rank escapes each countable bound off a countable set of indices. -/
theorem thin_ranks (G : Ω → Finset TsabanPt) :
    ∃ μ : Ω, ∃ k : ℕ, ∃ S : Set Ω, ¬BddAbove S ∧
      (∀ ξ ∈ S, (ranks μ (G ξ)).card = k) ∧
      ∀ ν, (S ∩ {ξ | ∃ β ∈ ranks μ (G ξ), β ≤ ν}).Countable := by
  classical
  let P := fun k : ℕ => ∃ μ : Ω, ∃ S : Set Ω, ¬BddAbove S ∧
    ∀ ξ ∈ S, (ranks μ (G ξ)).card = k
  have hex : ∃ k, P k := by
    obtain ⟨k, hk⟩ := exists_not_bddAbove_fiber (S := univ) not_bddAbove_univ
      (fun ξ => (ranks ⊥ (G ξ)).card)
    exact ⟨k, ⊥, _, hk, fun _ h => h.2⟩
  obtain ⟨μ, S, hs, hc⟩ := Nat.find_spec hex
  refine ⟨μ, Nat.find hex, S, hs, hc, fun ν => ?_⟩
  by_contra hn
  obtain ⟨j, hj⟩ := exists_not_bddAbove_fiber (not_bddAbove_iff_not_countable.mpr hn)
    (fun ξ => (ranks (succ ν) (G ξ)).card)
  have hp : P j := ⟨succ ν, _, hj, fun _ h => h.2⟩
  obtain ⟨ξ, hξ, _⟩ := not_bddAbove_iff.mp hj ⊥
  have heq : (ranks (succ ν) (G ξ)).card = j := hξ.2
  have hlt := shrink_ranks (μ := μ) (ν := ν) (F := G ξ) hξ.1.2
  rw [hc ξ hξ.1.1, heq] at hlt
  exact (Nat.find_min hex hlt) hp

theorem enumerate_ranks {k : ℕ} (s : Finset Ω) (h : s.card = k) :
    ∃ r : Fin k → Ω, Function.Injective r ∧ ∀ β, β ∈ s ↔ ∃ i, r i = β := by
  subst k
  let e := s.equivFin.symm
  refine ⟨fun i => (e i).val, Subtype.val_injective.comp e.injective, fun β => ⟨?_, ?_⟩⟩
  · intro hβ
    obtain ⟨i, hi⟩ := e.surjective ⟨β, hβ⟩
    exact ⟨i, congrArg Subtype.val hi⟩
  · rintro ⟨i, rfl⟩
    exact (e i).property

/-- Match all high coordinates on any given unbounded subfamily. -/
theorem hit_high {μ : Ω} {k : ℕ} {S : Set Ω} (x : Ω → TsabanPt)
    (G : Ω → Finset TsabanPt) (hs : ¬BddAbove S)
    (hc : ∀ ξ ∈ S, (ranks μ (G ξ)).card = k)
    (hrare : ∀ ν, (S ∩ {ξ | ∃ β ∈ ranks μ (G ξ), β ≤ ν}).Countable)
    (hlate : ∀ T : Set Ω, ¬BddAbove T → ∀ ν, ∃ η ∈ T, ν < η ∧ ν < rank (x η)) :
    ∃ ξ ∈ S, ∃ η ∈ S, ξ < η ∧
      ∀ y ∈ high μ (G ξ), (memS y (x η) ↔ memS y (x ξ)) := by
  classical
  choose! r hr he using fun ξ h => enumerate_ranks _ (hc ξ h)
  choose t ht using fun ξ (i : Fin k) => pattern_exists (x ξ) (high μ (G ξ)) (r ξ i)
  choose! bound hb using fun ξ h => exists_kronecker_bound (r ξ) (hr ξ h) (t ξ)
  obtain ⟨n, hn⟩ := exists_not_bddAbove_fiber hs bound
  let T := S ∩ bound ⁻¹' {n}
  have hlarge (ν : Ω) : ∃ ξ ∈ T, ∀ i, ν < r ξ i := by
    obtain ⟨ξ, ⟨hξ, hnot⟩, _⟩ := not_bddAbove_iff.mp
      (not_bddAbove_diff hn (hrare ν)) ν
    refine ⟨ξ, hξ, fun i => ?_⟩
    by_contra! hle
    exact hnot ⟨hξ.1, r ξ i, (he ξ hξ.1 _).mpr ⟨i, rfl⟩, hle⟩
  have hf : ∀ ξ ∈ T, ∀ y ∈ high μ (G ξ), ∃ i, rank y = r ξ i := by
    intro ξ hξ y hy
    obtain ⟨i, hi⟩ := (he ξ hξ.1 _).mp (mem_ranks.mpr ⟨y, hy, rfl⟩)
    exact ⟨i, hi.symm⟩
  have hk (ξ) (hξ : ξ ∈ T) : Hits (r ξ) (t ξ) n := by
    have heq : bound ξ = n := hξ.2
    rw [← heq]
    exact hb ξ hξ.1
  obtain ⟨ξ, hξ, η, hη, hlt, hmatch⟩ := hit_tuple T x (fun ξ => high μ (G ξ)) r t
    (hlate T hn) hlarge hf (fun ξ _ => ht ξ) hk
  exact ⟨ξ, hξ.1, η, hη.1, hlt, hmatch⟩

end
end Refute336HL
