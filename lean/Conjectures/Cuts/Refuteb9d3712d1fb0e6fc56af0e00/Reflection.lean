import Conjectures.Cuts.Refuteb9d3712d1fb0e6fc56af0e00.Coloring

/-!
SPDX-License-Identifier: Apache-2.0

Refinement of Moore's oscillation argument for the hereditary construction in
B. Tsaban, arXiv 2609.08039v4, Announcement 5.1. The chain calculation adapts
Lucas Wiman's Apache-2.0 formalization of Moore's lemma in topology-by-example.

First select the entire finite chain above the cut. Only then choose a representative
below the cut. This allows extra countably coded tests depending on the chain.
-/

open Set Order

namespace Refute336HL
open OmegaOne
noncomputable section

/-- Uniformity on a whole family of possible last choices of the lower tuple. -/
theorem uniform_chain {k : ℕ} (A : Set (Fin k → Ω)) (B : Set Ω)
    (hA : ∀ γ, ∃ a ∈ A, ∀ i, γ < a i) (hB : ∀ γ, ∃ b ∈ B, γ < b)
    (δ : Ω) (hδ : IsSuccLimit δ)
    (hEq : StepEq coherentSeq lowerTrace A B δ)
    (hGt : StepGt coherentSeq lowerTrace A B δ) (n : ℕ) :
    ∃ a ∈ A, (∀ i, δ ≤ a i) ∧ ∃ b : Fin (n + 1) → Ω,
      (∀ m, b m ∈ B ∧ δ ≤ b m) ∧ ∃ θ < δ,
      ∀ a' : Fin k → Ω, (∀ i, θ < a' i ∧ a' i < δ) →
        (∀ i, ∀ ξ < θ, coherentSeq (a' i) ξ = coherentSeq (a i) ξ) →
        ∀ i m, oscMoore (a' i) (b m) = oscMoore (a' i) (b 0) + (m : ℕ) := by
  have he := coherentFTO_coherentSeq
  have hL := lowerTraceAxioms
  have hδ0 : ⊥ < δ := hδ.bot_lt
  obtain ⟨a₀, ha₀, ha₀δ⟩ := hA δ
  obtain ⟨b₀, hb₀, hb₀δ⟩ := hB δ
  obtain ⟨a, b, hmem, hsub, hagr, hmax, hcnt⟩ :=
    exists_chain coherentSeq lowerTrace A B hEq hGt a₀ ha₀ (fun i => (ha₀δ i).le) b₀ hb₀ hb₀δ.le n
  obtain ⟨γ₀, hγ₀δ, hγ₀⟩ := exists_gt_of_finite hδ
    (S := (⋃ m, {ξ | ξ < δ ∧ coherentSeq (b m) ξ ≠ coherentSeq δ ξ}) ∪
      ↑(lowerTrace δ (b (Fin.last n))))
    ((finite_iUnion fun m => he.finite_ne' (hmem m).2.2.2).union
      (lowerTrace δ _).finite_toSet)
    (by
      rintro x (hx | hx)
      · obtain ⟨m, hm⟩ := mem_iUnion.1 hx
        exact hm.1
      · exact hL.lt_of_mem hδ0 hx)
  obtain ⟨γ, hγδ, hγ⟩ := hL.limit δ hδ γ₀ hγ₀δ
  refine ⟨a (Fin.last n), (hmem _).1, (hmem _).2.1, b, fun m => (hmem m).2.2,
    max γ γ₀, max_lt hγδ hγ₀δ, ?_⟩
  intro a' ha'δ ha'eq
  have ha'γ : ∀ i, γ < a' i := fun i => (le_max_left γ γ₀).trans_lt (ha'δ i).1
  have hLbm : ∀ m, ∀ x ∈ lowerTrace δ (b m), x < γ₀ := fun m x hx =>
    hγ₀ x (Or.inr ((hsub m (Fin.last n) (Fin.le_last m)).1 hx))
  have hbm : ∀ m, ∀ ξ, γ₀ < ξ → ξ < δ → coherentSeq (b m) ξ = coherentSeq δ ξ := fun m ξ h1 h2 => by
    by_contra hne
    exact lt_asymm h1 (hγ₀ ξ (Or.inl (mem_iUnion.2 ⟨m, h2, hne⟩)))
  have key : ∀ i m, oscMoore (a' i) (b m) =
      oscList (coherentSeq (a 0 i)) (coherentSeq (b 0)) ((lowerTrace δ (b 0)).sort (· ≤ ·)) + m +
        oscList (coherentSeq (a' i)) (coherentSeq δ) ((lowerTrace (a' i) δ).sort (· ≤ ·)) := by
    intro i m
    have ha'0 : ⊥ < a' i := bot_le.trans_lt (ha'δ i).1
    have hLa : ∀ y ∈ lowerTrace (a' i) δ, γ₀ < y ∧ y < δ := fun y hy =>
      ⟨hγ (a' i) (ha'γ i) (ha'δ i).2 y hy, (hL.lt_of_mem ha'0 hy).trans (ha'δ i).2⟩
    have hsep : ∀ x ∈ lowerTrace δ (b m), ∀ y ∈ lowerTrace (a' i) δ, x < y := fun x hx y hy =>
      (hLbm m x hx).trans (hLa y hy).1
    have hcat : lowerTrace (a' i) (b m) = lowerTrace δ (b m) ∪ lowerTrace (a' i) δ := by
      rw [hL.concat (a' i) δ (b m) (ha'δ i).2.le (hmem m).2.2.2 hsep, Finset.union_comm]
    have hagm : ∀ x ∈ lowerTrace δ (b m), coherentSeq (a' i) x = coherentSeq (a m i) x := fun x hx => by
      rw [ha'eq i x ((hLbm m x hx).trans_le (le_max_right _ _))]
      exact ((hagr m (Fin.last n) (Fin.le_last m)).1 i).of_mem hx
    unfold oscMoore osc
    rw [hcat, sort_union_of_lt _ _ hsep, oscList_append_of_last_gt _ (fun x hx => ?_),
      oscList_congr (s := coherentSeq (a m i)) (t := coherentSeq (b m))
        (fun x hx => hagm x (by simpa using hx)) (fun _ _ => rfl),
      hcnt m i,
      oscList_congr (l := (lowerTrace (a' i) δ).sort (· ≤ ·)) (s := coherentSeq (a' i))
        (t := coherentSeq δ) (fun _ _ => rfl)
        (fun y hy => hbm m y (hLa y (by simpa using hy)).1 (hLa y (by simpa using hy)).2)]
    obtain ⟨hxL, hxmax⟩ := getLast?_sort hx
    obtain ⟨x', hx'L, hx'max, hx'gt⟩ := hmax m i
    have hxx' : x = x' := le_antisymm (hx'max x hxL) (hxmax x' hx'L)
    subst hxx'
    rw [hagm x hxL]
    exact hx'gt
  intro i m
  rw [key i m, key i 0, Fin.val_zero]
  omega

/-- At each countable stage the additional test can be chosen from a countable
family. Closing under witnesses for all of them lets us preserve any such test
while matching a restriction of the coherent sequence. -/
theorem reflect_tests {k : ℕ} {T : Type} [Countable T] (S : Set Ω) (r : Ω → Fin k → Ω)
    (test : Ω → T → Ω → Prop) :
    ∃ F : Ω → Set Ω, (∀ ν, (F ν).Countable) ∧ ∀ δ, ClosedUnder F δ →
      ∀ ν < δ, ∀ t, ∀ ξ ∈ S, (∀ i, δ ≤ r ξ i) → test ν t ξ →
      ∃ ξ' ∈ S, ξ' < δ ∧ (∀ i, ν < r ξ' i ∧ r ξ' i < δ) ∧ test ν t ξ' ∧
        ∀ i, ∀ α < ν, coherentSeq (r ξ' i) α = coherentSeq (r ξ i) α := by
  classical
  let R := fun ν ξ i => restr coherentSeq ν (r ξ i)
  have hc (ν : Ω) : (range (R ν)).Countable := by
    exact (countable_pi (fun _ : Fin k => countable_range_restr coherentFTO_coherentSeq ν)).mono
      (by rintro _ ⟨ξ, rfl⟩ i; exact ⟨r ξ i, rfl⟩)
  let P := fun ν (p : T × (Fin k → Ω → ℕ)) (ξ : Ω) =>
    ξ ∈ S ∧ (∀ i, ν < r ξ i) ∧ test ν p.1 ξ ∧ R ν ξ = p.2
  let pick := fun ν p => if h : ∃ ξ, P ν p ξ then h.choose else (⊥ : Ω)
  let bound := fun ν p => max (pick ν p) (Finset.univ.sup (r (pick ν p)))
  refine ⟨fun ν => bound ν '' (univ ×ˢ range (R ν)),
    fun ν => (countable_univ.prod (hc ν)).image _, ?_⟩
  intro δ hd ν hν t ξ hξ hr ht
  let p := (t, R ν ξ)
  have hP : ∃ i, P ν p i := ⟨ξ, hξ, fun i => hν.trans_le (hr i), ht, rfl⟩
  have hp : P ν p (pick ν p) := by
    simp only [pick, dite_eq_left hP]
    exact hP.choose_spec
  have hb : bound ν p < δ := hd ν hν _ ⟨p, ⟨trivial, ⟨ξ, rfl⟩⟩, rfl⟩
  obtain ⟨h1, h2⟩ := max_lt_iff.mp hb
  exact ⟨pick ν p, hp.1, h1, fun i => ⟨hp.2.1 i,
    (Finset.le_sup (f := r (pick ν p)) (Finset.mem_univ i)).trans_lt h2⟩, hp.2.2.1,
    fun i _ h => eq_of_restr_eq (congrFun hp.2.2.2 i) h⟩

/-- Find a limit simultaneously supporting the chain construction and the
additional reflection operations. -/
theorem common_limit {k : ℕ} (A : Set (Fin k → Ω)) (B : Set Ω)
    {F : Ω → Set Ω} (hF : ∀ ν, (F ν).Countable) :
    ∃ δ, IsSuccLimit δ ∧ ClosedUnder F δ ∧ StepEq coherentSeq lowerTrace A B δ ∧
      StepGt coherentSeq lowerTrace A B δ := by
  obtain ⟨F₁, hF₁, h₁⟩ := exists_stepEq coherentSeq lowerTrace A B
    coherentFTO_coherentSeq lowerTraceAxioms
  obtain ⟨F₂, hF₂, h₂⟩ := exists_stepGt coherentSeq lowerTrace A B
    coherentFTO_coherentSeq lowerTraceAxioms
  obtain ⟨δ, -, hδ, hcl, hcof⟩ := exists_closedUnder (F₁ ⊔ F₂ ⊔ F)
    (fun ν ↦ ((hF₁ ν).union (hF₂ ν)).union (hF ν)) ⊥
  have hcl₁₂ := (closedUnder_union.1 hcl).1
  refine ⟨δ, hδ, (closedUnder_union.1 hcl).2, h₁ δ hδ (closedUnder_union.1 hcl₁₂).1,
    h₂ δ hδ (closedUnder_union.1 hcl₁₂).2 ?_⟩
  intro β hβ
  obtain ⟨δ', h1, h2, h3, h4⟩ := hcof β hβ
  exact ⟨δ', h1, h2, h3, (closedUnder_union.1 (closedUnder_union.1 h4).1).2⟩

end
end Refute336HL
