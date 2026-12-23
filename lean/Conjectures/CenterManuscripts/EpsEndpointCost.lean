import Mathlib

theorem Conjectures.CenterManuscripts.EpsEndpointCost : (
by
  classical
  exact ∀ (N h : ℕ) (P : ℕ → Prop) [DecidablePred P], ((Finset.Icc 1 N).filter P).card ≤ ((Finset.Icc 1 (N-h)).filter P).card + h) := by
  classical
  intro N h P _
  let A := (Finset.Icc 1 N).filter P
  let B := (Finset.Icc 1 (N - h)).filter P
  change A.card ≤ B.card + h
  have hsub : A ⊆ B ∪ Finset.Ioc (N - h) N := by
    intro x hx
    rw [Finset.mem_filter, Finset.mem_Icc] at hx
    rcases hx with ⟨hxI, hxP⟩
    rcases hxI with ⟨hx1, hxN⟩
    rw [Finset.mem_union]
    by_cases hle : x ≤ N - h
    · left
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_Icc.mpr ⟨hx1, hle⟩, hxP⟩
    · right
      rw [Finset.mem_Ioc]
      exact ⟨by omega, hxN⟩
  calc A.card ≤ (B ∪ Finset.Ioc (N - h) N).card := Finset.card_le_card hsub
    _ ≤ B.card + (Finset.Ioc (N - h) N).card := Finset.card_union_le _ _
    _ ≤ B.card + h := by
        have hcard : (Finset.Ioc (N - h) N).card = N - (N - h) := by
          rw [Nat.card_Ioc]
        have hle : N - (N - h) ≤ h := by omega
        omega
