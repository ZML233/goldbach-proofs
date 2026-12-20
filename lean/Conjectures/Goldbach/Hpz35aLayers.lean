import Mathlib

theorem Conjectures.Goldbach.Hpz35aLayers :
    ∀ (F : Finset (Finset ℕ)) (D E : Finset ℕ) (a b r : ℕ),
      (∀ X ∈ F, a ≤ (X \ D).card ∧ b ≤ (X \ E).card) →
      ((∀ X ∈ F, a+b+r+1 ≤ (X \ D).card + (X \ E).card) ↔
        (∀ j ∈ Finset.range (r+1), Disjoint
          (F.filter (fun X => (X \ D).card ≤ a+j))
          (F.filter (fun X => (X \ E).card ≤ b+(r-j))))) := by
  classical
  intro F D E a b r hlb
  constructor
  · intro hsum j hj
    rw [Finset.mem_range] at hj
    rw [Finset.disjoint_left]
    intro X hX1 hX2
    rw [Finset.mem_filter] at hX1 hX2
    have hX := hsum X hX1.1
    omega
  · intro hdisj X hXF
    by_contra hlt
    push Not at hlt
    have hXlb := hlb X hXF
    let j := (X \ D).card - a
    have hj : j ∈ Finset.range (r + 1) := by
      rw [Finset.mem_range]
      omega
    have h1 : X ∈ F.filter (fun X => (X \ D).card ≤ a + j) := by
      rw [Finset.mem_filter]
      exact ⟨hXF, by omega⟩
    have h2 : X ∈ F.filter (fun X => (X \ E).card ≤ b + (r - j)) := by
      rw [Finset.mem_filter]
      exact ⟨hXF, by omega⟩
    exact Finset.disjoint_left.mp (hdisj j hj) h1 h2
