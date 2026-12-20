import Mathlib

open Finset


theorem Conjectures.Goldbach.Hpz53sObstruct : (by
  classical
  exact
    ∀ (S : Finset ℕ) (w : ℕ → ℕ) (r E t : ℕ), 0 < t →
      (∃ i ∈ S, t ≤ w i) →
      E + (∑ i ∈ S.filter (fun i => w i < t), w i) < r * (t-1) →
      ∃ c : Fin (r+1) → ℕ, (∑ j, c j) = (∑ i ∈ S, w i) + E ∧
        ∀ a : ℕ → Fin (r+1), ∃ j, c j < ∑ i ∈ S.filter (fun i => a i = j), w i) := by
  classical
  intro S w r E t ht hex hbad
  have splitCap (n m : ℕ) (h : m ≤ n*(t-1)) :
      ∃ d : Fin n → ℕ, (∑ j, d j) = m ∧ ∀ j, d j < t := by
    induction n generalizing m with
    | zero =>
      simp only [zero_mul] at h
      exact ⟨fun _ => 0,by simp [show m=0 by omega],fun _ => ht⟩
    | succ n ih =>
      rw [Nat.succ_mul] at h
      obtain ⟨d,hd,hlt⟩ := ih (m-(t-1)) (by omega)
      refine ⟨Fin.cases (min m (t-1)) d,?_,?_⟩
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cases_zero,Fin.cases_succ,hd]
        omega
      · intro j
        cases j using Fin.cases with
        | zero => simp only [Fin.cases_zero]; omega
        | succ j => simpa using hlt j
  let L := S.filter (fun i => w i < t)
  let H := S.filter (fun i => ¬ w i < t)
  have he : (∑ i ∈ L, w i) + (∑ i ∈ H, w i) = ∑ i ∈ S, w i :=
    sum_filter_add_sum_filter_not _ _ _
  obtain ⟨i,hi,hw⟩ := hex
  have hpos := single_le_sum (f := w) (s := H) (fun _ _ => Nat.zero_le _)
    (show i ∈ H from mem_filter.mpr ⟨hi,by omega⟩)
  obtain ⟨d,hd,hlt⟩ := splitCap r (E + (∑ i ∈ L,w i) + 1) (Nat.succ_le_of_lt hbad)
  let c : Fin (r+1) → ℕ := Fin.cases ((∑ i ∈ H,w i)-1) d
  refine ⟨c,?_,?_⟩
  · rw [Fin.sum_univ_succ]
    simp only [c,Fin.cases_zero,Fin.cases_succ,hd]
    omega
  · intro a
    by_contra! ha
    have hs : H ⊆ S.filter (fun i => a i = 0) := by
      intro x hx
      obtain ⟨hxs,hxt⟩ := mem_filter.mp hx
      refine mem_filter.mpr ⟨hxs,?_⟩
      have hle := (single_le_sum (f := w) (s := S.filter (fun i => a i = a x))
        (fun _ _ => Nat.zero_le _) (mem_filter.mpr ⟨hxs,rfl⟩)).trans (ha (a x))
      cases hax : a x using Fin.cases with
      | zero => rfl
      | succ j =>
        rw [hax] at hle
        have hu : c j.succ < t := by simpa [c] using hlt j
        omega
    have hle := (sum_le_sum_of_subset_of_nonneg (f := w) hs
      (fun _ _ _ => Nat.zero_le _)).trans (ha 0)
    simp only [c,Fin.cases_zero] at hle
    omega
