import Mathlib

open Finset


theorem Conjectures.Goldbach.Hpz53sFit : (by
  classical
  exact
    ∀ (S : Finset ℕ) (w : ℕ → ℕ) (r E : ℕ) (c : Fin (r+1) → ℕ),
      (∑ i ∈ S, w i) + E ≤ (∑ j, c j) →
      (∀ i ∈ S, r * (w i - 1) ≤ E + ∑ h ∈ S.filter (fun h => w h < w i), w h) →
      ∃ a : ℕ → Fin (r+1), ∀ j, (∑ i ∈ S.filter (fun i => a i = j), w i) ≤ c j) := by
  classical
  intro S w r E c
  induction S using Finset.strongInduction generalizing c with
  | H S ih =>
    intro htotal hbound
    rcases S.eq_empty_or_nonempty with h|h
    · subst S
      exact ⟨fun _ => 0,by simp⟩
    obtain ⟨i,hi,hmax⟩ := exists_max_image S w h
    have ex : ∃ j, w i ≤ c j := by
      by_contra! hh
      have hpos := hh 0
      have hu : (∑ j, c j) ≤ ∑ _j : Fin (r+1), (w i-1) :=
        sum_le_sum (fun j _ => Nat.le_sub_one_of_lt (hh j))
      rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin,add_mul,one_mul] at hu
      have hs : S.filter (fun x => w x < w i) ⊆ S.erase i := by
        intro x hx
        obtain ⟨hx',hlt⟩ := mem_filter.mp hx
        exact mem_erase.mpr ⟨fun he => by subst x;omega,hx'⟩
      have hb := hbound i hi
      have hl := sum_le_sum_of_subset_of_nonneg (f := w) hs (fun _ _ _ => Nat.zero_le _)
      have he := add_sum_erase S w hi
      omega
    obtain ⟨j,hj⟩ := ex
    let d := fun k => if k = j then c k - w i else c k
    have hd : (∑ k, d k) + w i = ∑ k, c k := by
      have he (k) : d k + (if j = k then w i else 0) = c k := by
        by_cases hkj : k = j
        · subst k; simp [d,Nat.sub_add_cancel hj]
        · simp [d,hkj,Ne.symm hkj]
      have ha := sum_congr (show (univ : Finset (Fin (r+1))) = univ from rfl) (fun k _ => he k)
      simpa [sum_add_distrib] using ha
    have ht : (∑ x ∈ S.erase i, w x) + E ≤ ∑ j, d j := by
      have := add_sum_erase S w hi
      omega
    have hb (x) (hx : x ∈ S.erase i) : r * (w x-1) ≤ E +
        ∑ y ∈ (S.erase i).filter (fun y => w y < w x), w y := by
      have hx' := (mem_erase.mp hx).2
      have e : (S.erase i).filter (fun y => w y < w x) = S.filter (fun y => w y < w x) := by
        ext y
        simp only [mem_filter,mem_erase]
        have := hmax x hx'
        grind
      rw [e]
      exact hbound x hx'
    obtain ⟨a,ha⟩ := ih (S.erase i) (erase_ssubset hi) d ht hb
    refine ⟨Function.update a i j,fun k => ?_⟩
    rw [sum_filter,← add_sum_erase _ _ hi]
    have he : (∑ x ∈ S.erase i, if Function.update a i j x = k then w x else 0) =
        ∑ x ∈ (S.erase i).filter (fun x => a x = k), w x := by
      rw [sum_filter]
      exact sum_congr rfl (fun x hx => by rw [Function.update_of_ne (mem_erase.mp hx).1])
    rw [he,Function.update_self]
    specialize ha k
    by_cases hkj : k = j
    · subst k; simp only [d,ite_true] at ha ⊢;omega
    · simp [d,hkj,Ne.symm hkj] at ha ⊢
      exact ha
