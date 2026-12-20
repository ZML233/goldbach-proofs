import Mathlib

theorem Conjectures.Goldbach.Hpz76sLevels : (by
  classical
  exact
    ∀ (P : Finset ℕ) (z : ℕ → ℤ) (d : ℕ),
      (∀ i ∈ P, |z i| ≤ 1) →
      let S := fun l r : ℕ => P ∩ Finset.Ico l r
      let T := fun l r => ∑ i ∈ S l r, z i
      ((∀ l r, |T l r| ≤ (d:ℤ)) ↔
        (∃ f : ℕ → ℕ, (∀ i ∈ P, z i ≠ 0 → f i < d) ∧
          ∀ l r, ∀ k < d,
            let v := ∑ i ∈ (S l r).filter (fun i => f i = k), z i
            |v| ≤ 1 ∧ 0 ≤ v * T l r ∧ (T l r = 0 → v = 0)))) := by
  intro P z d hz S T
  have hz' : ∀ i ∈ P, z i = -1 ∨ z i = 0 ∨ z i = 1 := by
    intro i hi
    have := hz i hi
    rw [abs_le] at this
    omega
  have step : ∀ (g : ℕ → ℤ) (l r : ℕ), l ≤ r →
      ∑ i ∈ P ∩ Finset.Ico l (r+1), g i = (∑ i ∈ P ∩ Finset.Ico l r, g i) + if r ∈ P then g r else 0 := by
    intro g l r hlr
    rw [Nat.Ico_succ_right_eq_insert_Ico hlr]
    by_cases hr : r ∈ P
    · rw [Finset.inter_insert_of_mem hr, Finset.sum_insert (by simp), if_pos hr, add_comm]
    · rw [Finset.inter_insert_of_notMem hr, if_neg hr, add_zero]
  have empty : ∀ l r, r ≤ l → P ∩ Finset.Ico l r = ∅ := by
    intro l r hlr
    rw [Finset.Ico_eq_empty_of_le hlr, Finset.inter_empty]
  have Tdef : ∀ l r, T l r = ∑ i ∈ P ∩ Finset.Ico l r, z i := fun l r => rfl
  set s : ℕ → ℤ := fun n => T 0 n with hs
  have sstep : ∀ n, s (n+1) = s n + if n ∈ P then z n else 0 := by
    intro n
    simp only [hs, Tdef]
    exact step z 0 n (Nat.zero_le n)
  have Tlr : ∀ l r, l ≤ r → T l r = s r - s l := by
    intro l r hlr
    induction r, hlr using Nat.le_induction with
    | base => simp [Tdef, empty l l le_rfl]
    | succ r hlr ih =>
      rw [Tdef, step z l r hlr, ← Tdef, ih, sstep]
      ring
  have zle : ∀ n, ∀ i ∈ P, i = n → s (n+1) = s n + z n := by
    intro n i hi hin
    subst hin
    rw [sstep, if_pos hi]
  constructor
  · intro H
    have sb : ∀ a b, |s a - s b| ≤ (d:ℤ) := by
      intro a b
      rcases le_total a b with hab | hab
      · rw [abs_sub_comm, ← Tlr a b hab]; exact H a b
      · rw [← Tlr b a hab]; exact H b a
    obtain ⟨m, ⟨n0, hn0⟩, hmin⟩ := Int.exists_least_of_bdd (P := fun x => ∃ n, s n = x)
      ⟨s 0 - d, fun x ⟨n, hn⟩ => by have := sb n 0; rw [abs_le] at this; omega⟩ ⟨s 0, 0, rfl⟩
    have hm : ∀ n, m ≤ s n := fun n => hmin _ ⟨n, rfl⟩
    have hM : ∀ n, s n ≤ m + d := by
      intro n
      have := sb n n0
      rw [abs_le, hn0] at this
      omega
    let e : ℕ → ℤ := fun i => if z i = 1 then s i else s i - 1
    refine ⟨fun i => Int.toNat (e i - m), ?_, ?_⟩
    · intro i hi hzi
      have h1 := zle i i hi rfl
      have h2 := hm i
      have h3 := hm (i+1)
      have h4 := hM i
      have h5 := hM (i+1)
      simp only [e]
      rcases hz' i hi with h | h | h
      · rw [if_neg (by omega)]; omega
      · exact absurd h hzi
      · rw [if_pos h]; omega
    · intro l r k hk
      simp only []
      have cross : ∀ r', l ≤ r' →
          (∑ i ∈ P ∩ Finset.Ico l r', if Int.toNat (e i - m) = k then z i else 0) =
            (if s l ≤ m + k ∧ m + k < s r' then 1 else 0) - (if s r' ≤ m + k ∧ m + k < s l then 1 else 0) := by
        intro r' hr'
        induction r', hr' using Nat.le_induction with
        | base => rw [empty l l le_rfl, Finset.sum_empty]; split_ifs <;> omega
        | succ r hlr ih =>
          rw [step _ l r hlr, ih, sstep]
          by_cases hr : r ∈ P
          · have h1 := zle r r hr rfl
            have h2 := hm r
            have h3 := hm (r+1)
            rw [if_pos hr, if_pos hr]
            rcases hz' r hr with h | h | h
            · have he : e r = s r - 1 := by simp only [e]; rw [if_neg (by omega)]
              rw [he, h]; rw [h] at h1
              split_ifs <;> omega
            · rw [h]; rw [h] at h1
              split_ifs <;> omega
            · have he : e r = s r := by simp only [e]; rw [if_pos h]
              rw [he, h]; rw [h] at h1
              split_ifs <;> omega
          · simp only [if_neg hr, add_zero]
      have hv : (∑ i ∈ (S l r).filter (fun i => Int.toNat (e i - m) = k), z i) =
          ∑ i ∈ P ∩ Finset.Ico l r, if Int.toNat (e i - m) = k then z i else 0 := by
        rw [Finset.sum_filter]
      rw [hv]
      rcases le_total l r with hlr | hlr
      · rw [cross r hlr, Tlr l r hlr]
        split_ifs <;> simp <;> omega
      · rw [empty l r hlr, Finset.sum_empty]
        have : T l r = 0 := by rw [Tdef, empty l r hlr, Finset.sum_empty]
        rw [this]
        simp
  · rintro ⟨f, hf, hv⟩ l r
    have hdec : T l r = ∑ k ∈ Finset.range d, ∑ i ∈ (S l r).filter (fun i => f i = k), z i := by
      rw [Tdef]
      simp only [Finset.sum_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      have hiP : i ∈ P := (Finset.mem_inter.mp hi).1
      by_cases hzi : z i = 0
      · simp [hzi]
      · rw [Finset.sum_ite_eq]
        rw [if_pos (Finset.mem_range.mpr (hf i hiP hzi))]
    rw [hdec]
    calc |∑ k ∈ Finset.range d, ∑ i ∈ (S l r).filter (fun i => f i = k), z i|
        ≤ ∑ k ∈ Finset.range d, |∑ i ∈ (S l r).filter (fun i => f i = k), z i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range d, (1:ℤ) := by
          apply Finset.sum_le_sum
          intro k hk
          exact (hv l r k (Finset.mem_range.mp hk)).1
      _ = d := by simp
