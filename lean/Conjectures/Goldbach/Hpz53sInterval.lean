import Mathlib

open Finset

private theorem canFit : (by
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

private theorem noFit : (by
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

theorem Conjectures.Goldbach.Hpz53sInterval : (by
  classical
  exact
    ∀ (S : Finset ℕ) (l u : ℕ → ℕ) (r E : ℕ),
      (∀ i ∈ S, l i ≤ u i) →
      ((∀ w : ℕ → ℕ, (∀ i ∈ S, l i ≤ w i ∧ w i ≤ u i) →
        ∀ c : Fin (r+1) → ℕ, (∑ j, c j) = (∑ i ∈ S, w i) + E →
        ∃ a : ℕ → Fin (r+1), ∀ j, (∑ i ∈ S.filter (fun i => a i = j), w i) ≤ c j) ↔
       (∀ i ∈ S, r * (u i - 1) ≤ E + ∑ h ∈ S.filter (fun h => u h < u i), l h))) := by
  classical
  intro S l u r E hlu
  constructor
  · intro legal i hi
    by_contra! h
    have hp : 0 < u i := by
      by_contra! hn
      rw [show u i-1=0 by omega,mul_zero] at h
      omega
    let w := fun j => if u j < u i then l j else u j
    have hw (j) (hj : j ∈ S) : l j ≤ w j ∧ w j ≤ u j := by
      unfold w
      have := hlu j hj
      split <;> omega
    have he : (∑ j ∈ S.filter (fun j => w j < u i), w j) =
        ∑ j ∈ S.filter (fun j => u j < u i), l j := by
      apply sum_congr
      · ext j
        simp only [mem_filter]
        constructor
        · rintro ⟨hj,hj'⟩
          refine ⟨hj,?_⟩
          by_contra hn
          simp [w,hn] at hj'
        · rintro ⟨hj,hj'⟩
          exact ⟨hj, (hw _ hj).2.trans_lt hj'⟩
      · intro j hj
        simp [w,(mem_filter.mp hj).2]
    rw [← he] at h
    obtain ⟨c,hc,hc'⟩ := noFit S w r E (u i) hp ⟨i,hi,by simp [w]⟩ h
    obtain ⟨a,ha⟩ := legal w hw c hc
    obtain ⟨j,hj⟩ := hc' a
    exact not_lt_of_ge (ha j) hj
  · intro h w hw c hc
    apply canFit S w r E c hc.symm.le
    intro i hi
    let U := S.filter (fun j => w i ≤ u j)
    obtain ⟨j,hj,hm⟩ := exists_min_image U u ⟨i,mem_filter.mpr ⟨hi,(hw _ hi).2⟩⟩
    obtain ⟨hjs,hij⟩ := mem_filter.mp hj
    have hs : S.filter (fun z => u z < u j) ⊆ S.filter (fun z => w z < w i) := by
      intro z hz
      obtain ⟨h1,h2⟩ := mem_filter.mp hz
      refine mem_filter.mpr ⟨h1,?_⟩
      by_contra! hn
      exact not_lt_of_ge (hm z (mem_filter.mpr ⟨h1,hn.trans (hw z h1).2⟩)) h2
    refine le_trans (Nat.mul_le_mul_left r (Nat.sub_le_sub_right hij 1))
      ((h j hjs).trans (Nat.add_le_add_left ?_ E))
    refine le_trans (sum_le_sum (fun z hz => (hw z (mem_filter.mp hz).1).1)) ?_
    exact sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _)
