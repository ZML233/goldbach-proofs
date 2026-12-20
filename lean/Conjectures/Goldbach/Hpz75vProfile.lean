import Mathlib

open Finset

private lemma dist_eq_sum_range (a b M : ℕ) (ha : a ≤ M) (hb : b ≤ M) :
    Nat.dist a b = ∑ t ∈ Finset.range M,
      Nat.dist (if t < a then 1 else 0) (if t < b then 1 else 0) := by
  have hterm : ∀ t : ℕ,
      Nat.dist (if t < a then 1 else 0) (if t < b then 1 else 0)
        = if (min a b ≤ t ∧ t < max a b) then 1 else 0 := by
    intro t
    by_cases h1 : t < a <;> by_cases h2 : t < b
    · have h : ¬ (min a b ≤ t ∧ t < max a b) := by omega
      rw [if_neg h]
      simp [h1, h2, Nat.dist_self]
    · have h : min a b ≤ t ∧ t < max a b := by omega
      rw [if_pos h]
      simp [h1, h2, Nat.dist_zero_right]
    · have h : min a b ≤ t ∧ t < max a b := by omega
      rw [if_pos h]
      simp [h1, h2, Nat.dist_zero_left]
    · have h : ¬ (min a b ≤ t ∧ t < max a b) := by omega
      rw [if_neg h]
      simp [h1, h2, Nat.dist_self]
  rw [Finset.sum_congr rfl (fun t _ => hterm t)]
  have hcard : (∑ t ∈ Finset.range M, (if min a b ≤ t ∧ t < max a b then (1:ℕ) else 0))
      = ((Finset.range M).filter (fun t => min a b ≤ t ∧ t < max a b)).card := by
    rw [Finset.card_filter]
  rw [hcard]
  have hIco : (Finset.range M).filter (fun t => min a b ≤ t ∧ t < max a b) = Finset.Ico (min a b) (max a b) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [hIco, Nat.card_Ico, Nat.dist_eq_max_sub_min]

private lemma card_filter_zmod (n : ℕ) [NeZero n] (P : ZMod n → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card = ((Finset.range n).filter (fun a : ℕ => P (a : ZMod n))).card := by
  refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨ZMod.val_lt x, by rw [ZMod.natCast_zmod_val]; exact hx⟩
  · intro x _ y _ hxy
    exact ZMod.val_injective n hxy
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_range] at ha
    have hval : (a : ZMod n).val = a := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt ha.1]
    exact ⟨(a : ZMod n), by simp [ha.2], hval⟩

private lemma val_sub_natCast (n d a : ℕ) (hd : d < n) (ha : a < n) :
    ((a : ZMod n) - (d : ZMod n)).val = if a < d then a + n - d else a - d := by
  haveI : NeZero n := ⟨by omega⟩
  by_cases h : a < d
  · rw [if_pos h]
    have hcast : ((a + (n - d) : ℕ) : ZMod n) = (a : ZMod n) - (d : ZMod n) := by
      push_cast
      rw [Nat.cast_sub (le_of_lt hd), ZMod.natCast_self]
      ring
    rw [← hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [if_neg h]
    have hda : d ≤ a := le_of_not_gt h
    have hdv : (d : ZMod n).val = d := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hd]
    have hav : (a : ZMod n).val = a := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt ha]
    rw [ZMod.val_sub (a := (a : ZMod n)) (b := (d : ZMod n)) (by rw [hdv, hav]; exact hda), hdv, hav]

private lemma count_shift (k s d : ℕ) (hk : 0 < k) (hs : s ≤ k) (hd : d ≤ (3*k+2)/2) :
    ((Finset.range (3*k+2)).filter (fun a : ℕ =>
      (a ≤ s ∨ 3*k+2 - s ≤ a) ∧
      ((if a < d then a + (3*k+2) - d else a - d) ≤ s ∨
        3*k+2 - s ≤ (if a < d then a + (3*k+2) - d else a - d)))).card
    = 2*s+1 - min d (min (2*s+1) (3*k+2 - (2*s+1))) := by
  set n := 3*k+2 with hn
  by_cases hcase : d ≤ s
  · have hiff : ∀ a : ℕ, a < n →
        (((a ≤ s ∨ n - s ≤ a) ∧
          ((if a < d then a + n - d else a - d) ≤ s ∨
            n - s ≤ (if a < d then a + n - d else a - d)))
          ↔ (a ≤ s ∨ n - s + d ≤ a)) := by
      intro a ha
      by_cases had : a < d
      · rw [if_pos had]; omega
      · rw [if_neg had]; omega
    rw [Finset.filter_congr (fun a ha => hiff a (Finset.mem_range.mp ha))]
    have hunion : (Finset.range n).filter (fun a : ℕ => a ≤ s ∨ n - s + d ≤ a)
        = Finset.Icc 0 s ∪ Finset.Icc (n - s + d) (n - 1) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Icc]
      omega
    rw [hunion, Finset.card_union_of_disjoint (by
        rw [Finset.disjoint_left]
        intro a h1 h2
        simp only [Finset.mem_Icc] at h1 h2
        omega), Nat.card_Icc, Nat.card_Icc]
    have hmin : min d (min (2*s+1) (n - (2*s+1))) = d := by
      exact min_eq_left (le_min (by omega) (by omega))
    rw [hmin]
    omega
  · have hsd : s < d := by omega
    have hiff : ∀ a : ℕ, a < n →
        (((a ≤ s ∨ n - s ≤ a) ∧
          ((if a < d then a + n - d else a - d) ≤ s ∨
            n - s ≤ (if a < d then a + n - d else a - d)))
          ↔ ((d - s ≤ a ∧ a ≤ s) ∨ (n - s ≤ a ∧ a ≤ s + d))) := by
      intro a ha
      by_cases had : a < d
      · rw [if_pos had]; omega
      · rw [if_neg had]; omega
    rw [Finset.filter_congr (fun a ha => hiff a (Finset.mem_range.mp ha))]
    have hunion : (Finset.range n).filter (fun a : ℕ => (d - s ≤ a ∧ a ≤ s) ∨ (n - s ≤ a ∧ a ≤ s + d))
        = Finset.Icc (d - s) s ∪ Finset.Icc (n - s) (s + d) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Icc]
      omega
    rw [hunion, Finset.card_union_of_disjoint (by
        rw [Finset.disjoint_left]
        intro a h1 h2
        simp only [Finset.mem_Icc] at h1 h2
        omega), Nat.card_Icc, Nat.card_Icc]
    have e1 : s + 1 - (d - s) = 2*s+1 - d := by omega
    have e2 : s + d + 1 - (n - s) = 2*s+1 + d - n := by omega
    rw [e1, e2]
    have harith : (2*s+1 - d) + (2*s+1 + d - n) = 2*s+1 - min d (min (2*s+1) (n - (2*s+1))) := by
      have hmn : 2*s+1 ≤ n := by omega
      rcases le_total d (2*s+1) with hdm | hdm <;> rcases le_or_gt (2*s+1 + d) n with hdn | hdn
      · have hmin : min d (min (2*s+1) (n - (2*s+1))) = d := by
          exact min_eq_left (le_min (by omega) (by omega))
        rw [hmin]; omega
      · have hmin : min d (min (2*s+1) (n - (2*s+1))) = n - (2*s+1) := by
          have hle : min (2*s+1) (n - (2*s+1)) = n - (2*s+1) := min_eq_right (by omega)
          rw [hle]
          exact min_eq_right (by omega)
        rw [hmin]; omega
      · have hmin : min d (min (2*s+1) (n - (2*s+1))) = 2*s+1 := by
          have hle : min (2*s+1) (n - (2*s+1)) = 2*s+1 := min_eq_left (by omega)
          rw [hle]
          exact min_eq_right (a := d) (b := 2*s+1) (by omega)
        rw [hmin]; omega
      · exfalso
        omega
    rw [harith]

private lemma r_form (n : ℕ) [NeZero n] (x : ZMod n) :
    min x.val (-x).val = min x.val (n - x.val) := by
  by_cases hx : x = 0
  · subst hx
    simp
  · have : NeZero x := ⟨hx⟩
    rw [ZMod.val_neg_of_ne_zero]

private lemma r_le_iff (n : ℕ) [NeZero n] (x : ZMod n) (s : ℕ) (hs : s ≤ n) :
    min x.val (-x).val ≤ s ↔ x.val ≤ s ∨ n - s ≤ x.val := by
  rw [r_form, min_le_iff]
  have hx := ZMod.val_lt x
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (by omega)
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (by omega)

private lemma count_zmod (k s d : ℕ) (hk : 0 < k) (hs : s ≤ k) (hd : d ≤ (3*k+2)/2) :
    ((Finset.univ : Finset (ZMod (3*k+2))).filter (fun x : ZMod (3*k+2) =>
      min x.val (-x).val ≤ s ∧
      min (x - (d : ZMod (3*k+2))).val (-(x - (d : ZMod (3*k+2)))).val ≤ s)).card
    = 2*s+1 - min d (min (2*s+1) ((3*k+2) - (2*s+1))) := by
  set n := 3*k+2 with hn
  haveI : NeZero n := ⟨by omega⟩
  rw [card_filter_zmod (n := n) (P := fun x : ZMod n =>
      min x.val (-x).val ≤ s ∧ min (x - (d : ZMod n)).val (-(x - (d : ZMod n))).val ≤ s)]
  have hcongr : (Finset.range n).filter (fun a : ℕ =>
        min (a : ZMod n).val (-(a : ZMod n)).val ≤ s ∧
        min ((a : ZMod n) - (d : ZMod n)).val (-((a : ZMod n) - (d : ZMod n))).val ≤ s)
      = (Finset.range n).filter (fun a : ℕ =>
          (a ≤ s ∨ n - s ≤ a) ∧
          ((if a < d then a + n - d else a - d) ≤ s ∨
            n - s ≤ (if a < d then a + n - d else a - d))) := by
    apply Finset.filter_congr
    intro a ha
    have han : a < n := Finset.mem_range.mp ha
    have h1 : ((a : ZMod n)).val = a := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt han]
    have h2 : ((a : ZMod n) - (d : ZMod n)).val = (if a < d then a + n - d else a - d) :=
      val_sub_natCast n d a (by omega) han
    rw [r_le_iff n (a : ZMod n) s (by omega), r_le_iff n ((a : ZMod n) - (d : ZMod n)) s (by omega), h1, h2]
  rw [hcongr]
  exact count_shift k s d hk hs hd

private lemma arc_sum_norm (k s d : ℕ) (hk : 0 < k) (hs : s ≤ k) (hd : d ≤ (3*k+2)/2) :
    (∑ x : ZMod (3*k+2), Nat.dist
      (if min x.val (-x).val ≤ s then 1 else 0)
      (if min (x - (d : ZMod (3*k+2))).val (-(x - (d : ZMod (3*k+2)))).val ≤ s then 1 else 0))
    = 2 * min d (min (2*s+1) (3*k+2 - (2*s+1))) := by
  set n := 3*k+2 with hn
  haveI : NeZero n := ⟨by omega⟩
  let P : ZMod n → Prop := fun x => min x.val (-x).val ≤ s
  let Q : ZMod n → Prop := fun x => min (x - (d : ZMod n)).val (-(x - (d : ZMod n))).val ≤ s
  have hA : (Finset.univ.filter P).card = 2*s+1 := by
    have h0 := count_zmod k s 0 hk hs (by omega)
    simpa [P] using h0
  have hC : (Finset.univ.filter (fun x => P x ∧ Q x)).card
      = 2*s+1 - min d (min (2*s+1) (n - (2*s+1))) := by
    exact count_zmod k s d hk hs hd
  have hPsum : (∑ x : ZMod n, (if P x then 1 else 0)) = 2*s+1 := by
    rw [← Finset.card_filter P Finset.univ]
    exact hA
  have hQsum : (∑ x : ZMod n, (if Q x then 1 else 0)) = 2*s+1 := by
    have hre : (∑ x : ZMod n, (if Q x then 1 else 0)) = (∑ x : ZMod n, (if P x then 1 else 0)) := by
      refine Finset.sum_bij (fun x _ => x - d) ?_ ?_ ?_ ?_
      · intro x _; exact Finset.mem_univ _
      · intro x1 _ x2 _ h12
        have h' := congrArg (fun z : ZMod n => z + d) h12
        simpa using h'
      · intro y _
        exact ⟨y + d, Finset.mem_univ _, by simp⟩
      · intro x _
        rfl
    rw [hre, hPsum]
  have hCsum : (∑ x : ZMod n, min (if P x then 1 else 0) (if Q x then 1 else 0))
      = (Finset.univ.filter (fun x => P x ∧ Q x)).card := by
    have hpt : ∀ x : ZMod n, min (if P x then 1 else 0) (if Q x then 1 else 0)
        = (if P x ∧ Q x then 1 else 0) := by
      intro x
      by_cases h1 : P x <;> by_cases h2 : Q x <;> simp [h1, h2]
    rw [Finset.sum_congr rfl (fun x _ => hpt x), ← Finset.card_filter (fun x : ZMod n => P x ∧ Q x) Finset.univ]
  have hsum : (∑ x : ZMod n, Nat.dist (if P x then 1 else 0) (if Q x then 1 else 0))
      + 2 * (∑ x : ZMod n, min (if P x then 1 else 0) (if Q x then 1 else 0))
      = (∑ x : ZMod n, (if P x then 1 else 0)) + (∑ x : ZMod n, (if Q x then 1 else 0)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    by_cases h1 : P x <;> by_cases h2 : Q x <;>
      simp [h1, h2, Nat.dist_zero_left, Nat.dist_zero_right, Nat.dist_self]
  have hAB : (∑ x : ZMod n, Nat.dist (if P x then 1 else 0) (if Q x then 1 else 0))
      + 2 * (2*s+1 - min d (min (2*s+1) (n - (2*s+1)))) = 2*(2*s+1) := by
    rw [hCsum, hC, hPsum, hQsum] at hsum
    omega
  have hmle : min d (min (2*s+1) (n - (2*s+1))) ≤ 2*s+1 :=
    le_trans (min_le_right _ _) (min_le_left _ _)
  have key : ∀ y : ℕ, y ≤ 2*s+1 →
      (∑ x : ZMod n, Nat.dist (if P x then 1 else 0) (if Q x then 1 else 0))
        + 2*(2*s+1 - y) = 2*(2*s+1) →
      (∑ x : ZMod n, Nat.dist (if P x then 1 else 0) (if Q x then 1 else 0)) = 2*y := by
    intro y hy h
    omega
  exact key _ hmle hAB

private lemma arc_sum (k s : ℕ) (hk : 0 < k) (hs : s ≤ k) :
    ∀ h : ZMod (3*k+2),
      (∑ x : ZMod (3*k+2), Nat.dist
        (if min x.val (-x).val ≤ s then 1 else 0)
        (if min (x - h).val (-(x - h)).val ≤ s then 1 else 0))
      = 2 * min (min h.val (-h).val) (min (2*s+1) (3*k+2 - (2*s+1))) := by
  set n := 3*k+2 with hn
  haveI : NeZero n := ⟨by omega⟩
  intro h
  by_cases hzero : h = 0
  · subst hzero
    have h0 : ∀ x : ZMod n, Nat.dist (if min x.val (-x).val ≤ s then 1 else 0)
        (if min (x - 0).val (-(x - 0)).val ≤ s then 1 else 0) = 0 := by
      intro x
      simp
    rw [Finset.sum_eq_zero (fun x _ => h0 x)]
    simp
  · haveI : NeZero h := ⟨hzero⟩
    have hnegval : (-h).val = n - h.val := ZMod.val_neg_of_ne_zero h
    rcases le_total h.val (-h).val with hle | hle
    · have hd : h.val ≤ n/2 := by omega
      have hmin : min h.val (-h).val = h.val := min_eq_left hle
      have hh : h = ((h.val : ℕ) : ZMod n) := (ZMod.natCast_zmod_val h).symm
      rw [hmin]
      rw [hh]
      simp only [ZMod.val_natCast_of_lt (ZMod.val_lt h)]
      exact arc_sum_norm k s h.val hk hs hd
    · have hd : (-h).val ≤ n/2 := by omega
      have hmin : min h.val (-h).val = (-h).val := min_eq_right hle
      rw [hmin]
      have hsym : (∑ x : ZMod n, Nat.dist
            (if min x.val (-x).val ≤ s then 1 else 0)
            (if min (x - h).val (-(x - h)).val ≤ s then 1 else 0))
          = (∑ x : ZMod n, Nat.dist
            (if min x.val (-x).val ≤ s then 1 else 0)
            (if min (x - (-h)).val (-(x - (-h))).val ≤ s then 1 else 0)) := by
        refine Finset.sum_bij (fun x _ => x - h) ?_ ?_ ?_ ?_
        · intro x _; exact Finset.mem_univ _
        · intro x1 _ x2 _ h12
          have h' := congrArg (fun z : ZMod n => z + h) h12
          simpa using h'
        · intro y _
          exact ⟨y + h, Finset.mem_univ _, by simp⟩
        · intro x _
          simp only [sub_neg_eq_add, sub_add_cancel]
          exact Nat.dist_comm _ _
      rw [hsym]
      have hh : -h = (((-h).val : ℕ) : ZMod n) := (ZMod.natCast_zmod_val (-h)).symm
      rw [hh]
      simp only [ZMod.val_natCast_of_lt (ZMod.val_lt (-h))]
      exact arc_sum_norm k s (-h).val hk hs hd

theorem Conjectures.Goldbach.Hpz75vProfile : ((by
  classical
  exact
    ∀ k : ℕ, 0 < k →
      let r := fun x : ZMod (3*k+2) => min x.val (-x).val
      let f := fun x => if r x ≤ k then 2*k+1-r x else 0
      ∀ h : ZMod (3*k+2),
        (∑ x : ZMod (3*k+2), Nat.dist (f x) (f (x-h))) =
          2*((k+1)*min (r h) (k+1) +
            ∑ j ∈ Finset.range k, min (r h) (min (2*j+1) (3*k+2-(2*j+1)))))) := by
  intro k hk
  dsimp only
  set n := 3*k+2 with hn
  haveI : NeZero n := ⟨by omega⟩
  intro h
  set R : ZMod n → ℕ := fun x => min x.val (-x).val with hR
  set F : ZMod n → ℕ := fun x => if R x ≤ k then 2*k+1 - R x else 0 with hF
  have hFle : ∀ x : ZMod n, F x ≤ 2*k+1 := by
    intro x
    simp only [hF]
    split_ifs <;> omega
  have hstep1 : (∑ x : ZMod n, Nat.dist (F x) (F (x - h)))
      = ∑ x : ZMod n, ∑ t ∈ Finset.range (2*k+1),
          Nat.dist (if t < F x then 1 else 0) (if t < F (x - h) then 1 else 0) :=
    Finset.sum_congr rfl (fun x _ => dist_eq_sum_range (F x) (F (x - h)) (2*k+1) (hFle x) (hFle (x - h)))
  have hstep2 : (∑ x : ZMod n, ∑ t ∈ Finset.range (2*k+1),
          Nat.dist (if t < F x then 1 else 0) (if t < F (x - h) then 1 else 0))
      = ∑ t ∈ Finset.range (2*k+1), ∑ x : ZMod n,
          Nat.dist (if t < F x then 1 else 0) (if t < F (x - h) then 1 else 0) :=
    Finset.sum_comm
  have hinner : ∀ t ∈ Finset.range (2*k+1),
      (∑ x : ZMod n, Nat.dist (if t < F x then 1 else 0) (if t < F (x - h) then 1 else 0))
      = 2 * min (R h) (min (2*(min k (2*k-t)) + 1) (n - (2*(min k (2*k-t)) + 1))) := by
    intro t ht
    have ht2 : t < 2*k+1 := Finset.mem_range.mp ht
    have hiff : ∀ x : ZMod n, t < F x ↔ R x ≤ min k (2*k - t) := by
      intro x
      have htx : (t < F x) ↔ (R x ≤ k ∧ t < 2*k+1 - R x) := by
        simp only [hF]
        by_cases hx : R x ≤ k
        · simp [hx]
        · simp [hx]
      rw [htx]
      omega
    have hrew : (∑ x : ZMod n, Nat.dist (if t < F x then 1 else 0) (if t < F (x - h) then 1 else 0))
        = (∑ x : ZMod n, Nat.dist (if R x ≤ min k (2*k - t) then 1 else 0)
            (if R (x - h) ≤ min k (2*k - t) then 1 else 0)) := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : t < F x
      · have hx' : R x ≤ min k (2*k - t) := (hiff x).mp hx
        by_cases hy : t < F (x - h)
        · have hy' : R (x - h) ≤ min k (2*k - t) := (hiff (x - h)).mp hy
          simp [hx, hy, hx', hy']
        · have hy' : ¬ R (x - h) ≤ min k (2*k - t) := fun hc => hy ((hiff (x - h)).mpr hc)
          simp [hx, hy, hx', hy']
      · have hx' : ¬ R x ≤ min k (2*k - t) := fun hc => hx ((hiff x).mpr hc)
        by_cases hy : t < F (x - h)
        · have hy' : R (x - h) ≤ min k (2*k - t) := (hiff (x - h)).mp hy
          simp [hx, hy, hx', hy']
        · have hy' : ¬ R (x - h) ≤ min k (2*k - t) := fun hc => hy ((hiff (x - h)).mpr hc)
          simp [hx, hy, hx', hy']
    rw [hrew]
    exact arc_sum k (min k (2*k - t)) hk (min_le_left _ _) h
  have hfin : (∑ t ∈ Finset.range (2*k+1),
        (∑ x : ZMod n, Nat.dist (if t < F x then 1 else 0) (if t < F (x - h) then 1 else 0)))
      = 2 * ((k+1)*min (R h) (k+1) +
          ∑ j ∈ Finset.range k, min (R h) (min (2*j+1) (n - (2*j+1)))) := by
    rw [Finset.sum_congr rfl hinner]
    rw [show 2*k+1 = (k+1) + k by omega, Finset.sum_range_add]
    have hpart1 : (∑ t ∈ Finset.range (k+1),
          2 * min (R h) (min (2*(min k (2*k-t)) + 1) (n - (2*(min k (2*k-t)) + 1))))
        = (k+1) * (2 * min (R h) (k+1)) := by
      have hterm : ∀ t ∈ Finset.range (k+1),
          2 * min (R h) (min (2*(min k (2*k-t)) + 1) (n - (2*(min k (2*k-t)) + 1)))
            = 2 * min (R h) (k+1) := by
        intro t ht
        have htle : t ≤ k := by
          have := Finset.mem_range.mp ht
          omega
        have hmin : min k (2*k - t) = k := min_eq_left (a := k) (b := 2*k - t) (by omega)
        rw [hmin, show n - (2*k+1) = k+1 by omega,
          min_eq_right (a := 2*k+1) (b := k+1) (by omega)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul]
    have hpart2 : (∑ i ∈ Finset.range k,
          2 * min (R h) (min (2*(min k (2*k-(k+1+i))) + 1) (n - (2*(min k (2*k-(k+1+i))) + 1))))
        = 2 * (∑ j ∈ Finset.range k, min (R h) (min (2*j+1) (n - (2*j+1)))) := by
      have hstep : (∑ i ∈ Finset.range k,
          2 * min (R h) (min (2*(min k (2*k-(k+1+i))) + 1) (n - (2*(min k (2*k-(k+1+i))) + 1))))
          = ∑ i ∈ Finset.range k,
            2 * min (R h) (min (2*(k - 1 - i) + 1) (n - (2*(k - 1 - i) + 1))) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hik : i < k := Finset.mem_range.mp hi
        have hval : 2*k - (k+1+i) = k - 1 - i := by omega
        have hmin : min k (2*k - (k+1+i)) = k - 1 - i := by
          rw [hval]
          exact min_eq_right (a := k) (b := k - 1 - i) (by omega)
        rw [hmin]
      rw [hstep, Finset.mul_sum]
      rw [Finset.sum_range_reflect (fun t => 2 * min (R h) (min (2*t+1) (n - (2*t+1)))) k]
    rw [hpart1, hpart2]
    ring
  calc (∑ x : ZMod n, Nat.dist (F x) (F (x - h)))
      = ∑ t ∈ Finset.range (2*k+1), ∑ x : ZMod n,
          Nat.dist (if t < F x then 1 else 0) (if t < F (x - h) then 1 else 0) :=
        hstep1.trans hstep2
    _ = _ := hfin
