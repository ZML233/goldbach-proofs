import Mathlib

namespace TmThreeColourAux

private abbrev V3 (n : ℕ) := Fin 3 → Fin n

private def stepWt (c : Fin 3 → Fin 3) : ℤ :=
  (∑ i : Fin 3, if c i = i then (1 : ℤ) else 0) - 1

private lemma stepWt_le_two (c : Fin 3 → Fin 3) : stepWt c ≤ 2 := by
  unfold stepWt
  have h : (∑ i : Fin 3, if c i = i then (1 : ℤ) else 0) ≤ ∑ _i : Fin 3, (1 : ℤ) := by
    apply Finset.sum_le_sum
    intro i _
    split_ifs <;> omega
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one] at h
  omega

private inductive SWalk {n : ℕ} (E : Fin n → Bool → Fin 3 → Fin n → Prop) :
    Fin n → Fin n → Type
  | nil (u : Fin n) : SWalk E u u
  | cons {u v w : Fin n} (b : Bool) (c : Fin 3)
      (h : E u b c v) (rest : SWalk E v w) : SWalk E u w

namespace SWalk

private def len {n : ℕ} {E : Fin n → Bool → Fin 3 → Fin n → Prop} :
    ∀ {u v : Fin n}, SWalk E u v → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons _ _ _ r => r.len + 1

private def append {n : ℕ} {E : Fin n → Bool → Fin 3 → Fin n → Prop} :
    ∀ {u v w : Fin n}, SWalk E u v → SWalk E v w → SWalk E u w
  | _, _, _, .nil _, q => q
  | _, _, _, .cons b c h r, q => .cons b c h (r.append q)

private lemma len_append {n : ℕ} {E : Fin n → Bool → Fin 3 → Fin n → Prop}
    {u v w : Fin n} (p : SWalk E u v) (q : SWalk E v w) :
    (p.append q).len = p.len + q.len := by
  induction p with
  | nil _ => simp [append, len]
  | cons _ _ _ _ ih => simp [append, len, ih, Nat.add_right_comm]

private def vertAt {n : ℕ} {E : Fin n → Bool → Fin 3 → Fin n → Prop} :
    ∀ {u v : Fin n}, SWalk E u v → ℕ → Fin n
  | u, _, .nil _, _ => u
  | u, _, .cons _ _ _ _, 0 => u
  | _, _, .cons _ _ _ r, t + 1 => r.vertAt t

private def bitAt {n : ℕ} {E : Fin n → Bool → Fin 3 → Fin n → Prop} :
    ∀ {u v : Fin n}, SWalk E u v → ℕ → Bool
  | _, _, .nil _, _ => false
  | _, _, .cons b _ _ _, 0 => b
  | _, _, .cons _ _ _ r, t + 1 => r.bitAt t

private def colAt {n : ℕ} {E : Fin n → Bool → Fin 3 → Fin n → Prop} :
    ∀ {u v : Fin n}, SWalk E u v → ℕ → Fin 3
  | _, _, .nil _, _ => 0
  | _, _, .cons _ c _ _, 0 => c
  | _, _, .cons _ _ _ r, t + 1 => r.colAt t

private lemma vertAt_zero {n : ℕ} {E : Fin n → Bool → Fin 3 → Fin n → Prop}
    {u v : Fin n} (p : SWalk E u v) : p.vertAt 0 = u := by
  cases p <;> rfl

private lemma vertAt_len {n : ℕ} {E : Fin n → Bool → Fin 3 → Fin n → Prop}
    {u v : Fin n} (p : SWalk E u v) : p.vertAt p.len = v := by
  induction p with
  | nil _ => rfl
  | cons _ _ _ _ ih => simp [len, vertAt, ih]

private lemma step_ok {n : ℕ} {E : Fin n → Bool → Fin 3 → Fin n → Prop}
    {u v : Fin n} (p : SWalk E u v) :
    ∀ t < p.len, E (p.vertAt t) (p.bitAt t) (p.colAt t) (p.vertAt (t + 1)) := by
  induction p with
  | nil _ => intro t ht; simp [len] at ht
  | cons b c h r ih =>
    intro t ht
    cases t with
    | zero => simpa [vertAt, bitAt, colAt] using (by simpa [vertAt_zero] using h)
    | succ t =>
      simp only [len, Nat.succ_lt_succ_iff] at ht
      exact ih t ht

private def colCount {n : ℕ} {E : Fin n → Bool → Fin 3 → Fin n → Prop}
    (c : Fin 3) : ∀ {u v : Fin n}, SWalk E u v → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons _ c' _ r => (if c' = c then 1 else 0) + r.colCount c

private lemma colCount_le_len {n : ℕ} {E : Fin n → Bool → Fin 3 → Fin n → Prop}
    (c : Fin 3) {u v : Fin n} (p : SWalk E u v) : p.colCount c ≤ p.len := by
  induction p with
  | nil _ => simp [colCount, len]
  | cons _ c' _ _ ih =>
    simp only [colCount, len]
    split_ifs <;> omega

private lemma colCount_append {n : ℕ} {E : Fin n → Bool → Fin 3 → Fin n → Prop}
    (c : Fin 3) {u v w : Fin n} (p : SWalk E u v) (q : SWalk E v w) :
    (p.append q).colCount c = p.colCount c + q.colCount c := by
  induction p with
  | nil _ => simp [append, colCount]
  | cons _ _ _ _ ih => simp [append, colCount, ih, Nat.add_assoc]

private lemma filter_range_eq_colCount {n : ℕ} {E : Fin n → Bool → Fin 3 → Fin n → Prop}
    (c : Fin 3) {u v : Fin n} (p : SWalk E u v) :
    ((Finset.range p.len).filter (fun t => p.colAt t = c)).card = p.colCount c := by
  induction p with
  | nil _ => simp [len, colCount]
  | cons b' c' h' r ih =>
    rw [len, colCount]
    have hshift :
        ((Finset.range (r.len + 1)).filter (fun t => (SWalk.cons b' c' h' r).colAt t = c)).card =
        (if c' = c then 1 else 0) + ((Finset.range r.len).filter (fun t => r.colAt t = c)).card := by
      have : Finset.range (r.len + 1) = insert 0 ((Finset.range r.len).image Nat.succ) := by
        ext x
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_image]
        cases x with
        | zero => simp
        | succ k => simp
      rw [this, Finset.filter_insert]
      have h0 : 0 ∉ ((Finset.range r.len).image Nat.succ).filter
          (fun t => (SWalk.cons b' c' h' r).colAt t = c) := by
        simp
      have hcard_img :
          (((Finset.range r.len).image Nat.succ).filter
            (fun t => (SWalk.cons b' c' h' r).colAt t = c)).card =
          ((Finset.range r.len).filter (fun t => r.colAt t = c)).card := by
        rw [Finset.filter_image, Finset.card_image_of_injective _ Nat.succ_injective]
        rfl
      rw [show (SWalk.cons b' c' h' r).colAt 0 = c' from rfl]
      split_ifs with hcc
      · rw [Finset.card_insert_of_notMem h0, hcard_img]; omega
      · rw [hcard_img]; omega
    exact hshift.trans (by rw [ih])

private def take {n : ℕ} {E : Fin n → Bool → Fin 3 → Fin n → Prop} :
    ∀ {u v : Fin n} (p : SWalk E u v) (k : ℕ), SWalk E u (p.vertAt k)
  | u, _, .nil _, _ => .nil u
  | u, _, .cons _ _ _ _, 0 => .nil u
  | _, _, .cons b c h r, k + 1 => .cons b c h (r.take k)

private def drop {n : ℕ} {E : Fin n → Bool → Fin 3 → Fin n → Prop} :
    ∀ {u v : Fin n} (p : SWalk E u v) (k : ℕ), SWalk E (p.vertAt k) v
  | _, _, .nil u, _ => .nil u
  | _, _, .cons b c h r, 0 => .cons b c h r
  | _, _, .cons _ _ _ r, k + 1 => r.drop k

private lemma len_take {n : ℕ} {E : Fin n → Bool → Fin 3 → Fin n → Prop}
    {u v : Fin n} (p : SWalk E u v) (k : ℕ) : (p.take k).len = min k p.len := by
  induction p generalizing k with
  | nil _ => simp [take, len]
  | cons _ _ _ r ih =>
    cases k with
    | zero => simp [take, len]
    | succ k =>
      change (r.take k).len + 1 = min (k + 1) (r.len + 1)
      rw [show (r.take k).len = min k r.len from ih k, Nat.succ_min_succ]

private lemma len_drop {n : ℕ} {E : Fin n → Bool → Fin 3 → Fin n → Prop}
    {u v : Fin n} (p : SWalk E u v) (k : ℕ) : (p.drop k).len = p.len - k := by
  induction p generalizing k with
  | nil _ => simp [drop, len]
  | cons _ _ _ r ih =>
    cases k with
    | zero => simp [drop, len]
    | succ k =>
      change (r.drop k).len = (r.len + 1) - (k + 1)
      rw [Nat.succ_sub_succ]
      exact ih k

private lemma colCount_take_add_drop {n : ℕ} {E : Fin n → Bool → Fin 3 → Fin n → Prop}
    (c : Fin 3) {u v : Fin n} (p : SWalk E u v) (k : ℕ) :
    (p.take k).colCount c + (p.drop k).colCount c = p.colCount c := by
  induction p generalizing k with
  | nil _ => simp [take, drop, colCount]
  | cons _ c' _ r ih =>
    cases k with
    | zero => simp [take, drop, colCount]
    | succ k =>
      change (if c' = c then 1 else 0) + (r.take k).colCount c + (r.drop k).colCount c =
        (if c' = c then 1 else 0) + r.colCount c
      rw [Nat.add_assoc, ih k]

private lemma colCount_drop_le_of_le {n : ℕ} {E : Fin n → Bool → Fin 3 → Fin n → Prop}
    (c : Fin 3) {u v : Fin n} (p : SWalk E u v) {a b : ℕ} (hab : a ≤ b) :
    (p.drop b).colCount c ≤ (p.drop a).colCount c := by
  induction p generalizing a b with
  | nil _ => simp [drop, colCount]
  | cons _ c' _ r ih =>
    cases a with
    | zero =>
      cases b with
      | zero => exact le_rfl
      | succ b =>
        change (r.drop b).colCount c ≤ (if c' = c then 1 else 0) + r.colCount c
        have := ih (a := 0) (b := b) (Nat.zero_le b)
        have hdrop0 : (r.drop 0).colCount c = r.colCount c := by cases r <;> rfl
        rw [hdrop0] at this
        omega
    | succ a =>
      cases b with
      | zero => omega
      | succ b =>
        change (r.drop b).colCount c ≤ (r.drop a).colCount c
        exact ih (Nat.le_of_succ_le_succ hab)

private lemma len_cast {n : ℕ} {E : Fin n → Bool → Fin 3 → Fin n → Prop}
    {u u' v : Fin n} (h : u = u') (p : SWalk E u v) : (h ▸ p).len = p.len := by
  subst h; rfl

private lemma colCount_cast {n : ℕ} {E : Fin n → Bool → Fin 3 → Fin n → Prop}
    (c : Fin 3) {u u' v : Fin n} (h : u = u') (p : SWalk E u v) :
    (h ▸ p).colCount c = p.colCount c := by
  subst h; rfl

private lemma colCount_cast_right {n : ℕ} {E : Fin n → Bool → Fin 3 → Fin n → Prop}
    (c : Fin 3) {u v v' : Fin n} (h : v = v') (p : SWalk E u v) :
    (h ▸ p).colCount c = p.colCount c := by
  subst h; rfl

private lemma exists_short_le_colCount {n : ℕ} (_hn : 0 < n)
    {E : Fin n → Bool → Fin 3 → Fin n → Prop}
    (c : Fin 3) {u v : Fin n} (p : SWalk E u v) :
    ∃ q : SWalk E u v, q.len < n ∧ q.colCount c ≤ p.colCount c := by
  suffices h : ∀ m : ℕ, ∀ (p : SWalk E u v), p.len = m →
      ∃ q : SWalk E u v, q.len < n ∧ q.colCount c ≤ p.colCount c from
    h p.len p rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro p hp
    by_cases hlt : p.len < n
    · exact ⟨p, hlt, le_rfl⟩
    · have hge : n ≤ p.len := Nat.le_of_not_lt hlt
      let f : Fin (p.len + 1) → Fin n := fun i => p.vertAt i.val
      have hcard : Fintype.card (Fin n) < Fintype.card (Fin (p.len + 1)) := by
        simp only [Fintype.card_fin]; omega
      obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
      have hpair : ∃ a b : ℕ, a < b ∧ b ≤ p.len ∧ p.vertAt a = p.vertAt b := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
        · exact ⟨i.val, j.val, h, Nat.lt_succ_iff.mp j.isLt, heq⟩
        · exact ⟨j.val, i.val, h, Nat.lt_succ_iff.mp i.isLt, heq.symm⟩
      obtain ⟨a, b, hab, hble, hveq⟩ := hpair
      let hdrop : SWalk E (p.vertAt a) v := hveq ▸ p.drop b
      let q : SWalk E u v := (p.take a).append hdrop
      have hqlen : q.len = a + (p.len - b) := by
        rw [len_append, len_take, min_eq_left (by omega)]
        dsimp only [hdrop]
        rw [len_cast hveq.symm, len_drop]
      have hqcnt : q.colCount c ≤ p.colCount c := by
        rw [colCount_append]
        dsimp only [hdrop]
        rw [colCount_cast c hveq.symm]
        have hdrop_le := colCount_drop_le_of_le c p (Nat.le_of_lt hab)
        have hsplit := colCount_take_add_drop c p a
        omega
      have hqlt : q.len < m := by omega
      obtain ⟨q', hq'l, hq'c⟩ := ih q.len hqlt q rfl
      exact ⟨q', hq'l, hq'c.trans hqcnt⟩

private lemma of_path {n : ℕ} {E : Fin n → Bool → Fin 3 → Fin n → Prop}
    (v : ℕ → Fin n) (b : ℕ → Bool) (c : ℕ → Fin 3) :
    ∀ (L : ℕ) (_h : ∀ t < L, E (v t) (b t) (c t) (v (t + 1))),
      ∃ w : SWalk E (v 0) (v L), w.len = L ∧
        (∀ t < L, w.bitAt t = b t) ∧
        (∀ t < L, w.colAt t = c t) := by
  intro L
  induction L generalizing v b c with
  | zero =>
    intro _
    exact ⟨.nil (v 0), rfl, fun _ ht => (Nat.not_lt_zero _ ht).elim,
      fun _ ht => (Nat.not_lt_zero _ ht).elim⟩
  | succ L ih =>
    intro h
    have hrest : ∀ t < L, E (v (t + 1)) (b (t + 1)) (c (t + 1)) (v (t + 1 + 1)) :=
      fun t ht => h (t + 1) (Nat.succ_lt_succ ht)
    obtain ⟨w, hwlen, hwbit, hwcol⟩ := ih (fun t => v (t + 1)) (fun t => b (t + 1))
      (fun t => c (t + 1)) hrest
    refine ⟨.cons (b 0) (c 0) (h 0 (Nat.succ_pos L)) w, ?_, ?_, ?_⟩
    · simp [len, hwlen]
    · intro t ht
      cases t with
      | zero => rfl
      | succ t => exact hwbit t (Nat.succ_lt_succ_iff.mp ht)
    · intro t ht
      cases t with
      | zero => rfl
      | succ t => exact hwcol t (Nat.succ_lt_succ_iff.mp ht)

private lemma bitAt_append_left {n : ℕ} {E : Fin n → Bool → Fin 3 → Fin n → Prop}
    {u v w : Fin n} (p : SWalk E u v) (q : SWalk E v w) :
    ∀ t < p.len, (p.append q).bitAt t = p.bitAt t := by
  induction p with
  | nil _ => intro t ht; simp [len] at ht
  | cons _ _ _ _ ih =>
    intro t ht
    cases t with
    | zero => rfl
    | succ t => exact ih q t (Nat.succ_lt_succ_iff.mp ht)

end SWalk

private inductive PWalk {n : ℕ} (E : Fin n → Bool → Fin 3 → Fin n → Prop) :
    V3 n → V3 n → Type
  | nil (u : V3 n) : PWalk E u u
  | cons {u v w : V3 n} (b : Bool) (c : Fin 3 → Fin 3)
      (h : ∀ i : Fin 3, E (u i) b (c i) (v i)) (rest : PWalk E v w) : PWalk E u w

namespace PWalk

private def len {n : ℕ} {E : Fin n → Bool → Fin 3 → Fin n → Prop} :
    ∀ {u v : V3 n}, PWalk E u v → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons _ _ _ r => r.len + 1

private def wt {n : ℕ} {E : Fin n → Bool → Fin 3 → Fin n → Prop} :
    ∀ {u v : V3 n}, PWalk E u v → ℤ
  | _, _, .nil _ => 0
  | _, _, .cons _ c _ r => stepWt c + r.wt

private def colCount {n : ℕ} {E : Fin n → Bool → Fin 3 → Fin n → Prop}
    (i : Fin 3) : ∀ {u v : V3 n}, PWalk E u v → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons _ c _ r => (if c i = i then 1 else 0) + r.colCount i

private lemma wt_eq_sum_colCount {n : ℕ} {E : Fin n → Bool → Fin 3 → Fin n → Prop}
    {u v : V3 n} (p : PWalk E u v) :
    p.wt = (∑ i : Fin 3, (p.colCount i : ℤ)) - (p.len : ℤ) := by
  induction p with
  | nil _ => simp [wt, colCount, len]
  | cons _ c _ r ih =>
    simp only [wt, len, ih, colCount, Nat.cast_add, Finset.sum_add_distrib, stepWt]
    have hsum : (∑ i : Fin 3, ((if c i = i then (1 : ℕ) else 0) : ℤ)) =
        ∑ i : Fin 3, if c i = i then (1 : ℤ) else 0 := by
      apply Finset.sum_congr rfl
      intro i _; split_ifs <;> simp
    have hsum' : (∑ i : Fin 3, (if c i = i then (1 : ℤ) else 0)) =
        ∑ i : Fin 3, ((if c i = i then (1 : ℕ) else 0) : ℤ) := hsum.symm
    push_cast at hsum' ⊢
    linarith

private lemma wt_le_two_mul_len {n : ℕ} {E : Fin n → Bool → Fin 3 → Fin n → Prop}
    {u v : V3 n} (p : PWalk E u v) : p.wt ≤ 2 * (p.len : ℤ) := by
  induction p with
  | nil _ => simp [wt, len]
  | cons _ c _ r ih =>
    simp only [wt, len, Nat.cast_add, Nat.cast_one]
    have h := stepWt_le_two c
    omega

private def append {n : ℕ} {E : Fin n → Bool → Fin 3 → Fin n → Prop} :
    ∀ {u v w : V3 n}, PWalk E u v → PWalk E v w → PWalk E u w
  | _, _, _, .nil _, q => q
  | _, _, _, .cons b c h r, q => .cons b c h (r.append q)

private lemma len_append {n : ℕ} {E : Fin n → Bool → Fin 3 → Fin n → Prop}
    {u v w : V3 n} (p : PWalk E u v) (q : PWalk E v w) :
    (p.append q).len = p.len + q.len := by
  induction p with
  | nil _ => simp [append, len]
  | cons _ _ _ _ ih => simp [append, len, ih, Nat.add_right_comm]

private lemma wt_append {n : ℕ} {E : Fin n → Bool → Fin 3 → Fin n → Prop}
    {u v w : V3 n} (p : PWalk E u v) (q : PWalk E v w) :
    (p.append q).wt = p.wt + q.wt := by
  induction p with
  | nil _ => simp [append, wt]
  | cons _ _ _ _ ih => simp [append, wt, ih, add_assoc]

private def rep {n : ℕ} {E : Fin n → Bool → Fin 3 → Fin n → Prop} {x : V3 n}
    (cyc : PWalk E x x) : ℕ → PWalk E x x
  | 0 => .nil x
  | k + 1 => cyc.append (cyc.rep k)

private lemma len_rep {n : ℕ} {E : Fin n → Bool → Fin 3 → Fin n → Prop} {x : V3 n}
    (cyc : PWalk E x x) (k : ℕ) : (cyc.rep k).len = k * cyc.len := by
  induction k with
  | zero => simp [rep, len]
  | succ k ih =>
    simp [rep, len_append, ih, Nat.succ_mul, Nat.add_comm]

private lemma wt_rep {n : ℕ} {E : Fin n → Bool → Fin 3 → Fin n → Prop} {x : V3 n}
    (cyc : PWalk E x x) (k : ℕ) : (cyc.rep k).wt = (k : ℤ) * cyc.wt := by
  induction k with
  | zero => simp [rep, wt]
  | succ k ih =>
    simp only [rep, wt_append, ih, Nat.cast_add, Nat.cast_one]
    ring

private def proj {n : ℕ} {E : Fin n → Bool → Fin 3 → Fin n → Prop}
    (i : Fin 3) : ∀ {u v : V3 n}, PWalk E u v → SWalk E (u i) (v i)
  | u, _, .nil _ => .nil (u i)
  | _, _, .cons b c h r => .cons b (c i) (h i) (r.proj i)

private lemma len_proj {n : ℕ} {E : Fin n → Bool → Fin 3 → Fin n → Prop}
    (i : Fin 3) {u v : V3 n} (p : PWalk E u v) : (p.proj i).len = p.len := by
  induction p with
  | nil _ => rfl
  | cons _ _ _ _ ih => simp [proj, SWalk.len, len, ih]

private lemma colCount_proj {n : ℕ} {E : Fin n → Bool → Fin 3 → Fin n → Prop}
    (i : Fin 3) {u v : V3 n} (p : PWalk E u v) : (p.proj i).colCount i = p.colCount i := by
  induction p with
  | nil _ => rfl
  | cons _ _ _ _ ih => simp [proj, SWalk.colCount, colCount, ih]

private def bitAt {n : ℕ} {E : Fin n → Bool → Fin 3 → Fin n → Prop} :
    ∀ {u v : V3 n}, PWalk E u v → ℕ → Bool
  | _, _, .nil _, _ => false
  | _, _, .cons b _ _ _, 0 => b
  | _, _, .cons _ _ _ r, t + 1 => r.bitAt t

private lemma bitAt_proj {n : ℕ} {E : Fin n → Bool → Fin 3 → Fin n → Prop}
    (i : Fin 3) {u v : V3 n} (p : PWalk E u v) (t : ℕ) :
    (p.proj i).bitAt t = p.bitAt t := by
  induction p generalizing t with
  | nil _ => rfl
  | cons _ _ _ _ ih =>
    cases t with
    | zero => rfl
    | succ t => exact ih t

private def vertAt {n : ℕ} {E : Fin n → Bool → Fin 3 → Fin n → Prop} :
    ∀ {u v : V3 n}, PWalk E u v → ℕ → V3 n
  | u, _, .nil _, _ => u
  | u, _, .cons _ _ _ _, 0 => u
  | _, _, .cons _ _ _ r, t + 1 => r.vertAt t

private def take {n : ℕ} {E : Fin n → Bool → Fin 3 → Fin n → Prop} :
    ∀ {u v : V3 n} (p : PWalk E u v) (k : ℕ), PWalk E u (p.vertAt k)
  | u, _, .nil _, _ => .nil u
  | u, _, .cons _ _ _ _, 0 => .nil u
  | _, _, .cons b c h r, k + 1 => .cons b c h (r.take k)

private def drop {n : ℕ} {E : Fin n → Bool → Fin 3 → Fin n → Prop} :
    ∀ {u v : V3 n} (p : PWalk E u v) (k : ℕ), PWalk E (p.vertAt k) v
  | _, _, .nil u, _ => .nil u
  | _, _, .cons b c h r, 0 => .cons b c h r
  | _, _, .cons _ _ _ r, k + 1 => r.drop k

private lemma len_cast {n : ℕ} {E : Fin n → Bool → Fin 3 → Fin n → Prop}
    {u u' v : V3 n} (h : u = u') (p : PWalk E u v) : (h ▸ p).len = p.len := by
  subst h; rfl

private lemma len_cast_right {n : ℕ} {E : Fin n → Bool → Fin 3 → Fin n → Prop}
    {u v v' : V3 n} (h : v = v') (p : PWalk E u v) : (h ▸ p).len = p.len := by
  subst h; rfl

private lemma wt_cast {n : ℕ} {E : Fin n → Bool → Fin 3 → Fin n → Prop}
    {u u' v : V3 n} (h : u = u') (p : PWalk E u v) : (h ▸ p).wt = p.wt := by
  subst h; rfl

private lemma wt_cast_right {n : ℕ} {E : Fin n → Bool → Fin 3 → Fin n → Prop}
    {u v v' : V3 n} (h : v = v') (p : PWalk E u v) : (h ▸ p).wt = p.wt := by
  subst h; rfl

private lemma len_take {n : ℕ} {E : Fin n → Bool → Fin 3 → Fin n → Prop}
    {u v : V3 n} (p : PWalk E u v) (k : ℕ) : (p.take k).len = min k p.len := by
  induction p generalizing k with
  | nil _ => simp [take, len]
  | cons _ _ _ r ih =>
    cases k with
    | zero => simp [take, len]
    | succ k =>
      change (r.take k).len + 1 = min (k + 1) (r.len + 1)
      rw [show (r.take k).len = min k r.len from ih k, Nat.succ_min_succ]

private lemma len_drop {n : ℕ} {E : Fin n → Bool → Fin 3 → Fin n → Prop}
    {u v : V3 n} (p : PWalk E u v) (k : ℕ) : (p.drop k).len = p.len - k := by
  induction p generalizing k with
  | nil _ => simp [drop, len]
  | cons _ _ _ r ih =>
    cases k with
    | zero => simp [drop, len]
    | succ k =>
      change (r.drop k).len = (r.len + 1) - (k + 1)
      rw [Nat.succ_sub_succ]
      exact ih k

private lemma wt_take_add_wt_drop {n : ℕ} {E : Fin n → Bool → Fin 3 → Fin n → Prop}
    {u v : V3 n} (p : PWalk E u v) (k : ℕ) : (p.take k).wt + (p.drop k).wt = p.wt := by
  induction p generalizing k with
  | nil _ => simp [take, drop, wt]
  | cons _ c _ r ih =>
    cases k with
    | zero => simp [take, drop, wt]
    | succ k =>
      change stepWt c + (r.take k).wt + (r.drop k).wt = stepWt c + r.wt
      rw [add_assoc, ih k]

private lemma vertAt_take {n : ℕ} {E : Fin n → Bool → Fin 3 → Fin n → Prop}
    {u v : V3 n} (p : PWalk E u v) (k t : ℕ) (ht : t ≤ k) :
    (p.take k).vertAt t = p.vertAt t := by
  induction p generalizing k t with
  | nil _ => rfl
  | cons _ _ _ r ih =>
    cases k with
    | zero =>
      have ht0 : t = 0 := by omega
      subst ht0; rfl
    | succ k =>
      cases t with
      | zero => rfl
      | succ t => exact ih k t (Nat.succ_le_succ_iff.mp ht)

private lemma exists_short {n : ℕ} (_hn : 0 < n) {E : Fin n → Bool → Fin 3 → Fin n → Prop}
    {u v : V3 n} (p : PWalk E u v) : ∃ q : PWalk E u v, q.len < n ^ 3 := by
  have hN : Fintype.card (V3 n) = n ^ 3 := by simp [V3]
  suffices h : ∀ m : ℕ, ∀ (p : PWalk E u v), p.len = m → ∃ q : PWalk E u v, q.len < n ^ 3 from
    h p.len p rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro p hp
    by_cases hlt : p.len < n ^ 3
    · exact ⟨p, hlt⟩
    · have hge : n ^ 3 ≤ p.len := Nat.le_of_not_lt hlt
      let f : Fin (p.len + 1) → V3 n := fun i => p.vertAt i.val
      have hcard : Fintype.card (V3 n) < Fintype.card (Fin (p.len + 1)) := by
        rw [hN, Fintype.card_fin]; omega
      obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
      have hpair : ∃ a b : ℕ, a < b ∧ b ≤ p.len ∧ p.vertAt a = p.vertAt b := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
        · exact ⟨i.val, j.val, h, Nat.lt_succ_iff.mp j.isLt, heq⟩
        · exact ⟨j.val, i.val, h, Nat.lt_succ_iff.mp i.isLt, heq.symm⟩
      obtain ⟨a, b, hab, hble, hveq⟩ := hpair
      let hdrop : PWalk E (p.vertAt a) v := hveq ▸ p.drop b
      let q : PWalk E u v := (p.take a).append hdrop
      have hqlen : q.len = a + (p.len - b) := by
        rw [len_append, len_take, min_eq_left (by omega)]
        dsimp only [hdrop]
        rw [len_cast hveq.symm, len_drop]
      have hqlt : q.len < m := by omega
      exact ih q.len hqlt q rfl

private lemma split_three {n : ℕ} {E : Fin n → Bool → Fin 3 → Fin n → Prop}
    {u v : V3 n} (p : PWalk E u v) {a b : ℕ} (hab : a ≤ b) (hble : b ≤ p.len) :
    ∃ (p1 : PWalk E u (p.vertAt a))
      (mid : PWalk E (p.vertAt a) (p.vertAt b))
      (p2 : PWalk E (p.vertAt b) v),
      p1.len = a ∧ mid.len = b - a ∧ p2.len = p.len - b ∧
      p1.wt + mid.wt + p2.wt = p.wt := by
  let pb : PWalk E u (p.vertAt b) := p.take b
  let p2 : PWalk E (p.vertAt b) v := p.drop b
  have hvb : pb.vertAt a = p.vertAt a := vertAt_take p b a hab
  let p1 : PWalk E u (p.vertAt a) := hvb ▸ pb.take a
  let mid : PWalk E (p.vertAt a) (p.vertAt b) := hvb ▸ pb.drop a
  refine ⟨p1, mid, p2, ?_, ?_, ?_, ?_⟩
  · rw [len_cast_right hvb, len_take, len_take, min_eq_left hble, min_eq_left hab]
  · rw [len_cast hvb, len_drop, len_take, min_eq_left hble]
  · exact len_drop p b
  · rw [wt_cast_right hvb, wt_cast hvb, wt_take_add_wt_drop pb a, wt_take_add_wt_drop p b]

private def castRight {n : ℕ} {E : Fin n → Bool → Fin 3 → Fin n → Prop}
    {u v v' : V3 n} (h : v = v') (p : PWalk E u v) : PWalk E u v' := h ▸ p

private lemma len_castRight {n : ℕ} {E : Fin n → Bool → Fin 3 → Fin n → Prop}
    {u v v' : V3 n} (h : v = v') (p : PWalk E u v) : (p.castRight h).len = p.len := by
  subst h; rfl

private lemma wt_castRight {n : ℕ} {E : Fin n → Bool → Fin 3 → Fin n → Prop}
    {u v v' : V3 n} (h : v = v') (p : PWalk E u v) : (p.castRight h).wt = p.wt := by
  subst h; rfl

private lemma shorten_neg_cycle {n : ℕ} (_hn : 0 < n) {E : Fin n → Bool → Fin 3 → Fin n → Prop}
    {x : V3 n} (cyc : PWalk E x x) (hlen : 1 ≤ cyc.len) (hwt : cyc.wt < 0) :
    ∃ (y : V3 n) (_ : PWalk E x y) (_ : PWalk E y x) (c : PWalk E y y),
      1 ≤ c.len ∧ c.len ≤ n ^ 3 ∧ c.wt < 0 := by
  have hN : Fintype.card (V3 n) = n ^ 3 := by simp [V3]
  suffices h : ∀ m : ℕ, ∀ {x : V3 n} (cyc : PWalk E x x),
      cyc.len = m → 1 ≤ cyc.len → cyc.wt < 0 →
      ∃ (y : V3 n) (_ : PWalk E x y) (_ : PWalk E y x) (c : PWalk E y y),
        1 ≤ c.len ∧ c.len ≤ n ^ 3 ∧ c.wt < 0 from h cyc.len cyc rfl hlen hwt
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro x cyc hm hlen hwt
    by_cases hle : cyc.len ≤ n ^ 3
    · exact ⟨x, .nil x, .nil x, cyc, hlen, hle, hwt⟩
    · have hgt : n ^ 3 < cyc.len := Nat.lt_of_not_ge hle
      let f : Fin cyc.len → V3 n := fun i => cyc.vertAt i.val
      have hcard : Fintype.card (V3 n) < Fintype.card (Fin cyc.len) := by
        rw [hN, Fintype.card_fin]; omega
      obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
      have hpair : ∃ a b : ℕ, a < b ∧ b < cyc.len ∧ cyc.vertAt a = cyc.vertAt b := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
        · exact ⟨i.val, j.val, h, j.isLt, heq⟩
        · exact ⟨j.val, i.val, h, i.isLt, heq.symm⟩
      obtain ⟨a, b, hab, hblt, hveq⟩ := hpair
      obtain ⟨p1, mid, p2, hp1l, hmidl, hp2l, hsum⟩ :=
        split_three cyc (a := a) (b := b) (by omega) (by omega)
      let c_mid : PWalk E (cyc.vertAt a) (cyc.vertAt a) := mid.castRight hveq.symm
      let c_out : PWalk E x x := p1.append (hveq.symm ▸ p2)
      have hcmid_len : c_mid.len = b - a := by
        dsimp only [c_mid]; rw [len_castRight hveq.symm, hmidl]
      have hcout_len : c_out.len = a + (cyc.len - b) := by
        rw [len_append, hp1l, len_cast hveq.symm, hp2l]
      have hcmid_wt : c_mid.wt = mid.wt := by
        dsimp only [c_mid]; rw [wt_castRight hveq.symm]
      have hcout_wt : c_out.wt = p1.wt + p2.wt := by
        rw [wt_append, wt_cast hveq.symm]
      by_cases hneg : c_mid.wt < 0
      · obtain ⟨y, ry1, ry2, c, hc1, hc2, hcwt⟩ :=
          ih c_mid.len (by omega) c_mid rfl (by omega) hneg
        exact ⟨y, p1.append ry1, ry2.append (hveq.symm ▸ p2), c, hc1, hc2, hcwt⟩
      · have hneg2 : c_out.wt < 0 := by omega
        exact ih c_out.len (by omega) c_out rfl (by omega) hneg2

private lemma shorten_or_lasso {n : ℕ} (hn : 0 < n) {E : Fin n → Bool → Fin 3 → Fin n → Prop}
    {u v : V3 n} (p : PWalk E u v) :
    (∃ q : PWalk E u v, q.len < n ^ 3 ∧ q.wt ≤ p.wt) ∨
    (∃ (x : V3 n) (p1 : PWalk E u x) (c : PWalk E x x) (p2 : PWalk E x v),
      p1.len < n ^ 3 ∧ 1 ≤ c.len ∧ c.len ≤ n ^ 3 ∧ c.wt < 0 ∧ p2.len < n ^ 3) := by
  have hN : Fintype.card (V3 n) = n ^ 3 := by simp [V3]
  suffices h : ∀ m : ℕ, ∀ (p : PWalk E u v), p.len = m →
      (∃ q : PWalk E u v, q.len < n ^ 3 ∧ q.wt ≤ p.wt) ∨
      (∃ (x : V3 n) (p1 : PWalk E u x) (c : PWalk E x x) (p2 : PWalk E x v),
        p1.len < n ^ 3 ∧ 1 ≤ c.len ∧ c.len ≤ n ^ 3 ∧ c.wt < 0 ∧ p2.len < n ^ 3) from
    h p.len p rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro p hp
    by_cases hlt : p.len < n ^ 3
    · exact Or.inl ⟨p, hlt, le_rfl⟩
    · have hge : n ^ 3 ≤ p.len := Nat.le_of_not_lt hlt
      let f : Fin (p.len + 1) → V3 n := fun i => p.vertAt i.val
      have hcard : Fintype.card (V3 n) < Fintype.card (Fin (p.len + 1)) := by
        rw [hN, Fintype.card_fin]; omega
      obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
      have hpair : ∃ a b : ℕ, a < b ∧ b ≤ p.len ∧ p.vertAt a = p.vertAt b := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
        · exact ⟨i.val, j.val, h, Nat.lt_succ_iff.mp j.isLt, heq⟩
        · exact ⟨j.val, i.val, h, Nat.lt_succ_iff.mp i.isLt, heq.symm⟩
      obtain ⟨a, b, hab, hble, hveq⟩ := hpair
      obtain ⟨p1, mid, p2, hp1l, hmidl, hp2l, hsum⟩ :=
        split_three p (a := a) (b := b) (by omega) hble
      let cyc : PWalk E (p.vertAt a) (p.vertAt a) := mid.castRight hveq.symm
      have hcyc_len : cyc.len = b - a := by
        dsimp only [cyc]; rw [len_castRight hveq.symm, hmidl]
      have hcyc_wt : cyc.wt = mid.wt := by
        dsimp only [cyc]; rw [wt_castRight hveq.symm]
      by_cases hneg : cyc.wt < 0
      · obtain ⟨y, ry1, ry2, c, hc1, hc2, hcwt⟩ :=
          shorten_neg_cycle hn cyc (by omega) hneg
        obtain ⟨q1, hq1⟩ := exists_short hn (p1.append ry1)
        obtain ⟨q2, hq2⟩ := exists_short hn (ry2.append (hveq.symm ▸ p2))
        exact Or.inr ⟨y, q1, c, q2, hq1, hc1, hc2, hcwt, hq2⟩
      · let q : PWalk E u v := p1.append (hveq.symm ▸ p2)
        have hqlen : q.len = a + (p.len - b) := by
          rw [len_append, hp1l, len_cast hveq.symm, hp2l]
        have hqwt : q.wt ≤ p.wt := by
          rw [wt_append, wt_cast hveq.symm]; omega
        rcases ih q.len (by omega) q rfl with ⟨q', hq'l, hq'w⟩ | hlasso
        · exact Or.inl ⟨q', hq'l, hq'w.trans hqwt⟩
        · exact Or.inr hlasso

private lemma of_common_prefix {n : ℕ} {E : Fin n → Bool → Fin 3 → Fin n → Prop}
    (v : Fin 3 → ℕ → Fin n) (b : ℕ → Bool) (c : Fin 3 → ℕ → Fin 3) :
    ∀ (L : ℕ) (_h : ∀ t < L, ∀ i : Fin 3, E (v i t) (b t) (c i t) (v i (t + 1))),
      ∃ w : PWalk E (fun i => v i 0) (fun i => v i L),
        w.len = L ∧
        ∀ i : Fin 3, w.colCount i =
          ((Finset.range L).filter (fun t => c i t = i)).card := by
  intro L
  induction L generalizing v b c with
  | zero =>
    intro _
    exact ⟨.nil _, rfl, fun i => by simp [colCount]⟩
  | succ L ih =>
    intro h
    have hrest : ∀ t < L, ∀ i : Fin 3,
        E (v i (t + 1)) (b (t + 1)) (c i (t + 1)) (v i (t + 1 + 1)) :=
      fun t ht i => h (t + 1) (Nat.succ_lt_succ ht) i
    obtain ⟨w, hwlen, hwcnt⟩ := ih (fun i t => v i (t + 1)) (fun t => b (t + 1))
      (fun i t => c i (t + 1)) hrest
    refine ⟨.cons (b 0) (fun i => c i 0) (h 0 (Nat.succ_pos L)) w, ?_, ?_⟩
    · simp [len, hwlen]
    · intro i
      rw [colCount, hwcnt i]
      have hrange : Finset.range (L + 1) = insert 0 ((Finset.range L).image Nat.succ) := by
        ext x
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_image]
        cases x with
        | zero => simp
        | succ k => simp
      rw [hrange, Finset.filter_insert]
      have h0 : 0 ∉ ((Finset.range L).image Nat.succ).filter (fun t => c i t = i) := by
        simp
      have hcard_img :
          (((Finset.range L).image Nat.succ).filter (fun t => c i t = i)).card =
          ((Finset.range L).filter (fun t => c i (t + 1) = i)).card := by
        rw [Finset.filter_image, Finset.card_image_of_injective _ Nat.succ_injective]
      split_ifs with hci
      · rw [Finset.card_insert_of_notMem h0, hcard_img]; omega
      · rw [hcard_img]; omega

end PWalk

private def prefCnt (F : List Bool → Fin 3) (w : List Bool) (c : Fin 3) : ℕ :=
  ((Finset.range w.length).filter (fun t => F (w.take (t + 1)) = c)).card

private lemma prefCnt_nil (F : List Bool → Fin 3) (c : Fin 3) :
    prefCnt F [] c = 0 := by
  simp [prefCnt]

private lemma prefCnt_append_singleton (F : List Bool → Fin 3) (w : List Bool) (b : Bool)
    (c : Fin 3) :
    prefCnt F (w ++ [b]) c = prefCnt F w c + (if F (w ++ [b]) = c then 1 else 0) := by
  unfold prefCnt
  rw [List.length_append, List.length_singleton, Finset.range_add_one, Finset.filter_insert]
  have hmem : w.length ∉ (Finset.range w.length).filter
      (fun t => F ((w ++ [b]).take (t + 1)) = c) := by
    simp
  have heq_set : (Finset.range w.length).filter (fun t => F ((w ++ [b]).take (t + 1)) = c) =
      (Finset.range w.length).filter (fun t => F (w.take (t + 1)) = c) := by
    apply Finset.filter_congr
    intro t ht
    have htle : t + 1 ≤ w.length := Finset.mem_range.mp ht
    rw [List.take_append_of_le_length htle]
  have hfull : (w ++ [b]).take (w.length + 1) = w ++ [b] := by
    apply List.take_of_length_le
    simp
  rw [hfull, heq_set]
  split_ifs with hF
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

private lemma prefCnt_eq_of_eq (F G : List Bool → Fin 3) (w : List Bool) (c : Fin 3)
    (h : ∀ u : List Bool, 1 ≤ u.length → u.length ≤ w.length → F u = G u) :
    prefCnt F w c = prefCnt G w c := by
  unfold prefCnt
  congr 1
  apply Finset.filter_congr
  intro t ht
  have htlt : t < w.length := Finset.mem_range.mp ht
  have hlen : (w.take (t + 1)).length = t + 1 := by
    rw [List.length_take]; omega
  rw [h (w.take (t + 1)) (by omega) (by omega)]

private lemma sum_prefCnt (F : List Bool → Fin 3) (w : List Bool) :
    ∑ c : Fin 3, prefCnt F w c = w.length := by
  induction w using List.reverseRecOn with
  | nil => simp [prefCnt_nil]
  | append_singleton w b ih =>
    simp_rw [prefCnt_append_singleton, Finset.sum_add_distrib, ih]
    have h1 : (∑ c : Fin 3, if F (w ++ [b]) = c then (1 : ℕ) else 0) = 1 := by
      simp
    simp [h1]

private lemma prefCnt_eq_path_filter (F : List Bool → Fin 3) (bits : ℕ → Bool)
    (L : ℕ) (c : Fin 3) :
    prefCnt F ((List.range L).map bits) c =
    ((Finset.range L).filter (fun t => F ((List.range (t + 1)).map bits) = c)).card := by
  unfold prefCnt
  rw [List.length_map, List.length_range]
  congr 1
  apply Finset.filter_congr
  intro t ht
  have htle : t + 1 ≤ L := Finset.mem_range.mp ht
  rw [← List.map_take, List.take_range, min_eq_left htle]

private lemma prefCnt_le_of_le (F : List Bool → Fin 3) (bits : ℕ → Bool)
    (L M : ℕ) (hLM : L ≤ M) (c : Fin 3) :
    prefCnt F ((List.range L).map bits) c ≤ prefCnt F ((List.range M).map bits) c := by
  rw [prefCnt_eq_path_filter, prefCnt_eq_path_filter]
  apply Finset.card_le_card
  intro t ht
  simp only [Finset.mem_filter, Finset.mem_range] at ht ⊢
  exact ⟨lt_of_lt_of_le ht.1 hLM, ht.2⟩

private lemma feasible_of_prefix_ok {n : ℕ} (s : Fin n)
    (E : Fin n → Bool → Fin 3 → Fin n → Prop) (acc : Fin n → Prop)
    (h_ok : ∀ (w : List Bool) (P : Fin 3 → ℕ × (ℕ → Fin n) × (ℕ → Bool) × (ℕ → Fin 3)),
      (∀ i : Fin 3,
        ((P i).2.1 0 = s ∧ acc ((P i).2.1 (P i).1) ∧
          (∀ t : ℕ, t < (P i).1 → E ((P i).2.1 t) ((P i).2.2.1 t) ((P i).2.2.2 t) ((P i).2.1 (t + 1)))) ∧
        w.length ≤ (P i).1 ∧
        (List.range w.length).map (P i).2.2.1 = w) →
      w.length ≤ ∑ i : Fin 3, ((Finset.range (P i).1).filter (fun t => (P i).2.2.2 t = i)).card) :
    ∃ F : List Bool → Fin 3,
      ∀ p : ℕ × (ℕ → Fin n) × (ℕ → Bool) × (ℕ → Fin 3),
        (p.2.1 0 = s ∧ acc (p.2.1 p.1) ∧
          (∀ t : ℕ, t < p.1 → E (p.2.1 t) (p.2.2.1 t) (p.2.2.2 t) (p.2.1 (t + 1)))) →
        ∀ c : Fin 3,
          ((Finset.range p.1).filter (fun t => F ((List.range (t + 1)).map p.2.2.1) = c)).card =
          ((Finset.range p.1).filter (fun t => p.2.2.2 t = c)).card := by
  let Path := ℕ × (ℕ → Fin n) × (ℕ → Bool) × (ℕ → Fin 3)
  let good : Path → Prop := fun p =>
    p.2.1 0 = s ∧ acc (p.2.1 p.1) ∧
    (∀ t : ℕ, t < p.1 → E (p.2.1 t) (p.2.2.1 t) (p.2.2.2 t) (p.2.1 (t + 1)))
  let ecnt : Path → Fin 3 → ℕ := fun p c =>
    ((Finset.range p.1).filter (fun t => p.2.2.2 t = c)).card
  let hasP : List Bool → Path → Prop := fun w p =>
    good p ∧ w.length ≤ p.1 ∧ (List.range w.length).map p.2.2.1 = w
  -- Build a sequence of functions G k agreeing on lengths <= k and maintaining the invariant.
  exact by
    classical
    let inv (k : ℕ) (g : List Bool → Fin 3) : Prop :=
      ∀ (w : List Bool), w.length ≤ k → ∀ p : Path, hasP w p →
        ∀ c : Fin 3, prefCnt g w c ≤ ecnt p c
    let ext (g : List Bool → Fin 3) (k : ℕ) : List Bool → Fin 3 := fun w =>
      if w.length = k + 1 then
        if h : ∃ c : Fin 3, ∀ p : Path, hasP w p →
            prefCnt g w.dropLast c + 1 ≤ ecnt p c
        then Classical.choose h else 0
      else g w
    have hstep : ∀ k g, inv k g → inv (k + 1) (ext g k) := by
      intro k g hg w hw p hp c
      by_cases hlen : w.length ≤ k
      · have heq := prefCnt_eq_of_eq (ext g k) g w c (fun u _ hule => by
          have : u.length ≠ k + 1 := by omega
          simp [ext, this])
        rw [heq]; exact hg w hlen p hp c
      · have hweq : w.length = k + 1 := by omega
        have hw_ne : w ≠ [] := by intro h; simp [h] at hweq
        let w0 := w.dropLast
        let b0 := w.getLast hw_ne
        have hw_split : w = w0 ++ [b0] := (List.dropLast_append_getLast hw_ne).symm
        have hw0_len : w0.length = k := by simp [w0, hweq]
        have hpick_ex : ∃ c0 : Fin 3, ∀ q : Path, hasP w q →
            prefCnt g w0 c0 + 1 ≤ ecnt q c0 := by
          by_contra hno
          push Not at hno
          choose P hPh hPlt using hno
          have hsum_le : ∑ i : Fin 3, ecnt (P i) i ≤ ∑ i : Fin 3, prefCnt g w0 i := by
            apply Finset.sum_le_sum; intro i _; have := hPlt i; omega
          rw [sum_prefCnt, hw0_len] at hsum_le
          dsimp only [ecnt] at hsum_le
          have hge := h_ok w P hPh
          omega
        let pickw : Fin 3 := Classical.choose hpick_ex
        have hpick_spec : ∀ q : Path, hasP w q → prefCnt g w0 pickw + 1 ≤ ecnt q pickw :=
          Classical.choose_spec hpick_ex
        have hpref_w : prefCnt (ext g k) w c = prefCnt g w0 c + (if pickw = c then 1 else 0) := by
          rw [hw_split, prefCnt_append_singleton]
          have hg'_eq : ext g k (w0 ++ [b0]) = pickw := by
            rw [← hw_split]
            dsimp only [ext]
            rw [ite_eq_left hweq, dite_eq_left hpick_ex]
          have hpref0 : prefCnt (ext g k) w0 c = prefCnt g w0 c :=
            prefCnt_eq_of_eq (ext g k) g w0 c (fun u _ hule => by
              have : u.length ≠ k + 1 := by omega
              simp [ext, this])
          rw [hg'_eq, hpref0]
        rw [hpref_w]
        split_ifs with hc_eq
        · subst hc_eq; exact hpick_spec p hp
        · have hp0 : hasP w0 p := by
            refine ⟨hp.1, by omega, ?_⟩
            have := congrArg (List.take k) hp.2.2
            rw [← List.map_take, List.take_range, min_eq_left (by omega)] at this
            rw [hw_split, List.take_append_of_le_length (by omega),
                List.take_of_length_le (by omega)] at this
            simpa [hw0_len] using this
          simpa using hg w0 (by omega) p hp0 c
    let G : ℕ → List Bool → Fin 3 := Nat.rec (fun _ => 0) (fun k g => ext g k)
    have hG_inv : ∀ k, inv k (G k) := by
      intro k
      induction k with
      | zero =>
        intro w hw p _ c
        have hwn : w = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hw)
        subst hwn; simp [prefCnt_nil]
      | succ k ih => exact hstep k (G k) ih
    have hG_stab : ∀ k m, k ≤ m → ∀ w, w.length ≤ k → G m w = G k w := by
      intro k m hkm
      induction hkm with
      | refl => intro _ _; rfl
      | @step m hkm' ih =>
        intro w hw
        have hne : w.length ≠ m + 1 := Nat.ne_of_lt (Nat.lt_succ_of_le (le_trans hw hkm'))
        change ext (G m) m w = G k w
        simp only [ext, hne, ite_false]
        exact ih w hw
    let F : List Bool → Fin 3 := fun w => G w.length w
    refine ⟨F, fun p hp c => ?_⟩
    let wp : List Bool := (List.range p.1).map p.2.2.1
    have hwp_len : wp.length = p.1 := by simp [wp]
    have hle : ∀ d : Fin 3, prefCnt F wp d ≤ ecnt p d := by
      intro d
      have hpeq : prefCnt F wp d = prefCnt (G p.1) wp d :=
        prefCnt_eq_of_eq F (G p.1) wp d (fun u _ hule => by
          have : u.length ≤ p.1 := by omega
          exact (hG_stab u.length p.1 this u le_rfl).symm)
      rw [hpeq]
      exact hG_inv p.1 wp (by omega) p ⟨hp, by omega, by simp [wp]⟩ d
    have hsum_eq : ∑ d : Fin 3, prefCnt F wp d = ∑ d : Fin 3, ecnt p d := by
      have hL : ∑ d : Fin 3, prefCnt F wp d = p.1 := by
        rw [sum_prefCnt, hwp_len]
      have hR : ∑ d : Fin 3, ecnt p d = p.1 := by
        dsimp only [ecnt]
        rw [← Finset.card_biUnion]
        · have : ((Finset.univ : Finset (Fin 3)).biUnion
              (fun d => (Finset.range p.1).filter (fun t => p.2.2.2 t = d))) =
              Finset.range p.1 := by
            ext t; simp
          rw [this, Finset.card_range]
        · intro d1 _ d2 _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro t ht1 ht2
          simp only [Finset.mem_filter] at ht1 ht2
          exact hne (ht1.2.symm.trans ht2.2)
      exact hL.trans hR.symm
    have h_eq : prefCnt F wp c = ecnt p c := by
      refine le_antisymm (hle c) ?_
      by_contra hlt_not
      have hlt : prefCnt F wp c < ecnt p c := lt_of_not_ge hlt_not
      have hsum_lt : ∑ d : Fin 3, prefCnt F wp d < ∑ d : Fin 3, ecnt p d :=
        Finset.sum_lt_sum (fun d _ => hle d) ⟨c, Finset.mem_univ c, hlt⟩
      omega
    exact (prefCnt_eq_path_filter F p.2.2.1 p.1 c).symm.trans h_eq

private lemma not_simultaneous_of_deficit {n : ℕ}
    (P : Fin 3 → ℕ × (ℕ → Fin n) × (ℕ → Bool) × (ℕ → Fin 3))
    (L : ℕ) (b : ℕ → Bool)
    (hlen : ∀ i : Fin 3, L ≤ (P i).1)
    (hbits : ∀ i : Fin 3, ∀ t < L, (P i).2.2.1 t = b t)
    (hdef : ∑ i : Fin 3, ((Finset.range (P i).1).filter (fun t => (P i).2.2.2 t = i)).card < L) :
    ¬ ∃ F : List Bool → Fin 3,
      ∀ i : Fin 3, ∀ c : Fin 3,
        ((Finset.range (P i).1).filter (fun t => F ((List.range (t + 1)).map (P i).2.2.1) = c)).card =
        ((Finset.range (P i).1).filter (fun t => (P i).2.2.2 t = c)).card := by
  rintro ⟨F, hF⟩
  have hle : ∑ i : Fin 3, prefCnt F ((List.range L).map b) i ≤
      ∑ i : Fin 3, ((Finset.range (P i).1).filter (fun t => (P i).2.2.2 t = i)).card := by
    apply Finset.sum_le_sum
    intro i _
    rw [← hF i i, ← prefCnt_eq_path_filter F (P i).2.2.1 (P i).1 i]
    have heq : (List.range L).map b = (List.range L).map (P i).2.2.1 := by
      apply List.map_congr_left
      intro t ht
      exact (hbits i t (List.mem_range.mp ht)).symm
    rw [heq]
    exact prefCnt_le_of_le F (P i).2.2.1 L (P i).1 (hlen i) i
  rw [sum_prefCnt, List.length_map, List.length_range] at hle
  omega

private lemma build_witness_from_walk {n : ℕ} (_hn : 0 < n) (s : Fin n)
    (E : Fin n → Bool → Fin 3 → Fin n → Prop) (acc : Fin n → Prop)
    {u : V3 n} {t : V3 n}
    (pw : PWalk E (fun _ => s) u)
    (tail : ∀ i : Fin 3, SWalk E (u i) (t i))
    (hacc : ∀ i : Fin 3, acc (t i))
    (htail_len : ∀ i : Fin 3, (tail i).len < n)
    (hneg : pw.wt + ∑ i : Fin 3, ((tail i).colCount i : ℤ) < 0)
    (hbound : pw.len + n ≤ 11 * n ^ 6) :
    ∃ P : Fin 3 → ℕ × (ℕ → Fin n) × (ℕ → Bool) × (ℕ → Fin 3),
      (∀ i : Fin 3,
        ((P i).2.1 0 = s ∧ acc ((P i).2.1 (P i).1) ∧
          (∀ k : ℕ, k < (P i).1 → E ((P i).2.1 k) ((P i).2.2.1 k) ((P i).2.2.2 k) ((P i).2.1 (k + 1)))) ∧
        (P i).1 ≤ 11 * n ^ 6) ∧
      ¬ ∃ F : List Bool → Fin 3,
        ∀ i : Fin 3, ∀ c : Fin 3,
          ((Finset.range (P i).1).filter (fun k => F ((List.range (k + 1)).map (P i).2.2.1) = c)).card =
          ((Finset.range (P i).1).filter (fun k => (P i).2.2.2 k = c)).card := by
  let full : ∀ i : Fin 3, SWalk E s (t i) := fun i => (pw.proj i).append (tail i)
  let P : Fin 3 → ℕ × (ℕ → Fin n) × (ℕ → Bool) × (ℕ → Fin 3) := fun i =>
    ((full i).len, (full i).vertAt, (full i).bitAt, (full i).colAt)
  refine ⟨P, fun i => ?_, ?_⟩
  · refine ⟨⟨SWalk.vertAt_zero _, by dsimp only [P]; rw [SWalk.vertAt_len]; exact hacc i,
      SWalk.step_ok (full i)⟩, ?_⟩
    dsimp only [P, full]
    rw [SWalk.len_append, PWalk.len_proj]
    have := htail_len i
    omega
  · apply not_simultaneous_of_deficit P pw.len pw.bitAt
    · intro i
      dsimp only [P, full]
      rw [SWalk.len_append, PWalk.len_proj]; omega
    · intro i k hk
      dsimp only [P, full]
      have hk' : k < (pw.proj i).len := by rw [PWalk.len_proj]; exact hk
      rw [SWalk.bitAt_append_left _ _ k hk', PWalk.bitAt_proj]
    · have hsum_eq :
          ∑ i : Fin 3, ((Finset.range (P i).1).filter (fun k => (P i).2.2.2 k = i)).card =
          (∑ i : Fin 3, pw.colCount i) + ∑ i : Fin 3, (tail i).colCount i := by
        simp_rw [P, SWalk.filter_range_eq_colCount, full, SWalk.colCount_append,
          PWalk.colCount_proj, Finset.sum_add_distrib]
      rw [hsum_eq]
      have hwt := PWalk.wt_eq_sum_colCount pw
      rw [← Nat.cast_sum] at hwt hneg
      omega

end TmThreeColourAux

theorem Conjectures.Goldbach.TmThreeColourOnlineQuotaWitness : (by
  exact
    ∃ C : ℕ, 0 < C ∧
      ∀ (n : ℕ) (s : Fin n) (E : Fin n → Bool → Fin 3 → Fin n → Prop)
        (acc : Fin n → Prop),
        let Path := ℕ × (ℕ → Fin n) × (ℕ → Bool) × (ℕ → Fin 3)
        let good := fun p : Path =>
          p.2.1 0 = s ∧ acc (p.2.1 p.1) ∧
          (∀ t : ℕ, t < p.1 → E (p.2.1 t) (p.2.2.1 t) (p.2.2.2 t) (p.2.1 (t+1)))
        let meets := fun (F : List Bool → Fin 3) (p : Path) =>
          ∀ c : Fin 3,
            ((Finset.range p.1).filter (fun t =>
              F ((List.range (t+1)).map p.2.2.1) = c)).card =
            ((Finset.range p.1).filter (fun t => p.2.2.2 t = c)).card
        (¬ ∃ F : List Bool → Fin 3, ∀ p : Path, good p → meets F p) →
        ∃ P : Fin 3 → Path,
          (∀ i : Fin 3, good (P i) ∧ (P i).1 ≤ C * n^6) ∧
          ¬ ∃ F : List Bool → Fin 3, ∀ i : Fin 3, meets F (P i)) := by
  refine ⟨11, by decide, ?_⟩
  intro n s E acc Path good meets hnot
  have hn : 0 < n := s.pos
  -- By contrapositive of `feasible_of_prefix_ok`, there is a word `w` and 3 paths `P0`
  -- witnessing a deficit.
  have hdef_ex : ∃ (w : List Bool) (P0 : Fin 3 → Path),
      (∀ i : Fin 3, good (P0 i) ∧ w.length ≤ (P0 i).1 ∧
        (List.range w.length).map (P0 i).2.2.1 = w) ∧
      ∑ i : Fin 3, ((Finset.range (P0 i).1).filter (fun t => (P0 i).2.2.2 t = i)).card <
        w.length := by
    by_contra h
    push Not at h
    exact hnot (TmThreeColourAux.feasible_of_prefix_ok s E acc h)
  obtain ⟨w, P0, hP0, hdef0⟩ := hdef_ex
  let L := w.length
  let b : ℕ → Bool := fun t => (P0 0).2.2.1 t
  have hbits : ∀ i : Fin 3, ∀ t < L, (P0 i).2.2.1 t = b t := by
    intro i t ht
    have h1 : (List.range L).map (P0 i).2.2.1 = (List.range L).map (P0 0).2.2.1 :=
      (hP0 i).2.2.trans (hP0 0).2.2.symm
    have := congrArg (fun l => l.getD t false) h1
    simpa [List.getD_eq_getElem?_getD, ht, b] using this
  -- Build the common initial product walk `pw` of length `L`.
  have hpref_steps : ∀ t < L, ∀ i : Fin 3,
      E ((P0 i).2.1 t) (b t) ((P0 i).2.2.2 t) ((P0 i).2.1 (t + 1)) := by
    intro t ht i
    rw [← hbits i t ht]
    exact (hP0 i).1.2.2 t (lt_of_lt_of_le ht (hP0 i).2.1)
  obtain ⟨pw, hpw_len, hpw_cnt⟩ :=
    TmThreeColourAux.PWalk.of_common_prefix (fun i => (P0 i).2.1) b (fun i => (P0 i).2.2.2) L hpref_steps
  -- Shorten each tail from `(P0 i).2.1 L` to `(P0 i).2.1 (P0 i).1` to length `< n`
  -- without increasing its `i`-edge count.
  let u0 : TmThreeColourAux.V3 n := fun i => (P0 i).2.1 0
  let uL : TmThreeColourAux.V3 n := fun i => (P0 i).2.1 L
  let tEnd : TmThreeColourAux.V3 n := fun i => (P0 i).2.1 (P0 i).1
  have htail_ex : ∀ i : Fin 3, ∃ q : TmThreeColourAux.SWalk E (uL i) (tEnd i),
      q.len < n ∧
      pw.colCount i + q.colCount i ≤
        ((Finset.range (P0 i).1).filter (fun t => (P0 i).2.2.2 t = i)).card := by
    intro i
    have hsteps : ∀ k < (P0 i).1 - L,
        E ((P0 i).2.1 (L + k)) ((P0 i).2.2.1 (L + k)) ((P0 i).2.2.2 (L + k))
          ((P0 i).2.1 (L + k + 1)) := by
      intro k hk
      exact (hP0 i).1.2.2 (L + k) (by omega)
    obtain ⟨raw, hraw_len, _, hraw_col⟩ := TmThreeColourAux.SWalk.of_path
      (fun k => (P0 i).2.1 (L + k))
      (fun k => (P0 i).2.2.1 (L + k))
      (fun k => (P0 i).2.2.2 (L + k))
      ((P0 i).1 - L) (by simpa [Nat.add_assoc] using hsteps)
    have hend : L + ((P0 i).1 - L) = (P0 i).1 := by
      have := (hP0 i).2.1; omega
    have hraw_cnt : raw.colCount i =
        ((Finset.range ((P0 i).1 - L)).filter (fun k => (P0 i).2.2.2 (L + k) = i)).card := by
      rw [← TmThreeColourAux.SWalk.filter_range_eq_colCount i raw, hraw_len]
      congr 1
      apply Finset.filter_congr
      intro k hk
      rw [hraw_col k (Finset.mem_range.mp hk)]
    have hsum_split : pw.colCount i + raw.colCount i =
        ((Finset.range (P0 i).1).filter (fun t => (P0 i).2.2.2 t = i)).card := by
      rw [hpw_cnt i, hraw_cnt]
      have hcard_shift :
          ((Finset.range ((P0 i).1 - L)).filter (fun k => (P0 i).2.2.2 (L + k) = i)).card =
          (((Finset.range ((P0 i).1 - L)).image (fun k => L + k)).filter
            (fun t => (P0 i).2.2.2 t = i)).card := by
        rw [Finset.filter_image, Finset.card_image_of_injective _ (fun x y h => by omega)]
      rw [hcard_shift, ← Finset.card_union_of_disjoint]
      · congr 1
        rw [← Finset.filter_union]
        congr 1
        ext t
        simp only [Finset.mem_union, Finset.mem_range, Finset.mem_image]
        constructor
        · rintro (ht | ⟨k, hk, rfl⟩) <;> omega
        · intro ht
          by_cases hlt : t < L
          · exact Or.inl hlt
          · exact Or.inr ⟨t - L, by omega, by omega⟩
      · rw [Finset.disjoint_left]
        intro t ht1 ht2
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image] at ht1 ht2
        rcases ht2.1 with ⟨k, _, rfl⟩
        omega
    have hend' : (P0 i).2.1 (L + ((P0 i).1 - L)) = tEnd i := congrArg (P0 i).2.1 hend
    let hraw : TmThreeColourAux.SWalk E (uL i) (tEnd i) := hend' ▸ raw
    have hraw_eq_cnt : hraw.colCount i = raw.colCount i :=
      TmThreeColourAux.SWalk.colCount_cast_right i hend' raw
    obtain ⟨q, hql, hqc⟩ := TmThreeColourAux.SWalk.exists_short_le_colCount hn i hraw
    exact ⟨q, hql, by omega⟩
  choose tail htail_len htail_le using htail_ex
  have hacc : ∀ i : Fin 3, acc (tEnd i) := fun i => (hP0 i).1.2.1
  have hu0 : u0 = fun _ => s := funext fun i => (hP0 i).1.1
  let pw0 : TmThreeColourAux.PWalk E (fun _ => s) uL := hu0 ▸ pw
  have hpw0_len : pw0.len = L := by
    rw [TmThreeColourAux.PWalk.len_cast hu0, hpw_len]
  have hpw0_wt : pw0.wt = pw.wt := TmThreeColourAux.PWalk.wt_cast hu0 pw
  have hneg0 : pw0.wt + ∑ i : Fin 3, ((tail i).colCount i : ℤ) < 0 := by
    have hsum_le : ∑ i : Fin 3, (pw.colCount i + (tail i).colCount i) ≤
        ∑ i : Fin 3, ((Finset.range (P0 i).1).filter (fun t => (P0 i).2.2.2 t = i)).card :=
      Finset.sum_le_sum fun i _ => htail_le i
    rw [Finset.sum_add_distrib] at hsum_le
    rw [hpw0_wt, TmThreeColourAux.PWalk.wt_eq_sum_colCount, hpw_len]
    rw [← Nat.cast_sum, ← Nat.cast_sum]
    omega
  have htail_cost_le : ∑ i : Fin 3, (tail i).colCount i ≤ 3 * n := by
    have h : ∑ i : Fin 3, (tail i).colCount i ≤ ∑ _i : Fin 3, n := by
      apply Finset.sum_le_sum
      intro i _
      exact le_trans (TmThreeColourAux.SWalk.colCount_le_len i (tail i)) (le_of_lt (htail_len i))
    simpa using h
  have hn_le_n6 : n ≤ n ^ 6 := Nat.le_self_pow (by decide) n
  have hn3_le_n6 : n ^ 3 ≤ n ^ 6 := Nat.pow_le_pow_right hn (by decide)
  have hn4_le_n6 : n ^ 4 ≤ n ^ 6 := Nat.pow_le_pow_right hn (by decide)
  rcases TmThreeColourAux.PWalk.shorten_or_lasso hn pw0 with
    ⟨q, hql, hqw⟩ | ⟨x, p1, c, p2, hp1l, hc1, hc2, hcwt, hp2l⟩
  · exact TmThreeColourAux.build_witness_from_walk hn s E acc q tail hacc htail_len
      (by omega) (by omega)
  · let N := n ^ 3
    let K := 4 * N + 3 * n + 1
    let pw' : TmThreeColourAux.PWalk E (fun _ => s) uL := p1.append ((c.rep K).append p2)
    have hwt' : pw'.wt + ∑ i : Fin 3, ((tail i).colCount i : ℤ) < 0 := by
      simp only [pw', TmThreeColourAux.PWalk.wt_append, TmThreeColourAux.PWalk.wt_rep]
      have h1 := TmThreeColourAux.PWalk.wt_le_two_mul_len p1
      have h2 := TmThreeColourAux.PWalk.wt_le_two_mul_len p2
      have hK_neg : (K : ℤ) * c.wt ≤ -(K : ℤ) := by
        have hcwt_le : c.wt ≤ -1 := by omega
        nlinarith
      have htailZ : (∑ i : Fin 3, ((tail i).colCount i : ℤ)) ≤ 3 * (n : ℤ) := by
        have : (∑ i : Fin 3, ((tail i).colCount i : ℤ)) =
            ((∑ i : Fin 3, (tail i).colCount i : ℕ) : ℤ) := by simp
        rw [this]; exact_mod_cast htail_cost_le
      have hp1Z : (p1.len : ℤ) ≤ (N : ℤ) := by exact_mod_cast (le_of_lt hp1l)
      have hp2Z : (p2.len : ℤ) ≤ (N : ℤ) := by exact_mod_cast (le_of_lt hp2l)
      omega
    have hlen' : pw'.len + n ≤ 11 * n ^ 6 := by
      simp only [pw', TmThreeColourAux.PWalk.len_append, TmThreeColourAux.PWalk.len_rep]
      have hmul : K * c.len ≤ K * N := Nat.mul_le_mul_left K hc2
      have hN_sq : N * N = n ^ 6 := by simp [N]; ring
      have hnN : n * N = n ^ 4 := by simp [N]; ring
      have hexp : K * N = 4 * n ^ 6 + 3 * n ^ 4 + n ^ 3 := by
        simp only [K]
        ring_nf
        nlinarith [hN_sq, hnN]
      omega
    exact TmThreeColourAux.build_witness_from_walk hn s E acc pw' tail hacc htail_len hwt' hlen'
