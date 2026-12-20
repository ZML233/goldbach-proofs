/-!
Boolean cubes encoded as unsigned bitsets. Bit number a represents the
subset whose characteristic vector is the binary expansion of a. Adding
coordinate i keeps one copy of the old bitset or lays down a second copy
at offset 2^i. The upper and lower closure tests differ only in which of
these two copies is permitted at that coordinate.
-/
namespace EXBrick.SW613.Packed

def expand (lo hi : Bool) (x w : Nat) : Nat :=
  (if lo then x else 0) ||| (if hi then x <<< w else 0)

def layers (upper : Bool) (v : Nat) : Nat → Nat
  | 0 => 1
  | m+1 =>
    expand (!upper || !(v.testBit m)) (upper || v.testBit m) (layers upper v m) (2^m)

def down (m v : Nat) : Nat := layers false v m

def up (m b : Nat) : Nat := if b < 2^m then layers true b m else 0

def bits (f : Nat → Nat) (L : List Nat) : Nat :=
  L.foldr (fun a z => f a ||| z) 0

def checkMasks (m : Nat) (V N : List Nat) : Bool :=
  decide ((bits (down m) V ||| bits (up m) N) = 2^(2^m)-1)

variable {m v b a x w : Nat} {lo hi upper : Bool} {V N : List Nat}

private theorem mem_expand (h : (expand lo hi x w).testBit a = true) :
    (lo = true ∧ x.testBit a = true) ∨
      (hi = true ∧ w ≤ a ∧ x.testBit (a-w) = true) := by
  rw [expand,Nat.testBit_or,Bool.or_eq_true] at h
  cases h with
  | inl h =>
    left
    cases lo with
    | false => simp at h
    | true => exact ⟨rfl,h⟩
  | inr h =>
    right
    cases hi with
    | false => simp at h
    | true =>
      simp only [ite_true,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
      exact ⟨rfl,h⟩

private def allows (u t s : Bool) : Prop :=
  if u then t = true → s = true else s = true → t = true

private theorem allows_low {u t : Bool} (h : (!u || !t) = true) :
    allows u t false := by cases u <;> cases t <;> simp_all [allows]

private theorem allows_high {u t : Bool} (h : (u || t) = true) :
    allows u t true := by cases u <;> cases t <;> simp_all [allows]

private theorem mem_layers (h : (layers upper v m).testBit a = true) :
    a < 2^m ∧ ∀ i < m, allows upper (v.testBit i) (a.testBit i) := by
  induction m generalizing a with
  | zero =>
    change Nat.testBit (2^0) a = true at h
    rw [Nat.testBit_two_pow,decide_eq_true_eq] at h
    exact ⟨by rw [← h]; decide,fun i hi => by omega⟩
  | succ m ih =>
    rw [layers] at h
    rw [Nat.pow_succ]
    rcases mem_expand h with ⟨hlo,hl⟩ | ⟨hhi,hge,hh⟩
    · obtain ⟨ha,hsub⟩ := ih hl
      refine ⟨by omega,?_⟩
      intro i hi
      by_cases he : i = m
      · rw [he,Nat.testBit_lt_two_pow ha]
        exact allows_low hlo
      · exact hsub i (by omega)
    · obtain ⟨ha,hsub⟩ := ih hh
      have he : a = 2^m+(a-2^m) := by omega
      refine ⟨by omega,?_⟩
      intro i hi
      rw [he]
      by_cases hei : i = m
      · rw [hei,Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow ha]
        exact allows_high hhi
      · have him : i < m := by omega
        rw [Nat.testBit_two_pow_add_gt him]
        exact hsub i him

private theorem and_keep (ha : a < 2^m)
    (h : ∀ i < m, a.testBit i = true → v.testBit i = true) : (a &&& v) = a := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < m
  · cases e : a.testBit i with
    | false => rfl
    | true => rw [h i hi e]; rfl
  · have hh : a < 2^i := Nat.lt_of_lt_of_le ha
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
    rw [Nat.testBit_lt_two_pow hh]
    rfl

theorem down_sound (h : (down m v).testBit a = true) : (a &&& v) = a := by
  obtain ⟨ha,hsub⟩ := mem_layers (upper := false) (v := v) (m := m) (a := a) h
  exact and_keep ha (fun i hi => hsub i hi)

theorem up_sound (h : (up m b).testBit a = true) : (a &&& b) = b := by
  unfold up at h
  split at h
  · rename_i hb
    have hsub := (mem_layers h).2
    rw [Nat.and_comm]
    exact and_keep hb (fun i hi => hsub i hi)
  · simp at h

private theorem mem_bits {f : Nat → Nat} {L : List Nat}
    (h : (bits f L).testBit a = true) : ∃ t ∈ L, (f t).testBit a = true := by
  induction L with
  | nil => simp [bits] at h
  | cons t L ih =>
    change (f t ||| bits f L).testBit a = true at h
    rw [Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with ht | hL
    · exact ⟨t,by simp,ht⟩
    · obtain ⟨z,hz,hz'⟩ := ih hL
      exact ⟨z,by simp [hz],hz'⟩

theorem checkMasks_sound (h : checkMasks m V N = true) {a : Nat} (ha : a < 2^m) :
    (∃ v ∈ V, (a &&& v) = a) ∨ ∃ b ∈ N, (a &&& b) = b := by
  rw [checkMasks,decide_eq_true_eq] at h
  have hit : (bits (down m) V ||| bits (up m) N).testBit a = true := by
    rw [h,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    exact ha
  rw [Nat.testBit_or,Bool.or_eq_true] at hit
  rcases hit with hV | hN
  · obtain ⟨v,hv,hv'⟩ := mem_bits hV
    exact Or.inl ⟨v,hv,down_sound hv'⟩
  · obtain ⟨b,hb,hb'⟩ := mem_bits hN
    exact Or.inr ⟨b,hb,up_sound hb'⟩

end EXBrick.SW613.Packed
