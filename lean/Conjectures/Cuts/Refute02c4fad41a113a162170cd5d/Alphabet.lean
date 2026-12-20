import Conjectures.Cuts.Refute02c4fad41a113a162170cd5d.Source

/-
SPDX-License-Identifier: Apache-2.0
Mathematical construction adapted and formalized from Xu Cao and Wenxuan Xiao,
The Post Correspondence Problem Is Undecidable with Three Pairs (16 Dec 2026),
https://doi.org/10.5281/zenodo.25297734 (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/).
-/

namespace ThreePCP

abbrev Word := List Bool

def raw (g : List ℕ) := g.flatMap fun n => List.replicate n false ++ [true]

theorem sep_cancel {a b : ℕ} {u v : Word}
    (h : List.replicate a false ++ true :: u = List.replicate b false ++ true :: v) :
    a = b ∧ u = v := by
  induction a generalizing b with
  | zero => cases b <;> simp [List.replicate_succ] at h ⊢; exact h
  | succ a ih =>
    cases b with
    | zero => simp [List.replicate_succ] at h
    | succ b =>
      rw [List.replicate_succ, List.replicate_succ, List.cons_append, List.cons_append,
        List.cons.injEq] at h
      exact ⟨congrArg Nat.succ (ih h.2).1, (ih h.2).2⟩

theorem raw_inj : Function.Injective raw := by
  intro g f h
  induction g generalizing f with
  | nil =>
    cases f with
    | nil => rfl
    | cons n ns => simp [raw] at h
  | cons n ns ih =>
    cases f with
    | nil => simp [raw] at h
    | cons m ms =>
      simp only [raw, List.flatMap_cons, List.append_assoc, List.cons_append, List.nil_append] at h
      obtain ⟨rfl, he⟩ := sep_cancel h
      exact congrArg _ (ih he)

def rotated (g : List ℕ) := g.flatMap fun n => true :: List.replicate n false

theorem rotate (g : List ℕ) : rotated g ++ [true] = true :: raw g := by
  induction g with
  | nil => rfl
  | cons n g ih =>
    change ((true :: List.replicate n false) ++ rotated g) ++ [true] =
      true :: ((List.replicate n false ++ [true]) ++ raw g)
    rw [List.append_assoc, ih, List.cons_append, List.append_assoc, List.singleton_append]

structure Sheet where
  t : ℕ
  d : ℕ
  ht : 2 ≤ t
  hd : 2 ≤ d
  W : Word
  size : W.length + t + 1 = (t+1)*d

namespace Sheet
variable (S : Sheet)

def stride (m : Bool) := if m then 1 else S.t+1
def gap (m : Bool) := S.stride m * S.d - 1
def glyph (m : Bool) := if m then [S.gap true]
  else S.gap false :: List.replicate (S.t-1) (S.gap true)
def encode (l : Word) := l.flatMap S.glyph
def header := List.replicate (S.t-1) true ++ S.W
def write (m : Bool) := if m then true :: S.header else false :: S.W
def text (v : Word) := v.flatMap S.write
def walk (v : Word) := (v.map S.stride).sum

theorem gap_lt : S.gap true < S.gap false := by
  have ht := S.ht
  have hd := S.hd
  have h : 2*S.d ≤ (S.t+1)*S.d := Nat.mul_le_mul_right _ (by omega)
  simp only [gap, stride, ite_true, Bool.false_eq_true, ite_false, one_mul]
  omega

theorem gap_inj : Function.Injective S.gap := by
  intro a b h
  have := S.gap_lt
  cases a <;> cases b <;> first | rfl | omega

theorem stride_pos (m : Bool) : 0 < S.stride m := by cases m <;> simp [stride]
theorem gap_succ (m : Bool) : S.gap m + 1 = S.stride m * S.d :=
  Nat.sub_add_cancel (Nat.mul_pos (S.stride_pos m) (lt_of_lt_of_le (by decide) S.hd))

theorem enc_true (n : ℕ) : S.encode (List.replicate n true) = List.replicate n (S.gap true) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.replicate_succ]
    exact congrArg (List.cons _) ih

theorem enc_append (a b : Word) : S.encode (a++b) = S.encode a ++ S.encode b :=
  List.flatMap_append

theorem enc_step (m : Bool) (l : Word) :
    S.encode (S.write m ++ l) = S.gap m :: (S.encode S.header ++ S.encode l) := by
  rw [enc_append]
  cases m with
  | true => rfl
  | false =>
    rw [header, enc_append, enc_true]
    rfl

theorem enc_head (a : Bool) (u : Word) :
    S.encode (a :: u) = S.gap a :: ((S.glyph a).tail ++ S.encode u) := by
  cases a <;> rfl

theorem enc_split (x u : Word) (r : List ℕ) :
    S.encode x = S.encode u ++ r ↔ ∃ y, x = u ++ y ∧ S.encode y = r := by
  induction u generalizing x with
  | nil => simp [show S.encode [] = [] by rfl]
  | cons a u ih =>
    cases x with
    | nil => simp [enc_head, show S.encode [] = [] by rfl]
    | cons b x =>
      rw [enc_head, enc_head, List.cons_append, List.cons.injEq, S.gap_inj.eq_iff]
      by_cases h : b = a
      · subst b
        rw [List.append_assoc, List.append_cancel_left_eq, ih]
        simp
      · simp [h]

def below : List ℕ → ℕ → List ℕ
  | [], n => [n]
  | g::gs, n => g :: (S.encode S.header ++ below gs n)

theorem enc_end (x : Word) (n : ℕ) :
    S.encode x = [n] ↔ x = [true] ∧ n = S.gap true := by
  cases x with
  | nil => simp [encode]
  | cons b x =>
    cases b with
    | false =>
      have ht := S.ht
      simp [enc_head, glyph, show S.t-1 ≠ 0 by omega]
    | true =>
      cases x with
      | nil => simp [encode, glyph, eq_comm]
      | cons a y => simp [enc_head, glyph]

theorem enc_below (x : Word) (gs : List ℕ) (n : ℕ) :
    S.encode x = S.below gs n ↔ ∃ v : Word,
      gs = v.map S.gap ∧ n = S.gap true ∧ x = S.text v ++ [true] := by
  induction gs generalizing x with
  | nil => simp [below, enc_end, text, and_comm]
  | cons g gs ih =>
    constructor
    · intro h
      have hg : ∃ m, g = S.gap m := by
        cases x with
        | nil => simp [encode, below] at h
        | cons b y =>
          rw [enc_head, below, List.cons.injEq] at h
          exact ⟨b, h.1.symm⟩
      obtain ⟨m, rfl⟩ := hg
      have ep : S.encode x = S.encode (S.write m) ++ S.below gs n := by
        have e := S.enc_step m []
        rw [List.append_nil, show S.encode [] = [] by rfl, List.append_nil] at e
        rw [h, below, e, List.cons_append]
      obtain ⟨y, rfl, hy⟩ := (S.enc_split _ _ _).mp ep
      obtain ⟨v, rfl, hn, rfl⟩ := (ih _).mp hy
      exact ⟨m::v, rfl, hn, by simp [text]⟩
    · rintro ⟨v, hv, hn, rfl⟩
      cases v with
      | nil => contradiction
      | cons b v =>
        simp only [List.map_cons, List.cons.injEq] at hv
        rw [show S.text (b::v) = S.write b ++ S.text v by rfl, List.append_assoc,
          enc_step, below, hv.1, (ih _).mpr ⟨v, hv.2, hn, rfl⟩]

end Sheet
end ThreePCP
