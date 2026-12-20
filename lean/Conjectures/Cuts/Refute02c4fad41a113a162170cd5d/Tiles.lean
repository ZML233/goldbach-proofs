import Conjectures.Cuts.Refute02c4fad41a113a162170cd5d.Alphabet

/-
SPDX-License-Identifier: Apache-2.0
Mathematical construction adapted and formalized from Xu Cao and Wenxuan Xiao,
The Post Correspondence Problem Is Undecidable with Three Pairs (16 Dec 2026),
https://doi.org/10.5281/zenodo.25297734 (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/).
-/

namespace ThreePCP

def ordinary (b : Bool) : ℕ := if b then 0 else 1
def bit (i : ℕ) : Bool := decide (i ≠ 1)

inductive Pieces : List ℕ → List ℕ → ℕ → Prop
  | last (w : Word) : Pieces (w.map ordinary) [] w.length
  | step (w : Word) {is gs : List ℕ} {n : ℕ} :
      Pieces is gs n → Pieces (w.map ordinary ++ 2::is) (w.length::gs) n

theorem Pieces.parse (is : List ℕ) (hi : ∀ i ∈ is, i < 3) : ∃ gs n, Pieces is gs n := by
  induction is with
  | nil => exact ⟨_, _, .last []⟩
  | cons i is ih =>
    obtain ⟨gs, n, h⟩ := ih (fun j hj => hi j (.tail _ hj))
    by_cases e : i = 2
    · subst i; exact ⟨_, _, .step [] h⟩
    have hi' := hi i (.head _)
    have ei : ordinary (bit i) = i := by
      simp only [ordinary, bit, decide_eq_true_eq]; split <;> omega
    rw [← ei]
    cases h with
    | last w => exact ⟨_, _, .last (bit i::w)⟩
    | step w h => exact ⟨_, _, .step (bit i::w) h⟩

theorem Pieces.bounds {is gs : List ℕ} {n : ℕ} (h : Pieces is gs n) :
    ∀ i ∈ is, i < 3 := by
  have hb (w : Word) : ∀ i ∈ w.map ordinary, i < 3 := by
    intro i hi
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hi
    cases b <;> decide
  induction h with
  | last w => exact hb w
  | step w _ ih =>
    intro i hi
    rcases List.mem_append.mp hi with h | h
    · exact hb w i h
    · rcases List.mem_cons.mp h with h | h
      · omega
      · exact ih i h

def Picks : Word → List ℕ → ℕ → Prop
  | x, [], n => x.length = n
  | x, g::gs, n => ∃ a b : Word, x = a ++ true::b ∧ a.length = g ∧ Picks b gs n

theorem map_bit (w : Word) : (w.map ordinary).map bit = w := by
  have h : bit ∘ ordinary = id := by funext b; cases b <;> rfl
  simp [List.map_map, h]

theorem picks_iff (x : Word) (gs : List ℕ) (n : ℕ) :
    Picks x gs n ↔ ∃ is, Pieces is gs n ∧ is.map bit = x := by
  constructor
  · induction gs generalizing x with
    | nil =>
      intro h
      rw [← show x.length = n from h]
      exact ⟨_, .last x, map_bit x⟩
    | cons g gs ih =>
      rintro ⟨a, b, rfl, rfl, h⟩
      obtain ⟨is, hh, rfl⟩ := ih b h
      exact ⟨_, .step a hh, by rw [List.map_append, map_bit]; rfl⟩
  · rintro ⟨is, h, rfl⟩
    induction h with
    | last w => rw [map_bit]; rfl
    | step w _ ih =>
      rw [List.map_append, map_bit]
      exact ⟨w, _, rfl, rfl, ih⟩

namespace Sheet

variable (S : Sheet)

def top (i : ℕ) := rotated (S.glyph (bit i))
def bot (i : ℕ) := if i = 2 then true :: raw (S.encode S.header) else [false]

def tiles : List (Word × Word) :=
  [(S.top 0, S.bot 0), (S.top 1, S.bot 1), (S.top 2, S.bot 2)]

theorem top_eval (is : List ℕ) :
    is.flatMap S.top ++ [true] = true :: raw (S.encode (is.map bit)) := by
  rw [← rotate]
  simp [rotated, encode, List.flatMap_map, List.flatMap_assoc]
  rfl

theorem bot_ordinary (w : Word) :
    (w.map ordinary).flatMap S.bot = List.replicate w.length false := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.map_cons, List.flatMap_cons, ih, List.length_cons, List.replicate_succ]
    cases a <;> rfl

theorem bot_eval {is gs : List ℕ} {n : ℕ} (h : Pieces is gs n) :
    is.flatMap S.bot ++ [true] = raw (S.below gs n) := by
  induction h with
  | last w => rw [bot_ordinary]; simp [raw, below]
  | step w _ ih =>
    rw [List.flatMap_append, bot_ordinary, List.flatMap_cons, List.append_assoc, List.append_assoc,
      ih, below, show S.bot 2 = true :: raw (S.encode S.header) by rfl]
    simp [raw]

theorem tiles_raw : solves S.tiles ↔
    ∃ is : List ℕ, is ≠ [] ∧ (∀ i ∈ is, i < 3) ∧
      is.flatMap S.top ++ [true] = is.flatMap S.bot ++ [true] := by
  have e (i : ℕ) (hi : i < S.tiles.length) : S.tiles.getD i ([],[]) = (S.top i, S.bot i) := by
    change i < 3 at hi
    have h : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases h with rfl | rfl | rfl <;> rfl
  have h₁ (is : List ℕ) (h : ∀ i ∈ is, i < 3) :
      (is.flatMap fun i => (S.tiles.getD i ([],[])).1) = is.flatMap S.top ∧
      (is.flatMap fun i => (S.tiles.getD i ([],[])).2) = is.flatMap S.bot := by
    constructor <;> apply List.flatMap_congr <;> intro i hi <;> rw [e i (h i hi)]
  constructor
  · rintro ⟨_, is, ne, h, he⟩
    rw [(h₁ is h).1, (h₁ is h).2] at he
    exact ⟨is, ne, h, by rw [he]⟩
  · rintro ⟨is, ne, h, he⟩
    exact ⟨rfl, is, ne, h, by rw [(h₁ is h).1, (h₁ is h).2]; exact List.append_cancel_right he⟩

theorem tiles_groups : solves S.tiles ↔
    ∃ (x : Word) (gs : List ℕ) (n : ℕ),
      Picks x gs n ∧ S.encode (true :: x) = S.encode S.header ++ S.below gs n := by
  rw [S.tiles_raw]
  constructor
  · rintro ⟨is, hn, hb, he⟩
    cases is with
    | nil => contradiction
    | cons i is =>
      rw [top_eval, List.flatMap_cons, List.append_assoc] at he
      have hi : i = 2 := by
        by_contra h
        simp [bot, h] at he
      subst i
      obtain ⟨gs, n, hp⟩ := Pieces.parse is (fun j hj => hb _ (.tail _ hj))
      rw [bot_eval S hp, show S.bot 2 = true :: raw (S.encode S.header) by rfl, List.cons_append,
        List.cons.injEq] at he
      refine ⟨_, gs, n, (picks_iff _ _ _).mpr ⟨is, hp, rfl⟩, raw_inj ?_⟩
      rw [show raw (S.encode S.header ++ S.below gs n) =
        raw (S.encode S.header) ++ raw (S.below gs n) from List.flatMap_append]
      exact he.2
  · rintro ⟨x, gs, n, hp, he⟩
    obtain ⟨is, hpp, rfl⟩ := (picks_iff x gs n).mp hp
    refine ⟨2::is, List.cons_ne_nil _ _, ?_, ?_⟩
    · intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · decide
      · exact hpp.bounds _ hi
    · rw [top_eval, List.flatMap_cons, List.append_assoc, bot_eval S hpp,
        show (2::is).map bit = true :: is.map bit by rfl, he,
        show S.bot 2 = true :: raw (S.encode S.header) by rfl]
      simp [raw]

theorem tiles_moves : solves S.tiles ↔
    ∃ (x v : Word), Picks x (v.map S.gap) (S.gap true) ∧
      true :: (true :: x) = S.text (true :: v) ++ [true] := by
  rw [tiles_groups]
  constructor
  · rintro ⟨x, gs, n, hp, he⟩
    obtain ⟨y, ey, hy⟩ := (S.enc_split _ _ _).mp he
    obtain ⟨v, rfl, rfl, rfl⟩ := (S.enc_below _ _ _).mp hy
    refine ⟨x, v, hp, ?_⟩
    rw [ey, show S.text (true::v) = (true::S.header) ++ S.text v by rfl, List.append_assoc]
    rfl
  · rintro ⟨x, v, hp, he⟩
    rw [show S.text (true::v) = (true::S.header) ++ S.text v by rfl, List.append_assoc,
        List.cons_append, List.cons.injEq] at he
    exact ⟨_, _, _, hp, (S.enc_split _ _ _).mpr ⟨_, he.2,
      (S.enc_below _ _ _).mpr ⟨v, rfl, rfl, rfl⟩⟩⟩

end Sheet
end ThreePCP
