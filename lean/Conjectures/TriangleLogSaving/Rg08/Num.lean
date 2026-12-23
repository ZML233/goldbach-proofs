import Mathlib
import Conjectures.TriangleLogSaving.Rg08.Struct

/- RG08, numeric part. Kernel checks of the cherry counts in three
classes and of the fifteen cherries used by the chain. -/
namespace RG8
open Finset PhaseRows JR11Code JG11

set_option maxRecDepth 100000 in
lemma s2_0 : ∑ y ∈ cls 0, ((nb 0 y).card * (nb 0 y).card - (nb 0 y).card) ≤ 23814 := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma s2_1 : ∑ y ∈ cls 1, ((nb 1 y).card * (nb 1 y).card - (nb 1 y).card) ≤ 16566 := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma s2_3 : ∑ y ∈ cls 3, ((nb 3 y).card * (nb 3 y).card - (nb 3 y).card) ≤ 17142 := by
  decide +kernel

lemma hB0 : max (chs 0).card (chs (swp 0)).card ≤ 23814 := by
  have h : swp 0 = 0 := by decide
  rw [h, max_self, card_chs]
  exact s2_0

lemma hB1 : max (chs 1).card (chs (swp 1)).card ≤ 17142 := by
  have h : swp 1 = 3 := by decide
  rw [h, card_chs, card_chs]
  exact max_le (s2_1.trans (by norm_num)) s2_3

lemma hB3 : max (chs 3).card (chs (swp 3)).card ≤ 17142 := by
  have h : swp 3 = 1 := by decide
  rw [h, card_chs, card_chs]
  exact max_le s2_3 (s2_1.trans (by norm_num))

/-- The checks for one cherry c, l, l' of class k. The rows i1 and i2 are
the two-point rows of c with l and of c with l'. U holds the points that
earlier steps used and w is the number of free points of the class. -/
def Side (U : Finset (Fin 171)) (k w : ℕ) (c l l' : Fin 171) (i1 i2 : ℕ) : Prop :=
  i1 ∈ range 175 ∧ i2 ∈ range 175 ∧ row i1 = {c.val, l.val} ∧ row i2 = {c.val, l'.val} ∧
  RGTwo.code c.val = k ∧ RGTwo.code l.val = k ∧ RGTwo.code l'.val = k ∧
  c ≠ l ∧ c ≠ l' ∧ l ≠ l' ∧ c ∉ U ∧ l ∉ U ∧ l' ∉ U ∧
  ((univ.filter fun x : Fin 171 => RGTwo.code x.val = k) \ U).card = w

set_option maxRecDepth 100000 in
lemma side1 : Side (∅) 0 48 0 1 2 32 33 := by
  unfold Side
  decide +kernel

set_option maxRecDepth 100000 in
lemma side2 : Side (insert 0 (insert 1 (insert 2 ∅))) 0 45 3 8 17 34 35 := by
  unfold Side
  decide +kernel

set_option maxRecDepth 100000 in
lemma side3 : Side (insert 3 (insert 8 (insert 17 (insert 0 (insert 1 (insert 2 ∅)))))) 0 42 25 28 31 36 37 := by
  unfold Side
  decide +kernel

set_option maxRecDepth 100000 in
lemma side4 : Side (insert 25 (insert 28 (insert 31 (insert 3 (insert 8 (insert 17 (insert 0 (insert 1 (insert 2 ∅))))))))) 0 39 32 40 48 50 51 := by
  unfold Side
  decide +kernel

set_option maxRecDepth 100000 in
lemma side5 : Side (insert 32 (insert 40 (insert 48 (insert 25 (insert 28 (insert 31 (insert 3 (insert 8 (insert 17 (insert 0 (insert 1 (insert 2 ∅)))))))))))) 0 36 49 51 64 60 61 := by
  unfold Side
  decide +kernel

set_option maxRecDepth 100000 in
lemma side6 : Side (insert 49 (insert 51 (insert 64 (insert 32 (insert 40 (insert 48 (insert 25 (insert 28 (insert 31 (insert 3 (insert 8 (insert 17 (insert 0 (insert 1 (insert 2 ∅))))))))))))))) 1 43 4 7 9 40 41 := by
  unfold Side
  decide +kernel

set_option maxRecDepth 100000 in
lemma side7 : Side (insert 4 (insert 7 (insert 9 (insert 49 (insert 51 (insert 64 (insert 32 (insert 40 (insert 48 (insert 25 (insert 28 (insert 31 (insert 3 (insert 8 (insert 17 (insert 0 (insert 1 (insert 2 ∅)))))))))))))))))) 1 40 10 13 15 44 45 := by
  unfold Side
  decide +kernel

set_option maxRecDepth 100000 in
lemma side8 : Side (insert 10 (insert 13 (insert 15 (insert 4 (insert 7 (insert 9 (insert 49 (insert 51 (insert 64 (insert 32 (insert 40 (insert 48 (insert 25 (insert 28 (insert 31 (insert 3 (insert 8 (insert 17 (insert 0 (insert 1 (insert 2 ∅))))))))))))))))))))) 1 37 21 23 30 46 47 := by
  unfold Side
  decide +kernel

set_option maxRecDepth 100000 in
lemma side9 : Side (insert 21 (insert 23 (insert 30 (insert 10 (insert 13 (insert 15 (insert 4 (insert 7 (insert 9 (insert 49 (insert 51 (insert 64 (insert 32 (insert 40 (insert 48 (insert 25 (insert 28 (insert 31 (insert 3 (insert 8 (insert 17 (insert 0 (insert 1 (insert 2 ∅)))))))))))))))))))))))) 1 34 42 44 57 56 57 := by
  unfold Side
  decide +kernel

set_option maxRecDepth 100000 in
lemma side10 : Side (insert 42 (insert 44 (insert 57 (insert 21 (insert 23 (insert 30 (insert 10 (insert 13 (insert 15 (insert 4 (insert 7 (insert 9 (insert 49 (insert 51 (insert 64 (insert 32 (insert 40 (insert 48 (insert 25 (insert 28 (insert 31 (insert 3 (insert 8 (insert 17 (insert 0 (insert 1 (insert 2 ∅))))))))))))))))))))))))))) 1 31 58 59 60 58 59 := by
  unfold Side
  decide +kernel

set_option maxRecDepth 100000 in
lemma side11 : Side (insert 58 (insert 59 (insert 60 (insert 42 (insert 44 (insert 57 (insert 21 (insert 23 (insert 30 (insert 10 (insert 13 (insert 15 (insert 4 (insert 7 (insert 9 (insert 49 (insert 51 (insert 64 (insert 32 (insert 40 (insert 48 (insert 25 (insert 28 (insert 31 (insert 3 (insert 8 (insert 17 (insert 0 (insert 1 (insert 2 ∅)))))))))))))))))))))))))))))) 3 43 5 11 12 28 29 := by
  unfold Side
  decide +kernel

set_option maxRecDepth 100000 in
lemma side12 : Side (insert 5 (insert 11 (insert 12 (insert 58 (insert 59 (insert 60 (insert 42 (insert 44 (insert 57 (insert 21 (insert 23 (insert 30 (insert 10 (insert 13 (insert 15 (insert 4 (insert 7 (insert 9 (insert 49 (insert 51 (insert 64 (insert 32 (insert 40 (insert 48 (insert 25 (insert 28 (insert 31 (insert 3 (insert 8 (insert 17 (insert 0 (insert 1 (insert 2 ∅))))))))))))))))))))))))))))))))) 3 40 14 16 19 42 43 := by
  unfold Side
  decide +kernel

set_option maxRecDepth 100000 in
lemma side13 : Side (insert 14 (insert 16 (insert 19 (insert 5 (insert 11 (insert 12 (insert 58 (insert 59 (insert 60 (insert 42 (insert 44 (insert 57 (insert 21 (insert 23 (insert 30 (insert 10 (insert 13 (insert 15 (insert 4 (insert 7 (insert 9 (insert 49 (insert 51 (insert 64 (insert 32 (insert 40 (insert 48 (insert 25 (insert 28 (insert 31 (insert 3 (insert 8 (insert 17 (insert 0 (insert 1 (insert 2 ∅)))))))))))))))))))))))))))))))))))) 3 37 26 27 33 48 49 := by
  unfold Side
  decide +kernel

set_option maxRecDepth 100000 in
lemma side14 : Side (insert 26 (insert 27 (insert 33 (insert 14 (insert 16 (insert 19 (insert 5 (insert 11 (insert 12 (insert 58 (insert 59 (insert 60 (insert 42 (insert 44 (insert 57 (insert 21 (insert 23 (insert 30 (insert 10 (insert 13 (insert 15 (insert 4 (insert 7 (insert 9 (insert 49 (insert 51 (insert 64 (insert 32 (insert 40 (insert 48 (insert 25 (insert 28 (insert 31 (insert 3 (insert 8 (insert 17 (insert 0 (insert 1 (insert 2 ∅))))))))))))))))))))))))))))))))))))))) 3 34 36 38 39 64 65 := by
  unfold Side
  decide +kernel

set_option maxRecDepth 100000 in
lemma side15 : Side (insert 36 (insert 38 (insert 39 (insert 26 (insert 27 (insert 33 (insert 14 (insert 16 (insert 19 (insert 5 (insert 11 (insert 12 (insert 58 (insert 59 (insert 60 (insert 42 (insert 44 (insert 57 (insert 21 (insert 23 (insert 30 (insert 10 (insert 13 (insert 15 (insert 4 (insert 7 (insert 9 (insert 49 (insert 51 (insert 64 (insert 32 (insert 40 (insert 48 (insert 25 (insert 28 (insert 31 (insert 3 (insert 8 (insert 17 (insert 0 (insert 1 (insert 2 ∅)))))))))))))))))))))))))))))))))))))))))) 3 31 41 45 46 68 69 := by
  unfold Side
  decide +kernel

end RG8
