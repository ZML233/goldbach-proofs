import Conjectures.ArxivProblems.StrongFour.Pairing

/- Symmetric matrices with zero row sums are determined by their
   off-diagonal entries. Split each edge into its two endpoints and
   restore the diagonal. Translation cycles these five parts. -/

namespace FourBlocks
open Finset Function
variable {V : Type} [DecidableEq V]

def relabel (F : Form V) (σ : Equiv.Perm V) : Form V :=
  fun x y => F (x ∘ σ) y

theorem Good.relabelled {F : Form V} (h : Good F) (σ : Equiv.Perm V) :
    Good (relabel F σ) where
  fixed x y := h.fixed (x ∘ σ) y
  row x y i := by simp only [relabel, update_comp_equiv, h.row]
  col x y i := h.col (x ∘ σ) y i

theorem Good.plus {F H : Form V} (h : Good F) (k : Good H) :
    Good (fun x y => F x y + H x y) where
  fixed x y := by rw [h.fixed, k.fixed]
  row x y i := by rw [sum_add_distrib, h.row, k.row, add_zero]
  col x y i := by rw [sum_add_distrib, h.col, k.col, add_zero]

def piece (F : Form V) (i j : V) (a : R) : Form V := fun x y =>
  (if x i = a then F x y else 0) + (if x j = a then F x y else 0) -
  (if x i = x j then F (update x i a) y else 0)

lemma piece_sum {F : Form V} (h : Good F) (i j : V) (x y : V → R) :
    (∑ a, piece F i j a x y) = F x y + F x y := by
  simp only [piece, sum_sub_distrib, sum_add_distrib, Fintype.sum_ite_eq,
    sum_ite_irrel, sum_const_zero, h.row, ite_self, sub_zero]

lemma piece_col {F : Form V} (h : Good F) (i j : V) (a : R) (x y : V → R) (k : V) :
    (∑ t, piece F i j a x (update y k t)) = 0 := by
  simp only [piece, sum_sub_distrib, sum_add_distrib, sum_ite_irrel,
    sum_const_zero, h.col, ite_self, zero_add, sub_zero]

lemma swap_diagonal {F : Form V} {i j : V} (hij : i ≠ j)
    (hs : ∀ x y, F (x ∘ Equiv.swap i j) y = F x y) (x y : V → R) (a : R) :
    F (update (update x j (x i)) i a) y = F (update x j a) y := by
  have e : update (update x j (x i)) i a = update x j a ∘ Equiv.swap i j := by
    funext k
    by_cases h : k = i
    · subst k
      simp
    by_cases g : k = j
    · subst k
      simp [hij, hij.symm]
    rw [comp_apply, Equiv.swap_apply_of_ne_of_ne h g, update_of_ne h, update_of_ne g, update_of_ne g]
  rw [e, hs]

lemma piece_row {F : Form V} (h : Good F) {i j : V} (hij : i ≠ j)
    (hs : ∀ x y, F (x ∘ Equiv.swap i j) y = F x y)
    (a : R) (x y : V → R) (k : V) :
    (∑ t, piece F i j a (update x k t) y) = 0 := by
  by_cases hi : i = k
  · subst k
    simp only [piece, update_self, update_of_ne hij.symm, update_idem, sum_sub_distrib,
      sum_add_distrib, Fintype.sum_ite_eq', sum_ite_irrel, h.row, sum_const_zero,
      ite_self, add_zero, sub_self]
  by_cases hj : j = k
  · subst k
    simp only [piece, update_self, update_of_ne hij, sum_sub_distrib, sum_add_distrib,
      Fintype.sum_ite_eq', Fintype.sum_ite_eq, sum_ite_irrel, h.row, sum_const_zero,
      ite_self, zero_add, swap_diagonal hij hs, sub_self]
  simp only [piece, update_of_ne hi, update_of_ne hj, update_comm (Ne.symm hi), sum_sub_distrib,
    sum_add_distrib, sum_ite_irrel, h.row, sum_const_zero, ite_self, zero_add, sub_self]

lemma piece_rot {F : Form V} (h : Good F) (i j : V) (a : R) (x y : V → R) :
    piece F i j (a+1) (rot x) (rot y) = piece F i j a x y := by
  have hu : update (rot x) i (a + 1) = rot (update x i a) :=
    (comp_update (fun z : R => z + 1) x i a).symm
  unfold piece
  rw [hu, h.fixed, h.fixed]
  simp only [rot, add_left_inj]

lemma orbit_zero (f : R → R) (h : ∀ a, f (a+1) = f a) : (∑ a, f a) = 0 := by
  have hn (n : ℕ) : f n = f 0 := by
    induction n with
    | zero => rw [Nat.cast_zero]
    | succ n ih => rw [Nat.cast_succ, h, ih]
  have he (a : R) : f a = f 0 := by simpa using hn a.val
  simp only [he, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  rw [show ((5:ℕ):R) = 0 by decide, zero_mul]

variable [Fintype V]

lemma symmetric_test_zero {F : Form V} (h : Good F) {i j : V} (hij : i ≠ j)
    (hs : ∀ x y, F (x ∘ Equiv.swap i j) y = F x y) : test F = 0 := by
  have hz : (∑ a, test (piece F i j a)) = 0 := by
    apply orbit_zero
    intro a
    exact rotated_test (piece_row h hij hs a) (piece_col h i j a) (piece_rot h i j a)
  rw [← test_sum] at hz
  simp only [piece_sum h, ← two_mul, test_smul] at hz
  have hn : ∀ r : R, 2 * r = 0 → r = 0 := by decide +kernel
  exact hn _ hz

theorem test_swap {F : Form V} (h : Good F) {i j : V} (hij : i ≠ j) :
    test (relabel F (Equiv.swap i j)) = -test F := by
  let σ := Equiv.swap i j
  have hs (x y : V → R) :
      relabel F σ (x ∘ σ) y + F (x ∘ σ) y = relabel F σ x y + F x y := by
    have he : (x ∘ σ) ∘ σ = x := by
      funext v
      simp [σ]
    rw [relabel, he, add_comm]
    rfl
  exact add_eq_zero_iff_eq_neg.mp ((test_add _ _).symm.trans
    (symmetric_test_zero ((h.relabelled σ).plus h) hij hs))

end FourBlocks
