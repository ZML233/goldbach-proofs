import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic

open scoped BigOperators
open Finset

namespace PfaffianBridgeResearch

def dir {n : ℕ} (a b : Fin n) : ℤ := if a < b then 1 else -1

theorem dir_sq {n : ℕ} (a b : Fin n) : dir a b * dir a b = 1 := by
  unfold dir
  split <;> norm_num

theorem dir_symm {n : ℕ} {a b : Fin n} (h : a ≠ b) :
    dir b a = - dir a b := by
  unfold dir
  split_ifs <;> norm_num <;> omega

def crossSign {n : ℕ} (a b c d : Fin n) : ℤ :=
  dir a c * dir a d * dir b c * dir b d

theorem crossSign_swap_left {n : ℕ} (a b c d : Fin n) :
    crossSign b a c d = crossSign a b c d := by
  unfold crossSign
  ring

theorem crossSign_swap_right {n : ℕ} (a b c d : Fin n) :
    crossSign a b d c = crossSign a b c d := by
  unfold crossSign
  ring

theorem crossSign_eq_if {n : ℕ} {a b c d : Fin n}
    (hab : a < b) (hcd : c < d) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) :
    crossSign a b c d =
      if (a < c ∧ c < b ∧ b < d) ∨ (c < a ∧ a < d ∧ d < b) then -1 else 1 := by
  unfold crossSign dir
  split_ifs <;> norm_num <;> omega

def flip {n : ℕ} (π : Equiv.Perm (Fin n)) (a b : Fin n) : ℤ :=
  dir (π a) (π b) * dir a b

theorem flip_symm {n : ℕ} (π : Equiv.Perm (Fin n)) {a b : Fin n}
    (h : a ≠ b) : flip π b a = flip π a b := by
  unfold flip
  rw [dir_symm h, dir_symm (π.injective.ne h)]
  ring

theorem flip_sq {n : ℕ} (π : Equiv.Perm (Fin n)) (a b : Fin n) :
    flip π a b * flip π a b = 1 := by
  unfold flip
  calc
    _ = (dir (π a) (π b) * dir (π a) (π b)) * (dir a b * dir a b) := by ring
    _ = 1 := by rw [dir_sq, dir_sq, mul_one]

theorem crossSign_comp {n : ℕ} (π : Equiv.Perm (Fin n)) (a b c d : Fin n) :
    crossSign (π a) (π b) (π c) (π d) = crossSign a b c d *
      (flip π a c * flip π a d * flip π b c * flip π b d) := by
  symm
  calc
    _ = crossSign (π a) (π b) (π c) (π d) *
        ((dir a c * dir a c) * (dir a d * dir a d) *
         (dir b c * dir b c) * (dir b d * dir b d)) := by
      unfold crossSign flip
      ring
    _ = _ := by simp only [dir_sq, mul_one]

theorem prod_flag {ι : Type*} (S : Finset ι) (p : ι → Prop) [DecidablePred p] :
    (∏ i ∈ S, (if p i then (-1 : ℤ) else 1)) = (-1 : ℤ) ^ (S.filter p).card := by
  rw [← Finset.prod_filter, Finset.prod_const]

def pairsLT (n : ℕ) := (Finset.univ : Finset (Fin n)).sigma Finset.Iio

theorem perm_sign_prod_flip {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (π.sign : ℤ) = ∏ p ∈ pairsLT n, flip π p.2 p.1 := by
  rw [Equiv.Perm.sign_eq_prod_prod_Iio]
  simp only [pairsLT, Finset.prod_sigma', Units.coe_prod, apply_ite, Units.val_one, Units.val_neg]
  refine Finset.prod_congr rfl fun p hp => ?_
  have h : p.2 < p.1 := Finset.mem_Iio.mp (Finset.mem_sigma.mp hp).2
  simp [flip, dir, h]

theorem perm_sign_eq_inversion_pow {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (π.sign : ℤ) = (-1 : ℤ) ^
      ((pairsLT n).filter fun p => π p.1 < π p.2).card := by
  rw [← prod_flag, perm_sign_prod_flip]
  refine Finset.prod_congr rfl fun p hp => ?_
  have h : p.2 < p.1 := Finset.mem_Iio.mp (Finset.mem_sigma.mp hp).2
  have hn : π p.1 ≠ π p.2 := π.injective.ne h.ne.symm
  unfold flip dir
  simp only [ite_eq_left h, mul_one]
  split_ifs <;> first | rfl | omega


end PfaffianBridgeResearch
