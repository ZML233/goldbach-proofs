import Conjectures.Goldbach.FcxFull.TableCore
import Conjectures.Goldbach.FcxFull.Recovery
import Conjectures.Goldbach.FcxFull.UnitCase

/-
SPDX-License-Identifier: Apache-2.0
Recover all six entries from the ordered powers, including the free
exponent when the first base is one.
-/

namespace FullCheck

def Solution := fun (x a y b z c : ℕ) =>
      0 < x ∧ 0 < y ∧ 0 < z ∧ 2 ≤ a ∧ 2 ≤ b ∧ 2 ≤ c ∧
      a*b + b*c + c*a < a*b*c ∧ Nat.Coprime x y ∧
      x^a ≤ y^b ∧ x^a + y^b = z^c

def Listed := fun (x a y b z c : ℕ) =>
      (x = 1 ∧ 7 ≤ a ∧ y = 2 ∧ b = 3 ∧ z = 3 ∧ c = 2) ∨
      (x,a,y,b,z,c) ∈ ( {(2, 5, 7, 2, 3, 4), (13, 2, 7, 3, 2, 9), (2, 7, 17, 3, 71, 2), (3, 5, 11, 4, 122, 2), (17, 7, 76271, 3, 21063928, 2), (1414, 3, 2213459, 2, 65, 7), (9262, 3, 15312283, 2, 113, 7), (43, 8, 96222, 3, 30042907, 2), (33, 8, 1549034, 2, 15613, 3)} : Finset (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ))

abbrev choices : Finset (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := {(2, 5, 7, 2, 3, 4), (13, 2, 7, 3, 2, 9), (2, 7, 17, 3, 71, 2), (3, 5, 11, 4, 122, 2), (17, 7, 76271, 3, 21063928, 2), (1414, 3, 2213459, 2, 65, 7), (9262, 3, 15312283, 2, 113, 7), (43, 8, 96222, 3, 30042907, 2), (33, 8, 1549034, 2, 15613, 3)}

private def rows1 : Finset (ℕ × ℕ × ℕ) := {(32, 49, 81),(169, 343, 512),(128, 4913, 5041),(243, 14641, 14884)}
private def bases1 : Finset (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := {(2, 5, 7, 2, 3, 4),(13, 2, 7, 3, 2, 9),(2, 7, 17, 3, 71, 2),(3, 5, 11, 4, 122, 2)}
private def rows2 : Finset (ℕ × ℕ × ℕ) := {(410338673, 443688652450511, 443689062789184),(2827145944, 4899400744681, 4902227890625)}
private def bases2 : Finset (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := {(17, 7, 76271, 3, 21063928, 2),(1414, 3, 2213459, 2, 65, 7)}
private def rows3 : Finset (ℕ × ℕ × ℕ) := {(794537372728, 234466010672089, 235260548044817),(11688200277601, 890888060733048, 902576261010649),(1406408618241, 2399506333156, 3805914951397)}
private def bases3 : Finset (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := {(9262, 3, 15312283, 2, 113, 7),(43, 8, 96222, 3, 30042907, 2),(33, 8, 1549034, 2, 15613, 3)}

private theorem split_table : table = {(1,8,9)} ∪ (rows1 ∪ (rows2 ∪ rows3)) := by
  decide +kernel

theorem recover {x a y b z c : ℕ} (hs : Solution x a y b z c)
    (ht : (x^a,y^b,z^c) ∈ table) : Listed x a y b z c := by
  rw [split_table, Finset.mem_union, Finset.mem_singleton, Finset.mem_union, Finset.mem_union] at ht
  rcases ht with h|h|h|h
  · obtain ⟨hx,hy,hz,ha,hb,hc,he,_,_,hsum⟩ := hs
    simp only [Prod.mk.injEq] at h
    obtain ⟨h₁,h₂,h₃⟩ := h
    have hx' : x = 1 := by
      by_contra! hn
      have := Nat.one_lt_pow (show a ≠ 0 by omega) (show 1 < x by omega)
      omega
    have hy' : 2 ≤ y := by
      by_contra! hn
      rw [show y=1 by omega, one_pow] at h₂
      omega
    have hz' : 2 ≤ z := by
      by_contra! hn
      rw [show z=1 by omega, one_pow] at h₃
      omega
    obtain ⟨rfl,rfl,rfl,rfl⟩ := CombinedBound.unit_gap z y c b hz' hy' hc hb (by omega)
    exact .inl ⟨hx',by omega,rfl,rfl,rfl,rfl⟩
  · exact .inr ((by decide +kernel : bases1 ⊆ choices) (recover1 x a y b z c hs h))
  · exact .inr ((by decide +kernel : bases2 ⊆ choices) (recover2 x a y b z c hs h))
  exact .inr ((by decide +kernel : bases3 ⊆ choices) (recover3 x a y b z c hs h))

theorem verify {x a y b z c : ℕ} (h : Listed x a y b z c) : Solution x a y b z c := by
  rcases h with ⟨rfl,ha,rfl,rfl,rfl,rfl⟩|h
  · unfold Solution
    exact ⟨by decide,by decide,by decide,by omega,by decide,by decide,by omega,
      by decide,by rw [one_pow]; decide,by rw [one_pow]; decide⟩
  have hc : ∀ u ∈ choices, Solution u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2 := by
    intro u hu
    simp only [choices, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold Solution <;> decide +kernel
  exact hc (x,a,y,b,z,c) h

end FullCheck
