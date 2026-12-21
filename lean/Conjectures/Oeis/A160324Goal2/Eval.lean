import Conjectures.Oeis.A160324Goal2.Bounds

-- SPDX-License-Identifier: Apache-2.0
-- Verify the polynomial identities with integer coefficients before
-- converting the resulting nonnegative coordinates to natural numbers.

namespace SeriesPolygonal

def L (p x : Int) := p*(x*x) + (2-p)*x

def evalZ : Int → List Int → Int
  | _, [] => 0
  | p, x::xs => L p x + evalZ (p+1) xs

theorem from_nat (p x : Nat) : L p x = 2*(P p x : Int) := by
  have h := twiceI p x
  unfold L
  grind

theorem eval_total (p : Nat) (xs : List Int) (h : ∀ x ∈ xs, 0 ≤ x) :
    evalZ p xs = 2*(total p (xs.map Int.toNat) : Int) := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (by simp)
    have he := from_nat p x.toNat
    rw [Int.toNat_of_nonneg hx] at he
    have hi := ih (p+1) (fun y hy => h y (List.mem_cons_of_mem x hy))
    rw [Int.natCast_add,show ((1:Nat):Int) = 1 by rfl] at hi
    rw [evalZ,hi,he,List.map_cons,total,Int.natCast_add]
    grind

theorem realize {p m n : Nat} (xs : List Int) (hl : xs.length = m)
    (hp : ∀ x ∈ xs, 0 ≤ x) (he : evalZ p xs = 2*(n:Int)) : Rep p m n := by
  refine ⟨xs.map Int.toNat,by rw [List.length_map,hl],?_⟩
  rw [eval_total p xs hp] at he
  omega

theorem split6 (n : Nat) :
    ∃ s : Nat, P 8 s ≤ 27 ∧ ((n:Int) - P 8 s) % 4 = 0 := by
  have h : ∀ i : Fin 4, P 8 i.val ≤ 27 ∧ P 8 i.val % 4 = i.val := by decide
  obtain ⟨hb,he⟩ := h ⟨n % 4,by omega⟩
  change P 8 (n % 4) % 4 = n % 4 at he
  exact ⟨n % 4,hb,by omega⟩

theorem split7 (n : Nat) :
    ∃ s t : Nat, P 9 s + P 11 t ≤ 5000 ∧ ((n:Int)-P 9 s-P 11 t) % 23 = 18 := by
  have h : ∀ i : Fin 23, ∃ s t : Fin 23, P 9 s.val + P 11 t.val ≤ 5000 ∧
      ((i.val:Int)-P 9 s.val-P 11 t.val) % 23 = 18 := by decide +kernel
  obtain ⟨s,t,hb,he⟩ := h ⟨n % 23,by omega⟩
  change (((n % 23 : Nat):Int) - P 9 s.val - P 11 t.val) % 23 = 18 at he
  exact ⟨s.val,t.val,hb,by omega⟩

end SeriesPolygonal
