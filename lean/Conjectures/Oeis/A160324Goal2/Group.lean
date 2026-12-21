import Conjectures.Oeis.A160324Goal2.Eval

-- SPDX-License-Identifier: Apache-2.0

namespace SeriesPolygonal

def Universal (p : Nat) :=
  ∀ n : Nat, ∃ x y z : Nat, P p x + P (p+1) y + P (p+2) z = n

theorem as_integers {p : Nat} (h : Universal p) (n : Nat) :
    ∃ x y z : Int, 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧
      L p x + L (p+1:Nat) y + L (p+2:Nat) z = 2*(n:Int) := by
  obtain ⟨x,y,z,he⟩ := h n
  refine ⟨x,y,z,by omega,by omega,by omega,?_⟩
  rw [from_nat,from_nat,from_nat]
  omega

theorem triple (n : Nat) (h : Universal 2) : Rep 2 3 n := by
  obtain ⟨x,y,z,he⟩ := h n
  exact ⟨[x,y,z],rfl,by simp only [total,Nat.add_zero,← Nat.add_assoc]; exact he⟩

theorem first_nine (p x y z : Int) :
    evalZ p [z+1,y+1,x+1,z,y,z,x,y,z] =
      (p+4)*(L 2 x + L 3 y + L 4 z) + 6 := by
  simp only [evalZ,L]
  grind

theorem grouped (p n : Nat) (h : Universal 2) : Rep p 9 ((p+4)*n+3) := by
  obtain ⟨x,y,z,hx,hy,hz,he⟩ := as_integers h n
  change L 2 x + L 3 y + L 4 z = 2*(n:Int) at he
  apply realize [z+1,y+1,x+1,z,y,z,x,y,z] rfl
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    omega
  · rw [first_nine,he]
    simp only [Int.natCast_add,Int.natCast_mul]
    grind

theorem many (m n : Nat) (hm : 15 ≤ m) (h : Universal 2) : Rep (m-1) m n := by
  by_cases h₁ : n ≤ m
  · exact ones _ _ _ h₁
  let p := m-1
  let d := p+4
  let s := m-9
  have hd : 0 < d := by unfold d p; omega
  by_cases h₂ : n < d+3
  · have h' := singleTwo p m 0 (n-(p+2)) (by omega) (by unfold d p at *; omega)
    rw [show p+0+2+(n-(p+2)) = n by unfold p; omega] at h'
    exact h'
  let q := (n-3)/d
  let r := (n-3) % d
  have hr : r < d := Nat.mod_lt _ hd
  have e : r+d*q = n-3 := Nat.mod_add_div _ _
  have hq : 0 < q := by
    by_cases hv : q = 0
    · rw [hv,Nat.mul_zero] at e
      omega
    · exact Nat.pos_of_ne_zero hv
  have fill (u v : Nat) (h₃ : Rep (p+9) s v) (h₄ : d*u+3+v = n) : Rep p m n := by
    have H := merge (grouped p u h) h₃
    change Rep p (9+s) (d*u+3+v) at H
    rw [h₄,show 9+s = m by unfold s; omega] at H
    exact H
  by_cases h₅ : r ≤ s
  · exact fill q r (ones _ _ _ h₅) (by omega)
  let j := min (s-1) (r-7)
  let k := r-7-j
  have hs : 6 ≤ s := by unfold s; omega
  have hj : j < s := by unfold j; omega
  have hk : k < s := by unfold k j s d p at *; omega
  have e' : d*(q-1)+d = d*q := by
    rw [← Nat.mul_succ,show (q-1).succ = q from Nat.sub_add_cancel hq]
  apply fill (q-1) _ (singleTwo (p+9) s j k hj hk)
  have h₆ : p+9+j+2+k = d+r := by unfold k j d; omega
  rw [h₆]
  omega

end SeriesPolygonal
