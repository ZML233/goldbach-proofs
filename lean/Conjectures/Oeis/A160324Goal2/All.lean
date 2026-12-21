import Conjectures.Oeis.A160324Goal2.Image4
import Conjectures.Oeis.A160324Goal2.Image5
import Conjectures.Oeis.A160324Goal2.Image6
import Conjectures.Oeis.A160324Goal2.Image7
import Conjectures.Oeis.A160324Goal2.Bridge
import Conjectures.Oeis.A160324Goal2.Initial

-- SPDX-License-Identifier: Apache-2.0

namespace SeriesPolygonal

theorem transfer_three
    (h : ∀ n : Nat, (∃ a b c : Nat, a^2 + b^2 + c^2 = n) ↔
      ¬(∃ u v : Nat, n = 4^u * (8*v+7))) : Three := by
  intro n hn h₄ h₈
  have good : ¬ ∃ u v : Nat, n.toNat = 4^u * (8*v+7) := by
    intro he
    obtain ⟨u,v,hv⟩ := he
    cases u with
    | zero =>
      rw [Nat.pow_zero,Nat.one_mul] at hv
      omega
    | succ u =>
      rw [Nat.pow_succ,Nat.mul_comm _ 4,Nat.mul_assoc] at hv
      omega
  obtain ⟨a,b,c,he⟩ := (h n.toNat).mpr good
  refine ⟨⟨a,b,c⟩,?_⟩
  rw [Nat.pow_two,Nat.pow_two,Nat.pow_two] at he
  have hi := congrArg (fun x : Nat => (x:Int)) he
  simp only [Int.natCast_add,Int.natCast_mul,Int.toNat_of_nonneg hn] at hi
  exact hi

theorem triangle_pack (i j k a b n : Nat)
    (hi : 2*a = i*(i+1)) (hk : 2*b+k = 3*k^2)
    (h : a+j^2+b = n) : P 1 i + P 2 j + P 3 k = n := by
  have h₁ := twice 1 i
  have h₃ := twice 3 k
  rw [Nat.mul_succ] at hi
  rw [Nat.pow_two] at hk
  rw [squareP]
  omega

theorem core (h₁ : Universal 1) (h₂ : Universal 2) (h₃ : Three)
    (m n : Nat) (hm : 2 < m) : Rep (m-1) m n := by
  by_cases h : 15 ≤ m
  · exact many m n h h₂
  have cases' : m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨
      m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 ∨ m = 13 ∨ m = 14 := by omega
  rcases cases' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact triple n h₂
  · cases Nat.lt_or_ge n 6000000 with
    | inl he => exact Window.small4 _ he
    | inr he => exact large4 _ he h₃
  · cases Nat.lt_or_ge n 6000000 with
    | inl he => exact Window.small5 _ he
    | inr he => exact large5 _ he h₃
  · cases Nat.lt_or_ge n 6000000 with
    | inl he => exact Window.small6 _ he
    | inr he => exact large6 _ he h₃
  · cases Nat.lt_or_ge n 6000000 with
    | inl he => exact Window.small7 _ he
    | inr he =>
      have hh := first (p:=6) 0 (large7 n he h₃)
      rw [zeroP,Nat.zero_add] at hh
      exact hh
  · cases Nat.lt_or_ge n 6000000 with
    | inl he => exact Window.small8 _ he
    | inr he => exact merge (large7 n he h₃) (ones 13 2 0 (by decide))
  · cases Nat.lt_or_ge n 1000 with
    | inl he => exact Window.small9 _ he
    | inr he => exact bridge9 _ he h₁
  · cases Nat.lt_or_ge n 1000 with
    | inl he => exact Window.small10 _ he
    | inr he => exact bridge10 _ he h₁
  · cases Nat.lt_or_ge n 1000 with
    | inl he => exact Window.small11 _ he
    | inr he => exact bridge11 _ he h₂
  · cases Nat.lt_or_ge n 1000 with
    | inl he => exact Window.small12 _ he
    | inr he => exact bridge12 _ he h₂
  · cases Nat.lt_or_ge n 1000 with
    | inl he => exact Window.small13 _ he
    | inr he => exact bridge13 _ he h₂
  · cases Nat.lt_or_ge n 1000 with
    | inl he => exact Window.small14 _ he
    | inr he => exact bridge14 _ he h₂

variable (S : ∀ m : Nat, (Fin m → Nat) → Nat)

theorem as_fin (h₀ : ∀ f, S 0 f = 0)
    (h₁ : ∀ m (f : Fin (m+1) → Nat), S (m+1) f = f 0 + S m (fun i => f i.succ))
    (p : Nat) (xs : List Nat) :
    ∃ x : Fin xs.length → Nat, total p xs = S xs.length (fun i => P (p+i.val) (x i)) := by
  induction xs generalizing p with
  | nil => exact ⟨fun _ => 0, (h₀ _).symm⟩
  | cons a xs ih =>
    obtain ⟨y,hy⟩ := ih (p+1)
    change ∃ x : Fin (xs.length+1) → Nat,
      total p (a::xs) = S (xs.length+1) (fun i => P (p+i.val) (x i))
    refine ⟨Fin.cases a y,?_⟩
    rw [total,h₁,hy]
    change P p a + S xs.length (fun i => P (p+1+i.val) (y i)) =
      P p a + S xs.length (fun i => P (p+(i.val+1)) (y i))
    have he : (fun i : Fin xs.length => P (p+1+i.val) (y i)) =
        (fun i : Fin xs.length => P (p+(i.val+1)) (y i)) := by
      funext i
      rw [show p+1+i.val = p+(i.val+1) by omega]
    rw [he]

theorem finish (h₀ : ∀ f, S 0 f = 0)
    (h₁ : ∀ m (f : Fin (m+1) → Nat), S (m+1) f = f 0 + S m (fun i => f i.succ))
    (u : Universal 1) (v : Universal 2) (h : Three) :
    ∀ m : Nat, m > 2 → ∀ n : Nat, ∃ x : Fin m → Nat,
      n = S m (fun i => P (m+i.val+1-2) (x i)) := by
  intro m hm n
  obtain ⟨xs,hx,he⟩ := core u v h m n hm
  subst m
  obtain ⟨x,hf⟩ := as_fin S h₀ h₁ (xs.length-1) xs
  refine ⟨x,?_⟩
  rw [← he,hf]
  apply congrArg (S xs.length)
  funext i
  rw [show xs.length-1+i.val = xs.length+i.val+1-2 by omega]

end SeriesPolygonal
