import Conjectures.MolsTen.UuTargetKleinFour.Strong

/-
SPDX-License-Identifier: Apache-2.0
Adapted for Cyclic Zero from the goldbach-proofs modules
Conjectures.MolsTen.UuTargetCyclicOne, UuTargetKleinThree, and UuTargetKleinFour.
After swapping columns 2 and 3, axis 0 repeats top colours on rows and columns
respectively, while axes 1 and 2 match the canonical KTen palette and shade pairs.
-/

namespace CycZero
open KTen

def cap (a : Ax) (h : Mark) : Mark :=
  if a = 0 then ![0,1,0,1] h else h

def shade0 (a : Ax) (h : Mark) (d : Fin 2) : Mark :=
  if a = 0 then (if d = 0 then 2 else 3)
  else shade h d

-- All three anchors on each top line across the 4-state closed orbit.
def pin3 (s : Fin 4) (z : Fin 3) (h : Mark) (a : Ax) : Mark :=
  if s = 0 then
    if z = 2 then (if a = 0 then ![1,0,1,0] h else if a = 1 then ![1,0,3,2] h else ![3,2,1,0] h)
    else if z = 0 then (if a = 0 then 2 else if a = 1 then ![2,3,0,1] h else ![1,0,3,2] h)
    else (if a = 0 then 3 else if a = 1 then ![3,2,1,0] h else ![2,3,0,1] h)
  else if s = 1 then
    if z = 2 then (if a = 0 then ![1,0,1,0] h else if a = 1 then ![1,0,3,2] h else ![3,2,1,0] h)
    else if z = 0 then (if a = 0 then 2 else if a = 1 then ![3,2,1,0] h else ![2,3,0,1] h)
    else (if a = 0 then 3 else if a = 1 then ![2,3,0,1] h else ![1,0,3,2] h)
  else if s = 2 then
    if z = 2 then (if a = 0 then ![1,0,1,0] h else if a = 1 then ![3,2,1,0] h else ![1,0,3,2] h)
    else if z = 0 then (if a = 0 then 2 else if a = 1 then ![1,0,3,2] h else ![2,3,0,1] h)
    else (if a = 0 then 3 else if a = 1 then ![2,3,0,1] h else ![3,2,1,0] h)
  else
    if z = 2 then (if a = 0 then ![1,0,1,0] h else if a = 1 then ![3,2,1,0] h else ![1,0,3,2] h)
    else if z = 0 then (if a = 0 then 2 else if a = 1 then ![2,3,0,1] h else ![3,2,1,0] h)
    else (if a = 0 then 3 else if a = 1 then ![1,0,3,2] h else ![2,3,0,1] h)

structure Paint0 (f : FMap) (t : TMap) (c : ColMap) : Prop where
  bound : ∀ a e, c a e ≤ 4
  missing : ∀ a e, c a e = 4 ↔ ∃ p, e = (f (a+1) p, f (a+2) p)
  proper : ∀ a e g, c a e < 4 → c a e = c a g → e.1 = g.1 ∨ e.2 = g.2 → e = g
  tint : ∀ a h, c a (t a h) = (cap a h).val
  left : ∀ a h, Fresh f (a+1) h false (t a h).1
  right : ∀ a h, Fresh f (a+2) h false (t a h).2
  apart : ∀ a h, (t a h).2 ≠ (t (a+1) h).1
  inject : ∀ a, Function.Injective (t a)

def topArm0 (t : TMap) (h : Mark) (q : Ax) : Triple := arm q (cap q h) (t q h)

structure Middle0 (f : FMap) (t : TMap) (c : ColMap) (m : MMap) : Prop where
  tint : ∀ a h d, c a (m a h d) = (shade0 a h d).val
  left : ∀ a h d, Fresh f (a+1) h true (m a h d).1
  right : ∀ a h d, Fresh f (a+2) h true (m a h d).2
  leftNe : ∀ a h, (m a h 0).1 ≠ (m a h 1).1
  rightNe : ∀ a h, (m a h 0).2 ≠ (m a h 1).2
  apart : ∀ a h d j, (m a h d).2 ≠ (m (a+1) h j).1
  inject : ∀ a, Function.Injective (fun hd : Mark × Fin 2 => m a hd.1 hd.2)
  disj : ∀ a h d k, m a h d ≠ t a k

def midArm0 (m : MMap) (h : Mark) (q : Ax × Fin 2) : Triple :=
  arm q.1 (shade0 q.1 h q.2) (m q.1 h q.2)

def Low0 (t : TMap) (c : ColMap) (m : MMap) : Prop :=
  ∃ s : Fin 4, ∀ (z : Fin 3) (h : Mark),
    ∃ (u : Ax) (p q : Ax × Fin 2) (r : Un → Triple),
      (∀ x, Core t c m (r x)) ∧
      (∀ a : Ax, ∀ l : Lab, l = small (pin3 s z h a) ∨ l = topArm0 t (h+2) u a ∨
        l = midArm0 m (partner h) p a ∨ l = midArm0 m (partner h+2) q a ∨
        ∃ x, l = r x a)

def Works0 (f : FMap) : Prop :=
  ∃ t c m, Paint0 f t c ∧ Middle0 f t c m ∧ Low0 t c m

def cyclicVal : Fin 16 → Ax → Lab := fun x =>
    ![⟨x.val / 4, by omega⟩, ⟨x.val % 4, by omega⟩,
      ⟨((x.val / 4) + (x.val % 4)) % 4, Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)⟩]

def cyclic0 : Fin 16 → Lab × Lab :=
  ![(4,1),(0,4),(5,0),(1,5),(1,6),(2,3),(0,7),(3,2),(0,8),(6,1),(1,9),(7,0),(2,2),(8,0),(3,3),(9,1)]

def Fixed0 (L : Ax → Lab × Lab → Lab) : Prop :=
  ∀ x : Fin 16, ∀ a : Ax, L a (cyclic0 x) = cyclicVal x a

end CycZero
