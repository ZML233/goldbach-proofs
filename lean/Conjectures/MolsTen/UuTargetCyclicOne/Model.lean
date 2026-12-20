import Conjectures.MolsTen.UuTargetKleinFour.Strong

/-
SPDX-License-Identifier: Apache-2.0
Adapted for Cyclic One from the goldbach-proofs modules
Conjectures.MolsTen.UuTargetKleinThree by makai891124-prog and
Conjectures.MolsTen.UuTargetKleinFour by u5n.
The first coordinate repeats its top colours. The other two coordinates
share the same four middle pairs after normalizing the axes.
-/

namespace CycOne
open KTen

def cap (a : Ax) (h : Mark) : Mark :=
  if a = 0 then ![0,0,1,1] h else h

def shade0 (a : Ax) (h : Mark) (d : Fin 2) : Mark :=
  if a = 0 then (if d = 0 then 2 else 3)
  else if d = 0 then ![0,0,1,1] h else ![2,3,3,2] h

-- There is one anchor in the repeated palette on each top line.
-- Only the exchange of the two other axes affects its orientation.
def pin (b : Bool) (h : Mark) (a : Ax) : Mark :=
  if a = 0 then ![1,1,0,0] h
  else if decide (a = 1) == b then ![2,3,0,1] h else ![3,2,1,0] h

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
  ∃ b : Bool, ∀ (h : Mark),
    ∃ (u : Ax) (p q : Ax × Fin 2) (r : Un → Triple),
      (∀ z, Core t c m (r z)) ∧
      (∀ a : Ax, ∀ l : Lab, l = small (pin b h a) ∨ l = topArm0 t (h+2) u a ∨
        l = midArm0 m (partner h) p a ∨ l = midArm0 m (partner h+2) q a ∨
        ∃ z, l = r z a)

def Works0 (f : FMap) : Prop :=
  ∃ t c m, Paint0 f t c ∧ Middle0 f t c m ∧ Low0 t c m

def cyclicVal : Fin 16 → Ax → Lab := fun x =>
    ![⟨x.val / 4, by omega⟩, ⟨x.val % 4, by omega⟩,
      ⟨((x.val / 4) + (x.val % 4)) % 4, Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)⟩]

def cyclic1 : Fin 16 → Lab × Lab :=
  ![(4,0),(0,4),(1,5),(2,3),(5,1),(2,2),(0,6),(1,7),(0,8),(6,0),(7,1),(3,2),(1,9),(3,3),(8,0),(9,1)]

def Fixed0 (L : Ax → Lab × Lab → Lab) : Prop :=
  ∀ x : Fin 16, ∀ a : Ax, L a (cyclic1 x) = cyclicVal x a

end CycOne
