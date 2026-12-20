import Conjectures.MolsTen.UuTargetCyclicZero.Support
import Conjectures.MolsTen.UuTargetCyclicZero.Join00
import Conjectures.MolsTen.UuTargetCyclicZero.Join01
import Conjectures.MolsTen.UuTargetCyclicZero.Join02
import Conjectures.MolsTen.UuTargetCyclicZero.Join03
import Conjectures.MolsTen.UuTargetCyclicZero.Join04
import Conjectures.MolsTen.UuTargetCyclicZero.Join05
import Conjectures.MolsTen.UuTargetCyclicZero.Join06
import Conjectures.MolsTen.UuTargetCyclicZero.Join07

/-
SPDX-License-Identifier: Apache-2.0
Adapted for Cyclic Zero from the goldbach-proofs modules
Conjectures.MolsTen.UuTargetCyclicOne, UuTargetKleinThree, and UuTargetKleinFour.
After swapping columns 2 and 3, axis 0 repeats top colours on rows and columns
respectively while axes 1 and 2 match the canonical KTen palette and shade pairs.
All four spin rotations and axis 1/2 swaps preserve the 3-anchor model, reducing
the search space to 131 bands and 8,723 pairs verified completely in kernel.
-/

namespace CycZero.Batch

theorem full : Region 0 131 := (union (union (union band_0 band_1) (union band_2 band_3)) (union (union band_4 band_5) (union band_6 band_7)))

end CycZero.Batch

theorem Conjectures.MolsTen.UuTargetCyclicZero : (by
  classical
  let Label : Type := Fin 10
  let Axis : Type := Fin 3
  let Point : Type := Label × Label
  let Levels : Type := Axis → Point → Label
  let IsArray : Levels → Prop := fun L =>
    (∀ a : Axis, Function.Bijective (fun p : Point => (p.1, L a p))) ∧
    (∀ a : Axis, Function.Bijective (fun p : Point => (p.2, L a p))) ∧
    (∀ a e : Axis, a ≠ e → Function.Bijective (fun p : Point => (L a p, L e p)))
  let cyclicVal : Fin 16 → Axis → Label := fun x =>
    ![⟨x.val / 4, by omega⟩, ⟨x.val % 4, by omega⟩,
      ⟨((x.val / 4) + (x.val % 4)) % 4, Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)⟩]
  let cyclic0 : Fin 16 → Point := ![(4,1),(0,4),(5,0),(1,5),(1,6),(2,3),(0,7),(3,2),(0,8),(6,1),(1,9),(7,0),(2,2),(8,0),(3,3),(9,1)]
  exact (¬ ∃ L : Levels, IsArray L ∧ ∀ x : Fin 16, ∀ a : Axis, L a (cyclic0 x) = cyclicVal x a)) := by
  exact CycZero.Batch.finish CycZero.Batch.full
