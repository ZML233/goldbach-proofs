import Conjectures.MolsTen.UuTargetCyclicOne.Support
import Conjectures.MolsTen.UuTargetCyclicOne.Join00
import Conjectures.MolsTen.UuTargetCyclicOne.Join01
import Conjectures.MolsTen.UuTargetCyclicOne.Join02
import Conjectures.MolsTen.UuTargetCyclicOne.Join03
import Conjectures.MolsTen.UuTargetCyclicOne.Join04
import Conjectures.MolsTen.UuTargetCyclicOne.Join05
import Conjectures.MolsTen.UuTargetCyclicOne.Join06
import Conjectures.MolsTen.UuTargetCyclicOne.Join07

/-
SPDX-License-Identifier: Apache-2.0
Adapted for Cyclic One from the goldbach-proofs modules
Conjectures.MolsTen.UuTargetKleinThree by makai891124-prog and
Conjectures.MolsTen.UuTargetKleinFour by u5n.
The first coordinate repeats its top colours. The other two coordinates
share the same four middle pairs after normalizing the axes.
-/

namespace CycOne.Batch

theorem full : Region 0 237 := (union (union (union band_0 band_1) (union band_2 band_3)) (union (union band_4 band_5) (union band_6 band_7)))

end CycOne.Batch

theorem Conjectures.MolsTen.UuTargetCyclicOne : (by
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
  let cyclic1 : Fin 16 → Point := ![(4,0),(0,4),(1,5),(2,3),(5,1),(2,2),(0,6),(1,7),(0,8),(6,0),(7,1),(3,2),(1,9),(3,3),(8,0),(9,1)]
  exact (¬ ∃ L : Levels, IsArray L ∧ ∀ x : Fin 16, ∀ a : Axis, L a (cyclic1 x) = cyclicVal x a)) := by
  exact CycOne.Batch.finish CycOne.Batch.full
