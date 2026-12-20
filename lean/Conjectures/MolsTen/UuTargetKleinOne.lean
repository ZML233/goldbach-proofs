import Conjectures.MolsTen.UuTargetKleinOne.Support
import Conjectures.MolsTen.UuTargetKleinOne.Join00
import Conjectures.MolsTen.UuTargetKleinOne.Join01
import Conjectures.MolsTen.UuTargetKleinOne.Join02
import Conjectures.MolsTen.UuTargetKleinOne.Join03
import Conjectures.MolsTen.UuTargetKleinOne.Join04
import Conjectures.MolsTen.UuTargetKleinOne.Join05
import Conjectures.MolsTen.UuTargetKleinOne.Join06
import Conjectures.MolsTen.UuTargetKleinOne.Join07

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Conjectures.MolsTen.UuTargetKleinThree by makai891124-prog
and Conjectures.MolsTen.UuTargetKleinFour by u5n in goldbach-proofs.
Here the middle colours advance around a four-cycle. The first axis
has repeated top colours, leaving two matchings to order.
-/

namespace KOne.Batch

theorem full : Region 0 131 := (union (union (union band_0 band_1) (union band_2 band_3)) (union (union band_4 band_5) (union band_6 band_7)))

end KOne.Batch

theorem Conjectures.MolsTen.UuTargetKleinOne : (by
  classical
  let Label : Type := Fin 10
  let Axis : Type := Fin 3
  let Point : Type := Label × Label
  let Levels : Type := Axis → Point → Label
  let IsArray : Levels → Prop := fun L =>
    (∀ a : Axis, Function.Bijective (fun p : Point => (p.1, L a p))) ∧
    (∀ a : Axis, Function.Bijective (fun p : Point => (p.2, L a p))) ∧
    (∀ a e : Axis, a ≠ e → Function.Bijective (fun p : Point => (L a p, L e p)))
  let kleinVal : Fin 16 → Axis → Label := fun x =>
    ![⟨x.val / 4, by omega⟩, ⟨x.val % 4, by omega⟩,
      ⟨((x.val / 4) ^^^ (x.val % 4)) % 4, Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)⟩]
  let klein1 : Fin 16 → Point := ![(4,0),(5,1),(1,4),(0,5),(1,6),(0,7),(6,1),(7,0),(0,8),(1,9),(3,2),(2,3),(2,2),(3,3),(8,0),(9,1)]
  exact (¬ ∃ L : Levels, IsArray L ∧ ∀ x : Fin 16, ∀ a : Axis, L a (klein1 x) = kleinVal x a)) := by
  exact KOne.Batch.finish KOne.Batch.full
