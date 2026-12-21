import Conjectures.Cuts.Refute0a4b01de0dd7c530b244b99b.QWalk00
import Conjectures.Cuts.Refute0a4b01de0dd7c530b244b99b.QWalk01
import Conjectures.Cuts.Refute0a4b01de0dd7c530b244b99b.QWalk02
import Conjectures.Cuts.Refute0a4b01de0dd7c530b244b99b.QWalk03
import Conjectures.Cuts.Refute0a4b01de0dd7c530b244b99b.QWalk04
import Conjectures.Cuts.Refute0a4b01de0dd7c530b244b99b.QWalk05
import Conjectures.Cuts.Refute0a4b01de0dd7c530b244b99b.QWalk06
import Conjectures.Cuts.Refute0a4b01de0dd7c530b244b99b.QWalk07
import Conjectures.Cuts.Refute0a4b01de0dd7c530b244b99b.QWalk08
import Conjectures.Cuts.Refute0a4b01de0dd7c530b244b99b.QWalk09
import Conjectures.Cuts.Refute0a4b01de0dd7c530b244b99b.QWalk10
import Conjectures.Cuts.Refute0a4b01de0dd7c530b244b99b.QWalk11
import Conjectures.Cuts.Refute0a4b01de0dd7c530b244b99b.QWalk12
import Conjectures.Cuts.Refute0a4b01de0dd7c530b244b99b.QWalk13
import Conjectures.Cuts.Refute0a4b01de0dd7c530b244b99b.QWalk14
import Conjectures.Cuts.Refute0a4b01de0dd7c530b244b99b.QWalk15
import Conjectures.Cuts.Refute0a4b01de0dd7c530b244b99b.QWalk16
import Conjectures.Cuts.Refute0a4b01de0dd7c530b244b99b.QWalk17
import Conjectures.Cuts.Refute0a4b01de0dd7c530b244b99b.QWalk18
import Conjectures.Cuts.Refute0a4b01de0dd7c530b244b99b.QWalk19

/-
SPDX-License-Identifier: Apache-2.0
The verified path starts at the least cell and goes beyond every admissible pair of orders.
-/
namespace Neighbours.Check

theorem path_all : Path ⟨0,0,0,0⟩ ⟨53,0,0,0⟩ :=
  (Path.join (Path.join (Path.join (Path.join region0 region1) (Path.join region2 (Path.join region3 region4))) (Path.join (Path.join region5 region6) (Path.join region7 (Path.join region8 region9)))) (Path.join (Path.join (Path.join region10 region11) (Path.join region12 (Path.join region13 region14))) (Path.join (Path.join region15 region16) (Path.join region17 (Path.join region18 region19)))))

end Neighbours.Check
