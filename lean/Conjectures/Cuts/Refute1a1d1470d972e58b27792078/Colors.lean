import Mathlib

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from dango1997, Goldbach Conjectures.Cuts.Refute95d5d7f9e06a48230a28a516
-- (commit d4664dbc5488150a6a9c23c28d1ebe03d209e3f7), based on the construction
-- of Jie Ma and Ziyuan Zhao. The color on a loop is kept for cloning.
namespace ScarLift
abbrev Cls := Fin 13

def redMask : Cls → ℕ :=
  ![4623,4599,3703,9,8166,8118,8150,4466,4850,3445,2676,5748,2547]

def freeMask : Cls → ℕ :=
  ![0,0,0,32,0,72,32,512,0,128,4096,0,1024]

def colors (a b : Cls) : List Bool :=
  if (redMask a).testBit b.val then [true]
  else if (freeMask a).testBit b.val then [false, true]
  else [false]

def added (a b c : Cls) : Bool :=
  (a == 0) && (b == 1) && (c == 2)

def edge3 (a b c : Cls) (ab ac bc : Bool) : Bool :=
  ((ab != ac) || (ac != bc)) || added a b c


end ScarLift
