import Conjectures.Erdos.Oai14OrderWitness.Methods
/-
SPDX-License-Identifier: Apache-2.0

Joining disjoint intervals of the finite check.
-/

namespace OrderTriple.Witness
open Packed

inductive Scan (m : Nat) (js : List Job) : Nat → Nat → Prop where
  | part {a b : Nat} : intervalOK m js a b = true → Scan m js a b
  | join {a b c : Nat} : Scan m js a b → Scan m js b c → Scan m js a c

end OrderTriple.Witness
