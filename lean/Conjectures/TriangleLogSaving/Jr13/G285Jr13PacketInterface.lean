import Conjectures.TriangleLogSaving.Jr13.G285Jr13Coefficients
import Conjectures.TriangleLogSaving.Jr13.G278Jr13Geometry
import Conjectures.TriangleLogSaving.Je09.Triangles

namespace JR13
open Finset
open Puncture (V normal)
open TLS09 (modulus Avoid X Y)

def bv (r : ℕ) (paired : Bool) : V :=
  if paired then coefficient r + coefficient (par r) else coefficient r

def Residues (a b c r : ℕ) (u v w : Bool) : Prop :=
  let n := normal (bv a u) (bv b v) (bv c w)
  ((r < 3 → Avoid a b c r) → (r = 3 → Avoid a b c 4) →
    ¬ modulus ∣ X n (coefficient r)) ∧
  (3 ≤ r → ¬ modulus ∣ Y n (coefficient r)) ∧
  (Avoid a b c r → ¬ modulus ∣ X n (coefficient r) + Y n (coefficient r))

class PacketCertificates : Prop where
  tested : ∀ a ∈ I, ∀ b ∈ I, ∀ c ∈ I,
    par a < par b → par b < par c →
    ¬ Disjoint (R a) (R b) → ¬ Disjoint (R b) (R c) → ¬ Disjoint (R a) (R c) →
    ∀ u v w : Bool, (u = true → 140 ≤ a) → (v = true → 140 ≤ b) →
      (w = true → 140 ≤ c) → ∀ r ∈ I, r ≠ 4 → Residues a b c r u v w

end JR13
