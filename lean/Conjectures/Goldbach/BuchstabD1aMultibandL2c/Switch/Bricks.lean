import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Switch.Expansion
import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxHighReady
import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxStarPack
import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxStarSum

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, revision aad9fe7,
PortWangRefinedExcludedSemiprimeUpper.
Source modules: BrickAuxBrick, BrickAuxTileBill, BrickAuxSortPackDefs, BrickAuxHigh.
The test admits only atoms below 0.200999, so the final supported
weight can use the original frame for exponents at most 0.201.
-/

section
/- BrickAuxBrick -/
section

open Finset Filter Goldbach.Dyadic2k.HighModulus
open Wang2.Pack (Weight assess)
open scoped Classical
noncomputable section
namespace EXBrick

variable {r : ℕ}

namespace Brick

structure Valid70 (b : Brick r) (H : ℕ) : Prop where
  ge : ∀ j, (H:ℝ)^(0.0699:ℝ) ≤ b.lo j
  ord : ∀ j, b.lo j ≤ b.hi j
  twice : ∀ j, b.hi j ≤ 2*b.lo j
  le : ∀ j, b.hi j ≤ H
  size : val b.hi ≤ 2*H

end Brick
end EXBrick
end

end
end

section
/- BrickAuxTileBill -/
section

open Finset WangSieve
open scoped Classical
noncomputable section
namespace EXBrick.SW613.Tile
variable {r : ℕ}

def PerBrick (k L r : ℕ) : Prop :=
  ∀ b : Brick r, b.Valid70 (2^k) →
    ((b.candidates L).card:ℝ) ≤ (6.601 + (if b.Central (2^k) L then 0 else 2.399)) *
      brPrice L * ((b.points L).card:ℝ) + Wang2.Pack.save (2^k) 30

end EXBrick.SW613.Tile
end

end
end

section
/- BrickAuxSortPackDefs -/
section

/-! The dyadic subdivision and three-way packing convention are adapted
from the Goldbach-Proofs contributors, Apache-2.0,
PortWangSieveSbbSameBandPairLowerPremise/MarkDefs.lean and PackDefs.lean.
The test and the packing condition are both local to one frequency. -/

open Finset WangSieve
open scoped Classical
noncomputable section
namespace EXBrick.Sort

def CanPack613 (test : Multiset ℝ → Prop) (θ ν : ℝ) : Prop :=
  ∀ {r : ℕ} (v : Fin r → ℝ), Wang2.Sort.Profile v θ true →
    (∀ i : Fin r, Odd (i.val+1) → test ((Iic i).val.map v)) →
    0.495 ≤ WangS1.Split.mass v (List.finRange r) →
    ∃ l b d : List (Fin r), (List.finRange r).Perm (l ++ b ++ d) ∧
      BB.SW613.Pack.Limits ν (WangS1.Split.mass v l) (WangS1.Split.mass v b) (WangS1.Split.mass v d)

end EXBrick.Sort
end

end
end

section
/- BrickAuxHigh -/
section

/-! Cost and distribution requirements for the central part of the sieve. -/
open Finset Filter WangSieve Dyadic2k.RI
open Wang2.Pack (Weight)
open scoped Classical
noncomputable section
namespace EXBrick.SW613

def centralReady : Prop :=
  ∃ J : ℕ, ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, BB.Blocks.Site k L →
    ∀ ν : ℝ, 0.0699 ≤ ν → ν ≤ 0.33334 →
    ∃ h l : Weight, Cert k L (h+l) 6.6008 ∧
      Wang2.Pack.Unit L h ∧ BB.SW613.Pack.Expansion k J ν h ((1+(k:ℝ))^J) ∧
      Wang2.Pack.Unit L l ∧ Wang2.Pack.Small 1 l ∧ Wang2.Pack.Capped (2^k) 0.49501 l

def brickReady : Prop :=
  ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, BB.Blocks.Site k L →
    ∀ r : ℕ, 3 ≤ r → r ≤ 11 → Tile.PerBrick k L r

namespace High
def θ : ℝ := 0.61295
def z : ℝ := 0.204316
def zInner : ℝ := 0.201
def inner (η : ℝ) (L : ℕ) := WangSieve.band η zInner L
def level (L : ℕ) := ⌊(L:ℝ)^θ⌋₊
def ps (η : ℝ) (L : ℕ) := WangSieve.band η z L
def stops (k L : ℕ) (η : ℝ) (test : Multiset ℝ → Prop) :=
  (ps η L).powerset.filter (Cut.First (Sort.allow k test) (level L))
def FeeOK (k L : ℕ) (η : ℝ) (test : Multiset ℝ → Prop) : Prop :=
  (∑ F ∈ stops k L η test, Cut.lost (ps η L) (level L) F) * densityLimit z ≤
    rosserDensityProduct (ps η L) * 0.0747
def Gate (test : Multiset ℝ → Prop) : Prop := ∀ t : ℝ, test {t} → t < 0.200999
def Feasible : Prop :=
  ∀ η : ℝ, 0 < η → η < 1/10^10 → ∀ᶠ k : ℕ in atTop,
    ∀ L : ℕ, BB.Blocks.Site k L → ∀ ν : ℝ, 0.0699 ≤ ν → ν ≤ 0.33334 →
    ∃ test : Multiset ℝ → Prop, Sort.CanPack613 test 0.613 ν ∧ Gate test ∧ FeeOK k L η test

end High
end EXBrick.SW613
end

end
end
