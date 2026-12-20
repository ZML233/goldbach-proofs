import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.TailMeasure

/- SPDX-License-Identifier: Apache-2.0
Shared definitions for the ordered volume and the shifted sieve. The
stopping test and interval bounds are the very same predicates in both
parts. Adapted from the Goldbach-Proofs contributors, revision aad9fe7,
PortWangRefinedExcludedSemiprimeUpper and PortWangSieveSbbSameBandPairLowerPremise.
-/
open Finset
open scoped Classical
noncomputable section
namespace BB.SW613.Pack

structure Limits (ν q w d : ℝ) : Prop where
  small : q ≤ ν - 0.00002
  span : w + d ≤ 0.61307 - ν
  near : 2*w + d ≤ 0.99984 - 2*ν
  dual : d + (ν - q)/2 ≤ 0.24977

end BB.SW613.Pack
namespace EXBrick.SW613.SwitchPair

def Simple (D U G u d : ℝ) : Prop :=
  3*d ≤ 2*U-G+D ∨ u ≤ 2*(U-d)

def Reserve (U G u v d : ℝ) : Prop :=
  G-v ≤ 2*(U-d) ∧
    (u+v ≤ 6*(U-d) ∨ v ≤ 2*(U-d) ∨ (u ≤ 4*(U-d) ∧ v ≤ 4*(U-d)))

def State (D U G u v d : ℝ) : Prop :=
  0 ≤ u ∧ 0 ≤ v ∧ D ≤ d+v ∧ (Simple D U G u d ∨ Reserve U G u v d)

end EXBrick.SW613.SwitchPair
namespace EXBrick.SW613.High

def fee (t Δ : ℝ) : ℝ :=
  min (1.126/t) (if Δ ≤ 0.99*t then (4.01*(Δ/(t+Δ))+0.009)/(2*t)
    else (4.01*(Δ/t)+0.009)/(2*t))

end EXBrick.SW613.High
namespace EXBrick.SW613.Star
open High

def State (ν q w d : ℝ) : Prop :=
  SwitchPair.State 0.2262 0.24976 0.118 (ν-0.00002-q) (0.61302-ν-w-d) d

/- SPDX-License-Identifier: Apache-2.0
When there is another terminal decomposition with the same left mass,
carry it along until the first decomposition has a small enough deficit.
Both decompositions receive the same labels on the left.
-/
def Promise (ν q w d : ℝ) : Prop :=
  let u := ν-0.00002-q
  let v := 0.61302-ν-w-d
  0 ≤ u ∧ 0 ≤ v ∧ 0.2262 ≤ d+v ∧ d ≤ 0.24976 ∧
    SwitchPair.Reserve 0.24976 v u v d

def Paid (ν : ℝ) (s : Multiset ℝ) (q : ℝ) : Prop :=
  ∃ l w d : Multiset ℝ, s = l+w+d ∧ l.sum = q ∧
    BB.SW613.Pack.Limits ν l.sum w.sum d.sum

def Flex (ν : ℝ) (s : Multiset ℝ) (q w d : ℝ) : Prop :=
  State ν q w d ∨ (Promise ν q w d ∧ Paid ν s q)

def Placed (ν : ℝ) (s : Multiset ℝ) : Prop :=
  ∃ l w d : Multiset ℝ, s = l+w+d ∧ Flex ν s l.sum w.sum d.sum

def Fits (ν : ℝ) (s : Multiset ℝ) (t : ℝ) : Prop :=
  ∀ y, 0 ≤ y → y ≤ t → Placed ν (y ::ₘ s)

def firstCap (ν : ℝ) := max (ν - 0.00002) (0.38682 - ν)

def gap (x : ℕ → ℝ) (s : Finset ℕ) (p : ℕ) :=
  0.613 - (∑ q ∈ s, x q) - 2*x p

structure Bad (ν : ℝ) (P : Finset ℕ) (x w : ℕ → ℝ) (f : Finset ℕ → ℝ)
    (s : Finset ℕ) : Prop where
  sub : s ⊆ P
  ne : s.Nonempty
  odd : Odd s.card
  ordered : ∀ p ∈ s, ∀ q ∈ s, p ≤ q → x p ≤ x q
  cubes : ∀ p ∈ s, Odd (s.filter (p ≤ ·)).card → 0 ≤ gap x (s.filter (p ≤ ·)) p
  gap_nonneg : 0 ≤ gap x s (s.min' ne)
  narrow : gap x s (s.min' ne) < 1.5*x (s.min' ne) - 0.02356
  single : s.card = 1 → min 0.200997 (firstCap ν) ≤ x (s.min' ne)
  cap : 1 < s.card → ∀ q ∈ s, x q ≤ min 0.201 (firstCap ν)
  blocked : 1 < s.card → ¬ Fits ν (s.val.map x) (x (s.min' ne))
  cost : f s ≤ (∏ q ∈ s, w q) * fee (x (s.min' ne)) (gap x s (s.min' ne))

def Certificate : Prop :=
  ∀ ν : ℝ, 0.0699 ≤ ν → ν ≤ 0.33334 →
    ∀ {P : Finset ℕ} {Fs : Finset (Finset ℕ)} {x w : ℕ → ℝ} {f : Finset ℕ → ℝ},
    Wang2.Tail.Measure P x w 0.204318 → (∀ s ∈ Fs, Bad ν P x w f s) →
    (∑ s ∈ Fs, f s) ≤ 0.0747

end EXBrick.SW613.Star
end
