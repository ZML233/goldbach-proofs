import Conjectures.Cuts.Refuted4ee50473d7ed48ab96b3f48.BandsBase
import Mathlib.Data.Int.Interval

namespace Drift.Geom
open Finset

def shifts (W : ℕ) (j : ℕ) : Finset ℤ :=
  (Icc (-10:ℤ) 10).biUnion (fun s =>
    (Icc (-3:ℤ) 3).image (fun q => 2^j*s*W + q*W))

def near (r c y : ℤ) : Prop := -r ≤ y-c ∧ y-c ≤ r

def band (W : ℕ) (X : ℤ) (C : ℕ → ℤ) : ℕ → ℤ → Prop
  | 0, y => near (10*W) X y
  | j+1, y => ∃ s ∈ Icc (-10:ℤ) 10,
    near (3*W) (X + (C j + 2^j*s*W)) y ∨
    near (3*W) (X - (C j + 2^j*s*W)) y

def Place (W L : ℕ) (X : ℤ) (C : ℕ → ℤ) : Prop :=
  ∀ i < L, ∀ y : ℤ, band W X C i y →
    ∃ d ∈ shifts W (i-1), ∀ p : ℤ, C (i-1)+d < p → p ≤ C (i-1)+d+W →
      let hits := fun (k : ℕ) (c : ℤ) => ∀ u : ℤ, 2 ≤ u → u ≤ 20 → band W X C k (c-11+u)
      if i = 0 then hits 1 (y+p) ∧ hits 1 (y-p)
      else (hits (i+1) (y+p) ∧ hits 0 (y-p)) ∨ (hits (i+1) (y-p) ∧ hits 0 (y+p))

structure Scale (t : ℕ) (X : ℤ) (C : ℕ → ℤ) : Prop where
  large : 1000 ≤ t
  width : 100 ≤ 2^(t^2)
  depth : 2 ≤ 64*t^2
  cost : 2^20*(64*t^2+1) ≤ t^5
  zone : 10000 * (2:ℤ)^(t^2) ≤ (2:ℤ)^(256*t^2)
  bottom : 10 * (2:ℤ)^(256*t^2) ≤ X
  top : 2*X ≤ ((2:ℤ)^(256*t^2))^2
  floor : ∀ j ≤ 64*t^2, (2:ℤ)^(256*t^2) ≤ C j
  ceiling : ∀ j ≤ 64*t^2, 10*C j ≤ X
  step : ∀ j < 64*t^2, 2*C j ≤ C (j+1) ∧ C (j+1) ≤ 2*C j+1
  small : ∀ j ≤ 64*t^2, ∀ d ∈ shifts (2^(t^2)) j, 100*|d| ≤ (2:ℤ)^(256*t^2)
  windows : ∀ j ≤ 64*t^2, ∀ d ∈ shifts (2^(t^2)) j, GoodWindow t (C j + d).toNat

end Drift.Geom
