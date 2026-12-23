import Conjectures.TriangleLogSaving.Fb13.Anchor
import Conjectures.TriangleLogSaving.Fb13.Crossing
import Conjectures.TriangleLogSaving.Fb13.FixedGold
import Conjectures.TriangleLogSaving.Fb13.Lower
import Conjectures.TriangleLogSaving.Fb13.Uniform
import Conjectures.TriangleLogSaving.Fb13.Adaptive
import Conjectures.TriangleLogSaving.Fb13.Harmonic
import Conjectures.TriangleLogSaving.Fb13.LogMean
import Conjectures.TriangleLogSaving.Fb13.Major
import Conjectures.TriangleLogSaving.Fb13.Plain
import Conjectures.TriangleLogSaving.Fb13.Minor
import Conjectures.TriangleLogSaving.Fb13.PairMain
import Conjectures.TriangleLogSaving.Fb13.PrimeFourier
import Conjectures.TriangleLogSaving.Fb13.PrimeMajor
import Conjectures.TriangleLogSaving.Fb13.Quantile
import Conjectures.TriangleLogSaving.Fb13.Ratio
import Conjectures.TriangleLogSaving.Fb13.Smooth
import Conjectures.TriangleLogSaving.Fb13.Weight

/-!
We parameterize the small end x of a prime decomposition by its least
factor. On a dyadic interval we control the discrepancy for every
factor cutoff by a uniform bilinear estimate followed by Abel
summation. The elementary integral average of log (x/n) is minus one.

For prime pairs, a truncated Ramanujan sum gives the same density on
all subintervals. Finite Euler products and an absolute second moment
control the lower tail of the density. Comparing the two weighted
counts to first order in the reciprocal logarithm gives a strict sign
change around the shift FB.shift.

The analytic estimates use the verified Siegel-Walfisz, Vaughan and
bilinear bounds through the PF17 modules. We adapt the two arcs and
the finite Fourier argument from our proof of PF17.
-/

theorem Conjectures.TriangleLogSaving.Fb13 : (open scoped Classical in
let win := fun n : ℕ => (Finset.range n).filter fun q => n < 2*q ∧ 4*q ≤ 3*n
let rough := fun n x : ℕ =>
 ∀ p ∈ Finset.Icc 2 n, Nat.Prime p → p^3 ≤ n → ¬ p ∣ x
let R := fun n => (win n).filter fun q => Nat.Prime q ∧ rough n (n-q)
let D := fun n => (R n).filter fun q => ¬ Nat.Prime (n-q)
let center := 1/(1+2*Real.exp (-((1+Real.log 2)/4)))
let near := fun (β ε : ℝ) (n : ℕ) =>
 (R n).Nonempty ∧ ∃ p ∈ Finset.Icc 2 n, Nat.Prime p ∧
  4*((D n).filter fun q => (n-q).minFac < p).card < (R n).card ∧
  (R n).card ≤ 4*((D n).filter fun q => (n-q).minFac ≤ p).card ∧
  |Real.log n * (Real.log p / Real.log n - center) - β| ≤ ε
∃ β : ℝ, ∀ ε η : ℝ, 0 < ε → 0 < η →
∃ X₀ : ℕ, 1025 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
let E := (Finset.Ico X (2*X)).filter Even
((E.filter fun n => ¬ near β ε n).card:ℝ) < η*E.card) := by
  have smooth : FB.SmoothRough := FB.gen_smooth FB.gen_major FB.gen_minor
  have plain : FB.PrimePlain := by
    apply FB.unweight
    apply FB.uniform_of_fixed FB.sig _ FB.main_floor
    exact FB.gold_fixed (FB.prime_fourier FB.geometric FB.gap (FB.prime_major FB.ram_mean)
      FB.phi_bound) FB.ram_energy (FB.pair_main FB.gap FB.geometric FB.cap_small FB.cap_mono)
  have many := FB.prime_many plain
  have obs : ∀ c, FB.Admissible c → FB.Ratio c :=
    fun c hc => FB.ratio_of_inmean many c (FB.adapt (FB.fixed_res smooth) hc)
  have weights := FB.weight_limit FB.prime_harmonic FB.small_adm FB.level_adm
    FB.small_level FB.center_lo FB.center_hi
  exact FB.final_of_cross
    (FB.crossing FB.center_lo FB.center_hi weights many (FB.log_mean plain)
      (obs _ FB.small_adm) (fun b => obs _ (FB.level_adm b)))
    FB.small_adm FB.level_adm
