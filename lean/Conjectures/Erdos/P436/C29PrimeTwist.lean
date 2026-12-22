import Mathlib
import Conjectures.Erdos.P436.C12Bipartition
import Conjectures.Erdos.P436.C13Divisors
import Conjectures.Erdos.P436.C18AdaptiveStep
import Conjectures.Erdos.P436.C22Entropy

-- SPDX-License-Identifier: Apache-2.0
/- Erdős 436 (ii). Regrouped for v4.36.0, with changes to instances, proofs and names.
Adapted from Brice Pouly, affine correlations, hexagon:2612.02133v2.
https://github.com/Vulkin-prog/affine-elliott-lean/tree/0ab1014590b54c25ad1ccee5bb29ad43281ac785
The Chowla components derive from Vlado Vojdanovski and Codex,
https://github.com/Vlado-V/ordinary-chowla/tree/eb022d3b81880c295389e55757edebb56e03eb8d
including the Goldbach port, Conjectures.Goldbach.ChowlaLiouvilleAllOrders,
https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/cc0323672b6c821bdddce95702b9b6b2208d4e3c
Progression and lattice arguments by OpenAI and collaborators from
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1
All these sources are licensed under Apache-2.0. -/

-- Chowla.Bins.Basic
/-! # Bounds on the prime mass of slots

The upper Chebyshev bound controls the mass of arbitrary disjoint bins.
In particular it applies to the last slot after conditioning on all
previous choices.
-/

noncomputable section
noncomputable section

open Finset Chowla.Entropy

namespace Chowla.Bins

/-- The bounds needed at one slot between the deterministic cutoffs. -/
structure Admissible (n : ℕ) (A Z : ℝ) (s : Slot) : Prop where
  lo : ∀ i, A ≤ (s.bin i).x
  hi : ∀ i, ∀ p ∈ (s.bin i).S, (p : ℝ) < Z
  narrow : ∀ i, ∀ p ∈ (s.bin i).S,
    (p : ℝ) ≤ (1 + 1/(n : ℝ)^2) * (s.bin i).x
  size : ∀ i, ((s.bin i).m : ℝ) ≤ (s.bin i).x
  cap : ∀ i, (s.bin i).cap ≤ 256 * (n : ℝ)^2 * Real.log (s.bin i).x

theorem sum_log_primes_le {X : ℝ} (hX : 0 ≤ X) (S : Finset ℕ)
    (hp : ∀ p ∈ S, p.Prime) (hu : ∀ p ∈ S, (p : ℝ) ≤ X) :
    ∑ p ∈ S, Real.log p ≤ 2 * X := by
  have hs : S ⊆ Nat.primesLE ⌊X⌋₊ := fun p h => Nat.mem_primesLE.mpr
    ⟨(Nat.le_floor_iff hX).mpr (hu p h), hp p h⟩
  have hθ : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  calc
    _ ≤ ∑ p ∈ Nat.primesLE ⌊X⌋₊, Real.log p :=
      sum_le_sum_of_subset_of_nonneg hs fun p h _ =>
        Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE h).one_le)
    _ = Chebyshev.theta X := by
      rw [Chebyshev.theta_eq_theta_coe_floor X, Chebyshev.theta_eq_sum_primesLE_log]
    _ ≤ _ := (Chebyshev.theta_le_log4_mul_x hX).trans (mul_le_mul_of_nonneg_right hθ hX)

/-- Logarithmic cost of publishing all residues of a selected bin. -/
theorem log_modulus_le (b : Bin) : Real.log b.q ≤ 4 * b.x := by
  have hx := b.x_pos
  unfold Bin.q Erase.modulus
  rw [Nat.cast_prod, Real.log_prod (fun p h => Nat.cast_ne_zero.mpr (b.hp p h).ne_zero)]
  exact (sum_log_primes_le (X := 2*b.x) (by positivity) b.S b.hp b.hi).trans_eq (by ring)

/-- A multiplicative interval of width four allows for independent
rounding of the endpoints of the top prime range. -/
theorem mass_log_le (s : Slot) (I : Finset s.Label) {y : ℝ} (hy : 0 < y)
    (h : ∀ i ∈ I, y ≤ (s.bin i).x ∧ (s.bin i).x ≤ 4*y) :
    ∑ i ∈ I, (s.bin i).mass * Real.log (s.bin i).x ≤ 16 := by
  let T := I.biUnion (fun i => (s.bin i).S)
  have hp (p : ℕ) (ht : p ∈ T) : p.Prime := by
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp ht
    exact (s.bin i).hp p hi
  have hu (p : ℕ) (ht : p ∈ T) : (p : ℝ) ≤ 8*y := by
    obtain ⟨i, hi, hp⟩ := mem_biUnion.mp ht
    linarith only [(s.bin i).hi p hp, (h i hi).2]
  apply le_of_mul_le_mul_left _ hy
  rw [mul_sum]
  calc
    _ ≤ ∑ p ∈ T, Real.log p := by
      unfold T
      rw [sum_biUnion (fun i _ j _ hij => s.disj i j hij)]
      refine sum_le_sum fun i hi => ?_
      let b := s.bin i
      calc
        _ ≤ b.x * (b.mass * Real.log b.x) :=
          mul_le_mul_of_nonneg_right (h i hi).1
            (mul_nonneg b.mass_pos.le (Real.log_nonneg b.hx))
        _ = ∑ _p ∈ b.S, Real.log b.x := by
          rw [sum_const, nsmul_eq_mul, ← mul_assoc, Bin.mass, mul_div_cancel₀ _ b.x_pos.ne']
          rfl
        _ ≤ ∑ p ∈ b.S, Real.log p :=
          sum_le_sum fun p hp => Real.log_le_log b.x_pos (b.lo p hp)
    _ ≤ _ := (sum_log_primes_le (X := 8*y) (by positivity) T hp hu).trans_eq (by ring)

theorem dyadic_mass_le (s : Slot) {y : ℝ} (hy : 1 < y) :
    (∑ i ∈ univ.filter (fun i => y ≤ (s.bin i).x ∧ (s.bin i).x < 2*y),
      (s.bin i).mass) ≤ 16 / Real.log y := by
  have hy0 := zero_lt_one.trans hy
  let I := univ.filter (fun i => y ≤ (s.bin i).x ∧ (s.bin i).x < 2*y)
  rw [le_div_iff₀ (Real.log_pos hy), sum_mul]
  refine le_trans ?_ (mass_log_le s I hy0 (fun i hi => ?_))
  · refine sum_le_sum fun i hi => ?_
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hy0 (mem_filter.mp hi).2.1)
      (s.bin i).mass_pos.le
  · obtain ⟨_, hu⟩ := (mem_filter.mp hi).2
    exact ⟨(mem_filter.mp hi).2.1, by linarith⟩

end Chowla.Bins
end
end

-- Chowla.Bins.Atom
/-! # Conditional atom of the final prime

Keep all earlier choices fixed. If a prime belongs to the top band,
the last bin endpoint is confined to an interval of multiplicative
width four. This works for dyadic rounding and for integer rounding.
-/

noncomputable section
noncomputable section

open Finset Chowla.Entropy Chowla.Law
open scoped BigOperators
namespace Chowla.Bins

private theorem one_band {P p : ℕ} {x : ℝ} (hP : 200^4 ≤ P)
    (hPx : (P : ℝ) ≤ x^2) (hp : p ∈ primes P) :
    (𝔼 q ∈ primes P, if q = p then (1 : ℝ) else 0) * p ≤ 32 * Real.log x := by
  have hP0 : 0 < (P : ℝ) := by exact_mod_cast (show 0 < P by omega)
  have hc : 0 < ((primes P).card : ℝ) :=
    by exact_mod_cast (card_pos.mpr ⟨p,hp⟩)
  have hlog := Real.log_le_log hP0 hPx
  rw [Real.log_pow, Nat.cast_ofNat] at hlog
  have hp' : (p : ℝ) < 2 * P := by exact_mod_cast (mem_primes.mp hp).1.2
  rw [expect_eq_sum_div_card, sum_ite_eq', ite_eq_left hp, div_mul_eq_mul_div,
    one_mul, div_le_iff₀ hc]
  linarith only [hp', Sieve.prime_count hP, mul_le_mul_of_nonneg_right hlog hc.le]

/-- The unconditional atom after choosing the last bin and then a uniform
prime in the resulting top band is at most 512 divided by p times V. -/
theorem top_prime_atom (s : Slot) (P : s.Label → ℕ) {X : ℝ} (hX : 1 ≤ X)
    (hx : ∀ i, (200 : ℝ)^4 * 2 ≤ (s.bin i).x ∧ X ≤ (s.bin i).x)
    (hP : ∀ i, (P i : ℝ) ≤ X * (s.bin i).x ∧ X * (s.bin i).x < 2 * (P i : ℝ))
    (p : ℕ) :
    (∑ i, s.prior i * (𝔼 q ∈ primes (P i), if q = p then (1 : ℝ) else 0)) * p ≤
      512 / s.V := by
  have hV := s.V_pos
  by_cases h0 : p = 0
  · rw [h0, Nat.cast_zero, mul_zero]
    positivity
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
  have hX0 : 0 < X := zero_lt_one.trans_le hX
  let I := univ.filter (fun i => p ∈ primes (P i))
  have hmass : ∑ i ∈ I, (s.bin i).mass * Real.log (s.bin i).x ≤ 16 := by
    refine mass_log_le s I (y := (p : ℝ) / (2*X)) (by positivity) fun i hi => ?_
    obtain ⟨hlo,hhi⟩ := (mem_primes.mp (mem_filter.mp hi).2).1
    have hlo' : (P i : ℝ) ≤ p := by exact_mod_cast hlo
    have hhi' : (p : ℝ) < 2 * P i := by exact_mod_cast hhi
    constructor
    · rw [div_le_iff₀ (by positivity : 0 < 2*X)]
      linarith only [hhi', (hP i).1]
    · rw [← mul_div_assoc, le_div_iff₀ (by positivity : 0 < 2*X)]
      linarith only [hlo', (hP i).2]
  let f (i : s.Label) := 𝔼 q ∈ primes (P i), if q = p then (1 : ℝ) else 0
  have hz (i : s.Label) (hi : i ∉ I) : f i = 0 := by
    have h : p ∉ primes (P i) := fun hp => hi (mem_filter.mpr ⟨mem_univ _, hp⟩)
    simp [f, expect_eq_sum_div_card, h]
  change (∑ i, s.prior i * f i) * p ≤ 512 / s.V
  rw [← sum_subset (subset_univ I) (fun i _ hi => by rw [hz i hi, mul_zero])]
  rw [le_div_iff₀ hV, sum_mul, sum_mul]
  calc
    _ ≤ ∑ i ∈ I, (s.bin i).mass * Real.log (s.bin i).x * 32 := by
      refine sum_le_sum fun i hi => ?_
      have hx0 := (s.bin i).x_pos
      have hsize : 200^4 ≤ P i := by
        have h : (200 : ℝ)^4 ≤ P i := by
          linarith only [(hx i).1, (hP i).2, mul_le_mul_of_nonneg_right hX hx0.le]
        exact_mod_cast h
      have hsq : (P i : ℝ) ≤ (s.bin i).x^2 :=
        (hP i).1.trans (by rw [sq]; exact mul_le_mul_of_nonneg_right (hx i).2 hx0.le)
      have hb := one_band hsize hsq (mem_filter.mp hi).2
      calc
        _ = (s.bin i).mass * (f i * p) := by
          rw [Slot.prior]
          field_simp
        _ ≤ (s.bin i).mass * (32 * Real.log (s.bin i).x) :=
          mul_le_mul_of_nonneg_left hb (s.bin i).mass_pos.le
        _ = _ := by ring
    _ ≤ _ := by rw [← sum_mul]; linarith only [hmass]

end Chowla.Bins
end
end

-- Chowla.PrimeTwist.RawBounds
/-!
# From original polynomial comparisons to the clearance hypotheses

No coefficient estimates for the central terms are assumed. They follow
from the window interpolation and the bounded horizontal residuals.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Chowla.Lift

variable {α ι : Type*} [Fintype α] {N M A : ℕ} {B : Bracket α} {W : α → ℝ}
  {V : Finset ι} {E : Edges ι} {X : ι → ℝ} {v : ι → ℕ → α → ℝ} {z : ι → ℕ → ℝ}
  {τ : ι → ℕ → ℤ} {D K h Y Q R : ℝ}

def enlargedError (N A : ℕ) (K : ℝ) :=
  max (3*K) (windowCost N * K * (((N : ℝ) + 1) * (4 * ((A+2 : ℕ) : ℝ))) ^ N)

def physicalError (r N : ℕ) (D K R Y : ℝ) :=
  remoteCost N ((N : ℝ) + 2 * Y^2) (windowError r D K R)

theorem enlargedError_ge (N A : ℕ) (hK : 0 ≤ K) : K ≤ enlargedError N A K :=
  le_trans (by linarith : K ≤ 3*K) (le_max_left _ _)

theorem physicalError_nonneg (r N : ℕ) (hD : 0 ≤ D) (hK : 0 ≤ K) (R Y : ℝ) :
    0 ≤ physicalError r N D K R Y := by
  have hw := windowCost_pos N
  unfold physicalError remoteCost windowError
  positivity

theorem RawGraph.lifted (g : RawGraph B W N A M K h Y Q X v z τ E V)
    (hp : Positions E X (dyadicPrimes Q) Y Q) (hh : Q ≤ h) (hh' : h ≤ Y)
    (hY : 12 ≤ Y) (hK : 0 ≤ K) (hR : 0 ≤ R) (hA : 1 ≤ A)
    (hAY : ((A+2 : ℕ) : ℝ) ≤ Y) (hB : B.Bounded D) (hW : ∀ t, |W t| ≤ R) :
    LiftedGraph B W N A M (enlargedError N A K)
      (physicalError (Fintype.card α) N D K R Y) h Y X v z τ E V := by
  have hQ := hp.qpos
  have hh₀ := hQ.trans_le hh
  have hrad : 1 ≤ h / Q := (one_le_div hQ).mpr hh
  have hd := hB.nonneg
  refine ⟨fun i hi u hu r =>
    (g.horizontal i hi u hu r).trans (enlargedError_ge _ _ hK), ?_⟩
  intro i j p q hpq
  obtain ⟨hi, hj⟩ := g.support hpq
  obtain ⟨c, P, ⟨e⟩, hdiv⟩ := g.edge hpq
  have hc := horizontal_edge hp hh₀ hpq e (g.horizontal i hi) (g.horizontal j hj)
  have hq := (hp.labels hpq).2
  refine ⟨c, P, ?_, fun r => (hc r).trans (le_max_left _ _), ?_⟩
  · intro s hs hsN
    refine ⟨hdiv s hs hsN, ?_⟩
    refine centralDiff_bound (H := windowError (Fintype.card α) D K R)
      (by unfold windowError; positivity) hrad
      (c := h * X i / q) (fun t ht =>
        central_window hp hh₀ hY hK hR hA hB hW hpq e (g.horizontal j hj) hc ht)
      (add_le_add le_rfl (edge_center_le hp hh₀ hh' hq i)) ?_ hsN
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  · intro t ht
    have ht' : |(t : ℝ)| ≤ ((A+2 : ℕ) : ℝ) := by
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast Nat.le_of_lt_succ (mem_range.mp ht)
    exact e.enlarge hK (by positivity) (chartPoint_div_window hp hh₀ hq i ht' hAY)
      (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) A]) (le_max_right _ _)

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.PhysicalPower
/-!
# Polynomial height and lift precision

The constants in the physical coefficient bound depend only on
horizontal dimension and degree. The multiplier after all central
rounds exceeds the actual rational separation threshold.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Chowla.Lift

variable {r N b a l : ℕ} {D K R Y U H : ℝ}

/-- Common exponent for physical coefficients, denominator bounds and
the Taylor approximation input. -/
def physicalPower (N b : ℕ) := 3 * b + 14 * N + 3

def physicalConst (r N : ℕ) :=
  windowCost N ^ 2 * (1 + 128 * (r : ℝ)^2) * (((N : ℝ) + 1) * (N + 2 : ℝ)) ^ N

theorem physicalConst_pos (r N : ℕ) : 0 < physicalConst r N := by
  unfold physicalConst
  have := windowCost_pos N
  positivity

theorem physicalPower_base (N b : ℕ) : b ≤ physicalPower N b := by
  unfold physicalPower; omega

theorem physicalPower_exp (N b : ℕ) : exponent N ≤ physicalPower N b := by
  unfold physicalPower exponent; omega

theorem physicalPower_two (N b : ℕ) : 2 ≤ physicalPower N b := by
  unfold physicalPower; omega

theorem windowError_bound (r : ℕ) (hR : 1 ≤ R)
    (_hD₀ : 0 ≤ D) (hD : D ≤ R) (hK₀ : 0 ≤ K) (hK : K ≤ R) :
    windowError r D K R ≤ (1 + 128 * (r : ℝ)^2) * R ^ 3 := by
  have hr := zero_lt_one.trans_le hR
  have hk : K ≤ R ^ 3 := hK.trans
    (by simpa using pow_le_pow_right₀ hR (show 1 ≤ 3 by decide))
  calc
    _ ≤ R ^ 3 + 2 * (r : ℝ)^2 * R * (4*R + 4*R)^2 := by
      rw [windowError]
      gcongr
    _ = _ := by ring

theorem physicalError_height (hY : 1 ≤ Y) (hc : physicalConst r N ≤ Y)
    (hD₀ : 0 ≤ D) (hD : D ≤ Y^b) (hK₀ : 0 ≤ K) (hK : K ≤ Y^b) :
    physicalError r N D K (Y^b) Y ≤ Y ^ physicalPower N b := by
  have hy := zero_lt_one.trans_le hY
  have hw := windowCost_pos N
  have hr : 1 ≤ Y^b := one_le_pow₀ hY
  have hv := windowError_bound r hr hD₀ hD hK₀ hK
  have hv₀ : 0 ≤ windowError r D K (Y^b) := by unfold windowError; positivity
  have hz : (N : ℝ) + 2 * Y^2 ≤ ((N : ℝ) + 2) * Y^2 := by
    rw [add_mul]
    exact add_le_add (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hY)) le_rfl
  calc
    _ ≤ windowCost N * (windowCost N * ((1 + 128 * (r : ℝ)^2) * (Y^b)^3) *
        (((N : ℝ)+1) * (((N : ℝ)+2)*Y^2)) ^ N) := by
      unfold physicalError remoteCost
      gcongr
    _ = physicalConst r N * Y ^ (3*b + 2*N) := by
      unfold physicalConst
      rw [pow_add, pow_mul, pow_mul, ← mul_assoc ((N : ℝ) + 1), mul_pow]
      ring
    _ ≤ Y * Y ^ (3*b + 2*N) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ ≤ _ := by
      rw [← pow_succ']
      exact pow_le_pow_right₀ hY (by unfold physicalPower; omega)

theorem clearance_bound (hL : (l : ℝ) ≤ R) (hR : 1 ≤ R)
    (hU₀ : 0 ≤ U) (hU : U ≤ R) (hB : loopBound l U ≤ R)
    (hH₀ : 0 ≤ H) (hH : H ≤ R) : clearance l U H ≤ 7 * R ^ 6 := by
  have hR₀ := zero_lt_one.trans_le hR
  have hB₀ : 0 ≤ loopBound l U := by unfold loopBound; positivity
  have hH₄ := hH.trans (show R ≤ R ^ 4 by simpa using pow_le_pow_right₀ hR (show 1 ≤ 4 by decide))
  have hH₆ := hH.trans (show R ≤ R ^ 6 by simpa using pow_le_pow_right₀ hR (show 1 ≤ 6 by decide))
  have hres : residueBound l U H ≤ 2 * R * R * R := by
    unfold residueBound
    gcongr
  have hh : 0 ≤ residueBound l U H := by unfold residueBound; positivity
  calc
    _ ≤ R ^ 2 * (R ^ 4 + 2 * R * (2 * R * R * R)) + 2 * R ^ 6 := by
      unfold clearance
      exact add_le_add (mul_le_mul (pow_le_pow_left₀ hB₀ hB 2)
        (add_le_add hH₄ (mul_le_mul (mul_le_mul_of_nonneg_left hU (by norm_num))
          hres hh (by positivity))) (by positivity) (by positivity))
        (mul_le_mul_of_nonneg_left hH₆ (by norm_num))
    _ = _ := by ring

theorem scale_length_le {Q : ℝ} {n : ℕ} (h : Scale Y Q n) (ha : 2 ≤ a) :
    (length Y n : ℝ) ≤ Y ^ a := by
  have hh : (length Y n : ℝ) ≤ 5 * Y :=
    h.len.trans (mul_le_mul_of_nonneg_left (h.log_q.trans h.upper) (by norm_num))
  exact (hh.trans (by nlinarith [h.y16] : 5 * Y ≤ Y^2)).trans
    (pow_le_pow_right₀ (by linarith [h.y16]) ha)

theorem scale_precision {Q : ℝ} {n M : ℕ} (h : Scale Y Q n) (hN : exponent N ≤ a)
    (ha : 2 ≤ a) (hlog : 16 * (exponent a : ℝ) ≤ Real.log Y)
    (hm : Q ^ rounds Y ≤ (M : ℝ)) (hH₀ : 0 ≤ H) (hH : H ≤ Y ^ a) :
    clearance (length Y n) ((2 * Q)^N) H < M := by
  have hY : 1 ≤ Y := by linarith [h.y16]
  have hp := pow_le_pow_right₀ hY hN
  have hQ := h.qpos
  have hY₀ := h.ypos
  refine (clearance_bound (scale_length_le h ha) (one_le_pow₀ hY)
    (by positivity) ((h.prime_power N).trans hp) ((h.power_bound N).trans hp)
    hH₀ hH).trans_lt ?_
  calc
    _ < Y * (Y ^ a)^6 := mul_lt_mul_of_pos_right (by linarith [h.y16]) (by positivity)
    _ ≤ Y^(4 * exponent a + 2) := by
      rw [← pow_mul, ← pow_succ']
      exact pow_le_pow_right₀ hY (by unfold exponent; omega)
    _ ≤ _ := h.multiplier hlog hm

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.HorizontalHeight
/-!
# Recovering all horizontal coefficients

The horizontal logarithmic approximation itself bounds the physical
coordinate polynomials. No outer coefficient estimates are required.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

variable {α : Type*} {W : α → ℝ} {N A b : ℕ} {Y K h x : ℝ}
  {v : ℕ → α → ℝ}

/-- Cost of recovering a coefficient of one horizontal polynomial. -/
def horizontalCost (N : ℕ) :=
  windowCost N ^ 2 * 5 * (((N : ℝ) + 1) * (N + 2 : ℝ)) ^ N

theorem horizontal_height (N : ℕ) (hY : 1 ≤ Y) (hc : horizontalCost N ≤ Y) (b : ℕ) :
    remoteCost N ((N : ℝ) + 2 * Y^2) (5 * Y^b) ≤ Y ^ physicalPower N b := by
  have hy := zero_lt_one.trans_le hY
  have hw := windowCost_pos N
  have hz : (N : ℝ) + 2 * Y^2 ≤ ((N : ℝ) + 2) * Y^2 := by
    rw [add_mul]
    exact add_le_add (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hY)) le_rfl
  calc
    _ ≤ windowCost N * (windowCost N * (5 * Y^b) *
        (((N : ℝ)+1) * (((N : ℝ)+2)*Y^2)) ^ N) := by
      unfold remoteCost
      gcongr
    _ = horizontalCost N * Y ^ (b + 2*N) := by
      unfold horizontalCost
      rw [pow_add, pow_mul, ← mul_assoc ((N : ℝ) + 1), mul_pow]
      ring
    _ ≤ Y * Y ^ (b + 2*N) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ ≤ _ := by
      rw [← pow_succ']
      exact pow_le_pow_right₀ hY (by unfold physicalPower; omega)

theorem HorizontalControl.coeff (hv : HorizontalControl W N A K h Y x v)
    (hY : 12 ≤ Y) (hc : horizontalCost N ≤ Y) (hx : Y ≤ x) (hx' : x ≤ 2*Y)
    (hh : 1 ≤ h) (hh' : h ≤ Y) (hK : K ≤ Y^b) (hA : 1 ≤ A)
    (hW : ∀ t, |W t| ≤ Y ^ b) {i : ℕ} (hi : i ≤ N) (t : α) :
    |v i t| ≤ Y ^ physicalPower N b := by
  have hy : 1 ≤ Y := by linarith
  have hY₀ := zero_lt_one.trans_le hy
  have hh₀ := zero_lt_one.trans_le hh
  have hx₀ := hY₀.trans_le hx
  let z := fun j => v j t
  have he : ∀ s : ℝ, |s - h * x| ≤ h →
      |coeffEval N z (1*s) - coeffEval N 0 (1*s) - rightEval N 0 s| ≤ 5 * Y^b := by
    intro s hs
    have hm := hv.opposite hA hY hx hh₀ hW (hs.trans (by linarith)) t
    have hm' := hm.trans (show K + 4*Y^b ≤ 5*Y^b by linarith)
    simpa [vectorEval, coeffEval, rightEval, z] using hm'
  have hcenter : (N : ℝ) + |h * x| ≤ (N : ℝ) + 2 * Y^2 := by
    rw [abs_of_pos (by positivity : 0 < h*x)]
    exact add_le_add le_rfl ((mul_le_mul hh' hx' hx₀.le hY₀.le).trans (le_of_eq (by ring)))
  have he' := centralDiff_bound (p := 1) (q := 1) (D := 0) (w := 0) (z := z)
    (H := 5 * Y^b) (by positivity) hh (by simpa using he) hcenter
    (by nlinarith [Nat.cast_nonneg (α := ℝ) N]) hi
  simpa [z] using he'.trans (horizontal_height N hy hc b)

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.Terminal
/-!
# A common small form after the last central lift

The degree, chart height and the polynomial bound for the resulting
integer form are explicit. Only a fixed number of coefficient layers
and finitely many sampled comparisons are used.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Chowla.Lift ErdosGRH

variable {α ι : Type*} [Fintype α] [DecidableEq ι]
  {N A M l a : ℕ} {B : Bracket α} {W : α → ℝ}
  {V : Finset ι} {E : Edges ι} {X : ι → ℝ} {v : ι → ℕ → α → ℝ} {z : ι → ℕ → ℝ}
  {τ : ι → ℕ → ℤ} {D K R h U H Y Q ρ : ℝ}

/-- Conditions at one scale, after iteration of the central lift.
The only assumptions depending on the eventual scale are explicit
inequalities on the supplied numbers. -/
structure Terminal (B : Bracket α) (W : α → ℝ) (N a M l : ℕ) (D K U H h Y Q ρ : ℝ)
    (X : ι → ℝ) (v : ι → ℕ → α → ℝ) (z : ι → ℕ → ℝ) (τ : ι → ℕ → ℤ)
    (E : Edges ι) (V : Finset ι) : Prop where
  positions : Positions E X (dyadicPrimes Q) Y Q
  loops : LoopBudget E (dyadicPrimes Q) V N M l U H
  graph : LiftedGraph B W N (geometryHeight N a) M K H h Y X v z τ E V
  coeff : ∀ i ∈ V, ∀ j ∈ range (N+1), j ≠ 0 → ∀ t, |v i j t| ≤ Y ^ a
  direction : ∀ t, |W t| ≤ Y ^ a
  bracket : B.Bounded D
  matrix : D ≤ Y ^ a
  length : 0 < h ∧ h ≤ Y
  walks : (l : ℝ) ≤ Y ^ a
  denominators : loopBound l U ≤ Y ^ a
  error : H ≤ Y ^ a
  unit : 1 ≤ K
  density : 0 < ρ
  edges : ρ * Y ≤ edgeMass Q E V
  primes : primeThreshold (geometryHeight N a) Q ≤ ρ
  size : testHeight (Fintype.card α) (geometryHeight N a) K ρ ≤ Y
  dimension : (Fintype.card α : ℝ) ≤ Y
  degree : (N : ℝ) * ((geometryHeight N a + 3 : ℕ) : ℝ) ≤ Y

def formHeight (r N a : ℕ) (D K ρ : ℝ) :=
  max (2*D) (2 * testHeight r (geometryHeight N a) K ρ + 2)

def formMargin (r N a : ℕ) (D K ρ : ℝ) :=
  centralMargin r N (geometryHeight N a) D K (testHeight r (geometryHeight N a) K ρ)

/-- One small integral form working on every retained vertex, on
the entire physical time interval. -/
def SmallForm (N : ℕ) (h : ℝ) (X : ι → ℝ) (v : ι → ℕ → α → ℝ) (V : Finset ι)
    (M C : ℝ) : Prop :=
  ∃ m : α → ℤ, m ≠ 0 ∧ (∀ t, |(m t : ℝ)| ≤ M) ∧
    ∀ i ∈ V, ∀ s : ℝ, |s - h * X i| ≤ h →
      |∑ t, (m t : ℝ) * vectorEval N (v i) s t| ≤ C

theorem Terminal.obstruction (g : Terminal B W N a M l D K U H h Y Q ρ X v z τ E V)
    (hY : 2 ≤ Y)
    (hs : ∀ K R : ℝ, 1 ≤ K → R ≤ Y →
      ∀ J : ℕ, 0 < J → (cellCount (Fintype.card α) K : ℝ) ^ Fintype.card α * J ≤ R →
        HorizontalGap W R → StripBudget W Y Q K R J) :
    HorizontalObstruction W (formHeight (Fintype.card α) N a D K ρ)
      (formMargin (Fintype.card α) N a D K ρ) := by
  let A := geometryHeight N a
  let R := testHeight (Fintype.card α) A K ρ
  let J := testCount A ρ
  have hb := LoopBudget.height g.loops g.positions hY g.dimension g.length.1.le g.length.2
    g.walks g.denominators g.error g.bracket g.matrix g.direction g.coeff
  have hs' := hs K R g.unit g.size J (testCount_pos _ _) le_rfl
  have hd := (mul_lt_mul_of_pos_right
    (strip_cost_lt g.density g.primes) g.positions.ypos).trans_le g.edges
  exact g.graph.obstruction g.loops hb g.positions g.bracket g.degree g.unit hs' hd

theorem Terminal.smallForm (g : Terminal B W N a M l D K U H h Y Q ρ X v z τ E V)
    (hY : 2 ≤ Y)
    (hs : ∀ K R : ℝ, 1 ≤ K → R ≤ Y →
      ∀ J : ℕ, 0 < J → (cellCount (Fintype.card α) K : ℝ) ^ Fintype.card α * J ≤ R →
        HorizontalGap W R → StripBudget W Y Q K R J) :
    let r := Fintype.card α
    SmallForm N h X v V (formHeight r N a D K ρ)
      (formSize r (formHeight r N a D K ρ) (formMargin r N a D K ρ) K) := by
  obtain ⟨m, hm, hc, hL⟩ := g.obstruction hY hs
  refine ⟨m, hm, hc, ?_⟩
  have hD := g.bracket.nonneg
  intro i hi s hs
  refine form_bound hY (g.positions.scale i).1 g.length.1 hc
    (le_trans (by positivity) (le_max_left _ _)) hL.le ?_ hs
  intro u hu
  exact g.graph.horizontal i hi u
    (hu.trans (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) (geometryHeight N a)]))

/-- The full final step, with thresholds uniform over arbitrary finite
vertex sets, matrices, integral lifts and chart families. -/
theorem eventually_terminal_geometry (hGRH : DirichletLNonvanishingRightOfHalf) (a : ℕ) :
    ∀ᶠ Y : ℝ in atTop, ∀ Q : ℝ, Real.log Y ^ 44 ≤ Q → Q ≤ Y →
    ∀ {α ι : Type*} [Fintype α] [DecidableEq ι] (B : Bracket α) (W : α → ℝ)
      (N M l : ℕ) (D K U H h ρ : ℝ) (X : ι → ℝ) (v : ι → ℕ → α → ℝ)
      (z : ι → ℕ → ℝ) (τ : ι → ℕ → ℤ) (E : Edges ι) (V : Finset ι),
      Terminal B W N a M l D K U H h Y Q ρ X v z τ E V →
      let r := Fintype.card α
      SmallForm N h X v V (formHeight r N a D K ρ)
        (formSize r (formHeight r N a D K ρ) (formMargin r N a D K ρ) K) := by
  filter_upwards [eventually_ge_atTop 2, eventually_stripBudget hGRH (a : ℝ) (Nat.cast_nonneg _)]
    with Y hY hs
  intro Q hQ₁ hQ₂ α ι _ _ B W N M l D K U H h ρ X v z τ E V g
  refine g.smallForm hY ?_
  intro K' R hK hR J hJ hcount hgap
  exact hs Q K' R hQ₁ hQ₂ hK hR W J g.dimension hJ hcount hgap
    (by simpa only [Real.rpow_natCast] using g.direction)

theorem Terminal.vertex_count (g : Terminal B W N a M l D K U H h Y Q ρ X v z τ E V) :
    ρ * Y ≤ V.card := by
  refine g.edges.trans ?_
  have hh : ∑ i ∈ V, ∑ j ∈ V, (E i j).card ≤ V.card * (dyadicPrimes Q).card ^ 2 := by
    calc
      _ ≤ ∑ _i ∈ V, (dyadicPrimes Q).card ^ 2 := by
        exact sum_le_sum fun i _ => (row_card _ _ _).symm.le.trans (g.loops.labels.row_le V i)
      _ = _ := by simp
  unfold edgeMass
  by_cases h : (dyadicPrimes Q).card = 0
  · simp [h]
  · rw [div_le_iff₀ (by positivity)]
    exact_mod_cast hh

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.GeometricScale
/-!
# Assembling the final comparison scale

This step discharges all the analytic and coefficient assumptions of
the terminal geometry from the original polynomial identities, the
logarithmic horizontal approximation and the final divisibility level.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Chowla.Lift

variable {α ι : Type*} [Fintype α] [DecidableEq ι] {N M b : ℕ}
  {B : Bracket α} {W : α → ℝ} {V : Finset ι} {E : Edges ι} {X : ι → ℝ}
  {v : ι → ℕ → α → ℝ} {z : ι → ℕ → ℝ} {τ : ι → ℕ → ℤ}
  {D K h Y Q ρ : ℝ}

def sampleDegree (N b : ℕ) := geometryHeight N (physicalPower N b)

/-- Size hypotheses depending only on fixed degree, dimension and
growth exponent. -/
structure GeometricScale (r N b : ℕ) (Y : ℝ) : Prop where
  horizontal : horizontalCost N ≤ Y
  physical : physicalConst r N ≤ Y
  log : 16 * (exponent (physicalPower N b) : ℝ) ≤ Real.log Y
  dimension : (r : ℝ) ≤ Y
  samples : ((sampleDegree N b + 2 : ℕ) : ℝ) ≤ Y
  degree : (N : ℝ) * ((sampleDegree N b + 3 : ℕ) : ℝ) ≤ Y

theorem eventually_geometricScale (r N b : ℕ) :
    ∀ᶠ Y : ℝ in atTop, GeometricScale r N b Y := by
  filter_upwards [eventually_ge_atTop (horizontalCost N),
    eventually_ge_atTop (physicalConst r N),
    Real.tendsto_log_atTop.eventually
      (eventually_ge_atTop (16 * (exponent (physicalPower N b) : ℝ))),
    eventually_ge_atTop (r : ℝ), eventually_ge_atTop ((sampleDegree N b + 2 : ℕ) : ℝ),
    eventually_ge_atTop ((N : ℝ) * ((sampleDegree N b + 3 : ℕ) : ℝ))]
    with Y hh hp hl hr hs hd
  exact ⟨hh, hp, hl, hr, hs, hd⟩

theorem RawGraph.toTerminal
    (g : RawGraph B W N (sampleDegree N b) M K h Y Q X v z τ E V)
    (hp : Positions E X (dyadicPrimes Q) Y Q)
    (hs : Scale Y Q (dyadicPrimes Q).card)
    (hg : GeometricScale (Fintype.card α) N b Y)
    (hl : ∀ i ∈ V, capacity (length Y (dyadicPrimes Q).card) (dyadicPrimes Q).card ≤
      (row E V i).card)
    (hm : Q ^ rounds Y ≤ (M : ℝ)) (hh : Q ≤ h) (hh' : h ≤ Y)
    (hK : 1 ≤ K) (hk : K ≤ Y ^ b) (hB : B.Bounded D) (hD : D ≤ Y ^ b)
    (hW : ∀ t, |W t| ≤ Y ^ b)
    (hρ : 0 < ρ) (he : ρ * Y ≤ edgeMass Q E V)
    (h₁ : primeThreshold (sampleDegree N b) Q ≤ ρ)
    (h₂ : testHeight (Fintype.card α) (sampleDegree N b)
      (enlargedError N (sampleDegree N b) K) ρ ≤ Y) :
    Terminal B W N (physicalPower N b) M (length Y (dyadicPrimes Q).card)
      D (enlargedError N (sampleDegree N b) K) ((2*Q)^N)
      (physicalError (Fintype.card α) N D K (Y^b) Y) h Y Q ρ X v z τ E V := by
  have hY : 12 ≤ Y := by linarith [hs.y16]
  have hY₀ := hs.ypos
  have hQ := hs.qpos
  have hK₀ := zero_le_one.trans hK
  have hA : 1 ≤ sampleDegree N b := by unfold sampleDegree geometryHeight; omega
  have hH := physicalError_height hp.hY hg.physical hB.nonneg hD hK₀ hk
  have hH₀ := physicalError_nonneg (Fintype.card α) N hB.nonneg hK₀ (Y^b) Y
  have hYb := pow_le_pow_right₀ hp.hY (physicalPower_base N b)
  refine ⟨hp, ?_, g.lifted hp hh hh' hY hK₀ (by positivity) hA hg.samples hB hW,
    ?_, fun t => (hW t).trans hYb, hB, hD.trans hYb, ⟨hQ.trans_le hh, hh'⟩,
    scale_length_le hs (physicalPower_two _ _),
    (hs.power_bound N).trans (pow_le_pow_right₀ hp.hY (physicalPower_exp _ _)),
    hH, hK.trans (enlargedError_ge _ _ hK₀), hρ, he, h₁, h₂, hg.dimension, hg.degree⟩
  · refine ⟨hp.labelling, hl, hs.walk_size _ (hp.card_bound V),
      one_le_pow₀ (by linarith [hp.hQ]), ?_, hH₀, ?_⟩
    · exact fun p hp' => pow_le_pow_left₀ (Nat.cast_nonneg _) (hp.band p hp').2 _
    · exact scale_precision hs (physicalPower_exp _ _) (physicalPower_two _ _) hg.log hm hH₀ hH
  · intro i hi j hj _ t
    exact HorizontalControl.coeff (g.horizontal i hi) hY hg.horizontal (hp.scale i).1 (hp.scale i).2
      (hp.hQ.trans hh) hh' hk hA hW (Nat.le_of_lt_succ (mem_range.mp hj)) t

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.Abelian.Test
/-! # Scalar polynomial tests on a block

The cutoff, period, and polynomial are attached to a single vertex.
The restriction to two dilates at any pair of offsets is again one
interval test with a product period.
-/

noncomputable section
noncomputable section
open Finset Polynomial
open scoped ComplexConjugate

namespace Chowla.Abelian
open Sieve (ePhase ePhase_sub norm_ePhase)

/-- Every integer in a finite interval satisfying an order-convex
predicate belongs to one contiguous portion of the interval. -/
theorem clip (M : ℕ) (F : ℕ → Prop)
    (hc : ∀ x y z : ℕ, x ≤ y → y ≤ z → F x → F z → F y) :
    ∃ l r : ℕ, l ≤ r ∧ r ≤ M ∧ ∀ n : ℕ, n ∈ Ico l r ↔ n < M ∧ F n := by
  classical
  let S := (range M).filter F
  have he (n) : n ∈ S ↔ n < M ∧ F n := by simp [S]
  by_cases hn : S.Nonempty
  · let l := S.min' hn
    let u := S.max' hn
    have hl := S.min'_mem hn
    have hu := S.max'_mem hn
    have hle : l ≤ u := min'_le _ _ hu
    have hum : u < M := ((he _).mp hu).1
    refine ⟨l,u+1,by omega,by omega,?_⟩
    intro n
    constructor
    · intro h
      obtain ⟨h₁,h₂⟩ := mem_Ico.mp h
      exact ⟨by omega,hc l n u h₁ (by omega) ((he _).mp hl).2 ((he _).mp hu).2⟩
    · intro h
      have hh := (he _).mpr h
      exact mem_Ico.mpr ⟨min'_le _ _ hh,Nat.lt_succ_of_le (le_max' _ _ hh)⟩
  · refine ⟨0,0,le_rfl,Nat.zero_le _,fun n => ?_⟩
    rw [← he,not_nonempty_iff_eq_empty.mp hn]
    simp

/-- The affine restriction of a periodic word has the same period. -/
theorem periodic_affine {ψ : ℕ → ℂ} {d : ℕ} (hp : Function.Periodic ψ d) (a q : ℕ) :
    Function.Periodic (fun n => ψ (a+q*n)) d := by
  intro n
  change ψ (a+q*(n+d)) = _
  rw [Nat.mul_add,← Nat.add_assoc]
  exact hp.nsmul q (a+q*n)

theorem periodic_multiple {ψ : ℕ → ℂ} {d m : ℕ} (hp : Function.Periodic ψ d)
    (hd : d ∣ m) : Function.Periodic ψ m := by
  obtain ⟨n,rfl⟩ := hd
  rw [Nat.mul_comm]
  exact hp.nsmul n

theorem degree_affine {k : ℕ} {P : ℝ[X]} (hp : P.natDegree ≤ k) (q a : ℝ) :
    (P.comp (C q * X + C a)).natDegree ≤ k := by
  by_cases hq : q = 0
  · simp [hq]
  rw [natDegree_comp,natDegree_linear hq,mul_one]
  exact hp

/-- A scalar polynomial phase times a bounded periodic weight on an
arbitrary subinterval of the selected block. -/
structure Test (k h z : ℕ) (B : ℝ) (P : ℝ[X]) (f : ℕ → ℂ) : Prop where
  degree : P.natDegree ≤ k
  data : ∃ l r d : ℕ, z ≤ l ∧ l ≤ r ∧ r ≤ z+h ∧ 0 < d ∧ (d:ℝ) ≤ B ∧
    ∃ ψ : ℕ → ℂ, Function.Periodic ψ d ∧ (∀ n, ‖ψ n‖ ≤ 1) ∧
      ∀ n, f n = if n ∈ Ico l r then ψ n * ePhase (P.eval n) else 0

namespace Test

variable {k h z w : ℕ} {B : ℝ} {P R : ℝ[X]} {f g : ℕ → ℂ}

theorem mono (hf : Test k h z B P f) {B' : ℝ} (hB : B ≤ B') :
    Test k h z B' P f := by
  obtain ⟨l,r,d,hl,hr,ht,hd,hb,he⟩ := hf.data
  exact ⟨hf.degree,l,r,d,hl,hr,ht,hd,hb.trans hB,he⟩

theorem product (hf : Test k h z B P f) (hg : Test k h w B R g) (M a b p q : ℕ) :
    Test k M 0 (B^2) (P.comp (C (q:ℝ) * X + C (a:ℝ)) -
      R.comp (C (p:ℝ)*X + C (b:ℝ)))
      (fun n => if n < M then f (a+q*n) * conj (g (b+p*n)) else 0) := by
  obtain ⟨l,r,d,_,_,_,hd,hB,ψ,hper,hunit,he⟩ := hf.data
  obtain ⟨l',r',d',_,_,_,hd',hB',φ,hper',hunit',he'⟩ := hg.data
  let F (n : ℕ) := a+q*n ∈ Ico l r ∧ b+p*n ∈ Ico l' r'
  have hc (x y z : ℕ) (hx : x ≤ y) (hy : y ≤ z) (h₁ : F x) (h₂ : F z) : F y := by
    have h₃ := Nat.mul_le_mul_left q hx
    have h₄ := Nat.mul_le_mul_left q hy
    have h₅ := Nat.mul_le_mul_left p hx
    have h₆ := Nat.mul_le_mul_left p hy
    simp only [F,mem_Ico] at h₁ h₂ ⊢
    omega
  obtain ⟨u,v,hu,hv,huv⟩ := clip M F hc
  refine ⟨(natDegree_sub_le _ _).trans (max_le (degree_affine hf.degree _ _)
    (degree_affine hg.degree _ _)),u,v,d*d',Nat.zero_le _,hu,by omega,
    Nat.mul_pos hd hd',?_,fun n => ψ (a+q*n) * conj (φ (b+p*n)),?_,?_,?_⟩
  · rw [Nat.cast_mul,sq]
    exact mul_le_mul hB hB' (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hB)
  · have h₁ := periodic_multiple (periodic_affine hper a q) (dvd_mul_right d d')
    have h₂ := periodic_multiple (periodic_affine hper' b p) (dvd_mul_left d' d)
    exact fun n => congrArg₂ (· * ·) (h₁ n) (congrArg conj (h₂ n))
  · intro n
    rw [norm_mul,RCLike.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hunit _)).trans (hunit' _)
  · intro n
    rw [he,he']
    simp only [huv]
    by_cases hn : n < M
    · by_cases h₁ : a+q*n ∈ Ico l r
      · by_cases h₂ : b+p*n ∈ Ico l' r'
        · simp only [F,hn,h₁,h₂,and_self,ite_true,eval_sub,eval_comp,eval_add,
            eval_mul,eval_C,eval_X,ePhase_sub,map_mul,Nat.cast_add,Nat.cast_mul,
            starRingEnd_apply]
          rw [add_comm (a:ℝ),add_comm (b:ℝ)]
          ring
        · simp only [F,hn,h₂,and_false,ite_false,ite_true,map_zero,mul_zero]
      · simp only [F,hn,h₁,false_and,and_false,ite_false,ite_true,zero_mul]
    · simp [hn]

end Test
end Chowla.Abelian
end
end

-- Chowla.Abelian.Phase
/-! # Periodic and smooth factors of real polynomial phases -/

noncomputable section
noncomputable section
open Finset Polynomial OAI.Erdos3

namespace Chowla.Abelian
open Sieve (ePhase norm_ePhase)

theorem phase_add (x y : ℝ) : ePhase (x+y) = ePhase x * ePhase y := by
  rw [ePhase,AddCircle.coe_add,CircleFourier.character_add]
  rfl

theorem phase_int (n : ℤ) : ePhase (n:ℝ) = 1 := by
  have he : ((n:ℝ):UnitAddCircle) = 0 := (AddCircle.coe_eq_zero_iff _).mpr
    ⟨n,by simp [zsmul_eq_mul]⟩
  rw [ePhase,he]
  simp

theorem phase_lip (x y : ℝ) : ‖ePhase x - ePhase y‖ ≤ 8 * |x-y| := by
  have h := CircleFourier.character_lipschitz.dist_le_mul (x:UnitAddCircle) (y:UnitAddCircle)
  rw [dist_eq_norm,dist_eq_norm,← AddCircle.coe_sub,UnitAddCircle.norm_eq,
    CircleFourier.coe_characterLipConstant] at h
  refine h.trans (mul_le_mul ?_ ?_ (abs_nonneg _) (by norm_num))
  · linarith [Real.pi_lt_four]
  · simpa using round_le (x-y) 0

/-- An integer polynomial divided by b gives a phase of period b. -/
theorem periodic_rational (R : ℤ[X]) {b : ℕ} (hb : 0 < b) :
    Function.Periodic
      (fun n : ℕ => ePhase ((R.map (Int.castRingHom ℝ)).eval (n:ℝ) / b)) b := by
  intro n
  have hd : (b:ℤ) ∣ R.eval ((n:ℤ)+b) - R.eval (n:ℤ) := by
    simpa only [add_sub_cancel_left] using sub_dvd_eval_sub ((n:ℤ)+b) (n:ℤ) R
  obtain ⟨a,ha⟩ := hd
  have he (m : ℕ) : (R.map (Int.castRingHom ℝ)).eval (m:ℝ) = ((R.eval (m:ℤ):ℤ):ℝ) := by
    simp
  have he' : ((R.eval ((n+b:ℕ):ℤ):ℤ):ℝ) / b = ((R.eval (n:ℤ):ℤ):ℝ) / b + a := by
    have h' := congrArg (fun i : ℤ => (i:ℝ)) ha
    push_cast at h' ⊢
    have hp : (b:ℝ) ≠ 0 := by positivity
    field_simp
    linarith
  simp only [he,he',phase_add,phase_int,mul_one]

theorem periodic_monomial (a : ℤ) (k : ℕ) {b : ℕ} (hb : 0 < b) :
    Function.Periodic (fun n : ℕ => ePhase (a / (b:ℝ) * (n:ℝ)^k)) b := by
  have h := periodic_rational (C a*X^k) hb
  simpa only [Polynomial.map_mul,map_C,Polynomial.map_pow,map_X,eval_mul,eval_C,
    eval_pow,eval_X,Int.coe_castRingHom,div_mul_eq_mul_div] using h

theorem variation_monomial (γ : ℝ) (k N : ℕ) :
    ∑ i ∈ range N, ‖ePhase (γ*((i+1:ℕ):ℝ)^k) - ePhase (γ*(i:ℝ)^k)‖ ≤
      8 * |γ| * (N:ℝ)^k := by
  calc
    _ ≤ ∑ i ∈ range N, 8 * |γ| * (((i+1:ℕ):ℝ)^k - (i:ℝ)^k) := by
      refine sum_le_sum fun i _ => (phase_lip _ _).trans ?_
      rw [← mul_sub,abs_mul,abs_of_nonneg (sub_nonneg.mpr
        (pow_le_pow_left₀ (Nat.cast_nonneg i) (Nat.cast_le.mpr (Nat.le_succ i)) k)),
        mul_assoc]
    _ = 8 * |γ| * ((N:ℝ)^k - ((0:ℕ):ℝ)^k) := by
      rw [← mul_sum,sum_range_sub (fun i => (i:ℝ)^k)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)

theorem log_phase (T : ℝ) {n : ℕ} (hn : 0 < n) :
    ePhase (T * Real.log n) = (n:ℂ)^(((2*Real.pi*T:ℝ):ℂ)*Complex.I) := by
  have h₀ : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [ePhase,CircleFourier.character_coe_exp,Complex.cpow_def_of_ne_zero h₀]
  have hlog : Complex.log (n:ℂ) = ((Real.log n:ℝ):ℂ) := by
    simp
  rw [hlog]
  congr 1
  push_cast
  ring

end Chowla.Abelian
end
end

-- Chowla.Abelian.Leading
/-! # Inverse Weyl for the leading term against a periodic weight

Choosing one residue leaves an unweighted progression. Its step raises
the denominator by at most a fixed power of the original period.
-/

noncomputable section
noncomputable section
open Finset Polynomial OAI.Erdos3

namespace Chowla.Abelian
open Sieve (ePhase norm_ePhase)
open Lift (Near)

variable {N k d : ℕ} {B : ℝ} {ψ : ℕ → ℂ} {P : ℝ[X]}

def phaseSum (P : ℝ[X]) (ψ : ℕ → ℂ) (N : ℕ) :=
  ∑ n ∈ range N, ψ n * ePhase (P.eval n)

/-- Only the inverse bias and the period enter the power saving. -/
structure Bias (P : ℝ[X]) (ψ : ℕ → ℂ) (N : ℕ) (B : ℝ) : Prop where
  unit : ∀ n, ‖ψ n‖ ≤ 1
  period : ∃ d : ℕ, 0 < d ∧ (d:ℝ) ≤ B ∧ Function.Periodic ψ d
  large : (N:ℝ) ≤ B * ‖phaseSum P ψ N‖

lemma phaseSum_le (h : ∀ n, ‖ψ n‖ ≤ 1) (P : ℝ[X]) (N : ℕ) : ‖phaseSum P ψ N‖ ≤ N :=
  norm_unit_sum (f := fun n => ψ n * ePhase (P.eval n))
    (fun i => by rw [norm_mul,norm_ePhase,mul_one]; exact h i) N

lemma progression_sum (P : ℝ[X]) (a d L : ℕ) :
    polynomialExponentialSum (P.comp (C (d:ℝ) * X + C (a:ℝ))) L =
      ∑ j ∈ range L, ePhase (P.eval (↑(a+d*j:ℕ))) := by
  unfold polynomialExponentialSum
  symm
  refine sum_bij (fun n _ => (n:ℤ)) ?_ ?_ ?_ ?_
  · intro n hn
    have := mem_range.mp hn
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  · intro _ _ _ _ he
    omega
  · intro n hn
    obtain ⟨hl,hh⟩ := mem_Ico.mp hn
    exact ⟨n.toNat,mem_range.mpr (by omega),Int.toNat_of_nonneg hl⟩
  · intro n _
    simp only [eval_comp,eval_add,eval_mul,eval_C,eval_X,Int.cast_natCast,Nat.cast_add,
      Nat.cast_mul,add_comm (a:ℝ),ePhase]

lemma constant_le_pow (hB : 2 ≤ B) (C : ℕ) : (C:ℝ) ≤ B^C :=
  (show (C:ℝ) ≤ 2^C by exact_mod_cast (@Nat.lt_two_pow_self C).le).trans
    (pow_le_pow_left₀ (by norm_num) hB C)

private lemma lead_plain (k : ℕ) :
    ∃ A : ℕ, 1 ≤ A ∧ ∀ (B : ℝ) (L : ℕ) (P : ℝ[X]), 2 ≤ B → B^A ≤ L →
      P.natDegree ≤ k+1 → (L:ℝ) ≤ B^2 * ‖polynomialExponentialSum P L‖ →
      ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ B^A ∧ Near ((q:ℝ) * P.coeff (k+1)) (B^A/(L:ℝ)^(k+1)) := by
  obtain ⟨C,r,hC,hr,hw⟩ := polynomial_weyl_inverse_power_bound k
  refine ⟨C+2*r,by omega,?_⟩
  intro B L P hB hL hp hs
  have hb : 0 < B := by linarith
  have hδ : 0 < (B^2)⁻¹ := by positivity
  have hδ₁ : (B^2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hl : 0 < L := Nat.cast_pos.mp ((by positivity : 0 < B^(C+2*r)).trans_le hL)
  have hm : (C:ℝ) / ((B^2)⁻¹)^r ≤ B^(C+2*r) := by
    rw [inv_pow,div_inv_eq_mul,pow_add,pow_mul]
    exact mul_le_mul_of_nonneg_right (constant_le_pow hB C) (by positivity)
  have h₁ : (C:ℝ) ≤ ((B^2)⁻¹)^r * L := by
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity)).mp (hm.trans hL)
  have h₂ : (B^2)⁻¹ * L ≤ ‖polynomialExponentialSum P L‖ := by
    rw [← div_eq_inv_mul]
    exact (div_le_iff₀' (by positivity)).mpr hs
  obtain ⟨q,hq,hq',a,ha⟩ := hw P L _ hp hl hδ hδ₁ h₁ h₂
  refine ⟨q,hq,hq'.trans hm,a,ha.trans ?_⟩
  rw [← div_div]
  exact div_le_div_of_nonneg_right hm (by positivity)

lemma leading (k : ℕ) :
    ∃ A : ℕ, 1 ≤ A ∧ ∀ {B : ℝ} {N : ℕ} {P : ℝ[X]} {ψ : ℕ → ℂ},
      2 ≤ B → B^A ≤ N → P.natDegree ≤ k+1 → Bias P ψ N B →
      ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ B^A ∧ Near ((q:ℝ) * P.coeff (k+1)) (B^A/(N:ℝ)^(k+1)) := by
  obtain ⟨A,hA,hw⟩ := lead_plain k
  refine ⟨A+2*(k+1),by omega,?_⟩
  intro B N P ψ hB hN hp hs
  have hb : 0 < B := by linarith
  have hb' : 1 ≤ B := by linarith
  obtain ⟨d,hd,hdB,hper⟩ := hs.period
  obtain ⟨a,_,L,_,hL,hg⟩ := large_class hd hdB hper hs.unit
    (fun n => (norm_ePhase (P.eval n)).le) hs.large
  have hm : B^A ≤ L := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < B^2)
    rw [← pow_add]
    exact (pow_le_pow_right₀ hb' (by omega : 2+A ≤ A+2*(k+1))).trans (hN.trans hL)
  rw [← progression_sum] at hg
  obtain ⟨q,hq,hqB,v,hv⟩ := hw B L _ hB hm (degree_affine hp _ _) hg
  rw [affine_comp_top_coeff P hp _ _ (by positivity)] at hv
  refine ⟨q*d^(k+1),by positivity,?_,v,?_⟩
  · rw [Nat.cast_mul,Nat.cast_pow,pow_add B A (2*(k+1))]
    exact mul_le_mul hqB ((pow_le_pow_left₀ (Nat.cast_nonneg _) hdB _).trans
      (pow_le_pow_right₀ hb' (by omega))) (by positivity) (by positivity)
  · rw [Nat.cast_mul,Nat.cast_pow,mul_right_comm, mul_assoc]
    have hn : 0 < (N:ℝ) := (by positivity : 0 < B^(A+2*(k+1))).trans_le hN
    have hl : 0 < (L:ℝ) := (by positivity : 0 < B^A).trans_le hm
    refine hv.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ B^A * (B^2*L)^(k+1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn.le hL _) (by positivity)
      _ = _ := by rw [mul_pow,← pow_mul,← mul_assoc,← pow_add]

end Chowla.Abelian
end
end

-- Chowla.Abelian.Weyl
/-! # Removing a leading monomial

The rational part goes into the periodic multiplier. The remaining
small coefficient gives bounded variation, so an initial segment retains the
correlation. All lower coefficients stay in the same coordinates.
-/

noncomputable section
noncomputable section
open Finset Polynomial

namespace Chowla.Abelian
open Sieve (ePhase norm_ePhase)
open Lift (Near)

variable {N k A q : ℕ} {B : ℝ} {ψ : ℕ → ℂ} {P : ℝ[X]}

lemma erase_degree (hp : P.natDegree ≤ k+1) : Polynomial.natDegree (P.erase (k+1)) ≤ k := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  by_cases he : i = k+1
  · simp [he]
  rw [coeff_erase, ite_eq_right he]
  exact coeff_eq_zero_of_natDegree_lt (by omega)

lemma descent_cost (hB : 2 ≤ B) (A : ℕ) :
    B * (1+8*B^A) ≤ B^(A+5) := by
  have hb : 1 ≤ B := by linarith
  have hc : 16 ≤ B^4 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hB 4
    norm_num at hh
    exact hh
  calc
    _ ≤ B * (16*B^A) := mul_le_mul_of_nonneg_left (by linarith [one_le_pow₀ hb (n := A)])
      (zero_le_one.trans hb)
    _ ≤ B * (B^4*B^A) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hc (by positivity)) (zero_le_one.trans hb)
    _ = _ := by rw [pow_add]; ring


lemma descent (hB : 2 ≤ B) (hN : 0 < (N:ℝ)) (hs : Bias P ψ N B)
    (hq : 0 < q) (hqB : (q:ℝ) ≤ B^A)
    (htop : Near ((q:ℝ)*P.coeff k) (B^A/(N:ℝ)^k)) :
    ∃ m ≤ N, ∃ φ : ℕ → ℂ, (N:ℝ) ≤ B^(A+5)*m ∧
      Bias (P.erase k) φ m (B^(A+5)) := by
  have hb : 0 < B := by linarith
  have hb' : 1 ≤ B := by linarith
  have hqp : 0 < (q:ℝ) := by exact_mod_cast hq
  obtain ⟨a,ha⟩ := htop
  let γ := P.coeff k - (a:ℝ)/q
  have hγ : |γ| * (N:ℝ)^k ≤ B^A := by
    have he : (q:ℝ) * γ = (q:ℝ)*P.coeff k - a := by
      unfold γ
      field_simp
    have h₁ := (le_div_iff₀ (by positivity : 0 < (N:ℝ)^k)).mp ha
    rw [← he,abs_mul,abs_of_pos hqp,mul_assoc] at h₁
    exact (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hq : (1:ℝ) ≤ q)).trans h₁
  let φ (n : ℕ) := ψ n * ePhase ((a:ℝ)/q * (n:ℝ)^k)
  have hu (n : ℕ) : ‖φ n‖ ≤ 1 := by
    unfold φ
    rw [norm_mul,norm_ePhase,mul_one]
    exact hs.unit n
  have hper : ∃ e : ℕ, 0 < e ∧ (e:ℝ) ≤ B^(A+5) ∧ Function.Periodic φ e := by
    obtain ⟨d,hd,hdB,hper⟩ := hs.period
    refine ⟨q*d,Nat.mul_pos hq hd,?_,?_⟩
    · rw [Nat.cast_mul]
      exact (mul_le_mul hqB hdB (Nat.cast_nonneg _) (by positivity)).trans
        ((pow_succ B A).symm.trans_le (pow_le_pow_right₀ hb' (by omega)))
    · exact (periodic_multiple hper (dvd_mul_left d q)).mul
        (periodic_multiple (periodic_monomial a k hq) (dvd_mul_right q d))
  let v (n : ℕ) := ePhase (γ*(n:ℝ)^k)
  let u (n : ℕ) := φ n * ePhase (Polynomial.eval (n:ℝ) (P.erase k))
  have heq : phaseSum P ψ N = ∑ n ∈ range N, v n * u n := by
    refine sum_congr rfl fun n _ => ?_
    have hpoly := congrArg (fun R : ℝ[X] => R.eval (n:ℝ)) (monomial_add_erase P k)
    simp only [eval_add,eval_monomial] at hpoly
    have he : P.eval (n:ℝ) = γ*(n:ℝ)^k + (a:ℝ)/q * (n:ℝ)^k + Polynomial.eval (n:ℝ) (P.erase k) := by
      unfold γ
      linarith
    simp only [he,v,u,φ,phase_add]
    ring
  have hV : ∑ i ∈ range N, ‖v (i+1) - v i‖ ≤ 8 * B^A := by
    refine (variation_monomial γ k N).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hγ (by norm_num)
  obtain ⟨m,hm,hcomp⟩ := prefix_of_variation u v N (fun _ => (norm_ePhase _).le) hV
  rw [← heq] at hcomp
  have hl : (N:ℝ) ≤ B^(A+5) * ‖phaseSum (P.erase k) φ m‖ := by
    refine hs.large.trans ((mul_le_mul_of_nonneg_left hcomp hb.le).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (descent_cost hB A) (norm_nonneg _)
  exact ⟨m,hm,φ,hl.trans (mul_le_mul_of_nonneg_left (phaseSum_le hu _ m) (by positivity)),
    hu,hper,(Nat.cast_le.mpr hm).trans hl⟩

lemma rescale {B M N x : ℝ} {a b i K q r d : ℕ}
    (hB : 1 ≤ B) (hM : 0 < M) (hN : 0 < N) (hMN : N ≤ B^r * M)
    (hd : (d:ℝ) ≤ B^b) (hK : b+a+r*i ≤ K)
    (he : Near ((q:ℝ)*x) (B^a/M^i)) :
    Near (((d*q:ℕ):ℝ)*x) (B^K/N^i) := by
  have hp : 0 < B := zero_lt_one.trans_le hB
  rw [Nat.cast_mul,mul_assoc]
  refine (he.nat_mul d).mono ?_
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ B^b * B^a * (B^r*M)^i := mul_le_mul
      (mul_le_mul_of_nonneg_right hd (by positivity))
      (pow_le_pow_left₀ hN.le hMN _) (by positivity) (by positivity)
    _ = B^(b+a+r*i) * M^i := by rw [mul_pow,← pow_mul,← mul_assoc,← pow_add,← pow_add]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB hK) (by positivity)

/-- A power bound depending on the degree alone. -/
theorem inverse_weyl (k : ℕ) :
    ∃ A : ℕ, 1 ≤ A ∧ ∀ {B : ℝ} {N : ℕ} {P : ℝ[X]} {ψ : ℕ → ℂ},
      2 ≤ B → B^A ≤ N → P.natDegree ≤ k → Bias P ψ N B →
      ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ B^A ∧ ∀ i : ℕ, 0 < i → i ≤ k →
        Near ((q:ℝ)*P.coeff i) (B^A/(N:ℝ)^i) := by
  induction k with
  | zero =>
    refine ⟨1,le_rfl,?_⟩
    intro B N P ψ hB _ _ _
    exact ⟨1,by decide,by simp; linarith,fun _ h₁ h₂ => False.elim (by omega)⟩
  | succ k ih =>
    obtain ⟨S,hS,hw⟩ := ih
    obtain ⟨A,hA,h₁⟩ := leading k
    let r := A+5
    let K := A+r*S+r*(k+1)
    have h₁K : A+r*S ≤ K := Nat.le_add_right _ _
    have h₂K : r+r*S ≤ K := by
      have h := Nat.le_mul_of_pos_right r (by omega : 0 < k+1)
      unfold K
      omega
    refine ⟨K,by omega,?_⟩
    intro B N P ψ hB hN hp hs
    have hB' : 1 ≤ B := by linarith
    have hb : 0 < B := by linarith
    have hn : 0 < (N:ℝ) := (by positivity : 0 < B^K).trans_le hN
    obtain ⟨q,hq,hqB,hqtop⟩ := h₁ hB
      ((pow_le_pow_right₀ hB' (by omega : A ≤ K)).trans hN) hp hs
    obtain ⟨m,_,φ,hm,hs'⟩ := descent hB hn hs hq hqB hqtop
    have hB₂ : 2 ≤ B^r := hB.trans (le_self_pow₀ hB' (by unfold r;omega))
    have hms : (B^r)^S ≤ m := by
      apply le_of_mul_le_mul_left _ (by positivity : 0 < B^r)
      rw [← pow_mul,← pow_add]
      exact (pow_le_pow_right₀ hB' h₂K).trans (hN.trans hm)
    have hm' : 0 < (m:ℝ) := (by positivity : 0 < (B^r)^S).trans_le hms
    obtain ⟨d,hd,hdB,hdall⟩ := hw hB₂ hms (erase_degree hp) hs'
    rw [← pow_mul] at hdB
    refine ⟨q*d,Nat.mul_pos hq hd,?_,?_⟩
    · rw [Nat.cast_mul]
      exact (mul_le_mul hqB hdB (Nat.cast_nonneg _) (by positivity)).trans
        ((pow_add B A (r*S)).symm.trans_le (pow_le_pow_right₀ hB' h₁K))
    · intro i hi hi'
      rcases hi'.eq_or_lt with rfl | hlt
      · rw [Nat.mul_comm q d]
        exact rescale (r := 0) hB' hn hn (by simp) hdB (by omega) hqtop
      · have he := hdall i hi (by omega)
        rw [coeff_erase, ite_eq_right hlt.ne,← pow_mul] at he
        exact rescale (r := r) hB' hm' hn hm hqB
          (Nat.add_le_add_left (Nat.mul_le_mul_left r hi') _) he

end Chowla.Abelian
end
end

-- Chowla.Horizontal.Pull
/-! # Testing an orbit on the fixed kernel quotient -/

noncomputable section

open OAI.Erdos3 OAI.Erdos3.NilpotentLieBCHGroup
open OAI.Erdos3.RationalFilteredNilmanifold Module Real
open scoped TensorProduct NNReal
namespace Chowla.Horizontal

variable {K L : Type*} [LieRing K] [LieAlgebra ℚ K] [LieRing L] [LieAlgebra ℚ L]
  [TopologicalSpace (ℝ ⊗[ℚ] K)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] K)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] K)] [T2Space (ℝ ⊗[ℚ] K)]
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {s t d e a : ℕ} {p : ℝ}
  {D : RationalFilteredNilmanifold L s d} {E : RationalFilteredNilmanifold K t e}

def obsCost (a : ℕ) (p : ℝ) :=
  p + (8*(p+1)+a)^a + (8*(p+1)+2)^2 + kernelCost p

theorem obs_bounds {x y A B : ℝ} (hp : 0 ≤ p) (hy : 0 ≤ y)
    (hb : 0 ≤ B) (hx : 2+x+y ≤ exp p)
    (hx' : 0 ≤ 2+x) (hA : A ≤ exp ((8*(p+1)+a)^a))
    (hB : B ≤ exp ((8*(p+1)+2)^2)) :
    2+x+y*(A*B) ≤ exp (obsCost a p) := by
  let q := (8*(p+1)+a)^a
  let r := (8*(p+1)+2)^2
  have hq : 1 ≤ exp q := Real.one_le_exp (by unfold q; positivity)
  have hr : 1 ≤ exp r := Real.one_le_exp (by unfold r; positivity)
  calc
    _ ≤ (2+x)*(exp q*exp r)+y*(exp q*exp r) := by
      apply add_le_add (le_mul_of_one_le_right hx' (one_le_mul_of_one_le_of_one_le hq hr))
      exact mul_le_mul_of_nonneg_left (mul_le_mul hA hB hb (exp_pos _).le) hy
    _ = (2+x+y)*(exp q*exp r) := by ring
    _ ≤ exp p * (exp q*exp r) := mul_le_mul_of_nonneg_right hx (by positivity)
    _ ≤ _ := by
      rw [← exp_add,← exp_add,exp_le_exp]
      have ht : 0 ≤ kernelCost p := by unfold kernelCost; positivity
      change p+(q+r) ≤ p+q+r+kernelCost p
      linarith

theorem pull_test (ι : K →ₗ⁅ℚ⁆ L) (hp : 0 ≤ p)
    (hφ : E.lattice ≤ D.lattice.comap (mapOfSteps ι))
    (hE : E.GeometryComplexityLE (kernelCost p)) (he : e ≤ d)
    (hb : ∀ i j, rationalLogHeight (D.basis.repr (ι (E.basis i)) j) ≤ 4*(p+1)+1)
    (hL : PullBound D p a) (T : D.Niltest wt) (hT : T.ComplexityLE p)
    (g : D.RealGroup)
    (hg : ∀ i, |(D.basis.baseChange ℝ).repr g.coord i| ≤ exp (6*(p+1)))
    (v : E.filtration.realification.PolynomialOrbit wt) :
    ∃ S : E.Niltest wt, S.ComplexityLE (obsCost a p) ∧ S.normBound = T.normBound ∧
      ∀ n : ℕ, S.eval (fun _ => n) = T.observable
        (QuotientGroup.mk (g * realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
          (hM := D.filtration.lowerCentralSeries_eq_bot) ι (atN v n))) := by
  let := E.metricSpace
  let := D.metricSpace
  obtain ⟨A,hA,hleft⟩ := hL g hg
  have hd : (Fintype.card (Fin d):ℝ) ≤ 8*(p+1) := by
    rw [Fintype.card_fin]
    linarith [hT.1.1]
  have he' : (Fintype.card (Fin e):ℝ) ≤ 8*(p+1) := by
    rw [Fintype.card_fin] at hd ⊢
    exact (Nat.cast_le.mpr he).trans hd
  have hH := (ceil_exp_le_exp_add_one
    (show 0 ≤ 4*(p+1)+1 by positivity)).trans (exp_le_exp.mpr
    (show 4*(p+1)+1+1 ≤ 8*(p+1) by linarith))
  obtain ⟨B,_,hB,hmap⟩ := exists_realificationMap_quotient_lipschitz_exp_bound
    E.basis D.basis ι E.lattice D.lattice hφ E.grid D.grid E.grid_pos D.grid_pos
    E.outer_grid D.outer_grid _ (by positivity : 0 ≤ 8*(p+1)) he' hd hH
    (fun k i => rationalHeightLE_ceil_exp (hb i k))
  let φ := realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
    (hM := D.filtration.lowerCentralSeries_eq_bot) ι
  let f := cosetMap E.realLattice D.realLattice φ
    (realificationMap_subgroup ι E.lattice D.lattice hφ)
  let S : E.Niltest wt := {
    orbit := v
    observable := fun x => T.observable (g • f x)
    normBound := T.normBound
    lipBound := T.lipBound * (A*B)
    norm_le := fun _ => T.norm_le _
    lipschitz := T.lipschitz.comp (hleft.comp hmap) }
  refine ⟨S,⟨hE.mono E ?_,?_⟩,rfl,fun _ => rfl⟩
  · unfold obsCost
    exact le_add_of_nonneg_left (by positivity)
  · apply (Real.log_le_iff_le_exp (by positivity)).mpr
    change 2 + (T.normBound : ℝ) + ((T.lipBound*(A*B):ℝ≥0):ℝ) ≤ _
    rw [NNReal.coe_mul,NNReal.coe_mul]
    exact obs_bounds hp T.lipBound.coe_nonneg B.coe_nonneg
      (Niltest.observable_budget hT) (by positivity) hA hB

end Chowla.Horizontal
end

-- Chowla.Horizontal.Budget
/-! # A single log-complexity budget for all horizontal losses -/

noncomputable section

open OAI.Erdos3 Real
namespace Chowla.Horizontal

def step (s A : ℕ) := s*(s*(s+A+1)+1)

def δ (p : ℝ) := exp (-(6*(p+1)))

def err (p : ℝ) := exp (-(3*(p+1)))

def base (t : ℕ) (p : ℝ) : ℝ := (⌈freezeCost t⌉₊ : ℝ) + p + 6*(p+1)

def parts (t : ℕ) (p : ℝ) := ⌈exp (base t p)⌉₊

def cost (a t : ℕ) (p : ℝ) : ℝ :=
  obsCost a p + ((⌈freezeCost t⌉₊ : ℝ) + 12*(p+1))

variable {p q : ℝ} {a t : ℕ}

theorem parts_pos (t : ℕ) (p : ℝ) : 0 < parts t p := one_le_ceil_exp _

theorem parts_bound (t : ℕ) (p : ℝ) :
    freezeCost t * exp p ≤ δ p * parts t p := by
  have hb : freezeCost t ≤ exp (⌈freezeCost t⌉₊ : ℝ) :=
    (Nat.le_ceil _).trans (by linarith [Real.add_one_le_exp (⌈freezeCost t⌉₊ : ℝ)])
  calc
    _ ≤ exp (⌈freezeCost t⌉₊ : ℝ) * exp p :=
      mul_le_mul_of_nonneg_right hb (exp_pos _).le
    _ = δ p * exp (base t p) := by
      unfold δ base
      rw [← exp_add,← exp_add]
      congr 1
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.le_ceil _) (exp_pos _).le

theorem err_eq (p : ℝ) : exp (3*(p+1)) * δ p = err p := by
  unfold δ err
  rw [← exp_add]
  congr 1
  ring

theorem err_bound (hp : 0 ≤ p) : 4*exp p*err p ≤ 1 := by
  have hh : 4 ≤ exp 3 := by linarith [Real.add_one_le_exp 3]
  calc
    _ ≤ exp 3 * exp p * err p := by unfold err; gcongr
    _ ≤ _ := by
      unfold err
      rw [← exp_add,← exp_add,Real.exp_le_one_iff]
      linarith

theorem cost_lower (hp : 0 ≤ p) (hc : cost a t p ≤ q) :
    obsCost a p ≤ q ∧ base t p + 1 + 1 + p + 3*(p+1) ≤ q := by
  have ho : 0 ≤ obsCost a p := by unfold obsCost kernelCost; positivity
  unfold cost at hc
  unfold base
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) ⌈freezeCost t⌉₊]

theorem price (hp : 0 ≤ p) (hc : cost a t p ≤ q)
    {M : ℕ} (hM : (M:ℝ) ≤ exp (3*(p+1))) :
    p ≤ q ∧ (M:ℝ)*exp p ≤ exp q ∧ 2*exp p*(parts t p*M:ℕ) ≤ exp q := by
  have hc' := (cost_lower hp hc).2
  have hb : 0 ≤ base t p := by unfold base; positivity
  have hJ := ceil_exp_le_exp_add_one hb
  refine ⟨by linarith,?_,?_⟩
  · apply (mul_le_mul_of_nonneg_right hM (exp_pos p).le).trans
    rw [← exp_add,exp_le_exp]
    linarith
  · have h₂ : 2 ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
    rw [Nat.cast_mul]
    unfold parts
    calc
      _ ≤ exp 1 * exp p * (exp (base t p+1) * exp (3*(p+1))) := by gcongr
      _ ≤ _ := by rw [← exp_add,← exp_add,← exp_add,exp_le_exp]; linarith

theorem uniform_cost (a t : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p → cost a t p ≤ (p+C)^C := by
  let P : Polynomial ℕ := Polynomial.X + 1
  let B := 8*P
  let C := Polynomial.X + (B+Polynomial.C a)^a + (B+2)^2 + (4*P+3)^11
  obtain ⟨N,hN,h⟩ := exists_natPolynomial_eval_budget
    (C + (Polynomial.C ⌈freezeCost t⌉₊ + 12*P))
  exact ⟨N,hN,fun p hp => by
    simpa [cost,obsCost,kernelCost,P,B,C,Polynomial.eval₂_pow] using h p hp⟩

end Chowla.Horizontal
end
