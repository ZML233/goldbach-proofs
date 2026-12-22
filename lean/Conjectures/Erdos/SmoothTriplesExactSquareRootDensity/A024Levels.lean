import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A003Levels
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A004Basic

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- Chowla.Levels.Harmonic
/-! # The finite walk on actual harmonic sequences

The abstract size and pairings are instantiated on complex sequences.
It remains to supply only geometric closure of the wave class and the
local analytic estimates. The exact recurrence is automatic.
-/

-- A different signal can be used at each outer scale. A global instance
-- would identify those choices and make uniformity impossible to state.
noncomputable section
noncomputable section
open Function

namespace ArrayChowla.Levels.Harmonic


/-- Real part of the complex pairing at one integer. -/
def term (a b : ℕ → ℂ) (n : ℕ) : ℝ :=
  ((a n).re * (b n).re + (a n).im * (b n).im) / (n : ℝ)

/-- Real part of the harmonic inner product. -/
def cross (a b : ℕ → ℂ) : ℝ := ∑' n, term a b n

/-- Harmonic size of a complex sequence. -/
def size (a : ℕ → ℂ) : ℝ := Real.sqrt (cross a a)

theorem size_nonneg (a : ℕ → ℂ) : 0 ≤ size a := Real.sqrt_nonneg _

theorem term_nonneg (a : ℕ → ℂ) (n : ℕ) : 0 ≤ term a a n := by
  unfold term
  exact div_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (Nat.cast_nonneg _)

theorem size_sq (a : ℕ → ℂ) : size a ^ 2 = cross a a :=
  Real.sq_sqrt (tsum_nonneg (term_nonneg a))

theorem size_scale (a : ℕ → ℂ) {t : ℝ} (ht : 0 ≤ t) : size (t • a) = t * size a := by
  have h : cross (t • a) (t • a) = t ^ 2 * cross a a := by
    rw [cross, cross, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    simp only [term, Pi.smul_apply, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring
  rw [size, h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ht]
  rfl

theorem summable_term {a : ℕ → ℂ} (ha : HasFiniteSupport a) (b : ℕ → ℂ) :
    Summable (term a b) := by
  apply summable_of_hasFiniteSupport
  refine Set.Finite.subset ha fun n hn => ?_
  intro hz
  exact hn (by simp [term, hz])

theorem size_sub {a b : ℕ → ℂ} (ha : HasFiniteSupport a) (hb : HasFiniteSupport b) (t : ℝ) :
    size (a - t • b) ^ 2 = size a ^ 2 - 2 * t * cross a b + t ^ 2 * size b ^ 2 := by
  have h₁ := summable_term ha a
  have h₂ := (summable_term ha b).mul_left (2*t)
  have h₃ := (summable_term hb b).mul_left (t^2)
  simp only [size_sq, cross]
  rw [← tsum_mul_left, ← tsum_mul_left, ← h₁.tsum_sub h₂, ← (h₁.sub h₂).tsum_add h₃]
  refine tsum_congr fun n => ?_
  simp only [term, Pi.sub_apply, Pi.smul_apply, Complex.sub_re, Complex.sub_im, Complex.smul_re,
    Complex.smul_im, smul_eq_mul]
  ring

theorem pairing_scale (f : ℕ → ℂ) (a : ℕ → ℂ) (t : ℝ) :
    pairing f (t • a) = t * pairing f a := by
  rw [pairing, pairing, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  simp only [Pi.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem pairing_sub (f : ℕ → ℂ) {a b : ℕ → ℂ}
    (ha : HasFiniteSupport a) (hb : HasFiniteSupport b) (t : ℝ) :
    pairing f (a - t • b) = pairing f a - t * pairing f b := by
  have h₁ := Band.summable_pairing f ha
  have h₂ := (Band.summable_pairing f hb).mul_left t
  unfold pairing
  rw [← tsum_mul_left, ← h₁.tsum_sub h₂]
  refine tsum_congr fun n => ?_
  simp only [Pi.sub_apply, Pi.smul_apply, Complex.real_smul, map_sub, map_mul, Complex.conj_ofReal,
    Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- An admissibility predicate on complex sequences indexed by level,
support radius, and cost. -/
abbrev Tests := ℕ → ℝ → ℝ → (ℕ → ℂ) → Prop

variable {rowTag : ℕ} [σ₀ : Signal rowTag]

/-- Algebraic stability of the test class itself. -/
structure Closed (D : Tests) (P : Finset ℕ) (ξ : ℝ) : Prop where
  finite {j : ℕ} {r k : ℝ} {a : ℕ → ℂ} : D j r k a → HasFiniteSupport a
  weaken {j : ℕ} {r r' k k' : ℝ} {a : ℕ → ℂ} : D j r k a → r ≤ r' → k ≤ k' → D j r' k' a
  scale {j : ℕ} {r k t : ℝ} {a : ℕ → ℂ} :
    D j r k a → 0 ≤ t → D j r (t*k) (t • a)
  sub {j : ℕ} {r k l : ℝ} {a b : ℕ → ℂ} :
    D j r k a → D j r l b → D j r (k+l) (a-b)
  lower {j : ℕ} {r k : ℝ} {a : ℕ → ℂ} :
    D (j+1) r k a → D j (r+ξ) (3*k) (Band.U P a)

/-- Harmonic model with first prime band P and second prime band Q. -/
def model (D : Tests) (P Q : Finset ℕ) : Scheme (ℕ → ℂ) where
  test := D
  U := Band.U P
  size := size
  cross := cross
  pair j := pairing (Band.F P (Band.mark Q) j)

/-- Closure and the disjoint prime sets imply the abstract structural rules. -/
theorem Closed.rules {D : Tests} {P Q : Finset ℕ} {ξ : ℝ} (H : Closed D P ξ)
    (hp : ∀ p ∈ P, Nat.Prime p) (hq : ∀ q ∈ Q, Nat.Prime q) (hd : Disjoint P Q) (hact : Acts P) :
    (model D P Q).Rules ξ where
  nonneg := size_nonneg
  weaken := H.weaken
  scale := H.scale
  sub := H.sub
  size_scale _ ht := size_scale _ ht
  size_sub t ha hb := size_sub (H.finite ha) (H.finite hb) t
  pair_scale t _ := pairing_scale _ _ t
  pair_sub t ha hb := pairing_sub _ (H.finite ha) (H.finite hb) t
  lower := H.lower
  recurrence ha := Band.recurrence hact hp hq hd _ (H.finite ha)

end ArrayChowla.Levels.Harmonic
end
end

-- Chowla.Levels.Endpoints
/-! # The two elementary norm bounds of §A.17

If the support ratio is at most D, its harmonic mass on multiples of d
is at most D/d by counting the quotients up to D times the minimum.
With D = 64 and the second reciprocal mass at least two this already
gives the constant ten at level zero. At the initial level D = 16
gives the required norm bound four.
-/

-- A different signal can be used at each outer scale. A global instance
-- would identify those choices and make uniformity impossible to state.
noncomputable section
noncomputable section
open Function

namespace ArrayChowla.Levels

open Band

/-- A finite set of positive integers of multiplicative diameter at most D. -/
structure Window (S : Finset ℕ) (D : ℕ) : Prop where
  positive : ∀ n ∈ S, 0 < n
  ratio : ∀ n ∈ S, ∀ m ∈ S, n ≤ D * m

namespace Window
variable {S : Finset ℕ} {D : ℕ} (h : Window S D)
include h

/-- A harmonic estimate with any positive modulus. -/
theorem multiples {d : ℕ} (hd : 0 < d) :
    ∑ n ∈ S, (if d ∣ n then (1:ℝ) else 0) / (n : ℝ) ≤ (D : ℝ) / (d : ℝ) := by
  let T := S.filter (fun n => d ∣ n)
  have heq : (∑ n ∈ S, (if d ∣ n then (1:ℝ) else 0) / (n : ℝ)) =
      ∑ n ∈ T, 1 / (n : ℝ) := by simp [T, Finset.sum_filter, ite_div]
  rw [heq]
  rcases S.eq_empty_or_nonempty with hS | hS
  · simp [T, hS]
    positivity
  let m := S.min' hS
  have hm : m ∈ S := S.min'_mem _
  have hmpos := h.positive m hm
  have hcard : T.card ≤ D * m / d := by
    have hsub : Set.MapsTo (fun n : ℕ => n / d) (T : Set ℕ)
        (Finset.Icc 1 (D * m / d)) := by
      intro n hn
      obtain ⟨hn',hdn⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (h.positive n hn') hdn) hd,
        Nat.div_le_div_right (h.ratio n hn' m hm)⟩
    have hinj : Set.InjOn (fun n : ℕ => n / d) (T : Set ℕ) := by
      intro n hn n' hn' he
      have hh := congrArg (fun m : ℕ => d*m) he
      change d * (n / d) = d * (n' / d) at hh
      rwa [Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2,
        Nat.mul_div_cancel' (Finset.mem_filter.mp hn').2] at hh
    simpa using Finset.card_le_card_of_injOn (fun n : ℕ => n / d) hsub hinj
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hmpos
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  calc
    _ ≤ ∑ _n ∈ T, 1 / (m:ℝ) := by
      refine Finset.sum_le_sum fun n hn => one_div_le_one_div_of_le hm' ?_
      exact_mod_cast S.min'_le n (Finset.mem_filter.mp hn).1
    _ = (T.card : ℝ) / (m:ℝ) := by simp [div_eq_mul_inv]
    _ ≤ _ := by
      rw [div_le_div_iff₀ hm' hd']
      exact_mod_cast (Nat.le_div_iff_mul_le hd).mp hcard

theorem harmonic : ∑ n ∈ S, 1 / (n:ℝ) ≤ (D:ℝ) := by
  simpa using h.multiples (d := 1) Nat.one_pos

private theorem pair_marks {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) :
    (∑ n ∈ S, (if p ∣ n then (1:ℝ) else 0) * (if q ∣ n then (1:ℝ) else 0) / (n:ℝ)) ≤
      (D:ℝ) * (1 / (p:ℝ)) * (1 / (q:ℝ)) +
        (if p = q then (D:ℝ) * (1 / (p:ℝ)) else 0) := by
  by_cases hne : p = q
  · subst q
    have hpos : 0 ≤ (D:ℝ) * (1 / (p:ℝ)) * (1 / (p:ℝ)) := by positivity
    calc
      _ = ∑ n ∈ S, (if p ∣ n then (1:ℝ) else 0) / (n:ℝ) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        split <;> simp
      _ ≤ (D:ℝ) / (p:ℝ) := h.multiples hp.pos
      _ ≤ _ := by
        simp only [ite_true, mul_one_div] at hpos ⊢
        exact le_add_of_nonneg_left hpos
  · have hc := (Nat.coprime_primes hp hq).2 hne
    calc
      _ = ∑ n ∈ S, (if p*q ∣ n then (1:ℝ) else 0) / (n:ℝ) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        have hiff : p*q ∣ n ↔ p ∣ n ∧ q ∣ n :=
          ⟨fun hh => ⟨(dvd_mul_right _ _).trans hh, (dvd_mul_left _ _).trans hh⟩,
            fun hh => hc.mul_dvd_of_dvd_of_dvd hh.1 hh.2⟩
        by_cases hp' : p ∣ n <;> by_cases hq' : q ∣ n <;> simp [hiff, hp', hq']
      _ ≤ (D:ℝ) / ((p*q:ℕ):ℝ) := h.multiples (Nat.mul_pos hp.pos hq.pos)
      _ = _ := by simp only [Nat.cast_mul, div_mul_eq_div_div, ite_eq_right hne, add_zero, mul_one_div]

/-- Both prime-square coincidences and distinct-prime terms are included. -/
theorem second_moment {Q : Finset ℕ} (hq : ∀ q ∈ Q, Nat.Prime q) :
    ∑ n ∈ S, mark Q n ^ 2 / (n:ℝ) ≤
      (mass Q)⁻¹ ^ 2 * ((D:ℝ) * mass Q * mass Q + (D:ℝ) * mass Q) := by
  let f (p n : ℕ) := if p ∣ n then (1:ℝ) else 0
  have hexp (n : ℕ) : mark Q n ^ 2 / (n:ℝ) =
      (mass Q)⁻¹ ^ 2 * (∑ p ∈ Q, ∑ q ∈ Q, f p n * f q n / (n:ℝ)) := by
    unfold mark f
    rw [mul_pow, sq (∑ p ∈ Q, _), Finset.sum_mul_sum, mul_div_assoc]
    simp only [Finset.sum_div]
  simp_rw [hexp]
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  calc
    _ = ∑ p ∈ Q, ∑ q ∈ Q, ∑ n ∈ S, f p n * f q n / (n:ℝ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
    _ ≤ ∑ p ∈ Q, ∑ q ∈ Q, ((D:ℝ) * (1 / (p:ℝ)) * (1 / (q:ℝ)) +
          (if p = q then (D:ℝ) * (1 / (p:ℝ)) else 0)) := by
      exact Finset.sum_le_sum fun p hp =>
        Finset.sum_le_sum fun q hq' => h.pair_marks (hq p hp) (hq q hq')
    _ = _ := by
      simp only [Finset.sum_add_distrib]
      congr 1
      · unfold mass
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum, Finset.sum_mul]
      · unfold mass
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun p hp => by simp [hp]

theorem mark_sq_le {Q : Finset ℕ} (hq : ∀ q ∈ Q, Nat.Prime q) (hm : 2 ≤ mass Q) :
    ∑ n ∈ S, mark Q n ^ 2 / (n:ℝ) ≤ (D:ℝ) * (3/2) := by
  have hpos : 0 < mass Q := by linarith
  refine le_trans (h.second_moment hq) ?_
  rw [inv_pow, ← div_eq_inv_mul, div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hm
    (show 0 ≤ (D:ℝ) * mass Q by positivity)]

end Window

namespace Harmonic

/-- A positive finite window can be used for all sums involving this test. -/
def Supported (a : ℕ → ℂ) (D : ℕ) : Prop :=
  ∃ S : Finset ℕ, Window S D ∧ ∀ n, n ∉ S → a n = 0

theorem finite_of_supported {a : ℕ → ℂ} {D : ℕ} (ha : Supported a D) :
    HasFiniteSupport a := by
  obtain ⟨S,_,hs⟩ := ha
  exact Set.Finite.subset S.finite_toSet fun n hn => by_contra fun hu => hn (hs n hu)

theorem size_eq_sum {a : ℕ → ℂ} {S : Finset ℕ} (ha : ∀ n, n ∉ S → a n = 0) :
    size a ^ 2 = ∑ n ∈ S, term a a n := by
  rw [size_sq, cross]
  exact tsum_eq_sum fun n hn => by simp [term, ha n hn]

theorem size_le_four {a : ℕ → ℂ} (ha : Supported a 16) (hu : ∀ n, ‖a n‖ ≤ 1) :
    size a ≤ 4 := by
  obtain ⟨S,h,hs⟩ := ha
  have he : size a ^ 2 ≤ 16 := by
    rw [size_eq_sum hs]
    refine le_trans (Finset.sum_le_sum (g := fun n : ℕ => 1 / (n:ℝ)) ?_) ?_
    · intro n _
      rw [term, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
      exact div_le_div_of_nonneg_right (pow_le_one₀ (norm_nonneg _) (hu n)) (Nat.cast_nonneg _)
    · simpa using h.harmonic
  nlinarith

/-- Harmonic Cauchy–Schwarz on any finite support of the second input. -/
theorem pairing_sq_le (f : ℕ → ℂ) {a : ℕ → ℂ} {S : Finset ℕ} (ha : ∀ n, n ∉ S → a n = 0) :
    pairing f a ^ 2 ≤ (∑ n ∈ S, ‖f n‖ ^ 2 / (n:ℝ)) * size a ^ 2 := by
  rw [pairing, tsum_eq_sum (s := S) (fun n hn => by simp [ha n hn]), size_eq_sum ha]
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S (fun _ _ => by positivity)
    (fun n _ => term_nonneg _ n) ?_
  intro n _
  rw [term, div_pow, div_mul_div_comm, sq (n:ℝ)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, ← mul_pow,
    ← Complex.norm_conj (a n), ← norm_mul, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2

variable {rowTag : ℕ} [σ₀ : ArrayChowla.Signal rowTag]

/-- The endpoint estimate at level zero on support radius at most three. -/
theorem low {P Q : Finset ℕ} (hq : ∀ q ∈ Q, Nat.Prime q) (hm : 2 ≤ mass Q)
    {a : ℕ → ℂ} (ha : Supported a 64) :
    pairing (F P (mark Q) 0) a ≤ 10 * size a := by
  obtain ⟨S,h,hs⟩ := ha
  have he : (∑ n ∈ S, ‖F P (mark Q) 0 n‖ ^ 2 / (n:ℝ)) ≤ 100 := by
    calc
      _ ≤ ∑ n ∈ S, mark Q n ^ 2 / (n:ℝ) := by
        refine Finset.sum_le_sum fun n _ => div_le_div_of_nonneg_right ?_ (by positivity)
        rw [F_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
        exact mul_le_of_le_one_left (sq_nonneg _)
          (pow_le_one₀ (norm_nonneg _) (signalAt_bound _))
      _ ≤ _ := by
        have h₂ := h.mark_sq_le hq hm
        norm_num at h₂
        linarith
  have hh := (pairing_sq_le (F P (mark Q) 0) hs).trans
    (mul_le_mul_of_nonneg_right he (sq_nonneg _))
  by_contra! hb
  have hpos : 0 ≤ 10 * size a := mul_nonneg (by norm_num) (size_nonneg _)
  nlinarith only [hh, mul_pos (sub_pos.mpr hb) (add_pos_of_pos_of_nonneg (hpos.trans_lt hb) hpos)]

end Harmonic
end ArrayChowla.Levels
end
end

-- Chowla.Levels.Windows
/-! # Support windows for the harmonic walk

At center y and radius r the support is in [y / 2^r, y * 2^r].
The centers include the base case j=0 and coincide with Z B^(j-1).
-/

-- A different signal can be used at each outer scale. A global instance
-- would identify those choices and make uniformity impossible to state.
noncomputable section
noncomputable section

namespace ArrayChowla.Levels.Harmonic


def InWindow (y r : ℝ) (a : ℕ → ℂ) : Prop :=
  ∀ n : ℕ, a n ≠ 0 → y ≤ (n:ℝ) * (2:ℝ) ^ r ∧ (n:ℝ) ≤ y * (2:ℝ) ^ r

namespace InWindow

variable {y r r' : ℝ} {a b : ℕ → ℂ}

theorem finite (h : InWindow y r a) : Function.HasFiniteSupport a := by
  refine Set.Finite.subset (Finset.Iic ⌈y * (2:ℝ) ^ r⌉₊).finite_toSet fun n hn => ?_
  apply Finset.mem_Iic.mpr
  exact_mod_cast ((h n hn).2.trans (Nat.le_ceil _))

theorem supported (h : InWindow y r a) (hy : 0 < y) {m : ℕ}
    (hm : (2:ℝ) ^ r ≤ (m:ℝ)) : Supported a (m ^ 2) := by
  classical
  let S := (show (Function.support a).Finite from h.finite).toFinset
  have hs (n : ℕ) : n ∈ S ↔ a n ≠ 0 := by simp [S]
  refine ⟨S, ⟨?_,?_⟩, ?_⟩
  · intro n hn
    have hl := (h n ((hs n).mp hn)).1
    by_contra! hzero
    have hn' : n = 0 := by omega
    simp [hn'] at hl
    exact (not_le.mpr hy) hl
  · intro n hn k hk
    have hr : (n:ℝ) ≤ (k:ℝ) * ((m:ℝ) ^ 2) := by
      calc
        _ ≤ y * (2:ℝ) ^ r := (h n ((hs n).mp hn)).2
        _ ≤ ((k:ℝ) * (2:ℝ) ^ r) * (2:ℝ) ^ r :=
          mul_le_mul_of_nonneg_right (h k ((hs k).mp hk)).1 (by positivity)
        _ = (k:ℝ) * ((2:ℝ) ^ r) ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hm _) (by positivity)
    rw [mul_comm]
    exact_mod_cast hr
  · intro n hn
    exact of_not_not (fun hne => hn ((hs n).mpr hne))

theorem supported16 (h : InWindow y 2 a) (hy : 0 < y) : Supported a 16 := by
  simpa using h.supported hy (m := 4) (by norm_num)

theorem supported64 (h : InWindow y r a) (hy : 0 < y) (hr : r ≤ 3) : Supported a 64 := by
  have he : (2:ℝ) ^ r ≤ (8:ℕ) := by
    apply le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hr)
    norm_num
  simpa using h.supported hy he

theorem mono (h : InWindow y r a) (hy : 0 < y) (hr : r ≤ r') : InWindow y r' a := by
  intro n hn
  have he := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hr
  exact ⟨(h n hn).1.trans (mul_le_mul_of_nonneg_left he (by positivity)),
    (h n hn).2.trans (mul_le_mul_of_nonneg_left he hy.le)⟩

theorem scale (h : InWindow y r a) (t : ℝ) : InWindow y r (t • a) := by
  intro n hn
  apply h n
  intro hz
  exact hn (by simp [hz])

theorem sub (ha : InWindow y r a) (hb : InWindow y r b) : InWindow y r (a-b) := by
  intro n hn
  by_cases h : a n = 0
  · exact hb n (fun hb => hn (by simp [h,hb]))
  · exact ha n h

/-- The support cost of lowering is precisely one band width. -/
theorem lower {rowTag : ℕ} [σ₀ : Signal rowTag] {P : Finset ℕ} {z ξ : ℝ} (h : InWindow z r a)
    (hp : ∀ p ∈ P, Nat.Prime p)
    (hcent : ∀ p ∈ P, z ≤ (p:ℝ) * y ∧ (p:ℝ) * y ≤ z * (2:ℝ) ^ ξ)
    (hy : 0 < y) (hξ : 0 ≤ ξ) : InWindow y (r+ξ) (Band.U P a) := by
  intro n hn
  have hhit : ∃ p ∈ P, a (p*n) ≠ 0 := by
    by_contra! hm
    apply hn
    exact Finset.sum_eq_zero fun p hmem => by rw [hm p hmem, smul_zero, smul_zero]
  obtain ⟨p,hmem,ha⟩ := hhit
  have hp₀ : 0 < (p:ℝ) := by exact_mod_cast (hp p hmem).pos
  obtain ⟨hl,hu⟩ := h _ ha
  rw [Nat.cast_mul] at hl hu
  rw [Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  constructor
  · apply le_of_mul_le_mul_left _ hp₀
    calc
      _ ≤ z * (2:ℝ) ^ ξ := (hcent p hmem).2
      _ ≤ ((p:ℝ) * n * (2:ℝ) ^ r) * (2:ℝ) ^ ξ :=
        mul_le_mul_of_nonneg_right hl (by positivity)
      _ = _ := by ring
  · apply le_of_mul_le_mul_left _ hp₀
    calc
      _ ≤ z * (2:ℝ) ^ r := hu
      _ ≤ (p:ℝ) * y * (2:ℝ) ^ r := mul_le_mul_of_nonneg_right (hcent p hmem).1 (by positivity)
      _ ≤ (p:ℝ) * y * (2:ℝ) ^ r * (2:ℝ) ^ ξ :=
        le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (by norm_num) hξ)
      _ = _ := by ring

end InWindow

/-- The center at level one is Z and B is the lower edge of the narrow band. -/
def center (Z B : ℝ) (j : ℕ) : ℝ := Z / B * B ^ j

theorem center_pos {Z B : ℝ} (hZ : 0 < Z) (hB : 0 < B) (j : ℕ) :
    0 < center Z B j := by unfold center; positivity

theorem center_succ {Z B : ℝ} (hB : 0 < B) (j : ℕ) :
    center Z B (j+1) = Z * B ^ j := by
  rw [center, pow_succ]
  field_simp

theorem center_shift (Z B : ℝ) (j : ℕ) :
    center Z B (j+1) = B * center Z B j := by
  rw [center, center, pow_succ]
  ring

/-- Cost is allowed to depend on the level through the aligned block length. -/
abbrev Cost := ℕ → ℝ → (ℕ → ℂ) → Prop

/-- Required closure of the block costs. The lowering bound is the
three-block splitting bound. No support hypotheses occur here. -/
structure CostRules {rowTag : ℕ} [σ₀ : Signal rowTag] (cost : Cost) (P : Finset ℕ) : Prop where
  mono {j : ℕ} {k k' : ℝ} {a : ℕ → ℂ} : cost j k a → k ≤ k' → cost j k' a
  scale {j : ℕ} {k t : ℝ} {a : ℕ → ℂ} :
    cost j k a → 0 ≤ t → cost j (t*k) (t • a)
  sub {j : ℕ} {k l : ℝ} {a b : ℕ → ℂ} :
    cost j k a → cost j l b → cost j (k+l) (a-b)
  lower {j : ℕ} {k : ℝ} {a : ℕ → ℂ} : cost (j+1) k a → cost j (3*k) (Band.U P a)
  unit {a : ℕ → ℂ} : cost 1 1 a → ∀ n, ‖a n‖ ≤ 1

def tests (cost : Cost) (Z B : ℝ) : Tests :=
  fun j r k a => InWindow (center Z B j) r a ∧ cost j k a

theorem CostRules.closed {rowTag : ℕ} [σ₀ : Signal rowTag] {cost : Cost} {P : Finset ℕ} {Z B ξ : ℝ} (H : CostRules cost P)
    (hZ : 0 < Z) (hB : 0 < B) (hξ : 0 ≤ ξ) (hp : ∀ p ∈ P, Nat.Prime p)
    (hband : ∀ p ∈ P, B ≤ (p:ℝ) ∧ (p:ℝ) ≤ B * (2:ℝ) ^ ξ) :
    Closed (tests cost Z B) P ξ where
  finite ha := ha.1.finite
  weaken ha hr hk := ⟨ha.1.mono (center_pos hZ hB _) hr, H.mono ha.2 hk⟩
  scale ha ht := ⟨ha.1.scale _, H.scale ha.2 ht⟩
  sub ha hb := ⟨ha.1.sub hb.1, H.sub ha.2 hb.2⟩
  lower := by
    intro j r k a ha
    have hc := center_pos hZ hB j
    refine ⟨ha.1.lower hp ?_ hc hξ, H.lower ha.2⟩
    intro p hmem
    rw [center_shift]
    refine ⟨mul_le_mul_of_nonneg_right (hband p hmem).1 hc.le, ?_⟩
    calc
      _ ≤ B * (2:ℝ) ^ ξ * center Z B j :=
        mul_le_mul_of_nonneg_right (hband p hmem).2 hc.le
      _ = _ := by ring

end ArrayChowla.Levels.Harmonic
end
end

-- Chowla.Levels.Blocks
/-! # Aligned wave costs and lowering across different block sizes

A dilation by p maps a block of length h into at most m+1 blocks of
length H whenever p h ≤ m H. The estimate applies to either band of the
earlier ladder, without any divisibility condition on the two lengths.
-/

-- A different signal can be used at each outer scale. A global instance
-- would identify those choices and make uniformity impossible to state.
noncomputable section
noncomputable section

namespace ArrayChowla.Levels


open scoped ComplexConjugate

/-- Phase-weighted sum of prime restrictions for any collection of weights. -/
def lowerAverage {rowTag : ℕ} [σ₀ : Signal rowTag] (P : Finset ℕ) (w : ℕ → ℝ) (a : Word) : Word :=
  ∑ p ∈ P, (w p) • (conj (rot p) • dilate p a)

theorem lowerAverage_apply {rowTag : ℕ} [σ₀ : Signal rowTag] (P : Finset ℕ) (w : ℕ → ℝ) (a : Word) (n : ℕ) :
    lowerAverage P w a n = ∑ p ∈ P, w p • (conj (rot p) • a (p*n)) := by
  simp [lowerAverage, Finset.sum_apply, dilate]

theorem lowerAverage_band {rowTag : ℕ} [σ₀ : Signal rowTag] (P : Finset ℕ) (a : Word) :
    lowerAverage P (Band.weight P) a = Band.U P a := by
  funext n
  rw [lowerAverage_apply, Band.U_eq]

namespace Waves

/-- A word has cost K on aligned H-blocks when each block, cut out
separately, is a K-scaled convex-hull word. -/
structure Aligned (W : Waves) (H : ℕ) (K : ℝ) (a : Word) : Prop where
  nonneg : 0 ≤ K
  at_zero : a 0 = 0
  read (i : ℕ) : W.Scaled K (cut (i*H) ((i+1)*H) a)

namespace Aligned

variable {W : Waves} {H h : ℕ} {K L : ℝ} {a b : Word}

theorem zero (W : Waves) (H : ℕ) : W.Aligned H 0 0 where
  nonneg := le_rfl
  at_zero := rfl
  read i := (Scaled.zero W 0).restrict (i*H) ((i+1)*H)

theorem mono (ha : W.Aligned H K a) (hkl : K ≤ L) : W.Aligned H L a where
  nonneg := ha.nonneg.trans hkl
  at_zero := ha.at_zero
  read i := (ha.read i).mono ha.nonneg hkl

theorem rotate (ha : W.Aligned H K a) {z : ℂ} (hz : ‖z‖ = 1) :
    W.Aligned H K (z • a) where
  nonneg := ha.nonneg
  at_zero := by simp [ha.at_zero]
  read i := by rw [cut_rotate]; exact (ha.read i).rotate hz

theorem neg (ha : W.Aligned H K a) : W.Aligned H K (-a) where
  nonneg := ha.nonneg
  at_zero := by simp [ha.at_zero]
  read i := by rw [cut_neg]; exact (ha.read i).neg

theorem scale (ha : W.Aligned H K a) {t : ℝ} (ht : 0 ≤ t) : W.Aligned H (t*K) (t • a) where
  nonneg := mul_nonneg ht ha.nonneg
  at_zero := by simp [ha.at_zero]
  read i := by rw [cut_smul]; exact (ha.read i).scale t

theorem add (ha : W.Aligned H K a) (hb : W.Aligned H L b) : W.Aligned H (K+L) (a+b) where
  nonneg := add_nonneg ha.nonneg hb.nonneg
  at_zero := by simp [ha.at_zero,hb.at_zero]
  read i := by
    rw [cut_add]
    exact (ha.read i).add (hb.read i) ha.nonneg hb.nonneg

theorem sub (ha : W.Aligned H K a) (hb : W.Aligned H L b) : W.Aligned H (K+L) (a-b) := by
  rw [sub_eq_add_neg]
  exact ha.add hb.neg

theorem sum {ι : Type*} (s : Finset ι) {w : ι → ℝ} {v : ι → Word}
    (hv : ∀ i ∈ s, W.Aligned H (w i) (v i)) :
    W.Aligned H (∑ i ∈ s, w i) (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero W H
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (hv i (Finset.mem_insert_self ..)).add
      (ih fun j hj => hv j (Finset.mem_insert_of_mem hj))

/-- Pointwise control uses the unique aligned block at a positive integer. -/
theorem bound (ha : W.Aligned H K a) (hH : 0 < H) (n : ℕ) : ‖a n‖ ≤ K := by
  cases n with
  | zero => simpa [ha.at_zero] using ha.nonneg
  | succ n =>
    have hl : n / H * H < n+1 := Nat.lt_succ_of_le (Nat.div_mul_le_self n H)
    have hu : n+1 ≤ (n/H+1)*H := by
      rw [Nat.add_mul, one_mul]
      exact Nat.lt_div_mul_add hH
    simpa only [cut, ite_eq_left (And.intro hl hu)] using
      (ha.read (n/H)).bound ha.nonneg (n+1)

/-- Read several consecutive upper blocks as one word of the summed cost. -/
theorem cover (ha : W.Aligned H K a) (i m : ℕ) :
    W.Scaled ((m:ℝ)*K) (cut (i*H) ((i+m)*H) a) := by
  induction m with
  | zero =>
    have hz : cut (i*H) (i*H) a = 0 := by
      funext n
      simp [cut]
    rw [Nat.add_zero, hz]
    exact Scaled.zero _ _
  | succ m ih =>
    have h₁ := Nat.mul_le_mul_right H (Nat.le_add_right i m)
    have h₂ := Nat.mul_le_mul_right H (Nat.le_succ (i+m))
    rw [← Nat.add_assoc, cut_split h₁ h₂, Nat.cast_succ, add_mul, one_mul]
    exact ih.add (ha.read (i+m)) (mul_nonneg (by positivity) ha.nonneg) ha.nonneg

/-- A single dilation. Neither block length has to divide the other. -/
theorem dilation (ha : W.Aligned H K a) (hH : 0 < H) {p m : ℕ}
    (hp : 0 < p) (hsize : p*h ≤ m*H) :
    W.Aligned h (((m+1 : ℕ):ℝ)*K) (dilate p a) := by
  refine ⟨mul_nonneg (by positivity) ha.nonneg, ?_, ?_⟩
  · simp [dilate, ha.at_zero]
  intro i
  let j := p * (i*h) / H
  have hl : j*H ≤ p * (i*h) := Nat.div_mul_le_self _ _
  have hu : p * (i*h) < j*H + H := Nat.lt_div_mul_add hH
  have he : cut (i*h) ((i+1)*h) (dilate p a) =
      cut (i*h) ((i+1)*h) (dilate p (cut (j*H) ((j+(m+1))*H) a)) := by
    funext n
    by_cases hn : i*h < n ∧ n ≤ (i+1)*h
    · have hlo : j*H < p*n := lt_of_le_of_lt hl (Nat.mul_lt_mul_of_pos_left hn.1 hp)
      have hhi : p*n ≤ (j+(m+1))*H := by
        have h₁ := Nat.mul_le_mul_left p hn.2
        rw [Nat.add_mul i 1, one_mul, Nat.mul_add] at h₁
        rw [Nat.add_mul, Nat.add_mul, one_mul]
        omega
      simp only [cut, dilate, ite_eq_left hn, ite_eq_left (And.intro hlo hhi)]
    · simp only [cut, ite_eq_right hn]
  rw [he]
  exact ((ha.cover j (m+1)).dilate_mem hp).restrict _ _

/-- The bound for all convex averages of dilations in the ladder. -/
theorem lower {rowTag : ℕ} [σ₀ : Signal rowTag] (ha : W.Aligned H K a) (hH : 0 < H) {P : Finset ℕ} {m : ℕ}
    {w : ℕ → ℝ} (hw : ∀ p ∈ P, 0 ≤ w p) (hm : ∑ p ∈ P, w p = 1)
    (hp : ∀ p ∈ P, 0 < p ∧ p*h ≤ m*H) :
    W.Aligned h (((m+1 : ℕ):ℝ)*K) (lowerAverage P w a) := by
  have hsum : ∑ p ∈ P, w p * (((m+1 : ℕ):ℝ)*K) = (((m+1 : ℕ):ℝ)*K) := by
    rw [← Finset.sum_mul, hm, one_mul]
  have hb (p : ℕ) (hmem : p ∈ P) :
      W.Aligned h (w p * (((m+1 : ℕ):ℝ)*K)) (w p • (conj (rot p) • dilate p a)) :=
    ((ha.dilation hH (hp p hmem).1 (hp p hmem).2).rotate (by simp)).scale (hw p hmem)
  exact hsum ▸ sum P hb

theorem lower_three {rowTag : ℕ} [σ₀ : Signal rowTag] (ha : W.Aligned H K a) (hH : 0 < H) {P : Finset ℕ}
    {w : ℕ → ℝ} (hw : ∀ p ∈ P, 0 ≤ w p) (hm : ∑ p ∈ P, w p = 1)
    (hp : ∀ p ∈ P, 0 < p ∧ p*h ≤ 2*H) :
    W.Aligned h (3*K) (lowerAverage P w a) := by
  simpa using ha.lower hH hw hm hp

theorem lower_two {rowTag : ℕ} [σ₀ : Signal rowTag] (ha : W.Aligned H K a) (hH : 0 < H) {P : Finset ℕ}
    {w : ℕ → ℝ} (hw : ∀ p ∈ P, 0 ≤ w p) (hm : ∑ p ∈ P, w p = 1)
    (hp : ∀ p ∈ P, 0 < p ∧ p*h ≤ H) :
    W.Aligned h (2*K) (lowerAverage P w a) := by
  have hp' : ∀ p ∈ P, 0 < p ∧ p*h ≤ 1*H := by simpa using hp
  simpa using ha.lower hH hw hm hp'

end Aligned

/-- Cost at level zero has no block restriction. Level j+1 uses length H B^j. -/
def levelCost (W : Waves) (H B : ℕ) : Harmonic.Cost
  | 0, k, _ => 0 ≤ k
  | j+1, k, a => W.Aligned (H * B ^ j) k a

theorem levelCost_rules {rowTag : ℕ} [σ₀ : Signal rowTag] (W : Waves) {H B : ℕ} (hH : 0 < H) (hB : 0 < B) {P : Finset ℕ}
    (hp : ∀ p ∈ P, Nat.Prime p) (hP : P.Nonempty) (hband : ∀ p ∈ P, p ≤ 2*B) :
    Harmonic.CostRules (W.levelCost H B) P where
  mono := by
    intro j k k' a ha hk
    cases j with
    | zero => exact le_trans ha hk
    | succ j => exact Aligned.mono ha hk
  scale := by
    intro j k t a ha ht
    cases j with
    | zero => exact mul_nonneg ht ha
    | succ j => exact Aligned.scale ha ht
  sub := by
    intro j k l a b ha hb
    cases j with
    | zero => exact add_nonneg ha hb
    | succ j => exact Aligned.sub ha hb
  lower := by
    intro j k a ha
    cases j with
    | zero =>
      have hk : 0 ≤ k := Aligned.nonneg ha
      exact mul_nonneg (by norm_num) hk
    | succ j =>
      rw [← lowerAverage_band]
      have hc (p : ℕ) (hmem : p ∈ P) :
          0 < p ∧ p*(H * B ^ j) ≤ 2 * (H * B ^ (j+1)) := by
        refine ⟨(hp p hmem).pos, ?_⟩
        apply le_trans (Nat.mul_le_mul_right (H * B ^ j) (hband p hmem))
        rw [pow_succ]
        exact le_of_eq (by ring)
      exact Aligned.lower_three ha (by positivity) (fun p _ => Band.weight_nonneg P p)
        (Band.sum_weight hp hP) hc
  unit := by
    intro a ha
    have hu : W.Aligned H 1 a := by simpa only [levelCost, pow_zero, mul_one] using ha
    exact hu.bound hH

end Waves
end ArrayChowla.Levels
end
end

-- Chowla.Levels.Abel
/-! # Finite summation by parts and estimates on an individual block -/

noncomputable section
noncomputable section

open scoped ComplexConjugate

namespace ArrayChowla.Levels

def corr (f a : Word) (s : Finset ℕ) : ℂ :=
  ∑ n ∈ s, f n * conj (a n)

theorem corr_add (f a b : Word) (s : Finset ℕ) :
    corr f (a+b) s = corr f a s + corr f b s := by
  simp [corr, mul_add, Finset.sum_add_distrib]

theorem corr_smul (f a : Word) (s : Finset ℕ) (t : ℝ) :
    corr f (t • a) s = t • corr f a s := by
  simp only [corr, Pi.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem continuous_corr (f : Word) (s : Finset ℕ) :
    Continuous (fun a : Word => corr f a s) := by
  unfold corr
  apply continuous_finsetSum
  intro n _
  fun_prop

theorem Waves.Scaled.corr_le {W : Waves} {a : Word} {k M : ℝ} (ha : W.Scaled k a)
    (hk : 0 ≤ k) {f : Word} {s : Finset ℕ}
    (h : ∀ x ∈ W.atoms, ‖corr f x s‖ ≤ M) :
    ‖corr f a s‖ ≤ k*M := by
  let C := {x : Word | ‖corr f x s‖ ≤ M}
  have hs : W.atoms ⊆ C := fun x hx => h x hx
  have hc : IsClosed C := isClosed_le (continuous_corr f s).norm continuous_const
  have hv : Convex ℝ C := by
    intro x hx y hy u v hu hv huv
    change ‖corr f x s‖ ≤ M at hx
    change ‖corr f y s‖ ≤ M at hy
    change ‖corr f (u • x + v • y) s‖ ≤ M
    rw [corr_add, corr_smul, corr_smul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hu, Real.norm_of_nonneg hv]
    linarith [mul_le_mul_of_nonneg_left hx hu, mul_le_mul_of_nonneg_left hy hv,
      congrArg (fun t : ℝ => t * M) huv]
  obtain ⟨x,hx,rfl⟩ := ha
  have hh : ‖corr f x s‖ ≤ M := closedConvexHull_min hs hv hc hx
  rw [corr_smul, norm_smul, Real.norm_of_nonneg hk]
  exact mul_le_mul_of_nonneg_left hh hk

namespace Harmonic

private theorem sum_Ioc_succ (f : Word) {l r : ℕ} (hle : l ≤ r) :
    ∑ n ∈ Finset.Ioc l (r+1), f n = ∑ n ∈ Finset.Ioc l r, f n + f (r+1) := by
  have hs : Finset.Ioc l (r+1) = insert (r+1) (Finset.Ioc l r) := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_insert]
    omega
  rw [hs, Finset.sum_insert (by simp), add_comm]

/-- A decreasing nonnegative weight costs only its initial value in a
uniform estimate for all initial segment sums. -/
theorem summation_by_parts {f : Word} {l r : ℕ} {M : ℝ} {w : ℕ → ℝ}
    (hl : l ≤ r) (hw : ∀ n, l < n → 0 ≤ w n ∧ w (n+1) ≤ w n)
    (h : ∀ j, l ≤ j → j ≤ r → ‖∑ n ∈ Finset.Ioc l j, f n‖ ≤ M) :
    ‖∑ n ∈ Finset.Ioc l r, w n • f n‖ ≤ w (l+1) * M := by
  let S (j : ℕ) := ∑ n ∈ Finset.Ioc l j, f n
  let T (j : ℕ) := ∑ n ∈ Finset.Ioc l j, w n • f n
  have hd (j : ℕ) (hle : l ≤ j) (hje : j ≤ r) :
      ‖T j - w (j+1) • S j‖ ≤ (w (l+1) - w (j+1)) * M := by
    induction j, hle using Nat.le_induction with
    | base => simp [S,T]
    | succ j hle ih =>
      have h₁ : S (j+1) = S j + f (j+1) := sum_Ioc_succ f hle
      have h₂ : T (j+1) = T j + w (j+1) • f (j+1) :=
        sum_Ioc_succ (fun n => w n • f n) hle
      have h₄ := h (j+1) (by omega) hje
      have he : T (j+1) - w (j+1+1) • S (j+1) =
          (T j - w (j+1) • S j) + (w (j+1) - w (j+1+1)) • S (j+1) := by
        rw [h₁,h₂,sub_smul,smul_add,smul_add]
        abel
      rw [he]
      have hp := sub_nonneg.mpr (hw (j+1) (by omega)).2
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg hp]
      have hi := ih (by omega)
      have hv : ‖S (j+1)‖ ≤ M := h₄
      linarith [mul_le_mul_of_nonneg_left hv hp]
  change ‖T r‖ ≤ _
  have hb : ‖S r‖ ≤ M := h r hl le_rfl
  have hp := (hw (r+1) (by omega)).1
  have ht := norm_add_le (T r - w (r+1) • S r) (w (r+1) • S r)
  rw [sub_add_cancel, norm_smul, Real.norm_of_nonneg hp] at ht
  linarith [hd r hl le_rfl, mul_le_mul_of_nonneg_left hb hp]

theorem harmonic_sum_le {f : Word} {l r : ℕ} {M : ℝ}
    (hl : l ≤ r) (h : ∀ j, l ≤ j → j ≤ r → ‖∑ n ∈ Finset.Ioc l j, f n‖ ≤ M) :
    ‖∑ n ∈ Finset.Ioc l r, f n / (n:ℂ)‖ ≤ (↑(l+1):ℝ)⁻¹ * M := by
  have hw (n : ℕ) (hn : l < n) : 0 ≤ (n:ℝ)⁻¹ ∧ (↑(n+1):ℝ)⁻¹ ≤ (n:ℝ)⁻¹ := by
    have hpos : 0 < n := by omega
    refine ⟨by positivity, ?_⟩
    have hle : (n:ℝ) ≤ (↑(n+1):ℝ) := by exact_mod_cast Nat.le_succ n
    simpa only [one_div] using one_div_le_one_div_of_le (by positivity : 0 < (n:ℝ)) hle
  simpa only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast, div_eq_mul_inv,
    mul_comm] using summation_by_parts (w := fun n => (n:ℝ)⁻¹) hl hw h

end Harmonic
end ArrayChowla.Levels
end
end

-- Chowla.Levels.Application
/-! # Finite walk on the ordered-prime sequence

The two analytic inputs are the raising estimate for the wave class and
the high-level estimate on the marked sequence. Theorem LocalEstimates.initial
then excludes the starting pairing at level one. The geometry of the support,
harmonic Cauchy–Schwarz at the lower endpoint, all norm and recurrence
identities, and the walk are proved inside the reduction.
-/

-- A different signal can be used at each outer scale. A global instance
-- would identify those choices and make uniformity impossible to state.
noncomputable section
noncomputable section
open Function
open scoped ComplexConjugate

namespace ArrayChowla.Levels.Harmonic

open Band

theorem re_ip (a : ℕ → ℂ) {b : ℕ → ℂ} (hb : HasFiniteSupport b) :
    (ip a b).re = cross a b := by
  classical
  let S := (show (support b).Finite from hb).toFinset
  have hs (n : ℕ) (hn : n ∉ S) : b n = 0 := by simpa [S] using hn
  rw [ip, tsum_eq_sum (s := S) (fun n hn => by simp [hs n hn]),
    Complex.re_sum, cross, tsum_eq_sum (s := S) (fun n hn => by simp [term, hs n hn])]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← Complex.ofReal_natCast, Complex.div_ofReal_re]
  simp [term, Complex.mul_re]

theorem cross_diff_le (a : ℕ → ℂ) {b : ℕ → ℂ} (hb : HasFiniteSupport b) (v : ℝ) :
    |cross a b - v| ≤ ‖ip a b - (v : ℂ)‖ := by
  simpa only [Complex.sub_re, Complex.ofReal_re, re_ip _ hb] using
    Complex.abs_re_le_norm (ip a b - (v : ℂ))

variable {rowTag : ℕ} [σ₀ : Signal rowTag]

/-- Prime and support parameters. The first band is P and Q is the
independently marked exterior range, which may be a union of many bands. -/
structure Ranges (P Q : Finset ℕ) (Z B δ : ℝ) : Prop where
  acts : Acts P
  first : ∀ p ∈ P, Nat.Prime p
  second : ∀ q ∈ Q, Nat.Prime q
  disjoint : Disjoint P Q
  mass_second : 2 ≤ mass Q
  center_pos : 0 < Z
  band_pos : 0 < B
  narrow : ∀ p ∈ P, B ≤ (p:ℝ) ∧ (p:ℝ) ≤ B * (2:ℝ) ^ (δ^10)

/-- The A.5 comparison in its sum-of-errors form and the consequence of
A.16 on aligned tests with harmonic weights. Neither estimate asserts a
gain, a contraction, or a bound on intermediate pairings. -/
structure LocalEstimates (cost : Cost) (P Q : Finset ℕ) (J : ℕ) (Z B δ z R C : ℝ) : Prop where
  raise {j : ℕ} {r k : ℝ} {a : ℕ → ℂ} :
    1 ≤ j → j < J → 1 ≤ r → r ≤ 3 → 1 ≤ k → k ≤ Real.exp (Real.sqrt z) →
    InWindow (center Z B j) r a → cost j k a →
    ∃ c : ℕ → ℂ, InWindow (center Z B (j+1)) (r + 2 * δ^10) c ∧ cost (j+1) (2*k) c ∧
      |size c ^ 2 - size (U P a) ^ 2| +
      ‖ip a (U P c) - ((size (U P a) ^ 2 : ℝ) : ℂ)‖ +
      max 0 (size (U P c) ^ 2 - size (U P a) ^ 2) ≤ Real.exp (-z / 2)
  terminal {r k : ℝ} {a : ℕ → ℂ} :
    1 ≤ r → r ≤ 3 → 1 ≤ k → k ≤ Real.exp (Real.sqrt z) →
    InWindow (center Z B J) r a → cost J k a → size a ≤ 1 →
    ‖ip (fun n => (F P (mark Q) J n : ℂ)) a‖ ≤ C * Real.exp (-Real.sqrt R)

namespace LocalEstimates

variable {cost : Cost} {P Q : Finset ℕ} {J : ℕ} {Z B δ z R C : ℝ}
variable (H : LocalEstimates cost P Q J Z B δ z R C)
variable (hcost : CostRules cost P) (hrange : Ranges P Q Z B δ)
include H hcost hrange

/-- Concrete estimates give every hypothesis of the abstract walk. -/
theorem toEstimates :
    (model (tests cost Z B) P Q).Estimates J δ z R C := by
  have hξ : 0 ≤ δ ^ 10 := by positivity
  have hclosed := hcost.closed hrange.center_pos hrange.band_pos hξ hrange.first hrange.narrow
  refine {
    toRules := hclosed.rules hrange.first hrange.second hrange.disjoint hrange.acts
    raise := ?_
    low := ?_
    terminal := ?_ }
  · intro j r k a hj hj' hr hr' hk hk' ha
    obtain ⟨c,hc,hkc,e⟩ := H.raise hj hj' hr hr' hk hk' ha.1 ha.2
    have hb := Band.finite_U hrange.first hc.finite
    refine ⟨c, ⟨hc,hkc⟩, le_trans ?_ e⟩
    exact add_le_add_left (add_le_add_right (cross_diff_le a hb _) _) _
  · intro r k a _ hr _ _ ha
    exact low hrange.second hrange.mass_second
      (ha.1.supported64 (center_pos hrange.center_pos hrange.band_pos _) hr)
  · intro r k a hr hr' hk hk' ha hu
    have he := H.terminal hr hr' hk hk' ha.1 ha.2 hu
    have hre := le_trans (Complex.re_le_norm _) he
    rw [re_ip_real _ ha.1.finite] at hre
    exact hre

/-- The concrete §A.17 conclusion. The real pairing here has exactly
the level-one marked function appearing after selection of a band. -/
theorem initial (hJ : 2 ≤ J) (hδ : (100000 * (J : ℝ) ^ 3) ^ 2 ≤ 1 / δ)
    (hz : z = (1 / δ) ^ 100) (hR : z ≤ R) (hC : C ≤ 1 / δ)
    {d : ℕ → ℂ} (hd : InWindow Z 2 d) (hk : cost 1 1 d) :
    pairing (fun n => signalAt n * mark Q n * mark P n) d < δ / 2 := by
  have hu := size_le_four (hd.supported16 hrange.center_pos) (hcost.unit hk)
  have hc : InWindow (center Z B 1) 2 d := by
    rw [center_succ hrange.band_pos 0, pow_zero, mul_one]
    exact hd
  have hh : pairing (F P (mark Q) 1) d < δ / 2 :=
    (H.toEstimates hcost hrange).initial hJ hδ hz hR hC ⟨hc,hk⟩ hu
  have hF : F P (mark Q) 1 = fun n => signalAt n * mark Q n * mark P n :=
    funext (F_one hrange.first)
  rwa [hF] at hh

/-- The same conclusion with the original complex pairing. -/
theorem initial_re (hJ : 2 ≤ J) (hδ : (100000 * (J : ℝ) ^ 3) ^ 2 ≤ 1 / δ)
    (hz : z = (1 / δ) ^ 100) (hR : z ≤ R) (hC : C ≤ 1 / δ)
    {d : ℕ → ℂ} (hd : InWindow Z 2 d) (hk : cost 1 1 d) :
    (ip (fun n => (signalAt n * mark Q n * mark P n)) d).re < δ / 2 := by
  rw [re_ip_real _ hd.finite]
  exact H.initial hcost hrange hJ hδ hz hR hC hd hk

end LocalEstimates
end ArrayChowla.Levels.Harmonic
end
end

-- Chowla.Levels.Sliding
/-! # Sliding sums give harmonic bounds for aligned tests

For an active aligned block use all starts in the preceding block.
These sets of starts are disjoint. The whole tested block lies in every
one of the corresponding sliding intervals of length 3H.
-/

noncomputable section
noncomputable section
open scoped ComplexConjugate

namespace ArrayChowla.Levels.Harmonic

/-- The integer points of a half-open real interval. -/
def points (x y : ℝ) : Finset ℕ := Finset.Ico ⌈x⌉₊ ⌈y⌉₊

theorem mem_points {x y : ℝ} {n : ℕ} :
    n ∈ points x y ↔ x ≤ (n:ℝ) ∧ (n:ℝ) < y := by
  simp [points, Nat.ceil_le, Nat.lt_ceil]

namespace Sliding

/-- An envelope on unweighted sums against individual waves. -/
def Envelope (W : Waves) (f : Word) (u h : ℕ) (M : ℝ) : Prop :=
  ∀ x ∈ W.atoms, ∀ l r : ℕ, u ≤ l+1 → r < u+h →
    ‖corr f x (Finset.Ioc l r)‖ ≤ M

/-- A uniform sliding estimate on the dyadic intervals meeting the support.
The common nonnegative envelope M may be the local supremum. -/
def Estimate (W : Waves) (f : Word) (Y : ℝ) (h : ℕ) (ε : ℝ) : Prop :=
  ∃ M : ℕ → ℝ, (∀ u, 0 ≤ M u) ∧
    (∀ u ∈ points (Y/16) (8*Y), Envelope W f u h (M u)) ∧
    ∀ X : ℝ, Y/16 ≤ X → X ≤ 4*Y →
      ∑ u ∈ points X (2*X), M u ≤ X * h * ε

theorem dyadic {M : ℕ → ℝ} {x ε : ℝ} (hx : 0 ≤ x) (he : 0 ≤ ε) (m : ℕ)
    (h : ∀ t : ℝ, x ≤ t → 2*t ≤ 2^m*x → ∑ u ∈ points t (2*t), M u ≤ t*ε) :
    ∑ u ∈ points x (2^m*x), M u ≤ 2^m*x*ε := by
  induction m with
  | zero => simp [points,mul_nonneg hx he]
  | succ m ih =>
    have h₁ : x ≤ 2^m*x := le_mul_of_one_le_left hx (one_le_pow₀ (by norm_num))
    have h₂ : 2^(m+1)*x = 2*(2^m*x) := by ring
    have h₃ : 2^m*x ≤ 2^(m+1)*x := by rw [h₂]; linarith
    have hb := ih fun t ht ht' => h t ht (ht'.trans h₃)
    have hc := h (2^m*x) h₁ h₂.ge
    have hu : points x (2^(m+1)*x) =
        points x (2^m*x) ∪ points (2^m*x) (2*(2^m*x)) := by
      ext n
      rw [h₂, Finset.mem_union, mem_points, mem_points, mem_points]
      constructor
      · intro hn
        by_cases hlt : (n:ℝ) < 2^m*x
        · exact Or.inl ⟨hn.1,hlt⟩
        · exact Or.inr ⟨le_of_not_gt hlt,hn.2⟩
      · rintro (hn | hn)
        · exact ⟨hn.1,hn.2.trans_le (h₃.trans_eq h₂)⟩
        · exact ⟨h₁.trans hn.1,hn.2⟩
    have hd : Disjoint (points x (2^m*x)) (points (2^m*x) (2*(2^m*x))) := by
      exact Finset.disjoint_left.mpr fun _ h₄ h₅ =>
        (mem_points.mp h₄).2.not_ge (mem_points.mp h₅).1
    rw [hu, Finset.sum_union hd, h₂]
    linarith

/-- Seven dyadic intervals cover [Y/16,8Y). -/
theorem cover {M : ℕ → ℝ} {Y ε : ℝ} {h : ℕ} (hY : 0 < Y) (he : 0 ≤ ε)
    (hdy : ∀ X : ℝ, Y/16 ≤ X → X ≤ 4*Y →
      ∑ u ∈ points X (2*X), M u ≤ X * h * ε) :
    ∑ u ∈ points (Y/16) (8*Y), M u ≤ 8*Y*h*ε := by
  have h₁ : (2:ℝ)^7 * (Y/16) = 8*Y := by ring
  rw [← h₁, mul_assoc]
  apply dyadic (by positivity) (by positivity)
  intro t ht ht'
  rw [h₁] at ht'
  rw [← mul_assoc]
  exact hdy t ht (by linarith)

/-- The i-th aligned block, numbered from zero. -/
def cell (H i : ℕ) : Finset ℕ := Finset.Ioc (i*H) ((i+1)*H)

theorem cell_card (H i : ℕ) : (cell H i).card = H := by
  simp [cell, Nat.add_mul]

theorem cell_disjoint (H : ℕ) {i j : ℕ} (h : i ≠ j) :
    Disjoint (cell H i) (cell H j) := by
  apply Finset.disjoint_left.mpr
  intro n hi hj
  obtain ⟨hi,hi'⟩ := Finset.mem_Ioc.mp hi
  obtain ⟨hj,hj'⟩ := Finset.mem_Ioc.mp hj
  rcases lt_or_gt_of_ne h with h|h
  · exact hj.not_ge (hi'.trans (Nat.mul_le_mul_right H h))
  · exact hi.not_ge (hj'.trans (Nat.mul_le_mul_right H h))

theorem cells (H : ℕ) (s : Finset ℕ) (k : ℕ) :
    Set.PairwiseDisjoint (↑s) (fun i => cell H (i+k)) := by
  intro i _ j _ hij
  exact cell_disjoint H (by omega)

theorem previous {n H : ℕ} (hH : 0 < H) (hn : H < n) :
    n ∈ cell H ((n-1)/H - 1 + 1) := by
  have hdiv : 1 ≤ (n-1)/H := (Nat.le_div_iff_mul_le hH).mpr (by omega)
  rw [Nat.sub_add_cancel hdiv, cell, Finset.mem_Ioc, Nat.add_mul, one_mul]
  constructor
  · have := Nat.div_mul_le_self (n-1) H
    omega
  · have : n-1 < (n-1)/H*H + H := Nat.lt_div_mul_add hH
    omega

theorem inside {n u H i : ℕ} {Y : ℝ} (hY : 32*(H:ℝ) ≤ Y)
    (hn : n ∈ cell H (i+1)) (hn' : Y ≤ (n:ℝ)*8 ∧ (n:ℝ) ≤ Y*8)
    (hu : u ∈ cell H i) : u ∈ points (Y/16) (8*Y) := by
  obtain ⟨hn,hn''⟩ := Finset.mem_Ioc.mp hn
  obtain ⟨hu,hu'⟩ := Finset.mem_Ioc.mp hu
  have h₁ : u < n := hu'.trans_lt hn
  have h₂ : n < u + 2 * H := by
    simp only [Nat.add_mul, one_mul] at hn''
    omega
  have h₃ : (u:ℝ) < n := by exact_mod_cast h₁
  have h₄ : (n:ℝ) < u + 2 * (H:ℝ) := by exact_mod_cast h₂
  rw [mem_points]
  constructor <;> linarith [hn'.1, hn'.2]

theorem on_cell {W : Waves} {f a : Word} {H i u : ℕ} {k M : ℝ}
    (ha : W.Aligned H k a) (hu : u ∈ cell H i)
    (hb : Envelope W f u (3*H) M) :
    ‖∑ n ∈ cell H (i+1), f n * conj (a n) / (n:ℂ)‖ ≤
      (↑((i+1)*H+1):ℝ)⁻¹ * (k * M) := by
  change ‖∑ n ∈ Finset.Ioc ((i+1)*H) ((i+1+1)*H), (f n * conj (a n)) / (n:ℂ)‖ ≤ _
  apply harmonic_sum_le (f := fun n => f n * conj (a n)) (Nat.mul_le_mul_right _ (Nat.le_succ _))
  intro j _ hj'
  change j ≤ (i+1+1)*H at hj'
  obtain ⟨hu,hu'⟩ := Finset.mem_Ioc.mp hu
  have hi : j < u+3*H := by
    simp only [Nat.add_mul, one_mul] at hj'
    omega
  have he : ∑ n ∈ Finset.Ioc ((i+1)*H) j, f n * conj (a n) =
      corr f (cut ((i+1)*H) ((i+1+1)*H) a) (Finset.Ioc ((i+1)*H) j) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    obtain ⟨hl,hr⟩ := Finset.mem_Ioc.mp hn
    simp only [cut, ite_eq_left (And.intro hl (hr.trans hj'))]
  rw [he]
  exact (ha.read (i+1)).corr_le ha.nonneg fun x hx => hb x hx _ _ (by omega) hi

/-- The averaged bound does not require comparing any individual sliding
maximum with a pointwise envelope on unrelated intervals. -/
theorem Estimate.aligned {W : Waves} {f a : Word} {H : ℕ} {Y ε r k : ℝ}
    (h : Estimate W f Y (3*H) ε) (hH : 0 < H) (hY : 32*(H:ℝ) ≤ Y) (he : 0 ≤ ε)
    (ha : W.Aligned H k a) (hr : r ≤ 3) (hs : InWindow Y r a) :
    ‖ip f a‖ ≤ 384*k*ε := by
  classical
  obtain ⟨M,hm,hb,hdy⟩ := h
  have hy : 0 < Y := lt_of_lt_of_le (by positivity) hY
  have hwin (n : ℕ) (hn : a n ≠ 0) : Y ≤ (n:ℝ)*8 ∧ (n:ℝ) ≤ Y*8 := by
    have ht := hs.mono hy hr n hn
    norm_num at ht
    exact ht
  have hlt (n : ℕ) (hn : a n ≠ 0) : H < n := by
    have h₁ : (H:ℝ) < n := by
      have hp : 0 < (H:ℝ) := by positivity
      linarith [(hwin n hn).1]
    exact_mod_cast h₁
  let T := (show (Function.support a).Finite from hs.finite).toFinset
  have ht (n : ℕ) : n ∈ T ↔ a n ≠ 0 := by simp [T]
  let s := T.image fun n => (n-1)/H - 1
  have hins {i u : ℕ} (hi : i ∈ s) (hu : u ∈ cell H i) :
      u ∈ points (Y/16) (8*Y) := by
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hi
    have hn' := (ht n).mp hn
    exact inside hY (previous hH (hlt n hn')) (hwin n hn') hu
  let b (i : ℕ) := ∑ n ∈ cell H (i+1), f n * conj (a n) / (n:ℂ)
  have hip : ip f a = ∑ i ∈ s, b i := by
    unfold b
    rw [← Finset.sum_biUnion (cells H s 1)]
    refine tsum_eq_sum fun n hn => ?_
    have hz : a n = 0 := by
      by_contra hne
      exact hn (Finset.mem_biUnion.mpr ⟨(n-1)/H - 1,
        Finset.mem_image_of_mem _ ((ht n).mpr hne), previous hH (hlt n hne)⟩)
    simp [hz]
  have hcell (i : ℕ) (hi : i ∈ s) :
      (H:ℝ) * ‖b i‖ ≤ ∑ u ∈ cell H i, (Y/16)⁻¹ * k * M u := by
    have heq : (H:ℝ) * ‖b i‖ = ∑ _ ∈ cell H i, ‖b i‖ := by
      rw [Finset.sum_const, cell_card, nsmul_eq_mul]
    rw [heq]
    refine Finset.sum_le_sum fun u hu => ?_
    have hs' := hins hi hu
    have hlow := (mem_points.mp hs').1
    have hup : (u:ℝ) ≤ (↑((i+1)*H+1):ℝ) := by
      exact_mod_cast (Finset.mem_Ioc.mp hu).2.trans (Nat.le_succ _)
    have hinv : (↑((i+1)*H+1):ℝ)⁻¹ ≤ (Y/16)⁻¹ := by
      simpa only [one_div] using
        one_div_le_one_div_of_le (by positivity : 0 < Y/16) (hlow.trans hup)
    rw [mul_assoc]
    exact (on_cell ha hu (hb u hs')).trans
      (mul_le_mul_of_nonneg_right hinv (mul_nonneg ha.nonneg (hm u)))
  have hsub : s.biUnion (cell H) ⊆ points (Y/16) (8*Y) := by
    intro u hu
    obtain ⟨i,hi,hu⟩ := Finset.mem_biUnion.mp hu
    exact hins hi hu
  have hpair : Set.PairwiseDisjoint (↑s) (cell H) := cells H s 0
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (H:ℝ))
  have hk := ha.nonneg
  calc
    _ ≤ (H:ℝ) * ∑ i ∈ s, ‖b i‖ := by
      rw [hip]
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ ∑ i ∈ s, ∑ u ∈ cell H i, (Y/16)⁻¹ * k * M u := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hcell
    _ = (Y/16)⁻¹ * k * ∑ u ∈ s.biUnion (cell H), M u := by
      rw [← Finset.sum_biUnion hpair, Finset.mul_sum]
    _ ≤ (Y/16)⁻¹ * k * (8*Y*(↑(3*H):ℝ)*ε) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun u _ _ => hm u)).trans
        (cover hy he hdy)
    _ = _ := by
      push_cast
      field_simp
      ring

end Sliding
end ArrayChowla.Levels.Harmonic
end
end

-- Chowla.Levels.Best
/-! # The support-restricted supremum used at the last block length -/

noncomputable section
noncomputable section

open scoped ComplexConjugate

namespace ArrayChowla.Levels

variable {W : Waves} {f a : Word} {H : ℕ} {k : ℝ}

/-- Intersecting a test with a subinterval is free on every block. -/
theorem Waves.Aligned.cut_mem (h : W.Aligned H k a) (l r : ℕ) :
    W.Aligned H k (cut l r a) where
  nonneg := h.nonneg
  at_zero := by simp [cut]
  read i := by
    have he : cut (i*H) ((i+1)*H) (cut l r a) =
        cut l r (cut (i*H) ((i+1)*H) a) := by
      funext n
      simp only [cut]
      split_ifs <;> rfl
    rw [he]
    exact (h.read i).restrict l r

/-- Restriction to any other block length h ≤ mH multiplies cost by
at most m+1, including when an old endpoint lies inside a new block. -/
theorem Waves.Aligned.realign (ha : W.Aligned H k a) (hH : 0 < H) {h m : ℕ}
    (hsize : h ≤ m*H) :
    W.Aligned h (((m+1:ℕ):ℝ)*k) a := by
  have hd : dilate 1 a = a := by funext n; simp [dilate]
  simpa only [hd] using
    ha.dilation hH (by norm_num : 0 < 1) (show 1*h ≤ m*H by simpa using hsize)

namespace Harmonic

/-- Real correlations attained by aligned tests of cost one. -/
def values (W : Waves) (f : Word) (Z : ℝ) (H : ℕ) (r : ℝ) : Set ℝ :=
  {x | ∃ a : Word, InWindow Z r a ∧ W.Aligned H 1 a ∧ (ip f a).re = x}

/-- The quantity b_f(Z,H,r). -/
def best (W : Waves) (f : Word) (Z : ℝ) (H : ℕ) (r : ℝ) : ℝ :=
  sSup (values W f Z H r)

variable {Z r v : ℝ}

theorem values_zero : (0:ℝ) ∈ values W f Z H r := by
  refine ⟨0, fun n hn => (hn rfl).elim,
    (Waves.Aligned.zero W H).mono zero_le_one, ?_⟩
  simp [ip]

theorem values_bdd (hH : 0 < H) : BddAbove (values W f Z H r) := by
  let S := Finset.Iic ⌈Z * (2:ℝ)^r⌉₊
  refine ⟨∑ n ∈ S, ‖f n‖ / (n:ℝ), ?_⟩
  rintro x ⟨b,hb,hc,rfl⟩
  have he : ip f b = ∑ n ∈ S, f n * conj (b n) / (n:ℂ) := by
    refine tsum_eq_sum fun n hn => ?_
    have hz : b n = 0 := by
      by_contra hne
      apply hn
      apply Finset.mem_Iic.mpr
      exact_mod_cast ((hb n hne).2.trans (Nat.le_ceil _))
    simp [hz]
  exact (Complex.re_le_norm _).trans <| he ▸ by
    refine (norm_sum_le _ _).trans <| Finset.sum_le_sum fun n _ => ?_
    rw [norm_div, norm_mul, Complex.norm_conj, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_right (norm_nonneg _) (hc.bound hH n)) (by positivity)

theorem best_le (h : ∀ a : Word, InWindow Z r a → W.Aligned H 1 a → (ip f a).re ≤ v) :
    best W f Z H r ≤ v := by
  apply csSup_le ⟨0,values_zero⟩
  rintro x ⟨a,ha,hk,rfl⟩
  exact h a ha hk

theorem exists_gt_of_lt_best (h : v < best W f Z H r) :
    ∃ a : Word, InWindow Z r a ∧ W.Aligned H 1 a ∧ v < (ip f a).re := by
  by_contra! hn
  exact h.not_ge (best_le hn)

theorem ip_le_best (hH : 0 < H) (ha : InWindow Z r a) (hc : W.Aligned H 1 a) :
    (ip f a).re ≤ best W f Z H r :=
  le_csSup (values_bdd hH) ⟨a,ha,hc,rfl⟩

theorem best_nonneg (hH : 0 < H) : 0 ≤ best W f Z H r :=
  le_csSup (values_bdd hH) values_zero

theorem ip_real_smul (f a : Word) (t : ℝ) : ip f (t • a) = t • ip f a := by
  unfold ip
  rw [Complex.real_smul, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  simp only [Pi.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal]
  ring

theorem ip_le_cost_mul_best (hH : 0 < H) (ha : InWindow Z r a)
    (hc : W.Aligned H k a) : (ip f a).re ≤ k * best W f Z H r := by
  rcases hc.nonneg.eq_or_lt with h|h
  · have hz : a = 0 := by
      funext n
      exact norm_le_zero_iff.mp ((hc.bound hH n).trans_eq h.symm)
    simp [hz,← h,ip]
  · have hk := hc.scale (inv_nonneg.mpr h.le)
    rw [inv_mul_cancel₀ h.ne'] at hk
    have hi := ip_le_best (f := f) hH (ha.scale k⁻¹) hk
    rw [ip_real_smul, Complex.smul_re, smul_eq_mul] at hi
    exact (inv_mul_le_iff₀ h).mp hi

theorem abs_re_ip_le_cost_mul_best (hH : 0 < H) (ha : InWindow Z r a)
    (hc : W.Aligned H k a) : |(ip f a).re| ≤ k * best W f Z H r := by
  have hn : InWindow Z r (-a) := by simpa using ha.scale (-1)
  have hi := ip_le_cost_mul_best (f := f) hH hn hc.neg
  have he : ip f (-a) = -ip f a := by simpa using ip_real_smul f a (-1)
  rw [he,Complex.neg_re] at hi
  exact abs_le.mpr ⟨neg_le.mp hi, ip_le_cost_mul_best hH ha hc⟩

end Harmonic
end ArrayChowla.Levels
end
end

-- Chowla.Levels.Bands
/-! # Averaging and selecting disjoint prime bands in §A.17

The same exact identity handles selection in the first prime range and
the upper bound on averaging over the second range.
-/

-- A different signal can be used at each outer scale. A global instance
-- would identify those choices and make uniformity impossible to state.
noncomputable section
noncomputable section
open Function
open scoped ComplexConjugate

namespace ArrayChowla.Levels.Harmonic

open Band

variable {ι : Type*}

/-- A decomposition with positive reciprocal mass in each band. -/
structure Partition (A : Finset ℕ) (s : Finset ι) (P : ι → Finset ℕ) : Prop where
  nonempty : s.Nonempty
  disjoint : Set.PairwiseDisjoint (↑s) P
  cover : s.biUnion P = A
  positive : ∀ i ∈ s, 0 < mass (P i)

/-- Harmonic pairing after inserting one normalized prime-divisor mark. -/
def marked (P : Finset ℕ) (f : ℕ → ℂ) (a : ℕ → ℂ) : ℂ :=
  ip (fun n => (f n * mark P n)) a

namespace Partition

variable {A : Finset ℕ} {s : Finset ι} {P : ι → Finset ℕ}
variable (H : Partition A s P)
include H

theorem mass_eq : mass A = ∑ i ∈ s, mass (P i) := by
  unfold mass
  rw [← H.cover, Finset.sum_biUnion H.disjoint]

theorem mass_positive : 0 < mass A := by
  rw [H.mass_eq]
  exact Finset.sum_pos H.positive H.nonempty

theorem mark_eq (n : ℕ) :
    mass A * mark A n = ∑ i ∈ s, mass (P i) * mark (P i) n := by
  unfold mark
  rw [← mul_assoc, mul_inv_cancel₀ H.mass_positive.ne', one_mul, ← H.cover,
    Finset.sum_biUnion H.disjoint]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← mul_assoc, mul_inv_cancel₀ (H.positive i hi).ne', one_mul]

theorem marked_eq (f : ℕ → ℂ) {a : ℕ → ℂ} (ha : HasFiniteSupport a) :
    (mass A:ℂ) * marked A f a = ∑ i ∈ s, (mass (P i):ℂ) * marked (P i) f a := by
  classical
  let S := (show (support a).Finite from ha).toFinset
  have hs (n : ℕ) (hn : n ∉ S) : a n = 0 := by simpa [S] using hn
  have hf (R : Finset ℕ) : marked R f a =
      ∑ n ∈ S, (f n * mark R n) * conj (a n) / (n:ℂ) :=
    tsum_eq_sum fun n hn => by simp [hs n hn]
  simp_rw [hf, Finset.mul_sum]
  rw [Finset.sum_comm (s := s)]
  refine Finset.sum_congr rfl fun n _ => ?_
  have he := congrArg Complex.ofReal (H.mark_eq n)
  simp only [Complex.ofReal_mul, Complex.ofReal_sum] at he
  calc
    _ = (f n:ℂ) * ((mass A : ℂ) * mark A n) * conj (a n) / (n:ℂ) := by ring
    _ = _ := by
      rw [he, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring

/-- Selection of a single band whenever the merged real pairing is large. -/
theorem select (f : ℕ → ℂ) {a : ℕ → ℂ} (ha : HasFiniteSupport a) {u : ℝ}
    (hu : u ≤ (marked A f a).re) : ∃ i ∈ s, u ≤ (marked (P i) f a).re := by
  by_contra! hn
  have he := congrArg Complex.re (H.marked_eq f ha)
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero] at he
  have hb : mass A * u ≤ ∑ i ∈ s, mass (P i) * (marked (P i) f a).re :=
    (mul_le_mul_of_nonneg_left hu H.mass_positive.le).trans_eq he
  rw [H.mass_eq, Finset.sum_mul] at hb
  exact (not_lt_of_ge hb) (Finset.sum_lt_sum_of_nonempty H.nonempty
    fun i hi => mul_lt_mul_of_pos_left (hn i hi) (H.positive i hi))

/-- An upper bound uniform over the bands passes to their merged pairing. -/
theorem merge (f : ℕ → ℂ) {a : ℕ → ℂ} (ha : HasFiniteSupport a) {u : ℝ}
    (hu : ∀ i ∈ s, ‖marked (P i) f a‖ ≤ u) : ‖marked A f a‖ ≤ u := by
  apply le_of_mul_le_mul_left _ H.mass_positive
  calc
    _ = ‖(mass A:ℂ) * marked A f a‖ := by
      rw [norm_mul, Complex.norm_of_nonneg H.mass_positive.le]
    _ ≤ ∑ i ∈ s, ‖(mass (P i):ℂ) * marked (P i) f a‖ := by
      rw [H.marked_eq f ha]
      exact norm_sum_le _ _
    _ ≤ ∑ i ∈ s, mass (P i) * u := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [norm_mul, Complex.norm_of_nonneg (H.positive i hi).le]
      exact mul_le_mul_of_nonneg_left (hu i hi) (H.positive i hi).le
    _ = _ := by rw [H.mass_eq, Finset.sum_mul]

variable {rowTag : ℕ} [σ₀ : Signal rowTag]

omit H in
private theorem marked_F (Q P : Finset ℕ) (j : ℕ) (a : ℕ → ℂ) :
    marked Q (fun n => signalAt n * ν P j n) a =
      ip (fun n => (F P (mark Q) j n : ℂ)) a := by
  unfold marked F
  congr 1
  funext n
  ring

/-- The averaging step at the terminal level with the repeated first-band mark. -/
theorem merge_terminal (Q : Finset ℕ) (J : ℕ) {a : ℕ → ℂ}
    (ha : HasFiniteSupport a) {u : ℝ}
    (hu : ∀ i ∈ s, ‖ip (fun n => (F Q (mark (P i)) J n : ℂ)) a‖ ≤ u) :
    ‖ip (fun n => (F Q (mark A) J n : ℂ)) a‖ ≤ u := by
  rw [← marked_F]
  apply H.merge _ ha
  intro i hi
  rw [marked_F]
  exact hu i hi

/-- Contradict the initial merged-band pairing before any band is selected.
The costs on upper blocks and the lower edges can vary with the band. -/
theorem initial {Q : Finset ℕ} {cost : ι → Cost} {B : ι → ℝ} {J : ℕ} {Z δ z R C : ℝ}
    (hcost : ∀ i ∈ s, CostRules (cost i) (P i))
    (hrange : ∀ i ∈ s, Ranges (P i) Q Z (B i) δ)
    (hlocal : ∀ i ∈ s, LocalEstimates (cost i) (P i) Q J Z (B i) δ z R C)
    (hJ : 2 ≤ J) (hδ : (100000 * (J : ℝ) ^ 3) ^ 2 ≤ 1 / δ)
    (hz : z = (1 / δ) ^ 100) (hR : z ≤ R) (hC : C ≤ 1 / δ)
    {d : ℕ → ℂ} (hd : InWindow Z 2 d) (hk : ∀ i ∈ s, cost i 1 1 d) :
    (ip (fun n => (signalAt n * mark A n * mark Q n)) d).re < δ / 2 := by
  by_contra! hv
  have hsel : δ / 2 ≤ (marked A (fun n => signalAt n * mark Q n) d).re := by
    convert hv using 3
    unfold marked
    congr 1
    funext n
    ring
  obtain ⟨i,hi,hb⟩ := H.select _ hd.finite hsel
  exact (not_lt_of_ge hb)
    ((hlocal i hi).initial_re (hcost i hi) (hrange i hi) hJ hδ hz hR hC hd (hk i hi))

end Partition
end ArrayChowla.Levels.Harmonic
end
end

-- Chowla.Levels.Cross
/-! # Crossing the two bands through the common upper length

The ordered-prime recurrence holds for the entire complex pairing.
The underlying substitution also identifies the two doubly marked
pairings in the preceding ladder, with different lower lengths.
-/

-- A different signal can be used at each outer scale. A global instance
-- would identify those choices and make uniformity impossible to state.
noncomputable section
noncomputable section
open Function
open scoped ComplexConjugate

namespace ArrayChowla.Levels.Harmonic

open Band

variable {P Q : Finset ℕ} {a f : Word}

/-- A single mark can be moved onto any phase-equivariant sequence. -/
theorem ip_mark {rowTag : ℕ} [σ₀ : Signal rowTag] (hp : ∀ p ∈ P, Nat.Prime p) (ha : HasFiniteSupport a)
    (hf : ∀ p ∈ P, ∀ n, f (p*n) = rot p * f n) :
    ip (fun n => f n * (mark P n : ℂ)) a = ip f (U P a) := by
  rw [← ip_transport hp ha]
  congr 1
  funext n
  simp only [mark,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_sum,
    Finset.mul_sum,transport]
  refine Finset.sum_congr rfl fun p hm => ?_
  by_cases hd : p ∣ n
  · rw [ite_eq_left hd,ite_eq_left hd]
    obtain ⟨m,rfl⟩ := hd
    rw [hf p hm,Nat.mul_div_cancel_left m (hp p hm).pos]
    push_cast
    ring
  · simp [hd]

/-- Different lower levels have the same doubly marked pairing. -/
theorem ip_two_marks {rowTag : ℕ} [σ₀ : Signal rowTag] (hp : ∀ p ∈ P, Nat.Prime p) (hq : ∀ q ∈ Q, Nat.Prime q)
    (hd : Disjoint P Q) (ha : HasFiniteSupport a)
    (hf : ∀ p ∈ P, ∀ n, f (p*n) = rot p * f n) (hf' : ∀ q ∈ Q, ∀ n, f (q*n) = rot q * f n) :
    ip (fun n => f n * (mark Q n:ℂ)) (U P a) =
      ip (fun n => f n * (mark P n:ℂ)) (U Q a) := by
  have h₁ : ∀ p ∈ P, ∀ n, f (p*n) * (mark Q (p*n):ℂ) = rot p * (f n * mark Q n) := by
    intro p hm n
    rw [mark_mul hp hq hd hm n, hf p hm, mul_assoc]
  have h₂ : ∀ p ∈ Q, ∀ n, f (p*n) * (mark P (p*n):ℂ) = rot p * (f n * mark P n) := by
    intro p hm n
    rw [mark_mul hq hp hd.symm hm n, hf' p hm, mul_assoc]
  rw [← ip_mark hp ha h₁, ← ip_mark hq ha h₂]
  congr 1
  funext n
  ring

theorem ip_mark_diff (P : Finset ℕ) (ha : HasFiniteSupport a) :
    ip (fun n => f n * ((mark P n:ℂ)-1)) a =
      ip (fun n => f n * (mark P n:ℂ)) a - ip f a := by
  unfold ip
  rw [← (ip_summable (fun n => f n * (mark P n:ℂ)) ha).tsum_sub (ip_summable f ha)]
  refine tsum_congr fun n => ?_
  ring



/-- Geometric data for one step, allowing two different lower lengths
with the same upper length. -/
structure Edge (P : Finset ℕ) (X Y : ℝ) (h N : ℕ) (ξ : ℝ) : Prop where
  prime : ∀ p ∈ P, Nat.Prime p
  nonempty : P.Nonempty
  center_pos : 0 < X
  upper_pos : 0 < N
  width : 0 ≤ ξ
  size : ∀ p ∈ P, p*h ≤ 2*N
  range : ∀ p ∈ P, Y ≤ (p:ℝ) * X ∧ (p:ℝ) * X ≤ Y * (2:ℝ)^ξ

variable {W : Waves} {X X' Y ξ k r ε : ℝ} {h h' N : ℕ}

theorem Edge.of_band {B : ℕ} (hp : ∀ p ∈ P, Nat.Prime p) (hne : P.Nonempty)
    (hx : 0 < X) (hh : 0 < h) (hB : 0 < B) (hY : Y = (B:ℝ)*X) (hN : N = B*h)
    (hξ : 0 ≤ ξ) (hξ' : ξ ≤ 1)
    (hb : ∀ p ∈ P, (B:ℝ) ≤ p ∧ (p:ℝ) ≤ (B:ℝ) * (2:ℝ)^ξ) :
    Edge P X Y h N ξ where
  prime := hp
  nonempty := hne
  center_pos := hx
  upper_pos := by rw [hN]; positivity
  width := hξ
  size := by
    intro p hm
    have he : (2:ℝ)^ξ ≤ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hξ'
    have hle := (hb p hm).2.trans (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _))
    rw [mul_comm] at hle
    have hsize : p ≤ 2*B := by exact_mod_cast hle
    rw [hN,← mul_assoc]
    exact Nat.mul_le_mul_right h hsize
  range := by
    intro p hm
    rw [hY]
    exact ⟨mul_le_mul_of_nonneg_right (hb p hm).1 hx.le,
      (mul_le_mul_of_nonneg_right (hb p hm).2 hx.le).trans_eq (by ring)⟩

theorem Edge.lower {rowTag : ℕ} [σ₀ : Signal rowTag] (H : Edge P X Y h N ξ)
    (hs : InWindow Y r a) (ha : W.Aligned N k a) :
    InWindow X (r+ξ) (U P a) ∧ W.Aligned h (3*k) (U P a) := by
  refine ⟨hs.lower H.prime H.range H.center_pos H.width, ?_⟩
  rw [← lowerAverage_band]
  exact ha.lower_three H.upper_pos (fun _ _ => weight_nonneg _ _)
    (sum_weight H.prime H.nonempty) (fun p hm => ⟨(H.prime p hm).pos,H.size p hm⟩)

/-- A single mark-removal hypothesis on the specified lower level. -/
def Removes (W : Waves) (f : Word) (P : Finset ℕ) (X : ℝ) (h : ℕ) (ε : ℝ) : Prop :=
  ∀ {a : Word} {k : ℝ}, 1 ≤ k → InWindow X 4 a → W.Aligned h k a →
    ‖ip (fun n => f n * ((mark P n:ℂ) - 1)) a‖ ≤ k * ε

/-- The matching estimate from the two cross-removals. The main terms
agree exactly. Each error costs at most three times the upper cost. -/
theorem matching {rowTag : ℕ} [σ₀ : Signal rowTag] (H : Edge P X Y h N ξ) (H' : Edge Q X' Y h' N ξ)
    (hd : Disjoint P Q) (hf : ∀ p ∈ P, ∀ n, f (p*n) = rot p * f n)
    (hf' : ∀ q ∈ Q, ∀ n, f (q*n) = rot q * f n)
    (h₁ : Removes W f Q X h ε) (h₂ : Removes W f P X' h' ε)
    (hr : r+ξ ≤ 4) (hk : 1 ≤ k) (hs : InWindow Y r a) (ha : W.Aligned N k a) :
    ‖ip f (U P a) - ip f (U Q a)‖ ≤ 6*k*ε := by
  obtain ⟨hu,hc⟩ := H.lower hs ha
  obtain ⟨hu',hc'⟩ := H'.lower hs ha
  have hb := h₁ (by linarith : 1 ≤ 3*k) (hu.mono H.center_pos hr) hc
  have hb' := h₂ (by linarith : 1 ≤ 3*k) (hu'.mono H'.center_pos hr) hc'
  rw [ip_mark_diff Q hu.finite,ip_two_marks H.prime H'.prime hd hs.finite hf hf',
    norm_sub_rev] at hb
  rw [ip_mark_diff P hu'.finite] at hb'
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add hb hb').trans_eq (by ring))

end ArrayChowla.Levels.Harmonic
end
end
