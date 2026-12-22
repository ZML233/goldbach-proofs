import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- Chowla.Basic
/-! # Ordinary correlations of the Liouville function -/

noncomputable section
open Filter
open scoped Topology
namespace ArrayChowla

/-- The Liouville function with values in the reals. -/
noncomputable def L (n : ℕ) : ℝ := ArithmeticFunction.liouville n

/-- The ordinary mean over the integers from one to N. -/
noncomputable def mean (N : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ i ∈ Finset.range N, f (i+1)) / (N : ℝ)

/-- All nonempty finite shifted products have vanishing ordinary mean. -/
def ShiftChowla : Prop :=
  ∀ s : Finset ℕ, s.Nonempty →
    Tendsto (fun N => mean N (fun n => ∏ h ∈ s, L (n+h))) atTop (𝓝 0)

end ArrayChowla
end

-- Chowla.Levels.Marks
/-! # Ordered prime marks for §A.17

Each tuple has ordered coordinates, repetitions allowed. Removing one
coordinate from the product divisor gives exactly the same mark of
one lower order at the divided argument. No prime-power terms are lost.
-/

-- A different signal can be used at each outer scale. A global instance
-- would identify those choices and make uniformity impossible to state.
noncomputable section
noncomputable section

namespace ArrayChowla

/-- One fixed array at the current outer scale. No dilation law outside a
specified finite set of primes is assumed. -/
class Signal (rowTag : outParam ℕ) where
  value : ℕ → ℂ
  phase : ℕ → ℂ
  bound (n : ℕ) : ‖value n‖ ≤ 1
  unit (p : ℕ) : ‖phase p‖ = 1

variable {rowTag : ℕ} [σ₀ : Signal rowTag]

/-- The array on positive integers, extended by zero at zero. -/
def signalAt (n : ℕ) : ℂ := if n = 0 then 0 else Signal.value n

/-- The multiplier on the upper row. -/
abbrev rot (p : ℕ) : ℂ := Signal.phase p

@[simp] theorem norm_rot (p : ℕ) : ‖rot p‖ = 1 := Signal.unit p

theorem signalAt_bound (n : ℕ) : ‖signalAt n‖ ≤ 1 := by
  unfold signalAt
  split
  · simp
  · exact Signal.bound n

/-- The set of labels for which an exact phase identity is available. -/
def Acts (P : Finset ℕ) : Prop := ∀ p ∈ P, ∀ n, signalAt (p*n) = rot p * signalAt n

end ArrayChowla

namespace ArrayChowla.Levels.Band


/-- Reciprocal mass of the prime band. -/
def mass (P : Finset ℕ) : ℝ := ∑ p ∈ P, 1 / (p : ℝ)

/-- Weight used in the lowering operator. -/
def weight (P : Finset ℕ) (p : ℕ) : ℝ := 1 / ((p : ℝ) * mass P)

/-- Normalized count of prime divisors from a single set. -/
def mark (P : Finset ℕ) (n : ℕ) : ℝ :=
  (mass P)⁻¹ * ∑ p ∈ P, if p ∣ n then (1:ℝ) else 0

/-- Real-valued count of ordered tuples whose product divides n.
The summation type includes all maps from Fin j into the band. -/
def count (P : Finset ℕ) (j n : ℕ) : ℝ :=
  ∑ v : Fin j → ↥P, if (∏ i, (v i : ℕ)) ∣ n then (1:ℝ) else 0

def ν (P : Finset ℕ) (j n : ℕ) : ℝ := (mass P)⁻¹ ^ j * count P j n

/-- In the application W is the single mark of the second prime range. -/
def F {rowTag : ℕ} [σ₀ : Signal rowTag] (P : Finset ℕ) (W : ℕ → ℝ) (j n : ℕ) : ℂ := signalAt n * W n * ν P j n

theorem mass_pos {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p) (hP : P.Nonempty) :
    0 < mass P := by
  refine Finset.sum_pos (fun p h => ?_) hP
  exact one_div_pos.mpr (by exact_mod_cast (hp p h).pos)

theorem weight_nonneg (P : Finset ℕ) (p : ℕ) : 0 ≤ weight P p := by
  have hm : 0 ≤ mass P := Finset.sum_nonneg fun i _ => by positivity
  unfold weight
  positivity

theorem sum_weight {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p) (hP : P.Nonempty) :
    ∑ p ∈ P, weight P p = 1 := by
  simp only [weight, div_mul_eq_div_div, ← Finset.sum_div]
  exact div_self (mass_pos hp hP).ne'

@[simp] theorem count_zero (P : Finset ℕ) (n : ℕ) : count P 0 n = 1 := by
  simp [count]

@[simp] theorem nu_zero (P : Finset ℕ) (n : ℕ) : ν P 0 n = 1 := by simp [ν]

@[simp] theorem F_zero {rowTag : ℕ} [σ₀ : Signal rowTag] (P : Finset ℕ) (W : ℕ → ℝ) (n : ℕ) :
    F P W 0 n = signalAt n * W n := by simp [F]

/-- Isolate the first prime. This also covers p dividing the remaining product. -/
theorem count_succ {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p) (j n : ℕ) :
    count P (j+1) n = ∑ p ∈ P, if p ∣ n then count P j (n / p) else 0 := by
  rw [count, ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (j+1) => ↥P)),
    Fintype.sum_prod_type]
  conv_rhs => rw [← Finset.sum_attach, Finset.attach_eq_univ]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hpos := (hp p.val p.property).pos
  simp only [Fin.prod_univ_succ, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
  by_cases hd : p.val ∣ n
  · rw [ite_eq_left hd]
    obtain ⟨m, rfl⟩ := hd
    simp only [Nat.mul_div_cancel_left m hpos, Nat.mul_dvd_mul_iff_left hpos, count]
  · rw [ite_eq_right hd]
    exact Finset.sum_eq_zero fun v _ => ite_eq_right (fun h => hd ((dvd_mul_right _ _).trans h))

theorem nu_one {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p) (n : ℕ) :
    ν P 1 n = mark P n := by
  rw [ν, count_succ hp]
  simp [mark]

theorem nu_succ {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p) (j n : ℕ) :
    ν P (j+1) n = ∑ p ∈ P, if p ∣ n then (mass P)⁻¹ * ν P j (n / p) else 0 := by
  rw [ν, count_succ hp, pow_succ', Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  split <;> simp [ν, mul_assoc]

/-- The auxiliary divisor mark is unchanged on multiplication by a prime
from the disjoint internal band. -/
theorem mark_mul {P Q : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p)
    (hq : ∀ q ∈ Q, Nat.Prime q) (hd : Disjoint P Q) {p : ℕ} (hmem : p ∈ P) (n : ℕ) :
    mark Q (p*n) = mark Q n := by
  unfold mark
  congr 1
  refine Finset.sum_congr rfl fun q hq' => ?_
  have hne : q ≠ p := by
    rintro rfl
    exact Finset.disjoint_left.mp hd hmem hq'
  have hc := (Nat.coprime_primes (hq q hq') (hp p hmem)).2 hne
  simp only [hc.dvd_mul_left]

/-- Exact one-step identity for the arithmetic coefficients themselves. -/
theorem F_succ {rowTag : ℕ} [σ₀ : Signal rowTag] {P : Finset ℕ} (hact : Acts P) {W : ℕ → ℝ} (hp : ∀ p ∈ P, Nat.Prime p)
    (hw : ∀ p ∈ P, ∀ n, W (p*n) = W n) (j n : ℕ) :
    F P W (j+1) n =
      ∑ p ∈ P, if p ∣ n then rot p * (mass P : ℂ)⁻¹ * F P W j (n / p) else 0 := by
  rw [F, nu_succ hp, Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp' => ?_
  by_cases hd : p ∣ n
  · rw [ite_eq_left hd, ite_eq_left hd]
    obtain ⟨m,rfl⟩ := hd
    rw [Nat.mul_div_cancel_left m (hp p hp').pos, hact p hp', hw p hp', F]
    push_cast
    ring
  · rw [ite_eq_right hd, ite_eq_right hd, Complex.ofReal_zero, mul_zero]

theorem F_one {rowTag : ℕ} [σ₀ : Signal rowTag] {P : Finset ℕ} {W : ℕ → ℝ} (hp : ∀ p ∈ P, Nat.Prime p) (n : ℕ) :
    F P W 1 n = signalAt n * W n * mark P n := by rw [F, nu_one hp]

end ArrayChowla.Levels.Band
end
end

-- Chowla.Levels.Recurrence
/-! # The exact harmonic recurrence for ordered prime products

Harmonic sums are over the naturals. Division by zero contributes zero,
so the effective domain is precisely the positive integers.
-/

-- A different signal can be used at each outer scale. A global instance
-- would identify those choices and make uniformity impossible to state.
noncomputable section
noncomputable section
open Function

namespace ArrayChowla.Levels

open scoped ComplexConjugate


/-- Real part of the harmonic pairing for complex sequences. -/
def pairing (f a : ℕ → ℂ) : ℝ :=
  ∑' n : ℕ, (f n * conj (a n)).re / (n : ℝ)

namespace Band

/-- Weighted lowering includes the conjugate phase at each prime. -/
def U {rowTag : ℕ} [σ₀ : Signal rowTag] (P : Finset ℕ) (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ p ∈ P, weight P p • (conj (rot p) • a (p*n))

theorem U_eq {rowTag : ℕ} [σ₀ : Signal rowTag] (P : Finset ℕ) (a : ℕ → ℂ) (n : ℕ) :
    U P a n = ∑ p ∈ P, weight P p • (conj (rot p) • a (p*n)) := rfl

theorem finite_U {rowTag : ℕ} [σ₀ : Signal rowTag] {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p)
    {a : ℕ → ℂ} (ha : HasFiniteSupport a) : HasFiniteSupport (U P a) := by
  refine Set.Finite.subset
    (P.finite_toSet.biUnion (fun p h => ha.fun_comp_of_injective
      (show Injective (fun n : ℕ => p*n) from fun _ _ e => Nat.mul_left_cancel (hp p h).pos e)))
    ?_
  intro n hn
  by_contra h
  apply hn
  refine Finset.sum_eq_zero fun p hmem => ?_
  have hz : a (p*n) = 0 := by
    by_contra hne
    exact h (Set.mem_iUnion.mpr ⟨p, Set.mem_iUnion.mpr ⟨hmem, hne⟩⟩)
  rw [hz, smul_zero, smul_zero]


theorem summable_pairing (f : ℕ → ℂ) {a : ℕ → ℂ} (ha : HasFiniteSupport a) :
    Summable fun n : ℕ => (f n * conj (a n)).re / (n : ℝ) := by
  apply summable_of_hasFiniteSupport
  refine Set.Finite.subset ha fun n hn => ?_
  intro hz
  exact hn (by simp [hz])

end Band

namespace Harmonic
open Band

/-- Harmonic complex inner product, linear in the first entry. -/
def ip (a b : ℕ → ℂ) : ℂ := ∑' n : ℕ, a n * conj (b n) / (n:ℂ)


theorem re_ip_real (f : ℕ → ℂ) {b : ℕ → ℂ} (hb : HasFiniteSupport b) :
    (ip f b).re = pairing f b := by
  classical
  let S := (show (support b).Finite from hb).toFinset
  have hs (n : ℕ) (hn : n ∉ S) : b n = 0 := by simpa [S] using hn
  rw [ip, tsum_eq_sum (s := S) (fun n hn => by simp [hs n hn]),
    Complex.re_sum, pairing, tsum_eq_sum (s := S) (fun n hn => by simp [hs n hn])]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← Complex.ofReal_natCast, Complex.div_ofReal_re]

/-- The operator adjoint to lowering in harmonic weights. -/
def transport {rowTag : ℕ} [σ₀ : Signal rowTag] (P : Finset ℕ) (f : (ℕ → ℂ)) (n : ℕ) : ℂ :=
  ∑ p ∈ P, if p ∣ n then rot p * (mass P:ℂ)⁻¹ * f (n/p) else 0

private theorem transport_term {rowTag : ℕ} [σ₀ : Signal rowTag] (P : Finset ℕ) {p : ℕ} (hp : 0 < p) (f a : (ℕ → ℂ)) :
    (∑' n : ℕ, (if p ∣ n then rot p * (mass P:ℂ)⁻¹ * f (n/p) else 0) *
      conj (a n) / (n:ℂ)) =
      ∑' n : ℕ, f n * conj (weight P p • (conj (rot p) • a (p*n))) / (n:ℂ) := by
  let g (n : ℕ) := (if p ∣ n then rot p * (mass P:ℂ)⁻¹ * f (n/p) else 0) *
    conj (a n) / (n:ℂ)
  have hinj : Injective (fun m : ℕ => p*m) := fun _ _ e => Nat.mul_left_cancel hp e
  have hs : support g ⊆ Set.range (fun m : ℕ => p*m) := by
    intro n hn
    by_cases hd : p ∣ n
    · obtain ⟨m,rfl⟩ := hd
      exact ⟨m,rfl⟩
    · exact (hn (by simp [g,hd])).elim
  rw [← hinj.tsum_eq hs]
  refine tsum_congr fun n => ?_
  simp only [g,dvd_mul_right,↓reduceIte,Nat.mul_div_cancel_left n hp,Nat.cast_mul,
    Complex.real_smul,smul_eq_mul,map_mul,starRingEnd_self_apply,Complex.conj_ofReal,weight,div_eq_mul_inv,mul_inv_rev]
  push_cast
  ring

theorem ip_summable (f : (ℕ → ℂ)) {a : (ℕ → ℂ)} (ha : HasFiniteSupport a) :
    Summable fun n : ℕ => f n * conj (a n) / (n:ℂ) := by
  apply summable_of_hasFiniteSupport
  refine Set.Finite.subset ha fun n hn => ?_
  intro hz
  exact hn (by simp [hz])

variable {P Q : Finset ℕ} {a f : (ℕ → ℂ)}

theorem ip_transport {rowTag : ℕ} [σ₀ : Signal rowTag] (hp : ∀ p ∈ P, Nat.Prime p) (ha : HasFiniteSupport a) :
    ip (transport P f) a = ip f (U P a) := by
  let g (p n : ℕ) := if p ∣ n then rot p * (mass P:ℂ)⁻¹ * f (n/p) else 0
  have hl (p : ℕ) (_ : p ∈ P) :
      Summable fun n : ℕ => g p n * conj (a n) / (n:ℂ) := ip_summable (g p) ha
  have hr (p : ℕ) (hmem : p ∈ P) :
      Summable fun n : ℕ => f n * conj (weight P p • (conj (rot p) • a (p*n))) / (n:ℂ) := by
    have hinj : Injective (fun n : ℕ => p*n) := fun _ _ e => Nat.mul_left_cancel (hp p hmem).pos e
    have hfin : HasFiniteSupport fun n : ℕ => weight P p • (conj (rot p) • a (p*n)) :=
      HasFiniteSupport.smul_right (fun _ => weight P p)
        (HasFiniteSupport.smul_right (fun _ => conj (rot p)) (ha.fun_comp_of_injective hinj))
    exact ip_summable f hfin
  calc
    _ = ∑' n : ℕ, ∑ p ∈ P, g p n * conj (a n) / (n:ℂ) := by
      refine tsum_congr fun n => ?_
      simp only [g,transport,Finset.sum_mul,Finset.sum_div]
    _ = ∑ p ∈ P, ∑' n : ℕ, g p n * conj (a n) / (n:ℂ) :=
      Summable.tsum_finsetSum hl
    _ = ∑ p ∈ P, ∑' n : ℕ, f n * conj (weight P p • (conj (rot p) • a (p*n))) / (n:ℂ) :=
      Finset.sum_congr rfl fun p hm => transport_term P (hp p hm).pos f a
    _ = ∑' n : ℕ, ∑ p ∈ P, f n * conj (weight P p • (conj (rot p) • a (p*n))) / (n:ℂ) :=
      (Summable.tsum_finsetSum hr).symm
    _ = _ := by
      refine tsum_congr fun n => ?_
      simp only [U,map_sum,Finset.mul_sum,Finset.sum_div]

/-- Full complex version of the exact ordered-prime recurrence. -/
theorem ip_recurrence {rowTag : ℕ} [σ₀ : Signal rowTag] (hact : Acts P) (hp : ∀ p ∈ P, Nat.Prime p) (hq : ∀ q ∈ Q, Nat.Prime q)
    (hd : Disjoint P Q) (j : ℕ) (ha : HasFiniteSupport a) :
    ip (fun n => (F P (mark Q) (j+1) n : ℂ)) a =
      ip (fun n => (F P (mark Q) j n : ℂ)) (U P a) := by
  rw [← ip_transport hp ha]
  congr 1
  funext n
  exact F_succ hact hp (fun _ hm => mark_mul hp hq hd hm) j n

end Harmonic

open Harmonic in
theorem Band.recurrence {rowTag : ℕ} [σ₀ : Signal rowTag] {P Q : Finset ℕ} (hact : Acts P) (hp : ∀ p ∈ P, Nat.Prime p)
    (hq : ∀ q ∈ Q, Nat.Prime q) (hd : Disjoint P Q)
    (j : ℕ) {a : ℕ → ℂ} (ha : HasFiniteSupport a) :
    pairing (F P (mark Q) (j+1)) a = pairing (F P (mark Q) j) (U P a) := by
  rw [← re_ip_real _ ha, ← re_ip_real _ (finite_U hp ha), ip_recurrence hact hp hq hd j ha]

end ArrayChowla.Levels
end
end

-- Chowla.Law.Basic
/-! # Ordinary cutoff laws

The time interval `(0,b]` is sampled on the grid `n/X`, with mass `1/X`
at each point. An ultrafilter fixes all the bounded statistics simultaneously.
-/

noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
namespace ArrayChowla.Law

structure Cut where
  U : Ultrafilter ℕ
  large : (U : Filter ℕ) ≤ atTop
  /-- Bounded real letter at the stage and integer site of the sample. -/
  y : ℕ → ℕ → ℝ
  unit : ∀ X n, |y X n| ≤ 1
  /-- The identities are eventually exact at each fixed dilation. -/
  scale : ∀ d : ℕ, 0 < d → ∀ᶠ X in atTop, ∀ n, y X (d*n) = L d * y X n

abbrev Obs := ℕ → ℕ → ℝ

def Bdd (f : Obs) : Prop := ∃ C : ℝ, ∀ X n, |f X n| ≤ C

def UnitBound (f : Obs) : Prop := ∀ X n, |f X n| ≤ 1

def raw (b : ℕ) (f : Obs) (X : ℕ) : ℝ :=
  (∑ i ∈ range (b*X), f X (i+1)) / (X:ℝ)

def I (u : Cut) (b : ℕ) (f : Obs) : ℝ :=
  limUnder (u.U : Filter ℕ) (raw b f)

variable {f g : Obs} {C : ℝ}

theorem UnitBound.bdd (hf : UnitBound f) : Bdd f := ⟨1, hf⟩

theorem Cut.unit_y (u : Cut) : UnitBound u.y := u.unit

theorem Cut.bdd_y (u : Cut) : Bdd u.y := u.unit_y.bdd

theorem bdd_const (c : ℝ) : Bdd fun _ _ => c := ⟨|c|, fun _ _ => le_rfl⟩

theorem Bdd.add (hf : Bdd f) (hg : Bdd g) : Bdd fun X n => f X n + g X n := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  exact ⟨a+b, fun X n => (abs_add_le _ _).trans (add_le_add (ha X n) (hb X n))⟩

theorem Bdd.sub (hf : Bdd f) (hg : Bdd g) : Bdd fun X n => f X n - g X n := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  exact ⟨a+b, fun X n => (abs_sub _ _).trans (add_le_add (ha X n) (hb X n))⟩

theorem Bdd.mul (hf : Bdd f) (hg : Bdd g) : Bdd fun X n => f X n * g X n := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine ⟨a*b, fun X n => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (ha X n) (hb X n) (abs_nonneg _) ((abs_nonneg _).trans (ha X n))

theorem Bdd.abs (hf : Bdd f) : Bdd fun X n => |f X n| := by
  obtain ⟨a, ha⟩ := hf
  exact ⟨a, fun X n => (abs_abs _).le.trans (ha X n)⟩

theorem Bdd.sq (hf : Bdd f) : Bdd fun X n => (f X n)^2 := by
  simp only [pow_two]
  exact hf.mul hf

theorem Bdd.comp (hf : Bdd f) (p : ℕ → ℕ) : Bdd fun X n => f X (p n) := by
  obtain ⟨a, ha⟩ := hf
  exact ⟨a, fun X n => ha X _⟩

theorem bdd_sum {α : Type*} (s : Finset α) (F : α → Obs)
    (h : ∀ a ∈ s, Bdd (F a)) : Bdd fun X n => ∑ a ∈ s, F a X n := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using bdd_const 0
  | @insert a s ha ih =>
    rw [forall_mem_insert] at h
    simp only [sum_insert ha]
    exact h.1.add (ih h.2)

theorem abs_raw (b : ℕ) (hf : ∀ X n, |f X n| ≤ C) (X : ℕ) (hX : 0 < X) :
    |raw b f X| ≤ b * C := by
  rw [raw, abs_div, Nat.abs_cast, div_le_iff₀ (by positivity : (0:ℝ) < X)]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_card_nsmul (range (b*X)) (fun i => |f X (i+1)|) C (fun i _ => hf _ _)).trans
  rw [card_range, nsmul_eq_mul, Nat.cast_mul]
  exact le_of_eq (by ring)

theorem tendsto_I (u : Cut) (b : ℕ) (hf : Bdd f) :
    Tendsto (raw b f) (u.U : Filter ℕ) (𝓝 (I u b f)) := by
  obtain ⟨a, ha⟩ := hf
  apply tendsto_nhds_limUnder
  have hm : Set.Icc (-((b:ℝ)*a)) (b*a) ∈ u.U.map (raw b f) := by
    change ∀ᶠ X in (u.U : Filter ℕ), raw b f X ∈ Set.Icc _ _
    filter_upwards [(eventually_gt_atTop 0).filter_mono u.large] with X hX
    exact abs_le.mp (abs_raw b ha X hX)
  obtain ⟨x, _, hx⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hm
  exact ⟨x, hx⟩

end ArrayChowla.Law
end
end

-- Chowla.Law.Reads
/-! # Finite observations of real arrays

The two natural-number inputs are the scale and the sampled integer. A site of a
sign query is its rational intercept divided by its positive integral slope.
-/

noncomputable section

namespace ArrayChowla.Law
open Filter

/-- A finite-alphabet array with the fixed-dilation law of a real signal.
Several queries of this kind are allowed in a single observation. -/
structure Query (g : ℕ → ℕ → ℝ) : Prop where
  finite : (Set.range (Function.uncurry g)).Finite
  scale : ∀ d : ℕ, 0 < d → ∀ᶠ X in atTop, ∀ n, g X (d*n) = L d * g X n

/-- Pullback at a multiple of d, with exact reading even at the finite
initial stages where no dilation identity was required. -/
theorem Query.pull {g : ℕ → ℕ → ℝ} (h : Query g) (d : ℕ) (hd : 0 < d) :
    ∃ k, Query k ∧ ∀ X m, k X (d*m) = g X m := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.scale d hd)
  let k : ℕ → ℕ → ℝ := fun X n => if N ≤ X then g X n / L d else g X (n/d)
  refine ⟨k, ⟨?_,?_⟩,?_⟩
  · refine (h.finite.union (h.finite.image (fun x => x/L d))).subset ?_
    rintro _ ⟨⟨X,n⟩,rfl⟩
    change k X n ∈ _
    unfold k
    split
    · exact .inr ⟨g X n, ⟨(X,n),rfl⟩,rfl⟩
    · exact .inl ⟨(X,n/d),rfl⟩
  · intro e he
    filter_upwards [eventually_ge_atTop N,h.scale e he] with X hx hs n
    simp only [k,ite_eq_left hx, hs n,mul_div_assoc]
  · intro X m
    have hL : L d ≠ 0 := Int.cast_ne_zero.mpr (ArithmeticFunction.liouville_ne_zero hd.ne')
    unfold k
    split
    next h => rw [hN X h m, mul_div_cancel_left₀ _ hL]
    exact congrArg (g X) (Nat.mul_div_cancel_left _ hd)


/-- A real observation formed from finite residue and time tests, together with
finite-alphabet queries at sites from `J`. -/
inductive Reads (J : Finset ℚ) : (ℕ → ℕ → ℝ) → Prop where
  | const (a : ℝ) : Reads J (fun _ _ => a)
  | residue (q : ℕ) (hq : 0 < q) (F : ℕ → ℝ) :
      Reads J (fun _ n => F (n % q))
  | threshold (a b : ℕ) (c : ℤ) :
      Reads J (fun X n => if (a : ℤ) * n ≤ (b : ℤ) * X + c then 1 else 0)
  | sign (y : ℕ → ℕ → ℝ) (hy : Query y) (a : ℕ) (c : ℤ) (ha : 0 < a) (hc : (c : ℚ) / a ∈ J) :
      Reads J (fun X n => y X (((a : ℤ) * n + c).toNat))
  | map {f : ℕ → ℕ → ℝ} (hf : Reads J f) (F : ℝ → ℝ) :
      Reads J (fun X n => F (f X n))
  | map₂ {f g : ℕ → ℕ → ℝ} (hf : Reads J f) (hg : Reads J g) (F : ℝ → ℝ → ℝ) :
      Reads J (fun X n => F (f X n) (g X n))

/-- The observation can be read without querying any sign in `E`. -/
def Exterior (E : Finset ℚ) (f : ℕ → ℕ → ℝ) : Prop :=
  ∃ J : Finset ℚ, Disjoint J E ∧ Reads J f


variable {J K E : Finset ℚ} {f g : ℕ → ℕ → ℝ}

namespace Reads

theorem mono (hf : Reads J f) (hJK : J ⊆ K) : Reads K f := by
  induction hf with
  | const a => exact .const a
  | residue q hq F => exact .residue q hq F
  | threshold a b c => exact .threshold a b c
  | sign y hy a c ha hc => exact .sign y hy a c ha (hJK hc)
  | map _ F ih => exact ih.map F
  | map₂ _ _ F ih ig => exact ih.map₂ ig F

theorem add (hf : Reads J f) (hg : Reads J g) :
    Reads J (fun X n => f X n + g X n) := hf.map₂ hg (· + ·)

theorem sub (hf : Reads J f) (hg : Reads J g) :
    Reads J (fun X n => f X n - g X n) := hf.map₂ hg (· - ·)

theorem mul (hf : Reads J f) (hg : Reads J g) :
    Reads J (fun X n => f X n * g X n) := hf.map₂ hg (· * ·)

theorem neg (hf : Reads J f) : Reads J (fun X n => -f X n) := hf.map (-·)

theorem sum {ι : Type*} (s : Finset ι) {F : ι → ℕ → ℕ → ℝ}
    (hF : ∀ i ∈ s, Reads J (F i)) :
    Reads J (fun X n => ∑ i ∈ s, F i X n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Reads.const (J := J) 0)
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self ..)).add
      (ih (fun i hi => hF i (Finset.mem_insert_of_mem hi)))

theorem prod {ι : Type*} (s : Finset ι) {F : ι → ℕ → ℕ → ℝ}
    (hF : ∀ i ∈ s, Reads J (F i)) :
    Reads J (fun X n => ∏ i ∈ s, F i X n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Reads.const (J := J) 1)
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hF a (Finset.mem_insert_self ..)).mul
      (ih (fun i hi => hF i (Finset.mem_insert_of_mem hi)))

theorem finite_range (hf : Reads J f) :
    (Set.range (Function.uncurry f)).Finite := by
  induction hf with
  | const a =>
    exact (Set.finite_singleton a).subset (by rintro _ ⟨x, rfl⟩; rfl)
  | residue q hq F =>
    refine ((Finset.range q).finite_toSet.image F).subset ?_
    rintro _ ⟨⟨X, n⟩, rfl⟩
    exact ⟨n % q, Finset.mem_range.mpr (Nat.mod_lt _ hq), rfl⟩
  | threshold a b c =>
    refine (Set.Finite.insert (1 : ℝ) (Set.finite_singleton 0)).subset ?_
    rintro _ ⟨⟨X, n⟩, rfl⟩
    change (if (a : ℤ) * n ≤ (b : ℤ) * X + c then (1 : ℝ) else 0) ∈ _
    split <;> simp
  | sign y hy a c ha hc =>
    refine hy.finite.subset ?_
    rintro _ ⟨⟨X,n⟩,rfl⟩
    exact ⟨(X,((a : ℤ) * n + c).toNat),rfl⟩
  | map _ F ih =>
    refine (ih.image F).subset ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨_, ⟨x, rfl⟩, rfl⟩
  | map₂ _ _ F ih ig =>
    refine ((ih.prod ig).image (Function.uncurry F)).subset ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨(_, _), ⟨⟨x, rfl⟩, ⟨x, rfl⟩⟩, rfl⟩

end Reads


namespace Reads

private theorem nat_mul_toNat (d : ℕ) (u : ℤ) :
    ((d : ℤ) * u).toNat = d * u.toNat := by
  rcases le_total 0 u with hu | hu
  · rw [Int.toNat_mul (Int.natCast_nonneg _) hu, Int.toNat_natCast]
  · rw [Int.toNat_of_nonpos hu, Nat.mul_zero,
        Int.toNat_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) hu)]

private theorem affine_residue {u d n m : ℕ} (hd : 0 < d) (v : ℤ)
    (he : (d : ℤ) * m = (u : ℤ) * n + v) (q : ℕ) :
    ((((u : ℤ) * (n % (d * q) : ℕ) + v) % (d * q : ℕ)).toNat / d) = m % q := by
  have hr : ((u : ℤ) * (n % (d * q) : ℕ) + v) % (d * q : ℕ) =
      ((u : ℤ) * n + v) % (d * q : ℕ) := by
    rw [Int.natCast_emod]
    conv_lhs => rw [Int.add_emod, Int.mul_emod, Int.emod_emod]
    conv_rhs => rw [Int.add_emod, Int.mul_emod]
  rw [hr, ← he, ← Int.natCast_mul, ← Int.natCast_emod, Int.toNat_natCast,
      Nat.mod_mul_right_div_self, Nat.mul_div_cancel_left _ hd]

private theorem affine_threshold {u d n m : ℕ} (hd : 0 < d) (v : ℤ)
    (he : (d : ℤ) * m = (u : ℤ) * n + v) (a b X : ℕ) (c : ℤ) :
    ((↑(a * u : ℕ) : ℤ) * n ≤ (↑(d * b : ℕ) : ℤ) * X + (d * c - a * v)) ↔
      (a : ℤ) * m ≤ (b : ℤ) * X + c := by
  have hd' : (0 : ℤ) < d := by omega
  conv_rhs =>
    rw [← mul_le_mul_iff_right₀ hd', mul_left_comm (d : ℤ) (a : ℤ) (m : ℤ), he,
        mul_add, mul_add, ← mul_assoc, ← mul_assoc]
  rw [Int.natCast_mul, Int.natCast_mul]
  omega

/-- On any set where `φ(n) = (u n + v) / d` exactly, the original observation
can be read at `φ(n)` using only the transformed sites. The extension outside
that set is unspecified. -/
theorem affineOn (hf : Reads J f) {u d : ℕ} (hu : 0 < u) (hd : 0 < d)
    (v : ℤ) (φ : ℕ → ℕ) (P : ℕ → Prop)
    (he : ∀ n, P n → (d : ℤ) * φ n = (u : ℤ) * n + v) :
    ∃ g, Reads (J.image (fun r => ((d : ℚ) * r + v) / u)) g ∧
      ∀ X n, P n → g X n = f X (φ n) := by
  induction hf with
  | const a => exact ⟨_, .const a, fun _ _ _ => rfl⟩
  | residue q hq F =>
    refine ⟨_, .residue (d * q) (Nat.mul_pos hd hq)
      (fun t => F ((((u : ℤ) * t + v) % (d * q : ℕ)).toNat / d)), ?_⟩
    exact fun _ n hn => congrArg F (affine_residue hd v (he n hn) q)
  | threshold a b c =>
    refine ⟨_, .threshold (a*u) (d*b) (d*c-a*v), ?_⟩
    intro X n hn
    simp only [affine_threshold hd v (he n hn) a b X c]
  | sign y hy a c ha hc =>
    have hm : (↑(a * v + d * c : ℤ) : ℚ) / (a * u : ℕ) ∈
        J.image (fun r => ((d : ℚ) * r + v) / u) := by
      refine Finset.mem_image.mpr ⟨(c : ℚ) / a, hc, ?_⟩
      have ha' : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
      rw [Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
          Nat.cast_mul, div_mul_eq_div_div, add_div _ _ (a : ℚ), mul_div_cancel_left₀ _ ha',
          mul_div_assoc (d : ℚ), add_comm (v : ℚ)]
    obtain ⟨k,hk,hkd⟩ := hy.pull d hd
    refine ⟨_, Reads.sign k hk (a*u) (a*v+d*c) (Nat.mul_pos ha hu) hm, ?_⟩
    intro X n hn
    have eq : (↑(a * u : ℕ) : ℤ) * n + (a * v + d * c) =
        (d : ℤ) * (a * (φ n : ℤ) + c) := by
      rw [Int.natCast_mul, mul_add (d : ℤ), mul_left_comm (d : ℤ) (a : ℤ) (φ n : ℤ), he n hn]
      ring
    rw [eq, nat_mul_toNat,hkd]
  | map _ F ih =>
    obtain ⟨g, hg, eg⟩ := ih
    exact ⟨_, hg.map F, fun X n hn => congrArg F (eg X n hn)⟩
  | map₂ _ _ F ih ih' =>
    obtain ⟨g, hg, eg⟩ := ih
    obtain ⟨g', hg', eg'⟩ := ih'
    exact ⟨_, hg.map₂ hg' F, fun X n hn => congrArg₂ F (eg X n hn) (eg' X n hn)⟩

end Reads


namespace Reads

/-- Restrict a pullback to a readable domain and set it to zero elsewhere. -/
theorem affine (hf : Reads J f) {u d : ℕ} (hu : 0 < u) (hd : 0 < d)
    (v : ℤ) (φ : ℕ → ℕ) (P : ℕ → Prop) [DecidablePred P]
    (he : ∀ n, P n → (d : ℤ) * φ n = (u : ℤ) * n + v)
    (hP : Reads ∅ (fun _ n => if P n then 1 else 0)) :
    Reads (J.image (fun r => ((d : ℚ) * r + v) / u))
      (fun X n => if P n then f X (φ n) else 0) := by
  obtain ⟨g, hg, eg⟩ := hf.affineOn hu hd v φ P he
  have eq : (fun X n => if P n then f X (φ n) else (0 : ℝ)) =
      (fun X n => (if P n then (1 : ℝ) else 0) * g X n) := by
    funext X n
    by_cases hn : P n
    · simp only [ite_eq_left hn, eg X n hn, one_mul]
    · simp only [ite_eq_right hn, zero_mul]
  rw [eq]
  exact (hP.mono (Finset.empty_subset _)).mul hg

theorem dvd {d : ℕ} (hd : 0 < d) :
    Reads J (fun _ n => if d ∣ n then 1 else 0) := by
  simpa only [Nat.dvd_iff_mod_eq_zero] using
    (Reads.residue (J := J) d hd (fun r => if r = 0 then 1 else 0))

theorem shift (hf : Reads J f) (i : ℕ) :
    Reads (J.image (fun r => r + i)) (fun X n => f X (n+i)) := by
  simpa using hf.affine (u := 1) (d := 1) Nat.one_pos Nat.one_pos i
    (fun n => n+i) (fun _ => True) (by intros; simp)
    (by simpa using Reads.const (J := ∅) 1)

theorem shiftSub (hf : Reads J f) (i : ℕ) :
    Reads (J.image (fun r => r - i)) (fun X n => if i ≤ n then f X (n-i) else 0) := by
  have hb : Reads ∅ (fun _ n => if i ≤ n then 1 else 0) := by
    have he : (fun _ : ℕ => fun n : ℕ => if i ≤ n then (1 : ℝ) else 0) =
        (fun X : ℕ => fun n : ℕ =>
          1 - (if (↑(1 : ℕ) : ℤ) * n ≤ (↑(0 : ℕ) : ℤ) * X + (i - 1 : ℤ)
            then (1 : ℝ) else 0)) := by
      funext X n
      simp only [Nat.cast_one, Nat.cast_zero, one_mul, zero_mul, zero_add]
      split <;> split <;> simp <;> omega
    rw [he]
    exact (Reads.threshold 1 0 (i-1 : ℤ)).map (fun x => 1-x)
  simpa only [Nat.cast_one, Int.cast_neg, Int.cast_natCast, one_mul, div_one,
    ← sub_eq_add_neg] using hf.affine (u := 1) (d := 1) Nat.one_pos Nat.one_pos
      (-(i : ℤ)) (fun n => n-i) (fun n => i ≤ n) (by intros; simp; omega) hb

theorem dilate (hf : Reads J f) {d : ℕ} (hd : 0 < d) :
    Reads (J.image (fun r => r / d)) (fun X n => f X (d*n)) := by
  simpa using hf.affine hd (d := 1) Nat.one_pos 0
    (fun n => d*n) (fun _ => True) (by intros; simp)
    (by simpa using Reads.const (J := ∅) 1)

theorem divide (hf : Reads J f) {d : ℕ} (hd : 0 < d) :
    Reads (J.image (fun r => d * r)) (fun X n => if d ∣ n then f X (n/d) else 0) := by
  simpa using hf.affine (u := 1) Nat.one_pos hd 0
    (fun n => n/d) (fun n => d ∣ n) (by
      intro n hn
      simp only [Nat.cast_one, one_mul, add_zero, ← Int.natCast_mul, Nat.mul_div_cancel' hn])
    (Reads.dvd hd)

theorem swap (hf : Reads J f) {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    Reads (J.image (fun r => (p : ℚ) / q * r))
      (fun X n => if p ∣ n then f X (q*(n/p)) else 0) := by
  simpa only [Finset.image_image, Function.comp_def, div_eq_mul_inv, mul_assoc,
    mul_comm ((q : ℚ)⁻¹)] using (hf.dilate hq).divide hp

end Reads

end ArrayChowla.Law
end

-- Chowla.Law.Integral
/-! # Linearity and order for the ordinary law -/

noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
namespace ArrayChowla.Law

variable (u : Cut) (b : ℕ) {f g : Obs}

@[simp] theorem I_const (a : ℝ) : I u b (fun _ _ => a) = b * a := by
  apply tendsto_nhds_unique (tendsto_I u b (bdd_const a))
  apply tendsto_const_nhds.congr'
  filter_upwards [(eventually_gt_atTop 0).filter_mono u.large] with X hX
  simp only [raw, sum_const, card_range, nsmul_eq_mul, Nat.cast_mul]
  rw [eq_div_iff (by positivity : (X:ℝ) ≠ 0)]
  ring

@[simp] theorem I_zero : I u b (fun _ _ => 0) = 0 := by simp

theorem I_add (hf : Bdd f) (hg : Bdd g) :
    I u b (fun X n => f X n + g X n) = I u b f + I u b g := by
  apply tendsto_nhds_unique (tendsto_I u b (hf.add hg))
  unfold raw
  simpa only [raw, sum_add_distrib, add_div] using (tendsto_I u b hf).add (tendsto_I u b hg)

theorem I_sub (hf : Bdd f) (hg : Bdd g) :
    I u b (fun X n => f X n - g X n) = I u b f - I u b g := by
  apply tendsto_nhds_unique (tendsto_I u b (hf.sub hg))
  unfold raw
  simpa only [raw, sum_sub_distrib, sub_div] using (tendsto_I u b hf).sub (tendsto_I u b hg)

theorem I_const_mul (c : ℝ) (hf : Bdd f) :
    I u b (fun X n => c * f X n) = c * I u b f := by
  apply tendsto_nhds_unique (tendsto_I u b ((bdd_const c).mul hf))
  unfold raw
  simpa only [raw, ← mul_sum, mul_div_assoc] using (tendsto_I u b hf).const_mul c

theorem I_mul_const (hf : Bdd f) (c : ℝ) :
    I u b (fun X n => f X n * c) = I u b f * c := by
  simp only [mul_comm _ c]
  exact I_const_mul u b c hf

theorem I_sum {α : Type*} (s : Finset α) (F : α → Obs) (h : ∀ a ∈ s, Bdd (F a)) :
    I u b (fun X n => ∑ a ∈ s, F a X n) = ∑ a ∈ s, I u b (F a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [forall_mem_insert] at h
    simp only [sum_insert ha, I_add u b h.1 (bdd_sum s F h.2), ih h.2]

theorem I_le (hf : Bdd f) (hg : Bdd g)
    (h : ∀ X n, 0 < n → n ≤ b*X → f X n ≤ g X n) :
    I u b f ≤ I u b g := by
  apply le_of_tendsto_of_tendsto (tendsto_I u b hf) (tendsto_I u b hg)
  exact Eventually.of_forall fun X =>
    div_le_div_of_nonneg_right
      (sum_le_sum fun i hi => h X (i+1) (by omega) (mem_range.mp hi)) (Nat.cast_nonneg X)

theorem I_mono (hf : Bdd f) (hg : Bdd g) (h : ∀ X n, f X n ≤ g X n) :
    I u b f ≤ I u b g := I_le u b hf hg fun X n _ _ => h X n

theorem I_congr (h : ∀ X n, 0 < n → n ≤ b*X → f X n = g X n) :
    I u b f = I u b g := by
  have he : raw b f = raw b g := by
    funext X
    exact congrArg (· / (X:ℝ)) (sum_congr rfl fun i hi => h X (i+1) (by omega) (mem_range.mp hi))
  unfold I
  rw [he]

theorem I_nonneg (hf : Bdd f) (h : ∀ X n, 0 ≤ f X n) : 0 ≤ I u b f := by
  simpa using I_mono u b (bdd_const 0) hf h

theorem abs_I_le (hf : Bdd f) : |I u b f| ≤ I u b (fun X n => |f X n|) := by
  apply le_of_tendsto_of_tendsto (tendsto_I u b hf).abs (tendsto_I u b hf.abs)
  filter_upwards with X
  simp only [raw, abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

theorem I_abs_bound {C : ℝ} (hf : ∀ X n, |f X n| ≤ C) : |I u b f| ≤ b * C := by
  apply (abs_I_le u b ⟨C, hf⟩).trans
  simpa using I_mono u b (Bdd.abs ⟨C, hf⟩) (bdd_const C) hf

end ArrayChowla.Law
end
end

-- Chowla.Law.Cylinders
/-! # Exterior observations

The forbidden set is finite. Taking products and applying arbitrary maps to
finite collections of exterior observations therefore preserve omission of
that entire set. Affine pullback moves the forbidden sites along with the
sites that are read.
-/

noncomputable section

namespace ArrayChowla.Law

variable {J E E' : Finset ℚ} {f g : ℕ → ℕ → ℝ}

theorem Reads.exterior (hf : Reads J f) (hd : Disjoint J E) :
    Exterior E f := ⟨J, hd, hf⟩

theorem Reads.base (hf : Reads ∅ f) : Exterior E f :=
  hf.exterior (by simp)

theorem Reads.signNat (hy : Query f) (i : ℕ) (hi : (i : ℚ) ∈ J) :
    Reads J (fun X n => f X (n+i)) := by
  simpa only [Nat.cast_one, one_mul, ← Int.natCast_add, Int.toNat_natCast] using
    (Reads.sign (J := J) f hy 1 i Nat.one_pos (by simpa using hi))

theorem Reads.restrict (hf : Reads J f) (a : ℕ) :
    Reads J (fun X n => if n ≤ a*X then f X n else 0) := by
  have h := (Reads.threshold (J := J) 1 a 0).mul hf
  simpa only [Nat.cast_one, one_mul, add_zero, ← Int.natCast_mul,
              Int.ofNat_le, ite_mul, zero_mul] using h

theorem Reads.restrictDvd (hf : Reads J f) {d : ℕ} (hd : 0 < d) :
    Reads J (fun X n => if d ∣ n then f X n else 0) := by
  simpa only [ite_mul, one_mul, zero_mul] using (Reads.dvd hd).mul hf

namespace Exterior

theorem mono (hf : Exterior E f) (he : E' ⊆ E) : Exterior E' f := by
  obtain ⟨J, hJ, hj⟩ := hf
  exact hj.exterior (hJ.mono_right he)

theorem const (a : ℝ) : Exterior E (fun _ _ => a) :=
  (Reads.const a).base

theorem residue (q : ℕ) (hq : 0 < q) (F : ℕ → ℝ) :
    Exterior E (fun _ n => F (n % q)) :=
  (Reads.residue q hq F).base

theorem dvd {d : ℕ} (hd : 0 < d) :
    Exterior E (fun _ n => if d ∣ n then 1 else 0) :=
  (Reads.dvd hd).base

theorem threshold (a b : ℕ) (c : ℤ) :
    Exterior E (fun X n => if (a : ℤ) * n ≤ (b : ℤ) * X + c then 1 else 0) :=
  (Reads.threshold a b c).base

theorem sign (hy : Query f) (a : ℕ) (c : ℤ) (ha : 0 < a) (hc : (c : ℚ) / a ∉ E) :
    Exterior E (fun X n => f X (((a : ℤ) * n + c).toNat)) :=
  ⟨{(c : ℚ) / a}, Finset.disjoint_singleton_left.mpr hc, .sign f hy a c ha (by simp)⟩

theorem signNat (hy : Query f) (i : ℕ) (hi : (i : ℚ) ∉ E) :
    Exterior E (fun X n => f X (n+i)) :=
  ⟨{(i : ℚ)}, Finset.disjoint_singleton_left.mpr hi, Reads.signNat hy i (by simp)⟩

theorem map (hf : Exterior E f) (F : ℝ → ℝ) :
    Exterior E (fun X n => F (f X n)) := by
  obtain ⟨J, hJ, hj⟩ := hf
  exact (hj.map F).exterior hJ

theorem map₂ (hf : Exterior E f) (hg : Exterior E g) (F : ℝ → ℝ → ℝ) :
    Exterior E (fun X n => F (f X n) (g X n)) := by
  obtain ⟨J, hJ, hj⟩ := hf
  obtain ⟨K, hK, hk⟩ := hg
  refine ⟨J ∪ K, Finset.disjoint_union_left.mpr ⟨hJ, hK⟩, ?_⟩
  exact (hj.mono Finset.subset_union_left).map₂ (hk.mono Finset.subset_union_right) F

theorem add (hf : Exterior E f) (hg : Exterior E g) :
    Exterior E (fun X n => f X n + g X n) := hf.map₂ hg (· + ·)

theorem sub (hf : Exterior E f) (hg : Exterior E g) :
    Exterior E (fun X n => f X n - g X n) := hf.map₂ hg (· - ·)

theorem mul (hf : Exterior E f) (hg : Exterior E g) :
    Exterior E (fun X n => f X n * g X n) := hf.map₂ hg (· * ·)

theorem div (hf : Exterior E f) (hg : Exterior E g) :
    Exterior E (fun X n => f X n / g X n) := hf.map₂ hg (· / ·)

theorem neg (hf : Exterior E f) : Exterior E (fun X n => -f X n) := hf.map (-·)

theorem abs (hf : Exterior E f) : Exterior E (fun X n => |f X n|) := hf.map (fun x => |x|)

theorem sq (hf : Exterior E f) : Exterior E (fun X n => (f X n)^2) := hf.map (· ^ 2)

theorem sum {ι : Type*} (s : Finset ι) {F : ι → ℕ → ℕ → ℝ}
    (hF : ∀ i ∈ s, Exterior E (F i)) :
    Exterior E (fun X n => ∑ i ∈ s, F i X n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Exterior.const (E := E) 0)
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self ..)).add
      (ih (fun i hi => hF i (Finset.mem_insert_of_mem hi)))

theorem prod {ι : Type*} (s : Finset ι) {F : ι → ℕ → ℕ → ℝ}
    (hF : ∀ i ∈ s, Exterior E (F i)) :
    Exterior E (fun X n => ∏ i ∈ s, F i X n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Exterior.const (E := E) 1)
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hF a (Finset.mem_insert_self ..)).mul
      (ih (fun i hi => hF i (Finset.mem_insert_of_mem hi)))

theorem restrict (hf : Exterior E f) (a : ℕ) :
    Exterior E (fun X n => if n ≤ a*X then f X n else 0) := by
  obtain ⟨J, hJ, hj⟩ := hf
  exact (hj.restrict a).exterior hJ

theorem restrictDvd (hf : Exterior E f) {d : ℕ} (hd : 0 < d) :
    Exterior E (fun X n => if d ∣ n then f X n else 0) := by
  obtain ⟨J, hJ, hj⟩ := hf
  exact (hj.restrictDvd hd).exterior hJ

theorem shift (hf : Exterior E f) (i : ℕ) :
    Exterior (E.image (fun r => r + i)) (fun X n => f X (n+i)) := by
  obtain ⟨J, hJ, hj⟩ := hf
  exact (hj.shift i).exterior ((Finset.disjoint_image (fun _ _ => add_right_cancel)).mpr hJ)

theorem shiftSub (hf : Exterior E f) (i : ℕ) :
    Exterior (E.image (fun r => r - i)) (fun X n => if i ≤ n then f X (n-i) else 0) := by
  obtain ⟨J, hJ, hj⟩ := hf
  have hinj : Function.Injective (fun r : ℚ => r - i) := by
    intro a b h
    simpa only [sub_eq_add_neg, add_left_inj] using h
  exact (hj.shiftSub i).exterior ((Finset.disjoint_image hinj).mpr hJ)

theorem dilate_image (hf : Exterior E f) {d : ℕ} (hd : 0 < d) :
    Exterior (E.image (fun r => r / d)) (fun X n => f X (d*n)) := by
  obtain ⟨J, hJ, hj⟩ := hf
  have hinj : Function.Injective (fun r : ℚ => r / d) :=
    fun _ _ => (div_left_inj₀ (Nat.cast_ne_zero.mpr hd.ne')).mp
  exact (hj.dilate hd).exterior ((Finset.disjoint_image hinj).mpr hJ)

theorem divide_image (hf : Exterior E f) {d : ℕ} (hd : 0 < d) :
    Exterior (E.image (fun r => d * r)) (fun X n => if d ∣ n then f X (n/d) else 0) := by
  obtain ⟨J, hJ, hj⟩ := hf
  have hinj : Function.Injective (fun r : ℚ => d * r) :=
    fun _ _ => mul_left_cancel₀ (Nat.cast_ne_zero.mpr hd.ne')
  exact (hj.divide hd).exterior ((Finset.disjoint_image hinj).mpr hJ)

theorem dilate (hf : Exterior {0} f) {d : ℕ} (hd : 0 < d) :
    Exterior {0} (fun X n => f X (d*n)) := by
  simpa using hf.dilate_image hd

theorem divide (hf : Exterior {0} f) {d : ℕ} (hd : 0 < d) :
    Exterior {0} (fun X n => if d ∣ n then f X (n/d) else 0) := by
  simpa using hf.divide_image hd

theorem swap (hf : Exterior {0} f) {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    Exterior {0} (fun X n => if p ∣ n then f X (q*(n/p)) else 0) :=
  (hf.dilate hq).divide hp

end Exterior

end ArrayChowla.Law
end

-- Chowla.Law.Quadratic
/-! # Squared errors of finite predictions -/

noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
namespace ArrayChowla.Law

variable (u : Cut) (b : ℕ) {f g h : Obs}

theorem abs_L_eq {n : ℕ} (hn : 0 < n) : |L n| = 1 := by
  simp [L, ArithmeticFunction.liouville_apply hn.ne', abs_pow]

theorem abs_L (n : ℕ) : |L n| ≤ 1 := by
  by_cases hn : n = 0
  · simp [hn, L]
  exact (abs_L_eq (Nat.pos_of_ne_zero hn)).le

theorem L_mul (d n : ℕ) : L (d*n) = L d * L n := by
  simp [L, ArithmeticFunction.liouville_apply_mul]

theorem L_sq {d : ℕ} (hd : 0 < d) : L d ^ 2 = 1 := by
  rw [← sq_abs, abs_L_eq hd, one_pow]

theorem unit_L : UnitBound fun _ n => L n := fun _ n => abs_L n

theorem bdd_L : Bdd fun _ n => L n := unit_L.bdd

def sqerr (u : Cut) (b : ℕ) (f g : Obs) : ℝ :=
  I u b (fun X n => (f X n - g X n)^2)

def loss (u : Cut) (b : ℕ) (f : Obs) : ℝ := sqerr u b u.y f

theorem sqerr_nonneg (hf : Bdd f) (hg : Bdd g) : 0 ≤ sqerr u b f g :=
  I_nonneg u b (hf.sub hg).sq fun _ _ => sq_nonneg _

theorem loss_nonneg (hf : Bdd f) : 0 ≤ loss u b f := sqerr_nonneg u b u.bdd_y hf

theorem sqerr_comm (f g : Obs) : sqerr u b f g = sqerr u b g f := by
  exact I_congr u b fun _ _ _ _ => sub_sq_comm _ _

def clip (x : ℝ) := max (-1 : ℝ) (min 1 x)

theorem abs_clip (x : ℝ) : |clip x| ≤ 1 :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem clip_dist {x : ℝ} (hx : |x| ≤ 1) (y : ℝ) : |x-clip y| ≤ |x-y| := by
  obtain ⟨lo, hi⟩ := abs_le.mp hx
  rcases le_total y (-1) with h|h
  · rw [clip, max_eq_left ((min_le_right _ _).trans h), abs_of_nonneg (by linarith : 0 ≤ x - -1),
      abs_of_nonneg (by linarith : 0 ≤ x-y)]
    linarith
  rcases le_total y 1 with k|k
  · rw [clip, min_eq_right k, max_eq_right h]
  rw [clip, min_eq_left k, max_eq_right (by norm_num : (-1:ℝ) ≤ 1),
    abs_of_nonpos (by linarith : x-1 ≤ 0), abs_of_nonpos (by linarith : x-y ≤ 0)]
  linarith

theorem unit_clip (f : Obs) : UnitBound fun X n => clip (f X n) := fun _ _ => abs_clip _

theorem loss_clip (hf : Bdd f) : loss u b (fun X n => clip (f X n)) ≤ loss u b f := by
  apply I_mono u b (u.bdd_y.sub (unit_clip f).bdd).sq (u.bdd_y.sub hf).sq
  intro X n
  rw [← sq_abs, ← sq_abs (u.y X n - f X n)]
  exact pow_le_pow_left₀ (abs_nonneg _) (clip_dist (u.unit X n) _) _

theorem loss_midpoint (hf : Bdd f) (hg : Bdd g) :
    4 * loss u b (fun X n => (f X n + g X n) / 2) =
    2 * loss u b f + 2 * loss u b g - sqerr u b f g := by
  have hh : Bdd (fun X n => (f X n + g X n) / 2) := by
    simp only [div_eq_mul_inv]
    exact (hf.add hg).mul (bdd_const _)
  unfold loss sqerr
  rw [← I_const_mul _ _ 4 (u.bdd_y.sub hh).sq, ← I_const_mul _ _ 2 (u.bdd_y.sub hf).sq,
    ← I_const_mul _ _ 2 (u.bdd_y.sub hg).sq]
  have ha := (bdd_const 2).mul (u.bdd_y.sub hf).sq
  have hb := (bdd_const 2).mul (u.bdd_y.sub hg).sq
  rw [← I_add _ _ ha hb, ← I_sub _ _ (ha.add hb) (hf.sub hg).sq]
  exact I_congr _ _ fun _ _ _ _ => by ring

def resid (u : Cut) (b : ℕ) (f g : Obs) : ℝ :=
  I u b (fun X n => (u.y X n - f X n) * g X n)

theorem loss_variation (hf : Bdd f) (hg : Bdd g) (t : ℝ) :
    loss u b (fun X n => f X n + t * g X n) =
    loss u b f - (2*t) * resid u b f g + t^2 * I u b (fun X n => (g X n)^2) := by
  unfold loss sqerr resid
  have ha := (u.bdd_y.sub hf).sq
  have hb := (u.bdd_y.sub hf).mul hg
  rw [← I_const_mul _ _ _ hb, ← I_const_mul _ _ _ hg.sq,
    ← I_sub _ _ ha ((bdd_const _).mul hb),
    ← I_add _ _ (ha.sub ((bdd_const _).mul hb)) ((bdd_const _).mul hg.sq)]
  exact I_congr _ _ fun _ _ _ _ => by ring

/-- Cauchy–Schwarz against the constant function, without normalizing by b. -/
theorem I_sq_le (hf : Bdd f) :
    I u b f ^ 2 ≤ b * I u b (fun X n => (f X n)^2) := by
  apply le_of_tendsto_of_tendsto
    ((tendsto_I u b hf).pow 2) ((tendsto_I u b hf.sq).const_mul (b:ℝ))
  filter_upwards [(eventually_gt_atTop 0).filter_mono u.large] with X hX
  have e := Finset.sum_mul_sq_le_sq_mul_sq (range (b*X)) (fun _ => (1:ℝ))
    (fun i => f X (i+1))
  simp only [one_mul, one_pow, sum_const, card_range, nsmul_eq_mul, Nat.cast_mul, mul_one] at e
  simp only [raw]
  field_simp
  linarith only [e]

theorem I_dist_sq_le (hf : Bdd f) (hg : Bdd g) :
    I u b (fun X n => |f X n - g X n|) ^ 2 ≤ b * sqerr u b f g := by
  simpa only [sq_abs, sqerr] using I_sq_le u b (hf.sub hg).abs

end ArrayChowla.Law
end
end

-- Chowla.Law.Fit
/-! # Optimal prediction from the exterior signs -/

noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
namespace ArrayChowla.Law

variable {u : Cut} {a b : ℕ} {f g : Obs} {δ ε : ℝ}

theorem Reads.bdd {J : Finset ℚ} (hf : Reads J f) : Bdd f := by
  obtain ⟨C, hC⟩ := (hf.finite_range.image (fun x : ℝ => |x|)).bddAbove
  exact ⟨C, fun X n => hC ⟨f X n, ⟨(X,n), rfl⟩, rfl⟩⟩

theorem Exterior.bdd {E : Finset ℚ} (hf : Exterior E f) : Bdd f := by
  obtain ⟨_, _, h⟩ := hf
  exact h.bdd

/-- The squared error of f on the initial segment is within δ of the best exterior prediction. -/
structure Fit (u : Cut) (b : ℕ) (f : Obs) (δ : ℝ) : Prop where
  ext : Exterior {0} f
  bound : UnitBound f
  near : ∀ g : Obs, Exterior {0} g → loss u b f ≤ loss u b g + δ

theorem exists_fit (u : Cut) (b : ℕ) (hδ : 0 < δ) : ∃ f : Obs, Fit u b f δ := by
  let A : Set ℝ := {x | ∃ g : Obs, Exterior {0} g ∧ x = loss u b g}
  have hA : A.Nonempty := ⟨_, fun _ _ => 0, ⟨∅, by simp, Reads.const _⟩, rfl⟩
  have ha : BddBelow A := by
    refine ⟨0, ?_⟩
    rintro x ⟨g, hg, rfl⟩
    exact loss_nonneg u b hg.bdd
  obtain ⟨_, ⟨g, hg, rfl⟩, hg'⟩ := exists_lt_of_csInf_lt hA
    (show sInf A < sInf A + δ from lt_add_of_pos_right _ hδ)
  refine ⟨fun X n => clip (g X n), hg.map _, unit_clip g, ?_⟩
  intro k hk
  exact ((loss_clip u b hg.bdd).trans hg'.le).trans
    (add_le_add_left (csInf_le ha ⟨k, hk, rfl⟩) _)

theorem Fit.nonneg (hf : Fit u b f δ) : 0 ≤ δ := by
  linarith only [hf.near f hf.ext]

theorem Fit.sqerr_le (hf : Fit u b f δ) (hg : Fit u b g ε) :
    sqerr u b f g ≤ 2 * (δ + ε) := by
  have hm : Exterior {0} (fun X n => (f X n + g X n) / 2) :=
    hf.ext.map₂ hg.ext fun x y => (x+y)/2
  linarith only [hf.near _ hm, hg.near _ hm,
    loss_midpoint u b hf.bound.bdd hg.bound.bdd]
end ArrayChowla.Law
end
end

-- Chowla.Sample.Mask
/-! # Independent samples of a finite set of sites

All expectations below are finite sums. The masks containing a fixed block
of queries have total probability equal to the prescribed power of θ.
-/

noncomputable section
open Finset
noncomputable section
namespace ArrayChowla.Sample

variable {θ : ℝ} {S T R : Finset ℤ}

def weight (θ : ℝ) (S M : Finset ℤ) : ℝ :=
  θ ^ M.card * (1 - θ) ^ (S \ M).card

def avg (θ : ℝ) (S : Finset ℤ) (f : Finset ℤ → ℝ) : ℝ :=
  ∑ M ∈ S.powerset, weight θ S M * f M

def hit (T M : Finset ℤ) : ℝ := if T ⊆ M then 1 else 0

theorem weight_pos (hθ : 0 < θ) (hθ' : θ < 1) (S M : Finset ℤ) :
    0 < weight θ S M :=
  mul_pos (pow_pos hθ _) (pow_pos (sub_pos.mpr hθ') _)

theorem weight_sum (θ : ℝ) (S : Finset ℤ) : ∑ M ∈ S.powerset, weight θ S M = 1 := by
  simpa only [weight, prod_const, add_sub_cancel, add_sub_cancel_left, add_sub_cancel_right,
    (add_sub_assoc'), ← add_sub_assoc, add_sub_cancel_left, add_sub_cancel_right, one_pow]
    using (prod_add (fun _ : ℤ => θ) (fun _ => 1 - θ) S).symm

theorem avg_hit (θ : ℝ) (h : T ⊆ S) : avg θ S (hit T) = θ ^ T.card := by
  calc
    _ = ∑ M ∈ S.powerset with T ⊆ M, weight θ S M := by
      simp only [avg, hit, mul_ite, mul_one, mul_zero, sum_filter]
    _ = ∑ M ∈ (S \ T).powerset, θ ^ T.card * weight θ (S \ T) M := by
      refine sum_nbij' (· \ T) (· ∪ T) ?_ ?_ ?_ ?_ ?_
      · intro M hM
        exact mem_powerset.mpr (sdiff_subset_sdiff (mem_powerset.mp (mem_filter.mp hM).1) Subset.rfl)
      · intro M hM
        exact mem_filter.mpr ⟨mem_powerset.mpr
          (union_subset ((mem_powerset.mp hM).trans sdiff_subset) h), subset_union_right⟩
      · intro M hM
        exact sdiff_union_of_subset (mem_filter.mp hM).2
      · intro M hM
        exact union_sdiff_cancel_right (disjoint_sdiff.symm.mono_left (mem_powerset.mp hM))
      · intro M hM
        have hTM := (mem_filter.mp hM).2
        have eq : (S \ T) \ (M \ T) = S \ M := by
          ext x
          simp only [mem_sdiff]
          constructor
          · rintro ⟨⟨hx, ht⟩, hm⟩
            exact ⟨hx, fun h' => hm ⟨h', ht⟩⟩
          · rintro ⟨hx, hm⟩
            exact ⟨⟨hx, fun ht => hm (hTM ht)⟩, fun h' => hm h'.1⟩
        have c : M.card = T.card + (M \ T).card := by
          rw [card_sdiff_of_subset hTM, Nat.add_sub_of_le (card_le_card hTM)]
        unfold weight
        rw [eq, c, pow_add, mul_assoc]
    _ = _ := by rw [← mul_sum, weight_sum, mul_one]

theorem avg_sum {ι : Type*} (θ : ℝ) (S : Finset ℤ) (s : Finset ι)
    (f : ι → Finset ℤ → ℝ) :
    avg θ S (fun M => ∑ i ∈ s, f i M) = ∑ i ∈ s, avg θ S (f i) := by
  simp only [avg, mul_sum]
  exact sum_comm

theorem avg_mul (θ : ℝ) (S : Finset ℤ) (a : ℝ) (f : Finset ℤ → ℝ) :
    avg θ S (fun M => a * f M) = a * avg θ S f := by
  simp only [avg, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem avg_div (θ : ℝ) (S : Finset ℤ) (f : Finset ℤ → ℝ) (a : ℝ) :
    avg θ S (fun M => f M / a) = avg θ S f / a := by
  simp only [avg, ← mul_div_assoc, sum_div]

theorem avg_card (θ : ℝ) (S : Finset ℤ) :
    avg θ S (fun M => M.card) = S.card * θ := by
  calc
    _ = avg θ S (fun M => ∑ i ∈ S, hit {i} M) := by
      apply sum_congr rfl
      intro M hM
      have h : S.filter (· ∈ M) = M := by
        ext i
        simp only [mem_filter, and_iff_right_iff_imp]
        exact fun hi => mem_powerset.mp hM hi
      simp only [hit, singleton_subset_iff, ← sum_filter, h, sum_const, nsmul_eq_mul, mul_one]
    _ = _ := by
      rw [avg_sum _ _ _ (fun i => hit {i})]
      calc
        _ = ∑ _i ∈ S, θ := by
          apply sum_congr rfl
          intro i hi
          rw [avg_hit θ (singleton_subset_iff.mpr hi), card_singleton, pow_one]
        _ = _ := by simp

/-- Horvitz–Thompson multiplier for a complete query set of size k. -/
def probe (θ : ℝ) (k : ℕ) (T M : Finset ℤ) : ℝ := hit T M / θ ^ k

variable {k : ℕ}

theorem avg_probe (hθ : 0 < θ) (h : T ⊆ S) (ht : T.card = k) :
    avg θ S (probe θ k T) = 1 := by
  unfold probe
  rw [avg_div, avg_hit _ h, ht, div_self (pow_pos hθ _).ne']

theorem avg_cov (hθ : 0 < θ) (h : T ⊆ S) (ht : T.card = k)
    (h' : R ⊆ S) (hr : R.card = k) :
    avg θ S (fun M => (probe θ k T M - 1) * (probe θ k R M - 1)) =
      θ ^ (T ∪ R).card / (θ^k * θ^k) - 1 := by
  have he : (fun M => probe θ k T M * probe θ k R M) =
      (fun M => hit (T ∪ R) M / (θ ^ k * θ ^ k)) := by
    funext M
    rw [probe, probe, div_mul_div_comm]
    congr 1
    simp only [hit, union_subset_iff]
    split <;> split <;> simp_all
  have main : avg θ S (fun M => probe θ k T M * probe θ k R M) =
      θ ^ (T ∪ R).card / (θ ^ k * θ ^ k) := by
    rw [he, avg_div, avg_hit _ (union_subset h h')]
  have eq : avg θ S (fun M => (probe θ k T M - 1) * (probe θ k R M - 1)) =
      avg θ S (fun M => probe θ k T M * probe θ k R M) -
      avg θ S (probe θ k T) - avg θ S (probe θ k R) +
      ∑ M ∈ S.powerset, weight θ S M := by
    unfold avg
    rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [eq, main, avg_probe hθ h ht, avg_probe hθ h' hr, weight_sum]
  ring

theorem abs_cov_le (hθ : 0 < θ) (hθ' : θ ≤ 1) (h : T ⊆ S) (ht : T.card = k)
    (h' : R ⊆ S) (hr : R.card = k) :
    |avg θ S (fun M => (probe θ k T M - 1) * (probe θ k R M - 1))| ≤
      if Disjoint T R then 0 else 1/θ^k := by
  rw [avg_cov hθ h ht h' hr]
  have hk := pow_pos hθ k
  split
  next hd =>
    rw [card_union_of_disjoint hd, ht, hr, pow_add, div_self (mul_pos hk hk).ne',
      sub_self, abs_zero]
  next =>
    have hu := pow_le_pow_of_le_one hθ.le hθ'
      (show k ≤ (T ∪ R).card from ht ▸ card_le_card subset_union_left)
    have hl := pow_le_pow_of_le_one hθ.le hθ'
      (show (T ∪ R).card ≤ k+k by simpa only [ht, hr] using card_union_le T R)
    rw [pow_add] at hl
    rw [abs_of_nonneg (sub_nonneg.mpr ((le_div_iff₀ (mul_pos hk hk)).mpr (by simpa using hl)))]
    apply (sub_le_self _ zero_le_one).trans
    rw [div_le_div_iff₀ (mul_pos hk hk) hk, one_mul]
    exact mul_le_mul_of_nonneg_right hu hk.le

/-- Simultaneous choice with small cardinality and small error. -/
theorem exists_mask (hθ : 0 < θ) (hθ' : θ < 1)
    (f : Finset ℤ → ℝ) (hf : ∀ M ⊆ S, 0 ≤ f M)
    {E C : ℝ} (hE : 0 < E) (hC : 0 < C)
    (he : avg θ S f ≤ E) (hc : S.card * θ ≤ C) :
    ∃ M ⊆ S, f M ≤ 2*E ∧ (M.card : ℝ) ≤ 2*C := by
  have hs : ∑ M ∈ S.powerset, weight θ S M * (f M / E + M.card / C) ≤
      ∑ M ∈ S.powerset, weight θ S M * 2 := by
    have ee := avg_div θ S f E
    have ec := avg_div θ S (fun M => M.card) C
    rw [avg_card] at ec
    simp only [mul_add, sum_add_distrib, ← sum_mul, weight_sum, one_mul]
    change avg θ S (fun M => f M / E) + avg θ S (fun M => M.card / C) ≤ 2
    rw [ee, ec]
    linarith only [(div_le_one hE).mpr he, (div_le_one hC).mpr hc]
  obtain ⟨M,hM,hm⟩ := exists_le_of_sum_le (powerset_nonempty S) hs
  have h := le_of_mul_le_mul_left hm (weight_pos hθ hθ' _ _)
  refine ⟨M, mem_powerset.mp hM, (div_le_iff₀ hE).mp ?_, (div_le_iff₀ hC).mp ?_⟩
  · exact (le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) hC.le)).trans h
  · exact (le_add_of_nonneg_left (div_nonneg (hf M (mem_powerset.mp hM)) hE.le)).trans h

end ArrayChowla.Sample
end
end

-- Chowla.Sample.Variance
/-! # Variance of sampled query sums -/

noncomputable section
open Finset ArrayChowla.Law
noncomputable section
namespace ArrayChowla.Sample

variable {θ : ℝ} {S : Finset ℤ} {R : Finset ℕ} {k : ℕ}
  {q : ℕ → Finset ℤ} {v : ℕ → ℝ}

private theorem avg_pair_le (hθ : 0 < θ) (hθ' : θ ≤ 1)
    {T T' : Finset ℤ} (ht : T ⊆ S) (ht' : T' ⊆ S)
    (hT : T.card = k) (hT' : T'.card = k)
    {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    avg θ S (fun M => (x * (probe θ k T M - 1)) * (y * (probe θ k T' M - 1))) ≤
      if ¬ Disjoint T T' then 1/θ^k else 0 := by
  rw [show (fun M => (x * (probe θ k T M - 1)) * (y * (probe θ k T' M - 1))) =
        (fun M => (x * y) * ((probe θ k T M - 1) * (probe θ k T' M - 1))) from
          funext fun _ => mul_mul_mul_comm .., avg_mul]
  apply (le_abs_self _).trans
  rw [abs_mul, abs_mul, ite_not]
  exact (mul_le_of_le_one_left (abs_nonneg _) ((mul_le_of_le_one_left (abs_nonneg _) hx).trans hy)).trans
    (abs_cov_le hθ hθ' ht hT ht' hT')

theorem avg_noise_le (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hq : ∀ d ∈ R, q d ⊆ S) (hk : ∀ d ∈ R, (q d).card = k)
    (hd : ∀ d ∈ R, (R.filter (fun e => ¬ Disjoint (q d) (q e))).card ≤ k^2)
    (hv : ∀ d ∈ R, |v d| ≤ 1) :
    avg θ S (fun M => (∑ d ∈ R, v d * (probe θ k (q d) M - 1))^2) ≤
      R.card * ((k : ℝ)^2 / θ^k) := by
  let a := fun (d : ℕ) M => v d * (probe θ k (q d) M - 1)
  have expand : (fun M => (∑ d ∈ R, a d M)^2) =
      (fun M => ∑ d ∈ R, ∑ e ∈ R, a d M * a e M) := by
    funext M
    rw [sq, sum_mul]
    exact sum_congr rfl fun d _ => mul_sum _ _ _
  change avg θ S (fun M => (∑ d ∈ R, a d M)^2) ≤ _
  rw [expand, avg_sum _ _ _ (fun d M => ∑ e ∈ R, a d M * a e M)]
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun d hrd => ?_
  rw [avg_sum _ _ _ (fun e M => a d M * a e M)]
  refine (sum_le_sum fun e hre => avg_pair_le hθ hθ' (hq d hrd) (hq e hre)
    (hk d hrd) (hk e hre) (hv d hrd) (hv e hre)).trans ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hd d hrd) (pow_pos hθ _).le

theorem abs_average_le {w : ℝ} (hw : (R.card : ℝ) ≤ w) (hv : ∀ d ∈ R, |v d| ≤ 1) :
    |(∑ d ∈ R, v d) / w| ≤ 1 := by
  rcases eq_or_lt_of_le ((Nat.cast_nonneg R.card).trans hw) with he | he
  · simp [← he]
  rw [abs_div, abs_of_pos he, div_le_one he]
  apply (abs_sum_le_sum_abs _ _).trans
  exact (sum_le_card_nsmul R _ 1 hv).trans (by simpa using hw)

theorem avg_clipped_le (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hq : ∀ d ∈ R, q d ⊆ S) (hk : ∀ d ∈ R, (q d).card = k)
    (hd : ∀ d ∈ R, (R.filter (fun e => ¬ Disjoint (q d) (q e))).card ≤ k^2)
    (hv : ∀ d ∈ R, |v d| ≤ 1)
    {w U : ℝ} (hw : (R.card : ℝ) ≤ w) (hU : 0 < U) (hUw : U ≤ w) :
    avg θ S (fun M => ((∑ d ∈ R, v d) / w -
        clip ((∑ d ∈ R, v d * probe θ k (q d) M) / w))^2) ≤
      (k : ℝ)^2 / (U * θ^k) := by
  have hp := hU.trans_le hUw
  calc
    _ ≤ avg θ S (fun M => (∑ d ∈ R, v d * (probe θ k (q d) M - 1))^2 / w^2) := by
      apply sum_le_sum
      intro M _
      apply mul_le_mul_of_nonneg_left _
        (mul_nonneg (pow_nonneg hθ.le _) (pow_nonneg (sub_nonneg.mpr hθ') _))
      simp only [mul_sub, mul_one, sum_sub_distrib, ← div_pow, sub_div]
      rw [← sq_abs, ← sq_abs (_ / _ - _ / _), abs_sub_comm (_ / _) (_ / _)]
      exact pow_le_pow_left₀ (abs_nonneg _) (clip_dist (abs_average_le hw hv) _) _
    _ ≤ w * ((k : ℝ)^2 / θ^k) / w^2 := by
      rw [avg_div]
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      exact (avg_noise_le hθ hθ' hq hk hd hv).trans (mul_le_mul_of_nonneg_right hw (by positivity))
    _ = (k : ℝ)^2 / (w * θ^k) := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_right hUw (by positivity))

end ArrayChowla.Sample
end
end

-- Chowla.Law.Tail
/-! # Finite initial changes do not affect an ordinary cutoff -/
noncomputable section
open Finset Filter
namespace ArrayChowla.Law
variable {f g : Obs} (u : Cut) (b : ℕ)

theorem I_eventually (h : ∀ᶠ X in atTop, ∀ n, f X n = g X n) :
    I u b f = I u b g := by
  have he : raw b f =ᶠ[(u.U : Filter ℕ)] raw b g := by
    filter_upwards [h.filter_mono u.large] with X hx
    exact congrArg (· / (X:ℝ)) (sum_congr rfl fun i _ => hx _)
  unfold I limUnder
  rw [Filter.map_congr he]

theorem I_eventually_le (hf : Bdd f) (hg : Bdd g)
    (h : ∀ᶠ X in atTop, ∀ n, f X n ≤ g X n) :
    I u b f ≤ I u b g := by
  apply le_of_tendsto_of_tendsto (tendsto_I u b hf) (tendsto_I u b hg)
  filter_upwards [h.filter_mono u.large] with X hx
  exact div_le_div_of_nonneg_right (sum_le_sum fun i _ => hx _) (Nat.cast_nonneg _)

end ArrayChowla.Law
end

-- Chowla.Law.Select
/-! # Selection from finite observations

All the coordinates have finite ranges. Any function of their joint values
can therefore be written as a finite sum of products of level-set indicators.
In particular a maximizing wave and its optimizing phase can be chosen
from observed coordinates without using any of the forbidden sites.
-/

noncomputable section

noncomputable section
namespace ArrayChowla.Law

variable {ι D : Type*} {J E : Finset ℚ}

/-- An arbitrary function of finitely many readings uses the same sites.
This includes an empty family and functions with discontinuities or ties. -/
theorem Reads.apply_fin [Fintype ι] {F : ι → Obs} (hF : ∀ i, Reads J (F i))
    (G : (ι → ℝ) → ℝ) : Reads J (fun X n => G (fun i => F i X n)) := by
  classical
  let S : Finset (ι → ℝ) := Fintype.piFinset fun i => (hF i).finite_range.toFinset
  let eqTest : (ι → ℝ) → ι → Obs := fun r i X n => if F i X n = r i then 1 else 0
  let term : (ι → ℝ) → Obs := fun r X n => G r * ∏ i, eqTest r i X n
  have hsum : (fun X n => G (fun i => F i X n)) =
      (fun X n => ∑ r ∈ S, term r X n) := by
    funext X n
    let x := fun i => F i X n
    have hx : x ∈ S := Fintype.mem_piFinset.mpr fun i =>
      (hF i).finite_range.mem_toFinset.mpr ⟨(X, n), rfl⟩
    rw [Finset.sum_eq_single_of_mem x hx]
    · simp [term, eqTest, x]
    · intro r _ hne
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hne.symm
      have hz : eqTest r i X n = 0 := ite_eq_right hi
      unfold term
      rw [Finset.prod_eq_zero (Finset.mem_univ i) hz, mul_zero]
  rw [hsum]
  refine Reads.sum S (F := term) fun r _ => ?_
  have ht : Reads J (fun X n => ∏ i, eqTest r i X n) :=
    Reads.prod Finset.univ (F := eqTest r) fun i _ =>
      (hF i).map (fun z => if z = r i then 1 else 0)
  exact (Reads.const (G r)).mul ht

/-- A finite family of exterior observations admits a common finite reading set. -/
theorem Exterior.common_reads [Fintype ι] {F : ι → Obs} (hF : ∀ i, Exterior E (F i)) :
    ∃ J : Finset ℚ, Disjoint J E ∧ ∀ i, Reads J (F i) := by
  unfold Exterior at hF
  choose T hdis hread using hF
  refine ⟨Finset.univ.biUnion T, ?_, ?_⟩
  · exact (Finset.disjoint_biUnion_left _ _ _).mpr fun i _ => hdis i
  · exact fun i => (hread i).mono (Finset.subset_biUnion_of_mem T (Finset.mem_univ i))

/-- Exterior observations are closed under arbitrary finite selection. -/
theorem Exterior.apply_fin [Fintype ι] {F : ι → Obs} (hF : ∀ i, Exterior E (F i))
    (G : (ι → ℝ) → ℝ) : Exterior E (fun X n => G (fun i => F i X n)) := by
  obtain ⟨J, hd, hJ⟩ := Exterior.common_reads hF
  exact (Reads.apply_fin hJ G).exterior hd

/-- The two coordinates of a complex-valued rule use only the given sites. -/
theorem Reads.apply_fin_complex [Fintype ι] {F : ι → Obs} (hF : ∀ i, Reads J (F i))
    (G : (ι → ℝ) → ℂ) :
    Reads J (fun X n => (G (fun i => F i X n)).re) ∧
    Reads J (fun X n => (G (fun i => F i X n)).im) :=
  ⟨Reads.apply_fin hF (fun x => (G x).re), Reads.apply_fin hF (fun x => (G x).im)⟩

/-- Both parts of an arbitrary complex function of a finite exterior tuple are exterior. -/
theorem Exterior.apply_fin_complex [Fintype ι] {F : ι → Obs} (hF : ∀ i, Exterior E (F i))
    (G : (ι → ℝ) → ℂ) :
    Exterior E (fun X n => (G (fun i => F i X n)).re) ∧
    Exterior E (fun X n => (G (fun i => F i X n)).im) :=
  ⟨Exterior.apply_fin hF (fun x => (G x).re), Exterior.apply_fin hF (fun x => (G x).im)⟩

/-- Complex input coordinates may themselves be supplied as two exterior readings. -/
theorem Exterior.apply_complex_fin [Fintype ι] {F : ι → ℕ → ℕ → ℂ}
    (hF : ∀ i, Exterior E (fun X n => (F i X n).re) ∧
      Exterior E (fun X n => (F i X n).im)) (G : (ι → ℂ) → ℂ) :
    Exterior E (fun X n => (G (fun i => F i X n)).re) ∧
    Exterior E (fun X n => (G (fun i => F i X n)).im) := by
  let A : ι ⊕ ι → Obs := Sum.elim
    (fun i X n => (F i X n).re) (fun i X n => (F i X n).im)
  have hA : ∀ i, Exterior E (A i) := by
    rintro (i | i)
    · exact (hF i).1
    · exact (hF i).2
  exact Exterior.apply_fin_complex hA
    (fun x => G (fun i => ⟨x (.inl i), x (.inr i)⟩))

/-- A deterministic choice of a maximizing index, including ties. -/
def maxIndex [Fintype D] [Nonempty D] (score : D → ℝ) : D :=
  (Finset.univ.exists_max_image score Finset.univ_nonempty).choose

theorem le_maxIndex [Fintype D] [Nonempty D] (score : D → ℝ) (d : D) :
    score d ≤ score (maxIndex score) :=
  (Finset.univ.exists_max_image score Finset.univ_nonempty).choose_spec.2 d (Finset.mem_univ d)

/-- Choose the largest entry in absolute value. -/
def maxNormIndex [Fintype D] [Nonempty D] (v : D → ℂ) : D :=
  maxIndex fun d => ‖v d‖

theorem norm_le_maxNormIndex [Fintype D] [Nonempty D] (v : D → ℂ) (d : D) :
    ‖v d‖ ≤ ‖v (maxNormIndex v)‖ :=
  le_maxIndex (fun e => ‖v e‖) d

/-- A norm-one multiplier taking the input to its magnitude, also defined at zero. -/
def alignPhase (z : ℂ) : ℂ :=
  if z = 0 then 1 else (‖z‖ : ℂ) / z

@[simp] theorem norm_alignPhase (z : ℂ) : ‖alignPhase z‖ = 1 := by
  by_cases hz : z = 0
  · rw [alignPhase, ite_eq_left hz, ← Complex.ofReal_one, Complex.norm_of_nonneg zero_le_one]
  · rw [alignPhase, ite_eq_right hz, Complex.norm_div, Complex.norm_of_nonneg (norm_nonneg z),
       div_self (norm_ne_zero_iff.mpr hz)]

theorem alignPhase_mul (z : ℂ) : alignPhase z * z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · simp [alignPhase, hz]
  · rw [alignPhase, ite_eq_right hz, div_mul_cancel₀ _ hz]

variable [Fintype ι]

/-- Pair a wave with a real word. Any real weights can be put into the word. -/
def waveSum (w : ι → ℂ) (x : ι → ℝ) : ℂ :=
  ∑ i, (x i : ℂ) * w i

variable [Fintype D] [Nonempty D]

/-- A wave index chosen to maximize the magnitude of the pairing. -/
def waveIndex (W : D → ι → ℂ) (x : ι → ℝ) : D :=
  maxNormIndex fun d => waveSum (W d) x

theorem norm_le_waveIndex (W : D → ι → ℂ) (x : ι → ℝ) (d : D) :
    ‖waveSum (W d) x‖ ≤ ‖waveSum (W (waveIndex W x)) x‖ :=
  norm_le_maxNormIndex (fun e => waveSum (W e) x) d

theorem Exterior.select_wave {F : ι → Obs} (hF : ∀ i, Exterior E (F i)) (W : D → ι → ℂ)
    (i : ι) :
    Exterior E (fun X n => (W (waveIndex W (fun j => F j X n)) i).re) ∧
    Exterior E (fun X n => (W (waveIndex W (fun j => F j X n)) i).im) :=
  Exterior.apply_fin_complex hF (fun x => W (waveIndex W x) i)

/-- Rotate the maximizing wave by its optimal phase and retain its real part. -/
def selectedWave (W : D → ι → ℂ) (x : ι → ℝ) (i : ι) : ℝ :=
  (alignPhase (waveSum (W (waveIndex W x)) x) * W (waveIndex W x) i).re

theorem abs_selectedWave_le (W : D → ι → ℂ) (x : ι → ℝ) (i : ι) :
    |selectedWave W x i| ≤ ‖W (waveIndex W x) i‖ := by
  unfold selectedWave
  exact (Complex.abs_re_le_norm _).trans_eq (by rw [Complex.norm_mul, norm_alignPhase, one_mul])

theorem sum_mul_selectedWave (W : D → ι → ℂ) (x y : ι → ℝ) :
    ∑ i, y i * selectedWave W x i =
      (alignPhase (waveSum (W (waveIndex W x)) x) * waveSum (W (waveIndex W x)) y).re := by
  let z := waveSum (W (waveIndex W x)) x
  change _ = (alignPhase z * waveSum _ y).re
  rw [waveSum, Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_left_comm (alignPhase z), Complex.re_ofReal_mul]
  rfl

/-- The chosen real coefficients attain the maximum on the input. -/
theorem sum_mul_selectedWave_self (W : D → ι → ℂ) (x : ι → ℝ) :
    ∑ i, x i * selectedWave W x i = ‖waveSum (W (waveIndex W x)) x‖ := by
  rw [sum_mul_selectedWave, alignPhase_mul, Complex.ofReal_re]

/-- The same real coefficients can be tested on any other word. -/
theorem abs_sum_mul_selectedWave_le (W : D → ι → ℂ) (x y : ι → ℝ) :
    |∑ i, y i * selectedWave W x i| ≤ ‖waveSum (W (waveIndex W x)) y‖ := by
  rw [sum_mul_selectedWave]
  exact (Complex.abs_re_le_norm _).trans_eq (by rw [Complex.norm_mul, norm_alignPhase, one_mul])

theorem Exterior.selected_wave_real {F : ι → Obs} (hF : ∀ i, Exterior E (F i)) (W : D → ι → ℂ)
    (i : ι) : Exterior E (fun X n => selectedWave W (fun j => F j X n) i) :=
  Exterior.apply_fin hF (fun x => selectedWave W x i)

theorem Exterior.wave_maximum {F : ι → Obs} (hF : ∀ i, Exterior E (F i)) (W : D → ι → ℂ) :
    Exterior E (fun X n => ‖waveSum (W (waveIndex W (fun j => F j X n))) (fun i => F i X n)‖) :=
  Exterior.apply_fin hF (fun x => ‖waveSum (W (waveIndex W x)) x‖)

/-- Exterior linearization of a finite maximum. A single maximizing wave at a
given sample works simultaneously for all comparison words. -/
theorem Exterior.exists_wave_maximizer {F : ι → Obs} (hF : ∀ i, Exterior E (F i))
    (W : D → ι → ℂ) (hW : ∀ d i, ‖W d i‖ ≤ 1) :
    ∃ U : ι → Obs, (∀ i, Exterior E (U i) ∧ UnitBound (U i)) ∧
    (∀ X n d, ‖waveSum (W d) (fun i => F i X n)‖ ≤ ∑ i, F i X n * U i X n) ∧
    ∀ X n, ∃ d, ∀ y : ι → ℝ, |∑ i, y i * U i X n| ≤ ‖waveSum (W d) y‖ := by
  refine ⟨fun i X n => selectedWave W (fun j => F j X n) i, ?_, ?_, ?_⟩
  · intro i
    exact ⟨Exterior.selected_wave_real hF W i,
      fun X n => (abs_selectedWave_le W (fun j => F j X n) i).trans (hW _ i)⟩
  · intro X n d
    exact (norm_le_waveIndex W (fun i => F i X n) d).trans_eq
      (sum_mul_selectedWave_self W (fun i => F i X n)).symm
  · intro X n
    exact ⟨waveIndex W (fun i => F i X n), abs_sum_mul_selectedWave_le W (fun i => F i X n)⟩

end ArrayChowla.Law
end
end
