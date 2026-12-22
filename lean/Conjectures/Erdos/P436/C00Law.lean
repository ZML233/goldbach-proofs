import Mathlib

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

-- Chowla.Basic
/-! # Ordinary correlations of the Liouville function -/

noncomputable section
open Filter
open scoped Topology
namespace Chowla

/-- The Liouville function with values in the reals. -/
noncomputable def L (n : ℕ) : ℝ := ArithmeticFunction.liouville n

/-- The ordinary mean over the integers from one to N. -/
noncomputable def mean (N : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ i ∈ Finset.range N, f (i+1)) / (N : ℝ)

/-- All nonempty finite shifted products have vanishing ordinary mean. -/
def ShiftChowla : Prop :=
  ∀ s : Finset ℕ, s.Nonempty →
    Tendsto (fun N => mean N (fun n => ∏ h ∈ s, L (n+h))) atTop (𝓝 0)

end Chowla
end

-- Chowla.Levels.Marks
noncomputable section
noncomputable section

namespace Chowla

structure Signal where
  value : ℕ → ℂ
  phase : ℕ → ℂ
  bound (n : ℕ) : ‖value n‖ ≤ 1
  unit (p : ℕ) : ‖phase p‖ = 1

/-- A signal with a fixed phase. The phase can vary with the outer sample. -/
class SignalOn (φ : outParam (ℕ → ℂ)) where
  value : ℕ → ℂ
  bound (n : ℕ) : ‖value n‖ ≤ 1
  unit (p : ℕ) : ‖φ p‖ = 1

abbrev Signal.profile (s : Signal) : SignalOn s.phase := ⟨s.value,s.bound,s.unit⟩

variable {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀]

def signalAt (n : ℕ) : ℂ := if n = 0 then 0 else SignalOn.value n

abbrev rot {φ : ℕ → ℂ} [SignalOn φ] (p : ℕ) : ℂ := φ p

@[simp] theorem norm_rot (p : ℕ) : ‖rot p‖ = 1 := SignalOn.unit p

theorem signalAt_bound (n : ℕ) : ‖signalAt n‖ ≤ 1 := by
  unfold signalAt
  split
  · simp
  · exact SignalOn.bound n

def Acts (P : Finset ℕ) : Prop := ∀ p ∈ P, ∀ n, signalAt (p*n) = rot p * signalAt n

end Chowla

namespace Chowla.Levels.Band

def mass (P : Finset ℕ) : ℝ := ∑ p ∈ P, 1 / (p : ℝ)

def weight (P : Finset ℕ) (p : ℕ) : ℝ := 1 / ((p : ℝ) * mass P)

def mark (P : Finset ℕ) (n : ℕ) : ℝ :=
  (mass P)⁻¹ * ∑ p ∈ P, if p ∣ n then (1:ℝ) else 0

def count (P : Finset ℕ) (j n : ℕ) : ℝ :=
  ∑ v : Fin j → ↥P, if (∏ i, (v i : ℕ)) ∣ n then (1:ℝ) else 0

def ν (P : Finset ℕ) (j n : ℕ) : ℝ := (mass P)⁻¹ ^ j * count P j n

def F {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀] (P : Finset ℕ) (W : ℕ → ℝ) (j n : ℕ) : ℂ := signalAt n * W n * ν P j n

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

@[simp] theorem F_zero {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀] (P : Finset ℕ) (W : ℕ → ℝ) (n : ℕ) :
    F P W 0 n = signalAt n * W n := by simp [F]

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

theorem F_succ {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀] {P : Finset ℕ} (hact : Acts P) {W : ℕ → ℝ} (hp : ∀ p ∈ P, Nat.Prime p)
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

theorem F_one {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀] {P : Finset ℕ} {W : ℕ → ℝ} (hp : ∀ p ∈ P, Nat.Prime p) (n : ℕ) :
    F P W 1 n = signalAt n * W n * mark P n := by rw [F, nu_one hp]

end Chowla.Levels.Band
end
end

-- Chowla.Levels.Recurrence
noncomputable section
noncomputable section
open Function

namespace Chowla.Levels

open scoped ComplexConjugate

def pairing (f a : ℕ → ℂ) : ℝ :=
  ∑' n : ℕ, (f n * conj (a n)).re / (n : ℝ)

namespace Band

def U {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀] (P : Finset ℕ) (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ p ∈ P, weight P p • (conj (rot p) • a (p*n))

theorem U_eq {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀] (P : Finset ℕ) (a : ℕ → ℂ) (n : ℕ) :
    U P a n = ∑ p ∈ P, weight P p • (conj (rot p) • a (p*n)) := rfl

theorem finite_U {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀] {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p)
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

def transport {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀] (P : Finset ℕ) (f : (ℕ → ℂ)) (n : ℕ) : ℂ :=
  ∑ p ∈ P, if p ∣ n then rot p * (mass P:ℂ)⁻¹ * f (n/p) else 0

private theorem transport_term {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀] (P : Finset ℕ) {p : ℕ} (hp : 0 < p) (f a : (ℕ → ℂ)) :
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

theorem ip_transport {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀] (hp : ∀ p ∈ P, Nat.Prime p) (ha : HasFiniteSupport a) :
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

theorem ip_recurrence {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀] (hact : Acts P) (hp : ∀ p ∈ P, Nat.Prime p) (hq : ∀ q ∈ Q, Nat.Prime q)
    (hd : Disjoint P Q) (j : ℕ) (ha : HasFiniteSupport a) :
    ip (fun n => (F P (mark Q) (j+1) n : ℂ)) a =
      ip (fun n => (F P (mark Q) j n : ℂ)) (U P a) := by
  rw [← ip_transport hp ha]
  congr 1
  funext n
  exact F_succ hact hp (fun _ hm => mark_mul hp hq hd hm) j n

end Harmonic

open Harmonic in
theorem Band.recurrence {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀] {P Q : Finset ℕ} (hact : Acts P) (hp : ∀ p ∈ P, Nat.Prime p)
    (hq : ∀ q ∈ Q, Nat.Prime q) (hd : Disjoint P Q)
    (j : ℕ) {a : ℕ → ℂ} (ha : HasFiniteSupport a) :
    pairing (F P (mark Q) (j+1)) a = pairing (F P (mark Q) j) (U P a) := by
  rw [← re_ip_real _ ha, ← re_ip_real _ (finite_U hp ha), ip_recurrence hact hp hq hd j ha]

end Chowla.Levels
end
end

-- Chowla.Law.Basic
noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
namespace Chowla.Law

structure Cut where
  U : Ultrafilter ℕ
  large : (U : Filter ℕ) ≤ atTop

  y : ℕ → ℕ → ℝ
  unit : ∀ X n, |y X n| ≤ 1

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

end Chowla.Law
end
end

-- Chowla.Law.Integral
/-! # Linearity and order for the ordinary law -/

noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
namespace Chowla.Law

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

end Chowla.Law
end
end

-- Chowla.Law.Quadratic
noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
namespace Chowla.Law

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

end Chowla.Law
end
end

-- Chowla.Law.Reads
noncomputable section
namespace Chowla.Law
open Filter

structure Query (g : ℕ → ℕ → ℝ) : Prop where
  finite : (Set.range (Function.uncurry g)).Finite
  scale : ∀ d : ℕ, 0 < d → ∀ᶠ X in atTop, ∀ n, g X (d*n) = L d * g X n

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

end Chowla.Law
end

-- Chowla.Law.Cylinders
noncomputable section
namespace Chowla.Law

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

end Chowla.Law
end

-- Chowla.Law.Fit
/-! # Optimal prediction from the exterior signs -/

noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
namespace Chowla.Law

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
end Chowla.Law
end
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
namespace Chowla.Law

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

end Chowla.Law
end
end

-- Chowla.Law.Tail
noncomputable section
open Finset Filter
namespace Chowla.Law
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

end Chowla.Law
end

-- Chowla.MarkedGraph.Basic
noncomputable section
open Finset
open scoped ComplexConjugate
noncomputable section
namespace Chowla.MarkedGraph
open Chowla.Levels.Band

def position (h x : ℕ) : ℝ := (x:ℝ)/(100*h)
def height (X h : ℕ) : ℝ := position h X
def width (h : ℕ) (Q : ℝ) : ℝ := h / Q
def length (X : ℕ) (Q : ℝ) : ℕ := ⌈3*X/Q⌉₊
def step (h : ℕ) (Q : ℝ) : ℕ := ⌊(h:ℝ)/(8*Q)⌋₊

structure Scale (X h : ℕ) (Q : ℝ) : Prop where
  pos : 0 < h
  one : 1 ≤ Q
  long : 8 * Q ≤ h
  small : Q ≤ height X h

structure Primes (P U : Finset ℕ) (Q : ℝ) : Prop where
  inner : ∀ p ∈ P, p.Prime
  outer : ∀ q ∈ U, q.Prime
  disjoint : Disjoint P U
  band : ∀ q ∈ U, Q ≤ q ∧ (q:ℝ) ≤ 2*Q
  nonempty : U.Nonempty

def Supported (x h : ℕ) (a : ℕ → ℂ) : Prop :=
  ∀ n, a n ≠ 0 → x ≤ n ∧ n < x+h

def UnitTest (a : ℕ → ℂ) : Prop := ∀ n, ‖a n‖ ≤ 1

structure Blocks {ι : Type*} (X h : ℕ) (z : ι → ℕ) : Prop where
  extent : ∀ i, X ≤ z i ∧ z i < 2*X
  sep : ∀ i j, i ≠ j → z i + 100*h ≤ z j ∨ z j + 100*h ≤ z i

def score {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀] (P U : Finset ℕ) (j h x : ℕ) (f : ℕ → ℂ) : ℂ :=
  ∑ n ∈ Ico x (x+h), (F P (mark U) j n : ℂ) * f n

def weight (P U : Finset ℕ) (j n : ℕ) : ℝ := ν P j n * mark U n

def blockMass (P U : Finset ℕ) (j h x : ℕ) : ℝ :=
  ∑ n ∈ Ico x (x+h), weight P U j n

variable {ι : Type*} {X h : ℕ} {Q : ℝ} {P U : Finset ℕ}

namespace Scale
variable (a : Scale X h Q)
include a

theorem hpos : 0 < (h:ℝ) := by exact_mod_cast a.pos
theorem qpos : 0 < Q := zero_lt_one.trans_le a.one
theorem wide : 1 ≤ width h Q := (one_le_div a.qpos).mpr (by linarith only [a.long,a.one])
theorem ypos : 0 < height X h := a.qpos.trans_le a.small

theorem qh : Q * (100*h) ≤ X := (le_div_iff₀ (by have := a.hpos; positivity)).mp a.small
theorem hx : 100*h ≤ X := by
  have h₁ : (100:ℝ)*h ≤ X := (le_mul_of_one_le_left (by positivity) a.one).trans a.qh
  exact_mod_cast h₁
theorem xpos : 0 < X := (Nat.mul_pos (by decide) a.pos).trans_le a.hx
theorem qx : Q ≤ X := (le_mul_of_one_le_right a.qpos.le (by
  have h₁ : 1 ≤ (h:ℝ) := by exact_mod_cast a.pos
  linarith only [h₁])).trans a.qh

theorem step_pos : 0 < step h Q := Nat.floor_pos.mpr
  ((one_le_div (by have := a.qpos; positivity)).mpr a.long)
theorem step_le : (step h Q:ℝ)*(8*Q) ≤ h := by
  have := a.qpos
  exact (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))

theorem length_lo : 3*X ≤ Q * length X Q := by
  rw [mul_comm Q]
  exact (div_le_iff₀ a.qpos).mp (Nat.le_ceil _)
theorem length_hi : Q * length X Q ≤ 4*X := by
  have hp := a.qpos
  have h₁ := Nat.ceil_lt_add_one (show (0:ℝ) ≤ 3*X/Q by positivity)
  have h₂ := mul_lt_mul_of_pos_right h₁ hp
  rw [add_mul,div_mul_cancel₀ _ hp.ne'] at h₂
  unfold length
  linarith only [h₂,a.qx]
theorem length_pos : 0 < length X Q := by
  have h₁ := a.qpos
  have h₂ := a.xpos
  exact Nat.ceil_pos.mpr (by positivity)

theorem y_width : 100 * height X h * width h Q = X / Q := by
  have := a.hpos
  unfold height position width
  field_simp

end Scale

theorem Primes.mass_pos (a : Primes P U Q) : 0 < mass U := Levels.Band.mass_pos a.outer a.nonempty
theorem Primes.mass_lo (a : Primes P U Q) (hQ : 0 < Q) :
    (U.card:ℝ) ≤ 2*Q * mass U := by
  rw [mass,mul_sum]
  apply le_trans (b := ∑ _ ∈ U, (1:ℝ)) (by simp)
  apply sum_le_sum
  intro q hq
  have h₁ := a.band _ hq
  have h₂ := hQ.trans_le h₁.1
  rw [← mul_div_assoc,mul_one]
  exact (one_le_div h₂).mpr h₁.2

end Chowla.MarkedGraph
end
end

-- Chowla.MarkedGraph.Divisor
/-! # Divisor identities and a first moment without boundary error -/

noncomputable section
open Finset
open scoped ComplexConjugate
noncomputable section
namespace Chowla.MarkedGraph
open Chowla.Levels.Band

variable {P U : Finset ℕ} {Q : ℝ}

theorem mass_nonneg (P : Finset ℕ) : 0 ≤ mass P := sum_nonneg fun _ _ => by positivity

theorem nu_nonneg (P : Finset ℕ) (j n : ℕ) : 0 ≤ ν P j n :=
  mul_nonneg (pow_nonneg (inv_nonneg.mpr (mass_nonneg _)) _)
    (sum_nonneg fun _ _ => by split <;> norm_num)

theorem weight_nonneg (P U : Finset ℕ) (j n : ℕ) : 0 ≤ weight P U j n :=
  mul_nonneg (nu_nonneg ..) (mul_nonneg (inv_nonneg.mpr (mass_nonneg _))
    (sum_nonneg fun _ _ => by split <;> norm_num))

theorem Primes.nu_mul (g : Primes P U Q) {q : ℕ} (hq : q ∈ U) (j n : ℕ) :
    ν P j (q*n) = ν P j n := by
  unfold ν count
  congr 1
  apply sum_congr rfl
  intro v hv
  have hc : (∏ i, (v i:ℕ)).Coprime q := by
    apply Nat.Coprime.prod_left
    intro i _
    apply (Nat.coprime_primes (g.inner _ (v i).property) (g.outer _ hq)).mpr
    exact fun h => disjoint_left.mp g.disjoint (v i).property (h.symm ▸ hq)
  simp only [hc.dvd_mul_left]

theorem reciprocal_tuples (P : Finset ℕ) (j : ℕ) :
    (∑ v : Fin j → ↥P, (1:ℝ) / ((∏ i, (v i:ℕ):ℕ):ℝ)) = (mass P)^j := by
  simp only [Nat.cast_prod,one_div,← prod_inv_distrib]
  rw [← Fintype.prod_sum (fun _ : Fin j => fun p : ↥P => ((p:ℕ):ℝ)⁻¹)]
  simp only [prod_const,card_univ,Fintype.card_fin,mass,one_div]
  rw [sum_coe_sort P (fun p => (p:ℝ)⁻¹)]

/-- On positive arguments the number of multiples never exceeds the
unrounded upper endpoint divided by the divisor. -/
theorem multiples_le (M : ℕ) {d : ℕ} (hd : 0 < d) :
    (∑ n ∈ Ico 1 M, if d ∣ n then (1:ℝ) else 0) ≤ (M:ℝ)/d := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,le_div_iff₀ (Nat.cast_pos.mpr hd)]
  have hc : ((Ico 1 M).filter fun n => d ∣ n).card ≤ M/d := by
    apply le_trans (b := (Ioc 0 (M/d)).card) _ (by simp)
    apply card_le_card_of_injOn (fun n => n/d)
    · intro n hn
      obtain ⟨hn,hnd⟩ := mem_filter.mp hn
      obtain ⟨hn₁,hn₂⟩ := mem_Ico.mp hn
      exact mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn₁ hnd) hd,
        Nat.div_le_div_right hn₂.le⟩
    · intro x hx y hy hxy
      exact (Nat.div_mul_cancel (mem_filter.mp hx).2).symm.trans
        ((congrArg (· * d) hxy).trans (Nat.div_mul_cancel (mem_filter.mp hy).2))
  exact_mod_cast (Nat.mul_le_mul_right d hc).trans (Nat.div_mul_le_self _ _)

theorem nu_sum_le (hp : ∀ p ∈ P, Nat.Prime p) (j M : ℕ) :
    ∑ n ∈ Ico 1 M, ν P j n ≤ M := by
  unfold ν count
  rw [← mul_sum,sum_comm]
  calc
    _ ≤ (mass P)⁻¹ ^ j * ∑ v : Fin j → ↥P,
          M * ((1:ℝ) / ((∏ i, (v i:ℕ):ℕ):ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg (inv_nonneg.mpr (mass_nonneg _)) _)
      apply sum_le_sum
      intro v _
      rw [← mul_div_assoc,mul_one]
      exact multiples_le _ (prod_pos fun i _ => (hp _ (v i).property).pos)
    _ ≤ M := by
      rw [← mul_sum,reciprocal_tuples,mul_left_comm,← mul_pow]
      have hm : (mass P)⁻¹ * mass P ≤ 1 := by
        by_cases hz : mass P = 0
        · simp [hz]
        rw [inv_mul_cancel₀ hz]
      have hu := mass_nonneg P
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) hm)

end Chowla.MarkedGraph
end
end

-- Chowla.MarkedGraph.Cofactor
noncomputable section
open Finset
open scoped ComplexConjugate
noncomputable section
namespace Chowla.MarkedGraph
variable {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀]
open Chowla.Levels.Band

variable {P U : Finset ℕ} {Q η : ℝ} {X h j : ℕ} {A : ℕ → ℂ}

def total (P U : Finset ℕ) (j X : ℕ) (A : ℕ → ℂ) : ℂ :=
  ∑ n ∈ Ico 1 (3*X), (F P (mark U) j n : ℂ) * A n

def comb (U : Finset ℕ) (A : ℕ → ℂ) (m : ℕ) : ℂ := ∑ q ∈ U, rot q * A (q*m)

def energy (M : ℕ) (w : ℕ → ℝ) (U : Finset ℕ) (A : ℕ → ℂ) : ℝ :=
  ∑ m ∈ Ico 1 M, w m * ‖comb U A m‖^2

theorem dilate_sum {B M q : ℕ} (hq : 0 < q) (hb : B ≤ q*M)
    (f : ℕ → ℂ) (hf : ∀ n, B ≤ n → f n = 0) :
    (∑ n ∈ Ico 1 B, if q ∣ n then f n else 0) = ∑ m ∈ Ico 1 M, f (q*m) := by
  calc
    _ = ∑ n ∈ Ico 1 (q*M), if q ∣ n then f n else 0 := by
      apply sum_subset (Ico_subset_Ico le_rfl hb)
      intro n hn hn'
      have h₁ := (mem_Ico.mp hn).1
      have h₂ : B ≤ n := le_of_not_gt (fun h => hn' (mem_Ico.mpr ⟨h₁,h⟩))
      simp [hf n h₂]
    _ = _ := by
      rw [← sum_filter]
      refine sum_bij' (fun n _ => n/q) (fun m _ => q*m) ?_ ?_ ?_ ?_ ?_
      · intro n hn
        obtain ⟨hn,hd⟩ := mem_filter.mp hn
        obtain ⟨h₁,h₂⟩ := mem_Ico.mp hn
        exact mem_Ico.mpr ⟨Nat.div_pos (Nat.le_of_dvd h₁ hd) hq,
          (Nat.div_lt_iff_lt_mul hq).mpr (by rwa [mul_comm])⟩
      · intro m hm
        obtain ⟨h₁,h₂⟩ := mem_Ico.mp hm
        exact mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.mul_pos hq h₁,
          Nat.mul_lt_mul_of_pos_left h₂ hq⟩,dvd_mul_right _ _⟩
      · exact fun _ hn => Nat.mul_div_cancel' (mem_filter.mp hn).2
      · exact fun m _ => Nat.mul_div_cancel_left _ hq
      · intro n hn
        rw [Nat.mul_div_cancel' (mem_filter.mp hn).2]

theorem marked_eq (g : Primes P U Q) (n j : ℕ) :
    (mass U:ℂ) * F P (mark U) j n =
      ∑ q ∈ U, if q ∣ n then signalAt n * (ν P j n:ℂ) else 0 := by
  have hm : mass U * mark U n = ∑ q ∈ U, if q ∣ n then (1:ℝ) else 0 := by
    rw [mark,← mul_assoc,mul_inv_cancel₀ g.mass_pos.ne',one_mul]
  rw [F, show (mass U:ℂ) * (signalAt n * mark U n * ν P j n) =
    ((mass U * mark U n:ℝ):ℂ) * (signalAt n * ν P j n) by push_cast; ring,hm]
  simp only [sum_mul,ite_mul,one_mul,zero_mul,Complex.ofReal_sum,
    apply_ite Complex.ofReal,Complex.ofReal_zero,Complex.ofReal_one]

theorem cofactor (act : Acts U) (a : Scale X h Q) (g : Primes P U Q)
    (hs : ∀ n, 3*X ≤ n → A n = 0) :
    (mass U:ℂ) * total P U j X A =
      ∑ m ∈ Ico 1 (length X Q), signalAt m * ν P j m * comb U A m := by
  have hq (q : ℕ) (hq : q ∈ U) : 3*X ≤ q*length X Q := by
    exact_mod_cast a.length_lo.trans
      (mul_le_mul_of_nonneg_right (g.band q hq).1 (by positivity))
  unfold total
  simp only [mul_sum, ← mul_assoc, marked_eq g, sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  unfold comb
  simp only [mul_sum]
  rw [sum_comm (s := Ico 1 (length X Q))]
  apply sum_congr rfl
  intro q hmem
  rw [dilate_sum (g.outer q hmem).pos (hq q hmem) _
    (fun n hn => by simp [hs n hn])]
  exact sum_congr rfl fun m _ => by
    rw [act q hmem,g.nu_mul hmem]
    ring

theorem cofactor_cs (hp : ∀ p ∈ P, Nat.Prime p) (U : Finset ℕ) (j M : ℕ) (A : ℕ → ℂ) :
    ‖∑ m ∈ Ico 1 M, signalAt m * ν P j m * comb U A m‖^2 ≤
      (M:ℝ) * energy M (ν P j) U A := by
  let f (m : ℕ) := signalAt m * ν P j m * comb U A m
  have he (m : ℕ) (hm : m ∈ Ico 1 M) :
      ‖f m‖^2 ≤ ν P j m * (ν P j m * ‖comb U A m‖^2) := by
    unfold f
    rw [norm_mul,norm_mul,Complex.norm_of_nonneg (nu_nonneg ..)]
    have h₁ := mul_le_of_le_one_left (nu_nonneg P j m) (signalAt_bound m)
    exact (pow_le_pow_left₀ (mul_nonneg (mul_nonneg (norm_nonneg _) (nu_nonneg ..)) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)) 2).trans_eq (by ring)
  have hn (m : ℕ) (_hm : m ∈ Ico 1 M) : 0 ≤ ν P j m * ‖comb U A m‖^2 :=
    mul_nonneg (nu_nonneg ..) (sq_nonneg _)
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
    ((sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun m _ => nu_nonneg P j m) hn he).trans
      (mul_le_mul_of_nonneg_right (nu_sum_le hp j M) (sum_nonneg hn)))

theorem energy_lower (act : Acts U) (a : Scale X h Q) (g : Primes P U Q)
    (hs : ∀ n, 3*X ≤ n → A n = 0) (hη : 0 < η)
    (hb : η*X ≤ ‖total P U j X A‖) :
    η^2 * X * (U.card:ℝ)^2 ≤ 16*Q * energy (length X Q) (ν P j) U A := by
  let E := energy (length X Q) (ν P j) U A
  have he : 0 ≤ E :=
    sum_nonneg fun _ _ => mul_nonneg (nu_nonneg ..) (sq_nonneg _)
  have hQ := a.qpos
  have hX : 0 < (X:ℝ) := Nat.cast_pos.mpr a.xpos
  have h₁ : η*X*U.card ≤ 2*Q * (mass U * ‖total P U j X A‖) := by
    linarith only [mul_le_mul hb (g.mass_lo hQ) (by positivity) (norm_nonneg _)]
  have h₂ : (mass U * ‖total P U j X A‖)^2 ≤ length X Q * E := by
    rw [← Complex.norm_of_nonneg g.mass_pos.le, ← norm_mul, cofactor act a g hs]
    exact cofactor_cs g.inner U j _ A
  have h₃ := pow_le_pow_left₀ (by positivity) h₁ 2
  have h₄ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ (2*Q)^2 by positivity)
  have h₅ := mul_le_mul_of_nonneg_right a.length_hi (mul_nonneg hQ.le he)
  change _ ≤ 16*Q * E
  apply le_of_mul_le_mul_left _ hX
  linarith only [h₃,h₄,h₅]

end Chowla.MarkedGraph
end
end
