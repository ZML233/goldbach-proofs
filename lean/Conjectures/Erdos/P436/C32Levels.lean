import Mathlib
import Conjectures.Erdos.P436.C19CentralLift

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

-- Chowla.Levels.Application
noncomputable section
noncomputable section
open Function
open scoped ComplexConjugate

namespace Chowla.Levels.Harmonic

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

variable {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀]

structure Ranges (P Q : Finset ℕ) (Z B δ : ℝ) : Prop where
  acts : Acts P
  first : ∀ p ∈ P, Nat.Prime p
  second : ∀ q ∈ Q, Nat.Prime q
  disjoint : Disjoint P Q
  mass_second : 2 ≤ mass Q
  center_pos : 0 < Z
  band_pos : 0 < B
  narrow : ∀ p ∈ P, B ≤ (p:ℝ) ∧ (p:ℝ) ≤ B * (2:ℝ) ^ (δ^10)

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

theorem initial_re (hJ : 2 ≤ J) (hδ : (100000 * (J : ℝ) ^ 3) ^ 2 ≤ 1 / δ)
    (hz : z = (1 / δ) ^ 100) (hR : z ≤ R) (hC : C ≤ 1 / δ)
    {d : ℕ → ℂ} (hd : InWindow Z 2 d) (hk : cost 1 1 d) :
    (ip (fun n => (signalAt n * mark Q n * mark P n)) d).re < δ / 2 := by
  rw [re_ip_real _ hd.finite]
  exact H.initial hcost hrange hJ hδ hz hR hC hd hk

end LocalEstimates
end Chowla.Levels.Harmonic
end
end

-- Chowla.Levels.Bands
noncomputable section
noncomputable section
open Function
open scoped ComplexConjugate

namespace Chowla.Levels.Harmonic

open Band

variable {ι : Type*}

structure Partition (A : Finset ℕ) (s : Finset ι) (P : ι → Finset ℕ) : Prop where
  nonempty : s.Nonempty
  disjoint : Set.PairwiseDisjoint (↑s) P
  cover : s.biUnion P = A
  positive : ∀ i ∈ s, 0 < mass (P i)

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

variable {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀]

omit H in
private theorem marked_F (Q P : Finset ℕ) (j : ℕ) (a : ℕ → ℂ) :
    marked Q (fun n => signalAt n * ν P j n) a =
      ip (fun n => (F P (mark Q) j n : ℂ)) a := by
  unfold marked F
  congr 1
  funext n
  ring

theorem merge_terminal (Q : Finset ℕ) (J : ℕ) {a : ℕ → ℂ}
    (ha : HasFiniteSupport a) {u : ℝ}
    (hu : ∀ i ∈ s, ‖ip (fun n => (F Q (mark (P i)) J n : ℂ)) a‖ ≤ u) :
    ‖ip (fun n => (F Q (mark A) J n : ℂ)) a‖ ≤ u := by
  rw [← marked_F]
  apply H.merge _ ha
  intro i hi
  rw [marked_F]
  exact hu i hi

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
end Chowla.Levels.Harmonic
end
end

-- Chowla.Levels.Blocks
noncomputable section
noncomputable section

namespace Chowla.Levels

open scoped ComplexConjugate

def lowerAverage {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀] (P : Finset ℕ) (w : ℕ → ℝ) (a : Word) : Word :=
  ∑ p ∈ P, (w p) • (conj (rot p) • dilate p a)

theorem lowerAverage_apply {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀] (P : Finset ℕ) (w : ℕ → ℝ) (a : Word) (n : ℕ) :
    lowerAverage P w a n = ∑ p ∈ P, w p • (conj (rot p) • a (p*n)) := by
  simp [lowerAverage, Finset.sum_apply, dilate]

theorem lowerAverage_band {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀] (P : Finset ℕ) (a : Word) :
    lowerAverage P (Band.weight P) a = Band.U P a := by
  funext n
  rw [lowerAverage_apply, Band.U_eq]

namespace Waves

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

theorem lower {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀] (ha : W.Aligned H K a) (hH : 0 < H) {P : Finset ℕ} {m : ℕ}
    {w : ℕ → ℝ} (hw : ∀ p ∈ P, 0 ≤ w p) (hm : ∑ p ∈ P, w p = 1)
    (hp : ∀ p ∈ P, 0 < p ∧ p*h ≤ m*H) :
    W.Aligned h (((m+1 : ℕ):ℝ)*K) (lowerAverage P w a) := by
  have hsum : ∑ p ∈ P, w p * (((m+1 : ℕ):ℝ)*K) = (((m+1 : ℕ):ℝ)*K) := by
    rw [← Finset.sum_mul, hm, one_mul]
  have hb (p : ℕ) (hmem : p ∈ P) :
      W.Aligned h (w p * (((m+1 : ℕ):ℝ)*K)) (w p • (conj (rot p) • dilate p a)) :=
    ((ha.dilation hH (hp p hmem).1 (hp p hmem).2).rotate (by simp)).scale (hw p hmem)
  exact hsum ▸ sum P hb

theorem lower_three {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀] (ha : W.Aligned H K a) (hH : 0 < H) {P : Finset ℕ}
    {w : ℕ → ℝ} (hw : ∀ p ∈ P, 0 ≤ w p) (hm : ∑ p ∈ P, w p = 1)
    (hp : ∀ p ∈ P, 0 < p ∧ p*h ≤ 2*H) :
    W.Aligned h (3*K) (lowerAverage P w a) := by
  simpa using ha.lower hH hw hm hp

theorem lower_two {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀] (ha : W.Aligned H K a) (hH : 0 < H) {P : Finset ℕ}
    {w : ℕ → ℝ} (hw : ∀ p ∈ P, 0 ≤ w p) (hm : ∑ p ∈ P, w p = 1)
    (hp : ∀ p ∈ P, 0 < p ∧ p*h ≤ H) :
    W.Aligned h (2*K) (lowerAverage P w a) := by
  have hp' : ∀ p ∈ P, 0 < p ∧ p*h ≤ 1*H := by simpa using hp
  simpa using ha.lower hH hw hm hp'

end Aligned

def levelCost (W : Waves) (H B : ℕ) : Harmonic.Cost
  | 0, k, _ => 0 ≤ k
  | j+1, k, a => W.Aligned (H * B ^ j) k a

theorem levelCost_rules {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀] (W : Waves) {H B : ℕ} (hH : 0 < H) (hB : 0 < B) {P : Finset ℕ}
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
end Chowla.Levels
end
end

-- Chowla.Levels.Abel
/-! # Finite summation by parts and estimates on an individual block -/

noncomputable section
noncomputable section

open scoped ComplexConjugate

namespace Chowla.Levels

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
end Chowla.Levels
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

namespace Chowla.Levels.Harmonic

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
end Chowla.Levels.Harmonic
end
end

-- Chowla.Levels.Best
/-! # The support-restricted supremum used at the last block length -/

noncomputable section
noncomputable section

open scoped ComplexConjugate

namespace Chowla.Levels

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
end Chowla.Levels
end
end

-- Chowla.Levels.Cross
noncomputable section
noncomputable section
open Function
open scoped ComplexConjugate

namespace Chowla.Levels.Harmonic

open Band

variable {P Q : Finset ℕ} {a f : Word}

theorem ip_mark {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀] (hp : ∀ p ∈ P, Nat.Prime p) (ha : HasFiniteSupport a)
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

theorem ip_two_marks {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀] (hp : ∀ p ∈ P, Nat.Prime p) (hq : ∀ q ∈ Q, Nat.Prime q)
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

theorem Edge.lower {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀] (H : Edge P X Y h N ξ)
    (hs : InWindow Y r a) (ha : W.Aligned N k a) :
    InWindow X (r+ξ) (U P a) ∧ W.Aligned h (3*k) (U P a) := by
  refine ⟨hs.lower H.prime H.range H.center_pos H.width, ?_⟩
  rw [← lowerAverage_band]
  exact ha.lower_three H.upper_pos (fun _ _ => weight_nonneg _ _)
    (sum_weight H.prime H.nonempty) (fun p hm => ⟨(H.prime p hm).pos,H.size p hm⟩)

def Removes (W : Waves) (f : Word) (P : Finset ℕ) (X : ℝ) (h : ℕ) (ε : ℝ) : Prop :=
  ∀ {a : Word} {k : ℝ}, 1 ≤ k → InWindow X 4 a → W.Aligned h k a →
    ‖ip (fun n => f n * ((mark P n:ℂ) - 1)) a‖ ≤ k * ε

theorem matching {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀] (H : Edge P X Y h N ξ) (H' : Edge Q X' Y h' N ξ)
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

end Chowla.Levels.Harmonic
end
end

-- Chowla.Raising.Inputs
noncomputable section
noncomputable section
open Finset
open scoped Classical

namespace Chowla.Raise

open Levels Entropy.Row

structure IntegerWaves where
  atoms : Set (ℤ → ℂ)
  zero : (0 : ℤ → ℂ) ∈ atoms
  rotate {a : ℤ → ℂ} (z : ℂ) : ‖z‖ = 1 → a ∈ atoms → z • a ∈ atoms
  neg {a : ℤ → ℂ} : a ∈ atoms → -a ∈ atoms
  restrict {a : ℤ → ℂ} (l u : ℤ) : a ∈ atoms →
    (fun n => if l < n ∧ n ≤ u then a n else 0) ∈ atoms
  affine {a : ℤ → ℂ} (u : ℤ) (p : ℕ) : 0 < p → a ∈ atoms →
    (fun n => a (u + p * n)) ∈ atoms
  bound {a : ℤ → ℂ} : a ∈ atoms → ∀ n, ‖a n‖ ≤ 1

def IntegerWaves.toWaves (W : IntegerWaves) : Waves where
  atoms := {a | ∃ b ∈ W.atoms, a = fun n : ℕ => b n}
  zero := ⟨0, W.zero, rfl⟩
  rotate := by
    rintro a z hz ⟨b,hb,rfl⟩
    exact ⟨z • b, W.rotate z hz hb, rfl⟩
  neg := by
    rintro a ⟨b,hb,rfl⟩
    exact ⟨-b, W.neg hb, rfl⟩
  restrict := by
    rintro a l u ⟨b,hb,rfl⟩
    refine ⟨_, W.restrict l u hb, ?_⟩
    funext n
    simp [cut]
  dilate_mem := by
    rintro a p hp ⟨b,hb,rfl⟩
    refine ⟨_, W.affine 0 p hp hb, ?_⟩
    funext n
    simp [dilate]
  bound := by
    rintro a ⟨b,hb,rfl⟩ n
    exact W.bound hb _

def read (u : ℕ) (a : Word) : Word := fun n => a (u + n)

def plant (u h : ℕ) (a : Word) : Word :=
  fun n => if u < n ∧ n ≤ u + h then a (n-u-1) else 0

structure Relative (W : Waves) : Prop where
  read_mem {a : Word} (u : ℕ) : a ∈ W.atoms → read u a ∈ W.atoms
  plant_mem {a : Word} (u h : ℕ) : a ∈ W.atoms → plant u h a ∈ W.atoms

lemma IntegerWaves.relative (W : IntegerWaves) : Relative W.toWaves where
  read_mem := by
    rintro a u ⟨b,hb,rfl⟩
    refine ⟨_, W.affine u 1 (by decide) hb, ?_⟩
    funext n
    simp [read]
  plant_mem := by
    rintro a u h ⟨b,hb,rfl⟩
    refine ⟨_, W.restrict u (u+h) (W.affine (-(u:ℤ)-1) 1 (by decide) hb), ?_⟩
    funext n
    simp only [plant, Nat.cast_one, one_mul]
    split
    · rename_i hi
      rw [ite_eq_left (by omega : (u:ℤ) < n ∧ (n:ℤ) ≤ (u:ℤ) + h)]
      congr 1
      omega
    · rw [ite_eq_right (by omega : ¬ ((u:ℤ) < n ∧ (n:ℤ) ≤ (u:ℤ) + h))]

def AtomNet (W : Waves) (h : ℕ) (η L : ℝ) : Prop :=
  ∃ D : Finset Word, D.Nonempty ∧ Real.log D.card ≤ L ∧
    (∀ d ∈ D, d ∈ W.atoms) ∧
    ∀ a ∈ W.atoms, ∃ d ∈ D, ∀ t < h, ‖d t - a t‖ ≤ η

def HullNet (W : Waves) (h : ℕ) (K η L : ℝ) : Prop :=
  ∃ D : Finset Word, D.Nonempty ∧ Real.log D.card ≤ L ∧
    (∀ d ∈ D, W.Scaled K d) ∧
    ∀ a : Word, W.Scaled K a → ∃ d ∈ D, ∀ t < h, ‖d t - a t‖ ≤ η

def LocalRows (W : Waves) (P : Finset ℕ) (N : ℕ) (K : ℝ)
    (v : ∀ _p : P, Fin N → ℂ) : Prop :=
  ∀ (p : P) (b : Fin p.val), ∃ a : Word, W.Scaled K a ∧
    ∀ n : Fin N, n.val % p.val = b.val → v p n = a (n.val / p.val)

def Approximation (W : Waves) (P : Finset ℕ) (N : ℕ) (η : ℝ) : Prop :=
  ∀ {K : ℝ}, 0 < K → ∀ (v : ∀ _p : P, Fin N → ℂ), LocalRows W P N K v →
    ∃ c : Word, W.Scaled K c ∧
      energy (fun n : Fin N => c n.val - cav (fun p : P => Band.weight P p.val)
        (fun p => v p n)) ≤ (K * η)^2

end Chowla.Raise
end
end

-- Chowla.Waves.Scheme
noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
open scoped Classical ComplexConjugate BigOperators
namespace Chowla.Wave
open Levels Levels.Harmonic Raise

structure Source where
  tests : Set (ℤ → ℂ)
  zero : (0 : ℤ → ℂ) ∈ tests
  bound {a} : a ∈ tests → ∀ n, ‖a n‖ ≤ 1
  affine {a} (u : ℤ) (p : ℕ) : 0 < p → a ∈ tests →
    (fun n => a (u+p*n)) ∈ tests

namespace Source

variable (A : Source)

def Piece (a : ℤ → ℂ) : Prop :=
  ∃ w ∈ A.tests, ∃ c : ℂ, ‖c‖ = 1 ∧ ∃ I : Set ℤ, I.OrdConnected ∧
    ∀ n, a n = if n ∈ I then c * w n else 0

theorem mem_piece {A : Source} {a : ℤ → ℂ} (ha : a ∈ A.tests) : A.Piece a :=
  ⟨a, ha, 1, norm_one, Set.univ, Set.ordConnected_univ, fun n => by simp⟩

theorem Piece.phase {A : Source} {a : ℤ → ℂ} (h : A.Piece a)
    {z : ℂ} (hz : ‖z‖ = 1) : A.Piece fun n => z * a n := by
  obtain ⟨w,hw,c,hc,I,hI,h⟩ := h
  refine ⟨w,hw,z*c,by rw [norm_mul,hz,hc,one_mul],I,hI,fun n => ?_⟩
  dsimp only
  rw [h, mul_ite, mul_zero, mul_assoc]

def integer : IntegerWaves where
  atoms := {a | A.Piece a}
  zero := mem_piece A.zero
  rotate := by
    intro a z hz ha
    exact Piece.phase ha hz
  neg := by
    intro a ha
    change A.Piece (fun n => -a n)
    simpa using Piece.phase ha (z := -1) (by simp)
  affine := by
    rintro a u p hp ⟨w,hw,c,hc,I,hI,h⟩
    have hm : Monotone (fun n : ℤ => u + p*n) := by
      intro x y hxy
      exact add_le_add_right (mul_le_mul_of_nonneg_left hxy (Int.natCast_nonneg p)) _
    exact ⟨_, A.affine u p hp hw,c,hc,_,hI.preimage_mono hm,fun n => h _⟩
  restrict := by
    rintro a l u ⟨w,hw,c,hc,I,hI,h⟩
    refine ⟨w,hw,c,hc, Set.Ioc l u ∩ I, Set.ordConnected_Ioc.inter hI,fun n => ?_⟩
    dsimp only
    rw [h, Set.mem_inter_iff, Set.mem_Ioc]
    split_ifs <;> grind
  bound := by
    rintro a ⟨w,hw,c,hc,I,hI,h⟩ n
    rw [h]
    split
    · rw [norm_mul, hc, one_mul]
      exact A.bound hw n
    simp

def system : Waves := A.integer.toWaves

theorem relative : Relative A.system := A.integer.relative

theorem mem_system {a : ℤ → ℂ} (ha : A.Piece a) :
    (fun n : ℕ => a n) ∈ A.system.atoms := ⟨a,ha,rfl⟩

theorem plant {a : ℤ → ℂ} (ha : a ∈ A.tests)
    {c : ℂ} (hc : ‖c‖ = 1) (x H : ℕ) :
    Raise.plant x H (fun i : ℕ => c * a i) ∈ A.system.atoms :=
  A.relative.plant_mem _ _ (A.mem_system ((mem_piece ha).phase hc))

end Source
end Chowla.Wave
end
end

-- Chowla.Raising.Hull
/-! # Shifting and averaging scaled wave words -/

noncomputable section
noncomputable section
open Finset
open scoped Classical

namespace Chowla.Raise

open Levels Entropy.Row

variable {W : Waves} {K : ℝ} {a : Word}

lemma Relative.read_scaled (h : Relative W) (u : ℕ) (ha : W.Scaled K a) :
    W.Scaled K (read u a) := by
  obtain ⟨x,hx,rfl⟩ := ha
  exact ⟨read u x, Waves.hull_map (read u) (continuous_pi fun n => continuous_apply (u+n))
    (by intros; rfl) (fun _ => h.read_mem u) hx, rfl⟩

lemma Relative.plant_scaled (h : Relative W) (u n : ℕ) (ha : W.Scaled K a) :
    W.Scaled K (plant u n a) := by
  obtain ⟨x,hx,rfl⟩ := ha
  have hc : Continuous (plant u n) := by
    refine continuous_pi fun j => ?_
    by_cases hj : u < j ∧ j ≤ u + n
    · simpa only [plant, ite_eq_left hj] using
        (continuous_apply (j-u-1) : Continuous fun v : Word => v (j-u-1))
    · simp only [plant, ite_eq_right hj]
      exact continuous_const
  have hl : ∀ (s t : ℝ) (a b : Word),
      plant u n (s • a + t • b) = s • plant u n a + t • plant u n b := by
    intro s t a b
    funext j
    by_cases hj : u < j ∧ j ≤ u+n <;> simp [plant, hj]
  refine ⟨plant u n x, Waves.hull_map _ hc hl (fun _ => h.plant_mem u n) hx, ?_⟩
  funext j
  by_cases hj : u < j ∧ j ≤ u+n <;> simp [plant, hj]

lemma scaled_sum {I : Type*} (s : Finset I) {k : I → ℝ} {f : I → Word}
    (hk : ∀ i ∈ s, 0 ≤ k i) (hf : ∀ i ∈ s, W.Scaled (k i) (f i)) :
    W.Scaled (∑ i ∈ s, k i) (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using Waves.Scaled.zero W 0
  | @insert j s hj ih =>
    rw [sum_insert hj, sum_insert hj]
    have hk' : ∀ i ∈ s, 0 ≤ k i := fun i hi => hk i (mem_insert_of_mem hi)
    exact (hf j (mem_insert_self ..)).add
      (ih hk' (fun i hi => hf i (mem_insert_of_mem hi))) (hk j (mem_insert_self ..))
      (sum_nonneg hk')

lemma scaled_average {I : Type*} [Fintype I] {w : I → ℝ} {f : I → Word}
    (hK : 0 ≤ K) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i ≤ 1)
    (hf : ∀ i, W.Scaled K (f i)) :
    W.Scaled K (fun n => cav w (fun i => f i n)) := by
  have hs : W.Scaled (∑ i, w i * K) (∑ i, w i • f i) :=
    scaled_sum univ (fun i _ => mul_nonneg (hw i) hK) (fun i _ => (hf i).scale (w i))
  rw [← sum_mul] at hs
  have he : (fun n => cav w (fun i => f i n)) = ∑ i, w i • f i := by
    funext n
    simp only [cav, Finset.sum_apply, Pi.smul_apply, Complex.real_smul]
  rw [he]
  exact hs.mono (mul_nonneg (sum_nonneg fun i _ => hw i) hK)
    (mul_le_of_le_one_left hK hw1)

/-- Every interval of length `h` beginning at a positive coordinate can be
read from at most two aligned lower blocks. -/
lemma Relative.segment (h : Relative W) {m l : ℕ} (hm : 0 < m) (hl : 0 < l)
    (ha : W.Aligned l K a) :
    ∃ v : Word, W.Scaled (2*K) v ∧ ∀ t < l, v t = -a (m+t) := by
  let j := (m-1) / l
  have h₁ : j*l ≤ m-1 := Nat.div_mul_le_self _ _
  have h₂ : m-1 < j*l+l := Nat.lt_div_mul_add hl
  let b := cut (j*l) ((j+2)*l) a
  have hb : W.Scaled (2*K) b := by simpa only [Nat.cast_ofNat] using ha.cover j 2
  refine ⟨read m (-b), h.read_scaled _ hb.neg, ?_⟩
  intro t ht
  have hij : j*l < m+t ∧ m+t ≤ (j+2)*l := by rw [add_mul]; omega
  simp [read, b, cut, hij]

end Chowla.Raise
end
end

-- Chowla.Raising.Empirical
/-! # Finite approximation of a convex hull by empirical averages

We use a deterministic choice of successive atoms. At each step a weighted
linear functional on the closed hull can be minimized up to the net mesh
by a single member of the net. Summing exponentials of the signed real
and imaginary coordinate discrepancies gives the uniform error bound.
-/

noncomputable section
noncomputable section
open Finset
open Real (exp log)
open scoped Classical

namespace Chowla.Raise.Empirical

open Levels

abbrev Axis (h : ℕ) := Fin h × Bool × Bool

variable {h : ℕ} {W : Waves} {a : Word} {D : Finset Word} {η t : ℝ}

/-- Both signs of both real coordinates at every point of a block. -/
def axis (j : Axis h) : Word →L[ℝ] ℝ :=
  let π : Word →L[ℝ] ℂ := ContinuousLinearMap.proj j.1.val
  let g := if j.2.1 then Complex.reCLM.comp π else Complex.imCLM.comp π
  if j.2.2 then g else -g

lemma axis_bound (j : Axis h) (v : Word) : |axis j v| ≤ ‖v j.1.val‖ := by
  rcases j with ⟨i,b,c⟩
  cases b <;> cases c <;> simp [axis, Complex.abs_re_le_norm, Complex.abs_im_le_norm]

lemma norm_le_of_axes {v : Word} {M : ℝ} (hb : ∀ j : Axis h, axis j v ≤ M) (i : Fin h) :
    ‖v i.val‖ ≤ 2 * M := by
  have hr : |(v i.val).re| ≤ M :=
    abs_le.mpr ⟨neg_le.mp (hb (i,true,false)), hb (i,true,true)⟩
  have hi : |(v i.val).im| ≤ M :=
    abs_le.mpr ⟨neg_le.mp (hb (i,false,false)), hb (i,false,true)⟩
  exact (Complex.norm_le_abs_re_add_abs_im _).trans ((add_le_add hr hi).trans_eq (two_mul M).symm)

/-- Approximate minimization of a linear functional over the closed hull. -/
lemma choose_atom (hD : D.Nonempty)
    (hnet : ∀ v ∈ W.atoms, ∃ d ∈ D, ∀ i < h, ‖d i - v i‖ ≤ η)
    (ha : a ∈ W.hull) (w : Axis h → ℝ) (hw : ∀ j, 0 ≤ w j) :
    ∃ d ∈ D, (∑ j, w j * axis j (d-a)) ≤ η * ∑ j, w j := by
  let L : Word → ℝ := fun v => ∑ j, w j * axis j v
  obtain ⟨d,hd,hmin⟩ := exists_min_image D L hD
  have hsub : W.atoms ⊆ {v | L d - η * ∑ j, w j ≤ L v} := by
    intro v hv
    obtain ⟨u,hu,hh⟩ := hnet v hv
    have h : L u - L v ≤ η * ∑ j, w j := by
      unfold L
      rw [← sum_sub_distrib, mul_sum]
      refine sum_le_sum fun j _ => ?_
      rw [← mul_sub, ← map_sub, mul_comm η]
      exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans
        ((axis_bound j _).trans (hh _ j.1.isLt))) (hw j)
    exact sub_le_iff_le_add.mpr ((hmin u hu).trans (by linarith))
  have hc : Continuous L :=
    continuous_finsetSum _ fun j _ => continuous_const.mul (axis j).continuous
  have hv : Convex ℝ {v | L d - η * ∑ j, w j ≤ L v} := by
    intro x hx y hy b c hb hc hbc
    change L d - _ ≤ L x at hx
    change L d - _ ≤ L y at hy
    change L d - _ ≤ L (b • x + c • y)
    have he : L (b • x + c • y) = b * L x + c * L y := by
      simp only [L, map_add, map_smul, smul_eq_mul, mul_add, sum_add_distrib, mul_sum]
      congr 1 <;> exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
    rw [he]
    have h₁ := add_le_add (mul_le_mul_of_nonneg_left hx hb) (mul_le_mul_of_nonneg_left hy hc)
    rwa [← add_mul, hbc, one_mul] at h₁
  have hl : L d - η * ∑ j, w j ≤ L a :=
    closedConvexHull_min hsub hv (isClosed_le continuous_const hc) ha
  refine ⟨d, hd, ?_⟩
  simp only [map_sub, mul_sub, sum_sub_distrib]
  exact sub_le_comm.mp hl

/-- Sum of the exponentials of all signed errors. -/
def potential (h : ℕ) (t : ℝ) (v : Word) : ℝ := ∑ j : Axis h, exp (t * axis j v)

lemma step (hD : D.Nonempty) (hmem : ∀ d ∈ D, d ∈ W.atoms)
    (hnet : ∀ v ∈ W.atoms, ∃ d ∈ D, ∀ i < h, ‖d i - v i‖ ≤ η)
    (ha : a ∈ W.hull) (ht : 0 ≤ t) (ht' : t ≤ 1/3) (v : Word) :
    ∃ d ∈ D, potential h t (v + (d-a)) ≤ potential h t v * exp (t*η + 9*t^2) := by
  let w := fun j : Axis h => exp (t * axis j v)
  have hw (j : Axis h) : 0 ≤ w j := (Real.exp_pos _).le
  obtain ⟨d,hd,hlin⟩ := choose_atom hD hnet ha w hw
  have hab (j : Axis h) : |axis j (d-a)| ≤ 3 := by
    refine (axis_bound j _).trans ?_
    rw [Pi.sub_apply]
    refine (norm_sub_le _ _).trans ?_
    linarith [W.bound (hmem d hd) j.1.val, Waves.hull_bound ha j.1.val]
  refine ⟨d, hd, ?_⟩
  calc
    _ ≤ ∑ j, w j * (1 + t * axis j (d-a) + 9*t^2) := by
      refine sum_le_sum fun j _ => ?_
      rw [map_add, mul_add, Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Erase.exp_le_quadratic
        (by rwa [abs_of_nonneg ht] : |t| ≤ 1/3) (hab j)) (hw j)
    _ = (∑ j, w j) * (1 + 9*t^2) + t * ∑ j, w j * axis j (d-a) := by
      rw [sum_mul, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun j _ => by ring
    _ ≤ (∑ j, w j) * ((t*η + 9*t^2) + 1) := by
      linarith [mul_le_mul_of_nonneg_left hlin ht]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (sum_nonneg fun j _ => hw j)

lemma empirical (hD : D.Nonempty) (hmem : ∀ d ∈ D, d ∈ W.atoms)
    (hnet : ∀ v ∈ W.atoms, ∃ d ∈ D, ∀ i < h, ‖d i - v i‖ ≤ η)
    (ha : a ∈ W.hull) (ht : 0 ≤ t) (ht' : t ≤ 1/3) (n : ℕ) :
    ∃ f : Fin n → D, potential h t (∑ i, ((f i).val - a)) ≤
      (4 * (h : ℝ)) * exp (n * (t*η + 9*t^2)) := by
  induction n with
  | zero =>
    refine ⟨Fin.elim0, ?_⟩
    simp [potential, Axis]
    linarith
  | succ n ih =>
    obtain ⟨f,hf⟩ := ih
    obtain ⟨d,hd,hstep⟩ := step hD hmem hnet ha ht ht' (∑ i, ((f i).val - a))
    refine ⟨Fin.cons (α := fun _ => D) ⟨d,hd⟩ f, ?_⟩
    rw [Fin.sum_univ_succ, add_comm]
    refine hstep.trans ((mul_le_mul_of_nonneg_right hf (Real.exp_pos _).le).trans_eq ?_)
    rw [mul_assoc, ← Real.exp_add, Nat.cast_succ, add_mul, one_mul]

end Chowla.Raise.Empirical
end
end

-- Chowla.Raising.Net
/-! # Uniform approximation of a block by a finite dictionary of scaled words -/

noncomputable section
noncomputable section
open Finset
open Real (exp log)
open scoped Classical

namespace Chowla.Raise

open Levels Empirical

/-- The mesh obtained by averaging `n` waves approximated with tolerance `η`.
The parameter `t` is the exponential moment parameter. -/
def netError (h n : ℕ) (K η t : ℝ) : ℝ :=
  2 * K * (η + 9 * t + log (4 * h) / (n * t))

variable {h n : ℕ} {W : Waves} {K η t L : ℝ}

namespace Empirical

variable {D : Finset Word} {a : Word}

def sample (K : ℝ) (f : Fin n → D) : Word :=
  (K / n) • ∑ i, (f i).val

lemma sample_scaled (hn : 0 < n) (hmem : ∀ d ∈ D, d ∈ W.atoms) (K : ℝ) (f : Fin n → D) :
    W.Scaled K (sample K f) := by
  have hs := scaled_sum (W := W) (k := fun _ => (1:ℝ)) (f := fun i => (f i).val)
    univ (fun _ _ => zero_le_one) (fun i _ => Waves.Scaled.atom (hmem _ (f i).property))
  have ht := hs.scale (K / n)
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    div_mul_cancel₀ _ hn', sample] using ht

lemma sample_sub (hn : 0 < n) (K : ℝ) (f : Fin n → D) (a : Word) :
    sample K f - K • a = (K / n : ℝ) • ∑ i, ((f i).val - a) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_sub, smul_smul, div_mul_cancel₀ _ hn']
  rfl

lemma sample_error (hh : 0 < h) (hn : 0 < n) (hK : 0 ≤ K) (ht : 0 < t)
    (f : Fin n → D) (hf : potential h t (∑ i, ((f i).val - a)) ≤
      (4 * (h : ℝ)) * exp (n * (t*η + 9*t^2))) (i : ℕ) (hi : i < h) :
    ‖sample K f i - (K • a) i‖ ≤ netError h n K η t := by
  let v := ∑ i, ((f i).val - a)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hh' : (0 : ℝ) < 4 * h := by positivity
  have hb (j : Axis h) :
      axis j v ≤ n * (η + 9 * t + log (4 * h) / (n * t)) := by
    have hj : exp (t * axis j v) ≤ (4 * (h:ℝ)) * exp (n * (t*η + 9*t^2)) :=
      (single_le_sum (f := fun k : Axis h => exp (t * axis k v))
        (fun _ _ => (Real.exp_pos _).le) (mem_univ j)).trans hf
    have hz := Real.log_le_log (Real.exp_pos _) hj
    rw [Real.log_exp, Real.log_mul hh'.ne' (Real.exp_pos _).ne', Real.log_exp] at hz
    apply le_of_mul_le_mul_left _ ht
    refine hz.trans_eq ?_
    field_simp
    ring
  have hi' := norm_le_of_axes hb (⟨i,hi⟩ : Fin h)
  change ‖(sample K f - K • a) i‖ ≤ _
  rw [sample_sub hn, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left hi' (div_nonneg hK hn'.le)).trans_eq ?_
  unfold netError
  calc
    _ = (K / n * n) * (2 * (η + 9 * t + log (4 * h) / (n * t))) := by ring
    _ = _ := by rw [div_mul_cancel₀ _ hn'.ne']; ring

end Empirical

/-- The logarithmic dictionary size grows by just the sample count. -/
theorem AtomNet.hull (hnet : AtomNet W h η L) (hh : 0 < h) (hn : 0 < n) (hK : 0 ≤ K)
    (ht : 0 < t) (ht' : t ≤ 1/3) :
    HullNet W h K (netError h n K η t) (n * L) := by
  obtain ⟨D,hD,hcard,hmem,hclose⟩ := hnet
  let : Nonempty D := hD.coe_sort
  let T := (univ : Finset (Fin n → D)).image (sample K)
  have hT : T.Nonempty := univ_nonempty.image _
  refine ⟨T, hT, ?_, ?_, ?_⟩
  · have hc : T.card ≤ D.card ^ n := by
      simpa [Fintype.card_fun] using
        (card_image_le (s := (univ : Finset (Fin n → D))) (f := sample K))
    have ht : (0 : ℝ) < T.card := by exact_mod_cast card_pos.mpr hT
    have hl : log T.card ≤ log ((D.card : ℝ) ^ n) :=
      Real.log_le_log ht (by exact_mod_cast hc)
    rw [Real.log_pow] at hl
    exact hl.trans (mul_le_mul_of_nonneg_left hcard (by positivity))
  · intro d hd
    obtain ⟨f,_,rfl⟩ := mem_image.mp hd
    exact sample_scaled hn hmem K f
  · rintro _ ⟨a,ha,rfl⟩
    obtain ⟨f,hf⟩ := empirical hD hmem hclose ha ht.le ht' n
    exact ⟨_, mem_image_of_mem (sample K) (mem_univ f), sample_error hh hn hK ht f hf⟩

end Chowla.Raise
end
end

-- Chowla.Minimax.Projection
/-! # Projection onto the hull of the original waves

The words themselves are indexed by the naturals. Compactness in the
product topology gives a closest word on any finite initial interval.
We use the normalized real pairing and squared energy from the row model.
-/

noncomputable section
noncomputable section
open Finset
open scoped ComplexConjugate
namespace Chowla.Minimax
open Levels Entropy Entropy.Row

abbrev Block (N : ℕ) := Fin N → ℂ

def front (N : ℕ) (x : Word) : Block N := fun i => x i.val

variable {N : ℕ}

theorem compact_hull (W : Waves) : IsCompact W.hull := by
  have hc : IsCompact {x : Word | ∀ i, x i ∈ Metric.closedBall (0 : ℂ) 1} :=
    isCompact_pi_infinite (s := fun _ : ℕ => Metric.closedBall (0 : ℂ) 1)
      (fun _ => isCompact_closedBall _ _)
  refine hc.of_isClosed_subset isClosed_closedConvexHull ?_
  exact fun _ hx i => by simpa using Waves.hull_bound hx i

theorem pair_re (x y : Block N) :
    (pair x y).re = avg (uniformLaw _) (fun i => (x i * conj (y i)).re) := by
  simp only [pair, cav, avg, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]

theorem energy_nonneg (x : Block N) : 0 ≤ energy x :=
  avg_nonneg uniformLaw_nonneg fun _ => sq_nonneg _

theorem energy_bound (hN : 0 < N) {x : Block N} (hx : ∀ i, ‖x i‖ ≤ 1) : energy x ≤ 1 := by
  let : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  exact avg_le uniformLaw_nonneg (sum_uniformLaw _) fun i =>
    (pow_le_pow_left₀ (norm_nonneg _) (hx i) 2).trans_eq (one_pow _)

theorem energy_comm (x y : Block N) : energy (x-y) = energy (y-x) := by
  unfold energy
  exact avg_congr fun _ => by rw [Pi.sub_apply, Pi.sub_apply, norm_sub_rev]

theorem energy_smul (x : Block N) (a : ℝ) : energy (a • x) = a^2 * energy x := by
  simp only [energy, Pi.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_avg]

private theorem complex_step (x y : ℂ) (s : ℝ) :
    ‖x + s • y‖^2 = ‖x‖^2 + (2*s) * (x * conj y).re + s^2 * ‖y‖^2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.real_smul, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem energy_step (x y : Block N) (s : ℝ) :
    energy (x + s • y) = energy x + (2*s) * (pair x y).re + s^2 * energy y := by
  simp only [energy, pair_re, Pi.add_apply, Pi.smul_apply, complex_step, avg_add, mul_avg]

private theorem variation {a b : ℝ} (hb : 0 ≤ b)
    (h : ∀ s : ℝ, 0 < s → s ≤ 1 → 0 ≤ 2*s*a + s^2*b) : 0 ≤ a := by
  by_contra! ha
  let s := min 1 (-a / (b+1))
  have hs : 0 < s := lt_min zero_lt_one (div_pos (neg_pos.mpr ha) (by positivity))
  have he := (le_div_iff₀ (by positivity : 0 < b+1)).mp
    (show s ≤ -a / (b+1) from min_le_right _ _)
  have h' : 0 ≤ s * (2*a + s*b) := by linarith only [h s hs (min_le_left _ _)]
  linarith only [nonneg_of_mul_nonneg_right h' hs, he, hs, ha]

/-- Projection does not increase distance to any comparison in the hull. -/
theorem project (W : Waves) (x : Block N) :
    ∃ y ∈ W.hull, ∀ a ∈ W.hull,
      energy (front N y - front N a) ≤ energy (x - front N a) := by
  let f : Word → ℝ := fun y => energy (front N y - x)
  have hcont : Continuous f := by
    unfold f energy avg
    refine continuous_finsetSum _ fun i _ => ?_
    change Continuous (fun y : Word => uniformLaw (Fin N) i * ‖y i.val - x i‖ ^ 2)
    fun_prop
  obtain ⟨y,hy,hmin⟩ := (compact_hull W).exists_isMinOn ⟨_, W.hull_zero⟩ hcont.continuousOn
  refine ⟨y,hy,?_⟩
  intro a ha
  let v := front N y - x
  let d := front N a - front N y
  have hpair : 0 ≤ (pair v d).re := by
    refine variation (energy_nonneg d) fun s hs hs' => ?_
    have hc : (1-s) • y + s • a ∈ W.hull :=
      convex_closedConvexHull hy ha (sub_nonneg.mpr hs') hs.le (by ring)
    have he : f ((1-s) • y + s • a) = energy (v + s • d) := by
      unfold f
      apply congrArg energy
      funext i
      simp only [v, d, front, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
      ring
    have hh : f y ≤ f ((1-s) • y + s • a) := hmin hc
    rw [he, energy_step] at hh
    change energy v ≤ _ at hh
    linarith only [hh]
  have he : front N a - x = v + (1 : ℝ) • d := by
    rw [one_smul, add_comm]
    exact (sub_add_sub_cancel _ _ _).symm
  rw [energy_comm, energy_comm x, he, energy_step]
  change energy d ≤ _
  linarith only [hpair, energy_nonneg v]

end Chowla.Minimax
end
end
