import Mathlib
import Conjectures.Erdos.P436.C45Waves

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

-- Chowla.Ladder.Insertion
noncomputable section
noncomputable section

open scoped ComplexConjugate

namespace Chowla.Ladder
open Levels Levels.Harmonic Levels.Band

variable {P Q : Finset ℕ} {N d : ℕ}

theorem count_multiples (N : ℕ) (hd : 0 < d) :
    multiples (Finset.Icc 1 N) (fun _ => 1) d = (↑(N/d):ℝ) := by
  let V := Finset.Icc 1 (N/d)
  have him : (Finset.Icc 1 N).filter (fun n => d ∣ n) = V.image (fun i => d*i) := by
    ext n
    rw [Finset.mem_filter, Finset.mem_Icc,Finset.mem_image]
    constructor
    · rintro ⟨⟨hl,hu⟩,hdn⟩
      refine ⟨n/d,Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hl hdn) hd,
        Nat.div_le_div_right hu⟩,Nat.mul_div_cancel' hdn⟩
    · rintro ⟨i,hi,rfl⟩
      obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hi
      rw [mul_comm]
      exact ⟨⟨Nat.mul_pos hl hd,(Nat.le_div_iff_mul_le hd).mp hu⟩,dvd_mul_left _ _⟩
  have hinj : Function.Injective (fun i : ℕ => d*i) :=
    fun _ _ h => Nat.mul_left_cancel hd h
  unfold multiples
  rw [← Finset.sum_filter,him,Finset.sum_image hinj.injOn]
  simp [V]

theorem count_le (N : ℕ) (hd : 0 < d) :
    multiples (Finset.Icc 1 N) (fun _ => 1) d ≤ (N:ℝ)/d := by
  rw [count_multiples N hd, le_div_iff₀ (by positivity : 0 < (d:ℝ))]
  exact_mod_cast Nat.div_mul_le_self N d

theorem count_ge (N : ℕ) (hd : 0 < d) :
    (N:ℝ)/d - 1 ≤ multiples (Finset.Icc 1 N) (fun _ => 1) d := by
  rw [count_multiples N hd, sub_le_iff_le_add, div_le_iff₀ (by positivity : 0 < (d:ℝ))]
  have h : N < N/d*d + d := Nat.lt_div_mul_add hd
  rw [add_mul,one_mul]
  exact_mod_cast h.le

theorem mark_sum_lower (hp : ∀ p ∈ P, Nat.Prime p) (hm : 0 < mass P) (N : ℕ) :
    (N:ℝ) - P.card / mass P ≤ ∑ n ∈ Finset.Icc 1 N, mark P n := by
  calc
    _ = (mass P)⁻¹ * ((N:ℝ)*mass P-P.card) := by field_simp
    _ = (mass P)⁻¹ * (∑ p ∈ P, ((N:ℝ)/p-1)) := by
      congr 1
      unfold mass
      rw [Finset.mul_sum,Finset.sum_sub_distrib]
      simp [div_eq_mul_inv]
    _ ≤ (mass P)⁻¹ * (∑ p ∈ P, multiples (Finset.Icc 1 N) (fun _ => 1) p) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun p h => count_ge N (hp p h).pos))
        (by positivity)
    _ = _ := by
      unfold multiples mark
      rw [Finset.sum_comm,Finset.mul_sum]

theorem mark_variance (hp : ∀ p ∈ P, Nat.Prime p) (hm : 0 < mass P) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (mark P n - 1)^2 ≤ ((N:ℝ)+2*P.card)/mass P := by
  have h := mark_sq_weighted (w := fun _ => 1) hp hm (Nat.cast_nonneg N)
    (fun p hp' => count_le N (hp p hp').pos)
    (fun p hp' q hq _ => count_le N (Nat.mul_pos (hp p hp').pos (hp q hq).pos))
  simp only [mul_one] at h
  have he (n : ℕ) : (mark P n - 1)^2 = mark P n ^ 2 - 2 * mark P n + 1 := by ring
  simp_rw [he]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
  have hN : ∑ _ ∈ Finset.Icc 1 N, (1:ℝ) = N := by simp
  rw [hN,add_div,mul_div_assoc]
  linarith only [h,mark_sum_lower hp hm N]

variable {S : Finset ℕ} {X c : ℝ} {a : Word} {H : ℕ} {W : Waves}

theorem harmonic_variance (hp : ∀ p ∈ P, Nat.Prime p) (hm : 0 < mass P)
    (hx : 0 < X) (hc : (P.card:ℝ) ≤ X)
    (hs : ∀ n ∈ S, X ≤ (n:ℝ)*2 ∧ (n:ℝ) ≤ X*2) :
    ∑ n ∈ S, (mark P n - 1)^2/(n:ℝ) ≤ 8/mass P := by
  have hsub : S ⊆ Finset.Icc 1 ⌊X*2⌋₊ := by
    intro n hn
    have hp' : (0:ℝ) < n := by linarith [(hs n hn).1]
    exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hp',Nat.le_floor (hs n hn).2⟩
  calc
    _ ≤ ∑ n ∈ S, (2/X) * (mark P n - 1)^2 := by
      refine Finset.sum_le_sum fun n hn => ?_
      have hp' : (0:ℝ) < n := by linarith [(hs n hn).1]
      rw [← mul_one_div,mul_comm (2/X)]
      exact mul_le_mul_of_nonneg_left
        ((div_le_div_iff₀ hp' hx).mpr (by linarith [(hs n hn).1])) (sq_nonneg _)
    _ ≤ (2/X) * (((↑⌊X*2⌋₊:ℝ)+2*P.card)/mass P) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        ((Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)).trans
          (mark_variance hp hm _)) (by positivity)
    _ ≤ _ := by
      have hfloor := Nat.floor_le (by positivity : 0 ≤ X*2)
      field_simp
      rw [mul_comm X 2] at hfloor
      linarith

theorem weighted_error {u v : ℕ → ℝ} {M : ℝ} (hc : 0 < c)
    (hu : ∑ n ∈ S, u n ^ 2 / (n:ℝ) ≤ 6)
    (hv : ∑ n ∈ S, v n ^ 2 / (n:ℝ) ≤ 8/M)
    (hm : 0 < M) (hb : 1000 ≤ M*c^2) :
    ∑ n ∈ S, |u n| * |v n| / (n:ℝ) ≤ c/4 := by
  have hs : (∑ n ∈ S, |u n| * |v n| / (n:ℝ)) ^ 2 ≤
      (∑ n ∈ S, u n ^ 2 / (n:ℝ)) * ∑ n ∈ S, v n ^ 2 / (n:ℝ) := by
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S (fun _ _ => by positivity)
      (fun _ _ => by positivity) ?_
    intro n _
    rw [div_pow,mul_pow,sq_abs,sq_abs,div_mul_div_comm,sq (n:ℝ)]
  have h₁ := hs.trans (mul_le_mul hu hv (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num))
  have h₂ : 6 * (8/M) ≤ (c/4)^2 := by
    field_simp
    linarith
  nlinarith only [hc,h₁,h₂]

variable {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀]

private theorem point_error (P Q : Finset ℕ) {n : ℕ} (hn : 0 < n) (ha : ‖a n‖ ≤ 1) :
    ‖plain n * conj (a n) / (n:ℂ) - fixed P Q n * conj (a n) / (n:ℂ)‖ ≤
      |mark P n - 1|/(n:ℝ) + |mark P n| * |mark Q n - 1|/(n:ℝ) := by
  have hL : ‖plain n‖ ≤ 1 := signalAt_bound _
  have he : plain n - fixed P Q n =
      -plain n * (((mark P n - 1 + mark P n * (mark Q n - 1)):ℝ):ℂ) := by
    unfold plain fixed
    push_cast
    ring
  rw [← sub_div,← sub_mul,norm_div,norm_mul,Complex.norm_conj,Complex.norm_natCast,
    he,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (abs_nonneg _)) ha).trans ?_
  refine (mul_le_of_le_one_left (abs_nonneg _) hL).trans ?_
  simpa only [abs_mul] using abs_add_le (mark P n - 1) (mark P n * (mark Q n - 1))

theorem insertion_error (hp : ∀ p ∈ P, Nat.Prime p) (hq : ∀ q ∈ Q, Nat.Prime q)
    (hm : 2 ≤ mass P) (hn : 2 ≤ mass Q) (hx : 0 < X)
    (hp' : (P.card:ℝ) ≤ X) (hq' : (Q.card:ℝ) ≤ X)
    (hc : 0 < c) (h₁ : 1000 ≤ mass P*c^2) (h₂ : 1000 ≤ mass Q*c^2)
    (hs : InWindow X 1 a) (ha : ∀ n, ‖a n‖ ≤ 1) :
    ‖ip plain a - ip (fixed P Q) a‖ ≤ c/2 := by
  classical
  let T := (show (Function.support a).Finite from hs.finite).toFinset
  have ht (n : ℕ) : n ∈ T ↔ a n ≠ 0 := by simp [T]
  have hr (n : ℕ) (h : n ∈ T) : X ≤ (n:ℝ)*2 ∧ (n:ℝ) ≤ X*2 := by
    simpa using hs n ((ht n).mp h)
  have hw : Window T 4 := by
    constructor
    · intro n h
      have : 0 < (n:ℝ) := by linarith [(hr n h).1]
      exact_mod_cast this
    · intro n h m h'
      have : (n:ℝ) ≤ 4*m := by linarith [(hr n h).2,(hr m h').1]
      exact_mod_cast this
  have fip (f : Word) : ip f a = ∑ n ∈ T, f n * conj (a n) / (n:ℂ) := by
    refine tsum_eq_sum fun n hn => ?_
    have hz : a n = 0 := by by_contra h; exact hn ((ht n).mpr h)
    simp [hz]
  have hpm : 0 < mass P := by linarith
  have hqm : 0 < mass Q := by linarith
  have hfirst : ∑ n ∈ T, |mark P n - 1|/(n:ℝ) ≤ c/4 := by
    have hu : ∑ n ∈ T, (1:ℝ)^2 / (n:ℝ) ≤ 6 := by
      have hh := hw.harmonic
      norm_num at hh
      simpa only [one_pow] using
        ((show ∑ n ∈ T, 1/(n:ℝ) ≤ 4 by simpa using hh).trans (show (4:ℝ) ≤ 6 by norm_num))
    simpa using weighted_error (u := fun _ => 1) (v := fun n => mark P n - 1) hc hu
      (harmonic_variance hp hpm hx hp' hr) hpm h₁
  have hsecond : ∑ n ∈ T, |mark P n| * |mark Q n - 1|/(n:ℝ) ≤ c/4 := by
    have hu := hw.mark_sq_le hp hm
    norm_num at hu
    exact weighted_error (u := mark P) (v := fun n => mark Q n - 1) hc hu
      (harmonic_variance hq hqm hx hq' hr) hqm h₂
  rw [fip,fip,← Finset.sum_sub_distrib]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n h =>
    point_error P Q (hw.positive n h) (ha n)).trans
      (by rw [Finset.sum_add_distrib]; linarith))

theorem insert_marks (hp : ∀ p ∈ P, Nat.Prime p) (hq : ∀ q ∈ Q, Nat.Prime q)
    (hm : 2 ≤ mass P) (hn : 2 ≤ mass Q) (hx : 0 < X)
    (hp' : (P.card:ℝ) ≤ X) (hq' : (Q.card:ℝ) ≤ X)
    (hc : 0 < c) (h₁ : 1000 ≤ mass P*c^2) (h₂ : 1000 ≤ mass Q*c^2)
    (hH : 0 < H) (hstart : c ≤ best W plain X H 1) :
    c/2 ≤ best W (fixed P Q) X H 1 := by
  have ht : best W plain X H 1 ≤ best W (fixed P Q) X H 1 + c/2 := by
    apply best_le
    intro a ha hk
    have hb := insertion_error hp hq hm hn hx hp' hq' hc h₁ h₂ ha (hk.bound hH)
    have hr := (Complex.re_le_norm _).trans hb
    rw [Complex.sub_re] at hr
    linarith [ip_le_best (f := fixed P Q) hH ha hk]
  linarith

end Chowla.Ladder
end
end

-- Chowla.Ladder.Start
/-! # From sliding intervals to the first aligned length

On each short aligned block only 2h sliding tests can contribute.
Multiplying their sum by n on [X,3X] costs at most 3X, by summing
tail restrictions. This inserts the harmonic weights exactly and uses
the single window I(2X,1), including both end blocks.
-/

noncomputable section
noncomputable section

open scoped ComplexConjugate

namespace Chowla.Ladder
open Levels Levels.Harmonic

variable {X h H : ℕ} {W : Waves} {a f : Word} {A : ℕ → Word} {k c : ℝ}

/-- A test is zero away from its specified sliding interval. -/
def On (u h : ℕ) (a : Word) : Prop := ∀ n, a n ≠ 0 → u ≤ n ∧ n < u+h

/-- Witnesses for a large mean of local correlations. -/
structure SlidingTests (W : Waves) (X h : ℕ) (A : ℕ → Word) : Prop where
  wave : ∀ u ∈ Finset.Ico X (2*X), A u ∈ W.atoms
  supp : ∀ u ∈ Finset.Ico X (2*X), On u h (A u)

def combined (X : ℕ) (A : ℕ → Word) : Word :=
  ∑ u ∈ Finset.Ico X (2*X), A u

theorem scaled_sum {ι : Type*} {b : ι → Word} (s : Finset ι)
    (hb : ∀ i ∈ s, W.Scaled 1 (b i)) :
    W.Scaled s.card (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Waves.Scaled.zero _ _
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,
      (add_comm) (s.card:ℝ)]
    exact (hb i (Finset.mem_insert_self ..)).add
      (ih fun j hj => hb j (Finset.mem_insert_of_mem hj)) zero_le_one (by positivity)

namespace SlidingTests

variable (D : SlidingTests W X h A)
include D

theorem supported (_hx : 0 < X) (hh : h ≤ X) (n : ℕ) (hn : combined X A n ≠ 0) :
    X ≤ n ∧ n ≤ 3*X := by
  have ht : ∃ u ∈ Finset.Ico X (2*X), A u n ≠ 0 := by
    by_contra! h
    apply hn
    rw [combined,Finset.sum_apply]
    exact Finset.sum_eq_zero h
  obtain ⟨u,hu,ha⟩ := ht
  obtain ⟨h₁,h₂⟩ := D.supp u hu n ha
  obtain ⟨h₃,h₄⟩ := Finset.mem_Ico.mp hu
  omega

theorem aligned (hx : 0 < X) (hh : h ≤ X) (hs : H ≤ h) :
    W.Aligned H (2*(h:ℝ)) (combined X A) where
  nonneg := by positivity
  at_zero := by
    by_contra h
    exact hx.not_ge (D.supported hx hh 0 h).1
  read i := by
    let S := Finset.Ico X (2*X)
    let T := S.filter (fun u => u ≤ (i+1)*H ∧ i*H < u+h)
    have hsub : T ⊆ Finset.Ioc (i*H-h) ((i+1)*H) := by
      intro u hu
      obtain ⟨hu,h₁,h₂⟩ := Finset.mem_filter.mp hu
      have h₃ := (Finset.mem_Ico.mp hu).1
      exact Finset.mem_Ioc.mpr ⟨by omega,h₁⟩
    have hc : T.card ≤ 2*h := by
      have hb := Finset.card_le_card hsub
      rw [Nat.card_Ioc,Nat.add_mul,one_mul] at hb
      omega
    let b (u : ℕ) := cut (i*H) ((i+1)*H) (A u)
    have he : cut (i*H) ((i+1)*H) (combined X A) = ∑ u ∈ T, b u := by
      funext n
      rw [Finset.sum_apply]
      by_cases hn : i*H < n ∧ n ≤ (i+1)*H
      · simp only [combined,b,cut,ite_eq_left hn,Finset.sum_apply]
        symm
        apply Finset.sum_subset (show T ⊆ S from Finset.filter_subset ..)
        intro u hu hu'
        by_contra hne
        obtain ⟨hl,hr⟩ := D.supp u hu n hne
        exact hu' (Finset.mem_filter.mpr ⟨hu,hl.trans hn.2,hn.1.trans hr⟩)
      · simp only [b,cut,ite_eq_right hn,Finset.sum_const_zero]
    rw [he]
    exact (scaled_sum T (fun u hu =>
      (Waves.Scaled.atom (D.wave u (Finset.mem_filter.mp hu).1)).restrict _ _)).mono
        (by positivity) (by exact_mod_cast hc)

end SlidingTests

/-- A finite sum of cuts realizing the multiplier n exactly. -/
def tapered (X : ℕ) (a : Word) : Word :=
  ∑ i ∈ Finset.range (3*X), cut i (3*X) a

theorem tapered_eq {n : ℕ} (hn : n ≤ 3*X) :
    tapered X a n = (n:ℂ) * a n := by
  rw [tapered,Finset.sum_apply]
  simp only [cut,hn,and_true]
  rw [← Finset.sum_filter]
  have hf : (Finset.range (3*X)).filter (fun i => i < n) = Finset.range n := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_range]
    omega
  simp [hf, nsmul_eq_mul]

theorem tapered_zero {n : ℕ} (hn : 3*X < n) :
    tapered X a n = 0 := by
  simp [tapered, Finset.sum_apply, cut, hn.not_ge]

theorem tapered_aligned (ha : W.Aligned H k a) :
    W.Aligned H (3*(X:ℝ)*k) (tapered X a) := by
  have ht := Waves.Aligned.sum (w := fun _ => k)
    (v := fun i => cut i (3*X) a) (Finset.range (3*X)) (fun i _ => ha.cut_mem i (3*X))
  simpa [tapered,nsmul_eq_mul] using ht

theorem tapered_supported (D : SlidingTests W X h A) (hx : 0 < X) (hh : h ≤ X) :
    InWindow (2*(X:ℝ)) 1 (tapered X (combined X A)) := by
  intro n hn
  have hu : n ≤ 3*X := le_of_not_gt fun h => hn (tapered_zero h)
  have ha : combined X A n ≠ 0 := by
    intro hz
    exact hn (by rw [tapered_eq hu,hz,mul_zero])
  have hl := (D.supported hx hh n ha).1
  have hl' : (X:ℝ) ≤ n := by exact_mod_cast hl
  have hu' : (n:ℝ) ≤ 3 * X := by exact_mod_cast hu
  rw [Real.rpow_one]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) X]

theorem sliding_identity (D : SlidingTests W X h A) (_hx : 0 < X) (hh : h ≤ X) (f : Word) :
    ip f (tapered X (combined X A)) =
      ∑ u ∈ Finset.Ico X (2*X), corr f (A u) (Finset.Ico u (u+h)) := by
  let S := Finset.Icc 1 (3*X)
  calc
    _ = ∑ n ∈ S, f n * conj (tapered X (combined X A) n) / (n:ℂ) := by
      refine tsum_eq_sum fun n hn => ?_
      by_cases hu : n ≤ 3*X
      · have hz : n = 0 := by
          by_contra hne
          exact hn (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hne,hu⟩)
        simp [hz]
      · simp [tapered_zero (lt_of_not_ge hu)]
    _ = ∑ n ∈ S, f n * conj (combined X A n) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hn
      have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hl
      rw [tapered_eq hu,map_mul,Complex.conj_natCast]
      field_simp
    _ = ∑ u ∈ Finset.Ico X (2*X), ∑ n ∈ S, f n * conj (A u n) := by
      simp only [combined,Finset.sum_apply,map_sum,Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = _ := by
      refine Finset.sum_congr rfl fun u hu => ?_
      have hsub : Finset.Ico u (u+h) ⊆ S := by
        intro n hn
        obtain ⟨hl,hr⟩ := Finset.mem_Ico.mp hn
        obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp hu
        exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
      symm
      refine Finset.sum_subset hsub fun n _ hn => ?_
      have hz : A u n = 0 := by
        by_contra hne
        exact hn (Finset.mem_Ico.mpr (D.supp u hu n hne))
      simp [hz]

theorem initial_best (D : SlidingTests W X h A) (hx : 0 < X) (hh : h ≤ X) (hH : 0 < H)
    (hs : H ≤ h) (hstart : c * X * h ≤
      (∑ u ∈ Finset.Ico X (2*X), corr f (A u) (Finset.Ico u (u+h))).re) :
    c/6 ≤ best W f (2*(X:ℝ)) H 1 := by
  have he := ip_le_cost_mul_best (f := f) hH (tapered_supported D hx hh)
    (tapered_aligned (D.aligned hx hh hs))
  rw [sliding_identity D hx hh] at he
  have hh' : 0 < h := hH.trans_le hs
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (X:ℝ)*h)
  linarith

/-- Rotation by a constant phase is allowed in the family of waves. -/
def Phased (W : Waves) : Prop :=
  ∀ (a : Word), a ∈ W.atoms → ∀ t : ℂ, ‖t‖ = 1 → (t • a) ∈ W.atoms

private def phase (v : ℂ) : ℂ := if v = 0 then 1 else v / (‖v‖:ℂ)

private theorem phase_unit (v : ℂ) : ‖phase v‖ = 1 := by
  by_cases hv : v = 0
  · simp [phase,hv]
  · rw [phase,ite_eq_right hv,norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr hv)]

private theorem phase_real (v : ℂ) : conj (phase v) * v = (‖v‖:ℂ) := by
  by_cases hv : v = 0
  · simp [phase,hv]
  · have h : (‖v‖:ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hv
    rw [phase,ite_eq_right hv,map_div₀,Complex.conj_ofReal,div_mul_eq_mul_div,
      mul_comm (conj v),Complex.mul_conj,Complex.normSq_eq_norm_sq]
    push_cast
    field_simp

theorem initial_of_norm (D : SlidingTests W X h A) (hphase : Phased W)
    (hx : 0 < X) (hh : h ≤ X) (hH : 0 < H) (hs : H ≤ h)
    (hstart : c * X * h ≤
      ∑ u ∈ Finset.Ico X (2*X), ‖corr f (A u) (Finset.Ico u (u+h))‖) :
    c/6 ≤ best W f (2*(X:ℝ)) H 1 := by
  let v (u : ℕ) := corr f (A u) (Finset.Ico u (u+h))
  let B (u : ℕ) := phase (v u) • A u
  have hB : SlidingTests W X h B := by
    refine ⟨fun u hu => hphase _ (D.wave u hu) _ (phase_unit _),?_⟩
    intro u hu n hn
    exact D.supp u hu n fun hz => hn (by simp [B,hz])
  have he (u : ℕ) : corr f (B u) (Finset.Ico u (u+h)) = (‖v u‖:ℂ) := by
    rw [← phase_real]
    unfold B
    change _ = _ * corr f (A u) (Finset.Ico u (u+h))
    unfold corr
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Pi.smul_apply,smul_eq_mul,map_mul]
    ring
  apply initial_best hB hx hh hH hs
  simpa only [he,Complex.re_sum,Complex.ofReal_re] using hstart

end Chowla.Ladder
end
end

-- Chowla.Ladder.Index
/-! # The powers of two for a simultaneous pair of bands -/

noncomputable section
noncomputable section
open Filter

namespace Chowla.Ladder
open Levels Levels.Harmonic Levels.Band

def Index (H k : ℕ) : Prop :=
  (H:ℝ)^(29/400:ℝ) ≤ k ∧ (k:ℝ) ≤ (H:ℝ)^(19/240:ℝ)

def fence (H : ℕ) : ℝ := (H:ℝ)^(19/240:ℝ)+1

/-- Prime bands with half-open endpoints. -/
structure Narrow (P : Finset ℕ) (k : ℕ) (ξ : ℝ) : Prop where
  prime : ∀ p ∈ P, Nat.Prime p
  nonempty : P.Nonempty
  range : ∀ p ∈ P, (2:ℝ)^k ≤ p ∧ (p:ℝ) < (2:ℝ)^k * (2:ℝ)^ξ

variable {H k ℓ T : ℕ} {X Y ξ : ℝ} {P Q : Finset ℕ}

theorem Narrow.edge (hp : Narrow P k ξ) (hx : 0 < X) (hh : 0 < H)
    (hξ : 0 ≤ ξ) (hξ' : ξ ≤ 1) :
    Edge P X ((2:ℝ)^k*X) H (2^k*H) ξ := by
  refine Edge.of_band (B := 2^k) hp.prime hp.nonempty hx hh (by positivity)
    (by push_cast; rfl) rfl hξ hξ' ?_
  intro p hm
  push_cast
  exact ⟨(hp.range p hm).1,(hp.range p hm).2.le⟩

theorem Narrow.shifted_edge (hp : Narrow P (k-ℓ) ξ) (hl : ℓ ≤ k) (hx : 0 < X) (hh : 0 < H)
    (hξ : 0 ≤ ξ) (hξ' : ξ ≤ 1) :
    Edge P ((2:ℝ)^ℓ*X) ((2:ℝ)^k*X) (2^ℓ*H) (2^k*H) ξ := by
  have h := hp.edge (X := (2:ℝ)^ℓ*X) (H := 2^ℓ*H) (by positivity) (by positivity) hξ hξ'
  rw [← mul_assoc,← pow_add,Nat.sub_add_cancel hl,← mul_assoc,← pow_add,
    Nat.sub_add_cancel hl] at h
  exact h

theorem Narrow.upper (hp : Narrow P k ξ) (hξ : ξ ≤ 1) {p : ℕ} (hm : p ∈ P) :
    (p:ℝ) < 2^(k+1) := by
  rw [pow_succ]
  refine (hp.range _ hm).2.trans_le (mul_le_mul_of_nonneg_left ?_ (by positivity))
  simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hξ

theorem Narrow.disjoint (hp : Narrow P k ξ) (hq : Narrow Q (k-ℓ) ξ)
    (hl : ℓ ≤ k) (hl' : 0 < ℓ) (hξ : ξ ≤ 1) : Disjoint P Q := by
  refine Finset.disjoint_left.mpr fun p h₁ h₂ => ?_
  have hh := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : k-ℓ+1 ≤ k)
  exact (hq.upper hξ h₂).not_ge (hh.trans (hp.range p h₁).1)

theorem Narrow.log_lt (hp : Narrow P k ξ) (hξ : ξ ≤ 1) {p : ℕ} (hm : p ∈ P) :
    Real.log p < (k:ℝ)+1 := by
  have hp' := (hp.prime p hm).pos
  have h := Real.log_lt_log (by positivity) (hp.upper hξ hm)
  rw [Real.log_pow,Nat.cast_add,Nat.cast_one] at h
  exact h.trans_le (mul_le_of_le_one_right (by positivity)
    (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]))

theorem Index.fence_bound (hi : Index H k) (ht : H ≤ T) :
    (k:ℝ)+1 ≤ fence T := by
  exact add_le_add_left (hi.2.trans (Real.rpow_le_rpow (by positivity)
    (by exact_mod_cast ht : (H:ℝ) ≤ T) (by norm_num))) 1

theorem Index.log_upper (hi : Index H k) (hh : 0 < H) :
    Real.log ((2:ℝ)^k) ≤ (H:ℝ)^(1/10:ℝ) := by
  rw [Real.log_pow]
  exact (mul_le_of_le_one_right (by positivity)
    (show Real.log 2 ≤ 1 by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)])).trans
    (hi.2.trans <| Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hh) (by norm_num))

/-- Sufficiently large H separates the two bands and puts the first
dyadic endpoint in the interval of §A.5. -/
theorem index_eventually :
    ∀ᶠ H : ℕ in atTop, ∀ k ℓ : ℕ, Index H k → Gap H ℓ →
      ℓ < k ∧ (H:ℝ)^(1/20:ℝ) ≤ Real.log ((2:ℝ)^k) := by
  have hs := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 29/400 - 1/15)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_gt_atTop 0,hs.eventually_gt_atTop 3] with H hh h
  intro k ℓ hi g
  change 3 < (H:ℝ)^(29/400 - 1/15:ℝ) at h
  have hlarge : 3*(H:ℝ)^(1/15:ℝ) < (k:ℝ) := by
    apply lt_of_lt_of_le _ hi.1
    have hb := mul_lt_mul_of_pos_right h (by positivity : 0 < (H:ℝ)^(1/15:ℝ))
    rw [← Real.rpow_add (by positivity),sub_add_cancel] at hb
    exact hb
  constructor
  · exact_mod_cast (g.bounds.2.trans_lt hlarge)
  · have hlog : 1/2 ≤ Real.log 2 := by
      linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
    have hb := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hh : (1:ℝ) ≤ H)
      (by norm_num : (1/20:ℝ) ≤ 1/15)
    rw [Real.log_pow]
    linarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg k)]

/-- The small dyadic bands lie below every fixed positive power of
log X when the target length is at most 2R^12, R = log log X. -/
theorem fence_exp {a : ℝ} (ha : 0 < a) :
    ∀ᶠ R : ℝ in atTop, ∀ T : ℕ, (T:ℝ) ≤ 2*R^12 → fence T < a*R := by
  have ht := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/20)).eventually
    (gt_mem_nhds (by positivity : 0 < a/3))
  filter_upwards [ht,eventually_ge_atTop 1] with R hR hpos
  intro T hT
  have hp : 0 < R := by linarith
  have h₁ : (T:ℝ)^(19/240:ℝ) ≤ 2*R^(19/20:ℝ) := by
    refine le_trans (Real.rpow_le_rpow (by positivity) hT (by norm_num : (0:ℝ) ≤ 19/240)) ?_
    rw [Real.mul_rpow (by norm_num) (by positivity),← Real.rpow_natCast_mul hp.le]
    have he : ((12:ℕ):ℝ) * (19/240:ℝ) = 19/20 := by norm_num
    rw [he]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (by norm_num : (19/240:ℝ) ≤ 1)
  have h₂ : R^(19/20:ℝ) < a/3 * R := by
    have hb := mul_lt_mul_of_pos_right hR hp
    rw [← Real.rpow_add_one hp.ne',show -(1/20:ℝ)+1 = 19/20 by norm_num] at hb
    exact hb
  have h₃ := Real.one_le_rpow hpos (by norm_num : (0:ℝ) ≤ 19/20)
  unfold fence
  linarith

end Chowla.Ladder
end
end

-- Chowla.Ladder.Stage
noncomputable section
noncomputable section

open Filter

namespace Chowla.Ladder
open Levels Levels.Harmonic Levels.Band

def Full (P : Finset ℕ) (k : ℕ) (ξ : ℝ) : Prop :=
  ∀ p : ℕ, Nat.Prime p → (2:ℝ)^k ≤ p → (p:ℝ) < (2:ℝ)^k * (2:ℝ)^ξ → p ∈ P

def Selector (W : Waves) (Z : ℝ) (H ℓ : ℕ) (δ : ℝ) : Prop :=
  ∀ f : Word, NormBound f →
    ∃ (k : ℕ) (P Q : Finset ℕ) (ε : ℝ), Index H k ∧
      Narrow P k (width δ) ∧ Full P k (width δ) ∧ Narrow Q (k-ℓ) (width δ) ∧
      ε ≤ goal δ ∧ Removes W f P Z H ε ∧ Removes W f Q Z H ε ∧
      Removes W f P ((2:ℝ)^ℓ*Z) (2^ℓ*H) ε

def RaiseAt (W : Waves) (Z : ℝ) (H : ℕ) (δ : ℝ) : Prop :=
  ∀ (k : ℕ) (P : Finset ℕ), Index H k → Narrow P k (width δ) → Full P k (width δ) →
    (H:ℝ)^(1/20:ℝ) ≤ Real.log ((2:ℝ)^k) →
    Real.log ((2:ℝ)^k) ≤ (H:ℝ)^(1/10:ℝ) →
    (2:ℝ)^k ≤ Real.sqrt (Real.log Z) → goal δ ≤ width δ → width δ ≤ 1 →
    Raised W P Z ((2:ℝ)^k*Z) H (2^k*H) (width δ) (z δ)

structure Exterior (A B : Finset ℕ) (T : ℕ) : Prop where
  first : ∀ p ∈ A, Nat.Prime p
  second : ∀ q ∈ B, Nat.Prime q
  separate : Disjoint A B
  mass₁ : 2 ≤ mass A
  mass₂ : 2 ≤ mass B
  large₁ : ∀ p ∈ A, fence T ≤ Real.log p
  large₂ : ∀ p ∈ B, fence T ≤ Real.log p

variable {W : Waves} {A B P : Finset ℕ} {Z c δ s : ℝ} {H T ℓ k : ℕ}

theorem Exterior.norm {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀] (e : Exterior A B T) :
    NormBound (fixed A B) := fixed_norm e.first e.second e.separate e.mass₁ e.mass₂

def Active {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀] (T : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → Real.log p < fence T → ∀ n, signalAt (p*n) = rot p * signalAt n

theorem Exterior.sign {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀] (act : Active T) (e : Exterior A B T) (hn : Narrow P k (width δ))
    (hδ : Small δ) (hk : (k:ℝ)+1 ≤ fence T) :
    ∀ p ∈ P, ∀ n, fixed A B (p*n) = rot p * fixed A B n := by
  intro p hp n
  have hlt := (hn.log_lt hδ.width_one hp).trans_le hk
  exact fixed_sign (act p (hn.prime p hp) hlt) (hn.prime p hp) e.first e.second
    (fun h => hlt.not_ge (e.large₁ p h)) (fun h => hlt.not_ge (e.large₂ p h)) n

structure Usable (c : ℝ) (H : ℕ) : Prop where
  ready : Ready c H
  pos : 0 < H
  index : ∀ k ℓ : ℕ, Index H k → Gap H ℓ →
    ℓ < k ∧ (H:ℝ)^(1/20:ℝ) ≤ Real.log ((2:ℝ)^k)

theorem usable_eventually (hc : 0 < c) (hc' : c < 1) :
    ∀ᶠ H : ℕ in atTop, Usable c H := by
  filter_upwards [always_ready hc hc',eventually_gt_atTop 0,index_eventually] with H h₁ h₂ h₃
  exact ⟨h₁,h₂,h₃⟩

theorem band_below_sqrt (hi : Index H k) (ht : H ≤ T)
    (hz : 1 < Z) (hf : fence T ≤ Real.log (Real.log Z) / 2) :
    (2:ℝ)^k ≤ Real.sqrt (Real.log Z) := by
  have hp := Real.log_pos hz
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_sqrt hp.le,Real.log_pow]
  have h₂ : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith [hi.fence_bound ht,mul_le_of_le_one_right (Nat.cast_nonneg k) h₂]

theorem one_change {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀] (act : Active T) (e : Exterior A B T) (hu : Usable c H) (ht : H ≤ T)
    (g : Gap H ℓ) (hz : 1 < Z) (hf : fence T ≤ Real.log (Real.log Z) / 2)
    (sel : Selector W Z H ℓ (threshold c H)) (raise : RaiseAt W Z H (threshold c H))
    (hs : 1 ≤ s) (hs' : s ≤ 2)
    (hstart : threshold c H ≤ best W (fixed A B) Z H s) :
    threshold c (2^ℓ*H) ≤
      best W (fixed A B) ((2:ℝ)^ℓ*Z) (2^ℓ*H) (target s (threshold c H)) := by
  obtain ⟨k,P,Q,ε,hi,hp,hfull,hq,he,h₁,h₂,h₃⟩ := sel (fixed A B) e.norm
  have hd := hu.ready.small
  have hh := hu.pos
  have hx : 0 < Z := by linarith
  have hℓ : 0 < ℓ := by
    by_contra! hz
    have h := g.lower
    simp [show ℓ = 0 by omega] at h
    omega
  obtain ⟨hl,hlow⟩ := hu.index k ℓ hi g
  have hk := hi.fence_bound ht
  have hk' : (↑(k-ℓ):ℝ)+1 ≤ fence T :=
    le_trans (add_le_add_left (Nat.cast_le.mpr (Nat.sub_le k ℓ)) 1) hk
  have D : Inputs W (fixed A B) P Q Z ((2:ℝ)^ℓ*Z) ((2:ℝ)^k*Z)
      H (2^ℓ*H) (2^k*H) (threshold c H) ε :=
    ⟨hp.edge hx hh (width_nonneg _) hd.width_one,
      hq.shifted_edge hl.le hx hh (width_nonneg _) hd.width_one,
      hp.disjoint hq hl.le hℓ hd.width_one,e.sign act hp hd hk,e.sign act hq hd hk',
      hd,hh,by positivity,he,e.norm.local hd.pos W P Z H,h₁,h₂,h₃,
      raise k P hi hp hfull hlow (hi.log_upper hh) (band_below_sqrt hi ht hz hf)
        hd.goal_le_width hd.width_one⟩
  exact (hu.ready.next ℓ g.lower).trans (D.change hs hs' hstart)

end Chowla.Ladder
end
end

-- Chowla.Ladder.Chain
noncomputable section
noncomputable section
open Filter

namespace Chowla.Ladder
open Levels Levels.Harmonic

def R (X : ℝ) := Real.log (Real.log X)
def height (X : ℝ) := ⌈(R X)^12⌉₊
def Y (X : ℝ) (H₀ H : ℕ) := 2*X/H₀ * H
def room (δ : ℝ) := 2 - 200000*δ^2

variable {W : Waves} {A B : Finset ℕ} {X c δ δ' : ℝ} {H₀ H T M ℓ : ℕ}

theorem room_start (h : Small δ) : 1 ≤ room δ := by
  unfold room
  linarith [h.square_small]

theorem room_max (δ : ℝ) : room δ ≤ 2 := sub_le_self _ (by positivity)

theorem room_next (hd : 0 < δ') (h : δ' ≤ δ/2) :
    target (room δ) δ ≤ room δ' := by
  have hs := pow_le_pow_left₀ hd.le h 2
  unfold target room
  linarith [sq_nonneg δ]

theorem best_mono (W : Waves) (f : Word) (H : ℕ) (hx : 0 < X) (hh : 0 < H)
    {r s : ℝ} (he : r ≤ s) : best W f X H r ≤ best W f X H s :=
  best_le fun _ ha hk => ip_le_best hh (ha.mono hx he) hk

theorem Y_first (X : ℝ) (h₀ : 0 < H₀) : Y X H₀ H₀ = 2*X := by
  unfold Y
  field_simp

theorem Y_next (X : ℝ) (H₀ H ℓ : ℕ) : Y X H₀ (2^ℓ*H) = (2:ℝ)^ℓ * Y X H₀ H := by
  unfold Y
  push_cast
  ring

theorem Y_lower (hx : 0 < X) (h₀ : 0 < H₀) (hh : H₀ ≤ H) : 2*X ≤ Y X H₀ H := by
  calc
    _ = Y X H₀ H₀ := (Y_first X h₀).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hh) (by positivity)

theorem Y_upper (hx : 0 < X) (h₀ : 0 < H₀) (hh : H ≤ T) : Y X H₀ H ≤ 2*X*T := by
  unfold Y
  exact mul_le_mul (div_le_self (by positivity) (by exact_mod_cast h₀))
    (Nat.cast_le.mpr hh) (by positivity) (by positivity)

theorem R_mono {Z : ℝ} (hx : 1 < X) (hz : X ≤ Z) : R X ≤ R Z :=
  Real.log_le_log (Real.log_pos hx) (Real.log_le_log (by linarith) hz)

structure Base (X : ℝ) (T : ℕ) : Prop where
  gt : 1 < X
  pos : 0 < R X
  upper : (T:ℝ) ≤ 2*(R X)^12
  short : 64*(T:ℝ) ≤ X
  log_size : (T:ℝ) ≤ Real.log X
  fence_le : fence T ≤ R X / 2

def Early (W : Waves) (c : ℝ) (M : ℕ) : Prop :=
  ∀ H : ℕ, M ≤ H → ∀ Z : ℝ, 1 < Z → 0 < R Z → 64*(H:ℝ) ≤ Z →
    (H:ℝ) ≤ 2*(R Z)^12 → ∀ ℓ : ℕ, Gap H ℓ →
    Selector W Z H ℓ (threshold c H) ∧ RaiseAt W Z H (threshold c H)

structure Cutoff (W : Waves) (c : ℝ) (M : ℕ) : Prop where
  usable : ∀ H ≥ M, Usable c H
  early : Early W c M

theorem Base.comparisons (b : Base X T) (h₀ : 0 < H₀) (hh : H₀ ≤ H) (ht : H ≤ T) :
    1 < Y X H₀ H ∧ 0 < R (Y X H₀ H) ∧ 64*(H:ℝ) ≤ Y X H₀ H ∧
      (H:ℝ) ≤ 2*(R (Y X H₀ H))^12 ∧ fence T ≤ R (Y X H₀ H) / 2 := by
  have hx := b.gt
  have hx' : 0 < X := by linarith
  have hlow : X ≤ Y X H₀ H := le_trans (by linarith) (Y_lower hx' h₀ hh)
  have hr := R_mono hx hlow
  have hT : (H:ℝ) ≤ T := by exact_mod_cast ht
  have h₁ := (mul_le_mul_of_nonneg_left hT (by norm_num : (0:ℝ) ≤ 64)).trans b.short
  exact ⟨hx.trans_le hlow,b.pos.trans_le hr,h₁.trans hlow,
    (hT.trans b.upper).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ b.pos.le hr 12) (by norm_num)), b.fence_le.trans (by linarith)⟩

theorem propagate {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀] (act : Active T) (route : Route H₀ H) (ht : H ≤ T)
    (b : Base X T) (d : Cutoff W c M) (hM : M ≤ H₀) (e : Exterior A B T)
    (hstart : threshold c H₀ ≤ best W (fixed A B) (2*X) H₀ 1) :
    threshold c H ≤ best W (fixed A B) (Y X H₀ H) H (room (threshold c H)) := by
  have h₀ := (d.usable H₀ hM).pos
  induction route with
  | start =>
    rw [Y_first X h₀]
    have hx : 0 < X := lt_trans zero_lt_one b.gt
    exact hstart.trans (best_mono W _ H₀ (by positivity) h₀
      (room_start (d.usable H₀ hM).ready.small))
  | @extend H ℓ p g ih =>
    have hH : H ≤ 2^ℓ*H := Nat.le_mul_of_pos_left _ (by positivity)
    have ht' := hH.trans ht
    have hu := d.usable H (hM.trans p.mono)
    have hu' := d.usable _ (hM.trans (p.mono.trans hH))
    obtain ⟨hz,hr,hy,hr',hf⟩ := b.comparisons h₀ p.mono ht'
    obtain ⟨sel,raise⟩ := d.early H (hM.trans p.mono) _ hz hr hy hr' ℓ g
    have he := one_change act e hu ht' g hz hf sel raise
      (room_start hu.ready.small) (room_max _) (ih ht')
    rw [Y_next]
    have hz' := lt_trans zero_lt_one hz
    exact he.trans (best_mono W _ _ (by positivity) hu'.pos
      (room_next hu'.ready.small.pos (hu.ready.half g.lower)))

theorem reach_last {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀] (act : Active T) (route : Route H₀ H) (ht : H ≤ T)
    (b : Base X T) (d : Cutoff W c M) (hM : M ≤ H₀) (e : Exterior A B T)
    (hstart : threshold c H₀ ≤ best W (fixed A B) (2*X) H₀ 1) :
    threshold c H ≤ best W (fixed A B) (Y X H₀ H) H 2 := by
  have h₀ := (d.usable H₀ hM).pos
  have hy := (b.comparisons h₀ route.mono ht).1
  exact (propagate act route ht b d hM e hstart).trans
    (best_mono W _ H (lt_trans zero_lt_one hy) (h₀.trans_le route.mono) (room_max _))

end Chowla.Ladder
end
end

-- Chowla.Ladder.Growth
/-! # Simultaneous control of the initial and final scales -/

noncomputable section
noncomputable section
open Filter

namespace Chowla.Ladder

theorem R_tendsto : Tendsto R atTop atTop :=
  Real.tendsto_log_atTop.comp Real.tendsto_log_atTop

theorem height_tendsto : Tendsto height atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [R_tendsto.eventually_ge_atTop (b:ℝ),R_tendsto.eventually_ge_atTop 1]
    with X hx hx'
  have hh : (b:ℝ) ≤ (height X:ℝ) :=
    hx.trans ((le_self_pow₀ hx' (by decide : 12 ≠ 0)).trans (Nat.le_ceil _))
  exact_mod_cast hh

theorem height_upper {X : ℝ} (hX : 1 ≤ R X) : (height X:ℝ) ≤ 2*(R X)^12 := by
  have hu := Nat.ceil_lt_add_one (show 0 ≤ (R X)^12 by positivity)
  unfold height
  linarith [one_le_pow₀ hX (n := 12)]

theorem base_eventually : ∀ᶠ X : ℝ in atTop, Base X (height X) := by
  have h₁ := (Real.tendsto_exp_div_pow_atTop 12).comp R_tendsto
  have h₂ := R_tendsto.eventually (fence_exp (by norm_num : (0:ℝ) < 1/2))
  filter_upwards [eventually_gt_atTop (1:ℝ),R_tendsto.eventually_ge_atTop 1,
    h₁.eventually_ge_atTop 128,h₂] with X hx hr hh hf
  have hb := height_upper hr
  have hpos : 0 < R X := by linarith
  change 128 ≤ Real.exp (R X) / (R X)^12 at hh
  rw [le_div_iff₀ (by positivity)] at hh
  have he : Real.exp (R X) = Real.log X := Real.exp_log (Real.log_pos hx)
  refine ⟨hx,hpos,hb,?_,?_,?_⟩
  · linarith [Real.log_le_self (by linarith : 0 ≤ X)]
  · linarith [Nat.cast_nonneg (α := ℝ) (height X)]
  · linarith [hf _ hb]

theorem final_z {X c : ℝ} {H : ℕ} (hc : c ≤ 1) (hh : H ≤ height X)
    (hbase : Base X (height X)) (h₁ : 1 ≤ triple H)
    (h₂ : 0 < Real.log (Real.log (H:ℝ))) (h₃ : 0 < Real.log (H:ℝ)) (hH : 0 < H) :
    z (threshold c H) ≤ R X := by
  rw [threshold_z c (by linarith)]
  have ht : (triple H)^c ≤ triple H := by
    simpa using Real.rpow_le_rpow_of_exponent_le h₁ hc
  refine ht.trans ?_
  have h₄ : Real.log (Real.log (H:ℝ)) ≤ Real.log (H:ℝ) := Real.log_le_self h₃.le
  have hh' : (H:ℝ) ≤ height X := by exact_mod_cast hh
  have hd : Real.log (H:ℝ) ≤ Real.log (height X:ℝ) :=
    Real.log_le_log (by positivity) hh'
  unfold triple
  apply le_trans (Real.log_le_self h₂.le)
  apply le_trans _ (show Real.log (height X:ℝ) ≤ R X from ?_)
  · exact h₄.trans hd
  · have htop : 0 < (height X:ℝ) := by exact_mod_cast hH.trans_le hh
    exact Real.log_le_log htop hbase.log_size

/-- The cutoff can be chosen once, before the input length and the
number of steps are known. -/
structure Tail (c b C : ℝ) (J M : ℕ) : Prop where
  pos : 1 ≤ M
  exponent : c ≤ 1
  powers : ∀ q ≥ M, 4*q^30 ≤ 2^q
  usable : ∀ H ≥ M, Usable c H
  small : ∀ H ≥ M, threshold c H ≤ b/12
  constants : ∀ H ≥ M, (100000 * (J:ℝ)^3)^2 ≤ 1 / threshold c H
  cost : ∀ H ≥ M, 384*C ≤ 1 / threshold c H
  logs : ∀ H ≥ M, 1 ≤ triple H ∧ 0 < Real.log (Real.log (H:ℝ)) ∧ 0 < Real.log (H:ℝ)

theorem tail_exists {c b C : ℝ} (hc : 0 < c) (hc' : c < 1) (hb : 0 < b)
    (J N : ℕ) : ∃ M ≥ N, Tail c b C J M := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hsmall := (threshold_tendsto hc).eventually (gt_mem_nhds (by positivity : 0 < b/12))
  have ht := (tendsto_rpow_atTop (by positivity : 0 < c/100)).comp triple_tendsto
  have h1 : ∀ᶠ H : ℕ in atTop, 1 / threshold c H = (triple H)^(c/100) := by
    filter_upwards [triple_tendsto.eventually_gt_atTop 0] with H h
    rw [threshold,Real.rpow_neg h.le,one_div,inv_inv]
  have hinv : Tendsto (fun H => 1 / threshold c H) atTop atTop := ht.congr' (h1.mono fun _ h => h.symm)
  have hh : ∀ᶠ H : ℕ in atTop, 1 ≤ H ∧ 4*H^30 ≤ 2^H ∧ Usable c H ∧
      threshold c H ≤ b/12 ∧ (100000*(J:ℝ)^3)^2 ≤ 1 / threshold c H ∧
      384*C ≤ 1 / threshold c H ∧ 1 ≤ triple H ∧ 0 < Real.log (Real.log (H:ℝ)) ∧
      0 < Real.log (H:ℝ) := by
    filter_upwards [eventually_ge_atTop 1,large_log_power,usable_eventually hc hc',hsmall,
      hinv.eventually_ge_atTop ((100000*(J:ℝ)^3)^2),hinv.eventually_ge_atTop (384*C),
      triple_tendsto.eventually_ge_atTop 1,(Real.tendsto_log_atTop.comp hlog).eventually_gt_atTop 0,
      hlog.eventually_gt_atTop 0] with H h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
    exact ⟨h₁,h₂,h₃,h₄.le,h₅,h₆,h₇,h₈,h₉⟩
  obtain ⟨M,hM⟩ := eventually_atTop.1 (hh.and (eventually_ge_atTop N))
  have h (H : ℕ) (hH : M ≤ H) := (hM H hH).1
  exact ⟨M,(hM M le_rfl).2,(h M le_rfl).1,hc'.le,fun q hq => (h q hq).2.1,
    fun H hH => (h H hH).2.2.1,fun H hH => (h H hH).2.2.2.1,
    fun H hH => (h H hH).2.2.2.2.1,fun H hH => (h H hH).2.2.2.2.2.1,
    fun H hH => (h H hH).2.2.2.2.2.2⟩

end Chowla.Ladder
end
end

-- Chowla.Ladder.Short
/-! # Size and reciprocal mass of a narrow band -/

noncomputable section
noncomputable section
open Filter Finset

namespace Chowla.Ladder
open Levels Levels.Band

/-- Half-open band at an integer lower endpoint and real log-width. -/
def strip (x : ℕ) (ξ : ℝ) : Finset ℕ :=
  (Ico x (2*x)).filter (fun p => Nat.Prime p ∧ (p:ℝ) < x*(2:ℝ)^ξ)

/-- Dyadic strip at the small-prime levels. -/
def row (ξ : ℝ) (k : ℕ) := strip (2^k) ξ

variable {ξ X : ℝ} {P : Finset ℕ} {x k j : ℕ}

theorem mem_strip (hξ : ξ ≤ 1) {p : ℕ} :
    p ∈ strip x ξ ↔ Nat.Prime p ∧ (x:ℝ) ≤ p ∧ (p:ℝ) < x*(2:ℝ)^ξ := by
  rw [strip,mem_filter,mem_Ico]
  constructor
  · rintro ⟨⟨hl,_⟩,hp,hu⟩
    exact ⟨hp,by exact_mod_cast hl,hu⟩
  · rintro ⟨hp,hl,hu⟩
    have hpow : (2:ℝ)^ξ ≤ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hξ
    have h₁ := hu.trans_le (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg x))
    rw [mul_comm] at h₁
    exact ⟨⟨by exact_mod_cast hl,by exact_mod_cast h₁⟩,hp,hu⟩

theorem mem_row (hξ : ξ ≤ 1) {p : ℕ} :
    p ∈ row ξ k ↔ Nat.Prime p ∧ (2:ℝ)^k ≤ p ∧ (p:ℝ) < (2:ℝ)^k * (2:ℝ)^ξ := by
  rw [row,mem_strip hξ]
  push_cast
  rfl

theorem strip_prime (x : ℕ) (ξ : ℝ) (p : ℕ) (h : p ∈ strip x ξ) : Nat.Prime p :=
  (mem_filter.mp h).2.1

theorem strip_dyadic (x : ℕ) (ξ : ℝ) (p : ℕ) (h : p ∈ strip x ξ) :
    x ≤ p ∧ p < 2*x := mem_Ico.mp (mem_filter.mp h).1

theorem row_range (hξ : ξ ≤ 1) (hn : (row ξ k).Nonempty) :
    Narrow (row ξ k) k ξ :=
  ⟨strip_prime _ _,hn,fun _ h => ((mem_row hξ).mp h).2⟩

theorem row_full (hξ : ξ ≤ 1) (k : ℕ) : Full (row ξ k) k ξ :=
  fun _ hp hl hu => (mem_row hξ).mpr ⟨hp,hl,hu⟩

theorem row_disjoint (ξ : ℝ) (hne : k ≠ j) : Disjoint (row ξ k) (row ξ j) := by
  refine disjoint_left.mpr fun p hk hj => ?_
  obtain ⟨hk,hk'⟩ := strip_dyadic _ _ p hk
  obtain ⟨hj,hj'⟩ := strip_dyadic _ _ p hj
  rcases lt_or_gt_of_ne hne with h|h
  · have ht := Nat.pow_le_pow_right (by decide : 0 < 2) (show k+1 ≤ j from h)
    rw [pow_succ'] at ht
    omega
  · have ht := Nat.pow_le_pow_right (by decide : 0 < 2) (show j+1 ≤ k from h)
    rw [pow_succ'] at ht
    omega

theorem strip_card (x : ℕ) (ξ : ℝ) : (strip x ξ).card ≤ x := by
  have hc := card_le_card (show strip x ξ ⊆ Ico x (2*x) from filter_subset ..)
  rw [Nat.card_Ico] at hc
  omega

theorem strip_upper (hx : 0 < x) (ξ : ℝ) : mass (strip x ξ) ≤ 1 := by
  calc
    _ ≤ ∑ _ ∈ strip x ξ, 1/(x:ℝ) := sum_le_sum fun p h =>
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (strip_dyadic _ _ _ h).1)
    _ = ((strip x ξ).card:ℝ) / x := by simp [div_eq_mul_inv]
    _ ≤ _ := (div_le_one (by positivity)).mpr (by exact_mod_cast strip_card x ξ)

/-- A cardinality bound implies a lower mass estimate. -/
theorem mass_lower (hx : 1 < X)
    (hr : ∀ p ∈ P, Nat.Prime p ∧ (p:ℝ) ≤ 2*X)
    (hc : X*ξ ≤ 32*(P.card:ℝ)*Real.log X) :
    ξ / (64*Real.log X) ≤ mass P := by
  have hx' : 0 < X := by linarith
  have hl := Real.log_pos hx
  calc
    _ ≤ (P.card:ℝ)/(2*X) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    _ = ∑ _ ∈ P, 1/(2*X) := by simp [div_eq_mul_inv]
    _ ≤ _ := sum_le_sum fun p h =>
      one_div_le_one_div_of_le (by exact_mod_cast (hr p h).1.pos) (hr p h).2

/-- Pointwise statement supplied on every sufficiently large dyadic
endpoint, uniformly in the width. -/
def CountAt (X : ℝ) : Prop :=
  ∀ (ξ : ℝ) (P : Finset ℕ), 100 / (Real.log X)^2 ≤ ξ → ξ ≤ 1 →
    (∀ p : ℕ, Nat.Prime p → X < p → (p:ℝ) < X * (2:ℝ)^ξ → p ∈ P) →
    X * ξ ≤ 32 * (P.card:ℝ) * Real.log X

theorem strip_lower (hx : 1 < (x:ℝ)) (hc : CountAt x)
    (hξ : ξ ≤ 1) (hl : 100 / (Real.log (x:ℝ))^2 ≤ ξ) :
    ξ / (64*Real.log (x:ℝ)) ≤ mass (strip x ξ) := by
  refine mass_lower hx ?_ (hc ξ _ hl hξ fun p hp h₁ h₂ =>
    (mem_strip hξ).mpr ⟨hp,h₁.le,h₂⟩)
  exact fun p hm => ⟨strip_prime _ _ _ hm,by exact_mod_cast (strip_dyadic _ _ _ hm).2.le⟩

theorem nonempty_of_mass_pos (hm : 0 < mass P) : P.Nonempty := by
  by_contra he
  simp [mass,not_nonempty_iff_eq_empty.mp he] at hm

end Chowla.Ladder
end
end

-- Chowla.Ladder.Slices
/-! # Disjoint short prime bands inside one dyadic interval

The lower endpoints are even. Reserving gaps between consecutive
bands gives an integer construction with uniform cardinalities and a
fixed positive fraction of the reciprocal mass.
-/

noncomputable section
noncomputable section
open Finset

namespace Chowla.Ladder
open Levels Levels.Harmonic Levels.Band

def slices (ξ : ℝ) := ⌈1/ξ⌉₊
def pitch (k : ℕ) (ξ : ℝ) := 2 * ⌈ξ * (2:ℝ)^k / 16⌉₊
def edge (k : ℕ) (ξ : ℝ) (j : ℕ) := 2^k + j * pitch k ξ
def group (ξ : ℝ) (k : ℕ) := (range (slices ξ)).image (edge k ξ)
def narrow (ξ : ℝ) (x : ℕ) := strip x (ξ/32)

variable {ξ : ℝ} {j k x y : ℕ}

theorem pow_upper (hξ : 0 ≤ ξ) (hu : ξ ≤ 1/2) : (2:ℝ)^ξ ≤ 1+2*ξ := by
  have hlog : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hb := Real.one_sub_inv_le_log_of_pos (show 0 < 1+2*ξ by positivity)
  have h₁ : ξ ≤ 1-(1+2*ξ)⁻¹ := by
    rw [le_sub_comm,inv_eq_one_div,div_le_iff₀ (by positivity)]
    nlinarith
  rw [Real.rpow_def_of_pos (by norm_num)]
  apply (Real.log_le_log_iff (Real.exp_pos _) (by positivity)).mp
  rw [Real.log_exp]
  exact (mul_le_of_le_one_left hξ hlog).trans (h₁.trans hb)

theorem slices_pos (hξ : 0 < ξ) : 0 < slices ξ := Nat.ceil_pos.mpr (by positivity)

theorem slices_le (hξ : 0 < ξ) (hu : ξ ≤ 1) : (slices ξ:ℝ) ≤ 2/ξ := by
  unfold slices
  refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ 1/ξ)).le.trans ?_
  field_simp
  linarith

theorem slices_ge (hξ : 0 < ξ) : 1 ≤ (slices ξ:ℝ)*ξ :=
  (div_le_iff₀ hξ).mp (Nat.le_ceil _)

theorem pitch_ge (k : ℕ) (ξ : ℝ) : ξ * (2:ℝ)^k / 8 ≤ pitch k ξ := by
  unfold pitch
  push_cast
  linarith [Nat.le_ceil (ξ*(2:ℝ)^k/16)]

structure Grid (k : ℕ) (ξ : ℝ) : Prop where
  pos : 0 < ξ
  le : ξ ≤ 1
  large : 16 ≤ ξ * (2:ℝ)^k

namespace Grid

variable (g : Grid k ξ)
include g

theorem pitch_pos : 0 < pitch k ξ := by
  have hp : 0 < (pitch k ξ:ℝ) := by linarith [pitch_ge k ξ,g.large]
  exact_mod_cast hp

theorem pitch_le : (pitch k ξ:ℝ) ≤ ξ * (2:ℝ)^k / 4 := by
  have hx := g.pos
  unfold pitch
  push_cast
  linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ ξ*(2:ℝ)^k/16),g.large]

theorem total : slices ξ * pitch k ξ ≤ 2^k := by
  have hx := g.pos
  have hh : (slices ξ:ℝ)*(pitch k ξ:ℝ) ≤ (2:ℝ)^k := by
    calc
      _ ≤ 2/ξ * (ξ*(2:ℝ)^k/4) :=
        mul_le_mul (slices_le g.pos g.le) g.pitch_le (by positivity) (by positivity)
      _ ≤ _ := by field_simp; linarith [show 0 < (2:ℝ)^k by positivity]
  exact_mod_cast hh

theorem edge_inside (hj : j < slices ξ) :
    2^k ≤ edge k ξ j ∧ edge k ξ j + pitch k ξ ≤ 2^(k+1) := by
  have hb := (Nat.mul_le_mul_right _ (show j+1 ≤ slices ξ from hj)).trans g.total
  rw [Nat.add_mul,one_mul] at hb
  unfold edge
  rw [pow_succ]
  omega

theorem inside (hx : x ∈ group ξ k) : 2^k ≤ x ∧ x < 2^(k+1) := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  have hb := g.edge_inside (mem_range.mp hj)
  exact ⟨hb.1,lt_of_lt_of_le (Nat.lt_add_of_pos_right g.pitch_pos) hb.2⟩

omit g in
theorem even (hk : 0 < k) (hx : x ∈ group ξ k) : Even x := by
  obtain ⟨j,_,rfl⟩ := mem_image.mp hx
  exact (Even.pow_of_ne_zero (by decide : Even (2:ℕ)) hk.ne').add
    ((even_two_mul _).mul_left j)

theorem ends (hx : x ∈ group ξ k) :
    (x:ℝ)*(2:ℝ)^(ξ/32) ≤ x+(pitch k ξ:ℝ) := by
  have hx' : (x:ℝ) ≤ 2*(2:ℝ)^k := by
    have hu := (g.inside hx).2.le
    rw [pow_succ'] at hu
    exact_mod_cast hu
  calc
    _ ≤ x*(1+2*(ξ/32)) := mul_le_mul_of_nonneg_left
      (pow_upper (by linarith [g.pos]) (by linarith [g.le])) (by positivity)
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right hx' g.pos.le,pitch_ge k ξ]

theorem prime_inside (hx : x ∈ group ξ k) {p : ℕ} (hp : p ∈ narrow ξ x) :
    2^k ≤ p ∧ p < 2^(k+1) := by
  obtain ⟨_,hl,hu⟩ := (mem_strip (by linarith [g.le] : ξ/32 ≤ 1)).mp hp
  have hh : p < x+pitch k ξ := by exact_mod_cast hu.trans_le (g.ends hx)
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  have he := g.edge_inside (mem_range.mp hj)
  exact ⟨he.1.trans (by exact_mod_cast hl),hh.trans_le he.2⟩

theorem disjoint (hx : x ∈ group ξ k) (hy : y ∈ group ξ k) (hne : x ≠ y) :
    Disjoint (narrow ξ x) (narrow ξ y) := by
  refine disjoint_left.mpr fun p hp hq => ?_
  have h₁ := (mem_strip (by linarith [g.le] : ξ/32 ≤ 1)).mp hp
  have h₂ := (mem_strip (by linarith [g.le] : ξ/32 ≤ 1)).mp hq
  have h₃ : p < x+pitch k ξ := by exact_mod_cast h₁.2.2.trans_le (g.ends hx)
  have h₄ : p < y+pitch k ξ := by exact_mod_cast h₂.2.2.trans_le (g.ends hy)
  have h₅ := (strip_dyadic _ _ _ hp).1
  have h₆ := (strip_dyadic _ _ _ hq).1
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hy
  have hneq : i ≠ j := fun he => hne (by rw [he])
  unfold edge at *
  rcases lt_or_gt_of_ne hneq with h|h
  · have hb := Nat.mul_le_mul_right (pitch k ξ) (show i+1 ≤ j from h)
    rw [Nat.add_mul,one_mul] at hb
    omega
  · have hb := Nat.mul_le_mul_right (pitch k ξ) (show j+1 ≤ i from h)
    rw [Nat.add_mul,one_mul] at hb
    omega

theorem card : (group ξ k).card = slices ξ := by
  have h : Function.Injective (edge k ξ) := by
    intro i j he
    exact Nat.mul_right_cancel g.pitch_pos (Nat.add_left_cancel he)
  rw [group,card_image_of_injective _ h,card_range]

end Grid
end Chowla.Ladder
end
end

-- Chowla.Terminal.Rate
/-! # Losses at the last length -/

noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
open scoped Classical ComplexConjugate BigOperators
namespace Chowla.Terminal
open Ladder

open Real

def rate (x : ℝ) (k : ℕ) := exp ((log (R x))^k)

variable {x : ℝ} {k m : ℕ}

@[simp] theorem rate_pos (x : ℝ) (k : ℕ) : 0 < rate x k := exp_pos _

theorem rate_one (hx : 0 < R x) : rate x 1 = R x := by
  rw [rate,pow_one,exp_log hx]

theorem rate_ge_one (hx : 1 ≤ R x) (k : ℕ) : 1 ≤ rate x k :=
  Real.one_le_exp_iff.mpr (pow_nonneg (Real.log_nonneg hx) _)

theorem rate_mono (hx : 1 ≤ log (R x)) (hm : k ≤ m) :
    rate x k ≤ rate x m :=
  exp_le_exp.mpr (pow_le_pow_right₀ hx hm)

theorem tendsto_log_R : Tendsto (fun x : ℝ => log (R x)) atTop atTop :=
  Real.tendsto_log_atTop.comp Ladder.R_tendsto

theorem rate_pow {A : ℝ} (ha : A ≤ log (R x)) (hx : 0 ≤ log (R x)) (k : ℕ) :
    rate x k ^ A ≤ rate x (k+1) := by
  rw [rate, rate, ← exp_mul, exp_le_exp, pow_succ]
  exact mul_le_mul_of_nonneg_left ha (pow_nonneg hx _)

theorem rate_nat_pow {A : ℕ} (ha : (A:ℝ) ≤ log (R x))
    (hx : 0 ≤ log (R x)) (k : ℕ) :
    rate x k ^ A ≤ rate x (k+1) := by
  rw [← Real.rpow_natCast]
  exact rate_pow ha hx k

theorem rate_max_mul (hx : 2 ≤ log (R x)) (a b : ℕ) :
    rate x a * rate x b ≤ rate x (max a b + 1) := by
  have hx' : 1 ≤ log (R x) := by linarith
  have h₁ := rate_mono hx' (le_max_left a b)
  have h₂ := rate_mono hx' (le_max_right a b)
  refine (mul_le_mul h₁ h₂ (rate_pos ..).le (rate_pos ..).le).trans ?_
  rw [← sq]
  exact rate_nat_pow (by simpa using hx) (by linarith) _

theorem rate_lt_exp (k : ℕ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ x : ℝ in atTop, rate x k < exp (a * R x) := by
  have ho := (isLittleO_log_rpow_rpow_atTop (k:ℝ) (by norm_num : (0:ℝ) < 1)).def
    (show 0 < a/2 by positivity)
  filter_upwards [R_tendsto.eventually ho,R_tendsto.eventually_ge_atTop 1]
    with x hx hr
  have hp : 0 < R x := by linarith
  have hl := Real.log_nonneg hr
  change ‖log (R x) ^ (k:ℝ)‖ ≤ a/2 * ‖R x ^ (1:ℝ)‖ at hx

  rw [Real.rpow_natCast,Real.rpow_one,norm_of_nonneg (by positivity),
    norm_of_nonneg hp.le] at hx
  exact exp_lt_exp.mpr (by linarith [mul_pos ha hp])

theorem rate_atTop (k : ℕ) (hk : 0 < k) :
    Tendsto (fun x => rate x k) atTop atTop :=
  Real.tendsto_exp_atTop.comp ((tendsto_pow_atTop hk.ne').comp tendsto_log_R)

theorem rate_comp (k m : ℕ) :
    ∀ᶠ x : ℝ in atTop, (log (rate x k) + m)^m ≤ log (rate x ((k+1)*m)) := by
  filter_upwards [tendsto_log_R.eventually_ge_atTop ((m:ℝ)+1)] with x hx
  simp only [rate,Real.log_exp,pow_mul,pow_succ]
  have hl : 1 ≤ log (R x) := by linarith [Nat.cast_nonneg (α:=ℝ) m]
  have hl' : 0 ≤ log (R x) := by linarith
  exact pow_le_pow_left₀ (by positivity)
    (by nlinarith [one_le_pow₀ (n:=k) hl]) _

end Chowla.Terminal
end
end

-- Chowla.Gram.Mean
/-! # Averaging over the two independent periods after clipping -/

noncomputable section
noncomputable section
open Finset Function
open scoped ComplexConjugate

namespace Chowla.Gram
open Erase (periodMean modulus modulus_pos)
open Levels Levels.Band Levels.Harmonic

variable {H q : ℕ} {P Q : Finset ℕ} {T ρ α t B C : ℝ}
  {W : Waves} {D : Finset Word} {b : ℕ → ℝ}

lemma pm_defect (hρ : 0 ≤ ρ) (ht : 0 ≤ T)
    (hl : periodMean q (fun y => |b y|) ≤ B)
    (hu : periodMean q (fun y => (b y)^2) ≤ C) :
    periodMean q (fun y => defect ρ T (b y)) ≤ ρ*B + C/T := by
  unfold defect
  rw [pm_add,pm_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left hl hρ) ?_
  conv_lhs => simp only [div_eq_mul_inv]
  rw [pm_mul',← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right hu ht

lemma pm_error (hp : ∀ p ∈ P, Nat.Prime p) (hs : P.Nonempty)
    (hq : 0 < q) (hc : (modulus P).Coprime q) (hb : Periodic b q)
    (hρ : 0 ≤ ρ) (ht : 0 ≤ T)
    (hl : periodMean q (fun y => |b y|) ≤ B)
    (hu : periodMean q (fun y => (b y)^2) ≤ C) (H : ℕ) :
    periodMean (modulus P*q) (error P H ρ T b) ≤ H * (2 * (ρ*B + C/T)) := by
  let f := fun z => |gap P z|
  let g := fun z => defect ρ T (b z)
  have hf : Periodic f (modulus P) := fun z => congrArg abs (gap_periodic P z)
  have hg : Periodic g q := fun z => congrArg (defect ρ T) (hb z)
  have hp' : Periodic (fun z => f z * g z) (modulus P*q) := by
    have hh : Periodic f (modulus P*q) := by
      simpa only [nsmul_eq_mul,Nat.cast_id,Nat.mul_comm] using hf.nsmul q
    have hh' : Periodic g (modulus P*q) := by
      simpa only [nsmul_eq_mul,Nat.cast_id] using hg.nsmul (modulus P)
    exact fun z => congrArg₂ (· * ·) (hh z) (hh' z)
  change periodMean _ (fun z => ∑ v ∈ range H, f (z+v) * g (z+v)) ≤ _
  rw [pm_sum _ _ (fun v z => f (z+v) * g (z+v))]
  have he (v : ℕ) : periodMean (modulus P*q) (fun z => f (z+v) * g (z+v)) =
      periodMean (modulus P) f * periodMean q g :=
    (pm_shift hp' v).trans (pm_independent (modulus_pos hp) hq hc hf hg)
  simp_rw [he]
  rw [sum_const,card_range,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (pm_gap_abs hp hs) (pm_defect hρ ht hl hu)
      (pm_nonneg fun _ => defect_nonneg hρ ht _) (by norm_num)) (Nat.cast_nonneg _)

/-- Error in units of the block length. The last two parameters bound
the first absolute moment and the second moment of the other factor. -/
def blockPrice (d : ℕ) (α ρ T t B C : ℝ) :=
  rowPrice d α T t + 2 * (ρ*B+C/T)

lemma pm_main [Nonempty D] (hn : Net W H D ρ) (hh : 0 < H)
    (hp : ∀ p ∈ P, Nat.Prime p) (hs : P.Nonempty)
    (hq : 0 < q) (hc : (modulus P).Coprime q) (hb : Periodic b q)
    (hα : 0 ≤ α) (hsize : RowSize P H α) (hT : 0 ≤ T)
    (ht : 0 < t) (ht' : t*(α*T) ≤ 1) :
    periodMean (modulus P*q) (fun z => main P H D T b z z) ≤
      H * rowPrice D.card α T t := by
  rw [pm_split (modulus_pos hp) hq hc (main P H D T b)
    (main_periodic_left P H D T b) (main_periodic_right P H D T hb)]
  apply le_trans _ (pm_const hq ((H:ℝ) * rowPrice D.card α T t)).le
  refine pm_mono fun y => ?_
  have ha (d : D) (v : ℕ) (hv : v ∈ range H) :
      ‖(trim T (b (y+v)) : ℂ) * conj (d.val v)‖ ≤ T := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_conj]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hn.bound d.val d.property v hv)).trans
      (abs_trim hT _)
  simpa only [Fintype.card_coe,main] using gap_max hh hp hs hα hsize hT ht ht'
    (fun (d : D) v => (trim T (b (y+v)) : ℂ) * conj (d.val v)) ha

lemma pm_envelope [Nonempty D] (hn : Net W H D ρ) (hh : 0 < H)
    (hp : ∀ p ∈ P, Nat.Prime p) (hs : P.Nonempty)
    (hq : 0 < q) (hc : (modulus P).Coprime q) (hb : Periodic b q)
    (hα : 0 ≤ α) (hsize : RowSize P H α) (hT : 0 ≤ T)
    (ht : 0 < t) (ht' : t*(α*T) ≤ 1)
    (hl : periodMean q (fun y => |b y|) ≤ B)
    (hu : periodMean q (fun y => (b y)^2) ≤ C) :
    periodMean (modulus P*q) (envelope P H D ρ T b) ≤
      H * blockPrice D.card α ρ T t B C := by
  unfold envelope
  rw [pm_add,blockPrice,mul_add]
  exact add_le_add (pm_main hn hh hp hs hq hc hb hα hsize hT ht ht')
    (pm_error hp hs hq hc hb hn.nonneg hT hl hu H)

/-- Supply a nonnegative periodic sliding envelope on all starts.
This form also allows weighted averages over auxiliary residues. -/
def HasEnvelope (W : Waves) (H : ℕ) (f : Word) (q : ℕ) (u : ℝ) : Prop :=
  ∃ M : ℕ → ℝ, (∀ z, 0 ≤ M z) ∧ Periodic M q ∧ (∀ z, Sliding.Envelope W f z H (M z)) ∧
    periodMean q M ≤ H*u

theorem independent_envelope (hn : Net W H D ρ) (hh : 0 < H)
    (hp : ∀ p ∈ P, Nat.Prime p) (hs : P.Nonempty)
    (hq : 0 < q) (hc : (modulus P).Coprime q) (hb : Periodic b q)
    (hα : 0 ≤ α) (hsize : RowSize P H α) (hT : 0 < T)
    (ht : 0 < t) (ht' : t*(α*T) ≤ 1)
    (hl : periodMean q (fun y => |b y|) ≤ B)
    (hu : periodMean q (fun y => (b y)^2) ≤ C) :
    HasEnvelope W H (fun n => ((gap P n * b n : ℝ):ℂ)) (modulus P*q)
      (blockPrice D.card α ρ T t B C) := by
  let _ : Nonempty D := hn.nonempty.to_subtype
  exact ⟨envelope P H D ρ T b, envelope_nonneg P H D hn.nonneg hT.le b,
    envelope_periodic P H D ρ T hb, envelope_bound hn hT P b,
    pm_envelope hn hh hp hs hq hc hb hα hsize hT.le ht ht' hl hu⟩

/-- A pair of disjoint prime bands, as used on the two lower levels. -/
theorem two_envelope (hn : Net W H D ρ) (hh : 0 < H)
    (hp : ∀ p ∈ P, Nat.Prime p) (hs : P.Nonempty)
    (hq : ∀ p ∈ Q, Nat.Prime p) (hs' : Q.Nonempty) (hd : Disjoint P Q)
    (hα : 0 ≤ α) (hsize : RowSize P H α) (hT : 0 < T)
    (ht : 0 < t) (ht' : t*(α*T) ≤ 1) :
    HasEnvelope W H (fun n => ((gap P n * gap Q n : ℝ):ℂ)) (modulus P*modulus Q)
      (blockPrice D.card α ρ T t 2 (1 / mass Q)) :=
  independent_envelope hn hh hp hs (modulus_pos hq) (coprime_moduli hp hq hd)
    (gap_periodic Q) hα hsize hT ht ht' (pm_gap_abs hq hs') (pm_gap_sq hq hs')

end Chowla.Gram
end
end

-- Chowla.Gram.Sliding
/-! # Transfer from a complete period to a harmonic window

Count all sliding starts, avoiding a coprimality condition between the
block length and the period. The two subwindows have centers X/2 and
2X and radius three.
-/

noncomputable section
noncomputable section
open Finset Function
open scoped ComplexConjugate

namespace Chowla.Gram
open Erase (periodMean modulus modulus_pos)
open Levels Levels.Band Levels.Harmonic

variable {H q : ℕ} {W : Waves} {f a : Word} {X u : ℝ}

lemma HasEnvelope.mono {v : ℝ} (he : HasEnvelope W H f q u) (h : u ≤ v) :
    HasEnvelope W H f q v := by
  obtain ⟨M,hm,hp,hb,hv⟩ := he
  exact ⟨M,hm,hp,hb,hv.trans (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))⟩

lemma HasEnvelope.nonneg (he : HasEnvelope W H f q u) (hh : 0 < H) : 0 ≤ u := by
  obtain ⟨M,hm,_,_,hv⟩ := he
  exact nonneg_of_mul_nonneg_right ((pm_nonneg hm).trans hv) (by positivity : 0 < (H:ℝ))

lemma HasEnvelope.use_sliding (he : HasEnvelope W H f q u) (hh : 0 < H) (hq : 0 < q)
    (hX : (q:ℝ) ≤ X/16) : Sliding.Estimate W f X H (4*u) := by
  have hu := he.nonneg hh
  obtain ⟨M,hm,hp,hb,hv⟩ := he
  refine ⟨M,hm,fun z _ => hb z,?_⟩
  intro x hx _
  have hq' : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have hx' : 0 ≤ x := by linarith
  have hsub : points x (2*x) ⊆ range ⌈2*x⌉₊ :=
    fun n hn => mem_range.mpr ((mem_Ico.mp hn).2)
  calc
    _ ≤ ∑ z ∈ range ⌈2*x⌉₊, M z :=
      sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ => hm z)
    _ ≤ (↑⌈2*x⌉₊ + (q:ℝ)) * periodMean q M := range_bound hq hp hm _
    _ ≤ 4*x * ((H:ℝ) * u) := by
      have ht := Nat.ceil_lt_add_one (show 0 ≤ 2*x by positivity)
      exact mul_le_mul (by linarith) hv (pm_nonneg hm) (by positivity)
    _ = _ := by ring

private lemma split_at_center (hx : 0 < X) (ha : InWindow X 4 a) (hz : a 0 = 0) :
    ∃ l r : ℕ, a = cut 0 l a + cut l r a ∧
      InWindow (X/2) 3 (cut 0 l a) ∧ InWindow (2*X) 3 (cut l r a) := by
  let l := ⌊X⌋₊
  let r := ⌈X*16⌉₊
  have hxl : (l:ℝ) ≤ X := Nat.floor_le hx.le
  have hxr : X*16 ≤ (r:ℝ) := Nat.le_ceil _
  have hle : l ≤ r := by exact_mod_cast (show (l:ℝ) ≤ r by linarith)
  have hw (n : ℕ) (hn : a n ≠ 0) : X ≤ (n:ℝ)*16 ∧ (n:ℝ) ≤ X*16 := by
    have h := ha n hn
    norm_num at h
    exact h
  refine ⟨l,r,?_,?_,?_⟩
  · rw [← cut_split (Nat.zero_le _) hle]
    funext n
    by_cases hn : a n = 0
    · simp [cut,hn]
    have hp : 0 < n := Nat.pos_of_ne_zero (fun h => hn (h.symm ▸ hz))
    have hu : n ≤ r := by exact_mod_cast (hw n hn).2.trans hxr
    rw [cut,ite_eq_left ⟨hp,hu⟩]
  · intro n hn
    have h : (0 < n ∧ n ≤ l) ∧ a n ≠ 0 := by
      by_cases h : 0 < n ∧ n ≤ l
      · exact ⟨h,by simpa only [cut,ite_eq_left h] using hn⟩
      · simp [cut,h] at hn
    have hn' : (n:ℝ) ≤ l := by exact_mod_cast h.1.2
    norm_num
    constructor <;> linarith [(hw n h.2).1]
  · intro n hn
    have h : (l < n ∧ n ≤ r) ∧ a n ≠ 0 := by
      by_cases h : l < n ∧ n ≤ r
      · exact ⟨h,by simpa only [cut,ite_eq_left h] using hn⟩
      · simp [cut,h] at hn
    have hn' : X < (n:ℝ) := Nat.lt_of_floor_lt h.1.1
    norm_num
    constructor <;> linarith [(hw n h.2).2]

/-- Explicit loss for harmonic mass over the two subwindows. -/
theorem HasEnvelope.aligned (he : HasEnvelope W (3*H) f q u) (hh : 0 < H) (hq : 0 < q)
    (hqX : (q:ℝ) ≤ X/32) (hX : 64*(H:ℝ) ≤ X)
    (ha : InWindow X 4 a) (hc : W.Aligned H 1 a) :
    ‖ip f a‖ ≤ 3072*u := by
  have hu := he.nonneg (by positivity)
  have hx : 0 < X := lt_of_lt_of_le (by positivity) hX
  obtain ⟨l,r,heq,h₁,h₂⟩ := split_at_center hx ha hc.at_zero
  have hu₁ := (he.use_sliding (by positivity) hq (X := X/2) (by linarith)).aligned
    hh (by linarith) (by positivity) (hc.cut_mem 0 l) le_rfl h₁
  have hu₂ := (he.use_sliding (by positivity) hq (X := 2*X) (by linarith)).aligned
    hh (by linarith) (by positivity) (hc.cut_mem l r) le_rfl h₂
  have heq' : ip f a = ip f (cut 0 l a) + ip f (cut l r a) := by
    rw [ip, ip, ip, ← (ip_summable f h₁.finite).tsum_add (ip_summable f h₂.finite)]
    refine tsum_congr fun n => ?_
    conv_lhs => rw [heq,Pi.add_apply,map_add,mul_add,add_div]
  rw [heq']
  exact (norm_add_le _ _).trans (by linarith only [hu₁,hu₂])

end Chowla.Gram
end
end
