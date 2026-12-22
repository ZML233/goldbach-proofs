import Mathlib
import Conjectures.Erdos.P436.C53Direct
import Conjectures.Erdos.P436.C57Ladder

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

-- Chowla.Gram.WeightedPair
noncomputable section
noncomputable section
open Finset Function
open scoped ComplexConjugate

namespace Chowla.Gram
open Erase (periodMean modulus modulus_pos)
open Levels Levels.Band Levels.Harmonic
open Law (primes markMean markMean_nonneg)

variable {H h q : ℕ} {P Q : Finset ℕ} {X R ρ : ℝ} {W : Waves}
  {a b : Word}

lemma periodic_harmonic {g : ℕ → ℝ} (hq : 0 < q) (hx : (q:ℝ) ≤ X)
    (hg : Periodic g q) (hn : ∀ z, 0 ≤ g z) :
    (∑ n ∈ window X, harmonicWeight n * g n) ≤ 512 * periodMean q g := by
  have hh : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have hX : 0 < X := by linarith
  have hsub : window X ⊆ range (⌈X*16⌉₊+1) := by
    intro n h
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_Iic.mp (mem_filter.mp h).1))
  have hbound (n : ℕ) (h : n ∈ window X) : harmonicWeight n ≤ 16 / X := by
    have hn' := (window_bound hX).positive n h
    rw [harmonicWeight, ← one_div, div_le_div_iff₀ (by positivity) hX]
    linarith only [(mem_window.mp h).1]
  have hlen : (↑(⌈X*16⌉₊+1):ℝ)+q ≤ 32*X := by
    rw [Nat.cast_add,Nat.cast_one]
    linarith [Nat.ceil_lt_add_one (show 0 ≤ X*16 by positivity)]
  calc
    _ ≤ ∑ n ∈ window X, 16 / X * g n :=
      sum_le_sum fun n h => mul_le_mul_of_nonneg_right (hbound n h) (hn n)
    _ ≤ ∑ n ∈ range (⌈X*16⌉₊+1), 16 / X * g n :=
      sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => mul_nonneg (by positivity) (hn n))
    _ ≤ 16 / X * (32*X * periodMean q g) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        ((range_bound hq hg hn _).trans (mul_le_mul_of_nonneg_right hlen (pm_nonneg hn)))
        (by positivity)
    _ = _ := by field_simp; ring

def weightedMeasure (H n : ℕ) : ℝ := harmonicWeight n * markMean H 0 n

lemma weighted_nonneg (H n : ℕ) : 0 ≤ weightedMeasure H n :=
  mul_nonneg (harmonic_nonneg _) (markMean_nonneg H 0 n)

def signs {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀] : Word := signalAt

lemma signs_energy {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀] (hX : 0 < X) (hH : (primes H).Nonempty) :
    ∑ n ∈ window X, weightedMeasure H n * ‖signs n‖^2 ≤ 100 := by
  apply le_trans _ (le_trans (old_harmonic (window_bound hX) hH) (by norm_num))
  refine sum_le_sum fun n _ => ?_
  have hu : ‖signs n‖ ≤ 1 := by
    exact signalAt_bound n
  apply (mul_le_of_le_one_right (weighted_nonneg H n)
    (pow_le_one₀ (norm_nonneg _) hu)).trans
  rw [weightedMeasure,harmonicWeight,← div_eq_inv_mul]

lemma weighted_pair {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀] (H : ℕ) (X : ℝ) (a : Word) :
    pair (window X) (weightedMeasure H) signs a =
      pair (window X) harmonicWeight (Wave.weighted H) a := by
  refine sum_congr rfl fun n _ => ?_
  simp only [signs, Wave.weighted, weightedMeasure,Complex.ofReal_mul]
  ring

lemma weighted_pair_two (H : ℕ) (P Q : Finset ℕ) (ha : InWindow X 4 a) :
    pair (window X) (weightedMeasure H) (timesGap P a) (timesGap Q b) =
      ip (fun n => ((gap P n * oldGap H Q n : ℝ):ℂ)) (product a b) := by
  rw [ip, tsum_eq_sum (s := window X) (fun n hn => by simp [product,on_window ha n hn])]
  refine sum_congr rfl fun n _ => ?_
  simp only [timesGap,weightedMeasure,harmonicWeight,Complex.ofReal_inv,Complex.ofReal_natCast,
    Complex.ofReal_mul,map_mul,Complex.conj_ofReal,starRingEnd_self_apply,product,oldGap]
  ring

lemma weighted_diagonal {w : ℝ} (hh : 0 < h) (hH : (primes H).Nonempty)
    (hp : ∀ p ∈ P, Nat.Prime p) (hs : P.Nonempty) (hd : Disjoint P (primes H))
    (hl : ((modulus P * oldPeriod H:ℕ):ℝ) ≤ X) (hw : w ≤ mass P)
    (ha : W.Aligned h 1 a) :
    w * ‖pair (window X) (weightedMeasure H) (timesGap P a) (timesGap P a)‖ ≤ 768 := by
  have hm := mass_pos hp hs
  let g (z : ℕ) := gap P z ^ 2 * markMean H 0 z
  have hper : Periodic g (modulus P * oldPeriod H) := by
    have h₁ : Periodic (gap P) (modulus P * oldPeriod H) := by
      simpa only [nsmul_eq_mul,Nat.cast_id,Nat.mul_comm] using (gap_periodic P).nsmul (oldPeriod H)
    have h₂ : Periodic (markMean H 0) (modulus P * oldPeriod H) := by
      simpa only [nsmul_eq_mul,Nat.cast_id] using (old_periodic H).nsmul (modulus P)
    intro z
    simp only [g,h₁ z,h₂ z]
  have hsum := periodic_harmonic (Nat.mul_pos (modulus_pos hp) (old_pos H)) hl hper
    (fun z => mul_nonneg (sq_nonneg _) (markMean_nonneg H 0 z))
  apply le_trans (mul_le_mul_of_nonneg_right hw (norm_nonneg _))
  rw [norm_pair_self (fun n _ => weighted_nonneg H n)]
  have hh' (n : ℕ) : weightedMeasure H n * ‖timesGap P a n‖^2 ≤ harmonicWeight n * g n := by
    rw [timesGap,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    apply (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) (ha.bound hh n)))
      (weighted_nonneg H n)).trans
    unfold weightedMeasure g
    exact le_of_eq (by ring)
  calc
    _ ≤ mass P * (512 * periodMean (modulus P * oldPeriod H) g) :=
      mul_le_mul_of_nonneg_left ((sum_le_sum (fun n _ => hh' n)).trans hsum) hm.le
    _ ≤ mass P * (512 * (1 / mass P)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (oldGap_diagonal hp hs hH hd) (by norm_num)) hm.le
    _ = 512 := by field_simp
    _ ≤ 768 := by norm_num

def weightedPrice (R ρ : ℝ) : ℝ := 3072 * (8/R + 8*ρ)

lemma weighted_off (hn : LooseNet W (3*h) R ρ) (hh : 0 < h) (hr : 1 ≤ R)
    (hp : ∀ p ∈ P, Nat.Prime p) (hs : P.Nonempty)
    (hm : oldBound H / mass P ≤ R) (hl : ∀ p ∈ P, 2/(p:ℝ)+1/((3*h:ℕ):ℝ) ≤ 1/R^9)
    (hq : ∀ p ∈ Q, Nat.Prime p) (hs' : Q.Nonempty)
    (hm' : oldBound H / mass Q ≤ R) (hd : Disjoint P Q)
    (hH : (primes H).Nonempty) (hd₁ : Disjoint P (primes H)) (hd₂ : Disjoint Q (primes H))
    (hqX : ((modulus P * (modulus Q * oldPeriod H):ℕ):ℝ) ≤ X/32) (hX : 64*(h:ℝ) ≤ X)
    (h₁ : InWindow X 4 a) (ha : W.Aligned h 1 a) (hb : W.Aligned h 1 b) :
    ‖pair (window X) (weightedMeasure H) (timesGap P a) (timesGap Q b)‖ ≤
      weightedPrice R ρ := by
  rw [weighted_pair_two _ _ _ h₁]
  exact (weighted_envelope hn (by positivity) hr hp hs hm hl hq hs' hm' hd hH hd₁ hd₂).aligned
    hh (Nat.mul_pos (modulus_pos hp) (Nat.mul_pos (modulus_pos hq) (old_pos H))) hqX hX
    (product_window h₁ b) (product_aligned ha hb)

end Chowla.Gram
end
end

-- Chowla.Gram.Weighted
noncomputable section
noncomputable section
open Finset Function Filter

namespace Chowla.Gram
open Erase (modulus)
open Levels Levels.Band Levels.Harmonic
open Law (primes mem_primes)

variable {ι : Type*} {s : Finset ι} {w : ι → ℝ} {P Q : ι → Finset ℕ}
  {W : Waves} {X Y R ρ ε : ℝ} {h k H : ℕ}

structure Auxiliary (s : Finset ι) (P : ι → Finset ℕ) (H : ℕ) (R : ℝ) : Prop where
  reciprocal : ∀ i ∈ s, oldBound H / mass (P i) ≤ R
  lower : ∀ i ∈ s, ∀ p ∈ P i, 3*R^9 ≤ (p:ℝ)
  upper : ∀ i ∈ s, ∀ p ∈ P i, p < H

structure WeightedWindows (W : Waves) (H h k : ℕ) (R ρ : ℝ) : Prop where
  scale : 1 ≤ R
  length : 3*R^9 ≤ H
  first : H ≤ h
  second : H ≤ k
  net : LooseNet W (3*h) R ρ
  net' : LooseNet W (3*k) R ρ

lemma Auxiliary.separate (hp : Auxiliary s P H R) (i : ι) (hi : i ∈ s) :
    Disjoint (P i) (primes H) :=
  disjoint_left.mpr fun p h h' => (hp.upper i hi p h).not_ge (mem_primes.mp h').1.1

lemma Auxiliary.rows (hp : Auxiliary s P H R) (hr : 1 ≤ R)
    (hl : 3*R^9 ≤ H) (hh : H ≤ h) (i : ι) (hi : i ∈ s) :
    ∀ p ∈ P i, 2/(p:ℝ)+1/((3*h:ℕ):ℝ) ≤ 1/R^9 := by
  have hR : 0 < R := zero_lt_one.trans_le hr
  have hpos : 0 < 3*R^9 := by positivity
  have hu : 3*R^9 ≤ ((3*h:ℕ):ℝ) := hl.trans (by exact_mod_cast (show H ≤ 3*h by omega))
  intro p hm
  apply (add_le_add (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) hpos
    (hp.lower i hi p hm)) (one_div_le_one_div_of_le hpos hu)).trans
  exact le_of_eq (by field_simp; ring)

def Room (s : Finset ι) (P : ι → Finset ℕ) (H : ℕ) (X : ℝ) : Prop :=
  (∀ i ∈ s, ((modulus (P i) * oldPeriod H:ℕ):ℝ) ≤ X) ∧
  ∀ i ∈ s, ∀ j ∈ s,
    ((modulus (P i) * (modulus (P j) * oldPeriod H):ℕ):ℝ) ≤ X/32

lemma Room.mono (ha : Room s P H X) (h : X ≤ Y) : Room s P H Y :=
  ⟨fun i hi => (ha.1 i hi).trans h,
    fun i hi j hj => (ha.2 i hi j hj).trans (div_le_div_of_nonneg_right h (by norm_num))⟩

lemma eventually_room (s : Finset ι) (P : ι → Finset ℕ) (H : ℕ) :
    ∀ᶠ X : ℝ in atTop, Room s P H X := by
  unfold Room
  apply Eventually.and
  · exact (eventually_all_finset s).mpr fun i _ => eventually_ge_atTop _
  · refine (eventually_all_finset s).mpr fun i _ =>
      (eventually_all_finset s).mpr fun j _ => ?_
    filter_upwards [eventually_ge_atTop
      (((modulus (P i) * (modulus (P j) * oldPeriod H):ℕ):ℝ) * 32)] with X h
    exact (le_div_iff₀ (by norm_num : (0:ℝ) < 32)).mpr h

lemma weighted_control {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀] (hw : ∀ i ∈ s, 0 ≤ w i) (hp : Bands s P w)
    (hc : Auxiliary s P H R) (hr : 1 ≤ R) (hl : 3*R^9 ≤ H) (hh : H ≤ h)
    (hn : LooseNet W (3*h) R ρ) (hH : (primes H).Nonempty)
    (hx : 64*(h:ℝ) ≤ X) (hroom : Room s P H X) :
    Control s w ε (100 * (768 + weightedPrice R ρ * ∑ i ∈ s, w i))
      (fun i => Removes W (Wave.weighted H) (P i) X h ε) := by
  have hR : 0 < R := zero_lt_one.trans_le hr
  have hh' : 0 < h := by
    have hH' : 0 < H := by exact_mod_cast (lt_of_lt_of_le (by positivity : 0 < 3*R^9) hl)
    exact hH'.trans_le hh
  have hX : 0 < X := lt_of_lt_of_le (by positivity) hx
  have hρ : 0 ≤ ρ := by obtain ⟨_,hnet,_⟩ := hn; exact hnet.nonneg
  have hδ : 0 ≤ weightedPrice R ρ := by unfold weightedPrice; positivity
  refine control_of_pair (Valid := fun i => Valid W (P i) X h) hw hδ
    (by norm_num) (by norm_num) (fun n _ => weighted_nonneg H n) (signs_energy hX hH) ?_ ?_ ?_
  · rintro i hi _ ⟨a,_,ha,rfl⟩
    exact weighted_diagonal hh' hH (hp.prime i hi) (hp.nonempty i hi) (hc.separate i hi)
      (hroom.1 i hi) (hp.weight i hi) ha
  · rintro i hi j hj hne _ _ ⟨a,wa,ha,rfl⟩ ⟨b,_,hb,rfl⟩
    exact weighted_off hn hh' hr (hp.prime i hi) (hp.nonempty i hi) (hc.reciprocal i hi)
      (hc.rows hr hl hh i hi) (hp.prime j hj) (hp.nonempty j hj) (hc.reciprocal j hj)
      (hp.disjoint hi hj hne) hH (hc.separate i hi) (hc.separate j hj)
      (hroom.2 i hi j hj) hx wa ha hb
  · intro i _
    obtain ⟨a,ha,hb⟩ := witness W (P i) X ε h (Wave.weighted H)
    exact ⟨a,ha,by rw [weighted_pair]; exact hb⟩

theorem weightedFour (hw : ∀ i ∈ s, 0 ≤ w i) (he : 0 ≤ ε)
    (hp : Bands s P w) (hq : Bands s Q w)
    (hc : WeightedWindows W H h k R ρ) (hH : (primes H).Nonempty)
    (hl : Auxiliary s P H R) (hl' : Auxiliary s Q H R)
    (hb : 4 * (100 * (768 + weightedPrice R ρ * ∑ i ∈ s, w i)) < (∑ i ∈ s, w i) * ε^2) :
    ∀ᶠ X : ℝ in atTop, ∀ Y : ℝ, X ≤ Y → ∀ {φ₀ : ℕ → ℂ} [_σ : Chowla.SignalOn φ₀], ∃ i ∈ s,
      Removes W (Wave.weighted H) (P i) X h ε ∧
      Removes W (Wave.weighted H) (Q i) X h ε ∧
      Removes W (Wave.weighted H) (P i) Y k ε ∧
      Removes W (Wave.weighted H) (Q i) Y k ε := by
  filter_upwards [eventually_room s P H, eventually_room s Q H,
    eventually_ge_atTop (64*(h:ℝ)), eventually_ge_atTop (64*(k:ℝ))] with X hpX hqX hh hk
  intro Y hXY φ₀ σ₀
  exact select_four hw he
    (weighted_control hw hp hl hc.scale hc.length hc.first hc.net hH hh hpX)
    (weighted_control hw hq hl' hc.scale hc.length hc.first hc.net hH hh hqX)
    (weighted_control hw hp hl hc.scale hc.length hc.second hc.net' hH
      (hk.trans hXY) (hpX.mono hXY))
    (weighted_control hw hq hl' hc.scale hc.length hc.second hc.net' hH
      (hk.trans hXY) (hqX.mono hXY)) hb

lemma weighted_budget {S : ℝ} (hS : 0 < S) (h₁ : 10^6 < S*ε^2)
    (h₂ : 10^8/R ≤ ε^2) (h₃ : 10^8*ρ ≤ ε^2) :
    4 * (100 * (768 + weightedPrice R ρ * S)) < S * ε^2 := by
  unfold weightedPrice
  have ha := mul_le_mul_of_nonneg_left h₂ hS.le
  have hb := mul_le_mul_of_nonneg_left h₃ hS.le
  simp only [div_eq_mul_inv] at ha ⊢
  linarith only [ha,hb,h₁]

end Chowla.Gram
end
end

-- Chowla.Gram.Choice
noncomputable section
noncomputable section
open Filter Finset

namespace Chowla.Gram
open Levels Levels.Band Levels.Harmonic Ladder
open Law (primes)
open Raise (Relative AtomNet)

structure PolyNet (W : Waves) : Prop where
  relative : Relative W
  cover : ∀ η : ℝ, 0 < η → ∃ A : ℕ,
    ∀ᶠ h : ℕ in atTop, AtomNet W h η (Real.log h ^ A)

structure Choice {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀] (W : Waves) (B H : ℕ) (X δ : ℝ) (L : ℕ) (κ : ℝ)
    (C : ℕ) (P Q : Finset ℕ) : Prop where
  base : 2 ≤ C
  large : Real.log H ^ L ≤ (C:ℝ)
  small : (↑(2*(C*B)):ℝ) ≤ (H:ℝ)^(1/100:ℝ)
  prime : ∀ p ∈ P, Nat.Prime p
  prime' : ∀ q ∈ Q, Nat.Prime q
  nonempty : P.Nonempty
  nonempty' : Q.Nonempty
  separate : Disjoint P Q
  range : ∀ p ∈ P, C*B < p ∧ (p:ℝ) < (↑(C*B):ℝ) * (2:ℝ)^(width δ)
  range' : ∀ q ∈ Q, C < q ∧ (q:ℝ) < (C:ℝ) * (2:ℝ)^(width δ)
  coprime : ∀ p ∈ P, p.Coprime ((C*B)*H)
  coprime' : ∀ q ∈ Q, q.Coprime ((C*B)*H)
  dense : ((primes (C*B)).card:ℝ) ≤ κ * P.card
  cap : ∀ p ∈ P, weight P p * (primes (C*B)).card ≤ κ
  count : (↑(C*B):ℝ) ≤ 8 * Real.log (↑(C*B):ℝ) * (primes (C*B)).card
  remove : Removes W (Wave.weighted H) P X H (goal δ)
  cross₁ : Removes W (Wave.weighted H) Q X H (goal δ)
  cross₂ : Removes W (Wave.weighted H) P ((B:ℝ)*X) (B*H) (goal δ)
  remove' : Removes W (Wave.weighted H) Q ((B:ℝ)*X) (B*H) (goal δ)

variable {W : Waves} {h : ℕ} {η R A : ℝ}

lemma loose_of_atom (hw : Relative W) (hn : AtomNet W h η A) (hη : 0 ≤ η)
    (hR : Real.log 4 + 2*A ≤ R) : LooseNet W h R η := by
  obtain ⟨D,hd,hcard,hm,hclose⟩ := hn
  have hD : 0 < D.card := card_pos.mpr hd
  refine ⟨D, ⟨hd,hη,fun d hd v _ => W.bound (hm d hd) v,?_⟩,?_⟩
  · intro z a ha
    obtain ⟨d,hd,hc⟩ := hclose _ (hw.read_mem z ha)
    refine ⟨d,hd,fun v hv => ?_⟩
    rw [norm_sub_rev]
    exact hc v (mem_range.mp hv)
  · rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow,Nat.cast_ofNat]
    linarith

lemma small_of_atom (hw : Relative W) (hn : AtomNet W h η A) (hη : 0 ≤ η)
    (hR : Real.log 4 + 2*A ≤ R) (he : η ≤ 1/R) : SmallNet W h R := by
  obtain ⟨D,hd,hc⟩ := loose_of_atom hw hn hη hR
  exact ⟨D,η,hd,he,hc⟩

end Chowla.Gram
end
end

-- Chowla.Gram.PrimeSupply
/-! # Counts for the auxiliary prime bands

Omit primes dividing the actual upper block length. Their total log
mass costs at most the logarithm of that length.
-/

noncomputable section
noncomputable section
open Filter Finset
open Real (log)

namespace Chowla.Gram
open Ladder Levels Levels.Band
open Law (primes mem_primes)

variable {x M : ℕ} {ξ : ℝ}

/-- The upper count suffices without a narrow-interval error term. -/
lemma dyadic_upper (hx : 0 < x) : ((primes x).card:ℝ) * log x ≤ 4*x := by
  let S := Nat.primesLE (2*x)
  have hsub : primes x ⊆ S := by
    intro p h
    exact Nat.mem_primesLE.mpr ⟨(mem_primes.mp h).1.2.le, (mem_primes.mp h).2⟩
  have ht : log 4 ≤ 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow]
    norm_num
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  calc
    _ = ∑ _p ∈ primes x, log x := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ p ∈ primes x, log p := sum_le_sum fun p h =>
      Real.log_le_log (by positivity) (Nat.cast_le.mpr (mem_primes.mp h).1.1)
    _ ≤ ∑ p ∈ S, log p := sum_le_sum_of_subset_of_nonneg hsub fun p hp _ =>
      Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le)
    _ = Chebyshev.theta (↑(2*x):ℝ) := (Chebyshev.theta_eq_sum_primesLE_log _).symm
    _ ≤ log 4 * (↑(2*x):ℝ) := Chebyshev.theta_le_log4_mul_x (by positivity)
    _ ≤ 4*x := by
      push_cast
      linarith only [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) x)]

/-- A dyadic lower bound from the same theta input as the narrow count. -/
lemma dyadic_lower (hθ : Theta) :
    ∀ᶠ x : ℕ in atTop, (x:ℝ) ≤ 8*log x*(primes x).card := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hθ
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [hn.eventually_ge_atTop N, hn.eventually_ge_atTop 2,
    (Real.tendsto_log_atTop.comp hn).eventually_ge_atTop 4] with x hN' hx hl
  change 4 ≤ log (x:ℝ) at hl
  have hpos : 0 < (x:ℝ) := by linarith
  let y := 3*(x:ℝ)/2
  have hxy : (x:ℝ) ≤ y := by unfold y; linarith
  have hy : y < 2*x := by unfold y; linarith
  have hclose {z : ℝ} (hz : (x:ℝ) ≤ z) : |Chebyshev.theta z - z| ≤ z/16 := by
    have hh := hl.trans (Real.log_le_log hpos hz)
    exact (hN z (hN'.trans hz)).trans (div_le_div_of_nonneg_left
      (hpos.le.trans hz) (by norm_num) (by nlinarith))
  have hmass : (x:ℝ)/4 ≤ Chebyshev.theta y - Chebyshev.theta x := by
    have h₁ := (abs_le.mp (hclose le_rfl)).2
    have h₂ := (abs_le.mp (hclose hxy)).1
    unfold y at *
    linarith
  let S := Nat.primesLE x
  let T := Nat.primesLE ⌊y⌋₊
  have hsub : S ⊆ T := by
    intro p hp
    obtain ⟨h,hp⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨h.trans (Nat.le_floor hxy),hp⟩
  have hd : T \ S ⊆ primes x := by
    intro p h
    obtain ⟨ht,hs⟩ := mem_sdiff.mp h
    obtain ⟨hpy,hp⟩ := Nat.mem_primesLE.mp ht
    have hlt : x < p := lt_of_not_ge (fun hh => hs (Nat.mem_primesLE.mpr ⟨hh,hp⟩))
    have hu : (p:ℝ) < 2*x := ((Nat.le_floor_iff (hpos.le.trans hxy)).mp hpy).trans_lt hy
    exact mem_primes.mpr ⟨⟨hlt.le,by exact_mod_cast hu⟩,hp⟩
  have hu : Chebyshev.theta y - Chebyshev.theta x ≤
      (primes x).card * (2 * log x) := by
    rw [Chebyshev.theta_eq_sum_primesLE y,Chebyshev.theta_eq_sum_primesLE_log x,
      ← sum_sdiff_eq_sub hsub]
    refine (sum_le_sum_of_subset_of_nonneg hd (fun p hp _ =>
      Real.log_nonneg (by exact_mod_cast (old_prime x p hp).one_le))).trans ?_
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun p hp => ?_
    have h₁ := (old_prime x p hp).pos
    have h₂ : (p:ℝ) < 2*x := by exact_mod_cast (mem_primes.mp hp).1.2
    have h₃ := Real.log_le_log (by positivity : 0 < (p:ℝ))
      (show (p:ℝ) ≤ (x:ℝ)^2 by nlinarith)
    simpa using h₃
  linarith only [hu,hmass]

/-- Open narrow interval, before excluding prime divisors of M. -/
def strip (x : ℕ) (ξ : ℝ) : Finset ℕ :=
  (primes x).filter (fun p => x < p ∧ (p:ℝ) < x*(2:ℝ)^ξ)

/-- The selected band omits all divisors of the upper block length. -/
def band (x M : ℕ) (ξ : ℝ) : Finset ℕ := strip x ξ \ M.primeFactors

lemma strip_subset (x : ℕ) (ξ : ℝ) : strip x ξ ⊆ primes x :=
  filter_subset _ _

lemma band_subset (x M : ℕ) (ξ : ℝ) : band x M ξ ⊆ primes x :=
  sdiff_subset.trans (strip_subset x ξ)

lemma band_range (x M : ℕ) (ξ : ℝ) (p : ℕ) (hp : p ∈ band x M ξ) :
    x < p ∧ (p:ℝ) < x*(2:ℝ)^ξ :=
  by
    have h := (mem_sdiff.mp hp).1
    rw [strip, mem_filter] at h
    exact h.2

lemma band_prime (x M : ℕ) (ξ : ℝ) (p : ℕ) (hp : p ∈ band x M ξ) : p.Prime :=
  old_prime x p (band_subset x M ξ hp)

lemma band_coprime (hM : 0 < M) (x : ℕ) (ξ : ℝ) (p : ℕ) (hp : p ∈ band x M ξ) :
    p.Coprime M := by
  have hh := band_prime x M ξ p hp
  exact hh.coprime_iff_not_dvd.mpr (fun hd => (mem_sdiff.mp hp).2
    (Nat.mem_primeFactors.mpr ⟨hh,hd,hM.ne'⟩))

lemma eventually_strip (hθ : Theta) (hξ : 0 < ξ) (hξ' : ξ ≤ 1) :
    ∀ᶠ x : ℕ in atTop, (x:ℝ)*ξ ≤ 32 * (strip x ξ).card * log x := by
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hh := (Real.tendsto_log_atTop.comp hn).eventually_ge_atTop (100/ξ)
  filter_upwards [hn.eventually hθ.count,hh] with x hc hlog
  change 100/ξ ≤ log (x:ℝ) at hlog
  have hl : 1 ≤ log (x:ℝ) := le_trans ((le_div_iff₀ hξ).mpr (by linarith)) hlog
  apply hc ξ _ ((div_le_iff₀ (by positivity : 0 < log (x:ℝ)^2)).mpr ?_) hξ'
  · intro p hp h₁ h₂
    have hu : (p:ℝ) < 2*x := h₂.trans_le (by
      rw [mul_comm (2:ℝ) (x:ℝ)]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hξ')
    have hlt : x < p := by exact_mod_cast h₁
    exact mem_filter.mpr ⟨mem_primes.mpr ⟨⟨hlt.le,by exact_mod_cast hu⟩,hp⟩,hlt,h₂⟩
  · rw [mul_comm]
    exact (div_le_iff₀ hξ).mp (hlog.trans (le_self_pow₀ hl (by decide)))

lemma removed_log (hx : 0 < x) (hM : 0 < M) (ξ : ℝ) :
    ((strip x ξ ∩ M.primeFactors).card:ℝ) * log x ≤ log M := by
  let S := strip x ξ ∩ M.primeFactors
  have hsub : S ⊆ M.primeFactors := inter_subset_right
  have prodpos : 0 < ∏ p ∈ M.primeFactors, (p:ℝ) :=
    prod_pos fun p hp => Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos
  calc
    _ = ∑ _p ∈ S, log x := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ p ∈ S, log p := sum_le_sum fun p hp =>
      Real.log_le_log (by positivity) (Nat.cast_le.mpr
        (mem_primes.mp (strip_subset x ξ (mem_inter.mp hp).1)).1.1)
    _ ≤ ∑ p ∈ M.primeFactors, log p :=
      sum_le_sum_of_subset_of_nonneg hsub fun p hp _ =>
        Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)
    _ = log (∏ p ∈ M.primeFactors, (p:ℝ)) := by
      rw [Real.log_prod (fun p hp => Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)]
    _ ≤ log M := Real.log_le_log prodpos (by
      rw [← Nat.cast_prod]
      exact Nat.cast_le.mpr (Nat.le_of_dvd hM (Nat.prod_primeFactors_dvd M)))

lemma band_count (hx : 0 < x) (hM : 0 < M)
    (hc : (x:ℝ)*ξ ≤ 32*(strip x ξ).card*log x) (hcost : 64*log M ≤ x*ξ) :
    (x:ℝ)*ξ ≤ 64 * (band x M ξ).card * log x := by
  have hcard : ((band x M ξ).card:ℝ) + (strip x ξ ∩ M.primeFactors).card =
      (strip x ξ).card := by exact_mod_cast card_sdiff_add_card_inter (strip x ξ) M.primeFactors
  linarith only [congrArg (fun t => t*log x) hcard, hc, hcost, removed_log hx hM ξ]

end Chowla.Gram
end
end

-- Chowla.Gram.Density
/-! # From a short-interval prime count to densities and reciprocal masses -/

noncomputable section
noncomputable section
open Finset
open Real (log)

namespace Chowla.Gram
open Levels Levels.Band
open Law (primes mem_primes)

structure Dense (P : Finset ℕ) (x : ℕ) (ξ : ℝ) : Prop where
  base : 2 ≤ x
  pos : 0 < ξ
  subset : P ⊆ primes x
  count : (x:ℝ)*ξ ≤ 64*(P.card:ℝ)*log x

namespace Dense

variable {P : Finset ℕ} {x k H : ℕ} {ξ R : ℝ} (hp : Dense P x ξ)
include hp

lemma x_pos : 0 < x := lt_of_lt_of_le (by decide) hp.base

lemma log_pos : 0 < log (x:ℝ) :=
  Real.log_pos (by exact_mod_cast hp.base)

lemma prime (p : ℕ) (h : p ∈ P) : p.Prime := old_prime x p (hp.subset h)

lemma nonempty : P.Nonempty := by
  have hx := hp.x_pos
  have he := hp.pos
  have hc := hp.count
  by_contra h
  rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero,mul_zero,zero_mul] at hc
  exact (not_lt_of_ge hc) (by positivity)

lemma positive : 0 < mass P := mass_pos hp.prime hp.nonempty

lemma small : mass P ≤ 1 := by
  have hx := hp.x_pos
  have hc : P.card ≤ x := by
    apply le_trans (card_le_card (hp.subset.trans (filter_subset _ _)))
    rw [Nat.card_Ico]
    omega
  calc
    _ ≤ ∑ _p ∈ P, 1/(x:ℝ) := sum_le_sum fun p h =>
      one_div_le_one_div_of_le (by positivity) (Nat.cast_le.mpr (mem_primes.mp (hp.subset h)).1.1)
    _ = (P.card:ℝ) / x := by rw [sum_const,nsmul_eq_mul,mul_one_div]
    _ ≤ 1 := (div_le_one (by positivity)).mpr (Nat.cast_le.mpr hc)

lemma count_le_mass : (P.card:ℝ) ≤ 2*x*mass P := by
  rw [mass,mul_sum]
  calc
    _ = ∑ _p ∈ P, (1:ℝ) := by simp
    _ ≤ _ := by
      refine sum_le_sum fun p h => ?_
      have hh := (hp.prime p h).pos
      rw [mul_one_div,le_div_iff₀ (by positivity),one_mul]
      exact_mod_cast (mem_primes.mp (hp.subset h)).1.2.le

lemma mass_lower : ξ ≤ 128*mass P*log x := by
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hp.x_pos : 0 < (x:ℝ))
  linarith only [hp.count,mul_le_mul_of_nonneg_right hp.count_le_mass hp.log_pos.le]

lemma reciprocal (hx : x ≤ H) (hR : 128 * oldBound H * log H ≤ R * ξ) :
    oldBound H / mass P ≤ R := by
  have hu : ξ ≤ 128*mass P*log H := hp.mass_lower.trans
    (mul_le_mul_of_nonneg_left (Real.log_le_log (Nat.cast_pos.mpr hp.x_pos)
      (Nat.cast_le.mpr hx)) (by have := hp.positive; positivity))
  have h : 0 ≤ oldBound H := by unfold oldBound; positivity
  rw [div_le_iff₀ hp.positive]
  apply le_of_mul_le_mul_right _ hp.pos
  linarith only [mul_le_mul_of_nonneg_left hu h,
    mul_le_mul_of_nonneg_left hR hp.positive.le]

lemma lower_weight (hk : 0 < k) (hl : log x ≤ 2*(k:ℝ)) :
    ξ / (256*k) ≤ mass P := by
  rw [div_le_iff₀ (by positivity)]
  linarith only [hp.mass_lower,mul_le_mul_of_nonneg_left hl hp.positive.le]

lemma density : ((primes x).card:ℝ) ≤ (256/ξ)*P.card := by
  have h := hp.pos
  rw [div_mul_eq_mul_div,le_div_iff₀ h]
  apply le_of_mul_le_mul_right _ hp.log_pos
  linarith only [hp.count,mul_le_mul_of_nonneg_right (dyadic_upper hp.x_pos) h.le]

lemma density' : ((primes x).card:ℝ) ≤ (512/ξ)*P.card := by
  have h := hp.pos
  exact hp.density.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (by norm_num) h.le) (Nat.cast_nonneg _))

lemma cap (p : ℕ) (h : p ∈ P) : weight P p * (primes x).card ≤ 512/ξ := by
  have hh := (hp.prime p h).pos
  have hd := hp.positive
  have hv : (x:ℝ) ≤ p := Nat.cast_le.mpr (mem_primes.mp (hp.subset h)).1.1
  have hc : (P.card:ℝ) ≤ 2*((p:ℝ)*mass P) := by
    linarith only [hp.count_le_mass,mul_le_mul_of_nonneg_right hv hd.le]
  have he := hp.pos
  rw [weight, one_div, inv_mul_le_iff₀ (by positivity)]
  linarith only [hp.density,mul_le_mul_of_nonneg_left hc
    (show 0 ≤ 256/ξ by positivity),show 512/ξ = 2*(256/ξ) by ring,
    show ((p:ℝ)*mass P)*(512/ξ) = (256/ξ)*(2*((p:ℝ)*mass P)) by ring]

end Dense
end Chowla.Gram
end
end

-- Chowla.Gram.Grid
/-! # A finite logarithmic supply of disjoint dyadic slots

Begin at an exponent close to (log log H)². For any fixed number of
doublings the last slot remains below H to any fixed positive power.
The first slot exceeds every fixed power of log H.
-/

noncomputable section
noncomputable section
open Filter Finset
open Real (log)

namespace Chowla.Gram

/-- Lower weight common to the two matched families. -/
def slotWeight (ξ : ℝ) (k : ℕ) : ℝ := ξ / (256*k)

lemma slot_block {m : ℕ} (hm : 0 < m) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    ξ/512 ≤ ∑ k ∈ Ico m (2*m), slotWeight ξ k := by
  calc
    _ = ∑ _k ∈ Ico m (2*m), ξ / (256*(↑(2*m):ℝ)) := by
      rw [sum_const, Nat.card_Ico,show 2*m-m = m by omega,nsmul_eq_mul]
      push_cast
      field_simp; ring
    _ ≤ _ := by
      refine sum_le_sum fun k hk => ?_
      obtain ⟨h₁,h₂⟩ := mem_Ico.mp hk
      have hh := hm.trans_le h₁
      exact div_le_div_of_nonneg_left hξ (by positivity)
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h₂.le) (by norm_num))

lemma slot_sum {m : ℕ} (hm : 0 < m) {ξ : ℝ} (hξ : 0 ≤ ξ) (J : ℕ) :
    (J:ℝ)*(ξ/512) ≤ ∑ k ∈ Ico m (2^J*m), slotWeight ξ k := by
  induction J with
  | zero => simp
  | succ J ih =>
    have hh : 0 < 2^J*m := by positivity
    have hlo : m ≤ 2^J*m := Nat.le_mul_of_pos_left _ (by positivity)
    rw [pow_succ',mul_assoc,← sum_Ico_consecutive _ hlo (by omega : 2^J*m ≤ 2*(2^J*m)),
      Nat.cast_succ,add_mul,one_mul]
    exact add_le_add ih (slot_block hh hξ)

def firstSlot (H : ℕ) : ℕ := ⌈log (log H)^2⌉₊

def slots (H J : ℕ) := Ico (firstSlot H) (2^J * firstSlot H)

lemma log_atTop : Tendsto (fun H : ℕ => log H) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma loglog_atTop : Tendsto (fun H : ℕ => log (log H)) atTop atTop :=
  Real.tendsto_log_atTop.comp log_atTop

lemma firstSlot_atTop : Tendsto firstSlot atTop atTop := by
  apply tendsto_atTop.2
  intro m
  filter_upwards [loglog_atTop.eventually_ge_atTop m, loglog_atTop.eventually_ge_atTop 1]
    with H h h'
  exact_mod_cast h.trans ((le_self_pow₀ h' (by decide : 2 ≠ 0)).trans
    (Nat.le_ceil (log (log (H:ℝ))^2)))

lemma eventually_slot_sum {ξ ε : ℝ} (hξ : 0 < ξ) (he : 0 < ε) :
    ∃ J : ℕ, ∀ᶠ H : ℕ in atTop, 10^6 < (∑ k ∈ slots H J, slotWeight ξ k)*ε^2 := by
  obtain ⟨J,hJ⟩ := exists_nat_gt (10^6 / (ξ/512 * ε^2))
  have h := (div_lt_iff₀ (by positivity : 0 < ξ/512*ε^2)).mp hJ
  rw [← mul_assoc] at h
  refine ⟨J,?_⟩
  filter_upwards [firstSlot_atTop.eventually_gt_atTop 0] with H hH
  exact h.trans_le (mul_le_mul_of_nonneg_right (slot_sum hH hξ.le J) (sq_nonneg _))

lemma slot_power_lower (A : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ k : ℕ, firstSlot H ≤ k → log H ^ A ≤ (↑(2^k:ℕ):ℝ) := by
  filter_upwards [log_atTop.eventually_gt_atTop 0,
    loglog_atTop.eventually_ge_atTop (2*A)] with H hH hl
  intro k hk
  have h : log (log (H:ℝ))^2 ≤ k :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hk)
  have hl' : 0 ≤ log (log (H:ℝ)) := le_trans (by positivity) hl
  have hlog : 1/2 ≤ log 2 := by
    linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [← Real.log_le_log_iff (pow_pos hH A) (by positivity), Nat.cast_pow, Nat.cast_ofNat,
    Real.log_pow,Real.log_pow]
  linarith only [h,mul_le_mul_of_nonneg_right hl hl',
    mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg k)]

lemma slot_power_upper {B : ℕ} (hb : 0 < B) (J : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ k ∈ slots H J, (↑(2*(2^k*B)):ℝ) ≤ (H:ℝ)^(1/100:ℝ) := by
  let K : ℝ := 2^J
  have hK : 0 < K := by unfold K; positivity
  have hh := (Real.isLittleO_pow_log_id_atTop (n := 2)).def (show 0 < 1/(200*K) by positivity)
  filter_upwards [eventually_gt_atTop 0, log_atTop.eventually hh,
    log_atTop.eventually_ge_atTop (200 * (log 2 + log B + K)),
    log_atTop.eventually_ge_atTop 0] with H hH hlog hlarge hpos
  intro k hmem
  change ‖log (log (H:ℝ))^2‖ ≤ 1/(200*K)*‖log (H:ℝ)‖ at hlog
  rw [Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg hpos] at hlog
  have hk : (k:ℝ) ≤ K * (firstSlot H:ℝ) := by
    unfold K
    exact_mod_cast (mem_Ico.mp hmem).2.le
  have he : (firstSlot H:ℝ) ≤ log (log H)^2 + 1 :=
    (Nat.ceil_lt_add_one (sq_nonneg _)).le
  have h₁ := hk.trans (mul_le_mul_of_nonneg_left he hK.le)
  have h₂ : K * log (log H)^2 ≤ log H / 200 := by
    apply (mul_le_mul_of_nonneg_left hlog hK.le).trans
    exact le_of_eq (by field_simp)
  have h₃ : (k:ℝ) * log 2 ≤ k :=
    mul_le_of_le_one_right (by positivity)
      (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)])
  rw [← Real.log_le_log_iff (by positivity) (by positivity)]
  push_cast
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_rpow (by positivity)]
  linarith only [h₁,h₂,h₃,hlarge]

end Chowla.Gram
end
end

-- Chowla.Direct.Net
/-! # Orbit labels give the dictionaries for the two prime bands -/

noncomputable section

open Real Filter
open Chowla.Levels Chowla.Raise

namespace Chowla.Direct

variable {X : Type*} {v : X → ℤ → ℂ} {A : Wave.Source}

/-- One can take the exponent two at every fixed positive mesh. -/
theorem LogCodes.polyNet (hc : LogCodes v) (hA : A.tests = Set.range v) :
    Gram.PolyNet A.system := by
  obtain ⟨C,hC,hnet⟩ := hc.atomNet hA
  refine ⟨A.relative, fun η hη => ⟨2, ?_⟩⟩
  let ε := min η 1
  have hε : 0 < ε := lt_min hη zero_lt_one
  have hlog : Tendsto (fun h : ℕ => log h) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2, hlog.eventually_ge_atTop (2 * C),
    hlog.eventually_ge_atTop (1 + log (1/ε))] with h hh hL hE
  obtain ⟨D,hD,hn,hm,ha⟩ := hnet h hh ε hε (min_le_right _ _)
  refine ⟨D,hD,hn.trans ?_,hm,?_⟩
  · have hsize : size h ε ≤ 2 * log h := by unfold size; linarith
    have hpos : 0 ≤ log (h : ℝ) := by linarith
    refine (mul_le_mul_of_nonneg_left hsize hC.le).trans ?_
    nlinarith [mul_le_mul_of_nonneg_right hL hpos]
  · intro a h
    obtain ⟨b,hb,hclose⟩ := ha a h
    exact ⟨b,hb,fun i hi => (hclose i hi).trans (min_le_left _ _)⟩

/-- The mesh can also shrink as the reciprocal of any permitted entropy
budget R. The single explicit condition describes the required room. -/
theorem LogCodes.smallNet (hc : LogCodes v) (hA : A.tests = Set.range v) :
    ∃ C : ℝ, 0 < C ∧ ∀ (h : ℕ) (R : ℝ), 2 ≤ h → 1 ≤ R →
      C * (1 + log h + log R) ≤ R → Gram.SmallNet A.system h R := by
  obtain ⟨C,hC,hnet⟩ := hc.atomNet hA
  refine ⟨4 + 2*C, by positivity, ?_⟩
  intro h R hh hR hhR
  have hr : 0 < R := zero_lt_one.trans_le hR
  have hε : 0 < 1 / R := by positivity
  have hε1 : 1 / R ≤ 1 := by rw [div_le_iff₀ hr]; simpa
  refine Gram.small_of_atom A.relative (hnet h hh _ hε hε1) hε.le ?_ le_rfl
  have hu := one_le_size hh hε hε1
  have hl := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
  simp only [size, one_div, inv_inv] at hu ⊢
  linarith only [hu, hl, hhR]

theorem Family.polyNet {ι : Type*} [Fintype ι] (W : ι → Family)
    (hc : ∀ i, LogCodes (W i).word) : Gram.PolyNet (Family.source W).system :=
  (Family.logCodes W hc).polyNet rfl

end Chowla.Direct
end

-- Chowla.Direct.Freeze
/-! # Freezing observables before choosing the witness class

The retained observable on each model can be tested along every orbit.
The approximation in the inverse theorem is paid just once, at the
choice of the family. The entropy estimates for this family can later
be used at arbitrarily fine meshes.
-/

noncomputable section

open OAI.Erdos3 Real
open scoped Classical

namespace Chowla.Direct

/-- A model of polynomial orbits with a variable observable. -/
structure ModelFamily where
  Observable : Type
  Param : Type
  word : Observable → Param → ℤ → ℂ
  bounded : ∀ a x t, ‖word a x t‖ ≤ 1
  affine : ∀ a x (u : ℤ) (p : ℕ), 0 < p →
    ∃ y, ∀ n, word a y n = word a x (u + p * n)
  freeze : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    ∃ D : Finset Observable, ∀ a, ∃ b ∈ D, ∀ x n, ‖word a x n - word b x n‖ ≤ ε

namespace ModelFamily

def fixed (T : ModelFamily) (a : T.Observable) : Family where
  Param := T.Param
  word := T.word a
  bounded := T.bounded a
  affine := T.affine a

variable {ι : Type*} (T : ι → ModelFamily)

/-- Availability of one of the original tests, before freezing. -/
def Represents (u : ℤ → ℂ) : Prop :=
  ∃ i, ∃ a : (T i).Observable, ∃ x : (T i).Param, (T i).word a x = u

abbrev Selection := ∀ i, Finset (T i).Observable

def picked (D : Selection T) (i : Σ i, ↥(D i)) : Family :=
  (T i.1).fixed i.2.val

def source (D : Selection T) : Wave.Source := Family.source (picked T D)

def Covers (D : Selection T) (ε : ℝ) : Prop :=
  ∀ u, Represents T u → ∃ w ∈ (source T D).tests, ∀ n, ‖u n - w n‖ ≤ ε

theorem exists_selection {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ D : Selection T, Covers T D ε := by
  choose D hD using fun i => (T i).freeze ε hε hε1
  refine ⟨D, ?_⟩
  rintro _ ⟨i,a,x,rfl⟩
  obtain ⟨b,hb,he⟩ := hD i a
  exact ⟨_, Family.mem_source (picked T D) ⟨i,⟨b,hb⟩⟩ x, he x⟩

variable {T} {D : Selection T}

/-- No additional cost in the correlation other than the original
uniform approximation. -/
theorem Covers.inverseOn {ε δ κ : ℝ} (h : Covers T D ε) (s M : ℕ) (hM : 0 < M)
    (hinv : Sieve.InverseOn s M δ κ (Represents T)) :
    Sieve.InverseOn s M δ (κ - ε) (fun w => w ∈ (source T D).tests) := by
  intro f hf hG
  obtain ⟨u,hu,hc⟩ := hinv f hf hG
  obtain ⟨w,hw,hclose⟩ := h u hu
  refine ⟨w,hw,?_⟩
  have hQ : (Finset.Ico 0 (M : ℤ)).Nonempty := ⟨0, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  have herr := norm_finiteCorrelation_sub_le hQ f u w hf (fun n _ => hclose n)
  have hsub := (norm_sub_norm_le _ _).trans herr
  linarith

theorem source_codes [Fintype ι] (D : Selection T)
    (hc : ∀ i, ∀ a : (T i).Observable, LogCodes ((T i).word a)) :
    LogCodes (Family.value (picked T D)) :=
  Family.logCodes _ (fun i => hc i.1 i.2.val)

theorem source_net [Fintype ι] (D : Selection T)
    (hc : ∀ i, ∀ a : (T i).Observable, LogCodes ((T i).word a)) :
    Gram.PolyNet (source T D).system :=
  (source_codes D hc).polyNet rfl

theorem source_direct {d c : ℕ} {p : ℝ} (D : Selection T) (hd : 1 ≤ d) (hp : 0 ≤ p)
    (h : ∀ i, ∀ a : (T i).Observable, ∀ x, CyclicWitness d c p ((T i).word a x)) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ M : ℕ, 0 < M → Extract.Direct (source T D).integer (d + 1) M
      (exp (-p)) (exp (-((p + C) ^ C))) := by
  obtain ⟨C,hC,hdet⟩ := exists_source_direct d hd c
  refine ⟨C,hC,hdet p hp _ ?_⟩
  rintro _ ⟨_ | ⟨⟨i,a⟩,x⟩,rfl⟩
  · intro N _ f _ hcor
    exfalso
    apply (exp_pos (-(p + 8))).not_ge
    simpa [Family.value, finiteCorrelation] using hcor
  · exact h i a.val x

end ModelFamily
end Chowla.Direct
end

-- Chowla.Direct.Source
/-! # Simultaneous quantitative estimates for a fixed source -/

noncomputable section

open OAI.Erdos3 Real Filter
open scoped Classical

namespace Chowla.Direct

/-- Both kinds of prime bands and the detector can use the same source.
Only the precision in the last estimate is allowed to grow. -/
structure SourceBounds (s : ℕ) (A : Wave.Source) : Prop where
  atomNet : ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 2 ≤ h → ∀ η : ℝ, 0 < η → η ≤ 1 →
    Raise.AtomNet A.system h η (C * size h η)
  gram : Gram.PolyNet A.system
  ladder : Ladder.Nets A.system
  direct : ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, (C:ℝ) ≤ p → ∀ M : ℕ, 0 < M →
    Extract.Direct A.integer (s + 1) M (exp (-p)) (exp (-((p + C) ^ C)))

theorem LogCodes.ladderNets {X : Type*} {v : X → ℤ → ℂ} {A : Wave.Source}
    (hc : LogCodes v) (hA : A.tests = Set.range v) :
    Ladder.Nets A.system := by
  obtain ⟨C,hC,hnet⟩ := hc.atomNet hA
  refine ⟨4 + 6*C, by positivity, ?_⟩
  have hlog : Tendsto (fun h : ℕ => log h) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2, hlog.eventually_ge_atTop 1] with m hm hl
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hm0 : (0:ℝ) < m := zero_lt_one.trans_le hm1
  have hη : 0 < 1 / (m:ℝ) := by positivity
  have hη1 : 1 / (m:ℝ) ≤ 1 := by rw [div_le_iff₀ hm0, one_mul]; exact hm1
  refine Gram.loose_of_atom A.relative (hnet m hm _ hη hη1) hη.le ?_
  have hu := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
  simp only [size, one_div, inv_inv]
  nlinarith

/-- All uncut tests have a single complexity budget. The direct
estimate is therefore uniform at every sufficiently high precision. -/
theorem source_bounds_of_codes {X : Type*} {v : X → ℤ → ℂ} {A : Wave.Source}
    {s c : ℕ} (hs : 1 ≤ s) (hc : LogCodes v) (hA : A.tests = Set.range v)
    (q : ℝ) (hw : ∀ p : ℝ, q ≤ p → ∀ u ∈ A.tests, CyclicWitness s c p u) :
    SourceBounds s A := by
  refine ⟨hc.atomNet hA, hc.polyNet hA, hc.ladderNets hA, ?_⟩
  obtain ⟨B,hB,hd⟩ := exists_source_direct s hs c
  let C := max B ⌈q⌉₊
  have hBC : B ≤ C := le_max_left _ _
  have hqC : q ≤ (C : ℝ) := (Nat.le_ceil q).trans (Nat.cast_le.mpr (le_max_right _ _))
  refine ⟨C,hB.trans hBC,?_⟩
  intro p hp M hM F U hF hU hcor
  have hp0 : 0 ≤ p := (Nat.cast_nonneg C).trans hp
  refine (exp_le_exp.mpr (neg_le_neg ?_)).trans
    (hd p hp0 A (hw p (hqC.trans hp)) M hM F U hF hU hcor)
  have h1 : 1 ≤ p + (B:ℝ) :=
    (show (1:ℝ) ≤ B by exact_mod_cast (show 1 ≤ B by omega)).trans
      (le_add_of_nonneg_left hp0)
  exact (pow_le_pow_right₀ h1 hBC).trans
    (pow_le_pow_left₀ (by positivity) (add_le_add_right (Nat.cast_le.mpr hBC) _) _)

theorem ModelFamily.source_bounds {ι : Type*} [Fintype ι] {T : ι → ModelFamily}
    {s c : ℕ} (hs : 1 ≤ s) (D : ModelFamily.Selection T)
    (hc : ∀ i, ∀ a : (T i).Observable, LogCodes ((T i).word a))
    (q : ℝ) (hw : ∀ p : ℝ, q ≤ p → ∀ i, ∀ a : (T i).Observable, ∀ x,
      CyclicWitness s c p ((T i).word a x)) :
    SourceBounds s (ModelFamily.source T D) := by
  apply source_bounds_of_codes (c := c) hs (ModelFamily.source_codes D hc) rfl q
  rintro p hp _ ⟨_ | ⟨⟨i,a⟩,x⟩,rfl⟩
  · intro N _ f _ hcor
    exfalso
    apply (exp_pos (-(p + 8))).not_ge
    simpa [Family.value, finiteCorrelation] using hcor
  · exact hw p hp i a.val x

end Chowla.Direct
end

-- Chowla.Direct.NativeSource
/-! # A fixed source of polynomial nilsequences

One uses all polynomial orbits on the listed spaces but only finitely
many observables, chosen once for the inverse theorem. Reading a word
on a subprogression does not change its observable.
-/

noncomputable section

noncomputable section
open OAI.Erdos3
open scoped TensorProduct Classical

namespace Chowla.Direct

variable {s d : ℕ} {q : ℝ}

namespace Geometry

variable {D : Geometry s d}

theorem word_affine (a : D.Observable q) (g : D.Orbit)
    (u : ℤ) (p : ℕ) :
    ∃ g' : D.Orbit, ∀ n, word a g' n = word a g (u + p * n) := by
  let f (i : Unit) : MvPolynomial Unit ℚ :=
    MvPolynomial.C (u:ℚ) + MvPolynomial.C (p:ℚ) * MvPolynomial.X i
  have hf (i) : f i ∈ weightedSupportLE (fun _ : Unit => 1) 1 := by
    apply Submodule.add_mem
    · exact weightedSupportLE_C _ _ _
    · simpa only [zero_add] using weightedSupportLE_mul
        (weightedSupportLE_C (fun _ : Unit => 1) 0 (p:ℚ)) (weightedSupportLE_X _ i)
  let F := D.model.filtration.realification
  refine ⟨F.polynomialOrbitSubstitute f hf g, fun n => ?_⟩
  exact congrArg (fun y : F.Group => a.val.observable (QuotientGroup.mk y))
    (F.polynomialOrbitSubstitute_eval f hf g (fun _ => n)
      (fun _ => u + p * n) (fun _ => by simp [f]))

theorem word_codes (a : D.Observable q) : LogCodes (word a) :=
  OrbitNet.orbit_labels D.model a.val.observable a.val.lipschitz

def family (D : Geometry s d) (q : ℝ) : ModelFamily where
  Observable := D.Observable q
  Param := D.Orbit
  word := word
  bounded := word_bound
  affine a g u p _ := word_affine a g u p
  freeze := D.freeze q

end Geometry

namespace Roster

variable (B : Roster s q)

def families (i : B.I) : ModelFamily := (B.space i).family q

abbrev Selection := ModelFamily.Selection B.families

def source (S : B.Selection) : Wave.Source := ModelFamily.source B.families S

theorem source_mem_iff (S : B.Selection) (u : ℤ → ℂ) :
    u ∈ (B.source S).tests ↔ u = 0 ∨
      ∃ i : B.I, ∃ a ∈ S i, ∃ g : (B.space i).Orbit, Geometry.word a g = u := by
  constructor
  · rintro ⟨_ | ⟨⟨i,a⟩,g⟩,rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨i,a.val,a.property,g,rfl⟩
  · rintro (rfl | ⟨i,a,ha,g,rfl⟩)
    · exact ⟨none, rfl⟩
    · exact ⟨some ⟨⟨i,⟨a,ha⟩⟩,g⟩,rfl⟩

theorem source_codes (S : B.Selection) :
    LogCodes (Family.value (ModelFamily.picked B.families S)) :=
  ModelFamily.source_codes S (fun _ a => Geometry.word_codes a)

end Roster

/-- Concrete presentation of a source by a fixed finite list and a
finite set of frozen observables on each model. -/
def NativeSource (s : ℕ) (q : ℝ) (A : Wave.Source) : Prop :=
  ∃ B : Roster s q, ∃ S : B.Selection, A = B.source S

theorem NativeSource.mem {A : Wave.Source} (hA : NativeSource s q A)
    {u : ℤ → ℂ} (hu : u ∈ A.tests) : u = 0 ∨ NativeWord s q u := by
  obtain ⟨B,S,rfl⟩ := hA
  rcases (B.source_mem_iff S u).mp hu with h | ⟨i,a,_,g,rfl⟩
  · exact Or.inl h
  · exact Or.inr (Geometry.intrinsic_word a g)

end Chowla.Direct
end
end

-- Chowla.Direct.Piece
/-! # Native tests for interval pieces of a source -/

noncomputable section

noncomputable section
open OAI.Erdos3
open scoped Classical

namespace Chowla.Direct.NativeSource

variable {s : ℕ} {q p : ℝ} {A : Wave.Source}

theorem intrinsic (hA : NativeSource s q A) (hp : 4 ≤ p) (hqp : q ≤ p)
    {u : ℤ → ℂ} (hu : u ∈ A.tests) : NativeWord s p u := by
  rcases hA.mem hu with rfl | h
  · exact NativeWord.const s hp (z := 0) (by simp)
  · exact h.mono hqp

theorem piece (hA : NativeSource s q A) (hp : 4 ≤ p) (hqp : q ≤ p)
    {u : ℤ → ℂ} (hu : u ∈ A.integer.atoms) :
    ∃ v : ℤ → ℂ, NativeWord s p v ∧ ∃ I : Set ℤ, I.OrdConnected ∧
      ∀ x, u x = if x ∈ I then v x else 0 := by
  obtain ⟨w,hw,z,hz,I,hI,h⟩ := hu
  exact ⟨_,(hA.intrinsic hp hqp hw).phase hz.le,I,hI,h⟩

theorem atom (hA : NativeSource s q A) (hp : 4 ≤ p) (hqp : q ≤ p)
    {u : ℕ → ℂ} (hu : u ∈ A.system.atoms) :
    ∃ v : ℤ → ℂ, NativeWord s p v ∧ ∃ I : Set ℕ, I.OrdConnected ∧
      ∀ x, u x = if x ∈ I then v x else 0 := by
  obtain ⟨w,hw,rfl⟩ := hu
  obtain ⟨v,hv,I,hI,h⟩ := hA.piece hp hqp hw
  have hm : Monotone (fun x : ℕ => (x:ℤ)) := fun _ _ he => Int.ofNat_le.mpr he
  refine ⟨v,hv,_,hI.preimage_mono hm,fun x => ?_⟩
  simpa using h x

theorem atom_on_window (hA : NativeSource s q A) (hp : 4 ≤ p) (hqp : q ≤ p)
    {u : ℕ → ℂ} (hu : u ∈ A.system.atoms) (M : ℕ) :
    ∃ v : ℤ → ℂ, NativeWord s p v ∧ ∃ a b : ℕ, a ≤ b ∧ b ≤ M ∧
      ∀ x : ℕ, x < M → u x =
        v x * finiteIndicator (Finset.Ico (a:ℤ) (b:ℤ)) (x:ℤ) := by
  obtain ⟨w,hw,rfl⟩ := hu
  obtain ⟨v,hv,I,hI,h⟩ := hA.piece hp hqp hw
  obtain ⟨a,b,hab,hb,he⟩ := cut_on_window M I hI
  refine ⟨v,hv,a,b,hab,hb,fun x hx => ?_⟩
  change w (x:ℤ) = _
  rw [h,he (x:ℤ) (Finset.mem_Ico.mpr (by omega))]
  simp [finiteIndicator,mul_ite]

end Chowla.Direct.NativeSource
end
end

-- Chowla.Direct.Frozen
/-! # Inverse witnesses with a finite number of frozen observables -/

noncomputable section

open OAI.Erdos3 Real

namespace Chowla.Direct

variable {s : ℕ} {p q : ℝ}

/-- Uniform approximation on all integers, before the input or its
length has been chosen. The complexity stays independent of the mesh. -/
theorem Roster.exists_frozen (B : Roster s q) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ S : B.Selection,
      ∀ u, B.Realizes u → ∃ w ∈ (B.source S).tests, ∀ n, ‖u n - w n‖ ≤ ε :=
  ModelFamily.exists_selection B.families hε hε1

/-- A single list and a single set of observables suffice for all
positive interval lengths. The factor of two is paid only once. -/
theorem Roster.exists_frozen_inverse (B : Roster s q) (hp : 0 ≤ p)
    (hB : ∀ u, NativeWord s p u → B.Realizes u) (δ : ℝ)
    (hinv : ∀ M : ℕ, 0 < M → Sieve.InverseOn (s+1) M δ (exp (-p)) (NativeWord s p)) :
    ∃ A : Wave.Source, NativeSource s q A ∧
      ∀ M : ℕ, 0 < M → Sieve.InverseOn (s+1) M δ (exp (-p) / 2) (fun u => u ∈ A.tests) := by
  have he : exp (-p) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr hp)
  obtain ⟨S,hS⟩ := ModelFamily.exists_selection B.families
    (show 0 < exp (-p) / 2 by positivity) (by linarith)
  refine ⟨B.source S,⟨B,S,rfl⟩,fun M hM => ?_⟩
  rw [show exp (-p) / 2 = exp (-p) - exp (-p) / 2 by ring]
  apply hS.inverseOn (s+1) M hM
  intro f hf hG
  obtain ⟨u,hu,hc⟩ := hinv M hM f hf hG
  exact ⟨u,hB u hu,hc⟩

theorem NativeSource.bounds_of_cycle {A : Wave.Source}
    (hA : NativeSource s q A) (hs : 1 ≤ s) (hq : 0 ≤ q) {c : ℕ}
    (hcycle : ∀ r : ℝ, 0 ≤ r → ∀ u, NativeWord s r u → CyclicWitness s c r u) :
    SourceBounds s A := by
  obtain ⟨B,S,rfl⟩ := hA
  refine ModelFamily.source_bounds (c := c) (T := B.families) hs S
    (fun _ a => Geometry.word_codes a) q ?_
  intro r hr i a x
  exact hcycle r (hq.trans hr) _ ((Geometry.intrinsic_word a x).mono hr)

end Chowla.Direct
end

-- Chowla.Waves.Short
noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
open scoped Classical ComplexConjugate BigOperators
namespace Chowla.Wave
open Levels Levels.Harmonic Raise

open Law Band Ladder

variable {H h : ℕ} {S P : Finset ℕ} {W : Waves} {a : Word} {X Y k δ : ℝ}

theorem lowered_center {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀] (hp : ∀ p ∈ P, p ≤ H) (hH : 0 < H)
    (hX : H * Y ≤ X) (ha : InWindow X 4 a) (hs : Supported (U P a) 256) :
    ∃ y, Y ≤ y ∧ InWindow y 4 (U P a) := by
  by_cases h : ∃ n, U P a n ≠ 0
  · let m := Nat.find h
    have hm : U P a m ≠ 0 := Nat.find_spec h
    obtain ⟨s,hw,hs⟩ := hs
    have mem (n) (hn : U P a n ≠ 0) : n ∈ s := by
      by_contra h'
      exact hn (hs n h')
    refine ⟨16 * (m:ℝ), ?_, ?_⟩
    · have h₁ : ∃ p ∈ P, a (p*m) ≠ 0 := by
        by_contra! hf
        exact hm (sum_eq_zero fun p hp => by rw [hf p hp, smul_zero, smul_zero])
      obtain ⟨p,hp',hv⟩ := h₁
      have hl := (ha _ hv).1
      norm_num at hl
      have hpH : (p:ℝ) ≤ H := by exact_mod_cast hp p hp'
      apply le_of_mul_le_mul_left _ (show 0 < (H:ℝ) by positivity)
      linarith only [hX,hl,mul_le_mul_of_nonneg_right hpH (Nat.cast_nonneg (α := ℝ) m)]

    · intro n hn
      have hlow : (m:ℝ) ≤ n := by exact_mod_cast (show m ≤ n from Nat.find_min' h hn)
      have hu : (n:ℝ) ≤ 256*m := by exact_mod_cast hw.ratio n (mem n hn) m (mem m hm)
      norm_num
      constructor <;> linarith
  · push Not at h
    exact ⟨Y, le_rfl, fun n hn => False.elim (hn (h n))⟩

theorem scale_product (a : Word) (k : ℝ) :
    Gram.product (k • a) (k • a) = (k^2) • Gram.product a a := by
  funext n
  simp only [Gram.product, Pi.smul_apply, Complex.real_smul, map_mul,Complex.conj_ofReal,
    Complex.ofReal_pow]
  ring

variable {R ρ : ℝ}

theorem prime_envelope (hR : 1 ≤ R) (hnet : Gram.LooseNet W (3*h) R ρ)
    (hh : 3*R^9 ≤ h) (hl : h ≤ H) (hp : (primes H).Nonempty)
    (hm : (mass (primes H))⁻¹ ≤ R) :
    Gram.HasEnvelope (Gram.products W) (3*h) (primeError H)
      (Erase.modulus (primes H)) (8/R + 8*ρ) := by
  obtain ⟨D,hD,hcard⟩ := hnet
  obtain ⟨E,he,hn⟩ := hD.products
  have hepos : 0 < E.card := card_pos.mpr hn.nonempty
  have hc : Real.log (4 * (E.card:ℝ)) ≤ R :=
    (Real.log_le_log (by positivity : (0:ℝ) < 4*E.card)
      (mul_le_mul_of_nonneg_left (show (E.card:ℝ) ≤ (D.card:ℝ)^2 by exact_mod_cast he)
        (by norm_num))).trans hcard
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  have ht : R^2 * (1/R^8 * R^2) ≤ 1 := by
    rw [show R^2 * (1/R^8 * R^2) = 1/R^4 by field_simp]
    exact div_le_self zero_le_one (one_le_pow₀ hR)

  have hpos : 0 < h := by
    have hw : 0 < (h:ℝ) := lt_of_lt_of_le (by positivity) hh
    exact_mod_cast hw
  have hs := Gram.scale_row hR primes_prime hm
    (Gram.scale_large hR hh (fun p h => hl.trans (mem_primes.mp h).1.1))
  have h := (Gram.independent_envelope hn (by positivity) primes_prime hp
    (q := 1) (b := fun _ => 1) (by decide) (Nat.coprime_one_right _)
    (fun _ => rfl) (by positivity) hs (by positivity) (by positivity) ht
    (B := 2) (C := R) (by norm_num [Erase.periodMean]) (by simpa [Erase.periodMean] using hR)).mono
    (Gram.loose_price hR hc)
  simp only [mul_one] at h
  exact h

theorem weighted_energy (hR : 1 ≤ R) (hnet : Gram.LooseNet W (3*h) R ρ)
    (hh : 3*R^9 ≤ h) (hl : h ≤ H) (hp : (primes H).Nonempty)
    (hm : (mass (primes H))⁻¹ ≤ R) (hk : 0 < k)
    (hY : 64 * (h:ℝ) ≤ Y) (hq : 32 * (Erase.modulus (primes H):ℝ) ≤ Y)
    (ha : InWindow Y 4 a) (hw : W.Aligned h k a) :
    ‖ip (primeError H) (Gram.product a a)‖ ≤ k^2 * (3072 * (8/R + 8*ρ)) := by
  have he := prime_envelope hR hnet hh hl hp hm
  have hpos : 0 < R := zero_lt_one.trans_le hR
  have hr : 0 < h := by
    have : 0 < (h:ℝ) := lt_of_lt_of_le (by positivity) hh
    exact_mod_cast this
  have hunit := hw.scale (inv_nonneg.mpr hk.le)
  rw [inv_mul_cancel₀ hk.ne'] at hunit
  have hu := he.aligned hr (Erase.modulus_pos primes_prime) (by linarith) hY
    (Gram.product_window (ha.scale k⁻¹) _) (Gram.product_aligned hunit hunit)
  rw [scale_product,ip_real_smul,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg _),inv_pow] at hu
  exact (inv_mul_le_iff₀ (by positivity : 0 < k^2)).mp hu

structure ShortData (W : Waves) (H h : ℕ) (δ R ρ : ℝ) : Prop where
  delta : 0 < δ
  one : 1 ≤ R
  mesh_pos : 0 ≤ ρ
  mesh : Gram.LooseNet W (3*h) R ρ
  length : 3*R^9 ≤ h
  le : h ≤ H
  nonempty : (primes H).Nonempty
  inverse : (mass (primes H))⁻¹ ≤ R
  cost : (2*Real.exp (Real.sqrt (z δ)))^2 * (3072*(8/R + 8*ρ)) ≤ (δ/200)^2

theorem ShortData.bound {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀] (D : ShortData W H h δ R ρ) (hp : ∀ p ∈ P, p.Prime)
    (hne : P.Nonempty) (hs : ∀ p ∈ P, p*h ≤ H) (hX : H * Y ≤ X)
    (hY : 64 * (h:ℝ) ≤ Y) (hq : 32 * (Erase.modulus (primes H):ℝ) ≤ Y) :
    ∀ {a : Word} {k : ℝ}, 1 ≤ k → k ≤ Real.exp (Real.sqrt (z δ)) →
      InWindow X 4 a → W.Aligned H k a → Supported (U P a) 256 →
      (ip (weighted H) (U P a)).re ≤ 10 * size (U P a) + δ/24 := by
  intro a k hk hk' ha hc hu
  have hρ := D.mesh_pos
  have hr := D.one
  have hR : 0 < R := zero_lt_one.trans_le hr
  have hh : 0 < h := by
    have : 0 < (h:ℝ) := lt_of_lt_of_le (by positivity) D.length
    exact_mod_cast this

  have hH := hh.trans_le D.le
  have hp' : ∀ p ∈ P, p ≤ H :=
    fun p h => (Nat.le_mul_of_pos_right p hh).trans (hs p h)
  obtain ⟨y,hy,hv⟩ := lowered_center hp' hH hX ha hu
  have hlow := hc.lower_two hH (fun p _ => weight_nonneg P p) (sum_weight hp hne)
    (fun p h => ⟨(hp p h).pos,hs p h⟩)
  rw [lowerAverage_band] at hlow
  have hk₀ := zero_lt_one.trans_le hk
  have he := weighted_energy D.one D.mesh D.length D.le D.nonempty D.inverse
    (show 0 < 2*k by positivity) (hY.trans hy) (hq.trans hy) hv hlow
  refine weighted_norm D.delta hu D.nonempty (he.trans (le_trans ?_ D.cost))
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hk' (by norm_num)) 2)
    (by positivity)

end Chowla.Wave
end
end

-- Chowla.Waves.Scales
/-! # The short length below the detection scale -/

noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
open scoped Classical ComplexConjugate BigOperators
namespace Chowla.Wave
open Levels Levels.Harmonic Raise

open Law Band Ladder
open Real (log)

def root (H : ℕ) := (H:ℝ)^(1/100:ℝ)

def short (H : ℕ) := ⌊(root H)^20⌋₊

theorem root_tendsto : Tendsto root atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/100)).comp tendsto_natCast_atTop_atTop

theorem root_pow (H : ℕ) : root H ^ 100 = (H:ℝ) := by
  rw [root,← Real.rpow_mul_natCast (Nat.cast_nonneg H)]
  norm_num

theorem root_log (A : ℕ) :
    ∀ᶠ H : ℕ in atTop, 100*(log H)^A ≤ root H := by
  have h := (isLittleO_log_rpow_rpow_atTop (A:ℝ)
    (by norm_num : (0:ℝ) < 1/100)).def (by norm_num : (0:ℝ) < 1/100)
  filter_upwards [eventually_ge_atTop 1, tendsto_natCast_atTop_atTop.eventually h] with H hH h'
  have hp : 0 ≤ log H := Real.log_nonneg (by exact_mod_cast hH)
  change ‖log H ^ (A:ℝ)‖ ≤ (1:ℝ)/100 * ‖root H‖ at h'
  have hr : 0 ≤ root H := by unfold root; positivity
  rw [Real.rpow_natCast, Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg hr] at h'
  linarith

variable {W : Waves} {H : ℕ} {δ : ℝ}

theorem short_le (h : 4 ≤ root H) : root H * short H ≤ H := by
  have hr : 1 ≤ root H := by linarith
  have hp := zero_le_one.trans hr
  calc
    _ ≤ root H * (root H ^ 20) := mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) hp
    _ = root H ^ 21 := (pow_succ' ..).symm
    _ ≤ root H ^ 100 := pow_le_pow_right₀ hr (by decide)
    _ = _ := root_pow H

theorem short_ge (h : 4 ≤ root H) : 3*root H^9 ≤ short H := by
  have hr : 1 ≤ root H := by linarith
  have hu : root H^10 ≤ root H^20 := pow_le_pow_right₀ hr (by decide)
  have h₁ := Nat.lt_floor_add_one (root H ^ 20)
  rw [pow_succ] at hu
  unfold short
  nlinarith only [hu,h₁,one_le_pow₀ (n:=9) hr,
    mul_le_mul_of_nonneg_left h (pow_nonneg (zero_le_one.trans hr) 9)]

theorem short_thrice_le (h : 4 ≤ root H) : 3*short H ≤ H := by
  have hl := (mul_le_mul_of_nonneg_right (show 3 ≤ root H by linarith)
    (Nat.cast_nonneg (α:=ℝ) (short H))).trans (short_le h)
  exact_mod_cast hl

theorem root_mass :
    ∀ᶠ H : ℕ in atTop, (primes H).Nonempty ∧ (mass (primes H))⁻¹ ≤ root H := by
  filter_upwards [Sieve.eventually_prime_count,root_log 1,eventually_ge_atTop 2]
    with H hcount hs hh
  have hH : 0 < (H:ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hl : 0 < log H := Real.log_pos (by exact_mod_cast (show 1 < H by omega))
  have hp : (primes H).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h] at hcount
    simp at hcount
    omega
  have hm := mass_pos primes_prime hp
  have hb : ((primes H).card:ℝ) ≤ 2*H*mass (primes H) := by
    rw [mass, mul_sum]
    calc
      _ = ∑ _ ∈ primes H, (1:ℝ) := by simp
      _ ≤ _ := by
        refine sum_le_sum fun p h => ?_
        have hv : 0 < (p:ℝ) := by exact_mod_cast (primes_prime _ h).pos
        rw [← mul_div_assoc,mul_one,one_le_div hv]
        exact_mod_cast (mem_primes.mp h).1.2.le

  refine ⟨hp, ?_⟩
  have h₀ := hcount.trans (mul_le_mul_of_nonneg_left hb (by positivity))
  rw [pow_one] at hs
  refine (show (mass (primes H))⁻¹ ≤ 16 * log H from ?_).trans (by linarith)
  rw [inv_le_iff_one_le_mul₀ hm]
  apply le_of_mul_le_mul_left _ hH
  linarith only [h₀]

theorem atom_short {ρ A : ℝ} (hr : 4 ≤ root H) (hw : AtomNet W H ρ A) :
    AtomNet W (3*short H) ρ A := by
  obtain ⟨D,hn,hd,hm,hc⟩ := hw
  refine ⟨D,hn,hd,hm,fun a ha => ?_⟩
  obtain ⟨d,h,h'⟩ := hc a ha
  exact ⟨d,h,fun i hi => h' i (hi.trans_le (short_thrice_le hr))⟩

theorem short_eventually (hnet : Gram.PolyNet W) (hd : 0 < δ) :
    ∀ᶠ H : ℕ in atTop, ∃ ρ, ShortData W H (short H) δ (root H) ρ := by
  let K := 2 * Real.exp (Real.sqrt (z δ))
  let ρ := (δ/200)^2 / (K^2 * (3072 * 16))
  have hk : 0 < K := by unfold K; positivity
  have hρ : 0 < ρ := by unfold ρ; positivity
  obtain ⟨A,hA⟩ := hnet.cover ρ hρ
  filter_upwards [root_tendsto.eventually_ge_atTop 4,
    root_tendsto.eventually_ge_atTop (2*log 4),
    root_tendsto.eventually_ge_atTop (1/ρ),hA,root_log A,root_mass]
    with H hr h₁ h₂ h₃ h₄ h₅

  have hl := short_thrice_le hr
  have hn := Gram.loose_of_atom hnet.relative (atom_short hr h₃)
    hρ.le (by linarith : log 4+2*log H^A ≤ root H)
  refine ⟨ρ, hd,by linarith,hρ.le,hn, short_ge hr, by omega,h₅.1,h₅.2,?_⟩
  have hpos : 0 < root H := by linarith
  have hi : 8/root H ≤ 8*ρ := by
    rw [div_le_iff₀ hpos]
    linarith only [(div_le_iff₀ hρ).mp h₂]
  change K^2 * (3072*(8/root H + 8*ρ)) ≤ _
  calc
    _ ≤ K^2 * (3072*(8*ρ + 8*ρ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (add_le_add_left hi _) (by norm_num)) (sq_nonneg _)
    _ = (δ/200)^2 := by unfold ρ; field_simp; ring

end Chowla.Wave
end
end

-- Chowla.Waves.Exit
noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
open scoped Classical ComplexConjugate BigOperators
namespace Chowla.Wave
open Levels Levels.Harmonic Raise

open Law Band Ladder

variable {H h B : ℕ} {W : Waves} {a : Word} {X Y r δ : ℝ}

section
variable {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀]

def AtLength (H : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ≤ 2*H → ∀ n, signalAt (p*n) = rot p * signalAt n

theorem weighted_sign {p : ℕ} (hs : AtLength H) (hp : p.Prime) (h : p < H) (n : ℕ) :
    weighted H (p*n) = rot p * weighted H n := by
  have he : markMean H 0 (p*n) = markMean H 0 n := by
    simp only [markMean,expect_eq_sum_div_card]
    congr 1
    refine sum_congr rfl fun q hq => ?_
    obtain ⟨⟨hh,_⟩,hpr⟩ := mem_primes.mp hq
    have hd : ¬ q ∣ p := fun hh' => by have := Nat.le_of_dvd hp.pos hh'; omega
    simp [Erase.mark,hpr.dvd_mul,hd]
  rw [weighted, weighted, he, hs p hp (by omega)]
  ring

lemma singleton_mark {p : ℕ} (_hp : p.Prime) (n : ℕ) :
    mark {p} n = Erase.mark p n := by
  by_cases h : p ∣ n <;> simp [mark,mass,Erase.mark,h, Finset.filter_singleton]

theorem weighted_average (H : ℕ) (hs : AtLength H) (ha : Function.HasFiniteSupport a) :
    (ip (weighted H) a).re = 𝔼 p ∈ primes H, (ip plain (U {p} a)).re := by
  let f : ℕ → Word := fun p n => plain n * (Erase.mark p n : ℂ)
  have he (p) (hp : p ∈ primes H) : ip (f p) a = ip plain (U {p} a) := by
    have hh : ∀ t ∈ ({p}:Finset ℕ), t.Prime := by simpa using primes_prime p hp
    have hf : ∀ t ∈ ({p}:Finset ℕ), ∀ n, plain (t*n) = rot t * plain n := by
      intro t ht n
      exact hs t (hh t ht) (by rw [mem_singleton.mp ht]; exact (mem_primes.mp hp).1.2.le) n
    rw [← ip_mark hh ha hf]
    simp only [f,singleton_mark (primes_prime _ hp)]
  let S := (show (Function.support a).Finite from ha).toFinset
  have eq (g : Word) : (ip g a).re = ∑ n ∈ S, (g n * conj (a n) / (n:ℂ)).re := by
    rw [ip,tsum_eq_sum (s:=S) (fun n hn => ?_),Complex.re_sum]
    have he : a n = 0 := by simpa [S] using hn
    simp [he]
  rw [expect_eq_sum_div_card, ← sum_congr (s₂ := primes H) rfl
    (fun p hp => congrArg Complex.re (he p hp)),eq]
  simp_rw [eq]
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun n _ => ?_
  simp only [weighted, markMean, expect_eq_sum_div_card, f,plain,
    Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.div_natCast_re,
    zero_mul,mul_zero,sub_zero,add_zero]
  simp only [div_eq_mul_inv,sum_mul]
  rw [← sum_sub_distrib,sum_mul]
  refine sum_congr rfl fun p _ => ?_
  ring

theorem exit_single (hH : 0 < H) (hh : 0 < h) (hb : 2*h ≤ B) (hy : 0 < Y)
    (ha : InWindow Y 2 a) (hc : W.Aligned (B*H) 1 a) (p) (hp : p ∈ primes H) :
    (ip plain (U {p} a)).re ≤ 2 * best W plain (Y/H) h 3 := by
  obtain ⟨⟨h₁,h₂⟩,hpr⟩ := mem_primes.mp hp
  have hf : ∀ t ∈ ({p}:Finset ℕ), t.Prime := by simpa
  have hr : ∀ t ∈ ({p}:Finset ℕ), Y ≤ (t:ℝ) * (Y/H) ∧
      (t:ℝ) * (Y/H) ≤ Y * (2:ℝ)^(1:ℝ) := by
    intro t ht
    obtain rfl := (mem_singleton.mp ht).symm
    have h₁' : (H:ℝ) ≤ p := by exact_mod_cast h₁
    have h₂' : (p:ℝ) ≤ 2*H := by exact_mod_cast h₂.le
    rw [Real.rpow_one]
    constructor <;> field_simp <;> nlinarith
  have hw := ha.lower hf hr (by positivity) (by norm_num)
  have hlB : 0 < B := by omega
  have hlen : 0 < B*H := by positivity
  have hb' : ∀ t ∈ ({p}:Finset ℕ), 0 < t ∧ t*h ≤ B*H := by
    intro t ht
    rw [mem_singleton] at ht
    subst t
    exact ⟨hpr.pos,calc
      p*h ≤ 2*H*h := Nat.mul_le_mul_right h h₂.le
      _ = 2*h*H := by ring
      _ ≤ B*H := Nat.mul_le_mul_right H hb⟩

  have hlow := hc.lower_two hlen (fun p _ => weight_nonneg _ _)
    (sum_weight hf (singleton_nonempty _)) hb'
  rw [lowerAverage_band,mul_one] at hlow
  rw [show (2:ℝ)+1 = 3 by norm_num] at hw
  exact ip_le_cost_mul_best hh hw hlow

theorem exit_bound (hs : AtLength H) (hH : 0 < H) (hh : 0 < h) (hb : 2*h ≤ B) (hy : 0 < Y)
    (hp : (primes H).Nonempty) (hr : r ≤ 2) :
    best W (weighted H) Y (B*H) r ≤ 2 * best W plain (Y/H) h 3 := by
  apply best_le
  intro a ha hc
  rw [weighted_average H hs ha.finite]
  exact expect_le hp (fun p hp => exit_single hH hh hb hy (ha.mono hy hr) hc p hp)

end

def PlainDecay (u : Cut) (A : Source) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ h : ℕ, 0 < h ∧
    Across fun N Z => best A.system (@plain _ (Chowla.Signal.profile (u.sig N))) Z h 3 ≤ ε

def Change (A : Source) : Prop :=
  ∀ δ : ℝ, Small δ → ∀ B : ℕ, 2 ≤ B →
    ∀ᶠ H : ℕ in atTop, (primes H).Nonempty ∧ ∀ᶠ X : ℝ in atTop, ∀ {φ₀ : ℕ → ℂ} [_σ : Chowla.SignalOn φ₀], AtLength H →
      δ ≤ best A.system (weighted H) X H 1 →
        goal δ ≤ best A.system (weighted H) (B*X) (B*H) (target 1 δ)

theorem marked_of_plain {u : Cut} {A : Source} (h : PlainDecay u A) (hc : Change A) :
    MarkedDecay u A := by
  intro ε hε
  let δ : ℝ := min ε (1/1000)
  have hd : Small δ := ⟨by unfold δ; positivity,min_le_right ..⟩
  have hg := goal_pos δ
  obtain ⟨n,hn,hn'⟩ := h (goal δ/4) (by positivity)
  let B := 2*n
  have hb : 2 ≤ B := by unfold B; omega
  filter_upwards [hc δ hd B hb, eventually_gt_atTop 0] with H hH hH'
  have hb' : (0:ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have hh : (0:ℝ) < H := by exact_mod_cast hH'
  have ht := hn'.mul (div_pos hb' hh)
  intro a b ha hb
  filter_upwards [Across.of_eventually hH.2 a b ha hb,ht a b ha hb,
    u.finite_acts (2*H),eventually_gt_atTop 0] with N hN hT hsig hpos X hX hX'
  let _ := Chowla.Signal.profile (u.sig N)
  have hs : AtLength H := hsig
  have hx' : best A.system plain (B*X/H) n 3 ≤ goal δ/4 := by
    rw [mul_comm, mul_div_assoc,mul_comm]
    exact hT X hX hX'
  have hx : 0 < X := lt_of_lt_of_le (by positivity) hX
  by_contra! hf
  have hin := hN X hX hX' hs ((min_le_left ..).trans hf.le)
  have hle := exit_bound (W := A.system) hs hH' hn (B := B) (le_refl (2*n))
    (show 0 < (B:ℝ)*X by positivity) hH.1
    (show target 1 δ ≤ 2 by unfold target; linarith [hd.square_small])
  linarith only [hin,hle,hx',hg]

end Chowla.Wave
end
end
