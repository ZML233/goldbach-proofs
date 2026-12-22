import Mathlib
import Conjectures.Erdos.P436.C26MarkedGraph
import Conjectures.Erdos.P436.C28Prefix
import Conjectures.Erdos.P436.C31MarkedArithmetic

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

-- Chowla.Law.Deduction
noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
namespace Chowla.Law

def PrimeCount : Prop :=
  ∀ᶠ P : ℕ in atTop, (P:ℝ) ≤ 8 * Real.log P * (primes P).card

theorem correlation_eq_zero (u : Cut) (s : Finset ℕ) (hcount : PrimeCount)
    (hr : Recovery u) (hd : Detection u s) : correlation u s = 0 := by
  by_contra h
  let ε := |correlation u s| / 4
  have he : 0 < ε := div_pos (abs_pos.mpr h) (by norm_num)
  obtain ⟨K,hK,det⟩ := hd ε he
  let B := 5*(s.card:ℝ) + 18*K + 2
  have hB : 0 < B := by unfold B; positivity
  let η := ε / B
  have hη : 0 < η := div_pos he hB
  obtain ⟨a,t,ha,ht,ht',prices⟩ := eventually_prices s hη
  unfold PrimeCount at hcount
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((eventually_gt_atTop 0).and (hcount.and (prices.and (det η hη))))
  obtain ⟨P,hP,C,D,g,hC,hD,hcard,hg,hcost⟩ := hr _ (lt_min ha hη) N
  obtain ⟨hP',hcnt,hprices,hdet⟩ := hN P hP
  have hne : (primes P).Nonempty := by
    by_contra hem
    have hp : P = 0 := by simpa [not_nonempty_iff_eq_empty.mp hem] using hcnt
    exact hP'.ne' hp
  have hd' : 0 < D.card := card_pos.mpr ⟨_, hD 0 0⟩
  obtain ⟨hp,hp'⟩ := hprices hcnt D.card hd' (hcard.trans
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)))
  obtain ⟨d,W,hW,hw,hdet'⟩ := hdet C D hC hD
  have hh := bound_at_scale hP' hne hC hD hη
    (hg.weaken (pow_le_pow_left₀ (lt_min ha hη).le (min_le_right _ _) 2))
    (hcost.trans (min_le_right _ _)) ht ht' hp hp' W hW hw hK hdet'
  change |correlation u s| ≤ 2*ε + B*η at hh
  have hη' : B*η = ε := mul_div_cancel₀ _ hB.ne'
  have hε' : 4*ε = |correlation u s| := by dsimp [ε]; ring
  linarith only [hh,hη',hε',he]

theorem correlation_shift (u : Cut) (s : Finset ℕ) (a : ℕ) :
    correlation u (s.image (fun i => a+i)) = correlation u s := by
  unfold correlation
  have hi : Set.InjOn (fun i : ℕ => a+i) (s : Set ℕ) :=
    fun _ _ _ _ e => Nat.add_left_cancel e
  rw [← I_shift u 1 (u.unit_y.prod_shifts s).bdd a]
  simp only [prod_image hi, Nat.add_assoc]

theorem shifted_of_recovery_detection (u : Cut) (hcount : PrimeCount)
    (hr : Recovery u) (hd : ∀ s : Finset ℕ, 0 ∈ s → Detection u s)
    (s : Finset ℕ) (hs : s.Nonempty) : correlation u s = 0 := by
  let a := s.min' hs
  let S := s.image (fun i => i - a)
  have hz : 0 ∈ S := mem_image.mpr ⟨a, min'_mem _ _, Nat.sub_self _⟩
  have he : S.image (fun i => a+i) = s := by
    ext i
    constructor
    · intro hi
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
      rwa [Nat.add_sub_of_le (show a ≤ k from min'_le s k hk)]
    exact fun hi => mem_image.mpr ⟨i-a, mem_image.mpr ⟨i,hi,rfl⟩,
      Nat.add_sub_of_le (show a ≤ i from min'_le s i hi)⟩
  rw [← he, correlation_shift]
  exact correlation_eq_zero u S hcount hr (hd S hz)

end Chowla.Law
end
end

-- Chowla.Sieve.Endpoint
noncomputable section
noncomputable section
open Finset Filter OAI.Erdos3
open scoped BigOperators

namespace Chowla.Sieve
open Chowla.Law

variable {s : Finset ℕ} {j P : ℕ} {ε δ κ : ℝ} {C : Obs}

theorem elementary_prime_count : PrimeCount := eventually_prime_count

theorem unmarked_uniform_of_order (hs : 0 ∈ s) (hj : s.card ≤ j) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ P : ℕ in atTop,
      ∀ {C : Obs}, UnitBound C → ∀ X n,
        wordNorm j P C X n ≤ δ → |unmarked P s C X n| ≤ ε := by
  obtain ⟨δ, hδ, h⟩ := unmarked_small_of_order hs hj 8 hε
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [h, eventually_prime_count] with P hP hc
  exact fun hC => hP hc hC

theorem unmarked_uniform (hs : 0 ∈ s) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ P : ℕ in atTop,
      ∀ {C : Obs}, UnitBound C → ∀ X n,
        finiteSupportGowersNorm (max s.card 2) (Ico 0 (P : ℤ))
          (fun v => (C X (n+v.toNat) : ℂ)) ≤ δ → |unmarked P s C X n| ≤ ε :=
  unmarked_uniform_of_order hs (le_max_left _ _) hε

private lemma abs_mean_le_one {ι : Type*} (T : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ T, |f i| ≤ 1) : |𝔼 i ∈ T, f i| ≤ 1 := by
  by_cases h : T.Nonempty
  · exact (abs_expect_le T f).trans ((expect_le_expect
      (g := fun _ => (1:ℝ)) hf).trans_eq (expect_const h _))
  simp [not_nonempty_iff_eq_empty.mp h]

theorem unit_unmarked (P : ℕ) (s : Finset ℕ) (hC : UnitBound C) :
    UnitBound (unmarked P s C) := by
  intro X n
  refine abs_mean_le_one _ _ fun p hp => abs_mean_le_one _ _ fun v _ => ?_
  exact ((unit_factor hp).mul (hC.step s p v)) X n

theorem unmarked_wave_bound {J : Type*} [Fintype J] [Nonempty J]
    (hP : 0 < P) (hC : UnitBound C) (hε : 0 < ε) (hκ : 0 < κ)
    (hsmall : ∀ X n, wordNorm j P C X n ≤ δ → |unmarked P s C X n| ≤ ε)
    (W : J → Fin P → ℂ)
    (hlarge : ∀ X n, δ < wordNorm j P C X n →
      κ * P ≤ waveMax W (fun _ _ => 1) C X n) :
    ∀ X n, |unmarked P s C X n| ≤ ε + κ⁻¹/P * waveMax W (fun _ _ => 1) C X n := by
  intro X n
  rcases le_or_gt (wordNorm j P C X n) δ with h | h
  · exact (hsmall X n h).trans (le_add_of_nonneg_right
      (mul_nonneg (by positivity) (waveMax_nonneg _ _ _ _ _)))
  · apply (unit_unmarked P s hC X n).trans
    apply le_add_of_nonneg_of_le hε.le
    calc
      (1:ℝ) = κ⁻¹/P * (κ * P) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (hlarge X n h) (by positivity)

def WaveDetection (u : Cut) (j : ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ κ : ℝ, 0 < κ ∧
    ∀ η : ℝ, 0 < η → ∀ᶠ P : ℕ in atTop,
      ∀ (C : Obs) (D : Finset (Fin P → ℝ)), UnitBound C → Slides P C D →
        ∃ (d : ℕ) (W : Fin (d+1) → Fin P → ℂ),
          (∀ i m, ‖W i m‖ ≤ 1) ∧
          I u (2*P) (waveMax W (markMean P) u.y) ≤ η * P^2 ∧
          ∀ X n, δ < wordNorm j P C X n → κ * P ≤ waveMax W (fun _ _ => 1) C X n

theorem detection_of_waves {u : Cut} (hs : 0 ∈ s) (hj : s.card ≤ j)
    (hw : WaveDetection u j) : Detection u s := by
  intro ε hε
  obtain ⟨δ, hδ, hsmall⟩ := unmarked_uniform_of_order hs hj hε
  obtain ⟨κ, hκ, h⟩ := hw δ hδ
  refine ⟨κ⁻¹, inv_pos.mpr hκ, fun η hη => ?_⟩
  filter_upwards [eventually_gt_atTop 0, hsmall, h η hη] with P hP hlow hhigh
  intro C D hC hD
  obtain ⟨d, W, hW, hI, hlarge⟩ := hhigh C D hC hD
  exact ⟨d, W, hW, hI, unmarked_wave_bound hP hC hε hκ (hlow hC) W hlarge⟩

theorem shifted_of_recovery_waves (u : Cut) (hr : Recovery u)
    (hw : ∀ j : ℕ, 2 ≤ j → WaveDetection u j) :
    ∀ s : Finset ℕ, s.Nonempty → correlation u s = 0 :=
  shifted_of_recovery_detection u elementary_prime_count hr fun s hs =>
    detection_of_waves hs (le_max_left s.card 2) (hw _ (le_max_right _ _))

end Chowla.Sieve
end
end

-- Chowla.Sieve.Selection
noncomputable section
noncomputable section
open Finset Filter OAI.Erdos3
open scoped BigOperators

namespace Chowla.Sieve
open Chowla.Law

variable {s : Finset ℕ} {P j : ℕ} {u : Cut} {δ κ : ℝ} {C : Obs}
  {D : Finset (Fin P → ℝ)} {Good : (ℤ → ℂ) → Prop}

def sampleWave (P : ℕ) (U : ℤ → ℂ) (i : Fin P) : ℂ := star (U i.val)

theorem finiteCorrelation_word (P : ℕ) (C : Obs) (X n : ℕ) (U : ℤ → ℂ) :
    finiteCorrelation (Ico 0 (P : ℤ)) (fun x => (C X (n+x.toNat) : ℂ)) U =
      waveSum (sampleWave P U) (word P C X n) / (P:ℂ) := by
  rw [finiteCorrelation, expect_eq_sum_div_card]
  have hcard : (Ico 0 (P : ℤ)).card = P := by simp [Int.card_Ico]
  rw [hcard]
  congr 1
  symm
  unfold waveSum
  refine sum_bij (fun i _ => (i.val : ℤ)) ?_ ?_ ?_ ?_
  · intro i _
    exact mem_Ico.mpr ⟨by omega, by omega⟩
  · intro i _ i' _ he
    exact Fin.ext (by omega)
  · intro x hx
    obtain ⟨hl, hh⟩ := mem_Ico.mp hx
    exact ⟨⟨x.toNat, by omega⟩, mem_univ _, by simpa only using Int.toNat_of_nonneg hl⟩
  · intro i _
    simp [word, sampleWave]

def InverseOn (j P : ℕ) (δ κ : ℝ) (Good : (ℤ → ℂ) → Prop) : Prop :=
  ∀ f : ℤ → ℂ, (∀ x ∈ Ico 0 (P : ℤ), ‖f x‖ ≤ 1) →
    δ < finiteSupportGowersNorm j (Ico 0 (P : ℤ)) f →
      ∃ U, Good U ∧ κ ≤ ‖finiteCorrelation (Ico 0 (P : ℤ)) f U‖

def MarkedTests (u : Cut) (Good : (ℤ → ℂ) → Prop) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ P : ℕ in atTop,
    ∀ (d : ℕ) (U : Fin (d+1) → ℤ → ℂ), (∀ i, Good (U i)) →
      I u (2*P) (waveMax (fun i => sampleWave P (U i)) (markMean P)
        u.y) ≤ η * P^2

theorem select_inverse_waves (hP : 0 < P) (hC : UnitBound C) (hD : Slides P C D)
    (hbase : ∃ U, Good U) (hinv : InverseOn j P δ κ Good) :
    ∃ U : Fin (D.card+1) → ℤ → ℂ, (∀ i, Good (U i)) ∧
      ∀ X n, δ < wordNorm j P C X n →
        κ * P ≤ waveMax (fun i => sampleWave P (U i)) (fun _ _ => 1) C X n := by
  classical
  obtain ⟨U₀, h₀⟩ := hbase
  have each (v : D) : ∃ U, Good U ∧
      (∀ X n, word P C X n = v.val → δ < wordNorm j P C X n →
        κ * P ≤ ‖waveSum (sampleWave P U) v.val‖) := by
    by_cases hv : ∃ X n, word P C X n = v.val ∧ δ < wordNorm j P C X n
    · obtain ⟨X, n, heq, hlarge⟩ := hv
      let f (x : ℤ) := (C X (n+x.toNat) : ℂ)
      have hf : ∀ x ∈ Ico 0 (P : ℤ), ‖f x‖ ≤ 1 := by
        intro x _
        rw [show f x = (C X (n+x.toNat) : ℂ) from rfl, Complex.norm_real, Real.norm_eq_abs]
        exact hC _ _
      obtain ⟨U, hU, hu⟩ := hinv f hf hlarge
      refine ⟨U, hU, fun _ _ _ _ => ?_⟩
      unfold f at hu
      rw [finiteCorrelation_word, heq, norm_div, Complex.norm_natCast] at hu
      exact (le_div_iff₀ (Nat.cast_pos.mpr hP)).mp hu
    · exact ⟨U₀, h₀, fun X n heq hh => False.elim (hv ⟨X, n, heq, hh⟩)⟩
  choose U hU hu using each
  let V : Fin (D.card+1) → ℤ → ℂ := Fin.cons U₀ fun i => U (D.equivFin.symm i)
  refine ⟨V, ?_, ?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact h₀
    | succ i => exact hU _
  intro X n hw
  let v : D := ⟨word P C X n, hD X n⟩
  have h := norm_waveSum_le_waveMax (fun i => sampleWave P (V i))
    (fun _ _ => 1) C X n (D.equivFin v).succ
  simp only [V, Fin.cons_succ, Equiv.symm_apply_apply, one_mul] at h
  exact (hu v X n rfl hw).trans h

theorem waveDetection_of_inverse
    (hall : ∀ δ : ℝ, 0 < δ → ∃ (κ : ℝ) (Good : (ℤ → ℂ) → Prop),
      0 < κ ∧ (∃ U, Good U) ∧ (∀ U, Good U → ∀ x, ‖U x‖ ≤ 1) ∧
      (∀ᶠ P : ℕ in atTop, InverseOn j P δ κ Good) ∧ MarkedTests u Good) :
    WaveDetection u j := by
  intro δ hδ
  obtain ⟨κ, G, hκ, hbase, hb, hinv, hm⟩ := hall δ hδ
  refine ⟨κ, hκ, fun η hη => ?_⟩
  filter_upwards [eventually_gt_atTop 0, hinv, hm η hη] with P hP hI hM
  intro C D hC hD
  obtain ⟨U, hU, hlarge⟩ := select_inverse_waves hP hC hD hbase hI
  refine ⟨D.card, fun i => sampleWave P (U i), ?_, hM D.card U hU, hlarge⟩
  intro i m
  simpa only [sampleWave, norm_star] using hb _ (hU i) (m.val : ℤ)

end Chowla.Sieve
end
end

-- Chowla.Projection.Residue
noncomputable section
open Finset
namespace Chowla.Law

variable {u : Cut} {f : ℕ → Obs} {g : Obs} {v : ℝ}

private theorem sum_square (hf : ∀ j, UnitBound (f j))
    (ho : ∀ i j, i ≠ j → I u 1 (fun X n => f i X n * f j X n) = 0) (D : ℕ) :
    I u 1 (fun X n => (∑ j ∈ range D, f j X n)^2) ≤ D := by
  let A := fun i j X n => f i X n * f j X n
  let B := fun i X n => ∑ j ∈ range D, A i j X n
  have hA (i j : ℕ) (_ : j ∈ range D) : Bdd (A i j) := (hf i).bdd.mul (hf j).bdd
  have hB (i : ℕ) (_ : i ∈ range D) : Bdd (B i) := bdd_sum _ _ (hA i)
  have e : (fun X n => (∑ j ∈ range D, f j X n)^2) =
      (fun X n => ∑ i ∈ range D, B i X n) := by
    funext X n
    simp only [sq,B,A,sum_mul_sum]
  rw [e,I_sum u _ _ _ hB]
  refine (sum_le_sum (g := fun _ => (1:ℝ)) (fun i hi => ?_)).trans (by simp)
  unfold B
  rw [I_sum _ _ _ _ (hA i),sum_eq_single_of_mem i hi (fun j _ h => ho i j h.symm)]
  refine (le_abs_self _).trans ((I_abs_bound u _ (C := 1) ?_).trans (by simp))
  intro X n
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hf i X n)).trans (hf i X n)

theorem orthogonal_constant (hf : ∀ j, UnitBound (f j))
    (ho : ∀ i j, i ≠ j → I u 1 (fun X n => f i X n * f j X n) = 0)
    (hg : UnitBound g) (he : ∀ j, I u 1 (fun X n => g X n * f j X n) = v) :
    v = 0 := by
  by_contra hv
  have hv' : 0 < v^2 := sq_pos_of_ne_zero hv
  obtain ⟨D,hD⟩ := exists_nat_gt (1/v^2)
  have hD' : 0 < (D:ℝ) := lt_trans (by positivity) hD
  let S := fun X n => ∑ j ∈ range D, f j X n
  have hS : Bdd S := bdd_sum _ _ (fun i _ => (hf i).bdd)
  have h := I_sq_le u 1 (hg.bdd.mul hS)
  rw [Nat.cast_one,one_mul] at h
  have h₁ := I_mono u 1 (hg.bdd.mul hS).sq hS.sq fun X n => by
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (by
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) (hg X n))
  have e : I u 1 (fun X n => g X n * S X n) = D * v := by
    unfold S
    simp only [mul_sum]
    rw [I_sum u 1 _ (fun j X n => g X n * f j X n)
      (fun j _ => hg.bdd.mul (hf j).bdd)]
    simp only [he,sum_const,card_range,nsmul_eq_mul]
  rw [e,mul_pow] at h
  have ht := h.trans (h₁.trans (sum_square hf ho D))
  nlinarith only [ht,mul_lt_mul_of_pos_left ((div_lt_iff₀ hv').mp hD) hD']

private def rows (s : Finset ℕ) (D i : ℕ) := s.image (fun j => i*D+j)

private lemma rows_disjoint {s : Finset ℕ} {D i j : ℕ} (hD : s.sup id < D) (he : i ≠ j) :
    Disjoint (rows s D i) (rows s D j) := by
  have h (k : ℕ) (hk : k ∈ s) : k < D := lt_of_le_of_lt (le_sup (f := id) hk) hD
  refine disjoint_left.mpr fun v hv hw => ?_
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
  obtain ⟨b,hb,e⟩ := mem_image.mp hw
  rcases lt_or_gt_of_ne he with hij|hji
  · have hx := Nat.mul_le_mul_right D hij
    rw [Nat.succ_mul] at hx
    have := h a ha
    omega
  · have hx := Nat.mul_le_mul_right D hji
    rw [Nat.succ_mul] at hx
    have := h b hb
    omega

theorem periodic_moment (u : Cut) (hc : ∀ s : Finset ℕ, s.Nonempty → correlation u s = 0)
    (s : Finset ℕ) (hs : s.Nonempty) (hg : UnitBound g)
    {P : ℕ} (hp : 0 < P) (hper : ∀ X n i, g X (n+i*P) = g X n) :
    I u 1 (fun X n => g X n * ∏ j ∈ s, u.y X (n+j)) = 0 := by
  let D := (s.sup id + 1)*P
  have hD : s.sup id < D := (Nat.le_mul_of_pos_right _ hp)
  let f := fun i X n => ∏ j ∈ rows s D i, u.y X (n+j)
  refine orthogonal_constant (u := u) (f := f) (fun i => u.unit_y.prod_shifts _) ?_ hg ?_
  · intro i j he
    have hn : (rows s D i ∪ rows s D j).Nonempty := (hs.image _).mono subset_union_left
    have h := hc _ hn
    simpa only [correlation,prod_union (rows_disjoint hD he),f] using h
  intro i
  have h := I_shift u 1 (hg.bdd.mul (u.unit_y.prod_shifts s).bdd) (i*D)
  have hi : Set.InjOn (fun j => i*D+j) (s : Set ℕ) :=
    fun _ _ _ _ e => Nat.add_left_cancel e
  refine Eq.trans ?_ h
  congr 1
  funext X n
  have he : g X (n+i*D) = g X n := by unfold D; rw [← mul_assoc,hper]
  simp only [he,f,rows,prod_image hi,Nat.add_assoc]

end Chowla.Law
end

-- Chowla.Direct.Inverse
/-! # The intrinsic inverse theorem as a witness on a zero-based interval -/

noncomputable section

open OAI.Erdos3 Real
open scoped TensorProduct

namespace Chowla.Direct

local instance instNativeSampleCorrelationLieInverse {σ X : Type*} {w : σ → ℕ} {s : ℕ} {p : ℝ} {S : Finset X}
    {a : X → σ → ℤ} {f : X → ℂ} (B : NativeSampleCorrelation w s p S a f) :
    LieRing B.L := B.lie

local instance instNativeSampleCorrelationAlgebraInverse {σ X : Type*} {w : σ → ℕ} {s : ℕ} {p : ℝ} {S : Finset X}
    {a : X → σ → ℤ} {f : X → ℂ} (B : NativeSampleCorrelation w s p S a f) :
    LieAlgebra ℚ B.L := B.algebra

local instance instNativeSampleCorrelationTopologyInverse {σ X : Type*} {w : σ → ℕ} {s : ℕ} {p : ℝ} {S : Finset X}
    {a : X → σ → ℤ} {f : X → ℂ} (B : NativeSampleCorrelation w s p S a f) :
    TopologicalSpace (ℝ ⊗[ℚ] B.L) := B.topology

local instance instNativeSampleCorrelationTopologicaladdInverse {σ X : Type*} {w : σ → ℕ} {s : ℕ} {p : ℝ} {S : Finset X}
    {a : X → σ → ℤ} {f : X → ℂ} (B : NativeSampleCorrelation w s p S a f) :
    IsTopologicalAddGroup (ℝ ⊗[ℚ] B.L) := B.topologicalAdd

local instance instNativeSampleCorrelationContinuoussmulInverse {σ X : Type*} {w : σ → ℕ} {s : ℕ} {p : ℝ} {S : Finset X}
    {a : X → σ → ℤ} {f : X → ℂ} (B : NativeSampleCorrelation w s p S a f) :
    ContinuousSMul ℝ (ℝ ⊗[ℚ] B.L) := B.continuousSMul

local instance instNativeSampleCorrelationHausdorffInverse {σ X : Type*} {w : σ → ℕ} {s : ℕ} {p : ℝ} {S : Finset X}
    {a : X → σ → ℤ} {f : X → ℂ} (B : NativeSampleCorrelation w s p S a f) :
    T2Space (ℝ ⊗[ℚ] B.L) := B.hausdorff

/-- The complexity budget for every detected test is the same as the
exponent in its correlation lower bound. -/
theorem exists_intrinsic_inverse (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 2 ≤ p → ∀ M : ℕ, 0 < M →
      Sieve.InverseOn (s + 1) M (exp (-p)) (exp (-((p + C)^C)))
        (NativeWord s ((p + C)^C)) := by
  obtain ⟨C,hC,hinv⟩ := exists_intrinsic_integer_interval_inverse s hs
  refine ⟨C,hC,?_⟩
  intro p hp M hM f hf hG
  let : NeZero M := ⟨hM.ne'⟩
  have h := hinv 0 M hp f
  rw [zero_add] at h
  obtain ⟨V,hV⟩ := h hf hG.le
  let D : Geometry s V.dim := { L := V.L, model := V.model }
  exact ⟨fun x => V.test.eval (fun _ => x),
    ⟨V.dim,D,V.test,V.complexity,hV,rfl⟩, V.correlation⟩

end Chowla.Direct
end

-- Chowla.Direct.Rows
/-! # From a mean of local words to the Gowers powers on rows -/

noncomputable section

open Finset OAI.Erdos3
open Chowla.Extract Chowla.Reverse
open scoped BigOperators

namespace Chowla.Direct

variable {s N M P j : ℕ} {B : ℤ → ℂ} {C : ℕ → ℤ → ℂ} {δ τ : ℝ} {T : Finset ℕ}

theorem window_expect (K : ℕ) (F : ℤ → ℂ) :
    (𝔼 x ∈ window K, F x) = 𝔼 y ∈ range K, F (y : ℤ) := by
  have he : window K = (range K).image (fun y : ℕ => (y : ℤ)) := by
    ext x
    rw [mem_Ico, mem_image]
    constructor
    · intro h
      exact ⟨x.toNat, mem_range.mpr (by omega), Int.toNat_of_nonneg h.1⟩
    · rintro ⟨y, hy, rfl⟩
      have := mem_range.mp hy
      omega
  rw [he, expect_image (show Set.InjOn (fun y : ℕ => (y : ℤ)) (range K) from
    fun _ _ _ _ h => Int.ofNat_injective h)]

/-- Exact normalization of the padded row expansion. -/
theorem split_correlation (hB : Supported N B) (hj : 0 < j) (hcover : N ≤ j * M)
    (U : ℤ → ℂ) :
    finiteCorrelation (window N) B U =
      ((j : ℂ) * M / N) * (𝔼 b ∈ range j, finiteCorrelation (window M)
        (fun y => B ((b : ℤ) + j * y)) (fun y => U ((b : ℤ) + j * y))) := by
  let F (x : ℕ) := B x * star (U x)
  have hF (x : ℕ) (hx : N ≤ x) : F x = 0 := by
    have hn : (x : ℤ) ∉ window N := fun h => by
      have := (mem_Ico.mp h).2
      omega
    rw [show F x = B x * star (U x) from rfl, hB x hn, zero_mul]
  rw [finiteCorrelation, window_expect, split_starts hj hcover F hF]
  refine congrArg (_ * ·) (expect_congr rfl fun b _ => ?_)
  rw [finiteCorrelation, window_expect]
  simp only [F, Nat.cast_add, Nat.cast_mul]

/-- A detector on each row yields a large mean of the row powers.
The padded length M need only cover every row and overcount the full
interval by a factor of at most two. -/
theorem rows_of_detects (hB : Supported N B) (hN : 0 < N) (hT : T.Nonempty)
    (hj : ∀ j ∈ T, 0 < j ∧ N ≤ j * M ∧ j * M ≤ 2 * N)
    (hτ : 0 ≤ τ)
    (hd : ∀ j ∈ T, ∀ b ∈ range j, Detects s M δ τ
      (fun y => B ((b : ℤ) + j * y)) (fun y => C j ((b : ℤ) + j * y)))
    (hc : 4 * δ ≤ ‖finiteCorrelation (window N) B (fun x => 𝔼 j ∈ T, C j x)‖) :
    τ ^ (2 ^ s) * δ ≤ rows s M T B := by
  let α := τ ^ (2 ^ s)
  have hα : 0 ≤ α := pow_nonneg hτ _
  have hu (j) (h : j ∈ T) :
      α * ‖finiteCorrelation (window N) B (C j)‖ ≤
      2 * (α * δ + 𝔼 b ∈ range j, rowNorm s M B j b ^ (2 ^ s)) := by
    obtain ⟨hpos, hlo, hhi⟩ := hj j h
    have hfac : ‖(j : ℂ) * M / N‖ ≤ 2 := by
      rw [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast, Complex.norm_natCast,
        div_le_iff₀ (Nat.cast_pos.mpr hN)]
      exact_mod_cast hhi
    rw [split_correlation hB hpos hlo, norm_mul, mul_left_comm]
    apply mul_le_mul hfac _ (by positivity) (by norm_num)
    apply (mul_le_mul_of_nonneg_left (RCLike.norm_expect_le (K := ℂ)) hα).trans
    have hdj := hd j h
    unfold Detects at hdj
    have hr := expect_le_expect hdj
    rw [← mul_expect, expect_add_distrib, expect_const
      (show (range j).Nonempty from ⟨0, mem_range.mpr hpos⟩)] at hr
    exact hr
  rw [mean_corr] at hc
  have hmean := mul_le_mul_of_nonneg_left (hc.trans (RCLike.norm_expect_le (K := ℂ))) hα
  rw [mul_expect] at hmean
  have hh := hmean.trans (expect_le_expect hu)
  rw [← mul_expect, expect_add_distrib, expect_const hT] at hh
  change α * δ ≤ 𝔼 j ∈ T, 𝔼 b ∈ range j, rowNorm s M B j b ^ (2 ^ s)
  linarith only [hh]

/-- Transfer from closed mixtures of local words. A witness may be
chosen separately on each progression and only needs to agree where
the row of B is nonzero. -/
theorem rows_of_direct_hull {S : Set (ℤ → ℂ)}
    (hs : 0 < s) (hP : 0 < P) (hM : 0 < M) (hN : N = P * M)
    (hT : T.Nonempty) (hj : ∀ j ∈ T, P ≤ j ∧ j < 2 * P)
    (hB : Supported N B) (hBu : ∀ x, ‖B x‖ ≤ 1) (hδ : 0 ≤ δ) (hτ : 0 ≤ τ)
    (hS : ∀ V ∈ S, ∀ x ∈ window M, ‖V x‖ ≤ 1)
    (hd : ∀ V ∈ S, ∀ F : ℤ → ℂ, (∀ x ∈ window M, ‖F x‖ ≤ 1) →
      δ ≤ ‖finiteCorrelation (window M) F V‖ →
      τ ≤ finiteSupportGowersNorm s (window M) F)
    (hC : ∀ j ∈ T, ∀ b ∈ range j, ∃ V ∈ closedConvexHull ℝ S, ∀ x ∈ window M,
      B ((b : ℤ) + j * x) ≠ 0 → V x = C j ((b : ℤ) + j * x))
    (hc : 4 * δ ≤ ‖finiteCorrelation (window N) B (fun x => 𝔼 j ∈ T, C j x)‖) :
    τ ^ (2 ^ s) * δ ≤ rows s M T B := by
  have hj' (j) (h : j ∈ T) : 0 < j ∧ N ≤ j * M ∧ j * M ≤ 2 * N := by
    obtain ⟨hlo, hhi⟩ := hj j h
    rw [hN, ← mul_assoc]
    exact ⟨hP.trans_le hlo, Nat.mul_le_mul_right M hlo, Nat.mul_le_mul_right M hhi.le⟩
  refine rows_of_detects hB (hN.symm ▸ Nat.mul_pos hP hM) hT hj' hτ ?_ hc
  intro j h b hb
  exact detects_of_direct_hull hs hM hδ hτ (fun _ _ => hBu _) hS
    (fun V hV => hd V hV _ (fun _ _ => hBu _)) (hC j h b hb)

end Chowla.Direct
end

-- Chowla.MarkedArithmetic.Criteria
noncomputable section
noncomputable section
open Finset
namespace Chowla.MarkedArithmetic

open Real

variable {T i n M k d C : ℕ} {P U H N L p B : ℝ}

/-- Arithmetic bounds suffice with the short cyclic group of size 2*M. -/
theorem Envelope.feasible (e : Envelope T i n P U H N L p)
    (hc : 2 ≤ C) (hb : 0 ≤ B)
    (hM : P ≤ M) (hm : (M:ℝ) ≤ exp L)
    (hP : exp (5*(↑(2^(d+1):ℕ):ℝ)*((p+C)^C+B)) ≤ P)
    (hT : 2^(d+1)+k ≤ T) (hk : 4*(↑(2^(d+1):ℕ):ℝ)*((p+C)^C+B) ≤ p*k) :
    Feasible d C i (2^(d+1)*i) M (2*M) n k p B P U H N L := by
  let q := (p+C)^C+B
  let R : ℕ := 2^(d+1)
  have hq : p ≤ q := by
    have hp : 1 ≤ p+C := by linarith only [e.big, Nat.cast_nonneg C (α:=ℝ)]
    exact ((le_add_of_nonneg_right (Nat.cast_nonneg C)).trans
      (le_self_pow₀ hp (by omega : C ≠ 0))).trans (le_add_of_nonneg_right hb)
  have hpp : 8 ≤ p := by linarith only [e.big]
  have hR : 2 ≤ R := by
    unfold R
    rw [pow_succ]
    have : 1 ≤ 2^d := Nat.one_le_two_pow
    omega
  have hk' : R ≤ k := by
    have he : (R:ℝ)*p ≤ R*q := mul_le_mul_of_nonneg_left hq (by positivity)
    have hz : 0 ≤ (R:ℝ)*p := mul_nonneg (by positivity) (by linarith)
    have hk0 : 4*(R:ℝ)*q ≤ p*k := hk
    have hrk : (R:ℝ) ≤ k := le_of_mul_le_mul_left
      (by linarith only [he,hz,hk0]) (by linarith only [hpp] : 0 < p)
    exact_mod_cast hrk
  have h1 : 1 ≤ M := by exact_mod_cast e.PP.trans hM
  have h2 : (2:ℝ) ≤ exp q := by linarith only [hpp,hq,add_one_le_exp q]
  have hs : Scales M (2*M) R k p q :=
    ⟨hpp,hq,by omega,hk,by omega,by
      push_cast
      linarith only [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg M)]⟩
  refine ⟨le_rfl,le_rfl,e.LL,hm,hs,e.second (by omega), e.high hT hR hk',?_⟩
  have hv := e.cube (show R ≤ T by omega) (show 1 ≤ R by omega) hq hP
    (hM.trans (Nat.cast_le.mpr (show M ≤ 2*M by omega)))
  rw [show (R:ℝ) = (2:ℝ)^(d+1) by simp [R]] at hv
  simpa only [R,q,powerCost,cubeCost,Nat.cast_pow,Nat.cast_ofNat] using! hv

end Chowla.MarkedArithmetic
end
end

-- Chowla.MarkedArithmetic.Translate
noncomputable section
noncomputable section
open Finset
namespace Chowla.MarkedArithmetic

open OAI.Erdos3 Real Chowla.Levels
open scoped BigOperators

def AllowedOn (d c M : ℕ) (p B : ℝ) (x : ℕ) (f : ℕ → ℂ) : Prop :=
  ∃ g, Allowed d c M p B g ∧ ∀ i ∈ range M, g i = star (f (x+i))

lemma allowed_zero (d c M : ℕ) {p B : ℝ} (_hp : 0 ≤ p) (_hB : 0 ≤ B) (x : ℕ) :
    AllowedOn d c M p B x (fun _ => 0) := by
  refine ⟨fun _ => 0,⟨fun _ => 0,?_,fun _ => by simp,1,inferInstance,fun _ => 0,
    fun _ => by simp, ?_,0,0,le_rfl,Nat.zero_le _,?_⟩,fun _ _ => by simp⟩
  · intro N _ f hf hl
    simp [finiteCorrelation] at hl
    exact ((exp_pos _).not_ge hl).elim
  · simp
    positivity
  · simp

lemma allowed_one (M : ℕ) {p : ℝ} (_hp : 0 ≤ p) (x : ℕ) :
    AllowedOn 1 1 M p 0 x (fun _ => 1) := by
  refine ⟨finiteIndicator (Ico 0 (M:ℤ)),⟨fun _ => 1,?_,fun _ => by simp,1,inferInstance,
    fun _ => 1,fun _ => by simp,?_,0,M,Nat.zero_le _,le_rfl,?_⟩,?_⟩
  · intro N _ f hf hl
    have hh : exp (-((p+8+(↑(1:ℕ):ℝ))^1)) ≤ exp (-(p+8)) := by
      rw [exp_le_exp,pow_one,Nat.cast_one]
      linarith
    simp only [finiteCorrelation,star_one,mul_one] at hl
    exact hh.trans (hl.trans (norm_expect_le_gowersNorm _ _))
  · simp
  · simp
  · intro i hi
    have hi' : (i:ℤ) ∈ Ico 0 (M:ℤ) :=
      mem_Ico.mpr ⟨by omega,by exact_mod_cast mem_range.mp hi⟩
    simp [finiteIndicator,hi']

lemma sum_Ico_nat (M : ℕ) (w : ℤ → ℂ) :
    (∑ x ∈ Ico 0 (M:ℤ), w x) = ∑ i ∈ range M, w i := by
  symm
  apply sum_bij (fun (i : ℕ) _ => (i:ℤ))
  · intro i hi
    exact mem_Ico.mpr ⟨by omega,by exact_mod_cast mem_range.mp hi⟩
  · intro i _ j _ e
    exact_mod_cast e
  · intro x hx
    obtain ⟨hx₁,hx₂⟩ := mem_Ico.mp hx
    exact ⟨x.toNat,mem_range.mpr (by omega),by omega⟩
  · exact fun _ _ => rfl

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → Finset ℕ}

lemma corr_eq (A : ι → Finset ℕ) (x M : ℕ) (f : ℕ → ℂ) (g : ℤ → ℂ)
    (he : ∀ i ∈ range M, g i = star (f (x+i))) :
    (M:ℝ)*corr M (v A x) g =
      ‖∑ i ∈ range M, ((ρ A (↑(x+i):ℤ)-1:ℝ):ℂ)*f (x+i)‖ := by
  have hsize : #(Ico 0 (M:ℤ)) = M := by simp
  unfold corr finiteCorrelation
  rw [← show ‖(M:ℂ)‖ = M by simp,← norm_mul,
    ← show (↑(#(Ico 0 (M:ℤ))):ℂ) = M by rw [hsize], card_mul_expect,sum_Ico_nat]
  apply congrArg norm
  apply sum_congr rfl
  intro i hi
  simp only [he i hi,star_star,v,centered,Nat.cast_add]

end Chowla.MarkedArithmetic
end
end

-- Chowla.MarkedArithmetic.Windows
noncomputable section
noncomputable section
open Finset
namespace Chowla.MarkedArithmetic

open OAI.Erdos3 Real Chowla.Levels

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → Finset ℕ}
variable {P U H N Y Z : ℝ} {S T : Finset ℕ}

theorem Data.windows (h : Data A P U H N) (d : ℕ) (hd : 1 ≤ d) (c : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {K M D n k : ℕ} [NeZero M] [NeZero D] {p B L : ℝ},
      Feasible d C (Fintype.card ι) K M D n k p B P U H N L →
      ∀ (a : ℕ) (f : ℕ → ℕ → ℂ), (∀ x ∈ Ico a (a+n), AllowedOn d c M p B x (f x)) →
      (∑ x ∈ Ico a (a+n), ‖∑ i ∈ range M, ((ρ A (↑(x+i):ℤ)-1:ℝ):ℂ)*f x (x+i)‖)
        ≤ 5*n*M*exp (-p/16) := by
  obtain ⟨C,hC,hdet⟩ := h.direct d hd c
  refine ⟨C,hC,?_⟩
  intro K M D n k _ _ p B L hF a f hf
  have hs (j : ℕ) (hj : j ∈ range n) := hf (a+j)
    (mem_Ico.mpr ⟨by omega, Nat.add_lt_add_left (mem_range.mp hj) _⟩)
  unfold AllowedOn at hs
  choose! g hg he using hs
  have hsum := hdet hF a g hg
  rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]
  calc
    _ = (M:ℝ) * ∑ j ∈ range n, corr M (v A (a+j)) (g j) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      rw [← Int.natCast_add]
      exact (corr_eq _ _ _ _ _ (he j hj)).symm
    _ ≤ M * (5*n*exp (-p/16)) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

theorem BandBounds.window_nu (h : BandBounds S P Y H) (j d : ℕ) (hd : 1 ≤ d) (c : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {K M D n k : ℕ} [NeZero M] [NeZero D] {p B L : ℝ},
      Feasible d C j K M D n k p B P 2 H (2*Y) L →
      ∀ (a : ℕ) (f : ℕ → ℕ → ℂ), (∀ x ∈ Ico a (a+n), AllowedOn d c M p B x (f x)) →
      (∑ x ∈ Ico a (a+n), ‖∑ i ∈ range M, ((Band.ν S j (x+i)-1:ℝ):ℂ)*f x (x+i)‖)
        ≤ 5*n*M*exp (-p/16) := by
  simpa only [Fintype.card_fin,ρ_repeat] using! (h.repeat j).windows d hd c

theorem BandBounds.window_joint (h : BandBounds S P Y H)
    (hT : BandBounds T P Z H) (hyz : Y ≤ Z) (hd : Disjoint S T) (j : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {K M D n k : ℕ} [NeZero M] [NeZero D] {p L : ℝ},
      Feasible 1 C (j+1) K M D n k p 0 P 2 H (2*Z) L →
      ∀ a : ℕ, (∑ x ∈ Ico a (a+n),
        |∑ i ∈ range M, (Band.ν S j (x+i)*Band.mark T (x+i)-1)|)
        ≤ 5*n*M*exp (-p/16) := by
  obtain ⟨C,hC,hdet⟩ := (h.pair hT hyz j 1).windows 1 le_rfl 1
  refine ⟨C,hC,?_⟩
  intro K M D n k _ _ p L hF a
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at hdet
  have hh := hdet hF a (fun _ _ => 1) (fun x _ => allowed_one M hF.sizes.p_pos.le x)
  simpa only [ρ_joint h.prime hT.prime hd,mul_one,← Complex.ofReal_sum,
    Complex.norm_real,Real.norm_eq_abs] using! hh

end Chowla.MarkedArithmetic
end
end

-- Chowla.MarkedArithmetic.Application
noncomputable section
noncomputable section
open Finset
namespace Chowla.MarkedArithmetic

open Real Chowla.Levels

variable {i n M d C : ℕ} {P U H N L r p B : ℝ}

/-- In the original range the caller may use D=2*M and this automatic
choice of higher moment. -/
theorem Range.feasible (w : Range i n P U H N L r)
    (ht : Tests (2^(d+1)) C p B r)
    (hP : exp (exp r/r) ≤ P) (hpM : P ≤ M) (hm : (M:ℝ) ≤ exp L) :
    Feasible d C i (2^(d+1)*i) M (2*M) n (highOrder (2^(d+1)) C p B) p B P U H N L := by
  exact (w.test_envelope ht).feasible ht.exponent ht.period hpM hm
    ((exp_le_exp.mpr ht.power_bound).trans hP) le_rfl ht.high

variable {S T : Finset ℕ} {Y Z : ℝ}

theorem BandBounds.slide_nu (h : BandBounds S P Y H) (j d : ℕ) (hd : 1 ≤ d) (c : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {M n : ℕ} {p B L r : ℝ},
      Range j n P 2 H (2*Y) L r → Tests (2^(d+1)) C p B r →
      exp (exp r/r) ≤ P → P ≤ M → (M:ℝ) ≤ exp L →
      ∀ (a : ℕ) (f : ℕ → ℕ → ℂ), (∀ x ∈ Ico a (a+n), AllowedOn d c M p B x (f x)) →
      (∑ x ∈ Ico a (a+n), ‖∑ i ∈ range M, ((Band.ν S j (x+i)-1:ℝ):ℂ)*f x (x+i)‖)
        ≤ 5*n*M*exp (-p/16) := by
  obtain ⟨C,hC,hdet⟩ := h.window_nu j d hd c
  refine ⟨C,hC,?_⟩
  intro M n p B L r w ht hP hpM hm a f hf
  have hM : 0 < M := Nat.cast_pos.mp (zero_lt_one.trans_le (w.pmin.trans hpM))
  let _ : NeZero M := ⟨hM.ne'⟩
  exact hdet (w.feasible ht hP hpM hm) a f hf

theorem BandBounds.slide_joint (h : BandBounds S P Y H)
    (hT : BandBounds T P Z H) (hyz : Y ≤ Z) (hd : Disjoint S T) (j : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {M n : ℕ} {p L r : ℝ},
      Range (j+1) n P 2 H (2*Z) L r → Tests 4 C p 0 r →
      exp (exp r/r) ≤ P → P ≤ M → (M:ℝ) ≤ exp L →
      ∀ a : ℕ, (∑ x ∈ Ico a (a+n), |∑ i ∈ range M,
        (Band.ν S j (x+i)*Band.mark T (x+i)-1)|)
        ≤ 5*n*M*exp (-p/16) := by
  obtain ⟨C,hC,hdet⟩ := h.window_joint hT hyz hd j
  refine ⟨C,hC,?_⟩
  intro M n p L r w ht hP hpM hm a
  have hM : 0 < M := Nat.cast_pos.mp (zero_lt_one.trans_le (w.pmin.trans hpM))
  let _ : NeZero M := ⟨hM.ne'⟩
  exact hdet (w.feasible (d:=1) ht hP hpM hm) a

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → Finset ℕ}

theorem Data.slide (h : Data A P U H N) (d : ℕ) (hd : 1 ≤ d) (c : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {M n : ℕ} {p B L r : ℝ},
      Range (Fintype.card ι) n P U H N L r → Tests (2^(d+1)) C p B r →
      exp (exp r/r) ≤ P → P ≤ M → (M:ℝ) ≤ exp L →
      ∀ (a : ℤ) (f : ℕ → ℤ → ℂ), (∀ j ∈ range n, Allowed d c M p B (f j)) →
      (∑ j ∈ range n, corr M (v A (a+j)) (f j)) ≤ 5*n*exp (-p/16) := by
  obtain ⟨C,hC,hdet⟩ := h.direct d hd c
  refine ⟨C,hC,?_⟩
  intro M n p B L r w ht hP hpM hm a f hf
  have hM : 0 < M := Nat.cast_pos.mp (zero_lt_one.trans_le (w.pmin.trans hpM))
  let _ : NeZero M := ⟨hM.ne'⟩
  exact hdet (w.feasible ht hP hpM hm) a f hf

end Chowla.MarkedArithmetic
end
end

-- Chowla.MarkedArithmetic.Uniform
noncomputable section
noncomputable section
open Finset
namespace Chowla.MarkedArithmetic

open Real Chowla.Levels

/-- The constant can be chosen before the bands, the number of marks,
the window lengths, or the integer shifts. -/
theorem uniform_direct (d : ℕ) (hd : 1 ≤ d) (c : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → Finset ℕ}
      {P U H N : ℝ}, Data A P U H N →
      ∀ {M n : ℕ} {p B L r : ℝ},
      Range (Fintype.card ι) n P U H N L r → Tests (2^(d+1)) C p B r →
      exp (exp r/r) ≤ P → P ≤ M → (M:ℝ) ≤ exp L →
      ∀ (a : ℤ) (f : ℕ → ℤ → ℂ), (∀ j ∈ range n, Allowed d c M p B (f j)) →
      (∑ j ∈ range n, corr M (v A (a+j)) (f j)) ≤ 5*n*exp (-p/16) := by
  obtain ⟨C,hC,hdet⟩ := detector d hd c
  refine ⟨C,hC,?_⟩
  intro ι _ _ A P U H N h M n p B L r w ht hP hpM hm a f hf
  have Hf := w.feasible ht hP hpM hm
  have hM : 0 < M := Nat.cast_pos.mp (zero_lt_one.trans_le (w.pmin.trans hpM))
  let _ : NeZero M := ⟨hM.ne'⟩
  let q := (p+C)^C+B
  have hp := Hf.sizes.p_pos
  have hA : 1 ≤ exp (p/2) := one_le_exp_iff.mpr (by positivity)
  have hc (j : ℕ) (hj : j ∈ range n) :=
    hdet p B hp.le (2*M) M Hf.length _ (exp (-q)) hA (exp_pos _).le
      (highOrder (2^(d+1)) C p B) (v A (a+j)) (f j) (hf j hj)
  apply (h.sliding Hf.dimension Hf.width Hf.span
    (by positivity) (by positivity) Hf.sizes.rpos (exp_pos (-p/8)) a f hc).trans
  exact Hf.sizes.recombine (Nat.cast_nonneg n) Hf.second Hf.high Hf.cube

theorem uniform_windows (d : ℕ) (hd : 1 ≤ d) (c : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → Finset ℕ}
      {P U H N : ℝ}, Data A P U H N →
      ∀ {M n : ℕ} {p B L r : ℝ},
      Range (Fintype.card ι) n P U H N L r → Tests (2^(d+1)) C p B r →
      exp (exp r/r) ≤ P → P ≤ M → (M:ℝ) ≤ exp L →
      ∀ (a : ℕ) (f : ℕ → ℕ → ℂ), (∀ x ∈ Ico a (a+n), AllowedOn d c M p B x (f x)) →
      (∑ x ∈ Ico a (a+n), ‖∑ i ∈ range M, ((ρ A (↑(x+i):ℤ)-1:ℝ):ℂ)*f x (x+i)‖)
        ≤ 5*n*M*exp (-p/16) := by
  obtain ⟨C,hC,hdet⟩ := uniform_direct d hd c
  refine ⟨C,hC,?_⟩
  intro ι _ _ A P U H N h M n p B L r w ht hP hpM hm a f hf
  have hs (j : ℕ) (hj : j ∈ range n) := hf (a+j)
    (mem_Ico.mpr ⟨by omega, Nat.add_lt_add_left (mem_range.mp hj) _⟩)
  unfold AllowedOn at hs
  choose! g hg he using hs
  have hsum := hdet h w ht hP hpM hm a g hg
  rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]
  calc
    _ = (M:ℝ) * ∑ j ∈ range n, corr M (v A (a+j)) (g j) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      rw [← Int.natCast_add]
      exact (corr_eq _ _ _ _ _ (he j hj)).symm
    _ ≤ M * (5*n*exp (-p/16)) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

theorem uniform_nu (d : ℕ) (hd : 1 ≤ d) (c : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {S : Finset ℕ} {P Y H : ℝ}, BandBounds S P Y H →
      ∀ (j : ℕ) {M n : ℕ} {p B L r : ℝ},
      Range j n P 2 H (2*Y) L r → Tests (2^(d+1)) C p B r →
      exp (exp r/r) ≤ P → P ≤ M → (M:ℝ) ≤ exp L →
      ∀ (a : ℕ) (f : ℕ → ℕ → ℂ), (∀ x ∈ Ico a (a+n), AllowedOn d c M p B x (f x)) →
      (∑ x ∈ Ico a (a+n), ‖∑ i ∈ range M, ((Band.ν S j (x+i)-1:ℝ):ℂ)*f x (x+i)‖)
        ≤ 5*n*M*exp (-p/16) := by
  obtain ⟨C,hC,hdet⟩ := uniform_windows d hd c
  refine ⟨C,hC,?_⟩
  intro S P Y H h j M n p B L r
  simpa only [Fintype.card_fin,ρ_repeat] using! hdet (h.repeat j) (M:=M) (n:=n) (p:=p) (B:=B) (L:=L) (r:=r)

theorem uniform_joint :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {S T : Finset ℕ} {P Y Z H : ℝ},
      BandBounds S P Y H → BandBounds T P Z H → Y ≤ Z → Disjoint S T →
      ∀ (j : ℕ) {M n : ℕ} {p L r : ℝ},
      Range (j+1) n P 2 H (2*Z) L r → Tests 4 C p 0 r →
      exp (exp r/r) ≤ P → P ≤ M → (M:ℝ) ≤ exp L →
      ∀ a : ℕ, (∑ x ∈ Ico a (a+n), |∑ i ∈ range M,
        (Band.ν S j (x+i)*Band.mark T (x+i)-1)|)
        ≤ 5*n*M*exp (-p/16) := by
  obtain ⟨C,hC,hdet⟩ := uniform_windows 1 le_rfl 1
  refine ⟨C,hC,?_⟩
  intro S T P Y Z H h hT hyz hd j M n p L r w ht hP hpM hm a
  have H' := hdet (h.pair hT hyz j 1) (M:=M) (n:=n) (p:=p) (B:=0) (L:=L) (r:=r)
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at H'
  have hh := H' w ht hP hpM hm a (fun _ _ => 1) (fun x _ => allowed_one M
    (by linarith only [ht.p_lower]) x)
  simpa only [ρ_joint h.prime hT.prime hd,mul_one,← Complex.ofReal_sum,
    Complex.norm_real,Real.norm_eq_abs] using! hh

end Chowla.MarkedArithmetic
end
end

-- Chowla.MarkedGraph.Arithmetic
noncomputable section
open Finset
open scoped ComplexConjugate
noncomputable section
namespace Chowla.MarkedGraph
open Chowla.Levels.Band

open Chowla.MarkedArithmetic Real

variable {S T : Finset ℕ} {ε p B P Y Z H L r : ℝ} {X h j d c M n : ℕ}

theorem blockMass_sub (S T : Finset ℕ) (j h x : ℕ) :
    blockMass S T j h x - h = ∑ i ∈ range h, (ν S j (x+i) * mark T (x+i) - 1) := by
  rw [blockMass, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, sum_sub_distrib]
  simp [weight]

theorem select_joint {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀] {f : ℕ → ℕ → ℂ} (hh : 0 < h) (he : 0 < ε)
    (hf : ∀ x ∈ Ico X (2*X), UnitTest (f x))
    (hc : ε * X * h ≤ ∑ x ∈ Ico X (2*X), ‖score S T j h x (f x)‖)
    (hε : 40 * exp (-p/16) ≤ ε)
    (hm : (∑ x ∈ Ico X (X+X), |∑ i ∈ range h, (ν S j (x+i)*mark T (x+i)-1)|)
      ≤ 5*X*h*exp (-p/16)) :
    ∃ V ⊆ Ico X (2*X), (ε/4) * height X h ≤ V.card ∧
      Blocks X h (fun x : V => x.val) ∧ ∀ x ∈ V, Good S T j h f ε x := by
  apply select_blocks hh he hf hc
  simp_rw [blockMass_sub, two_mul]
  refine hm.trans ?_
  linarith only [mul_le_mul_of_nonneg_right hε (show 0 ≤ (X:ℝ)*h by positivity)]

variable {ι : Type*} {f : ι → ℕ → ℂ}

def PairTests (T : Finset ℕ) (d c M : ℕ) (p B : ℝ) (f : ι → ℕ → ℂ) : Prop :=
  ∀ a ∈ T, ∀ b ∈ T, ∀ (i l : ι) (x : ℕ),
    AllowedOn d c M p B x (pair (f i) (f l) a b)

theorem PairTests.discrepancy (hf : PairTests T d c M p B f)
    (hm : ∀ (g : ℕ → ℕ → ℂ), (∀ x ∈ Ico 0 (0+n), AllowedOn d c M p B x (g x)) →
      (∑ x ∈ Ico 0 (0+n), ‖∑ i ∈ range M, ((ν S j (x+i)-1:ℝ):ℂ)*g x (x+i)‖)
        ≤ 5*n*M*exp (-p/16)) :
    Discrepancy S T j n M f (5*exp (-p/16)) := by
  intro a ha b hb i l
  have hs := hm (fun x => pair (f (i x)) (f (l x)) a b)
    (fun x _ => hf a ha b hb (i x) (l x) x)
  rw [zero_add, show Ico 0 n = range n by ext i; simp] at hs
  exact hs.trans_eq (by ring)

theorem PairTests.extract {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀] [Fintype ι] (act : Acts T) {Q δ σ : ℝ} {z : ι → ℕ}
    (a : Scale X h Q) (b : Blocks X h z) (g : Primes S T Q)
    (hf : ∀ i, Supported (z i) h (f i)) (hu : ∀ i, UnitTest (f i))
    (hδ : 0 < δ) (hσ : 0 < σ) (hv : δ * height X h ≤ Fintype.card ι)
    (hb : ∀ i, σ*h ≤ ‖score S T j h (z i) (f i)‖)
    (ht : PairTests T d c (step h Q) p B f)
    (hm : ∀ (w : ℕ → ℕ → ℂ), (∀ x ∈ Ico 0 (0+length X Q),
        AllowedOn d c (step h Q) p B x (w x)) →
      (∑ x ∈ Ico 0 (0+length X Q), ‖∑ i ∈ range (step h Q),
        ((ν S j (x+i)-1:ℝ):ℂ)*w x (x+i)‖) ≤ 5*length X Q*step h Q*exp (-p/16))
    (hk : 128 * (5*exp (-p/16)) ≤ (δ * σ / 100)^2)
    (hn : 4 ≤ (δ * σ / 100)^2 * T.card) :
    ∃ E, Graph E z f T X h Q ((δ * σ / 100)^2/4) :=
  extract_per_vertex act a b g hf hu hδ hσ hv hb (ht.discrepancy hm) hk hn

end Chowla.MarkedGraph
end
end

-- Chowla.MarkedGraph.Piece
/-! # Arithmetic replacement for two periodically weighted interval words -/

noncomputable section
open Finset
open scoped ComplexConjugate
noncomputable section
namespace Chowla.MarkedGraph
open Chowla.Levels.Band

open OAI.Erdos3 Real Chowla.MarkedArithmetic

/-- A periodic factor and a cut are stored independently of the orbit. -/
def Piece (R : ℝ) (u : ℤ → ℂ) (f : ℕ → ℂ) : Prop :=
  ∃ l r m : ℕ, 0 < m ∧ (m:ℝ) ≤ R ∧ ∃ ψ : ℕ → ℂ, Function.Periodic ψ m ∧
    (∀ n, ‖ψ n‖ ≤ 1) ∧ ∀ n, f n = if n ∈ Ico l r then ψ n * u n else 0

private lemma periodic_val {ψ : ℕ → ℂ} {m : ℕ} [NeZero m] (h : Function.Periodic ψ m)
    (n : ℕ) : ψ (n:ZMod m).val = ψ n := by
  rw [ZMod.val_natCast]
  have hs := h.nat_mul (n/m) (n % m)
  change ψ (n % m + (n/m)*m) = ψ (n % m) at hs
  rw [Nat.mul_comm (n/m),Nat.mod_add_div] at hs
  exact hs.symm

variable {R p B : ℝ} {d c M a b x : ℕ} {u v : ℤ → ℂ} {f g : ℕ → ℂ}

/-- The full word paired against a label (a,b), viewed from the
start of a sliding interval x. The conjugation here accounts for the
convention used by the cyclic correlation. -/
def productWord (u v : ℤ → ℂ) (a b x : ℕ) (n : ℤ) : ℂ :=
  star (u (b*n + (b*x:ℕ))) * v (a*n + (a*x:ℕ))

theorem Piece.allowed (hf : Piece R u f) (hg : Piece R v g)
    (hw : Direct.CyclicWitness d c p (productWord u v a b x))
    (hunit : ∀ n, ‖productWord u v a b x n‖ ≤ 1) (hr : R^2 ≤ exp B) (M : ℕ) :
    AllowedOn d c M p B x (pair f g a b) := by
  obtain ⟨l,r,m,hm,hR,ψ,hper,hbound,he⟩ := hf
  obtain ⟨l',r',m',hm',hR',φ,hper',hbound',he'⟩ := hg
  let S (i : ℕ) := b*x + b*i ∈ Ico l r ∧ a*x+a*i ∈ Ico l' r'
  have hc (i j k : ℕ) (hij : i ≤ j) (hjk : j ≤ k) (hi : S i) (hk : S k) : S j := by
    have h₁ := Nat.mul_le_mul_left a hij
    have h₂ := Nat.mul_le_mul_left a hjk
    have h₃ := Nat.mul_le_mul_left b hij
    have h₄ := Nat.mul_le_mul_left b hjk
    simp only [S,mem_Ico] at hi hk ⊢
    omega
  obtain ⟨l₀,r₀,hl,hr₀,hcut⟩ := Abelian.clip M S hc
  let ψ₀ (n : ℕ) := star (ψ (b*x+b*n)) * φ (a*x+a*n)
  have hp : Function.Periodic ψ₀ (m*m') := by
    have h₁ := Abelian.periodic_multiple (Abelian.periodic_affine hper (b*x) b)
      (dvd_mul_right m m')
    have h₂ := Abelian.periodic_multiple (Abelian.periodic_affine hper' (a*x) a)
      (dvd_mul_left m' m)
    exact fun n => congrArg₂ (· * ·) (congrArg star (h₁ n)) (h₂ n)
  have hψ (i : ℕ) : ‖ψ₀ i‖ ≤ 1 := by
    unfold ψ₀
    rw [norm_mul,norm_star]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hbound _)).trans (hbound' _)
  let _ : NeZero (m*m') := ⟨(Nat.mul_pos hm hm').ne'⟩
  let w (z : ZMod (m*m')) := ψ₀ z.val
  have hsum : (∑ z, ‖w z‖) ≤ exp B := by
    refine (sum_le_sum (fun z _ => hψ z.val)).trans ?_
    simp only [sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_one,Nat.cast_mul]
    exact (mul_le_mul hR hR' (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hR)).trans
      (by rwa [← sq])
  let u₀ (n : ℤ) := productWord u v a b x n * finiteIndicator (Ico (l₀:ℤ) r₀) n *
    w (n:ZMod (m*m'))
  refine ⟨u₀,⟨productWord u v a b x,hw,hunit,m*m',inferInstance,w,fun z => hψ z.val,
    hsum,l₀,r₀,hl,hr₀,rfl⟩,?_⟩
  intro i hi
  have hi' : (i:ℤ) ∈ Ico (l₀:ℤ) r₀ ↔ S i := by
    rw [show ((i:ℤ) ∈ Ico (l₀:ℤ) r₀) ↔ i ∈ Ico l₀ r₀ by simp,
      hcut,and_iff_right (mem_range.mp hi)]
  have hw' : w (↑(i:ℤ)) = ψ₀ i := by
    rw [Int.cast_natCast]
    exact periodic_val hp i
  unfold u₀
  rw [hw',pair,he,he',Nat.mul_add b,Nat.mul_add a]
  simp only [finiteIndicator,hi',S,productWord,ψ₀,Int.natCast_add,Int.natCast_mul,
    (add_comm) ((b:ℤ)*(i:ℤ)),add_comm ((a:ℤ)*(i:ℤ)),starRingEnd_apply]
  split_ifs <;> simp_all only [star_zero,star_mul,star_star,mul_zero,zero_mul,mul_one,
    and_self,not_true_eq_false,not_false_eq_true,false_and,and_false]
  ring

end Chowla.MarkedGraph
end
end

-- Chowla.Abelian.Edge
/-! # Writing one overlap on its actual cofactor interval

The same integral center works in both orientations. It lies in the
support interval of each dilated test, even if the multiplier happens
to vanish at that center.
-/

noncomputable section
noncomputable section
open Finset Polynomial
open scoped ComplexConjugate

namespace Chowla.Abelian
open Sieve (ePhase ePhase_sub)
open MarkedGraph (width overlap pair position)

variable {ι : Type*} {k h M p q : ℕ} {P : ι → ℝ[X]} {z : ι → ℕ}
  {f : ι → ℕ → ℂ} {i j : ι} {B Q : ℝ}

lemma pair_interval (hf : Test k h (z i) B (P i) (f i))
    (hg : Test k h (z j) B (P j) (f j)) (M p q : ℕ) :
    ∃ l r : ℕ, l ≤ r ∧
      (∀ n ∈ Ico l r, z i ≤ q*n ∧ q*n < z i+h ∧ z j ≤ p*n ∧ p*n < z j+h) ∧
      ∃ ψ : ℕ → ℂ, (∀ n, ‖ψ n‖ ≤ 1) ∧
        (∃ d : ℕ, 0 < d ∧ (d:ℝ) ≤ B^2 ∧ Function.Periodic ψ d) ∧
        overlap M (f i) (f j) p q =
          phaseSum (taylor (l:ℝ) (Lift.Poly.edge P i j p q)) ψ (r-l) := by
  obtain ⟨u,v,d,hu,_,hv,hd,hdB,ψ,hper,hunit,he⟩ := hf.data
  obtain ⟨u',v',d',hu',_,hv',hd',hdB',φ,hper',hunit',he'⟩ := hg.data
  let F (n : ℕ) := q*n ∈ Ico u v ∧ p*n ∈ Ico u' v'
  have hc (x y z : ℕ) (hx : x ≤ y) (hy : y ≤ z) (h₁ : F x) (h₂ : F z) : F y := by
    have h₃ := Nat.mul_le_mul_left q hx
    have h₄ := Nat.mul_le_mul_left q hy
    have h₅ := Nat.mul_le_mul_left p hx
    have h₆ := Nat.mul_le_mul_left p hy
    simp only [F,mem_Ico] at h₁ h₂ ⊢
    omega
  obtain ⟨l,r,hl,_,hr⟩ := clip M F hc
  refine ⟨l,r,hl,?_,fun n => ψ (q*(l+n)) * conj (φ (p*(l+n))),?_,
    ⟨d*d',Nat.mul_pos hd hd',?_,?_⟩,?_⟩
  · intro n hn
    have hs := ((hr n).mp hn).2
    simp only [F,mem_Ico] at hs
    omega
  · intro n
    rw [norm_mul,RCLike.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hunit _)).trans (hunit' _)
  · rw [Nat.cast_mul,sq]
    exact mul_le_mul hdB hdB' (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hdB)
  · have h₁ : Function.Periodic (fun n => ψ (q*(l+n))) (d*d') := by
      simpa only [Nat.mul_add] using
        periodic_multiple (periodic_affine hper (q*l) q) (dvd_mul_right d d')
    have h₂ : Function.Periodic (fun n => φ (p*(l+n))) (d*d') := by
      simpa only [Nat.mul_add] using
        periodic_multiple (periodic_affine hper' (p*l) p) (dvd_mul_left d' d)
    exact fun n => congrArg₂ (· * ·) (h₁ n) (congrArg conj (h₂ n))
  · have hsub : Ico l r ⊆ range M := fun n hn => mem_range.mpr ((hr n).mp hn).1
    have hcut : overlap M (f i) (f j) p q = ∑ n ∈ Ico l r, pair (f i) (f j) p q n := by
      symm
      refine sum_subset hsub fun n hn hh => ?_
      have hnot : ¬ F n := fun hfn => hh ((hr n).mpr ⟨mem_range.mp hn,hfn⟩)
      rw [pair,he,he']
      by_cases hn' : q*n ∈ Ico u v
      · have h₁ : p*n ∉ Ico u' v' := fun ha => hnot ⟨hn',ha⟩
        rw [ite_eq_right h₁,map_zero,mul_zero]
      · rw [ite_eq_right hn',zero_mul]
    rw [hcut,sum_Ico_eq_sum_range]
    refine sum_congr rfl fun n hn => ?_
    have hu₁ : l+n ∈ Ico l r := mem_Ico.mpr ⟨by omega,by have := mem_range.mp hn;omega⟩
    obtain ⟨h₁,h₂⟩ := ((hr _).mp hu₁).2
    rw [pair,he,he',ite_eq_left h₁,ite_eq_left h₂]
    simp only [Lift.Poly.edge,taylor_eval,eval_sub,eval_comp,eval_mul,eval_C,eval_X,
      ePhase_sub,Nat.cast_add,Nat.cast_mul,map_mul,starRingEnd_apply,add_comm (l:ℝ)]
    ring

lemma center_near {u n : ℕ} (hh : 0 < (h:ℝ)) (hQ : 0 < Q) (hq : Q ≤ q)
    (hl : u ≤ q*n) (hr : q*n < u+h) :
    |(n:ℝ) - (100*h:ℝ)*position h u/q| ≤ (100*h:ℝ)/Q := by
  have hq' := hQ.trans_le hq
  have he : (100*h:ℝ)*position h u = u := by unfold position; field_simp
  have h₁ : (u:ℝ) ≤ q*(n:ℝ) := by exact_mod_cast hl
  have h₂ : q*(n:ℝ) < (u:ℝ)+h := by exact_mod_cast hr
  rw [he,← mul_div_cancel_left₀ (n:ℝ) hq'.ne',← sub_div,abs_div,abs_of_pos hq']
  exact div_le_div₀ (by positivity) (abs_le.mpr (by constructor <;> linarith)) hQ hq

lemma length_le {u l r : ℕ} (hQ : 0 < Q) (hq : Q ≤ q)
    (hw : 1 ≤ width h Q) (hl : l < r)
    (hs : ∀ n ∈ Ico l r, u ≤ q*n ∧ q*n < u+h) :
    (↑(r-l:ℕ):ℝ) ≤ 2 * width h Q := by
  have h₁ := (hs l (mem_Ico.mpr ⟨le_rfl,hl⟩)).1
  have h₂ := (hs (r-1) (mem_Ico.mpr ⟨by omega,by omega⟩)).2
  have h₃ : q*((r-1)-l) ≤ h := by rw [Nat.mul_sub];omega
  have h₄ : (↑((r-1)-l:ℕ):ℝ) ≤ width h Q := by
    rw [width,le_div_iff₀ hQ,mul_comm]
    exact (mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg _)).trans (by exact_mod_cast h₃)
  rw [show r-l = ((r-1)-l)+1 by omega,Nat.cast_add,Nat.cast_one]
  linarith

lemma degree_edge (hp : (P i).natDegree ≤ k) (hr : (P j).natDegree ≤ k)
    (p q : ℕ) (x : ℝ) :
    (taylor x (Lift.Poly.edge P i j p q)).natDegree ≤ k := by
  rw [natDegree_taylor,Lift.Poly.edge]
  exact (natDegree_sub_le _ _).trans (max_le (by simpa using degree_affine hp q 0)
    (by simpa using degree_affine hr p 0))

/-- The origin returned here is integral. In particular the irrational
parts of the Taylor coefficients can use one denominator independent
of the distance from the origin of the original polynomial. -/
theorem pair_bias (hf : Test k h (z i) B (P i) (f i))
    (hg : Test k h (z j) B (P j) (f j)) (hB : 2 ≤ B)
    (hh : 0 < (h:ℝ)) (hQ : 0 < Q) (hp : Q ≤ p) (hq : Q ≤ q)
    (hw : 1 ≤ width h Q) (hs : width h Q ≤ B * ‖overlap M (f i) (f j) p q‖) :
    ∃ (m : ℤ) (N : ℕ) (ψ : ℕ → ℂ),
      |(m:ℝ)-(100*h:ℝ)*position h (z i)/q| ≤ (100*h:ℝ)/Q ∧
      |(m:ℝ)-(100*h:ℝ)*position h (z j)/p| ≤ (100*h:ℝ)/Q ∧
      width h Q ≤ B*N ∧
      Bias (taylor (m:ℝ) (Lift.Poly.edge P i j p q)) ψ N (B^2) := by
  obtain ⟨l,r,hl,hh',ψ,hu,hper,he⟩ := pair_interval (z := z) (P := P) (f := f) hf hg M p q
  rw [he] at hs
  have hb : 0 < B := by linarith
  have hn := hs.trans (mul_le_mul_of_nonneg_left (phaseSum_le hu _ _) hb.le)
  have hl' : l < r := by
    by_contra! hn'
    rw [Nat.sub_eq_zero_of_le hn', Nat.cast_zero, mul_zero] at hn
    linarith
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hh' l (mem_Ico.mpr ⟨le_rfl,hl'⟩)
  refine ⟨l,r-l,ψ,?_,?_,hn,hu,hper,?_⟩
  · rw [Int.cast_natCast]
    exact center_near hh hQ hq h₁ h₂
  · rw [Int.cast_natCast]
    exact center_near hh hQ hp h₃ h₄
  · rw [Int.cast_natCast,sq,mul_assoc]
    have hlen := length_le hQ hq hw hl' (u := z i)
      (fun n hn => ⟨(hh' n hn).1,(hh' n hn).2.1⟩)
    exact hlen.trans (mul_le_mul hB hs (zero_le_one.trans hw) hb.le)

end Chowla.Abelian

end

/-! # A common origin and denominator for the coefficients on one edge -/

noncomputable section
open Finset Polynomial

namespace Chowla.Abelian
open MarkedGraph (width overlap position)
open Lift (Near)

variable {α : Type*} {k h M p q b : ℕ} {P : α → ℝ[X]} {z : α → ℕ}
  {f : α → ℕ → ℂ} {i j : α} {B Q L : ℝ}

/-- A symmetric form of the coefficient condition. -/
def Edge (k h b : ℕ) (Q L : ℝ) (P : α → ℝ[X]) (z : α → ℕ)
    (i j : α) (p q : ℕ) : Prop :=
  ∃ m : ℤ, |(m:ℝ)-(100*h:ℝ)*position h (z i)/q| ≤ (100*h:ℝ)/Q ∧
    |(m:ℝ)-(100*h:ℝ)*position h (z j)/p| ≤ (100*h:ℝ)/Q ∧
    ∀ s : ℕ, 0 < s → s ≤ k →
      Near ((b:ℝ)*(taylor (m:ℝ) (Lift.Poly.edge P i j p q)).coeff s)
        (L*(Q/(100*h))^s)

lemma Edge.symm (e : Edge k h b Q L P z i j p q) :
    Edge k h b Q L P z j i q p := by
  obtain ⟨m,h₁,h₂,hc⟩ := e
  refine ⟨m,h₂,h₁,fun s hs hs' => ?_⟩
  have he : Lift.Poly.edge P j i q p = -Lift.Poly.edge P i j p q := by
    rw [Lift.Poly.edge,Lift.Poly.edge,neg_sub]
  rw [he,map_neg,coeff_neg,mul_neg]
  exact (hc s hs hs').neg

/-- There is a single cost exponent for both the denominator and all
the coefficient errors, independent of the endpoint and the labels. -/
theorem edge_estimate (k : ℕ) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ {α : Type*} {h M p q : ℕ} {B Q : ℝ}
      {P : α → ℝ[X]} {z : α → ℕ} {f : α → ℕ → ℂ} {i j : α},
      Test k h (z i) B (P i) (f i) → Test k h (z j) B (P j) (f j) →
      2 ≤ B → 0 < (h:ℝ) → 0 < Q → Q ≤ p → Q ≤ q → B^K ≤ width h Q →
      width h Q ≤ B * ‖overlap M (f i) (f j) p q‖ →
      ∃ b : ℕ, 0 < b ∧ (b:ℝ) ≤ B^K ∧ Edge k h b Q (B^K) P z i j p q := by
  obtain ⟨A,hA,hw⟩ := inverse_weyl k
  let K := 2*A+8*k+1
  have hK : 2*A + 1 ≤ K := by unfold K;omega
  refine ⟨K,by omega,?_⟩
  intro α h M p q B Q P z f i j hf hg hB hh hQ hp hq hsize hs
  have hb : 0 < B := by linarith
  have hb' : 1 ≤ B := by linarith
  obtain ⟨m,N,ψ,h₁,h₂,hN,hbias⟩ := pair_bias (P := P) (z := z) (f := f)
    hf hg hB hh hQ hp hq ((one_le_pow₀ hb').trans hsize) hs
  have hl : (B^2)^A ≤ N := by
    apply le_of_mul_le_mul_left _ hb
    rw [← pow_mul,← pow_succ']
    exact (pow_le_pow_right₀ hb' hK).trans (hsize.trans hN)
  have hn : 0 < (N:ℝ) := (by positivity : 0 < (B^2)^A).trans_le hl
  obtain ⟨b,hb₁,hb₂,hc⟩ := hw (hB.trans (le_self_pow₀ hb' (by decide : 2 ≠ 0)))
    hl (degree_edge (P := P) hf.degree hg.degree _ _ _) hbias
  rw [← pow_mul] at hb₂
  refine ⟨b,hb₁,hb₂.trans (pow_le_pow_right₀ hb' (by omega)),m,h₁,h₂,?_⟩
  intro s hs hs'
  have he := hc s hs hs'
  rw [← pow_mul] at he
  have hc₁ : 100 ≤ B^7 :=
    le_trans (by norm_num : (100:ℝ) ≤ 2^7) (pow_le_pow_left₀ (by norm_num) hB _)
  have hc₂ : 100 * (h:ℝ) / Q ≤ B^8 * N := by
    rw [mul_div_assoc,show B^8 = B^7 * B from pow_succ _ _,mul_assoc]
    exact mul_le_mul hc₁ hN (by positivity) (by positivity)
  have hsK : 0+2*A+8*s ≤ K := by unfold K;omega
  have ht := rescale hb' hn (by positivity) hc₂ (d := 1) (b := 0)
    (by simp) hsK he
  rw [one_mul,div_eq_mul_inv,← inv_pow,inv_div] at ht
  exact ht

end Chowla.Abelian
end
end

-- Chowla.Abelian.Selection
/-! # Retaining a common denominator on a balanced family of edges

Each label pair can have more than one certificate. Counting a cover
permits a symmetric choice of subgraph without any tie-breaking rule.
-/

noncomputable section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace Chowla.Abelian
open Lift

variable {α : Type*} [Fintype α] {E : Edges α} {D : ℝ}

theorem exists_dense_part (hs : Balanced E) (hd : 1 ≤ D)
    (G : ℕ → α → α → ℕ → ℕ → Prop)
    (hflip : ∀ ⦃b i j p q⦄, G b i j p q → G b j i q p)
    (hc : ∀ ⦃i j p q⦄, (p,q) ∈ E i j → ∃ b : ℕ, 0 < b ∧ (b:ℝ) ≤ D ∧ G b i j p q) :
    ∃ (b : ℕ) (F : Edges α), 0 < b ∧ (b:ℝ) ≤ D ∧ F ≤ E ∧ Balanced F ∧
      (∀ ⦃i j p q⦄, (p,q) ∈ F i j → G b i j p q) ∧
      countEdges E univ univ ≤ D * countEdges F univ univ := by
  let S := Icc 1 ⌊D⌋₊
  let F (b : ℕ) : Edges α := fun i j => (E i j).filter fun t => G b i j t.1 t.2
  have hn : S.Nonempty := ⟨1,mem_Icc.mpr ⟨le_rfl,Nat.le_floor (by simpa using hd)⟩⟩
  have hu : (S.card:ℝ) ≤ D := by
    simpa [S] using Nat.floor_le (zero_le_one.trans hd)
  have hcard (i j : α) : (E i j).card ≤ ∑ b ∈ S, (F b i j).card := by
    refine le_trans (card_le_card ?_) (card_biUnion_le (s := S) (t := fun b => F b i j))
    rintro ⟨p,q⟩ he
    obtain ⟨b,hb,hb',hg⟩ := hc he
    exact mem_biUnion.mpr ⟨b,mem_Icc.mpr ⟨hb,Nat.le_floor hb'⟩,mem_filter.mpr ⟨he,hg⟩⟩
  have hsum : countEdges E univ univ ≤ ∑ b ∈ S, countEdges (F b) univ univ := by
    unfold countEdges
    rw [← Nat.cast_sum]
    apply Nat.cast_le.mpr
    rw [sum_comm (s := S)]
    refine sum_le_sum fun i _ => ?_
    rw [sum_comm (s := S)]
    exact sum_le_sum fun j _ => hcard i j
  obtain ⟨b,hb,hm⟩ := exists_max_image S (fun b => countEdges (F b) univ univ) hn
  obtain ⟨hb₁,hb₂⟩ := mem_Icc.mp hb
  refine ⟨b,F b,hb₁,(Nat.cast_le.mpr hb₂).trans (Nat.floor_le (zero_le_one.trans hd)),
    fun _ _ => filter_subset ..,?_,fun _ _ _ _ h => (mem_filter.mp h).2,?_⟩
  · intro i j p q he
    obtain ⟨ht,hg⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨hs ht,hflip hg⟩
  calc
    _ ≤ ∑ _t ∈ S, countEdges (F b) univ univ :=
      hsum.trans (sum_le_sum fun t ht => hm t ht)
    _ = (S.card:ℝ) * countEdges (F b) univ univ := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg _)

lemma keep_density {K : ℕ} {Q Y B : ℝ} {x : α → ℝ} {U : Finset ℕ}
    {F : Edges α} (hs : Positions E x U Y Q) (hB : 2 ≤ B)
    (hd : (1/B)*Y*(U.card:ℝ)^2 ≤ countEdges E univ univ)
    (hf : countEdges E univ univ ≤ B^K * countEdges F univ univ) :
    (1/B^(K+2)) * Fintype.card α * (U.card:ℝ)^2 ≤ countEdges F univ univ := by
  have hb : 0 < B := by linarith
  have hcard : (Fintype.card α:ℝ) ≤ 2*Y := by simpa using hs.card_bound univ
  have hc : (Fintype.card α:ℝ) ≤ B*Y := hcard.trans (mul_le_mul_of_nonneg_right hB hs.ypos.le)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < B^K)
  calc
    _ ≤ B^K * (1/B^(K+2) * (B*Y) * (U.card:ℝ)^2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hc (by positivity)) (sq_nonneg _)) (by positivity)
    _ = 1/B*Y*(U.card:ℝ)^2 := by rw [pow_add];field_simp
    _ ≤ _ := hd.trans hf

/-- The graph hypotheses consumed by the polynomial comparison theorem.
The same quantity R bounds the denominator and the approximation error,
and gives an inverse density bound. -/
def Certified (P : α → ℝ[X]) (k h : ℕ) (z : α → ℕ) (U : Finset ℕ)
    (Y Q R : ℝ) : Prop :=
  ∃ (F : Edges α) (b : ℕ),
    Positions F (fun i => MarkedGraph.position h (z i)) U Y Q ∧ Balanced F ∧
    1/R * Fintype.card α * (U.card:ℝ)^2 ≤ countEdges F univ univ ∧
    0 < b ∧ (b:ℝ) ≤ R ∧
    Poly.Compatible F (fun i => MarkedGraph.position h (z i)) P k b Q (100*h) R

/-- The power loss is uniform over all label sets and vertex systems. -/
theorem common (k : ℕ) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ {α : Type*} [Fintype α] {X h : ℕ}
      {Q B : ℝ} {U : Finset ℕ} {E : Edges α} {P : α → ℝ[X]}
      {z : α → ℕ} {f : α → ℕ → ℂ},
      MarkedGraph.Scale X h Q → 2 ≤ B → B^K ≤ MarkedGraph.width h Q →
      MarkedGraph.Graph E z f U X h Q (1/B) →
      (∀ i, Test k h (z i) B (P i) (f i)) →
      Certified P k h z U (MarkedGraph.height X h) Q (B^K) := by
  obtain ⟨K,hK,he⟩ := edge_estimate k
  refine ⟨K+2,by omega,?_⟩
  intro α _ X h Q B U E P z f a hB hR g ht
  have hb : 0 < B := by linarith
  have hb' : 1 ≤ B := by linarith
  have hw : B^K ≤ B^(K+2) := pow_le_pow_right₀ hb' (by omega)
  let G := fun b => Edge k h b Q (B^K) P z
  have hc : ∀ ⦃i j p q⦄, (p,q) ∈ E i j → ∃ b : ℕ, 0 < b ∧ (b:ℝ) ≤ B^K ∧
      G b i j p q := by
    intro i j p q hij
    obtain ⟨hp,hq⟩ := g.positions.labels hij
    have hl := g.large hij
    rw [one_div,← div_eq_inv_mul,div_le_iff₀' hb] at hl
    exact he (P := P) (z := z) (f := f) (ht i) (ht j) hB a.hpos a.qpos
      (g.positions.band p hp).1 (g.positions.band q hq).1 (hw.trans hR) hl
  obtain ⟨b,F,hb₁,hb₂,hF,hbal,hgood,hd⟩ :=
    exists_dense_part g.balanced (one_le_pow₀ hb') G (fun _ _ _ _ _ e => Edge.symm e) hc
  refine ⟨F,b,g.positions.sub hF,hbal,keep_density g.positions hB g.dense hd,
    hb₁,hb₂.trans hw,?_⟩
  intro i j p q hij
  obtain ⟨m,hm,_,hall⟩ := hgood hij
  exact ⟨m,hm,fun s hs hs' => (hall s hs hs').mono
    (mul_le_mul_of_nonneg_right hw (by have := a.qpos; positivity))⟩

end Chowla.Abelian
end
end
