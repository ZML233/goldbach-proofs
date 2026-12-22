import Mathlib
import Conjectures.Erdos.P436.C65Minimax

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

-- Chowla.Projection.Point
noncomputable section
open Finset Filter
open scoped ComplexConjugate
namespace Chowla.Projection
open Levels Levels.Harmonic Ladder Law

abbrev realSignal (y : ℕ → ℝ) (hy : ∀ n, |y n| ≤ 1) : Signal where
  value := fun n => y n
  phase := fun p => if p = 0 then 1 else ↑(L p)
  bound n := by simpa using hy n
  unit p := by
    split
    · simp
    next h => simpa using abs_L_eq (Nat.pos_of_ne_zero h)

theorem real_at {y : ℕ → ℝ} (hy : ∀ n, |y n| ≤ 1) (n : ℕ) :
    @signalAt _ (Chowla.Signal.profile (realSignal y hy)) n = (if n = 0 then 0 else (y n:ℂ)) := rfl

def read (s : Signal) (z : ℕ → ℂ) (n : ℕ) := (z n * @signalAt _ (Chowla.Signal.profile s) n).re

variable {z : ℕ → ℂ} {W : Waves} {a : Word} {u h : ℕ}

lemma read_unit (s : Signal) (hz : ∀ n, ‖z n‖ = 1) (n : ℕ) : |read s z n| ≤ 1 := by
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul,hz,one_mul]
  exact @signalAt_bound _ (Chowla.Signal.profile s) _

lemma read_at (s : Signal) (hz : ∀ n, ‖z n‖ = 1) (n : ℕ) :
    @plain _ (Chowla.Signal.profile (realSignal (read s z) (read_unit s hz))) n = ↑(read s z n) := by
  change @signalAt _ (Chowla.Signal.profile (realSignal (read s z) (read_unit s hz))) n = _
  rw [real_at]
  split
  next he => simp [read, he,signalAt]
  rfl

lemma corr_peak (s : Signal) (ha : a ∈ W.atoms) (ho : On u h a) :
    ‖corr (@plain _ (Chowla.Signal.profile s)) a (Ico u (u+h))‖ ≤ @peak _ (Chowla.Signal.profile s) W u h := by
  refine le_csSup ?_ ⟨a,ha,ho,rfl⟩
  refine ⟨(h:ℝ),?_⟩
  rintro v ⟨g,hg,-,rfl⟩
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum (g := fun _ => (1:ℝ)) fun n _ => ?_).trans (by simp)
  rw [norm_mul,Complex.norm_conj]
  exact (mul_le_of_le_one_right (norm_nonneg _) (W.bound hg n)).trans (@signalAt_bound _ (Chowla.Signal.profile s) n)

lemma frozen (s : Signal) (ha : a ∈ W.atoms) (ho : On u h a)
    {c : ℂ} (hc : ‖c‖ = 1) :
    ‖∑ n ∈ Ico u (u+h), (((c * @signalAt _ (Chowla.Signal.profile s) n).re:ℝ):ℂ) * conj (a n)‖ ≤
      @peak _ (Chowla.Signal.profile s) W u h + @peak _ (Chowla.Signal.profile (mirror s)) W u h := by
  let A := corr (@plain _ (Chowla.Signal.profile s)) a (Ico u (u+h))
  let B := corr (@plain _ (Chowla.Signal.profile (mirror s))) a (Ico u (u+h))
  have e : (∑ n ∈ Ico u (u+h), (((c * @signalAt _ (Chowla.Signal.profile s) n).re:ℝ):ℂ) * conj (a n)) =
      (c * A + conj c * B)/2 := by
    unfold A B corr
    rw [mul_sum,mul_sum,← sum_add_distrib,sum_div]
    refine sum_congr rfl fun n _ => ?_
    simp only [plain,mirror_at]
    have hr (x : ℂ) : ((x.re:ℝ):ℂ) = (x+conj x)/2 := by
      rw [eq_div_iff (by norm_num : (2:ℂ) ≠ 0)]
      apply Complex.ext <;> simp
      ring
    rw [hr,map_mul]; ring
  rw [e,norm_div,Complex.norm_ofNat]
  refine (div_le_self (norm_nonneg _) (by norm_num : (1:ℝ) ≤ 2)).trans ?_
  refine (norm_add_le ..).trans ?_
  rw [norm_mul,norm_mul, Complex.norm_conj,hc,one_mul,one_mul]
  exact add_le_add (corr_peak s ha ho) (corr_peak (mirror s) ha ho)

def drift (z : ℕ → ℂ) (u h : ℕ) : ℝ := ∑ n ∈ Ico u (u+h), ‖z n - z u‖

theorem projected_peak (s : Signal) (hz : ∀ n, ‖z n‖ = 1) (W : Waves) (u h : ℕ) :
    @peak _ (Chowla.Signal.profile (realSignal (read s z) (read_unit s hz))) W u h ≤
    @peak _ (Chowla.Signal.profile s) W u h + @peak _ (Chowla.Signal.profile (mirror s)) W u h + drift z u h := by
  refine csSup_le ⟨0,0,W.zero,fun n hn => (hn rfl).elim,by simp [corr]⟩ ?_
  rintro _ ⟨a,ha,ho,rfl⟩
  let g := fun n => (((z u * @signalAt _ (Chowla.Signal.profile s) n).re:ℝ):ℂ) * conj (a n)
  have ht (x y : ℂ) : ‖x‖ ≤ ‖y‖ + ‖x-y‖ := by
    simpa using norm_add_le y (x-y)
  refine (ht _ (∑ n ∈ Ico u (u+h),g n)).trans
    (add_le_add (frozen s ha ho (hz u)) ?_)
  rw [corr,← sum_sub_distrib]
  refine (norm_sum_le ..).trans (sum_le_sum fun n _ => ?_)
  dsimp only [g]
  rw [read_at s hz n, read,← sub_mul,norm_mul,Complex.norm_conj,← Complex.ofReal_sub,
    ← Complex.sub_re,← sub_mul,Complex.norm_real,Real.norm_eq_abs]
  refine (mul_le_of_le_one_right (abs_nonneg _) (W.bound ha n)).trans
    ((Complex.abs_re_le_norm _).trans ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (@signalAt_bound _ (Chowla.Signal.profile s) n)

end Chowla.Projection
end

-- Chowla.Terminal.Roster
/-! # The terminal estimate for an arbitrary finite roster -/

noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
open scoped Classical ComplexConjugate BigOperators
namespace Chowla.Terminal
open Levels Levels.Harmonic Ladder Law MarkedGraph

open OAI.Erdos3 Real Direct
open scoped TensorProduct

variable {s d : ℕ} {G : Geometry s d} {h u : ℕ} {p q : ℝ} {f : Word} {D : Scene}

theorem roster_covers (B : Roster s q) (S : B.Selection) :
    Covers (B.source S).tests (fun i => intrinsicFamily (B.space i) q) := by
  intro w hw
  rcases (B.source_mem_iff S w).mp hw with hz|⟨i,a,_,g,rfl⟩
  · exact Or.inl hz
  exact Or.inr ⟨i,Geometry.retest a g,a.property.1,a.property.2,rfl⟩

theorem AllDescent.marked {b : ℝ} (hb : 1000000 ≤ b) (h : AllDescent b)
    {A : Wave.Source} (hn : NativeSource s q A) :
    Ladder.Marked A.system := by
  obtain ⟨B,S,rfl⟩ := hn
  exact Terminal.marked (roster_covers B S) (show 2 ≤ b by linarith)
    (fun i => h.estimate hb (B.space i) q)

end Chowla.Terminal
end
end

-- Chowla.Gram.Growth
/-! # The common entropy and moment scale at two fixed-ratio lengths -/

noncomputable section
noncomputable section
open Filter Finset
open Real (log)

namespace Chowla.Gram
open Ladder Levels
open Law (primes)

variable {W : Waves} {B H h A : ℕ} {ξ ε ρ : ℝ}

lemma old_supply (hθ : Theta) :
    ∀ᶠ H : ℕ in atTop, (primes H).Nonempty ∧ oldBound H ≤ 17*log H := by
  filter_upwards [dyadic_lower hθ, eventually_gt_atTop 0, log_atTop.eventually_ge_atTop 1]
    with H hc hh hl
  have hs : (primes H).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, card_empty,Nat.cast_zero,mul_zero] at hc
    exact (not_lt_of_ge hc) (by positivity)
  have hpos : 0 < (primes H).card := card_pos.mpr hs
  refine ⟨hs, ?_⟩
  have he : 2*(H:ℝ)/(primes H).card ≤ 16*log H := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  unfold oldBound
  linarith

lemma eventually_log_power (A : ℕ) :
    ∀ᶠ H : ℕ in atTop, 3 * (log H ^ A)^9 ≤ H := by
  have hs := (Real.isLittleO_pow_log_id_atTop (n := A*9)).def
    (show (0:ℝ) < 1/3 by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hs,log_atTop.eventually_ge_atTop 0]
    with H ht hl
  change ‖log (H:ℝ)^(A*9)‖ ≤ 1/3 * ‖(H:ℝ)‖ at ht
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),pow_mul] at ht
  linarith only [ht]

private lemma compare_mesh (hH : 1 ≤ log (H:ℝ)) (h₂ : 0 < h)
    (hu : h ≤ H^2) (hl : log 4 + 2*(2:ℝ)^A ≤ log H) :
    log 4 + 2*log h ^ A ≤ log H ^ (A+3) := by
  have hb : log (h:ℝ) ≤ 2*log H := by
    have ht := Real.log_le_log (by positivity : 0 < (h:ℝ))
      (by exact_mod_cast hu : (h:ℝ) ≤ (H:ℝ)^2)
    simpa using ht
  have hn : 0 ≤ log (h:ℝ) := Real.log_nonneg (by exact_mod_cast h₂)
  have he := pow_le_pow_left₀ hn hb A
  rw [mul_pow] at he
  have hlog : 0 ≤ log 4 := Real.log_nonneg (by norm_num)
  calc
    _ ≤ (log 4 + 2*(2:ℝ)^A) * log H ^ A := by
      linarith only [he,le_mul_of_one_le_right hlog (one_le_pow₀ hH (n := A))]
    _ ≤ log H * log H ^ A := mul_le_mul_of_nonneg_right hl (by positivity)
    _ ≤ _ := by
      rw [← pow_succ']
      exact pow_le_pow_right₀ hH (by omega)

lemma eventually_loose (hnet : PolyNet W) (hρ : 0 < ρ) (hB : 0 < B) :
    ∃ A : ℕ, 3 ≤ A ∧ ∀ᶠ H : ℕ in atTop,
      LooseNet W (3*H) (log H ^ A) ρ ∧ LooseNet W (3*(B*H)) (log H ^ A) ρ := by
  obtain ⟨M,hM⟩ := hnet.cover ρ hρ
  obtain ⟨N,hN⟩ := eventually_atTop.mp hM
  refine ⟨M+3,by omega,?_⟩
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0,eventually_ge_atTop (3*B),
    log_atTop.eventually_ge_atTop 1,log_atTop.eventually_ge_atTop (log 4+2*(2:ℝ)^M)]
    with H hn hh hb hl hd
  have h (k : ℕ) (hk : H ≤ k) (hk' : k ≤ H^2) :
      LooseNet W k (log H^(M+3)) ρ :=
    loose_of_atom hnet.relative (hN _ (hn.trans hk)) hρ.le
      (compare_mesh hl (hh.trans_le hk) hk' hd)
  have h₁ : 3*H ≤ 3*(B*H) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hB)
  have h₂ : 3*(B*H) ≤ H^2 := by rw [← mul_assoc,sq]; exact Nat.mul_le_mul_right H hb
  exact ⟨h _ (by omega) (h₁.trans h₂), h _ (by omega) h₂⟩

/-- A single exponent A suffices for both nets and the moment allowance.
The mesh is fixed at a value dictated by the requested removal error. -/
theorem eventually_parameters (hθ : Theta) (hnet : PolyNet W) (hB : 0 < B)
    (hξ : 0 < ξ) (he : 0 < ε) :
    ∃ (A : ℕ) (ρ : ℝ), 10^8*ρ ≤ ε^2 ∧
      ∀ᶠ H : ℕ in atTop, WeightedWindows W H H (B*H) (log H ^ A) ρ ∧
        (primes H).Nonempty ∧ 128 * oldBound H * log H ≤ log H ^ A * ξ ∧
        10^8/(log H ^ A) ≤ ε^2 := by
  let ρ := ε^2 / 10^8
  have hρ : 0 < ρ := by unfold ρ; positivity
  obtain ⟨A,hA,hmesh⟩ := eventually_loose hnet hρ hB
  refine ⟨A,ρ,by unfold ρ; linarith,?_⟩
  filter_upwards [hmesh, eventually_log_power A, old_supply hθ,
    log_atTop.eventually_ge_atTop 1,log_atTop.eventually_ge_atTop (2176/ξ),
    log_atTop.eventually_ge_atTop (10^8/ε^2)] with H hn hh ho hl hlarge he'
  have hpos : 0 < log (H:ℝ) := zero_lt_one.trans_le hl
  have hR : 1 ≤ log (H:ℝ)^A := one_le_pow₀ hl
  refine ⟨⟨hR,hh,le_rfl,Nat.le_mul_of_pos_left H hB,hn.1,hn.2⟩,ho.1,?_,?_⟩
  · have h₁ : (2176:ℝ) ≤ log H * ξ := (div_le_iff₀ hξ).mp hlarge
    have h₂ := mul_le_mul_of_nonneg_right h₁ (sq_nonneg (log H))
    have h₃ := mul_le_mul_of_nonneg_right ho.2 hpos.le
    have h₄ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hl hA) hξ.le
    linarith only [h₂,h₃,h₄]
  · have h₁ := he'.trans (le_self_pow₀ hl (show A ≠ 0 by omega))
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < ε^2)).mp h₁

end Chowla.Gram
end
end

-- Chowla.Gram.Slot
/-! # Uniformly valid paired bands throughout the finite schedule -/

noncomputable section
noncomputable section
open Filter Finset
open Real (log)

namespace Chowla.Gram
open Ladder Levels Levels.Band
open Law (primes mem_primes)

def first (B H : ℕ) (ξ : ℝ) (k : ℕ) := band (2^k*B) ((2^k*B)*H) ξ

def second (B H : ℕ) (ξ : ℝ) (k : ℕ) := band (2^k) ((2^k*B)*H) ξ

/-- All numerical conditions required of one matched pair. -/
structure Slot (B H : ℕ) (ξ R : ℝ) (L k : ℕ) : Prop where
  kpos : 0 < k
  base : 2 ≤ 2^k
  large : log H ^ L ≤ (↑(2^k:ℕ):ℝ)
  small : (↑(2*(2^k*B)):ℝ) ≤ (H:ℝ)^(1/100:ℝ)
  below : 2*(2^k*B) ≤ H
  above : 3*R^9 ≤ (↑(2^k:ℕ):ℝ)
  slope : log (↑(2^k*B):ℝ) ≤ 2*k
  dense : Dense (first B H ξ k) (2^k*B) ξ
  dense' : Dense (second B H ξ k) (2^k) ξ
  count : (↑(2^k*B):ℝ) ≤ 8 * log (↑(2^k*B):ℝ) * (primes (2^k*B)).card

variable {B H k L J : ℕ} {ξ R : ℝ}

private lemma slot_log (hB : 0 < B) (hk : B ≤ k) :
    log (↑(2^k*B):ℝ) ≤ 2*k := by
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Real.log_mul (by positivity) (by positivity),
    Real.log_pow]
  have ht : log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) k),
    Real.log_le_self (Nat.cast_nonneg (α:=ℝ) B), Nat.cast_le (α:=ℝ) |>.mpr hk]

private lemma slot_cost (hB : 0 < B) (hH : 0 < H) (hu : 2^k*B ≤ H)
    (hξ : 0 < ξ) (hlog : 128/ξ ≤ log H)
    (hl : log H ^ 2 ≤ (↑(2^k:ℕ):ℝ)) :
    64*log (↑((2^k*B)*H):ℝ) ≤ (↑(2^k:ℕ):ℝ)*ξ := by
  have h₁ := Real.log_le_log (by positivity : 0 < (↑(2^k*B):ℝ)) (Nat.cast_le.mpr hu)
  rw [Nat.cast_mul _ H,Real.log_mul (by positivity) (by positivity)]
  have h₂ := (div_le_iff₀ hξ).mp hlog
  have h₃ := mul_le_mul_of_nonneg_right h₂ (Real.log_nonneg (by exact_mod_cast hH : (1:ℝ) ≤ H))
  linarith only [h₁,h₃,mul_le_mul_of_nonneg_right hl hξ.le]

theorem eventually_slots (hθ : Theta) (hB : 0 < B) (hξ : 0 < ξ) (hξ' : ξ ≤ 1)
    (J L A : ℕ) : ∀ᶠ H : ℕ in atTop, ∀ k ∈ slots H J, Slot B H ξ (log H ^ A) L k := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((eventually_strip hθ hξ hξ').and (dyadic_lower hθ))
  filter_upwards [firstSlot_atTop.eventually_ge_atTop B,slot_power_lower L,
    slot_power_lower 1,slot_power_lower 2, slot_power_lower (A*9+1), slot_power_upper hB J,
    log_atTop.eventually_ge_atTop 3, log_atTop.eventually_ge_atTop (128/ξ),
    log_atTop.eventually_ge_atTop N,eventually_gt_atTop 0] with
    H hJ hL h₁ h₂ hA hub hlog ht hn hH
  intro k hk
  have he := (mem_Ico.mp hk).1
  have hBk : B ≤ k := hJ.trans he
  have hkp : 0 < k := hB.trans_le hBk
  have hp : 2 ≤ 2^k := le_self_pow₀ (by decide) hkp.ne'
  have hx : N ≤ 2^k := by
    have hh := hn.trans (by simpa only [pow_one] using h₁ k he : log H ≤ (↑(2^k:ℕ):ℝ))
    exact_mod_cast hh
  have hx' : 2^k ≤ 2^k*B := Nat.le_mul_of_pos_right _ hB
  have hu : 2*(2^k*B) ≤ H := by
    have hh := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hH : (1:ℝ) ≤ H)
      (by norm_num : (1/100:ℝ) ≤ 1)
    rw [Real.rpow_one] at hh
    exact_mod_cast (hub k hk).trans hh
  have hv := slot_cost hB hH (by omega : 2^k*B ≤ H) hξ ht (h₂ k he)
  have hv' := hv.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hx') hξ.le)
  obtain ⟨hc,hd⟩ := hN _ (hx.trans hx')
  obtain ⟨hc',_⟩ := hN _ hx
  refine ⟨hkp,hp,hL k he,hub k hk,hu,?_,slot_log hB hBk,
    ⟨hp.trans hx',hξ,band_subset ..,band_count (by positivity) (by positivity) hc hv'⟩,
    ⟨hp,hξ,band_subset ..,band_count (by positivity) (by positivity) hc' hv⟩,hd⟩
  apply le_trans _ (hA k he)
  rw [pow_succ' (log (H:ℝ)) (A*9),pow_mul]
  have hpos : 0 < log (H:ℝ) := by linarith
  exact mul_le_mul_of_nonneg_right hlog (by positivity)

end Chowla.Gram
end
end

-- Chowla.Gram.Families
/-! # Simultaneous admissibility of the two prime families -/

noncomputable section
noncomputable section
open Filter Finset
open Real (log)

namespace Chowla.Gram
open Ladder Levels Levels.Band
open Law (primes mem_primes)

variable {B H k L : ℕ} {ξ R : ℝ} {s : Finset ℕ}

lemma dyadic_disjoint {P Q : Finset ℕ} {x y : ℕ}
    (hp : P ⊆ primes x) (hq : Q ⊆ primes y) (hxy : 2*x ≤ y) : Disjoint P Q :=
  disjoint_left.mpr fun _ h h' =>
    (mem_primes.mp (hp h)).1.2.not_ge (hxy.trans (mem_primes.mp (hq h')).1.1)

lemma Slot.separate (hB : 2 ≤ B) : Disjoint (first B H ξ k) (second B H ξ k) :=
  (dyadic_disjoint (band_subset ..) (band_subset ..)
    (show 2*2^k ≤ 2^k*B by rw [mul_comm 2]; exact Nat.mul_le_mul_left _ hB)).symm

lemma family_disjoint (P : ℕ → Finset ℕ) (B : ℕ)
    (hp : ∀ i ∈ s, P i ⊆ primes (2^i*B)) : Set.PairwiseDisjoint (↑s) P := by
  have he (i j : ℕ) (h : i < j) : 2*(2^i*B) ≤ 2^j*B := by
    rw [← Nat.mul_assoc, ← pow_succ']
    exact Nat.mul_le_mul_right B (Nat.pow_le_pow_right (by decide) h)
  intro i hi j hj hij
  rcases lt_or_gt_of_ne hij with h|h
  · exact dyadic_disjoint (hp i hi) (hp j hj) (he i j h)
  · exact (dyadic_disjoint (hp j hj) (hp i hi) (he j i h)).symm

lemma paired_bands (hB : 0 < B) (h : ∀ i ∈ s, Slot B H ξ R L i) :
    Bands s (first B H ξ) (slotWeight ξ) ∧ Bands s (second B H ξ) (slotWeight ξ) := by
  constructor
  · exact ⟨fun i hi => (h i hi).dense.prime, fun i hi => (h i hi).dense.nonempty,
      fun i hi => (h i hi).dense.small,
      family_disjoint _ B (fun i hi => (h i hi).dense.subset),
      fun i hi => (h i hi).dense.lower_weight (h i hi).kpos (h i hi).slope⟩
  · refine ⟨fun i hi => (h i hi).dense'.prime, fun i hi => (h i hi).dense'.nonempty,
      fun i hi => (h i hi).dense'.small,
      family_disjoint _ 1 (fun i hi => by simpa using (h i hi).dense'.subset), ?_⟩
    intro i hi
    refine (h i hi).dense'.lower_weight (h i hi).kpos (le_trans ?_ (h i hi).slope)
    exact Real.log_le_log (by positivity) (Nat.cast_le.mpr (Nat.le_mul_of_pos_right _ hB))

lemma paired_auxiliary (hB : 0 < B) (h : ∀ i ∈ s, Slot B H ξ R L i)
    (hr : 128 * oldBound H * log H ≤ R*ξ) :
    Auxiliary s (first B H ξ) H R ∧ Auxiliary s (second B H ξ) H R := by
  have h₁ (i : ℕ) : 2^i ≤ 2^i*B := Nat.le_mul_of_pos_right _ hB
  have h₂ (i : ℕ) (hi : i ∈ s) : 2^i*B ≤ H :=
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans (h i hi).below
  constructor
  · refine ⟨fun i hi => (h i hi).dense.reciprocal (h₂ i hi) hr, ?_, ?_⟩
    · intro i hi p hp
      have hlow := (mem_primes.mp ((h i hi).dense.subset hp)).1.1
      exact (h i hi).above.trans (Nat.cast_le.mpr ((h₁ i).trans hlow))
    · intro i hi p hp
      exact (mem_primes.mp ((h i hi).dense.subset hp)).1.2.trans_le (h i hi).below
  · refine ⟨fun i hi => (h i hi).dense'.reciprocal ((h₁ i).trans (h₂ i hi)) hr, ?_, ?_⟩
    · intro i hi p hp
      have hlow := (mem_primes.mp ((h i hi).dense'.subset hp)).1.1
      exact (h i hi).above.trans (Nat.cast_le.mpr hlow)
    · intro i hi p hp
      exact (mem_primes.mp ((h i hi).dense'.subset hp)).1.2.trans_le
        ((Nat.mul_le_mul_left 2 (h₁ i)).trans (h i hi).below)

end Chowla.Gram
end
end

-- Chowla.Gram.Schedule
noncomputable section
noncomputable section
open Filter Finset
open Real (log)

namespace Chowla.Gram
open Ladder Levels Levels.Band Levels.Harmonic

variable {W : Waves} {B H L k : ℕ} {δ R X : ℝ}

private lemma choice_at_slot {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀] (hB : 2 ≤ B) (hH : 0 < H)
    (hs : Slot B H (width δ) R L k)
    (ha : Removes W (Wave.weighted H) (first B H (width δ) k) X H (goal δ))
    (hb : Removes W (Wave.weighted H) (second B H (width δ) k) X H (goal δ))
    (hc : Removes W (Wave.weighted H) (first B H (width δ) k) ((B:ℝ)*X) (B*H) (goal δ))
    (hd : Removes W (Wave.weighted H) (second B H (width δ) k) ((B:ℝ)*X) (B*H) (goal δ)) :
    Choice W B H X δ L (512/width δ) (2^k)
      (first B H (width δ) k) (second B H (width δ) k) := by
  have hM : 0 < 2^k*B*H := by positivity
  exact ⟨hs.base, hs.large, hs.small, hs.dense.prime, hs.dense'.prime, hs.dense.nonempty,
    hs.dense'.nonempty, Slot.separate hB, band_range _ _ _, band_range _ _ _,
    band_coprime hM _ _, band_coprime hM _ _, hs.dense.density', hs.dense.cap, hs.count,
    ha,hb,hc,hd⟩

theorem schedule_explicit (hθ : Theta) (hnet : PolyNet W) (hB : 2 ≤ B)
    (hd : Small δ) (L : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ᶠ X : ℝ in atTop, ∀ {φ₀ : ℕ → ℂ} [_σ : Chowla.SignalOn φ₀], ∃ (C : ℕ) (P Q : Finset ℕ),
      Choice W B H X δ L (512/width δ) C P Q := by
  have hB' : 0 < B := by omega
  have hξ : 0 < width δ := pow_pos hd.pos _
  have he := goal_pos δ
  obtain ⟨A,ρ,hρ,hpar⟩ := eventually_parameters hθ hnet hB' hξ he
  obtain ⟨J,hJ⟩ := eventually_slot_sum hξ he
  filter_upwards [hpar, hJ, eventually_slots hθ hB' hξ hd.width_one J L A,
    eventually_gt_atTop 0] with H hp hsum hs hH
  obtain ⟨hwin,hpr,hr,hR⟩ := hp
  obtain ⟨hp,hq⟩ := paired_bands hB' hs
  obtain ⟨hl,hl'⟩ := paired_auxiliary hB' hs hr
  have hw (i : ℕ) (_ : i ∈ slots H J) : 0 ≤ slotWeight (width δ) i :=
    div_nonneg hξ.le (by positivity)
  have hS : 0 < ∑ i ∈ slots H J, slotWeight (width δ) i :=
    pos_of_mul_pos_left ((show (0:ℝ) < 10^6 by norm_num).trans hsum) (sq_nonneg _)
  have hb := weighted_budget hS hsum hR hρ
  filter_upwards [weightedFour hw he.le hp hq hwin hpr hl hl' hb,
    eventually_gt_atTop 0] with X hsel hX
  have hx : X ≤ (B:ℝ)*X := le_mul_of_one_le_left hX.le (by exact_mod_cast hB')
  intro φ₀ σ₀
  obtain ⟨k,hk,ha,hb,hc,hd⟩ := @hsel _ hx _ σ₀
  exact ⟨_,_,_,choice_at_slot hB hH (hs k hk) ha hb hc hd⟩

theorem schedule (hθ : Theta) (hnet : PolyNet W) (hB : 2 ≤ B) (hd : Small δ) (L : ℕ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ H : ℕ in atTop, ∀ᶠ X : ℝ in atTop, ∀ {φ₀ : ℕ → ℂ} [_σ : Chowla.SignalOn φ₀],
      ∃ (C : ℕ) (P Q : Finset ℕ), Choice W B H X δ L κ C P Q :=
  ⟨512 / width δ, div_pos (by norm_num) (pow_pos hd.pos _),
    schedule_explicit hθ hnet hB hd L⟩

end Chowla.Gram
end
end

-- Chowla.Waves.Auxiliary
noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
open scoped Classical ComplexConjugate BigOperators
namespace Chowla.Wave
open Levels Levels.Harmonic Raise

open Law Ladder Band Real

variable {W : Waves} {D H B C L : ℕ} {P Q : Finset ℕ} {κ X δ : ℝ}

theorem Strip.all_lt (s : Strip D H P δ κ) (h : 1 ≤ root H) (hd : Small δ)
    (p : ℕ) (hp : p ∈ P) : p < H := by
  have h₂ : (2:ℝ) ^ width δ ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hd.width_one
  have h₁ := (s.range p hp).2.trans_le (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg D))
  have h₃ : p < 2*D := by rw [mul_comm] at h₁; exact_mod_cast h₁
  exact h₃.trans_le (s.twice h)

theorem strips_eventually (hd : Small δ) (κ : ℝ) (hH : 0 < H) (h : 1 ≤ root H) :
    ∀ᶠ X : ℝ in atTop, ∀ D : ℕ, ∀ P : Finset ℕ, Strip D H P δ κ →
      (stage D H P X δ).Valid ∧ (stage D H P X δ).drift * D^2 ≤ exp (-z δ) := by

  let s := Iic H
  have haux : ∀ᶠ X : ℝ in atTop, ∀ D ∈ s, ∀ P ∈ s.powerset, Strip D H P δ κ →
      (stage D H P X δ).Valid ∧ (stage D H P X δ).drift * D^2 ≤ exp (-z δ) := by
    refine (eventually_all_finset s).mpr fun D _ =>
      (eventually_all_finset s.powerset).mpr fun P _ => ?_
    by_cases hy : Strip D H P δ κ
    · exact (strip_drift hy hd hH _ (exp_pos _)).mono fun X hx _ => hx
    · exact Eventually.of_forall fun _ h' => (hy h').elim
  filter_upwards [haux] with X hx
  intro D P hs
  have ht := hs.twice h
  exact hx D (mem_Iic.mpr (by omega)) P
    (mem_powerset.mpr fun p hp => mem_Iic.mpr (hs.all_lt h hd p hp).le) hs

theorem raised_eventually (hnet : Gram.PolyNet W) (happ : SmallApprox W)
    (hd : Small δ) (hk : 0 < κ) :
    ∃ M : ℕ, ∀ᶠ H : ℕ in atTop, ∀ᶠ X : ℝ in atTop,
      ∀ D : ℕ, log H ^ M ≤ (D:ℝ) → ∀ P : Finset ℕ, Strip D H P δ κ →
        Raised W P X (D*X) H (D*H) (width δ) (z δ) := by
  obtain ⟨L,hL⟩ := happ δ hd κ hk
  obtain ⟨A,hA⟩ := hnet.cover (exp (-z δ)) (exp_pos _)
  refine ⟨max L (degree A), ?_⟩
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have he := hlog.atTop_mul_const (by positivity : 0 < exp (-z δ)^2)
  filter_upwards [hA,hL,root_tendsto.eventually_ge_atTop 1,eventually_ge_atTop 4,
    hlog.eventually_ge_atTop 1,hlog.eventually_ge_atTop (8*κ),he.eventually_ge_atTop 9]
    with H ha hl hr hH h₁ h₂ h₃
  filter_upwards [strips_eventually hd κ (by omega : 0 < H) hr] with X hx
  intro D hD P s
  obtain ⟨hv,hg⟩ := hx D P s

  have hc := strip_budget s hd hr hH h₁ h₂
    ((pow_le_pow_right₀ h₁ (le_max_right L (degree A))).trans hD) h₃ hg
  have hf : Approximation W P (D*H) (exp (-z δ)) := hl D ((pow_le_pow_right₀ h₁ (le_max_left L (degree A))).trans hD) P s
  intro r k a
  exact hv.raised hnet.relative hc ha hf

theorem strip_of_choice {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀] (ch : Gram.Choice W B H X δ L κ C P Q) (hb : 2 ≤ B) :
    Strip (C*B) H P δ κ := by
  have := ch.base
  exact ⟨Nat.mul_pos (by omega) (by omega),ch.prime,ch.nonempty,ch.range,ch.coprime,
    ch.small,ch.count,ch.dense,ch.cap⟩

theorem change_one {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀] (hact : AtLength H) (ch : Gram.Choice W B H X δ L κ C P Q)
    (hd : Small δ) (hb : 2 ≤ B) (hH : 0 < H) (hX : 0 < X) (h : 4 ≤ root H)
    {ρ Y : ℝ} (hs : ShortData W H (short H) δ (root H) ρ)
    (hY : 64 * (short H:ℝ) ≤ Y) (hq : 32 * (Erase.modulus (primes H):ℝ) ≤ Y)
    (hxy : (H:ℝ)*Y ≤ X)
    (hr : Raised W P X ((C*B:ℕ)*X) H ((C*B)*H) (width δ) (z δ)) :
    δ ≤ best W (weighted H) X H 1 →
      goal δ ≤ best W (weighted H) (B*X) (B*H) (target 1 δ) := by
  have hc := ch.base
  have hB : 0 < B := by omega
  have hC : 0 < C := by omega
  have st := strip_of_choice ch hb
  have hroot : 1 ≤ root H := by linarith
  have h₁ := Edge.of_band ch.prime ch.nonempty hX hH st.pos rfl rfl
    (width_nonneg δ) hd.width_one (fun p hp =>
      ⟨by exact_mod_cast (ch.range p hp).1.le,(ch.range p hp).2.le⟩)
  have h₂ := Edge.of_band ch.prime' ch.nonempty' (by positivity : 0 < (B:ℝ)*X)
    (by positivity : 0 < B*H) hC
    (show (↑(C*B):ℝ)*X = C*(B*X) by push_cast; ring)
    (show (C*B)*H = C*(B*H) by ring) (width_nonneg δ) hd.width_one
    (fun p hp => ⟨by exact_mod_cast (ch.range' p hp).1.le,(ch.range' p hp).2.le⟩)

  have htw : (2:ℝ)^width δ ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hd.width_one
  have hup (p : ℕ) (hp : p ∈ P) : p*short H ≤ H := by
    have h₃ := (ch.range p hp).2.le.trans
      (mul_le_mul_of_nonneg_left htw (Nat.cast_nonneg _))
    have h₄ : (p:ℝ) ≤ root H := h₃.trans (by rw [mul_comm]; simpa only [root,Nat.cast_mul, Nat.cast_ofNat] using ch.small)
    exact_mod_cast (mul_le_mul_of_nonneg_right h₄ (Nat.cast_nonneg _)).trans (short_le h)
  have hq' (q : ℕ) (hq : q ∈ Q) : q < H := by
    have h₃ := (ch.range' q hq).2.trans_le
      (mul_le_mul_of_nonneg_left htw (Nat.cast_nonneg _))
    have h₄ : q < 2*C := by rw [mul_comm] at h₃; exact_mod_cast h₃
    exact h₄.trans_le ((Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_right C hB)).trans
      (st.twice hroot))
  have hD : Ladder.Inputs W (weighted H) P Q X (B*X) ((C*B:ℕ)*X) H (B*H)
      ((C*B)*H) δ (goal δ) :=
    ⟨h₁,h₂,ch.separate,fun p hp => weighted_sign hact (ch.prime p hp) (st.all_lt hroot hd p hp),
     fun q hq => weighted_sign hact (ch.prime' q hq) (hq' q hq),hd,hH,by positivity,le_rfl,
     hs.bound ch.prime ch.nonempty hup hxy hY hq,ch.remove,ch.cross₁,ch.cross₂,hr⟩
  exact hD.change le_rfl (by norm_num)

theorem change (hθ : Theta) {A : Source} (hnet : Gram.PolyNet A.system)
    (happ : SmallApprox A.system) : Change A := by
  intro δ hd B hb
  have hB : 0 < B := by omega
  have hk : 0 < 512/width δ := div_pos (by norm_num) (pow_pos hd.pos _)
  obtain ⟨M,hM⟩ := raised_eventually hnet happ hd hk
  filter_upwards [hM,Gram.schedule_explicit hθ hnet hb hd M,
    root_tendsto.eventually_ge_atTop 4, eventually_gt_atTop 0,short_eventually hnet hd.pos]
    with H hm hs hr hH hu
  obtain ⟨ρ,hρ⟩ := hu
  refine ⟨hρ.nonempty,?_⟩
  let Y := max (64 * (short H:ℝ)) (32 * (Erase.modulus (primes H):ℝ))
  filter_upwards [hs,hm,eventually_ge_atTop (H*Y),eventually_gt_atTop 0] with X hx h₁ h₂ h₃
  intro φ₀ σ₀ hact
  obtain ⟨C,P,Q,ch⟩ := @hx _ σ₀
  have h₄ : log H ^ M ≤ (↑(C*B):ℝ) := ch.large.trans
    (by exact_mod_cast Nat.le_mul_of_pos_right C hB)
  refine change_one hact ch hd hb hH h₃ hr hρ (le_max_left ..) (le_max_right ..) h₂ ?_
  intro s k a
  exact h₁ (C*B) h₄ P (strip_of_choice ch hb)

end Chowla.Wave
end
end

-- Chowla.Horizontal.One
/-! # Horizontal elimination for an individual significant block -/

noncomputable section

open OAI.Erdos3 Module Finset Real
open scoped TensorProduct
namespace Chowla.Horizontal
open Direct Terminal Levels

variable {s d e A a u : ℕ} {p q : ℝ}
  {G : Geometry s d} {χ : G.L →ₗ[ℚ] ℚ} {hc : Subdirect.Horizontal χ}
  {E : RationalFilteredNilmanifold (kernel hc) s e}
  [TopologicalSpace (ℝ ⊗[ℚ] (kernel hc))] [IsTopologicalAddGroup (ℝ ⊗[ℚ] (kernel hc))]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] (kernel hc))] [T2Space (ℝ ⊗[ℚ] (kernel hc))]

def lowerGeometry (E : RationalFilteredNilmanifold (kernel hc) s e) (A : ℕ) :
    Geometry (step s A) e :=
  { L := kernel hc
    model := slowModel E (s*(s+A+1)) }

/-- All geometry used to descend is fixed before selecting the test
or choosing its rational polynomial. -/
theorem one {D : Scene} {f : Word} {T : Nil G}
    (hE : Common G.model p hc E) (hp : 0 ≤ p) (hq : cost a (s+A) p ≤ q)
    (hL : PullBound G.model p a)
    {U : G.L} {k : ℕ} (hU : χ U = 1) (hk : 0 < k) (hk' : (k:ℝ) ≤ exp (p+1))
    (hu : ∀ i, RationalHeightLE (G.model.basis.repr U i) ⌈exp p⌉₊)
    (hg : (fun i => G.model.basis.repr U i) ∈ denominatorGrid k)
    (hf : Native G D.h p u f T) (hl : D.Large (exp p) u f)
    (ha : Approx χ T A u D.h (exp p)) :
    ∃ g, NativeTest (lowerGeometry (G := G) E A) D.h q u g ∧ D.Large (exp q) u g := by
  obtain ⟨R,m,hm,hmp,hR⟩ := ha
  obtain ⟨P,hP,he,hv⟩ := residual hU T.orbit R hm hR
  have hM := period_bound hf.complexity.1 hk' hmp
  obtain ⟨_,hperiod,hsize⟩ := price hp hq hM
  choose S hs hn hem using component hE hp hq hL T hf.complexity hU hu hg hk hm hM R hP he hv
  have hm' := Nat.mul_pos (Nat.mul_pos G.model.grid_pos hk) hm
  exact piece_select (E := lowerGeometry (G := G) E A)
    (parts_pos _ _) hm' hf hl (exp_pos p).le (exp_pos _).le
    (err_bound hp) hperiod hsize S hs (fun i => (hn i).trans_le hf.norm) hem

end Chowla.Horizontal
end

-- Chowla.Horizontal.Descent
noncomputable section
open OAI.Erdos3 Module Finset Real Filter
open scoped TensorProduct
namespace Chowla.Horizontal


open Direct Terminal

variable {s d a A : ℕ} {D : Scene} {p q : ℝ}

theorem geometry_of_many {G : Geometry s d} {χ : G.L →ₗ[ℚ] ℚ}
    (hy : 0 < D.Y)
    (h : D.Many (exp p) (fun u f => ∃ T : Nil G, Native G D.h p u f T ∧
      Approx χ T A u D.h (exp p))) :
    G.model.GeometryComplexityLE p := by
  obtain ⟨V,_,hs,hV⟩ := h.data
  have hn : V.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero,mul_zero] at hs
    exact hy.not_ge hs
  obtain ⟨u,hu⟩ := hn
  obtain ⟨_,⟨_,hf,_⟩,_⟩ := hV u hu
  exact hf.complexity.1

theorem many (G : Geometry s d) (χ : G.L →ₗ[ℚ] ℚ)
    (hc : Subdirect.Horizontal χ) (hn : χ ≠ 0)
    (hb : ∀ i, rationalLogHeight (χ (G.model.basis i)) ≤ p)
    (hy : 0 < D.Y) (hp : 0 ≤ p) (hq : cost a (s+A) p ≤ q)
    (hL : G.model.GeometryComplexityLE p → PullBound G.model p a)
    (h : D.Many (exp p) (fun u f => ∃ T : Nil G, Native G D.h p u f T ∧
      Approx χ T A u D.h (exp p))) :
    ∃ d' : ℕ, d' < d ∧ ∃ G' : Geometry (step s A) d',
      D.Many (exp q) (NativeTest G' D.h q) := by
  have hD := geometry_of_many hy h
  obtain ⟨U,k,hU,hk,hk',hu,hg⟩ := pivot G.model.basis hn hp hb
  obtain ⟨E,hl,hE,he⟩ := model G.model hc hp hD hb hU hu
  have hdim := kernel_lt G.model hc hn
  have hcommon : Common G.model p hc E := ⟨hdim,hl,hE,he⟩
  let : FiniteDimensional ℚ (kernel hc) := E.basis.finiteDimensional_of_finite
  let := moduleTopology ℝ (ℝ ⊗[ℚ] (kernel hc))
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] (kernel hc)) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let : T2Space (ℝ ⊗[ℚ] (kernel hc)) := realification_moduleTopology_t2 E.basis
  have hpq : p ≤ q := (price hp hq (M := 0) (by rw [Nat.cast_zero]; exact (exp_pos _).le)).1
  refine ⟨_,hdim,lowerGeometry (G := G) E A,h.transfer (exp_le_exp.mpr hpq) ?_⟩
  rintro u f hlarge ⟨T,hf,ha⟩
  exact one hcommon hp hq (hL hD) hU hk hk' hu hg hf hlarge ha

theorem descent (a b B C : ℝ) (j s d k A : ℕ) :
    ∃ k' : ℕ, ∀ᶠ D in scenes a b B C j,
      ∀ (G : Geometry s d) (χ : G.L →ₗ[ℚ] ℚ), Subdirect.Horizontal χ → χ ≠ 0 →
        (∀ i, rationalLogHeight (χ (G.model.basis i)) ≤ log (boost D.x k)) →
        D.Many (boost D.x k) (fun u f => ∃ T : Nil G,
          Native G D.h (log (boost D.x k)) u f T ∧ Approx χ T A u D.h (boost D.x k)) →
        ∃ d' : ℕ, d' < d ∧ ∃ G' : Geometry (step s A) d',
          D.Many (boost D.x k') (NativeTest G' D.h (log (boost D.x k'))) := by
  obtain ⟨r,hL⟩ := pull_bound s
  obtain ⟨m,_,hm⟩ := uniform_cost r (s+A)
  refine ⟨(k+1)*m,?_⟩
  filter_upwards [window,large_x.eventually (boost_comp k m)] with D hw hcost
  intro G χ hc hn hb hmany
  have hp := log_nonneg hmany.one
  have hq := (hm _ hp).trans hcost
  have he := exp_log (boost_pos D.x k)
  have h := many G χ hc hn hb (Scene.y_pos hw.1) hp hq (hL G.model _ hp)
    (by simpa only [he] using hmany)
  simpa only [exp_log (boost_pos D.x ((k+1)*m))] using h

end Chowla.Horizontal
end

-- Chowla.Horizontal.Elimination
noncomputable section
open Filter
namespace Chowla.Horizontal


open Terminal

theorem elimination (a b B C : ℝ) (j s d : ℕ) :
    Elimination (scenes a b B C j) s d := by
  intro A k _
  obtain ⟨K,hK⟩ := descent a b B C j s d k A
  refine ⟨step s A,K,?_⟩
  filter_upwards [hK] with D h
  intro G χ hc hn hb hm
  obtain ⟨e,he,G',hg⟩ := h G χ hc hn hb hm
  exact ⟨step s A,e,le_rfl,he,G',hg⟩

end Chowla.Horizontal
end

-- Chowla.Forbidden.Projection
/-! # The projected polynomial identity in a horizontal direction -/

noncomputable section

noncomputable section
open Finset OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open OAI.Erdos3.VectorPolynomial Real
open scoped TensorProduct
namespace Chowla.Forbidden
open Direct Terminal StepDrop Pair Subdirect

private lemma substitute_real {V : Type*} [AddCommGroup V] [Module ℚ V] [Module ℝ V]
    [IsScalarTower ℚ ℝ V] (a b : ℚ) (t : ℝ) (P : VectorPolynomial Unit ℚ V) :
    eval₂ (fun _ => t) (substitute (lin a b) P) =
      eval₂ (fun _ => (a:ℝ) + (b:ℝ)*t) P := by
  have he :
      (fun i => MvPolynomial.aeval (fun _ : Unit => t) (lin a b i)) =
      (fun _ : Unit => (a:ℝ) + (b:ℝ)*t) := by
    funext i
    simp [lin]
  rw [← he]
  induction P using TensorProduct.inductionOn with
  | tmul q v =>
    simp only [substitute_tmul,eval₂_tmul]
    rw [MvPolynomial.comp_aeval_apply]
  | add P Q hP hQ => simp only [map_add,hP,hQ]

variable {s d b q : ℕ} {G : Geometry s d} {i : Bool}
  {χ : G.L →ₗ[ℚ] ℚ} {g E B V : JointPath G} {T : Nil G}
  {K : LieSubalgebra ℚ (Bool → G.L)}

def component {L : Type*} [LieRing L] [LieAlgebra ℚ L] (i : Bool)
    (χ : L →ₗ[ℚ] ℚ) : (ℝ ⊗[ℚ] (Bool → L)) →ₗ[ℝ] ℝ :=
  (realForm χ).comp (realificationLieHom (liePiEval (M:=fun _ : Bool => L) i)).toLinearMap

def value (i : Bool) (χ : G.L →ₗ[ℚ] ℚ) (g : JointPath G) (t : ℝ) : ℝ :=
  component i χ (eval₂ (fun _ => t) g.coord.val)

lemma aligned_value (a : Aligned G g i b q T) (χ : G.L →ₗ[ℚ] ℚ) (t : ℝ) :
    value i χ g (t-b) = orbit χ T (q*t) := by
  unfold value component
  rw [LinearMap.comp_apply,← eval₂_map]
  unfold Aligned at a
  rw [a]
  rw [pull_log,substitute_real]
  push_cast
  rw [show (q:ℝ)*b + q*(t-b) = q*t by ring]
  rfl

lemma value_mul (hs : 1 ≤ s) (hχ : Subdirect.Horizontal χ)
    (i : Bool) (g g' : JointPath G) (t : ℝ) :
    value i χ (g*g') t = value i χ g t + value i χ g' t := by
  let F := (square G).filtration.realification
  let φ := (F.polynomialOrbitRealEval wt (fun _ : Unit => t)).comp
    (F.polynomialOrbitCoordinates wt).symm.toMonoidHom
  have hl : ∀ x y : ℝ ⊗[ℚ] (Bool → G.L), (component i χ).restrictScalars ℚ ⁅x,y⁆ = 0 := by
    intro x y
    change realForm χ (realificationLieHom (liePiEval (M:=fun _ : Bool => G.L) i) ⁅x,y⁆) = 0
    rw [LieHom.map_lie,realForm_lie hχ]
  change component i χ (φ (g*g')).coord =
    component i χ (φ g).coord + component i χ (φ g').coord
  rw [map_mul]
  exact linearMap_lieBCH_eq_add _ hl hs _ _

lemma vanishes (hk : ∀ x ∈ realificationLieSubalgebra K, Subdirect.realForm χ
    (realificationLieHom (liePiEval (M:=fun _ : Bool => G.L) i) x) = 0)
    (hb : Inside (square G) K B) (t : ℝ) : value i χ B t = 0 :=
  hk _ (eval₂_mem_of_coefficients (realificationLieSubalgebra K).toSubmodule
    B.coord.val hb (fun _ : Unit => t))

/-- Moving the grid by an arbitrary integer leaves its denominator unchanged. -/
lemma translate_grid {m : ℕ}
    (hg : (square G).filtration.PolynomialRationalGrid (square G).basis wt m V)
    (b : ℕ) (i : Bool) (χ : G.L →ₗ[ℚ] ℚ) :
    ∃ V' : JointPath G, (square G).filtration.PolynomialRationalGrid (square G).basis wt m V' ∧
      ∀ t : ℝ, value i χ V (t-b) = value i χ V' t := by
  refine ⟨pull (square G).filtration.realification (-(b:ℚ)) 1 V,?_,?_⟩
  · simpa using back_grid (square G).filtration (square G).basis (b:ℤ) 1 one_pos m V hg
  intro t
  rw [value,value,pull_log,substitute_real]
  simp only [Rat.cast_neg,Rat.cast_natCast,Rat.cast_one,one_mul,sub_eq_add_neg,
    (add_comm) (-(b:ℝ)) t]

/-- The projected comparison is the sum of a local slow term and a rational
polynomial on the global cofactor coordinate. -/
theorem decomposition (hs : 1 ≤ s) (hχ : Subdirect.Horizontal χ)
    (hk : ∀ x ∈ realificationLieSubalgebra K, Subdirect.realForm χ
      (realificationLieHom (liePiEval (M:=fun _ : Bool => G.L) i) x) = 0)
    (he : E*B*V = g) (hB : Inside (square G) K B)
    (ha : Aligned G g i b q T) (t : ℝ) :
    orbit χ T (q*t) = value i χ E (t-b) + value i χ V (t-b) := by
  rw [← aligned_value ha,← he,value_mul hs hχ,value_mul hs hχ,vanishes hk hB,add_zero]

lemma value_sum (i : Bool) (χ : G.L →ₗ[ℚ] ℚ) (g : JointPath G) (t : ℝ) :
    value i χ g t =
      ∑ n ∈ range (s+1), component i χ
        (coefficients g.coord.val (Finsupp.single () n)) * t^n := by
  have hg : DegreeLE wt s g.coord.val :=
    (((square G).filtration.realification.polynomialOrbitCoordinates wt).symm g).degreeLE
  conv_lhs => rw [value,OrbitNet.univariate_sum _ hg]
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [map_sum,eval₂_monomial,map_smul,smul_eq_mul]
  refine sum_congr rfl fun n _ => ?_
  rw [Finsupp.prod_single_index (by simp),mul_comm]

end Chowla.Forbidden
end
end

-- Chowla.Forbidden.Aligned
/-! # Scalar slow bounds and common integral coefficients after projection -/

noncomputable section

noncomputable section
open Finset OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open OAI.Erdos3.VectorPolynomial Real
open scoped TensorProduct
namespace Chowla.Forbidden
open Direct Terminal StepDrop Pair PrimeTwist.Spectrum

variable {s d m : ℕ} {G : Geometry s d} {χ : G.L →ₗ[ℚ] ℚ}
  {E V : JointPath G} {p r H : ℝ}

theorem value_grid (i : Bool) (χ : G.L →ₗ[ℚ] ℚ) (hm : 0 < m)
    (hV : (square G).filtration.PolynomialRationalGrid (square G).basis wt m V) :
    ∃ D : ℕ → ℤ, ∀ t : ℝ,
      ((m * arrayDenominator (fun j => χ (G.model.basis j)):ℕ):ℝ) * value i χ V t =
        rightEval s D t := by
  have hc (n : ℕ) : ∃ a : ℤ,
      ((m * arrayDenominator (fun j => χ (G.model.basis j)):ℕ):ℝ) *
        component i χ (coefficients V.coord.val (Finsupp.single () n)) = a :=
    form_grid G.model.basis χ _ hm (fun j => proj_grid hm hV i j n)
  choose D hD using hc
  refine ⟨D,fun t => ?_⟩
  rw [value_sum,rightEval,coeffEval,mul_sum]
  exact sum_congr rfl fun n _ => by rw [← mul_assoc,hD]

theorem value_slow (i : Bool) (hH : 0 < H)
    (hr : ∀ j, rationalLogHeight (χ (G.model.basis j)) ≤ r)
    (hE : (square G).filtration.PolynomialSlowBound (square G).basis wt (fun _ => H)
      (exp p) E) {t : ℝ} (ht : |t| ≤ 2*H) :
    |value i χ E t| ≤ terms s * (d*(exp p * exp r)) := by
  let c (n : ℕ) := component i χ (coefficients E.coord.val (Finsupp.single () n))
  have hc (n : ℕ) : |c n| * H^n ≤ d*(exp p * exp r) :=
    form_slow G.model.basis χ _ hr (by positivity) (fun j => proj_slow hH hE i j n)
  rw [value_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _n ∈ range (s+1), d*(exp p * exp r)*2^s := by
      refine sum_le_sum fun n hn => ?_
      rw [abs_mul,abs_pow]
      have hpow : |t|^n ≤ H^n * 2^s := by
        calc
          _ ≤ (2*H)^n := pow_le_pow_left₀ (abs_nonneg _) ht _
          _ = H^n * 2^n := by rw [mul_pow,mul_comm]
          _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num)
            (Nat.le_of_lt_succ (mem_range.mp hn))) (by positivity)
      exact (mul_le_mul_of_nonneg_left hpow (abs_nonneg (c n))).trans (by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hc n) (by positivity))
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul,terms]; push_cast; ring

/-- On a projected edge with a horizontal annihilator, the cofactor
approximation has a common denominator. The bounds on its size and on
the error are independent of the edge scale and the position. -/
theorem aligned (s : ℕ) (hs : 1 ≤ s) : ∃ C : ℕ, 2 ≤ C ∧ AlignedBound s C := by
  obtain ⟨C,hC,hcost⟩ := loss_bound s
  refine ⟨C,hC,?_⟩
  intro d G u h b q Q p i T χ K g hp hd hQ hq hh hb hu hχ hr hk hS ha
  obtain ⟨E,B,V,m,he,hE,hm,hm',hV,hB⟩ := hS
  obtain ⟨V',hV',hv⟩ := translate_grid hV b i χ
  obtain ⟨D,hD⟩ := value_grid i χ hm hV'
  let M := m * arrayDenominator (fun j => χ (G.model.basis j))
  have hM : 0 < M := Nat.mul_pos hm (arrayDenominator_pos _)
  have hM' : (M:ℝ) ≤ exp p * exp (d*(p+2)^30) := by
    dsimp only [M]
    rw [Nat.cast_mul]
    exact mul_le_mul hm' (denominator G.model.basis χ hr) (Nat.cast_nonneg _) (exp_nonneg _)
  have hL := loss_controls s hp hd hM'
  have ht := exp_le_exp.mpr (hcost p hp)
  have hw : 0 < MarkedGraph.width h Q := by unfold MarkedGraph.width; positivity
  refine ⟨D,M,hM,hL.1.trans ht,?_⟩
  intro t ht'
  have ha' := decomposition hs hχ hk he hB ha t
  change |(M:ℝ) * orbit χ T ((q:ℝ)*t) - rightEval s D t| ≤ _
  have hD' : rightEval s D t = (M:ℝ)*value i χ V' t := (hD t).symm
  rw [ha',hv t,hD',mul_add,add_sub_cancel_right,abs_mul,abs_of_pos (Nat.cast_pos.mpr hM)]
  have he' := value_slow i hw hr hE (doubled hQ hq hb hu ht')
  exact (mul_le_mul_of_nonneg_left he' (Nat.cast_nonneg _)).trans (hL.2.trans ht)

end Chowla.Forbidden
end
end

-- Chowla.Abelian.Rates
/-! # Rate bookkeeping for the scalar terminal estimate

The inverse bias T absorbs both period bounds. The polynomial graph
comparison is used at inverse density R = T^K, with losses A R^L.
One more rate exponent dominates all these fixed powers.
-/

noncomputable section
noncomputable section
open Filter

namespace Chowla.Abelian
open Terminal MarkedGraph

variable {a b B C A T t : ℝ} {j r k K L : ℕ}

def price (A R : ℝ) (L : ℕ) := A/(1/R)^L

lemma price_eq (A R : ℝ) (L : ℕ) : price A R L = A * R^L := by
  rw [price,one_div,inv_pow,div_inv_eq_mul]

lemma price_large {R : ℝ} (ha : 1 ≤ A) (hr : 1 ≤ R) :
    1 ≤ price A R L := by
  rw [price_eq]
  exact one_le_mul_of_one_le_of_one_le ha (one_le_pow₀ hr)

lemma price_bound (hT : 900 < T) (ha : 1 ≤ A) (ha' : A ≤ T) (K L : ℕ) :
    let M := price A (T^K) L
    100*T*M*(1+8*(M*T^K)) < T^(2+2*(1+K*L)+K) := by
  let M := price A (T^K) L
  have ht : 1 ≤ T := by linarith
  have hm : 1 ≤ M := price_large ha (one_le_pow₀ ht)
  have h₁ : M ≤ T^(1+K*L) := by
    rw [show M = _ from price_eq A (T^K) L,← pow_mul,pow_add,pow_one]
    exact mul_le_mul_of_nonneg_right ha' (by positivity)
  have h₂ := one_le_mul_of_one_le_of_one_le hm (one_le_pow₀ ht (n := K))
  calc
    _ ≤ 100*T*M*(9*(M*T^K)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 900*T*M^2*T^K := by ring
    _ < T*T*M^2*T^K := by gcongr
    _ ≤ T*T*(T^(1+K*L))^2*T^K := by gcongr
    _ = _ := by
      conv_rhs => rw [pow_add,pow_add,mul_comm 2 (1+K*L),pow_mul]
      rw [sq T]

/-- All scalar hypotheses used after extracting the graph. -/
structure Room (D : Scene) (k s : ℕ) (T R M t : ℝ) : Prop where
  two : 2 ≤ T
  one : 1 ≤ R
  loss : 1 ≤ M
  card : 0 < D.U.card
  density : (D.U.card:ℝ)^(-t) ≤ 1/R
  scale : Scale D.X D.h D.Q
  enough : R ≤ width D.h D.Q
  long : (D.Q:ℝ)^5 * R ≤ 100 * D.h
  freq : 8*(M*R*D.Y^(k+1)) ≤ (D.X:ℝ)^s
  saving : 100*T*M*(1+8*(M*R)) < rate D.x s

theorem room_eventually (hb : 0 < b) (ht : 0 < t) (ha : 1 ≤ A)
    (hr : 0 < r) (k K L : ℕ) :
    ∀ᶠ D in scenes a b B C j,
      Room D k (max (r+1) (k+2)) (rate D.x r) ((rate D.x r)^K)
        (price A ((rate D.x r)^K) L) t := by
  let J := 2+2*(1+K*L)+K
  filter_upwards [scene_scale,(rate_tendsto hr).eventually_gt_atTop 900,
    (rate_tendsto hr).eventually_ge_atTop A,
    log_rad_tendsto.eventually_ge_atTop (J:ℝ),log_rad_tendsto.eventually_ge_atTop (K:ℝ),
    log_rad_tendsto.eventually_ge_atTop 1,rate_lt_Q hb (r+1),
    rate_card hb (r+1) ht,Q_five_rate hb (r+1)] with D hs hT₁ hT₂ hl hk hlog hq hc hlong
  let T := rate D.x r
  let R := T^K
  let M := price A R L
  have hT : 2 ≤ T := by change 900 < T at hT₁;linarith
  have hp : 1 ≤ T := by linarith
  have hR : 1 ≤ R := one_le_pow₀ hp
  have hM : 1 ≤ M := price_large ha hR
  have hR' : R ≤ rate D.x (r+1) := rate_nat_pow hk (zero_le_one.trans hlog) r
  have hu : 0 < D.U.card := by
    by_contra! hu'
    have hzero : D.U.card = 0 := Nat.eq_zero_of_le_zero hu'
    rw [hzero,Nat.cast_zero,Real.zero_rpow ht.ne'] at hc
    exact (rate_pos ..).not_ge hc
  have he : (D.U.card:ℝ)^(-t) ≤ 1/R := by
    rw [Real.rpow_neg (by positivity),one_div]
    exact inv_anti₀ (zero_lt_one.trans_le hR) (hR'.trans hc)
  have hh : (D.Q:ℝ)^5 * R ≤ D.h :=
    (mul_le_mul_of_nonneg_left hR' (by positivity)).trans hlong
  have hw : R ≤ width D.h D.Q := by
    rw [width,le_div_iff₀ hs.qpos,mul_comm]
    exact (mul_le_mul_of_nonneg_right (le_self_pow₀ hs.one (by decide : 5 ≠ 0))
      (zero_le_one.trans hR)).trans hh
  have hsmall : 100*T*M*(1+8*(M*R)) < rate D.x (r+1) :=
    (price_bound hT₁ ha hT₂ K L).trans_le (rate_nat_pow hl (zero_le_one.trans hlog) r)
  refine ⟨hT,hR,hM,hu,he,hs,hw,hh.trans ?_,?_,hsmall.trans_le
    (rate_mono hlog (le_max_left _ _))⟩
  · linarith [Nat.cast_nonneg (α := ℝ) D.h]
  · have hm : 8*(M*R) ≤ (D.X:ℝ) := by
      have hm₁ : 1 ≤ 100*T*M := one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by norm_num) hp) hM
      have hm₂ : 8*(M*R) ≤ 100*T*M*(1+8*(M*R)) := by
        exact (le_add_of_nonneg_left zero_le_one).trans
          (le_mul_of_one_le_left (by positivity) hm₁)
      exact hm₂.trans ((hsmall.trans hq).le.trans hs.qx)
    have hx : 1 ≤ (D.X:ℝ) := by exact_mod_cast hs.xpos
    have hy : D.Y ≤ (D.X:ℝ) :=
      div_le_self (Nat.cast_nonneg _) (one_le_mul_of_one_le_of_one_le (by norm_num)
        (by exact_mod_cast hs.pos : (1:ℝ) ≤ D.h))
    have hy' : 0 < D.Y := hs.ypos
    rw [← mul_assoc]
    refine (mul_le_mul hm (pow_le_pow_left₀ hy'.le hy (k+1)) (by positivity)
      (Nat.cast_nonneg _)).trans ?_
    rw [← pow_succ']
    exact pow_le_pow_right₀ hx (le_max_right _ _)

end Chowla.Abelian
end
end

-- Chowla.Abelian.Assembly
/-! # Combining the scalar graph comparison with the twist estimate

The order used for the eventual estimates is fixed before the scene is
chosen. The graph and the whole collection of tests can then depend on
that scene.
-/

noncomputable section
noncomputable section
open Filter Finset
open scoped Classical

namespace Chowla.Terminal

open Lift.Poly (LipschitzTheorem)

variable {a b B C : ℝ}

/-- The terminal obstruction for a polynomial phase on every retained
block, assuming the comparison theorem for the increased degree. -/
theorem abelian_of_comparison
    (hGRH : ErdosGRH.DirichletLNonvanishingRightOfHalf)
    (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C)
    (j d k : ℕ) (hcomp : LipschitzTheorem.{0} (d+1) 1) :
    ∀ᶠ D in scenes a b B C j, ¬ D.Many (rate D.x k)
      (fun u f => ∃ P, Abelian.Test d D.h u (rate D.x k) P f) := by
  obtain ⟨A,L,t,hA,ht,hcomp⟩ := hcomp
  obtain ⟨K,_,hselect⟩ := Abelian.common.{0} (d+1)
  let r := k+1+2
  let s := max (r+1) (d+1+2)
  have hb' : 0 < b := by linarith
  have hroom := Abelian.room_eventually (a := a) (B := B) (C := C) (j := j)
    hb' ht hA (by unfold r; omega : 0 < r) (d+1) K L
  filter_upwards [hroom,abelian_graph ha hb hB hC j (d+1) (k+1) r (by omega) (by omega),
    log_rad_tendsto.eventually_ge_atTop 1,logY_power_Q 1000000 (by simpa using hb),
    Q_power 3,(Y_tendsto hb').eventually hcomp,
    archimedean hGRH ha (by linarith : 100 ≤ b) s] with D H hg hr hlog hq hc har
  intro hmany
  let T := rate D.x r
  let R := T^K
  have h₁ := rate_mono hr (show k ≤ k+1 by omega)
  have h₂ : rate D.x (k+1) ≤ T := rate_mono hr (by unfold r;omega)
  have hnew : D.Many (rate D.x (k+1))
      (fun u f => ∃ P, Abelian.Test (d+1) D.h u T P f) := by
    apply hmany.transfer h₁
    rintro u f hl ⟨P,hp⟩
    exact ⟨f,⟨P,hp.degree.trans (Nat.le_succ _),(hp.mono (h₁.trans h₂)).data⟩,hl.mono h₁⟩
  obtain ⟨V,f,E,hf,hv,hcnt,he⟩ := hnew.graphical hg
  have : Nonempty V := by
    have hc' : 0 < V.card := by
      by_contra! hm
      rw [Nat.eq_zero_of_le_zero hm,Nat.cast_zero,mul_zero] at hcnt
      exact H.scale.ypos.not_ge hcnt
    exact (card_pos.mp hc').to_subtype
  choose P hP using fun i => (hf i).1
  obtain ⟨F,b₀,hpos,hbal,hden,hb₀,hb₀',hco⟩ :=
    hselect H.scale H.two H.enough he hP
  have hb₀'' : (b₀:ℝ) ≤ 1/(1/R)^1 := by
    rw [pow_one,one_div,one_div,inv_inv]
    exact hb₀'
  have hden' := H.density
  have hpr := hpos
  rw [D.dyadic] at hpr hden hden'
  have hsmall : 1/R ≤ 1 := by
    rw [one_div]
    exact inv_le_one_of_one_le₀ H.one
  have hsync := hc D.Q hlog hq (f := P) (h := (100*D.h:ℝ)) (δ := 1/R) (E₀ := R)
    (b₀ := b₀) hpr hbal H.one H.long hden' hsmall hden hb₀ hb₀''
    (fun i => (hP i).degree) hco
  rw [← D.dyadic] at hsync
  exact Abelian.synchronized_impossible H.scale har H.card hv hP
    (fun i => (hf i).2.mono h₂) hpos (by linarith [H.two]) H.loss H.one
    H.freq H.saving hsync

end Chowla.Terminal
end
end

-- Chowla.Terminal.Induction
noncomputable section
noncomputable section
namespace Chowla.Terminal
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open OAI.Erdos3.VectorPolynomial Module Real
open Direct StepDrop Chowla.Pair
open scoped TensorProduct Classical

variable {s d m : ℕ} {G : Geometry s d} {H p : ℝ}

open Finset Filter Levels MarkedGraph Ladder

variable {D : Scene} {V : Finset ℕ} {k l A : ℕ} {ι : Type*}

variable {a b B C : ℝ} {j : ℕ}

section


structure Inputs (F : Filter Scene) : Prop where
  detector : ∀ s : ℕ, NativeDetector s
  vertical : ∀ s : ℕ, ∃ c : ℕ, 2 ≤ c ∧ Chowla.Vertical.Reduction s c
  pair : ∀ s : ℕ, ∃ c : ℕ, 2 ≤ c ∧ Pair.Comparison s c
  scalar : ∀ d : ℕ, Lift.Poly.LipschitzTheorem.{0} (d+1) 1
  alignment : ∀ s : ℕ, 1 ≤ s → ∃ c : ℕ, 2 ≤ c ∧ Forbidden.AlignedBound s c
  projection : ∀ s d : ℕ, 2 ≤ s → Projection F s d
  elimination : ∀ s d : ℕ, 2 ≤ s → Elimination F s d

theorem Inputs.vertical_drop (h : Inputs (scenes a b B C j))
    (hb : 0 < b) (s d k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    ∃ S K : ℕ, ∀ᶠ D in scenes a b B C j,
      ∀ G : Geometry s d, VerticalGraph D G k n → Drop D d S K := by
  by_cases hs : 2 ≤ s
  · obtain ⟨c,_,hc⟩ := h.alignment s (by omega)
    exact Terminal.vertical_drop hb s d k n c hk hn
      (h.elimination s d hs) (h.projection s d hs) hc
  · exact ⟨0,0,Eventually.of_forall (fun _ _ hG => (hs hG.step).elim)⟩

end

theorem Inputs.descent (h : Inputs (scenes a b B C j))
    (hGRH : ErdosGRH.DirichletLNonvanishingRightOfHalf)
    (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C) :
    Descent (scenes a b B C j) := by
  intro s d k _
  obtain ⟨A,hA,hc⟩ := h.pair s
  obtain ⟨F,hF,hred⟩ := h.vertical s
  let K := ((k+1)*12+1)*F
  have hK : 1 ≤ K := Nat.mul_pos (Nat.succ_pos _) (by omega)
  obtain ⟨S,M,hv⟩ := h.vertical_drop (by linarith) s d K A hK (by omega)
  refine ⟨max s S,max K M,hK.trans (le_max_left ..),?_⟩
  filter_upwards [log_rad_tendsto.eventually_ge_atTop 1,hv,
    abelian_of_comparison hGRH ha hb hB hC j (s+1) K (h.scalar (s+1)),
    vertical_cases ha hb hB hC j s d A F k hF hred hc (h.detector s)]
    with D hx hv ha' hcases
  intro G hbad
  rcases hcases G hbad with hscalar | hdrop | ⟨G',hgraph⟩
  · exact (ha' hscalar).elim
  · exact hdrop.mono hx (le_max_left ..) (le_max_left ..)
  · exact (hv G' hgraph).mono hx (le_max_right ..) (le_max_right ..)

theorem all_descent (hGRH : ErdosGRH.DirichletLNonvanishingRightOfHalf)
    (hb : 1000000 ≤ b)
    (h : ∀ (a B C : ℝ) (j : ℕ), 0 < a → b ≤ B → 0 < C → Inputs (scenes a b B C j)) :
    AllDescent b := by
  intro a B ha hB
  exact Eventually.of_forall fun j C hC =>
    (h a B C j ha hB hC).descent hGRH ha hb hB hC

end Chowla.Terminal
end
end

-- Chowla.Terminal.Proof
noncomputable section
namespace Chowla.Terminal
open MarkedGraph

theorem terminal_estimate (hGRH : ErdosGRH.DirichletLNonvanishingRightOfHalf) : Minimax.TerminalBound := by
  have hb : (1000000 : ℝ) ≤ 1000000 := le_rfl
  have hd : AllDescent 1000000 := by
    refine all_descent hGRH hb ?_
    intro a B C j _ _ _
    exact {
      detector := intrinsic_detector
      vertical := Vertical.reduction
      pair := fun s => by
        obtain ⟨c,hc,h⟩ := StepDrop.criterion.{0} s
        exact Pair.comparison hc h
      scalar := fun d => Lift.Poly.lipschitz.{0} hGRH (d+1) 1
      alignment := Forbidden.aligned
      projection := fun s d _ => PrimeTwist.Spectrum.projection hGRH hb s d
      elimination := fun s d _ => Horizontal.elimination a 1000000 B C j s d
    }
  exact fun _ _ _ _ _ hn => hd.marked hb hn

end Chowla.Terminal
end
