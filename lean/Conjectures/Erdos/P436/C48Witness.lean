import Mathlib
import Conjectures.Erdos.P436.C47Sample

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

-- Chowla.Witness.Gain
/-! # From prime progression energies to full-interval Gowers norms -/

noncomputable section

noncomputable section

open scoped BigOperators Classical
open OAI.Erdos3 Chowla.Extract Chowla.Reverse Chowla.Law

namespace Chowla.Witness

variable {N P s M : ℕ} {f : ℤ → ℂ} {ε : ℝ}

/-- The gain after averaging over the whole dyadic prime band. -/
def joinedGain (s : ℕ) (ε : ℝ) : ℝ := ε ^ joinPower s / (2 * joinLoss s)

/-- A sufficient error budget at a given prime scale, with no unknown
    prime-count constants. -/
def joinError (s N P : ℕ) : ℝ :=
  cost s * (32 * (P : ℝ)^2 / N + 8 * Real.log P / P)

theorem joinedGain_pos (s : ℕ) (hε : 0 < ε) : 0 < joinedGain s ε := by
  have h := joinLoss_pos s
  unfold joinedGain
  positivity

theorem joinedGain_mono (s : ℕ) {δ : ℝ} (hε : 0 ≤ ε) (h : ε ≤ δ) :
    joinedGain s ε ≤ joinedGain s δ :=
  div_le_div_of_nonneg_right (pow_le_pow_left₀ hε h _)
    (mul_nonneg (by norm_num) (joinLoss_pos _).le)

theorem band_card (hP : 200^4 ≤ P) :
    (1 : ℝ) / (primes P).card ≤ 8 * Real.log P / P := by
  have h₀ : (0 : ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  have h₁ : (0 : ℝ) < (primes P).card := Nat.cast_pos.mpr (Finset.card_pos.mpr (band_nonempty hP))
  rw [div_le_div_iff₀ h₁ h₀, one_mul]
  exact Sieve.prime_count hP

theorem prime_coprime (P : ℕ) (p : ℕ) (hp : p ∈ primes P) (q : ℕ) (hq : q ∈ primes P)
    (hn : p ≠ q) : p.Coprime q :=
  (Nat.coprime_primes (mem_primes.mp hp).2 (mem_primes.mp hq).2).mpr hn

theorem window_gowers_le_one (hs : 0 < s) (N : ℕ) (hu : ∀ x, ‖f x‖ ≤ 1) :
    finiteSupportGowersNorm s (window N) f ≤ 1 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  have h := window_fits (show 10 * N ≤ 10 * N + 1 by omega)
  exact Direct.finiteSupportGowersNorm_le_one_of_embedding h.reflects j f (fun x _ => hu x)

theorem join_gain (s : ℕ) {u e : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1)
    (h : ε ^ joinPower s ≤ joinLoss s * (u ^ (2 ^ joinOrder s) + e))
    (he : e ≤ joinedGain s ε) :
    joinedGain s ε ≤ u := by
  have hl := joinLoss_pos s
  have hm : u ^ (2 ^ joinOrder s) ≤ u := by
    simpa only [pow_one] using pow_le_pow_of_le_one hu hu'
      (show 1 ≤ (2 : ℕ) ^ joinOrder s from Nat.succ_le_of_lt (by positivity))
  have h₁ := h.trans (mul_le_mul_of_nonneg_left (add_le_add hm he) hl.le)
  unfold joinedGain at *
  rw [div_le_iff₀ (by positivity : 0 < 2 * joinLoss s)]
  have h₂ : joinLoss s * (ε ^ joinPower s / (2 * joinLoss s)) =
      ε ^ joinPower s / 2 := by field_simp
  rw [mul_add, h₂] at h₁
  linarith

/-- One full dyadic prime band with arbitrary common padding. -/
theorem high_rows (hs : 0 < s) (hP : 200^4 ≤ P) (hN : 4 * P ≤ N)
    (hf : Supported N f) (hu : ∀ x, ‖f x‖ ≤ 1)
    (hM : 0 < M) (hMN : M ≤ N) (hcover : N ≤ P * M)
    (hε : 0 ≤ ε) (hrow : ε ≤ rows s M (primes P) f)
    (he : joinError s N P ≤ joinedGain s ε) :
    joinedGain s ε ≤ finiteSupportGowersNorm (joinOrder s) (window N) f := by
  have h := join_rows hs (by omega : 0 < P) hN (band_nonempty hP)
    (fun _ h => (mem_primes.mp h).1) (prime_coprime P) hf hu hM hMN hcover
  refine join_gain s (window_gowers_nonneg (joinOrder_pos hs) N f)
    (window_gowers_le_one (joinOrder_pos hs) N hu) ((pow_le_pow_left₀ hε hrow _).trans h) ?_
  exact le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (band_card hP)) (cost_nonneg _)) he

/-- Specialization to the least common row length covering all classes. -/
theorem high_padded (hs : 0 < s) (hP : 200^4 ≤ P) (hN : 4 * P ≤ N)
    (hf : Supported N f) (hu : ∀ x, ‖f x‖ ≤ 1)
    (hε : 0 ≤ ε) (hrow : ε ≤ rows s (padded N P) (primes P) f)
    (he : joinError s N P ≤ joinedGain s ε) :
    joinedGain s ε ≤ finiteSupportGowersNorm (joinOrder s) (window N) f := by
  have hp : 0 < P := by omega
  have heq : padded N P = rowLength N P 0 := by simp [padded, rowLength]
  obtain ⟨hM, hMN, hcover⟩ := rowLength_spec hp (by omega : P ≤ N) (by omega : 0 < P)
  rw [← heq] at hM hMN hcover
  rw [zero_add] at hcover
  exact high_rows hs hP hN hf hu hM hMN hcover hε hrow he

end Chowla.Witness
end
end

-- Chowla.Witness.Budget
/-! # A dyadic budget for concatenation

A lower bound of 2^(-u) on the mean row energy yields a full-interval
norm at least 2^(-A (u+1)), as soon as the prime scale and the ratio
N/P² are sufficiently large. Here A depends only on the order.
-/

noncomputable section

noncomputable section

open scoped BigOperators Classical
open OAI.Erdos3 Chowla.Extract Chowla.Reverse Chowla.Law

namespace Chowla.Witness

variable {N P s M b : ℕ} {f : ℤ → ℂ}

private theorem log_ratio (hP : 2 ^ (2*b) ≤ P) :
    8 * Real.log P / P ≤ 16 * (2⁻¹ : ℝ) ^ b := by
  let x := (2 : ℝ)^b
  have hx : 0 < x := by unfold x; positivity
  have h : x^2 ≤ (P : ℝ) := by
    rw [Nat.mul_comm, pow_mul] at hP
    unfold x
    exact_mod_cast hP
  have hp : (0 : ℝ) < P := lt_of_lt_of_le (by positivity) h
  have hx' : x ≤ (P : ℝ) / x := (le_div_iff₀ hx).mpr (by rwa [← pow_two])
  have hl := Real.log_le_sub_one_of_pos (div_pos hp hx)
  rw [Real.log_div hp.ne' hx.ne'] at hl
  have hl' : Real.log P ≤ 2 * ((P : ℝ) / x) := by
    linarith [Real.log_le_sub_one_of_pos hx]
  rw [inv_pow, ← div_eq_mul_inv]
  change 8 * Real.log P / P ≤ 16 / x
  rw [div_le_iff₀ hp]
  exact le_trans (mul_le_mul_of_nonneg_left hl' (by norm_num : (0:ℝ) ≤ 8))
    (le_of_eq (by ring))

private theorem square_ratio (hp : 0 < P) (hN : 2 ^ b * P^2 ≤ N) :
    32 * (P : ℝ)^2 / N ≤ 32 * (2⁻¹ : ℝ)^b := by
  have h : (2 : ℝ)^b * P^2 ≤ N := by exact_mod_cast hN
  have hn : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) h
  rw [inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ hn (by positivity)]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 32))

theorem error_dyadic (s : ℕ) (hP : 2 ^ (2*b) ≤ P) (hN : 2 ^ b * P^2 ≤ N) :
    joinError s N P ≤ (48 * cost s) * (2⁻¹ : ℝ)^b := by
  have hp : 0 < P := lt_of_lt_of_le (by positivity) hP
  refine le_trans (mul_le_mul_of_nonneg_left
    (add_le_add (square_ratio hp hN) (log_ratio hP)) (cost_nonneg s)) ?_
  exact le_of_eq (by ring)

theorem gain_dyadic (s : ℕ) :
    ∃ A : ℕ, 34 ≤ A ∧ ∀ u : ℕ,
      (1 + 48 * cost s) * (2⁻¹ : ℝ) ^ (A*(u+1)) ≤ joinedGain s ((2⁻¹ : ℝ)^u) := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt ((1 + 48 * cost s) * (2 * joinLoss s))
    (by norm_num : (1 : ℝ) < 2)
  refine ⟨k+joinPower s+34, by omega, ?_⟩
  intro u
  have h : k + u * joinPower s ≤ (k+joinPower s+34)*(u+1) := by nlinarith
  have hc := cost_nonneg s
  have hl := joinLoss_pos s
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one
      (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num) h) (by positivity : 0 ≤ 1 + 48 * cost s)).trans ?_
  rw [joinedGain, le_div_iff₀ (by positivity), pow_add, inv_pow 2 k, pow_mul]
  calc
    _ = ((1 + 48 * cost s) * (2 * joinLoss s) / (2:ℝ)^k) *
          (((2⁻¹ : ℝ)^u) ^ joinPower s) := by rw [div_eq_mul_inv]; ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).mpr hk.le)

/-- Error absorption and the full Gowers norm, uniformly over the signal
    precision and all admissible lengths. -/
theorem join_dyadic (hs : 0 < s) :
    ∃ A : ℕ, 34 ≤ A ∧ ∀ {u N P M : ℕ} {f : ℤ → ℂ},
      2^(2*(A*(u+1))) ≤ P → 2^(A*(u+1)) * P^2 ≤ N →
      Supported N f → (∀ x, ‖f x‖ ≤ 1) → 0 < M → M ≤ N → N ≤ P*M →
      (2⁻¹ : ℝ)^u ≤ rows s M (primes P) f →
      (2⁻¹ : ℝ)^(A*(u+1)) ≤ finiteSupportGowersNorm (joinOrder s) (window N) f := by
  obtain ⟨A,hA,h⟩ := gain_dyadic s
  refine ⟨A,hA,?_⟩
  intro u N P M f hp hn hf hu hM hMN hcover hrow
  have hb : 34 ≤ A*(u+1) := hA.trans (Nat.le_mul_of_pos_right _ (by omega))
  have hp' : 200^4 ≤ P := (show 200^4 ≤ (2:ℕ)^34 by decide).trans
    ((Nat.pow_le_pow_right (by decide) (by omega : 34 ≤ 2*(A*(u+1)))).trans hp)
  have hn' : 4 * P ≤ N := by
    have h₁ : 4 ≤ (2:ℕ)^(A*(u+1)) := (show 4 ≤ (2:ℕ)^2 by decide).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
    have h₂ : P ≤ P^2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ (by omega)
    exact (Nat.mul_le_mul h₁ h₂).trans hn
  have hc := cost_nonneg s
  have hgain := h u
  rw [add_mul, one_mul] at hgain
  refine (le_trans (le_add_of_nonneg_right (by positivity)) hgain).trans
    (high_rows hs hp' hn' hf hu hM hMN hcover (by positivity) hrow ?_)
  exact (error_dyadic s hp hn).trans ((le_add_of_nonneg_left (by positivity)).trans hgain)

end Chowla.Witness
end
end

-- Chowla.Witness.Long
/-! # Full-interval detection from the long prime rows

The prime law may be any nonnegative weights on a subset of the dyadic
band. Only an upper bound on their density relative to the whole band
is required.
-/

noncomputable section

noncomputable section

open scoped BigOperators Classical
open OAI.Erdos3 Chowla.Extract Chowla.Reverse Chowla.Law

namespace Chowla.Witness

open Chowla.Raise Chowla.Entropy.Row

variable {P H s : ℕ}

theorem long_rows {W : IntegerWaves} {D δ τ : ℝ} {S : Finset ℕ}
    {w : S → ℝ} {B : Fin (P*H) → ℂ} {v : ∀ _p : S, Fin (P*H) → ℂ}
    (hs : 0 < s) (hP : 200^4 ≤ P) (hH : 0 < H)
    (hS : S ⊆ primes P) (hD : 0 < D) (hw : ∀ p, 0 ≤ w p)
    (hcap : ∀ p, ((primes P).card:ℝ) * w p ≤ D) (hB : ∀ i, ‖B i‖ ≤ 1)
    (hδ : 0 ≤ δ) (hτ : 0 < τ) (hd : Extract.Direct W s H δ τ)
    (hv : LocalRows W.toWaves S (P*H) 1 v)
    (hc : 4*D*δ ≤ ‖pair B (fun n => cav w (fun p => v p n))‖) :
    τ^(2^s) * δ ≤ rows s H (primes P) (padWord B) := by
  have hv' := dilute_localRows hD hw hcap hv
  have hp : 0 < P := by omega
  refine Chowla.Direct.rows_of_hasRows (hasRows_of_localRows hv') hs hp hH rfl
    (band_nonempty hP) (fun _ h => (mem_primes.mp h).1) (padWord_supported B)
    (padWord_bound hB) hδ hτ hd ?_
  apply (mul_le_mul_iff_right₀ hD).mp
  rw [dilute_pair hD hS (band_nonempty hP), show D * (4 * δ) = 4 * D * δ by ring]
  exact hc

/-- Long rows, at order s before concatenation. All scale constants
    are chosen independently of the signal precision u. -/
theorem high_long (hs : 0 < s) :
    ∃ C : ℕ, 0 < C ∧ ∀ {u P H : ℕ} {W : IntegerWaves} {D δ τ : ℝ} {S : Finset ℕ}
      {w : S → ℝ} {B : Fin (P*H) → ℂ} {v : ∀ _p : S, Fin (P*H) → ℂ},
      2^(C*(u+1)) ≤ P → 2^(C*(u+1))*P ≤ H →
      S ⊆ primes P → 0 < D → (∀ p, 0 ≤ w p) →
      (∀ p, ((primes P).card:ℝ) * w p ≤ D) → (∀ i, ‖B i‖ ≤ 1) →
      0 ≤ δ → 0 < τ → (2⁻¹:ℝ)^u ≤ τ^(2^s) * δ → Extract.Direct W s H δ τ →
      LocalRows W.toWaves S (P*H) 1 v →
      4*D*δ ≤ ‖pair B (fun n => cav w (fun p => v p n))‖ →
      (2⁻¹:ℝ)^(C*(u+1)) ≤ finiteSupportGowersNorm (joinOrder s)
        (window (P*H)) (padWord B) := by
  obtain ⟨A,hA,hjoin⟩ := join_dyadic hs
  refine ⟨2*A,by omega,?_⟩
  intro u P H W D δ τ S w B v hp hh hS hD hw hcap hB hδ hτ hcost hd hv hc
  have hb : 34 ≤ A*(u+1) := hA.trans (Nat.le_mul_of_pos_right _ (by omega))
  have hp' : 200^4 ≤ P := (show 200^4 ≤ (2:ℕ)^34 by decide).trans
    ((Nat.pow_le_pow_right (by decide) (by rw [Nat.mul_assoc]; omega : 34 ≤ 2*A*(u+1))).trans hp)
  have hP : 0 < P := by omega
  have hH : 0 < H := lt_of_lt_of_le (by positivity) hh
  have hrow := long_rows hs hp' hH hS hD hw hcap hB hδ hτ hd hv hc
  have hu : A * (u+1) ≤ 2*A*(u+1) := by rw [Nat.mul_assoc]; omega
  have hn : (2:ℕ)^(A*(u+1))*P^2 ≤ P*H := by
    rw [show 2^(A*(u+1))*P^2 = P * (2^(A*(u+1))*P) by ring]
    exact Nat.mul_le_mul_left P ((Nat.mul_le_mul_right P
      (Nat.pow_le_pow_right (by decide) hu)).trans hh)
  rw [Nat.mul_assoc] at hp
  refine (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num) hu).trans ?_
  exact hjoin hp hn (padWord_supported B) (padWord_bound hB) hH
    (Nat.le_mul_of_pos_left H hP) le_rfl (hcost.trans hrow)

end Chowla.Witness
end
end

-- Chowla.Witness.Short
/-! # Full-interval detection by transposing prime steps

For the first scale the original prime can exceed the local word length.
Use the short-grid estimate first and concatenate along its auxiliary primes.
-/

noncomputable section

noncomputable section

open scoped BigOperators Classical
open OAI.Erdos3 Chowla.Extract Chowla.Reverse Chowla.Law

namespace Chowla.Witness

open Chowla.Raise Chowla.Entropy.Row

variable {P H s : ℕ}

private theorem short_scale (A B d : ℕ) :
    ∃ C : ℕ, 0 < C ∧ B ≤ C ∧ ∀ u : ℕ,
      let v := A*(B*(u+1)+1)
      v ≤ C*(u+1) ∧ 2^(2*v) * (4*shortLength d u) ≤ 2^(C*(u+1)) := by
  let C := 2*(A*(B+1))+B+d+4
  refine ⟨C, by unfold C; omega, by unfold C; omega, ?_⟩
  intro u v
  have h : 2*v + (2 + (u+d)) ≤ C*(u+1) := by
    unfold v C
    nlinarith
  refine ⟨by omega, ?_⟩
  rw [shortLength, show 4 = (2:ℕ)^2 by decide, ← pow_add, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) h

private theorem short_cover {b J : ℕ} (hJ : J ≤ H)
    (hP : 2^b * H ≤ P) : 2^b * J^2 ≤ P*H := by
  rw [sq, ← Nat.mul_assoc]
  exact Nat.mul_le_mul ((Nat.mul_le_mul_left _ hJ).trans hP) hJ

/-- Short rows. The auxiliary grid has a prescribed length depending only
    on the detection order and signal precision. -/
theorem high_short (hs : 0 < s) :
    ∃ C : ℕ, 0 < C ∧ ∀ {u P H : ℕ} {W : IntegerWaves} {D δ τ : ℝ} {S : Finset ℕ}
      {w : S → ℝ} {B : Fin (P*H) → ℂ} {v : ∀ _p : S, Fin (P*H) → ℂ},
      let K := shortLength (orderOffset s) u
      2^(C*(u+1)) ≤ H → 2^(C*(u+1)^2)*H ≤ P →
      S ⊆ primes P → 0 < D → (∀ p, 0 ≤ w p) →
      (∀ p, ((primes P).card:ℝ) * w p ≤ D) → (∀ i, ‖B i‖ ≤ 1) →
      0 ≤ δ → 0 < τ → (2⁻¹:ℝ)^u ≤ τ^(2^s) * δ → Extract.Direct W s K δ τ →
      LocalRows W.toWaves S (P*H) 1 v →
      4*D*δ ≤ ‖pair B (fun n => cav w (fun p => v p n))‖ →
      (2⁻¹:ℝ)^(C*(u+1)) ≤ finiteSupportGowersNorm (joinOrder (2^s))
        (window (P*H)) (padWord B) := by
  obtain ⟨A, _, hjoin⟩ := join_dyadic (show 0 < (2:ℕ)^s by positivity)
  obtain ⟨B, _, h⟩ := high_dyadic hs
  obtain ⟨C,hC,hBC,hsz⟩ := short_scale A B (orderOffset s)
  refine ⟨C,hC,?_⟩
  intro u P H W D δ τ S w f v K hH hP hS hD hw hcap hf hδ hτ hcost hd hv hc
  let J := auxStep H K
  let b := A * (B*(u+1)+1)
  obtain ⟨hb,hj⟩ := hsz u
  have hH' : 0 < H := lt_of_lt_of_le (by positivity) hH
  have hP' : 0 < P := lt_of_lt_of_le (by positivity) hP
  have hh : 2^(B*(u+1)) ≤ H :=
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hBC)).trans hH
  have hp : 2^(B*(u+1)^2) ≤ P :=
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hBC)).trans
      ((Nat.le_mul_of_pos_right _ hH').trans hP)
  have hrow := h hh hp hS hD hw hcap hf hδ hτ hcost hd hv hc
  have hK : 0 < K := by unfold K shortLength; positivity
  have hJ : 2^(2*b) ≤ J := (Nat.le_div_iff_mul_le (by positivity : 0 < 4*K)).mpr (hj.trans hH)
  have hj' : 0 < J := lt_of_lt_of_le (by positivity) hJ
  have h₀ : b ≤ C*(u+1)^2 := hb.trans (Nat.mul_le_mul_left C
    (by rw [sq]; exact Nat.le_mul_of_pos_right _ (by omega)))
  have hN : 2^b * J^2 ≤ P*H :=
    short_cover (Nat.div_le_self _ _) ((Nat.mul_le_mul_right H
      (Nat.pow_le_pow_right (by decide) h₀)).trans hP)
  have hn : J ≤ P*H :=
    (Nat.div_le_self H (4*K)).trans (Nat.le_mul_of_pos_left _ hP')
  have heq : padded (P*H) J = rowLength (P*H) J 0 := by simp [padded, rowLength]
  obtain ⟨hM,hMN,hcover⟩ := rowLength_spec hj' hn (by omega : 0 < J)
  rw [← heq] at hM hMN hcover
  rw [zero_add] at hcover
  refine (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num) hb).trans ?_
  exact hjoin hJ hN (padWord_supported f) (padWord_bound hf) hM hMN hcover hrow.le

end Chowla.Witness
end
end

-- Chowla.Witness.High
/-! # High-order detection for the minimax argument -/

noncomputable section

noncomputable section

open scoped BigOperators Classical
open OAI.Erdos3 Chowla.Extract Chowla.Reverse Chowla.Law

namespace Chowla.Witness

open Chowla.Raise Chowla.Minimax

variable {P H s : ℕ}

theorem joinOrder_ge_two (hs : 2 ≤ s) : 2 ≤ joinOrder s := by
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) hs
  unfold joinOrder
  omega

/-- Long progression branch with the pairing threshold of minimax. -/
theorem long_high (hs : 0 < s) :
    ∃ C : ℕ, 0 < C ∧ ∀ {u P H : ℕ} {W : IntegerWaves} {D δ τ η : ℝ}
      {S : Finset ℕ} {w : S → ℝ},
      2^(C*(u+1)) ≤ P → 2^(C*(u+1))*P ≤ H →
      S ⊆ primes P → 0 < D → (∀ p, 0 ≤ w p) →
      (∀ p, ((primes P).card:ℝ) * w p ≤ D) →
      0 ≤ δ → 0 < τ → (2⁻¹:ℝ)^u ≤ τ^(2^s) * δ →
      Extract.Direct W s H δ τ → 4*D*δ ≤ η^2 / 4 →
      High W S (P*H) w (joinOrder s) η ((2⁻¹:ℝ)^(C*(u+1))) := by
  obtain ⟨C,hC,h⟩ := high_long hs
  refine ⟨C,hC,?_⟩
  intro u P H W D δ τ η S w hp hh hS hD hw hcap hδ hτ hcost hd he v hv B hB hc
  exact h hp hh hS hD hw hcap hB hδ hτ hcost hd hv (he.trans hc)

/-- First-scale branch with the pairing threshold of minimax. -/
theorem short_high (hs : 0 < s) :
    ∃ C : ℕ, 0 < C ∧ ∀ {u P H : ℕ} {W : IntegerWaves} {D δ τ η : ℝ}
      {S : Finset ℕ} {w : S → ℝ},
      2^(C*(u+1)) ≤ H → 2^(C*(u+1)^2)*H ≤ P →
      S ⊆ primes P → 0 < D → (∀ p, 0 ≤ w p) →
      (∀ p, ((primes P).card:ℝ) * w p ≤ D) →
      0 ≤ δ → 0 < τ → (2⁻¹:ℝ)^u ≤ τ^(2^s) * δ →
      Extract.Direct W s (shortLength (orderOffset s) u) δ τ → 4*D*δ ≤ η^2 / 4 →
      High W S (P*H) w (joinOrder (2^s)) η ((2⁻¹:ℝ)^(C*(u+1))) := by
  obtain ⟨C,hC,h⟩ := high_short hs
  refine ⟨C,hC,?_⟩
  intro u P H W D δ τ η S w hh hp hS hD hw hcap hδ hτ hcost hd he v hv B hB hc
  exact h hh hp hS hD hw hcap hB hδ hτ hcost hd hv (he.trans hc)

end Chowla.Witness
end
end

-- Chowla.Witness.Eventual
/-! # Detection at fixed precision for sufficiently large scales -/

noncomputable section

noncomputable section

open scoped BigOperators Classical
open OAI.Erdos3 Chowla.Extract Chowla.Reverse Chowla.Law

namespace Chowla.Witness

open Chowla.Raise Chowla.Minimax

variable {s : ℕ} {D η κ : ℝ}

theorem exists_precision (s : ℕ) (hD : 0 < D) (hη : 0 < η) (hκ : 0 < κ) :
    ∃ u : ℕ, (2⁻¹ : ℝ)^u ≤ κ^(2^s) * (η^2/(16*D)) := by
  obtain ⟨u,h⟩ := exists_pow_lt_of_lt_one (show 0 < κ^(2^s) * (η^2/(16*D)) by positivity)
    (show (2⁻¹ : ℝ) < 1 by norm_num)
  exact ⟨u,h.le⟩

theorem pairing_budget (η : ℝ) (hD : 0 < D) : 4*D*(η^2/(16*D)) ≤ η^2/4 := by
  exact le_of_eq (by field_simp; ring)

/-- Fixed precision with primes small relative to the long row length. -/
theorem eventual_long (hs : 0 < s) (hD : 0 < D) (hη : 0 < η) (hκ : 0 < κ) :
    ∃ (ρ : ℝ) (C : ℕ), 0 < ρ ∧ 0 < C ∧ ∀ (P H : ℕ), C ≤ P → P^2 ≤ H →
      ∀ W : IntegerWaves, (∀ m : ℕ, 0 < m → Extract.Direct W s m (η^2/(16*D)) κ) →
      ∀ S ⊆ primes P, ∀ w : S → ℝ, (∀ p, 0 ≤ w p) →
      (∀ p, ((primes P).card:ℝ) * w p ≤ D) →
      High W S (P*H) w (joinOrder s) η ρ := by
  obtain ⟨A,_,h⟩ := long_high hs
  obtain ⟨u,hu⟩ := exists_precision s hD hη hκ
  refine ⟨(2⁻¹ : ℝ)^(A*(u+1)),2^(A*(u+1)),by positivity,by positivity,?_⟩
  intro P H hp hh W hd S hS w hw hcap
  have hP : 0 < P := lt_of_lt_of_le (by positivity) hp
  have hH : 0 < H := lt_of_lt_of_le (by positivity) hh
  rw [sq] at hh
  exact h hp ((Nat.mul_le_mul_right P hp).trans hh) hS hD hw hcap (by positivity)
    hκ hu (hd H hH) (pairing_budget η hD)

/-- Fixed precision with primes large relative to the short row length. -/
theorem eventual_short (hs : 0 < s) (hD : 0 < D) (hη : 0 < η) (hκ : 0 < κ) :
    ∃ (ρ : ℝ) (C : ℕ), 0 < ρ ∧ 0 < C ∧ ∀ (P H : ℕ), C ≤ H → H^2 ≤ P →
      ∀ W : IntegerWaves, (∀ m : ℕ, 0 < m → Extract.Direct W s m (η^2/(16*D)) κ) →
      ∀ S ⊆ primes P, ∀ w : S → ℝ, (∀ p, 0 ≤ w p) →
      (∀ p, ((primes P).card:ℝ) * w p ≤ D) →
      High W S (P*H) w (joinOrder (2^s)) η ρ := by
  obtain ⟨A,_,h⟩ := short_high hs
  obtain ⟨u,hu⟩ := exists_precision s hD hη hκ
  refine ⟨(2⁻¹ : ℝ)^(A*(u+1)),2^(A*(u+1)^2),by positivity,by positivity,?_⟩
  intro P H hh hp W hd S hS w hw hcap
  have hH : 2^(A*(u+1)) ≤ H := (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left A (show u+1 ≤ (u+1)^2 by
      rw [sq]; exact Nat.le_mul_of_pos_right _ (by omega)))).trans hh
  rw [sq] at hp
  exact h hH ((Nat.mul_le_mul_right H hh).trans hp) hS hD hw hcap (by positivity)
    hκ hu (hd _ (by unfold shortLength; positivity)) (pairing_budget η hD)

end Chowla.Witness
end
end

-- Chowla.Witness.Stages
/-! # The two branches at every stage H = H₀ Pʲ -/

noncomputable section

noncomputable section

open scoped BigOperators Classical
open OAI.Erdos3 Chowla.Extract Chowla.Reverse Chowla.Law

namespace Chowla.Witness

open Chowla.Raise Chowla.Minimax

variable {s : ℕ}

/-- The full-interval order on stage j, for local order s. -/
def stageOrder (s j : ℕ) : ℕ :=
  if j = 0 then joinOrder (2^s) else joinOrder s

theorem stageOrder_ge_two (hs : 2 ≤ s) (j : ℕ) : 2 ≤ stageOrder s j := by
  unfold stageOrder
  split
  · exact joinOrder_ge_two (by
      have h := Nat.pow_le_pow_right (by decide : 0 < 2) hs
      omega)
  · exact joinOrder_ge_two hs

theorem weaker {W : IntegerWaves} {S : Finset ℕ} {N k : ℕ} {w : S → ℝ} {η ρ ρ' : ℝ}
    (h : High W S N w k η ρ) (hr : ρ' ≤ ρ) : High W S N w k η ρ' :=
  fun v hv B hB hc => hr.trans (h v hv B hB hc)

/-- One bound works at every stage. The row length H is written explicitly
    to allow the use of either factorization in a dependent type. -/
theorem high_stages (hs : 0 < s) :
    ∃ C : ℕ, 0 < C ∧ ∀ {u P H H₀ j : ℕ} {W : IntegerWaves} {D δ τ η : ℝ}
      {S : Finset ℕ} {w : S → ℝ},
      H = H₀ * P^j → 2^(C*(u+1)^2) ≤ H₀ → H₀^2 ≤ P →
      S ⊆ primes P → 0 < D → (∀ p, 0 ≤ w p) →
      (∀ p, ((primes P).card:ℝ) * w p ≤ D) →
      0 ≤ δ → 0 < τ → (2⁻¹:ℝ)^u ≤ τ^(2^s) * δ →
      (∀ M, 0 < M → Extract.Direct W s M δ τ) → 4*D*δ ≤ η^2 / 4 →
      High W S (P*H) w (stageOrder s j) η ((2⁻¹:ℝ)^(C*(u+1))) := by
  obtain ⟨A,hA,hshort⟩ := short_high hs
  obtain ⟨B,_,hlong⟩ := long_high hs
  let C := max A B
  refine ⟨C,lt_of_lt_of_le hA (le_max_left _ _),?_⟩
  intro u P H H₀ j W D δ τ η S w hh hh₀ hp hS hD hw hcap hδ hτ hcost hd he
  have hH₀ : 0 < H₀ := lt_of_lt_of_le (by positivity) hh₀
  have hP : 0 < P := lt_of_lt_of_le (by positivity) hp
  have hc : 2^(C*(u+1)) ≤ H₀ := (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left C (show u+1 ≤ (u+1)^2 by
      rw [sq]; exact Nat.le_mul_of_pos_right _ (by omega)))).trans hh₀
  rw [sq] at hp
  by_cases hj : j = 0
  · rw [stageOrder, ite_eq_left hj]
    rw [hj,pow_zero,mul_one] at hh
    subst H
    have ha : A*(u+1) ≤ C*(u+1) := Nat.mul_le_mul_right _ (le_max_left _ _)
    have hh' : 2^(A*(u+1)) ≤ H₀ := (Nat.pow_le_pow_right (by decide) ha).trans hc
    have hp' : 2^(A*(u+1)^2)*H₀ ≤ P :=
      (Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right (by decide)
        (Nat.mul_le_mul_right _ (le_max_left _ _))).trans hh₀)).trans hp
    exact weaker (hshort hh' hp' hS hD hw hcap hδ hτ hcost
      (hd _ (by unfold shortLength; positivity)) he)
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) ha)
  · rw [stageOrder, ite_eq_right hj]
    have hb : B*(u+1) ≤ C*(u+1) := Nat.mul_le_mul_right _ (le_max_right _ _)
    have hh' : 2^(B*(u+1)) ≤ H₀ := (Nat.pow_le_pow_right (by decide) hb).trans hc
    have hp' := hh'.trans ((Nat.le_mul_of_pos_right H₀ hH₀).trans hp)
    have hu : P ≤ P^j := by
      simpa only [pow_one] using Nat.pow_le_pow_right hP (show 1 ≤ j by omega)
    have hH : 2^(B*(u+1))*P ≤ H := (Nat.mul_le_mul hh' hu).trans_eq hh.symm
    exact weaker (hlong hp' hH hS hD hw hcap hδ hτ hcost
      (hd _ (lt_of_lt_of_le (by positivity) hH)) he)
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hb)

end Chowla.Witness
end
end

-- Chowla.Witness.Scale
/-! # Exponential calibration of the dyadic witness -/

noncomputable section

noncomputable section

open scoped BigOperators Classical
open OAI.Erdos3 Chowla.Extract Chowla.Reverse Chowla.Law

namespace Chowla.Witness

open Chowla.Raise Chowla.Minimax

open Real

theorem exp_neg_le_dyadic {u : ℕ} {x : ℝ} (h : (u : ℝ) ≤ x) :
    exp (-x) ≤ (2⁻¹:ℝ)^u := by
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_exp, Real.log_pow, Real.log_inv, mul_neg,
    neg_le_neg_iff]
  exact (mul_le_of_le_one_right (Nat.cast_nonneg u)
    (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)] :
      Real.log 2 ≤ 1)).trans h

theorem dyadic_le_exp_neg {u : ℕ} {x : ℝ} (h : 2*x ≤ (u : ℝ)) :
    (2⁻¹:ℝ)^u ≤ exp (-x) := by
  rw [← Real.log_le_iff_le_exp (by positivity), Real.log_pow]
  have hl : Real.log (2⁻¹:ℝ) ≤ -(1/2:ℝ) := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)]
  linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg u)]

theorem dyadic_le_length {u H : ℕ} {x : ℝ} (hu : (u : ℝ) ≤ x)
    (hh : exp x ≤ H) : 2^u ≤ H := by
  have h : (2:ℝ)^u ≤ H := by
    have he : (2:ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
    calc
      (2:ℝ)^u ≤ (exp 1)^u := pow_le_pow_left₀ (by norm_num) he _
      _ = exp u := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ exp x := Real.exp_le_exp.mpr hu
      _ ≤ H := hh
  exact_mod_cast h

/-- Express the local precision as an integer number of binary digits. -/
theorem binary_precision (s : ℕ) {c : ℕ} (hc : 2 ≤ c) {p : ℝ} (hp : 0 ≤ p) :
    ∃ u : ℕ, (2⁻¹:ℝ)^u ≤ exp (-((p + c)^c))^(2^s) * exp (-p) ∧
      (u:ℝ) + 1 ≤ (2 * (2:ℝ)^s + 4) * (p + c)^c := by
  let x := (p + c)^c
  let n := (2:ℝ)^s
  let u := ⌈2 * (n*x + p)⌉₊
  have h₀ : (1:ℝ) ≤ p + c := by
    have : (2:ℝ) ≤ c := by exact_mod_cast hc
    linarith
  have h₁ : p + c ≤ x := by
    simpa only [pow_one] using pow_le_pow_right₀ h₀ (show 1 ≤ c by omega)
  have hx : 1 ≤ x := h₀.trans h₁
  have hn : 0 < n := by unfold n; positivity
  refine ⟨u, ?_, ?_⟩
  · rw [← Real.exp_nat_mul, ← Real.exp_add, Nat.cast_pow, Nat.cast_ofNat, mul_neg,
      ← neg_add]
    exact dyadic_le_exp_neg (Nat.le_ceil _)
  · have hu : (u:ℝ) < 2 * (n*x+p) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hpc : p ≤ x := (le_add_of_nonneg_right (Nat.cast_nonneg c)).trans h₁
    change (u:ℝ) + 1 ≤ (2*n+4)*x
    linarith

/-- One polynomial in the input precision controls the column lengths,
    the sieve cutoff and the final inverse correlation. -/
theorem precision_bound (s A : ℕ) {c : ℕ} (hc : 2 ≤ c) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p → ∃ u : ℕ,
      (2⁻¹:ℝ)^u ≤ exp (-((p + c)^c))^(2^s) * exp (-p) ∧
      ((A * (u+1)^2 : ℕ) : ℝ) ≤ (p + C)^C := by
  let K : ℕ := A*(2*2^s+4)^2
  let C : ℕ := K+c*2+1
  have hC : 2 ≤ C := by unfold C; omega
  refine ⟨C,hC,?_⟩
  intro p hp
  obtain ⟨u,hu,hub⟩ := binary_precision s hc hp
  refine ⟨u,hu,?_⟩
  have hk : (K : ℝ) ≤ p + C := by
    have h : (K:ℝ) ≤ C := by exact_mod_cast (show K ≤ C by unfold C; omega)
    exact h.trans (le_add_of_nonneg_left hp)
  have hcc : (c:ℝ) ≤ C := by exact_mod_cast (show c ≤ C by unfold C; omega)
  have h₁ : (1:ℝ) ≤ p + C := by
    have : (2:ℝ) ≤ C := by exact_mod_cast hC
    linarith
  calc
    _ = (A:ℝ)*((u:ℝ)+1)^2 := by push_cast; rfl
    _ ≤ (A:ℝ) * ((2*(2:ℝ)^s+4)*(p+c)^c)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hub _) (Nat.cast_nonneg _)
    _ = (K:ℝ)*(p+c)^(c*2) := by unfold K; push_cast; rw [pow_mul]; ring
    _ ≤ (p+C)*(p+C)^(c*2) :=
      mul_le_mul hk (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl hcc) _)
        (by positivity) (by positivity)
    _ = (p+C)^(c*2+1) := (pow_succ' _ _).symm
    _ ≤ _ := pow_le_pow_right₀ h₁ (by unfold C; omega)

end Chowla.Witness
end
end

-- Chowla.Witness.Family
/-! # Quantitative Gowers detection at all prime-row stages

Only the local direct implication at the chosen precision is required.
The global Gowers order is 2^s − 1 at positive stages, and 2^(2^s) − 1
at stage zero. Both the scale requirement and the inverse detection
threshold are bounded by one exponential of a fixed polynomial.
-/

noncomputable section

noncomputable section

open scoped BigOperators Classical
open OAI.Erdos3 Chowla.Extract Chowla.Reverse Chowla.Law

namespace Chowla.Witness

open Chowla.Raise Chowla.Minimax

open Real

variable {s c : ℕ}

/-- Quantitative full-interval detection in exponential parameters. -/
theorem high_family (hs : 0 < s) (hc : 2 ≤ c) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ} {P H H₀ j : ℕ} {W : IntegerWaves} {D η : ℝ}
      {S : Finset ℕ} {w : S → ℝ},
      0 ≤ p → H = H₀ * P^j → exp ((p+C)^C) ≤ H₀ → H₀^2 ≤ P →
      S ⊆ primes P → 0 < D → (∀ p, 0 ≤ w p) →
      (∀ p, ((primes P).card:ℝ) * w p ≤ D) →
      (∀ M, 0 < M → Extract.Direct W s M (exp (-p)) (exp (-((p+c)^c)))) →
      4*D*exp (-p) ≤ η^2 / 4 →
      High W S (P*H) w (stageOrder s j) η (exp (-((p+C)^C))) := by
  obtain ⟨A,_,hstage⟩ := high_stages hs
  obtain ⟨C,hC,hb⟩ := precision_bound s A hc
  refine ⟨C,hC,?_⟩
  intro p P H H₀ j W D η S w hp hh hh₀ hP hS hD hw hcap hd he
  obtain ⟨u,hu,hb'⟩ := hb p hp
  have h₀ := dyadic_le_length hb' hh₀
  have hb₁ : A*(u+1) ≤ A*(u+1)^2 := Nat.mul_le_mul_left _ (by
    rw [sq]; exact Nat.le_mul_of_pos_right _ (by omega))
  exact weaker (hstage hh h₀ hP hS hD hw hcap (exp_pos _).le (exp_pos _) hu hd he)
    (exp_neg_le_dyadic ((Nat.cast_le.mpr hb₁).trans hb'))

end Chowla.Witness
end
end

-- Chowla.Witness.Parameters
/-! # Scale bookkeeping for the direct and inverse estimates -/

noncomputable section

noncomputable section

open scoped BigOperators Classical
open OAI.Erdos3 Chowla.Extract Chowla.Reverse Chowla.Law

namespace Chowla.Witness

open Chowla.Raise Chowla.Minimax

open Real

variable {a b c : ℕ}

/-- The precision 5z + c compensates for density exp(2z) and the
    squared signal required by minimax. -/
theorem exp_pairing_budget (c : ℕ) {z : ℝ} (hz : 100 ≤ z) :
    4 * exp (2*z) * exp (-(5*z+c)) ≤ exp (-z)^2 / 4 := by
  have h₁ : (16:ℝ) ≤ exp z := by linarith [add_one_le_exp z]
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4)]
  calc
    _ = 16 * exp (2*z) * exp (-(5*z+c)) := by ring
    _ ≤ exp z * exp (2*z) * exp (-(5*z+c)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ (exp_pos _).le) (exp_pos _).le
    _ ≤ _ := by
      rw [← exp_add, ← exp_add, sq, ← exp_add, exp_le_exp]
      linarith [Nat.cast_nonneg (α := ℝ) c]

/-- A common exponent absorbs every inverse estimate up to order-bound b. -/
theorem source_scale (c b : ℕ) (ha : 2 ≤ a) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {z : ℝ} {d : ℕ}, 100 ≤ z → 2 ≤ d → d ≤ b →
      let t := (5*z+c+a)^a
      let q := (t+1+d)^d
      2 ≤ t ∧ t ≤ (z+C)^C ∧ 2 ≤ q ∧ q ≤ (z+C)^C := by
  let C := c + a + b + (2*a+1)*b + 10
  refine ⟨C,by unfold C; omega,?_⟩
  intro z d hz hd hdb t q
  have hca : (c:ℝ) + a ≤ C := by exact_mod_cast (show c+a ≤ C by unfold C; omega)
  have hdc : (d:ℝ) ≤ C := by exact_mod_cast (show d ≤ C by unfold C; omega)
  have hx : (6:ℝ) ≤ z+C := by linarith [Nat.cast_nonneg (α := ℝ) C]
  have hx' : (1:ℝ) ≤ z+C := by linarith
  have ht : 2 ≤ t := by
    have h : (2:ℝ) ≤ 5*z+c+a := by
      linarith [Nat.cast_nonneg (α := ℝ) c, Nat.cast_nonneg (α := ℝ) a]
    exact h.trans (le_self_pow₀ (by linarith) (by omega))
  have ht' : t ≤ (z+C)^(2*a) := by
    rw [pow_mul]
    have h : 5*z+c+a ≤ (z+C)^2 := calc
      _ ≤ 6*(z+C) := by linarith [Nat.cast_nonneg (α := ℝ) C]
      _ ≤ _ := by rw [sq]; exact mul_le_mul_of_nonneg_right hx (by linarith)
    have h₀ : 0 ≤ z := by linarith
    exact pow_le_pow_left₀ (by positivity) h _
  have hq : 2 ≤ q := by
    have h : (2:ℝ) ≤ t+1+d := by linarith [Nat.cast_nonneg (α := ℝ) d]
    exact h.trans (le_self_pow₀ (by linarith) (by omega))
  have hcb : 2*a+1 ≤ (2*a+1)*b := Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨ht, ht'.trans (pow_le_pow_right₀ hx' (by unfold C; omega)), hq, ?_⟩
  have h₁ : (1:ℝ) + d ≤ (z+C)^(2*a) :=
    (show (1:ℝ) + d ≤ z+C by linarith).trans (le_self_pow₀ hx' (by omega))
  have h₂ : t + 1 + d ≤ (z+C)^(2*a+1) := calc
    _ ≤ 2 * (z+C)^(2*a) := by linarith
    _ ≤ (z+C) * (z+C)^(2*a) := mul_le_mul_of_nonneg_right
      (by linarith) (pow_nonneg (by linarith) _)
    _ = _ := (pow_succ' _ _).symm
  have h₃ : (2*a+1)*d ≤ C :=
    (Nat.mul_le_mul_left _ hdb).trans (by unfold C; omega)
  refine le_trans (pow_le_pow_left₀ (by linarith [Nat.cast_nonneg (α := ℝ) d]) h₂ d) ?_
  rw [← pow_mul]
  exact pow_le_pow_right₀ hx' h₃

end Chowla.Witness
end
end

-- Chowla.Bins.Last
/-! # The final prime band

These bounds allow any indexing of the selected suffix sites. They also
allow either integer or dyadic rounding when choosing the prime band.
Three suffix slots suffice for the separation used in record counting.
-/

noncomputable section

noncomputable section
open Finset Chowla.Entropy Chowla.Sample.Schedule
open Chowla.Entropy.StageBins (Label chosen)
namespace Chowla.Bins

variable {ι : Type*} [Fintype ι] {Q K P : ℕ}

namespace Supply

private theorem prod_ratios (Q z : ℕ) :
    X Q 0 * ∏ t ∈ range z, (X Q (t+1) / X Q t) = X Q z := by
  induction z with
  | zero => simp
  | succ z ih =>
    rw [prod_range_succ, ← mul_assoc, ih, mul_div_cancel₀ _ (X_pos ..).ne']

variable (s : Supply Q)

/-- The product of any selection of earlier bin lengths is bounded by
the deterministic envelope immediately before the next site. -/
theorem selection_X (t : ι → ℕ) (hi : Function.Injective t) {z : ℕ} (hz : ∀ i, t i < z)
    (a : Label (s.site ∘ t)) :
    Fixed.X (chosen (s.site ∘ t) a) ≤ X Q z := by
  let b := chosen (s.site ∘ t) a
  let g := fun u => X Q (u+1) / X Q u
  have h₁ (u : ℕ) : 1 ≤ g u := (one_le_div (X_pos ..)).mpr (X_mono Q (Nat.le_succ u))
  have ht : univ.image t ⊆ range z := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (hz i)
  calc
    _ ≤ ∏ u ∈ range z, g u := by
      refine prod_le_prod_of_injOn₀ t hi.injOn ht (fun i _ => ?_)
        (fun i _ => (b i).x_pos.le) (fun u _ _ => h₁ u)
      exact (le_div_iff₀ (X_pos ..)).mpr
        ((mul_comm _ _).le.trans (s.site_X (t i) (a i)))
    _ ≤ _ := (le_mul_of_one_le_left
      (prod_nonneg (fun u _ => zero_le_one.trans (h₁ u))) (X_gt_one Q 0).le).trans_eq
        (prod_ratios Q z)

/-- The geometric input to the last-slot atom estimate. -/
theorem last_dominates (t : ι → ℕ) (hi : Function.Injective t) {z : ℕ} (hz : ∀ i, t i < z)
    (a : Label (s.site ∘ t)) (i : (s.site z).Label) :
    (200 : ℝ)^4 * 2 ≤ ((s.site z).bin i).x ∧
      Fixed.X (chosen (s.site ∘ t) a) ≤ ((s.site z).bin i).x := by
  have hl : (200 : ℝ)^4 ≤ X Q z := s.ranges.large.trans (X_mono _ (Nat.zero_le _))
  have h₁ := (s.adm z).lo i
  constructor
  · exact (by norm_num : (200 : ℝ)^4 * 2 ≤ ((200 : ℝ)^4)^4).trans
      ((pow_le_pow_left₀ (by norm_num) hl _).trans h₁)
  · exact (s.selection_X t hi hz a).trans
      ((le_self_pow₀ (X_gt_one Q z).le (by decide)).trans h₁)

omit [Fintype ι] in
theorem selection_lower (t : ι → ℕ) {z : ℕ} (hz : ∀ i, z ≤ t i)
    (hK : (K : ℝ) ≤ X Q z) (a : Label (s.site ∘ t)) (i : ι) :
    (K : ℝ)^4 ≤ (chosen (s.site ∘ t) a i).x :=
  (pow_le_pow_left₀ (by positivity) (hK.trans (X_mono Q (hz i))) _).trans
    ((s.adm (t i)).lo (a i))

omit [Fintype ι] in
theorem selection_separate (t : ι → ℕ) (hi : Function.Injective t) :
    StageBins.Separate (s.site ∘ t) :=
  fun _ _ h => s.site_separate (hi.ne h)

theorem selection_d_le (t : ι → ℕ) (a : Label (s.site ∘ t))
    (c : Fixed.Choice (chosen (s.site ∘ t) a)) :
    (Fixed.d (chosen (s.site ∘ t) a) c : ℝ) ≤
      (1 + 1/(n Q : ℝ)^2)^(Fintype.card ι) * Fixed.X (chosen (s.site ∘ t) a) := by
  let b := chosen (s.site ∘ t) a
  let w := 1 + 1/(n Q : ℝ)^2
  unfold Fixed.d step
  rw [Nat.cast_prod]
  calc
    _ ≤ ∏ i, w * (b i).x :=
      prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ =>
        (s.adm (t i)).narrow (a i) _ (c i).property)
    _ = _ := by rw [prod_mul_distrib, prod_const, card_univ]; rfl

end Supply

/-- A suffix with sufficiently many slots above the initial segment cutoff K. -/
structure SeparatedBand (K P : ℕ) (b : ι → Bin) : Prop where
  cutoff : 4 ≤ K
  count : 3 ≤ Fintype.card ι
  wide : ∀ i, (K : ℝ)^4 ≤ (b i).x
  lo : (P : ℝ) ≤ Fixed.X b
  hi : Fixed.X b < 2 * (P : ℝ)

namespace SeparatedBand

variable {b : ι → Bin}

theorem of_floor (hK : 4 ≤ K) (hc : 3 ≤ Fintype.card ι)
    (hw : ∀ i, (K : ℝ)^4 ≤ (b i).x) :
    SeparatedBand K ⌊Fixed.X b⌋₊ b := by
  have hone : 1 ≤ Fixed.X b := one_le_prod₀ fun i _ => (b i).hx
  have h₁ : (1 : ℝ) ≤ ⌊Fixed.X b⌋₊ :=
    by exact_mod_cast (show 1 ≤ ⌊Fixed.X b⌋₊ from Nat.floor_pos.mpr hone)
  exact ⟨hK,hc,hw,Nat.floor_le (Fixed.X_pos b).le,
    by linarith only [h₁,Nat.lt_floor_add_one (Fixed.X b)]⟩

variable (g : SeparatedBand K P b)
include g

theorem large : K^9 ≤ P := by
  have hk : (4 : ℝ) ≤ K := by exact_mod_cast g.cutoff
  have he : (K : ℝ)^12 ≤ Fixed.X b := by
    calc
      _ = ((K : ℝ)^4)^3 := by rw [← pow_mul]
      _ ≤ ((K : ℝ)^4)^(Fintype.card ι) :=
        pow_le_pow_right₀ (one_le_pow₀ (by linarith)) g.count
      _ = ∏ _i : ι, (K : ℝ)^4 := by rw [prod_const,card_univ]
      _ ≤ _ := prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => g.wide i)
  have h₃ : 2 ≤ (K : ℝ)^3 :=
    (by linarith : (2 : ℝ) ≤ K).trans (le_self_pow₀ (by linarith) (by decide))
  have h : 2 * (K : ℝ)^9 ≤ (K : ℝ)^12 := by
    rw [show 12 = 3+9 by rfl, pow_add]
    exact mul_le_mul_of_nonneg_right h₃ (by positivity)
  exact_mod_cast (by linarith only [h,he,g.hi] : (K : ℝ)^9 ≤ P)

theorem lower : ∀ p ∈ Fixed.S b, K^3 < p := by
  intro p hp
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
  have h : K^4 ≤ p := by exact_mod_cast (g.wide i).trans ((b i).lo p hi)
  exact (Nat.pow_lt_pow_right (by have := g.cutoff; omega) (by decide : 3 < 4)).trans_le h

/-- Separation by a power of the initial segment cutoff pays for the public
residue table of the suffix. -/
theorem record : ∀ p ∈ Fixed.S b, p*K^7 ≤ P := by
  classical
  intro p hp
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
  have hk : (4 : ℝ) ≤ K := by exact_mod_cast g.cutoff
  let S := (univ : Finset ι).erase i
  have hc : 2 ≤ S.card := by
    rw [show S = univ.erase i from rfl, card_erase_of_mem (mem_univ i), card_univ]
    have := g.count
    omega
  have hs : (K : ℝ)^8 ≤ ∏ j ∈ S, (b j).x := by
    calc
      _ = ((K : ℝ)^4)^2 := by rw [← pow_mul]
      _ ≤ ((K : ℝ)^4)^S.card := pow_le_pow_right₀ (one_le_pow₀ (by linarith)) hc
      _ = ∏ _j ∈ S, (K : ℝ)^4 := by rw [prod_const]
      _ ≤ _ := prod_le_prod₀ (fun _ _ => by positivity) (fun j _ => g.wide j)
  have hh : 2 * ((p : ℝ)*K^7) ≤ Fixed.X b := by
    calc
      _ = (2*p : ℝ)*K^7 := (mul_assoc _ _ _).symm
      _ ≤ ((b i).x * K) * (K : ℝ)^7 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        linarith only [(b i).hi p hi, mul_le_mul_of_nonneg_left hk (b i).x_pos.le]
      _ = (b i).x * (K : ℝ)^8 := by ring
      _ ≤ (b i).x * ∏ j ∈ S, (b j).x :=
        mul_le_mul_of_nonneg_left hs (b i).x_pos.le
      _ = Fixed.X b := mul_prod_erase _ (fun j => (b j).x) (mem_univ i)
  exact_mod_cast (by linarith only [hh,g.hi] : (p : ℝ)*K^7 ≤ P)

theorem upper : ∀ p ∈ Fixed.S b, p < P := by
  intro p hp
  have hk := g.cutoff
  have h : 1 < K^7 := one_lt_pow₀ (by omega) (by decide)
  exact (lt_mul_of_one_lt_right (Fixed.prime b hp).pos h).trans_le (g.record p hp)

theorem d_lower (c : Fixed.Choice b) : P ≤ Fixed.d b c := by
  exact_mod_cast g.lo.trans (Fixed.X_le b c)

theorem d_upper (c : Fixed.Choice b) (hc : (Fixed.d b c : ℝ) ≤ 3/2 * Fixed.X b) :
    Fixed.d b c ≤ 3*P := by
  exact_mod_cast (by linarith only [hc,g.hi] : (Fixed.d b c : ℝ) ≤ 3*P)

end SeparatedBand

end Chowla.Bins
end
end

-- Chowla.Bins.Geometry
/-! # Rounded lengths and period growth of a prime stage

The rounded product of the lower endpoints pays for the incoming length
and log period. The extra factor of the scheduled width absorbs rounding.
-/

noncomputable section

noncomputable section
open Finset Chowla.Entropy Chowla.Sample.Schedule
open Chowla.Entropy.StageBins (Label chosen)
namespace Chowla.Bins.Supply

variable {Q : ℕ} (s : Supply Q)

theorem stage_X_lower (j : ℕ) (a : Label (s.stage j)) :
    (X Q (j*k Q))^4 ≤ Fixed.X (chosen (s.stage j) a) := by
  let i : Fin (k Q) := ⟨0,s.ranges.hk⟩
  exact ((s.adm _).lo (a i)).trans (s.stage_x_le j a i)

theorem stage_D_lower (j : ℕ) (a : Label (s.stage j)) :
    X Q (j*k Q) ≤ (⌊Fixed.X (chosen (s.stage j) a)⌋₊ : ℝ) := by
  have hx : (200 : ℝ)^4 ≤ X Q (j*k Q) :=
    s.ranges.large.trans (X_mono Q (Nat.zero_le _))
  have h1 : 2 ≤ X Q (j*k Q) := by linarith only [hx]
  have h2 : X Q (j*k Q) + 1 ≤ (X Q (j*k Q))^2 := by nlinarith only [h1]
  have h3 : (X Q (j*k Q))^2 ≤ (X Q (j*k Q))^4 :=
    pow_le_pow_right₀ (X_gt_one ..).le (by decide)
  linarith only [h2,h3,s.stage_X_lower j a,Nat.lt_floor_add_one (Fixed.X (chosen (s.stage j) a))]

theorem stage_D_pos (j : ℕ) (a : Label (s.stage j)) :
    0 < ⌊Fixed.X (chosen (s.stage j) a)⌋₊ := by
  exact_mod_cast (X_pos ..).trans_le (s.stage_D_lower j a)

theorem stage_D_le (j : ℕ) (a : Label (s.stage j)) (c : Fixed.Choice (chosen (s.stage j) a)) :
    ⌊Fixed.X (chosen (s.stage j) a)⌋₊ ≤ Fixed.d (chosen (s.stage j) a) c := by
  exact_mod_cast (Nat.floor_le (Fixed.X_pos _).le).trans (Fixed.X_le _ c)

/-- The number of possible composite steps is paid for by the rounded
length multiplier. -/
theorem stage_count (j : ℕ) (a : Label (s.stage j)) :
    Fintype.card (Fixed.Choice (chosen (s.stage j) a)) ≤
      ⌊Fixed.X (chosen (s.stage j) a)⌋₊ := by
  let b := chosen (s.stage j) a
  apply Nat.le_floor
  rw [Fintype.card_pi, Nat.cast_prod]
  refine prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => ?_)
  rw [(b i).card]
  exact (s.adm _).size (a i)

theorem stage_H_le_D (j : ℕ) (a : Label (s.stage j)) {H : ℕ}
    (hh : (H : ℝ) ≤ X Q (j*k Q)) : H ≤ ⌊Fixed.X (chosen (s.stage j) a)⌋₊ := by
  exact_mod_cast hh.trans (s.stage_D_lower j a)

theorem stage_H (j : ℕ) (a : Label (s.stage j)) {H : ℕ}
    (hh : (H : ℝ) ≤ X Q (j*k Q)) :
    ((⌊Fixed.X (chosen (s.stage j) a)⌋₊ * H : ℕ) : ℝ) ≤ X Q ((j+1)*k Q) := by
  rw [Nat.cast_mul, mul_comm]
  exact (mul_le_mul hh (Nat.floor_le (Fixed.X_pos _).le)
    (by positivity) (X_pos ..).le).trans (s.stage_X j a)

include s in
theorem X_wide (t : ℕ) : 10*(n Q : ℝ)^2 ≤ X Q t := by
  have hn : (2 : ℝ) ≤ n Q := by exact_mod_cast s.ranges.hn
  have h := pow_le_pow_right₀ (by linarith : 1 ≤ (n Q : ℝ)) (by decide : 2 ≤ 4)
  exact (by linarith only [h,sq_nonneg (n Q : ℝ),s.ranges.wide] :
    10*(n Q : ℝ)^2 ≤ X Q 0).trans (X_mono Q (Nat.zero_le _))

theorem stage_rounding (j : ℕ) (a : Label (s.stage j)) :
    Fixed.X (chosen (s.stage j) a) ≤
      (1 + 1/(n Q : ℝ)^2) * ⌊Fixed.X (chosen (s.stage j) a)⌋₊ := by
  let Y := Fixed.X (chosen (s.stage j) a)
  have hn : (2 : ℝ) ≤ n Q := by exact_mod_cast s.ranges.hn
  have hn' : 0 < (n Q : ℝ) := by linarith only [hn]
  have hd : 10*(n Q : ℝ)^2 ≤ (⌊Y⌋₊ : ℝ) :=
    (s.X_wide _).trans (s.stage_D_lower j a)
  have hh : (n Q : ℝ)^2 ≤ (⌊Y⌋₊ : ℝ) := by linarith only [hd,sq_nonneg (n Q : ℝ)]
  rw [add_mul, one_mul, one_div, inv_mul_eq_div]
  exact (Nat.lt_floor_add_one Y).le.trans
    (add_le_add le_rfl ((one_le_div (by positivity)).mpr hh))

theorem stage_d_le (j : ℕ) (a : Label (s.stage j)) (c : Fixed.Choice (chosen (s.stage j) a)) :
    (Fixed.d (chosen (s.stage j) a) c : ℝ) ≤
      Sample.Schedule.L Q * ⌊Fixed.X (chosen (s.stage j) a)⌋₊ := by
  let b := chosen (s.stage j) a
  let w := 1 + 1/(n Q : ℝ)^2
  unfold Fixed.d step
  rw [Nat.cast_prod]
  calc
    _ ≤ ∏ i, w * (b i).x := by
      refine prod_le_prod₀ (fun i _ => by positivity) (fun i _ => ?_)
      exact (s.adm _).narrow (a i) _ (c i).property
    _ = w^(k Q) * Fixed.X b := by
      rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
      rfl
    _ ≤ w^(k Q) * (w * ⌊Fixed.X b⌋₊) :=
      mul_le_mul_of_nonneg_left (s.stage_rounding j a) (by unfold w; positivity)
    _ = _ := by rw [← mul_assoc, ← pow_succ]; rfl

include s in
theorem k_le_n : k Q ≤ n Q := by
  have hm : 0 < m Q := by
    by_contra! hm
    have h := s.ranges.hn
    simp [n, Nat.eq_zero_of_le_zero hm] at h
  exact Nat.le_mul_of_pos_left _ hm

theorem stage_log_q (j : ℕ) (a : Label (s.stage j)) :
    Real.log (Fixed.q (chosen (s.stage j) a)) ≤
      8*(n Q : ℝ)*⌊Fixed.X (chosen (s.stage j) a)⌋₊ := by
  let b := chosen (s.stage j) a
  let D := (⌊Fixed.X b⌋₊ : ℝ)
  have hd : 1 ≤ D := (X_gt_one ..).le.trans (s.stage_D_lower j a)
  have hx : Fixed.X b ≤ 2*D := by
    have hl : Fixed.X b < D+1 := Nat.lt_floor_add_one _
    linarith only [hl,hd]
  have hk : (k Q : ℝ) ≤ n Q := by exact_mod_cast s.k_le_n
  rw [Fixed.q, Nat.cast_prod, Real.log_prod (fun i _ =>
    Nat.cast_ne_zero.mpr (b i).q_pos.ne')]
  calc
    _ ≤ ∑ _ : Fin (k Q), 8*D := by
      refine sum_le_sum fun i _ => (log_modulus_le (b i)).trans ?_
      have hi : (b i).x ≤ Fixed.X b := s.stage_x_le j a i
      linarith only [hi,hx]
    _ ≤ 8*(n Q : ℝ)*D := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      linarith only [mul_le_mul_of_nonneg_right hk (zero_le_one.trans hd)]

theorem stage_period (j : ℕ) (a : Label (s.stage j)) {M : ℕ} (hM : 0 < M)
    (hm : Real.log (M : ℝ) ≤ X Q (j*k Q)) :
    Real.log (2 * ((M * Fixed.q (chosen (s.stage j) a) : ℕ) : ℝ)) ≤
      10*(n Q : ℝ)*⌊Fixed.X (chosen (s.stage j) a)⌋₊ := by
  let b := chosen (s.stage j) a
  let D := (⌊Fixed.X b⌋₊ : ℝ)
  have hd : 1 ≤ D := (X_gt_one ..).le.trans (s.stage_D_lower j a)
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hq : (0 : ℝ) < Fixed.q b := by exact_mod_cast Fixed.q_pos b
  have hn : (2 : ℝ) ≤ n Q := by exact_mod_cast s.ranges.hn
  have hmq : Real.log (M : ℝ) ≤ D := hm.trans (s.stage_D_lower j a)
  have hu : Real.log (Fixed.q b) ≤ 8*(n Q : ℝ)*D := s.stage_log_q j a
  change Real.log (2 * ((M * Fixed.q b : ℕ) : ℝ)) ≤ 10*(n Q : ℝ)*D
  rw [Nat.cast_mul, Real.log_mul (by norm_num) (mul_pos hM' hq).ne',
    Real.log_mul hM'.ne' hq.ne']
  linarith only [hd, hmq, hu, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),
    mul_le_mul_of_nonneg_right hn (zero_le_one.trans hd)]

theorem stage_log (j : ℕ) (a : Label (s.stage j)) {M : ℕ} (hM : 0 < M)
    (hm : Real.log (M : ℝ) ≤ X Q (j*k Q)) :
    Real.log ((M * Fixed.q (chosen (s.stage j) a) : ℕ) : ℝ) ≤ X Q ((j+1)*k Q) := by
  let b := chosen (s.stage j) a
  have hpos : (0 : ℝ) < (M * Fixed.q b : ℕ) :=
    by exact_mod_cast Nat.mul_pos hM (Fixed.q_pos b)
  have hn : (2 : ℝ) ≤ n Q := by exact_mod_cast s.ranges.hn
  have hwide : 10*(n Q : ℝ) ≤ X Q (j*k Q) :=
    (mul_le_mul_of_nonneg_left (le_self_pow₀ (by linarith : 1 ≤ (n Q : ℝ))
      (by decide : (2 : ℕ) ≠ 0)) (by norm_num)).trans (s.X_wide _)
  calc
    _ ≤ Real.log (2 * ((M * Fixed.q b : ℕ) : ℝ)) :=
      Real.log_le_log hpos (le_mul_of_one_le_left hpos.le (by norm_num))
    _ ≤ 10*(n Q : ℝ)*⌊Fixed.X b⌋₊ := s.stage_period j a hM hm
    _ ≤ X Q (j*k Q) * Fixed.X b :=
      mul_le_mul hwide (Nat.floor_le (Fixed.X_pos b).le) (by positivity) (X_pos ..).le
    _ ≤ _ := s.stage_X j a

end Chowla.Bins.Supply
end
end

-- Chowla.Prefix.Construction
/-! # The concrete initial segment in the paired prime construction

The family below uses exactly the initial seed, scheduled slots, products
of rounded stage lengths, and one common suffix prime band. It has no input
hypotheses about the number of labels or the size of the public record.
-/

noncomputable section
noncomputable section
open Finset Chowla.Law
open scoped BigOperators
namespace Chowla.Prefix

open Chowla.Entropy Chowla.Sample.Schedule Filter Real
open Chowla.Entropy.StageBins (Label chosen)
namespace Scheduled

variable {Q P N : ℕ} {A : Finset ℕ} {U V ε δ B₀ e : ℝ} {cut : Cut}

/-- All the scale hypotheses for the initial segment follow from the slot bounds. -/
def scale (a : Large Q) (s : Bins.Supply Q) (hp : cutoff Q ^ 6 ≤ P) :
    Scale (slots s) Q P (cutoff Q) :=
  Block.scale (slots s) (step_range a) (s.block_separate _) s.ranges.hQ
    (s.block_lower _) (top s.ranges hp) (length s)
    (fun b c j => s.stage_d_le j.val (fun i => b (j,i)) (fun i => c (j,i)))

/-- The time and dictionary lengths are the initial lengths multiplied
by the same product of rounded stage factors. -/
theorem scale_lengths (a : Large Q) (s : Bins.Supply Q) (hp : cutoff Q ^ 6 ≤ P)
    (b : Label (slots s)) :
    (scale a s hp).T b = Q * Block.step (chosen (slots s) b) ∧
    (scale a s hp).H b = Q^2 * Block.step (chosen (slots s) b) :=
  ⟨rfl,rfl⟩

theorem scale_weight (a : Large Q) (s : Bins.Supply Q) (hp : cutoff Q ^ 6 ≤ P)
    (hw : Sample.SeedWeights A U V δ Q) (b : Label (slots s)) (z : ℕ) :
    ((scale a s hp).family (ofWeights hw)).W b z =
      Divisors.W A U V z * Fixed.L (chosen (slots s) b) z :=
  rfl

theorem scale_bound (a : Large Q) (s : Bins.Supply Q) (hp : cutoff Q ^ 6 ≤ P)
    (hw : Sample.SeedWeights A U V δ Q) (b : Label (slots s)) (z : ℕ) :
    ((scale a s hp).family (ofWeights hw)).W b z ≤ B Q (V / Divisors.mass A) (h Q) :=
  ((scale a s hp).weight_bound hw b z).trans (cap a s b (zero_le_one.trans hw.capLo))

/-- Uniform numerical conditions on the initial scale. They do not
depend on the fitted prediction or the suffix choices. -/
structure Ready (N Q : ℕ) (ε : ℝ) : Prop where
  large : Large Q
  start : N ≤ Q
  budget : ∀ s : Bins.Supply Q, exp (StageBins.budget (slots s)) - 1 ≤ ε^2
  comparison : ∀ (B₀ : ℝ) (P : ℕ), 1 ≤ B₀ → B₀ ≤ Sample.cap₀ Q →
    cutoff Q ^ 6 ≤ P → (P:ℝ) ≤ X Q (n Q) →
    Combine.Costs P (cutoff Q) (B Q B₀ (h Q)) Q ε

theorem ready_eventually (N : ℕ) (hε : 0 < ε) : ∀ᶠ Q in atTop, Ready N Q ε := by
  filter_upwards [large, eventually_ge_atTop N, budget_eventually hε, costs_eventually hε]
    with Q ha hN hb hc
  exact ⟨ha, hN, hb, hc⟩

theorem Ready.start_le (a : Ready N Q ε) : N ≤ cutoff Q :=
  a.start.trans ((by rw [sq]; exact Nat.le_mul_self Q : Q ≤ Q^2).trans
    (cutoff_lower a.large.ranges))

theorem Ready.mass (a : Ready N Q ε) (cut : Cut)
    (s : Bins.Supply Q) (hp : cutoff Q ^ 6 ≤ P)
    (hw : Sample.SeedWeights A U V δ Q) (hδ : δ ≤ ε) :
    ((scale a.large s hp).family (ofWeights hw)).Mass ε :=
  (scale a.large s hp).mass_of_weights hw cut hδ (a.budget s)

/-- At each fixed suffix the remaining row estimate can be proved along
the simultaneous refinement filter. No particular accuracy is required
until extracting the final prediction. -/
theorem Ready.candidate (a : Ready N Q ε) (hε : 0 < ε)
    (s : Bins.Supply Q) (hp : cutoff Q ^ 6 ≤ P) (hX : (P:ℝ) ≤ X Q (n Q))
    (hw : Sample.SeedWeights A U V δ Q) (hδ : δ ≤ ε)
    (he : ∀ᶠ Y in (Ascent.fits cut : Filter Obs),
      (scale a.large s hp).Messages hw cut (B Q (V / Divisors.mass A) (h Q)) e Y) :
    Combine.Candidate cut ε N e :=
  (scale a.large s hp).candidate_of_eventual hw a.start_le hε hδ (a.budget s)
    (a.comparison _ _ hw.capLo hw.capHi hp hX) he

end Scheduled

end Chowla.Prefix
end
end

-- Chowla.Prefix.Setting
/-! # Arithmetic setting for the suffix rows

A single factorial can be used for all complete-period integrals. Only
the smaller initial segment modulus is exposed to the row decoder.
-/

noncomputable section
noncomputable section
open Finset Chowla.Law
open scoped BigOperators
namespace Chowla.Prefix

open Chowla.Entropy Chowla.Sample.Schedule Filter Real
open Chowla.Entropy.StageBins (Label chosen)

namespace Scale

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ι → Slot} {Q P K : ℕ}
    (G : Scale s Q P K) (Z : Seed Q)

theorem W_period (a : Label s) :
    Haar.Depends (3*K).factorial ((G.family Z).W a) :=
  (Z.weight_period.of_dvd G.seed_dvd).mul
    ((Fixed.L_dep (chosen s a)).of_dvd (G.chosen_dvd a))

theorem W_mul {d : ℕ} (hd : (3*K).factorial.Coprime d) (a : Label s) (n : ℕ) :
    (G.family Z).W a (d*n) = (G.family Z).W a n :=
  congrArg₂ (· * ·) (Z.weight_mul (hd.of_dvd_left G.seed_dvd).symm n)
    ((Fixed.L_flags (chosen s a)).mul (fun _ hr =>
      hd.of_dvd_left ((Fixed.prime_dvd_q _ hr).trans (G.chosen_dvd a))) n)

theorem W_mean_le {M : ℕ} [NeZero M] (hm : (3*K).factorial ∣ M) (a : Label s) :
    Haar.mean M ((G.family Z).W a) ≤ 1 := by
  have hd := G.seed_dvd.trans hm
  have hq := (G.chosen_dvd a).trans hm
  have h := Haar.mean_mul M hd hq
    (G.seed_coprime.of_dvd_right (StageBins.chosen_q_dvd s a)) Z.weight_period
    (Fixed.L_dep (chosen s a))
  rw [((G.separate.fixed a).L_density hq).integral, mul_one] at h
  exact h.le.trans ((Haar.mean_mono M Z.weight_le).trans_eq (Z.uncut_mean hd))

end Scale

namespace Scheduled

variable {Q P N : ℕ} {A : Finset ℕ} {U V ε δ R₀ ξ : ℝ} {J : Type*} [Fintype J]

/-- The suffix only needs separation and size information. All arithmetic
hypotheses on the old weight follow from the actual construction. -/
theorem Ready.setting (a : Ready N Q ε) (s : Bins.Supply Q)
    (hp : cutoff Q ^ 6 ≤ P) (hX : (P:ℝ) ≤ X Q (n Q))
    (hw : Sample.SeedWeights A U V δ Q) (b : Label (slots s))
    {M : ℕ} [NeZero M] (hM : (2*P).factorial ∣ M) (j : J → Bin)
    (hs : Fixed.Separate j) (hlo : ∀ c, P ≤ Fixed.d j c)
    (hhi : ∀ c, Fixed.d j c ≤ 3 * P)
    (hl : ∀ p ∈ Fixed.S j, 3 * cutoff Q < p) (hu : ∀ p ∈ Fixed.S j, p < P)
    (hcap : Fixed.cap j ≤ R₀) (hr : 1 + 16 * log P ≤ R₀)
    (hξ : 1 / (cutoff Q : ℝ) ≤ ξ) :
    Rows.Setting M P ((scale a.large s hp).H b) (3*cutoff Q).factorial j
      (((scale a.large s hp).family (ofWeights hw)).W b)
      (B Q (V / Divisors.mass A) (h Q)) R₀ ξ := by
  let G := scale a.large s hp
  have hc := a.comparison _ _ hw.capLo hw.capHi hp hX
  have ht := G.top
  have hb := G.length b
  have hk := hc.length
  have hK : (200:ℝ) ≤ cutoff Q := by exact_mod_cast hk
  have hk1 : (1:ℝ) ≤ cutoff Q := by linarith only [hK]
  have hpk : (cutoff Q : ℝ) ≤ (primes P).card :=
    (le_self_pow₀ hk1 (show (4:ℕ) ≠ 0 by decide)).trans
      ((le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 4)).trans hc.band_card)
  have hpr : (0:ℝ) < (primes P).card := (zero_lt_one.trans_le hk1).trans_le hpk
  have hbase : (3*cutoff Q).factorial ∣ M :=
    (Nat.factorial_dvd_factorial (show 3*cutoff Q ≤ 2*P by omega)).trans hM
  have hcop (p) (h : p ∈ Fixed.S j) : (3*cutoff Q).factorial.Coprime p :=
    ((Fixed.prime j h).coprime_factorial_of_lt (hl p h)).symm
  refine ⟨?_, ?_, hs, card_pos.mp (Nat.cast_pos.mp hpr),
    (one_div_le_one_div_of_le (zero_lt_one.trans_le hk1) hpk).trans hξ, ?_, hcap, hlo, hhi,
    ?_, hu, hbase, ?_, ?_, hcop, ?_, G.W_period _ b, (G.family _).W_nonneg b,
    scale_bound a.large s hp hw b, G.W_mean_le _ hbase b, ?_, fun p h => G.W_prime _ h b⟩
  · have hq := a.large.hQ
    rw [(scale_lengths a.large s hp b).2]
    exact (by nlinarith only [hq] : 8 ≤ Q^2).trans
      (Nat.le_mul_of_pos_right _ (Block.step_pos _))
  · change G.H b < P
    omega
  · refine le_trans (add_le_add le_rfl ?_) hr
    rw [div_le_iff₀ hpr]
    linarith only [Sieve.prime_count hc.large_band]
  · intro p h
    exact hb.trans_lt ((show cutoff Q ≤ 3 * cutoff Q by omega).trans_lt (hl p h))
  · exact hs.q_dvd fun p h =>
      (Nat.dvd_factorial (Fixed.prime j h).pos (show p ≤ 2*P from by have := hu p h; omega)).trans hM
  · exact fun p h =>
      (Nat.dvd_factorial (mem_primes.mp h).2.pos (mem_primes.mp h).1.2.le).trans hM
  · exact fun p h => ((mem_primes.mp h).2.coprime_factorial_of_lt
      (ht.trans_le (mem_primes.mp h).1.1)).symm
  · intro c
    exact G.W_mul _ (Nat.Coprime.prod_right fun i _ =>
      hcop _ (mem_biUnion.mpr ⟨i, mem_univ i, (c i).property⟩)) b

end Scheduled

end Chowla.Prefix
end
end

-- Chowla.Prefix.Selection
/-! # Selecting the suffix after the common refinement

The row estimates for different suffixes are allowed to depend on the fit.
Simultaneous refinement at finitely many precisions makes the entire averaged
estimate available before selecting a single prime band.
-/

noncomputable section
noncomputable section
open Finset Chowla.Law
open scoped BigOperators
namespace Chowla.Prefix

open Chowla.Entropy Chowla.Sample.Schedule Filter Real
open Chowla.Entropy.StageBins (Label chosen)
namespace Scheduled

variable {Q N : ℕ} {A : Finset ℕ} {U V ε δ : ℝ} {cut : Cut}

/-- Extract one common suffix from a weighted mean bound which holds
eventually along the simultaneous refinement filter. -/
theorem Ready.select (a : Ready N Q ε) (hε : 0 < ε)
    (s : Bins.Supply Q) (hw : Sample.SeedWeights A U V δ Q) (hδ : δ ≤ ε)
    {J : Type*} [Fintype J] (w : J → ℝ) (hw₀ : ∀ j, 0 ≤ w j) (h1 : ∑ j, w j = 1)
    (P : J → ℕ) (hp : ∀ j, cutoff Q ^ 6 ≤ P j) (hX : ∀ j, (P j:ℝ) ≤ X Q (n Q))
    (hr : ∀ᶠ Y in (Ascent.fits cut : Filter Obs), ∃ e : J → ℝ,
      (∀ j, (scale a.large s (hp j)).Messages hw cut (B Q (V / Divisors.mass A) (h Q)) (e j) Y) ∧
      ∑ j, w j * e j ≤ ε^2 / 8192) :
    Combine.Candidate cut ε N (ε^2/8192) := by
  let t := ε / ((3*cutoff Q).factorial : ℝ)
  have hm : (0:ℝ) < (3*cutoff Q).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have ht : 0 < t := div_pos hε hm
  have hprec : ((3*cutoff Q).factorial:ℝ)*t ≤ ε := (mul_div_cancel₀ _ hm.ne').le
  have hfit : ∀ᶠ Y in (Ascent.fits cut : Filter Obs), ∀ j, Fit cut (cutoff Q * P j * 32) Y (t^2) :=
    Filter.eventually_all.mpr fun j => Ascent.eventually_fit cut _ (pow_pos ht 2)
  obtain ⟨Y, hf, e, hrec, he⟩ := (hfit.and hr).exists
  refine Combine.Candidate.select w e hw₀ h1 ?_ he
  intro j
  obtain ⟨σ,hσ,R,hrecord,herr⟩ := hrec j
  let G := scale a.large s (hp j)
  have htime (b : Label (slots s)) : G.T b * P j * 32 ≤ cutoff Q * P j * 32 :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ((G.time_le b).trans (G.length b)))
  exact G.candidate hw R a.start_le hδ (a.budget s)
    (a.comparison _ _ hw.capLo hw.capHi (hp j) (hX j)) hrecord (hf j) htime ht.le hprec herr

end Scheduled

end Chowla.Prefix
end
end
