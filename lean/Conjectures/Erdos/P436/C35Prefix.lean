import Mathlib
import Conjectures.Erdos.P436.C28Prefix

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

-- Chowla.Prefix.Average
/-! # Averaging the signed initial segment predictions

The common output is chosen independently of the final prime. At a multiple
of a top prime all the extra factors agree with their values on the low
grid, so a single signed average controls every prime in the band.
-/

noncomputable section
noncomputable section
open Finset Chowla.Law
open scoped BigOperators
namespace Chowla.Prefix

open Chowla.Entropy

namespace Family

variable {B : Type*} {ι : B → Type*} [Fintype B] [∀ b, Fintype (ι b)]
  {P : ℕ} (A : Family B ι P)

variable {u : Cut} {F : ℕ} {t ε : ℝ} {f : Obs} {C : B → Obs}

private theorem convex (x : ℝ) (hx : |x| ≤ 1) (n : ℕ) (y : ∀ b, ι b → ℝ) :
    |x - clip (∑ b, A.q b * ∑ i, A.w b i * (A.U b i n * y b i))| ≤
      |A.R n - 1| + ∑ b, A.q b * ∑ i, A.w b i * (A.U b i n * |x - y b i|) := by
  have e : x - (∑ b, A.q b * ∑ i, A.w b i * (A.U b i n * y b i)) =
      (1 - A.R n) * x + ∑ b, A.q b * ∑ i, A.w b i * (A.U b i n * (x - y b i)) := by
    simp only [R, mul_sub, sum_sub_distrib, sub_mul, sum_mul, mul_assoc, one_mul]
    ring
  refine (clip_dist hx _).trans ?_
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_sub_comm]
    exact mul_le_of_le_one_right (abs_nonneg _) hx
  · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => ?_)
    rw [abs_mul, abs_of_nonneg (A.q_nonneg b)]
    refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans ?_) (A.q_nonneg b)
    exact sum_le_sum fun i _ => le_of_eq (by
      rw [abs_mul, abs_of_nonneg (A.w_nonneg b i), abs_mul, abs_of_nonneg (A.U_nonneg b i n)])

/-- The pointwise comparison uses one observation for the whole prime band. -/
theorem prediction_le (hf : UnitBound f) (C : B → Obs) {p : ℕ} (hp : p ∈ primes P)
    (X n : ℕ) :
    |f X n - A.prediction C X (p*n)| ≤
      |A.R n - 1| + ∑ b, A.q b * ∑ i, A.w b i * A.localError f C p b i X n := by
  unfold prediction localError
  simp only [A.U_p p hp]
  exact A.convex _ (hf X n) n (fun b i => L (A.d b i) * C b X (A.d b i * (p*n)))

theorem prediction_bound (u : Cut) (hf : UnitBound f) (hC : ∀ b, UnitBound (C b))
    {p : ℕ} (hp : p ∈ primes P) :
    I u 2 (fun X n => |f X n - A.prediction C X (p*n)|) ≤
      I u 2 (fun _ n => |A.R n - 1|) +
      ∑ b, A.q b * ∑ i, A.w b i * I u 2 (A.localError f C p b i) := by
  let E (b : B) : Obs := fun X n => ∑ i, A.w b i * A.localError f C p b i X n
  have he (b : B) : Bdd (E b) :=
    bdd_weighted (A.w b) _ (A.localError_bdd hf hC p b)
  have hR := (A.R_bdd.sub (bdd_const 1)).abs
  have hq := bdd_weighted A.q E he
  refine (I_mono u 2 (hf.bdd.sub ((A.prediction_unit C).bdd.comp (p * ·))).abs (hR.add hq)
    (A.prediction_le hf C hp)).trans_eq ?_
  rw [I_add u 2 hR hq, I_weighted u 2 A.q E he]
  refine congrArg (_ + ·) (sum_congr rfl fun b _ => congrArg (A.q b * ·) ?_)
  exact I_weighted u 2 (A.w b) _ (A.localError_bdd hf hC p b)

/-- Complete-period inputs supplied by the initial segment arithmetic. -/
structure Mass (ε : ℝ) : Prop where
  unit : ∀ b i, Haar.mean A.M (A.U b i) = 1
  periodic : ∀ b, Haar.Depends A.M (A.W b)
  lower : ∀ b, 1 - ε ≤ Haar.mean A.M (A.W b)
  mix : Haar.mean A.M (fun n => (A.R n - 1)^2) ≤ ε^2

theorem full_mul (u : Cut) (k : ℕ) (b : B) {e : Obs} (he : Bdd e) :
    I u k (fun X n => A.full b n * e X n) =
      ∑ i, A.w b i * I u k (fun X n =>
        (Erase.mark (A.d b i) n * A.U b i n) * e X n) := by
  have hb (i : ι b) : Bdd (fun X n =>
      (Erase.mark (A.d b i) n * A.U b i n) * e X n) :=
    ((bdd_mark _ 0).mul (A.U_bdd b i)).mul he
  rw [← I_weighted u k (A.w b) _ hb]
  exact I_congr u k fun X n _ _ => by simp only [full, sum_mul, mul_assoc]

/-- At a fixed bin initial segment, restoring all available divisors costs at most
twice the weighted mass lost on the interval of length `16 * T`. -/
theorem inner_bound (hm : A.Mass ε) (hf : Fit u F f (t^2)) (ht : 0 ≤ t)
    (hF : ∀ b, 6*A.T b ≤ F) (hC : ∀ b, UnitBound (C b)) (p : ℕ) (b : B) :
    (∑ i, A.w b i * I u 2 (A.localError f C p b i)) ≤
      (A.M : ℝ) * (3*t) + (I u (16*A.T b) (fun X n =>
        A.W b n * rowError f C p b X n) / (A.T b : ℝ) + 32*ε) := by
  have he := rowError_bdd hf.bound hC p b
  have he' : ∀ X n, rowError f C p b X n ≤ 2 := by
    intro X n
    exact (abs_sub _ _).trans ((add_le_add (hf.bound X n) (hC b X _)).trans_eq (by norm_num))
  refine le_trans ?_ (add_le_add le_rfl (A.restore u b hm.unit (hm.periodic b) (hm.lower b) he he'))
  rw [A.full_mul u _ b he, sum_div]
  have h := sum_le_sum (s := univ) (fun i _ => mul_le_mul_of_nonneg_left
    (A.local_bound hf ht (Nat.cast_nonneg A.M) (A.U_cap hm.unit) hF hC p b i) (A.w_nonneg b i))
  simpa only [mul_add, sum_add_distrib, ← mul_div_assoc, ← sum_mul, A.w_sum b, one_mul]
    using h

theorem prime_bound (hm : A.Mass ε) (hε : 0 ≤ ε)
    (hf : Fit u F f (t^2)) (ht : 0 ≤ t)
    (hF : ∀ b, 6*A.T b ≤ F) (hC : ∀ b, UnitBound (C b))
    {p : ℕ} (hp : p ∈ primes P) :
    I u 2 (fun X n => |f X n - A.prediction C X (p*n)|) ≤
      2*ε + ((A.M : ℝ) * (3*t) + ((∑ b, A.q b *
        (I u (16*A.T b) (fun X n => A.W b n * rowError f C p b X n) / (A.T b : ℝ))) +
        32*ε)) := by
  refine (A.prediction_bound u hf.bound hC hp).trans
    (add_le_add (A.R_distance u hε hm.mix) ?_)
  have h := sum_le_sum (s := univ) (fun b _ => mul_le_mul_of_nonneg_left
    (A.inner_bound hm hf ht hF hC p b) (A.q_nonneg b))
  simpa only [mul_add, sum_add_distrib, ← sum_mul, A.q_sum, one_mul] using h

/-- A single common prime band and prediction now work without initial segment
weights. All bounds use the ordinary law, with a finite fitting tolerance. -/
theorem recovery_bound (hm : A.Mass ε) (hε : 0 ≤ ε) (hne : (primes P).Nonempty)
    (hf : Fit u F f (t^2)) (ht : 0 ≤ t)
    (hF : ∀ b, 6*A.T b ≤ F) (hC : ∀ b, UnitBound (C b)) :
    recoveryCost u P f (A.prediction C) ≤
      A.cost u f C + 34*ε + 3*((A.M : ℝ)*t) := by
  have h := expect_le_expect (s := primes P)
    (fun _ hp => A.prime_bound hm hε hf ht hF hC hp)
  simp only [expect_add_distrib, expect_const hne, expect_sum_comm,
    ← mul_expect, ← expect_div] at h
  refine h.trans_eq ?_
  unfold cost rowError
  ring

end Family

end Chowla.Prefix
end
end

-- Chowla.Prefix.Recovery
/-! # Recovery after removing the initial segment

The tolerances and length thresholds are chosen explicitly. The global
fit is needed only at the precision prescribed by the initial segment modulus.
The proof takes the ordinary cutoff limit before increasing any parameters.
-/

noncomputable section
noncomputable section
open Finset Chowla.Law
open scoped BigOperators
namespace Chowla.Prefix

namespace Family

variable {B : Type*} {ι : B → Type*} [Fintype B] [∀ b, Fintype (ι b)]
  {P : ℕ} (A : Family B ι P)

/-- Quantitative length and record budget for the fixed common suffix. -/
structure Budget (K : ℕ) (D : ∀ b, Finset (Fin (P * A.H b) → ℝ)) : Prop where
  length : ∀ b, A.H b ≤ K
  bins : Fintype.card B ≤ K
  period : Real.log A.M ≤ (K : ℝ)^3
  band : (K : ℝ)^4 ≤ (primes P).card
  words : ∀ b, (K : ℝ)^3 * Real.log (D b).card ≤ (primes P).card

/-- Prefix and suffix estimates at a single choice of parameters. -/
structure Estimates (u : Cut) (ε : ℝ) (K F : ℕ) (t : ℝ) (f : Obs)
    (C : B → Obs) (D : ∀ b, Finset (Fin (P * A.H b) → ℝ)) : Prop where
  mass : A.Mass ε
  budget : A.Budget K D
  fit : Fit u F f (t^2)
  time : ∀ b, 6*A.T b ≤ F
  tol : 0 ≤ t
  precise : (A.M : ℝ) * t ≤ ε
  bound : ∀ b, UnitBound (C b)
  slides : ∀ b, Slides (P * A.H b) (C b) (D b)
  cost : A.cost u f C ≤ ε

include A in
theorem has_bin : Nonempty B := by
  by_contra! h
  have hh := A.q_sum
  simp at hh

variable {u : Cut} {K F : ℕ} {t ε η : ℝ} {f : Obs} {C : B → Obs}
  {D : ∀ b, Finset (Fin (P * A.H b) → ℝ)}

/-- The ordinary conclusion at one scale. The error constant is `38` and
the logarithmic cost constant is `10`. -/
theorem remove (h : A.Estimates u ε K F t f C D) (hP : 0 < P)
    (hK : 0 < K) (hε : 0 ≤ ε) (he : 38*ε ≤ η) (hn : 10 ≤ η*K) :
    ∃ S : Finset (Fin P → ℝ), UnitBound (A.prediction C) ∧ Slides P (A.prediction C) S ∧
      Real.log S.card ≤ η * (primes P).card ∧
      Fit u 2 f (η^2) ∧ recoveryCost u P f (A.prediction C) ≤ η := by
  obtain ⟨S, hS, hs⟩ := A.slides_budget hP h.budget.length h.slides hK h.budget.bins
    h.budget.period h.budget.band h.budget.words
  have hK' : (0:ℝ) < K := Nat.cast_pos.mpr hK
  have hprime : (primes P).Nonempty := card_pos.mp (Nat.cast_pos (α := ℝ) |>.mp
    ((pow_pos hK' 4).trans_le h.budget.band))
  refine ⟨S, A.prediction_unit C, hS, ?_, ?_, ?_⟩
  · apply le_of_mul_le_mul_left _ hK'
    exact hs.trans ((mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg _)).trans_eq (by ring))
  · obtain ⟨b⟩ := A.has_bin
    have hF := h.time b
    have hT := A.T_pos b
    have hm : (1:ℝ) ≤ A.M := by exact_mod_cast A.hM
    have ht := (le_mul_of_one_le_left h.tol hm).trans h.precise
    exact (h.fit.restrict (show 2 ≤ F by omega)).weaken
      (pow_le_pow_left₀ h.tol (by linarith only [ht, he, hε] : t ≤ η) 2)
  · exact (A.recovery_bound h.mass hε hprime h.fit h.tol h.time h.bound).trans
      (by linarith only [h.cost, h.precise, he])

end Family

/-- Arbitrarily precise initial segment estimates with arbitrarily large initial segment
and final scales. The finite alphabets can change with each choice. -/
def Supply (u : Cut) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ N : ℕ,
    ∃ P K : ℕ, N ≤ P ∧ N ≤ K ∧
    ∃ (B : Type) (ι : B → Type) (_ : Fintype B) (_ : ∀ b, Fintype (ι b))
      (A : Family B ι P) (F : ℕ) (t : ℝ) (f : Obs)
      (C : B → Obs) (D : ∀ b, Finset (Fin (P * A.H b) → ℝ)),
      A.Estimates u ε K F t f C D

/-- Removing the initial segment produces ordinary recovery at every requested
tolerance and above every requested threshold. -/
theorem recovery {u : Cut} (h : Supply u) : Recovery u := by
  intro η hη N
  obtain ⟨k, hk⟩ := exists_nat_gt (10 / η)
  let n := max (N+1) k
  obtain ⟨P, K, hP, hK, B, ι, finB, finι, A, F, t, f, C, D, est⟩ :=
    h (η / 38) (by positivity) n
  have hkK : k ≤ K := (le_max_right _ _).trans hK
  have hn : 10 ≤ η * K := by
    rw [mul_comm, ← div_le_iff₀ hη]
    exact hk.le.trans (Nat.cast_le.mpr hkK)
  have hn₀ : N+1 ≤ n := le_max_left _ _
  obtain ⟨S, hC, hD, hsize, hf, herr⟩ :=
    A.remove est (by omega) (by omega) (by positivity) (by linarith) hn
  exact ⟨P, by omega, A.prediction C, S, f, hC, hD, hsize, hf, herr⟩

end Chowla.Prefix
end
end

-- Chowla.Prefix.Records
/-! # From the record alphabet to an initial segment budget -/

noncomputable section
noncomputable section
open Finset Chowla.Law
open scoped BigOperators
namespace Chowla.Prefix

/-- Storing one residue modulo the factorial suffices for every prime
and every initial divisor below `3 * K`. -/
theorem log_factorial_bound {K : ℕ} (hk : 9 ≤ K) :
    Real.log ((3*K).factorial : ℝ) ≤ (K : ℝ)^3 := by
  have h := Real.log_le_log (Nat.cast_pos (α := ℝ) |>.mpr (Nat.factorial_pos (3*K)))
    (Nat.cast_le.mpr (Nat.factorial_le_pow (3*K)))
  rw [Nat.cast_pow, Real.log_pow] at h
  refine h.trans ((mul_le_mul_of_nonneg_left (Real.log_le_self (Nat.cast_nonneg (3*K)))
    (Nat.cast_nonneg _)).trans ?_)
  have hk' : (9 : ℝ) ≤ K := by exact_mod_cast hk
  push_cast
  linarith only [mul_le_mul_of_nonneg_left hk' (sq_nonneg (K : ℝ))]

namespace Family

variable {B : Type*} {ι : B → Type*} [Fintype B] [∀ b, Fintype (ι b)]
  {P : ℕ} (A : Family B ι P)

variable {K : ℕ} {C : B → Obs} {D : ∀ b, Finset (Fin (P * A.H b) → ℝ)}

/-- The input is an aligned record alphabet of size `L b`. One offset and
two such records give the sliding dictionary for that bin initial segment. -/
theorem budget_of_records (hP : 0 < P) (hK : 9 ≤ K) (hH : ∀ b, A.H b ≤ K)
    (hD : ∀ b, Slides (P * A.H b) (C b) (D b))
    (hB : Fintype.card B ≤ K) (hM : A.M ≤ (3*K).factorial)
    (hlog : Real.log P ≤ K) (hN : 4 * (K : ℝ)^4 ≤ (primes P).card)
    (L : B → ℕ) (hcard : ∀ b, (D b).card ≤ P * A.H b * (L b)^2)
    (hL : ∀ b, 4 * (K : ℝ)^3 * Real.log (L b) ≤ (primes P).card) :
    A.Budget K D := by
  refine ⟨hH, hB,
    (Real.log_le_log (Nat.cast_pos.mpr A.hM) (Nat.cast_le.mpr hM)).trans (log_factorial_bound hK),
    (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 4)).trans hN, ?_⟩
  intro b
  have hd : 0 < (D b).card := card_pos.mpr ⟨_, hD b 0 0⟩
  have hR := Real.log_le_log (Nat.cast_pos (α := ℝ) |>.mpr hd) (Nat.cast_le.mpr (hcard b))
  have hp : 0 < (P : ℝ) := Nat.cast_pos.mpr hP
  have hh : 0 < (A.H b : ℝ) := Nat.cast_pos.mpr (A.H_pos b)
  have hl : 0 < L b := by
    by_contra! hl
    have h := hd.trans_le (hcard b)
    simp [Nat.eq_zero_of_le_zero hl] at h
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow,
    Real.log_mul (by positivity) (by positivity), Real.log_mul hp.ne' hh.ne', Real.log_pow,
    Nat.cast_ofNat] at hR
  have h₀ := (Real.log_le_self hh.le).trans (Nat.cast_le.mpr (hH b))
  have h₁ := hR.trans (add_le_add (add_le_add hlog h₀) le_rfl)
  linarith only [mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (K:ℝ)^3), hL b, hN]

theorem W_mass_le {ε : ℝ} (hm : A.Mass ε) (u : Cut) (k : ℕ) (b : B) :
    I u k (fun _ n => A.W b n) ≤ k :=
  (I_mono u k (A.W_bdd b) (A.full_bdd b) (fun _ n => A.W_le b n)).trans_eq
    (A.full_mass u k b hm.unit)

end Family

end Chowla.Prefix
end
end

-- Chowla.Combine.RecordSize
/-! # Counting the public data in a prime-row record

All selected suffix primes are small enough that one residue modulo a
factorial contains their entire table. The estimate uses the separation
of the bins and an elementary factorial bound.
-/

noncomputable section
noncomputable section
open Finset
namespace Chowla.Combine
open Entropy

private theorem factorial_log_le {P m : ℕ} (hm : m ≤ P) :
    Real.log (m.factorial : ℝ) ≤ (m : ℝ) * Real.log P := by
  by_cases hzero : m = 0
  · simp [hzero]
  have h := Real.log_le_log (Nat.cast_pos (α := ℝ) |>.mpr (Nat.factorial_pos m))
    (Nat.cast_le.mpr (Nat.factorial_le_pow m))
  rw [Nat.cast_pow, Real.log_pow] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hzero)) (Nat.cast_le.mpr hm))
    (Nat.cast_nonneg _))

theorem record_size {P K L M : ℕ} {ι : Type*} [Fintype ι] {b : ι → Bin}
    (hK : 200 ≤ K) (hP : K^9 ≤ P) (hlog : Real.log P ≤ K)
    (hL : 0 < L) (hD : (K:ℝ)^6 * Real.log L ≤ P) (hm : 0 < M)
    (hM : M ≤ (3*K).factorial) (hs : Fixed.Separate b)
    (hb : ∀ p ∈ Fixed.S b, p*K^7 ≤ P) :
    (K:ℝ)^5 * Real.log ((L*(M*Fixed.q b):ℕ):ℝ) ≤ P := by
  have hK' : 0 < K := by omega
  have hk : (200:ℝ) ≤ K := by exact_mod_cast hK
  let m := P / K^7
  have hm₀ : m ≤ P := Nat.div_le_self _ _
  have hd : Fixed.q b ∣ m.factorial := by
    refine hs.q_dvd fun p hp => Nat.dvd_factorial (Fixed.prime b hp).pos ?_
    exact (Nat.le_div_iff_mul_le (pow_pos hK' 7)).mpr (hb p hp)
  have hq := Real.log_le_log (Nat.cast_pos (α := ℝ) |>.mpr (Fixed.q_pos b))
    (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.factorial_pos _) hd))
  have hq' := hq.trans ((factorial_log_le hm₀).trans
    (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)))
  have hq'' : (K:ℝ)^6 * Real.log (Fixed.q b) ≤ P := by
    refine (mul_le_mul_of_nonneg_left hq' (by positivity : 0 ≤ (K:ℝ)^6)).trans ?_
    have hm' : (m : ℝ) * (K:ℝ)^7 ≤ P := by exact_mod_cast Nat.div_mul_le_self P (K^7)
    linarith only [hm']
  have hm' := (Real.log_le_log (Nat.cast_pos (α := ℝ) |>.mpr hm)
    (Nat.cast_le.mpr hM)).trans (Prefix.log_factorial_bound (show 9 ≤ K by omega))
  have hm'' : (K:ℝ)^6 * Real.log M ≤ P := by
    refine (mul_le_mul_of_nonneg_left hm' (by positivity : 0 ≤ (K:ℝ)^6)).trans ?_
    rw [← pow_add]
    exact_mod_cast hP
  have hq₀ := Fixed.q_pos b
  rw [Nat.cast_mul, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)]
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hK' : (0:ℝ) < K)
  linarith only [hq'', hm'', hD, mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg P : (0:ℝ) ≤ P),
    Nat.cast_nonneg P (α := ℝ)]

end Chowla.Combine
end
end

-- Chowla.Combine.Upper
/-! # Combining the fitted rows into one upper-scale word -/

noncomputable section
open Finset
open scoped BigOperators
noncomputable section
namespace Chowla.Combine
open Law Erase

variable {σ : Type*} {P H : ℕ} {B K t : ℝ} {Y : Obs}
  {W : ℕ → ℝ} {Z : ℕ → ℕ → σ} {A : σ → ℕ → Fin (P*H) → ℝ}

/-- Contents available in a record. The decoder may prescribe arbitrary
bounded outputs on records which do not actually occur. -/
structure Decodes (P H : ℕ) (B : ℝ) (W : ℕ → ℝ) (Z : ℕ → ℕ → σ)
    (A : σ → ℕ → Fin (P*H) → ℝ) : Prop where
  bound : ∀ d, ∀ p ∈ primes P, ∀ v, |A d p v| ≤ 1
  weights : ∃ V : σ → Fin (P*H) → ℝ, (∀ d v, 0 ≤ V d v ∧ V d v ≤ B) ∧
    ∀ X n v, V (Z X n) v = W (n+v.val)

theorem Decodes.weight_le (h : Decodes P H B W Z A) (hP : 0 < P) (hH : 0 < H) (n : ℕ) :
    0 ≤ W n ∧ W n ≤ B := by
  obtain ⟨V,hV,he⟩ := h.weights
  simpa only [he, Nat.add_zero] using hV (Z 0 n) ⟨0, Nat.mul_pos hP hH⟩

theorem Decodes.weight_bdd (h : Decodes P H B W Z A) (hP : 0 < P) (hH : 0 < H) :
    Bdd (fun _ n => W n) :=
  ⟨B, fun _ n => (abs_of_nonneg (h.weight_le hP hH n).1).le.trans (h.weight_le hP hH n).2⟩

def rowLoss (P H : ℕ) (W : ℕ → ℝ) (Z : ℕ → ℕ → σ) (A : σ → ℕ → Fin (P*H) → ℝ)
    (Y : Obs) : Obs := fun X n =>
  𝔼 p ∈ primes P, 𝔼 v : Fin (P*H),
    mark p (n+v.val) * W (n+v.val) * (1 + otherMark P p (n+v.val)) *
      (A (Z X n) p v - Y X (n+v.val))^2

theorem bdd_otherMark (P p : ℕ) : Bdd (fun _ n => otherMark P p n) := by
  apply bdd_expect (primes P) (fun q _ n => if q = p then 0 else mark q n)
  intro q _
  by_cases h : q = p
  · simp only [ite_eq_left h]
    exact bdd_const _
  simp only [ite_eq_right h]
  exact bdd_mark q 0

theorem Decodes.bdd_rowLoss (h : Decodes P H B W Z A) (hP : 0 < P) (hH : 0 < H)
    (hY : Bdd Y) : Bdd (rowLoss P H W Z A Y) := by
  apply bdd_expect (primes P) (fun p X n => 𝔼 v : Fin (P*H),
    mark p (n+v.val) * W (n+v.val) * (1 + otherMark P p (n+v.val)) *
      (A (Z X n) p v - Y X (n+v.val))^2)
  intro p hp
  apply bdd_expect univ (fun (v : Fin (P*H)) X n =>
    mark p (n+v.val) * W (n+v.val) * (1 + otherMark P p (n+v.val)) *
      (A (Z X n) p v - Y X (n+v.val))^2)
  intro v _
  have ha : UnitBound (fun X n => A (Z X n) p v) := fun _ _ => h.bound _ p hp v
  exact (((bdd_mark p v.val).mul ((h.weight_bdd hP hH).comp (· + v.val))).mul
    ((bdd_const 1).add ((bdd_otherMark P p).comp (· + v.val)))).mul
      (ha.bdd.sub (hY.comp (· + v.val))).sq

def combined (P H : ℕ) (A : σ → ℕ → Fin (P*H) → ℝ) (d : σ) (v : Fin (P*H)) : ℝ :=
  -center P (fun p => A d p v)

theorem Decodes.combined_bound (h : Decodes P H B W Z A) (hs : (primes P).Nonempty)
    (d : σ) (v : Fin (P*H)) : |combined P H A d v| ≤ 1 :=
  (abs_neg _).le.trans (center_bound hs fun p hp => h.bound d p hp v)

def combinedLoss (P H : ℕ) (W : ℕ → ℝ) (Z : ℕ → ℕ → σ)
    (A : σ → ℕ → Fin (P*H) → ℝ) (Y : Obs) : Obs := fun X n =>
  𝔼 v : Fin (P*H), markMean P X (n+v.val) * W (n+v.val) *
    (combined P H A (Z X n) v - (-Y X (n+v.val)))^2

theorem Decodes.bdd_combinedLoss (h : Decodes P H B W Z A) (hP : 0 < P) (hH : 0 < H)
    (hs : (primes P).Nonempty) (hY : Bdd Y) : Bdd (combinedLoss P H W Z A Y) := by
  have hn : Bdd (fun X n => -Y X n) := by simpa using (bdd_const (-1)).mul hY
  apply bdd_expect univ (fun (v : Fin (P*H)) X n => markMean P X (n+v.val) * W (n+v.val) *
    (combined P H A (Z X n) v - (-Y X (n+v.val)))^2)
  intro v _
  have hc : UnitBound (fun X n => combined P H A (Z X n) v) :=
    fun _ _ => h.combined_bound hs _ v
  exact (((reads_markMean P).bdd.mul (h.weight_bdd hP hH)).comp (· + v.val)).mul
    (hc.bdd.sub (hn.comp (· + v.val))).sq

def penalty (P D : ℕ) (B K t : ℝ) : ℝ :=
  K * Combine.price (primes P).card D t + tailCost P B K

/-- The cutoff selector can be arbitrary, even a function of all prime residues. -/
theorem Decodes.combined_le [Fintype σ] (h : Decodes P H B W Z A)
    (hP : 0 < P) (hH : 0 < H) (hs : (primes P).Nonempty) (hY : Bdd Y)
    (hK : 0 < K) (hBK : 4*B ≤ K) (ht : 0 < t) (ht' : t ≤ 1/3) (u : Cut) (b : ℕ) :
    I u b (combinedLoss P H W Z A Y) ≤ 8 * I u b (rowLoss P H W Z A Y) +
      2 * b * penalty P (Fintype.card σ) B K t := by
  let : NeZero (P*H) := ⟨(Nat.mul_pos hP hH).ne'⟩
  obtain ⟨V,hV,hW⟩ := h.weights
  let F (d : σ) := clipped P H K (V d) (A d)
  have he (d : σ) : Earlier P H K (F d) := clipped_earlier hs (hV d) (h.bound d) hK hBK
  let S : Obs := fun X n => 𝔼 p ∈ primes P, score P H (F (Z X n)) p n
  let U : Obs := fun _ n => 𝔼 v : Fin (P*H), tail P B K (n+v.val)
  have hS : Bdd S := bdd_scores he hP hH hK Z
  have hU : Bdd U := bdd_expect univ (fun (v : Fin (P*H)) _ n => tail P B K (n+v.val))
    (fun v _ => (bdd_tail P B K).comp (· + v.val))
  have hR := h.bdd_rowLoss hP hH hY
  have hpt (X n : ℕ) : combinedLoss P H W Z A Y X n ≤
      8 * rowLoss P H W Z A Y X n + 2 * (S X n + U X n) := by
    have hav := expect_le_expect (s := univ) (fun (v : Fin (P*H)) _ =>
      point_clipped hs (hV (Z X n)) (h.bound (Z X n)) hK v (n+v.val) (Y X (n+v.val)))
    simp only [newError, oldError, hW, expect_add_distrib, ← mul_expect] at hav
    unfold combinedLoss combined rowLoss S U score F
    simp only [neg_sub_neg, sub_sq_comm (Y X _), markMean, expect_mul]
    rw [expect_comm (primes P) univ, expect_comm (primes P) univ]
    exact hav
  refine (I_mono u b (h.bdd_combinedLoss hP hH hs hY)
    (((bdd_const 8).mul hR).add ((bdd_const 2).mul (hS.add hU))) hpt).trans ?_
  rw [I_add _ _ ((bdd_const 8).mul hR) ((bdd_const 2).mul (hS.add hU)),
    I_const_mul _ _ _ hR, I_const_mul _ _ _ (hS.add hU), I_add _ _ hS hU]
  have h₁ : I u b S ≤ b * (K * Combine.price (primes P).card (Fintype.card σ) t) :=
    I_scores u b he hP hH hs hK Z ht ht'
  have h₂ : I u b U ≤ b * tailCost P B K := by
    unfold U
    rw [I_average_shift u b (bdd_tail P B K) univ univ_nonempty (fun i : Fin (P*H) => i.val)]
    exact I_tail u b B hK hs
  unfold penalty
  linarith only [h₁, h₂]

/-- A common upper prediction, with the sign already reversed for use
on the quotient grid. Its dictionary controls every sliding window. -/
theorem Decodes.upper [Fintype σ] (h : Decodes P H B W Z A)
    (hP : 0 < P) (hH : 0 < H) (hs : (primes P).Nonempty) (hY : Bdd Y)
    (hK : 0 < K) (hBK : 4*B ≤ K) (ht : 0 < t) (ht' : t ≤ 1/3) (u : Cut) (b : ℕ) :
    ∃ (C : Obs) (D : Finset (Fin (P*H) → ℝ)),
      UnitBound C ∧ Slides (P*H) C D ∧ D.card ≤ P*H * (Fintype.card σ)^2 ∧
      I u b (fun X n => markMean P X n * W n * (C X n + Y X n)^2) ≤
        8 * I u b (rowLoss P H W Z A Y) + 2 * b * penalty P (Fintype.card σ) B K t := by
  let : NeZero (P*H) := ⟨(Nat.mul_pos hP hH).ne'⟩
  have hn : Bdd (fun X n => -Y X n) := by simpa using (bdd_const (-1)).mul hY
  obtain ⟨C,D,hC,hD,hsize,herr⟩ := assemble u b
    ((reads_markMean P).bdd.mul (h.weight_bdd hP hH)) hn Z
    (combined P H A) (h.combined_bound hs)
  refine ⟨C,D,hC,hD,hsize,?_⟩
  have hu := h.combined_le hP hH hs hY hK hBK ht ht' u b
  exact (by simpa only [sub_neg_eq_add] using herr.trans hu)

end Chowla.Combine
end
end

-- Chowla.Combine.Transfer
/-! # Returning a common prediction to the quotient grid

On a multiple of p, the common upper prediction has been given the sign
opposite to the fitted upper word. The negative sign of a prime therefore
restores the original prediction at the lower scale.
-/

noncomputable section
open Finset
open scoped BigOperators
noncomputable section
namespace Chowla.Combine
open Law Erase

variable {σ : Type*} {P H p T F : ℕ} {B K t τ θ : ℝ} {Y C : Obs}
  {W : ℕ → ℝ} {Z : ℕ → ℕ → σ} {A : σ → ℕ → Fin (P*H) → ℝ} {u : Cut}

def lowCost (u : Cut) (T P : ℕ) (W : ℕ → ℝ) (Y C : Obs) : ℝ :=
  (𝔼 p ∈ primes P, I u (16*T) (fun X n => W n * |Y X n - C X (p*n)|)) / (T : ℝ)

private theorem mass_pull (u : Cut) (hp : p ∈ primes P)
    (hW : Bdd (fun _ n => W n)) (hw : ∀ n, 0 ≤ W n) (hwp : ∀ n, W (p*n) = W n)
    (hY : Bdd Y) (hC : Bdd C) (T : ℕ) :
    P * I u (16*T) (fun X n => W n * (C X (p*n) + Y X (p*n))^2) ≤
      I u (T*P*32) (fun X n => mark p n * W n * (C X n + Y X n)^2) := by
  obtain ⟨⟨hl,hu⟩, hp'⟩ := mem_primes.mp hp
  have hB := hW.mul ((hC.add hY).sq.comp (p * ·))
  have htime : p*(16*T) ≤ T*P*32 := by
    linarith only [Nat.mul_le_mul_right T hu.le]
  have hm : Bdd (fun _ n => mark p n) := bdd_mark p 0
  refine le_trans ?_ (I_prefix u htime ((hm.mul hW).mul (hC.add hY).sq) fun X n =>
    mul_nonneg (mul_nonneg (mark_nonneg _ _) (hw _)) (sq_nonneg _))
  simp only [mark, ite_mul, zero_mul]
  rw [I_dilate u (16*T) (fun X n => (p : ℝ) * W n * (C X n + Y X n)^2) hp'.pos]
  simp only [hwp, mul_assoc]
  rw [I_const_mul u (16*T) _ hB]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl)
    (I_nonneg u (16*T) hB fun X n => mul_nonneg (hw n) (sq_nonneg _))

private theorem young (x y z τ : ℝ) :
    τ * |x-y| ≤ τ^2 + (y+z)^2 + (z+x)^2 := by
  have h := sq_nonneg (2*τ - |x-y|)
  have he := sq_abs (x-y)
  linarith only [h, he, sq_nonneg (x+y+2*z), sq_nonneg (y+z), sq_nonneg (z+x)]

private theorem low_cost_prime (hP : 0 < P) (hp : p ∈ primes P)
    (hY : Fit u F Y (t^2)) (hF : T*P*32 ≤ F) (hC : UnitBound C)
    (hW : Bdd (fun _ n => W n)) (hw : ∀ n, 0 ≤ W n ∧ W n ≤ B)
    (hwp : ∀ n, W (p*n) = W n)
    (hm : I u (16*T) (fun _ n => W n) ≤ (16*T : ℝ)) (τ : ℝ) :
    τ * I u (16*T) (fun X n => W n * |Y X n - C X (p*n)|) ≤
      τ^2 * (16*T : ℝ) + I u (T*P*32) (fun X n =>
        mark p n * W n * (C X n + Y X n)^2) / P + B * (4*t^2) := by
  have hB := (hw 0).1.trans (hw 0).2
  have hp' := (mem_primes.mp hp).2
  have htime : p*(16*T) ≤ F := by
    apply le_trans _ hF
    linarith only [Nat.mul_le_mul_right T (mem_primes.mp hp).1.2.le]
  have hcov : I u (16*T) (fun X n => (Y X (p*n) + Y X n)^2) ≤ 4*t^2 := by
    simpa only [sqerr, L_prime hp', neg_one_mul, sub_neg_eq_add]
      using hY.covariance hp'.pos htime
  have h₁ := hW.mul (hY.bound.bdd.sub (hC.bdd.comp (p * ·))).abs
  have h₂ := (bdd_const (τ^2)).mul hW
  have h₃ := hW.mul ((hC.bdd.add hY.bound.bdd).sq.comp (p * ·))
  have h₄ := ((hY.bound.bdd.comp (p * ·)).add hY.bound.bdd).sq
  have h₅ := (bdd_const B).mul h₄
  have hpt := I_mono u (16*T) ((bdd_const τ).mul h₁) ((h₂.add h₃).add h₅) (by
    intro X n
    linarith only [mul_le_mul_of_nonneg_left (young (Y X n) (C X (p*n)) (Y X (p*n)) τ) (hw n).1,
      mul_le_mul_of_nonneg_right (hw n).2 (sq_nonneg (Y X (p*n) + Y X n))])
  rw [I_const_mul _ _ _ h₁, I_add _ _ (h₂.add h₃) h₅, I_add _ _ h₂ h₃,
    I_const_mul _ _ _ hW, I_const_mul _ _ _ h₄] at hpt
  have hmass := mass_pull u hp hW (fun n => (hw n).1) hwp hY.bound.bdd hC.bdd T
  rw [mul_comm (P : ℝ), ← le_div_iff₀ (Nat.cast_pos.mpr hP : (0:ℝ) < P)] at hmass
  exact hpt.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hm (sq_nonneg _)) hmass)
    (mul_le_mul_of_nonneg_left hcov hB))

/-- The bound is linear in the upper squared error, which can then be
averaged over all the initial segment data before fixing a tolerance. -/
theorem low_cost_le (hP : 0 < P) (hT : 0 < T) (hs : (primes P).Nonempty)
    (hY : Fit u F Y (t^2)) (hF : T*P*32 ≤ F) (hC : UnitBound C)
    (hW : Bdd (fun _ n => W n)) (hw : ∀ n, 0 ≤ W n ∧ W n ≤ B)
    (hwp : ∀ p ∈ primes P, ∀ n, W (p*n) = W n)
    (hm : I u (16*T) (fun _ n => W n) ≤ (16*T : ℝ)) (τ : ℝ) :
    τ * lowCost u T P W Y C ≤ 16*τ^2 + (1 / (T*P : ℝ)) *
      I u (T*P*32) (fun X n => markMean P X n * W n * (C X n + Y X n)^2) + 4*B*t^2 := by
  have h := expect_le_expect (s := primes P) (fun _ hp =>
    low_cost_prime hP hp hY hF hC hW hw (hwp _ hp) hm τ)
  simp only [expect_add_distrib, expect_const hs, ← mul_expect, ← expect_div] at h
  have hZ (p : ℕ) : Bdd (fun X n => mark p n * W n * (C X n + Y X n)^2) :=
    ((bdd_mark p 0).mul hW).mul (hC.bdd.add hY.bound.bdd).sq
  rw [← I_expect u (T*P*32) (primes P)
    (fun p X n => mark p n * W n * (C X n + Y X n)^2) (fun p _ => hZ p)] at h
  have hB := (hw 0).1.trans (hw 0).2
  have hT' : (1 : ℝ) ≤ T := by exact_mod_cast hT
  unfold lowCost
  simp only [markMean, expect_mul]
  rw [← mul_div_assoc]
  refine (div_le_div_of_nonneg_right h (Nat.cast_nonneg T)).trans ?_
  rw [add_div]
  apply add_le_add
  · exact le_of_eq (by field_simp)
  · exact (div_le_self (by positivity) hT').trans_eq (by ring)

/-- Combination at one fixed initial segment. The sign is chosen so that C on the
prime multiples predicts Y on the lower scale. -/
theorem Decodes.lower [Fintype σ] (h : Decodes P H B W Z A)
    (hP : 0 < P) (hH : 0 < H) (hT : 0 < T) (hs : (primes P).Nonempty)
    (hY : Fit u F Y (t^2)) (hF : T*P*32 ≤ F)
    (hwp : ∀ p ∈ primes P, ∀ n, W (p*n) = W n)
    (hm : I u (16*T) (fun _ n => W n) ≤ (16*T : ℝ))
    (hK : 0 < K) (hBK : 4*B ≤ K) (hθ : 0 < θ) (hθ' : θ ≤ 1/3) (τ : ℝ) :
    ∃ (C : Obs) (D : Finset (Fin (P*H) → ℝ)),
      UnitBound C ∧ Slides (P*H) C D ∧ D.card ≤ P*H * (Fintype.card σ)^2 ∧
      τ * lowCost u T P W Y C ≤ 16*τ^2 + 8 * before u T P H W Z A Y +
        64 * penalty P (Fintype.card σ) B K θ + 4*B*t^2 := by
  obtain ⟨C,D,hC,hD,hcard,hcost⟩ := h.upper hP hH hs hY.bound.bdd hK hBK hθ hθ' u (T*P*32)
  refine ⟨C,D,hC,hD,hcard,?_⟩
  refine (low_cost_le hP hT hs hY hF hC (h.weight_bdd hP hH)
    (h.weight_le hP hH) hwp hm τ).trans ?_
  refine (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hcost
    (show 0 ≤ 1 / (T*P : ℝ) by positivity))) le_rfl).trans_eq ?_
  change _ = 16*τ^2 + 8 * (1 / (T*P : ℝ) * I u (T*P*32) (rowLoss P H W Z A Y)) +
    64 * penalty P (Fintype.card σ) B K θ + 4*B*t^2
  push_cast
  field_simp
  ring

end Chowla.Combine
end
end

-- Chowla.Combine.Family
/-! # Combining all prefixes in a common prime band

Here Q is a clipping threshold and K an upper bound for the word lengths
before the final suffix. The available record budget pays for the exposure
at parameter Q⁻². The comparison with the lower word uses tolerance ε/32.
-/

noncomputable section
open Finset
open scoped BigOperators
noncomputable section
namespace Chowla.Combine
open Law

variable {P K F : ℕ} {B Q t ε : ℝ} {Y : Obs} {u : Cut}

/-- Uniform bound on the two costs of choosing the common row. -/
def charge (P : ℕ) (B Q : ℝ) : ℝ :=
  (10 + 256*B^2 * (1 + (P : ℝ) / (primes P).card)) / Q

theorem penalty_le {D : ℕ} (hs : (primes P).Nonempty)
    (hQ : 2 ≤ Q) (hQK : Q^2 ≤ K) (hD : 0 < D)
    (hL : 4 * (K:ℝ)^3 * Real.log D ≤ (primes P).card) (B : ℝ) :
    penalty P D B Q (1 / Q^2) ≤ charge P B Q := by
  have hQ₀ : 0 < Q := by linarith
  have hK : 1 ≤ (K : ℝ) := by nlinarith
  have hM : (0:ℝ) < (primes P).card := Nat.cast_pos.mpr (card_pos.mpr hs)
  have hlog : 0 ≤ Real.log D :=
    Real.log_nonneg (by exact_mod_cast hD)
  have hpow : Q^4 ≤ 4 * (K:ℝ)^3 := by
    have h := pow_le_pow_left₀ (sq_nonneg Q) hQK 2
    linarith only [h, mul_le_mul_of_nonneg_right hK (sq_nonneg (K:ℝ)), sq_nonneg (K:ℝ)]
  have hbound := (mul_le_mul_of_nonneg_right hpow hlog).trans hL
  have hp : price (primes P).card D (1 / Q^2) ≤ 10 / Q^2 := by
    unfold price
    field_simp
    linarith only [hbound]
  unfold penalty charge tailCost
  exact (add_le_add (mul_le_mul_of_nonneg_left hp hQ₀.le) le_rfl).trans_eq (by field_simp; ring)

variable {β : Type*} {ι : β → Type*} [Fintype β] [∀ b, Fintype (ι b)]
  {A : Prefix.Family β ι P} {σ : β → Type*}

/-- A record selector and its readout for each initial segment. The prime band,
the fit, and the law are common to every initial segment. -/
structure Records (A : Prefix.Family β ι P) (B : ℝ) (σ : β → Type*) where
  pick : ∀ b, ℕ → ℕ → σ b
  row : ∀ b, σ b → ℕ → Fin (P*A.H b) → ℝ
  decodes : ∀ b, Decodes P (A.H b) B (A.W b) (pick b) (row b)

namespace Records

def meanBefore (R : Records A B σ) (u : Cut) (Y : Obs) : ℝ :=
  ∑ b, A.q b * before u (A.T b) P (A.H b) (A.W b) (R.pick b) (R.row b) Y

variable [∀ b, Fintype (σ b)] {R : Records A B σ}

/-- Uniform estimates for each candidate suffix, before making the choice. -/
structure Inputs (R : Records A B σ) (u : Cut) (ε : ℝ) (K F : ℕ) (Q t : ℝ) (Y : Obs) : Prop where
  mass : A.Mass ε
  band_pos : 0 < P
  length_pos : 9 ≤ K
  length : ∀ b, A.H b ≤ K
  bins : Fintype.card β ≤ K
  period : A.M ≤ (3*K).factorial
  band_log : Real.log P ≤ K
  band_card : 4 * (K : ℝ)^4 ≤ (primes P).card
  records : ∀ b, 4 * (K:ℝ)^3 * Real.log (Fintype.card (σ b)) ≤ (primes P).card
  invariant : ∀ b, ∀ p ∈ primes P, ∀ n, A.W b (p*n) = A.W b n
  fit : Fit u F Y (t^2)
  time : ∀ b, A.T b * P * 32 ≤ F
  tol : 0 ≤ t
  precise : (A.M : ℝ) * t ≤ ε
  threshold : 2 ≤ Q
  scale : Q^2 ≤ K
  cap : 4*B ≤ Q
  fit_error : B*t^2 ≤ ε^2/8192
  exposure_error : charge P B Q ≤ ε^2/8192

/-- At the chosen suffix the row fitting error is small on average over all prefixes. -/
structure Ready (R : Records A B σ) (u : Cut) (ε : ℝ) (K F : ℕ) (Q t : ℝ) (Y : Obs) : Prop
    extends R.Inputs u ε K F Q t Y where
  row_error : R.meanBefore u Y ≤ ε^2/8192

/-- Combining each initial segment separately loses no factor equal to the number
of prefixes. All tolerances are fixed before averaging. -/
theorem Ready.estimates (h : R.Ready u ε K F Q t Y) (hε : 0 < ε) :
    ∃ (C : β → Obs) (D : ∀ b, Finset (Fin (P*A.H b) → ℝ)),
      A.Estimates u ε K F t Y C D := by
  have hK : (0 : ℝ) < K := Nat.cast_pos.mpr (by have := h.length_pos; omega)
  have hs : (primes P).Nonempty :=
    card_pos.mp (Nat.cast_pos (α := ℝ) |>.mp (lt_of_lt_of_le (by positivity) h.band_card))
  have hQ := h.threshold
  have hQ' : 0 < Q := by linarith
  have hθ : 1 / Q^2 ≤ 1/3 :=
    one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  let τ := ε/32
  have hall (b : β) := (R.decodes b).lower h.band_pos (A.H_pos b) (A.T_pos b) hs h.fit
    (h.time b) (h.invariant b) (by simpa using A.W_mass_le h.mass u (16*A.T b) b)
    hQ' h.cap (by positivity) hθ τ
  choose C D hC hD hcard hcost using hall
  have hbudget := A.budget_of_records h.band_pos h.length_pos h.length hD
    h.bins h.period h.band_log h.band_card (fun b => Fintype.card (σ b)) hcard h.records
  have htime (b : β) : 6 * A.T b ≤ F := by
    refine le_trans ?_ (h.time b)
    have := Nat.le_mul_of_pos_right (A.T b) h.band_pos
    omega
  refine ⟨C,D,h.mass,hbudget,h.fit,htime,h.tol,h.precise,hC,hD,?_⟩
  have hc (b : β) : A.q b * (τ * lowCost u (A.T b) P (A.W b) Y (C b)) ≤
      A.q b * (16*τ^2 + 8 * before u (A.T b) P (A.H b) (A.W b) (R.pick b) (R.row b) Y +
        64 * charge P B Q + 4*B*t^2) := by
    have hd : 0 < Fintype.card (σ b) := Fintype.card_pos_iff.mpr ⟨R.pick b 0 0⟩
    refine mul_le_mul_of_nonneg_left ((hcost b).trans ?_) (A.q_nonneg b)
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (penalty_le hs hQ h.scale hd (h.records b) B) (by norm_num))) le_rfl
  have hsum : τ * A.cost u Y C ≤ 16*τ^2 + 8*R.meanBefore u Y + 64*charge P B Q + 4*B*t^2 := by
    have hq := sum_le_sum (s := univ) (fun b _ => hc b)
    simp only [mul_add, sum_add_distrib, ← sum_mul, A.q_sum, one_mul] at hq
    simp only [mul_left_comm (A.q _) τ, mul_left_comm (A.q _) (8:ℝ), ← mul_sum] at hq
    exact hq
  have hτ : 0 < τ := by unfold τ; positivity
  apply le_of_mul_le_mul_left _ hτ
  unfold τ at hsum ⊢
  linarith only [hsum, h.fit_error, h.row_error, h.exposure_error, sq_nonneg ε]

end Records

end Chowla.Combine
end
end

-- Chowla.Combine.Supply
/-! # Choosing one suffix and reducing to the initial segment estimates

The choice can change the prime scale, the lengths, and the record
alphabets. The initial segment average is taken before making this choice.
-/

noncomputable section
noncomputable section
open Finset
namespace Chowla.Combine
open Law

/-- Data at a candidate suffix, with a declared bound on the weighted
row fitting error. The initial segment family includes all initial segment choices. -/
def Candidate (u : Cut) (ε : ℝ) (N : ℕ) (e : ℝ) : Prop :=
  ∃ P K : ℕ, N ≤ P ∧ N ≤ K ∧
  ∃ (β : Type) (ι : β → Type) (_ : Fintype β) (_ : ∀ b, Fintype (ι b))
    (A : Prefix.Family β ι P) (B : ℝ) (σ : β → Type) (_ : ∀ b, Fintype (σ b))
    (R : Records A B σ) (F : ℕ) (Q t : ℝ) (Y : Obs),
    R.Inputs u ε K F Q t Y ∧ R.meanBefore u Y ≤ e

/-- One common suffix giving enough accuracy for all prefixes together. -/
def Supply (u : Cut) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, Candidate u ε N (ε^2/8192)

variable {u : Cut} {ε : ℝ} {N : ℕ}

theorem Candidate.select {δ : Type*} [Fintype δ] (w e : δ → ℝ)
    (hw : ∀ d, 0 ≤ w d) (h1 : ∑ d, w d = 1)
    (h : ∀ d, Candidate u ε N (e d)) (havg : ∑ d, w d * e d ≤ ε^2/8192) :
    Candidate u ε N (ε^2/8192) := by
  have hne : (univ : Finset δ).Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty.mp hne, sum_empty] at h1
    exact zero_ne_one h1
  obtain ⟨d, _, hd⟩ := exists_min_image univ e hne
  have hmin : e d ≤ ε^2/8192 := by
    calc
      _ = ∑ i, w i * e d := by rw [← sum_mul, h1, one_mul]
      _ ≤ _ := (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hd i hi) (hw i)).trans havg
  obtain ⟨P,K,hP,hK,β,ι,hβ,hι,A,B,σ,hσ,R,F,Q,t,Y,hi,he⟩ := h d
  exact ⟨P,K,hP,hK,β,ι,hβ,hι,A,B,σ,hσ,R,F,Q,t,Y,hi,he.trans hmin⟩

/-- The input with one weighted mean over suffixes suffices. -/
theorem supply_of_mean (h : ∀ ε : ℝ, 0 < ε → ∀ N : ℕ,
    ∃ (δ : Type) (_ : Fintype δ) (w e : δ → ℝ),
      (∀ d, 0 ≤ w d) ∧ (∑ d, w d = 1) ∧
      (∀ d, Candidate u ε N (e d)) ∧ ∑ d, w d * e d ≤ ε^2/8192) : Supply u := by
  intro ε hε N
  obtain ⟨δ,hδ,w,e,hw,h1,hd,havg⟩ := h ε hε N
  exact Candidate.select w e hw h1 hd havg

theorem prefix_supply (h : Supply u) : Prefix.Supply u := by
  intro ε hε N
  obtain ⟨P,K,hP,hK,β,ι,hβ,hι,A,B,σ,hσ,R,F,Q,t,Y,hi,he⟩ := h ε hε N
  have ready : R.Ready u ε K F Q t Y := ⟨hi,he⟩
  obtain ⟨C,D,est⟩ := ready.estimates hε
  exact ⟨P,K,hP,hK,β,ι,hβ,hι,A,F,t,Y,C,D,est⟩

/-- The prime-row estimates yield a common small sliding dictionary. -/
theorem recovery (h : Supply u) : Law.Recovery u :=
  Prefix.recovery (prefix_supply h)

end Chowla.Combine
end
end

-- Chowla.Combine.Scale
/-! # Explicit scale comparisons for combining rows

The elementary lower bound for primes in a dyadic interval suffices. The
factorial modulus already used for the initial segment prediction also controls
the squared covariance error. No further fitting precision is needed.
-/

noncomputable section
noncomputable section
open Finset
namespace Chowla.Combine
open Law

structure Costs (P K : ℕ) (B Q ε : ℝ) : Prop where
  length : 200 ≤ K
  large : K^6 ≤ P
  log : Real.log P ≤ K
  threshold : 2 ≤ Q
  scale : Q^2 ≤ K
  lower : 1 ≤ B
  cap : 4*B ≤ Q
  saving : 20000000 * B^2 * Real.log P ≤ ε^2 * Q

namespace Costs

variable {P K : ℕ} {B Q ε t : ℝ} (h : Costs P K B Q ε)
include h

theorem large_band : 200^4 ≤ P :=
  calc
    200^4 ≤ K^4 := Nat.pow_le_pow_left h.length _
    _ ≤ K^6 := Nat.pow_le_pow_right (by have := h.length; omega) (by decide)
    _ ≤ _ := h.large

theorem band_pos : 0 < P := lt_of_lt_of_le (by decide) h.large_band

theorem one_le_log : 1 ≤ Real.log P := by
  have h₄ : 1 ≤ Real.log 4 := by
    rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
    linarith only [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
  exact h₄.trans (Real.log_le_log (by norm_num)
    (by exact_mod_cast (show 4 ≤ P from le_trans (by decide) h.large_band)))

theorem count : (P : ℝ) ≤ 8 * K * (primes P).card :=
  (Sieve.prime_count h.large_band).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.log (by norm_num))
      (Nat.cast_nonneg _))

theorem band_card : 4 * (K : ℝ)^4 ≤ (primes P).card := by
  have hk : (200:ℝ) ≤ K := by exact_mod_cast h.length
  have hk' : 0 < (K : ℝ) := by linarith
  apply le_of_mul_le_mul_left _ (show 0 < 8 * (K : ℝ) by positivity)
  refine le_trans ?_ h.count
  refine le_trans ?_ (show (K : ℝ)^6 ≤ P by exact_mod_cast h.large)
  linarith only [mul_le_mul_of_nonneg_right (show 32 ≤ (K:ℝ) by linarith)
    (show 0 ≤ (K:ℝ)^5 by positivity)]

theorem records {L : ℕ} (hL : (K:ℝ)^5 * Real.log L ≤ P) :
    4 * (K:ℝ)^3 * Real.log L ≤ (primes P).card := by
  have hk : (200:ℝ) ≤ K := by exact_mod_cast h.length
  have hk' : 0 < (K : ℝ) := by linarith
  have hlog : 0 ≤ Real.log L := by
    by_cases hl : L = 0
    · simp [hl]
    exact Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hl)
  apply le_of_mul_le_mul_left _ (show 0 < 8 * (K : ℝ) by positivity)
  refine le_trans ?_ (hL.trans h.count)
  linarith only [mul_le_mul_of_nonneg_right (show 32 ≤ (K:ℝ) by linarith)
    (show 0 ≤ (K:ℝ)^4 * Real.log L by positivity)]

theorem exposure_error : charge P B Q ≤ ε^2 / 8192 := by
  have hQ : 0 < Q := by linarith only [h.threshold]
  have hk : 0 < (K:ℝ) := Nat.cast_pos.mpr (by have := h.length; omega)
  have hm : (0:ℝ) < (primes P).card := lt_of_lt_of_le (by positivity) h.band_card
  have hcnt := (div_le_iff₀ hm).mpr (Sieve.prime_count h.large_band)
  have hlog := h.one_le_log
  have hB : 1 ≤ B^2 := one_le_pow₀ h.lower
  have hprod := one_le_mul_of_one_le_of_one_le hB hlog
  unfold charge
  rw [div_le_iff₀ hQ]
  linarith only [h.saving, hprod, mul_le_mul_of_nonneg_left hlog (sq_nonneg B),
    mul_le_mul_of_nonneg_left hcnt (sq_nonneg B)]

theorem fit_error (ht : 0 ≤ t) (hprec : ((3*K).factorial : ℝ) * t ≤ ε) :
    B*t^2 ≤ ε^2/8192 := by
  have hk : (200:ℝ) ≤ K := by exact_mod_cast h.length
  have hB : B ≤ (K:ℝ) := by nlinarith only [h.cap, h.threshold, h.scale]
  have hfac : (K:ℝ)^2 ≤ (3*K).factorial := by
    have hn : K^2 ≤ (3*K).factorial := by
      refine le_trans ?_ (Nat.factorial_le (show K+1 ≤ 3*K by have := h.length; omega))
      rw [Nat.factorial_succ, sq]
      exact Nat.mul_le_mul (Nat.le_succ K) (Nat.self_le_factorial K)
    exact_mod_cast hn
  have hcube : 8192 ≤ (K:ℝ)^3 :=
    (show (8192 : ℝ) ≤ 200^3 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hk 3)
  have hd : 8192 * B ≤ ((3*K).factorial : ℝ)^2 := by
    refine le_trans ?_ (pow_le_pow_left₀ (sq_nonneg _) hfac 2)
    linarith only [hB, mul_le_mul_of_nonneg_right hcube (Nat.cast_nonneg K : (0:ℝ) ≤ K)]
  have hx := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) ht) hprec 2
  rw [mul_pow] at hx
  linarith only [hx, mul_le_mul_of_nonneg_right hd (sq_nonneg t)]

end Costs

end Chowla.Combine
end
end

-- Chowla.Entropy.StageBins
/-! # Averaging over the bins in a set of slots

The two estimates apply to any number of slots. In particular they
hold for each of the initial segment, the suffix and one individual stage.
-/

noncomputable section
noncomputable section
open Finset
open scoped BigOperators
namespace Chowla.Entropy.StageBins
open Haar

variable {ι : Type*} [Fintype ι] (s : ι → Slot)

/-- One bin label for each slot. -/
abbrev Label := ∀ i, (s i).Label
def chosen (a : Label s) (i : ι) := (s i).bin (a i)
def prior (a : Label s) : ℝ := ∏ i, (s i).prior (a i)
def q : ℕ := ∏ i, (s i).q
def S : Finset ℕ := univ.biUnion (fun i => (s i).S)
def Separate : Prop := Pairwise (fun i j => Disjoint (s i).S (s j).S)
def budget : ℝ := ∑ i, 8 / (s i).V

theorem q_pos : 0 < q s := prod_pos fun i _ => (s i).q_pos

theorem prior_nonneg (a : Label s) : 0 ≤ prior s a :=
  prod_nonneg fun i _ => (s i).prior_nonneg _

theorem prior_sum [DecidableEq ι] : ∑ a, prior s a = 1 := by
  unfold prior
  rw [← Fintype.prod_sum]
  exact prod_eq_one fun i _ => (s i).prior_sum

theorem subset (a : Label s) : Fixed.S (chosen s a) ⊆ S s :=
  biUnion_mono fun i _ => (s i).bin_subset _

theorem chosen_q_dvd (a : Label s) : Fixed.q (chosen s a) ∣ q s :=
  prod_dvd_prod_of_dvd _ _ fun i _ => (s i).dvd_q _

theorem dvd_q (i : ι) : (s i).q ∣ q s :=
  dvd_prod_of_mem (fun j => (s j).q) (mem_univ i)

theorem prime {p : ℕ} (hp : p ∈ S s) : p.Prime := by
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp hp
  obtain ⟨a, _, ha⟩ := mem_biUnion.mp hi
  exact ((s i).bin a).hp p ha

theorem prime_dvd_q {p : ℕ} (hp : p ∈ S s) : p ∣ q s := by
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp hp
  obtain ⟨a, _, ha⟩ := mem_biUnion.mp hi
  exact ((Erase.dvd_modulus ha).trans ((s i).dvd_q a)).trans (dvd_q s i)

variable {s} (hs : Separate s)
include hs

omit [Fintype ι] in
theorem Separate.fixed (a : Label s) : Fixed.Separate (chosen s a) :=
  fun i j h => (hs h).mono ((s i).bin_subset (a i)) ((s j).bin_subset (a j))

omit [Fintype ι] in
theorem Separate.coprime : Pairwise (fun i j => (s i).q.Coprime (s j).q) :=
  fun _ _ h => Slot.coprime_of_disjoint (hs h)

theorem Separate.q_dvd {M : ℕ} (hd : ∀ p ∈ S s, p ∣ M) : q s ∣ M := by
  refine prod_dvd M hs.coprime (fun i => ?_) univ
  refine prod_dvd M (s i).coprime (fun j => ?_) univ
  rw [((s i).bin j).q_eq]
  exact prod_dvd M ((s i).bin j).coprime (fun t =>
    hd _ (mem_biUnion.mpr ⟨i, mem_univ i, (s i).bin_subset j t.property⟩)) univ

variable [DecidableEq ι]

omit hs in
theorem A_eq (s : ι → Slot) (n : ℕ) :
    (∑ a, prior s a * Fixed.A (chosen s a) n) = ∏ i, (s i).extraMean n := by
  simp only [Fixed.A_eq, prior, chosen, ← prod_mul_distrib, Slot.extraMean, mixture,
    Fintype.prod_sum]

theorem Separate.V_eq (n : ℕ) :
    (∑ a, prior s a * Fixed.V (chosen s a) n) = ∏ i, (s i).markMean n := by
  have he (a : Label s) := (hs.fixed a).V_eq n
  simp only [he, prior, chosen, ← prod_mul_distrib, Slot.markMean, mixture, Fintype.prod_sum]

variable {M : ℕ} [NeZero M] (hd : q s ∣ M)
include hd

theorem Separate.A_density :
    Density M (q s) (fun n => ∑ a, prior s a * Fixed.A (chosen s a) n) := by
  simp only [A_eq]
  exact density_prod hs.coprime (fun i => (s i).extraMean_density ((dvd_q s i).trans hd))

theorem Separate.V_density :
    Density M (q s) (fun n => ∑ a, prior s a * Fixed.V (chosen s a) n) := by
  simp only [hs.V_eq]
  exact density_prod hs.coprime (fun i => (s i).markMean_density ((dvd_q s i).trans hd))

/-- Squared L² bound for the mixture of extra marks. -/
theorem Separate.variance_A :
    Haar.mean M (fun n => ((∑ a, prior s a * Fixed.A (chosen s a) n) - 1)^2) ≤
      Real.exp (budget s) - 1 := by
  simp only [A_eq]
  exact variance_prod_le hs.coprime
    (fun i => (s i).extraMean_density ((dvd_q s i).trans hd))
    (fun i => (s i).second_extraMean ((dvd_q s i).trans hd))

/-- Squared L² bound for the mixture of divisibility marks. -/
theorem Separate.variance_V :
    Haar.mean M (fun n => ((∑ a, prior s a * Fixed.V (chosen s a) n) - 1)^2) ≤
      Real.exp (budget s) - 1 := by
  simp only [hs.V_eq]
  exact variance_prod_le hs.coprime
    (fun i => (s i).markMean_density ((dvd_q s i).trans hd))
    (fun i => (s i).second_markMean ((dvd_q s i).trans hd))

end Chowla.Entropy.StageBins
end
end

-- Chowla.Prefix.Scale
/-! # Bounding the number and period of the initial segment labels

Every label determines a nonempty set of possible prime products. Different
labels have disjoint sets of products. Their common length bound therefore
controls both the number of labels and every prime that can be chosen.
-/

noncomputable section
noncomputable section
open Finset Chowla.Law
open scoped BigOperators
namespace Chowla.Prefix

open Chowla.Entropy
open Chowla.Entropy.StageBins (Label chosen)

/-- The length comparisons needed before selecting the suffix prime.
They allow nonintegral bin endpoints and rounding in earlier stages. -/
structure Scale {ι : Type*} [Fintype ι] (s : ι → Slot) (Q P K : ℕ) where
  H : Label s → ℕ
  T : Label s → ℕ
  separate : StageBins.Separate s
  start : 2 ≤ Q
  lower : ∀ p ∈ StageBins.S s, 2*Q < p
  top : 3*K < P
  time_pos : ∀ a, 0 < T a
  time_le : ∀ a, T a ≤ H a
  length : ∀ a, H a ≤ K
  lo : ∀ a c, T a ≤ Q * Fixed.d (chosen s a) c
  hi : ∀ a c, 2*Q * Fixed.d (chosen s a) c ≤ 3*T a

namespace Scale

variable {ι : Type*} [Fintype ι] {s : ι → Slot} {Q P K : ℕ}
  (G : Scale s Q P K)

include G

theorem prod_le (a : Label s) (c : Fixed.Choice (chosen s a)) :
    Fixed.d (chosen s a) c ≤ K := by
  have hQ := G.start
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 3 by decide)
  exact (Nat.mul_le_mul_right _ (show 3 ≤ 2*Q by omega)).trans
    ((G.hi a c).trans (Nat.mul_le_mul_left _ ((G.time_le a).trans (G.length a))))

theorem start_le : 2*Q ≤ 3*K := by
  obtain ⟨a⟩ := (inferInstance : Nonempty (Label s))
  obtain ⟨c⟩ := (inferInstance : Nonempty (Fixed.Choice (chosen s a)))
  exact (Nat.le_mul_of_pos_right _ (Fixed.d_pos _ c)).trans
    ((G.hi a c).trans (Nat.mul_le_mul_left _ ((G.time_le a).trans (G.length a))))

theorem upper {p : ℕ} (hp : p ∈ StageBins.S s) : p ≤ K := by
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp hp
  obtain ⟨j, _, hj⟩ := mem_biUnion.mp hi
  have hx (k : ι) : ∃ (a : (s k).Label) (r : ((s k).bin a).Letter), k = i → r.val = p := by
    by_cases h : k = i
    · subst k
      exact ⟨j, ⟨p, hj⟩, fun _ => rfl⟩
    · obtain ⟨a⟩ := (inferInstance : Nonempty (s k).Label)
      obtain ⟨r⟩ := (inferInstance : Nonempty ((s k).bin a).Letter)
      exact ⟨a, r, fun h' => (h h').elim⟩
  choose a c hc using hx
  have hd : p ∣ Fixed.d (chosen s a) c := by
    rw [← hc i rfl]
    exact dvd_prod_of_mem (fun k => (c k).val) (mem_univ i)
  exact (Nat.le_of_dvd (Fixed.d_pos _ c) hd).trans (G.prod_le a c)

/-- Recovering the bin label from any prime product uses only disjointness. -/
theorem label_eq {a a' : Label s} (c : Fixed.Choice (chosen s a))
    (c' : Fixed.Choice (chosen s a'))
    (he : Fixed.d (chosen s a) c = Fixed.d (chosen s a') c') : a = a' := by
  funext i
  by_contra h
  have hp := (chosen s a i).prime (c i)
  have hd : (c i).val ∣ Fixed.d (chosen s a') c' :=
    he ▸ (show (c i).val ∣ Fixed.d (chosen s a) c from
      dvd_prod_of_mem (fun j => (c j).val) (mem_univ i))
  refine (hp.coprime_iff_not_dvd.mp ?_) hd
  refine Nat.Coprime.prod_right fun j _ =>
    (Nat.coprime_primes hp ((chosen s a' j).prime (c' j))).mpr ?_
  intro heq
  by_cases hij : i = j
  · subst j
    exact disjoint_left.mp ((s i).disj (a i) (a' i) h) (c i).property
      (heq.symm ▸ (c' i).property)
  exact disjoint_left.mp (G.separate hij) ((s i).bin_subset (a i) (c i).property)
    (heq.symm ▸ (s j).bin_subset (a' j) (c' j).property)

theorem card_labels [DecidableEq ι] : Fintype.card (Label s) ≤ K := by
  let c (a : Label s) := Classical.choice (inferInstance : Nonempty (Fixed.Choice (chosen s a)))
  let index (a : Label s) : Fin K := ⟨Fixed.d (chosen s a) (c a) - 1, by
    have := G.prod_le a (c a)
    have := Fixed.d_pos _ (c a)
    omega⟩
  have hinj : Function.Injective index := by
    intro a a' h
    have hv := congrArg Fin.val h
    dsimp only [index] at hv
    apply G.label_eq (c a) (c a')
    have := Fixed.d_pos _ (c a)
    have := Fixed.d_pos _ (c a')
    omega
  exact (Fintype.card_le_of_injective index hinj).trans_eq (Fintype.card_fin _)

theorem q_dvd : StageBins.q s ∣ (3*K).factorial :=
  G.separate.q_dvd <| fun p hp => Nat.dvd_factorial (StageBins.prime s hp).pos
    ((G.upper hp).trans (by omega))

theorem seed_dvd : (2*Q).factorial ∣ (3*K).factorial :=
  Nat.factorial_dvd_factorial G.start_le

theorem seed_coprime : (2*Q).factorial.Coprime (StageBins.q s) := by
  refine Nat.Coprime.prod_right fun i _ => Nat.Coprime.prod_right fun j _ =>
    Nat.Coprime.prod_right fun p hp => ?_
  have hs : p ∈ StageBins.S s :=
    mem_biUnion.mpr ⟨i, mem_univ i, (s i).bin_subset j hp⟩
  exact ((StageBins.prime s hs).coprime_factorial_of_lt (G.lower p hs)).symm

theorem top_coprime {p : ℕ} (hp : p ∈ primes P) (r : ℕ) (hr : r ∈ StageBins.S s) :
    r.Coprime p := by
  obtain ⟨⟨hp', _⟩, hprime⟩ := mem_primes.mp hp
  exact (Nat.coprime_primes (StageBins.prime s hr) hprime).mpr
    (show r < p from by have := G.top; have := G.upper hr; omega).ne

end Scale

end Chowla.Prefix
end
end

-- Chowla.Prefix.Bridge
/-! # Combining the initial divisor prior with the initial segment slots

The conditional labels are pairs of an initial divisor and a uniformly
sampled prime tuple. The product of the initial mark and the new prime
marks is the mark of their product. In the averaged extra weight the
initial divisor prior sums out completely.
-/

noncomputable section
noncomputable section
open Finset Chowla.Law
open scoped BigOperators
namespace Chowla.Prefix

open Chowla.Entropy
open Chowla.Entropy.StageBins (Label chosen)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ι → Slot} {Q P K : ℕ}

/-- The hidden initial divisor and one prime from each selected bin. -/
abbrev Hidden (Z : Seed Q) (s : ι → Slot) (a : Label s) :=
  Z.Letter × Fixed.Choice (chosen s a)

/-- The product of the initial prior and the conditional uniform law. -/
def joint (Z : Seed Q) (s : ι → Slot) (a : Label s) (z : Hidden Z s a) : ℝ :=
  Z.prior z.1 / (Fintype.card (Fixed.Choice (chosen s a)) : ℝ)

theorem joint_mul (Z : Seed Q) (s : ι → Slot) (a : Label s) (f : Z.Letter → ℝ)
    (g : Fixed.Choice (chosen s a) → ℝ) :
    ∑ z, joint Z s a z * (f z.1 * g z.2) =
      (∑ d, Z.prior d * f d) * (𝔼 c, g c) := by
  rw [Fintype.sum_prod_type, Fintype.expect_eq_sum_div_card, sum_mul]
  refine sum_congr rfl fun d _ => ?_
  rw [← mul_div_assoc, mul_sum, sum_div]
  refine sum_congr rfl fun c _ => ?_
  dsimp only [joint]
  ring

theorem joint_extra (Z : Seed Q) (s : ι → Slot) (a : Label s)
    (g : Fixed.Choice (chosen s a) → ℝ) :
    ∑ z, joint Z s a z * g z.2 = 𝔼 c, g c := by
  simpa only [one_mul, mul_one, Z.prior_sum] using joint_mul Z s a (fun _ => 1) g

theorem joint_sum (Z : Seed Q) (s : ι → Slot) (a : Label s) :
    ∑ z, joint Z s a z = 1 := by
  simpa only [mul_one, Fintype.expect_const] using joint_extra Z s a (fun _ => 1)

namespace Scale

variable (G : Scale s Q P K)
include G

omit [DecidableEq ι] in
theorem letter_coprime (Z : Seed Q) (d : Z.Letter) {r : ℕ} (hr : r ∈ StageBins.S s) :
    r.Coprime d.val :=
  ((G.seed_coprime.of_dvd_left (Z.d_dvd d)).of_dvd_right
    (StageBins.prime_dvd_q s hr)).symm

omit [DecidableEq ι] in
theorem product_coprime (Z : Seed Q) (a : Label s) (z : Hidden Z s a) :
    z.1.val.Coprime (Fixed.d (chosen s a) z.2) :=
  Nat.Coprime.prod_right fun i _ =>
    (G.letter_coprime Z z.1 (StageBins.subset s a
      (mem_biUnion.mpr ⟨i, mem_univ _, (z.2 i).property⟩))).symm

theorem full_eq (Z : Seed Q) (a : Label s) (n : ℕ) :
    (∑ z, joint Z s a z *
      (Erase.mark (z.1.val * Fixed.d (chosen s a) z.2) n * Fixed.U (chosen s a) z.2 n)) =
      Z.uncut n * Fixed.L (chosen s a) n := by
  rw [Z.uncut_eq, (G.separate.fixed a).L_eq, ← joint_mul Z s a
    (fun d => Erase.mark d.val n)
    (fun c => Erase.mark (Fixed.d (chosen s a) c) n * Fixed.U (chosen s a) c n)]
  exact sum_congr rfl fun z _ => by rw [mark_mul_of_coprime (G.product_coprime Z a z), mul_assoc]

omit [DecidableEq ι] in
theorem chosen_dvd (a : Label s) : Fixed.q (chosen s a) ∣ (3*K).factorial :=
  (StageBins.chosen_q_dvd s a).trans G.q_dvd

omit [DecidableEq ι] in
theorem extra_mul (Z : Seed Q) (a : Label s) (z : Hidden Z s a) (n : ℕ) :
    Fixed.U (chosen s a) z.2 (z.1.val * Fixed.d (chosen s a) z.2 * n) =
      Fixed.U (chosen s a) z.2 n := by
  have h (r : ℕ) (hr : r ∈ Fixed.off (chosen s a) z.2) : r.Coprime z.1.val :=
    G.letter_coprime Z z.1 (StageBins.subset s a (Fixed.off_subset _ _ hr))
  rw [Nat.mul_assoc, (Fixed.U_flags _ _).mul h, (G.separate.fixed a).U_mul]

omit [DecidableEq ι] in
theorem extra_prime {p : ℕ} (hp : p ∈ primes P) (a : Label s)
    (c : Fixed.Choice (chosen s a)) (n : ℕ) :
    Fixed.U (chosen s a) c (p*n) = Fixed.U (chosen s a) c n :=
  (Fixed.U_flags _ _).mul
    (fun r hr => G.top_coprime hp r (StageBins.subset s a (Fixed.off_subset _ _ hr))) n

/-- Concrete initial segment data formed from the output of the initial construction
and the slots through the end of the initial segment. -/
def family (Z : Seed Q) : Family (Label s) (Hidden Z s) P where
  q := StageBins.prior s
  w := joint Z s
  H := G.H
  T := G.T
  d a z := z.1.val * Fixed.d (chosen s a) z.2
  U a z := Fixed.U (chosen s a) z.2
  W a n := Z.weight n * Fixed.L (chosen s a) n
  M := (3*K).factorial
  hM := Nat.factorial_pos _
  q_nonneg := StageBins.prior_nonneg s
  w_nonneg _ _ := div_nonneg (Z.prior_nonneg _) (Nat.cast_nonneg _)
  q_sum := StageBins.prior_sum s
  w_sum := joint_sum Z s
  T_pos := G.time_pos
  T_le := G.time_le
  d_lo a z := (G.lo a z.2).trans
    (Nat.mul_le_mul_right _ (Z.window z.1.val z.1.property).1)
  d_hi a z := (Nat.mul_le_mul_right _ (Z.window z.1.val z.1.property).2.le).trans (G.hi a z.2)
  U_nonneg _ _ _ := Fixed.U_nonneg _ _ _
  U_mod a z := (Fixed.U_dep _ z.2).of_dvd (G.chosen_dvd a)
  U_d := G.extra_mul Z
  U_p _ hp a z := G.extra_prime hp a z.2
  W_nonneg _ _ := mul_nonneg (Z.weight_nonneg _) (Fixed.L_nonneg _ _)
  W_le a n := (mul_le_mul_of_nonneg_right (Z.weight_le n) (Fixed.L_nonneg _ _)).trans_eq
    (G.full_eq Z a n).symm

theorem W_prime (Z : Seed Q) {p : ℕ} (hp : p ∈ primes P) (a : Label s) (n : ℕ) :
    (G.family Z).W a (p*n) = (G.family Z).W a n := by
  have h := (mem_primes.mp hp).2.coprime_factorial_of_lt
    ((G.start_le.trans_lt G.top).trans_le (mem_primes.mp hp).1.1)
  exact congrArg₂ (· * ·) (Z.weight_mul h n)
    ((Fixed.L_flags (chosen s a)).mul
      (fun r hr => G.top_coprime hp r (StageBins.subset s a hr)) n)

theorem R_eq (Z : Seed Q) (n : ℕ) :
    (G.family Z).R n = ∑ a, StageBins.prior s a * Fixed.A (chosen s a) n := by
  unfold Family.R
  refine sum_congr rfl fun a _ => congrArg (StageBins.prior s a * ·) ?_
  exact joint_extra Z s a (fun c => Fixed.U (chosen s a) c n)

/-- All mass hypotheses are consequences of the seed loss and the
reciprocal prime budget of the initial segment slots. -/
theorem mass (Z : Seed Q) {u : Cut} {ε : ℝ}
    (hloss : I u 1 (fun _ n => Z.uncut n - Z.weight n) ≤ ε)
    (hbudget : Real.exp (StageBins.budget s) - 1 ≤ ε^2) : (G.family Z).Mass ε := by
  let : NeZero (3*K).factorial := ⟨(Nat.factorial_pos _).ne'⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a z
    exact ((G.separate.fixed a).U_density (G.chosen_dvd a) z.2).integral
  · intro a
    exact (Z.weight_period.of_dvd G.seed_dvd).mul
      ((Fixed.L_dep (chosen s a)).of_dvd (G.chosen_dvd a))
  · intro a
    have h := Haar.mean_mul (3*K).factorial G.seed_dvd (G.chosen_dvd a)
      (G.seed_coprime.of_dvd_right (StageBins.chosen_q_dvd s a)) Z.weight_period
      (Fixed.L_dep (chosen s a))
    rw [((G.separate.fixed a).L_density (G.chosen_dvd a)).integral, mul_one] at h
    exact (Z.weight_mass G.seed_dvd hloss).trans_eq h.symm
  · simp only [G.R_eq Z]
    exact (G.separate.variance_A G.q_dvd).trans hbudget

end Scale

end Chowla.Prefix
end
end

-- Chowla.Prefix.Block
/-! # Multiplying the rounded stage lengths

The time parameter is built out of the integer parts of the individual
stages. Rounding is taken before multiplying across stages. The same
calculation applies to an initial segment or a suffix of any number of stages.
-/

noncomputable section
noncomputable section
open Finset Chowla.Law
open scoped BigOperators
namespace Chowla.Prefix

open Chowla.Entropy
open Chowla.Entropy.StageBins (Label chosen)

namespace Block

variable {r k Q P K : ℕ}

/-- The product of the rounded stage multipliers. -/
def step (b : Fin r × Fin k → Bin) : ℕ :=
  ∏ j : Fin r, ⌊Fixed.X (fun i => b (j,i))⌋₊

theorem step_pos (b : Fin r × Fin k → Bin) : 0 < step b := by
  refine prod_pos fun j _ => Nat.floor_pos.mpr ?_
  exact one_le_prod₀ fun i _ => (b (j,i)).hx

theorem step_le_X (b : Fin r × Fin k → Bin) : (step b : ℝ) ≤ Fixed.X b := by
  rw [step, Nat.cast_prod, Fixed.X, Fintype.prod_prod_type]
  exact prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun j _ =>
    Nat.floor_le (Fixed.X_pos (fun i => b (j,i))).le

theorem d_eq (b : Fin r × Fin k → Bin) (c : Fixed.Choice b) :
    Fixed.d b c = ∏ j, Fixed.d (fun i => b (j,i)) (fun i => c (j,i)) :=
  Fintype.prod_prod_type (fun a => (c a).val)

theorem step_le_d (b : Fin r × Fin k → Bin) (c : Fixed.Choice b) : step b ≤ Fixed.d b c :=
  Nat.cast_le (α := ℝ) |>.mp ((step_le_X b).trans (Fixed.X_le b c))

theorem d_le_step {L : ℝ} (b : Fin r × Fin k → Bin) (c : Fixed.Choice b)
    (h : ∀ j : Fin r, (Fixed.d (fun i => b (j,i)) (fun i => c (j,i)) : ℝ) ≤
      L * ⌊Fixed.X (fun i => b (j,i))⌋₊) :
    (Fixed.d b c : ℝ) ≤ L^r * (step b : ℝ) := by
  rw [d_eq, Nat.cast_prod]
  refine (prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun j _ => h j)).trans_eq ?_
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, step, Nat.cast_prod]

theorem budget_le {v : ℝ} (s : Fin r × Fin k → Slot)
    (hv : 0 < v) (h : ∀ i, v ≤ (s i).V) :
    StageBins.budget s ≤ 8 * r * k / v := by
  refine (sum_le_sum (s := univ) (fun i _ =>
    div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 8) hv (h i))).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_mul]
  ring

theorem step_upper {L : ℝ} (hL : L^r ≤ 3/2) (Q : ℕ)
    (b : Fin r × Fin k → Bin) (c : Fixed.Choice b)
    (h : ∀ j : Fin r, (Fixed.d (fun i => b (j,i)) (fun i => c (j,i)) : ℝ) ≤
      L * ⌊Fixed.X (fun i => b (j,i))⌋₊) :
    2*Q * Fixed.d b c ≤ 3 * (Q * step b) := by
  have hd := (d_le_step b c h).trans
    (mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg (step b)))
  have he : 2*(Q : ℝ) * Fixed.d b c ≤ 3 * (Q * (step b : ℝ)) := by
    linarith only [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg Q : (0:ℝ) ≤ Q)]
  exact_mod_cast he

theorem length_le {y z : ℝ} (b : Fin r × Fin k → Bin)
    (hQ : (Q:ℝ)^2 ≤ y) (hX : y * Fixed.X b ≤ z) :
    Q^2 * step b ≤ ⌊z⌋₊ := by
  apply Nat.le_floor
  rw [Nat.cast_mul, Nat.cast_pow]
  exact (mul_le_mul hQ (step_le_X b) (Nat.cast_nonneg _) ((sq_nonneg _).trans hQ)).trans hX

/-- The initial segment scale with sharp integer stage lengths. -/
def scale (s : Fin r × Fin k → Slot) {L : ℝ} (hL : L^r ≤ 3/2)
    (hs : StageBins.Separate s) (hQ : 2 ≤ Q)
    (hl : ∀ p ∈ StageBins.S s, 2*Q < p) (ht : 3*K < P)
    (hH : ∀ a, Q^2 * step (chosen s a) ≤ K)
    (h : ∀ (a : Label s) (c : Fixed.Choice (chosen s a)) (j : Fin r),
      (Fixed.d (fun i => chosen s a (j,i)) (fun i => c (j,i)) : ℝ) ≤
      L * ⌊Fixed.X (fun i => chosen s a (j,i))⌋₊) : Scale s Q P K where
  H a := Q^2 * step (chosen s a)
  T a := Q * step (chosen s a)
  separate := hs
  start := hQ
  lower := hl
  top := ht
  time_pos a := Nat.mul_pos (by omega) (step_pos _)
  time_le a := Nat.mul_le_mul_right _ (by rw [sq]; exact Nat.le_mul_self _)
  length := hH
  lo a c := Nat.mul_le_mul_left Q (step_le_d _ c)
  hi a c := step_upper hL Q _ c (h a c)

end Block

end Chowla.Prefix
end
end
