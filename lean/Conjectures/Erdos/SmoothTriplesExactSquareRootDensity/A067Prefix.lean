import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A040LocalSieve
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A042Entropy
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A047Swap
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A048Combine
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A054Gram

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- Chowla.Prefix.Weights
/-! # Mass of the initial segment weights

Multiplication invariance of the extra factor suffices for the marked mass
calculation. This avoids an additional coprimality requirement when using a
common period containing the initial divisor data.
-/

noncomputable section
noncomputable section
open Finset ArrayChowla.Law
open scoped BigOperators
namespace ArrayChowla.Prefix

open ArrayChowla.Entropy ArrayChowla.Entropy.Haar

variable {α : Type*} [Fintype α]

theorem bdd_weighted (w : α → ℝ) (G : α → Obs) (hG : ∀ i, Bdd (G i)) :
    Bdd (fun X n => ∑ i, w i * G i X n) :=
  bdd_sum univ (fun i X n => w i * G i X n) (fun i _ => (bdd_const _).mul (hG i))

theorem I_weighted (u : Cut) (k : ℕ) (w : α → ℝ) (G : α → Obs) (hG : ∀ i, Bdd (G i)) :
    I u k (fun X n => ∑ i, w i * G i X n) = ∑ i, w i * I u k (G i) := by
  rw [I_sum u k univ (fun i X n => w i * G i X n) (fun i _ => (bdd_const _).mul (hG i))]
  exact sum_congr rfl fun i _ => I_const_mul u k (w i) (hG i)

/-- The mark and the extra factor have the same total mass as the extra
factor alone, even when the modulus of that factor is not minimal. -/
theorem I_mark_inv (u : Cut) (k : ℕ) {d M : ℕ} [NeZero M] {U : ℕ → ℝ}
    (hd : 0 < d) (hU : Depends M U) (h : ∀ n, U (d*n) = U n) :
    I u k (fun _ n => Erase.mark d n * U n) = k * Haar.mean M U := by
  let : NeZero d := ⟨hd.ne'⟩
  have hmod : Depends (d*M) (fun n => Erase.mark d n * U n) :=
    ((Depends.mark d).of_dvd (dvd_mul_right d M)).mul (hU.of_dvd (dvd_mul_left M d))
  rw [I_eq_mean u k (d*M) hmod]
  have hs := I_eq_mean u (d*1) (d*M) hmod
  have he :
      I u (d*1) (fun _ n => Erase.mark d n * U n) = (d:ℝ) * Haar.mean M U := by
    simp only [Erase.mark, ite_mul, zero_mul]
    rw [I_dilate u 1 (fun _ n => (d:ℝ) * U n) hd]
    simp only [h, I_const_mul u 1 _ hU.bdd, I_eq_mean u 1 M hU, Nat.cast_one, one_mul]
  rw [he, mul_one] at hs
  exact congrArg ((k:ℝ) * ·) (mul_left_cancel₀ (Nat.cast_ne_zero.mpr hd.ne') hs.symm)

namespace Family

variable {B : Type*} {ι : B → Type*} [Fintype B] [∀ b, Fintype (ι b)]
  {P : ℕ} (A : Family B ι P)

instance : NeZero A.M := ⟨A.hM.ne'⟩

theorem R_mod : Depends A.M A.R := by
  intro x y hxy
  unfold R
  simp only [fun b i => A.U_mod b i x y hxy]

theorem full_mass (u : Cut) (k : ℕ) (b : B)
    (hU : ∀ b i, Haar.mean A.M (A.U b i) = 1) : I u k (fun _ n => A.full b n) = k := by
  have hb (i : ι b) : Bdd (fun _ n => Erase.mark (A.d b i) n * A.U b i n) :=
    (bdd_mark _ 0).mul (A.U_bdd b i)
  unfold full
  rw [I_weighted u k (A.w b) _ hb]
  have hm (i : ι b) := I_mark_inv u k (A.d_pos b i) (U := A.U b i) (M := A.M)
    (A.U_mod b i) (A.U_d b i)
  simp only [hm, hU, mul_one, ← sum_mul, A.w_sum b, one_mul]

/-- A coarse uniform bound depending only on the period suffices because
the fitting tolerance can be chosen after the period. -/
theorem U_cap (hU : ∀ b i, Haar.mean A.M (A.U b i) = 1) (b : B) (i : ι b) (n : ℕ) :
    A.U b i n ≤ (A.M : ℝ) := by
  have he := hU b i
  rw [Haar.mean, Fintype.expect_eq_sum_div_card, ZMod.card,
    div_eq_iff (Nat.cast_ne_zero.mpr A.hM.ne'), one_mul] at he
  have hn : A.U b i n = A.U b i (n : ZMod A.M).val :=
    A.U_mod b i _ _ (by simp [Nat.ModEq, ZMod.val_natCast])
  rw [hn]
  exact (single_le_sum (f := fun z : ZMod A.M => A.U b i z.val)
    (fun _ _ => A.U_nonneg b i _) (mem_univ (n : ZMod A.M))).trans_eq he

theorem R_distance (u : Cut) {ε : ℝ} (hε : 0 ≤ ε)
    (hm : Haar.mean A.M (fun n => (A.R n - 1)^2) ≤ ε^2) :
    I u 2 (fun _ n => |A.R n - 1|) ≤ 2*ε := by
  have h := I_dist_sq_le u 2 A.R_bdd (bdd_const 1)
  unfold sqerr at h
  rw [I_eq_mean u 2 A.M (A.R_mod.map fun x => (x-1)^2), Nat.cast_ofNat] at h
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [h, hm]

/-- The total cost of restoring the truncated weight is controlled by its
mass deficit. This statement allows every bounded error, including errors
depending on the entire initial segment observation. -/
theorem restore (u : Cut) (b : B) {ε : ℝ}
    (hU : ∀ b i, Haar.mean A.M (A.U b i) = 1)
    (hmod : Depends A.M (A.W b)) (hW : 1 - ε ≤ Haar.mean A.M (A.W b))
    {e : Obs} (he : Bdd e) (he' : ∀ X n, e X n ≤ 2) :
    I u (16*A.T b) (fun X n => A.full b n * e X n) / (A.T b : ℝ) ≤
      I u (16*A.T b) (fun X n => A.W b n * e X n) / (A.T b : ℝ) + 32*ε := by
  have hT : (0:ℝ) < A.T b := Nat.cast_pos.mpr (A.T_pos b)
  rw [add_comm, ← sub_le_iff_le_add, ← sub_div, div_le_iff₀ hT,
    ← I_sub u _ ((A.full_bdd b).mul he) ((A.W_bdd b).mul he)]
  have hg := (A.full_bdd b).sub (A.W_bdd b)
  refine (I_mono u _ (((A.full_bdd b).mul he).sub ((A.W_bdd b).mul he))
    (hg.mul (bdd_const 2)) ?_).trans ?_
  · intro X n
    rw [← sub_mul]
    exact mul_le_mul_of_nonneg_left (he' X n) (sub_nonneg.mpr (A.W_le b n))
  · rw [I_mul_const u _ hg, I_sub u _ (A.full_bdd b) (A.W_bdd b), A.full_mass u _ b hU,
      I_eq_mean u _ A.M hmod]
    push_cast
    linarith only [mul_le_mul_of_nonneg_left hW hT.le]

end Family

end ArrayChowla.Prefix
end
end

-- Chowla.Prefix.Average
/-! # Averaging the signed initial segment predictions

The common output is chosen independently of the final prime. At a multiple
of a top prime all the extra factors agree with their values on the low
grid, so a single signed average controls every prime in the band.
-/

noncomputable section
noncomputable section
open Finset ArrayChowla.Law
open scoped BigOperators
namespace ArrayChowla.Prefix

open ArrayChowla.Entropy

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

end ArrayChowla.Prefix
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
open Finset ArrayChowla.Law
open scoped BigOperators
namespace ArrayChowla.Prefix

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

end ArrayChowla.Prefix
end
end

-- Chowla.Prefix.Records
/-! # From the record alphabet to an initial segment budget -/

noncomputable section
noncomputable section
open Finset ArrayChowla.Law
open scoped BigOperators
namespace ArrayChowla.Prefix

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

end ArrayChowla.Prefix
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
namespace ArrayChowla.Combine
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

end ArrayChowla.Combine
end
end

-- Chowla.Witness.Period
/-! # Choosing the period to absorb the boundary error -/

noncomputable section

noncomputable section

open scoped BigOperators Classical
open OAI.Erdos3 ArrayChowla.Extract ArrayChowla.Reverse

namespace ArrayChowla.Witness

variable {N s : ℕ} {f : ℤ → ℂ} {S : Finset ℕ} {m : ℕ → ℕ → ℕ}

def padding (s : ℕ) : ℝ := 10 + 2 * cubeLoss s * leakage s

def transferLoss (s : ℕ) : ℝ := 2 * cubeLoss s * (padding s + 1) ^ (s + 1)

theorem padding_ge (s : ℕ) : 10 ≤ padding s := by
  have hc := cubeLoss_pos s
  have he := leakage_nonneg s
  unfold padding
  exact le_add_of_nonneg_right (by positivity)

theorem transferLoss_pos (s : ℕ) : 0 < transferLoss s := by
  have hc := cubeLoss_pos s
  have ha := padding_ge s
  unfold transferLoss
  positivity

/-- Choose the period at a fixed multiple of the word length divided by
    the observed row energy. -/
theorem choose_period (s : ℕ) (hN : 0 < N) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ L : ℕ, 10 * N ≤ L ∧
      2 * cubeLoss s * leakage s * ((N : ℝ) / L) ≤ δ ∧
      δ ≤ (padding s + 1) * ((N : ℝ) / L) := by
  let L := ⌈padding s * N / δ⌉₊
  have ha := padding_ge s
  have h₀ : padding s * N ≤ (L : ℝ) * δ := (div_le_iff₀ hδ).mp (Nat.le_ceil _)
  have hl : 10 * N ≤ L := by
    have hh : 10 * (N : ℝ) ≤ L := calc
      _ ≤ padding s * N := mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _)
      _ ≤ (L : ℝ) * δ := h₀
      _ ≤ L := mul_le_of_le_one_right (Nat.cast_nonneg _) hδ'
    exact_mod_cast hh
  have hL : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  refine ⟨L, hl, ?_, ?_⟩
  · rw [← mul_div_assoc, div_le_iff₀ hL, mul_comm δ]
    exact le_trans (mul_le_mul_of_nonneg_right (by unfold padding; linarith) (Nat.cast_nonneg _)) h₀
  · rw [← mul_div_assoc, le_div_iff₀ hL, mul_comm δ]
    have h₁ : (L : ℝ) < padding s * N / δ + 1 := Nat.ceil_lt_add_one (by positivity)
    have h₂ : ((L : ℝ) - 1) * δ ≤ padding s * N :=
      (le_div_iff₀ hδ).mp (sub_le_iff_le_add.mpr h₁.le)
    have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith

theorem absorb (s : ℕ) {δ u g : ℝ} (hδ : 0 ≤ δ) (hu : 0 ≤ u)
    (hb : 2 * cubeLoss s * leakage s * u ≤ δ) (hc : δ ≤ (padding s + 1) * u)
    (hm : u ^ (s + 1) * δ ≤ cubeLoss s * (g + leakage s * u ^ (s + 2))) :
    δ ^ (s + 2) ≤ transferLoss s * g := by
  have hb' := mul_le_mul_of_nonneg_right hb (pow_nonneg hu (s+1))
  have hm' : u ^ (s + 1) * δ ≤ 2 * cubeLoss s * g := by
    rw [pow_succ _ (s+1)] at hm
    linarith
  have ha := padding_ge s
  calc
    _ = δ ^ (s + 1) * δ := pow_succ _ _
    _ ≤ ((padding s + 1) * u) ^ (s + 1) * δ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδ hc _) hδ
    _ = (padding s + 1) ^ (s + 1) * (u ^ (s + 1) * δ) := by rw [mul_pow, mul_assoc]
    _ ≤ (padding s + 1) ^ (s + 1) * (2 * cubeLoss s * g) :=
      mul_le_mul_of_nonneg_left hm' (by positivity)
    _ = _ := by unfold transferLoss; ring

end ArrayChowla.Witness
end
end

-- Chowla.Witness.Join
/-! # Concatenating coprime arithmetic progressions

A quantitative bound valid with exact individual progression lengths
and also when the rows have been padded by zeros to a common length.
The constants and exponents are independent of all scale parameters.
-/

noncomputable section

noncomputable section

open scoped BigOperators Classical
open OAI.Erdos3 ArrayChowla.Extract ArrayChowla.Reverse

namespace ArrayChowla.Witness

variable {N P s : ℕ} {f : ℤ → ℂ} {S : Finset ℕ} {m : ℕ → ℕ → ℕ}

/-- Gowers order after concatenating one repeated block of order s. -/
def joinOrder (s : ℕ) : ℕ := 2 ^ s - 1

def joinPower (s : ℕ) : ℕ := (s + 2) * 2 ^ depth s

def joinLoss (s : ℕ) : ℝ := transferLoss s ^ (2 ^ depth s)

theorem joinOrder_pos (hs : 0 < s) : 0 < joinOrder s :=
  Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) hs.ne')

theorem joinPower_pos (s : ℕ) : 0 < joinPower s := by unfold joinPower; positivity

theorem joinLoss_pos (s : ℕ) : 0 < joinLoss s := pow_pos (transferLoss_pos s) _

/-- The cyclic box bound after transport back to the integer word. -/
theorem global_upper {L : ℕ} [NeZero L] (hs : 0 < s)
    (hP : 0 < P) (hN : 4 * P ≤ N) (hl : 10 * N ≤ L)
    (hS : S.Nonempty) (hband : ∀ p ∈ S, P ≤ p ∧ p < 2 * P)
    (hc : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → p.Coprime q)
    (hf : Supported N f) (hu : ∀ x, ‖f x‖ ≤ 1) :
    (𝔼 p ∈ S, gridPower s L p f) ^ (2 ^ depth s) ≤
      finiteSupportGowersNorm (joinOrder s) (window N) f ^ (2 ^ joinOrder s) +
        cost s * (32 * (P : ℝ)^2 / N + 1 / S.card) := by
  have hL : 4 * P ≤ L := by omega
  have hplaced : ∀ x, ‖placed L f x‖ ≤ 1 := fun _ => hu _
  refine (cyclic_join hP hL hS hband hc hs hplaced).trans (add_le_add ?_ ?_)
  · rw [placed_eq hf hl]
    refine pow_le_pow_left₀ ?_ ((window_fits hl).gowersNorm_le (joinOrder_pos hs) f) _
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (joinOrder_pos hs).ne'
    rw [hj]
    exact gowersNorm_nonneg _ _
  · apply mul_le_mul_of_nonneg_left _ (cost_nonneg _)
    refine add_le_add ?_ le_rfl
    exact div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast (by omega : 0 < N))
      (by exact_mod_cast (by omega : N ≤ L))

/-- Quantitative concatenation, allowing an independent amount of zero
    padding for each progression. -/
theorem join (hs : 0 < s) (hP : 0 < P) (hN : 4 * P ≤ N)
    (hS : S.Nonempty) (hband : ∀ p ∈ S, P ≤ p ∧ p < 2 * P)
    (hc : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → p.Coprime q)
    (hf : Supported N f) (hu : ∀ x, ‖f x‖ ≤ 1)
    (hm : ∀ p ∈ S, ∀ a < p, 0 < m p a ∧ m p a ≤ N ∧ N ≤ a + p * m p a) :
    rowEnergy s m S f ^ joinPower s ≤ joinLoss s *
      (finiteSupportGowersNorm (joinOrder s) (window N) f ^ (2 ^ joinOrder s) +
        cost s * (32 * (P : ℝ)^2 / N + 1 / S.card)) := by
  have hδ := rowEnergy_nonneg hs m S f
  have hps (p : ℕ) (hp : p ∈ S) : 0 < p ∧ p ≤ N := by
    obtain ⟨h, h'⟩ := hband p hp
    omega
  rcases hδ.eq_or_lt with he | hpos
  · rw [← he, zero_pow (joinPower_pos s).ne']
    have h₀ := joinLoss_pos s
    have h₁ := window_gowers_nonneg (joinOrder_pos hs) N f
    have h₂ := cost_nonneg s
    positivity
  obtain ⟨L, hl, hb, hd⟩ := choose_period s (by omega : 0 < N) hpos
    (rowEnergy_le_one hs m hS (fun p hp => (hps p hp).1) hu)
  let : NeZero L := ⟨by omega⟩
  have hh := mean_lower hs hl hf hu hS hps hm
  have ha := absorb s hδ (by positivity) hb hd hh
  rw [joinPower, pow_mul, joinLoss]
  refine (pow_le_pow_left₀ (pow_nonneg hδ _) ha (2 ^ depth s)).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (global_upper hs hP hN hl hS hband hc hf hu)
    (pow_nonneg (transferLoss_pos s).le _)

/-- Equal-length zero-padded progressions as used in both extraction cases. -/
theorem join_rows {M : ℕ} (hs : 0 < s) (hP : 0 < P) (hN : 4 * P ≤ N)
    (hS : S.Nonempty) (hband : ∀ p ∈ S, P ≤ p ∧ p < 2 * P)
    (hc : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → p.Coprime q)
    (hf : Supported N f) (hu : ∀ x, ‖f x‖ ≤ 1)
    (hM : 0 < M) (hMN : M ≤ N) (hcover : N ≤ P * M) :
    rows s M S f ^ joinPower s ≤ joinLoss s *
      (finiteSupportGowersNorm (joinOrder s) (window N) f ^ (2 ^ joinOrder s) +
        cost s * (32 * (P : ℝ)^2 / N + 1 / S.card)) := by
  refine join (m := fun _ _ => M) hs hP hN hS hband hc hf hu ?_
  intro p hp a _
  exact ⟨hM, hMN, (hcover.trans (Nat.mul_le_mul_right _ (hband p hp).1)).trans
    (Nat.le_add_left _ _)⟩

end ArrayChowla.Witness
end
end

-- Chowla.Witness.Exact
/-! # Concatenation on the exact progression intervals -/

noncomputable section

noncomputable section

open scoped BigOperators Classical
open OAI.Erdos3 ArrayChowla.Extract ArrayChowla.Reverse

namespace ArrayChowla.Witness

variable {N P s p a i : ℕ} {f : ℤ → ℂ} {S : Finset ℕ} {m : ℕ → ℕ → ℕ}

/-- Exact number of terms in the progression a + p i < N. -/
def rowLength (N p a : ℕ) : ℕ := (N - a + p - 1) / p

theorem lt_rowLength (hp : 0 < p) : i < rowLength N p a ↔ a + p * i < N := by
  rw [rowLength, Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hp, Nat.succ_mul,
    Nat.mul_comm i p]
  omega

theorem rowLength_eq_card (hp : 0 < p) (N a : ℕ) :
    rowLength N p a = ((Finset.range N).filter fun i => a + p * i < N).card := by
  have he : (Finset.range N).filter (fun i => a + p * i < N) =
      Finset.range (rowLength N p a) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, lt_rowLength hp]
    have h := Nat.le_mul_of_pos_left i hp
    omega
  rw [he, Finset.card_range]

theorem rowLength_spec (hp : 0 < p) (hpn : p ≤ N) (ha : a < p) :
    0 < rowLength N p a ∧ rowLength N p a ≤ N ∧ N ≤ a + p * rowLength N p a := by
  constructor
  · exact (lt_rowLength hp).mpr (by simp; omega)
  constructor
  · exact le_of_not_gt fun h => by
      have := (lt_rowLength hp).mp h
      have := Nat.le_mul_of_pos_left N hp
      omega
  · exact le_of_not_gt fun h => (lt_irrefl _) ((lt_rowLength hp).mpr h)

theorem strand_mem (hp : 0 < p) {x : ℤ} (hx : x ∈ window (rowLength N p a)) :
    (a : ℤ) + p * x ∈ window N := by
  obtain ⟨h₀,h₁⟩ := Finset.mem_Ico.mp hx
  have h : x.toNat < rowLength N p a := by omega
  have h' : (a : ℤ) + p * (x.toNat : ℤ) < N := by exact_mod_cast (lt_rowLength hp).mp h
  rw [Int.toNat_of_nonneg h₀] at h'
  exact Finset.mem_Ico.mpr ⟨by positivity, h'⟩

/-- The exact-length progression inequality. Only the values on the
    integer interval are constrained. -/
theorem join_exact (hs : 0 < s) (hP : 0 < P) (hN : 4 * P ≤ N)
    (hS : S.Nonempty) (hband : ∀ p ∈ S, P ≤ p ∧ p < 2 * P)
    (hc : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → p.Coprime q)
    (hu : ∀ x ∈ window N, ‖f x‖ ≤ 1) :
    rowEnergy s (rowLength N) S f ^ joinPower s ≤ joinLoss s *
      (finiteSupportGowersNorm (joinOrder s) (window N) f ^ (2 ^ joinOrder s) +
        cost s * (32 * (P : ℝ)^2 / N + 1 / S.card)) := by
  let g : ℤ → ℂ := fun x => if x ∈ window N then f x else 0
  have hg : ∀ x ∈ window N, f x = g x := fun x hx => (ite_eq_left hx).symm
  have hgu : ∀ x, ‖g x‖ ≤ 1 := by
    intro x
    by_cases hx : x ∈ window N
    · rw [← hg x hx]
      exact hu x hx
    · simp only [g, ite_eq_right hx, norm_zero, zero_le_one]
  have hgs : Supported N g := fun _ hx => ite_eq_right hx
  have hr : rowEnergy s (rowLength N) S f = rowEnergy s (rowLength N) S g := by
    apply Finset.expect_congr rfl
    intro p hp
    apply Finset.expect_congr rfl
    intro a _
    have he : rowNorm s (rowLength N p a) f p a = rowNorm s (rowLength N p a) g p a := by
      apply finiteSupportGowersNorm_congr_on
      intro x hx
      exact hg _ (strand_mem (hP.trans_le (hband p hp).1) hx)
    rw [he]
  rw [hr, finiteSupportGowersNorm_congr_on _ _ _ _ hg]
  refine join hs hP hN hS hband hc hgs hgu ?_
  intro p hp a ha
  obtain ⟨h₀,h₁⟩ := hband p hp
  exact rowLength_spec (hP.trans_le h₀) (by omega) ha

end ArrayChowla.Witness
end
end

-- Chowla.Law.Criterion
/-! # The ordinary correlation estimate at a prime scale -/

noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
namespace ArrayChowla.Law

variable {u : Cut} {s : Finset ℕ} {P : ℕ} {f g C : Obs}
  {t η r ε K : ℝ} {D : Finset (Fin P → ℝ)}

def correlation (u : Cut) (s : Finset ℕ) : ℝ :=
  I u 1 (fun X n => ∏ h ∈ s, u.y X (n+h))

theorem unmarked_small {J : Type*} [Fintype J] [Nonempty J]
    (hP : 0 < P) (hne : (primes P).Nonempty)
    (hC : UnitBound C) (hD : Slides P C D)
    (W : J → Fin P → ℂ) (hW : ∀ i j, ‖W i j‖ ≤ 1)
    (hw : I u (2*P) (waveMax W (markMean P) C) ≤ 16*η*P^2)
    (hr : 0 < r) (hr' : r ≤ 1 / 3)
    (hp : Erase.price (primes P).card D.card r ≤ η)
    (hK : 0 < K) (h : ∀ X n, |unmarked P s C X n| ≤
       ε + K/P * waveMax W (fun _ _ => 1) C X n) :
    |I u (2*P) (unmarked P s C)| ≤ (2*ε + 18*K*η)*P := by
  have hdiff := I_waveMax_sub_markMean u (2*P) hP hne hC hD W hW hr hr'
  push_cast at hdiff
  have h₁ : I u (2*P) (waveMax W (fun _ _ => 1) C) ≤ 18*η*P^2 := by
    have hp' := mul_le_mul_of_nonneg_left hp (sq_nonneg (P:ℝ))
    linarith only [hdiff, hw, hp']
  have hb := bdd_unmarked P s hC
  have hv := (bdd_const 1).waveMax hC.bdd W
  have ha := (bdd_const (K/P)).mul hv
  apply (abs_I_le _ _ hb).trans
  apply (I_mono u (2*P) hb.abs ((bdd_const ε).add ha) h).trans
  rw [I_add _ _ (bdd_const ε) ha, I_const, I_const_mul _ _ _ hv, Nat.cast_mul, Nat.cast_ofNat]
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₁ (show 0 ≤ K/P by positivity))).trans
  exact le_of_eq (by field_simp)

theorem marked_small (hP : 0 < P) (hne : (primes P).Nonempty)
    (hC : UnitBound C) (hD : Slides P C D)
    (hr : 0 < r) (hr' : r ≤ 1 / 3)
    (hp : Erase.price (primes P).card ((2*P+2) * D.card^(2*s.sup id + 1)) r ≤ η)
    (hu : |I u (2*P) (unmarked P s C)| ≤ (2*ε + 18*K*η)*P) :
    |I u (2*P) (marked P s C) / (P:ℝ)| ≤ 2*ε + (18*K+2)*η := by
  rw [abs_div, Nat.abs_cast, div_le_iff₀ (by positivity : (0:ℝ) < P)]
  have hm := I_marked_sub_unmarked u s hP hne hC hD hr hr'
  have h := abs_sub_abs_le_abs_sub (I u (2*P) (marked P s C)) (I u (2*P) (unmarked P s C))
  have hb := mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg P : (0:ℝ) ≤ P)
  linarith only [h,hm,hu,hb]

theorem bound_at_scale {J : Type*} [Fintype J] [Nonempty J]
    (hP : 0 < P) (hne : (primes P).Nonempty)
    (hC : UnitBound C) (hD : Slides P C D)
    (hη : 0 < η) (hg : Fit u 2 g (η^2)) (hcost : recoveryCost u P g C ≤ η)
    (hr : 0 < r) (hr' : r ≤ 1 / 3)
    (hp : Erase.price (primes P).card D.card r ≤ η)
    (hp' : Erase.price (primes P).card ((2*P+2) * D.card^(2*s.sup id + 1)) r ≤ η)
    (W : J → Fin P → ℂ) (hW : ∀ i j, ‖W i j‖ ≤ 1)
    (hw : I u (2*P) (waveMax W (markMean P) u.y) ≤ η * P^2)
    (hK : 0 < K)
    (h : ∀ X n, |unmarked P s C X n| ≤ ε + K/P * waveMax W (fun _ _ => 1) C X n) :
    |correlation u s| ≤ 2*ε + (5*s.card + 18*K + 2)*η := by
  let t := η / (8*(P:ℝ)^3 + 1)
  have ht : 0 < t := by unfold t; positivity
  have htη : t ≤ η :=
    div_le_self hη.le (le_add_of_nonneg_left (by positivity))
  have hb : t * (8*(P:ℝ)^3 + 1) ≤ η :=
    (div_mul_cancel₀ _ (by positivity : 8*(P:ℝ)^3 + 1 ≠ 0)).le
  obtain ⟨f,hf,hfS,hfP,hc⟩ := refine_prediction s hP ht htη hg hC hcost
  have hpred := hf.wave_prediction hP ht htη hb hfP hC hc W hW hw
  have hclear := unmarked_small hP hne hC hD W hW hpred hr hr' hp hK h
  have hmark := marked_small hP hne hC hD hr hr' hp' hclear
  have hl := (hf.restrict (show 1 ≤ 4*P by omega)).products ht s
    (Exterior.shift_of_differences hfS)
  have ha := product_recovery u s hP hne hf.bound hC
  have ha' := (abs_sub_abs_le_abs_sub _ _).trans ha
  have hl' := (abs_sub_abs_le_abs_sub _ _).trans hl
  have h₁ := mul_le_mul_of_nonneg_left htη (Nat.cast_nonneg s.card : (0:ℝ) ≤ _)
  have h₂ := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg s.card : (0:ℝ) ≤ _)
  unfold correlation
  push_cast at hl'
  linarith only [hmark, ha', hl', h₁, h₂]

end ArrayChowla.Law
end
end

-- Chowla.Law.Deduction
/-! # From prime scales to ordinary cutoffs -/

noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
namespace ArrayChowla.Law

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

/-- The two ordinary law estimates imply vanishing at every cutoff. -/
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

end ArrayChowla.Law
end
end

-- Chowla.Projection.Residue
/-! # Restricting real moments to a residue class

Products over widely separated translates are pairwise orthogonal.
Taking more and more such translates makes any bounded periodic
coefficient disappear. The real letters need not be signs.
-/
noncomputable section
open Finset
namespace ArrayChowla.Law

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

/-- Periodic weights follow without a signed or vector-valued predictor. -/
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

end ArrayChowla.Law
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
namespace ArrayChowla.Combine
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

end ArrayChowla.Combine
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
namespace ArrayChowla.Combine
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

end ArrayChowla.Combine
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
namespace ArrayChowla.Combine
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

end ArrayChowla.Combine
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
namespace ArrayChowla.Combine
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

end ArrayChowla.Combine
end
end
