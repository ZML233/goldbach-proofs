import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A002Clusters
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A013Vertical
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A022LinearForms
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A041Sieve

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- Chowla.Sieve.Window
/-! # A prime-weighted sample on an integer window

Starting positions are normalized on range P and the comparison word
uses the intrinsic integer cube norm on [0,P). The other arguments are
nonnegative and only need to be smaller than the field characteristic.
-/

noncomputable section
noncomputable section
open Finset OAI.Erdos3 ArrayChowla.LinearForms
open scoped BigOperators

namespace ArrayChowla.Sieve
variable {N P s R k : ℕ}

def starts (P : ℕ) : Finset ℤ := Ico 0 (P : ℤ)

def startWord (N P : ℕ) (f : ℕ → ℂ) : ZMod N → ℂ :=
  imageExtension (Int.castAddHom (ZMod N)) (starts P) (fun x => f x.toNat)

lemma fits_starts (hN : 4 * P < N) : Fits N (starts P) := by
  refine fits_of_small fun x hx => ?_
  obtain ⟨hl, hr⟩ := mem_Ico.mp hx
  rw [abs_of_nonneg hl]
  omega

lemma startWord_bound [NeZero N] (hT : Fits N (starts P))
    (f : ℕ → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (z : ZMod N) :
    ‖startWord N P f z‖ ≤ 1 := by
  unfold startWord
  rw [← hT.restrict_lift, restrictTo]
  split
  · exact hf _
  · simp

lemma startWord_mean [NeZero N] (f : ℕ → ℂ) (g : ZMod N → ℂ) :
    (𝔼 z, startWord N P f z * g z) = ((P : ℂ) / N) *
      (𝔼 v ∈ range P, f v * g v) := by
  have he : (∑ z, startWord N P f z * g z) =
      ∑ x ∈ starts P, f x.toNat * g (x : ZMod N) := by
    simp only [startWord, imageExtension, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_eq_single_of_mem (x : ZMod N) (mem_univ _)]
    · simp [Int.coe_castAddHom]
    · intro y _ hy
      simp [Int.coe_castAddHom, Ne.symm hy]
  have he' : (∑ x ∈ starts P, f x.toNat * g (x : ZMod N)) =
      ∑ v ∈ range P, f v * g v := by
    refine sum_bij (fun x _ => x.toNat) ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨_, h⟩ := mem_Ico.mp hx
      rw [mem_range]
      omega
    · intro x hx y hy heq
      have := (mem_Ico.mp hx).1
      have := (mem_Ico.mp hy).1
      omega
    · intro v hv
      rw [mem_range] at hv
      exact ⟨(v : ℤ), mem_Ico.mpr ⟨by omega, by omega⟩, by simp⟩
    · intro x hx
      have hl := (mem_Ico.mp hx).1
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hl]
  rw [Fintype.expect_eq_sum_div_card, ZMod.card, he, he', ← card_mul_expect, card_range]
  ring

variable [Fact N.Prime]

/-- The raw comparison retains the exact two normalizing densities. -/
theorem integer_sample_window {M : ℕ} (hks : k+1 ≤ s) (hR : 0 < R) (hP : threshold s R ≤ P)
    (hT : Fits N (starts M))
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ P ≤ p ∧ p < N)
    (a : ℕ → ℂ) (ha : ∀ p ∈ S, ‖a p‖ ≤ 1)
    (h : Fin k → ℕ) (hn : ∀ i, (h i : ZMod N) ≠ 0)
    (hsup : ∀ p ∈ S, ∀ v ∈ range M, ∀ i, v + p * h i < N)
    (f : ℕ → ℂ) (g : Fin k → ℕ → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ i x, ‖g i x‖ ≤ 1) :
    Real.log P * (S.card / (N : ℝ)) *
      ((M / (N : ℝ)) * ‖𝔼 p ∈ S, a p * (𝔼 v ∈ range M,
        f v * ∏ i, g i (v + p * h i))‖)^2 ≤
    loss s R * (finiteSupportGowersNorm s (starts M) (fun x => f x.toNat) +
      gowersNorm s (fluctuation s R P 0 N (N := N))) := by
  let H : Fin (k+1) → ZMod N := Fin.cons 0 fun i => (h i : ZMod N)
  let F : Fin (k+1) → ZMod N → ℂ := Fin.cons (startWord N M f)
    (fun i z => g i z.val)
  have hH (i : Fin k) : H 0 ≠ H i.succ := by
    simpa only [H, Fin.cons_zero, Fin.cons_succ] using (hn i).symm
  have hF (i : Fin (k+1)) (x : ZMod N) : ‖F i x‖ ≤ 1 := by
    cases i using Fin.cases with
    | zero => exact startWord_bound hT f hf x
    | succ i => exact hg i x.val
  have he (p : ℕ) (hp : p ∈ S) :
      progression H F p = (M / (N : ℂ)) * (𝔼 v ∈ range M, f v * ∏ i, g i (v + p * h i)) := by
    unfold progression
    simp only [Fin.prod_univ_succ, H, F, Fin.cons_zero, Fin.cons_succ, zero_mul, add_zero]
    rw [startWord_mean f (fun z : ZMod N => ∏ i, g i (z + h i * (p : ZMod N)).val)]
    congr 1
    refine expect_congr rfl fun v hv => ?_
    congr 1
    refine prod_congr rfl fun i _ => ?_
    rw [mul_comm (h i : ZMod N), ← Nat.cast_mul, ← Nat.cast_add,
      ZMod.val_natCast_of_lt (hsup p hp v hv i)]
  have hx : (𝔼 p ∈ S, a p * progression H F p) =
      (M / (N : ℂ)) * (𝔼 p ∈ S, a p * (𝔼 v ∈ range M,
        f v * ∏ i, g i (v + p * h i))) := by
    rw [mul_expect]
    exact expect_congr rfl fun p hp => by rw [he p hp, mul_left_comm]
  have hb := prime_progression hks hR hP S hS a ha H F hH hF
  rw [hx, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left
    (add_le_add_left (hT.gowersNorm_le (Nat.succ_pos k |>.trans_le hks) (fun x => f x.toNat)) _)
    (loss_pos _ hR).le)

/-- Specialization when the window length coincides with the lower prime scale. -/
theorem integer_sample (hks : k+1 ≤ s) (hR : 0 < R) (hP : threshold s R ≤ P)
    (hT : Fits N (starts P))
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ P ≤ p ∧ p < N)
    (a : ℕ → ℂ) (ha : ∀ p ∈ S, ‖a p‖ ≤ 1)
    (h : Fin k → ℕ) (hn : ∀ i, (h i : ZMod N) ≠ 0)
    (hsup : ∀ p ∈ S, ∀ v ∈ range P, ∀ i, v + p * h i < N)
    (f : ℕ → ℂ) (g : Fin k → ℕ → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ i x, ‖g i x‖ ≤ 1) :
    Real.log P * (S.card / (N : ℝ)) *
      ((P / (N : ℝ)) * ‖𝔼 p ∈ S, a p * (𝔼 v ∈ range P,
        f v * ∏ i, g i (v + p * h i))‖)^2 ≤
    loss s R * (finiteSupportGowersNorm s (starts P) (fun x => f x.toNat) +
      gowersNorm s (fluctuation s R P 0 N (N := N))) :=
  integer_sample_window hks hR hP hT S hS a ha h hn hsup f g hf hg

end ArrayChowla.Sieve
end
end

-- Chowla.Sieve.Windows
/-! # Integer windows of arbitrary length

The prime scale P and the window length M may be different. Both
normalizations are retained separately for windows in the high rows. -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3 ArrayChowla.LinearForms
open scoped BigOperators

namespace ArrayChowla.Sieve

/-- Cost of changing from the two ambient field densities to a prime
mean and a window mean. -/
theorem normalize_window {p m q ℓ c A B K x y : ℝ}
    (hq : 0 < q) (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hcnt : p ≤ K * ℓ * c) (ha : q ≤ A * p) (hb : q ≤ B * m)
    (h : ℓ * (c / q) * ((m / q) * x)^2 ≤ y) :
    x^2 ≤ K * A * B^2 * y := by
  apply (mul_le_mul_iff_right₀ (pow_pos hq 3)).mp
  calc
    _ = q * q^2 * x^2 := by ring
    _ ≤ A * p * (B * m)^2 * x^2 := mul_le_mul_of_nonneg_right
      (mul_le_mul ha (pow_le_pow_left₀ hq.le hb 2) (sq_nonneg _) (hq.le.trans ha))
      (sq_nonneg _)
    _ ≤ A * (K * ℓ * c) * (B * m)^2 * x^2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcnt hA)
        (sq_nonneg _)) (sq_nonneg _)
    _ = q^3 * (K * A * B^2 * (ℓ * (c / q) * ((m / q) * x)^2)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h (by positivity)) (by positivity)

variable {N M P R s k : ℕ} [Fact N.Prime]

/-- The normalized window estimate pays linearly in N/P and
quadratically in N/M. -/
theorem integer_sample_window_bound (hks : k+1 ≤ s) (hR : 0 < R) (hP : threshold s R ≤ P)
    (hT : Fits N (starts M))
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ P ≤ p ∧ p < N)
    (a : ℕ → ℂ) (ha : ∀ p ∈ S, ‖a p‖ ≤ 1)
    (h : Fin k → ℕ) (hn : ∀ i, (h i : ZMod N) ≠ 0)
    (hsup : ∀ p ∈ S, ∀ v ∈ range M, ∀ i, v + p * h i < N)
    (f : ℕ → ℂ) (g : Fin k → ℕ → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ i x, ‖g i x‖ ≤ 1)
    {A B K : ℝ} (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hcnt : (P:ℝ) ≤ K * Real.log P * S.card)
    (hNP : (N:ℝ) ≤ A * P) (hNM : (N:ℝ) ≤ B * M) :
    ‖𝔼 p ∈ S, a p * (𝔼 v ∈ range M, f v * ∏ i, g i (v + p * h i))‖^2 ≤
      K * A * B^2 * (loss s R * (finiteSupportGowersNorm s (starts M)
        (fun x => f x.toNat) + gowersNorm s (fluctuation s R P 0 N (N := N)))) :=
  normalize_window (Nat.cast_pos.mpr (Fact.out : N.Prime).pos) hA hK hcnt hNP hNM
    (integer_sample_window hks hR hP hT S hS a ha h hn hsup f g hf hg)

end ArrayChowla.Sieve
end
end

-- Chowla.Sieve.Ordinary
/-! # The unmarked ordinary sample at one starting position -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3
open scoped BigOperators

namespace ArrayChowla.Sieve
open ArrayChowla.Law

/-- A fixed multiple of P containing every integer argument of the sample. -/
def span (s : Finset ℕ) : ℕ := 4 + 2 * ∑ i ∈ s, i

lemma span_ge (s : Finset ℕ) : 4 ≤ span s := by unfold span; omega

def shifts (s : Finset ℕ) (i : Fin (s.erase 0).card) : ℕ := ((s.erase 0).equivFin.symm i).val

lemma shifts_mem (s : Finset ℕ) (i : Fin (s.erase 0).card) :
    shifts s i ∈ s.erase 0 := ((s.erase 0).equivFin.symm i).property

lemma shifts_nonzero (s : Finset ℕ) (i : Fin (s.erase 0).card) : shifts s i ≠ 0 :=
  (mem_erase.mp (shifts_mem s i)).1

lemma shifts_bound (s : Finset ℕ) (i : Fin (s.erase 0).card) :
    shifts s i ≤ ∑ h ∈ s, h :=
  single_le_sum (f := fun j => j) (fun _ _ => Nat.zero_le _)
    (mem_erase.mp (shifts_mem s i)).2

lemma prod_shifts {s : Finset ℕ} (hs : 0 ∈ s) (F : ℕ → ℂ) :
    ∏ h ∈ s, F h = F 0 * ∏ i, F (shifts s i) := by
  rw [← mul_prod_erase _ _ hs]
  congr 1
  exact (prod_coe_sort (s.erase 0) F).symm.trans
    ((Equiv.prod_comp (s.erase 0).equivFin.symm (fun i => F i.val)).symm)

lemma fits_arguments {P N : ℕ} {s : Finset ℕ} (hP : 0 < P) (hN : span s * P < N) :
    (∀ p ∈ primes P, p.Prime ∧ P ≤ p ∧ p < N) ∧
    (∀ i, (shifts s i : ZMod N) ≠ 0) ∧
    (∀ p ∈ primes P, ∀ v ∈ range P, ∀ i, v + p * shifts s i < N) := by
  have h4 : 4 * P < N := lt_of_le_of_lt (Nat.mul_le_mul_right _ (span_ge s)) hN
  unfold span at hN
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := mem_primes.mp hp
    exact ⟨h₃, h₁, by omega⟩
  · intro i
    have hl := shifts_bound s i
    have hm := Nat.le_mul_of_pos_right (∑ h ∈ s, h) hP
    have hu : shifts s i < N := by nlinarith
    intro he
    exact shifts_nonzero s i ((ZMod.val_natCast_of_lt hu).symm.trans (by rw [he]; simp))
  · intro p hp v hv i
    have hm := Nat.mul_le_mul (mem_primes.mp hp).1.2.le (shifts_bound s i)
    have := mem_range.mp hv
    nlinarith

/-- Intrinsic Gowers norm on the actual length-P starting word. -/
def wordNorm (j P : ℕ) (C : Obs) (X n : ℕ) : ℝ :=
  finiteSupportGowersNorm j (Ico 0 (P : ℤ)) (fun v => (C X (n+v.toNat) : ℂ))

private lemma lift_mean {ι : Type*} (T : Finset ι) (f : ι → ℝ) :
    (((𝔼 i ∈ T, f i) : ℝ) : ℂ) = 𝔼 i ∈ T, (f i : ℂ) := by
  simp [expect_eq_sum_div_card]

lemma unmarked_eq {s : Finset ℕ} (hs : 0 ∈ s) (P : ℕ) (C : Obs) (X n : ℕ) :
    (unmarked P s C X n : ℂ) =
      𝔼 p ∈ primes P, (factor P p X n : ℂ) * (𝔼 v ∈ range P, (C X (n+v) : ℂ) *
        ∏ i, (C X (n+(v+p*shifts s i)) : ℂ)) := by
  unfold unmarked
  rw [lift_mean]
  refine expect_congr rfl fun p _ => ?_
  rw [lift_mean, mul_expect]
  refine expect_congr rfl fun v _ => ?_
  rw [Complex.ofReal_mul, step, Complex.ofReal_prod, prod_shifts hs]
  simp [add_assoc]

theorem unmarked_field {s : Finset ℕ} (hs : 0 ∈ s) {P R N j : ℕ} [Fact N.Prime]
    (hj : s.card ≤ j) (hR : 0 < R) (hP : threshold j R ≤ P) (hN : span s * P < N)
    {C : Obs} (hC : UnitBound C) (X n : ℕ) :
    Real.log P * ((primes P).card / (N : ℝ)) *
        ((P / (N : ℝ)) * |unmarked P s C X n|)^2 ≤
      loss j R * (wordNorm j P C X n +
        gowersNorm j (fluctuation j R P 0 N (N := N))) := by
  have hP' := (Nat.zero_lt_one.trans (threshold_gt j hR)).trans_le hP
  have h4 : 4 * P < N := lt_of_le_of_lt (Nat.mul_le_mul_right _ (span_ge s)) hN
  obtain ⟨hS,hne,harg⟩ := fits_arguments hP' hN
  let f (v : ℕ) : ℂ := C X (n+v)
  have hf (v) : ‖f v‖ ≤ 1 := by
    rw [show f v = (C X (n+v) : ℂ) from rfl, Complex.norm_real, Real.norm_eq_abs]
    exact hC _ _
  have ha (p) (hp : p ∈ primes P) : ‖(factor P p X n : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact unit_factor hp X n
  have hk : (s.erase 0).card + 1 ≤ j := (card_erase_add_one hs).le.trans hj
  have hz := integer_sample hk hR hP (fits_starts h4) (primes P) hS
    (fun p => (factor P p X n : ℂ)) ha (shifts s) hne harg f (fun _ => f) hf (fun _ => hf)
  rw [← Real.norm_eq_abs, ← Complex.norm_real, unmarked_eq hs]
  exact hz

end ArrayChowla.Sieve
end
end

-- Chowla.Sieve.Unmarked
/-! # The unmarked sample is uniformly small on a uniform starting word

Fix a set of shifts containing zero. Quantifiers over the field, the
prime weights, X and n occur after the word threshold has been chosen.
The only remaining input on the primes is the dyadic lower bound. -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3 Filter
open scoped BigOperators Topology

namespace ArrayChowla.Sieve
open ArrayChowla.Law

def normalization (s : Finset ℕ) (K : ℝ) : ℝ := max K 1 * (2 * (span s : ℝ))^3

lemma normalization_pos (s : Finset ℕ) (K : ℝ) : 0 < normalization s K := by
  have h := span_ge s
  have : 0 < span s := by omega
  unfold normalization
  positivity

private lemma normalize_square {p q ℓ c K A x y : ℝ} (hq : 0 < q)
    (hK : 0 ≤ K) (hA : 0 ≤ A) (hcnt : p ≤ K * ℓ * c) (hmax : q ≤ A * p)
    (h : ℓ * (c / q) * ((p / q) * x)^2 ≤ y) :
    x^2 ≤ K * A^3 * y := by
  rw [show K * A^3 = K * A * A^2 by ring]
  exact normalize_window hq hA hK hcnt hmax hmax h

variable {s : Finset ℕ} {R P j : ℕ} {K η ε : ℝ}

/-- Use the uniform estimate at a prime characteristic between span P
and twice span P. This proof only invokes Bertrand's theorem to choose
the characteristic. -/
theorem unmarked_bound (hs : 0 ∈ s) (hj : s.card ≤ j)
    (hR : 0 < R) (hP : threshold j R ≤ P)
    (hcnt : (P:ℝ) ≤ K * Real.log P * (primes P).card)
    (herr : ∀ {N : ℕ} [NeZero N], P ≤ N →
      loss j R * gowersNorm j (fluctuation j R P 0 N (N := N)) ≤ η)
    {C : Obs} (hC : UnitBound C) (X n : ℕ) :
    |unmarked P s C X n|^2 ≤ normalization s K * (loss j R * wordNorm j P C X n + η) := by
  have hP' := (Nat.zero_lt_one.trans (threshold_gt j hR)).trans_le hP
  have hspan : 1 ≤ span s := (by decide : 1 ≤ 4).trans (span_ge s)
  have hspan' : 0 < span s := hspan
  obtain ⟨N, hn, hlo, hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (span s * P) (by positivity)
  have : Fact N.Prime := ⟨hn⟩
  have hNp : P ≤ N := (Nat.le_mul_of_pos_left P hspan').trans hlo.le
  have hlog := Real.log_nonneg (show (1 : ℝ) ≤ P by exact_mod_cast hP')
  have hcnt' : (P:ℝ) ≤ max K 1 * Real.log P * (primes P).card :=
    hcnt.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hlog) (Nat.cast_nonneg _))
  have hmax : (N : ℝ) ≤ 2 * (span s : ℝ) * P := by
    rw [mul_assoc]
    exact_mod_cast hhi
  have he := unmarked_field hs hj hR hP hlo hC X n
  rw [mul_add] at he
  have he' := he.trans (add_le_add_right (herr hNp) _)
  exact normalize_square (Nat.cast_pos.mpr hn.pos)
    (zero_le_one.trans (le_max_right _ _)) (by positivity) hcnt' hmax he'

/-- A single threshold works for all observations, shifts in time and
positions of the sliding window. The order j may be any positive
integer at least the number of shifts. -/
theorem unmarked_small_of_order (hs : 0 ∈ s) (hj : s.card ≤ j)
    (K : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ P : ℕ in atTop,
      (P:ℝ) ≤ K * Real.log P * (primes P).card →
      ∀ {C : Obs}, UnitBound C → ∀ X n,
        wordNorm j P C X n ≤ δ → |unmarked P s C X n| ≤ ε := by
  have hj' : 0 < j := (card_pos.mpr ⟨0, hs⟩).trans_le hj
  let D := normalization s K
  have hD : 0 < D := normalization_pos _ _
  let η := ε^2 / (2*D)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨R, hR, hM⟩ := ((eventually_gt_atTop 0).and
    (eventually_loss_uniformity hj' hη)).exists
  refine ⟨η / loss j R, div_pos hη (loss_pos _ hR), ?_⟩
  filter_upwards [eventually_ge_atTop (threshold j R)] with P hP
  intro hcnt C hC X n hw
  have hval := unmarked_bound hs hj hR hP hcnt
    (fun hN => hM hP hN 0 _) hC X n
  have hw' : loss j R * wordNorm j P C X n ≤ η :=
    (le_div_iff₀' (loss_pos _ hR)).mp hw
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) hε.le
  calc
    _ ≤ D * (η + η) := hval.trans (mul_le_mul_of_nonneg_left
      (add_le_add_left hw' _) hD.le)
    _ = ε ^ 2 := by unfold η; field_simp; ring

/-- The word and the sample are those in the ordinary-law reduction. -/
theorem unmarked_small (hs : 0 ∈ s) (K : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ P : ℕ in atTop,
      (P:ℝ) ≤ K * Real.log P * (primes P).card →
      ∀ {C : Obs}, UnitBound C → ∀ X n,
        finiteSupportGowersNorm (max s.card 2) (Ico 0 (P : ℤ))
          (fun v => (C X (n+v.toNat) : ℂ)) ≤ δ → |unmarked P s C X n| ≤ ε :=
  unmarked_small_of_order hs (le_max_left s.card 2) K hε

end ArrayChowla.Sieve
end
end

-- Chowla.Extract.Bound
/-! # Controlling the transposed pattern by the Gowers norm of the rows

The prime comparison uses a nonnegative majorant for a squared sample.
For a window of length M, the chosen prime characteristic lies between
4M and 8M. The normalization loss is linear in the upper bound for M/P. -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3
open scoped BigOperators

namespace ArrayChowla.Extract
open ArrayChowla.Reverse ArrayChowla.Sieve

variable {M N P R k s K L : ℕ} {S T : Finset ℕ} {B : ℤ → ℂ} {A η δ : ℝ}

def sampleCost (A : ℝ) : ℝ := 8 * (8 * A) * 8^2

def patternCost (A : ℝ) : ℝ := 9 * sampleCost A

theorem patternCost_pos (hA : 0 < A) : 0 < patternCost A := by
  unfold patternCost sampleCost
  positivity

theorem sample_sq_bound (hks : k+1 ≤ s) (hK : 0 < K)
    (hR : 0 < R) (hP : threshold s R ≤ P)
    (hS : ∀ p ∈ S, p.Prime ∧ P ≤ p ∧ p < 2*P)
    (hcnt : (P:ℝ) ≤ 8 * Real.log P * S.card)
    (hM : 2*P*K ≤ M) (hA : 0 ≤ A) (hratio : (M:ℝ) ≤ A * P)
    (herr : ∀ {q : ℕ} [NeZero q], P ≤ q →
      loss s R * gowersNorm s (fluctuation s R P 0 q (N := q)) ≤ η)
    (hB : ∀ x, ‖B x‖ ≤ 1) (h a : Fin k → ℕ) (hh : ∀ i, 0 < h i ∧ h i < K)
    (j b : ℕ) :
    ‖sample M S B h a j b‖^2 ≤ sampleCost A * (loss s R * rowNorm s M B j b + η) := by
  have hp : 0 < P := (Nat.zero_lt_one.trans (threshold_gt s hR)).trans_le hP
  have hm : 2*P ≤ M := (Nat.le_mul_of_pos_right _ hK).trans hM
  have hmp : 0 < M := by omega
  obtain ⟨q, hq, hlo, hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (4*M) (by positivity)
  let : Fact q.Prime := ⟨hq⟩
  have hS' (p : ℕ) (he : p ∈ S) : p.Prime ∧ P ≤ p ∧ p < q := by
    obtain ⟨hu,hv,hw⟩ := hS p he
    exact ⟨hu,hv,by omega⟩
  have hn (i : Fin k) : (h i : ZMod q) ≠ 0 := by
    have hkm : K ≤ M := (Nat.le_mul_of_pos_left K (by omega : 0 < 2*P)).trans hM
    have hlt : h i < q := (hh i).2.trans_le (by omega)
    intro he
    exact (hh i).1.ne' ((ZMod.val_natCast_of_lt hlt).symm.trans (by rw [he]; simp))
  have hbnd (p : ℕ) (he : p ∈ S) (v : ℕ) (hv : v ∈ range M) (i : Fin k) :
      v + p * h i < q := by
    have hu := (Nat.mul_le_mul (hS p he).2.2.le (hh i).2.le).trans hM
    have := mem_range.mp hv
    omega
  have hqm : (q : ℝ) ≤ 8 * M := by exact_mod_cast (show q ≤ 8*M by omega)
  have hqp : (q : ℝ) ≤ 8 * A * P := by
    rw [mul_assoc]
    exact hqm.trans (mul_le_mul_of_nonneg_left hratio (by norm_num))
  have hw : finiteSupportGowersNorm s (starts M) (fun x => row B j b x.toNat) =
      rowNorm s M B j b := by
    apply finiteSupportGowersNorm_congr_on
    intro y hy
    unfold row
    rw [Int.toNat_of_nonneg (mem_Ico.mp hy).1]
  have ht := integer_sample_window_bound hks hR hP (fits_starts hlo) S hS'
    (fun _ => (1:ℂ)) (fun _ _ => by simp) h hn hbnd
    (row B j b) (fun i v => conjugationPower (a i) (row B j b v)) (fun _ => hB _)
    (fun i _ => (conjugationPower_norm _ _).trans_le (hB _))
    (by positivity) (by norm_num) hcnt hqp hqm
  simp only [one_mul, hw, mul_add (loss s R)] at ht
  unfold sample sampleCost
  exact ht.trans (mul_le_mul_of_nonneg_left (add_le_add_right
    (herr (by omega : P ≤ q)) _) (by positivity))

/-- The order s need only dominate the number of vertices. The row density
and the ratio of prime and row lengths are the only normalization losses. -/
theorem pattern_sq_bound (hks : k+1 ≤ s) (hK : 0 < K)
    (hR : 0 < R) (hP : threshold s R ≤ P)
    (hS : ∀ p ∈ S, p.Prime ∧ P ≤ p ∧ p < 2*P)
    (hcnt : (P:ℝ) ≤ 8 * Real.log P * S.card)
    (hM : 2*P*K ≤ M) (hA : 0 ≤ A) (hratio : (M:ℝ) ≤ A * P)
    (herr : ∀ {q : ℕ} [NeZero q], P ≤ q →
      loss s R * gowersNorm s (fluctuation s R P 0 q (N := q)) ≤ η)
    (hN : 0 < N) (hT : T.Nonempty)
    (hj : ∀ j ∈ T, 0 < j ∧ N ≤ j*M ∧ j*M ≤ 3*N)
    (hsup : Supported N B) (hB : ∀ x, ‖B x‖ ≤ 1)
    (h a : Fin k → ℕ) (hh : ∀ i, 0 < h i ∧ h i < K) :
    ‖pattern N S T B h a‖^2 ≤ patternCost A *
      (loss s R * (𝔼 j ∈ T, 𝔼 b ∈ range j, rowNorm s M B j b) + η) := by
  refine (interchange_sq hsup hN hT hj S h a).trans ?_
  rw [patternCost, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num : (0:ℝ) ≤ 9)
  have hb (j : ℕ) (hj' : j ∈ T) : (𝔼 b ∈ range j, ‖sample M S B h a j b‖^2) ≤
      sampleCost A * (loss s R * (𝔼 b ∈ range j, rowNorm s M B j b) + η) := by
    have hp : (range j).Nonempty := ⟨0, mem_range.mpr (hj j hj').1⟩
    rw [mul_expect, ← expect_const hp η, ← expect_add_distrib, mul_expect]
    exact expect_le_expect fun b _ =>
      sample_sq_bound hks hK hR hP hS hcnt hM hA hratio herr hB h a hh j b
  rw [mul_expect, ← expect_const hT η, ← expect_add_distrib, mul_expect]
  exact expect_le_expect hb

/-- If the energy exceeds the diagonal fraction by δ, it forces a large
moment at order m = 2^s, now averaging only over j and its residues. -/
theorem rows_lower (hs : 0 < s) (hK : 0 < K) (hN : 0 < N)
    (hR : 0 < R) (hP : threshold (2^s) R ≤ P)
    (hS : ∀ p ∈ S, p.Prime ∧ P ≤ p ∧ p < 2*P)
    (hcnt : (P:ℝ) ≤ 8 * Real.log P * S.card)
    (hM : 2*P*K ≤ M) (hA : 0 < A) (hratio : (M:ℝ) ≤ A * P)
    (hT : T.Nonempty) (hj : ∀ j ∈ T, 0 < j ∧ N ≤ j*M ∧ j*M ≤ 3*N)
    (hL : ∀ p ∈ S, ∀ j ∈ T, p*j*K ≤ L)
    (hsup : Supported N B) (hB : ∀ x, ‖B x‖ ≤ 1)
    (hδ : 0 < δ)
    (herr : ∀ {q : ℕ} [NeZero q], P ≤ q →
      loss (2^s) R * gowersNorm (2^s) (fluctuation (2^s) R P 0 q (N := q)) ≤
        δ^2 / (2 * patternCost A))
    (hlarge : δ + ((diagonals s K).card : ℝ) / Nat.card (Reverse.Cube s K) <
      energy s K N L S T B) :
    (δ^2 / (2 * patternCost A) / loss (2^s) R) ^ (2^(2^s)) <
      rows (2^s) M T B := by
  have hp : 0 < P := (Nat.zero_lt_one.trans (threshold_gt _ hR)).trans_le hP
  have hSn : S.Nonempty := by
    by_contra he
    simp only [not_nonempty_iff_eq_empty.mp he, card_empty, Nat.cast_zero, mul_zero] at hcnt
    exact (Nat.cast_pos.mpr hp : (0:ℝ) < P).not_ge hcnt
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by positivity : (2:ℕ)^s ≠ 0)
  obtain ⟨h,a,_,hh,hval⟩ :=
    extract_pattern hs hK hN hk.symm hSn hT hsup hB hL hδ.le hlarge
  have hu := pattern_sq_bound hk.symm.le hK hR hP hS hcnt hM hA.le hratio herr
    hN hT hj hsup hB h a hh
  let μ := 𝔼 j ∈ T, 𝔼 b ∈ range j, rowNorm (2^s) M B j b
  have hc := patternCost_pos hA
  have hl := loss_pos (2^s) hR
  have hμ : δ^2 / (2 * patternCost A) / loss (2^s) R < μ := by
    rw [div_lt_iff₀' hl]
    have hu' : δ^2 < patternCost A * (loss (2^s) R * μ + δ^2 / (2 * patternCost A)) :=
      (pow_lt_pow_left₀ hval hδ.le (by decide : (2:ℕ) ≠ 0)).trans_le hu
    have hw := (div_lt_iff₀' hc).mpr hu'
    rw [mul_comm 2, ← div_div] at hw ⊢
    linarith only [hw]
  exact (pow_lt_pow_left₀ hμ (by positivity) (by positivity : (2:ℕ)^(2^s) ≠ 0)).trans_le
    (power_rows hT (fun j h => (hj j h).1) (2^s) M B)

end ArrayChowla.Extract
end
end

-- Chowla.Extract.Prime
/-! # The two dyadic prime intervals at the first scale

All estimates concern individual finite words. Fixing a lower bound for
the mean of the short cubes determines the diagonal cutoff first. The
sieve precision can then be chosen independently of the prime scale. -/

noncomputable section
noncomputable section
open Filter Finset OAI.Erdos3
open scoped BigOperators

namespace ArrayChowla.Extract
open ArrayChowla.Reverse ArrayChowla.Law ArrayChowla.Sieve

variable {N P J H R s K : ℕ} {B : ℤ → ℂ} {A δ : ℝ}

/-- The least number of positions per residue needed to cover the word. -/
def padded (N J : ℕ) : ℕ := (N + J - 1) / J

theorem padded_cover (N : ℕ) (hJ : 0 < J) :
    N ≤ J * padded N J ∧ J * padded N J < N + J := by
  have hd := Nat.mod_add_div (N + J - 1) J
  have hm := Nat.mod_lt (N + J - 1) hJ
  unfold padded
  omega

theorem padded_band (hJ : 0 < J) (hN : 2*J ≤ N) (j : ℕ) (hj : j ∈ primes J) :
    0 < j ∧ N ≤ j * padded N J ∧ j * padded N J ≤ 3*N := by
  obtain ⟨⟨hl,hu⟩, hprime⟩ := mem_primes.mp hj
  obtain ⟨hx,hy⟩ := padded_cover N hJ
  refine ⟨hprime.pos, hx.trans (Nat.mul_le_mul_right _ hl), ?_⟩
  have hw := Nat.mul_le_mul_right (padded N J) hu.le
  rw [mul_assoc] at hw
  omega

theorem padded_size (hJ : 0 < J) (hP : 0 < P) (hH : 2*K*J ≤ H)
    (hA : (H:ℝ) ≤ A * J) :
    2*P*K ≤ padded (P*H) J ∧
    (padded (P*H) J : ℝ) ≤ (A+1) * P := by
  obtain ⟨hx,hy⟩ := padded_cover (P*H) hJ
  constructor
  · apply Nat.le_of_mul_le_mul_left _ hJ
    calc
      J * (2 * P * K) = P * (2*K*J) := by ring
      _ ≤ P*H := Nat.mul_le_mul_left _ hH
      _ ≤ _ := hx
  · have hu : (J:ℝ) * padded (P*H) J ≤ (P:ℝ)*H + J := by exact_mod_cast hy.le
    have hp : (1:ℝ) ≤ P := by exact_mod_cast hP
    apply (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hJ : (0:ℝ) < J)).mp
    refine hu.trans ?_
    linarith only [mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg (α := ℝ) P),
      mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α := ℝ) J)]

theorem displacement (K : ℕ) (p : ℕ) (hp : p ∈ primes P)
    (j : ℕ) (hj : j ∈ primes J) : p*j*K ≤ 4*P*J*K := by
  have hp' := (mem_primes.mp hp).1.2.le
  have hj' := (mem_primes.mp hj).1.2.le
  exact Nat.mul_le_mul_right K ((Nat.mul_le_mul hp' hj').trans_eq (by ring))

theorem band_nonempty (hJ : 200^4 ≤ J) : (primes J).Nonempty := by
  by_contra h
  have hc := prime_count hJ
  rw [not_nonempty_iff_eq_empty.mp h, card_empty, Nat.cast_zero, mul_zero] at hc
  exact (Nat.cast_pos.mpr (by omega : 0 < J) : (0:ℝ) < J).not_ge hc

/-- Explicit loss in the row moment for a given choice of sieve truncation. -/
def gain (s R : ℕ) (A δ : ℝ) : ℝ :=
  (δ^2 / (2 * patternCost (A+1)) / loss (2^s) R) ^ (2^(2^s))

theorem gain_pos (s : ℕ) (hR : 0 < R) (hA : 0 ≤ A) (hδ : 0 < δ) :
    0 < gain s R A δ := by
  have hc := patternCost_pos (show 0 < A+1 by positivity)
  have hl := loss_pos (2^s) hR
  unfold gain
  positivity

theorem band_rows_lower (hs : 0 < s) (hK : 0 < K)
    (hR : 0 < R) (hP : threshold (2^s) R ≤ P) (hp : 200^4 ≤ P) (hj : 200^4 ≤ J)
    (hH : 2*K*J ≤ H) (ha : 0 ≤ A) (hA : (H:ℝ) ≤ A * J)
    (hsup : Supported (P*H) B) (hB : ∀ x, ‖B x‖ ≤ 1) (hδ : 0 < δ)
    (herr : ∀ {q : ℕ} [NeZero q], P ≤ q →
      loss (2^s) R * gowersNorm (2^s) (fluctuation (2^s) R P 0 q (N := q)) ≤
        δ^2 / (2 * patternCost (A+1)))
    (hdiag : ((diagonals s K).card : ℝ) / Nat.card (Reverse.Cube s K) < δ)
    (hlarge : 2*δ ≤ energy s K (P*H) (4*P*J*K) (primes P) (primes J) B) :
    gain s R A δ < rows (2^s) (padded (P*H) J) (primes J) B := by
  have hj' : 0 < J := by omega
  have hp' : 0 < P := by omega
  have hH' : 0 < H := lt_of_lt_of_le (by positivity) hH
  have hN : 2*J ≤ P*H := by
    have h := Nat.mul_le_mul_right J (show 2 ≤ 2*K by omega)
    exact (h.trans hH).trans (Nat.le_mul_of_pos_left _ hp')
  obtain ⟨hlo,hhi⟩ := padded_size hj' hp' hH hA
  have hS (p : ℕ) (h : p ∈ primes P) : p.Prime ∧ P ≤ p ∧ p < 2*P :=
    ⟨(mem_primes.mp h).2, (mem_primes.mp h).1⟩
  refine rows_lower hs hK (Nat.mul_pos hp' hH') hR hP hS (prime_count hp) hlo
    (by positivity) hhi (band_nonempty hj) (padded_band hj' hN) (displacement K)
    hsup hB hδ herr ?_
  exact lt_of_lt_of_le (by linarith only [hdiag]) hlarge

/-- At each fixed order and energy threshold, first choose a short window
K, then a bound for H/J. The lower bound is uniform in all subsequent
choices of P,H,J and of the original word. -/
theorem prime_rows_lower (hs : 0 < s) (hδ : 0 < δ) :
    ∀ᶠ K : ℕ in atTop, ∀ A : ℝ, 0 ≤ A → ∃ c : ℝ, 0 < c ∧
      ∀ᶠ P : ℕ in atTop, ∀ {H J : ℕ} {B : ℤ → ℂ},
        200^4 ≤ J → 2*K*J ≤ H → (H:ℝ) ≤ A * J →
        Supported (P*H) B → (∀ x, ‖B x‖ ≤ 1) →
        2*δ ≤ energy s K (P*H) (4*P*J*K) (primes P) (primes J) B →
        c < rows (2^s) (padded (P*H) J) (primes J) B := by
  filter_upwards [eventually_gt_atTop (0:ℕ), eventually_diagonals_lt s hδ] with K hK hdiag
  intro A hA
  have hc := patternCost_pos (show 0 < A+1 by positivity)
  have he : 0 < δ^2 / (2 * patternCost (A+1)) := by positivity
  obtain ⟨R,hR,herr⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (eventually_loss_uniformity (by positivity : 0 < (2:ℕ)^s) he)).exists
  refine ⟨gain s R A δ, gain_pos s hR hA hδ, ?_⟩
  filter_upwards [eventually_ge_atTop (threshold (2^s) R), eventually_ge_atTop (200^4:ℕ)]
    with P hp hP
  intro H J B hj hH hratio hsup hB hlarge
  exact band_rows_lower hs hK hR hp hP hj hH hA hratio hsup hB hδ
    (fun hq => herr hp hq 0 _) hdiag hlarge

end ArrayChowla.Extract
end
end

-- Chowla.Extract.Quantitative
/-! # A dyadic calibration of the extraction costs

For energy greater than twice 2⁻ᵘ, the cube length may be chosen
of order 2ᵘ. If H/J is at most 2ᵛ, the sieve depth is linear in u+v+1.
The required log prime scale is quadratic in u+v+1. -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3
open scoped BigOperators

namespace ArrayChowla.Extract
open ArrayChowla.Reverse ArrayChowla.Law ArrayChowla.Sieve

variable {P J H R s K u v : ℕ} {B : ℤ → ℂ}

/-- The combinatorial constant in the fraction of repeated vertices. -/
def diagonalCost (s : ℕ) : ℕ := (2^s * (2^s*s)) * (s+1)^(s+1)

theorem diagonals_small (hk : diagonalCost s * 2^u < K) :
    ((diagonals s K).card : ℝ) / Nat.card (Reverse.Cube s K) < (2⁻¹:ℝ)^u := by
  have hK := Nat.zero_lt_of_lt hk
  have hp := card_cube_pos s hK
  have hm : (diagonals s K).card * K ≤ diagonalCost s * Nat.card (Reverse.Cube s K) := by
    calc
      _ ≤ 2^s * (2^s*s) * K^s * K := Nat.mul_le_mul_right K (card_diagonals_le s K)
      _ = 2^s * (2^s*s) * K^(s+1) := by rw [pow_succ, Nat.mul_assoc]
      _ ≤ 2^s * (2^s*s) * ((s+1)^(s+1) * Nat.card (Reverse.Cube s K)) :=
        Nat.mul_le_mul_left _ (card_cube_lower s hK)
      _ = _ := (Nat.mul_assoc _ _ _).symm
  calc
    _ ≤ (diagonalCost s : ℝ) / K := by
      rw [div_le_div_iff₀ hp (by positivity)]
      exact_mod_cast hm
    _ < _ := by
      rw [inv_pow, ← one_div, div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
      exact_mod_cast hk

def precision (u v : ℕ) := 2*u + v + 18

lemma precision_le (u v : ℕ) :
    (2⁻¹:ℝ)^precision u v ≤ ((2⁻¹:ℝ)^u)^2 / (2 * patternCost ((2:ℝ)^v+1)) := by
  have hv := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := v)
  have hc : 2 * patternCost ((2:ℝ)^v+1) ≤ 2^v * 2^18 := by
    unfold patternCost sampleCost
    linarith only [hv]
  have hh := patternCost_pos (show 0 < (2:ℝ)^v+1 by positivity)
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ (2⁻¹:ℝ)^precision u v * (2^v * 2^18) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := by
      rw [precision, mul_comm 2 u, pow_add, pow_add, pow_mul]
      simp only [inv_pow]
      field_simp

/-- With u and v allowed to grow independently, the precision is
linear and the normalization loss is polynomial in the sieve depth. -/
theorem calibrated_rows (hs : 0 < s) :
    ∃ C : ℕ, 0 < C ∧ ∀ {u v R K P J H : ℕ} {B : ℤ → ℂ},
      diagonalCost s * 2^u < K → C * (precision u v + 1) ≤ R →
      threshold (2^s) R ≤ P → 200^4 ≤ P → 200^4 ≤ J → 2*K*J ≤ H →
      (H:ℝ) ≤ 2^v * (J:ℝ) → Supported (P*H) B → (∀ x, ‖B x‖ ≤ 1) →
      2*(2⁻¹:ℝ)^u ≤ energy s K (P*H) (4*P*J*K) (primes P) (primes J) B →
      ((2⁻¹:ℝ)^precision u v / loss (2^s) R) ^ (2^(2^s)) <
        rows (2^s) (padded (P*H) J) (primes J) B := by
  obtain ⟨C,hC,he⟩ := calibrate_loss (by positivity : 0 < (2:ℕ)^s)
  refine ⟨C,hC,?_⟩
  intro u v R K P J H B hK hCR hP hp hj hH hA hsup hB hlarge
  have hR : 0 < R := lt_of_lt_of_le (by positivity) hCR
  have hl := loss_pos (2^s) hR
  have h := band_rows_lower hs (Nat.zero_lt_of_lt hK) hR hP hp hj hH (by positivity)
    hA hsup hB (by positivity : 0 < (2⁻¹:ℝ)^u)
    (fun hq => (he _ _ hCR hP hq 0 _).trans (precision_le u v))
    (diagonals_small hK) hlarge
  exact lt_of_le_of_lt (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right (precision_le u v) hl.le) _) h

end ArrayChowla.Extract
end
end

-- Chowla.Abelian.Test
/-! # Scalar polynomial tests on a block

The cutoff, period, and polynomial are attached to a single vertex.
The restriction to two dilates at any pair of offsets is again one
interval test with a product period.
-/

noncomputable section
noncomputable section
open Finset Polynomial
open scoped ComplexConjugate

namespace ArrayChowla.Abelian
open Sieve (ePhase ePhase_sub norm_ePhase)

/-- Every integer in a finite interval satisfying an order-convex
predicate belongs to one contiguous portion of the interval. -/
theorem clip (M : ℕ) (F : ℕ → Prop)
    (hc : ∀ x y z : ℕ, x ≤ y → y ≤ z → F x → F z → F y) :
    ∃ l r : ℕ, l ≤ r ∧ r ≤ M ∧ ∀ n : ℕ, n ∈ Ico l r ↔ n < M ∧ F n := by
  classical
  let S := (range M).filter F
  have he (n) : n ∈ S ↔ n < M ∧ F n := by simp [S]
  by_cases hn : S.Nonempty
  · let l := S.min' hn
    let u := S.max' hn
    have hl := S.min'_mem hn
    have hu := S.max'_mem hn
    have hle : l ≤ u := min'_le _ _ hu
    have hum : u < M := ((he _).mp hu).1
    refine ⟨l,u+1,by omega,by omega,?_⟩
    intro n
    constructor
    · intro h
      obtain ⟨h₁,h₂⟩ := mem_Ico.mp h
      exact ⟨by omega,hc l n u h₁ (by omega) ((he _).mp hl).2 ((he _).mp hu).2⟩
    · intro h
      have hh := (he _).mpr h
      exact mem_Ico.mpr ⟨min'_le _ _ hh,Nat.lt_succ_of_le (le_max' _ _ hh)⟩
  · refine ⟨0,0,le_rfl,Nat.zero_le _,fun n => ?_⟩
    rw [← he,not_nonempty_iff_eq_empty.mp hn]
    simp

/-- The affine restriction of a periodic word has the same period. -/
theorem periodic_affine {ψ : ℕ → ℂ} {d : ℕ} (hp : Function.Periodic ψ d) (a q : ℕ) :
    Function.Periodic (fun n => ψ (a+q*n)) d := by
  intro n
  change ψ (a+q*(n+d)) = _
  rw [Nat.mul_add,← Nat.add_assoc]
  exact hp.nsmul q (a+q*n)

theorem periodic_multiple {ψ : ℕ → ℂ} {d m : ℕ} (hp : Function.Periodic ψ d)
    (hd : d ∣ m) : Function.Periodic ψ m := by
  obtain ⟨n,rfl⟩ := hd
  rw [Nat.mul_comm]
  exact hp.nsmul n

theorem degree_affine {k : ℕ} {P : ℝ[X]} (hp : P.natDegree ≤ k) (q a : ℝ) :
    (P.comp (C q * X + C a)).natDegree ≤ k := by
  by_cases hq : q = 0
  · simp [hq]
  rw [natDegree_comp,natDegree_linear hq,mul_one]
  exact hp

/-- A scalar polynomial phase times a bounded periodic weight on an
arbitrary subinterval of the selected block. -/
structure Test (k h z : ℕ) (B : ℝ) (P : ℝ[X]) (f : ℕ → ℂ) : Prop where
  degree : P.natDegree ≤ k
  data : ∃ l r d : ℕ, z ≤ l ∧ l ≤ r ∧ r ≤ z+h ∧ 0 < d ∧ (d:ℝ) ≤ B ∧
    ∃ ψ : ℕ → ℂ, Function.Periodic ψ d ∧ (∀ n, ‖ψ n‖ ≤ 1) ∧
      ∀ n, f n = if n ∈ Ico l r then ψ n * ePhase (P.eval n) else 0

namespace Test

variable {k h z w : ℕ} {B : ℝ} {P R : ℝ[X]} {f g : ℕ → ℂ}

theorem mono (hf : Test k h z B P f) {B' : ℝ} (hB : B ≤ B') :
    Test k h z B' P f := by
  obtain ⟨l,r,d,hl,hr,ht,hd,hb,he⟩ := hf.data
  exact ⟨hf.degree,l,r,d,hl,hr,ht,hd,hb.trans hB,he⟩

theorem product (hf : Test k h z B P f) (hg : Test k h w B R g) (M a b p q : ℕ) :
    Test k M 0 (B^2) (P.comp (C (q:ℝ) * X + C (a:ℝ)) -
      R.comp (C (p:ℝ)*X + C (b:ℝ)))
      (fun n => if n < M then f (a+q*n) * conj (g (b+p*n)) else 0) := by
  obtain ⟨l,r,d,_,_,_,hd,hB,ψ,hper,hunit,he⟩ := hf.data
  obtain ⟨l',r',d',_,_,_,hd',hB',φ,hper',hunit',he'⟩ := hg.data
  let F (n : ℕ) := a+q*n ∈ Ico l r ∧ b+p*n ∈ Ico l' r'
  have hc (x y z : ℕ) (hx : x ≤ y) (hy : y ≤ z) (h₁ : F x) (h₂ : F z) : F y := by
    have h₃ := Nat.mul_le_mul_left q hx
    have h₄ := Nat.mul_le_mul_left q hy
    have h₅ := Nat.mul_le_mul_left p hx
    have h₆ := Nat.mul_le_mul_left p hy
    simp only [F,mem_Ico] at h₁ h₂ ⊢
    omega
  obtain ⟨u,v,hu,hv,huv⟩ := clip M F hc
  refine ⟨(natDegree_sub_le _ _).trans (max_le (degree_affine hf.degree _ _)
    (degree_affine hg.degree _ _)),u,v,d*d',Nat.zero_le _,hu,by omega,
    Nat.mul_pos hd hd',?_,fun n => ψ (a+q*n) * conj (φ (b+p*n)),?_,?_,?_⟩
  · rw [Nat.cast_mul,sq]
    exact mul_le_mul hB hB' (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hB)
  · have h₁ := periodic_multiple (periodic_affine hper a q) (dvd_mul_right d d')
    have h₂ := periodic_multiple (periodic_affine hper' b p) (dvd_mul_left d' d)
    exact fun n => congrArg₂ (· * ·) (h₁ n) (congrArg conj (h₂ n))
  · intro n
    rw [norm_mul,RCLike.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hunit _)).trans (hunit' _)
  · intro n
    rw [he,he']
    simp only [huv]
    by_cases hn : n < M
    · by_cases h₁ : a+q*n ∈ Ico l r
      · by_cases h₂ : b+p*n ∈ Ico l' r'
        · simp only [F,hn,h₁,h₂,and_self,ite_true,eval_sub,eval_comp,eval_add,
            eval_mul,eval_C,eval_X,ePhase_sub,map_mul,Nat.cast_add,Nat.cast_mul,
            starRingEnd_apply]
          rw [add_comm (a:ℝ),add_comm (b:ℝ)]
          ring
        · simp only [F,hn,h₂,and_false,ite_false,ite_true,map_zero,mul_zero]
      · simp only [F,hn,h₁,false_and,and_false,ite_false,ite_true,zero_mul]
    · simp [hn]

end Test
end ArrayChowla.Abelian
end
end

-- Chowla.Abelian.Leading
/-! # Inverse Weyl for the leading term against a periodic weight

Choosing one residue leaves an unweighted progression. Its step raises
the denominator by at most a fixed power of the original period.
-/

noncomputable section
noncomputable section
open Finset Polynomial OAI.Erdos3

namespace ArrayChowla.Abelian
open Sieve (ePhase norm_ePhase)
open Lift (Near)

variable {N k d : ℕ} {B : ℝ} {ψ : ℕ → ℂ} {P : ℝ[X]}

def phaseSum (P : ℝ[X]) (ψ : ℕ → ℂ) (N : ℕ) :=
  ∑ n ∈ range N, ψ n * ePhase (P.eval n)

/-- Only the inverse bias and the period enter the power saving. -/
structure Bias (P : ℝ[X]) (ψ : ℕ → ℂ) (N : ℕ) (B : ℝ) : Prop where
  unit : ∀ n, ‖ψ n‖ ≤ 1
  period : ∃ d : ℕ, 0 < d ∧ (d:ℝ) ≤ B ∧ Function.Periodic ψ d
  large : (N:ℝ) ≤ B * ‖phaseSum P ψ N‖

lemma phaseSum_le (h : ∀ n, ‖ψ n‖ ≤ 1) (P : ℝ[X]) (N : ℕ) : ‖phaseSum P ψ N‖ ≤ N :=
  norm_unit_sum (f := fun n => ψ n * ePhase (P.eval n))
    (fun i => by rw [norm_mul,norm_ePhase,mul_one]; exact h i) N

lemma progression_sum (P : ℝ[X]) (a d L : ℕ) :
    polynomialExponentialSum (P.comp (C (d:ℝ) * X + C (a:ℝ))) L =
      ∑ j ∈ range L, ePhase (P.eval (↑(a+d*j:ℕ))) := by
  unfold polynomialExponentialSum
  symm
  refine sum_bij (fun n _ => (n:ℤ)) ?_ ?_ ?_ ?_
  · intro n hn
    have := mem_range.mp hn
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  · intro _ _ _ _ he
    omega
  · intro n hn
    obtain ⟨hl,hh⟩ := mem_Ico.mp hn
    exact ⟨n.toNat,mem_range.mpr (by omega),Int.toNat_of_nonneg hl⟩
  · intro n _
    simp only [eval_comp,eval_add,eval_mul,eval_C,eval_X,Int.cast_natCast,Nat.cast_add,
      Nat.cast_mul,add_comm (a:ℝ),ePhase]

lemma constant_le_pow (hB : 2 ≤ B) (C : ℕ) : (C:ℝ) ≤ B^C :=
  (show (C:ℝ) ≤ 2^C by exact_mod_cast (@Nat.lt_two_pow_self C).le).trans
    (pow_le_pow_left₀ (by norm_num) hB C)

private lemma lead_plain (k : ℕ) :
    ∃ A : ℕ, 1 ≤ A ∧ ∀ (B : ℝ) (L : ℕ) (P : ℝ[X]), 2 ≤ B → B^A ≤ L →
      P.natDegree ≤ k+1 → (L:ℝ) ≤ B^2 * ‖polynomialExponentialSum P L‖ →
      ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ B^A ∧ Near ((q:ℝ) * P.coeff (k+1)) (B^A/(L:ℝ)^(k+1)) := by
  obtain ⟨C,r,hC,hr,hw⟩ := polynomial_weyl_inverse_power_bound k
  refine ⟨C+2*r,by omega,?_⟩
  intro B L P hB hL hp hs
  have hb : 0 < B := by linarith
  have hδ : 0 < (B^2)⁻¹ := by positivity
  have hδ₁ : (B^2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hl : 0 < L := Nat.cast_pos.mp ((by positivity : 0 < B^(C+2*r)).trans_le hL)
  have hm : (C:ℝ) / ((B^2)⁻¹)^r ≤ B^(C+2*r) := by
    rw [inv_pow,div_inv_eq_mul,pow_add,pow_mul]
    exact mul_le_mul_of_nonneg_right (constant_le_pow hB C) (by positivity)
  have h₁ : (C:ℝ) ≤ ((B^2)⁻¹)^r * L := by
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity)).mp (hm.trans hL)
  have h₂ : (B^2)⁻¹ * L ≤ ‖polynomialExponentialSum P L‖ := by
    rw [← div_eq_inv_mul]
    exact (div_le_iff₀' (by positivity)).mpr hs
  obtain ⟨q,hq,hq',a,ha⟩ := hw P L _ hp hl hδ hδ₁ h₁ h₂
  refine ⟨q,hq,hq'.trans hm,a,ha.trans ?_⟩
  rw [← div_div]
  exact div_le_div_of_nonneg_right hm (by positivity)

lemma leading (k : ℕ) :
    ∃ A : ℕ, 1 ≤ A ∧ ∀ {B : ℝ} {N : ℕ} {P : ℝ[X]} {ψ : ℕ → ℂ},
      2 ≤ B → B^A ≤ N → P.natDegree ≤ k+1 → Bias P ψ N B →
      ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ B^A ∧ Near ((q:ℝ) * P.coeff (k+1)) (B^A/(N:ℝ)^(k+1)) := by
  obtain ⟨A,hA,hw⟩ := lead_plain k
  refine ⟨A+2*(k+1),by omega,?_⟩
  intro B N P ψ hB hN hp hs
  have hb : 0 < B := by linarith
  have hb' : 1 ≤ B := by linarith
  obtain ⟨d,hd,hdB,hper⟩ := hs.period
  obtain ⟨a,_,L,_,hL,hg⟩ := large_class hd hdB hper hs.unit
    (fun n => (norm_ePhase (P.eval n)).le) hs.large
  have hm : B^A ≤ L := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < B^2)
    rw [← pow_add]
    exact (pow_le_pow_right₀ hb' (by omega : 2+A ≤ A+2*(k+1))).trans (hN.trans hL)
  rw [← progression_sum] at hg
  obtain ⟨q,hq,hqB,v,hv⟩ := hw B L _ hB hm (degree_affine hp _ _) hg
  rw [affine_comp_top_coeff P hp _ _ (by positivity)] at hv
  refine ⟨q*d^(k+1),by positivity,?_,v,?_⟩
  · rw [Nat.cast_mul,Nat.cast_pow,pow_add B A (2*(k+1))]
    exact mul_le_mul hqB ((pow_le_pow_left₀ (Nat.cast_nonneg _) hdB _).trans
      (pow_le_pow_right₀ hb' (by omega))) (by positivity) (by positivity)
  · rw [Nat.cast_mul,Nat.cast_pow,mul_right_comm, mul_assoc]
    have hn : 0 < (N:ℝ) := (by positivity : 0 < B^(A+2*(k+1))).trans_le hN
    have hl : 0 < (L:ℝ) := (by positivity : 0 < B^A).trans_le hm
    refine hv.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ B^A * (B^2*L)^(k+1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn.le hL _) (by positivity)
      _ = _ := by rw [mul_pow,← pow_mul,← mul_assoc,← pow_add]

end ArrayChowla.Abelian
end
end

-- Chowla.Abelian.Phase
/-! # Periodic and smooth factors of real polynomial phases -/

noncomputable section
noncomputable section
open Finset Polynomial OAI.Erdos3

namespace ArrayChowla.Abelian
open Sieve (ePhase norm_ePhase)

theorem phase_add (x y : ℝ) : ePhase (x+y) = ePhase x * ePhase y := by
  rw [ePhase,AddCircle.coe_add,CircleFourier.character_add]
  rfl

theorem phase_int (n : ℤ) : ePhase (n:ℝ) = 1 := by
  have he : ((n:ℝ):UnitAddCircle) = 0 := (AddCircle.coe_eq_zero_iff _).mpr
    ⟨n,by simp [zsmul_eq_mul]⟩
  rw [ePhase,he]
  simp

theorem phase_lip (x y : ℝ) : ‖ePhase x - ePhase y‖ ≤ 8 * |x-y| := by
  have h := CircleFourier.character_lipschitz.dist_le_mul (x:UnitAddCircle) (y:UnitAddCircle)
  rw [dist_eq_norm,dist_eq_norm,← AddCircle.coe_sub,UnitAddCircle.norm_eq,
    CircleFourier.coe_characterLipConstant] at h
  refine h.trans (mul_le_mul ?_ ?_ (abs_nonneg _) (by norm_num))
  · linarith [Real.pi_lt_four]
  · simpa using round_le (x-y) 0

/-- An integer polynomial divided by b gives a phase of period b. -/
theorem periodic_rational (R : ℤ[X]) {b : ℕ} (hb : 0 < b) :
    Function.Periodic
      (fun n : ℕ => ePhase ((R.map (Int.castRingHom ℝ)).eval (n:ℝ) / b)) b := by
  intro n
  have hd : (b:ℤ) ∣ R.eval ((n:ℤ)+b) - R.eval (n:ℤ) := by
    simpa only [add_sub_cancel_left] using sub_dvd_eval_sub ((n:ℤ)+b) (n:ℤ) R
  obtain ⟨a,ha⟩ := hd
  have he (m : ℕ) : (R.map (Int.castRingHom ℝ)).eval (m:ℝ) = ((R.eval (m:ℤ):ℤ):ℝ) := by
    simp
  have he' : ((R.eval ((n+b:ℕ):ℤ):ℤ):ℝ) / b = ((R.eval (n:ℤ):ℤ):ℝ) / b + a := by
    have h' := congrArg (fun i : ℤ => (i:ℝ)) ha
    push_cast at h' ⊢
    have hp : (b:ℝ) ≠ 0 := by positivity
    field_simp
    linarith
  simp only [he,he',phase_add,phase_int,mul_one]

theorem periodic_monomial (a : ℤ) (k : ℕ) {b : ℕ} (hb : 0 < b) :
    Function.Periodic (fun n : ℕ => ePhase (a / (b:ℝ) * (n:ℝ)^k)) b := by
  have h := periodic_rational (C a*X^k) hb
  simpa only [Polynomial.map_mul,map_C,Polynomial.map_pow,map_X,eval_mul,eval_C,
    eval_pow,eval_X,Int.coe_castRingHom,div_mul_eq_mul_div] using h

theorem variation_monomial (γ : ℝ) (k N : ℕ) :
    ∑ i ∈ range N, ‖ePhase (γ*((i+1:ℕ):ℝ)^k) - ePhase (γ*(i:ℝ)^k)‖ ≤
      8 * |γ| * (N:ℝ)^k := by
  calc
    _ ≤ ∑ i ∈ range N, 8 * |γ| * (((i+1:ℕ):ℝ)^k - (i:ℝ)^k) := by
      refine sum_le_sum fun i _ => (phase_lip _ _).trans ?_
      rw [← mul_sub,abs_mul,abs_of_nonneg (sub_nonneg.mpr
        (pow_le_pow_left₀ (Nat.cast_nonneg i) (Nat.cast_le.mpr (Nat.le_succ i)) k)),
        mul_assoc]
    _ = 8 * |γ| * ((N:ℝ)^k - ((0:ℕ):ℝ)^k) := by
      rw [← mul_sum,sum_range_sub (fun i => (i:ℝ)^k)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)

theorem log_phase (T : ℝ) {n : ℕ} (hn : 0 < n) :
    ePhase (T * Real.log n) = (n:ℂ)^(((2*Real.pi*T:ℝ):ℂ)*Complex.I) := by
  have h₀ : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [ePhase,CircleFourier.character_coe_exp,Complex.cpow_def_of_ne_zero h₀]
  have hlog : Complex.log (n:ℂ) = ((Real.log n:ℝ):ℂ) := by
    simp
  rw [hlog]
  congr 1
  push_cast
  ring

end ArrayChowla.Abelian
end
end

-- Chowla.Abelian.Weyl
/-! # Removing a leading monomial

The rational part goes into the periodic multiplier. The remaining
small coefficient gives bounded variation, so an initial segment retains the
correlation. All lower coefficients stay in the same coordinates.
-/

noncomputable section
noncomputable section
open Finset Polynomial

namespace ArrayChowla.Abelian
open Sieve (ePhase norm_ePhase)
open Lift (Near)

variable {N k A q : ℕ} {B : ℝ} {ψ : ℕ → ℂ} {P : ℝ[X]}

lemma erase_degree (hp : P.natDegree ≤ k+1) : Polynomial.natDegree (P.erase (k+1)) ≤ k := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  by_cases he : i = k+1
  · simp [he]
  rw [coeff_erase, ite_eq_right he]
  exact coeff_eq_zero_of_natDegree_lt (by omega)

lemma descent_cost (hB : 2 ≤ B) (A : ℕ) :
    B * (1+8*B^A) ≤ B^(A+5) := by
  have hb : 1 ≤ B := by linarith
  have hc : 16 ≤ B^4 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hB 4
    norm_num at hh
    exact hh
  calc
    _ ≤ B * (16*B^A) := mul_le_mul_of_nonneg_left (by linarith [one_le_pow₀ hb (n := A)])
      (zero_le_one.trans hb)
    _ ≤ B * (B^4*B^A) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hc (by positivity)) (zero_le_one.trans hb)
    _ = _ := by rw [pow_add]; ring

lemma descent (hB : 2 ≤ B) (hN : 0 < (N:ℝ)) (hs : Bias P ψ N B)
    (hq : 0 < q) (hqB : (q:ℝ) ≤ B^A)
    (htop : Near ((q:ℝ)*P.coeff k) (B^A/(N:ℝ)^k)) :
    ∃ m ≤ N, ∃ φ : ℕ → ℂ, (N:ℝ) ≤ B^(A+5)*m ∧
      Bias (P.erase k) φ m (B^(A+5)) := by
  have hb : 0 < B := by linarith
  have hb' : 1 ≤ B := by linarith
  have hqp : 0 < (q:ℝ) := by exact_mod_cast hq
  obtain ⟨a,ha⟩ := htop
  let γ := P.coeff k - (a:ℝ)/q
  have hγ : |γ| * (N:ℝ)^k ≤ B^A := by
    have he : (q:ℝ) * γ = (q:ℝ)*P.coeff k - a := by
      unfold γ
      field_simp
    have h₁ := (le_div_iff₀ (by positivity : 0 < (N:ℝ)^k)).mp ha
    rw [← he,abs_mul,abs_of_pos hqp,mul_assoc] at h₁
    exact (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hq : (1:ℝ) ≤ q)).trans h₁
  let φ (n : ℕ) := ψ n * ePhase ((a:ℝ)/q * (n:ℝ)^k)
  have hu (n : ℕ) : ‖φ n‖ ≤ 1 := by
    unfold φ
    rw [norm_mul,norm_ePhase,mul_one]
    exact hs.unit n
  have hper : ∃ e : ℕ, 0 < e ∧ (e:ℝ) ≤ B^(A+5) ∧ Function.Periodic φ e := by
    obtain ⟨d,hd,hdB,hper⟩ := hs.period
    refine ⟨q*d,Nat.mul_pos hq hd,?_,?_⟩
    · rw [Nat.cast_mul]
      exact (mul_le_mul hqB hdB (Nat.cast_nonneg _) (by positivity)).trans
        ((pow_succ B A).symm.trans_le (pow_le_pow_right₀ hb' (by omega)))
    · exact (periodic_multiple hper (dvd_mul_left d q)).mul
        (periodic_multiple (periodic_monomial a k hq) (dvd_mul_right q d))
  let v (n : ℕ) := ePhase (γ*(n:ℝ)^k)
  let u (n : ℕ) := φ n * ePhase (Polynomial.eval (n:ℝ) (P.erase k))
  have heq : phaseSum P ψ N = ∑ n ∈ range N, v n * u n := by
    refine sum_congr rfl fun n _ => ?_
    have hpoly := congrArg (fun R : ℝ[X] => R.eval (n:ℝ)) (monomial_add_erase P k)
    simp only [eval_add,eval_monomial] at hpoly
    have he : P.eval (n:ℝ) = γ*(n:ℝ)^k + (a:ℝ)/q * (n:ℝ)^k + Polynomial.eval (n:ℝ) (P.erase k) := by
      unfold γ
      linarith
    simp only [he,v,u,φ,phase_add]
    ring
  have hV : ∑ i ∈ range N, ‖v (i+1) - v i‖ ≤ 8 * B^A := by
    refine (variation_monomial γ k N).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hγ (by norm_num)
  obtain ⟨m,hm,hcomp⟩ := prefix_of_variation u v N (fun _ => (norm_ePhase _).le) hV
  rw [← heq] at hcomp
  have hl : (N:ℝ) ≤ B^(A+5) * ‖phaseSum (P.erase k) φ m‖ := by
    refine hs.large.trans ((mul_le_mul_of_nonneg_left hcomp hb.le).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (descent_cost hB A) (norm_nonneg _)
  exact ⟨m,hm,φ,hl.trans (mul_le_mul_of_nonneg_left (phaseSum_le hu _ m) (by positivity)),
    hu,hper,(Nat.cast_le.mpr hm).trans hl⟩

lemma rescale {B M N x : ℝ} {a b i K q r d : ℕ}
    (hB : 1 ≤ B) (hM : 0 < M) (hN : 0 < N) (hMN : N ≤ B^r * M)
    (hd : (d:ℝ) ≤ B^b) (hK : b+a+r*i ≤ K)
    (he : Near ((q:ℝ)*x) (B^a/M^i)) :
    Near (((d*q:ℕ):ℝ)*x) (B^K/N^i) := by
  have hp : 0 < B := zero_lt_one.trans_le hB
  rw [Nat.cast_mul,mul_assoc]
  refine (he.nat_mul d).mono ?_
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ B^b * B^a * (B^r*M)^i := mul_le_mul
      (mul_le_mul_of_nonneg_right hd (by positivity))
      (pow_le_pow_left₀ hN.le hMN _) (by positivity) (by positivity)
    _ = B^(b+a+r*i) * M^i := by rw [mul_pow,← pow_mul,← mul_assoc,← pow_add,← pow_add]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB hK) (by positivity)

/-- A power bound depending on the degree alone. -/
theorem inverse_weyl (k : ℕ) :
    ∃ A : ℕ, 1 ≤ A ∧ ∀ {B : ℝ} {N : ℕ} {P : ℝ[X]} {ψ : ℕ → ℂ},
      2 ≤ B → B^A ≤ N → P.natDegree ≤ k → Bias P ψ N B →
      ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ B^A ∧ ∀ i : ℕ, 0 < i → i ≤ k →
        Near ((q:ℝ)*P.coeff i) (B^A/(N:ℝ)^i) := by
  induction k with
  | zero =>
    refine ⟨1,le_rfl,?_⟩
    intro B N P ψ hB _ _ _
    exact ⟨1,by decide,by simp; linarith,fun _ h₁ h₂ => False.elim (by omega)⟩
  | succ k ih =>
    obtain ⟨S,hS,hw⟩ := ih
    obtain ⟨A,hA,h₁⟩ := leading k
    let r := A+5
    let K := A+r*S+r*(k+1)
    have h₁K : A+r*S ≤ K := Nat.le_add_right _ _
    have h₂K : r+r*S ≤ K := by
      have h := Nat.le_mul_of_pos_right r (by omega : 0 < k+1)
      unfold K
      omega
    refine ⟨K,by omega,?_⟩
    intro B N P ψ hB hN hp hs
    have hB' : 1 ≤ B := by linarith
    have hb : 0 < B := by linarith
    have hn : 0 < (N:ℝ) := (by positivity : 0 < B^K).trans_le hN
    obtain ⟨q,hq,hqB,hqtop⟩ := h₁ hB
      ((pow_le_pow_right₀ hB' (by omega : A ≤ K)).trans hN) hp hs
    obtain ⟨m,_,φ,hm,hs'⟩ := descent hB hn hs hq hqB hqtop
    have hB₂ : 2 ≤ B^r := hB.trans (le_self_pow₀ hB' (by unfold r;omega))
    have hms : (B^r)^S ≤ m := by
      apply le_of_mul_le_mul_left _ (by positivity : 0 < B^r)
      rw [← pow_mul,← pow_add]
      exact (pow_le_pow_right₀ hB' h₂K).trans (hN.trans hm)
    have hm' : 0 < (m:ℝ) := (by positivity : 0 < (B^r)^S).trans_le hms
    obtain ⟨d,hd,hdB,hdall⟩ := hw hB₂ hms (erase_degree hp) hs'
    rw [← pow_mul] at hdB
    refine ⟨q*d,Nat.mul_pos hq hd,?_,?_⟩
    · rw [Nat.cast_mul]
      exact (mul_le_mul hqB hdB (Nat.cast_nonneg _) (by positivity)).trans
        ((pow_add B A (r*S)).symm.trans_le (pow_le_pow_right₀ hB' h₁K))
    · intro i hi hi'
      rcases hi'.eq_or_lt with rfl | hlt
      · rw [Nat.mul_comm q d]
        exact rescale (r := 0) hB' hn hn (by simp) hdB (by omega) hqtop
      · have he := hdall i hi (by omega)
        rw [coeff_erase, ite_eq_right hlt.ne,← pow_mul] at he
        exact rescale (r := r) hB' hm' hn hm hqB
          (Nat.add_le_add_left (Nat.mul_le_mul_left r hi') _) he

end ArrayChowla.Abelian
end
end

-- Chowla.MarkedGraph.Polynomial
/-! # Cyclic detection of polynomial phases -/

noncomputable section
open Finset
open scoped ComplexConjugate
noncomputable section
namespace ArrayChowla.MarkedGraph
open ArrayChowla.Sieve OAI.Erdos3 Polynomial Real
open scoped BigOperators

variable {N a b j : ℕ} [NeZero N]

private def cutInput (f : ZMod N → ℂ) (a b : ℕ) : ZMod N → ℂ :=
  fun z => f z * finiteIndicator (cyclicInterval (a : ZMod N) (b-a)) z

private lemma outside (f : ZMod N → ℂ) (z : ZMod N)
    (hab : a ≤ b) (hb : b ≤ N) (hz : ¬ (a ≤ z.val ∧ z.val < b)) :
    cutInput f a b z = 0 := by
  simp [cutInput,finiteIndicator,mem_cyclicInterval_representatives a b hab hb,hz]

/-- On an interval shorter than half the period or on a single point,
a translation turns the polynomial into one on an initial segment. -/
private lemma polynomial_cut_gowers (f : ZMod N → ℂ)
    (hab : a ≤ b) (hb : b ≤ N) (hw : 2*(b-a) ≤ N ∨ b ≤ a+1)
    (F : Polynomial ℝ) (hf : F.natDegree ≤ j) :
    gowersNorm (j+1) (fun x => ePhase (F.eval x.val) * cutInput f a b x) =
      gowersNorm (j+1) (cutInput f a b) := by
  rcases hw with hw | hw
  · let g (x : ZMod N) := cutInput f a b (a+x)
    have hg (x : ZMod N) (hx : b-a ≤ x.val) : g x = 0 := by
      have hn : (a:ZMod N)+x ∉ cyclicInterval (a:ZMod N) (b-a) := by
        intro he
        obtain ⟨k,hk,hke⟩ := mem_image.mp he
        have hkn := mem_range.mp hk
        have heq : (k:ZMod N) = x := add_left_cancel hke
        rw [← heq, ZMod.val_natCast_of_lt (by omega : k < N)] at hx
        omega
      simp [g,cutInput,finiteIndicator,hn]
    have he : (fun x : ZMod N => ePhase (F.eval ((a:ZMod N)+x).val) * g x) =
        (fun x => ePhase ((taylor (a:ℝ) F).eval x.val) * g x) := by
      funext x
      rcases lt_or_ge x.val (b-a) with hx|hx
      · have ha : ((a:ZMod N)+x).val = a+x.val := by
          rw [ZMod.val_add, ZMod.val_natCast_of_lt (by omega : a<N), Nat.mod_eq_of_lt (by omega)]
        rw [ha, taylor_eval,Nat.cast_add,add_comm (a:ℝ)]
      · rw [hg x hx,mul_zero,mul_zero]
    rw [← gowersNorm_translate _ _ (a:ZMod N)]
    change gowersNorm (j+1) (fun x => ePhase (F.eval ((a:ZMod N)+x).val) * g x) = _
    rw [he,gowersNorm_polynomial hw _ ((natDegree_taylor F (a:ℝ)).le.trans hf) g hg]
    exact gowersNorm_translate _ (cutInput f a b) a
  · have he : (fun x => ePhase (F.eval x.val) * cutInput f a b x) =
        (fun x => ePhase (F.eval a) * cutInput f a b x) := by
      funext x
      by_cases hx : a ≤ x.val ∧ x.val < b
      · rw [show x.val = a by omega]
      · rw [outside f x hab hb hx,mul_zero,mul_zero]
    rw [he,gowersNorm_const_mul,norm_ePhase,one_mul]

private lemma norm_cut (f : ZMod N → ℂ)
    (hab : a ≤ b) (hb : b ≤ N) (hw : 2*(b-a) ≤ N ∨ b ≤ a+1)
    (F : Polynomial ℝ) (hf : F.natDegree ≤ j) :
    ‖finiteCorrelation univ (cutInput f a b) (fun x => ePhase (F.eval x.val))‖ ≤
      gowersNorm (j+1) (cutInput f a b) := by
  have hs := norm_expect_le_gowersNorm j
    (fun x : ZMod N => ePhase ((-F).eval x.val) * cutInput f a b x)
  rw [polynomial_cut_gowers f hab hb hw _ (by simpa using hf)] at hs
  refine le_trans (le_of_eq (congrArg norm (expect_congr rfl fun x _ => ?_))) hs
  rw [eval_neg,← zero_sub,ePhase_sub,ePhase_zero,one_mul,mul_comm]

private lemma decompose (f : ZMod N → ℂ) (u : ZMod N → ℂ) :
    finiteCorrelation univ f u =
      finiteCorrelation univ (cutInput f 0 (N/2)) u +
      finiteCorrelation univ (cutInput f (N/2) (2*(N/2))) u +
      finiteCorrelation univ (cutInput f (2*(N/2)) N) u := by
  have h₁ : N/2 ≤ 2*(N/2) := by omega
  have h₂ : 2*(N/2) ≤ N := by omega
  have h₃ : N/2 ≤ N := h₁.trans h₂
  unfold finiteCorrelation
  simp only [← Finset.expect_add_distrib]
  apply expect_congr rfl
  intro x _
  rw [← add_mul,← add_mul]
  congr 1
  simp only [cutInput, finiteIndicator,mem_cyclicInterval_representatives _ _ (Nat.zero_le _) h₃,
    mem_cyclicInterval_representatives _ _ h₁ h₂,
    mem_cyclicInterval_representatives _ _ h₂ le_rfl]
  have := ZMod.val_lt x
  split_ifs <;> first | omega | ring

/-- Taking one of three intervals preserves a fixed fraction of any
global correlation. The third piece contains at most one point. -/
private lemma polynomial_detect (s : ℕ) (F : Polynomial ℝ) (hf : F.natDegree ≤ s+1)
    (f : ZMod N → ℂ) (hunit : ∀ x, ‖f x‖ ≤ 1)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hc : 3*η ≤ ‖finiteCorrelation univ f (fun x => ePhase (F.eval x.val))‖) :
    (η / 2) ^ (2 ^ (s + 2) + 1) / 4 ≤ gowersNorm (s+2) f := by
  by_contra! h
  let u (x : ZMod N) := ePhase (F.eval x.val)
  have hs (a b : ℕ) (hab : a ≤ b) (hb : b ≤ N) (hw : 2*(b-a) ≤ N ∨ b ≤ a+1) :
      ‖finiteCorrelation univ (cutInput f a b) u‖ < η := by
    by_contra! ht
    have hcut := ht.trans (norm_cut f hab hb hw F hf)
    exact h.not_ge (gowersNorm_transfer_cyclicInterval s f hunit (a:ZMod N) (b-a) hη hη1 hcut)
  change 3*η ≤ ‖finiteCorrelation univ f u‖ at hc
  rw [decompose f u] at hc
  have h₁ := hs 0 (N/2) (Nat.zero_le _) (by omega) (Or.inl (by omega))
  have h₂ := hs (N/2) (2*(N/2)) (by omega) (by omega) (Or.inl (by omega))
  have h₃ := hs (2*(N/2)) N (by omega) le_rfl (Or.inr (by omega))
  exact (hc.trans_lt ((norm_add_le _ _).trans_lt (add_lt_add
    ((norm_add_le _ _).trans_lt (add_lt_add h₁ h₂)) h₃))).not_ge (by linarith)

/-- The cyclic witness uses the same detector budget as the nilpotent
case. Coefficients need not be rational with denominator dividing N. -/
theorem exists_cyclic_poly (d : ℕ) (hd : 1 ≤ d) :
    ∃ c : ℕ, 2 ≤ c ∧ ∀ p : ℝ, 0 ≤ p → ∀ F : Polynomial ℝ, F.natDegree ≤ d →
      Direct.CyclicWitness d c p (fun n : ℤ => ePhase (F.eval n)) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  obtain ⟨c,hc,hbound⟩ := exists_cyclicDetectionBudget_bound s 1
  refine ⟨c,hc,?_⟩
  intro p hp F hf N _ f hunit hcor
  refine (Real.exp_le_exp.mpr (neg_le_neg (hbound (p+8) (by positivity)))).trans
    ((cyclic_transfer_exponential s 1 (p+8)).trans ?_)
  have hlow : p+8+8 ≤ cyclicCutoffBudget s 1 (p+8) := by
    unfold cyclicCutoffBudget
    rw [pow_one]
    have h₁ : (1:ℝ) ≤ ((2^(s+2) : ℕ):ℝ) := by exact_mod_cast Nat.one_le_two_pow
    exact le_trans (le_add_of_nonneg_right (Nat.cast_nonneg (α:=ℝ) 1))
      ((le_mul_of_one_le_left (by positivity) h₁).trans (le_add_of_nonneg_left (by positivity)))
  apply polynomial_detect s F hf f hunit (Real.exp_pos _)
    (Real.exp_le_one_iff.mpr (by linarith only [hlow,hp]))
  simp only [Int.cast_natCast] at hcor
  have he := (Real.exp_le_exp.mpr (show -cyclicCutoffBudget s 1 (p+8) ≤ -(p+8)-8 by
    linarith only [hlow])).trans (exp_sub_eight_le_eighth_exp (-(p+8)))
  linarith only [he,hcor,Real.exp_pos (-(p+8))]

end ArrayChowla.MarkedGraph
end
end
