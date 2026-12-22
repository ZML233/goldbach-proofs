import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A022LinearForms
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A037Raising
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A038Levels
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A039Gram
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A040LocalSieve

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- Chowla.Waves.Prefix
/-! # Marked signals at the detection scale -/

-- A different signal can be used at each outer scale. A global instance
-- would identify those choices and make uniformity impossible to state.
noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
open scoped Classical ComplexConjugate BigOperators
namespace ArrayChowla.Wave
open Levels Levels.Harmonic Raise


open Law

/-- The arithmetic weight used at the detection scale. -/
def weighted {rowTag : ℕ} [σ₀ : Signal rowTag] (P : ℕ) : Word := fun n => ↑(markMean P 0 n) * signalAt n

end ArrayChowla.Wave
end
end

-- Chowla.Waves.Energy
/-! # Controlling the weighted pairing by the unweighted energy -/

-- A different signal can be used at each outer scale. A global instance
-- would identify those choices and make uniformity impossible to state.
noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
open scoped Classical ComplexConjugate BigOperators
namespace ArrayChowla.Wave
open Levels Levels.Harmonic Raise


open Law Band Ladder

variable {H : ℕ} {S : Finset ℕ} {a : Word}

theorem primes_prime (p : ℕ) (hp : p ∈ primes H) : p.Prime := (mem_primes.mp hp).2

theorem divisor_mass (hs : Window S 256) (H : ℕ) :
    ∑ n ∈ S, markMean H 0 n / (n:ℝ) ≤ 9 := by
  simp only [markMean, expect_eq_sum_div_card]
  by_cases h : (primes H).Nonempty
  · have hc : 0 < ((primes H).card:ℝ) := by exact_mod_cast h.card_pos
    simp_rw [div_right_comm _ ((primes H).card:ℝ), ← sum_div]
    rw [div_le_iff₀ hc]
    simp_rw [sum_div]
    rw [sum_comm]
    refine (sum_le_sum (g := fun _ => (9:ℝ)) fun p hp => ?_).trans (by simp [mul_comm])
    have h₀ := (primes_prime _ hp).pos
    have hp' : 0 < (p:ℝ) := by exact_mod_cast h₀
    have h₁ := mul_le_mul_of_nonneg_left (window_multiples (j:=8) hs h₀) hp'.le
    rw [mul_div_cancel₀ _ hp'.ne',mul_sum] at h₁
    norm_num at h₁
    simpa [Erase.mark, ← mul_div_assoc, mul_ite] using h₁
  · simp [not_nonempty_iff_eq_empty.mp h]


theorem mark_mean_le (h : (primes H).Nonempty) (n : ℕ) :
    markMean H 0 n ≤ 2 * mark (primes H) n := by
  have hc : 0 < ((primes H).card:ℝ) := by exact_mod_cast h.card_pos
  have hm := mass_pos primes_prime h
  have h₀ : (H:ℝ) * mass (primes H) ≤ (primes H).card := by
    rw [mass, mul_sum]
    refine (sum_le_sum (g := fun _ => (1:ℝ)) fun p hp => ?_).trans (by simp)
    have hp' : 0 < (p:ℝ) := by exact_mod_cast (primes_prime _ hp).pos
    rw [← mul_div_assoc,mul_one,div_le_one hp']
    exact_mod_cast (mem_primes.mp hp).1.1
  rw [markMean, expect_eq_sum_div_card, mark, div_le_iff₀ hc,
    ← mul_assoc, mul_sum, sum_mul]
  refine sum_le_sum fun p hp => ?_
  by_cases hd : p ∣ n
  · rw [Erase.mark, ite_eq_left hd, ite_eq_left hd, mul_one]
    have hu : (p:ℝ) ≤ 2 * H := by exact_mod_cast (mem_primes.mp hp).1.2.le
    refine hu.trans ?_
    field_simp
    linarith
  simp [Erase.mark,hd]


/-- The nonnegative weight has uniformly bounded first moment. -/
theorem weighted_cs {rowTag : ℕ} [σ₀ : Signal rowTag] (hs : Window S 256) (ha : ∀ n, n ∉ S → a n = 0) (H : ℕ) :
    ‖ip (weighted H) a‖^2 ≤
      9 * ∑ n ∈ S, markMean H 0 n * ‖a n‖^2 / (n:ℝ) := by
  have he : ip (weighted H) a = ∑ n ∈ S, (weighted H) n * conj (a n) / (n:ℂ) :=
    tsum_eq_sum fun n hn => by simp [ha n hn]
  rw [he]
  have hn (n) : 0 ≤ markMean H 0 n := markMean_nonneg _ _ _
  have hp n : 0 ≤ markMean H 0 n * ‖a n‖^2 / (n:ℝ) :=
    div_nonneg (mul_nonneg (hn n) (sq_nonneg _)) (Nat.cast_nonneg _)
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  refine (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S
    (fun n _ => div_nonneg (hn n) (Nat.cast_nonneg n))
    (fun n _ => hp n) ?_).trans
    (mul_le_mul_of_nonneg_right (divisor_mass hs H) (sum_nonneg (fun n _ => hp n)))
  intro n _
  rw [norm_div,norm_mul,Complex.norm_natCast,Complex.norm_conj,weighted,
    norm_mul, Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hn n)]
  have h := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (signalAt_bound n) (hn n)) (norm_nonneg (a n))
  refine (pow_le_pow_left₀ (by have := hn n; positivity)
    (div_le_div_of_nonneg_right h (Nat.cast_nonneg n)) 2).trans (le_of_eq ?_)
  ring


def primeError (H : ℕ) : Word := fun n => (Gram.gap (primes H) n : ℂ)

theorem energy_change (ha : ∀ n, n ∉ S → a n = 0) (H : ℕ) :
    ∑ n ∈ S, mark (primes H) n * ‖a n‖^2 / (n:ℝ) =
      size a ^ 2 + (ip (primeError H) (Gram.product a a)).re := by
  rw [size_eq_sum ha, ip, tsum_eq_sum (s := S) (fun n hn => by
    simp [Gram.product,ha n hn]),Complex.re_sum, ← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  rw [term,← Complex.normSq_apply,Complex.normSq_eq_norm_sq,Gram.product,
    Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.conj_ofReal,primeError,
    ← Complex.ofReal_mul,← Complex.ofReal_natCast,← Complex.ofReal_div,Complex.ofReal_re]
  unfold Gram.gap
  ring


theorem weighted_norm {rowTag : ℕ} [σ₀ : Signal rowTag] {δ : ℝ} (hd : 0 < δ)
    (hs : Supported a 256) (hp : (primes H).Nonempty)
    (hsmall : ‖ip (primeError H) (Gram.product a a)‖ ≤ (δ/200)^2) :
    (ip (weighted H) a).re ≤ 10 * size a + δ/24 := by
  obtain ⟨s,h,ha⟩ := hs
  have hn := weighted_cs h ha H
  have hu : (∑ n ∈ s, markMean H 0 n * ‖a n‖^2 / (n:ℝ)) ≤
      2 * (∑ n ∈ s, mark (primes H) n * ‖a n‖^2 / (n:ℝ)) := by
    rw [mul_sum]
    refine sum_le_sum fun n _ => ?_
    rw [← mul_div_assoc,← mul_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mark_mean_le hp n) (sq_nonneg _)) (Nat.cast_nonneg _)
  rw [energy_change ha] at hu
  have h₁ := (Complex.re_le_norm _).trans hsmall
  refine (Complex.re_le_norm _).trans ?_
  have h₂ := size_nonneg a
  nlinarith only [hn,hu,h₁,h₂,hd,mul_nonneg hd.le h₂,sq_nonneg (size a)]

end ArrayChowla.Wave
end
end

-- Chowla.Waves.Across
/-! # A real observation on all comparable dyadic windows -/
noncomputable section
open Filter Finset
namespace ArrayChowla
namespace Law.Cut

/-- The array at a scale, equipped with the sign action at positive integers. -/
abbrev sig (u : Cut) (N : ℕ) : Signal 0 where
  value := fun n => u.y N n
  phase := fun p => if p = 0 then 1 else ↑(L p)
  bound n := by simpa using u.unit N n
  unit p := by
    split
    · simp
    next h => simpa using abs_L_eq (Nat.pos_of_ne_zero h)

theorem at_pos (u : Cut) (N : ℕ) {n : ℕ} (hn : 0 < n) :
    @signalAt _ (u.sig N) n = ↑(u.y N n) := by
  change (if n = 0 then (0:ℂ) else ↑(u.y N n)) = _
  rw [ite_eq_right hn.ne']

theorem finite_acts (u : Cut) (H : ℕ) :
    ∀ᶠ N in atTop, ∀ p : ℕ, p.Prime → p ≤ H → ∀ n,
      @signalAt _ (u.sig N) (p*n) = @rot _ (u.sig N) p * @signalAt _ (u.sig N) n := by
  have h : ∀ᶠ N in atTop, ∀ p ∈ Icc 1 H, ∀ n, u.y N (p*n) = L p * u.y N n :=
    (Icc 1 H).eventually_all.mpr fun p hp => u.scale p (mem_Icc.mp hp).1
  filter_upwards [h] with N he p hp hh n
  by_cases hn : n = 0
  · simp [hn,signalAt]
  rw [u.at_pos N (Nat.mul_pos hp.pos (Nat.pos_of_ne_zero hn)), u.at_pos N (Nat.pos_of_ne_zero hn),
    he p (mem_Icc.mpr ⟨hp.pos,hh⟩) n]
  change _ = (if p = 0 then (1:ℂ) else ↑(L p)) * _
  simp [hp.ne_zero]

end Law.Cut
namespace Wave

/-- Uniformity on any fixed compact set of positive scale ratios. -/
def Across (P : ℕ → ℝ → Prop) : Prop :=
  ∀ a b : ℝ, 0 < a → 0 < b → ∀ᶠ N : ℕ in atTop,
    ∀ X : ℝ, a*N ≤ X → X ≤ b*N → P N X

namespace Across
variable {P Q : ℕ → ℝ → Prop}

theorem of_eventually {p : ℝ → Prop} (h : ∀ᶠ X in atTop, p X) :
    Across fun _ X => p X := by
  intro a b ha _
  obtain ⟨C,hC⟩ := eventually_atTop.mp h
  filter_upwards [(tendsto_natCast_atTop_atTop.const_mul_atTop ha).eventually_ge_atTop C]
    with N hN X hx _
  exact hC X (hN.trans hx)

theorem and (hp : Across P) (hq : Across Q) : Across fun N X => P N X ∧ Q N X := by
  intro a b ha hb
  filter_upwards [hp a b ha hb,hq a b ha hb] with N h k X hx hy
  exact ⟨h X hx hy,k X hx hy⟩

theorem mul (hp : Across P) {c : ℝ} (hc : 0 < c) : Across fun N X => P N (c*X) := by
  intro a b ha hb
  filter_upwards [hp (c*a) (c*b) (by positivity) (by positivity)] with N h X hx hy
  apply h
  · rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hx hc.le
  · rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hy hc.le

end Across
open Law Levels Levels.Harmonic

/-- The weighting is introduced only after a fixed detection length has been chosen. -/
def MarkedDecay (u : Cut) (A : Source) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ P : ℕ in atTop,
    Across fun N X => best A.system (@weighted _ (u.sig N) P) X P 1 ≤ ε

end Wave
end ArrayChowla
end

-- Chowla.Waves.Upper
/-! # Ordinary prefixes from dyadic control for a triangular array

A finite descent stops at a small fixed fraction of the actual stage.
The trivial bound on that last interval costs arbitrarily little in the law.
-/
noncomputable section
open Filter Finset
namespace ArrayChowla.Wave
open Law

theorem prefix_upper {g : ℕ → ℝ} {C K a : ℝ} {B : ℕ}
    (hc : 0 ≤ C) (hk : 0 ≤ K) (ha : 1 ≤ a) (hC : ∀ n, g n ≤ C)
    (h : ∀ X : ℕ, a ≤ X → X ≤ B → ∀ M : ℕ, 2*X ≤ M → M ≤ 2*X+1 →
      (∑ x ∈ Ico X M, g x) ≤ K*X) :
    ∀ M : ℕ, M ≤ B → (∑ x ∈ range M, g x) ≤ 4*a*C + K*M := by
  intro M
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    intro hm
    let X := M/2
    have h₀ : 2*X ≤ M := by unfold X; omega
    have h₁ : M ≤ 2*X+1 := by unfold X; omega
    by_cases he : a ≤ X
    · have hx : 1 ≤ X := by exact_mod_cast ha.trans he
      have h₃ := ih X (by omega) (by omega)
      have h₂ := h X he (by omega) M h₀ h₁
      have h₄ : 2*(X:ℝ) ≤ M := by exact_mod_cast h₀
      rw [← sum_range_add_sum_Ico g (show X ≤ M by omega)]
      linarith only [h₃,h₂,mul_le_mul_of_nonneg_left h₄ hk]
    · have h₃ : (M:ℝ) ≤ 2*X+1 := by exact_mod_cast h₁
      refine le_add_of_le_of_nonneg ((sum_le_sum fun n _ => hC n).trans ?_) (by positivity)
      rw [sum_const,card_range,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) hc

theorem I_of_upper_half (u : Cut) (b : ℕ) (G : Obs) (hG : Bdd G)
    {K : ℝ} (hk : 0 ≤ K)
    (h : Across fun N Y => ∀ X : ℕ, Y = X → ∀ M : ℕ, 2*X ≤ M → M ≤ 2*X+1 →
      (∑ x ∈ Ico X M, G N (x+1)) ≤ K*X) :
    I u b G ≤ K*b := by
  have hlim := tendsto_I u b hG
  obtain ⟨C,hC⟩ := hG
  have hc := (abs_nonneg _).trans (hC 0 0)
  apply le_of_forall_pos_le_add
  intro ε hε
  let a := ε / (4*C+1)
  have ha : 0 < a := by unfold a; positivity
  have hε' : a * (4*C+1) = ε := div_mul_cancel₀ _ (by positivity)
  have hb : 0 < (b:ℝ)+1 := by positivity
  apply le_of_tendsto hlim
  apply Eventually.filter_mono u.large
  filter_upwards [h _ _ ha hb, (tendsto_natCast_atTop_atTop.const_mul_atTop ha).eventually_ge_atTop 1,
    eventually_gt_atTop 0] with N hN haN hn
  have h₀ := prefix_upper (B := b*N) hc hk haN
    (fun n => (le_abs_self _).trans (hC N (n+1))) (by
      intro X hx hx'
      have ht : (X:ℝ) ≤ (b:ℝ)*N := by exact_mod_cast hx'
      exact hN X hx (ht.trans (by nlinarith)) X rfl) (b*N) le_rfl
  unfold raw
  rw [div_le_iff₀ (by positivity : (0:ℝ) < N)]
  refine h₀.trans ?_
  rw [Nat.cast_mul]
  have hh : 4*a*C ≤ ε := by linarith only [ha,hε']
  change 4*(a*N)*C + _ ≤ _
  linarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) N)]

end ArrayChowla.Wave
end

-- Chowla.Waves.Scores
/- Modified from ArrayChowla.Waves.Prefix in ordinary-chowla. See NOTICE. -/
/-! # From aligned harmonic tests to ordinary maximal means -/

noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
open scoped Classical ComplexConjugate BigOperators
namespace ArrayChowla.Wave
open Levels Levels.Harmonic Raise


open Law

def scores (u : Cut) {D : Type*} [Fintype D] [Nonempty D] (P : ℕ)
    (U : D → ℤ → ℂ) : Obs :=
  waveMax (fun d i => conj (U d (i:Fin P).val)) (markMean P) u.y


variable {D : Type*} [Fintype D] [Nonempty D] {A : Source} {P : ℕ} {U : D → ℤ → ℂ}

theorem scores_realized (u : Cut) (N : ℕ) (hU : ∀ d, U d ∈ A.tests) (x : ℕ) (P : ℕ) :
    ∃ w : Word, plant x P w ∈ A.system.atoms ∧
      ∑ i : Fin P, @weighted _ (u.sig N) P (x+i.val+1)*conj (w i.val) = (scores u P U N (x+1) : ℂ) := by
  let W : D → Fin P → ℂ := fun d i => conj (U d i.val)
  let a : Fin P → ℝ := waveWord (markMean P) u.y N (x+1)
  let d := waveIndex W a
  let z := waveSum (W d) a
  refine ⟨_, A.plant (hU d) (c := conj (alignPhase z)) (by simp) x P, ?_⟩
  change _ = (‖z‖:ℂ)
  rw [← alignPhase_mul z]
  conv_rhs => arg 2; unfold z waveSum
  rw [Finset.mul_sum]
  refine sum_congr rfl (fun i _ => ?_)
  dsimp only [weighted, W, a, waveWord]
  rw [u.at_pos N (by omega : 0 < x + i.val + 1),Complex.ofReal_mul]
  rw [show x + i.val + 1 = x + 1 + i.val by omega, map_mul, starRingEnd_self_apply]
  simp only [markMean]
  ring

theorem scores_bdd (u : Cut) (U : D → ℤ → ℂ) (P : ℕ) :
    Bdd (scores u P U) := by
  exact Bdd.waveMax (reads_markMean P).bdd u.bdd_y (fun d (i:Fin P) => conj (U d i.val))


theorem scores_bound (hU : ∀ d, U d ∈ A.tests) (hP : 0 < P)
    (u : Cut) (b : ℕ) {ε : ℝ} (he : 0 ≤ ε)
    (hb : Across fun N Z => best A.system (@weighted _ (u.sig N) P) Z P 1 ≤ ε) :
    Law.I u b (scores u P U) ≤ 6*ε*P*b := by
  refine I_of_upper_half _ _ _ (scores_bdd u U P) (by positivity) ?_
  intro a b ha hb'
  have hscale := hb.mul (by norm_num : 0 < (3:ℝ)/2)
  filter_upwards [hscale a b ha hb',Across.of_eventually
    (eventually_ge_atTop (P:ℝ)) a b ha hb'] with N hN ht Y hY hY' X e
  subst Y
  have hX : P ≤ X := by exact_mod_cast ht X hY hY'
  have hz := hN X hY hY'
  rw [div_mul_eq_mul_div] at hz
  choose w hw hval using (fun x => scores_realized u N hU x P)
  intro M h1 h2
  have hs : ∀ x ∈ Ico X M, X ≤ x ∧ x < 2*X+1 := by
    intro x hx
    exact ⟨(mem_Ico.mp hx).1, (mem_Ico.mp hx).2.trans_le h2⟩
  have h := moving_to_best (Ico X M) hX hP hs w (fun x _ => hw x) (@weighted _ (u.sig N) P)
  simp only [hval, ← Complex.ofReal_sum, Complex.ofReal_re] at h
  have hp : 0 ≤ (X:ℝ) := by positivity
  refine h.trans ((mul_le_mul_of_nonneg_left
    hz (by positivity)).trans ?_)
  exact le_of_eq (by ring)


theorem MarkedDecay.maximal (u : Cut) (h : MarkedDecay u A) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ P : ℕ in atTop,
    ∀ (d : ℕ) (U : Fin (d+1) → ℤ → ℂ), (∀ i, U i ∈ A.tests) →
      Law.I u (2*P) (scores u P U) ≤ η * P^2 := by
  filter_upwards [h (η/12) (by positivity), eventually_gt_atTop 0] with P hp hP
  intro d V hV
  refine (scores_bound hV hP u (2*P) (by positivity) hp).trans ?_
  push_cast
  exact le_of_eq (by ring)

end ArrayChowla.Wave
end
end

-- Chowla.LocalSieve.Parseval
/-! # Prime Parseval with the actual line lengths -/

noncomputable section
noncomputable section

open Finset ArrayChowla.Law ArrayChowla.Minimax
open scoped ComplexConjugate BigOperators
namespace ArrayChowla.LocalSieve

variable {p P N : ℕ}

@[simp] theorem norm_root (p a : ℕ) : ‖root p a‖ = 1 := norm_e _

private theorem primitive (hp : 0 < p) : IsPrimitiveRoot (root p 1) p := by
  have he : root p 1 = Complex.exp (2 * Real.pi * Complex.I / p) := by
    unfold root e
    congr 1
    push_cast
    ring
  rw [he]
  exact Complex.isPrimitiveRoot_exp _ hp.ne'

private theorem root_pow (p a : ℕ) : root p a = (root p 1)^a := by
  unfold root e
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem root_period (hp : 0 < p) (a : ℕ) : (root p a)^p = 1 := by
  rw [root_pow, ← pow_mul, mul_comm, pow_mul, (primitive hp).pow_eq_one, one_pow]

private theorem root_conj (p a b : ℕ) :
    (root p a)^b * conj ((root p a)^b) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, norm_root, one_pow, one_pow,
    Complex.ofReal_one]

private theorem orthogonal (hp : 0 < p) (b c : Fin p) :
    (∑ a ∈ range p, root p a ^ b.val * conj (root p a ^ c.val)) =
      if b = c then (p : ℂ) else 0 := by
  by_cases h : b = c
  · subst c
    simp only [root_conj, sum_const, card_range, nsmul_eq_mul, mul_one, ite_true]
  let r := root p 1
  let w := r ^ b.val * conj (r ^ c.val)
  have hw : w ≠ 1 := by
    intro he
    have hc : conj (r^c.val) * r^c.val = 1 := (mul_comm _ _).trans (root_conj p 1 c.val)
    have hb : r^b.val = r^c.val := by
      calc
        _ = w * r^c.val := by unfold w; rw [mul_assoc, hc, mul_one]
        _ = _ := by rw [he, one_mul]
    exact h (Fin.ext ((primitive hp).pow_inj b.isLt c.isLt hb))
  have hw' : w^p = 1 := by
    unfold w r
    rw [mul_pow, ← map_pow, ← pow_mul, ← pow_mul, mul_comm b.val, mul_comm c.val, pow_mul,
      pow_mul, root_period hp, one_pow, one_pow, map_one, one_mul]
  have hg : (∑ a ∈ range p, w^a) = 0 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hw)
    rw [geom_sum_mul,hw', sub_self,zero_mul]
  rw [ite_eq_right h, ← hg]
  refine sum_congr rfl fun a _ => ?_
  unfold w r
  rw [root_pow, mul_pow, ← map_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
    mul_comm a b.val, mul_comm a c.val]

private theorem parseval_finite (hp : 0 < p) (c : Fin p → ℝ) :
    (∑ a ∈ range p, ‖∑ b, (c b : ℂ) * root p a ^ b.val‖^2) =
      (p : ℝ) * ∑ b, (c b)^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
    map_sum, map_mul, Complex.conj_ofReal, sum_mul, mul_sum]
  rw [sum_comm]
  have he (b d : Fin p) :
      (∑ a ∈ range p, (c b : ℂ) * root p a ^ b.val *
        ((c d : ℂ) * conj (root p a ^ d.val))) =
      if b = d then (p : ℂ) * (c b : ℂ)^2 else 0 := by
    calc
      _ = (c b : ℂ)*c d * ∑ a ∈ range p, root p a ^ b.val * conj (root p a ^ d.val) := by
        rw [mul_sum]
        exact sum_congr rfl fun a _ => by ring
      _ = _ := by
        rw [orthogonal hp]
        split
        next h => subst d; ring
        next => rw [mul_zero]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]
  simp only [he, sum_ite_eq', mem_univ, ite_true, Complex.ofReal_mul,
    Complex.ofReal_natCast, Complex.ofReal_pow]

private theorem sum_residues_complex (hp : 0 < p) (N : ℕ) (f : ℕ → ℂ) :
    ∑ n ∈ range N, f n = ∑ b : Fin p, ∑ i ∈ range (length N b), f (b.val+p*i) := by
  apply Complex.ext
  · simpa only [Complex.re_sum] using sum_residues hp N (fun n => (f n).re)
  · simpa only [Complex.im_sum] using sum_residues hp N (fun n => (f n).im)

theorem parseval_lines (hp : 0 < p) (N : ℕ) (f : ℕ → ℝ) :
    (∑ a ∈ range p, ‖∑ n ∈ range N, (f n : ℂ) * root p a ^ n‖^2) =
      (p : ℝ) * ∑ b : Fin p, (∑ i ∈ range (length N b), f (b.val+p*i))^2 := by
  rw [← parseval_finite hp (fun b => ∑ i ∈ range (length N b), f (b.val+p*i))]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_residues_complex hp]
  simp only [pow_add, pow_mul, root_period hp, one_pow, mul_one, Complex.ofReal_sum, sum_mul]

/-- Difference between the normalized line mean and the full mean. -/
def error (N : ℕ) (f : ℕ → ℝ) (b : Fin p) : ℝ :=
  (𝔼 i ∈ range (length N b), f (b.val+p*i)) - (𝔼 n ∈ range N, f n)

private def centered (N : ℕ) (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  f n - (𝔼 m ∈ range N, f m)

private theorem centered_sum (N : ℕ) (f : ℕ → ℝ) :
    (∑ n ∈ range N, centered N f n) = 0 := by
  simp only [centered,sum_sub_distrib,sum_const, card_smul_expect, sub_self]

private theorem centered_sq (N : ℕ) (f : ℕ → ℝ) :
    (∑ n ∈ range N, centered N f n ^ 2) ≤ ∑ n ∈ range N, f n ^ 2 := by
  let A := 𝔼 n ∈ range N, f n
  have he : (∑ n ∈ range N, f n) = N * A := by
    rw [← card_mul_expect, card_range]
  simp only [centered, sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul,
    ← mul_sum, sum_const, card_range, nsmul_eq_mul]
  rw [he]
  change _ - 2 * (N * A) * A + N * A^2 ≤ _
  linarith only [mul_nonneg (Nat.cast_nonneg N : (0:ℝ) ≤ N) (sq_nonneg A)]

private theorem line_lower (hpN : p ≤ N) (b : Fin p) :
    N ≤ 2*p*length N b := by
  have h := length_pos hpN b
  have hl : N ≤ b.val + p*length N b := not_lt.mp (fun h => (lt_irrefl _ (lt_length.mpr h)))
  have h' := Nat.le_mul_of_pos_right p h
  rw [mul_assoc]
  omega

private theorem line_scaled (hpN : p ≤ N) (f : ℕ → ℝ) (b : Fin p) :
    (N : ℝ)^2 * error N f b ^ 2 ≤
      (2*(p : ℝ))^2 * (∑ i ∈ range (length N b), centered N f (b.val+p*i))^2 := by
  have he : (∑ i ∈ range (length N b), centered N f (b.val+p*i)) =
      length N b * error N f b := by
    have hc := card_mul_expect (range (length N b)) (fun i => f (b.val+p*i))
    rw [card_range] at hc
    rw [error, mul_sub, hc]
    simp only [centered, sum_sub_distrib, sum_const, nsmul_eq_mul, card_range]
  rw [he, mul_pow (length N b : ℝ) (error N f b), ← mul_assoc,
    ← mul_pow (2*(p:ℝ)) (length N b : ℝ)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (by exact_mod_cast line_lower hpN b) _) (sq_nonneg _)

private theorem line_sum (hp : 0 < p) (hpN : p ≤ N) (f : ℕ → ℝ) :
    (N : ℝ)^2 * ((∑ b : Fin p, error N f b ^ 2) / p) ≤
      4 * ∑ a ∈ (range p).erase 0,
        ‖∑ n ∈ range N, (centered N f n : ℂ) * root p a ^ n‖^2 := by
  have h₀ : (∑ n ∈ range N, (centered N f n : ℂ) * root p 0 ^ n) = 0 := by
    have hr : root p 0 = 1 := (root_pow p 0).trans (pow_zero _)
    simp only [hr, one_pow, mul_one, ← Complex.ofReal_sum, centered_sum, Complex.ofReal_zero]
  rw [sum_erase_eq_sub (mem_range.mpr hp), h₀, norm_zero, zero_pow (by decide : 2 ≠ 0),
    sub_zero, parseval_lines hp, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  have h := sum_le_sum (s := univ) (fun b _ => line_scaled hpN f b)
  rw [← mul_sum, ← mul_sum] at h
  exact h.trans_eq (by ring)

/-- A uniform large sieve estimate for normalized prime trajectories.
There is no rounding error from replacing the length by N/p. -/
theorem line_sieve (hN : 0 < N) (hPN : 2*P ≤ N) (f : ℕ → ℝ) :
    (N : ℝ)^2 * ∑ p : primes P, ((∑ b : Fin p.val, error N f b ^ 2) / p.val) ≤
      (128*(N : ℝ) + 256*(P : ℝ)^2) * ∑ n ∈ range N, f n ^ 2 := by
  have h (p : primes P) := line_sum (mem_primes.mp p.property).2.pos
    ((mem_primes.mp p.property).1.2.le.trans hPN) f
  rw [mul_sum]
  apply (sum_le_sum fun p _ => h p).trans
  rw [← mul_sum]
  have hs := prime_sieve P hN (fun n => (centered N f n : ℂ))
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs] at hs
  apply (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 4)).trans
  rw [← mul_assoc, show 4 * (32*(N : ℝ) + 64*(P : ℝ)^2) =
    (128*(N : ℝ) + 256*(P : ℝ)^2) by ring]
  exact mul_le_mul_of_nonneg_left (centered_sq N f) (by positivity)

end ArrayChowla.LocalSieve
end
end

-- Chowla.LocalSieve.Cells
/-! # Simultaneous comparison of all weights on a finite partition

Sum the large sieve bound over the indicators before discarding any
line. The energies of the disjoint cells sum to N. A single exceptional
set then handles every possible choice of bounded weights.
-/

noncomputable section
noncomputable section

open Finset ArrayChowla.Law ArrayChowla.Minimax
open scoped BigOperators
namespace ArrayChowla.LocalSieve

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p P N : ℕ}

/-- Indicator of one cell along the fixed trajectory. -/
def indicator (c : ℕ → ι) (j : ι) (n : ℕ) : ℝ := if c n = j then 1 else 0

/-- Total absolute difference between the empirical cell masses. -/
def variation (N : ℕ) (c : ℕ → ι) (b : Fin p) : ℝ :=
  ∑ j, |error N (indicator c j) b|

theorem error_weighted (N : ℕ) (c : ℕ → ι) (b : Fin p) (w : ι → ℝ) (hw : ∀ j, |w j| ≤ 1) :
    |error N (fun n => w (c n)) b| ≤ variation N c b := by
  have he : (fun n => w (c n)) = fun n => ∑ j, indicator c j n * w j := by
    funext n
    simp [indicator,ite_mul]
  rw [he]
  simp only [error, expect_sum_comm, ← expect_mul, ← sum_sub_distrib, ← sub_mul, variation]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hw j))

private theorem indicator_energy (N : ℕ) (c : ℕ → ι) :
    (∑ j, ∑ n ∈ range N, indicator c j n ^ 2) = (N : ℝ) := by
  rw [sum_comm]
  simp [indicator, ite_pow]

private theorem variation_sq (N : ℕ) (c : ℕ → ι) (b : Fin p) :
    variation N c b ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ j, error N (indicator c j) b ^ 2 := by
  simpa only [variation, one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one, sq_abs]
    using sum_mul_sq_le_sq_mul_sq univ (fun _ : ι => (1:ℝ))
      (fun j => |error N (indicator c j) b|)

private theorem swap_energies (N : ℕ) (c : ℕ → ι) (p : ℕ) :
    (∑ b : Fin p, variation N c b ^ 2) / p ≤
      (Fintype.card ι : ℝ) *
      ∑ j, ((∑ b : Fin p, error N (indicator c j) b ^ 2) / p) := by
  rw [← sum_div, ← mul_div_assoc, sum_comm (s := (univ : Finset ι)), mul_sum]
  exact div_le_div_of_nonneg_right (sum_le_sum fun b _ => variation_sq N c b)
    (Nat.cast_nonneg _)

/-- Weighted second moment of the entire variation, using the exact
length at each residue. Only one factor of the number of cells is lost. -/
theorem variation_sieve (hN : 0 < N) (hPN : 2*P ≤ N) (c : ℕ → ι) :
    (N : ℝ) * ∑ p : primes P, ((∑ b : Fin p.val, variation N c b ^ 2) / p.val) ≤
      (Fintype.card ι : ℝ) * (128*(N : ℝ) + 256*(P : ℝ)^2) := by
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hN : (0 : ℝ) < N)
  rw [← mul_assoc, ← sq]
  apply (mul_le_mul_of_nonneg_left
    (sum_le_sum (s := (univ : Finset ↥(primes P))) fun p _ => swap_energies N c p.val)
      (sq_nonneg (N:ℝ))).trans
  rw [← mul_sum, sum_comm, mul_left_comm, mul_sum]
  have h := sum_le_sum (s := univ) (fun j _ => line_sieve hN hPN (indicator c j))
  apply (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (Fintype.card ι))).trans
  rw [← mul_sum, indicator_energy]
  exact le_of_eq (by ring)

private def highVariation (N : ℕ) (c : ℕ → ι) (τ : ℝ) (p : ℕ) : Finset (Fin p) :=
  univ.filter fun b => τ < variation N c b

private theorem highVariation_le (N : ℕ) (c : ℕ → ι) {τ : ℝ} (hτ : 0 ≤ τ) (p : ℕ) :
    τ^2 * ((highVariation N c τ p).card / (p : ℝ)) ≤
      (∑ b : Fin p, variation N c b ^ 2) / p := by
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  calc
    _ = ∑ _ ∈ highVariation N c τ p, τ^2 := by rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ b ∈ highVariation N c τ p, variation N c b ^ 2 :=
      sum_le_sum fun b hb => pow_le_pow_left₀ hτ (mem_filter.mp hb).2.le _
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)

/-- The cost per cell after thresholding at a prescribed total variation. -/
def cost (P N : ℕ) (τ : ℝ) : ℝ :=
  (128*(N : ℝ) + 256*(P : ℝ)^2) / (N * τ^2) / (primes P).card

theorem cell_selection (hN : 0 < N) (hPN : 2*P ≤ N) (c : ℕ → ι)
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ E : Exceptions (primes P), fraction (primes P).card E ≤
      Fintype.card ι * cost P N τ ∧
      ∀ p : primes P, ∀ b : Fin p.val, b ∉ E p → variation N c b ≤ τ := by
  refine ⟨fun p => highVariation N c τ p.val, ?_, fun p b hb =>
    not_lt.mp fun h => hb (mem_filter.mpr ⟨mem_univ _,h⟩)⟩
  rw [fraction, cost, ← mul_div_assoc, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [le_div_iff₀ (by positivity), mul_comm, mul_assoc, mul_sum (a := τ^2)]
  exact (mul_le_mul_of_nonneg_left
    (sum_le_sum fun p _ => highVariation_le N c hτ.le p.val) (Nat.cast_nonneg _)).trans
      (variation_sieve hN hPN c)

/-- A whole list of finite partitions can be handled at once. -/
theorem simultaneous {σ : Type*} [Fintype σ] (hN : 0 < N) (hPN : 2*P ≤ N)
    (c : σ → ℕ → ι) {τ : ℝ} (hτ : 0 < τ) :
    ∃ E : Exceptions (primes P), fraction (primes P).card E ≤
      Fintype.card σ * (Fintype.card ι * cost P N τ) ∧
      ∀ p : primes P, ∀ b : Fin p.val, b ∉ E p → ∀ a, variation N (c a) b ≤ τ := by
  classical
  let E := fun a => (cell_selection hN hPN (c a) hτ).choose
  refine ⟨Minimax.union E, (fraction_union _ E).trans ?_, ?_⟩
  · calc
      _ ≤ ∑ _a : σ, Fintype.card ι * cost P N τ :=
        sum_le_sum fun a _ => (cell_selection hN hPN (c a) hτ).choose_spec.1
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
  · intro p b hb a
    exact (cell_selection hN hPN (c a) hτ).choose_spec.2 p b
      (fun h => hb (mem_biUnion.mpr ⟨a,mem_univ _,h⟩))

end ArrayChowla.LocalSieve
end
end

-- Chowla.LocalSieve.Trajectory
/-! # Uniform comparison along a fixed trajectory

We maximize the real part on each occupied cell after choosing the test.
This bounds the local mean from above. Consequently the endpoint error
is charged only to the full interval, where its mass is deterministic.
-/

noncomputable section

noncomputable section
open Finset ArrayChowla.Law ArrayChowla.Minimax
open scoped BigOperators
namespace ArrayChowla.LocalSieve

variable {ι X : Type*} {N J Q p P : ℕ} {r τ ε : ℝ}

/-- A partition of the trajectory into cells with a given diameter. -/
def Cover (N : ℕ) (d : X → X → ℝ) (traj : ℕ → X) (y : ℕ → ι) (r : ℝ) : Prop :=
  ∀ n < N, ∀ m < N, y n = y m → d (traj n) (traj m) ≤ r

/-- Cell of a trajectory position, including the real mesh and the
residue modulo the selected period a+1. -/
def key (N : ℕ) (hJ : 0 < J) (y : ℕ → ι) (a : Fin Q) (n : ℕ) :
    ι × Fin J × Fin Q :=
  (y n, grid N hJ n, ⟨n % (a.val+1), (Nat.mod_lt _ (Nat.succ_pos _)).trans_le a.isLt⟩)

private theorem majorant (c : ℕ → ι) (f : ℕ → ℝ) (hf : ∀ n < N, |f n| ≤ 1) :
    ∃ w : ι → ℝ, (∀ i, |w i| ≤ 1) ∧
    ∀ n < N, f n ≤ w (c n) ∧ ∃ m < N, c n = c m ∧ w (c n) = f m := by
  classical
  have h (i : ι) : ∃ t : ℝ, |t| ≤ 1 ∧ ∀ n < N, c n = i →
      f n ≤ t ∧ ∃ m < N, c n = c m ∧ t = f m := by
    let S := (range N).filter (fun n => c n = i)
    by_cases hs : S.Nonempty
    · obtain ⟨m,hm,hm'⟩ := exists_max_image S f hs
      have hmN := mem_range.mp (mem_filter.mp hm).1
      exact ⟨f m, hf m hmN, fun n hn he =>
        ⟨hm' _ (mem_filter.mpr ⟨mem_range.mpr hn,he⟩), m, hmN,
          he.trans (mem_filter.mp hm).2.symm, rfl⟩⟩
    · exact ⟨0,by norm_num, fun n hn he =>
        (hs ⟨n,mem_filter.mpr ⟨mem_range.mpr hn,he⟩⟩).elim⟩
  choose w hw hw' using h
  exact ⟨w,hw,fun n hn => hw' (c n) n hn rfl⟩

private theorem compare_cells [Fintype ι] [DecidableEq ι] (b : Fin p)
    (c : ℕ → ι) (f B : ℕ → ℝ) (hf : ∀ n < N, |f n| ≤ 1)
    (hc : ∀ n < N, ∀ m < N, c n = c m → f m - f n ≤ B n)
    (hv : variation N c b ≤ τ) :
    error N f b ≤ τ + (𝔼 n ∈ range N, B n) := by
  obtain ⟨w,hw,h⟩ := majorant c f hf
  have hu : (𝔼 i ∈ range (length N b), f (b.val+p*i)) ≤
      𝔼 i ∈ range (length N b), w (c (b.val+p*i)) :=
    expect_le_expect fun i hi => (h _ (lt_length.mp (mem_range.mp hi))).1
  have ht : (𝔼 n ∈ range N, w (c n)) - (𝔼 n ∈ range N, f n) ≤
      𝔼 n ∈ range N, B n := by
    rw [← expect_sub_distrib]
    refine expect_le_expect fun n hn => ?_
    obtain ⟨m,hm,he,hf⟩ := (h n (mem_range.mp hn)).2
    rw [hf]
    exact hc n (mem_range.mp hn) m hm he
  have hw' := (abs_le.mp ((error_weighted N c b w hw).trans hv)).2
  unfold error at hw' ⊢
  linarith only [hu,ht,hw']

/-- Deterministic cost of the mesh, trajectory cover, and endpoints. -/
def approximation (N Q J : ℕ) (r : ℝ) : ℝ :=
  Q * (1/(J : ℝ) + r) + 2*(Q * (1/(J : ℝ) + 1/(N : ℝ)))

variable {d : X → X → ℝ} {traj : ℕ → X} {y : ℕ → ι}

private theorem allowed_compare [Fintype ι] [DecidableEq ι]
    (hN : 0 < N) (hJ : 0 < J) (hr : 0 ≤ r) (cov : Cover N d traj y r)
    (b : Fin p) (hv : ∀ a : Fin Q, variation N (key N hJ y a) b ≤ τ)
    {F : ℕ → X → ℂ} (hF : Allowed N Q d F) :
    error N (fun n => (F n (traj n)).re) b ≤ τ + approximation N Q J r := by
  obtain ⟨hf, q, hq, hq', c, hc, hL⟩ := hF
  let a : Fin Q := ⟨q-1, by omega⟩
  have ha : a.val + 1 = q := Nat.sub_add_cancel hq
  let f := fun n => (F n (traj n)).re
  have hf' (n : ℕ) (hn : n < N) : |f n| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans (hf n hn _)
  let A := Q * (1/(J : ℝ) + r)
  let B (n : ℕ) := A + 2 * (if grid N hJ n ∈ boundaries N hJ c then (1:ℝ) else 0)
  have hA : 0 ≤ A := by unfold A; positivity
  have hB (n : ℕ) (hn : n < N) (m : ℕ) (hm : m < N)
      (he : key N hJ y a n = key N hJ y a m) : f m - f n ≤ B n := by
    unfold B
    split
    next =>
      linarith only [hA, (abs_le.mp (hf' n hn)).1, (abs_le.mp (hf' m hm)).2]
    next hg =>
      obtain ⟨hy,ht⟩ := Prod.mk.inj he
      obtain ⟨hmesh,hr'⟩ := Prod.mk.inj ht
      have hq' : n % q = m % q := by
        rw [← ha]
        exact congrArg Fin.val hr'
      have he' := agree_off_boundaries hJ c hc hn hm hmesh hg
      rw [mul_zero,add_zero]
      calc
        _ ≤ ‖F m (traj m) - F n (traj n)‖ :=
          Complex.re_le_norm (F m (traj m) - F n (traj n))
        _ ≤ _ := (hL m hm n hn he'.symm hq'.symm _ _).trans
          (mul_le_mul_of_nonneg_left
            (add_le_add (grid_width hJ hm hn hmesh.symm) (cov m hm n hn hy.symm))
            (Nat.cast_nonneg _))
  apply (compare_cells b _ f B hf' hB (hv a)).trans
  apply add_le_add le_rfl
  unfold B
  rw [expect_add_distrib, expect_const (nonempty_range_iff.mpr hN.ne'), ← mul_expect]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (boundary_mass hN hJ c) (by norm_num))

/-- A simple upper bound on the total exceptional fraction. -/
def price (P N Q J C : ℕ) (τ : ℝ) : ℝ :=
  Q * ((C * ((J : ℝ)*Q)) * cost P N τ)

/-- A single set of exceptional lines works for all the test families.
Only the trajectory and the mesh are fixed in advance. -/
theorem comparison [Fintype ι] (hN : 0 < N) (hPN : 2*P ≤ N)
    (hJ : 0 < J) (hτ : 0 < τ) (hr : 0 ≤ r) (cov : Cover N d traj y r) (Q : ℕ) :
    ∃ E : Exceptions (primes P), fraction (primes P).card E ≤ price P N Q J (Fintype.card ι) τ ∧
      ∀ p : primes P, ∀ b : Fin p.val, b ∉ E p → ∀ F : ℕ → X → ℂ, Allowed N Q d F →
        (𝔼 i ∈ range (length N b), (F (b.val+p.val*i) (traj (b.val+p.val*i))).re) ≤
          (𝔼 n ∈ range N, (F n (traj n)).re) + (τ + approximation N Q J r) := by
  classical
  obtain ⟨E,he,hgood⟩ := simultaneous hN hPN (key (Q := Q) N hJ y) hτ
  refine ⟨E, ?_, fun p b hb F hF => ?_⟩
  · simpa only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, price] using he
  · have hu := allowed_compare hN hJ hr cov b (hgood p b hb) hF
    unfold error at hu
    exact (sub_le_iff_le_add'.mp hu)

theorem approximation_le (hJ : 0 < J) (hJN : J ≤ N)
    (hmesh : 20*(Q : ℝ) ≤ ε*J) (hr : 4*Q*r ≤ ε) :
    approximation N Q J r ≤ ε/2 := by
  have hJ' : (0:ℝ) < J := by exact_mod_cast hJ
  have hm : 20 * (Q * (1/(J : ℝ))) ≤ ε := by
    rw [← mul_assoc, ← mul_div_assoc, mul_one, div_le_iff₀ hJ']
    exact hmesh
  have ht := mul_le_mul_of_nonneg_left
    (one_div_le_one_div_of_le hJ' (Nat.cast_le.mpr hJN)) (Nat.cast_nonneg Q)
  unfold approximation
  linarith only [hm,hr,ht]

/-- Base case of the local-to-global lift argument. When the kernel has
dimension zero, the fixed trajectory is the unique lift and every local
lift is its restriction. The inverse tolerance is 1/ε. -/
theorem zero_kernel [Fintype ι] (hPN : 2*P ≤ N) (hε : 0 < ε)
    (hJ : 0 < J) (hJN : J ≤ N) (hmesh : 20*(Q : ℝ) ≤ ε*J)
    (hr : 0 ≤ r) (hd : 4*Q*r ≤ ε) (cov : Cover N d traj y r)
    (hcost : price P N Q J (Fintype.card ι) (ε/2) ≤ ε) :
    ∃ E : Exceptions (primes P), fraction (primes P).card E ≤ ε ∧
      ∀ p : primes P, ∀ b : Fin p.val, b ∉ E p → ∀ F : ℕ → X → ℂ, Allowed N Q d F →
        (𝔼 i ∈ range (length N b), (F (b.val+p.val*i) (traj (b.val+p.val*i))).re) ≤
          (𝔼 n ∈ range N, (F n (traj n)).re) + ε := by
  obtain ⟨E,he,h⟩ := comparison (hJ.trans_le hJN) hPN hJ (half_pos hε) hr cov Q
  exact ⟨E, he.trans hcost, fun p b hb F hF =>
    (h p b hb F hF).trans (add_le_add le_rfl
      ((add_le_add le_rfl (approximation_le hJ hJN hmesh hd)).trans_eq (add_halves _)))⟩

end ArrayChowla.LocalSieve
end
end

-- Chowla.LocalSieve.Budget
/-! # Exceptional fraction in terms of the original lengths

The prime count is supplied by the elementary dyadic lower bound.
All constants and numerical size hypotheses are explicit.
-/

noncomputable section

noncomputable section
open Finset ArrayChowla.Law ArrayChowla.Minimax
open scoped BigOperators
namespace ArrayChowla.LocalSieve

variable {P N Q J H H₀ C : ℕ} {T : ℝ}

private theorem card_pos (hP : 200^4 ≤ P) : (0 : ℝ) < (primes P).card := by
  have hp : (0 : ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  have hc := Sieve.prime_count hP
  by_contra! h
  have he := le_antisymm h (Nat.cast_nonneg _)
  rw [he, mul_zero] at hc
  exact hp.not_ge hc

/-- The large sieve contribution per cell has order
log P / P + log P / H before thresholding. -/
theorem cost_bound (hP : 200^4 ≤ P) (hH : 0 < H) (hT : 0 < T) :
    cost P (P*H) (T⁻¹/2) ≤
      8192*T^2 * (Real.log P / P + Real.log P / H) := by
  have hp : (0 : ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  have hh : (0 : ℝ) < H := by exact_mod_cast hH
  have hc := card_pos hP
  have h₁ : 1/((primes P).card : ℝ) ≤ 8*Real.log P/P := by
    rw [div_le_div_iff₀ hc hp, one_mul]
    exact Sieve.prime_count hP
  have h₂ : (0:ℝ) ≤ Real.log P :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ P by omega))
  calc
    _ = ((512 + 1024 * ((P : ℝ)/H)) * T^2) * (1/((primes P).card : ℝ)) := by
      rw [cost, Nat.cast_mul]
      field_simp
      ring
    _ ≤ ((512 + 1024 * ((P : ℝ)/H)) * T^2) * (8*Real.log P/P) :=
      mul_le_mul_of_nonneg_left h₁ (by positivity)
    _ ≤ _ := by
      field_simp
      linarith only [mul_nonneg hh.le h₂]

theorem price_bound (hP : 200^4 ≤ P) (h₀ : 0 < H₀) (hp : H₀ ≤ P) (hh : H₀ ≤ H)
    (hT : 0 < T) (Q J C : ℕ) :
    price P (P*H) Q J C (T⁻¹/2) ≤
      16384 * (Q : ℝ)^2 * J * C * T^2 * Real.log P / H₀ := by
  have hl := Real.log_nonneg (by exact_mod_cast (show 1 ≤ P by omega) : (1:ℝ) ≤ P)
  have h₀' : (0:ℝ) < H₀ := by exact_mod_cast h₀
  have h₁ := div_le_div_of_nonneg_left hl h₀' (Nat.cast_le.mpr hp)
  have h₂ := div_le_div_of_nonneg_left hl h₀' (Nat.cast_le.mpr hh)
  have hc := (cost_bound hP (h₀.trans_le hh) hT).trans
    (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by positivity))
  unfold price
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hc (by positivity : (0:ℝ) ≤ C * ((J:ℝ)*Q)))
      (Nat.cast_nonneg Q)).trans_eq (by ring)

theorem price_small (hP : 200^4 ≤ P) (h₀ : 0 < H₀) (hp : H₀ ≤ P) (hh : H₀ ≤ H)
    (hT : 0 < T) {C' : ℝ} (hC : (C : ℝ) ≤ C')
    (hs : 16384 * (Q : ℝ)^2 * J * C' * T^3 * Real.log P ≤ H₀) :
    price P (P*H) Q J C (T⁻¹/2) ≤ T⁻¹ := by
  apply (price_bound hP h₀ hp hh hT Q J C).trans
  rw [← one_div, div_le_div_iff₀ (by positivity) hT, one_mul]
  have hl := Real.log_nonneg (by exact_mod_cast (show 1 ≤ P by omega) : (1:ℝ) ≤ P)
  apply le_trans _ hs
  rw [mul_right_comm _ (Real.log P), mul_assoc _ (T^2) T, ← pow_succ]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC (by positivity))
      (by positivity)) hl

/-- Sufficient numerical room when the trajectory has at most C cells
of diameter 1/(4QT). -/
def Room (P H₀ Q : ℕ) (C T : ℝ) : Prop :=
  524288 * (Q : ℝ)^3 * C * T^4 * Real.log P ≤ H₀

private theorem mesh_room (hP : 200^4 ≤ P) (hQ : 1 ≤ Q) (hT : 1 ≤ T)
    {C' : ℝ} (hC : 1 ≤ C') (hs : Room P H₀ Q C' T) :
    let J := ⌈20*(Q : ℝ)*T⌉₊
    J ≤ H₀ ∧ 16384 * (Q : ℝ)^2 * J * C' * T^3 * Real.log P ≤ H₀ := by
  let J := ⌈20*(Q : ℝ)*T⌉₊
  have hq : (1:ℝ) ≤ Q := by exact_mod_cast hQ
  have ht : 0 < T := zero_lt_one.trans_le hT
  have hc : 0 < C' := zero_lt_one.trans_le hC
  have hl : 1 ≤ Real.log P := by
    apply (Real.le_log_iff_exp_le (by exact_mod_cast (show 0 < P by omega))).mpr
    exact Real.exp_one_lt_three.le.trans (by exact_mod_cast (show 3 ≤ P by omega))
  have hu : (J : ℝ) ≤ 32*Q*T := by
    have hu' : (J : ℝ) < 20*Q*T+1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [hu',one_le_mul_of_one_le_of_one_le hq hT]
  have he : 16384 * (Q : ℝ)^2 * J * C' * T^3 * Real.log P ≤ H₀ := by
    apply le_trans _ hs
    calc
      _ ≤ 16384 * (Q : ℝ)^2 * (32*Q*T) * C' * T^3 * Real.log P :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (by positivity))
            hc.le) (by positivity)) (zero_le_one.trans hl)
      _ = _ := by ring
  have h₁ : 1 ≤ 16384 * (Q : ℝ)^2 * C' * T^3 * Real.log P :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hq)) hC)
      (one_le_pow₀ hT)) hl
  have hj : (J : ℝ) ≤ H₀ := by
    linarith only [he,mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg J)]
  exact ⟨Nat.cast_le.mp hj,he⟩

/-- The comparison statement for all admissible tests on a fixed path. -/
def Uniform {X : Type*} (P N Q : ℕ) (T : ℝ) (d : X → X → ℝ) (traj : ℕ → X) : Prop :=
  ∃ E : Exceptions (primes P), fraction (primes P).card E ≤ T⁻¹ ∧
    ∀ p : primes P, ∀ b : Fin p.val, b ∉ E p → ∀ F : ℕ → X → ℂ, Allowed N Q d F →
      (𝔼 i ∈ range (length N b), (F (b.val+p.val*i) (traj (b.val+p.val*i))).re) ≤
        (𝔼 n ∈ range N, (F n (traj n)).re) + T⁻¹

theorem uniform_of_cover {X ι : Type*} [Fintype ι] {d : X → X → ℝ} {traj : ℕ → X}
    {y : ℕ → ι} {C' : ℝ} (hP : 200^4 ≤ P) (h₀ : 2 ≤ H₀) (hp : H₀ ≤ P) (hh : H₀ ≤ H)
    (hQ : 1 ≤ Q) (hT : 1 ≤ T) (hC : (Fintype.card ι : ℝ) ≤ C')
    (hs : Room P H₀ Q C' T)
    (cov : Cover (P*H) d traj y (1/(4*(Q : ℝ)*T))) :
    Uniform P (P*H) Q T d traj := by
  let J := ⌈20*(Q : ℝ)*T⌉₊
  have ht : 0 < T := zero_lt_one.trans_le hT
  have hq : 0 < Q := hQ
  have hj : 0 < J := Nat.ceil_pos.mpr (by positivity)
  have hC₀ : 1 ≤ C' := by
    have : Nonempty ι := ⟨y 0⟩
    exact le_trans (by exact_mod_cast (show 1 ≤ Fintype.card ι from Fintype.card_pos)) hC
  obtain ⟨hJ,hb⟩ := mesh_room hP hQ hT hC₀ hs
  have h₁ : 2*P ≤ P*H := (mul_comm _ _).le.trans (Nat.mul_le_mul_left _ (h₀.trans hh))
  have h₂ : J ≤ P*H := hJ.trans (hp.trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans h₁))
  have hmesh : 20*(Q : ℝ) ≤ T⁻¹*J := by
    rw [inv_mul_eq_div, le_div_iff₀ ht]
    exact Nat.le_ceil _
  exact zero_kernel h₁ (inv_pos.mpr ht) hj h₂ hmesh (by positivity)
    (by field_simp; exact le_rfl) cov (price_small hP (by omega) hp hh ht hC hb)

end ArrayChowla.LocalSieve
end
end

-- Chowla.LocalSieve.Cover
/-! # Quantitative covers from a bounded chart

A Lipschitz surjection from a bounded coordinate box yields a single
code for all points. The code can be used on any trajectory.
-/

noncomputable section

noncomputable section
open OAI.Erdos3
open scoped NNReal
namespace ArrayChowla.LocalSieve

variable {X ι : Type*} {C r : ℝ}

/-- A code of prescribed cardinality and diameter. -/
def Code (d : X → X → ℝ) (C r : ℝ) : Prop :=
  ∃ n : ℕ, (n : ℝ) ≤ C ∧ ∃ y : X → Fin n, ∀ x x', y x = y x' → d x x' ≤ r

theorem Code.cover {d : X → X → ℝ} (c : Code d C r) (N : ℕ) (traj : ℕ → X) :
    ∃ n : ℕ, (n : ℝ) ≤ C ∧ ∃ y : ℕ → Fin n, Cover N d traj y r := by
  obtain ⟨n,hn,y,hy⟩ := c
  exact ⟨n,hn,y ∘ traj,fun _ _ _ _ he => hy _ _ he⟩

theorem code_of_centers [PseudoMetricSpace X] [Fintype ι] (centers : ι → X)
    (h : ∀ x, ∃ i, dist x (centers i) ≤ r) (hc : (Fintype.card ι : ℝ) ≤ C) :
    Code (dist : X → X → ℝ) C (2*r) := by
  choose idx hi using h
  refine ⟨Fintype.card ι,hc,Fintype.equivFin ι ∘ idx,?_⟩
  intro x y he
  have hij : idx x = idx y := (Fintype.equivFin ι).injective he
  have hx := hi x
  rw [hij] at hx
  rw [two_mul]
  exact (dist_triangle_right x y (centers (idx y))).trans (add_le_add hx (hi y))

theorem code_of_box [PseudoMetricSpace X] [Fintype ι]
    (f : (ι → ℝ) → X) {K : ℝ≥0} {B u : ℝ}
    (hB : 0 < B) (hr : 0 < r) (hf : LipschitzOnWith K f {v | ∀ i, |v i| ≤ B})
    (hc : ∀ x, ∃ v, (∀ i, |v i| ≤ B) ∧ f v = x) {D : ℕ} (hD : 2 ≤ D)
    (hu : 0 ≤ u) (hι : (Fintype.card ι : ℝ) ≤ u)
    (hb : B ≤ Real.exp ((u + D)^D)) (hk : (K : ℝ) ≤ Real.exp ((u + D)^D))
    (hi : 1/r ≤ Real.exp ((u + D)^D)) :
    Code (dist : X → X → ℝ) (Real.exp ((u + (D+5 : ℕ))^(D+5))) (2*r) := by
  classical
  obtain ⟨centers, h⟩ := exists_finite_metric_cover_of_box f hB hr hf hc
  apply code_of_centers centers h
  rw [Fintype.card_fun, Fintype.card_fin]
  simpa only [Nat.cast_add, Nat.cast_ofNat] using
    boxCoverCount_le_exp D _ hD K hB.le hr hu hι hb hk hi

theorem uniform_of_code {P H H₀ Q : ℕ} {T : ℝ} {d : X → X → ℝ}
    (hP : 200^4 ≤ P) (h₀ : 2 ≤ H₀) (hp : H₀ ≤ P) (hh : H₀ ≤ H)
    (hQ : 1 ≤ Q) (hT : 1 ≤ T) (hs : Room P H₀ Q C T)
    (c : Code d C (2*(1/(8*(Q : ℝ)*T)))) (traj : ℕ → X) :
    Uniform P (P*H) Q T d traj := by
  rw [show 2*(1/(8*(Q : ℝ)*T)) = 1/(4*(Q : ℝ)*T) by ring] at c
  obtain ⟨n,hn,y,hy⟩ := c.cover (P*H) traj
  rw [← Fintype.card_fin n] at hn
  exact uniform_of_cover hP h₀ hp hh hQ hT hn hs hy

end ArrayChowla.LocalSieve
end
end

-- Chowla.LocalSieve.BCH
/-! # A uniform trajectory theorem on rational BCH nilmanifolds

The bounded representatives theorem supplies the coordinate box.
The quotient projection is Lipschitz there with the quantitative
constant from the BCH metric estimates. These two inputs furnish a
finite code with the required size bound.
-/

noncomputable section
noncomputable section

open OAI.Erdos3 OAI.Erdos3.NilpotentLieBCHGroup
open scoped TensorProduct NNReal
namespace ArrayChowla.LocalSieve

/-- Uniformity in the dimension and the coefficient, lattice and
inverse-radius bounds. The exponent depends only on the step and the
fixed exponent in the inverse-radius bound. -/
theorem bch_code (s a : ℕ) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (e : Module.Basis ι ℚ L) (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
      (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l H : ℕ) (u r : ℝ)
      (hl : 0 < l) (_hin : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ)
      (hout : bchSubgroupCoordinates e Γ ⊆ denominatorGrid l),
      (∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H) →
      0 ≤ u → (Fintype.card ι : ℝ) ≤ u → (H : ℝ) ≤ Real.exp u → (l : ℝ) ≤ Real.exp u →
      0 < r → 1/r ≤ Real.exp ((u+2)^a) →
      let := realificationQuotientMetricSpace e Γ l hl hout
      let X := NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil) ⧸
        Γ.map NilpotentLieBCHGroup.realificationHom
      Code (dist : X → X → ℝ) (Real.exp ((u+D)^D)) (2*r) := by
  obtain ⟨C₀,hC₀,hrep⟩ := exists_realification_representatives_exp_bound s
  obtain ⟨C,hC,hbudget⟩ := exists_bch_partition_input_exp_bound s a C₀ hC₀
  refine ⟨C+5,by omega,?_⟩
  intro ι L _ _ _ _ _ _ _ e hnil Γ l H u r hl hin hout hc hu hd hH hl' hr hri
  let := realificationQuotientMetricSpace e Γ l hl hout
  let B : ℝ≥0 := ⟨Real.exp ((u + C₀)^C₀), Real.exp_nonneg _⟩
  let K := bchBoxMetricConstant s (Fintype.card ι) H B
  let G := NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil)
  let Λ := Γ.map NilpotentLieBCHGroup.realificationHom
  let φ := basisHomeomorph (hnil := realification_lowerCentralSeries_eq_bot hnil) (e.baseChange ℝ)
  let f : (ι → ℝ) → G ⧸ Λ := fun v => QuotientGroup.mk (φ.symm v)
  have hB : 1 ≤ B := Real.one_le_exp (by positivity)
  have hf : LipschitzOnWith K f {v | ∀ i, |v i| ≤ B} :=
    lipschitzOn_quotient_basisHomeomorph_symm_box (e.baseChange ℝ) (lieStructureConstants e)
      (fun i j k => (realLieBasis_structure e i j k).symm) hc Λ
      (realification_subgroup_closed_discrete e Γ l hl hout).1 B hB
  have hcov : ∀ x, ∃ v : ι → ℝ, (∀ i, |v i| ≤ B) ∧ f v = x := by
    intro x
    induction x using Quotient.inductionOn with
    | h g =>
      obtain ⟨z,hz,γ,hγ,hg⟩ := hrep e hnil Γ l H u hl hin hc hu hd hH hl' g
      refine ⟨φ z,hz,?_⟩
      unfold f
      rw [Homeomorph.symm_apply_apply, hg]
      exact (quotient_mk_mul_mem Λ z ⟨γ,hγ⟩).symm
  obtain ⟨hb,hk,hri'⟩ := hbudget (Fintype.card ι) H u hu hd hH
  exact code_of_box f (Real.exp_pos _) hr hf hcov hC hu hd hb hk (hri.trans hri')

/-- The large sieve comparison for every trajectory on a realified
nilmanifold. The same numerical threshold works for all manifolds with
the indicated bounds. -/
theorem bch_uniform (s a : ℕ) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (e : Module.Basis ι ℚ L) (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
      (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l Ht : ℕ) (u : ℝ)
      (hl : 0 < l) (_hin : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ)
      (hout : bchSubgroupCoordinates e Γ ⊆ denominatorGrid l),
      (∀ i j k, RationalHeightLE (lieStructureConstants e i j k) Ht) →
      0 ≤ u → (Fintype.card ι : ℝ) ≤ u → (Ht : ℝ) ≤ Real.exp u → (l : ℝ) ≤ Real.exp u →
      ∀ (P H₀ H Q : ℕ) (T : ℝ), 200^4 ≤ P → 2 ≤ H₀ → H₀ ≤ P → H₀ ≤ H →
      1 ≤ Q → 1 ≤ T → 8*(Q : ℝ)*T ≤ Real.exp ((u+2)^a) →
      Room P H₀ Q (Real.exp ((u+D)^D)) T →
      let := realificationQuotientMetricSpace e Γ l hl hout
      let X := NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil) ⧸
        Γ.map NilpotentLieBCHGroup.realificationHom
      ∀ traj : ℕ → X, Uniform P (P*H) Q T dist traj := by
  obtain ⟨D,hD,h⟩ := bch_code s a
  refine ⟨D,hD,?_⟩
  intro ι L _ _ _ _ _ _ _ e hnil Γ l Ht u hl hin hout hc hu hd hHt hl'
    P H₀ H Q T hP h₀ hp hh hQ hT hi hs
  let := realificationQuotientMetricSpace e Γ l hl hout
  have ht : 0 < T := zero_lt_one.trans_le hT
  have hq : 0 < Q := hQ
  have c := h e hnil Γ l Ht u (1/(8*(Q : ℝ)*T)) hl hin hout hc hu hd hHt hl'
    (by positivity) (by simpa only [one_div,inv_inv] using hi)
  exact uniform_of_code hP h₀ hp hh hQ hT hs c

end ArrayChowla.LocalSieve
end
end

-- Chowla.LocalSieve.Bounds
/-! # A single enlargement for the large sieve budget

When Q and the inverse tolerance are bounded by exp u, the log of the
required base length is bounded by a fixed polynomial in u. The prime
band only enters through its logarithm.
-/

noncomputable section

noncomputable section
open Real
namespace ArrayChowla.LocalSieve

variable {u T : ℝ} {D H₀ Q P : ℕ}

theorem radius_bound (hu : 0 ≤ u) (hq : (Q:ℝ) ≤ exp u) (ht : T ≤ exp u)
    (ht' : 0 ≤ T) : 8*(Q:ℝ)*T ≤ exp ((u+2)^3) := by
  calc
    _ ≤ exp 8 * exp u * exp u :=
      mul_le_mul (mul_le_mul (by linarith only [add_one_le_exp 8]) hq
        (Nat.cast_nonneg _) (exp_pos _).le) ht ht' (by positivity)
    _ ≤ _ := by
      rw [← exp_add, ← exp_add, exp_le_exp]
      linarith only [hu,sq_nonneg u,pow_nonneg hu 3]

private theorem enlarge (hu : 0 ≤ u) (hD : 2 ≤ D) :
    2 * (524288 + 7*u + (u+D)^D) ≤ (u + (D+10 : ℕ))^(D+10) := by
  let w := u + (D+10 : ℕ)
  have hw : 10 ≤ w := by unfold w; push_cast; linarith only [hu,Nat.cast_nonneg D (α := ℝ)]
  have hw' : 1 ≤ w := by linarith only [hw]
  have h₁ : 1 ≤ w^D := one_le_pow₀ hw'
  have h₂ : u ≤ w^D :=
    (le_add_of_nonneg_right (Nat.cast_nonneg (D+10))).trans
      (le_self_pow₀ hw' (by omega))
  have h₃ : (u+D)^D ≤ w^D :=
    pow_le_pow_left₀ (by positivity)
      (by unfold w; push_cast; linarith) _
  have h₄ : 2000000 ≤ w^10 :=
    (by norm_num : (2000000:ℝ) ≤ 10^10).trans (pow_le_pow_left₀ (by norm_num) hw _)
  change _ ≤ w^(D+10)
  rw [pow_add]
  linarith only [h₁,h₂,h₃,mul_le_mul_of_nonneg_left h₄ (zero_le_one.trans h₁)]

theorem room_of_power (hu : 0 ≤ u) (hD : 2 ≤ D)
    (h₀ : 1 ≤ H₀) (hq : (Q:ℝ) ≤ exp u) (ht : T ≤ exp u) (ht' : 0 ≤ T)
    (hl : log P ≤ (H₀:ℝ)^(1/5:ℝ))
    (hsize : exp ((u + (D+10 : ℕ))^(D+10)) ≤ H₀) :
    Room P H₀ Q (exp ((u+D)^D)) T := by
  let A := 524288*(Q:ℝ)^3 * exp ((u+D)^D) * T^4
  have hA : A ≤ exp (524288 + 7*u + (u+D)^D) := by
    have hnum : 524288 ≤ exp (524288 : ℝ) := by linarith only [add_one_le_exp 524288]
    calc
      _ ≤ exp 524288 * (exp u)^3 * exp ((u+D)^D) * (exp u)^4 :=
        mul_le_mul
          (mul_le_mul_of_nonneg_right
            (mul_le_mul hnum (pow_le_pow_left₀ (Nat.cast_nonneg _) hq _) (by positivity)
              (exp_pos _).le) (exp_pos _).le)
          (pow_le_pow_left₀ ht' ht _) (by positivity) (by positivity)
      _ = _ := by
        rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add, ← exp_add, ← exp_add]
        congr 1
        push_cast
        ring
  have hsq : A^2 ≤ (H₀:ℝ) := by
    apply (pow_le_pow_left₀ (by unfold A; positivity) hA 2).trans
    rw [← exp_nat_mul, Nat.cast_ofNat]
    exact (exp_le_exp.mpr (enlarge hu hD)).trans hsize
  have hlog : log P ≤ √(H₀:ℝ) := by
    rw [sqrt_eq_rpow]
    exact hl.trans (rpow_le_rpow_of_exponent_le (by exact_mod_cast h₀) (by norm_num))
  have hA' : 0 ≤ A := by unfold A; positivity
  have hroot : A ≤ √(H₀:ℝ) := (le_sqrt hA' (Nat.cast_nonneg _)).mpr hsq
  exact ((mul_le_mul_of_nonneg_left hlog hA').trans
    (mul_le_mul_of_nonneg_right hroot (sqrt_nonneg _))).trans_eq
      (mul_self_sqrt (Nat.cast_nonneg _))

end ArrayChowla.LocalSieve
end
end

-- Chowla.LocalSieve.Manifold
/-! # The zero-kernel estimate in the geometric parameter range -/

noncomputable section
noncomputable section

open OAI.Erdos3 OAI.Erdos3.NilpotentLieBCHGroup
open scoped TensorProduct NNReal
namespace ArrayChowla.LocalSieve

theorem bch_uniform_power (s : ℕ) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (e : Module.Basis ι ℚ L) (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
      (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l Ht : ℕ) (u : ℝ)
      (hl : 0 < l) (_hin : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ)
      (hout : bchSubgroupCoordinates e Γ ⊆ denominatorGrid l),
      (∀ i j k, RationalHeightLE (lieStructureConstants e i j k) Ht) →
      0 ≤ u → (Fintype.card ι : ℝ) ≤ u → (Ht : ℝ) ≤ Real.exp u → (l : ℝ) ≤ Real.exp u →
      ∀ (P H₀ H Q : ℕ) (T : ℝ), H₀^2 ≤ P → H₀ ≤ H →
      1 ≤ Q → 1 ≤ T → (Q : ℝ) ≤ Real.exp u → T ≤ Real.exp u →
      Real.log P ≤ (H₀:ℝ)^(1/5:ℝ) → Real.exp ((u+D)^D) ≤ H₀ →
      let := realificationQuotientMetricSpace e Γ l hl hout
      let X := NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil) ⧸
        Γ.map NilpotentLieBCHGroup.realificationHom
      ∀ traj : ℕ → X, Uniform P (P*H) Q T dist traj := by
  obtain ⟨D,hD,h⟩ := bch_uniform s 3
  refine ⟨D+10,by omega,?_⟩
  intro ι L _ _ _ _ _ _ _ e hnil Γ l Ht u hl hin hout hc hu hd hHt hl'
    P H₀ H Q T hp hh hQ hT hq ht hlog hsize
  have hd' : 12 ≤ D+10 := by omega
  have hlower : (12 : ℝ) ≤ u + (D+10 : ℕ) :=
    (by exact_mod_cast hd' : (12:ℝ) ≤ (D+10 : ℕ)).trans (le_add_of_nonneg_left hu)
  have hbase : (200:ℝ)^4 ≤ H₀ := by
    calc
      _ ≤ 12^12 := by norm_num
      _ ≤ (u + (D+10 : ℕ))^12 := pow_le_pow_left₀ (by norm_num) hlower _
      _ ≤ (u + (D+10 : ℕ))^(D+10) :=
        pow_le_pow_right₀ (by linarith only [hlower]) hd'
      _ ≤ _ := (le_add_of_nonneg_right zero_le_one).trans ((Real.add_one_le_exp _).trans hsize)
  have hbase' : 200^4 ≤ H₀ := by exact_mod_cast hbase
  have hp' := (Nat.le_self_pow (by decide : 2 ≠ 0) H₀).trans hp
  have hT' := zero_le_one.trans hT
  exact h e hnil Γ l Ht u hl hin hout hc hu hd hHt hl' P H₀ H Q T
    (hbase'.trans hp') (by omega) hp' hh hQ hT (radius_bound hu hq ht hT')
    (room_of_power hu hD (by omega) hq ht hT' hlog hsize)

end ArrayChowla.LocalSieve
end
end

-- Chowla.Extract.Atoms
/-! # Short progression tests pulled back from local words

The only direct estimate needed is the single-atom implication. The
correlation bound then passes to arbitrary closed convex mixtures. The
underlying row is selected once for all t in the short progression. -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3
open scoped BigOperators Classical

namespace ArrayChowla.Extract
open ArrayChowla.Reverse ArrayChowla.Levels ArrayChowla.Raise

variable {N L K s p j : ℕ} {S T : Finset ℕ} {B : ℤ → ℂ} {C : ℕ → ℤ → ℂ}
  {δ τ : ℝ} {W : IntegerWaves}

def Direct (W : IntegerWaves) (s K : ℕ) (δ τ : ℝ) : Prop :=
  ∀ (F U : ℤ → ℂ), (∀ x ∈ window K, ‖F x‖ ≤ 1) → U ∈ W.atoms →
    δ ≤ ‖finiteCorrelation (window K) F U‖ → τ ≤ finiteSupportGowersNorm s (window K) F

/-- This formulation asks only about values inside the original finite word. -/
def HasRows (W : IntegerWaves) (N : ℕ) (S : Finset ℕ) (C : ℕ → ℤ → ℂ) : Prop :=
  ∀ p ∈ S, ∀ b : Fin p, ∃ a ∈ W.toWaves.hull, ∀ n ∈ window N,
    n.toNat % p = b.val → C p n = a (n.toNat / p)

private lemma corr_hull {V : Waves} (F : ℤ → ℂ) (K : ℕ) (r : ℤ → ℕ)
    {a : Word} (ha : a ∈ V.hull) {c : ℝ}
    (h : ∀ U ∈ V.atoms, ‖finiteCorrelation (window K) F (fun t => U (r t))‖ ≤ c) :
    ‖finiteCorrelation (window K) F (fun t => a (r t))‖ ≤ c := by
  let ℓ (U : Word) := finiteCorrelation (window K) F (fun t => U (r t))
  have hℓ : Continuous ℓ := by
    unfold ℓ finiteCorrelation
    simp only [expect_eq_sum_div_card]
    refine Continuous.div_const (continuous_finsetSum _ fun t _ => ?_) _
    exact continuous_const.mul (continuous_apply _).star
  have hlin (u v : ℝ) (x y : Word) :
      ℓ (u • x + v • y) = u • ℓ x + v • ℓ y := by
    simp only [ℓ, finiteCorrelation, Pi.add_apply, Pi.smul_apply, Complex.real_smul,
      Complex.star_def, map_add, map_mul, Complex.conj_ofReal, mul_expect,
      ← expect_add_distrib]
    exact expect_congr rfl fun t _ => by ring
  let A := {U : Word | ‖ℓ U‖ ≤ c}
  have hA : V.atoms ⊆ A := fun U hU => h U hU
  have hc : IsClosed A := isClosed_le hℓ.norm continuous_const
  have hv : Convex ℝ A := by
    intro x hx y hy u v hu hv huv
    change ‖ℓ x‖ ≤ c at hx
    change ‖ℓ y‖ ≤ c at hy
    change ‖ℓ (u • x + v • y)‖ ≤ c
    rw [hlin]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hu, Real.norm_of_nonneg hv]
    linarith only [mul_le_mul_of_nonneg_left hx hu, mul_le_mul_of_nonneg_left hy hv,
      congrArg (fun t : ℝ => t * c) huv]
  exact closedConvexHull_min hA hv hc ha

private lemma congr_pair (hsup : Supported N B) (K p j : ℕ) (x : ℤ) (F G : ℤ → ℂ)
    (he : ∀ t ∈ window K, x + (p:ℤ) * j * t ∈ window N → F t = G t) :
    finiteCorrelation (window K) (slice p j x B) F =
      finiteCorrelation (window K) (slice p j x B) G := by
  unfold finiteCorrelation
  refine expect_congr rfl fun t ht => ?_
  by_cases h : x + (p:ℤ) * j * t ∈ window N
  · rw [he _ ht h]
  · simp only [slice, hsup _ h, zero_mul]

theorem HasRows.detect (hc : HasRows W N S C)
    (hsup : Supported N B) (hB : ∀ x, ‖B x‖ ≤ 1)
    (hs : 0 < s) (hK : 0 < K) (hδ : 0 ≤ δ) (hτ : 0 < τ)
    (hd : Direct W s K δ τ) (hp : p ∈ S) (hp' : 0 < p) (hj : 0 < j) (x : ℤ) :
    Detects s K δ τ (slice p j x B) (slice p j x (C p)) := by
  have hn : (p:ℤ) ≠ 0 := by positivity
  have hr := Int.emod_lt_of_pos x (show 0 < (p:ℤ) by positivity)
  let b : Fin p := ⟨(x % (p:ℤ)).toNat, by omega⟩
  obtain ⟨a, ha, he⟩ := hc _ hp b
  let r (t : ℤ) := (x + (p:ℤ)*j*t).toNat / p
  have heq : finiteCorrelation (window K) (slice p j x B) (slice p j x (C p)) =
      finiteCorrelation (window K) (slice p j x B) (fun t => a (r t)) := by
    refine congr_pair hsup _ _ _ _ _ _ (fun t _ ht => he _ ht ?_)
    apply Nat.cast_injective (R := ℤ)
    rw [Int.natCast_emod, Int.toNat_of_nonneg (mem_Ico.mp ht).1,
      mul_assoc, Int.add_mul_emod_self_left]
    exact (Int.toNat_of_nonneg (Int.emod_nonneg _ hn)).symm
  unfold Detects
  rw [heq, ← le_div_iff₀' (pow_pos hτ (2^s))]
  apply corr_hull _ _ _ ha
  rintro _ ⟨U,hU,rfl⟩
  let V (t : ℤ) := U (x/(p:ℤ) + j*t)
  have hv : V ∈ W.atoms := W.affine _ j hj hU
  have hf : ∀ t ∈ window K, ‖slice p j x B t‖ ≤ 1 := fun _ _ => hB _
  have hw := detects_of_direct hs hK hδ hτ.le hf (fun t _ => W.bound hv t)
    (hd _ _ hf hv)
  have hx : finiteCorrelation (window K) (slice p j x B) (fun t => U (r t)) =
      finiteCorrelation (window K) (slice p j x B) V := by
    refine congr_pair hsup _ _ _ _ _ _ ?_
    intro t _ ht
    unfold r V
    rw [Int.natCast_ediv, Int.toNat_of_nonneg (mem_Ico.mp ht).1,
      mul_assoc, Int.add_mul_ediv_left _ _ hn]
  rw [hx, le_div_iff₀' (pow_pos hτ (2^s))]
  exact hw

/-- A correlation with arbitrary mixtures of local words gives an energy
bound independent of K whenever the single-atom estimate is uniform in K. -/
theorem HasRows.energy (hc : HasRows W N S C)
    (hsup : Supported N B) (hB : ∀ x, ‖B x‖ ≤ 1)
    (hs : 0 < s) (hK : 0 < K) (hδ : 0 ≤ δ) (hτ : 0 < τ)
    (hd : Direct W s K δ τ) (hN : 0 < N) (hS : S.Nonempty) (hT : T.Nonempty)
    (hL : L ≤ N) (hp : ∀ p ∈ S, 0 < p) (hj : ∀ j ∈ T, 0 < j)
    (hspan : ∀ p ∈ S, ∀ j ∈ T, p*j*K ≤ L)
    (hl : 4 * δ ≤ ‖finiteCorrelation (window N) B (fun x => 𝔼 p ∈ S, C p x)‖) :
    2 * (τ^(2^s) * δ) ≤ Extract.energy s K N L S T B :=
  energy_of_corr hsup hN hK hS hT hL hspan hδ hτ.le
    (fun p hp₀ j hj₀ x _ => hc.detect hsup hB hs hK hδ hτ hd hp₀ (hp p hp₀) (hj j hj₀) x) hl

/-- Extend a finite family of words to integer arguments by zero. -/
def extend (v : ∀ _p : S, Fin N → ℂ) (p : ℕ) (n : ℤ) : ℂ :=
  if hp : p ∈ S then
    if hn : 0 ≤ n ∧ n < N then v ⟨p,hp⟩ ⟨n.toNat,by omega⟩ else 0
  else 0

theorem hasRows_of_localRows {v : ∀ _p : S, Fin N → ℂ}
    (h : Raise.LocalRows W.toWaves S N 1 v) : HasRows W N S (extend v) := by
  intro p hp b
  obtain ⟨x,⟨a,ha,rfl⟩,hx⟩ := h ⟨p,hp⟩ b
  refine ⟨a,ha,?_⟩
  intro n hn hb
  obtain ⟨hu,hv⟩ := mem_Ico.mp hn
  let i : Fin N := ⟨n.toNat,by omega⟩
  have hi := hx i hb
  rw [one_smul] at hi
  rw [extend, dite_eq_left hp, dite_eq_left ⟨hu,hv⟩]
  exact hi

end ArrayChowla.Extract
end
end

-- Chowla.Direct.Waves
/-! # The direct estimate for integer waves and local rows -/

noncomputable section

open Finset OAI.Erdos3
open ArrayChowla.Reverse ArrayChowla.Extract
open scoped BigOperators Classical

namespace ArrayChowla.Direct

/-- Any order-connected cut has a half-open representation on a given
finite window, including the case of empty intersection. -/
theorem cut_on_window (M : ℕ) (I : Set ℤ) (hI : I.OrdConnected) :
    ∃ a b : ℕ, a ≤ b ∧ b ≤ M ∧ ∀ x ∈ window M,
      x ∈ I ↔ x ∈ Ico (a : ℤ) (b : ℤ) := by
  let S := (window M).filter fun x => x ∈ I
  by_cases hs : S.Nonempty
  · have hmin := mem_filter.mp (S.min'_mem hs)
    have hmax := mem_filter.mp (S.max'_mem hs)
    have hm := mem_Ico.mp hmin.1
    have hn := mem_Ico.mp hmax.1
    have hlo := S.min'_le _ (S.max'_mem hs)
    refine ⟨(S.min' hs).toNat, (S.max' hs).toNat + 1, by omega, by omega, ?_⟩
    intro x hx
    rw [mem_Ico]
    constructor
    · intro hi
      have h : x ∈ S := mem_filter.mpr ⟨hx, hi⟩
      have := S.min'_le _ h
      have := S.le_max' _ h
      omega
    · intro h
      exact hI.out hmin.2 hmax.2 (Set.mem_Icc.mpr (by omega))
  · refine ⟨0, 0, le_rfl, Nat.zero_le _, ?_⟩
    intro x hx
    have hn : x ∉ I := fun hi => hs ⟨x, mem_filter.mpr ⟨hx, hi⟩⟩
    simp [hn]

/-- Every phased interval piece inherits the direct estimate from the
uncut cyclic tests. -/
theorem exists_source_direct (d : ℕ) (hd : 1 ≤ d) (c : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
      ∀ A : Wave.Source, (∀ u ∈ A.tests, CyclicWitness d c p u) →
      ∀ M : ℕ, 0 < M → Extract.Direct A.integer (d + 1) M
        (Real.exp (-p)) (Real.exp (-((p + C) ^ C))) := by
  obtain ⟨C, hC, hdet⟩ := exists_cut_transfer d hd c
  refine ⟨C, hC, ?_⟩
  intro p hp A hA M hM F U hF hU hc
  let : NeZero M := ⟨hM.ne'⟩
  obtain ⟨u,hu,z,hz,I,hI,he⟩ := hU
  obtain ⟨a,b,hab,hb,hmem⟩ := cut_on_window M I hI
  let V (x : ℤ) := u x * finiteIndicator (Ico (a : ℤ) (b : ℤ)) x
  have heq : finiteCorrelation (window M) F U = star z * finiteCorrelation (window M) F V := by
    rw [finiteCorrelation, finiteCorrelation, mul_expect]
    apply expect_congr rfl
    intro x hx
    rw [he, hmem x hx]
    unfold V finiteIndicator
    by_cases h : x ∈ Ico (a : ℤ) (b : ℤ)
    · rw [ite_eq_left h, ite_eq_left h, mul_one, star_mul]
      ring
    · rw [ite_eq_right h, ite_eq_right h, mul_zero, star_zero, mul_zero, mul_zero]
  rw [heq, norm_mul, norm_star, hz, one_mul] at hc
  exact hdet p hp u (hA u hu) M a b hab hb F hF hc

/-- The same local input to the short-grid method also yields long
row powers directly in the regime N = P M. -/
theorem rows_of_hasRows {W : Raise.IntegerWaves} {s M P N : ℕ} {T : Finset ℕ}
    {B : ℤ → ℂ} {C : ℕ → ℤ → ℂ} {δ τ : ℝ}
    (hC : HasRows W N T C)
    (hs : 0 < s) (hP : 0 < P) (hM : 0 < M) (hN : N = P * M)
    (hT : T.Nonempty) (hj : ∀ j ∈ T, P ≤ j ∧ j < 2 * P)
    (hB : Supported N B) (hBu : ∀ x, ‖B x‖ ≤ 1) (hδ : 0 ≤ δ) (hτ : 0 < τ)
    (hd : Extract.Direct W s M δ τ)
    (hc : 4 * δ ≤ ‖finiteCorrelation (window N) B (fun x => 𝔼 j ∈ T, C j x)‖) :
    τ ^ (2 ^ s) * δ ≤ rows s M T B := by
  have hj' (j) (h : j ∈ T) : 0 < j ∧ N ≤ j * M ∧ j * M ≤ 2 * N := by
    obtain ⟨hlo, hhi⟩ := hj j h
    rw [hN, ← mul_assoc]
    exact ⟨hP.trans_le hlo, Nat.mul_le_mul_right M hlo, Nat.mul_le_mul_right M hhi.le⟩
  refine rows_of_detects hB (hN.symm ▸ Nat.mul_pos hP hM) hT hj' hτ.le ?_ hc
  intro j h b _
  have he (U : ℤ → ℂ) : Extract.slice j 1 b U = fun y => U ((b : ℤ) + j * y) := by
    funext y
    simp [Extract.slice]
  simpa only [he] using
    hC.detect hB hBu hs hM hδ hτ hd h (hj' j h).1 (j := 1) Nat.zero_lt_one (b : ℤ)

end ArrayChowla.Direct
end
