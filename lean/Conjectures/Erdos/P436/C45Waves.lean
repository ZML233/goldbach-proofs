import Mathlib
import Conjectures.Erdos.P436.C40Raising
import Conjectures.Erdos.P436.C43Minimax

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

-- Chowla.Waves.Moving
/-! # Averaging over the start of a block -/

noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
open scoped Classical ComplexConjugate BigOperators
namespace Chowla.Wave
open Levels Levels.Harmonic Raise

variable {W : Waves} {H X : ℕ} {a : Word}

private theorem scaled_sum {ι : Type*} (s : Finset ι) (F : ι → Word)
    (h : ∀ i ∈ s, F i ∈ W.atoms) : W.Scaled s.card (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Waves.Scaled.zero W 0)
  | @insert x s hx ih =>
    rw [sum_insert hx, card_insert_of_notMem hx, Nat.cast_succ, add_comm (s.card:ℝ)]
    exact (Waves.Scaled.atom (h x (mem_insert_self ..))).add
      (ih fun i hi => h _ (mem_insert_of_mem hi)) zero_le_one (Nat.cast_nonneg _)

def bunch (S : Finset ℕ) (H : ℕ) (w : ℕ → Word) : Word :=
  ∑ x ∈ S, plant x H (w x)

theorem bunch_apply (S : Finset ℕ) (H : ℕ) (w : ℕ → Word) (n : ℕ) :
    bunch S H w n = ∑ x ∈ S, plant x H (w x) n := by
  simp [bunch, Finset.sum_apply]

/-- At most 2H starts can affect an aligned H-block. -/
theorem aligned_bunch (S : Finset ℕ) (H : ℕ) (w : ℕ → Word)
    (hw : ∀ x ∈ S, plant x H (w x) ∈ W.atoms) :
    W.Aligned H (2 * (H:ℝ)) (bunch S H w) where
  nonneg := by positivity
  at_zero := by simp [bunch_apply,plant]
  read i := by
    let T := S ∩ Ico (i*H-H) ((i+1)*H)
    have hT : T.card ≤ 2*H := by
      apply (card_le_card (inter_subset_right (s₁ := S) (s₂ := Ico (i*H-H) ((i+1)*H)))).trans
      rw [Nat.card_Ico, Nat.add_mul,one_mul]
      omega
    have hsub : T ⊆ S := inter_subset_left
    have he : cut (i*H) ((i+1)*H) (bunch S H w) =
        cut (i*H) ((i+1)*H) (bunch T H w) := by
      funext n
      unfold cut
      split
      · rename_i hn
        rw [bunch_apply, bunch_apply]
        symm
        refine sum_subset hsub fun x hx hx' => ?_
        simp only [T, mem_inter, hx, true_and, mem_Ico] at hx'
        exact ite_eq_right (by omega : ¬ (x < n ∧ n ≤ x+H))
      rfl
    rw [he]
    exact ((scaled_sum T (fun x => plant x H (w x))
      (fun x hx => hw x (hsub hx))).restrict _ _).mono (by positivity) (by exact_mod_cast hT)

/-- The arithmetic weight m is a sum of terminal interval cutoffs. -/
def timesIndex (N : ℕ) (a : Word) : Word := ∑ k ∈ range N, cut k N a

theorem timesIndex_apply {n N : ℕ} (hn : n ≤ N) (a : Word) :
    timesIndex N a n = n * a n := by
  rw [timesIndex, Finset.sum_apply]
  simp only [cut,hn,and_true,← sum_filter]
  have hf : (range N).filter (fun k => k < n) = range n := by
    ext k
    simp only [mem_filter, mem_range]
    omega
  rw [hf, sum_const, card_range, nsmul_eq_mul]

theorem timesIndex_zero {n N : ℕ} (hn : N < n) (a : Word) :
    timesIndex N a n = 0 := by
  simp [timesIndex, Finset.sum_apply, cut, not_le.mpr hn]

theorem aligned_timesIndex (N : ℕ) {K : ℝ} (h : W.Aligned H K a) :
    W.Aligned H (N*K) (timesIndex N a) := by
  simpa only [timesIndex, sum_const, card_range, nsmul_eq_mul] using
    (Waves.Aligned.sum (range N) (w := fun _ => K) (v := fun k => cut k N a)
      (fun k _ => h.cut_mem k _))

theorem ip_timesIndex (N : ℕ) (f a : Word) : ip f (timesIndex N a) =
    ∑ n ∈ Ioc 0 N, f n * conj (a n) := by
  rw [ip, tsum_eq_sum (s := Ioc 0 N)]
  · apply sum_congr rfl
    intro n hn
    obtain ⟨hn, hN⟩ := mem_Ioc.mp hn
    rw [timesIndex_apply hN, map_mul, map_natCast]
    have h : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  intro n hn
  by_cases h : n = 0
  · simp [h]
  rw [mem_Ioc] at hn
  simp [timesIndex_zero (by omega : N < n)]

theorem ip_bunch {N : ℕ} (S : Finset ℕ) (H : ℕ) (w : ℕ → Word)
    (hs : ∀ x ∈ S, x + H ≤ N) (f : Word) :
    ip f (timesIndex N (bunch S H w)) =
      ∑ x ∈ S, ∑ i : Fin H, f (x+i.val+1) * conj (w x i.val) := by
  simp only [ip_timesIndex, bunch_apply, map_sum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [← sum_subset (show Ioc x (x+H) ⊆ Ioc 0 N from Ioc_subset_Ioc (Nat.zero_le x) (hs x hx))]
  · symm
    refine sum_bij (fun i _ => x+i.val+1) ?_ ?_ ?_ ?_
    · intro i _
      rw [mem_Ioc]
      omega
    · intro i _ j _ hij
      exact Fin.ext (by omega)
    · intro n hn
      rw [mem_Ioc] at hn
      exact ⟨⟨n-x-1, by omega⟩, mem_univ _, by dsimp; omega⟩
    · intro i _
      simp [plant, show x+i.val+1 ≤ x+H by omega, show x+i.val+1-x-1 = i.val by omega]
  · intro n _ hn
    rw [mem_Ioc] at hn
    simp [plant,hn]

theorem moving_to_best (S : Finset ℕ) (hX : H ≤ X) (hH : 0 < H)
    (hs : ∀ x ∈ S, X ≤ x ∧ x < 2*X+1)
    (w : ℕ → Word) (hw : ∀ x ∈ S, plant x H (w x) ∈ W.atoms) (f : Word) :
    (∑ x ∈ S, ∑ i : Fin H, f (x+i.val+1) * conj (w x i.val)).re ≤
      6 * (X:ℝ) * H * best W f (3*X/2) H 1 := by
  let a := timesIndex (3*X) (bunch S H w)
  have ha : W.Aligned H (↑(3*X:ℕ) * (2 * (H:ℝ))) a :=
    aligned_timesIndex _ (aligned_bunch _ _ _ hw)
  have hwin : InWindow (3*(X:ℝ)/2) 1 a := by
    intro n hn
    have hN : n ≤ 3*X := le_of_not_gt fun h => hn (timesIndex_zero h _)
    have hlow : X < n := by
      by_contra! h
      apply hn
      rw [show a = timesIndex (3*X) (bunch S H w) from rfl, timesIndex_apply hN, bunch_apply]
      refine mul_eq_zero_of_right _ ?_
      apply sum_eq_zero
      intro x hx
      have := (hs x hx).1
      exact ite_eq_right (by omega : ¬ (x < n ∧ n ≤ x+H))
    rw [Real.rpow_one]
    have h1 : (X:ℝ) < n := by exact_mod_cast hlow
    have h2 : (n:ℝ) ≤ 3*X := by exact_mod_cast hN
    constructor <;> linarith
  have h := ip_le_cost_mul_best (f := f) hH hwin ha
  dsimp [a] at h
  rw [ip_bunch _ _ _ (fun x hx => by have := hs x hx; omega)] at h
  push_cast at h
  linarith only [h]

end Chowla.Wave
end
end

-- Chowla.Waves.Prefix
noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
open scoped Classical ComplexConjugate BigOperators
namespace Chowla.Wave
open Levels Levels.Harmonic Raise

open Law

def weighted {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀] (P : ℕ) : Word := fun n => ↑(markMean P 0 n) * signalAt n

end Chowla.Wave
end
end

-- Chowla.Waves.Across
noncomputable section
open Filter Finset
namespace Chowla
namespace Law.Cut

def sig (u : Cut) (N : ℕ) : Signal where
  value := fun n => u.y N n
  phase := fun p => if p = 0 then 1 else ↑(L p)
  bound n := by simpa using u.unit N n
  unit p := by
    split
    · simp
    next h => simpa using abs_L_eq (Nat.pos_of_ne_zero h)

theorem at_pos (u : Cut) (N : ℕ) {n : ℕ} (hn : 0 < n) :
    @signalAt _ (Chowla.Signal.profile (u.sig N)) n = ↑(u.y N n) := by
  change (if n = 0 then (0:ℂ) else ↑(u.y N n)) = _
  rw [ite_eq_right hn.ne']

theorem finite_acts (u : Cut) (H : ℕ) :
    ∀ᶠ N in atTop, ∀ p : ℕ, p.Prime → p ≤ H → ∀ n,
      @signalAt _ (Chowla.Signal.profile (u.sig N)) (p*n) = @rot _ (Chowla.Signal.profile (u.sig N)) p * @signalAt _ (Chowla.Signal.profile (u.sig N)) n := by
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

def MarkedDecay (u : Cut) (A : Source) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ P : ℕ in atTop,
    Across fun N X => best A.system (@weighted _ (Chowla.Signal.profile (u.sig N)) P) X P 1 ≤ ε

end Wave
end Chowla
end

-- Chowla.Waves.Energy
noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
open scoped Classical ComplexConjugate BigOperators
namespace Chowla.Wave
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

theorem weighted_cs {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀] (hs : Window S 256) (ha : ∀ n, n ∉ S → a n = 0) (H : ℕ) :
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

theorem weighted_norm {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀] {δ : ℝ} (hd : 0 < δ)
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

end Chowla.Wave
end
end

-- Chowla.Waves.Upper
noncomputable section
open Filter Finset
namespace Chowla.Wave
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

end Chowla.Wave
end

-- Chowla.Waves.Scores
noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
open scoped Classical ComplexConjugate BigOperators
namespace Chowla.Wave
open Levels Levels.Harmonic Raise

open Law

def scores (u : Cut) {D : Type*} [Fintype D] [Nonempty D] (P : ℕ)
    (U : D → ℤ → ℂ) : Obs :=
  waveMax (fun d i => conj (U d (i:Fin P).val)) (markMean P) u.y

variable {D : Type*} [Fintype D] [Nonempty D] {A : Source} {P : ℕ} {U : D → ℤ → ℂ}

theorem scores_realized (u : Cut) (N : ℕ) (hU : ∀ d, U d ∈ A.tests) (x : ℕ) (P : ℕ) :
    ∃ w : Word, plant x P w ∈ A.system.atoms ∧
      ∑ i : Fin P, @weighted _ (Chowla.Signal.profile (u.sig N)) P (x+i.val+1)*conj (w i.val) = (scores u P U N (x+1) : ℂ) := by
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
    (hb : Across fun N Z => best A.system (@weighted _ (Chowla.Signal.profile (u.sig N)) P) Z P 1 ≤ ε) :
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
  have h := moving_to_best (Ico X M) hX hP hs w (fun x _ => hw x) (@weighted _ (Chowla.Signal.profile (u.sig N)) P)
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

end Chowla.Wave
end
end

-- Chowla.Waves.Detection
noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
open scoped Classical ComplexConjugate BigOperators
namespace Chowla.Wave
open Levels Levels.Harmonic Raise

open Law Sieve

theorem MarkedDecay.tests {A : Source} {u : Cut} (h : MarkedDecay u A) :
    Sieve.MarkedTests u (fun U => U ∈ A.tests) := h.maximal u

def Detectors (u : Cut) : Prop :=
  ∀ j : ℕ, 2 ≤ j → ∀ δ : ℝ, 0 < δ →
    ∃ (κ : ℝ) (A : Source), 0 < κ ∧
      (∀ᶠ P : ℕ in atTop, InverseOn j P δ κ (fun U => U ∈ A.tests)) ∧ MarkedDecay u A

theorem Detectors.waveDetection {u : Cut} (hd : Detectors u) (j : ℕ) (hj : 2 ≤ j) :
    Sieve.WaveDetection u j := by
  refine Sieve.waveDetection_of_inverse fun δ hδ => ?_
  obtain ⟨κ,A,hκ,hinv,hm⟩ := hd j hj δ hδ
  exact ⟨κ, (fun U => U ∈ A.tests), hκ, ⟨_,A.zero⟩, fun _ h => A.bound h,hinv,hm.tests⟩

theorem shifted (u : Cut) (hr : Recovery u) (hd : Detectors u) :
    ∀ s : Finset ℕ, s.Nonempty → correlation u s = 0 :=
  shifted_of_recovery_waves u hr hd.waveDetection

end Chowla.Wave
end
end

-- Chowla.LocalSieve.Parseval
/-! # Prime Parseval with the actual line lengths -/

noncomputable section
noncomputable section

open Finset Chowla.Law Chowla.Minimax
open scoped ComplexConjugate BigOperators
namespace Chowla.LocalSieve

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

end Chowla.LocalSieve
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

open Finset Chowla.Law Chowla.Minimax
open scoped BigOperators
namespace Chowla.LocalSieve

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

end Chowla.LocalSieve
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
open Finset Chowla.Law Chowla.Minimax
open scoped BigOperators
namespace Chowla.LocalSieve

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

end Chowla.LocalSieve
end
end

-- Chowla.LocalSieve.Budget
/-! # Exceptional fraction in terms of the original lengths

The prime count is supplied by the elementary dyadic lower bound.
All constants and numerical size hypotheses are explicit.
-/

noncomputable section

noncomputable section
open Finset Chowla.Law Chowla.Minimax
open scoped BigOperators
namespace Chowla.LocalSieve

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

end Chowla.LocalSieve
end
end

-- Chowla.Ladder.Spacing
/-! # Thresholds at consecutive lengths

An integer version of the lower spacing condition suffices. For each
fixed exponent c between zero and one, all sufficiently large lengths
simultaneously have the required drop for every admissible next length.
-/

noncomputable section
noncomputable section

open Filter
open scoped Topology

namespace Chowla.Ladder

def triple (H : ℕ) : ℝ := Real.log (Real.log (Real.log (H:ℝ)))

/-- The threshold δ(H), with κ = c/100. -/
def threshold (c : ℝ) (H : ℕ) : ℝ := triple H ^ (-(c/100))

theorem triple_tendsto : Tendsto triple atTop atTop :=
  Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))

theorem threshold_tendsto {c : ℝ} (hc : 0 < c) :
    Tendsto (threshold c) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by positivity : 0 < c/100)).comp triple_tendsto

theorem threshold_z (c : ℝ) {H : ℕ} (ht : 0 < triple H) :
    z (threshold c H) = triple H ^ c := by
  rw [z,threshold,Real.rpow_neg ht.le,one_div,inv_inv,
    ← Real.rpow_mul_natCast ht.le]
  congr 1
  norm_num

/-- A lower bound on the fourth logarithm of the next length. -/
theorem fourth_lower {H ℓ : ℕ} (hH : 0 < H) (hl : H ≤ (2*ℓ)^15)
    (h₁ : 120 ≤ Real.log (H:ℝ))
    (h₂ : 60 ≤ Real.log (Real.log (H:ℝ))) (h₃ : 2 ≤ triple H) :
    0 < triple (2^ℓ*H) ∧ triple H / 2 ≤ Real.log (triple (2^ℓ*H)) := by
  have hℓ : 0 < ℓ := by
    by_contra! he
    have hz : ℓ = 0 := by omega
    simp [hz] at hl
    omega
  have hlog : 1/2 ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at this
    linarith
  have hnew : (ℓ:ℝ)/2 ≤ Real.log (↑(2^ℓ*H):ℝ) := by
    push_cast
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow]
    linarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg ℓ)]
  have hq : Real.log (H:ℝ) ≤ 15 * Real.log (2*(ℓ:ℝ)) := by
    have hs : (H:ℝ) ≤ (2*(ℓ:ℝ))^15 := by exact_mod_cast hl
    have := Real.log_le_log (by positivity) hs
    rw [Real.log_pow] at this
    simpa using this
  have h₄ : Real.log (H:ℝ) / 30 ≤ Real.log (Real.log (↑(2^ℓ*H):ℝ)) := by
    have hs := Real.log_le_log (by positivity) hnew
    have he : Real.log ((ℓ:ℝ)/2) = Real.log (2*(ℓ:ℝ)) - Real.log 4 := by
      rw [show (ℓ:ℝ)/2 = 2*ℓ / (4:ℝ) by ring,Real.log_div (by positivity) (by norm_num)]
    rw [he] at hs
    linarith [Real.log_le_self (by norm_num : (0:ℝ) ≤ 4)]
  have h₅ : Real.log (Real.log (H:ℝ)) / 2 ≤ triple (2^ℓ*H) := by
    have hs := Real.log_le_log (by linarith) h₄
    rw [Real.log_div (by linarith) (by norm_num)] at hs
    unfold triple
    linarith [Real.log_le_self (by norm_num : (0:ℝ) ≤ 30)]
  refine ⟨by linarith,?_⟩
  have hs := Real.log_le_log (by linarith) h₅
  rw [Real.log_div (by linarith) (by norm_num)] at hs
  change triple H - Real.log 2 ≤ _ at hs
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem threshold_spacing {c : ℝ} (hc : 0 < c) (hc' : c < 1) :
    ∀ᶠ H : ℕ in atTop, ∀ ℓ : ℕ, H ≤ (2*ℓ)^15 →
      threshold c (2^ℓ*H) ≤ goal (threshold c H) := by
  have hsmall := ((tendsto_rpow_neg_atTop (sub_pos.mpr hc')).comp triple_tendsto).eventually
    (gt_mem_nhds (by positivity : 0 < c/100))
  have hlog := Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_gt_atTop 0,hlog.eventually_ge_atTop 120,
    (Real.tendsto_log_atTop.comp hlog).eventually_ge_atTop 60,
    triple_tendsto.eventually_ge_atTop 2,hsmall] with H hH h₁ h₂ h₃ h₄
  intro ℓ hℓ
  obtain ⟨ht,hb⟩ := fourth_lower hH hℓ h₁ h₂ h₃
  have hp : 0 < triple H := by linarith
  change triple H ^ (-(1-c)) < c/100 at h₄
  have hz : triple H ^ c ≤ c/100 * triple H := by
    calc
      _ = triple H ^ (-(1-c)) * triple H := by
        rw [← Real.rpow_add_one hp.ne']
        congr 1
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h₄.le hp.le
  rw [goal,threshold_z c hp,threshold,Real.rpow_def_of_pos ht]
  apply Real.exp_le_exp.mpr
  linarith [mul_le_mul_of_nonneg_left hb hc.le]

/-- The single threshold for every iteration, independent of the
number of subsequent steps. -/
structure Ready (c : ℝ) (H : ℕ) : Prop where
  small : Small (threshold c H)
  next : ∀ ℓ : ℕ, H ≤ (2*ℓ)^15 → threshold c (2^ℓ*H) ≤ goal (threshold c H)

theorem always_ready {c : ℝ} (hc : 0 < c) (hc' : c < 1) :
    ∀ᶠ H : ℕ in atTop, Ready c H := by
  filter_upwards [threshold_spacing hc hc',triple_tendsto.eventually_gt_atTop 0,
    (threshold_tendsto hc).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/1000))]
      with H hn ht hs
  exact ⟨⟨Real.rpow_pos_of_pos ht _,hs.le⟩,hn⟩

theorem Ready.half {c : ℝ} {H ℓ : ℕ} (D : Ready c H) (hl : H ≤ (2*ℓ)^15) :
    threshold c (2^ℓ*H) ≤ threshold c H / 2 := by
  have h := D.next ℓ hl
  linarith [Small.goal_le_loss (threshold c H),D.small.loss_small,D.small.pos]

end Chowla.Ladder
end
end

-- Chowla.Ladder.Route
/-! # Selecting the integer block lengths

In the backward construction we take the integer target
(log₂ T rounded down)^15. The actual aligned lengths, constructed
forwards, lie in the upper half of each target interval.
-/

noncomputable section
noncomputable section

open Filter

namespace Chowla.Ladder

/-- Integer spacing inequalities for an actual change H → 2^ℓ H. -/
structure Gap (H ℓ : ℕ) : Prop where
  lower : H ≤ (2*ℓ)^15
  upper : ℓ^15 ≤ 2*H

theorem Gap.bounds {H ℓ : ℕ} (g : Gap H ℓ) :
    (H:ℝ)^(1/15:ℝ)/2 ≤ ℓ ∧ (ℓ:ℝ) ≤ 3*(H:ℝ)^(1/15:ℝ) := by
  have hpow (x : ℝ) (hx : 0 ≤ x) : (x^15)^(1/15:ℝ) = x := by
    rw [← Real.rpow_natCast_mul hx]
    norm_num
  constructor
  · have hh : (H:ℝ) ≤ (2*(ℓ:ℝ))^15 := by exact_mod_cast g.lower
    have hle := Real.rpow_le_rpow (Nat.cast_nonneg _) hh (by norm_num : (0:ℝ) ≤ 1/15)
    rw [hpow _ (by positivity)] at hle
    linarith
  · have hh : (ℓ:ℝ)^15 ≤ 2*(H:ℝ) := by exact_mod_cast g.upper
    have hle := Real.rpow_le_rpow (by positivity) hh (by norm_num : (0:ℝ) ≤ 1/15)
    rw [hpow _ (by positivity),Real.mul_rpow (by norm_num) (Nat.cast_nonneg H)] at hle
    have ht : (2:ℝ)^(1/15:ℝ) ≤ 3 := by
      refine le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
        (by norm_num : (1/15:ℝ) ≤ 1)) ?_
      norm_num
    exact hle.trans (mul_le_mul_of_nonneg_right ht (by positivity))

inductive Route (H₀ : ℕ) : ℕ → Prop
  | start : Route H₀ H₀
  | extend {H ℓ : ℕ} (before : Route H₀ H) (gap : Gap H ℓ) : Route H₀ (2^ℓ*H)

theorem Route.mono {H₀ H : ℕ} (r : Route H₀ H) : H₀ ≤ H := by
  induction r with
  | start => exact le_rfl
  | extend r g ih => exact ih.trans (Nat.le_mul_of_pos_left _ (by positivity))

theorem large_log_power :
    ∀ᶠ q : ℕ in atTop, 4*q^30 ≤ 2^q := by
  have ho := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) 30
    (by norm_num : (1:ℝ) < 2)).def (by norm_num : (0:ℝ) < 1/4)
  filter_upwards [ho] with q h
  simp only [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (Nat.cast_nonneg q : 0 ≤ (q:ℝ)) 30),
    abs_of_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) _)] at h
  have hh : (4:ℝ)*q^30 ≤ 2^q := by linarith
  exact_mod_cast hh

private theorem last_step {q H T : ℕ} (hq : q = Nat.log 2 T)
    (hT : 0 < T) (hH : 0 < H)
    (hsmall : 4*q^30 ≤ 2^q) (hh : H ≤ q^15) (hh' : q^15 < 2*H) :
    ∃ ℓ : ℕ, Gap H ℓ ∧ 2^ℓ*H ≤ T ∧ T < 2*(2^ℓ*H) := by
  have hp : 2^q ≤ T := by rw [hq]; exact Nat.pow_log_le_self 2 hT.ne'
  have hm : 4*H^2 ≤ T := by
    have hq' : H^2 ≤ q^30 := by
      simpa only [← pow_mul] using Nat.pow_le_pow_left hh 2
    exact (Nat.mul_le_mul_left 4 hq').trans (hsmall.trans hp)
  have hle : H ≤ T := by nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) H]
  let ℓ := Nat.log 2 (T/H)
  have hpos := Nat.div_pos hle hH
  have hu : 2^ℓ * H ≤ T :=
    (Nat.le_div_iff_mul_le hH).mp (Nat.pow_log_le_self 2 hpos.ne')
  have hl : T < 2 * (2^ℓ * H) := by
    have ht := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (T/H)
    convert (Nat.div_lt_iff_lt_mul hH).mp ht using 1
    dsimp [ℓ]
    ring
  have hℓ : ℓ ≤ q := by
    rw [hq]
    exact Nat.log_mono_right (Nat.div_le_self T H)
  have hqℓ : q < 2*ℓ := by
    have hpow : T < 2^(2*ℓ) := by
      apply lt_of_mul_lt_mul_right _ (Nat.zero_le T)
      calc
        _ = T^2 := by ring
        _ < (2*(2^ℓ*H))^2 := Nat.pow_lt_pow_left hl (by decide)
        _ = 2^(2*ℓ) * (4*H^2) := by rw [mul_comm 2 ℓ,pow_mul]; ring
        _ ≤ _ := Nat.mul_le_mul_left _ hm
    rw [hq]
    exact Nat.log_lt_of_lt_pow hT.ne' hpow
  exact ⟨ℓ,⟨hh.trans (Nat.pow_le_pow_left hqℓ.le 15),
    (Nat.pow_le_pow_left hℓ 15).trans hh'.le⟩,hu,hl⟩

/-- Every sufficiently large target admits an actual finite sequence
starting below the original input length. The lower cutoff A is arbitrary
and stays independent of the number of steps. -/
theorem route_to_target {A h : ℕ} (ha : 1 ≤ A) (hh : 2^A ≤ h)
    (hg : ∀ q ≥ A, 4*q^30 ≤ 2^q) (T : ℕ) (ht : A ≤ T) :
    ∃ H₀ H : ℕ, A ≤ H₀ ∧ H₀ ≤ h ∧ Route H₀ H ∧ H ≤ T ∧ T < 2*H := by
  induction T using Nat.strong_induction_on with
  | ind T ih =>
    by_cases hle : T ≤ h
    · exact ⟨T,T,ht,hle,.start,le_rfl,by omega⟩
    let q := Nat.log 2 T
    have hq : A ≤ q := Nat.le_log_of_pow_le (by decide) (hh.trans (by omega))
    have hq' : 0 < q := by omega
    have hsmall := hg q hq
    have hT : 0 < T := by omega
    have ht' : A ≤ q^15 := hq.trans (Nat.le_self_pow (by decide) _)
    have hprev : q^15 < T := by
      have hp : 2^q ≤ T := Nat.pow_log_le_self 2 hT.ne'
      have hval : q^15 ≤ q^30 := Nat.pow_le_pow_right hq' (by decide)
      omega
    obtain ⟨H₀,H,h₁,h₂,r,h₃,h₄⟩ := ih _ hprev ht'
    have hH := ha.trans (h₁.trans r.mono)
    obtain ⟨ℓ,g,hu,hl⟩ := last_step rfl hT hH hsmall h₃ h₄
    exact ⟨H₀,2^ℓ*H,h₁,h₂,.extend r g,hu,hl⟩

end Chowla.Ladder
end
end

-- Chowla.Direct.Waves
/-! # The direct estimate for integer waves and local rows -/

noncomputable section

open Finset OAI.Erdos3
open Chowla.Reverse Chowla.Extract
open scoped BigOperators Classical

namespace Chowla.Direct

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

end Chowla.Direct
end
