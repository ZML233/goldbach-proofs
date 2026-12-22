import Mathlib
import Conjectures.Erdos.P436.A10SampleEstimate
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

-- AffineElliott.Outer
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
open Chowla (Signal signalAt)
open Chowla.Ladder (Spot R)

def PrimeAction (X : ℕ → ℝ) (s : ℕ → Signal) (γ : ℝ) : Prop :=
  ∀ᶠ i in atTop, ∀ p : ℕ, p.Prime → (p:ℝ) ≤ exp ((log (X i))^γ) →
    ∀ n : ℕ, 0 < n → (s i).value (p*n) = (s i).phase p * (s i).value n

def TwistSavings (X : ℕ → ℝ) (s : ℕ → Signal) (c : ℝ) : Prop :=
  ∀ A : ℝ, 1 ≤ A → ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop,
    ∀ q : ℕ, [NeZero q] → (q:ℝ) ≤ (log (X i))^A →
    ∀ χ : DirichletCharacter ℂ q, ∀ t : ℝ, |t| ≤ (X i)^A →
    ∀ y : ℝ, 0 < y → |log y - log (X i)| ≤ A * (R (X i))^2 →
    ‖∑ n ∈ Ioc 0 ⌊y⌋₊, (s i).value n * χ n * (n:ℂ)^((t:ℂ)*Complex.I)‖ ≤
      C * y / (log (X i))^c

def ArrayControl (X : ℕ → ℝ) (s : ℕ → Signal) : Prop :=
  Tendsto X atTop atTop ∧ (∃ γ : ℝ, 0 < γ ∧ PrimeAction X s γ) ∧
    ∃ c : ℝ, 0 < c ∧ TwistSavings X s c

variable {X : ℕ → ℝ} {s : ℕ → Signal} {γ c : ℝ}

theorem fixed_action_of_primes {r : ℕ → ℕ → ℂ}
    (hp : ∀ p : ℕ, p.Prime → ∃ w : ℕ → ℂ, ∀ᶠ i in atTop,
      ‖w i‖ = 1 ∧ ∀ n, 0 < n → r i (p*n) = w i * r i n) :
    ∃ ω, FixedDilations r ω := by
  have h (d : ℕ) : ∃ w : ℕ → ℂ, 0 < d → ∀ᶠ i in atTop,
      ‖w i‖ = 1 ∧ ∀ n, 0 < n → r i (d*n) = w i * r i n := by
    induction d using Nat.recOnMul with
    | zero => exact ⟨1, by omega⟩
    | one => exact ⟨1, by simp⟩
    | prime p h => exact (hp p h).imp fun _ hw _ => hw
    | mul a b ha hb =>
      obtain ⟨u,hu⟩ := ha
      obtain ⟨v,hv⟩ := hb
      refine ⟨fun i => u i * v i,fun hd => ?_⟩
      obtain ⟨ha',hb'⟩ := show 0 < a ∧ 0 < b from by
        constructor <;> by_contra! hz <;> simp [show _ = 0 from Nat.eq_zero_of_le_zero hz] at hd
      filter_upwards [hu ha',hv hb'] with i h₁ h₂
      refine ⟨by rw [norm_mul,h₁.1,h₂.1,one_mul],fun n hn => ?_⟩
      rw [Nat.mul_assoc,h₁.2 _ (Nat.mul_pos hb' hn),h₂.2 n hn,mul_assoc]
  choose w hw using h
  exact ⟨fun i d => w d i,hw⟩

theorem prime_action_fixed (hX : Tendsto X atTop atTop)
    (hγ : 0 < γ) (h : PrimeAction X s γ) :
    ∃ ω, FixedDilations (fun i => (s i).value) ω := by
  apply fixed_action_of_primes
  intro p hp
  have he := tendsto_exp_atTop.comp ((tendsto_rpow_atTop hγ).comp (tendsto_log_atTop.comp hX))
  refine ⟨fun i => (s i).phase p,?_⟩
  filter_upwards [h,he.eventually_ge_atTop p] with i hi hl
  exact ⟨@Signal.unit (s i) p,hi p hp hl⟩

theorem eventually_log_multiple {γ : ℝ} (hγ : 0 < γ) {A : ℝ} (hA : 0 < A) :
    ∀ᶠ X : ℝ in atTop, A * R X ≤ (log X)^γ := by
  have ho := (isLittleO_log_rpow_rpow_atTop 1 hγ).def (inv_pos.mpr hA)
  filter_upwards [tendsto_log_atTop.eventually ho,
    tendsto_log_atTop.eventually_gt_atTop 0] with x hx hl
  change ‖log (log x) ^ (1:ℝ)‖ ≤ A⁻¹ * ‖(log x)^γ‖ at hx
  rw [rpow_one,norm_of_nonneg (rpow_nonneg hl.le γ),← div_eq_inv_mul] at hx
  exact (mul_comm _ _).le.trans ((le_div_iff₀ hA).mp ((le_abs_self _).trans hx))

theorem nearby_logs (A : ℕ) : ∀ᶠ X : ℝ in atTop,
    ∀ x : ℝ, 1 < x → |log x - log X| ≤ A * R X →
      log X / 2 ≤ log x ∧ log x ≤ 2 * log X ∧ R x ≤ 2 * R X := by
  filter_upwards [eventually_log_multiple (γ:=1) zero_lt_one
      (A:=2*(A:ℝ)+1) (by positivity),
    Chowla.Ladder.R_tendsto.eventually_ge_atTop 1,
    tendsto_log_atTop.eventually_gt_atTop 0] with X h hR hX
  rw [rpow_one] at h
  intro x hx hd
  rw [abs_le] at hd
  have hu : log x ≤ 2 * log X := by linarith
  refine ⟨by linarith,hu,?_⟩
  have hh := Real.log_le_log (log_pos hx) hu
  rw [log_mul (by norm_num) hX.ne'] at hh
  unfold R at *
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

end
end AffineElliott
end

-- AffineElliott.Missing
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
open Chowla (Signal)
variable {y α c ε A D X : ℝ} {f B : ℕ → ℂ}

structure PhaseSite where
  cutoff : ℝ
  f : ℕ → ℂ
  B : ℕ → ℂ
  phase : Phase f
  bounded : ∀ n, 0 < n → ‖B n‖ ≤ 1

def PhaseSite.admissible (s : PhaseSite) (X α : ℝ) : Prop :=
  exp ((log X)^α) ≤ s.cutoff ∧ s.cutoff ≤ X

def PhaseSite.value (s : PhaseSite) := marked s.cutoff s.f s.B

theorem marked_bound (hf : ∀ n, 0 < n → ‖f n‖ ≤ 1) (hb : ∀ n, 0 < n → ‖B n‖ ≤ 1)
    (y : ℝ) (n : ℕ) : ‖marked y f B n‖ ≤ 1 := by
  by_cases h : n = 0
  · simp [h,marked,positivePart]
  obtain ⟨u,v⟩ := parts_pos y (Nat.pos_of_ne_zero h)
  simp only [marked,positivePart,ite_eq_right h,norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (hb _ v)).trans (hf _ u)

theorem PhaseSite.bound (s : PhaseSite) (n : ℕ) : ‖s.value n‖ ≤ 1 :=
  marked_bound s.phase.1.2.1 s.bounded _ _

theorem PhaseSite.acts (s : PhaseSite) {d n : ℕ} (hd : 0 < d) (hy : (d:ℝ) ≤ s.cutoff)
    (hn : 0 < n) : s.value (d*n) = s.f d * s.value n := by
  have he := smooth_of_le hd hy
  simp only [PhaseSite.value,marked,positivePart,ite_eq_right hn.ne',
    ite_eq_right (Nat.mul_pos hd hn).ne',smooth_mul _ hd hn,rough_mul _ hd hn,
    rough_of_small hd he,one_mul,he,s.phase.1.2.2 d _ hd (parts_pos _ hn).1,mul_assoc]

abbrev PhaseSite.signal (s : PhaseSite) : Signal where
  value := s.value
  phase d := if d = 0 then 1 else s.f d
  bound := s.bound
  unit d := by split; simp; exact s.phase.2 _ (by omega)

theorem PhaseSite.fixed {X : ℕ → ℝ} {s : ℕ → PhaseSite} (hX : Tendsto X atTop atTop)
    (hα : 0 < α) (hs : ∀ᶠ i in atTop, (s i).admissible (X i) α) :
    FixedDilations (fun i => (s i).value) (fun i => (s i).f) := by
  intro d hd
  have h := tendsto_exp_atTop.comp ((log_power_grows hα).comp hX)
  filter_upwards [hs,h.eventually_ge_atTop d] with i hi he
  exact ⟨(s i).phase.2 _ hd,fun _ hn => (s i).acts hd (he.trans hi.1) hn⟩

theorem HasFit.enlarge (h : HasFit f X y A c) (hL : 1 ≤ log X) (hX : 1 ≤ X)
    (he : A ≤ D) (hε : c ≤ ε) : HasFit f X y D ε := by
  obtain ⟨q,hq,hl,χ,hχ,t,ht,hd⟩ := h
  exact ⟨q,hq,hl.trans (rpow_le_rpow_of_exponent_le hL he),χ,hχ,t,
    ht.trans (rpow_le_rpow_of_exponent_le hX he),
    hd.trans (mul_le_mul_of_nonneg_right hε (log_nonneg hL))⟩

theorem no_fit_control {X : ℕ → ℝ} {s : ℕ → PhaseSite} (hX : Tendsto X atTop atTop)
    (hc : 0 < c) (hα : 8*c ≤ α) (hε : 9*c ≤ ε)
    (hs : ∀ᶠ i in atTop, (s i).admissible (X i) α)
    (hn : ∀ A : ℝ, 1 ≤ A → ∀ᶠ i in atTop, ¬HasFit (s i).f (X i) (s i).cutoff A ε) :
    PrimeAction X (fun i => (s i).signal) α ∧ TwistSavings X (fun i => (s i).signal) c := by
  constructor
  · filter_upwards [hs] with i hi p hp h n h'
    rw [ite_eq_right hp.ne_zero]
    exact (s i).acts hp.pos (h.trans hi.1) h'
  intro A hA
  refine ⟨264,by norm_num,?_⟩
  filter_upwards [hX.eventually (missing_estimate hA hc hα),hs,hn (A+A) (by linarith),
    (tendsto_log_atTop.comp hX).eventually_ge_atTop 1,hX.eventually_ge_atTop 1]
    with i hw hi hm hL hx
  intro q hq hQ χ t ht u hu hus
  have h := hw _ hi.1 hi.2 _ _ (s i).phase.1 (s i).bounded
    (fun h => hm (h.enlarge hL hx le_rfl hε)) _ hQ χ t ht u hu hus
  simp only [twist,← mul_assoc] at h
  exact h

theorem no_fit_array {X : ℕ → ℝ} {s : ℕ → PhaseSite} (hX : Tendsto X atTop atTop)
    (hα : 0 < α) (hε : 0 < ε) (hs : ∀ᶠ i in atTop, (s i).admissible (X i) α)
    (hn : ∀ A : ℝ, 1 ≤ A → ∀ᶠ i in atTop, ¬HasFit (s i).f (X i) (s i).cutoff A ε) :
    ArrayControl X (fun i => (s i).signal) := by
  have hc : 0 < min α ε / 10 := by positivity
  have h := no_fit_control hX hc (by linarith [min_le_left α ε])
    (by linarith [min_le_right α ε]) hs hn
  exact ⟨hX,⟨α,hα,h.1⟩,_,hc,h.2⟩

end
end AffineElliott
end

-- AffineElliott.ArrayScales
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
open Chowla (Signal signalAt rot)
open Chowla.Ladder (Spot R Zone TestsAt arrays)
open Chowla.Terminal (rate)

variable {X : ℕ → ℝ} {s : ℕ → Signal} {γ c : ℝ}

theorem nearby_rates (A : ℕ) {C : ℝ} (hC : 0 < C) (hc : 0 < c) :
    ∀ᶠ X : ℝ in atTop, ∀ x : ℝ, 1 < x → 0 ≤ R x → |log x - log X| ≤ A * R X →
    ∀ k : ℕ, k ≤ A → C * rate x k ≤ (log X)^c := by
  have h : ∀ᶠ x : ℝ in atTop, ∀ k ∈ Iic A, rate x k < exp ((c/4)*R x) :=
    (eventually_all_finset _).mpr fun k _ => Chowla.Terminal.rate_lt_exp k (by positivity)
  obtain ⟨b,hb⟩ := eventually_atTop.mp h
  filter_upwards [nearby_logs A, tendsto_log_atTop.eventually_ge_atTop (2*b),
    tendsto_log_atTop.eventually_gt_atTop 0,
    Chowla.Ladder.R_tendsto.eventually_ge_atTop (2 * log C / c)] with X hN hl hX hcX
  intro x hx _ hd k hk
  obtain ⟨h₁,_,h₂⟩ := hN x hx hd
  have hbx : b ≤ x := by linarith [Real.log_le_self (zero_le_one.trans hx.le)]
  refine (mul_le_mul_of_nonneg_left (hb x hbx k (mem_Iic.mpr hk)).le hC.le).trans ?_
  rw [rpow_def_of_pos hX]
  calc
    _ = exp (log C + c/4*R x) := by rw [exp_add, exp_log hC]
    _ ≤ _ := by
      apply exp_le_exp.mpr
      change _ ≤ R X * c
      linarith [(div_le_iff₀ hc).mp hcX,mul_le_mul_of_nonneg_left h₂ hc.le]

theorem signal_twist_sum (σ : Signal) {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) (m : ℕ) :
    (∑ n ∈ Ioc 0 m, @signalAt _ (Chowla.Signal.profile σ) n * χ n * (n:ℂ)^((t:ℂ)*Complex.I)) =
      ∑ n ∈ Ioc 0 m, σ.value n * χ n * (n:ℂ)^((t:ℂ)*Complex.I) := by
  refine sum_congr rfl fun n hn => ?_
  unfold signalAt
  rw [ite_eq_right (mem_Ioc.mp hn).1.ne']
  rfl

theorem array_zone (hX : Tendsto X atTop atTop) (hγ : 0 < γ) (hp : PrimeAction X s γ)
    (hc : 0 < c) (ht : TwistSavings X s c) (A : ℕ) :
    ∀ᶠ i in atTop, Zone A ⟨s i,X i⟩ := by
  let B := 3*(A:ℝ)+1
  have hB : 1 ≤ B := by unfold B; linarith [Nat.cast_nonneg (α:=ℝ) A]
  have hB' : 0 < B := zero_lt_one.trans_le hB
  obtain ⟨C,hC,h⟩ := ht B hB
  filter_upwards [hp,h,hX.eventually (nearby_logs A),
    hX.eventually (nearby_rates A hC hc),
    hX.eventually (eventually_log_multiple hγ hB'),
    (Chowla.Ladder.R_tendsto.comp hX).eventually_ge_atTop 1,
    hX.eventually_gt_atTop 1] with i hact htw hnear hrate hd hR hx'
  change 1 ≤ R (X i) at hR
  have hL := log_pos hx'
  have h₀ := zero_lt_one.trans hx'
  let _ := Chowla.Signal.profile (s i)
  intro x hx hr he
  change |log x - log (X i)| ≤ A * R (X i) at he
  change TestsAt A x
  obtain ⟨_,h₁,h₂⟩ := hnear x hx he
  have hA : 0 ≤ (A:ℝ) := by positivity
  have h₃ : A * R x + A * R (X i) ≤ B * R (X i) := by
    unfold B
    linarith [mul_le_mul_of_nonneg_left h₂ hA]
  have h₄ := (le_add_of_nonneg_right (mul_nonneg hA (zero_le_one.trans hR))).trans h₃
  constructor
  · intro p hpr hlog n
    have hb : (p:ℝ) ≤ exp ((log (X i))^γ) := by
      have hpos : (0:ℝ) < p := by exact_mod_cast hpr.pos
      exact (Real.log_le_iff_le_exp hpos).mp (hlog.trans (h₄.trans hd))
    by_cases hn : n = 0
    · simp [hn,signalAt]
    have hpn := Nat.mul_ne_zero hpr.ne_zero hn
    rw [signalAt,signalAt,ite_eq_right hn,ite_eq_right hpn]
    exact hact p hpr hb n (Nat.pos_of_ne_zero hn)
  · intro k hk q hq hlog χ t ht' y hy hxy
    have hq' : (q:ℝ) ≤ (log (X i))^B := by
      apply (log_le_log_iff (by exact_mod_cast NeZero.pos q) (by positivity)).mp
      rw [log_rpow hL]
      exact hlog.trans h₄
    have ht'' : x ^ A ≤ (X i)^B := by
      apply (log_le_log_iff (pow_pos (zero_lt_one.trans hx) _) (by positivity)).mp
      rw [log_pow,log_rpow h₀]
      unfold B
      linarith [mul_le_mul_of_nonneg_left h₁ hA,mul_nonneg hA hL.le]
    have hy' : |log y - log (X i)| ≤ B * R (X i)^2 :=
      (abs_sub_le _ (log x) _).trans (((add_le_add hxy he).trans h₃).trans
        (mul_le_mul_of_nonneg_left (le_self_pow₀ hR (by decide : 2 ≠ 0)) hB'.le))
    have hmain := htw q hq' χ t (ht'.trans ht'') y hy hy'
    have hpow := hrate x hx hr he k hk
    have hpos : 0 < (log (X i))^c := by positivity
    rw [signal_twist_sum]
    refine (mul_le_mul_of_nonneg_right hmain (Chowla.Terminal.rate_pos _ _).le).trans ?_
    rw [div_mul_eq_mul_div,div_le_iff₀ hpos]
    linarith [mul_le_mul_of_nonneg_left hpow hy.le]

theorem tendsto_arrays (h : ArrayControl X s) :
    Tendsto (fun i => (⟨s i,X i⟩ : Spot)) atTop arrays := by
  obtain ⟨hX,⟨γ,hγ,hp⟩,c,hc,ht⟩ := h
  apply tendsto_iff_forall_eventually_mem.mpr
  intro U hU
  obtain ⟨A,hA⟩ := Chowla.Ladder.arrays_iff.mp (show ∀ᶠ d in arrays, d ∈ U from hU)
  have hz : ∀ᶠ i in atTop, ∀ a ∈ Iic A, Zone a ⟨s i,X i⟩ :=
    (eventually_all_finset _).mpr fun a _ => array_zone hX hγ hp hc ht a
  filter_upwards [hX.eventually_ge_atTop A,hz] with i hi ha
  exact hA _ ⟨hi,fun a h => ha a (mem_Iic.mpr h)⟩

end
end AffineElliott
end

-- AffineElliott.Joint
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {X : ℕ → ℝ}
    {w : ℕ → ℕ → ℂ} {I : ℕ → Finset ℕ} {α : ℝ}

def joint (a : Fin k → ℕ) (b : Fin k → ℤ) (F : Fin k → ℕ → ℂ)
    (w : ℕ → ℂ) (I : Finset ℕ) :=
  ∑ n ∈ I, w n * ∏ j, F j (lin (a j) (b j) n)

theorem Forms.cross (ha : Forms a b) {i j : Fin k} (h : i ≠ j) :
    (a i:ℤ)*b j ≠ a j*b i := by
  intro e
  apply h
  apply ha.2.2
  unfold beta
  rw [div_eq_div_iff (Nat.cast_ne_zero.mpr (ha.2.1 i).ne')
    (Nat.cast_ne_zero.mpr (ha.2.1 j).ne'),mul_comm,mul_comm (b j:ℝ)]
  exact_mod_cast e.symm

theorem joint_anchor (j : Fin k) (a : Fin k → ℕ) (b : Fin k → ℤ) (F : Fin k → ℕ → ℂ)
    (w : ℕ → ℂ) (I : Finset ℕ) {s : ℕ} (e : Fin s ≃ ↥(univ.erase j)) :
    joint a b F w I = anchoredSum (a j) (b j) (fun l => a (e l)) (fun l => b (e l))
      (F j) (fun l => F (e l)) w I := by
  refine sum_congr rfl fun n _ => ?_
  let g := fun i => F i (lin (a i) (b i) n)
  have h := (Equiv.prod_comp e (fun l => g l.val)).trans (prod_coe_sort _ g)
  change w n * ∏ i, g i = w n * g j * ∏ l, g (e l).val
  rw [h,← prod_erase_mul univ g (mem_univ j)]
  ring

theorem joint_vanish (ha : Forms a b) (hM : 0 < M) (hX : Tendsto X atTop atTop)
    (hI : ∀ i, InScale (X i) (I i)) (hw : ∀ i, Weight M (w i))
    {F ω : ℕ → Fin k → ℕ → ℂ} (hF : ∀ i j n, ‖F i j n‖ ≤ 1)
    (hω : ∀ j, FixedDilations (fun i => F i j) (fun i => ω i j))
    (j : Fin k) (hm : PrefixMoments X (fun i => F i j)) :
    Tendsto (fun i => joint a b (F i) (w i) (I i) / (X i:ℂ)) atTop (𝓝 0) := by
  let e := (Fintype.equivFin ↥(univ.erase j)).symm
  simp_rw [joint_anchor j a b _ _ _ e]
  exact distinguished_sampling (ha.2.1 j) (fun l => ha.2.1 (e l))
    (fun l => ha.cross (Ne.symm (mem_erase.mp (e l).property).1)) hX hI hM hw
    (fun i => hF i j) hm (hω j) (fun i l => hF i (e l)) (fun l => hω (e l))

theorem PhaseSite.joint_eq (s : Fin k → PhaseSite) (a : Fin k → ℕ) (b : Fin k → ℤ)
    (w : ℕ → ℂ) (I : Finset ℕ) :
    joint a b (fun j => (s j).value) w I =
    markedSum a b (fun j => (s j).f) (fun j => (s j).B) (fun j => (s j).cutoff) w I := rfl

end
end AffineElliott
end

-- AffineElliott.SiteModel
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable (s : PhaseSite) {X z : ℝ} {H : ℕ → ℂ} {n d : ℕ}

def PhaseSite.model (z : ℝ) (H : ℕ → ℂ) (n : ℕ) :=
  H n * lowPart z (ratio s.f H) n

def PhaseSite.middle (z : ℝ) (H : ℕ → ℂ) (n : ℕ) :=
  middlePart z s.cutoff (ratio s.f H) n * observe s.cutoff (ratio s.B H) n

def PhaseSite.amplitude (X z : ℝ) (H : ℕ → ℂ) := tmean 0 X (s.middle z H)

def PhaseSite.centered (X z : ℝ) (H : ℕ → ℂ) (n : ℕ) :=
  lowPart z (ratio s.f H) n * center X (s.middle z H) n

def PhaseSite.approx (X z : ℝ) (H : ℕ → ℂ) (n : ℕ) :=
  s.amplitude X z H * positivePart (s.model z H) n

def PhaseSite.residual (X z : ℝ) (H : ℕ → ℂ) (n : ℕ) :=
  (s.value n - s.approx X z H n) / 2

theorem PhaseSite.model_phase (z : ℝ) (hH : Phase H) : Phase (s.model z H) :=
  hH.mul (low_phase z (ratio_phase s.phase hH))

theorem PhaseSite.model_small (hH : Phase H) (hd : 0 < d) (hz : (d:ℝ) ≤ z) :
    s.model z H d = s.f d := by
  rw [PhaseSite.model,lowPart,smooth_of_le hd hz,ratio_mul _ hH hd]

theorem PhaseSite.model_large (hH : Phase H) {p : ℕ} (hp : p.Prime) (hz : z < p) :
    s.model z H p = H p := by
  rw [PhaseSite.model,low_prime (ratio_phase s.phase hH) z hp,ite_eq_right (not_le.mpr hz),mul_one]

theorem PhaseSite.ratio_bound (hH : Phase H) (n : ℕ) (hn : 0 < n) : ‖ratio s.B H n‖ ≤ 1 := by
  rw [ratio,norm_mul,Complex.norm_conj,hH.2 _ hn,mul_one]
  exact s.bounded _ hn

theorem PhaseSite.middle_bound (z : ℝ) (hH : Phase H) (n : ℕ) (hn : 0 < n) :
    ‖s.middle z H n‖ ≤ 1 := by
  rw [PhaseSite.middle,norm_mul,(middle_phase z _ (ratio_phase s.phase hH)).2 _ hn,one_mul]
  exact s.ratio_bound hH _ (parts_pos _ hn).2

theorem PhaseSite.amplitude_bound (z : ℝ) (hH : Phase H) (hX : 0 < X) :
    ‖s.amplitude X z H‖ ≤ 1 := tmean_bound 0 hX (s.middle_bound z hH)

theorem PhaseSite.middle_flat (hzy : z ≤ s.cutoff) (H : ℕ → ℂ) :
    FlatOn z (s.middle z H) := by
  intro d hd h n hn
  rw [PhaseSite.middle,AffineElliott.middle_flat _ _ _ d hd h n hn,observe_flat hzy _ d hd h n hn]
  rfl

theorem PhaseSite.middle_convolution (z : ℝ) (hH : Phase H) :
    Convolves (diffCoeff (middlePart z s.cutoff (ratio s.f H)))
      (observe s.cutoff (ratio s.B H)) (s.middle z H) := by
  have hf := ratio_phase s.phase hH
  refine flat_convolution (middle_phase _ _ hf) ?_ (observe_flat le_rfl _)
  intro p hp h
  rw [middle_prime hf _ _ hp,ite_eq_right (fun k => not_le.mpr h k.2)]

theorem PhaseSite.low_convolution (X : ℝ) (hH : Phase H) (hzy : z ≤ s.cutoff) :
    Convolves (diffCoeff (lowPart z (ratio s.f H)))
      (center X (s.middle z H)) (s.centered X z H) := by
  have hf := ratio_phase s.phase hH
  refine flat_convolution (low_phase z hf) (y:=z) ?_ ?_
  · intro p hp h
    rw [low_prime hf z hp,ite_eq_right (not_le.mpr h)]
  intro d hd h n hn
  rw [center,s.middle_flat hzy H d hd h n hn]
  rfl

theorem PhaseSite.centered_mul (X : ℝ) (hH : Phase H) (hzy : z ≤ s.cutoff)
    (hd : 0 < d) (hz : (d:ℝ) ≤ z) (hn : 0 < n) :
    s.centered X z H (d*n) = ratio s.f H d * s.centered X z H n := by
  rw [PhaseSite.centered,PhaseSite.centered,(low_phase z (ratio_phase s.phase hH)).1.2.2 _ _ hd hn,
    center,s.middle_flat hzy H d hd (smooth_of_le hd hz) n hn,lowPart,smooth_of_le hd hz,mul_assoc]
  rfl

theorem PhaseSite.reassemble (hH : Phase H) (hzy : z ≤ s.cutoff) (hn : 0 < n) :
    s.value n = H n * (lowPart z (ratio s.f H) n * s.middle z H n) := by
  obtain ⟨ha,hb⟩ := parts_pos s.cutoff hn
  simp only [PhaseSite.value,marked,positivePart,ite_eq_right hn.ne',PhaseSite.middle,observe,
    ← mul_assoc (lowPart _ _ _),← low_split (ratio_phase s.phase hH) hzy hn]
  rw [← split_input hH.1.disk s.cutoff hn,mul_mul_mul_comm (H _),ratio_mul _ hH ha,
    ratio_mul _ hH hb]

theorem PhaseSite.residual_eq (X : ℝ) (hH : Phase H) (hzy : z ≤ s.cutoff) (hn : 0 < n) :
    s.residual X z H n = H n * s.centered X z H n / 2 := by
  rw [PhaseSite.residual,s.reassemble hH hzy hn,PhaseSite.approx,positivePart,
    ite_eq_right hn.ne',PhaseSite.model,PhaseSite.centered,center,PhaseSite.amplitude]
  ring

end
end AffineElliott
end

-- AffineElliott.PeriodicForms
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {a R S : ℕ} {b : ℤ} {f g : ℕ → ℂ}

def residueArg (R a : ℕ) (b : ℤ) (n : ℕ) := a*n + (b % R).toNat

def onForm (R a : ℕ) (b : ℤ) (f : ℕ → ℂ) (n : ℕ) := f (residueArg R a b n)

theorem onForm_periodic (hf : Function.Periodic f R) (a : ℕ) (b : ℤ) :
    Function.Periodic (onForm R a b f) R := by
  intro n
  have h := periodic_enlarge hf (dvd_mul_left R a) (a*n+(b % R).toNat)
  unfold onForm residueArg
  rwa [mul_add,add_right_comm]

theorem residue_cast (hR : 0 < R) (a : ℕ) (b : ℤ) (n : ℕ) :
    (residueArg R a b n : ZMod R) = a*(n:ZMod R)+b := by
  have he : (0:ℤ) ≤ b % R := Int.emod_nonneg _ (by omega)
  rw [residueArg,Nat.cast_add,Nat.cast_mul,← Int.cast_natCast (R:=ZMod R) (b % R).toNat,
    Int.toNat_of_nonneg he,ZMod.intCast_mod]

theorem onForm_eq (hR : 0 < R) (hf : Function.Periodic f R) {n : ℕ} (hn : 0 < lin a b n) :
    onForm R a b f n = f (lin a b n) := by
  apply periodic_eq hf
  rw [← ZMod.natCast_eq_natCast_iff,residue_cast hR,← Int.cast_natCast (R:=ZMod R) (lin a b n),
    lin_pos_eq hn]
  simp

theorem onForm_disk (hf : Weight R f) (a : ℕ) (b : ℤ) : Weight R (onForm R a b f) :=
  ⟨onForm_periodic hf.1 _ _,fun _ => hf.2 _⟩

variable {k : ℕ} {u : Fin k → ℕ} {v : Fin k → ℤ} {F G : Fin k → ℕ → ℂ}

def periodicProduct (R : ℕ) (u : Fin k → ℕ) (v : Fin k → ℤ) (f : ℕ → ℂ)
    (F : Fin k → ℕ → ℂ) (n : ℕ) := f n * ∏ j, onForm R (u j) (v j) (F j) n

theorem product_periodic (hf : Function.Periodic f R) (hF : ∀ j, Function.Periodic (F j) R)
    (u : Fin k → ℕ) (v : Fin k → ℤ) :
    Function.Periodic (periodicProduct R u v f F) R := by
  intro n
  unfold periodicProduct
  rw [hf n]
  exact congrArg (f n * ·) (prod_congr rfl fun j _ => onForm_periodic (hF j) _ _ n)

theorem product_disk (hf : Weight R f) (hF : ∀ j, Weight R (F j))
    (u : Fin k → ℕ) (v : Fin k → ℤ) : Weight R (periodicProduct R u v f F) := by
  refine ⟨product_periodic hf.1 (fun j => (hF j).1) _ _,fun n => ?_⟩
  rw [periodicProduct,norm_mul,norm_prod]
  exact (mul_le_of_le_one_left (by positivity) (hf.2 _)).trans
    (prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => (hF j).2 _))

theorem periodicProduct_eq (hR : 0 < R) (hF : ∀ j, Function.Periodic (F j) R) (f : ℕ → ℂ) {n : ℕ}
    (hn : ∀ j, 0 < lin (u j) (v j) n) :
    periodicProduct R u v f F n = f n * ∏ j, F j (lin (u j) (v j) n) :=
  congrArg (f n * ·) (prod_congr rfl fun j _ => onForm_eq hR (hF j) (hn j))

theorem periodicProduct_joint (hR : 0 < R) (hF : ∀ j, Function.Periodic (F j) R) (f : ℕ → ℂ)
    {I : Finset ℕ} (hn : ∀ n ∈ I, ∀ j, 0 < lin (u j) (v j) n) :
    ∑ n ∈ I, periodicProduct R u v f F n = joint u v F f I :=
  sum_congr rfl fun n h => periodicProduct_eq hR hF _ (hn n h)

theorem Weight.enlarge (hf : Weight R f) (h : R ∣ S) : Weight S f :=
  ⟨periodic_enlarge hf.1 h,hf.2⟩

theorem Weight.unit (R : ℕ) : Weight R (fun _ => 1) := ⟨fun _ => rfl,fun _ => norm_one.le⟩

end
end AffineElliott
end

-- AffineElliott.L1Joint
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {k M N : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {I : Finset ℕ} {X : ℝ}
    {w : ℕ → ℂ} {F G : Fin k → ℕ → ℂ}

theorem prod_unit_bound {ι : Type*} {s : Finset ι} {f : ι → ℂ}
    (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) : ‖∏ i ∈ s, f i‖ ≤ 1 := by
  rw [norm_prod]
  exact prod_le_one₀ (fun _ _ => norm_nonneg _) hf

theorem prod_change {ι : Type*} {f g : ι → ℂ} (s : Finset ι)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) (hg : ∀ i ∈ s, ‖g i‖ ≤ 1) :
    ‖(∏ i ∈ s, f i) - ∏ i ∈ s, g i‖ ≤ ∑ i ∈ s, ‖f i-g i‖ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h₁ := hf a (mem_insert_self _ _)
    have h₂ (i) (hi : i ∈ s) := hf i (mem_insert_of_mem hi)
    have h₃ (i) (hi : i ∈ s) := hg i (mem_insert_of_mem hi)
    rw [prod_insert ha,prod_insert ha,sum_insert ha]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (f a * ∏ i ∈ s, g i) _).trans
    rw [← mul_sub,← sub_mul,norm_mul,norm_mul,add_comm]
    exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) (prod_unit_bound h₃))
      ((mul_le_of_le_one_left (norm_nonneg _) h₁).trans (ih h₂ h₃))

theorem lin_sum_le {A : ℕ} {B : ℤ} {u : ℕ → ℝ}
    (ha : 0 < A) (h : ∀ n ∈ I, lin A B n ∈ Ioc 0 N)
    (hu : ∀ n, 0 < n → 0 ≤ u n) :
    ∑ n ∈ I, u (lin A B n) ≤ ∑ n ∈ Ioc 0 N, u n := by
  refine sum_le_sum_of_injOn (lin A B) ?_ (image_subset_iff.mpr h)
    (fun _ _ => le_rfl) (fun n hn _ => hu n (mem_Ioc.mp hn).1)
  exact fun m hm _ _ he => lin_strict_on ha (mem_Ioc.mp (h m hm)).1 he

theorem joint_change (ha : Forms a b) (hw : Weight M w)
    (h : ∀ n ∈ I, ∀ j, lin (a j) (b j) n ∈ Ioc 0 N)
    (hf : ∀ j n, 0 < n → ‖F j n‖ ≤ 1) (hg : ∀ j n, 0 < n → ‖G j n‖ ≤ 1) :
    ‖joint a b F w I - joint a b G w I‖ ≤ ∑ j, ∑ n ∈ Ioc 0 N, ‖F j n - G j n‖ := by
  rw [joint,joint,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ n ∈ I, ∑ j, ‖F j (lin (a j) (b j) n) - G j (lin (a j) (b j) n)‖ := by
      refine sum_le_sum fun n hn => ?_
      rw [← mul_sub,norm_mul]
      apply (mul_le_of_le_one_left (norm_nonneg _) (hw.2 n)).trans
      exact prod_change _ (fun j _ => hf j _ (mem_Ioc.mp (h _ hn j)).1)
        (fun j _ => hg j _ (mem_Ioc.mp (h _ hn j)).1)
    _ ≤ _ := by
      rw [sum_comm]
      exact sum_le_sum fun j _ => lin_sum_le (u:=fun n => ‖F j n - G j n‖)
        (ha.2.1 j) (fun n hn => h n hn j) (fun _ _ => norm_nonneg _)

def formSize (a : Fin k → ℕ) (b : Fin k → ℤ) := 1 + ∑ j, (2*a j+(b j).natAbs)

theorem formSize_pos (a : Fin k → ℕ) (b : Fin k → ℤ) : 0 < formSize a b :=
  Nat.add_pos_left one_pos _

theorem formSize_le (a : Fin k → ℕ) (b : Fin k → ℤ) (j : Fin k) :
    2*a j+(b j).natAbs < formSize a b := by
  have h := single_le_sum (f:=fun i => 2*a i+(b i).natAbs)
    (fun _ _ => Nat.zero_le _) (mem_univ j)
  unfold formSize
  omega

theorem lin_in_scale (ha : Forms a b) (hx : (formSize a b:ℝ) ≤ X) (hi : InScale X I) :
    ∀ n ∈ I, ∀ j, lin (a j) (b j) n ∈ Ioc 0 ⌊formSize a b * X⌋₊ := by
  intro n hn j
  have h := formSize_le a b j
  have h' := Nat.le_mul_of_pos_left n (ha.2.1 j)
  have hn' : formSize a b ≤ n := by exact_mod_cast hx.trans (hi.2 n hn).1
  have hp : 0 < lin (a j) (b j) n := by unfold lin; rw [← Nat.cast_mul]; omega
  refine mem_Ioc.mpr ⟨hp,Nat.le_floor ?_⟩
  have hu : lin (a j) (b j) n ≤ a j*n+(b j).natAbs := by
    unfold lin
    rw [← Nat.cast_mul]
    omega
  have h₀ : 1 ≤ X := (show (1:ℝ) ≤ formSize a b by exact_mod_cast formSize_pos a b).trans hx
  have hx' := zero_le_one.trans h₀
  refine (Nat.cast_le.mpr hu).trans ?_
  rw [Nat.cast_add,Nat.cast_mul]
  have he : 2*(a j:ℝ)+(b j).natAbs ≤ formSize a b := by exact_mod_cast h.le
  linarith only [mul_le_mul_of_nonneg_right he hx',
    mul_le_mul_of_nonneg_left (hi.2 n hn).2 (Nat.cast_nonneg (a j)),
    mul_le_mul_of_nonneg_left h₀ (Nat.cast_nonneg (b j).natAbs)]

end
end AffineElliott
end

-- AffineElliott.BlockCycle
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {k Q M N : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {I : Finset ℕ}
    {w : ℕ → ℂ} {F : Fin k → ℕ → ℂ} {f : ℕ → ℂ}

def BasedOn (Q : ℕ) (f : ℕ → ℂ) :=
  Phase f ∧ ∃ q : ℕ, 0 < q ∧ q ∣ Q ∧ ∃ χ : DirichletCharacter ℂ q, CharacterAway Q χ f

def capPeriod (M Q J : ℕ) := M * Q^(J+3)

def capWeight (Q J : ℕ) (f : ℕ → ℂ) := periodicLift (Q^(J+3)) f

def blockAverage (a : Fin k → ℕ) (b : Fin k → ℤ) (M Q J : ℕ)
    (w : ℕ → ℂ) (F : Fin k → ℕ → ℂ) :=
  cycle (capPeriod M Q J)
    (periodicProduct (capPeriod M Q J) a b w (fun j => capWeight Q J (F j)))

def capCost (a : Fin k → ℕ) (b : Fin k → ℤ) (J : ℕ) : ℝ :=
  k * (2 * (formSize a b:ℝ)) / 2^J

theorem capPeriod_pos (hM : 0 < M) (hQ : 0 < Q) (J : ℕ) : 0 < capPeriod M Q J :=
  Nat.mul_pos hM (pow_pos hQ _)

theorem capPeriod_dvd {J L : ℕ} (h : J ≤ L) (M Q : ℕ) :
    capPeriod M Q J ∣ capPeriod M Q L :=
  Nat.mul_dvd_mul (dvd_refl M) (pow_dvd_pow Q (by omega))

theorem capPeriod_large (hM : 0 < M) (hQ : 0 < Q) (J : ℕ) :
    Q ≤ capPeriod M Q J :=
  Nat.le_of_dvd (capPeriod_pos hM hQ J)
    (dvd_mul_of_dvd_right (dvd_pow_self Q (by omega : J+3 ≠ 0)) _)

theorem capWeight_disk (hQ : 0 < Q) (hf : Phase f) (J M : ℕ) :
    Weight (capPeriod M Q J) (capWeight Q J f) :=
  (lift_disk (pow_pos hQ _) hf.1.2.1).enlarge (dvd_mul_left _ _)

def StableAt (Q : ℕ) (f : ℕ → ℂ) :=
  MultiplicativeDisk f ∧ ∀ J n : ℕ, 0 < Q → 0 < n → BelowCap Q (J+2) n → capWeight Q J f n = f n

theorem BasedOn.stableAt (hf : BasedOn Q f) : StableAt Q f := by
  refine ⟨hf.1.1.disk,fun J n hQ hn hc => ?_⟩
  obtain ⟨h,q,hq,hd,χ,he⟩ := hf
  let _ : NeZero q := ⟨hq.ne'⟩
  exact he.lift h.1 hQ hd hn hc

theorem StableAt.weight (hf : StableAt Q f) (hQ : 0 < Q) (J M : ℕ) :
    Weight (capPeriod M Q J) (capWeight Q J f) :=
  (lift_disk (pow_pos hQ _) hf.1.2.1).enlarge (dvd_mul_left _ _)

theorem StableAt.loss (hf : StableAt Q f) (hQ : 0 < Q) (J N : ℕ) :
    ∑ n ∈ Ioc 0 N, ‖capWeight Q J f n - positivePart f n‖ ≤ 2*N/(2:ℝ)^J := by
  refine cap_error Q J N (fun n _ => (hf.weight hQ J 1).2 n)
    (fun n hn => by rw [positivePart,ite_eq_right hn.ne']; exact hf.1.2.1 n hn) ?_
  intro n hn hc
  rw [positivePart,ite_eq_right hn.ne']
  exact hf.2 J n hQ hn hc

theorem BasedOn.loss (hf : BasedOn Q f) (hQ : 0 < Q) (J N : ℕ) :
    ∑ n ∈ Ioc 0 N, ‖capWeight Q J f n - positivePart f n‖ ≤ 2*N/(2:ℝ)^J :=
  hf.stableAt.loss hQ J N

theorem capCost_small (a : Fin k → ℕ) (b : Fin k → ℤ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J : ℕ in atTop, capCost a b J ≤ ε := by
  have h := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)
  filter_upwards [h.eventually_ge_atTop (k * (2 * (formSize a b:ℝ)) / ε)] with J hj
  rw [capCost,div_le_iff₀ (by positivity),mul_comm ε]
  exact (div_le_iff₀ hε).mp hj

theorem natural_scale (N : ℕ) : InScale (N:ℝ) (Ico N (N+N)) := by
  refine ⟨?_,fun n hn => ?_⟩
  · rw [coe_Ico]
    exact Set.ordConnected_Ico
  obtain ⟨hl,hu⟩ := mem_Ico.mp hn
  exact ⟨Nat.cast_le.mpr hl,by rw [two_mul]; exact_mod_cast hu.le⟩

def dyadicAverage (a : Fin k → ℕ) (b : Fin k → ℤ) (N : ℕ)
    (w : ℕ → ℂ) (F : Fin k → ℕ → ℂ) :=
  joint a b (fun j => positivePart (F j)) w (Ico N (N+N)) / N

theorem stable_block_sample (ha : Forms a b) (hM : 0 < M) (hQ : 0 < Q) (hw : Weight M w)
    (hF : ∀ j, StableAt Q (F j)) (J : ℕ) (hN : formSize a b ≤ N)
    (hd : capPeriod M Q J ∣ N) :
    ‖blockAverage a b M Q J w F - dyadicAverage a b N w F‖ ≤ capCost a b J := by
  let P := capPeriod M Q J
  let G := fun j => capWeight Q J (F j)
  have hN' := lt_of_lt_of_le (formSize_pos a b) hN
  have h₀ : (0:ℝ) < N := by positivity
  have hP := capPeriod_pos hM hQ J
  have hg (j) : Weight P (G j) := (hF j).weight hQ J M
  have h := lin_in_scale ha (Nat.cast_le.mpr hN) (natural_scale N)
  have he : blockAverage a b M Q J w F = joint a b G w (Ico N (N+N)) / N := by
    rw [← periodicProduct_joint hP (fun j => (hg j).1) w
      (fun n hn j => (mem_Ioc.mp (h n hn j)).1)]
    have hw' : Weight P w := hw.enlarge (dvd_mul_right _ _)
    rw [cycle_Ico (product_periodic hw'.1 (fun j => (hg j).1) a b) hP N hd,
      mul_div_cancel_left₀ _ (by exact_mod_cast hN'.ne')]
    rfl
  have h₁ := joint_change ha hw h (F:=G) (G:=fun j => positivePart (F j))
    (fun j n _ => (hg j).2 n)
    (fun j n hn => by rw [positivePart,ite_eq_right hn.ne']; exact (hF j).1.2.1 _ hn)
  rw [he,dyadicAverage,← sub_div,norm_div,Complex.norm_natCast,div_le_iff₀ h₀]
  apply h₁.trans
  rw [← Nat.cast_mul,Nat.floor_natCast]
  refine (sum_le_sum (fun j _ => (hF j).loss hQ J (formSize a b * N))).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,capCost,Nat.cast_mul]
  ring

theorem block_sample (ha : Forms a b) (hM : 0 < M) (hQ : 0 < Q) (hw : Weight M w)
    (hF : ∀ j, BasedOn Q (F j)) (J : ℕ) (hN : formSize a b ≤ N)
    (hd : capPeriod M Q J ∣ N) :
    ‖blockAverage a b M Q J w F - dyadicAverage a b N w F‖ ≤ capCost a b J :=
  stable_block_sample ha hM hQ hw (fun i => (hF i).stableAt) J hN hd

end
end AffineElliott
end

-- AffineElliott.Candidate
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
structure Candidate where
  q : ℕ
  pos : 0 < q
  χ : DirichletCharacter ℂ q
  primitive : χ.IsPrimitive
  t : ℝ

instance Candidate.neZero (c : Candidate) : NeZero c.q := ⟨c.pos.ne'⟩

def Candidate.H (c : Candidate) := fullTwist c.χ c.t

theorem Candidate.phase (c : Candidate) : Phase c.H := fullTwist_phase c.χ c.t

def Candidate.fits (c : Candidate) (s : PhaseSite) (X A ε : ℝ) :=
  (c.q:ℝ) ≤ (log X)^A ∧ |c.t| ≤ X^A ∧
  distSq s.f (twist c.χ c.t) s.cutoff ≤ ε * log (log X)

variable {s : PhaseSite} {c : Candidate} {X A ε κ x z V : ℝ}

theorem hasFit_iff : HasFit s.f X s.cutoff A ε ↔ ∃ c : Candidate, c.fits s X A ε := by
  constructor
  · rintro ⟨q,hq,h,χ,hχ,t,ht,hd⟩
    exact ⟨⟨q,hq,χ,hχ,t⟩,h,ht,hd⟩
  · rintro ⟨c,h,ht,hd⟩
    exact ⟨c.q,c.pos,h,c.χ,c.primitive,c.t,ht,hd⟩

theorem Candidate.fits.masses (hc : c.fits s X A (κ^2)) (hκ : 0 < κ)
    (hM : ∑ p ∈ primes s.cutoff, 1/(p:ℝ) ≤ 2 * log (log X))
    (hv : exp (6*κ*log (log X)) ≤ V) (hzy : z ≤ s.cutoff) :
    MassBound (lowPart z (ratio s.f c.H)) V ∧
    MassBound (middlePart z s.cutoff (ratio s.f c.H)) V := by
  have hf := ratio_phase s.phase c.phase
  constructor
  · refine fit_mass s.phase (low_phase _ hf) hκ ?_ ?_ hM hc.2.2 hv
    · intro p hp
      rw [low_prime hf _ hp]
      split <;> simp [Candidate.H]
    · intro p hp h
      rw [low_prime hf _ hp,ite_eq_right (not_le.mpr (lt_of_le_of_lt hzy h))]
  · refine fit_mass s.phase (middle_phase _ _ hf) hκ ?_ ?_ hM hc.2.2 hv
    · intro p hp
      rw [middle_prime hf _ _ hp]
      split <;> simp [Candidate.H]
    · intro p hp h
      rw [middle_prime hf _ _ hp,ite_eq_right (fun k => not_le.mpr h k.2)]

structure DriftRange (s : PhaseSite) (X z κ V : ℝ) : Prop where
  pos : 0 < X
  large : 2 ≤ V
  cutoff : 1 ≤ s.cutoff
  cutoff_log : V^120 ≤ log s.cutoff
  size : V^120 ≤ log X
  small : 1 ≤ z
  nested : z ≤ s.cutoff
  power : log z ≤ V^40
  kpos : 0 < κ
  mertens : ∑ p ∈ primes s.cutoff, 1/(p:ℝ) ≤ 2 * log (log X)
  growth : exp (6*κ*log (log X)) ≤ V

theorem Candidate.fits.drift (hc : c.fits s X A (κ^2)) (hr : DriftRange s X z κ V)
    {t : ℝ} (hx : 0 < x) (he : |log x-log X| ≤ V^60/2)
    (ht : (3+|t| * log x)*log s.cutoff ≤ exp (V^60)) :
    ‖tmean t x (s.centered X z c.H)‖ ≤ 86000/V^19 := by
  obtain ⟨ha,hb⟩ := hc.masses hr.kpos hr.mertens hr.growth hr.nested
  have hf := ratio_phase s.phase c.phase
  refine residual_drift hr.large hr.pos hr.size hr.small hr.power hr.cutoff hr.cutoff_log
    hx he ht (low_phase z hf) ha ?_ (middle_phase _ _ hf) hb (s.ratio_bound c.phase)
    (s.middle_bound _ c.phase) (s.middle_convolution _ c.phase)
    (s.low_convolution _ c.phase hr.nested)
  intro p hp h
  rw [low_prime hf z hp,ite_eq_right (not_le.mpr h)]

theorem Candidate.fits.mask (hc : c.fits s X A (κ^2)) (hr : DriftRange s X z κ V)
    {b : ℕ} [NeZero b] (hb : (b:ℝ) ≤ z) (hb' : 1+log b ≤ V)
    {t : ℝ} (hx : 0 < x) (he : |log x-log X| ≤ V^60/4)
    (ht : (3+|t| * log x)*log s.cutoff ≤ exp (V^60)) :
    ‖tmean t x (unitsOnly b (s.centered X z c.H))‖ ≤ 86000/V^18 := by
  refine mask_drift (NeZero.pos b) hr.large hb' hx he hr.cutoff ht
    (ratio_phase s.phase c.phase) ?_ (fun _ => hc.drift hr)
  intro d hd hd' n hn
  exact s.centered_mul _ c.phase hr.nested hd'
    ((Nat.cast_le.mpr (Nat.le_of_dvd (NeZero.pos b) hd)).trans hb) hn

end
end AffineElliott
end

-- AffineElliott.Near
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {X A x z V κ : ℝ} {s : PhaseSite} {c : Candidate} {b : ℕ} [NeZero b]
    {ψ : DirichletCharacter ℂ b}

def tested (ψ : DirichletCharacter ℂ b) (t x : ℝ) (f : ℕ → ℂ) :=
  ∑ n ∈ Ioc 0 ⌊x⌋₊, f n * twist ψ t n

omit [NeZero b] in
theorem tested_subtract (s : PhaseSite) (H : ℕ → ℂ) (X z : ℝ)
    (ψ : DirichletCharacter ℂ b) (t x : ℝ) :
    tested ψ t x (s.residual X z H) =
      (tested ψ t x s.value - s.amplitude X z H * tested ψ t x (s.model z H)) / 2 := by
  rw [tested,tested,tested,mul_sum,← sum_sub_distrib,sum_div]
  refine sum_congr rfl fun n hn => ?_
  rw [PhaseSite.residual,PhaseSite.approx,positivePart,ite_eq_right (mem_Ioc.mp hn).1.ne']
  ring

theorem tested_bound {u v a w : ℂ} {E : ℝ} (h : u = (v - a * w) / 2)
    (ha : ‖a‖ ≤ 1) (hv : ‖v‖ ≤ E) (hg : ‖w‖ ≤ E) : ‖u‖ ≤ E := by
  rw [h,norm_div,show ‖(2:ℂ)‖ = 2 by norm_num]
  have hh : ‖a * w‖ ≤ E := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans hg
  linarith [norm_sub_le v (a * w)]

theorem tested_aligned (s : PhaseSite) (X : ℝ) (hzy : z ≤ s.cutoff)
    (ha : Aligned c.χ (ψ.ringHomComp (starRingEnd ℂ))) (t : ℝ) (hx : 0 < x) :
    tested ψ t x (s.residual X z c.H) =
      tmean (c.t+t) x (unitsOnly b (s.centered X z c.H)) * x / 2 := by
  rw [tmean,div_mul_cancel₀ _ (by exact_mod_cast hx.ne'),sum_div,tested]
  refine sum_congr rfl fun n hn => ?_
  have h := (mem_Ioc.mp hn).1
  rw [s.residual_eq X c.phase hzy h,div_mul_eq_mul_div,
    mul_comm (c.H n),mul_assoc _ (c.H n),Candidate.H,fullTwist_pair c.primitive ha t c.t h,
    unitsOnly]
  split <;> simp

theorem Candidate.fits.near (hc : c.fits s X A (κ^2)) (hr : DriftRange s X z κ V)
    (ha : Aligned c.χ (ψ.ringHomComp (starRingEnd ℂ))) (hb : (b:ℝ) ≤ z)
    (hb' : 1+log b ≤ V) {t : ℝ} (hx : 0 < x) (he : |log x-log X| ≤ V^60/4)
    (ht : (3+|c.t+t| * log x)*log s.cutoff ≤ exp (V^60)) :
    ‖tested ψ t x (s.residual X z c.H)‖ ≤ 43000*x/V^18 := by
  rw [tested_aligned s X hr.nested ha t hx,norm_div,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hx,show ‖(2:ℂ)‖ = 2 by norm_num]
  have hh := hc.mask hr hb hb' hx he ht
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hh hx.le)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

end
end AffineElliott
end

-- AffineElliott.FixedMean
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
open ErdosGRH
variable {α γ C δ : ℝ} {f : ℕ → ℂ}

theorem level_one (χ : DirichletCharacter ℂ 1) (t : ℝ) {n : ℕ} (hn : 0 < n) :
    twist χ t n = arch t n := by
  rw [twist,← arch_eq hn,Subsingleton.elim (n:ZMod 1) 1,map_one,one_mul]

theorem level_one_distance (χ : DirichletCharacter ℂ 1) (t : ℝ) (f : ℕ → ℂ) (x : ℝ) :
    distSq f (twist χ t) x = distSq f (arch t) x := by
  exact sum_congr rfl fun p hp => by rw [level_one χ t (mem_filter.mp hp).2.pos]

theorem fixed_mean_inverse (hα : 0 < α) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℝ in atTop, ∀ y : ℝ, exp ((log X)^α) ≤ y → y ≤ X →
    ∀ f B : ℕ → ℂ, CompleteDisk f → (∀ n, 0 < n → ‖B n‖ ≤ 1) →
    δ ≤ ‖tmean 0 X (marked y f B)‖ →
    ∃ t : ℝ, |t| ≤ X ∧ distSq f (arch t) y ≤ C := by
  obtain ⟨U,hU,hu,he⟩ := ((eventually_ge_atTop (2:ℝ)).and
    ((eventually_gt_atTop (264/δ)).and single_inverse)).exists
  have hU' : 0 < U := by linarith
  have h₀ : 264/U < δ := (div_lt_iff₀ hU').mpr (by
    rw [mul_comm]; exact (div_lt_iff₀ hδ).mp hu)
  refine ⟨7*log U,mul_nonneg (by norm_num) (log_nonneg (by linarith)),?_⟩
  filter_upwards [endpoint_growth,(log_power_grows hα).eventually_ge_atTop (U^8),
    tendsto_log_atTop.eventually_ge_atTop 2,eventually_ge_atTop 1] with X hg hX hl hx
  intro y hy hyX f B hf hB hm
  have hx' := zero_lt_one.trans_le hx
  obtain ⟨hN,hl'⟩ := log_floor_lower hx
  have hL : 0 < log X := by linarith
  have hy' : 1 ≤ y := (one_le_exp_iff.mpr (rpow_nonneg hL.le _)).trans hy
  have h₁ := log_le_log (exp_pos _) hy
  rw [log_exp] at h₁
  have h₂ := div_le_div₀ hL.le (log_le_log (zero_lt_one.trans_le hy') hyX)
    (by norm_num : (0:ℝ) < 2) hU
  have h₃ : 264 / U * ⌊X⌋₊ <
      ‖∑ n ∈ Ioc 0 ⌊X⌋₊, marked y f B n * twist (1 : DirichletCharacter ℂ 1) 0 n‖ := by
    have e : (∑ n ∈ Ioc 0 ⌊X⌋₊, marked y f B n * twist (1 : DirichletCharacter ℂ 1) 0 n) =
        ∑ n ∈ Ioc 0 ⌊X⌋₊, marked y f B n := by
      refine sum_congr rfl fun n hn => ?_
      rw [level_one _ _ (mem_Ioc.mp hn).1]
      simp [arch]
    rw [e]
    rw [tmean_zero,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx',
      le_div_iff₀ hx'] at hm
    exact (mul_lt_mul_of_pos_right h₀ (Nat.cast_pos.mpr hN)).trans_le
      ((mul_le_mul_of_nonneg_left (Nat.floor_le hx'.le) hδ.le).trans hm)
  obtain ⟨t,ht,hd⟩ := he y _ hy' (hX.trans h₁) hN (by linarith) f B hf hB 1 1 0 h₃
  rw [level_one_distance,sub_zero] at hd
  have hl₀ := log_nonneg (show (1:ℝ) ≤ ⌊X⌋₊ by exact_mod_cast hN)
  exact ⟨t,ht.trans ((pow_le_pow_left₀ hl₀ (by
    linarith [log_le_log (Nat.cast_pos.mpr hN) (Nat.floor_le hx'.le)] : log ⌊X⌋₊ ≤ 2*log X) _).trans hg),hd⟩

theorem pin_correction (hGRH : DirichletLNonvanishingRightOfHalf)
    (hγ : 0 < γ) (C : ℝ) :
    ∀ᶠ X : ℝ in atTop, ∀ z y : ℝ, exp ((log X)^γ) ≤ z → z ≤ y → y ≤ X →
    ∀ f : ℕ → ℂ, CompleteDisk f → (∀ p ∈ primes z, f p = 1) →
    ∀ t : ℝ, |t| ≤ X → distSq f (arch t) y ≤ C → |t| < 400 := by
  filter_upwards [polynomial_separation hGRH le_rfl hγ,eventually_ge_atTop 1,
    loglog_grows.eventually_ge_atTop (C/(γ/16))] with X h hx hl
  intro z y hz hy hyX f hf hf' t ht hd
  have h₁ : distSq f (twist (1 : DirichletCharacter ℂ 1) 0) z = 0 := by
    rw [level_one_distance,distSq]
    exact sum_eq_zero (fun p hp => by simp [hf' p hp,arch])
  rw [← level_one_distance (1 : DirichletCharacter ℂ 1)] at hd
  have h₂ := (distance_mono hf.disk _ _ hy).trans hd
  have h₃ : C ≤ γ/16 * log (log X) := by
    rw [mul_comm]; exact (div_le_iff₀ (by positivity)).mp hl
  have e := h z hz (hy.trans hyX) f f hf hf (fun _ _ => rfl) 1 1
    (by simpa using hx) (by simpa using hx) 1 1 0 t (by simp; linarith)
    (by simpa using ht) (by rw [h₁,zero_add]; exact h₂.trans h₃)
  simpa using e.2

end
end AffineElliott
end
