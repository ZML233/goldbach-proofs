import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A058Affine
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A078Terminal
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A091Affine

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- AffineElliott.Outer
/-! # Single arrays, exact dilation and the logarithmic range of the tests -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


open ArrayChowla (Signal signalAt)
open ArrayChowla.Ladder (Spot R)

/-- The prime identities in Proposition 2.1. Only the phases of the individual
primes are used here. No compatibility between different outer indices is needed. -/
def PrimeAction (X : ℕ → ℝ) (s : ℕ → Signal 0) (γ : ℝ) : Prop :=
  ∀ᶠ i in atTop, ∀ p : ℕ, p.Prime → (p:ℝ) ≤ exp ((log (X i))^γ) →
    ∀ n : ℕ, 0 < n → (s i).value (p*n) = (s i).phase p * (s i).value n

/-- The uniform estimate (twist) in Proposition 2.1. We write the logarithm of
a ratio as a difference, and clear the normalizing factor y. -/
def TwistSavings (X : ℕ → ℝ) (s : ℕ → Signal 0) (c : ℝ) : Prop :=
  ∀ A : ℝ, 1 ≤ A → ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop,
    ∀ q : ℕ, [NeZero q] → (q:ℝ) ≤ (log (X i))^A →
    ∀ χ : DirichletCharacter ℂ q, ∀ t : ℝ, |t| ≤ (X i)^A →
    ∀ y : ℝ, 0 < y → |log y - log (X i)| ≤ A * (R (X i))^2 →
    ‖∑ n ∈ Ioc 0 ⌊y⌋₊, (s i).value n * χ n * (n:ℂ)^((t:ℂ)*Complex.I)‖ ≤
      C * y / (log (X i))^c

/-- The two analytic hypotheses for a sequence of arrays. -/
def ArrayControl (X : ℕ → ℝ) (s : ℕ → Signal 0) : Prop :=
  Tendsto X atTop atTop ∧ (∃ γ : ℝ, 0 < γ ∧ PrimeAction X s γ) ∧
    ∃ c : ℝ, 0 < c ∧ TwistSavings X s c

variable {X : ℕ → ℝ} {s : ℕ → Signal 0} {γ c : ℝ}

/-- Product extension of the phase at each fixed positive integer, even if the
original phases were specified on primes alone. -/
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
  exact ⟨@Signal.unit _ (s i) p,hi p hp hl⟩

theorem eventually_log_multiple {γ : ℝ} (hγ : 0 < γ) {A : ℝ} (hA : 0 < A) :
    ∀ᶠ X : ℝ in atTop, A * R X ≤ (log X)^γ := by
  have ho := (isLittleO_log_rpow_rpow_atTop 1 hγ).def (inv_pos.mpr hA)
  filter_upwards [tendsto_log_atTop.eventually ho,
    tendsto_log_atTop.eventually_gt_atTop 0] with x hx hl
  change ‖log (log x) ^ (1:ℝ)‖ ≤ A⁻¹ * ‖(log x)^γ‖ at hx
  rw [rpow_one,norm_of_nonneg (rpow_nonneg hl.le γ),← div_eq_inv_mul] at hx
  exact (mul_comm _ _).le.trans ((le_div_iff₀ hA).mp ((le_abs_self _).trans hx))

/-- Base changes by a fixed power of log X preserve the two logarithmic
scales. Both comparisons hold uniformly for all such changes. -/
theorem nearby_logs (A : ℕ) : ∀ᶠ X : ℝ in atTop,
    ∀ x : ℝ, 1 < x → |log x - log X| ≤ A * R X →
      log X / 2 ≤ log x ∧ log x ≤ 2 * log X ∧ R x ≤ 2 * R X := by
  filter_upwards [eventually_log_multiple (γ:=1) zero_lt_one
      (A:=2*(A:ℝ)+1) (by positivity),
    ArrayChowla.Ladder.R_tendsto.eventually_ge_atTop 1,
    tendsto_log_atTop.eventually_gt_atTop 0] with X h hR hX
  rw [rpow_one] at h
  intro x hx hd
  rw [abs_le] at hd
  have hu : log x ≤ 2 * log X := by linarith
  refine ⟨by linarith,hu,?_⟩
  have hh := Real.log_le_log (log_pos hx) hu
  rw [log_mul (by norm_num) hX.ne'] at hh
  unfold R at *
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

end
end ShiftAffine
end

-- AffineElliott.Missing
/-! # The missing-candidate case of subtraction -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


open ArrayChowla (Signal)
variable {y α c ε A D X : ℝ} {f B : ℕ → ℂ}

/-- Raw data at one phase site. The cofactor test need not be multiplicative. -/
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

abbrev PhaseSite.signal (s : PhaseSite) : Signal 0 where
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

/-- Absence of a candidate, with exactly the exponents needed in Lemma 3.2. -/
theorem no_fit_control {X : ℕ → ℝ} {s : ℕ → PhaseSite} (hX : Tendsto X atTop atTop)
    (hc : 0 < c) (hα : 8*c ≤ α) (hε : 9*c ≤ ε)
    (hs : ∀ᶠ i in atTop, (s i).admissible (X i) α)
    (hn : ∀ A : ℝ, 1 ≤ A → ∀ᶠ i in atTop, ¬HasFit (s i).f (X i) (s i).cutoff A ε) :
    PrimeAction X (fun i => (s i).signal) α ∧ TwistSavings X (fun i => (s i).signal) c := by
  constructor
  · filter_upwards [hs] with i hi p hp h n h'
    change (s i).value (p*n) =
      (if p = 0 then 1 else (s i).f p) * (s i).value n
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
end ShiftAffine
end

-- AffineElliott.SiteModel
/-! # The single-site model and its exact convolution identities -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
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
  rw [PhaseSite.middle,ShiftAffine.middle_flat _ _ _ d hd h n hn,observe_flat hzy _ d hd h n hn]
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
end ShiftAffine
end

-- AffineElliott.Candidate
/-! # Candidates and uniform bounds for the two divisor expansions -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


/-- A primitive character with its level and a real height. -/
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

/-- Conditions on the scales in the near case. -/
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
end ShiftAffine
end

-- AffineElliott.Near
/-! # Subtraction in the aligned character and frequency range -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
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
end ShiftAffine
end

-- AffineElliott.Far
/-! # A common exception for the original site and its model -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


open ErdosGRH
variable {A D α γ ε η : ℝ} {b : ℕ}

def nearby (c : Candidate) (ψ : DirichletCharacter ℂ b) (t X : ℝ) :=
  Aligned c.χ (ψ.ringHomComp (starRingEnd ℂ)) ∧ |c.t+t| ≤ 400+(2*log X)^8

/-- The same exceptional set works for every function matching the site
below z. Primes outside that range need no comparison. -/
theorem localize_test (hGRH : DirichletLNonvanishingRightOfHalf)
    (hA : 1 ≤ A) (hD : 1 ≤ D) (hγ : 0 < γ) (hη : 0 < η)
    (hα : 8*η ≤ α) (hε : ε+7*η ≤ γ/16) :
    ∀ᶠ X : ℝ in atTop, ∀ (s : PhaseSite) (c : Candidate), s.admissible X α →
    c.fits s X D ε → ∀ z : ℝ, exp ((log X)^γ) ≤ z → z ≤ s.cutoff →
    ∀ (b : ℕ) [NeZero b], (b:ℝ) ≤ (log X)^A → ∀ ψ : DirichletCharacter ℂ b,
    ∀ t : ℝ, |t| ≤ X^A → ∀ x : ℝ, 0 < x → |log x-log X| ≤ A*(log (log X))^2 →
    ∀ f B : ℕ → ℂ, CompleteDisk f → (∀ n, 0 < n → ‖B n‖ ≤ 1) →
    (∀ p ∈ primes z, s.f p = f p) →
    264*x/(log X)^η < ‖tested ψ t x (marked s.cutoff f B)‖ → nearby c ψ t X := by
  filter_upwards [twist_witness hA hη hα,endpoint_growth,eventually_ge_atTop 2,
    tendsto_log_atTop.eventually_ge_atTop 1,
    separate_twists hGRH (show 1 ≤ D+A+A by linarith) hγ] with X hw h₀ hx hl hs
  intro s c had hc z hz hzy b hb hq ψ t ht x hp he f B hf hB ha hh
  obtain ⟨u,hu,hd⟩ := hw _ had.1 had.2 f B hf hB b ψ t x hp he hh
  have hu' := (hu.trans h₀).trans (self_le_rpow_of_one_le (by linarith) hA)
  have hm := difference_box hx hA hu' ht
  have h₁ := (distance_mono s.phase.1.disk c.χ c.t hzy).trans hc.2.2
  have h₂ := (distance_mono hf.disk _ _ hzy).trans hd
  have h₃ := mul_le_mul_of_nonneg_right hε (log_nonneg hl)
  have he' : 1 ≤ X := by linarith
  obtain ⟨e,k⟩ := hs z hz (hzy.trans had.2) s.f f s.phase.1 hf ha c.q b
    (hc.1.trans (rpow_le_rpow_of_exponent_le hl (by linarith)))
    (hq.trans (rpow_le_rpow_of_exponent_le hl (by linarith))) c.χ
    (ψ.ringHomComp (starRingEnd ℂ)) c.t (u-t)
    (hc.2.1.trans (rpow_le_rpow_of_exponent_le he' (by linarith)))
    (hm.trans (rpow_le_rpow_of_exponent_le he' (by linarith))) (by linarith only [h₁,h₂,h₃])
  refine ⟨e,?_⟩
  rw [abs_lt] at k
  rw [abs_le] at hu ⊢
  constructor <;> linarith

theorem far_saving (hGRH : DirichletLNonvanishingRightOfHalf)
    (hA : 1 ≤ A) (hD : 1 ≤ D) (hγ : 0 < γ) (hη : 0 < η)
    (hα : 8*η ≤ α) (hε : ε+7*η ≤ γ/16) :
    ∀ᶠ X : ℝ in atTop, ∀ (s : PhaseSite) (c : Candidate), s.admissible X α →
    c.fits s X D ε → ∀ z : ℝ, exp ((log X)^γ) ≤ z → z ≤ s.cutoff →
    ∀ (b : ℕ) [NeZero b], (b:ℝ) ≤ (log X)^A → ∀ ψ : DirichletCharacter ℂ b,
    ∀ t : ℝ, |t| ≤ X^A → ∀ x : ℝ, 0 < x → |log x-log X| ≤ A*(log (log X))^2 →
    ¬nearby c ψ t X → ‖tested ψ t x (s.residual X z c.H)‖ ≤ 264*x/(log X)^η := by
  filter_upwards [localize_test hGRH hA hD hγ hη hα hε,eventually_gt_atTop 0] with X hw hx
  intro s c had hc z hz hzy b hb hq ψ t ht x hp he h
  have hh := hw s c had hc z hz hzy b hq ψ t ht x hp he
  refine tested_bound (tested_subtract s _ X z ψ t x)
    (s.amplitude_bound z c.phase hx) (le_of_not_gt (fun e => h
      (hh s.f s.B s.phase.1 s.bounded (fun _ _ => rfl) e))) ?_
  have hg := (s.model_phase z c.phase).1
  have ee : tested ψ t x (s.model z c.H) =
      tested ψ t x (marked s.cutoff (s.model z c.H) (s.model z c.H)) := by
    rw [unmarked hg.disk]
    exact sum_congr rfl fun n hn => by rw [positivePart,ite_eq_right (mem_Ioc.mp hn).1.ne']
  rw [ee]
  refine le_of_not_gt fun e => h (hh _ _ hg hg.2.1 ?_ e)
  intro p hp
  obtain ⟨pr,hz'⟩ := (primes_mem ((exp_pos _).le.trans hz)).mp hp
  exact (s.model_small c.phase pr.pos hz').symm

end
end ShiftAffine
end

-- AffineElliott.ArrayScales
/-! # Transferring twist estimates to all bases used by the length argument -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


open ArrayChowla (Signal signalAt rot)
open ArrayChowla.Ladder (Spot R Zone TestsAt arrays)
open ArrayChowla.Terminal (rate)

variable {X : ℕ → ℝ} {s : ℕ → Signal 0} {γ c : ℝ}

/-- At nearby bases every fixed set of terminal savings is absorbed by a
single power of the outer logarithm. -/
theorem nearby_rates (A : ℕ) {C : ℝ} (hC : 0 < C) (hc : 0 < c) :
    ∀ᶠ X : ℝ in atTop, ∀ x : ℝ, 1 < x → 0 ≤ R x → |log x - log X| ≤ A * R X →
    ∀ k : ℕ, k ≤ A → C * rate x k ≤ (log X)^c := by
  have h : ∀ᶠ x : ℝ in atTop, ∀ k ∈ Iic A, rate x k < exp ((c/4)*R x) :=
    (eventually_all_finset _).mpr fun k _ => ArrayChowla.Terminal.rate_lt_exp k (by positivity)
  obtain ⟨b,hb⟩ := eventually_atTop.mp h
  filter_upwards [nearby_logs A, tendsto_log_atTop.eventually_ge_atTop (2*b),
    tendsto_log_atTop.eventually_gt_atTop 0,
    ArrayChowla.Ladder.R_tendsto.eventually_ge_atTop (2 * log C / c)] with X hN hl hX hcX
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

theorem signal_twist_sum (σ : Signal 0) {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) (m : ℕ) :
    (∑ n ∈ Ioc 0 m, @signalAt _ σ n * χ n * (n:ℂ)^((t:ℂ)*Complex.I)) =
      ∑ n ∈ Ioc 0 m, σ.value n * χ n * (n:ℂ)^((t:ℂ)*Complex.I) := by
  exact sum_congr rfl fun n hn => by simp [signalAt,(mem_Ioc.mp hn).1.ne']

/-- The input for the raising and terminal steps follows uniformly from
the two hypotheses of Proposition 2.1 at the original scale. -/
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
    (ArrayChowla.Ladder.R_tendsto.comp hX).eventually_ge_atTop 1,
    hX.eventually_gt_atTop 1] with i hact htw hnear hrate hd hR hx'
  change 1 ≤ R (X i) at hR
  have hL := log_pos hx'
  have h₀ := zero_lt_one.trans hx'
  let _ : Signal 0 := s i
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
    simpa only [signalAt,rot,ite_eq_right hn,ite_eq_right hpn] using
      hact p hpr hb n (Nat.pos_of_ne_zero hn)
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
    refine (mul_le_mul_of_nonneg_right hmain (ArrayChowla.Terminal.rate_pos _ _).le).trans ?_
    rw [div_mul_eq_mul_div,div_le_iff₀ hpos]
    linarith [mul_le_mul_of_nonneg_left hpow hy.le]

/-- Joint convergence in scale and estimates. The function used inside
a given argument is indexed by i everywhere, including at the changed bases. -/
theorem tendsto_arrays (h : ArrayControl X s) :
    Tendsto (fun i => (⟨s i,X i⟩ : Spot)) atTop arrays := by
  obtain ⟨hX,⟨γ,hγ,hp⟩,c,hc,ht⟩ := h
  apply tendsto_iff_forall_eventually_mem.mpr
  intro U hU
  obtain ⟨A,hA⟩ := ArrayChowla.Ladder.arrays_iff.mp (show ∀ᶠ d in arrays, d ∈ U from hU)
  have hz : ∀ᶠ i in atTop, ∀ a ∈ Iic A, Zone a ⟨s i,X i⟩ :=
    (eventually_all_finset _).mpr fun a _ => array_zone hX hγ hp hc ht a
  filter_upwards [hX.eventually_ge_atTop A,hz] with i hi ha
  exact hA _ ⟨hi,fun a h => ha a (mem_Iic.mpr h)⟩

end
end ShiftAffine
end

-- AffineElliott.DriftScales
/-! # The scales in the uniform subtraction estimate -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


variable {X A α κ V : ℝ}

def splitScale (X α : ℝ) := exp ((log X)^(α/3))

def driftScale (X α : ℝ) := (log X)^(α/120)

def fitCost (α : ℝ) := (α/1000)^2

def subtractRate (α : ℝ) := fitCost α / 100

theorem scale_pow (hl : 0 < log X) (α : ℝ) :
    (driftScale X α)^120 = (log X)^α ∧ (driftScale X α)^40 = (log X)^(α/3) ∧
    (driftScale X α)^60 = (log X)^(α/2) := by
  simp only [driftScale,← rpow_mul_natCast hl.le]
  refine ⟨?_,?_,?_⟩ <;> congr 1 <;> norm_num <;> ring

theorem drift_scales (hα : 0 < α) (hκ : 0 < κ) (hk : 6*κ ≤ α/120) :
    ∀ᶠ X : ℝ in atTop, ∀ s : PhaseSite, s.admissible X α →
      DriftRange s X (splitScale X α) κ (driftScale X α) := by
  filter_upwards [eventually_gt_atTop 0,tendsto_log_atTop.eventually_ge_atTop 1,mertens_twice,
    (log_power_grows (show 0 < α/120 by positivity)).eventually_ge_atTop 2] with X hx hl hm hv
  intro s had
  have hl₀ := zero_lt_one.trans_le hl
  obtain ⟨h₁,h₂,_⟩ := scale_pow hl₀ α
  have hg := (exp_pos _).trans_le had.1
  have hzy : splitScale X α ≤ s.cutoff :=
    (exp_le_exp.mpr (rpow_le_rpow_of_exponent_le hl (by linarith : α/3 ≤ α))).trans had.1
  have hz : 1 ≤ splitScale X α := one_le_exp_iff.mpr (rpow_nonneg hl₀.le _)
  have hy := log_le_log (exp_pos _) had.1
  rw [log_exp,← h₁] at hy
  refine ⟨hx,hv,hz.trans hzy,hy,hy.trans (log_le_log hg had.2),hz,hzy,
    by rw [splitScale,log_exp,h₂],hκ,hm _ had.2,?_⟩
  rw [driftScale,← le_log_iff_exp_le (by positivity),log_rpow hl₀]
  exact mul_le_mul_of_nonneg_right hk (log_nonneg hl)

theorem short_modulus (hA : 1 ≤ A) (hα : 0 < α) :
    ∀ᶠ X : ℝ in atTop, ∀ b : ℕ, 0 < b → (b:ℝ) ≤ (log X)^A →
      (b:ℝ) ≤ splitScale X α ∧ 1+log b ≤ driftScale X α := by
  filter_upwards [tendsto_log_atTop.eventually_ge_atTop 1,loglog_grows.eventually_ge_atTop 1,
    loglog_power 1 (show 0 < α/120 by positivity) (1+A) (by linarith)] with X hl hr he
  rw [pow_one] at he
  intro b hb hb'
  have h := log_le_log (Nat.cast_pos.mpr hb) hb'
  rw [log_rpow (zero_lt_one.trans_le hl)] at h
  have h' : 1+log b ≤ driftScale X α := by unfold driftScale; linarith
  exact ⟨(log_le_iff_le_exp (Nat.cast_pos.mpr hb)).mp ((by linarith : log b ≤ driftScale X α).trans
    (rpow_le_rpow_of_exponent_le hl (by linarith))),h'⟩

theorem polylog_budget {L : ℝ} (hl : 2000 ≤ L) :
    (3 + (400+(2*L)^8)*(2*L))*L ≤ L^11 := by
  have hl₁ : 1 ≤ L := by linarith
  have hl₀ := zero_lt_one.trans_le hl₁
  calc
    _ = 3*L + 800*L^2 + 512*L^10 := by ring
    _ ≤ 1315 * L^10 := by
      linarith [le_self_pow₀ hl₁ (show 10 ≠ 0 by decide),
        pow_le_pow_right₀ hl₁ (by decide : 2 ≤ 10)]
    _ ≤ _ := by rw [pow_succ L 10,mul_comm]; gcongr; linarith

theorem frequency_room (hA : 1 ≤ A) (hα : 0 < α) :
    ∀ᶠ X : ℝ in atTop, ∀ x : ℝ, |log x-log X| ≤ A*(log (log X))^2 →
      |log x-log X| ≤ (driftScale X α)^60/4 ∧
      ∀ y : ℝ, 1 ≤ y → y ≤ X → ∀ t : ℝ, |t| ≤ 400+(2*log X)^8 →
        (3+|t| * log x)*log y ≤ exp ((driftScale X α)^60) := by
  filter_upwards [tendsto_log_atTop.eventually_ge_atTop 2000,
    loglog_power 2 (show 0 < α/2 by positivity) (4*A) (by linarith),
    loglog_power 2 (show (0:ℝ) < 1 by norm_num) A (by linarith),
    loglog_power 1 (show 0 < α/2 by positivity) 11 (by norm_num)] with X hl h₁ h₂ h₃
  have h₀ : 0 < log X := by linarith
  rw [rpow_one] at h₂
  rw [pow_one] at h₃
  intro x he
  rw [(scale_pow h₀ α).2.2]
  refine ⟨by linarith,?_⟩
  intro y hy hyX t ht
  have hlx : 0 ≤ log x := by linarith [(abs_le.mp he).1]
  have hux : log x ≤ 2 * log X := by linarith [(abs_le.mp he).2]
  have hy' := log_nonneg hy
  have hly := log_le_log (zero_lt_one.trans_le hy) hyX
  calc
    _ ≤ (3+(400+(2*log X)^8)*(2*log X))*log X := by gcongr
    _ ≤ _ := polylog_budget hl
    _ ≤ _ := by
      rw [← log_le_iff_le_exp (by positivity),log_pow]
      norm_num
      exact h₃

end
end ShiftAffine
end

-- AffineElliott.Joint
/-! # Moving any specified site of an affine product to the front -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {X : ℕ → ℝ}
    {w : ℕ → ℕ → ℂ} {I : ℕ → Finset ℕ} {α : ℝ}

/-- The raw sum without placing structure on the site functions. -/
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

/-- The sampling and the array arguments meet here. No moment condition
or specified rate for the fixed dilations is imposed at the other sites. -/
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
end ShiftAffine
end

-- AffineElliott.FixedMean
/-! # A fixed size inverse estimate with bounded frequency correction -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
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

/-- If the fitted function is identically one on the low primes, separation
shrinks the height from any power of the logarithm to an absolute constant. -/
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
end ShiftAffine
end

-- AffineElliott.Subtraction
/-! # Lemma 3.2 for every choice of candidate in a fixed box -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


open ErdosGRH
open ArrayChowla (Signal)
variable {A D α X z : ℝ} {H : ℕ → ℂ}

theorem subtraction_parameters (hα : 0 < α) (hu : α ≤ 1) :
    0 < subtractRate α ∧ 8*subtractRate α ≤ α ∧
    fitCost α + 7*subtractRate α ≤ (α/3)/16 ∧ subtractRate α ≤ α/120 := by
  unfold subtractRate fitCost
  refine ⟨by positivity,?_⟩
  constructor
  · nlinarith
  constructor <;> nlinarith

/-- The oscillatory estimate in the second case of Lemma 3.2.
All quantifiers after X are uniform, including the choice of primitive fit. -/
theorem subtraction_estimate (hGRH : DirichletLNonvanishingRightOfHalf)
    (hα : 0 < α) (hu : α ≤ 1) (hD : 1 ≤ D) (hA : 1 ≤ A) :
    ∀ᶠ X : ℝ in atTop, ∀ (s : PhaseSite) (c : Candidate), s.admissible X α →
    c.fits s X D (fitCost α) →
    ∀ (b : ℕ) [NeZero b], (b:ℝ) ≤ (log X)^A → ∀ ψ : DirichletCharacter ℂ b,
    ∀ t : ℝ, |t| ≤ X^A → ∀ x : ℝ, 0 < x → |log x-log X| ≤ A*(log (log X))^2 →
    ‖tested ψ t x (s.residual X (splitScale X α) c.H)‖ ≤ 43000*x/(log X)^(subtractRate α) := by
  obtain ⟨hη,he,hε,hv⟩ := subtraction_parameters hα hu
  filter_upwards [far_saving hGRH hA hD (by positivity) hη he hε,short_modulus hA hα,
    frequency_room hA hα,tendsto_log_atTop.eventually_ge_atTop 1,
    drift_scales hα (show 0 < α/1000 by positivity) (by linarith)] with X hf hb ht hl hs
  intro s c had hc b h₀ hq ψ t hth x hx he'
  have hr := hs s had
  by_cases h : nearby c ψ t X
  · obtain ⟨a,e⟩ := hb b (NeZero.pos b) hq
    obtain ⟨u,v⟩ := ht x he'
    have hi := hc.near hr h.1 a e hx u (v _ hr.cutoff had.2 _ h.2)
    have hh : 1 ≤ driftScale X α := by linarith [hr.large]
    have hk : (log X)^(subtractRate α) ≤ (driftScale X α)^18 :=
      (rpow_le_rpow_of_exponent_le hl hv).trans (le_self_pow₀ hh (by decide))
    exact hi.trans (div_le_div_of_nonneg_left (by positivity)
      (rpow_pos_of_pos (by linarith) _) hk)
  · have hl' := zero_lt_one.trans_le hl
    refine (hf s c had hc (splitScale X α) le_rfl hr.nested b hq ψ t hth x hx he' h).trans ?_
    gcongr
    norm_num

theorem PhaseSite.amplitude_disk (s : PhaseSite) (X z : ℝ) (hH : Phase H) :
    ‖s.amplitude X z H‖ ≤ 1 := by
  by_cases h : 0 < X
  · exact s.amplitude_bound z hH h
  have e : ⌊X⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
  simp [PhaseSite.amplitude,tmean,e]

theorem PhaseSite.approx_bound (s : PhaseSite) (X z : ℝ) (hH : Phase H) (n : ℕ) :
    ‖s.approx X z H n‖ ≤ 1 := by
  by_cases h : n = 0
  · simp [PhaseSite.approx,positivePart,h]
  rw [PhaseSite.approx,norm_mul,positivePart,ite_eq_right h,
    (s.model_phase _ hH).2 _ (Nat.pos_of_ne_zero h),mul_one]
  exact s.amplitude_disk X z hH

theorem PhaseSite.residual_bound (s : PhaseSite) (X z : ℝ) (hH : Phase H) (n : ℕ) :
    ‖s.residual X z H n‖ ≤ 1 := by
  refine tested_bound (v:=s.value n) (a:=1) (w:=s.approx X z H n)
    (by rw [PhaseSite.residual,one_mul]) norm_one.le (s.bound n) (s.approx_bound X z hH n)

theorem PhaseSite.approx_acts (s : PhaseSite) (X : ℝ) (hH : Phase H) {d n : ℕ}
    (hd : 0 < d) (hz : (d:ℝ) ≤ z) (hn : 0 < n) :
    s.approx X z H (d*n) = s.f d * s.approx X z H n := by
  rw [PhaseSite.approx,positivePart,ite_eq_right (Nat.mul_pos hd hn).ne',PhaseSite.approx,
    positivePart,ite_eq_right hn.ne',(s.model_phase _ hH).1.2.2 _ _ hd hn,
    s.model_small hH hd hz,mul_left_comm]

theorem PhaseSite.residual_acts (s : PhaseSite) (X : ℝ) (hH : Phase H)
    (hzy : z ≤ s.cutoff) {d n : ℕ} (hd : 0 < d) (hz : (d:ℝ) ≤ z) (hn : 0 < n) :
    s.residual X z H (d*n) = s.f d * s.residual X z H n := by
  rw [PhaseSite.residual,s.acts hd (hz.trans hzy) hn,s.approx_acts _ hH hd hz hn,
    ← mul_sub,mul_div_assoc]
  rfl

abbrev PhaseSite.remainder (s : PhaseSite) (c : Candidate) (X α : ℝ) : Signal 0 where
  value := s.residual X (splitScale X α) c.H
  phase := s.signal.phase
  bound := s.residual_bound X _ c.phase
  unit := s.signal.unit

/-- Lemma 3.2, second case. The first case is no_fit_control. -/
theorem subtraction_control (hGRH : DirichletLNonvanishingRightOfHalf)
    {X : ℕ → ℝ} {s : ℕ → PhaseSite} {c : ℕ → Candidate}
    (hX : Tendsto X atTop atTop) (hα : 0 < α) (hu : α ≤ 1) (hD : 1 ≤ D)
    (hs : ∀ᶠ i in atTop, (s i).admissible (X i) α)
    (hc : ∀ᶠ i in atTop, (c i).fits (s i) (X i) D (fitCost α)) :
    PrimeAction X (fun i => (s i).remainder (c i) (X i) α) (α/3) ∧
    TwistSavings X (fun i => (s i).remainder (c i) (X i) α) (subtractRate α) := by
  constructor
  · filter_upwards [hs,(tendsto_log_atTop.comp hX).eventually_ge_atTop 1] with i hi hl p hp hz n hn
    have he : splitScale (X i) α ≤ (s i).cutoff :=
      (exp_le_exp.mpr (rpow_le_rpow_of_exponent_le hl (by linarith : α/3 ≤ α))).trans hi.1
    change (s i).residual _ (splitScale (X i) α) (c i).H (p*n) =
      (if p = 0 then 1 else (s i).f p) * _
    rw [ite_eq_right hp.ne_zero]
    exact (s i).residual_acts _ (c i).phase he hp.pos hz hn
  intro A hA
  refine ⟨43000,by norm_num,?_⟩
  filter_upwards [hs,hc,hX.eventually (subtraction_estimate hGRH hα hu hD hA)]
    with i hi hfit he b hb hq ψ t ht x hx h
  have hh := he _ _ hi hfit b hq ψ t ht x hx h
  simp only [tested,twist,← mul_assoc] at hh
  exact hh

end
end ShiftAffine
end

-- AffineElliott.SignTwist
/-! # Strong aperiodicity of Liouville and tests of rough observations by characters -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


open ErdosGRH
variable {q : ℕ} {χ : DirichletCharacter ℂ q}

/-- Test of one fixed character, allowing the height to grow with the prime cutoff. -/
def Evades (f : ℕ → ℂ) (χ : DirichletCharacter ℂ q) :=
  ∀ C : ℝ, ∀ᶠ X : ℝ in atTop, ∀ t : ℝ, |t| ≤ X → C < distSq f (twist χ t) X

theorem liouville_strong (hGRH : DirichletLNonvanishingRightOfHalf) : Strong liou := by
  intro q hq χ C
  let _ : NeZero q := ⟨hq.ne'⟩
  filter_upwards [liouville_distance hGRH (A:=1) zero_le_one (α:=1) one_pos
    (by norm_num : (0:ℝ) < 1/2),eventually_ge_atTop (q:ℝ),eventually_gt_atTop 0,
    loglog_grows.eventually_gt_atTop (2*C)] with X h hq' hx hl t ht
  exact lt_of_lt_of_le (by linarith) (h X (by rw [rpow_one,exp_log hx]) le_rfl
    q (by rwa [rpow_one]) χ t (by rwa [rpow_one]))

theorem unit_phase : Phase (fun _ => 1) :=
  ⟨⟨rfl,fun _ _ => norm_one.le,fun _ _ _ _ => (one_mul _).symm⟩,fun _ _ => norm_one⟩

theorem unit_evades (hGRH : DirichletLNonvanishingRightOfHalf)
    [NeZero q] (hχ : χ ≠ 1) : Evades (fun _ => 1) χ := by
  intro C
  filter_upwards [polynomial_separation hGRH (A:=1) le_rfl (γ:=1) one_pos,
    eventually_ge_atTop (q:ℝ),eventually_ge_atTop 1,
    loglog_grows.eventually_ge_atTop (16*C)] with X hs hq' hx hl t ht
  have hx' := zero_lt_one.trans_le hx
  by_contra! h
  have hd : distSq (fun _ => 1) (twist (1 : DirichletCharacter ℂ 1) 0) X = 0 := by
    rw [level_one_distance]
    simp [distSq,arch]
  have hw := hs X (by rw [rpow_one,exp_log hx']) le_rfl _ _ unit_phase.1 unit_phase.1
    (fun _ _ => rfl) 1 q (by simpa) (by rwa [rpow_one]) 1 χ 0 t
    (by rw [abs_zero,rpow_one]; exact hx'.le) (by rwa [rpow_one]) (by linarith)
  obtain ⟨e,hh⟩ := hw.1.descend DirichletCharacter.isPrimitive_one_level_one
  exact hχ (hh.symm.trans (map_one _))

def parityPhase (e : Bool) : ℕ → ℂ := if e then liou else fun _ => 1

theorem parity_phase (e : Bool) : Phase (parityPhase e) := by
  cases e
  · exact unit_phase
  exact liou_phase

theorem parity_evades (hGRH : DirichletLNonvanishingRightOfHalf)
    [NeZero q] (e : Bool) (h : e = true ∨ χ ≠ 1) :
    Evades (parityPhase e) (χ.ringHomComp (starRingEnd ℂ)) := by
  cases e
  · exact unit_evades hGRH ((MulChar.ringHomComp_ne_one_iff (starRingEnd ℂ).injective).mpr
      (h.resolve_left (by decide)))
  exact liouville_strong hGRH q (NeZero.pos q) _

variable {X y : ℕ → ℝ} {f : ℕ → ℂ} {B : ℕ → ℕ → ℂ} {r : ℝ}

theorem scalar_scale (hX : Tendsto X atTop atTop) (hr : 0 < r) :
    Tendsto (fun i => r*X i) atTop atTop := hX.const_mul_atTop hr

theorem slow_prefix_range (hX : Tendsto X atTop atTop) (hr : 0 < r) :
    ∀ᶠ i in atTop, 0 < ⌊r*X i⌋₊ ∧ log (X i) / 2 ≤ log ⌊r*X i⌋₊ := by
  filter_upwards [(scalar_scale hX hr).eventually_ge_atTop 1,hX.eventually_gt_atTop 0,
    (tendsto_log_atTop.comp hX).eventually_ge_atTop (2-2*log r)] with i h hx hl
  obtain ⟨h₁,h₂⟩ := log_floor_lower h
  rw [log_mul hr.ne' hx.ne'] at h₂
  change 2 - 2*log r ≤ log (X i) at hl
  exact ⟨h₁,by linarith⟩

theorem slow_twist (hX : Tendsto X atTop atTop) (hy : Tendsto y atTop atTop)
    (hy' : ∀ᶠ i in atTop, y i ≤ X i) (hf : CompleteDisk f)
    (hB : ∀ i n, 0 < n → ‖B i n‖ ≤ 1)
    (hχ : Evades f (χ.ringHomComp (starRingEnd ℂ))) (hr : 0 < r) :
    negligible X (fun i => ∑ n ∈ Ioc 0 ⌊r*X i⌋₊, marked (y i) f (B i) n * χ n) := by
  intro ε hε
  obtain ⟨U,hu,he,h⟩ := ((eventually_ge_atTop (2:ℝ)).and
    ((eventually_ge_atTop (264*r/ε)).and cutoff_inverse)).exists
  have hu' : 0 < U := by linarith
  filter_upwards [hy.eventually_ge_atTop 1,hy.eventually (tendsto_log_atTop.eventually_ge_atTop (U^8)),
    hy',slow_prefix_range hX hr,hy.eventually (hχ (7*log U)),
    hy.eventually (cutoff_polylog U),hX.eventually_gt_atTop 0] with i hi hl hs hN hd hP hx
  have ht : log (y i) / U ≤ log ⌊r*X i⌋₊ :=
    (div_le_div₀ (log_nonneg (hi.trans hs)) (log_le_log (zero_lt_one.trans_le hi) hs)
      (by norm_num : (0:ℝ)<2) hu).trans hN.2
  have hb : 264/U * ⌊r*X i⌋₊ ≤ ε * X i := by
    apply (mul_le_mul_of_nonneg_left (Nat.floor_le (mul_pos hr hx).le) (by positivity : 0 ≤ 264/U)).trans
    rw [← mul_assoc,div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hu').mpr
      (by linarith [(div_le_iff₀ hε).mp he])) hx.le
  by_contra! hh
  obtain ⟨t,ht',h'⟩ := h _ _ hi hl hN.1 ht f (B i) hf (hB i) q χ 0
    (by simpa [twist] using hb.trans_lt hh)
  rw [sub_zero] at h'
  exact (hd t (ht'.trans hP)).not_ge h'

end
end ShiftAffine
end

-- AffineElliott.SlowMean
/-! # Stability of a rough-cofactor mean under a fixed scale change -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


variable {X y : ℕ → ℝ} {B : ℕ → ℕ → ℂ} {r : ℝ}

set_option maxRecDepth 4096 in
theorem slow_mean_rate (hr : 0 < r) :
    ∀ᶠ y : ℝ in atTop, ∀ x : ℝ, y ≤ x → ∀ B : ℕ → ℂ,
    (∀ n, 0 < n → ‖B n‖ ≤ 1) →
    ‖tmean 0 (r*x) (observe y B) - tmean 0 x (observe y B)‖ ≤
      82000 / (driftScale y 1)^25 := by
  have ht : Tendsto (fun y => driftScale y 1) atTop atTop := log_power_grows (by norm_num)
  filter_upwards [ht.eventually_ge_atTop 2,((tendsto_pow_atTop (by decide : 60 ≠ 0)).comp ht).eventually_ge_atTop (5+|log r|),
    eventually_gt_atTop 1,frequency_room (A:=1) le_rfl (α:=1) one_pos] with y hv hk hy hf
  intro x hx B hB
  have h₀ := zero_lt_one.trans hy
  have hx₀ := h₀.trans_le hx
  have he := (scale_pow (log_pos hy) 1).1
  rw [rpow_one] at he
  have hm : (driftScale y 1)^60 * (driftScale y 1)^60 ≤ log x := by
    rw [← pow_add]
    exact he.le.trans (log_le_log h₀ hx)
  have hh := (hf y (by rw [sub_self,abs_zero]; positivity)).2 y hy.le le_rfl 0
    (by rw [abs_zero]; positivity)
  simp only [abs_zero,zero_mul,add_zero] at hh
  change 5 + |log r| ≤ driftScale y 1 ^ 60 at hk
  have hk' : |log r| ≤ (driftScale y 1)^60 := by linarith
  have hl : 5*(driftScale y 1)^60 ≤ log x :=
    (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg (log r)]) (by positivity)).trans hm
  have hg := cofactor_rate hv hy.le he.le (mul_pos hr hx₀) hx₀
    (by rw [log_mul hr.ne' hx₀.ne']; linarith [(abs_le.mp hk').1])
    (by linarith [abs_nonneg (log r)])
    (by rwa [log_mul hr.ne' hx₀.ne',add_sub_cancel_right])
    (t:=0) (by simpa using hh) hB
  rwa [wave_zero (mul_pos hr hx₀),one_mul] at hg

theorem slow_mean (hX : Tendsto X atTop atTop) (hy : Tendsto y atTop atTop)
    (hy' : ∀ᶠ i in atTop, y i ≤ X i) (hB : ∀ i n, 0 < n → ‖B i n‖ ≤ 1)
    (hr : 0 < r) :
    negligible X (fun i => (∑ n ∈ Ioc 0 ⌊r * X i⌋₊, observe (y i) (B i) n) -
      ((r * X i:ℝ):ℂ) * tmean 0 (X i) (observe (y i) (B i))) := by
  intro ε hε
  have ht : Tendsto (fun y => driftScale y 1) atTop atTop := log_power_grows (by norm_num)
  have hk := (tendsto_pow_atTop (by decide : 25 ≠ 0)).comp (ht.comp hy)
  filter_upwards [hy.eventually (slow_mean_rate hr),hy',hX.eventually_gt_atTop 0,
    hk.eventually_ge_atTop (82000*r/ε),hy.eventually_gt_atTop 1] with i hh hi hx hl hu
  change 82000*r/ε ≤ (driftScale (y i) 1)^25 at hl
  have hc : 0 < (driftScale (y i) 1)^25 := pow_pos (rpow_pos_of_pos (log_pos hu) _) _
  have he := hh _ hi _ (hB i)
  have h : 0 < r * X i := mul_pos hr hx
  rw [tmean_zero (r*X i), div_sub' (by exact_mod_cast h.ne' : ((r * X i:ℝ):ℂ) ≠ 0),
    norm_div,Complex.norm_real,Real.norm_of_nonneg h.le,div_le_iff₀ h] at he
  refine he.trans ?_
  rw [← mul_assoc,div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mpr
    (by linarith [(div_le_iff₀ hε).mp hl])) hx.le

end
end ShiftAffine
end

-- AffineElliott.ParityMean
/-! # The scalar and centered observable at one site -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


open ErdosGRH

variable {X : ℕ → ℝ} {s : ℕ → PhaseSite} {e : Bool} {r : ℝ}

def PhaseSite.parityMean (s : PhaseSite) (e : Bool) (x : ℝ) :=
  if e then (0:ℂ) else tmean 0 x (observe s.cutoff s.B)

def PhaseSite.predict (s : PhaseSite) (e : Bool) (x : ℝ) :=
  positivePart (fun _ => s.parityMean e x)

def PhaseSite.noise (s : PhaseSite) (e : Bool) (x : ℝ) (n : ℕ) :=
  (s.value n - s.predict e x n)/2

theorem PhaseSite.parity_bound (s : PhaseSite) (e : Bool) (x : ℝ) :
    ‖s.parityMean e x‖ ≤ 1 := by
  cases e
  · change ‖tmean 0 x (observe s.cutoff s.B)‖ ≤ 1
    rcases le_or_gt x 0 with hx|hx
    · simp [tmean_zero,Nat.floor_of_nonpos hx]
    exact tmean_bound _ hx (fun n hn => s.bounded _ (parts_pos _ hn).2)
  simp [parityMean]

theorem PhaseSite.predict_bound (s : PhaseSite) (e : Bool) (x : ℝ) (n : ℕ) :
    ‖s.predict e x n‖ ≤ 1 := by
  unfold predict positivePart
  split
  · simp
  exact s.parity_bound e x

theorem PhaseSite.noise_bound (s : PhaseSite) (e : Bool) (x : ℝ) (n : ℕ) :
    ‖s.noise e x n‖ ≤ 1 :=
  tested_bound (v:=s.value n) (a:=1) (w:=s.predict e x n)
    (by rw [one_mul]; rfl) norm_one.le (s.bound _) (s.predict_bound e x n)

theorem value_fixed (hy : Tendsto (fun i => (s i).cutoff) atTop atTop) :
    FixedDilations (fun i => (s i).value) (fun i => (s i).f) := by
  intro d hd
  filter_upwards [hy.eventually_ge_atTop d] with i he
  exact ⟨(s i).phase.2 d hd,fun _ hn => (s i).acts hd he hn⟩

theorem predict_fixed (hf : ∀ i, (s i).f = parityPhase e) :
    FixedDilations (fun i => (s i).predict e (X i)) (fun i => (s i).f) := by
  intro d hd
  refine Eventually.of_forall fun i => ⟨(s i).phase.2 d hd,fun n hn => ?_⟩
  cases e <;> simp [PhaseSite.predict,PhaseSite.parityMean,positivePart,hn.ne',
    (mul_pos hd hn).ne',hf i,parityPhase]

theorem noise_fixed (hy : Tendsto (fun i => (s i).cutoff) atTop atTop)
    (hf : ∀ i, (s i).f = parityPhase e) :
    FixedDilations (fun i => (s i).noise e (X i)) (fun i => (s i).f) := by
  intro d hd
  filter_upwards [value_fixed hy d hd,predict_fixed (X:=X) hf d hd] with i h h'
  refine ⟨h.1,fun n hn => ?_⟩
  rw [PhaseSite.noise,h.2 _ hn,h'.2 _ hn,← mul_sub,mul_div_assoc]
  rfl

theorem slow_unrestricted (hGRH : DirichletLNonvanishingRightOfHalf)
    (hX : Tendsto X atTop atTop) (hy : Tendsto (fun i => (s i).cutoff) atTop atTop)
    (hu : ∀ᶠ i in atTop, (s i).cutoff ≤ X i) (hf : ∀ i, (s i).f = parityPhase e)
    (hr : 0 < r) :
    negligible X (fun i => ∑ n ∈ Ioc 0 ⌊r*X i⌋₊, (s i).noise e (X i) n) := by
  cases e
  · let z i := (s i).parityMean false (X i)
    have hh : negligible X (fun i => (((r*X i:ℝ):ℂ) - (⌊r*X i⌋₊:ℂ)) * z i) := by
      apply negligible_of_bound hX (K:=1)
      filter_upwards [hX.eventually_gt_atTop 0] with i hx
      rw [norm_mul,← Complex.ofReal_natCast,← Complex.ofReal_sub,Complex.norm_real,
        Real.norm_of_nonneg (sub_nonneg.mpr (Nat.floor_le (mul_pos hr hx).le))]
      exact (mul_le_of_le_one_right (sub_nonneg.mpr (Nat.floor_le (mul_pos hr hx).le))
        ((s i).parity_bound false _)).trans (by linarith [Nat.lt_floor_add_one (r*X i)])
    have h := slow_mean hX hy hu (fun i => (s i).bounded) hr
    apply ((negligible_add h hh).scale 2⁻¹).congr
    refine Eventually.of_forall fun i => ?_
    have he : ∀ n ∈ Ioc 0 ⌊r*X i⌋₊, (s i).noise false (X i) n =
        (observe (s i).cutoff (s i).B n - z i)/2 := by
      intro n hn
      simp only [PhaseSite.noise,PhaseSite.value,marked,hf i,parityPhase,Bool.false_eq_true,
        ite_false,PhaseSite.predict,positivePart,ite_eq_right (mem_Ioc.mp hn).1.ne',one_mul]
      rfl
    rw [sum_congr rfl he,← sum_div,sum_sub_distrib,sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero]
    simp only [z,PhaseSite.parityMean,Bool.false_eq_true,ite_false]
    ring
  have h := slow_twist hX hy hu (parity_phase true).1 (fun i => (s i).bounded)
    (parity_evades hGRH (χ:=(1:DirichletCharacter ℂ 1)) true (Or.inl rfl)) hr
  apply (h.scale 2⁻¹).congr
  refine Eventually.of_forall fun i => ?_
  rw [mul_sum]
  refine sum_congr rfl fun n _ => ?_
  simp [PhaseSite.noise,PhaseSite.value,hf i,PhaseSite.predict,positivePart,
    PhaseSite.parityMean,Subsingleton.elim (n:ZMod 1) 1,div_eq_inv_mul]

end
end ShiftAffine
end

-- AffineElliott.SlowClasses
/-! # A single slowly increasing observation in fixed progressions -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


open ErdosGRH

variable {X : ℕ → ℝ} {s : ℕ → PhaseSite} {e : Bool} {r : ℝ} {q a : ℕ}

theorem slow_classes (hGRH : DirichletLNonvanishingRightOfHalf)
    (hX : Tendsto X atTop atTop) (hy : Tendsto (fun i => (s i).cutoff) atTop atTop)
    (hu : ∀ᶠ i in atTop, (s i).cutoff ≤ X i) (hf : ∀ i, (s i).f = parityPhase e) :
    ClassPrefixes X (fun i => (s i).noise e (X i)) := by
  apply class_prefixes hX (noise_fixed hy hf) (fun _ => slow_unrestricted hGRH hX hy hu hf)
  intro q hq χ hχ r hr
  let _ : NeZero q := ⟨hq.ne'⟩
  have h := slow_twist hX hy hu (parity_phase e).1 (fun i => (s i).bounded)
    (parity_evades hGRH e (Or.inr hχ)) hr
  have hh : negligible X (fun i =>
      (s i).parityMean e (X i) * ∑ n ∈ Ioc 0 ⌊r*X i⌋₊, χ n) := by
    apply negligible_of_bound hX (K:=4*q)
    refine Eventually.of_forall fun i => ?_
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ((s i).parity_bound e _)).trans (char_prefix hχ _)
  apply ((h.sub hh).scale 2⁻¹).congr
  refine Eventually.of_forall fun i => ?_
  rw [mul_sum,← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun n hn => ?_
  rw [PhaseSite.noise,PhaseSite.predict,positivePart,ite_eq_right (mem_Ioc.mp hn).1.ne',
    PhaseSite.value,hf]
  ring

theorem periodic_prefix (hX : Tendsto X atTop atTop) (hr : 0 < r)
    (hq : 0 < q) {w : ℕ → ℂ} (hw : Weight q w) :
    negligible X (fun i => (∑ n ∈ Ioc 0 ⌊r*X i⌋₊, w n) - ((r*X i:ℝ):ℂ) * cycle q w) := by
  apply negligible_of_bound hX (K:=4*q+1)
  filter_upwards [hX.eventually_gt_atTop 0] with i hx
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((⌊r*X i⌋₊:ℂ) * cycle q w) _).trans ?_
  apply add_le_add
  · have hh := periodic_sums hq hw 1 (⌊r*X i⌋₊+1) (by omega)
    rw [show Ico 1 (⌊r*X i⌋₊+1) = Ioc 0 ⌊r*X i⌋₊ by ext; simp; omega,
      sum_sub_distrib,sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero] at hh
    exact hh
  rw [← sub_mul,norm_mul,← Complex.ofReal_natCast,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le (mul_pos hr hx).le))]
  exact (mul_le_of_le_one_right (sub_nonneg.mpr (Nat.floor_le (mul_pos hr hx).le))
    (cycle_norm hq hw.2)).trans (by linarith [Nat.lt_floor_add_one (r*X i)])

def classMask (q a n : ℕ) : ℂ := if n % q = a then 1 else 0

theorem class_weight (q a : ℕ) : Weight q (classMask q a) := by
  constructor
  · intro n
    simp [classMask]
  intro n
  unfold classMask
  split <;> simp

theorem class_cycle (ha : a < q) : cycle q (classMask q a) = 1 / (q:ℂ) := by
  rw [cycle]
  congr 1
  have he : ∀ n ∈ range q, classMask q a n = if n = a then 1 else 0 :=
    fun n hn => by simp [classMask,Nat.mod_eq_of_lt (mem_range.mp hn)]
  rw [sum_congr rfl he]
  simp [ha]

/-- The factor 1/q includes all nonunit classes. The error is measured before
division by rX, which is equivalent for each fixed positive r. -/
theorem slow_progression (hGRH : DirichletLNonvanishingRightOfHalf)
    (hX : Tendsto X atTop atTop) (hy : Tendsto (fun i => (s i).cutoff) atTop atTop)
    (hu : ∀ᶠ i in atTop, (s i).cutoff ≤ X i) (hf : ∀ i, (s i).f = parityPhase e)
    (ha : a < q) (hr : 0 < r) :
    negligible X (fun i => classSum (s i).value (r*X i) q a -
      ((r*X i:ℝ):ℂ)/q * (s i).parityMean e (X i)) := by
  have hq := (Nat.zero_le a).trans_lt ha
  have h := slow_classes hGRH hX hy hu hf q hq a ha r hr
  have hh := (periodic_prefix hX hr hq (class_weight q a)).mul_bound (K:=1)
    (G:=fun i => (s i).parityMean e (X i))
    (Eventually.of_forall fun i => (s i).parity_bound _ _)
  apply (negligible_add (h.scale 2) hh).congr
  refine Eventually.of_forall fun i => ?_
  rw [class_cycle ha,classSum,classSum]
  have he : ∀ n ∈ Ioc 0 ⌊r*X i⌋₊, (s i).noise e (X i) n =
      ((s i).value n - (s i).parityMean e (X i))/2 := by
    intro n hn
    rw [PhaseSite.noise,PhaseSite.predict,positivePart,ite_eq_right (mem_Ioc.mp hn).1.ne']
  rw [sum_congr rfl (fun n hn => he n (mem_filter.mp hn).1),← sum_div,
    sum_sub_distrib,sum_const,nsmul_eq_mul]
  simp only [classMask,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  ring

end
end ShiftAffine
end

-- AffineElliott.Observation
/-! # Tests of the rough part and the sign of Liouville -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


/-- The second input records the sign. False is +1 and true is -1. -/
structure Observation where
  test : ℕ → Bool → ℂ
  bound : ∀ d, 0 < d → ∀ b, ‖test d b‖ ≤ 1

def signBit (n : ℕ) := decide (liou n = -1)

theorem liou_sign {n : ℕ} (hn : 0 < n) : liou n = 1 ∨ liou n = -1 := by
  rw [liou,ArithmeticFunction.liouville_apply hn.ne']
  rcases Nat.even_or_odd (ArithmeticFunction.cardFactors n) with h|h
  · left
    rw [h.neg_one_pow,Int.cast_one]
  right
  rw [h.neg_one_pow,Int.cast_neg,Int.cast_one]

variable (A : Observation) (y : ℝ)

def Observation.value (A : Observation) (y : ℝ) :=
  positivePart (fun n => A.test (rough y n) (signBit n))

/-- The scalar in Theorem 1.4, averaged over the two fair signs and
the initial interval with real upper endpoint X. -/
def Observation.mean (A : Observation) (X y : ℝ) :=
  (∑ n ∈ Ioc 0 ⌊X⌋₊, ∑ b, A.test (rough y n) b) / (((2:ℕ):ℂ) * (X:ℂ))

def Observation.coeff (A : Observation) (e : Bool) (d : ℕ) :=
  if e then (A.test d false - A.test d true)/2 else (A.test d false + A.test d true)/2

theorem Observation.coeff_bound (e : Bool) {d : ℕ} (hd : 0 < d) : ‖A.coeff e d‖ ≤ 1 := by
  have he := (add_le_add (A.bound d hd false) (A.bound d hd true)).trans_eq
    (by norm_num : (1:ℝ)+1=2)
  unfold coeff
  split <;> rw [norm_div,Complex.norm_ofNat,div_le_iff₀ (by norm_num),one_mul]
  · exact (norm_sub_le _ _).trans he
  exact (norm_add_le _ _).trans he

def Observation.site (A : Observation) (y : ℝ) (e : Bool) : PhaseSite where
  cutoff := y
  f := parityPhase e
  B d := parityPhase e d * A.coeff e d
  phase := parity_phase _
  bounded d hd := by
    rw [norm_mul,(parity_phase e).2 _ hd,one_mul]
    exact A.coeff_bound _ hd

theorem Observation.site_value (e : Bool) {n : ℕ} (hn : 0 < n) :
    (A.site y e).value n = parityPhase e n * A.coeff e (rough y n) := by
  obtain ⟨hu,hv⟩ := parts_pos y hn
  change marked y (parityPhase e) (fun d => parityPhase e d * A.coeff e d) n = _
  rw [marked,positivePart,ite_eq_right hn.ne',← mul_assoc,← (parity_phase e).1.2.2 _ _ hu hv,
    parts_mul _ hn]

theorem Observation.expand (n : ℕ) : A.value y n = ∑ e, (A.site y e).value n := by
  rw [Fintype.sum_bool]
  rcases n.eq_zero_or_pos with hn|hn
  · simp [hn,Observation.value,PhaseSite.value,marked,positivePart]
  rw [A.site_value _ true hn,A.site_value _ false hn,Observation.value,positivePart,ite_eq_right hn.ne']
  rcases liou_sign hn with h|h <;>
    norm_num [signBit,parityPhase,coeff,h] <;> ring

theorem Observation.expand_mean (X : ℝ) : A.mean X y =
    ∑ e, (A.site y e).parityMean e X := by
  rw [Fintype.sum_bool]
  simp only [mean,Fintype.sum_bool,PhaseSite.parityMean,site,parityPhase,coeff,observe,
    Bool.false_eq_true,ite_false,ite_true,one_mul,zero_add,tmean_zero,← sum_div]
  simp only [sum_add_distrib]
  ring

theorem Observation.mean_bound (X : ℝ) : ‖A.mean X y‖ ≤ 1 := by
  rw [A.expand_mean,Fintype.sum_bool]
  simpa [PhaseSite.parityMean] using (A.site y false).parity_bound false X

theorem expand_observations {k : ℕ} (a : Fin k → ℕ) (b : Fin k → ℤ)
    (A : Fin k → Observation) (y : Fin k → ℝ) (w : ℕ → ℂ) (I : Finset ℕ) :
    joint a b (fun j => (A j).value (y j)) w I =
    ∑ e : Fin k → Bool, joint a b (fun j => ((A j).site (y j) (e j)).value) w I := by
  unfold joint
  rw [sum_comm (s:=univ)]
  apply sum_congr rfl
  intro n _
  simp only [Observation.expand,Fintype.prod_sum,← mul_sum]

theorem expand_means {k : ℕ} (A : Fin k → Observation) (y : Fin k → ℝ) (x : ℝ) :
    (∏ j, (A j).mean x (y j)) =
    ∑ e : Fin k → Bool, ∏ j, ((A j).site (y j) (e j)).parityMean (e j) x := by
  simp only [Observation.expand_mean,Fintype.prod_sum]

end
end ShiftAffine
end
