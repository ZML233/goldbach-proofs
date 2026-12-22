import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A052OrbitNet
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A077Raising
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A079Ladder
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A080Gram
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A082Direct
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A083Prefix

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- Chowla.Waves.Scales
/-! # The short length below the detection scale -/

noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
open scoped Classical ComplexConjugate BigOperators
namespace ArrayChowla.Wave
open Levels Levels.Harmonic Raise

open Law Band Ladder
open Real (log)

def root (H : ℕ) := (H:ℝ)^(1/100:ℝ)

def short (H : ℕ) := ⌊(root H)^20⌋₊

theorem root_tendsto : Tendsto root atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/100)).comp tendsto_natCast_atTop_atTop

theorem root_pow (H : ℕ) : root H ^ 100 = (H:ℝ) := by
  rw [root,← Real.rpow_mul_natCast (Nat.cast_nonneg H)]
  norm_num

theorem root_log (A : ℕ) :
    ∀ᶠ H : ℕ in atTop, 100*(log H)^A ≤ root H := by
  have h := (isLittleO_log_rpow_rpow_atTop (A:ℝ)
    (by norm_num : (0:ℝ) < 1/100)).def (by norm_num : (0:ℝ) < 1/100)
  filter_upwards [eventually_ge_atTop 1, tendsto_natCast_atTop_atTop.eventually h] with H hH h'
  have hp : 0 ≤ log H := Real.log_nonneg (by exact_mod_cast hH)
  change ‖log H ^ (A:ℝ)‖ ≤ (1:ℝ)/100 * ‖root H‖ at h'
  have hr : 0 ≤ root H := by unfold root; positivity
  rw [Real.rpow_natCast, Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg hr] at h'
  linarith

variable {W : Waves} {H : ℕ} {δ : ℝ}

theorem short_le (h : 4 ≤ root H) : root H * short H ≤ H := by
  have hr : 1 ≤ root H := by linarith
  have hp := zero_le_one.trans hr
  calc
    _ ≤ root H * (root H ^ 20) := mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) hp
    _ = root H ^ 21 := (pow_succ' ..).symm
    _ ≤ root H ^ 100 := pow_le_pow_right₀ hr (by decide)
    _ = _ := root_pow H

theorem short_ge (h : 4 ≤ root H) : 3*root H^9 ≤ short H := by
  have hr : 1 ≤ root H := by linarith
  have hu : root H^10 ≤ root H^20 := pow_le_pow_right₀ hr (by decide)
  have h₁ := Nat.lt_floor_add_one (root H ^ 20)
  rw [pow_succ] at hu
  unfold short
  nlinarith only [hu,h₁,one_le_pow₀ (n:=9) hr,
    mul_le_mul_of_nonneg_left h (pow_nonneg (zero_le_one.trans hr) 9)]

theorem short_thrice_le (h : 4 ≤ root H) : 3*short H ≤ H := by
  have hl := (mul_le_mul_of_nonneg_right (show 3 ≤ root H by linarith)
    (Nat.cast_nonneg (α:=ℝ) (short H))).trans (short_le h)
  exact_mod_cast hl

theorem root_mass :
    ∀ᶠ H : ℕ in atTop, (primes H).Nonempty ∧ (mass (primes H))⁻¹ ≤ root H := by
  filter_upwards [Sieve.eventually_prime_count,root_log 1,eventually_ge_atTop 2]
    with H hcount hs hh
  have hH : 0 < (H:ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hl : 0 < log H := Real.log_pos (by exact_mod_cast (show 1 < H by omega))
  have hp : (primes H).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h] at hcount
    simp at hcount
    omega
  have hm := mass_pos primes_prime hp
  have hb : ((primes H).card:ℝ) ≤ 2*H*mass (primes H) := by
    rw [mass, mul_sum]
    calc
      _ = ∑ _ ∈ primes H, (1:ℝ) := by simp
      _ ≤ _ := by
        refine sum_le_sum fun p h => ?_
        have hv : 0 < (p:ℝ) := by exact_mod_cast (primes_prime _ h).pos
        rw [← mul_div_assoc,mul_one,one_le_div hv]
        exact_mod_cast (mem_primes.mp h).1.2.le

  refine ⟨hp, ?_⟩
  have h₀ := hcount.trans (mul_le_mul_of_nonneg_left hb (by positivity))
  rw [pow_one] at hs
  refine (show (mass (primes H))⁻¹ ≤ 16 * log H from ?_).trans (by linarith)
  rw [inv_le_iff_one_le_mul₀ hm]
  apply le_of_mul_le_mul_left _ hH
  linarith only [h₀]

theorem atom_short {ρ A : ℝ} (hr : 4 ≤ root H) (hw : AtomNet W H ρ A) :
    AtomNet W (3*short H) ρ A := by
  obtain ⟨D,hn,hd,hm,hc⟩ := hw
  refine ⟨D,hn,hd,hm,fun a ha => ?_⟩
  obtain ⟨d,h,h'⟩ := hc a ha
  exact ⟨d,h,fun i hi => h' i (hi.trans_le (short_thrice_le hr))⟩

theorem short_eventually (hnet : Gram.PolyNet W) (hd : 0 < δ) :
    ∀ᶠ H : ℕ in atTop, ∃ ρ, ShortData W H (short H) δ (root H) ρ := by
  let K := 2 * Real.exp (Real.sqrt (z δ))
  let ρ := (δ/200)^2 / (K^2 * (3072 * 16))
  have hk : 0 < K := by unfold K; positivity
  have hρ : 0 < ρ := by unfold ρ; positivity
  obtain ⟨A,hA⟩ := hnet.cover ρ hρ
  filter_upwards [root_tendsto.eventually_ge_atTop 4,
    root_tendsto.eventually_ge_atTop (2*log 4),
    root_tendsto.eventually_ge_atTop (1/ρ),hA,root_log A,root_mass]
    with H hr h₁ h₂ h₃ h₄ h₅

  have hl := short_thrice_le hr
  have hn := Gram.loose_of_atom hnet.relative (atom_short hr h₃)
    hρ.le (by linarith : log 4+2*log H^A ≤ root H)
  refine ⟨ρ, hd,by linarith,hρ.le,hn, short_ge hr, by omega,h₅.1,h₅.2,?_⟩
  have hpos : 0 < root H := by linarith
  have hi : 8/root H ≤ 8*ρ := by
    rw [div_le_iff₀ hpos]
    linarith only [(div_le_iff₀ hρ).mp h₂]
  change K^2 * (3072*(8/root H + 8*ρ)) ≤ _
  calc
    _ ≤ K^2 * (3072*(8*ρ + 8*ρ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (add_le_add_left hi _) (by norm_num)) (sq_nonneg _)
    _ = (δ/200)^2 := by unfold ρ; field_simp; ring

end ArrayChowla.Wave
end
end

-- Chowla.Waves.Budget
/-! # A uniform entropy budget at fixed accuracy -/

noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
open scoped Classical ComplexConjugate BigOperators
namespace ArrayChowla.Wave
open Levels Levels.Harmonic Raise

open Law Ladder Band Entropy.Row Real

/-- A fixed-width subband, bounded away from both the smallest primes
and the detection scale. -/
structure Strip (D H : ℕ) (P : Finset ℕ) (δ κ : ℝ) : Prop where
  pos : 0 < D
  prime : ∀ p ∈ P, p.Prime
  nonempty : P.Nonempty
  range : ∀ p ∈ P, D < p ∧ (p:ℝ) < D*(2:ℝ)^(width δ)
  coprime : ∀ p ∈ P, p.Coprime (D*H)
  small : (↑(2*D):ℝ) ≤ root H
  count : (D:ℝ) ≤ 8*log D*(primes D).card
  dense : ((primes D).card:ℝ) ≤ κ*P.card
  cap : ∀ p ∈ P, weight P p * (primes D).card ≤ κ

variable {D H A : ℕ} {P : Finset ℕ} {δ κ X : ℝ}

def stage (D H : ℕ) (P : Finset ℕ) (X δ : ℝ) : Stage := ⟨P,D,H,X,width δ⟩
def trials (H : ℕ) := ⌈(log H)^2⌉₊
def degree (A : ℕ) := 2*(A+4)+2

theorem Strip.twice (s : Strip D H P δ κ) (h : 1 ≤ root H) :
    2*D ≤ H := by
  have hr := le_self_pow₀ (n:=100) h (by decide)
  rw [root_pow] at hr
  exact_mod_cast s.small.trans hr

theorem Strip.card (s : Strip D H P δ κ) (h : 1 ≤ root H)
    (hA : log H ^ degree A ≤ (D:ℝ)) (hl : 1 ≤ log H) (hk : 8*κ ≤ log H) :
    (log H ^ (A+4))^2 ≤ (P.card:ℝ) := by
  have hd := s.pos
  have hp : 0 < log H := by linarith
  have hu := Real.log_le_log (show (0:ℝ) < D by positivity)
    (show (D:ℝ) ≤ H by exact_mod_cast (show D ≤ H by have := s.twice h; omega))
  have ht : (0:ℝ) ≤ log D := Real.log_nonneg (by exact_mod_cast hd)
  have hdens := mul_le_mul_of_nonneg_left s.dense (show 0 ≤ 8*log H by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < log H ^ 2 by positivity)
  calc
    _ = log H ^ degree A := by rw [degree, ← pow_mul, ← pow_add, mul_comm (A+4) 2, add_comm 2]
    _ ≤ _ := hA
    _ ≤ _ := s.count
    _ ≤ 8*log H*(primes D).card := by gcongr
    _ ≤ _ := hdens
    _ = (8*κ)*log H*P.card := by ring
    _ ≤ _ := by rw [sq]; gcongr

theorem trials_range (hl : 1 ≤ log H) :
    (log H)^2 ≤ (trials H:ℝ) ∧ (trials H:ℝ) ≤ 2*log H^2 := by
  refine ⟨Nat.le_ceil _,?_⟩
  unfold trials
  linarith [Nat.ceil_lt_add_one (sq_nonneg (log H)),one_le_pow₀ (n := 2) hl]

theorem Strip.cap_bound (s : Strip D H P δ κ) (h : 1 ≤ root H)
    (hl : 1 ≤ log H) (A : ℕ) :
    let M := (stage D H P X δ).messageCap (trials H * log H ^ A)
    1 ≤ M ∧ M ≤ 3*log H^(A+2) := by
  have hp := s.pos
  have hu : 2*(D:ℝ) ≤ H := by exact_mod_cast s.twice h
  have hl' := Real.log_le_log (by positivity) hu
  have h₁ : 1 ≤ (trials H:ℝ) := (one_le_pow₀ hl).trans (trials_range hl).1
  have h₂ : 1 ≤ (D:ℝ) := by exact_mod_cast hp
  have h₃ := Real.log_nonneg (by linarith : (1:ℝ) ≤ 2*D)
  dsimp only [stage, Stage.messageCap]
  refine ⟨le_add_of_nonneg_of_le h₃ (one_le_mul_of_one_le_of_one_le h₁ (one_le_pow₀ hl)),?_⟩

  have h₄ := mul_le_mul_of_nonneg_right (trials_range hl).2
    (pow_nonneg (show 0 ≤ log H by linarith) A)
  have h₅ := le_self_pow₀ hl (show A+2 ≠ 0 by omega)
  rw [pow_add] at h₅ ⊢
  linarith

theorem Strip.overlap (s : Strip D H P δ κ) (h : 1 ≤ root H) :
    overlapCap (D*H) D ≤ 5 := by
  have hd := s.pos
  have hu := s.twice h
  have hH : 0 < H := by omega
  have h₁ : (D:ℝ) ≤ H := by exact_mod_cast (show D ≤ H by omega)
  unfold overlapCap
  push_cast
  refine add_le_of_le_sub_left ?_
  rw [div_le_iff₀ (by positivity)]
  nlinarith

theorem Strip.info (s : Strip D H P δ κ) (h : 1 ≤ root H) (hl : 1 ≤ log H)
    (hc : (log H ^ (A+4))^2 ≤ (P.card:ℝ)) :
    (stage D H P X δ).infoError ((stage D H P X δ).messageCap
      (trials H * log H ^ A)) ≤ 9 / log H ^ 2 := by
  have hp : 0 < log H := by linarith
  have hpos := lt_of_lt_of_le (by positivity : 0 < (log H ^ (A+4))^2) hc
  have ho := s.overlap h
  have hb : Real.sqrt (overlapCap (D*H) D / P.card) ≤ 3/(log H^(A+4)) := by
    refine (Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩)
    rw [div_pow]
    exact (div_le_div_of_nonneg_right ho hpos.le).trans (by gcongr; norm_num)
  let T := stage D H P X δ
  have h₁ := (s.cap_bound (X:=X) h hl A).2
  change T.messageCap _ * Real.sqrt (overlapCap (D*H) D / P.card) + 0 ≤ _
  rw [add_zero]
  refine (mul_le_mul h₁ hb (Real.sqrt_nonneg _) (by positivity)).trans ?_
  rw [show A+4 = A+2+2 by omega,pow_add _ (A+2) 2]
  field_simp
  exact le_of_eq (by ring)

/-- Approximation at a fixed accuracy is needed only for sufficiently
dense subbands at the admissible auxiliary sizes. -/
def SmallApprox (W : Waves) : Prop :=
  ∀ δ : ℝ, Small δ → ∀ κ : ℝ, 0 < κ → ∃ L : ℕ, ∀ᶠ H : ℕ in atTop,
    ∀ D : ℕ, log H ^ L ≤ (D:ℝ) → ∀ P : Finset ℕ, Strip D H P δ κ →
      Approximation W P (D*H) (exp (-z δ))

variable {W : Waves} {t : ℝ}

theorem strip_drift (s : Strip D H P δ κ) (hd : Small δ) (hH : 0 < H) (t : ℝ) (ht : 0 < t) :
    ∀ᶠ X : ℝ in atTop, (stage D H P X δ).Valid ∧
      (stage D H P X δ).drift * D^2 ≤ t := by
  have hξ : 0 < (2:ℝ) ^ (width δ) - 1 :=
    sub_pos.mpr (Real.one_lt_rpow (by norm_num) (pow_pos hd.pos _))
  have hD := s.pos
  let C := 32 * (↑((stage D H P 0 δ).span):ℝ)
  have hlim := (tendsto_const_nhds (x:=C) (f:=atTop (α:=ℝ))).div_atTop
    (tendsto_id.const_mul_atTop (by positivity : 0 < (D:ℝ)))
  have hh : Tendsto (fun X : ℝ => (stage D H P X δ).drift) atTop (𝓝 0) := hlim
  have hh' := hh.mul_const ((D:ℝ)^2)
  rw [zero_mul] at hh'
  filter_upwards [hh.eventually (gt_mem_nhds hξ), hh'.eventually (gt_mem_nhds ht),
    eventually_gt_atTop 0] with X hx hx' hx₀

  exact ⟨⟨s.prime,s.nonempty,s.pos,hH,hx₀,width_nonneg δ,hd.width_one,
    fun p hp => (s.range p hp).1.le,fun p hp => (s.range p hp).2.le,s.coprime,hx.le⟩,hx'.le⟩

theorem least_trials (hH : 4 ≤ H) (hl : 1 ≤ log H) (hb : 9 ≤ log H * t^2) :
    log (4 * H) ≤ trials H * t^2 ∧ 9 / log H^2 ≤ t^2 := by
  have hl' : 0 < log H := by linarith
  have hx := Real.log_le_log (by norm_num : (0:ℝ) < 4)
    (show (4:ℝ) ≤ H by exact_mod_cast hH)
  constructor
  · rw [Real.log_mul (by norm_num) (by positivity)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (trials_range hl).1 (sq_nonneg t))
    linarith only [hx,hl',mul_le_mul_of_nonneg_left hb hl'.le]
  rw [div_le_iff₀ (by positivity)]
  nlinarith only [hb,hl,mul_le_mul_of_nonneg_right hl (by linarith : 0 ≤ log H * t^2)]

theorem strip_budget (s : Strip D H P δ κ) (hd : Small δ)
    (h : 1 ≤ root H) (hH : 4 ≤ H) (hl : 1 ≤ log H)
    (hk : 8*κ ≤ log H) (hA : log H ^ degree A ≤ (D:ℝ))
    (hb : 9 ≤ log H * exp (-z δ)^2)
    (hg : (stage D H P X δ).drift * D^2 ≤ exp (-z δ)) :
    (stage D H P X δ).Budget (z δ) (trials H) (exp (-z δ)) (log H^A) (exp (-z δ)) := by
  have hz : 100 ≤ z δ := by
    unfold z
    linarith [hd.inv_sq_large (by decide : 2 ≤ 100)]
  have hn : 0 < trials H := by
    have ht := lt_of_lt_of_le (zero_lt_one.trans_le hl) (le_self_pow₀ hl (by decide : 2 ≠ 0))
    exact_mod_cast (ht.trans_le (trials_range hl).1)
  have hc := s.card h hA hl hk
  have hh := least_trials hH hl hb
  refine Stage.Budget.of_bounds hz hn (exp_pos _).le le_rfl hh.1
    (s.cap_bound h hl A).1 ((s.info h hl hc).trans hh.2) hg ?_

  have hp := lt_of_lt_of_le (by linarith : 0 < log H) (le_self_pow₀ hl
    (show A+4 ≠ 0 by omega))
  have hc' := lt_of_lt_of_le (by positivity) hc
  have hu := Real.exp_le_one_iff.mpr (show -z δ ≤ 0 by linarith)
  have he := exp_pos (-z δ)
  have h₁ : exp (-z δ)^2 ≤ exp (-z δ) := by
    rw [sq]
    exact mul_le_of_le_one_right he.le hu
  have h₂ : log H ≤ (P.card:ℝ) := by
    exact (le_self_pow₀ hl (show A+4 ≠ 0 by omega)).trans
      ((le_self_pow₀ (one_le_pow₀ hl) (by decide : 2 ≠ 0)).trans hc)
  change (P.card:ℝ)⁻¹ ≤ _
  rw [inv_le_iff_one_le_mul₀ hc']
  linarith [mul_le_mul h₂ h₁ (sq_nonneg _) hc'.le]

end ArrayChowla.Wave
end
end

-- Chowla.Waves.Exit
/-! # Removing the original band at the longer length -/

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

variable {H h B : ℕ} {W : Waves} {a : Word} {X Y r δ : ℝ}


section
variable {rowTag : ℕ} [σ₀ : Signal rowTag]

/-- No identities beyond the finitely many small primes are needed. -/
def AtLength (H : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ≤ 2*H → ∀ n, signalAt (p*n) = rot p * signalAt n

theorem weighted_sign {p : ℕ} (hs : AtLength H) (hp : p.Prime) (h : p < H) (n : ℕ) :
    weighted H (p*n) = rot p * weighted H n := by
  have he : markMean H 0 (p*n) = markMean H 0 n := by
    simp only [markMean,expect_eq_sum_div_card]
    congr 1
    refine sum_congr rfl fun q hq => ?_
    obtain ⟨⟨hh,_⟩,hpr⟩ := mem_primes.mp hq
    have hd : ¬ q ∣ p := fun hh' => by have := Nat.le_of_dvd hp.pos hh'; omega
    simp [Erase.mark,hpr.dvd_mul,hd]
  rw [weighted, weighted, he, hs p hp (by omega)]
  ring

lemma singleton_mark {p : ℕ} (_hp : p.Prime) (n : ℕ) :
    mark {p} n = Erase.mark p n := by
  by_cases h : p ∣ n <;> simp [mark,mass,Erase.mark,h, Finset.filter_singleton]


theorem weighted_average (H : ℕ) (hs : AtLength H) (ha : Function.HasFiniteSupport a) :
    (ip (weighted H) a).re = 𝔼 p ∈ primes H, (ip plain (U {p} a)).re := by
  let f : ℕ → Word := fun p n => plain n * (Erase.mark p n : ℂ)
  have he (p) (hp : p ∈ primes H) : ip (f p) a = ip plain (U {p} a) := by
    have hh : ∀ t ∈ ({p}:Finset ℕ), t.Prime := by simpa using primes_prime p hp
    have hf : ∀ t ∈ ({p}:Finset ℕ), ∀ n, plain (t*n) = rot t * plain n := by
      intro t ht n
      exact hs t (hh t ht) (by rw [mem_singleton.mp ht]; exact (mem_primes.mp hp).1.2.le) n
    rw [← ip_mark hh ha hf]
    simp only [f,singleton_mark (primes_prime _ hp)]
  let S := (show (Function.support a).Finite from ha).toFinset
  have eq (g : Word) : (ip g a).re = ∑ n ∈ S, (g n * conj (a n) / (n:ℂ)).re := by
    rw [ip,tsum_eq_sum (s:=S) (fun n hn => ?_),Complex.re_sum]
    have he : a n = 0 := by simpa [S] using hn
    simp [he]
  rw [expect_eq_sum_div_card, ← sum_congr (s₂ := primes H) rfl
    (fun p hp => congrArg Complex.re (he p hp)),eq]
  simp_rw [eq]
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun n _ => ?_
  simp only [weighted, markMean, expect_eq_sum_div_card, f,plain,
    Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.div_natCast_re,
    zero_mul,mul_zero,sub_zero,add_zero]
  simp only [div_eq_mul_inv,sum_mul]
  rw [← sum_sub_distrib,sum_mul]
  refine sum_congr rfl fun p _ => ?_
  ring


theorem exit_single (hH : 0 < H) (hh : 0 < h) (hb : 2*h ≤ B) (hy : 0 < Y)
    (ha : InWindow Y 2 a) (hc : W.Aligned (B*H) 1 a) (p) (hp : p ∈ primes H) :
    (ip plain (U {p} a)).re ≤ 2 * best W plain (Y/H) h 3 := by
  obtain ⟨⟨h₁,h₂⟩,hpr⟩ := mem_primes.mp hp
  have hf : ∀ t ∈ ({p}:Finset ℕ), t.Prime := by simpa
  have hr : ∀ t ∈ ({p}:Finset ℕ), Y ≤ (t:ℝ) * (Y/H) ∧
      (t:ℝ) * (Y/H) ≤ Y * (2:ℝ)^(1:ℝ) := by
    intro t ht
    obtain rfl := (mem_singleton.mp ht).symm
    have h₁' : (H:ℝ) ≤ p := by exact_mod_cast h₁
    have h₂' : (p:ℝ) ≤ 2*H := by exact_mod_cast h₂.le
    rw [Real.rpow_one]
    constructor <;> field_simp <;> nlinarith
  have hw := ha.lower hf hr (by positivity) (by norm_num)
  have hlB : 0 < B := by omega
  have hlen : 0 < B*H := by positivity
  have hb' : ∀ t ∈ ({p}:Finset ℕ), 0 < t ∧ t*h ≤ B*H := by
    intro t ht
    rw [mem_singleton] at ht
    subst t
    exact ⟨hpr.pos,calc
      p*h ≤ 2*H*h := Nat.mul_le_mul_right h h₂.le
      _ = 2*h*H := by ring
      _ ≤ B*H := Nat.mul_le_mul_right H hb⟩

  have hlow := hc.lower_two hlen (fun p _ => weight_nonneg _ _)
    (sum_weight hf (singleton_nonempty _)) hb'
  rw [lowerAverage_band,mul_one] at hlow
  rw [show (2:ℝ)+1 = 3 by norm_num] at hw
  exact ip_le_cost_mul_best hh hw hlow

theorem exit_bound (hs : AtLength H) (hH : 0 < H) (hh : 0 < h) (hb : 2*h ≤ B) (hy : 0 < Y)
    (hp : (primes H).Nonempty) (hr : r ≤ 2) :
    best W (weighted H) Y (B*H) r ≤ 2 * best W plain (Y/H) h 3 := by
  apply best_le
  intro a ha hc
  rw [weighted_average H hs ha.finite]
  exact expect_le hp (fun p hp => exit_single hH hh hb hy (ha.mono hy hr) hc p hp)


end

/-- Only one sufficiently good unweighted length is needed at each tolerance. -/
def PlainDecay (u : Cut) (A : Source) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ h : ℕ, 0 < h ∧
    Across fun N Z => best A.system (@plain _ (u.sig N)) Z h 3 ≤ ε

/-- The weighted raising step at any fixed length ratio. -/
def Change (A : Source) : Prop :=
  ∀ δ : ℝ, Small δ → ∀ B : ℕ, 2 ≤ B →
    ∀ᶠ H : ℕ in atTop, (primes H).Nonempty ∧ ∀ᶠ X : ℝ in atTop, ∀ {rowTag : ℕ} [_σ : Signal rowTag], AtLength H →
      δ ≤ best A.system (weighted H) X H 1 →
        goal δ ≤ best A.system (weighted H) (B*X) (B*H) (target 1 δ)

theorem marked_of_plain {u : Cut} {A : Source} (h : PlainDecay u A) (hc : Change A) :
    MarkedDecay u A := by
  intro ε hε
  let δ : ℝ := min ε (1/1000)
  have hd : Small δ := ⟨by unfold δ; positivity,min_le_right ..⟩
  have hg := goal_pos δ
  obtain ⟨n,hn,hn'⟩ := h (goal δ/4) (by positivity)
  let B := 2*n
  have hb : 2 ≤ B := by unfold B; omega
  filter_upwards [hc δ hd B hb, eventually_gt_atTop 0] with H hH hH'
  have hb' : (0:ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have hh : (0:ℝ) < H := by exact_mod_cast hH'
  have ht := hn'.mul (div_pos hb' hh)
  intro a b ha hb
  filter_upwards [Across.of_eventually hH.2 a b ha hb,ht a b ha hb,
    u.finite_acts (2*H),eventually_gt_atTop 0] with N hN hT hsig hpos X hX hX'
  let _ : Signal 0 := u.sig N
  have hs : AtLength H := hsig
  have hx' : best A.system plain (B*X/H) n 3 ≤ goal δ/4 := by
    rw [mul_comm, mul_div_assoc,mul_comm]
    exact hT X hX hX'
  have hx : 0 < X := lt_of_lt_of_le (by positivity) hX
  by_contra! hf
  have hin := hN X hX hX' hs ((min_le_left ..).trans hf.le)
  have hle := exit_bound (W := A.system) hs hH' hn (B := B) (le_refl (2*n))
    (show 0 < (B:ℝ)*X by positivity) hH.1
    (show target 1 δ ≤ 2 by unfold target; linarith [hd.square_small])
  linarith only [hin,hle,hx',hg]

end ArrayChowla.Wave
end
end

-- Chowla.Waves.Plain
/-! # Unmarked local uniformity at one length -/

-- A different signal can be used at each outer scale. A global instance
-- would identify those choices and make uniformity impossible to state.
noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
open scoped Classical ComplexConjugate BigOperators
namespace ArrayChowla.Wave
open Levels Levels.Harmonic Raise


open Ladder

theorem Source.phased (A : Source) : Phased A.system := by
  rintro a ⟨w,hw,rfl⟩ t ht
  exact A.mem_system (Source.Piece.phase hw ht)

variable {W : Waves} {u h H x : ℕ} {b X : ℝ}

section
variable {rowTag : ℕ} [σ₀ : Signal rowTag]

theorem peak_envelope (W : Waves) (u h : ℕ) :
    Sliding.Envelope W plain u h (peak W u h) := by
  intro a ha l r hl hr
  let f := cut l r a
  have hf : On u h f := by
    intro n hn
    have hv : l < n ∧ n ≤ r := by
      by_contra! hv
      simp [f,cut] at hn
      omega
    omega
  have he : corr plain a (Ioc l r) = corr plain f (Ico u (u+h)) := by
    unfold corr
    rw [← sum_subset (s₁:=Ioc l r) (s₂:=Ico u (u+h)) (by
      intro n hn
      rw [mem_Ioc] at hn
      rw [mem_Ico]
      omega) (fun n _ hn => by simp [f,cut,show ¬(l < n ∧ n ≤ r) from mt mem_Ioc.mpr hn])]
    exact sum_congr rfl fun n hn => by simp [f,cut,mem_Ioc.mp hn]
  rw [he]
  refine le_csSup ?_ ⟨f,W.restrict l r ha,hf,rfl⟩
  refine ⟨(h:ℝ),?_⟩
  rintro v ⟨g,hg,-,rfl⟩
  refine (norm_sum_le _ _).trans ?_

  refine (sum_le_sum (g:=fun _ => (1:ℝ)) fun n _ => ?_).trans (by simp)
  rw [norm_mul,Complex.norm_conj]
  exact (mul_le_of_le_one_right (norm_nonneg _) (W.bound hg n)).trans (by
    exact signalAt_bound n)

theorem sum_peak_nat (hx : 0 < x) (hh : 0 < h) (hm : Ladder.mean W x h ≤ b) :
    ∑ u ∈ Ico x (2*x), peak W u h ≤ (x:ℝ)*h*b := by
  unfold Ladder.mean at hm
  rw [div_le_iff₀ (by positivity),mul_comm b] at hm
  exact hm

theorem sum_peak_real (hx : (h:ℝ) ≤ X) (hh : 0 < h) (hb : 0 ≤ b)
    (hm : Ladder.mean W ⌈X⌉₊ h ≤ b) :
    ∑ u ∈ points X (2*X), peak W u h ≤ X*h*(2*b) := by
  let x := ⌈X⌉₊
  have hX : (1:ℝ) ≤ X := by
    exact (show (1:ℝ) ≤ h by exact_mod_cast hh).trans hx
  have hx' : h ≤ x := by exact_mod_cast hx.trans (Nat.le_ceil X)
  have hi : ⌈2*X⌉₊ ≤ 2*x :=
    Nat.ceil_le.mpr (by push_cast; exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by norm_num))
  refine (sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico (le_refl x) hi)
    (fun i _ _ => peak_nonneg W i h)).trans ?_
  refine (sum_peak_nat (hh.trans_le hx') hh hm).trans ?_

  have hu : (x:ℝ) ≤ 2*X := by
    unfold x
    linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ X)]
  rw [show X * h * (2*b) = 2*X * h * b by ring]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg h)) hb


theorem plain_best (hh : 0 < H) (hb : 0 ≤ b) {Y : ℝ} (hy : 48*(H:ℝ) ≤ Y)
    (hm : ∀ X : ℝ, Y/16 ≤ X → X ≤ 4*Y → Ladder.mean W ⌈X⌉₊ (3*H) ≤ b) :
    best W plain Y H 3 ≤ 768*b := by
  have he : Sliding.Estimate W plain Y (3*H) (2*b) := by
    refine ⟨fun u => peak W u (3*H),fun u => peak_nonneg ..,
      fun u _ => peak_envelope W u (3*H), fun X hx hx' => ?_⟩
    exact sum_peak_real (by push_cast; linarith) (by positivity) hb (hm X hx hx')
  refine best_le fun a ha hw => (Complex.re_le_norm _).trans ?_
  have h := he.aligned hh (by linarith) (by positivity) hw le_rfl ha
  linarith

end

/-- Only fixed lengths are used after the outer limit is taken. -/
def Local (u : Law.Cut) (W : Waves) : Prop :=
  ∀ b : ℝ, 0 < b → ∀ᶠ h : ℕ in atTop,
    Across fun N X => @Ladder.mean _ (u.sig N) W ⌈X⌉₊ h ≤ b

theorem plain_of_local {u : Law.Cut} {A : Source} (h : Local u A.system) : PlainDecay u A := by
  intro ε hε
  obtain ⟨D,hd⟩ := eventually_atTop.mp (h (ε/768) (by positivity))
  let H := D+1
  have hh : 0 < H := Nat.succ_pos D
  refine ⟨H,hh, ?_⟩
  intro a b ha hb
  filter_upwards [hd (3*H) (by unfold H; omega) (a/16) (4*b) (by positivity) (by positivity),
      Across.of_eventually (eventually_ge_atTop (48*(H:ℝ))) a b ha hb] with N hm ht Y hy hy'
  let _ : Signal 0 := u.sig N
  refine (plain_best (W := A.system) hh (by positivity : 0 ≤ ε/768) (ht Y hy hy') ?_).trans
    (by linarith)
  intro X hx hx'
  exact hm X (by linarith) (by linarith)

end ArrayChowla.Wave
end
end

-- Chowla.Waves.Auxiliary
/-! # Uniformity over the auxiliary bands -/

-- A different signal can be used at each outer scale. A global instance
-- would identify those choices and make uniformity impossible to state.
noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
open scoped Classical ComplexConjugate BigOperators
namespace ArrayChowla.Wave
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

theorem strip_of_choice {rowTag : ℕ} [σ₀ : Signal rowTag] (ch : Gram.Choice W B H X δ L κ C P Q) (hb : 2 ≤ B) :
    Strip (C*B) H P δ κ := by
  have := ch.base
  exact ⟨Nat.mul_pos (by omega) (by omega),ch.prime,ch.nonempty,ch.range,ch.coprime,
    ch.small,ch.count,ch.dense,ch.cap⟩


theorem change_one {rowTag : ℕ} [σ₀ : Signal rowTag] (hact : AtLength H) (ch : Gram.Choice W B H X δ L κ C P Q)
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
  intro rowTag σ₀ hact
  obtain ⟨C,P,Q,ch⟩ := @hx _ σ₀
  have h₄ : log H ^ M ≤ (↑(C*B):ℝ) := ch.large.trans
    (by exact_mod_cast Nat.le_mul_of_pos_right C hB)
  refine change_one hact ch hd hb hH h₃ hr hρ (le_max_left ..) (le_max_right ..) h₂ ?_
  intro s k a
  exact h₁ (C*B) h₄ P (strip_of_choice ch hb)

end ArrayChowla.Wave
end
end

-- Chowla.Direct.Net
/-! # Orbit labels give the dictionaries for the two prime bands -/

noncomputable section

open Real Filter
open ArrayChowla.Levels ArrayChowla.Raise

namespace ArrayChowla.Direct

variable {X : Type*} {v : X → ℤ → ℂ} {A : Wave.Source}

/-- One can take the exponent two at every fixed positive mesh. -/
theorem LogCodes.polyNet (hc : LogCodes v) (hA : A.tests = Set.range v) :
    Gram.PolyNet A.system := by
  obtain ⟨C,hC,hnet⟩ := hc.atomNet hA
  refine ⟨A.relative, fun η hη => ⟨2, ?_⟩⟩
  let ε := min η 1
  have hε : 0 < ε := lt_min hη zero_lt_one
  have hlog : Tendsto (fun h : ℕ => log h) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2, hlog.eventually_ge_atTop (2 * C),
    hlog.eventually_ge_atTop (1 + log (1/ε))] with h hh hL hE
  obtain ⟨D,hD,hn,hm,ha⟩ := hnet h hh ε hε (min_le_right _ _)
  refine ⟨D,hD,hn.trans ?_,hm,?_⟩
  · have hsize : size h ε ≤ 2 * log h := by unfold size; linarith
    have hpos : 0 ≤ log (h : ℝ) := by linarith
    refine (mul_le_mul_of_nonneg_left hsize hC.le).trans ?_
    nlinarith [mul_le_mul_of_nonneg_right hL hpos]
  · intro a h
    obtain ⟨b,hb,hclose⟩ := ha a h
    exact ⟨b,hb,fun i hi => (hclose i hi).trans (min_le_left _ _)⟩

/-- The mesh can also shrink as the reciprocal of any permitted entropy
budget R. The single explicit condition describes the required room. -/
theorem LogCodes.smallNet (hc : LogCodes v) (hA : A.tests = Set.range v) :
    ∃ C : ℝ, 0 < C ∧ ∀ (h : ℕ) (R : ℝ), 2 ≤ h → 1 ≤ R →
      C * (1 + log h + log R) ≤ R → Gram.SmallNet A.system h R := by
  obtain ⟨C,hC,hnet⟩ := hc.atomNet hA
  refine ⟨4 + 2*C, by positivity, ?_⟩
  intro h R hh hR hhR
  have hr : 0 < R := zero_lt_one.trans_le hR
  have hε : 0 < 1 / R := by positivity
  have hε1 : 1 / R ≤ 1 := by rw [div_le_iff₀ hr]; simpa
  refine Gram.small_of_atom A.relative (hnet h hh _ hε hε1) hε.le ?_ le_rfl
  have hu := one_le_size hh hε hε1
  have hl := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
  simp only [size, one_div, inv_inv] at hu ⊢
  linarith only [hu, hl, hhR]

theorem Family.polyNet {ι : Type*} [Fintype ι] (W : ι → Family)
    (hc : ∀ i, LogCodes (W i).word) : Gram.PolyNet (Family.source W).system :=
  (Family.logCodes W hc).polyNet rfl

end ArrayChowla.Direct
end

-- Chowla.Direct.Freeze
/-! # Freezing observables before choosing the witness class

The retained observable on each model can be tested along every orbit.
The approximation in the inverse theorem is paid just once, at the
choice of the family. The entropy estimates for this family can later
be used at arbitrarily fine meshes.
-/

noncomputable section

open OAI.Erdos3 Real
open scoped Classical

namespace ArrayChowla.Direct

/-- A model of polynomial orbits with a variable observable. -/
structure ModelFamily where
  Observable : Type
  Param : Type
  word : Observable → Param → ℤ → ℂ
  bounded : ∀ a x t, ‖word a x t‖ ≤ 1
  affine : ∀ a x (u : ℤ) (p : ℕ), 0 < p →
    ∃ y, ∀ n, word a y n = word a x (u + p * n)
  freeze : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    ∃ D : Finset Observable, ∀ a, ∃ b ∈ D, ∀ x n, ‖word a x n - word b x n‖ ≤ ε

namespace ModelFamily

def fixed (T : ModelFamily) (a : T.Observable) : Family where
  Param := T.Param
  word := T.word a
  bounded := T.bounded a
  affine := T.affine a

variable {ι : Type*} (T : ι → ModelFamily)

/-- Availability of one of the original tests, before freezing. -/
def Represents (u : ℤ → ℂ) : Prop :=
  ∃ i, ∃ a : (T i).Observable, ∃ x : (T i).Param, (T i).word a x = u

abbrev Selection := ∀ i, Finset (T i).Observable

def picked (D : Selection T) (i : Σ i, ↥(D i)) : Family :=
  (T i.1).fixed i.2.val

def source (D : Selection T) : Wave.Source := Family.source (picked T D)

def Covers (D : Selection T) (ε : ℝ) : Prop :=
  ∀ u, Represents T u → ∃ w ∈ (source T D).tests, ∀ n, ‖u n - w n‖ ≤ ε

theorem exists_selection {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ D : Selection T, Covers T D ε := by
  choose D hD using fun i => (T i).freeze ε hε hε1
  refine ⟨D, ?_⟩
  rintro _ ⟨i,a,x,rfl⟩
  obtain ⟨b,hb,he⟩ := hD i a
  exact ⟨_, Family.mem_source (picked T D) ⟨i,⟨b,hb⟩⟩ x, he x⟩

variable {T} {D : Selection T}

/-- No additional cost in the correlation other than the original
uniform approximation. -/
theorem Covers.inverseOn {ε δ κ : ℝ} (h : Covers T D ε) (s M : ℕ) (hM : 0 < M)
    (hinv : Sieve.InverseOn s M δ κ (Represents T)) :
    Sieve.InverseOn s M δ (κ - ε) (fun w => w ∈ (source T D).tests) := by
  intro f hf hG
  obtain ⟨u,hu,hc⟩ := hinv f hf hG
  obtain ⟨w,hw,hclose⟩ := h u hu
  refine ⟨w,hw,?_⟩
  have hQ : (Finset.Ico 0 (M : ℤ)).Nonempty := ⟨0, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  have herr := norm_finiteCorrelation_sub_le hQ f u w hf (fun n _ => hclose n)
  have hsub := (norm_sub_norm_le _ _).trans herr
  linarith

theorem source_codes [Fintype ι] (D : Selection T)
    (hc : ∀ i, ∀ a : (T i).Observable, LogCodes ((T i).word a)) :
    LogCodes (Family.value (picked T D)) :=
  Family.logCodes _ (fun i => hc i.1 i.2.val)

theorem source_net [Fintype ι] (D : Selection T)
    (hc : ∀ i, ∀ a : (T i).Observable, LogCodes ((T i).word a)) :
    Gram.PolyNet (source T D).system :=
  (source_codes D hc).polyNet rfl

theorem source_direct {d c : ℕ} {p : ℝ} (D : Selection T) (hd : 1 ≤ d) (hp : 0 ≤ p)
    (h : ∀ i, ∀ a : (T i).Observable, ∀ x, CyclicWitness d c p ((T i).word a x)) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ M : ℕ, 0 < M → Extract.Direct (source T D).integer (d + 1) M
      (exp (-p)) (exp (-((p + C) ^ C))) := by
  obtain ⟨C,hC,hdet⟩ := exists_source_direct d hd c
  refine ⟨C,hC,hdet p hp _ ?_⟩
  rintro _ ⟨_ | ⟨⟨i,a⟩,x⟩,rfl⟩
  · intro N _ f _ hcor
    exfalso
    apply (exp_pos (-(p + 8))).not_ge
    simpa [Family.value, finiteCorrelation] using hcor
  · exact h i a.val x

end ModelFamily
end ArrayChowla.Direct
end

-- Chowla.Direct.Source
/-! # Simultaneous quantitative estimates for a fixed source -/

noncomputable section

open OAI.Erdos3 Real Filter
open scoped Classical

namespace ArrayChowla.Direct

/-- Both kinds of prime bands and the detector can use the same source.
Only the precision in the last estimate is allowed to grow. -/
structure SourceBounds (s : ℕ) (A : Wave.Source) : Prop where
  atomNet : ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 2 ≤ h → ∀ η : ℝ, 0 < η → η ≤ 1 →
    Raise.AtomNet A.system h η (C * size h η)
  gram : Gram.PolyNet A.system
  ladder : Ladder.Nets A.system
  direct : ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, (C:ℝ) ≤ p → ∀ M : ℕ, 0 < M →
    Extract.Direct A.integer (s + 1) M (exp (-p)) (exp (-((p + C) ^ C)))

theorem LogCodes.ladderNets {X : Type*} {v : X → ℤ → ℂ} {A : Wave.Source}
    (hc : LogCodes v) (hA : A.tests = Set.range v) :
    Ladder.Nets A.system := by
  obtain ⟨C,hC,hnet⟩ := hc.atomNet hA
  refine ⟨4 + 6*C, by positivity, ?_⟩
  have hlog : Tendsto (fun h : ℕ => log h) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2, hlog.eventually_ge_atTop 1] with m hm hl
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hm0 : (0:ℝ) < m := zero_lt_one.trans_le hm1
  have hη : 0 < 1 / (m:ℝ) := by positivity
  have hη1 : 1 / (m:ℝ) ≤ 1 := by rw [div_le_iff₀ hm0, one_mul]; exact hm1
  refine Gram.loose_of_atom A.relative (hnet m hm _ hη hη1) hη.le ?_
  have hu := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
  simp only [size, one_div, inv_inv]
  nlinarith

/-- All uncut tests have a single complexity budget. The direct
estimate is therefore uniform at every sufficiently high precision. -/
theorem source_bounds_of_codes {X : Type*} {v : X → ℤ → ℂ} {A : Wave.Source}
    {s c : ℕ} (hs : 1 ≤ s) (hc : LogCodes v) (hA : A.tests = Set.range v)
    (q : ℝ) (hw : ∀ p : ℝ, q ≤ p → ∀ u ∈ A.tests, CyclicWitness s c p u) :
    SourceBounds s A := by
  refine ⟨hc.atomNet hA, hc.polyNet hA, hc.ladderNets hA, ?_⟩
  obtain ⟨B,hB,hd⟩ := exists_source_direct s hs c
  let C := max B ⌈q⌉₊
  have hBC : B ≤ C := le_max_left _ _
  have hqC : q ≤ (C : ℝ) := (Nat.le_ceil q).trans (Nat.cast_le.mpr (le_max_right _ _))
  refine ⟨C,hB.trans hBC,?_⟩
  intro p hp M hM F U hF hU hcor
  have hp0 : 0 ≤ p := (Nat.cast_nonneg C).trans hp
  refine (exp_le_exp.mpr (neg_le_neg ?_)).trans
    (hd p hp0 A (hw p (hqC.trans hp)) M hM F U hF hU hcor)
  have h1 : 1 ≤ p + (B:ℝ) :=
    (show (1:ℝ) ≤ B by exact_mod_cast (show 1 ≤ B by omega)).trans
      (le_add_of_nonneg_left hp0)
  exact (pow_le_pow_right₀ h1 hBC).trans
    (pow_le_pow_left₀ (by positivity) (add_le_add_right (Nat.cast_le.mpr hBC) _) _)

theorem ModelFamily.source_bounds {ι : Type*} [Fintype ι] {T : ι → ModelFamily}
    {s c : ℕ} (hs : 1 ≤ s) (D : ModelFamily.Selection T)
    (hc : ∀ i, ∀ a : (T i).Observable, LogCodes ((T i).word a))
    (q : ℝ) (hw : ∀ p : ℝ, q ≤ p → ∀ i, ∀ a : (T i).Observable, ∀ x,
      CyclicWitness s c p ((T i).word a x)) :
    SourceBounds s (ModelFamily.source T D) := by
  apply source_bounds_of_codes (c := c) hs (ModelFamily.source_codes D hc) rfl q
  rintro p hp _ ⟨_ | ⟨⟨i,a⟩,x⟩,rfl⟩
  · intro N _ f _ hcor
    exfalso
    apply (exp_pos (-(p + 8))).not_ge
    simpa [Family.value, finiteCorrelation] using hcor
  · exact hw p hp i a.val x

end ArrayChowla.Direct
end

-- Chowla.Direct.NativeSource
/-! # A fixed source of polynomial nilsequences

One uses all polynomial orbits on the listed spaces but only finitely
many observables, chosen once for the inverse theorem. Reading a word
on a subprogression does not change its observable.
-/

noncomputable section

noncomputable section
open OAI.Erdos3
open scoped TensorProduct Classical

namespace ArrayChowla.Direct

variable {s d : ℕ} {q : ℝ}

namespace Geometry

variable {D : Geometry s d}

theorem word_affine (a : D.Observable q) (g : D.Orbit)
    (u : ℤ) (p : ℕ) :
    ∃ g' : D.Orbit, ∀ n, word a g' n = word a g (u + p * n) := by
  let f (i : Unit) : MvPolynomial Unit ℚ :=
    MvPolynomial.C (u:ℚ) + MvPolynomial.C (p:ℚ) * MvPolynomial.X i
  have hf (i) : f i ∈ weightedSupportLE (fun _ : Unit => 1) 1 := by
    apply Submodule.add_mem
    · exact weightedSupportLE_C _ _ _
    · simpa only [zero_add] using weightedSupportLE_mul
        (weightedSupportLE_C (fun _ : Unit => 1) 0 (p:ℚ)) (weightedSupportLE_X _ i)
  let F := D.model.filtration.realification
  refine ⟨F.polynomialOrbitSubstitute f hf g, fun n => ?_⟩
  exact congrArg (fun y : F.Group => a.val.observable (QuotientGroup.mk y))
    (F.polynomialOrbitSubstitute_eval f hf g (fun _ => n)
      (fun _ => u + p * n) (fun _ => by simp [f]))

theorem word_codes (a : D.Observable q) : LogCodes (word a) :=
  OrbitNet.orbit_labels D.model a.val.observable a.val.lipschitz

def family (D : Geometry s d) (q : ℝ) : ModelFamily where
  Observable := D.Observable q
  Param := D.Orbit
  word := word
  bounded := word_bound
  affine a g u p _ := word_affine a g u p
  freeze := D.freeze q

end Geometry

namespace Roster

variable (B : Roster s q)

def families (i : B.I) : ModelFamily := (B.space i).family q

abbrev Selection := ModelFamily.Selection B.families

def source (S : B.Selection) : Wave.Source := ModelFamily.source B.families S

theorem source_mem_iff (S : B.Selection) (u : ℤ → ℂ) :
    u ∈ (B.source S).tests ↔ u = 0 ∨
      ∃ i : B.I, ∃ a ∈ S i, ∃ g : (B.space i).Orbit, Geometry.word a g = u := by
  constructor
  · rintro ⟨_ | ⟨⟨i,a⟩,g⟩,rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨i,a.val,a.property,g,rfl⟩
  · rintro (rfl | ⟨i,a,ha,g,rfl⟩)
    · exact ⟨none, rfl⟩
    · exact ⟨some ⟨⟨i,⟨a,ha⟩⟩,g⟩,rfl⟩

theorem source_codes (S : B.Selection) :
    LogCodes (Family.value (ModelFamily.picked B.families S)) :=
  ModelFamily.source_codes S (fun _ a => Geometry.word_codes a)

end Roster

/-- Concrete presentation of a source by a fixed finite list and a
finite set of frozen observables on each model. -/
def NativeSource (s : ℕ) (q : ℝ) (A : Wave.Source) : Prop :=
  ∃ B : Roster s q, ∃ S : B.Selection, A = B.source S

theorem NativeSource.mem {A : Wave.Source} (hA : NativeSource s q A)
    {u : ℤ → ℂ} (hu : u ∈ A.tests) : u = 0 ∨ NativeWord s q u := by
  obtain ⟨B,S,rfl⟩ := hA
  rcases (B.source_mem_iff S u).mp hu with h | ⟨i,a,_,g,rfl⟩
  · exact Or.inl h
  · exact Or.inr (Geometry.intrinsic_word a g)

end ArrayChowla.Direct
end
end

-- Chowla.Direct.Frozen
/-! # Inverse witnesses with a finite number of frozen observables -/

noncomputable section

open OAI.Erdos3 Real

namespace ArrayChowla.Direct

variable {s : ℕ} {p q : ℝ}

/-- Uniform approximation on all integers, before the input or its
length has been chosen. The complexity stays independent of the mesh. -/
theorem Roster.exists_frozen (B : Roster s q) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ S : B.Selection,
      ∀ u, B.Realizes u → ∃ w ∈ (B.source S).tests, ∀ n, ‖u n - w n‖ ≤ ε :=
  ModelFamily.exists_selection B.families hε hε1

/-- A single list and a single set of observables suffice for all
positive interval lengths. The factor of two is paid only once. -/
theorem Roster.exists_frozen_inverse (B : Roster s q) (hp : 0 ≤ p)
    (hB : ∀ u, NativeWord s p u → B.Realizes u) (δ : ℝ)
    (hinv : ∀ M : ℕ, 0 < M → Sieve.InverseOn (s+1) M δ (exp (-p)) (NativeWord s p)) :
    ∃ A : Wave.Source, NativeSource s q A ∧
      ∀ M : ℕ, 0 < M → Sieve.InverseOn (s+1) M δ (exp (-p) / 2) (fun u => u ∈ A.tests) := by
  have he : exp (-p) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr hp)
  obtain ⟨S,hS⟩ := ModelFamily.exists_selection B.families
    (show 0 < exp (-p) / 2 by positivity) (by linarith)
  refine ⟨B.source S,⟨B,S,rfl⟩,fun M hM => ?_⟩
  rw [show exp (-p) / 2 = exp (-p) - exp (-p) / 2 by ring]
  apply hS.inverseOn (s+1) M hM
  intro f hf hG
  obtain ⟨u,hu,hc⟩ := hinv M hM f hf hG
  exact ⟨u,hB u hu,hc⟩

theorem NativeSource.bounds_of_cycle {A : Wave.Source}
    (hA : NativeSource s q A) (hs : 1 ≤ s) (hq : 0 ≤ q) {c : ℕ}
    (hcycle : ∀ r : ℝ, 0 ≤ r → ∀ u, NativeWord s r u → CyclicWitness s c r u) :
    SourceBounds s A := by
  obtain ⟨B,S,rfl⟩ := hA
  refine ModelFamily.source_bounds (c := c) (T := B.families) hs S
    (fun _ a => Geometry.word_codes a) q ?_
  intro r hr i a x
  exact hcycle r (hq.trans hr) _ ((Geometry.intrinsic_word a x).mono hr)

end ArrayChowla.Direct
end

-- Chowla.Direct.Builder
/-! # Assembling a single fixed source from the intrinsic inputs

The direct estimate and the inverse need only agree on the degree.
Their complexity exponents, as well as the cost of passing to a finite
list of models, can be chosen independently.
-/

noncomputable section

open OAI.Erdos3 Real
open scoped TensorProduct

namespace ArrayChowla.Direct

/-- The cyclic detector uses a single input indexed by Fin 1. The
inverse uses Unit. The relabeling incurs no loss. -/
theorem NativeWord.fin {s : ℕ} {p : ℝ} {u : ℤ → ℂ} (hu : NativeWord s p u) :
    ∃ d, ∃ D : Geometry s d, ∃ T : D.model.Niltest (fun _ : Fin 1 => 1),
      T.ComplexityLE p ∧ (fun n : ℤ => T.eval (fun _ => n)) = u := by
  obtain ⟨d,D,T,hT,_,rfl⟩ := hu
  let f := fun _ : Unit => (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℚ)
  have hf (i) : f i ∈ weightedSupportLE (fun _ : Fin 1 => 1) 1 :=
    weightedSupportLE_X (fun _ : Fin 1 => 1) 0
  let F := D.model.filtration.realification
  let S : D.model.Niltest (fun _ : Fin 1 => 1) :=
    {T with orbit := F.polynomialOrbitSubstitute f hf T.orbit}
  refine ⟨d,D,S,hT,funext fun n => ?_⟩
  exact congrArg (fun z : F.Group => T.observable (QuotientGroup.mk z))
    (F.polynomialOrbitSubstitute_eval f hf T.orbit (fun _ => n) (fun _ => n)
      (fun _ => MvPolynomial.aeval_X _ _))

theorem source_of_intrinsic (s : ℕ) (hs : 1 ≤ s) (δ : ℝ) (hδ : 0 < δ)
    (hinverse : ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 2 ≤ p → ∀ M : ℕ, 0 < M →
      Sieve.InverseOn (s + 1) M (exp (-p)) (exp (-((p + C)^C)))
        (NativeWord s ((p + C)^C)))
    (hfinite : ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p → ∃ B : Roster s ((p + C)^C),
      ∀ u, NativeWord s p u → B.Realizes u)
    (hdirect : ∃ c : ℕ, 2 ≤ c ∧ ∀ p : ℝ, 0 ≤ p → ∀ u, NativeWord s p u →
      CyclicWitness s c p u) :
    ∃ (A : Wave.Source) (κ : ℝ), 0 < κ ∧
      (∀ M : ℕ, 0 < M → Sieve.InverseOn (s+1) M δ κ (fun u => u ∈ A.tests)) ∧
      SourceBounds s A ∧ ∃ q : ℝ, 0 ≤ q ∧ NativeSource s q A := by
  obtain ⟨C,_,hinv⟩ := hinverse
  obtain ⟨D,_,hroster⟩ := hfinite
  obtain ⟨c,_,hcycle⟩ := hdirect
  let p := max 2 (-log δ)
  have hp : 2 ≤ p := le_max_left _ _
  have hp0 : 0 ≤ p := by linarith
  have hδ' : exp (-p) ≤ δ := by
    rw [← exp_log hδ,exp_le_exp]
    linarith [show -log δ ≤ p from le_max_right _ _]
  let r := (p + C)^C
  have hr : 0 ≤ r := by unfold r; positivity
  have hi (M : ℕ) (hM : 0 < M) :
      Sieve.InverseOn (s+1) M δ (exp (-r)) (NativeWord s r) :=
    fun f hf hG => hinv p hp M hM f hf (hδ'.trans_lt hG)
  obtain ⟨B,hB⟩ := hroster r hr
  obtain ⟨A,hA,hI⟩ := B.exists_frozen_inverse hr hB δ hi
  have hq : 0 ≤ (r + D)^D := by positivity
  exact ⟨A,exp (-r) / 2,by positivity,hI,hA.bounds_of_cycle hs hq hcycle,_,hq,hA⟩

end ArrayChowla.Direct
end

-- Chowla.Direct.NativeDetector
/-! # Cyclic and interval detectors for a frozen source -/

noncomputable section

open OAI.Erdos3
open scoped TensorProduct

namespace ArrayChowla.Direct

/-- Uniform cyclic detection for every intrinsic word of the given degree. -/
theorem exists_cyclic_intrinsic (s : ℕ) :
    ∃ c : ℕ, 2 ≤ c ∧ ∀ p : ℝ, 0 ≤ p → ∀ u, NativeWord s p u → CyclicWitness s c p u := by
  obtain ⟨c,hc,hdet⟩ := exists_cyclicNiltestDetection.{0} s
  refine ⟨c,hc,?_⟩
  intro p hp u hu
  obtain ⟨_,D,T,hT,rfl⟩ := hu.fin
  exact hdet D.model (p + 8) (by linarith) (fun _ => 1) (fun _ => by decide)
    T (hT.mono (by linarith))

theorem NativeSource.bounds {s : ℕ} {q : ℝ} {A : Wave.Source}
    (hA : NativeSource s q A) (hs : 1 ≤ s) (hq : 0 ≤ q) : SourceBounds s A := by
  obtain ⟨c,_,hcycle⟩ := exists_cyclic_intrinsic s
  exact hA.bounds_of_cycle hs hq hcycle

end ArrayChowla.Direct
end

-- Chowla.Raising.Source
/-! # The inverse-length dictionaries of a fixed source -/

noncomputable section
noncomputable section
open Filter
open Real (log)

namespace ArrayChowla.Direct

theorem SourceBounds.waveNets {s : ℕ} {A : Wave.Source} (h : SourceBounds s A) :
    Raise.WaveNets A.system := by
  obtain ⟨C,hC,hnet⟩ := h.atomNet
  refine ⟨A.relative,3*C,by positivity,?_⟩
  have hlog : Tendsto (fun n : ℕ => log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2,hlog.eventually_ge_atTop 1] with n hn hl
  have hm : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hp : (0:ℝ) < n := zero_lt_one.trans_le hm
  obtain ⟨D,hD,hd,hw,hcov⟩ := hnet n hn (n:ℝ)⁻¹ (by positivity)
    (inv_le_one_of_one_le₀ hm)
  refine ⟨D,hD,hd.trans ?_,hw,hcov⟩
  rw [size, one_div, inv_inv, Real.log_mul (by norm_num) hp.ne']
  have hl' := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)
  linarith [mul_le_mul_of_nonneg_left hl hC.le,mul_nonneg hC.le hl']

end ArrayChowla.Direct
end
end

-- Chowla.Raising.Uniform
/-! # Uniform raising and the weight cap for the approximation theorem

The count required of the prime set is a lower bound in a narrow band.
The density of its reciprocal weights in the full dyadic prime interval
is then at most the exponential of twice the cost parameter.
-/

-- A different signal can be used at each outer scale. A global instance
-- would identify those choices and make uniformity impossible to state.
noncomputable section
noncomputable section
open Filter
open Real (exp log)

namespace ArrayChowla.Raise

open Levels Levels.Harmonic Levels.Band
open Law (primes mem_primes)

variable {H B j J : ℕ} {P : Finset ℕ} {Z c ξ z δ : ℝ} {W : Waves}

theorem scale_tendsto : Tendsto scale atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/100)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))

namespace Large

variable (h : Large H B P Z ξ z)
include h

lemma valid : (atLevel H B P Z ξ 0).Valid :=
  (h.parameters (by simpa using (show (4:ℝ) ≤ scale H by linarith [h.large]))
    le_rfl (zero_le_one.trans h.scale_one)).1

lemma sub : P ⊆ primes B := by
  intro p hp
  refine mem_primes.mpr ⟨⟨(h.left p hp).le,?_⟩,h.prime p hp⟩
  have hle : p ≤ 2*B := h.valid.prime_le hp
  refine hle.lt_of_ne ?_
  intro heq
  have hd : 2 ∣ p := heq.symm ▸ dvd_mul_right _ _
  have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (h.prime p hp)).mp hd
  have hB : 1 < (B:ℝ) := by
    have hpos : (0:ℝ) < B := by exact_mod_cast h.base
    linarith [Real.log_le_sub_one_of_pos hpos, h.log_one]
  have hB' : 1 < B := by exact_mod_cast hB
  omega

lemma dyadic_card : (2:ℝ) * (primes B).card ≤ exp (2*z) * P.card := by
  have hz : 256 ≤ exp z := by
    have ha := Real.add_one_le_exp (z/2)
    have hb : 16 ≤ exp (z/2) := by linarith [h.height]
    rw [show z = z/2+z/2 by ring, Real.exp_add]
    nlinarith
  apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le h.log_one)
  calc
    _ ≤ 8 * (B:ℝ) := by linarith only [Gram.dyadic_upper h.base]
    _ ≤ 8 * (32 * exp z * log B * P.card) :=
      mul_le_mul_of_nonneg_left h.count (by norm_num)
    _ = 256 * (exp z * P.card * log B) := by ring
    _ ≤ exp z * (exp z * P.card * log B) :=
      mul_le_mul_of_nonneg_right hz
        (mul_nonneg (by positivity) (zero_le_one.trans h.log_one))
    _ = _ := by rw [two_mul, Real.exp_add]; ring

theorem cap (p : P) :
    ((primes B).card:ℝ) * weight P p ≤ exp (2*z) := by
  have hw : weight P p ≤ 2 / (P.card:ℝ) := by
    rw [← Fintype.card_coe]
    exact h.valid.weight_max p
  refine (mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg _)).trans ?_
  rw [← mul_div_assoc, div_le_iff₀ (Nat.cast_pos.mpr (Finset.card_pos.mpr h.nonempty)),
    mul_comm]
  exact h.dyadic_card

end Large

/-- The input from Part D specialized to the parameters of the walk. -/
def LargeApprox (W : Waves) (c : ℝ) : Prop :=
  ∀ᶠ H : ℕ in atTop, ∀ (B : ℕ) (P : Finset ℕ) (Z ξ : ℝ),
    Large H B P Z ξ ((Ladder.triple H)^c) →
    ∀ j : ℕ, (j:ℝ)+4 ≤ scale H →
      Approximation W P (H*B^(j+1)) (exp (-((Ladder.triple H)^c)))

/-- All constants in the one-step bound can be fixed before the prime
set, level, and center have been chosen. -/
theorem WaveNets.uniform (hn : WaveNets W) :
    ∀ᶠ H : ℕ in atTop, ∀ (B : ℕ) (P : Finset ℕ) (Z ξ z : ℝ),
      Large H B P Z ξ z → ∀ j : ℕ, (j:ℝ)+4 ≤ scale H →
      Approximation W P (H*B^(j+1)) (exp (-z)) →
      Ladder.Raised W P (Z*(B:ℝ)^j) (Z*(B:ℝ)^(j+1))
        (H*B^j) (H*B^(j+1)) ξ z := by
  obtain ⟨C,hC,he⟩ := hn.cover
  obtain ⟨M,hM⟩ := eventually_atTop.mp he
  filter_upwards [scale_tendsto.eventually_ge_atTop C, eventually_ge_atTop M] with H hu hm
  intro B P Z ξ z h j hj ha
  exact h.raised hj hC hu hn.relative (hM _ (hm.trans (h.length_large j))) ha

/-- The quantitative conclusion with the actual threshold of the walk. -/
theorem WaveNets.raised (hn : WaveNets W) (ha : LargeApprox W c) (J : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ (B : ℕ) (P : Finset ℕ) (Z ξ : ℝ),
      Large H B P Z ξ (Ladder.z (Ladder.threshold c H)) →
      ∀ j : ℕ, j ≤ J →
      Ladder.Raised W P (Z*(B:ℝ)^j) (Z*(B:ℝ)^(j+1))
        (H*B^j) (H*B^(j+1)) ξ (Ladder.z (Ladder.threshold c H)) := by
  filter_upwards [hn.uniform,ha,scale_tendsto.eventually_ge_atTop ((J:ℝ)+4),
    Ladder.triple_tendsto.eventually_gt_atTop 0] with H h₁ h₂ h₃ ht
  rw [Ladder.threshold_z c ht]
  intro B P Z ξ h j hj
  have hj' := (add_le_add_left (Nat.cast_le.mpr hj : (j:ℝ) ≤ J) 4).trans h₃
  intros r k a hr hr' hk hk' hw hcost
  exact h₁ B P Z ξ _ h j hj' (h₂ B P Z ξ h j hj') hr hr' hk hk' hw hcost

theorem WaveNets.raising {rowTag : ℕ} [σ₀ : Signal rowTag] (hn : WaveNets W) (ha : LargeApprox W c) (J : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ (B : ℕ) (P : Finset ℕ) (Z : ℝ),
      Large H B P Z ((Ladder.threshold c H)^10) (Ladder.z (Ladder.threshold c H)) →
      Raising W P J H B Z (Ladder.threshold c H) (Ladder.z (Ladder.threshold c H)) := by
  filter_upwards [hn.raised ha J] with H h
  intro B P Z hh
  exact Ladder.raising_of_raised fun j hj => h B P Z _ hh j (by omega)

end ArrayChowla.Raise
end
end

-- Chowla.Raising.Early
/-! # Supplying the raising input at the earlier lengths

The polynomial dictionaries suffice for both the four removal estimates
and the ascent. The sole prime-count input is the same theta estimate
used by the selection argument.
-/

noncomputable section
noncomputable section
open Filter
open Real (exp log)

namespace ArrayChowla.Raise

open Levels
open Ladder (Small width z goal threshold triple)

variable {W : Waves} {c Z ξ η δ : ℝ} {B H k : ℕ} {P : Finset ℕ}

theorem WaveNets.nets (hn : WaveNets W) : Ladder.Nets W := by
  obtain ⟨C,hC,hcov⟩ := hn.cover
  refine ⟨1+4*C,by positivity,?_⟩
  filter_upwards [hcov,eventually_ge_atTop 4] with m h hm
  have hm' : (4:ℝ) ≤ m := by exact_mod_cast hm
  have hp : (0:ℝ) < m := by linarith
  have hl := Real.log_le_log (by norm_num) hm'
  rw [one_div]
  refine Gram.loose_of_atom hn.relative h (by positivity) ?_
  rw [Real.log_mul (by norm_num) hp.ne']
  linarith [mul_le_mul_of_nonneg_left hl hC]

/-- Conditions shared by the two choices of narrow prime bands. -/
structure Ready (H : ℕ) (δ : ℝ) : Prop where
  pos : 0 < H
  small : Small δ
  large : 100 ≤ scale H
  height : 100 ≤ z δ
  cost : exp (z δ) ≤ scale H

theorem ready_eventually (hc : 0 < c) (hc' : c < 1) :
    ∀ᶠ H : ℕ in atTop, Ready H (threshold c H) := by
  filter_upwards [Ladder.usable_eventually hc hc', Ladder.room_eventually,
    scale_tendsto.eventually_ge_atTop 100,
    Ladder.log_smaller 1 (by norm_num) (by norm_num : (0:ℝ) < 1/100)]
    with H hu hr hs hl
  refine ⟨hu.pos,hu.ready.small,hs,?_,?_⟩
  · unfold z
    linarith [hu.ready.small.inv_sq_large (m := 100) (by decide)]
  · rw [Ladder.threshold_z c (by linarith [hr.third])]
    have hh : (triple H)^c ≤ triple H := by
      simpa using Real.rpow_le_rpow_of_exponent_le hr.third hc'.le
    have he : exp (triple H) = Ladder.R H := Real.exp_log (zero_lt_one.trans_le hr.loglog)
    exact (Real.exp_le_exp.mpr hh).trans (he.trans_le (hr.loglog_le.trans (by
      simpa [scale] using hl)))

namespace Ready

variable (h : Ready H δ)
include h

lemma log_lower (hl : (H:ℝ)^(1/20:ℝ) ≤ log B) : scale H ≤ log B :=
  (le_self_pow₀ (show 1 ≤ scale H by linarith [h.large]) (by decide : 5 ≠ 0)).trans
    ((scale_fifth H).trans_le hl)

lemma width_lower (hl : (H:ℝ)^(1/20:ℝ) ≤ log B) :
    100 / (log B)^2 ≤ exp (-z δ) := by
  have hg := h.log_lower hl
  have hp : 0 < log B := by linarith [h.large]
  rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (by positivity) (Real.exp_pos _),
    one_mul, sq]
  exact mul_le_mul (h.large.trans hg) (h.cost.trans hg) (Real.exp_pos _).le hp.le

/-- The prime set may occupy any smaller subinterval at the lower
endpoint, as long as the log-width is at least exp(-z). -/
theorem of_band (hZ : 0 < Z) (hB : 0 < B) (he : Even B)
    (hl : (H:ℝ)^(1/20:ℝ) ≤ log B) (hu : log B ≤ (H:ℝ)^(1/10:ℝ))
    (hfit : (B:ℝ) ≤ Real.sqrt (log Z))
    (hη : exp (-z δ) ≤ η) (hξ : η ≤ ξ) (hξ' : ξ ≤ 1)
    (ht : Ladder.CountAt B)
    (hprime : ∀ p ∈ P, Nat.Prime p)
    (hr : ∀ p ∈ P, (B:ℝ) ≤ p ∧ (p:ℝ) ≤ B*(2:ℝ)^ξ)
    (hf : ∀ p : ℕ, Nat.Prime p → (B:ℝ) < p → (p:ℝ) < B*(2:ℝ)^η → p ∈ P) :
    Large H B P Z ξ (z δ) := by
  have hb : (0:ℝ) < B := by exact_mod_cast hB
  refine ⟨h.pos,hB,h.large,h.height,h.cost,hl,hu,hη.trans hξ,hξ',hZ,hfit,hprime,
    ?_,fun p hp => (hr p hp).2,?_⟩
  · intro p hp
    have hle : B ≤ p := by exact_mod_cast (hr p hp).1
    refine hle.lt_of_ne ?_
    intro hbp
    have hd : 2 ∣ p := hbp ▸ even_iff_two_dvd.mp he
    have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (hprime p hp)).mp hd
    have hbig : (2:ℝ) < B := by
      linarith [h.log_lower hl,h.large,Real.log_le_sub_one_of_pos hb]
    have hbig' : 2 < B := by exact_mod_cast hbig
    omega
  · have hc := ht η P ((h.width_lower hl).trans hη) (hξ.trans hξ') hf
    calc
      _ = exp (z δ) * (B * exp (-z δ)) := by
        rw [mul_left_comm,← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]
      _ ≤ exp (z δ) * (B * η) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hη hb.le) (Real.exp_pos _).le
      _ ≤ exp (z δ) * (32 * (P.card:ℝ) * log B) :=
        mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le
      _ = _ := by ring

theorem dyadic (hZ : 0 < Z) (hn : Ladder.Narrow P k (width δ))
    (hf : Ladder.Full P k (width δ)) (hl : (H:ℝ)^(1/20:ℝ) ≤ log ((2:ℝ)^k))
    (hu : log ((2:ℝ)^k) ≤ (H:ℝ)^(1/10:ℝ))
    (hfit : (2:ℝ)^k ≤ Real.sqrt (log Z)) (ht : Ladder.CountAt ((2:ℝ)^k)) :
    Large H (2^k) P Z (width δ) (z δ) := by
  have hk : k ≠ 0 := by
    rintro rfl
    rw [pow_zero,Real.log_one] at hl
    have hp := h.pos
    exact (by positivity : 0 < (H:ℝ)^(1/20:ℝ)).not_ge hl
  have hw : exp (-z δ) ≤ goal δ := Real.exp_le_exp.mpr (by linarith [h.height])
  refine h.of_band hZ (by positivity) (Even.pow_of_ne_zero (by decide : Even (2:ℕ)) hk)
    (by push_cast; exact hl) (by push_cast; exact hu) (by push_cast; exact hfit)
    (hw.trans h.small.goal_le_width) le_rfl h.small.width_one (by push_cast; exact ht)
    hn.prime ?_ ?_
  · intro p hp
    push_cast
    exact ⟨(hn.range p hp).1,(hn.range p hp).2.le⟩
  · push_cast
    exact fun p hp hlo hhi => hf p hp hlo.le hhi

end Ready

/-- Supply the input to the early length iteration in §A.6. -/
theorem WaveNets.earlyRaising (hn : WaveNets W) (ha : LargeApprox W c)
    (hθ : Ladder.Theta) (hc : 0 < c) (hc' : c < 1) : Ladder.EarlyRaising W c := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp hθ.count
  filter_upwards [hn.raised ha 0,ready_eventually hc hc',
    scale_tendsto.eventually_ge_atTop M] with H h hr hH
  intro Z hz _ _ _ k P _ hP hf hl hu hfit _ _
  have hB : M ≤ (2:ℝ)^k := by
    have hl' : (H:ℝ)^(1/20:ℝ) ≤ log ((↑(2^k:ℕ)):ℝ) := by push_cast; exact hl
    have hm := hH.trans (hr.log_lower hl')
    push_cast at hm
    exact hm.trans (Real.log_le_self (by positivity))
  have hg := hr.dyadic (zero_lt_one.trans hz) hP hf hl hu hfit (hM _ hB)
  intros r K a
  have hrise := @h (2^k) P Z _ hg 0 le_rfl r K a
  simpa only [pow_zero,mul_one,one_mul,zero_add,pow_one,Nat.cast_pow,Nat.cast_ofNat,
    mul_comm Z,mul_comm H] using hrise

end ArrayChowla.Raise
end
end

-- Chowla.Raising.Late
/-! # The ascent at the terminal prime ranges

For each even lower endpoint in the fixed first range, the chosen primes
fill the strip of width δ^10/32. We apply the same count and ascent as
at the earlier dyadic endpoints. The actual radius increment is charged
at the full width δ^10.
-/

noncomputable section
noncomputable section
open Filter
open Real (exp log)

namespace ArrayChowla.Raise

open Levels
open Ladder (threshold z height R make narrow FixedBands)

variable {W : Waves} {a A D b c X Z δ : ℝ} {H i : ℕ}

/-- The loss of a factor 32 in the width is absorbed by the cost. -/
theorem Ready.final_width (h : Ready H δ) : exp (-z δ) ≤ δ^10/32 := by
  have hp := h.small.pos
  have hw : 32 ≤ (1/δ)^90 :=
    (show 32 ≤ 1/δ by linarith [h.small.inv_large]).trans
      (le_self_pow₀ h.small.inv_one (by decide : 90 ≠ 0))
  have hl : 32*(1/δ)^10 ≤ exp (z δ) := by
    calc
      _ ≤ (1/δ)^90 * (1/δ)^10 := mul_le_mul_of_nonneg_right hw (by positivity)
      _ = z δ := by rw [← pow_add]; rfl
      _ ≤ _ := by linarith [Real.add_one_le_exp (z δ)]
  rw [one_div,inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity)] at hl
  rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos _) (by norm_num),one_mul,mul_comm]
  exact hl

/-- Compare log-endpoints of the final bands with the base length. -/
theorem final_range (ha : 0 < a) (hr : 2 ≤ R X) (hra : 2 / a^20 ≤ R X)
    (hh : H ≤ height X) (hh' : height X < 2*H) :
    (H:ℝ)^(1/20:ℝ) ≤ a * R X ∧ R X / 3 ≤ (H:ℝ)^(1/10:ℝ) := by
  have hp : 1 ≤ R X := by linarith
  have hrp : 0 < R X := by linarith
  have hr₁ : 2 ≤ a^20 * (R X)^8 := by
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity)).mp (hra.trans (le_self_pow₀ hp (by decide : 8 ≠ 0)))
  have hH : (H:ℝ) ≤ (a * R X)^20 := by
    calc
      _ ≤ 2 * (R X)^12 := (Nat.cast_le.mpr hh).trans (Ladder.height_upper hp)
      _ ≤ a^20 * (R X)^8 * (R X)^12 := mul_le_mul_of_nonneg_right hr₁ (by positivity)
      _ = _ := by ring
  have hh₂ : (height X:ℝ) < 2*H := by exact_mod_cast hh'
  have ht : (R X)^10 ≤ (H:ℝ) := by
    have h₁ : 2 ≤ (R X)^2 := hr.trans (le_self_pow₀ hp (by decide))
    have h₂ : 2*(R X)^10 ≤ (height X:ℝ) := by
      calc
        _ ≤ (R X)^2*(R X)^10 := mul_le_mul_of_nonneg_right h₁ (by positivity)
        _ = (R X)^12 := by ring
        _ ≤ _ := Nat.le_ceil _
    linarith
  constructor
  · refine (Real.rpow_le_rpow (Nat.cast_nonneg _) hH (by norm_num : (0:ℝ) ≤ 1/20)).trans ?_
    rw [← Real.rpow_natCast_mul (by positivity)]
    norm_num
  · have hl := Real.rpow_le_rpow (by positivity) ht (by norm_num : (0:ℝ) ≤ 1/10)
    rw [← Real.rpow_natCast_mul hrp.le] at hl
    norm_num at hl
    linarith

/-- The entire final range also lies below sqrt(log Z). -/
theorem final_fit (hx : 1 < X) (hz : 2*X ≤ Z) (hi : 0 < i)
    (hr : 0 < R X) (hle : log i ≤ R X / 3) : (i:ℝ) ≤ Real.sqrt (log Z) := by
  have hXZ : X ≤ Z := by linarith
  have hlog := Real.log_pos (hx.trans_le hXZ)
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_sqrt hlog.le]
  have hR : R X ≤ log (log Z) :=
    Real.log_le_log (Real.log_pos hx) (Real.log_le_log (zero_lt_one.trans hx) hXZ)
  linarith

theorem Ready.final_band (h : Ready H δ)
    (hx : 1 < X) (hz : 2*X ≤ Z) (hl : (H:ℝ)^(1/20:ℝ) ≤ a*R X)
    (hu : R X / 3 ≤ (H:ℝ)^(1/10:ℝ))
    (d : FixedBands X b a A D (δ^10)) (hi : i ∈ (make a A D (R X) (δ^10)).s) :
    Large H i (narrow (δ^10) i) Z (δ^10) (z δ) := by
  obtain ⟨hl',hu'⟩ := d.edge_bounds hi
  obtain ⟨he,hg⟩ := d.edge_even hi
  have hip : 0 < i := by omega
  have hcount : Ladder.CountAt (i:ℝ) := by
    obtain ⟨k,hk,hk'⟩ := Finset.mem_biUnion.mp hi
    exact d.first.count k hk i ((d.first.grid k hk).inside hk').1
  have hsub : δ^10/32 ≤ δ^10 := by linarith [show 0 ≤ δ^10 by positivity]
  have hfit := final_fit hx hz hip d.pos hu'
  refine h.of_band (by linarith) hip he (hl.trans hl') (hu'.trans hu)
    hfit h.final_width hsub d.small hcount (Ladder.strip_prime _ _) ?_ ?_
  · intro p hp
    obtain ⟨_,h₁,h₂⟩ := (Ladder.mem_strip (hsub.trans d.small)).mp hp
    exact ⟨h₁,h₂.le.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hsub) (Nat.cast_nonneg _))⟩
  · intro p hp h₁ h₂
    exact (Ladder.mem_strip (hsub.trans d.small)).mpr ⟨hp,h₁.le,h₂⟩

/-- The raising component of the two last estimates for the fixed bands. -/
theorem WaveNets.lateRaising (hn : WaveNets W) (ha : LargeApprox W c)
    (hc : 0 < c) (hc' : c < 1) (ha₀ : 0 < a) (J : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∀ H : ℕ, H ≤ height X → height X < 2*H →
    ∀ Z : ℝ, 2*X ≤ Z → FixedBands X b a A D ((threshold c H)^10) →
    ∀ i ∈ (make a A D (R X) ((threshold c H)^10)).s,
      ∀ j : ℕ, j+1 < J →
      Ladder.Raised W (narrow ((threshold c H)^10) i) (Z*(i:ℝ)^j) (Z*(i:ℝ)^(j+1))
        (H*i^j) (H*i^(j+1)) ((threshold c H)^10) (z (threshold c H)) := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp ((hn.raised ha J).and (ready_eventually hc hc'))
  filter_upwards [Ladder.height_tendsto.eventually_ge_atTop (2*M),
    Ladder.R_tendsto.eventually_ge_atTop (2/a^20),eventually_gt_atTop 1] with X hX hr hx
  intro H hh hh' Z hz d i hi j hj
  obtain ⟨hrise,h⟩ := hM H (by omega)
  obtain ⟨hl,hu⟩ := final_range ha₀ (by linarith [d.positive]) hr hh hh'
  have hg := h.final_band hx hz hl hu d hi
  intros r K u
  exact @hrise i _ Z _ hg j (by omega) r K u

end ArrayChowla.Raise
end
end
