import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A062Direct
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A078Terminal
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A084MarkedArithmetic
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A090Subdirect
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A092MarkedGraph

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- Chowla.MarkedGraph.Scales
/- Modified for complex arrays, flexible growth and the prover 4.37.0-rc2 in affine-elliott-lean. See NOTICE. -/
/-! # Scales for the terminal graph -/

noncomputable section
open Finset
open scoped ComplexConjugate
noncomputable section
open Filter
open scoped Topology
namespace ArrayChowla.Terminal

open Levels Ladder Law MarkedGraph Real


variable {a b B C : ℝ} {j : ℕ} {D : Scene}


theorem Scene.Window.Q_two (w : D.Window a b B C) : 2 ≤ (D.Q:ℝ) := by
  exact_mod_cast w.posQ

theorem Scene.Window.Q_pos (w : D.Window a b B C) : 0 < (D.Q:ℝ) := by linarith [w.Q_two]

theorem Scene.Window.long (w : D.Window a b B C) : (D.Q:ℝ)^20 ≤ D.h := by
  exact_mod_cast w.length

theorem Scene.Window.h_pos (w : D.Window a b B C) : 0 < D.h :=
  (pow_pos (zero_lt_two.trans_le w.posQ) 20).trans_le w.length

theorem Scene.Window.Qh (w : D.Window a b B C) : (D.Q:ℝ) ≤ D.h :=
  (le_self_pow₀ (show 1 ≤ (D.Q:ℝ) by linarith only [w.Q_two])
    (by decide : 20 ≠ 0)).trans w.long

theorem scene_long :
    ∀ᶠ D in scenes a b B C j, (D.Q:ℝ)^20 ≤ D.h :=
  window.mono fun _ hw => hw.1.long

/-- The terminal height dominates every fixed power of the length,
even when the upper exponent C depends on the number of slots. -/
theorem height_power (K : ℕ) :
    ∀ᶠ D in scenes a b B C j, (D.h:ℝ)^K ≤ D.Y := by
  have ht := (Real.tendsto_exp_div_pow_atTop 2).comp
    (rad_tendsto (a:=a) (b:=b) (B:=B) (C:=C) (j:=j))
  filter_upwards [window, ht.eventually_ge_atTop (100+((K:ℝ)+1)*C)] with D hw hl
  have w := hw.1
  have hR := w.scale
  change 100+((K:ℝ)+1)*C ≤ exp (R D.x) / (R D.x)^2 at hl
  rw [le_div_iff₀ (pow_pos (zero_lt_one.trans_le hR) 2),
    show exp (R D.x) = log D.x from Real.exp_log (Real.log_pos w.large)] at hl
  have hh : 0 < (D.h:ℝ) := Nat.cast_pos.mpr w.h_pos
  apply (le_div_iff₀ (show 0 < 100*(D.h:ℝ) by positivity)).mpr
  refine le_trans ?_ (Nat.le_ceil D.x)
  apply (Real.log_le_log_iff (by positivity) (zero_lt_one.trans w.large)).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_mul (by norm_num) hh.ne']
  linarith only [one_le_pow₀ hR (n:=2),hl,Real.log_le_self (show 0 ≤ (100:ℝ) by norm_num),
    mul_le_mul_of_nonneg_left w.upper (show 0 ≤ (K:ℝ)+1 by positivity)]

theorem rate_lt_Q (hb : 0 < b) (l : ℕ) :
    ∀ᶠ D in scenes a b B C j, boost D.x l < D.Q := by
  filter_upwards [window,large_x.eventually (boost_lt_exp l hb)] with D hw hl
  exact hl.trans_le ((Real.exp_le_exp.mpr hw.1.lowerQ).trans_eq
    (Real.exp_log hw.1.Q_pos))

theorem rate_pow_Q (hb : 0 < b) (l K : ℕ) :
    ∀ᶠ D in scenes a b B C j, (boost D.x l)^K ≤ D.Q := by
  filter_upwards [rate_lt_Q hb (l+1), tempo_tendsto.eventually_ge_atTop (K:ℝ)]
    with D hl hk
  exact (boost_nat_pow hk ((Nat.cast_nonneg _).trans hk) l).trans hl.le

theorem scene_scale :
    ∀ᶠ D in scenes a b B C j, MarkedGraph.Scale D.X D.h D.Q := by
  filter_upwards [window,height_power 1] with D hw hy
  have w := hw.1
  rw [pow_one] at hy
  have hq : 1 ≤ (D.Q:ℝ) := by linarith only [w.Q_two]
  refine ⟨w.h_pos,hq,?_,w.Qh.trans hy⟩
  have hh : 8 ≤ (D.Q:ℝ)^19 :=
    le_trans (by norm_num : (8:ℝ) ≤ 2^19) (pow_le_pow_left₀ (by norm_num) w.Q_two _)
  exact (mul_le_mul_of_nonneg_right hh w.Q_pos.le).trans ((pow_succ _ 19).symm.le.trans w.long)

end ArrayChowla.Terminal
end
end

-- Chowla.MarkedGraph.PrimeRange
/- Modified for complex arrays, flexible growth and the prover 4.37.0-rc2 in affine-elliott-lean. See NOTICE. -/
/-! # Prime counts and inner sliding lengths -/

noncomputable section
open Finset
open scoped ComplexConjugate
noncomputable section
open Filter
open scoped Topology
namespace ArrayChowla.Terminal

open Levels Ladder Law MarkedGraph Real


variable {a b B C : ℝ} {j : ℕ} {D : Scene}


theorem Scene.Window.PQ (w : D.Window a b B C) (hb : 4 ≤ b) :
    2 * D.P ≤ D.Q := by
  have hp : 2 ≤ (D.P:ℝ) := by exact_mod_cast w.posP
  have hpp : 0 < (D.P:ℝ) := by linarith
  have hle : (D.P:ℝ)^2 ≤ D.Q := by
    apply (Real.log_le_log_iff (by positivity) w.Q_pos).mp
    rw [Real.log_pow]
    push_cast
    linarith only [w.upperP,w.lowerQ,mul_le_mul_of_nonneg_right hb
      (show 0 ≤ R D.x from zero_le_one.trans w.scale)]
  have hle' : 2*(D.P:ℝ) ≤ D.Q := by nlinarith only [hle,hp]
  exact_mod_cast hle'

theorem Scene.Window.card_bound (w : D.Window a b B C) :
    (D.Q:ℝ) ≤ D.U.card * (R D.x)^5 := by
  have hq := w.Q_pos
  have hr := zero_lt_one.trans_le w.scale
  have hu : 1 / (R D.x)^5 ≤ (D.U.card:ℝ)/D.Q := by
    refine w.massQ.trans ?_
    calc
      _ ≤ ∑ _p ∈ D.U, 1 / (D.Q:ℝ) :=
        sum_le_sum fun p hp => one_div_le_one_div_of_le hq
          (by exact_mod_cast (Law.mem_primes.mp hp).1.1)
      _ = _ := by rw [sum_const,nsmul_eq_mul,one_div,div_eq_mul_inv]
  rw [div_le_div_iff₀ (by positivity) hq,one_mul] at hu
  exact hu

theorem Scene.Window.graph_primes (w : D.Window a b B C) (hb : 4 ≤ b) :
    MarkedGraph.Primes D.S D.U D.Q := by
  have hc : 0 < (D.U.card:ℝ) * (R D.x)^5 := w.Q_pos.trans_le w.card_bound
  have hr := zero_lt_one.trans_le w.scale
  refine ⟨fun p hp => (Law.mem_primes.mp (w.primes hp)).2,
    fun p hp => (Law.mem_primes.mp hp).2, disjoint_left.mpr ?_, ?_, ?_⟩
  · intro p hp hq
    exact ((Law.mem_primes.mp (w.primes hp)).1.2.not_ge)
      ((w.PQ hb).trans (Law.mem_primes.mp hq).1.1)
  · intro p hp
    obtain ⟨⟨hl,hu⟩,_⟩ := Law.mem_primes.mp hp
    exact ⟨by exact_mod_cast hl,by exact_mod_cast hu.le⟩
  · exact Finset.card_pos.mp (Nat.cast_pos.mp (pos_of_mul_pos_left hc (by positivity)))

theorem Scene.Window.step_ge (w : D.Window a b B C) (hb : 4 ≤ b) :
    (D.P:ℝ) ≤ step D.h D.Q := by
  have hPQ := w.PQ hb
  have hPQ' : (D.P:ℝ) ≤ D.Q := by exact_mod_cast (show D.P ≤ D.Q by omega)
  suffices D.Q ≤ step D.h D.Q by exact_mod_cast (show D.P ≤ step D.h D.Q by omega)
  apply Nat.le_floor
  apply (le_div_iff₀ (by have := w.Q_pos; positivity)).mpr
  have ht : 8 ≤ (D.Q:ℝ)^18 :=
    le_trans (by norm_num : (8:ℝ) ≤ 2^18) (pow_le_pow_left₀ (by norm_num) w.Q_two _)
  calc
    _ = 8 * (D.Q:ℝ)^2 := by ring
    _ ≤ (D.Q:ℝ)^18 * (D.Q:ℝ)^2 := mul_le_mul_of_nonneg_right ht (sq_nonneg _)
    _ = (D.Q:ℝ)^20 := by ring
    _ ≤ _ := w.long

theorem scene_step : ∀ᶠ D in scenes a b B C j, (step D.h D.Q:ℝ) ≤ exp (log D.h) := by
  filter_upwards [window,scene_scale] with D hw hs
  rw [Real.exp_log (Nat.cast_pos.mpr hw.1.h_pos)]
  exact (le_mul_of_one_le_right (Nat.cast_nonneg _) (show 1 ≤ 8*(D.Q:ℝ) by
    linarith only [hw.1.Q_two])).trans hs.step_le

theorem rate_pow_card (hb : 0 < b) (l K : ℕ) :
    ∀ᶠ D in scenes a b B C j, (boost D.x l)^K ≤ D.U.card := by
  filter_upwards [window,rate_pow_Q hb (max l 1) (K+5),
    tempo_tendsto.eventually_ge_atTop 1] with D hw hq hr
  have hp := zero_lt_one.trans_le hw.1.scale
  have h₁ := boost_mono hr (le_max_left l 1)
  have h₂ := boost_mono hr (le_max_right l 1)
  have h₂ := (boost_first hp).trans h₂
  refine le_of_mul_le_mul_right (le_trans ?_ (hq.trans hw.1.card_bound)) (by positivity)
  rw [pow_add]
  exact mul_le_mul (pow_le_pow_left₀ (boost_pos ..).le h₁ _) (pow_le_pow_left₀ hp.le h₂ _)
    (by positivity) (pow_nonneg (boost_pos ..).le _)
end ArrayChowla.Terminal
end
end

-- Chowla.MarkedGraph.Density
/- Modified for complex arrays, flexible growth and the prover 4.37.0-rc2 in affine-elliott-lean. See NOTICE. -/
/-! # Thresholds for a graph on many large blocks -/

noncomputable section
open Finset
open scoped ComplexConjugate
noncomputable section
open Filter
open scoped Topology
namespace ArrayChowla.Terminal

open Levels Ladder Law MarkedGraph Real


variable {a b B C : ℝ} {j : ℕ} {D : Scene}


open ArrayChowla.Lift

private theorem graph_numbers {T V U p : ℝ} (ht : 6400000 ≤ T) (hv : T^5 ≤ V)
    (hu : T^5 ≤ U) (hp : T^5 ≤ exp (p/16)) :
    128 * (5*exp (-p/16)) ≤ (1 / T * (1 / T) / 100)^2 ∧
    4 ≤ (1 / T * (1 / T) / 100)^2 * U ∧
    1 / V ≤ (1 / T * (1 / T) / 100)^2 / 4 := by
  have ht' : 0 < T := by linarith
  have hv' : 0 < V := (pow_pos ht' 5).trans_le hv
  have hu' := mul_le_mul_of_nonneg_right ht (show 0 ≤ T^4 by positivity)
  have h₀ : 0 ≤ T^4 := by positivity
  rw [neg_div,Real.exp_neg]
  refine ⟨?_,?_,?_⟩
  · field_simp
    linarith only [hu',hp]
  · field_simp
    linarith only [hu',hu,h₀]
  · field_simp
    linarith only [hu',hv,h₀]

theorem scene_thresholds (hb : 0 < b) (k l : ℕ) (hk : 1 ≤ k) (hl : k+3 ≤ l) :
    ∀ᶠ D in scenes a b B C j,
      128 * (5*exp (-(tempo D.x)^l/16)) ≤
        (1/boost D.x k * (1/boost D.x k) / 100)^2 ∧
      4 ≤ (1/boost D.x k * (1/boost D.x k) / 100)^2 * D.U.card ∧
      1 / boost D.x (k+2) ≤ (1/boost D.x k * (1/boost D.x k) / 100)^2 / 4 := by
  filter_upwards [rate_pow_card hb k 5, (boost_tendsto (k:=k) hk).eventually_ge_atTop 6400000,
    tempo_tendsto.eventually_ge_atTop 80] with D hu ht hr
  have hr' : 1 ≤ tempo D.x := by linarith
  apply graph_numbers ht _ hu
  · rw [boost,← Real.exp_nat_mul,Real.exp_le_exp]
    push_cast
    have ht' := pow_le_pow_right₀ hr' (show k+1 ≤ l by omega)
    rw [pow_succ] at ht'
    linarith only [ht',mul_le_mul_of_nonneg_left hr (show 0 ≤ (tempo D.x)^k by
      exact pow_nonneg (zero_le_one.trans hr') _)]
  · exact (boost_nat_pow (by norm_num; linarith) (zero_le_one.trans hr') k).trans
      (boost_mono hr' (by omega))

theorem graph_mono {ι : Type*} [Fintype ι] {E : Edges ι} {z : ι → ℕ}
    {f : ι → Word} {δ δ' : ℝ} (h : Graph E z f D.U D.X D.h D.Q δ)
    (hle : δ' ≤ δ) : Graph E z f D.U D.X D.h D.Q δ' := by
  refine ⟨h.positions,h.balanced,?_,h.off,?_⟩
  · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle
      (show 0 ≤ MarkedGraph.height D.X D.h by
        unfold MarkedGraph.height MarkedGraph.position
        positivity)) (sq_nonneg _)).trans h.dense
  · intro i l p q he
    exact (mul_le_mul_of_nonneg_right hle (show 0 ≤ MarkedGraph.width D.h D.Q by
      unfold MarkedGraph.width
      positivity)).trans (h.large he)

end ArrayChowla.Terminal
end
end

-- Chowla.MarkedGraph.Rates
/- Modified for complex arrays, flexible growth and the prover 4.37.0-rc2 in affine-elliott-lean. See NOTICE. -/
/-! # Rescaling the threshold on each terminal edge -/

noncomputable section
open Finset
open scoped ComplexConjugate
noncomputable section
open Filter
open scoped Topology
namespace ArrayChowla.Terminal

open Levels Ladder Law MarkedGraph Real


variable {a b B C : ℝ} {j : ℕ} {D : Scene}


theorem rate_width (hb : 0 < b) (k : ℕ) :
    ∀ᶠ D in scenes a b B C j, boost D.x k ≤ MarkedGraph.width D.h D.Q := by
  filter_upwards [window, rate_lt_Q hb k] with D hw ht
  have hq := hw.1.Q_pos
  refine (le_div_iff₀ hq).mpr ?_
  exact (mul_le_mul_of_nonneg_right ht.le hq.le).trans
    ((sq (D.Q:ℝ)).symm.le.trans
      ((pow_le_pow_right₀ (by linarith only [hw.1.Q_two] : 1 ≤ (D.Q:ℝ))
        (by decide : 2 ≤ 20)).trans hw.1.long))

/-- The cofactor width dominates all of the comparison losses. -/
theorem comparison_budget (hb : 0 < b) (A k : ℕ) (hk : 1 ≤ k) :
    ∀ᶠ D in scenes a b B C j,
      2 ≤ log (boost D.x k) ∧ exp (-log (boost D.x k)) ≤ 1/boost D.x k ∧
      exp ((log (boost D.x k)+A)^A) ≤ MarkedGraph.width D.h D.Q ∧
      (log (boost D.x k)+A)^A ≤ log (boost D.x ((k+1)*A)) := by
  filter_upwards [tempo_tendsto.eventually_ge_atTop 2, large_x.eventually (boost_comp k A),
    rate_width hb ((k+1)*A)] with D hr hc hw
  refine ⟨?_,?_,?_,hc⟩
  · rw [boost,Real.log_exp]
    exact hr.trans (le_self_pow₀ (by linarith only [hr]) (by omega))
  · rw [Real.exp_neg,Real.exp_log (boost_pos ..),one_div]
  · exact (Real.exp_le_exp.mpr hc).trans ((Real.exp_log (boost_pos ..)).le.trans hw)

end ArrayChowla.Terminal
end
end

-- Chowla.Terminal.Bands
/- Modified for complex arrays, flexible growth and the prover 4.37.0-rc2 in affine-elliott-lean. See NOTICE. -/
/-! # Prime counts and interval scales in the terminal comparison -/

noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
open scoped Classical ComplexConjugate BigOperators
namespace ArrayChowla.Terminal
open Levels Levels.Harmonic Ladder Law MarkedGraph


open Real

variable {a b B C : ℝ} {j : ℕ} {D : Scene}

theorem Scene.dyadic (D : Scene) : D.U = PrimeTwist.dyadicPrimes D.Q := by
  unfold Scene.U Law.primes PrimeTwist.dyadicPrimes
  rw [← Nat.cast_ofNat (R:=ℝ) (n:=2), ← Nat.cast_mul,Nat.ceil_natCast,Nat.ceil_natCast]

theorem Q_tendsto (hb : 0 < b) :
    Tendsto (fun D => (D.Q:ℝ)) (scenes a b B C j) atTop :=
  tendsto_atTop_mono' _ ((rate_lt_Q hb 1).mono fun _ h => h.le) (rate_tendsto one_pos)

theorem Q_power (K : ℕ) :
    ∀ᶠ D in scenes a b B C j, (D.Q:ℝ)^K ≤ D.Y := by
  filter_upwards [window,height_power K] with D hw hh
  exact (pow_le_pow_left₀ (by positivity) hw.1.Qh _).trans hh

theorem Y_tendsto (hb : 0 < b) : Tendsto Scene.Y (scenes a b B C j) atTop :=
  tendsto_atTop_mono' _ ((Q_power 1).mono fun _ h => by simpa using h) (Q_tendsto hb)


theorem Q_five_rate (hb : 0 < b) (k : ℕ) :
    ∀ᶠ D in scenes a b B C j, (D.Q:ℝ)^5 * boost D.x k ≤ D.h := by
  filter_upwards [window,rate_lt_Q hb k] with D hw h
  refine (mul_le_mul_of_nonneg_left h.le (by positivity : 0 ≤ (D.Q:ℝ)^5)).trans ?_
  rw [← pow_succ]
  exact (pow_le_pow_right₀ (by linarith [hw.1.Q_two]) (by decide : 5+1 ≤ 20)).trans
    hw.1.long


theorem Scene.Window.Y_le (hw : D.Window a b B C) : D.Y ≤ D.x := by
  have hh : 1 ≤ (D.h:ℝ) := Nat.one_le_cast.mpr hw.h_pos
  have hx := hw.large
  have h₁ : (D.X:ℝ) ≤ 2*D.x := by
    unfold Scene.X
    linarith [Nat.ceil_lt_add_one (show 0 ≤ D.x by linarith)]
  apply (div_le_iff₀ (show 0 < (100:ℝ)*D.h by linarith)).mpr
  exact h₁.trans (by nlinarith)

theorem logY_power_Q (K : ℕ) (hb : (K : ℝ) ≤ b) :
    ∀ᶠ D in scenes a b B C j, (log D.Y)^K ≤ D.Q := by
  filter_upwards [window,scene_scale] with D hw hs
  have h₁ : 0 ≤ log D.Y := log_nonneg (hs.one.trans hs.small)
  have h₂ : log D.Y ≤ log D.x := log_le_log hs.ypos hw.1.Y_le
  refine (pow_le_pow_left₀ h₁ h₂ K).trans ?_
  rw [← Real.exp_log (Real.log_pos hw.1.large),← Real.exp_nat_mul,
    ← Real.exp_log hw.1.Q_pos]
  exact exp_le_exp.mpr ((mul_le_mul_of_nonneg_right hb
    (zero_le_one.trans hw.1.scale)).trans hw.1.lowerQ)


theorem rate_card (hb : 0 < b) (k : ℕ) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ D in scenes a b B C j, boost D.x k ≤ (D.U.card:ℝ)^t := by
  obtain ⟨K,hK⟩ := exists_nat_gt (1/t)
  filter_upwards [window,rate_pow_card hb k K] with D hw hk
  calc
    _ = boost D.x k ^ (1:ℝ) := (Real.rpow_one _).symm
    _ ≤ boost D.x k ^ ((K:ℝ) * t) :=
      rpow_le_rpow_of_exponent_le (boost_ge_one hw.1.scale k) ((div_lt_iff₀ ht).mp hK).le
    _ = (boost D.x k ^ K)^t := by rw [Real.rpow_mul (boost_pos ..).le,Real.rpow_natCast]
    _ ≤ _ := Real.rpow_le_rpow (pow_nonneg (boost_pos ..).le _) hk ht.le

end ArrayChowla.Terminal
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

namespace ArrayChowla.Abelian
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

end ArrayChowla.Abelian
end
end

-- Chowla.MarkedArithmetic.SceneRange
noncomputable section
noncomputable section
open Finset
namespace ArrayChowla.MarkedArithmetic

open Real Filter
open ArrayChowla.Terminal ArrayChowla.Ladder ArrayChowla.MarkedGraph

variable {a b B C : ℝ} {D : Scene} {i j n : ℕ}

lemma SceneBounds.ranges (h : SceneBounds D j) (hi : i ≤ j+1)
    (hn : exp (exp (7*log (R D.x))) ≤ n)
    {N : ℝ} (hn₀ : 1 ≤ N) (hn₁ : N ≤ 2*D.Q) :
    Range i n D.P 2 ((R D.x)^5) N (log D.h) (log (R D.x)) := by
  have hr : 0 < R D.x := zero_lt_one.trans_le h.rad
  have hp : 1 ≤ (D.P:ℝ) := h.inner.ppos
  have hpq : (D.P:ℝ) ≤ D.Q := Nat.cast_le.mpr h.order
  have hh : 1 ≤ (D.h:ℝ) := hp.trans (hpq.trans (Nat.cast_le.mpr h.width))
  have hi' : (i:ℝ) ≤ (j:ℝ)+1 := by exact_mod_cast hi
  refine ⟨h.large,?_,hp,?_,by norm_num,le_rfl,h.inner.hpos,?_,hn₀,hn₁.trans h.capQ,
    log_nonneg hh,?_,hn⟩
  · linarith only [hi',h.slots,h.large]
  · exact (show (D.P:ℝ) ≤ 2*D.Q by linarith only [hp,hpq]).trans h.capQ
  · have he : (R D.x)^5 = exp (5*log (R D.x)) := by
      rw [show (5:ℝ)=↑(5:ℕ) by norm_num,exp_nat_mul,exp_log hr]
    rw [he]
    exact exp_le_exp.mpr (by linarith only [h.large])
  · exact (log_le_iff_le_exp (zero_lt_one.trans_le hh)).mpr h.capH

lemma SceneBounds.cofactor (h : SceneBounds D j) :
    Range j (length D.X D.Q) D.P 2 ((R D.x)^5) (2*D.P) (log D.h) (log (R D.x)) := by
  have hp := h.inner.ppos
  have hpq : (D.P:ℝ) ≤ D.Q := Nat.cast_le.mpr h.order
  apply h.ranges (by omega) _ (by linarith only [hp]) (by linarith only [hpq])
  have hq : 0 < (D.Q:ℝ) := by linarith only [hp,hpq]
  apply le_trans _ (Nat.le_ceil _)
  rw [le_div_iff₀ hq]
  exact h.volume.trans (by linarith only [Nat.cast_nonneg D.X (α:=ℝ)])

lemma SceneBounds.joint (h : SceneBounds D j) :
    Range (j+1) D.X D.P 2 ((R D.x)^5) (2*D.Q) (log D.h) (log (R D.x)) := by
  have hq := h.inner.ppos.trans (Nat.cast_le.mpr h.order)
  apply h.ranges le_rfl _ (by linarith only [hq]) le_rfl
  exact (le_mul_of_one_le_right (exp_pos _).le hq).trans h.volume

theorem scene_nu (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C) (j : ℕ) :
    ∀ᶠ D in scenes a b B C j, BandBounds D.S D.P D.P ((R D.x)^5) ∧
      exp (exp (log (R D.x))/log (R D.x)) ≤ D.P ∧
      Range j (length D.X D.Q) D.P 2 ((R D.x)^5) (2*D.P) (log D.h) (log (R D.x)) := by
  filter_upwards [scene_bounds ha hb hB hC j] with D h
  exact ⟨h.inner,h.psave,h.cofactor⟩

end ArrayChowla.MarkedArithmetic
end
end

-- Chowla.MarkedGraph.Scene
/- Modified for complex arrays, flexible growth and the prover 4.37.0-rc2 in affine-elliott-lean. See NOTICE. -/
/-! # Scene-level graph extraction -/

noncomputable section
open Finset
open scoped ComplexConjugate
noncomputable section
open Filter
open scoped Topology
namespace ArrayChowla.Terminal

open Levels Ladder Law MarkedGraph Real


variable {a b B C : ℝ} {j : ℕ} {D : Scene}


open MarkedArithmetic

lemma tests_tempo (W C k : ℕ) (hW : 1 ≤ W) (hC : 2 ≤ C) (hk : 3 ≤ k) :
    ∀ᶠ x : ℝ in atTop, Tests W C ((tempo x)^k) ((tempo x)^k) (log (R x)) := by
  filter_upwards [tendsto_log_R.eventually (tests_pow W C k hW hC hk),
    tempo_large.eventually_ge_atTop ((2:ℝ)^(16*C)), Pace.slow (k*(16*C)+1),
    tempo_large.eventually_ge_atTop (C:ℝ), R_tendsto.eventually_ge_atTop 1]
    with x ht ht₂ hx hc hr
  have hc₁ : 1 ≤ (C:ℝ) := by exact_mod_cast (by omega : 1 ≤ C)
  have hc₀ := zero_lt_one.trans_le hc₁
  have ht₁ := hc₁.trans hc
  have hp := one_le_pow₀ ht₁ (n:=k)
  have h₁ : (tempo x ^ k + (C:ℝ))^(16*C) ≤ R x := by
    calc
      _ ≤ (2*tempo x^k)^(16*C) := pow_le_pow_left₀ (by positivity)
        (by linarith only [hc, le_self_pow₀ ht₁ (by omega : k ≠ 0)]) _
      _ = (2:ℝ)^(16*C) * tempo x^(k*(16*C)) := by rw [mul_pow,← pow_mul]
      _ ≤ _ := by
        rw [mul_comm]
        apply le_trans _ hx.le
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_left ht₂ (by positivity)
  have hr₀ := Real.log_nonneg hr
  have hm : tempo x^k + (C:ℝ) ≤ exp (log (R x)/(16*C)) := by
    apply (log_le_iff_le_exp (by positivity)).mp
    rw [le_div_iff₀ (by positivity)]
    have hv := Real.log_le_log (by positivity) h₁
    rw [log_pow,Nat.cast_mul,Nat.cast_ofNat,mul_comm] at hv
    exact hv
  refine ⟨ht.large,hC,hW,ht.logBound.trans (pow_le_pow_left₀ hr₀ (Pace.major x) k),
    hm,?_,by positivity,ht.size⟩
  exact (le_add_of_nonneg_right hc₀.le).trans (hm.trans (exp_le_exp.mpr
    (div_le_div_of_nonneg_left hr₀ (by norm_num) (by linarith only [hc₁]))))


/-- Only the primes in the outer band must act on the signal for
extraction of the graph. The factors can be removed once the pair
sums are inside absolute values. -/
theorem scene_acts : ∀ᶠ D in scenes a b B C j, @Acts _ D.sig D.U := by
  let A := ⌈B+1⌉₊
  filter_upwards [window,large_spot.eventually (tests_eventually A)] with D hw ht
  let _ : Signal 0 := D.sig
  intro p hp
  obtain ⟨⟨_,hu⟩,hp'⟩ := mem_primes.mp hp
  apply ht.acts p hp'
  have hq : 0 < (D.Q:ℝ) := by exact_mod_cast (show 0 < D.Q by have := hw.1.posQ; omega)
  have hp₀ := hp'.pos
  have hl := log_le_log (by positivity : 0 < (p:ℝ)) (show (p:ℝ) ≤ 2*D.Q by exact_mod_cast hu.le)
  rw [log_mul (by norm_num) hq.ne'] at hl
  have hA : B+1 ≤ (A:ℝ) := Nat.le_ceil _
  linarith [hw.1.upperQ,hw.1.scale,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),
    mul_le_mul_of_nonneg_right hA (by linarith [hw.1.scale] : 0 ≤ R D.x)]

/-- Apply arithmetic replacement and cofactor extraction to exactly the
blocks supplied by the caller. No thinning of the vertices is needed. -/
theorem graph (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C)
    (j d c k l : ℕ) (hd : 1 ≤ d) (hk : 1 ≤ k) (hl : k+3 ≤ l) :
    ∀ᶠ D in scenes a b B C j, ∀ (V : Finset ℕ) (f : V → Word),
      Blocks D.X D.h (fun i : V => i.val) → D.Y ≤ boost D.x k * V.card →
      (∀ i : V, D.Large (boost D.x k) i.val (f i)) →
      PairTests D.U d c (step D.h D.Q) ((tempo D.x)^l) ((tempo D.x)^l) f →
        ∃ E, Graph E (fun i : V => i.val) f D.U D.X D.h D.Q (1 / boost D.x (k+2)) := by
  obtain ⟨A,hA,huniform⟩ := uniform_nu d hd c
  have ht := tests_tempo (2^(d+1)) A l (Nat.one_le_two_pow) hA (by omega)
  have hb' : 4 ≤ b := by linarith only [hb]
  filter_upwards [window, scene_acts, scene_scale, scene_step, scene_nu ha hb hB hC j,
    large_x.eventually ht,
    scene_thresholds (show 0<b by linarith only [hb]) k l hk hl] with D hw act hs he hm ht hnum
  let _ : Signal 0 := D.sig
  intro V f hv hy hlarge hp
  have hr := boost_pos D.x k
  have hy' : 1 / boost D.x k * D.Y ≤ (Fintype.card V:ℝ) := by
    rw [Fintype.card_coe,div_mul_eq_mul_div,one_mul,div_le_iff₀ hr,mul_comm]
    exact hy
  have hc (i : V) : 1 / boost D.x k * D.h ≤ D.sizeAt i.val (f i) := by
    rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ hr,mul_comm]
    exact (hlarge i).corr
  have ht' := huniform hm.1 j hm.2.2 ht hm.2.1 (hw.1.step_ge hb') he 0
  rw [← hw.2] at ht'
  obtain ⟨E,hg⟩ := hp.extract act hs hv (hw.1.graph_primes hb')
    (fun i => (hlarge i).support) (fun i => (hlarge i).bounded)
    (by positivity) (by positivity) hy' hc ht' hnum.1 hnum.2.1
  exact ⟨E,graph_mono hg hnum.2.2⟩

/-- Simultaneous witnesses for graph and arithmetic largeness. -/
def Scene.Graphical (D : Scene) (T δ : ℝ) (M : ℕ → Word → Prop) : Prop :=
  ∃ (V : Finset ℕ) (f : V → Word) (E : Lift.Edges V),
    (∀ i : V, M i.val (f i) ∧ D.Large T i.val (f i)) ∧
    Blocks D.X D.h (fun i : V => i.val) ∧ D.Y ≤ T * V.card ∧
    Graph E (fun i : V => i.val) f D.U D.X D.h D.Q δ

theorem Scene.Many.graphical {M : ℕ → Word → Prop} {T δ : ℝ}
    (h : D.Many T M)
    (hg : ∀ (V : Finset ℕ) (f : V → Word), Blocks D.X D.h (fun i : V => i.val) →
      D.Y ≤ T * V.card → (∀ i : V, D.Large T i.val (f i)) →
      (∀ i : V, M i.val (f i)) →
        ∃ E, Graph E (fun i : V => i.val) f D.U D.X D.h D.Q δ) :
    D.Graphical T δ M := by
  obtain ⟨V,hv,hy,hw⟩ := h.data
  choose f hf using fun i : V => hw i.val i.property
  obtain ⟨E,he⟩ := hg V f hv hy (fun i => (hf i).2) (fun i => (hf i).1)
  exact ⟨V,f,E,hf,hv,hy,he⟩

end ArrayChowla.Terminal
end
end

-- Chowla.MarkedGraph.Orbit
/- Modified for complex arrays, flexible growth and the prover 4.37.0-rc2 in affine-elliott-lean. See NOTICE. -/
/-! # The terminal graph for periodically weighted nilsequences -/

noncomputable section
open Finset
open scoped ComplexConjugate
noncomputable section
open Filter
open scoped Topology
namespace ArrayChowla.Terminal

open Levels Ladder Law MarkedGraph Real


variable {a b B C : ℝ} {j : ℕ} {D : Scene}


open OAI.Erdos3 Direct
open scoped TensorProduct


theorem NativeTest.piece {s d h z : ℕ} {G : Geometry s d} {p : ℝ} {f : Word}
    (ht : NativeTest G h p z f) :
    ∃ u, NativeWord s p u ∧ Piece (exp p) u f := by
  obtain ⟨T,ht⟩ := ht
  obtain ⟨l,r,m,_,_,_,hm,hb,ψ,hper,hunit,he⟩ := ht.data
  exact ⟨fun n => T.eval (fun _ => n),⟨d,G,T,ht.complexity,ht.norm,rfl⟩,
    l,r,m,hm,hb,ψ,hper,hunit,he⟩

/-- Uniform bounds for a conjugated product on arbitrary affine inputs. -/
def NativeDetector (s : ℕ) : Prop :=
  ∃ c A : ℕ, 2 ≤ A ∧ ∀ {p q : ℝ}, 2 ≤ p → (p+A)^A ≤ q →
    ∀ {u v : ℤ → ℂ}, NativeWord s p u → NativeWord s p v →
    ∀ a b x : ℕ, CyclicWitness s c q (productWord u v a b x)

theorem intrinsic_graph_of (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C)
    (j s k t : ℕ) (hs : 1 ≤ s) (hk : 1 ≤ k) (hdet : NativeDetector s) :
    ∀ᶠ D in scenes a b B C j, ∀ {d : ℕ} {G : Geometry s d}
      (V : Finset ℕ) (f : V → Word),
      Blocks D.X D.h (fun i : V => i.val) → D.Y ≤ boost D.x k * V.card →
      (∀ i : V, D.Large (boost D.x k) i.val (f i)) →
      (∀ i : V, NativeTest G D.h (log (boost D.x t)) i.val (f i)) →
        ∃ E, Graph E (fun i : V => i.val) f D.U D.X D.h D.Q (1 / boost D.x (k+2)) := by
  obtain ⟨c,A,hA,hword⟩ := hdet
  let l := max (k+3) ((t+2)*A)
  have hA' : 1 ≤ A := by omega
  have hle : t+1 ≤ (t+2)*A := by
    have h₁ := Nat.mul_le_mul_left (t+2) hA'
    omega
  filter_upwards [graph ha hb hB hC j s c k l hs hk (le_max_left _ _),
    tempo_tendsto.eventually_ge_atTop 2, large_x.eventually (boost_comp (t+1) A)]
    with D hgraph hr hc
  intro d G V f hv hy hlarge hmodel
  apply hgraph V f hv hy hlarge
  intro a _ b _ i n x
  have hr' : 1 ≤ tempo D.x := by linarith only [hr]
  have hmon : log (boost D.x t) ≤ log (boost D.x (t+1)) :=
    Real.log_le_log (boost_pos ..) (boost_mono hr' (by omega))
  have hlow : 2 ≤ log (boost D.x (t+1)) := by
    rw [boost,Real.log_exp]
    exact hr.trans (le_self_pow₀ hr' (by omega))
  obtain ⟨u,hu,he⟩ := (hmodel i).piece
  obtain ⟨v,hv',he'⟩ := (hmodel n).piece
  apply he.allowed he'
  · apply hword hlow _ (hu.mono hmon) (hv'.mono hmon)
    apply hc.trans
    rw [boost,Real.log_exp]
    exact pow_le_pow_right₀ hr' (le_max_right _ _)
  · intro m
    rw [productWord,norm_mul,norm_star]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hu.bound _)).trans (hv'.bound _)
  · rw [Real.exp_log (boost_pos ..)]
    exact (boost_nat_pow (by simpa using hr) (zero_le_one.trans hr') t).trans
      (boost_mono hr' (hle.trans (le_max_right _ _)))

end ArrayChowla.Terminal
end
end

-- Chowla.MarkedGraph.Compare
/- Modified for complex arrays, flexible growth and the prover 4.37.0-rc2 in affine-elliott-lean. See NOTICE. -/
/-! # Simultaneous subgroup comparisons on the terminal graph -/

noncomputable section
open Finset
open scoped ComplexConjugate
noncomputable section
open Filter
open scoped Topology
namespace ArrayChowla.Terminal

open Levels Ladder Law MarkedGraph Real


variable {a b B C : ℝ} {j : ℕ} {D : Scene}


open OAI.Erdos3 Direct
open scoped TensorProduct


/-- The same comparison budget works on every edge. It remains valid
after arbitrary edge deletions. -/
def Comparisons {s d : ℕ} {ι : Type*} (D : Scene) (G : Geometry s d)
    (z : ι → ℕ) (T : ι → Nil G) (E : Lift.Edges ι) (l : ℕ) : Prop :=
  ∀ ⦃i n p q⦄, (p,q) ∈ E i n →
    Pair.Compared G D.h (z i) (z n) p q (T i) (T n) (MarkedGraph.width D.h D.Q)
      (log (boost D.x l))

theorem Comparisons.sub {s d l : ℕ} {ι : Type*} {G : Geometry s d}
    {z : ι → ℕ} {T : ι → Nil G} {E E' : Lift.Edges ι}
    (h : Comparisons D G z T E l) (he : E' ≤ E) :
    Comparisons D G z T E' l :=
  fun {i n _ _} h' => h (he i n h')

theorem graph_comparisons (hb : 0 < b) (j s A k : ℕ) (hk : 1 ≤ k)
    (hc : Pair.Comparison s A) :
    ∀ᶠ D in scenes a b B C j, ∀ {d : ℕ} {G : Geometry s d} {ι : Type*} [Fintype ι]
      {z : ι → ℕ} {f : ι → Word} {E : Lift.Edges ι} (T : ι → Nil G) (w : Fin d → ℕ),
      (∀ j, G.model.filtration.layer j = Submodule.span ℚ (G.model.basis '' {i | j ≤ w i})) →
      (∀ i, Native G D.h (log (boost D.x k)) (z i) (f i) (T i)) →
      (∀ i, VerticalTest (T i)) → Graph E z f D.U D.X D.h D.Q (1 / boost D.x k) →
        Comparisons D G z T E ((k+1)*A) := by
  filter_upwards [scene_scale,comparison_budget hb A k hk] with D hs hbudget
  obtain ⟨hl,he,hw,ht⟩ := hbudget
  intro d G ι _ z f E T w hadapt hn hv hg i n p q hed
  have hq := (hg.positions.band q (hg.positions.labels hed).2).1
  have hp := hc w hadapt (hn i) (hn n) (hv i) (hv n) hs.qpos hq hl he hw (hg.large hed)
  exact hp.mono (zero_lt_one.trans_le hs.wide) ht

/-- Combine vertex extraction and the comparison on every retained edge.
The graph threshold and comparison budget are independent of dimension. -/
theorem intrinsic_comparisons_of (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C)
    (j s A k : ℕ) (hs : 1 ≤ s) (hk : 1 ≤ k)
    (hc : Pair.Comparison s A) (hdet : NativeDetector s) :
    ∀ᶠ D in scenes a b B C j, ∀ {d : ℕ} {G : Geometry s d} (V : Finset ℕ)
      (f : V → Word) (T : V → Nil G) (w : Fin d → ℕ),
      (∀ j, G.model.filtration.layer j = Submodule.span ℚ (G.model.basis '' {i | j ≤ w i})) →
      Blocks D.X D.h (fun i : V => i.val) → D.Y ≤ boost D.x k * V.card →
      (∀ i : V, D.Large (boost D.x k) i.val (f i)) →
      (∀ i : V, Native G D.h (log (boost D.x k)) i.val (f i) (T i)) →
      (∀ i, VerticalTest (T i)) →
        ∃ E, Graph E (fun i : V => i.val) f D.U D.X D.h D.Q (1 / boost D.x (k+2)) ∧
          Comparisons D G (fun i : V => i.val) T E ((k+3)*A) := by
  filter_upwards [intrinsic_graph_of ha hb hB hC j s k k hs hk hdet,
    graph_comparisons (show 0 < b by linarith only [hb]) j s A (k+2) (by omega) hc,
    tempo_tendsto.eventually_ge_atTop 1] with D hg ht hr
  intro d G V f T w hadapt hV hy hl hn hv
  obtain ⟨E,hE⟩ := hg (G:=G) V f hV hy hl (fun i => ⟨T i,hn i⟩)
  have hmono := Real.log_le_log (boost_pos D.x k) (boost_mono hr (show k ≤ k+2 by omega))
  exact ⟨E,hE,ht T w hadapt (fun i => (hn i).mono hmono) hv hE⟩

end ArrayChowla.Terminal
end
end

-- Chowla.MarkedGraph.Many
/- Modified for complex arrays, flexible growth and the prover 4.37.0-rc2 in affine-elliott-lean. See NOTICE. -/
/-! # Passing from many vertically nontrivial tests to comparison data -/

noncomputable section
open Finset
open scoped ComplexConjugate
noncomputable section
open Filter
open scoped Topology
namespace ArrayChowla.Terminal

open Levels Ladder Law MarkedGraph Real


variable {a b B C : ℝ} {j : ℕ} {D : Scene}


open Direct


/-- The subgroup comparison is simultaneous for the chosen tests.
Any additional property of the selected observables passes through unchanged. -/
theorem many_comparisons_of (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C)
    (j s A k : ℕ) (hs : 1 ≤ s) (hk : 1 ≤ k)
    (hc : Pair.Comparison s A) (hdet : NativeDetector s) :
    ∀ᶠ D in scenes a b B C j, ∀ {d : ℕ} {G : Geometry s d} (w : Fin d → ℕ),
      (∀ j, G.model.filtration.layer j = Submodule.span ℚ (G.model.basis '' {i | j ≤ w i})) →
      ∀ (P : Nil G → Prop), (∀ T, P T → VerticalTest T) →
      D.Many (boost D.x k)
        (fun u f => ∃ t : Nil G, Native G D.h (log (boost D.x k)) u f t ∧ P t) →
      ∃ (V : Finset ℕ) (f : V → Word) (T : V → Nil G) (E : Lift.Edges V),
        Blocks D.X D.h (fun i : V => i.val) ∧ D.Y ≤ boost D.x k * V.card ∧
        (∀ i : V, D.Large (boost D.x k) i.val (f i)) ∧
        (∀ i : V, Native G D.h (log (boost D.x k)) i.val (f i) (T i)) ∧
        (∀ i, P (T i)) ∧
        Graph E (fun i : V => i.val) f D.U D.X D.h D.Q (1 / boost D.x (k+2)) ∧
        Comparisons D G (fun i : V => i.val) T E ((k+3)*A) := by
  filter_upwards [intrinsic_comparisons_of ha hb hB hC j s A k hs hk hc hdet] with D h
  intro d G w hw P hv hm
  obtain ⟨V,hV,hy,ht⟩ := hm.data
  choose f hf using fun i : V => ht i.val i.property
  choose T hT using fun i => (hf i).1
  have hlarge := fun i => (hf i).2
  have hintrinsic := fun i => (hT i).1
  have hP := fun i => (hT i).2
  obtain ⟨E,hg,he⟩ := h (G:=G) V f T w hw hV hy hlarge hintrinsic (fun i => hv _ (hP i))
  exact ⟨V,f,T,E,hV,hy,hlarge,hintrinsic,hP,hg,he⟩

end ArrayChowla.Terminal
end
end

-- Chowla.MarkedGraph.Abelian
/-! # Abelian terminal graphs -/

noncomputable section
open Finset
open scoped ComplexConjugate
noncomputable section
open Filter
open scoped Topology
namespace ArrayChowla.Terminal
open Levels Ladder Law MarkedGraph Real

variable {a b B C : ℝ} {j : ℕ} {D : Scene}

open Sieve
open Polynomial (natDegree_sub_le eval_sub eval_comp eval_add eval_mul eval_C eval_X)
open scoped Polynomial

private def phase (P : ℝ[X]) (n : ℤ) : ℂ := ePhase (P.eval n)

private theorem polynomial_piece {P : ℝ[X]} {f : Word} {d h z : ℕ} {T : ℝ}
    (hf : Abelian.Test d h z T P f) :
    Piece T (phase P) f := by
  obtain ⟨l,r,m,_,_,_,hm,hb,ψ,hper,hunit,he⟩ := hf.data
  exact ⟨l,r,m,hm,hb,ψ,hper,hunit,fun i => by simpa [phase] using he i⟩

private theorem product_poly {P G : ℝ[X]} {d : ℕ} (hp : P.natDegree ≤ d)
    (hg : G.natDegree ≤ d) (q p x : ℕ) :
    ∃ F : ℝ[X], F.natDegree ≤ d ∧ productWord (phase P) (phase G) p q x = phase F := by
  let L (a : ℕ) : ℝ[X] := Polynomial.C (a:ℝ)*Polynomial.X + Polynomial.C ((a*x:ℕ):ℝ)
  refine ⟨G.comp (L p) - P.comp (L q), (natDegree_sub_le _ _).trans
    (max_le (Abelian.degree_affine hg _ _) (Abelian.degree_affine hp _ _)),?_⟩
  funext n
  simp only [phase,productWord,L,eval_sub,eval_comp,eval_add,eval_mul,eval_C,eval_X,
    Int.cast_add,Int.cast_mul,Int.cast_natCast,ePhase_sub]
  rw [mul_comm]

theorem abelian_graph (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C)
    (j d k t : ℕ) (hd : 1 ≤ d) (hk : 1 ≤ k) :
    ∀ᶠ D in scenes a b B C j, ∀ (V : Finset ℕ) (f : V → Word),
      Blocks D.X D.h (fun i : V => i.val) → D.Y ≤ rate D.x k * V.card →
      (∀ i : V, D.Large (rate D.x k) i.val (f i)) →
      (∀ i : V, ∃ F, Abelian.Test d D.h i.val (rate D.x t) F (f i)) →
        ∃ E, Graph E (fun i : V => i.val) f D.U D.X D.h D.Q (1 / rate D.x (k+2)) := by
  obtain ⟨c,_,hpoly⟩ := exists_cyclic_poly d hd
  let l := max (k+3) (t+1)
  filter_upwards [graph ha hb hB hC j d c k l hd hk (le_max_left _ _),
    log_rad_tendsto.eventually_ge_atTop 2] with D hgraph hr
  intro V f hv hy hlarge hmodel
  apply hgraph V f hv hy hlarge
  intro a _ b _ i n x
  obtain ⟨P,hP⟩ := hmodel i
  obtain ⟨G,hG⟩ := hmodel n
  obtain ⟨F,hF,hprod⟩ := product_poly hP.degree hG.degree b a x
  have hr' : 1 ≤ log (R D.x) := by linarith only [hr]
  apply (polynomial_piece hP).allowed (polynomial_piece hG)
  · rw [hprod]
    exact hpoly _ (pow_nonneg (zero_le_one.trans hr') _) _ hF
  · rw [hprod]
    exact fun n => (norm_ePhase _).le
  · exact (rate_nat_pow (by simpa using hr) (zero_le_one.trans hr') t).trans
      (rate_mono hr' (le_max_right _ _))

end ArrayChowla.Terminal
end
end

-- Chowla.Terminal.Linked
/- Modified for complex arrays, flexible growth and the prover 4.37.0-rc2 in affine-elliott-lean. See NOTICE. -/
/-! # Automorphism comparisons for the retained edges -/

noncomputable section
noncomputable section
namespace ArrayChowla.Terminal

open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open OAI.Erdos3.VectorPolynomial Module Real
open Direct StepDrop ArrayChowla.Pair
open scoped TensorProduct Classical


variable {s d m : ℕ} {G : Geometry s d} {H p : ℝ}

/-- A comparison where the middle subgroup identifies the two
projections through one rational Lie automorphism. -/
def Linked (G : Geometry s d) (h u v p q : ℕ) (A T : Nil G) (H r : ℝ) : Prop :=
  ∃ b : ℕ, u ≤ q*b ∧ q*b < u+h ∧ v ≤ p*b ∧ p*b < v+h ∧
    ∃ (K : LieSubalgebra ℚ (Bool → G.L)) (g : JointPath G),
      Split (square G) g K H r ∧ Aligned G g false b q A ∧ Aligned G g true b p T ∧
      ∃ φ : G.L ≃ₗ⁅ℚ⁆ G.L, Identifies K φ ∧
        (∀ i j, rationalLogHeight (G.model.basis.repr (φ (G.model.basis i)) j) ≤ (r+2)^8) ∧
        (∀ i j, rationalLogHeight (G.model.basis.repr (φ.symm (G.model.basis i)) j) ≤ (r+2)^8)

def Links {ι : Type*} (D : Scene) (G : Geometry s d)
    (z : ι → ℕ) (T : ι → Nil G) (E : Lift.Edges ι) (l : ℕ) : Prop :=
  ∀ ⦃i n p q⦄, (p,q) ∈ E i n →
    Linked G D.h (z i) (z n) p q (T i) (T n) (MarkedGraph.width D.h D.Q)
      (log (boost D.x l))

end ArrayChowla.Terminal
end
end

-- Chowla.MarkedArithmetic.Scene
noncomputable section
noncomputable section
open Finset
namespace ArrayChowla.MarkedArithmetic

open Real Filter
open ArrayChowla.Terminal ArrayChowla.Ladder ArrayChowla.MarkedGraph ArrayChowla.Levels

variable {a b B C : ℝ} {D : Scene} {j : ℕ}

lemma massAt_sub (D : Scene) (u : ℕ) :
    D.massAt u - D.h = ∑ i ∈ range D.h,
      (Band.ν D.S D.j (u+i)*Band.mark D.U (u+i)-1) := by
  rw [Scene.massAt,blockMass,sum_Ico_eq_sum_range,Nat.add_sub_cancel_left,
    sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mul_one]
  rfl

/-- The global mass discrepancy is negligible on every terminal scene. -/
theorem massError (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C)
    (_hj : 1 ≤ j) :
    ∀ᶠ D in scenes a b B C j, D.MassError (1/(R D.x)^2) := by
  obtain ⟨F,hF,hslide⟩ := uniform_joint
  filter_upwards [scene_bounds ha hb hB hC j,window,
    log_rad_tendsto.eventually (tests_pow 4 F 3 (by norm_num) hF le_rfl)] with D h hw ht
  have hh : 0 < (D.h:ℝ) := zero_lt_one.trans_le
    (h.inner.ppos.trans (Nat.cast_le.mpr (h.order.trans h.width)))
  have he := hslide h.inner h.outer (Nat.cast_le.mpr h.order) h.separate j h.joint
    ht.zero_period h.psave (Nat.cast_le.mpr (h.order.trans h.width)) (exp_log hh).ge D.X
  unfold Scene.MassError
  simp only [massAt_sub,hw.2]
  rw [two_mul D.X]
  apply he.trans
  have hsmall := exp_saving _ h.large
  rw [exp_log (zero_lt_one.trans_le h.rad)] at hsmall
  linarith only [mul_le_mul_of_nonneg_right hsmall
    (show (0:ℝ) ≤ D.X * (D.h:ℝ) by positivity)]

end ArrayChowla.MarkedArithmetic
end
end

-- Chowla.Terminal.Model
/-! # Reduction of the terminal bound to the descent of polynomial tests -/

noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
open scoped Classical ComplexConjugate BigOperators
namespace ArrayChowla.Terminal
open Levels Levels.Harmonic Ladder Law MarkedGraph


open OAI.Erdos3 Real Direct
open scoped TensorProduct


variable {s d : ℕ} {G : Geometry s d} {h u : ℕ} {p q : ℝ} {f : Word} {D : Scene}

variable {a b B C : ℝ} {j : ℕ}

/-- Exclusion at just one loss exponent suffices. The selected
observables can have any fixed complexity. -/
theorem localSum_of_descent
    (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C) (hj : 1 ≤ j)
    (hd : Descent (scenes a b B C j)) (G : Geometry s d) (q : ℝ) :
    ∀ᶠ D in scenes a b B C j,
      @LocalSum _ D.sig (intrinsicFamily G q) D.S D.U D.j D.h D.X (1/(R D.x)^2) := by
  filter_upwards [window,MarkedArithmetic.massError ha hb hB hC hj,
    hd.exclude s d 2 (by decide),rad_tendsto.eventually_ge_atTop 4,
    log_rad_tendsto.eventually_ge_atTop 3, log_rad_tendsto.eventually_ge_atTop q]
    with D hw hm he hr hq hq'
  have hr' : 0 < R D.x := by linarith
  have ht : 4*(R D.x)^2 ≤ rate D.x 2 := calc
    _ ≤ (R D.x)^3 := by
      rw [pow_succ (R D.x) 2, mul_comm]
      exact mul_le_mul_of_nonneg_left hr (sq_nonneg _)
    _ = rate D.x 1 ^ 3 := by rw [rate_one hr']
    _ ≤ _ := rate_nat_pow (A:=3) (by simpa using hq) (by linarith) 1
  have hp : 0 ≤ log (rate D.x 2) := log_nonneg (rate_ge_one hw.1.scale 2)
  have hpq : q ≤ log (rate D.x 2) := by
    rw [rate,log_exp]
    nlinarith
  by_contra h
  have hh : 0 < D.h := (pow_pos (zero_lt_two.trans_le hw.1.posQ) _).trans_le hw.1.length
  apply he G
  exact ((Scene.many_of_large hh hw.1.scale hm h).mono ht).map
    (fun _ _ hl hf => hf.intrinsic (hl.ne_zero hh) hp hpq)


def AllDescent (b : ℝ) : Prop :=
  ∀ a B : ℝ, 0 < a → b ≤ B →
    ∀ᶠ j : ℕ in atTop, ∀ C : ℝ, 0 < C → Descent (scenes a b B C j)

theorem AllDescent.estimate (hb : 1000000 ≤ b) (h : AllDescent b)
    (G : Geometry s d) (q : ℝ) :
    ModelEstimate (intrinsicFamily G q) b := by
  intro a B ha hB
  filter_upwards [h a B ha hB,eventually_ge_atTop 1] with j hj hj'
  intro C hC
  have hd := localSum_of_descent ha hb hB hC hj' (hj C hC) G q
  exact along_iff.mp hd

end ArrayChowla.Terminal
end
end

-- Chowla.Horizontal.Approx
/-! # A rational horizontal approximation on the original interval -/

noncomputable section

open OAI.Erdos3 Finset
open scoped TensorProduct

namespace ArrayChowla.Horizontal
open Direct Terminal PrimeTwist.Spectrum

variable {s d : ℕ} {G : Geometry s d}

/-- A rational polynomial of degree at most A approximates the
horizontal component of the original orbit throughout the block.
Only the common denominator needs bounding. -/
def Approx (χ : G.L →ₗ[ℚ] ℚ) (T : Nil G) (A u h : ℕ) (V : ℝ) : Prop :=
  ∃ D : ℕ → ℤ, ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ V ∧
    ∀ n ∈ Ico u (u+h), |(m : ℝ) *
      Subdirect.realForm χ (G.model.filtration.realification.polynomialOrbitEval
        (fun _ : Unit => 1) (fun _ => (n : ℤ)) T.orbit).coord - rightEval A D n| ≤ V

theorem Approx.mono {χ : G.L →ₗ[ℚ] ℚ} {T : Nil G} {A u h : ℕ} {V W : ℝ}
    (hA : Approx χ T A u h V) (hVW : V ≤ W) :
    Approx χ T A u h W := by
  obtain ⟨D,m,hm,hv,he⟩ := hA
  exact ⟨D,m,hm,hv.trans hVW,fun n hn => (he n hn).trans hVW⟩

end ArrayChowla.Horizontal
end

-- Chowla.Horizontal.Piece
/-! # Retaining one subinterval and one residue of a significant test -/

noncomputable section
open Finset Real
open scoped TensorProduct
namespace ArrayChowla.Horizontal

open Terminal MarkedGraph Levels Direct
open Levels.Band (F mark)


variable {P U : Finset ℕ} {j h u : ℕ} {β V W : ℝ} {f : Word}

theorem score_diff {rowTag : ℕ} [σ₀ : Signal rowTag] {ι : Type*} (A : Finset ι) (g : ι → Word)
    (he : ∀ n ∈ Ico u (u+h), ‖f n - ∑ i ∈ A, g i n‖ ≤ β) :
    ‖score P U j h u f‖ ≤ β * blockMass P U j h u +
      ∑ i ∈ A, ‖score P U j h u (g i)‖ := by
  have heq : score P U j h u f - ∑ i ∈ A, score P U j h u (g i) =
      ∑ n ∈ Ico u (u+h), (F P (mark U) j n : ℂ) * (f n - ∑ i ∈ A, g i n) := by
    simp only [score,mul_sub,mul_sum,sum_sub_distrib]
    rw [sum_comm (s := A)]
  apply (norm_le_norm_sub_add _ (∑ i ∈ A, score P U j h u (g i))).trans
  apply add_le_add _ (norm_sum_le _ _)
  rw [heq,blockMass,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun n hn => ?_)
  rw [norm_mul,F,mul_assoc,← Complex.ofReal_mul,mul_comm (mark U n),
    ← weight,norm_mul,Complex.norm_of_nonneg (weight_nonneg P U j n),mul_comm β]
  exact mul_le_mul (mul_le_of_le_one_left (weight_nonneg P U j n) (signalAt_bound n))
    (he n hn) (norm_nonneg _) (weight_nonneg _ _ _ _)

theorem retain {D : Scene} {ι : Type*} {A : Finset ι} (hA : A.Nonempty)
    (g : ι → Word) (hl : D.Large V u f) (hV : 0 ≤ V)
    (hb : 0 ≤ β) (hβ : 4*V*β ≤ 1)
    (he : ∀ n ∈ Ico u (u+D.h), ‖f n - ∑ i ∈ A, g i n‖ ≤ β)
    (hsize : 2*V*A.card ≤ W)
    (hbounded : ∀ i ∈ A, UnitTest (g i))
    (hsupp : ∀ i ∈ A, Supported u D.h (g i)) :
    ∃ i ∈ A, D.Large W u (g i) := by
  let _ : Signal 0 := D.sig
  obtain ⟨i,hi,hm⟩ := exists_max_image A (fun i => D.sizeAt u (g i)) hA
  refine ⟨i,hi,hsupp i hi,hbounded i hi,hl.mass,?_⟩
  have hbound : D.sizeAt u f ≤ β*(2*D.h) + (A.card:ℝ)*D.sizeAt u (g i) := by
    apply (score_diff (P := D.S) (U := D.U) (j := D.j) A g he).trans
    refine add_le_add (mul_le_mul_of_nonneg_left hl.mass hb) ?_
    exact (sum_le_sum hm).trans_eq (by rw [sum_const,nsmul_eq_mul])
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hsize (D.size_nonneg u (g i)))
  have hcorr := hl.corr.trans (mul_le_mul_of_nonneg_left hbound hV)
  linarith only [hcorr,mul_le_mul_of_nonneg_right hβ (Nat.cast_nonneg D.h)]

variable {s d t e J M l r : ℕ} {G : Geometry s d} {E : Geometry t e}
    {p q : ℝ} {ψ : Word}

def piece (u h l r J M : ℕ) (ψ : Word) (S : ℕ × ℕ → Nil E) (i : ℕ × ℕ) : Word :=
  fun n => if n ∈ Ico l r ∧ (bucket u h J n,n % M) = i then
    ψ n * (S i).eval (fun _ => n) else 0

theorem piece_intrinsic {m : ℕ} (hL : u ≤ l) (hR : l ≤ r) (hT : r ≤ u+h)
    (hM : 0 < M) (hm : 0 < m) (hc : (M:ℝ)*m ≤ exp q)
    (hψ : Function.Periodic ψ m) (hψ' : UnitTest ψ)
    (S : ℕ × ℕ → Nil E) (i : ℕ × ℕ) (hs : (S i).ComplexityLE q)
    (hu : (S i).normBound ≤ 1) :
    Native E h q u (piece u h l r J M ψ S i) (S i) := by
  obtain ⟨a,b,ha,hab,hb,he⟩ := bucket_interval hL hR hT J i.1
  let ψ' : Word := fun n => if n % M = i.2 then ψ n else 0
  refine ⟨hs,hu,a,b,M*m,ha,hab,hb,Nat.mul_pos hM hm,by exact_mod_cast hc,
    ψ',?_,?_,?_⟩
  · intro n
    have he' : ψ (n + M*m) = ψ n := by simpa using hψ.nat_mul M n
    simp only [ψ',Nat.add_mul_mod_self_left,he']
  · intro n
    dsimp only [ψ']
    split
    · exact hψ' n
    · simp
  · intro n
    simp only [he]
    by_cases hn : n ∈ Ico l r <;> by_cases h₁ : bucket u h J n = i.1 <;>
      by_cases h₂ : n % M = i.2 <;> simp [piece,ψ',Prod.ext_iff,hn,h₁,h₂]

theorem intrinsic_bounds {T : Nil G} (hf : Native G h p u f T) :
    UnitTest f ∧ Supported u h f := by
  obtain ⟨a,b,m,ha,_,hb,_,_,w,_,hw,he⟩ := hf.data
  constructor
  · intro n
    rw [he]
    split
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hw n)).trans
        ((T.norm_eval_le _).trans (by exact_mod_cast hf.norm))
    · simp
  · intro n hn
    rw [he] at hn
    split at hn
    · next h' => exact ⟨ha.trans (mem_Ico.mp h').1,(mem_Ico.mp h').2.trans_le hb⟩
    · contradiction

theorem piece_sum {T : Nil G} (hJ : 0 < J) (hM : 0 < M)
    (hψ : UnitTest ψ)
    (hf : ∀ n, f n = if n ∈ Ico l r then ψ n * T.eval (fun _ => n) else 0)
    (S : ℕ × ℕ → Nil E)
    (hb : 0 ≤ β)
    (he : ∀ i : ℕ × ℕ, ∀ n ∈ Ico u (u+h), bucket u h J n = i.1 → n % M = i.2 →
      ‖T.eval (fun _ => n) - (S i).eval (fun _ => n)‖ ≤ β)
    (n : ℕ) (hn : n ∈ Ico u (u+h)) :
    ‖f n - ∑ i ∈ range J ×ˢ range M, piece u h l r J M ψ S i n‖ ≤ β := by
  let i := (bucket u h J n,n % M)
  have hi : i ∈ range J ×ˢ range M :=
    mem_product.mpr ⟨mem_range.mpr (bucket_lt hJ hn),mem_range.mpr (Nat.mod_lt _ hM)⟩
  rw [sum_eq_single_of_mem i hi,hf]
  · by_cases h' : n ∈ Ico l r
    · rw [ite_eq_left h',piece,ite_eq_left (show n ∈ Ico l r ∧ (bucket u h J n,n % M) = i
        from ⟨h',rfl⟩),← mul_sub,norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hψ n)).trans (he i n hn rfl rfl)
    · simpa [piece,h'] using hb
  · intro k _ hk
    rw [piece,ite_eq_right (fun h' => hk h'.2.symm)]

theorem piece_select {D : Scene} {T : Nil G} (hJ : 0 < J) (hM : 0 < M)
    (hf : Native G D.h p u f T) (hl : D.Large V u f) (hV : 0 ≤ V)
    (hb : 0 ≤ β) (hβ : 4*V*β ≤ 1)
    (hperiod : (M:ℝ)*exp p ≤ exp q)
    (hsize : 2*V*(J*M:ℕ) ≤ W)
    (S : ℕ × ℕ → Nil E)
    (hs : ∀ i, (S i).ComplexityLE q) (hu : ∀ i, (S i).normBound ≤ 1)
    (he : ∀ i : ℕ × ℕ, ∀ n ∈ Ico u (u+D.h), bucket u D.h J n = i.1 → n % M = i.2 →
      ‖T.eval (fun _ => n) - (S i).eval (fun _ => n)‖ ≤ β) :
    ∃ g, NativeTest E D.h q u g ∧ D.Large W u g := by
  obtain ⟨l,r,m,hL,hR,hT,hm,hc,w,hw,hw',heq⟩ := hf.data
  have hc' := (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg M)).trans hperiod
  let g := piece u D.h l r J M w S
  have hn (i : ℕ × ℕ) : Native E D.h q u (g i) (S i) :=
    piece_intrinsic hL hR hT hM hm hc' hw hw' S i (hs i) (hu i)
  have ha : (range J ×ˢ range M).Nonempty :=
    ⟨(0,0),mem_product.mpr ⟨mem_range.mpr hJ,mem_range.mpr hM⟩⟩
  obtain ⟨i,_,hi⟩ := retain ha g hl hV hb hβ (piece_sum hJ hM hw' heq S hb he)
    (by simpa only [card_product,card_range] using hsize)
    (fun i _ => (intrinsic_bounds (hn i)).1) (fun i _ => (intrinsic_bounds (hn i)).2)
  exact ⟨g i,⟨S i,hn i⟩,hi⟩

end ArrayChowla.Horizontal
end

-- Chowla.Horizontal.One
/-! # Horizontal elimination for an individual significant block -/

noncomputable section

open OAI.Erdos3 Module Finset Real
open scoped TensorProduct
namespace ArrayChowla.Horizontal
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

end ArrayChowla.Horizontal
end

-- Chowla.Horizontal.Descent
/- Modified for complex arrays, flexible growth and the prover 4.37.0-rc2 in affine-elliott-lean. See NOTICE. -/
/-! # Eliminating a common horizontal obstruction

The dimension decreases strictly. Both the new step and the enlarged
logarithmic budget are fixed before the scene and its geometry are given.
-/

noncomputable section
open OAI.Erdos3 Module Finset Real Filter
open scoped TensorProduct
namespace ArrayChowla.Horizontal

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

/-- A single common obstruction is enough, with no common observable,
period, orbit or rational approximation required. -/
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

end ArrayChowla.Horizontal
end

-- Chowla.Vertical.Selection
/-! # Selecting a common component of intrinsic interval tests -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3 OAI.Erdos3.CircleFourier Real
open scoped NNReal BigOperators TensorProduct
namespace ArrayChowla.Vertical
open Terminal Levels MarkedGraph Direct


variable {s d : ℕ} {G : Geometry s d} {D : Scene} {u : ℕ}
  {p q T U M : ℝ} {f : Word} {J : Type*} [Fintype J]

theorem mass_bound (D : Scene) (u : ℕ) :
    (∑ n ∈ Ico u (u+D.h), ‖(@Band.F _ D.sig D.S (Band.mark D.U) D.j n : ℂ)‖) ≤ D.massAt u := by
  apply sum_le_sum
  intro n _
  let _ : Signal 0 := D.sig
  rw [Band.F,mul_assoc,← Complex.ofReal_mul,mul_comm (Band.mark D.U n),← weight,
    norm_mul,Complex.norm_of_nonneg (weight_nonneg D.S D.U D.j n)]
  exact mul_le_of_le_one_left (weight_nonneg ..) (signalAt_bound n)

theorem large_component (hd : 0 < D.h) (ht : 1 ≤ T) (hm : 0 < M)
    (hj : (Fintype.card J:ℝ) ≤ M) (hu : 2 * T * M ≤ U)
    (hl : D.Large T u f) (g : J → Word)
    (he : ∀ n, ‖(∑ j, g j n) - f n‖ ≤ 1/(2*T)/2)
    (hs : ∀ j, Supported u D.h (g j)) (hb : ∀ j, UnitTest (g j)) :
    ∃ j, D.Large U u (g j) := by
  have ht' := zero_lt_one.trans_le ht
  have hδ : 0 < 1/(2*T) := by positivity
  have hB : 0 < 2*(D.h:ℝ) := by positivity
  have heq : 1/(2*T) * (2*D.h) = (D.h:ℝ)/T := by field_simp
  have h₁ : 1/(2*T) * (2*D.h) ≤ D.sizeAt u f := by
    rw [heq, div_le_iff₀ ht',mul_comm]
    exact hl.corr
  obtain ⟨j,hj'⟩ := weighted_component (Ico u (u+D.h))
    (fun n => (@Band.F _ D.sig D.S (Band.mark D.U) D.j n : ℂ)) f g hδ hB hm hj
      ((mass_bound D u).trans hl.mass) (fun n _ => he n) h₁
  refine ⟨j,hs j,hb j,hl.mass,?_⟩
  rw [heq, div_div, div_le_iff₀ (by positivity), mul_comm, show T * (2*M) = 2*T*M by ring] at hj'
  exact hj'.trans (mul_le_mul_of_nonneg_right hu (Scene.size_nonneg D u (g j)))

/-- Keep all cutoffs and periodic multipliers unchanged. The only
pigeonhole step is over the common list of frequencies. -/
theorem many_component (hd : 0 < D.h) (hy : 0 < D.Y)
    (h : D.Many T (NativeTest G D.h p)) (hTU : T ≤ U) (hpq : p ≤ q)
    (hm : 0 < M) (hj : (Fintype.card J:ℝ) ≤ M) (hu : 2*T*M ≤ U)
    (P : J → Nil G → Prop)
    (hv : ∀ t : Nil G, t.ComplexityLE p → t.normBound ≤ 1 →
      ∃ V : J → Nil G, (∀ j, (V j).ComplexityLE q ∧ (V j).normBound ≤ 1 ∧ P j (V j)) ∧
        ∀ x, ‖(∑ j, (V j).eval x) - t.eval x‖ ≤ 1/(2*T)/2) :
    ∃ j : J, D.Many U (fun u f => ∃ t : Nil G, Native G D.h q u f t ∧ P j t) := by
  classical
  have hT := zero_lt_one.trans_le h.one
  have hA : T * (univ : Finset J).card ≤ U := by
    rw [card_univ]
    exact (mul_le_mul_of_nonneg_left hj hT.le).trans
      ((by nlinarith only [mul_pos hT hm] : T*M ≤ 2*T*M).trans hu)
  have hm' := h.partition (F:=fun j u f => ∃ t : Nil G, Native G D.h q u f t ∧ P j t)
    hy hTU hA
  suffices H : ∀ u, D.X ≤ u → u < 2*D.X → ∀ f, D.Large T u f → NativeTest G D.h p u f →
      ∃ j ∈ (univ:Finset J), ∃ g, (∃ t : Nil G, Native G D.h q u g t ∧ P j t) ∧
        D.Large U u g by
    obtain ⟨j,_,h'⟩ := hm' H
    exact ⟨j,h'⟩
  rintro u _ _ f hl ⟨t,ht⟩
  obtain ⟨V,hV,herr⟩ := hv t ht.complexity ht.norm
  obtain ⟨a,b,m,ha,hab,hb,hm₀,hmp,ψ,hψ,hψ',hf⟩ := ht.data
  let g (j : J) (n : ℕ) : ℂ := if n ∈ Ico a b then ψ n * (V j).eval (fun _ => n) else 0
  have hnorm (j : J) (n : ℕ) : ‖ψ n * (V j).eval (fun _ => n)‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hψ' n)).trans (((V j).norm_eval_le _).trans
      (by simpa using NNReal.coe_le_coe.mpr (hV j).2.1))
  have hs (j : J) : Supported u D.h (g j) := by
    intro n hn
    have h₁ : n ∈ Ico a b := by by_contra h₁; exact hn (ite_eq_right h₁)
    exact ⟨ha.trans (mem_Ico.mp h₁).1,(mem_Ico.mp h₁).2.trans_le hb⟩
  have hunit (j : J) : UnitTest (g j) := by
    intro n
    simp only [g]
    split
    · exact hnorm _ _
    · simp
  have he (n : ℕ) : ‖(∑ j, g j n) - f n‖ ≤ 1/(2*T)/2 := by
    by_cases hn : n ∈ Ico a b
    · simp only [g,hf n,ite_eq_left hn,← mul_sum, ← mul_sub, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hψ' n)).trans (herr _)
    · simp only [g,hf n,ite_eq_right hn, sum_const_zero, sub_zero, norm_zero]
      positivity
  obtain ⟨j,hj'⟩ := large_component hd h.one hm hj hu hl g he hs hunit
  exact ⟨j,mem_univ _,g j,⟨V j,⟨(hV j).1,(hV j).2.1,a,b,m,ha,hab,hb,hm₀,
    hmp.trans (exp_le_exp.mpr hpq),ψ,hψ,hψ',fun _ => rfl⟩,(hV j).2.2⟩,hj'⟩

end ArrayChowla.Vertical
end
end
