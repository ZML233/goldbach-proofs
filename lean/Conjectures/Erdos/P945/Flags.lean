import Conjectures.Erdos.Oai14Beal.CalibrationPart01
import Conjectures.Erdos.Oai14Beal.JetsPart01
import Conjectures.Erdos.Oai14Beal.ProfilePart01
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithPlace2
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithPlace
import Conjectures.Erdos.P945.Packing

/-
SPDX-License-Identifier: Apache-2.0
Adapted from adkn-ox/erdos-number-theory-preprints (branch erdos-945-lean,
commit 55b0df7fe15195a4302e24d91bdf1a61ada5054b, Apache-2.0),
Copyright Adam Henriksson; uses OpenAI openai/math via
Conjectures.Erdos.Oai14Beal.SpectralBoundPart01 (Apache-2.0).
Ported to v4.36.0 for Goldbach Proofs.
-/

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral
open OAI.NumberTheory.Transcendence.Arith
open NumberField Real Filter MeasureTheory
open scoped Matrix Classical
noncomputable section

/-! The single band [1,T) of the spectral theorem in OpenAI release 385.
A prime p > T with p² | n+j gets the flag (1,-j) and weight log(T)/T. -/
namespace Erdos945.Spectral

variable {T : ℝ}

def band (hT : 2 ≤ T) : Band := ⟨1, T, zero_lt_one, by linarith⟩

lemma len (hT : 2 ≤ T) : (band hT).len = log T := by simp [Band.len,band]
lemma width (hT : 2 ≤ T) : (band hT).width ≤ 1 := by
  have ht : 0 < T := by linarith
  simp [Band.width,band,ht.le]

def weight (T : ℝ) := log T / T

lemma wpos (hT : 2 ≤ T) : 0 < weight T :=
  div_pos (log_pos (by linarith)) (by linarith)

def flag (hT : 2 ≤ T) (j : ℕ) : Flag where
  mat := !![1, -(j:ℤ); 0, 1]
  det := by simp [Matrix.det_fin_two]
  w := weight T
  c := log T
  d := log T
  w_nonneg := (wpos hT).le
  c_nonneg := log_nonneg (by linarith)
  d_le := le_rfl

def idle : Flag where
  mat := 1
  det := Matrix.det_one
  w := 0
  c := 0
  d := 0
  w_nonneg := le_rfl
  c_nonneg := le_rfl
  d_le := le_rfl

lemma idle_null : idle.Null := ⟨rfl,rfl,rfl⟩

variable (hT : 2 ≤ T)

lemma psi (j : ℕ) : (flag hT j).psi (band hT) = log T * weight T := by
  let f (u : ℝ) := min (weight T) (min (2 * log T / u - weight T) (log T / u))
  have h : Set.EqOn f (fun _ => weight T) (Set.Ico 1 T) := by
    intro u hu
    have hu' : 0 < u := lt_of_lt_of_le zero_lt_one hu.1
    have hl := log_nonneg (show 1 ≤ T by linarith)
    have hw : weight T ≤ log T / u := div_le_div_of_nonneg_left hl hu' hu.2.le
    exact min_eq_left (le_min (by rw [mul_div_assoc]; linarith) hw)
  change (∫ u in Set.Ico 1 T, f u ∂Profile.logHaar) = _
  rw [setIntegral_congr_fun measurableSet_Ico h, setIntegral_const,
    Profile.logHaar_real_Ico zero_lt_one (by linarith), log_one, sub_zero, smul_eq_mul]

variable {K : Type} [Field K] [NumberField K]

def point (K : Type) [Field K] [NumberField K] (n : ℕ) : Fin 2 → 𝓞 K := ![1, n]

lemma idle_fits (v : FinPlace K) (n : ℕ) :
    idle.Fits v (fun i => (point K n i : K)) := by
  constructor
  · simp [Flag.pivot, Flag.β, idle, point]
  · simpa [Flag.slope, Flag.cross, Flag.pivot, Flag.α, Flag.β, idle, point, Matrix.one_apply]
      using (JBound.natCast (p:=v.resPrime.val) n)

lemma flag_fits (v : FinPlace K) (n j : ℕ) (hj : 0 < j) (hp : T < v.resPrime.val)
    (hd : v.resPrime.val ^ 2 ∣ n+j) :
    (flag hT j).Fits v (fun i => (point K n i : K)) := by
  have h₀ : n+j ≠ 0 := by omega
  have hv : (2:ℝ) ≤ multiplicity v.resPrime.val (n+j) := by
    exact_mod_cast (multiplicity_dvd_iff_le h₀).mp hd
  have lt : 0 < T := by linarith
  have he : log T / log v.resPrime.val ≤ 1 := by
    rw [div_le_one (log_pos (by linarith : 1 < (v.resPrime.val:ℝ)))]
    exact log_le_log lt hp.le
  have hh := (JExact.natCast (p:=v.resPrime.val) h₀).bound.mono
    (he.trans (by linarith)) (he.trans (by linarith))
  constructor
  · simp [Flag.pivot, Flag.β, flag, point]
  · simpa [Flag.slope, Flag.cross, Flag.pivot, Flag.α, Flag.β, flag, point] using hh

lemma delta_point (v : FinPlace K) (n : ℕ) :
    delta v (fun i => (point K n i : K)) = 0 := by
  have he : v.abv (n:K) ≤ 1 := by simpa using v.abv_le_one (n : 𝓞 K)
  simp [delta,point,max_eq_left he]

omit [NumberField K] in
lemma cross_flag (j : ℕ) (z : Fin 2 → K) :
    (flag hT j).cross z = z 1 + j * z 0 := by
  simp [Flag.cross, Flag.α, flag]

end Erdos945.Spectral
