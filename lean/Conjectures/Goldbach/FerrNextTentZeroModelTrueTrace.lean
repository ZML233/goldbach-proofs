import Mathlib
import Conjectures.Goldbach.FerrNextTentExplicitSpectrum
import Conjectures.Goldbach.FerrNextTentModelRmsTransfer
import Conjectures.Goldbach.FerrNextTentMangoldtRms
import Conjectures.Goldbach.FerrNextTentUniformPowerTrace

/-!
SPDX-License-Identifier: Apache-2.0
Transport the hard-truncated zero model to the genuine prime trace.
All zero sets are canonical by extensionality. The model is fixed before
choosing the shift, and the high prime powers are removed on the units.
-/

namespace ZTrace
lemma rms {N d a L : ℝ} (hn : 0 ≤ N) (hd : 0 ≤ d) (ha : 0 < a) (hl : 1 ≤ L) :
    a*d*N*L ≤ d*((a+1)*Real.sqrt N*L)^2 := by
  have hl0 : 0 ≤ L := by linarith
  calc
    _ ≤ (a+1)^2*d*N*L^2 := by
      have h : a ≤ (a+1)^2 := by nlinarith
      have h' : L ≤ L^2 := by nlinarith
      gcongr
    _ = _ := by rw [mul_pow,mul_pow,Real.sq_sqrt hn]; ring

lemma combine {d s L p a e : ℝ} (hd : 0 ≤ d) (hs : 0 ≤ s) (hl : 1 ≤ L)
    (hu : L ≤ 2*s) (hp : 0 < p) :
    p*d*s*L + d*(2*((a+1)*s*L)*(e*L^2)+(e*L^2)^2) ≤
      (p+2*(a+1)*e+2*e^2)*d*s*L^3 := by
  have hl0 : 0 ≤ L := by linarith
  have h₁ : L ≤ L^3 := le_self_pow₀ hl (by decide)
  have h₂ := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ d*e^2*L^3)
  have h₃ := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ p*d*s)
  linarith only [h₂,h₃]
end ZTrace

theorem Conjectures.Goldbach.FerrNextTentZeroModelTrueTrace : (by
  classical
  exact ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N], 4 ≤ N → Even N →
    let W := fun k : ℕ => ((min k (N-k) : ℕ) : ℝ) / (N:ℝ)
    let P := fun k : ℕ => if k.Prime then Real.log (k:ℝ) else 0
    let L := fun k : ℕ => ArithmeticFunction.vonMangoldt k
    let F := fun (w : ℕ → ℝ) (χ : DirichletCharacter ℂ N) => ∑ a : (ZMod N)ˣ, (((W (a : ZMod N).val * w (a : ZMod N).val : ℝ) : ℂ) * χ (a : ZMod N))
    let T := fun (g : DirichletCharacter ℂ N → ℂ) (η : DirichletCharacter ℂ N) => ∑ χ : DirichletCharacter ℂ N, χ (-1) * star (g χ) * g (χ * η)
    let K := fun z : ℂ => (Complex.exp (z * (Real.log (N:ℝ) : ℂ)) - Complex.exp (z * (Real.log ((N:ℝ)/2) : ℂ))) / (z * (z+1))
    let M := fun χ : DirichletCharacter ℂ N => if χ = 1 then (N:ℂ)/4 else 0
    let Z := fun (χ : DirichletCharacter ℂ N) (z : ℂ) => 0 < z.re ∧ z.re < 1 ∧ |z.im| ≤ (N:ℝ) ∧ DirichletCharacter.LFunction χ z = 0
    let G := fun (B : DirichletCharacter ℂ N → Finset ℂ) (χ : DirichletCharacter ℂ N) => M χ - ∑ z ∈ B χ, (analyticOrderNatAt (DirichletCharacter.LFunction χ) z : ℂ) * K z
    ∃ B : DirichletCharacter ℂ N → Finset ℂ,
    (∀ ξ : DirichletCharacter ℂ N, ∀ z : ℂ, z ∈ B ξ ↔ Z ξ z) ∧
    ∀ η : DirichletCharacter ℂ N, ‖T (F P) η - T (G B) η‖ ≤ C * (N.totient:ℝ) * Real.sqrt (N:ℝ) * Real.log (N:ℝ)^3) := by
  classical
  obtain ⟨p,hp,hpow⟩ := Conjectures.Goldbach.FerrNextTentUniformPowerTrace
  obtain ⟨a,ha,hrms⟩ := Conjectures.Goldbach.FerrNextTentMangoldtRms
  obtain ⟨e,he,hmodel⟩ := Conjectures.Goldbach.FerrNextTentExplicitSpectrum
  refine ⟨p+2*(a+1)*e+2*e^2, by positivity, ?_⟩
  intro N inst hn hev W P L F T K M Z G
  have hX : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hl := TSP.logN hn
  have hu : Real.log N ≤ 2 * Real.sqrt N := by
    have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hX)
    rw [Real.log_sqrt hX.le] at h
    linarith
  obtain ⟨B,hB,_⟩ := hmodel N hn hev 1
  refine ⟨B,hB,?_⟩
  have hpoint (χ : DirichletCharacter ℂ N) :
      ‖F L χ - G B χ‖ ≤ e * Real.log N ^ 2 := by
    obtain ⟨B',hB',ht⟩ := hmodel N hn hev χ
    have heq : B' = B := by
      funext ξ
      exact Finset.ext fun z => (hB' ξ z).trans (hB ξ z).symm
    subst B'
    exact ht
  have herror : (∑ χ : DirichletCharacter ℂ N, ‖F L χ - G B χ‖^2) ≤
      (N.totient:ℝ) * (e * Real.log N ^ 2)^2 := by
    refine (Finset.sum_le_sum (s := Finset.univ)
      (fun χ _ => pow_le_pow_left₀ (norm_nonneg _) (hpoint χ) 2)).trans_eq ?_
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ N]
  have hf := (hrms N hn hev).trans (ZTrace.rms hX.le (Nat.cast_nonneg _) ha hl)
  have hlog : 0 ≤ Real.log N := by linarith
  have ht := Conjectures.Goldbach.FerrNextTentModelRmsTransfer N hn hev
    (G B) ((a+1)*Real.sqrt N*Real.log N) (e*Real.log N^2)
    (by positivity) (by positivity) hf herror
  intro η
  refine (norm_sub_le_norm_sub_add_norm_sub (T (F P) η) (T (F L) η) (T (G B) η)).trans ?_
  rw [norm_sub_rev (T (F P) η) (T (F L) η)]
  exact (add_le_add (hpow N hn hev η) (ht η)).trans
    (ZTrace.combine (Nat.cast_nonneg _) (Real.sqrt_nonneg _) hl hu hp)
