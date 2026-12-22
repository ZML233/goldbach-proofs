import Conjectures.Goldbach.FqMonicThreeIrreducibles.ClosingGeometryPart2
import Conjectures.TwinPrimes.FqoddBilinearFactorOperatorMain.Part06Layer
-- SPDX-License-Identifier: Apache-2.0

-- Hayes
/-! Specialize the GoldbachDesk.Hayes geometry construction to arbitrary
finite fields. The prime-field application also appears in F3bgcHayesFakeLambdaObstruction. -/
namespace ShiftFactor
open Polynomial IntermediateField
open FqMonicThree.Jet FqMonicThree.RayApprox FqMonicThree.Twist GoldbachDesk.Hayes

theorem mixed_bound (K : Type) [Field K] [Fintype K] [DecidableEq K] :
    HasMixedRootBound K := by
  let p := ringChar K
  let _ : CharP K p := ringChar.charP K
  obtain ⟨e,hp,hq⟩ := FiniteField.card K p
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : ExpChar K p := ExpChar.prime hp
  let Ω := algebraicClosure K (AlgebraicClosure (RatFunc K))
  let _ : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  apply hasMixedRootBound_of_fixed_plane_rows.{0,0,0,0} (K:=K) (Ω:=Ω) p
  intro g hg l j hj _ a
  exact actualFieldClassRows K p e hq g hg l j hj a

end ShiftFactor

-- Weights
namespace ShiftFactor
open Polynomial Finset FqtBezoutUnitsAndProgressionAvgAux
open FqMonicThree.Jet FqMonicThree.RayApprox FqMonicThree.TrueL FqMonicThree.TracePolynomial
open scoped Classical
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

abbrev Class (D : K[X]) (l : ℕ) := (AdjoinRoot D)ˣ × unitsAt K l
abbrev Char (D : K[X]) (l : ℕ) := Class D l →* ℂˣ

def ray {D : K[X]} {l : ℕ} (χ : Char D l) := rayWeight K D l χ
def monSum (w : K[X] → ℂ) (d : ℕ) := ∑ P ∈ monics K d, w P
def logSum (w : K[X] → ℂ) (d : ℕ) := ∑ P ∈ monics K d, (Λ P : ℂ) * w P

lemma lambda_nat (P : K[X]) : Λ P = (polyMangoldt K P:ℝ) := by
  by_cases h : IsMonicPrimePower K P
  · obtain ⟨p,hm,hi,e,he,rfl⟩ := h
    rw [polyMangoldt_eq_of_pow hm hi he,lambda_pow hm hi he]
  rw [lambda_eq_zero_of_not_prime_pow h,not_ne_iff.mp (mt (polyMangoldt_ne_zero_iff _).mp h)]
  simp

lemma monicDegrees (K : Type) [Field K] [Fintype K] [DecidableEq K] (d : ℕ) :
    monics K d = monicDegreePolys K d := by
  ext p
  rw [mem_monics,mem_monicDegreePolys_iff]

lemma log_sum_ray {D : K[X]} {l : ℕ} (χ : Char D l) (d : ℕ) :
    logSum (ray χ) d = mixedLambdaAt K D l d χ := by
  simp only [mixedLambda_eq_monic,logSum,ray,monicDegrees,lambda_nat,Complex.ofReal_natCast]

lemma log_sum_one {d : ℕ} (hd : 1 ≤ d) :
    logSum (fun _ : K[X] => 1) d = (Fintype.card K:ℂ)^d := by
  simp only [logSum,mul_one,←Complex.ofReal_sum,sum_lambda_monic K hd,
    Complex.ofReal_pow,Complex.ofReal_natCast]

lemma log_recurrence (w : K[X] → ℂ)
    (hw : ∀ d h : K[X], d.Monic → h.Monic → w (d*h) = w d * w h) (n : ℕ) :
    ∑ i ∈ Icc 1 n, logSum w i * monSum w (n-i) = n * monSum w n := by
  simp only [logSum,monSum,monicDegrees,lambda_nat,Complex.ofReal_natCast]
  exact convolution_exact K w hw n

lemma monSum_triv {w : K[X] → ℂ} (hw : ∀ f, ‖w f‖ ≤ 1) (d : ℕ) :
    ‖monSum w d‖ ≤ (Fintype.card K:ℝ)^d := by
  exact (norm_sum_le _ _).trans ((sum_le_sum fun P _ => hw P).trans_eq (by simp [monics_card]))

lemma logSum_triv {w : K[X] → ℂ} (hw : ∀ f, ‖w f‖ ≤ 1) {d : ℕ} (hd : 1 ≤ d) :
    ‖logSum w d‖ ≤ (Fintype.card K:ℝ)^d := by
  refine (norm_sum_le _ _).trans ?_
  rw [←sum_lambda_monic K hd]
  apply sum_le_sum
  intro P _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (lambda_nonneg _)]
  exact mul_le_of_le_one_right (lambda_nonneg _) (hw P)

lemma ray_bdd {D : K[X]} {l : ℕ} (hD : D.Monic) (χ : Char D l) (P : K[X]) :
    ‖ray χ P‖ ≤ 1 := by
  let _ := residueUnitsFintype D hD
  unfold ray rayWeight
  split
  · exact (norm_eval_character _ _).le
  · norm_num

end
end ShiftFactor

-- PrimeRay
namespace ShiftFactor
open Polynomial Finset FqtBezoutUnitsAndProgressionAvgAux
open FqMonicThree.Jet
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
  {D W : K[X]} {l d : ℕ}

lemma sqrt_npow {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    Real.sqrt (x^n) = Real.sqrt x ^ n := by
  conv => rhs;rw [←Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt x ^ n),
    ←pow_mul,mul_comm n 2,pow_mul,Real.sq_sqrt hx]

lemma sqrt_floor (K : Type) [Field K] [Fintype K] (d : ℕ) :
    (Fintype.card K:ℝ)^(d/2) ≤ Real.sqrt (Fintype.card K)^d := by
  have h : 1 ≤ (Fintype.card K:ℝ) := by exact_mod_cast Fintype.card_pos (α:=K)
  have he := pow_le_pow_right₀ h (by omega : (d/2)*2 ≤ d)
  rw [←sqrt_npow (by positivity),Real.le_sqrt (by positivity) (by positivity),←pow_mul]
  exact he

lemma logSum_free {w : K[X] → ℂ} (hw : ∀ f, ‖w f‖ ≤ 1) (hw0 : W ≠ 0) (hd : 1 ≤ d) :
    ‖logSum w d - d * ∑ P ∈ freeLayer W d, w P‖ ≤
      W.natDegree + (d:ℝ)^2*Real.sqrt (Fintype.card K)^d := by
  have hs : freeLayer W d ⊆ monics K d := fun P hp =>
    (mem_filter.mp (mem_filter.mp hp).1).1
  have he : d * ∑ P ∈ freeLayer W d, w P = ∑ P ∈ freeLayer W d, (Λ P:ℂ)*w P := by
    rw [mul_sum]
    exact sum_congr rfl fun P hp => by rw [lambda_prime (mem_filter.mp hp).1,Complex.ofReal_natCast]
  rw [he,logSum,←sum_sdiff_eq_sub hs]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ P ∈ monics K d \ freeLayer W d, Λ P := by
      apply sum_le_sum
      intro P _
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (lambda_nonneg _)]
      exact mul_le_of_le_one_right (lambda_nonneg _) (hw P)
    _ ≤ _ := by
      rw [sum_sdiff_eq_sub hs,sum_lambda_monic K hd]
      have hh : (∑ P ∈ freeLayer W d, Λ P) = (freeLayer W d).card*(d:ℝ) :=
        (sum_congr rfl fun P hP => lambda_prime (mem_filter.mp hP).1).trans (by simp [freeLayer])
      rw [hh]
      linarith only [free_lower hw0 hd,mul_le_mul_of_nonneg_left (sqrt_floor K d) (sq_nonneg (d:ℝ))]

lemma logSum_control {χ : Char D l} (hn : χ ≠ 1) (hD : D.Monic) (hd : 1 ≤ d) :
    ‖logSum (ray χ) d‖ ≤ (D.natDegree + (l:ℝ))*Real.sqrt (Fintype.card K)^d := by
  rw [log_sum_ray,←sqrt_npow (by positivity)]
  exact (mixed_bound K D hD l d hd χ hn).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le (D.natDegree+l) 1) (by positivity))

theorem ray_on_primes {χ : Char D l} (hn : χ ≠ 1) (hD : D.Monic) (hw : W ≠ 0) (hd : 1 ≤ d) :
    (d:ℝ)*‖∑ P ∈ freeLayer W d, ray χ P‖ ≤
      W.natDegree + ((D.natDegree:ℝ)+l+(d:ℝ)^2)*Real.sqrt (Fintype.card K)^d := by
  conv => lhs;rw [←Complex.norm_natCast d,←norm_mul]
  have h1 := logSum_free (ray_bdd hD χ) hw hd
  have h2 := logSum_control hn hD hd
  have h3 := norm_sub_le (logSum (ray χ) d)
    (logSum (ray χ) d - d * ∑ P ∈ freeLayer W d, ray χ P)
  rw [sub_sub_cancel] at h3
  linarith only [h1,h2,h3]

end
end ShiftFactor
