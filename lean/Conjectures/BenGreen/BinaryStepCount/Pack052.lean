import Mathlib.Tactic.Push
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.InfinitePi
import Conjectures.BenGreen.BinaryStepCount.Pack011
import Conjectures.BenGreen.BinaryStepCount.Pack018
import Conjectures.BenGreen.BinaryStepCount.Pack020
import Conjectures.BenGreen.BinaryStepCount.Pack025
import Conjectures.BenGreen.BinaryStepCount.Pack048
import Conjectures.BenGreen.BinaryStepCount.Pack050

-- Adapted and combined from Asad-Shahab/math-results, binary-step-counting, Apache-2.0.
-- Green17/PhaseSpectralDegree.lean
section
open scoped BigOperators
namespace Green17

noncomputable def ternaryComplexSiteCoeff
    (P : Fin 3 → ℂ) (k : Fin 3) : ℂ :=
  ∑ x, (ternaryNoiseWeight x : ℂ) * P x * (ternaryNoiseScore k x : ℂ)

noncomputable def ternaryComplexWordCoeff {n : ℕ}
    (f : (Fin n → Fin 3) → ℂ) (k : Fin n → Fin 3) : ℂ :=
  ∑ x, (tensorWordMass ternaryNoiseWeight x : ℂ) * f x * (ternaryWordScore k x : ℂ)

theorem ternaryComplexWordCoeff_product {n : ℕ} (P : Fin n → Fin 3 → ℂ)
    (k : Fin n → Fin 3) :
    ternaryComplexWordCoeff (fun x => ∏ i, P i (x i)) k =
      ∏ i, ternaryComplexSiteCoeff (P i) (k i) := by
  unfold ternaryComplexWordCoeff ternaryComplexSiteCoeff
  rw [Fintype.prod_sum]
  simp only [tensorWordMass,ternaryWordScore,Complex.ofReal_prod,Finset.prod_mul_distrib]

theorem ternarySite_real_parseval (f : Fin 3 → ℝ) :
    (∑ k, (∑ x, ternaryNoiseWeight x * f x * ternaryNoiseScore k x)^2) =
      ∑ x, ternaryNoiseWeight x * (f x)^2 := by
  calc
    _ = ∑ y, ∑ x, (ternaryNoiseWeight y * f y) *
        (ternaryNoiseWeight x * f x) * ∑ k, ternaryNoiseWeight y *
          (ternaryNoiseScore k x * ternaryNoiseScore k y) * (ternaryNoiseWeight y)⁻¹ := by
      simp only [pow_two, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro k _
      simp [ternaryNoiseWeight]
      ring
    _ = _ := by
      have hc (x y : Fin 3) :
          (∑ k, ternaryNoiseWeight y * (ternaryNoiseScore k x * ternaryNoiseScore k y) *
            (ternaryNoiseWeight y)⁻¹) = (if x = y then 1 else 0) * (ternaryNoiseWeight y)⁻¹ := by
        rw [← Finset.sum_mul,ternaryNoiseScore_complete]
      simp only [hc]
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.sum_eq_single y]
      · simp [ternaryNoiseWeight]
        ring
      · intro x _ hxy
        simp [hxy]
      · simp

theorem ternaryComplexSite_normSq_total (P : Fin 3 → ℂ) :
    ∑ k, Complex.normSq (ternaryComplexSiteCoeff P k) =
      ∑ x, ternaryNoiseWeight x * Complex.normSq (P x) := by
  have hRe (k : Fin 3) : (ternaryComplexSiteCoeff P k).re =
      ∑ x, ternaryNoiseWeight x * (P x).re * ternaryNoiseScore k x := by
    change Complex.reAddGroupHom (∑ x : Fin 3, (ternaryNoiseWeight x : ℂ) * P x * (ternaryNoiseScore k x : ℂ)) = _
    rw [map_sum]
    simp [Complex.mul_re]
  have hIm (k : Fin 3) : (ternaryComplexSiteCoeff P k).im =
      ∑ x, ternaryNoiseWeight x * (P x).im * ternaryNoiseScore k x := by
    change Complex.imAddGroupHom (∑ x : Fin 3, (ternaryNoiseWeight x : ℂ) * P x * (ternaryNoiseScore k x : ℂ)) = _
    rw [map_sum]
    simp [Complex.mul_im,Complex.mul_re]
  simp only [Complex.normSq_apply, ← pow_two, hRe,hIm, Finset.sum_add_distrib,
    ternarySite_real_parseval, mul_add]

theorem ternaryComplexSite_active_le (P : Fin 3 → ℂ) (hP : ∀ x, ‖P x‖ = 1) (a : Fin 3) :
    (∑ k, if k ≠ 0 then Complex.normSq (ternaryComplexSiteCoeff P k) else 0) ≤
      ∑ x, ternaryNoiseWeight x * ‖P x - P a‖^2 := by
  let A := ternaryComplexSiteCoeff P 0
  have hA : A = ∑ x, (ternaryNoiseWeight x : ℂ) * P x := by
    simp [A,ternaryComplexSiteCoeff,ternaryNoiseScore]
  have H : ∀ x, Complex.normSq (P x) = 1 := by
    intro x
    rw [← Complex.sq_norm, hP x, one_pow]
  have hn : ∑ x : Fin 3, ternaryNoiseWeight x = 1 := by simp [ternaryNoiseWeight]
  have htotal : ∑ k, Complex.normSq (ternaryComplexSiteCoeff P k) = 1 := by
    simp only [ternaryComplexSite_normSq_total, H, mul_one, hn]
  have hrem : (∑ k, if k ≠ 0 then Complex.normSq (ternaryComplexSiteCoeff P k) else 0) =
      1 - Complex.normSq A := by
    rw [← htotal, ← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : Fin 3))]
    simp [A, Fin.sum_univ_three]
    ring
  rw [hrem]
  have hs : 0 ≤ Complex.normSq (A - P a) := Complex.normSq_nonneg _
  have hre : A.re = ∑ x, ternaryNoiseWeight x * (P x).re := by
    rw [hA]
    change Complex.reAddGroupHom (∑ x : Fin 3, (ternaryNoiseWeight x : ℂ) * P x) = _
    rw [map_sum]
    simp [Complex.mul_re]
  have him : A.im = ∑ x, ternaryNoiseWeight x * (P x).im := by
    rw [hA]
    change Complex.imAddGroupHom (∑ x : Fin 3, (ternaryNoiseWeight x : ℂ) * P x) = _
    rw [map_sum]
    simp [Complex.mul_im]
  calc
    _ ≤ 1 - Complex.normSq A + Complex.normSq (A - P a) := by linarith only [hs]
    _ = _ := by
      rw [Complex.normSq_sub, H a, Complex.mul_re, Complex.conj_re, Complex.conj_im, hre, him]
      simp only [Complex.sq_norm,Complex.normSq_sub,H,Complex.mul_re,Complex.conj_re,
        Complex.conj_im, mul_sub, mul_add,Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.sum_mul, hn, Fin.sum_univ_three]
      ring

theorem ternaryWordDegree_expectation {n : ℕ} (w : Fin n → Fin 3 → ℝ)
    (hw : ∀ i, ∑ k, w i k = 1) :
    (∑ k : Fin n → Fin 3, (ternaryWordDegree k : ℝ) * ∏ i, w i (k i)) =
      ∑ i, ∑ k, if k ≠ 0 then w i k else 0 := by
  classical
  have hdeg (k : Fin n → Fin 3) :
      (ternaryWordDegree k : ℝ) = ∑ i, if k i ≠ 0 then (1 : ℝ) else 0 := by
    unfold ternaryWordDegree
    rw [Finset.card_eq_sum_ones]
    push_cast
    rw [Finset.sum_filter]
  simp only [hdeg, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  let v (i : Fin n) (k : Fin 3) : ℝ :=
    (if i = j then (if k ≠ 0 then 1 else 0) else 1) * w i k
  have he (k : Fin n → Fin 3) :
      (if k j ≠ 0 then (1 : ℝ) else 0) * ∏ i, w i (k i) = ∏ i, v i (k i) := by
    unfold v
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [Fintype.prod_eq_single j]
    · simp
    · intro i hi
      simp [hi]
  simp only [he, ← Fintype.prod_sum]
  rw [Fintype.prod_eq_single j]
  · simp [v, ite_mul]
  · intro i hi
    simp [v,hi,hw i]

 
theorem ternary_product_phase_degree_tail {n : ℕ} (P : Fin n → Fin 3 → ℂ)
    (hP : ∀ i x, ‖P i x‖ = 1) (a : Fin 3) (D : ℕ) :
    (∑ k : Fin n → Fin 3, if D < ternaryWordDegree k then
      Complex.normSq (ternaryComplexWordCoeff (fun x => ∏ i, P i (x i)) k) else 0) ≤
      (∑ i, ∑ x, ternaryNoiseWeight x * ‖P i x - P i a‖^2) / ((D : ℝ)+1) := by
  classical
  let w (i : Fin n) (k : Fin 3) := Complex.normSq (ternaryComplexSiteCoeff (P i) k)
  have hw (i : Fin n) : ∑ k, w i k = 1 := by
    unfold w
    rw [ternaryComplexSite_normSq_total]
    simp [← Complex.sq_norm, hP, ternaryNoiseWeight]
  have hc (k : Fin n → Fin 3) :
      Complex.normSq (ternaryComplexWordCoeff (fun x => ∏ i, P i (x i)) k) =
        ∏ i, w i (k i) := by
    rw [ternaryComplexWordCoeff_product]
    exact map_prod Complex.normSq _ _
  refine (le_div_iff₀ (by positivity : 0 < (D : ℝ)+1)).mpr ?_
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ k : Fin n → Fin 3, (ternaryWordDegree k : ℝ) * ∏ i, w i (k i) := by
      apply Finset.sum_le_sum
      intro k _
      have hn : 0 ≤ ∏ i, w i (k i) := Finset.prod_nonneg fun _ _ => Complex.normSq_nonneg _
      rw [hc]
      split_ifs with hk
      · rw [mul_comm]
        apply mul_le_mul_of_nonneg_right _ hn
        exact_mod_cast (Nat.succ_le_of_lt hk)
      · rw [zero_mul]
        positivity
    _ = _ := ternaryWordDegree_expectation w hw
    _ ≤ _ := Finset.sum_le_sum fun i _ => ternaryComplexSite_active_le (P i) (hP i) a

 
theorem ternary_circle_phase_degree_tail {n : ℕ} (A : Fin n → Fin 3 → AddCircle (1 : ℝ))
    (a : Fin 3) (ha : ∀ i, A i a = 0) (D : ℕ) :
    (∑ k : Fin n → Fin 3, if D < ternaryWordDegree k then
      Complex.normSq (ternaryComplexWordCoeff
        (fun x => ∏ i, (AddCircle.toCircle (A i (x i)) : ℂ)) k) else 0) ≤
      ((2*Real.pi)^2 * ∑ i, ∑ x, ternaryNoiseWeight x * ‖A i x‖^2) / ((D : ℝ)+1) := by
  refine (ternary_product_phase_degree_tail (fun i x => (AddCircle.toCircle (A i x) : ℂ))
      (fun _ _ => Circle.norm_coe _) a D).trans ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  simp only [Finset.mul_sum,ha]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro x _
  have h := pow_le_pow_left₀ (norm_nonneg _) (unit_circle_chord_le_two_pi_norm (A i x)) 2
  have hw : 0 ≤ ternaryNoiseWeight x := by norm_num [ternaryNoiseWeight]
  have hzero : (AddCircle.toCircle (0 : AddCircle (1 : ℝ)) : ℂ) = 1 := by
    change (AddCircle.toCircle ((0 : ℝ) : AddCircle (1 : ℝ)) : ℂ) = 1
    rw [AddCircle.toCircle_apply_mk,Circle.coe_exp]
    simp
  simp only [hzero]
  rw [← mul_left_comm, ← mul_pow]
  exact mul_le_mul_of_nonneg_left h hw

end Green17
end

-- Green17/TensorScores.lean
section
open scoped BigOperators

namespace Green17

 
noncomputable def tensorScoreCoeff {I K A : Type*}
    [Fintype I] [DecidableEq I] [Fintype A]
    (dual : I → K → A → ℂ) (f : (I → A) → ℂ) (k : I → K) : ℂ :=
  ∑ y : I → A, (∏ i, dual i (k i) (y i)) * f y

 
noncomputable def tensorScoreMode {I K A S : Type*}
    [Fintype I] [DecidableEq I] [Fintype A]
    (score dual : I → K → A → ℂ) (role : I → S → A)
    (f : (I → A) → ℂ) (k : I → K) (x : I → S) : ℂ :=
  tensorScoreCoeff dual f k * ∏ i, score i (k i) (role i (x i))

 
noncomputable def scoreSupport {I K : Type*} [Fintype I]
    [DecidableEq K] (zero : K) (k : I → K) : Finset I :=
  Finset.univ.filter (fun i => k i ≠ zero)

 
theorem sum_tensorScoreMode_eq {I K A S : Type*}
    [Fintype I] [DecidableEq I] [Fintype K] [Fintype A] [DecidableEq A]
    (score dual : I → K → A → ℂ) (role : I → S → A)
    (f : (I → A) → ℂ)
    (hdual : ∀ i a b, ∑ k, score i k a * dual i k b = if a = b then 1 else 0)
    (x : I → S) :
    ∑ k : I → K, tensorScoreMode score dual role f k x = f (fun i => role i (x i)) := by
  classical
  let r (i : I) := role i (x i)
  unfold tensorScoreMode tensorScoreCoeff
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hpoint (y : I → A) (k : I → K) :
      ((∏ i, dual i (k i) (y i)) * f y) * ∏ i, score i (k i) (role i (x i)) =
        f y * ∏ i, score i (k i) (r i) * dual i (k i) (y i) := by
    rw [Finset.prod_mul_distrib]
    dsimp [r]
    ring
  have houter (y : I → A) :
      (∑ k : I → K, f y * ∏ i, score i (k i) (r i) * dual i (k i) (y i)) =
        f y * ∏ i, (if r i = y i then 1 else 0) := by
    rw [← Finset.mul_sum]
    have hten := Fintype.prod_sum (fun (i : I) (a : K) =>
      score i a (r i) * dual i a (y i))
    rw [← hten]
    simp only [hdual]
  simp only [hpoint, houter]
  rw [Finset.sum_eq_single r]
  · simp [r]
  · intro y _ hyr
    obtain ⟨i, hi⟩ : ∃ i, r i ≠ y i := by
      by_contra! hc
      exact hyr (funext hc).symm
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), mul_zero]
  · simp

 
theorem tensorScoreMode_orthogonal {I K A S : Type*}
    [Fintype I] [DecidableEq I] [Fintype A] [Fintype S]
    (score dual : I → K → A → ℂ) (role : I → S → A)
    (w : I → S → ℝ) (f : (I → A) → ℂ)
    (hortho : ∀ i a b, a ≠ b →
      ∑ s, (w i s : ℂ) * (score i a (role i s) * star (score i b (role i s))) = 0)
    (k l : I → K) (hne : k ≠ l) :
    ∑ x : I → S, (coordinateProductWeight w x : ℂ) *
      (tensorScoreMode score dual role f k x *
        star (tensorScoreMode score dual role f l x)) = 0 := by
  classical
  let Kc := tensorScoreCoeff dual f k
  let Lc := tensorScoreCoeff dual f l
  have hpoint (x : I → S) : (coordinateProductWeight w x : ℂ) *
      (tensorScoreMode score dual role f k x *
        star (tensorScoreMode score dual role f l x)) =
      (Kc * star Lc) * ∏ i, (w i (x i) : ℂ) *
        (score i (k i) (role i (x i)) * star (score i (l i) (role i (x i)))) := by
    rw [tensorScoreMode, tensorScoreMode, coordinateProductWeight]
    push_cast
    rw [star_mul, star_prod, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    change _ =
      (tensorScoreCoeff dual f k * star (tensorScoreCoeff dual f l)) * _
    ring
  simp only [hpoint]
  rw [← Finset.mul_sum]
  have hten := Fintype.prod_sum (fun (i : I) (s : S) =>
    (w i s : ℂ) * (score i (k i) (role i s) * star (score i (l i) (role i s))))
  rw [← hten]
  obtain ⟨i, hi⟩ : ∃ i, k i ≠ l i := by
    by_contra! h
    exact hne (funext h)
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (hortho i _ _ hi), mul_zero]

 
theorem tensorScoreMode_depends_on_support {I K A S : Type*}
    [Fintype I] [DecidableEq I] [DecidableEq K] [Fintype A]
    (score dual : I → K → A → ℂ) (role : I → S → A)
    (f : (I → A) → ℂ) (zero : K)
    (hzero : ∀ i a, score i zero a = 1) (k : I → K)
    (x y : I → S) (hxy : ∀ i ∈ scoreSupport zero k, x i = y i) :
    tensorScoreMode score dual role f k x = tensorScoreMode score dual role f k y := by
  unfold tensorScoreMode
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  by_cases h : k i = zero
  · simp [h, hzero]
  · exact congrArg (fun z => score i (k i) (role i z)) (hxy i (by simp [scoreSupport, h]))

end Green17
end

-- Green17/TernaryScores.lean
section
open Filter
open scoped BigOperators Topology

namespace Green17

 
abbrev TernaryAtom := Fin 3 × Bool

 
def ternaryRole (j : Fin 3) (a : TernaryAtom) : Fin 3 :=
  a.1 + if a.2 then j else 0

 
def ternaryScore (k x : Fin 3) : ℂ :=
  if k = 0 then 1 else
    if k = 1 then if x = 0 then 1 else if x = 1 then -1 else 0
    else if x = 2 then -2 else 1

 
noncomputable def ternaryDual (k x : Fin 3) : ℂ :=
  ternaryScore k x / (if k = 0 then 3 else if k = 1 then 2 else 6)

 
noncomputable def ternaryWeight (_ : TernaryAtom) : ℝ := 1 / 6

theorem ternaryWeight_nonneg (a : TernaryAtom) : 0 ≤ ternaryWeight a := by
  norm_num [ternaryWeight]

theorem sum_ternaryWeight : ∑ a : TernaryAtom, ternaryWeight a = 1 := by
  rw [Fintype.sum_prod_type]
  norm_num [ternaryWeight, Fin.sum_univ_three, Fintype.sum_bool]

theorem ternaryScore_zero (x : Fin 3) : ternaryScore 0 x = 1 := by
  simp [ternaryScore]

 
theorem ternary_score_dual_complete (x y : Fin 3) :
    ∑ k : Fin 3, ternaryScore k x * ternaryDual k y =
      if x = y then 1 else 0 := by
  fin_cases x <;> fin_cases y <;>
    norm_num [Fin.sum_univ_three, ternaryScore, ternaryDual]

 
theorem ternary_role_score_orthogonal (j k l : Fin 3) (hkl : k ≠ l) :
    ∑ a : TernaryAtom, (ternaryWeight a : ℂ) *
      (ternaryScore k (ternaryRole j a) * star (ternaryScore l (ternaryRole j a))) = 0 := by
  rw [Fintype.sum_prod_type]
  fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [Fin.sum_univ_three, Fintype.sum_bool, ternaryWeight,
      ternaryScore, ternaryRole, Complex.star_def, map_ofNat] at *

 
def TernaryScoreDegreeLE {n : ℕ} (D : ℕ) (f : (Fin n → Fin 3) → ℂ) : Prop :=
  ∀ k : Fin n → Fin 3, D < (scoreSupport 0 k).card →
    tensorScoreCoeff (fun _ => ternaryDual) f k = 0

 
noncomputable def ternaryPullbackMode {n : ℕ} (j : Fin 3)
    (f : (Fin n → Fin 3) → ℂ) (k : Fin n → Fin 3) (x : Fin n → TernaryAtom) : ℂ :=
  tensorScoreMode (fun _ => ternaryScore) (fun _ => ternaryDual) (fun _ => ternaryRole j) f k x

theorem ternaryPullbackMode_orthogonal {n : ℕ} (j : Fin 3)
    (f : (Fin n → Fin 3) → ℂ) (k l : Fin n → Fin 3) (hne : k ≠ l) :
    ∑ x : Fin n → TernaryAtom, (coordinateProductWeight (fun _ => ternaryWeight) x : ℂ) *
      (ternaryPullbackMode j f k x * star (ternaryPullbackMode j f l x)) = 0 :=
  tensorScoreMode_orthogonal _ _ _ _ _ (fun _ => ternary_role_score_orthogonal j) _ _ hne

theorem ternaryPullbackMode_eq_of_agree {n : ℕ} (j : Fin 3)
    (f : (Fin n → Fin 3) → ℂ) (k : Fin n → Fin 3) (x y : Fin n → TernaryAtom)
    (hxy : ∀ i ∈ scoreSupport 0 k, x i = y i) :
    ternaryPullbackMode j f k x = ternaryPullbackMode j f k y :=
  tensorScoreMode_depends_on_support _ _ _ _ _ (fun _ => ternaryScore_zero) _ _ _ hxy

 
theorem sum_ternaryPullbackMode_degree {n : ℕ} (D : ℕ) (j : Fin 3)
    (f : (Fin n → Fin 3) → ℂ) (hf : TernaryScoreDegreeLE D f) (x : Fin n → TernaryAtom) :
    ∑ k ∈ (Finset.univ : Finset (Fin n → Fin 3)).filter
      (fun k => (scoreSupport 0 k).card ≤ D), ternaryPullbackMode j f k x =
        f (fun i => ternaryRole j (x i)) := by
  classical
  calc
    _ = ∑ k : Fin n → Fin 3, ternaryPullbackMode j f k x := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro k _ hk
      unfold ternaryPullbackMode tensorScoreMode
      rw [hf k (by simpa using hk), zero_mul]
    _ = _ := sum_tensorScoreMode_eq _ _ _ _ (fun _ => ternary_score_dual_complete) _

 
theorem ternary_mixed_moment_tendsto_zero {J : Type*} [Fintype J]
    (F : Filter ℕ) (N : ℕ → ℕ) (roles : J → Fin 3)
    (z : (n : ℕ) → Fin (N n) → TernaryAtom → ℂ)
    (f : (n : ℕ) → J → (Fin (N n) → Fin 3) → ℂ)
    (D : ℕ) (hD : ∀ n j, TernaryScoreDegreeLE D (f n j))
    (G : (J → ℂ) → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hz : ∀ n i a, ‖z n i a‖ ≤ 1) (hG : ∀ v, ‖G v‖ ≤ 1)
    (hLip : ∀ a b, ‖G a - G b‖ ≤ C * Real.sqrt (∑ j, ‖a j - b j‖ ^ 2))
    (hescape : Tendsto (fun n => ∑ i, (1 -
      ‖∑ a : TernaryAtom, (ternaryWeight a : ℂ) * z n i a‖)) F atTop)
    (B : ℝ) (hbudget : ∀ᶠ n in F, (∑ j, ∑ x : Fin (N n) → TernaryAtom,
      coordinateProductWeight (fun _ => ternaryWeight) x *
        ‖f n j (fun i => ternaryRole (roles j) (x i))‖ ^ 2) ≤ B) :
    Tendsto (fun n => ∑ x : Fin (N n) → TernaryAtom,
      ((coordinateProductWeight (fun _ => ternaryWeight) x : ℂ) *
        coordinateProductPhase (z n) x) *
      G (fun j => f n j (fun i => ternaryRole (roles j) (x i)))) F (𝓝 0) := by
  classical
  let sup (n : ℕ) (_ : J) (a : Fin (N n) → Fin 3) := scoreSupport 0 a
  let m (n : ℕ) (_ : J) : Finset (Fin (N n) → Fin 3) :=
    ((Finset.univ : Finset (Fin (N n) → Fin 3)).filter
      (fun k => (scoreSupport 0 k).card ≤ D))
  let w (n : ℕ) : Fin (N n) → TernaryAtom → ℝ := fun _ => ternaryWeight
  let md (n : ℕ) (j : J) := ternaryPullbackMode (roles j) (f n j)
  have hs (n : ℕ) (j : J) (x : Fin (N n) → TernaryAtom) :
      (∑ a ∈ m n j, md n j a x) = f n j (fun i => ternaryRole (roles j) (x i)) :=
    sum_ternaryPullbackMode_degree D (roles j) (f n j) (hD n j) x
  have ho (n : ℕ) (j : J) (a : Fin (N n) → Fin 3) (_ha : a ∈ m n j)
      (b : Fin (N n) → Fin 3) (_hb : b ∈ m n j) (hne : a ≠ b) :
      ∑ x : Fin (N n) → TernaryAtom, (coordinateProductWeight (w n) x : ℂ) *
        (md n j a x * star (md n j b x)) = 0 :=
    ternaryPullbackMode_orthogonal (roles j) (f n j) a b hne
  have hsup (n : ℕ) (j : J) (a : Fin (N n) → Fin 3) (ha : a ∈ m n j) :
      (sup n j a).card ≤ D := (Finset.mem_filter.mp ha).2
  have hB : ∀ᶠ n in F, (∑ i, mixedCoordinateInfluence (w n) (m n) (md n) (sup n) i) ≤
      (D : ℝ) * B := by
    filter_upwards [hbudget] with n hn
    have hbase := mixed_coordinate_influence_budget (w n) (m n) (md n) (sup n) D
      (fun _ => ternaryWeight_nonneg) (hsup n)
    refine hbase.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    calc
      _ = ∑ j, ∑ x : Fin (N n) → TernaryAtom, coordinateProductWeight (w n) x *
        ‖f n j (fun i => ternaryRole (roles j) (x i))‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro j hj
        simpa only [hs n j] using
          (weighted_sq_norm_sum_orthogonal Finset.univ (m n j) (coordinateProductWeight (w n))
            (md n j) (ho n j)).symm
      _ ≤ _ := hn
  let d (n : ℕ) (i : Fin (N n)) := 1 - ‖∑ a : TernaryAtom, (w n i a : ℂ) * z n i a‖
  let infl (n : ℕ) := mixedCoordinateInfluence (w n) (m n) (md n) (sup n)
  have h_nonneg (n : ℕ) (i : Fin (N n)) : 0 ≤ d n i := by
    apply sub_nonneg.mpr
    calc
      _ ≤ ∑ a, ‖(w n i a : ℂ) * z n i a‖ := norm_sum_le _ _
      _ ≤ ∑ a, w n i a := by
        apply Finset.sum_le_sum
        intro a ha
        have hw : 0 ≤ w n i a := ternaryWeight_nonneg a
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw]
        exact mul_le_of_le_one_right hw (hz n i a)
      _ = 1 := sum_ternaryWeight
  have h_le_one (n : ℕ) (i : Fin (N n)) : d n i ≤ 1 :=
    sub_le_self _ (norm_nonneg _)
  have h_infl_nonneg (n : ℕ) (i : Fin (N n)) : 0 ≤ infl n i := by
    unfold infl mixedCoordinateInfluence
    apply Finset.sum_nonneg
    intro j hj
    apply Finset.sum_nonneg
    intro a ha
    split
    · exact Finset.sum_nonneg fun x _ => mul_nonneg
        (Finset.prod_nonneg fun k _ => ternaryWeight_nonneg (x k)) (sq_nonneg _)
    · exact le_refl 0
  have hh := tendsto_zero_of_coordinate_deletion_bound F N d infl h_nonneg h_le_one
    h_infl_nonneg hescape ((D : ℝ) * B) hB
    (fun n => tensorMixedMoment (w n) (z n) (m n) (md n) G) C hC
    (fun n u => norm_tensor_mixed_moment_le_deleted (w n) (z n) (m n) (md n)
      (sup n) u G C hC (fun _ => ternaryWeight_nonneg) (fun _ => sum_ternaryWeight)
      (hz n) hG hLip (ho n)
      (fun j a _ x y hxy => ternaryPullbackMode_eq_of_agree (roles j) (f n j) a x y hxy))
  simpa only [tensorMixedMoment, hs] using hh

end Green17
end

-- Green17/PhaseSpectralModes.lean
section
open scoped BigOperators Topology
namespace Green17.PhaseHaar
open Green17 MeasureTheory Filter
open Classical

variable {X : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
variable (μ : Measure X) [IsProbabilityMeasure μ]

theorem finitePi_integral_eq_weight_sum {n : ℕ} (g : (Fin n → X) → ℝ) :
    (∫ x, g x ∂(Measure.pi fun _ : Fin n => μ)) =
      ∑ x, coordinateProductWeight (fun _ d => μ.real {d}) x * g x := by
  rw [integral_fintype Integrable.of_finite]
  apply Finset.sum_congr rfl
  intro x _
  rw [Measure.real,Measure.pi_singleton,ENNReal.toReal_prod,smul_eq_mul]
  rfl

theorem finitePi_weight_total {n : ℕ} :
    (∑ x : Fin n → X, coordinateProductWeight (fun _ d => μ.real {d}) x) = 1 := by
  simpa using (finitePi_integral_eq_weight_sum μ (fun _ : Fin n → X => 1)).symm

omit [MeasurableSingletonClass X] [IsProbabilityMeasure μ] in
theorem weighted_role_pullback {n : ℕ} (r : X → Fin 3)
    (hr : ∀ a : Fin 3, (∑ x : X, if r x = a then μ.real {x} else 0) = ternaryNoiseWeight a)
    (g : (Fin n → Fin 3) → ℝ) :
    (∑ x : Fin n → X, coordinateProductWeight (fun _ d => μ.real {d}) x *
      g (fun i => r (x i))) = ∑ u, tensorWordMass ternaryNoiseWeight u * g u := by
  unfold coordinateProductWeight
  rw [product_word_role_marginal (fun (_ : Fin n) (x : X) => μ.real {x}) r g]
  simp [hr,tensorWordMass]

omit [MeasurableSingletonClass X] [IsProbabilityMeasure μ] in
theorem weighted_role_pullback_complex {n : ℕ} (r : X → Fin 3)
    (hr : ∀ a : Fin 3, (∑ x : X, if r x = a then μ.real {x} else 0) = ternaryNoiseWeight a)
    (g : (Fin n → Fin 3) → ℂ) :
    (∑ x : Fin n → X, (coordinateProductWeight (fun _ d => μ.real {d}) x : ℂ) *
      g (fun i => r (x i))) = ∑ u, (tensorWordMass ternaryNoiseWeight u : ℂ) * g u := by
  apply Complex.ext
  · simp only [Complex.re_sum,Complex.re_ofReal_mul]
    exact weighted_role_pullback μ r hr (fun u => (g u).re)
  · simp only [Complex.im_sum,Complex.im_ofReal_mul]
    exact weighted_role_pullback μ r hr (fun u => (g u).im)

theorem complexTernaryMode_support {n : ℕ} (k x y : Fin n → Fin 3)
    (h : ∀ i ∈ Finset.univ.filter (fun i => k i ≠ 0), x i = y i) :
    complexTernaryMode k x = complexTernaryMode k y := by
  unfold complexTernaryMode ternaryWordScore
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  by_cases hk : k i = 0
  · simp [hk,ternaryNoiseScore]
  · rw [h i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩)]

omit [MeasurableSingletonClass X] [IsProbabilityMeasure μ] in
theorem pulled_normalized_modes_orthogonal {n : ℕ} (r : X → Fin 3)
    (hr : ∀ a : Fin 3, (∑ x : X, if r x = a then μ.real {x} else 0) = ternaryNoiseWeight a)
    (f : (Fin n → Fin 3) → ℂ) (k l : Fin n → Fin 3) (hne : k ≠ l) :
    ∑ x : Fin n → X, (coordinateProductWeight (fun _ d => μ.real {d}) x : ℂ) *
      ((complexTernaryCoeff f k * complexTernaryMode k (fun i => r (x i))) *
        star (complexTernaryCoeff f l * complexTernaryMode l (fun i => r (x i)))) = 0 := by
  rw [weighted_role_pullback_complex μ r hr (fun u =>
    (complexTernaryCoeff f k * complexTernaryMode k u) *
      star (complexTernaryCoeff f l * complexTernaryMode l u))]
  have h := complexTernaryMode_orthogonal k l
  rw [ite_eq_right hne] at h
  unfold finiteWeightedInner at h
  simp only [star_mul]
  calc
    _ = (complexTernaryCoeff f k * star (complexTernaryCoeff f l)) *
      ∑ u, (tensorWordMass ternaryNoiseWeight u : ℂ) *
        (complexTernaryMode k u * star (complexTernaryMode l u)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [h,mul_zero]

abbrev SpectralIndex (N : ℕ → ℕ) := (n : ℕ) × (Fin (N n) → Fin 3)

theorem ternaryDegreeProject_energy_le {n : ℕ} (D : ℕ) (f : (Fin n → Fin 3) → ℂ) :
    (∑ x, tensorWordMass ternaryNoiseWeight x * ‖ternaryDegreeProject D f x‖^2) ≤
      ∑ x, tensorWordMass ternaryNoiseWeight x * ‖f x‖^2 := by
  rw [ternaryProject_norm,← ternaryComplexEnergy_parseval]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun _ _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))

omit [MeasurableSingletonClass X] [IsProbabilityMeasure μ] in

 
theorem exists_ternary_projection_featureModes {J : Type*} [Fintype J]
    (U : Ultrafilter ℕ) (N : ℕ → ℕ) (r : J → X → Fin 3)
    (hr : ∀ j (a : Fin 3), (∑ x : X, if r j x = a then μ.real {x} else 0) = ternaryNoiseWeight a)
    (D : ℕ) (f : ∀ n, J → (Fin (N n) → Fin 3) → ℂ) (B : ℝ)
    (hB : ∀ᶠ n in (U : Filter ℕ), (∑ j, ∑ u, tensorWordMass ternaryNoiseWeight u * ‖f n j u‖^2) ≤ B) :
    ∃ A : FeatureModes U N μ J (SpectralIndex N),
      ∀ n j x, A.eval n x j = ternaryDegreeProject D (f n j) (fun i => r j (x i)) := by
  let emb (n : ℕ) : (Fin (N n) → Fin 3) ↪ SpectralIndex N :=
    ⟨fun a => ⟨n,a⟩,fun _ _ h => eq_of_heq (Sigma.mk.inj h).2⟩
  let pull (n : ℕ) := Function.invFun (emb n)
  have hp (n : ℕ) (k : Fin (N n) → Fin 3) : pull n (emb n k) = k :=
    Function.leftInverse_invFun (emb n).injective k
  let M (n : ℕ) (_ : J) : Finset (SpectralIndex N) :=
    (Finset.univ.filter (fun k : Fin (N n) → Fin 3 => ternaryWordDegree k ≤ D)).map (emb n)
  let V (n : ℕ) (j : J) (b : SpectralIndex N) (x : Fin (N n) → X) : ℂ :=
    complexTernaryCoeff (f n j) (pull n b) *
      complexTernaryMode (pull n b) (fun i => r j (x i))
  let S (n : ℕ) (_ : J) (b : SpectralIndex N) : Finset (Fin (N n)) :=
    Finset.univ.filter fun i => pull n b i ≠ 0
  have hev (n : ℕ) (j : J) (x : Fin (N n) → X) :
      (∑ b ∈ M n j, V n j b x) = ternaryDegreeProject D (f n j) (fun i => r j (x i)) := by
    unfold M
    rw [Finset.sum_map]
    simp only [V,hp,ternaryDegreeProject]
  have hOrth (n : ℕ) (j : J) (a : SpectralIndex N) (ha : a ∈ M n j)
      (b : SpectralIndex N) (hb : b ∈ M n j) (hne : a ≠ b) :
      ∑ x : Fin (N n) → X, (coordinateProductWeight (fun _ d => μ.real {d}) x : ℂ) *
        (V n j a x * star (V n j b x)) = 0 := by
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨b,_,rfl⟩ := Finset.mem_map.mp hb
    simp only [V,hp]
    exact pulled_normalized_modes_orthogonal μ (r j) (hr j) _ _ _ (fun h => hne (congrArg (emb n) h))
  have hDep (n : ℕ) (j : J) (b : SpectralIndex N) (_ : b ∈ M n j)
      (x y : Fin (N n) → X) (ha : ∀ i ∈ S n j b, x i = y i) :
      V n j b x = V n j b y := by
    unfold V
    rw [complexTernaryMode_support _ _ _ (fun i hi => congrArg (r j) (ha i hi))]
  have hd (n : ℕ) (j : J) (b : SpectralIndex N) (hb : b ∈ M n j) :
      (S n j b).card ≤ D := by
    obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp hb
    simpa only [S,hp,ternaryWordDegree] using (Finset.mem_filter.mp hk).2
  have hInfluence : ∀ᶠ n in (U : Filter ℕ), (∑ i, mixedCoordinateInfluence
      (fun _ d => μ.real {d}) (M n) (V n) (S n) i) ≤ (D : ℝ)*B := by
    filter_upwards [hB] with n hn
    refine (mixed_coordinate_influence_budget (fun _ d => μ.real {d}) (M n) (V n) (S n) D
      (fun _ _ => measureReal_nonneg) (hd n)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    refine (Finset.sum_le_sum (fun j _ => ?_)).trans hn
    rw [← weighted_sq_norm_sum_orthogonal Finset.univ (M n j) _ (V n j) (hOrth n j)]
    simp_rw [hev]
    rw [weighted_role_pullback μ (r j) (hr j) (fun u => ‖ternaryDegreeProject D (f n j) u‖^2)]
    exact ternaryDegreeProject_energy_le D (f n j)
  exact ⟨⟨M,V,S,hOrth,hDep,(D : ℝ)*B,hInfluence⟩,hev⟩

end Green17.PhaseHaar
end

-- Green17/PhaseFeatureMeanDistance.lean
section
open scoped BigOperators
namespace Green17.PhaseHaar
open Green17 MeasureTheory

theorem weighted_mean_le_sqrt_second {X : Type*} [Fintype X] (w f : X → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hw1 : ∑ x, w x = 1) :
    (∑ x, w x*f x) ≤ Real.sqrt (∑ x, w x*(f x)^2) := by
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := fun x => w x*f x) (f := w) (g := fun x => w x*(f x)^2)
    (fun x _ => hw x) (fun x _ => mul_nonneg (hw x) (sq_nonneg _))
    (fun x _ => le_of_eq (by ring))
  rw [hw1,one_mul] at h
  exact Real.le_sqrt_of_sq_le h

theorem integral_feature_dist_le_l2 {X J : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [Fintype J] (μ : Measure X) [IsProbabilityMeasure μ]
    {n : ℕ} (f g : (Fin n → X) → (J → ℂ)) :
    (∫ x, dist (f x) (g x) ∂(Measure.pi fun _ : Fin n => μ)) ≤
      ∑ j : J, Real.sqrt (∑ x : Fin n → X,
        coordinateProductWeight (fun _ d => μ.real {d}) x * ‖f x j-g x j‖^2) := by
  rw [finitePi_integral_eq_weight_sum μ]
  let w (x : Fin n → X) := coordinateProductWeight (fun _ d => μ.real {d}) x
  have hw (x : Fin n → X) : 0 ≤ w x := Finset.prod_nonneg fun _ _ => measureReal_nonneg
  have hw1 : ∑ x, w x = 1 := finitePi_weight_total μ
  calc
    _ ≤ ∑ x : Fin n → X, w x * ∑ j, dist (f x j) (g x j) := by
      apply Finset.sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ (hw x)
      apply (dist_pi_le_iff (Finset.sum_nonneg fun _ _ => dist_nonneg)).mpr
      exact fun j => Finset.single_le_sum (fun _ _ => dist_nonneg) (Finset.mem_univ j)
    _ = ∑ j, ∑ x : Fin n → X, w x * dist (f x j) (g x j) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j _
      simpa only [dist_eq_norm] using weighted_mean_le_sqrt_second w
        (fun x => dist (f x j) (g x j)) hw hw1

end Green17.PhaseHaar
end

-- Green17/PhaseProjectionApproximation.lean
section
open scoped BigOperators Topology
namespace Green17.PhaseHaar
open Green17 MeasureTheory Filter
open Classical

theorem complexTernaryCoeff_eq_wordCoeff {n : ℕ} (f : (Fin n → Fin 3) → ℂ)
    (k : Fin n → Fin 3) :
    complexTernaryCoeff f k = ternaryComplexWordCoeff f k := by
  unfold complexTernaryCoeff finiteWeightedInner ternaryComplexWordCoeff
  simp [complexTernaryMode,mul_assoc]

theorem ternaryDegreeProject_error_eq_tail {n : ℕ} (D : ℕ) (f : (Fin n → Fin 3) → ℂ) :
    (∑ x, tensorWordMass ternaryNoiseWeight x * ‖f x - ternaryDegreeProject D f x‖^2) =
      ∑ k : Fin n → Fin 3, if D < ternaryWordDegree k then Complex.normSq (ternaryComplexWordCoeff f k) else 0 := by
  let g (x : Fin n → Fin 3) := f x - ternaryDegreeProject D f x
  change (∑ x, tensorWordMass ternaryNoiseWeight x * ‖g x‖^2) = _
  rw [← ternaryComplexEnergy_parseval g]
  apply Finset.sum_congr rfl
  intro k _
  have h : complexTernaryCoeff g k = complexTernaryCoeff f k -
      complexTernaryCoeff (ternaryDegreeProject D f) k := by
    simp [complexTernaryCoeff,finiteWeightedInner,g,sub_mul,mul_sub,Finset.sum_sub_distrib]
  rw [← complexTernaryCoeff_norm_sq,h]
  simp only [complexTernaryCoeff,ternaryProject_inner_mode]
  by_cases hk : ternaryWordDegree k ≤ D
  · simp [hk,not_lt_of_ge]
  · simpa only [hk,ite_false,sub_zero,lt_of_not_ge hk,ite_true,Complex.sq_norm,complexTernaryCoeff] using
      congrArg Complex.normSq (complexTernaryCoeff_eq_wordCoeff f k)

theorem ternaryCircle_phase_l2_projection_error {n : ℕ}
    (A : Fin n → Fin 3 → AddCircle (1 : ℝ)) (a : Fin 3) (ha : ∀ i, A i a = 0) (D : ℕ) :
    let P (x : Fin n → Fin 3) := ∏ i, (AddCircle.toCircle (A i (x i)) : ℂ)
    (∑ x, tensorWordMass ternaryNoiseWeight x * ‖P x-ternaryDegreeProject D P x‖^2) ≤
      ((2*Real.pi)^2 * ∑ i, ∑ x, ternaryNoiseWeight x * ‖A i x‖^2) / ((D : ℝ)+1) := by
  dsimp only
  rw [ternaryDegreeProject_error_eq_tail]
  exact ternary_circle_phase_degree_tail A a ha D

 
theorem circle_phase_features_have_modes {X J : Type*} [Fintype X] [Fintype J]
    [MeasurableSpace X] [MeasurableSingletonClass X] (μ : Measure X) [IsProbabilityMeasure μ]
    (U : Ultrafilter ℕ) (N : ℕ → ℕ) (r : J → X → Fin 3)
    (hr : ∀ j (a : Fin 3), (∑ x : X, if r j x = a then μ.real {x} else 0) = ternaryNoiseWeight a)
    (A : ∀ n, J → Fin (N n) → Fin 3 → AddCircle (1 : ℝ))
    (a : Fin 3) (ha : ∀ n j i, A n j i a = 0)
    (B : ℝ) (_hB : 0 ≤ B)
    (hE : ∀ᶠ n in (U : Filter ℕ), ∀ j, (∑ i, ∑ x, ternaryNoiseWeight x * ‖A n j i x‖^2) ≤ B)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : FeatureModes U N μ J (SpectralIndex N), ∀ᶠ n in (U : Filter ℕ),
      (∫ x : Fin (N n) → X, dist
        (fun j => ∏ i, (AddCircle.toCircle (A n j i (r j (x i))) : ℂ)) (Q.eval n x)
          ∂(Measure.pi fun _ => μ)) < ε := by
  let P (n : ℕ) (j : J) (x : Fin (N n) → Fin 3) : ℂ :=
    ∏ i, (AddCircle.toCircle (A n j i (x i)) : ℂ)
  let η := ε / ((Fintype.card J : ℝ)+1)
  have hη : 0 < η := by positivity
  let C := (2*Real.pi)^2 * B
  obtain ⟨D,hD⟩ := exists_nat_gt (C/η^2)
  have htail : C/((D : ℝ)+1) ≤ η^2 := by
    apply (div_le_iff₀ (by positivity : 0 < (D : ℝ)+1)).mpr
    have H := (div_lt_iff₀ (sq_pos_of_pos hη)).mp hD
    linarith [sq_nonneg η]
  have hb : ∀ᶠ n in (U : Filter ℕ), (∑ j, ∑ u, tensorWordMass ternaryNoiseWeight u * ‖P n j u‖^2) ≤
      Fintype.card J := by
    apply Filter.Eventually.of_forall
    intro n
    have hW : ∑ u : Fin (N n) → Fin 3, tensorWordMass ternaryNoiseWeight u = 1 := by
      unfold tensorWordMass
      rw [← Fintype.prod_sum (fun _ : Fin (N n) => ternaryNoiseWeight)]
      simp [ternaryNoiseWeight]
    simp [P,norm_prod,Circle.norm_coe,hW]
  obtain ⟨Q,hQ⟩ := exists_ternary_projection_featureModes μ U N r hr D P _ hb
  refine ⟨Q,?_⟩
  filter_upwards [hE] with n hn
  have hcoord (j : J) :
      (∑ x : Fin (N n) → X, coordinateProductWeight (fun _ d => μ.real {d}) x *
        ‖P n j (fun i => r j (x i))-Q.eval n x j‖^2) ≤ η^2 := by
    simp only [hQ]
    rw [weighted_role_pullback μ (r j) (hr j) (fun u => ‖P n j u-ternaryDegreeProject D (P n j) u‖^2)]
    refine (ternaryCircle_phase_l2_projection_error (A n j) a (ha n j) D).trans ?_
    apply le_trans _ htail
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left (hn j) (sq_nonneg _)
  apply (integral_feature_dist_le_l2 μ _ _).trans_lt
  calc
    _ ≤ ∑ _j : J, η := Finset.sum_le_sum fun j _ =>
      (Real.sqrt_le_sqrt (hcoord j)).trans_eq (Real.sqrt_sq hη.le)
    _ < ε := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      dsimp [η]
      rw [← mul_div_assoc]
      apply (div_lt_iff₀ (by positivity : (0 : ℝ) < Fintype.card J + 1)).mpr
      nlinarith

 
theorem mixed_phase_and_low_features_have_modes {X J : Type*} [Fintype X] [Fintype J]
    [MeasurableSpace X] [MeasurableSingletonClass X] (μ : Measure X) [IsProbabilityMeasure μ]
    (U : Ultrafilter ℕ) (N : ℕ → ℕ) (r : J → X → Fin 3)
    (hr : ∀ j (a : Fin 3), (∑ x : X, if r j x = a then μ.real {x} else 0) = ternaryNoiseWeight a)
    (f : ∀ n, J → (Fin (N n) → Fin 3) → ℂ) (D₀ : ℕ) (B E : ℝ)
    (hB : ∀ᶠ n in (U : Filter ℕ), (∑ j, ∑ u, tensorWordMass ternaryNoiseWeight u * ‖f n j u‖^2) ≤ B)
    (hshape : ∀ᶠ n in (U : Filter ℕ), ∀ j,
      (∀ k, D₀ < ternaryWordDegree k → complexTernaryCoeff (f n j) k = 0) ∨
      ∃ (A : Fin (N n) → Fin 3 → AddCircle (1 : ℝ)) (a : Fin 3),
        (∀ i, A i a = 0) ∧
        (∑ i, ∑ x, ternaryNoiseWeight x * ‖A i x‖^2) ≤ E ∧
        f n j = fun x => ∏ i, (AddCircle.toCircle (A i (x i)) : ℂ))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : FeatureModes U N μ J (SpectralIndex N), ∀ᶠ n in (U : Filter ℕ),
      (∫ x : Fin (N n) → X, dist (fun j => f n j (fun i => r j (x i))) (Q.eval n x)
        ∂(Measure.pi fun _ => μ)) < ε := by
  let η := ε / ((Fintype.card J : ℝ)+1)
  have hη : 0 < η := by positivity
  let C := (2*Real.pi)^2 * E
  obtain ⟨d,hd⟩ := exists_nat_gt (C/η^2)
  let D := max D₀ d
  have htail : C/((D : ℝ)+1) ≤ η^2 := by
    apply (div_le_iff₀ (by positivity : 0 < (D : ℝ)+1)).mpr
    have H := (div_lt_iff₀ (sq_pos_of_pos hη)).mp hd
    have hh : (d : ℝ) ≤ (D : ℝ) := by exact_mod_cast le_max_right D₀ d
    nlinarith [mul_nonneg (sub_nonneg.mpr hh) (sq_nonneg η)]
  obtain ⟨Q,hQ⟩ := exists_ternary_projection_featureModes μ U N r hr D f _ hB
  refine ⟨Q,?_⟩
  filter_upwards [hshape] with n hn
  have hcoord (j : J) :
      (∑ x : Fin (N n) → X, coordinateProductWeight (fun _ d => μ.real {d}) x *
        ‖f n j (fun i => r j (x i))-Q.eval n x j‖^2) ≤ η^2 := by
    simp only [hQ]
    rw [weighted_role_pullback μ (r j) (hr j) (fun u => ‖f n j u-ternaryDegreeProject D (f n j) u‖^2)]
    rcases hn j with hlow | ⟨A,a,ha,hA,hf⟩
    · rw [ternaryDegreeProject_error_eq_tail]
      have hzero (k : Fin (N n) → Fin 3) :
          (if D < ternaryWordDegree k then Complex.normSq (ternaryComplexWordCoeff (f n j) k) else 0) = 0 := by
        split_ifs with hk
        · rw [← complexTernaryCoeff_eq_wordCoeff,hlow k ((le_max_left D₀ d).trans_lt hk)]
          exact map_zero _
        · rfl
      simpa only [hzero,Finset.sum_const_zero] using sq_nonneg η
    · rw [hf]
      refine (ternaryCircle_phase_l2_projection_error A a ha D).trans ?_
      apply le_trans _ htail
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left hA (sq_nonneg _)
  apply (integral_feature_dist_le_l2 μ _ _).trans_lt
  calc
    _ ≤ ∑ _j : J, η := Finset.sum_le_sum fun j _ =>
      (Real.sqrt_le_sqrt (hcoord j)).trans_eq (Real.sqrt_sq hη.le)
    _ < ε := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      dsimp [η]
      rw [← mul_div_assoc]
      apply (div_lt_iff₀ (by positivity : (0 : ℝ) < Fintype.card J + 1)).mpr
      nlinarith

end Green17.PhaseHaar
end

-- Green17/TernaryPhaseSupportLaw.lean
section
open scoped BigOperators
namespace Green17.PhaseHaar
open Green17 MeasureTheory CharacteristicRefinement

def ternaryPhaseSupport : Set (Fin 3 → Fin 3) :=
  {x | ternaryAtomSupport (x 0) (x 1) (x 2)}

instance : DecidablePred (· ∈ ternaryPhaseSupport) :=
  fun x => inferInstanceAs (Decidable (ternaryAtomSupport (x 0) (x 1) (x 2)))

def ternaryPhaseSupportEquiv : TernaryAtom ≃ ternaryPhaseSupport where
  toFun t := ⟨fun j => ternaryRole j t, by
    rcases t with ⟨x,b⟩
    cases b <;> simp [ternaryPhaseSupport,ternaryAtomSupport,ternaryRole]⟩
  invFun x := (x.val 0,decide (x.val 1 ≠ x.val 0))
  left_inv t := by
    rcases t with ⟨x,b⟩
    cases b <;> fin_cases x <;> decide
  right_inv x := by
    apply Subtype.ext
    funext j
    have h : ternaryAtomSupport (x.val 0) (x.val 1) (x.val 2) := x.property
    rcases h with ⟨hy,hz⟩ | ⟨hy,hz⟩
    · fin_cases j <;> simp [ternaryRole,hy,hz]
    · fin_cases j <;> simp [ternaryRole,hy,hz]

noncomputable def ternaryPhaseProbability : ProbabilityMeasure ternaryPhaseSupport :=
  empiricalProbability ternaryWeight ternaryWeight_nonneg sum_ternaryWeight ternaryPhaseSupportEquiv

theorem ternaryPhaseProbability_atom (t : ternaryPhaseSupport) :
    (ternaryPhaseProbability : Measure ternaryPhaseSupport).real {t} = 1/6 := by
  rcases ternaryPhaseSupportEquiv.surjective t with ⟨a,rfl⟩
  unfold ternaryPhaseProbability Measure.real
  rw [empiricalProbability_toReal _ _ _ _ (measurableSet_singleton _)]
  simp only [Set.mem_singleton_iff,ternaryPhaseSupportEquiv.injective.eq_iff,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true,ternaryWeight]

theorem ternaryPhaseProbability_full_support (t : ternaryPhaseSupport) :
    0 < (ternaryPhaseProbability : Measure ternaryPhaseSupport).real {t} := by
  rw [ternaryPhaseProbability_atom]
  norm_num

theorem ternaryPhaseProbability_uniform_role (j a : Fin 3) :
    (∑ t : ternaryPhaseSupport, if t.val j = a then
      (ternaryPhaseProbability : Measure ternaryPhaseSupport).real {t} else 0) =
      ternaryNoiseWeight a := by
  simp only [ternaryPhaseProbability_atom]
  have H : (∑ t : ternaryPhaseSupport, if t.val j = a then (1/6 : ℝ) else 0) =
      ∑ u : TernaryAtom, if ternaryRole j u = a then (1/6 : ℝ) else 0 := by
    apply Fintype.sum_equiv ternaryPhaseSupportEquiv.symm
    intro x
    have h : ternaryRole j (ternaryPhaseSupportEquiv.symm x) = x.val j :=
      congrArg (fun t : ternaryPhaseSupport => t.val j) (ternaryPhaseSupportEquiv.apply_symm_apply x)
    rw [h]
  rw [H,Fintype.sum_prod_type]
  fin_cases j <;> fin_cases a <;> norm_num [Fin.sum_univ_three, Fintype.sum_bool,
    ternaryRole,ternaryNoiseWeight]

end Green17.PhaseHaar
end

-- Green17/RawPrefixHitting.lean
section
open MeasureTheory Set
open scoped ENNReal
namespace Green17.PrefixHitting

 
theorem sameSetHit_prod_discreteDiagonal
    {A B Ω Ξ : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [Countable B] [MeasurableSingletonClass B] [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (μ : Measure A) (β : Measure B) [SFinite β] (ν : Measure Ω) (ξ : Measure Ξ) [SFinite ξ]
    (X : Fin 3 → Ω → A) (Y : Fin 3 → Ξ → B)
    (hX : ∀ W : Set A, MeasurableSet W → 0 < μ W →
      0 < ν {x | ∀ j, X j x ∈ W})
    (hY : ∀ b, 0 < ξ {y | ∀ j, Y j y = b})
    (D : Set (A × B)) (hD : MeasurableSet D) (hp : 0 < (μ.prod β) D) :
    0 < (ν.prod ξ) {q | ∀ j, (X j q.1,Y j q.2) ∈ D} := by
  classical
  let W (b : B) := {a | (a,b) ∈ D}
  have hW (b) : MeasurableSet (W b) :=
    hD.preimage (measurable_id.prodMk measurable_const)
  have hUnion : (⋃ b, W b ×ˢ ({b} : Set B)) = D := by
    ext p
    simp only [mem_iUnion,mem_prod,mem_singleton_iff,W,mem_setOf_eq]
    exact ⟨by rintro ⟨b,h,hb⟩; simpa only [← hb] using h, fun h => ⟨p.2,h,rfl⟩⟩
  have hpos := exists_measure_pos_of_not_measure_iUnion_null (μ := μ.prod β)
    (show (μ.prod β) (⋃ b, W b ×ˢ ({b} : Set B)) ≠ 0 by rw [hUnion]; exact hp.ne')
  obtain ⟨b,hb⟩ := hpos
  rw [Measure.prod_prod] at hb
  have hb' : 0 < μ (W b) := by
    by_contra! h
    rw [nonpos_iff_eq_zero.mp h, zero_mul] at hb
    exact (lt_irrefl _ hb)
  let H := {x | ∀ j, X j x ∈ W b}
  let E := {y | ∀ j, Y j y = b}
  have he : 0 < (ν.prod ξ) (H ×ˢ E) := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_pos (hX _ (hW b) hb').ne' (hY b).ne'
  apply he.trans_le (measure_mono ?_)
  intro q hq j
  have heq := hq.2 j
  have hmem := hq.1 j
  change (X j q.1,b) ∈ D at hmem
  simpa only [heq] using hmem

open PhaseHaar

theorem ternaryRawPrefix_diagonal_mass (n : ℕ) (w : Fin n → Fin 3) :
    (Measure.pi (fun _ : Fin n => (ternaryPhaseProbability : Measure ternaryPhaseSupport)))
      {x | ∀ j : Fin 3, (fun i => (x i).val j) = w} = (1/6 : ℝ≥0∞)^n := by
  let z (i : Fin n) : ternaryPhaseSupport :=
    ⟨fun _ => w i, Or.inl ⟨rfl,rfl⟩⟩
  have he : {x : Fin n → ternaryPhaseSupport | ∀ j : Fin 3, (fun i => (x i).val j) = w} = {z} := by
    ext x
    constructor
    · intro hx
      apply mem_singleton_iff.mpr
      funext i
      apply Subtype.ext
      funext j
      exact congrFun (hx j) i
    · intro hx
      rcases mem_singleton_iff.mp hx with rfl
      intro j
      rfl
  rw [he,Measure.pi_singleton]
  have ha (i : Fin n) : (ternaryPhaseProbability : Measure ternaryPhaseSupport) {z i} = (1/6 : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← Measure.real, ternaryPhaseProbability_atom]
    norm_num [ENNReal.ofReal_div_of_pos]
  simp only [ha,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

end Green17.PrefixHitting
end

-- Green17/InfiniteRawPrefix.lean
section
open MeasureTheory ProbabilityTheory Set
namespace Green17.PrefixHitting

variable {B : Type*} [MeasurableSpace B] (μ : Measure B) [IsProbabilityMeasure μ]

def rawPrefix (n : ℕ) (x : ℕ → B) : Fin n → B := fun i => x i.val
def rawTail (n : ℕ) (x : ℕ → B) : {i : ℕ // n ≤ i} → B := fun i => x i.val

theorem measurable_rawPrefix (n : ℕ) : Measurable (rawPrefix (B := B) n) :=
  Measurable.of_eval fun _ => measurable_pi_apply _
theorem measurable_rawTail (n : ℕ) : Measurable (rawTail (B := B) n) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

 
theorem infiniteRawPrefix_map (n : ℕ) :
    (Measure.infinitePi (fun _ : ℕ => μ)).map (rawPrefix n) = Measure.pi (fun _ : Fin n => μ) := by
  have h := iIndepFun_infinitePi (P := fun _ : ℕ => μ) (X := fun _ b => b) (fun _ => measurable_id)
  have hi := iIndepFun.precomp (g := (Fin.val : Fin n → ℕ)) Fin.val_injective h
  have he := hi.map_fun_eq_pi_map (fun i => (measurable_pi_apply i.val).aemeasurable)
  change (Measure.infinitePi (fun _ : ℕ => μ)).map (fun (x : ℕ → B) (i : Fin n) => x i.val) = _
  simpa only [Measure.infinitePi_map_eval] using he

 
theorem infiniteRawPrefix_independent (n : ℕ) :
    IndepFun (rawPrefix n) (rawTail n) (Measure.infinitePi fun _ : ℕ => μ) := by
  let o := (inferInstance : MeasurableSpace (ℕ → B))
  let E (i : ℕ) := MeasurableSpace.comap (fun x : ℕ → B => x i) inferInstance
  have hE : ∀ i, E i ≤ o := fun i => (measurable_pi_apply i).comap_le
  have hind : iIndep E (Measure.infinitePi fun _ : ℕ => μ) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => μ) (X := fun _ b => b) (fun _ => measurable_id)
  have hd : Disjoint {i : ℕ | i < n} {i : ℕ | n ≤ i} := by
    rw [Set.disjoint_left]
    exact fun _ h₁ h₂ => (Nat.not_lt_of_le h₂) h₁
  have hin := indep_iSup_of_disjoint hE hind hd
  change Indep (MeasurableSpace.comap (rawPrefix (B := B) n) inferInstance)
    (MeasurableSpace.comap (rawTail (B := B) n) inferInstance) _
  rw [show MeasurableSpace.comap (rawPrefix (B := B) n) inferInstance = ⨆ i : Fin n, E i.val
      from MeasurableSpace.comap_process_pi _,
      show MeasurableSpace.comap (rawTail (B := B) n) inferInstance = ⨆ i : {i : ℕ // n ≤ i}, E i.val
      from MeasurableSpace.comap_process_pi _]
  apply indep_of_indep_of_le hin
  · exact iSup_le fun i => le_iSup_of_le i.val (le_iSup_of_le i.isLt le_rfl)
  · exact iSup_le fun i => le_iSup_of_le i.val (le_iSup_of_le i.property le_rfl)

def rawJoin (n : ℕ) (z : (Fin n → B) × ({i : ℕ // n ≤ i} → B)) (i : ℕ) : B :=
  if h : i < n then z.1 ⟨i,h⟩ else z.2 ⟨i, Nat.le_of_not_gt h⟩

theorem measurable_rawJoin (n : ℕ) : Measurable (rawJoin (B := B) n) := by
  apply Measurable.of_eval
  intro i
  by_cases h : i < n
  · simpa only [rawJoin,dite_eq_left h,Function.comp_def] using
      (measurable_pi_apply (⟨i,h⟩ : Fin n)).comp measurable_fst
  · simpa only [rawJoin,dite_eq_right h,Function.comp_def] using
      (measurable_pi_apply (⟨i,Nat.le_of_not_gt h⟩ : {i : ℕ // n ≤ i})).comp measurable_snd

theorem rawJoin_recovers (n : ℕ) (x : ℕ → B) :
    rawJoin n (rawPrefix n x,rawTail n x) = x := by
  funext i
  unfold rawJoin
  split <;> rfl

end Green17.PrefixHitting
end

-- Green17/RawTerminalRoles.lean
section
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators
namespace Green17.PhaseHaar
open Green17.PrefixHitting

def rawRole (j : Fin 3) (x : ternaryPhaseSupport) : Fin 3 := x.val j

theorem measurable_rawRole (j : Fin 3) : Measurable (rawRole j) := measurable_of_finite _

theorem rawRole_atomMass (j a : Fin 3) :
    ((ternaryPhaseProbability : Measure ternaryPhaseSupport).map (rawRole j)).real {a} =
      ternaryNoiseWeight a := by
  rw [map_measureReal_apply (measurable_rawRole j) (measurableSet_singleton _)]
  classical
  let s := Finset.univ.filter (fun x : ternaryPhaseSupport => rawRole j x = a)
  have he : (s : Set ternaryPhaseSupport) = rawRole j ⁻¹' {a} := by
    ext x
    simp [s]
  rw [← he, ← sum_measureReal_singleton]
  unfold s
  rw [Finset.sum_filter]
  exact ternaryPhaseProbability_uniform_role j a

noncomputable def rawSingleMarginal :=
  (ternaryPhaseProbability : Measure ternaryPhaseSupport).map (rawRole 0)

instance : IsProbabilityMeasure rawSingleMarginal :=
  (Measure.isProbabilityMeasure_map_iff (measurable_rawRole 0).aemeasurable).mpr inferInstance

theorem rawRole_sameMarginal (j : Fin 3) :
    (ternaryPhaseProbability : Measure ternaryPhaseSupport).map (rawRole j) = rawSingleMarginal := by
  apply MeasureTheory.ext_iff_measureReal_singleton.mpr
  intro a
  simp only [rawSingleMarginal,rawRole_atomMass]

def rawWordRole (j : Fin 3) (x : ℕ → ternaryPhaseSupport) (i : ℕ) : Fin 3 := rawRole j (x i)

theorem measurable_rawWordRole (j : Fin 3) : Measurable (rawWordRole j) :=
  Measurable.of_eval fun i => (measurable_rawRole j).comp (measurable_pi_apply i)

noncomputable def rawJointWordLaw : Measure (ℕ → ternaryPhaseSupport) :=
  Measure.infinitePi (fun _ : ℕ => (ternaryPhaseProbability : Measure ternaryPhaseSupport))

noncomputable def rawMarginalWordLaw : Measure (ℕ → Fin 3) :=
  Measure.infinitePi (fun _ : ℕ => rawSingleMarginal)

instance : IsProbabilityMeasure rawJointWordLaw := inferInstanceAs
  (IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ => (ternaryPhaseProbability : Measure ternaryPhaseSupport)))
instance : IsProbabilityMeasure rawMarginalWordLaw := inferInstanceAs
  (IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ => rawSingleMarginal))

theorem measurePreserving_rawWordRole (j : Fin 3) :
    MeasurePreserving (rawWordRole j) rawJointWordLaw rawMarginalWordLaw := by
  refine ⟨measurable_rawWordRole j,?_⟩
  unfold rawWordRole rawJointWordLaw rawMarginalWordLaw
  rw [Measure.infinitePi_map_pi _ (fun _ => measurable_rawRole j)]
  simp_rw [rawRole_sameMarginal]

end Green17.PhaseHaar
end
