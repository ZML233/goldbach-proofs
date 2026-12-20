import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.PolylogPrimeHyperbola
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.DivisorGraphSupport
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SubsequencePositiveEnergy
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.EndpointFullArcLaw
import Mathlib.Data.Rat.Lemmas
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.EndpointSplitAverage
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.GraphResidueNormalization
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.TwoFormLocalBound
import Conjectures.EmberEdisonNumberTheory.OaiDickmanBrunUpperSieve.JointDickman.Arithmetic.RequiredPrimeSubset
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.ConditionalPrimeParameters
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.ColumnResponseMean
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.RemainderFailureWeight
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LogScaleComparison
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LargeLowNumericAddition
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LargeAdditionWindow

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/PolylogMultiplicativeSum.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset

lemma prime_log_bilinear_as_product (f : ArithmeticFunction ℝ) (N : ℕ) (θ : ℝ) :
    primeLogBilinear f N θ =
      ∑ p ∈ Nat.primesLE N, ∑ m ∈ Ioc 0 (N/p),
        (f p*Real.log p:ℂ)*(f m:ℂ)*additivePhase (θ*p*m) := by
  unfold primeLogBilinear
  apply sum_congr rfl
  intro p hp
  apply sum_congr rfl
  intro m hm
  simp only [Complex.ofReal_mul,Nat.cast_mul]
  rw [show (p:ℝ)*m*θ=θ*p*m by ring]
  ring

lemma prime_log_coefficient_bound (f : ArithmeticFunction ℝ) (hb : ∀ n, |f n| ≤ 1)
    (p : ℕ) : ‖(f p*Real.log p:ℂ)‖ ≤ Real.log p := by
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.log_natCast_nonneg p)]
  exact (mul_le_mul_of_nonneg_right (hb p) (Real.log_natCast_nonneg p)).trans_eq (one_mul _)

theorem prime_log_bilinear_polylog_bound : ∃ C : ℝ, 0 < C ∧
    ∀ (f : ArithmeticFunction ℝ) (N B q a : ℕ),
    (∀ n, |f n| ≤ 1) → 2 ≤ B → B^20 ≤ N → 0 < q → a.Coprime q →
    Real.log N ≤ 3*(B:ℝ) → (B:ℝ)^12 ≤ q → (q:ℝ) ≤ N/(B:ℝ)^8 →
    ‖primeLogBilinear f N ((a:ℝ)/q)‖ ≤ C*N*(1+Real.log B) := by
  obtain ⟨C,hC,hbound⟩ := polylog_prime_hyperbola_bound
  refine ⟨C,hC,?_⟩
  intro f N B q a hb hB hBN hq ha hlog hqlo hqhi
  rw [prime_log_bilinear_as_product]
  apply hbound (fun p => (f p*Real.log p:ℂ)) (fun m => (f m:ℂ))
    N B q a hB hBN hq ha hlog hqlo hqhi
  · exact fun p _ => prime_log_coefficient_bound f hb p
  · intro m
    simpa only [Complex.norm_real,Real.norm_eq_abs] using hb m


theorem squarefree_rational_polylog_sum_bound : ∃ C : ℝ, 0 < C ∧
    ∀ (f : ArithmeticFunction ℝ), f.IsMultiplicative → (∀ n, |f n| ≤ 1) →
    (∀ n, ¬Squarefree n → f n=0) → ∀ (N B q a : ℕ),
    2 ≤ B → B^20 ≤ N → 0 < q → a.Coprime q → Real.log N ≤ 3*(B:ℝ) →
    (B:ℝ)^12 ≤ q → (q:ℝ) ≤ N/(B:ℝ)^8 →
    ‖∑ n ∈ Ioc 0 N, (f n:ℂ)*additivePhase ((n:ℝ)*((a:ℝ)/q))‖ ≤
      C*N*(1+Real.log B)/Real.log N := by
  obtain ⟨C₀,hC₀,hreduce⟩ := squarefree_sum_prime_bilinear_bound
  obtain ⟨C₁,hC₁,hbilinear⟩ := prime_log_bilinear_polylog_bound
  refine ⟨C₀+C₁,by positivity,?_⟩
  intro f hf hb hs N B q a hB hBN hq ha hlog hqlo hqhi
  have hB0 : 0 < B := by omega
  have hN : 0 < N := lt_of_lt_of_le (pow_pos hB0 20) hBN
  have hN1 : (1:ℝ) < N := by
    have hpow : 1 < B^20 := Nat.one_lt_pow (by norm_num) hB
    exact_mod_cast hpow.trans_le hBN
  have hlogN : 0 < Real.log N := Real.log_pos hN1
  have hlogB : 0 ≤ Real.log B := Real.log_nonneg (by exact_mod_cast (show 1 ≤ B by omega))
  have h := hreduce f hf hb hs N hN ((a:ℝ)/q)
  have hbili := hbilinear f N B q a hb hB hBN hq ha hlog hqlo hqhi
  apply (le_div_iff₀ hlogN).mpr
  have hm : C₀*(N:ℝ) ≤ C₀*N*(1+Real.log B) := by
    nlinarith [mul_nonneg (mul_nonneg hC₀.le (Nat.cast_nonneg N)) hlogB]
  nlinarith

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/AdditivePhaseVariation.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset

lemma additivePhase_sub_one_norm_le (t : ℝ) :
    ‖additivePhase t-1‖ ≤ 2*Real.pi*|t| := by
  have he : additivePhase t = Complex.exp (Complex.I*((2*Real.pi*t:ℝ):ℂ)) := by
    unfold additivePhase
    congr 1
    push_cast
    ring
  rw [he]
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2*Real.pi*t)
  simpa [Real.norm_eq_abs,abs_mul,abs_of_pos Real.pi_pos] using h

lemma additivePhase_difference_norm_le (x y : ℝ) :
    ‖additivePhase x-additivePhase y‖ ≤ 2*Real.pi*|x-y| := by
  have he : additivePhase x = additivePhase y*additivePhase (x-y) := by
    rw [←additivePhase_add]
    congr 1
    ring
  rw [he,show additivePhase y*additivePhase (x-y)-additivePhase y =
    additivePhase y*(additivePhase (x-y)-1) by ring,norm_mul,norm_additivePhase,one_mul]
  exact additivePhase_sub_one_norm_le (x-y)

lemma bounded_partial_sums_weighted (z w : ℕ → ℂ) (N : ℕ) (T M L : ℝ)
    (hT : 0 ≤ T) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hz : ∀ k ≤ N, ‖∑ i ∈ range k, z i‖ ≤ T)
    (hw : ∀ i < N, ‖w i‖ ≤ M)
    (hd : ∀ i < N, ‖w (i+1)-w i‖ ≤ L) :
    ‖∑ i ∈ range N, w i*z i‖ ≤ T*(M+N*L) := by
  cases N with
  | zero => simpa using mul_nonneg hT hM
  | succ N =>
    rw [show (∑ i ∈ range (N+1), w i*z i) = ∑ i ∈ range (N+1), w i • z i by simp]
    rw [sum_range_by_parts]
    simp only [Nat.add_sub_cancel,smul_eq_mul]
    have hf : ‖w N*(∑ i ∈ range (N+1), z i)‖ ≤ M*T := by
      rw [norm_mul]
      exact mul_le_mul (hw N (by omega)) (hz (N+1) le_rfl) (norm_nonneg _) hM
    have hs : ‖∑ i ∈ range N, (w (i+1)-w i)*(∑ j ∈ range (i+1), z j)‖ ≤ (N:ℝ)*(L*T) := by
      apply (norm_sum_le _ _).trans
      calc
        _ ≤ ∑ _i ∈ range N, L*T := by
          apply sum_le_sum
          intro i hi
          rw [norm_mul]
          exact mul_le_mul (hd i (by have := mem_range.mp hi; omega))
            (hz (i+1) (by have := mem_range.mp hi; omega)) (norm_nonneg _) hL
        _ = _ := by simp
    have hh := (norm_sub_le _ _).trans (add_le_add hf hs)
    apply hh.trans
    push_cast
    nlinarith

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/NearbyAdditiveSums.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset

lemma sum_positive_as_shifted {R : Type*} [AddCommMonoid R] (f : ℕ → R) (N : ℕ) :
    (∑ n ∈ Ioc 0 N, f n) = ∑ i ∈ range N, f (i+1) := by
  have hi : Ioc 0 N = Ico 1 (N+1) := by
    ext n
    simp only [mem_Ioc,mem_Ico]
    omega
  rw [hi]
  symm
  simpa only [Nat.zero_add,Nat.Ico_zero_eq_range] using sum_Ico_add' f 0 N 1

theorem nearby_additive_sum_bound (f : ℕ → ℂ) (N : ℕ) (θ φ T : ℝ)
    (hT : 0 ≤ T)
    (hf : ∀ k ≤ N, ‖∑ n ∈ Ioc 0 k, f n*additivePhase ((n:ℝ)*φ)‖ ≤ T) :
    ‖∑ n ∈ Ioc 0 N, f n*additivePhase ((n:ℝ)*θ)‖ ≤
      T*(1+2*Real.pi*N*|θ-φ|) := by
  let z := fun i : ℕ => f (i+1)*additivePhase (((i+1:ℕ):ℝ)*φ)
  let w := fun i : ℕ => additivePhase (((i+1:ℕ):ℝ)*(θ-φ))
  have hz (k : ℕ) (hk : k ≤ N) : ‖∑ i ∈ range k, z i‖ ≤ T := by
    simpa only [sum_positive_as_shifted] using hf k hk
  have hw (i : ℕ) (_hi : i < N) : ‖w i‖ ≤ 1 := (norm_additivePhase _).le
  have hd (i : ℕ) (_hi : i < N) : ‖w (i+1)-w i‖ ≤ 2*Real.pi*|θ-φ| := by
    apply (additivePhase_difference_norm_le _ _).trans_eq
    congr 2
    push_cast
    ring
  have he : (∑ n ∈ Ioc 0 N, f n*additivePhase ((n:ℝ)*θ)) =
      ∑ i ∈ range N, w i*z i := by
    rw [sum_positive_as_shifted]
    apply sum_congr rfl
    intro i hi
    dsimp [w,z]
    rw [show (((i+1:ℕ):ℝ)*θ) = (((i+1:ℕ):ℝ)*(θ-φ))+(((i+1:ℕ):ℝ)*φ) by ring,
      additivePhase_add]
    ring
  rw [he]
  have h := bounded_partial_sums_weighted z w N T 1 (2*Real.pi*|θ-φ|)
    hT zero_le_one (by positivity) hz hw hd
  convert h using 1
  ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/SummedLocalErrors.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

theorem sum_sqrt_product_bound {ι : Type*} (S : Finset ι) (A D : ι → ℝ)
    (hA : ∀ i ∈ S, 0 ≤ A i) (hD : ∀ i ∈ S, 0 ≤ D i) :
    (∑ i ∈ S, Real.sqrt (A i)*Real.sqrt (D i)) ≤
      Real.sqrt (∑ i ∈ S, A i)*Real.sqrt (∑ i ∈ S, D i) := by
  have hh := sum_mul_sq_le_sq_mul_sq S (fun i => Real.sqrt (A i)) (fun i => Real.sqrt (D i))
  have ha : (∑ i ∈ S, Real.sqrt (A i)^2) = ∑ i ∈ S, A i :=
    sum_congr rfl (fun i hi => Real.sq_sqrt (hA i hi))
  have hd : (∑ i ∈ S, Real.sqrt (D i)^2) = ∑ i ∈ S, D i :=
    sum_congr rfl (fun i hi => Real.sq_sqrt (hD i hi))
  rw [ha,hd] at hh
  apply (sq_le_sq₀ (sum_nonneg (fun i _ => by positivity)) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (sum_nonneg hA),Real.sq_sqrt (sum_nonneg hD)]
  exact hh

theorem sum_local_product_errors {ι : Type*} (S : Finset ι)
    (A R T : ι → ℝ) (E : ι → ℂ)
    (hA : ∀ i ∈ S, 0 ≤ A i) (hR : ∀ i ∈ S, 0 ≤ R i) (hT : ∀ i ∈ S, 0 ≤ T i)
    {U V : ℝ} (hV : 0 ≤ V)
    (he : ∀ i ∈ S, ‖E i‖ ≤ U*A i+
      V*(Real.sqrt (R i)*Real.sqrt (A i)+Real.sqrt (A i)*Real.sqrt (T i))) :
    ‖∑ i ∈ S, E i‖ ≤ U*(∑ i ∈ S, A i)+
      V*(Real.sqrt (∑ i ∈ S, R i)*Real.sqrt (∑ i ∈ S, A i)+
        Real.sqrt (∑ i ∈ S, A i)*Real.sqrt (∑ i ∈ S, T i)) := by
  calc
    _ ≤ ∑ i ∈ S, ‖E i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ S, (U*A i+V*(Real.sqrt (R i)*Real.sqrt (A i)+Real.sqrt (A i)*Real.sqrt (T i))) :=
      sum_le_sum he
    _ = U*(∑ i ∈ S, A i)+V*((∑ i ∈ S, Real.sqrt (R i)*Real.sqrt (A i))+
        (∑ i ∈ S, Real.sqrt (A i)*Real.sqrt (T i))) := by
      simp only [sum_add_distrib,mul_sum,mul_add]
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left
      (add_le_add (sum_sqrt_product_bound S R A hR hA) (sum_sqrt_product_bound S A T hA hT)) hV) _

theorem sum_local_product_errors_of_totals {ι : Type*} (S : Finset ι)
    (A R T : ι → ℝ) (E : ι → ℂ)
    (hA : ∀ i ∈ S, 0 ≤ A i) (hR : ∀ i ∈ S, 0 ≤ R i) (hT : ∀ i ∈ S, 0 ≤ T i)
    {U V D r : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V) (hD : 0 ≤ D) (_hr : 0 ≤ r)
    (hAt : ∑ i ∈ S, A i ≤ D) (hRt : ∑ i ∈ S, R i ≤ D*r)
    (hTt : ∑ i ∈ S, T i ≤ D*r)
    (he : ∀ i ∈ S, ‖E i‖ ≤ U*A i+
      V*(Real.sqrt (R i)*Real.sqrt (A i)+Real.sqrt (A i)*Real.sqrt (T i))) :
    ‖∑ i ∈ S, E i‖ ≤ D*(U+2*V*Real.sqrt r) := by
  have hsa := Real.sqrt_le_sqrt hAt
  have hsr := Real.sqrt_le_sqrt hRt
  have hst := Real.sqrt_le_sqrt hTt
  have hprod : Real.sqrt (D*r)*Real.sqrt D = D*Real.sqrt r := by
    rw [Real.sqrt_mul hD]
    calc
      _ = (Real.sqrt D)^2*Real.sqrt r := by ring
      _ = _ := by rw [Real.sq_sqrt hD]
  calc
    _ ≤ U*(∑ i ∈ S, A i)+
        V*(Real.sqrt (∑ i ∈ S, R i)*Real.sqrt (∑ i ∈ S, A i)+
          Real.sqrt (∑ i ∈ S, A i)*Real.sqrt (∑ i ∈ S, T i)) :=
      sum_local_product_errors S A R T E hA hR hT hV he
    _ ≤ U*D+V*(Real.sqrt (D*r)*Real.sqrt D+Real.sqrt D*Real.sqrt (D*r)) := by
      exact add_le_add (mul_le_mul_of_nonneg_left hAt hU)
        (mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul hsr hsa (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
          (mul_le_mul hsa hst (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) hV)
    _ = _ := by rw [mul_comm (Real.sqrt D),hprod]; ring

theorem sum_sqrt_product_of_totals {ι : Type*} (S : Finset ι) (A R : ι → ℝ)
    (hA : ∀ i ∈ S, 0 ≤ A i) (hR : ∀ i ∈ S, 0 ≤ R i)
    {D r : ℝ} (hD : 0 ≤ D) (hAt : ∑ i ∈ S, A i ≤ D)
    (hRt : ∑ i ∈ S, R i ≤ D*r) :
    (∑ i ∈ S, Real.sqrt (A i)*Real.sqrt (R i)) ≤ D*Real.sqrt r := by
  calc
    _ ≤ Real.sqrt (∑ i ∈ S, A i)*Real.sqrt (∑ i ∈ S, R i) :=
      sum_sqrt_product_bound S A R hA hR
    _ ≤ Real.sqrt D*Real.sqrt (D*r) :=
      mul_le_mul (Real.sqrt_le_sqrt hAt) (Real.sqrt_le_sqrt hRt)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by
      rw [Real.sqrt_mul hD]
      calc
        _ = (Real.sqrt D)^2*Real.sqrt r := by ring
        _ = _ := by rw [Real.sq_sqrt hD]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/IntegerRationalSum.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset
open scoped ComplexConjugate

lemma real_additive_sum_norm_neg (f : ℕ → ℝ) (S : Finset ℕ) (θ : ℝ) :
    ‖∑ n ∈ S, (f n:ℂ)*additivePhase ((n:ℝ)*(-θ))‖ =
      ‖∑ n ∈ S, (f n:ℂ)*additivePhase ((n:ℝ)*θ)‖ := by
  have he : conj (∑ n ∈ S, (f n:ℂ)*additivePhase ((n:ℝ)*θ)) =
      ∑ n ∈ S, (f n:ℂ)*additivePhase ((n:ℝ)*(-θ)) := by
    rw [map_sum]
    apply sum_congr rfl
    intro n hn
    rw [map_mul,Complex.conj_ofReal,additivePhase_conj,mul_neg]
  rw [←he,Complex.norm_conj]

theorem squarefree_integer_rational_polylog_sum_bound : ∃ C : ℝ, 0 < C ∧
    ∀ (f : ArithmeticFunction ℝ), f.IsMultiplicative → (∀ n, |f n| ≤ 1) →
    (∀ n, ¬Squarefree n → f n=0) → ∀ (N B q : ℕ) (u : ℤ),
    2 ≤ B → B^20 ≤ N → 0 < q → u.natAbs.Coprime q → Real.log N ≤ 3*(B:ℝ) →
    (B:ℝ)^12 ≤ q → (q:ℝ) ≤ N/(B:ℝ)^8 →
    ‖∑ n ∈ Ioc 0 N, (f n:ℂ)*additivePhase ((n:ℝ)*((u:ℝ)/q))‖ ≤
      C*N*(1+Real.log B)/Real.log N := by
  obtain ⟨C,hC,hbound⟩ := squarefree_rational_polylog_sum_bound
  refine ⟨C,hC,?_⟩
  intro f hf hb hs N B q u hB hBN hq hu hlog hqlo hqhi
  obtain ⟨a,rfl|rfl⟩ := Int.eq_nat_or_neg u
  · exact hbound f hf hb hs N B q a hB hBN hq (by simpa using hu) hlog hqlo hqhi
  · have h := hbound f hf hb hs N B q a hB hBN hq (by simpa using hu) hlog hqlo hqhi
    simpa only [Int.cast_neg,Int.cast_natCast,neg_div,real_additive_sum_norm_neg] using h

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/RationalPartialSums.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset

lemma bounded_real_additive_sum (f : ℕ → ℝ) (hf : ∀ n, |f n| ≤ 1) (N : ℕ) (θ : ℝ) :
    ‖∑ n ∈ Ioc 0 N, (f n:ℂ)*additivePhase ((n:ℝ)*θ)‖ ≤ N := by
  calc
    _ ≤ ∑ n ∈ Ioc 0 N, ‖(f n:ℂ)*additivePhase ((n:ℝ)*θ)‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Ioc 0 N, (1:ℝ) := by
      apply sum_le_sum
      intro n hn
      simpa only [norm_mul,norm_additivePhase,mul_one,Complex.norm_real,Real.norm_eq_abs] using hf n
    _ = _ := by simp

theorem squarefree_rational_uniform_partial_sums : ∃ C : ℝ, 0 < C ∧
    ∀ (f : ArithmeticFunction ℝ), f.IsMultiplicative → (∀ n, |f n| ≤ 1) →
    (∀ n, ¬Squarefree n → f n=0) → ∀ (N B q : ℕ) (u : ℤ),
    0 < N → 2 ≤ B → (80:ℝ)*Real.log B ≤ B →
    (B:ℝ)/2 ≤ Real.log N → Real.log N ≤ 3*(B:ℝ) →
    0 < q → u.natAbs.Coprime q → (B:ℝ)^12 ≤ q → (q:ℝ) ≤ N/(B:ℝ)^10 →
    ∀ M ≤ N, ‖∑ n ∈ Ioc 0 M, (f n:ℂ)*additivePhase ((n:ℝ)*((u:ℝ)/q))‖ ≤
      C*N*(1+Real.log B)/(B:ℝ) := by
  obtain ⟨C,hC,hbound⟩ := squarefree_integer_rational_polylog_sum_bound
  refine ⟨1+4*C,by positivity,?_⟩
  intro f hf hb hs N B q u hN hB hlogB hloglo hloghi hq hu hqlo hqhi M hMN
  have hNR : (0:ℝ) < N := by exact_mod_cast hN
  have hBR : (0:ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have hB1 : (1:ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by omega)
  have hlB : 0 ≤ Real.log B := Real.log_nonneg hB1
  let T := (N:ℝ)*(1+Real.log B)/(B:ℝ)
  have hT : 0 ≤ T := by dsimp [T]; positivity
  by_cases hsmall : (M:ℝ) ≤ (N:ℝ)/(B:ℝ)^2
  · have htriv := bounded_real_additive_sum f hb M ((u:ℝ)/q)
    have hscale : (N:ℝ)/(B:ℝ)^2 ≤ T := by
      dsimp [T]
      apply (div_le_div_iff₀ (pow_pos hBR 2) hBR).mpr
      have hBB : (B:ℝ) ≤ (B:ℝ)^2 := le_self_pow₀ hB1 (by norm_num : 2 ≠ 0)
      nlinarith [mul_nonneg hlB (sq_nonneg (B:ℝ))]
    have hCT : T ≤ (1+4*C)*T := by nlinarith
    convert htriv.trans (hsmall.trans (hscale.trans hCT)) using 1
    dsimp [T]
    ring
  have hMlo : (N:ℝ)/(B:ℝ)^2 ≤ M := (lt_of_not_ge hsmall).le
  have hMR : (0:ℝ) < M := (div_pos hNR (pow_pos hBR 2)).trans_le hMlo
  have hlogM : (B:ℝ)/4 ≤ Real.log M := by
    have hh := Real.log_le_log (div_pos hNR (pow_pos hBR 2)) hMlo
    rw [Real.log_div hNR.ne' (pow_ne_zero 2 hBR.ne'),Real.log_pow] at hh
    norm_num only [Nat.cast_ofNat] at hh
    linarith
  have hBM : B^20 ≤ M := by
    have hpow : (0:ℝ) < (B:ℝ)^20 := pow_pos hBR 20
    have hlogpow : Real.log ((B:ℝ)^20) ≤ Real.log M := by
      rw [Real.log_pow]
      norm_num only [Nat.cast_ofNat]
      linarith
    have he := (Real.log_le_log_iff hpow hMR).mp hlogpow
    exact_mod_cast he
  have hqM : (q:ℝ) ≤ (M:ℝ)/(B:ℝ)^8 := by
    calc
      _ ≤ (N:ℝ)/(B:ℝ)^10 := hqhi
      _ = ((N:ℝ)/(B:ℝ)^2)/(B:ℝ)^8 := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_right hMlo (pow_nonneg hBR.le 8)
  have hlogMhi : Real.log M ≤ 3*(B:ℝ) :=
    (Real.log_le_log hMR (by exact_mod_cast hMN)).trans hloghi
  have h := hbound f hf hb hs M B q u hB hBM hq hu hlogMhi hqlo hqM
  have hmain : C*M*(1+Real.log B)/Real.log M ≤ 4*C*T := by
    calc
      _ ≤ C*N*(1+Real.log B)/((B:ℝ)/4) := by
        apply div_le_div₀ (by positivity) (by gcongr) (by positivity) hlogM
      _ = _ := by dsimp [T]; ring
  have hCT : 4*C*T ≤ (1+4*C)*T := by nlinarith
  convert h.trans (hmain.trans hCT) using 1
  dsimp [T]
  ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/RationalCandidateRoots.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

noncomputable def shiftedCandidateRoot (b c : ℕ) (i : ℤ) : ℚ := (b : ℚ)/c-i

theorem shifted_numerator_coprime {b c : ℕ} (hbc : b.Coprime c) (i : ℤ) :
    ((b : ℤ)-i*c).natAbs.Coprime c := by
  change Int.gcd ((b : ℤ)-i*c) (c : ℤ) = 1
  rw [Int.gcd_sub_mul_right_left]
  simpa only [Int.gcd,Int.natAbs_natCast] using hbc

theorem shiftedCandidateRoot_fraction (b c : ℕ) (i : ℤ) (hc : c ≠ 0) :
    shiftedCandidateRoot b c i = (((b : ℤ)-i*c : ℤ) : ℚ)/(c : ℚ) := by
  unfold shiftedCandidateRoot
  push_cast
  have hcq : (c : ℚ) ≠ 0 := by exact_mod_cast hc
  field_simp


theorem shiftedCandidateRoot_injective {b c b' c' : ℕ} {i i' : ℤ}
    (hc : 0 < c) (hc' : 0 < c') (hbc : b.Coprime c) (hbc' : b'.Coprime c')
    (he : shiftedCandidateRoot b c i = shiftedCandidateRoot b' c' i') :
    c = c' ∧ (b' : ℤ) = b+(i'-i)*c := by
  rw [shiftedCandidateRoot_fraction b c i hc.ne',
    shiftedCandidateRoot_fraction b' c' i' hc'.ne'] at he
  have hr := Rat.div_int_inj (by exact_mod_cast hc : (0 : ℤ) < c)
    (by exact_mod_cast hc' : (0 : ℤ) < c')
    (by simpa only [Int.natAbs_natCast] using shifted_numerator_coprime hbc i)
    (by simpa only [Int.natAbs_natCast] using shifted_numerator_coprime hbc' i') he
  have hcc : c = c' := by exact_mod_cast hr.2
  refine ⟨hcc, ?_⟩
  subst c'
  linear_combination -hr.1


theorem translated_candidate_coefficient_ne_zero {b c : ℕ}
    (hbc : b.Coprime c) (hc : 1 < c) (t : ℤ) : (b : ℤ)+t*c ≠ 0 := by
  intro he
  have hg : Int.gcd ((b : ℤ)+t*c) (c : ℤ) = 1 := by
    rw [Int.gcd_add_mul_right_left]
    simpa only [Int.gcd,Int.natAbs_natCast] using hbc
  rw [he,Int.zero_gcd,Int.natAbs_natCast] at hg
  omega

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/CandidateRootGeometry.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

open Classical in
theorem mem_blockCandidatePool {B L M : ℕ} {τ C : ℝ} {S : Fin M → Finset ℕ}
    {e : BlockCandidateIndex M} :
    e ∈ blockCandidatePool B L M τ C S ↔
      e.2.1 ∈ endpointSplits B L τ C (S e.1.1) ∧
      e.2.2 ∈ endpointSplits B L τ C (S e.1.2) := by
  unfold blockCandidatePool
  constructor
  · intro h
    obtain ⟨ik,_,h⟩ := mem_biUnion.mp h
    obtain ⟨ab,hab,he⟩ := mem_image.mp h
    subst e
    simpa only [Finset.product_eq_sprod,mem_product] using hab
  · rintro ⟨hlo,hhi⟩
    apply mem_biUnion.mpr
    refine ⟨e.1,mem_univ _,mem_image.mpr ⟨e.2,?_,by cases e; rfl⟩⟩
    simpa only [Finset.product_eq_sprod,mem_product] using And.intro hlo hhi

open Classical in
theorem mem_blockCandidates {B L T H M : ℕ} {τ C : ℝ} {S : Fin M → Finset ℕ}
    {e : BlockCandidateIndex M} :
    e ∈ blockCandidates B L T H M τ C S ↔
      (e.2.1 ∈ endpointSplits B L τ C (S e.1.1) ∧
        e.2.2 ∈ endpointSplits B L τ C (S e.1.2)) ∧
      BlockCandidateAdmissible B L T H τ C e := by
  simp only [blockCandidates,mem_filter,mem_blockCandidatePool]

noncomputable def blockCandidateRoot {M : ℕ} (e : BlockCandidateIndex M) : ℚ :=
  shiftedCandidateRoot (candidateLow e) (candidateQuotient e) (e.1.1.val+1)


theorem blockCandidate_same_pair_root_unique {B L T H M : ℕ} {τ C : ℝ}
    {S : Fin M → Finset ℕ} (hS : ∀ i, S i ⊆ auxiliaryPrimes B)
    {e f : BlockCandidateIndex M}
    (he : e ∈ blockCandidates B L T H M τ C S)
    (hf : f ∈ blockCandidates B L T H M τ C S)
    (hpair : e.1 = f.1) (hroot : blockCandidateRoot e = blockCandidateRoot f) : e = f := by
  obtain ⟨hes,hea⟩ := mem_blockCandidates.mp he
  obtain ⟨hfs,hfa⟩ := mem_blockCandidates.mp hf
  obtain ⟨_,_,_,hec,herel,_,hecop,_⟩ := hea
  obtain ⟨_,_,_,hfc,hfrel,_,hfcop,_⟩ := hfa
  have hlpos : e.1.1.val = f.1.1.val := congrArg (fun p : Fin M × Fin M => p.1.val) hpair
  have huniq := shiftedCandidateRoot_injective hec hfc hecop hfcop hroot
  have hlow : candidateLow e = candidateLow f := by
    have hz := huniq.2
    rw [hlpos] at hz
    simp only [sub_self,zero_mul,add_zero] at hz
    exact_mod_cast hz.symm
  have hhigh : candidateHigh e = candidateHigh f := by
    have hlag : candidateLag e = candidateLag f := congrArg
      (fun p : Fin M × Fin M => p.2.val-p.1.val) hpair
    rw [herel,hfrel,hlow,hlag,huniq.1]
  have heb := (mem_endpointSplits.mp hes.1).1.trans (hS _)
  have hfb := (mem_endpointSplits.mp hfs.1).1.trans (hS _)
  have hea' := (mem_endpointSplits.mp hes.2).1.trans (hS _)
  have hfa' := (mem_endpointSplits.mp hfs.2).1.trans (hS _)
  have hb : e.2.1 = f.2.1 := primeProduct_injective (auxiliaryPrimes_prime B) heb hfb hlow
  have ha : e.2.2 = f.2.2 := primeProduct_injective (auxiliaryPrimes_prime B) hea' hfa' hhigh
  exact Prod.ext hpair (Prod.ext hb ha)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/LogMassBilinear.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter

noncomputable def channelIndexEquiv (m B : ℕ) :
    Fin m × Fin (channelBlockCount m B) ≃ Fin (channelFineCount m B) := finProdFinEquiv

noncomputable def cellMassBilinear (m B : ℕ)
    (u v : Fin (channelFineCount m B) → ℝ)
    (K : Fin (channelFineCount m B) → Fin (channelFineCount m B) → ℝ) : ℝ :=
  ∑ i, ∑ k, u i*v k*K i k

noncomputable def coarseLogMass (m B : ℕ)
    (g : (auxiliaryPrimes B → Bool) → ℝ) (i : Fin (channelFineCount m B)) : ℝ :=
  channelMesh (channelFineCount m B)*
    coarseGroupAverage (groupedManuscriptChannel m B g) ((channelIndexEquiv m B).symm i)

theorem cellMassBilinear_reindex (m B : ℕ)
    (u v : Fin (channelFineCount m B) → ℝ)
    (U V : Fin m × Fin (channelBlockCount m B) → ℝ)
    (K : Fin (channelFineCount m B) → Fin (channelFineCount m B) → ℝ)
    (hu : ∀ a, u (channelIndexEquiv m B a) = channelMesh (channelFineCount m B)*U a)
    (hv : ∀ a, v (channelIndexEquiv m B a) = channelMesh (channelFineCount m B)*V a) :
    cellMassBilinear m B u v K =
      finiteKernelBilinear (fun _ => channelMesh (channelFineCount m B))
        (fun a b => K (channelIndexEquiv m B a) (channelIndexEquiv m B b)) U V := by
  unfold cellMassBilinear finiteKernelBilinear finiteKernelAction
  rw [← (channelIndexEquiv m B).sum_comp]
  apply sum_congr rfl
  intro a _
  rw [← (channelIndexEquiv m B).sum_comp]
  simp only [hu,hv,mul_sum]
  apply sum_congr rfl
  intro b _
  ring

theorem logMassBilinear_reindex {m B : ℕ} (hm : 0 < m) (hB : 0 < B)
    (g h : (auxiliaryPrimes B → Bool) → ℝ)
    (K : Fin (channelFineCount m B) → Fin (channelFineCount m B) → ℝ) :
    cellMassBilinear m B (logCellSignedMass m B g) (logCellSignedMass m B h) K =
      finiteKernelBilinear (fun _ => channelMesh (channelFineCount m B))
        (fun a b => K (channelIndexEquiv m B a) (channelIndexEquiv m B b))
        (groupedManuscriptChannel m B g) (groupedManuscriptChannel m B h) :=
  cellMassBilinear_reindex m B _ _ _ _ K
    (fun a => (groupedManuscriptChannel_log_mass hm hB g a).symm)
    (fun a => (groupedManuscriptChannel_log_mass hm hB h a).symm)

theorem coarseLogMassBilinear_reindex (m B : ℕ)
    (g h : (auxiliaryPrimes B → Bool) → ℝ)
    (K : Fin (channelFineCount m B) → Fin (channelFineCount m B) → ℝ) :
    cellMassBilinear m B (coarseLogMass m B g) (coarseLogMass m B h) K =
      finiteKernelBilinear (fun _ => channelMesh (channelFineCount m B))
        (fun a b => K (channelIndexEquiv m B a) (channelIndexEquiv m B b))
        (coarseGroupAverage (groupedManuscriptChannel m B g))
        (coarseGroupAverage (groupedManuscriptChannel m B h)) := by
  apply cellMassBilinear_reindex
  · intro a
    simp only [coarseLogMass,Equiv.symm_apply_apply]
  · intro a
    simp only [coarseLogMass,Equiv.symm_apply_apply]


theorem logMassBilinear_coarse_band
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hSW : PublishedInputs.SquarefreeCharacterEstimateInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, 0 < m ∧ ∀ᶠ B : ℕ in atTop,
      ∀ g h : (auxiliaryPrimes B → Bool) → ℝ,
      (∀ x, |g x| ≤ 1) → (∀ x, |h x| ≤ 1) →
      ∀ K : Fin (channelFineCount m B) → Fin (channelFineCount m B) → ℝ,
      ∀ C M : ℝ, 0 ≤ C → 0 ≤ M →
      (∀ i k, |K i k| ≤ M*B) →
      (∀ i k, K i k ≠ 0 → |channelLower (channelFineCount m B) i-
        channelLower (channelFineCount m B) k| ≤ C/B) →
      |cellMassBilinear m B (logCellSignedMass m B g) (logCellSignedMass m B h) K-
        cellMassBilinear m B (coarseLogMass m B g) (coarseLogMass m B h) K| ≤
        (2*M*(C+1))*ε := by
  obtain ⟨m,hm,hcoarse⟩ := groupedManuscriptChannel_bilinear_coarse hSD hSW hM hMP hε
  refine ⟨m,hm,?_⟩
  filter_upwards [hcoarse,eventually_ge_atTop 1] with B hc hB
  intro g h hg hh K C M hC hM' hK hsupp
  have hBpos : 0 < B := by omega
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hBpos
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hrpow : (B : ℝ)^(-(1/10 : ℝ)) ≤ 1 := by
    simpa using Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num : (-(1/10 : ℝ)) ≤ 0)
  have hmesh : (B : ℝ)*channelMesh (channelFineCount m B) ≤ 1 :=
    (channelMesh_scale_bound hm hBpos).trans hrpow
  obtain ⟨hrow,hcol⟩ := fineGridKernel_schur (channelFineCount_pos hm hBpos) K
    hB0 hC hM' hmesh hK hsupp
  have hrow' (a : Fin m × Fin (channelBlockCount m B)) :
      (∑ b, channelMesh (channelFineCount m B)*
        |K (channelIndexEquiv m B a) (channelIndexEquiv m B b)|) ≤ 2*M*(C+1) := by
    rw [(channelIndexEquiv m B).sum_comp
      (fun k => channelMesh (channelFineCount m B)*|K (channelIndexEquiv m B a) k|)]
    exact hrow _
  have hcol' (b : Fin m × Fin (channelBlockCount m B)) :
      (∑ a, channelMesh (channelFineCount m B)*
        |K (channelIndexEquiv m B a) (channelIndexEquiv m B b)|) ≤ 2*M*(C+1) := by
    rw [(channelIndexEquiv m B).sum_comp
      (fun i => channelMesh (channelFineCount m B)*|K i (channelIndexEquiv m B b)|)]
    exact hcol _
  rw [logMassBilinear_reindex hm hBpos,coarseLogMassBilinear_reindex]
  exact hc g h hg hh _ (2*M*(C+1)) (by positivity) hrow' hcol'

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/IndependentRootMean.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open PublishedInputs
open scoped Topology

noncomputable def independentRootMean (B L : ℕ) (τ C : ℝ) : ℝ :=
  finiteExpectation (independentPrimeSetMass B)
    (fun R => regularResidueWeight B L τ C R.val)

theorem regularResidueWeight_le_base (B L : ℕ) (τ C : ℝ) (S : Finset ℕ) :
    regularResidueWeight B L τ C S ≤ residueBaseWeight B S := by
  unfold regularResidueWeight
  split_ifs
  · exact le_rfl
  · unfold residueBaseWeight
    exact mul_nonneg (Real.rpow_nonneg (by unfold auxiliaryRatio; positivity) _) (by positivity)

theorem independent_root_base_mean (B : ℕ) :
    finiteExpectation (independentPrimeSetMass B) (fun R => residueBaseWeight B R.val) =
      auxiliaryRatio B^(1/2 : ℝ)*primeNormalizer (auxiliaryPrimes B) (1/2) := by
  have he := bernoulliSubsetMass_tilt (auxiliaryPrimes B)
    (fun p => 1/(p : ℝ)) (fun _ => (1/2 : ℝ))
  simp only [prod_const] at he
  have hlocal (p : ℕ) : 1-1/(p : ℝ)+1/(p : ℝ)*(1/2) = 1-(1/2)/(p : ℝ) := by ring
  simp_rw [hlocal] at he
  unfold finiteExpectation independentPrimeSetMass
  change (∑ x : (auxiliaryPrimes B).powerset,
    (fun R : Finset ℕ => bernoulliSubsetMass (auxiliaryPrimes B) (fun p => 1/(p : ℝ)) R *
      residueBaseWeight B R) x.val) = _
  calc
    _ = ∑ R ∈ (auxiliaryPrimes B).powerset,
        bernoulliSubsetMass (auxiliaryPrimes B) (fun p => 1/(p : ℝ)) R*residueBaseWeight B R :=
      Finset.sum_coe_sort _ _
    _ = auxiliaryRatio B^(1/2 : ℝ)*
        ∑ R ∈ (auxiliaryPrimes B).powerset,
          bernoulliSubsetMass (auxiliaryPrimes B) (fun p => 1/(p : ℝ)) R*(1/2 : ℝ)^R.card := by
      rw [mul_sum]
      apply sum_congr rfl
      intro R _
      unfold residueBaseWeight
      ring
    _ = _ := by rw [he]; rfl

theorem independentRootMean_nonneg (B L : ℕ) (τ C : ℝ) :
    0 ≤ independentRootMean B L τ C :=
  finiteExpectation_nonneg _ _ (independentPrimeSetMass_nonneg B)
    (fun R => regularResidueWeight_nonneg B L τ C R.val)


theorem independentRootMean_bounded (hM : PrimeReciprocalMertensInput) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ B : ℕ in atTop, ∀ (L : ℕ) (τ C : ℝ),
      independentRootMean B L τ C ≤ K := by
  let K : ℝ := (4 : ℝ)^(-(1/2 : ℝ))+1
  refine ⟨K,by dsimp [K]; positivity,?_⟩
  have ht := auxiliary_primeNormalizer_tendsto hM (z := 1/2) (by norm_num) (by norm_num)
  filter_upwards [ht.eventually (Iio_mem_nhds (show (4 : ℝ)^(-(1/2 : ℝ)) < K by
    dsimp [K]; linarith))] with B hB
  intro L τ C
  calc
    _ ≤ finiteExpectation (independentPrimeSetMass B) (fun R => residueBaseWeight B R.val) :=
      finiteExpectation_mono _ (independentPrimeSetMass_nonneg B)
        (fun R => regularResidueWeight_le_base B L τ C R.val)
    _ = auxiliaryRatio B^(1/2 : ℝ)*primeNormalizer (auxiliaryPrimes B) (1/2) :=
      independent_root_base_mean B
    _ ≤ K := by simpa only [mul_comm] using hB.le


theorem candidateMeanWeight_eq {M : ℕ} (B L : ℕ) (τ C : ℝ)
    (S : Fin M → Finset ℕ) (χ : BlockCandidateIndex M → ℝ)
    (e : BlockCandidateIndex M) :
    candidateMeanWeight B L τ C S χ e =
      (regularCoefficientWeight B L τ C (candidateLow e)*
        regularResidueWeight B L τ C (S e.1.1 \ e.2.1)*
        (regularCoefficientWeight B L τ C (candidateHigh e)*
          regularResidueWeight B L τ C (S e.1.2 \ e.2.2))*
        regularCoefficientWeight B L τ C (candidateQuotient e))/(B : ℝ)*χ e*
          independentRootMean B L τ C := by
  unfold candidateMeanWeight independentRootMean finiteExpectation candidateRootWeight
  rw [mul_sum]
  apply sum_congr rfl
  intro R _
  ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/WeightedRemainderLaw.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter Classical
open scoped Topology

theorem required_prime_mass_factor {P A S : Finset ℕ}
    (hA : A ⊆ S) (_hS : S ⊆ P) :
    bernoulliSubsetMass P (fun p => 1/(p : ℝ)) S =
      (1/(∏ p ∈ A, p : ℕ))*
        bernoulliSubsetMass (P \ A) (fun p => 1/(p : ℝ)) (S \ A) := by
  have he : (P \ A) \ (S \ A) = P \ S := by
    ext p
    simp only [Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨hp, ha⟩, hs⟩
      exact ⟨hp,fun h => hs ⟨h,ha⟩⟩
    · rintro ⟨hp,hs⟩
      exact ⟨⟨hp,fun h => hs (hA h)⟩,fun h => hs h.1⟩
  have hp : (∏ p ∈ A, 1/(p : ℝ)) = 1/(∏ p ∈ A, p : ℕ) := by
    simp only [one_div,prod_inv_distrib,Nat.cast_prod]
  unfold bernoulliSubsetMass
  rw [he,← prod_sdiff hA,← hp]
  ring

theorem half_weight_tilt (P R : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (hR : R ⊆ P) :
    bernoulliSubsetMass P (fun p => 1/(p : ℝ)) R*(1/2 : ℝ)^R.card =
      primeNormalizer P (1/2)*
        bernoulliSubsetMass P (fun p => 1/(2*(p : ℝ)-1)) R := by
  have hs (p : ℕ) (hp : p ∈ P) :
      1/(p : ℝ)*(1/2) = (1-(1/2 : ℝ)/p)*(1/(2*(p : ℝ)-1)) := by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hP p hp).two_le
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    have hd : (p : ℝ)*2-1 ≠ 0 := by linarith
    field_simp [hp0, hd]
  have hn (p : ℕ) (hp : p ∈ P) :
      1-1/(p : ℝ) = (1-(1/2 : ℝ)/p)*(1-1/(2*(p : ℝ)-1)) := by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hP p hp).two_le
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    have hd : (p : ℝ)*2-1 ≠ 0 := by linarith
    field_simp [hp0, hd]
    ring
  have hsel : (∏ p ∈ R, 1/(p : ℝ)*(1/2)) =
      ∏ p ∈ R, (1-(1/2 : ℝ)/p)*(1/(2*(p : ℝ)-1)) :=
    prod_congr rfl (fun p hp => hs p (hR hp))
  have hnon : (∏ p ∈ P \ R, (1-1/(p : ℝ))) =
      ∏ p ∈ P \ R, (1-(1/2 : ℝ)/p)*(1-1/(2*(p : ℝ)-1)) :=
    prod_congr rfl (fun p hp => hn p (mem_sdiff.mp hp).1)
  unfold bernoulliSubsetMass primeNormalizer
  rw [← prod_sdiff hR (f := fun p : ℕ => 1-(1/2 : ℝ)/p)]
  rw [prod_mul_distrib,prod_const] at hsel
  rw [mul_right_comm, hsel,hnon,prod_mul_distrib,prod_mul_distrib]
  ring

noncomputable def remainderTiltNormalizer (B : ℕ) (A : Finset ℕ) : ℝ :=
  auxiliaryRatio B^(1/2 : ℝ)*primeNormalizer (auxiliaryPrimes B \ A) (1/2)

theorem weighted_required_prime_mass {B : ℕ} {A S : Finset ℕ}
    (hA : A ⊆ S) (hS : S ⊆ auxiliaryPrimes B) :
    bernoulliSubsetMass (auxiliaryPrimes B) (fun p => 1/(p : ℝ)) S*
        residueBaseWeight B (S \ A) =
      (remainderTiltNormalizer B A/(∏ p ∈ A, p : ℕ))*
        bernoulliSubsetMass (auxiliaryPrimes B \ A)
          (fun p => 1/(2*(p : ℝ)-1)) (S \ A) := by
  rw [required_prime_mass_factor hA hS]
  have hR : S \ A ⊆ auxiliaryPrimes B \ A := sdiff_subset_sdiff hS subset_rfl
  have ht := half_weight_tilt (auxiliaryPrimes B \ A) (S \ A)
    (fun p hp => auxiliaryPrimes_prime B p (mem_sdiff.mp hp).1) hR
  unfold residueBaseWeight remainderTiltNormalizer
  calc
    _ = auxiliaryRatio B^(1/2 : ℝ)/(∏ p ∈ A, p : ℕ)*
        (bernoulliSubsetMass (auxiliaryPrimes B \ A) (fun p => 1/(p : ℝ)) (S \ A)*
          (1/2 : ℝ)^(S \ A).card) := by ring
    _ = _ := by rw [ht]; ring

theorem weighted_remainder_change_of_measure {B : ℕ} {A : Finset ℕ}
    (hA : A ⊆ auxiliaryPrimes B) (F : Finset ℕ → ℝ) :
    (∑ S ∈ (auxiliaryPrimes B).powerset, if A ⊆ S then
      bernoulliSubsetMass (auxiliaryPrimes B) (fun p => 1/(p : ℝ)) S*
        residueBaseWeight B (S \ A)*F (S \ A) else 0) =
      remainderTiltNormalizer B A/(∏ p ∈ A, p : ℕ)*
        ∑ R ∈ (auxiliaryPrimes B \ A).powerset,
          bernoulliSubsetMass (auxiliaryPrimes B \ A)
            (fun p => 1/(2*(p : ℝ)-1)) R*F R := by
  rw [← sum_filter,mul_sum]
  apply sum_bij (fun S _ => S \ A)
  · intro S hS
    exact mem_powerset.mpr (sdiff_subset_sdiff
      (mem_powerset.mp (mem_filter.mp hS).1) subset_rfl)
  · intro S hS T hT he
    have hs := sdiff_union_of_subset (mem_filter.mp hS).2
    have ht := sdiff_union_of_subset (mem_filter.mp hT).2
    rw [he] at hs
    exact hs.symm.trans ht
  · intro R hR
    have hr := mem_powerset.mp hR
    refine ⟨A ∪ R,mem_filter.mpr ⟨mem_powerset.mpr
      (union_subset hA (hr.trans sdiff_subset)),subset_union_left⟩,?_⟩
    ext p
    have hp : p ∈ R → p ∉ A := fun h => (mem_sdiff.mp (hr h)).2
    simp only [Finset.mem_sdiff,Finset.mem_union]
    tauto
  · intro S hS
    rw [weighted_required_prime_mass (mem_filter.mp hS).2
      (mem_powerset.mp (mem_filter.mp hS).1)]
    ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/TiltedAdditionTail.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter Classical
open scoped Topology

theorem tilted_required_product (Z : Finset ℕ) (hZ : ∀ p ∈ Z, p.Prime) :
    (∏ p ∈ Z, 1/(2*(p : ℝ)-1)) =
      ((1/2 : ℝ)^Z.card/(∏ p ∈ Z, p : ℕ))*
        ∏ p ∈ Z, (1-(1/2 : ℝ)/p)⁻¹ := by
  have he (p : ℕ) (hp : p ∈ Z) :
      1/(2*(p : ℝ)-1) = ((1/2 : ℝ)/(p : ℝ))*(1-(1/2 : ℝ)/p)⁻¹ := by
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (hZ p hp).ne_zero
    field_simp [hp0]
  rw [prod_congr rfl he,prod_mul_distrib,prod_div_distrib,prod_const,Nat.cast_prod]


theorem tilted_required_product_bound :
    ∀ᶠ B : ℕ in atTop, ∀ Z : Finset ℕ, Z ⊆ auxiliaryPrimes B →
      (∏ p ∈ Z, p : ℕ) ≤ Real.exp ((16/5 : ℝ)*B) →
      (∏ p ∈ Z, 1/(2*(p : ℝ)-1)) ≤
        Real.exp 1*((1/2 : ℝ)^Z.card/(∏ p ∈ Z, p : ℕ)) := by
  filter_upwards [auxiliary_selected_odds_bound] with B hB
  intro Z hZ hsize
  rw [tilted_required_product Z (fun p hp => auxiliaryPrimes_prime B p (hZ hp))]
  have hnon : 0 ≤ (1/2 : ℝ)^Z.card/(∏ p ∈ Z, p : ℕ) := by positivity
  exact (mul_le_mul_of_nonneg_left (hB Z hZ hsize) hnon).trans_eq (mul_comm _ _)


theorem tilted_addition_regular_tail {B L k : ℕ} {τ C : ℝ}
    (A Z : Finset ℕ) (hZ : Z ⊆ auxiliaryPrimes B \ A)
    (hk : k ∈ Icc 1 L)
    (hprefix : Z ⊆ primePrefix B ((k : ℝ)/L) Z)
    {t : ℝ} (ht : 0 ≤ t) :
    (∑ R ∈ (auxiliaryPrimes B \ A).powerset,
      if Z ⊆ R ∧ RegularPrimeSet B L τ C R then
        bernoulliSubsetMass (auxiliaryPrimes B \ A) (fun p => 1/(2*(p : ℝ)-1)) R else 0) ≤
      (∏ p ∈ Z, 1/(2*(p : ℝ)-1))*
        Real.exp (t*((((k : ℝ)/L)/2+τ)*auxiliaryLogLength B-Z.card)+
          (Real.exp (-t)-1)*
            ∑ p ∈ ((auxiliaryPrimes B \ A) \ Z) ∩
              primePrefix B ((k : ℝ)/L) (auxiliaryPrimes B), 1/(2*(p : ℝ)-1)) := by
  let P := auxiliaryPrimes B \ A
  let Q := primePrefix B ((k : ℝ)/L) (auxiliaryPrimes B)
  let q := fun p : ℕ => 1/(2*(p : ℝ)-1)
  have hq : ∀ p ∈ P, 0 ≤ q p ∧ q p ≤ 1 := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (auxiliaryPrimes_prime B p (mem_sdiff.mp hp).1).two_le
    exact ⟨div_nonneg (by norm_num) (by linarith),(div_le_one (by linarith)).mpr (by linarith)⟩
  have hZQ : Z ⊆ Q := hprefix.trans (primePrefix_mono B _ (hZ.trans sdiff_subset))
  refine le_trans ?_ (bernoulliSubsetMass_required_prefix_tail P Z Q q hZ hZQ hq ht
    ((((k : ℝ)/L)/2+τ)*auxiliaryLogLength B))
  apply sum_le_sum
  intro R hR
  have hr := mem_powerset.mp hR
  have hnon := bernoulliSubsetMass_nonneg hr hq
  split_ifs with hgood hcount
  · exact le_rfl
  · exfalso
    apply hcount
    refine ⟨hgood.1,?_⟩
    have he : R ∩ Q = primePrefix B ((k : ℝ)/L) R := by
      dsimp [Q]
      rw [← primePrefix_inter,inter_eq_left.mpr (hr.trans sdiff_subset)]
    rw [he]
    exact (hgood.2.1 k hk).2
  · exact hnon
  · exact le_rfl

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/TiltedAdditionRate.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter Classical
open scoped Topology

noncomputable def clippedAdditionDensity (B : ℕ) (g : ℝ) (Z : Finset ℕ) : ℝ :=
  min ((Z.card : ℝ)/(g*auxiliaryLogLength B)) (1/2)


theorem tilted_addition_rate_bound
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    {L k : ℕ} (hk : k ∈ Icc 1 L) {τ δ ε : ℝ} (hτ : 0 ≤ τ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1/2) (hε : 0 < ε) :
    ∀ᶠ B : ℕ in atTop, ∀ (C : ℝ) (A Z : Finset ℕ),
      A ⊆ auxiliaryPrimes B → Z ⊆ auxiliaryPrimes B \ A →
      (∏ p ∈ A, p : ℕ) ≤ Real.exp ((16/5 : ℝ)*B) →
      (∏ p ∈ Z, p : ℕ) ≤ Real.exp ((16/5 : ℝ)*B) →
      Z ⊆ primePrefix B ((k : ℝ)/L) Z →
      (∑ R ∈ (auxiliaryPrimes B \ A).powerset,
        if Z ⊆ R ∧ RegularPrimeSet B L τ C R then
          bernoulliSubsetMass (auxiliaryPrimes B \ A) (fun p => 1/(2*(p : ℝ)-1)) R else 0) ≤
        Real.exp 1*((1/2 : ℝ)^Z.card/(∏ p ∈ Z, p : ℕ))*
          Real.exp ((-((k : ℝ)/L)*halfPoissonRate
            (1/2-clippedAdditionDensity B ((k : ℝ)/L) Z)+((k : ℝ)/L)*δ+
              (-Real.log (2*δ))*τ+ε)*auxiliaryLogLength B) := by
  have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
  have hkL : k ≤ L := (mem_Icc.mp hk).2
  have hL : 0 < L := by omega
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hg : 0 < (k : ℝ)/L := div_pos (by exact_mod_cast (by omega : 0 < k)) hLr
  have hg1 : (k : ℝ)/L ≤ 1 := (div_le_one hLr).mpr (by exact_mod_cast hkL)
  filter_upwards [tilted_prefix_mean_uniform hM (by norm_num : (0 : ℝ) < 32/5) hg hg1 hε,
    tilted_required_product_bound, auxiliaryLogLength_tendsto.eventually_gt_atTop 0] with B hmean hprod hℓ
  intro C A Z hA hZ hAsize hZsize hprefix
  have hZA : Disjoint A Z := disjoint_left.mpr (fun p hpA hpZ => (mem_sdiff.mp (hZ hpZ)).2 hpA)
  have hAZ : A ∪ Z ⊆ auxiliaryPrimes B := union_subset hA (hZ.trans sdiff_subset)
  have hAZsize : (∏ p ∈ A ∪ Z, p : ℕ) ≤ Real.exp ((32/5 : ℝ)*B) := by
    rw [prod_union hZA,Nat.cast_mul]
    calc
      _ ≤ Real.exp ((16/5 : ℝ)*B)*Real.exp ((16/5 : ℝ)*B) :=
        mul_le_mul hAsize hZsize (Nat.cast_nonneg _) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hm := hmean (A ∪ Z) hAZ hAZsize
  have hs : (auxiliaryPrimes B \ A) \ Z = auxiliaryPrimes B \ (A ∪ Z) := by
    ext p
    simp only [Finset.mem_sdiff,Finset.mem_union]
    tauto
  let g : ℝ := (k : ℝ)/L
  let r := clippedAdditionDensity B g Z
  let m := ∑ p ∈ ((auxiliaryPrimes B \ A) \ Z) ∩ primePrefix B g (auxiliaryPrimes B),
    1/(2*(p : ℝ)-1)
  let t := -Real.log (2*max δ (1/2-r))
  have hr : 0 ≤ r := le_min (div_nonneg (Nat.cast_nonneg _) (mul_nonneg hg.le hℓ.le)) (by norm_num)
  have hr1 : r ≤ 1/2 := min_le_right _ _
  have hω : g*r*auxiliaryLogLength B ≤ Z.card := by
    have hh : r ≤ (Z.card : ℝ)/(g*auxiliaryLogLength B) := min_le_left _ _
    have hh' := (le_div_iff₀ (mul_pos hg hℓ)).mp hh
    nlinarith
  have hm' : (g/2-ε)*auxiliaryLogLength B ≤ m := by
    have he : g/2-ε ≤ m/auxiliaryLogLength B := by
      dsimp only [m,g]
      rw [hs]
      linarith [(abs_le.mp hm).1]
    exact (le_div_iff₀ hℓ).mp he
  have ht : 0 ≤ t := (halfPoisson_clamped_chernoff (u := 1/2-r) (by linarith)
    (by linarith) hδ hδ1).1
  have hrate := multiplicity_chernoff_exponent hg.le hℓ.le hτ hε.le hδ hδ1 hr hr1 hω hm'
  have hprob := tilted_addition_regular_tail (τ := τ) (C := C) A Z hZ hk hprefix ht
  have hprod' := hprod Z (hZ.trans sdiff_subset) hZsize
  refine hprob.trans ?_
  exact mul_le_mul hprod' (Real.exp_le_exp.mpr hrate) (Real.exp_pos _).le
    (mul_nonneg (Real.exp_pos _).le (by positivity))

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/LargeAdditionAvailability.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter Classical
open scoped Topology

noncomputable def tiltedRegularSubsetCount (B L : ℕ) (τ C : ℝ)
    (A : Finset ℕ) (F : Finset (Finset ℕ)) : ℝ :=
  ∑ R ∈ (auxiliaryPrimes B \ A).powerset,
    bernoulliSubsetMass (auxiliaryPrimes B \ A) (fun p => 1/(2*(p : ℝ)-1)) R *
      if RegularPrimeSet B L τ C R then ((F.filter (fun Z => Z ⊆ R)).card : ℝ) else 0

theorem tiltedRegularSubsetCount_eq_sum (B L : ℕ) (τ C : ℝ)
    (A : Finset ℕ) (F : Finset (Finset ℕ)) :
    tiltedRegularSubsetCount B L τ C A F =
      ∑ Z ∈ F, ∑ R ∈ (auxiliaryPrimes B \ A).powerset,
        if Z ⊆ R ∧ RegularPrimeSet B L τ C R then
          bernoulliSubsetMass (auxiliaryPrimes B \ A) (fun p => 1/(2*(p : ℝ)-1)) R else 0 := by
  unfold tiltedRegularSubsetCount
  rw [sum_comm]
  apply sum_congr rfl
  intro R _
  by_cases hR : RegularPrimeSet B L τ C R
  · simp only [hR,ite_true,and_true,card_eq_sum_ones,Nat.cast_sum,sum_filter]
    rw [mul_sum]
    apply sum_congr rfl
    intro Z _
    by_cases hZ : Z ⊆ R <;> simp [hZ]
  · simp [hR]

noncomputable def availableNumericAdditionClass (B L k : ℕ) (τ C : ℝ)
    (A : Finset ℕ) (e j b d : ℕ) (W : ℝ) : Finset (Finset ℕ) :=
  (numericAdditionClass B L τ C e j b d W).filter (fun Z =>
    Z ⊆ auxiliaryPrimes B \ A ∧
    (∏ p ∈ Z, p : ℕ) ≤ Real.exp ((16/5 : ℝ)*B) ∧
    Z ⊆ primePrefix B ((k : ℝ)/L) Z)

noncomputable def largeAvailabilityExponent (g Δ δ τ ε ℓ : ℝ) (d : ℕ) : ℝ :=
  g*((1/2)*Real.binEntropy (2*min ((d : ℝ)/(g*ℓ)) (1/2))-1-weightBaseExponent)+
    3*Δ+(1+g)*δ+(Real.log 2-Real.log (2*δ))*τ+2*ε


theorem large_addition_availability_bound
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    {L k : ℕ} (hk : k ∈ Icc 1 L) {g κ Δ δ τ ε : ℝ}
    (hkg : (k : ℝ)/L = g) (hg : 0 < g) (hg1 : g ≤ 1)
    (hκ : 0 < κ) (hΔ : 0 < Δ) (hgap : 2*Δ < g)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1/2) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ B : ℕ in atTop,
      ∀ (C : ℝ) (A : Finset ℕ) (e j b d : ℕ) (W : ℝ),
        A ⊆ auxiliaryPrimes B → (∏ p ∈ A, p : ℕ) ≤ Real.exp ((16/5 : ℝ)*B) →
        0 < e → 0 < b → 0 < j → j ≤ auxiliaryCutoff B → e.Coprime j →
        (e*b : ℕ) ≤ Real.exp (κ*B) → (j : ℝ) ≤ (B : ℝ)^2 →
        2*(j : ℝ) ≤ W → Real.exp ((B : ℝ)^(g-Δ))/4 ≤ W →
        tiltedRegularSubsetCount B L τ C A
          (availableNumericAdditionClass B L k τ C A e j b d W) ≤
          K/(j : ℝ)*Real.exp
            (largeAvailabilityExponent g Δ δ τ ε (auxiliaryLogLength B) d*auxiliaryLogLength B) := by
  obtain ⟨K,hK,hnumeric⟩ := large_numeric_addition_bound hFord hM hk hkg hg hg1 hκ hΔ hgap hδ hδ1 hε
  refine ⟨Real.exp 1*K,by positivity,?_⟩
  filter_upwards [hnumeric,tilted_addition_rate_bound hM hk hτ hδ hδ1 hε] with B hn hp
  intro C A e j b d W hA hAsize he hb hj hcut hej hsize hjB hW hWlarge
  let ℓ := auxiliaryLogLength B
  let r := min ((d : ℝ)/(g*ℓ)) (1/2)
  let E := -g*halfPoissonRate (1/2-r)+g*δ+(-Real.log (2*δ))*τ+ε
  let F := availableNumericAdditionClass B L k τ C A e j b d W
  have hpoint (Z : Finset ℕ) (hZ : Z ∈ F) :
      (∑ R ∈ (auxiliaryPrimes B \ A).powerset,
        if Z ⊆ R ∧ RegularPrimeSet B L τ C R then
          bernoulliSubsetMass (auxiliaryPrimes B \ A) (fun p => 1/(2*(p : ℝ)-1)) R else 0) ≤
        (Real.exp 1*Real.exp (E*ℓ))*((1/2 : ℝ)^d/(∏ p ∈ Z, p : ℕ)) := by
    obtain ⟨hZ,hsub,hprod,hpre⟩ := mem_filter.mp hZ
    have hd := (mem_numericAdditionClass.mp hZ).2.1
    have hh := hp C A Z hA hsub hAsize hprod hpre
    rw [hkg] at hh
    simp only [clippedAdditionDensity,hd] at hh
    convert hh using 1; dsimp only [E,r,ℓ]; ring
  have hsub : F ⊆ numericAdditionClass B L τ C e j b d W := filter_subset _ _
  have hsum : tiltedRegularSubsetCount B L τ C A F ≤
      (Real.exp 1*Real.exp (E*ℓ))*
        ∑ Z ∈ numericAdditionClass B L τ C e j b d W,
          (1/2 : ℝ)^d/(∏ p ∈ Z, p : ℕ) := by
    rw [tiltedRegularSubsetCount_eq_sum]
    calc
      _ ≤ ∑ Z ∈ F, (Real.exp 1*Real.exp (E*ℓ))*((1/2 : ℝ)^d/(∏ p ∈ Z, p : ℕ)) :=
        sum_le_sum hpoint
      _ = (Real.exp 1*Real.exp (E*ℓ))*∑ Z ∈ F, (1/2 : ℝ)^d/(∏ p ∈ Z, p : ℕ) :=
        (mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)) (by positivity)
  have hnum := hn τ C e j b d W hτ hτ1 he hb hj hcut hej hsize hjB hW hWlarge
  refine hsum.trans ((mul_le_mul_of_nonneg_left hnum (by positivity)).trans_eq ?_)
  have heq : E+largeAdditionExponent g Δ δ τ ε ℓ d =
      largeAvailabilityExponent g Δ δ τ ε ℓ d := by
    have hh := halfRankin_sub_halfPoisson r
    dsimp only [E,largeAdditionExponent,largeAvailabilityExponent,r] at *
    nlinarith
  calc
    _ = (Real.exp 1*K)/(j : ℝ)*
        Real.exp ((E+largeAdditionExponent g Δ δ τ ε ℓ d)*ℓ) := by
      have hexp : Real.exp ((E+largeAdditionExponent g Δ δ τ ε ℓ d)*ℓ) =
          Real.exp (E*ℓ)*Real.exp (largeAdditionExponent g Δ δ τ ε ℓ d*ℓ) := by
        rw [add_mul,Real.exp_add]
      rw [hexp]
      ring
    _ = _ := by rw [heq]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/LargeHighClass.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter Classical
open scoped Topology

noncomputable def highAdditionWindow (e b : ℕ) : ℝ := (b : ℝ)/(2*(e : ℝ))

noncomputable def activeHighAdditionClass (B L k : ℕ) (τ C Δ : ℝ)
    (A : Finset ℕ) (e j b d : ℕ) : Finset (Finset ℕ) :=
  if (b : ℝ) ≤ Real.exp ((16/5 : ℝ)*B) ∧
      Real.exp ((B : ℝ)^((k : ℝ)/L-Δ))/4 ≤ highAdditionWindow e b then
    availableNumericAdditionClass B L k τ C A e j b d (highAdditionWindow e b)
  else ∅

theorem active_high_addition_class_bound
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    {L k : ℕ} (hk : k ∈ Icc 1 L) {g Δ δ τ ε : ℝ}
    (hkg : (k : ℝ)/L = g) (hg : 0 < g) (hg1 : g ≤ 1)
    (hΔ : 0 < Δ) (hgap : 2*Δ < g)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1/2) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ B : ℕ in atTop,
      ∀ (C : ℝ) (A : Finset ℕ) (e j b d : ℕ),
        A ⊆ auxiliaryPrimes B → (∏ p ∈ A, p : ℕ) ≤ Real.exp ((16/5 : ℝ)*B) →
        0 < e → 0 < b → 0 < j → j ≤ auxiliaryCutoff B → e.Coprime j →
        (e : ℝ) ≤ Real.exp ((16/5 : ℝ)*B) → (j : ℝ) ≤ (B : ℝ)^2 →
        tiltedRegularSubsetCount B L τ C A (activeHighAdditionClass B L k τ C Δ A e j b d) ≤
          K/(j : ℝ)*Real.exp
            (largeAvailabilityExponent g Δ δ τ ε (auxiliaryLogLength B) d*auxiliaryLogLength B) := by
  obtain ⟨K,hK,hbound⟩ := large_addition_availability_bound hFord hM hk hkg hg hg1
    (by norm_num : (0 : ℝ) < 32/5) hΔ hgap hδ hδ1 hτ hτ1 hε
  refine ⟨K,hK,?_⟩
  filter_upwards [hbound,large_addition_window_lag (by linarith : 0 < g-Δ)] with B hB hwindow
  intro C A e j b d hA hAsize he hb hj hcut hej hesize hjB
  unfold activeHighAdditionClass
  split_ifs with hactive
  · have hbsize := hactive.1
    have hW := hactive.2
    rw [hkg] at hW
    have hsize : (e*b : ℕ) ≤ Real.exp ((32/5 : ℝ)*B) := by
      push_cast
      calc
        _ ≤ Real.exp ((16/5 : ℝ)*B)*Real.exp ((16/5 : ℝ)*B) :=
          mul_le_mul hesize hbsize (Nat.cast_nonneg _) (Real.exp_pos _).le
        _ = _ := by rw [← Real.exp_add]; congr 1; ring
    exact hB C A e j b d (highAdditionWindow e b) hA hAsize he hb hj hcut hej hsize hjB
      (hwindow j _ hjB hW) hW
  · simp only [tiltedRegularSubsetCount,filter_empty,card_empty,Nat.cast_zero,ite_self,mul_zero,sum_const_zero]
    exact mul_nonneg (div_nonneg hK.le (Nat.cast_nonneg _)) (Real.exp_pos _).le

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Amplification/CandidatePairSum.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

open Classical in
theorem candidate_pair_sum {M : ℕ} (B L T H : ℕ) (τ C : ℝ)
    (S : Fin M → Finset ℕ) (w : BlockCandidateIndex M → ℝ) (i k : Fin M) :
    (∑ e ∈ blockCandidates B L T H M τ C S,
      if e.1 = (i,k) then w e else 0) =
      ∑ A ∈ endpointSplits B L τ C (S i),
        ∑ D ∈ endpointSplits B L τ C (S k),
          if BlockCandidateAdmissible B L T H τ C ((i,k),(A,D))
          then w ((i,k),(A,D)) else 0 := by
  rw [← sum_filter]
  let J := ((endpointSplits B L τ C (S i)).product
    (endpointSplits B L τ C (S k))).filter
      (fun ab => BlockCandidateAdmissible B L T H τ C ((i,k),ab))
  have heq : (∑ e ∈ (blockCandidates B L T H M τ C S).filter (fun e => e.1 = (i,k)), w e) =
      ∑ ab ∈ J, w ((i,k),ab) := by
    apply sum_bij (fun e _ => e.2)
    · intro e he
      obtain ⟨he,hpair⟩ := mem_filter.mp he
      obtain ⟨hs,ha⟩ := mem_blockCandidates.mp he
      apply mem_filter.mpr
      constructor
      · simp only [Finset.product_eq_sprod,mem_product]
        simpa only [hpair] using hs
      · have heq : e = ((i,k),e.2) := Prod.ext hpair rfl
        exact heq ▸ ha
    · intro e he f hf hef
      have hepair := (mem_filter.mp he).2
      have hfpair := (mem_filter.mp hf).2
      exact Prod.ext (hepair.trans hfpair.symm) hef
    · intro ab hab
      obtain ⟨hs,ha⟩ := mem_filter.mp hab
      refine ⟨((i,k),ab),?_,rfl⟩
      apply mem_filter.mpr
      refine ⟨mem_blockCandidates.mpr ⟨?_,ha⟩,rfl⟩
      simpa only [Finset.product_eq_sprod,mem_product] using hs
    · intro e he
      exact congrArg w (Prod.ext (mem_filter.mp he).2 rfl)
  rw [heq]
  dsimp [J]
  rw [sum_filter,sum_product]

open Classical in

theorem latentCandidateKernel_pair {M : ℕ} (B L T H : ℕ) (τ C : ℝ)
    (S : Fin M → Finset ℕ) (χ : BlockCandidateIndex M → ℝ) (i k : Fin M) (hik : i < k) :
    latentCandidateKernel B L T H M τ C S χ i k =
      ∑ A ∈ endpointSplits B L τ C (S i),
        ∑ D ∈ endpointSplits B L τ C (S k),
          if BlockCandidateAdmissible B L T H τ C ((i,k),(A,D))
          then candidateMeanWeight B L τ C S χ ((i,k),(A,D)) else 0 := by
  classical
  rw [← candidate_pair_sum B L T H τ C S (candidateMeanWeight B L τ C S χ) i k]
  unfold latentCandidateKernel candidateMatrix
  change (∑ e : blockCandidates B L T H M τ C S,
    (fun e : BlockCandidateIndex M =>
      (if i = e.1.1 then if k = e.1.2 then candidateMeanWeight B L τ C S χ e else 0 else 0)+
      (if i = e.1.2 then if k = e.1.1 then candidateMeanWeight B L τ C S χ e else 0 else 0)) e.val) = _
  trans ∑ e ∈ blockCandidates B L T H M τ C S,
    ((if i = e.1.1 then if k = e.1.2 then candidateMeanWeight B L τ C S χ e else 0 else 0)+
      (if i = e.1.2 then if k = e.1.1 then candidateMeanWeight B L τ C S χ e else 0 else 0))
  · exact sum_coe_sort (blockCandidates B L T H M τ C S)
      (fun (e : BlockCandidateIndex M) =>
        (if i = e.1.1 then if k = e.1.2 then candidateMeanWeight B L τ C S χ e else 0 else 0)+
        (if i = e.1.2 then if k = e.1.1 then candidateMeanWeight B L τ C S χ e else 0 else 0))
  · apply sum_congr rfl
    intro e he
    have heord := (mem_blockCandidates.mp he).2.1
    have hback : ¬(i = e.1.2 ∧ k = e.1.1) := by
      rintro ⟨hi,hk⟩
      rw [← hi,← hk] at heord
      exact (not_lt_of_ge hik.le) heord
    have hpair : e.1 = (i,k) ↔ i = e.1.1 ∧ k = e.1.2 := by
      simp only [Prod.ext_iff]
      exact and_congr eq_comm eq_comm
    by_cases hi : i = e.1.1 <;> by_cases hk : k = e.1.2 <;>
      by_cases hi' : i = e.1.2 <;> by_cases hk' : k = e.1.1 <;>
      simp_all only [ite_true,ite_false,add_zero,not_true_eq_false,and_self,
        and_false,false_and,not_false_eq_true]

end JointDickman

end OAI

end
