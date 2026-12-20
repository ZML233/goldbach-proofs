import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Conjectures.BenGreen.BinaryStepCount.Pack001
import Conjectures.BenGreen.BinaryStepCount.Pack007
import Conjectures.BenGreen.BinaryStepCount.Pack010

-- Adapted and combined from Asad-Shahab/math-results, binary-step-counting, Apache-2.0.
-- Green17/SortedInfluenceBudget.lean
section
open scoped BigOperators
namespace Green17.PhaseHaar

 
theorem exists_sorted_tailBudget {n : ℕ} (w : Fin n → ℝ) (h0 : ∀ i, 0 ≤ w i) :
    ∃ e : Equiv.Perm (Fin n), Antitone (w ∘ e) ∧
      ∀ m : ℕ, ∀ i : Fin n, m ≤ i.val →
        w (e i) ≤ (∑ j, w j)/(m+1 : ℝ) := by
  classical
  let e := Tuple.sort (fun i => OrderDual.toDual (w i))
  have he : Antitone (w ∘ e) := Tuple.monotone_sort (fun i => OrderDual.toDual (w i))
  refine ⟨e,he,?_⟩
  intro m i hi
  let emb : Fin (m+1) ↪ Fin n := ⟨Fin.castLE (Nat.succ_le_of_lt (hi.trans_lt i.isLt)),Fin.castLE_injective _⟩
  let s := Finset.univ.map emb
  have hs : s.card = m+1 := by simp [s]
  have hp (j : Fin n) (hj : j ∈ s) : w (e i) ≤ w (e j) := by
    obtain ⟨k,_,rfl⟩ := Finset.mem_map.mp hj
    exact he (show emb k ≤ i from (Nat.lt_succ_iff.mp k.isLt).trans hi)
  have hsum :=
    (Finset.sum_le_sum fun j hj => hp j hj :
      (∑ _j ∈ s, w (e i)) ≤ ∑ j ∈ s, w (e j)).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => h0 (e j)))
  rw [Finset.sum_const,nsmul_eq_mul,hs, Fintype.sum_equiv e (fun j => w (e j)) w (fun _ => rfl)] at hsum
  apply (le_div_iff₀ (by positivity : 0 < (m+1 : ℝ))).2
  simpa only [Nat.cast_add,Nat.cast_one,mul_comm] using hsum

end Green17.PhaseHaar
end

-- Green17/GaussianQuarticQuadrature.lean
section
open scoped BigOperators
open MeasureTheory ProbabilityTheory Polynomial
namespace Green17

noncomputable def quarticGaussAtom (i : Fin 3) : ℝ :=
  if i = 0 then 0 else if i = 1 then Real.sqrt 3 else -Real.sqrt 3

noncomputable def quarticGaussWeight (i : Fin 3) : ℝ :=
  if i = 0 then 2/3 else 1/6

theorem quarticGaussWeight_lb (i : Fin 3) : 1/6 ≤ quarticGaussWeight i := by
  by_cases h : i = 0 <;> norm_num [quarticGaussWeight, h]

private theorem H_one (x : ℝ) : HermiteGaussian.H 1 x = x := by
  simp [HermiteGaussian.H, hermite_one]

private theorem H_two (x : ℝ) : HermiteGaussian.H 2 x = x^2 - 1 := by
  simp [HermiteGaussian.H, show (2:ℕ) = 1+1 by decide, hermite_succ 1,
    hermite_one, pow_two]

theorem gaussianStandard_integrable_pow (k : ℕ) :
    Integrable (fun x : ℝ => x^k) (gaussianReal 0 1) := by
  simpa using (HermiteGaussian.integrable_poly_standard ((Polynomial.X : ℝ[X])^k))

private theorem gaussianMoment_one : (∫ x : ℝ, x ∂gaussianReal 0 1) = 0 := by
  simpa only [H_one, show (1:ℕ) ≠ 0 by decide, if_false] using
    HermiteGaussian.integral_H_standard 1

private theorem gaussianMoment_two : (∫ x : ℝ, x^2 ∂gaussianReal 0 1) = 1 := by
  simpa only [H_one, ← pow_two, if_true, Nat.factorial_one, Nat.cast_one] using
    HermiteGaussian.integral_H_mul_standard 1 1

private theorem gaussianMoment_three : (∫ x : ℝ, x^3 ∂gaussianReal 0 1) = 0 := by
  have h :
      (fun x : ℝ => x^3) = fun x => HermiteGaussian.H 1 x * HermiteGaussian.H 2 x + x := by
    funext x
    rw [H_one, H_two]
    ring
  rw [h, integral_add (HermiteGaussian.integrable_H_mul_standard 1 2)
    (by simpa only [pow_one] using gaussianStandard_integrable_pow 1),
    HermiteGaussian.integral_H_mul_standard, gaussianMoment_one]
  norm_num

private theorem gaussianMoment_four : (∫ x : ℝ, x^4 ∂gaussianReal 0 1) = 3 := by
  have h : (fun x : ℝ => x^4) = fun x =>
      (HermiteGaussian.H 2 x * HermiteGaussian.H 2 x + 2*x^2) - 1 := by
    funext x
    rw [H_two]
    ring
  have htwo : Integrable (fun x : ℝ => 2*x^2) (gaussianReal 0 1) :=
    (gaussianStandard_integrable_pow 2).const_mul 2
  let F : ℝ → ℝ := fun x => HermiteGaussian.H 2 x * HermiteGaussian.H 2 x
  let G : ℝ → ℝ := fun x => 2*x^2
  have hF : Integrable F (gaussianReal 0 1) := HermiteGaussian.integrable_H_mul_standard 2 2
  rw [h]
  change (∫ x, (F + G) x - 1 ∂gaussianReal 0 1) = 3
  rw [integral_sub (hF.add htwo) (integrable_const 1)]
  change ((∫ x, F x + G x ∂gaussianReal 0 1) - ∫ x : ℝ, (1:ℝ) ∂gaussianReal 0 1) = 3
  rw [integral_add hF htwo]
  dsimp [F,G]
  rw [HermiteGaussian.integral_H_mul_standard, integral_const_mul, gaussianMoment_two, integral_const]
  norm_num

 
theorem quarticGaussQuadrature (k : Fin 5) :
    (∑ i, quarticGaussWeight i * quarticGaussAtom i ^ k.val) =
      ∫ x : ℝ, x^k.val ∂gaussianReal 0 1 := by
  have hs : (Real.sqrt 3)^2 = (3:ℝ) := Real.sq_sqrt (by norm_num)
  fin_cases k
  · norm_num [Fin.sum_univ_three, quarticGaussWeight, quarticGaussAtom]
  · simpa only [Fin.val_one, pow_one, gaussianMoment_one] using
      (show (∑ i, quarticGaussWeight i * quarticGaussAtom i) = 0 by
        norm_num [Fin.sum_univ_three, quarticGaussWeight, quarticGaussAtom] )
  · simp only [gaussianMoment_two]
    norm_num [Fin.sum_univ_three, quarticGaussWeight, quarticGaussAtom]
  · simp only [gaussianMoment_three]
    norm_num [Fin.sum_univ_three, quarticGaussWeight, quarticGaussAtom]
    <;> ring
  · simp only [gaussianMoment_four]
    have h4 : (Real.sqrt 3)^4 = (9:ℝ) := by nlinarith [congrArg (fun x : ℝ => x^2) hs]
    have hm4 : (-Real.sqrt 3)^4 = (9:ℝ) := by
      calc
        _ = (Real.sqrt 3)^4 := by ring
        _ = _ := h4
    norm_num [Fin.sum_univ_three, quarticGaussWeight, quarticGaussAtom, h4, hm4]

theorem quarticGaussWeight_sum : ∑ i, quarticGaussWeight i = 1 := by
  norm_num [Fin.sum_univ_three, quarticGaussWeight]

theorem quarticGaussAtom_mean : ∑ i, quarticGaussWeight i * quarticGaussAtom i = 0 := by
  simpa only [Fin.val_one, pow_one, gaussianMoment_one] using quarticGaussQuadrature 1

theorem quarticGaussAtom_second : ∑ i, quarticGaussWeight i * quarticGaussAtom i ^ 2 = 1 := by
  have h := quarticGaussQuadrature 2
  change (∑ i, quarticGaussWeight i * quarticGaussAtom i ^ (2:ℕ)) =
    ∫ x : ℝ, x^(2:ℕ) ∂gaussianReal 0 1 at h
  exact h.trans gaussianMoment_two

end Green17
end

-- Green17/QuarticTensorization.lean
section
open scoped BigOperators
namespace Green17

theorem quartic_mixed_second_le {A B : Type*} [Fintype A] [Fintype B]
    (u : A → ℝ) (v : B → ℝ) (F : A → B → ℝ) (R : A → ℝ)
    (hu : ∀ a, 0 ≤ u a) (hv : ∀ b, 0 ≤ v b) (hR : ∀ a, 0 ≤ R a)
    (h : ∀ a, ∑ b, v b*(F a b)^4 ≤ (R a)^2) :
    (∑ b, v b*(∑ a, u a*(F a b)^2)^2) ≤ (∑ a, u a*R a)^2 := by
  let X (a c : A) := ∑ b, v b*((F a b)^2*(F c b)^2)
  have hX (a c : A) : X a c ≤ R a*R c := by
    let P (b : B) := (F a b)^2*(F c b)^2
    have hc := sum_sq_le_sum_mul_sum_of_pointwise Finset.univ v P
      (fun b => (F a b)^4) (fun b => (F c b)^4)
      (fun b _ => hv b) (fun b _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (fun _ _ => by positivity) (fun _ _ => by positivity)
      (fun b _ => by dsimp only [P]; ring_nf; exact le_rfl)
    have hr : (∑ b, v b*(F a b)^4)*(∑ b, v b*(F c b)^4) ≤ (R a*R c)^2 := by
      rw [mul_pow]
      exact mul_le_mul (h a) (h c) (Finset.sum_nonneg fun b _ => mul_nonneg (hv b) (by positivity))
        (sq_nonneg _)
    exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (mul_nonneg (hR a) (hR c)) (hc.trans hr)
  calc
    _ = ∑ a, ∑ c, (u a*u c)*X a c := by
      have he (b : B) :
          v b*(∑ a, u a*(F a b)^2)^2 =
          ∑ a, ∑ c, (u a*u c)*(v b*((F a b)^2*(F c b)^2)) := by
        rw [pow_two,Finset.sum_mul_sum,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro c _
        ring
      simp_rw [he]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
      simp [X,Finset.mul_sum]
    _ ≤ ∑ a, ∑ c, (u a*u c)*(R a*R c) := by
      exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun c _ =>
        mul_le_mul_of_nonneg_left (hX a c) (mul_nonneg (hu a) (hu c))
    _ = _ := by
      rw [pow_two,Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by ring

theorem quartic_kernel_tensorize {A B : Type*} [Fintype A] [Fintype B]
    (u : A → ℝ) (v : B → ℝ) (K : A → A → ℝ) (L : B → B → ℝ)
    (hu : ∀ a, 0 ≤ u a) (hv : ∀ b, 0 ≤ v b)
    (hK : ∀ f : A → ℝ, ∑ a, u a*(∑ x, K a x*f x)^4 ≤ (∑ x, u x*(f x)^2)^2)
    (hL : ∀ f : B → ℝ, ∑ b, v b*(∑ y, L b y*f y)^4 ≤ (∑ y, v y*(f y)^2)^2)
    (f : A → B → ℝ) :
    (∑ a, ∑ b, u a*v b*(∑ x, K a x*(∑ y, L b y*f x y))^4) ≤
      (∑ a, ∑ b, u a*v b*(f a b)^2)^2 := by
  let F (a : A) (b : B) := ∑ y, L b y*f a y
  let R (a : A) := ∑ b, v b*(f a b)^2
  have hR (a : A) : 0 ≤ R a := Finset.sum_nonneg fun b _ => mul_nonneg (hv b) (sq_nonneg _)
  have hEq : (∑ a, ∑ b, u a*v b*(∑ x, K a x*F x b)^4) =
      ∑ b, v b*∑ a, u a*(∑ x, K a x*F x b)^4 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  change (∑ a, ∑ b, u a*v b*(∑ x, K a x*F x b)^4) ≤ _
  rw [hEq]
  calc
    _ ≤ ∑ b, v b*(∑ a, u a*(F a b)^2)^2 :=
      Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hK (fun a => F a b)) (hv b)
    _ ≤ (∑ a, u a*R a)^2 := quartic_mixed_second_le u v F R hu hv hR (fun a => hL (f a))
    _ = _ := by simp [R,Finset.mul_sum,mul_assoc]

end Green17
end

-- Green17/BiasedBitTensorNoise.lean
section
open scoped BigOperators
namespace Green17

private def finWordConsEquiv (n : ℕ) (A : Type*) :
    (Fin (n+1) → A) ≃ A × (Fin n → A) where
  toFun x := (x 0,fun i => x i.succ)
  invFun x := Fin.cons x.1 x.2
  left_inv x := by funext i; exact Fin.cases (by simp) (fun j => by simp) i
  right_inv x := by ext <;> simp

private theorem finWord_sum_cons {A R : Type*} [Fintype A] [AddCommMonoid R]
    (n : ℕ) (F : (Fin (n+1) → A) → R) :
    (∑ x, F x) = ∑ a : A, ∑ x : Fin n → A, F (Fin.cons a x) := by
  rw [← Fintype.sum_prod_type (fun x : A × (Fin n → A) => F (Fin.cons x.1 x.2))]
  exact Fintype.sum_equiv (finWordConsEquiv n A) _ _ (fun x => congrArg F
    ((finWordConsEquiv n A).left_inv x).symm)

noncomputable def tensorWordMass {A : Type*} {n : ℕ}
    (u : A → ℝ) (x : Fin n → A) : ℝ := ∏ i, u (x i)

noncomputable def tensorWordNoise {A : Type*} {n : ℕ}
    (T : A → A → ℝ) (x y : Fin n → A) : ℝ := ∏ i, T (x i) (y i)

@[simp] theorem tensorWordMass_cons {A : Type*} {n : ℕ}
    (u : A → ℝ) (a : A) (x : Fin n → A) :
    tensorWordMass u (Fin.cons a x) = u a * tensorWordMass u x := by
  simp [tensorWordMass,Fin.prod_univ_succ]

@[simp] theorem tensorWordNoise_cons {A : Type*} {n : ℕ}
    (T : A → A → ℝ) (a b : A) (x y : Fin n → A) :
    tensorWordNoise T (Fin.cons a x) (Fin.cons b y) = T a b * tensorWordNoise T x y := by
  simp [tensorWordNoise,Fin.prod_univ_succ]

 
theorem tensorWordNoise_quartic {A : Type*} [Fintype A]
    (u : A → ℝ) (T : A → A → ℝ)
    (hu : ∀ a, 0 ≤ u a)
    (hT : ∀ f : A → ℝ,
      (∑ a, u a * (∑ b, T a b * f b)^4) ≤ (∑ b, u b * (f b)^2)^2)
    (n : ℕ) (f : (Fin n → A) → ℝ) :
    (∑ x, tensorWordMass u x * (∑ y, tensorWordNoise T x y * f y)^4) ≤
      (∑ x, tensorWordMass u x * (f x)^2)^2 := by
  induction n with
  | zero =>
    simp only [tensorWordMass,tensorWordNoise,Finset.univ_eq_empty,Finset.prod_empty,
      Fintype.sum_unique,one_mul,← pow_mul, Nat.reduceMul, le_refl]
  | succ n ih =>
    have h := quartic_kernel_tensorize u (tensorWordMass (n := n) u) T
      (tensorWordNoise T) hu (fun b => Finset.prod_nonneg fun i _ => hu (b i))
      hT ih (fun a b => f (Fin.cons a b))
    rw [finWord_sum_cons n,finWord_sum_cons n]
    simp only [tensorWordMass_cons]
    have he (a : A) (b : Fin n → A) :
        (∑ y, tensorWordNoise T (Fin.cons a b) y*f y) =
        ∑ x : A, T a x * ∑ y : Fin n → A, tensorWordNoise T b y * f (Fin.cons x y) := by
      rw [finWord_sum_cons n]
      simp only [tensorWordNoise_cons,Finset.mul_sum,mul_assoc]
    simp_rw [he]
    exact h

 
theorem exists_biasedBit_tensorQuartic (p : ℝ) (hp : 0 < p) (hp1 : p < 1) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∀ (n : ℕ) (f : (Fin n → Bool) → ℝ),
      (∑ x, tensorWordMass (bernoulliBitMass p) x *
        (∑ y, tensorWordNoise (bitNoiseKernel p θ) x y * f y)^4) ≤
      (∑ x, tensorWordMass (bernoulliBitMass p) x * (f x)^2)^2 := by
  obtain ⟨θ,hθ,hθ1,h⟩ := exists_biasedBit_quartic_noise p hp hp1
  refine ⟨θ,hθ,hθ1, tensorWordNoise_quartic (bernoulliBitMass p) (bitNoiseKernel p θ) ?_ h⟩
  intro a
  cases a <;> simp [bernoulliBitMass,hp.le,hp1.le]

end Green17
end

-- Green17/HeterogeneousQuartic.lean
section
open scoped BigOperators
namespace Green17

private def wordHeadTail (n : ℕ) (A : Type*) :
    (Fin (n + 1) → A) ≃ A × (Fin n → A) where
  toFun x := (x 0, fun i => x i.succ)
  invFun x := Fin.cons x.1 x.2
  left_inv x := by funext i; exact Fin.cases (by simp) (fun j => by simp) i
  right_inv x := by ext <;> simp

private theorem sum_wordHeadTail {A R : Type*} [Fintype A] [AddCommMonoid R]
    (n : ℕ) (F : (Fin (n + 1) → A) → R) :
    (∑ x, F x) = ∑ a : A, ∑ x : Fin n → A, F (Fin.cons a x) := by
  rw [← Fintype.sum_prod_type (fun x : A × (Fin n → A) => F (Fin.cons x.1 x.2))]
  exact Fintype.sum_equiv (wordHeadTail n A) _ _ (fun x => congrArg F
    ((wordHeadTail n A).left_inv x).symm)

noncomputable def varyingWordMass {A : Type*} {n : ℕ}
    (u : Fin n → A → ℝ) (x : Fin n → A) : ℝ := ∏ i, u i (x i)

noncomputable def varyingWordKernel {A : Type*} {n : ℕ}
    (T : Fin n → A → A → ℝ) (x y : Fin n → A) : ℝ := ∏ i, T i (x i) (y i)

@[simp] theorem varyingWordMass_cons {A : Type*} {n : ℕ}
    (u : Fin (n+1) → A → ℝ) (a : A) (x : Fin n → A) :
    varyingWordMass u (Fin.cons a x) = u 0 a * varyingWordMass (fun i => u i.succ) x := by
  simp [varyingWordMass, Fin.prod_univ_succ]

@[simp] theorem varyingWordKernel_cons {A : Type*} {n : ℕ}
    (T : Fin (n+1) → A → A → ℝ) (a b : A) (x y : Fin n → A) :
    varyingWordKernel T (Fin.cons a x) (Fin.cons b y) =
      T 0 a b * varyingWordKernel (fun i => T i.succ) x y := by
  simp [varyingWordKernel, Fin.prod_univ_succ]

 
theorem varyingWordKernel_quartic {A : Type*} [Fintype A]
    {n : ℕ} (u : Fin n → A → ℝ) (T : Fin n → A → A → ℝ)
    (hu : ∀ i a, 0 ≤ u i a)
    (hT : ∀ i (f : A → ℝ),
      (∑ a, u i a * (∑ b, T i a b * f b)^4) ≤ (∑ b, u i b * (f b)^2)^2)
    (f : (Fin n → A) → ℝ) :
    (∑ x, varyingWordMass u x * (∑ y, varyingWordKernel T x y * f y)^4) ≤
      (∑ x, varyingWordMass u x * (f x)^2)^2 := by
  induction n with
  | zero =>
    simp only [varyingWordMass, varyingWordKernel, Finset.univ_eq_empty, Finset.prod_empty,
      Fintype.sum_unique, one_mul, ← pow_mul, Nat.reduceMul, le_refl]
  | succ n ih =>
    have h := quartic_kernel_tensorize (u 0) (varyingWordMass (fun i : Fin n => u i.succ)) (T 0)
      (varyingWordKernel (fun i : Fin n => T i.succ)) (hu 0)
      (fun b => Finset.prod_nonneg fun i _ => hu i.succ (b i)) (hT 0)
      (ih (fun i => u i.succ) (fun i => T i.succ) (fun i => hu i.succ)
        (fun i => hT i.succ)) (fun a b => f (Fin.cons a b))
    rw [sum_wordHeadTail n, sum_wordHeadTail n]
    simp only [varyingWordMass_cons]
    have he (a : A) (b : Fin n → A) :
        (∑ y, varyingWordKernel T (Fin.cons a b) y * f y) =
        ∑ x : A, T 0 a x * ∑ y : Fin n → A,
          varyingWordKernel (fun i : Fin n => T i.succ) b y * f (Fin.cons x y) := by
      rw [sum_wordHeadTail n]
      simp only [varyingWordKernel_cons, Finset.mul_sum, mul_assoc]
    simp_rw [he]
    exact h

 
theorem varying_resample_quartic {A : Type*} [Fintype A] [DecidableEq A]
    {n : ℕ} (u : Fin n → A → ℝ) {m θ : ℝ} (hm : 0 < m)
    (hu : ∀ i a, m ≤ u i a) (hmass : ∀ i, ∑ a, u i a = 1)
    (hθ : 0 ≤ θ) (htm : θ ≤ m) (hts : θ ≤ 1/4) (f : (Fin n → A) → ℝ) :
    (∑ x, varyingWordMass u x *
      (∑ y, varyingWordKernel (fun i => FiniteAlphabetNoise.kernel (u i) θ) x y * f y)^4) ≤
      (∑ x, varyingWordMass u x * (f x)^2)^2 := by
  apply varyingWordKernel_quartic u _ (fun i a => hm.le.trans (hu i a))
  intro i g
  simpa only [FiniteAlphabetNoise.kernel_apply] using
    FiniteAlphabetNoise.resample_quartic_le (u i) m θ hm (hu i) (hmass i) hθ htm hts g

end Green17
end

-- Green17/TernaryNoiseModes.lean
section
open scoped BigOperators
namespace Green17

noncomputable def ternaryNoiseWeight (_ : Fin 3) : ℝ := 1/3

noncomputable def ternaryNoiseKernel (θ : ℝ) (x y : Fin 3) : ℝ :=
  (if x=y then θ else 0)+(1-θ)*ternaryNoiseWeight y

noncomputable def ternaryScaleA : ℝ := √((3:ℝ)/2)
noncomputable def ternaryScaleB : ℝ := √((1:ℝ)/2)

noncomputable def ternaryNoiseScore (k x : Fin 3) : ℝ :=
  if k = 0 then 1 else if k = 1 then
    (if x = 0 then ternaryScaleA else if x = 1 then -ternaryScaleA else 0)
  else (if x = 2 then -2*ternaryScaleB else ternaryScaleB)

theorem ternaryNoiseScore_orthogonal (k l : Fin 3) :
    (∑ x, ternaryNoiseWeight x * (ternaryNoiseScore k x * ternaryNoiseScore l x)) =
      if k=l then 1 else 0 := by
  have ha : ternaryScaleA^2 = 3/2 := Real.sq_sqrt (by norm_num)
  have hb : ternaryScaleB^2 = 1/2 := Real.sq_sqrt (by norm_num)
  fin_cases k <;> fin_cases l <;>
    norm_num [Fin.sum_univ_three,ternaryNoiseWeight,ternaryNoiseScore] <;> nlinarith

theorem ternaryNoiseScore_complete (x y : Fin 3) :
    (∑ k, ternaryNoiseWeight y*(ternaryNoiseScore k x * ternaryNoiseScore k y)) =
      if x=y then 1 else 0 := by
  have ha : ternaryScaleA^2 = 3/2 := Real.sq_sqrt (by norm_num)
  have hb : ternaryScaleB^2 = 1/2 := Real.sq_sqrt (by norm_num)
  fin_cases x <;> fin_cases y <;>
    norm_num [Fin.sum_univ_three,ternaryNoiseWeight,ternaryNoiseScore] <;> nlinarith

theorem ternaryNoiseScore_noise (θ : ℝ) (k x : Fin 3) :
    (∑ y, ternaryNoiseKernel θ x y * ternaryNoiseScore k y) =
      (if k = 0 then 1 else θ)*ternaryNoiseScore k x := by
  fin_cases k <;> fin_cases x <;>
    norm_num [Fin.sum_univ_three,ternaryNoiseWeight,ternaryNoiseScore,ternaryNoiseKernel] <;> ring

noncomputable def ternaryWordScore {n : ℕ}
    (k x : Fin n → Fin 3) : ℝ := ∏ i, ternaryNoiseScore (k i) (x i)

def ternaryWordDegree {n : ℕ} (k : Fin n → Fin 3) : ℕ :=
  (Finset.univ.filter fun i => k i ≠ 0).card

theorem ternaryWordScore_orthogonal 
    {n : ℕ} (k l : Fin n → Fin 3) :
    (∑ x, tensorWordMass (ternaryNoiseWeight) x * (ternaryWordScore k x * ternaryWordScore l x)) =
      if k=l then 1 else 0 := by
  classical
  simp only [tensorWordMass,ternaryWordScore,← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i x => ternaryNoiseWeight x *
    (ternaryNoiseScore (k i) x * ternaryNoiseScore (l i) x))]
  simp only [ternaryNoiseScore_orthogonal]
  by_cases h : k=l
  · subst l
    simp
  · obtain ⟨i,hi⟩ : ∃ i, k i ≠ l i := by
      by_contra! contra
      exact h (funext contra)
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

theorem ternaryWordScore_noise (θ : ℝ) {n : ℕ}
    (k x : Fin n → Fin 3) :
    (∑ y, tensorWordNoise (ternaryNoiseKernel θ) x y * ternaryWordScore k y) =
      θ^ternaryWordDegree k * ternaryWordScore k x := by
  simp only [tensorWordNoise,ternaryWordScore,← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i y => ternaryNoiseKernel θ (x i) y * ternaryNoiseScore (k i) y)]
  simp only [ternaryNoiseScore_noise θ,Finset.prod_mul_distrib]
  congr 1
  change (∏ i, if k i = 0 then 1 else θ) = _
  have h (i : Fin n) : (if k i = 0 then 1 else θ) = if k i ≠ 0 then θ else 1 := by
    by_cases hi : k i = 0 <;> simp [hi]
  simp_rw [h]
  rw [Finset.prod_ite]
  simp [ternaryWordDegree]

theorem ternaryWordScore_complete {n : ℕ}
    (x y : Fin n → Fin 3) :
    (∑ k, tensorWordMass (ternaryNoiseWeight) y *
      (ternaryWordScore k x * ternaryWordScore k y)) =
      if x=y then 1 else 0 := by
  classical
  simp only [tensorWordMass,ternaryWordScore,← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i k => ternaryNoiseWeight (y i) *
    (ternaryNoiseScore k (x i) * ternaryNoiseScore k (y i)))]
  simp only [ternaryNoiseScore_complete]
  by_cases h : x=y
  · subst y
    simp
  · obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! contra
      exact h (funext contra)
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

noncomputable def ternaryWordCoeff {n : ℕ}
    (f : (Fin n → Fin 3) → ℝ) (k : Fin n → Fin 3) : ℝ :=
  ∑ x, tensorWordMass (ternaryNoiseWeight) x * f x * ternaryWordScore k x

theorem ternaryWordScore_expansion {n : ℕ}
    (f : (Fin n → Fin 3) → ℝ) (x : Fin n → Fin 3) :
    f x = ∑ k, ternaryWordCoeff f k * ternaryWordScore k x := by
  classical
  symm
  unfold ternaryWordCoeff
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ y, f y * (∑ k, tensorWordMass (ternaryNoiseWeight) y *
      (ternaryWordScore k x * ternaryWordScore k y)) := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by simp [ternaryWordScore_complete]

theorem ternaryWordCoeff_parseval {n : ℕ}
    (f : (Fin n → Fin 3) → ℝ) :
    (∑ x, tensorWordMass (ternaryNoiseWeight) x * (f x)^2) = ∑ k, (ternaryWordCoeff f k)^2 := by
  classical
  let c := ternaryWordCoeff f
  let u := tensorWordMass (n := n) (ternaryNoiseWeight)
  let φ := ternaryWordScore (n := n)
  calc
    _ = ∑ x, u x * (f x * ∑ k, c k*φ k x) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [← ternaryWordScore_expansion f x,pow_two]
    _ = ∑ k, c k * ∑ x, u x*f x*φ k x := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      rw [pow_two]
      rfl

theorem ternaryWordNoise_expansion (θ : ℝ) {n : ℕ}
    (f : (Fin n → Fin 3) → ℝ) (x : Fin n → Fin 3) :
    (∑ y, tensorWordNoise (ternaryNoiseKernel θ) x y * f y) =
      ∑ k, (θ^ternaryWordDegree k * ternaryWordCoeff f k) * ternaryWordScore k x := by
  let c := ternaryWordCoeff f
  let K := tensorWordNoise (n := n) (ternaryNoiseKernel θ)
  calc
    _ = ∑ y, K x y * ∑ k, c k * ternaryWordScore k y := by
      apply Finset.sum_congr rfl
      intro y _
      rw [← ternaryWordScore_expansion f y]
    _ = ∑ k, c k * ∑ y, K x y * ternaryWordScore k y := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
      simp only [K,ternaryWordScore_noise θ]
      exact Finset.sum_congr rfl fun _ _ => by dsimp [c]; ring

theorem ternaryWordNoise_bilinear (θ : ℝ) {n : ℕ}
    (f g : (Fin n → Fin 3) → ℝ) :
    (∑ x, tensorWordMass (ternaryNoiseWeight) x * f x *
      (∑ y, tensorWordNoise (ternaryNoiseKernel θ) x y * g y)) =
      ∑ k, θ^ternaryWordDegree k * ternaryWordCoeff f k * ternaryWordCoeff g k := by
  simp_rw [ternaryWordNoise_expansion θ g]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold ternaryWordCoeff
  apply Finset.sum_congr rfl
  intro k _
  simp only [Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

end Green17
end

-- Green17/HeterogeneousDegreeQuartic.lean
section
open scoped BigOperators
namespace Green17

section Modes
variable {X K : Type*} [Fintype X] [Fintype K] [DecidableEq K] [Zero K]
  {n : ℕ}

noncomputable def varyingWordMode
    (φ : Fin n → K → X → ℝ) (k : Fin n → K) (x : Fin n → X) : ℝ :=
  ∏ i, φ i (k i) (x i)

def varyingDegree (k : Fin n → K) : ℕ :=
  (Finset.univ.filter fun i => k i ≠ 0).card

theorem varyingWordMode_orthogonal
    (u : Fin n → X → ℝ) (φ : Fin n → K → X → ℝ)
    (hφ : ∀ i k l, (∑ x, u i x * (φ i k x * φ i l x)) = if k=l then 1 else 0)
    (k l : Fin n → K) :
    (∑ x, varyingWordMass u x * (varyingWordMode φ k x * varyingWordMode φ l x)) =
      if k=l then 1 else 0 := by
  classical
  simp only [varyingWordMass, varyingWordMode, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i x => u i x * (φ i (k i) x * φ i (l i) x))]
  simp only [hφ]
  by_cases h : k=l
  · subst l
    simp
  · obtain ⟨i, hi⟩ : ∃ i, k i ≠ l i := by
      by_contra! contra
      exact h (funext contra)
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem varyingWordMode_noise
    (T : Fin n → X → X → ℝ) (φ : Fin n → K → X → ℝ) (θ : ℝ)
    (hφ : ∀ i k x, (∑ y, T i x y * φ i k y) =
      (if k = 0 then 1 else θ) * φ i k x)
    (k : Fin n → K) (x : Fin n → X) :
    (∑ y, varyingWordKernel T x y * varyingWordMode φ k y) =
      θ ^ varyingDegree k * varyingWordMode φ k x := by
  simp only [varyingWordKernel, varyingWordMode, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i y => T i (x i) y * φ i (k i) y)]
  simp only [hφ, Finset.prod_mul_distrib]
  congr 1
  have h (i : Fin n) : (if k i = 0 then 1 else θ) = if k i ≠ 0 then θ else 1 := by
    by_cases hi : k i = 0 <;> simp [hi]
  simp_rw [h]
  rw [Finset.prod_ite]
  simp [varyingDegree]

theorem varyingModeSum_energy (u : Fin n → X → ℝ) (φ : Fin n → K → X → ℝ)
    (hφ : ∀ i k l, (∑ x, u i x * (φ i k x * φ i l x)) = if k=l then 1 else 0)
    (c : (Fin n → K) → ℝ) :
    (∑ x, varyingWordMass u x * (∑ k, c k * varyingWordMode φ k x)^2) =
      ∑ k, (c k)^2 := by
  classical
  simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm]
  calc
    _ = ∑ l, (c k * c l) * ∑ x, varyingWordMass u x *
      (varyingWordMode φ k x * varyingWordMode φ l x) := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = c k * c k := by
      simp only [varyingWordMode_orthogonal u φ hφ, mul_ite, mul_one, mul_zero]
      simp

theorem varyingModeSum_noise (T : Fin n → X → X → ℝ) (φ : Fin n → K → X → ℝ) (θ : ℝ)
    (hφ : ∀ i k x, (∑ y, T i x y * φ i k y) =
      (if k = 0 then 1 else θ) * φ i k x)
    (c : (Fin n → K) → ℝ) (x : Fin n → X) :
    (∑ y, varyingWordKernel T x y * (∑ k, c k * varyingWordMode φ k y)) =
      ∑ k, (θ ^ varyingDegree k * c k) * varyingWordMode φ k x := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  calc
    _ = c k * ∑ y, varyingWordKernel T x y * varyingWordMode φ k y := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [varyingWordMode_noise T φ θ hφ]; ring

 
theorem varyingDegreeQuartic (u : Fin n → X → ℝ)
    (T : Fin n → X → X → ℝ) (φ : Fin n → K → X → ℝ)
    (θ : ℝ) (ht : 0 < θ) (ht1 : θ ≤ 1)
    (hu : ∀ i x, 0 ≤ u i x)
    (hT : ∀ i (f : X → ℝ),
      (∑ a, u i a * (∑ b, T i a b * f b)^4) ≤ (∑ b, u i b * (f b)^2)^2)
    (hφ : ∀ i k l, (∑ x, u i x * (φ i k x * φ i l x)) = if k=l then 1 else 0)
    (hmode : ∀ i k x, (∑ y, T i x y * φ i k y) =
      (if k = 0 then 1 else θ) * φ i k x)
    (d : ℕ) (c : (Fin n → K) → ℝ) (hc : ∀ k, d < varyingDegree k → c k = 0) :
    (∑ x, varyingWordMass u x * (∑ k, c k * varyingWordMode φ k x)^4) ≤
      ((θ⁻¹)^(2*d) * ∑ k, (c k)^2)^2 := by
  let b : (Fin n → K) → ℝ := fun k => (θ⁻¹)^varyingDegree k * c k
  have h := varyingWordKernel_quartic u T hu hT (fun x => ∑ k, b k * varyingWordMode φ k x)
  have hcancel (k : Fin n → K) : θ ^ varyingDegree k * b k = c k := by
    dsimp [b]
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ ht.ne', one_pow, one_mul]
  simp_rw [varyingModeSum_noise T φ θ hmode, hcancel, varyingModeSum_energy u φ hφ] at h
  refine h.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun k _ => sq_nonneg (b k)) ?_ 2)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  by_cases hd : varyingDegree k ≤ d
  · dsimp [b]
    rw [mul_pow, ← pow_mul]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg (c k))
    exact pow_le_pow_right₀ ((one_le_inv₀ ht).2 ht1) (by omega)
  · simp [b, hc k (lt_of_not_ge hd)]

 
theorem varyingDegreeResampleQuartic [DecidableEq X] (u : Fin n → X → ℝ)
    (φ : Fin n → K → X → ℝ) {m θ : ℝ} (hm : 0 < m) (ht : 0 < θ)
    (hu : ∀ i x, m ≤ u i x) (hmass : ∀ i, ∑ x, u i x = 1)
    (htm : θ ≤ m) (hts : θ ≤ 1/4)
    (hzero : ∀ i x, φ i 0 x = 1)
    (hφ : ∀ i k l, (∑ x, u i x * (φ i k x * φ i l x)) = if k=l then 1 else 0)
    (d : ℕ) (c : (Fin n → K) → ℝ) (hc : ∀ k, d < varyingDegree k → c k = 0) :
    (∑ x, varyingWordMass u x * (∑ k, c k * varyingWordMode φ k x)^4) ≤
      ((θ⁻¹)^(2*d) * ∑ k, (c k)^2)^2 := by
  apply varyingDegreeQuartic u (fun i => FiniteAlphabetNoise.kernel (u i) θ) φ θ ht
    (by linarith) (fun i x => hm.le.trans (hu i x)) _ hφ _ d c hc
  · intro i f
    simpa only [FiniteAlphabetNoise.kernel_apply] using
      FiniteAlphabetNoise.resample_quartic_le (u i) m θ hm (hu i) (hmass i) ht.le htm hts f
  · intro i k x
    have ha : FiniteAlphabetNoise.average (u i) (φ i k) = if k = 0 then 1 else 0 := by
      simpa only [FiniteAlphabetNoise.average, hzero, mul_one] using hφ i k 0
    rw [FiniteAlphabetNoise.kernel_apply, FiniteAlphabetNoise.resample, ha]
    by_cases hk : k = 0
    · subst k
      simp [hzero]
    · simp [hk]

end Modes
end Green17
end

-- Green17/FiniteHybridQuartic.lean
section
open scoped BigOperators
namespace Green17

abbrev HybridAtom := Fin 3 × Fin 3

noncomputable def hybridAtomMass (b : Bool) (x : HybridAtom) : ℝ :=
  if b then quarticGaussWeight x.1 * quarticGaussWeight x.2 else
    ternaryNoiseWeight x.1 * ternaryNoiseWeight x.2

noncomputable def hybridModeLeft (b : Bool) (k x : Fin 3) : ℝ :=
  if b then (if k = 1 then quarticGaussAtom x else 1) else ternaryNoiseScore k x

noncomputable def hybridModeRight (b : Bool) (k x : Fin 3) : ℝ :=
  if b && decide (k = 2) then quarticGaussAtom x else 1

noncomputable def hybridMode (b : Bool) (k : Fin 3) (x : HybridAtom) : ℝ :=
  hybridModeLeft b k x.1 * hybridModeRight b k x.2

theorem hybridAtomMass_lb (b : Bool) (x : HybridAtom) : 1/36 ≤ hybridAtomMass b x := by
  cases b
  · norm_num [hybridAtomMass, ternaryNoiseWeight]
  · change 1/36 ≤ quarticGaussWeight x.1 * quarticGaussWeight x.2
    calc
      _ = (1/6:ℝ) * (1/6) := by norm_num
      _ ≤ _ := mul_le_mul (quarticGaussWeight_lb x.1) (quarticGaussWeight_lb x.2)
        (by norm_num) ((by norm_num : (0:ℝ) ≤ 1/6).trans (quarticGaussWeight_lb x.1))

private theorem pairWeight_sum (u v : Fin 3 → ℝ) :
    (∑ x : HybridAtom, u x.1 * v x.2) = (∑ a, u a) * ∑ b, v b := by
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  simp only [Finset.mul_sum]

private theorem ternaryWeight_sum : ∑ a : Fin 3, ternaryNoiseWeight a = 1 := by
  norm_num [Fin.sum_univ_three, ternaryNoiseWeight]

theorem hybridAtomMass_sum (b : Bool) : ∑ x, hybridAtomMass b x = 1 := by
  cases b
  · change (∑ x : HybridAtom, ternaryNoiseWeight x.1 * ternaryNoiseWeight x.2) = _
    rw [pairWeight_sum, ternaryWeight_sum, one_mul]
  · change (∑ x : HybridAtom, quarticGaussWeight x.1 * quarticGaussWeight x.2) = _
    rw [pairWeight_sum, quarticGaussWeight_sum, one_mul]

theorem hybridMode_zero (b : Bool) (x : HybridAtom) : hybridMode b 0 x = 1 := by
  cases b <;> norm_num [hybridMode, hybridModeLeft, hybridModeRight, ternaryNoiseScore]

private theorem pairWeight_modeProduct (u f g a b : Fin 3 → ℝ) :
    (∑ x : HybridAtom, (u x.1 * u x.2) * ((f x.1 * a x.2) * (g x.1 * b x.2))) =
      (∑ x, u x * (f x * g x)) * (∑ x, u x * (a x * b x)) := by
  rw [← pairWeight_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem hybridMode_orthogonal (b : Bool) (k l : Fin 3) :
    (∑ x, hybridAtomMass b x * (hybridMode b k x * hybridMode b l x)) =
      if k=l then 1 else 0 := by
  cases b
  · change (∑ x : HybridAtom, (ternaryNoiseWeight x.1 * ternaryNoiseWeight x.2) *
        ((ternaryNoiseScore k x.1 * 1) * (ternaryNoiseScore l x.1 * 1))) = _
    rw [pairWeight_modeProduct ternaryNoiseWeight (ternaryNoiseScore k) (ternaryNoiseScore l)
      (fun _ => 1) (fun _ => 1), ternaryNoiseScore_orthogonal]
    simp [ternaryWeight_sum]
  · change (∑ x : HybridAtom, (quarticGaussWeight x.1 * quarticGaussWeight x.2) *
        ((hybridModeLeft true k x.1 * hybridModeRight true k x.2) *
          (hybridModeLeft true l x.1 * hybridModeRight true l x.2))) = _
    rw [pairWeight_modeProduct]
    have hs : (∑ x, quarticGaussWeight x * (quarticGaussAtom x * quarticGaussAtom x)) = 1 := by
      simpa only [← pow_two] using quarticGaussAtom_second
    fin_cases k <;> fin_cases l <;>
      norm_num [hybridModeLeft, hybridModeRight, quarticGaussWeight_sum, quarticGaussAtom_mean, hs]

 
theorem finiteHybrid_quartic {n : ℕ} (b : Fin n → Bool)
    (d : ℕ) (c : (Fin n → Fin 3) → ℝ) (hc : ∀ k, d < varyingDegree k → c k = 0) :
    (∑ x, varyingWordMass (fun i => hybridAtomMass (b i)) x *
      (∑ k, c k * varyingWordMode (fun i => hybridMode (b i)) k x)^4) ≤
      ((36:ℝ)^(2*d) * ∑ k, (c k)^2)^2 := by
  have h := varyingDegreeResampleQuartic (fun i => hybridAtomMass (b i))
    (fun i => hybridMode (b i)) (m := 1/36) (θ := 1/36)
    (by norm_num) (by norm_num) (fun i => hybridAtomMass_lb (b i))
    (fun i => hybridAtomMass_sum (b i)) le_rfl (by norm_num)
    (fun i => hybridMode_zero (b i)) (fun i => hybridMode_orthogonal (b i)) d c hc
  norm_num at h
  exact h

end Green17
end

-- Green17/ModeInfluences.lean
section
open scoped BigOperators
namespace Green17

variable {K : Type*} [Fintype K] [DecidableEq K] [Zero K] {n : ℕ}

 
noncomputable def modeInfluence (c : (Fin n → K) → ℝ) (i : Fin n) : ℝ :=
  ∑ k, if k i = 0 then 0 else (c k)^2

theorem modeInfluence_nonneg (c : (Fin n → K) → ℝ) (i : Fin n) :
    0 ≤ modeInfluence c i := by
  exact Finset.sum_nonneg fun k _ => by split <;> positivity

theorem sum_modeInfluence (c : (Fin n → K) → ℝ) :
    ∑ i, modeInfluence c i = ∑ k, (varyingDegree k : ℝ)*(c k)^2 := by
  unfold modeInfluence
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  have h (i : Fin n) : (if k i = 0 then 0 else (c k)^2) =
      (if k i ≠ 0 then (c k)^2 else 0) := by by_cases hi : k i = 0 <;> simp [hi]
  simp_rw [h]
  rw [← Finset.sum_filter]
  simp [varyingDegree, nsmul_eq_mul]

theorem sum_modeInfluence_le (c : (Fin n → K) → ℝ) (d : ℕ)
    (hc : ∀ k, d < varyingDegree k → c k = 0) :
    ∑ i, modeInfluence c i ≤ (d : ℝ)*∑ k, (c k)^2 := by
  rw [sum_modeInfluence, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  by_cases h : varyingDegree k ≤ d
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (sq_nonneg _)
  · simp [hc k (lt_of_not_ge h)]

 
noncomputable def activeModeCoeffs (c : (Fin n → K) → ℝ) (i : Fin n) :
    (Fin n → K) → ℝ := fun k => if k i = 0 then 0 else c k

noncomputable def inactiveModeCoeffs (c : (Fin n → K) → ℝ) (i : Fin n) :
    (Fin n → K) → ℝ := fun k => if k i = 0 then c k else 0

theorem activeModeCoeffs_energy (c : (Fin n → K) → ℝ) (i : Fin n) :
    ∑ k, (activeModeCoeffs c i k)^2 = modeInfluence c i := by
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : k i = 0 <;> simp [modeInfluence, activeModeCoeffs, h]

theorem activeModeCoeffs_degree (c : (Fin n → K) → ℝ) (i : Fin n) (d : ℕ)
    (hc : ∀ k, d < varyingDegree k → c k = 0) :
    ∀ k, d < varyingDegree k → activeModeCoeffs c i k = 0 := by
  intro k hk
  simp [activeModeCoeffs, hc k hk]

theorem modeCoeff_split (c : (Fin n → K) → ℝ) (i : Fin n) (k : Fin n → K) :
    c k = inactiveModeCoeffs c i k + activeModeCoeffs c i k := by
  by_cases h : k i = 0 <;> simp [inactiveModeCoeffs, activeModeCoeffs, h]

end Green17
end

-- Green17/ProductMomentTransfer.lean
section
open MeasureTheory
open scoped BigOperators
namespace Green17

 
theorem wordMode_power_expand {ι K : Type*} {A : ι → Type*} [Fintype ι] [DecidableEq ι] [Fintype K]
    (φ : (i : ι) → K → A i → ℝ) (c : (ι → K) → ℝ) (x : (i : ι) → A i) (p : ℕ) :
    (∑ k, c k * ∏ i, φ i (k i) (x i))^p =
      ∑ w : Fin p → (ι → K), (∏ j, c (w j)) * ∏ i, ∏ j, φ i (w j i) (x i) := by
  classical
  have hh := Fintype.prod_sum (fun (_ : Fin p) (k : ι → K) =>
    c k * ∏ i, φ i (k i) (x i))
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hh
  rw [hh]
  apply Finset.sum_congr rfl
  intro w _
  rw [Finset.prod_mul_distrib, Finset.prod_comm (s := (Finset.univ : Finset (Fin p)))
    (t := (Finset.univ : Finset ι))]

 
theorem productMode_integral_eq_weight_sum {K A : Type*} {n p : ℕ} {X : Fin n → Type*}
    [Fintype K] [Fintype A] [∀ i, MeasurableSpace (X i)]
    (μ : (i : Fin n) → Measure (X i)) [∀ i, SigmaFinite (μ i)]
    (u : Fin n → A → ℝ) (ψ : (i : Fin n) → K → X i → ℝ) (φ : Fin n → K → A → ℝ)
    (c : (Fin n → K) → ℝ)
    (hi : ∀ i (w : Fin p → K), Integrable (fun y => ∏ j, ψ i (w j) y) (μ i))
    (hm : ∀ i (w : Fin p → K), (∫ y, ∏ j, ψ i (w j) y ∂μ i) =
      ∑ a, u i a * ∏ j, φ i (w j) a) :
    (∫ x : (i : Fin n) → X i, (∑ k, c k * ∏ i, ψ i (k i) (x i))^p ∂Measure.pi μ) =
      ∑ x : Fin n → A, varyingWordMass u x * (∑ k, c k * ∏ i, φ i (k i) (x i))^p := by
  classical
  simp_rw [wordMode_power_expand]
  rw [integral_finsetSum _ (fun w _ => (Integrable.fintype_prod_dep
    (fun i => hi i (fun j => w j i))).const_mul _)]
  simp only [integral_const_mul]
  calc
    _ = ∑ w : Fin p → (Fin n → K), (∏ j, c (w j)) *
        ∏ i, ∑ a, u i a * ∏ j, φ i (w j i) a := by
      apply Finset.sum_congr rfl
      intro w _
      congr 1
      rw [integral_fintype_prod_eq_prod (fun i y => ∏ j, ψ i (w j i) y)]
      exact Finset.prod_congr rfl (fun i _ => hm i (fun j => w j i))
    _ = _ := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro w _
      have hs :
          (∑ x : Fin n → A, varyingWordMass u x * ∏ i, ∏ j, φ i (w j i) (x i)) =
          ∏ i, ∑ a, u i a * ∏ j, φ i (w j i) a := by
        simp only [varyingWordMass, ← Finset.prod_mul_distrib]
        exact (Fintype.prod_sum (fun (i : Fin n) (a : A) => u i a * ∏ j, φ i (w j i) a)).symm
      rw [← hs, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      ring

end Green17
end

-- Green17/GaussianSiteQuadrature.lean
section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace Green17

def gaussianPairMode (k : Fin 3) (x : ℝ × ℝ) : ℝ :=
  (if k = 1 then x.1 else 1) * (if k = 2 then x.2 else 1)

noncomputable def gaussianPairMeasure : Measure (ℝ × ℝ) :=
  (gaussianReal 0 1).prod (gaussianReal 0 1)

instance : IsProbabilityMeasure gaussianPairMeasure :=
  inferInstanceAs (IsProbabilityMeasure ((gaussianReal 0 1).prod (gaussianReal 0 1)))

@[simp] theorem gaussianPairMode_at_atoms (k : Fin 3) (x : HybridAtom) :
    gaussianPairMode k (quarticGaussAtom x.1, quarticGaussAtom x.2) = hybridMode true k x := by
  simp [gaussianPairMode, hybridMode, hybridModeLeft, hybridModeRight]

private theorem mode_factor_power {p : ℕ} (w : Fin p → Fin 3) (x : ℝ × ℝ) :
    (∏ j, gaussianPairMode (w j) x) =
      x.1^((Finset.univ.filter fun j => w j = 1).card) *
      x.2^((Finset.univ.filter fun j => w j = 2).card) := by
  simp only [gaussianPairMode, Finset.prod_mul_distrib]
  rw [Finset.prod_ite, Finset.prod_ite]
  simp

theorem gaussianPairMode_integrable {p : ℕ} (w : Fin p → Fin 3) :
    Integrable (fun x => ∏ j, gaussianPairMode (w j) x) gaussianPairMeasure := by
  simp_rw [mode_factor_power]
  exact (gaussianStandard_integrable_pow _).mul_prod (gaussianStandard_integrable_pow _)

theorem gaussianPairMode_moment {p : ℕ} (hp : p ≤ 4) (w : Fin p → Fin 3) :
    (∫ x, ∏ j, gaussianPairMode (w j) x ∂gaussianPairMeasure) =
      ∑ a, hybridAtomMass true a * ∏ j, hybridMode true (w j) a := by
  let r := (Finset.univ.filter fun j => w j = 1).card
  let s := (Finset.univ.filter fun j => w j = 2).card
  have hb (i : Fin 3) : (Finset.univ.filter fun j => w j = i).card < 5 := by
    have h := Finset.card_filter_le (s := (Finset.univ : Finset (Fin p))) (fun j => w j = i)
    simp only [Finset.card_univ, Fintype.card_fin] at h
    omega
  calc
    _ = (∫ x : ℝ, x^r ∂gaussianReal 0 1) * (∫ x : ℝ, x^s ∂gaussianReal 0 1) := by
      simp_rw [mode_factor_power]
      exact integral_prod_mul _ _
    _ = (∑ a, quarticGaussWeight a * quarticGaussAtom a ^ r) *
        (∑ a, quarticGaussWeight a * quarticGaussAtom a ^ s) := by
      rw [quarticGaussQuadrature ⟨r, hb 1⟩, quarticGaussQuadrature ⟨s, hb 2⟩]
    _ = _ := by
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      simp only [hybridAtomMass, Bool.true_eq, ite_true, ← gaussianPairMode_at_atoms,
        mode_factor_power]
      dsimp [r, s]
      ring

end Green17
end

-- Green17/CountableInfluenceOrder.lean
section
open scoped BigOperators
namespace Green17.PhaseHaar

noncomputable def influenceWeight (B : ℕ → ℝ) (r : ℕ) : ℝ :=
  (1/2 : ℝ)^(r+1) / (1+B r)

theorem influenceWeight_pos (B : ℕ → ℝ) (hB : ∀ r, 0 ≤ B r) (r : ℕ) :
    0 < influenceWeight B r := by
  have hh : 0 ≤ B r := hB r
  unfold influenceWeight
  positivity

theorem halfWeight_sum (n : ℕ) :
    (∑ r ∈ Finset.range n, (1/2 : ℝ)^(r+1)) = 1-(1/2 : ℝ)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ (1/2 : ℝ) n]
    ring

 
theorem exists_countableInfluenceOrder
    (N : ℕ → ℕ) (I : ∀ i, ℕ → Fin (N i) → ℝ) (B : ℕ → ℝ)
    (hB : ∀ r, 0 ≤ B r) (hI : ∀ i r s, 0 ≤ I i r s)
    (hBudget : ∀ i r, (∑ s, I i r s) ≤ B r) :
    ∃ e : ∀ i, Equiv.Perm (Fin (N i)),
      ∀ i r m (s : Fin (N i)), r < i → m ≤ s.val →
        influenceWeight B r * I i r (e i s) ≤ 1/(m+1 : ℝ) := by
  let W i (s : Fin (N i)) := ∑ r ∈ Finset.range i, influenceWeight B r * I i r s
  have hW i s : 0 ≤ W i s := Finset.sum_nonneg fun r _ =>
    mul_nonneg (influenceWeight_pos B hB r).le (hI i r s)
  have hBW i : (∑ s, W i s) ≤ 1 := by
    unfold W
    rw [Finset.sum_comm]
    have H : (∑ r ∈ Finset.range i, ∑ s, influenceWeight B r * I i r s) ≤
        ∑ r ∈ Finset.range i, (1/2 : ℝ)^(r+1) := by
      apply Finset.sum_le_sum
      intro r _
      rw [← Finset.mul_sum]
      apply (mul_le_mul_of_nonneg_left (hBudget i r) (influenceWeight_pos B hB r).le).trans
      unfold influenceWeight
      have hpos : 0 < 1+B r := by linarith [hB r]
      rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
      have hhalf : 0 ≤ (1/2 : ℝ)^(r+1) := by positivity
      nlinarith [hhalf]
    exact H.trans (by
      rw [halfWeight_sum]
      exact sub_le_self _ (by positivity))
  choose e _ he using fun i => exists_sorted_tailBudget (W i) (hW i)
  refine ⟨e,fun i r m s hr hs => ?_⟩
  have H := Finset.single_le_sum
    (f := fun r => influenceWeight B r * I i r (e i s))
    (fun r _ => mul_nonneg (influenceWeight_pos B hB r).le (hI i r (e i s)))
    (Finset.mem_range.2 hr)
  exact H.trans ((he i m s hs).trans (div_le_div_of_nonneg_right (hBW i) (by positivity)))

end Green17.PhaseHaar
end

-- Green17/RoleHybridFourthMoment.lean
section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace Green17

abbrev RoleHybridSite : Bool → Type
  | false => Fin 3
  | true => ℝ × ℝ

instance roleHybridSiteMeasurable : (b : Bool) → MeasurableSpace (RoleHybridSite b)
  | false => inferInstanceAs (MeasurableSpace (Fin 3))
  | true => inferInstanceAs (MeasurableSpace (ℝ × ℝ))

noncomputable def ternaryRoleMeasure : Measure (Fin 3) :=
  (1/3 : ℝ≥0∞) • Measure.count

instance : IsFiniteMeasure ternaryRoleMeasure :=
  Measure.smul_finite _ (by norm_num)

noncomputable def roleHybridSiteMeasure (b : Bool) : Measure (RoleHybridSite b) :=
  match b with
  | true => gaussianPairMeasure
  | false => ternaryRoleMeasure

instance (b : Bool) : IsFiniteMeasure (roleHybridSiteMeasure b) := by
  cases b
  · change IsFiniteMeasure ternaryRoleMeasure
    infer_instance
  · change IsFiniteMeasure gaussianPairMeasure
    infer_instance

noncomputable def roleHybridSiteMode (b : Bool) (k : Fin 3) :
    RoleHybridSite b → ℝ :=
  match b with
  | true => gaussianPairMode k
  | false => ternaryNoiseScore k

theorem roleHybridSiteMode_integrable {p : ℕ} (b : Bool) (w : Fin p → Fin 3) :
    Integrable (fun x => ∏ j, roleHybridSiteMode b (w j) x) (roleHybridSiteMeasure b) := by
  cases b
  · change Integrable (fun x : Fin 3 => ∏ j, ternaryNoiseScore (w j) x)
      ternaryRoleMeasure
    exact Integrable.of_finite
  · exact gaussianPairMode_integrable w

theorem roleHybridSiteMode_moment {p : ℕ} (hp : p ≤ 4) (b : Bool) (w : Fin p → Fin 3) :
    (∫ x, ∏ j, roleHybridSiteMode b (w j) x ∂roleHybridSiteMeasure b) =
      ∑ a, hybridAtomMass b a * ∏ j, hybridMode b (w j) a := by
  cases b
  · change (∫ x : Fin 3, ∏ j, ternaryNoiseScore (w j) x ∂ternaryRoleMeasure) = _
    have hsing (a : Fin 3) : ternaryRoleMeasure.real {a} = ternaryNoiseWeight a := by
      simp [ternaryRoleMeasure, Measure.real, ternaryNoiseWeight]
    have hi : Integrable (fun x : Fin 3 => ∏ j, ternaryNoiseScore (w j) x) ternaryRoleMeasure :=
      Integrable.of_finite
    rw [integral_fintype hi]
    simp only [hsing, smul_eq_mul]
    have hu : ∑ a : Fin 3, ternaryNoiseWeight a = 1 := by
      norm_num [Fin.sum_univ_three, ternaryNoiseWeight]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    calc
      _ = (ternaryNoiseWeight a * ∏ j, ternaryNoiseScore (w j) a) *
          ∑ b, ternaryNoiseWeight b := by rw [hu, mul_one]
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b _
        simp [hybridAtomMass, hybridMode, hybridModeLeft, hybridModeRight]
        ring
  · exact gaussianPairMode_moment hp w

 
theorem roleHybridMode_fourth {n : ℕ} (b : Fin n → Bool)
    (d : ℕ) (c : (Fin n → Fin 3) → ℝ) (hc : ∀ k, d < varyingDegree k → c k = 0) :
    (∫ x : (i : Fin n) → RoleHybridSite (b i),
      (∑ k, c k * ∏ i, roleHybridSiteMode (b i) (k i) (x i))^4
      ∂Measure.pi (fun i => roleHybridSiteMeasure (b i))) ≤
      ((36:ℝ)^(2*d) * ∑ k, (c k)^2)^2 := by
  rw [productMode_integral_eq_weight_sum (fun i => roleHybridSiteMeasure (b i))
    (fun i => hybridAtomMass (b i)) (fun i => roleHybridSiteMode (b i))
    (fun i => hybridMode (b i)) c
    (fun i => roleHybridSiteMode_integrable (b i)) (fun i => roleHybridSiteMode_moment le_rfl (b i))]
  exact finiteHybrid_quartic b d c hc

 
theorem roleHybridMode_second {n : ℕ} (b : Fin n → Bool)
    (c : (Fin n → Fin 3) → ℝ) :
    (∫ x : (i : Fin n) → RoleHybridSite (b i),
      (∑ k, c k * ∏ i, roleHybridSiteMode (b i) (k i) (x i))^2
      ∂Measure.pi (fun i => roleHybridSiteMeasure (b i))) = ∑ k, (c k)^2 := by
  rw [productMode_integral_eq_weight_sum (fun i => roleHybridSiteMeasure (b i))
    (fun i => hybridAtomMass (b i)) (fun i => roleHybridSiteMode (b i))
    (fun i => hybridMode (b i)) c
    (fun i => roleHybridSiteMode_integrable (b i)) (fun i => roleHybridSiteMode_moment (by decide) (b i))]
  exact varyingModeSum_energy (fun i => hybridAtomMass (b i)) (fun i => hybridMode (b i))
    (fun i => hybridMode_orthogonal (b i)) c

theorem roleHybridMode_integrable_pow {n : ℕ} (b : Fin n → Bool)
    (c : (Fin n → Fin 3) → ℝ) (p : ℕ) :
    Integrable (fun x : (i : Fin n) → RoleHybridSite (b i) =>
      (∑ k, c k * ∏ i, roleHybridSiteMode (b i) (k i) (x i))^p)
      (Measure.pi (fun i => roleHybridSiteMeasure (b i))) := by
  simp_rw [wordMode_power_expand]
  exact integrable_finsetSum _ (fun w _ => (Integrable.fintype_prod_dep
    (fun i => roleHybridSiteMode_integrable (b i) (fun j => w j i))).const_mul _)

end Green17
end
