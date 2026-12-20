import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SieveRectangle
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.PrimePairCorrelations
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.MonotoneSumComparison
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SelectedPrimeOdds
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.ColumnResponseMean
import Mathlib.NumberTheory.Chebyshev
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.PrimeLogMeasure
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Group.Measure
import Conjectures.EmberEdisonNumberTheory.OaiDickmanDecay.JointDickman.Arithmetic.DickmanDistribution
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.UnsmoothingPowerBound
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.TensorCutoff
import Mathlib.Algebra.BigOperators.Intervals

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/RandomRectangleSieve.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Finset

theorem randomized_pair_rectangle_sieve
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) {k : ℕ} (hk : 0 < k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Finset ℕ) (Ω : P → Type) [∀ p, Fintype (Ω p)]
      (μ : ∀ p, Ω p → ℝ) (A : ∀ p : P, Ω p → Finset (ZMod p.val × ZMod p.val))
      (a b c d Z : ℕ), a ≤ b → c ≤ d → 2 ≤ Z →
      (∀ p ∈ P, p.Prime ∧ p ≤ Z ∧ 2 * k ≤ p) →
      (∀ p x, 0 ≤ μ p x) → (∀ p, ∑ x, μ p x = 1) →
      (∀ p x, (A p x).card ≤ k * p.val) →
      (∑ r ∈ Ico a b, ∑ s ∈ Ico c d, ∏ p : P, ∑ x, μ p x *
        (if ((r : ZMod p.val), (s : ZMod p.val)) ∈ A p x then 0 else 1)) ≤
      C * ((b : ℝ) - a) * ((d : ℝ) - c) * (∏ p : P, ∑ x, μ p x *
        (1 - ((A p x).card : ℝ) / (p.val : ℝ) ^ 2)) +
      2 * (((b : ℝ) - a) + ((d : ℝ) - c) + 2 * Z) * (Z + 1 : ℝ) * (Z : ℝ) ^ k := by
  classical
  obtain ⟨C, hC, hbound⟩ := weighted_rectangle_sieve hFord hM hk
  refine ⟨C, hC, ?_⟩
  intro P Ω _ μ A a b c d Z hab hcd hZ hP hμ hμ1 hA
  let R := 2 * (((b : ℝ) - a) + ((d : ℝ) - c) + 2 * Z) * (Z + 1 : ℝ) * (Z : ℝ) ^ k
  let roots (ω : ∀ p, Ω p) (q : ℕ) : Finset (ZMod q × ZMod q) :=
    if hq : q ∈ P then A ⟨q, hq⟩ (ω ⟨q, hq⟩) else ∅
  have hroot (ω : ∀ p, Ω p) (p : P) : roots ω p.val = A p (ω p) := by
    simp [roots, p.property]
  have hprod (ω : ∀ p, Ω p) (r s : ℕ) :
      (∏ p ∈ pairRootEvents P (roots ω) r s, (0 : ℝ)) =
        ∏ p : P, if ((r : ZMod p.val), (s : ZMod p.val)) ∈ A p (ω p) then 0 else 1 := by
    calc
      _ = ∏ p ∈ P, if ((r : ZMod p), (s : ZMod p)) ∈ roots ω p then (0 : ℝ) else 1 := by
        simp only [pairRootEvents, prod_filter]
      _ = ∏ p : P, if ((r : ZMod p.val), (s : ZMod p.val)) ∈ roots ω p.val then (0 : ℝ) else 1 :=
        (P.prod_coe_sort (fun p : ℕ =>
          if ((r : ZMod p), (s : ZMod p)) ∈ roots ω p then (0 : ℝ) else 1)).symm
      _ = _ := by simp_rw [hroot]
  have hpoint (ω : ∀ p, Ω p) :
      (∑ r ∈ Ico a b, ∑ s ∈ Ico c d, ∏ p : P,
        if ((r : ZMod p.val), (s : ZMod p.val)) ∈ A p (ω p) then (0 : ℝ) else 1) ≤
        C * ((b : ℝ) - a) * ((d : ℝ) - c) *
          (∏ p : P, (1 - ((A p (ω p)).card : ℝ) / (p.val : ℝ) ^ 2)) + R := by
    have h := hbound P (roots ω) (fun _ => 0) a b c d Z hab hcd hZ hP
      (fun p hp => by simpa [roots, hp] using hA ⟨p, hp⟩ (ω ⟨p, hp⟩))
      (by intros; norm_num)
    simp_rw [hprod] at h
    simpa only [mul_zero, add_zero,
      ← P.prod_coe_sort (fun p : ℕ => 1 - ((roots ω p).card : ℝ) / (p : ℝ) ^ 2), hroot] using h
  calc
    _ = ∑ ω, finiteProductMass μ ω *
        (∑ r ∈ Ico a b, ∑ s ∈ Ico c d, ∏ p : P,
          if ((r : ZMod p.val), (s : ZMod p.val)) ∈ A p (ω p) then (0 : ℝ) else 1) := by
      symm
      simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro r _
      rw [sum_comm]
      apply sum_congr rfl
      intro s _
      exact (finiteProductMass_product_expectation μ
        (fun p x => if ((r : ZMod p.val), (s : ZMod p.val)) ∈ A p x then 0 else 1))
    _ ≤ ∑ ω, finiteProductMass μ ω *
        (C * ((b : ℝ) - a) * ((d : ℝ) - c) *
          (∏ p : P, (1 - ((A p (ω p)).card : ℝ) / (p.val : ℝ) ^ 2)) + R) := by
      apply sum_le_sum
      intro ω _
      exact mul_le_mul_of_nonneg_left (hpoint ω) (finiteProductMass_nonneg μ hμ ω)
    _ = _ := by
      simp_rw [mul_add, sum_add_distrib]
      have hfirst : (∑ ω, finiteProductMass μ ω *
          (C * ((b : ℝ) - a) * ((d : ℝ) - c) *
            ∏ p : P, (1 - ((A p (ω p)).card : ℝ) / (p.val : ℝ) ^ 2))) =
          C * ((b : ℝ) - a) * ((d : ℝ) - c) * ∏ p : P, ∑ x, μ p x *
            (1 - ((A p x).card : ℝ) / (p.val : ℝ) ^ 2) := by
        rw [← finiteProductMass_product_expectation, mul_sum]
        apply sum_congr rfl
        intro ω _
        ring
      rw [hfirst, ← sum_mul, finiteProductMass_sum μ hμ1, one_mul]
      dsimp [R]
      ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/FormRectangleSieve.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Finset

noncomputable def formSetWeight {k : ℕ} {α : Type*} [DecidableEq α]
    (F : Fin k → Finset α) (θ : Fin k → ℝ) (x : α) : ℝ :=
  ∏ i ∈ univ.filter (fun i => x ∈ F i), θ i


theorem form_rectangle_sieve
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) {k : ℕ} (hk : 0 < k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Finset ℕ)
      (F : ∀ p : P, Fin k → Finset (ZMod p.val × ZMod p.val))
      (θ : P → Fin k → ℝ) (a b c d Z : ℕ), a ≤ b → c ≤ d → 2 ≤ Z →
      (∀ p ∈ P, p.Prime ∧ p ≤ Z ∧ 2 * k ≤ p) →
      (∀ p i, (F p i).card ≤ p.val) → (∀ p i, 0 ≤ θ p i ∧ θ p i ≤ 1) →
      (∑ r ∈ Ico a b, ∑ s ∈ Ico c d, ∏ p : P,
        formSetWeight (F p) (θ p) ((r : ZMod p.val), (s : ZMod p.val))) ≤
      C * ((b : ℝ) - a) * ((d : ℝ) - c) *
        (∏ p : P, (∑ r ∈ range p.val, ∑ s ∈ range p.val,
          formSetWeight (F p) (θ p) ((r : ZMod p.val), (s : ZMod p.val))) / (p.val : ℝ) ^ 2) +
      2 * (((b : ℝ) - a) + ((d : ℝ) - c) + 2 * Z) * (Z + 1 : ℝ) * (Z : ℝ) ^ k := by
  classical
  obtain ⟨C, hC, hbound⟩ := randomized_pair_rectangle_sieve hFord hM hk
  refine ⟨C, hC, ?_⟩
  intro P F θ a b c d Z hab hcd hZ hP hF hθ
  let I : Finset (Fin k) := univ
  let Ω := {S : Finset (Fin k) // S ∈ I.powerset}
  let μ (p : P) (S : Ω) := bernoulliSubsetMass I (fun i => 1 - θ p i) S.val
  let A (p : P) (S : Ω) := S.val.biUnion (F p)
  have hμ (p : P) (S : Ω) : 0 ≤ μ p S :=
    bernoulliSubsetMass_nonneg (mem_powerset.mp S.property) (by
      intro i _
      constructor <;> linarith [(hθ p i).1, (hθ p i).2])
  have hμ1 (p : P) : ∑ S : Ω, μ p S = 1 := by
    rw [I.powerset.sum_coe_sort (fun S => bernoulliSubsetMass I (fun i => 1 - θ p i) S)]
    exact bernoulliSubsetMass_sum I _
  have hA (p : P) (S : Ω) : (A p S).card ≤ k * p.val := by
    calc
      _ ≤ ∑ i ∈ S.val, (F p i).card := card_biUnion_le
      _ ≤ ∑ _i ∈ S.val, p.val := sum_le_sum (fun i _ => hF p i)
      _ = S.val.card * p.val := by simp
      _ ≤ I.card * p.val := Nat.mul_le_mul_right _ (card_le_card (mem_powerset.mp S.property))
      _ = _ := by simp [I]
  have hpoint (p : P) (r s : ℕ) :
      (∑ S : Ω, μ p S * (if ((r : ZMod p.val), (s : ZMod p.val)) ∈ A p S then 0 else 1)) =
        formSetWeight (F p) (θ p) ((r : ZMod p.val), (s : ZMod p.val)) := by
    change (∑ S : Ω, bernoulliSubsetMass I (fun i => 1 - θ p i) S.val *
      (if ((r : ZMod p.val), (s : ZMod p.val)) ∈ S.val.biUnion (F p) then 0 else 1)) = _
    rw [I.powerset.sum_coe_sort (fun S => bernoulliSubsetMass I (fun i => 1 - θ p i) S *
      (if ((r : ZMod p.val), (s : ZMod p.val)) ∈ S.biUnion (F p) then 0 else 1))]
    exact bernoulli_union_survival I (F p) (θ p) _
  have hdensity (p : P) :
      (∑ S : Ω, μ p S * (1 - ((A p S).card : ℝ) / (p.val : ℝ) ^ 2)) =
        (∑ r ∈ range p.val, ∑ s ∈ range p.val,
          formSetWeight (F p) (θ p) ((r : ZMod p.val), (s : ZMod p.val))) / (p.val : ℝ) ^ 2 := by
    let : NeZero p.val := ⟨(hP p.val p.property).1.ne_zero⟩
    have h := bernoulli_union_density
      (show 0 < Fintype.card (ZMod p.val × ZMod p.val) by
        simp only [Fintype.card_prod, ZMod.card]
        exact Nat.mul_pos (hP p.val p.property).1.pos (hP p.val p.property).1.pos) I (F p) (θ p)
    simp only [Fintype.card_prod, ZMod.card, ← pow_two, Nat.cast_pow] at h
    change (∑ S : Ω, bernoulliSubsetMass I (fun i => 1 - θ p i) S.val *
      (1 - ((S.val.biUnion (F p)).card : ℝ) / (p.val : ℝ) ^ 2)) = _
    rw [I.powerset.sum_coe_sort (fun S => bernoulliSubsetMass I (fun i => 1 - θ p i) S *
      (1 - ((S.biUnion (F p)).card : ℝ) / (p.val : ℝ) ^ 2)), h]
    congr 1
    have hres (f : ZMod p.val → ℝ) : (∑ x, f x) = ∑ n ∈ range p.val, f n := by
      exact_mod_cast residue_sum_eq_range (fun x => (f x : ℂ))
    rw [Fintype.sum_prod_type]
    simp_rw [hres]
    rfl
  have h := hbound P (fun _ => Ω) μ A a b c d Z hab hcd hZ hP hμ hμ1 hA
  simpa only [hpoint, hdensity] using h

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/AffineRectangleSieve.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Finset

noncomputable def affineFormWeight {k p : ℕ} (a b c : Fin k → ZMod p)
    (θ : Fin k → ℝ) (r s : ZMod p) : ℝ :=
  ∏ i, if a i * r + b i * s = c i then θ i else 1


theorem affine_rectangle_sieve
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) {k : ℕ} (hk : 0 < k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Finset ℕ)
      (a b c : ∀ p : P, Fin k → ZMod p.val) (θ : P → Fin k → ℝ)
      (u v w x Z : ℕ), u ≤ v → w ≤ x → 2 ≤ Z →
      (∀ p ∈ P, p.Prime ∧ p ≤ Z ∧ 2 * k ≤ p) →
      (∀ p i, a p i ≠ 0 ∨ b p i ≠ 0) →
      (∀ p i, 0 ≤ θ p i ∧ θ p i ≤ 1) →
      (∑ r ∈ Ico u v, ∑ s ∈ Ico w x, ∏ p : P,
        affineFormWeight (a p) (b p) (c p) (θ p) (r : ZMod p.val) (s : ZMod p.val)) ≤
      C * ((v : ℝ) - u) * ((x : ℝ) - w) *
        (∏ p : P, (∑ r ∈ range p.val, ∑ s ∈ range p.val,
          affineFormWeight (a p) (b p) (c p) (θ p)
            (r : ZMod p.val) (s : ZMod p.val)) / (p.val : ℝ) ^ 2) +
      2 * (((v : ℝ) - u) + ((x : ℝ) - w) + 2 * Z) * (Z + 1 : ℝ) * (Z : ℝ) ^ k := by
  obtain ⟨C, hC, hbound⟩ := form_rectangle_sieve hFord hM hk
  refine ⟨C, hC, ?_⟩
  intro P a b c θ u v w x Z huv hwx hZ hP hproper hθ
  classical
  let : ∀ p : P, NeZero p.val := fun p => ⟨(hP p.val p.property).1.ne_zero⟩
  let F := fun (p : P) (i : Fin k) => affineResidueLine (a p i) (b p i) (c p i)
  have hF (p : P) (i : Fin k) : (F p i).card ≤ p.val :=
    affineResidueLine_card_le (hP p.val p.property).1 _ _ _ (hproper p i)
  have heq (p : P) (r s : ZMod p.val) :
      formSetWeight (F p) (θ p) (r, s) = affineFormWeight (a p) (b p) (c p) (θ p) r s := by
    simp [formSetWeight, F, affineResidueLine, prod_filter, affineFormWeight]
  simpa only [heq] using hbound P F θ u v w x Z huv hwx hZ hP hF hθ

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/PrimeLogHarmonic.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset

lemma sum_primesLE_shifted {R : Type*} [AddCommMonoid R] (F : ℕ → R) (N : ℕ) :
    (∑ p ∈ Nat.primesLE N, F p) = ∑ i ∈ range N, if (i+1).Prime then F (i+1) else 0 := by
  have hs : Nat.primesLE N = (Icc 1 N).filter Nat.Prime := by
    ext p
    simp only [Nat.mem_primesLE,mem_filter,mem_Icc]
    constructor
    · rintro ⟨hpN,hp⟩
      exact ⟨⟨hp.one_le,hpN⟩,hp⟩
    · rintro ⟨⟨hp1,hpN⟩,hp⟩
      exact ⟨hpN,hp⟩
  rw [hs,sum_filter]
  have hi : Icc 1 N = Ico 1 (N+1) := by
    ext i
    simp only [mem_Icc,mem_Ico]
    omega
  rw [hi]
  symm
  simpa only [Nat.zero_add,Nat.Ico_zero_eq_range] using
    sum_Ico_add' (fun n => if n.Prime then F n else 0) 0 N 1

theorem prime_log_reciprocal_sum_le (N : ℕ) :
    (∑ p ∈ Nat.primesLE N, Real.log p/(p:ℝ)) ≤ Real.log 4*(1+Real.log N) := by
  let f := fun i : ℕ => if (i+1).Prime then Real.log ((i+1:ℕ):ℝ) else 0
  let w := fun i : ℕ => 1/((i+1:ℕ):ℝ)
  have hprefix (k : ℕ) (hk : k ≤ N) :
      (∑ i ∈ range k, f i) ≤ ∑ _i ∈ range k, Real.log 4 := by
    have he : (∑ i ∈ range k, f i) = Chebyshev.theta k := by
      rw [Chebyshev.theta_eq_sum_primesLE_log]
      exact (sum_primesLE_shifted (fun n => Real.log n) k).symm
    rw [he]
    simpa [mul_comm] using Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg k)
  have hw (i : ℕ) : 0 ≤ w i := by dsimp [w]; positivity
  have hanti : Antitone w := by
    intro i j hij
    dsimp [w]
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.add_le_add_right hij 1
  have hcompare := antitone_weighted_sum_le f (fun _ => Real.log 4) w N hw hanti hprefix
  have hleft : (∑ p ∈ Nat.primesLE N, Real.log p/(p:ℝ)) = ∑ i ∈ range N, w i*f i := by
    rw [sum_primesLE_shifted]
    apply sum_congr rfl
    intro i hi
    dsimp [w,f]
    split_ifs <;> ring
  have hrecip : (∑ i ∈ range N, w i) ≤ 1+Real.log N := by
    have he : (∑ i ∈ range N, w i) = ∑ r ∈ Ioc 0 N, 1/(r:ℝ) := by
      have hi : Ioc 0 N = Ico 1 (N+1) := by
        ext r
        simp only [mem_Ioc,mem_Ico]
        omega
      rw [hi]
      simpa only [w,Nat.zero_add,Nat.Ico_zero_eq_range] using
        sum_Ico_add' (fun n : ℕ => 1/(n:ℝ)) 0 N 1
    rw [he]
    exact reciprocal_initial_sum N
  rw [hleft]
  apply hcompare.trans
  have hr : (∑ i ∈ range N, w i*Real.log 4) = Real.log 4*∑ i ∈ range N, w i := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    ring
  rw [hr]
  exact mul_le_mul_of_nonneg_left hrecip (Real.log_nonneg (by norm_num))

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/PrimeMeasureSupport.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter MeasureTheory
open scoped Topology NNReal ENNReal

theorem primeLogMeasure_support (c : ℝ) {x : ℝ} (hx : 1 < x) :
    primeLogMeasure c x (Set.Ioc c 1)ᶜ = 0 := by
  apply NNReal.coe_injective
  rw [primeLogMeasure_apply, NNReal.coe_zero]
  apply sum_eq_zero
  intro p hp
  obtain ⟨hpm,hpc⟩ := mem_filter.mp hp
  obtain ⟨hpN,hp⟩ := Nat.mem_primesLE.mp hpm
  have hpx : (p : ℝ) ≤ x := (Nat.le_floor_iff (by linarith : 0 ≤ x)).mp hpN
  have hloc := (logPrimeLocation_mem_Ioc hx hp.pos c 1).mpr
    (show x^c < p ∧ (p : ℝ) ≤ x^1 by simpa using And.intro hpc hpx)
  exact ite_eq_right (by simpa only [Set.mem_compl_iff, not_not] using hloc)

theorem finiteMeasure_inter_of_support (μ : FiniteMeasure ℝ) {s : Set ℝ}
    (hμ : μ sᶜ = 0) {t : Set ℝ} (ht : MeasurableSet t) : μ (t ∩ s) = μ t := by
  have hnull : (μ : Measure ℝ) sᶜ = 0 := (μ.null_iff_toMeasure_null _).mp hμ
  have hr : (μ : Measure ℝ).restrict s = μ := by
    apply Measure.restrict_eq_self_of_ae_mem
    rw [ae_iff]
    convert hnull using 1
  apply (ENNReal.coe_inj).mp
  simp only [FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  rw [← Measure.restrict_apply ht, hr]

theorem finiteMeasure_Ioc_clip (μ : FiniteMeasure ℝ) {c : ℝ}
    (hμ : μ (Set.Ioc c 1)ᶜ = 0) (a b : ℝ) :
    μ (Set.Ioc a b) = μ (Set.Ioc (max a c) (min b 1)) := by
  rw [← Set.Ioc_inter_Ioc]
  exact (finiteMeasure_inter_of_support μ hμ measurableSet_Ioc).symm

theorem primeLogMeasure_mass (c x : ℝ) :
    ((primeLogMeasure c x).mass : ℝ) = ∑ p ∈ largePrimeSet x (x^c), 1/(p : ℝ) := by
  rw [FiniteMeasure.mass, primeLogMeasure_apply]
  simp

theorem logarithmicPrimeMeasure_support {c : ℝ} (hc : 0 < c) :
    logarithmicPrimeMeasure c (Set.Ioc c 1)ᶜ = 0 := by
  rw [logarithmicPrimeMeasure,
    FiniteMeasure.map_apply _ Real.measurable_exp measurableSet_Ioc.compl,
    logIntervalVolume, FiniteMeasure.mk_apply,
    Measure.restrict_apply (Real.measurable_exp measurableSet_Ioc.compl)]
  have he : (Real.exp ⁻¹' (Set.Ioc c 1)ᶜ) ∩ Set.Ioc (Real.log c) 0 = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro t ⟨ht,htc,ht0⟩
    apply ht
    change c < Real.exp t ∧ Real.exp t ≤ 1
    exact ⟨(Real.log_lt_iff_lt_exp hc).mp htc, by simpa using Real.exp_le_exp.mpr ht0⟩
  rw [he]
  simp

theorem logarithmicPrimeMeasure_mass {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    ((logarithmicPrimeMeasure c).mass : ℝ) = -Real.log c := by
  have he := finiteMeasure_inter_of_support (logarithmicPrimeMeasure c)
    (logarithmicPrimeMeasure_support hc) MeasurableSet.univ
  simp only [Set.univ_inter] at he
  rw [FiniteMeasure.mass, ← he,
    logarithmicPrimeMeasure_Ioc hc le_rfl hc1 le_rfl, Real.log_one, zero_sub]

theorem primeLogMeasure_mass_tendsto {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    Tendsto (fun x => ((primeLogMeasure c x).mass : ℝ)) atTop
      (𝓝 ((logarithmicPrimeMeasure c).mass : ℝ)) := by
  rw [logarithmicPrimeMeasure_mass hc hc1]
  apply (largePrimeSet_reciprocal_tendsto primeReciprocalMertensInput hc hc1).congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  exact (primeLogMeasure_mass c x).symm

theorem primeLogMeasure_all_intervals_tendsto {c : ℝ} (hc : 0 < c)
    (a b : ℝ) :
    Tendsto (fun x => ((primeLogMeasure c x) (Set.Ioc a b) : ℝ)) atTop
      (𝓝 ((logarithmicPrimeMeasure c) (Set.Ioc a b) : ℝ)) := by
  have he : (fun x => ((primeLogMeasure c x) (Set.Ioc a b) : ℝ)) =ᶠ[atTop]
      (fun x => ((primeLogMeasure c x) (Set.Ioc (max a c) (min b 1)) : ℝ)) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact congrArg ((↑) : ℝ≥0 → ℝ)
      (finiteMeasure_Ioc_clip _ (primeLogMeasure_support c hx) a b)
  rw [finiteMeasure_Ioc_clip _ (logarithmicPrimeMeasure_support hc) a b]
  by_cases hab : max a c ≤ min b 1
  · rw [logarithmicPrimeMeasure_Ioc hc (le_max_right _ _) hab (min_le_right _ _)]
    exact (primeLogMeasure_interval_tendsto (hc.trans_le (le_max_right _ _))
      (le_max_right _ _) hab (min_le_right _ _)).congr' he.symm
  · have hempty : Set.Ioc (max a c) (min b 1) = ∅ := Set.Ioc_eq_empty_of_le (le_of_not_ge hab)
    have ht : Tendsto (fun x => ((primeLogMeasure c x) (Set.Ioc (max a c) (min b 1)) : ℝ))
        atTop (𝓝 ((logarithmicPrimeMeasure c) (Set.Ioc (max a c) (min b 1)) : ℝ)) := by
      simp only [hempty, FiniteMeasure.coeFn_def, measure_empty, ENNReal.toNNReal_zero, NNReal.coe_zero]
      exact tendsto_const_nhds
    exact ht.congr' he.symm

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/PrimeMeasureWeak.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Filter MeasureTheory
open scoped Topology NNReal ENNReal

theorem finiteMeasure_tendsto_of_Ioc {μ : ℝ → FiniteMeasure ℝ} {ν : FiniteMeasure ℝ}
    (hν : ν ≠ 0)
    (hm : Tendsto (fun x => (μ x).mass) atTop (𝓝 ν.mass))
    (hi : ∀ a b : ℝ, Tendsto (fun x => μ x (Set.Ioc a b)) atTop (𝓝 (ν (Set.Ioc a b)))) :
    Tendsto μ atTop (𝓝 ν) := by
  have hm0 : ν.mass ≠ 0 := ν.mass_nonzero_iff.mpr hν
  have hnz : ∀ᶠ x in atTop, μ x ≠ 0 := by
    filter_upwards [hm.eventually (eventually_ne_nhds hm0)] with x hx
    exact (μ x).mass_nonzero_iff.mp hx
  have hn : Tendsto (fun x => (μ x).normalize) atTop (𝓝 ν.normalize) := by
    apply (isPiSystem_Ioc (id : ℝ → ℝ) (id : ℝ → ℝ)).tendsto_probabilityMeasure_of_tendsto_of_mem
    · rintro s ⟨a,b,hab,rfl⟩
      exact measurableSet_Ioc
    · intro u hu x hx
      obtain ⟨a,b,hx',hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hu.mem_nhds hx)
      let b' := (x+b)/2
      have hxb : x < b' := by dsimp [b']; linarith [hx'.2]
      have hbb : b' < b := by dsimp [b']; linarith [hx'.2]
      refine ⟨Set.Ioc a b', ⟨a,b',hx'.1.trans hxb,rfl⟩, Ioc_mem_nhds hx'.1 hxb, ?_⟩
      intro y hy
      exact hsub ⟨hy.1,hy.2.trans_lt hbb⟩
    · rintro s ⟨a,b,hab,rfl⟩
      have ht := (hm.inv₀ hm0).mul (hi a b)
      rw [← ν.normalize_eq_of_nonzero hν] at ht
      apply ht.congr'
      filter_upwards [hnz] with x hx
      exact ((μ x).normalize_eq_of_nonzero hx _).symm
  exact (FiniteMeasure.tendsto_normalize_iff_tendsto hν).mp ⟨hn,hm⟩

theorem primeLogMeasure_tendsto {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    Tendsto (primeLogMeasure c) atTop (𝓝 (logarithmicPrimeMeasure c)) := by
  have hm0 : (logarithmicPrimeMeasure c).mass ≠ 0 := by
    intro h
    have hz := congrArg ((↑) : ℝ≥0 → ℝ) h
    rw [logarithmicPrimeMeasure_mass hc hc1.le, NNReal.coe_zero] at hz
    have : Real.log c < 0 := Real.log_neg hc hc1
    linarith
  apply finiteMeasure_tendsto_of_Ioc ((logarithmicPrimeMeasure c).mass_nonzero_iff.mp hm0)
  · exact NNReal.tendsto_coe.mp (primeLogMeasure_mass_tendsto hc hc1.le)
  · intro a b
    exact NNReal.tendsto_coe.mp (primeLogMeasure_all_intervals_tendsto hc a b)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/PrimeProductMeasure.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter MeasureTheory
open scoped Topology NNReal ENNReal

theorem finiteMeasure_pi_mass_normalize {ι : Type*} [Fintype ι]
    (μ : ι → FiniteMeasure ℝ) :
    FiniteMeasure.pi μ = (∏ i, (μ i).mass) •
      (ProbabilityMeasure.pi (fun i => (μ i).normalize)).toFiniteMeasure := by
  apply FiniteMeasure.toMeasure_injective
  apply Measure.pi_eq
  intro s hs
  have he : (∏ i, (μ i).mass) * (∏ i, (μ i).normalize (s i)) = ∏ i, μ i (s i) := by
    rw [← prod_mul_distrib]
    exact prod_congr rfl (fun i _ => ((μ i).self_eq_mass_mul_normalize (s i)).symm)
  simp only [FiniteMeasure.toMeasure_smul, ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
    ProbabilityMeasure.toMeasure_pi, Measure.coe_nnreal_smul_apply, Measure.pi_pi,
    ← FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
    ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  exact_mod_cast he

theorem primeLogProduct_tendsto {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (h : ℕ) :
    Tendsto (fun x => FiniteMeasure.pi (fun _ : Fin h => primeLogMeasure c x)) atTop
      (𝓝 (FiniteMeasure.pi (fun _ : Fin h => logarithmicPrimeMeasure c))) := by
  have ht := primeLogMeasure_tendsto hc hc1
  have hm0 : logarithmicPrimeMeasure c ≠ 0 := by
    intro hz
    have hm := logarithmicPrimeMeasure_mass hc hc1.le
    rw [hz, FiniteMeasure.zero_mass, NNReal.coe_zero] at hm
    linarith [Real.log_neg hc hc1]
  have hn := FiniteMeasure.tendsto_normalize_of_tendsto ht hm0
  have hp : Tendsto (fun x => ProbabilityMeasure.pi (fun _ : Fin h => (primeLogMeasure c x).normalize))
      atTop (𝓝 (ProbabilityMeasure.pi (fun _ : Fin h => (logarithmicPrimeMeasure c).normalize))) :=
    ProbabilityMeasure.continuous_pi.continuousAt.tendsto.comp (tendsto_pi_nhds.mpr (fun _ => hn))
  have hm := tendsto_finsetProd (univ : Finset (Fin h)) (fun _ _ => ht.mass)
  have hh := hm.smul (ProbabilityMeasure.toFiniteMeasure_continuous.continuousAt.tendsto.comp hp)
  simpa only [Function.comp_apply, ← finiteMeasure_pi_mass_normalize] using hh

theorem finiteMeasure_set_tendsto {Ω ι : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
    [OpensMeasurableSpace Ω] [HasOuterApproxClosed Ω] [Nonempty Ω]
    {F : Filter ι} {μ : ι → FiniteMeasure Ω} {ν : FiniteMeasure Ω}
    (hμ : Tendsto μ F (𝓝 ν)) (hν : ν ≠ 0) {s : Set Ω}
    (hs : ν (frontier s) = 0) : Tendsto (fun x => μ x s) F (𝓝 (ν s)) := by
  have hs' : ν.normalize (frontier s) = 0 := by
    rw [ν.normalize_eq_of_nonzero hν, hs, mul_zero]
  have ht := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto
    (FiniteMeasure.tendsto_normalize_of_tendsto hμ hν) hs'
  have hh := hμ.mass.mul ht
  simpa only [← FiniteMeasure.self_eq_mass_mul_normalize] using hh

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/PrimeProductBoundary.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter MeasureTheory
open scoped Topology NNReal ENNReal

instance logarithmicPrimeMeasure_nullSingletons (c : ℝ) :
    NullSingletonClass (logarithmicPrimeMeasure c : Measure ℝ) := by
  constructor
  intro t
  change (Measure.map Real.exp (volume.restrict (Set.Ioc (Real.log c) 0))) {t} = 0
  rw [Measure.map_apply Real.measurable_exp (measurableSet_singleton t),
    Measure.restrict_apply (Real.measurable_exp (measurableSet_singleton t))]
  apply measure_mono_null (t := {Real.log t}) _ (measure_singleton _)
  rintro y ⟨hy,_⟩
  have he : Real.exp y = t := hy
  simpa only [Real.log_exp, Set.mem_singleton_iff] using (congrArg Real.log he)

theorem pi_sum_level_null (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ]
    (n : ℕ) (a : ℝ) :
    (Measure.pi (fun _ : Fin (n+1) => μ)) {t | ∑ i, t i = a} = 0 := by
  let E : Set (ℝ × (Fin n → ℝ)) := {t | t.1 + ∑ i, t.2 i = a}
  have hE : MeasurableSet E := by
    apply isClosed_eq _ continuous_const |>.measurableSet
    have hsum : Continuous (fun t : ℝ × (Fin n → ℝ) => ∑ i : Fin n, t.2 i) :=
      continuous_finsetSum Finset.univ (fun (i : Fin n) _ => (continuous_apply i).comp continuous_snd)
    exact continuous_fst.add hsum
  have he : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0) ⁻¹' E =
      {t | ∑ i, t i = a} := by
    ext t
    change t 0 + ∑ i : Fin n, t ((0 : Fin (n+1)).succAbove i) = a ↔ ∑ i, t i = a
    rw [Fin.sum_univ_succAbove t 0]
  rw [← he, (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0).measure_preimage hE.nullMeasurableSet,
    Measure.prod_apply_symm hE]
  have hf : ∀ t : Fin n → ℝ, (fun x : ℝ => (x,t)) ⁻¹' E = {a - ∑ i, t i} := by
    intro t
    ext x
    change x + ∑ i, t i = a ↔ x = a - ∑ i, t i
    constructor <;> intro h <;> linarith
  simp only [hf, measure_singleton, lintegral_zero]

theorem pi_sum_sublevel_null_frontier (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ]
    (n : ℕ) (a : ℝ) :
    (Measure.pi (fun _ : Fin (n+1) => μ)) (frontier {t | ∑ i, t i ≤ a}) = 0 := by
  have hcont : Continuous (fun t : Fin (n+1) → ℝ => ∑ i, t i) :=
    continuous_finsetSum _ (fun i _ => continuous_apply i)
  apply measure_mono_null (t := {t | ∑ i, t i = a}) _ (pi_sum_level_null μ n a)
  intro t ht
  have hh := hcont.frontier_preimage_subset (Set.Iic a) ht
  change ∑ i, t i = a
  simpa only [frontier_Iic, Set.mem_preimage, Set.mem_singleton_iff] using hh

theorem primeLogProduct_sublevel_tendsto {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (n : ℕ) (a : ℝ) :
    Tendsto (fun x => ((FiniteMeasure.pi (fun _ : Fin (n+1) => primeLogMeasure c x))
      {t | ∑ i, t i ≤ a} : ℝ)) atTop
      (𝓝 ((FiniteMeasure.pi (fun _ : Fin (n+1) => logarithmicPrimeMeasure c))
        {t | ∑ i, t i ≤ a} : ℝ)) := by
  have hmass : (logarithmicPrimeMeasure c).mass ≠ 0 := by
    intro h
    have he := congrArg ((↑) : ℝ≥0 → ℝ) h
    rw [logarithmicPrimeMeasure_mass hc hc1.le, NNReal.coe_zero] at he
    linarith [Real.log_neg hc hc1]
  have hp : (FiniteMeasure.pi (fun _ : Fin (n+1) => logarithmicPrimeMeasure c)) ≠ 0 := by
    apply (FiniteMeasure.mass_nonzero_iff _).mp
    rw [FiniteMeasure.mass_pi]
    exact prod_ne_zero_iff.mpr (fun _ _ => hmass)
  apply NNReal.tendsto_coe.mpr
  apply finiteMeasure_set_tendsto (primeLogProduct_tendsto hc hc1 (n+1)) hp
  apply (FiniteMeasure.null_iff_toMeasure_null _ _).mpr
  exact pi_sum_sublevel_null_frontier _ n a

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/PrimeBoxBoundary.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter MeasureTheory
open scoped Topology NNReal ENNReal

theorem null_frontier_finset_inter {Ω ι : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    (μ : Measure Ω) (s : Finset ι) (E : ι → Set Ω)
    (hE : ∀ i ∈ s, μ (frontier (E i)) = 0) :
    μ (frontier (⋂ i ∈ s, E i)) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [mem_insert, forall_eq_or_imp] at hE
    rw [show (⋂ j ∈ insert i s, E j) = E i ∩ ⋂ j ∈ s, E j by ext x; simp]
    exact null_frontier_inter hE.1 (ih hE.2)

theorem pi_box_null_frontier (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ]
    (h : ℕ) (a b : Fin h → ℝ) :
    (Measure.pi (fun _ : Fin h => μ))
      (frontier (Set.pi Set.univ (fun i => Set.Ioc (a i) (b i)))) = 0 := by
  have hsingle (i : Fin h) : μ (frontier (Set.Ioc (a i) (b i))) = 0 := by
    by_cases hab : a i < b i
    · rw [frontier_Ioc hab]
      exact Set.Countable.measure_zero (Set.Finite.countable (Set.toFinite ({a i, b i} : Set ℝ))) μ
    · rw [Set.Ioc_eq_empty_of_le (le_of_not_gt hab)]
      simp
  have hi (i : Fin h) : (Measure.pi (fun _ : Fin h => μ))
      (frontier ((fun t : Fin h → ℝ => t i) ⁻¹' Set.Ioc (a i) (b i))) = 0 := by
    apply measure_mono_null ((continuous_apply i).frontier_preimage_subset _) _
    exact Measure.pi_eval_preimage_null _ (hsingle i)
  have he : Set.pi Set.univ (fun i => Set.Ioc (a i) (b i)) =
      ⋂ i ∈ (univ : Finset (Fin h)), (fun t : Fin h → ℝ => t i) ⁻¹' Set.Ioc (a i) (b i) := by
    ext t
    simp only [Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_iInter, mem_univ,
      Set.mem_preimage]
  rw [he]
  exact null_frontier_finset_inter _ _ _ (fun i _ => hi i)

noncomputable def primeBoxCutoff (h : ℕ) (a b : Fin h → ℝ) (u : ℝ) : Set (Fin h → ℝ) :=
  Set.pi Set.univ (fun i => Set.Ioc (a i) (b i)) ∩ {t | ∑ i, t i ≤ u}

theorem primeBoxCutoff_null_frontier (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ]
    (n : ℕ) (a b : Fin (n+1) → ℝ) (u : ℝ) :
    (Measure.pi (fun _ : Fin (n+1) => μ)) (frontier (primeBoxCutoff (n+1) a b u)) = 0 :=
  null_frontier_inter (pi_box_null_frontier μ (n+1) a b) (pi_sum_sublevel_null_frontier μ n u)

theorem primeLogProduct_box_tendsto {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (n : ℕ) (a b : Fin (n+1) → ℝ) (u : ℝ) :
    Tendsto (fun x => ((FiniteMeasure.pi (fun _ : Fin (n+1) => primeLogMeasure c x))
      (primeBoxCutoff (n+1) a b u) : ℝ)) atTop
      (𝓝 ((FiniteMeasure.pi (fun _ : Fin (n+1) => logarithmicPrimeMeasure c))
        (primeBoxCutoff (n+1) a b u) : ℝ)) := by
  have hm0 : (logarithmicPrimeMeasure c).mass ≠ 0 := by
    intro h
    have he := congrArg ((↑) : ℝ≥0 → ℝ) h
    rw [logarithmicPrimeMeasure_mass hc hc1.le, NNReal.coe_zero] at he
    linarith [Real.log_neg hc hc1]
  have hne : (FiniteMeasure.pi (fun _ : Fin (n+1) => logarithmicPrimeMeasure c)) ≠ 0 := by
    apply (FiniteMeasure.mass_nonzero_iff _).mp
    rw [FiniteMeasure.mass_pi]
    exact prod_ne_zero_iff.mpr (fun _ _ => hm0)
  apply NNReal.tendsto_coe.mpr
  apply finiteMeasure_set_tendsto (primeLogProduct_tendsto hc hc1 (n+1)) hne
  apply (FiniteMeasure.null_iff_toMeasure_null _ _).mpr
  exact primeBoxCutoff_null_frontier _ n a b u

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/PrimeTupleDiagonals.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter MeasureTheory
open scoped Topology NNReal ENNReal

theorem pi_coordinate_diagonal_null (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ]
    {n : ℕ} (i j : Fin (n+1)) (hij : i ≠ j) :
    (Measure.pi (fun _ : Fin (n+1) => μ)) {t | t i = t j} = 0 := by
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hij.symm
  let E : Set (ℝ × (Fin n → ℝ)) := {t | t.1 = t.2 k}
  have hE : MeasurableSet E := by
    have h1 : Continuous (fun t : ℝ × (Fin n → ℝ) => t.1) := continuous_fst
    have h2 : Continuous (fun t : ℝ × (Fin n → ℝ) => t.2 k) :=
      (continuous_apply k).comp continuous_snd
    exact (isClosed_eq h1 h2).measurableSet
  have he : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i) ⁻¹' E =
      {t | t i = t (i.succAbove k)} := by
    ext t
    rfl
  rw [← he, (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) i).measure_preimage hE.nullMeasurableSet,
    Measure.prod_apply_symm hE]
  have hf (t : Fin n → ℝ) : (fun x : ℝ => (x,t)) ⁻¹' E = {t k} := rfl
  simp only [hf, measure_singleton, lintegral_zero]

noncomputable def tupleDiagonal (n : ℕ) : Set (Fin n → ℝ) :=
  {t | ¬Function.Injective t}

theorem tupleDiagonal_eq_union (n : ℕ) :
    tupleDiagonal n = ⋃ i : Fin n, ⋃ j : Fin n,
      if i = j then ∅ else {t | t i = t j} := by
  classical
  ext t
  simp only [tupleDiagonal, Set.mem_ofPred_eq, Set.mem_iUnion]
  constructor
  · intro ht
    obtain ⟨i,j,hij,hne⟩ := Function.not_injective_iff.mp ht
    exact ⟨i,j,by simp [hne,hij]⟩
  · rintro ⟨i,j,ht⟩
    by_cases hij : i = j
    · simp [hij] at ht
    · simp only [hij, ite_false, Set.mem_ofPred_eq] at ht
      exact fun hinj => hij (hinj ht)

theorem tupleDiagonal_isClosed (n : ℕ) : IsClosed (tupleDiagonal n) := by
  classical
  rw [tupleDiagonal_eq_union]
  apply isClosed_iUnion_of_finite
  intro i
  apply isClosed_iUnion_of_finite
  intro j
  split_ifs
  · exact isClosed_empty
  · exact isClosed_eq (continuous_apply i) (continuous_apply j)

theorem pi_tupleDiagonal_null (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ]
    (n : ℕ) : (Measure.pi (fun _ : Fin (n+1) => μ)) (tupleDiagonal (n+1)) = 0 := by
  classical
  rw [tupleDiagonal_eq_union]
  apply measure_iUnion_null
  intro i
  apply measure_iUnion_null
  intro j
  split_ifs with hij
  · exact measure_empty
  · exact pi_coordinate_diagonal_null μ i j hij

theorem primeLogProduct_diagonal_tendsto_zero {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (n : ℕ) :
    Tendsto (fun x => ((FiniteMeasure.pi (fun _ : Fin (n+1) => primeLogMeasure c x))
      (tupleDiagonal (n+1)) : ℝ)) atTop (𝓝 0) := by
  have hm0 : (logarithmicPrimeMeasure c).mass ≠ 0 := by
    intro h
    have he := congrArg ((↑) : ℝ≥0 → ℝ) h
    rw [logarithmicPrimeMeasure_mass hc hc1.le, NNReal.coe_zero] at he
    linarith [Real.log_neg hc hc1]
  have hne : (FiniteMeasure.pi (fun _ : Fin (n+1) => logarithmicPrimeMeasure c)) ≠ 0 := by
    apply (FiniteMeasure.mass_nonzero_iff _).mp
    rw [FiniteMeasure.mass_pi]
    exact prod_ne_zero_iff.mpr (fun _ _ => hm0)
  have hnull : (FiniteMeasure.pi (fun _ : Fin (n+1) => logarithmicPrimeMeasure c))
      (tupleDiagonal (n+1)) = 0 := by
    apply (FiniteMeasure.null_iff_toMeasure_null _ _).mpr
    exact pi_tupleDiagonal_null _ n
  have hfront : (FiniteMeasure.pi (fun _ : Fin (n+1) => logarithmicPrimeMeasure c))
      (frontier (tupleDiagonal (n+1))) = 0 := by
    apply le_antisymm _ bot_le
    exact (FiniteMeasure.apply_mono _ (frontier_subset_iff_isClosed.mpr (tupleDiagonal_isClosed _))).trans_eq hnull
  have ht := NNReal.tendsto_coe.mpr (finiteMeasure_set_tendsto
    (primeLogProduct_tendsto hc hc1 (n+1)) hne hfront)
  simpa only [hnull,NNReal.coe_zero] using ht

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/LogarithmicMeasureCalculus.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open MeasureTheory Set

 theorem logarithmicPrimeMeasure_restrict_Ioi {c s : ℝ}
    (hc : 0 < c) (hcs : c ≤ s) :
    (logarithmicPrimeMeasure c : Measure ℝ).restrict (Ioi s) =
      (logarithmicPrimeMeasure s : Measure ℝ) := by
  have hs : 0 < s := hc.trans_le hcs
  change (Measure.map Real.exp (volume.restrict (Ioc (Real.log c) 0))).restrict (Ioi s) =
    Measure.map Real.exp (volume.restrict (Ioc (Real.log s) 0))
  rw [Measure.restrict_map Real.measurable_exp measurableSet_Ioi, Measure.restrict_restrict]
  · congr 2
    ext t
    simp only [mem_inter_iff, mem_preimage, mem_Ioi, mem_Ioc, ← Real.log_lt_iff_lt_exp hs]
    constructor
    · rintro ⟨hst, hct, ht⟩
      exact ⟨hst, ht⟩
    · rintro ⟨hst, ht⟩
      exact ⟨hst, (Real.log_le_log hc hcs).trans_lt hst, ht⟩
  · exact Real.measurable_exp measurableSet_Ioi

 theorem logarithmicPrimeMeasure_integral {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (f : ℝ → ℝ) :
    (∫ t, f t ∂(logarithmicPrimeMeasure c : Measure ℝ)) = ∫ t in c..1, f t / t := by
  change (∫ t, f t ∂Measure.map Real.exp (volume.restrict (Ioc (Real.log c) 0))) = _
  rw [Real.isOpenEmbedding_exp.measurableEmbedding.integral_map]
  rw [intervalIntegral.integral_of_le hc1]
  have hj := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc
    (fun t (_ : t ∈ Ioc (Real.log c) 0) => (Real.hasDerivAt_exp t).hasDerivWithinAt)
    Real.exp_injective.injOn (fun t => f t / t)
  rw [Real.image_exp_Ioc, Real.exp_log hc, Real.exp_zero] at hj
  rw [hj]
  apply integral_congr_ae
  filter_upwards [] with t
  simp only [abs_of_pos (Real.exp_pos t), smul_eq_mul]
  field_simp

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/LogarithmicMeasureScaling.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open MeasureTheory Set

 theorem logarithmicPrimeMeasure_restrict_Iic {c u : ℝ}
    (hu : 0 < u) (hu1 : u ≤ 1) :
    (logarithmicPrimeMeasure c : Measure ℝ).restrict (Iic u) =
      Measure.map Real.exp (volume.restrict (Ioc (Real.log c) (Real.log u))) := by
  change (Measure.map Real.exp (volume.restrict (Ioc (Real.log c) 0))).restrict (Iic u) = _
  rw [Measure.restrict_map Real.measurable_exp measurableSet_Iic, Measure.restrict_restrict]
  · congr 2
    ext t
    simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioc, ← Real.le_log_iff_exp_le hu]
    constructor
    · rintro ⟨htu, hct, _⟩
      exact ⟨hct, htu⟩
    · rintro ⟨hct, htu⟩
      exact ⟨htu, hct, htu.trans (Real.log_nonpos hu.le hu1)⟩
  · exact Real.measurable_exp measurableSet_Iic

 theorem logarithmicPrimeMeasure_scale {c u : ℝ}
    (hc : 0 < c) (hu : 0 < u) (hu1 : u ≤ 1) :
    Measure.map (fun t : ℝ => t/u)
      ((logarithmicPrimeMeasure c : Measure ℝ).restrict (Iic u)) =
        (logarithmicPrimeMeasure (c/u) : Measure ℝ) := by
  rw [logarithmicPrimeMeasure_restrict_Iic hu hu1,
    Measure.map_map (by fun_prop : Measurable (fun t : ℝ => t/u)) Real.measurable_exp]
  have hp : (fun t : ℝ => t-Real.log u) ⁻¹' Ioc (Real.log (c/u)) 0 =
      Ioc (Real.log c) (Real.log u) := by
    ext t
    simp only [mem_preimage, mem_Ioc, Real.log_div hc.ne' hu.ne']
    constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith
  have hm := (measurePreserving_sub_right (volume : Measure ℝ) (Real.log u)).restrict_preimage
    (s := Ioc (Real.log (c/u)) 0) measurableSet_Ioc
  rw [hp] at hm
  change Measure.map (fun t : ℝ => Real.exp t/u) _ =
    Measure.map Real.exp (volume.restrict (Ioc (Real.log (c/u)) 0))
  rw [← hm.map_eq, Measure.map_map Real.measurable_exp (by fun_prop : Measurable (fun t : ℝ => t-Real.log u))]
  congr 1
  funext t
  simp [Real.exp_sub, Real.exp_log hu]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/LogarithmicMeasureIntegrable.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open MeasureTheory Set

 theorem logarithmicPrimeMeasure_integrable_iff {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (f : ℝ → ℝ) :
    Integrable f (logarithmicPrimeMeasure c : Measure ℝ) ↔
      IntervalIntegrable (fun t => f t / t) volume c 1 := by
  change Integrable f (Measure.map Real.exp (volume.restrict (Ioc (Real.log c) 0))) ↔ _
  rw [Real.isOpenEmbedding_exp.measurableEmbedding.integrable_map_iff,
    intervalIntegrable_iff_integrableOn_Ioc_of_le hc1]
  have hj := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioc
    (fun t (_ : t ∈ Ioc (Real.log c) 0) => (Real.hasDerivAt_exp t).hasDerivWithinAt)
    Real.exp_injective.injOn (fun t => f t / t)
  rw [Real.image_exp_Ioc, Real.exp_log hc, Real.exp_zero] at hj
  rw [hj]
  unfold IntegrableOn
  have he : (fun x : ℝ => |Real.exp x| • (f (Real.exp x) / Real.exp x)) = f ∘ Real.exp := by
    funext t
    simp only [Function.comp_apply, abs_of_pos (Real.exp_pos t), smul_eq_mul]
    field_simp
  rw [he]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/DickmanReciprocalIntegral.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open MeasureTheory Set Erdos970.NumberTheoryLean

 theorem dickman_reciprocal_integral {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    Dickman.rho (1/c) = 1 - ∫ s in c..1, Dickman.rho (1/s-1)/s := by
  have hu : 1 ≤ 1/c := (le_div_iff₀ hc).mpr (by simpa using hc1)
  rw [Dickman.rho_integral hu]
  congr 1
  rw [intervalIntegral.integral_of_le hu, intervalIntegral.integral_of_le hc1,
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
  have he : (fun s : ℝ => s⁻¹) '' Icc c 1 = Icc 1 (1/c) := by
    ext t
    constructor
    · rintro ⟨s, hs, rfl⟩
      have hs0 : 0 < s := hc.trans_le hs.1
      exact ⟨by simpa only [one_div, inv_one] using (one_div_le_one_div_of_le hs0 hs.2),
        by simpa only [one_div] using one_div_le_one_div_of_le hc hs.1⟩
    · intro ht
      have ht0 : 0 < t := zero_lt_one.trans_le ht.1
      refine ⟨t⁻¹, ⟨?_, ?_⟩, inv_inv t⟩
      · have := one_div_le_one_div_of_le ht0 ht.2
        simpa only [one_div, inv_inv] using this
      · simpa only [one_div, inv_one] using one_div_le_one_div_of_le zero_lt_one ht.1
  have hj := integral_image_eq_integral_abs_deriv_smul measurableSet_Icc
    (fun s (hs : s ∈ Icc c 1) => (hasDerivAt_inv (ne_of_gt (hc.trans_le hs.1))).hasDerivWithinAt)
    inv_injective.injOn (fun t => Dickman.rho (t-1)/t)
  rw [he] at hj
  rw [hj]
  apply setIntegral_congr_fun measurableSet_Icc
  intro s hs
  have hs0 : 0 < s := hc.trans_le hs.1
  simp only [abs_neg, abs_inv, abs_of_nonneg (sq_nonneg s), smul_eq_mul, one_div]
  field_simp

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/PrimeDegreeRestriction.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset

 theorem primeGeneratingDegree_congr (P : Finset ℕ) (z w : ℕ → ℝ)
    (hz : ∀ p ∈ P, z p = w p) (N h : ℕ) :
    primeGeneratingDegree P z N h = primeGeneratingDegree P w N h := by
  classical
  unfold primeGeneratingDegree
  apply sum_congr rfl
  intro D hD
  have hsub := (mem_powersetCard.mp hD).1
  congr 1
  congr 1
  apply prod_congr rfl
  intro p hp
  rw [hz p (hsub hp)]

 theorem primeGeneratingDegree_restrict (P Q : Finset ℕ) (hQP : Q ⊆ P) (z : ℕ → ℝ)
    (hz : ∀ p ∈ P, p ∉ Q → z p = 1) (N h : ℕ) :
    primeGeneratingDegree P z N h = primeGeneratingDegree Q z N h := by
  classical
  unfold primeGeneratingDegree
  have hsub : Q.powersetCard h ⊆ P.powersetCard h := by
    intro D hD
    obtain ⟨hDQ,hDh⟩ := mem_powersetCard.mp hD
    exact mem_powersetCard.mpr ⟨hDQ.trans hQP,hDh⟩
  symm
  apply sum_subset hsub
  intro D hDP hDQ
  obtain ⟨hDP,hDh⟩ := mem_powersetCard.mp hDP
  have hnsub : ¬D ⊆ Q := fun hsub => hDQ (mem_powersetCard.mpr ⟨hsub,hDh⟩)
  obtain ⟨p,hp,hpQ⟩ := not_subset.mp hnsub
  have he : ∏ q ∈ D, (z q-1) = 0 :=
    prod_eq_zero hp (by rw [hz p (hDP hp) hpQ]; ring)
  simp [he]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/SmoothDyadicPartition.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset
open scoped SchwartzMap

noncomputable def dyadicPartitionWeight (x : ℝ) : ℝ :=
  Real.smoothTransition (2-x)-Real.smoothTransition (2-2*x)

theorem dyadicPartitionWeight_zero {x : ℝ} (hx : x ≤ 1/2 ∨ 2 < x) :
    dyadicPartitionWeight x = 0 := by
  unfold dyadicPartitionWeight
  rcases hx with h | h
  · rw [Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.one_of_one_le (by linarith),sub_self]
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith),sub_self]

theorem dyadicPartitionWeight_bounds (x : ℝ) :
    0 ≤ dyadicPartitionWeight x ∧ dyadicPartitionWeight x ≤ 1 := by
  by_cases hx : x ≤ 1/2
  · rw [dyadicPartitionWeight_zero (Or.inl hx)]
    norm_num
  · have hx0 : 0 ≤ x := by linarith
    unfold dyadicPartitionWeight
    have hm := Real.smoothTransition.monotone (show 2-2*x ≤ 2-x by linarith)
    have h0 := Real.smoothTransition.nonneg (2-2*x)
    have h1 := Real.smoothTransition.le_one (2-x)
    constructor <;> linarith

theorem dyadicPartitionWeight_smooth : ContDiff ℝ (⊤ : ℕ∞) dyadicPartitionWeight := by
  exact (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)).sub
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))

theorem dyadicPartitionWeight_compact : HasCompactSupport dyadicPartitionWeight := by
  apply HasCompactSupport.intro (K := Set.Icc (1/2 : ℝ) 2) isCompact_Icc
  intro x hx
  apply dyadicPartitionWeight_zero
  by_cases h : x ≤ 1/2
  · exact Or.inl h
  · exact Or.inr (lt_of_not_ge (fun h2 => hx ⟨by linarith,h2⟩))

noncomputable def dyadicPartitionSchwartz : 𝓢(ℝ,ℝ) :=
  dyadicPartitionWeight_compact.toSchwartzMap dyadicPartitionWeight_smooth

theorem dyadicPartition_step (z : ℝ) (k : ℕ) :
    dyadicPartitionWeight (z/(2 : ℝ)^(k+1)) =
      Real.smoothTransition (2-z/(2 : ℝ)^(k+1))-
        Real.smoothTransition (2-z/(2 : ℝ)^k) := by
  unfold dyadicPartitionWeight
  have he : 2*(z/(2 : ℝ)^(k+1)) = z/(2 : ℝ)^k := by rw [pow_succ]; field_simp
  rw [he]

theorem dyadicPartition_sum {L U : ℕ} (hLU : L ≤ U) (z : ℝ)
    (hlo : 2 ≤ z/(2 : ℝ)^L) (hhi : z/(2 : ℝ)^U ≤ 1) :
    (∑ k ∈ Ico L U, dyadicPartitionWeight (z/(2 : ℝ)^(k+1))) = 1 := by
  simp_rw [dyadicPartition_step]
  rw [sum_Ico_sub (fun k => Real.smoothTransition (2-z/(2 : ℝ)^k)) hLU]
  rw [Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith)]
  norm_num

end JointDickman

end OAI

end
