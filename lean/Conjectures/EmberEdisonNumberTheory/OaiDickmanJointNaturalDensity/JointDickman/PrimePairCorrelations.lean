import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.PeriodicNonnegative
import Mathlib.Data.ZMod.QuotientRing
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SelectedPrimeOdds
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.ProductComparison
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.MonotoneSumComparison
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.HankelGammaCoefficients
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.PrimeProductLocalLaw
import Mathlib.Analysis.Calculus.MeanValue
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.PrimeLogMeasure
import Conjectures.EmberEdisonNumberTheory.OaiDickmanBrunUpperSieve.JointDickman.Arithmetic.BrunUpperSieve
import Conjectures.EmberEdisonNumberTheory.OaiDickmanMertensInputs.JointDickman.Arithmetic.MertensDischarge

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/SieveCRT.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Finset

theorem crt_period_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℕ) [∀ i, NeZero (m i)] (hm : ∀ i, 0 < m i)
    (hcop : Pairwise (fun i j => (m i).Coprime (m j)))
    (f : ∀ i, ZMod (m i) → ℝ) :
    (∑ n ∈ range (∏ i, m i), ∏ i, f i (n : ZMod (m i))) =
      ∏ i, ∑ a : ZMod (m i), f i a := by
  classical
  let : NeZero (∏ i, m i) := ⟨prod_ne_zero_iff.mpr (fun i _ => (hm i).ne')⟩
  let e := ZMod.prodEquivPi m hcop
  have hsum : (∑ a : ZMod (∏ i, m i), ∏ i, f i (e a i)) =
      ∏ i, ∑ b : ZMod (m i), f i b := by
    rw [Fintype.sum_equiv e.toEquiv (fun a => ∏ i, f i (e a i))
      (fun b => ∏ i, f i (b i)) (fun _ => rfl)]
    exact (Fintype.prod_sum f).symm
  have hperiod : (∑ a : ZMod (∏ i, m i), ∏ i, f i (e a i)) =
      ∑ n ∈ range (∏ i, m i), ∏ i, f i (n : ZMod (m i)) := by
    have h := residue_sum_eq_range (fun a : ZMod (∏ i, m i) =>
      ((∏ i, f i (e a i) : ℝ) : ℂ))
    have heval (n : ℕ) : e (n : ZMod (∏ i, m i)) = (n : ∀ i, ZMod (m i)) :=
      map_natCast e n
    simp only [heval, Pi.natCast_apply] at h
    exact_mod_cast h
  exact hperiod.symm.trans hsum


theorem crt_root_period_count {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℕ) (hm : ∀ i, 0 < m i)
    (hcop : Pairwise (fun i j => (m i).Coprime (m j)))
    (A : ∀ i, Finset (ZMod (m i))) :
    (∑ n ∈ range (∏ i, m i),
      if ∀ i, (n : ZMod (m i)) ∈ A i then (1 : ℝ) else 0) =
      ∏ i, ((A i).card : ℝ) := by
  classical
  have hind (n : ℕ) : (∏ i, if (n : ZMod (m i)) ∈ A i then (1 : ℝ) else 0) =
      if ∀ i, (n : ZMod (m i)) ∈ A i then 1 else 0 := by
    split_ifs with h
    · exact prod_eq_one (fun i _ => ite_eq_left (h i))
    · push Not at h
      obtain ⟨i, hi⟩ := h
      exact prod_eq_zero (mem_univ i) (ite_eq_right hi)
  simp_rw [← hind]
  let : ∀ i, NeZero (m i) := fun i => ⟨(hm i).ne'⟩
  rw [crt_period_sum m hm hcop (fun i a => if a ∈ A i then (1 : ℝ) else 0)]
  apply prod_congr rfl
  intro i _
  let : NeZero (m i) := ⟨(hm i).ne'⟩
  simp


theorem crt_root_interval_error {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℕ) (hm : ∀ i, 0 < m i)
    (hcop : Pairwise (fun i j => (m i).Coprime (m j)))
    (A : ∀ i, Finset (ZMod (m i))) {a b : ℕ} (hab : a ≤ b) :
    |(∑ n ∈ Ico a b, if ∀ i, (n : ZMod (m i)) ∈ A i then (1 : ℝ) else 0) -
      ((b : ℝ) - a) * ∏ i, ((A i).card : ℝ) / (m i)| ≤
        2 * ∏ i, ((A i).card : ℝ) := by
  classical
  let : ∀ i, NeZero (m i) := fun i => ⟨(hm i).ne'⟩
  have hM : 0 < ∏ i, m i := prod_pos (fun i _ => hm i)
  let : NeZero (∏ i, m i) := ⟨hM.ne'⟩
  let e := ZMod.prodEquivPi m hcop
  let F := fun n : ZMod (∏ i, m i) => if ∀ i, e n i ∈ A i then (1 : ℝ) else 0
  have hF (n : ℕ) : F n = if ∀ i, (n : ZMod (m i)) ∈ A i then 1 else 0 := by
    have heval : e (n : ZMod (∏ i, m i)) = (n : ∀ i, ZMod (m i)) := map_natCast e n
    simp [F, heval]
  have hmass : (∑ n ∈ range (∏ i, m i), F n) = ∏ i, ((A i).card : ℝ) := by
    simp_rw [hF]
    exact crt_root_period_count m hm hcop A
  have h := nonnegative_periodic_interval_error hM F
    (fun n => by dsimp [F]; split_ifs <;> norm_num) hab
  rw [hmass] at h
  simp_rw [hF] at h
  convert h using 1
  congr 2
  rw [prod_div_distrib, Nat.cast_prod]
  ring

theorem prime_root_interval_error (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (A : ∀ p : ℕ, Finset (ZMod p)) {a b : ℕ} (hab : a ≤ b) :
    |(∑ n ∈ Ico a b, if ∀ p ∈ P, (n : ZMod p) ∈ A p then (1 : ℝ) else 0) -
      ((b : ℝ) - a) * ∏ p ∈ P, ((A p).card : ℝ) / p| ≤
        2 * ∏ p ∈ P, ((A p).card : ℝ) := by
  have hcop : Pairwise (fun p q : P => (p : ℕ).Coprime (q : ℕ)) := by
    intro p q hpq
    exact (Nat.coprime_primes (hP p p.property) (hP q q.property)).mpr
      (fun h => hpq (Subtype.ext h))
  have h := crt_root_interval_error (fun p : P => (p : ℕ))
    (fun p => (hP p p.property).pos) hcop (fun p => A p) hab
  simpa only [P.prod_coe_sort (fun p : ℕ => ((A p).card : ℝ) / p),
    P.prod_coe_sort (fun p : ℕ => ((A p).card : ℝ)), Subtype.forall] using h

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/SieveInterval.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Finset

noncomputable def rootEvents (P : Finset ℕ) (A : ∀ p : ℕ, Finset (ZMod p))
    (n : ℕ) : Finset ℕ := P.filter (fun p => (n : ZMod p) ∈ A p)

theorem root_sieve_remainder (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (A : ∀ p : ℕ, Finset (ZMod p)) {a b : ℕ} (hab : a ≤ b)
    {D : Finset ℕ} (hD : D ⊆ P) :
    |sieveRemainder (fun n : Ico a b => rootEvents P A n) (fun _ => 1)
      ((b : ℝ) - a) (fun p => ((A p).card : ℝ) / p) D| ≤
        2 * ∏ p ∈ D, ((A p).card : ℝ) := by
  classical
  have hcond (n : Ico a b) : D ⊆ rootEvents P A n ↔
      ∀ p ∈ D, (n.val : ZMod p) ∈ A p := by
    constructor
    · intro h p hp
      exact (mem_filter.mp (h hp)).2
    · intro h p hp
      exact mem_filter.mpr ⟨hD hp, h p hp⟩
  have hid : sieveRemainder (fun n : Ico a b => rootEvents P A n) (fun _ => 1)
      ((b : ℝ) - a) (fun p => ((A p).card : ℝ) / p) D =
      (∑ n ∈ Ico a b, if ∀ p ∈ D, (n : ZMod p) ∈ A p then (1 : ℝ) else 0) -
        ((b : ℝ) - a) * ∏ p ∈ D, ((A p).card : ℝ) / p := by
    unfold sieveRemainder sieveIntersection
    simp_rw [hcond]
    rw [(Ico a b).sum_coe_sort (fun n : ℕ =>
      if ∀ p ∈ D, (n : ZMod p) ∈ A p then (1 : ℝ) else 0)]
  rw [hid]
  exact prime_root_interval_error D (fun p hp => hP p (hD hp)) A hab

theorem weighted_interval_sieve (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) {k : ℝ} (hk : 0 < k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Finset ℕ) (A : ∀ p : ℕ, Finset (ZMod p))
      (θ : ℕ → ℝ) (a b : ℕ) (z : ℝ), a ≤ b → 2 ≤ z →
      (∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ z ∧ 2 * k ≤ p) →
      (∀ p ∈ P, ((A p).card : ℝ) ≤ k) →
      (∀ p ∈ P, 0 ≤ θ p ∧ θ p ≤ 1) →
      (∑ n ∈ Ico a b, ∏ p ∈ rootEvents P A n, θ p) ≤
        C * ((b : ℝ) - a) *
          (∏ p ∈ P, (1 - ((A p).card : ℝ) / p + ((A p).card : ℝ) / p * θ p)) +
        2 * ∑ D ∈ P.powerset.filter (fun D => (∏ p ∈ D, p : ℕ) ≤ z),
          ∏ p ∈ D, ((A p).card : ℝ) := by
  classical
  obtain ⟨C, hC, hbound⟩ := weighted_upper_sieve_from_published hFord hM hk
  refine ⟨C, hC, ?_⟩
  intro P A θ a b z hab hz hP hA hθ
  let E := fun n : Ico a b => rootEvents P A n
  let g := fun p => ((A p).card : ℝ) / p
  have hg : ∀ p ∈ P, 0 ≤ g p ∧ g p ≤ 1 / 2 ∧ g p ≤ k / (p : ℝ) := by
    intro p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (hP p hp).1.pos
    dsimp [g]
    refine ⟨by positivity, ?_, div_le_div_of_nonneg_right (hA p hp) hp0.le⟩
    apply (div_le_iff₀ hp0).mpr
    linarith [(hP p hp).2.2, hA p hp]
  have h := hbound (Ico a b) P E (fun _ => 1) ((b : ℝ) - a) z g θ hz
    (sub_nonneg.mpr (by exact_mod_cast hab)) (by intros; norm_num)
    (fun p hp => ⟨(hP p hp).1, (hP p hp).2.1⟩)
    (fun n => filter_subset _ _) hg hθ
  simp only [one_mul] at h
  dsimp only [E, g] at h
  rw [(Ico a b).sum_coe_sort (fun n : ℕ => ∏ p ∈ rootEvents P A n, θ p)] at h
  apply h.trans
  apply add_le_add le_rfl
  rw [mul_sum]
  apply sum_le_sum
  intro D hD
  exact root_sieve_remainder P (fun p hp => (hP p hp).1) A hab
    (mem_powerset.mp (mem_filter.mp hD).1)


theorem weighted_interval_sieve_polynomial
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) {k : ℕ} (hk : 0 < k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Finset ℕ) (A : ∀ p : ℕ, Finset (ZMod p))
      (θ : ℕ → ℝ) (a b Z : ℕ), a ≤ b → 2 ≤ Z →
      (∀ p ∈ P, p.Prime ∧ p ≤ Z ∧ 2 * k ≤ p) →
      (∀ p ∈ P, (A p).card ≤ k) →
      (∀ p ∈ P, 0 ≤ θ p ∧ θ p ≤ 1) →
      (∑ n ∈ Ico a b, ∏ p ∈ rootEvents P A n, θ p) ≤
        C * ((b : ℝ) - a) *
          (∏ p ∈ P, (1 - ((A p).card : ℝ) / p + ((A p).card : ℝ) / p * θ p)) +
        2 * (Z + 1 : ℝ) * (Z : ℝ) ^ k := by
  obtain ⟨C, hC, hbound⟩ := weighted_interval_sieve hFord hM
    (show (0 : ℝ) < k by exact_mod_cast hk)
  refine ⟨C, hC, ?_⟩
  intro P A θ a b Z hab hZ hP hA hθ
  have h := hbound P A θ a b Z hab (by exact_mod_cast hZ)
    (fun p hp => ⟨(hP p hp).1, by exact_mod_cast (hP p hp).2.1,
      by exact_mod_cast (hP p hp).2.2⟩)
    (fun p hp => by exact_mod_cast hA p hp) hθ
  apply h.trans
  apply add_le_add le_rfl
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have heq : P.powerset.filter (fun D => ((∏ p ∈ D, p : ℕ) : ℝ) ≤ (Z : ℝ)) =
      P.powerset.filter (fun D => (∏ p ∈ D, p : ℕ) ≤ Z) := by
    ext D
    simp only [mem_filter, Nat.cast_le]
  rw [heq]
  exact_mod_cast sieve_level_root_sum P (fun p hp => (hP p hp).1)
    (fun p => (A p).card) k Z hA

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/RandomRootSieve.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Finset

theorem finiteProductMass_product_expectation {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : ι → Type*} [∀ i, Fintype (Ω i)] (μ F : ∀ i, Ω i → ℝ) :
    (∑ ω, finiteProductMass μ ω * ∏ i, F i (ω i)) =
      ∏ i, ∑ x, μ i x * F i x := by
  simp_rw [finiteProductMass, ← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i x => μ i x * F i x)).symm


theorem randomized_root_interval_sieve
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) {k : ℕ} (hk : 0 < k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Finset ℕ) (Ω : P → Type) [∀ p, Fintype (Ω p)]
      (μ : ∀ p, Ω p → ℝ) (A : ∀ p : P, Ω p → Finset (ZMod p.val))
      (a b Z : ℕ), a ≤ b → 2 ≤ Z →
      (∀ p ∈ P, p.Prime ∧ p ≤ Z ∧ 2 * k ≤ p) →
      (∀ p x, 0 ≤ μ p x) → (∀ p, ∑ x, μ p x = 1) →
      (∀ p x, (A p x).card ≤ k) →
      (∑ n ∈ Ico a b, ∏ p : P, ∑ x, μ p x *
        (if (n : ZMod p.val) ∈ A p x then 0 else 1)) ≤
      C * ((b : ℝ) - a) * (∏ p : P, ∑ x, μ p x *
        (1 - ((A p x).card : ℝ) / p.val)) +
      2 * (Z + 1 : ℝ) * (Z : ℝ) ^ k := by
  classical
  obtain ⟨C, hC, hbound⟩ := weighted_interval_sieve_polynomial hFord hM hk
  refine ⟨C, hC, ?_⟩
  intro P Ω _ μ A a b Z hab hZ hP hμ hμ1 hA
  let roots (ω : ∀ p, Ω p) (q : ℕ) : Finset (ZMod q) :=
    if hq : q ∈ P then A ⟨q, hq⟩ (ω ⟨q, hq⟩) else ∅
  have hroot (ω : ∀ p, Ω p) (p : P) : roots ω p.val = A p (ω p) := by
    simp [roots, p.property]
  have hprod (ω : ∀ p, Ω p) (n : ℕ) :
      (∏ p ∈ rootEvents P (roots ω) n, (0 : ℝ)) =
        ∏ p : P, if (n : ZMod p.val) ∈ A p (ω p) then 0 else 1 := by
    calc
      _ = ∏ p ∈ P, if (n : ZMod p) ∈ roots ω p then (0 : ℝ) else 1 := by
        simp only [rootEvents, prod_filter]
      _ = ∏ p : P, if (n : ZMod p.val) ∈ roots ω p.val then (0 : ℝ) else 1 :=
        (P.prod_coe_sort (fun p : ℕ => if (n : ZMod p) ∈ roots ω p then (0 : ℝ) else 1)).symm
      _ = _ := by simp_rw [hroot]
  have hpoint (ω : ∀ p, Ω p) :
      (∑ n ∈ Ico a b, ∏ p : P,
        if (n : ZMod p.val) ∈ A p (ω p) then (0 : ℝ) else 1) ≤
        C * ((b : ℝ) - a) *
          (∏ p : P, (1 - ((A p (ω p)).card : ℝ) / p.val)) +
        2 * (Z + 1 : ℝ) * (Z : ℝ) ^ k := by
    have h := hbound P (roots ω) (fun _ => 0) a b Z hab hZ hP
      (fun p hp => by simpa [roots, hp] using hA ⟨p, hp⟩ (ω ⟨p, hp⟩))
      (by intros; norm_num)
    simp_rw [hprod] at h
    simpa only [mul_zero, add_zero,
      ← P.prod_coe_sort (fun p : ℕ => 1 - ((roots ω p).card : ℝ) / p), hroot] using h
  calc
    _ = ∑ ω, finiteProductMass μ ω * (∑ n ∈ Ico a b, ∏ p : P,
        if (n : ZMod p.val) ∈ A p (ω p) then (0 : ℝ) else 1) := by
      simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro n _
      exact (finiteProductMass_product_expectation μ
        (fun p x => if (n : ZMod p.val) ∈ A p x then 0 else 1)).symm
    _ ≤ ∑ ω, finiteProductMass μ ω *
        (C * ((b : ℝ) - a) * (∏ p : P, (1 - ((A p (ω p)).card : ℝ) / p.val)) +
          2 * (Z + 1 : ℝ) * (Z : ℝ) ^ k) := by
      apply sum_le_sum
      intro ω _
      exact mul_le_mul_of_nonneg_left (hpoint ω) (finiteProductMass_nonneg μ hμ ω)
    _ = _ := by
      simp_rw [mul_add, sum_add_distrib]
      have hfirst : (∑ ω, finiteProductMass μ ω *
          (C * ((b : ℝ) - a) * ∏ p : P, (1 - ((A p (ω p)).card : ℝ) / p.val))) =
          C * ((b : ℝ) - a) * ∏ p : P, ∑ x, μ p x *
            (1 - ((A p x).card : ℝ) / p.val) := by
        rw [← finiteProductMass_product_expectation, mul_sum]
        apply sum_congr rfl
        intro ω _
        ring
      rw [hfirst, ← sum_mul, finiteProductMass_sum μ hμ1, one_mul]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/FormIntervalSieve.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Finset

noncomputable def formRootWeight {k p : ℕ}
    (root : Fin k → ZMod p) (θ : Fin k → ℝ) (r : ZMod p) : ℝ :=
  ∏ i ∈ univ.filter (fun i => root i = r), θ i


theorem form_interval_sieve
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) {k : ℕ} (hk : 0 < k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Finset ℕ)
      (root : ∀ p : P, Fin k → ZMod p.val) (θ : P → Fin k → ℝ)
      (a b Z : ℕ), a ≤ b → 2 ≤ Z →
      (∀ p ∈ P, p.Prime ∧ p ≤ Z ∧ 2 * k ≤ p) →
      (∀ p i, 0 ≤ θ p i ∧ θ p i ≤ 1) →
      (∑ n ∈ Ico a b, ∏ p : P, formRootWeight (root p) (θ p) (n : ZMod p.val)) ≤
      C * ((b : ℝ) - a) *
        (∏ p : P, (∑ r ∈ range p.val,
          formRootWeight (root p) (θ p) (r : ZMod p.val)) / p.val) +
        2 * (Z + 1 : ℝ) * (Z : ℝ) ^ k := by
  classical
  obtain ⟨C, hC, hbound⟩ := randomized_root_interval_sieve hFord hM hk
  refine ⟨C, hC, ?_⟩
  intro P root θ a b Z hab hZ hP hθ
  let I : Finset (Fin k) := univ
  let Ω := {S : Finset (Fin k) // S ∈ I.powerset}
  let μ (p : P) (S : Ω) := bernoulliSubsetMass I (fun i => 1 - θ p i) S.val
  let A (p : P) (S : Ω) := S.val.image (root p)
  have hμ (p : P) (S : Ω) : 0 ≤ μ p S :=
    bernoulliSubsetMass_nonneg (mem_powerset.mp S.property) (by
      intro i _
      constructor <;> linarith [(hθ p i).1, (hθ p i).2])
  have hμ1 (p : P) : ∑ S : Ω, μ p S = 1 := by
    rw [I.powerset.sum_coe_sort (fun S => bernoulliSubsetMass I (fun i => 1 - θ p i) S)]
    exact bernoulliSubsetMass_sum I _
  have hA (p : P) (S : Ω) : (A p S).card ≤ k := by
    calc
      _ ≤ S.val.card := card_image_le
      _ ≤ I.card := card_le_card (mem_powerset.mp S.property)
      _ = k := by simp [I]
  have hpoint (p : P) (n : ℕ) :
      (∑ S : Ω, μ p S * (if (n : ZMod p.val) ∈ A p S then 0 else 1)) =
        formRootWeight (root p) (θ p) (n : ZMod p.val) := by
    change (∑ S : Ω, bernoulliSubsetMass I (fun i => 1 - θ p i) S.val *
      (if (n : ZMod p.val) ∈ S.val.image (root p) then 0 else 1)) = _
    rw [I.powerset.sum_coe_sort (fun S => bernoulliSubsetMass I (fun i => 1 - θ p i) S *
      (if (n : ZMod p.val) ∈ S.image (root p) then 0 else 1))]
    exact bernoulli_root_survival I (root p) (θ p) n
  have hdensity (p : P) :
      (∑ S : Ω, μ p S * (1 - ((A p S).card : ℝ) / p.val)) =
        (∑ r ∈ range p.val, formRootWeight (root p) (θ p) (r : ZMod p.val)) / p.val := by
    let : NeZero p.val := ⟨(hP p.val p.property).1.ne_zero⟩
    have h := bernoulli_root_density (show 0 < Fintype.card (ZMod p.val) by
      rw [ZMod.card]; exact (hP p.val p.property).1.pos) I (root p) (θ p)
    simp only [ZMod.card] at h
    change (∑ S : Ω, bernoulliSubsetMass I (fun i => 1 - θ p i) S.val *
      (1 - ((S.val.image (root p)).card : ℝ) / p.val)) = _
    rw [I.powerset.sum_coe_sort (fun S => bernoulliSubsetMass I (fun i => 1 - θ p i) S *
      (1 - ((S.image (root p)).card : ℝ) / p.val)), h]
    congr 1
    have hp := residue_sum_eq_range (fun r : ZMod p.val =>
      (formRootWeight (root p) (θ p) r : ℂ))
    exact_mod_cast hp
  have h := hbound P (fun _ => Ω) μ A a b Z hab hZ hP hμ hμ1 hA
  simpa only [hpoint, hdensity] using h

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/SieveRectangleCRT.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Finset

theorem crt_rectangle_period_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℕ) [∀ i, NeZero (m i)] (hm : ∀ i, 0 < m i)
    (hcop : Pairwise (fun i j => (m i).Coprime (m j)))
    (F : ∀ i, ZMod (m i) → ZMod (m i) → ℝ) :
    (∑ r ∈ range (∏ i, m i), ∑ s ∈ range (∏ i, m i),
      ∏ i, F i (r : ZMod (m i)) (s : ZMod (m i))) =
      ∏ i, ∑ r : ZMod (m i), ∑ s : ZMod (m i), F i r s := by
  calc
    _ = ∑ r ∈ range (∏ i, m i), ∏ i, ∑ s : ZMod (m i), F i (r : ZMod (m i)) s := by
      apply sum_congr rfl
      intro r _
      exact crt_period_sum m hm hcop (fun i s => F i (r : ZMod (m i)) s)
    _ = _ := crt_period_sum m hm hcop (fun i r => ∑ s : ZMod (m i), F i r s)


theorem crt_pair_period_count {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℕ) (hm : ∀ i, 0 < m i)
    (hcop : Pairwise (fun i j => (m i).Coprime (m j)))
    (A : ∀ i, Finset (ZMod (m i) × ZMod (m i))) :
    (∑ r ∈ range (∏ i, m i), ∑ s ∈ range (∏ i, m i),
      if ∀ i, ((r : ZMod (m i)), (s : ZMod (m i))) ∈ A i then (1 : ℝ) else 0) =
      ∏ i, ((A i).card : ℝ) := by
  classical
  let : ∀ i, NeZero (m i) := fun i => ⟨(hm i).ne'⟩
  have hind (r s : ℕ) :
      (∏ i, if ((r : ZMod (m i)), (s : ZMod (m i))) ∈ A i then (1 : ℝ) else 0) =
        if ∀ i, ((r : ZMod (m i)), (s : ZMod (m i))) ∈ A i then 1 else 0 := by
    split_ifs with h
    · exact prod_eq_one (fun i _ => ite_eq_left (h i))
    · push Not at h
      obtain ⟨i, hi⟩ := h
      exact prod_eq_zero (mem_univ i) (ite_eq_right hi)
  simp_rw [← hind]
  rw [crt_rectangle_period_sum m hm hcop (fun i r s => if (r, s) ∈ A i then (1 : ℝ) else 0)]
  apply prod_congr rfl
  intro i _
  rw [← Fintype.sum_prod_type (fun rs : ZMod (m i) × ZMod (m i) =>
    if rs ∈ A i then (1 : ℝ) else 0)]
  simp


theorem crt_pair_rectangle_error {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℕ) (hm : ∀ i, 0 < m i)
    (hcop : Pairwise (fun i j => (m i).Coprime (m j)))
    (A : ∀ i, Finset (ZMod (m i) × ZMod (m i)))
    {a b c d : ℕ} (hab : a ≤ b) (hcd : c ≤ d) :
    |(∑ r ∈ Ico a b, ∑ s ∈ Ico c d,
        if ∀ i, ((r : ZMod (m i)), (s : ZMod (m i))) ∈ A i then (1 : ℝ) else 0) -
      (((b : ℝ) - a) * ((d : ℝ) - c) / (∏ i, (m i : ℝ)) ^ 2) *
        ∏ i, ((A i).card : ℝ)| ≤
      2 * ((((b : ℝ) - a) + ((d : ℝ) - c)) / (∏ i, (m i : ℝ)) + 2) *
        ∏ i, ((A i).card : ℝ) := by
  classical
  let : ∀ i, NeZero (m i) := fun i => ⟨(hm i).ne'⟩
  have hM : 0 < ∏ i, m i := prod_pos (fun i _ => hm i)
  let : NeZero (∏ i, m i) := ⟨hM.ne'⟩
  let e := ZMod.prodEquivPi m hcop
  let F := fun r s : ZMod (∏ i, m i) => if ∀ i, (e r i, e s i) ∈ A i then (1 : ℝ) else 0
  have hF (r s : ℕ) : F r s =
      if ∀ i, ((r : ZMod (m i)), (s : ZMod (m i))) ∈ A i then 1 else 0 := by
    have hr : e (r : ZMod (∏ i, m i)) = (r : ∀ i, ZMod (m i)) := map_natCast e r
    have hs : e (s : ZMod (∏ i, m i)) = (s : ∀ i, ZMod (m i)) := map_natCast e s
    simp [F, hr, hs]
  have hmass : (∑ r ∈ range (∏ i, m i), ∑ s ∈ range (∏ i, m i), F r s) =
      ∏ i, ((A i).card : ℝ) := by
    simp_rw [hF]
    exact crt_pair_period_count m hm hcop A
  have h := nonnegative_periodic_rectangle_error hM F
    (fun r s => by dsimp [F]; split_ifs <;> norm_num) hab hcd
  rw [hmass] at h
  simpa only [hF, Nat.cast_prod] using h

theorem prime_pair_rectangle_error (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (A : ∀ p : ℕ, Finset (ZMod p × ZMod p))
    {a b c d : ℕ} (hab : a ≤ b) (hcd : c ≤ d) :
    |(∑ r ∈ Ico a b, ∑ s ∈ Ico c d,
        if ∀ p ∈ P, ((r : ZMod p), (s : ZMod p)) ∈ A p then (1 : ℝ) else 0) -
      ((b : ℝ) - a) * ((d : ℝ) - c) *
        ∏ p ∈ P, ((A p).card : ℝ) / (p : ℝ) ^ 2| ≤
      2 * ((((b : ℝ) - a) + ((d : ℝ) - c)) / (∏ p ∈ P, (p : ℝ)) + 2) *
        ∏ p ∈ P, ((A p).card : ℝ) := by
  have hcop : Pairwise (fun p q : P => (p : ℕ).Coprime (q : ℕ)) := by
    intro p q hpq
    exact (Nat.coprime_primes (hP p p.property) (hP q q.property)).mpr
      (fun h => hpq (Subtype.ext h))
  have h := crt_pair_rectangle_error (fun p : P => (p : ℕ))
    (fun p => (hP p p.property).pos) hcop (fun p => A p) hab hcd
  simp only [P.prod_coe_sort (fun p : ℕ => ((A p).card : ℝ)),
    P.prod_coe_sort (fun p : ℕ => (p : ℝ)), Subtype.forall] at h
  convert h using 1
  congr 2
  rw [prod_div_distrib, ← prod_pow]
  ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/RoughDensityRegularity.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Filter
open scoped Topology NNReal

theorem uniform_power_eventually_bounded {u : ℕ → ℝ → ℝ} {k a δ : ℝ}
    (hδ : 0 < δ) (ha : a ≤ 0)
    (hu : TendstoUniformlyOn u (fun s => k * s ^ a) atTop (Set.Ici δ)) :
    ∀ᶠ B : ℕ in atTop, ∀ s ∈ Set.Ici δ, |u B s| ≤ |k| * δ ^ a + 1 := by
  have h := (Metric.tendstoUniformlyOn_iff.mp hu) 1 (by norm_num)
  filter_upwards [h] with B hB
  intro s hs
  have hs0 : 0 < s := hδ.trans_le hs
  have hdist := hB s hs
  rw [Real.dist_eq] at hdist
  have hpow := Real.rpow_le_rpow_of_nonpos hδ hs ha
  calc
    |u B s| = |(u B s - k * s ^ a) + k * s ^ a| := by congr 1; ring
    _ ≤ |u B s - k * s ^ a| + |k * s ^ a| := abs_add_le _ _
    _ = |k * s ^ a - u B s| + |k| * s ^ a := by
      rw [abs_sub_comm, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hs0 _)]
    _ ≤ |k| * δ ^ a + 1 := by nlinarith [mul_le_mul_of_nonneg_left hpow (abs_nonneg k)]

theorem scaledRoughDensity_bounded_lipschitz
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput)
    (c : ℕ → ℝ) {z δ : ℝ} (hc : c 0 = squarefreeLeadingConstant z)
    (hz : 0 < z) (hzhalf : z ≤ 1 / 2) (hδ : 0 < δ) (H : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∃ L : ℝ≥0, ∀ᶠ B : ℕ in atTop,
      (∀ s ∈ Set.Ici δ, |scaledRoughDensity c z H B s| ≤ M) ∧
      LipschitzOnWith L (scaledRoughDensity c z H B) (Set.Ici δ) := by
  let k := (4 : ℝ) ^ (-z) * (Real.exp (-Real.eulerMascheroniConstant * z) / Real.Gamma z)
  let M := |k| * δ ^ (z - 1) + 1
  let L : ℝ≥0 := ⟨|k * (z - 1)| * δ ^ (z - 2) + 1, by positivity⟩
  have hfun := uniform_power_eventually_bounded hδ (by linarith : z - 1 ≤ 0)
    (scaledRoughDensity_tendstoUniformlyOn hM hMP c hc hz hzhalf hδ H)
  have hder := uniform_power_eventually_bounded hδ (by linarith : z - 2 ≤ 0)
    (scaledRoughDensityDeriv_tendstoUniformlyOn hM hMP c hc hz hzhalf hδ H)
  refine ⟨M, by dsimp [M]; positivity, L, ?_⟩
  filter_upwards [hfun, hder] with B hf hd
  refine ⟨hf, ?_⟩
  apply (convex_Ici δ).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
    (fun s hs => (hasDerivAt_scaledRoughDensity c z H B (hδ.trans_le hs)).hasDerivWithinAt)
  intro s hs
  change ‖scaledRoughDensityDeriv c z H B s‖₊ ≤ L
  exact_mod_cast hd s hs

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/PrimeProductIntervalLower.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Filter Finset MeasureTheory
open scoped Topology

theorem half_density_compact_lower
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput)
    (c : ℕ → ℝ) (hc : c 0 = squarefreeLeadingConstant (1 / 2)) (H : ℕ) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ B : ℕ in atTop, ∀ s : ℝ, 1 ≤ s → s ≤ 3 →
      d ≤ scaledRoughDensity c (1 / 2) H B s := by
  let k := (4 : ℝ)^(-(1 / 2 : ℝ)) *
    (Real.exp (-Real.eulerMascheroniConstant * (1 / 2)) / Real.Gamma (1 / 2))
  let d := k * (3 : ℝ)^(-(1 / 2 : ℝ)) / 2
  have hk : 0 < k := mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (div_pos (Real.exp_pos _) (Real.Gamma_pos_of_pos (by norm_num)))
  have hd : 0 < d := by dsimp [d]; positivity
  refine ⟨d, hd, ?_⟩
  have hu := scaledRoughDensity_tendstoUniformlyOn hM hMP c hc
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) < 1) H
  have he := (Metric.tendstoUniformlyOn_iff.mp hu) d hd
  filter_upwards [he] with B hb
  intro s hs hs3
  have hc' := hb s hs
  rw [Real.dist_eq] at hc'
  have hp := Real.rpow_le_rpow_of_nonpos (by linarith only [hs] : 0 < s) hs3
    (by norm_num : -(1 / 2 : ℝ) ≤ 0)
  have hm := mul_le_mul_of_nonneg_left hp hk.le
  have hexp : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by norm_num
  rw [hexp] at hc'
  change |k * s^(-(1 / 2 : ℝ)) - scaledRoughDensity c (1 / 2) H B s| < d at hc'
  dsimp only [d] at hc' ⊢
  nlinarith only [hm, (abs_lt.mp hc').2]


theorem half_primeProduct_interval_lower
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput) :
    ∃ d E : ℝ, 0 < d ∧ 0 < E ∧ ∀ᶠ B : ℕ in atTop, ∀ a b : ℝ,
      1 ≤ a → a ≤ b → b ≤ 3 →
      d * (b - a) - E * (B : ℝ)^(-(80 : ℝ)) ≤
        ∑ n ∈ Ioc ⌊Real.exp (B * a)⌋₊ ⌊Real.exp (B * b)⌋₊,
          primeProductMass (auxiliaryPrimes B) (1 / 2) n := by
  obtain ⟨c, hc, _, H, E, hE, hlocal⟩ := primeProduct_local_interval_law hSD hM
    (Or.inr rfl : (1 / 2 : ℝ) = 1 / 4 ∨ (1 / 2 : ℝ) = 1 / 2)
  obtain ⟨d, hd, hdensity⟩ := half_density_compact_lower hM hMP c hc H
  refine ⟨d, E, hd, hE, ?_⟩
  filter_upwards [hlocal, hdensity, eventually_ge_atTop 1] with B hl hdB hB
  intro a b ha hab hb
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hp : (B : ℝ)^(-(1 / 10 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hB1 (by norm_num)
  have hloc := hl a b (hp.trans ha) hab (by linarith only [hb])
  have hi : IntervalIntegrable (scaledRoughDensity c (1 / 2) H B) volume a b := by
    apply ContinuousOn.intervalIntegrable
    intro s hs
    rw [Set.uIcc_of_le hab] at hs
    exact (hasDerivAt_scaledRoughDensity c (1 / 2) H B
      (by linarith only [ha, hs.1] : 0 < s)).continuousAt.continuousWithinAt
  have hilow := intervalIntegral.integral_mono_on hab
    (intervalIntegrable_const (c := d)) hi (fun s hs => hdB s (ha.trans hs.1) (hs.2.trans hb))
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hilow
  nlinarith only [hilow, (abs_le.mp hloc).1]


theorem half_primeProduct_short_interval_lower
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput) {h : ℝ} (hh : 0 < h) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ B : ℕ in atTop, ∀ a b : ℝ,
      1 ≤ a → a ≤ b → b ≤ 3 → h / B ≤ b - a →
      d / B ≤ ∑ n ∈ Ioc ⌊Real.exp (B * a)⌋₊ ⌊Real.exp (B * b)⌋₊,
        primeProductMass (auxiliaryPrimes B) (1 / 2) n := by
  obtain ⟨d, E, hd, _, hbound⟩ := half_primeProduct_interval_lower hSD hM hMP
  refine ⟨d * h / 2, by positivity, ?_⟩
  have hlim : Tendsto (fun B : ℕ => E * (B : ℝ)^(-(79 : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      (((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 79)).comp
        tendsto_natCast_atTop_atTop).const_mul E)
  have hsmall := hlim.eventually (eventually_le_nhds (by positivity : (0 : ℝ) < d * h / 2))
  filter_upwards [hbound, hsmall, eventually_gt_atTop 0] with B hb hs hB
  intro a b ha hab hb3 hwidth
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  have hw := mul_le_mul_of_nonneg_left ((div_le_iff₀ hB0).mp hwidth) hd.le
  have hmain := mul_le_mul_of_nonneg_right (hb a b ha hab hb3) hB0.le
  have heq : E * (B : ℝ)^(-(80 : ℝ)) * B = E * (B : ℝ)^(-(79 : ℝ)) := by
    rw [show (-(79 : ℝ)) = -80 + 1 by norm_num, Real.rpow_add hB0, Real.rpow_one]
    ring
  rw [sub_mul, heq] at hmain
  apply (div_le_iff₀ hB0).mpr
  nlinarith only [hw, hmain, hs]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/PrimeProductSmallTail.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Finset

open Classical in
theorem bernoulliSubsetMass_subset_sum (P A : Finset ℕ) (q : ℕ → ℝ) :
    (∑ S ∈ P.powerset, if S ⊆ A then bernoulliSubsetMass P q S else 0) =
      ∏ p ∈ P \ A, (1 - q p) := by
  let v := fun p : ℕ => if p ∈ A then (1 : ℝ) else 0
  have hv (S : Finset ℕ) : (∏ p ∈ S, v p) = if S ⊆ A then 1 else 0 := by
    by_cases hS : S ⊆ A
    · simp only [ite_eq_left hS]
      exact prod_eq_one (fun p hp => ite_eq_left (hS hp))
    · rw [ite_eq_right hS]
      obtain ⟨p, hpS, hpA⟩ := not_subset.mp hS
      exact prod_eq_zero hpS (ite_eq_right hpA)
  calc
    _ = ∑ S ∈ P.powerset, bernoulliSubsetMass P q S * ∏ p ∈ S, v p := by
      apply sum_congr rfl
      intro S _
      rw [hv]
      split_ifs <;> simp
    _ = ∏ p ∈ P, (1 - q p + q p * v p) := bernoulliSubsetMass_tilt P q v
    _ = ∏ p ∈ P, if p ∈ A then 1 else (1 - q p) := by
      apply prod_congr rfl
      intro p _
      dsimp [v]
      split_ifs <;> ring
    _ = _ := by
      rw [prod_ite]
      simp only [prod_const_one, one_mul]
      congr 1
      ext p
      simp

open Classical in
theorem primeProduct_small_bound (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    {z X : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    (∑ S ∈ P.powerset, if (∏ p ∈ S, p : ℕ) ≤ X then
      bernoulliSubsetMass P (fun p => z / p) S else 0) ≤
      primeNormalizer (P.filter (fun p => X < (p : ℝ))) z := by
  let A : Finset ℕ := P.filter (fun (p : ℕ) => (p : ℝ) ≤ X)
  have hq : ∀ p ∈ P, 0 ≤ z / (p : ℝ) ∧ z / (p : ℝ) ≤ 1 := by
    intro p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (hP p hp).pos
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (hP p hp).one_le
    exact ⟨div_nonneg hz hp0.le, (div_le_one hp0).mpr (hz1.trans hp1)⟩
  calc
    _ ≤ ∑ S ∈ P.powerset, if S ⊆ A then bernoulliSubsetMass P (fun p => z / p) S else 0 := by
      apply sum_le_sum
      intro S hSP
      have hS := mem_powerset.mp hSP
      by_cases hsmall : (∏ p ∈ S, p : ℕ) ≤ X
      · have hSA : S ⊆ A := by
          intro p hp
          have hprod : p ≤ ∏ q ∈ S, q := single_le_prod (fun q hq => (hP q (hS hq)).one_le) hp
          exact mem_filter.mpr ⟨hS hp, (by exact_mod_cast hprod : (p : ℝ) ≤ ∏ q ∈ S, q).trans hsmall⟩
        rw [ite_eq_left hsmall, ite_eq_left hSA]
      · rw [ite_eq_right hsmall]
        split_ifs
        · exact bernoulliSubsetMass_nonneg hS hq
        · rfl
    _ = ∏ p ∈ P \ A, (1 - z / (p : ℝ)) := bernoulliSubsetMass_subset_sum P A _
    _ = _ := by
      unfold primeNormalizer
      congr 1
      ext p
      simp [A]
      tauto

open Filter
open scoped Topology

open Classical in

theorem primeProduct_small_log_tail
    (hM : PublishedInputs.PrimeReciprocalMertensInput) {z : ℝ}
    (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ B : ℕ in atTop, ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
      (∑ S ∈ (auxiliaryPrimes B).powerset,
        if Real.log (∏ p ∈ S, p : ℕ) / B ≤ δ then
          bernoulliSubsetMass (auxiliaryPrimes B) (fun p => z / p) S else 0) ≤
        C * (δ + 1 / auxiliaryRatio B) ^ z := by
  obtain ⟨C, hC, hnormalizer⟩ := primeNormalizer_upper hM
  refine ⟨C, hC, ?_⟩
  have hN : ∀ᶠ B : ℕ in atTop, 2 ≤ auxiliaryCutoff B :=
    auxiliaryCutoff_tendsto.eventually (eventually_ge_atTop 2)
  filter_upwards [hN, auxiliaryCutoff_le_upper, eventually_gt_atTop 1] with B hNB hupper hB
  intro δ hδ hδ1
  have hBreal : (1 : ℝ) < B := by exact_mod_cast hB
  have hB0 : (0 : ℝ) < B := by linarith
  have hNreal : (2 : ℝ) ≤ auxiliaryCutoff B := by exact_mod_cast hNB
  let X := max (auxiliaryCutoff B : ℝ) (Real.exp (δ * B))
  have hX : 2 ≤ X := hNreal.trans (le_max_left _ _)
  have hXY : X ≤ auxiliaryUpper B := by
    apply max_le hupper
    apply Real.exp_le_exp.mpr
    nlinarith
  have hfilter : (auxiliaryPrimes B).filter (fun (p : ℕ) => Real.exp (δ * B) < (p : ℝ)) =
      largePrimeSet (auxiliaryUpper B) X := by
    ext p
    simp [auxiliaryPrimes, largePrimeSet, X, max_lt_iff, and_assoc]
  have hsmall := primeProduct_small_bound (auxiliaryPrimes B) (auxiliaryPrimes_prime B)
    (X := Real.exp (δ * B)) hz hz1
  rw [hfilter] at hsmall
  have hevent : (∑ S ∈ (auxiliaryPrimes B).powerset,
      if Real.log (∏ p ∈ S, p : ℕ) / B ≤ δ then
        bernoulliSubsetMass (auxiliaryPrimes B) (fun p => z / p) S else 0) =
      ∑ S ∈ (auxiliaryPrimes B).powerset, if (∏ p ∈ S, p : ℕ) ≤ Real.exp (δ * B) then
        bernoulliSubsetMass (auxiliaryPrimes B) (fun p => z / p) S else 0 := by
    apply sum_congr rfl
    intro S hS
    have hpos : (0 : ℝ) < (∏ p ∈ S, p : ℕ) := by
      exact_mod_cast prod_pos (fun p hp => (auxiliaryPrimes_prime B p (mem_powerset.mp hS hp)).pos)
    simp only [div_le_iff₀ hB0, Real.log_le_iff_le_exp hpos]
  have hloginv : Real.log (auxiliaryCutoff B) / (B : ℝ) = 1 / auxiliaryRatio B := by
    have hR := auxiliaryRatio_mul_log hB
    have hR0 : auxiliaryRatio B ≠ 0 := (auxiliaryRatio_pos hB).ne'
    field_simp
    nlinarith [hR]
  have hlogX : Real.log X ≤ Real.log (auxiliaryCutoff B) + δ * B := by
    by_cases h : (auxiliaryCutoff B : ℝ) ≤ Real.exp (δ * B)
    · dsimp only [X]
      rw [max_eq_right h, Real.log_exp]
      linarith [Real.log_natCast_nonneg (auxiliaryCutoff B)]
    · dsimp only [X]
      rw [max_eq_left (le_of_not_ge h)]
      nlinarith
  have hratio : Real.log X / Real.log (auxiliaryUpper B) ≤ δ + 1 / auxiliaryRatio B := by
    rw [auxiliaryUpper, Real.log_exp, ← hloginv]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * B)).mpr
    have hNlog := Real.log_natCast_nonneg (auxiliaryCutoff B)
    have hcancel : (Real.log (auxiliaryCutoff B) / (B : ℝ)) * B = Real.log (auxiliaryCutoff B) :=
      div_mul_cancel₀ _ hB0.ne'
    nlinarith
  have hlogX0 : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  have hlogY0 : 0 ≤ Real.log (auxiliaryUpper B) := by
    rw [auxiliaryUpper, Real.log_exp]
    positivity
  rw [hevent]
  exact hsmall.trans ((hnormalizer X (auxiliaryUpper B) z hX hXY hz hz1).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (div_nonneg hlogX0 hlogY0) hratio hz) hC.le))

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/RoughMeanNormalization.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Filter Finset
open scoped Topology

noncomputable def roughMeanNormalization (B : ℕ) (z : ℝ) : ℝ :=
  Real.log (auxiliaryCutoff B) * auxiliaryRatio B ^ (1 - z)

noncomputable def roughMeanProfile (c : ℕ → ℝ) (z : ℝ) (H B : ℕ) (s : ℝ) : ℝ :=
  ∑ j ∈ range (H + 1), scaledRoughCoefficient c z j B * s ^ (z - 1 - j)

theorem roughMeanNormalization_nonneg (B : ℕ) (z : ℝ) :
    0 ≤ roughMeanNormalization B z := by
  exact mul_nonneg (Real.log_natCast_nonneg _)
    (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg B)
      (mul_nonneg (by norm_num) (Real.log_natCast_nonneg B))) _)

theorem roughMeanNormalization_ratio {B : ℕ} (hB : 1 < B) (z : ℝ) :
    roughMeanNormalization B z / (B : ℝ) = 1 / auxiliaryRatio B ^ z := by
  have hR := auxiliaryRatio_pos hB
  have hmul := auxiliaryRatio_mul_log hB
  have hB0 : (B : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_zero_of_lt hB)
  have hrpow : auxiliaryRatio B ^ (1 - z) * auxiliaryRatio B ^ z = auxiliaryRatio B := by
    rw [← Real.rpow_add hR]
    simp
  unfold roughMeanNormalization
  apply (div_eq_div_iff hB0 (Real.rpow_pos_of_pos hR z).ne').mpr
  calc
    _ = Real.log (auxiliaryCutoff B) *
        (auxiliaryRatio B ^ (1 - z) * auxiliaryRatio B ^ z) := by ring
    _ = B := by rw [hrpow, mul_comm, hmul]
    _ = _ := by ring

theorem roughMeanNormalization_eventually_le {z : ℝ} (hz : 0 ≤ z) :
    ∀ᶠ B : ℕ in atTop, roughMeanNormalization B z ≤ B := by
  filter_upwards [auxiliaryRatio_tendsto.eventually_ge_atTop 1, eventually_gt_atTop 1]
    with B hR hB
  have hp : auxiliaryRatio B ^ (1 - z) ≤ auxiliaryRatio B := by
    simpa using Real.rpow_le_rpow_of_exponent_le hR (show 1 - z ≤ 1 by linarith)
  calc
    _ ≤ Real.log (auxiliaryCutoff B) * auxiliaryRatio B :=
      mul_le_mul_of_nonneg_left hp (Real.log_natCast_nonneg _)
    _ = B := by rw [mul_comm, auxiliaryRatio_mul_log hB]

theorem roughMeanNormalization_quotient_tendsto
    (hM : PublishedInputs.PrimeReciprocalMertensInput) {z : ℝ}
    (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    Tendsto (fun B => roughMeanNormalization B z /
      (primeNormalizer (auxiliaryPrimes B) z * B)) atTop (𝓝 ((4 : ℝ) ^ z)) := by
  have hlim := (auxiliary_primeNormalizer_tendsto hM hz hz1).inv₀
    (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) (-z)).ne'
  have heq : (fun B => (primeNormalizer (auxiliaryPrimes B) z * auxiliaryRatio B ^ z)⁻¹) =ᶠ[atTop]
      (fun B => roughMeanNormalization B z / (primeNormalizer (auxiliaryPrimes B) z * B)) := by
    filter_upwards [eventually_gt_atTop 1] with B hB
    conv_rhs => rw [mul_comm (primeNormalizer (auxiliaryPrimes B) z)]
    rw [div_mul_eq_div_div, roughMeanNormalization_ratio hB]
    ring
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4)] at hlim
  simpa only [inv_inv] using hlim.congr' heq

theorem roughMeanProfile_eq (c : ℕ → ℝ) (z : ℝ) (H B : ℕ) {s : ℝ}
    (hB : 0 < B) (hs : 0 < s) :
    roughMeanProfile c z H B s = (B : ℝ) * primeNormalizer (auxiliaryPrimes B) z *
      ∑ j ∈ range (H + 1), roughCoefficient c (Nat.primesLE (auxiliaryCutoff B)) z j *
        ((B : ℝ) * s) ^ (z - 1 - j) := by
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  unfold roughMeanProfile scaledRoughCoefficient
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  rw [Real.mul_rpow hB0.le hs.le]
  have he : (B : ℝ) ^ (z - j) = B * (B : ℝ) ^ (z - 1 - j) := by
    rw [show z - (j : ℝ) = 1 + (z - 1 - j) by ring, Real.rpow_add hB0, Real.rpow_one]
  rw [he]
  ring

theorem roughMeanProfile_eventually_bounded
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput)
    (c : ℕ → ℝ) {z δ : ℝ} (hc : c 0 = squarefreeLeadingConstant z)
    (hz : 0 < z) (hzhalf : z ≤ 1 / 2) (hδ : 0 < δ) (H : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ B : ℕ in atTop, ∀ s : ℝ, δ ≤ s →
      |roughMeanProfile c z H B s| ≤ M := by
  let k := (4 : ℝ) ^ (-z) * (Real.exp (-Real.eulerMascheroniConstant * z) / Real.Gamma z)
  let b := fun j : ℕ => if j = 0 then k else 0
  have hcoef (j : ℕ) : Tendsto (fun B => scaledRoughCoefficient c z j B) atTop (𝓝 (b j)) := by
    cases j with
    | zero => exact scaledRoughCoefficient_zero_tendsto hM hMP c hc hz (by linarith)
    | succ j => simpa [b] using scaledRoughCoefficient_succ_tendsto hM c hz.le hzhalf j
  have hunif := finite_power_uniform (range (H + 1)) (fun j => z - 1 - j) b
    (fun B j => scaledRoughCoefficient c z j B) hδ
    (fun j _ => by linarith [Nat.cast_nonneg (α := ℝ) j]) (fun j _ => hcoef j)
  have hlimit : TendstoUniformlyOn (roughMeanProfile c z H) (fun s => k * s ^ (z - 1))
      atTop (Set.Ici δ) := by
    change TendstoUniformlyOn (fun B s => ∑ j ∈ range (H + 1),
      scaledRoughCoefficient c z j B * s ^ (z - 1 - j)) _ _ _
    simpa [b] using hunif
  refine ⟨|k| * δ ^ (z - 1) + 1, by positivity, ?_⟩
  exact uniform_power_eventually_bounded hδ (by linarith) hlimit

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/RoughMeanBounds.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Filter Finset
open scoped Topology


theorem rough_normalized_mean_bound
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput) {z δ : ℝ}
    (hz : z = 1 / 4 ∨ z = 1 / 2) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ B : ℕ in atTop, ∀ Y : ℝ,
      9 ≤ Y → δ * B ≤ Real.log Y →
      roughMeanNormalization B z *
        roughSquarefreeSummatory (Nat.primesLE (auxiliaryCutoff B)) z Y ≤ C * Y := by
  have hzpos : 0 < z := by rcases hz with rfl | rfl <;> norm_num
  have hzhalf : z ≤ 1 / 2 := by rcases hz with rfl | rfl <;> norm_num
  obtain ⟨c, hc, _, H, K, hK, hexp⟩ := moving_rough_auxiliary_expansion hSD hM hz 1
  obtain ⟨M, hM0, hprof⟩ := roughMeanProfile_eventually_bounded hM hMP c hc hzpos hzhalf hδ H
  let J : ℝ := (4 : ℝ) ^ z + 1
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hquot : ∀ᶠ B : ℕ in atTop,
      |roughMeanNormalization B z / (primeNormalizer (auxiliaryPrimes B) z * B)| ≤ J := by
    have h := (roughMeanNormalization_quotient_tendsto hM hzpos.le (by linarith : z ≤ 1)).abs
    simpa only [abs_of_pos (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) z)] using
      h.eventually (eventually_le_nhds (lt_add_one |(4 : ℝ) ^ z|))
  have hlow : ∀ᶠ B : ℕ in atTop, (B : ℝ) ^ (-(11 / 100 : ℝ)) ≤ δ :=
    ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 11 / 100)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_le_nhds hδ)
  refine ⟨K + J * M, by positivity, ?_⟩
  filter_upwards [hexp, hprof, hquot, hlow, roughMeanNormalization_eventually_le hzpos.le,
    eventually_gt_atTop 1] with B hexpB hprofB hquotB hlowB hnorm hB
  intro Y hY hlog
  have hB0 : (0 : ℝ) < B := by exact_mod_cast (lt_trans Nat.zero_lt_one hB)
  have hBnat : 0 < B := lt_trans Nat.zero_lt_one hB
  have hY0 : 0 ≤ Y := by linarith
  have hs : δ ≤ Real.log Y / B := (le_div_iff₀ hB0).mpr hlog
  have hs0 : 0 < Real.log Y / B := hδ.trans_le hs
  have hpower : (B : ℝ) ^ (89 / 100 : ℝ) ≤ Real.log Y := by
    have hmul := mul_le_mul_of_nonneg_left hlowB hB0.le
    have heq : (B : ℝ) * (B : ℝ) ^ (-(11 / 100 : ℝ)) = (B : ℝ) ^ (89 / 100 : ℝ) := by
      calc
        _ = (B : ℝ) ^ (1 : ℝ) * (B : ℝ) ^ (-(11 / 100 : ℝ)) := by rw [Real.rpow_one]
        _ = (B : ℝ) ^ ((1 : ℝ) + -(11 / 100 : ℝ)) := (Real.rpow_add hB0 _ _).symm
        _ = _ := by norm_num
    rw [heq] at hmul
    exact hmul.trans (by simpa [mul_comm] using hlog)
  have herror := hexpB Y hpower hY
  have hQ : primeNormalizer (auxiliaryPrimes B) z ≠ 0 := by
    apply ne_of_gt
    unfold primeNormalizer
    apply prod_pos
    intro p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (auxiliaryPrimes_prime B p hp).pos
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (auxiliaryPrimes_prime B p hp).two_le
    exact sub_pos.mpr ((div_lt_one hp0).mpr (by linarith))
  let T := Y * ∑ j ∈ range (H + 1),
    roughCoefficient c (Nat.primesLE (auxiliaryCutoff B)) z j * (Real.log Y) ^ (z - 1 - j)
  have hmodel : roughMeanNormalization B z * T = Y *
      (roughMeanNormalization B z / (primeNormalizer (auxiliaryPrimes B) z * B)) *
        roughMeanProfile c z H B (Real.log Y / B) := by
    rw [roughMeanProfile_eq c z H B hBnat hs0, mul_div_cancel₀ _ hB0.ne']
    dsimp [T]
    field_simp
  have hmodelBound : |roughMeanNormalization B z * T| ≤ Y * (J * M) := by
    rw [hmodel, abs_mul, abs_mul, abs_of_nonneg hY0]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul hquotB (hprofB _ hs) (abs_nonneg _) hJ) hY0
  have herrorBound : |roughMeanNormalization B z *
      (roughSquarefreeSummatory (Nat.primesLE (auxiliaryCutoff B)) z Y - T)| ≤ K * Y := by
    rw [abs_mul, abs_of_nonneg (roughMeanNormalization_nonneg B z)]
    calc
      _ ≤ roughMeanNormalization B z * (K * Y * (B : ℝ) ^ (-(1 : ℝ))) :=
        mul_le_mul_of_nonneg_left herror (roughMeanNormalization_nonneg B z)
      _ ≤ (B : ℝ) * (K * Y * (B : ℝ) ^ (-(1 : ℝ))) :=
        mul_le_mul_of_nonneg_right hnorm (by positivity)
      _ = _ := by rw [Real.rpow_neg_one]; field_simp
  calc
    _ = roughMeanNormalization B z *
        (roughSquarefreeSummatory (Nat.primesLE (auxiliaryCutoff B)) z Y - T) +
        roughMeanNormalization B z * T := by ring
    _ ≤ |roughMeanNormalization B z *
        (roughSquarefreeSummatory (Nat.primesLE (auxiliaryCutoff B)) z Y - T)| +
        |roughMeanNormalization B z * T| := add_le_add (le_abs_self _) (le_abs_self _)
    _ ≤ K * Y + Y * (J * M) := add_le_add herrorBound hmodelBound
    _ = _ := by ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/PrimePairSieveCount.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset

noncomputable def primePairCount (Q h : ℕ) : ℕ := by
  classical
  exact ((Ico 0 (Q+1)).filter (fun n => n.Prime ∧ (n+h).Prime)).card


theorem primePair_count_sieve_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ Q Z h : ℕ, 3 ≤ Z → 0 < h →
      (primePairCount Q h:ℝ) ≤
        C*(Q+1:ℝ)*((h:ℝ)/h.totient)*
          (∏ p ∈ (Nat.primesLE Z).filter (fun p => 3 < p), (1-1/(p:ℝ)))^2 +
        2*(Z+1:ℝ)*(Z:ℝ)^2+(Z+1:ℝ) := by
  classical
  obtain ⟨C,hC,hbound⟩ := weighted_interval_sieve_polynomial fordUpperSieveInput
    primeReciprocalMertensInput (k := 2) (by norm_num)
  refine ⟨C,hC,?_⟩
  intro Q Z h hZ hh
  let P := (Nat.primesLE Z).filter (fun p => 3 < p)
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime ∧ p ≤ Z ∧ 2*2 ≤ p := by
    obtain ⟨hps,hp3⟩ := mem_filter.mp hp
    obtain ⟨hpZ,hprime⟩ := Nat.mem_primesLE.mp hps
    exact ⟨hprime,hpZ,by omega⟩
  let A := fun p => primePairRoots p h
  let w := fun n => ∏ p ∈ rootEvents P A n, (0:ℝ)
  have hw (n : ℕ) : 0 ≤ w n := prod_nonneg (fun _ _ => le_rfl)
  have hsurvive (n : ℕ) (hn : n.Prime) (hnh : (n+h).Prime) (hZn : Z < n) :
      rootEvents P A n = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hpP,hroot⟩ := mem_filter.mp hp
    have hprime := (hP p hpP).1
    have hpZ := (hP p hpP).2.1
    rcases (primePairRoots_mem p h n).mp hroot with hd | hd
    · have he := (Nat.prime_dvd_prime_iff_eq hprime hn).mp hd
      omega
    · have he := (Nat.prime_dvd_prime_iff_eq hprime hnh).mp hd
      omega
  have hpoint (n : ℕ) :
      (if n.Prime ∧ (n+h).Prime then (1:ℝ) else 0) ≤
        (if n ≤ Z then (1:ℝ) else 0)+w n := by
    by_cases hp : n.Prime ∧ (n+h).Prime
    · by_cases hnZ : n ≤ Z
      · simpa only [ite_eq_left hp,ite_eq_left hnZ] using le_add_of_nonneg_right (hw n)
      · have he := hsurvive n hp.1 hp.2 (by omega)
        simp [hp,hnZ,w,he]
    · simpa only [ite_eq_right hp] using add_nonneg (by split_ifs <;> norm_num) (hw n)
  have hsmall : (∑ n ∈ Ico 0 (Q+1), if n ≤ Z then (1:ℝ) else 0) ≤ (Z+1:ℝ) := by
    rw [sum_boole]
    have hs : (Ico 0 (Q+1)).filter (fun n => n ≤ Z) ⊆ Icc 0 Z := by
      intro n hn
      exact mem_Icc.mpr ⟨Nat.zero_le _,(mem_filter.mp hn).2⟩
    exact_mod_cast (show ((Ico 0 (Q+1)).filter (fun n => n ≤ Z)).card ≤ Z+1 by simpa using card_le_card hs)
  have hcount : (primePairCount Q h:ℝ) ≤ (Z+1:ℝ)+(∑ n ∈ Ico 0 (Q+1), w n) := by
    calc
      _ = ∑ n ∈ Ico 0 (Q+1), if n.Prime ∧ (n+h).Prime then (1:ℝ) else 0 := by
        simp [primePairCount]
      _ ≤ ∑ n ∈ Ico 0 (Q+1), ((if n ≤ Z then (1:ℝ) else 0)+w n) :=
        sum_le_sum (fun n _ => hpoint n)
      _ = (∑ n ∈ Ico 0 (Q+1), if n ≤ Z then (1:ℝ) else 0)+(∑ n ∈ Ico 0 (Q+1), w n) := sum_add_distrib
      _ ≤ _ := add_le_add hsmall le_rfl
  have hsieve := hbound P A (fun _ => 0) 0 (Q+1) Z (by omega) (by omega) hP
    (fun p _ => by simp [A,primePairRoots_card]; split_ifs <;> omega)
    (fun _ _ => by norm_num)
  simp only [Nat.cast_zero,sub_zero,mul_zero,add_zero] at hsieve
  have hdensity := primePair_local_product_bound (fun p hp => (hP p hp).1) hh
  have hmult := mul_le_mul_of_nonneg_left hdensity (show 0 ≤ C*(Q+1:ℝ) by positivity)
  change (∑ n ∈ Ico 0 (Q+1), w n) ≤ _ at hsieve
  dsimp only [A] at hsieve
  change (∏ p ∈ P, _) ≤ _ at hdensity
  push_cast at hsieve
  dsimp only [P] at hmult hsieve
  nlinarith

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/PrimePairSieveProduct.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset

lemma primePair_sieve_product_bound : ∃ A : ℝ, 0 < A ∧ ∀ Z : ℕ, 3 ≤ Z →
    (∏ p ∈ (Nat.primesLE Z).filter (fun p => 3 < p), (1-1/(p:ℝ))) ≤ A/Real.log Z := by
  obtain ⟨A,hA,hbound⟩ := primeNormalizer_upper primeReciprocalMertensInput
  refine ⟨A*Real.log 3,by positivity,?_⟩
  intro Z hZ
  have he : largePrimeSet (Z:ℝ) 3 = (Nat.primesLE Z).filter (fun p => 3 < p) := by
    ext p
    simp only [largePrimeSet,Nat.floor_natCast,mem_filter]
    exact and_congr_right (fun _ => by exact_mod_cast (Iff.rfl : 3 < p ↔ 3 < p))
  have hh := hbound 3 Z 1 (by norm_num) (by exact_mod_cast hZ) (by norm_num) (by norm_num)
  simpa only [primeNormalizer,he,Real.rpow_one,mul_div_assoc] using hh

theorem primePair_count_sieve_log_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ Q Z h : ℕ, 3 ≤ Z → 0 < h →
      (primePairCount Q h:ℝ) ≤
        C*(Q+1:ℝ)*((h:ℝ)/h.totient)/(Real.log Z)^2 +
        2*(Z+1:ℝ)*(Z:ℝ)^2+(Z+1:ℝ) := by
  obtain ⟨C,hC,hbound⟩ := primePair_count_sieve_bound
  obtain ⟨A,hA,hproduct⟩ := primePair_sieve_product_bound
  refine ⟨C*A^2,by positivity,?_⟩
  intro Q Z h hZ hh
  have hlog : 0 < Real.log Z := Real.log_pos (by exact_mod_cast (show 1 < Z by omega))
  have hprod0 : 0 ≤ ∏ p ∈ (Nat.primesLE Z).filter (fun p => 3 < p), (1-1/(p:ℝ)) := by
    apply prod_nonneg
    intro p hp
    have hp3 : (3:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2
    exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))
  have hsq := (sq_le_sq₀ hprod0 (by positivity : 0 ≤ A/Real.log Z)).mpr (hproduct Z hZ)
  calc
    _ ≤ C*(Q+1:ℝ)*((h:ℝ)/h.totient)*
        (∏ p ∈ (Nat.primesLE Z).filter (fun p => 3 < p), (1-1/(p:ℝ)))^2 +
        2*(Z+1:ℝ)*(Z:ℝ)^2+(Z+1:ℝ) := hbound Q Z h hZ hh
    _ ≤ C*(Q+1:ℝ)*((h:ℝ)/h.totient)*(A/Real.log Z)^2 +
        2*(Z+1:ℝ)*(Z:ℝ)^2+(Z+1:ℝ) := by
      gcongr
    _ = _ := by ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/PrimePairSieveScale.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Filter
open scoped Topology

theorem primePair_sieve_scale : ∀ᶠ X : ℝ in atTop, ∃ Z : ℕ,
    3 ≤ Z ∧ Real.log X/8 ≤ Real.log Z ∧
      2*(Z+1:ℝ)*(Z:ℝ)^2+(Z+1:ℝ) ≤ X/(Real.log X)^2 := by
  have hpower := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).eventually_ge_atTop 4
  have hsmall := (log_power_div_power_tendsto_zero 2 (by norm_num : (0:ℝ) < 1/4)).const_mul 6
  simp only [mul_zero] at hsmall
  filter_upwards [hpower,Real.tendsto_log_atTop.eventually_ge_atTop (8*Real.log 2),
    hsmall.eventually (eventually_le_nhds (by norm_num : (0:ℝ) < 1)),eventually_ge_atTop (2:ℝ)]
    with X hp hl he hX
  have hX0 : 0 < X := by linarith
  have hlog : 0 < Real.log X := Real.log_pos (by linarith)
  let Z : ℕ := ⌊X^(1/4:ℝ)⌋₊
  have hZle : (Z:ℝ) ≤ X^(1/4:ℝ) := Nat.floor_le (by positivity)
  have hZlt : X^(1/4:ℝ) < (Z:ℝ)+1 := Nat.lt_floor_add_one _
  have hZ3 : 3 ≤ Z := by
    apply (Nat.le_floor_iff (by positivity : 0 ≤ X^(1/4:ℝ))).mpr
    norm_num
    linarith
  have hZhalf : X^(1/4:ℝ)/2 ≤ (Z:ℝ) := by linarith
  have hlogZ : Real.log X/8 ≤ Real.log Z := by
    have hh := Real.log_le_log (by positivity : 0 < X^(1/4:ℝ)/2) hZhalf
    rw [Real.log_div (by positivity) (by norm_num),Real.log_rpow hX0] at hh
    linarith
  refine ⟨Z,hZ3,hlogZ,?_⟩
  have hpow3 : (X^(1/4:ℝ))^3 = X^(3/4:ℝ) := by
    rw [←Real.rpow_mul_natCast hX0.le]
    norm_num
  have hpowle : X^(1/4:ℝ) ≤ X^(3/4:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hpoly : 2*(Z+1:ℝ)*(Z:ℝ)^2+(Z+1:ℝ) ≤ 6*X^(3/4:ℝ) := by
    have hZ0 : (0:ℝ) ≤ Z := Nat.cast_nonneg _
    have hh : (Z:ℝ)+1 ≤ 2*X^(1/4:ℝ) := by linarith
    calc
      _ ≤ 2*(2*X^(1/4:ℝ))*(X^(1/4:ℝ))^2+2*X^(1/4:ℝ) := by gcongr
      _ = 4*X^(3/4:ℝ)+2*X^(1/4:ℝ) := by rw [←hpow3]; ring
      _ ≤ _ := by linarith
  have he' : 6*(Real.log X)^2 ≤ X^(1/4:ℝ) := by
    apply (div_le_one (by positivity : 0 < X^(1/4:ℝ))).mp
    simpa only [Real.rpow_two,mul_div_assoc] using he
  have hmul : X^(1/4:ℝ)*X^(3/4:ℝ) = X := by rw [←Real.rpow_add hX0]; norm_num
  apply hpoly.trans
  apply (le_div_iff₀ (sq_pos_of_pos hlog)).mpr
  have hh := mul_le_mul_of_nonneg_right he' (Real.rpow_nonneg hX0.le (3/4))
  rw [hmul] at hh
  nlinarith

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/PrimePairUpperBound.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Filter Finset
open scoped Topology


theorem primePair_count_log_bound : ∃ C : ℝ, 0 < C ∧
    ∀ᶠ Q : ℕ in atTop, ∀ h : ℕ, 0 < h →
      (primePairCount Q h:ℝ) ≤ C*((h:ℝ)/h.totient)*(Q:ℝ)/(Real.log Q)^2 := by
  obtain ⟨C,hC,hbound⟩ := primePair_count_sieve_log_bound
  refine ⟨128*C+1,by positivity,?_⟩
  have hscale := tendsto_natCast_atTop_atTop.eventually primePair_sieve_scale
  filter_upwards [hscale,eventually_ge_atTop 2] with Q hscale hQ
  intro h hh
  obtain ⟨Z,hZ,hlogZ,herr⟩ := hscale
  have hQR : (2:ℝ) ≤ Q := by exact_mod_cast hQ
  have hQ0 : (0:ℝ) < Q := by linarith
  have hlogQ : 0 < Real.log Q := Real.log_pos (by linarith)
  have hlogZ0 : 0 < Real.log Z := Real.log_pos (by exact_mod_cast (show 1 < Z by omega))
  have hφ : (0:ℝ) < h.totient := by exact_mod_cast (Nat.totient_pos.mpr hh)
  have hw : 1 ≤ (h:ℝ)/h.totient := (one_le_div hφ).mpr (by exact_mod_cast Nat.totient_le h)
  have hrecip : 1/(Real.log Z)^2 ≤ 64/(Real.log Q)^2 := by
    apply (div_le_div_iff₀ (sq_pos_of_pos hlogZ0) (sq_pos_of_pos hlogQ)).mpr
    nlinarith
  have hmain : C*(Q+1:ℝ)*((h:ℝ)/h.totient)/(Real.log Z)^2 ≤
      128*C*((h:ℝ)/h.totient)*(Q:ℝ)/(Real.log Q)^2 := by
    calc
      _ = C*(Q+1:ℝ)*((h:ℝ)/h.totient)*(1/(Real.log Z)^2) := by ring
      _ ≤ C*(2*(Q:ℝ))*((h:ℝ)/h.totient)*(64/(Real.log Q)^2) := by
        gcongr
        linarith
      _ = _ := by ring
  have herr' : 2*(Z+1:ℝ)*(Z:ℝ)^2+(Z+1:ℝ) ≤
      ((h:ℝ)/h.totient)*(Q:ℝ)/(Real.log Q)^2 := by
    exact herr.trans (by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      nlinarith)
  have hb := hbound Q Z h hZ hh
  calc
    _ ≤ C*(Q+1:ℝ)*((h:ℝ)/h.totient)/(Real.log Z)^2 +
        (2*(Z+1:ℝ)*(Z:ℝ)^2+(Z+1:ℝ)) := by linarith
    _ ≤ 128*C*((h:ℝ)/h.totient)*(Q:ℝ)/(Real.log Q)^2 +
        ((h:ℝ)/h.totient)*(Q:ℝ)/(Real.log Q)^2 := add_le_add hmain herr'
    _ = _ := by ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/PrimePairAllCutoffs.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Filter Finset

theorem primePair_count_le (Q h : ℕ) : primePairCount Q h ≤ Q+1 := by
  classical
  exact (card_filter_le _ _).trans_eq (by simp)

theorem primePair_upper_sieve : ∃ C : ℝ, 0 < C ∧
    ∀ Q h : ℕ, 2 ≤ Q → 0 < h →
      (primePairCount Q h:ℝ) ≤ C*((h:ℝ)/h.totient)*(Q:ℝ)/(Real.log Q)^2 := by
  obtain ⟨C,hC,hbound⟩ := primePair_count_log_bound
  obtain ⟨Q₀,hQ₀⟩ := eventually_atTop.mp hbound
  let K : ℕ := max 2 Q₀
  let D : ℝ := C+2*(Real.log K)^2
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D,hD,?_⟩
  intro Q h hQ hh
  have hφ : (0:ℝ) < h.totient := by exact_mod_cast Nat.totient_pos.mpr hh
  have hw : 1 ≤ (h:ℝ)/h.totient := (one_le_div hφ).mpr (by exact_mod_cast Nat.totient_le h)
  have hlogQ : 0 < Real.log Q := Real.log_pos (by exact_mod_cast (show 1 < Q by omega))
  have hQR : (0:ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
  by_cases hlarge : K ≤ Q
  · have hb := hQ₀ Q ((le_max_right _ _).trans hlarge) h hh
    apply hb.trans
    have hCD : C ≤ D := by
      dsimp [D]
      exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (sq_nonneg _))
    gcongr
  · have hQK : (Q:ℝ) ≤ K := by exact_mod_cast (Nat.le_of_lt (lt_of_not_ge hlarge))
    have hlogK : 0 ≤ Real.log K := Real.log_nonneg (by exact_mod_cast (show 1 ≤ K by dsimp [K]; omega))
    have hlogle := Real.log_le_log hQR hQK
    have hsq : 2*(Real.log Q)^2 ≤ D := by dsimp [D]; nlinarith
    have hcoef : 2*(Real.log Q)^2 ≤ D*((h:ℝ)/h.totient) :=
      hsq.trans (le_mul_of_one_le_right hD.le hw)
    calc
      (primePairCount Q h:ℝ) ≤ Q+1 := by exact_mod_cast primePair_count_le Q h
      _ ≤ 2*(Q:ℝ) := by
        have hQr : (2:ℝ) ≤ Q := by exact_mod_cast hQ
        linarith
      _ ≤ _ := by
        apply (le_div_iff₀ (sq_pos_of_pos hlogQ)).mpr
        nlinarith [mul_le_mul_of_nonneg_right hcoef hQR.le]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/PrimePairCorrelations.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset

lemma even_kernel_pair_sum (P : Finset ℕ) (K : ℤ → ℝ)
    (hK : ∀ h, K (-h) = K h) :
    (∑ p ∈ P, ∑ r ∈ P, K ((r:ℤ)-p)) =
      (P.card:ℝ)*K 0 + 2*(∑ p ∈ P, ∑ r ∈ P, if p < r then K ((r:ℤ)-p) else 0) := by
  classical
  have hpoint (p r : ℕ) : K ((r:ℤ)-p) =
      (if p = r then K 0 else 0) +
      (if p < r then K ((r:ℤ)-p) else 0) +
      (if r < p then K ((r:ℤ)-p) else 0) := by
    rcases lt_trichotomy p r with h | h | h
    · simp [h,ne_of_lt h,not_lt_of_ge h.le]
    · subst r
      simp
    · simp [h,ne_of_gt h,not_lt_of_ge h.le]
  have hsym : (∑ p ∈ P, ∑ r ∈ P, if r < p then K ((r:ℤ)-p) else 0) =
      ∑ p ∈ P, ∑ r ∈ P, if p < r then K ((r:ℤ)-p) else 0 := by
    rw [sum_comm]
    apply sum_congr rfl
    intro p hp
    apply sum_congr rfl
    intro r hr
    rw [show (p:ℤ)-r = -((r:ℤ)-p) by ring,hK]
  calc
    _ = ∑ p ∈ P, ∑ r ∈ P,
        ((if p = r then K 0 else 0) +
        (if p < r then K ((r:ℤ)-p) else 0) +
        (if r < p then K ((r:ℤ)-p) else 0)) := by
      exact sum_congr rfl (fun p _ => sum_congr rfl (fun r _ => hpoint p r))
    _ = _ := by
      simp only [sum_add_distrib]
      rw [hsym]
      simp
      ring

lemma prime_positive_difference_sum_le (P : Finset ℕ) (Q X : ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≤ Q)
    (hspan : ∀ p ∈ P, ∀ r ∈ P, r-p ≤ X) (K : ℕ → ℝ) (hK : ∀ h, 0 ≤ K h) :
    (∑ p ∈ P, ∑ r ∈ P, if p < r then K (r-p) else 0) ≤
      ∑ h ∈ Icc 1 X, (primePairCount Q h:ℝ)*K h := by
  classical
  let T := (P ×ˢ P).filter (fun pr => pr.1 < pr.2)
  let e := fun pr : ℕ × ℕ => (pr.2-pr.1,pr.1)
  let g := fun hp : ℕ × ℕ => if hp.2.Prime ∧ (hp.2+hp.1).Prime then K hp.1 else 0
  have hT : (∑ p ∈ P, ∑ r ∈ P, if p < r then K (r-p) else 0) =
      ∑ pr ∈ T, K (pr.2-pr.1) := by
    simp only [T,sum_filter,sum_product]
  have hi : Set.InjOn e T := by
    intro pr hpr qr hqr he
    change pr ∈ T at hpr
    change qr ∈ T at hqr
    obtain ⟨hp,hr,hlt⟩ := by simpa only [T,mem_filter,mem_product,and_assoc] using hpr
    obtain ⟨hq,hs,hlt'⟩ := by simpa only [T,mem_filter,mem_product,and_assoc] using hqr
    dsimp [e] at he
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    exact Prod.ext h2 (by omega)
  have himage : T.image e ⊆ (Icc 1 X) ×ˢ (Ico 0 (Q+1)) := by
    intro hp hhp
    obtain ⟨⟨p,r⟩,hpr,rfl⟩ := mem_image.mp hhp
    obtain ⟨hp,hr,hlt⟩ := by simpa only [T,mem_filter,mem_product,and_assoc] using hpr
    obtain ⟨_,hpQ⟩ := hP p hp
    obtain ⟨_,hrQ⟩ := hP r hr
    have hd := hspan p hp r hr
    simp only [e,mem_product,mem_Icc,mem_Ico]
    omega
  have hterm (pr : ℕ × ℕ) (hpr : pr ∈ T) : K (pr.2-pr.1) ≤ g (e pr) := by
    obtain ⟨hp,hr,hlt⟩ := by simpa only [T,mem_filter,mem_product,and_assoc] using hpr
    have heq : pr.1+(pr.2-pr.1) = pr.2 := Nat.add_sub_of_le hlt.le
    simp [g,e,heq,(hP _ hp).1,(hP _ hr).1]
  rw [hT]
  apply (sum_le_sum_of_injOn e hi himage hterm (fun hp _ _ => by
    dsimp [g]; split_ifs <;> simp_all)).trans_eq
  rw [sum_product]
  apply sum_congr rfl
  intro h hh
  change (∑ p ∈ Ico 0 (Q+1), if p.Prime ∧ (p+h).Prime then K h else 0) = _
  rw [←sum_filter]
  simp [primePairCount]


theorem prime_even_kernel_bound : ∃ C : ℝ, 0 < C ∧
    ∀ (Q X : ℕ) (P : Finset ℕ), 2 ≤ Q →
    (∀ p ∈ P, p.Prime ∧ p ≤ Q) →
    (∀ p ∈ P, ∀ r ∈ P, r-p ≤ X) → ∀ K : ℤ → ℝ,
    (∀ h, 0 ≤ K h) → (∀ h, K (-h) = K h) →
    (∑ p ∈ P, ∑ r ∈ P, K ((r:ℤ)-p)) ≤
      (P.card:ℝ)*K 0 + 2*C*(Q:ℝ)/(Real.log Q)^2 *
        ∑ h ∈ Icc 1 X, ((h:ℝ)/h.totient)*K h := by
  obtain ⟨C,hC,hbound⟩ := primePair_upper_sieve
  refine ⟨C,hC,?_⟩
  intro Q X P hQ hP hspan K hK hsym
  rw [even_kernel_pair_sum P K hsym]
  have hcast (p r : ℕ) (h : p < r) : ((r-p:ℕ):ℤ) = (r:ℤ)-p :=
    Int.ofNat_sub h.le
  have hupper := prime_positive_difference_sum_le P Q X hP hspan
    (fun h => K h) (fun h => hK h)
  have heq : (∑ p ∈ P, ∑ r ∈ P, if p < r then K ((r-p:ℕ):ℤ) else 0) =
      ∑ p ∈ P, ∑ r ∈ P, if p < r then K ((r:ℤ)-p) else 0 := by
    apply sum_congr rfl
    intro p hp
    apply sum_congr rfl
    intro r hr
    split_ifs with h
    · rw [hcast p r h]
    · rfl
  rw [heq] at hupper
  have hweighted : (∑ h ∈ Icc 1 X, (primePairCount Q h:ℝ)*K h) ≤
      C*(Q:ℝ)/(Real.log Q)^2 * ∑ h ∈ Icc 1 X, ((h:ℝ)/h.totient)*K h := by
    rw [mul_sum]
    apply sum_le_sum
    intro h hh
    have hhpos : 0 < h := (mem_Icc.mp hh).1
    have hb := mul_le_mul_of_nonneg_right (hbound Q h hQ hhpos) (hK h)
    convert hb using 1
    ring
  have hs := hupper.trans hweighted
  calc
    _ ≤ (P.card:ℝ)*K 0 + 2*(C*(Q:ℝ)/(Real.log Q)^2 *
        ∑ h ∈ Icc 1 X, ((h:ℝ)/h.totient)*K h) :=
      (add_le_add) le_rfl (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 2))
    _ = _ := by ring

end JointDickman

end OAI

end
