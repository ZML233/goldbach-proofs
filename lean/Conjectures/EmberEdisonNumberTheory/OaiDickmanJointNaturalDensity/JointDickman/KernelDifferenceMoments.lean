import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.PrimeLogMeasure
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.UnsmoothingPowerBound
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.ShortIntervalConsequences
import Mathlib.Logic.Equiv.Prod

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/CorrectionMoments.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Finset

noncomputable def correctionLogTerm (E : Finset ℕ) (z : ℝ) (k n : ℕ) : ℝ :=
  smoothCorrection E z n / (n : ℝ) * (Real.log n) ^ k

noncomputable def correctionLogMoment (E : Finset ℕ) (z : ℝ) (k : ℕ) : ℝ :=
  ∑' n, correctionLogTerm E z k n

theorem correctionLogTerm_norm (E : Finset ℕ) (z : ℝ) (k n : ℕ) :
    ‖correctionLogTerm E z k n‖ =
      |smoothCorrection E z n| / (n : ℝ) * (Real.log n) ^ k := by
  rw [correctionLogTerm, Real.norm_eq_abs, abs_mul, abs_div,
    abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n),
    abs_of_nonneg (pow_nonneg (Real.log_natCast_nonneg n) k)]

theorem correctionLogTerm_summable (E : Finset ℕ) {z : ℝ}
    (hz : 0 ≤ z) (hz1 : z < 1) (k : ℕ) :
    Summable (fun n => ‖correctionLogTerm E z k n‖) := by
  have hbase := (smoothCorrection_abs_hasSum E hz hz1 (by norm_num : (0 : ℝ) ≤ 1 / 2)).summable
  have hdom : Summable (fun n => ((k.factorial : ℝ) / (1 / 2 : ℝ) ^ k) *
      (|smoothCorrection E z n| / (n : ℝ) ^ (1 - (1 / 2 : ℝ)))) := by
    simpa only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using
      hbase.mul_left ((k.factorial : ℝ) / (1 / 2 : ℝ) ^ k)
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hdom
  intro n
  rw [correctionLogTerm_norm]
  simpa using smoothCorrection_log_moment_le E {n} k z (by norm_num : (0 : ℝ) < 1 / 2)

theorem correctionLogMoment_zero (E : Finset ℕ) {z : ℝ} (hz : |z| < 1) :
    correctionLogMoment E z 0 =
      ∏ p ∈ E with p.Prime, (1 + z / (p : ℝ))⁻¹ := by
  simpa [correctionLogMoment, correctionLogTerm] using
    (smoothCorrection_zeroth_moment E hz).tsum_eq


theorem correctionLogMoment_bound
    (hM : PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ A : ℝ, 0 < A ∧ ∀ (P : ℕ) (z : ℝ) (k : ℕ),
      2 ≤ P → 1 ≤ Real.log P → 0 ≤ z → z ≤ 1 / 2 →
      |correctionLogMoment (Nat.primesLE P) z k| ≤
        A * (k.factorial : ℝ) * (Real.log P) ^ (Real.exp 1 + k) := by
  obtain ⟨A, hA, hbound⟩ := smoothCorrection_log_moments_bound hM
  refine ⟨A, hA, fun P z k hP hlog hz hzhalf => ?_⟩
  have hsum := correctionLogTerm_summable (Nat.primesLE P) hz (by linarith) k
  have hnorm := hsum.tsum_le_of_sum_le (fun S => by
    simpa only [correctionLogTerm_norm] using hbound P S z k hP hlog hz hzhalf)
  calc
    _ = ‖∑' n, correctionLogTerm (Nat.primesLE P) z k n‖ := by
      rw [Real.norm_eq_abs, correctionLogMoment]
    _ ≤ ∑' n, ‖correctionLogTerm (Nat.primesLE P) z k n‖ := norm_tsum_le_tsum_norm hsum
    _ ≤ _ := hnorm

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/PairHitSites.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

noncomputable def pairHitEquiv (P : Finset ℕ) :
    (P.powerset × P.powerset) ≃ (P → Bool × Bool) where
  toFun S p := (subsetHitEquiv P S.1 p, subsetHitEquiv P S.2 p)
  invFun x := ((subsetHitEquiv P).symm (fun p => (x p).1),
    (subsetHitEquiv P).symm (fun p => (x p).2))
  left_inv S := by simp
  right_inv x := by
    funext p
    exact Prod.ext
      (congrFun ((subsetHitEquiv P).apply_symm_apply (fun p => (x p).1)) p)
      (congrFun ((subsetHitEquiv P).apply_symm_apply (fun p => (x p).2)) p)

noncomputable def hitSites (P : Finset ℕ) (x : P → Bool × Bool) : P.powerset × P.powerset :=
  (pairHitEquiv P).symm x

theorem pairHitMass_eq (P : Finset ℕ) (q : ℕ → ℝ) (S D : P.powerset) :
    finiteProductMass (fun p : P => independentHitMass (q p.val)) (pairHitEquiv P (S,D)) =
      bernoulliSubsetMass P q S.val * bernoulliSubsetMass P q D.val := by
  change (∏ p : P, bernoulliBitMass (q p.val) (subsetHitEquiv P S p) *
    bernoulliBitMass (q p.val) (subsetHitEquiv P D p)) = _
  rw [prod_mul_distrib]
  exact congrArg₂ (· * ·) (bernoulliSubsetMass_eq_product P q S)
    (bernoulliSubsetMass_eq_product P q D)

theorem pairHitSites_sum (P : Finset ℕ) (q : ℕ → ℝ) (F : Finset ℕ → Finset ℕ → ℝ) :
    (∑ x, finiteProductMass (fun p : P => independentHitMass (q p.val)) x *
      F (hitSites P x).1.val (hitSites P x).2.val) =
      ∑ S ∈ P.powerset, ∑ D ∈ P.powerset,
        bernoulliSubsetMass P q S * bernoulliSubsetMass P q D * F S D := by
  rw [← (pairHitEquiv P).sum_comp]
  simp only [hitSites, Equiv.symm_apply_apply, Fintype.sum_prod_type, pairHitMass_eq]
  calc
    _ = ∑ S : P.powerset, ∑ D ∈ P.powerset,
        bernoulliSubsetMass P q S.val * bernoulliSubsetMass P q D * F S.val D := by
      apply sum_congr rfl
      intro S _
      exact P.powerset.sum_coe_sort (fun D =>
        bernoulliSubsetMass P q S.val * bernoulliSubsetMass P q D * F S.val D)
    _ = _ := P.powerset.sum_coe_sort (fun S => ∑ D ∈ P.powerset,
      bernoulliSubsetMass P q S * bernoulliSubsetMass P q D * F S D)

theorem hitSites_consecutive (P : Finset ℕ) (n : ℕ) :
    hitSites P (fun p => consecutivePrimeHit (n : ZMod p.val)) =
      (⟨P.filter (fun p => p ∣ n), mem_powerset.mpr (filter_subset _ _)⟩,
       ⟨P.filter (fun p => p ∣ n+1), mem_powerset.mpr (filter_subset _ _)⟩) := by
  apply (pairHitEquiv P).injective
  rw [show pairHitEquiv P (hitSites P (fun p => consecutivePrimeHit (n : ZMod p.val))) =
      (fun p => consecutivePrimeHit (n : ZMod p.val)) from (pairHitEquiv P).apply_symm_apply _]
  funext p
  apply Prod.ext
  · simp [pairHitEquiv, subsetHitEquiv, consecutivePrimeHit, p.property, ZMod.natCast_eq_zero_iff]
  · have he : (n : ZMod p.val) = -1 ↔ p.val ∣ n+1 := by
      rw [← ZMod.natCast_eq_zero_iff]
      simp only [Nat.cast_add, Nat.cast_one, add_eq_zero_iff_eq_neg]
    simp [pairHitEquiv, subsetHitEquiv, consecutivePrimeHit, p.property, he]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/ResidueFourierProjection.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

noncomputable def complexResidueMean {q : ℕ} [NeZero q] (v : (ZMod q)ˣ → ℂ) : ℂ :=
  (∑ r, v r)/(q.totient : ℂ)

theorem complexResidueMean_square_le {q : ℕ} [NeZero q] (v : (ZMod q)ˣ → ℂ) :
    (q.totient : ℝ)*‖complexResidueMean v‖^2 ≤ ∑ r, ‖v r‖^2 := by
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hn := norm_sum_le univ v
  have hsq : ‖∑ r, v r‖^2 ≤ (∑ r, ‖v r‖)^2 :=
    (sq_le_sq₀ (norm_nonneg _) (sum_nonneg (fun r _ => norm_nonneg _))).mpr hn
  have hcs := sum_mul_sq_le_sq_mul_sq univ (fun _ : (ZMod q)ˣ => (1 : ℝ)) (fun r => ‖v r‖)
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one,ZMod.card_units_eq_totient] at hcs
  have hh := hsq.trans hcs
  rw [complexResidueMean,norm_div,Complex.norm_natCast,div_pow]
  have he : (q.totient : ℝ)*(‖∑ r, v r‖^2/(q.totient : ℝ)^2) =
      ‖∑ r, v r‖^2/(q.totient : ℝ) := by field_simp
  rw [he]
  exact (div_le_iff₀ hφ).mpr (by simpa only [mul_comm] using hh)

theorem unitResidueFourier_projection_contract {q : ℕ} [NeZero q]
    (v : (ZMod q)ˣ → ℂ) :
    (∑ h : ZMod q, ‖unitResidueFourier (fun _ => complexResidueMean v) h‖^2) ≤
      ∑ h : ZMod q, ‖unitResidueFourier v h‖^2 := by
  rw [unitResidue_fourier_parseval,unitResidue_fourier_parseval]
  simp only [sum_const,card_univ,nsmul_eq_mul,ZMod.card_units_eq_totient]
  exact mul_le_mul_of_nonneg_left (complexResidueMean_square_le v) (Nat.cast_nonneg q)

theorem unitResidueFourier_projected {q : ℕ} [NeZero q]
    (v : (ZMod q)ˣ → ℂ) (h : ZMod q) :
    unitResidueFourier (fun _ => complexResidueMean v) h =
      (ramanujanSum q h/(q.totient : ℂ))*(∑ r, v r) := by
  unfold unitResidueFourier complexResidueMean ramanujanSum
  rw [← sum_mul]
  ring

theorem unitResidueFourier_centered {q : ℕ} [NeZero q]
    (v : (ZMod q)ˣ → ℂ) (h : ZMod q) :
    unitResidueFourier v h-unitResidueFourier (fun _ => complexResidueMean v) h =
      unitResidueFourier (fun r => v r-complexResidueMean v) h := by
  simp only [unitResidueFourier,mul_sub,sum_sub_distrib]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/IndependentRootCutNorm.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset
open PublishedInputs

theorem independent_candidate_cutMaximum {ι Ω κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype Ω] [Fintype κ] [DecidableEq κ]
    (row col : ι → κ) (w Y : ι → Ω → ℝ)
    (hw : ∀ i x, 0 ≤ w i x) (hwone : ∀ i, (∑ x, w i x) = 1)
    {a : ℝ} (ha : 0 ≤ a) (hY : ∀ i x, 0 ≤ Y i x ∧ Y i x ≤ a)
    {t : ℝ} (ht : 0 < t) (hsmall : 2*t*a ≤ 1) :
    finiteExpectation (siteProductMass w) (fun x =>
      kernelCutMaximum (candidateMatrix row col
        (fun i => Y i (x i)-finiteExpectation (w i) (Y i)))) ≤
      (Real.log (Fintype.card (EdgeCutTest κ))+
        4*t^2*a*(∑ i, finiteExpectation (w i) (Y i)))/t := by
  have hdom : ∀ x : ι → Ω,
      kernelCutMaximum (candidateMatrix row col
        (fun i => Y i (x i)-finiteExpectation (w i) (Y i))) ≤
      finiteFamilyMaximum (fun s : EdgeCutTest κ => fun x : ι → Ω =>
        ∑ i, edgeCutCoefficient row col s i*(Y i (x i)-finiteExpectation (w i) (Y i))) x := by
    intro x
    exact candidateMatrix_cutMaximum_le row col _
  exact (finiteExpectation_mono (siteProductMass w) (siteProductMass_nonneg w hw) hdom).trans
    (independent_root_maximum w Y hw hwone ha hY (edgeCutCoefficient row col)
      (edgeCutCoefficient_bound row col) ht hsmall)

theorem card_edgeCutTest (κ : Type*) [Fintype κ] [DecidableEq κ] :
    Fintype.card (EdgeCutTest κ) = 2^(Fintype.card κ+Fintype.card κ+1) := by
  simp [EdgeCutTest,pow_add,mul_assoc]

theorem log_card_edgeCutTest (κ : Type*) [Fintype κ] [DecidableEq κ] :
    Real.log (Fintype.card (EdgeCutTest κ)) =
      (2*(Fintype.card κ : ℝ)+1)*Real.log 2 := by
  rw [card_edgeCutTest,Nat.cast_pow,Real.log_pow]
  push_cast
  ring

theorem independent_candidate_cutNorm {ι Ω κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype Ω] [Fintype κ] [DecidableEq κ]
    (row col : ι → κ) (w Y : ι → Ω → ℝ)
    (hw : ∀ i x, 0 ≤ w i x) (hwone : ∀ i, (∑ x, w i x) = 1)
    {a : ℝ} (ha : 0 ≤ a) (hY : ∀ i x, 0 ≤ Y i x ∧ Y i x ≤ a)
    {t : ℝ} (ht : 0 < t) (hsmall : 2*t*a ≤ 1) :
    finiteExpectation (siteProductMass w) (fun x =>
      kernelCutNorm (candidateMatrix row col
        (fun i => Y i (x i)-finiteExpectation (w i) (Y i)))) ≤
      ((2*(Fintype.card κ : ℝ)+1)*Real.log 2+
        4*t^2*a*(∑ i, finiteExpectation (w i) (Y i)))/(t*Fintype.card κ) := by
  have h := div_le_div_of_nonneg_right
    (independent_candidate_cutMaximum row col w Y hw hwone ha hY ht hsmall)
    (Nat.cast_nonneg (Fintype.card κ) : (0 : ℝ) ≤ _)
  rw [log_card_edgeCutTest,div_div] at h
  convert h using 1
  unfold kernelCutNorm finiteExpectation
  simp only [mul_div_assoc,sum_div]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/SitePartition.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset PublishedInputs

section
variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω]

noncomputable def mergeSitePartition (I : Finset ι) (a : I → Ω)
    (b : {i : ι // i ∉ I} → Ω) (i : ι) : Ω :=
  if h : i ∈ I then a ⟨i,h⟩ else b ⟨i,h⟩

omit [Fintype ι] [Fintype Ω] in
theorem mergeSitePartition_restrict (I : Finset ι) (S : ι → Ω) :
    mergeSitePartition I (fun i => S i.val) (fun i => S i.val) = S := by
  funext i
  unfold mergeSitePartition
  split_ifs <;> rfl

omit [Fintype Ω] in
theorem siteProductMass_merge (p : ι → Ω → ℝ) (I : Finset ι)
    (a : I → Ω) (b : {i : ι // i ∉ I} → Ω) :
    siteProductMass p (mergeSitePartition I a b) =
      siteProductMass (fun i : I => p i.val) a*
        siteProductMass (fun i : {i : ι // i ∉ I} => p i.val) b := by
  unfold siteProductMass
  have hh := Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ I)
    (fun i => p i (mergeSitePartition I a b i))
  apply hh.symm.trans
  apply congrArg₂ (fun a b : ℝ => a*b)
  · apply Finset.prod_congr (by ext; simp)
    intro i _
    simp only [mergeSitePartition,dite_eq_left i.property]
  · apply Finset.prod_congr rfl
    intro i _
    simp only [mergeSitePartition,dite_eq_right i.property]


theorem siteProduct_partition (p : ι → Ω → ℝ) (I : Finset ι) (F : (ι → Ω) → ℝ) :
    finiteExpectation (siteProductMass p) F =
      finiteExpectation (siteProductMass (fun i : I => p i.val)) (fun a =>
        finiteExpectation (siteProductMass (fun i : {i : ι // i ∉ I} => p i.val))
          (fun b => F (mergeSitePartition I a b))) := by
  classical
  unfold finiteExpectation
  calc
    _ = ∑ ab : (I → Ω) × ({i : ι // i ∉ I} → Ω),
        siteProductMass p (mergeSitePartition I ab.1 ab.2)*F (mergeSitePartition I ab.1 ab.2) := by
      refine Fintype.sum_equiv (Equiv.piEquivPiSubtypeProd (fun i => i ∈ I) (fun _ => Ω)) _ _ ?_
      intro S
      change siteProductMass p S*F S =
        siteProductMass p (mergeSitePartition I (fun i => S i.val) (fun i => S i.val))*
          F (mergeSitePartition I (fun i => S i.val) (fun i => S i.val))
      rw [mergeSitePartition_restrict]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [siteProductMass_merge,mul_sum,mul_assoc]

end
end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/UniformResidueFibers.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Classical

theorem uniformImageMass_eq_push {Ω α : Type*} [Fintype Ω] [Fintype α]
    (f : Ω → α) (y : α) :
    uniformImageMass f y = finitePushMass (fun _ : Ω => 1/(Fintype.card Ω : ℝ)) f y := by
  unfold uniformImageMass finitePushMass uniformFiber
  simp only [← sum_filter, sum_const, nsmul_eq_mul]
  ring

theorem uniformConditionalMass_sum {Ω α : Type*} [Fintype Ω]
    (f : Ω → α) (y : α) (hy : 0 < (uniformFiber f y).card) :
    (∑ x, uniformConditionalMass f y x) = 1 := by
  unfold uniformConditionalMass
  rw [← sum_filter]
  change (∑ _x ∈ uniformFiber f y, 1/((uniformFiber f y).card : ℝ)) = 1
  simp only [sum_const,nsmul_eq_mul]
  have h : ((uniformFiber f y).card : ℝ) ≠ 0 := by exact_mod_cast hy.ne'
  field_simp


noncomputable def totalUniformConditionalMass {Ω α : Type*} [Fintype Ω] [Inhabited Ω]
    (f : Ω → α) (y : α) (x : Ω) : ℝ :=
  if (uniformFiber f y).card = 0 then (if x = default then 1 else 0)
  else uniformConditionalMass f y x

theorem totalUniformConditionalMass_nonneg {Ω α : Type*} [Fintype Ω] [Inhabited Ω]
    (f : Ω → α) (y : α) (x : Ω) : 0 ≤ totalUniformConditionalMass f y x := by
  unfold totalUniformConditionalMass uniformConditionalMass
  split_ifs <;> positivity

theorem totalUniformConditionalMass_sum {Ω α : Type*} [Fintype Ω] [Inhabited Ω]
    (f : Ω → α) (y : α) : (∑ x, totalUniformConditionalMass f y x) = 1 := by
  by_cases h : (uniformFiber f y).card = 0
  · simp [totalUniformConditionalMass,h]
  · simp only [totalUniformConditionalMass,h,ite_false]
    exact uniformConditionalMass_sum f y (Nat.pos_of_ne_zero h)

theorem total_uniform_image_conditional {Ω α : Type*} [Fintype Ω] [Inhabited Ω]
    (f : Ω → α) (y : α) (x : Ω) :
    uniformImageMass f y * totalUniformConditionalMass f y x =
      if f x = y then 1/(Fintype.card Ω : ℝ) else 0 := by
  by_cases h : (uniformFiber f y).card = 0
  · have hn : f x ≠ y := by
      intro hx
      have hm : x ∈ uniformFiber f y := by simp [uniformFiber,hx]
      have hc := card_pos.mpr ⟨x,hm⟩
      omega
    simp [uniformImageMass,totalUniformConditionalMass,h,hn]
  · simp only [totalUniformConditionalMass,h,ite_false]
    exact uniform_image_conditional f y x

theorem total_uniform_product_disintegration {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω α : ι → Type*} [∀ i, Fintype (Ω i)] [∀ i, Fintype (α i)] [∀ i, Inhabited (Ω i)]
    (f : ∀ i, Ω i → α i) (F : (∀ i, α i) → (∀ i, Ω i) → ℝ) :
    (∑ x, finiteProductMass (fun i (_ : Ω i) => 1/(Fintype.card (Ω i) : ℝ)) x *
      F (fun i => f i (x i)) x) =
    ∑ y, finiteProductMass (fun i => uniformImageMass (f i)) y *
      ∑ x, finiteProductMass (fun i => totalUniformConditionalMass (f i) (y i)) x * F y x :=
  finiteProduct_disintegration f _ _ _ (fun i y x => total_uniform_image_conditional (f i) y x) F

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/SiteDegreeTail.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Classical
open PublishedInputs

theorem finiteProbability_markov {Ω : Type*} [Fintype Ω]
    (w f : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) (hf : ∀ x, 0 ≤ f x)
    {t : ℝ} (ht : 0 < t) :
    finiteProbability w (fun x => t < f x) ≤ finiteExpectation w f/t := by
  unfold finiteProbability finiteExpectation
  rw [sum_div]
  apply sum_le_sum
  intro x _
  split_ifs with hx
  · have hh : 1 ≤ f x/t := (le_div_iff₀ ht).mpr (by linarith)
    simpa only [mul_one,mul_div_assoc] using mul_le_mul_of_nonneg_left hh (hw x)
  · exact div_nonneg (mul_nonneg (hw x) (hf x)) ht.le


theorem siteRow_degree_tail {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A]
    (p : ι → A → ℝ) (hp : ∀ i a, 0 ≤ p i a) (hpone : ∀ i, ∑ a, p i a = 1)
    (K : ι → ι → A → A → ℝ) (hdiag : ∀ i a, K i i a a = 0)
    (i : ι) {C d : ℝ} (hgap : C < d)
    (hmean : ∀ a, |siteRowMean p K i a| ≤ C) :
    finiteProbability (siteProductMass p) (fun x => d < siteRowSum K i x) ≤
      siteRowSquareMass p K i/(d-C)^2 := by
  have hden : 0 < (d-C)^2 := sq_pos_of_pos (sub_pos.mpr hgap)
  let g := fun x => siteRowSum K i x-siteRowMean p K i (x i)
  have hsub : finiteProbability (siteProductMass p) (fun x => d < siteRowSum K i x) ≤
      finiteProbability (siteProductMass p) (fun x => (d-C)^2 < (g x)^2) := by
    apply finiteProbability_mono _ (siteProductMass_nonneg p hp)
    intro x hx
    have hm : siteRowMean p K i (x i) ≤ C := (le_abs_self _).trans (hmean _)
    have hg : d-C < g x := by dsimp only [g]; linarith
    nlinarith [sub_pos.mpr hgap]
  refine hsub.trans ((finiteProbability_markov (siteProductMass p) (fun x => (g x)^2)
    (siteProductMass_nonneg p hp) (fun _ => sq_nonneg _) hden).trans ?_)
  exact div_le_div_of_nonneg_right (siteRow_centered_sq_le p hp hpone K hdiag i) hden.le

theorem siteDegree_bad_probability {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A]
    (p : ι → A → ℝ) (hp : ∀ i a, 0 ≤ p i a) (hpone : ∀ i, ∑ a, p i a = 1)
    (K : ι → ι → A → A → ℝ) (hdiag : ∀ i a, K i i a a = 0)
    {C d q : ℝ} (hgap : C < d)
    (hmean : ∀ i a, |siteRowMean p K i a| ≤ C)
    (hsquare : ∀ i, siteRowSquareMass p K i ≤ q) :
    finiteProbability (siteProductMass p) (fun x => ¬ ∀ i, siteRowSum K i x ≤ d) ≤
      (Fintype.card ι : ℝ)*q/(d-C)^2 := by
  have hden : 0 ≤ (d-C)^2 := sq_nonneg _
  have he : (fun x : ι → A => ¬ ∀ i, siteRowSum K i x ≤ d) =
      (fun x => ∃ i, d < siteRowSum K i x) := by funext x; simp only [not_forall,not_le]
  rw [he]
  calc
    _ ≤ ∑ i, finiteProbability (siteProductMass p) (fun x => d < siteRowSum K i x) :=
      finiteProbability_union_le _ (siteProductMass_nonneg p hp) _
    _ ≤ ∑ _i : ι, q/(d-C)^2 := sum_le_sum (fun i _ =>
      (siteRow_degree_tail p hp hpone K hdiag i hgap (hmean i)).trans
        (div_le_div_of_nonneg_right (hsquare i) hden))
    _ = _ := by simp only [sum_const,card_univ,nsmul_eq_mul]; ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/SiteGoodEvent.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Classical
open PublishedInputs

theorem finiteProbability_or_le {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)
    (hw : ∀ x, 0 ≤ w x) (E F : Ω → Prop) :
    finiteProbability w (fun x => E x ∨ F x) ≤ finiteProbability w E+finiteProbability w F := by
  unfold finiteProbability
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro x _
  by_cases he : E x <;> by_cases hf : F x <;> simp [he,hf,hw x]

noncomputable def siteTotalSquare {ι A : Type*} [Fintype ι]
    (K : ι → ι → A → A → ℝ) (x : ι → A) : ℝ :=
  ∑ i, ∑ j, (K i j (x i) (x j))^2

theorem siteTotalSquare_expectation {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A]
    (p : ι → A → ℝ) (hpone : ∀ i, ∑ a, p i a = 1)
    (K : ι → ι → A → A → ℝ) (hdiag : ∀ i a, K i i a a = 0) :
    finiteExpectation (siteProductMass p) (siteTotalSquare K) = ∑ i, siteRowSquareMass p K i := by
  unfold siteTotalSquare
  rw [finiteExpectation_sum]
  apply sum_congr rfl
  intro i _
  rw [finiteExpectation_sum,siteRowSquareMass_eq_sum_entries p hpone K hdiag i]

theorem siteTotalSquare_bad_probability {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A]
    (p : ι → A → ℝ) (hp : ∀ i a, 0 ≤ p i a) (hpone : ∀ i, ∑ a, p i a = 1)
    (K : ι → ι → A → A → ℝ) (hdiag : ∀ i a, K i i a a = 0)
    {q Q : ℝ} (hQ : 0 < Q) (hsquare : ∀ i, siteRowSquareMass p K i ≤ q) :
    finiteProbability (siteProductMass p) (fun x => Q < siteTotalSquare K x) ≤
      (Fintype.card ι : ℝ)*q/Q := by
  refine (finiteProbability_markov (siteProductMass p) (siteTotalSquare K)
    (siteProductMass_nonneg p hp) (fun _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) hQ).trans ?_
  rw [siteTotalSquare_expectation p hpone K hdiag]
  exact div_le_div_of_nonneg_right
    ((sum_le_sum (fun i _ => hsquare i)).trans_eq (by simp)) hQ.le


def SiteKernelGood {ι A : Type*} [Fintype ι]
    (E H : ι → ι → A → A → ℝ) (d Q : ℝ) (x : ι → A) : Prop :=
  (∀ i, siteRowSum H i x ≤ d) ∧ siteTotalSquare E x ≤ Q

theorem siteKernelGood_bad_probability {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A]
    (p : ι → A → ℝ) (hp : ∀ i a, 0 ≤ p i a) (hpone : ∀ i, ∑ a, p i a = 1)
    (E H : ι → ι → A → A → ℝ)
    (hEdiag : ∀ i a, E i i a a = 0) (hHdiag : ∀ i a, H i i a a = 0)
    {C d q Q : ℝ} (hgap : C < d) (hQ : 0 < Q)
    (hmean : ∀ i a, |siteRowMean p H i a| ≤ C)
    (hsquareH : ∀ i, siteRowSquareMass p H i ≤ q)
    (hsquareE : ∀ i, siteRowSquareMass p E i ≤ q) :
    finiteProbability (siteProductMass p) (fun x => ¬ SiteKernelGood E H d Q x) ≤
      (Fintype.card ι : ℝ)*q/(d-C)^2+(Fintype.card ι : ℝ)*q/Q := by
  have he : (fun x => ¬ SiteKernelGood E H d Q x) =
      (fun x => (¬ ∀ i, siteRowSum H i x ≤ d) ∨ Q < siteTotalSquare E x) := by
    funext x
    simp only [SiteKernelGood,not_and_or,not_le]
  rw [he]
  exact (finiteProbability_or_le _ (siteProductMass_nonneg p hp) _ _).trans
    (add_le_add (siteDegree_bad_probability p hp hpone H hHdiag hgap hmean hsquareH)
      (siteTotalSquare_bad_probability p hp hpone E hEdiag hQ hsquareE))

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/FrozenSiteLaw.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Classical PublishedInputs

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A]

noncomputable def frozenSiteMass (p : ι → A → ℝ) (J : Finset ι) (t : ι → A)
    (i : ι) (a : A) : ℝ :=
  if i ∈ J then if a = t i then 1 else 0 else p i a

omit [Fintype ι] [Fintype A] in
theorem frozenSiteMass_nonneg (p : ι → A → ℝ) (hp : ∀ i a, 0 ≤ p i a)
    (J : Finset ι) (t : ι → A) : ∀ i a, 0 ≤ frozenSiteMass p J t i a := by
  intro i a
  unfold frozenSiteMass
  split_ifs <;> first | positivity | exact hp i a

omit [Fintype ι] in
theorem frozenSiteMass_sum (p : ι → A → ℝ) (hpone : ∀ i, ∑ a, p i a = 1)
    (J : Finset ι) (t : ι → A) : ∀ i, ∑ a, frozenSiteMass p J t i a = 1 := by
  intro i
  by_cases hi : i ∈ J <;> simp [frozenSiteMass,hi,hpone]

theorem frozenSiteMass_average (p : ι → A → ℝ) (hpone : ∀ i, ∑ a, p i a = 1)
    (J : Finset ι) (x : ι → A) :
    (∑ t, siteProductMass p t * siteProductMass (frozenSiteMass p J t) x) =
      siteProductMass p x := by
  simp only [siteProductMass,← prod_mul_distrib]
  unfold frozenSiteMass
  rw [← Fintype.prod_sum (fun i a => p i a *
    (if i ∈ J then if x i = a then 1 else 0 else p i (x i)))]
  apply prod_congr rfl
  intro i _
  by_cases hi : i ∈ J
  · simp [hi]
  · simp [hi,← sum_mul,hpone]

omit [Fintype A] in
theorem frozenSiteMass_support (p : ι → A → ℝ) (J : Finset ι) (t x : ι → A)
    (hx : siteProductMass (frozenSiteMass p J t) x ≠ 0) :
    ∀ i ∈ J, x i = t i := by
  intro i hi
  have hn : frozenSiteMass p J t i (x i) ≠ 0 :=
    (prod_ne_zero_iff.mp hx) i (mem_univ i)
  by_contra hne
  exact hn (by simp [frozenSiteMass,hi,hne])


theorem frozenSiteMass_disintegrate (p : ι → A → ℝ)
    (hpone : ∀ i, ∑ a, p i a = 1) (J : Finset ι)
    (F : (ι → A) → (ι → A) → ℝ)
    (hF : ∀ t x, (∀ i ∈ J, x i = t i) → F t x = F x x) :
    finiteExpectation (siteProductMass p) (fun x => F x x) =
      finiteExpectation (siteProductMass p) (fun t =>
        finiteExpectation (siteProductMass (frozenSiteMass p J t)) (F t)) := by
  unfold finiteExpectation
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  symm
  calc
    _ = ∑ t, (siteProductMass p t * siteProductMass (frozenSiteMass p J t) x) * F x x := by
      apply sum_congr rfl
      intro t _
      by_cases hx : siteProductMass (frozenSiteMass p J t) x = 0
      · simp [hx]
      · rw [hF t x (frozenSiteMass_support p J t x hx)]
        ring
    _ = _ := by rw [← sum_mul,frozenSiteMass_average p hpone]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/MaskedSiteMoments.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Classical PublishedInputs

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A]

noncomputable def maskedSiteKernel (J : Finset ι) (K : ι → ι → A → A → ℝ)
    (i j : ι) (a b : A) : ℝ :=
  if i ∉ J ∧ j ∉ J then K i j a b else 0

omit [Fintype ι] [Fintype A] in
theorem maskedSiteKernel_diag (J : Finset ι) (K : ι → ι → A → A → ℝ)
    (hdiag : ∀ i a, K i i a a = 0) : ∀ i a, maskedSiteKernel J K i i a a = 0 := by
  intro i a
  simp [maskedSiteKernel,hdiag]

theorem maskedSiteKernel_mean_le (p : ι → A → ℝ) (hp : ∀ i a, 0 ≤ p i a)
    (J : Finset ι) (t : ι → A) (H : ι → ι → A → A → ℝ)
    (hH : ∀ i j a b, 0 ≤ H i j a b) {C : ℝ} (hC : 0 ≤ C)
    (hmean : ∀ i a, |siteRowMean p H i a| ≤ C) :
    ∀ i a, |siteRowMean (frozenSiteMass p J t) (maskedSiteKernel J H) i a| ≤ C := by
  intro i a
  by_cases hi : i ∈ J
  · simpa [siteRowMean,maskedSiteKernel,hi,finiteExpectation] using hC
  · have hn : 0 ≤ siteRowMean (frozenSiteMass p J t) (maskedSiteKernel J H) i a := by
      apply sum_nonneg
      intro j _
      apply finiteExpectation_nonneg _ _ (frozenSiteMass_nonneg p hp J t j)
      intro b
      unfold maskedSiteKernel
      split_ifs <;> first | exact hH i j a b | rfl
    rw [abs_of_nonneg hn]
    refine le_trans ?_ ((le_abs_self _).trans (hmean i a))
    apply sum_le_sum
    intro j _
    by_cases hj : (j : ι) ∈ J
    · simp only [maskedSiteKernel,hj,not_true_eq_false,and_false,ite_false]
      simp only [finiteExpectation,mul_zero,sum_const_zero]
      exact finiteExpectation_nonneg _ _ (hp j) (fun b => hH i j a b)
    · simp only [finiteExpectation,frozenSiteMass,maskedSiteKernel,hi,hj,
        not_false_eq_true,and_self,ite_true,ite_false]
      exact le_rfl

theorem maskedSiteKernel_square_le (p : ι → A → ℝ) (hp : ∀ i a, 0 ≤ p i a)
    (J : Finset ι) (t : ι → A) (K : ι → ι → A → A → ℝ) (i : ι) :
    siteRowSquareMass (frozenSiteMass p J t) (maskedSiteKernel J K) i ≤
      siteRowSquareMass p K i := by
  by_cases hi : i ∈ J
  · simp only [siteRowSquareMass,maskedSiteKernel,hi,not_true_eq_false,false_and,
      ite_false,zero_pow (by decide : 2 ≠ 0),finiteExpectation,mul_zero,sum_const_zero]
    exact sum_nonneg fun a _ => mul_nonneg (hp i a) (sum_nonneg fun j _ =>
      sum_nonneg fun b _ => mul_nonneg (hp j b) (sq_nonneg _))
  · unfold siteRowSquareMass
    have he : frozenSiteMass p J t i = p i := by
      funext a
      simp [frozenSiteMass,hi]
    rw [he]
    apply finiteExpectation_mono (p i) (hp i)
    intro a
    apply sum_le_sum
    intro j _
    by_cases hj : (j : ι) ∈ J
    · simp only [maskedSiteKernel,hj,not_true_eq_false,and_false,ite_false,
        zero_pow (by decide : 2 ≠ 0),finiteExpectation,mul_zero,sum_const_zero]
      exact sum_nonneg fun b _ => mul_nonneg (hp j b) (sq_nonneg _)
    · simp only [finiteExpectation,frozenSiteMass,maskedSiteKernel,hi,hj,
        not_false_eq_true,and_self,ite_true,ite_false]
      exact le_rfl

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/SiteTestRestriction.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Classical PublishedInputs

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A]

noncomputable def siteTestMean (p : ι → A → ℝ) (E : ι → ι → A → A → ℝ)
    (g h : ι → A → ℝ) : ℝ :=
  finiteExpectation (siteProductMass p)
    (fun x => ∑ i, ∑ j, E i j (x i) (x j) * g i (x i) * h j (x j))

noncomputable def maskedSiteTest (J : Finset ι) (g : ι → A → ℝ) (i : ι) (a : A) : ℝ :=
  if i ∈ J then 0 else g i a

theorem siteProduct_unfrozen_pair (p : ι → A → ℝ)
    (hpone : ∀ i, ∑ a, p i a = 1) (J : Finset ι) (t : ι → A)
    {i j : ι} (hi : i ∉ J) (hj : j ∉ J) (F : A → A → ℝ) :
    finiteExpectation (siteProductMass (frozenSiteMass p J t)) (fun x => F (x i) (x j)) =
      finiteExpectation (siteProductMass p) (fun x => F (x i) (x j)) := by
  by_cases hij : i = j
  · subst j
    rw [siteProduct_expectation_coordinate _ (frozenSiteMass_sum p hpone J t) i (fun a => F a a),
      siteProduct_expectation_coordinate _ hpone i (fun a => F a a)]
    simp only [finiteExpectation,frozenSiteMass,hi,ite_false]
  · rw [siteProduct_expectation_two _ (frozenSiteMass_sum p hpone J t) hij,
      siteProduct_expectation_two _ hpone hij]
    simp only [finiteExpectation,frozenSiteMass,hi,hj,ite_false]

theorem siteTestMean_masked_frozen (p : ι → A → ℝ)
    (hpone : ∀ i, ∑ a, p i a = 1) (J : Finset ι) (t : ι → A)
    (E : ι → ι → A → A → ℝ) (g h : ι → A → ℝ) :
    siteTestMean (frozenSiteMass p J t) (maskedSiteKernel J E) g h =
      siteTestMean p E (maskedSiteTest J g) (maskedSiteTest J h) := by
  unfold siteTestMean
  rw [finiteExpectation_sum,finiteExpectation_sum]
  apply sum_congr rfl
  intro i _
  rw [finiteExpectation_sum,finiteExpectation_sum]
  apply sum_congr rfl
  intro j _
  by_cases hi : i ∈ J <;> by_cases hj : j ∈ J
  · simp [maskedSiteKernel,maskedSiteTest,hi,hj,finiteExpectation]
  · simp [maskedSiteKernel,maskedSiteTest,hi,hj,finiteExpectation]
  · simp [maskedSiteKernel,maskedSiteTest,hi,hj,finiteExpectation]
  · simp only [maskedSiteKernel,maskedSiteTest,hi,hj,not_false_eq_true,and_self,
      ite_true,ite_false]
    exact siteProduct_unfrozen_pair p hpone J t hi hj (fun a b => E i j a b*g i a*h j b)

theorem siteTestMean_restriction_bound (p : ι → A → ℝ)
    (hpone : ∀ i, ∑ a, p i a = 1) (E : ι → ι → A → A → ℝ) (C : ℝ)
    (htest : ∀ g h : ι → A → ℝ, (∀ i a, |g i a| ≤ 1) → (∀ i a, |h i a| ≤ 1) →
      siteTestMean p E g h ≤ C)
    (J : Finset ι) (t : ι → A) (g h : ι → A → ℝ)
    (hg : ∀ i a, |g i a| ≤ 1) (hh : ∀ i a, |h i a| ≤ 1) :
    siteTestMean (frozenSiteMass p J t) (maskedSiteKernel J E) g h ≤ C := by
  rw [siteTestMean_masked_frozen p hpone J t E g h]
  apply htest
  · intro i a
    by_cases hi : i ∈ J <;> simp [maskedSiteTest,hi,hg]
  · intro i a
    by_cases hi : i ∈ J <;> simp [maskedSiteTest,hi,hh]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/SitePairTestSum.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset PublishedInputs

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A]

theorem siteTestMean_le_pair_sum (p : ι → A → ℝ)
    (hpone : ∀ i, ∑ a, p i a = 1) (E : ι → ι → A → A → ℝ)
    (hdiag : ∀ i a, E i i a a = 0) (r : ι → ι → ℝ) (hrdiag : ∀ i, 0 ≤ r i i)
    (hpair : ∀ i j, i ≠ j → ∀ g h : A → ℝ,
      (∀ a, |g a| ≤ 1) → (∀ b, |h b| ≤ 1) →
      finiteExpectation (p i) (fun a => finiteExpectation (p j)
        (fun b => E i j a b*g a*h b)) ≤ r i j)
    (g h : ι → A → ℝ) (hg : ∀ i a, |g i a| ≤ 1) (hh : ∀ i a, |h i a| ≤ 1) :
    siteTestMean p E g h ≤ ∑ i, ∑ j, r i j := by
  unfold siteTestMean
  rw [finiteExpectation_sum]
  apply sum_le_sum
  intro i _
  rw [finiteExpectation_sum]
  apply sum_le_sum
  intro j _
  by_cases hij : i = j
  · subst j
    simp only [hdiag,zero_mul,finiteExpectation,mul_zero,sum_const_zero]
    exact hrdiag i
  · exact (siteProduct_expectation_two p hpone hij
      (fun a b => E i j a b*g i a*h j b)).trans_le
      (hpair i j hij (g i) (h j) (hg i) (hh j))

theorem siteTestMean_le_of_pair_rows (p : ι → A → ℝ)
    (hpone : ∀ i, ∑ a, p i a = 1) (E : ι → ι → A → A → ℝ)
    (hdiag : ∀ i a, E i i a a = 0) (r : ι → ι → ℝ) (hrdiag : ∀ i, 0 ≤ r i i)
    (hpair : ∀ i j, i ≠ j → ∀ g h : A → ℝ,
      (∀ a, |g a| ≤ 1) → (∀ b, |h b| ≤ 1) →
      finiteExpectation (p i) (fun a => finiteExpectation (p j)
        (fun b => E i j a b*g a*h b)) ≤ r i j)
    {e : ℝ} (hr : ∀ i, (∑ j, r i j) ≤ e)
    (g h : ι → A → ℝ) (hg : ∀ i a, |g i a| ≤ 1) (hh : ∀ i a, |h i a| ≤ 1) :
    siteTestMean p E g h ≤ (Fintype.card ι : ℝ)*e :=
  (siteTestMean_le_pair_sum p hpone E hdiag r hrdiag hpair g h hg hh).trans
    ((sum_le_sum (fun i _ => hr i)).trans_eq (by simp))

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/KernelDifferenceMoments.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset PublishedInputs

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A]

theorem siteRowMean_add (p : ι → A → ℝ) (K J : ι → ι → A → A → ℝ)
    (i : ι) (a : A) :
    siteRowMean p (fun i j a b => K i j a b+J i j a b) i a =
      siteRowMean p K i a+siteRowMean p J i a := by
  simp only [siteRowMean,finiteExpectation_add,sum_add_distrib]

theorem siteRowSquareMass_add_le (p : ι → A → ℝ) (hp : ∀ i a, 0 ≤ p i a)
    (K J : ι → ι → A → A → ℝ) (i : ι) :
    siteRowSquareMass p (fun i j a b => K i j a b+J i j a b) i ≤
      2*siteRowSquareMass p K i+2*siteRowSquareMass p J i := by
  unfold siteRowSquareMass
  calc
    _ ≤ finiteExpectation (p i) (fun a => ∑ j : {j : ι // j ≠ i},
        finiteExpectation (p j) (fun b => 2*(K i j a b)^2+2*(J i j a b)^2)) := by
      apply finiteExpectation_mono (p i) (hp i)
      intro a
      apply sum_le_sum
      intro j _
      apply finiteExpectation_mono (p j) (hp j)
      intro b
      nlinarith [sq_nonneg (K i j a b-J i j a b)]
    _ = _ := by
      simp only [finiteExpectation_add,finiteExpectation_const_mul,sum_add_distrib,← mul_sum]

theorem siteRowSquareMass_sub_le (p : ι → A → ℝ) (hp : ∀ i a, 0 ≤ p i a)
    (K J : ι → ι → A → A → ℝ) (i : ι) :
    siteRowSquareMass p (fun i j a b => K i j a b-J i j a b) i ≤
      2*siteRowSquareMass p K i+2*siteRowSquareMass p J i := by
  unfold siteRowSquareMass
  calc
    _ ≤ finiteExpectation (p i) (fun a => ∑ j : {j : ι // j ≠ i},
        finiteExpectation (p j) (fun b => 2*(K i j a b)^2+2*(J i j a b)^2)) := by
      apply finiteExpectation_mono (p i) (hp i)
      intro a
      apply sum_le_sum
      intro j _
      apply finiteExpectation_mono (p j) (hp j)
      intro b
      nlinarith [sq_nonneg (K i j a b+J i j a b)]
    _ = _ := by
      simp only [finiteExpectation_add,finiteExpectation_const_mul,sum_add_distrib,← mul_sum]

end JointDickman

end OAI

end
