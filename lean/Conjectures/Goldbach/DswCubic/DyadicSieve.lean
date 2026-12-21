import Conjectures.Goldbach.DswCubic.Basic
import Conjectures.Goldbach.DswCubic.Bonferroni
import Conjectures.Goldbach.DswCubic.MinimalPrimeStrip
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

open scoped BigOperators Polynomial Classical NNRat
open Polynomial Finset Function DswCubicOT DswCubicOT.MinimalPrimeStrip

namespace DswCubicOT.DoubleEmptyUnsharedPrime
noncomputable section

variable {F : Type*} [Field F] [Fintype F]

def primesAtDegree (a : ℕ) : Finset F[X] :=
  ((Finset.univ : Finset (M F a)).filter (fun π => Irreducible π.val)).map
    ⟨Subtype.val, Subtype.val_injective⟩

theorem mem_primesAtDegree_iff {a : ℕ} {π : F[X]} :
    π ∈ primesAtDegree (F := F) a ↔ π.Monic ∧ π.natDegree = a ∧ Irreducible π := by
  rw [primesAtDegree, Finset.mem_map]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p.property.1, p.property.2, (Finset.mem_filter.mp hp).2⟩
  · rintro ⟨hm, hd, hi⟩
    exact ⟨⟨π, hm, hd⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩

def primeBand (L U : ℕ) : Finset F[X] :=
  (Ico L (U + 1)).biUnion (primesAtDegree (F := F))

theorem mem_primeBand_iff {L U : ℕ} {π : F[X]} :
    π ∈ primeBand (F := F) L U ↔ π.Monic ∧ Irreducible π ∧ L ≤ π.natDegree ∧ π.natDegree ≤ U := by
  rw [primeBand, Finset.mem_biUnion]
  constructor
  · rintro ⟨a, ha, hp⟩
    obtain ⟨hm, hd, hi⟩ := mem_primesAtDegree_iff.mp hp
    obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp ha
    exact ⟨hm, hi, by omega, by omega⟩
  · rintro ⟨hm, hi, hl, hu⟩
    exact ⟨π.natDegree, Finset.mem_Ico.mpr ⟨hl, by omega⟩,
      mem_primesAtDegree_iff.mpr ⟨hm, rfl, hi⟩⟩

end
end DswCubicOT.DoubleEmptyUnsharedPrime

namespace DswCubicOT.DoubleEmptyBoundedRoughCRT
noncomputable section

variable {F : Type*} [Field F] [Fintype F]

def forbiddenCount (π G : F[X]) : ℕ :=
  if π ∣ G then 1 else 2

def localSurvival (π G : F[X]) : ℝ :=
  (((Fintype.card F) ^ π.natDegree - forbiddenCount π G : ℕ) : ℝ) /
    (Fintype.card F : ℝ) ^ π.natDegree

theorem localSurvival_nonneg (π G : F[X]) :
    0 ≤ localSurvival π G := by
  unfold localSurvival
  positivity

theorem localSurvival_le_one (π G : F[X]) : localSurvival π G ≤ 1 := by
  apply (div_le_one₀ (by positivity : 0 < (Fintype.card F : ℝ) ^ π.natDegree)).2
  exact_mod_cast Nat.sub_le (Fintype.card F ^ π.natDegree) (forbiddenCount π G)

theorem localSurvival_pos (hq : 3 ≤ Fintype.card F) {π : F[X]}
    (hπ : Irreducible π) (G : F[X]) : 0 < localSurvival π G := by
  have hq' : 1 ≤ Fintype.card F := by omega
  have hD : 1 ≤ π.natDegree := hπ.natDegree_pos
  have hA : 3 ≤ Fintype.card F ^ π.natDegree :=
    hq.trans (by simpa only [pow_one] using (pow_le_pow_right₀ hq' hD))
  have hB : forbiddenCount π G ≤ 2 := by unfold forbiddenCount; split <;> omega
  have hC : 0 < Fintype.card F ^ π.natDegree - forbiddenCount π G := by omega
  exact div_pos (by exact_mod_cast hC) (by positivity)

theorem primeDegreeMass_le (d : ℕ) (hd : 1 ≤ d) :
    (DswCubicOT.DoubleEmptyUnsharedPrime.primesAtDegree (F := F) d).card * d ≤ Fintype.card F ^ d :=
  prime_family_card_mul_degree_le d (by omega) _ fun _π hπ =>
    let ⟨hm, he, hi⟩ := DswCubicOT.DoubleEmptyUnsharedPrime.mem_primesAtDegree_iff.mp hπ
    ⟨⟨hm, he⟩, hi⟩

end
end DswCubicOT.DoubleEmptyBoundedRoughCRT

namespace DswCubicOT.DoubleEmptyShortProductSieve
noncomputable section

open DswCubicOT.DoubleEmptyBoundedRoughCRT

variable {F : Type*} [Field F] [Fintype F]

def hitWeight (π G : F[X]) : ℝ := 1 - localSurvival π G

def upperTests {α : Type*} [DecidableEq α] (B : Finset α) (k : ℕ) : Finset (Finset α) :=
  B.powerset.filter (fun L => L.card ≤ 2 * k)

theorem mem_upperTests {α : Type*} [DecidableEq α] {B L : Finset α} {k : ℕ} :
    L ∈ upperTests B k ↔ L ⊆ B ∧ L.card ≤ 2 * k := by
  simp [upperTests]

end
end DswCubicOT.DoubleEmptyShortProductSieve

namespace DswCubicOT.DoubleEmptyShortBlockProfile
noncomputable section

open DswCubicOT.DoubleEmptyBoundedRoughCRT DswCubicOT.DoubleEmptyShortProductSieve

variable {F : Type*} [Field F] [Fintype F]

def modelUpper (G : F[X]) (B : Finset F[X]) (k : ℕ) : ℝ :=
  ∑ L ∈ upperTests B k, (-1 : ℝ) ^ L.card * ∏ π ∈ L, hitWeight π G

def modelTail (G : F[X]) (B : Finset F[X]) (k : ℕ) : ℝ :=
  ∑ L ∈ B.powersetCard (2 * k + 1), ∏ π ∈ L, hitWeight π G

def modelAvoid (G : F[X]) (B : Finset F[X]) : ℝ :=
  ∏ π ∈ B, localSurvival π G

private lemma sum_subset_prob {α : Type*} [DecidableEq α] (B L : Finset α) (w : α → ℝ)
    (hL : L ⊆ B) :
    (∑ S ∈ B.powerset.filter (fun S => L ⊆ S),
      (∏ x ∈ S, w x) * (∏ x ∈ B \ S, (1 - w x))) = ∏ x ∈ L, w x := by
  have hbij :
      (∑ S ∈ B.powerset.filter (fun S => L ⊆ S),
        (∏ x ∈ S, w x) * (∏ x ∈ B \ S, (1 - w x))) =
      ∑ T ∈ (B \ L).powerset,
        (∏ x ∈ L ∪ T, w x) * (∏ x ∈ (B \ L) \ T, (1 - w x)) := by
    refine Finset.sum_bij (fun S _ => S \ L) ?_ ?_ ?_ ?_
    · intro S hS
      rw [Finset.mem_powerset]
      exact Finset.sdiff_subset_sdiff (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1) Subset.rfl
    · intro S₁ hS₁ S₂ hS₂ heq
      have h1 : L ⊆ S₁ := (Finset.mem_filter.mp hS₁).2
      have h2 : L ⊆ S₂ := (Finset.mem_filter.mp hS₂).2
      rw [← Finset.union_sdiff_of_subset h1, ← Finset.union_sdiff_of_subset h2, heq]
    · intro T hT
      have hTsub : T ⊆ B \ L := Finset.mem_powerset.mp hT
      refine ⟨L ∪ T, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, Finset.subset_union_left⟩, ?_⟩
      · exact Finset.union_subset hL (hTsub.trans Finset.sdiff_subset)
      · exact Finset.union_sdiff_cancel_left
          (Finset.disjoint_left.mpr fun x hx hTx => (Finset.mem_sdiff.mp (hTsub hTx)).2 hx)
    · intro S hS
      have h1 : L ⊆ S := (Finset.mem_filter.mp hS).2
      have h2 : S ⊆ B := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
      rw [Finset.union_sdiff_of_subset h1]
      refine congrArg (fun T => (∏ x ∈ S, w x) * ∏ x ∈ T, (1 - w x)) ?_
      ext x
      simp only [Finset.mem_sdiff]
      tauto
  rw [hbij]
  have hfac : ∀ T ∈ (B \ L).powerset,
      (∏ x ∈ L ∪ T, w x) * (∏ x ∈ (B \ L) \ T, (1 - w x)) =
      (∏ x ∈ L, w x) * ((∏ x ∈ T, w x) * (∏ x ∈ (B \ L) \ T, (1 - w x))) := by
    intro T hT
    have hdisj : Disjoint L T :=
      Finset.disjoint_left.mpr fun x hx hTx => (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hT hTx)).2 hx
    rw [Finset.prod_union hdisj, mul_assoc]
  rw [Finset.sum_congr rfl hfac, ← Finset.mul_sum]
  have hsum1 :
      (∑ T ∈ (B \ L).powerset, (∏ x ∈ T, w x) * (∏ x ∈ (B \ L) \ T, (1 - w x))) =
      ∏ x ∈ B \ L, (w x + (1 - w x)) := by
    simpa [Finset.prod_add] using (Finset.prod_add w (fun x => 1 - w x) (B \ L)).symm
  rw [hsum1]
  simp

theorem modelBlock_bounds (G : F[X]) (B : Finset F[X]) (k : ℕ)
    (hB : ∀ π ∈ B, π.Monic ∧ Irreducible π) :
    modelAvoid G B ≤ modelUpper G B k ∧
      modelUpper G B k - modelAvoid G B ≤ modelTail G B k := by
  let w : F[X] → ℝ := fun π => hitWeight π G
  let prob : Finset F[X] → ℝ := fun S => (∏ π ∈ S, w π) * (∏ π ∈ B \ S, (1 - w π))
  have hw0 : ∀ π ∈ B, 0 ≤ w π := fun π _ => sub_nonneg.mpr (localSurvival_le_one π G)
  have hw1 : ∀ π ∈ B, 0 ≤ 1 - w π := fun π _ => by
    simp only [w, hitWeight, sub_sub_cancel]
    exact localSurvival_nonneg π G
  have hprob_nn : ∀ S ∈ B.powerset, 0 ≤ prob S := fun S hS => by
    have hSB : S ⊆ B := Finset.mem_powerset.mp hS
    exact mul_nonneg (Finset.prod_nonneg fun π hπ => hw0 π (hSB hπ))
      (Finset.prod_nonneg fun π hπ => hw1 π (Finset.mem_sdiff.mp hπ).1)
  have hA : (∑ S ∈ B.powerset, prob S * DswCubicOT.Bonferroni.avoid S.card) = modelAvoid G B := by
    rw [Finset.sum_eq_single (∅ : Finset F[X])]
    · simp [prob, DswCubicOT.Bonferroni.avoid, modelAvoid, w, hitWeight]
    · intro S _ hne
      have h0 : S.card ≠ 0 := Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
      simp [DswCubicOT.Bonferroni.avoid, h0]
    · intro h; exact absurd (Finset.empty_mem_powerset B) h
  have hU : (∑ S ∈ B.powerset, prob S * DswCubicOT.Bonferroni.upper S.card k) = modelUpper G B k := by
    have hpt : ∀ S ∈ B.powerset,
        DswCubicOT.Bonferroni.upper S.card k = ∑ L ∈ upperTests S k, (-1 : ℝ) ^ L.card := by
      intro S _
      unfold DswCubicOT.Bonferroni.upper upperTests
      rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (2 * k + 1))]
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hj' : j ≤ 2 * k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hfilt : (S.powerset.filter fun L => L.card ≤ 2 * k).filter (fun L => L.card = j) =
            S.powersetCard j := by
          ext L; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
          exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, h2 ▸ hj'⟩, h2⟩⟩
        rw [hfilt]
        have hconst : (∑ L ∈ S.powersetCard j, (-1 : ℝ) ^ L.card) =
            ∑ _L ∈ S.powersetCard j, (-1 : ℝ) ^ j :=
          Finset.sum_congr rfl fun L hL => by rw [(Finset.mem_powersetCard.mp hL).2]
        rw [hconst, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_comm]
      · intro L hL; exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hL).2)
    calc
      (∑ S ∈ B.powerset, prob S * DswCubicOT.Bonferroni.upper S.card k)
          = ∑ S ∈ B.powerset, ∑ L ∈ upperTests B k,
              if L ⊆ S then prob S * (-1 : ℝ) ^ L.card else 0 := by
            refine Finset.sum_congr rfl fun S hS => ?_
            rw [hpt S hS, Finset.mul_sum, ← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext L; simp only [Finset.mem_filter, mem_upperTests]
            have hSB := Finset.mem_powerset.mp hS
            exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1.trans hSB, h2⟩, h1⟩, fun ⟨⟨_, h2⟩, h1⟩ => ⟨h1, h2⟩⟩
      _ = ∑ L ∈ upperTests B k, ∑ S ∈ B.powerset.filter (fun S => L ⊆ S),
            prob S * (-1 : ℝ) ^ L.card := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun L _ => by rw [Finset.sum_filter]
      _ = modelUpper G B k := by
            unfold modelUpper
            refine Finset.sum_congr rfl fun L hL => ?_
            rw [← Finset.sum_mul, sum_subset_prob B L w (mem_upperTests.mp hL).1, mul_comm]
  have hT : (∑ S ∈ B.powerset, prob S * (S.card.choose (2 * k + 1) : ℝ)) = modelTail G B k := by
    have hpt : ∀ S ∈ B.powerset,
        (S.card.choose (2 * k + 1) : ℝ) = ∑ _L ∈ S.powersetCard (2 * k + 1), (1 : ℝ) := by
      intro S _
      simp
    calc
      (∑ S ∈ B.powerset, prob S * (S.card.choose (2 * k + 1) : ℝ))
          = ∑ S ∈ B.powerset, ∑ L ∈ B.powersetCard (2 * k + 1),
              if L ⊆ S then prob S else 0 := by
            refine Finset.sum_congr rfl fun S hS => ?_
            rw [hpt S hS, Finset.mul_sum, ← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ => by ring
            ext L; simp only [Finset.mem_filter, Finset.mem_powersetCard]
            have hSB := Finset.mem_powerset.mp hS
            exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1.trans hSB, h2⟩, h1⟩, fun ⟨⟨_, h2⟩, h1⟩ => ⟨h1, h2⟩⟩
      _ = ∑ L ∈ B.powersetCard (2 * k + 1), ∑ S ∈ B.powerset.filter (fun S => L ⊆ S), prob S := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun L _ => by rw [Finset.sum_filter]
      _ = modelTail G B k := by
            unfold modelTail
            refine Finset.sum_congr rfl fun L hL =>
              sum_subset_prob B L w (Finset.mem_powersetCard.mp hL).1
  rw [← hA, ← hU, ← hT, ← Finset.sum_sub_distrib]
  constructor
  · exact Finset.sum_le_sum fun S hS =>
      mul_le_mul_of_nonneg_left (DswCubicOT.Bonferroni.block_bounds S.card k).2.1 (hprob_nn S hS)
  · refine Finset.sum_le_sum fun S hS => ?_
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (DswCubicOT.Bonferroni.block_bounds S.card k).2.2 (hprob_nn S hS)

end
end DswCubicOT.DoubleEmptyShortBlockProfile

namespace DswCubicOT.DoubleEmptyDyadicRoughSieve
noncomputable section

open DswCubicOT.DoubleEmptyBoundedRoughCRT DswCubicOT.DoubleEmptyShortProductSieve
open DswCubicOT.DoubleEmptyShortBlockProfile DswCubicOT.DoubleEmptyUnsharedPrime

variable {F : Type*} [Field F] [Fintype F]


theorem hitWeight_nonneg (π G : F[X]) : 0≤hitWeight π G :=
  sub_nonneg.mpr (localSurvival_le_one π G)

theorem hitWeight_le_two_div {π : F[X]} (hπ : Irreducible π) (G : F[X])
    (hq : 3≤Fintype.card F) : hitWeight π G≤2/(Fintype.card F : ℝ)^π.natDegree := by
  have hq₁ : 1≤Fintype.card F := by omega
  have hP : 3≤Fintype.card F^π.natDegree :=
    hq.trans (by simpa only [pow_one] using (pow_le_pow_right₀ hq₁ hπ.natDegree_pos))
  have hN : forbiddenCount π G≤2 := by unfold forbiddenCount; split <;> omega
  have hcast : (forbiddenCount π G : ℝ)≤2 := by exact_mod_cast hN
  have hv : (Fintype.card F : ℝ)^π.natDegree≠0 := by positivity
  unfold hitWeight localSurvival
  rw [Nat.cast_sub (hN.trans (by omega)),Nat.cast_pow]
  have he : 1-(((Fintype.card F : ℝ)^π.natDegree-(forbiddenCount π G : ℝ))/
      (Fintype.card F : ℝ)^π.natDegree) =
      (forbiddenCount π G : ℝ)/(Fintype.card F : ℝ)^π.natDegree := by field_simp; ring
  rw [he]
  exact div_le_div_of_nonneg_right hcast (by positivity)

theorem hitWeight_le_two_thirds {π : F[X]} (hπ : Irreducible π) (G : F[X])
    (hq : 3≤Fintype.card F) : hitWeight π G≤(2/3:ℝ) := by
  have hq₁ : 1≤Fintype.card F := by omega
  have hn : 3≤Fintype.card F^π.natDegree :=
    hq.trans (by simpa only [pow_one] using (pow_le_pow_right₀ hq₁ hπ.natDegree_pos))
  exact (hitWeight_le_two_div hπ G hq).trans
    (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast hn))

private theorem log_one_sub_ge_neg_three {u : ℝ} (hu : 0≤u) (hU : u≤2/3) :
    -3*u≤Real.log (1-u) := by
  have hp : 0<1-u := by linarith
  have hq : u/(1-u)≤3*u := (div_le_iff₀ hp).2 (by nlinarith [mul_nonneg hu (show 0≤2-3*u by linarith)])
  calc
    _ ≤ -(u/(1-u)) := by linarith
    _ = 1-(1-u)⁻¹ := by field_simp; ring
    _ ≤ _ := Real.one_sub_inv_le_log_of_pos hp

/-- A block with total hit mass at most two has a uniform local
survival constant. This comparison does not require any CRT fit. -/
theorem modelAvoid_ge_exp_neg_six (G : F[X]) (B : Finset F[X])
    (hB : ∀ π ∈ B, Irreducible π) (hq : 3≤Fintype.card F)
    (hMass : (∑ π ∈ B, hitWeight π G)≤2) : Real.exp (-6)≤modelAvoid G B := by
  have hv : 0<modelAvoid G B := prod_pos (fun π hπ => localSurvival_pos hq (hB π hπ) G)
  apply (Real.log_le_log_iff (Real.exp_pos _) hv).mp
  rw [Real.log_exp,modelAvoid,Real.log_prod (fun π hπ => (localSurvival_pos hq (hB π hπ) G).ne')]
  have hS : (∑ π ∈ B, -3*hitWeight π G)≤∑ π ∈ B, Real.log (localSurvival π G) := by
    apply sum_le_sum
    intro π hπ
    have hh := log_one_sub_ge_neg_three (hitWeight_nonneg π G) (hitWeight_le_two_thirds (hB π hπ) G hq)
    have he : 1-hitWeight π G=localSurvival π G := by unfold hitWeight; ring
    rwa [he] at hh
  rw [← mul_sum] at hS
  linarith only [hS,hMass]

/-- A nonnegative generating product bounds the distinguished
odd tail coefficient, with no factorial estimate required. -/
theorem modelTail_le_exp_four (G : F[X]) (B : Finset F[X]) (k : ℕ)
    (hMass : (∑ π ∈ B, hitWeight π G)≤2) :
    modelTail G B k≤Real.exp 4/(2:ℝ)^(2*k+1) := by
  let r := 2*k+1
  let u (π : F[X]) := hitWeight π G
  apply (le_div_iff₀ (by positivity : 0<(2:ℝ)^r)).2
  calc
    _ = ∑ L ∈ B.powersetCard r, ∏ π ∈ L, (2*u π) := by
      unfold modelTail
      rw [mul_comm,mul_sum]
      apply sum_congr rfl
      intro L hL
      rw [prod_mul_distrib,prod_const,(mem_powersetCard.mp hL).2]
    _ ≤ ∑ L ∈ B.powerset, ∏ π ∈ L, (2*u π) :=
      sum_le_sum_of_subset_of_nonneg
        (fun L hL => mem_powerset.mpr (mem_powersetCard.mp hL).1)
        (fun L _ _ => prod_nonneg fun π _ => mul_nonneg (by norm_num) (hitWeight_nonneg π G))
    _ = ∏ π ∈ B, (2*u π+1) := by
      rw [prod_add]
      simp only [prod_const_one,mul_one]
    _ ≤ ∏ π ∈ B, Real.exp (2*u π) :=
      prod_le_prod₀ (fun π _ => by dsimp only [u]; linarith [hitWeight_nonneg π G])
        (fun π _ => Real.add_one_le_exp _)
    _ = Real.exp (2*∑ π ∈ B, u π) := by rw [mul_sum,Real.exp_sum]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [hMass])

def localRelativeTail (k : ℕ) : ℝ := (3:ℝ)^10/(2:ℝ)^(2*k+1)

theorem modelTail_le_relative (G : F[X]) (B : Finset F[X]) (k : ℕ)
    (hB : ∀ π ∈ B, Irreducible π) (hq : 3≤Fintype.card F)
    (hMass : (∑ π ∈ B, hitWeight π G)≤2) :
    modelTail G B k≤localRelativeTail k*modelAvoid G B := by
  have h10 : Real.exp 10≤(3:ℝ)^10 := by
    rw [show (10:ℝ)=((10:ℕ):ℝ)*1 by norm_num,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
  calc
    _ ≤ Real.exp 4/(2:ℝ)^(2*k+1) := modelTail_le_exp_four G B k hMass
    _ = (Real.exp 10/(2:ℝ)^(2*k+1))*Real.exp (-6) := by
      rw [div_mul_eq_mul_div,← Real.exp_add]
      norm_num
    _ ≤ localRelativeTail k*Real.exp (-6) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h10 (by positivity)) (Real.exp_pos _).le
    _ ≤ _ := mul_le_mul_of_nonneg_left (modelAvoid_ge_exp_neg_six G B hB hq hMass)
        (by unfold localRelativeTail; positivity)

def dyadicCap (y i : ℕ) : ℕ := y/2^i

theorem dyadicCap_succ (y i : ℕ) : dyadicCap y (i+1)=dyadicCap y i/2 := by
  unfold dyadicCap
  rw [pow_succ,Nat.div_div_eq_div_mul]

theorem dyadicCap_antitone (y : ℕ) : Antitone (dyadicCap y) := by
  intro a b hab
  exact Nat.div_le_div_left (Nat.pow_le_pow_right (by decide : 0<2) hab) (by positivity)

def dyadicBlock {α : Type*} (T : Finset α) (deg : α → ℕ) (y i : ℕ) : Finset α :=
  T.filter (fun π => dyadicCap y (i+1)<deg π ∧ deg π≤dyadicCap y i)

theorem dyadicBlock_disjoint {α : Type*} (T : Finset α) (deg : α → ℕ) (y : ℕ) :
    Pairwise (Disjoint on dyadicBlock T deg y) := by
  intro i j hin
  apply Finset.disjoint_left.mpr
  intro π hi hj
  obtain ⟨hi₁,hi₂⟩ := (mem_filter.mp hi).2
  obtain ⟨hj₁,hj₂⟩ := (mem_filter.mp hj).2
  rcases lt_or_gt_of_ne hin with h | h
  · exact (not_lt_of_ge (hj₂.trans (dyadicCap_antitone y (by omega)))) hi₁
  · exact (not_lt_of_ge (hi₂.trans (dyadicCap_antitone y (by omega)))) hj₁

private theorem dyadicBlock_prefix {α : Type*} [DecidableEq α] (T : Finset α) (deg : α → ℕ) (y m : ℕ) :
    (range m).biUnion (dyadicBlock T deg y) =
      T.filter (fun π => dyadicCap y m<deg π ∧ deg π≤y) := by
  induction m with
  | zero =>
    rw [range_zero,biUnion_empty,eq_comm]
    apply filter_eq_empty_iff.mpr
    intro π _ hh
    have h := hh.1
    have h' := hh.2
    simp only [dyadicCap,pow_zero,Nat.div_one] at h
    omega
  | succ m ih =>
    rw [range_add_one,biUnion_insert,ih]
    have hDown : dyadicCap y (m+1)≤dyadicCap y m := dyadicCap_antitone y (by omega)
    have hUp : dyadicCap y m≤y := Nat.div_le_self _ _
    ext π
    simp only [dyadicBlock,mem_union,mem_filter]
    constructor
    · rintro (⟨hπ,hlo,hhi⟩ | ⟨hπ,hlo,hhi⟩)
      · exact ⟨hπ,hlo,hhi.trans hUp⟩
      · exact ⟨hπ,hDown.trans_lt hlo,hhi⟩
    · rintro ⟨hπ,hlo,hhi⟩
      by_cases h : deg π≤dyadicCap y m
      · exact Or.inl ⟨hπ,hlo,h⟩
      · exact Or.inr ⟨hπ,by omega,hhi⟩

theorem dyadicBlock_cover {α : Type*} [DecidableEq α] (T : Finset α) (deg : α → ℕ) (y : ℕ)
    (hT : ∀ π ∈ T, 0<deg π ∧ deg π≤y) :
    (range (y+1)).biUnion (dyadicBlock T deg y)=T := by
  have hc : dyadicCap y (y+1)=0 := by
    apply Nat.div_eq_of_lt
    exact (Nat.lt_pow_self (n := y) (a := 2) (by decide)).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  rw [dyadicBlock_prefix,hc]
  exact filter_true_of_mem hT

theorem dyadic_degree_cost (y k m : ℕ) :
    (∑ i ∈ range m, (2*(k+i)+1)*dyadicCap y i)≤(4*k+6)*y := by
  have hCap (i : ℕ) : (dyadicCap y i : ℝ)≤(y:ℝ)*(1/2:ℝ)^i := by
    have h := (le_div_iff₀ (show 0<(2:ℝ)^i by positivity)).2
      (show (dyadicCap y i : ℝ)*(2:ℝ)^i≤(y:ℝ) by exact_mod_cast Nat.div_mul_le_self y (2^i))
    rwa [one_div,inv_pow,← div_eq_mul_inv]
  have h := DswCubicOT.Bonferroni.dyadic_degree_allowance (2*(k:ℝ)) (y:ℝ)
    (by positivity) (by positivity) m (fun i => (dyadicCap y i : ℝ)) (fun i _ => hCap i)
  have h' : (↑(∑ i ∈ range m, (2*(k+i)+1)*dyadicCap y i) : ℝ)≤↑((4*k+6)*y) := by
    push_cast
    convert h using 1
    · apply sum_congr rfl
      intro i _
      ring
    · ring
  exact_mod_cast h'

private theorem sum_primeBand_weight (a b : ℕ) (w : ℕ → ℝ) :
    (∑ π ∈ primeBand (F := F) a b, w π.natDegree) =
      ∑ d ∈ Ico a (b+1), ((primesAtDegree (F := F) d).card : ℝ)*w d := by
  have hd : ((Ico a (b+1) : Finset ℕ) : Set ℕ).PairwiseDisjoint (primesAtDegree (F := F)) := by
    intro d _ e _ h
    exact disjoint_left.mpr (fun _ hd he => h ((mem_primesAtDegree_iff.mp hd).2.1.symm.trans
      (mem_primesAtDegree_iff.mp he).2.1))
  rw [primeBand,sum_biUnion hd]
  apply sum_congr rfl
  intro d _
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl (fun _ hπ => congrArg w (mem_primesAtDegree_iff.mp hπ).2.1)

/-- The total hit mass per dyadic degree interval is at most two
by the checked degreewise Frobenius count. -/
theorem dyadicBlock_hitMass_le (G : F[X]) (T : Finset F[X]) (y i : ℕ)
    (hT : ∀ π ∈ T, π.Monic ∧ Irreducible π) (hq : 3≤Fintype.card F) :
    (∑ π ∈ dyadicBlock T natDegree y i, hitWeight π G)≤2 := by
  let q := (Fintype.card F : ℝ)
  let b := dyadicCap y i
  let a := b/2+1
  let S := dyadicBlock T natDegree y i
  have hS : S⊆primeBand (F := F) a b := by
    intro π hπ
    obtain ⟨hπT,hlo,hhi⟩ := mem_filter.mp hπ
    rw [dyadicCap_succ] at hlo
    exact mem_primeBand_iff.mpr ⟨(hT π hπT).1,(hT π hπT).2,by change b/2+1≤_; omega,hhi⟩
  have ha : 0<(a:ℝ) := by dsimp only [a]; positivity
  have hCard : (Ico a (b+1)).card≤a := by
    rw [Nat.card_Ico]
    dsimp only [a]
    omega
  calc
    _ ≤ ∑ π ∈ S, (2:ℝ)/q^π.natDegree :=
      sum_le_sum (fun π hπ => hitWeight_le_two_div (hT π (mem_filter.mp hπ).1).2 G hq)
    _ ≤ ∑ π ∈ primeBand (F := F) a b, (2:ℝ)/q^π.natDegree :=
      sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => by positivity)
    _ = ∑ d ∈ Ico a (b+1), ((primesAtDegree (F := F) d).card : ℝ)*(2/q^d) :=
      sum_primeBand_weight (F := F) a b (fun d => (2:ℝ)/q^d)
    _ ≤ ∑ d ∈ Ico a (b+1), (2:ℝ)/a := by
      refine sum_le_sum fun d hd => ?_
      have haD : a≤d := (mem_Ico.mp hd).1
      have hD : 0<(d:ℝ) := ha.trans_le (by exact_mod_cast haD)
      have hN : ((primesAtDegree (F := F) d).card : ℝ)*d≤q^d := by
        dsimp only [q]
        exact_mod_cast primeDegreeMass_le (F := F) d (by dsimp only [a] at haD; omega)
      calc
        _ ≤ (2:ℝ)/d := by
          rw [← mul_div_assoc]
          apply (div_le_div_iff₀ (by positivity) hD).2
          nlinarith only [hN]
        _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) ha (by exact_mod_cast haD)
    _ = (((Ico a (b+1)).card : ℕ) : ℝ)*(2/a) := by simp [nsmul_eq_mul]
    _ ≤ _ := by
      rw [← mul_div_assoc]
      exact (div_le_iff₀ ha).2 (by nlinarith only [(show ((Ico a (b+1)).card : ℝ)≤a by exact_mod_cast hCard)])

private theorem modelUpper_le_exp (G : F[X]) (B : Finset F[X]) (k : ℕ)
    (hB : ∀ π ∈ B, π.Monic ∧ Irreducible π) (hq : 3≤Fintype.card F)
    (hMass : (∑ π ∈ B, hitWeight π G)≤2) :
    modelUpper G B k≤modelAvoid G B*Real.exp (localRelativeTail k) := by
  have hv : 0≤modelAvoid G B := prod_nonneg (fun π _ => localSurvival_nonneg π G)
  have hE := modelTail_le_relative G B k (fun π hπ => (hB π hπ).2) hq hMass
  have hU := (modelBlock_bounds G B k hB).2
  calc
    _ ≤ modelAvoid G B+localRelativeTail k*modelAvoid G B := by linarith only [hE,hU]
    _ = modelAvoid G B*(localRelativeTail k+1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hv

private theorem model_exp_estimates {ι : Type*} [DecidableEq ι]
    (G : F[X]) (J : Finset ι) (B : ι → Finset F[X]) (k : ι → ℕ)
    (hB : ∀ i ∈ J, ∀ π ∈ B i, π.Monic ∧ Irreducible π) (hq : 3≤Fintype.card F)
    (hMass : ∀ i ∈ J, (∑ π ∈ B i, hitWeight π G)≤2) :
    let v (i : ι) := modelAvoid G (B i)
    let u (i : ι) := modelUpper G (B i) (k i)
    let e (i : ι) := modelTail G (B i) (k i)
    let σ := ∑ i ∈ J, localRelativeTail (k i)
    (∏ i ∈ J, u i)≤(∏ i ∈ J, v i)*Real.exp σ ∧
      (∑ i ∈ J, e i*∏ j ∈ J.erase i, u j)≤(∏ i ∈ J, v i)*σ*Real.exp σ := by
  dsimp only
  let v (i : ι) := modelAvoid G (B i)
  let u (i : ι) := modelUpper G (B i) (k i)
  let e (i : ι) := modelTail G (B i) (k i)
  let δ (i : ι) := localRelativeTail (k i)
  let σ := ∑ i ∈ J, δ i
  let V := ∏ i ∈ J, v i
  have hV₀ (i : ι) : 0≤v i := prod_nonneg (fun π _ => localSurvival_nonneg π G)
  have hU₀ (i : ι) (hi : i ∈ J) : 0≤u i :=
    (hV₀ i).trans (modelBlock_bounds G (B i) (k i) (hB i hi)).1
  have hδ₀ (i : ι) : 0≤δ i := by dsimp only [δ,localRelativeTail]; positivity
  have hU (i : ι) (hi : i ∈ J) : u i≤v i*Real.exp (δ i) :=
    modelUpper_le_exp G (B i) (k i) (hB i hi) hq (hMass i hi)
  have hE (i : ι) (hi : i ∈ J) : e i≤δ i*v i :=
    modelTail_le_relative G (B i) (k i) (fun π hπ => (hB i hi π hπ).2) hq (hMass i hi)
  change (∏ i ∈ J, u i)≤V*Real.exp σ ∧
    (∑ i ∈ J, e i*∏ j ∈ J.erase i, u j)≤V*σ*Real.exp σ
  constructor
  · calc
      _ ≤ ∏ i ∈ J, v i*Real.exp (δ i) := prod_le_prod₀ hU₀ hU
      _ = _ := by rw [prod_mul_distrib,← Real.exp_sum]
  · calc
      _ ≤ ∑ i ∈ J, V*δ i*Real.exp σ := by
        apply sum_le_sum
        intro i hi
        have hSub : J.erase i⊆J := erase_subset _ _
        have hExp : (∑ j ∈ J.erase i, δ j)≤σ :=
          sum_le_sum_of_subset_of_nonneg hSub (fun j _ _ => hδ₀ j)
        have hPart :
            (∏ j ∈ J.erase i, u j)≤(∏ j ∈ J.erase i, v j)*Real.exp σ := by
          calc
            _ ≤ ∏ j ∈ J.erase i, v j*Real.exp (δ j) :=
              prod_le_prod₀ (fun j hj => hU₀ j (hSub hj)) (fun j hj => hU j (hSub hj))
            _ = (∏ j ∈ J.erase i, v j)*Real.exp (∑ j ∈ J.erase i, δ j) := by
              rw [prod_mul_distrib,← Real.exp_sum]
            _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExp)
              (prod_nonneg fun j _ => hV₀ j)
        calc
          _ ≤ (δ i*v i)*((∏ j ∈ J.erase i, v j)*Real.exp σ) :=
            mul_le_mul (hE i hi) hPart (prod_nonneg fun j hj => hU₀ j (hSub hj))
              (mul_nonneg (hδ₀ i) (hV₀ i))
          _ = (v i*(∏ j ∈ J.erase i, v j))*δ i*Real.exp σ := by ring
          _ = _ := by rw [mul_prod_erase J v hi]
      _ = _ := by rw [← sum_mul,← mul_sum]

/-- Uniform upper bound on the sum of the relative errors for
dyadic truncation at twice k plus twice the block index. -/
def relativeBlockTail (k : ℕ) : ℝ := (3:ℝ)^10/(2:ℝ)^(2*k)

theorem relativeBlockTail_sum_le (k m : ℕ) :
    (∑ i ∈ range m, localRelativeTail (k+i))≤relativeBlockTail k := by
  let a := localRelativeTail k
  have ha : 0≤a := by dsimp only [a,localRelativeTail]; positivity
  have hterm (i : ℕ) : localRelativeTail (k+i)=a*(1/4:ℝ)^i := by
    unfold a localRelativeTail
    rw [show 2*(k+i)+1=(2*k+1)+2*i by omega,pow_add,pow_mul,div_pow,one_pow]
    norm_num only [Nat.reducePow]
    field_simp
  have hGeom (n : ℕ) :
      (∑ i ∈ range n, (1/4:ℝ)^i)=(4/3)*(1-(1/4:ℝ)^n) := by
    induction n with
    | zero => norm_num
    | succ n ih => rw [sum_range_succ,ih,pow_succ]; ring
  have h2 : (∑ i ∈ range m, (1/4:ℝ)^i)≤2 := by rw [hGeom]; nlinarith [show 0≤(1/4:ℝ)^m by positivity]
  calc
    _ = a*∑ i ∈ range m, (1/4:ℝ)^i := by simp only [hterm,mul_sum]
    _ ≤ a*2 := mul_le_mul_of_nonneg_left h2 ha
    _ = _ := by
      unfold a localRelativeTail relativeBlockTail
      rw [pow_succ]
      field_simp
      simp only [pow_succ,mul_comm]

end
end DswCubicOT.DoubleEmptyDyadicRoughSieve
