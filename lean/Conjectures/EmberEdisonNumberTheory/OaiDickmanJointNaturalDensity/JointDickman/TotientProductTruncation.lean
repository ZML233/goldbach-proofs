import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.RemainderFailureWeight
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.AdditionRatioWindow
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.GraphResidueMean
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SampledSiteResponse
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LogarithmicAvoidanceRecurrence
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.FiniteProductTail
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SingularSeriesMoments

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/PrimeRangeOperators.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Finset

noncomputable def subsetAverage (P : Finset ℕ) (q : ℕ → ℝ) (F : Finset ℕ → ℝ) : ℝ :=
  ∑ S ∈ P.powerset, bernoulliSubsetMass P q S * F S

open Classical in
noncomputable def keptHighAverage (P Q : Finset ℕ) (F : Finset ℕ → ℝ) : ℝ :=
  ∑ S ∈ (P ∪ Q).powerset, bernoulliSubsetMass (P ∪ Q) (fun _ => (1 / 2 : ℝ)) S *
    (if S ∩ Q = Q then F (S ∩ P) else 0)

open Classical in
noncomputable def noHighAdditionAverage (P Q : Finset ℕ) (q : ℕ → ℝ)
    (k : ℝ) (F : Finset ℕ → ℝ) : ℝ :=
  ∑ S ∈ (P ∪ Q).powerset, ∑ T ∈ (P ∪ Q).powerset,
    jointRetentionMass (P ∪ Q) q S T *
      (if k ≤ ((S ∩ Q).card : ℝ) ∧ T ∩ Q = ∅ then F (T ∩ P) else 0)

theorem keptHighAverage_eq (P Q : Finset ℕ) (hd : Disjoint P Q) (F : Finset ℕ → ℝ) :
    keptHighAverage P Q F = (1 / 2 : ℝ)^Q.card * subsetAverage P (fun _ => 1 / 2) F :=
  fixed_high_retention_factor P Q hd F

theorem noHighAdditionAverage_eq (P Q : Finset ℕ) (hd : Disjoint P Q)
    (q : ℕ → ℝ) (k : ℝ) (F : Finset ℕ → ℝ) :
    noHighAdditionAverage P Q q k F = highNoAdditionMass Q q k *
      subsetAverage P (fun p => q p / 2) F := high_low_thinning_factor P Q hd q k F

theorem subsetAverage_const_mul (P : Finset ℕ) (q : ℕ → ℝ) (c : ℝ) (F : Finset ℕ → ℝ) :
    subsetAverage P q (fun S => c * F S) = c * subsetAverage P q F := by
  unfold subsetAverage
  rw [mul_sum]
  apply sum_congr rfl
  intro S _
  ring

theorem subsetAverage_le_const (P : Finset ℕ) (q : ℕ → ℝ)
    (hq : ∀ p ∈ P, 0 ≤ q p ∧ q p ≤ 1) (F : Finset ℕ → ℝ) (K : ℝ)
    (hF : ∀ S ⊆ P, F S ≤ K) : subsetAverage P q F ≤ K := by
  calc
    _ ≤ ∑ S ∈ P.powerset, bernoulliSubsetMass P q S * K :=
      sum_le_sum (fun S hS => mul_le_mul_of_nonneg_left (hF S (mem_powerset.mp hS))
        (bernoulliSubsetMass_nonneg (mem_powerset.mp hS) hq))
    _ = K := by rw [← sum_mul, bernoulliSubsetMass_sum, one_mul]

theorem highNoAdditionMass_nonneg (Q : Finset ℕ) (q : ℕ → ℝ) (k : ℝ)
    (hq : ∀ p ∈ Q, 0 ≤ q p ∧ q p ≤ 1) : 0 ≤ highNoAdditionMass Q q k := by
  unfold highNoAdditionMass
  apply sum_nonneg
  intro S hS
  split_ifs
  · unfold jointRetentionMass subsetRetentionMass
    simp only [empty_subset, ite_true]
    exact mul_nonneg (bernoulliSubsetMass_nonneg (mem_powerset.mp hS) hq) (by positivity)
  · exact le_rfl


theorem keptHighAverage_pair_bound (P Q R S : Finset ℕ) (hPQ : Disjoint P Q)
    (hRS : Disjoint R S) (F : Finset ℕ → Finset ℕ → ℝ) (K : ℝ)
    (hF : ∀ A ⊆ P, ∀ D ⊆ R, F A D ≤ K) :
    keptHighAverage P Q (fun A => keptHighAverage R S (F A)) ≤
      (1 / 2 : ℝ)^Q.card * (1 / 2 : ℝ)^S.card * K := by
  rw [keptHighAverage_eq P Q hPQ]
  have hi (A : Finset ℕ) (hA : A ⊆ P) : keptHighAverage R S (F A) ≤ (1 / 2 : ℝ)^S.card * K := by
    rw [keptHighAverage_eq R S hRS]
    exact mul_le_mul_of_nonneg_left
      (subsetAverage_le_const R (fun _ => 1 / 2) (by intros; norm_num) (F A) K (hF A hA)) (by positivity)
  have hh := mul_le_mul_of_nonneg_left
    (subsetAverage_le_const P (fun _ => 1 / 2) (by intros; norm_num) _ _ hi)
    (show (0 : ℝ) ≤ (1 / 2 : ℝ)^Q.card by positivity)
  convert hh using 1; ring


theorem noHighAdditionAverage_pair_eq (P Q : Finset ℕ) (hd : Disjoint P Q)
    (q r : ℕ → ℝ) (k : ℝ) (F : Finset ℕ → Finset ℕ → ℝ) :
    noHighAdditionAverage P Q r k (fun V => noHighAdditionAverage P Q q k (fun U => F U V)) =
      highNoAdditionMass Q r k * highNoAdditionMass Q q k *
        subsetAverage P (fun p => r p / 2) (fun V => subsetAverage P (fun p => q p / 2) (fun U => F U V)) := by
  rw [noHighAdditionAverage_eq P Q hd]
  simp_rw [noHighAdditionAverage_eq P Q hd]
  rw [subsetAverage_const_mul]
  ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/AmplificationPrimeRanges.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Finset

noncomputable def upperAdditionPrimes (B : ℕ) (Y : ℝ) : Finset ℕ :=
  auxiliaryPrimes B \ additionPrimes B Y

theorem additionPrimes_eq_filter (B : ℕ) (Y : ℝ) :
    additionPrimes B Y = (auxiliaryPrimes B).filter (fun p : ℕ => Real.log p ≤ Y) := by
  classical
  ext p
  constructor
  · intro hp
    have haux := additionPrimes_subset_auxiliary B Y hp
    refine mem_filter.mpr ⟨haux, ?_⟩
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (additionPrimes_prime B Y p hp).pos
    apply (Real.log_le_iff_le_exp hp0).mpr
    have hh := (Nat.mem_primesLE.mp (mem_filter.mp hp).1).1
    exact (Nat.le_floor_iff (Real.exp_pos _).le).mp hh |>.trans
      (Real.exp_le_exp.mpr (min_le_left _ _))
  · intro hp
    obtain ⟨haux, hlog⟩ := mem_filter.mp hp
    have hprime := auxiliaryPrimes_prime B p haux
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hprime.pos
    have hu : (p : ℝ) ≤ Real.exp (4 * (B : ℝ)) := by
      exact (Nat.le_floor_iff (Real.exp_pos _).le).mp
        (Nat.mem_primesLE.mp (mem_filter.mp haux).1).1
    have hy : (p : ℝ) ≤ Real.exp Y := (Real.log_le_iff_le_exp hp0).mp hlog
    have hmin : (p : ℝ) ≤ Real.exp (min Y (4 * B)) := by
      rcases le_total Y (4 * (B : ℝ)) with h | h
      · simpa only [min_eq_left h] using hy
      · simpa only [min_eq_right h] using hu
    exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor hmin, hprime⟩, (mem_filter.mp haux).2⟩

theorem additionPrimeRanges_disjoint (B : ℕ) (Y : ℝ) :
    Disjoint (additionPrimes B Y) (upperAdditionPrimes B Y) := disjoint_sdiff_self_right

theorem additionPrimeRanges_union (B : ℕ) (Y : ℝ) :
    additionPrimes B Y ∪ upperAdditionPrimes B Y = auxiliaryPrimes B :=
  union_sdiff_of_subset (additionPrimes_subset_auxiliary B Y)

theorem selected_upperAdditionPrimes {B : ℕ} {Y : ℝ} {A : Finset ℕ}
    (hA : A ⊆ auxiliaryPrimes B) : A ∩ upperAdditionPrimes B Y = highPrimePart Y A := by
  classical
  ext p
  simp only [upperAdditionPrimes, additionPrimes_eq_filter, mem_inter, mem_sdiff,
    mem_filter, highPrimePart]
  constructor
  · rintro ⟨ha, _, hn⟩
    exact ⟨ha, lt_of_not_ge (fun h => hn ⟨hA ha, h⟩)⟩
  · rintro ⟨ha, hh⟩
    exact ⟨ha, hA ha, fun h => not_le_of_gt hh h.2⟩

theorem selected_additionPrimeRanges_union {B : ℕ} {Y : ℝ} {A : Finset ℕ}
    (hA : A ⊆ auxiliaryPrimes B) :
    (A ∩ additionPrimes B Y) ∪ (A ∩ upperAdditionPrimes B Y) = A := by
  rw [← inter_union_distrib_left, additionPrimeRanges_union, inter_eq_left.mpr hA]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/PrimeSiteResidues.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

theorem primeSite_modEq {P : Finset ℕ} {q n m : ℕ}
    (hP : ∀ p ∈ P, p ∣ q) (h : n ≡ m [MOD q]) :
    P.filter (fun p => p ∣ n) = P.filter (fun p => p ∣ m) := by
  ext p
  simp only [mem_filter]
  exact and_congr_right (fun hp => h.dvd_iff (hP p hp))

theorem consecutive_site_mean_at_multiple (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    {q : ℕ} [NeZero q] (hd : (∏ p ∈ P, p) ∣ q)
    (F : Finset ℕ → Finset ℕ → ℝ) :
    (∑ a : ZMod q, F (P.filter (fun p => p ∣ a.val)) (P.filter (fun p => p ∣ a.val+1))) / (q : ℝ) =
      (∑ n ∈ range (∏ p ∈ P, p), F (P.filter (fun p => p ∣ n)) (P.filter (fun p => p ∣ n+1))) /
        (∏ p ∈ P, (p : ℝ)) := by
  classical
  let d := ∏ p ∈ P, p
  let : NeZero d := ⟨prod_ne_zero_iff.mpr (fun p hp => (hP p hp).ne_zero)⟩
  let G (a : ZMod d) := F (P.filter (fun p => p ∣ a.val)) (P.filter (fun p => p ∣ a.val+1))
  have hpd : ∀ p ∈ P, p ∣ d := fun p hp => dvd_prod_of_mem id hp
  have hG (n : ℕ) : G (n : ZMod d) =
      F (P.filter (fun p => p ∣ n)) (P.filter (fun p => p ∣ n+1)) := by
    dsimp only [G]
    rw [ZMod.val_natCast, primeSite_modEq hpd (Nat.mod_modEq n d),
      primeSite_modEq hpd ((Nat.mod_modEq n d).add_right 1)]
  have h := residue_quotient_mean hd G
  simp only [hG] at h
  have hs := residue_sum_eq_range (fun a => (G a : ℂ))
  have hs' : (∑ a : ZMod d, G a) = ∑ n ∈ range d, G n := by exact_mod_cast hs
  rw [hs'] at h
  simp only [hG] at h
  simpa only [d, Nat.cast_prod] using h

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/AmplificationSmoothCutoff.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

noncomputable def amplificationBump : ContDiffBump (11/8 : ℝ) where
  rIn := 1/8
  rOut := 1/4
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

theorem amplificationBump_bounds (x : ℝ) : 0 ≤ amplificationBump x ∧ amplificationBump x ≤ 1 :=
  ⟨amplificationBump.nonneg, amplificationBump.le_one⟩

theorem amplificationBump_one {x : ℝ} (hx : x ∈ Set.Icc (5/4 : ℝ) (3/2)) :
    amplificationBump x = 1 := by
  apply amplificationBump.one_of_mem_closedBall
  change dist x (11/8 : ℝ) ≤ (1/8 : ℝ)
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith [hx.1,hx.2]

theorem amplificationBump_zero {x : ℝ} (hx : x ≤ 1 ∨ 2 ≤ x) : amplificationBump x = 0 := by
  apply amplificationBump.zero_of_le_dist
  change (1/4 : ℝ) ≤ dist x (11/8 : ℝ)
  rw [Real.dist_eq]
  rcases hx with h | h
  · rw [abs_of_nonpos (by linarith)]
    linarith
  · rw [abs_of_nonneg (by linarith)]
    linarith

theorem amplificationBump_support {x : ℝ} (hx : amplificationBump x ≠ 0) : 1 < x ∧ x < 2 := by
  constructor
  · by_contra h
    exact hx (amplificationBump_zero (Or.inl (le_of_not_gt h)))
  · by_contra h
    exact hx (amplificationBump_zero (Or.inr (le_of_not_gt h)))

theorem amplificationBump_contDiff : ContDiff ℝ (⊤ : ℕ∞) (fun x => amplificationBump x) :=
  amplificationBump.contDiff

theorem amplificationBump_compactSupport : HasCompactSupport (fun x => amplificationBump x) :=
  amplificationBump.hasCompactSupport

noncomputable def amplificationSmoothWeight (B T a c : ℕ) : ℝ :=
  amplificationBump (Real.log c / B) * amplificationBump ((a : ℝ) / ((T : ℝ)*c))

theorem amplificationSmoothWeight_bounds (B T a c : ℕ) :
    0 ≤ amplificationSmoothWeight B T a c ∧ amplificationSmoothWeight B T a c ≤ 1 := by
  obtain ⟨h0,h1⟩ := amplificationBump_bounds (Real.log c / B)
  obtain ⟨h0',h1'⟩ := amplificationBump_bounds ((a : ℝ) / ((T : ℝ)*c))
  exact ⟨mul_nonneg h0 h0', (mul_le_mul h1 h1' h0' (by norm_num)).trans_eq (by norm_num)⟩

theorem amplificationSmoothWeight_one {B T a c : ℕ} (hB : 0 < B) (hT : 0 < T)
    (hc : c ∈ amplificationInteriorC B) (ha : a ∈ amplificationInteriorA T c) :
    amplificationSmoothWeight B T a c = 1 := by
  obtain ⟨hcl,hcu⟩ := amplificationInteriorC_bounds hc
  have hc0 : (0 : ℝ) < c := (Real.exp_pos _).trans hcl
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have hTC0 := mul_pos hT0 hc0
  have hlog : Real.log c / B ∈ Set.Icc (5/4 : ℝ) (3/2) := by
    constructor
    · apply (le_div_iff₀ hB0).mpr
      have hh := Real.log_le_log (Real.exp_pos _) hcl.le
      simpa only [Real.log_exp] using hh
    · apply (div_le_iff₀ hB0).mpr
      have hh := Real.log_le_log hc0 hcu
      simpa only [Real.log_exp] using hh
  have hr : (a : ℝ) / ((T : ℝ)*c) ∈ Set.Icc (5/4 : ℝ) (3/2) := by
    obtain ⟨hal,hau⟩ := mem_Ioc.mp ha
    constructor
    · apply (le_div_iff₀ hTC0).mpr
      have hh := (Nat.floor_lt (by positivity : (0 : ℝ) ≤ (5/4 : ℝ)*T*c)).mp hal
      nlinarith only [hh]
    · apply (div_le_iff₀ hTC0).mpr
      have hh := (Nat.le_floor_iff (by positivity : (0 : ℝ) ≤ (3/2 : ℝ)*T*c)).mp hau
      nlinarith only [hh]
  rw [amplificationSmoothWeight, amplificationBump_one hlog, amplificationBump_one hr, one_mul]

theorem amplificationSmoothWeight_one_on_interior {B T a c : ℕ} (hB : 0 < B) (hT : 0 < T)
    (h : (a,c) ∈ amplificationInteriorPairs B T) : amplificationSmoothWeight B T a c = 1 := by
  obtain ⟨d,hd,he⟩ := mem_biUnion.mp h
  obtain ⟨b,hb,he⟩ := mem_image.mp he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  exact amplificationSmoothWeight_one hB hT hd hb

open Classical in
theorem amplificationSmoothWeight_support {B T : ℕ} (hB : 0 < B) (hT : 0 < T)
    (a c : ℕ) (h : (a,c) ∉ amplificationCoefficientPairs B T) :
    amplificationSmoothWeight B T a c = 0 := by
  by_contra hn
  have hs := mul_ne_zero_iff.mp hn
  obtain ⟨hcl,hcu⟩ := amplificationBump_support hs.1
  obtain ⟨hal,hau⟩ := amplificationBump_support hs.2
  have hc : 0 < c := by
    by_contra hc
    have hz : c = 0 := by omega
    subst c
    norm_num at hcl
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have hTC0 := mul_pos hT0 hc0
  apply h
  apply (mem_amplificationCoefficientPairs hB).mpr
  have hcl' : (B : ℝ) < Real.log c := by
    have hh := (lt_div_iff₀ hB0).mp hcl
    simpa only [one_mul] using hh
  have hcu' := (div_lt_iff₀ hB0).mp hcu
  have hal' := (lt_div_iff₀ hTC0).mp hal
  have hau' := (div_lt_iff₀ hTC0).mp hau
  refine ⟨?_,?_,?_,?_⟩
  · exact (Real.exp_le_exp.mpr hcl'.le).trans_eq (Real.exp_log hc0)
  · exact (Real.exp_log hc0).symm.trans_le (Real.exp_le_exp.mpr hcu'.le)
  · exact_mod_cast (by simpa only [one_mul] using hal'.le : (T : ℝ)*c ≤ a)
  · have hh : (a : ℝ) < (2*T*c : ℕ) := by push_cast; nlinarith only [hau']
    exact_mod_cast hh

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/SievePrefixProduct.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter Classical
open scoped Topology

theorem prefix_reciprocal_removed_lower
    (hM : PublishedInputs.PrimeReciprocalMertensInput) {κ g ε : ℝ}
    (hκ : 0 < κ) (hg : 0 < g) (hg1 : g ≤ 1) (hε : 0 < ε) :
    ∀ᶠ B : ℕ in atTop, ∀ E : Finset ℕ, E ⊆ auxiliaryPrimes B →
      (∏ p ∈ E, p : ℕ) ≤ Real.exp (κ*B) →
      (g-ε)*auxiliaryLogLength B ≤
        ∑ p ∈ primePrefix B g (auxiliaryPrimes B) \ E, 1/(p : ℝ) := by
  have hm := prefix_reciprocal_mean_tendsto hM hg hg1
  filter_upwards [hm.eventually (Ioi_mem_nhds (by linarith : g-ε/2 < g)),
    auxiliary_selected_reciprocal_sum_small hκ,
    auxiliaryLogLength_tendsto.eventually_ge_atTop (2/ε),
    auxiliaryLogLength_tendsto.eventually_gt_atTop 0] with B hmean hEbound hlarge hℓ
  intro E hE hprod
  let Q := primePrefix B g (auxiliaryPrimes B)
  have hsum : (g-ε/2)*auxiliaryLogLength B ≤ ∑ p ∈ Q, 1/(p : ℝ) :=
    ((lt_div_iff₀ hℓ).mp hmean).le
  have herr : (∑ p ∈ Q ∩ E, 1/(p : ℝ)) ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg inter_subset_right (by intros; positivity)).trans (hEbound E hE hprod)
  have he := sum_sdiff (f := fun p : ℕ => 1/(p : ℝ)) (show Q ∩ E ⊆ Q from inter_subset_left)
  have hset : Q \ (Q ∩ E) = Q \ E := by
    ext p
    simp only [Finset.mem_sdiff,Finset.mem_inter]
    tauto
  rw [hset] at he
  have hlarge' := (div_le_iff₀ hε).mp hlarge
  nlinarith

theorem numeric_sieve_prefix_product
    (hM : PublishedInputs.PrimeReciprocalMertensInput) {κ g ε : ℝ}
    (hκ : 0 < κ) (hg : 0 < g) (hg1 : g ≤ 1) (hε : 0 < ε) :
    ∀ᶠ B : ℕ in atTop, ∀ (E : Finset ℕ) (q : ℝ), E ⊆ auxiliaryPrimes B →
      (∏ p ∈ E, p : ℕ) ≤ Real.exp (κ*B) → 0 ≤ q → q ≤ 1 →
      (∏ p ∈ primePrefix B g (auxiliaryPrimes B) \ E, (1-(3/2-q)/(p : ℝ))) ≤
        Real.exp ((-(3/2-q)*g+ε)*auxiliaryLogLength B) := by
  filter_upwards [prefix_reciprocal_removed_lower hM hκ hg hg1 (half_pos hε),
    auxiliaryLogLength_tendsto.eventually_gt_atTop 0] with B hsum hℓ
  intro E q hE hprod hq hq1
  let P := primePrefix B g (auxiliaryPrimes B) \ E
  have hprime (p : ℕ) (hp : p ∈ P) : p.Prime := by
    apply auxiliaryPrimes_prime B p
    have hQ : primePrefix B g (auxiliaryPrimes B) ⊆ auxiliaryPrimes B := by
      unfold primePrefix
      split_ifs
      · exact filter_subset _ _
      · exact subset_rfl
    exact hQ (mem_sdiff.mp hp).1
  have hprodexp : (∏ p ∈ P, (1-(3/2-q)/(p : ℝ))) ≤
      Real.exp (-(3/2-q)*(∑ p ∈ P, 1/(p : ℝ))) := by
    calc
      _ ≤ ∏ p ∈ P, Real.exp (-(3/2-q)/(p : ℝ)) := by
        apply prod_le_prod₀
        · intro p hp
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hprime p hp).two_le
          apply sub_nonneg.mpr
          exact (div_le_one (by linarith : (0 : ℝ) < p)).mpr (by linarith)
        · intro p _
          simpa only [neg_div,sub_eq_add_neg,add_comm] using
            Real.add_one_le_exp (-(3/2-q)/(p : ℝ))
      _ = _ := by
        rw [← Real.exp_sum]
        congr 1
        rw [mul_sum]
        apply sum_congr rfl
        intro p _
        ring
  refine hprodexp.trans (Real.exp_le_exp.mpr ?_)
  have hm := hsum E hE hprod
  have hc : 0 ≤ 3/2-q := by linarith
  have hh := mul_le_mul_of_nonpos_left hm (neg_nonpos.mpr hc)
  have hεℓ := mul_nonneg hε.le hℓ.le
  nlinarith

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/NumericPrefixHarmonic.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter Classical
open scoped Topology

noncomputable def numericAdditionSieveCutoff (B : ℕ) (g : ℝ) : ℕ :=
  ⌊Real.exp ((B : ℝ)^g)⌋₊


theorem numeric_prefix_harmonic_bound
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    {κ g ε : ℝ} (hκ : 0 < κ) (hg : 0 < g) (hg1 : g < 1) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ B : ℕ in atTop,
      ∀ (E : Finset ℕ) (a b c d : ℤ) (q W : ℝ) (u v : ℕ),
        E ⊆ auxiliaryPrimes B → (∏ p ∈ E, p : ℕ) ≤ Real.exp (κ*B) →
        0 ≤ q → q ≤ 1 → 0 < W → u ≤ v →
        (∀ p ∈ primePrefix B g (auxiliaryPrimes B) \ E,
          (b : ZMod p) ≠ 0 ∧ (d : ZMod p) ≠ 0 ∧ (a : ZMod p)*d-c*b ≠ 0) →
        (∀ n ∈ Ico u v, W ≤ (a : ℝ)+(b : ℝ)*n) →
        (∑ n ∈ Ico u v, (∏ p ∈ primePrefix B g (auxiliaryPrimes B) \ E,
          residueWeight q 0 ((a : ZMod p)+b*n)*residueWeight (1/2) 0 ((c : ZMod p)+d*n))/
            ((a : ℝ)+(b : ℝ)*n)) ≤
          K*((v : ℝ)-u)/W*Real.exp ((-(3/2-q)*g+ε)*auxiliaryLogLength B)+
            2*(numericAdditionSieveCutoff B g+1 : ℝ)*(numericAdditionSieveCutoff B g : ℝ)^2/W := by
  obtain ⟨K,hK,hbound⟩ := mixed_affine_harmonic_sieve hFord hM
  refine ⟨K,hK,?_⟩
  filter_upwards [numeric_sieve_prefix_product hM hκ hg hg1.le hε,
    eventually_ge_atTop 1, auxiliaryCutoff_tendsto.eventually_ge_atTop 4] with B hprod hB hcut
  intro E a b c d q W u v hE hEsize hq hq1 hW huv hdet hden
  let P := primePrefix B g (auxiliaryPrimes B) \ E
  let Z := numericAdditionSieveCutoff B g
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hZ : 2 ≤ Z := by
    apply Nat.le_floor
    change (2 : ℝ) ≤ Real.exp ((B : ℝ)^g)
    have hp : (1 : ℝ) ≤ (B : ℝ)^g := Real.one_le_rpow hB1 hg.le
    have he := Real.add_one_le_exp ((B : ℝ)^g)
    linarith
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime ∧ p ≤ Z ∧ 4 ≤ p := by
    have hpre := mem_sdiff.mp hp
    have hmemb : p ∈ (auxiliaryPrimes B).filter (fun p : ℕ => Real.log p ≤ (B : ℝ)^g) := by
      simpa only [primePrefix,ite_eq_left hg1] using hpre.1
    have hpA : p ∈ auxiliaryPrimes B := (mem_filter.mp hmemb).1
    have hprime := auxiliaryPrimes_prime B p hpA
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hprime.pos
    have hlog : Real.log p ≤ (B : ℝ)^g := (mem_filter.mp hmemb).2
    have hpZ : p ≤ Z := Nat.le_floor (by
      simpa only [Real.exp_log hp0] using Real.exp_le_exp.mpr hlog)
    have hp4 : 4 ≤ p := by
      have hh := (mem_filter.mp hpA).2
      have hNat : auxiliaryCutoff B < p := by exact_mod_cast hh
      omega
    exact ⟨hprime,hpZ,hp4⟩
  have hh := hbound P a b c d q W u v Z hq hq1 hW huv hZ hP hdet hden
  have he := hprod E q hE hEsize hq hq1
  have hnon : 0 ≤ K*((v : ℝ)-u) := mul_nonneg hK.le (sub_nonneg.mpr (by exact_mod_cast huv))
  refine hh.trans ?_
  calc
    _ ≤ (K*((v : ℝ)-u)*Real.exp ((-(3/2-q)*g+ε)*auxiliaryLogLength B)+2*(Z+1 : ℝ)*(Z : ℝ)^2)/W :=
      div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left he hnon) le_rfl) hW.le
    _ = _ := by dsimp [Z]; ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/BlockPrimeSites.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

noncomputable def rootHitType {ι : Type*} [DecidableEq ι]
    (I : Finset ι) {p : ℕ} (root : ι → ZMod p) (r : ZMod p) : I.powerset :=
  ⟨rootHitSet I root r, mem_powerset.mpr (filter_subset _ _)⟩

theorem root_site_pushMass {ι : Type*} [DecidableEq ι]
    (I : Finset ι) {p : ℕ} [NeZero p] (root : ι → ZMod p)
    (hinj : Set.InjOn root I) :
    finitePushMass (fun (_ : ZMod p) => 1/(p : ℝ)) (rootHitType I root) =
      fun S => categoricalSubsetMass I (fun _ => 1/(p : ℝ)) S.val := by
  classical
  funext S
  have h := root_site_uniform_mean I root hinj
    (fun R => if R = S.val then (1 : ℝ) else 0)
  have hr : (∑ R ∈ I.powerset, categoricalSubsetMass I (fun _ => 1/(p : ℝ)) R *
      (if R = S.val then (1 : ℝ) else 0)) =
      categoricalSubsetMass I (fun _ => 1/(p : ℝ)) S.val := by
    simp only [mul_ite, mul_one, mul_zero]
    exact sum_ite_eq' I.powerset S.val _ |>.trans (ite_eq_left S.property)
  rw [hr] at h
  simpa only [finitePushMass, rootHitType, Subtype.ext_iff, sum_div,
    ite_div, zero_div] using h

noncomputable def blockSiteRoot (M p : ℕ) (i : Fin M) : ZMod p :=
  -((i.val+1 : ℕ) : ZMod p)

theorem blockSiteRoot_injective (M p : ℕ) (hp : M < p) :
    Function.Injective (blockSiteRoot M p) := by
  intro i k hik
  have hcast : ((i.val+1 : ℕ) : ZMod p) = ((k.val+1 : ℕ) : ZMod p) :=
    neg_injective hik
  have hv := congrArg ZMod.val hcast
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
  apply Fin.ext
  omega

noncomputable def blockPrimeHit (M p : ℕ) (r : ZMod p) : (univ : Finset (Fin M)).powerset :=
  rootHitType univ (blockSiteRoot M p) r

theorem blockPrimeHit_divisibility (M p n : ℕ) (i : Fin M) :
    i ∈ (blockPrimeHit M p (n : ZMod p)).val ↔ p ∣ n+(i.val+1) := by
  change (i ∈ rootHitSet univ (blockSiteRoot M p) (n : ZMod p)) ↔ _
  unfold rootHitSet
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, blockSiteRoot]
  rw [← ZMod.natCast_eq_zero_iff]
  simp only [Nat.cast_add, Nat.cast_one]
  constructor
  · intro h
    rw [← h]
    ring
  · intro h
    exact (eq_neg_of_add_eq_zero_left h).symm

theorem blockPrimeHit_pushMass (M p : ℕ) [NeZero p] (hp : M < p) :
    finitePushMass (fun (_ : ZMod p) => 1/(p : ℝ)) (blockPrimeHit M p) =
      fun S => categoricalSubsetMass univ (fun _ : Fin M => 1/(p : ℝ)) S.val :=
  root_site_pushMass univ (blockSiteRoot M p)
    (fun _ _ _ _ h => blockSiteRoot_injective M p hp h)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/TotientProductTruncation.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Classical

noncomputable def totientLocalProduct (Y n : ℕ) : ℝ :=
  ∏ p ∈ Nat.primesLE Y, if p ∣ n then 1+1/((p : ℝ)-1) else 1

theorem prime_totient_increment_bound {p : ℕ} (hp : p.Prime) :
    0 ≤ 1/((p : ℝ)-1) / p ∧ 1/((p : ℝ)-1) / p ≤ 2/(p : ℝ)^2 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hp1 : 0 < (p : ℝ)-1 := by linarith
  constructor
  · positivity
  · rw [div_le_iff₀ hp0,div_le_iff₀ hp1]
    field_simp
    nlinarith

theorem prime_totient_increment_sum (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    (∑ p ∈ P, 1/((p : ℝ)-1)/p) ≤ 2 := by
  calc
    _ ≤ ∑ p ∈ P, 2/(p : ℝ)^2 :=
      sum_le_sum (fun p hp => (prime_totient_increment_bound (hP p hp)).2)
    _ = 2*∑ p ∈ P, 1/(p : ℝ)^2 := by rw [mul_sum]; congr 1; ext; ring
    _ ≤ 2*1 := mul_le_mul_of_nonneg_left
      (by
        simpa using (sum_reciprocal_square_tail P (show (1 : ℕ) ≠ 0 by omega)
          (fun p hp => (hP p hp).one_lt))) (by norm_num)
    _ = 2 := by ring

theorem prime_totient_increment_tail {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {Y : ℕ} (hY : 0 < Y) (hPY : ∀ p ∈ P, Y < p) :
    (∑ p ∈ P, 1/((p : ℝ)-1)/p) ≤ 2/(Y : ℝ) := by
  calc
    _ ≤ ∑ p ∈ P, 2/(p : ℝ)^2 :=
      sum_le_sum (fun p hp => (prime_totient_increment_bound (hP p hp)).2)
    _ = 2*∑ p ∈ P, 1/(p : ℝ)^2 := by rw [mul_sum]; congr 1; ext; ring
    _ ≤ 2*(1/(Y : ℝ)) := mul_le_mul_of_nonneg_left
      (sum_reciprocal_square_tail P (Nat.ne_of_gt hY) hPY) (by norm_num)
    _ = _ := by ring

theorem totientLocalProduct_eq_ratio {n Y : ℕ} (hn : 0 < n) (hnY : n ≤ Y) :
    totientLocalProduct Y n = (n : ℝ)/n.totient := by
  have hfac : n.primeFactors = (Nat.primesLE Y).filter (fun p => p ∣ n) := by
    ext p
    simp only [mem_filter,Nat.mem_primesLE,Nat.mem_primeFactors]
    constructor
    · rintro ⟨hp,hd,_⟩
      exact ⟨⟨(Nat.le_of_dvd hn hd).trans hnY,hp⟩,hd⟩
    · rintro ⟨⟨_,hp⟩,hd⟩
      exact ⟨hp,hd,Nat.ne_of_gt hn⟩
  have he : (n : ℝ)/n.totient = ∏ p ∈ n.primeFactors, (1-1/(p : ℝ))⁻¹ := by
    rw [totient_eq_prime_product_real,prod_inv_distrib]
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
    field_simp
  rw [he,totientLocalProduct,← prod_filter,← hfac]
  apply prod_congr rfl
  intro p hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hp1 : (p : ℝ)-1 ≠ 0 := by linarith
  field_simp
  ring

theorem totientLocalProduct_mono {Y Z : ℕ} (hYZ : Y ≤ Z) (n : ℕ) :
    totientLocalProduct Y n ≤ totientLocalProduct Z n := by
  unfold totientLocalProduct
  apply prod_le_prod_of_subset_of_one_le₀
  · intro p hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans hYZ,
      (Nat.mem_primesLE.mp hp).2⟩
  · intro p hp
    split_ifs
    · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
      exact add_nonneg zero_le_one (div_nonneg zero_le_one (by linarith))
    · norm_num
  · intro p hp _
    split_ifs
    · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
      have : 0 ≤ 1/((p : ℝ)-1) := div_nonneg zero_le_one (by linarith)
      linarith
    · exact le_rfl

theorem totientLocalProduct_mean_error (Y U : ℕ) (hY : 0 < Y) :
    (∑ n ∈ Ioc 0 U, |(n : ℝ)/n.totient-totientLocalProduct Y n|) ≤
      (2*Real.exp 2)*(U : ℝ)/Y := by
  let P := Nat.primesLE (max U Y)
  let Q := Nat.primesLE Y
  have hQP : Q ⊆ P := by
    intro p hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans (le_max_right _ _),
      (Nat.mem_primesLE.mp hp).2⟩
  have hP p (hp : p ∈ P) := (Nat.mem_primesLE.mp hp).2
  have hb p (hp : p ∈ P) : 0 ≤ 1/((p : ℝ)-1) := by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hP p hp).two_le
    exact div_nonneg zero_le_one (by linarith)
  have hs : (∑ n ∈ Ioc 0 U, |(n : ℝ)/n.totient-totientLocalProduct Y n|) =
      ∑ n ∈ Ioc 0 U, ((∏ p ∈ P, if p ∣ n then 1+1/((p : ℝ)-1) else 1)-
        ∏ p ∈ Q, if p ∣ n then 1+1/((p : ℝ)-1) else 1) := by
    apply sum_congr rfl
    intro n hn
    have he := totientLocalProduct_eq_ratio (mem_Ioc.mp hn).1
      ((mem_Ioc.mp hn).2.trans (le_max_left U Y))
    rw [← he,abs_of_nonneg (sub_nonneg.mpr (totientLocalProduct_mono (le_max_right U Y) n))]
    rfl
  rw [hs]
  have hdiff := (prod_one_add_difference_bound hQP
    (fun p : ℕ => 1/((p : ℝ)-1)/p)
    (fun p hp => (prime_totient_increment_bound (hP p hp)).1)).2
  have htail := prime_totient_increment_tail
    (fun p (hp : p ∈ P \ Q) => hP p (mem_sdiff.mp hp).1) hY (by
      intro p hp
      have hpp := hP p (mem_sdiff.mp hp).1
      have hn := (mem_sdiff.mp hp).2
      simp only [Q,Nat.mem_primesLE,not_and] at hn
      exact Nat.lt_of_not_ge (fun h => hn h hpp))
  have hsum := prime_totient_increment_sum P hP
  calc
    _ ≤ (U : ℝ)*((∏ p ∈ P, (1+(1/((p : ℝ)-1))/p))-
        ∏ p ∈ Q, (1+(1/((p : ℝ)-1))/p)) :=
      divisor_product_difference_mean hQP hP (fun p => 1/((p : ℝ)-1)) hb U
    _ ≤ (U : ℝ)*(Real.exp 2*(2/(Y : ℝ))) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg U)
      exact hdiff.trans (mul_le_mul (Real.exp_le_exp.mpr hsum) htail
        (sum_nonneg (fun p hp => (prime_totient_increment_bound (hP p (mem_sdiff.mp hp).1)).1))
        (Real.exp_pos 2).le)
    _ = _ := by ring

end JointDickman

end OAI

end
