import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.ArithmeticSplitWeights
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SelectedPrimeOdds
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.AdditionProgressionGeometry
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LargeDivisorReciprocals
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SingularSeriesPeriodic

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/SquarefreeQuotientSite.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

theorem primeProduct_dvd_site_iff {B n : ℕ} {A : Finset ℕ}
    (hA : A ⊆ auxiliaryPrimes B) :
    (∏ p ∈ A, p) ∣ n ↔ A ⊆ coefficientPrimeSet B n := by
  rw [primeProduct_dvd_iff A (fun p hp => auxiliaryPrimes_prime B p (hA hp))]
  constructor
  · intro h p hp
    exact mem_filter.mpr ⟨hA hp, h p hp⟩
  · intro h p hp
    exact (mem_filter.mp (h hp)).2


theorem coefficientPrimeSet_quotient {B n : ℕ} {A : Finset ℕ}
    (hA : A ⊆ auxiliaryPrimes B) (ha : (∏ p ∈ A, p) ∣ n)
    (hno : ∀ p ∈ auxiliaryPrimes B, ¬ p^2 ∣ n) :
    coefficientPrimeSet B (n / (∏ p ∈ A, p)) = coefficientPrimeSet B n \ A := by
  have he : (∏ p ∈ A, p) * (n / (∏ p ∈ A, p)) = n := Nat.mul_div_cancel' ha
  have hpos : (∏ p ∈ A, p) ≠ 0 := prod_ne_zero_iff.mpr
    (fun p hp => (auxiliaryPrimes_prime B p (hA hp)).ne_zero)
  have hf : (∏ p ∈ A, p).primeFactors = A :=
    Nat.primeFactors_prod (fun p hp => auxiliaryPrimes_prime B p (hA hp))
  ext p
  constructor
  · intro hp
    obtain ⟨hpP, hpq⟩ := mem_filter.mp hp
    have hpn : p ∣ n := by rw [← he]; exact dvd_mul_of_dvd_right hpq _
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨hpP, hpn⟩, ?_⟩
    intro hpA
    have hpa : p ∣ ∏ p ∈ A, p := dvd_prod_of_mem id hpA
    have hsq : p^2 ∣ n := by
      rw [pow_two, ← he]
      exact Nat.mul_dvd_mul hpa hpq
    exact hno p hpP hsq
  · intro hp
    obtain ⟨hpn, hpA⟩ := mem_sdiff.mp hp
    obtain ⟨hpP, hpn⟩ := mem_filter.mp hpn
    have hprime := auxiliaryPrimes_prime B p hpP
    have hpa : ¬ p ∣ ∏ p ∈ A, p := by
      intro h
      have hm := hprime.mem_primeFactors h hpos
      rw [hf] at hm
      exact hpA hm
    refine mem_filter.mpr ⟨hpP, ?_⟩
    rw [← he] at hpn
    exact (hprime.dvd_mul.mp hpn).resolve_left hpa

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/AdditionSieveGeometry.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Classical

noncomputable def additionExcludedPrimes (B e b : ℕ) : Finset ℕ :=
  (e*b).primeFactors ∩ auxiliaryPrimes B

theorem additionExcludedPrimes_subset (B e b : ℕ) :
    additionExcludedPrimes B e b ⊆ auxiliaryPrimes B := inter_subset_right

theorem additionExcludedPrimes_product_le {B e b : ℕ} (he : 0 < e) (hb : 0 < b) :
    (∏ p ∈ additionExcludedPrimes B e b, p : ℕ) ≤ e*b := by
  apply Nat.le_of_dvd (Nat.mul_pos he hb)
  exact (prod_dvd_prod_of_subset _ _ id inter_subset_left).trans (Nat.prod_primeFactors_dvd (e*b))

theorem addition_progression_good_primes {B e j b z₀ : ℕ} {g : ℝ}
    (he : 0 < e) (hb : 0 < b) (hj : 0 < j) (hcut : j ≤ auxiliaryCutoff B)
    {c : ℤ} (hbase : (e : ℤ)*z₀ = b+(j : ℤ)*c) :
    ∀ p ∈ primePrefix B g (auxiliaryPrimes B) \ additionExcludedPrimes B e b,
      (j : ZMod p) ≠ 0 ∧ (e : ZMod p) ≠ 0 ∧
        (z₀ : ZMod p)*e-(c : ZMod p)*j ≠ 0 := by
  intro p hp
  obtain ⟨hpQ,hpE⟩ := mem_sdiff.mp hp
  have hQ : primePrefix B g (auxiliaryPrimes B) ⊆ auxiliaryPrimes B := by
    unfold primePrefix
    split_ifs
    · exact filter_subset _ _
    · exact subset_rfl
  have hpP := hQ hpQ
  have hprime := auxiliaryPrimes_prime B p hpP
  have hbig : auxiliaryCutoff B < p := by exact_mod_cast (mem_filter.mp hpP).2
  have hn : ¬p ∣ e*b := by
    intro hd
    exact hpE (mem_inter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hprime,hd,(Nat.mul_pos he hb).ne'⟩,hpP⟩)
  have hne : ¬p ∣ e := fun hd => hn (dvd_mul_of_dvd_left hd b)
  have hnb : ¬p ∣ b := fun hd => hn (dvd_mul_of_dvd_right hd e)
  have hnj : ¬p ∣ j := Nat.not_dvd_of_pos_of_lt hj (lt_of_le_of_lt hcut hbig)
  have hdet := addition_progression_determinant hbase
  have hcast : (z₀ : ZMod p)*e-(c : ZMod p)*j = (b : ZMod p) := by
    simpa only [Int.cast_sub,Int.cast_mul,Int.cast_natCast] using congrArg (fun z : ℤ => (z : ZMod p)) hdet
  refine ⟨?_,?_,?_⟩
  · simpa only [ne_eq,ZMod.natCast_eq_zero_iff] using hnj
  · simpa only [ne_eq,ZMod.natCast_eq_zero_iff] using hne
  · rw [hcast]
    simpa only [ne_eq,ZMod.natCast_eq_zero_iff] using hnb

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/AdditionProgressionSieve.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter Classical
open scoped Topology

theorem addition_progression_harmonic_bound
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    {κ g ε : ℝ} (hκ : 0 < κ) (hg : 0 < g) (hg1 : g < 1) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ B : ℕ in atTop,
      ∀ (e j b z₀ : ℕ) (c₀ : ℤ) (q W : ℝ) (u v : ℕ),
        0 < e → 0 < b → 0 < j → j ≤ auxiliaryCutoff B →
        (e*b : ℕ) ≤ Real.exp (κ*B) → (e : ℤ)*z₀ = b+(j : ℤ)*c₀ →
        0 ≤ q → q ≤ 1 → 0 < W → u ≤ v →
        (∀ n ∈ Ico u v, W ≤ (z₀ : ℝ)+(j : ℝ)*n) →
        (∑ n ∈ Ico u v, (∏ p ∈ primePrefix B g (auxiliaryPrimes B) \ additionExcludedPrimes B e b,
          residueWeight q 0 ((z₀ : ZMod p)+j*n)*residueWeight (1/2) 0 ((c₀ : ZMod p)+e*n))/
            ((z₀ : ℝ)+(j : ℝ)*n)) ≤
          K*((v : ℝ)-u)/W*Real.exp ((-(3/2-q)*g+ε)*auxiliaryLogLength B)+
            2*(numericAdditionSieveCutoff B g+1 : ℝ)*(numericAdditionSieveCutoff B g : ℝ)^2/W := by
  obtain ⟨K,hK,hbound⟩ := numeric_prefix_harmonic_bound hFord hM hκ hg hg1 hε
  refine ⟨K,hK,?_⟩
  filter_upwards [hbound] with B hB
  intro e j b z₀ c₀ q W u v he hb hj hcut hsize hbase hq hq1 hW huv hden
  have hE : additionExcludedPrimes B e b ⊆ auxiliaryPrimes B := additionExcludedPrimes_subset B e b
  have hEsize : (∏ p ∈ additionExcludedPrimes B e b, p : ℕ) ≤ Real.exp (κ*B) :=
    (show ((∏ p ∈ additionExcludedPrimes B e b, p : ℕ) : ℝ) ≤ (e*b : ℕ) by
      exact_mod_cast additionExcludedPrimes_product_le he hb).trans hsize
  have hgeom := addition_progression_good_primes (g := g) he hb hj hcut hbase
  have hh := hB (additionExcludedPrimes B e b) z₀ j c₀ e q W u v hE hEsize hq hq1 hW huv
    (by simpa only [Int.cast_natCast] using hgeom)
    (by simpa only [Int.cast_natCast] using hden)
  simpa only [Int.cast_natCast] using hh

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/PrimeSiteTranspose.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

noncomputable def primeSiteTranspose {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (P : Finset ℕ) : (P → I.powerset) ≃ (I → P.powerset) :=
  (Equiv.piCongrRight (fun _ : P => subsetHitEquiv I)).trans
    ((Equiv.piComm (fun (_ : P) (_ : I) => Bool)).trans
      (Equiv.piCongrRight (fun _ : I => (subsetHitEquiv P).symm)))

theorem primeSiteTranspose_hit {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (P : Finset ℕ) (x : P → I.powerset) (i : I) (p : P) :
    subsetHitEquiv P (primeSiteTranspose I P x i) p = subsetHitEquiv I (x p) i := by
  simp [primeSiteTranspose]
  rfl

theorem primeSiteTranspose_mem {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (P : Finset ℕ) (x : P → I.powerset) (i : I) (p : P) :
    p.val ∈ (primeSiteTranspose I P x i).val ↔ i.val ∈ (x p).val := by
  have h := primeSiteTranspose_hit I P x i p
  by_cases hp : p.val ∈ (primeSiteTranspose I P x i).val <;>
    by_cases hi : i.val ∈ (x p).val <;> simp_all [subsetHitEquiv]

theorem primeSiteTranspose_mass {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (P : Finset ℕ) (q : ℕ → ℝ) (x : P → I.powerset) :
    bernoulliProductMass I (fun p : P => fun _ => q p.val) x =
      finiteProductMass (fun _ : I => fun S : P.powerset => bernoulliSubsetMass P q S.val)
        (primeSiteTranspose I P x) := by
  classical
  have hl (p : P) : bernoulliSubsetMass I (fun _ : ι => q p.val) (x p).val =
      ∏ i : I, bernoulliBitMass (q p.val) (subsetHitEquiv I (x p) i) :=
    (bernoulliSubsetMass_eq_product I (fun _ : ι => q p.val) (x p)).symm
  have hr (i : I) : bernoulliSubsetMass P q (primeSiteTranspose I P x i).val =
      ∏ p : P, bernoulliBitMass (q p.val) (subsetHitEquiv I (x p) i) := by
    rw [← bernoulliSubsetMass_eq_product P q (primeSiteTranspose I P x i)]
    simp only [finiteProductMass,primeSiteTranspose_hit]
  change (∏ p : P, bernoulliSubsetMass I (fun _ : ι => q p.val) (x p).val) =
    ∏ i : I, bernoulliSubsetMass P q (primeSiteTranspose I P x i).val
  simp_rw [hl,hr]
  exact prod_comm

theorem primeSiteTranspose_sum {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (P : Finset ℕ) (q : ℕ → ℝ) (F : (I → P.powerset) → ℝ) :
    (∑ x, bernoulliProductMass I (fun p : P => fun _ => q p.val) x *
      F (primeSiteTranspose I P x)) =
      ∑ S, finiteProductMass
        (fun _ : I => fun R : P.powerset => bernoulliSubsetMass P q R.val) S * F S := by
  rw [← (primeSiteTranspose I P).sum_comp]
  apply sum_congr rfl
  intro x _
  rw [primeSiteTranspose_mass]

end JointDickman

end OAI

end
