import Conjectures.Goldbach.DswCubic.Char3ConcreteUnsigned
import Conjectures.Goldbach.DswCubic.PolynomialPrimeLower
import Conjectures.Goldbach.DswCubic.RayHelpers
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

open scoped BigOperators Classical Polynomial ENNReal Topology
open Polynomial Finset Filter UniqueFactorizationMonoid
open DswCubicOT DswCubicOT.AsymmetricRough DswCubicOT.Mark DswCubicOT.Certs.Char3
open DswCubicOT.Char3ClosureAssembly DswCubicOT.RoughDiscrepancy
open DswCubicOT.Char3UnsignedAndGrid DswCubicOT.Char3SingleRowAndReflection
open DswCubicOT.Char3ConcreteUnsigned DswCubicOT.PolynomialPrimeLower
open DswCubicOT.ExactIdentities (factorProduct)
open DswCubicOT.PrimeJetRayLabels DswCubicOT.PrimeJetRayMoments
open DswCubicOT.PrimeJetFixedClass DswCubicOT.PrimeJetProgressionLower
open DswCubicOT.DoubleEmptyDyadicRoughSieve DswCubicOT.DoubleEmptyBoundedRoughCRT
open DswCubicOT.DoubleEmptyUnsharedPrime DswCubicOT.DoubleEmptyShortProductSieve
open DswCubicOT.DoubleEmptyShortBlockProfile
open DswCubicOT.HayesBridge

namespace DswCubicOT.Char3UnsignedClosure

noncomputable section

section PartitionWeightBounds

/-- Cycle-index partition weight `w(m) = ∏_{j ∈ m} 1 / (j^{m_j} * m_j!)` without the leading `n`. -/
def partitionWeight (m : Multiset ℕ) : ℝ :=
  ∏ j ∈ m.toFinset, ((j : ℝ) ^ (m.count j) * (Nat.factorial (m.count j) : ℝ))⁻¹

theorem lambdaWeight_eq_mul_partitionWeight (n : ℕ) (m : Nat.Partition n) :
    lambdaWeight n m = (n : ℝ) * partitionWeight m.parts := rfl

theorem partitionWeight_nonneg (m : Multiset ℕ) : 0 ≤ partitionWeight m :=
  Finset.prod_nonneg fun _ _ => by positivity

theorem partitionWeight_zero : partitionWeight (0 : Multiset ℕ) = 1 := by
  simp [partitionWeight]

/-- Total `y`-rough cycle-index mass `R(k, y) = ∑_{m ∈ roughPartitions k y} w(m)`. -/
def roughMass (k y : ℕ) : ℝ :=
  ∑ m ∈ roughPartitions k y, partitionWeight m.parts

theorem roughMass_nonneg (k y : ℕ) : 0 ≤ roughMass k y :=
  Finset.sum_nonneg fun m _ => partitionWeight_nonneg m.parts

theorem roughMass_zero (y : ℕ) : roughMass 0 y = 1 := by
  unfold roughMass
  have hpart : roughPartitions 0 y = {⟨0, fun hi => by simp at hi, by simp⟩} := by
    ext m
    simp only [mem_roughPartitions, mem_singleton]
    constructor
    · intro _
      have hsum : m.parts.sum = 0 := m.parts_sum
      have h0 : m.parts = 0 := by
        by_contra hne
        obtain ⟨j, hj⟩ := Multiset.exists_mem_of_ne_zero hne
        have hpos : 0 < j := m.parts_pos hj
        have hle : j ≤ m.parts.sum := Multiset.le_sum_of_mem hj
        omega
      exact Nat.Partition.ext h0
    · rintro rfl j hj
      simp at hj
  rw [hpart, Finset.sum_singleton]
  exact partitionWeight_zero

theorem roughMass_eq_zero_of_pos_le {k y : ℕ} (hk0 : 0 < k) (hky : k ≤ y) :
    roughMass k y = 0 := by
  unfold roughMass
  refine Finset.sum_eq_zero fun m hm => ?_
  exfalso
  have hne : m.parts ≠ 0 := by
    intro h0
    have hs := m.parts_sum
    rw [h0, Multiset.sum_zero] at hs
    omega
  obtain ⟨j, hj⟩ := Multiset.exists_mem_of_ne_zero hne
  have hgt : y < j := mem_roughPartitions.mp hm j hj
  have hle : j ≤ k := m.parts_sum ▸ Multiset.le_sum_of_mem hj
  omega

/-- Removing one copy of `j ∈ m` multiplies `partitionWeight m` by `j * m.count j`. -/
theorem mul_partitionWeight_eq_erase {m : Multiset ℕ} {j : ℕ} (hj : j ∈ m) (hj0 : 0 < j) :
    (j : ℝ) * (m.count j : ℝ) * partitionWeight m = partitionWeight (m.erase j) := by
  have hcpos : 0 < m.count j := Multiset.count_pos.mpr hj
  have hjmem : j ∈ m.toFinset := Multiset.mem_toFinset.mpr hj
  have hne_count : ∀ i, i ≠ j → (m.erase j).count i = m.count i :=
    fun i hi => Multiset.count_erase_of_ne hi m
  have hj_count : (m.erase j).count j = m.count j - 1 := Multiset.count_erase_self j m
  have hsplit : partitionWeight m =
      ((j : ℝ) ^ (m.count j) * (Nat.factorial (m.count j) : ℝ))⁻¹ *
        ∏ i ∈ m.toFinset.erase j, ((i : ℝ) ^ (m.count i) * (Nat.factorial (m.count i) : ℝ))⁻¹ := by
    unfold partitionWeight
    rw [← Finset.mul_prod_erase _ _ hjmem]
  have hfac : (j : ℝ) * (m.count j : ℝ) *
      ((j : ℝ) ^ (m.count j) * (Nat.factorial (m.count j) : ℝ))⁻¹ =
      ((j : ℝ) ^ (m.count j - 1) * (Nat.factorial (m.count j - 1) : ℝ))⁻¹ := by
    obtain ⟨c, hc⟩ := Nat.exists_eq_succ_of_ne_zero hcpos.ne'
    rw [hc, Nat.succ_sub_one, pow_succ, Nat.factorial_succ]
    have hjR : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj0.ne'
    have hcR : ((c + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero c)
    have hfacR : (Nat.factorial c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero c)
    push_cast
    field_simp
  rw [hsplit, ← mul_assoc, hfac]
  by_cases h1 : m.count j = 1
  · have hnot : j ∉ m.erase j := by
      rw [← Multiset.count_pos, hj_count, h1]
      omega
    have htf : (m.erase j).toFinset = m.toFinset.erase j := by
      ext i
      simp only [Multiset.mem_toFinset, mem_erase]
      by_cases hij : i = j
      · subst hij; simp [hnot]
      · simp [hij, Multiset.mem_erase_of_ne hij]
    rw [h1]
    simp only [Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, inv_one, one_mul]
    unfold partitionWeight
    rw [htf]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [hne_count i (mem_erase.mp hi).1]
  · have hgt1 : 1 < m.count j := by omega
    have hmem' : j ∈ m.erase j := by
      rw [← Multiset.count_pos, hj_count]
      omega
    have htf : (m.erase j).toFinset = m.toFinset := by
      ext i
      simp only [Multiset.mem_toFinset]
      by_cases hij : i = j
      · subst hij; simp [hj, hmem']
      · exact ⟨fun h => Multiset.mem_of_mem_erase h, fun h => (Multiset.mem_erase_of_ne hij).mpr h⟩
    unfold partitionWeight
    rw [htf, ← Finset.mul_prod_erase _ _ hjmem, hj_count]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [hne_count i (mem_erase.mp hi).1]

/-- Exact Buchstab-style recurrence for `y`-rough partition weights:
`k * R(k, y) = ∑_{d < k - y} R(d, y)` for every `y < k`. -/
theorem mul_roughMass_eq_sum {k y : ℕ} (hyk : y < k) :
    (k : ℝ) * roughMass k y = ∑ d ∈ range (k - y), roughMass d y := by
  unfold roughMass
  rw [Finset.mul_sum]
  have hLHS :
      (∑ m ∈ roughPartitions k y, (k : ℝ) * partitionWeight m.parts) =
        ∑ m ∈ roughPartitions k y,
          ∑ j ∈ m.parts.toFinset, partitionWeight (m.parts.erase j) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    have hsum : (k : ℝ) = ∑ j ∈ m.parts.toFinset, (j : ℝ) * (m.parts.count j : ℝ) := by
      have hn : k = ∑ j ∈ m.parts.toFinset, m.parts.count j * j := by
        calc
          k = m.parts.sum := m.parts_sum.symm
          _ = ∑ j ∈ m.parts.toFinset, m.parts.count j * j := by
              simpa [smul_eq_mul] using (Finset.sum_multiset_count m.parts)
      calc
        (k : ℝ) = ((∑ j ∈ m.parts.toFinset, m.parts.count j * j : ℕ) : ℝ) := by exact_mod_cast hn
        _ = ∑ j ∈ m.parts.toFinset, (j : ℝ) * (m.parts.count j : ℝ) := by
            rw [Nat.cast_sum]
            refine Finset.sum_congr rfl fun j _ => by push_cast; ring
    rw [hsum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ∈ m.parts := Multiset.mem_toFinset.mp hj
    exact mul_partitionWeight_eq_erase hj' (m.parts_pos hj')
  rw [hLHS]
  let S₁ : Finset (Σ _ : Nat.Partition k, ℕ) :=
    (roughPartitions k y).sigma (fun m => m.parts.toFinset)
  let S₂ : Finset (Σ d : ℕ, Nat.Partition d) :=
    (range (k - y)).sigma (fun d => roughPartitions d y)
  have h1 : (∑ m ∈ roughPartitions k y, ∑ j ∈ m.parts.toFinset, partitionWeight (m.parts.erase j)) =
      ∑ z ∈ S₁, partitionWeight (z.1.parts.erase z.2) := by
    rw [Finset.sum_sigma]
  have h2 : (∑ d ∈ range (k - y), ∑ m ∈ roughPartitions d y, partitionWeight m.parts) =
      ∑ z ∈ S₂, partitionWeight z.2.parts := by
    rw [Finset.sum_sigma]
  rw [h1, h2]
  let toFun (z : Σ _ : Nat.Partition k, ℕ) : Σ d : ℕ, Nat.Partition d :=
    if hmem : z.2 ∈ z.1.parts then
      ⟨k - z.2, ⟨z.1.parts.erase z.2,
        fun hi => z.1.parts_pos (Multiset.mem_of_mem_erase hi),
        by
          have hadd := congrArg Multiset.sum (Multiset.cons_erase hmem)
          rw [Multiset.sum_cons, z.1.parts_sum] at hadd
          omega⟩⟩
    else ⟨0, ⟨0, fun hi => by simp at hi, by simp⟩⟩
  let invFun (z : Σ d : ℕ, Nat.Partition d) : Σ _ : Nat.Partition k, ℕ :=
    if hd : z.1 < k then
      ⟨⟨(k - z.1) ::ₘ z.2.parts,
        fun {i} hi => by
          rcases Multiset.mem_cons.mp hi with rfl | hi'
          · omega
          · exact z.2.parts_pos hi',
        by
          rw [Multiset.sum_cons, z.2.parts_sum]
          omega⟩, k - z.1⟩
    else ⟨Nat.Partition.indiscrete k, k⟩
  refine Finset.sum_nbij' toFun invFun
    (fun z hz => by
      obtain ⟨hm, hj⟩ := Finset.mem_sigma.mp hz
      have hmem : z.2 ∈ z.1.parts := Multiset.mem_toFinset.mp hj
      have hgt : y < z.2 := mem_roughPartitions.mp hm z.2 hmem
      have hle : z.2 ≤ k := (Multiset.le_sum_of_mem hmem).trans_eq z.1.parts_sum
      dsimp only [toFun]
      rw [dite_eq_left hmem]
      refine Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (show k - z.2 < k - y by omega), ?_⟩
      rw [mem_roughPartitions]
      intro i hi
      exact mem_roughPartitions.mp hm i (Multiset.mem_of_mem_erase hi))
    (fun z hz => by
      obtain ⟨hd, hm⟩ := Finset.mem_sigma.mp hz
      have hdlt : z.1 < k - y := Finset.mem_range.mp hd
      have hdk : z.1 < k := by omega
      dsimp only [invFun]
      rw [dite_eq_left hdk]
      refine Finset.mem_sigma.mpr ⟨?_, Multiset.mem_toFinset.mpr (Multiset.mem_cons_self _ _)⟩
      rw [mem_roughPartitions]
      intro i hi
      rcases Multiset.mem_cons.mp hi with rfl | hi'
      · omega
      · exact mem_roughPartitions.mp hm i hi')
    (fun z hz => by
      obtain ⟨hm, hj⟩ := Finset.mem_sigma.mp hz
      have hmem : z.2 ∈ z.1.parts := Multiset.mem_toFinset.mp hj
      have hpos : 0 < z.2 := z.1.parts_pos hmem
      have hle : z.2 ≤ k := (Multiset.le_sum_of_mem hmem).trans_eq z.1.parts_sum
      have hklt : k - z.2 < k := by omega
      have hksub : k - (k - z.2) = z.2 := Nat.sub_sub_self hle
      dsimp only [toFun, invFun]
      rw [dite_eq_left hmem, dite_eq_left hklt]
      refine Sigma.ext ?_ (heq_of_eq hksub)
      ext
      simp only [hksub, Multiset.cons_erase hmem])
    (fun z hz => by
      obtain ⟨hd, _⟩ := Finset.mem_sigma.mp hz
      have hdlt : z.1 < k - y := Finset.mem_range.mp hd
      have hdk : z.1 < k := by omega
      have hmem : k - z.1 ∈ (k - z.1) ::ₘ z.2.parts := Multiset.mem_cons_self _ _
      have hksub : k - (k - z.1) = z.1 := by omega
      dsimp only [toFun, invFun]
      rw [dite_eq_left hdk, dite_eq_left hmem]
      rcases z with ⟨d, m⟩
      dsimp only at hksub ⊢
      refine Sigma.ext hksub ?_
      have hpart : ∀ (a b : ℕ) (h : a = b) (p : Nat.Partition a) (q : Nat.Partition b),
          p.parts = q.parts → HEq p q := by
        rintro a _ rfl p q hpq
        exact heq_of_eq (Nat.Partition.ext hpq)
      exact hpart (k - (k - d)) d hksub _ m (Multiset.erase_cons_head _ _))
    (fun z hz => by
      obtain ⟨_, hj⟩ := Finset.mem_sigma.mp hz
      have hmem : z.2 ∈ z.1.parts := Multiset.mem_toFinset.mp hj
      dsimp only [toFun]
      rw [dite_eq_left hmem])

/-- **Uniform Elementary Bound on `y`-Rough Partition Mass**:
For EVERY `k ≥ 1` and EVERY `y : ℕ`, `roughMass k y ≤ 1 / (y + 1)`. -/
theorem roughMass_le_inv_succ (y : ℕ) :
    ∀ k : ℕ, 1 ≤ k → roughMass k y ≤ ((y : ℝ) + 1)⁻¹ := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk1
    by_cases hky : k ≤ y
    · rw [roughMass_eq_zero_of_pos_le (by omega) hky]
      positivity
    · have hyk : y < k := by omega
      have hrec := mul_roughMass_eq_sum hyk
      have hsum_le : (∑ d ∈ range (k - y), roughMass d y) ≤ (k : ℝ) * ((y : ℝ) + 1)⁻¹ := by
        have h0mem : 0 ∈ range (k - y) := Finset.mem_range.mpr (by omega)
        rw [← Finset.add_sum_erase _ _ h0mem, roughMass_zero]
        have hrest :
            (∑ d ∈ (range (k - y)).erase 0, roughMass d y) ≤
              (((k - y - 1 - min y (k - y - 1) : ℕ) : ℝ)) * ((y : ℝ) + 1)⁻¹ := by
          have hsub :
              (∑ d ∈ (range (k - y)).erase 0, roughMass d y) =
                ∑ d ∈ Finset.Ico (y + 1) (k - y), roughMass d y := by
            symm
            refine Finset.sum_subset ?_ ?_
            · intro d hd
              have h1 := (Finset.mem_Ico.mp hd).1
              have h2 := (Finset.mem_Ico.mp hd).2
              exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr h2⟩
            · intro d hd hnot
              have hne0 := (Finset.mem_erase.mp hd).1
              have hlt := Finset.mem_range.mp (Finset.mem_erase.mp hd).2
              have hle : d ≤ y := by
                by_contra hgt
                exact hnot (Finset.mem_Ico.mpr ⟨by omega, hlt⟩)
              exact roughMass_eq_zero_of_pos_le (by omega) hle
          rw [hsub]
          calc
            (∑ d ∈ Finset.Ico (y + 1) (k - y), roughMass d y)
              ≤ ∑ _d ∈ Finset.Ico (y + 1) (k - y), ((y : ℝ) + 1)⁻¹ := by
                refine Finset.sum_le_sum fun d hd => ?_
                have h1 := (Finset.mem_Ico.mp hd).1
                have h2 := (Finset.mem_Ico.mp hd).2
                exact ih d (by omega) (by omega)
            _ = ((Finset.Ico (y + 1) (k - y)).card : ℝ) * ((y : ℝ) + 1)⁻¹ := by simp
            _ = (((k - y - 1 - min y (k - y - 1) : ℕ) : ℝ)) * ((y : ℝ) + 1)⁻¹ := by
                congr 2
                rw [Nat.card_Ico]
                omega
        have hcard_le : (1 : ℝ) + ((k - y - 1 - min y (k - y - 1) : ℕ) : ℝ) * ((y : ℝ) + 1)⁻¹ ≤
            (k : ℝ) * ((y : ℝ) + 1)⁻¹ := by
          have hy1 : (0 : ℝ) < (y : ℝ) + 1 := by positivity
          rw [← mul_le_mul_iff_right₀ hy1]
          have heq1 : ((y : ℝ) + 1) * (1 + ((k - y - 1 - min y (k - y - 1) : ℕ) : ℝ) * ((y : ℝ) + 1)⁻¹) =
              ((y : ℝ) + 1) + ((k - y - 1 - min y (k - y - 1) : ℕ) : ℝ) := by
            field_simp
          have heq2 : ((y : ℝ) + 1) * ((k : ℝ) * ((y : ℝ) + 1)⁻¹) = (k : ℝ) := by
            field_simp
          rw [heq1, heq2]
          have hnat : y + 1 + (k - y - 1 - min y (k - y - 1)) ≤ k := by omega
          exact_mod_cast hnat
        linarith
      have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      nlinarith

/-- Product of binomial coefficients `∏_{j ∈ m} C(m_j, e_j)` for a sub-multiset `e ≤ m`. -/
def multisetChoose (m e : Multiset ℕ) : ℕ :=
  ∏ j ∈ m.toFinset, (m.count j).choose (e.count j)

/-- Exact identity `C(m, e) * partitionWeight m = partitionWeight e * partitionWeight (m - e)`
for every sub-multiset `e ≤ m`. -/
theorem multisetChoose_mul_partitionWeight {m e : Multiset ℕ} (he : e ≤ m) :
    (multisetChoose m e : ℝ) * partitionWeight m =
      partitionWeight e * partitionWeight (m - e) := by
  have hcount : ∀ j, e.count j + (m - e).count j = m.count j := fun j => by
    rw [Multiset.count_sub]
    have hle := Multiset.count_le_of_le j he
    omega
  have hsubE : e.toFinset ⊆ m.toFinset := fun j hj =>
    Multiset.mem_toFinset.mpr (Multiset.mem_of_le he (Multiset.mem_toFinset.mp hj))
  have hsubF : (m - e).toFinset ⊆ m.toFinset := fun j hj =>
    Multiset.mem_toFinset.mpr (Multiset.mem_of_le (Multiset.sub_le_self m e) (Multiset.mem_toFinset.mp hj))
  have hpe : partitionWeight e =
      ∏ j ∈ m.toFinset, ((j : ℝ) ^ (e.count j) * (Nat.factorial (e.count j) : ℝ))⁻¹ := by
    unfold partitionWeight
    refine Finset.prod_subset hsubE fun j _ hnot => ?_
    have hc : e.count j = 0 := Multiset.count_eq_zero_of_notMem (by simpa using hnot)
    simp [hc]
  have hpf : partitionWeight (m - e) =
      ∏ j ∈ m.toFinset, ((j : ℝ) ^ ((m - e).count j) * (Nat.factorial ((m - e).count j) : ℝ))⁻¹ := by
    unfold partitionWeight
    refine Finset.prod_subset hsubF fun j _ hnot => ?_
    have hc : (m - e).count j = 0 := Multiset.count_eq_zero_of_notMem (by simpa using hnot)
    simp [hc]
  rw [hpe, hpf, ← Finset.prod_mul_distrib]
  unfold multisetChoose partitionWeight
  rw [Nat.cast_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hcj := hcount j
  have hle := Multiset.count_le_of_le j he
  have hbin : ((m.count j).choose (e.count j) : ℝ) * (Nat.factorial (e.count j) : ℝ) *
      (Nat.factorial ((m - e).count j) : ℝ) = (Nat.factorial (m.count j) : ℝ) := by
    have hN := Nat.choose_mul_factorial_mul_factorial hle
    rw [Multiset.count_sub]
    exact_mod_cast hN
  have hf1 : (Nat.factorial (e.count j) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf2 : (Nat.factorial ((m - e).count j) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfm : (Nat.factorial (m.count j) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  by_cases hj0 : (j : ℝ) = 0
  · rw [hj0]
    rcases Nat.eq_zero_or_pos (m.count j) with hm0 | hmpos
    · have he0 : e.count j = 0 := by omega
      have hf0 : (m - e).count j = 0 := by omega
      simp [hm0, he0, hf0]
    · rw [zero_pow hmpos.ne']
      rcases Nat.eq_zero_or_pos (e.count j) with he0 | hepos
      · have hfpos : 0 < (m - e).count j := by omega
        rw [zero_pow hfpos.ne']
        simp [he0]
      · rw [zero_pow hepos.ne']
        simp
  · have hpow_eq : (j : ℝ) ^ (m.count j) = (j : ℝ) ^ (e.count j) * (j : ℝ) ^ ((m - e).count j) := by
      rw [← hcj, pow_add]
    have hpow1 : (j : ℝ) ^ e.count j ≠ 0 := pow_ne_zero _ hj0
    have hpow2 : (j : ℝ) ^ (m - e).count j ≠ 0 := pow_ne_zero _ hj0
    have hch_ne : ((m.count j).choose (e.count j) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos hle).ne'
    rw [hpow_eq, ← hbin]
    field_simp

/-- Number of subsets of `partLabels m` having degree multiset `e` equals `multisetChoose m e`. -/
theorem card_subsets_with_multiset (m e : Multiset ℕ) (he : e ≤ m) :
    ((Finset.univ : Finset (Finset ↥(partLabels m))).filter
      fun s => (s.val.map fun x => x.1.1) = e).card = multisetChoose m e := by
  let S (j : ℕ) := (partLabels m).filter fun x => x.1 = j
  have hcardS (j : ℕ) : (S j).card = m.count j := card_partLabels_degree_eq_count m j
  let Φ (s : Finset ↥(partLabels m)) : ∀ j : ↥m.toFinset, Finset (ℕ × ℕ) :=
    fun j => (s.map ⟨Subtype.val, Subtype.val_injective⟩).filter fun x => x.1 = j.1
  let Target := ∀ j : ↥m.toFinset, ↥((S j.1).powersetCard (e.count j.1))
  let Fset := (Finset.univ : Finset (Finset ↥(partLabels m))).filter
    fun s => (s.val.map fun x => x.1.1) = e
  have hUsub_aux : ∀ (f : Target),
      (Finset.univ.biUnion fun j : ↥m.toFinset => (f j).1) ⊆ partLabels m := by
    intro f x hx
    obtain ⟨j, _, hxj⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (f j).2).1 hxj)).1
  have hEquiv : ↥Fset ≃ Target := {
    toFun := fun ⟨s, hs⟩ j => ⟨Φ s j, by
      have hmap : (s.val.map fun x => x.1.1) = e := (Finset.mem_filter.mp hs).2
      refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
      · intro x hx
        obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
        obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx1
        exact Finset.mem_filter.mpr ⟨y.2, hx2⟩
      · have hcnt : (Φ s j).card = (s.val.map fun x => x.1.1).count j.1 := by
          rw [Multiset.count_map]
          change (Φ s j).val.card = _
          dsimp only [Φ]
          rw [Finset.filter_val, Finset.map_val, Multiset.filter_map, Multiset.card_map]
          congr 1
          exact Multiset.filter_congr fun _ _ => eq_comm
        rw [hcnt, hmap]⟩
    invFun := fun f =>
      let U : Finset (ℕ × ℕ) := Finset.univ.biUnion fun j : ↥m.toFinset => (f j).1
      let s : Finset ↥(partLabels m) := U.attach.map
        ⟨fun (x : ↥U) => (⟨x.1, hUsub_aux f x.2⟩ : ↥(partLabels m)),
          fun a b h => Subtype.ext (congrArg (fun z : ↥(partLabels m) => z.1) h)⟩
      ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        ext d
        rw [Multiset.count_map]
        have hs_val : s.val.map (fun x : ↥(partLabels m) => x.1) = U.val := by
          dsimp only [s]
          rw [Finset.map_val, Multiset.map_map]
          change (U.attach.val.map Subtype.val) = U.val
          rw [Finset.attach_val, Multiset.attach_map_val]
        have hstep : (Multiset.filter (fun a : ↥(partLabels m) => d = a.1.1) s.val).card =
            (U.filter fun x => x.1 = d).card := by
          have h1 : (Multiset.filter (fun a : ↥(partLabels m) => d = a.1.1) s.val).card =
              (Multiset.filter (fun x : ℕ × ℕ => x.1 = d) (s.val.map Subtype.val)).card := by
            rw [Multiset.filter_map, Multiset.card_map]
            congr 1
            exact Multiset.filter_congr fun _ _ => eq_comm
          rw [h1, hs_val]
          rfl
        rw [hstep]
        by_cases hd : d ∈ m.toFinset
        · have hUf : U.filter (fun x => x.1 = d) = (f ⟨d, hd⟩).1 := by
            ext x
            simp only [U, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨⟨j, hxj⟩, hxd⟩
              have hj : x.1 = j.1 :=
                (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (f j).2).1 hxj)).2
              have hjeq : j = ⟨d, hd⟩ := Subtype.ext (hj.symm.trans hxd)
              exact hjeq ▸ hxj
            · intro hxd
              exact ⟨⟨⟨d, hd⟩, hxd⟩,
                (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (f ⟨d, hd⟩).2).1 hxd)).2⟩
          rw [hUf, (Finset.mem_powersetCard.mp (f ⟨d, hd⟩).2).2]
        · have hUf : U.filter (fun x => x.1 = d) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro x hx hxd
            obtain ⟨j, _, hxj⟩ := Finset.mem_biUnion.mp hx
            have hj := (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (f j).2).1 hxj)).2
            exact hd (hxd ▸ hj.symm ▸ j.2)
          have hnot_e : d ∉ e := fun h => hd (Multiset.mem_toFinset.mpr (Multiset.mem_of_le he h))
          rw [hUf, Finset.card_empty, Multiset.count_eq_zero_of_notMem hnot_e]⟩⟩
    left_inv := fun ⟨s, _⟩ => by
      apply Subtype.ext
      ext ⟨x, hx⟩
      constructor
      · intro hmem
        obtain ⟨⟨z, hzU⟩, _, hzx⟩ := Finset.mem_map.mp hmem
        have hzx' : z = x := congrArg Subtype.val hzx
        subst hzx'
        obtain ⟨j, _, hzj⟩ := Finset.mem_biUnion.mp hzU
        have hz1 := (Finset.mem_filter.mp hzj).1
        obtain ⟨y, hy, hyz⟩ := Finset.mem_map.mp hz1
        have hyx : y = ⟨z, hx⟩ := Subtype.ext hyz
        exact hyx ▸ hy
      · intro hxs
        have hj : x.1 ∈ m.toFinset := Multiset.mem_toFinset.mpr (mem_partLabels.mp hx).1
        have hxU : x ∈ Finset.univ.biUnion (fun j : ↥m.toFinset => Φ s j) :=
          Finset.mem_biUnion.mpr ⟨⟨x.1, hj⟩, Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨⟨x, hx⟩, hxs, rfl⟩, rfl⟩⟩
        exact Finset.mem_map.mpr ⟨⟨x, hxU⟩, Finset.mem_attach _ _, rfl⟩
    right_inv := fun f => by
      funext j
      apply Subtype.ext
      ext x
      constructor
      · intro hmem
        obtain ⟨hmap, hxj⟩ := Finset.mem_filter.mp hmem
        obtain ⟨⟨y, hy⟩, hy_mem, hxy⟩ := Finset.mem_map.mp hmap
        subst hxy
        obtain ⟨⟨z, hzU⟩, _, hzy⟩ := Finset.mem_map.mp hy_mem
        have hzy' : z = y := congrArg Subtype.val hzy
        subst hzy'
        obtain ⟨k, _, hzk⟩ := Finset.mem_biUnion.mp hzU
        have hk : z.1 = k.1 :=
          (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (f k).2).1 hzk)).2
        have hkj : k = j := Subtype.ext (hk.symm.trans hxj)
        exact hkj ▸ hzk
      · intro hxj
        have hxm := Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (f j).2).1 hxj)
        have hxU : x ∈ Finset.univ.biUnion (fun k : ↥m.toFinset => (f k).1) :=
          Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hxj⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨⟨x, hxm.1⟩, ?_, rfl⟩, hxm.2⟩
        exact Finset.mem_map.mpr ⟨⟨x, hxU⟩, Finset.mem_attach _ _, rfl⟩ }
  rw [← Fintype.card_coe, Fintype.card_congr hEquiv]
  change Fintype.card (∀ j : ↥m.toFinset, ↥((S j.1).powersetCard (e.count j.1))) = _
  rw [Fintype.card_pi]
  simp only [Fintype.card_coe, Finset.card_powersetCard, hcardS]
  unfold multisetChoose
  rw [← Finset.prod_attach m.toFinset (fun j => (m.count j).choose (e.count j))]
  rfl

/-- Exact convolution identity for `2^{m.card}` under the `y`-rough partition weight:
`∑_{m ∈ roughPartitions n y} w(m) * 2^{m.parts.card} = ∑_{k=0}^n R(k, y) * R(n - k, y)`. -/
theorem sum_partitionWeight_mul_two_pow (n y : ℕ) :
    (∑ m ∈ roughPartitions n y, partitionWeight m.parts * (2 : ℝ) ^ m.parts.card) =
      ∑ k ∈ range (n + 1), roughMass k y * roughMass (n - k) y := by
  let S : Finset (Σ k : ℕ, Nat.Partition k × Nat.Partition (n - k)) :=
    (range (n + 1)).sigma fun k => roughPartitions k y ×ˢ roughPartitions (n - k) y
  have hRHS : (∑ k ∈ range (n + 1), roughMass k y * roughMass (n - k) y) =
      ∑ z ∈ S, partitionWeight z.2.1.parts * partitionWeight z.2.2.parts := by
    unfold roughMass
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
  rw [hRHS]
  have hLHS :
      (∑ m ∈ roughPartitions n y, partitionWeight m.parts * (2 : ℝ) ^ m.parts.card) =
        ∑ m ∈ roughPartitions n y,
          ∑ s : Finset ↥(partLabels m.parts), partitionWeight m.parts := by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_coe,
      card_partLabels, nsmul_eq_mul, mul_comm]
    push_cast
    rfl
  rw [hLHS]
  let mkPart (z : Σ k : ℕ, Nat.Partition k × Nat.Partition (n - k)) (hk : z.1 ≤ n) :
      Nat.Partition n :=
    ⟨z.2.1.parts + z.2.2.parts,
      fun hi => by
        rcases Multiset.mem_add.mp hi with h1 | h2
        · exact z.2.1.parts_pos h1
        · exact z.2.2.parts_pos h2,
      by rw [Multiset.sum_add, z.2.1.parts_sum, z.2.2.parts_sum]; omega⟩
  let fiber (z : Σ k : ℕ, Nat.Partition k × Nat.Partition (n - k)) :
      Finset (Σ m : Nat.Partition n, Finset ↥(partLabels m.parts)) :=
    if hk : z.1 ≤ n then
      let m := mkPart z hk
      ((Finset.univ : Finset (Finset ↥(partLabels m.parts))).filter
        fun s => (s.val.map fun x => x.1.1) = z.2.1.parts).map
        (Function.Embedding.sigmaMk m)
    else ∅
  have hstep :
      (∑ z ∈ S, partitionWeight z.2.1.parts * partitionWeight z.2.2.parts) =
        ∑ z ∈ S, ∑ p ∈ fiber z, partitionWeight p.1.parts := by
    refine Finset.sum_congr rfl fun z hz => ?_
    have hk : z.1 ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sigma.mp hz).1)
    dsimp only [fiber]
    rw [dite_eq_left hk, Finset.sum_map]
    simp only [Function.Embedding.sigmaMk_apply, Finset.sum_const, nsmul_eq_mul]
    let m := mkPart z hk
    have hle : z.2.1.parts ≤ m.parts := Multiset.le_add_right _ _
    have hsub : m.parts - z.2.1.parts = z.2.2.parts := by
      ext a
      change (z.2.1.parts + z.2.2.parts - z.2.1.parts).count a = z.2.2.parts.count a
      rw [Multiset.count_sub, Multiset.count_add]
      omega
    rw [card_subsets_with_multiset m.parts z.2.1.parts hle,
      multisetChoose_mul_partitionWeight hle, hsub]
  rw [hstep, ← Finset.sum_biUnion]
  · have hLHS2 :
        (∑ m ∈ roughPartitions n y, ∑ s : Finset ↥(partLabels m.parts), partitionWeight m.parts) =
          ∑ p ∈ (roughPartitions n y).sigma
              (fun m => (Finset.univ : Finset (Finset ↥(partLabels m.parts)))),
            partitionWeight p.1.parts := by
      rw [Finset.sum_sigma]
    rw [hLHS2]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext ⟨m, s⟩
    simp only [Finset.mem_sigma, Finset.mem_univ, and_true, Finset.mem_biUnion, S, Finset.mem_product]
    constructor
    · intro hm
      let e : Multiset ℕ := s.val.map fun x => x.1.1
      have he_le : e ≤ m.parts := by
        rw [Multiset.le_iff_count]
        intro d
        have hcnt : e.count d = (s.filter fun x => x.1.1 = d).card := by
          dsimp only [e]
          rw [Multiset.count_map]
          change _ = (s.filter fun x => x.1.1 = d).val.card
          rw [Finset.filter_val]
          congr 1
          exact Multiset.filter_congr fun _ _ => eq_comm
        rw [hcnt]
        calc
          (s.filter fun x => x.1.1 = d).card
            ≤ ((partLabels m.parts).filter fun x => x.1 = d).card := by
              let f : ↥(partLabels m.parts) → ℕ × ℕ := Subtype.val
              have hsub : (s.filter fun x => x.1.1 = d).map ⟨f, Subtype.val_injective⟩ ⊆
                  (partLabels m.parts).filter fun x => x.1 = d := by
                intro x hx
                obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
                exact Finset.mem_filter.mpr ⟨y.2, (Finset.mem_filter.mp hy).2⟩
              simpa [Finset.card_map] using Finset.card_le_card hsub
          _ = m.parts.count d := card_partLabels_degree_eq_count m.parts d
      let k := e.sum
      have hadd_e : e + (m.parts - e) = m.parts := by
        rw [add_comm, Multiset.sub_add_cancel he_le]
      have hk : k ≤ n := by
        have hs := congrArg Multiset.sum hadd_e
        rw [Multiset.sum_add, m.parts_sum] at hs
        dsimp only [k]; omega
      let p1 : Nat.Partition k := ⟨e, fun hi => m.parts_pos (Multiset.mem_of_le he_le hi), rfl⟩
      let p2 : Nat.Partition (n - k) :=
        ⟨m.parts - e,
          fun hi => m.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) hi),
          by
            have hs := congrArg Multiset.sum hadd_e
            rw [Multiset.sum_add, m.parts_sum] at hs
            dsimp only [k]
            omega⟩
      refine ⟨⟨k, p1, p2⟩, ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk), ?_, ?_⟩, ?_⟩
      · rw [mem_roughPartitions]
        intro i hi
        exact mem_roughPartitions.mp hm i (Multiset.mem_of_le he_le hi)
      · rw [mem_roughPartitions]
        intro i hi
        exact mem_roughPartitions.mp hm i (Multiset.mem_of_le (Multiset.sub_le_self _ _) hi)
      · dsimp only [fiber]
        rw [dite_eq_left hk]
        have hmEq : mkPart ⟨k, p1, p2⟩ hk = m := Nat.Partition.ext hadd_e
        have hmem_cast : ∀ (m' : Nat.Partition n) (heq : m' = m)
            (t : Finset ↥(partLabels m.parts)),
            (t.val.map fun x => x.1.1) = p1.parts →
            (⟨m, t⟩ : Σ q : Nat.Partition n, Finset ↥(partLabels q.parts)) ∈
              ((Finset.univ : Finset (Finset ↥(partLabels m'.parts))).filter
                fun s => (s.val.map fun x => x.1.1) = p1.parts).map
                (Function.Embedding.sigmaMk m') := by
          rintro _ rfl t ht
          exact Finset.mem_map.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩, rfl⟩
        exact hmem_cast (mkPart ⟨k, p1, p2⟩ hk) hmEq s rfl
    · rintro ⟨⟨k, p1, p2⟩, ⟨hk, hp1, hp2⟩, hmem⟩
      have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      dsimp only [fiber] at hmem
      rw [dite_eq_left hkle] at hmem
      obtain ⟨s', _, hEq⟩ := Finset.mem_map.mp hmem
      have hmEq : m = mkPart ⟨k, p1, p2⟩ hkle := (Sigma.mk.inj hEq).1.symm
      rw [mem_roughPartitions, hmEq]
      intro i hi
      rcases Multiset.mem_add.mp hi with h1 | h2
      · exact mem_roughPartitions.mp hp1 i h1
      · exact mem_roughPartitions.mp hp2 i h2
  · intro z₁ hz₁ z₂ hz₂ hne
    change Disjoint (fiber z₁) (fiber z₂)
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    have hk₁ : z₁.1 ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sigma.mp hz₁).1)
    have hk₂ : z₂.1 ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sigma.mp hz₂).1)
    dsimp only [fiber] at hp₁ hp₂
    rw [dite_eq_left hk₁] at hp₁
    rw [dite_eq_left hk₂] at hp₂
    obtain ⟨s₁, hs₁, hEq₁⟩ := Finset.mem_map.mp hp₁
    obtain ⟨s₂, hs₂, hEq₂⟩ := Finset.mem_map.mp hp₂
    have hEq := hEq₁.trans hEq₂.symm
    have hmEq := (Sigma.mk.inj hEq).1
    have hsEq := (Sigma.mk.inj hEq).2
    have hparts_sum : z₁.2.1.parts + z₁.2.2.parts = z₂.2.1.parts + z₂.2.2.parts :=
      congrArg Nat.Partition.parts hmEq
    have hmap₁ := (Finset.mem_filter.mp hs₁).2
    have hmap₂ := (Finset.mem_filter.mp hs₂).2
    have hp1Eq : z₁.2.1.parts = z₂.2.1.parts := by
      have hm_eq_parts : ∀ {m₁ m₂ : Nat.Partition n} (hm : m₁ = m₂)
          {t₁ : Finset ↥(partLabels m₁.parts)} {t₂ : Finset ↥(partLabels m₂.parts)},
          HEq t₁ t₂ → (t₁.val.map fun x => x.1.1) = (t₂.val.map fun x => x.1.1) := by
        rintro m₁ _ rfl t₁ t₂ ht
        rw [eq_of_heq ht]
      rw [← hmap₁, ← hmap₂]
      exact hm_eq_parts hmEq hsEq
    have hkEq : z₁.1 = z₂.1 := by
      rw [← z₁.2.1.parts_sum, ← z₂.2.1.parts_sum, hp1Eq]
    have hp2Eq : z₁.2.2.parts = z₂.2.2.parts := by
      rw [hp1Eq] at hparts_sum
      exact add_left_cancel hparts_sum
    apply hne
    rcases z₁ with ⟨k₁, a₁, b₁⟩
    rcases z₂ with ⟨k₂, a₂, b₂⟩
    dsimp only at hkEq hp1Eq hp2Eq
    subst hkEq
    congr 1
    exact Prod.ext (Nat.Partition.ext hp1Eq) (Nat.Partition.ext hp2Eq)

/-- **Polynomial-in-`1/κ` Upper Bound on `modelMeasure κ n (fun m => 2 ^ m.card)`**:
For `0 < κ < 1` and `n > 0`, `modelMeasure κ n (fun m => 2 ^ m.card) ≤ 2 / κ + 1 / κ ^ 2`. -/
theorem modelMeasure_two_pow_le {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) {n : ℕ} (hn : 0 < n) :
    modelMeasure κ n (fun m => (2 : ℝ) ^ m.card) ≤ 2 / κ + 1 / κ ^ 2 := by
  set y := roughCutoff κ n
  have hy_eq : y = Nat.floor (κ * (n : ℝ)) := roughCutoff_eq_floor hκ1 hn
  have hy1_gt : κ * (n : ℝ) < (y : ℝ) + 1 := by
    rw [hy_eq]; exact Nat.lt_floor_add_one _
  have hy1_pos : (0 : ℝ) < (y : ℝ) + 1 := by positivity
  have hn_div : (n : ℝ) * ((y : ℝ) + 1)⁻¹ ≤ 1 / κ := by
    rw [le_div_iff₀ hκ0]
    have h1 : (n : ℝ) * ((y : ℝ) + 1)⁻¹ * κ = (κ * (n : ℝ)) / ((y : ℝ) + 1) := by
      rw [div_eq_mul_inv]; ring
    rw [h1, div_le_one hy1_pos]
    exact hy1_gt.le
  unfold modelMeasure
  simp_rw [lambdaWeight_eq_mul_partitionWeight, mul_assoc]
  rw [← Finset.mul_sum, sum_partitionWeight_mul_two_pow n y]
  have hsum_le : (∑ k ∈ range (n + 1), roughMass k y * roughMass (n - k) y) ≤
      2 * ((y : ℝ) + 1)⁻¹ + (n : ℝ) * (((y : ℝ) + 1)⁻¹) ^ 2 := by
    have h0mem : 0 ∈ range (n + 1) := Finset.mem_range.mpr (by omega)
    have hnmem : n ∈ (range (n + 1)).erase 0 :=
      Finset.mem_erase.mpr ⟨hn.ne', Finset.mem_range.mpr (by omega)⟩
    rw [← Finset.add_sum_erase _ _ h0mem, ← Finset.add_sum_erase _ _ hnmem]
    simp only [Nat.sub_zero, Nat.sub_self, roughMass_zero, one_mul, mul_one]
    have hrn : roughMass n y ≤ ((y : ℝ) + 1)⁻¹ := roughMass_le_inv_succ y n hn
    have hmid :
        (∑ k ∈ ((range (n + 1)).erase 0).erase n, roughMass k y * roughMass (n - k) y) ≤
          (n : ℝ) * (((y : ℝ) + 1)⁻¹) ^ 2 := by
      calc
        (∑ k ∈ ((range (n + 1)).erase 0).erase n, roughMass k y * roughMass (n - k) y)
          ≤ ∑ _k ∈ ((range (n + 1)).erase 0).erase n, (((y : ℝ) + 1)⁻¹) ^ 2 := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hne_n := (Finset.mem_erase.mp hk).1
            have hk' := Finset.mem_erase.mp (Finset.mem_erase.mp hk).2
            have hne_0 := hk'.1
            have hlt := Finset.mem_range.mp hk'.2
            rw [sq]
            exact mul_le_mul (roughMass_le_inv_succ y k (by omega))
              (roughMass_le_inv_succ y (n - k) (by omega))
              (roughMass_nonneg _ _) (by positivity)
        _ = ((((range (n + 1)).erase 0).erase n).card : ℝ) * (((y : ℝ) + 1)⁻¹) ^ 2 := by simp
        _ ≤ (n : ℝ) * (((y : ℝ) + 1)⁻¹) ^ 2 := by
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            have hcard : (((range (n + 1)).erase 0).erase n).card ≤ n := by
              rw [Finset.card_erase_of_mem hnmem, Finset.card_erase_of_mem h0mem, Finset.card_range]
              omega
            exact_mod_cast hcard
    linarith
  calc
    (n : ℝ) * ∑ k ∈ range (n + 1), roughMass k y * roughMass (n - k) y
      ≤ (n : ℝ) * (2 * ((y : ℝ) + 1)⁻¹ + (n : ℝ) * (((y : ℝ) + 1)⁻¹) ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg n)
    _ = 2 * ((n : ℝ) * ((y : ℝ) + 1)⁻¹) + ((n : ℝ) * ((y : ℝ) + 1)⁻¹) ^ 2 := by ring
    _ ≤ 2 * (1 / κ) + (1 / κ) ^ 2 := by
        have hsq : ((n : ℝ) * ((y : ℝ) + 1)⁻¹) ^ 2 ≤ (1 / κ) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hn_div 2
        linarith
    _ = 2 / κ + 1 / κ ^ 2 := by ring

/-- Uniform bound `modelMeasure κ n (fun _ => 1) ≤ 1 / κ` for `0 < κ < 1`, `n > 0`. -/
theorem modelMeasure_one_le {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) {n : ℕ} (hn : 0 < n) :
    modelMeasure κ n (fun _ => 1) ≤ 1 / κ := by
  set y := roughCutoff κ n
  have hy_eq : y = Nat.floor (κ * (n : ℝ)) := roughCutoff_eq_floor hκ1 hn
  have hy1_gt : κ * (n : ℝ) < (y : ℝ) + 1 := by
    rw [hy_eq]; exact Nat.lt_floor_add_one _
  have hy1_pos : (0 : ℝ) < (y : ℝ) + 1 := by positivity
  unfold modelMeasure
  simp_rw [lambdaWeight_eq_mul_partitionWeight, mul_one]
  rw [← Finset.mul_sum]
  change (n : ℝ) * roughMass n y ≤ 1 / κ
  calc
    (n : ℝ) * roughMass n y ≤ (n : ℝ) * ((y : ℝ) + 1)⁻¹ :=
      mul_le_mul_of_nonneg_left (roughMass_le_inv_succ y n hn) (Nat.cast_nonneg n)
    _ ≤ 1 / κ := by
      rw [le_div_iff₀ hκ0]
      have h1 : (n : ℝ) * ((y : ℝ) + 1)⁻¹ * κ = (κ * (n : ℝ)) / ((y : ℝ) + 1) := by
        rw [div_eq_mul_inv]; ring
      rw [h1, div_le_one hy1_pos]
      exact hy1_gt.le

/-- Pointwise bound `|tagWeight n g m| ≤ 12 + 2 * 2 ^ m.card` valid for ALL 14 tags
`g : ConcreteChar3MarkTag` on any multiset `m` with positive parts summing to `n`. -/
theorem abs_tagWeight_le_two_pow {n : ℕ} (hn : 0 < n) (g : ConcreteChar3MarkTag)
    {m : Multiset ℕ} (hsum : m.sum = n) (hpos : ∀ d ∈ m, 0 < d) :
    |tagWeight n g m| ≤ 12 + 2 * (2 : ℝ) ^ m.card := by
  have hcard : Fintype.card (Finset ↥(partLabels m)) = 2 ^ m.card := by
    rw [Fintype.card_finset, Fintype.card_coe, card_partLabels]
  have hmass_bounds : ∀ s : Finset ↥(partLabels m),
      0 ≤ mass (partWeight n m) s ∧ mass (partWeight n m) s ≤ 1 := by
    intro s
    refine ⟨Finset.sum_nonneg fun x _ => (partWeight_pos hn hpos x).le, ?_⟩
    calc
      mass (partWeight n m) s ≤ ∑ x : ↥(partLabels m), partWeight n m x :=
        Finset.sum_le_univ_sum_of_nonneg fun x => (partWeight_pos hn hpos x).le
      _ = 1 := sum_partWeight hn hsum
  have hmob : ∀ s : Finset ↥(partLabels m), |mobiusSign s| = 1 := fun s => by
    unfold mobiusSign; rw [abs_pow, abs_neg, abs_one, one_pow]
  have htot : |totalSign ↥(partLabels m)| = 1 := hmob Finset.univ
  have hp1 : |DswCubicOT.Mark.p1 ↥(partLabels m)| ≤ 1 := by
    unfold DswCubicOT.Mark.p1; split_ifs <;> norm_num
  have hsum_le : ∀ F : Finset ↥(partLabels m) → ℝ,
      (∀ s, |F s| ≤ 1) → |∑ s : Finset ↥(partLabels m), F s| ≤ (2 : ℝ) ^ m.card := by
    intro F hF
    calc
      |∑ s : Finset ↥(partLabels m), F s| ≤ ∑ s : Finset ↥(partLabels m), |F s| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _s : Finset ↥(partLabels m), (1 : ℝ) := Finset.sum_le_sum fun s _ => hF s
      _ = (2 : ℝ) ^ m.card := by simp [hcard]
  have hZRaw : ∀ (I : Set ℝ) (f : ℝ → ℝ), (∀ t ∈ I, |f t| ≤ 1) →
      |ZRawType n I f m| ≤ (2 : ℝ) ^ m.card := by
    intro I f hf
    refine hsum_le _ fun s => ?_
    by_cases hmem : mass (partWeight n m) s ∈ I
    · rw [ite_eq_left hmem, abs_mul, hmob, mul_one]; exact hf _ hmem
    · rw [ite_eq_right hmem, abs_zero]; exact zero_le_one
  have hcut : |DswCubicOT.Mark.cutoffSigned (partWeight n m) (79 / 200)| ≤ (2 : ℝ) ^ m.card := by
    refine hsum_le _ fun s => ?_
    split_ifs
    · rw [hmob]
    · simp
  have hT : |DswCubicOT.Mark.T (partWeight n m)| ≤ (2 : ℝ) ^ m.card := by
    refine hsum_le _ fun s => ?_
    rw [abs_mul, hmob, mul_one]
    unfold lowerWeight tieWeight
    split_ifs <;> norm_num
  have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ m.card := by positivity
  cases g with
  | primeIndicator =>
    change |DswCubicOT.Mark.p1 ↥(partLabels m)| ≤ _
    linarith
  | unsignedU0 =>
    have h := hsum_le (fun s => if mass (partWeight n m) s ≤ 9 / 20 then
        mobiusSign s * (1 - mass (partWeight n m) s) else 0) fun s => by
      split_ifs
      · rw [abs_mul, hmob, one_mul, abs_le]
        have hm := hmass_bounds s
        constructor <;> linarith
      · simp
    change |∑ s : Finset ↥(partLabels m), if mass (partWeight n m) s ≤ 9 / 20 then
        mobiusSign s * (1 - mass (partWeight n m) s) else 0| ≤ _
    linarith
  | unsignedTLow =>
    have h := hsum_le (fun s => if mass (partWeight n m) s ≤ 9 / 20 then mobiusSign s else 0) fun s => by
      split_ifs
      · rw [hmob]
      · simp
    change |∑ s : Finset ↥(partLabels m), if mass (partWeight n m) s ≤ 9 / 20 then mobiusSign s else 0| ≤ _
    linarith
  | unsignedConstOne =>
    change |(1 : ℝ)| ≤ _
    norm_num; linarith
  | unsignedCutoff79 =>
    change |DswCubicOT.Mark.cutoffSigned (partWeight n m) (79 / 200)| ≤ _
    linarith
  | signedZL =>
    have h := hZRaw (Set.Ioc 0 (10 / 27)) id fun t ht => by
      rw [id_eq, abs_le]; constructor <;> linarith [ht.1, ht.2]
    change |ZRawType n (Set.Ioc 0 (10 / 27)) id m| ≤ _
    linarith
  | signedZH =>
    have h := hZRaw (Set.Ioo (10 / 27) (11 / 20)) id fun t ht => by
      rw [id_eq, abs_le]; constructor <;> linarith [ht.1, ht.2]
    change |ZRawType n (Set.Ioo (10 / 27) (11 / 20)) id m| ≤ _
    linarith
  | signedZL1a =>
    have h := hZRaw (Set.Ioc 0 (17 / 50)) id fun t ht => by
      rw [id_eq, abs_le]; constructor <;> linarith [ht.1, ht.2]
    change |ZRawType n (Set.Ioc 0 (17 / 50)) id m| ≤ _
    linarith
  | signedZL1b =>
    have h := hZRaw (Set.Ioc (17 / 50) (10 / 27)) id fun t ht => by
      rw [id_eq, abs_le]; constructor <;> linarith [ht.1, ht.2]
    change |ZRawType n (Set.Ioc (17 / 50) (10 / 27)) id m| ≤ _
    linarith
  | signedCutoff79 =>
    change |-totalSign ↥(partLabels m) * DswCubicOT.Mark.cutoffSigned (partWeight n m) (79 / 200)| ≤ _
    rw [abs_mul, abs_neg, htot, one_mul]
    linarith
  | signedTHigh =>
    change |char3THighType n m| ≤ _
    rw [char3THighType_eq_ZRawType]
    have h := hZRaw (Set.Ico (1 / 2) (11 / 20)) tieWeight fun t _ => by
      unfold tieWeight; split_ifs <;> norm_num
    linarith
  | minDeleted1a =>
    change |minDeleted1aType n m| ≤ _
    unfold minDeleted1aType
    split_ifs
    · have h1m : |1 - totalSign ↥(partLabels m)| ≤ 2 := by
        have := abs_sub (1 : ℝ) (totalSign ↥(partLabels m))
        rw [abs_one, htot] at this; linarith
      have h3c : |3 + DswCubicOT.Mark.cutoffSigned (partWeight n m) (79 / 200)| ≤ 3 + (2 : ℝ) ^ m.card := by
        have := abs_add_le (3 : ℝ) (DswCubicOT.Mark.cutoffSigned (partWeight n m) (79 / 200))
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 3)] at this; linarith
      have hprod : |(1 - totalSign ↥(partLabels m)) *
          (3 + DswCubicOT.Mark.cutoffSigned (partWeight n m) (79 / 200))| ≤ 2 * (3 + (2 : ℝ) ^ m.card) := by
        rw [abs_mul]
        exact mul_le_mul h1m h3c (abs_nonneg _) (by norm_num)
      have htri := abs_sub (6 * DswCubicOT.Mark.p1 ↥(partLabels m))
        ((1 - totalSign ↥(partLabels m)) * (3 + DswCubicOT.Mark.cutoffSigned (partWeight n m) (79 / 200)))
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)] at htri
      linarith
    · rw [abs_zero]; linarith
  | minDeleted1b =>
    change |minDeleted1bType n m| ≤ _
    unfold minDeleted1bType
    split_ifs
    · have h1 : |DswCubicOT.Mark.T (partWeight n m) + 1 - totalSign ↥(partLabels m)| ≤ (2 : ℝ) ^ m.card + 2 := by
        have htri1 := abs_sub (DswCubicOT.Mark.T (partWeight n m) + 1) (totalSign ↥(partLabels m))
        have htri2 := abs_add_le (DswCubicOT.Mark.T (partWeight n m)) (1 : ℝ)
        rw [abs_one] at htri2
        rw [htot] at htri1
        linarith
      have htri := abs_sub (3 * DswCubicOT.Mark.p1 ↥(partLabels m))
        (DswCubicOT.Mark.T (partWeight n m) + 1 - totalSign ↥(partLabels m))
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at htri
      linarith
    · rw [abs_zero]; linarith
  | zeroSign =>
    change |-totalSign ↥(partLabels m)| ≤ _
    rw [abs_neg, htot]
    linarith

/-- Uniform polynomial-in-`1/κ` bound on `modelMeasure κ n (fun m => |tagWeight n g m|)`
for ALL 14 tags `g : ConcreteChar3MarkTag` (`≤ 20 / κ^2` for `0 < κ < 1`, `n > 0`). -/
theorem modelMeasure_abs_tagWeight_le {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) {n : ℕ} (hn : 0 < n)
    (g : ConcreteChar3MarkTag) :
    modelMeasure κ n (fun m => |tagWeight n g m|) ≤ 20 / κ ^ 2 := by
  have h1 : modelMeasure κ n (fun m => |tagWeight n g m|) ≤
      12 * modelMeasure κ n (fun _ => 1) + 2 * modelMeasure κ n (fun m => (2 : ℝ) ^ m.card) := by
    rw [← modelMeasure_const_mul, ← modelMeasure_const_mul, ← modelMeasure_add]
    unfold modelMeasure
    refine Finset.sum_le_sum fun m hm => ?_
    have hlw : 0 ≤ lambdaWeight n m :=
      mul_nonneg (Nat.cast_nonneg n) (partitionWeight_nonneg m.parts)
    refine mul_le_mul_of_nonneg_left ?_ hlw
    have hgt := mem_roughPartitions.mp hm
    simpa only [mul_one] using abs_tagWeight_le_two_pow hn g m.parts_sum (fun d hd => by have := hgt d hd; omega)
  have hb1 := modelMeasure_one_le hκ0 hκ1 hn
  have hb2 := modelMeasure_two_pow_le hκ0 hκ1 hn
  have hinv_le : 1 / κ ≤ 1 / κ ^ 2 := by
    rw [div_le_div_iff₀ hκ0 (sq_pos_of_pos hκ0)]
    nlinarith
  have h20 : (12 : ℝ) * (1 / κ) + 2 * (2 / κ + 1 / κ ^ 2) ≤ 20 / κ ^ 2 := by
    have hpos : 0 ≤ 1 / κ ^ 2 := by positivity
    calc
      (12 : ℝ) * (1 / κ) + 2 * (2 / κ + 1 / κ ^ 2)
        = 16 * (1 / κ) + 2 * (1 / κ ^ 2) := by ring
      _ ≤ 16 * (1 / κ ^ 2) + 2 * (1 / κ ^ 2) := by linarith
      _ = 18 * (1 / κ ^ 2) := by ring
      _ ≤ 20 * (1 / κ ^ 2) := by linarith
      _ = 20 / κ ^ 2 := by ring
  linarith

/-- Polynomial-in-`n` cardinality bound `(roughPartitions n y).card ≤ (n + 1) ^ ⌊1 / κ⌋`
for `0 < κ < 1`, `n > 0`, `y = roughCutoff κ n`. -/
theorem card_roughPartitions_le {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) {n : ℕ} (hn : 0 < n) :
    (roughPartitions n (roughCutoff κ n)).card ≤ (n + 1) ^ (Nat.floor (1 / κ)) := by
  set y := roughCutoff κ n
  set R := Nat.floor (1 / κ)
  have hcard_le : ∀ m ∈ roughPartitions n y, m.parts.card ≤ R := by
    intro m hm
    have hy_eq : y = Nat.floor (κ * (n : ℝ)) := roughCutoff_eq_floor hκ1 hn
    have hmul : m.parts.card * (y + 1) ≤ n := by
      have h1 : m.parts.card * (y + 1) = (m.parts.map fun _ => y + 1).sum := by simp
      have hle : ∀ d ∈ m.parts, y + 1 ≤ d := fun d hd => by
        have := mem_roughPartitions.mp hm d hd; omega
      have h2 : ∀ s : Multiset ℕ, (∀ d ∈ s, y + 1 ≤ d) → (s.map fun _ => y + 1).sum ≤ s.sum := by
        intro s
        induction s using Multiset.induction_on with
        | empty => simp
        | cons a s ih =>
          intro h
          rw [Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons]
          exact Nat.add_le_add (h a (Multiset.mem_cons_self _ _))
            (ih fun d hd => h d (Multiset.mem_cons_of_mem hd))
      exact h1.le.trans ((h2 m.parts hle).trans_eq m.parts_sum)
    have hlt : κ * (n : ℝ) < (y : ℝ) + 1 := by
      rw [hy_eq]; exact Nat.lt_floor_add_one _
    have hmulR : (m.parts.card : ℝ) * ((y : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast hmul
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hc : (m.parts.card : ℝ) ≤ 1 / κ := by
      rw [le_div_iff₀ hκ0]
      have h0 : (0 : ℝ) ≤ (m.parts.card : ℝ) := Nat.cast_nonneg _
      have h1 : (m.parts.card : ℝ) * (κ * (n : ℝ)) ≤ (n : ℝ) :=
        (mul_le_mul_of_nonneg_left hlt.le h0).trans hmulR
      nlinarith
    exact (Nat.le_floor_iff (by positivity)).mpr hc
  let encode (m : ↥(roughPartitions n y)) : Fin R → Fin (n + 1) :=
    let L := m.1.parts.sort (· ≤ ·)
    fun i =>
      if hi : i.val < L.length then
        ⟨L[i.val], by
          have hmem : L[i.val] ∈ m.1.parts := (Multiset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi)
          have hle : L[i.val] ≤ n := m.1.parts_sum ▸ Multiset.le_sum_of_mem hmem
          omega⟩
      else ⟨0, Nat.succ_pos n⟩
  have hinj : Function.Injective encode := by
    intro m₁ m₂ hEq
    apply Subtype.ext
    ext
    let L₁ := m₁.1.parts.sort (· ≤ ·)
    let L₂ := m₂.1.parts.sort (· ≤ ·)
    have hlen₁ : L₁.length ≤ R := by
      rw [Multiset.length_sort]; exact hcard_le m₁.1 m₁.2
    have hlen₂ : L₂.length ≤ R := by
      rw [Multiset.length_sort]; exact hcard_le m₂.1 m₂.2
    have hpos₁ : ∀ x ∈ L₁, x ≠ 0 := fun x hx =>
      (m₁.1.parts_pos ((Multiset.mem_sort (· ≤ ·)).mp hx)).ne'
    have hpos₂ : ∀ x ∈ L₂, x ≠ 0 := fun x hx =>
      (m₂.1.parts_pos ((Multiset.mem_sort (· ≤ ·)).mp hx)).ne'
    have hlen : L₁.length = L₂.length := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · let i : Fin R := ⟨L₁.length, lt_of_lt_of_le hlt hlen₂⟩
        have h := congrArg Fin.val (congrFun hEq i)
        dsimp only [encode, L₁, L₂] at h
        rw [dite_eq_right (lt_irrefl _), dite_eq_left hlt] at h
        exact hpos₂ L₂[L₁.length] (List.getElem_mem hlt) h.symm
      · let i : Fin R := ⟨L₂.length, lt_of_lt_of_le hgt hlen₁⟩
        have h := congrArg Fin.val (congrFun hEq i)
        dsimp only [encode, L₁, L₂] at h
        rw [dite_eq_left hgt, dite_eq_right (lt_irrefl _)] at h
        exact hpos₁ L₁[L₂.length] (List.getElem_mem hgt) h
    have hLeq : L₁ = L₂ := List.ext_getElem hlen fun j hj₁ hj₂ => by
      let i : Fin R := ⟨j, lt_of_lt_of_le hj₁ hlen₁⟩
      have h := congrArg Fin.val (congrFun hEq i)
      dsimp only [encode, L₁, L₂] at h
      rw [dite_eq_left hj₁, dite_eq_left hj₂] at h
      exact h
    have hs1 : (L₁ : Multiset ℕ) = m₁.1.parts := Multiset.sort_eq (r := (· ≤ ·)) m₁.1.parts
    have hs2 : (L₂ : Multiset ℕ) = m₂.1.parts := Multiset.sort_eq (r := (· ≤ ·)) m₂.1.parts
    rw [← hs1, ← hs2, hLeq]
  have hcard := Fintype.card_le_of_injective encode hinj
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] using hcard

end PartitionWeightBounds

section ElementaryPrimeAndSingularBounds

variable {F : Type*} [Field F] [Fintype F]

theorem twice_geom_sum_le (q m : ℕ) (hq : 3 ≤ q) :
    2 * ∑ d ∈ Finset.Icc 1 m, q ^ d ≤ q ^ (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hI : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext d; simp only [mem_Icc, mem_insert]; omega
    rw [hI, Finset.sum_insert (show m + 1 ∉ Finset.Icc 1 m by simp)]
    calc
      2 * (q ^ (m + 1) + ∑ d ∈ Finset.Icc 1 m, q ^ d) ≤ 3 * q ^ (m + 1) := by omega
      _ ≤ q ^ (m + 1 + 1) := by
        rw [pow_succ, mul_comm 3]
        exact Nat.mul_le_mul_left _ hq

/-- Exact two-sided prime-polynomial counting bound for `q ≥ 3` and `d ≥ 1`:
`d * π_q(d) ≤ q^d ≤ d * π_q(d) + q^(d/2 + 1)`. -/
theorem card_P_mul_deg_bounds (hq : 3 ≤ Fintype.card F) {d : ℕ} (hd : 0 < d) :
    d * Nat.card (P F d) ≤ Fintype.card F ^ d ∧
      Fintype.card F ^ d ≤ d * Nat.card (P F d) + Fintype.card F ^ (d / 2 + 1) := by
  refine ⟨by rw [mul_comm]; exact DswCubicOT.MinimalPrimeStrip.card_monic_primes_mul_degree_le d hd, ?_⟩
  let q := Fintype.card F
  let S := d.divisors.erase d
  have hsub : S ⊆ Finset.Icc 1 (d / 2) := by
    intro k hk
    obtain ⟨hne, hkd⟩ := mem_erase.mp hk
    have hdv := Nat.dvd_of_mem_divisors hkd
    have hpos := Nat.pos_of_mem_divisors hkd
    obtain ⟨m, hm⟩ := hdv
    have hm2 : 2 ≤ m := by
      by_contra h
      have hm0 : m ≠ 0 := by intro h0; rw [h0, mul_zero] at hm; exact hd.ne' hm
      have hm1 : m = 1 := by omega
      rw [hm1, mul_one] at hm
      exact hne hm.symm
    have hle : k * 2 ≤ d := (Nat.mul_le_mul_left k hm2).trans_eq hm.symm
    exact mem_Icc.mpr ⟨hpos, (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr hle⟩
  have he := prime_divisor_degree_count (F := F) hd
  have hdmem : d ∈ d.divisors := Nat.mem_divisors.mpr ⟨dvd_refl _, hd.ne'⟩
  rw [← Finset.sum_erase_add d.divisors (fun k => k * Nat.card (P F k)) hdmem] at he
  have hS : (∑ k ∈ S, k * Nat.card (P F k)) ≤ ∑ k ∈ Finset.Icc 1 (d / 2), q ^ k := by
    calc
      ∑ k ∈ S, k * Nat.card (P F k)
        ≤ ∑ k ∈ S, q ^ k := Finset.sum_le_sum fun k hk => by
            rw [mul_comm]
            exact DswCubicOT.MinimalPrimeStrip.card_monic_primes_mul_degree_le k
              (Nat.pos_of_mem_divisors (mem_of_mem_erase hk))
      _ ≤ ∑ k ∈ Finset.Icc 1 (d / 2), q ^ k := Finset.sum_le_sum_of_subset hsub
  have hg := twice_geom_sum_le q (d / 2) hq
  change q ^ d = (∑ k ∈ S, k * Nat.card (P F k)) + d * Nat.card (P F d) at he
  change q ^ d ≤ d * Nat.card (P F d) + q ^ (d / 2 + 1)
  omega

/-- Cardinality of `primesAtDegree F d` equals `Nat.card (P F d)`. -/
theorem card_primesAtDegree_eq_card_P (d : ℕ) :
    (primesAtDegree (F := F) d).card = Nat.card (P F d) := by
  let e : ↥(primesAtDegree (F := F) d) ≃ P F d :=
    { toFun := fun p =>
        let h := mem_primesAtDegree_iff.mp p.2
        ⟨p.1, ⟨h.1, h.2.1⟩, h.2.2⟩
      invFun := fun p => ⟨p.1, mem_primesAtDegree_iff.mpr ⟨p.2.1.1, p.2.1.2, p.2.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.card_congr e]

theorem harmonic_sum_ge_log_succ (y : ℕ) :
    Real.log ((y : ℝ) + 1) ≤ ∑ d ∈ Finset.Icc 1 y, ((d : ℝ))⁻¹ := by
  induction y with
  | zero => simp
  | succ y ih =>
    have hI : Finset.Icc 1 (y + 1) = insert (y + 1) (Finset.Icc 1 y) := by
      ext d; simp only [mem_Icc, mem_insert]; omega
    rw [hI, Finset.sum_insert (show y + 1 ∉ Finset.Icc 1 y by simp)]
    have hy1 : (0 : ℝ) < (y : ℝ) + 1 := by positivity
    have hy2 : (0 : ℝ) < (y : ℝ) + 2 := by positivity
    have hstep : Real.log ((y : ℝ) + 2) - Real.log ((y : ℝ) + 1) ≤ ((y + 1 : ℕ) : ℝ)⁻¹ := by
      rw [← Real.log_div hy2.ne' hy1.ne']
      have hdiv : ((y : ℝ) + 2) / ((y : ℝ) + 1) = 1 + ((y : ℝ) + 1)⁻¹ := by
        field_simp; ring
      rw [hdiv]
      push_cast
      have hle := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + ((y : ℝ) + 1)⁻¹)
      linarith
    have h2eq : ((y + 1 : ℕ) : ℝ) + 1 = (y : ℝ) + 2 := by push_cast; ring
    rw [h2eq]
    push_cast at hstep ⊢
    linarith

theorem harmonic_tail_le_one_add_log {y n : ℕ} (hy : y < n) :
    (∑ d ∈ Finset.Ioc y n, ((d : ℝ))⁻¹) ≤ 1 + Real.log ((n : ℝ) / ((y : ℝ) + 1)) := by
  have hmem : y + 1 ∈ Finset.Ioc y n := Finset.mem_Ioc.mpr ⟨by omega, hy⟩
  have hsplit : Finset.Ioc y n = insert (y + 1) (Finset.Ioc (y + 1) n) := by
    ext d; simp only [mem_Ioc, mem_insert]; omega
  rw [hsplit, Finset.sum_insert (show y + 1 ∉ Finset.Ioc (y + 1) n by simp)]
  have h1 : (((y + 1 : ℕ) : ℝ))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ y + 1 by omega))
  have hrest : (∑ d ∈ Finset.Ioc (y + 1) n, ((d : ℝ))⁻¹) ≤ Real.log ((n : ℝ) / ((y : ℝ) + 1)) := by
    have htele : ∀ m : ℕ, y + 1 ≤ m →
        (∑ d ∈ Finset.Ioc (y + 1) m, ((d : ℝ))⁻¹) ≤ Real.log (m : ℝ) - Real.log ((y : ℝ) + 1) := by
      intro m
      induction m with
      | zero => intro h; omega
      | succ m ih =>
        intro hm
        by_cases hbase : m < y + 1
        · have hemp : Finset.Ioc (y + 1) (m + 1) = ∅ := Finset.Ioc_eq_empty (by omega)
          have heq : m + 1 = y + 1 := by omega
          rw [hemp, Finset.sum_empty, heq]
          push_cast; linarith
        · have hm' : y + 1 ≤ m := by omega
          have hI : Finset.Ioc (y + 1) (m + 1) = insert (m + 1) (Finset.Ioc (y + 1) m) := by
            ext d; simp only [mem_Ioc, mem_insert]; omega
          rw [hI, Finset.sum_insert (show m + 1 ∉ Finset.Ioc (y + 1) m by simp)]
          have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
          have hm1pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
          have hstep : (((m + 1 : ℕ) : ℝ))⁻¹ ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
            have hneg : 1 - (((m + 1 : ℕ) : ℝ))⁻¹ = (m : ℝ) / ((m : ℝ) + 1) := by
              push_cast; field_simp; ring
            have hexp := Real.add_one_le_exp (-(((m + 1 : ℕ) : ℝ))⁻¹)
            have hpos_div : 0 < (m : ℝ) / ((m : ℝ) + 1) := div_pos hmpos hm1pos
            have hlog := Real.log_le_log hpos_div (by linarith [hexp, hneg])
            rw [Real.log_exp, Real.log_div hmpos.ne' hm1pos.ne'] at hlog
            push_cast at hlog ⊢
            linarith
          linarith [ih hm']
    have h := htele n hy
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hy1pos : (0 : ℝ) < (y : ℝ) + 1 := by positivity
    rw [Real.log_div hnpos.ne' hy1pos.ne']
    exact h
  linarith

/-- Mertens-free elementary upper bound on the one-sided rough product over `smallMonicPrimes F y`:
`∏_{π ≤ y} (1 - |π|⁻¹) ≤ exp(2 q) / (y + 1)` for every `q ≥ 3` and `y : ℕ`. -/
theorem prod_one_sub_inv_le (hq : 3 ≤ Fintype.card F) (y : ℕ) :
    (∏ π ∈ smallMonicPrimes F y, (1 - (polyNorm F π.1 : ℝ)⁻¹)) ≤
      Real.exp (2 * (Fintype.card F : ℝ)) / ((y : ℝ) + 1) := by
  let q : ℝ := (Fintype.card F : ℝ)
  have hq3 : (3 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast hq
  have hqpos : 0 < q := by linarith
  have hterm : ∀ π ∈ smallMonicPrimes F y,
      0 ≤ 1 - (polyNorm F π.1 : ℝ)⁻¹ ∧
      1 - (polyNorm F π.1 : ℝ)⁻¹ ≤ Real.exp (-(polyNorm F π.1 : ℝ)⁻¹) := by
    intro π _
    have hN : (1 : ℝ) < (polyNorm F π.1 : ℝ) := by
      rw [polyNorm, ite_eq_right π.2.1.ne_zero, Nat.cast_pow]
      have hq1 : (1 : ℝ) < q := by linarith
      exact hq1.trans_le (le_self_pow₀ hq1.le π.2.2.natDegree_pos.ne')
    refine ⟨sub_nonneg.mpr (inv_le_one_of_one_le₀ hN.le), ?_⟩
    linarith [Real.add_one_le_exp (-(polyNorm F π.1 : ℝ)⁻¹)]
  have hprod_le :
      (∏ π ∈ smallMonicPrimes F y, (1 - (polyNorm F π.1 : ℝ)⁻¹)) ≤
        Real.exp (-(∑ π ∈ smallMonicPrimes F y, (polyNorm F π.1 : ℝ)⁻¹)) := by
    calc
      (∏ π ∈ smallMonicPrimes F y, (1 - (polyNorm F π.1 : ℝ)⁻¹))
        ≤ ∏ π ∈ smallMonicPrimes F y, Real.exp (-(polyNorm F π.1 : ℝ)⁻¹) :=
          Finset.prod_le_prod₀ (fun π hπ => (hterm π hπ).1) (fun π hπ => (hterm π hπ).2)
      _ = Real.exp (∑ π ∈ smallMonicPrimes F y, -(polyNorm F π.1 : ℝ)⁻¹) := (Real.exp_sum _ _).symm
      _ = Real.exp (-(∑ π ∈ smallMonicPrimes F y, (polyNorm F π.1 : ℝ)⁻¹)) := by
          rw [Finset.sum_neg_distrib]
  -- Group `∑_{π ∈ smallMonicPrimes F y} |π|⁻¹` by degree `d ∈ Icc 1 y`.
  have hsum_eq :
      (∑ π ∈ smallMonicPrimes F y, (polyNorm F π.1 : ℝ)⁻¹) =
        ∑ d ∈ Finset.Icc 1 y, (Nat.card (P F d) : ℝ) / q ^ d := by
    unfold smallMonicPrimes
    rw [Finset.sum_image]
    · rw [Finset.sum_attach (smallPrimes (F := F) y) (fun p => (polyNorm F p : ℝ)⁻¹)]
      have hpart : smallPrimes (F := F) y = (Finset.Icc 1 y).biUnion (primesAtDegree (F := F)) := by
        ext p
        simp only [mem_smallPrimes, mem_biUnion, mem_Icc, mem_primesAtDegree_iff]
        constructor
        · rintro ⟨hm, hi, hle⟩
          exact ⟨p.natDegree, ⟨hi.natDegree_pos, hle⟩, hm, rfl, hi⟩
        · rintro ⟨d, ⟨_, hle⟩, hm, rfl, hi⟩
          exact ⟨hm, hi, hle⟩
      rw [hpart, Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun d _ => ?_
        have hcongr : ∀ p ∈ primesAtDegree (F := F) d, (polyNorm F p : ℝ)⁻¹ = (q ^ d)⁻¹ := by
          intro p hp
          obtain ⟨hm, hd, _⟩ := mem_primesAtDegree_iff.mp hp
          rw [polyNorm, ite_eq_right hm.ne_zero, hd, Nat.cast_pow]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul,
          card_primesAtDegree_eq_card_P, div_eq_mul_inv]
      · intro d₁ _ d₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp₁ hp₂
        exact hne ((mem_primesAtDegree_iff.mp hp₁).2.1.symm.trans (mem_primesAtDegree_iff.mp hp₂).2.1)
    · intro a _ b _ h
      exact Subtype.ext (congrArg (fun π : MonicPrime F => π.1) h)
  -- Lower bound each degree `d` via `card_P_mul_deg_bounds`.
  let r : ℝ := (Real.sqrt q)⁻¹
  have hsqrt_ge : (3 / 2 : ℝ) ≤ Real.sqrt q := by
    have h1 : ((3 / 2 : ℝ) ^ 2) ≤ q := by norm_num; linarith
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (by norm_num)] at h2
  have hr_pos : 0 < r := inv_pos.mpr (by linarith)
  have hr_le : r ≤ 2 / 3 := by
    dsimp only [r]
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have hgeom : (∑ d ∈ Finset.Icc 1 y, r ^ d) ≤ 2 := by
    have h1 : (∑ d ∈ Finset.Icc 1 y, r ^ d) ≤ (∑ d ∈ Finset.range (y + 1), r ^ d) - 1 := by
      have h0 : 0 ∈ Finset.range (y + 1) := Finset.mem_range.mpr (Nat.succ_pos y)
      have heq : (Finset.range (y + 1)).erase 0 = Finset.Icc 1 y := by
        ext d; simp only [mem_erase, mem_range, mem_Icc]; omega
      rw [← Finset.add_sum_erase _ _ h0, heq, pow_zero]
      linarith
    have h2 : (∑ d ∈ Finset.range (y + 1), r ^ d) ≤ (1 - r)⁻¹ := by
      rw [geom_sum_eq (by linarith : r ≠ 1)]
      have hden : 0 < 1 - r := by linarith
      rw [show (r ^ (y + 1) - 1) / (r - 1) = (1 - r ^ (y + 1)) / (1 - r) by
        have : r - 1 ≠ 0 := by linarith
        have : 1 - r ≠ 0 := by linarith
        field_simp; ring]
      rw [div_eq_mul_inv]
      exact (mul_le_of_le_one_left (inv_nonneg.mpr hden.le) (by linarith [pow_nonneg hr_pos.le (y + 1)]))
    have h3 : (1 - r)⁻¹ ≤ 3 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
    linarith
  have hsum_ge : Real.log ((y : ℝ) + 1) - 2 * q ≤ ∑ π ∈ smallMonicPrimes F y, (polyNorm F π.1 : ℝ)⁻¹ := by
    rw [hsum_eq]
    have hdeg_ge : ∀ d ∈ Finset.Icc 1 y,
        ((d : ℝ))⁻¹ - q * r ^ d ≤ (Nat.card (P F d) : ℝ) / q ^ d := by
      intro d hd
      have hdpos : 0 < d := (Finset.mem_Icc.mp hd).1
      have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hdpos
      have hbd := (card_P_mul_deg_bounds (F := F) hq hdpos).2
      have hbdR : q ^ d ≤ (d : ℝ) * (Nat.card (P F d) : ℝ) + q ^ (d / 2 + 1) := by
        dsimp only [q]; exact_mod_cast hbd
      have hpow_le : q ^ (d / 2 + 1) / q ^ d ≤ q * r ^ d := by
        have h1 : q ^ (d / 2 + 1) / q ^ d = q * (q ^ (d / 2) / q ^ d) := by
          rw [pow_succ]; ring
        rw [h1]
        refine mul_le_mul_of_nonneg_left ?_ hqpos.le
        have hsqrt_sq : (Real.sqrt q) ^ 2 = q := Real.sq_sqrt hqpos.le
        have hqd : q ^ d = (Real.sqrt q) ^ (2 * d) := by rw [pow_mul, hsqrt_sq]
        have hqd2 : q ^ (d / 2) = (Real.sqrt q) ^ (2 * (d / 2)) := by rw [pow_mul, hsqrt_sq]
        rw [hqd, hqd2]
        have hexp : 2 * (d / 2) ≤ d := Nat.mul_div_le d 2
        have hnum : (Real.sqrt q) ^ (2 * (d / 2)) ≤ (Real.sqrt q) ^ d :=
          pow_le_pow_right₀ (by linarith) hexp
        have hden : (Real.sqrt q) ^ (2 * d) = (Real.sqrt q) ^ d * (Real.sqrt q) ^ d := by
          rw [← pow_add, two_mul]
        rw [hden, show r ^ d = ((Real.sqrt q) ^ d)⁻¹ by simp [r, inv_pow]]
        have hsp : 0 < (Real.sqrt q) ^ d := pow_pos (by linarith) d
        calc
          (Real.sqrt q) ^ (2 * (d / 2)) / ((Real.sqrt q) ^ d * (Real.sqrt q) ^ d)
            ≤ (Real.sqrt q) ^ d / ((Real.sqrt q) ^ d * (Real.sqrt q) ^ d) :=
              div_le_div_of_nonneg_right hnum (by positivity)
          _ = ((Real.sqrt q) ^ d)⁻¹ := by field_simp
      have hdiv := div_le_div_of_nonneg_right hbdR (by positivity : (0 : ℝ) ≤ (d : ℝ) * q ^ d)
      have hL : q ^ d / ((d : ℝ) * q ^ d) = ((d : ℝ))⁻¹ := by
        have hqn : q ^ d ≠ 0 := by positivity
        field_simp
      have hR : ((d : ℝ) * (Nat.card (P F d) : ℝ) + q ^ (d / 2 + 1)) / ((d : ℝ) * q ^ d) =
          (Nat.card (P F d) : ℝ) / q ^ d + (q ^ (d / 2 + 1) / q ^ d) / (d : ℝ) := by
        field_simp
      rw [hL, hR] at hdiv
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdpos
      have hdiv_d : (q ^ (d / 2 + 1) / q ^ d) / (d : ℝ) ≤ q ^ (d / 2 + 1) / q ^ d :=
        div_le_self (by positivity) hd1
      linarith
    calc
      Real.log ((y : ℝ) + 1) - 2 * q
        ≤ (∑ d ∈ Finset.Icc 1 y, ((d : ℝ))⁻¹) - q * (∑ d ∈ Finset.Icc 1 y, r ^ d) := by
          have h1 := harmonic_sum_ge_log_succ y
          have h2 : q * (∑ d ∈ Finset.Icc 1 y, r ^ d) ≤ 2 * q := by nlinarith
          linarith
      _ = ∑ d ∈ Finset.Icc 1 y, (((d : ℝ))⁻¹ - q * r ^ d) := by
          rw [Finset.sum_sub_distrib, Finset.mul_sum]
      _ ≤ ∑ d ∈ Finset.Icc 1 y, (Nat.card (P F d) : ℝ) / q ^ d :=
          Finset.sum_le_sum hdeg_ge
  calc
    (∏ π ∈ smallMonicPrimes F y, (1 - (polyNorm F π.1 : ℝ)⁻¹))
      ≤ Real.exp (-(∑ π ∈ smallMonicPrimes F y, (polyNorm F π.1 : ℝ)⁻¹)) := hprod_le
    _ ≤ Real.exp (-(Real.log ((y : ℝ) + 1) - 2 * q)) := Real.exp_le_exp.mpr (neg_le_neg hsum_ge)
    _ = Real.exp (2 * q) / ((y : ℝ) + 1) := by
        rw [show -(Real.log ((y : ℝ) + 1) - 2 * q) = 2 * q + -Real.log ((y : ℝ) + 1) by ring,
          Real.exp_add, Real.exp_neg, Real.exp_log (by positivity), div_eq_mul_inv]

/-- Uniform upper bound on the reciprocal-norm sum over `squarefreeRoughDivisors F (roughCutoff κ n) D`:
`∑_{E} q^{-deg E} ≤ 3 / κ` for `0 < κ < 1`, `n > 0`, `D ≤ n`. -/
theorem sum_squarefreeRoughDivisors_inv_le {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1)
    {n D : ℕ} (hn : 0 < n) (hDn : D ≤ n) :
    (∑ E ∈ squarefreeRoughDivisors F (roughCutoff κ n) D, ((Fintype.card F : ℝ) ^ E.natDegree)⁻¹) ≤
      3 / κ := by
  set y := roughCutoff κ n
  have hyn : y < n := roughCutoff_lt hn
  let q : ℝ := (Fintype.card F : ℝ)
  have hqpos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  let Pband : Finset F[X] := (Finset.Ioc y n).biUnion (primesAtDegree (F := F))
  have hsub : squarefreeRoughDivisors F y D ⊆ Pband.powerset.image factorProduct := by
    intro E hE
    obtain ⟨hEm, hEsq, hEd, hErough⟩ := mem_squarefreeRoughDivisors.mp hE
    refine Finset.mem_image.mpr ⟨AsymmetricRough.factorSet E, Finset.mem_powerset.mpr ?_, ?_⟩
    · intro p hp
      have hpf := (AsymmetricRough.mem_factorSet hEm.ne_zero).mp hp
      have hpgt : y < p.natDegree := hErough p hp
      have hple : p.natDegree ≤ n := (natDegree_le_of_dvd hpf.2.2 hEm.ne_zero).trans (hEd.trans hDn)
      exact Finset.mem_biUnion.mpr ⟨p.natDegree, Finset.mem_Ioc.mpr ⟨hpgt, hple⟩,
        mem_primesAtDegree_iff.mpr ⟨hpf.2.1, rfl, hpf.1⟩⟩
    · exact prod_factorSet_eq hEm hEsq
  have hsum_le_prod :
      (∑ E ∈ squarefreeRoughDivisors F y D, (q ^ E.natDegree)⁻¹) ≤
        ∏ p ∈ Pband, (1 + (q ^ p.natDegree)⁻¹) := by
    have hstep1 :
        (∑ E ∈ squarefreeRoughDivisors F y D, (q ^ E.natDegree)⁻¹) ≤
          ∑ E ∈ Pband.powerset.image factorProduct, (q ^ E.natDegree)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    have hstep2 :
        (∑ E ∈ Pband.powerset.image factorProduct, (q ^ E.natDegree)⁻¹) ≤
          ∑ S ∈ Pband.powerset, (q ^ (factorProduct S).natDegree)⁻¹ :=
      Finset.sum_image_le_of_nonneg fun _ _ => by positivity
    have hstep3 :
        (∑ S ∈ Pband.powerset, (q ^ (factorProduct S).natDegree)⁻¹) =
          ∑ S ∈ Pband.powerset, ∏ p ∈ S, (q ^ p.natDegree)⁻¹ := by
      refine Finset.sum_congr rfl fun S hS => ?_
      have hSm : ∀ p ∈ S, p.Monic := fun p hp => by
        obtain ⟨_, _, hpm⟩ := Finset.mem_biUnion.mp (Finset.mem_powerset.mp hS hp)
        exact (mem_primesAtDegree_iff.mp hpm).1
      rw [show (factorProduct S).natDegree = ∑ p ∈ S, p.natDegree from
        natDegree_prod_of_monic S id hSm, ← Finset.prod_pow_eq_pow_sum, Finset.prod_inv_distrib]
    have hstep4 :
        (∑ S ∈ Pband.powerset, ∏ p ∈ S, (q ^ p.natDegree)⁻¹) =
          ∏ p ∈ Pband, (1 + (q ^ p.natDegree)⁻¹) := by
      have hpa := (Finset.prod_add (fun p : F[X] => (q ^ p.natDegree)⁻¹) (fun _ => (1 : ℝ)) Pband).symm
      simp only [Finset.prod_const_one, mul_one] at hpa
      rw [hpa]
      exact Finset.prod_congr rfl fun _ _ => add_comm _ _
    exact (hstep1.trans hstep2).trans_eq (hstep3.trans hstep4)
  have hprod_le_exp :
      (∏ p ∈ Pband, (1 + (q ^ p.natDegree)⁻¹)) ≤ Real.exp (∑ p ∈ Pband, (q ^ p.natDegree)⁻¹) := by
    calc
      (∏ p ∈ Pband, (1 + (q ^ p.natDegree)⁻¹))
        ≤ ∏ p ∈ Pband, Real.exp ((q ^ p.natDegree)⁻¹) :=
          Finset.prod_le_prod₀ (fun _ _ => by positivity)
            (fun p _ => by linarith [Real.add_one_le_exp ((q ^ p.natDegree)⁻¹)])
      _ = Real.exp (∑ p ∈ Pband, (q ^ p.natDegree)⁻¹) := (Real.exp_sum _ _).symm
  have hPband_sum : (∑ p ∈ Pband, (q ^ p.natDegree)⁻¹) ≤ ∑ d ∈ Finset.Ioc y n, ((d : ℝ))⁻¹ := by
    dsimp only [Pband]
    rw [Finset.sum_biUnion]
    · refine Finset.sum_le_sum fun d hd => ?_
      have hdpos : 0 < d := by have := (Finset.mem_Ioc.mp hd).1; omega
      have hcongr : ∀ p ∈ primesAtDegree (F := F) d, (q ^ p.natDegree)⁻¹ = (q ^ d)⁻¹ := fun p hp => by
        rw [(mem_primesAtDegree_iff.mp hp).2.1]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, card_primesAtDegree_eq_card_P]
      have hN : (Nat.card (P F d) : ℝ) * (d : ℝ) ≤ q ^ d := by
        dsimp only [q]
        exact_mod_cast DswCubicOT.MinimalPrimeStrip.card_monic_primes_mul_degree_le (F := F) d hdpos
      have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hdpos
      rw [← div_eq_mul_inv, div_le_iff₀ (pow_pos hqpos d)]
      calc
        (Nat.card (P F d) : ℝ) ≤ q ^ d / (d : ℝ) := (le_div_iff₀ hdR).mpr hN
        _ = (d : ℝ)⁻¹ * q ^ d := by rw [div_eq_mul_inv, mul_comm]
    · intro d₁ _ d₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      exact hne ((mem_primesAtDegree_iff.mp hp₁).2.1.symm.trans (mem_primesAtDegree_iff.mp hp₂).2.1)
  have hhy : (n : ℝ) / ((y : ℝ) + 1) ≤ 1 / κ := by
    have hy_eq : y = Nat.floor (κ * (n : ℝ)) := roughCutoff_eq_floor hκ1 hn
    have hy1_gt : κ * (n : ℝ) < (y : ℝ) + 1 := by rw [hy_eq]; exact Nat.lt_floor_add_one _
    have hy1_pos : (0 : ℝ) < (y : ℝ) + 1 := by positivity
    rw [div_le_div_iff₀ hy1_pos hκ0]
    nlinarith
  calc
    (∑ E ∈ squarefreeRoughDivisors F y D, (q ^ E.natDegree)⁻¹)
      ≤ Real.exp (∑ p ∈ Pband, (q ^ p.natDegree)⁻¹) := hsum_le_prod.trans hprod_le_exp
    _ ≤ Real.exp (1 + Real.log ((n : ℝ) / ((y : ℝ) + 1))) :=
        Real.exp_le_exp.mpr (hPband_sum.trans (harmonic_tail_le_one_add_log hyn))
    _ = Real.exp 1 * ((n : ℝ) / ((y : ℝ) + 1)) := by
        rw [Real.exp_add, Real.exp_log (by positivity)]
    _ ≤ 3 * (1 / κ) := mul_le_mul Real.exp_one_lt_three.le hhy (by positivity) (by norm_num)
    _ = 3 / κ := by ring

/-- Exact comparison between `Nat.card (RayGroup Q 0)` and `q^{deg Q}` for `y`-rough `Q`:
`1 / φ(Q) = (1 / q^{deg Q}) * ∏_{π ∣ Q} (1 - |π|⁻¹)⁻¹`. -/
theorem card_rayGroup_zero_eq_mul_prod (Q : F[X]) (hQ : Q.Monic) :
    (Nat.card (RayGroup Q 0) : ℝ) =
      (Fintype.card F : ℝ) ^ Q.natDegree *
        ∏ P ∈ DswCubicOT.DiagonalPrimeSieveMass.labelledFactors Q hQ.ne_zero,
          (1 - DswCubicOT.OrthogonalPrimeSieve.reciprocalPrimeWeight P) := by
  have h1 := ray_card_mul_inverseUnitFactor hQ
  unfold DswCubicOT.DoubleEmptyScaledPrimeSieve.inverseUnitFactor at h1
  have hWpos : 0 < ∏ P ∈ DswCubicOT.DiagonalPrimeSieveMass.labelledFactors Q hQ.ne_zero,
      (1 - DswCubicOT.OrthogonalPrimeSieve.reciprocalPrimeWeight P) :=
    Finset.prod_pos fun P _ => sub_pos.mpr
      (DswCubicOT.DoubleEmptyScaledPrimeSieve.reciprocalPrimeWeight_lt_one P)
  have h1' : (Nat.card (RayGroup Q 0) : ℝ) *
      (∏ P ∈ DswCubicOT.DiagonalPrimeSieveMass.labelledFactors Q hQ.ne_zero,
        (1 - DswCubicOT.OrthogonalPrimeSieve.reciprocalPrimeWeight P))⁻¹ =
      (Fintype.card F : ℝ) ^ Q.natDegree := by
    simpa [one_div] using h1
  have hne : (∏ P ∈ DswCubicOT.DiagonalPrimeSieveMass.labelledFactors Q hQ.ne_zero,
      (1 - DswCubicOT.OrthogonalPrimeSieve.reciprocalPrimeWeight P)) ≠ 0 := hWpos.ne'
  calc
    (Nat.card (RayGroup Q 0) : ℝ)
      = ((Nat.card (RayGroup Q 0) : ℝ) *
          (∏ P ∈ DswCubicOT.DiagonalPrimeSieveMass.labelledFactors Q hQ.ne_zero,
            (1 - DswCubicOT.OrthogonalPrimeSieve.reciprocalPrimeWeight P))⁻¹) *
          (∏ P ∈ DswCubicOT.DiagonalPrimeSieveMass.labelledFactors Q hQ.ne_zero,
            (1 - DswCubicOT.OrthogonalPrimeSieve.reciprocalPrimeWeight P)) := by
          rw [mul_assoc, inv_mul_cancel₀ hne, mul_one]
    _ = _ := by rw [h1']

/-- Multiplicativity of `Nat.card (RayGroup (A * B) 0)` for coprime monic polynomials `A, B`. -/
theorem card_rayGroup_zero_mul {A B : F[X]} (hA : A.Monic) (hB : B.Monic) (hAB : IsCoprime A B) :
    (Nat.card (RayGroup (A * B) 0) : ℝ) =
      (Nat.card (RayGroup A 0) : ℝ) * (Nat.card (RayGroup B 0) : ℝ) := by
  rw [card_rayGroup_zero_eq_mul_prod (A * B) (hA.mul hB),
    card_rayGroup_zero_eq_mul_prod A hA,
    card_rayGroup_zero_eq_mul_prod B hB,
    hA.natDegree_mul hB, pow_add]
  have hdisj : Disjoint (DswCubicOT.DiagonalPrimeSieveMass.labelledFactors A hA.ne_zero)
      (DswCubicOT.DiagonalPrimeSieveMass.labelledFactors B hB.ne_zero) := by
    rw [Finset.disjoint_left]
    intro P hPA hPB
    have hdA := ((Polynomial.mem_normalizedFactors_iff hA.ne_zero).mp
      ((DswCubicOT.DiagonalPrimeSieveMass.mem_labelledFactors hA.ne_zero P).mp hPA)).2.2
    have hdB := ((Polynomial.mem_normalizedFactors_iff hB.ne_zero).mp
      ((DswCubicOT.DiagonalPrimeSieveMass.mem_labelledFactors hB.ne_zero P).mp hPB)).2.2
    obtain ⟨u, v, huv⟩ := hAB
    have hd1 : P.1 ∣ 1 := huv ▸ dvd_add (dvd_mul_of_dvd_right hdA u) (dvd_mul_of_dvd_right hdB v)
    exact P.2.2.not_isUnit (isUnit_of_dvd_one hd1)
  have hunion : DswCubicOT.DiagonalPrimeSieveMass.labelledFactors (A * B) (hA.mul hB).ne_zero =
      DswCubicOT.DiagonalPrimeSieveMass.labelledFactors A hA.ne_zero ∪
      DswCubicOT.DiagonalPrimeSieveMass.labelledFactors B hB.ne_zero := by
    ext P
    simp only [DswCubicOT.DiagonalPrimeSieveMass.mem_labelledFactors, Finset.mem_union,
      Polynomial.mem_normalizedFactors_iff (hA.mul hB).ne_zero,
      Polynomial.mem_normalizedFactors_iff hA.ne_zero,
      Polynomial.mem_normalizedFactors_iff hB.ne_zero]
    constructor
    · rintro ⟨hi, hm, hABd⟩
      rcases hi.prime.dvd_mul.mp hABd with h1 | h2
      · exact Or.inl ⟨hi, hm, h1⟩
      · exact Or.inr ⟨hi, hm, h2⟩
    · rintro (⟨hi, hm, h1⟩ | ⟨hi, hm, h2⟩)
      · exact ⟨hi, hm, dvd_mul_of_dvd_left h1 B⟩
      · exact ⟨hi, hm, dvd_mul_of_dvd_right h2 A⟩
  rw [hunion, Finset.prod_union hdisj]
  ring

/-- Exact Euler-totient value on a single monic prime `π`: `Nat.card (RayGroup π 0) = q^{deg π} - 1`. -/
theorem card_rayGroup_zero_prime {π : F[X]} (hπm : π.Monic) (hπi : Irreducible π) :
    (Nat.card (RayGroup π 0) : ℝ) = (Fintype.card F : ℝ) ^ π.natDegree - 1 := by
  rw [card_rayGroup_zero_eq_mul_prod π hπm]
  have hfac : DswCubicOT.DiagonalPrimeSieveMass.labelledFactors π hπm.ne_zero = {⟨π, hπm, hπi⟩} := by
    ext P
    rw [DswCubicOT.DiagonalPrimeSieveMass.mem_labelledFactors hπm.ne_zero P,
      Finset.mem_singleton, normalizedFactors_irreducible hπi, hπm.normalize_eq_self,
      Multiset.mem_singleton]
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  rw [hfac, Finset.prod_singleton]
  unfold DswCubicOT.OrthogonalPrimeSieve.reciprocalPrimeWeight
  have hqpos : (0 : ℝ) < (Fintype.card F : ℝ) ^ π.natDegree := by positivity
  field_simp

/-- Uniform singular-series truncation ratio bound: for `q ≥ 3`, `0 < κ < 1`, `n > 0`,
`h ∈ admissibleShift F n slope`, `y = roughCutoff κ n`, if `(16 + 2 / κ) / q^(y + 1) ≤ 1`,
then `|(∏_{π ≤ y} singularLocalFactor F h π) / singularSeries F h - 1| ≤ 2 * (16 + 2 / κ) / q^(y + 1)`. -/
theorem singularSeries_trunc_ratio_sub_one_le (hq : 3 ≤ Fintype.card F)
    {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) {n : ℕ} (hn : 0 < n)
    {slope : Fˣ} {h : F[X]} (hh : h ∈ admissibleShift F n slope)
    (hsmall : (16 + 2 / κ) / (Fintype.card F : ℝ) ^ (roughCutoff κ n + 1) ≤ 1) :
    |(∏ π ∈ smallMonicPrimes F (roughCutoff κ n), singularLocalFactor F h π) /
        singularSeries F h - 1| ≤
      2 * (16 + 2 / κ) / (Fintype.card F : ℝ) ^ (roughCutoff κ n + 1) := by
  set y := roughCutoff κ n
  let q : ℝ := (Fintype.card F : ℝ)
  have hq2 : 2 < Fintype.card F := by omega
  have hq3 : (3 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast hq
  have hqpos : 0 < q := by linarith
  have hSh_pos : 0 < singularSeries F h := singularSeries_pos F hq2 hh.1
  have hsum_log : Summable (fun π : MonicPrime F => Real.log (singularLocalFactor F h π)) := by
    simpa only [add_sub_cancel] using
      Real.summable_log_one_add_of_summable (summable_singular_local_sub_one F hh.1)
  have htprod : singularSeries F h = Real.exp (∑' π : MonicPrime F, Real.log (singularLocalFactor F h π)) := by
    unfold singularSeries
    exact (Real.rexp_tsum_eq_tprod (singularLocalFactor_pos F hq2 h) hsum_log).symm
  have hfin : (∏ π ∈ smallMonicPrimes F y, singularLocalFactor F h π) =
      Real.exp (∑ π ∈ smallMonicPrimes F y, Real.log (singularLocalFactor F h π)) := by
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun π _ =>
      (Real.exp_log (singularLocalFactor_pos F hq2 h π)).symm
  let L : ℝ := ∑ π ∈ smallMonicPrimes F y, Real.log (singularLocalFactor F h π)
  let T : ℝ := ∑' π : MonicPrime F, Real.log (singularLocalFactor F h π)
  have hratio : (∏ π ∈ smallMonicPrimes F y, singularLocalFactor F h π) / singularSeries F h =
      Real.exp (L - T) := by
    rw [hfin, htprod, ← Real.exp_sub]
  -- Bound `|T - L| = |∑'_{π ∉ smallMonicPrimes F y} log(singularLocalFactor F h π)|`.
  have htail_eq : T - L = ∑' π : MonicPrime F,
      if π ∈ smallMonicPrimes F y then 0 else Real.log (singularLocalFactor F h π) := by
    have hsplit := hsum_log.sum_add_tsum_compl (s := smallMonicPrimes F y)
    have h1 : (∑' π : MonicPrime F, if π ∈ smallMonicPrimes F y then 0
        else Real.log (singularLocalFactor F h π)) =
        ∑' π : ↥((smallMonicPrimes F y : Set (MonicPrime F))ᶜ),
          Real.log (singularLocalFactor F h π.1) := by
      rw [tsum_subtype ((smallMonicPrimes F y : Set (MonicPrime F))ᶜ)
        (fun π => Real.log (singularLocalFactor F h π))]
      congr 1; ext π
      simp only [Set.indicator, Set.mem_compl_iff, Finset.mem_coe]
      by_cases hπ : π ∈ smallMonicPrimes F y <;> simp [hπ]
    rw [h1]
    linarith
  -- Split tail into `π ∣ h` (`≤ (2/κ) / q^(y+1)`) and `π ∤ h` (`≤ 16 / q^(y+1)`).
  have hlog_dvd : ∀ π : MonicPrime F, y < π.1.natDegree → π.1 ∣ h →
      |Real.log (singularLocalFactor F h π)| ≤ 2 / q ^ (y + 1) := by
    intro π hgt hdvd
    rw [singularLocalFactor, ite_eq_left hdvd, Real.log_inv, abs_neg]
    have hqd : 3 ≤ q ^ π.1.natDegree := by
      calc (3 : ℝ) ≤ q := hq3
        _ = q ^ 1 := (pow_one q).symm
        _ ≤ q ^ π.1.natDegree := pow_le_pow_right₀ (by linarith) π.2.2.natDegree_pos
    have hN : (polyNorm F π.1 : ℝ) = q ^ π.1.natDegree := by
      rw [polyNorm, ite_eq_right π.2.1.ne_zero, Nat.cast_pow]
    rw [hN]
    have h1m : 0 < 1 - (q ^ π.1.natDegree)⁻¹ := by
      have : (q ^ π.1.natDegree)⁻¹ ≤ 1 / 3 := by
        rw [inv_eq_one_div]; exact div_le_div_of_nonneg_left zero_le_one (by norm_num) hqd
      linarith
    have hle0 : Real.log (1 - (q ^ π.1.natDegree)⁻¹) ≤ 0 :=
      Real.log_nonpos h1m.le (by linarith [inv_nonneg.mpr (by linarith : 0 ≤ q ^ π.1.natDegree)])
    rw [abs_of_nonpos hle0]
    have hlow := Real.one_sub_inv_le_log_of_pos h1m
    have hbound : (1 - (q ^ π.1.natDegree)⁻¹)⁻¹ - 1 ≤ 2 * (q ^ π.1.natDegree)⁻¹ := by
      have hne : q ^ π.1.natDegree ≠ 0 := by linarith
      have hne2 : 1 - (q ^ π.1.natDegree)⁻¹ ≠ 0 := h1m.ne'
      have hqd1 : q ^ π.1.natDegree - 1 ≠ 0 := by linarith
      have hEq : (1 - (q ^ π.1.natDegree)⁻¹)⁻¹ - 1 = (q ^ π.1.natDegree - 1)⁻¹ := by
        field_simp; ring
      rw [hEq]
      have : (q ^ π.1.natDegree - 1)⁻¹ ≤ 2 * (q ^ π.1.natDegree)⁻¹ := by
        rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ (by linarith) (by linarith)]
        linarith
      exact this
    have hpow : (q ^ π.1.natDegree)⁻¹ ≤ (q ^ (y + 1))⁻¹ :=
      inv_anti₀ (pow_pos hqpos _) (pow_le_pow_right₀ (by linarith) hgt)
    rw [div_eq_mul_inv]
    linarith
  have hlog_ndvd : ∀ π : MonicPrime F, y < π.1.natDegree → ¬ π.1 ∣ h →
      |Real.log (singularLocalFactor F h π)| ≤ 8 * (q ^ (2 * π.1.natDegree))⁻¹ := by
    intro π hgt hndvd
    rw [singularLocalFactor, ite_eq_right hndvd]
    have hN : (polyNorm F π.1 : ℝ) = q ^ π.1.natDegree := by
      rw [polyNorm, ite_eq_right π.2.1.ne_zero, Nat.cast_pow]
    rw [hN]
    have hqd : 3 ≤ q ^ π.1.natDegree := by
      calc (3 : ℝ) ≤ q := hq3
        _ = q ^ 1 := (pow_one q).symm
        _ ≤ q ^ π.1.natDegree := pow_le_pow_right₀ (by linarith) π.2.2.natDegree_pos
    let u : ℝ := ((q ^ π.1.natDegree - 1)⁻¹) ^ 2
    have hu0 : 0 ≤ u := sq_nonneg _
    have hu_le : u ≤ 1 / 4 := by
      have h1 : (q ^ π.1.natDegree - 1)⁻¹ ≤ 1 / 2 := by
        rw [inv_eq_one_div]; exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
      have h2 := pow_le_pow_left₀ (inv_nonneg.mpr (by linarith)) h1 2
      norm_num at h2; dsimp only [u]; rw [inv_pow]; exact h2
    have h1mu : 0 < 1 - u := by linarith
    rw [abs_of_nonpos (Real.log_nonpos h1mu.le (by linarith))]
    have hlow := Real.one_sub_inv_le_log_of_pos h1mu
    have hb1 : (1 - u)⁻¹ - 1 ≤ 2 * u := by
      have hEq : (1 - u)⁻¹ - 1 = u / (1 - u) := by field_simp; ring
      rw [hEq, div_le_iff₀ h1mu]
      nlinarith
    have hb2 : u ≤ 4 * (q ^ (2 * π.1.natDegree))⁻¹ := by
      have h1 : (q ^ π.1.natDegree - 1)⁻¹ ≤ 2 * (q ^ π.1.natDegree)⁻¹ := by
        rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ (by linarith) (by linarith)]
        linarith
      have h2 := pow_le_pow_left₀ (inv_nonneg.mpr (by linarith)) h1 2
      have h3 : (2 * (q ^ π.1.natDegree)⁻¹) ^ 2 = 4 * (q ^ (2 * π.1.natDegree))⁻¹ := by
        rw [mul_pow, inv_pow, ← pow_mul, mul_comm π.1.natDegree 2]; norm_num
      linarith
    linarith
  -- Construct dominating summable bound `g1 + g2` on `MonicPrime F`.
  let Hbig : Finset (MonicPrime F) :=
    (DswCubicOT.DiagonalPrimeSieveMass.labelledFactors h hh.1).filter fun π => y < π.1.natDegree
  have hHbig_card : (Hbig.card : ℝ) ≤ 1 / κ := by
    have hmul : Hbig.card * (y + 1) ≤ n := by
      have hprod_dvd : (∏ π ∈ Hbig, π.1) ∣ h := by
        refine Finset.prod_dvd_of_coprime ?_ ?_
        · intro π _ ρ _ hne
          exact DswCubicOT.GlobalDerivativeJets.isCoprime_of_distinct_monic_irreducibles
            π.2.1 π.2.2 ρ.2.1 ρ.2.2 (fun hEq => hne (Subtype.ext hEq))
        · intro π hπ
          exact ((Polynomial.mem_normalizedFactors_iff hh.1).mp
            ((DswCubicOT.DiagonalPrimeSieveMass.mem_labelledFactors hh.1 π).mp
              (Finset.mem_filter.mp hπ).1)).2.2
      have hdeg_le : (∑ π ∈ Hbig, π.1.natDegree) ≤ n := by
        rw [← natDegree_prod_of_monic Hbig (fun π => π.1) (fun π _ => π.2.1)]
        exact (natDegree_le_of_dvd hprod_dvd hh.1).trans (natDegree_le_of_admissibleShift hh)
      calc
        Hbig.card * (y + 1) = ∑ _π ∈ Hbig, (y + 1) := by simp
        _ ≤ ∑ π ∈ Hbig, π.1.natDegree := Finset.sum_le_sum fun π hπ => (Finset.mem_filter.mp hπ).2
        _ ≤ n := hdeg_le
    have hy_eq : y = Nat.floor (κ * (n : ℝ)) := roughCutoff_eq_floor hκ1 hn
    have hlt : κ * (n : ℝ) < (y : ℝ) + 1 := by rw [hy_eq]; exact Nat.lt_floor_add_one _
    have hmulR : (Hbig.card : ℝ) * ((y : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast hmul
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [le_div_iff₀ hκ0]
    have h1 : (Hbig.card : ℝ) * (κ * (n : ℝ)) ≤ (n : ℝ) :=
      (mul_le_mul_of_nonneg_left hlt.le (Nat.cast_nonneg _)).trans hmulR
    nlinarith
  let g1 (π : MonicPrime F) : ℝ := if π ∈ Hbig then 2 / q ^ (y + 1) else 0
  let g2 (π : MonicPrime F) : ℝ :=
    if y < π.1.natDegree then 8 * (q ^ (2 * π.1.natDegree))⁻¹ else 0
  have hg1_sum : HasSum g1 ((Hbig.card : ℝ) * (2 / q ^ (y + 1))) := by
    have h1 : HasSum g1 (∑ π ∈ Hbig, g1 π) :=
      hasSum_sum_of_ne_finset_zero fun π hπ => by dsimp only [g1]; rw [ite_eq_right hπ]
    have h2 : (∑ π ∈ Hbig, g1 π) = (Hbig.card : ℝ) * (2 / q ^ (y + 1)) := by
      have hc : ∀ π ∈ Hbig, g1 π = 2 / q ^ (y + 1) := fun π hπ => by
        dsimp only [g1]; rw [ite_eq_left hπ]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
    rwa [h2] at h1
  have hg2_fin_le : ∀ s : Finset (MonicPrime F), ∑ π ∈ s, g2 π ≤ 16 / q ^ (y + 1) := by
    intro s
    let D := s.sup (fun π => π.1.natDegree)
    let U : Finset (MonicPrime F) :=
      ((Finset.Ioc y D).biUnion (primesAtDegree (F := F))).attach.image fun p =>
        let h := mem_primesAtDegree_iff.mp (Finset.mem_biUnion.mp p.2).choose_spec.2
        ⟨p.1, h.1, h.2.2⟩
    have hs_sub : (s.filter fun π => y < π.1.natDegree) ⊆ U := by
      intro π hπ
      obtain ⟨hπs, hπgt⟩ := Finset.mem_filter.mp hπ
      have hle : π.1.natDegree ≤ D := Finset.le_sup (f := fun π : MonicPrime F => π.1.natDegree) hπs
      have hmem : π.1 ∈ (Finset.Ioc y D).biUnion (primesAtDegree (F := F)) :=
        Finset.mem_biUnion.mpr ⟨π.1.natDegree, Finset.mem_Ioc.mpr ⟨hπgt, hle⟩,
          mem_primesAtDegree_iff.mpr ⟨π.2.1, rfl, π.2.2⟩⟩
      exact Finset.mem_image.mpr ⟨⟨π.1, hmem⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩
    have hsum_eq : (∑ π ∈ s, g2 π) = ∑ π ∈ s.filter (fun π => y < π.1.natDegree),
        8 * (q ^ (2 * π.1.natDegree))⁻¹ := by
      rw [Finset.sum_filter]
    rw [hsum_eq]
    calc
      (∑ π ∈ s.filter (fun π => y < π.1.natDegree), 8 * (q ^ (2 * π.1.natDegree))⁻¹)
        ≤ ∑ π ∈ U, 8 * (q ^ (2 * π.1.natDegree))⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hs_sub fun _ _ _ => by positivity
      _ = ∑ p ∈ (Finset.Ioc y D).biUnion (primesAtDegree (F := F)), 8 * (q ^ (2 * p.natDegree))⁻¹ := by
          dsimp only [U]
          rw [Finset.sum_image (by
            intro a _ b _ h
            exact Subtype.ext (congrArg (fun π : MonicPrime F => π.1) h))]
          exact Finset.sum_attach ((Finset.Ioc y D).biUnion (primesAtDegree (F := F)))
            (fun p => 8 * (q ^ (2 * p.natDegree))⁻¹)
      _ = ∑ d ∈ Finset.Ioc y D, ∑ p ∈ primesAtDegree (F := F) d, 8 * (q ^ (2 * p.natDegree))⁻¹ := by
          rw [Finset.sum_biUnion]
          intro d₁ _ d₂ _ hne
          change Disjoint _ _; rw [Finset.disjoint_left]
          intro p hp₁ hp₂
          exact hne ((mem_primesAtDegree_iff.mp hp₁).2.1.symm.trans (mem_primesAtDegree_iff.mp hp₂).2.1)
      _ ≤ ∑ d ∈ Finset.Ioc y D, 8 * (q ^ d)⁻¹ := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hdpos : 0 < d := by have := (Finset.mem_Ioc.mp hd).1; omega
          have hcongr : ∀ p ∈ primesAtDegree (F := F) d,
              8 * (q ^ (2 * p.natDegree))⁻¹ = 8 * (q ^ (2 * d))⁻¹ := fun p hp => by
            rw [(mem_primesAtDegree_iff.mp hp).2.1]
          rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, card_primesAtDegree_eq_card_P]
          have hN : (Nat.card (P F d) : ℝ) ≤ q ^ d := by
            have h1 := DswCubicOT.MinimalPrimeStrip.card_monic_primes_mul_degree_le (F := F) d hdpos
            have h2 : Nat.card (P F d) ≤ Fintype.card F ^ d :=
              (Nat.le_mul_of_pos_right _ hdpos).trans h1
            dsimp only [q]; exact_mod_cast h2
          calc
            (Nat.card (P F d) : ℝ) * (8 * (q ^ (2 * d))⁻¹)
              ≤ q ^ d * (8 * (q ^ (2 * d))⁻¹) := mul_le_mul_of_nonneg_right hN (by positivity)
            _ = 8 * (q ^ d)⁻¹ := by
                rw [two_mul, pow_add]; field_simp
      _ ≤ 16 / q ^ (y + 1) := by
          have hgeom : (∑ d ∈ Finset.Ioc y D, (q ^ d)⁻¹) ≤ 2 / q ^ (y + 1) := by
            have hshift : (∑ d ∈ Finset.Ioc y D, (q ^ d)⁻¹) ≤
                (q ^ (y + 1))⁻¹ * ∑ k ∈ Finset.range (D + 1), (q⁻¹) ^ k := by
              rw [Finset.mul_sum]
              have hsub : Finset.Ioc y D ⊆ (Finset.range (D + 1)).image (fun k => k + (y + 1)) := by
                intro d hd
                obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hd
                exact Finset.mem_image.mpr ⟨d - (y + 1), Finset.mem_range.mpr (by omega), by omega⟩
              calc
                (∑ d ∈ Finset.Ioc y D, (q ^ d)⁻¹)
                  ≤ ∑ d ∈ (Finset.range (D + 1)).image (fun k => k + (y + 1)), (q ^ d)⁻¹ :=
                    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
                _ = ∑ k ∈ Finset.range (D + 1), (q ^ (k + (y + 1)))⁻¹ := by
                    rw [Finset.sum_image (fun _ _ _ _ h => by omega)]
                _ = ∑ k ∈ Finset.range (D + 1), (q ^ (y + 1))⁻¹ * (q⁻¹) ^ k := by
                    refine Finset.sum_congr rfl fun k _ => ?_
                    rw [pow_add, mul_inv, inv_pow, mul_comm]
            have hsum_le : (∑ k ∈ Finset.range (D + 1), (q⁻¹) ^ k) ≤ 2 := by
              rw [geom_sum_eq (by exact (inv_lt_one_of_one_lt₀ (by linarith)).ne)]
              have hden : 0 < 1 - q⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith))
              have hEq : ((q⁻¹) ^ (D + 1) - 1) / (q⁻¹ - 1) = (1 - (q⁻¹) ^ (D + 1)) / (1 - q⁻¹) := by
                rw [← neg_div_neg_eq]
                congr 1 <;> ring
              rw [hEq, div_le_iff₀ hden]
              have hqinv : q⁻¹ ≤ 1 / 3 := by
                rw [inv_eq_one_div]; exact div_le_div_of_nonneg_left zero_le_one (by norm_num) hq3
              linarith [pow_nonneg (inv_nonneg.mpr hqpos.le) (D + 1)]
            rw [div_eq_mul_inv, mul_comm]
            exact hshift.trans (mul_le_mul_of_nonneg_left hsum_le (by positivity))
          rw [← Finset.mul_sum]
          calc
            8 * ∑ d ∈ Finset.Ioc y D, (q ^ d)⁻¹
              ≤ 8 * (2 / q ^ (y + 1)) := mul_le_mul_of_nonneg_left hgeom (by norm_num)
            _ = 16 / q ^ (y + 1) := by ring
  have hg2_summable : Summable g2 :=
    summable_of_sum_le (fun π => by dsimp only [g2]; split_ifs <;> positivity) hg2_fin_le
  have hg2_tsum_le : ∑' π : MonicPrime F, g2 π ≤ 16 / q ^ (y + 1) :=
    hg2_summable.tsum_le_of_sum_le hg2_fin_le
  have hTL_le : |T - L| ≤ (16 + 2 / κ) / q ^ (y + 1) := by
    rw [htail_eq]
    have hpt : ∀ π : MonicPrime F,
        ‖if π ∈ smallMonicPrimes F y then (0 : ℝ) else Real.log (singularLocalFactor F h π)‖ ≤
          g1 π + g2 π := by
      intro π
      rw [Real.norm_eq_abs]
      by_cases hmem : π ∈ smallMonicPrimes F y
      · rw [ite_eq_left hmem, abs_zero]
        exact add_nonneg (by dsimp only [g1]; split_ifs <;> positivity)
          (by dsimp only [g2]; split_ifs <;> positivity)
      · rw [ite_eq_right hmem]
        have hgt : y < π.1.natDegree := by
          by_contra hle
          apply hmem
          unfold smallMonicPrimes
          exact Finset.mem_image.mpr ⟨⟨π.1, mem_smallPrimes.mpr ⟨π.2.1, π.2.2, by omega⟩⟩,
            Finset.mem_attach _ _, Subtype.ext rfl⟩
        by_cases hdvd : π.1 ∣ h
        · have hπH : π ∈ Hbig := Finset.mem_filter.mpr
            ⟨(DswCubicOT.DiagonalPrimeSieveMass.mem_labelledFactors hh.1 π).mpr
              ((Polynomial.mem_normalizedFactors_iff hh.1).mpr ⟨π.2.2, π.2.1, hdvd⟩), hgt⟩
          have h1 := hlog_dvd π hgt hdvd
          have h2 : 0 ≤ g2 π := by dsimp only [g2]; rw [ite_eq_left hgt]; positivity
          dsimp only [g1]; rw [ite_eq_left hπH]; linarith
        · have h1 := hlog_ndvd π hgt hdvd
          have h2 : 0 ≤ g1 π := by dsimp only [g1]; split_ifs <;> positivity
          dsimp only [g2]; rw [ite_eq_left hgt]; linarith
    have hdom_sum : Summable (fun π => g1 π + g2 π) := hg1_sum.summable.add hg2_summable
    have hf_sum : Summable (fun π : MonicPrime F =>
        if π ∈ smallMonicPrimes F y then (0 : ℝ) else Real.log (singularLocalFactor F h π)) :=
      hdom_sum.of_norm_bounded hpt
    have habs : |∑' π : MonicPrime F, if π ∈ smallMonicPrimes F y then (0 : ℝ)
        else Real.log (singularLocalFactor F h π)| ≤ ∑' π : MonicPrime F, (g1 π + g2 π) := by
      calc
        |∑' π, if π ∈ smallMonicPrimes F y then (0 : ℝ) else Real.log (singularLocalFactor F h π)|
          = ‖∑' π, if π ∈ smallMonicPrimes F y then (0 : ℝ) else Real.log (singularLocalFactor F h π)‖ :=
            (Real.norm_eq_abs _).symm
        _ ≤ ∑' π, ‖if π ∈ smallMonicPrimes F y then (0 : ℝ) else Real.log (singularLocalFactor F h π)‖ :=
            norm_tsum_le_tsum_norm hf_sum.norm
        _ ≤ ∑' π, (g1 π + g2 π) := hf_sum.norm.tsum_le_tsum hpt hdom_sum
    have hsum_val : ∑' π : MonicPrime F, (g1 π + g2 π) ≤ (16 + 2 / κ) / q ^ (y + 1) := by
      rw [hg1_sum.summable.tsum_add hg2_summable, hg1_sum.tsum_eq]
      have h1 : (Hbig.card : ℝ) * (2 / q ^ (y + 1)) ≤ (2 / κ) / q ^ (y + 1) := by
        calc
          (Hbig.card : ℝ) * (2 / q ^ (y + 1))
            ≤ (1 / κ) * (2 / q ^ (y + 1)) := mul_le_mul_of_nonneg_right hHbig_card (by positivity)
          _ = (2 / κ) / q ^ (y + 1) := by ring
      have h2 := hg2_tsum_le
      have hadd : (2 / κ) / q ^ (y + 1) + 16 / q ^ (y + 1) = (16 + 2 / κ) / q ^ (y + 1) := by ring
      linarith
    exact habs.trans hsum_val
  -- Convert `|L - T| ≤ x ≤ 1` to `|exp(L - T) - 1| ≤ 2 * x`.
  rw [hratio]
  have hLT : |L - T| ≤ (16 + 2 / κ) / q ^ (y + 1) := by rw [abs_sub_comm]; exact hTL_le
  have hLT1 : |L - T| ≤ 1 := hLT.trans hsmall
  have hexp_bound : |Real.exp (L - T) - 1| ≤ 2 * |L - T| := by
    have h := Real.abs_exp_sub_one_le hLT1
    exact h
  calc
    |Real.exp (L - T) - 1| ≤ 2 * |L - T| := hexp_bound
    _ ≤ 2 * ((16 + 2 / κ) / q ^ (y + 1)) := by linarith
    _ = 2 * (16 + 2 / κ) / (Fintype.card F : ℝ) ^ (y + 1) := by dsimp only [q]; ring

end ElementaryPrimeAndSingularBounds

end

end DswCubicOT.Char3UnsignedClosure
