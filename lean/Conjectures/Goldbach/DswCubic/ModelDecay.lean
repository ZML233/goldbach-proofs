import Conjectures.Goldbach.DswCubic.Char3UnsignedClosure05
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

open scoped BigOperators Classical Polynomial
open Polynomial Finset Filter UniqueFactorizationMonoid
open DswCubicOT DswCubicOT.AsymmetricRough DswCubicOT.Mark
open DswCubicOT.Char3ClosureAssembly DswCubicOT.RoughDiscrepancy
open DswCubicOT.Char3ConcreteUnsigned DswCubicOT.Char3UnsignedClosure
open DswCubicOT.ExactIdentities

namespace Conjectures.Goldbach.DswCubic.ModelDecay

noncomputable section

/-! ## Section 1: Signed Rough Mass, Smooth Dickman Mass & Arbitrary-Order `κ^L` Decay -/

def signedRoughMass (k y : ℕ) : ℝ :=
  ∑ m ∈ roughPartitions k y, (-1 : ℝ) ^ m.parts.card * partitionWeight m.parts

theorem signedRoughMass_zero (y : ℕ) : signedRoughMass 0 y = 1 := by
  unfold signedRoughMass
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
  simp [partitionWeight_zero]

theorem signedRoughMass_eq_zero_of_pos_le {k y : ℕ} (hk0 : 0 < k) (hky : k ≤ y) :
    signedRoughMass k y = 0 := by
  unfold signedRoughMass
  refine Finset.sum_eq_zero fun m hm => ?_
  exfalso
  have hne : m.parts ≠ 0 := fun h0 => by
    have := m.parts_sum
    rw [h0, Multiset.sum_zero] at this
    omega
  obtain ⟨j, hj⟩ := Multiset.exists_mem_of_ne_zero hne
  have hgt : y < j := mem_roughPartitions.mp hm j hj
  have hle : j ≤ k := (Multiset.le_sum_of_mem hj).trans_eq m.parts_sum
  omega

theorem mul_signedRoughMass_eq_neg_sum {k y : ℕ} (hyk : y < k) :
    (k : ℝ) * signedRoughMass k y = - ∑ d ∈ range (k - y), signedRoughMass d y := by
  unfold signedRoughMass
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  have hLHS :
      (∑ m ∈ roughPartitions k y, (k : ℝ) * ((-1 : ℝ) ^ m.parts.card * partitionWeight m.parts)) =
        ∑ m ∈ roughPartitions k y,
          ∑ j ∈ m.parts.toFinset,
            -((-1 : ℝ) ^ (m.parts.erase j).card * partitionWeight (m.parts.erase j)) := by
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
    have hcard : m.parts.card = (m.parts.erase j).card + 1 := by
      have h := congrArg Multiset.card (Multiset.cons_erase hj')
      rw [Multiset.card_cons] at h
      exact h.symm
    have herase := mul_partitionWeight_eq_erase hj' (m.parts_pos hj')
    rw [hcard, pow_succ]
    calc
      (j : ℝ) * (m.parts.count j : ℝ) * ((-1 : ℝ) ^ (m.parts.erase j).card * (-1) * partitionWeight m.parts)
        = -((-1 : ℝ) ^ (m.parts.erase j).card * ((j : ℝ) * (m.parts.count j : ℝ) * partitionWeight m.parts)) := by ring
      _ = -((-1 : ℝ) ^ (m.parts.erase j).card * partitionWeight (m.parts.erase j)) := by rw [herase]
  rw [hLHS]
  let S₁ : Finset (Σ _ : Nat.Partition k, ℕ) :=
    (roughPartitions k y).sigma (fun m => m.parts.toFinset)
  let S₂ : Finset (Σ d : ℕ, Nat.Partition d) :=
    (range (k - y)).sigma (fun d => roughPartitions d y)
  have h1 : (∑ m ∈ roughPartitions k y,
        ∑ j ∈ m.parts.toFinset, -((-1 : ℝ) ^ (m.parts.erase j).card * partitionWeight (m.parts.erase j))) =
      ∑ z ∈ S₁, -((-1 : ℝ) ^ (z.1.parts.erase z.2).card * partitionWeight (z.1.parts.erase z.2)) := by
    rw [Finset.sum_sigma]
  have h2 : (∑ d ∈ range (k - y), - ∑ m ∈ roughPartitions d y, (-1 : ℝ) ^ m.parts.card * partitionWeight m.parts) =
      ∑ z ∈ S₂, -((-1 : ℝ) ^ z.2.parts.card * partitionWeight z.2.parts) := by
    simp_rw [← Finset.sum_neg_distrib]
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

/-- Discrete Dickman `y`-smooth mass `b_m`: satisfies `b_0 = 1`, `b_m = 1` for `m ≤ y`, and
`m * b_m = ∑_{j=1}^y b_{m-j}` for `m > y`. -/
def smoothMass (y : ℕ) : ℕ → ℝ
  | 0 => 1
  | m + 1 =>
    (∑ j ∈ (Finset.Icc 1 (min (m + 1) y)).attach, smoothMass y (m + 1 - j.1)) / ((m + 1 : ℕ) : ℝ)
termination_by m => m
decreasing_by
  have hj := (Finset.mem_Icc.mp j.2).1
  omega

theorem smoothMass_zero (y : ℕ) : smoothMass y 0 = 1 := by
  rw [smoothMass]

theorem mul_smoothMass_succ (y m : ℕ) :
    ((m + 1 : ℕ) : ℝ) * smoothMass y (m + 1) =
      ∑ j ∈ Finset.Icc 1 (min (m + 1) y), smoothMass y (m + 1 - j) := by
  rw [smoothMass]
  have hne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  rw [mul_div_cancel₀ _ hne]
  exact Finset.sum_attach (Finset.Icc 1 (min (m + 1) y)) (fun j => smoothMass y (m + 1 - j))

theorem smoothMass_nonneg (y : ℕ) : ∀ m : ℕ, 0 ≤ smoothMass y m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    cases m with
    | zero => rw [smoothMass_zero]; norm_num
    | succ k =>
      have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
      have hsum : 0 ≤ ∑ j ∈ Finset.Icc 1 (min (k + 1) y), smoothMass y (k + 1 - j) :=
        Finset.sum_nonneg fun j hj => ih (k + 1 - j) (by have := (Finset.mem_Icc.mp hj).1; omega)
      have hmul := mul_smoothMass_succ y k
      nlinarith

theorem smoothMass_eq_one_of_le (y : ℕ) : ∀ m : ℕ, m ≤ y → smoothMass y m = 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    cases m with
    | zero => exact smoothMass_zero y
    | succ k =>
      have hmul := mul_smoothMass_succ y k
      rw [min_eq_left hm] at hmul
      have hsum : (∑ j ∈ Finset.Icc 1 (k + 1), smoothMass y (k + 1 - j)) = ((k + 1 : ℕ) : ℝ) := by
        have h1 : ∀ j ∈ Finset.Icc 1 (k + 1), smoothMass y (k + 1 - j) = 1 := fun j hj => by
          have hj1 := (Finset.mem_Icc.mp hj).1
          exact ih (k + 1 - j) (by omega) (by omega)
        rw [Finset.sum_congr rfl h1, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
        congr 1
      rw [hsum] at hmul
      have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      exact mul_left_cancel₀ hne (hmul.trans (mul_one _).symm)

theorem mul_smoothMass_gt (y k : ℕ) (hyk : y < k) :
    (k : ℝ) * smoothMass y k = ∑ t ∈ Finset.Ico (k - y) k, smoothMass y t := by
  cases k with
  | zero => omega
  | succ m =>
    have hmul := mul_smoothMass_succ y m
    rw [min_eq_right (by omega : y ≤ m + 1)] at hmul
    rw [hmul]
    refine Finset.sum_nbij' (fun j => m + 1 - j) (fun t => m + 1 - t)
      (fun j hj => by
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
      (fun t ht => by
        obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp ht
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun j hj => by obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj; omega)
      (fun t ht => by obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp ht; omega)
      (fun _ _ => rfl)

theorem smoothMass_diff_identity_pos {y k : ℕ} (hy : 1 ≤ y) (hyk : y < k) :
    (k : ℝ) * (smoothMass y (k - 1) - smoothMass y k) = smoothMass y (k - 1 - y) := by
  have hk_eq := mul_smoothMass_gt y k hyk
  have hprev : ((k - 1 : ℕ) : ℝ) * smoothMass y (k - 1) =
      ∑ t ∈ Finset.Ico (k - 1 - y) (k - 1), smoothMass y t := by
    by_cases hle : k - 1 ≤ y
    · have hkm : k - 1 = y := by omega
      rw [hkm, smoothMass_eq_one_of_le y y le_rfl, mul_one, Nat.sub_self]
      have h1 : ∀ t ∈ Finset.Ico 0 y, smoothMass y t = 1 := fun t ht =>
        smoothMass_eq_one_of_le y t (by have := (Finset.mem_Ico.mp ht).2; omega)
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Nat.card_Ico, Nat.sub_zero, nsmul_eq_mul, mul_one]
    · exact mul_smoothMass_gt y (k - 1) (by omega)
  have hsum_split1 :
      (∑ t ∈ Finset.Ico (k - y) k, smoothMass y t) =
      (∑ t ∈ Finset.Ico (k - y) (k - 1), smoothMass y t) + smoothMass y (k - 1) := by
    have hle : k - y ≤ k - 1 := by omega
    have h := Finset.sum_Ico_succ_top hle (fun t => smoothMass y t)
    rwa [show k - 1 + 1 = k by omega] at h
  have hsum_split2 :
      (∑ t ∈ Finset.Ico (k - 1 - y) (k - 1), smoothMass y t) =
      smoothMass y (k - 1 - y) + ∑ t ∈ Finset.Ico (k - y) (k - 1), smoothMass y t := by
    have hlt : k - 1 - y < k - 1 := by omega
    have h := Finset.sum_eq_sum_Ico_succ_bot hlt (fun t => smoothMass y t)
    rwa [show k - 1 - y + 1 = k - y by omega] at h
  have hk_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  rw [hk_cast] at hprev
  linarith

theorem signedRoughMass_eq_sub_smoothMass {y : ℕ} (hy : 1 ≤ y) :
    ∀ k : ℕ, 1 ≤ k → signedRoughMass k y = smoothMass y k - smoothMass y (k - 1) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk1
    by_cases hky : k ≤ y
    · rw [signedRoughMass_eq_zero_of_pos_le hk1 hky,
        smoothMass_eq_one_of_le y k hky, smoothMass_eq_one_of_le y (k - 1) (by omega), sub_self]
    · have hyk : y < k := by omega
      have hrec := mul_signedRoughMass_eq_neg_sum hyk
      have htele : ∀ m : ℕ, m < k →
          (∑ d ∈ range (m + 1), signedRoughMass d y) = smoothMass y m := by
        intro m
        induction m with
        | zero =>
          intro _
          rw [Finset.sum_range_one, signedRoughMass_zero, smoothMass_zero]
        | succ r ihr =>
          intro hrm
          rw [Finset.sum_range_succ, ihr (by omega), ih (r + 1) (by omega) (by omega)]
          simp only [Nat.add_sub_cancel]
          ring
      have hky_pos : 0 < k - y := by omega
      have hsum_eq : (∑ d ∈ range (k - y), signedRoughMass d y) = smoothMass y (k - 1 - y) := by
        rw [show k - y = (k - 1 - y) + 1 by omega]
        exact htele (k - 1 - y) (by omega)
      rw [hsum_eq] at hrec
      have hdiff := smoothMass_diff_identity_pos hy hyk
      have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      nlinarith

theorem smoothMass_antitone {y : ℕ} (hy : 1 ≤ y) : Antitone (smoothMass y) := by
  refine antitone_nat_of_succ_le fun m => ?_
  by_cases hle : m + 1 ≤ y
  · rw [smoothMass_eq_one_of_le y (m + 1) hle, smoothMass_eq_one_of_le y m (by omega)]
  · have hdiff := smoothMass_diff_identity_pos hy (show y < m + 1 by omega)
    simp only [Nat.add_sub_cancel] at hdiff
    have hnn := smoothMass_nonneg y (m - y)
    have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
    nlinarith

theorem smoothMass_le_inv_factorial {y : ℕ} (hy : 1 ≤ y) :
    ∀ (r m : ℕ), r * y ≤ m → smoothMass y m ≤ 1 / (Nat.factorial r : ℝ) := by
  intro r
  induction r with
  | zero =>
    intro m _
    rw [Nat.factorial_zero, Nat.cast_one, div_one]
    exact (smoothMass_antitone hy (Nat.zero_le m)).trans_eq (smoothMass_zero y)
  | succ r ih =>
    intro m hm
    by_cases hmy : m ≤ y
    · have hr0 : r = 0 := by nlinarith
      subst hr0
      rw [Nat.factorial_one, Nat.cast_one, div_one, smoothMass_eq_one_of_le y m hmy]
    · have hym : y < m := by omega
      have hmul := mul_smoothMass_gt y m hym
      have hsum_le : (∑ t ∈ Finset.Ico (m - y) m, smoothMass y t) ≤
          (y : ℝ) * smoothMass y (m - y) := by
        calc
          (∑ t ∈ Finset.Ico (m - y) m, smoothMass y t)
            ≤ ∑ _t ∈ Finset.Ico (m - y) m, smoothMass y (m - y) :=
              Finset.sum_le_sum fun t ht => smoothMass_antitone hy (Finset.mem_Ico.mp ht).1
          _ = (y : ℝ) * smoothMass y (m - y) := by
              rw [Finset.sum_const, Nat.card_Ico, show m - (m - y) = y by omega, nsmul_eq_mul]
      have hih : smoothMass y (m - y) ≤ 1 / (Nat.factorial r : ℝ) :=
        ih (m - y) (by
          have h1 : (r + 1) * y = r * y + y := by ring
          omega)
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos r)
      have hfac_pos : (0 : ℝ) < (Nat.factorial r : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
      have hmy_le : ((r + 1 : ℕ) : ℝ) * (y : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hstep1 : smoothMass y m ≤ ((y : ℝ) / (m : ℝ)) * smoothMass y (m - y) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hm_pos, mul_comm]
        linarith
      have hratio : (y : ℝ) / (m : ℝ) ≤ 1 / ((r + 1 : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ hm_pos hr1_pos, one_mul, mul_comm]
        exact hmy_le
      calc
        smoothMass y m
          ≤ ((y : ℝ) / (m : ℝ)) * smoothMass y (m - y) := hstep1
        _ ≤ (1 / ((r + 1 : ℕ) : ℝ)) * (1 / (Nat.factorial r : ℝ)) :=
            mul_le_mul hratio hih (smoothMass_nonneg y _) (by positivity)
        _ = 1 / (Nat.factorial (r + 1) : ℝ) := by
            rw [Nat.factorial_succ, Nat.cast_mul]
            ring

theorem abs_signedRoughMass_le {y r k : ℕ} (hy : 1 ≤ y) (hk : (r + 1) * y + 1 ≤ k) :
    |signedRoughMass k y| ≤ 1 / ((k : ℝ) * (Nat.factorial r : ℝ)) := by
  have hyk : y < k := by nlinarith
  have hk1 : 1 ≤ k := by omega
  rw [signedRoughMass_eq_sub_smoothMass hy k hk1]
  have hdiff := smoothMass_diff_identity_pos hy hyk
  have hge : smoothMass y k ≤ smoothMass y (k - 1) := smoothMass_antitone hy (by omega)
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have habs : |smoothMass y k - smoothMass y (k - 1)| = smoothMass y (k - 1 - y) / (k : ℝ) := by
    rw [abs_of_nonpos (sub_nonpos.mpr hge), neg_sub]
    rw [eq_div_iff hkpos.ne', mul_comm]
    exact hdiff
  rw [habs]
  have hfac := smoothMass_le_inv_factorial hy r (k - 1 - y) (by
    have h1 : (r + 1) * y + 1 = r * y + y + 1 := by ring
    omega)
  calc
    smoothMass y (k - 1 - y) / (k : ℝ)
      ≤ (1 / (Nat.factorial r : ℝ)) / (k : ℝ) := div_le_div_of_nonneg_right hfac hkpos.le
    _ = 1 / ((k : ℝ) * (Nat.factorial r : ℝ)) := by ring

/-! ## Section 2: Exact Factorization of `modelMeasure κ n (ZRawType n I f)` & `O_L(κ^L)` Decay -/

theorem modelMeasure_ZRawType_eq_sum {κ : ℝ} {n : ℕ} (hn : 0 < n) (I : Set ℝ) (f : ℝ → ℝ) :
    modelMeasure κ n (ZRawType n I f) =
      ∑ u ∈ range (n + 1),
        if ((u : ℝ) / (n : ℝ)) ∈ I then
          f ((u : ℝ) / (n : ℝ)) * roughMass u (roughCutoff κ n) *
            ((n : ℝ) * signedRoughMass (n - u) (roughCutoff κ n))
        else 0 := by
  set y := roughCutoff κ n
  unfold modelMeasure
  -- Rewrite `lambdaWeight n m = n * partitionWeight m.parts` and expand `ZRawType`.
  have hstep1 :
      (∑ m ∈ roughPartitions n y, lambdaWeight n m * ZRawType n I f m.parts) =
      ∑ m ∈ roughPartitions n y,
        ∑ s : Finset ↥(partLabels m.parts),
          if ((∑ x ∈ s, x.1.1 : ℕ) : ℝ) / (n : ℝ) ∈ I then
            (n : ℝ) * partitionWeight m.parts *
              f (((∑ x ∈ s, x.1.1 : ℕ) : ℝ) / (n : ℝ)) *
              (-1 : ℝ) ^ (m.parts.card - s.card)
          else 0 := by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [lambdaWeight_eq_mul_partitionWeight n m]
    unfold ZRawType Char3ClosureAssembly.ZRaw
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hmass : mass (partWeight n m.parts) s = ((∑ x ∈ s, x.1.1 : ℕ) : ℝ) / (n : ℝ) := by
      unfold mass partWeight
      rw [Nat.cast_sum, Finset.sum_div]
    have hcard_compl : sᶜ.card = m.parts.card - s.card := by
      rw [Finset.card_compl, Fintype.card_coe, card_partLabels]
    rw [hmass, mobiusSign, hcard_compl]
    split_ifs <;> ring
  rw [hstep1]
  -- Group subsets `s` of `partLabels m.parts` by their degree multiset `e ≤ m.parts` (sum `u`) and complement `r = m.parts - e` (sum `n - u`).
  -- First group each `m`'s inner sum by `e := s.val.map (fun x => x.1.1)`.
  have hinner : ∀ m ∈ roughPartitions n y,
      (∑ s : Finset ↥(partLabels m.parts),
          if ((∑ x ∈ s, x.1.1 : ℕ) : ℝ) / (n : ℝ) ∈ I then
            (n : ℝ) * partitionWeight m.parts *
              f (((∑ x ∈ s, x.1.1 : ℕ) : ℝ) / (n : ℝ)) *
              (-1 : ℝ) ^ (m.parts.card - s.card)
          else 0) =
      ∑ e ∈ m.parts.powerset.toFinset,
        if ((e.sum : ℕ) : ℝ) / (n : ℝ) ∈ I then
          (n : ℝ) * (partitionWeight e * partitionWeight (m.parts - e)) *
            f (((e.sum : ℕ) : ℝ) / (n : ℝ)) *
            (-1 : ℝ) ^ (m.parts - e).card
        else 0 := by
    intro m _
    let degMap : Finset ↥(partLabels m.parts) → Multiset ℕ := fun s => s.val.map fun x => x.1.1
    have hmaps : ∀ s ∈ (Finset.univ : Finset (Finset ↥(partLabels m.parts))),
        degMap s ∈ m.parts.powerset.toFinset := fun s _ => by
      rw [Multiset.mem_toFinset, Multiset.mem_powerset]
      have hfull : (Finset.univ : Finset ↥(partLabels m.parts)).val.map (fun x => x.1.1) = m.parts := by
        ext d
        rw [Multiset.count_map]
        have h1 := card_partLabels_degree_eq_count m.parts d
        rw [← h1]
        change (Multiset.filter (fun a : ↥(partLabels m.parts) => d = a.1.1)
          (Finset.univ : Finset ↥(partLabels m.parts)).val).card =
          ((partLabels m.parts).filter fun x => x.1 = d).card
        have heq : (Finset.univ.filter fun a : ↥(partLabels m.parts) => d = a.1.1).card =
            ((partLabels m.parts).filter fun x => x.1 = d).card := by
          refine Finset.card_bij (fun a _ => a.1)
            (fun a ha => Finset.mem_filter.mpr ⟨a.2, (Finset.mem_filter.mp ha).2.symm⟩)
            (fun _ _ _ _ h => Subtype.ext h)
            (fun x hx => ⟨⟨x, (Finset.mem_filter.mp hx).1⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.symm⟩, rfl⟩)
        exact heq
      rw [← hfull]
      exact Multiset.map_le_map (Finset.val_le_iff.mpr (Finset.subset_univ s))
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun e he => ?_
    have hle : e ≤ m.parts := Multiset.mem_powerset.mp (Multiset.mem_toFinset.mp he)
    have hconst : ∀ s ∈ (Finset.univ.filter fun s => degMap s = e),
        (if ((∑ x ∈ s, x.1.1 : ℕ) : ℝ) / (n : ℝ) ∈ I then
            (n : ℝ) * partitionWeight m.parts *
              f (((∑ x ∈ s, x.1.1 : ℕ) : ℝ) / (n : ℝ)) *
              (-1 : ℝ) ^ (m.parts.card - s.card)
          else 0) =
        (if ((e.sum : ℕ) : ℝ) / (n : ℝ) ∈ I then
            (n : ℝ) * partitionWeight m.parts *
              f (((e.sum : ℕ) : ℝ) / (n : ℝ)) *
              (-1 : ℝ) ^ (m.parts - e).card
          else 0) := by
      intro s hs
      have hde : degMap s = e := (Finset.mem_filter.mp hs).2
      have hsum_e : (∑ x ∈ s, x.1.1) = e.sum := by
        rw [← hde]; rfl
      have hcard_e : s.card = e.card := by
        rw [← hde]; simp [degMap]
      have hcard_sub : m.parts.card - s.card = (m.parts - e).card := by
        rw [hcard_e, Multiset.card_sub hle]
      rw [hsum_e, hcard_sub]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
      card_subsets_with_multiset m.parts e hle]
    split_ifs with hI
    · have hmul := multisetChoose_mul_partitionWeight hle
      calc
        (multisetChoose m.parts e : ℝ) *
            ((n : ℝ) * partitionWeight m.parts * f (((e.sum : ℕ) : ℝ) / (n : ℝ)) *
              (-1 : ℝ) ^ (m.parts - e).card)
          = (n : ℝ) * ((multisetChoose m.parts e : ℝ) * partitionWeight m.parts) *
              f (((e.sum : ℕ) : ℝ) / (n : ℝ)) * (-1 : ℝ) ^ (m.parts - e).card := by ring
        _ = (n : ℝ) * (partitionWeight e * partitionWeight (m.parts - e)) *
              f (((e.sum : ℕ) : ℝ) / (n : ℝ)) * (-1 : ℝ) ^ (m.parts - e).card := by rw [hmul]
    · simp
  rw [Finset.sum_congr rfl hinner]
  -- Bijection between `(m ∈ roughPartitions n y, e ∈ m.parts.powerset.toFinset)`
  -- and `(u ∈ range (n + 1), p₁ ∈ roughPartitions u y, p₂ ∈ roughPartitions (n - u) y)`.
  let LHS_set := (roughPartitions n y).sigma (fun m => m.parts.powerset.toFinset)
  let RHS_set := (range (n + 1)).sigma (fun u => roughPartitions u y ×ˢ roughPartitions (n - u) y)
  have hlhs_eq :
      (∑ m ∈ roughPartitions n y, ∑ e ∈ m.parts.powerset.toFinset,
          if ((e.sum : ℕ) : ℝ) / (n : ℝ) ∈ I then
            (n : ℝ) * (partitionWeight e * partitionWeight (m.parts - e)) *
              f (((e.sum : ℕ) : ℝ) / (n : ℝ)) * (-1 : ℝ) ^ (m.parts - e).card
          else 0) =
      ∑ z ∈ LHS_set,
        if ((z.2.sum : ℕ) : ℝ) / (n : ℝ) ∈ I then
          (n : ℝ) * (partitionWeight z.2 * partitionWeight (z.1.parts - z.2)) *
            f (((z.2.sum : ℕ) : ℝ) / (n : ℝ)) * (-1 : ℝ) ^ (z.1.parts - z.2).card
        else 0 := by
    rw [Finset.sum_sigma]
  have hrhs_eq :
      (∑ u ∈ range (n + 1),
          if ((u : ℝ) / (n : ℝ)) ∈ I then
            f ((u : ℝ) / (n : ℝ)) * roughMass u y * ((n : ℝ) * signedRoughMass (n - u) y)
          else 0) =
      ∑ z ∈ RHS_set,
        if ((z.1 : ℝ) / (n : ℝ)) ∈ I then
          (n : ℝ) * (partitionWeight z.2.1.parts * partitionWeight z.2.2.parts) *
            f ((z.1 : ℝ) / (n : ℝ)) * (-1 : ℝ) ^ z.2.2.parts.card
        else 0 := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun u _ => ?_
    unfold roughMass signedRoughMass
    rw [Finset.sum_product]
    by_cases hI : ((u : ℝ) / (n : ℝ)) ∈ I
    · rw [ite_eq_left hI]
      simp_rw [ite_eq_left hI]
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p₁ _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p₂ _ => by ring
    · rw [ite_eq_right hI]
      simp_rw [ite_eq_right hI]
      simp
  rw [hlhs_eq, hrhs_eq]
  let zeroPart : Nat.Partition 0 := ⟨0, fun h => by simp at h, Multiset.sum_zero⟩
  let toR (z : Σ _ : Nat.Partition n, Multiset ℕ) :
      Σ u : ℕ, Nat.Partition u × Nat.Partition (n - u) :=
    if hle : z.2 ≤ z.1.parts then
      ⟨z.2.sum,
        ⟨z.2, fun hi => z.1.parts_pos (Multiset.mem_of_le hle hi), rfl⟩,
        ⟨z.1.parts - z.2,
          fun hi => z.1.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) hi),
          by
            have hadd := congrArg Multiset.sum (Multiset.sub_add_cancel hle)
            rw [Multiset.sum_add, z.1.parts_sum] at hadd
            omega⟩⟩
    else ⟨0, zeroPart, Nat.Partition.indiscrete n⟩
  let toL (z : Σ u : ℕ, Nat.Partition u × Nat.Partition (n - u)) :
      Σ _ : Nat.Partition n, Multiset ℕ :=
    if hu : z.1 ≤ n then
      ⟨⟨z.2.1.parts + z.2.2.parts,
        fun hi => (Multiset.mem_add.mp hi).elim z.2.1.parts_pos z.2.2.parts_pos,
        by rw [Multiset.sum_add, z.2.1.parts_sum, z.2.2.parts_sum]; omega⟩, z.2.1.parts⟩
    else ⟨Nat.Partition.indiscrete n, 0⟩
  refine Finset.sum_nbij' toR toL
    (fun z hz => by
      obtain ⟨hm, he⟩ := Finset.mem_sigma.mp hz
      have hle : z.2 ≤ z.1.parts := Multiset.mem_powerset.mp (Multiset.mem_toFinset.mp he)
      have hsum_le : z.2.sum ≤ n := by
        have hadd := congrArg Multiset.sum (Multiset.sub_add_cancel hle)
        rw [Multiset.sum_add, z.1.parts_sum] at hadd; omega
      dsimp only [toR]
      rw [dite_eq_left hle]
      refine Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega), Finset.mem_product.mpr ⟨?_, ?_⟩⟩
      · rw [mem_roughPartitions]
        exact fun i hi => mem_roughPartitions.mp hm i (Multiset.mem_of_le hle hi)
      · rw [mem_roughPartitions]
        exact fun i hi => mem_roughPartitions.mp hm i (Multiset.mem_of_le (Multiset.sub_le_self _ _) hi))
    (fun z hz => by
      obtain ⟨hu, hp⟩ := Finset.mem_sigma.mp hz
      have hule : z.1 ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
      dsimp only [toL]
      rw [dite_eq_left hule]
      refine Finset.mem_sigma.mpr ⟨?_, Multiset.mem_toFinset.mpr (Multiset.mem_powerset.mpr (Multiset.le_add_right _ _))⟩
      rw [mem_roughPartitions]
      intro i hi
      exact (Multiset.mem_add.mp hi).elim (mem_roughPartitions.mp hp1 i) (mem_roughPartitions.mp hp2 i))
    (fun z hz => by
      obtain ⟨_, he⟩ := Finset.mem_sigma.mp hz
      have hle : z.2 ≤ z.1.parts := Multiset.mem_powerset.mp (Multiset.mem_toFinset.mp he)
      have hsum_le : z.2.sum ≤ n := by
        have hadd := congrArg Multiset.sum (Multiset.sub_add_cancel hle)
        rw [Multiset.sum_add, z.1.parts_sum] at hadd; omega
      have htoR : toR z = ⟨z.2.sum,
          ⟨z.2, fun hi => z.1.parts_pos (Multiset.mem_of_le hle hi), rfl⟩,
          ⟨z.1.parts - z.2,
            fun hi => z.1.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) hi),
            by
              have hadd := congrArg Multiset.sum (Multiset.sub_add_cancel hle)
              rw [Multiset.sum_add, z.1.parts_sum] at hadd; omega⟩⟩ := dite_eq_left hle
      rw [htoR]
      dsimp only [toL]
      rw [dite_eq_left hsum_le]
      refine Sigma.ext ?_ HEq.rfl
      exact Nat.Partition.ext (by change z.2 + (z.1.parts - z.2) = z.1.parts; rw [add_comm]; exact Multiset.sub_add_cancel hle))
    (fun z hz => by
      obtain ⟨hu, _⟩ := Finset.mem_sigma.mp hz
      have hule : z.1 ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
      have hle : z.2.1.parts ≤ z.2.1.parts + z.2.2.parts := Multiset.le_add_right _ _
      dsimp only [toR, toL]
      rw [dite_eq_left hule, dite_eq_left hle]
      rcases z with ⟨u, p₁, p₂⟩
      dsimp only at hule hle ⊢
      have hsum_eq : p₁.parts.sum = u := p₁.parts_sum
      refine Sigma.ext hsum_eq ?_
      have hpair : ∀ (a b : ℕ) (h : a = b)
          (q₁ : Nat.Partition a) (q₂ : Nat.Partition (n - a))
          (r₁ : Nat.Partition b) (r₂ : Nat.Partition (n - b)),
          q₁.parts = r₁.parts → q₂.parts = r₂.parts → HEq (q₁, q₂) (r₁, r₂) := by
        rintro a _ rfl q₁ q₂ r₁ r₂ h1 h2
        exact heq_of_eq (Prod.ext (Nat.Partition.ext h1) (Nat.Partition.ext h2))
      exact hpair p₁.parts.sum u hsum_eq _ _ p₁ p₂ rfl (add_tsub_cancel_left _ _))
    (fun z hz => by
      obtain ⟨_, he⟩ := Finset.mem_sigma.mp hz
      have hle : z.2 ≤ z.1.parts := Multiset.mem_powerset.mp (Multiset.mem_toFinset.mp he)
      have htoR : toR z = ⟨z.2.sum,
          ⟨z.2, fun hi => z.1.parts_pos (Multiset.mem_of_le hle hi), rfl⟩,
          ⟨z.1.parts - z.2,
            fun hi => z.1.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) hi),
            by
              have hadd := congrArg Multiset.sum (Multiset.sub_add_cancel hle)
              rw [Multiset.sum_add, z.1.parts_sum] at hadd; omega⟩⟩ := dite_eq_left hle
      rw [htoR])

private theorem pow_le_factorial_of_ge (L r : ℕ) (hr : 2 * L ≤ r) :
    ((r - L : ℕ) : ℝ) ^ L ≤ (Nat.factorial r : ℝ) := by
  have hnat : (r - L) ^ L ≤ Nat.factorial r := by
    induction L generalizing r with
    | zero => simpa using Nat.succ_le_of_lt (Nat.factorial_pos r)
    | succ L ih =>
      have h1 : 2 * L ≤ r - 1 := by omega
      have h2 := ih (r - 1) h1
      have hsub : r - 1 - L = r - (L + 1) := by omega
      rw [hsub] at h2
      have hle : r - (L + 1) ≤ r := Nat.sub_le _ _
      have hrpos : 1 ≤ r := by omega
      have hfac : Nat.factorial r = r * Nat.factorial (r - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hrpos]
        rw [Nat.factorial_succ, Nat.sub_add_cancel hrpos]
      rw [hfac, pow_succ']
      exact Nat.mul_le_mul hle h2
  exact_mod_cast hnat

set_option maxHeartbeats 800000 in
/-- Arbitrary-order `O_L(κ^L)` uniform decay of `modelMeasure κ n (ZRawType n I f)`
whenever `I ⊆ [0, 1 - ζ]` (`ζ > 0`) and `|f| ≤ 1` on `I`. -/
theorem abs_modelMeasure_ZRawType_le {ζ : ℝ} (hζ : 0 < ζ)
    (I : Set ℝ) (f : ℝ → ℝ)
    (hI_hi : ∀ t ∈ I, t ≤ 1 - ζ) (hf : ∀ t ∈ I, |f t| ≤ 1) (L : ℕ) :
    ∃ C > 0, ∃ κ₀ > 0, ∀ κ, 0 < κ → κ ≤ κ₀ → ∀ᶠ n in atTop,
      |modelMeasure κ n (ZRawType n I f)| ≤ C * κ ^ L := by
  let M : ℕ := L + 1
  let κ₀ : ℝ := min (1 / 2) (ζ / (4 * ((M : ℝ) + 2)))
  have hκ₀ : 0 < κ₀ := lt_min (by norm_num) (by positivity)
  let C : ℝ := (4 / ζ) * (4 / ζ) ^ M
  have hC : 0 < C := by positivity
  refine ⟨C, hC, κ₀, hκ₀, fun κ hκ0 hκle => ?_⟩
  have hκhalf : κ ≤ 1 / 2 := hκle.trans (min_le_left _ _)
  have hκζ : κ ≤ ζ / (4 * ((M : ℝ) + 2)) := hκle.trans (min_le_right _ _)
  let r : ℕ := ⌊ζ / (2 * κ)⌋₊
  have hr_ge : 2 * M ≤ r := by
    have h1 : (2 * M : ℝ) ≤ ζ / (2 * κ) := by
      rw [le_div_iff₀ (by positivity)]
      have h2 : κ * (4 * ((M : ℝ) + 2)) ≤ ζ := (le_div_iff₀ (by positivity)).mp hκζ
      nlinarith
    exact Nat.le_floor (by exact_mod_cast h1)
  have hr_real : ζ / (4 * κ) ≤ ((r - M : ℕ) : ℝ) := by
    have hlt : ζ / (2 * κ) < (r : ℝ) + 1 := Nat.lt_floor_add_one (ζ / (2 * κ))
    have hsub : ((r - M : ℕ) : ℝ) = (r : ℝ) - (M : ℝ) := by
      rw [Nat.cast_sub (by omega)]
    rw [hsub]
    have hM_le : (M : ℝ) + 1 ≤ ζ / (4 * κ) := by
      rw [le_div_iff₀ (by positivity)]
      have h2 : κ * (4 * ((M : ℝ) + 2)) ≤ ζ := (le_div_iff₀ (by positivity)).mp hκζ
      nlinarith
    have h24 : ζ / (2 * κ) = 2 * (ζ / (4 * κ)) := by ring
    linarith
  have hfac_lb : (ζ / (4 * κ)) ^ M ≤ (Nat.factorial r : ℝ) :=
    (pow_le_pow_left₀ (by positivity) hr_real M).trans (pow_le_factorial_of_ge M r hr_ge)
  have hfac_inv : 1 / (Nat.factorial r : ℝ) ≤ (4 / ζ) ^ M * κ ^ M := by
    have hpos : 0 < (ζ / (4 * κ)) ^ M := by positivity
    calc
      1 / (Nat.factorial r : ℝ)
        ≤ 1 / (ζ / (4 * κ)) ^ M := one_div_le_one_div_of_le hpos hfac_lb
      _ = (4 / ζ) ^ M * κ ^ M := by
          rw [div_pow, one_div_div, mul_pow, mul_div_assoc]
          ring
  -- Choose `N` large enough that `y = ⌊κ n⌋ ≥ 1` and `(r + 1) * y + 1 ≤ ζ * n`.
  refine Filter.eventually_atTop.mpr ⟨max (⌈2 / κ⌉₊ + 1) (⌈4 / ζ⌉₊ + 1), fun n hn => ?_⟩
  have hn1 : ⌈2 / κ⌉₊ + 1 ≤ n := (le_max_left _ _).trans hn
  have hn2 : ⌈4 / ζ⌉₊ + 1 ≤ n := (le_max_right _ _).trans hn
  have hn_pos : 0 < n := by omega
  have hκn_ge2 : (2 : ℝ) ≤ κ * (n : ℝ) := by
    have hc : 2 / κ ≤ (⌈2 / κ⌉₊ : ℝ) := Nat.le_ceil _
    have hle : (⌈2 / κ⌉₊ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show ⌈2 / κ⌉₊ ≤ n by omega)
    have h3 : 2 / κ ≤ (n : ℝ) := hc.trans hle
    rwa [div_le_iff₀ hκ0, mul_comm] at h3
  have hζn_ge4 : (4 : ℝ) ≤ ζ * (n : ℝ) := by
    have hc : 4 / ζ ≤ (⌈4 / ζ⌉₊ : ℝ) := Nat.le_ceil _
    have hle : (⌈4 / ζ⌉₊ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show ⌈4 / ζ⌉₊ ≤ n by omega)
    have h3 : 4 / ζ ≤ (n : ℝ) := hc.trans hle
    rwa [div_le_iff₀ hζ, mul_comm] at h3
  set y := roughCutoff κ n
  have hy_eq : y = ⌊κ * (n : ℝ)⌋₊ := roughCutoff_eq_floor (by linarith) hn_pos
  have hy1 : 1 ≤ y := by
    rw [hy_eq]
    exact Nat.le_floor (by push_cast; linarith)
  have hy_le : (y : ℝ) ≤ κ * (n : ℝ) := by
    rw [hy_eq]; exact Nat.floor_le (by positivity)
  have hry_le : (((r + 1) * y + 1 : ℕ) : ℝ) ≤ ζ * (n : ℝ) := by
    have hr_le : (r : ℝ) ≤ ζ / (2 * κ) := Nat.floor_le (by positivity)
    have h1 : (r : ℝ) * (y : ℝ) ≤ (ζ / (2 * κ)) * (κ * (n : ℝ)) :=
      mul_le_mul hr_le hy_le (Nat.cast_nonneg _) (by positivity)
    have h2 : (ζ / (2 * κ)) * (κ * (n : ℝ)) = ζ * (n : ℝ) / 2 := by field_simp
    have h3 : (y : ℝ) ≤ ζ * (n : ℝ) / 4 := by
      have hκ4 : κ ≤ ζ / 4 := by
        have h2' : κ * (4 * ((M : ℝ) + 2)) ≤ ζ := (le_div_iff₀ (by positivity)).mp hκζ
        have : (1 : ℝ) ≤ (M : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) M]
        nlinarith
      nlinarith
    push_cast
    linarith
  rw [modelMeasure_ZRawType_eq_sum hn_pos I f]
  calc
    |∑ u ∈ range (n + 1),
        if ((u : ℝ) / (n : ℝ)) ∈ I then
          f ((u : ℝ) / (n : ℝ)) * roughMass u y * ((n : ℝ) * signedRoughMass (n - u) y)
        else 0|
      ≤ ∑ u ∈ range (n + 1),
          |if ((u : ℝ) / (n : ℝ)) ∈ I then
            f ((u : ℝ) / (n : ℝ)) * roughMass u y * ((n : ℝ) * signedRoughMass (n - u) y)
          else 0| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ u ∈ range (n + 1),
          roughMass u y * ((1 / ζ) * (1 / (Nat.factorial r : ℝ))) := by
        refine Finset.sum_le_sum fun u hu => ?_
        by_cases hI : ((u : ℝ) / (n : ℝ)) ∈ I
        · rw [ite_eq_left hI, abs_mul, abs_mul, abs_mul,
            abs_of_nonneg (roughMass_nonneg u y),
            abs_of_nonneg (show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n)]
          have hu_le : u ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
          have hhi := hI_hi _ hI
          have hsub_ge : ζ * (n : ℝ) ≤ ((n - u : ℕ) : ℝ) := by
            rw [Nat.cast_sub hu_le]
            have h1 : (u : ℝ) ≤ (1 - ζ) * (n : ℝ) :=
              (div_le_iff₀ (Nat.cast_pos.mpr hn_pos)).mp hhi
            linarith
          have hnu_ge : (r + 1) * y + 1 ≤ n - u := by
            exact_mod_cast hry_le.trans hsub_ge
          have hsr := abs_signedRoughMass_le hy1 hnu_ge
          have hnu_pos : (0 : ℝ) < ((n - u : ℕ) : ℝ) := by linarith
          have hn_div : (n : ℝ) / ((n - u : ℕ) : ℝ) ≤ 1 / ζ := by
            rw [div_le_div_iff₀ hnu_pos hζ, one_mul, mul_comm]
            exact hsub_ge
          have hterm : (n : ℝ) * |signedRoughMass (n - u) y| ≤
              (1 / ζ) * (1 / (Nat.factorial r : ℝ)) := by
            calc
              (n : ℝ) * |signedRoughMass (n - u) y|
                ≤ (n : ℝ) * (1 / (((n - u : ℕ) : ℝ) * (Nat.factorial r : ℝ))) :=
                  mul_le_mul_of_nonneg_left hsr (Nat.cast_nonneg _)
              _ = ((n : ℝ) / ((n - u : ℕ) : ℝ)) * (1 / (Nat.factorial r : ℝ)) := by ring
              _ ≤ (1 / ζ) * (1 / (Nat.factorial r : ℝ)) :=
                  mul_le_mul_of_nonneg_right hn_div (by positivity)
          have hf1 : |f ((u : ℝ) / (n : ℝ))| ≤ 1 := hf _ hI
          calc
            |f ((u : ℝ) / (n : ℝ))| * roughMass u y * ((n : ℝ) * |signedRoughMass (n - u) y|)
              ≤ 1 * roughMass u y * ((1 / ζ) * (1 / (Nat.factorial r : ℝ))) :=
                mul_le_mul (mul_le_mul_of_nonneg_right hf1 (roughMass_nonneg u y)) hterm
                  (mul_nonneg (Nat.cast_nonneg n) (abs_nonneg _))
                  (mul_nonneg zero_le_one (roughMass_nonneg u y))
            _ = roughMass u y * ((1 / ζ) * (1 / (Nat.factorial r : ℝ))) := by ring
        · rw [ite_eq_right hI, abs_zero]
          exact mul_nonneg (roughMass_nonneg u y) (by positivity)
    _ = (∑ u ∈ range (n + 1), roughMass u y) * ((1 / ζ) * (1 / (Nat.factorial r : ℝ))) := by
        rw [← Finset.sum_mul]
    _ ≤ (4 / κ) * ((1 / ζ) * ((4 / ζ) ^ M * κ ^ M)) := by
        have hRsum : (∑ u ∈ range (n + 1), roughMass u y) ≤ 4 / κ := by
          have hbd : ∀ u ∈ range (n + 1), roughMass u y ≤
              if u = 0 then 1 else 1 / ((y : ℝ) + 1) := fun u _ => by
            split_ifs with hu0
            · subst hu0; rw [roughMass_zero]
            · exact (roughMass_le_inv_succ y u (Nat.pos_of_ne_zero hu0)).trans_eq (by ring)
          calc
            (∑ u ∈ range (n + 1), roughMass u y)
              ≤ ∑ u ∈ range (n + 1), (if u = 0 then (1 : ℝ) else 1 / ((y : ℝ) + 1)) :=
                Finset.sum_le_sum hbd
            _ = 1 + (n : ℝ) / ((y : ℝ) + 1) := by
                rw [Finset.sum_range_succ']
                simp only [ite_true, Nat.succ_ne_zero, ite_false, Finset.sum_const,
                  Finset.card_range, nsmul_eq_mul]
                ring
            _ ≤ 1 + 1 / κ := by
                have hy1' : κ * (n : ℝ) < (y : ℝ) + 1 := by
                  rw [hy_eq]; exact Nat.lt_floor_add_one _
                have hdiv : (n : ℝ) / ((y : ℝ) + 1) ≤ 1 / κ := by
                  rw [div_le_div_iff₀ (by positivity) hκ0, one_mul, mul_comm]
                  exact hy1'.le
                linarith
            _ ≤ 4 / κ := by
                have h1 : (1 : ℝ) ≤ 1 / κ := (one_le_div hκ0).mpr (by linarith)
                have h41 : 4 / κ = 4 * (1 / κ) := by ring
                linarith
        exact mul_le_mul hRsum
          (mul_le_mul_of_nonneg_left hfac_inv (by positivity))
          (by positivity) (by positivity)
    _ = C * κ ^ L := by
        dsimp only [C, M]
        rw [pow_succ' κ L]
        field_simp

/-! ## Section 3: Exact Divisor Formula for `ZRawType` & Density/Singular-Series Ratio -/

theorem ZRawType_factorDegreeType_eq {F : Type*} [Field F] [Fintype F]
    {n : ℕ} {X : F[X]} (hm : X.Monic) (hsq : Squarefree X) (I : Set ℝ) (f : ℝ → ℝ) :
    ZRawType n I f (AsymmetricRough.factorDegreeType X) =
      ∑ D ∈ squarefreeMonicDivisors X,
        if ((D.natDegree : ℝ) / (n : ℝ)) ∈ I then
          f ((D.natDegree : ℝ) / (n : ℝ)) * (-1 : ℝ) ^ (normalizedFactors (X / D)).card
        else 0 := by
  let wF : ↥(AsymmetricRough.factorSet X) → ℝ := fun p => (p.1.natDegree : ℝ) / (n : ℝ)
  let e := factorSetEquivPartLabels hm hsq
  have hstep1 :
      ZRawType n I f (AsymmetricRough.factorDegreeType X) =
        ∑ s : Finset ↥(AsymmetricRough.factorSet X),
          if mass wF s ∈ I then f (mass wF s) * mobiusSign sᶜ else 0 := by
    unfold ZRawType Char3ClosureAssembly.ZRaw
    symm
    refine Finset.sum_nbij' (fun s => s.map e.toEmbedding) (fun t => t.map e.symm.toEmbedding)
      (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
      (fun s _ => by ext x; simp) (fun t _ => by ext x; simp) (fun s _ => ?_)
    have hmass : mass (partWeight n (AsymmetricRough.factorDegreeType X)) (s.map e.toEmbedding) = mass wF s := by
      unfold mass partWeight wF
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun p _ => ?_
      change ((e p).1.1 : ℝ) / (n : ℝ) = (p.1.natDegree : ℝ) / (n : ℝ)
      rw [factorSetEquivPartLabels_degree hm hsq p]
    have hcompl : (s.map e.toEmbedding)ᶜ.card = sᶜ.card := by
      rw [Finset.card_compl, Finset.card_compl, Finset.card_map, Fintype.card_congr e]
    rw [hmass, mobiusSign, mobiusSign, hcompl]
  rw [hstep1]
  let liftSet : Finset ↥(AsymmetricRough.factorSet X) → Finset F[X] :=
    fun s => s.map ⟨Subtype.val, Subtype.val_injective⟩
  have hstep2 :
      (∑ s : Finset ↥(AsymmetricRough.factorSet X),
          if mass wF s ∈ I then f (mass wF s) * mobiusSign sᶜ else 0) =
      ∑ S ∈ (AsymmetricRough.factorSet X).powerset,
        if ((∑ p ∈ S, p.natDegree : ℕ) : ℝ) / (n : ℝ) ∈ I then
          f (((∑ p ∈ S, p.natDegree : ℕ) : ℝ) / (n : ℝ)) *
            (-1 : ℝ) ^ ((AsymmetricRough.factorSet X).card - S.card)
        else 0 := by
    refine Finset.sum_nbij' liftSet
      (fun S => (AsymmetricRough.factorSet X).attach.filter fun p => p.1 ∈ S)
      (fun s _ => Finset.mem_powerset.mpr fun p hp => by
        obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp hp; exact q.2)
      (fun _ _ => Finset.mem_univ _)
      (fun s _ => by ext ⟨p, hp⟩; simp [liftSet])
      (fun S hS => by
        ext p
        simp only [liftSet, Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
          Function.Embedding.coeFn_mk]
        exact ⟨fun ⟨q, hq, heq⟩ => heq ▸ hq, fun hp => ⟨⟨p, Finset.mem_powerset.mp hS hp⟩, hp, rfl⟩⟩)
      (fun s _ => ?_)
    have hcard : (liftSet s).card = s.card := Finset.card_map _
    have hcompl : sᶜ.card = (AsymmetricRough.factorSet X).card - (liftSet s).card := by
      rw [Finset.card_compl, Fintype.card_coe, hcard]
    have hmass : mass wF s = ((∑ p ∈ liftSet s, p.natDegree : ℕ) : ℝ) / (n : ℝ) := by
      unfold mass wF liftSet
      rw [Finset.sum_map, Nat.cast_sum, Finset.sum_div]
      rfl
    rw [hmass, mobiusSign, hcompl]
  rw [hstep2]
  have hfs_prop : ∀ p ∈ AsymmetricRough.factorSet X, Irreducible p ∧ p.Monic := fun p hp =>
    let h := (AsymmetricRough.mem_factorSet hm.ne_zero).mp hp
    ⟨h.1, h.2.1⟩
  have hnorm_U : ∀ U : Finset F[X], U ⊆ AsymmetricRough.factorSet X →
      normalizedFactors (factorProduct U) = U.val := fun U hU => by
    have hU' : ∀ p ∈ U, Irreducible p ∧ p.Monic := fun p hp => hfs_prop p (hU hp)
    rw [show factorProduct U = U.val.prod by simp [factorProduct, Finset.prod_val],
      normalizedFactors_prod_eq _ (fun p hp => (hU' p hp).1)]
    calc
      U.val.map normalize = U.val.map id :=
        Multiset.map_congr rfl fun p hp => (hU' p hp).2.normalize_eq_self
      _ = U.val := Multiset.map_id _
  have hfp_inj : Set.InjOn factorProduct ((AsymmetricRough.factorSet X).powerset : Set (Finset F[X])) := by
    intro S hS T hT hEq
    apply Finset.val_injective
    rw [← hnorm_U S (Finset.mem_powerset.mp hS), ← hnorm_U T (Finset.mem_powerset.mp hT), hEq]
  have himg : squarefreeMonicDivisors X = (AsymmetricRough.factorSet X).powerset.image factorProduct := rfl
  rw [himg, Finset.sum_image hfp_inj]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hS' := Finset.mem_powerset.mp hS
  have hSm : ∀ p ∈ S, p.Monic := fun p hp => (hfs_prop p (hS' hp)).2
  have hdeg : (factorProduct S).natDegree = ∑ p ∈ S, p.natDegree :=
    Polynomial.natDegree_prod_of_monic S id hSm
  have hDm : (factorProduct S).Monic := Polynomial.monic_prod_of_monic S id hSm
  have hDX : factorProduct S ∣ X := by
    have hmem : factorProduct S ∈ squarefreeMonicDivisors X :=
      Finset.mem_image.mpr ⟨S, hS, rfl⟩
    exact ((mem_squarefreeMonicDivisors hsq).mp hmem).2
  have hmul_div : factorProduct S * (X / factorProduct S) = X :=
    EuclideanDomain.mul_div_cancel' hDm.ne_zero hDX
  have hdiv_ne0 : X / factorProduct S ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hmul_div; exact hm.ne_zero hmul_div.symm
  have hnf_X : normalizedFactors X = (AsymmetricRough.factorSet X).val := by
    have hnd := (squarefree_iff_nodup_normalizedFactors hm.ne_zero).mp hsq
    change normalizedFactors X = (normalizedFactors X).toFinset.val
    rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnd]
  have hcard_div : (normalizedFactors (X / factorProduct S)).card =
      (AsymmetricRough.factorSet X).card - S.card := by
    have hnf_mul : normalizedFactors X =
        normalizedFactors (factorProduct S) + normalizedFactors (X / factorProduct S) := by
      conv_lhs => rw [← hmul_div]
      exact normalizedFactors_mul hDm.ne_zero hdiv_ne0
    have hcard := congrArg Multiset.card hnf_mul
    rw [Multiset.card_add, hnf_X, hnorm_U S hS'] at hcard
    change (AsymmetricRough.factorSet X).card = S.card + (normalizedFactors (X / factorProduct S)).card at hcard
    omega
  rw [hdeg, hcard_div]

/-- Truncated Euler product density `∏_{deg P ≤ y} (1 - ν_h(P) / q^{deg P})`. -/
def roughDensity (F : Type*) [Field F] [Fintype F] (y : ℕ) (h : F[X]) : ℝ :=
  ∏ P ∈ smallPrimes (F := F) y,
    (1 - (if P ∣ h then 1 else 2 : ℝ) / (Fintype.card F : ℝ) ^ P.natDegree)

/-- Uniform ratio bound between `roughDensity` (`∏_{deg P ≤ y} (1 - ν_h(P)/q^{deg P})`)
and `singularSeries F h / (y + 1)^2` for all `h ∈ admissibleShift F n slope`. -/
theorem roughDensity_le_const_mul_singularSeries {F : Type} [Field F] [Fintype F]
    (hq : 3 ≤ Fintype.card F) {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1)
    {n : ℕ} (hn : 0 < n) {slope : Fˣ} {h : F[X]} (hh : h ∈ admissibleShift F n slope)
    (hsmall : (16 + 2 / κ) / (Fintype.card F : ℝ) ^ (roughCutoff κ n + 1) ≤ 1) :
    roughDensity F (roughCutoff κ n) h ≤
      3 * (Real.exp (2 * (Fintype.card F : ℝ))) ^ 2 * singularSeries F h /
        ((roughCutoff κ n : ℝ) + 1) ^ 2 := by
  set y := roughCutoff κ n
  let q : ℝ := (Fintype.card F : ℝ)
  have hq2 : 2 < Fintype.card F := by omega
  have hq3 : (3 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast hq
  have hqpos : 0 < q := by linarith
  have hset_eq : smallPrimes (F := F) y = (smallMonicPrimes F y).image Subtype.val := by
    ext P
    simp only [Finset.mem_image, smallMonicPrimes]
    constructor
    · intro hP
      exact ⟨⟨P, (mem_smallPrimes.mp hP).1, (mem_smallPrimes.mp hP).2.1⟩,
        ⟨⟨P, hP⟩, Finset.mem_attach _ _, rfl⟩, rfl⟩
    · rintro ⟨Q, ⟨⟨R, hR⟩, _, hRQ⟩, rfl⟩
      rw [← congrArg Subtype.val hRQ]
      exact hR
  have hdens_eq : roughDensity F y h =
      (∏ π ∈ smallMonicPrimes F y, (1 - (polyNorm F π.1 : ℝ)⁻¹)) ^ 2 *
        ∏ π ∈ smallMonicPrimes F y, singularLocalFactor F h π := by
    unfold roughDensity
    rw [hset_eq, Finset.prod_image (fun _ _ _ _ heq => Subtype.ext heq), sq,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun π _ => ?_
    have hx : (polyNorm F π.1 : ℝ) = q ^ π.1.natDegree := by
      rw [polyNorm, ite_eq_right π.2.1.ne_zero, Nat.cast_pow]
    have hx_gt2 : (2 : ℝ) < q ^ π.1.natDegree := by
      have hq3' : (3 : ℝ) ≤ q ^ π.1.natDegree :=
        hq3.trans (le_self_pow₀ (by linarith) π.2.2.natDegree_pos.ne')
      linarith
    have hx0 : q ^ π.1.natDegree ≠ 0 := by linarith
    have hx1 : q ^ π.1.natDegree - 1 ≠ 0 := by linarith
    unfold singularLocalFactor
    rw [hx]
    split_ifs <;> field_simp <;> ring
  rw [hdens_eq]
  have h1 := prod_one_sub_inv_le hq y
  have h1_nn : 0 ≤ ∏ π ∈ smallMonicPrimes F y, (1 - (polyNorm F π.1 : ℝ)⁻¹) := by
    refine Finset.prod_nonneg fun π _ => ?_
    rw [polyNorm, ite_eq_right π.2.1.ne_zero, Nat.cast_pow, sub_nonneg]
    have hq3' : (3 : ℝ) ≤ q ^ π.1.natDegree :=
      hq3.trans (le_self_pow₀ (by linarith) π.2.2.natDegree_pos.ne')
    exact inv_le_one_of_one_le₀ (by linarith)
  have h2 := singularSeries_trunc_ratio_sub_one_le hq hκ0 hκ1 hn hh hsmall
  have hSh_pos : 0 < singularSeries F h := singularSeries_pos F hq2 hh.1
  have hprod_le : (∏ π ∈ smallMonicPrimes F y, singularLocalFactor F h π) ≤ 3 * singularSeries F h := by
    have habs : (∏ π ∈ smallMonicPrimes F y, singularLocalFactor F h π) / singularSeries F h - 1 ≤
        2 * (16 + 2 / κ) / (Fintype.card F : ℝ) ^ (y + 1) := (abs_le.mp h2).2
    have hsm : (16 + 2 / κ) / (Fintype.card F : ℝ) ^ (y + 1) ≤ 1 := hsmall
    have h2x : 2 * (16 + 2 / κ) / (Fintype.card F : ℝ) ^ (y + 1) =
        2 * ((16 + 2 / κ) / (Fintype.card F : ℝ) ^ (y + 1)) := by ring
    have h3 : (∏ π ∈ smallMonicPrimes F y, singularLocalFactor F h π) / singularSeries F h ≤ 3 := by
      linarith
    exact (div_le_iff₀ hSh_pos).mp h3
  have hsq_le : (∏ π ∈ smallMonicPrimes F y, (1 - (polyNorm F π.1 : ℝ)⁻¹)) ^ 2 ≤
      (Real.exp (2 * q) / ((y : ℝ) + 1)) ^ 2 :=
    pow_le_pow_left₀ h1_nn h1 2
  have hprod_nn : 0 ≤ ∏ π ∈ smallMonicPrimes F y, singularLocalFactor F h π :=
    Finset.prod_nonneg fun π _ => (singularLocalFactor_pos F hq2 h π).le
  calc
    (∏ π ∈ smallMonicPrimes F y, (1 - (polyNorm F π.1 : ℝ)⁻¹)) ^ 2 *
        ∏ π ∈ smallMonicPrimes F y, singularLocalFactor F h π
      ≤ (Real.exp (2 * q) / ((y : ℝ) + 1)) ^ 2 * (3 * singularSeries F h) :=
        mul_le_mul hsq_le hprod_le hprod_nn (by positivity)
    _ = 3 * (Real.exp (2 * q)) ^ 2 * singularSeries F h / ((y : ℝ) + 1) ^ 2 := by
        rw [div_pow]; ring

end

end Conjectures.Goldbach.DswCubic.ModelDecay
