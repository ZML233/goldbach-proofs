import Conjectures.Goldbach.DswCubic.Char3UnsignedClosure01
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

/-! ## Section 2: Rough-Fiber Factorization, Newton's Identities & AP Equidistribution via `HayesWeilRHAll` -/

section RoughFiberAndAPEquidistribution

variable {F : Type} [Field F] [Fintype F]

/-- Monic irreducibles of exact degree `j` coprime to `Q`. -/
def reducedPrimesAt (Q : F[X]) (j : ℕ) : Finset F[X] :=
  (primesAtDegree (F := F) j).filter fun p => IsCoprime Q p

theorem mem_reducedPrimesAt {Q p : F[X]} {j : ℕ} :
    p ∈ reducedPrimesAt Q j ↔ p.Monic ∧ p.natDegree = j ∧ Irreducible p ∧ IsCoprime Q p := by
  simp [reducedPrimesAt, mem_primesAtDegree_iff, and_assoc]

/-- The finite set of `A ∈ M F n` that are `y`-rough, have factor-degree multiset `m.parts`,
and are coprime to `Q`. -/
def roughFiber (Q : F[X]) (n y : ℕ) (m : Nat.Partition n) : Finset (M F n) :=
  Finset.univ.filter fun A =>
    A.1 ∈ Rough F n y ∧ AsymmetricRough.factorDegreeType A.1 = m.parts ∧ IsCoprime Q A.1

/-- **Master Rough-Fiber Factorization Identity**:
For ANY multiplicative function `f : F[X] → A` on `reducedMonics Q`, summing `f` over
`roughFiber Q n y m` factors over distinct degrees `j ∈ m.parts.toFinset` into sums over
`m.parts.count j`-element subsets of `reducedPrimesAt Q j`. -/
theorem sum_roughFiber_mul_hom {A : Type*} [CommRing A]
    (Q : F[X]) (n y : ℕ) (m : Nat.Partition n) (hm : m ∈ roughPartitions n y)
    (f : F[X] → A) (hf1 : f 1 = 1)
    (hfmul : ∀ a b : F[X], a.Monic → b.Monic → IsCoprime Q a → IsCoprime Q b →
      f (a * b) = f a * f b) :
    (∑ X ∈ roughFiber Q n y m, f X.1) =
      ∏ j ∈ m.parts.toFinset,
        ∑ S ∈ (reducedPrimesAt Q j).powersetCard (m.parts.count j), ∏ p ∈ S, f p := by
  have hfprod : ∀ (s : Finset F[X]),
      (∀ p ∈ s, p.Monic ∧ IsCoprime Q p) →
      f (∏ p ∈ s, p) = ∏ p ∈ s, f p := by
    intro s hg
    induction s using Finset.induction_on with
    | empty => simp [hf1]
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have ha' := hg a (Finset.mem_insert_self a s)
      have hs' : ∀ p ∈ s, p.Monic ∧ IsCoprime Q p :=
        fun p hp => hg p (Finset.mem_insert_of_mem hp)
      have hsm : (∏ p ∈ s, p).Monic := monic_prod_of_monic s id fun p hp => (hs' p hp).1
      have hsc : IsCoprime Q (∏ p ∈ s, p) := IsCoprime.prod_right fun p hp => (hs' p hp).2
      rw [hfmul _ _ ha'.1 hsm ha'.2 hsc, ih hs']
  -- Expand the RHS product of sums via `Fintype.prod_sum` over `Choice := ∀ j : ↥m.parts.toFinset, ...`.
  let Choice := ∀ j : ↥m.parts.toFinset, ↥((reducedPrimesAt Q j.1).powersetCard (m.parts.count j.1))
  have hRHS :
      (∏ j ∈ m.parts.toFinset,
        ∑ S ∈ (reducedPrimesAt Q j).powersetCard (m.parts.count j), ∏ p ∈ S, f p) =
      ∑ c : Choice, ∏ j : ↥m.parts.toFinset, ∏ p ∈ (c j).1, f p := by
    rw [← Finset.prod_coe_sort m.parts.toFinset]
    have hinner : ∀ j : ↥m.parts.toFinset,
        (∑ S ∈ (reducedPrimesAt Q j.1).powersetCard (m.parts.count j.1), ∏ p ∈ S, f p) =
        ∑ S : ↥((reducedPrimesAt Q j.1).powersetCard (m.parts.count j.1)), ∏ p ∈ S.1, f p :=
      fun j => (Finset.sum_coe_sort _ _).symm
    rw [Finset.prod_congr rfl (fun j _ => hinner j), Fintype.prod_sum]
  rw [hRHS]
  -- Construct an explicit bijection `e : Choice ≃ ↥(roughFiber Q n y m)`.
  let prodOf (c : Choice) : F[X] := ∏ j : ↥m.parts.toFinset, ∏ p ∈ (c j).1, p
  have hdisj_c : ∀ (c : Choice) (j₁ j₂ : ↥m.parts.toFinset), j₁ ≠ j₂ →
      Disjoint (c j₁).1 (c j₂).1 := by
    intro c j₁ j₂ hne
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    have h1 := (mem_reducedPrimesAt.mp ((Finset.mem_powersetCard.mp (c j₁).2).1 hp₁)).2.1
    have h2 := (mem_reducedPrimesAt.mp ((Finset.mem_powersetCard.mp (c j₂).2).1 hp₂)).2.1
    exact hne (Subtype.ext (h1.symm.trans h2))
  have hprod_eq_biUnion : ∀ c : Choice,
      prodOf c = ∏ p ∈ (Finset.univ.biUnion fun j : ↥m.parts.toFinset => (c j).1), p := by
    intro c
    rw [Finset.prod_biUnion (fun j₁ _ j₂ _ hne => hdisj_c c j₁ j₂ hne)]
  have hU_props : ∀ (c : Choice),
      let U := Finset.univ.biUnion fun j : ↥m.parts.toFinset => (c j).1
      (∀ p ∈ U, p.Monic ∧ Irreducible p ∧ IsCoprime Q p ∧ y < p.natDegree) ∧
      (prodOf c).Monic ∧ Squarefree (prodOf c) ∧ (prodOf c).natDegree = n ∧
      AsymmetricRough.factorSet (prodOf c) = U ∧
      AsymmetricRough.factorDegreeType (prodOf c) = m.parts ∧
      IsCoprime Q (prodOf c) := by
    intro c
    let U := Finset.univ.biUnion fun j : ↥m.parts.toFinset => (c j).1
    have hUp : ∀ p ∈ U, p.Monic ∧ Irreducible p ∧ IsCoprime Q p ∧ y < p.natDegree := by
      intro p hp
      obtain ⟨j, _, hpj⟩ := Finset.mem_biUnion.mp hp
      have hr := mem_reducedPrimesAt.mp ((Finset.mem_powersetCard.mp (c j).2).1 hpj)
      have hjgt : y < j.1 := mem_roughPartitions.mp hm j.1 (Multiset.mem_toFinset.mp j.2)
      exact ⟨hr.1, hr.2.2.1, hr.2.2.2, hr.2.1.symm ▸ hjgt⟩
    have hPm : (prodOf c).Monic := by
      rw [hprod_eq_biUnion c]
      exact monic_prod_of_monic U id fun p hp => (hUp p hp).1
    have hnorm : normalizedFactors (prodOf c) = U.val := by
      rw [hprod_eq_biUnion c, show (∏ p ∈ U, p) = U.val.prod by simp [Finset.prod_val],
        normalizedFactors_prod_eq _ fun p hp => (hUp p hp).2.1]
      calc
        U.val.map normalize = U.val.map id :=
          Multiset.map_congr rfl fun p hp => (hUp p hp).1.normalize_eq_self
        _ = U.val := Multiset.map_id _
    have hsq : Squarefree (prodOf c) :=
      (squarefree_iff_nodup_normalizedFactors hPm.ne_zero).mpr (hnorm.symm ▸ U.nodup)
    have hfs : AsymmetricRough.factorSet (prodOf c) = U := by
      unfold AsymmetricRough.factorSet
      rw [hnorm, Finset.val_toFinset]
    have hcop : IsCoprime Q (prodOf c) := by
      rw [hprod_eq_biUnion c]
      exact IsCoprime.prod_right fun p hp => (hUp p hp).2.2.1
    have hfdt : AsymmetricRough.factorDegreeType (prodOf c) = m.parts := by
      unfold AsymmetricRough.factorDegreeType
      rw [hnorm]
      ext d
      rw [Multiset.count_map]
      change (U.filter fun p => d = p.natDegree).card = m.parts.count d
      by_cases hd : d ∈ m.parts.toFinset
      · have hfilt : (U.filter fun p => d = p.natDegree) = (c ⟨d, hd⟩).1 := by
          ext p
          simp only [U, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨j, hpj⟩, hpd⟩
            have hj := (mem_reducedPrimesAt.mp ((Finset.mem_powersetCard.mp (c j).2).1 hpj)).2.1
            have hjeq : j = ⟨d, hd⟩ := Subtype.ext (hj.symm.trans hpd.symm)
            exact hjeq ▸ hpj
          · intro hpd
            have h1 := (mem_reducedPrimesAt.mp ((Finset.mem_powersetCard.mp (c ⟨d, hd⟩).2).1 hpd)).2.1
            exact ⟨⟨⟨d, hd⟩, hpd⟩, h1.symm⟩
        rw [hfilt, (Finset.mem_powersetCard.mp (c ⟨d, hd⟩).2).2]
      · have hfilt : (U.filter fun p => d = p.natDegree) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro p hp hpd
          obtain ⟨j, _, hpj⟩ := Finset.mem_biUnion.mp hp
          have hj := (mem_reducedPrimesAt.mp ((Finset.mem_powersetCard.mp (c j).2).1 hpj)).2.1
          exact hd (hpd ▸ hj ▸ j.2)
        rw [hfilt, Finset.card_empty, Multiset.count_eq_zero_of_notMem (by simpa using hd)]
    have hdeg : (prodOf c).natDegree = n := by
      rw [hprod_eq_biUnion c]
      have hd1 : (∏ p ∈ U, p).natDegree = ∑ p ∈ U, p.natDegree :=
        natDegree_prod_of_monic U id fun p hp => (hUp p hp).1
      rw [hd1]
      change (U.val.map Polynomial.natDegree).sum = n
      rw [← hnorm]
      exact (congrArg Multiset.sum hfdt).trans m.parts_sum
    exact ⟨hUp, hPm, hsq, hdeg, hfs, hfdt, hcop⟩
  let hEquiv : Choice ≃ ↥(roughFiber Q n y m) := {
    toFun := fun c =>
      let H := hU_props c
      ⟨⟨prodOf c, H.2.1, H.2.2.2.1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (AsymmetricRough.mem_rough_iff_factors n y).mpr
            ⟨⟨H.2.1, H.2.2.2.1⟩, H.2.2.1, fun p hp => (H.1 p (H.2.2.2.2.1 ▸ hp)).2.2.2⟩,
          H.2.2.2.2.2.1, H.2.2.2.2.2.2⟩⟩
    invFun := fun ⟨X, hX⟩ =>
      let H := (Finset.mem_filter.mp hX).2
      fun j => ⟨(AsymmetricRough.factorSet X.1).filter fun p => p.natDegree = j.1,
        Finset.mem_powersetCard.mpr ⟨fun p hp => by
          obtain ⟨hpf, hpd⟩ := Finset.mem_filter.mp hp
          have hmf := (AsymmetricRough.mem_factorSet X.2.1.ne_zero).mp hpf
          exact mem_reducedPrimesAt.mpr ⟨hmf.2.1, hpd, hmf.1, IsCoprime.mono dvd_rfl hmf.2.2 H.2.2⟩,
          by rw [card_factorSet_degree_eq_count X.2.1 H.1.2.1 j.1, H.2.1]⟩⟩
    left_inv := fun c => by
      funext j
      apply Subtype.ext
      ext p
      have H := hU_props c
      simp only [Finset.mem_filter, H.2.2.2.2.1, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨k, hpk⟩, hpd⟩
        have hk := (mem_reducedPrimesAt.mp ((Finset.mem_powersetCard.mp (c k).2).1 hpk)).2.1
        have hkj : k = j := Subtype.ext (hk.symm.trans hpd)
        exact hkj ▸ hpk
      · intro hpj
        have hj := (mem_reducedPrimesAt.mp ((Finset.mem_powersetCard.mp (c j).2).1 hpj)).2.1
        exact ⟨⟨j, hpj⟩, hj⟩
    right_inv := fun ⟨X, hX⟩ => by
      have H := (Finset.mem_filter.mp hX).2
      apply Subtype.ext; apply Subtype.ext
      change prodOf _ = X.1
      rw [hprod_eq_biUnion]
      have hUeq : (Finset.univ.biUnion fun j : ↥m.parts.toFinset =>
          (AsymmetricRough.factorSet X.1).filter fun p => p.natDegree = j.1) =
          AsymmetricRough.factorSet X.1 := by
        ext p
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
        constructor
        · rintro ⟨_, hp, _⟩; exact hp
        · intro hp
          have hdeg_mem : p.natDegree ∈ m.parts.toFinset := by
            rw [Multiset.mem_toFinset, ← H.2.1]
            unfold AsymmetricRough.factorDegreeType
            exact Multiset.mem_map.mpr ⟨p, Multiset.mem_toFinset.mp hp, rfl⟩
          exact ⟨⟨p.natDegree, hdeg_mem⟩, hp, rfl⟩
      rw [hUeq]
      exact prod_factorSet_eq X.2.1 H.1.2.1 }
  rw [← Finset.sum_coe_sort (roughFiber Q n y m) (fun X => f X.1),
    ← Equiv.sum_comp hEquiv (fun X : ↥(roughFiber Q n y m) => f X.1.1)]
  refine Finset.sum_congr rfl fun c _ => ?_
  dsimp only [hEquiv, Equiv.coe_fn_mk]
  rw [hprod_eq_biUnion c, hfprod _ (fun p hp => let H := (hU_props c).1 p hp; ⟨H.1, H.2.2.1⟩),
    Finset.prod_biUnion (fun j₁ _ j₂ _ hne => hdisj_c c j₁ j₂ hne)]

/-- Exact cardinality of `roughFiber Q n y m` as a product of binomial coefficients. -/
theorem card_roughFiber_eq_prod_choose (Q : F[X]) (n y : ℕ) (m : Nat.Partition n)
    (hm : m ∈ roughPartitions n y) :
    ((roughFiber Q n y m).card : ℝ) =
      ∏ j ∈ m.parts.toFinset, (((reducedPrimesAt Q j).card).choose (m.parts.count j) : ℝ) := by
  have h := sum_roughFiber_mul_hom (F := F) Q n y m hm (fun _ => (1 : ℝ)) rfl (fun _ _ _ _ _ _ => by ring)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.prod_const_one,
    Finset.card_powersetCard] at h
  exact h

/-- Quantitative comparison between `(roughFiber Q n y m).card` and `(q^n / n) * lambdaWeight n m`. -/
theorem roughFiber_card_bounds (hq : 3 ≤ Fintype.card F) {Q : F[X]} (hQm : Q.Monic)
    {n y : ℕ} (hn : 0 < n) (hQdeg : Q.natDegree ≤ n) (m : Nat.Partition n)
    (hm : m ∈ roughPartitions n y)
    (hδ1 : ((Fintype.card F : ℝ) + 2 * (n : ℝ) ^ 2) /
        (Real.sqrt (Fintype.card F : ℝ)) ^ (y + 1) ≤ 1) :
    let q : ℝ := (Fintype.card F : ℝ)
    let δ₀ : ℝ := (q + 2 * (n : ℝ) ^ 2) / (Real.sqrt q) ^ (y + 1)
    ((roughFiber Q n y m).card : ℝ) ≤ (q ^ n / (n : ℝ)) * lambdaWeight n m ∧
    (q ^ n / (n : ℝ)) * lambdaWeight n m - ((roughFiber Q n y m).card : ℝ) ≤
      (m.parts.card : ℝ) * δ₀ * ((q ^ n / (n : ℝ)) * lambdaWeight n m) := by
  dsimp only
  let q : ℝ := (Fintype.card F : ℝ)
  let δ₀ : ℝ := (q + 2 * (n : ℝ) ^ 2) / (Real.sqrt q) ^ (y + 1)
  have hq3 : (3 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast hq
  have hqpos : 0 < q := by linarith
  have hsq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hqpos
  have hsq_ge1 : 1 ≤ Real.sqrt q := by
    have h1 : (1 : ℝ) ^ 2 ≤ q := by norm_num; linarith
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq zero_le_one] at h2
  have hδ0_nonneg : 0 ≤ δ₀ := by positivity
  have hMain_eq : (q ^ n / (n : ℝ)) * lambdaWeight n m =
      ∏ j ∈ m.parts.toFinset,
        ((q ^ j / (j : ℝ)) ^ (m.parts.count j) / (Nat.factorial (m.parts.count j) : ℝ)) := by
    rw [lambdaWeight_eq_mul_partitionWeight]
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have h1 : (q ^ n / (n : ℝ)) * ((n : ℝ) * partitionWeight m.parts) = q ^ n * partitionWeight m.parts := by
      field_simp
    rw [h1]
    have hqn : q ^ n = ∏ j ∈ m.parts.toFinset, (q ^ j) ^ (m.parts.count j) := by
      have hsum : n = ∑ j ∈ m.parts.toFinset, m.parts.count j * j := by
        calc
          n = m.parts.sum := m.parts_sum.symm
          _ = ∑ j ∈ m.parts.toFinset, m.parts.count j * j := by
              simpa [smul_eq_mul] using (Finset.sum_multiset_count m.parts)
      calc
        q ^ n = q ^ (∑ j ∈ m.parts.toFinset, m.parts.count j * j) := congrArg (q ^ ·) hsum
        _ = ∏ j ∈ m.parts.toFinset, q ^ (m.parts.count j * j) := (Finset.prod_pow_eq_pow_sum _ _ _).symm
        _ = ∏ j ∈ m.parts.toFinset, (q ^ j) ^ (m.parts.count j) :=
            Finset.prod_congr rfl fun j _ => by rw [← pow_mul, mul_comm]
    rw [hqn, partitionWeight, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => by
      rw [div_pow, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
      ring
  rw [card_roughFiber_eq_prod_choose Q n y m hm, hMain_eq]
  -- Compare each factor `C(N_j, a_j)` with `(q^j / j)^{a_j} / a_j!`.
  have hfactor : ∀ j ∈ m.parts.toFinset,
      ((1 - δ₀) ^ (m.parts.count j)) *
          ((q ^ j / (j : ℝ)) ^ (m.parts.count j) / (Nat.factorial (m.parts.count j) : ℝ)) ≤
        (((reducedPrimesAt Q j).card).choose (m.parts.count j) : ℝ) ∧
      (((reducedPrimesAt Q j).card).choose (m.parts.count j) : ℝ) ≤
        (q ^ j / (j : ℝ)) ^ (m.parts.count j) / (Nat.factorial (m.parts.count j) : ℝ) := by
    intro j hj
    have hjmem : j ∈ m.parts := Multiset.mem_toFinset.mp hj
    have hjpos : 0 < j := m.parts_pos hjmem
    have hjR : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hjpos
    have hjgt : y + 1 ≤ j := mem_roughPartitions.mp hm j hjmem
    have hjle : j ≤ n := (Multiset.le_sum_of_mem hjmem).trans_eq m.parts_sum
    let N := (reducedPrimesAt Q j).card
    let a := m.parts.count j
    have ha_le_n : a ≤ n := by
      have h1 : a ≤ m.parts.sum := by
        calc a = a * 1 := (Nat.mul_one a).symm
          _ ≤ a * j := Nat.mul_le_mul_left a hjpos
          _ ≤ ∑ i ∈ m.parts.toFinset, m.parts.count i * i :=
              Finset.single_le_sum (f := fun i => m.parts.count i * i) (fun _ _ => Nat.zero_le _) hj
          _ = m.parts.sum := by simpa [smul_eq_mul] using (Finset.sum_multiset_count m.parts).symm
      exact h1.trans_eq m.parts_sum
    have hP_bd := card_P_mul_deg_bounds (F := F) hq hjpos
    have hN_le_P : N ≤ Nat.card (P F j) := by
      rw [← card_primesAtDegree_eq_card_P (F := F) j]
      exact Finset.card_le_card (Finset.filter_subset _ _)
    have hN_le_M : (N : ℝ) ≤ q ^ j / (j : ℝ) := by
      rw [le_div_iff₀ hjR]
      have h1 : N * j ≤ Fintype.card F ^ j :=
        (Nat.mul_le_mul_right j hN_le_P).trans (by rw [mul_comm]; exact hP_bd.1)
      dsimp only [q]; exact_mod_cast h1
    -- Lower bound `N ≥ Nat.card (P F j) - Q.natDegree`.
    have hbad_le : ((primesAtDegree (F := F) j).filter fun p => ¬ IsCoprime Q p).card ≤ Q.natDegree := by
      let B := (primesAtDegree (F := F) j).filter fun p => ¬ IsCoprime Q p
      have hprod_dvd : (∏ p ∈ B, p) ∣ Q := by
        refine Finset.prod_dvd_of_coprime ?_ ?_
        · intro p hp r hr hne
          have hp' := mem_primesAtDegree_iff.mp (Finset.mem_filter.mp hp).1
          have hr' := mem_primesAtDegree_iff.mp (Finset.mem_filter.mp hr).1
          exact DswCubicOT.GlobalDerivativeJets.isCoprime_of_distinct_monic_irreducibles
            hp'.1 hp'.2.2 hr'.1 hr'.2.2 hne
        · intro p hp
          have hp' := mem_primesAtDegree_iff.mp (Finset.mem_filter.mp hp).1
          have hnc := (Finset.mem_filter.mp hp).2
          exact hp'.2.2.dvd_iff_not_isCoprime.mpr fun h => hnc h.symm
      have hmon : ∀ p ∈ B, p.Monic := fun p hp => (mem_primesAtDegree_iff.mp (Finset.mem_filter.mp hp).1).1
      calc
        B.card = ∑ _p ∈ B, 1 := by simp
        _ ≤ ∑ p ∈ B, p.natDegree := Finset.sum_le_sum fun p hp =>
            (mem_primesAtDegree_iff.mp (Finset.mem_filter.mp hp).1).2.2.natDegree_pos
        _ = (∏ p ∈ B, p).natDegree := (natDegree_prod_of_monic B id hmon).symm
        _ ≤ Q.natDegree := natDegree_le_of_dvd hprod_dvd hQm.ne_zero
    have hN_ge : q ^ j / (j : ℝ) - q ^ (j / 2 + 1) / (j : ℝ) - (n : ℝ) ≤ (N : ℝ) := by
      have hsplit := Finset.card_filter_add_card_filter_not
        (s := primesAtDegree (F := F) j) (p := fun p => IsCoprime Q p)
      rw [card_primesAtDegree_eq_card_P] at hsplit
      have hsplit' : N + ((primesAtDegree (F := F) j).filter fun p => ¬ IsCoprime Q p).card = Nat.card (P F j) :=
        hsplit
      have h1 : (Nat.card (P F j) : ℝ) - (n : ℝ) ≤ (N : ℝ) := by
        have hnat : Nat.card (P F j) ≤ N + n := by omega
        have hR : (Nat.card (P F j) : ℝ) ≤ (N : ℝ) + (n : ℝ) := by exact_mod_cast hnat
        linarith
      have h2 : q ^ j / (j : ℝ) - q ^ (j / 2 + 1) / (j : ℝ) ≤ (Nat.card (P F j) : ℝ) := by
        have hR : q ^ j ≤ (j : ℝ) * (Nat.card (P F j) : ℝ) + q ^ (j / 2 + 1) := by
          dsimp only [q]; exact_mod_cast hP_bd.2
        have hdiv := div_le_div_of_nonneg_right hR hjR.le
        rw [add_div, mul_div_cancel_left₀ _ hjR.ne'] at hdiv
        linarith
      linarith
    -- Descending factorial identity `C(N, a) = (∏_{i < a} (N - i)) / a!`.
    have hchoose_eq : (N.choose a : ℝ) =
        (∏ i ∈ Finset.range a, ((N - i : ℕ) : ℝ)) / (Nat.factorial a : ℝ) := by
      have hnat : N.choose a * Nat.factorial a = N.descFactorial a := by
        rw [mul_comm]; exact (Nat.descFactorial_eq_factorial_mul_choose N a).symm
      have hdesc : (N.descFactorial a : ℝ) = ∏ i ∈ Finset.range a, ((N - i : ℕ) : ℝ) := by
        rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
      have hfne : (Nat.factorial a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
      rw [eq_div_iff hfne, ← hdesc]
      exact_mod_cast hnat
    have hfa_pos : (0 : ℝ) < (Nat.factorial a : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos a)
    constructor
    · -- Lower bound: for every `i < a`, `(1 - δ₀) * (q^j / j) ≤ N - i`.
      have hterm_lo : ∀ i ∈ Finset.range a,
          (1 - δ₀) * (q ^ j / (j : ℝ)) ≤ ((N - i : ℕ) : ℝ) := by
        intro i hi
        have hilt : i < a := Finset.mem_range.mp hi
        have hdiff : (1 - δ₀) * (q ^ j / (j : ℝ)) ≤ (N : ℝ) - (i : ℝ) := by
          have h1 : q ^ (j / 2 + 1) / (j : ℝ) + (n : ℝ) + (i : ℝ) ≤ δ₀ * (q ^ j / (j : ℝ)) := by
            have hpow1 : q ^ (j / 2 + 1) / q ^ j ≤ q / (Real.sqrt q) ^ (y + 1) := by
              have hsq2 : (Real.sqrt q) ^ 2 = q := Real.sq_sqrt hqpos.le
              have hqd : q ^ j = (Real.sqrt q) ^ (2 * j) := by rw [pow_mul, hsq2]
              have hqd2 : q ^ (j / 2) = (Real.sqrt q) ^ (2 * (j / 2)) := by rw [pow_mul, hsq2]
              rw [pow_succ, mul_div_assoc, hqd, hqd2,
                show (Real.sqrt q) ^ (2 * j) = (Real.sqrt q) ^ j * (Real.sqrt q) ^ j by
                  rw [← pow_add, two_mul]]
              have hnum : (Real.sqrt q) ^ (2 * (j / 2)) ≤ (Real.sqrt q) ^ j :=
                pow_le_pow_right₀ hsq_ge1 (Nat.mul_div_le j 2)
              have hsp : 0 < (Real.sqrt q) ^ j := pow_pos hsq_pos j
              have hstep1 : (Real.sqrt q) ^ (2 * (j / 2)) / ((Real.sqrt q) ^ j * (Real.sqrt q) ^ j) ≤
                  ((Real.sqrt q) ^ j)⁻¹ := by
                calc
                  _ ≤ (Real.sqrt q) ^ j / ((Real.sqrt q) ^ j * (Real.sqrt q) ^ j) :=
                    div_le_div_of_nonneg_right hnum (by positivity)
                  _ = ((Real.sqrt q) ^ j)⁻¹ := by field_simp
              have hstep2 : ((Real.sqrt q) ^ j)⁻¹ ≤ ((Real.sqrt q) ^ (y + 1))⁻¹ :=
                inv_anti₀ (pow_pos hsq_pos _) (pow_le_pow_right₀ hsq_ge1 hjgt)
              calc
                (Real.sqrt q) ^ (2 * (j / 2)) * (q / ((Real.sqrt q) ^ j * (Real.sqrt q) ^ j))
                  = ((Real.sqrt q) ^ (2 * (j / 2)) / ((Real.sqrt q) ^ j * (Real.sqrt q) ^ j)) * q := by ring
                _ ≤ ((Real.sqrt q) ^ (y + 1))⁻¹ * q :=
                    mul_le_mul_of_nonneg_right (hstep1.trans hstep2) hqpos.le
                _ = q / (Real.sqrt q) ^ (y + 1) := by rw [div_eq_mul_inv, mul_comm]
            have hpow2 : (j : ℝ) * ((n : ℝ) + (i : ℝ)) / q ^ j ≤ 2 * (n : ℝ) ^ 2 / (Real.sqrt q) ^ (y + 1) := by
              have hni : (j : ℝ) * ((n : ℝ) + (i : ℝ)) ≤ 2 * (n : ℝ) ^ 2 := by
                have hjR' : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast hjle
                have hiR' : (i : ℝ) ≤ (n : ℝ) := by exact_mod_cast (hilt.le.trans ha_le_n)
                nlinarith
              have hqj_ge : (Real.sqrt q) ^ (y + 1) ≤ q ^ j := by
                have hsq2 : (Real.sqrt q) ^ 2 = q := Real.sq_sqrt hqpos.le
                rw [show q ^ j = (Real.sqrt q) ^ (2 * j) by rw [pow_mul, hsq2]]
                exact pow_le_pow_right₀ hsq_ge1 (by omega)
              exact div_le_div₀ (by positivity) hni (pow_pos hsq_pos _) hqj_ge
            have htot : q ^ (j / 2 + 1) / q ^ j + (j : ℝ) * ((n : ℝ) + (i : ℝ)) / q ^ j ≤ δ₀ := by
              dsimp only [δ₀]; rw [add_div]; linarith
            have hmul := mul_le_mul_of_nonneg_right htot (by positivity : (0 : ℝ) ≤ q ^ j / (j : ℝ))
            have hEqL : (q ^ (j / 2 + 1) / q ^ j + (j : ℝ) * ((n : ℝ) + (i : ℝ)) / q ^ j) *
                (q ^ j / (j : ℝ)) = q ^ (j / 2 + 1) / (j : ℝ) + (n : ℝ) + (i : ℝ) := by
              have hqn : q ^ j ≠ 0 := by positivity
              field_simp; ring
            linarith
          linarith
        have hnonneg : 0 ≤ (1 - δ₀) * (q ^ j / (j : ℝ)) :=
          mul_nonneg (sub_nonneg.mpr hδ1) (by positivity)
        have hi_le_N : i ≤ N := by
          have : (i : ℝ) ≤ (N : ℝ) := by linarith
          exact_mod_cast this
        rw [Nat.cast_sub hi_le_N]
        exact hdiff
      rw [hchoose_eq, ← mul_div_assoc, ← mul_pow]
      refine div_le_div_of_nonneg_right ?_ hfa_pos.le
      calc
        ((1 - δ₀) * (q ^ j / (j : ℝ))) ^ a
          = ∏ _i ∈ Finset.range a, ((1 - δ₀) * (q ^ j / (j : ℝ))) := by simp
        _ ≤ ∏ i ∈ Finset.range a, ((N - i : ℕ) : ℝ) :=
            Finset.prod_le_prod₀ (fun _ _ => mul_nonneg (sub_nonneg.mpr hδ1) (by positivity)) hterm_lo
    · -- Upper bound: for every `i < a`, `N - i ≤ q^j / j`.
      rw [hchoose_eq]
      refine div_le_div_of_nonneg_right ?_ hfa_pos.le
      calc
        (∏ i ∈ Finset.range a, ((N - i : ℕ) : ℝ))
          ≤ ∏ _i ∈ Finset.range a, (q ^ j / (j : ℝ)) :=
            Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun i _ =>
              (Nat.cast_le.mpr (Nat.sub_le N i)).trans hN_le_M
        _ = (q ^ j / (j : ℝ)) ^ a := by rw [Finset.prod_const, Finset.card_range]
  constructor
  · exact Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun j hj => (hfactor j hj).2
  · have hprod_lo :
        (1 - δ₀) ^ m.parts.card *
          (∏ j ∈ m.parts.toFinset,
            ((q ^ j / (j : ℝ)) ^ (m.parts.count j) / (Nat.factorial (m.parts.count j) : ℝ))) ≤
          ∏ j ∈ m.parts.toFinset, (((reducedPrimesAt Q j).card).choose (m.parts.count j) : ℝ) := by
      have hpow_card : (1 - δ₀) ^ m.parts.card =
          ∏ j ∈ m.parts.toFinset, (1 - δ₀) ^ (m.parts.count j) := by
        rw [← Multiset.toFinset_sum_count_eq m.parts, ← Finset.prod_pow_eq_pow_sum]
      rw [hpow_card, ← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod₀
        (fun j _ => mul_nonneg (pow_nonneg (sub_nonneg.mpr hδ1) _) (by positivity))
        fun j hj => (hfactor j hj).1
    have hbern : 1 - (m.parts.card : ℝ) * δ₀ ≤ (1 - δ₀) ^ m.parts.card := by
      have h := one_add_mul_le_pow (a := -δ₀) (by linarith : (-2 : ℝ) ≤ -δ₀) m.parts.card
      have h1 : 1 - (m.parts.card : ℝ) * δ₀ = 1 + (m.parts.card : ℝ) * (-δ₀) := by ring
      have h2 : 1 - δ₀ = 1 + (-δ₀) := by ring
      rw [h1, h2]
      exact h
    have hP0 : 0 ≤ ∏ j ∈ m.parts.toFinset,
        ((q ^ j / (j : ℝ)) ^ (m.parts.count j) / (Nat.factorial (m.parts.count j) : ℝ)) :=
      Finset.prod_nonneg fun _ _ => by positivity
    have hstep := mul_le_mul_of_nonneg_right hbern hP0
    linarith

/-! ### Newton's Elementary Symmetric Polynomial Identities -/

/-- `k`-th elementary symmetric sum `e_k(S, f) = ∑_{T ⊆ S, |T| = k} ∏_{x ∈ T} f(x)`. -/
def elemSymm {α : Type*} [DecidableEq α] (k : ℕ) (S : Finset α) (f : α → ℂ) : ℂ :=
  ∑ T ∈ S.powersetCard k, ∏ x ∈ T, f x

/-- `k`-th power sum `p_k(S, f) = ∑_{x ∈ S} f(x)^k`. -/
def powerSum {α : Type*} (k : ℕ) (S : Finset α) (f : α → ℂ) : ℂ :=
  ∑ x ∈ S, f x ^ k

theorem elemSymm_zero {α : Type*} [DecidableEq α] (S : Finset α) (f : α → ℂ) :
    elemSymm 0 S f = 1 := by
  simp [elemSymm]

theorem elemSymm_empty_succ {α : Type*} [DecidableEq α] (k : ℕ) (f : α → ℂ) :
    elemSymm (k + 1) (∅ : Finset α) f = 0 := by
  unfold elemSymm
  refine Finset.sum_eq_zero fun T hT => ?_
  have h1 := Finset.subset_empty.mp (Finset.mem_powersetCard.mp hT).1
  have h2 := (Finset.mem_powersetCard.mp hT).2
  subst h1
  simp at h2

theorem elemSymm_insert_succ {α : Type*} [DecidableEq α] {a : α} {S : Finset α}
    (ha : a ∉ S) (k : ℕ) (f : α → ℂ) :
    elemSymm (k + 1) (insert a S) f = elemSymm (k + 1) S f + f a * elemSymm k S f := by
  unfold elemSymm
  rw [Finset.powersetCard_succ_insert ha, Finset.sum_union]
  · congr 1
    rw [Finset.sum_image, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun T hT => ?_
      have haT : a ∉ T := fun h => ha ((Finset.mem_powersetCard.mp hT).1 h)
      rw [Finset.prod_insert haT]
    · intro T₁ hT₁ T₂ hT₂ hEq
      have ha₁ : a ∉ T₁ := fun h => ha ((Finset.mem_powersetCard.mp hT₁).1 h)
      have ha₂ : a ∉ T₂ := fun h => ha ((Finset.mem_powersetCard.mp hT₂).1 h)
      have := congrArg (fun U => U.erase a) hEq
      simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using this
  · rw [Finset.disjoint_left]
    intro T hT₁ hT₂
    obtain ⟨U, _, rfl⟩ := Finset.mem_image.mp hT₂
    exact ha ((Finset.mem_powersetCard.mp hT₁).1 (Finset.mem_insert_self a U))

/-- **Newton's Identity** on an arbitrary finite set `S` and `f : α → ℂ`:
`m * e_m(S, f) = ∑_{k=1}^m (-1)^{k-1} p_k(S, f) * e_{m - k}(S, f)`. -/
theorem newton_elemSymm {α : Type*} [DecidableEq α] (S : Finset α) (f : α → ℂ) :
    ∀ m : ℕ, (m : ℂ) * elemSymm m S f =
      ∑ k ∈ Finset.Icc 1 m, (-1 : ℂ) ^ (k - 1) * powerSum k S f * elemSymm (m - k) S f := by
  induction S using Finset.induction_on with
  | empty =>
    intro m
    cases m with
    | zero => simp
    | succ m =>
      rw [elemSymm_empty_succ, mul_zero]
      symm
      refine Finset.sum_eq_zero fun k _ => ?_
      simp [powerSum]
  | @insert a S ha ih =>
    intro m
    cases m with
    | zero => simp
    | succ m =>
      let c : ℂ := f a
      have hP : ∀ k, powerSum k (insert a S) f = powerSum k S f + c ^ k := fun k => by
        unfold powerSum; rw [Finset.sum_insert ha, add_comm]
      have hE : ∀ r, elemSymm r (insert a S) f =
          elemSymm r S f + if r = 0 then 0 else c * elemSymm (r - 1) S f := fun r => by
        cases r with
        | zero => simp [elemSymm_zero]
        | succ r => simp [elemSymm_insert_succ ha, c]
      have hIcc_split : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext k; simp only [mem_Icc, mem_insert]; omega
      have hnot_mem : m + 1 ∉ Finset.Icc 1 m := by simp
      -- Expand the RHS on `insert a S`.
      have hRHS_expand :
          (∑ k ∈ Finset.Icc 1 (m + 1),
              (-1 : ℂ) ^ (k - 1) * powerSum k (insert a S) f * elemSymm (m + 1 - k) (insert a S) f) =
          (∑ k ∈ Finset.Icc 1 (m + 1), (-1 : ℂ) ^ (k - 1) * powerSum k S f * elemSymm (m + 1 - k) S f) +
          c * (∑ k ∈ Finset.Icc 1 m, (-1 : ℂ) ^ (k - 1) * powerSum k S f * elemSymm (m - k) S f) +
          ((∑ k ∈ Finset.Icc 1 (m + 1), (-1 : ℂ) ^ (k - 1) * c ^ k * elemSymm (m + 1 - k) S f) +
            ∑ k ∈ Finset.Icc 1 m, (-1 : ℂ) ^ (k - 1) * c ^ (k + 1) * elemSymm (m - k) S f) := by
        rw [hIcc_split, Finset.sum_insert hnot_mem, Finset.sum_insert hnot_mem, Finset.sum_insert hnot_mem]
        simp only [Nat.sub_self, elemSymm_zero, hP, mul_one]
        have hbody :
            (∑ k ∈ Finset.Icc 1 m,
                (-1 : ℂ) ^ (k - 1) * (powerSum k S f + c ^ k) * elemSymm (m + 1 - k) (insert a S) f) =
            ∑ k ∈ Finset.Icc 1 m,
              ((-1 : ℂ) ^ (k - 1) * powerSum k S f * elemSymm (m + 1 - k) S f +
                c * ((-1 : ℂ) ^ (k - 1) * powerSum k S f * elemSymm (m - k) S f) +
                ((-1 : ℂ) ^ (k - 1) * c ^ k * elemSymm (m + 1 - k) S f +
                  (-1 : ℂ) ^ (k - 1) * c ^ (k + 1) * elemSymm (m - k) S f)) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hkle : k ≤ m := (Finset.mem_Icc.mp hk).2
          have hsub_ne : m + 1 - k ≠ 0 := by omega
          have hsub_pred : m + 1 - k - 1 = m - k := by omega
          rw [hE (m + 1 - k), ite_eq_right hsub_ne, hsub_pred, pow_succ]
          ring
        rw [hbody, Finset.mul_sum]
        simp only [Finset.sum_add_distrib]
        ring
      -- Telescope the `c ^ k` sums to `c * elemSymm m S f`.
      have htele :
          (∑ k ∈ Finset.Icc 1 (m + 1), (-1 : ℂ) ^ (k - 1) * c ^ k * elemSymm (m + 1 - k) S f) +
            (∑ k ∈ Finset.Icc 1 m, (-1 : ℂ) ^ (k - 1) * c ^ (k + 1) * elemSymm (m - k) S f) =
          c * elemSymm m S f := by
        have hI1 : Finset.Icc 1 (m + 1) = insert 1 (Finset.Icc 2 (m + 1)) := by
          ext k; simp only [mem_Icc, mem_insert]; omega
        rw [hI1, Finset.sum_insert (show 1 ∉ Finset.Icc 2 (m + 1) by simp)]
        have hshift :
            (∑ k ∈ Finset.Icc 1 m, (-1 : ℂ) ^ (k - 1) * c ^ (k + 1) * elemSymm (m - k) S f) =
            -(∑ j ∈ Finset.Icc 2 (m + 1), (-1 : ℂ) ^ (j - 1) * c ^ j * elemSymm (m + 1 - j) S f) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_nbij' (fun k => k + 1) (fun j => j - 1)
            (fun k hk => by
              have := Finset.mem_Icc.mp hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
            (fun j hj => by
              have := Finset.mem_Icc.mp hj; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
            (fun _ _ => by omega)
            (fun j hj => by have := Finset.mem_Icc.mp hj; omega)
            (fun k hk => by
              have h1 := (Finset.mem_Icc.mp hk).1
              have hsub1 : k + 1 - 1 = (k - 1) + 1 := by omega
              have hsub2 : m + 1 - (k + 1) = m - k := by omega
              rw [hsub1, hsub2, pow_succ]
              ring)
        rw [hshift]
        simp only [Nat.sub_self, pow_zero, one_mul, pow_one, Nat.add_sub_cancel]
        ring
      rw [hRHS_expand, htele, ← ih (m + 1), ← ih m, elemSymm_insert_succ ha]
      push_cast
      ring

/-- Inductive norm bound on elementary symmetric sums from power-sum bounds:
if `1 ≤ M`, `0 ≤ B`, and `∀ k ∈ Icc 1 a, ‖p_k‖ ≤ M * B^k`, then `‖e_a‖ ≤ M^a * B^a`. -/
theorem norm_elemSymm_le {α : Type*} [DecidableEq α] (S : Finset α) (f : α → ℂ)
    {M B : ℝ} (hM : 1 ≤ M) (hB : 0 ≤ B) :
    ∀ a : ℕ, (∀ k ∈ Finset.Icc 1 a, ‖powerSum k S f‖ ≤ M * B ^ k) →
      ‖elemSymm a S f‖ ≤ M ^ a * B ^ a := by
  intro a
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    intro hp
    cases a with
    | zero => simp [elemSymm_zero]
    | succ a =>
      have hnew := newton_elemSymm S f (a + 1)
      have ha_pos : (0 : ℝ) < ((a + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos a)
      have hnorm_lhs : ((a + 1 : ℕ) : ℝ) * ‖elemSymm (a + 1) S f‖ =
          ‖((a + 1 : ℕ) : ℂ) * elemSymm (a + 1) S f‖ := by
        rw [norm_mul, Complex.norm_natCast]
      have hbound : ‖((a + 1 : ℕ) : ℂ) * elemSymm (a + 1) S f‖ ≤
          ((a + 1 : ℕ) : ℝ) * (M ^ (a + 1) * B ^ (a + 1)) := by
        rw [hnew]
        calc
          ‖∑ k ∈ Finset.Icc 1 (a + 1),
              (-1 : ℂ) ^ (k - 1) * powerSum k S f * elemSymm (a + 1 - k) S f‖
            ≤ ∑ k ∈ Finset.Icc 1 (a + 1),
                ‖(-1 : ℂ) ^ (k - 1) * powerSum k S f * elemSymm (a + 1 - k) S f‖ := norm_sum_le _ _
          _ ≤ ∑ _k ∈ Finset.Icc 1 (a + 1), (M ^ (a + 1) * B ^ (a + 1)) := by
              refine Finset.sum_le_sum fun k hk => ?_
              have hk1 := (Finset.mem_Icc.mp hk).1
              have hka := (Finset.mem_Icc.mp hk).2
              rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
              have hpk := hp k hk
              have hek : ‖elemSymm (a + 1 - k) S f‖ ≤ M ^ (a + 1 - k) * B ^ (a + 1 - k) :=
                ih (a + 1 - k) (by omega) fun j hj => hp j (Finset.mem_Icc.mpr
                  ⟨(Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2.trans (by omega)⟩)
              calc
                ‖powerSum k S f‖ * ‖elemSymm (a + 1 - k) S f‖
                  ≤ (M * B ^ k) * (M ^ (a + 1 - k) * B ^ (a + 1 - k)) :=
                    mul_le_mul hpk hek (norm_nonneg _) (by positivity)
                _ = (M ^ (1 + (a + 1 - k))) * (B ^ (k + (a + 1 - k))) := by
                    rw [pow_add, pow_add, pow_one]; ring
                _ = M ^ (1 + (a + 1 - k)) * B ^ (a + 1) := by
                    rw [show k + (a + 1 - k) = a + 1 by omega]
                _ ≤ M ^ (a + 1) * B ^ (a + 1) :=
                    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM (by omega)) (pow_nonneg hB _)
          _ = ((Finset.Icc 1 (a + 1)).card : ℝ) * (M ^ (a + 1) * B ^ (a + 1)) := by simp
          _ = ((a + 1 : ℕ) : ℝ) * (M ^ (a + 1) * B ^ (a + 1)) := by
              rw [Nat.card_Icc]; simp
      rw [← hnorm_lhs] at hbound
      exact le_of_mul_le_mul_left hbound ha_pos

/-! ### `TopGroup F 0` Triviality and Non-Principal Character Bounds via `HayesWeilRHAll` -/

omit [Fintype F] in
theorem topGroup_zero_eq_one (u : TopGroup F 0) : u = 1 := by
  apply Subtype.ext; apply Units.ext
  obtain ⟨p, hp⟩ := residue_surjective ((X : F[X]) ^ (0 + 1)) (u.1 : ResidueRing ((X : F[X]) ^ (0 + 1)))
  have hconst : topConstant (F := F) 0 (u.1 : ResidueRing ((X : F[X]) ^ (0 + 1))) = 1 :=
    congrArg Units.val u.2
  rw [← hp, topConstant_residue] at hconst
  have hdvd : (X : F[X]) ^ (0 + 1) ∣ p - 1 := by
    simp [X_dvd_iff, hconst]
  have hres : residue ((X : F[X]) ^ (0 + 1)) p = 1 := by
    rw [← map_one (residue ((X : F[X]) ^ (0 + 1)))]
    exact residue_eq_iff.mpr hdvd
  exact hp.symm.trans hres

omit [Fintype F] in
/-- At `h = 0`, `labelOfDegree Q 0 n Y = ⟨bottomLabel hQh, 1⟩ ↔ Q ∣ Y - h`. -/
theorem labelOfDegree_zero_eq_iff {Q h : F[X]} {n : ℕ} (hQh : IsCoprime Q h) (Y : ReducedAt Q n) :
    labelOfDegree Q 0 n Y = ⟨bottomLabel hQh, 1⟩ ↔ Q ∣ Y.1.1 - h := by
  constructor
  · intro heq
    have hbot := congrArg (fun z : RayGroup Q 0 => (z.1 : ResidueRing Q)) heq
    simp only [labelOfDegree_bottom, bottomLabel_val] at hbot
    exact residue_eq_iff.mp hbot
  · intro hdvd
    apply Prod.ext
    · apply Units.ext
      simp only [labelOfDegree_bottom, bottomLabel_val]
      exact residue_eq_iff.mpr hdvd
    · exact topGroup_zero_eq_one _

/-- Non-principal Dirichlet character sum over `roughFiber Q n y m` via `HayesWeilRHAll`
and Newton's identities: `‖∑_{Y ∈ roughFiber Q n y m} χ(Y)‖ ≤ (deg Q + q)^{m.parts.card} * √q ^ n`. -/
theorem norm_sum_roughFiber_char_le (hq : 3 ≤ Fintype.card F) {Q : F[X]} (hQm : Q.Monic)
    {n y : ℕ} (m : Nat.Partition n) (hm : m ∈ roughPartitions n y)
    {ψ : AddChar (Additive (RayGroup Q 0)) ℂ} (hψ : ψ ≠ 0) :
    let χ : RayGroup Q 0 →* ℂ := rayCharOfAddChar (G := RayGroup Q 0) ψ
    ‖∑ X ∈ roughFiber Q n y m, rayPrimeValue Q χ X.1‖ ≤
      ((Q.natDegree : ℝ) + (Fintype.card F : ℝ)) ^ m.parts.card *
        (Real.sqrt (Fintype.card F : ℝ)) ^ n := by
  dsimp only
  have : Fintype (RayGroup Q 0) := rayGroupFintype hQm 0
  let χ : RayGroup Q 0 →* ℂ := rayCharOfAddChar (G := RayGroup Q 0) ψ
  have hχne : χ ≠ 1 := mt (rayCharOfAddChar_eq_one_iff (G := RayGroup Q 0) ψ).mp hψ
  let q : ℝ := (Fintype.card F : ℝ)
  have hq3 : (3 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast hq
  have hqpos : 0 < q := by linarith
  have hsq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hqpos
  have hsq_ge1 : 1 ≤ Real.sqrt q := by
    have h1 : (1 : ℝ) ^ 2 ≤ q := by norm_num; linarith
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq zero_le_one] at h2
  have hχ_norm : ∀ P : F[X], ‖rayPrimeValue Q χ P‖ ≤ 1 := fun P => by
    unfold rayPrimeValue
    split_ifs
    · change ‖ψ _‖ ≤ 1
      rw [ψ.norm_apply]
    · simp
  have hmult : ∀ a b : F[X], a.Monic → b.Monic → IsCoprime Q a → IsCoprime Q b →
      rayPrimeValue Q χ (a * b) = rayPrimeValue Q χ a * rayPrimeValue Q χ b := by
    intro a b ham hbm hac hbc
    unfold rayPrimeValue
    rw [dite_eq_left ⟨ham.mul hbm, hac.mul_right hbc⟩, dite_eq_left ⟨ham, hac⟩, dite_eq_left ⟨hbm, hbc⟩]
    change χ (rayLabel Q 0 (⟨a, ham, hac⟩ * ⟨b, hbm, hbc⟩)) = _
    rw [map_mul, map_mul]
  have hone : rayPrimeValue Q χ 1 = 1 := by
    unfold rayPrimeValue
    rw [dite_eq_left ⟨monic_one, isCoprime_one_right⟩]
    change χ (rayLabel Q 0 1) = 1
    rw [map_one, map_one]
  rw [sum_roughFiber_mul_hom Q n y m hm (rayPrimeValue Q χ) hone hmult]
  have hM1 : (1 : ℝ) ≤ (Q.natDegree : ℝ) + q := by linarith [Nat.cast_nonneg (α := ℝ) Q.natDegree]
  -- Bound each degree factor `j ∈ m.parts.toFinset` using Newton's identity.
  have hdeg_bd : ∀ j ∈ m.parts.toFinset,
      ‖elemSymm (m.parts.count j) (reducedPrimesAt Q j) (rayPrimeValue Q χ)‖ ≤
        ((Q.natDegree : ℝ) + q) ^ (m.parts.count j) *
          ((Real.sqrt q) ^ j) ^ (m.parts.count j) := by
    intro j hj
    have hjpos : 0 < j := m.parts_pos (Multiset.mem_toFinset.mp hj)
    have hjR : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hjpos
    refine norm_elemSymm_le (reducedPrimesAt Q j) (rayPrimeValue Q χ) hM1 (pow_nonneg hsq_pos.le j)
      (m.parts.count j) fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    rcases eq_or_lt_of_le hk1 with rfl | hk2
    · -- `k = 1`: use `HayesWeilRHAll.classicalHayesWeilRH_all` on `rayPrimeMoment Q χ j`.
      rw [pow_one]
      have hmom := norm_rayPrimeMoment_le_of_mixed_root_bound hQm hjpos hψ
      -- Split `rayPrimeMoment Q χ j` into `k = 0` (`j * powerSum 1`) and proper prime powers (`k ≥ 1`).
      have hsplit : rayPrimeMoment Q χ j =
          (j : ℂ) * powerSum 1 (reducedPrimesAt Q j) (rayPrimeValue Q χ) +
            ∑ P ∈ reducedPrimesThrough Q j, ∑ r ∈ (Finset.range j).erase 0,
              if (r + 1) * P.natDegree = j then (P.natDegree : ℂ) * rayPrimeValue Q χ P ^ (r + 1) else 0 := by
        unfold rayPrimeMoment
        have h0mem : 0 ∈ Finset.range j := Finset.mem_range.mpr hjpos
        have hinner : ∀ P ∈ reducedPrimesThrough Q j,
            (∑ r ∈ Finset.range j,
              if (r + 1) * P.natDegree = j then (P.natDegree : ℂ) * rayPrimeValue Q χ P ^ (r + 1) else 0) =
            (if P.natDegree = j then (j : ℂ) * rayPrimeValue Q χ P else 0) +
            (∑ r ∈ (Finset.range j).erase 0,
              if (r + 1) * P.natDegree = j then (P.natDegree : ℂ) * rayPrimeValue Q χ P ^ (r + 1) else 0) := by
          intro P _
          rw [← Finset.add_sum_erase _ _ h0mem]
          congr 1
          simp only [zero_add, one_mul, pow_one]
          split_ifs with hdeg
          · rw [hdeg]
          · rfl
        rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
        congr 1
        unfold powerSum
        rw [Finset.mul_sum, ← Finset.sum_filter]
        have hfilt : (reducedPrimesThrough Q j).filter (fun P => P.natDegree = j) = reducedPrimesAt Q j := by
          ext P
          simp only [Finset.mem_filter, mem_reducedPrimesThrough, mem_reducedPrimesAt]
          constructor
          · rintro ⟨⟨hm, hi, _, hc⟩, rfl⟩; exact ⟨hm, rfl, hi, hc⟩
          · rintro ⟨hm, rfl, hi, hc⟩; exact ⟨⟨hm, hi, le_rfl, hc⟩, rfl⟩
        rw [hfilt]
        refine Finset.sum_congr rfl fun _ _ => by rw [pow_one]
      -- Bound the proper prime-power tail by `q^(j/2 + 1) ≤ q * (Real.sqrt q)^j`.
      have htail :
          ‖∑ P ∈ reducedPrimesThrough Q j, ∑ r ∈ (Finset.range j).erase 0,
              if (r + 1) * P.natDegree = j then
                (P.natDegree : ℂ) * rayPrimeValue Q χ P ^ (r + 1)
              else 0‖ ≤ q * (Real.sqrt q) ^ j := by
        have hnorm_le :
            ‖∑ P ∈ reducedPrimesThrough Q j, ∑ r ∈ (Finset.range j).erase 0,
                if (r + 1) * P.natDegree = j then
                  (P.natDegree : ℂ) * rayPrimeValue Q χ P ^ (r + 1)
                else 0‖ ≤
              ∑ P ∈ (smallPrimes (F := F) (j / 2)), (P.natDegree : ℝ) := by
          calc
            _ ≤ ∑ P ∈ reducedPrimesThrough Q j,
                  ‖∑ r ∈ (Finset.range j).erase 0,
                    if (r + 1) * P.natDegree = j then
                      (P.natDegree : ℂ) * rayPrimeValue Q χ P ^ (r + 1)
                    else 0‖ := norm_sum_le _ _
            _ ≤ ∑ P ∈ reducedPrimesThrough Q j,
                  if P.natDegree ≤ j / 2 then (P.natDegree : ℝ) else 0 := by
                refine Finset.sum_le_sum fun P hP => ?_
                have hPpos : 0 < P.natDegree := (mem_reducedPrimesThrough.mp hP).2.1.natDegree_pos
                by_cases hle : P.natDegree ≤ j / 2
                · rw [ite_eq_left hle]
                  by_cases hdvd : P.natDegree ∣ j
                  · let r₀ := j / P.natDegree - 1
                    have hr0_eq : (r₀ + 1) * P.natDegree = j := by
                      have hq_ge : 2 ≤ j / P.natDegree :=
                        (Nat.le_div_iff_mul_le hPpos).mpr (by omega)
                      rw [show r₀ + 1 = j / P.natDegree by dsimp only [r₀]; omega]
                      exact Nat.div_mul_cancel hdvd
                    have hsum_eq :
                        (∑ r ∈ (Finset.range j).erase 0,
                          if (r + 1) * P.natDegree = j then
                            (P.natDegree : ℂ) * rayPrimeValue Q χ P ^ (r + 1)
                          else 0) =
                        if r₀ ∈ (Finset.range j).erase 0 then
                          (P.natDegree : ℂ) * rayPrimeValue Q χ P ^ (r₀ + 1)
                        else 0 := by
                      by_cases hr0 : r₀ ∈ (Finset.range j).erase 0
                      · rw [ite_eq_left hr0, Finset.sum_eq_single r₀]
                        · rw [ite_eq_left hr0_eq]
                        · intro r _ hne
                          rw [ite_eq_right]
                          intro heq
                          apply hne
                          have : r + 1 = r₀ + 1 := Nat.eq_of_mul_eq_mul_right hPpos (heq.trans hr0_eq.symm)
                          omega
                        · intro h; exact absurd hr0 h
                      · rw [ite_eq_right hr0]
                        refine Finset.sum_eq_zero fun r hr => ?_
                        rw [ite_eq_right]
                        intro heq
                        have : r + 1 = r₀ + 1 := Nat.eq_of_mul_eq_mul_right hPpos (heq.trans hr0_eq.symm)
                        exact hr0 (show r = r₀ by omega ▸ hr)
                    rw [hsum_eq]
                    split_ifs
                    · rw [norm_mul, Complex.norm_natCast, norm_pow]
                      exact mul_le_of_le_one_right (Nat.cast_nonneg _)
                        (pow_le_one₀ (norm_nonneg _) (hχ_norm P))
                    · simp
                  · rw [Finset.sum_eq_zero]
                    · simp
                    · intro r _
                      rw [ite_eq_right]
                      intro heq
                      exact hdvd ⟨r + 1, by linarith⟩
                · rw [ite_eq_right hle, Finset.sum_eq_zero]
                  · simp
                  · intro r hr
                    have hr1 : 1 ≤ r := by
                      have := (Finset.mem_erase.mp hr).1; omega
                    rw [ite_eq_right]
                    intro heq
                    have : 2 * P.natDegree ≤ (r + 1) * P.natDegree :=
                      Nat.mul_le_mul_right _ (by omega)
                    omega
            _ = ∑ P ∈ (reducedPrimesThrough Q j).filter (fun P => P.natDegree ≤ j / 2), (P.natDegree : ℝ) := by
                rw [Finset.sum_filter]
            _ ≤ ∑ P ∈ smallPrimes (F := F) (j / 2), (P.natDegree : ℝ) := by
                refine Finset.sum_le_sum_of_subset_of_nonneg (fun P hP => ?_) fun _ _ _ => Nat.cast_nonneg _
                obtain ⟨hP1, hP2⟩ := Finset.mem_filter.mp hP
                obtain ⟨hPm, hPi, _, _⟩ := mem_reducedPrimesThrough.mp hP1
                exact mem_smallPrimes.mpr ⟨hPm, hPi, hP2⟩
        have hsmall_le : (∑ P ∈ smallPrimes (F := F) (j / 2), (P.natDegree : ℝ)) ≤ q ^ (j / 2 + 1) := by
          have hpart : smallPrimes (F := F) (j / 2) =
              (Finset.Icc 1 (j / 2)).biUnion (primesAtDegree (F := F)) := by
            ext p
            simp only [mem_smallPrimes, mem_biUnion, mem_Icc, mem_primesAtDegree_iff]
            constructor
            · rintro ⟨hm, hi, hle⟩; exact ⟨p.natDegree, ⟨hi.natDegree_pos, hle⟩, hm, rfl, hi⟩
            · rintro ⟨d, ⟨_, hle⟩, hm, rfl, hi⟩; exact ⟨hm, hi, hle⟩
          rw [hpart, Finset.sum_biUnion]
          · have hnat : (∑ d ∈ Finset.Icc 1 (j / 2), ∑ P ∈ primesAtDegree (F := F) d, P.natDegree) ≤
                Fintype.card F ^ (j / 2 + 1) := by
              calc
                (∑ d ∈ Finset.Icc 1 (j / 2), ∑ P ∈ primesAtDegree (F := F) d, P.natDegree)
                  = ∑ d ∈ Finset.Icc 1 (j / 2), Nat.card (P F d) * d := by
                    refine Finset.sum_congr rfl fun d _ => ?_
                    have hc : ∀ P ∈ primesAtDegree (F := F) d, P.natDegree = d := fun P hP =>
                      (mem_primesAtDegree_iff.mp hP).2.1
                    rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul,
                      card_primesAtDegree_eq_card_P]
                _ ≤ ∑ d ∈ Finset.Icc 1 (j / 2), Fintype.card F ^ d :=
                    Finset.sum_le_sum fun d hd =>
                      DswCubicOT.MinimalPrimeStrip.card_monic_primes_mul_degree_le d (Finset.mem_Icc.mp hd).1
                _ ≤ Fintype.card F ^ (j / 2 + 1) := by
                    have hg := twice_geom_sum_le (Fintype.card F) (j / 2) hq
                    omega
            dsimp only [q]
            exact_mod_cast hnat
          · intro d₁ _ d₂ _ hne
            change Disjoint _ _; rw [Finset.disjoint_left]
            intro p hp₁ hp₂
            exact hne ((mem_primesAtDegree_iff.mp hp₁).2.1.symm.trans (mem_primesAtDegree_iff.mp hp₂).2.1)
        have hpow_le : q ^ (j / 2 + 1) ≤ q * (Real.sqrt q) ^ j := by
          rw [pow_succ, mul_comm _ q]
          refine mul_le_mul_of_nonneg_left ?_ hqpos.le
          have hsq2 : (Real.sqrt q) ^ 2 = q := Real.sq_sqrt hqpos.le
          rw [show q ^ (j / 2) = (Real.sqrt q) ^ (2 * (j / 2)) by rw [pow_mul, hsq2]]
          exact pow_le_pow_right₀ hsq_ge1 (Nat.mul_div_le j 2)
        exact hnorm_le.trans (hsmall_le.trans hpow_le)
      have hmul_bd : (j : ℝ) * ‖powerSum 1 (reducedPrimesAt Q j) (rayPrimeValue Q χ)‖ ≤
          ((Q.natDegree : ℝ) + q) * (Real.sqrt q) ^ j := by
        have h1 : (j : ℂ) * powerSum 1 (reducedPrimesAt Q j) (rayPrimeValue Q χ) =
            rayPrimeMoment Q χ j -
              ∑ P ∈ reducedPrimesThrough Q j, ∑ r ∈ (Finset.range j).erase 0,
                if (r + 1) * P.natDegree = j then
                  (P.natDegree : ℂ) * rayPrimeValue Q χ P ^ (r + 1)
                else 0 := by
          linear_combination -hsplit
        have h2 : (j : ℝ) * ‖powerSum 1 (reducedPrimesAt Q j) (rayPrimeValue Q χ)‖ =
            ‖(j : ℂ) * powerSum 1 (reducedPrimesAt Q j) (rayPrimeValue Q χ)‖ := by
          rw [norm_mul, Complex.norm_natCast]
        rw [h2, h1]
        have htri := norm_sub_le (rayPrimeMoment Q χ j)
          (∑ P ∈ reducedPrimesThrough Q j, ∑ r ∈ (Finset.range j).erase 0,
            if (r + 1) * P.natDegree = j then
              (P.natDegree : ℂ) * rayPrimeValue Q χ P ^ (r + 1)
            else 0)
        linarith
      have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hjpos
      have hge : ‖powerSum 1 (reducedPrimesAt Q j) (rayPrimeValue Q χ)‖ ≤
          (j : ℝ) * ‖powerSum 1 (reducedPrimesAt Q j) (rayPrimeValue Q χ)‖ :=
        le_mul_of_one_le_left (norm_nonneg _) hj1
      exact hge.trans hmul_bd
    · -- `k ≥ 2`: trivial bound `‖p_k‖ ≤ |reducedPrimesAt Q j| ≤ q^j = (√q)^{2j} ≤ (deg Q + q) * (√q)^{kj}`.
      unfold powerSum
      have hcard_le : ((reducedPrimesAt Q j).card : ℝ) ≤ q ^ j := by
        have h1 : (reducedPrimesAt Q j).card ≤ Nat.card (P F j) := by
          rw [← card_primesAtDegree_eq_card_P (F := F) j]
          exact Finset.card_le_card (Finset.filter_subset _ _)
        have h2 : Nat.card (P F j) ≤ Fintype.card F ^ j :=
          (Nat.le_mul_of_pos_right _ hjpos).trans
            (DswCubicOT.MinimalPrimeStrip.card_monic_primes_mul_degree_le j hjpos)
        dsimp only [q]; exact_mod_cast h1.trans h2
      have hpow_le : q ^ j ≤ ((Real.sqrt q) ^ j) ^ k := by
        have hsq2 : (Real.sqrt q) ^ 2 = q := Real.sq_sqrt hqpos.le
        rw [show q ^ j = (Real.sqrt q) ^ (2 * j) by rw [pow_mul, hsq2], ← pow_mul, mul_comm j k]
        exact pow_le_pow_right₀ hsq_ge1 (Nat.mul_le_mul_right j hk2)
      calc
        ‖∑ x ∈ reducedPrimesAt Q j, rayPrimeValue Q χ x ^ k‖
          ≤ ∑ x ∈ reducedPrimesAt Q j, ‖rayPrimeValue Q χ x ^ k‖ := norm_sum_le _ _
        _ ≤ ∑ _x ∈ reducedPrimesAt Q j, (1 : ℝ) := by
            refine Finset.sum_le_sum fun x _ => ?_
            rw [norm_pow]
            exact pow_le_one₀ (norm_nonneg _) (hχ_norm x)
        _ = ((reducedPrimesAt Q j).card : ℝ) := by simp
        _ ≤ q ^ j := hcard_le
        _ ≤ ((Real.sqrt q) ^ j) ^ k := hpow_le
        _ ≤ ((Q.natDegree : ℝ) + q) * ((Real.sqrt q) ^ j) ^ k :=
            le_mul_of_one_le_left (by positivity) hM1
  -- Multiply the degree-by-degree bounds over `j ∈ m.parts.toFinset`.
  calc
    ‖∏ j ∈ m.parts.toFinset,
        ∑ S ∈ (reducedPrimesAt Q j).powersetCard (m.parts.count j), ∏ p ∈ S, rayPrimeValue Q χ p‖
      = ∏ j ∈ m.parts.toFinset,
          ‖elemSymm (m.parts.count j) (reducedPrimesAt Q j) (rayPrimeValue Q χ)‖ := by
        rw [norm_prod]; rfl
    _ ≤ ∏ j ∈ m.parts.toFinset,
          (((Q.natDegree : ℝ) + q) ^ (m.parts.count j) * ((Real.sqrt q) ^ j) ^ (m.parts.count j)) :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) hdeg_bd
    _ = (∏ j ∈ m.parts.toFinset, ((Q.natDegree : ℝ) + q) ^ (m.parts.count j)) *
          (∏ j ∈ m.parts.toFinset, ((Real.sqrt q) ^ j) ^ (m.parts.count j)) :=
        Finset.prod_mul_distrib
    _ = ((Q.natDegree : ℝ) + q) ^ m.parts.card * (Real.sqrt q) ^ n := by
        congr 1
        · rw [Finset.prod_pow_eq_pow_sum, Multiset.toFinset_sum_count_eq]
        · have h1 : (∏ j ∈ m.parts.toFinset, ((Real.sqrt q) ^ j) ^ (m.parts.count j)) =
              ∏ j ∈ m.parts.toFinset, (Real.sqrt q) ^ (m.parts.count j * j) := by
            refine Finset.prod_congr rfl fun j _ => by rw [← pow_mul, mul_comm]
          rw [h1, Finset.prod_pow_eq_pow_sum]
          congr 1
          calc
            ∑ j ∈ m.parts.toFinset, m.parts.count j * j = m.parts.sum := by
              simpa [smul_eq_mul] using (Finset.sum_multiset_count m.parts).symm
            _ = n := m.parts_sum

/-- **Unconditional AP Equidistribution of Arbitrary Bounded `y`-Rough Type Functions**
(powered by `HayesWeilRHAll.classicalHayesWeilRH_all` + Newton's identities):
For `q ≥ 3`, `0 < κ < 1`, `n > 0`, `y = roughCutoff κ n`, any monic `Q` with `deg Q ≤ n` and
`IsCoprime Q h`, and any degree-type function `g : Multiset ℕ → ℝ` bounded by `M_g` on
`roughPartitions n y`, the AP sum `∑_{Y ∈ Rough F n y, Q ∣ Y - h} g(factorDegreeType Y)`
matches `(1 / φ(Q)) * (q^n / n) * modelMeasure κ n g` up to the explicit fiber-count error
plus `M_g * (n + 1)^R * (n + q)^R * √q^n` (where `R = ⌊1/κ⌋`). -/
theorem abs_ap_roughType_sum_sub_main_le (hq : 3 ≤ Fintype.card F)
    {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) {n : ℕ} (hn : 0 < n)
    {Q h : F[X]} (hQm : Q.Monic) (hQdeg : Q.natDegree ≤ n) (hQh : IsCoprime Q h)
    (g : Multiset ℕ → ℝ) {M_g : ℝ} (hMg0 : 0 ≤ M_g)
    (hgB : ∀ m ∈ roughPartitions n (roughCutoff κ n), |g m.parts| ≤ M_g)
    (hδ1 : ((Fintype.card F : ℝ) + 2 * (n : ℝ) ^ 2) /
        (Real.sqrt (Fintype.card F : ℝ)) ^ (roughCutoff κ n + 1) ≤ 1) :
    let y := roughCutoff κ n
    let q : ℝ := (Fintype.card F : ℝ)
    let R : ℕ := Nat.floor (1 / κ)
    let δ₀ : ℝ := (q + 2 * (n : ℝ) ^ 2) / (Real.sqrt q) ^ (y + 1)
    |(∑ A : M F n, if A.1 ∈ Rough F n y ∧ Q ∣ A.1 - h then g (AsymmetricRough.factorDegreeType A.1) else 0) -
      (Nat.card (RayGroup Q 0) : ℝ)⁻¹ * ((q ^ n / (n : ℝ)) * modelMeasure κ n g)| ≤
      (Nat.card (RayGroup Q 0) : ℝ)⁻¹ * ((q ^ n / (n : ℝ)) * modelMeasure κ n (fun m => |g m|)) *
          ((R : ℝ) * δ₀) +
        M_g * ((n + 1 : ℝ) ^ R * ((n : ℝ) + q) ^ R * (Real.sqrt q) ^ n) := by
  dsimp only
  set y := roughCutoff κ n
  let q : ℝ := (Fintype.card F : ℝ)
  set R := Nat.floor (1 / κ)
  let δ₀ : ℝ := (q + 2 * (n : ℝ) ^ 2) / (Real.sqrt q) ^ (y + 1)
  let G := RayGroup Q 0
  have : Fintype G := rayGroupFintype hQm 0
  have : Fintype (AddChar (Additive G) ℂ) := AddChar.instFintype (Additive G) ℂ
  have hGcard_pos : 0 < Fintype.card G := Fintype.card_pos
  have hGcard_R : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr hGcard_pos
  have hGcard_eq : (Nat.card G : ℝ) = (Fintype.card G : ℝ) := by
    rw [Nat.card_eq_fintype_card]
  have hq3 : (3 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast hq
  have hqpos : 0 < q := by linarith
  have hsq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hqpos
  -- Step 1: Partition the outer sum over `m ∈ roughPartitions n y`.
  have hpart_sum :
      (∑ A : M F n, if A.1 ∈ Rough F n y ∧ Q ∣ A.1 - h then g (AsymmetricRough.factorDegreeType A.1) else 0) =
        ∑ m ∈ roughPartitions n y,
          g m.parts * ((roughFiber Q n y m).filter fun A => Q ∣ A.1 - h).card := by
    have hdisj : (roughPartitions n y : Set (Nat.Partition n)).PairwiseDisjoint
        (fun m => (roughFiber Q n y m).filter fun A => Q ∣ A.1 - h) := by
      intro m₁ _ m₂ _ hne
      change Disjoint _ _; rw [Finset.disjoint_left]
      intro A h1 h2
      have hf1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.2.1
      have hf2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2.2.1
      exact hne (Nat.Partition.ext (hf1.symm.trans hf2))
    have hbiU : (roughPartitions n y).biUnion (fun m => (roughFiber Q n y m).filter fun A => Q ∣ A.1 - h) =
        Finset.univ.filter fun A : M F n => A.1 ∈ Rough F n y ∧ Q ∣ A.1 - h := by
      ext A
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, roughFiber]
      constructor
      · rintro ⟨m, _, ⟨hR, _, _⟩, hdvd⟩; exact ⟨hR, hdvd⟩
      · rintro ⟨hR, hdvd⟩
        have hcopA : IsCoprime Q A.1 := by
          obtain ⟨u, v, huv⟩ := hQh
          obtain ⟨k, hk⟩ := hdvd
          refine ⟨u - v * k, v, ?_⟩
          linear_combination huv + v * hk
        let m : Nat.Partition n :=
          ⟨AsymmetricRough.factorDegreeType A.1,
            fun hi => factorDegreeType_pos_of_rough hR _ hi,
            factorDegreeType_sum_of_rough hR⟩
        refine ⟨m, mem_roughPartitions.mpr (factorDegreeType_gt_of_rough hR), ⟨hR, rfl, hcopA⟩, hdvd⟩
    rw [← Finset.sum_filter, ← hbiU, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hcongr : ∀ A ∈ (roughFiber Q n y m).filter (fun A => Q ∣ A.1 - h),
        g (AsymmetricRough.factorDegreeType A.1) = g m.parts := fun A hA => by
      rw [(Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).2.2.1]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, mul_comm]
  -- Step 2: For each `m ∈ roughPartitions n y`, evaluate `((roughFiber Q n y m).filter (Q ∣ · - h)).card`
  -- via character orthogonality on `G = RayGroup Q 0`.
  have hfiber_ap : ∀ m ∈ roughPartitions n y,
      |(((roughFiber Q n y m).filter fun A => Q ∣ A.1 - h).card : ℝ) -
        (Fintype.card G : ℝ)⁻¹ * ((roughFiber Q n y m).card : ℝ)| ≤
      ((n : ℝ) + q) ^ R * (Real.sqrt q) ^ n := by
    intro m hm
    let g₀ : G := ⟨bottomLabel hQh, 1⟩
    have horth : ((Fintype.card G : ℂ) *
        (((roughFiber Q n y m).filter fun A => Q ∣ A.1 - h).card : ℂ)) =
        ∑ ψ : AddChar (Additive G) ℂ,
          rayCharOfAddChar (G := G) ψ g₀⁻¹ *
            ∑ A ∈ roughFiber Q n y m, rayPrimeValue Q (rayCharOfAddChar (G := G) ψ) A.1 := by
      have h1 :
          (∑ ψ : AddChar (Additive G) ℂ,
            rayCharOfAddChar (G := G) ψ g₀⁻¹ *
              ∑ A ∈ roughFiber Q n y m, rayPrimeValue Q (rayCharOfAddChar (G := G) ψ) A.1) =
          ∑ A ∈ roughFiber Q n y m,
            ∑ ψ : AddChar (Additive G) ℂ,
              rayCharOfAddChar (G := G) ψ g₀⁻¹ * rayPrimeValue Q (rayCharOfAddChar (G := G) ψ) A.1 := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      rw [h1]
      have hpt : ∀ A ∈ roughFiber Q n y m,
          (∑ ψ : AddChar (Additive G) ℂ,
              rayCharOfAddChar (G := G) ψ g₀⁻¹ * rayPrimeValue Q (rayCharOfAddChar (G := G) ψ) A.1) =
            if Q ∣ A.1 - h then (Fintype.card G : ℂ) else 0 := by
        intro A hA
        have hcopA : IsCoprime Q A.1 := (Finset.mem_filter.mp hA).2.2.2
        have hterm : ∀ ψ : AddChar (Additive G) ℂ,
            rayCharOfAddChar (G := G) ψ g₀⁻¹ * rayPrimeValue Q (rayCharOfAddChar (G := G) ψ) A.1 =
              rayCharOfAddChar (G := G) ψ (labelOfDegree Q 0 n ⟨A, hcopA⟩ * g₀⁻¹) := by
          intro ψ
          rw [rayPrimeValue, dite_eq_left ⟨A.2.1, hcopA⟩, map_mul, mul_comm]
          rfl
        rw [Finset.sum_congr rfl (fun ψ _ => hterm ψ), ← labelOfDegree_zero_eq_iff hQh ⟨A, hcopA⟩]
        convert sum_rayChars_eq_ite (G := G) (labelOfDegree Q 0 n ⟨A, hcopA⟩) g₀
      rw [Finset.sum_congr rfl hpt, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    -- Peel off `ψ = 0` (`χ = 1`).
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : AddChar (Additive G) ℂ))] at horth
    have hzero_term :
        rayCharOfAddChar (G := G) (0 : AddChar (Additive G) ℂ) g₀⁻¹ *
          ∑ A ∈ roughFiber Q n y m, rayPrimeValue Q (rayCharOfAddChar (G := G) (0 : AddChar (Additive G) ℂ)) A.1 =
        ((roughFiber Q n y m).card : ℂ) := by
      simp only [rayCharOfAddChar_zero, MonoidHom.one_apply, one_mul]
      have h1 : ∀ A ∈ roughFiber Q n y m, rayPrimeValue Q (1 : G →* ℂ) A.1 = 1 := fun A hA => by
        rw [rayPrimeValue, dite_eq_left ⟨A.2.1, (Finset.mem_filter.mp hA).2.2.2⟩, MonoidHom.one_apply]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hzero_term] at horth
    have hdiffC :
        (Fintype.card G : ℂ) * (((roughFiber Q n y m).filter fun A => Q ∣ A.1 - h).card : ℂ) -
          ((roughFiber Q n y m).card : ℂ) =
        ∑ ψ ∈ Finset.univ.erase (0 : AddChar (Additive G) ℂ),
          rayCharOfAddChar (G := G) ψ g₀⁻¹ *
            ∑ A ∈ roughFiber Q n y m, rayPrimeValue Q (rayCharOfAddChar (G := G) ψ) A.1 := by
      linear_combination horth
    have hcard_m_le : m.parts.card ≤ R := by
      have hy_eq : y = Nat.floor (κ * (n : ℝ)) := roughCutoff_eq_floor hκ1 hn
      have hmul : m.parts.card * (y + 1) ≤ n := by
        have h1 : m.parts.card * (y + 1) = (m.parts.map fun _ => y + 1).sum := by simp
        have h2 : ∀ s : Multiset ℕ, (∀ d ∈ s, y + 1 ≤ d) → (s.map fun _ => y + 1).sum ≤ s.sum := by
          intro s
          induction s using Multiset.induction_on with
          | empty => simp
          | cons a s ih =>
            intro h'
            rw [Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons]
            exact Nat.add_le_add (h' a (Multiset.mem_cons_self _ _))
              (ih fun d hd => h' d (Multiset.mem_cons_of_mem hd))
        exact h1.le.trans ((h2 m.parts (fun d hd => mem_roughPartitions.mp hm d hd)).trans_eq m.parts_sum)
      have hlt : κ * (n : ℝ) < (y : ℝ) + 1 := by rw [hy_eq]; exact Nat.lt_floor_add_one _
      have hmulR : (m.parts.card : ℝ) * ((y : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast hmul
      have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hc : (m.parts.card : ℝ) ≤ 1 / κ := by
        rw [le_div_iff₀ hκ0]
        have h1 : (m.parts.card : ℝ) * (κ * (n : ℝ)) ≤ (n : ℝ) :=
          (mul_le_mul_of_nonneg_left hlt.le (Nat.cast_nonneg _)).trans hmulR
        nlinarith
      exact (Nat.le_floor_iff (by positivity)).mpr hc
    have hS_card : ((Finset.univ.erase (0 : AddChar (Additive G) ℂ)).card : ℝ) ≤ (Fintype.card G : ℝ) := by
      have hdual_card : Fintype.card (AddChar (Additive G) ℂ) = Fintype.card G := by
        have h1 := sum_rayChars_eq_ite (G := G) 1 1
        simp only [inv_one, mul_one, map_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ite_true] at h1
        have h2 : @Fintype.card (AddChar (Additive G) ℂ) (AddChar.instFintype (Additive G) ℂ) =
            Fintype.card G := by exact_mod_cast h1
        convert h2
      have h1 : (Finset.univ.erase (0 : AddChar (Additive G) ℂ)).card ≤ Fintype.card G :=
        (Finset.card_le_univ _).trans_eq hdual_card
      exact_mod_cast h1
    have hnorm_sum :
        |(Fintype.card G : ℝ) * (((roughFiber Q n y m).filter fun A => Q ∣ A.1 - h).card : ℝ) -
          ((roughFiber Q n y m).card : ℝ)| ≤
        (Fintype.card G : ℝ) * (((n : ℝ) + q) ^ R * (Real.sqrt q) ^ n) := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real]
      push_cast
      rw [hdiffC]
      calc
        ‖∑ ψ ∈ Finset.univ.erase (0 : AddChar (Additive G) ℂ),
            rayCharOfAddChar (G := G) ψ g₀⁻¹ *
              ∑ A ∈ roughFiber Q n y m, rayPrimeValue Q (rayCharOfAddChar (G := G) ψ) A.1‖
          ≤ ∑ ψ ∈ Finset.univ.erase (0 : AddChar (Additive G) ℂ),
              ‖rayCharOfAddChar (G := G) ψ g₀⁻¹ *
                ∑ A ∈ roughFiber Q n y m, rayPrimeValue Q (rayCharOfAddChar (G := G) ψ) A.1‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _ψ ∈ Finset.univ.erase (0 : AddChar (Additive G) ℂ),
              (((n : ℝ) + q) ^ R * (Real.sqrt q) ^ n) := by
            refine Finset.sum_le_sum fun ψ hψ => ?_
            have hψ0 : ψ ≠ 0 := (Finset.mem_erase.mp hψ).1
            rw [norm_mul, show ‖rayCharOfAddChar (G := G) ψ g₀⁻¹‖ = 1 from ψ.norm_apply _, one_mul]
            refine (norm_sum_roughFiber_char_le hq hQm m hm hψ0).trans ?_
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hsq_pos.le n)
            calc
              ((Q.natDegree : ℝ) + q) ^ m.parts.card
                ≤ ((n : ℝ) + q) ^ m.parts.card :=
                  pow_le_pow_left₀ (by positivity)
                    (by
                      have hQ : (Q.natDegree : ℝ) ≤ (n : ℝ) := by exact_mod_cast hQdeg
                      linarith) _
              _ ≤ ((n : ℝ) + q) ^ R :=
                  pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) hcard_m_le
        _ = ((Finset.univ.erase (0 : AddChar (Additive G) ℂ)).card : ℝ) * (((n : ℝ) + q) ^ R * (Real.sqrt q) ^ n) := by simp
        _ ≤ (Fintype.card G : ℝ) * (((n : ℝ) + q) ^ R * (Real.sqrt q) ^ n) :=
            mul_le_mul_of_nonneg_right hS_card (by positivity)
    have hdiv := mul_le_mul_of_nonneg_left hnorm_sum (inv_nonneg.mpr hGcard_R.le)
    have hL : (Fintype.card G : ℝ)⁻¹ *
        |(Fintype.card G : ℝ) * (((roughFiber Q n y m).filter fun A => Q ∣ A.1 - h).card : ℝ) -
          ((roughFiber Q n y m).card : ℝ)| =
        |(((roughFiber Q n y m).filter fun A => Q ∣ A.1 - h).card : ℝ) -
          (Fintype.card G : ℝ)⁻¹ * ((roughFiber Q n y m).card : ℝ)| := by
      calc
        (Fintype.card G : ℝ)⁻¹ *
            |(Fintype.card G : ℝ) * (((roughFiber Q n y m).filter fun A => Q ∣ A.1 - h).card : ℝ) -
              ((roughFiber Q n y m).card : ℝ)|
          = |(Fintype.card G : ℝ)⁻¹| *
              |(Fintype.card G : ℝ) * (((roughFiber Q n y m).filter fun A => Q ∣ A.1 - h).card : ℝ) -
                ((roughFiber Q n y m).card : ℝ)| := by
            rw [abs_of_pos (inv_pos.mpr hGcard_R)]
        _ = |(Fintype.card G : ℝ)⁻¹ *
              ((Fintype.card G : ℝ) * (((roughFiber Q n y m).filter fun A => Q ∣ A.1 - h).card : ℝ) -
                ((roughFiber Q n y m).card : ℝ))| := (abs_mul _ _).symm
        _ = |(((roughFiber Q n y m).filter fun A => Q ∣ A.1 - h).card : ℝ) -
              (Fintype.card G : ℝ)⁻¹ * ((roughFiber Q n y m).card : ℝ)| := by
            congr 1; rw [mul_sub, inv_mul_cancel_left₀ hGcard_R.ne']
    have hR : (Fintype.card G : ℝ)⁻¹ * ((Fintype.card G : ℝ) * (((n : ℝ) + q) ^ R * (Real.sqrt q) ^ n)) =
        ((n : ℝ) + q) ^ R * (Real.sqrt q) ^ n := by
      field_simp
    linarith
  -- Step 3: Combine Step 1, Step 2, and `roughFiber_card_bounds` over `m ∈ roughPartitions n y`.
  rw [hpart_sum, hGcard_eq]
  unfold modelMeasure
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  have hterm_le : ∀ m ∈ roughPartitions n y,
      |g m.parts * (((roughFiber Q n y m).filter fun A => Q ∣ A.1 - h).card : ℝ) -
        (Fintype.card G : ℝ)⁻¹ * ((q ^ n / (n : ℝ)) * (lambdaWeight n m * g m.parts))| ≤
      (Fintype.card G : ℝ)⁻¹ * ((q ^ n / (n : ℝ)) * (lambdaWeight n m * |g m.parts|)) * ((R : ℝ) * δ₀) +
        M_g * (((n : ℝ) + q) ^ R * (Real.sqrt q) ^ n) := by
    intro m hm
    have hcard_m_le : (m.parts.card : ℝ) ≤ (R : ℝ) := by
      have hy_eq : y = Nat.floor (κ * (n : ℝ)) := roughCutoff_eq_floor hκ1 hn
      have hmul : m.parts.card * (y + 1) ≤ n := by
        have h1 : m.parts.card * (y + 1) = (m.parts.map fun _ => y + 1).sum := by simp
        have h2 : ∀ s : Multiset ℕ, (∀ d ∈ s, y + 1 ≤ d) → (s.map fun _ => y + 1).sum ≤ s.sum := by
          intro s
          induction s using Multiset.induction_on with
          | empty => simp
          | cons a s ih =>
            intro h'
            rw [Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons]
            exact Nat.add_le_add (h' a (Multiset.mem_cons_self _ _))
              (ih fun d hd => h' d (Multiset.mem_cons_of_mem hd))
        exact h1.le.trans ((h2 m.parts (fun d hd => mem_roughPartitions.mp hm d hd)).trans_eq m.parts_sum)
      have hlt : κ * (n : ℝ) < (y : ℝ) + 1 := by rw [hy_eq]; exact Nat.lt_floor_add_one _
      have hmulR : (m.parts.card : ℝ) * ((y : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast hmul
      have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hc : (m.parts.card : ℝ) ≤ 1 / κ := by
        rw [le_div_iff₀ hκ0]
        have h1 : (m.parts.card : ℝ) * (κ * (n : ℝ)) ≤ (n : ℝ) :=
          (mul_le_mul_of_nonneg_left hlt.le (Nat.cast_nonneg _)).trans hmulR
        nlinarith
      exact_mod_cast (Nat.le_floor_iff (by positivity)).mpr hc
    have hsplit :
        g m.parts * (((roughFiber Q n y m).filter fun A => Q ∣ A.1 - h).card : ℝ) -
          (Fintype.card G : ℝ)⁻¹ * ((q ^ n / (n : ℝ)) * (lambdaWeight n m * g m.parts)) =
        g m.parts * ((((roughFiber Q n y m).filter fun A => Q ∣ A.1 - h).card : ℝ) -
          (Fintype.card G : ℝ)⁻¹ * ((roughFiber Q n y m).card : ℝ)) +
        g m.parts * ((Fintype.card G : ℝ)⁻¹ *
          (((roughFiber Q n y m).card : ℝ) - (q ^ n / (n : ℝ)) * lambdaWeight n m)) := by
      ring
    rw [hsplit]
    have h1 := hfiber_ap m hm
    have h2 := roughFiber_card_bounds hq hQm hn hQdeg m hm hδ1
    have habs2 : |((roughFiber Q n y m).card : ℝ) - (q ^ n / (n : ℝ)) * lambdaWeight n m| ≤
        (R : ℝ) * δ₀ * ((q ^ n / (n : ℝ)) * lambdaWeight n m) := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h2.1)]
      have hlw : 0 ≤ (q ^ n / (n : ℝ)) * lambdaWeight n m :=
        mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg n) (partitionWeight_nonneg m.parts))
      exact h2.2.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcard_m_le (by positivity)) hlw)
    have htri := abs_add_le
      (g m.parts * ((((roughFiber Q n y m).filter fun A => Q ∣ A.1 - h).card : ℝ) -
        (Fintype.card G : ℝ)⁻¹ * ((roughFiber Q n y m).card : ℝ)))
      (g m.parts * ((Fintype.card G : ℝ)⁻¹ *
        (((roughFiber Q n y m).card : ℝ) - (q ^ n / (n : ℝ)) * lambdaWeight n m)))
    have ha1 : |g m.parts * ((((roughFiber Q n y m).filter fun A => Q ∣ A.1 - h).card : ℝ) -
        (Fintype.card G : ℝ)⁻¹ * ((roughFiber Q n y m).card : ℝ))| ≤
        M_g * (((n : ℝ) + q) ^ R * (Real.sqrt q) ^ n) := by
      rw [abs_mul]
      exact mul_le_mul (hgB m hm) h1 (abs_nonneg _) hMg0
    have ha2 : |g m.parts * ((Fintype.card G : ℝ)⁻¹ *
        (((roughFiber Q n y m).card : ℝ) - (q ^ n / (n : ℝ)) * lambdaWeight n m))| ≤
        (Fintype.card G : ℝ)⁻¹ * ((q ^ n / (n : ℝ)) * (lambdaWeight n m * |g m.parts|)) * ((R : ℝ) * δ₀) := by
      rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hGcard_R)]
      calc
        |g m.parts| * ((Fintype.card G : ℝ)⁻¹ * |((roughFiber Q n y m).card : ℝ) - (q ^ n / (n : ℝ)) * lambdaWeight n m|)
          ≤ |g m.parts| * ((Fintype.card G : ℝ)⁻¹ * ((R : ℝ) * δ₀ * ((q ^ n / (n : ℝ)) * lambdaWeight n m))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left habs2 (inv_nonneg.mpr hGcard_R.le)) (abs_nonneg _)
        _ = (Fintype.card G : ℝ)⁻¹ * ((q ^ n / (n : ℝ)) * (lambdaWeight n m * |g m.parts|)) * ((R : ℝ) * δ₀) := by ring
    linarith
  calc
    |∑ m ∈ roughPartitions n y,
        (g m.parts * (((roughFiber Q n y m).filter fun A => Q ∣ A.1 - h).card : ℝ) -
          (Fintype.card G : ℝ)⁻¹ * ((q ^ n / (n : ℝ)) * (lambdaWeight n m * g m.parts)))|
      ≤ ∑ m ∈ roughPartitions n y,
          |g m.parts * (((roughFiber Q n y m).filter fun A => Q ∣ A.1 - h).card : ℝ) -
            (Fintype.card G : ℝ)⁻¹ * ((q ^ n / (n : ℝ)) * (lambdaWeight n m * g m.parts))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ roughPartitions n y,
          ((Fintype.card G : ℝ)⁻¹ * ((q ^ n / (n : ℝ)) * (lambdaWeight n m * |g m.parts|)) * ((R : ℝ) * δ₀) +
            M_g * (((n : ℝ) + q) ^ R * (Real.sqrt q) ^ n)) :=
        Finset.sum_le_sum hterm_le
    _ = (∑ m ∈ roughPartitions n y,
          (Fintype.card G : ℝ)⁻¹ * ((q ^ n / (n : ℝ)) * (lambdaWeight n m * |g m.parts|)) * ((R : ℝ) * δ₀)) +
        ((roughPartitions n y).card : ℝ) * (M_g * (((n : ℝ) + q) ^ R * (Real.sqrt q) ^ n)) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (∑ m ∈ roughPartitions n y,
          (Fintype.card G : ℝ)⁻¹ * ((q ^ n / (n : ℝ)) * (lambdaWeight n m * |g m.parts|)) * ((R : ℝ) * δ₀)) +
        M_g * ((n + 1 : ℝ) ^ R * ((n : ℝ) + q) ^ R * (Real.sqrt q) ^ n) := by
        refine add_le_add le_rfl ?_
        have hc : ((roughPartitions n y).card : ℝ) ≤ (n + 1 : ℝ) ^ R := by
          have := card_roughPartitions_le hκ0 hκ1 hn
          exact_mod_cast this
        calc
          ((roughPartitions n y).card : ℝ) * (M_g * (((n : ℝ) + q) ^ R * (Real.sqrt q) ^ n))
            ≤ (n + 1 : ℝ) ^ R * (M_g * (((n : ℝ) + q) ^ R * (Real.sqrt q) ^ n)) :=
              mul_le_mul_of_nonneg_right hc (by positivity)
          _ = M_g * ((n + 1 : ℝ) ^ R * ((n : ℝ) + q) ^ R * (Real.sqrt q) ^ n) := by ring

end RoughFiberAndAPEquidistribution

end

end DswCubicOT.Char3UnsignedClosure
