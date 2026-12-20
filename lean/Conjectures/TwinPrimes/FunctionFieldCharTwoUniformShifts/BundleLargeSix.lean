import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleLargeKernel

/- LargeSix -/
section
/-
Adapted from Zach Conn, char2-chowla-twin-primes, db019c0,
lean/New/TwinPrimes/LargePrimeMeasure.lean. Copyright (c) 2026 Zach Conn, Apache-2.0.
For the source notices see SignBStatements.lean. License in the repository LICENSE.
Split modules, updated for the pinned library, and adapted for nonzero shifts of varying degree.
-/

namespace ChowlaAndTwinPrimeOverFqT

open Submonoid UniqueFactorizationMonoid
open scoped Classical Polynomial

section BoundVI

variable {F : Type*} [Field F] [Fintype F] [CharP F 2]

set_option maxHeartbeats 2000000 in
/-- **Bound VI (`boundVI_count_le`):**
for `h ≠ 0`, `d_b ≤ d_d`, `d_b + d_d ≤ n`, `1 ≤ ℓ`, and letting `K₂ = (n - d_d + d_b) / 2`,
`smallSumN_P2_ne_zero h n d_b d_d ℓ ≤ (n : ℝ) * (d_b + 1) * q ^ (shiftCap n) * q ^ (n - K₂) + ((n : ℝ) + 1) ^ 4 * q * 2 ^ (h.natDegree / 2 + 2) * q ^ (n + max K₂ ℓ - 2 * ℓ) * 2 ^ (min ℓ K₂ + (d_d - n / 2))`.
(Handles arbitrary non-squarefree `b, d` and arbitrary degree deficits of `Q₂` unconditionally!) -/
theorem boundVI_count_le {h : F[X]} (hh : h ≠ 0) {n d_b d_d ℓ : ℕ}
    (hbd : d_b ≤ d_d) (hsum : d_b + d_d ≤ n) (hℓ : 1 ≤ ℓ) :
    smallSumN_P2_ne_zero (F := F) h n d_b d_d ℓ ≤
      (n : ℝ) * ((d_b : ℝ) + 1) * (Fintype.card F : ℝ) ^ (shiftCap n) *
        (Fintype.card F : ℝ) ^ (n - (n - d_d + d_b) / 2) +
      ((n : ℝ) + 1) ^ 4 * (Fintype.card F : ℝ) * (2 : ℝ) ^ (h.natDegree / 2 + 2) *
        (Fintype.card F : ℝ) ^ ((n : ℝ) + max (((n - d_d + d_b) / 2 : ℕ) : ℝ) (ℓ : ℝ) - 2 * (ℓ : ℝ)) *
        (2 : ℝ) ^ (min ℓ ((n - d_d + d_b) / 2) + (d_d - n / 2)) := by
  set K₁ : ℕ := (n - d_b + d_d) / 2
  set K₂ : ℕ := (n - d_d + d_b) / 2
  set m : ℕ := n - d_b - d_d
  set q : ℝ := (Fintype.card F : ℝ)
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hqpos : (0 : ℝ) < q := by
    have : (2 : ℝ) ≤ q := by simp only [q]; exact_mod_cast hq2
    linarith
  -- If `K₁ < 2 * ℓ`, then `smallSumN_P2_ne_zero = 0`.
  by_cases h2l_big : K₁ < 2 * ℓ
  · have hzero : ∀ P ∈ primesOfDegCoprime F h ℓ, smallN_P2_coprime_ne_zero (F := F) h n d_b d_d P = 0 := by
      intro P hP
      obtain ⟨_, hPdeg, _⟩ := mem_primesOfDegCoprime.mp hP
      have hempty : {x ∈ smallQuads F h n d_b d_d |
          IsCoprime P (x.2.1 * x.2.2.2) ∧ wronskianSqrt x.2.2.2 x.1 ≠ 0 ∧
            P ^ 2 ∣ wronskianSqrt x.2.2.2 x.1} = ∅ := by
        ext ⟨a, b, c, d⟩
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hqm _ hQne hP2
        have hle_Q : (wronskianSqrt d a).natDegree ≤ K₁ := by
          rcases Nat.even_or_odd ((n - d_b) - d_d) with heven | hodd
          · have hlt := wronskianSqrt_degree_lt_of_even hqm.2.2.2.1 hqm.1 (by omega) heven
            rw [Polynomial.degree_eq_natDegree hQne, Nat.cast_lt] at hlt; omega
          · have hmon := wronskianSqrt_mem_monicOfDegree_of_odd hqm.2.2.2.1 hqm.1 (by omega) hodd
            rw [hmon.2]; omega
        have hle_P2 := Polynomial.natDegree_le_of_dvd hP2 hQne
        rw [Polynomial.natDegree_pow, hPdeg] at hle_P2; omega
      unfold smallN_P2_coprime_ne_zero; rw [hempty, Set.ncard_empty]
    unfold smallSumN_P2_ne_zero
    rw [Finset.sum_eq_zero fun P hP ↦ by simp [hzero P hP]]
    positivity
  · push Not at h2l_big
    -- Split each `smallN_P2_coprime_ne_zero P` into `Q₂ = 0` and `Q₂ ≠ 0`.
    let S0 (P : F[X]) := {x ∈ smallQuads F h n d_b d_d |
      IsCoprime P (x.2.1 * x.2.2.2) ∧ wronskianSqrt x.2.2.2 x.1 ≠ 0 ∧
      P ^ 2 ∣ wronskianSqrt x.2.2.2 x.1 ∧ wronskianSqrt x.2.1 x.2.2.1 = 0}
    let S1 (P : F[X]) := {x ∈ smallQuads F h n d_b d_d |
      IsCoprime P (x.2.1 * x.2.2.2) ∧ wronskianSqrt x.2.2.2 x.1 ≠ 0 ∧
      P ^ 2 ∣ wronskianSqrt x.2.2.2 x.1 ∧ wronskianSqrt x.2.1 x.2.2.1 ≠ 0}
    have hsplit_P : ∀ P ∈ primesOfDegCoprime F h ℓ,
        smallN_P2_coprime_ne_zero (F := F) h n d_b d_d P ≤ Set.ncard (S0 P) + Set.ncard (S1 P) := by
      intro P _
      have hsub : {x ∈ smallQuads F h n d_b d_d |
          IsCoprime P (x.2.1 * x.2.2.2) ∧ wronskianSqrt x.2.2.2 x.1 ≠ 0 ∧
            P ^ 2 ∣ wronskianSqrt x.2.2.2 x.1} ⊆ S0 P ∪ S1 P := by
        intro x ⟨hx, h1, h2, h3⟩
        by_cases hQ₂ : wronskianSqrt x.2.1 x.2.2.1 = 0
        · exact Or.inl ⟨hx, h1, h2, h3, hQ₂⟩
        · exact Or.inr ⟨hx, h1, h2, h3, hQ₂⟩
      have hfin0 : (S0 P).Finite := (smallQuads_finite h n d_b d_d).subset fun _ h ↦ h.1
      have hfin1 : (S1 P).Finite := (smallQuads_finite h n d_b d_d).subset fun _ h ↦ h.1
      exact (Set.ncard_le_ncard hsub (hfin0.union hfin1)).trans (Set.ncard_union_le _ _)
    -- Part 1: Bound `∑ P, Set.ncard (S0 P)` via `boundVI_Q2_zero_le`.
    have hpart0 : ∑ P ∈ primesOfDegCoprime F h ℓ, Set.ncard (S0 P) ≤
        n * (d_b + 1) * Fintype.card F ^ (shiftCap n) * Fintype.card F ^ (n - K₂) := by
      let Q0set := {x ∈ smallQuads F h n d_b d_d | wronskianSqrt x.2.1 x.2.2.1 = 0}
      have hQ0fin : Q0set.Finite := (smallQuads_finite h n d_b d_d).subset fun _ h ↦ h.1
      let Q0 : Finset (F[X] × F[X] × F[X] × F[X]) := hQ0fin.toFinset
      have hswap0 : ∑ P ∈ primesOfDegCoprime F h ℓ, Set.ncard (S0 P) ≤
          ∑ x ∈ Q0, (primesOfDegCoprime F h ℓ |>.filter
            (fun P ↦ wronskianSqrt x.2.2.2 x.1 ≠ 0 ∧ P ^ 2 ∣ wronskianSqrt x.2.2.2 x.1)).card := by
        have h1 : ∀ P ∈ primesOfDegCoprime F h ℓ,
            Set.ncard (S0 P) ≤ ∑ x ∈ Q0, if wronskianSqrt x.2.2.2 x.1 ≠ 0 ∧
              P ^ 2 ∣ wronskianSqrt x.2.2.2 x.1 then 1 else 0 := by
          intro P _
          rw [← Finset.card_filter, ← Set.ncard_coe_finset]
          refine Set.ncard_le_ncard ?_ (Finset.finite_toSet _)
          intro x ⟨hx, _, hQne, hP2, hQ₂0⟩
          simp only [Finset.coe_filter, Set.mem_ofPred_eq, Q0,
            Set.Finite.mem_toFinset, Q0set]
          exact ⟨⟨hx, hQ₂0⟩, hQne, hP2⟩
        calc ∑ P ∈ primesOfDegCoprime F h ℓ, Set.ncard (S0 P)
            ≤ ∑ P ∈ primesOfDegCoprime F h ℓ, ∑ x ∈ Q0,
                if wronskianSqrt x.2.2.2 x.1 ≠ 0 ∧ P ^ 2 ∣ wronskianSqrt x.2.2.2 x.1 then 1 else 0 :=
              Finset.sum_le_sum h1
          _ = ∑ x ∈ Q0, ∑ P ∈ primesOfDegCoprime F h ℓ,
                if wronskianSqrt x.2.2.2 x.1 ≠ 0 ∧ P ^ 2 ∣ wronskianSqrt x.2.2.2 x.1 then 1 else 0 :=
              Finset.sum_comm
          _ = _ := by refine Finset.sum_congr rfl fun x _ ↦ by rw [← Finset.card_filter]
      have hperx : ∀ x ∈ Q0, (primesOfDegCoprime F h ℓ |>.filter
            (fun P ↦ wronskianSqrt x.2.2.2 x.1 ≠ 0 ∧ P ^ 2 ∣ wronskianSqrt x.2.2.2 x.1)).card ≤ n := by
        intro x hx
        by_cases hQne : wronskianSqrt x.2.2.2 x.1 = 0
        · simp [hQne]
        · have hsub : (primesOfDegCoprime F h ℓ |>.filter
              (fun P ↦ wronskianSqrt x.2.2.2 x.1 ≠ 0 ∧ P ^ 2 ∣ wronskianSqrt x.2.2.2 x.1)) ⊆
              (normalizedFactors (wronskianSqrt x.2.2.2 x.1)).toFinset := by
            intro P hP
            obtain ⟨hPm, _, hP2⟩ := Finset.mem_filter.mp hP
            have hPpr := (mem_primesOfDegCoprime.mp hPm).1
            exact Multiset.mem_toFinset.mpr
              ((dvd_iff_mem_nf_of_mem_primes hPpr hQne).mp
                ((dvd_pow_self P (by decide : 2 ≠ 0)).trans hP2))
          have hcard_nf : (normalizedFactors (wronskianSqrt x.2.2.2 x.1)).toFinset.card ≤
              (wronskianSqrt x.2.2.2 x.1).natDegree := by
            have h1 := Multiset.toFinset_card_le (normalizedFactors (wronskianSqrt x.2.2.2 x.1))
            have hdeg_ge : ∀ s : Multiset F[X], (∀ P ∈ s, P ∈ primes F) → s.card ≤ s.prod.natDegree := by
              intro s
              induction s using Multiset.induction_on with
              | empty => intro _; simp
              | cons P s ih =>
                intro hs
                have hP := hs P (Multiset.mem_cons_self P s)
                have hs' : ∀ Q ∈ s, Q ∈ primes F := fun Q hQ ↦ hs Q (Multiset.mem_cons_of_mem hQ)
                have hs_mon : s.prod.Monic := by
                  simpa using Polynomial.monic_multiset_prod_of_monic s id fun Q hQ ↦ (hs' Q hQ).1
                rw [Multiset.card_cons, Multiset.prod_cons,
                  Polynomial.natDegree_mul hP.1.ne_zero hs_mon.ne_zero]
                have := hP.2.natDegree_pos; have := ih hs'; omega
            have h2 := hdeg_ge (normalizedFactors (wronskianSqrt x.2.2.2 x.1))
              (fun P hP ↦ mem_primes_of_mem_nf hP)
            rw [prod_normalizedFactors_eq hQne] at h2
            have hassoc := normalize_associated (wronskianSqrt x.2.2.2 x.1)
            have h3 := Polynomial.natDegree_le_of_dvd hassoc.dvd hQne
            exact (h1.trans h2).trans h3
          have hQ_deg : (wronskianSqrt x.2.2.2 x.1).natDegree ≤ n := by
            have hxm := (hQ0fin.mem_toFinset.mp hx).1
            rcases Nat.even_or_odd ((n - d_b) - d_d) with heven | hodd
            · have hlt := wronskianSqrt_degree_lt_of_even hxm.2.2.2.1 hxm.1 (by omega) heven
              rw [Polynomial.degree_eq_natDegree hQne, Nat.cast_lt] at hlt; omega
            · have hmon := wronskianSqrt_mem_monicOfDegree_of_odd hxm.2.2.2.1 hxm.1 (by omega) hodd
              rw [hmon.2]; omega
          exact ((Finset.card_le_card hsub).trans hcard_nf).trans hQ_deg
      calc ∑ P ∈ primesOfDegCoprime F h ℓ, Set.ncard (S0 P)
          ≤ ∑ x ∈ Q0, (primesOfDegCoprime F h ℓ |>.filter _).card := hswap0
        _ ≤ ∑ _x ∈ Q0, n := Finset.sum_le_sum hperx
        _ = Q0.card * n := by simp
        _ = n * Set.ncard Q0set := by rw [mul_comm, ← Set.ncard_coe_finset, hQ0fin.coe_toFinset]
        _ ≤ n * ((d_b + 1) * Fintype.card F ^ (shiftCap n) * Fintype.card F ^ (n - K₂)) :=
            Nat.mul_le_mul_left n (boundVI_Q2_zero_le hh hbd hsum)
        _ = n * (d_b + 1) * Fintype.card F ^ (shiftCap n) * Fintype.card F ^ (n - K₂) := by ring
    -- Part 2: Bound `∑ P, Set.ncard (S1 P)` via `boundVI_kernel_le` and `boundVI_tradeoff_nat`!
    set D_rem : ℕ := (d_b + d_d + h.natDegree + 1) / 2
    -- Total set of pairs `(P, x)` with `P ∈ primesOfDegCoprime F h ℓ` and `x ∈ S1 P`.
    let PairSet : Set (F[X] × (F[X] × F[X] × F[X] × F[X])) :=
      {px | px.1 ∈ primesOfDegCoprime F h ℓ ∧ px.2 ∈ S1 px.1}
    have hPair_eq : ∑ P ∈ primesOfDegCoprime F h ℓ, Set.ncard (S1 P) = Set.ncard PairSet := by
      have hdisj : PairSet = ⋃ P ∈ (primesOfDegCoprime F h ℓ : Set F[X]),
          (fun x ↦ (P, x)) '' S1 P := by
        ext ⟨P, x⟩
        simp only [PairSet, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image, Finset.mem_coe]
        constructor
        · rintro ⟨hP, hx⟩; exact ⟨P, hP, x, hx, rfl⟩
        · rintro ⟨P', hP', x', hx', heq⟩
          cases heq; exact ⟨hP', hx'⟩
      rw [hdisj]
      clear hdisj
      induction (primesOfDegCoprime F h ℓ) using Finset.induction_on with
      | empty => simp
      | insert P s hPs ih =>
        have hdisj' : Disjoint ((fun x ↦ (P, x)) '' S1 P)
            (⋃ Q ∈ (s : Set F[X]), (fun x ↦ (Q, x)) '' S1 Q) := by
          rw [Set.disjoint_left]
          rintro ⟨P₁, x₁⟩ h1 h2
          rcases h1 with ⟨_, _, h1e⟩
          rcases Set.mem_iUnion₂.mp h2 with ⟨P₂, hP₂, _, _, h2e⟩
          have hP12 : P = P₂ := (Prod.mk.inj h1e).1.trans (Prod.mk.inj h2e).1.symm
          exact hPs (hP12 ▸ hP₂)
        have hfin1 : ((fun x ↦ (P, x)) '' S1 P).Finite :=
          ((smallQuads_finite h n d_b d_d).subset (show S1 P ⊆ _ from fun _ h ↦ h.1)).image _
        have hfin2 : (⋃ Q ∈ (s : Set F[X]), (fun x ↦ (Q, x)) '' S1 Q).Finite :=
          s.finite_toSet.biUnion fun Q _ ↦
            ((smallQuads_finite h n d_b d_d).subset (show S1 Q ⊆ _ from fun _ h ↦ h.1)).image _
        rw [Finset.sum_insert hPs, Finset.coe_insert, Set.biUnion_insert,
          Set.ncard_union_eq hdisj' hfin1 hfin2,
          Set.ncard_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2), ih]
    -- Stratify `PairSet` by `(t₁, t₂, a_M, s_M) ∈ (range (n + 1))^4`!
    -- For each `(P, (a, b, c, d)) ∈ PairSet`:
    --   `Q₁ = V₁ * P ^ 2`, `Q₂ = C c₂ * g₁ * g₂ * A_M ^ 2 * S_M` where `g₁ ∣ b`, `g₂ ∣ V₁`,
    --   `g₁.natDegree = t₁`, `g₂.natDegree = t₂`, `A_M.natDegree = a_M`, `S_M.natDegree = s_M`,
    --   `Q₂.natDegree = t₁ + t₂ + 2 * a_M + s_M ≤ K₂`.
    let Idx : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
      ((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1))) ×ˢ
      ((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1)))
    have hIdx_card : Idx.card = (n + 1) ^ 4 := by
      simp only [Idx, Finset.card_product, Finset.card_range]; ring
    let Strat4 : (ℕ × ℕ) × (ℕ × ℕ) → Set (F[X] × (F[X] × F[X] × F[X] × F[X])) :=
      fun ⟨⟨t₁, t₂⟩, ⟨a_M, s_M⟩⟩ ↦
        {px ∈ PairSet |
          t₁ ≤ d_b ∧ t₂ ≤ K₁ - 2 * ℓ ∧ t₁ + t₂ + 2 * a_M + s_M ≤ K₂ ∧
          let Q₁ := wronskianSqrt px.2.2.2.2 px.2.1
          let Q₂ := wronskianSqrt px.2.2.1 px.2.2.2.1
          let V₁ := Q₁ / px.1 ^ 2
          let Q₂_mon := Polynomial.C Q₂.leadingCoeff⁻¹ * Q₂
          let g := normalize (EuclideanDomain.gcd (px.2.2.1 * V₁) Q₂_mon)
          ∃ g₁ g₂ A_M S_M : F[X],
            g₁ ∈ monicOfDegree F t₁ ∧ g₂ ∈ monicOfDegree F t₂ ∧
            A_M ∈ monicOfDegree F a_M ∧ S_M ∈ monicOfDegree F s_M ∧
            Squarefree S_M ∧ g = g₁ * g₂ ∧ g₁ ∣ px.2.2.1 ∧ g₂ ∣ V₁ ∧
            Q₂_mon / g = A_M ^ 2 * S_M}
    have hcov4 : PairSet ⊆ ⋃ idx ∈ (Idx : Set _), Strat4 idx := by
      rintro ⟨P, ⟨a, b, c, d⟩⟩ ⟨hP, hq, hcopP, hQ₁ne, hP2, hQ₂ne⟩
      obtain ⟨hPpr, hPdeg, _⟩ := mem_primesOfDegCoprime.mp hP
      set Q₁ := wronskianSqrt d a
      set Q₂ := wronskianSqrt b c
      set V₁ := Q₁ / P ^ 2
      have hQ₁_eq : Q₁ = P ^ 2 * V₁ :=
        (EuclideanDomain.mul_div_cancel' (hPpr.1.pow 2).ne_zero hP2).symm
      have hV₁_ne : V₁ ≠ 0 := fun h0 ↦ hQ₁ne (by rw [hQ₁_eq, h0, mul_zero])
      have hQ₁_deg : Q₁.natDegree ≤ K₁ := by
        rcases Nat.even_or_odd ((n - d_b) - d_d) with heven | hodd
        · have hlt := wronskianSqrt_degree_lt_of_even hq.2.2.2.1 hq.1 (by omega) heven
          rw [Polynomial.degree_eq_natDegree hQ₁ne, Nat.cast_lt] at hlt; omega
        · have hmon := wronskianSqrt_mem_monicOfDegree_of_odd hq.2.2.2.1 hq.1 (by omega) hodd
          rw [hmon.2]; omega
      have hV₁_deg : V₁.natDegree ≤ K₁ - 2 * ℓ := by
        have h1 := Polynomial.natDegree_mul (hPpr.1.pow 2).ne_zero hV₁_ne
        rw [← hQ₁_eq, Polynomial.natDegree_pow, hPdeg] at h1; omega
      have hQ₂_deg : Q₂.natDegree ≤ K₂ := by
        rcases Nat.even_or_odd ((n - d_d) - d_b) with heven | hodd
        · have hlt := wronskianSqrt_degree_lt_of_even hq.2.1 hq.2.2.1 (by omega) heven
          rw [Polynomial.degree_eq_natDegree hQ₂ne, Nat.cast_lt] at hlt; omega
        · have hmon := wronskianSqrt_mem_monicOfDegree_of_odd hq.2.1 hq.2.2.1 (by omega) hodd
          rw [hmon.2]; omega
      set Q₂_mon := Polynomial.C Q₂.leadingCoeff⁻¹ * Q₂
      have hQ₂_mon : Q₂_mon.Monic := by
        dsimp only [Q₂_mon]; rw [mul_comm]; exact Polynomial.monic_mul_leadingCoeff_inv hQ₂ne
      have hQ₂_mon_deg : Q₂_mon.natDegree = Q₂.natDegree :=
        Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hQ₂ne))
      set g := normalize (EuclideanDomain.gcd (b * V₁) Q₂_mon)
      have hg_ne : EuclideanDomain.gcd (b * V₁) Q₂_mon ≠ 0 :=
        fun h0 ↦ hQ₂_mon.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h0).2
      have hg_mon : g.Monic := Polynomial.monic_normalize hg_ne
      have hg_dvd_bV : g ∣ b * V₁ :=
        (normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_left _ _)
      have hg_dvd_Q : g ∣ Q₂_mon :=
        (normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_right _ _)
      obtain ⟨g₁, g₂, hg₁, hg₂, hg_eq, hg₁_dvd, hg₂_dvd⟩ :=
        exists_monic_mul_dvd_of_dvd_mul hg_mon hg_dvd_bV
      set M₂ := Q₂_mon / g
      have hQ₂_fac : Q₂_mon = g * M₂ := (EuclideanDomain.mul_div_cancel' hg_mon.ne_zero hg_dvd_Q).symm
      have hM₂_mon : M₂.Monic := by
        have hlc : g.leadingCoeff * M₂.leadingCoeff = Q₂_mon.leadingCoeff := by
          rw [← Polynomial.leadingCoeff_mul, ← hQ₂_fac]
        rw [hg_mon.leadingCoeff, one_mul, hQ₂_mon.leadingCoeff] at hlc; exact hlc
      obtain ⟨A_M, S_M, hAM, hSM, hSM_sqf, hM₂_eq, _, hdeg_M₂, _⟩ := exists_sq_mul_squarefree hM₂_mon
      have hdeg_tot : g₁.natDegree + g₂.natDegree + 2 * A_M.natDegree + S_M.natDegree = Q₂.natDegree := by
        have h1 := Polynomial.natDegree_mul hg_mon.ne_zero hM₂_mon.ne_zero
        have h2 := Polynomial.natDegree_mul hg₁.ne_zero hg₂.ne_zero
        rw [← hQ₂_fac, hQ₂_mon_deg] at h1
        rw [← hg_eq] at h2
        omega
      have ht₁_le : g₁.natDegree ≤ d_b := by
        rw [← hq.2.1.2]; exact Polynomial.natDegree_le_of_dvd hg₁_dvd hq.2.1.1.ne_zero
      have ht₂_le : g₂.natDegree ≤ K₁ - 2 * ℓ :=
        (Polynomial.natDegree_le_of_dvd hg₂_dvd hV₁_ne).trans hV₁_deg
      refine Set.mem_iUnion₂.mpr ⟨((g₁.natDegree, g₂.natDegree), (A_M.natDegree, S_M.natDegree)), ?_,
        ⟨hP, hq, hcopP, hQ₁ne, hP2, hQ₂ne⟩, ht₁_le, ht₂_le, by omega,
        g₁, g₂, A_M, S_M, ⟨hg₁, rfl⟩, ⟨hg₂, rfl⟩, ⟨hAM, rfl⟩, ⟨hSM, rfl⟩, hSM_sqf,
        hg_eq, hg₁_dvd, hg₂_dvd, hM₂_eq⟩
      simp only [Idx, Finset.mem_coe, Finset.mem_product, Finset.mem_range]
      refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    -- Bound each `Strat4 ((t₁, t₂), (a_M, s_M))`!
    have hstrat_le : ∀ idx ∈ Idx,
        Set.ncard (Strat4 idx) ≤
          Fintype.card F *
            Fintype.card F ^ (n + max K₂ ℓ - 2 * ℓ) *
            2 ^ (min ℓ K₂ + (D_rem - K₂)) := by
      rintro ⟨⟨t₁, t₂⟩, ⟨a_M, s_M⟩⟩ _
      by_cases hvalid : t₁ ≤ d_b ∧ t₂ ≤ K₁ - 2 * ℓ ∧ t₁ + t₂ + 2 * a_M + s_M ≤ K₂
      · obtain ⟨ht₁, ht₂, hk₂_le⟩ := hvalid
        set k₂ : ℕ := t₁ + t₂ + 2 * a_M + s_M
        set M : ℕ := a_M + s_M
        -- Parameter tuple: `(c₂ : Fˣ, g₁, g₂, A_M, S_M, b_quot, V₁_quot)` uniquely determines `(b, Q₂, V₁)`!
        -- Wait: `V₁` is either monic of degree `K₁ - 2*ℓ` (odd parity) or `degreeLT (K₁ - 2*ℓ)` (even parity)!
        -- In BOTH parities, `#{V₁ | V₁ ≠ 0 ∧ deg V₁ ≤ K₁ - 2*ℓ ∧ g₂ ∣ V₁}`:
        --   odd parity: `V₁ ∈ monicOfDegree (K₁ - 2*ℓ)` → `q ^ (K₁ - 2*ℓ - t₂)` choices;
        --   even parity: `V₁ ∈ degreeLT (K₁ - 2*ℓ)` → `q ^ (K₁ - 2*ℓ - t₂)` choices!
        let BqFin := (monicOfDegree_finite (F := F) (d_b - t₁)).toFinset
        let V1Set : F[X] → Set F[X] := fun g₂ ↦
          if Odd ((n - d_b) - d_d) then {V₁ ∈ monicOfDegree F (K₁ - 2 * ℓ) | g₂ ∣ V₁}
          else {V₁ : F[X] | V₁.degree < ((K₁ - 2 * ℓ : ℕ) : WithBot ℕ) ∧ g₂ ∣ V₁}
        have hV1fin : ∀ g₂, (V1Set g₂).Finite := fun g₂ ↦ by
          dsimp only [V1Set]
          split_ifs
          · exact (monicOfDegree_finite _).subset fun _ h ↦ h.1
          · exact (finite_degree_lt (F := F) _).subset fun _ h ↦ h.1
        have hV1card : ∀ g₂ ∈ monicOfDegree F t₂, Set.ncard (V1Set g₂) ≤
            Fintype.card F ^ (K₁ - 2 * ℓ - t₂) := by
          intro g₂ hg₂
          dsimp only [V1Set]
          split_ifs
          · have h1 := ncard_monic_dvd_le (F := F) (K := K₁ - 2 * ℓ) hg₂.1.ne_zero
            rwa [hg₂.2, Nat.card_eq_fintype_card] at h1
          · have h1 := ncard_degreeLT_dvd (F := F) (K := K₁ - 2 * ℓ) hg₂.1.ne_zero
            rw [hg₂.2, Nat.card_eq_fintype_card] at h1
            exact le_of_eq h1
        -- Build the finite index set of tuples `((c₂, g₁, g₂), (A_M, S_M), (b, V₁))`.
        let P1 := (Finset.univ : Finset Fˣ) ×ˢ
          ((monicOfDegree_finite (F := F) t₁).toFinset ×ˢ
           (monicOfDegree_finite (F := F) t₂).toFinset)
        let P2 := (monicOfDegree_finite (F := F) a_M).toFinset ×ˢ
          (monicOfDegree_finite (F := F) s_M).toFinset
        let Params : Finset (((Fˣ × (F[X] × F[X])) × (F[X] × F[X])) × (F[X] × F[X])) :=
          (P1 ×ˢ P2).biUnion fun p ↦
            let g₁ := p.1.2.1; let g₂ := p.1.2.2
            let Bset := ((monicOfDegree_finite (F := F) d_b).toFinset.filter (fun b ↦ g₁ ∣ b))
            let Vfin := (hV1fin g₂).toFinset
            (Bset ×ˢ Vfin).map ⟨fun bv ↦ (p, bv), fun _ _ h ↦ (Prod.mk.inj h).2⟩
        have hParams_card : Params.card ≤
            Fintype.card F * Fintype.card F ^ d_b * Fintype.card F ^ (K₁ - 2 * ℓ) *
              Fintype.card F ^ M := by
          calc Params.card
              ≤ ∑ p ∈ P1 ×ˢ P2,
                  (((monicOfDegree_finite (F := F) d_b).toFinset.filter (fun b ↦ p.1.2.1 ∣ b)) ×ˢ
                    (hV1fin p.1.2.2).toFinset).card := by
                refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun p _ ↦ ?_)
                rw [Finset.card_map]
            _ ≤ ∑ _p ∈ P1 ×ˢ P2, Fintype.card F ^ (d_b - t₁) * Fintype.card F ^ (K₁ - 2 * ℓ - t₂) := by
                refine Finset.sum_le_sum fun ⟨⟨c₂, g₁, g₂⟩, ⟨A_M, S_M⟩⟩ hp ↦ ?_
                have hg₁ : g₁ ∈ monicOfDegree F t₁ :=
                  (monicOfDegree_finite t₁).mem_toFinset.mp (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp hp).1).2).1
                have hg₂ : g₂ ∈ monicOfDegree F t₂ :=
                  (monicOfDegree_finite t₂).mem_toFinset.mp (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp hp).1).2).2
                rw [Finset.card_product]
                have hB_le : ((monicOfDegree_finite (F := F) d_b).toFinset.filter (fun b ↦ g₁ ∣ b)).card ≤
                    Fintype.card F ^ (d_b - t₁) := by
                  rw [← Set.ncard_coe_finset]
                  have hEq : ↑((monicOfDegree_finite (F := F) d_b).toFinset.filter (fun b ↦ g₁ ∣ b)) =
                      {b ∈ monicOfDegree F d_b | g₁ ∣ b} := by
                    ext b; simp
                  rw [hEq, ← Nat.card_eq_fintype_card, ← hg₁.2]
                  exact ncard_monic_dvd_le hg₁.1.ne_zero
                have hV_le : (hV1fin g₂).toFinset.card ≤ Fintype.card F ^ (K₁ - 2 * ℓ - t₂) := by
                  rw [← Set.ncard_coe_finset, (hV1fin g₂).coe_toFinset]
                  exact hV1card g₂ hg₂
                exact Nat.mul_le_mul hB_le hV_le
            _ = (P1 ×ˢ P2).card * (Fintype.card F ^ (d_b - t₁) * Fintype.card F ^ (K₁ - 2 * ℓ - t₂)) := by
                simp
            _ ≤ (Fintype.card F * (Fintype.card F ^ t₁ * Fintype.card F ^ t₂) *
                  (Fintype.card F ^ a_M * Fintype.card F ^ s_M)) *
                  (Fintype.card F ^ (d_b - t₁) * Fintype.card F ^ (K₁ - 2 * ℓ - t₂)) := by
                refine Nat.mul_le_mul_right _ ?_
                rw [Finset.card_product, Finset.card_product, Finset.card_product, Finset.card_product]
                have hcard_m : ∀ k, (monicOfDegree_finite (F := F) k).toFinset.card =
                    Fintype.card F ^ k := fun k ↦ by
                  rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_monicOfDegree,
                    Nat.card_eq_fintype_card]
                rw [hcard_m, hcard_m, hcard_m, hcard_m, Finset.card_univ]
                have hU_le : Fintype.card Fˣ ≤ Fintype.card F :=
                  Fintype.card_le_of_injective Units.val Units.val_injective
                exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hU_le)
            _ = Fintype.card F * Fintype.card F ^ d_b * Fintype.card F ^ (K₁ - 2 * ℓ) *
                  Fintype.card F ^ M := by
                have h1 : Fintype.card F ^ t₁ * Fintype.card F ^ (d_b - t₁) = Fintype.card F ^ d_b := by
                  rw [← pow_add, Nat.add_sub_cancel' ht₁]
                have h2 : Fintype.card F ^ t₂ * Fintype.card F ^ (K₁ - 2 * ℓ - t₂) =
                    Fintype.card F ^ (K₁ - 2 * ℓ) := by
                  rw [← pow_add, Nat.add_sub_cancel' ht₂]
                have h3 : Fintype.card F ^ a_M * Fintype.card F ^ s_M = Fintype.card F ^ M :=
                  (pow_add _ _ _).symm
                calc Fintype.card F * (Fintype.card F ^ t₁ * Fintype.card F ^ t₂) *
                      (Fintype.card F ^ a_M * Fintype.card F ^ s_M) *
                      (Fintype.card F ^ (d_b - t₁) * Fintype.card F ^ (K₁ - 2 * ℓ - t₂))
                    = Fintype.card F * (Fintype.card F ^ t₁ * Fintype.card F ^ (d_b - t₁)) *
                        (Fintype.card F ^ t₂ * Fintype.card F ^ (K₁ - 2 * ℓ - t₂)) *
                        (Fintype.card F ^ a_M * Fintype.card F ^ s_M) := by ring
                  _ = _ := by rw [h1, h2, h3]
        -- Fiber over each parameter tuple `param = (((c₂, g₁, g₂), (A_M, S_M)), (b, V₁))`.
        let fibP : (((Fˣ × (F[X] × F[X])) × (F[X] × F[X])) × (F[X] × F[X])) →
            Set (F[X] × (F[X] × F[X] × F[X] × F[X])) := fun param ↦
          let c₂ := param.1.1.1; let g₁ := param.1.1.2.1; let g₂ := param.1.1.2.2
          let A_M := param.1.2.1; let S_M := param.1.2.2
          let b := param.2.1; let V₁ := param.2.2
          let Q₂ := Polynomial.C (c₂ : F) * (g₁ * g₂ * (A_M ^ 2 * S_M))
          {px ∈ Strat4 ((t₁, t₂), (a_M, s_M)) |
            px.2.2.1 = b ∧ wronskianSqrt px.2.2.1 px.2.2.2.1 = Q₂ ∧
            wronskianSqrt px.2.2.2.2 px.2.1 = px.1 ^ 2 * V₁ ∧
            Squarefree S_M ∧
            (Polynomial.C Q₂.leadingCoeff⁻¹ * Q₂) /
              normalize (EuclideanDomain.gcd (b * V₁) (Polynomial.C Q₂.leadingCoeff⁻¹ * Q₂)) =
              A_M ^ 2 * S_M}
        have hcovP : Strat4 ((t₁, t₂), (a_M, s_M)) ⊆ ⋃ param ∈ (Params : Set _), fibP param := by
          rintro ⟨P, ⟨a, b, c, d⟩⟩ hpx
          have hpx_save := hpx
          obtain ⟨⟨hP, hq, hcopP, hQ₁ne, hP2, hQ₂ne⟩, _, _, _, g₁, g₂, A_M, S_M,
            hg₁, hg₂, hAM, hSM, hSM_sqf, hg_eq, hg₁_dvd, hg₂_dvd, hM₂_eq⟩ := hpx
          obtain ⟨hPpr, hPdeg, _⟩ := mem_primesOfDegCoprime.mp hP
          set Q₁ := wronskianSqrt d a
          set Q₂ := wronskianSqrt b c
          set V₁ := Q₁ / P ^ 2
          have hQ₁_eq : Q₁ = P ^ 2 * V₁ :=
            (EuclideanDomain.mul_div_cancel' (hPpr.1.pow 2).ne_zero hP2).symm
          have hV₁_mem : V₁ ∈ V1Set g₂ := by
            dsimp only [V1Set]
            split_ifs with hodd
            · have hQ₁_mon := wronskianSqrt_mem_monicOfDegree_of_odd hq.2.2.2.1 hq.1 (by omega) hodd
              have hK₁_eq : (n - d_b + d_d - 1) / 2 = K₁ := by obtain ⟨r, hr⟩ := hodd; omega
              rw [hK₁_eq] at hQ₁_mon
              have hV₁_ne : V₁ ≠ 0 := fun h0 ↦ hQ₁ne (by rw [hQ₁_eq, h0, mul_zero])
              have hV₁_mon : V₁.Monic := by
                have hlc : (P ^ 2).leadingCoeff * V₁.leadingCoeff = Q₁.leadingCoeff := by
                  rw [← Polynomial.leadingCoeff_mul, ← hQ₁_eq]
                rw [(hPpr.1.pow 2).leadingCoeff, one_mul, hQ₁_mon.1.leadingCoeff] at hlc; exact hlc
              have hV₁_deg : V₁.natDegree = K₁ - 2 * ℓ := by
                have h1 := Polynomial.natDegree_mul (hPpr.1.pow 2).ne_zero hV₁_ne
                rw [← hQ₁_eq, hQ₁_mon.2, Polynomial.natDegree_pow, hPdeg] at h1; omega
              exact ⟨⟨hV₁_mon, hV₁_deg⟩, hg₂_dvd⟩
            · have heven : Even ((n - d_b) - d_d) := Nat.not_odd_iff_even.mp hodd
              have hQ₁_lt := wronskianSqrt_degree_lt_of_even hq.2.2.2.1 hq.1 (by omega) heven
              have hV₁_ne : V₁ ≠ 0 := fun h0 ↦ hQ₁ne (by rw [hQ₁_eq, h0, mul_zero])
              rw [Polynomial.degree_eq_natDegree hQ₁ne, Nat.cast_lt] at hQ₁_lt
              have h1 := Polynomial.natDegree_mul (hPpr.1.pow 2).ne_zero hV₁_ne
              rw [← hQ₁_eq, Polynomial.natDegree_pow, hPdeg] at h1
              exact ⟨by rw [Polynomial.degree_eq_natDegree hV₁_ne, Nat.cast_lt]; omega, hg₂_dvd⟩
          set c₂ : Fˣ := Units.mk0 Q₂.leadingCoeff (Polynomial.leadingCoeff_ne_zero.mpr hQ₂ne)
          have hQ₂_eq : Q₂ = Polynomial.C (c₂ : F) * (g₁ * g₂ * (A_M ^ 2 * S_M)) := by
            set Q₂_mon := Polynomial.C Q₂.leadingCoeff⁻¹ * Q₂
            have hg_mon : normalize (EuclideanDomain.gcd (b * V₁) Q₂_mon) = g₁ * g₂ := hg_eq
            have hQ₂_mon_eq : Q₂_mon = g₁ * g₂ * (A_M ^ 2 * S_M) := by
              rw [← hM₂_eq, ← hg_mon]
              have hQ₂_m : Q₂_mon.Monic := by
                dsimp only [Q₂_mon]; rw [mul_comm]; exact Polynomial.monic_mul_leadingCoeff_inv hQ₂ne
              have hgc_ne : EuclideanDomain.gcd (b * V₁) Q₂_mon ≠ 0 :=
                fun h0 ↦ hQ₂_m.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h0).2
              exact (EuclideanDomain.mul_div_cancel' (Polynomial.monic_normalize hgc_ne).ne_zero
                ((normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_right _ _))).symm
            rw [← hQ₂_mon_eq]
            dsimp only [Q₂_mon, c₂]
            rw [← mul_assoc, ← map_mul, Units.val_mk0,
              mul_inv_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hQ₂ne), map_one, one_mul]
          refine Set.mem_iUnion₂.mpr ⟨(((c₂, g₁, g₂), (A_M, S_M)), (b, V₁)), ?_, ?_⟩
          · refine Finset.mem_biUnion.mpr ⟨((c₂, g₁, g₂), (A_M, S_M)), ?_, ?_⟩
            · exact Finset.mem_product.mpr
                ⟨Finset.mem_product.mpr ⟨Finset.mem_univ c₂, Finset.mem_product.mpr
                  ⟨(monicOfDegree_finite _).mem_toFinset.mpr hg₁,
                   (monicOfDegree_finite _).mem_toFinset.mpr hg₂⟩⟩,
                 Finset.mem_product.mpr ⟨(monicOfDegree_finite _).mem_toFinset.mpr hAM,
                   (monicOfDegree_finite _).mem_toFinset.mpr hSM⟩⟩
            · refine Finset.mem_map.mpr ⟨(b, V₁), Finset.mem_product.mpr ⟨?_, ?_⟩, rfl⟩
              · exact Finset.mem_filter.mpr
                  ⟨(monicOfDegree_finite _).mem_toFinset.mpr hq.2.1, hg₁_dvd⟩
              · exact (hV1fin g₂).mem_toFinset.mpr hV₁_mem
          · refine ⟨hpx_save, rfl, hQ₂_eq, hQ₁_eq, hSM_sqf, ?_⟩
            rw [← hQ₂_eq]
            exact hM₂_eq
        -- Bound each fiber `fibP param` by `boundVI_kernel_le * boundVI_fixed_bdQ1_ac_le`.
        have hfibP_le : ∀ param ∈ Params,
            Set.ncard (fibP param) ≤
              Fintype.card F ^ (ℓ - M) * 2 ^ (min ℓ M + (D_rem - k₂)) *
                Fintype.card F ^ ((m + 1) / 2) := by
          rintro ⟨⟨⟨c₂, g₁, g₂⟩, ⟨A_M, S_M⟩⟩, ⟨b, V₁⟩⟩ hparam
          obtain ⟨p, hp, hmap_eq⟩ := Finset.mem_biUnion.mp hparam
          obtain ⟨bv, hbv, hpair_eq⟩ := Finset.mem_map.mp hmap_eq
          have hp_eq : p = ((c₂, g₁, g₂), (A_M, S_M)) := (Prod.mk.inj hpair_eq).1
          have hbv_eq : bv = (b, V₁) := (Prod.mk.inj hpair_eq).2
          subst hp_eq; subst hbv_eq
          have hg₁ : g₁ ∈ monicOfDegree F t₁ :=
            (monicOfDegree_finite _).mem_toFinset.mp (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp hp).1).2).1
          have hg₂ : g₂ ∈ monicOfDegree F t₂ :=
            (monicOfDegree_finite _).mem_toFinset.mp (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp hp).1).2).2
          have hAM : A_M ∈ monicOfDegree F a_M :=
            (monicOfDegree_finite _).mem_toFinset.mp (Finset.mem_product.mp (Finset.mem_product.mp hp).2).1
          have hSM : S_M ∈ monicOfDegree F s_M :=
            (monicOfDegree_finite _).mem_toFinset.mp (Finset.mem_product.mp (Finset.mem_product.mp hp).2).2
          have hb : b ∈ monicOfDegree F d_b :=
            (monicOfDegree_finite _).mem_toFinset.mp (Finset.mem_filter.mp (Finset.mem_product.mp hbv).1).1
          by_cases hne : (fibP (((c₂, g₁, g₂), (A_M, S_M)), (b, V₁))).Nonempty
          · obtain ⟨px₀, hpx₀, hb₀, hQ₂₀, hQ₁₀, hSM_sqf, hM₂_eq⟩ := hne
            have hV₁_ne : V₁ ≠ 0 := by
              intro h0; rw [h0, mul_zero] at hQ₁₀; exact hpx₀.1.2.2.2.1 hQ₁₀
            set Q₂ := Polynomial.C (c₂ : F) * (g₁ * g₂ * (A_M ^ 2 * S_M))
            have hQ₂_ne : Q₂ ≠ 0 := by rw [← hQ₂₀]; exact hpx₀.1.2.2.2.2.2
            have hQ₂_deg : Q₂.natDegree = k₂ := by
              dsimp only [Q₂]
              rw [Polynomial.natDegree_C_mul c₂.ne_zero,
                Polynomial.natDegree_mul (hg₁.1.mul hg₂.1).ne_zero ((hAM.1.pow 2).mul hSM.1).ne_zero,
                Polynomial.natDegree_mul hg₁.1.ne_zero hg₂.1.ne_zero,
                Polynomial.natDegree_mul (hAM.1.pow 2).ne_zero hSM.1.ne_zero,
                Polynomial.natDegree_pow, hg₁.2, hg₂.2, hAM.2, hSM.2]
              omega
            -- Split `fibP` over `(P, d) ∈ SolPD`.
            let SolPD : Set (F[X] × F[X]) :=
              {pd | pd.1 ∈ monicOfDegree F ℓ ∧ pd.2 ∈ monicOfDegree F d_d ∧
                b * V₁ * pd.1 ^ 2 + pd.2 * Q₂ = polySqrt (Polynomial.derivative (b * pd.2 * h))}
            have hSolPD_fin : SolPD.Finite :=
              ((monicOfDegree_finite ℓ).prod (monicOfDegree_finite d_d)).subset fun _ h ↦ ⟨h.1, h.2.1⟩
            let PDfin := hSolPD_fin.toFinset
            let fibPD : F[X] × F[X] → Set (F[X] × (F[X] × F[X] × F[X] × F[X])) := fun pd ↦
              {px ∈ fibP (((c₂, g₁, g₂), (A_M, S_M)), (b, V₁)) | px.1 = pd.1 ∧ px.2.2.2.2 = pd.2}
            have hcovPD : fibP (((c₂, g₁, g₂), (A_M, S_M)), (b, V₁)) ⊆
                ⋃ pd ∈ (PDfin : Set _), fibPD pd := by
              rintro ⟨P, ⟨a, b', c, d⟩⟩ hmem
              have hmem_save := hmem
              obtain ⟨⟨⟨hPm, hq, _, _, _, _⟩, _, _, _, _⟩, hb', hQ₂e, hQ₁e, _, _⟩ := hmem
              dsimp only at hb' hQ₂e hQ₁e
              subst hb'
              obtain ⟨hPpr, hPdeg, _⟩ := mem_primesOfDegCoprime.mp hPm
              have hcr := wronskianSqrt_cross_identity hq.2.2.2.2.1
              dsimp only at hcr
              have hcr' : b' * V₁ * P ^ 2 + d * Q₂ = polySqrt (Polynomial.derivative (b' * d * h)) := by
                rw [← hcr, hQ₁e, hQ₂e]; dsimp only [Q₂]; ring
              exact Set.mem_iUnion₂.mpr ⟨(P, d),
                hSolPD_fin.mem_toFinset.mpr ⟨⟨hPpr.1, hPdeg⟩, hq.2.2.2.1, hcr'⟩, hmem_save, rfl, rfl⟩
            have hffPD : ∀ pd ∈ PDfin, (fibPD pd).Finite := fun _ _ ↦
              ((primesOfDegCoprime F h ℓ).finite_toSet.prod (smallQuads_finite h n d_b d_d)).subset
                fun _ hx ↦ ⟨hx.1.1.1.1, hx.1.1.1.2.1⟩
            have hUfinPD : (⋃ pd ∈ (PDfin : Set _), fibPD pd).Finite := PDfin.finite_toSet.biUnion hffPD
            have hPD_bound : PDfin.card ≤ Fintype.card F ^ (ℓ - M) * 2 ^ (min ℓ M + (D_rem - k₂)) := by
              rw [← Set.ncard_coe_finset, hSolPD_fin.coe_toFinset]
              have hk := boundVI_kernel_le (h := h) (d_d := d_d) (ℓ := ℓ) hb hQ₂_ne hV₁_ne hAM.1 hSM.1 hSM_sqf hM₂_eq
              rwa [hAM.2, hSM.2, hQ₂_deg] at hk
            calc Set.ncard (fibP (((c₂, g₁, g₂), (A_M, S_M)), (b, V₁)))
                ≤ Set.ncard (⋃ pd ∈ (PDfin : Set _), fibPD pd) := Set.ncard_le_ncard hcovPD hUfinPD
              _ ≤ ∑ pd ∈ PDfin, Set.ncard (fibPD pd) := ncard_biUnion_finset_le' PDfin fibPD hffPD
              _ ≤ ∑ _pd ∈ PDfin, Fintype.card F ^ ((m + 1) / 2) := by
                  refine Finset.sum_le_sum fun ⟨P, d⟩ hpd ↦ ?_
                  have hd : d ∈ monicOfDegree F d_d := (hSolPD_fin.mem_toFinset.mp hpd).2.1
                  by_cases hcop_bd : IsCoprime b d
                  · let Sac : Set (F[X] × F[X]) :=
                      {ac | (ac.1, b, ac.2, d) ∈ smallQuads F h n d_b d_d ∧
                        wronskianSqrt d ac.1 = P ^ 2 * V₁}
                    have hSac_fin : Sac.Finite :=
                      ((monicOfDegree_finite _).prod (monicOfDegree_finite _)).subset
                        fun ac hac ↦ ⟨hac.1.1, hac.1.2.2.1⟩
                    have hmaps : Set.MapsTo (fun px : F[X] × (F[X] × F[X] × F[X] × F[X]) ↦
                        (px.2.1, px.2.2.2.1)) (fibPD (P, d)) Sac := by
                      rintro ⟨P', ⟨a, b', c, d'⟩⟩ ⟨⟨⟨⟨_, hq, _, _, _, _⟩, _⟩, hb', _, hQ₁', _, _⟩, hP', hd'⟩
                      dsimp only at hb' hQ₁' hP' hd'
                      subst hb'; subst hP'; subst hd'
                      exact ⟨hq, hQ₁'⟩
                    have hinj : Set.InjOn (fun px : F[X] × (F[X] × F[X] × F[X] × F[X]) ↦
                        (px.2.1, px.2.2.2.1)) (fibPD (P, d)) := by
                      rintro ⟨P₁, ⟨a₁, b₁, c₁, d₁⟩⟩ ⟨⟨_, hb₁, _, _, _, _⟩, hP₁, hd₁⟩
                             ⟨P₂, ⟨a₂, b₂, c₂, d₂⟩⟩ ⟨⟨_, hb₂, _, _, _, _⟩, hP₂, hd₂⟩ he
                      have hae : a₁ = a₂ := congrArg Prod.fst he
                      have hce : c₁ = c₂ := congrArg Prod.snd he
                      have hPe : P₁ = P₂ := hP₁.trans hP₂.symm
                      have hbe : b₁ = b₂ := hb₁.trans hb₂.symm
                      have hde : d₁ = d₂ := hd₁.trans hd₂.symm
                      subst hPe; subst hae; subst hbe; subst hce; subst hde; rfl
                    exact (Set.ncard_le_ncard_of_injOn _ hmaps hinj hSac_fin).trans
                      (boundVI_fixed_bdQ1_ac_le hd hcop_bd)
                  · have hempty : fibPD (P, d) = ∅ := by
                      ext ⟨P', ⟨a, b', c, d'⟩⟩
                      simp only [fibPD, fibP, Strat4, PairSet, S1, Set.mem_ofPred_eq,
                        Set.mem_empty_iff_false, iff_false, not_and]
                      rintro ⟨⟨⟨_, hq, _, _, _, _⟩, _⟩, hb', _, _, _, _⟩ _ hd'
                      subst hb'; subst hd'
                      exact hcop_bd hq.2.2.2.2.2.1
                    rw [hempty, Set.ncard_empty]; exact Nat.zero_le _
              _ = PDfin.card * Fintype.card F ^ ((m + 1) / 2) := by simp
              _ ≤ Fintype.card F ^ (ℓ - M) * 2 ^ (min ℓ M + (D_rem - k₂)) *
                    Fintype.card F ^ ((m + 1) / 2) := Nat.mul_le_mul_right _ hPD_bound
          · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.ncard_empty]; exact Nat.zero_le _
        have hffP : ∀ param ∈ Params, (fibP param).Finite := fun _ _ ↦
          ((primesOfDegCoprime F h ℓ).finite_toSet.prod (smallQuads_finite h n d_b d_d)).subset
            fun _ hx ↦ ⟨hx.1.1.1, hx.1.1.2.1⟩
        have hUfinP : (⋃ param ∈ (Params : Set _), fibP param).Finite := Params.finite_toSet.biUnion hffP
        -- Exact exponent identity: `d_b + K₁ + (m + 1) / 2 = n`!
        have hexp_n : d_b + K₁ + (m + 1) / 2 = n := by omega
        -- Combine with `boundVI_tradeoff_nat`!
        have htrade := boundVI_tradeoff_nat (D_rem := D_rem) (ℓ := ℓ) hq2 (show M ≤ k₂ by omega) hk₂_le
        calc Set.ncard (Strat4 ((t₁, t₂), (a_M, s_M)))
            ≤ Set.ncard (⋃ param ∈ (Params : Set _), fibP param) := Set.ncard_le_ncard hcovP hUfinP
          _ ≤ ∑ param ∈ Params, Set.ncard (fibP param) := ncard_biUnion_finset_le' Params fibP hffP
          _ ≤ ∑ _param ∈ Params,
                Fintype.card F ^ (ℓ - M) * 2 ^ (min ℓ M + (D_rem - k₂)) *
                  Fintype.card F ^ ((m + 1) / 2) := Finset.sum_le_sum hfibP_le
          _ = Params.card * (Fintype.card F ^ (ℓ - M) * 2 ^ (min ℓ M + (D_rem - k₂)) *
                Fintype.card F ^ ((m + 1) / 2)) := by simp
          _ ≤ (Fintype.card F * Fintype.card F ^ d_b * Fintype.card F ^ (K₁ - 2 * ℓ) *
                Fintype.card F ^ M) *
                (Fintype.card F ^ (ℓ - M) * 2 ^ (min ℓ M + (D_rem - k₂)) *
                  Fintype.card F ^ ((m + 1) / 2)) := Nat.mul_le_mul_right _ hParams_card
          _ = Fintype.card F * Fintype.card F ^ (d_b + (K₁ - 2 * ℓ) + (m + 1) / 2) *
                (Fintype.card F ^ max M ℓ * 2 ^ (min ℓ M + (D_rem - k₂))) := by
              have hM_max : Fintype.card F ^ M * Fintype.card F ^ (ℓ - M) =
                  Fintype.card F ^ max M ℓ := by
                rw [← pow_add]; congr 1; omega
              have h1 : Fintype.card F ^ d_b * Fintype.card F ^ (K₁ - 2 * ℓ) *
                  Fintype.card F ^ ((m + 1) / 2) =
                  Fintype.card F ^ (d_b + (K₁ - 2 * ℓ) + (m + 1) / 2) := by
                rw [← pow_add, ← pow_add]
              calc Fintype.card F * Fintype.card F ^ d_b * Fintype.card F ^ (K₁ - 2 * ℓ) *
                    Fintype.card F ^ M *
                    (Fintype.card F ^ (ℓ - M) * 2 ^ (min ℓ M + (D_rem - k₂)) *
                      Fintype.card F ^ ((m + 1) / 2))
                  = Fintype.card F * (Fintype.card F ^ d_b * Fintype.card F ^ (K₁ - 2 * ℓ) *
                      Fintype.card F ^ ((m + 1) / 2)) *
                      (Fintype.card F ^ M * Fintype.card F ^ (ℓ - M) *
                        2 ^ (min ℓ M + (D_rem - k₂))) := by ring
                _ = _ := by rw [h1, hM_max]
          _ ≤ Fintype.card F * Fintype.card F ^ (d_b + (K₁ - 2 * ℓ) + (m + 1) / 2) *
                (Fintype.card F ^ max K₂ ℓ * 2 ^ (min ℓ K₂ + (D_rem - K₂))) :=
              Nat.mul_le_mul_left _ htrade
          _ = Fintype.card F * Fintype.card F ^ (n + max K₂ ℓ - 2 * ℓ) *
                2 ^ (min ℓ K₂ + (D_rem - K₂)) := by
              rw [← mul_assoc, mul_assoc (Fintype.card F), ← pow_add,
                show d_b + (K₁ - 2 * ℓ) + (m + 1) / 2 + max K₂ ℓ = n + max K₂ ℓ - 2 * ℓ by omega]
      · have hempty : Strat4 ((t₁, t₂), (a_M, s_M)) = ∅ := by
          ext px
          simp only [Strat4, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
          intro _ h1 h2 h3 _; exact hvalid ⟨h1, h2, h3⟩
        rw [hempty, Set.ncard_empty]; exact Nat.zero_le _
    have hS4fin : ∀ idx ∈ Idx, (Strat4 idx).Finite := fun _ _ ↦
      ((primesOfDegCoprime F h ℓ).finite_toSet.prod (smallQuads_finite h n d_b d_d)).subset
        fun _ hx ↦ ⟨hx.1.1, hx.1.2.1⟩
    have hUfin4 : (⋃ idx ∈ (Idx : Set _), Strat4 idx).Finite := Idx.finite_toSet.biUnion hS4fin
    have hpart1 : ∑ P ∈ primesOfDegCoprime F h ℓ, Set.ncard (S1 P) ≤
        (n + 1) ^ 4 * Fintype.card F * 2 ^ (h.natDegree / 2 + 2) *
          Fintype.card F ^ (n + max K₂ ℓ - 2 * ℓ) *
          2 ^ (min ℓ K₂ + (d_d - n / 2)) := by
      have hDrem_le : D_rem - K₂ ≤ (d_d - n / 2) + (h.natDegree / 2 + 2) := by omega
      calc ∑ P ∈ primesOfDegCoprime F h ℓ, Set.ncard (S1 P)
          = Set.ncard PairSet := hPair_eq
        _ ≤ Set.ncard (⋃ idx ∈ (Idx : Set _), Strat4 idx) := Set.ncard_le_ncard hcov4 hUfin4
        _ ≤ ∑ idx ∈ Idx, Set.ncard (Strat4 idx) := ncard_biUnion_finset_le' Idx Strat4 hS4fin
        _ ≤ ∑ _idx ∈ Idx, Fintype.card F * Fintype.card F ^ (n + max K₂ ℓ - 2 * ℓ) *
              2 ^ (min ℓ K₂ + (D_rem - K₂)) := Finset.sum_le_sum hstrat_le
        _ = (n + 1) ^ 4 * (Fintype.card F * Fintype.card F ^ (n + max K₂ ℓ - 2 * ℓ) *
              2 ^ (min ℓ K₂ + (D_rem - K₂))) := by rw [Finset.sum_const, smul_eq_mul, hIdx_card]
        _ ≤ (n + 1) ^ 4 * (Fintype.card F * Fintype.card F ^ (n + max K₂ ℓ - 2 * ℓ) *
              2 ^ (min ℓ K₂ + ((d_d - n / 2) + (h.natDegree / 2 + 2)))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
              (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)))
        _ = (n + 1) ^ 4 * Fintype.card F * 2 ^ (h.natDegree / 2 + 2) *
              Fintype.card F ^ (n + max K₂ ℓ - 2 * ℓ) *
              2 ^ (min ℓ K₂ + (d_d - n / 2)) := by
            rw [show min ℓ K₂ + ((d_d - n / 2) + (h.natDegree / 2 + 2)) =
              (min ℓ K₂ + (d_d - n / 2)) + (h.natDegree / 2 + 2) by omega, pow_add]
            ring
    have hnat_tot : ∑ P ∈ primesOfDegCoprime F h ℓ, smallN_P2_coprime_ne_zero (F := F) h n d_b d_d P ≤
        n * (d_b + 1) * Fintype.card F ^ (shiftCap n) * Fintype.card F ^ (n - K₂) +
        (n + 1) ^ 4 * Fintype.card F * 2 ^ (h.natDegree / 2 + 2) *
          Fintype.card F ^ (n + max K₂ ℓ - 2 * ℓ) *
          2 ^ (min ℓ K₂ + (d_d - n / 2)) := by
      calc ∑ P ∈ primesOfDegCoprime F h ℓ, smallN_P2_coprime_ne_zero (F := F) h n d_b d_d P
          ≤ ∑ P ∈ primesOfDegCoprime F h ℓ, (Set.ncard (S0 P) + Set.ncard (S1 P)) :=
            Finset.sum_le_sum hsplit_P
        _ = (∑ P ∈ primesOfDegCoprime F h ℓ, Set.ncard (S0 P)) +
            (∑ P ∈ primesOfDegCoprime F h ℓ, Set.ncard (S1 P)) := Finset.sum_add_distrib
        _ ≤ _ := Nat.add_le_add hpart0 hpart1
    have hreal_tot : smallSumN_P2_ne_zero (F := F) h n d_b d_d ℓ ≤
        (n : ℝ) * ((d_b : ℝ) + 1) * q ^ (shiftCap n) * q ^ (n - K₂) +
        ((n : ℝ) + 1) ^ 4 * q * (2 : ℝ) ^ (h.natDegree / 2 + 2) *
          q ^ (n + max K₂ ℓ - 2 * ℓ) * (2 : ℝ) ^ (min ℓ K₂ + (d_d - n / 2)) := by
      unfold smallSumN_P2_ne_zero
      simp only [q]
      exact_mod_cast hnat_tot
    have hpow_eq : q ^ (n + max K₂ ℓ - 2 * ℓ) =
        q ^ ((n : ℝ) + max (K₂ : ℝ) (ℓ : ℝ) - 2 * (ℓ : ℝ)) := by
      rw [← Real.rpow_natCast]
      congr 1
      have h2l_le : 2 * ℓ ≤ n + max K₂ ℓ := by omega
      rw [Nat.cast_sub h2l_le, Nat.cast_add, Nat.cast_max, Nat.cast_mul, Nat.cast_ofNat]
    simpa only [q, hpow_eq] using hreal_tot

end BoundVI

end ChowlaAndTwinPrimeOverFqT
end
