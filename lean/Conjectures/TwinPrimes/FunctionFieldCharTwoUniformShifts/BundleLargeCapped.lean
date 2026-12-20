import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleLargeBase
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleRedDivisor

/- LargeCapped -/
section
/-
Adapted from Zach Conn, char2-chowla-twin-primes, db019c0,
lean/New/TwinPrimes/LargePrimeMeasure.lean. Copyright (c) 2026 Zach Conn, Apache-2.0.
For the source notices see SignBStatements.lean. License in the repository LICENSE.
Extended the counting argument by removing large common factors with the shift.
-/

namespace ChowlaAndTwinPrimeOverFqT

open Submonoid UniqueFactorizationMonoid
open scoped Classical Polynomial


/-- The cutoff leaves room for the loss in counting the powerful part. -/
def shiftCap (n : ℕ) : ℕ := n / 500000

section Capped

variable {F : Type*} [Field F]

/-- Control of the common factors relevant to the two complementary fibers. -/
def SmallCommon (x h : F[X]) (n : ℕ) : Prop :=
  (EuclideanDomain.gcd x h).natDegree ≤ shiftCap n

lemma SmallCommon.bound {x h : F[X]} {n : ℕ} (small : SmallCommon x h n)
    (hh : h ≠ 0) {g : F[X]} (gx : g ∣ x) (gh : g ∣ h) :
    g.natDegree ≤ shiftCap n :=
  (Polynomial.natDegree_le_of_dvd (EuclideanDomain.dvd_gcd gx gh)
    (fun h0 ↦ hh (EuclideanDomain.gcd_eq_zero_iff.mp h0).2)).trans small

lemma SmallCommon.mul_bound {x h : F[X]} {n : ℕ} (small : SmallCommon x h n)
    (hh : h ≠ 0) {g p : F[X]} (gx : g ∣ x) (gh : g ∣ h * p) (hp : p ≠ 0) :
    g.natDegree ≤ shiftCap n + p.natDegree := by
  have g_dvd : g ∣ EuclideanDomain.gcd x h * p := by
    rw [EuclideanDomain.gcd_eq_gcd_ab, add_mul, mul_right_comm h]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left gx _) _) (dvd_mul_of_dvd_left gh _)
  have hg : EuclideanDomain.gcd x h ≠ 0 := fun h0 ↦ hh (EuclideanDomain.gcd_eq_zero_iff.mp h0).2
  have hdeg := Polynomial.natDegree_le_of_dvd g_dvd (mul_ne_zero hg hp)
  rw [Polynomial.natDegree_mul hg hp] at hdeg
  exact hdeg.trans (Nat.add_le_add_right small _)

noncomputable def smallDivisors (h : F[X]) (n : ℕ) : Finset F[X] :=
  (monicDivisors h).filter (fun g ↦ g.natDegree ≤ shiftCap n)

lemma mem_smallDivisors {h : F[X]} (hh : h ≠ 0) {n : ℕ} {g : F[X]} :
    g ∈ smallDivisors h n ↔ g.Monic ∧ g ∣ h ∧ g.natDegree ≤ shiftCap n := by
  simp only [smallDivisors, Finset.mem_filter, mem_monicDivisors hh, and_assoc]

variable [Fintype F]

lemma card_smallDivisors_le (h : F[X]) (n : ℕ) :
    (smallDivisors h n).card ≤ Fintype.card F ^ (shiftCap n + 1) := by
  have hs : (smallDivisors h n : Set F[X]) ⊆
      {g | g.degree < ((shiftCap n + 1 : ℕ) : WithBot ℕ)} := by
    intro g hg
    have hdeg := (Finset.mem_filter.mp (Finset.mem_coe.mp hg)).2
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree
      (by exact_mod_cast Nat.lt_succ_of_le hdeg)
  have hc := Set.ncard_le_ncard hs (finite_degree_lt _)
  rw [Set.ncard_coe_finset, ncard_degree_lt, Nat.card_eq_fintype_card] at hc
  exact hc

/-- Quadruples with two small gcds, excluding large common primes of the shift and Q₁. -/
def smallQuads (F : Type*) [Field F] [Fintype F] [CharP F 2] (h : F[X]) (n d_b d_d : ℕ) :
    Set (F[X] × F[X] × F[X] × F[X]) :=
  {q | q.1 ∈ monicOfDegree F (n - d_b) ∧ q.2.1 ∈ monicOfDegree F d_b ∧
       q.2.2.1 ∈ monicOfDegree F (n - d_d) ∧ q.2.2.2 ∈ monicOfDegree F d_d ∧
       q.1 * q.2.1 + h = q.2.2.1 * q.2.2.2 ∧ IsCoprime q.2.1 q.2.2.2 ∧
       SmallCommon q.2.1 h n ∧ SmallCommon q.2.2.2 h n ∧
       ∀ P ∈ primes F, shiftCap n < P.natDegree →
         P ^ 2 ∣ wronskianSqrt q.2.2.2 q.1 → IsCoprime P h}

lemma smallQuads_sub [CharP F 2] {h : F[X]} {n d_b d_d : ℕ} :
    smallQuads F h n d_b d_d ⊆ sum3Quads F h n d_b d_d := by
  rintro q ⟨ha, hb, hc, hd, heq, hcop, _⟩
  exact ⟨ha, hb, hc, hd, heq, hcop⟩

lemma smallQuads_finite [CharP F 2] (h : F[X]) (n d_b d_d : ℕ) :
    (smallQuads F h n d_b d_d).Finite :=
  (sum3Quads_finite h n d_b d_d).subset smallQuads_sub

/-- Core coprime count of Sum 3 quadruples with `IsCoprime P (b * d)` and `P ^ 2 ∣ wronskianSqrt d a`. -/
noncomputable def smallN_P2_coprime [CharP F 2] (h : F[X]) (n d_b d_d : ℕ) (P : F[X]) : ℕ :=
  Set.ncard {q ∈ smallQuads F h n d_b d_d |
    IsCoprime P (q.2.1 * q.2.2.2) ∧ P ^ 2 ∣ wronskianSqrt q.2.2.2 q.1}

/-- Nonzero-`Q₁` core coprime count of Sum 3 quadruples with `IsCoprime P (b * d)`,
`wronskianSqrt d a ≠ 0`, and `P ^ 2 ∣ wronskianSqrt d a`. -/
noncomputable def smallN_P2_coprime_ne_zero [CharP F 2] (h : F[X]) (n d_b d_d : ℕ) (P : F[X]) : ℕ :=
  Set.ncard {q ∈ smallQuads F h n d_b d_d |
    IsCoprime P (q.2.1 * q.2.2.2) ∧ wronskianSqrt q.2.2.2 q.1 ≠ 0 ∧
      P ^ 2 ∣ wronskianSqrt q.2.2.2 q.1}

/-- Sum of `smallN_P2_coprime P` over all monic primes `P` of degree `ℓ` coprime to `h`. -/
noncomputable def smallSumN_P2 [CharP F 2] (h : F[X]) (n d_b d_d ℓ : ℕ) : ℝ :=
  ∑ P ∈ primesOfDegCoprime F h ℓ, (smallN_P2_coprime h n d_b d_d P : ℝ)

/-- Sum of `smallN_P2_coprime_ne_zero P` over all monic primes `P` of degree `ℓ` coprime to `h`. -/
noncomputable def smallSumN_P2_ne_zero [CharP F 2] (h : F[X]) (n d_b d_d ℓ : ℕ) : ℝ :=
  ∑ P ∈ primesOfDegCoprime F h ℓ, (smallN_P2_coprime_ne_zero h n d_b d_d P : ℝ)

/-- Core Sum 3 prime-square count restricted to `(powPart d).natDegree < r_d_cut`. -/
noncomputable def smallSumN_P2_small_pow_d (F : Type*) [Field F] [Fintype F] [CharP F 2]
    (h : F[X]) (n d_b d_d ℓ r_d_cut : ℕ) : ℝ :=
  ∑ P ∈ primesOfDegCoprime F h ℓ,
    (Set.ncard {q ∈ smallQuads F h n d_b d_d |
      (powPart q.2.2.2).natDegree < r_d_cut ∧
      IsCoprime P (q.2.1 * q.2.2.2) ∧
      wronskianSqrt q.2.2.2 q.1 ≠ 0 ∧
      P ^ 2 ∣ wronskianSqrt q.2.2.2 q.1} : ℝ)

lemma ncard_small_dvd_Q1_fixed_bd_le [CharP F 2]
    {h : F[X]} {n d_b d_d : ℕ}
    {b d M : F[X]} (hd : d ∈ monicOfDegree F d_d)
    (hcop : IsCoprime b d) (hM : M ≠ 0) :
    Set.ncard {ac : F[X] × F[X] |
        (ac.1, b, ac.2, d) ∈ smallQuads F h n d_b d_d ∧ M ∣ wronskianSqrt d ac.1} ≤
      Fintype.card F ^ ((n - d_b - d_d) -
        min (M / EuclideanDomain.gcd M d).natDegree ((n - d_b - d_d) / 2)) := by
  refine le_trans (Set.ncard_le_ncard ?_ ?_) (ncard_sum3_dvd_Q1_fixed_bd_le
    (h := h) (n := n) (d_b := d_b) hd hcop hM)
  · exact fun _ hx ↦ ⟨smallQuads_sub hx.1, hx.2⟩
  · exact ((monicOfDegree_finite _).prod (monicOfDegree_finite _)).subset
      fun ac hac ↦ ⟨hac.1.1, hac.1.2.2.1⟩

end Capped

end ChowlaAndTwinPrimeOverFqT
end

/- LargeElementary -/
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

section BoundsI_and_IV

variable {F : Type*} [Field F] [Fintype F] [CharP F 2]

set_option maxHeartbeats 2000000 in
/-- **Bound I (`boundI_count_le`):**
for `d_b + d_d ≤ n` and any `ℓ : ℕ`,
`smallSumN_P2 h n d_b d_d ℓ ≤ |F| ^ (n + ℓ - min (2 * ℓ) ((n - d_b - d_d) / 2))`.
(In particular, `≤ |F| * |F| ^ (n + ℓ - min (2 * ℓ) ((n - d_b - d_d) / 2))`.) -/
theorem boundI_count_le {h : F[X]} {n d_b d_d ℓ : ℕ} (hsum : d_b + d_d ≤ n) :
    smallSumN_P2 (F := F) h n d_b d_d ℓ ≤
      (Fintype.card F : ℝ) ^ ((n + ℓ - min (2 * ℓ) ((n - d_b - d_d) / 2) : ℕ) : ℝ) := by
  set m : ℕ := n - d_b - d_d
  have hperP : ∀ P ∈ primesOfDegCoprime F h ℓ,
      smallN_P2_coprime (F := F) h n d_b d_d P ≤ Fintype.card F ^ (n - min (2 * ℓ) (m / 2)) := by
    intro P hP
    obtain ⟨hPpr, hPdeg, _⟩ := mem_primesOfDegCoprime.mp hP
    let Bfin : Finset F[X] := (monicOfDegree_finite (F := F) d_b).toFinset
    let Dfin : Finset F[X] := (monicOfDegree_finite (F := F) d_d).toFinset
    let BD : Finset (F[X] × F[X]) := Bfin ×ˢ Dfin
    let S := {q ∈ smallQuads F h n d_b d_d |
      IsCoprime P (q.2.1 * q.2.2.2) ∧ P ^ 2 ∣ wronskianSqrt q.2.2.2 q.1}
    let fiber : F[X] × F[X] → Set (F[X] × F[X] × F[X] × F[X]) := fun bd ↦
      {q ∈ S | q.2.1 = bd.1 ∧ q.2.2.2 = bd.2}
    have hcover : S ⊆ ⋃ bd ∈ (BD : Set (F[X] × F[X])), fiber bd := by
      rintro ⟨a, b, c, d⟩ ⟨hq, hcopP, hP2⟩
      refine Set.mem_iUnion₂.mpr ⟨(b, d), ?_, ⟨hq, hcopP, hP2⟩, rfl, rfl⟩
      exact Finset.mem_product.mpr
        ⟨(monicOfDegree_finite d_b).mem_toFinset.mpr hq.2.1,
         (monicOfDegree_finite d_d).mem_toFinset.mpr hq.2.2.2.1⟩
    have hff : ∀ bd ∈ BD, (fiber bd).Finite :=
      fun _ _ ↦ (smallQuads_finite h n d_b d_d).subset fun _ hx ↦ hx.1.1
    have hUfin : (⋃ bd ∈ (BD : Set (F[X] × F[X])), fiber bd).Finite :=
      BD.finite_toSet.biUnion hff
    calc Set.ncard S
        ≤ Set.ncard (⋃ bd ∈ (BD : Set (F[X] × F[X])), fiber bd) := Set.ncard_le_ncard hcover hUfin
      _ ≤ ∑ bd ∈ BD, Set.ncard (fiber bd) := ncard_biUnion_finset_le' BD fiber hff
      _ ≤ ∑ _bd ∈ BD, Fintype.card F ^ (m - min (2 * ℓ) (m / 2)) := by
          refine Finset.sum_le_sum fun ⟨b, d⟩ hbd ↦ ?_
          by_cases hcond : IsCoprime b d ∧ IsCoprime P d
          · have hb : b ∈ monicOfDegree F d_b :=
              (monicOfDegree_finite d_b).mem_toFinset.mp (Finset.mem_product.mp hbd).1
            have hd : d ∈ monicOfDegree F d_d :=
              (monicOfDegree_finite d_d).mem_toFinset.mp (Finset.mem_product.mp hbd).2
            let S' : Set (F[X] × F[X]) :=
              {ac | (ac.1, b, ac.2, d) ∈ smallQuads F h n d_b d_d ∧ P ^ 2 ∣ wronskianSqrt d ac.1}
            have hS'fin : S'.Finite :=
              ((monicOfDegree_finite _).prod (monicOfDegree_finite _)).subset
                fun ac hac ↦ ⟨hac.1.1, hac.1.2.2.1⟩
            have hmaps : Set.MapsTo (fun q : F[X] × F[X] × F[X] × F[X] ↦ (q.1, q.2.2.1))
                (fiber (b, d)) S' := by
              rintro ⟨a, b', c, d'⟩ ⟨⟨hq, _, hP2⟩, rfl, rfl⟩
              exact ⟨hq, hP2⟩
            have hinj : Set.InjOn (fun q : F[X] × F[X] × F[X] × F[X] ↦ (q.1, q.2.2.1))
                (fiber (b, d)) := by
              rintro ⟨a₁, b₁, c₁, d₁⟩ ⟨_, rfl, rfl⟩ ⟨a₂, b₂, c₂, d₂⟩ ⟨_, rfl, rfl⟩ h
              cases h; rfl
            have hcopP2 : IsCoprime (P ^ 2) d := hcond.2.pow_left
            have hg_unit : IsUnit (EuclideanDomain.gcd (P ^ 2) d) :=
              hcopP2.isUnit_of_dvd' (EuclideanDomain.gcd_dvd_left _ _)
                (EuclideanDomain.gcd_dvd_right _ _)
            have hdeg_div : (P ^ 2 / EuclideanDomain.gcd (P ^ 2) d).natDegree = 2 * ℓ := by
              have hP2_ne : P ^ 2 ≠ 0 := (hPpr.1.pow 2).ne_zero
              have hmul := EuclideanDomain.mul_div_cancel' hg_unit.ne_zero
                (EuclideanDomain.gcd_dvd_left (P ^ 2) d)
              have hq_ne : P ^ 2 / EuclideanDomain.gcd (P ^ 2) d ≠ 0 :=
                fun h0 ↦ hP2_ne (by rw [← hmul, h0, mul_zero])
              have hdeg_mul := Polynomial.natDegree_mul hg_unit.ne_zero hq_ne
              rw [hmul, Polynomial.natDegree_eq_zero_of_isUnit hg_unit, zero_add,
                Polynomial.natDegree_pow, hPdeg] at hdeg_mul
              exact hdeg_mul.symm
            have hbound := ncard_small_dvd_Q1_fixed_bd_le (h := h) (n := n) (d_b := d_b) hd hcond.1 (hPpr.1.pow 2).ne_zero
            rw [hdeg_div] at hbound
            exact (Set.ncard_le_ncard_of_injOn _ hmaps hinj hS'fin).trans hbound
          · have hempty : fiber (b, d) = ∅ := by
              ext ⟨a, b', c, d'⟩
              simp only [fiber, S, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
              rintro ⟨hq, hcopP, _⟩ rfl rfl
              exact hcond ⟨hq.2.2.2.2.2.1, IsCoprime.of_mul_right_right hcopP⟩
            rw [hempty, Set.ncard_empty]
            exact Nat.zero_le _
      _ = BD.card * Fintype.card F ^ (m - min (2 * ℓ) (m / 2)) := by simp
      _ = Fintype.card F ^ d_b * Fintype.card F ^ d_d *
            Fintype.card F ^ (m - min (2 * ℓ) (m / 2)) := by
          rw [Finset.card_product]
          have hB : Bfin.card = Fintype.card F ^ d_b := by
            rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_monicOfDegree,
              Nat.card_eq_fintype_card]
          have hD : Dfin.card = Fintype.card F ^ d_d := by
            rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_monicOfDegree,
              Nat.card_eq_fintype_card]
          rw [hB, hD]
      _ = Fintype.card F ^ (n - min (2 * ℓ) (m / 2)) := by
          rw [← pow_add, ← pow_add]
          congr 1; omega
  have hnat : ∑ P ∈ primesOfDegCoprime F h ℓ, smallN_P2_coprime (F := F) h n d_b d_d P ≤
      Fintype.card F ^ (n + ℓ - min (2 * ℓ) (m / 2)) := by
    calc ∑ P ∈ primesOfDegCoprime F h ℓ, smallN_P2_coprime (F := F) h n d_b d_d P
        ≤ ∑ _P ∈ primesOfDegCoprime F h ℓ, Fintype.card F ^ (n - min (2 * ℓ) (m / 2)) :=
          Finset.sum_le_sum hperP
      _ = (primesOfDegCoprime F h ℓ).card * Fintype.card F ^ (n - min (2 * ℓ) (m / 2)) := by simp
      _ ≤ Fintype.card F ^ ℓ * Fintype.card F ^ (n - min (2 * ℓ) (m / 2)) :=
          Nat.mul_le_mul_right _ (card_primesOfDegCoprime_le h ℓ)
      _ = Fintype.card F ^ (n + ℓ - min (2 * ℓ) (m / 2)) := by
          rw [← pow_add]
          congr 1; omega
  rw [Real.rpow_natCast]
  unfold smallSumN_P2
  exact_mod_cast hnat

/-- For fixed `(a, d)` with `a ∈ M_{n - d_b}`, `d ∈ M_{d_d}`, `d_b ≤ d_d`, and `h ≠ 0`,
there are at most `|F| ^ (shiftCap n)` pairs `(b, c)` with `(a, b, c, d) ∈ smallQuads F h n d_b d_d`. -/
lemma ncard_sum3_fixed_ad_le {h : F[X]} (hh : h ≠ 0) {n d_b d_d : ℕ} (hbd : d_b ≤ d_d)
    {a d : F[X]} (hd : d ∈ monicOfDegree F d_d) :
    Set.ncard {bc : F[X] × F[X] | (a, bc.1, bc.2, d) ∈ smallQuads F h n d_b d_d} ≤
      Fintype.card F ^ (shiftCap n) := by
  set S : Set (F[X] × F[X]) := {bc | (a, bc.1, bc.2, d) ∈ smallQuads F h n d_b d_d}
  by_cases hS : S.Nonempty
  · obtain ⟨⟨b₀, c₀⟩, ha₀, hb₀, hc₀, _, heq₀, _, _, hcap, _⟩ := hS
    set g := EuclideanDomain.gcd a d
    have hg_ne : g ≠ 0 := fun h0 ↦ hd.1.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h0).2
    have hg_dvd_h : g ∣ h := by
      have hh_eq : h = c₀ * d - a * b₀ := eq_sub_of_add_eq' heq₀
      rw [hh_eq]
      exact dvd_sub (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_right a d) c₀)
        (dvd_mul_of_dvd_left (EuclideanDomain.gcd_dvd_left a d) b₀)
    have hg_deg : g.natDegree ≤ (shiftCap n) := hcap.bound hh (EuclideanDomain.gcd_dvd_right _ _) hg_dvd_h
    set d' := d / g
    have hd_eq : d = g * d' :=
      (EuclideanDomain.mul_div_cancel' hg_ne (EuclideanDomain.gcd_dvd_right a d)).symm
    have hd'_ne : d' ≠ 0 := fun h0 ↦ hd.1.ne_zero (by rw [hd_eq, h0, mul_zero])
    have hd'_deg : d'.natDegree = d_d - g.natDegree := by
      have h1 := Polynomial.natDegree_mul hg_ne hd'_ne
      rw [← hd_eq, hd.2] at h1
      omega
    have hcop_ad' : IsCoprime (a / g) d' := isCoprime_div_gcd ha₀.1.ne_zero
    let T : Set F[X] := {b ∈ monicOfDegree F d_b | d' ∣ b - b₀}
    have hTfin : T.Finite := (monicOfDegree_finite d_b).subset fun _ hb ↦ hb.1
    have hmaps : Set.MapsTo Prod.fst S T := by
      rintro ⟨b, c⟩ ⟨_, hb, _, _, heq, _⟩
      refine ⟨hb, ?_⟩
      have hmul : a * (b - b₀) = (c - c₀) * d := by linear_combination heq - heq₀
      have ha_eq : a = g * (a / g) :=
        (EuclideanDomain.mul_div_cancel' hg_ne (EuclideanDomain.gcd_dvd_left a d)).symm
      have hdvd : g * d' ∣ g * ((a / g) * (b - b₀)) := by
        rw [← hd_eq, ← mul_assoc, ← ha_eq, hmul]
        exact dvd_mul_left d (c - c₀)
      exact hcop_ad'.symm.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left hg_ne).mp hdvd)
    have hinj : Set.InjOn Prod.fst S := by
      rintro ⟨b₁, c₁⟩ h₁ ⟨b₂, c₂⟩ h₂ hb_eq
      dsimp only at hb_eq
      subst hb_eq
      have hceq : c₁ = c₂ := mul_right_cancel₀ hd.1.ne_zero (by
        rw [← h₁.2.2.2.2.1, ← h₂.2.2.2.2.1])
      subst hceq
      rfl
    calc Set.ncard S
        ≤ Set.ncard T := Set.ncard_le_ncard_of_injOn Prod.fst hmaps hinj hTfin
      _ ≤ Nat.card F ^ (d_b - d'.natDegree) := ncard_monic_dvd_sub_le hd'_ne b₀
      _ = Fintype.card F ^ (d_b - d'.natDegree) := by rw [Nat.card_eq_fintype_card]
      _ ≤ Fintype.card F ^ (shiftCap n) := Nat.pow_le_pow_right Fintype.card_pos (by omega)
  · rw [Set.not_nonempty_iff_eq_empty.mp hS, Set.ncard_empty]
    exact Nat.zero_le _

set_option maxHeartbeats 2000000 in
/-- **Bound IV (`boundIV_count_le`):**
for `4 ≤ |F|`, `h ≠ 0`, `d_b ≤ d_d`, `d_b + d_d ≤ n`, and any `ℓ : ℕ`,
`smallSumN_P2_ne_zero h n d_b d_d ℓ ≤ 2 * |F| ^ (shiftCap n) * |F| ^ ((n + d_d - d_b : ℝ) - ℓ)`.
(Handles arbitrary non-squarefree `d` unconditionally with no extra exponential loss!) -/
theorem boundIV_count_le (hq : 4 ≤ Fintype.card F)
    {h : F[X]} (hh : h ≠ 0) {n d_b d_d ℓ : ℕ}
    (hbd : d_b ≤ d_d) (hsum : d_b + d_d ≤ n) :
    smallSumN_P2_ne_zero (F := F) h n d_b d_d ℓ ≤
      2 * (Fintype.card F : ℝ) ^ (shiftCap n) *
        (Fintype.card F : ℝ) ^ (((n + d_d - d_b : ℕ) : ℝ) - (ℓ : ℝ)) := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hq4 : (4 : ℝ) ≤ q := by simp only [q]; exact_mod_cast hq
  have hqpos : (0 : ℝ) < q := by linarith
  -- If `2 * ℓ > (n - d_b + d_d) / 2`, then `smallSumN_P2_ne_zero = 0`.
  by_cases h2l_big : (n - d_b + d_d) / 2 < 2 * ℓ
  · have hzero : ∀ P ∈ primesOfDegCoprime F h ℓ, smallN_P2_coprime_ne_zero (F := F) h n d_b d_d P = 0 := by
      intro P hP
      obtain ⟨hPpr, hPdeg, _⟩ := mem_primesOfDegCoprime.mp hP
      have hempty : {q ∈ smallQuads F h n d_b d_d |
          IsCoprime P (q.2.1 * q.2.2.2) ∧ wronskianSqrt q.2.2.2 q.1 ≠ 0 ∧
            P ^ 2 ∣ wronskianSqrt q.2.2.2 q.1} = ∅ := by
        ext ⟨a, b, c, d⟩
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hqm _ hQne hP2
        have hle_Q : (wronskianSqrt d a).natDegree ≤ (n - d_b + d_d) / 2 := by
          rcases Nat.even_or_odd ((n - d_b) - d_d) with heven | hodd
          · have hlt := wronskianSqrt_degree_lt_of_even hqm.2.2.2.1 hqm.1 (by omega) heven
            rw [Polynomial.degree_eq_natDegree hQne, Nat.cast_lt] at hlt
            omega
          · have hmon := wronskianSqrt_mem_monicOfDegree_of_odd hqm.2.2.2.1 hqm.1 (by omega) hodd
            rw [hmon.2]
            omega
        have hle_P2 := Polynomial.natDegree_le_of_dvd hP2 hQne
        rw [Polynomial.natDegree_pow, hPdeg] at hle_P2
        omega
      unfold smallN_P2_coprime_ne_zero
      rw [hempty, Set.ncard_empty]
    unfold smallSumN_P2_ne_zero
    rw [Finset.sum_eq_zero fun P hP ↦ by simp [hzero P hP]]
    positivity
  · push Not at h2l_big
    -- Note `2 * ℓ ≤ n - d_b` since `d_d ≤ n - d_b`.
    have h2l_le_na : 2 * ℓ ≤ n - d_b := by omega
    have hperP : ∀ P ∈ primesOfDegCoprime F h ℓ,
        (smallN_P2_coprime_ne_zero (F := F) h n d_b d_d P : ℝ) ≤
          2 * q ^ (shiftCap n) * q ^ (d_d + (n - d_b - 2 * ℓ)) := by
      intro P hP
      obtain ⟨hPpr, hPdeg, _⟩ := mem_primesOfDegCoprime.mp hP
      let S := {x ∈ smallQuads F h n d_b d_d |
        IsCoprime P (x.2.1 * x.2.2.2) ∧ wronskianSqrt x.2.2.2 x.1 ≠ 0 ∧
          P ^ 2 ∣ wronskianSqrt x.2.2.2 x.1}
      -- Stratify by `s_d = g_d.natDegree` in `d = g_d ^ 2 * d_til` (`d_til` squarefree).
      let Piece : ℕ → Set (F[X] × F[X] × F[X] × F[X]) := fun s_d ↦
        {x ∈ S | ∃ g_d d_til : F[X], g_d ∈ monicOfDegree F s_d ∧
          d_til ∈ monicOfDegree F (d_d - 2 * s_d) ∧ Squarefree d_til ∧
          x.2.2.2 = g_d ^ 2 * d_til}
      have hcover : S ⊆ ⋃ s_d ∈ (Finset.range (d_d / 2 + 1) : Set ℕ), Piece s_d := by
        intro x hx
        obtain ⟨g_d, d_til, hg_m, hdt_m, hdt_sqf, hd_eq, _, hdeg_sum, _⟩ :=
          exists_sq_mul_squarefree hx.1.2.2.2.1.1
        rw [hx.1.2.2.2.1.2] at hdeg_sum
        have hs_mem : g_d.natDegree ∈ Finset.range (d_d / 2 + 1) := by
          rw [Finset.mem_range]; omega
        exact Set.mem_iUnion₂.mpr ⟨g_d.natDegree, hs_mem, hx, g_d, d_til,
          ⟨hg_m, rfl⟩, ⟨hdt_m, by omega⟩, hdt_sqf, hd_eq⟩
      have hPfin : ∀ s_d ∈ Finset.range (d_d / 2 + 1), (Piece s_d).Finite :=
        fun _ _ ↦ (smallQuads_finite h n d_b d_d).subset fun _ hx ↦ hx.1.1
      have hUfin : (⋃ s_d ∈ (Finset.range (d_d / 2 + 1) : Set ℕ), Piece s_d).Finite :=
        (Finset.range (d_d / 2 + 1)).finite_toSet.biUnion hPfin
      have hpiece_nat : ∀ s_d ∈ Finset.range (d_d / 2 + 1),
          Set.ncard (Piece s_d) ≤
            Fintype.card F ^ (shiftCap n) * Fintype.card F ^ (d_d - s_d) *
              Fintype.card F ^ (n - d_b - 2 * ℓ) := by
        intro s_d hs_d
        have hs_le : 2 * s_d ≤ d_d := by rw [Finset.mem_range] at hs_d; omega
        let Gfin : Finset F[X] := (monicOfDegree_finite (F := F) s_d).toFinset
        let Dtfin : Finset F[X] := (monicOfDegree_finite (F := F) (d_d - 2 * s_d)).toFinset
        let GD : Finset (F[X] × F[X]) := Gfin ×ˢ Dtfin
        let fib : F[X] × F[X] → Set (F[X] × F[X] × F[X] × F[X]) := fun gd ↦
          {x ∈ S | Squarefree gd.2 ∧ x.2.2.2 = gd.1 ^ 2 * gd.2}
        have hcov_s : Piece s_d ⊆ ⋃ gd ∈ (GD : Set _), fib gd := by
          rintro x ⟨hx, g_d, d_til, hg_d, hdt, hdt_sqf, hd_eq⟩
          refine Set.mem_iUnion₂.mpr ⟨(g_d, d_til), ?_, hx, hdt_sqf, hd_eq⟩
          exact Finset.mem_product.mpr
            ⟨(monicOfDegree_finite s_d).mem_toFinset.mpr hg_d,
             (monicOfDegree_finite (d_d - 2 * s_d)).mem_toFinset.mpr hdt⟩
        have hff : ∀ gd ∈ GD, (fib gd).Finite :=
          fun _ _ ↦ (smallQuads_finite h n d_b d_d).subset fun _ hx ↦ hx.1.1
        have hUfin_s : (⋃ gd ∈ (GD : Set _), fib gd).Finite := GD.finite_toSet.biUnion hff
        calc Set.ncard (Piece s_d)
            ≤ Set.ncard (⋃ gd ∈ (GD : Set _), fib gd) := Set.ncard_le_ncard hcov_s hUfin_s
          _ ≤ ∑ gd ∈ GD, Set.ncard (fib gd) := ncard_biUnion_finset_le' GD fib hff
          _ ≤ ∑ _gd ∈ GD, Fintype.card F ^ (n - d_b - 2 * ℓ) * Fintype.card F ^ (shiftCap n) := by
              refine Finset.sum_le_sum fun ⟨g_d, d_til⟩ hgd ↦ ?_
              have hg_d : g_d ∈ monicOfDegree F s_d :=
                (monicOfDegree_finite s_d).mem_toFinset.mp (Finset.mem_product.mp hgd).1
              have hdt : d_til ∈ monicOfDegree F (d_d - 2 * s_d) :=
                (monicOfDegree_finite (d_d - 2 * s_d)).mem_toFinset.mp (Finset.mem_product.mp hgd).2
              by_cases hcond : Squarefree d_til ∧ IsCoprime P (g_d ^ 2 * d_til)
              · set d : F[X] := g_d ^ 2 * d_til
                have hd : d ∈ monicOfDegree F d_d := by
                  refine ⟨(hg_d.1.pow 2).mul hdt.1, ?_⟩
                  rw [Polynomial.natDegree_mul (hg_d.1.pow 2).ne_zero hdt.1.ne_zero,
                    Polynomial.natDegree_pow, hg_d.2, hdt.2]
                  omega
                -- Split `fib (g_d, d_til)` by `a ∈ Aset`.
                let Aset : Set F[X] :=
                  {a ∈ monicOfDegree F (n - d_b) |
                    wronskianSqrt d_til a ≠ 0 ∧ P ^ 2 ∣ wronskianSqrt d_til a}
                have hAfin : Aset.Finite := (monicOfDegree_finite (n - d_b)).subset fun _ h ↦ h.1
                let Afin : Finset F[X] := hAfin.toFinset
                let fibA : F[X] → Set (F[X] × F[X] × F[X] × F[X]) := fun a ↦
                  {x ∈ fib (g_d, d_til) | x.1 = a}
                have hcovA : fib (g_d, d_til) ⊆ ⋃ a ∈ (Afin : Set F[X]), fibA a := by
                  rintro x ⟨⟨hx, hcopP, hQne, hP2⟩, _, hd_eq⟩
                  have hfac : wronskianSqrt x.2.2.2 x.1 = g_d * wronskianSqrt d_til x.1 :=
                    wronskian_factor_sq hd_eq
                  rw [hfac] at hQne hP2
                  have hQtne : wronskianSqrt d_til x.1 ≠ 0 := right_ne_zero_of_mul hQne
                  have hP_cop_g : IsCoprime (P ^ 2) g_d := by
                    have h1 : IsCoprime P (g_d ^ 2) := IsCoprime.of_mul_right_left hcond.2
                    rw [pow_two] at h1
                    exact (IsCoprime.of_mul_right_left h1).pow_left
                  have hP2_dt : P ^ 2 ∣ wronskianSqrt d_til x.1 :=
                    hP_cop_g.dvd_of_dvd_mul_left hP2
                  exact Set.mem_iUnion₂.mpr ⟨x.1, hAfin.mem_toFinset.mpr ⟨hx.1, hQtne, hP2_dt⟩,
                    ⟨⟨hx, hcopP, hfac ▸ hQne, hfac ▸ hP2⟩, hcond.1, hd_eq⟩, rfl⟩
                have hffA : ∀ a ∈ Afin, (fibA a).Finite :=
                  fun _ _ ↦ (smallQuads_finite h n d_b d_d).subset fun _ hx ↦ hx.1.1.1
                have hUfinA : (⋃ a ∈ (Afin : Set F[X]), fibA a).Finite :=
                  Afin.finite_toSet.biUnion hffA
                have hA_card : Afin.card ≤ Fintype.card F ^ (n - d_b - 2 * ℓ) := by
                  rw [← Set.ncard_coe_finset, hAfin.coe_toFinset]
                  have hb := ncard_monic_wronskianSqrt_dvd_ne_zero_le (F := F) hdt hcond.1
                    (N := n - d_b) (by omega) (hPpr.1.pow 2).ne_zero
                  rw [Polynomial.natDegree_pow, hPdeg, Nat.card_eq_fintype_card] at hb
                  exact hb.trans (by split_ifs <;> [exact Nat.zero_le _; exact le_rfl])
                calc Set.ncard (fib (g_d, d_til))
                    ≤ Set.ncard (⋃ a ∈ (Afin : Set F[X]), fibA a) := Set.ncard_le_ncard hcovA hUfinA
                  _ ≤ ∑ a ∈ Afin, Set.ncard (fibA a) := ncard_biUnion_finset_le' Afin fibA hffA
                  _ ≤ ∑ _a ∈ Afin, Fintype.card F ^ (shiftCap n) := by
                      refine Finset.sum_le_sum fun a _ ↦ ?_
                      let Sbc : Set (F[X] × F[X]) :=
                        {bc | (a, bc.1, bc.2, d) ∈ smallQuads F h n d_b d_d}
                      have hSbc_fin : Sbc.Finite :=
                        ((monicOfDegree_finite _).prod (monicOfDegree_finite _)).subset
                          fun bc hbc ↦ ⟨hbc.2.1, hbc.2.2.1⟩
                      have hmaps : Set.MapsTo (fun x : F[X] × F[X] × F[X] × F[X] ↦ (x.2.1, x.2.2.1))
                          (fibA a) Sbc := by
                        rintro ⟨a', b, c, d'⟩ ⟨⟨⟨hx, _, _, _⟩, _, hd_eq⟩, ha_eq⟩
                        change (a, b, c, d) ∈ smallQuads F h n d_b d_d
                        have ha' : a' = a := ha_eq
                        have hd' : d' = d := hd_eq
                        rwa [← ha', ← hd']
                      have hinj : Set.InjOn (fun x : F[X] × F[X] × F[X] × F[X] ↦ (x.2.1, x.2.2.1))
                          (fibA a) := by
                        rintro ⟨a₁, b₁, c₁, d₁⟩ ⟨⟨_, _, hd₁⟩, ha₁⟩ ⟨a₂, b₂, c₂, d₂⟩ ⟨⟨_, _, hd₂⟩, ha₂⟩ he
                        have hb_eq : b₁ = b₂ := congrArg Prod.fst he
                        have hc_eq : c₁ = c₂ := congrArg Prod.snd he
                        have ha_eq : a₁ = a₂ := ha₁.trans ha₂.symm
                        have hd_eq : d₁ = d₂ := hd₁.trans hd₂.symm
                        subst ha_eq; subst hb_eq; subst hc_eq; subst hd_eq
                        rfl
                      exact (Set.ncard_le_ncard_of_injOn _ hmaps hinj hSbc_fin).trans
                        (ncard_sum3_fixed_ad_le hh hbd hd)
                  _ = Afin.card * Fintype.card F ^ (shiftCap n) := by simp
                  _ ≤ Fintype.card F ^ (n - d_b - 2 * ℓ) * Fintype.card F ^ (shiftCap n) :=
                      Nat.mul_le_mul_right _ hA_card
              · have hempty : fib (g_d, d_til) = ∅ := by
                  ext x
                  simp only [fib, S, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
                  rintro ⟨_, hcopP, _, _⟩ hsqf hd_eq
                  exact hcond ⟨hsqf, hd_eq ▸ IsCoprime.of_mul_right_right hcopP⟩
                rw [hempty, Set.ncard_empty]
                exact Nat.zero_le _
          _ = GD.card * (Fintype.card F ^ (n - d_b - 2 * ℓ) * Fintype.card F ^ (shiftCap n)) := by
              simp
          _ = Fintype.card F ^ (shiftCap n) * Fintype.card F ^ (d_d - s_d) *
                Fintype.card F ^ (n - d_b - 2 * ℓ) := by
              rw [Finset.card_product]
              have hG : Gfin.card = Fintype.card F ^ s_d := by
                rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_monicOfDegree,
                  Nat.card_eq_fintype_card]
              have hDt : Dtfin.card = Fintype.card F ^ (d_d - 2 * s_d) := by
                rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_monicOfDegree,
                  Nat.card_eq_fintype_card]
              rw [hG, hDt, ← pow_add, show s_d + (d_d - 2 * s_d) = d_d - s_d by omega]
              ring
      have hsum_nat : Set.ncard S ≤ ∑ s_d ∈ Finset.range (d_d / 2 + 1), Set.ncard (Piece s_d) :=
        (Set.ncard_le_ncard hcover hUfin).trans (ncard_biUnion_finset_le' _ Piece hPfin)
      have hsum_real : (Set.ncard S : ℝ) ≤
          ∑ s_d ∈ Finset.range (d_d / 2 + 1), (Set.ncard (Piece s_d) : ℝ) := by
        exact_mod_cast hsum_nat
      have hgeom : ∑ s_d ∈ Finset.range (d_d / 2 + 1), q⁻¹ ^ s_d ≤ 2 := by
        have hqinv_le : q⁻¹ ≤ 1 / 2 := by
          rw [one_div]
          exact inv_anti₀ (by norm_num) (by linarith)
        have hsum_half : ∀ N : ℕ, ∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ j ≤ 2 := by
          intro N
          have heq : ∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ j = 2 - 2 * (1 / 2 : ℝ) ^ N := by
            induction N with
            | zero => simp
            | succ N ih => rw [Finset.sum_range_succ, ih]; ring
          rw [heq]
          have : (0 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ N := by positivity
          linarith
        exact (Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (by positivity) hqinv_le j).trans
          (hsum_half _)
      calc (smallN_P2_coprime_ne_zero (F := F) h n d_b d_d P : ℝ)
          ≤ ∑ s_d ∈ Finset.range (d_d / 2 + 1), (Set.ncard (Piece s_d) : ℝ) := hsum_real
        _ ≤ ∑ s_d ∈ Finset.range (d_d / 2 + 1),
              q ^ (shiftCap n) * q ^ (d_d - s_d) * q ^ (n - d_b - 2 * ℓ) := by
            refine Finset.sum_le_sum fun s_d hs_d ↦ ?_
            simp only [q]
            exact_mod_cast hpiece_nat s_d hs_d
        _ = q ^ (shiftCap n) * q ^ (d_d + (n - d_b - 2 * ℓ)) *
              ∑ s_d ∈ Finset.range (d_d / 2 + 1), q⁻¹ ^ s_d := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s_d hs_d ↦ ?_
            have hs_le : s_d ≤ d_d := by rw [Finset.mem_range] at hs_d; omega
            have hpow_sub : q ^ (d_d - s_d) = q ^ d_d * q⁻¹ ^ s_d := by
              rw [inv_pow, eq_mul_inv_iff_mul_eq₀ (pow_ne_zero s_d hqpos.ne'), ← pow_add,
                Nat.sub_add_cancel hs_le]
            rw [hpow_sub, pow_add]
            ring
        _ ≤ q ^ (shiftCap n) * q ^ (d_d + (n - d_b - 2 * ℓ)) * 2 :=
            mul_le_mul_of_nonneg_left hgeom (by positivity)
        _ = 2 * q ^ (shiftCap n) * q ^ (d_d + (n - d_b - 2 * ℓ)) := by ring
    calc smallSumN_P2_ne_zero (F := F) h n d_b d_d ℓ
        ≤ ∑ _P ∈ primesOfDegCoprime F h ℓ,
            2 * q ^ (shiftCap n) * q ^ (d_d + (n - d_b - 2 * ℓ)) := Finset.sum_le_sum hperP
      _ = ((primesOfDegCoprime F h ℓ).card : ℝ) *
            (2 * q ^ (shiftCap n) * q ^ (d_d + (n - d_b - 2 * ℓ))) := by simp
      _ ≤ q ^ ℓ * (2 * q ^ (shiftCap n) * q ^ (d_d + (n - d_b - 2 * ℓ))) := by
          have hcard : ((primesOfDegCoprime F h ℓ).card : ℝ) ≤ q ^ ℓ := by
            simp only [q]
            exact_mod_cast card_primesOfDegCoprime_le (F := F) h ℓ
          exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 2 * q ^ (shiftCap n) * q ^ (((n + d_d - d_b : ℕ) : ℝ) - (ℓ : ℝ)) := by
          have hpow_eq : q ^ ℓ * q ^ (d_d + (n - d_b - 2 * ℓ)) =
              q ^ (((n + d_d - d_b : ℕ) : ℝ) - (ℓ : ℝ)) := by
            rw [← pow_add, ← Real.rpow_natCast]
            congr 1
            have hsub : ℓ ≤ n + d_d - d_b := by omega
            have hnat_eq : ℓ + (d_d + (n - d_b - 2 * ℓ)) = (n + d_d - d_b) - ℓ := by omega
            rw [hnat_eq, Nat.cast_sub hsub]
          calc q ^ ℓ * (2 * q ^ (shiftCap n) * q ^ (d_d + (n - d_b - 2 * ℓ)))
              = 2 * q ^ (shiftCap n) * (q ^ ℓ * q ^ (d_d + (n - d_b - 2 * ℓ))) := by ring
            _ = 2 * q ^ (shiftCap n) * q ^ (((n + d_d - d_b : ℕ) : ℝ) - (ℓ : ℝ)) := by rw [hpow_eq]

end BoundsI_and_IV

end ChowlaAndTwinPrimeOverFqT
end
