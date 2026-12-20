import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleLargeCapped
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleLargeDispatch

/- LargeDiscard -/
section
/-
Adapted from Zach Conn, char2-chowla-twin-primes, db019c0,
lean/New/TwinPrimes/LargePrimeMeasure.lean. Copyright (c) 2026 Zach Conn, Apache-2.0.
For the source notices see SignBStatements.lean. License in the repository LICENSE.
Added a separate count for the common divisors of the shift and the large variables.
-/

namespace ChowlaAndTwinPrimeOverFqT

open Submonoid UniqueFactorizationMonoid
open scoped Classical Polynomial


variable {F : Type*} [Field F] [Fintype F]

/-- A pair of sets for the variables b and d, and a common bound on their fibers. -/
private lemma ncard_bd_cover {h : F[X]} {n i j : ℕ} {S : Set (F[X] × F[X] × F[X] × F[X])}
    (hS : S ⊆ sum3Quads F h n i j) {B D : Set F[X]} (hB : B.Finite) (hD : D.Finite)
    (hbd : ∀ x ∈ S, x.2.1 ∈ B ∧ x.2.2.2 ∈ D) (t : ℕ)
    (hfib : ∀ b d, (∃ a c, (a, b, c, d) ∈ S) →
      Set.ncard {ac : F[X] × F[X] | (ac.1, b, ac.2, d) ∈ S} ≤ t) :
    Set.ncard S ≤ Set.ncard B * Set.ncard D * t := by
  let BD := hB.toFinset ×ˢ hD.toFinset
  let fiber (bd : F[X] × F[X]) := {x ∈ S | x.2.1 = bd.1 ∧ x.2.2.2 = bd.2}
  have hc : S ⊆ ⋃ bd ∈ (BD : Set _), fiber bd := by
    intro x hx
    obtain ⟨hb, hd⟩ := hbd x hx
    exact Set.mem_iUnion₂.mpr ⟨(x.2.1, x.2.2.2), Finset.mem_product.mpr
      ⟨hB.mem_toFinset.mpr hb, hD.mem_toFinset.mpr hd⟩, hx, rfl, rfl⟩
  have hf : ∀ bd ∈ BD, (fiber bd).Finite :=
    fun _ _ ↦ (sum3Quads_finite _ _ _ _).subset (fun _ hx ↦ hS hx.1)
  calc Set.ncard S
      ≤ Set.ncard (⋃ bd ∈ (BD : Set _), fiber bd) :=
        Set.ncard_le_ncard hc (BD.finite_toSet.biUnion hf)
    _ ≤ ∑ bd ∈ BD, Set.ncard (fiber bd) := ncard_biUnion_finset_le' BD fiber hf
    _ ≤ ∑ _bd ∈ BD, t := by
      refine Finset.sum_le_sum fun ⟨b, d⟩ _ ↦ ?_
      by_cases he : (fiber (b, d)).Nonempty
      · obtain ⟨⟨a, b', c, d'⟩, hx, rfl, rfl⟩ := he
        let T := {ac : F[X] × F[X] | (ac.1, b', ac.2, d') ∈ S}
        let π := fun q : F[X] × F[X] × F[X] × F[X] ↦ (q.1, q.2.2.1)
        have ht : T.Finite :=
          ((monicOfDegree_finite _).prod (monicOfDegree_finite _)).subset fun ac ha ↦
            ⟨(hS ha).1, (hS ha).2.2.1⟩
        have hm : Set.MapsTo π (fiber (b', d')) T := by
          rintro ⟨_, _, _, _⟩ ⟨hq, rfl, rfl⟩
          exact hq
        have hi : Set.InjOn π (fiber (b', d')) := by
          rintro ⟨_, _, _, _⟩ ⟨_, rfl, rfl⟩ ⟨_, _, _, _⟩ ⟨_, rfl, rfl⟩ heq
          cases heq
          rfl
        exact (Set.ncard_le_ncard_of_injOn π hm hi ht).trans (hfib b' d' ⟨a, c, hx⟩)
      · rw [Set.not_nonempty_iff_eq_empty.mp he, Set.ncard_empty]
        exact Nat.zero_le _
    _ = Set.ncard B * Set.ncard D * t := by
      simp only [Finset.sum_const, smul_eq_mul, BD, Finset.card_product]
      simp only [← Set.ncard_coe_finset, hB.coe_toFinset, hD.coe_toFinset]

private lemma ncard_bd_cover_free {h : F[X]} {n i j : ℕ} {S : Set (F[X] × F[X] × F[X] × F[X])}
    (hS : S ⊆ sum3Quads F h n i j) {B D : Set F[X]} (hB : B.Finite) (hD : D.Finite)
    (hbd : ∀ x ∈ S, x.2.1 ∈ B ∧ x.2.2.2 ∈ D) :
    Set.ncard S ≤ Set.ncard B * Set.ncard D * Fintype.card F ^ (n - i - j) := by
  apply ncard_bd_cover hS hB hD hbd
  rintro b d ⟨a, c, hx⟩
  refine le_trans (Set.ncard_le_ncard ?_ ?_) (ncard_sum3_fixed_bd_le
    (h := h) (n := n) (d_b := i) (hS hx).2.2.2.1 (hS hx).2.2.2.2.2)
  · exact fun _ hy ↦ hS hy
  · exact ((monicOfDegree_finite _).prod (monicOfDegree_finite _)).subset
      fun ac hy ↦ ⟨hy.1, hy.2.2.1⟩

private lemma ncard_large_left {h g : F[X]} {n i j : ℕ} (hsum : i + j ≤ n)
    (hg : g ≠ 0) (hdeg : shiftCap n < g.natDegree) :
    Set.ncard {x ∈ sum3Quads F h n i j | g ∣ x.2.1} ≤ Fintype.card F ^ (n - shiftCap n) := by
  have hB : {b ∈ monicOfDegree F i | g ∣ b}.Finite :=
    (monicOfDegree_finite _).subset fun _ hb ↦ hb.1
  refine le_trans (ncard_bd_cover_free (h := h) (n := n) (i := i) (j := j)
    (S := {x ∈ sum3Quads F h n i j | g ∣ x.2.1})
    (fun _ hx ↦ hx.1) hB (monicOfDegree_finite j)
    (fun _ hx ↦ ⟨⟨hx.1.2.1, hx.2⟩, hx.1.2.2.2.1⟩)) ?_
  rw [ncard_monicOfDegree, Nat.card_eq_fintype_card]
  by_cases hgi : i < g.natDegree
  · rw [ncard_monic_dvd_eq_zero_of_lt hgi, zero_mul, zero_mul]
    exact Nat.zero_le _
  have hle := ncard_monic_dvd_le (K := i) hg
  rw [Nat.card_eq_fintype_card] at hle
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hle)).trans ?_
  rw [← pow_add, ← pow_add]
  exact Nat.pow_le_pow_right Fintype.card_pos (by omega)

private lemma ncard_large_right {h g : F[X]} {n i j : ℕ} (hsum : i + j ≤ n)
    (hg : g ≠ 0) (hdeg : shiftCap n < g.natDegree) :
    Set.ncard {x ∈ sum3Quads F h n i j | g ∣ x.2.2.2} ≤ Fintype.card F ^ (n - shiftCap n) := by
  have hD : {d ∈ monicOfDegree F j | g ∣ d}.Finite :=
    (monicOfDegree_finite _).subset fun _ hd ↦ hd.1
  refine le_trans (ncard_bd_cover_free (h := h) (n := n) (i := i) (j := j)
    (S := {x ∈ sum3Quads F h n i j | g ∣ x.2.2.2})
    (fun _ hx ↦ hx.1) (monicOfDegree_finite i) hD
    (fun _ hx ↦ ⟨hx.1.2.1, hx.1.2.2.2.1, hx.2⟩)) ?_
  rw [ncard_monicOfDegree, Nat.card_eq_fintype_card]
  by_cases hgj : j < g.natDegree
  · rw [ncard_monic_dvd_eq_zero_of_lt hgj, mul_zero, zero_mul]
    exact Nat.zero_le _
  have hle := ncard_monic_dvd_le (K := j) hg
  rw [Nat.card_eq_fintype_card] at hle
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hle)).trans ?_
  rw [← pow_add, ← pow_add]
  exact Nat.pow_le_pow_right Fintype.card_pos (by omega)

private lemma ncard_large_wronskian [CharP F 2] {h g : F[X]} {n i j : ℕ}
    (hsum : i + j ≤ n) (hcap : shiftCap n ≤ (n - i - j) / 2)
    (hg : g ≠ 0) (hdeg : shiftCap n < g.natDegree) :
    Set.ncard {x ∈ sum3Quads F h n i j |
      IsCoprime g x.2.2.2 ∧ g ∣ wronskianSqrt x.2.2.2 x.1} ≤
      Fintype.card F ^ (n - shiftCap n) := by
  refine le_trans (ncard_bd_cover (h := h) (n := n) (i := i) (j := j)
    (S := {x ∈ sum3Quads F h n i j | IsCoprime g x.2.2.2 ∧ g ∣ wronskianSqrt x.2.2.2 x.1})
    (fun _ hx ↦ hx.1) (monicOfDegree_finite i) (monicOfDegree_finite j)
    (fun _ hx ↦ ⟨hx.1.2.1, hx.1.2.2.2.1⟩) (Fintype.card F ^ (n - i - j - shiftCap n)) ?_) ?_
  · rintro b d ⟨a, c, hx⟩
    have hcop : IsCoprime g d := hx.2.1
    have hgU : IsUnit (EuclideanDomain.gcd g d) :=
      hcop.isUnit_of_dvd' (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_right _ _)
    have hgdeg : (g / EuclideanDomain.gcd g d).natDegree = g.natDegree := by
      have hmul := EuclideanDomain.mul_div_cancel' hgU.ne_zero (EuclideanDomain.gcd_dvd_left g d)
      have hne : g / EuclideanDomain.gcd g d ≠ 0 := fun h0 ↦ hg (by rw [← hmul, h0, mul_zero])
      have hd := Polynomial.natDegree_mul hgU.ne_zero hne
      rw [hmul, Polynomial.natDegree_eq_zero_of_isUnit hgU, zero_add] at hd
      exact hd.symm
    refine le_trans (Set.ncard_le_ncard ?_ ?_) ((ncard_sum3_dvd_Q1_fixed_bd_le
      (h := h) (n := n) (d_b := i) hx.1.2.2.2.1 hx.1.2.2.2.2.2 hg).trans ?_)
    · exact fun _ hy ↦ ⟨hy.1, hy.2.2⟩
    · exact ((monicOfDegree_finite _).prod (monicOfDegree_finite _)).subset
        fun ac hy ↦ ⟨hy.1.1, hy.1.2.2.1⟩
    · rw [hgdeg]
      exact Nat.pow_le_pow_right Fintype.card_pos (by omega)
  · rw [ncard_monicOfDegree, ncard_monicOfDegree, Nat.card_eq_fintype_card,
      ← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right Fintype.card_pos (by omega)

omit [Fintype F] in
private lemma exists_common_large {x h : F[X]} {n : ℕ} (hh : h ≠ 0)
    (hx : ¬SmallCommon x h n) :
    ∃ g ∈ monicDivisors h, shiftCap n < g.natDegree ∧ g ∣ x := by
  have hg : EuclideanDomain.gcd x h ≠ 0 := fun h0 ↦ hh (EuclideanDomain.gcd_eq_zero_iff.mp h0).2
  exact ⟨normalize (EuclideanDomain.gcd x h), (mem_monicDivisors hh).mpr
    ⟨Polynomial.monic_normalize hg, (normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_right _ _)⟩,
    by rw [Polynomial.natDegree_normalize]; exact Nat.lt_of_not_le hx,
    (normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_left _ _)⟩

/-- Removing the common factors costs only a divisor count times the cutoff saving. -/
lemma ncard_outside_smallQuads [CharP F 2] {h : F[X]} (hh : h ≠ 0) {n i j : ℕ}
    (hsum : i + j ≤ n) (hcap : shiftCap n ≤ (n - i - j) / 2) :
    Set.ncard (sum3Quads F h n i j \ smallQuads F h n i j) ≤
      (monicDivisors h).card * (3 * Fintype.card F ^ (n - shiftCap n)) := by
  let S := sum3Quads F h n i j
  let G := (monicDivisors h).filter fun g ↦ shiftCap n < g.natDegree
  let A (g : F[X]) := {x ∈ S | g ∣ x.2.1}
  let B (g : F[X]) := {x ∈ S | g ∣ x.2.2.2}
  let D (g : F[X]) := {x ∈ S | IsCoprime g x.2.2.2 ∧ g ∣ wronskianSqrt x.2.2.2 x.1}
  let piece (g : F[X]) := A g ∪ B g ∪ D g
  have hcov : S \ smallQuads F h n i j ⊆ ⋃ g ∈ (G : Set _), piece g := by
    rintro x ⟨hx, hbad⟩
    by_cases hb : SmallCommon x.2.1 h n
    · by_cases hd : SmallCommon x.2.2.2 h n
      · have hex : ¬∀ P ∈ primes F, shiftCap n < P.natDegree →
            P ^ 2 ∣ wronskianSqrt x.2.2.2 x.1 → IsCoprime P h :=
          fun hp ↦ hbad ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1,
            hx.2.2.2.2.2, hb, hd, hp⟩
        push Not at hex
        obtain ⟨P, hP, hdeg, hP2, hn⟩ := hex
        have hPh : P ∣ h := (dvd_or_isCoprime_of_mem_primes hP h).resolve_right hn
        have hPd : IsCoprime P x.2.2.2 := (dvd_or_isCoprime_of_mem_primes hP _).resolve_left
          fun hp ↦ Nat.not_le_of_gt hdeg (hd.bound hh hp hPh)
        exact Set.mem_iUnion₂.mpr ⟨P, Finset.mem_filter.mpr
          ⟨(mem_monicDivisors hh).mpr ⟨hP.1, hPh⟩, hdeg⟩,
          Or.inr ⟨hx, hPd, (dvd_pow_self P (by decide : 2 ≠ 0)).trans hP2⟩⟩
      · obtain ⟨g, hg, hdeg, hgd⟩ := exists_common_large hh hd
        exact Set.mem_iUnion₂.mpr ⟨g, Finset.mem_filter.mpr ⟨hg, hdeg⟩, Or.inl (Or.inr ⟨hx, hgd⟩)⟩
    · obtain ⟨g, hg, hdeg, hgb⟩ := exists_common_large hh hb
      exact Set.mem_iUnion₂.mpr ⟨g, Finset.mem_filter.mpr ⟨hg, hdeg⟩, Or.inl (Or.inl ⟨hx, hgb⟩)⟩
  have hf : ∀ g ∈ G, (piece g).Finite := by
    intro g _
    refine (sum3Quads_finite h n i j).subset ?_
    rintro x ((hx | hx) | hx) <;> exact hx.1
  have hbound : ∀ g ∈ G, Set.ncard (piece g) ≤ 3 * Fintype.card F ^ (n - shiftCap n) := by
    intro g hg
    obtain ⟨hg', hdeg⟩ := Finset.mem_filter.mp hg
    have hne := ((mem_monicDivisors hh).mp hg').1.ne_zero
    have ha : Set.ncard (A g) ≤ Fintype.card F ^ (n - shiftCap n) :=
      ncard_large_left hsum hne hdeg
    have hb : Set.ncard (B g) ≤ Fintype.card F ^ (n - shiftCap n) :=
      ncard_large_right hsum hne hdeg
    have hd : Set.ncard (D g) ≤ Fintype.card F ^ (n - shiftCap n) :=
      ncard_large_wronskian hsum hcap hne hdeg
    have h1 := Set.ncard_union_le (A g) (B g)
    exact (Set.ncard_union_le (A g ∪ B g) (D g)).trans (by omega)
  calc Set.ncard (S \ smallQuads F h n i j)
      ≤ Set.ncard (⋃ g ∈ (G : Set _), piece g) :=
        Set.ncard_le_ncard hcov (G.finite_toSet.biUnion hf)
    _ ≤ ∑ g ∈ G, Set.ncard (piece g) := ncard_biUnion_finset_le' G piece hf
    _ ≤ ∑ _g ∈ G, 3 * Fintype.card F ^ (n - shiftCap n) := Finset.sum_le_sum hbound
    _ = G.card * (3 * Fintype.card F ^ (n - shiftCap n)) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (Finset.card_filter_le ..)


end ChowlaAndTwinPrimeOverFqT
end

/- LargeSmall -/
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

variable {F : Type*} [Field F] [Fintype F]

set_option maxHeartbeats 2000000 in
/-- **Small-prime powerful-part bound:**
for `4 ≤ |F|`, `h ≠ 0`, `d_b + d_d ≤ n`, `r_d_cut`, `T_pow`, and `L_cut` satisfying
`T_pow + 3 * L_cut ≤ (n - d_b - d_d) / 2`, the number of `q ∈ smallQuads F h n d_b d_d` such that
`(powPart d).natDegree < r_d_cut`, `T_pow ≤ (powPart Q₁).natDegree`, and every prime `P` with
`P ^ 2 ∣ Q₁` has `P.natDegree ≤ L_cut` is at most
`4 * |F| ^ ((shiftCap n) + r_d_cut) * |F| ^ (n - T_pow / 2)`. -/
theorem ncard_sum3_small_primes_powPart_ge_le [CharP F 2]
    (hq : 4 ≤ Fintype.card F) {h : F[X]} (hh : h ≠ 0)
    {n d_b d_d : ℕ} (hsum : d_b + d_d ≤ n)
    {r_d_cut T_pow L_cut : ℕ} (hT_pos : 1 ≤ T_pow)
    (hTL : T_pow + 3 * L_cut ≤ (n - d_b - d_d) / 2) :
    (Set.ncard {q ∈ smallQuads F h n d_b d_d |
        (powPart q.2.2.2).natDegree < r_d_cut ∧
        T_pow ≤ (powPart (wronskianSqrt q.2.2.2 q.1)).natDegree ∧
        ∀ P ∈ primes F, P ^ 2 ∣ wronskianSqrt q.2.2.2 q.1 → P.natDegree ≤ L_cut} : ℝ) ≤
      4 * (Fintype.card F : ℝ) ^ (((shiftCap n) + r_d_cut : ℕ) : ℝ) *
        (Fintype.card F : ℝ) ^ ((n : ℝ) - (T_pow : ℝ) / 2) := by
  set m : ℕ := n - d_b - d_d
  set q : ℝ := (Fintype.card F : ℝ)
  have hq4 : (4 : ℝ) ≤ q := by simp only [q]; exact_mod_cast hq
  have hqpos : (0 : ℝ) < q := by linarith
  have hq1 : (1 : ℝ) ≤ q := by linarith
  let S := {q ∈ smallQuads F h n d_b d_d |
    (powPart q.2.2.2).natDegree < r_d_cut ∧
    T_pow ≤ (powPart (wronskianSqrt q.2.2.2 q.1)).natDegree ∧
    ∀ P ∈ primes F, P ^ 2 ∣ wronskianSqrt q.2.2.2 q.1 → P.natDegree ≤ L_cut}
  let Pow : ℕ → Set F[X] := fun r ↦ {M : F[X] | M ∈ monicOfDegree F r ∧ IsPowerful M}
  have hPow_fin : ∀ r, (Pow r).Finite := fun r ↦ (monicOfDegree_finite r).subset fun _ h ↦ h.1
  let Rrange : Finset ℕ := Finset.Icc T_pow (m / 2)
  let Piece : ℕ → Set (F[X] × F[X] × F[X] × F[X]) := fun r ↦
    {x ∈ smallQuads F h n d_b d_d |
      (powPart x.2.2.2).natDegree < r_d_cut ∧
      ∃ M ∈ Pow r, M ∣ wronskianSqrt x.2.2.2 x.1}
  have hcover : S ⊆ ⋃ r ∈ (Rrange : Set ℕ), Piece r := by
    rintro x ⟨hx, hrd, hT, hL⟩
    set Q₁ := wronskianSqrt x.2.2.2 x.1
    have hQ₁_ne : Q₁ ≠ 0 := by
      intro h0
      rw [h0, powPart_zero, Polynomial.natDegree_one] at hT
      omega
    have hpow_dvd_Q₁ : powPart Q₁ ∣ Q₁ := by
      have hM_mon : (Polynomial.C Q₁.leadingCoeff⁻¹ * Q₁).Monic := by
        rw [mul_comm]; exact Polynomial.monic_mul_leadingCoeff_inv hQ₁_ne
      have hnf : normalizedFactors (Polynomial.C Q₁.leadingCoeff⁻¹ * Q₁) = normalizedFactors Q₁ := by
        have hunit : IsUnit (Polynomial.C Q₁.leadingCoeff⁻¹ : F[X]) :=
          Polynomial.isUnit_C.mpr (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hQ₁_ne)).isUnit
        rw [normalizedFactors_mul hunit.ne_zero hQ₁_ne, normalizedFactors_of_isUnit hunit, zero_add]
      have hpeq : powPart (Polynomial.C Q₁.leadingCoeff⁻¹ * Q₁) = powPart Q₁ := by
        simp [powPart, hnf]
      have hd1 : powPart Q₁ ∣ Polynomial.C Q₁.leadingCoeff⁻¹ * Q₁ := by
        refine ⟨sqfPart (Polynomial.C Q₁.leadingCoeff⁻¹ * Q₁), ?_⟩
        rw [← hpeq]
        exact (sqfPart_mul_powPart hM_mon).symm.trans (mul_comm _ _)
      have hd2 : Polynomial.C Q₁.leadingCoeff⁻¹ * Q₁ ∣ Q₁ := by
        refine ⟨Polynomial.C Q₁.leadingCoeff, ?_⟩
        calc Q₁ = Polynomial.C 1 * Q₁ := by simp
          _ = Polynomial.C (Q₁.leadingCoeff⁻¹ * Q₁.leadingCoeff) * Q₁ := by
              rw [inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hQ₁_ne)]
          _ = Polynomial.C Q₁.leadingCoeff⁻¹ * Q₁ * Polynomial.C Q₁.leadingCoeff := by
              rw [map_mul]; ring
      exact hd1.trans hd2
    have hL_pow : ∀ P ∈ primes F, P ∣ powPart Q₁ → P.natDegree ≤ L_cut := fun P hP hPdvd ↦
      hL P hP (((powPart_isPowerful Q₁).2 P hP hPdvd).trans hpow_dvd_Q₁)
    obtain ⟨M, hMpow, hMdvd_pow, hMT, hMhi⟩ :=
      exists_powerful_dvd_of_prime_deg_le (powPart_isPowerful Q₁) T_pow L_cut hT hL_pow
    have hr_mem : M.natDegree ∈ Rrange := Finset.mem_Icc.mpr ⟨hMT, hMhi.trans hTL⟩
    exact Set.mem_iUnion₂.mpr ⟨M.natDegree, hr_mem, hx, hrd, M, ⟨⟨hMpow.1, rfl⟩, hMpow⟩,
      hMdvd_pow.trans hpow_dvd_Q₁⟩
  -- Bound each `Piece r` for `r ∈ Icc T_pow (m / 2)`.
  have hpiece : ∀ r ∈ Rrange,
      (Set.ncard (Piece r) : ℝ) ≤
        2 * q ^ (((shiftCap n) + r_d_cut : ℕ) : ℝ) * q ^ ((n : ℝ) - (r : ℝ) / 2) := by
    intro r hr
    have hr_le : r ≤ m / 2 := (Finset.mem_Icc.mp hr).2
    let Bfin : Finset F[X] := (monicOfDegree_finite (F := F) d_b).toFinset
    let Dfin : Finset F[X] := (monicOfDegree_finite (F := F) d_d).toFinset
    let Mfin : Finset F[X] := (hPow_fin r).toFinset
    let BDM : Finset ((F[X] × F[X]) × F[X]) := (Bfin ×ˢ Dfin) ×ˢ Mfin
    let fiber : (F[X] × F[X]) × F[X] → Set (F[X] × F[X] × F[X] × F[X]) := fun bdm ↦
      {x ∈ smallQuads F h n d_b d_d |
        (powPart x.2.2.2).natDegree < r_d_cut ∧
        x.2.1 = bdm.1.1 ∧ x.2.2.2 = bdm.1.2 ∧ bdm.2 ∣ wronskianSqrt x.2.2.2 x.1}
    have hcov_r : Piece r ⊆ ⋃ bdm ∈ (BDM : Set _), fiber bdm := by
      rintro x ⟨hx, hrd, M, hMr, hMdvd⟩
      refine Set.mem_iUnion₂.mpr ⟨((x.2.1, x.2.2.2), M), ?_, hx, hrd, rfl, rfl, hMdvd⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr
        ⟨(monicOfDegree_finite d_b).mem_toFinset.mpr hx.2.1,
         (monicOfDegree_finite d_d).mem_toFinset.mpr hx.2.2.2.1⟩,
        (hPow_fin r).mem_toFinset.mpr hMr⟩
    have hff : ∀ bdm ∈ BDM, (fiber bdm).Finite :=
      fun _ _ ↦ (smallQuads_finite h n d_b d_d).subset fun _ hx ↦ hx.1
    have hUfin : (⋃ bdm ∈ (BDM : Set _), fiber bdm).Finite := BDM.finite_toSet.biUnion hff
    have hnat_r : Set.ncard (Piece r) ≤
        Fintype.card F ^ d_b * Fintype.card F ^ d_d * Set.ncard (Pow r) *
          Fintype.card F ^ (m - (r - ((shiftCap n) + r_d_cut))) := by
      calc Set.ncard (Piece r)
          ≤ Set.ncard (⋃ bdm ∈ (BDM : Set _), fiber bdm) := Set.ncard_le_ncard hcov_r hUfin
        _ ≤ ∑ bdm ∈ BDM, Set.ncard (fiber bdm) := ncard_biUnion_finset_le' BDM fiber hff
        _ ≤ ∑ _bdm ∈ BDM, Fintype.card F ^ (m - (r - ((shiftCap n) + r_d_cut))) := by
            refine Finset.sum_le_sum fun ⟨⟨b, d⟩, M⟩ hbdm ↦ ?_
            by_cases hne : (fiber ((b, d), M)).Nonempty
            · obtain ⟨x₀, hx₀, hrd₀, rfl, rfl, hM₀⟩ := hne
              have hM_mem : M ∈ Pow r := (hPow_fin r).mem_toFinset.mp (Finset.mem_product.mp hbdm).2
              have hM_ne : M ≠ 0 := hM_mem.1.1.ne_zero
              have hgcd_dvd : EuclideanDomain.gcd M x₀.2.2.2 ∣ h * powPart x₀.2.2.2 :=
                gcd_dvd_h_mul_powPart_d hh hx₀.2.2.2.1.1 hx₀.2.2.2.2.1 hM₀
              have hgcd_deg : (EuclideanDomain.gcd M x₀.2.2.2).natDegree ≤ (shiftCap n) + r_d_cut := by
                have hg := hx₀.2.2.2.2.2.2.2.1.mul_bound hh (EuclideanDomain.gcd_dvd_right _ _)
                  hgcd_dvd (powPart_monic _).ne_zero
                omega
              have hM'_deg : r - ((shiftCap n) + r_d_cut) ≤
                  (M / EuclideanDomain.gcd M x₀.2.2.2).natDegree := by
                have hg_ne : EuclideanDomain.gcd M x₀.2.2.2 ≠ 0 :=
                  fun h0 ↦ hM_ne (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
                have hmul := EuclideanDomain.mul_div_cancel' hg_ne
                  (EuclideanDomain.gcd_dvd_left M x₀.2.2.2)
                have hq_ne : M / EuclideanDomain.gcd M x₀.2.2.2 ≠ 0 :=
                  fun h0 ↦ hM_ne (by rw [← hmul, h0, mul_zero])
                have hdeg_mul := Polynomial.natDegree_mul hg_ne hq_ne
                rw [hmul, hM_mem.1.2] at hdeg_mul
                omega
              let S' : Set (F[X] × F[X]) :=
                {ac | (ac.1, x₀.2.1, ac.2, x₀.2.2.2) ∈ smallQuads F h n d_b d_d ∧
                  M ∣ wronskianSqrt x₀.2.2.2 ac.1}
              have hS'fin : S'.Finite :=
                ((monicOfDegree_finite _).prod (monicOfDegree_finite _)).subset
                  fun ac hac ↦ ⟨hac.1.1, hac.1.2.2.1⟩
              have hmaps : Set.MapsTo (fun x : F[X] × F[X] × F[X] × F[X] ↦ (x.1, x.2.2.1))
                  (fiber ((x₀.2.1, x₀.2.2.2), M)) S' := by
                rintro ⟨a, b', c, d'⟩ ⟨hx, _, rfl, rfl, hMd⟩
                exact ⟨hx, hMd⟩
              have hinj : Set.InjOn (fun x : F[X] × F[X] × F[X] × F[X] ↦ (x.1, x.2.2.1))
                  (fiber ((x₀.2.1, x₀.2.2.2), M)) := by
                rintro ⟨a₁, b₁, c₁, d₁⟩ ⟨_, _, rfl, rfl, _⟩ ⟨a₂, b₂, c₂, d₂⟩ ⟨_, _, rfl, rfl, _⟩ he
                cases he; rfl
              have hbound := ncard_small_dvd_Q1_fixed_bd_le (h := h) (n := n) (d_b := d_b) hx₀.2.2.2.1
                hx₀.2.2.2.2.2.1 hM_ne
              have hexp : m - min (M / EuclideanDomain.gcd M x₀.2.2.2).natDegree (m / 2) ≤
                  m - (r - ((shiftCap n) + r_d_cut)) := by omega
              exact ((Set.ncard_le_ncard_of_injOn _ hmaps hinj hS'fin).trans hbound).trans
                (Nat.pow_le_pow_right Fintype.card_pos hexp)
            · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.ncard_empty]
              exact Nat.zero_le _
        _ = BDM.card * Fintype.card F ^ (m - (r - ((shiftCap n) + r_d_cut))) := by simp
        _ = Fintype.card F ^ d_b * Fintype.card F ^ d_d * Set.ncard (Pow r) *
              Fintype.card F ^ (m - (r - ((shiftCap n) + r_d_cut))) := by
            rw [Finset.card_product, Finset.card_product]
            have hB : Bfin.card = Fintype.card F ^ d_b := by
              rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_monicOfDegree,
                Nat.card_eq_fintype_card]
            have hD : Dfin.card = Fintype.card F ^ d_d := by
              rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_monicOfDegree,
                Nat.card_eq_fintype_card]
            have hM : Mfin.card = Set.ncard (Pow r) := by
              rw [← Set.ncard_coe_finset, (hPow_fin r).coe_toFinset]
            rw [hB, hD, hM]
    have hreal_r : (Set.ncard (Piece r) : ℝ) ≤
        q ^ d_b * q ^ d_d * (Set.ncard (Pow r) : ℝ) *
          q ^ (m - (r - ((shiftCap n) + r_d_cut))) := by
      simp only [q]
      exact_mod_cast hnat_r
    have hPow_bound : (Set.ncard (Pow r) : ℝ) ≤ 2 * q ^ ((r : ℝ) / 2) := by
      have hq' : 4 ≤ Nat.card F := by rwa [Nat.card_eq_fintype_card]
      have hb := ncard_powerful_of_degree_le (F := F) hq' r
      rwa [Nat.card_eq_fintype_card] at hb
    have hexp_le : (d_b : ℝ) + (d_d : ℝ) + (r : ℝ) / 2 +
        ((m - (r - ((shiftCap n) + r_d_cut)) : ℕ) : ℝ) ≤
        (((shiftCap n) + r_d_cut : ℕ) : ℝ) + ((n : ℝ) - (r : ℝ) / 2) := by
      have h1 : r - ((shiftCap n) + r_d_cut) ≤ m := by omega
      rw [Nat.cast_sub h1]
      have h2 : (r : ℝ) - (((shiftCap n) + r_d_cut : ℕ) : ℝ) ≤
          ((r - ((shiftCap n) + r_d_cut) : ℕ) : ℝ) := by
        by_cases hle : (shiftCap n) + r_d_cut ≤ r
        · rw [Nat.cast_sub hle]
        · have : r - ((shiftCap n) + r_d_cut) = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_not_le hle)
          rw [this, Nat.cast_zero]
          have hlt : (r : ℝ) < (((shiftCap n) + r_d_cut : ℕ) : ℝ) := by exact_mod_cast Nat.lt_of_not_le hle
          linarith
      have hm_eq : (m : ℝ) = (n : ℝ) - (d_b : ℝ) - (d_d : ℝ) := by
        simp only [m]
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      linarith
    calc (Set.ncard (Piece r) : ℝ)
        ≤ q ^ d_b * q ^ d_d * (Set.ncard (Pow r) : ℝ) *
            q ^ (m - (r - ((shiftCap n) + r_d_cut))) := hreal_r
      _ ≤ q ^ d_b * q ^ d_d * (2 * q ^ ((r : ℝ) / 2)) *
            q ^ (m - (r - ((shiftCap n) + r_d_cut))) := by gcongr
      _ = 2 * (q ^ (d_b : ℝ) * q ^ (d_d : ℝ) * q ^ ((r : ℝ) / 2) *
            q ^ ((m - (r - ((shiftCap n) + r_d_cut)) : ℕ) : ℝ)) := by
          rw [Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast]; ring
      _ = 2 * q ^ ((d_b : ℝ) + (d_d : ℝ) + (r : ℝ) / 2 +
            ((m - (r - ((shiftCap n) + r_d_cut)) : ℕ) : ℝ)) := by
          rw [← Real.rpow_add hqpos, ← Real.rpow_add hqpos, ← Real.rpow_add hqpos]
      _ ≤ 2 * q ^ ((((shiftCap n) + r_d_cut : ℕ) : ℝ) + ((n : ℝ) - (r : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1 hexp_le) (by norm_num)
      _ = 2 * q ^ (((shiftCap n) + r_d_cut : ℕ) : ℝ) * q ^ ((n : ℝ) - (r : ℝ) / 2) := by
          rw [Real.rpow_add hqpos]; ring
  have hPfin : ∀ r ∈ Rrange, (Piece r).Finite :=
    fun _ _ ↦ (smallQuads_finite h n d_b d_d).subset fun _ hx ↦ hx.1
  have hUfin : (⋃ r ∈ (Rrange : Set ℕ), Piece r).Finite := Rrange.finite_toSet.biUnion hPfin
  have hsum_nat : Set.ncard S ≤ ∑ r ∈ Rrange, Set.ncard (Piece r) :=
    (Set.ncard_le_ncard hcover hUfin).trans (ncard_biUnion_finset_le' Rrange Piece hPfin)
  have hsum_real : (Set.ncard S : ℝ) ≤ ∑ r ∈ Rrange, (Set.ncard (Piece r) : ℝ) := by
    exact_mod_cast hsum_nat
  -- Geometric series bound `∑_{r ∈ Icc T_pow (m/2)} q^(-r/2) ≤ 2 * q^(-T_pow/2)`.
  have hgeom : ∑ r ∈ Rrange, q ^ (-(r : ℝ) / 2) ≤ 2 * q ^ (-(T_pow : ℝ) / 2) := by
    have hq_inv : q ^ (-(1 / 2 : ℝ)) ≤ 1 / 2 := by
      have hsq : (2 : ℝ) ≤ q ^ (1 / 2 : ℝ) := by
        have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          norm_num
        calc (2 : ℝ) = (4 : ℝ) ^ (1 / 2 : ℝ) := h4.symm
          _ ≤ q ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) hq4 (by norm_num)
      rw [Real.rpow_neg hqpos.le, one_div]
      exact inv_anti₀ (by norm_num) (by simpa only [one_div] using hsq)
    have hstep_sum : ∀ N : ℕ, ∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ j ≤ 2 := by
      intro N
      have hsum_half : ∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ j = 2 - 2 * (1 / 2 : ℝ) ^ N := by
        induction N with
        | zero => simp
        | succ N ih => rw [Finset.sum_range_succ, ih]; ring
      rw [hsum_half]
      have : (0 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ N := by positivity
      linarith
    have hTm : T_pow ≤ m / 2 := by omega
    have hshift : ∑ r ∈ Rrange, q ^ (-(r : ℝ) / 2) =
        q ^ (-(T_pow : ℝ) / 2) * ∑ j ∈ Finset.range (m / 2 + 1 - T_pow), (q ^ (-(1 / 2 : ℝ))) ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun r _ ↦ r - T_pow) ?_ ?_ ?_ ?_
      · intro r hr; rw [Finset.mem_Icc] at hr; rw [Finset.mem_range]; omega
      · intro r₁ hr₁ r₂ hr₂ heq; rw [Finset.mem_Icc] at hr₁ hr₂; omega
      · intro j hj; rw [Finset.mem_range] at hj
        exact ⟨T_pow + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro r hr
        have hTr : T_pow ≤ r := (Finset.mem_Icc.mp hr).1
        rw [← Real.rpow_natCast (q ^ (-(1 / 2 : ℝ))), ← Real.rpow_mul hqpos.le,
          ← Real.rpow_add hqpos]
        congr 1
        rw [Nat.cast_sub hTr]
        ring
    rw [hshift]
    calc q ^ (-(T_pow : ℝ) / 2) * ∑ j ∈ Finset.range (m / 2 + 1 - T_pow), (q ^ (-(1 / 2 : ℝ))) ^ j
        ≤ q ^ (-(T_pow : ℝ) / 2) * ∑ j ∈ Finset.range (m / 2 + 1 - T_pow), (1 / 2 : ℝ) ^ j := by
          gcongr
      _ ≤ q ^ (-(T_pow : ℝ) / 2) * 2 :=
          mul_le_mul_of_nonneg_left (hstep_sum _) (Real.rpow_nonneg hqpos.le _)
      _ = 2 * q ^ (-(T_pow : ℝ) / 2) := mul_comm _ _
  calc (Set.ncard S : ℝ)
      ≤ ∑ r ∈ Rrange, (Set.ncard (Piece r) : ℝ) := hsum_real
    _ ≤ ∑ r ∈ Rrange, 2 * q ^ (((shiftCap n) + r_d_cut : ℕ) : ℝ) * q ^ ((n : ℝ) - (r : ℝ) / 2) :=
        Finset.sum_le_sum hpiece
    _ = 2 * q ^ (((shiftCap n) + r_d_cut : ℕ) : ℝ) * q ^ (n : ℝ) *
          ∑ r ∈ Rrange, q ^ (-(r : ℝ) / 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [show (n : ℝ) - (r : ℝ) / 2 = (n : ℝ) + (-(r : ℝ) / 2) by ring, Real.rpow_add hqpos]
        ring
    _ ≤ 2 * q ^ (((shiftCap n) + r_d_cut : ℕ) : ℝ) * q ^ (n : ℝ) *
          (2 * q ^ (-(T_pow : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = 4 * q ^ (((shiftCap n) + r_d_cut : ℕ) : ℝ) * q ^ ((n : ℝ) - (T_pow : ℝ) / 2) := by
        rw [show (n : ℝ) - (T_pow : ℝ) / 2 = (n : ℝ) + (-(T_pow : ℝ) / 2) by ring,
          Real.rpow_add hqpos]
        ring

end ChowlaAndTwinPrimeOverFqT
end

/- LargeRestricted -/
section
/-
Adapted from Zach Conn, char2-chowla-twin-primes, db019c0,
lean/New/TwinPrimes/Assembly.lean. Copyright (c) 2026 Zach Conn, Apache-2.0.
For the source notices see SignBStatements.lean. License in the repository LICENSE.
Uniform estimates use the degree of the common factors instead of the total degree of the shift.
-/

namespace ChowlaAndTwinPrimeOverFqT

open Polynomial UniqueFactorizationMonoid
open scoped Classical Polynomial


variable {F : Type*} [Field F] [Fintype F] [CharP F 2]

private lemma natDegree_wronskianSqrt_le_n' {h : F[X]} {n d_b d_d : ℕ}
    (hsum : d_b + d_d ≤ n)
    {q : F[X] × F[X] × F[X] × F[X]} (hq : q ∈ smallQuads F h n d_b d_d) :
    (wronskianSqrt q.2.2.2 q.1).natDegree ≤ n := by
  by_cases h0 : wronskianSqrt q.2.2.2 q.1 = 0
  · simp [h0]
  · have hsq := wronskianSqrt_sq q.2.2.2 q.1
    have hdeg_sq : ((wronskianSqrt q.2.2.2 q.1) ^ 2).natDegree = 2 * (wronskianSqrt q.2.2.2 q.1).natDegree :=
      Polynomial.natDegree_pow _ 2
    have hw : (wronskian q.2.2.2 q.1).natDegree ≤ n - d_b + d_d := by
      have h1 : (Polynomial.derivative q.2.2.2 * q.1).natDegree ≤ n - d_b + d_d := by
        calc (Polynomial.derivative q.2.2.2 * q.1).natDegree
            ≤ (Polynomial.derivative q.2.2.2).natDegree + q.1.natDegree := Polynomial.natDegree_mul_le
          _ ≤ q.2.2.2.natDegree + q.1.natDegree :=
              Nat.add_le_add_right ((Polynomial.natDegree_derivative_le _).trans (Nat.sub_le _ 1)) _
          _ = d_d + (n - d_b) := by rw [hq.2.2.2.1.2, hq.1.2]
          _ = n - d_b + d_d := by omega
      have h2 : (q.2.2.2 * Polynomial.derivative q.1).natDegree ≤ n - d_b + d_d := by
        calc (q.2.2.2 * Polynomial.derivative q.1).natDegree
            ≤ q.2.2.2.natDegree + (Polynomial.derivative q.1).natDegree := Polynomial.natDegree_mul_le
          _ ≤ q.2.2.2.natDegree + q.1.natDegree :=
              Nat.add_le_add_left ((Polynomial.natDegree_derivative_le _).trans (Nat.sub_le _ 1)) _
          _ = d_d + (n - d_b) := by rw [hq.2.2.2.1.2, hq.1.2]
          _ = n - d_b + d_d := by omega
      unfold wronskian
      exact (Polynomial.natDegree_add_le _ _).trans (max_le h2 h1)
    rw [← hsq, hdeg_sq] at hw; omega

set_option maxHeartbeats 2000000 in
/-- The restricted exceptional set on the range where the real exponents absorb the
degree cutoffs. The numeric constant is independent of the shift. -/
lemma large_restricted {a : ℕ} (hcard : Fintype.card F = 2 ^ a)
    (ha : 19 ≤ a) (hAS : ASVandermondeBoundMax2 F a) {h : F[X]} (hh : h ≠ 0)
    {n d_b d_d : ℕ} (hhn : h.natDegree < n) (hn_big : 1000000 ≤ n)
    (hbd : d_b ≤ d_d) (hdd : (d_d : ℝ) ≤ (55 / 100 : ℝ) * (n : ℝ))
    (hsumR : (d_b : ℝ) + (d_d : ℝ) ≤ (969 / 1000 : ℝ) * (n : ℝ)) :
    (Set.ncard {q ∈ smallQuads F h n d_b d_d |
      (1 / 500 : ℝ) * (((n - d_b - d_d : ℕ) : ℝ) / 4) ≤
        ((powPart (wronskianSqrt q.2.2.2 q.1)).natDegree : ℝ)} : ℝ) ≤
      24 * ((n : ℝ) + 1) ^ 5 * (Fintype.card F : ℝ) ^ ((1 - (1 / 1000000 : ℝ)) * (n : ℝ)) := by
  classical
  set q : ℝ := (Fintype.card F : ℝ)
  have hq4 : 4 ≤ Fintype.card F := by
    rw [hcard]; exact le_trans (by decide : 4 ≤ 2 ^ 19) (Nat.pow_le_pow_right (by decide) ha)
  have hqpos : (0 : ℝ) < q := by simp only [q]; exact_mod_cast Fintype.card_pos (α := F)
  have hq1 : (1 : ℝ) ≤ q := by simp only [q]; exact_mod_cast Fintype.card_pos (α := F)
  set δ_L1 : ℝ := 1 / 1000000
  have hsum : d_b + d_d ≤ n := by
    have : (1000 * (d_b + d_d) : ℝ) ≤ (969 * n : ℝ) := by linarith
    have hnat : 1000 * (d_b + d_d) ≤ 969 * n := by exact_mod_cast this
    omega
  set E := {q ∈ smallQuads F h n d_b d_d |
    (1 / 500 : ℝ) * (((n - d_b - d_d : ℕ) : ℝ) / 4) ≤
      ((powPart (wronskianSqrt q.2.2.2 q.1)).natDegree : ℝ)}
  have hn_h : 2000 * shiftCap n + 10000 ≤ n := by unfold shiftCap; omega
  have hn : max 1000000 (2000 * shiftCap n + 10000) ≤ n := max_le hn_big hn_h
  have hcapR : (500000 : ℝ) * (shiftCap n : ℝ) ≤ n := by
    exact_mod_cast (show 500000 * shiftCap n ≤ n from Nat.mul_div_le n 500000)
  have hnR : (1000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_big
  set m : ℕ := n - d_b - d_d
  have hm_nat : 31 * n ≤ 1000 * m := by
    have : (1000 * (d_b + d_d) : ℝ) ≤ (969 * n : ℝ) := by linarith
    have hnat : 1000 * (d_b + d_d) ≤ 969 * n := by exact_mod_cast this
    omega
  set T_pow : ℕ := Nat.ceil ((1 / 500 : ℝ) * ((m : ℝ) / 4))
  set r_d_cut : ℕ := T_pow / 4
  set L_cut : ℕ := Nat.ceil ((3 / 1000 : ℝ) * (n : ℝ))
  have hT_ge : (m : ℝ) / 2000 ≤ (T_pow : ℝ) := by
    have := Nat.le_ceil ((1 / 500 : ℝ) * ((m : ℝ) / 4)); linarith
  have hT_lt : (T_pow : ℝ) < (m : ℝ) / 2000 + 1 := by
    have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (1 / 500 : ℝ) * ((m : ℝ) / 4)); linarith
  have hT_16 : 16 ≤ T_pow := by
    have hmR : (31000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 31000 ≤ m by omega)
    have h1 : (15 : ℝ) < (T_pow : ℝ) := by linarith
    have h2 : 15 < T_pow := by exact_mod_cast h1
    omega
  have hL_ge : (3 / 1000 : ℝ) * (n : ℝ) ≤ (L_cut : ℝ) := Nat.le_ceil _
  have hL_lt : (L_cut : ℝ) < (3 / 1000 : ℝ) * (n : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hh_lt_L : (shiftCap n) < L_cut := by
    have h2 : (2000 * (shiftCap n) + 10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_h
    have h1 : ((shiftCap n) : ℝ) < (L_cut : ℝ) := by linarith
    exact_mod_cast h1
  have hrd_le_2L : r_d_cut ≤ 2 * L_cut := by
    have h1R : 4 * (r_d_cut : ℝ) ≤ (T_pow : ℝ) := by exact_mod_cast Nat.mul_div_le T_pow 4
    have hm_le : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show m ≤ n by omega)
    have h2 : (r_d_cut : ℝ) ≤ 2 * (L_cut : ℝ) := by linarith
    exact_mod_cast h2
  have hTL : T_pow + 3 * L_cut ≤ m / 2 := by
    have hm2 : (m : ℝ) / 2 - 1 / 2 ≤ ((m / 2 : ℕ) : ℝ) := by
      have hdivR : (m : ℝ) ≤ 2 * ((m / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast (show m ≤ 2 * (m / 2) + 1 by omega)
      linarith
    have hm_n : (31 / 1000 : ℝ) * (n : ℝ) ≤ (m : ℝ) := by
      have : (31 * n : ℝ) ≤ (1000 * m : ℝ) := by exact_mod_cast hm_nat
      linarith
    have hm_le : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show m ≤ n by omega)
    have hR : ((T_pow + 3 * L_cut : ℕ) : ℝ) ≤ ((m / 2 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast hR
  let E₁ := {q ∈ sum3Quads F h n d_b d_d | r_d_cut ≤ (powPart q.2.2.2).natDegree}
  let E₂ := {q ∈ smallQuads F h n d_b d_d |
    (powPart q.2.2.2).natDegree < r_d_cut ∧
    T_pow ≤ (powPart (wronskianSqrt q.2.2.2 q.1)).natDegree ∧
    ∀ P ∈ primes F, P ^ 2 ∣ wronskianSqrt q.2.2.2 q.1 → P.natDegree ≤ L_cut}
  let E₃ₐ := ⋃ ℓ ∈ (Finset.Icc (L_cut + 1) n : Set ℕ),
    ⋃ P ∈ (primesOfDegCoprime F h ℓ : Set F[X]),
      {q ∈ sum3Quads F h n d_b d_d |
        P ∣ q.2.1 ∧ IsCoprime P q.2.2.2 ∧ P ^ 2 ∣ wronskianSqrt q.2.2.2 q.1}
  let E₃b := ⋃ ℓ ∈ (Finset.Icc (L_cut + 1) n : Set ℕ),
    ⋃ P ∈ (primesOfDegCoprime F h ℓ : Set F[X]),
      {q ∈ smallQuads F h n d_b d_d |
        (powPart q.2.2.2).natDegree < r_d_cut ∧ IsCoprime P (q.2.1 * q.2.2.2) ∧
        wronskianSqrt q.2.2.2 q.1 ≠ 0 ∧ P ^ 2 ∣ wronskianSqrt q.2.2.2 q.1}
  have hcov : E ⊆ ((E₁ ∪ E₂) ∪ E₃ₐ) ∪ E₃b := by
    rintro ⟨a', b', c', d'⟩ ⟨hq, hpowR⟩
    have hT_le : T_pow ≤ (powPart (wronskianSqrt d' a')).natDegree := Nat.ceil_le.mpr hpowR
    by_cases hrd_ge : r_d_cut ≤ (powPart d').natDegree
    · exact Or.inl (Or.inl (Or.inl ⟨smallQuads_sub hq, hrd_ge⟩))
    · have hrd_lt : (powPart d').natDegree < r_d_cut := Nat.lt_of_not_ge hrd_ge
      by_cases hsmall : ∀ P ∈ primes F, P ^ 2 ∣ wronskianSqrt d' a' → P.natDegree ≤ L_cut
      · exact Or.inl (Or.inl (Or.inr ⟨hq, hrd_lt, hT_le, hsmall⟩))
      · push Not at hsmall
        obtain ⟨P, hPpr, hP2, hPdeg_gt⟩ := hsmall
        have hQne : wronskianSqrt d' a' ≠ 0 := by
          intro h0; rw [h0, powPart_zero, Polynomial.natDegree_one] at hT_le; omega
        have hPdeg_le_n : P.natDegree ≤ n := by
          have h1 := Polynomial.natDegree_le_of_dvd hP2 hQne
          rw [Polynomial.natDegree_pow] at h1
          have h2 := natDegree_wronskianSqrt_le_n' hsum hq
          dsimp only at h2
          omega
        have hP_cop_h : IsCoprime P h :=
          hq.2.2.2.2.2.2.2.2 P hPpr (lt_trans hh_lt_L hPdeg_gt) hP2
        have hP_mem : P ∈ primesOfDegCoprime F h P.natDegree :=
          mem_primesOfDegCoprime.mpr ⟨hPpr, rfl, hP_cop_h⟩
        have hℓ_mem : P.natDegree ∈ Finset.Icc (L_cut + 1) n := Finset.mem_Icc.mpr ⟨hPdeg_gt, hPdeg_le_n⟩
        have hP_cop_d : IsCoprime P d' := by
          rcases dvd_or_isCoprime_of_mem_primes hPpr d' with hPd | hcop
          · exfalso
            have hP_dvd_Q : P ∣ wronskianSqrt d' a' := (dvd_pow_self P (by decide : 2 ≠ 0)).trans hP2
            rcases dvd_h_or_sq_dvd_d_of_dvd_d_and_dvd_wronskianSqrt hq.2.2.2.2.1 hPpr hPd hP_dvd_Q with
              hPh | hP2d
            · exact hPpr.2.not_isUnit (hP_cop_h.isUnit_of_dvd' dvd_rfl hPh)
            · have hle := two_mul_natDegree_le_powPart_of_sq_dvd hPpr hq.2.2.2.1.1 hP2d
              dsimp only at hle
              omega
          · exact hcop
        rcases dvd_or_isCoprime_of_mem_primes hPpr b' with hPb | hP_cop_b
        · exact Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨P.natDegree, hℓ_mem,
            Set.mem_iUnion₂.mpr ⟨P, hP_mem, smallQuads_sub hq, hPb, hP_cop_d, hP2⟩⟩))
        · exact Or.inr (Set.mem_iUnion₂.mpr ⟨P.natDegree, hℓ_mem,
            Set.mem_iUnion₂.mpr ⟨P, hP_mem, hq, hrd_lt, hP_cop_b.mul_right hP_cop_d, hQne, hP2⟩⟩)
  have hE₁_fin : E₁.Finite := (sum3Quads_finite h n d_b d_d).subset fun _ hx ↦ hx.1
  have hE₂_fin : E₂.Finite := (smallQuads_finite h n d_b d_d).subset fun _ hx ↦ hx.1
  have hE₃ₐ_fin : E₃ₐ.Finite :=
    (Finset.Icc (L_cut + 1) n).finite_toSet.biUnion fun ℓ _ ↦
      (primesOfDegCoprime F h ℓ).finite_toSet.biUnion fun _ _ ↦
        (sum3Quads_finite h n d_b d_d).subset fun _ hx ↦ hx.1
  have hE₃b_fin : E₃b.Finite :=
    (Finset.Icc (L_cut + 1) n).finite_toSet.biUnion fun ℓ _ ↦
      (primesOfDegCoprime F h ℓ).finite_toSet.biUnion fun _ _ ↦
        (smallQuads_finite h n d_b d_d).subset fun _ hx ↦ hx.1
  have hsplitR : (Set.ncard E : ℝ) ≤
      (Set.ncard E₁ : ℝ) + (Set.ncard E₂ : ℝ) + (Set.ncard E₃ₐ : ℝ) + (Set.ncard E₃b : ℝ) := by
    have h1 := Set.ncard_le_ncard hcov (((hE₁_fin.union hE₂_fin).union hE₃ₐ_fin).union hE₃b_fin)
    have h2 := Set.ncard_union_le ((E₁ ∪ E₂) ∪ E₃ₐ) E₃b
    have h3 := Set.ncard_union_le (E₁ ∪ E₂) E₃ₐ
    have h4 := Set.ncard_union_le E₁ E₂
    exact_mod_cast (show Set.ncard E ≤ Set.ncard E₁ + Set.ncard E₂ + Set.ncard E₃ₐ + Set.ncard E₃b by omega)
  have hB₁ : (Set.ncard E₁ : ℝ) ≤ 4 * q ^ ((1 - δ_L1) * (n : ℝ)) := by
    have h1 := ncard_sum3_powPart_d_ge_le hq4 hsum r_d_cut (h := h)
    have hexp : (n : ℝ) - (r_d_cut : ℝ) / 2 ≤ (1 - δ_L1) * (n : ℝ) := by
      have h4rR : (T_pow : ℝ) < 4 * (r_d_cut : ℝ) + 4 := by exact_mod_cast (show T_pow < 4 * r_d_cut + 4 by omega)
      have hm_n : (31 / 1000 : ℝ) * (n : ℝ) ≤ (m : ℝ) := by
        have : (31 * n : ℝ) ≤ (1000 * m : ℝ) := by exact_mod_cast hm_nat
        linarith
      dsimp only [δ_L1]; linarith
    exact h1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1 hexp) (by norm_num))
  have hB₂ : (Set.ncard E₂ : ℝ) ≤ 4 * q ^ ((1 - δ_L1) * (n : ℝ)) := by
    have h1 := ncard_sum3_small_primes_powPart_ge_le hq4 hh hsum (r_d_cut := r_d_cut)
      (T_pow := T_pow) (L_cut := L_cut) (by omega) hTL
    have hexp : ((shiftCap n + r_d_cut : ℕ) : ℝ) + ((n : ℝ) - (T_pow : ℝ) / 2) ≤
        (1 - δ_L1) * (n : ℝ) := by
      rw [Nat.cast_add]
      have h4rR : 4 * (r_d_cut : ℝ) ≤ (T_pow : ℝ) := by exact_mod_cast Nat.mul_div_le T_pow 4
      have hm_n : (31 / 1000 : ℝ) * (n : ℝ) ≤ (m : ℝ) := by
        have : (31 * n : ℝ) ≤ (1000 * m : ℝ) := by exact_mod_cast hm_nat
        linarith
      dsimp only [δ_L1]; linarith
    calc (Set.ncard E₂ : ℝ)
        ≤ 4 * q ^ ((shiftCap n + r_d_cut : ℕ) : ℝ) * q ^ ((n : ℝ) - (T_pow : ℝ) / 2) := h1
      _ = 4 * q ^ (((shiftCap n + r_d_cut : ℕ) : ℝ) + ((n : ℝ) - (T_pow : ℝ) / 2)) := by
          rw [Real.rpow_add hqpos, mul_assoc]
      _ ≤ 4 * q ^ ((1 - δ_L1) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1 hexp) (by norm_num)
  have hB₃ₐ : (Set.ncard E₃ₐ : ℝ) ≤ ((n : ℝ) + 1) * q ^ ((1 - δ_L1) * (n : ℝ)) := by
    have hnat : Set.ncard E₃ₐ ≤ ∑ ℓ ∈ Finset.Icc (L_cut + 1) n, Fintype.card F ^ (n - min (2 * ℓ) (m / 2)) := by
      calc Set.ncard E₃ₐ
          ≤ ∑ ℓ ∈ Finset.Icc (L_cut + 1) n, Set.ncard _ := ncard_biUnion_finset_le' _ _ fun ℓ _ ↦
              (primesOfDegCoprime F h ℓ).finite_toSet.biUnion fun _ _ ↦
                (sum3Quads_finite h n d_b d_d).subset fun _ hx ↦ hx.1
        _ ≤ ∑ ℓ ∈ Finset.Icc (L_cut + 1) n, ∑ P ∈ primesOfDegCoprime F h ℓ, Set.ncard _ :=
            Finset.sum_le_sum fun ℓ _ ↦ ncard_biUnion_finset_le' _ _ fun _ _ ↦
              (sum3Quads_finite h n d_b d_d).subset fun _ hx ↦ hx.1
        _ ≤ _ := Finset.sum_le_sum fun ℓ _ ↦ ncard_sum3_P_dvd_b_le hsum
    have hreal : (Set.ncard E₃ₐ : ℝ) ≤
        ∑ ℓ ∈ Finset.Icc (L_cut + 1) n, q ^ ((n - min (2 * ℓ) (m / 2) : ℕ) : ℝ) := by
      simp only [Real.rpow_natCast, q]; exact_mod_cast hnat
    have hterm : ∀ ℓ ∈ Finset.Icc (L_cut + 1) n,
        q ^ ((n - min (2 * ℓ) (m / 2) : ℕ) : ℝ) ≤ q ^ ((1 - δ_L1) * (n : ℝ)) := by
      intro ℓ hℓ
      have hℓ_gt : L_cut < ℓ := (Finset.mem_Icc.mp hℓ).1
      refine Real.rpow_le_rpow_of_exponent_le hq1 ?_
      have hle : min (2 * ℓ) (m / 2) ≤ n := le_trans (min_le_right _ _) (by omega)
      rw [Nat.cast_sub hle, Nat.cast_min, Nat.cast_mul, Nat.cast_ofNat]
      have h2ℓ : (6 / 1000 : ℝ) * (n : ℝ) ≤ 2 * (ℓ : ℝ) := by
        have : (L_cut : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ_gt
        linarith
      have hm2 : (6 / 1000 : ℝ) * (n : ℝ) ≤ ((m / 2 : ℕ) : ℝ) := by
        have hdivR : (m : ℝ) ≤ 2 * ((m / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast (show m ≤ 2 * (m / 2) + 1 by omega)
        have hm_n : (31 / 1000 : ℝ) * (n : ℝ) ≤ (m : ℝ) := by
          have : (31 * n : ℝ) ≤ (1000 * m : ℝ) := by exact_mod_cast hm_nat
          linarith
        linarith
      have hmin_ge := le_min h2ℓ hm2
      dsimp only [δ_L1]; linarith
    have hcard_Icc : ((Finset.Icc (L_cut + 1) n).card : ℝ) ≤ (n : ℝ) + 1 := by
      exact_mod_cast (show (Finset.Icc (L_cut + 1) n).card ≤ n + 1 by rw [Nat.card_Icc]; omega)
    calc (Set.ncard E₃ₐ : ℝ)
        ≤ ∑ ℓ ∈ Finset.Icc (L_cut + 1) n, q ^ ((n - min (2 * ℓ) (m / 2) : ℕ) : ℝ) := hreal
      _ ≤ ∑ _ℓ ∈ Finset.Icc (L_cut + 1) n, q ^ ((1 - δ_L1) * (n : ℝ)) := Finset.sum_le_sum hterm
      _ = ((Finset.Icc (L_cut + 1) n).card : ℝ) * q ^ ((1 - δ_L1) * (n : ℝ)) := by simp
      _ ≤ ((n : ℝ) + 1) * q ^ ((1 - δ_L1) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard_Icc (Real.rpow_nonneg hqpos.le _)
  have hB₃b : (Set.ncard E₃b : ℝ) ≤
      12 * ((n : ℝ) + 1) ^ 5 * q ^ ((1 - δ_L1) * (n : ℝ)) := by
    have hnat : Set.ncard E₃b ≤ ∑ ℓ ∈ Finset.Icc (L_cut + 1) n, ∑ P ∈ primesOfDegCoprime F h ℓ,
        Set.ncard {q ∈ smallQuads F h n d_b d_d |
          (powPart q.2.2.2).natDegree < r_d_cut ∧ IsCoprime P (q.2.1 * q.2.2.2) ∧
          wronskianSqrt q.2.2.2 q.1 ≠ 0 ∧ P ^ 2 ∣ wronskianSqrt q.2.2.2 q.1} := by
      calc Set.ncard E₃b
          ≤ ∑ ℓ ∈ Finset.Icc (L_cut + 1) n, Set.ncard _ := ncard_biUnion_finset_le' _ _ fun ℓ _ ↦
              (primesOfDegCoprime F h ℓ).finite_toSet.biUnion fun _ _ ↦
                (smallQuads_finite h n d_b d_d).subset fun _ hx ↦ hx.1
        _ ≤ _ := Finset.sum_le_sum fun ℓ _ ↦ ncard_biUnion_finset_le' _ _ fun _ _ ↦
            (smallQuads_finite h n d_b d_d).subset fun _ hx ↦ hx.1
    have hreal : (Set.ncard E₃b : ℝ) ≤
        ∑ ℓ ∈ Finset.Icc (L_cut + 1) n, smallSumN_P2_small_pow_d F h n d_b d_d ℓ r_d_cut := by
      unfold smallSumN_P2_small_pow_d; exact_mod_cast hnat
    have hcard_Icc : ((Finset.Icc (L_cut + 1) n).card : ℝ) ≤ (n : ℝ) + 1 := by
      exact_mod_cast (show (Finset.Icc (L_cut + 1) n).card ≤ n + 1 by rw [Nat.card_Icc]; omega)
    have hqexp_le : q ^ (shiftCap n + 1) * q ^ (shiftCap n + 1) *
        q ^ ((1 - 1 / 1000 : ℝ) * (n : ℝ)) ≤ q ^ ((1 - δ_L1) * (n : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hqpos, ← Real.rpow_add hqpos]
      apply Real.rpow_le_rpow_of_exponent_le hq1
      push_cast
      dsimp only [δ_L1]
      linarith
    calc (Set.ncard E₃b : ℝ)
        ≤ ∑ ℓ ∈ Finset.Icc (L_cut + 1) n, smallSumN_P2_small_pow_d F h n d_b d_d ℓ r_d_cut := hreal
      _ ≤ ∑ _ℓ ∈ Finset.Icc (L_cut + 1) n,
            12 * q ^ (shiftCap n + 1) * q ^ (shiftCap n + 1) * ((n : ℝ) + 1) ^ 4 *
              q ^ ((1 - 1 / 1000 : ℝ) * (n : ℝ)) :=
          Finset.sum_le_sum fun ℓ hℓ ↦
            sum3_large_prime_per_ell_max2_le hcard ha hAS hh hhn hn hbd hdd hsumR (Finset.mem_Icc.mp hℓ).1
      _ = ((Finset.Icc (L_cut + 1) n).card : ℝ) *
            (12 * q ^ (shiftCap n + 1) * q ^ (shiftCap n + 1) * ((n : ℝ) + 1) ^ 4 *
              q ^ ((1 - 1 / 1000 : ℝ) * (n : ℝ))) := by simp
      _ ≤ ((n : ℝ) + 1) * (12 * q ^ (shiftCap n + 1) * q ^ (shiftCap n + 1) * ((n : ℝ) + 1) ^ 4 *
            q ^ ((1 - 1 / 1000 : ℝ) * (n : ℝ))) :=
          mul_le_mul_of_nonneg_right hcard_Icc (by positivity)
      _ = 12 * ((n : ℝ) + 1) ^ 5 *
            (q ^ (shiftCap n + 1) * q ^ (shiftCap n + 1) * q ^ ((1 - 1 / 1000 : ℝ) * (n : ℝ))) := by ring
      _ ≤ 12 * ((n : ℝ) + 1) ^ 5 * q ^ ((1 - δ_L1) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hqexp_le (by positivity)
  have hcoeff_sum : (4 : ℝ) + 4 + ((n : ℝ) + 1) + 12 * ((n : ℝ) + 1) ^ 5 ≤
      24 * ((n : ℝ) + 1) ^ 5 := by
    have h1 : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 5 := by
      simpa using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ n + 1) (by decide : 1 ≤ 5)
    linarith
  calc (Set.ncard E : ℝ)
      ≤ (Set.ncard E₁ : ℝ) + (Set.ncard E₂ : ℝ) + (Set.ncard E₃ₐ : ℝ) + (Set.ncard E₃b : ℝ) := hsplitR
    _ ≤ _ := add_le_add (add_le_add (add_le_add hB₁ hB₂) hB₃ₐ) hB₃b
    _ = (4 + 4 + ((n : ℝ) + 1) + 12 * ((n : ℝ) + 1) ^ 5) * q ^ ((1 - δ_L1) * (n : ℝ)) := by ring
    _ ≤ 24 * ((n : ℝ) + 1) ^ 5 * q ^ ((1 - δ_L1) * (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hcoeff_sum (Real.rpow_nonneg hqpos.le _)


end ChowlaAndTwinPrimeOverFqT
end

/- LargePrime -/
section
/-
Adapted from Zach Conn, char2-chowla-twin-primes, db019c0,
lean/New/TwinPrimes/Assembly.lean. Copyright (c) 2026 Zach Conn, Apache-2.0.
For the source notices see SignBStatements.lean. License in the repository LICENSE.
Replaced the shift-dependent constant by a uniform one using a cutoff and a divisor bound.
-/

namespace ChowlaAndTwinPrimeOverFqT

open Polynomial UniqueFactorizationMonoid
open scoped Classical Polynomial


variable {F : Type} [Field F] [Fintype F] [CharP F 2]

/-- The exceptional set estimate, uniform over all nonzero shifts of degree below n. -/
theorem sum3_large_prime_exceptional_uniform {a : ℕ} (hcard : Fintype.card F = 2 ^ a)
    (ha : 19 ≤ a) (hAS : ASVandermondeBoundMax2 F a) :
    ∃ C_h : ℝ, 0 < C_h ∧
      ∀ (h : F[X]), h ≠ 0 → ∀ (n d_b d_d : ℕ), h.natDegree < n →
        d_b ≤ d_d →
        (d_d : ℝ) ≤ (55 / 100 : ℝ) * (n : ℝ) →
        (d_b : ℝ) + (d_d : ℝ) ≤ (969 / 1000 : ℝ) * (n : ℝ) →
        (Set.ncard {q ∈ sum3Quads F h n d_b d_d |
          (1 / 500 : ℝ) * (((n - d_b - d_d : ℕ) : ℝ) / 4) ≤
            ((powPart (wronskianSqrt q.2.2.2 q.1)).natDegree : ℝ)} : ℝ) ≤
          C_h * ((n : ℝ) + 1) ^ 5 * (Fintype.card F : ℝ) ^ ((1 - (1 / 1000000 : ℝ)) * (n : ℝ)) := by
  classical
  set q : ℝ := (Fintype.card F : ℝ)
  have hqpos : (0 : ℝ) < q := by simp only [q]; exact_mod_cast Fintype.card_pos (α := F)
  have hq1 : (1 : ℝ) ≤ q := by simp only [q]; exact_mod_cast Fintype.card_pos (α := F)
  set δ_L1 : ℝ := 1 / 1000000
  obtain ⟨A, hA, hdiv⟩ := monicDivisors_bound F (show 0 < δ_L1 by dsimp [δ_L1]; norm_num)
  set C_h : ℝ := max q (24 + 3 * A * q)
  have hCh_pos : 0 < C_h := lt_of_lt_of_le hqpos (le_max_left _ _)
  refine ⟨C_h, hCh_pos, fun h hh n d_b d_d hhn hbd hdd hsumR ↦ ?_⟩
  have hsum_nat : 1000 * (d_b + d_d) ≤ 969 * n := by
    exact_mod_cast (show (1000 * (d_b + d_d) : ℝ) ≤ (969 * n : ℝ) by linarith)
  have hsum : d_b + d_d ≤ n := by omega
  set E := {q ∈ sum3Quads F h n d_b d_d |
    (1 / 500 : ℝ) * (((n - d_b - d_d : ℕ) : ℝ) / 4) ≤
      ((powPart (wronskianSqrt q.2.2.2 q.1)).natDegree : ℝ)}
  have hpoly1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 5 := one_le_pow₀ (by linarith)
  by_cases hn_lt : n < 1000000
  · have hnat : Set.ncard E ≤ Fintype.card F ^ n :=
      (Set.ncard_le_ncard (show E ⊆ _ from fun _ hq ↦ hq.1) (sum3Quads_finite h n d_b d_d)).trans (ncard_sum3Quads_le hsum)
    have hreal : (Set.ncard E : ℝ) ≤ q ^ (n : ℝ) := by
      rw [Real.rpow_natCast]; simp only [q]; exact_mod_cast hnat
    have hqN : q ^ (δ_L1 * (n : ℝ)) ≤ C_h := by
      calc q ^ (δ_L1 * (n : ℝ))
          ≤ q ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hq1 (by
              have : (n : ℝ) ≤ 1000000 := by exact_mod_cast le_of_lt hn_lt
              dsimp only [δ_L1]; linarith)
        _ = q := Real.rpow_one q
        _ ≤ C_h := le_max_left _ _
    calc (Set.ncard E : ℝ)
        ≤ q ^ (n : ℝ) := hreal
      _ = q ^ (δ_L1 * (n : ℝ)) * q ^ ((1 - δ_L1) * (n : ℝ)) := by rw [← Real.rpow_add hqpos]; congr 1; ring
      _ = q ^ (δ_L1 * (n : ℝ)) * 1 * q ^ ((1 - δ_L1) * (n : ℝ)) := by ring
      _ ≤ C_h * ((n : ℝ) + 1) ^ 5 * q ^ ((1 - δ_L1) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hqN hpoly1 (by norm_num) hCh_pos.le)
            (Real.rpow_nonneg hqpos.le _)
  · let R := {q ∈ smallQuads F h n d_b d_d |
      (1 / 500 : ℝ) * (((n - d_b - d_d : ℕ) : ℝ) / 4) ≤
        ((powPart (wronskianSqrt q.2.2.2 q.1)).natDegree : ℝ)}
    let O := sum3Quads F h n d_b d_d \ smallQuads F h n d_b d_d
    have hsub : E ⊆ R ∪ O := by
      rintro x ⟨hx, hpow⟩
      by_cases hsmall : x ∈ smallQuads F h n d_b d_d
      · exact Or.inl ⟨hsmall, hpow⟩
      · exact Or.inr ⟨hx, hsmall⟩
    have hRfin : R.Finite := (smallQuads_finite h n d_b d_d).subset fun _ hr ↦ hr.1
    have hOfin : O.Finite := (sum3Quads_finite h n d_b d_d).sdiff
    have hsumE : (Set.ncard E : ℝ) ≤ (Set.ncard R : ℝ) + (Set.ncard O : ℝ) := by
      exact_mod_cast (Set.ncard_le_ncard hsub (hRfin.union hOfin)).trans (Set.ncard_union_le _ _)
    have hR : (Set.ncard R : ℝ) ≤
        24 * ((n : ℝ) + 1) ^ 5 * q ^ ((1 - δ_L1) * (n : ℝ)) :=
      large_restricted hcard ha hAS hh hhn (Nat.le_of_not_lt hn_lt) hbd hdd hsumR
    have hcap : shiftCap n ≤ (n - d_b - d_d) / 2 := by unfold shiftCap; omega
    have hO : (Set.ncard O : ℝ) ≤
        3 * A * q * ((n : ℝ) + 1) ^ 5 * q ^ ((1 - δ_L1) * (n : ℝ)) := by
      have h1 : (Set.ncard O : ℝ) ≤ ((monicDivisors h).card : ℝ) *
          (3 * q ^ ((n - shiftCap n : ℕ) : ℝ)) := by
        rw [Real.rpow_natCast]
        simp only [q]
        exact_mod_cast ncard_outside_smallQuads hh hsum hcap
      have hτ : ((monicDivisors h).card : ℝ) ≤
          A * q ^ (δ_L1 * (n : ℝ)) := by
        simpa only [Nat.card_eq_fintype_card, q] using hdiv n h hh hhn.le
      have hexp : δ_L1 * (n : ℝ) + ((n - shiftCap n : ℕ) : ℝ) ≤
          1 + (1 - δ_L1) * (n : ℝ) := by
        rw [Nat.cast_sub (show shiftCap n ≤ n by omega)]
        have hcapR : (n : ℝ) ≤ 500000 * (shiftCap n : ℝ) + 500000 := by
          exact_mod_cast (show n ≤ 500000 * shiftCap n + 500000 by unfold shiftCap; omega)
        dsimp only [δ_L1]
        linarith
      calc (Set.ncard O : ℝ)
          ≤ A * q ^ (δ_L1 * (n : ℝ)) * (3 * q ^ ((n - shiftCap n : ℕ) : ℝ)) :=
            h1.trans (mul_le_mul_of_nonneg_right hτ (by positivity))
        _ = 3 * A * q ^ (δ_L1 * (n : ℝ) + ((n - shiftCap n : ℕ) : ℝ)) := by
          rw [Real.rpow_add hqpos]; ring
        _ ≤ 3 * A * q ^ (1 + (1 - δ_L1) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1 hexp) (by positivity)
        _ = 3 * A * q * 1 * q ^ ((1 - δ_L1) * (n : ℝ)) := by
          rw [Real.rpow_add hqpos, Real.rpow_one]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpoly1 (by positivity))
          (by positivity)
    calc (Set.ncard E : ℝ)
        ≤ _ := hsumE.trans (add_le_add hR hO)
      _ = (24 + 3 * A * q) * ((n : ℝ) + 1) ^ 5 * q ^ ((1 - δ_L1) * (n : ℝ)) := by ring
      _ ≤ C_h * ((n : ℝ) + 1) ^ 5 * q ^ ((1 - δ_L1) * (n : ℝ)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity)


end ChowlaAndTwinPrimeOverFqT
end
