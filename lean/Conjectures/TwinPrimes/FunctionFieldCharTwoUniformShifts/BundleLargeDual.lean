import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleLargeCapped

/- LargeDual -/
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

section BoundIIStar

variable {F : Type*} [Field F] [Fintype F]

omit [Fintype F] in
/-- Divisibility by a coprime factor on the left of a residue congruence. -/
private lemma exists_shift_of_isCoprime_dvd {D_mod u R : F[X]} (hcop : IsCoprime D_mod u) :
    ∃ R₀ : F[X], ∀ q : F[X], D_mod ∣ u * q + R → D_mod ∣ q - R₀ := by
  obtain ⟨x, y, hxy⟩ := hcop
  refine ⟨-(y * R), fun q hdvd ↦ ?_⟩
  have h1 : D_mod ∣ y * (u * q + R) := dvd_mul_of_dvd_right hdvd y
  have h2 : q - -(y * R) = y * (u * q + R) + D_mod * (x * q) := by
    linear_combination q * hxy.symm
  rw [h2]
  exact dvd_add h1 (dvd_mul_right D_mod _)

private lemma sum_union_le_nat {α : Type*} [DecidableEq α] (s t : Finset α) (f : α → ℕ) :
    ∑ x ∈ s ∪ t, f x ≤ (∑ x ∈ s, f x) + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  omega

private lemma sum_biUnion_le_nat {ι α : Type*} [DecidableEq α] (s : Finset ι) (t : ι → Finset α)
    (f : α → ℕ) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert his]
    exact (sum_union_le_nat _ _ _).trans (Nat.add_le_add_left ih _)

set_option maxHeartbeats 2000000 in
/-- **Bound II*** (`boundIIStar_count_le`):
for `h ≠ 0`, `d_b ≤ d_d`, `d_b + d_d ≤ n`, and any `ℓ : ℕ`,
`smallSumN_P2 h n d_b d_d ℓ ≤ |F| ^ (n + ℓ - (d_d - d_b)) + 3 * Fintype.card F ^ (shiftCap n + 1) * (d_b + 1) * |F| ^ (shiftCap n) * |F| ^ (n + ℓ - min (2 * ℓ) ((n - d_d + d_b) / 2))`.
(Handles arbitrary non-squarefree `b` and non-coprime `(b, c)` unconditionally!) -/
theorem boundIIStar_count_le [CharP F 2]
    {h : F[X]} (hh : h ≠ 0) {n d_b d_d ℓ : ℕ}
    (hbd : d_b ≤ d_d) (hsum : d_b + d_d ≤ n) :
    smallSumN_P2 (F := F) h n d_b d_d ℓ ≤
      (Fintype.card F : ℝ) ^ ((n + ℓ - (d_d - d_b) : ℕ) : ℝ) +
      3 * (Fintype.card F : ℝ) ^ (shiftCap n + 1) * ((d_b : ℝ) + 1) * (Fintype.card F : ℝ) ^ (shiftCap n) *
        (Fintype.card F : ℝ) ^ ((n + ℓ - min (2 * ℓ) ((n - d_d + d_b) / 2) : ℕ) : ℝ) := by
  set du : ℕ := d_d - d_b
  set K₂ : ℕ := (n - d_d + d_b) / 2
  let Cfin : Finset F[X] := (monicOfDegree_finite (F := F) (n - d_d)).toFinset
  let Gdiv : Finset F[X] := smallDivisors h n
  -- For fixed `P ∈ primesOfDegCoprime F h ℓ` and `(b, c)`, bound the `d`-fiber size.
  let Sbc (P b c : F[X]) : Set F[X] :=
    {d ∈ monicOfDegree F d_d |
      ∃ a : F[X], (a, b, c, d) ∈ smallQuads F h n d_b d_d ∧
        IsCoprime P (b * d) ∧ P ^ 2 ∣ wronskianSqrt d a}
  let Kset (P b c g : F[X]) : Set F[X] :=
    {u₁ : F[X] | u₁ ≠ 0 ∧ u₁.degree < ((du + g.natDegree : ℕ) : WithBot ℕ) ∧
      P ^ 2 ∣ u₁ * wronskianSqrt b c + polySqrt (Polynomial.derivative (g * h * u₁))}
  have hKfin : ∀ P b c g, (Kset P b c g).Finite := fun P b c g ↦
    (finite_degree_lt (F := F) (du + g.natDegree)).subset fun _ hu ↦ hu.2.1
  have hSbc_le : ∀ P ∈ primesOfDegCoprime F h ℓ, ∀ b ∈ monicOfDegree F d_b,
      ∀ c ∈ monicOfDegree F (n - d_d),
      Set.ncard (Sbc P b c) ≤ 1 + ∑ g ∈ Gdiv, Set.ncard (Kset P b c g) := by
    intro P hP b hb c _
    by_cases hne : (Sbc P b c).Nonempty
    · obtain ⟨d₀, hd₀, a₀, hq₀, hcopP₀, hP2₀⟩ := hne
      set g₀ := normalize (EuclideanDomain.gcd b c)
      have hgc_ne : EuclideanDomain.gcd b c ≠ 0 :=
        fun h0 ↦ hb.1.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
      have hg₀_mon : g₀.Monic := Polynomial.monic_normalize hgc_ne
      have hg₀_dvd_b : g₀ ∣ b := (normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_left b c)
      have hg₀_dvd_c : g₀ ∣ c := (normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_right b c)
      have hg₀_dvd_h : g₀ ∣ h := by
        have hh_eq : h = c * d₀ - a₀ * b := eq_sub_of_add_eq' hq₀.2.2.2.2.1
        rw [hh_eq]
        exact dvd_sub (dvd_mul_of_dvd_left hg₀_dvd_c d₀) (dvd_mul_of_dvd_right hg₀_dvd_b a₀)
      have hg₀_mem : g₀ ∈ Gdiv := (mem_smallDivisors hh).mpr
        ⟨hg₀_mon, hg₀_dvd_h, hq₀.2.2.2.2.2.2.1.bound hh hg₀_dvd_b hg₀_dvd_h⟩
      set b' := b / g₀
      set c' := c / g₀
      have hb_eq : b = g₀ * b' := (EuclideanDomain.mul_div_cancel' hg₀_mon.ne_zero hg₀_dvd_b).symm
      have hc_eq : c = g₀ * c' := (EuclideanDomain.mul_div_cancel' hg₀_mon.ne_zero hg₀_dvd_c).symm
      have hb'_ne : b' ≠ 0 := fun h0 ↦ hb.1.ne_zero (by rw [hb_eq, h0, mul_zero])
      have hb'_deg : b'.natDegree = d_b - g₀.natDegree := by
        have h1 := Polynomial.natDegree_mul hg₀_mon.ne_zero hb'_ne
        rw [← hb_eq, hb.2] at h1
        omega
      have hcop_bc' : IsCoprime b' c' := by
        obtain ⟨u, hu⟩ := (normalize_associated (EuclideanDomain.gcd b c)).symm
        refine ⟨EuclideanDomain.gcdA b c * (u : F[X]), EuclideanDomain.gcdB b c * (u : F[X]),
          mul_left_cancel₀ hg₀_mon.ne_zero ?_⟩
        have hab := EuclideanDomain.gcd_eq_gcd_ab b c
        calc g₀ * (EuclideanDomain.gcdA b c * (u : F[X]) * b' +
              EuclideanDomain.gcdB b c * (u : F[X]) * c')
            = (g₀ * b' * EuclideanDomain.gcdA b c + g₀ * c' * EuclideanDomain.gcdB b c) *
                (u : F[X]) := by ring
          _ = (b * EuclideanDomain.gcdA b c + c * EuclideanDomain.gcdB b c) * (u : F[X]) := by
              rw [← hb_eq, ← hc_eq]
          _ = EuclideanDomain.gcd b c * (u : F[X]) := by rw [← hab]
          _ = g₀ := hu
          _ = g₀ * 1 := (mul_one g₀).symm
      -- Map `d ∈ Sbc P b c \ {d₀}` to `u₁ = (d - d₀) / b' ∈ Kset P b c g₀`.
      let Sdiff : Set F[X] := Sbc P b c \ {d₀}
      have hb'_dvd : ∀ d ∈ Sdiff, b' ∣ d - d₀ := by
        rintro d ⟨⟨_, a, hq, _, _⟩, _⟩
        have hmul : (a - a₀) * b = c * (d - d₀) := by
          linear_combination hq.2.2.2.2.1 - hq₀.2.2.2.2.1
        have hdvd : g₀ * b' ∣ g₀ * (c' * (d - d₀)) := by
          rw [← hb_eq, ← mul_assoc, ← hc_eq, ← hmul]
          exact dvd_mul_left b (a - a₀)
        exact hcop_bc'.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left hg₀_mon.ne_zero).mp hdvd)
      have hmaps : Set.MapsTo (fun d ↦ (d - d₀) / b') Sdiff (Kset P b c g₀) := by
        rintro d hdS
        obtain ⟨⟨hd, a, hq, hcopP, hP2⟩, hd_ne⟩ := hdS
        set u₁ := (d - d₀) / b'
        have hu_mul : d - d₀ = b' * u₁ :=
          (EuclideanDomain.mul_div_cancel' hb'_ne (hb'_dvd d ⟨⟨hd, a, hq, hcopP, hP2⟩, hd_ne⟩)).symm
        have hu₁_ne : u₁ ≠ 0 := by
          intro h0
          rw [h0, mul_zero] at hu_mul
          exact hd_ne (sub_eq_zero.mp hu_mul)
        have hu₁_deg : u₁.degree < ((du + g₀.natDegree : ℕ) : WithBot ℕ) := by
          have hdeg_d : d.degree = (d_d : WithBot ℕ) := by
            rw [Polynomial.degree_eq_natDegree hd.1.ne_zero, hd.2]
          have hdeg_d0 : d₀.degree = (d_d : WithBot ℕ) := by
            rw [Polynomial.degree_eq_natDegree hd₀.1.ne_zero, hd₀.2]
          have hdeg_sub : (d - d₀).degree < (d_d : WithBot ℕ) := by
            rw [← hdeg_d]
            exact Polynomial.degree_sub_lt_left (hdeg_d.trans hdeg_d0.symm) hd.1.ne_zero
              (by rw [hd.1.leadingCoeff, hd₀.1.leadingCoeff])
          have hsub_ne : d - d₀ ≠ 0 := sub_ne_zero.mpr hd_ne
          rw [Polynomial.degree_eq_natDegree hsub_ne, Nat.cast_lt, hu_mul,
            Polynomial.natDegree_mul hb'_ne hu₁_ne, hb'_deg] at hdeg_sub
          have hg₀_le_db : g₀.natDegree ≤ d_b := by
            rw [← hb.2]; exact Polynomial.natDegree_le_of_dvd hg₀_dvd_b hb.1.ne_zero
          rw [Polynomial.degree_eq_natDegree hu₁_ne, Nat.cast_lt]
          omega
        -- Cross-identity deduction: `P ^ 2 ∣ u₁ * Q₂ + polySqrt ((g₀ * h * u₁)')`.
        have hcross := wronskianSqrt_cross_identity hq.2.2.2.2.1
        have hcross₀ := wronskianSqrt_cross_identity hq₀.2.2.2.2.1
        have hadd : b * (wronskianSqrt d a + wronskianSqrt d₀ a₀) +
            (d - d₀) * wronskianSqrt b c =
            polySqrt (Polynomial.derivative (b * (d - d₀) * h)) := by
          have h1 : b * (wronskianSqrt d a + wronskianSqrt d₀ a₀) +
              (d - d₀) * wronskianSqrt b c =
              (b * wronskianSqrt d a + d * wronskianSqrt b c) +
              (b * wronskianSqrt d₀ a₀ + d₀ * wronskianSqrt b c) := by
            rw [CharTwo.sub_eq_add]; ring
          rw [h1, hcross, hcross₀, ← polySqrt_add, ← map_add, CharTwo.sub_eq_add]
          congr 2; ring
        have hsqrt_fac : polySqrt (Polynomial.derivative (b * (d - d₀) * h)) =
            b' * polySqrt (Polynomial.derivative (g₀ * h * u₁)) := by
          refine poly_sq_injective ?_
          rw [polySqrt_derivative_sq, mul_pow, polySqrt_derivative_sq]
          have hprod : b * (d - d₀) * h = b' ^ 2 * (g₀ * h * u₁) := by
            rw [hb_eq, hu_mul]; ring
          rw [hprod, Polynomial.derivative_mul, derivative_sq_eq_zero, zero_mul, zero_add]
        have hb'_mul : b * (wronskianSqrt d a + wronskianSqrt d₀ a₀) =
            b' * (u₁ * wronskianSqrt b c + polySqrt (Polynomial.derivative (g₀ * h * u₁))) := by
          have h2 : b * (wronskianSqrt d a + wronskianSqrt d₀ a₀) =
              (d - d₀) * wronskianSqrt b c + polySqrt (Polynomial.derivative (b * (d - d₀) * h)) := by
            calc b * (wronskianSqrt d a + wronskianSqrt d₀ a₀)
                = (b * (wronskianSqrt d a + wronskianSqrt d₀ a₀) +
                    (d - d₀) * wronskianSqrt b c) + (d - d₀) * wronskianSqrt b c := by
                  rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
              _ = polySqrt (Polynomial.derivative (b * (d - d₀) * h)) +
                    (d - d₀) * wronskianSqrt b c := by rw [hadd]
              _ = (d - d₀) * wronskianSqrt b c +
                    polySqrt (Polynomial.derivative (b * (d - d₀) * h)) := add_comm _ _
          rw [h2, hsqrt_fac, hu_mul]
          ring
        have hP2_lhs : P ^ 2 ∣ b' * (u₁ * wronskianSqrt b c +
            polySqrt (Polynomial.derivative (g₀ * h * u₁))) := by
          rw [← hb'_mul]
          exact dvd_mul_of_dvd_right (dvd_add hP2 hP2₀) b
        have hP_cop_b' : IsCoprime (P ^ 2) b' := by
          have hPb : IsCoprime P b := IsCoprime.of_mul_right_left hcopP₀
          rw [hb_eq] at hPb
          exact (IsCoprime.of_mul_right_right hPb).pow_left
        exact ⟨hu₁_ne, hu₁_deg, hP_cop_b'.dvd_of_dvd_mul_left hP2_lhs⟩
      have hinj : Set.InjOn (fun d ↦ (d - d₀) / b') Sdiff := by
        intro d₁ hd₁ d₂ hd₂ heq
        dsimp only at heq
        have h1 : d₁ - d₀ = b' * ((d₁ - d₀) / b') :=
          (EuclideanDomain.mul_div_cancel' hb'_ne (hb'_dvd d₁ hd₁)).symm
        have h2 : d₂ - d₀ = b' * ((d₂ - d₀) / b') :=
          (EuclideanDomain.mul_div_cancel' hb'_ne (hb'_dvd d₂ hd₂)).symm
        exact sub_left_inj.mp (by rw [h1, h2, heq])
      have hSfin : (Sbc P b c).Finite := (monicOfDegree_finite d_d).subset fun _ h ↦ h.1
      have hsplit : Set.ncard (Sbc P b c) ≤ 1 + Set.ncard Sdiff := by
        have hunion : Sbc P b c ⊆ {d₀} ∪ Sdiff := by
          intro d hd
          by_cases he : d = d₀
          · exact Or.inl he
          · exact Or.inr ⟨hd, he⟩
        calc Set.ncard (Sbc P b c)
            ≤ Set.ncard ({d₀} ∪ Sdiff) :=
              Set.ncard_le_ncard hunion ((Set.finite_singleton d₀).union (hSfin.subset Set.sdiff_subset))
          _ ≤ Set.ncard ({d₀} : Set F[X]) + Set.ncard Sdiff := Set.ncard_union_le _ _
          _ = 1 + Set.ncard Sdiff := by rw [Set.ncard_singleton]
      have hK_le : Set.ncard Sdiff ≤ Set.ncard (Kset P b c g₀) :=
        Set.ncard_le_ncard_of_injOn _ hmaps hinj (hKfin P b c g₀)
      have hsingle : Set.ncard (Kset P b c g₀) ≤ ∑ g ∈ Gdiv, Set.ncard (Kset P b c g) :=
        Finset.single_le_sum (f := fun g ↦ Set.ncard (Kset P b c g))
          (fun _ _ ↦ Nat.zero_le _) hg₀_mem
      omega
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.ncard_empty]
      exact Nat.zero_le _
  -- For fixed `P, b, g`, sum `Set.ncard (Kset P b c g)` over `c ∈ Cfin` by swapping with `u₁`.
  have hsum_c_K : ∀ P ∈ primesOfDegCoprime F h ℓ, ∀ s_b : ℕ, 2 * s_b ≤ d_b →
      ∀ g_b ∈ monicOfDegree F s_b, ∀ b_til ∈ monicOfDegree F (d_b - 2 * s_b),
      Squarefree b_til → IsCoprime P (g_b ^ 2 * b_til) →
      ∀ g ∈ Gdiv,
      ∑ c ∈ Cfin, Set.ncard (Kset P (g_b ^ 2 * b_til) c g) ≤
        3 * Fintype.card F ^ (shiftCap n) *
          Fintype.card F ^ ((n - d_b) + s_b - min (2 * ℓ) K₂) := by
    intro P hP s_b hs_b g_b hg_b b_til hb_til hbt_sqf hPcop g hg
    obtain ⟨hPpr, hPdeg, _⟩ := mem_primesOfDegCoprime.mp hP
    have hg_deg : g.natDegree ≤ (shiftCap n) :=
      ((mem_smallDivisors hh).mp hg).2.2
    set b : F[X] := g_b ^ 2 * b_til
    have hP_cop_gb : IsCoprime P g_b := by
      have h1 : IsCoprime P (g_b ^ 2) := IsCoprime.of_mul_right_left hPcop
      rw [pow_two] at h1
      exact IsCoprime.of_mul_right_left h1
    let Uset : Set F[X] :=
      {u₁ : F[X] | u₁ ≠ 0 ∧ u₁.degree < ((du + g.natDegree : ℕ) : WithBot ℕ)}
    have hUfin_set : Uset.Finite :=
      (finite_degree_lt (F := F) (du + g.natDegree)).subset fun _ hu ↦ hu.2
    let Ufin : Finset F[X] := hUfin_set.toFinset
    -- Swap the double sum over `(c, u₁)`.
    have hswap : ∑ c ∈ Cfin, Set.ncard (Kset P b c g) =
        ∑ u₁ ∈ Ufin, Set.ncard {c ∈ monicOfDegree F (n - d_d) |
          P ^ 2 ∣ u₁ * wronskianSqrt b c + polySqrt (Polynomial.derivative (g * h * u₁))} := by
      have h1 : ∀ c ∈ Cfin, Set.ncard (Kset P b c g) =
          ∑ u₁ ∈ Ufin, if P ^ 2 ∣ u₁ * wronskianSqrt b c +
              polySqrt (Polynomial.derivative (g * h * u₁)) then 1 else 0 := by
        intro c _
        rw [← Finset.card_filter, ← Set.ncard_coe_finset]
        congr 1
        ext u₁
        simp only [Finset.coe_filter, Set.mem_ofPred_eq, Ufin,
          Set.Finite.mem_toFinset, Uset, Kset]
        tauto
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
      rw [← Finset.card_filter, ← Set.ncard_coe_finset]
      congr 1
      ext c
      simp [Cfin]
    rw [hswap]
    -- Split `Ufin` into `U₀` (`¬ P ∣ u₁`), `U₁` (`P ∣ u₁ ∧ ¬ P ^ 2 ∣ u₁`), `U₂` (`P ^ 2 ∣ u₁`).
    let U₀ := Ufin.filter (fun u₁ ↦ ¬ P ∣ u₁)
    let U₁ := Ufin.filter (fun u₁ ↦ P ∣ u₁ ∧ ¬ P ^ 2 ∣ u₁)
    let U₂ := Ufin.filter (fun u₁ ↦ P ^ 2 ∣ u₁)
    have hpart : ∀ f : F[X] → ℕ,
        ∑ u₁ ∈ Ufin, f u₁ ≤ (∑ u₁ ∈ U₀, f u₁) + (∑ u₁ ∈ U₁, f u₁) + (∑ u₁ ∈ U₂, f u₁) := by
      intro f
      have hsub : Ufin ⊆ (U₀ ∪ U₁) ∪ U₂ := by
        intro u₁ hu₁
        simp only [U₀, U₁, U₂, Finset.mem_union, Finset.mem_filter]
        by_cases h1 : P ∣ u₁
        · by_cases h2 : P ^ 2 ∣ u₁
          · exact Or.inr ⟨hu₁, h2⟩
          · exact Or.inl (Or.inr ⟨hu₁, h1, h2⟩)
        · exact Or.inl (Or.inl ⟨hu₁, h1⟩)
      calc ∑ u₁ ∈ Ufin, f u₁
          ≤ ∑ u₁ ∈ (U₀ ∪ U₁) ∪ U₂, f u₁ := Finset.sum_le_sum_of_subset hsub
        _ ≤ (∑ u₁ ∈ U₀ ∪ U₁, f u₁) + ∑ u₁ ∈ U₂, f u₁ := sum_union_le_nat (U₀ ∪ U₁) U₂ f
        _ ≤ (∑ u₁ ∈ U₀, f u₁) + (∑ u₁ ∈ U₁, f u₁) + ∑ u₁ ∈ U₂, f u₁ :=
            Nat.add_le_add_right (sum_union_le_nat U₀ U₁ f) _
    set K₂_til : ℕ := ((n - d_d) + (d_b - 2 * s_b)) / 2
    have hK₂_til_eq : K₂_til = K₂ - s_b := by omega
    have hmin_ge : min (2 * ℓ) K₂ - s_b ≤ min (2 * ℓ) K₂_til := by omega
    -- Bound on `U₀`:
    have hU₀_le : ∑ u₁ ∈ U₀, Set.ncard {c ∈ monicOfDegree F (n - d_d) |
          P ^ 2 ∣ u₁ * wronskianSqrt b c + polySqrt (Polynomial.derivative (g * h * u₁))} ≤
        Fintype.card F ^ (shiftCap n) * Fintype.card F ^ ((n - d_b) + s_b - min (2 * ℓ) K₂) := by
      have hterm : ∀ u₁ ∈ U₀, Set.ncard {c ∈ monicOfDegree F (n - d_d) |
            P ^ 2 ∣ u₁ * wronskianSqrt b c + polySqrt (Polynomial.derivative (g * h * u₁))} ≤
          Fintype.card F ^ ((n - d_d) - min (2 * ℓ) K₂_til) := by
        intro u₁ hu₁
        have hnotP : ¬ P ∣ u₁ := (Finset.mem_filter.mp hu₁).2
        have hP_cop_u : IsCoprime P u₁ := (dvd_or_isCoprime_of_mem_primes hPpr u₁).resolve_left hnotP
        have hcop_P2 : IsCoprime (P ^ 2) (u₁ * g_b) := (hP_cop_u.mul_right hP_cop_gb).pow_left
        obtain ⟨R₀, hR₀⟩ := exists_shift_of_isCoprime_dvd (R := polySqrt (Polynomial.derivative (g * h * u₁))) hcop_P2
        have hsub : {c ∈ monicOfDegree F (n - d_d) |
              P ^ 2 ∣ u₁ * wronskianSqrt b c + polySqrt (Polynomial.derivative (g * h * u₁))} ⊆
            {c ∈ monicOfDegree F (n - d_d) | P ^ 2 ∣ wronskianSqrt b_til c - R₀} := by
          intro c ⟨hc, hdvd⟩
          refine ⟨hc, hR₀ (wronskianSqrt b_til c) ?_⟩
          have hfac : wronskianSqrt b c = g_b * wronskianSqrt b_til c := wronskian_factor_sq rfl
          rw [hfac, ← mul_assoc] at hdvd
          exact hdvd
        have hfin : ({c ∈ monicOfDegree F (n - d_d) | P ^ 2 ∣ wronskianSqrt b_til c - R₀}).Finite :=
          (monicOfDegree_finite _).subset fun _ hc ↦ hc.1
        have hbound := ncard_monic_wronskianSqrt_dvd_sub_le (F := F) hb_til hbt_sqf
          (N := n - d_d) (by omega) (hPpr.1.pow 2).ne_zero R₀
        rw [Polynomial.natDegree_pow, hPdeg, Nat.card_eq_fintype_card] at hbound
        exact (Set.ncard_le_ncard hsub hfin).trans hbound
      have hU₀_card : U₀.card ≤ Fintype.card F ^ (du + g.natDegree) := by
        have hsub : (U₀ : Set F[X]) ⊆ {p : F[X] | p.degree < ((du + g.natDegree : ℕ) : WithBot ℕ)} := by
          intro u₁ hu₁
          have h1 := (Finset.mem_filter.mp hu₁).1
          exact (hUfin_set.mem_toFinset.mp h1).2
        have h1 := Set.ncard_le_ncard hsub (finite_degree_lt (F := F) (du + g.natDegree))
        rwa [Set.ncard_coe_finset, ncard_degree_lt, Nat.card_eq_fintype_card] at h1
      calc ∑ u₁ ∈ U₀, Set.ncard {c ∈ monicOfDegree F (n - d_d) |
              P ^ 2 ∣ u₁ * wronskianSqrt b c + polySqrt (Polynomial.derivative (g * h * u₁))}
          ≤ ∑ _u₁ ∈ U₀, Fintype.card F ^ ((n - d_d) - min (2 * ℓ) K₂_til) := Finset.sum_le_sum hterm
        _ = U₀.card * Fintype.card F ^ ((n - d_d) - min (2 * ℓ) K₂_til) := by simp
        _ ≤ Fintype.card F ^ (du + g.natDegree) *
              Fintype.card F ^ ((n - d_d) - min (2 * ℓ) K₂_til) := Nat.mul_le_mul_right _ hU₀_card
        _ = Fintype.card F ^ (du + g.natDegree + ((n - d_d) - min (2 * ℓ) K₂_til)) :=
            (pow_add _ _ _).symm
        _ ≤ Fintype.card F ^ ((shiftCap n) + ((n - d_b) + s_b - min (2 * ℓ) K₂)) :=
            Nat.pow_le_pow_right Fintype.card_pos (by omega)
        _ = Fintype.card F ^ (shiftCap n) *
              Fintype.card F ^ ((n - d_b) + s_b - min (2 * ℓ) K₂) := pow_add _ _ _
    -- Bound on `U₁`:
    have hU₁_le : ∑ u₁ ∈ U₁, Set.ncard {c ∈ monicOfDegree F (n - d_d) |
          P ^ 2 ∣ u₁ * wronskianSqrt b c + polySqrt (Polynomial.derivative (g * h * u₁))} ≤
        Fintype.card F ^ (shiftCap n) * Fintype.card F ^ ((n - d_b) + s_b - min (2 * ℓ) K₂) := by
      by_cases hl_gt : du + g.natDegree ≤ ℓ
      · have hU₁_emp : U₁ = ∅ := by
          ext u₁
          simp only [U₁, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro hu₁ hPd _
          have hu_mem := hUfin_set.mem_toFinset.mp hu₁
          have hle := Polynomial.natDegree_le_of_dvd hPd hu_mem.1
          have hlt : u₁.natDegree < du + g.natDegree := by
            have := hu_mem.2
            rwa [Polynomial.degree_eq_natDegree hu_mem.1, Nat.cast_lt] at this
          omega
        rw [hU₁_emp, Finset.sum_empty]
        exact Nat.zero_le _
      · push Not at hl_gt
        have hterm : ∀ u₁ ∈ U₁, Set.ncard {c ∈ monicOfDegree F (n - d_d) |
              P ^ 2 ∣ u₁ * wronskianSqrt b c + polySqrt (Polynomial.derivative (g * h * u₁))} ≤
            Fintype.card F ^ ((n - d_d) - min ℓ K₂_til) := by
          intro u₁ hu₁
          obtain ⟨hPd, hP2_not⟩ := (Finset.mem_filter.mp hu₁).2
          obtain ⟨u₂, rfl⟩ := hPd
          have hnotP_u2 : ¬ P ∣ u₂ := fun h2 ↦ hP2_not (by rw [pow_two]; exact mul_dvd_mul_left P h2)
          have hcop_P : IsCoprime P (u₂ * g_b) :=
            ((dvd_or_isCoprime_of_mem_primes hPpr u₂).resolve_left hnotP_u2).mul_right hP_cop_gb
          by_cases hPR : P ∣ polySqrt (Polynomial.derivative (g * h * (P * u₂)))
          · obtain ⟨R', hR'⟩ := hPR
            obtain ⟨R₀, hR₀⟩ := exists_shift_of_isCoprime_dvd (R := R') hcop_P
            have hsub : {c ∈ monicOfDegree F (n - d_d) |
                  P ^ 2 ∣ P * u₂ * wronskianSqrt b c +
                    polySqrt (Polynomial.derivative (g * h * (P * u₂)))} ⊆
                {c ∈ monicOfDegree F (n - d_d) | P ∣ wronskianSqrt b_til c - R₀} := by
              intro c ⟨hc, hdvd⟩
              refine ⟨hc, hR₀ (wronskianSqrt b_til c) ?_⟩
              have hfac : wronskianSqrt b c = g_b * wronskianSqrt b_til c := wronskian_factor_sq rfl
              rw [hfac, hR', pow_two] at hdvd
              have hrew : P * u₂ * (g_b * wronskianSqrt b_til c) + P * R' =
                  P * (u₂ * g_b * wronskianSqrt b_til c + R') := by ring
              rw [hrew] at hdvd
              exact (mul_dvd_mul_iff_left hPpr.1.ne_zero).mp hdvd
            have hfin : ({c ∈ monicOfDegree F (n - d_d) | P ∣ wronskianSqrt b_til c - R₀}).Finite :=
              (monicOfDegree_finite _).subset fun _ hc ↦ hc.1
            have hbound := ncard_monic_wronskianSqrt_dvd_sub_le (F := F) hb_til hbt_sqf
              (N := n - d_d) (by omega) hPpr.1.ne_zero R₀
            rw [hPdeg, Nat.card_eq_fintype_card] at hbound
            exact (Set.ncard_le_ncard hsub hfin).trans hbound
          · have hempty : {c ∈ monicOfDegree F (n - d_d) |
                P ^ 2 ∣ P * u₂ * wronskianSqrt b c +
                  polySqrt (Polynomial.derivative (g * h * (P * u₂)))} = ∅ := by
              ext c
              simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
              intro _ hdvd
              have hP_sum : P ∣ P * u₂ * wronskianSqrt b c +
                  polySqrt (Polynomial.derivative (g * h * (P * u₂))) :=
                (dvd_pow_self P (by decide : 2 ≠ 0)).trans hdvd
              have hP_left : P ∣ P * u₂ * wronskianSqrt b c := by
                rw [mul_assoc]; exact dvd_mul_right P _
              exact hPR ((dvd_add_right hP_left).mp hP_sum)
            rw [hempty, Set.ncard_empty]
            exact Nat.zero_le _
        have hU₁_card : U₁.card ≤ Fintype.card F ^ (du + g.natDegree - ℓ) := by
          have hsub : (U₁ : Set F[X]) ⊆
              {p : F[X] | p.degree < ((du + g.natDegree : ℕ) : WithBot ℕ) ∧ P ∣ p} := by
            intro u₁ hu₁
            have h1 := Finset.mem_filter.mp hu₁
            exact ⟨(hUfin_set.mem_toFinset.mp h1.1).2, h1.2.1⟩
          have hfin : ({p : F[X] | p.degree < ((du + g.natDegree : ℕ) : WithBot ℕ) ∧ P ∣ p}).Finite :=
            (finite_degree_lt (F := F) (du + g.natDegree)).subset fun _ h ↦ h.1
          have h1 := Set.ncard_le_ncard hsub hfin
          rwa [Set.ncard_coe_finset, ncard_degreeLT_dvd hPpr.1.ne_zero, hPdeg,
            Nat.card_eq_fintype_card] at h1
        calc ∑ u₁ ∈ U₁, Set.ncard {c ∈ monicOfDegree F (n - d_d) |
                P ^ 2 ∣ u₁ * wronskianSqrt b c + polySqrt (Polynomial.derivative (g * h * u₁))}
            ≤ ∑ _u₁ ∈ U₁, Fintype.card F ^ ((n - d_d) - min ℓ K₂_til) := Finset.sum_le_sum hterm
          _ = U₁.card * Fintype.card F ^ ((n - d_d) - min ℓ K₂_til) := by simp
          _ ≤ Fintype.card F ^ (du + g.natDegree - ℓ) *
                Fintype.card F ^ ((n - d_d) - min ℓ K₂_til) := Nat.mul_le_mul_right _ hU₁_card
          _ = Fintype.card F ^ ((du + g.natDegree - ℓ) + ((n - d_d) - min ℓ K₂_til)) :=
              (pow_add _ _ _).symm
          _ ≤ Fintype.card F ^ ((shiftCap n) + ((n - d_b) + s_b - min (2 * ℓ) K₂)) :=
              Nat.pow_le_pow_right Fintype.card_pos (by omega)
          _ = Fintype.card F ^ (shiftCap n) *
                Fintype.card F ^ ((n - d_b) + s_b - min (2 * ℓ) K₂) := pow_add _ _ _
    -- Bound on `U₂`:
    have hU₂_le : ∑ u₁ ∈ U₂, Set.ncard {c ∈ monicOfDegree F (n - d_d) |
          P ^ 2 ∣ u₁ * wronskianSqrt b c + polySqrt (Polynomial.derivative (g * h * u₁))} ≤
        Fintype.card F ^ (shiftCap n) * Fintype.card F ^ ((n - d_b) + s_b - min (2 * ℓ) K₂) := by
      by_cases h2l_gt : du + g.natDegree ≤ 2 * ℓ
      · have hU₂_emp : U₂ = ∅ := by
          ext u₁
          simp only [U₂, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro hu₁ hP2d
          have hu_mem := hUfin_set.mem_toFinset.mp hu₁
          have hle := Polynomial.natDegree_le_of_dvd hP2d hu_mem.1
          rw [Polynomial.natDegree_pow, hPdeg] at hle
          have hlt : u₁.natDegree < du + g.natDegree := by
            have := hu_mem.2
            rwa [Polynomial.degree_eq_natDegree hu_mem.1, Nat.cast_lt] at this
          omega
        rw [hU₂_emp, Finset.sum_empty]
        exact Nat.zero_le _
      · push Not at h2l_gt
        have hU₂_card : U₂.card ≤ Fintype.card F ^ (du + g.natDegree - 2 * ℓ) := by
          have hsub : (U₂ : Set F[X]) ⊆
              {p : F[X] | p.degree < ((du + g.natDegree : ℕ) : WithBot ℕ) ∧ P ^ 2 ∣ p} := by
            intro u₁ hu₁
            have h1 := Finset.mem_filter.mp hu₁
            exact ⟨(hUfin_set.mem_toFinset.mp h1.1).2, h1.2⟩
          have hfin : ({p : F[X] | p.degree < ((du + g.natDegree : ℕ) : WithBot ℕ) ∧ P ^ 2 ∣ p}).Finite :=
            (finite_degree_lt (F := F) (du + g.natDegree)).subset fun _ h ↦ h.1
          have h1 := Set.ncard_le_ncard hsub hfin
          rwa [Set.ncard_coe_finset, ncard_degreeLT_dvd (hPpr.1.pow 2).ne_zero,
            Polynomial.natDegree_pow, hPdeg, Nat.card_eq_fintype_card] at h1
        have hterm : ∀ u₁ ∈ U₂, Set.ncard {c ∈ monicOfDegree F (n - d_d) |
              P ^ 2 ∣ u₁ * wronskianSqrt b c + polySqrt (Polynomial.derivative (g * h * u₁))} ≤
            Fintype.card F ^ (n - d_d) := by
          intro u₁ _
          have hsub : {c ∈ monicOfDegree F (n - d_d) |
              P ^ 2 ∣ u₁ * wronskianSqrt b c + polySqrt (Polynomial.derivative (g * h * u₁))} ⊆
              monicOfDegree F (n - d_d) := fun _ hc ↦ hc.1
          exact (Set.ncard_le_ncard hsub (monicOfDegree_finite _)).trans
            (le_of_eq (by rw [ncard_monicOfDegree, Nat.card_eq_fintype_card]))
        calc ∑ u₁ ∈ U₂, Set.ncard {c ∈ monicOfDegree F (n - d_d) |
                P ^ 2 ∣ u₁ * wronskianSqrt b c + polySqrt (Polynomial.derivative (g * h * u₁))}
            ≤ ∑ _u₁ ∈ U₂, Fintype.card F ^ (n - d_d) := Finset.sum_le_sum hterm
          _ = U₂.card * Fintype.card F ^ (n - d_d) := by simp
          _ ≤ Fintype.card F ^ (du + g.natDegree - 2 * ℓ) * Fintype.card F ^ (n - d_d) :=
              Nat.mul_le_mul_right _ hU₂_card
          _ = Fintype.card F ^ ((du + g.natDegree - 2 * ℓ) + (n - d_d)) := (pow_add _ _ _).symm
          _ ≤ Fintype.card F ^ ((shiftCap n) + ((n - d_b) + s_b - min (2 * ℓ) K₂)) :=
              Nat.pow_le_pow_right Fintype.card_pos (by omega)
          _ = Fintype.card F ^ (shiftCap n) *
                Fintype.card F ^ ((n - d_b) + s_b - min (2 * ℓ) K₂) := pow_add _ _ _
    have htot := hpart (fun u₁ ↦ Set.ncard {c ∈ monicOfDegree F (n - d_d) |
      P ^ 2 ∣ u₁ * wronskianSqrt b c + polySqrt (Polynomial.derivative (g * h * u₁))})
    have h3mul :
        Fintype.card F ^ (shiftCap n) * Fintype.card F ^ ((n - d_b) + s_b - min (2 * ℓ) K₂) +
        Fintype.card F ^ (shiftCap n) * Fintype.card F ^ ((n - d_b) + s_b - min (2 * ℓ) K₂) +
        Fintype.card F ^ (shiftCap n) * Fintype.card F ^ ((n - d_b) + s_b - min (2 * ℓ) K₂) =
        3 * Fintype.card F ^ (shiftCap n) * Fintype.card F ^ ((n - d_b) + s_b - min (2 * ℓ) K₂) := by
      ring
    omega
  -- Now bound `smallN_P2_coprime P` for each `P ∈ primesOfDegCoprime F h ℓ`.
  have hperP : ∀ P ∈ primesOfDegCoprime F h ℓ,
      smallN_P2_coprime (F := F) h n d_b d_d P ≤
        Fintype.card F ^ (n - du) +
        3 * Fintype.card F ^ (shiftCap n + 1) * (d_b + 1) * Fintype.card F ^ (shiftCap n) *
          Fintype.card F ^ (n - min (2 * ℓ) K₂) := by
    intro P hP
    let S := {x ∈ smallQuads F h n d_b d_d |
      IsCoprime P (x.2.1 * x.2.2.2) ∧ P ^ 2 ∣ wronskianSqrt x.2.2.2 x.1}
    let Bfin : Finset F[X] := (monicOfDegree_finite (F := F) d_b).toFinset
    let BC : Finset (F[X] × F[X]) := Bfin ×ˢ Cfin
    let fib : F[X] × F[X] → Set (F[X] × F[X] × F[X] × F[X]) := fun bc ↦
      {x ∈ S | x.2.1 = bc.1 ∧ x.2.2.1 = bc.2}
    have hcov : S ⊆ ⋃ bc ∈ (BC : Set _), fib bc := by
      rintro ⟨a, b, c, d⟩ hx
      refine Set.mem_iUnion₂.mpr ⟨(b, c), ?_, hx, rfl, rfl⟩
      exact Finset.mem_product.mpr
        ⟨(monicOfDegree_finite d_b).mem_toFinset.mpr hx.1.2.1,
         (monicOfDegree_finite (n - d_d)).mem_toFinset.mpr hx.1.2.2.1⟩
    have hff : ∀ bc ∈ BC, (fib bc).Finite :=
      fun _ _ ↦ (smallQuads_finite h n d_b d_d).subset fun _ hx ↦ hx.1.1
    have hUfin : (⋃ bc ∈ (BC : Set _), fib bc).Finite := BC.finite_toSet.biUnion hff
    have hfib_le : ∀ bc ∈ BC, Set.ncard (fib bc) ≤ Set.ncard (Sbc P bc.1 bc.2) := by
      rintro ⟨b, c⟩ hbc
      have hSbc_fin : (Sbc P b c).Finite := (monicOfDegree_finite d_d).subset fun _ h ↦ h.1
      have hmaps : Set.MapsTo (fun x : F[X] × F[X] × F[X] × F[X] ↦ x.2.2.2)
          (fib (b, c)) (Sbc P b c) := by
        rintro ⟨a, b', c', d⟩ ⟨⟨hq, hcopP, hP2⟩, rfl, rfl⟩
        exact ⟨hq.2.2.2.1, a, hq, hcopP, hP2⟩
      have hinj : Set.InjOn (fun x : F[X] × F[X] × F[X] × F[X] ↦ x.2.2.2) (fib (b, c)) := by
        rintro ⟨a₁, b₁, c₁, d₁⟩ ⟨⟨hq₁, _, _⟩, hb₁, hc₁⟩ ⟨a₂, b₂, c₂, d₂⟩ ⟨⟨hq₂, _, _⟩, hb₂, hc₂⟩ hd_eq
        dsimp only at hd_eq hb₁ hc₁ hb₂ hc₂
        have hbe : b₁ = b₂ := hb₁.trans hb₂.symm
        have hce : c₁ = c₂ := hc₁.trans hc₂.symm
        subst hbe; subst hce; subst hd_eq
        have hae : a₁ = a₂ := mul_right_cancel₀ hq₁.2.1.1.ne_zero (by
          have e1 := hq₁.2.2.2.2.1
          have e2 := hq₂.2.2.2.2.1
          linear_combination e1 - e2)
        subst hae; rfl
      exact Set.ncard_le_ncard_of_injOn _ hmaps hinj hSbc_fin
    -- First sum over `c ∈ Cfin`, then bound the `Kset` sum over `b` by stratifying `b = g_b^2 * b_til`.
    have hstep1 : Set.ncard S ≤
        ∑ b ∈ Bfin, ∑ c ∈ Cfin, Set.ncard (Sbc P b c) := by
      calc Set.ncard S
          ≤ Set.ncard (⋃ bc ∈ (BC : Set _), fib bc) := Set.ncard_le_ncard hcov hUfin
        _ ≤ ∑ bc ∈ BC, Set.ncard (fib bc) := ncard_biUnion_finset_le' BC fib hff
        _ ≤ ∑ bc ∈ BC, Set.ncard (Sbc P bc.1 bc.2) := Finset.sum_le_sum hfib_le
        _ = ∑ b ∈ Bfin, ∑ c ∈ Cfin, Set.ncard (Sbc P b c) := Finset.sum_product ..
    -- Split each `b ∈ Bfin`: if `¬ IsCoprime P b`, `Sbc P b c = ∅`; else apply `hSbc_le`.
    have hstep2 : ∑ b ∈ Bfin, ∑ c ∈ Cfin, Set.ncard (Sbc P b c) ≤
        Fintype.card F ^ (n - du) +
        ∑ b ∈ Bfin.filter (fun b ↦ IsCoprime P b),
          ∑ g ∈ Gdiv, ∑ c ∈ Cfin, Set.ncard (Kset P b c g) := by
      have hB_card : Bfin.card = Fintype.card F ^ d_b := by
        rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_monicOfDegree,
          Nat.card_eq_fintype_card]
      have hC_card : Cfin.card = Fintype.card F ^ (n - d_d) := by
        rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_monicOfDegree,
          Nat.card_eq_fintype_card]
      have hterm_b : ∀ b ∈ Bfin, ∑ c ∈ Cfin, Set.ncard (Sbc P b c) ≤
          Cfin.card + if IsCoprime P b then
            ∑ g ∈ Gdiv, ∑ c ∈ Cfin, Set.ncard (Kset P b c g) else 0 := by
        intro b hb_mem
        have hb : b ∈ monicOfDegree F d_b := (monicOfDegree_finite d_b).mem_toFinset.mp hb_mem
        by_cases hPb : IsCoprime P b
        · simp only [hPb, ↓reduceIte]
          calc ∑ c ∈ Cfin, Set.ncard (Sbc P b c)
              ≤ ∑ c ∈ Cfin, (1 + ∑ g ∈ Gdiv, Set.ncard (Kset P b c g)) :=
                Finset.sum_le_sum fun c hc ↦
                  hSbc_le P hP b hb c ((monicOfDegree_finite (n - d_d)).mem_toFinset.mp hc)
            _ = Cfin.card + ∑ c ∈ Cfin, ∑ g ∈ Gdiv, Set.ncard (Kset P b c g) := by
                rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
            _ = Cfin.card + ∑ g ∈ Gdiv, ∑ c ∈ Cfin, Set.ncard (Kset P b c g) := by
                rw [Finset.sum_comm]
        · have hzero : ∀ c ∈ Cfin, Set.ncard (Sbc P b c) = 0 := by
            intro c _
            have hempty : Sbc P b c = ∅ := by
              ext d
              simp only [Sbc, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
              rintro _ ⟨_, _, hcopP, _⟩
              exact hPb (IsCoprime.of_mul_right_left hcopP)
            rw [hempty, Set.ncard_empty]
          rw [Finset.sum_eq_zero hzero]
          exact Nat.zero_le _
      calc ∑ b ∈ Bfin, ∑ c ∈ Cfin, Set.ncard (Sbc P b c)
          ≤ ∑ b ∈ Bfin, (Cfin.card + if IsCoprime P b then
              ∑ g ∈ Gdiv, ∑ c ∈ Cfin, Set.ncard (Kset P b c g) else 0) :=
            Finset.sum_le_sum hterm_b
        _ = Bfin.card * Cfin.card +
              ∑ b ∈ Bfin.filter (fun b ↦ IsCoprime P b),
                ∑ g ∈ Gdiv, ∑ c ∈ Cfin, Set.ncard (Kset P b c g) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.sum_filter]
        _ = Fintype.card F ^ (n - du) +
              ∑ b ∈ Bfin.filter (fun b ↦ IsCoprime P b),
                ∑ g ∈ Gdiv, ∑ c ∈ Cfin, Set.ncard (Kset P b c g) := by
            rw [hB_card, hC_card, ← pow_add, show d_b + (n - d_d) = n - du by omega]
    -- Bound the second sum by stratifying `b = g_b ^ 2 * b_til` over `s_b ∈ range (d_b / 2 + 1)`.
    let fB : F[X] → ℕ := fun b ↦ ∑ g ∈ Gdiv, ∑ c ∈ Cfin, Set.ncard (Kset P b c g)
    let Strat : ℕ → Finset F[X] := fun s_b ↦
      ((monicOfDegree_finite (F := F) s_b).toFinset ×ˢ
        (monicOfDegree_finite (F := F) (d_b - 2 * s_b)).toFinset).filter
        (fun p ↦ Squarefree p.2 ∧ IsCoprime P (p.1 ^ 2 * p.2))
        |>.image (fun p ↦ p.1 ^ 2 * p.2)
    have hcovB : Bfin.filter (fun b ↦ IsCoprime P b) ⊆
        (Finset.range (d_b / 2 + 1)).biUnion Strat := by
      intro b hb_mem
      have hb_m : b ∈ monicOfDegree F d_b :=
        (monicOfDegree_finite d_b).mem_toFinset.mp (Finset.mem_filter.mp hb_mem).1
      have hPb : IsCoprime P b := (Finset.mem_filter.mp hb_mem).2
      obtain ⟨g_b, b_til, hgb_m, hbt_m, hbt_sqf, hb_eq, _, hdeg_sum, _⟩ :=
        exists_sq_mul_squarefree hb_m.1
      rw [hb_m.2] at hdeg_sum
      refine Finset.mem_biUnion.mpr ⟨g_b.natDegree, Finset.mem_range.mpr (by omega), ?_⟩
      refine Finset.mem_image.mpr ⟨(g_b, b_til), Finset.mem_filter.mpr ⟨?_, hbt_sqf, hb_eq ▸ hPb⟩,
        hb_eq.symm⟩
      have hbt_deg : b_til.natDegree = d_b - 2 * g_b.natDegree := by omega
      exact Finset.mem_product.mpr
        ⟨(monicOfDegree_finite g_b.natDegree).mem_toFinset.mpr ⟨hgb_m, rfl⟩,
         (monicOfDegree_finite (d_b - 2 * g_b.natDegree)).mem_toFinset.mpr ⟨hbt_m, hbt_deg⟩⟩
    have hsumB_le : ∑ b ∈ Bfin.filter (fun b ↦ IsCoprime P b), fB b ≤
        3 * Fintype.card F ^ (shiftCap n + 1) * (d_b + 1) * Fintype.card F ^ (shiftCap n) *
          Fintype.card F ^ (n - min (2 * ℓ) K₂) := by
      calc ∑ b ∈ Bfin.filter (fun b ↦ IsCoprime P b), fB b
          ≤ ∑ b ∈ (Finset.range (d_b / 2 + 1)).biUnion Strat, fB b :=
            Finset.sum_le_sum_of_subset hcovB
        _ ≤ ∑ s_b ∈ Finset.range (d_b / 2 + 1), ∑ b ∈ Strat s_b, fB b := sum_biUnion_le_nat ..
        _ ≤ ∑ _s_b ∈ Finset.range (d_b / 2 + 1),
              3 * Fintype.card F ^ (shiftCap n + 1) * Fintype.card F ^ (shiftCap n) *
                Fintype.card F ^ (n - min (2 * ℓ) K₂) := by
            refine Finset.sum_le_sum fun s_b hs_b ↦ ?_
            have hs_le : 2 * s_b ≤ d_b := by rw [Finset.mem_range] at hs_b; omega
            let Pfin := ((monicOfDegree_finite (F := F) s_b).toFinset ×ˢ
              (monicOfDegree_finite (F := F) (d_b - 2 * s_b)).toFinset).filter
              (fun p ↦ Squarefree p.2 ∧ IsCoprime P (p.1 ^ 2 * p.2))
            have hPfin_card : Pfin.card ≤ Fintype.card F ^ (d_b - s_b) := by
              have h1 : Pfin.card ≤ ((monicOfDegree_finite (F := F) s_b).toFinset ×ˢ
                  (monicOfDegree_finite (F := F) (d_b - 2 * s_b)).toFinset).card :=
                Finset.card_filter_le ..
              rw [Finset.card_product] at h1
              have hA : (monicOfDegree_finite (F := F) s_b).toFinset.card =
                  Fintype.card F ^ s_b := by
                rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_monicOfDegree,
                  Nat.card_eq_fintype_card]
              have hB : (monicOfDegree_finite (F := F) (d_b - 2 * s_b)).toFinset.card =
                  Fintype.card F ^ (d_b - 2 * s_b) := by
                rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_monicOfDegree,
                  Nat.card_eq_fintype_card]
              rw [hA, hB, ← pow_add, show s_b + (d_b - 2 * s_b) = d_b - s_b by omega] at h1
              exact h1
            have hStrat_term : ∀ b ∈ Strat s_b,
                fB b ≤ Fintype.card F ^ (shiftCap n + 1) * (3 * Fintype.card F ^ (shiftCap n) *
                  Fintype.card F ^ ((n - d_b) + s_b - min (2 * ℓ) K₂)) := by
              intro b hb_s
              obtain ⟨⟨g_b, b_til⟩, hmem, rfl⟩ := Finset.mem_image.mp hb_s
              obtain ⟨hprod, hsqf, hcopP⟩ := Finset.mem_filter.mp hmem
              have hgb : g_b ∈ monicOfDegree F s_b :=
                (monicOfDegree_finite s_b).mem_toFinset.mp (Finset.mem_product.mp hprod).1
              have hbt : b_til ∈ monicOfDegree F (d_b - 2 * s_b) :=
                (monicOfDegree_finite (d_b - 2 * s_b)).mem_toFinset.mp (Finset.mem_product.mp hprod).2
              calc fB (g_b ^ 2 * b_til)
                  ≤ ∑ _g ∈ Gdiv, 3 * Fintype.card F ^ (shiftCap n) *
                      Fintype.card F ^ ((n - d_b) + s_b - min (2 * ℓ) K₂) :=
                    Finset.sum_le_sum fun g hg ↦
                      hsum_c_K P hP s_b hs_le g_b hgb b_til hbt hsqf hcopP g hg
                _ = Gdiv.card * (3 * Fintype.card F ^ (shiftCap n) *
                      Fintype.card F ^ ((n - d_b) + s_b - min (2 * ℓ) K₂)) := by simp
                _ ≤ Fintype.card F ^ (shiftCap n + 1) * (3 * Fintype.card F ^ (shiftCap n) *
                      Fintype.card F ^ ((n - d_b) + s_b - min (2 * ℓ) K₂)) :=
                    Nat.mul_le_mul_right _ (card_smallDivisors_le h n)
            have hStrat_card : (Strat s_b).card ≤ Fintype.card F ^ (d_b - s_b) :=
              Finset.card_image_le.trans hPfin_card
            calc ∑ b ∈ Strat s_b, fB b
                ≤ (Strat s_b).card * (Fintype.card F ^ (shiftCap n + 1) * (3 * Fintype.card F ^ (shiftCap n) *
                    Fintype.card F ^ ((n - d_b) + s_b - min (2 * ℓ) K₂))) := by
                  calc ∑ b ∈ Strat s_b, fB b
                      ≤ ∑ _b ∈ Strat s_b, Fintype.card F ^ (shiftCap n + 1) * (3 * Fintype.card F ^ (shiftCap n) *
                          Fintype.card F ^ ((n - d_b) + s_b - min (2 * ℓ) K₂)) :=
                        Finset.sum_le_sum hStrat_term
                    _ = _ := by simp
              _ ≤ Fintype.card F ^ (d_b - s_b) * (Fintype.card F ^ (shiftCap n + 1) * (3 * Fintype.card F ^ (shiftCap n) *
                    Fintype.card F ^ ((n - d_b) + s_b - min (2 * ℓ) K₂))) :=
                  Nat.mul_le_mul_right _ hStrat_card
              _ = 3 * Fintype.card F ^ (shiftCap n + 1) * Fintype.card F ^ (shiftCap n) *
                    (Fintype.card F ^ (d_b - s_b) *
                      Fintype.card F ^ ((n - d_b) + s_b - min (2 * ℓ) K₂)) := by ring
              _ = 3 * Fintype.card F ^ (shiftCap n + 1) * Fintype.card F ^ (shiftCap n) *
                    Fintype.card F ^ (n - min (2 * ℓ) K₂) := by
                  rw [← pow_add, show (d_b - s_b) + ((n - d_b) + s_b - min (2 * ℓ) K₂) =
                    n - min (2 * ℓ) K₂ by omega]
        _ = (d_b / 2 + 1) * (3 * Fintype.card F ^ (shiftCap n + 1) * Fintype.card F ^ (shiftCap n) *
              Fintype.card F ^ (n - min (2 * ℓ) K₂)) := by simp
        _ ≤ (d_b + 1) * (3 * Fintype.card F ^ (shiftCap n + 1) * Fintype.card F ^ (shiftCap n) *
              Fintype.card F ^ (n - min (2 * ℓ) K₂)) :=
            Nat.mul_le_mul_right _ (by omega)
        _ = 3 * Fintype.card F ^ (shiftCap n + 1) * (d_b + 1) * Fintype.card F ^ (shiftCap n) *
              Fintype.card F ^ (n - min (2 * ℓ) K₂) := by ring
    exact (hstep1.trans hstep2).trans (Nat.add_le_add_left hsumB_le _)
  -- Sum over `P ∈ primesOfDegCoprime F h ℓ`.
  have hnat : ∑ P ∈ primesOfDegCoprime F h ℓ, smallN_P2_coprime (F := F) h n d_b d_d P ≤
      Fintype.card F ^ (n + ℓ - du) +
      3 * Fintype.card F ^ (shiftCap n + 1) * (d_b + 1) * Fintype.card F ^ (shiftCap n) *
        Fintype.card F ^ (n + ℓ - min (2 * ℓ) K₂) := by
    calc ∑ P ∈ primesOfDegCoprime F h ℓ, smallN_P2_coprime (F := F) h n d_b d_d P
        ≤ ∑ _P ∈ primesOfDegCoprime F h ℓ,
            (Fintype.card F ^ (n - du) +
              3 * Fintype.card F ^ (shiftCap n + 1) * (d_b + 1) * Fintype.card F ^ (shiftCap n) *
                Fintype.card F ^ (n - min (2 * ℓ) K₂)) := Finset.sum_le_sum hperP
      _ = (primesOfDegCoprime F h ℓ).card *
            (Fintype.card F ^ (n - du) +
              3 * Fintype.card F ^ (shiftCap n + 1) * (d_b + 1) * Fintype.card F ^ (shiftCap n) *
                Fintype.card F ^ (n - min (2 * ℓ) K₂)) := by simp
      _ ≤ Fintype.card F ^ ℓ *
            (Fintype.card F ^ (n - du) +
              3 * Fintype.card F ^ (shiftCap n + 1) * (d_b + 1) * Fintype.card F ^ (shiftCap n) *
                Fintype.card F ^ (n - min (2 * ℓ) K₂)) :=
          Nat.mul_le_mul_right _ (card_primesOfDegCoprime_le h ℓ)
      _ = Fintype.card F ^ (ℓ + (n - du)) +
            3 * Fintype.card F ^ (shiftCap n + 1) * (d_b + 1) * Fintype.card F ^ (shiftCap n) *
              Fintype.card F ^ (ℓ + (n - min (2 * ℓ) K₂)) := by
          rw [mul_add, ← pow_add]
          congr 1
          calc Fintype.card F ^ ℓ * (3 * Fintype.card F ^ (shiftCap n + 1) * (d_b + 1) *
                Fintype.card F ^ (shiftCap n) * Fintype.card F ^ (n - min (2 * ℓ) K₂))
              = 3 * Fintype.card F ^ (shiftCap n + 1) * (d_b + 1) * Fintype.card F ^ (shiftCap n) *
                  (Fintype.card F ^ ℓ * Fintype.card F ^ (n - min (2 * ℓ) K₂)) := by ring
            _ = _ := by rw [← pow_add]
      _ = Fintype.card F ^ (n + ℓ - du) +
            3 * Fintype.card F ^ (shiftCap n + 1) * (d_b + 1) * Fintype.card F ^ (shiftCap n) *
              Fintype.card F ^ (n + ℓ - min (2 * ℓ) K₂) := by
          rw [show ℓ + (n - du) = n + ℓ - du by omega,
            show ℓ + (n - min (2 * ℓ) K₂) = n + ℓ - min (2 * ℓ) K₂ by omega]
  rw [Real.rpow_natCast, Real.rpow_natCast]
  unfold smallSumN_P2
  exact_mod_cast hnat

end BoundIIStar

end ChowlaAndTwinPrimeOverFqT
end
