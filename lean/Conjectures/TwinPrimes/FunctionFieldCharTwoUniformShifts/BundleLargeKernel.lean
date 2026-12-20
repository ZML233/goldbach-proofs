import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleLargeCapped

/- LargeKernel -/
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

/-- Elementary `ℕ` trade-off inequality powering Bound VI across arbitrary degree deficits of `Q₂`:
for `2 ≤ q` and `M ≤ k₂ ≤ K₂`,
`q ^ max M ℓ * 2 ^ (min ℓ M + (D_rem - k₂)) ≤ q ^ max K₂ ℓ * 2 ^ (min ℓ K₂ + (D_rem - K₂))`. -/
lemma boundVI_tradeoff_nat {q M k₂ K₂ ℓ D_rem : ℕ}
    (hq : 2 ≤ q) (hMk : M ≤ k₂) (hkK : k₂ ≤ K₂) :
    q ^ max M ℓ * 2 ^ (min ℓ M + (D_rem - k₂)) ≤
      q ^ max K₂ ℓ * 2 ^ (min ℓ K₂ + (D_rem - K₂)) := by
  have hMK : M ≤ K₂ := hMk.trans hkK
  have hmax : max M ℓ ≤ max K₂ ℓ := max_le_max_right ℓ hMK
  set Δ : ℕ := max K₂ ℓ - max M ℓ
  have hΔ_add : max M ℓ + Δ = max K₂ ℓ := Nat.add_sub_cancel' hmax
  have h2_exp : min ℓ M + (D_rem - k₂) ≤ Δ + (min ℓ K₂ + (D_rem - K₂)) := by
    have h1 : max K₂ ℓ + min ℓ K₂ = K₂ + ℓ := by omega
    have h2 : max M ℓ + min ℓ M = M + ℓ := by omega
    omega
  calc q ^ max M ℓ * 2 ^ (min ℓ M + (D_rem - k₂))
      ≤ q ^ max M ℓ * 2 ^ (Δ + (min ℓ K₂ + (D_rem - K₂))) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 1 ≤ 2) h2_exp)
    _ = q ^ max M ℓ * 2 ^ Δ * 2 ^ (min ℓ K₂ + (D_rem - K₂)) := by
        rw [pow_add, mul_assoc]
    _ ≤ q ^ max M ℓ * q ^ Δ * 2 ^ (min ℓ K₂ + (D_rem - K₂)) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq Δ))
    _ = q ^ max K₂ ℓ * 2 ^ (min ℓ K₂ + (D_rem - K₂)) := by
        rw [← pow_add, hΔ_add]

/-- For fixed `(b, d, Q₁)` with `b ∈ M_{d_b}`, `d ∈ M_{d_d}`, `IsCoprime b d`, the number of
pairs `(a, c)` with `(a, b, c, d) ∈ smallQuads F h n d_b d_d` and `wronskianSqrt d a = Q₁` is
at most `|F| ^ ((n - d_b - d_d + 1) / 2)`. -/
lemma boundVI_fixed_bdQ1_ac_le {h : F[X]} {n d_b d_d : ℕ}
    {b d Q₁ : F[X]} (hd : d ∈ monicOfDegree F d_d) (hcop : IsCoprime b d) :
    Set.ncard {ac : F[X] × F[X] |
        (ac.1, b, ac.2, d) ∈ smallQuads F h n d_b d_d ∧ wronskianSqrt d ac.1 = Q₁} ≤
      Fintype.card F ^ ((n - d_b - d_d + 1) / 2) := by
  set m : ℕ := n - d_b - d_d
  set S : Set (F[X] × F[X]) :=
    {ac | (ac.1, b, ac.2, d) ∈ smallQuads F h n d_b d_d ∧ wronskianSqrt d ac.1 = Q₁}
  by_cases hS : S.Nonempty
  · obtain ⟨⟨a₀, c₀⟩, ⟨ha₀, _, _, _, heq₀, _⟩, hQ₀⟩ := hS
    let T : Set F[X] := {s : F[X] | s.degree < (((m + 1) / 2 : ℕ) : WithBot ℕ)}
    let φ : F[X] × F[X] → F[X] := fun ac ↦ polySqrt ((ac.1 - a₀) / d)
    have hd_dvd : ∀ ac ∈ S, d ∣ ac.1 - a₀ := by
      rintro ⟨a, c⟩ ⟨⟨_, _, _, _, heq, _⟩, _⟩
      have hmul : (a - a₀) * b = (c - c₀) * d := by linear_combination heq - heq₀
      exact hcop.symm.dvd_of_dvd_mul_right ⟨c - c₀, by rw [hmul, mul_comm]⟩
    have hu_sq : ∀ ac ∈ S, (ac.1 - a₀) / d = (φ ac) ^ 2 := by
      rintro ⟨a, c⟩ hac
      set u := (a - a₀) / d
      have hu_mul : a - a₀ = d * u :=
        (EuclideanDomain.mul_div_cancel' hd.1.ne_zero (hd_dvd (a, c) hac)).symm
      have hw0 : wronskianSqrt d (a - a₀) = 0 := by
        rw [CharTwo.sub_eq_add, wronskianSqrt_add, hac.2, hQ₀, CharTwo.add_self_eq_zero]
      have hdu' : d ^ 2 * Polynomial.derivative u = 0 := by
        have h1 : (wronskianSqrt d (a - a₀)) ^ 2 = 0 := by rw [hw0]; simp
        rw [wronskianSqrt_sq, wronskian_eq_derivative_mul, hu_mul, ← mul_assoc, ← pow_two,
          Polynomial.derivative_mul, derivative_sq_eq_zero, zero_mul, zero_add] at h1
        exact h1
      have hu' : Polynomial.derivative u = 0 :=
        (mul_eq_zero.mp hdu').resolve_left (pow_ne_zero 2 hd.1.ne_zero)
      exact eq_sq_of_derivative_eq_zero hu'
    have hmaps : Set.MapsTo φ S T := by
      rintro ⟨a, c⟩ hac
      set u := (a - a₀) / d
      have hu_mul : a - a₀ = d * u :=
        (EuclideanDomain.mul_div_cancel' hd.1.ne_zero (hd_dvd (a, c) hac)).symm
      have hsq : u = (φ (a, c)) ^ 2 := hu_sq (a, c) hac
      by_cases hs0 : φ (a, c) = 0
      · simp [T, hs0]
      · have hu0 : u ≠ 0 := by rw [hsq]; exact pow_ne_zero 2 hs0
        have ha := hac.1.1
        have hdeg_a : a.degree = ((n - d_b : ℕ) : WithBot ℕ) := by
          rw [Polynomial.degree_eq_natDegree ha.1.ne_zero, ha.2]
        have hdeg_a0 : a₀.degree = ((n - d_b : ℕ) : WithBot ℕ) := by
          rw [Polynomial.degree_eq_natDegree ha₀.1.ne_zero, ha₀.2]
        have hdeg_sub : (a - a₀).degree < ((n - d_b : ℕ) : WithBot ℕ) := by
          rw [← hdeg_a]
          exact Polynomial.degree_sub_lt_left (hdeg_a.trans hdeg_a0.symm) ha.1.ne_zero
            (by rw [ha.1.leadingCoeff, ha₀.1.leadingCoeff])
        have hne_sub : a - a₀ ≠ 0 := by rw [hu_mul]; exact mul_ne_zero hd.1.ne_zero hu0
        rw [Polynomial.degree_eq_natDegree hne_sub, Nat.cast_lt, hu_mul,
          Polynomial.natDegree_mul hd.1.ne_zero hu0, hd.2, hsq, Polynomial.natDegree_pow] at hdeg_sub
        rw [Set.mem_ofPred_eq, Polynomial.degree_eq_natDegree hs0, Nat.cast_lt]
        omega
    have hinj : Set.InjOn φ S := by
      rintro ⟨a₁, c₁⟩ h₁ ⟨a₂, c₂⟩ h₂ hφ
      have hu1 : (a₁ - a₀) / d = (φ (a₁, c₁)) ^ 2 := hu_sq (a₁, c₁) h₁
      have hu2 : (a₂ - a₀) / d = (φ (a₂, c₂)) ^ 2 := hu_sq (a₂, c₂) h₂
      have hu_eq : (a₁ - a₀) / d = (a₂ - a₀) / d := by rw [hu1, hu2, hφ]
      have ha1 : a₁ - a₀ = d * ((a₁ - a₀) / d) :=
        (EuclideanDomain.mul_div_cancel' hd.1.ne_zero (hd_dvd (a₁, c₁) h₁)).symm
      have ha2 : a₂ - a₀ = d * ((a₂ - a₀) / d) :=
        (EuclideanDomain.mul_div_cancel' hd.1.ne_zero (hd_dvd (a₂, c₂) h₂)).symm
      have hae : a₁ = a₂ := sub_left_inj.mp (by rw [ha1, ha2, hu_eq])
      subst hae
      have hce : c₁ = c₂ := mul_right_cancel₀ hd.1.ne_zero (by
        have e1 := h₁.1.2.2.2.2.1
        have e2 := h₂.1.2.2.2.2.1
        rw [← e1, ← e2])
      subst hce; rfl
    calc Set.ncard S
        ≤ Set.ncard T := Set.ncard_le_ncard_of_injOn φ hmaps hinj (finite_degree_lt (F := F) ((m + 1) / 2))
      _ = Nat.card F ^ ((m + 1) / 2) := ncard_degree_lt (F := F) ((m + 1) / 2)
      _ = Fintype.card F ^ ((m + 1) / 2) := by rw [Nat.card_eq_fintype_card]
  · rw [Set.not_nonempty_iff_eq_empty.mp hS, Set.ncard_empty]
    exact Nat.zero_le _

set_option maxHeartbeats 2000000 in
/-- **`Q₂ = 0` bound in Sum 3:**
the number of `q ∈ smallQuads F h n d_b d_d` with `wronskianSqrt q.2.1 q.2.2.1 = 0` is at most
`(d_b + 1) * |F| ^ (shiftCap n) * |F| ^ (n - (n - d_d + d_b) / 2)`. -/
theorem boundVI_Q2_zero_le {h : F[X]} (hh : h ≠ 0) {n d_b d_d : ℕ}
    (hbd : d_b ≤ d_d) (hsum : d_b + d_d ≤ n) :
    Set.ncard {q ∈ smallQuads F h n d_b d_d | wronskianSqrt q.2.1 q.2.2.1 = 0} ≤
      (d_b + 1) * Fintype.card F ^ (shiftCap n) * Fintype.card F ^ (n - (n - d_d + d_b) / 2) := by
  set K₂ : ℕ := (n - d_d + d_b) / 2
  set S := {q ∈ smallQuads F h n d_b d_d | wronskianSqrt q.2.1 q.2.2.1 = 0}
  -- For fixed `(b, c)`, at most `|F| ^ (d_d - d_b + (shiftCap n))` pairs `(a, d)`.
  have hfixed_bc : ∀ b ∈ monicOfDegree F d_b, ∀ c ∈ monicOfDegree F (n - d_d),
      Set.ncard {ad : F[X] × F[X] | (ad.1, b, c, ad.2) ∈ smallQuads F h n d_b d_d} ≤
        Fintype.card F ^ (d_d - d_b + (shiftCap n)) := by
    intro b hb c _
    set Sbc : Set (F[X] × F[X]) := {ad | (ad.1, b, c, ad.2) ∈ smallQuads F h n d_b d_d}
    by_cases hne : Sbc.Nonempty
    · obtain ⟨⟨a₀, d₀⟩, _, _, _, hd₀, heq₀, _, hcap, _⟩ := hne
      set g := EuclideanDomain.gcd b c
      have hg_ne : g ≠ 0 := fun h0 ↦ hb.1.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
      have hg_dvd_h : g ∣ h := by
        have hh_eq : h = c * d₀ - a₀ * b := eq_sub_of_add_eq' heq₀
        rw [hh_eq]
        exact dvd_sub (dvd_mul_of_dvd_left (EuclideanDomain.gcd_dvd_right b c) d₀)
          (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_left b c) a₀)
      have hg_deg : g.natDegree ≤ (shiftCap n) := hcap.bound hh (EuclideanDomain.gcd_dvd_left _ _) hg_dvd_h
      set b' := b / g
      have hb_eq : b = g * b' := (EuclideanDomain.mul_div_cancel' hg_ne (EuclideanDomain.gcd_dvd_left b c)).symm
      have hc_eq : c = g * (c / g) :=
        (EuclideanDomain.mul_div_cancel' hg_ne (EuclideanDomain.gcd_dvd_right b c)).symm
      have hb'_ne : b' ≠ 0 := fun h0 ↦ hb.1.ne_zero (by rw [hb_eq, h0, mul_zero])
      have hb'_deg : b'.natDegree = d_b - g.natDegree := by
        have h1 := Polynomial.natDegree_mul hg_ne hb'_ne
        rw [← hb_eq, hb.2] at h1; omega
      have hcop' : IsCoprime b' (c / g) := isCoprime_div_gcd hb.1.ne_zero
      let T : Set F[X] := {d ∈ monicOfDegree F d_d | b' ∣ d - d₀}
      have hTfin : T.Finite := (monicOfDegree_finite d_d).subset fun _ h ↦ h.1
      have hmaps : Set.MapsTo Prod.snd Sbc T := by
        rintro ⟨a, d⟩ ⟨_, _, _, hd, heq, _⟩
        refine ⟨hd, ?_⟩
        have hmul : (a - a₀) * b = c * (d - d₀) := by linear_combination heq - heq₀
        have hdvd : g * b' ∣ g * ((c / g) * (d - d₀)) := by
          rw [← hb_eq, ← mul_assoc, ← hc_eq, ← hmul]; exact dvd_mul_left b (a - a₀)
        exact hcop'.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left hg_ne).mp hdvd)
      have hinj : Set.InjOn Prod.snd Sbc := by
        rintro ⟨a₁, d₁⟩ h₁ ⟨a₂, d₂⟩ h₂ hd_eq
        dsimp only at hd_eq; subst hd_eq
        have hae : a₁ = a₂ := mul_right_cancel₀ hb.1.ne_zero (by
          linear_combination h₁.2.2.2.2.1 - h₂.2.2.2.2.1)
        subst hae; rfl
      calc Set.ncard Sbc
          ≤ Set.ncard T := Set.ncard_le_ncard_of_injOn Prod.snd hmaps hinj hTfin
        _ ≤ Nat.card F ^ (d_d - b'.natDegree) := ncard_monic_dvd_sub_le hb'_ne d₀
        _ = Fintype.card F ^ (d_d - b'.natDegree) := by rw [Nat.card_eq_fintype_card]
        _ ≤ Fintype.card F ^ (d_d - d_b + (shiftCap n)) :=
            Nat.pow_le_pow_right Fintype.card_pos (by omega)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.ncard_empty]
      exact Nat.zero_le _
  -- Stratify `b = g_b ^ 2 * b_til`.
  let Piece : ℕ → Set (F[X] × F[X] × F[X] × F[X]) := fun s_b ↦
    {x ∈ S | ∃ g_b b_til : F[X], g_b ∈ monicOfDegree F s_b ∧
      b_til ∈ monicOfDegree F (d_b - 2 * s_b) ∧ Squarefree b_til ∧ x.2.1 = g_b ^ 2 * b_til}
  have hcov : S ⊆ ⋃ s_b ∈ (Finset.range (d_b / 2 + 1) : Set ℕ), Piece s_b := by
    intro x hx
    obtain ⟨g_b, b_til, hgb, hbt, hsqf, hbeq, _, hdeg, _⟩ := exists_sq_mul_squarefree hx.1.2.1.1
    rw [hx.1.2.1.2] at hdeg
    exact Set.mem_iUnion₂.mpr ⟨g_b.natDegree, Finset.mem_range.mpr (by omega), hx, g_b, b_til,
      ⟨hgb, rfl⟩, ⟨hbt, by omega⟩, hsqf, hbeq⟩
  have hPfin : ∀ s_b ∈ Finset.range (d_b / 2 + 1), (Piece s_b).Finite :=
    fun _ _ ↦ (smallQuads_finite h n d_b d_d).subset fun _ hx ↦ hx.1.1
  have hUfin : (⋃ s_b ∈ (Finset.range (d_b / 2 + 1) : Set ℕ), Piece s_b).Finite :=
    (Finset.range (d_b / 2 + 1)).finite_toSet.biUnion hPfin
  have hpiece : ∀ s_b ∈ Finset.range (d_b / 2 + 1),
      Set.ncard (Piece s_b) ≤ Fintype.card F ^ (shiftCap n) * Fintype.card F ^ (n - K₂) := by
    intro s_b hs_b
    have hs_le : 2 * s_b ≤ d_b := by rw [Finset.mem_range] at hs_b; omega
    -- If `Odd (n - d_b - d_d)`, then `Piece s_b = ∅`.
    rcases Nat.even_or_odd (n - d_b - d_d) with heven | hodd
    · let Gfin := (monicOfDegree_finite (F := F) s_b).toFinset
      let Btfin := (monicOfDegree_finite (F := F) (d_b - 2 * s_b)).toFinset
      let GB := Gfin ×ˢ Btfin
      let fib : F[X] × F[X] → Set (F[X] × F[X] × F[X] × F[X]) := fun p ↦
        {x ∈ S | Squarefree p.2 ∧ x.2.1 = p.1 ^ 2 * p.2}
      have hcov_s : Piece s_b ⊆ ⋃ p ∈ (GB : Set _), fib p := by
        rintro x ⟨hx, g_b, b_til, hgb, hbt, hsqf, hbeq⟩
        exact Set.mem_iUnion₂.mpr ⟨(g_b, b_til),
          Finset.mem_product.mpr ⟨(monicOfDegree_finite _).mem_toFinset.mpr hgb,
            (monicOfDegree_finite _).mem_toFinset.mpr hbt⟩, hx, hsqf, hbeq⟩
      have hff : ∀ p ∈ GB, (fib p).Finite :=
        fun _ _ ↦ (smallQuads_finite h n d_b d_d).subset fun _ hx ↦ hx.1.1
      have hUfin_s : (⋃ p ∈ (GB : Set _), fib p).Finite := GB.finite_toSet.biUnion hff
      calc Set.ncard (Piece s_b)
          ≤ Set.ncard (⋃ p ∈ (GB : Set _), fib p) := Set.ncard_le_ncard hcov_s hUfin_s
        _ ≤ ∑ p ∈ GB, Set.ncard (fib p) := ncard_biUnion_finset_le' GB fib hff
        _ ≤ ∑ _p ∈ GB, Fintype.card F ^ ((n - d_b - d_d) / 2 + s_b) *
              Fintype.card F ^ (d_d - d_b + (shiftCap n)) := by
            refine Finset.sum_le_sum fun ⟨g_b, b_til⟩ hp ↦ ?_
            have hgb : g_b ∈ monicOfDegree F s_b :=
              (monicOfDegree_finite _).mem_toFinset.mp (Finset.mem_product.mp hp).1
            have hbt : b_til ∈ monicOfDegree F (d_b - 2 * s_b) :=
              (monicOfDegree_finite _).mem_toFinset.mp (Finset.mem_product.mp hp).2
            by_cases hsqf : Squarefree b_til
            · set b : F[X] := g_b ^ 2 * b_til
              have hb : b ∈ monicOfDegree F d_b := by
                refine ⟨(hgb.1.pow 2).mul hbt.1, ?_⟩
                rw [Polynomial.natDegree_mul (hgb.1.pow 2).ne_zero hbt.1.ne_zero,
                  Polynomial.natDegree_pow, hgb.2, hbt.2]; omega
              -- Count `c ∈ monicOfDegree F (n - d_d)` with `wronskianSqrt b_til c = 0`.
              let Cset : Set F[X] :=
                {c ∈ monicOfDegree F (n - d_d) | wronskianSqrt b_til c = 0}
              have hCfin : Cset.Finite := (monicOfDegree_finite _).subset fun _ h ↦ h.1
              let Cfin' : Finset F[X] := hCfin.toFinset
              have hC_card : Cfin'.card = Fintype.card F ^ ((n - d_b - d_d) / 2 + s_b) := by
                rw [← Set.ncard_coe_finset, hCfin.coe_toFinset]
                have hev' : Even ((n - d_d) - (d_b - 2 * s_b)) := by
                  obtain ⟨r, hr⟩ := heven; exact ⟨r + s_b, by omega⟩
                have h0deg : (0 : F[X]).degree < ((((n - d_d) + (d_b - 2 * s_b)) / 2 : ℕ) : WithBot ℕ) := by
                  simp
                have hfib0 := ncard_fiber_wronskianSqrt_even (F := F) hbt hsqf (by omega) hev' h0deg
                rw [Nat.card_eq_fintype_card] at hfib0
                convert hfib0 using 2
                omega
              let fibC : F[X] → Set (F[X] × F[X] × F[X] × F[X]) := fun c ↦
                {x ∈ fib (g_b, b_til) | x.2.2.1 = c}
              have hcovC : fib (g_b, b_til) ⊆ ⋃ c ∈ (Cfin' : Set F[X]), fibC c := by
                rintro x ⟨⟨hx, hQ₂0⟩, _, hbeq⟩
                have hfac : wronskianSqrt x.2.1 x.2.2.1 = g_b * wronskianSqrt b_til x.2.2.1 :=
                  wronskian_factor_sq hbeq
                rw [hfac] at hQ₂0
                have hQt0 : wronskianSqrt b_til x.2.2.1 = 0 :=
                  (mul_eq_zero.mp hQ₂0).resolve_left hgb.1.ne_zero
                exact Set.mem_iUnion₂.mpr ⟨x.2.2.1, hCfin.mem_toFinset.mpr ⟨hx.2.2.1, hQt0⟩,
                  ⟨⟨hx, hfac.symm ▸ hQ₂0⟩, hsqf, hbeq⟩, rfl⟩
              have hffC : ∀ c ∈ Cfin', (fibC c).Finite :=
                fun _ _ ↦ (smallQuads_finite h n d_b d_d).subset fun _ hx ↦ hx.1.1.1
              have hUfinC : (⋃ c ∈ (Cfin' : Set F[X]), fibC c).Finite := Cfin'.finite_toSet.biUnion hffC
              calc Set.ncard (fib (g_b, b_til))
                  ≤ Set.ncard (⋃ c ∈ (Cfin' : Set F[X]), fibC c) := Set.ncard_le_ncard hcovC hUfinC
                _ ≤ ∑ c ∈ Cfin', Set.ncard (fibC c) := ncard_biUnion_finset_le' Cfin' fibC hffC
                _ ≤ ∑ _c ∈ Cfin', Fintype.card F ^ (d_d - d_b + (shiftCap n)) := by
                    refine Finset.sum_le_sum fun c hc ↦ ?_
                    have hc_m : c ∈ monicOfDegree F (n - d_d) := (hCfin.mem_toFinset.mp hc).1
                    let Sad : Set (F[X] × F[X]) :=
                      {ad | (ad.1, b, c, ad.2) ∈ smallQuads F h n d_b d_d}
                    have hSad_fin : Sad.Finite :=
                      ((monicOfDegree_finite _).prod (monicOfDegree_finite _)).subset
                        fun ad had ↦ ⟨had.1, had.2.2.2.1⟩
                    have hmaps : Set.MapsTo (fun x : F[X] × F[X] × F[X] × F[X] ↦ (x.1, x.2.2.2))
                        (fibC c) Sad := by
                      rintro ⟨a, b', c', d⟩ ⟨⟨⟨hx, _⟩, _, hbeq⟩, hc_eq⟩
                      have hb' : b' = b := hbeq
                      have hc' : c' = c := hc_eq
                      change (a, b, c, d) ∈ smallQuads F h n d_b d_d
                      rwa [← hb', ← hc']
                    have hinj : Set.InjOn (fun x : F[X] × F[X] × F[X] × F[X] ↦ (x.1, x.2.2.2))
                        (fibC c) := by
                      rintro ⟨a₁, b₁, c₁, d₁⟩ ⟨⟨_, _, hb₁⟩, hc₁⟩ ⟨a₂, b₂, c₂, d₂⟩ ⟨⟨_, _, hb₂⟩, hc₂⟩ he
                      have hae : a₁ = a₂ := congrArg Prod.fst he
                      have hde : d₁ = d₂ := congrArg Prod.snd he
                      have hbe : b₁ = b₂ := hb₁.trans hb₂.symm
                      have hce : c₁ = c₂ := hc₁.trans hc₂.symm
                      subst hae; subst hbe; subst hce; subst hde; rfl
                    exact (Set.ncard_le_ncard_of_injOn _ hmaps hinj hSad_fin).trans
                      (hfixed_bc b hb c hc_m)
                _ = Cfin'.card * Fintype.card F ^ (d_d - d_b + (shiftCap n)) := by simp
                _ = Fintype.card F ^ ((n - d_b - d_d) / 2 + s_b) *
                      Fintype.card F ^ (d_d - d_b + (shiftCap n)) := by rw [hC_card]
            · have hempty : fib (g_b, b_til) = ∅ := by
                ext x
                simp only [fib, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
                intro _ h1 _; exact hsqf h1
              rw [hempty, Set.ncard_empty]; exact Nat.zero_le _
        _ = GB.card * (Fintype.card F ^ ((n - d_b - d_d) / 2 + s_b) *
              Fintype.card F ^ (d_d - d_b + (shiftCap n))) := by simp
        _ = Fintype.card F ^ (shiftCap n) * Fintype.card F ^ (n - K₂) := by
            rw [Finset.card_product]
            have hG : Gfin.card = Fintype.card F ^ s_b := by
              rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_monicOfDegree,
                Nat.card_eq_fintype_card]
            have hBt : Btfin.card = Fintype.card F ^ (d_b - 2 * s_b) := by
              rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_monicOfDegree,
                Nat.card_eq_fintype_card]
            rw [hG, hBt, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
            congr 1
            obtain ⟨r, hr⟩ := heven
            omega
    · have hempty : Piece s_b = ∅ := by
        ext x
        simp only [Piece, S, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        rintro ⟨hx, hQ₂0⟩ ⟨g_b, b_til, hgb, hbt, _, hbeq⟩
        have hfac : wronskianSqrt x.2.1 x.2.2.1 = g_b * wronskianSqrt b_til x.2.2.1 :=
          wronskian_factor_sq hbeq
        rw [hfac] at hQ₂0
        have hQt0 : wronskianSqrt b_til x.2.2.1 = 0 :=
          (mul_eq_zero.mp hQ₂0).resolve_left hgb.1.ne_zero
        have hodd' : Odd ((n - d_d) - (d_b - 2 * s_b)) := by
          obtain ⟨r, hr⟩ := hodd; exact ⟨r + s_b, by omega⟩
        have hmon := wronskianSqrt_mem_monicOfDegree_of_odd hbt hx.2.2.1 (by omega) hodd'
        exact hmon.1.ne_zero hQt0
      rw [hempty, Set.ncard_empty]; exact Nat.zero_le _
  calc Set.ncard S
      ≤ Set.ncard (⋃ s_b ∈ (Finset.range (d_b / 2 + 1) : Set ℕ), Piece s_b) :=
        Set.ncard_le_ncard hcov hUfin
    _ ≤ ∑ s_b ∈ Finset.range (d_b / 2 + 1), Set.ncard (Piece s_b) :=
        ncard_biUnion_finset_le' _ Piece hPfin
    _ ≤ ∑ _s_b ∈ Finset.range (d_b / 2 + 1),
          Fintype.card F ^ (shiftCap n) * Fintype.card F ^ (n - K₂) := Finset.sum_le_sum hpiece
    _ = (d_b / 2 + 1) * (Fintype.card F ^ (shiftCap n) * Fintype.card F ^ (n - K₂)) := by simp
    _ ≤ (d_b + 1) * Fintype.card F ^ (shiftCap n) * Fintype.card F ^ (n - K₂) := by
        rw [mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)

set_option maxHeartbeats 2000000 in
/-- **Frobenius–semilinear kernel bound for fixed `(b, Q₂, V₁)` in Bound VI:**
for fixed `b ∈ M_{d_b}`, `Q₂ ≠ 0` of degree `k₂`, `V₁ ≠ 0`, and `M = A_M.natDegree + S_M.natDegree`
where `Q₂_mon / gcd(b * V₁, Q₂_mon) = A_M ^ 2 * S_M` (`S_M` squarefree), the number of pairs
`(P, d) ∈ monicOfDegree F ℓ × monicOfDegree F d_d` satisfying the cross-identity
`b * V₁ * P ^ 2 + d * Q₂ = polySqrt (Polynomial.derivative (b * d * h))` is at most
`|F| ^ (ℓ - M) * 2 ^ (min ℓ M + (D_rem - k₂))`, where `D_rem = (d_b + d_d + h.natDegree + 1) / 2`. -/
lemma boundVI_kernel_le {h : F[X]} {d_b d_d ℓ : ℕ}
    {b Q₂ V₁ A_M S_M : F[X]}
    (hb : b ∈ monicOfDegree F d_b) (hQ₂ : Q₂ ≠ 0) (hV₁ : V₁ ≠ 0)
    (hAM : A_M.Monic) (hSM : S_M.Monic) (hSM_sqf : Squarefree S_M)
    (hQ₂_eq : (Polynomial.C Q₂.leadingCoeff⁻¹ * Q₂) /
        normalize (EuclideanDomain.gcd (b * V₁) (Polynomial.C Q₂.leadingCoeff⁻¹ * Q₂)) =
        A_M ^ 2 * S_M) :
    Set.ncard {pd : F[X] × F[X] |
        pd.1 ∈ monicOfDegree F ℓ ∧ pd.2 ∈ monicOfDegree F d_d ∧
        b * V₁ * pd.1 ^ 2 + pd.2 * Q₂ = polySqrt (Polynomial.derivative (b * pd.2 * h))} ≤
      Fintype.card F ^ (ℓ - (A_M.natDegree + S_M.natDegree)) *
        2 ^ (min ℓ (A_M.natDegree + S_M.natDegree) +
          ((d_b + d_d + h.natDegree + 1) / 2 - Q₂.natDegree)) := by
  set k₂ : ℕ := Q₂.natDegree
  set D_rem : ℕ := (d_b + d_d + h.natDegree + 1) / 2
  set D_w : ℕ := D_rem - k₂
  set M : ℕ := A_M.natDegree + S_M.natDegree
  set c₂ : F := Q₂.leadingCoeff
  have hc₂ : c₂ ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ₂
  set Q₂_mon : F[X] := Polynomial.C c₂⁻¹ * Q₂
  have hQ₂_mon : Q₂_mon.Monic := by
    dsimp only [Q₂_mon, c₂]; rw [mul_comm]; exact Polynomial.monic_mul_leadingCoeff_inv hQ₂
  have hQ₂_mon_deg : Q₂_mon.natDegree = k₂ := by
    dsimp only [Q₂_mon, k₂]; exact Polynomial.natDegree_C_mul (inv_ne_zero hc₂)
  have hQ₂_eq_C : Q₂ = Polynomial.C c₂ * Q₂_mon := by
    dsimp only [Q₂_mon]
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hc₂, map_one, one_mul]
  -- Pick a finite-dimensional codomain `W = degreeLT F D_out` containing all outputs of `S₁` and `S₂`.
  set D_out : ℕ := k₂ + D_w + d_b + h.natDegree + V₁.natDegree + 2 * ℓ + 4
  let V := Polynomial.degreeLT F ℓ × Polynomial.degreeLT F D_w
  let W := Polynomial.degreeLT F D_out
  -- Helper: `deg(u.comp (X ^ 2)) < 2 * ℓ` for `u ∈ degreeLT F ℓ`.
  have hcomp_deg : ∀ u : Polynomial.degreeLT F ℓ,
      ((u : F[X]).comp (Polynomial.X ^ 2)).degree < ((2 * ℓ : ℕ) : WithBot ℕ) := by
    intro u
    rw [Polynomial.degree_lt_iff_coeff_zero]
    intro k hk
    rw [coeff_comp_X_sq]
    split_ifs with he
    · have hu_lt : (u : F[X]).degree < (ℓ : WithBot ℕ) := Polynomial.mem_degreeLT.mp u.2
      exact Polynomial.coeff_eq_zero_of_degree_lt
        (lt_of_lt_of_le hu_lt (Nat.cast_le.mpr (by omega)))
    · rfl
  -- Helper: `divByMonic` and `modByMonic` by `Q₂_mon` are `F`-linear.
  have hdiv_add : ∀ p q : F[X], (p + q) /ₘ Q₂_mon = p /ₘ Q₂_mon + q /ₘ Q₂_mon :=
    fun p q ↦ Polynomial.add_divByMonic p q
  have hmod_add : ∀ p q : F[X], (p + q) %ₘ Q₂_mon = p %ₘ Q₂_mon + q %ₘ Q₂_mon :=
    fun p q ↦ Polynomial.add_modByMonic p q
  have hdivmod_uniq : ∀ (p q₁ r₁ q₂ r₂ : F[X]),
      r₁ + Q₂_mon * q₁ = p → r₁.degree < Q₂_mon.degree →
      r₂ + Q₂_mon * q₂ = p → r₂.degree < Q₂_mon.degree →
      q₁ = q₂ ∧ r₁ = r₂ := by
    intro p q₁ r₁ q₂ r₂ h1 hr₁ h2 hr₂
    have hq_eq : q₁ = q₂ := by
      by_contra hne
      have hsub_ne : q₁ - q₂ ≠ 0 := sub_ne_zero.mpr hne
      have heq : Q₂_mon * (q₁ - q₂) = r₂ - r₁ := by linear_combination h1 - h2
      have hlt : (Q₂_mon * (q₁ - q₂)).degree < Q₂_mon.degree := by
        rw [heq]; exact lt_of_le_of_lt (Polynomial.degree_sub_le r₂ r₁) (max_lt hr₂ hr₁)
      have hge : Q₂_mon.degree ≤ (Q₂_mon * (q₁ - q₂)).degree := by
        rw [Polynomial.degree_eq_natDegree hQ₂_mon.ne_zero,
          Polynomial.degree_eq_natDegree (mul_ne_zero hQ₂_mon.ne_zero hsub_ne),
          Polynomial.natDegree_mul hQ₂_mon.ne_zero hsub_ne, Nat.cast_le]
        omega
      exact not_lt_of_ge hge hlt
    subst hq_eq
    exact ⟨rfl, by linear_combination h1 - h2⟩
  have hdiv_smul : ∀ (c : F) (p : F[X]), (c • p) /ₘ Q₂_mon = c • (p /ₘ Q₂_mon) := by
    intro c p
    have h1 : c • (p %ₘ Q₂_mon) + Q₂_mon * (c • (p /ₘ Q₂_mon)) = c • p := by
      rw [mul_smul_comm, ← smul_add, Polynomial.modByMonic_add_div p Q₂_mon]
    have h2 : (c • (p %ₘ Q₂_mon)).degree < Q₂_mon.degree :=
      lt_of_le_of_lt (Polynomial.degree_smul_le c _) (Polynomial.degree_modByMonic_lt p hQ₂_mon)
    exact (hdivmod_uniq (c • p) ((c • p) /ₘ Q₂_mon) ((c • p) %ₘ Q₂_mon)
      (c • (p /ₘ Q₂_mon)) (c • (p %ₘ Q₂_mon)) (Polynomial.modByMonic_add_div (c • p) Q₂_mon)
      (Polynomial.degree_modByMonic_lt (c • p) hQ₂_mon) h1 h2).1
  have hmod_smul : ∀ (c : F) (p : F[X]), (c • p) %ₘ Q₂_mon = c • (p %ₘ Q₂_mon) := by
    intro c p
    have h1 : c • (p %ₘ Q₂_mon) + Q₂_mon * (c • (p /ₘ Q₂_mon)) = c • p := by
      rw [mul_smul_comm, ← smul_add, Polynomial.modByMonic_add_div p Q₂_mon]
    have h2 : (c • (p %ₘ Q₂_mon)).degree < Q₂_mon.degree :=
      lt_of_le_of_lt (Polynomial.degree_smul_le c _) (Polynomial.degree_modByMonic_lt p hQ₂_mon)
    exact (hdivmod_uniq (c • p) ((c • p) /ₘ Q₂_mon) ((c • p) %ₘ Q₂_mon)
      (c • (p /ₘ Q₂_mon)) (c • (p %ₘ Q₂_mon)) (Polynomial.modByMonic_add_div (c • p) Q₂_mon)
      (Polynomial.degree_modByMonic_lt (c • p) hQ₂_mon) h1 h2).2
  -- Degree membership in `W = degreeLT F D_out`.
  have hS₁_mem : ∀ v : V,
      (b * V₁ * (v.1 : F[X]).comp (Polynomial.X ^ 2)) %ₘ Q₂_mon + (v.2 : F[X]) * Q₂_mon ∈ W := by
    intro ⟨u, w₀⟩
    rw [Polynomial.mem_degreeLT]
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
    · have h1 := Polynomial.degree_modByMonic_lt (b * V₁ * (u : F[X]).comp (Polynomial.X ^ 2)) hQ₂_mon
      rw [Polynomial.degree_eq_natDegree hQ₂_mon.ne_zero, hQ₂_mon_deg] at h1
      exact lt_of_lt_of_le h1 (Nat.cast_le.mpr (by omega))
    · by_cases hw0 : (w₀ : F[X]) = 0
      · simp [hw0]
      · have hw_lt : (w₀ : F[X]).natDegree < D_w := by
          have h := Polynomial.mem_degreeLT.mp w₀.2
          rwa [Polynomial.degree_eq_natDegree hw0, Nat.cast_lt] at h
        rw [Polynomial.degree_eq_natDegree (mul_ne_zero hw0 hQ₂_mon.ne_zero),
          Polynomial.natDegree_mul hw0 hQ₂_mon.ne_zero, hQ₂_mon_deg, Nat.cast_lt]
        omega
  have hS₂_mem : ∀ v : V,
      polySqrt (Polynomial.derivative (b * h * (c₂⁻¹ •
        ((b * V₁ * (v.1 : F[X]).comp (Polynomial.X ^ 2)) /ₘ Q₂_mon + (v.2 : F[X]))))) ∈ W := by
    intro ⟨u, w₀⟩
    rw [Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero]
    intro j hj
    rw [coeff_polySqrt, Polynomial.coeff_derivative]
    have hcoeff0 : (b * h * (c₂⁻¹ •
        ((b * V₁ * (u : F[X]).comp (Polynomial.X ^ 2)) /ₘ Q₂_mon + (w₀ : F[X])))).coeff (2 * j + 1) = 0 := by
      have hdiv_deg : ((b * V₁ * (u : F[X]).comp (Polynomial.X ^ 2)) /ₘ Q₂_mon).degree <
          ((d_b + V₁.natDegree + 2 * ℓ + 1 : ℕ) : WithBot ℕ) := by
        have h1 := Polynomial.degree_divByMonic_le (b * V₁ * (u : F[X]).comp (Polynomial.X ^ 2)) Q₂_mon
        refine lt_of_le_of_lt h1 ?_
        by_cases h0 : (u : F[X]).comp (Polynomial.X ^ 2) = 0
        · rw [h0, mul_zero, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
        · have hlt := hcomp_deg u
          rw [Polynomial.degree_eq_natDegree h0, Nat.cast_lt] at hlt
          have hne : b * V₁ * (u : F[X]).comp (Polynomial.X ^ 2) ≠ 0 :=
            mul_ne_zero (mul_ne_zero hb.1.ne_zero hV₁) h0
          rw [Polynomial.degree_eq_natDegree hne,
            Polynomial.natDegree_mul (mul_ne_zero hb.1.ne_zero hV₁) h0,
            Polynomial.natDegree_mul hb.1.ne_zero hV₁, hb.2, Nat.cast_lt]
          omega
      have hsum_deg : (c₂⁻¹ • ((b * V₁ * (u : F[X]).comp (Polynomial.X ^ 2)) /ₘ Q₂_mon + (w₀ : F[X]))).degree <
          ((D_w + d_b + V₁.natDegree + 2 * ℓ + 1 : ℕ) : WithBot ℕ) := by
        refine lt_of_le_of_lt (Polynomial.degree_smul_le _ _) ?_
        refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
        · exact lt_of_lt_of_le hdiv_deg (Nat.cast_le.mpr (by omega))
        · exact lt_of_lt_of_le (Polynomial.mem_degreeLT.mp w₀.2) (Nat.cast_le.mpr (by omega))
      have hbh_deg : (b * h).degree ≤ ((d_b + h.natDegree : ℕ) : WithBot ℕ) := by
        by_cases hh0 : h = 0
        · simp [hh0]
        · rw [Polynomial.degree_eq_natDegree (mul_ne_zero hb.1.ne_zero hh0),
            Polynomial.natDegree_mul hb.1.ne_zero hh0, hb.2]
      have htot : (b * h * (c₂⁻¹ •
          ((b * V₁ * (u : F[X]).comp (Polynomial.X ^ 2)) /ₘ Q₂_mon + (w₀ : F[X])))).degree <
          ((2 * j + 1 : ℕ) : WithBot ℕ) := by
        by_cases hh0 : h = 0
        · rw [hh0, mul_zero, zero_mul, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
        · refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _) ?_
          have hbh_ne : (b * h).degree ≠ ⊥ := by
            rw [Polynomial.degree_eq_natDegree (mul_ne_zero hb.1.ne_zero hh0)]
            exact WithBot.coe_ne_bot
          have hlt2 : ((d_b + h.natDegree : ℕ) : WithBot ℕ) +
              ((D_w + d_b + V₁.natDegree + 2 * ℓ + 1 : ℕ) : WithBot ℕ) ≤
              ((2 * j + 1 : ℕ) : WithBot ℕ) := by
            rw [← Nat.cast_add, Nat.cast_le]
            omega
          exact lt_of_lt_of_le (WithBot.add_lt_add_of_le_of_lt hbh_ne hbh_deg hsum_deg) hlt2
      exact Polynomial.coeff_eq_zero_of_degree_lt htot
    rw [hcoeff0, zero_mul, map_zero]
  -- Define the `F`-linear map `S₁ : V →ₗ[F] W` and `frobInv`-semilinear map `S₂ : V →ₛₗ[σ] W`.
  let S₁ : V →ₗ[F] W :=
    { toFun := fun v ↦ ⟨(b * V₁ * (v.1 : F[X]).comp (Polynomial.X ^ 2)) %ₘ Q₂_mon +
          (v.2 : F[X]) * Q₂_mon, hS₁_mem v⟩
      map_add' := fun v₁ v₂ ↦ Subtype.ext <| by
        change (b * V₁ * ((v₁.1 : F[X]) + (v₂.1 : F[X])).comp (Polynomial.X ^ 2)) %ₘ Q₂_mon +
            ((v₁.2 : F[X]) + (v₂.2 : F[X])) * Q₂_mon =
          ((b * V₁ * (v₁.1 : F[X]).comp (Polynomial.X ^ 2)) %ₘ Q₂_mon + (v₁.2 : F[X]) * Q₂_mon) +
          ((b * V₁ * (v₂.1 : F[X]).comp (Polynomial.X ^ 2)) %ₘ Q₂_mon + (v₂.2 : F[X]) * Q₂_mon)
        rw [Polynomial.add_comp, mul_add, hmod_add, add_mul]
        abel
      map_smul' := fun c v ↦ Subtype.ext <| by
        change (b * V₁ * (c • (v.1 : F[X])).comp (Polynomial.X ^ 2)) %ₘ Q₂_mon +
            (c • (v.2 : F[X])) * Q₂_mon =
          c • ((b * V₁ * (v.1 : F[X]).comp (Polynomial.X ^ 2)) %ₘ Q₂_mon + (v.2 : F[X]) * Q₂_mon)
        rw [Polynomial.smul_comp, mul_smul_comm, hmod_smul, smul_mul_assoc, smul_add] }
  let S₂ : V →ₛₗ[(frobeniusEquiv F 2).symm.toRingHom] W :=
    { toFun := fun v ↦ ⟨polySqrt (Polynomial.derivative (b * h * (c₂⁻¹ •
          ((b * V₁ * (v.1 : F[X]).comp (Polynomial.X ^ 2)) /ₘ Q₂_mon + (v.2 : F[X]))))), hS₂_mem v⟩
      map_add' := fun v₁ v₂ ↦ Subtype.ext <| by
        change polySqrt (Polynomial.derivative (b * h * (c₂⁻¹ •
          ((b * V₁ * ((v₁.1 : F[X]) + (v₂.1 : F[X])).comp (Polynomial.X ^ 2)) /ₘ Q₂_mon +
            ((v₁.2 : F[X]) + (v₂.2 : F[X])))))) =
          polySqrt (Polynomial.derivative (b * h * (c₂⁻¹ •
            ((b * V₁ * (v₁.1 : F[X]).comp (Polynomial.X ^ 2)) /ₘ Q₂_mon + (v₁.2 : F[X]))))) +
          polySqrt (Polynomial.derivative (b * h * (c₂⁻¹ •
            ((b * V₁ * (v₂.1 : F[X]).comp (Polynomial.X ^ 2)) /ₘ Q₂_mon + (v₂.2 : F[X])))))
        rw [Polynomial.add_comp, mul_add, hdiv_add]
        have hrew : (b * V₁ * (v₁.1 : F[X]).comp (Polynomial.X ^ 2)) /ₘ Q₂_mon +
            (b * V₁ * (v₂.1 : F[X]).comp (Polynomial.X ^ 2)) /ₘ Q₂_mon +
            ((v₁.2 : F[X]) + (v₂.2 : F[X])) =
            ((b * V₁ * (v₁.1 : F[X]).comp (Polynomial.X ^ 2)) /ₘ Q₂_mon + (v₁.2 : F[X])) +
            ((b * V₁ * (v₂.1 : F[X]).comp (Polynomial.X ^ 2)) /ₘ Q₂_mon + (v₂.2 : F[X])) := by abel
        rw [hrew, smul_add, mul_add, map_add, polySqrt_add]
      map_smul' := fun c v ↦ Subtype.ext <| by
        change polySqrt (Polynomial.derivative (b * h * (c₂⁻¹ •
          ((b * V₁ * (c • (v.1 : F[X])).comp (Polynomial.X ^ 2)) /ₘ Q₂_mon +
            (c • (v.2 : F[X])))))) =
          (frobeniusEquiv F 2).symm c • polySqrt (Polynomial.derivative (b * h * (c₂⁻¹ •
            ((b * V₁ * (v.1 : F[X]).comp (Polynomial.X ^ 2)) /ₘ Q₂_mon + (v.2 : F[X])))))
        rw [Polynomial.smul_comp, mul_smul_comm c (b * V₁), hdiv_smul, ← smul_add,
          smul_comm c₂⁻¹ c, mul_smul_comm c (b * h), map_smul, polySqrt_smul] }
  -- Compute `finrank (ker S₁) = ℓ - M` and `finrank (range S₁) = min ℓ M + D_w`.
  have : FiniteDimensional F (Polynomial.degreeLT F ℓ) :=
    (Polynomial.degreeLTEquiv F ℓ).symm.finiteDimensional
  have : FiniteDimensional F (Polynomial.degreeLT F D_w) :=
    (Polynomial.degreeLTEquiv F D_w).symm.finiteDimensional
  have : FiniteDimensional F W :=
    (Polynomial.degreeLTEquiv F D_out).symm.finiteDimensional
  have hker_iff : ∀ v : V, v ∈ LinearMap.ker S₁ ↔
      v.2 = 0 ∧ A_M * S_M ∣ (v.1 : F[X]).map (frobeniusEquiv F 2).symm.toRingHom := by
    intro ⟨u, w₀⟩
    rw [LinearMap.mem_ker, Subtype.ext_iff]
    change (b * V₁ * (u : F[X]).comp (Polynomial.X ^ 2)) %ₘ Q₂_mon + (w₀ : F[X]) * Q₂_mon = 0 ↔ _
    have hsplit : (b * V₁ * (u : F[X]).comp (Polynomial.X ^ 2)) %ₘ Q₂_mon + (w₀ : F[X]) * Q₂_mon = 0 ↔
        (w₀ : F[X]) = 0 ∧ Q₂_mon ∣ b * V₁ * (u : F[X]).comp (Polynomial.X ^ 2) := by
      constructor
      · intro h0
        have hw0 : (w₀ : F[X]) = 0 := by
          by_contra hne
          have h1 : (b * V₁ * (u : F[X]).comp (Polynomial.X ^ 2)) %ₘ Q₂_mon =
              -((w₀ : F[X]) * Q₂_mon) := eq_neg_of_add_eq_zero_left h0
          have hlt := Polynomial.degree_modByMonic_lt (b * V₁ * (u : F[X]).comp (Polynomial.X ^ 2)) hQ₂_mon
          rw [h1, Polynomial.degree_neg] at hlt
          have hle : Q₂_mon.degree ≤ ((w₀ : F[X]) * Q₂_mon).degree := by
            rw [Polynomial.degree_eq_natDegree hQ₂_mon.ne_zero,
              Polynomial.degree_eq_natDegree (mul_ne_zero hne hQ₂_mon.ne_zero),
              Polynomial.natDegree_mul hne hQ₂_mon.ne_zero, Nat.cast_le]
            omega
          exact not_lt_of_ge hle hlt
        rw [hw0, zero_mul, add_zero] at h0
        exact ⟨hw0, (Polynomial.modByMonic_eq_zero_iff_dvd hQ₂_mon).mp h0⟩
      · rintro ⟨hw0, hdvd⟩
        rw [hw0, zero_mul, add_zero, (Polynomial.modByMonic_eq_zero_iff_dvd hQ₂_mon).mpr hdvd]
    rw [hsplit]
    dsimp only
    refine and_congr ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩ ?_
    -- `Q₂_mon ∣ b * V₁ * u.comp (X ^ 2) ↔ A_M * S_M ∣ u.map frobInv`.
    set g := normalize (EuclideanDomain.gcd (b * V₁) Q₂_mon)
    have hgc_ne : EuclideanDomain.gcd (b * V₁) Q₂_mon ≠ 0 :=
      fun h0 ↦ hQ₂_mon.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h0).2
    have hg_mon : g.Monic := Polynomial.monic_normalize hgc_ne
    have hg_dvd_bV : g ∣ b * V₁ :=
      (normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_left _ _)
    have hg_dvd_Q : g ∣ Q₂_mon :=
      (normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_right _ _)
    have hQ_eq : Q₂_mon = g * (A_M ^ 2 * S_M) := by
      rw [← hQ₂_eq]
      exact (EuclideanDomain.mul_div_cancel' hg_mon.ne_zero hg_dvd_Q).symm
    have hbV_eq : b * V₁ = g * ((b * V₁) / g) :=
      (EuclideanDomain.mul_div_cancel' hg_mon.ne_zero hg_dvd_bV).symm
    have hcop_div : IsCoprime ((b * V₁) / g) (A_M ^ 2 * S_M) := by
      obtain ⟨u', hu'⟩ := (normalize_associated (EuclideanDomain.gcd (b * V₁) Q₂_mon)).symm
      refine ⟨EuclideanDomain.gcdA (b * V₁) Q₂_mon * (u' : F[X]),
        EuclideanDomain.gcdB (b * V₁) Q₂_mon * (u' : F[X]), mul_left_cancel₀ hg_mon.ne_zero ?_⟩
      have hab := EuclideanDomain.gcd_eq_gcd_ab (b * V₁) Q₂_mon
      calc g * (EuclideanDomain.gcdA (b * V₁) Q₂_mon * (u' : F[X]) * ((b * V₁) / g) +
            EuclideanDomain.gcdB (b * V₁) Q₂_mon * (u' : F[X]) * (A_M ^ 2 * S_M))
          = (g * ((b * V₁) / g) * EuclideanDomain.gcdA (b * V₁) Q₂_mon +
             g * (A_M ^ 2 * S_M) * EuclideanDomain.gcdB (b * V₁) Q₂_mon) * (u' : F[X]) := by ring
        _ = (b * V₁ * EuclideanDomain.gcdA (b * V₁) Q₂_mon +
             Q₂_mon * EuclideanDomain.gcdB (b * V₁) Q₂_mon) * (u' : F[X]) := by
            rw [← hbV_eq, ← hQ_eq]
        _ = EuclideanDomain.gcd (b * V₁) Q₂_mon * (u' : F[X]) := by rw [← hab]
        _ = g := hu'
        _ = g * 1 := (mul_one g).symm
    have hcomp_sq : (u : F[X]).comp (Polynomial.X ^ 2) =
        ((u : F[X]).map (frobeniusEquiv F 2).symm.toRingHom) ^ 2 := by
      ext k
      rw [coeff_comp_X_sq]
      rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · have he : Even (j + j) := ⟨j, rfl⟩
        have hdiv : (j + j) / 2 = j := by omega
        simp only [he, ↓reduceIte, hdiv]
        rw [← two_mul, coeff_sq_even, Polynomial.coeff_map]
        change (u : F[X]).coeff j =
          (frobeniusEquiv F 2) ((frobeniusEquiv F 2).symm ((u : F[X]).coeff j))
        exact ((frobeniusEquiv F 2).apply_symm_apply _).symm
      · have ho : ¬ Even (2 * j + 1) := by rintro ⟨m, hm⟩; omega
        simp only [ho, ↓reduceIte, coeff_sq_odd]
    set p := (u : F[X]).map (frobeniusEquiv F 2).symm.toRingHom
    rw [hcomp_sq]
    constructor
    · intro hdvd
      rw [hQ_eq, hbV_eq, mul_assoc] at hdvd
      have hd1 : A_M ^ 2 * S_M ∣ (b * V₁) / g * p ^ 2 := (mul_dvd_mul_iff_left hg_mon.ne_zero).mp hdvd
      have hd2 : A_M ^ 2 * S_M ∣ p ^ 2 := hcop_div.symm.dvd_of_dvd_mul_left hd1
      have hAM_dvd_p : A_M ∣ p := by
        have h1 : A_M ^ 2 ∣ p ^ 2 := (dvd_mul_right (A_M ^ 2) S_M).trans hd2
        obtain ⟨q, hq⟩ := h1
        have hq_sq : q = (polySqrt q) ^ 2 := by
          refine eq_sq_of_derivative_eq_zero ?_
          have hd0 : Polynomial.derivative (A_M ^ 2 * q) = 0 := by
            rw [← hq]; exact derivative_sq_eq_zero p
          rw [Polynomial.derivative_mul, derivative_sq_eq_zero, zero_mul, zero_add] at hd0
          exact (mul_eq_zero.mp hd0).resolve_left (pow_ne_zero 2 hAM.ne_zero)
        have hp_eq : p = A_M * polySqrt q := poly_sq_injective (by rw [mul_pow, ← hq_sq, hq])
        exact ⟨polySqrt q, hp_eq⟩
      obtain ⟨p', hp'⟩ := hAM_dvd_p
      rw [hp', mul_pow] at hd2
      have hSM_dvd : S_M ∣ p' ^ 2 := (mul_dvd_mul_iff_left (pow_ne_zero 2 hAM.ne_zero)).mp hd2
      obtain ⟨r, hr⟩ := dvd_of_squarefree_dvd_sq hSM_sqf hSM_dvd
      exact ⟨r, by rw [hp', hr, mul_assoc]⟩
    · rintro ⟨r, hr⟩
      rw [hQ_eq, hbV_eq, mul_assoc, hr]
      have hrew : (b * V₁) / g * (A_M * S_M * r) ^ 2 =
          (A_M ^ 2 * S_M) * ((b * V₁) / g * S_M * r ^ 2) := by ring
      rw [hrew]
      exact mul_dvd_mul_left g (dvd_mul_right _ _)
  -- Compute `Nat.card (ker S₁)` and deduce `finrank (ker S₁)` and `finrank (range S₁)`.
  have hcard_ker : Nat.card (LinearMap.ker S₁) = Fintype.card F ^ (ℓ - M) := by
    let Ktarget : Set F[X] := {p : F[X] | p.degree < (ℓ : ℕ) ∧ A_M * S_M ∣ p}
    let ψ : LinearMap.ker S₁ ≃ Ktarget :=
      { toFun := fun v ↦ ⟨(v.1.1 : F[X]).map (frobeniusEquiv F 2).symm.toRingHom, by
          refine ⟨?_, ((hker_iff v.1).mp v.2).2⟩
          rw [Polynomial.degree_lt_iff_coeff_zero]
          intro j hj
          rw [Polynomial.coeff_map,
            Polynomial.coeff_eq_zero_of_degree_lt
              (lt_of_lt_of_le (Polynomial.mem_degreeLT.mp v.1.1.2) (WithBot.coe_le_coe.mpr hj)),
            map_zero]⟩
        invFun := fun p ↦ ⟨(⟨p.1.map (frobeniusEquiv F 2).toRingHom, by
          rw [Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero]
          intro j hj
          rw [Polynomial.coeff_map,
            Polynomial.coeff_eq_zero_of_degree_lt
              (lt_of_lt_of_le p.2.1 (WithBot.coe_le_coe.mpr hj)),
            map_zero]⟩, 0), (hker_iff _).mpr ⟨rfl, by
          have hcomp : (p.1.map (frobeniusEquiv F 2).toRingHom).map
              (frobeniusEquiv F 2).symm.toRingHom = p.1 := by
            ext j
            rw [Polynomial.coeff_map, Polynomial.coeff_map]
            exact (frobeniusEquiv F 2).symm_apply_apply _
          change A_M * S_M ∣ (p.1.map (frobeniusEquiv F 2).toRingHom).map
              (frobeniusEquiv F 2).symm.toRingHom
          rw [hcomp]
          exact p.2.2⟩⟩
        left_inv := fun v ↦ Subtype.ext <| Prod.ext (Subtype.ext <| by
          ext j
          dsimp only
          rw [Polynomial.coeff_map, Polynomial.coeff_map]
          exact (frobeniusEquiv F 2).apply_symm_apply _) (((hker_iff v.1).mp v.2).1.symm)
        right_inv := fun p ↦ Subtype.ext <| by
          ext j
          dsimp only
          rw [Polynomial.coeff_map, Polynomial.coeff_map]
          exact (frobeniusEquiv F 2).symm_apply_apply _ }
    rw [Nat.card_congr ψ, Nat.card_coe_set_eq,
      ncard_degreeLT_dvd (hAM.mul hSM).ne_zero, Polynomial.natDegree_mul hAM.ne_zero hSM.ne_zero,
      Nat.card_eq_fintype_card]
  have hfinrank_ker : Module.finrank F (LinearMap.ker S₁) = ℓ - M := by
    have hpow : Fintype.card F ^ Module.finrank F (LinearMap.ker S₁) = Fintype.card F ^ (ℓ - M) := by
      rw [← hcard_ker, Module.natCard_eq_pow_finrank (K := F) (V := LinearMap.ker S₁),
        Nat.card_eq_fintype_card]
    exact Nat.pow_right_injective (Fintype.one_lt_card : 1 < Fintype.card F) hpow
  have hfinrank_V : Module.finrank F V = ℓ + D_w := by
    rw [Module.finrank_prod, (Polynomial.degreeLTEquiv F ℓ).finrank_eq,
      (Polynomial.degreeLTEquiv F D_w).finrank_eq, Module.finrank_fin_fun, Module.finrank_fin_fun]
  have hfinrank_range : Module.finrank F (LinearMap.range S₁) = min ℓ M + D_w := by
    have hrn := LinearMap.finrank_range_add_finrank_ker S₁
    rw [hfinrank_V, hfinrank_ker] at hrn
    omega
  -- Construct the constant RHS `w_const ∈ W` and inject our `(P, d)` set into `{v : V // S₁ v + S₂ v = w_const}`.
  set q₀ : F[X] := (b * V₁ * Polynomial.X ^ (2 * ℓ)) /ₘ Q₂_mon
  set r₀ : F[X] := (b * V₁ * Polynomial.X ^ (2 * ℓ)) %ₘ Q₂_mon
  set w_poly : F[X] := r₀ + polySqrt (Polynomial.derivative (b * h * (c₂⁻¹ • q₀)))
  have hw_mem : w_poly ∈ W := by
    rw [Polynomial.mem_degreeLT]
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
    · have h1 := Polynomial.degree_modByMonic_lt (b * V₁ * Polynomial.X ^ (2 * ℓ)) hQ₂_mon
      rw [Polynomial.degree_eq_natDegree hQ₂_mon.ne_zero, hQ₂_mon_deg] at h1
      exact lt_of_lt_of_le h1 (Nat.cast_le.mpr (by omega))
    · rw [Polynomial.degree_lt_iff_coeff_zero]
      intro j hj
      rw [coeff_polySqrt, Polynomial.coeff_derivative]
      have hq0_deg : q₀.degree ≤ ((d_b + V₁.natDegree + 2 * ℓ : ℕ) : WithBot ℕ) := by
        refine (Polynomial.degree_divByMonic_le _ Q₂_mon).trans ?_
        have hne : b * V₁ * (Polynomial.X : F[X]) ^ (2 * ℓ) ≠ 0 :=
          mul_ne_zero (mul_ne_zero hb.1.ne_zero hV₁) (pow_ne_zero _ Polynomial.X_ne_zero)
        rw [Polynomial.degree_eq_natDegree hne,
          Polynomial.natDegree_mul (mul_ne_zero hb.1.ne_zero hV₁) (pow_ne_zero _ Polynomial.X_ne_zero),
          Polynomial.natDegree_mul hb.1.ne_zero hV₁, hb.2, Polynomial.natDegree_X_pow]
      have hbh_deg : (b * h).degree ≤ ((d_b + h.natDegree : ℕ) : WithBot ℕ) := by
        by_cases hh0 : h = 0
        · simp [hh0]
        · rw [Polynomial.degree_eq_natDegree (mul_ne_zero hb.1.ne_zero hh0),
            Polynomial.natDegree_mul hb.1.ne_zero hh0, hb.2]
      have htot : (b * h * (c₂⁻¹ • q₀)).degree < ((2 * j + 1 : ℕ) : WithBot ℕ) := by
        refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _) ?_
        have h1 : (c₂⁻¹ • q₀).degree ≤ ((d_b + V₁.natDegree + 2 * ℓ : ℕ) : WithBot ℕ) :=
          (Polynomial.degree_smul_le _ _).trans hq0_deg
        have h2 : (b * h).degree + (c₂⁻¹ • q₀).degree ≤
            ((d_b + h.natDegree + (d_b + V₁.natDegree + 2 * ℓ) : ℕ) : WithBot ℕ) := by
          rw [Nat.cast_add]; exact add_le_add hbh_deg h1
        exact lt_of_le_of_lt h2 (Nat.cast_lt.mpr (by omega))
      rw [Polynomial.coeff_eq_zero_of_degree_lt htot, zero_mul, map_zero]
  let w_const : W := ⟨w_poly, hw_mem⟩
  set Sol : Set (F[X] × F[X]) :=
    {pd | pd.1 ∈ monicOfDegree F ℓ ∧ pd.2 ∈ monicOfDegree F d_d ∧
      b * V₁ * pd.1 ^ 2 + pd.2 * Q₂ = polySqrt (Polynomial.derivative (b * pd.2 * h))}
  have hSol_fin : Sol.Finite :=
    ((monicOfDegree_finite ℓ).prod (monicOfDegree_finite d_d)).subset fun _ h ↦ ⟨h.1, h.2.1⟩
  have hV_fin : Finite V := by
    have : Finite (Polynomial.degreeLT F ℓ) :=
      Finite.of_equiv _ (Polynomial.degreeLTEquiv F ℓ).symm.toEquiv
    have : Finite (Polynomial.degreeLT F D_w) :=
      Finite.of_equiv _ (Polynomial.degreeLTEquiv F D_w).symm.toEquiv
    infer_instance
  -- Build the injection `Sol → {v : V // S₁ v + S₂ v = w_const}`.
  let emb : Sol → {v : V // S₁ v + S₂ v = w_const} := fun ⟨⟨P, d⟩, hP, hd, hcross⟩ ↦
    let p₀ : F[X] := P - Polynomial.X ^ ℓ
    let u₀ : F[X] := p₀.map (frobeniusEquiv F 2).toRingHom
    have hp₀_deg : p₀.degree < (ℓ : WithBot ℕ) := by
      have hdeg_P : P.degree = (ℓ : WithBot ℕ) := by
        rw [Polynomial.degree_eq_natDegree hP.1.ne_zero, hP.2]
      have hdeg_X : (Polynomial.X ^ ℓ : F[X]).degree = (ℓ : WithBot ℕ) := Polynomial.degree_X_pow ℓ
      rw [← hdeg_P]
      exact Polynomial.degree_sub_lt_left (hdeg_P.trans hdeg_X.symm) hP.1.ne_zero
        (by rw [hP.1.leadingCoeff, (Polynomial.monic_X_pow ℓ).leadingCoeff])
    have hu₀_mem : u₀ ∈ Polynomial.degreeLT F ℓ := by
      rw [Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero]
      intro j hj
      rw [Polynomial.coeff_map,
        Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hp₀_deg (WithBot.coe_le_coe.mpr hj)),
        map_zero]
    have hP2_eq : P ^ 2 = Polynomial.X ^ (2 * ℓ) + u₀.comp (Polynomial.X ^ 2) := by
      have hP_eq : P = Polynomial.X ^ ℓ + p₀ := by dsimp only [p₀]; rw [add_sub_cancel]
      rw [hP_eq, add_pow_char _ _ 2, ← pow_mul, mul_comm ℓ 2]
      congr 1
      ext k
      rw [coeff_comp_X_sq]
      rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · have he : Even (j + j) := ⟨j, rfl⟩
        have hdiv : (j + j) / 2 = j := by omega
        simp only [he, ↓reduceIte, hdiv]
        rw [← two_mul, coeff_sq_even, Polynomial.coeff_map]
        rfl
      · have ho : ¬ Even (2 * j + 1) := by rintro ⟨m, hm⟩; omega
        simp only [ho, ↓reduceIte, coeff_sq_odd]
    let q_U : F[X] := (b * V₁ * P ^ 2) /ₘ Q₂_mon
    let r_U : F[X] := (b * V₁ * P ^ 2) %ₘ Q₂_mon
    let w₀ : F[X] := c₂ • d - q_U
    have hqU_eq : q_U = q₀ + (b * V₁ * u₀.comp (Polynomial.X ^ 2)) /ₘ Q₂_mon := by
      dsimp only [q_U, q₀]
      rw [hP2_eq, mul_add, hdiv_add]
    have hrU_eq : r_U = r₀ + (b * V₁ * u₀.comp (Polynomial.X ^ 2)) %ₘ Q₂_mon := by
      dsimp only [r_U, r₀]
      rw [hP2_eq, mul_add, hmod_add]
    have hd_eq : d = c₂⁻¹ • (q_U + w₀) := by
      dsimp only [w₀]
      rw [add_sub_cancel, ← mul_smul, inv_mul_cancel₀ hc₂, one_smul]
    have hw₀_mul : w₀ * Q₂_mon = r_U + polySqrt (Polynomial.derivative (b * d * h)) := by
      have hdiv_id : r_U + Q₂_mon * q_U = b * V₁ * P ^ 2 :=
        Polynomial.modByMonic_add_div (b * V₁ * P ^ 2) Q₂_mon
      have hdQ : d * Q₂ = (c₂ • d) * Q₂_mon := by
        rw [hQ₂_eq_C, Polynomial.smul_eq_C_mul]; ring
      have h2 : q_U * Q₂_mon = b * V₁ * P ^ 2 + r_U := by
        have h3 := congrArg (· + r_U) hdiv_id
        rw [mul_comm Q₂_mon q_U, add_comm r_U (q_U * Q₂_mon), add_assoc,
          CharTwo.add_self_eq_zero, add_zero] at h3
        exact h3
      dsimp only [w₀]
      rw [sub_mul, ← hdQ, CharTwo.sub_eq_add, h2, ← add_assoc, add_comm (d * Q₂), hcross, add_comm]
    have hw₀_mem : w₀ ∈ Polynomial.degreeLT F D_w := by
      rw [Polynomial.mem_degreeLT]
      by_cases hw0 : w₀ = 0
      · simp [hw0]
      · have hsqrt_deg : (polySqrt (Polynomial.derivative (b * d * h))).degree <
            (D_rem : WithBot ℕ) := by
          rw [Polynomial.degree_lt_iff_coeff_zero]
          intro j hj
          rw [coeff_polySqrt, Polynomial.coeff_derivative]
          have hbdh_deg : (b * d * h).degree < ((2 * j + 1 : ℕ) : WithBot ℕ) := by
            by_cases hh0 : h = 0
            · rw [hh0, mul_zero, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
            · rw [Polynomial.degree_eq_natDegree (mul_ne_zero (mul_ne_zero hb.1.ne_zero hd.1.ne_zero) hh0),
                Polynomial.natDegree_mul (mul_ne_zero hb.1.ne_zero hd.1.ne_zero) hh0,
                Polynomial.natDegree_mul hb.1.ne_zero hd.1.ne_zero, hb.2, hd.2, Nat.cast_lt]
              omega
          rw [Polynomial.coeff_eq_zero_of_degree_lt hbdh_deg, zero_mul, map_zero]
        have hrU_deg : r_U.degree < (k₂ : WithBot ℕ) := by
          have h1 := Polynomial.degree_modByMonic_lt (b * V₁ * P ^ 2) hQ₂_mon
          rwa [Polynomial.degree_eq_natDegree hQ₂_mon.ne_zero, hQ₂_mon_deg] at h1
        have hmul_lt : (w₀ * Q₂_mon).degree < ((max k₂ D_rem : ℕ) : WithBot ℕ) := by
          rw [hw₀_mul]
          refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
          · exact lt_of_lt_of_le hrU_deg (WithBot.coe_le_coe.mpr (le_max_left _ _))
          · exact lt_of_lt_of_le hsqrt_deg (WithBot.coe_le_coe.mpr (le_max_right _ _))
        rw [Polynomial.degree_eq_natDegree (mul_ne_zero hw0 hQ₂_mon.ne_zero),
          Polynomial.natDegree_mul hw0 hQ₂_mon.ne_zero, hQ₂_mon_deg, Nat.cast_lt] at hmul_lt
        rw [Polynomial.degree_eq_natDegree hw0, Nat.cast_lt]
        omega
    ⟨(⟨u₀, hu₀_mem⟩, ⟨w₀, hw₀_mem⟩), Subtype.ext <| by
      change (b * V₁ * u₀.comp (Polynomial.X ^ 2)) %ₘ Q₂_mon + w₀ * Q₂_mon +
        polySqrt (Polynomial.derivative (b * h * (c₂⁻¹ •
          ((b * V₁ * u₀.comp (Polynomial.X ^ 2)) /ₘ Q₂_mon + w₀)))) = w_poly
      have hsqrt_split : polySqrt (Polynomial.derivative (b * d * h)) =
          polySqrt (Polynomial.derivative (b * h * (c₂⁻¹ • q₀))) +
          polySqrt (Polynomial.derivative (b * h * (c₂⁻¹ •
            ((b * V₁ * u₀.comp (Polynomial.X ^ 2)) /ₘ Q₂_mon + w₀)))) := by
        have hbdh : b * d * h = b * h * (c₂⁻¹ • q₀) +
            b * h * (c₂⁻¹ • ((b * V₁ * u₀.comp (Polynomial.X ^ 2)) /ₘ Q₂_mon + w₀)) := by
          rw [hd_eq, hqU_eq, add_assoc, smul_add]
          ring
        rw [hbdh, map_add, polySqrt_add]
      rw [hw₀_mul, hrU_eq, hsqrt_split]
      dsimp only [w_poly]
      have hcancel1 : (b * V₁ * u₀.comp (Polynomial.X ^ 2)) %ₘ Q₂_mon +
          (r₀ + (b * V₁ * u₀.comp (Polynomial.X ^ 2)) %ₘ Q₂_mon) = r₀ := by
        rw [add_comm r₀, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
      have hcancel2 : polySqrt (Polynomial.derivative (b * h * (c₂⁻¹ •
            ((b * V₁ * u₀.comp (Polynomial.X ^ 2)) /ₘ Q₂_mon + w₀)))) +
          polySqrt (Polynomial.derivative (b * h * (c₂⁻¹ •
            ((b * V₁ * u₀.comp (Polynomial.X ^ 2)) /ₘ Q₂_mon + w₀)))) = 0 :=
        CharTwo.add_self_eq_zero _
      calc (b * V₁ * u₀.comp (Polynomial.X ^ 2)) %ₘ Q₂_mon +
            (r₀ + (b * V₁ * u₀.comp (Polynomial.X ^ 2)) %ₘ Q₂_mon +
              (polySqrt (Polynomial.derivative (b * h * (c₂⁻¹ • q₀))) +
                polySqrt (Polynomial.derivative (b * h * (c₂⁻¹ •
                  ((b * V₁ * u₀.comp (Polynomial.X ^ 2)) /ₘ Q₂_mon + w₀)))))) +
            polySqrt (Polynomial.derivative (b * h * (c₂⁻¹ •
              ((b * V₁ * u₀.comp (Polynomial.X ^ 2)) /ₘ Q₂_mon + w₀))))
          = ((b * V₁ * u₀.comp (Polynomial.X ^ 2)) %ₘ Q₂_mon +
              (r₀ + (b * V₁ * u₀.comp (Polynomial.X ^ 2)) %ₘ Q₂_mon)) +
            polySqrt (Polynomial.derivative (b * h * (c₂⁻¹ • q₀))) +
            (polySqrt (Polynomial.derivative (b * h * (c₂⁻¹ •
                ((b * V₁ * u₀.comp (Polynomial.X ^ 2)) /ₘ Q₂_mon + w₀)))) +
              polySqrt (Polynomial.derivative (b * h * (c₂⁻¹ •
                ((b * V₁ * u₀.comp (Polynomial.X ^ 2)) /ₘ Q₂_mon + w₀))))) := by abel
        _ = r₀ + polySqrt (Polynomial.derivative (b * h * (c₂⁻¹ • q₀))) := by
            rw [hcancel1, hcancel2, add_zero]⟩
  have hemb_inj : Function.Injective emb := by
    rintro ⟨⟨P₁, d₁⟩, hP₁, hd₁, hcr₁⟩ ⟨⟨P₂, d₂⟩, hP₂, hd₂, hcr₂⟩ heq
    have hv : (emb ⟨(P₁, d₁), hP₁, hd₁, hcr₁⟩).1 = (emb ⟨(P₂, d₂), hP₂, hd₂, hcr₂⟩).1 :=
      congrArg Subtype.val heq
    have hu_eq : (P₁ - Polynomial.X ^ ℓ).map (frobeniusEquiv F 2).toRingHom =
        (P₂ - Polynomial.X ^ ℓ).map (frobeniusEquiv F 2).toRingHom :=
      congrArg (fun x : V ↦ (x.1 : F[X])) hv
    have hP_eq : P₁ = P₂ := sub_left_inj.mp
      (Polynomial.map_injective _ (frobeniusEquiv F 2).injective hu_eq)
    subst hP_eq
    have hw_eq : c₂ • d₁ - (b * V₁ * P₁ ^ 2) /ₘ Q₂_mon = c₂ • d₂ - (b * V₁ * P₁ ^ 2) /ₘ Q₂_mon :=
      congrArg (fun x : V ↦ (x.2 : F[X])) hv
    have hd_eq : d₁ = d₂ := smul_right_injective F[X] hc₂ (sub_left_inj.mp hw_eq)
    subst hd_eq
    rfl
  have hcard_le : Nat.card Sol ≤ Nat.card {v : V // S₁ v + S₂ v = w_const} :=
    Nat.card_le_card_of_injective emb hemb_inj
  have hker_bound := card_fiber_linear_add_frobInv_semilinear_le S₁ S₂ w_const
  rw [hfinrank_ker, hfinrank_range] at hker_bound
  rw [← Nat.card_coe_set_eq]
  exact hcard_le.trans hker_bound

end BoundVI

end ChowlaAndTwinPrimeOverFqT
end
