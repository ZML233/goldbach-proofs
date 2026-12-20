import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleRedM1

/- RedT3 -/
section
/-
Adapted from Zach Conn, char2-chowla-twin-primes, db019c0,
lean/New/TwinPrimes/SymmetricVaughan.lean. Copyright (c) 2026 Zach Conn, Apache-2.0.
For the source notices see SignBStatements.lean. License in the repository LICENSE.
Reorganized for the pinned compiler and library, with bounds uniform in the shift.
-/

namespace ChowlaAndTwinPrimeOverFqT

open Filter Submonoid UniqueFactorizationMonoid
open scoped Classical Polynomial



section MainTermT3AndRegion4A

variable {F : Type*} [Field F] [Finite F]

/-- Local 2-variable arithmetic function
`f_T3(a, c) = 1_{gcd(a, c) ∣ h} μ(a) μ(c) ‖gcd(a, c)‖ / (‖a‖ * ‖c‖)`. -/
noncomputable def fT3 (h a c : F[X]) : ℝ :=
  if EuclideanDomain.gcd a c ∣ h then
    (moebius a : ℝ) * (moebius c : ℝ) * ‖EuclideanDomain.gcd a c‖ / (‖a‖ * ‖c‖)
  else 0

/-- Degree-`(da, dc)` sum `b_T3(da, dc) = ∑_{a ∈ ℳ_da, c ∈ ℳ_dc} f_T3(a, c)`. -/
noncomputable def bT3 (h : F[X]) (da dc : ℕ) : ℝ :=
  ∑ a ∈ (monicOfDegree_finite (F := F) da).toFinset,
    ∑ c ∈ (monicOfDegree_finite (F := F) dc).toFinset, fT3 h a c

/-- 2-variable Dirichlet convolution
`k_T3(m₁, m₂) = ∑_{a ∣ m₁, c ∣ m₂} f_T3(a, c) / (‖m₁ / a‖ * ‖m₂ / c‖)`. -/
noncomputable def kT3 (h m₁ m₂ : F[X]) : ℝ :=
  ∑ a ∈ monicDivisors m₁, ∑ c ∈ monicDivisors m₂, fT3 h a c / (‖m₁ / a‖ * ‖m₂ / c‖)

/-- Cumulative 2D sum `K_T3(d₁, d₂) = ∑_{m₁ ∈ ℳ_{d₁}, m₂ ∈ ℳ_{d₂}} k_T3(m₁, m₂)`. -/
noncomputable def KT3 (h : F[X]) (d₁ d₂ : ℕ) : ℝ :=
  ∑ m₁ ∈ (monicOfDegree_finite (F := F) d₁).toFinset,
    ∑ m₂ ∈ (monicOfDegree_finite (F := F) d₂).toFinset, kT3 h m₁ m₂

omit [Finite F] in
lemma associated_gcd_comm (a c : F[X]) :
    Associated (EuclideanDomain.gcd a c) (EuclideanDomain.gcd c a) :=
  associated_of_dvd_dvd
    (EuclideanDomain.dvd_gcd (EuclideanDomain.gcd_dvd_right a c)
      (EuclideanDomain.gcd_dvd_left a c))
    (EuclideanDomain.dvd_gcd (EuclideanDomain.gcd_dvd_right c a)
      (EuclideanDomain.gcd_dvd_left c a))

lemma norm_eq_of_associated {x y : F[X]} (hxy : Associated x y) : ‖x‖ = ‖y‖ := by
  by_cases hx : x = 0
  · subst hx
    obtain ⟨u, hu⟩ := hxy
    have hy : y = 0 := by simpa using hu.symm
    subst hy; rfl
  · have hy : y ≠ 0 := by
      intro hy0
      subst hy0
      obtain ⟨u, hu⟩ := hxy.symm
      exact hx (by simpa using hu.symm)
    rw [norm_eq_pow_natDegree hx, norm_eq_pow_natDegree hy]
    congr 1
    exact le_antisymm (Polynomial.natDegree_le_of_dvd hxy.dvd hy)
      (Polynomial.natDegree_le_of_dvd hxy.symm.dvd hx)

lemma fT3_symm (h a c : F[X]) : fT3 h a c = fT3 h c a := by
  have hassoc := associated_gcd_comm a c
  have hdvd_iff : EuclideanDomain.gcd a c ∣ h ↔ EuclideanDomain.gcd c a ∣ h :=
    ⟨fun h1 ↦ hassoc.symm.dvd.trans h1, fun h2 ↦ hassoc.dvd.trans h2⟩
  rw [fT3, fT3]
  by_cases h1 : EuclideanDomain.gcd a c ∣ h
  · simp only [h1, hdvd_iff.mp h1, ↓reduceIte, norm_eq_of_associated hassoc]
    ring
  · simp only [h1, mt hdvd_iff.mpr h1, ↓reduceIte]

lemma kT3_symm (h m₁ m₂ : F[X]) : kT3 h m₁ m₂ = kT3 h m₂ m₁ := by
  rw [kT3, kT3, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  rw [fT3_symm h a c, mul_comm ‖m₁ / a‖ ‖m₂ / c‖]

lemma KT3_symm (h : F[X]) (d₁ d₂ : ℕ) : KT3 h d₁ d₂ = KT3 h d₂ d₁ := by
  rw [KT3, KT3, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m₂ _ ↦ Finset.sum_congr rfl fun m₁ _ ↦ kT3_symm h m₁ m₂

lemma KT3_eq_sum_bT3 (h : F[X]) (d₁ d₂ : ℕ) :
    KT3 h d₁ d₂ = ∑ k₁ ∈ Finset.range (d₁ + 1), ∑ k₂ ∈ Finset.range (d₂ + 1), bT3 h k₁ k₂ := by
  rw [KT3]
  -- Expand the inner `m₂` sum first, then the outer `m₁` sum
  have h1 : ∀ m₁ : F[X],
      ∑ m₂ ∈ (monicOfDegree_finite (F := F) d₂).toFinset, kT3 h m₁ m₂ =
        ∑ k₂ ∈ Finset.range (d₂ + 1),
          ∑ c ∈ (monicOfDegree_finite (F := F) k₂).toFinset,
            ∑ a ∈ monicDivisors m₁, fT3 h a c / ‖m₁ / a‖ := by
    intro m₁
    have hswap : ∀ m₂ : F[X], kT3 h m₁ m₂ =
        ∑ c ∈ monicDivisors m₂, (∑ a ∈ monicDivisors m₁, fT3 h a c / ‖m₁ / a‖) / ‖m₂ / c‖ := by
      intro m₂
      rw [kT3, Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun a _ ↦ by ring
    simp_rw [hswap]
    rw [sum_monicOfDegree_sum_monicDivisors d₂
      (fun c b₂ ↦ (∑ a ∈ monicDivisors m₁, fT3 h a c / ‖m₁ / a‖) / ‖b₂‖)]
    refine Finset.sum_congr rfl fun k₂ _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    have hqpos : (0 : ℝ) < (Nat.card F : ℝ) ^ (d₂ - k₂) :=
      pow_pos (Nat.cast_pos.mpr Nat.card_pos) _
    have hb : ∀ b₂ ∈ (monicOfDegree_finite (F := F) (d₂ - k₂)).toFinset,
        (∑ a ∈ monicDivisors m₁, fT3 h a c / ‖m₁ / a‖) / ‖b₂‖ =
          (∑ a ∈ monicDivisors m₁, fT3 h a c / ‖m₁ / a‖) / (Nat.card F : ℝ) ^ (d₂ - k₂) := by
      intro b₂ hb₂
      rw [Set.Finite.mem_toFinset] at hb₂
      rw [norm_eq_pow_natDegree hb₂.1.ne_zero, hb₂.2]
    rw [Finset.sum_congr rfl hb, Finset.sum_const, nsmul_eq_mul, card_monicOfDegree_toFinset,
      Nat.cast_pow]
    field_simp [hqpos.ne']
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∑ k₂ ∈ Finset.range (d₂ + 1),
      ∑ m₁ ∈ (monicOfDegree_finite (F := F) d₁).toFinset,
        ∑ c ∈ (monicOfDegree_finite (F := F) k₂).toFinset,
          ∑ a ∈ monicDivisors m₁, fT3 h a c / ‖m₁ / a‖ =
      ∑ k₂ ∈ Finset.range (d₂ + 1), ∑ k₁ ∈ Finset.range (d₁ + 1), bT3 h k₁ k₂ := by
    refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
    rw [Finset.sum_comm]
    have h3 : ∀ c ∈ (monicOfDegree_finite (F := F) k₂).toFinset,
        ∑ m₁ ∈ (monicOfDegree_finite (F := F) d₁).toFinset,
          ∑ a ∈ monicDivisors m₁, fT3 h a c / ‖m₁ / a‖ =
        ∑ k₁ ∈ Finset.range (d₁ + 1),
          ∑ a ∈ (monicOfDegree_finite (F := F) k₁).toFinset, fT3 h a c := by
      intro c _
      rw [sum_monicOfDegree_sum_monicDivisors d₁ (fun a b₁ ↦ fT3 h a c / ‖b₁‖)]
      refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
      have hqpos : (0 : ℝ) < (Nat.card F : ℝ) ^ (d₁ - k₁) :=
        pow_pos (Nat.cast_pos.mpr Nat.card_pos) _
      have hb : ∀ b₁ ∈ (monicOfDegree_finite (F := F) (d₁ - k₁)).toFinset,
          fT3 h a c / ‖b₁‖ = fT3 h a c / (Nat.card F : ℝ) ^ (d₁ - k₁) := by
        intro b₁ hb₁
        rw [Set.Finite.mem_toFinset] at hb₁
        rw [norm_eq_pow_natDegree hb₁.1.ne_zero, hb₁.2]
      rw [Finset.sum_congr rfl hb, Finset.sum_const, nsmul_eq_mul, card_monicOfDegree_toFinset,
        Nat.cast_pow]
      field_simp [hqpos.ne']
    rw [Finset.sum_congr rfl h3, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [bT3, Finset.sum_comm]
  rw [h2, Finset.sum_comm]

omit [Finite F] in
lemma associated_gcd_mul_of_isRelPrime {u₁ v₁ u₂ v₂ : F[X]}
    (hrel : IsRelPrime (u₁ * u₂) (v₁ * v₂)) :
    Associated (EuclideanDomain.gcd (u₁ * v₁) (u₂ * v₂))
      (EuclideanDomain.gcd u₁ u₂ * EuclideanDomain.gcd v₁ v₂) := by
  set gu := EuclideanDomain.gcd u₁ u₂
  set gv := EuclideanDomain.gcd v₁ v₂
  set g := EuclideanDomain.gcd (u₁ * v₁) (u₂ * v₂)
  have h1 : gu * gv ∣ g :=
    EuclideanDomain.dvd_gcd
      (mul_dvd_mul (EuclideanDomain.gcd_dvd_left u₁ u₂) (EuclideanDomain.gcd_dvd_left v₁ v₂))
      (mul_dvd_mul (EuclideanDomain.gcd_dvd_right u₁ u₂) (EuclideanDomain.gcd_dvd_right v₁ v₂))
  have h2 : g ∣ gu * gv := by
    have hgu_rel : IsRelPrime (EuclideanDomain.gcd g u₁) (EuclideanDomain.gcd g v₁) :=
      ((hrel.of_dvd_left (dvd_mul_right u₁ u₂)).of_dvd_right (dvd_mul_right v₁ v₂)).of_dvd_left
        (EuclideanDomain.gcd_dvd_right g u₁) |>.of_dvd_right (EuclideanDomain.gcd_dvd_right g v₁)
    -- Show `g ∣ u₁ * v₁` and `g ∣ u₂ * v₂` imply `gcd g u₁ ∣ gu` and `gcd g v₁ ∣ gv`
    have hu1v1_rel : IsRelPrime u₁ v₁ :=
      (hrel.of_dvd_left (dvd_mul_right u₁ u₂)).of_dvd_right (dvd_mul_right v₁ v₂)
    have hu1v2_rel : IsRelPrime u₁ v₂ :=
      (hrel.of_dvd_left (dvd_mul_right u₁ u₂)).of_dvd_right (dvd_mul_left v₂ v₁)
    have hu2v1_rel : IsRelPrime u₂ v₁ :=
      (hrel.of_dvd_left (dvd_mul_left u₂ u₁)).of_dvd_right (dvd_mul_right v₁ v₂)
    obtain ⟨s, t, hst⟩ := isCoprime_iff_isRelPrime_poly.mpr hu1v1_rel
    have hgu1 : EuclideanDomain.gcd g u₁ ∣ gu := by
      refine EuclideanDomain.dvd_gcd (EuclideanDomain.gcd_dvd_right g u₁) ?_
      have h_dvd_u2v2 : EuclideanDomain.gcd g u₁ ∣ u₂ * v₂ :=
        (EuclideanDomain.gcd_dvd_left g u₁).trans (EuclideanDomain.gcd_dvd_right _ _)
      have hcop : IsRelPrime (EuclideanDomain.gcd g u₁) v₂ :=
        hu1v2_rel.of_dvd_left (EuclideanDomain.gcd_dvd_right g u₁)
      exact hcop.dvd_of_dvd_mul_right h_dvd_u2v2
    have hgv1 : EuclideanDomain.gcd g v₁ ∣ gv := by
      refine EuclideanDomain.dvd_gcd (EuclideanDomain.gcd_dvd_right g v₁) ?_
      have h_dvd_u2v2 : EuclideanDomain.gcd g v₁ ∣ u₂ * v₂ :=
        (EuclideanDomain.gcd_dvd_left g v₁).trans (EuclideanDomain.gcd_dvd_right _ _)
      have hcop : IsRelPrime (EuclideanDomain.gcd g v₁) u₂ :=
        hu2v1_rel.symm.of_dvd_left (EuclideanDomain.gcd_dvd_right g v₁)
      exact hcop.dvd_of_dvd_mul_left h_dvd_u2v2
    -- And `g ∣ gcd g u₁ * gcd g v₁` since `g ∣ u₁ * v₁` and `s * u₁ + t * v₁ = 1`
    have hg_dvd : g ∣ EuclideanDomain.gcd g u₁ * EuclideanDomain.gcd g v₁ := by
      have ha_eq : EuclideanDomain.gcd g u₁ =
          g * EuclideanDomain.gcdA g u₁ + u₁ * EuclideanDomain.gcdB g u₁ :=
        EuclideanDomain.gcd_eq_gcd_ab g u₁
      have hb_eq : EuclideanDomain.gcd g v₁ =
          g * EuclideanDomain.gcdA g v₁ + v₁ * EuclideanDomain.gcdB g v₁ :=
        EuclideanDomain.gcd_eq_gcd_ab g v₁
      have hgu1_dvd : g ∣ EuclideanDomain.gcd g u₁ * EuclideanDomain.gcd g v₁ := by
        rw [ha_eq, hb_eq]
        have hmul : (g * EuclideanDomain.gcdA g u₁ + u₁ * EuclideanDomain.gcdB g u₁) *
              (g * EuclideanDomain.gcdA g v₁ + v₁ * EuclideanDomain.gcdB g v₁) =
            g * (g * EuclideanDomain.gcdA g u₁ * EuclideanDomain.gcdA g v₁ +
              EuclideanDomain.gcdA g u₁ * v₁ * EuclideanDomain.gcdB g v₁ +
              u₁ * EuclideanDomain.gcdB g u₁ * EuclideanDomain.gcdA g v₁) +
            (u₁ * v₁) * (EuclideanDomain.gcdB g u₁ * EuclideanDomain.gcdB g v₁) := by ring
        rw [hmul]
        exact dvd_add (dvd_mul_right g _)
          ((EuclideanDomain.gcd_dvd_left (u₁ * v₁) (u₂ * v₂)).trans (dvd_mul_right _ _))
      exact hgu1_dvd
    exact hg_dvd.trans (mul_dvd_mul hgu1 hgv1)
  exact associated_of_dvd_dvd h2 h1

lemma fT3_one_one (h : F[X]) : fT3 h 1 1 = 1 := by
  have hg : Associated (EuclideanDomain.gcd (1 : F[X]) 1) 1 :=
    associated_of_dvd_dvd (EuclideanDomain.gcd_dvd_left 1 1)
      (EuclideanDomain.dvd_gcd (dvd_refl 1) (dvd_refl 1))
  have hdvd : EuclideanDomain.gcd (1 : F[X]) 1 ∣ h := hg.dvd.trans (one_dvd h)
  simp only [fT3, hdvd, ↓reduceIte, moebius_one, norm_eq_of_associated hg,
    norm_eq_pow_natDegree one_ne_zero, Polynomial.natDegree_one, pow_zero]
  norm_num

lemma fT3_mul_of_isRelPrime (h : F[X]) {u₁ v₁ u₂ v₂ : F[X]}
    (hu₁ : u₁ ≠ 0) (hv₁ : v₁ ≠ 0) (hu₂ : u₂ ≠ 0) (hv₂ : v₂ ≠ 0)
    (hrel : IsRelPrime (u₁ * u₂) (v₁ * v₂)) :
    fT3 h (u₁ * v₁) (u₂ * v₂) = fT3 h u₁ u₂ * fT3 h v₁ v₂ := by
  have hrel1 : IsRelPrime u₁ v₁ :=
    (hrel.of_dvd_left (dvd_mul_right u₁ u₂)).of_dvd_right (dvd_mul_right v₁ v₂)
  have hrel2 : IsRelPrime u₂ v₂ :=
    (hrel.of_dvd_left (dvd_mul_left u₂ u₁)).of_dvd_right (dvd_mul_left v₂ v₁)
  have hassoc := associated_gcd_mul_of_isRelPrime hrel
  set gu := EuclideanDomain.gcd u₁ u₂
  set gv := EuclideanDomain.gcd v₁ v₂
  have hgu_ne : gu ≠ 0 := fun h0 ↦ hu₁ (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_left u₁ u₂))
  have hgv_ne : gv ≠ 0 := fun h0 ↦ hv₁ (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_left v₁ v₂))
  have hguv_rel : IsRelPrime gu gv :=
    (hrel1.of_dvd_left (EuclideanDomain.gcd_dvd_left u₁ u₂)).of_dvd_right
      (EuclideanDomain.gcd_dvd_left v₁ v₂)
  have hdvd_iff : EuclideanDomain.gcd (u₁ * v₁) (u₂ * v₂) ∣ h ↔ gu ∣ h ∧ gv ∣ h := by
    constructor
    · intro hd
      have hmul : gu * gv ∣ h := hassoc.symm.dvd.trans hd
      exact ⟨(dvd_mul_right gu gv).trans hmul, (dvd_mul_left gv gu).trans hmul⟩
    · rintro ⟨h1, h2⟩
      exact hassoc.dvd.trans ((isCoprime_iff_isRelPrime_poly.mpr hguv_rel).mul_dvd h1 h2)
  rw [fT3, fT3, fT3]
  change (if EuclideanDomain.gcd (u₁ * v₁) (u₂ * v₂) ∣ h then _ else 0) =
    (if gu ∣ h then (moebius u₁ : ℝ) * (moebius u₂ : ℝ) * ‖gu‖ / (‖u₁‖ * ‖u₂‖) else 0) *
    (if gv ∣ h then (moebius v₁ : ℝ) * (moebius v₂ : ℝ) * ‖gv‖ / (‖v₁‖ * ‖v₂‖) else 0)
  by_cases h1 : gu ∣ h <;> by_cases h2 : gv ∣ h
  · simp only [hdvd_iff.mpr ⟨h1, h2⟩, h1, h2, ↓reduceIte,
      hrel1.moebius_mul, hrel2.moebius_mul, norm_eq_of_associated hassoc,
      norm_mul_of_ne_zero hgu_ne hgv_ne, norm_mul_of_ne_zero hu₁ hv₁,
      norm_mul_of_ne_zero hu₂ hv₂]
    push_cast
    ring
  · simp only [mt hdvd_iff.mp (by tauto), h1, h2, ↓reduceIte, mul_zero]
  · simp only [mt hdvd_iff.mp (by tauto), h1, h2, ↓reduceIte, zero_mul]
  · simp only [mt hdvd_iff.mp (by tauto), h1, h2, ↓reduceIte, zero_mul]

lemma kT3_one_one (h : F[X]) : kT3 h 1 1 = 1 := by
  rw [kT3, monicDivisors_one, Finset.sum_singleton, Finset.sum_singleton,
    EuclideanDomain.div_self one_ne_zero, fT3_one_one,
    norm_eq_pow_natDegree one_ne_zero, Polynomial.natDegree_one, pow_zero]
  norm_num

set_option maxHeartbeats 2000000 in
lemma kT3_mul_of_isRelPrime (h : F[X]) {a₁ b₁ a₂ b₂ : F[X]}
    (ha₁ : a₁.Monic) (hb₁ : b₁.Monic) (ha₂ : a₂.Monic) (hb₂ : b₂.Monic)
    (hrel : IsRelPrime (a₁ * a₂) (b₁ * b₂)) :
    kT3 h (a₁ * b₁) (a₂ * b₂) = kT3 h a₁ a₂ * kT3 h b₁ b₂ := by
  have hrel1 : IsRelPrime a₁ b₁ :=
    (hrel.of_dvd_left (dvd_mul_right a₁ a₂)).of_dvd_right (dvd_mul_right b₁ b₂)
  have hrel2 : IsRelPrime a₂ b₂ :=
    (hrel.of_dvd_left (dvd_mul_left a₂ a₁)).of_dvd_right (dvd_mul_left b₂ b₁)
  rw [kT3, kT3, kT3, sum_monicDivisors_mul_of_isRelPrime ha₁ hb₁ hrel1]
  have hinner : ∀ u₁ ∈ monicDivisors a₁, ∀ v₁ ∈ monicDivisors b₁,
      ∑ c ∈ monicDivisors (a₂ * b₂),
        fT3 h (u₁ * v₁) c / (‖a₁ * b₁ / (u₁ * v₁)‖ * ‖a₂ * b₂ / c‖) =
      ∑ u₂ ∈ monicDivisors a₂, ∑ v₂ ∈ monicDivisors b₂,
        (fT3 h u₁ u₂ / (‖a₁ / u₁‖ * ‖a₂ / u₂‖)) *
        (fT3 h v₁ v₂ / (‖b₁ / v₁‖ * ‖b₂ / v₂‖)) := by
    intro u₁ hu₁ v₁ hv₁
    rw [sum_monicDivisors_mul_of_isRelPrime ha₂ hb₂ hrel2]
    refine Finset.sum_congr rfl fun u₂ hu₂ ↦ Finset.sum_congr rfl fun v₂ hv₂ ↦ ?_
    rw [mem_monicDivisors ha₁.ne_zero] at hu₁
    rw [mem_monicDivisors hb₁.ne_zero] at hv₁
    rw [mem_monicDivisors ha₂.ne_zero] at hu₂
    rw [mem_monicDivisors hb₂.ne_zero] at hv₂
    have huv_rel : IsRelPrime (u₁ * u₂) (v₁ * v₂) :=
      (hrel.of_dvd_left (mul_dvd_mul hu₁.2 hu₂.2)).of_dvd_right (mul_dvd_mul hv₁.2 hv₂.2)
    have hdiv1 : a₁ * b₁ / (u₁ * v₁) = (a₁ / u₁) * (b₁ / v₁) := by
      apply mul_left_cancel₀ (mul_ne_zero hu₁.1.ne_zero hv₁.1.ne_zero)
      rw [EuclideanDomain.mul_div_cancel' (mul_ne_zero hu₁.1.ne_zero hv₁.1.ne_zero)
        (mul_dvd_mul hu₁.2 hv₁.2)]
      calc a₁ * b₁
          = (u₁ * (a₁ / u₁)) * (v₁ * (b₁ / v₁)) := by
            rw [EuclideanDomain.mul_div_cancel' hu₁.1.ne_zero hu₁.2,
              EuclideanDomain.mul_div_cancel' hv₁.1.ne_zero hv₁.2]
        _ = u₁ * v₁ * (a₁ / u₁ * (b₁ / v₁)) := by ring
    have hdiv2 : a₂ * b₂ / (u₂ * v₂) = (a₂ / u₂) * (b₂ / v₂) := by
      apply mul_left_cancel₀ (mul_ne_zero hu₂.1.ne_zero hv₂.1.ne_zero)
      rw [EuclideanDomain.mul_div_cancel' (mul_ne_zero hu₂.1.ne_zero hv₂.1.ne_zero)
        (mul_dvd_mul hu₂.2 hv₂.2)]
      calc a₂ * b₂
          = (u₂ * (a₂ / u₂)) * (v₂ * (b₂ / v₂)) := by
            rw [EuclideanDomain.mul_div_cancel' hu₂.1.ne_zero hu₂.2,
              EuclideanDomain.mul_div_cancel' hv₂.1.ne_zero hv₂.2]
        _ = u₂ * v₂ * (a₂ / u₂ * (b₂ / v₂)) := by ring
    rw [fT3_mul_of_isRelPrime h hu₁.1.ne_zero hv₁.1.ne_zero hu₂.1.ne_zero hv₂.1.ne_zero huv_rel,
      hdiv1, hdiv2,
      norm_mul_of_ne_zero (monic_div_of_dvd ha₁ hu₁.1 hu₁.2).ne_zero
        (monic_div_of_dvd hb₁ hv₁.1 hv₁.2).ne_zero,
      norm_mul_of_ne_zero (monic_div_of_dvd ha₂ hu₂.1 hu₂.2).ne_zero
        (monic_div_of_dvd hb₂ hv₂.1 hv₂.2).ne_zero]
    ring
  calc ∑ u₁ ∈ monicDivisors a₁, ∑ v₁ ∈ monicDivisors b₁,
        ∑ c ∈ monicDivisors (a₂ * b₂),
          fT3 h (u₁ * v₁) c / (‖a₁ * b₁ / (u₁ * v₁)‖ * ‖a₂ * b₂ / c‖)
      = ∑ u₁ ∈ monicDivisors a₁, ∑ v₁ ∈ monicDivisors b₁,
          ∑ u₂ ∈ monicDivisors a₂, ∑ v₂ ∈ monicDivisors b₂,
            (fT3 h u₁ u₂ / (‖a₁ / u₁‖ * ‖a₂ / u₂‖)) *
            (fT3 h v₁ v₂ / (‖b₁ / v₁‖ * ‖b₂ / v₂‖)) :=
        Finset.sum_congr rfl fun u₁ hu₁ ↦ Finset.sum_congr rfl fun v₁ hv₁ ↦ hinner u₁ hu₁ v₁ hv₁
    _ = (∑ u₁ ∈ monicDivisors a₁, ∑ u₂ ∈ monicDivisors a₂,
            fT3 h u₁ u₂ / (‖a₁ / u₁‖ * ‖a₂ / u₂‖)) *
        (∑ v₁ ∈ monicDivisors b₁, ∑ v₂ ∈ monicDivisors b₂,
            fT3 h v₁ v₂ / (‖b₁ / v₁‖ * ‖b₂ / v₂‖)) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
        rw [Finset.sum_comm]

set_option maxHeartbeats 2000000 in
lemma kT3_eq_finsuppProd (h : F[X]) (e : primes F →₀ (ℕ × ℕ)) :
    kT3 h (monicProdEquivFinsupp.symm e).1.1 (monicProdEquivFinsupp.symm e).2.1 =
      finsuppProd (fun (P : primes F) (p : ℕ × ℕ) ↦ kT3 h ((P : F[X]) ^ p.1) ((P : F[X]) ^ p.2)) e := by
  have h0 : ∀ P : primes F, kT3 h ((P : F[X]) ^ (0 : ℕ × ℕ).1) ((P : F[X]) ^ (0 : ℕ × ℕ).2) = 1 :=
    fun _ ↦ by simp [kT3_one_one]
  induction e using Finsupp.induction with
  | zero =>
    rw [finsuppProd_zero]
    have h1 : (monicProdEquivFinsupp.symm (0 : primes F →₀ (ℕ × ℕ))).1.1 = 1 := by
      simp [monicProdEquivFinsupp, finsuppProdEquiv, monicEquivFinsupp]
    have h2 : (monicProdEquivFinsupp.symm (0 : primes F →₀ (ℕ × ℕ))).2.1 = 1 := by
      simp [monicProdEquivFinsupp, finsuppProdEquiv, monicEquivFinsupp]
    rw [h1, h2, kT3_one_one]
  | single_add P p e hP hp ih =>
    have hmap1 : (Finsupp.single P p + e).mapRange Prod.fst rfl =
        Finsupp.single P p.1 + e.mapRange Prod.fst rfl := by
      ext Q
      simp only [Finsupp.mapRange_apply, Finsupp.add_apply, Finsupp.single_apply, Prod.fst_add]
      split_ifs <;> simp
    have hmap2 : (Finsupp.single P p + e).mapRange Prod.snd rfl =
        Finsupp.single P p.2 + e.mapRange Prod.snd rfl := by
      ext Q
      simp only [Finsupp.mapRange_apply, Finsupp.add_apply, Finsupp.single_apply, Prod.snd_add]
      split_ifs <;> simp
    have he1 : (monicProdEquivFinsupp.symm (Finsupp.single P p + e)).1.1 =
        (P : F[X]) ^ p.1 * (monicProdEquivFinsupp.symm e).1.1 := by
      change (monicEquivFinsupp.symm ((Finsupp.single P p + e).mapRange Prod.fst rfl)).1 =
        (P : F[X]) ^ p.1 * (monicEquivFinsupp.symm (e.mapRange Prod.fst rfl)).1
      rw [hmap1, monicEquivFinsupp_symm_apply, monicEquivFinsupp_symm_apply,
        Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
      congr 1
      exact Finsupp.prod_single_index (h := fun (Q : primes F) (m : ℕ) ↦ (Q : F[X]) ^ m)
        (pow_zero _)
    have he2 : (monicProdEquivFinsupp.symm (Finsupp.single P p + e)).2.1 =
        (P : F[X]) ^ p.2 * (monicProdEquivFinsupp.symm e).2.1 := by
      change (monicEquivFinsupp.symm ((Finsupp.single P p + e).mapRange Prod.snd rfl)).1 =
        (P : F[X]) ^ p.2 * (monicEquivFinsupp.symm (e.mapRange Prod.snd rfl)).1
      rw [hmap2, monicEquivFinsupp_symm_apply, monicEquivFinsupp_symm_apply,
        Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
      congr 1
      exact Finsupp.prod_single_index (h := fun (Q : primes F) (m : ℕ) ↦ (Q : F[X]) ^ m)
        (pow_zero _)
    have hP_ndvd : ∀ f : primes F →₀ ℕ, P ∉ f.support →
        ¬ (P : F[X]) ∣ (monicEquivFinsupp.symm f).1 := by
      intro f hf hdvd
      rw [monicEquivFinsupp_symm_apply, Finsupp.prod] at hdvd
      obtain ⟨Q, hQmem, hPQ⟩ := P.2.2.prime.exists_mem_finset_dvd hdvd
      have hPQ' : (P : F[X]) ∣ (Q : F[X]) := P.2.2.prime.dvd_of_dvd_pow hPQ
      have hEq : (P : F[X]) = Q :=
        Polynomial.eq_of_monic_of_associated P.2.1 Q.2.1 (P.2.2.associated_of_dvd Q.2.2 hPQ')
      exact hf (Subtype.ext hEq ▸ hQmem)
    have hP1 : P ∉ (e.mapRange Prod.fst rfl).support := fun hmem ↦
      hP (Finsupp.support_mapRange hmem)
    have hP2 : P ∉ (e.mapRange Prod.snd rfl).support := fun hmem ↦
      hP (Finsupp.support_mapRange hmem)
    have hrel : IsRelPrime ((P : F[X]) ^ p.1 * (P : F[X]) ^ p.2)
        ((monicProdEquivFinsupp.symm e).1.1 * (monicProdEquivFinsupp.symm e).2.1) := by
      rw [← pow_add]
      refine (P.2.2.isRelPrime_iff_not_dvd.mpr fun hdvd ↦ ?_).pow_left
      rcases P.2.2.prime.dvd_or_dvd hdvd with h1 | h2
      · exact hP_ndvd _ hP1 h1
      · exact hP_ndvd _ hP2 h2
    rw [he1, he2, kT3_mul_of_isRelPrime h (P.2.1.pow p.1) (monicProdEquivFinsupp.symm e).1.2
      (P.2.1.pow p.2) (monicProdEquivFinsupp.symm e).2.2 hrel, ih]
    have hsub : (Finsupp.single P p + e).support ⊆ insert P e.support := by
      intro Q hQ
      have hmem := Finsupp.support_add hQ
      rw [Finset.mem_union] at hmem
      rcases hmem with h1 | h2
      · have hQP : Q = P := Finset.mem_singleton.mp (Finsupp.support_single_subset h1)
        exact hQP ▸ Finset.mem_insert_self P e.support
      · exact Finset.mem_insert_of_mem h2
    let ψ : primes F → (ℕ × ℕ) → ℝ :=
      fun Q q ↦ kT3 h ((Q : F[X]) ^ q.1) ((Q : F[X]) ^ q.2)
    rw [finsuppProd_eq_prod_of_support_subset (φ := ψ) h0 hsub, Finset.prod_insert hP,
      Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.notMem_support_iff.mp hP, add_zero,
      finsuppProd_eq_prod_of_support_subset (φ := ψ) h0 Finset.Subset.rfl]
    congr 1
    refine Finset.prod_congr rfl fun Q hQ ↦ ?_
    have hQP : P ≠ Q := fun hEq ↦ hP (hEq ▸ hQ)
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hQP.symm, zero_add]

lemma kT3_prime_pow_left_zero (h : F[X]) (P : primes F) (e₁ : ℕ) :
    kT3 h ((P : F[X]) ^ (e₁ + 1)) 1 = 0 := by
  have hP : (P : F[X]) ∈ primes F := P.2
  rw [kT3, monicDivisors_prime_pow hP (e₁ + 1),
    Finset.sum_image (fun _ _ _ _ hEq ↦ pow_injOn_primes hP hEq)]
  simp only [monicDivisors_one, Finset.sum_singleton, EuclideanDomain.div_self one_ne_zero]
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have hrest : ∑ j ∈ Finset.range e₁,
      fT3 h ((P : F[X]) ^ (j + 1 + 1)) 1 /
        (‖(P : F[X]) ^ (e₁ + 1) / (P : F[X]) ^ (j + 1 + 1)‖ * ‖(1 : F[X])‖) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hmu0 : moebius ((P : F[X]) ^ (j + 1 + 1)) = 0 := by
      refine moebius_of_not_squarefree fun hsq ↦ ?_
      have hP2 : (P : F[X]) * (P : F[X]) ∣ (P : F[X]) ^ (j + 1 + 1) := by
        rw [← sq]; exact pow_dvd_pow _ (by omega)
      exact hP.2.not_isUnit (hsq _ hP2)
    simp [fT3, hmu0]
  rw [hrest, zero_add, pow_zero, pow_one, fT3_one_one]
  have hdiv1 : (P : F[X]) ^ (e₁ + 1) / 1 = (P : F[X]) ^ (e₁ + 1) := by
    apply mul_left_cancel₀ one_ne_zero
    rw [EuclideanDomain.mul_div_cancel' one_ne_zero (one_dvd _), one_mul]
  have hdivP : (P : F[X]) ^ (e₁ + 1) / (P : F[X]) = (P : F[X]) ^ e₁ := by
    apply mul_left_cancel₀ hP.1.ne_zero
    rw [EuclideanDomain.mul_div_cancel' hP.1.ne_zero (dvd_pow_self _ (Nat.succ_ne_zero e₁)),
      pow_succ']
  have hnorm1 : ‖(1 : F[X])‖ = 1 := by
    rw [norm_eq_pow_natDegree one_ne_zero, Polynomial.natDegree_one, pow_zero]
  have hnorm_pow : ∀ m : ℕ, ‖(P : F[X]) ^ m‖ = ‖P‖ ^ m := fun m ↦ by
    change ‖(P : F[X]) ^ m‖ = ‖(P : F[X])‖ ^ m
    rw [norm_eq_pow_natDegree (hP.1.pow m).ne_zero, norm_eq_pow_natDegree hP.1.ne_zero,
      Polynomial.natDegree_pow, mul_comm, pow_mul]
  have hgP1 : Associated (EuclideanDomain.gcd (P : F[X]) 1) 1 :=
    associated_of_dvd_dvd (EuclideanDomain.gcd_dvd_right _ 1)
      (EuclideanDomain.dvd_gcd (one_dvd _) (dvd_refl 1))
  have hfP1 : fT3 h (P : F[X]) 1 = -‖P‖⁻¹ := by
    simp only [fT3, hgP1.dvd.trans (one_dvd h), ↓reduceIte, hP.2.moebius_eq, moebius_one,
      norm_eq_of_associated hgP1, hnorm1]
    change ((-1 : ℤ) : ℝ) * ((1 : ℤ) : ℝ) * 1 / (‖P‖ * 1) = -‖P‖⁻¹
    have hPpos : (0 : ℝ) < ‖P‖ := by linarith [two_le_norm_primes P]
    field_simp [hPpos.ne']
    ring
  rw [hdiv1, hdivP, hnorm1, mul_one, mul_one, hnorm_pow (e₁ + 1), hnorm_pow e₁, hfP1, pow_succ']
  have hPpos : (0 : ℝ) < ‖P‖ := by linarith [two_le_norm_primes P]
  field_simp [hPpos.ne']
  ring

set_option maxHeartbeats 2000000 in
lemma kT3_prime_pow_pos (h : F[X]) (P : primes F) (e₁ e₂ : ℕ) :
    kT3 h ((P : F[X]) ^ (e₁ + 1)) ((P : F[X]) ^ (e₂ + 1)) =
      if (P : F[X]) ∣ h then
        (‖P‖ - 1) * ‖P‖⁻¹ ^ (e₁ + 1) * ‖P‖⁻¹ ^ (e₂ + 1)
      else
        -(‖P‖⁻¹ ^ (e₁ + 1) * ‖P‖⁻¹ ^ (e₂ + 1)) := by
  have hP : (P : F[X]) ∈ primes F := P.2
  have hPpos : (0 : ℝ) < ‖P‖ := by linarith [two_le_norm_primes P]
  have hnorm1 : ‖(1 : F[X])‖ = 1 := by
    rw [norm_eq_pow_natDegree one_ne_zero, Polynomial.natDegree_one, pow_zero]
  have hnorm_pow : ∀ m : ℕ, ‖(P : F[X]) ^ m‖ = ‖P‖ ^ m := fun m ↦ by
    change ‖(P : F[X]) ^ m‖ = ‖(P : F[X])‖ ^ m
    rw [norm_eq_pow_natDegree (hP.1.pow m).ne_zero, norm_eq_pow_natDegree hP.1.ne_zero,
      Polynomial.natDegree_pow, mul_comm, pow_mul]
  have hdiv1 : ∀ m : ℕ, (P : F[X]) ^ (m + 1) / 1 = (P : F[X]) ^ (m + 1) := fun m ↦ by
    apply mul_left_cancel₀ one_ne_zero
    rw [EuclideanDomain.mul_div_cancel' one_ne_zero (one_dvd _), one_mul]
  have hdivP : ∀ m : ℕ, (P : F[X]) ^ (m + 1) / (P : F[X]) = (P : F[X]) ^ m := fun m ↦ by
    apply mul_left_cancel₀ hP.1.ne_zero
    rw [EuclideanDomain.mul_div_cancel' hP.1.ne_zero (dvd_pow_self _ (Nat.succ_ne_zero m)),
      pow_succ']
  have hmu0 : ∀ j : ℕ, moebius ((P : F[X]) ^ (j + 1 + 1)) = 0 := fun j ↦ by
    refine moebius_of_not_squarefree fun hsq ↦ ?_
    have hP2 : (P : F[X]) * (P : F[X]) ∣ (P : F[X]) ^ (j + 1 + 1) := by
      rw [← sq]; exact pow_dvd_pow _ (by omega)
    exact hP.2.not_isUnit (hsq _ hP2)
  have hfP1 : fT3 h (P : F[X]) 1 = -‖P‖⁻¹ := by
    have hgP1 : Associated (EuclideanDomain.gcd (P : F[X]) 1) 1 :=
      associated_of_dvd_dvd (EuclideanDomain.gcd_dvd_right _ 1)
        (EuclideanDomain.dvd_gcd (one_dvd _) (dvd_refl 1))
    simp only [fT3, hgP1.dvd.trans (one_dvd h), ↓reduceIte, hP.2.moebius_eq, moebius_one,
      norm_eq_of_associated hgP1, hnorm1]
    change ((-1 : ℤ) : ℝ) * ((1 : ℤ) : ℝ) * 1 / (‖P‖ * 1) = -‖P‖⁻¹
    field_simp [hPpos.ne']
    ring
  have hf1P : fT3 h 1 (P : F[X]) = -‖P‖⁻¹ := by rw [fT3_symm, hfP1]
  have hfPP : fT3 h (P : F[X]) (P : F[X]) = if (P : F[X]) ∣ h then ‖P‖⁻¹ else 0 := by
    have hgPP : Associated (EuclideanDomain.gcd (P : F[X]) (P : F[X])) (P : F[X]) :=
      associated_of_dvd_dvd (EuclideanDomain.gcd_dvd_left _ _)
        (EuclideanDomain.dvd_gcd (dvd_refl _) (dvd_refl _))
    have hdvd_iff : EuclideanDomain.gcd (P : F[X]) (P : F[X]) ∣ h ↔ (P : F[X]) ∣ h :=
      ⟨fun h1 ↦ hgPP.symm.dvd.trans h1, fun h2 ↦ hgPP.dvd.trans h2⟩
    rw [fT3]
    by_cases hPh : (P : F[X]) ∣ h
    · simp only [hdvd_iff.mpr hPh, hPh, ↓reduceIte, hP.2.moebius_eq, norm_eq_of_associated hgPP]
      change ((-1 : ℤ) : ℝ) * ((-1 : ℤ) : ℝ) * ‖P‖ / (‖P‖ * ‖P‖) = ‖P‖⁻¹
      field_simp [hPpos.ne']
      ring
    · simp only [mt hdvd_iff.mp hPh, hPh, ↓reduceIte]
  rw [kT3, monicDivisors_prime_pow hP (e₁ + 1),
    Finset.sum_image (fun _ _ _ _ hEq ↦ pow_injOn_primes hP hEq)]
  have hinner_eval : ∀ i : ℕ,
      ∑ c ∈ monicDivisors ((P : F[X]) ^ (e₂ + 1)),
        fT3 h ((P : F[X]) ^ i) c /
          (‖(P : F[X]) ^ (e₁ + 1) / (P : F[X]) ^ i‖ * ‖(P : F[X]) ^ (e₂ + 1) / c‖) =
      fT3 h ((P : F[X]) ^ i) 1 /
          (‖(P : F[X]) ^ (e₁ + 1) / (P : F[X]) ^ i‖ * ‖P‖ ^ (e₂ + 1)) +
      fT3 h ((P : F[X]) ^ i) (P : F[X]) /
          (‖(P : F[X]) ^ (e₁ + 1) / (P : F[X]) ^ i‖ * ‖P‖ ^ e₂) := by
    intro i
    rw [monicDivisors_prime_pow hP (e₂ + 1),
      Finset.sum_image (fun _ _ _ _ hEq ↦ pow_injOn_primes hP hEq),
      Finset.sum_range_succ', Finset.sum_range_succ']
    have hrest : ∑ j ∈ Finset.range e₂,
        fT3 h ((P : F[X]) ^ i) ((P : F[X]) ^ (j + 1 + 1)) /
          (‖(P : F[X]) ^ (e₁ + 1) / (P : F[X]) ^ i‖ *
            ‖(P : F[X]) ^ (e₂ + 1) / (P : F[X]) ^ (j + 1 + 1)‖) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp [fT3, hmu0 j]
    rw [hrest, zero_add, pow_zero, pow_one, hdiv1 e₂, hdivP e₂,
      hnorm_pow (e₂ + 1), hnorm_pow e₂, add_comm]
  rw [Finset.sum_congr rfl fun i _ ↦ hinner_eval i,
    Finset.sum_range_succ', Finset.sum_range_succ']
  have hrest_outer : ∑ j ∈ Finset.range e₁,
      (fT3 h ((P : F[X]) ^ (j + 1 + 1)) 1 /
          (‖(P : F[X]) ^ (e₁ + 1) / (P : F[X]) ^ (j + 1 + 1)‖ * ‖P‖ ^ (e₂ + 1)) +
       fT3 h ((P : F[X]) ^ (j + 1 + 1)) (P : F[X]) /
          (‖(P : F[X]) ^ (e₁ + 1) / (P : F[X]) ^ (j + 1 + 1)‖ * ‖P‖ ^ e₂)) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by simp [fT3, hmu0 j]
  rw [hrest_outer, zero_add, pow_zero, pow_one, hdiv1 e₁, hdivP e₁, hnorm_pow (e₁ + 1),
    hnorm_pow e₁, fT3_one_one, hf1P, hfP1, hfPP]
  by_cases hPh : (P : F[X]) ∣ h
  · simp only [hPh, ↓reduceIte, inv_pow, pow_succ']
    field_simp [hPpos.ne']
    ring
  · simp only [hPh, ↓reduceIte, zero_div, add_zero, inv_pow, pow_succ']
    field_simp [hPpos.ne']
    ring

lemma tsum_kT3_prime_pow (h : F[X]) (P : primes F) :
    Summable (fun p : ℕ × ℕ ↦ kT3 h ((P : F[X]) ^ p.1) ((P : F[X]) ^ p.2)) ∧
    ∑' p : ℕ × ℕ, kT3 h ((P : F[X]) ^ p.1) ((P : F[X]) ^ p.2) = singularFactor h P := by
  have hP2 : (2 : ℝ) ≤ ‖P‖ := two_le_norm_primes P
  have hPpos : (0 : ℝ) < ‖P‖ := by linarith
  have hPsub : (0 : ℝ) < ‖P‖ - 1 := by linarith
  have hinv0 : (0 : ℝ) ≤ ‖P‖⁻¹ := by positivity
  have hinv1 : ‖P‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have h1sub : 1 - ‖P‖⁻¹ = (‖P‖ - 1) / ‖P‖ := by field_simp [hPpos.ne']
  have h00 : kT3 h ((P : F[X]) ^ 0) ((P : F[X]) ^ 0) = 1 := by
    rw [pow_zero]; exact kT3_one_one h
  have hl0 : ∀ e₁ : ℕ, kT3 h ((P : F[X]) ^ (e₁ + 1)) ((P : F[X]) ^ 0) = 0 := fun e₁ ↦ by
    rw [pow_zero]; exact kT3_prime_pow_left_zero h P e₁
  have h0r : ∀ e₂ : ℕ, kT3 h ((P : F[X]) ^ 0) ((P : F[X]) ^ (e₂ + 1)) = 0 := fun e₂ ↦ by
    rw [pow_zero, kT3_symm]; exact kT3_prime_pow_left_zero h P e₂
  rw [singularFactor_eq_ite]
  by_cases hPh : (P : F[X]) ∣ h
  · simp only [hPh, ↓reduceIte]
    have hres := summable_and_tsum_nat_prod_of_corner_and_geom
      (F := fun p : ℕ × ℕ ↦ kT3 h ((P : F[X]) ^ p.1) ((P : F[X]) ^ p.2))
      (c := ‖P‖ - 1) (a := ‖P‖⁻¹) (b := ‖P‖⁻¹) hinv0 hinv1 hinv0 hinv1 h00 hl0 h0r
      (fun e₁ e₂ ↦ by simp only [kT3_prime_pow_pos h P e₁ e₂, hPh, ↓reduceIte])
    refine ⟨hres.1, ?_⟩
    rw [hres.2, h1sub]
    field_simp [hPpos.ne', hPsub.ne']
    ring
  · simp only [hPh, ↓reduceIte]
    have hres := summable_and_tsum_nat_prod_of_corner_and_geom
      (F := fun p : ℕ × ℕ ↦ kT3 h ((P : F[X]) ^ p.1) ((P : F[X]) ^ p.2))
      (c := -1) (a := ‖P‖⁻¹) (b := ‖P‖⁻¹) hinv0 hinv1 hinv0 hinv1 h00 hl0 h0r
      (fun e₁ e₂ ↦ by simp only [kT3_prime_pow_pos h P e₁ e₂, hPh, ↓reduceIte]; ring)
    refine ⟨hres.1, ?_⟩
    rw [hres.2, h1sub]
    field_simp [hPpos.ne', hPsub.ne']
    ring

lemma tsum_abs_kT3_prime_pow_mul_pow (h : F[X]) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < Nat.card F)
    (P : primes F) :
    Summable (fun p : ℕ × ℕ ↦
        |kT3 h ((P : F[X]) ^ p.1) ((P : F[X]) ^ p.2)| * r ^ (p.1 * (P : F[X]).natDegree)) ∧
    ∑' p : ℕ × ℕ,
        |kT3 h ((P : F[X]) ^ p.1) ((P : F[X]) ^ p.2)| * r ^ (p.1 * (P : F[X]).natDegree) =
      1 + eulerTail h r P := by
  have hP2 : (2 : ℝ) ≤ ‖P‖ := two_le_norm_primes P
  have hPpos : (0 : ℝ) < ‖P‖ := by linarith
  have hPsub : (0 : ℝ) < ‖P‖ - 1 := by linarith
  have hnorm : ‖P‖ = (Nat.card F : ℝ) ^ (P : F[X]).natDegree := by
    change ‖(P : F[X])‖ = (Nat.card F : ℝ) ^ (P : F[X]).natDegree
    exact norm_eq_pow_natDegree (primes_ne_zero P)
  set a : ℝ := r ^ (P : F[X]).natDegree / ‖P‖
  have ha0 : 0 ≤ a := div_nonneg (pow_nonneg hr0 _) hPpos.le
  have ha1 : a < 1 := by
    rw [div_lt_one hPpos, hnorm]
    exact pow_lt_pow_left₀ hr hr0 (primes_natDegree_pos P).ne'
  have hb0 : (0 : ℝ) ≤ ‖P‖⁻¹ := by positivity
  have hb1 : ‖P‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hPr_sub : (0 : ℝ) < ‖P‖ - r ^ (P : F[X]).natDegree := by
    rw [hnorm]
    linarith [pow_lt_pow_left₀ hr hr0 (primes_natDegree_pos P).ne']
  have h1suba : 1 - a = (‖P‖ - r ^ (P : F[X]).natDegree) / ‖P‖ := by
    simp only [a]; field_simp [hPpos.ne']
  have h1subb : 1 - ‖P‖⁻¹ = (‖P‖ - 1) / ‖P‖ := by field_simp [hPpos.ne']
  have hpow_mul : ∀ k : ℕ, ‖P‖⁻¹ ^ k * r ^ (k * (P : F[X]).natDegree) = a ^ k := fun k ↦ by
    rw [mul_comm k, pow_mul, ← mul_pow, inv_mul_eq_div]
  have h00 : |kT3 h ((P : F[X]) ^ 0) ((P : F[X]) ^ 0)| * r ^ (0 * (P : F[X]).natDegree) = 1 := by
    rw [pow_zero, zero_mul, pow_zero, mul_one, kT3_one_one, abs_one]
  have hl0 : ∀ e₁ : ℕ, |kT3 h ((P : F[X]) ^ (e₁ + 1)) ((P : F[X]) ^ 0)| *
      r ^ ((e₁ + 1) * (P : F[X]).natDegree) = 0 := fun e₁ ↦ by
    rw [pow_zero, kT3_prime_pow_left_zero, abs_zero, zero_mul]
  have h0r : ∀ e₂ : ℕ, |kT3 h ((P : F[X]) ^ 0) ((P : F[X]) ^ (e₂ + 1))| *
      r ^ (0 * (P : F[X]).natDegree) = 0 := fun e₂ ↦ by
    rw [pow_zero, kT3_symm, kT3_prime_pow_left_zero, abs_zero, zero_mul]
  rw [eulerTail]
  by_cases hPh : (P : F[X]) ∣ h
  · simp only [hPh, ↓reduceIte]
    have hres := summable_and_tsum_nat_prod_of_corner_and_geom
      (F := fun p : ℕ × ℕ ↦
        |kT3 h ((P : F[X]) ^ p.1) ((P : F[X]) ^ p.2)| * r ^ (p.1 * (P : F[X]).natDegree))
      (c := ‖P‖ - 1) (a := a) (b := ‖P‖⁻¹) ha0 ha1 hb0 hb1 h00 hl0 h0r
      (fun e₁ e₂ ↦ by
        rw [kT3_prime_pow_pos h P e₁ e₂]
        simp only [hPh, ↓reduceIte]
        rw [abs_of_nonneg (by positivity)]
        calc (‖P‖ - 1) * ‖P‖⁻¹ ^ (e₁ + 1) * ‖P‖⁻¹ ^ (e₂ + 1) *
              r ^ ((e₁ + 1) * (P : F[X]).natDegree)
            = (‖P‖ - 1) * (‖P‖⁻¹ ^ (e₁ + 1) * r ^ ((e₁ + 1) * (P : F[X]).natDegree)) *
              ‖P‖⁻¹ ^ (e₂ + 1) := by ring
          _ = (‖P‖ - 1) * a ^ (e₁ + 1) * ‖P‖⁻¹ ^ (e₂ + 1) := by rw [hpow_mul])
    refine ⟨hres.1, ?_⟩
    rw [hres.2, h1suba, h1subb]
    simp only [a]
    field_simp [hPpos.ne', hPr_sub.ne', hPsub.ne']
  · simp only [hPh, ↓reduceIte]
    have hres := summable_and_tsum_nat_prod_of_corner_and_geom
      (F := fun p : ℕ × ℕ ↦
        |kT3 h ((P : F[X]) ^ p.1) ((P : F[X]) ^ p.2)| * r ^ (p.1 * (P : F[X]).natDegree))
      (c := 1) (a := a) (b := ‖P‖⁻¹) ha0 ha1 hb0 hb1 h00 hl0 h0r
      (fun e₁ e₂ ↦ by
        rw [kT3_prime_pow_pos h P e₁ e₂]
        simp only [hPh, ↓reduceIte]
        rw [abs_neg, abs_of_nonneg (by positivity)]
        calc ‖P‖⁻¹ ^ (e₁ + 1) * ‖P‖⁻¹ ^ (e₂ + 1) * r ^ ((e₁ + 1) * (P : F[X]).natDegree)
            = 1 * (‖P‖⁻¹ ^ (e₁ + 1) * r ^ ((e₁ + 1) * (P : F[X]).natDegree)) *
              ‖P‖⁻¹ ^ (e₂ + 1) := by ring
          _ = 1 * a ^ (e₁ + 1) * ‖P‖⁻¹ ^ (e₂ + 1) := by rw [hpow_mul])
    refine ⟨hres.1, ?_⟩
    rw [hres.2, h1suba, h1subb]
    simp only [a]
    field_simp [hPpos.ne', hPr_sub.ne', hPsub.ne']

lemma summable_abs_kT3_mul_pow {h : F[X]} (hh : h ≠ 0) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < Nat.card F) :
    Summable (fun m : {m : F[X] // m.Monic} × {m : F[X] // m.Monic} ↦ |kT3 h m.1.1 m.2.1| * r ^ m.1.1.natDegree) ∧
    (∑' m : {m : F[X] // m.Monic} × {m : F[X] // m.Monic}, |kT3 h m.1.1 m.2.1| * r ^ m.1.1.natDegree) = redCost h r := by
  let φ : primes F → (ℕ × ℕ) → ℝ :=
    fun P p ↦ |kT3 h ((P : F[X]) ^ p.1) ((P : F[X]) ^ p.2)| * r ^ (p.1 * (P : F[X]).natDegree)
  have h0 : ∀ P : primes F, φ P 0 = 1 := fun P ↦ by simp [φ, kT3_one_one]
  have hnonneg : ∀ P p, 0 ≤ φ P p := fun P p ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hr0 _)
  have habs : ∀ P : primes F, Summable fun p : ℕ × ℕ ↦ |φ P p| := fun P ↦ by
    have h1 := (tsum_abs_kT3_prime_pow_mul_pow h hr0 hr P).1
    exact h1.congr fun p ↦ (abs_of_nonneg (hnonneg P p)).symm
  have htail : Summable fun P : primes F ↦ (∑' p : ℕ × ℕ, |φ P p|) - 1 := by
    refine (summable_eulerTail hh hr0 hr).congr fun P ↦ ?_
    have h2 := (tsum_abs_kT3_prime_pow_mul_pow h hr0 hr P).2
    have habs_eq : (∑' p : ℕ × ℕ, |φ P p|) = ∑' p : ℕ × ℕ, φ P p :=
      tsum_congr fun p ↦ abs_of_nonneg (hnonneg P p)
    rw [habs_eq]
    linarith
  have hsum_e : Summable fun e : primes F →₀ (ℕ × ℕ) ↦ |finsuppProd φ e| :=
    summable_abs_finsuppProd h0 habs htail
  have hcongr : ∀ e : primes F →₀ (ℕ × ℕ),
      |finsuppProd φ e| =
        |kT3 h (monicProdEquivFinsupp.symm e).1.1 (monicProdEquivFinsupp.symm e).2.1| *
          r ^ (monicProdEquivFinsupp.symm e).1.1.natDegree := by
    intro e
    have he_nonneg : 0 ≤ finsuppProd φ e :=
      Finset.prod_nonneg fun P _ ↦ hnonneg P (e P)
    have hdeg1 : (monicProdEquivFinsupp.symm e).1.1.natDegree =
        ∑ P ∈ e.support, (e P).1 * (P : F[X]).natDegree := by
      change (monicEquivFinsupp.symm (e.mapRange Prod.fst rfl)).1.natDegree = _
      rw [monicEquivFinsupp_symm_natDegree]
      rw [Finsupp.sum_of_support_subset _ Finsupp.support_mapRange _ (fun _ _ ↦ by simp)]
      simp
    rw [abs_of_nonneg he_nonneg, finsuppProd, kT3_eq_finsuppProd h e, finsuppProd,
      Finsupp.prod, Finsupp.prod, Finset.abs_prod, hdeg1, ← Finset.prod_pow_eq_pow_sum,
      ← Finset.prod_mul_distrib]
  have hsum_e' : Summable fun e : primes F →₀ (ℕ × ℕ) ↦
      |kT3 h (monicProdEquivFinsupp.symm e).1.1 (monicProdEquivFinsupp.symm e).2.1| *
        r ^ (monicProdEquivFinsupp.symm e).1.1.natDegree :=
    hsum_e.congr hcongr
  refine ⟨?_, ?_⟩
  · exact (hsum_e'.comp_injective monicProdEquivFinsupp.injective).congr fun m ↦ by
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
  · rw [← Equiv.tsum_eq monicProdEquivFinsupp.symm]
    refine Eq.trans ?_ ((tsum_finsuppProd_eq_tprod h0 habs htail).trans ?_)
    · apply tsum_congr
      intro e
      exact (hcongr e).symm.trans (abs_of_nonneg
        (Finset.prod_nonneg fun P _ ↦ hnonneg P (e P)))
    · exact tprod_congr fun P ↦ (tsum_abs_kT3_prime_pow_mul_pow h hr0 hr P).2

lemma summable_and_tsum_KT3_eq_singularSeries {h : F[X]} (hh : h ≠ 0) :
    Summable (fun d : ℕ × ℕ ↦ KT3 (F := F) h d.1 d.2) ∧
    ∑' d : ℕ × ℕ, KT3 (F := F) h d.1 d.2 = 𝔖_q h := by
  have hq_gt : (1 : ℝ) < Nat.card F := by exact_mod_cast (Finite.one_lt_card : 1 < Nat.card F)
  let φ : primes F → (ℕ × ℕ) → ℝ := fun P p ↦ kT3 h ((P : F[X]) ^ p.1) ((P : F[X]) ^ p.2)
  have h0 : ∀ P : primes F, φ P 0 = 1 := fun P ↦ by simp [φ, kT3_one_one]
  have habs : ∀ P : primes F, Summable fun p : ℕ × ℕ ↦ |φ P p| := fun P ↦ by
    have h1 := (tsum_abs_kT3_prime_pow_mul_pow h (r := 1) zero_le_one hq_gt P).1
    simpa [φ] using h1
  have htail : Summable fun P : primes F ↦ (∑' p : ℕ × ℕ, |φ P p|) - 1 := by
    refine (summable_eulerTail hh (r := 1) zero_le_one hq_gt).congr fun P ↦ ?_
    have h2 := (tsum_abs_kT3_prime_pow_mul_pow h (r := 1) zero_le_one hq_gt P).2
    simp only [one_pow, mul_one] at h2
    change eulerTail h 1 P = (∑' p : ℕ × ℕ, |kT3 h ((P : F[X]) ^ p.1) ((P : F[X]) ^ p.2)|) - 1
    linarith
  have hsum_e : Summable fun e : primes F →₀ (ℕ × ℕ) ↦ finsuppProd φ e :=
    (summable_abs_finsuppProd h0 habs htail).of_abs
  have hsum_m : Summable fun p : {m : F[X] // m.Monic} × {m : F[X] // m.Monic} ↦
      kT3 h p.1.1 p.2.1 := by
    have h1 : Summable fun e : primes F →₀ (ℕ × ℕ) ↦
        kT3 h (monicProdEquivFinsupp.symm e).1.1 (monicProdEquivFinsupp.symm e).2.1 :=
      hsum_e.congr fun e ↦ (kT3_eq_finsuppProd h e).symm
    exact (h1.comp_injective monicProdEquivFinsupp.injective).congr fun p ↦ by
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
  have hdeg := summable_and_tsum_monicPoly_prod_by_degree hsum_m
  refine ⟨hdeg.1, ?_⟩
  calc ∑' d : ℕ × ℕ, KT3 (F := F) h d.1 d.2
      = ∑' p : {m : F[X] // m.Monic} × {m : F[X] // m.Monic}, kT3 h p.1.1 p.2.1 := hdeg.2
    _ = ∑' e : primes F →₀ (ℕ × ℕ),
          kT3 h (monicProdEquivFinsupp.symm e).1.1 (monicProdEquivFinsupp.symm e).2.1 :=
        (Equiv.tsum_eq monicProdEquivFinsupp.symm (fun p ↦ kT3 h p.1.1 p.2.1)).symm
    _ = ∑' e : primes F →₀ (ℕ × ℕ), finsuppProd φ e := tsum_congr (kT3_eq_finsuppProd h)
    _ = ∏' P : primes F, ∑' p : ℕ × ℕ, φ P p := tsum_finsuppProd_eq_tprod h0 habs htail
    _ = ∏' P : primes F, singularFactor h P :=
        tprod_congr fun P ↦ (tsum_kT3_prime_pow h P).2
    _ = 𝔖_q h := by unfold 𝔖_q singularFactor; rfl

lemma T3_real_eq_sum_bT3 {n L : ℕ} {h : F[X]} (hL : 2 * L ≤ n) (hh : h.degree < n) :
    (∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset,
      (vonMangoldtLe L f : ℝ) * (vonMangoldtLe L (f + h) : ℝ)) =
    (∑ da ∈ Finset.range (L + 1), ∑ dc ∈ Finset.range (L + 1),
      ((n : ℝ) - (da : ℝ)) * ((n : ℝ) - (dc : ℝ)) * bT3 h da dc) * (Nat.card F : ℝ) ^ n := by
  have hcrt := T3_eq_crt_sum (F := F) hL hh
  have hcast : (∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset,
      (vonMangoldtLe L f : ℝ) * (vonMangoldtLe L (f + h) : ℝ)) =
      ((∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset,
        vonMangoldtLe L f * vonMangoldtLe L (f + h) : ℤ) : ℝ) := by
    push_cast; rfl
  rw [hcast, hcrt]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun da hda ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun dc hdc ↦ ?_
  rw [Finset.mem_range] at hda hdc
  rw [bT3, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  rw [Set.Finite.mem_toFinset] at ha hc
  rw [fT3]
  by_cases hgh : EuclideanDomain.gcd a c ∣ h
  · simp only [hgh, ↓reduceIte]
    have hg_ne : EuclideanDomain.gcd a c ≠ 0 := fun h0 ↦
      ha.1.ne_zero (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_left a c))
    rw [norm_eq_pow_natDegree hg_ne, norm_eq_pow_natDegree ha.1.ne_zero,
      norm_eq_pow_natDegree hc.1.ne_zero, ha.2, hc.2]
    have hsub_a : ((n - da : ℕ) : ℝ) = (n : ℝ) - (da : ℝ) := Nat.cast_sub (by omega)
    have hsub_c : ((n - dc : ℕ) : ℝ) = (n : ℝ) - (dc : ℝ) := Nat.cast_sub (by omega)
    rw [hsub_a, hsub_c]
    have hqpos : (0 : ℝ) < (Nat.card F : ℝ) := Nat.cast_pos.mpr Nat.card_pos
    have hpow_eq : (Nat.card F : ℝ) ^ (n - da - dc + (EuclideanDomain.gcd a c).natDegree) *
        ((Nat.card F : ℝ) ^ da * (Nat.card F : ℝ) ^ dc) =
        (Nat.card F : ℝ) ^ (EuclideanDomain.gcd a c).natDegree * (Nat.card F : ℝ) ^ n := by
      rw [← pow_add, ← pow_add, ← pow_add]
      congr 1
      omega
    field_simp [hqpos.ne']
    linear_combination (moebius a : ℝ) * (moebius c : ℝ) * ((n : ℝ) - da) * ((n : ℝ) - dc) * hpow_eq
  · simp [hgh]

lemma region4A_real_eq_sum_bT3 {n L : ℕ} {h : F[X]} (hh : h.degree < n) :
    (region4ATerm (F := F) L n h : ℝ) =
    (∑ da ∈ Finset.Ioc L n, ∑ dc ∈ Finset.Ioc L (n - da),
      ((n : ℝ) - (da : ℝ)) * ((n : ℝ) - (dc : ℝ)) * bT3 h da dc) * (Nat.card F : ℝ) ^ n := by
  rw [region4A_eq_crt_sum hh]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun da hda ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun dc hdc ↦ ?_
  rw [Finset.mem_Ioc] at hda hdc
  rw [bT3, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  rw [Set.Finite.mem_toFinset] at ha hc
  rw [fT3]
  by_cases hgh : EuclideanDomain.gcd a c ∣ h
  · simp only [hgh, ↓reduceIte]
    have hg_ne : EuclideanDomain.gcd a c ≠ 0 := fun h0 ↦
      ha.1.ne_zero (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_left a c))
    rw [norm_eq_pow_natDegree hg_ne, norm_eq_pow_natDegree ha.1.ne_zero,
      norm_eq_pow_natDegree hc.1.ne_zero, ha.2, hc.2]
    have hsub_a : ((n - da : ℕ) : ℝ) = (n : ℝ) - (da : ℝ) := Nat.cast_sub (by omega)
    have hsub_c : ((n - dc : ℕ) : ℝ) = (n : ℝ) - (dc : ℝ) := Nat.cast_sub (by omega)
    rw [hsub_a, hsub_c]
    have hqpos : (0 : ℝ) < (Nat.card F : ℝ) := Nat.cast_pos.mpr Nat.card_pos
    have hpow_eq : (Nat.card F : ℝ) ^ (n - da - dc + (EuclideanDomain.gcd a c).natDegree) *
        ((Nat.card F : ℝ) ^ da * (Nat.card F : ℝ) ^ dc) =
        (Nat.card F : ℝ) ^ (EuclideanDomain.gcd a c).natDegree * (Nat.card F : ℝ) ^ n := by
      rw [← pow_add, ← pow_add, ← pow_add]
      congr 1
      omega
    field_simp [hqpos.ne']
    linear_combination (moebius a : ℝ) * (moebius c : ℝ) * ((n : ℝ) - da) * ((n : ℝ) - dc) * hpow_eq
  · simp [hgh]

/-- Helper tail bound on `KT3 h d₁ d₂` over any subset of `{p : ℕ × ℕ | L ≤ p.1}`:
for any `1 ≤ r < |F|`, `∑'_{p : ℕ × ℕ, L ≤ p.1} |KT3 h p.1 p.2| ≤ C / r ^ L`. -/
lemma tsum_abs_KT3_ge_left_le {h : F[X]} (hh : h ≠ 0) {r : ℝ} (hr1 : 1 ≤ r) (hr : r < Nat.card F) :
    let C := ∑' p : {m : F[X] // m.Monic} × {m : F[X] // m.Monic},
      |kT3 h p.1.1 p.2.1| * r ^ p.1.1.natDegree
    Summable (fun p : ℕ × ℕ ↦ |KT3 (F := F) h p.1 p.2|) ∧
    ∀ L : ℕ,
      ∑' p : {p : ℕ × ℕ // L ≤ p.1}, |KT3 (F := F) h p.1.1 p.1.2| ≤ C / r ^ L := by
  have hr0 : 0 ≤ r := by linarith
  have hrpos : 0 < r := by linarith
  have hsum_w := (summable_abs_kT3_mul_pow hh hr0 hr).1
  have hdeg_w := summable_and_tsum_monicPoly_prod_by_degree
    (f := fun m₁ m₂ ↦ |kT3 h m₁ m₂| * r ^ m₁.natDegree) hsum_w
  have hsum_abs_KT3 : Summable fun p : ℕ × ℕ ↦ |KT3 (F := F) h p.1 p.2| := by
    refine hdeg_w.1.of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun p ↦ ?_
    rw [KT3]
    calc |∑ m₁ ∈ (monicOfDegree_finite (F := F) p.1).toFinset,
            ∑ m₂ ∈ (monicOfDegree_finite (F := F) p.2).toFinset, kT3 h m₁ m₂|
        ≤ ∑ m₁ ∈ (monicOfDegree_finite (F := F) p.1).toFinset,
            |∑ m₂ ∈ (monicOfDegree_finite (F := F) p.2).toFinset, kT3 h m₁ m₂| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m₁ ∈ (monicOfDegree_finite (F := F) p.1).toFinset,
            ∑ m₂ ∈ (monicOfDegree_finite (F := F) p.2).toFinset, |kT3 h m₁ m₂| :=
          Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m₁ ∈ (monicOfDegree_finite (F := F) p.1).toFinset,
            ∑ m₂ ∈ (monicOfDegree_finite (F := F) p.2).toFinset,
              |kT3 h m₁ m₂| * r ^ m₁.natDegree :=
          Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦
            le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hr1)
  refine ⟨hsum_abs_KT3, fun L ↦ ?_⟩
  have hrL_pos : 0 < r ^ L := pow_pos hrpos L
  rw [le_div_iff₀ hrL_pos, mul_comm, ← tsum_mul_left]
  have hle_sub : ∀ p : {p : ℕ × ℕ // L ≤ p.1},
      r ^ L * |KT3 (F := F) h p.1.1 p.1.2| ≤
        ∑ m₁ ∈ (monicOfDegree_finite (F := F) p.1.1).toFinset,
          ∑ m₂ ∈ (monicOfDegree_finite (F := F) p.1.2).toFinset,
            |kT3 h m₁ m₂| * r ^ m₁.natDegree := by
    rintro ⟨⟨d₁, d₂⟩, hd₁⟩
    rw [KT3]
    calc r ^ L * |∑ m₁ ∈ (monicOfDegree_finite (F := F) d₁).toFinset,
            ∑ m₂ ∈ (monicOfDegree_finite (F := F) d₂).toFinset, kT3 h m₁ m₂|
        ≤ r ^ L * ∑ m₁ ∈ (monicOfDegree_finite (F := F) d₁).toFinset,
            ∑ m₂ ∈ (monicOfDegree_finite (F := F) d₂).toFinset, |kT3 h m₁ m₂| := by
          refine mul_le_mul_of_nonneg_left ?_ hrL_pos.le
          exact (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ = ∑ m₁ ∈ (monicOfDegree_finite (F := F) d₁).toFinset,
            ∑ m₂ ∈ (monicOfDegree_finite (F := F) d₂).toFinset, |kT3 h m₁ m₂| * r ^ L := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ∑ m₁ ∈ (monicOfDegree_finite (F := F) d₁).toFinset,
            ∑ m₂ ∈ (monicOfDegree_finite (F := F) d₂).toFinset,
              |kT3 h m₁ m₂| * r ^ m₁.natDegree := by
          refine Finset.sum_le_sum fun m₁ hm₁ ↦ Finset.sum_le_sum fun m₂ _ ↦ ?_
          rw [Set.Finite.mem_toFinset] at hm₁
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr1 (hm₁.2 ▸ hd₁)) (abs_nonneg _)
  calc ∑' p : {p : ℕ × ℕ // L ≤ p.1}, r ^ L * |KT3 (F := F) h p.1.1 p.1.2|
      ≤ ∑' p : {p : ℕ × ℕ // L ≤ p.1},
          ∑ m₁ ∈ (monicOfDegree_finite (F := F) p.1.1).toFinset,
            ∑ m₂ ∈ (monicOfDegree_finite (F := F) p.1.2).toFinset,
              |kT3 h m₁ m₂| * r ^ m₁.natDegree :=
        Summable.tsum_le_tsum hle_sub ((hsum_abs_KT3.subtype _).mul_left _) (hdeg_w.1.subtype _)
    _ ≤ ∑' p : ℕ × ℕ,
          ∑ m₁ ∈ (monicOfDegree_finite (F := F) p.1).toFinset,
            ∑ m₂ ∈ (monicOfDegree_finite (F := F) p.2).toFinset,
              |kT3 h m₁ m₂| * r ^ m₁.natDegree :=
        tsum_subtype_le_tsum_of_nonneg hdeg_w.1
          (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
            mul_nonneg (abs_nonneg _) (pow_nonneg hr0 _))
          {p : ℕ × ℕ | L ≤ p.1}
    _ = ∑' p : {m : F[X] // m.Monic} × {m : F[X] // m.Monic},
          |kT3 h p.1.1 p.2.1| * r ^ p.1.1.natDegree := hdeg_w.2

/-- General exponential convergence of `T₃` to `𝔖_q h * q ^ n` for any `1 ≤ r < |F|`. -/
theorem T3_sub_singularSeries_le_of_lt {h : F[X]} (hh : h ≠ 0) {r : ℝ}
    (hr1 : 1 ≤ r) (hr : r < Nat.card F) :
    ∃ C : ℝ, 0 ≤ C ∧ C = 5 * redCost h r ∧ ∀ n L : ℕ, 2 * L ≤ n → h.degree < n →
      |(∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset,
          (vonMangoldtLe L f : ℝ) * (vonMangoldtLe L (f + h) : ℝ)) -
        𝔖_q h * (Nat.card F : ℝ) ^ n| ≤
        C * ((n : ℝ) + 1) ^ 2 * (Nat.card F : ℝ) ^ n / r ^ L := by
  have hr0 : 0 ≤ r := by linarith
  have hrpos : 0 < r := by linarith
  set C₀ : ℝ := ∑' p : {m : F[X] // m.Monic} × {m : F[X] // m.Monic},
    |kT3 h p.1.1 p.2.1| * r ^ p.1.1.natDegree
  have hC₀_nn : 0 ≤ C₀ := tsum_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hr0 _)
  obtain ⟨hsum_abs_KT3, htail_left⟩ := tsum_abs_KT3_ge_left_le (F := F) hh hr1 hr
  have hKT3 := summable_and_tsum_KT3_eq_singularSeries (F := F) hh
  refine ⟨5 * C₀, by linarith, congrArg (fun t => 5 * t)
    (summable_abs_kT3_mul_pow hh hr0 hr).2, fun n L hL hhdeg ↦ ?_⟩
  have hq_nonneg : (0 : ℝ) ≤ (Nat.card F : ℝ) ^ n := by positivity
  have hdiff_factor :
      (∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset,
          (vonMangoldtLe L f : ℝ) * (vonMangoldtLe L (f + h) : ℝ)) -
        𝔖_q h * (Nat.card F : ℝ) ^ n =
      ((∑ da ∈ Finset.range (L + 1), ∑ dc ∈ Finset.range (L + 1),
          ((n : ℝ) - (da : ℝ)) * ((n : ℝ) - (dc : ℝ)) * bT3 h da dc) - 𝔖_q h) *
        (Nat.card F : ℝ) ^ n := by
    rw [T3_real_eq_sum_bT3 hL hhdeg]; ring
  rw [hdiff_factor, abs_mul, abs_of_nonneg hq_nonneg]
  -- Apply 2D Abel summation
  have habel := abel_sum_bilinear (bT3 (F := F) h) (n : ℝ) L
  dsimp only at habel
  simp_rw [← KT3_eq_sum_bT3 h] at habel
  -- Split `𝔖_q h = ∑'_{p} KT3 p` into `S = range L ×ˢ range L` and its complement
  set Box : Finset (ℕ × ℕ) := Finset.range L ×ˢ Finset.range L
  set BoxSet : Set (ℕ × ℕ) := (Box : Set (ℕ × ℕ))
  set BoxC : Set (ℕ × ℕ) := BoxSetᶜ
  have hsplit := hKT3.1.tsum_subtype_add_tsum_subtype_compl BoxSet
  rw [hKT3.2] at hsplit
  have hBox_eq : ∑' p : BoxSet, KT3 (F := F) h p.1.1 p.1.2 =
      ∑ d₁ ∈ Finset.range L, ∑ d₂ ∈ Finset.range L, KT3 (F := F) h d₁ d₂ := by
    rw [tsum_fintype]
    calc ∑ p : BoxSet, KT3 (F := F) h p.1.1 p.1.2
        = ∑ p ∈ Box, KT3 (F := F) h p.1 p.2 :=
          Finset.sum_coe_sort Box (fun p : ℕ × ℕ ↦ KT3 (F := F) h p.1 p.2)
      _ = ∑ d₁ ∈ Finset.range L, ∑ d₂ ∈ Finset.range L, KT3 (F := F) h d₁ d₂ :=
          Finset.sum_product' _ _ _
  have hsub_eq :
      (∑ da ∈ Finset.range (L + 1), ∑ dc ∈ Finset.range (L + 1),
          ((n : ℝ) - (da : ℝ)) * ((n : ℝ) - (dc : ℝ)) * bT3 h da dc) - 𝔖_q h =
      ((n : ℝ) - (L : ℝ)) ^ 2 * KT3 h L L +
      ((n : ℝ) - (L : ℝ)) * (∑ d₁ ∈ Finset.range L, KT3 h d₁ L) +
      ((n : ℝ) - (L : ℝ)) * (∑ d₂ ∈ Finset.range L, KT3 h L d₂) -
      ∑' p : BoxC, KT3 h p.1.1 p.1.2 := by
    linarith
  have hfin_ge_left : ∀ s : Finset (ℕ × ℕ), (∀ p ∈ s, L ≤ p.1) →
      ∑ p ∈ s, |KT3 (F := F) h p.1 p.2| ≤ C₀ / r ^ L := by
    intro s hs
    have h1 : ∑ p ∈ s, |KT3 (F := F) h p.1 p.2| =
        ∑ p ∈ s.attach, |KT3 (F := F) h p.1.1 p.1.2| := (Finset.sum_attach s _).symm
    let emb : {p // p ∈ s} ↪ {p : ℕ × ℕ // L ≤ p.1} :=
      ⟨fun p ↦ ⟨p.1, hs p.1 p.2⟩,
       fun _ _ hEq ↦ Subtype.ext (congrArg (Subtype.val : {p : ℕ × ℕ // L ≤ p.1} → ℕ × ℕ) hEq)⟩
    have h2 : ∑ p ∈ s.attach, |KT3 (F := F) h p.1.1 p.1.2| =
        ∑ q ∈ s.attach.map emb, |KT3 (F := F) h q.1.1 q.1.2| := by
      rw [Finset.sum_map]; rfl
    rw [h1, h2]
    exact ((hsum_abs_KT3.subtype _).sum_le_tsum _ (fun _ _ ↦ abs_nonneg _)).trans (htail_left L)
  have hKLL : |KT3 (F := F) h L L| ≤ C₀ / r ^ L := by
    simpa using hfin_ge_left {(L, L)} (fun p hp ↦ by rw [Finset.mem_singleton.mp hp])
  have hrow : |∑ d₂ ∈ Finset.range L, KT3 (F := F) h L d₂| ≤ C₀ / r ^ L := by
    calc |∑ d₂ ∈ Finset.range L, KT3 (F := F) h L d₂|
        ≤ ∑ d₂ ∈ Finset.range L, |KT3 (F := F) h L d₂| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ p ∈ (Finset.range L).image (fun d₂ ↦ (L, d₂)), |KT3 (F := F) h p.1 p.2| := by
          rw [Finset.sum_image (fun _ _ _ _ hEq ↦ congrArg Prod.snd hEq)]
      _ ≤ C₀ / r ^ L := hfin_ge_left _ fun p hp ↦ by
          obtain ⟨d₂, _, rfl⟩ := Finset.mem_image.mp hp; exact le_rfl
  have hcol : |∑ d₁ ∈ Finset.range L, KT3 (F := F) h d₁ L| ≤ C₀ / r ^ L := by
    have hsym : ∑ d₁ ∈ Finset.range L, KT3 (F := F) h d₁ L =
        ∑ d₁ ∈ Finset.range L, KT3 (F := F) h L d₁ :=
      Finset.sum_congr rfl fun d₁ _ ↦ KT3_symm h d₁ L
    rw [hsym]
    exact hrow
  have hcompl : |∑' p : BoxC, KT3 (F := F) h p.1.1 p.1.2| ≤ 2 * (C₀ / r ^ L) := by
    have h1 : |∑' p : BoxC, KT3 (F := F) h p.1.1 p.1.2| ≤
        ∑' p : BoxC, |KT3 (F := F) h p.1.1 p.1.2| :=
      abs_tsum_le_tsum_abs (hsum_abs_KT3.subtype (· ∈ BoxC))
    set A₁ : Set (ℕ × ℕ) := {p | L ≤ p.1}
    set A₂ : Set (ℕ × ℕ) := {p | L ≤ p.2}
    have hpt : ∀ p : ℕ × ℕ,
        BoxC.indicator (fun p ↦ |KT3 (F := F) h p.1 p.2|) p ≤
        A₁.indicator (fun p ↦ |KT3 (F := F) h p.1 p.2|) p +
        A₂.indicator (fun p ↦ |KT3 (F := F) h p.1 p.2|) p := by
      intro p
      by_cases hp : p ∈ BoxC
      · rw [Set.indicator_of_mem hp]
        have hnot : ¬ (p.1 < L ∧ p.2 < L) := by
          simpa [BoxC, BoxSet, Box, Finset.mem_product, Finset.mem_range] using hp
        by_cases h1p : L ≤ p.1
        · rw [Set.indicator_of_mem (show p ∈ A₁ from h1p)]
          linarith [Set.indicator_nonneg (s := A₂) (fun q _ ↦ abs_nonneg (KT3 (F := F) h q.1 q.2)) p]
        · have h2p : L ≤ p.2 := by omega
          rw [Set.indicator_of_mem (show p ∈ A₂ from h2p)]
          linarith [Set.indicator_nonneg (s := A₁) (fun q _ ↦ abs_nonneg (KT3 (F := F) h q.1 q.2)) p]
      · rw [Set.indicator_of_notMem hp]
        exact add_nonneg
          (Set.indicator_nonneg (fun q _ ↦ abs_nonneg _) p)
          (Set.indicator_nonneg (fun q _ ↦ abs_nonneg _) p)
    have hsum_A1 := hsum_abs_KT3.indicator A₁
    have hsum_A2 := hsum_abs_KT3.indicator A₂
    have h2 : ∑' p : BoxC, |KT3 (F := F) h p.1.1 p.1.2| ≤
        (∑' p : A₁, |KT3 (F := F) h p.1.1 p.1.2|) +
        (∑' p : A₂, |KT3 (F := F) h p.1.1 p.1.2|) := by
      rw [tsum_subtype_eq_tsum_indicator' hsum_abs_KT3 BoxC,
        tsum_subtype_eq_tsum_indicator' hsum_abs_KT3 A₁,
        tsum_subtype_eq_tsum_indicator' hsum_abs_KT3 A₂, ← hsum_A1.tsum_add hsum_A2]
      exact Summable.tsum_le_tsum hpt (hsum_abs_KT3.indicator BoxC) (hsum_A1.add hsum_A2)
    have hA2_eq : ∑' p : A₂, |KT3 (F := F) h p.1.1 p.1.2| =
        ∑' p : A₁, |KT3 (F := F) h p.1.1 p.1.2| := by
      let sw : A₂ ≃ A₁ :=
        { toFun := fun ⟨⟨a, b⟩, hb⟩ ↦ ⟨(b, a), hb⟩
          invFun := fun ⟨⟨a, b⟩, ha⟩ ↦ ⟨(b, a), ha⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
      calc ∑' p : A₂, |KT3 (F := F) h p.1.1 p.1.2|
          = ∑' p : A₂, |KT3 (F := F) h (sw p).1.1 (sw p).1.2| :=
            tsum_congr fun ⟨⟨a, b⟩, _⟩ ↦ by rw [KT3_symm]; rfl
        _ = ∑' p : A₁, |KT3 (F := F) h p.1.1 p.1.2| :=
            Equiv.tsum_eq sw (fun p : A₁ ↦ |KT3 (F := F) h p.1.1 p.1.2|)
    have hA1_le : ∑' p : A₁, |KT3 (F := F) h p.1.1 p.1.2| ≤ C₀ / r ^ L := htail_left L
    linarith
  have hnL_nn : (0 : ℝ) ≤ (n : ℝ) - (L : ℝ) := by
    have : (L : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : L ≤ n)
    linarith
  have hnL_le : (n : ℝ) - (L : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) L]
  have hn1_ge : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hsq_ge1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
  have hlin_le_sq : (n : ℝ) - (L : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
  have hsq_le_sq : ((n : ℝ) - (L : ℝ)) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
  have hCr_nn : 0 ≤ C₀ / r ^ L := div_nonneg hC₀_nn (pow_pos hrpos L).le
  have hcoeff_le :
      |(∑ da ∈ Finset.range (L + 1), ∑ dc ∈ Finset.range (L + 1),
          ((n : ℝ) - (da : ℝ)) * ((n : ℝ) - (dc : ℝ)) * bT3 h da dc) - 𝔖_q h| ≤
      (5 * C₀) * ((n : ℝ) + 1) ^ 2 / r ^ L := by
    rw [hsub_eq]
    have htri : |((n : ℝ) - (L : ℝ)) ^ 2 * KT3 h L L +
        ((n : ℝ) - (L : ℝ)) * (∑ d₁ ∈ Finset.range L, KT3 h d₁ L) +
        ((n : ℝ) - (L : ℝ)) * (∑ d₂ ∈ Finset.range L, KT3 h L d₂) -
        ∑' p : BoxC, KT3 h p.1.1 p.1.2| ≤
        ((n : ℝ) - (L : ℝ)) ^ 2 * |KT3 h L L| +
        ((n : ℝ) - (L : ℝ)) * |∑ d₁ ∈ Finset.range L, KT3 h d₁ L| +
        ((n : ℝ) - (L : ℝ)) * |∑ d₂ ∈ Finset.range L, KT3 h L d₂| +
        |∑' p : BoxC, KT3 h p.1.1 p.1.2| := by
      have h1 := abs_sub
        (((n : ℝ) - (L : ℝ)) ^ 2 * KT3 h L L +
          ((n : ℝ) - (L : ℝ)) * (∑ d₁ ∈ Finset.range L, KT3 h d₁ L) +
          ((n : ℝ) - (L : ℝ)) * (∑ d₂ ∈ Finset.range L, KT3 h L d₂))
        (∑' p : BoxC, KT3 h p.1.1 p.1.2)
      have h2 := abs_add_le
        (((n : ℝ) - (L : ℝ)) ^ 2 * KT3 h L L +
          ((n : ℝ) - (L : ℝ)) * (∑ d₁ ∈ Finset.range L, KT3 h d₁ L))
        (((n : ℝ) - (L : ℝ)) * (∑ d₂ ∈ Finset.range L, KT3 h L d₂))
      have h3 := abs_add_le
        (((n : ℝ) - (L : ℝ)) ^ 2 * KT3 h L L)
        (((n : ℝ) - (L : ℝ)) * (∑ d₁ ∈ Finset.range L, KT3 h d₁ L))
      have habs_sq : |((n : ℝ) - (L : ℝ)) ^ 2 * KT3 h L L| =
          ((n : ℝ) - (L : ℝ)) ^ 2 * |KT3 h L L| := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      have habs_d1 : |((n : ℝ) - (L : ℝ)) * (∑ d₁ ∈ Finset.range L, KT3 h d₁ L)| =
          ((n : ℝ) - (L : ℝ)) * |∑ d₁ ∈ Finset.range L, KT3 h d₁ L| := by
        rw [abs_mul, abs_of_nonneg hnL_nn]
      have habs_d2 : |((n : ℝ) - (L : ℝ)) * (∑ d₂ ∈ Finset.range L, KT3 h L d₂)| =
          ((n : ℝ) - (L : ℝ)) * |∑ d₂ ∈ Finset.range L, KT3 h L d₂| := by
        rw [abs_mul, abs_of_nonneg hnL_nn]
      linarith
    have hb1 : ((n : ℝ) - (L : ℝ)) ^ 2 * |KT3 h L L| ≤ ((n : ℝ) + 1) ^ 2 * (C₀ / r ^ L) :=
      mul_le_mul hsq_le_sq hKLL (abs_nonneg _) (by positivity)
    have hb2 : ((n : ℝ) - (L : ℝ)) * |∑ d₁ ∈ Finset.range L, KT3 h d₁ L| ≤
        ((n : ℝ) + 1) ^ 2 * (C₀ / r ^ L) :=
      mul_le_mul hlin_le_sq hcol (abs_nonneg _) (by positivity)
    have hb3 : ((n : ℝ) - (L : ℝ)) * |∑ d₂ ∈ Finset.range L, KT3 h L d₂| ≤
        ((n : ℝ) + 1) ^ 2 * (C₀ / r ^ L) :=
      mul_le_mul hlin_le_sq hrow (abs_nonneg _) (by positivity)
    have hb4 : |∑' p : BoxC, KT3 h p.1.1 p.1.2| ≤
        2 * (((n : ℝ) + 1) ^ 2 * (C₀ / r ^ L)) := by
      have : C₀ / r ^ L ≤ ((n : ℝ) + 1) ^ 2 * (C₀ / r ^ L) :=
        le_mul_of_one_le_left hCr_nn hsq_ge1
      linarith
    have hsum5 : ((n : ℝ) + 1) ^ 2 * (C₀ / r ^ L) + ((n : ℝ) + 1) ^ 2 * (C₀ / r ^ L) +
        ((n : ℝ) + 1) ^ 2 * (C₀ / r ^ L) + 2 * (((n : ℝ) + 1) ^ 2 * (C₀ / r ^ L)) =
        5 * C₀ * ((n : ℝ) + 1) ^ 2 / r ^ L := by ring
    linarith
  calc |(∑ da ∈ Finset.range (L + 1), ∑ dc ∈ Finset.range (L + 1),
          ((n : ℝ) - (da : ℝ)) * ((n : ℝ) - (dc : ℝ)) * bT3 h da dc) - 𝔖_q h| *
          (Nat.card F : ℝ) ^ n
      ≤ (5 * C₀ * ((n : ℝ) + 1) ^ 2 / r ^ L) * (Nat.card F : ℝ) ^ n :=
        mul_le_mul_of_nonneg_right hcoeff_le hq_nonneg
    _ = 5 * C₀ * ((n : ℝ) + 1) ^ 2 * (Nat.card F : ℝ) ^ n / r ^ L := by ring

/-- Convergence of `T₃` at `r = √q`:
`|T₃ - 𝔖_q h * q ^ n| ≤ C * (n + 1)^2 * q ^ (n - L / 2)` for all `2 * L ≤ n` and `h.degree < n`. -/
theorem T3_sub_singularSeries_le {h : F[X]} (hh : h ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ C = 5 * redCost h (Real.sqrt (Nat.card F)) ∧ ∀ n L : ℕ, 2 * L ≤ n → h.degree < n →
      |(∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset,
          (vonMangoldtLe L f : ℝ) * (vonMangoldtLe L (f + h) : ℝ)) -
        𝔖_q h * (Nat.card F : ℝ) ^ n| ≤
        C * ((n : ℝ) + 1) ^ 2 * (Nat.card F : ℝ) ^ ((n : ℝ) - (L : ℝ) / 2) := by
  set q : ℝ := (Nat.card F : ℝ)
  have hq2 : (2 : ℝ) ≤ q := by
    simp only [q]
    exact_mod_cast (Nat.succ_le_of_lt (Finite.one_lt_card : 1 < Nat.card F))
  have hqpos : 0 < q := by linarith
  have hr1 : 1 ≤ Real.sqrt q := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith)
  have hrlt : Real.sqrt q < q := by
    have h1 : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt hqpos.le
    have h2 : 1 < Real.sqrt q := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
    nlinarith
  obtain ⟨C, hC0, heq, hC⟩ := T3_sub_singularSeries_le_of_lt (F := F) hh hr1 hrlt
  refine ⟨C, hC0, heq, fun n L hL hhdeg ↦ ?_⟩
  calc |(∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset,
          (vonMangoldtLe L f : ℝ) * (vonMangoldtLe L (f + h) : ℝ)) -
        𝔖_q h * q ^ n|
      ≤ C * ((n : ℝ) + 1) ^ 2 * q ^ n / (Real.sqrt q) ^ L := hC n L hL hhdeg
    _ = C * ((n : ℝ) + 1) ^ 2 * (q ^ n / (Real.sqrt q) ^ L) := by ring
    _ = C * ((n : ℝ) + 1) ^ 2 * q ^ ((n : ℝ) - (L : ℝ) / 2) := by
        rw [pow_div_sqrt_pow_eq_rpow hqpos n L]

/-- **Main-Term Convergence (`2 * M₁ - T₃`)**: general `(n, L)` form for `2 * L ≤ n`, `h.degree < n`. -/
theorem main_term_sub_singularSeries_le_general {h : F[X]} (hh : h ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ C = 7 * redCost h (Real.sqrt (Nat.card F)) ∧ ∀ n L : ℕ, 2 * L ≤ n → h.degree < n →
      |(2 * M1Term (F := F) L n h -
          ∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset,
            (vonMangoldtLe L f : ℝ) * (vonMangoldtLe L (f + h) : ℝ)) -
        𝔖_q h * (Nat.card F : ℝ) ^ n| ≤
        C * ((n : ℝ) + 1) ^ 2 * (Nat.card F : ℝ) ^ ((n : ℝ) - (L : ℝ) / 2) := by
  obtain ⟨C₁, hC₁, heq₁, hM₁⟩ := M1_sub_singularSeries_le (F := F) hh
  obtain ⟨C₃, hC₃, heq₃, hT₃⟩ := T3_sub_singularSeries_le (F := F) hh
  refine ⟨2 * C₁ + C₃, by linarith, by rw [heq₁, heq₃]; ring, fun n L hL hhdeg ↦ ?_⟩
  have h1 := hM₁ n L (by omega)
  have h3 := hT₃ n L hL hhdeg
  have hrew : (2 * M1Term (F := F) L n h -
        ∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset,
          (vonMangoldtLe L f : ℝ) * (vonMangoldtLe L (f + h) : ℝ)) -
      𝔖_q h * (Nat.card F : ℝ) ^ n =
      2 * (M1Term (F := F) L n h - 𝔖_q h * (Nat.card F : ℝ) ^ n) -
      ((∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset,
          (vonMangoldtLe L f : ℝ) * (vonMangoldtLe L (f + h) : ℝ)) -
        𝔖_q h * (Nat.card F : ℝ) ^ n) := by ring
  rw [hrew]
  have hqpos : (0 : ℝ) < (Nat.card F : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  have hrpow_nn : 0 ≤ (Nat.card F : ℝ) ^ ((n : ℝ) - (L : ℝ) / 2) :=
    Real.rpow_nonneg hqpos.le _
  have hn1 : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 2 := by
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  have htri : |2 * (M1Term (F := F) L n h - 𝔖_q h * (Nat.card F : ℝ) ^ n) -
      ((∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset,
          (vonMangoldtLe L f : ℝ) * (vonMangoldtLe L (f + h) : ℝ)) -
        𝔖_q h * (Nat.card F : ℝ) ^ n)| ≤
      2 * |M1Term (F := F) L n h - 𝔖_q h * (Nat.card F : ℝ) ^ n| +
      |(∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset,
          (vonMangoldtLe L f : ℝ) * (vonMangoldtLe L (f + h) : ℝ)) -
        𝔖_q h * (Nat.card F : ℝ) ^ n| := by
    have := abs_sub (2 * (M1Term (F := F) L n h - 𝔖_q h * (Nat.card F : ℝ) ^ n))
      ((∑ f ∈ (monicOfDegree_finite (F := F) n).toFinset,
          (vonMangoldtLe L f : ℝ) * (vonMangoldtLe L (f + h) : ℝ)) -
        𝔖_q h * (Nat.card F : ℝ) ^ n)
    rwa [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at this
  have hM1_sq : C₁ * ((n : ℝ) + 1) * (Nat.card F : ℝ) ^ ((n : ℝ) - (L : ℝ) / 2) ≤
      C₁ * ((n : ℝ) + 1) ^ 2 * (Nat.card F : ℝ) ^ ((n : ℝ) - (L : ℝ) / 2) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn1 hC₁) hrpow_nn
  nlinarith

/-- Helper: at `L = 9 * n / 20`, `((n : ℝ) + 1)^2 * q^(n - L/2) ≤ C' * q^((1 - 1/10) * n)`. -/
lemma sq_mul_rpow_nine_twentieths_le {q : ℝ} (hq : 1 < q) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ n : ℕ,
      ((n : ℝ) + 1) ^ 2 * q ^ ((n : ℝ) - ((9 * n / 20 : ℕ) : ℝ) / 2) ≤
        C' * q ^ ((1 - 1 / 10 : ℝ) * (n : ℝ)) := by
  have hqpos : 0 < q := by linarith
  have hb : 1 < q ^ (1 / 8 : ℝ) := Real.one_lt_rpow hq (by norm_num)
  obtain ⟨C₀, hC₀, hpow⟩ := exists_sq_le_mul_pow hb
  refine ⟨C₀ * q ^ (1 / 2 : ℝ), by positivity, fun n ↦ ?_⟩
  have hdiv_le : (9 * (n : ℝ)) / 20 - 1 ≤ ((9 * n / 20 : ℕ) : ℝ) := by
    have hnat : 9 * n < 20 * (9 * n / 20 + 1) := by omega
    have hreal : (9 * (n : ℝ)) < 20 * (((9 * n / 20 : ℕ) : ℝ) + 1) := by exact_mod_cast hnat
    linarith
  have hexp_le : (n : ℝ) - ((9 * n / 20 : ℕ) : ℝ) / 2 ≤
      (1 - 1 / 10 : ℝ) * (n : ℝ) - (1 / 8 : ℝ) * (n : ℝ) + (1 / 2 : ℝ) := by
    linarith
  have hrpow_le : q ^ ((n : ℝ) - ((9 * n / 20 : ℕ) : ℝ) / 2) ≤
      q ^ ((1 - 1 / 10 : ℝ) * (n : ℝ) - (1 / 8 : ℝ) * (n : ℝ) + (1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hq.le hexp_le
  have hsplit : q ^ ((1 - 1 / 10 : ℝ) * (n : ℝ) - (1 / 8 : ℝ) * (n : ℝ) + (1 / 2 : ℝ)) =
      q ^ ((1 - 1 / 10 : ℝ) * (n : ℝ)) * q ^ (-(1 / 8 : ℝ) * (n : ℝ)) * q ^ (1 / 2 : ℝ) := by
    rw [Real.rpow_add hqpos, sub_eq_add_neg, Real.rpow_add hqpos, neg_mul]
  have hcancel : (q ^ (1 / 8 : ℝ)) ^ n * q ^ (-(1 / 8 : ℝ) * (n : ℝ)) = 1 := by
    rw [← Real.rpow_natCast (q ^ (1 / 8 : ℝ)) n, ← Real.rpow_mul hqpos.le, ← Real.rpow_add hqpos]
    have : (1 / 8 : ℝ) * (n : ℝ) + -(1 / 8 : ℝ) * (n : ℝ) = 0 := by ring
    rw [this, Real.rpow_zero]
  calc ((n : ℝ) + 1) ^ 2 * q ^ ((n : ℝ) - ((9 * n / 20 : ℕ) : ℝ) / 2)
      ≤ (C₀ * (q ^ (1 / 8 : ℝ)) ^ n) *
          (q ^ ((1 - 1 / 10 : ℝ) * (n : ℝ)) * q ^ (-(1 / 8 : ℝ) * (n : ℝ)) * q ^ (1 / 2 : ℝ)) :=
        mul_le_mul (hpow n) (hsplit ▸ hrpow_le) (Real.rpow_nonneg hqpos.le _) (by positivity)
    _ = (C₀ * q ^ (1 / 2 : ℝ)) * q ^ ((1 - 1 / 10 : ℝ) * (n : ℝ)) *
          ((q ^ (1 / 8 : ℝ)) ^ n * q ^ (-(1 / 8 : ℝ) * (n : ℝ))) := by ring
    _ = C₀ * q ^ (1 / 2 : ℝ) * q ^ ((1 - 1 / 10 : ℝ) * (n : ℝ)) := by rw [hcancel, mul_one]

/-- **Region 4A bound (general `1 ≤ r < |F|`)**:
`|(region4ATerm L n h : ℝ)| ≤ C * (n + 1)^2 * q ^ n / r ^ L` for all `n, L` with `h.degree < n`. -/
theorem region4A_bound_of_lt {h : F[X]} (hh : h ≠ 0) {r : ℝ}
    (hr1 : 1 ≤ r) (hr : r < Nat.card F) :
    ∃ C : ℝ, 0 ≤ C ∧ C = 4 * redCost h r ∧ ∀ n L : ℕ, h.degree < n →
      |(region4ATerm (F := F) L n h : ℝ)| ≤
        C * ((n : ℝ) + 1) ^ 2 * (Nat.card F : ℝ) ^ n / r ^ L := by
  have hr0 : 0 ≤ r := by linarith
  have hrpos : 0 < r := by linarith
  set C₀ : ℝ := ∑' p : {m : F[X] // m.Monic} × {m : F[X] // m.Monic},
    |kT3 h p.1.1 p.2.1| * r ^ p.1.1.natDegree
  have hC₀_nn : 0 ≤ C₀ := tsum_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hr0 _)
  obtain ⟨hsum_abs_KT3, htail_left⟩ := tsum_abs_KT3_ge_left_le (F := F) hh hr1 hr
  refine ⟨4 * C₀, by linarith, congrArg (fun t => 4 * t)
    (summable_abs_kT3_mul_pow hh hr0 hr).2, fun n L hhdeg ↦ ?_⟩
  have hq_nonneg : (0 : ℝ) ≤ (Nat.card F : ℝ) ^ n := by positivity
  rw [region4A_real_eq_sum_bT3 hhdeg, abs_mul, abs_of_nonneg hq_nonneg]
  have hfin_ge_left : ∀ s : Finset (ℕ × ℕ), (∀ p ∈ s, L ≤ p.1) →
      ∑ p ∈ s, |KT3 (F := F) h p.1 p.2| ≤ C₀ / r ^ L := by
    intro s hs
    have h1 : ∑ p ∈ s, |KT3 (F := F) h p.1 p.2| =
        ∑ p ∈ s.attach, |KT3 (F := F) h p.1.1 p.1.2| := (Finset.sum_attach s _).symm
    let emb : {p // p ∈ s} ↪ {p : ℕ × ℕ // L ≤ p.1} :=
      ⟨fun p ↦ ⟨p.1, hs p.1 p.2⟩,
       fun _ _ hEq ↦ Subtype.ext (congrArg (Subtype.val : {p : ℕ × ℕ // L ≤ p.1} → ℕ × ℕ) hEq)⟩
    have h2 : ∑ p ∈ s.attach, |KT3 (F := F) h p.1.1 p.1.2| =
        ∑ q ∈ s.attach.map emb, |KT3 (F := F) h q.1.1 q.1.2| := by
      rw [Finset.sum_map]; rfl
    rw [h1, h2]
    exact ((hsum_abs_KT3.subtype _).sum_le_tsum _ (fun _ _ ↦ abs_nonneg _)).trans (htail_left L)
  have hbox_le : ∀ a b : ℕ, L ≤ a →
      ∑ da ∈ Finset.Ioc L n, ∑ dc ∈ Finset.Ioc L n,
        |KT3 (F := F) h (da - (if a = L then 1 else 0)) (dc - (if b = L then 1 else 0))| ≤
      C₀ / r ^ L := by
    intro a b _
    -- Prove directly for the 4 shifts via `Finset.sum_product'` and `Finset.sum_image`!
    set fshift : ℕ × ℕ → ℕ × ℕ := fun p ↦
      (p.1 - (if a = L then 1 else 0), p.2 - (if b = L then 1 else 0))
    have hinj : Set.InjOn fshift ↑(Finset.Ioc L n ×ˢ Finset.Ioc L n) := by
      intro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ hEq
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Ioc] at h₁ h₂
      have hx : x₁ - (if a = L then 1 else 0) = x₂ - (if a = L then 1 else 0) :=
        congrArg Prod.fst hEq
      have hy : y₁ - (if b = L then 1 else 0) = y₂ - (if b = L then 1 else 0) :=
        congrArg Prod.snd hEq
      have hx_eq : x₁ = x₂ := by split_ifs at hx <;> omega
      have hy_eq : y₁ = y₂ := by split_ifs at hy <;> omega
      exact Prod.ext hx_eq hy_eq
    rw [← Finset.sum_product']
    have himg : ∑ p ∈ Finset.Ioc L n ×ˢ Finset.Ioc L n,
          |KT3 (F := F) h (fshift p).1 (fshift p).2| =
        ∑ q ∈ (Finset.Ioc L n ×ˢ Finset.Ioc L n).image fshift,
          |KT3 (F := F) h q.1 q.2| :=
      (Finset.sum_image (f := fun q : ℕ × ℕ ↦ |KT3 (F := F) h q.1 q.2|) hinj).symm
    change ∑ p ∈ Finset.Ioc L n ×ˢ Finset.Ioc L n,
        |KT3 (F := F) h (fshift p).1 (fshift p).2| ≤ C₀ / r ^ L
    rw [himg]
    refine hfin_ge_left _ fun q hq ↦ ?_
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp hq
    rw [Finset.mem_product, Finset.mem_Ioc, Finset.mem_Ioc] at hxy
    dsimp only [fshift]
    split_ifs <;> omega
  have hsum_b : ∑ da ∈ Finset.Ioc L n, ∑ dc ∈ Finset.Ioc L (n - da), |bT3 (F := F) h da dc| ≤
      4 * (C₀ / r ^ L) := by
    have hsub_dc : ∑ da ∈ Finset.Ioc L n, ∑ dc ∈ Finset.Ioc L (n - da), |bT3 (F := F) h da dc| ≤
        ∑ da ∈ Finset.Ioc L n, ∑ dc ∈ Finset.Ioc L n, |bT3 (F := F) h da dc| := by
      refine Finset.sum_le_sum fun da _ ↦ ?_
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun dc hdc ↦ ?_) (fun _ _ _ ↦ abs_nonneg _)
      rw [Finset.mem_Ioc] at hdc ⊢
      omega
    have hterm : ∀ da ∈ Finset.Ioc L n, ∀ dc ∈ Finset.Ioc L n,
        |bT3 (F := F) h da dc| ≤
          |KT3 (F := F) h da dc| + |KT3 (F := F) h (da - 1) dc| +
          |KT3 (F := F) h da (dc - 1)| + |KT3 (F := F) h (da - 1) (dc - 1)| := by
      intro da hda dc hdc
      rw [Finset.mem_Ioc] at hda hdc
      have hfd := fin_diff_bilinear (bT3 (F := F) h) (by omega : 1 ≤ da) (by omega : 1 ≤ dc)
      dsimp only at hfd
      simp_rw [← KT3_eq_sum_bT3 h] at hfd
      rw [hfd]
      have h1 := abs_add_le
        (KT3 (F := F) h da dc - KT3 (F := F) h (da - 1) dc - KT3 (F := F) h da (dc - 1))
        (KT3 (F := F) h (da - 1) (dc - 1))
      have h2 := abs_sub (KT3 (F := F) h da dc - KT3 (F := F) h (da - 1) dc)
        (KT3 (F := F) h da (dc - 1))
      have h3 := abs_sub (KT3 (F := F) h da dc) (KT3 (F := F) h (da - 1) dc)
      linarith
    have hle4 : ∑ da ∈ Finset.Ioc L n, ∑ dc ∈ Finset.Ioc L n, |bT3 (F := F) h da dc| ≤
        (∑ da ∈ Finset.Ioc L n, ∑ dc ∈ Finset.Ioc L n, |KT3 (F := F) h da dc|) +
        (∑ da ∈ Finset.Ioc L n, ∑ dc ∈ Finset.Ioc L n, |KT3 (F := F) h (da - 1) dc|) +
        (∑ da ∈ Finset.Ioc L n, ∑ dc ∈ Finset.Ioc L n, |KT3 (F := F) h da (dc - 1)|) +
        (∑ da ∈ Finset.Ioc L n, ∑ dc ∈ Finset.Ioc L n, |KT3 (F := F) h (da - 1) (dc - 1)|) := by
      simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun da hda ↦ Finset.sum_le_sum fun dc hdc ↦ hterm da hda dc hdc
    have hs1 : ∑ da ∈ Finset.Ioc L n, ∑ dc ∈ Finset.Ioc L n, |KT3 (F := F) h da dc| ≤
        C₀ / r ^ L := by simpa using hbox_le (L + 1) (L + 1) (by omega)
    have hs2 : ∑ da ∈ Finset.Ioc L n, ∑ dc ∈ Finset.Ioc L n, |KT3 (F := F) h (da - 1) dc| ≤
        C₀ / r ^ L := by simpa using hbox_le L (L + 1) le_rfl
    have hs3 : ∑ da ∈ Finset.Ioc L n, ∑ dc ∈ Finset.Ioc L n, |KT3 (F := F) h da (dc - 1)| ≤
        C₀ / r ^ L := by simpa using hbox_le (L + 1) L (by omega)
    have hs4 : ∑ da ∈ Finset.Ioc L n, ∑ dc ∈ Finset.Ioc L n, |KT3 (F := F) h (da - 1) (dc - 1)| ≤
        C₀ / r ^ L := by simpa using hbox_le L L le_rfl
    linarith
  have hcoeff_le : |∑ da ∈ Finset.Ioc L n, ∑ dc ∈ Finset.Ioc L (n - da),
        ((n : ℝ) - (da : ℝ)) * ((n : ℝ) - (dc : ℝ)) * bT3 h da dc| ≤
      4 * C₀ * ((n : ℝ) + 1) ^ 2 / r ^ L := by
    calc |∑ da ∈ Finset.Ioc L n, ∑ dc ∈ Finset.Ioc L (n - da),
            ((n : ℝ) - (da : ℝ)) * ((n : ℝ) - (dc : ℝ)) * bT3 h da dc|
        ≤ ∑ da ∈ Finset.Ioc L n, |∑ dc ∈ Finset.Ioc L (n - da),
            ((n : ℝ) - (da : ℝ)) * ((n : ℝ) - (dc : ℝ)) * bT3 h da dc| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ da ∈ Finset.Ioc L n, ∑ dc ∈ Finset.Ioc L (n - da),
            |((n : ℝ) - (da : ℝ)) * ((n : ℝ) - (dc : ℝ)) * bT3 h da dc| :=
          Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ da ∈ Finset.Ioc L n, ∑ dc ∈ Finset.Ioc L (n - da),
            ((n : ℝ) + 1) ^ 2 * |bT3 h da dc| := by
          refine Finset.sum_le_sum fun da hda ↦ Finset.sum_le_sum fun dc hdc ↦ ?_
          rw [Finset.mem_Ioc] at hda hdc
          rw [abs_mul, abs_mul]
          have hda_nn : (0 : ℝ) ≤ (n : ℝ) - (da : ℝ) := by
            have : (da : ℝ) ≤ (n : ℝ) := by exact_mod_cast hda.2
            linarith
          have hdc_nn : (0 : ℝ) ≤ (n : ℝ) - (dc : ℝ) := by
            have : (dc : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : dc ≤ n)
            linarith
          rw [abs_of_nonneg hda_nn, abs_of_nonneg hdc_nn]
          have hmul_le : ((n : ℝ) - (da : ℝ)) * ((n : ℝ) - (dc : ℝ)) ≤ ((n : ℝ) + 1) ^ 2 := by
            have h1 : (n : ℝ) - (da : ℝ) ≤ (n : ℝ) + 1 := by
              linarith [Nat.cast_nonneg (α := ℝ) da]
            have h2 : (n : ℝ) - (dc : ℝ) ≤ (n : ℝ) + 1 := by
              linarith [Nat.cast_nonneg (α := ℝ) dc]
            nlinarith
          exact mul_le_mul_of_nonneg_right hmul_le (abs_nonneg _)
      _ = ((n : ℝ) + 1) ^ 2 *
            ∑ da ∈ Finset.Ioc L n, ∑ dc ∈ Finset.Ioc L (n - da), |bT3 h da dc| := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum]
      _ ≤ ((n : ℝ) + 1) ^ 2 * (4 * (C₀ / r ^ L)) :=
          mul_le_mul_of_nonneg_left hsum_b (by positivity)
      _ = 4 * C₀ * ((n : ℝ) + 1) ^ 2 / r ^ L := by ring
  calc |∑ da ∈ Finset.Ioc L n, ∑ dc ∈ Finset.Ioc L (n - da),
          ((n : ℝ) - (da : ℝ)) * ((n : ℝ) - (dc : ℝ)) * bT3 h da dc| * (Nat.card F : ℝ) ^ n
      ≤ (4 * C₀ * ((n : ℝ) + 1) ^ 2 / r ^ L) * (Nat.card F : ℝ) ^ n :=
        mul_le_mul_of_nonneg_right hcoeff_le hq_nonneg
    _ = 4 * C₀ * ((n : ℝ) + 1) ^ 2 * (Nat.card F : ℝ) ^ n / r ^ L := by ring

/-- **Region 4A bound at `r = √q`**:
`|(region4ATerm L n h : ℝ)| ≤ C * (n + 1)^2 * q ^ (n - L / 2)` for all `n, L` with `h.degree < n`. -/
theorem region4A_bound {h : F[X]} (hh : h ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ C = 4 * redCost h (Real.sqrt (Nat.card F)) ∧ ∀ n L : ℕ, h.degree < n →
      |(region4ATerm (F := F) L n h : ℝ)| ≤
        C * ((n : ℝ) + 1) ^ 2 * (Nat.card F : ℝ) ^ ((n : ℝ) - (L : ℝ) / 2) := by
  set q : ℝ := (Nat.card F : ℝ)
  have hq2 : (2 : ℝ) ≤ q := by
    simp only [q]
    exact_mod_cast (Nat.succ_le_of_lt (Finite.one_lt_card : 1 < Nat.card F))
  have hqpos : 0 < q := by linarith
  have hr1 : 1 ≤ Real.sqrt q := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith)
  have hrlt : Real.sqrt q < q := by
    have h1 : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt hqpos.le
    have h2 : 1 < Real.sqrt q := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
    nlinarith
  obtain ⟨C, hC0, heq, hC⟩ := region4A_bound_of_lt (F := F) hh hr1 hrlt
  refine ⟨C, hC0, heq, fun n L hhdeg ↦ ?_⟩
  calc |(region4ATerm (F := F) L n h : ℝ)|
      ≤ C * ((n : ℝ) + 1) ^ 2 * q ^ n / (Real.sqrt q) ^ L := hC n L hhdeg
    _ = C * ((n : ℝ) + 1) ^ 2 * (q ^ n / (Real.sqrt q) ^ L) := by ring
    _ = C * ((n : ℝ) + 1) ^ 2 * q ^ ((n : ℝ) - (L : ℝ) / 2) := by
        rw [pow_div_sqrt_pow_eq_rpow hqpos n L]


end MainTermT3AndRegion4A

end ChowlaAndTwinPrimeOverFqT
end
