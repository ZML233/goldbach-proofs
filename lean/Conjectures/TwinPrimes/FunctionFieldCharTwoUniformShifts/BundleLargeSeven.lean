import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleLargeResidue
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleLargeCapped

/- LargeSeven -/
section
/-
Adapted from Zach Conn, char2-chowla-twin-primes, db019c0,
lean/New/TwinPrimes/Assembly.lean. Copyright (c) 2026 Zach Conn, Apache-2.0.
For the source notices see SignBStatements.lean. License in the repository LICENSE.
Split modules, updated for the pinned library, and adapted for nonzero shifts of varying degree.
-/

namespace ChowlaAndTwinPrimeOverFqT

open Polynomial UniqueFactorizationMonoid
open scoped Classical Polynomial

section BoundVIIMax2

variable {F : Type*} [Field F] [Fintype F] [CharP F 2]

omit [Fintype F] [CharP F 2] in
/-- If `d_til` is squarefree and `g_h = normalize (gcd d_til h)`, then `d₀ = d_til / g_h`
is monic, squarefree, and coprime to `h`. -/
private lemma squarefree_div_gcd_coprime' {d_til h : F[X]} (hd_mon : d_til.Monic)
    (hd_sqf : Squarefree d_til) :
    let g_h := normalize (EuclideanDomain.gcd d_til h)
    let d₀ := d_til / g_h
    g_h.Monic ∧ d₀.Monic ∧ Squarefree d₀ ∧ d_til = g_h * d₀ ∧ IsCoprime d₀ h := by
  set g_h := normalize (EuclideanDomain.gcd d_til h)
  set d₀ := d_til / g_h
  have hgc_ne : EuclideanDomain.gcd d_til h ≠ 0 :=
    fun h0 ↦ hd_mon.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
  have hg_mon : g_h.Monic := Polynomial.monic_normalize hgc_ne
  have hg_dvd_d : g_h ∣ d_til := (normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_left _ _)
  have hd_eq : d_til = g_h * d₀ := (EuclideanDomain.mul_div_cancel' hg_mon.ne_zero hg_dvd_d).symm
  have hd₀_mon : d₀.Monic := by
    have hlc : g_h.leadingCoeff * d₀.leadingCoeff = d_til.leadingCoeff := by
      rw [← Polynomial.leadingCoeff_mul, ← hd_eq]
    rw [hg_mon.leadingCoeff, one_mul, hd_mon.leadingCoeff] at hlc; exact hlc
  have hd₀_sqf : Squarefree d₀ := hd_sqf.squarefree_of_dvd ⟨g_h, by rw [mul_comm, ← hd_eq]⟩
  have hd₀_cop_h : IsCoprime d₀ h := by
    set w := EuclideanDomain.gcd d₀ h
    have hw_d₀ : w ∣ d₀ := EuclideanDomain.gcd_dvd_left d₀ h
    have hw_h : w ∣ h := EuclideanDomain.gcd_dvd_right d₀ h
    have hw_gh : g_h * w ∣ g_h * d₀ := mul_dvd_mul_left g_h hw_d₀
    have hg_dvd_h : g_h ∣ h := (normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_right _ _)
    have hcop_gd₀ : IsCoprime g_h d₀ := by
      have h1 : Squarefree (g_h * d₀) := hd_eq ▸ hd_sqf
      set u := EuclideanDomain.gcd g_h d₀
      have hu_unit : IsUnit u :=
        h1 u (mul_dvd_mul (EuclideanDomain.gcd_dvd_left g_h d₀) (EuclideanDomain.gcd_dvd_right g_h d₀))
      obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hu_unit
      refine ⟨EuclideanDomain.gcdA g_h d₀ * v, EuclideanDomain.gcdB g_h d₀ * v, ?_⟩
      have hab := EuclideanDomain.gcd_eq_gcd_ab g_h d₀
      linear_combination v * hab.symm + hv
    have hw_cop_gh : IsCoprime g_h w := isCoprime_of_dvd_right' hcop_gd₀ hw_d₀
    have hgw_dvd_h : g_h * w ∣ h := hw_cop_gh.mul_dvd hg_dvd_h hw_h
    have hgw_dvd_gcd : g_h * w ∣ EuclideanDomain.gcd d_til h :=
      EuclideanDomain.dvd_gcd (hd_eq.symm ▸ hw_gh) hgw_dvd_h
    have hgw_dvd_gh : g_h * w ∣ g_h := hgw_dvd_gcd.trans (normalize_associated _).symm.dvd
    obtain ⟨z, hz⟩ := hgw_dvd_gh
    have hwz : w * z = 1 := mul_left_cancel₀ hg_mon.ne_zero (by rw [mul_one, ← mul_assoc, ← hz])
    refine ⟨EuclideanDomain.gcdA d₀ h * z, EuclideanDomain.gcdB d₀ h * z, ?_⟩
    have hab := EuclideanDomain.gcd_eq_gcd_ab d₀ h
    linear_combination z * hab.symm + hwz
  exact ⟨hg_mon, hd₀_mon, hd₀_sqf, hd_eq, hd₀_cop_h⟩

omit [CharP F 2] in
/-- Degenerate `(d₀, r)` pairs count: `d₀ ∈ M_{d'}`, `r ≠ 0`, `deg r < d' - d_b`,
`(gcd d₀ r).natDegree ≥ d' - D` has count `≤ (d' + 1) * q^(d' - d_b + D)`. -/
private lemma card_degenerate_d0_r_le' {d' d_b D : ℕ} (hdb : d_b < d') (hD : D < d') :
    Set.ncard {p : F[X] × F[X] | p.1 ∈ monicOfDegree F d' ∧ p.2 ≠ 0 ∧
      p.2.degree < ((d' - d_b : ℕ) : WithBot ℕ) ∧
      d' - D ≤ (EuclideanDomain.gcd p.1 p.2).natDegree} ≤
      (d' + 1) * Fintype.card F ^ (d' - d_b + D) := by
  classical
  let S := {p : F[X] × F[X] | p.1 ∈ monicOfDegree F d' ∧ p.2 ≠ 0 ∧
    p.2.degree < ((d' - d_b : ℕ) : WithBot ℕ) ∧
    d' - D ≤ (EuclideanDomain.gcd p.1 p.2).natDegree}
  let Piece (t : ℕ) : Set (F[X] × F[X]) :=
    {p ∈ S | (EuclideanDomain.gcd p.1 p.2).natDegree = t}
  have hcov : S ⊆ ⋃ t ∈ (Finset.Icc (d' - D) d' : Set ℕ), Piece t := by
    rintro ⟨d₀, r⟩ hp
    have hle : (EuclideanDomain.gcd d₀ r).natDegree ≤ d' := by
      have h := Polynomial.natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left d₀ r) hp.1.1.ne_zero
      rwa [hp.1.2] at h
    exact Set.mem_iUnion₂.mpr ⟨(EuclideanDomain.gcd d₀ r).natDegree,
      Finset.mem_Icc.mpr ⟨hp.2.2.2, hle⟩, hp, rfl⟩
  have hPfin : ∀ t ∈ Finset.Icc (d' - D) d', (Piece t).Finite := fun _ _ ↦
    ((monicOfDegree_finite d').prod (finite_degree_lt (F := F) (d' - d_b))).subset
      fun _ hp ↦ ⟨hp.1.1, hp.1.2.2.1⟩
  have hUfin : (⋃ t ∈ (Finset.Icc (d' - D) d' : Set ℕ), Piece t).Finite :=
    (Finset.Icc (d' - D) d').finite_toSet.biUnion hPfin
  have hpiece_le : ∀ t ∈ Finset.Icc (d' - D) d',
      Set.ncard (Piece t) ≤ Fintype.card F ^ (d' - d_b + D) := by
    intro t ht
    obtain ⟨ht_lo, ht_hi⟩ := Finset.mem_Icc.mp ht
    by_cases ht_lt : t < d' - d_b
    · let Dom : Set (F[X] × F[X] × F[X]) :=
        monicOfDegree F t ×ˢ monicOfDegree F (d' - t) ×ˢ
          {r₀ : F[X] | r₀.degree < ((d' - d_b - t : ℕ) : WithBot ℕ)}
      let φ : F[X] × F[X] × F[X] → F[X] × F[X] := fun x ↦ (x.1 * x.2.1, x.1 * x.2.2)
      have hsub : Piece t ⊆ φ '' Dom := by
        rintro ⟨d₀, r⟩ ⟨⟨hd₀, hr_ne, hr_deg, _⟩, ht_eq⟩
        set g := normalize (EuclideanDomain.gcd d₀ r)
        have hgc_ne : EuclideanDomain.gcd d₀ r ≠ 0 :=
          fun h0 ↦ hd₀.1.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
        have hg_mon : g.Monic := Polynomial.monic_normalize hgc_ne
        have hg_deg : g.natDegree = t := by
          dsimp only at ht_eq
          dsimp only [g]
          rw [Polynomial.natDegree_normalize]
          exact ht_eq
        have hg_dvd_d₀ : g ∣ d₀ := (normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_left _ _)
        have hg_dvd_r : g ∣ r := (normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_right _ _)
        set e := d₀ / g; set r₀ := r / g
        have hd₀_eq : g * e = d₀ := EuclideanDomain.mul_div_cancel' hg_mon.ne_zero hg_dvd_d₀
        have hr_eq : g * r₀ = r := EuclideanDomain.mul_div_cancel' hg_mon.ne_zero hg_dvd_r
        have he_mon : e.Monic := monic_div_of_dvd hd₀.1 hg_mon hg_dvd_d₀
        have he_deg : e.natDegree = d' - t := by
          rw [natDegree_div_of_dvd hd₀.1.ne_zero hg_mon.ne_zero hg_dvd_d₀, hd₀.2, hg_deg]
        have hr₀_ne : r₀ ≠ 0 := fun h0 ↦ hr_ne (by rw [← hr_eq, h0, mul_zero])
        have hr₀_deg : r₀.degree < ((d' - d_b - t : ℕ) : WithBot ℕ) := by
          have h1 : r.natDegree < d' - d_b := by
            rwa [Polynomial.degree_eq_natDegree hr_ne, Nat.cast_lt] at hr_deg
          have h2 := Polynomial.natDegree_mul hg_mon.ne_zero hr₀_ne
          rw [hr_eq, hg_deg] at h2
          rw [Polynomial.degree_eq_natDegree hr₀_ne, Nat.cast_lt]; omega
        exact ⟨(g, e, r₀), ⟨⟨hg_mon, hg_deg⟩, ⟨he_mon, he_deg⟩, hr₀_deg⟩, Prod.ext hd₀_eq hr_eq⟩
      have hDom_fin : Dom.Finite :=
        (monicOfDegree_finite t).prod
          ((monicOfDegree_finite (d' - t)).prod (finite_degree_lt (F := F) (d' - d_b - t)))
      calc Set.ncard (Piece t)
          ≤ Set.ncard (φ '' Dom) := Set.ncard_le_ncard hsub (hDom_fin.image φ)
        _ ≤ Set.ncard Dom := Set.ncard_image_le hDom_fin
        _ = Fintype.card F ^ t * (Fintype.card F ^ (d' - t) * Fintype.card F ^ (d' - d_b - t)) := by
            rw [Set.ncard_prod, Set.ncard_prod, ncard_monicOfDegree, ncard_monicOfDegree,
              ncard_degree_lt, Nat.card_eq_fintype_card]
        _ = Fintype.card F ^ (t + (d' - t) + (d' - d_b - t)) := by rw [← pow_add, ← pow_add, add_assoc]
        _ ≤ Fintype.card F ^ (d' - d_b + D) := Nat.pow_le_pow_right Fintype.card_pos (by omega)
    · have hempty : Piece t = ∅ := by
        ext ⟨d₀, r⟩
        simp only [Piece, S, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        rintro ⟨_, hr_ne, hr_deg, _⟩ ht_eq
        have hle := Polynomial.natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_right d₀ r) hr_ne
        rw [Polynomial.degree_eq_natDegree hr_ne, Nat.cast_lt] at hr_deg
        omega
      rw [hempty, Set.ncard_empty]; exact Nat.zero_le _
  calc Set.ncard S
      ≤ Set.ncard (⋃ t ∈ (Finset.Icc (d' - D) d' : Set ℕ), Piece t) := Set.ncard_le_ncard hcov hUfin
    _ ≤ ∑ t ∈ Finset.Icc (d' - D) d', Set.ncard (Piece t) := ncard_biUnion_finset_le' _ Piece hPfin
    _ ≤ ∑ _t ∈ Finset.Icc (d' - D) d', Fintype.card F ^ (d' - d_b + D) := Finset.sum_le_sum hpiece_le
    _ = (Finset.Icc (d' - D) d').card * Fintype.card F ^ (d' - d_b + D) := by simp
    _ ≤ (d' + 1) * Fintype.card F ^ (d' - d_b + D) := by
        refine Nat.mul_le_mul_right _ ?_; rw [Nat.card_Icc]; omega

set_option maxHeartbeats 2000000 in
/-- Step 1 of Bound VII (filtering divisors by the degree cutoff). -/
private lemma boundVII_max2_step1
    {h : F[X]} (hh : h ≠ 0) {n d_b d_d ℓ r_d_cut D_star : ℕ}
    (hbd : d_b ≤ d_d) (hsum : d_b + d_d ≤ n)
    (hD_pos : 1 ≤ D_star)
    (hD_hi : D_star + r_d_cut / 2 + 2 * ℓ ≤ (n - d_b + d_d) / 2)
    (hD_lt_d : D_star + r_d_cut + (shiftCap n) < d_d)
    (hdb_lt_d : d_b + r_d_cut + (shiftCap n) < d_d)
    {P : F[X]} (hP : P ∈ primesOfDegCoprime F h ℓ)
    {s_d : ℕ} (hs_d : 2 * s_d < r_d_cut)
    {g_h : F[X]} (hg_h : g_h ∈ smallDivisors h n) :
    let d' : ℕ := d_d - 2 * s_d - g_h.natDegree
    let d_sqf : ℕ := d_d - 2 * s_d
    let K₁_til : ℕ := ((n - d_b) + d_sqf) / 2
    let D0Fin : Finset F[X] :=
      (monicOfDegree_finite (F := F) d').toFinset.filter
        (fun d₀ ↦ Squarefree (g_h * d₀) ∧ IsCoprime d₀ h ∧ IsCoprime P d₀)
    let VloFin : Finset F[X] := (finite_degree_lt (F := F) D_star).toFinset
    let goodVlo (d₀ V_hi : F[X]) : Finset F[X] :=
      VloFin.filter fun V_lo ↦
        IsCoprime (V_hi + V_lo) d₀ ∧
        ((h * Polynomial.derivative (g_h * d₀) *
            polyInvMod d₀ (P ^ 4 * (V_hi + V_lo) ^ 2) + Polynomial.X ^ d_b) %ₘ d₀).degree <
          (d_b : WithBot ℕ)
    ∃ VhiFin : Finset F[X],
      VhiFin.card = Fintype.card F ^ (K₁_til - 2 * ℓ - D_star) ∧
      Set.ncard {x ∈ smallQuads F h n d_b d_d |
        IsCoprime P (x.2.1 * x.2.2.2) ∧ wronskianSqrt x.2.2.2 x.1 ≠ 0 ∧
        P ^ 2 ∣ wronskianSqrt x.2.2.2 x.1 ∧
        ∃ g_d d₀ : F[X], g_d ∈ monicOfDegree F s_d ∧
          d₀ ∈ monicOfDegree F d' ∧ Squarefree (g_h * d₀) ∧ IsCoprime d₀ h ∧
          x.2.2.2 = g_d ^ 2 * (g_h * d₀)} ≤
        Fintype.card F ^ ((shiftCap n) + s_d + ((n - d_b) - K₁_til)) *
          ∑ d₀ ∈ D0Fin, ∑ V_hi ∈ VhiFin, (goodVlo d₀ V_hi).card := by
  classical
  intro d' d_sqf K₁_til D0Fin VloFin goodVlo
  obtain ⟨hPpr, hPdeg, _⟩ := mem_primesOfDegCoprime.mp hP
  obtain ⟨hgh_mon, hgh_dvd, hgh_deg⟩ := (mem_smallDivisors hh).mp hg_h
  set K₁ : ℕ := (n - d_b + d_d) / 2
  have hd'_gt_D : D_star < d' := by omega
  have hd'_gt_db : d_b < d' := by omega
  have hK₁_til_eq : K₁_til = K₁ - s_d := by omega
  have hD_le_rem : D_star ≤ K₁_til - 2 * ℓ := by omega
  let VhiSet : Set F[X] :=
    if Odd ((n - d_b) - d_sqf) then
      (fun p ↦ p * Polynomial.X ^ D_star) '' monicOfDegree F (K₁_til - 2 * ℓ - D_star)
    else
      (fun p ↦ p * Polynomial.X ^ D_star) ''
        {p : F[X] | p.degree < ((K₁_til - 2 * ℓ - D_star : ℕ) : WithBot ℕ)}
  have hVhi_fin : VhiSet.Finite := by
    dsimp only [VhiSet]; split_ifs
    · exact (monicOfDegree_finite _).image _
    · exact (finite_degree_lt (F := F) _).image _
  let VhiFin : Finset F[X] := hVhi_fin.toFinset
  have hVhi_card : VhiFin.card = Fintype.card F ^ (K₁_til - 2 * ℓ - D_star) := by
    rw [← Set.ncard_coe_finset, hVhi_fin.coe_toFinset]
    dsimp only [VhiSet]
    have hinjX : Function.Injective (fun p : F[X] ↦ p * Polynomial.X ^ D_star) :=
      mul_left_injective₀ (pow_ne_zero D_star Polynomial.X_ne_zero)
    split_ifs
    · rw [Set.ncard_image_of_injective _ hinjX, ncard_monicOfDegree, Nat.card_eq_fintype_card]
    · rw [Set.ncard_image_of_injective _ hinjX, ncard_degree_lt, Nat.card_eq_fintype_card]
  refine ⟨VhiFin, hVhi_card, ?_⟩
  let GdFin : Finset F[X] := (monicOfDegree_finite (F := F) s_d).toFinset
  let Target := {x ∈ smallQuads F h n d_b d_d |
    IsCoprime P (x.2.1 * x.2.2.2) ∧ wronskianSqrt x.2.2.2 x.1 ≠ 0 ∧
    P ^ 2 ∣ wronskianSqrt x.2.2.2 x.1 ∧
    ∃ g_d d₀ : F[X], g_d ∈ monicOfDegree F s_d ∧
      d₀ ∈ monicOfDegree F d' ∧ Squarefree (g_h * d₀) ∧ IsCoprime d₀ h ∧
      x.2.2.2 = g_d ^ 2 * (g_h * d₀)}
  let IdxTuple : Finset ((F[X] × F[X]) × (F[X] × F[X])) :=
    ((GdFin ×ˢ D0Fin) ×ˢ VhiFin).biUnion fun p ↦
      (goodVlo p.1.2 p.2).map ⟨fun V_lo ↦ (p.1, (p.2, V_lo)),
        fun _ _ h ↦ (Prod.mk.inj (Prod.mk.inj h).2).2⟩
  let fibT : ((F[X] × F[X]) × (F[X] × F[X])) → Set (F[X] × F[X] × F[X] × F[X]) :=
    fun ⟨⟨g_d, d₀⟩, ⟨V_hi, V_lo⟩⟩ ↦
      {x ∈ Target | x.2.2.2 = g_d ^ 2 * (g_h * d₀) ∧
        wronskianSqrt (g_h * d₀) x.1 = P ^ 2 * (V_hi + V_lo)}
  have hcovT : Target ⊆ ⋃ t ∈ (IdxTuple : Set _), fibT t := by
    rintro ⟨a, b, c, d⟩ hx
    obtain ⟨hq, hcopP, hQne, hP2, g_d, d₀, hgd, hd₀, hdt_sqf, hd₀_h, hd_eq⟩ := hx
    dsimp only at hcopP hd_eq
    set d_til : F[X] := g_h * d₀
    have hdt_mon : d_til ∈ monicOfDegree F d_sqf := by
      refine ⟨hgh_mon.mul hd₀.1, ?_⟩
      rw [Polynomial.natDegree_mul hgh_mon.ne_zero hd₀.1.ne_zero, hd₀.2]; omega
    have hfac : wronskianSqrt d a = g_d * wronskianSqrt d_til a := wronskian_factor_sq hd_eq
    rw [hfac] at hQne hP2
    have hQtne : wronskianSqrt d_til a ≠ 0 := right_ne_zero_of_mul hQne
    have hP_cop_d : IsCoprime P d := IsCoprime.of_mul_right_right hcopP
    rw [hd_eq] at hP_cop_d
    have hP_cop_gd : IsCoprime P g_d := by
      have h1 := IsCoprime.of_mul_right_left hP_cop_d
      rw [pow_two] at h1; exact IsCoprime.of_mul_right_left h1
    have hP_cop_d₀ : IsCoprime P d₀ :=
      IsCoprime.of_mul_right_right (IsCoprime.of_mul_right_right hP_cop_d)
    have hP2_Qt : P ^ 2 ∣ wronskianSqrt d_til a := (hP_cop_gd.pow_left).dvd_of_dvd_mul_left hP2
    set V₁ : F[X] := wronskianSqrt d_til a / P ^ 2
    have hQt_eq : wronskianSqrt d_til a = P ^ 2 * V₁ :=
      (EuclideanDomain.mul_div_cancel' (hPpr.1.pow 2).ne_zero hP2_Qt).symm
    have hV₁_ne : V₁ ≠ 0 := fun h0 ↦ hQtne (by rw [hQt_eq, h0, mul_zero])
    have hXD_mon : ((Polynomial.X : F[X]) ^ D_star).Monic := Polynomial.monic_X_pow D_star
    set V_hi : F[X] := (V₁ /ₘ Polynomial.X ^ D_star) * Polynomial.X ^ D_star
    set V_lo : F[X] := V₁ %ₘ Polynomial.X ^ D_star
    have hV₁_split : V_hi + V_lo = V₁ := by
      dsimp only [V_hi, V_lo]
      rw [add_comm, mul_comm _ (Polynomial.X ^ D_star), Polynomial.modByMonic_add_div]
    have hVlo_mem : V_lo ∈ VloFin := by
      refine (finite_degree_lt (F := F) D_star).mem_toFinset.mpr ?_
      have h1 := Polynomial.degree_modByMonic_lt V₁ hXD_mon
      rwa [Polynomial.degree_X_pow] at h1
    have hVhi_mem : V_hi ∈ VhiFin := by
      refine hVhi_fin.mem_toFinset.mpr ?_
      dsimp only [VhiSet]
      split_ifs with hodd
      · have hQt_mon := wronskianSqrt_mem_monicOfDegree_of_odd hdt_mon hq.1 (by omega) hodd
        have hK_eq : (n - d_b + d_sqf - 1) / 2 = K₁_til := by obtain ⟨r, hr⟩ := hodd; omega
        rw [hK_eq] at hQt_mon
        have hV₁_mon : V₁.Monic := by
          have hlc : (P ^ 2).leadingCoeff * V₁.leadingCoeff = (wronskianSqrt d_til a).leadingCoeff := by
            rw [← Polynomial.leadingCoeff_mul, ← hQt_eq]
          rw [(hPpr.1.pow 2).leadingCoeff, one_mul, hQt_mon.1.leadingCoeff] at hlc; exact hlc
        have hV₁_deg : V₁.natDegree = K₁_til - 2 * ℓ := by
          have h1 := Polynomial.natDegree_mul (hPpr.1.pow 2).ne_zero hV₁_ne
          rw [← hQt_eq, hQt_mon.2, Polynomial.natDegree_pow, hPdeg] at h1; omega
        refine ⟨V₁ /ₘ Polynomial.X ^ D_star, ?_, rfl⟩
        have hq_ne : V₁ /ₘ Polynomial.X ^ D_star ≠ 0 := by
          intro h0
          have h1 : V_hi = 0 := by simp [V_hi, h0]
          rw [h1, zero_add] at hV₁_split
          have hlt := Polynomial.degree_modByMonic_lt V₁ hXD_mon
          rw [show V₁ %ₘ Polynomial.X ^ D_star = V_lo from rfl, hV₁_split,
            Polynomial.degree_X_pow, Polynomial.degree_eq_natDegree hV₁_ne,
            hV₁_deg, Nat.cast_lt] at hlt
          omega
        have hq_deg : (V₁ /ₘ Polynomial.X ^ D_star).natDegree = K₁_til - 2 * ℓ - D_star := by
          have h1 := Polynomial.natDegree_divByMonic V₁ hXD_mon
          rw [hV₁_deg, Polynomial.natDegree_X_pow] at h1; exact h1
        have hq_mon : (V₁ /ₘ Polynomial.X ^ D_star).Monic := by
          have hVlo_lt : V_lo.degree < V_hi.degree := by
            have h1 := Polynomial.degree_modByMonic_lt V₁ hXD_mon
            rw [Polynomial.degree_X_pow] at h1
            have h2 : V_hi.degree = ((K₁_til - 2 * ℓ : ℕ) : WithBot ℕ) := by
              dsimp only [V_hi]
              rw [Polynomial.degree_eq_natDegree (mul_ne_zero hq_ne hXD_mon.ne_zero),
                Polynomial.natDegree_mul hq_ne hXD_mon.ne_zero, hq_deg,
                Polynomial.natDegree_X_pow, Nat.sub_add_cancel hD_le_rem]
            rw [h2]; exact lt_of_lt_of_le h1 (Nat.cast_le.mpr hD_le_rem)
          have hlc_hi : V_hi.leadingCoeff = V₁.leadingCoeff := by
            rw [← hV₁_split]; exact (Polynomial.leadingCoeff_add_of_degree_lt' hVlo_lt).symm
          have hlc_mul : (V₁ /ₘ Polynomial.X ^ D_star).leadingCoeff *
              ((Polynomial.X : F[X]) ^ D_star).leadingCoeff = V_hi.leadingCoeff :=
            (Polynomial.leadingCoeff_mul _ _).symm
          rw [hXD_mon.leadingCoeff, mul_one, hlc_hi, hV₁_mon.leadingCoeff] at hlc_mul
          exact hlc_mul
        exact ⟨hq_mon, hq_deg⟩
      · have heven : Even ((n - d_b) - d_sqf) := Nat.not_odd_iff_even.mp hodd
        have hQt_lt := wronskianSqrt_degree_lt_of_even hdt_mon hq.1 (by omega) heven
        rw [Polynomial.degree_eq_natDegree hQtne, Nat.cast_lt] at hQt_lt
        have hV₁_lt : V₁.natDegree < K₁_til - 2 * ℓ := by
          have h1 := Polynomial.natDegree_mul (hPpr.1.pow 2).ne_zero hV₁_ne
          rw [← hQt_eq, Polynomial.natDegree_pow, hPdeg] at h1; omega
        refine ⟨V₁ /ₘ Polynomial.X ^ D_star, ?_, rfl⟩
        by_cases hq0 : V₁ /ₘ Polynomial.X ^ D_star = 0
        · simp [hq0]
        · have hD_le_V1 : D_star ≤ V₁.natDegree := by
            by_contra hlt
            have hdeg_lt : V₁.degree < ((Polynomial.X : F[X]) ^ D_star).degree := by
              rw [Polynomial.degree_eq_natDegree hV₁_ne, Polynomial.degree_X_pow, Nat.cast_lt]; omega
            exact hq0 ((Polynomial.divByMonic_eq_zero_iff hXD_mon).mpr hdeg_lt)
          rw [Set.mem_ofPred_eq, Polynomial.degree_eq_natDegree hq0,
            Polynomial.natDegree_divByMonic V₁ hXD_mon, Polynomial.natDegree_X_pow, Nat.cast_lt]
          omega
    have hd₀_dvd_dt : d₀ ∣ d_til := dvd_mul_left d₀ g_h
    have hcong1 : d₀ ∣ Polynomial.derivative d_til * a - P ^ 4 * V₁ ^ 2 := by
      have h1 := hd₀_dvd_dt.trans (derivative_mul_mod_eq_sq d_til a)
      rw [hQt_eq, mul_pow, ← pow_mul] at h1; exact h1
    have hcong2 : d₀ ∣ a * b + h := by
      have hd₀_dvd_d : d₀ ∣ d := by rw [hd_eq]; exact dvd_mul_of_dvd_right hd₀_dvd_dt _
      exact hd₀_dvd_d.trans ⟨c, by rw [hq.2.2.2.2.1, mul_comm]⟩
    have hcong3 : d₀ ∣ (P ^ 4 * V₁ ^ 2) * b + h * Polynomial.derivative d_til := by
      have hrew : (P ^ 4 * V₁ ^ 2) * b + h * Polynomial.derivative d_til =
          Polynomial.derivative d_til * (a * b + h) -
          (Polynomial.derivative d_til * a - P ^ 4 * V₁ ^ 2) * b := by ring
      rw [hrew]; exact dvd_sub (dvd_mul_of_dvd_right hcong2 _) (dvd_mul_of_dvd_left hcong1 _)
    have hcop_d₀_hdt : IsCoprime d₀ (h * Polynomial.derivative d_til) := by
      have hcop_dt := isCoprime_derivative_of_squarefree hdt_sqf
      have hcop_d₀_dt' : IsCoprime d₀ (Polynomial.derivative d_til) := by
        rw [show d_til = g_h * d₀ from rfl] at hcop_dt; exact IsCoprime.of_mul_left_right hcop_dt
      exact hd₀_h.mul_right hcop_d₀_dt'
    have hcop_V₁ : IsCoprime (V_hi + V_lo) d₀ := by
      rw [hV₁_split]
      set w := EuclideanDomain.gcd V₁ d₀
      have hw_V₁ : w ∣ V₁ := EuclideanDomain.gcd_dvd_left V₁ d₀
      have hw_d₀ : w ∣ d₀ := EuclideanDomain.gcd_dvd_right V₁ d₀
      have hw_hdt : w ∣ h * Polynomial.derivative d_til := by
        have h1 : w ∣ (P ^ 4 * V₁ ^ 2) * b :=
          dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hw_V₁.trans (dvd_pow_self V₁ (by decide))) _) _
        exact (dvd_add_right h1).mp (hw_d₀.trans hcong3)
      obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp (hcop_d₀_hdt.isUnit_of_dvd' hw_d₀ hw_hdt)
      refine ⟨EuclideanDomain.gcdA V₁ d₀ * u, EuclideanDomain.gcdB V₁ d₀ * u, ?_⟩
      have hab := EuclideanDomain.gcd_eq_gcd_ab V₁ d₀; linear_combination u * hab.symm + hu
    have hcop_P4V2 : IsCoprime d₀ (P ^ 4 * (V_hi + V_lo) ^ 2) :=
      (hP_cop_d₀.symm.pow_right).mul_right (hcop_V₁.symm.pow_right)
    have hb_mod : d₀ ∣ b - h * Polynomial.derivative d_til *
        polyInvMod d₀ (P ^ 4 * (V_hi + V_lo) ^ 2) := by
      set U : F[X] := P ^ 4 * (V_hi + V_lo) ^ 2
      set invU : F[X] := polyInvMod d₀ U
      set H : F[X] := h * Polynomial.derivative d_til
      have hinv : d₀ ∣ U * invU - 1 := polyInvMod_spec hcop_P4V2
      have h1 : d₀ ∣ U * b + H := by dsimp only [U, H]; rw [hV₁_split]; exact hcong3
      have hrew : b + H * invU = (U * b + H) * invU - (U * invU - 1) * b := by ring
      rw [CharTwo.sub_eq_add]; change d₀ ∣ b + H * invU; rw [hrew]
      exact dvd_sub (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_left hinv _)
    have hR_deg : ((h * Polynomial.derivative d_til *
        polyInvMod d₀ (P ^ 4 * (V_hi + V_lo) ^ 2) + Polynomial.X ^ d_b) %ₘ d₀).degree <
        (d_b : WithBot ℕ) := by
      have hdiff_dvd : d₀ ∣ (h * Polynomial.derivative d_til *
          polyInvMod d₀ (P ^ 4 * (V_hi + V_lo) ^ 2) + Polynomial.X ^ d_b) -
          (b + Polynomial.X ^ d_b) := by
        have hrew : (h * Polynomial.derivative d_til *
            polyInvMod d₀ (P ^ 4 * (V_hi + V_lo) ^ 2) + Polynomial.X ^ d_b) -
            (b + Polynomial.X ^ d_b) =
            -(b - h * Polynomial.derivative d_til *
              polyInvMod d₀ (P ^ 4 * (V_hi + V_lo) ^ 2)) := by ring
        rw [hrew]; exact dvd_neg.mpr hb_mod
      have hmod_eq : (h * Polynomial.derivative d_til *
          polyInvMod d₀ (P ^ 4 * (V_hi + V_lo) ^ 2) + Polynomial.X ^ d_b) %ₘ d₀ =
          (b + Polynomial.X ^ d_b) %ₘ d₀ := by
        have h0 := (Polynomial.modByMonic_eq_zero_iff_dvd hd₀.1).mpr hdiff_dvd
        rw [Polynomial.sub_modByMonic] at h0; exact sub_eq_zero.mp h0
      have hbX_deg : (b + Polynomial.X ^ d_b).degree < (d_b : WithBot ℕ) := by
        rw [← CharTwo.sub_eq_add]
        have hdeg_b : b.degree = (d_b : WithBot ℕ) := by
          rw [Polynomial.degree_eq_natDegree hq.2.1.1.ne_zero, hq.2.1.2]
        have hdeg_X : (Polynomial.X ^ d_b : F[X]).degree = (d_b : WithBot ℕ) :=
          Polynomial.degree_X_pow d_b
        rw [← hdeg_b]
        exact Polynomial.degree_sub_lt_left (hdeg_b.trans hdeg_X.symm) hq.2.1.1.ne_zero
          (by rw [hq.2.1.1.leadingCoeff, (Polynomial.monic_X_pow d_b).leadingCoeff])
      have hbX_lt_d₀ : (b + Polynomial.X ^ d_b).degree < d₀.degree := by
        rw [Polynomial.degree_eq_natDegree hd₀.1.ne_zero, hd₀.2]
        exact lt_of_lt_of_le hbX_deg (Nat.cast_le.mpr (le_of_lt hd'_gt_db))
      rw [hmod_eq, (Polynomial.modByMonic_eq_self_iff hd₀.1).mpr hbX_lt_d₀]; exact hbX_deg
    refine Set.mem_iUnion₂.mpr ⟨((g_d, d₀), (V_hi, V_lo)), ?_, ?_⟩
    · refine Finset.mem_biUnion.mpr ⟨((g_d, d₀), V_hi), ?_, ?_⟩
      · exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr
          ⟨(monicOfDegree_finite _).mem_toFinset.mpr hgd,
           Finset.mem_filter.mpr ⟨(monicOfDegree_finite _).mem_toFinset.mpr hd₀,
             hdt_sqf, hd₀_h, hP_cop_d₀⟩⟩, hVhi_mem⟩
      · exact Finset.mem_map.mpr ⟨V_lo, Finset.mem_filter.mpr ⟨hVlo_mem, hcop_V₁, hR_deg⟩, rfl⟩
    · refine ⟨⟨hq, hcopP, hfac.symm ▸ hQne, hfac.symm ▸ hP2, g_d, d₀, hgd, hd₀,
        hdt_sqf, hd₀_h, hd_eq⟩, hd_eq, ?_⟩
      rw [hV₁_split]; exact hQt_eq
  have hfibT_le : ∀ t ∈ IdxTuple,
      Set.ncard (fibT t) ≤ Fintype.card F ^ ((n - d_b) - K₁_til) * Fintype.card F ^ (shiftCap n) := by
    rintro ⟨⟨g_d, d₀⟩, ⟨V_hi, V_lo⟩⟩ ht
    obtain ⟨p, hp, hmap⟩ := Finset.mem_biUnion.mp ht
    obtain ⟨_, _, hpeq⟩ := Finset.mem_map.mp hmap
    have hp1 : p.1 = (g_d, d₀) := (Prod.mk.inj hpeq).1
    have hgd : g_d ∈ monicOfDegree F s_d := by
      have h1 := (Finset.mem_product.mp (Finset.mem_product.mp hp).1).1
      rw [hp1] at h1; exact (monicOfDegree_finite _).mem_toFinset.mp h1
    have hd₀_flt : d₀ ∈ D0Fin := by
      have h1 := (Finset.mem_product.mp (Finset.mem_product.mp hp).1).2
      rw [hp1] at h1; exact h1
    obtain ⟨hd₀_m, hdt_sqf, _, _⟩ := Finset.mem_filter.mp hd₀_flt
    have hd₀ : d₀ ∈ monicOfDegree F d' := (monicOfDegree_finite _).mem_toFinset.mp hd₀_m
    set d_til : F[X] := g_h * d₀
    have hdt_mon : d_til ∈ monicOfDegree F d_sqf := by
      refine ⟨hgh_mon.mul hd₀.1, ?_⟩
      rw [Polynomial.natDegree_mul hgh_mon.ne_zero hd₀.1.ne_zero, hd₀.2]; omega
    set d : F[X] := g_d ^ 2 * d_til
    have hd : d ∈ monicOfDegree F d_d := by
      refine ⟨(hgd.1.pow 2).mul hdt_mon.1, ?_⟩
      rw [Polynomial.natDegree_mul (hgd.1.pow 2).ne_zero hdt_mon.1.ne_zero,
        Polynomial.natDegree_pow, hgd.2, hdt_mon.2]; omega
    let Aset : Set F[X] := {a ∈ monicOfDegree F (n - d_b) |
      wronskianSqrt d_til a = P ^ 2 * (V_hi + V_lo)}
    have hAfin : Aset.Finite := (monicOfDegree_finite _).subset fun _ h ↦ h.1
    let Afin := hAfin.toFinset
    have hA_card : Afin.card ≤ Fintype.card F ^ ((n - d_b) - K₁_til) := by
      rw [← Set.ncard_coe_finset, hAfin.coe_toFinset]
      by_cases hAne : Aset.Nonempty
      · obtain ⟨a₀, ha₀, hQ₀⟩ := hAne
        rcases Nat.even_or_odd ((n - d_b) - d_sqf) with heven | hodd
        · have hQdeg := wronskianSqrt_degree_lt_of_even hdt_mon ha₀ (by omega) heven
          rw [hQ₀] at hQdeg
          have hf := ncard_fiber_wronskianSqrt_even (F := F) hdt_mon hdt_sqf (by omega) heven hQdeg
          rw [Nat.card_eq_fintype_card] at hf
          have hexp : (n - d_b - d_sqf) / 2 = (n - d_b) - K₁_til := by obtain ⟨r, hr⟩ := heven; omega
          rw [hf, hexp]
        · have hQmon := wronskianSqrt_mem_monicOfDegree_of_odd hdt_mon ha₀ (by omega) hodd
          rw [hQ₀] at hQmon
          have hf := ncard_fiber_wronskianSqrt_odd (F := F) hdt_mon hdt_sqf (by omega) hodd hQmon
          rw [Nat.card_eq_fintype_card] at hf
          have hexp : (n - d_b - d_sqf + 1) / 2 = (n - d_b) - K₁_til := by obtain ⟨r, hr⟩ := hodd; omega
          rw [hf, hexp]
      · rw [Set.not_nonempty_iff_eq_empty.mp hAne, Set.ncard_empty]; exact Nat.zero_le _
    let fibA (a : F[X]) : Set (F[X] × F[X] × F[X] × F[X]) :=
      {x ∈ fibT ((g_d, d₀), (V_hi, V_lo)) | x.1 = a}
    have hcovA : fibT ((g_d, d₀), (V_hi, V_lo)) ⊆ ⋃ a ∈ (Afin : Set F[X]), fibA a := by
      rintro x ⟨hx, hd_eq, hQt⟩
      exact Set.mem_iUnion₂.mpr ⟨x.1, hAfin.mem_toFinset.mpr ⟨hx.1.1, hQt⟩, ⟨hx, hd_eq, hQt⟩, rfl⟩
    have hffA : ∀ a ∈ Afin, (fibA a).Finite :=
      fun _ _ ↦ (smallQuads_finite h n d_b d_d).subset fun _ hx ↦ hx.1.1.1
    have hUfinA : (⋃ a ∈ (Afin : Set F[X]), fibA a).Finite := Afin.finite_toSet.biUnion hffA
    calc Set.ncard (fibT ((g_d, d₀), (V_hi, V_lo)))
        ≤ Set.ncard (⋃ a ∈ (Afin : Set F[X]), fibA a) := Set.ncard_le_ncard hcovA hUfinA
      _ ≤ ∑ a ∈ Afin, Set.ncard (fibA a) := ncard_biUnion_finset_le' Afin fibA hffA
      _ ≤ ∑ _a ∈ Afin, Fintype.card F ^ (shiftCap n) := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          let Sbc : Set (F[X] × F[X]) := {bc | (a, bc.1, bc.2, d) ∈ smallQuads F h n d_b d_d}
          have hSbc_fin : Sbc.Finite :=
            ((monicOfDegree_finite _).prod (monicOfDegree_finite _)).subset
              fun bc hbc ↦ ⟨hbc.2.1, hbc.2.2.1⟩
          have hmaps : Set.MapsTo (fun x : F[X] × F[X] × F[X] × F[X] ↦ (x.2.1, x.2.2.1))
              (fibA a) Sbc := by
            rintro ⟨a', b, c, d'⟩ ⟨⟨hx, hd', _⟩, ha'⟩
            have hae : a' = a := ha'; have hde : d' = d := hd'
            change (a, b, c, d) ∈ smallQuads F h n d_b d_d
            rw [← hae, ← hde]; exact hx.1
          have hinj : Set.InjOn (fun x : F[X] × F[X] × F[X] × F[X] ↦ (x.2.1, x.2.2.1))
              (fibA a) := by
            rintro ⟨a₁, b₁, c₁, d₁⟩ ⟨⟨_, hd₁, _⟩, ha₁⟩ ⟨a₂, b₂, c₂, d₂⟩ ⟨⟨_, hd₂, _⟩, ha₂⟩ he
            have hbe := congrArg Prod.fst he; have hce := congrArg Prod.snd he
            have hae := ha₁.trans ha₂.symm; have hde := hd₁.trans hd₂.symm
            subst hae; subst hbe; subst hce; subst hde; rfl
          exact (Set.ncard_le_ncard_of_injOn _ hmaps hinj hSbc_fin).trans
            (ncard_sum3_fixed_ad_le hh hbd hd)
      _ = Afin.card * Fintype.card F ^ (shiftCap n) := by simp
      _ ≤ Fintype.card F ^ ((n - d_b) - K₁_til) * Fintype.card F ^ (shiftCap n) :=
          Nat.mul_le_mul_right _ hA_card
  have hffT : ∀ t ∈ IdxTuple, (fibT t).Finite :=
    fun _ _ ↦ (smallQuads_finite h n d_b d_d).subset fun _ hx ↦ hx.1.1
  have hUfinT : (⋃ t ∈ (IdxTuple : Set _), fibT t).Finite := IdxTuple.finite_toSet.biUnion hffT
  have hIdx_card : IdxTuple.card ≤ Fintype.card F ^ s_d *
      ∑ d₀ ∈ D0Fin, ∑ V_hi ∈ VhiFin, (goodVlo d₀ V_hi).card := by
    have hGd : GdFin.card = Fintype.card F ^ s_d := by
      rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_monicOfDegree,
        Nat.card_eq_fintype_card]
    calc IdxTuple.card
        ≤ ∑ p ∈ (GdFin ×ˢ D0Fin) ×ˢ VhiFin, ((goodVlo p.1.2 p.2).map _).card := Finset.card_biUnion_le
      _ = ∑ p ∈ (GdFin ×ˢ D0Fin) ×ˢ VhiFin, (goodVlo p.1.2 p.2).card :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.card_map _
      _ = ∑ gd ∈ GdFin ×ˢ D0Fin, ∑ V_hi ∈ VhiFin, (goodVlo gd.2 V_hi).card := Finset.sum_product ..
      _ = ∑ _g_d ∈ GdFin, ∑ d₀ ∈ D0Fin, ∑ V_hi ∈ VhiFin, (goodVlo d₀ V_hi).card := Finset.sum_product ..
      _ = Fintype.card F ^ s_d * ∑ d₀ ∈ D0Fin, ∑ V_hi ∈ VhiFin, (goodVlo d₀ V_hi).card := by
          rw [Finset.sum_const, smul_eq_mul, hGd]
  calc Set.ncard Target
      ≤ Set.ncard (⋃ t ∈ (IdxTuple : Set _), fibT t) := Set.ncard_le_ncard hcovT hUfinT
    _ ≤ ∑ t ∈ IdxTuple, Set.ncard (fibT t) := ncard_biUnion_finset_le' IdxTuple fibT hffT
    _ ≤ ∑ _t ∈ IdxTuple, Fintype.card F ^ ((n - d_b) - K₁_til) * Fintype.card F ^ (shiftCap n) :=
        Finset.sum_le_sum hfibT_le
    _ = IdxTuple.card * (Fintype.card F ^ ((n - d_b) - K₁_til) * Fintype.card F ^ (shiftCap n)) := by simp
    _ ≤ (Fintype.card F ^ s_d * ∑ d₀ ∈ D0Fin, ∑ V_hi ∈ VhiFin, (goodVlo d₀ V_hi).card) *
          (Fintype.card F ^ ((n - d_b) - K₁_til) * Fintype.card F ^ (shiftCap n)) :=
        Nat.mul_le_mul_right _ hIdx_card
    _ = Fintype.card F ^ ((shiftCap n) + s_d + ((n - d_b) - K₁_til)) *
          ∑ d₀ ∈ D0Fin, ∑ V_hi ∈ VhiFin, (goodVlo d₀ V_hi).card := by rw [pow_add, pow_add]; ring

set_option maxHeartbeats 2000000 in
/-- Bound VII using `ASVandermondeBoundMax2` (gives `betaTwo (max 2 (d_d / D_star)) ^ D_star`). -/
lemma boundVII_count_le_of_as_bound_max2 {a : ℕ} (hcard : Fintype.card F = 2 ^ a)
    (hAS : ASVandermondeBoundMax2 F a)
    {h : F[X]} (hh : h ≠ 0) {n d_b d_d ℓ r_d_cut D_star : ℕ}
    (hbd : d_b ≤ d_d) (hsum : d_b + d_d ≤ n)
    (hD_pos : 1 ≤ D_star)
    (hD_hi : D_star + r_d_cut / 2 + 2 * ℓ ≤ (n - d_b + d_d) / 2)
    (hD_lt_d : D_star + r_d_cut + (shiftCap n) < d_d)
    (hdb_lt_d : d_b + r_d_cut + (shiftCap n) < d_d) :
    smallSumN_P2_small_pow_d F h n d_b d_d ℓ r_d_cut ≤
      ((r_d_cut : ℝ) + 1) * (Fintype.card F : ℝ) ^ (shiftCap n + 1) * (Fintype.card F : ℝ) ^ (shiftCap n) *
        ((Fintype.card F : ℝ) ^ ((n + r_d_cut / 2 - ℓ : ℕ) : ℝ) +
         ((d_d : ℝ) + 1) * (Fintype.card F : ℝ) ^ ((n + D_star + r_d_cut / 2 - d_b - ℓ : ℕ) : ℝ) +
         ((D_star : ℝ) + 1) * (betaTwo (max 2 ((d_d : ℝ) / (D_star : ℝ)))) ^ D_star *
           (Fintype.card F : ℝ) ^ ((((n + d_d - d_b : ℕ) : ℝ) - (ℓ : ℝ) -
             (D_star : ℝ) / 2 + 1 / 2))) := by
  classical
  set q : ℝ := (Fintype.card F : ℝ)
  have hqpos : (0 : ℝ) < q := by simp only [q]; exact_mod_cast Fintype.card_pos (α := F)
  have hq1 : (1 : ℝ) ≤ q := by simp only [q]; exact_mod_cast Fintype.card_pos (α := F)
  have hcard_nat : Nat.card F = 2 ^ a := by rwa [Nat.card_eq_fintype_card]
  have hmax2_gt1 : (1 : ℝ) < max 2 ((d_d : ℝ) / (D_star : ℝ)) :=
    lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_max_left _ _)
  have hbeta_pos : 0 < betaTwo (max 2 ((d_d : ℝ) / (D_star : ℝ))) := betaTwo_pos hmax2_gt1
  have hperPsg : ∀ P ∈ primesOfDegCoprime F h ℓ, ∀ s_d : ℕ, 2 * s_d < r_d_cut →
      ∀ g_h ∈ smallDivisors h n,
      (Set.ncard {x ∈ smallQuads F h n d_b d_d |
        IsCoprime P (x.2.1 * x.2.2.2) ∧ wronskianSqrt x.2.2.2 x.1 ≠ 0 ∧
        P ^ 2 ∣ wronskianSqrt x.2.2.2 x.1 ∧
        ∃ g_d d₀ : F[X], g_d ∈ monicOfDegree F s_d ∧
          d₀ ∈ monicOfDegree F (d_d - 2 * s_d - g_h.natDegree) ∧
          Squarefree (g_h * d₀) ∧ IsCoprime d₀ h ∧
          x.2.2.2 = g_d ^ 2 * (g_h * d₀)} : ℝ) ≤
        q ^ (shiftCap n) *
          (q ^ (n + s_d - 2 * ℓ) +
           ((d_d : ℝ) + 1) * q ^ (n + D_star + s_d - d_b - 2 * ℓ) +
           ((D_star : ℝ) + 1) * (betaTwo (max 2 ((d_d : ℝ) / (D_star : ℝ)))) ^ D_star *
             q ^ ((((n + d_d - d_b : ℕ) : ℝ) - 2 * (ℓ : ℝ) - (D_star : ℝ) / 2 + 1 / 2))) := by
    intro P hP s_d hs_d g_h hg_h
    obtain ⟨_, hgh_dvd, hgh_deg⟩ := (mem_smallDivisors hh).mp hg_h
    set K₁ : ℕ := (n - d_b + d_d) / 2
    set d' : ℕ := d_d - 2 * s_d - g_h.natDegree
    have hd'_gt_D : D_star < d' := by omega
    have hd'_gt_db : d_b < d' := by omega
    have hd'_le_dd : d' ≤ d_d := by omega
    set d_sqf : ℕ := d_d - 2 * s_d
    set K₁_til : ℕ := ((n - d_b) + d_sqf) / 2
    have hK₁_til_eq : K₁_til = K₁ - s_d := by omega
    have hD_le_rem : D_star ≤ K₁_til - 2 * ℓ := by omega
    let D0Fin : Finset F[X] :=
      (monicOfDegree_finite (F := F) d').toFinset.filter
        (fun d₀ ↦ Squarefree (g_h * d₀) ∧ IsCoprime d₀ h ∧ IsCoprime P d₀)
    let VloFin : Finset F[X] := (finite_degree_lt (F := F) D_star).toFinset
    let Rfin : Finset F[X] := (finite_degree_lt (F := F) (d' - d_b)).toFinset
    let goodVlo (d₀ V_hi : F[X]) : Finset F[X] :=
      VloFin.filter fun V_lo ↦
        IsCoprime (V_hi + V_lo) d₀ ∧
        ((h * Polynomial.derivative (g_h * d₀) *
            polyInvMod d₀ (P ^ 4 * (V_hi + V_lo) ^ 2) + Polynomial.X ^ d_b) %ₘ d₀).degree <
          (d_b : WithBot ℕ)
    let Target := {x ∈ smallQuads F h n d_b d_d |
      IsCoprime P (x.2.1 * x.2.2.2) ∧ wronskianSqrt x.2.2.2 x.1 ≠ 0 ∧
      P ^ 2 ∣ wronskianSqrt x.2.2.2 x.1 ∧
      ∃ g_d d₀ : F[X], g_d ∈ monicOfDegree F s_d ∧
        d₀ ∈ monicOfDegree F d' ∧ Squarefree (g_h * d₀) ∧ IsCoprime d₀ h ∧
        x.2.2.2 = g_d ^ 2 * (g_h * d₀)}
    obtain ⟨VhiFin, hVhi_card, hnat_step1⟩ :=
      boundVII_max2_step1 hh hbd hsum hD_pos hD_hi hD_lt_d hdb_lt_d hP hs_d hg_h
    have hTarget_step1 : (Set.ncard Target : ℝ) ≤
        q ^ ((shiftCap n) + s_d + ((n - d_b) - K₁_til)) *
          ∑ d₀ ∈ D0Fin, ∑ V_hi ∈ VhiFin, ((goodVlo d₀ V_hi).card : ℝ) := by
      simp only [q]; exact_mod_cast hnat_step1
    let innerAbs (d₀ V_hi r : F[X]) : ℝ :=
      |((∑ V_lo ∈ VloFin.filter (fun V_lo ↦ IsCoprime (V_hi + V_lo) d₀),
          psi2 a (resMod d₀ (r * (h * Polynomial.derivative (g_h * d₀)) *
            polyInvMod d₀ (P ^ 4 * (V_hi + V_lo) ^ 2))) : ℤ) : ℝ)|
    have hgoodVlo_le : ∀ d₀ ∈ D0Fin, ∀ V_hi ∈ VhiFin,
        ((goodVlo d₀ V_hi).card : ℝ) ≤ (q ^ (d' - d_b))⁻¹ * ∑ r ∈ Rfin, innerAbs d₀ V_hi r := by
      intro d₀ hd₀_flt V_hi _
      have hd₀ : d₀ ∈ monicOfDegree F d' :=
        (monicOfDegree_finite _).mem_toFinset.mp (Finset.mem_filter.mp hd₀_flt).1
      let Vcop := VloFin.filter (fun V_lo ↦ IsCoprime (V_hi + V_lo) d₀)
      let Rfn (V_lo : F[X]) : F[X] :=
        (h * Polynomial.derivative (g_h * d₀) *
          polyInvMod d₀ (P ^ 4 * (V_hi + V_lo) ^ 2) + Polynomial.X ^ d_b) %ₘ d₀
      have hint_eq : ((goodVlo d₀ V_hi).card : ℤ) * ((Fintype.card F ^ (d' - d_b) : ℕ) : ℤ) =
          ∑ r ∈ Rfin, psi2 a (resMod d₀ (r * Polynomial.X ^ d_b)) *
            ∑ V_lo ∈ Vcop, psi2 a (resMod d₀ (r * (h * Polynomial.derivative (g_h * d₀)) *
              polyInvMod d₀ (P ^ 4 * (V_hi + V_lo) ^ 2))) := by
        have hlhs : ((goodVlo d₀ V_hi).card : ℤ) * ((Fintype.card F ^ (d' - d_b) : ℕ) : ℤ) =
            ∑ V_lo ∈ Vcop,
              if (Rfn V_lo).degree < (d_b : WithBot ℕ) then
                ((Fintype.card F ^ (d' - d_b) : ℕ) : ℤ) else 0 := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
          congr 2; apply congrArg Finset.card; ext V_lo
          simp only [goodVlo, Vcop, Rfn, Finset.mem_filter]; tauto
        rw [hlhs]
        have hinner : ∀ V_lo ∈ Vcop,
            (if (Rfn V_lo).degree < (d_b : WithBot ℕ) then
              ((Fintype.card F ^ (d' - d_b) : ℕ) : ℤ) else 0) =
            ∑ r ∈ Rfin, psi2 a (resMod d₀ (r * Polynomial.X ^ d_b)) *
              psi2 a (resMod d₀ (r * (h * Polynomial.derivative (g_h * d₀)) *
                polyInvMod d₀ (P ^ 4 * (V_hi + V_lo) ^ 2))) := by
          intro V_lo _
          have hRlt : (Rfn V_lo).degree < (d' : WithBot ℕ) := by
            have h1 := Polynomial.degree_modByMonic_lt
              (h * Polynomial.derivative (g_h * d₀) *
                polyInvMod d₀ (P ^ 4 * (V_hi + V_lo) ^ 2) + Polynomial.X ^ d_b) hd₀.1
            rwa [Polynomial.degree_eq_natDegree hd₀.1.ne_zero, hd₀.2] at h1
          rw [← sum_psi2_resMod_degreeLT hcard hd₀ hd'_gt_db hRlt]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          have hcongr : resMod d₀ (r * Rfn V_lo) =
              resMod d₀ (r * Polynomial.X ^ d_b) +
              resMod d₀ (r * (h * Polynomial.derivative (g_h * d₀)) *
                polyInvMod d₀ (P ^ 4 * (V_hi + V_lo) ^ 2)) := by
            rw [← resMod_add]
            refine resMod_congr hd₀.1 ?_
            set A_pol := h * Polynomial.derivative (g_h * d₀) *
              polyInvMod d₀ (P ^ 4 * (V_hi + V_lo) ^ 2) + Polynomial.X ^ d_b
            have hdiv := Polynomial.modByMonic_add_div A_pol d₀
            have hmod_dvd : d₀ ∣ Rfn V_lo - A_pol := ⟨-(A_pol /ₘ d₀), by dsimp only [Rfn]; linear_combination hdiv⟩
            have hrew : r * Rfn V_lo - (r * Polynomial.X ^ d_b +
                r * (h * Polynomial.derivative (g_h * d₀)) *
                  polyInvMod d₀ (P ^ 4 * (V_hi + V_lo) ^ 2)) = r * (Rfn V_lo - A_pol) := by
              dsimp only [A_pol]; ring
            rw [hrew]; exact dvd_mul_of_dvd_right hmod_dvd r
          rw [hcongr, psi2_add a _ _ (pow_two_pow_eq_self_of_card hcard_nat _)
            (pow_two_pow_eq_self_of_card hcard_nat _)]
        rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
        exact Finset.sum_congr rfl fun r _ ↦ (Finset.mul_sum ..).symm
      have hreal_eq : ((goodVlo d₀ V_hi).card : ℝ) * q ^ (d' - d_b) =
          ∑ r ∈ Rfin, (psi2 a (resMod d₀ (r * Polynomial.X ^ d_b)) : ℝ) *
            ((∑ V_lo ∈ Vcop, psi2 a (resMod d₀ (r * (h * Polynomial.derivative (g_h * d₀)) *
              polyInvMod d₀ (P ^ 4 * (V_hi + V_lo) ^ 2))) : ℤ) : ℝ) := by
        have h1 : (((goodVlo d₀ V_hi).card : ℤ) * ((Fintype.card F ^ (d' - d_b) : ℕ) : ℤ) : ℝ) =
            ((∑ r ∈ Rfin, psi2 a (resMod d₀ (r * Polynomial.X ^ d_b)) *
              ∑ V_lo ∈ Vcop, psi2 a (resMod d₀ (r * (h * Polynomial.derivative (g_h * d₀)) *
                polyInvMod d₀ (P ^ 4 * (V_hi + V_lo) ^ 2))) : ℤ) : ℝ) := by
          exact_mod_cast hint_eq
        simpa [q] using h1
      have htri : ((goodVlo d₀ V_hi).card : ℝ) * q ^ (d' - d_b) ≤ ∑ r ∈ Rfin, innerAbs d₀ V_hi r := by
        calc ((goodVlo d₀ V_hi).card : ℝ) * q ^ (d' - d_b)
            ≤ |((goodVlo d₀ V_hi).card : ℝ) * q ^ (d' - d_b)| := le_abs_self _
          _ = |∑ r ∈ Rfin, (psi2 a (resMod d₀ (r * Polynomial.X ^ d_b)) : ℝ) *
                ((∑ V_lo ∈ Vcop, psi2 a (resMod d₀ (r * (h * Polynomial.derivative (g_h * d₀)) *
                  polyInvMod d₀ (P ^ 4 * (V_hi + V_lo) ^ 2))) : ℤ) : ℝ)| := by rw [hreal_eq]
          _ ≤ ∑ r ∈ Rfin, |(psi2 a (resMod d₀ (r * Polynomial.X ^ d_b)) : ℝ) *
                ((∑ V_lo ∈ Vcop, psi2 a (resMod d₀ (r * (h * Polynomial.derivative (g_h * d₀)) *
                  polyInvMod d₀ (P ^ 4 * (V_hi + V_lo) ^ 2))) : ℤ) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ r ∈ Rfin, innerAbs d₀ V_hi r := by
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              rw [abs_mul, abs_psi2_eq_one, one_mul]
      rw [inv_mul_eq_div, le_div_iff₀' (pow_pos hqpos _), mul_comm]; exact htri
    have htriv_inner : ∀ d₀ V_hi r, innerAbs d₀ V_hi r ≤ q ^ D_star := by
      intro d₀ V_hi r
      dsimp only [innerAbs]; rw [Int.cast_sum]
      calc |∑ V_lo ∈ VloFin.filter (fun V_lo ↦ IsCoprime (V_hi + V_lo) d₀), _|
          ≤ ∑ V_lo ∈ VloFin.filter (fun V_lo ↦ IsCoprime (V_hi + V_lo) d₀),
              |(psi2 a (resMod d₀ (r * (h * Polynomial.derivative (g_h * d₀)) *
                polyInvMod d₀ (P ^ 4 * (V_hi + V_lo) ^ 2))) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ = ((VloFin.filter (fun V_lo ↦ IsCoprime (V_hi + V_lo) d₀)).card : ℝ) := by
            rw [Finset.sum_congr rfl (fun _ _ ↦ abs_psi2_eq_one _ _), Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ (VloFin.card : ℝ) := by exact_mod_cast Finset.card_filter_le ..
        _ = q ^ D_star := by
            simp only [q]
            have hc : VloFin.card = Fintype.card F ^ D_star := by
              rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_degree_lt, Nat.card_eq_fintype_card]
            exact_mod_cast hc
    have hD0_card : (D0Fin.card : ℝ) ≤ q ^ d' := by
      simp only [q]
      have h1 : D0Fin.card ≤ Fintype.card F ^ d' :=
        (Finset.card_filter_le ..).trans (by
          rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_monicOfDegree, Nat.card_eq_fintype_card])
      exact_mod_cast h1
    have hRfin_card : (Rfin.card : ℝ) = q ^ (d' - d_b) := by
      simp only [q]
      have h1 : Rfin.card = Fintype.card F ^ (d' - d_b) := by
        rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ncard_degree_lt, Nat.card_eq_fintype_card]
      exact_mod_cast h1
    have hVhi_cardR : (VhiFin.card : ℝ) = q ^ (K₁_til - 2 * ℓ - D_star) := by
      simp only [q]; exact_mod_cast hVhi_card
    have hperVhi : ∀ V_hi ∈ VhiFin,
        ∑ d₀ ∈ D0Fin, ∑ r ∈ Rfin, innerAbs d₀ V_hi r ≤
          q ^ d' * q ^ D_star +
          ((d_d : ℝ) + 1) * q ^ (d' - d_b + D_star) * q ^ D_star +
          q ^ d' * q ^ (d' - d_b) *
            (((D_star : ℝ) + 1) * (betaTwo (max 2 ((d_d : ℝ) / (D_star : ℝ)))) ^ D_star *
              q ^ (((D_star : ℝ) + 1) / 2)) := by
      intro V_hi _
      let DR := D0Fin ×ˢ Rfin
      let DR0 := DR.filter (fun p ↦ p.2 = 0)
      let DRdeg := DR.filter (fun p ↦ p.2 ≠ 0 ∧ d' - D_star ≤ (EuclideanDomain.gcd p.1 p.2).natDegree)
      let DRgood := DR.filter (fun p ↦ p.2 ≠ 0 ∧ (EuclideanDomain.gcd p.1 p.2).natDegree < d' - D_star)
      have hpartR : ∑ p ∈ DR, innerAbs p.1 V_hi p.2 ≤
          (∑ p ∈ DR0, innerAbs p.1 V_hi p.2) +
          (∑ p ∈ DRdeg, innerAbs p.1 V_hi p.2) +
          (∑ p ∈ DRgood, innerAbs p.1 V_hi p.2) := by
        have hsub : DR ⊆ (DR0 ∪ DRdeg) ∪ DRgood := by
          intro p hp; simp only [DR0, DRdeg, DRgood, Finset.mem_union, Finset.mem_filter]
          by_cases hr0 : p.2 = 0
          · exact Or.inl (Or.inl ⟨hp, hr0⟩)
          · by_cases hdeg : d' - D_star ≤ (EuclideanDomain.gcd p.1 p.2).natDegree
            · exact Or.inl (Or.inr ⟨hp, hr0, hdeg⟩)
            · exact Or.inr ⟨hp, hr0, Nat.lt_of_not_le hdeg⟩
        have hunion : ∀ s t : Finset (F[X] × F[X]),
            ∑ p ∈ s ∪ t, innerAbs p.1 V_hi p.2 ≤
              (∑ p ∈ s, innerAbs p.1 V_hi p.2) + ∑ p ∈ t, innerAbs p.1 V_hi p.2 := fun s t ↦ by
          have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := fun p ↦ innerAbs p.1 V_hi p.2)
          have hi : 0 ≤ ∑ p ∈ s ∩ t, innerAbs p.1 V_hi p.2 := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
          linarith
        calc ∑ p ∈ DR, innerAbs p.1 V_hi p.2
            ≤ ∑ p ∈ (DR0 ∪ DRdeg) ∪ DRgood, innerAbs p.1 V_hi p.2 :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ abs_nonneg _
          _ ≤ (∑ p ∈ DR0 ∪ DRdeg, innerAbs p.1 V_hi p.2) + ∑ p ∈ DRgood, innerAbs p.1 V_hi p.2 := hunion _ _
          _ ≤ _ := add_le_add (hunion _ _) le_rfl
      have hDR0 : ∑ p ∈ DR0, innerAbs p.1 V_hi p.2 ≤ q ^ d' * q ^ D_star := by
        have hcard0 : (DR0.card : ℝ) ≤ q ^ d' := by
          have hle : DR0.card ≤ D0Fin.card :=
            Finset.card_le_card_of_injOn Prod.fst
              (fun p hp ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
              (fun p₁ h1 p₂ h2 he ↦ Prod.ext he ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm))
          exact (by exact_mod_cast hle : (DR0.card : ℝ) ≤ (D0Fin.card : ℝ)).trans hD0_card
        calc ∑ p ∈ DR0, innerAbs p.1 V_hi p.2
            ≤ ∑ _p ∈ DR0, q ^ D_star := Finset.sum_le_sum fun p _ ↦ htriv_inner p.1 V_hi p.2
          _ = (DR0.card : ℝ) * q ^ D_star := by simp
          _ ≤ q ^ d' * q ^ D_star := mul_le_mul_of_nonneg_right hcard0 (by positivity)
      have hDRdeg : ∑ p ∈ DRdeg, innerAbs p.1 V_hi p.2 ≤
          ((d_d : ℝ) + 1) * q ^ (d' - d_b + D_star) * q ^ D_star := by
        have hcard_deg : (DRdeg.card : ℝ) ≤ ((d_d : ℝ) + 1) * q ^ (d' - d_b + D_star) := by
          have hsub_deg : (DRdeg : Set (F[X] × F[X])) ⊆
              {p | p.1 ∈ monicOfDegree F d' ∧ p.2 ≠ 0 ∧
                p.2.degree < ((d' - d_b : ℕ) : WithBot ℕ) ∧
                d' - D_star ≤ (EuclideanDomain.gcd p.1 p.2).natDegree} := by
            rintro ⟨d₀, r⟩ hmem
            obtain ⟨hprod, hrne, hgcd⟩ := Finset.mem_filter.mp hmem
            obtain ⟨hd₀m, hrm⟩ := Finset.mem_product.mp hprod
            exact ⟨(monicOfDegree_finite _).mem_toFinset.mp (Finset.mem_filter.mp hd₀m).1,
              hrne, (finite_degree_lt (F := F) _).mem_toFinset.mp hrm, hgcd⟩
          have hfin_deg : ({p : F[X] × F[X] | p.1 ∈ monicOfDegree F d' ∧ p.2 ≠ 0 ∧
              p.2.degree < ((d' - d_b : ℕ) : WithBot ℕ) ∧
              d' - D_star ≤ (EuclideanDomain.gcd p.1 p.2).natDegree}).Finite :=
            ((monicOfDegree_finite d').prod (finite_degree_lt (F := F) (d' - d_b))).subset
              fun _ hp ↦ ⟨hp.1, hp.2.2.1⟩
          have hnat := (Set.ncard_le_ncard hsub_deg hfin_deg).trans
            (card_degenerate_d0_r_le' (F := F) hd'_gt_db hd'_gt_D)
          rw [Set.ncard_coe_finset] at hnat
          have hnat2 : DRdeg.card ≤ (d_d + 1) * Fintype.card F ^ (d' - d_b + D_star) :=
            hnat.trans (Nat.mul_le_mul_right _ (by omega))
          simp only [q]; exact_mod_cast hnat2
        calc ∑ p ∈ DRdeg, innerAbs p.1 V_hi p.2
            ≤ ∑ _p ∈ DRdeg, q ^ D_star := Finset.sum_le_sum fun p _ ↦ htriv_inner p.1 V_hi p.2
          _ = (DRdeg.card : ℝ) * q ^ D_star := by simp
          _ ≤ ((d_d : ℝ) + 1) * q ^ (d' - d_b + D_star) * q ^ D_star :=
              mul_le_mul_of_nonneg_right hcard_deg (by positivity)
      have hDRgood : ∑ p ∈ DRgood, innerAbs p.1 V_hi p.2 ≤
          q ^ d' * q ^ (d' - d_b) *
            (((D_star : ℝ) + 1) * (betaTwo (max 2 ((d_d : ℝ) / (D_star : ℝ)))) ^ D_star *
              q ^ (((D_star : ℝ) + 1) / 2)) := by
        have hterm : ∀ p ∈ DRgood, innerAbs p.1 V_hi p.2 ≤
            ((D_star : ℝ) + 1) * (betaTwo (max 2 ((d_d : ℝ) / (D_star : ℝ)))) ^ D_star *
              q ^ (((D_star : ℝ) + 1) / 2) := by
          rintro ⟨d₀, r⟩ hmem
          obtain ⟨hprod, hrne, hgcd⟩ := Finset.mem_filter.mp hmem
          obtain ⟨hd₀_flt, _⟩ := Finset.mem_product.mp hprod
          obtain ⟨hd₀_m, hdt_sqf, hd₀_h, hP_d₀⟩ := Finset.mem_filter.mp hd₀_flt
          have hd₀ : d₀ ∈ monicOfDegree F d' := (monicOfDegree_finite _).mem_toFinset.mp hd₀_m
          have hd₀_sqf : Squarefree d₀ := hdt_sqf.squarefree_of_dvd (dvd_mul_left d₀ g_h)
          have hcop_dt' : IsCoprime d₀ (Polynomial.derivative (g_h * d₀)) :=
            IsCoprime.of_mul_left_right (isCoprime_derivative_of_squarefree hdt_sqf)
          have hcop_num : IsCoprime d₀ (h * Polynomial.derivative (g_h * d₀)) := hd₀_h.mul_right hcop_dt'
          have hcop_den : IsCoprime d₀ (P ^ 4) := hP_d₀.symm.pow_right
          have hAS_app := hAS D_star d' hD_pos hd'_gt_D d₀ r
            (h * Polynomial.derivative (g_h * d₀)) (P ^ 4) V_hi hd₀ hd₀_sqf
            hcop_num hcop_den hrne hgcd
          have hDposR : (0 : ℝ) < (D_star : ℝ) := by exact_mod_cast hD_pos
          have hr1 : (1 : ℝ) < max 2 ((d' : ℝ) / (D_star : ℝ)) :=
            lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_max_left _ _)
          have hmax_le : max 2 ((d' : ℝ) / (D_star : ℝ)) ≤ max 2 ((d_d : ℝ) / (D_star : ℝ)) :=
            max_le_max_left 2 (div_le_div_of_nonneg_right (by exact_mod_cast hd'_le_dd) hDposR.le)
          have hbeta_le : betaTwo (max 2 ((d' : ℝ) / (D_star : ℝ))) ≤
              betaTwo (max 2 ((d_d : ℝ) / (D_star : ℝ))) :=
            betaTwo_mono hr1 hmax2_gt1 hmax_le
          have hpow_le : (betaTwo (max 2 ((d' : ℝ) / (D_star : ℝ)))) ^ D_star ≤
              (betaTwo (max 2 ((d_d : ℝ) / (D_star : ℝ)))) ^ D_star :=
            pow_le_pow_left₀ (betaTwo_pos hr1).le hbeta_le D_star
          exact hAS_app.trans (by
            simpa only [q] using mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpow_le (by positivity : (0 : ℝ) ≤ (D_star : ℝ) + 1))
              (Real.rpow_nonneg hqpos.le _))
        have hDRgood_card : (DRgood.card : ℝ) ≤ q ^ d' * q ^ (d' - d_b) := by
          have h1 : (DRgood.card : ℝ) ≤ (DR.card : ℝ) := by exact_mod_cast Finset.card_filter_le ..
          rw [Finset.card_product, Nat.cast_mul, hRfin_card] at h1
          exact h1.trans (mul_le_mul_of_nonneg_right hD0_card (by positivity))
        calc ∑ p ∈ DRgood, innerAbs p.1 V_hi p.2
            ≤ ∑ _p ∈ DRgood, ((D_star : ℝ) + 1) * (betaTwo (max 2 ((d_d : ℝ) / (D_star : ℝ)))) ^ D_star *
                q ^ (((D_star : ℝ) + 1) / 2) := Finset.sum_le_sum hterm
          _ = (DRgood.card : ℝ) * (((D_star : ℝ) + 1) *
                (betaTwo (max 2 ((d_d : ℝ) / (D_star : ℝ)))) ^ D_star *
                q ^ (((D_star : ℝ) + 1) / 2)) := by simp
          _ ≤ q ^ d' * q ^ (d' - d_b) * (((D_star : ℝ) + 1) *
                (betaTwo (max 2 ((d_d : ℝ) / (D_star : ℝ)))) ^ D_star *
                q ^ (((D_star : ℝ) + 1) / 2)) :=
              mul_le_mul_of_nonneg_right hDRgood_card (by positivity)
      rw [← Finset.sum_product']
      exact hpartR.trans (add_le_add (add_le_add hDR0 hDRdeg) hDRgood)
    set InnerBound : ℝ :=
      q ^ d' * q ^ D_star +
      ((d_d : ℝ) + 1) * q ^ (d' - d_b + D_star) * q ^ D_star +
      q ^ d' * q ^ (d' - d_b) *
        (((D_star : ℝ) + 1) * (betaTwo (max 2 ((d_d : ℝ) / (D_star : ℝ)))) ^ D_star *
          q ^ (((D_star : ℝ) + 1) / 2))
    have htriple :
        ∑ d₀ ∈ D0Fin, ∑ V_hi ∈ VhiFin, ∑ r ∈ Rfin, innerAbs d₀ V_hi r ≤
          (VhiFin.card : ℝ) * InnerBound := by
      calc ∑ d₀ ∈ D0Fin, ∑ V_hi ∈ VhiFin, ∑ r ∈ Rfin, innerAbs d₀ V_hi r
          = ∑ V_hi ∈ VhiFin, ∑ d₀ ∈ D0Fin, ∑ r ∈ Rfin, innerAbs d₀ V_hi r := Finset.sum_comm
        _ ≤ ∑ _V_hi ∈ VhiFin, InnerBound := Finset.sum_le_sum hperVhi
        _ = (VhiFin.card : ℝ) * InnerBound := by rw [Finset.sum_const, nsmul_eq_mul]
    have hsum_good : ∑ d₀ ∈ D0Fin, ∑ V_hi ∈ VhiFin, ((goodVlo d₀ V_hi).card : ℝ) ≤
        (q ^ (d' - d_b))⁻¹ * ∑ d₀ ∈ D0Fin, ∑ V_hi ∈ VhiFin, ∑ r ∈ Rfin, innerAbs d₀ V_hi r := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun d₀ hd₀ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun V_hi hVhi ↦ hgoodVlo_le d₀ hd₀ V_hi hVhi
    set Pref : ℝ := q ^ ((shiftCap n) + s_d + ((n - d_b) - K₁_til)) *
      (q ^ (d' - d_b))⁻¹ * (VhiFin.card : ℝ)
    have hPref_eq : Pref = q ^ (shiftCap n) *
        q ^ (((s_d + (n - d_b) - 2 * ℓ - D_star : ℕ) : ℝ) - ((d' - d_b : ℕ) : ℝ)) := by
      dsimp only [Pref]
      rw [hVhi_cardR, ← Real.rpow_natCast q (d' - d_b), ← Real.rpow_neg hqpos.le,
        ← Real.rpow_natCast q ((shiftCap n) + s_d + ((n - d_b) - K₁_til)),
        ← Real.rpow_natCast q (K₁_til - 2 * ℓ - D_star), ← Real.rpow_natCast q (shiftCap n),
        mul_assoc, mul_comm (q ^ (-((d' - d_b : ℕ) : ℝ))), ← mul_assoc,
        ← Real.rpow_add hqpos, ← Real.rpow_add hqpos, ← Real.rpow_add hqpos]
      congr 1
      have hK_le : K₁_til ≤ n - d_b := by omega
      have h1 : ((shiftCap n) + s_d + ((n - d_b) - K₁_til) + (K₁_til - 2 * ℓ - D_star) : ℕ) =
          (shiftCap n) + (s_d + (n - d_b) - 2 * ℓ - D_star) := by omega
      have h2 : (((shiftCap n) + s_d + ((n - d_b) - K₁_til) : ℕ) : ℝ) +
          ((K₁_til - 2 * ℓ - D_star : ℕ) : ℝ) =
          ((shiftCap n) : ℝ) + ((s_d + (n - d_b) - 2 * ℓ - D_star : ℕ) : ℝ) := by
        rw [← Nat.cast_add, h1, Nat.cast_add]
      linarith
    have hcombine : (Set.ncard Target : ℝ) ≤ Pref * InnerBound := by
      calc (Set.ncard Target : ℝ)
          ≤ q ^ ((shiftCap n) + s_d + ((n - d_b) - K₁_til)) *
              ((q ^ (d' - d_b))⁻¹ * ∑ d₀ ∈ D0Fin, ∑ V_hi ∈ VhiFin, ∑ r ∈ Rfin, innerAbs d₀ V_hi r) :=
            hTarget_step1.trans (mul_le_mul_of_nonneg_left hsum_good (by positivity))
        _ ≤ q ^ ((shiftCap n) + s_d + ((n - d_b) - K₁_til)) *
              ((q ^ (d' - d_b))⁻¹ * ((VhiFin.card : ℝ) * InnerBound)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htriple (by positivity)) (by positivity)
        _ = Pref * InnerBound := by dsimp only [Pref]; ring
    -- Simplify the 3 product terms!
    have h2l_le_base : 2 * ℓ + D_star ≤ s_d + (n - d_b) := by omega
    have hsub1 : ((s_d + (n - d_b) - 2 * ℓ - D_star : ℕ) : ℝ) =
        (s_d : ℝ) + (n : ℝ) - (d_b : ℝ) - 2 * (ℓ : ℝ) - (D_star : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_sub (by omega),
        Nat.cast_mul, Nat.cast_ofNat]; ring
    have hsub2 : ((d' - d_b : ℕ) : ℝ) = (d' : ℝ) - (d_b : ℝ) := Nat.cast_sub (by omega)
    have hT1 : q ^ (((s_d + (n - d_b) - 2 * ℓ - D_star : ℕ) : ℝ) - ((d' - d_b : ℕ) : ℝ)) *
        (q ^ d' * q ^ D_star) = q ^ (n + s_d - 2 * ℓ) := by
      rw [← Real.rpow_natCast q d', ← Real.rpow_natCast q D_star, ← Real.rpow_add hqpos,
        ← Real.rpow_add hqpos, ← Real.rpow_natCast q (n + s_d - 2 * ℓ)]
      congr 1
      have hsub3 : ((n + s_d - 2 * ℓ : ℕ) : ℝ) = (n : ℝ) + (s_d : ℝ) - 2 * (ℓ : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      linarith only [hsub1, hsub2, hsub3]
    have hT2 : q ^ (((s_d + (n - d_b) - 2 * ℓ - D_star : ℕ) : ℝ) - ((d' - d_b : ℕ) : ℝ)) *
        (q ^ (d' - d_b + D_star) * q ^ D_star) = q ^ (n + D_star + s_d - d_b - 2 * ℓ) := by
      rw [← Real.rpow_natCast q (d' - d_b + D_star), ← Real.rpow_natCast q D_star,
        ← Real.rpow_add hqpos, ← Real.rpow_add hqpos,
        ← Real.rpow_natCast q (n + D_star + s_d - d_b - 2 * ℓ)]
      congr 1
      have hsub3 : ((d' - d_b + D_star : ℕ) : ℝ) = (d' : ℝ) - (d_b : ℝ) + (D_star : ℝ) := by
        rw [Nat.cast_add, hsub2]
      have hsub4 : ((n + D_star + s_d - d_b - 2 * ℓ : ℕ) : ℝ) =
          (n : ℝ) + (D_star : ℝ) + (s_d : ℝ) - (d_b : ℝ) - 2 * (ℓ : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_add,
          Nat.cast_mul, Nat.cast_ofNat]
      linarith only [hsub1, hsub2, hsub3, hsub4]
    have hT3 : q ^ (((s_d + (n - d_b) - 2 * ℓ - D_star : ℕ) : ℝ) - ((d' - d_b : ℕ) : ℝ)) *
        (q ^ d' * q ^ (d' - d_b) * q ^ (((D_star : ℝ) + 1) / 2)) ≤
        q ^ ((((n + d_d - d_b : ℕ) : ℝ) - 2 * (ℓ : ℝ) - (D_star : ℝ) / 2 + 1 / 2)) := by
      rw [← Real.rpow_natCast q d', ← Real.rpow_natCast q (d' - d_b), ← Real.rpow_add hqpos,
        ← Real.rpow_add hqpos, ← Real.rpow_add hqpos]
      refine Real.rpow_le_rpow_of_exponent_le hq1 ?_
      have hsub3 : ((n + d_d - d_b : ℕ) : ℝ) = (n : ℝ) + (d_d : ℝ) - (d_b : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_add]
      have hd'_le : (d' : ℝ) + (s_d : ℝ) ≤ (d_d : ℝ) := by exact_mod_cast (show d' + s_d ≤ d_d by omega)
      linarith only [hsub1, hsub2, hsub3, hd'_le]
    refine hcombine.trans ?_
    rw [hPref_eq]
    dsimp only [InnerBound]
    have hexp_dist :
        q ^ (shiftCap n) *
          q ^ (((s_d + (n - d_b) - 2 * ℓ - D_star : ℕ) : ℝ) - ((d' - d_b : ℕ) : ℝ)) *
          (q ^ d' * q ^ D_star +
           ((d_d : ℝ) + 1) * q ^ (d' - d_b + D_star) * q ^ D_star +
           q ^ d' * q ^ (d' - d_b) *
             (((D_star : ℝ) + 1) * (betaTwo (max 2 ((d_d : ℝ) / (D_star : ℝ)))) ^ D_star *
               q ^ (((D_star : ℝ) + 1) / 2))) =
        q ^ (shiftCap n) *
          (q ^ (((s_d + (n - d_b) - 2 * ℓ - D_star : ℕ) : ℝ) - ((d' - d_b : ℕ) : ℝ)) * (q ^ d' * q ^ D_star) +
           ((d_d : ℝ) + 1) * (q ^ (((s_d + (n - d_b) - 2 * ℓ - D_star : ℕ) : ℝ) - ((d' - d_b : ℕ) : ℝ)) *
             (q ^ (d' - d_b + D_star) * q ^ D_star)) +
           ((D_star : ℝ) + 1) * (betaTwo (max 2 ((d_d : ℝ) / (D_star : ℝ)))) ^ D_star *
             (q ^ (((s_d + (n - d_b) - 2 * ℓ - D_star : ℕ) : ℝ) - ((d' - d_b : ℕ) : ℝ)) *
               (q ^ d' * q ^ (d' - d_b) * q ^ (((D_star : ℝ) + 1) / 2)))) := by ring
    rw [hexp_dist, hT1, hT2]
    gcongr
  -- Sum over `s_d, g_h, P`!
  have hperP : ∀ P ∈ primesOfDegCoprime F h ℓ,
      (Set.ncard {x ∈ smallQuads F h n d_b d_d |
        (powPart x.2.2.2).natDegree < r_d_cut ∧
        IsCoprime P (x.2.1 * x.2.2.2) ∧
        wronskianSqrt x.2.2.2 x.1 ≠ 0 ∧
        P ^ 2 ∣ wronskianSqrt x.2.2.2 x.1} : ℝ) ≤
        ((r_d_cut : ℝ) + 1) * q ^ (shiftCap n + 1) * q ^ (shiftCap n) *
          (q ^ (n + r_d_cut / 2 - 2 * ℓ) +
           ((d_d : ℝ) + 1) * q ^ (n + D_star + r_d_cut / 2 - d_b - 2 * ℓ) +
           ((D_star : ℝ) + 1) * (betaTwo (max 2 ((d_d : ℝ) / (D_star : ℝ)))) ^ D_star *
             q ^ ((((n + d_d - d_b : ℕ) : ℝ) - 2 * (ℓ : ℝ) - (D_star : ℝ) / 2 + 1 / 2))) := by
    intro P hP
    let S := {x ∈ smallQuads F h n d_b d_d |
      (powPart x.2.2.2).natDegree < r_d_cut ∧
      IsCoprime P (x.2.1 * x.2.2.2) ∧
      wronskianSqrt x.2.2.2 x.1 ≠ 0 ∧
      P ^ 2 ∣ wronskianSqrt x.2.2.2 x.1}
    let SG := (Finset.range (r_d_cut / 2 + 1)).filter (fun s_d ↦ 2 * s_d < r_d_cut) ×ˢ
      smallDivisors h n
    let Piece (p : ℕ × F[X]) : Set (F[X] × F[X] × F[X] × F[X]) :=
      {x ∈ smallQuads F h n d_b d_d |
        IsCoprime P (x.2.1 * x.2.2.2) ∧ wronskianSqrt x.2.2.2 x.1 ≠ 0 ∧
        P ^ 2 ∣ wronskianSqrt x.2.2.2 x.1 ∧
        ∃ g_d d₀ : F[X], g_d ∈ monicOfDegree F p.1 ∧
          d₀ ∈ monicOfDegree F (d_d - 2 * p.1 - p.2.natDegree) ∧
          Squarefree (p.2 * d₀) ∧ IsCoprime d₀ h ∧
          x.2.2.2 = g_d ^ 2 * (p.2 * d₀)}
    have hcov : S ⊆ ⋃ p ∈ (SG : Set _), Piece p := by
      rintro x ⟨hx, hrd, hcopP, hQne, hP2⟩
      obtain ⟨g_d, d_til, hgd_m, hdt_m, hdt_sqf, hd_eq, _, hdeg_sum, h2gd_le⟩ :=
        exists_sq_mul_squarefree hx.2.2.2.1.1
      rw [hx.2.2.2.1.2] at hdeg_sum
      obtain ⟨hgh_mon, hd₀_mon, _, hdt_eq, hd₀_h⟩ := squarefree_div_gcd_coprime' (h := h) hdt_m hdt_sqf
      set g_h := normalize (EuclideanDomain.gcd d_til h)
      set d₀ := d_til / g_h
      have hgh_dvd_h : g_h ∣ h :=
        (normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_right d_til h)
      have hd₀_deg : d₀.natDegree = d_d - 2 * g_d.natDegree - g_h.natDegree := by
        have h1 := Polynomial.natDegree_mul hgh_mon.ne_zero hd₀_mon.ne_zero
        rw [← hdt_eq] at h1; omega
      have hgh_dvd_d : g_h ∣ x.2.2.2 := by
        rw [hd_eq, hdt_eq]
        exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
      have hgh_deg := hx.2.2.2.2.2.2.2.1.bound hh hgh_dvd_d hgh_dvd_h
      refine Set.mem_iUnion₂.mpr ⟨(g_d.natDegree, g_h), ?_, hx, hcopP, hQne, hP2, g_d, d₀,
        ⟨hgd_m, rfl⟩, ⟨hd₀_mon, hd₀_deg⟩, hdt_eq ▸ hdt_sqf, hd₀_h, hdt_eq ▸ hd_eq⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), by omega⟩, (mem_smallDivisors hh).mpr ⟨hgh_mon, hgh_dvd_h, hgh_deg⟩⟩
    have hPfin : ∀ p ∈ SG, (Piece p).Finite :=
      fun _ _ ↦ (smallQuads_finite h n d_b d_d).subset fun _ hx ↦ hx.1
    have hUfin : (⋃ p ∈ (SG : Set _), Piece p).Finite := SG.finite_toSet.biUnion hPfin
    have hsum_real : (Set.ncard S : ℝ) ≤ ∑ p ∈ SG, (Set.ncard (Piece p) : ℝ) := by
      exact_mod_cast (Set.ncard_le_ncard hcov hUfin).trans (ncard_biUnion_finset_le' SG Piece hPfin)
    have hSG_card : (SG.card : ℝ) ≤ ((r_d_cut : ℝ) + 1) * q ^ (shiftCap n + 1) := by
      have h1 : SG.card ≤ (r_d_cut + 1) * Fintype.card F ^ (shiftCap n + 1) := by
        rw [Finset.card_product]
        have ha : ((Finset.range (r_d_cut / 2 + 1)).filter (fun s_d ↦ 2 * s_d < r_d_cut)).card ≤
            r_d_cut + 1 := (Finset.card_filter_le ..).trans (by rw [Finset.card_range]; omega)
        exact Nat.mul_le_mul ha (card_smallDivisors_le h n)
      simp only [q]; exact_mod_cast h1
    set B_SG : ℝ :=
      q ^ (shiftCap n) *
        (q ^ (n + r_d_cut / 2 - 2 * ℓ) +
         ((d_d : ℝ) + 1) * q ^ (n + D_star + r_d_cut / 2 - d_b - 2 * ℓ) +
         ((D_star : ℝ) + 1) * (betaTwo (max 2 ((d_d : ℝ) / (D_star : ℝ)))) ^ D_star *
           q ^ ((((n + d_d - d_b : ℕ) : ℝ) - 2 * (ℓ : ℝ) - (D_star : ℝ) / 2 + 1 / 2)))
    have hterm_SG : ∀ p ∈ SG, (Set.ncard (Piece p) : ℝ) ≤ B_SG := by
      rintro ⟨s_d, g_h⟩ hp
      obtain ⟨hs_flt, hgh_m⟩ := Finset.mem_product.mp hp
      have hs_lt : 2 * s_d < r_d_cut := (Finset.mem_filter.mp hs_flt).2
      have h1 := hperPsg P hP s_d hs_lt g_h hgh_m
      have hp1 : q ^ (n + s_d - 2 * ℓ) ≤ q ^ (n + r_d_cut / 2 - 2 * ℓ) :=
        pow_le_pow_right₀ hq1 (by omega)
      have hp2 : q ^ (n + D_star + s_d - d_b - 2 * ℓ) ≤ q ^ (n + D_star + r_d_cut / 2 - d_b - 2 * ℓ) :=
        pow_le_pow_right₀ hq1 (by omega)
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      gcongr
    calc (Set.ncard S : ℝ)
        ≤ ∑ p ∈ SG, (Set.ncard (Piece p) : ℝ) := hsum_real
      _ ≤ ∑ _p ∈ SG, B_SG := Finset.sum_le_sum hterm_SG
      _ = (SG.card : ℝ) * B_SG := by simp
      _ ≤ (((r_d_cut : ℝ) + 1) * q ^ (shiftCap n + 1)) * B_SG :=
          mul_le_mul_of_nonneg_right hSG_card (by positivity)
      _ = ((r_d_cut : ℝ) + 1) * q ^ (shiftCap n + 1) * q ^ (shiftCap n) *
            (q ^ (n + r_d_cut / 2 - 2 * ℓ) +
             ((d_d : ℝ) + 1) * q ^ (n + D_star + r_d_cut / 2 - d_b - 2 * ℓ) +
             ((D_star : ℝ) + 1) * (betaTwo (max 2 ((d_d : ℝ) / (D_star : ℝ)))) ^ D_star *
               q ^ ((((n + d_d - d_b : ℕ) : ℝ) - 2 * (ℓ : ℝ) - (D_star : ℝ) / 2 + 1 / 2))) := by
          dsimp only [B_SG]; ring
  have hPcard : ((primesOfDegCoprime F h ℓ).card : ℝ) ≤ q ^ ℓ := by
    simp only [q]; exact_mod_cast card_primesOfDegCoprime_le (F := F) h ℓ
  have h2l_le_n : 2 * ℓ ≤ n := by omega
  have h2l_le_nD : d_b + 2 * ℓ ≤ n + D_star + r_d_cut / 2 := by omega
  set B_P : ℝ :=
    ((r_d_cut : ℝ) + 1) * q ^ (shiftCap n + 1) * q ^ (shiftCap n) *
      (q ^ (n + r_d_cut / 2 - 2 * ℓ) +
       ((d_d : ℝ) + 1) * q ^ (n + D_star + r_d_cut / 2 - d_b - 2 * ℓ) +
       ((D_star : ℝ) + 1) * (betaTwo (max 2 ((d_d : ℝ) / (D_star : ℝ)))) ^ D_star *
         q ^ ((((n + d_d - d_b : ℕ) : ℝ) - 2 * (ℓ : ℝ) - (D_star : ℝ) / 2 + 1 / 2)))
  calc smallSumN_P2_small_pow_d F h n d_b d_d ℓ r_d_cut
      ≤ ∑ _P ∈ primesOfDegCoprime F h ℓ, B_P := Finset.sum_le_sum hperP
    _ = ((primesOfDegCoprime F h ℓ).card : ℝ) * B_P := by simp
    _ ≤ q ^ ℓ * B_P := mul_le_mul_of_nonneg_right hPcard (by positivity)
    _ = ((r_d_cut : ℝ) + 1) * q ^ (shiftCap n + 1) * q ^ (shiftCap n) *
          (q ^ ((n + r_d_cut / 2 - ℓ : ℕ) : ℝ) +
           ((d_d : ℝ) + 1) * q ^ ((n + D_star + r_d_cut / 2 - d_b - ℓ : ℕ) : ℝ) +
           ((D_star : ℝ) + 1) * (betaTwo (max 2 ((d_d : ℝ) / (D_star : ℝ)))) ^ D_star *
             q ^ ((((n + d_d - d_b : ℕ) : ℝ) - (ℓ : ℝ) - (D_star : ℝ) / 2 + 1 / 2))) := by
        dsimp only [B_P]
        have hp1 : q ^ ℓ * q ^ (n + r_d_cut / 2 - 2 * ℓ) = q ^ ((n + r_d_cut / 2 - ℓ : ℕ) : ℝ) := by
          rw [← pow_add, Real.rpow_natCast]; congr 1; omega
        have hp2 : q ^ ℓ * q ^ (n + D_star + r_d_cut / 2 - d_b - 2 * ℓ) =
            q ^ ((n + D_star + r_d_cut / 2 - d_b - ℓ : ℕ) : ℝ) := by
          rw [← pow_add, Real.rpow_natCast]; congr 1; omega
        have hp3 : q ^ ℓ * q ^ ((((n + d_d - d_b : ℕ) : ℝ) - 2 * (ℓ : ℝ) - (D_star : ℝ) / 2 + 1 / 2)) =
            q ^ ((((n + d_d - d_b : ℕ) : ℝ) - (ℓ : ℝ) - (D_star : ℝ) / 2 + 1 / 2)) := by
          rw [← Real.rpow_natCast q ℓ, ← Real.rpow_add hqpos]; congr 1; ring
        have hrew : q ^ ℓ * (((r_d_cut : ℝ) + 1) * q ^ (shiftCap n + 1) * q ^ (shiftCap n) *
              (q ^ (n + r_d_cut / 2 - 2 * ℓ) +
               ((d_d : ℝ) + 1) * q ^ (n + D_star + r_d_cut / 2 - d_b - 2 * ℓ) +
               ((D_star : ℝ) + 1) * (betaTwo (max 2 ((d_d : ℝ) / (D_star : ℝ)))) ^ D_star *
                 q ^ ((((n + d_d - d_b : ℕ) : ℝ) - 2 * (ℓ : ℝ) - (D_star : ℝ) / 2 + 1 / 2)))) =
            ((r_d_cut : ℝ) + 1) * q ^ (shiftCap n + 1) * q ^ (shiftCap n) *
              (q ^ ℓ * q ^ (n + r_d_cut / 2 - 2 * ℓ) +
               ((d_d : ℝ) + 1) * (q ^ ℓ * q ^ (n + D_star + r_d_cut / 2 - d_b - 2 * ℓ)) +
               ((D_star : ℝ) + 1) * (betaTwo (max 2 ((d_d : ℝ) / (D_star : ℝ)))) ^ D_star *
                 (q ^ ℓ * q ^ ((((n + d_d - d_b : ℕ) : ℝ) - 2 * (ℓ : ℝ) - (D_star : ℝ) / 2 + 1 / 2)))) := by
          ring
        rw [hrew, hp1, hp2, hp3]

end BoundVIIMax2

end ChowlaAndTwinPrimeOverFqT
end
