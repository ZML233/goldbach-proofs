import Mathlib

namespace DswStepEulerRatioAux
open Filter Topology
open scoped Classical

private lemma card_monic_irr_natDegree_le {K : Type} [Field K] [Fintype K]
    (s : Finset {P : Polynomial K // P.Monic ∧ Irreducible P}) (d : ℕ) :
    (s.filter (fun P => P.val.natDegree = d)).card ≤ (Fintype.card K) ^ d := by
  let g : {P : Polynomial K // P.Monic ∧ Irreducible P} → (Fin d → K) :=
    fun P i => P.val.coeff i.val
  have hle : (s.filter (fun P => P.val.natDegree = d)).card ≤
      (Finset.univ : Finset (Fin d → K)).card := by
    refine Finset.card_le_card_of_injOn g (fun _ _ => Finset.mem_univ _) ?_
    intro P hP Q hQ hPQ
    have hdP : P.val.natDegree = d := (Finset.mem_filter.mp hP).2
    have hdQ : Q.val.natDegree = d := (Finset.mem_filter.mp hQ).2
    apply Subtype.ext
    ext n
    by_cases hlt : n < d
    · exact congrFun hPQ ⟨n, hlt⟩
    · by_cases heq : n = d
      · subst heq
        have h1 : P.val.coeff P.val.natDegree = 1 := P.2.1.coeff_natDegree
        have h2 : Q.val.coeff Q.val.natDegree = 1 := Q.2.1.coeff_natDegree
        rw [hdP] at h1; rw [hdQ] at h2
        rw [h1, h2]
      · have hgt : d < n := lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm heq)
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hdP ▸ hgt),
          Polynomial.coeff_eq_zero_of_natDegree_lt (hdQ ▸ hgt)]
  simpa only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] using hle

private lemma summable_inv_norm_sq {K : Type} [Field K] [Fintype K]
    (hq : 3 ≤ Fintype.card K) :
    Summable (fun P : {P : Polynomial K // P.Monic ∧ Irreducible P} =>
      ((Fintype.card K : ℝ) ^ P.val.natDegree)⁻¹ ^ 2) := by
  set q := Fintype.card K
  have hq0 : (0 : ℝ) < (q : ℝ) := by positivity
  have hq1 : (q : ℝ)⁻¹ < 1 := by
    rw [inv_lt_one_iff₀]; right; exact_mod_cast (by omega : 1 < q)
  have hgeom : Summable (fun d : ℕ => ((q : ℝ)⁻¹) ^ d) :=
    summable_geometric_of_lt_one (by positivity) hq1
  refine summable_of_sum_le (fun _ => by positivity) (c := ∑' d : ℕ, ((q : ℝ)⁻¹) ^ d) ?_
  intro s
  let N := s.sup (fun P => P.val.natDegree) + 1
  have hmaps : ∀ P ∈ s, P.val.natDegree ∈ Finset.range N := fun P hP =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := fun P => P.val.natDegree) hP))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  calc
    (∑ d ∈ Finset.range N,
        ∑ P ∈ s.filter (fun P => P.val.natDegree = d),
          ((q : ℝ) ^ P.val.natDegree)⁻¹ ^ 2)
      ≤ ∑ d ∈ Finset.range N, ((q : ℝ)⁻¹) ^ d := by
        refine Finset.sum_le_sum fun d _ => ?_
        have hcongr :
            (∑ P ∈ s.filter (fun P => P.val.natDegree = d),
              ((q : ℝ) ^ P.val.natDegree)⁻¹ ^ 2) =
            ((s.filter (fun P => P.val.natDegree = d)).card : ℝ) * (((q : ℝ) ^ d)⁻¹ ^ 2) := by
          rw [Finset.sum_congr rfl fun P hP => by rw [(Finset.mem_filter.mp hP).2]]
          rw [Finset.sum_const, nsmul_eq_mul]
        rw [hcongr]
        have hc : ((s.filter (fun P => P.val.natDegree = d)).card : ℝ) ≤ (q : ℝ) ^ d := by
          exact_mod_cast card_monic_irr_natDegree_le s d
        calc
          ((s.filter (fun P => P.val.natDegree = d)).card : ℝ) * (((q : ℝ) ^ d)⁻¹ ^ 2)
            ≤ (q : ℝ) ^ d * (((q : ℝ) ^ d)⁻¹ ^ 2) :=
              mul_le_mul_of_nonneg_right hc (by positivity)
          _ = ((q : ℝ)⁻¹) ^ d := by
              rw [sq, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, inv_pow]
    _ ≤ ∑' d : ℕ, ((q : ℝ)⁻¹) ^ d :=
        hgeom.sum_le_tsum (Finset.range N) (fun _ _ => by positivity)

private lemma natDegree_pos_of_monic_irr {K : Type} [Field K]
    (P : Polynomial K) (hm : P.Monic) (hi : Irreducible P) : 1 ≤ P.natDegree := by
  by_contra h
  have hd : P.natDegree = 0 := by omega
  have hC := Polynomial.eq_C_of_natDegree_eq_zero hd
  have h1 : P.coeff 0 = 1 := by
    have := hm.coeff_natDegree
    rwa [hd] at this
  rw [h1, map_one] at hC
  exact hi.not_isUnit (hC ▸ isUnit_one)

private lemma neg_log_one_sub_le {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2) :
    0 ≤ -Real.log (1 - u) ∧ -Real.log (1 - u) ≤ 2 * u := by
  have hpos : 0 < 1 - u := by linarith
  refine ⟨?_, ?_⟩
  · have h := Real.log_le_sub_one_of_pos hpos
    linarith
  · have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at h
    have heq : (1 - u)⁻¹ - 1 = u / (1 - u) := by
      field_simp
      ring
    rw [heq] at h
    have h2 : u / (1 - u) ≤ 2 * u := by
      rw [div_le_iff₀ hpos]
      nlinarith
    linarith

end DswStepEulerRatioAux

theorem Conjectures.Goldbach.DswStepEulerRatio : (by
  classical
  exact ∀ (K : Type) [Field K] [Fintype K],
    let q := Fintype.card K
    let I := {P : Polynomial K // P.Monic ∧ Irreducible P}
    let f := fun (h : Polynomial K) (P : I) =>
      let x : ℝ := (q : ℝ)^P.val.natDegree
      if P.val ∣ h then (1 - 1 / x)⁻¹ else 1 - 1 / (x - 1)^2
    Odd q → 0 < (∏' P : I, f 1 P) ∧
      ∀ h : Polynomial K, h ≠ 0 →
      (∏' P : I, f h P) = (∏' P : I, f 1 P) *
        ∏ P ∈ (UniqueFactorizationMonoid.normalizedFactors h).toFinset,
          (((q : ℝ)^P.natDegree - 1) / ((q : ℝ)^P.natDegree - 2))) := by
  classical
  intro K _ _ q I f hodd
  have hq3 : 3 ≤ q := by
    have hq1 : 1 < q := Fintype.one_lt_card
    obtain ⟨m, hm⟩ := hodd
    omega
  have hx3 (P : I) : (3 : ℝ) ≤ (q : ℝ) ^ P.val.natDegree := by
    have hd := DswStepEulerRatioAux.natDegree_pos_of_monic_irr P.val P.2.1 P.2.2
    have hq3r : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
    calc
      (3 : ℝ) ≤ (q : ℝ) := hq3r
      _ = (q : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (q : ℝ) ^ P.val.natDegree := pow_le_pow_right₀ (by linarith) hd
  have hf1_eq (P : I) : f 1 P = 1 - 1 / ((q : ℝ) ^ P.val.natDegree - 1) ^ 2 := by
    have hnd : ¬ P.val ∣ 1 := fun hd => P.2.2.not_isUnit (isUnit_of_dvd_one hd)
    change (if P.val ∣ 1 then _ else 1 - 1 / ((q : ℝ) ^ P.val.natDegree - 1) ^ 2) = _
    rw [if_neg hnd]
  have hu_bound (P : I) :
      0 ≤ 1 / ((q : ℝ) ^ P.val.natDegree - 1) ^ 2 ∧
      1 / ((q : ℝ) ^ P.val.natDegree - 1) ^ 2 ≤ 1 / 2 ∧
      1 / ((q : ℝ) ^ P.val.natDegree - 1) ^ 2 ≤ 4 * ((q : ℝ) ^ P.val.natDegree)⁻¹ ^ 2 := by
    set x : ℝ := (q : ℝ) ^ P.val.natDegree
    have hx := hx3 P
    have hxm1 : (2 : ℝ) ≤ x - 1 := by linarith
    refine ⟨by positivity, ?_, ?_⟩
    · rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
      nlinarith
    · have hhalf : x / 2 ≤ x - 1 := by linarith
      have hsq : (x / 2) ^ 2 ≤ (x - 1) ^ 2 := pow_le_pow_left₀ (by linarith) hhalf 2
      have h1 : 1 / (x - 1) ^ 2 ≤ 1 / (x / 2) ^ 2 :=
        one_div_le_one_div_of_le (by positivity) hsq
      have heq : 1 / (x / 2) ^ 2 = 4 * x⁻¹ ^ 2 := by
        have hx0 : x ≠ 0 := by linarith
        field_simp
        ring
      linarith
  have hf1_pos (P : I) : 0 < f 1 P := by
    rw [hf1_eq]
    linarith [(hu_bound P).2.1]
  have hsum_neglog : Summable (fun P : I => -Real.log (f 1 P)) := by
    have hdom := (DswStepEulerRatioAux.summable_inv_norm_sq hq3).mul_left (8 : ℝ)
    refine Summable.of_nonneg_of_le ?_ ?_ hdom
    · intro P
      rw [hf1_eq]
      exact (DswStepEulerRatioAux.neg_log_one_sub_le (hu_bound P).1 (hu_bound P).2.1).1
    · intro P
      rw [hf1_eq]
      have h1 := (DswStepEulerRatioAux.neg_log_one_sub_le (hu_bound P).1 (hu_bound P).2.1).2
      have h2 := (hu_bound P).2.2
      linarith
  have hsum_log : Summable (fun P : I => Real.log (f 1 P)) := by
    simpa only [neg_neg] using hsum_neglog.neg
  set L : ℝ := ∑' P : I, Real.log (f 1 P)
  have hprod_1 : HasProd (f 1) (Real.exp L) := by
    have hexp := (Real.continuous_exp.tendsto L).comp hsum_log.hasSum
    refine hexp.congr fun s => ?_
    change Real.exp (∑ P ∈ s, Real.log (f 1 P)) = ∏ P ∈ s, f 1 P
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl fun P _ => Real.exp_log (hf1_pos P)
  refine ⟨by rw [hprod_1.tprod_eq]; exact Real.exp_pos L, ?_⟩
  intro h hh
  have hmem (Q : Polynomial K) :
      Q ∈ (UniqueFactorizationMonoid.normalizedFactors h).toFinset ↔
        Irreducible Q ∧ Q.Monic ∧ Q ∣ h :=
    Multiset.mem_toFinset.trans (Polynomial.mem_normalizedFactors_iff hh)
  let S : Finset I :=
    (UniqueFactorizationMonoid.normalizedFactors h).toFinset.attach.image
      (fun Q => ⟨Q.1, ((hmem Q.1).mp Q.2).2.1, ((hmem Q.1).mp Q.2).1⟩)
  have hmemS (P : I) : P ∈ S ↔ P.val ∣ h := by
    constructor
    · intro hP
      obtain ⟨Q, _, rfl⟩ := Finset.mem_image.mp hP
      exact ((hmem Q.1).mp Q.2).2.2
    · intro hd
      have hQ : P.val ∈ (UniqueFactorizationMonoid.normalizedFactors h).toFinset :=
        (hmem P.val).mpr ⟨P.2.2, P.2.1, hd⟩
      exact Finset.mem_image.mpr ⟨⟨P.val, hQ⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩
  let r : I → ℝ := fun P =>
    if P ∈ S then ((q : ℝ) ^ P.val.natDegree - 1) / ((q : ℝ) ^ P.val.natDegree - 2) else 1
  have hratio (P : I) : f h P = f 1 P * r P := by
    by_cases hP : P ∈ S
    · have hd : P.val ∣ h := (hmemS P).mp hP
      rw [hf1_eq]
      change (if P.val ∣ h then (1 - 1 / (q : ℝ) ^ P.val.natDegree)⁻¹ else _) =
        (1 - 1 / ((q : ℝ) ^ P.val.natDegree - 1) ^ 2) * r P
      rw [if_pos hd]
      dsimp only [r]
      rw [if_pos hP]
      have hx := hx3 P
      have hx0 : (q : ℝ) ^ P.val.natDegree ≠ 0 := by linarith
      have hxm1 : (q : ℝ) ^ P.val.natDegree - 1 ≠ 0 := by linarith
      have hxm2 : (q : ℝ) ^ P.val.natDegree - 2 ≠ 0 := by linarith
      field_simp
      ring
    · have hnd : ¬ P.val ∣ h := mt (hmemS P).mpr hP
      have hnd1 : ¬ P.val ∣ 1 := fun hd => P.2.2.not_isUnit (isUnit_of_dvd_one hd)
      dsimp only [r]
      rw [if_neg hP, mul_one]
      change (if P.val ∣ h then _ else _) = (if P.val ∣ 1 then _ else _)
      rw [if_neg hnd, if_neg hnd1]
  have hprodS :
      (∏ P ∈ S, r P) =
        ∏ P ∈ (UniqueFactorizationMonoid.normalizedFactors h).toFinset,
          (((q : ℝ) ^ P.natDegree - 1) / ((q : ℝ) ^ P.natDegree - 2)) := by
    refine Finset.prod_bij (fun (P : I) _ => P.val) ?_ ?_ ?_ ?_
    · intro P hP
      exact (hmem P.val).mpr ⟨P.2.2, P.2.1, (hmemS P).mp hP⟩
    · intro a _ b _ hab
      exact Subtype.ext hab
    · intro Q hQ
      refine ⟨⟨Q, ((hmem Q).mp hQ).2.1, ((hmem Q).mp hQ).1⟩, ?_, rfl⟩
      exact (hmemS _).mpr ((hmem Q).mp hQ).2.2
    · intro P hP
      dsimp only [r]
      rw [if_pos hP]
  have hev : ∀ᶠ t : Finset I in Filter.atTop,
      (∏ P ∈ t, f h P) = (∏ P ∈ t, f 1 P) * ∏ P ∈ S, r P := by
    filter_upwards [Filter.eventually_ge_atTop S] with t hSt
    rw [Finset.prod_congr rfl fun P _ => hratio P, Finset.prod_mul_distrib]
    congr 1
    exact (Finset.prod_subset hSt fun P _ hPS => by dsimp only [r]; rw [if_neg hPS]).symm
  have hprod_h : HasProd (f h) (Real.exp L * ∏ P ∈ S, r P) :=
    (hprod_1.mul_const (∏ P ∈ S, r P)).congr' (hev.mono fun _ e => e.symm)
  rw [hprod_h.tprod_eq, hprod_1.tprod_eq, hprodS]
