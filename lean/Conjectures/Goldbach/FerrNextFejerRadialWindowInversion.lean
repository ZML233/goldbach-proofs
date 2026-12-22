import Mathlib

namespace FerrNextFejerRadialWindowInversionProof

noncomputable def fejerE (t : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)

lemma fejerE_zero : fejerE 0 = 1 := by
  simp [fejerE]

lemma fejerE_add_arg (s t : ℝ) : fejerE (s + t) = fejerE s * fejerE t := by
  unfold fejerE
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma fejerE_nat_mul (x : ℝ) (k : ℕ) : fejerE (x * (k : ℝ)) = (fejerE x) ^ k := by
  induction k with
  | zero =>
    simp [fejerE_zero]
  | succ k ih =>
    have harg : x * ((k + 1 : ℕ) : ℝ) = x * (k : ℝ) + x := by
      push_cast
      ring
    rw [harg, fejerE_add_arg, ih, pow_succ]

lemma fejerE_conj (t : ℝ) : starRingEnd ℂ (fejerE t) = fejerE (-t) := by
  unfold fejerE
  rw [← Complex.exp_conj]
  congr 1
  have h1 : (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) =
      ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := rfl
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

lemma fejerE_int (r : ℤ) : fejerE (r : ℝ) = 1 := by
  unfold fejerE
  have harg : (((2 * Real.pi * (r : ℝ) : ℝ) : ℂ) * Complex.I) =
      (r : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [harg]
  exact Complex.exp_int_mul_two_pi_mul_I r

lemma fejerE_div_ne_one {m : ℕ} (hm : 0 < m) {r : ℤ} (hndvd : ¬ (m : ℤ) ∣ r) :
    fejerE ((r : ℝ) / (m : ℝ)) ≠ 1 := by
  intro heq
  unfold fejerE at heq
  rw [Complex.exp_eq_one_iff] at heq
  rcases heq with ⟨q, hq⟩
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
    exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hmul : (((r : ℝ) / (m : ℝ) : ℝ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
      (q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    calc
      (((r : ℝ) / (m : ℝ) : ℝ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)
          = (((2 * Real.pi * ((r : ℝ) / (m : ℝ)) : ℝ) : ℂ) * Complex.I) := by
            push_cast
            ring
      _ = (q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hq
  have hc : (((r : ℝ) / (m : ℝ) : ℝ) : ℂ) = ((q : ℝ) : ℂ) := by
    simpa using mul_right_cancel₀ h2piI hmul
  have hr_real : (r : ℝ) / (m : ℝ) = (q : ℝ) := Complex.ofReal_inj.mp hc
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  have hrm : (r : ℝ) = (m : ℝ) * (q : ℝ) := by
    rw [div_eq_iff hm_ne] at hr_real
    linarith
  have hrm_int : (r : ℝ) = (((m : ℤ) * q : ℤ) : ℝ) := by
    simpa [Int.cast_mul] using hrm
  have hdvd : (m : ℤ) ∣ r := ⟨q, Int.cast_inj.mp hrm_int⟩
  exact hndvd hdvd

lemma sum_fejerE_mod (m : ℕ) (hm : 0 < m) (r : ℤ) :
    (∑ k ∈ Finset.range m, fejerE ((r : ℝ) * (k : ℝ) / (m : ℝ))) =
      if (m : ℤ) ∣ r then (m : ℂ) else 0 := by
  have hrewrite : ∀ k : ℕ,
      fejerE ((r : ℝ) * (k : ℝ) / (m : ℝ)) = (fejerE ((r : ℝ) / (m : ℝ))) ^ k := by
    intro k
    have harg : (r : ℝ) * (k : ℝ) / (m : ℝ) = ((r : ℝ) / (m : ℝ)) * (k : ℝ) := by ring
    rw [harg, fejerE_nat_mul]
  simp_rw [hrewrite]
  split_ifs with hdvd
  · rcases hdvd with ⟨q, rfl⟩
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
    have hquo : (((m : ℤ) * q : ℤ) : ℝ) / (m : ℝ) = (q : ℝ) := by
      push_cast
      exact mul_div_cancel_left₀ (q : ℝ) hm_ne
    rw [hquo, fejerE_int]
    simp
  · set z : ℂ := fejerE ((r : ℝ) / (m : ℝ))
    have hz : z ≠ 1 := fejerE_div_ne_one hm hdvd
    rw [geom_sum_eq hz m]
    have hzm : z ^ m = 1 := by
      dsimp [z]
      rw [← fejerE_nat_mul]
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
      have harg : ((r : ℝ) / (m : ℝ)) * (m : ℝ) = (r : ℝ) := div_mul_cancel₀ (r : ℝ) hm_ne
      rw [harg]
      exact fejerE_int r
    rw [hzm, sub_self, zero_div]

lemma dvd_iff_eq_zero_of_lt {m : ℕ} {r : ℤ} (h1 : -(m : ℤ) < r) (h2 : r < (m : ℤ)) :
    (m : ℤ) ∣ r ↔ r = 0 := by
  constructor
  · rintro ⟨q, rfl⟩
    have hq1 : -1 < q := by
      by_contra hle
      have hle' : q ≤ -1 := not_lt.mp hle
      have hm_pos : (0 : ℤ) < (m : ℤ) := by omega
      have hmul : (m : ℤ) * q ≤ (m : ℤ) * (-1) := mul_le_mul_of_nonneg_left hle' (le_of_lt hm_pos)
      omega
    have hq2 : q < 1 := by
      by_contra hge
      have hge' : 1 ≤ q := not_lt.mp hge
      have hm_pos : (0 : ℤ) < (m : ℤ) := by omega
      have hmul : (m : ℤ) * 1 ≤ (m : ℤ) * q := mul_le_mul_of_nonneg_left hge' (le_of_lt hm_pos)
      omega
    have hq0 : q = 0 := by omega
    simp [hq0]
  · rintro rfl
    exact dvd_zero (m : ℤ)

lemma card_pairs_diff_eq (L : ℕ) (s : ℤ) :
    (((Finset.range L) ×ˢ (Finset.range L)).filter
      (fun jj : ℕ × ℕ => (jj.2 : ℤ) - (jj.1 : ℤ) = s)).card =
      if s.natAbs < L then L - s.natAbs else 0 := by
  set d := s.natAbs
  by_cases hd : d < L
  · simp only [hd, ↓reduceIte]
    by_cases hs : 0 ≤ s
    · have hs_eq : s = (d : ℤ) := (Int.natAbs_of_nonneg hs).symm
      let f : ℕ → ℕ × ℕ := fun j => (j, j + d)
      have hbij : Finset.image f (Finset.range (L - d)) =
          ((Finset.range L) ×ˢ (Finset.range L)).filter
            (fun jj : ℕ × ℕ => (jj.2 : ℤ) - (jj.1 : ℤ) = s) := by
        ext ⟨j₁, j₂⟩
        simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter, Finset.mem_product,
          Prod.mk.injEq, f]
        constructor
        · rintro ⟨j, hj, rfl, rfl⟩
          omega
        · rintro ⟨⟨hj₁, hj₂⟩, hdiff⟩
          refine ⟨j₁, ?_, rfl, ?_⟩ <;> omega
      rw [← hbij, Finset.card_image_of_injective]
      · exact Finset.card_range (L - d)
      · intro a b hab
        exact (Prod.mk.inj hab).1
    · have hs_neg : s = -(d : ℤ) := by
        have h := Int.ofNat_natAbs_of_nonpos (le_of_not_ge hs)
        omega
      let f : ℕ → ℕ × ℕ := fun j => (j + d, j)
      have hbij : Finset.image f (Finset.range (L - d)) =
          ((Finset.range L) ×ˢ (Finset.range L)).filter
            (fun jj : ℕ × ℕ => (jj.2 : ℤ) - (jj.1 : ℤ) = s) := by
        ext ⟨j₁, j₂⟩
        simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter, Finset.mem_product,
          Prod.mk.injEq, f]
        constructor
        · rintro ⟨j, hj, rfl, rfl⟩
          omega
        · rintro ⟨⟨hj₁, hj₂⟩, hdiff⟩
          refine ⟨j₂, ?_, ?_, rfl⟩ <;> omega
      rw [← hbij, Finset.card_image_of_injective]
      · exact Finset.card_range (L - d)
      · intro a b hab
        exact (Prod.mk.inj hab).2
  · simp only [hd, ↓reduceIte]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro ⟨j₁, j₂⟩ hmem hdiff
    simp only [Finset.mem_product, Finset.mem_range] at hmem
    omega

lemma norm_sq_as_complex (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma fejer_average_eq_triangle_sum (n : ℕ) (hn : 4 ≤ n) (h : ℕ) (hh : 2 * h ≤ n) :
    let m := 4 * n + 1
    let J := Finset.range m
    let P := (Finset.range n).filter Nat.Prime
    let w := fun p : ℕ => Real.log (p : ℝ)
    let Z := fun k : ℕ => ∑ p ∈ P, (w p : ℂ) * fejerE ((2 * (p : ℝ) - (n : ℝ)) * (k : ℝ) / (m : ℝ))
    let D := fun k : ℕ => ((Z k) ^ 2).re
    let K := fun k : ℕ => ‖∑ j ∈ Finset.range (2 * h), fejerE ((j : ℝ) * (k : ℝ) / (m : ℝ))‖ ^ 2
    let R := fun d : ℕ => ∑ p ∈ P, ∑ q ∈ P,
      if |(p : ℝ) + (q : ℝ) - (n : ℝ)| = (d : ℝ) then w p * w q else 0
    (∑ k ∈ J, K k * D k) / (2 * (m : ℝ)) =
      ∑ d ∈ Finset.range h, ((h : ℝ) - (d : ℝ)) * R d := by
  intro m J P w Z D K R
  have hm_pos : 0 < m := by dsimp [m]; omega
  have hm_real_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm_pos)
  have hK_complex : ∀ k : ℕ, ((K k : ℝ) : ℂ) =
      ∑ jj ∈ (Finset.range (2 * h)) ×ˢ (Finset.range (2 * h)),
        fejerE ((((jj.1 : ℤ) - (jj.2 : ℤ) : ℤ) : ℝ) * (k : ℝ) / (m : ℝ)) := by
    intro k
    dsimp [K]
    rw [norm_sq_as_complex]
    rw [map_sum]
    simp_rw [fejerE_conj]
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl ?_
    intro ⟨j₁, j₂⟩ _
    rw [← fejerE_add_arg]
    congr 1
    push_cast
    ring
  have hZ_sq : ∀ k : ℕ, (Z k) ^ 2 =
      ∑ p ∈ P, ∑ q ∈ P, ((w p * w q : ℝ) : ℂ) *
        fejerE (((2 * ((p : ℤ) + (q : ℤ) - (n : ℤ)) : ℤ) : ℝ) * (k : ℝ) / (m : ℝ)) := by
    intro k
    dsimp [Z]
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl ?_
    intro p _
    refine Finset.sum_congr rfl ?_
    intro q _
    have hmul : ((w p : ℂ) * fejerE ((2 * (p : ℝ) - (n : ℝ)) * (k : ℝ) / (m : ℝ))) *
        ((w q : ℂ) * fejerE ((2 * (q : ℝ) - (n : ℝ)) * (k : ℝ) / (m : ℝ))) =
        ((w p * w q : ℝ) : ℂ) *
          (fejerE ((2 * (p : ℝ) - (n : ℝ)) * (k : ℝ) / (m : ℝ)) *
            fejerE ((2 * (q : ℝ) - (n : ℝ)) * (k : ℝ) / (m : ℝ))) := by
      push_cast
      ring
    rw [hmul, ← fejerE_add_arg]
    congr 2
    push_cast
    ring
  have hsum_re : (∑ k ∈ J, K k * D k) =
      (∑ k ∈ J, ((K k : ℝ) : ℂ) * (Z k) ^ 2).re := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl ?_
    intro k _
    dsimp [D]
    exact (Complex.re_ofReal_mul (K k) ((Z k) ^ 2)).symm
  have hinner : (∑ k ∈ J, ((K k : ℝ) : ℂ) * (Z k) ^ 2) =
      ∑ p ∈ P, ∑ q ∈ P, ((w p * w q : ℝ) : ℂ) *
        ((if ((p : ℤ) + (q : ℤ) - (n : ℤ)).natAbs < h then
            2 * (h - ((p : ℤ) + (q : ℤ) - (n : ℤ)).natAbs) else 0 : ℕ) : ℂ) * (m : ℂ) := by
    have hstep1 : ∀ k ∈ J, ((K k : ℝ) : ℂ) * (Z k) ^ 2 =
        ∑ p ∈ P, ∑ q ∈ P, ((w p * w q : ℝ) : ℂ) *
          ∑ jj ∈ (Finset.range (2 * h)) ×ˢ (Finset.range (2 * h)),
            fejerE (((2 * ((p : ℤ) + (q : ℤ) - (n : ℤ)) + (jj.1 : ℤ) - (jj.2 : ℤ) : ℤ) : ℝ) *
              (k : ℝ) / (m : ℝ)) := by
      intro k _
      rw [hK_complex k, hZ_sq k, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro p _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro q _
      rw [← mul_assoc, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro ⟨j₁, j₂⟩ _
      have hcomm : fejerE ((((j₁ : ℤ) - (j₂ : ℤ) : ℤ) : ℝ) * (k : ℝ) / (m : ℝ)) *
          ((w p * w q : ℝ) : ℂ) *
          fejerE (((2 * ((p : ℤ) + (q : ℤ) - (n : ℤ)) : ℤ) : ℝ) * (k : ℝ) / (m : ℝ)) =
          ((w p * w q : ℝ) : ℂ) *
            (fejerE ((((j₁ : ℤ) - (j₂ : ℤ) : ℤ) : ℝ) * (k : ℝ) / (m : ℝ)) *
              fejerE (((2 * ((p : ℤ) + (q : ℤ) - (n : ℤ)) : ℤ) : ℝ) * (k : ℝ) / (m : ℝ))) := by
        ring
      rw [hcomm, ← fejerE_add_arg]
      congr 2
      push_cast
      ring
    rw [Finset.sum_congr rfl hstep1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro p hp
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro q hq
    rw [← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hp_lt : p < n := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
    have hq_lt : q < n := Finset.mem_range.mp (Finset.mem_filter.mp hq).1
    set s : ℤ := (p : ℤ) + (q : ℤ) - (n : ℤ)
    have hjjsum : (∑ jj ∈ (Finset.range (2 * h)) ×ˢ (Finset.range (2 * h)),
        ∑ k ∈ J, fejerE (((2 * s + (jj.1 : ℤ) - (jj.2 : ℤ) : ℤ) : ℝ) * (k : ℝ) / (m : ℝ))) =
        (((Finset.range (2 * h)) ×ˢ (Finset.range (2 * h))).filter
          (fun jj : ℕ × ℕ => (jj.2 : ℤ) - (jj.1 : ℤ) = 2 * s)).card * (m : ℂ) := by
      have hterm : ∀ jj ∈ (Finset.range (2 * h)) ×ˢ (Finset.range (2 * h)),
          (∑ k ∈ J, fejerE (((2 * s + (jj.1 : ℤ) - (jj.2 : ℤ) : ℤ) : ℝ) * (k : ℝ) / (m : ℝ))) =
            if (jj.2 : ℤ) - (jj.1 : ℤ) = 2 * s then (m : ℂ) else 0 := by
        intro ⟨j₁, j₂⟩ hjj
        simp only [Finset.mem_product, Finset.mem_range] at hjj
        dsimp [J]
        rw [sum_fejerE_mod m hm_pos (2 * s + (j₁ : ℤ) - (j₂ : ℤ))]
        have hlt1 : -(m : ℤ) < 2 * s + (j₁ : ℤ) - (j₂ : ℤ) := by
          dsimp [m, s]; omega
        have hlt2 : 2 * s + (j₁ : ℤ) - (j₂ : ℤ) < (m : ℤ) := by
          dsimp [m, s]; omega
        have hdvd_eq : ((m : ℤ) ∣ 2 * s + (j₁ : ℤ) - (j₂ : ℤ)) ↔
            ((j₂ : ℤ) - (j₁ : ℤ) = 2 * s) := by
          rw [dvd_iff_eq_zero_of_lt hlt1 hlt2]
          omega
        by_cases hcond : (j₂ : ℤ) - (j₁ : ℤ) = 2 * s
        · have hdvd' : (m : ℤ) ∣ 2 * s + (j₁ : ℤ) - (j₂ : ℤ) := hdvd_eq.mpr hcond
          simp [hcond, hdvd']
        · have hndvd' : ¬ (m : ℤ) ∣ 2 * s + (j₁ : ℤ) - (j₂ : ℤ) := mt hdvd_eq.mp hcond
          simp [hcond, hndvd']
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hjjsum, card_pairs_diff_eq (2 * h) (2 * s)]
    have hnatAbs : (2 * s).natAbs = 2 * s.natAbs := by
      rw [Int.natAbs_mul]
      rfl
    rw [hnatAbs]
    have hcond : (2 * s.natAbs < 2 * h) ↔ (s.natAbs < h) := by omega
    have hsub : 2 * h - 2 * s.natAbs = 2 * (h - s.natAbs) := by omega
    by_cases hlt : s.natAbs < h
    · have hlt2 : 2 * s.natAbs < 2 * h := hcond.mpr hlt
      simp only [hlt2, hlt, ↓reduceIte, hsub]
      ring
    · have hlt2 : ¬ 2 * s.natAbs < 2 * h := mt hcond.mp hlt
      simp only [hlt2, hlt, ↓reduceIte]
      ring
  rw [hsum_re, hinner]
  have hre_eval : (∑ p ∈ P, ∑ q ∈ P, ((w p * w q : ℝ) : ℂ) *
      ((if ((p : ℤ) + (q : ℤ) - (n : ℤ)).natAbs < h then
          2 * (h - ((p : ℤ) + (q : ℤ) - (n : ℤ)).natAbs) else 0 : ℕ) : ℂ) * (m : ℂ)).re /
        (2 * (m : ℝ)) =
      ∑ p ∈ P, ∑ q ∈ P,
        (if ((p : ℤ) + (q : ℤ) - (n : ℤ)).natAbs < h then
          ((h : ℝ) - (((p : ℤ) + (q : ℤ) - (n : ℤ)).natAbs : ℝ)) * (w p * w q) else 0) := by
    have hcast : (∑ p ∈ P, ∑ q ∈ P, ((w p * w q : ℝ) : ℂ) *
        ((if ((p : ℤ) + (q : ℤ) - (n : ℤ)).natAbs < h then
            2 * (h - ((p : ℤ) + (q : ℤ) - (n : ℤ)).natAbs) else 0 : ℕ) : ℂ) * (m : ℂ)) =
        (((∑ p ∈ P, ∑ q ∈ P, (w p * w q) *
          ((if ((p : ℤ) + (q : ℤ) - (n : ℤ)).natAbs < h then
              2 * (h - ((p : ℤ) + (q : ℤ) - (n : ℤ)).natAbs) else 0 : ℕ) : ℝ) * (m : ℝ)) : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl ?_
      intro p _
      refine Finset.sum_congr rfl ?_
      intro q _
      split_ifs <;> push_cast <;> ring
    rw [hcast, Complex.ofReal_re, Finset.sum_div]
    refine Finset.sum_congr rfl ?_
    intro p _
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl ?_
    intro q _
    set d := ((p : ℤ) + (q : ℤ) - (n : ℤ)).natAbs
    by_cases hlt : d < h
    · simp only [hlt, ↓reduceIte]
      have hcast_sub : ((2 * (h - d) : ℕ) : ℝ) = 2 * ((h : ℝ) - (d : ℝ)) := by
        rw [Nat.cast_mul, Nat.cast_two, Nat.cast_sub (le_of_lt hlt)]
      rw [hcast_sub]
      field_simp [hm_real_ne]
    · simp only [hlt, ↓reduceIte]
      simp
  rw [hre_eval]
  symm
  dsimp [R]
  have hrhs : (∑ d ∈ Finset.range h, ((h : ℝ) - (d : ℝ)) *
      ∑ p ∈ P, ∑ q ∈ P, if |(p : ℝ) + (q : ℝ) - (n : ℝ)| = (d : ℝ) then w p * w q else 0) =
      ∑ p ∈ P, ∑ q ∈ P, ∑ d ∈ Finset.range h,
        if |(p : ℝ) + (q : ℝ) - (n : ℝ)| = (d : ℝ) then ((h : ℝ) - (d : ℝ)) * (w p * w q) else 0 := by
    have h1 : ∀ d ∈ Finset.range h,
        ((h : ℝ) - (d : ℝ)) *
          (∑ p ∈ P, ∑ q ∈ P, if |(p : ℝ) + (q : ℝ) - (n : ℝ)| = (d : ℝ) then w p * w q else 0) =
        ∑ p ∈ P, ∑ q ∈ P,
          if |(p : ℝ) + (q : ℝ) - (n : ℝ)| = (d : ℝ) then ((h : ℝ) - (d : ℝ)) * (w p * w q) else 0 := by
      intro d _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro p _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro q _
      split_ifs <;> ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro p _
    rw [Finset.sum_comm]
  rw [hrhs]
  refine Finset.sum_congr rfl ?_
  intro p _
  refine Finset.sum_congr rfl ?_
  intro q _
  set s : ℤ := (p : ℤ) + (q : ℤ) - (n : ℤ)
  have habs_eq : |(p : ℝ) + (q : ℝ) - (n : ℝ)| = ((s.natAbs : ℕ) : ℝ) := by
    have hs_cast : (p : ℝ) + (q : ℝ) - (n : ℝ) = (s : ℝ) := by
      dsimp [s]; push_cast; ring
    rw [hs_cast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  simp_rw [habs_eq, Nat.cast_inj]
  by_cases hlt : s.natAbs < h
  · rw [Finset.sum_ite_eq (Finset.range h) s.natAbs]
    simp [Finset.mem_range, hlt]
  · rw [Finset.sum_ite_eq (Finset.range h) s.natAbs]
    simp [Finset.mem_range, hlt]

lemma second_diff_telescope (b : ℕ → ℝ) (d H : ℕ) (hd : d + 1 ≤ H) :
    (∑ h ∈ Finset.Icc 1 H,
      (b (h - 1) - 2 * b h + b (h + 1)) * (if d < h then ((h : ℝ) - (d : ℝ)) else 0)) =
      b d - (((H : ℝ) + 1 - (d : ℝ)) * b H) + (((H : ℝ) - (d : ℝ)) * b (H + 1)) := by
  induction H, hd using Nat.le_induction with
  | base =>
    have hsplit : Finset.Icc 1 (d + 1) = insert (d + 1) (Finset.Icc 1 d) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : d + 1 ∉ Finset.Icc 1 d := by
      simp only [Finset.mem_Icc]
      omega
    rw [hsplit, Finset.sum_insert hnotmem]
    have hzero : (∑ h ∈ Finset.Icc 1 d,
        (b (h - 1) - 2 * b h + b (h + 1)) * (if d < h then ((h : ℝ) - (d : ℝ)) else 0)) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro h hh
      simp only [Finset.mem_Icc] at hh
      have hnot : ¬ d < h := by omega
      simp [hnot]
    rw [hzero]
    have hlt : d < d + 1 := by omega
    simp only [hlt, ↓reduceIte]
    have hsub : d + 1 - 1 = d := by omega
    rw [hsub]
    push_cast
    ring
  | succ k hk ih =>
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : k + 1 ∉ Finset.Icc 1 k := by
      simp only [Finset.mem_Icc]
      omega
    rw [hsplit, Finset.sum_insert hnotmem, ih]
    have hlt : d < k + 1 := by omega
    simp only [hlt, ↓reduceIte]
    have hsub : k + 1 - 1 = k := by omega
    rw [hsub]
    push_cast
    ring

end FerrNextFejerRadialWindowInversionProof

theorem Conjectures.Goldbach.FerrNextFejerRadialWindowInversion : (by
  classical
  exact ∀ n : ℕ, 4 ≤ n → Even n →
    let m := 4*n+1
    let J := Finset.range m
    let P := (Finset.range n).filter Nat.Prime
    let w := fun p : ℕ => Real.log (p:ℝ)
    let e := fun t : ℝ => Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
    let Z := fun k : ℕ => ∑ p ∈ P, (w p : ℂ) * e ((2*(p:ℝ)-(n:ℝ))*(k:ℝ)/(m:ℝ))
    let D := fun k : ℕ => ((Z k)^2).re
    let K := fun (h k : ℕ) => ‖∑ j ∈ Finset.range (2*h), e ((j:ℝ)*(k:ℝ)/(m:ℝ))‖^2
    let A := fun h : ℕ => (∑ k ∈ J, K h k * D k) / (2*(m:ℝ))
    let R := fun d : ℕ => ∑ p ∈ P, ∑ q ∈ P, if |(p:ℝ)+(q:ℝ)-(n:ℝ)| = (d:ℝ) then w p * w q else 0
    ∀ H : ℕ, 1 ≤ H → 2*(H+1) ≤ n → ∀ b : ℕ → ℝ, b H = 0 → b (H+1) = 0 →
    (∑ d ∈ Finset.range H, b d * R d) = ∑ h ∈ Finset.Icc 1 H, (b (h-1) - 2*b h + b (h+1))*A h) := by
  intro n hn _heven m J P w e Z D K A R H hH h2H b hbH hbH1
  have hA : ∀ h ∈ Finset.Icc 1 H,
      A h = ∑ d ∈ Finset.range H, (if d < h then ((h : ℝ) - (d : ℝ)) else 0) * R d := by
    intro h hh
    simp only [Finset.mem_Icc] at hh
    have h2h : 2 * h ≤ n := by omega
    have hfejer :=
      FerrNextFejerRadialWindowInversionProof.fejer_average_eq_triangle_sum n hn h h2h
    dsimp [A, K, D, Z, e, w, P, J, m]
    dsimp [FerrNextFejerRadialWindowInversionProof.fejerE] at hfejer
    rw [hfejer]
    have hsub : Finset.range h ⊆ Finset.range H := Finset.range_mono hh.2
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl ?_
      intro d hd
      have hd_lt : d < h := Finset.mem_range.mp hd
      simp only [hd_lt, ↓reduceIte]
      rfl
    · intro d _ hnot
      have hge : ¬ d < h := by
        intro hlt
        exact hnot (Finset.mem_range.mpr hlt)
      simp [hge]
  have hrhs : (∑ h ∈ Finset.Icc 1 H, (b (h - 1) - 2 * b h + b (h + 1)) * A h) =
      ∑ d ∈ Finset.range H,
        (∑ h ∈ Finset.Icc 1 H,
          (b (h - 1) - 2 * b h + b (h + 1)) * (if d < h then ((h : ℝ) - (d : ℝ)) else 0)) * R d := by
    have h1 : ∀ h ∈ Finset.Icc 1 H,
        (b (h - 1) - 2 * b h + b (h + 1)) * A h =
        ∑ d ∈ Finset.range H,
          ((b (h - 1) - 2 * b h + b (h + 1)) * (if d < h then ((h : ℝ) - (d : ℝ)) else 0)) * R d := by
      intro h hh
      rw [hA h hh, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro d _
      ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro d _
    rw [← Finset.sum_mul]
  rw [hrhs]
  refine Finset.sum_congr rfl ?_
  intro d hd
  have hd_lt : d < H := Finset.mem_range.mp hd
  rw [FerrNextFejerRadialWindowInversionProof.second_diff_telescope b d H (by omega)]
  rw [hbH, hbH1]
  ring
