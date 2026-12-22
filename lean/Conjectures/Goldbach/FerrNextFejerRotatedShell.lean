import Mathlib

namespace FerrNextFejerRotatedShellProof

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
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

lemma fejerE_re (u : ℝ) : (fejerE u).re = Real.cos (2 * Real.pi * u) := by
  unfold fejerE
  exact Complex.exp_ofReal_mul_I_re (2 * Real.pi * u)

lemma fejerE_neg_int_mul_re (s : ℤ) (t : ℝ) :
    (fejerE (-(s : ℝ) * t)).re = Real.cos (2 * Real.pi * ((s.natAbs : ℕ) : ℝ) * t) := by
  rw [fejerE_re]
  by_cases hs : 0 ≤ s
  · have hs_eq : (s : ℝ) = ((s.natAbs : ℕ) : ℝ) := by
      have h1 : s = (s.natAbs : ℤ) := (Int.natAbs_of_nonneg hs).symm
      simpa using congrArg (fun z : ℤ => (z : ℝ)) h1
    have harg : 2 * Real.pi * (-(s : ℝ) * t) = -(2 * Real.pi * ((s.natAbs : ℕ) : ℝ) * t) := by
      rw [hs_eq]
      ring
    rw [harg, Real.cos_neg]
  · have hs_neg : (s : ℝ) = -((s.natAbs : ℕ) : ℝ) := by
      have h1 : (s.natAbs : ℤ) = -s := Int.ofNat_natAbs_of_nonpos (le_of_not_ge hs)
      have h2 : s = -(s.natAbs : ℤ) := by omega
      simpa using congrArg (fun z : ℤ => (z : ℝ)) h2
    have harg : 2 * Real.pi * (-(s : ℝ) * t) = 2 * Real.pi * ((s.natAbs : ℕ) : ℝ) * t := by
      rw [hs_neg]
      ring
    rw [harg]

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

lemma rotated_fejer_eq_cosine_sum (n : ℕ) (hn : 4 ≤ n) (h : ℕ) (hh : 2 * h ≤ n) (t : ℝ) :
    let m := 4 * n + 1
    let J := Finset.range m
    let P := (Finset.range n).filter Nat.Prime
    let w := fun p : ℕ => Real.log (p : ℝ)
    let Z := fun k : ℕ => ∑ p ∈ P, (w p : ℂ) * fejerE ((2 * (p : ℝ) - (n : ℝ)) * (k : ℝ) / (m : ℝ))
    let D := fun k : ℕ => ((Z k) ^ 2).re
    let Kt := fun k : ℕ =>
      ‖∑ j ∈ Finset.range (2 * h), fejerE ((j : ℝ) * ((k : ℝ) / (m : ℝ) + t / 2))‖ ^ 2
    let R := fun d : ℕ => ∑ p ∈ P, ∑ q ∈ P,
      if |(p : ℝ) + (q : ℝ) - (n : ℝ)| = (d : ℝ) then w p * w q else 0
    (∑ k ∈ J, Kt k * D k) / (2 * (m : ℝ)) =
      ∑ d ∈ Finset.range h, ((h : ℝ) - (d : ℝ)) * R d * Real.cos (2 * Real.pi * (d : ℝ) * t) := by
  intro m J P w Z D Kt R
  have hm_pos : 0 < m := by dsimp [m]; omega
  have hm_real_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm_pos)
  have hK_complex : ∀ k : ℕ, ((Kt k : ℝ) : ℂ) =
      ∑ jj ∈ (Finset.range (2 * h)) ×ˢ (Finset.range (2 * h)),
        fejerE ((((jj.1 : ℤ) - (jj.2 : ℤ) : ℤ) : ℝ) * (t / 2)) *
          fejerE ((((jj.1 : ℤ) - (jj.2 : ℤ) : ℤ) : ℝ) * (k : ℝ) / (m : ℝ)) := by
    intro k
    dsimp [Kt]
    rw [norm_sq_as_complex, map_sum]
    simp_rw [fejerE_conj]
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl ?_
    intro ⟨j₁, j₂⟩ _
    rw [← fejerE_add_arg, ← fejerE_add_arg]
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
  have hsum_re : (∑ k ∈ J, Kt k * D k) =
      (∑ k ∈ J, ((Kt k : ℝ) : ℂ) * (Z k) ^ 2).re := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl ?_
    intro k _
    dsimp [D]
    exact (Complex.re_ofReal_mul (Kt k) ((Z k) ^ 2)).symm
  have hinner : (∑ k ∈ J, ((Kt k : ℝ) : ℂ) * (Z k) ^ 2) =
      ∑ p ∈ P, ∑ q ∈ P, ((w p * w q : ℝ) : ℂ) *
        fejerE (-((((p : ℤ) + (q : ℤ) - (n : ℤ) : ℤ) : ℝ)) * t) *
        ((if ((p : ℤ) + (q : ℤ) - (n : ℤ)).natAbs < h then
            2 * (h - ((p : ℤ) + (q : ℤ) - (n : ℤ)).natAbs) else 0 : ℕ) : ℂ) * (m : ℂ) := by
    have hstep1 : ∀ k ∈ J, ((Kt k : ℝ) : ℂ) * (Z k) ^ 2 =
        ∑ p ∈ P, ∑ q ∈ P, ((w p * w q : ℝ) : ℂ) *
          ∑ jj ∈ (Finset.range (2 * h)) ×ˢ (Finset.range (2 * h)),
            fejerE ((((jj.1 : ℤ) - (jj.2 : ℤ) : ℤ) : ℝ) * (t / 2)) *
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
      have hcomm :
          (fejerE ((((j₁ : ℤ) - (j₂ : ℤ) : ℤ) : ℝ) * (t / 2)) *
            fejerE ((((j₁ : ℤ) - (j₂ : ℤ) : ℤ) : ℝ) * (k : ℝ) / (m : ℝ))) *
          ((w p * w q : ℝ) : ℂ) *
          fejerE (((2 * ((p : ℤ) + (q : ℤ) - (n : ℤ)) : ℤ) : ℝ) * (k : ℝ) / (m : ℝ)) =
          ((w p * w q : ℝ) : ℂ) *
            (fejerE ((((j₁ : ℤ) - (j₂ : ℤ) : ℤ) : ℝ) * (t / 2)) *
              (fejerE ((((j₁ : ℤ) - (j₂ : ℤ) : ℤ) : ℝ) * (k : ℝ) / (m : ℝ)) *
                fejerE (((2 * ((p : ℤ) + (q : ℤ) - (n : ℤ)) : ℤ) : ℝ) * (k : ℝ) / (m : ℝ)))) := by
        ring
      rw [hcomm, ← fejerE_add_arg]
      congr 3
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
        ∑ k ∈ J, fejerE ((((jj.1 : ℤ) - (jj.2 : ℤ) : ℤ) : ℝ) * (t / 2)) *
          fejerE (((2 * s + (jj.1 : ℤ) - (jj.2 : ℤ) : ℤ) : ℝ) * (k : ℝ) / (m : ℝ))) =
        fejerE (-(s : ℝ) * t) *
          (((Finset.range (2 * h)) ×ˢ (Finset.range (2 * h))).filter
            (fun jj : ℕ × ℕ => (jj.2 : ℤ) - (jj.1 : ℤ) = 2 * s)).card * (m : ℂ) := by
      have hterm : ∀ jj ∈ (Finset.range (2 * h)) ×ˢ (Finset.range (2 * h)),
          (∑ k ∈ J, fejerE ((((jj.1 : ℤ) - (jj.2 : ℤ) : ℤ) : ℝ) * (t / 2)) *
            fejerE (((2 * s + (jj.1 : ℤ) - (jj.2 : ℤ) : ℤ) : ℝ) * (k : ℝ) / (m : ℝ))) =
            if (jj.2 : ℤ) - (jj.1 : ℤ) = 2 * s then fejerE (-(s : ℝ) * t) * (m : ℂ) else 0 := by
        intro ⟨j₁, j₂⟩ hjj
        simp only [Finset.mem_product, Finset.mem_range] at hjj
        rw [← Finset.mul_sum]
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
          have hdiff_neg : (j₁ : ℤ) - (j₂ : ℤ) = -(2 * s) := by omega
          simp only [hcond, hdvd', ↓reduceIte]
          congr 1
          congr 1
          have hcast_diff : (((j₁ : ℤ) - (j₂ : ℤ) : ℤ) : ℝ) = -2 * (s : ℝ) := by
            rw [hdiff_neg]
            push_cast
            ring
          rw [hcast_diff]
          ring
        · have hndvd' : ¬ (m : ℤ) ∣ 2 * s + (j₁ : ℤ) - (j₂ : ℤ) := mt hdvd_eq.mp hcond
          simp [hcond, hndvd']
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      ring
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
      fejerE (-((((p : ℤ) + (q : ℤ) - (n : ℤ) : ℤ) : ℝ)) * t) *
      ((if ((p : ℤ) + (q : ℤ) - (n : ℤ)).natAbs < h then
          2 * (h - ((p : ℤ) + (q : ℤ) - (n : ℤ)).natAbs) else 0 : ℕ) : ℂ) * (m : ℂ)).re /
        (2 * (m : ℝ)) =
      ∑ p ∈ P, ∑ q ∈ P,
        (if ((p : ℤ) + (q : ℤ) - (n : ℤ)).natAbs < h then
          ((h : ℝ) - (((p : ℤ) + (q : ℤ) - (n : ℤ)).natAbs : ℝ)) * (w p * w q) *
            Real.cos (2 * Real.pi * (((p : ℤ) + (q : ℤ) - (n : ℤ)).natAbs : ℝ) * t) else 0) := by
    rw [Complex.re_sum, Finset.sum_div]
    refine Finset.sum_congr rfl ?_
    intro p _
    rw [Complex.re_sum, Finset.sum_div]
    refine Finset.sum_congr rfl ?_
    intro q _
    set s : ℤ := (p : ℤ) + (q : ℤ) - (n : ℤ)
    set d := s.natAbs
    by_cases hlt : d < h
    · simp only [hlt, ↓reduceIte]
      have hfactor : ((w p * w q : ℝ) : ℂ) * fejerE (-(s : ℝ) * t) *
          ((2 * (h - d) : ℕ) : ℂ) * (m : ℂ) =
          (((w p * w q * ((2 * (h - d) : ℕ) : ℝ) * (m : ℝ)) : ℝ) : ℂ) * fejerE (-(s : ℝ) * t) := by
        push_cast
        ring
      rw [hfactor, Complex.re_ofReal_mul, fejerE_neg_int_mul_re s t]
      have hcast_sub : ((2 * (h - d) : ℕ) : ℝ) = 2 * ((h : ℝ) - (d : ℝ)) := by
        rw [Nat.cast_mul, Nat.cast_two, Nat.cast_sub (le_of_lt hlt)]
      rw [hcast_sub]
      dsimp [d]
      field_simp [hm_real_ne]
    · simp only [hlt, ↓reduceIte]
      simp
  rw [hre_eval]
  symm
  dsimp [R]
  have hrhs : (∑ d ∈ Finset.range h, ((h : ℝ) - (d : ℝ)) *
      (∑ p ∈ P, ∑ q ∈ P, if |(p : ℝ) + (q : ℝ) - (n : ℝ)| = (d : ℝ) then w p * w q else 0) *
      Real.cos (2 * Real.pi * (d : ℝ) * t)) =
      ∑ p ∈ P, ∑ q ∈ P, ∑ d ∈ Finset.range h,
        if |(p : ℝ) + (q : ℝ) - (n : ℝ)| = (d : ℝ) then
          ((h : ℝ) - (d : ℝ)) * (w p * w q) * Real.cos (2 * Real.pi * (d : ℝ) * t) else 0 := by
    have h1 : ∀ d ∈ Finset.range h,
        ((h : ℝ) - (d : ℝ)) *
          (∑ p ∈ P, ∑ q ∈ P, if |(p : ℝ) + (q : ℝ) - (n : ℝ)| = (d : ℝ) then w p * w q else 0) *
          Real.cos (2 * Real.pi * (d : ℝ) * t) =
        ∑ p ∈ P, ∑ q ∈ P,
          if |(p : ℝ) + (q : ℝ) - (n : ℝ)| = (d : ℝ) then
            ((h : ℝ) - (d : ℝ)) * (w p * w q) * Real.cos (2 * Real.pi * (d : ℝ) * t) else 0 := by
      intro d _
      rw [mul_comm (((h : ℝ) - (d : ℝ)) * _), Finset.mul_sum]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro p _
      rw [Finset.mul_sum, Finset.mul_sum]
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

end FerrNextFejerRotatedShellProof

theorem Conjectures.Goldbach.FerrNextFejerRotatedShell : (by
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
    let B := fun (h : ℕ) (t : ℝ) => (∑ k ∈ J, ‖∑ j ∈ Finset.range (2*h), e ((j:ℝ)*((k:ℝ)/(m:ℝ)+t/2))‖^2 * D k) / (2*(m:ℝ))
    ∀ h : ℕ, 1 ≤ h → 2*h ≤ n → ∀ t : ℝ,
    B h t = ∑ d ∈ Finset.range h, ((h:ℝ)-(d:ℝ))*R d*Real.cos (2*Real.pi*(d:ℝ)*t)) := by
  intro n hn _heven m J P w e Z D _K _A R B h _hh h2h t
  have hrot := FerrNextFejerRotatedShellProof.rotated_fejer_eq_cosine_sum n hn h h2h t
  dsimp [B, R, D, Z, e, w, P, J, m]
  dsimp [FerrNextFejerRotatedShellProof.fejerE] at hrot
  exact hrot
