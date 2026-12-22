import Mathlib

namespace Conjectures.Goldbach.FerrNextFejerWindowEnergyAux

private lemma exp_sum_orth {m : ℕ} (hm : 1 ≤ m) {d : ℤ} (hd : |d| < (m : ℤ)) :
    (∑ k ∈ Finset.range m,
      Complex.exp (((2 * Real.pi * ((d : ℝ) * (k : ℝ) / (m : ℝ)) : ℝ) : ℂ) * Complex.I)) =
    if d = 0 then (m : ℂ) else 0 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
  by_cases hd0 : d = 0
  · subst hd0
    simp
  · rw [if_neg hd0]
    set r : ℂ := Complex.exp (((2 * Real.pi * ((d : ℝ) / (m : ℝ)) : ℝ) : ℂ) * Complex.I)
    have hpow : ∀ k : ℕ,
        Complex.exp (((2 * Real.pi * ((d : ℝ) * (k : ℝ) / (m : ℝ)) : ℝ) : ℂ) * Complex.I) = r ^ k := by
      intro k
      dsimp only [r]
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    simp_rw [hpow]
    have hr_ne : r ≠ 1 := by
      intro hr1
      dsimp only [r] at hr1
      rw [Complex.exp_eq_one_iff] at hr1
      obtain ⟨q, hq⟩ := hr1
      have hpi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        have : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        exact mul_ne_zero (mul_ne_zero two_ne_zero this) Complex.I_ne_zero
      have hq' : (((d : ℝ) / (m : ℝ) : ℝ) : ℂ) * (2 * Real.pi * Complex.I) =
          (q : ℂ) * (2 * Real.pi * Complex.I) := by
        calc
          (((d : ℝ) / (m : ℝ) : ℝ) : ℂ) * (2 * Real.pi * Complex.I) =
              (((2 * Real.pi * ((d : ℝ) / (m : ℝ)) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
          _ = (q : ℂ) * (2 * Real.pi * Complex.I) := hq
      have hdiv : (d : ℝ) / (m : ℝ) = (q : ℝ) :=
        Complex.ofReal_injective (by simpa using mul_right_cancel₀ hpi_ne hq')
      have hmul : (d : ℤ) = q * (m : ℤ) := by
        have hR : ((d : ℤ) : ℝ) = ((q * (m : ℤ) : ℤ) : ℝ) := by
          have := congrArg (· * (m : ℝ)) hdiv
          rw [div_mul_cancel₀ _ hm_ne] at this
          simpa [Int.cast_mul] using this
        exact Int.cast_injective hR
      rcases lt_trichotomy q 0 with hqn | rfl | hqp
      · have hle : q ≤ -1 := by omega
        have : d ≤ -(m : ℤ) := by nlinarith
        have := (abs_lt.mp hd).1
        omega
      · simp at hmul
        exact hd0 hmul
      · have hge : 1 ≤ q := by omega
        have : (m : ℤ) ≤ d := by nlinarith
        have := (abs_lt.mp hd).2
        omega
    rw [geom_sum_eq hr_ne]
    have hrm : r ^ m = 1 := by
      dsimp only [r]
      rw [← Complex.exp_nat_mul]
      have harg : (m : ℂ) * (((2 * Real.pi * ((d : ℝ) / (m : ℝ)) : ℝ) : ℂ) * Complex.I) =
          (d : ℂ) * (2 * Real.pi * Complex.I) := by
        have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
        push_cast
        field_simp [hmC]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    rw [hrm, sub_self, zero_div]

private lemma card_diff_eq (a : ℕ) (d : ℤ) :
    ((Finset.range a ×ˢ Finset.range a).filter (fun p => (p.2 : ℤ) - (p.1 : ℤ) = d)).card =
    if d.natAbs < a then a - d.natAbs else 0 := by
  by_cases hlt : d.natAbs < a
  · rw [if_pos hlt]
    by_cases hd0 : 0 ≤ d
    · set j := d.natAbs
      have hdj : d = (j : ℤ) := (Int.natAbs_of_nonneg hd0).symm
      rw [← Finset.card_range (a - j)]
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
        omega
      · intro p1 hp1 p2 hp2 heq
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp1 hp2
        ext
        · exact heq
        · omega
      · intro x hx
        rw [Finset.mem_range] at hx
        refine ⟨(x, x + j), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        omega
    · set j := d.natAbs
      have hdj : d = -(j : ℤ) := by
        dsimp only [j]
        omega
      rw [← Finset.card_range (a - j)]
      refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
        omega
      · intro p1 hp1 p2 hp2 heq
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp1 hp2
        ext
        · omega
        · exact heq
      · intro y hy
        rw [Finset.mem_range] at hy
        refine ⟨(y + j, y), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        omega
  · rw [if_neg hlt]
    apply Finset.card_eq_zero.mpr
    ext p
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.notMem_empty, iff_false]
    intro hp
    omega

end Conjectures.Goldbach.FerrNextFejerWindowEnergyAux

open Conjectures.Goldbach.FerrNextFejerWindowEnergyAux

theorem Conjectures.Goldbach.FerrNextFejerWindowEnergy : (by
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
    ∀ h H : ℕ, 1 ≤ h → h ≤ H → 2*H ≤ n →
    (∑ k ∈ J, K h k * K H k * |D k|) ≤
    (m:ℝ)*((2*(h:ℝ))*(2*(H:ℝ))+2*∑ j ∈ Finset.Ico 1 (2*h), (2*(h:ℝ)-(j:ℝ))*(2*(H:ℝ)-(j:ℝ))) * (∑ p ∈ P, w p)^2) := by
  classical
  intro n hn _ m J P w e Z D K _A _R h H hh1 hhH h2Hn
  have hD_le : ∀ k : ℕ, |D k| ≤ (∑ p ∈ P, w p) ^ 2 := by
    intro k
    have hZ : ‖Z k‖ ≤ ∑ p ∈ P, w p := by
      dsimp only [Z]
      calc
        ‖∑ p ∈ P, (w p : ℂ) * e ((2 * (p : ℝ) - (n : ℝ)) * (k : ℝ) / (m : ℝ))‖
          ≤ ∑ p ∈ P, ‖(w p : ℂ) * e ((2 * (p : ℝ) - (n : ℝ)) * (k : ℝ) / (m : ℝ))‖ := norm_sum_le _ _
        _ = ∑ p ∈ P, w p := by
          refine Finset.sum_congr rfl fun p hp => ?_
          have hpPrime : p.Prime := (Finset.mem_filter.mp hp).2
          have hwp : 0 ≤ w p := Real.log_nonneg (by exact_mod_cast hpPrime.one_le)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hwp]
          dsimp only [e]
          rw [Complex.norm_exp_ofReal_mul_I, mul_one]
    have hD1 : |D k| ≤ ‖(Z k) ^ 2‖ := Complex.abs_re_le_norm _
    rw [norm_pow] at hD1
    exact le_trans hD1 (pow_le_pow_left₀ (norm_nonneg _) hZ 2)
  have hstep1 : (∑ k ∈ J, K h k * K H k * |D k|) ≤
      (∑ k ∈ J, K h k * K H k) * (∑ p ∈ P, w p) ^ 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    exact mul_le_mul_of_nonneg_left (hD_le k) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hK_eval : (∑ k ∈ J, K h k * K H k) =
      (m : ℝ) * ((2 * (h : ℝ)) * (2 * (H : ℝ)) +
        2 * ∑ j ∈ Finset.Ico 1 (2 * h), (2 * (h : ℝ) - (j : ℝ)) * (2 * (H : ℝ) - (j : ℝ))) := by
    have hK_C : ∀ (a k : ℕ), ((K a k : ℝ) : ℂ) =
        ∑ p ∈ Finset.range (2 * a) ×ˢ Finset.range (2 * a),
          e ((((p.2 : ℤ) - (p.1 : ℤ) : ℤ) : ℝ) * (k : ℝ) / (m : ℝ)) := by
      intro a k
      dsimp only [K]
      push_cast
      rw [← Complex.conj_mul', ← Complex.star_def, star_sum, Finset.sum_mul]
      conv_rhs => rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun j1 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j2 _ => ?_
      dsimp only [e]
      rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
      congr 1
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
      push_cast
      ring
    have hsumC : ((∑ k ∈ J, K h k * K H k : ℝ) : ℂ) =
        (m : ℂ) * ∑ p ∈ Finset.range (2 * h) ×ˢ Finset.range (2 * h),
          ∑ q ∈ Finset.range (2 * H) ×ˢ Finset.range (2 * H),
            if ((p.2 : ℤ) - (p.1 : ℤ)) + ((q.2 : ℤ) - (q.1 : ℤ)) = 0 then (1 : ℂ) else 0 := by
      push_cast
      simp_rw [hK_C]
      have hexp : ∀ k ∈ J,
          (∑ p ∈ Finset.range (2 * h) ×ˢ Finset.range (2 * h),
            e ((((p.2 : ℤ) - (p.1 : ℤ) : ℤ) : ℝ) * (k : ℝ) / (m : ℝ))) *
          (∑ q ∈ Finset.range (2 * H) ×ˢ Finset.range (2 * H),
            e ((((q.2 : ℤ) - (q.1 : ℤ) : ℤ) : ℝ) * (k : ℝ) / (m : ℝ))) =
          ∑ p ∈ Finset.range (2 * h) ×ˢ Finset.range (2 * h),
            ∑ q ∈ Finset.range (2 * H) ×ˢ Finset.range (2 * H),
              e (((((p.2 : ℤ) - (p.1 : ℤ)) + ((q.2 : ℤ) - (q.1 : ℤ)) : ℤ) : ℝ) * (k : ℝ) / (m : ℝ)) := by
        intro k _
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        dsimp only [e]
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
      have hswap : (∑ p ∈ Finset.range (2 * h) ×ˢ Finset.range (2 * h),
            ∑ k ∈ J, ∑ q ∈ Finset.range (2 * H) ×ˢ Finset.range (2 * H),
              e (((((p.2 : ℤ) - (p.1 : ℤ)) + ((q.2 : ℤ) - (q.1 : ℤ)) : ℤ) : ℝ) * (k : ℝ) / (m : ℝ))) =
          ∑ p ∈ Finset.range (2 * h) ×ˢ Finset.range (2 * h),
            ∑ q ∈ Finset.range (2 * H) ×ˢ Finset.range (2 * H),
              ∑ k ∈ J, e (((((p.2 : ℤ) - (p.1 : ℤ)) + ((q.2 : ℤ) - (q.1 : ℤ)) : ℤ) : ℝ) * (k : ℝ) / (m : ℝ)) := by
        refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
      rw [hswap, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q hq => ?_
      simp only [Finset.mem_product, Finset.mem_range] at hp hq
      have hd : |((p.2 : ℤ) - (p.1 : ℤ)) + ((q.2 : ℤ) - (q.1 : ℤ))| < (m : ℤ) := by
        rw [abs_lt]; dsimp only [m]; omega
      rw [exp_sum_orth (by dsimp only [m]; omega) hd]
      split_ifs <;> ring
    have hsum_re := congrArg Complex.re hsumC
    rw [Complex.ofReal_re] at hsum_re
    rw [hsum_re]
    rw [show (m : ℂ) = ((m : ℝ) : ℂ) by norm_cast, Complex.re_ofReal_mul]
    congr 1
    simp only [Complex.re_sum]
    have hcount : (∑ p ∈ Finset.range (2 * h) ×ˢ Finset.range (2 * h),
          ∑ q ∈ Finset.range (2 * H) ×ˢ Finset.range (2 * H),
            (if ((p.2 : ℤ) - (p.1 : ℤ)) + ((q.2 : ℤ) - (q.1 : ℤ)) = 0 then (1 : ℂ) else 0).re) =
        ∑ d ∈ Finset.Ioo (-(2 * (h : ℤ))) (2 * (h : ℤ)),
          ((((Finset.range (2 * h) ×ˢ Finset.range (2 * h)).filter (fun p => (p.2 : ℤ) - (p.1 : ℤ) = d)).card : ℝ) *
           (((Finset.range (2 * H) ×ˢ Finset.range (2 * H)).filter (fun q => (q.2 : ℤ) - (q.1 : ℤ) = -d)).card : ℝ)) := by
      have hre_ite : ∀ (P : Prop) [Decidable P], (if P then (1 : ℂ) else 0).re = if P then (1 : ℝ) else 0 := by
        intro P _; split_ifs <;> simp
      simp_rw [hre_ite]
      have hmaps : ∀ p ∈ Finset.range (2 * h) ×ˢ Finset.range (2 * h),
          (p.2 : ℤ) - (p.1 : ℤ) ∈ Finset.Ioo (-(2 * (h : ℤ))) (2 * (h : ℤ)) := by
        intro p hp
        simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Ioo] at hp ⊢
        omega
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun d _ => ?_
      have hinner : ∀ p ∈ (Finset.range (2 * h) ×ˢ Finset.range (2 * h)).filter
            (fun p => (p.2 : ℤ) - (p.1 : ℤ) = d),
          (∑ q ∈ Finset.range (2 * H) ×ˢ Finset.range (2 * H),
            if ((p.2 : ℤ) - (p.1 : ℤ)) + ((q.2 : ℤ) - (q.1 : ℤ)) = 0 then (1 : ℝ) else 0) =
          (((Finset.range (2 * H) ×ˢ Finset.range (2 * H)).filter
            (fun q => (q.2 : ℤ) - (q.1 : ℤ) = -d)).card : ℝ) := by
        intro p hp
        have hpd : (p.2 : ℤ) - (p.1 : ℤ) = d := (Finset.mem_filter.mp hp).2
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 2
        ext q
        simp only [Finset.mem_filter, hpd, and_congr_right_iff]
        intro _
        omega
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
    rw [hcount]
    have hIoo : Finset.Ioo (-(2 * (h : ℤ))) (2 * (h : ℤ)) =
        insert (0 : ℤ) ((Finset.Ico 1 (2 * h)).image (fun j : ℕ => (j : ℤ)) ∪
          (Finset.Ico 1 (2 * h)).image (fun j : ℕ => -(j : ℤ))) := by
      ext d
      simp only [Finset.mem_Ioo, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_Ico]
      constructor
      · intro ⟨h1, h2⟩
        rcases lt_trichotomy d 0 with hn | rfl | hp
        · right; right; exact ⟨d.natAbs, by omega, by omega⟩
        · left; rfl
        · right; left; exact ⟨d.natAbs, by omega, by omega⟩
      · rintro (rfl | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) <;> omega
    rw [hIoo, Finset.sum_insert, Finset.sum_union, Finset.sum_image, Finset.sum_image]
    · simp_rw [card_diff_eq, Int.natAbs_neg]
      have h0 : (0 : ℤ).natAbs = 0 := rfl
      rw [h0, if_pos (by omega), if_pos (by omega)]
      have hpos : ∀ j ∈ Finset.Ico 1 (2 * h),
          ((if (j : ℤ).natAbs < 2 * h then 2 * h - (j : ℤ).natAbs else 0 : ℕ) : ℝ) *
          ((if (j : ℤ).natAbs < 2 * H then 2 * H - (j : ℤ).natAbs else 0 : ℕ) : ℝ) =
          (2 * (h : ℝ) - (j : ℝ)) * (2 * (H : ℝ) - (j : ℝ)) := by
        intro j hj
        rw [Finset.mem_Ico] at hj
        simp only [Int.natAbs_natCast, if_pos hj.2, if_pos (by omega : j < 2 * H)]
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        push_cast
        rfl
      rw [Finset.sum_congr rfl hpos]
      simp only [Nat.sub_zero, Nat.cast_mul, Nat.cast_ofNat]
      ring
    · intro a _ b _ hab
      have : (a : ℤ) = (b : ℤ) := neg_inj.mp hab
      exact_mod_cast this
    · intro a _ b _ hab; dsimp at hab; exact_mod_cast hab
    · rw [Finset.disjoint_left]
      intro d h1 h2
      simp only [Finset.mem_image, Finset.mem_Ico] at h1 h2
      rcases h1 with ⟨a, ha, rfl⟩
      rcases h2 with ⟨b, hb, hab⟩
      omega
    · simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Ico]
      rintro (⟨a, ha, h0⟩ | ⟨a, ha, h0⟩) <;> omega
  rw [← hK_eval]
  exact hstep1
