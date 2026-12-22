import Mathlib

open Finset
open scoped Classical

namespace FerrNextFejerLeakageAux

private lemma sum_e_int (m : ℕ) (hm : 0 < m) (a : ℤ) :
    (∑ k ∈ Finset.range m,
      Complex.exp (((2 * Real.pi * ((a : ℝ) * (k : ℝ) / (m : ℝ)) : ℝ) : ℂ) * Complex.I)) =
    if (m : ℤ) ∣ a then (m : ℂ) else 0 := by
  let ζ : ℂ := Complex.exp (((2 * Real.pi * ((a : ℝ) / (m : ℝ)) : ℝ) : ℂ) * Complex.I)
  have hpow : ∀ k : ℕ,
      Complex.exp (((2 * Real.pi * ((a : ℝ) * (k : ℝ) / (m : ℝ)) : ℝ) : ℂ) * Complex.I) = ζ ^ k := by
    intro k
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp_rw [hpow]
  by_cases hdvd : (m : ℤ) ∣ a
  · rw [ite_eq_left hdvd]
    obtain ⟨t, rfl⟩ := hdvd
    have hζ1 : ζ = 1 := by
      dsimp only [ζ]
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      have harg : (((2 * Real.pi * ((((m : ℤ) * t : ℤ) : ℝ) / (m : ℝ)) : ℝ) : ℂ) * Complex.I) =
          (t : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        have hm0c : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
        field_simp [hm0c]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    simp [hζ1]
  · rw [ite_eq_right hdvd]
    have hζne1 : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨t, ht⟩ := h1
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        have : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        simp [this, Complex.I_ne_zero]
      have hm0c : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      have heq : (a : ℂ) = (t : ℂ) * (m : ℂ) := by
        have h2 : ((a : ℂ) / (m : ℂ)) * (2 * Real.pi * Complex.I) = (t : ℂ) * (2 * Real.pi * Complex.I) := by
          convert ht using 1
          push_cast
          ring
        have h3 : (a : ℂ) / (m : ℂ) = (t : ℂ) := mul_right_cancel₀ hpi h2
        exact (div_eq_iff hm0c).mp h3
      have heqZ : a = t * (m : ℤ) := by exact_mod_cast heq
      exact hdvd ⟨t, by linarith⟩
    have hζm : ζ ^ m = 1 := by
      rw [← hpow m]
      have hm0c : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      have harg : (((2 * Real.pi * ((a : ℝ) * (m : ℝ) / (m : ℝ)) : ℝ) : ℂ) * Complex.I) =
          (a : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp [hm0c]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    have hgeom : (∑ k ∈ Finset.range m, ζ ^ k) * (ζ - 1) = ζ ^ m - 1 := geom_sum_mul ζ m
    rw [hζm, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζne1)

private lemma count_pairs_diff (h : ℕ) (δ : ℤ) :
    (((Finset.range (2 * h) ×ˢ Finset.range (2 * h)).filter
      (fun x : ℕ × ℕ => (x.1 : ℤ) - (x.2 : ℤ) + 2 * δ = 0)).card : ℝ) =
    if δ.natAbs < h then 2 * ((h : ℝ) - (δ.natAbs : ℝ)) else 0 := by
  let S := (Finset.range (2 * h) ×ˢ Finset.range (2 * h)).filter
    (fun x : ℕ × ℕ => (x.1 : ℤ) - (x.2 : ℤ) + 2 * δ = 0)
  by_cases hlt : δ.natAbs < h
  · rw [ite_eq_left hlt]
    have hcard : S.card = 2 * (h - δ.natAbs) := by
      rcases le_or_gt 0 δ with hpos | hneg
      · have hδ : δ = (δ.natAbs : ℤ) := (Int.natAbs_of_nonneg hpos).symm
        let d := δ.natAbs
        have hbij : S.card = (Finset.range (2 * (h - d))).card := by
          refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
          · intro x hx
            simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx ⊢
            omega
          · intro x₁ hx₁ x₂ hx₂ heq
            simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx₁ hx₂
            ext
            · exact heq
            · omega
          · intro a ha
            rw [Finset.mem_range] at ha
            refine ⟨(a, a + 2 * d), ?_, rfl⟩
            simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
            omega
        rw [hbij, Finset.card_range]
      · have hδ : δ = -(δ.natAbs : ℤ) := by omega
        let d := δ.natAbs
        have hbij : S.card = (Finset.range (2 * (h - d))).card := by
          refine Finset.card_bij (fun x _ => x.2) ?_ ?_ ?_
          · intro x hx
            simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx ⊢
            omega
          · intro x₁ hx₁ x₂ hx₂ heq
            simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx₁ hx₂
            ext
            · omega
            · exact heq
          · intro b hb
            rw [Finset.mem_range] at hb
            refine ⟨(b + 2 * d, b), ?_, rfl⟩
            simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
            omega
        rw [hbij, Finset.card_range]
    rw [hcard, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (le_of_lt hlt)]
  · rw [ite_eq_right hlt]
    have hempty : S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx
      omega
    change (S.card : ℝ) = 0
    rw [hempty]
    simp

private lemma sum_sq_ico (h : ℕ) (hh : 1 ≤ h) :
    6 * (∑ d ∈ Finset.Ico 1 h, ((h : ℝ) - (d : ℝ)) ^ 2) =
    ((h : ℝ) - 1) * (h : ℝ) * (2 * (h : ℝ) - 1) := by
  have hrev : (∑ d ∈ Finset.Ico 1 h, ((h : ℝ) - (d : ℝ)) ^ 2) =
      ∑ k ∈ Finset.Ico 1 h, (k : ℝ) ^ 2 := by
    refine Finset.sum_bij (fun d _ => h - d) ?_ ?_ ?_ ?_
    · intro d hd
      rw [Finset.mem_Ico] at hd ⊢
      omega
    · intro d₁ hd₁ d₂ hd₂ heq
      rw [Finset.mem_Ico] at hd₁ hd₂
      omega
    · intro k hk
      rw [Finset.mem_Ico] at hk
      refine ⟨h - k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro d hd
      rw [Finset.mem_Ico] at hd
      rw [Nat.cast_sub (le_of_lt hd.2)]
  rw [hrev]
  clear hrev
  induction h with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · simp
    · rw [Finset.sum_Ico_succ_top hmpos]
      have hih := ih hmpos
      push_cast
      linarith

end FerrNextFejerLeakageAux

theorem Conjectures.Goldbach.FerrNextFejerLeakageSquareBudget : (by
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
    ∀ h : ℕ, 1 ≤ h → 2*h ≤ n →
    6*(A h - (h:ℝ)*R 0)^2 ≤ ((h:ℝ)-1)*(h:ℝ)*(2*(h:ℝ)-1)*∑ d ∈ Finset.Ico 1 h, (R d)^2) := by
  classical
  intro n hn4 _ m J P w e Z D K A R h hh h2h
  have hmpos : 0 < m := by omega
  have hmreal : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hmpos.ne'
  have hK_eq : ∀ k : ℕ, ((K h k : ℝ) : ℂ) =
      ∑ x ∈ Finset.range (2 * h) ×ˢ Finset.range (2 * h),
        e ((((x.1 : ℤ) - (x.2 : ℤ) : ℤ) : ℝ) * (k : ℝ) / (m : ℝ)) := by
    intro k
    have hnorm : ((K h k : ℝ) : ℂ) =
        (∑ j ∈ Finset.range (2 * h), e ((j : ℝ) * (k : ℝ) / (m : ℝ))) *
        starRingEnd ℂ (∑ j ∈ Finset.range (2 * h), e ((j : ℝ) * (k : ℝ) / (m : ℝ))) := by
      dsimp only [K]
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hnorm, map_sum, Finset.sum_mul]
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun j₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₂ _ => ?_
    have hconj : starRingEnd ℂ (e ((j₂ : ℝ) * (k : ℝ) / (m : ℝ))) =
        e (-((j₂ : ℝ) * (k : ℝ) / (m : ℝ))) := by
      dsimp only [e]
      rw [← Complex.exp_conj]
      simp [Complex.conj_ofReal, map_ofNat]
    rw [hconj]
    dsimp only [e]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hZ2_eq : ∀ k : ℕ, (Z k) ^ 2 =
      ∑ p ∈ P, ∑ q ∈ P, ((w p * w q : ℝ) : ℂ) *
        e ((2 * (((p : ℤ) + (q : ℤ) - (n : ℤ) : ℤ) : ℝ)) * (k : ℝ) / (m : ℝ)) := by
    intro k
    rw [sq]
    dsimp only [Z]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hexp : e ((2 * (p : ℝ) - (n : ℝ)) * (k : ℝ) / (m : ℝ)) *
        e ((2 * (q : ℝ) - (n : ℝ)) * (k : ℝ) / (m : ℝ)) =
        e ((2 * (((p : ℤ) + (q : ℤ) - (n : ℤ) : ℤ) : ℝ)) * (k : ℝ) / (m : ℝ)) := by
      dsimp only [e]
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc ((w p : ℂ) * e ((2 * (p : ℝ) - (n : ℝ)) * (k : ℝ) / (m : ℝ))) *
          ((w q : ℂ) * e ((2 * (q : ℝ) - (n : ℝ)) * (k : ℝ) / (m : ℝ)))
        = ((w p * w q : ℝ) : ℂ) *
            (e ((2 * (p : ℝ) - (n : ℝ)) * (k : ℝ) / (m : ℝ)) *
             e ((2 * (q : ℝ) - (n : ℝ)) * (k : ℝ) / (m : ℝ))) := by push_cast; ring
      _ = _ := by rw [hexp]
  have hsum_complex : (∑ k ∈ J, ((K h k : ℝ) : ℂ) * (Z k) ^ 2) =
      ((2 * (m : ℝ) * ∑ d ∈ Finset.range h, ((h : ℝ) - (d : ℝ)) * R d : ℝ) : ℂ) := by
    have hstep1 : (∑ k ∈ J, ((K h k : ℝ) : ℂ) * (Z k) ^ 2) =
        ∑ p ∈ P, ∑ q ∈ P, ((w p * w q : ℝ) : ℂ) *
          ∑ x ∈ Finset.range (2 * h) ×ˢ Finset.range (2 * h),
            ∑ k ∈ J, e ((((x.1 : ℤ) - (x.2 : ℤ) + 2 * ((p : ℤ) + (q : ℤ) - (n : ℤ)) : ℤ) : ℝ) *
              (k : ℝ) / (m : ℝ)) := by
      have hexpand : ∀ k ∈ J, ((K h k : ℝ) : ℂ) * (Z k) ^ 2 =
          ∑ p ∈ P, ∑ q ∈ P, ∑ x ∈ Finset.range (2 * h) ×ˢ Finset.range (2 * h),
            ((w p * w q : ℝ) : ℂ) *
              e ((((x.1 : ℤ) - (x.2 : ℤ) + 2 * ((p : ℤ) + (q : ℤ) - (n : ℤ)) : ℤ) : ℝ) *
                (k : ℝ) / (m : ℝ)) := by
        intro k _
        rw [hK_eq k, hZ2_eq k, Finset.sum_mul]
        have hpush : ∀ x ∈ Finset.range (2 * h) ×ˢ Finset.range (2 * h),
            e ((((x.1 : ℤ) - (x.2 : ℤ) : ℤ) : ℝ) * (k : ℝ) / (m : ℝ)) *
              (∑ p ∈ P, ∑ q ∈ P, ((w p * w q : ℝ) : ℂ) *
                e ((2 * (((p : ℤ) + (q : ℤ) - (n : ℤ) : ℤ) : ℝ)) * (k : ℝ) / (m : ℝ))) =
            ∑ p ∈ P, ∑ q ∈ P, ((w p * w q : ℝ) : ℂ) *
              e ((((x.1 : ℤ) - (x.2 : ℤ) + 2 * ((p : ℤ) + (q : ℤ) - (n : ℤ)) : ℤ) : ℝ) *
                (k : ℝ) / (m : ℝ)) := by
          intro x _
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          have hexp : e ((((x.1 : ℤ) - (x.2 : ℤ) : ℤ) : ℝ) * (k : ℝ) / (m : ℝ)) *
              e ((2 * (((p : ℤ) + (q : ℤ) - (n : ℤ) : ℤ) : ℝ)) * (k : ℝ) / (m : ℝ)) =
              e ((((x.1 : ℤ) - (x.2 : ℤ) + 2 * ((p : ℤ) + (q : ℤ) - (n : ℤ)) : ℤ) : ℝ) *
                (k : ℝ) / (m : ℝ)) := by
            dsimp only [e]
            rw [← Complex.exp_add]
            congr 1
            push_cast
            ring
          calc e ((((x.1 : ℤ) - (x.2 : ℤ) : ℤ) : ℝ) * (k : ℝ) / (m : ℝ)) *
                (((w p * w q : ℝ) : ℂ) *
                  e ((2 * (((p : ℤ) + (q : ℤ) - (n : ℤ) : ℤ) : ℝ)) * (k : ℝ) / (m : ℝ)))
              = ((w p * w q : ℝ) : ℂ) *
                  (e ((((x.1 : ℤ) - (x.2 : ℤ) : ℤ) : ℝ) * (k : ℝ) / (m : ℝ)) *
                   e ((2 * (((p : ℤ) + (q : ℤ) - (n : ℤ) : ℤ) : ℝ)) * (k : ℝ) / (m : ℝ))) := by ring
            _ = _ := by rw [hexp]
        rw [Finset.sum_congr rfl hpush, Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
      rw [Finset.sum_congr rfl hexpand]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum J _ _).symm
    rw [hstep1]
    have hinner : ∀ p ∈ P, ∀ q ∈ P,
        (∑ x ∈ Finset.range (2 * h) ×ˢ Finset.range (2 * h),
          ∑ k ∈ J, e ((((x.1 : ℤ) - (x.2 : ℤ) + 2 * ((p : ℤ) + (q : ℤ) - (n : ℤ)) : ℤ) : ℝ) *
            (k : ℝ) / (m : ℝ))) =
        ((m : ℝ) * (if ((p : ℤ) + (q : ℤ) - (n : ℤ)).natAbs < h then
          2 * ((h : ℝ) - (((p : ℤ) + (q : ℤ) - (n : ℤ)).natAbs : ℝ)) else 0) : ℂ) := by
      intro p hp q hq
      have hp_lt : p < n := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
      have hq_lt : q < n := Finset.mem_range.mp (Finset.mem_filter.mp hq).1
      have hterm : ∀ x ∈ Finset.range (2 * h) ×ˢ Finset.range (2 * h),
          (∑ k ∈ J, e ((((x.1 : ℤ) - (x.2 : ℤ) + 2 * ((p : ℤ) + (q : ℤ) - (n : ℤ)) : ℤ) : ℝ) *
            (k : ℝ) / (m : ℝ))) =
          if (x.1 : ℤ) - (x.2 : ℤ) + 2 * ((p : ℤ) + (q : ℤ) - (n : ℤ)) = 0 then (m : ℂ) else 0 := by
        intro x hx
        rw [FerrNextFejerLeakageAux.sum_e_int m hmpos]
        simp only [Finset.mem_product, Finset.mem_range] at hx
        have hiff : ((m : ℤ) ∣ (x.1 : ℤ) - (x.2 : ℤ) + 2 * ((p : ℤ) + (q : ℤ) - (n : ℤ))) ↔
            (x.1 : ℤ) - (x.2 : ℤ) + 2 * ((p : ℤ) + (q : ℤ) - (n : ℤ)) = 0 := by
          constructor
          · intro hdvd
            obtain ⟨t, ht⟩ := hdvd
            have hlt1 : -((m : ℤ)) < (x.1 : ℤ) - (x.2 : ℤ) + 2 * ((p : ℤ) + (q : ℤ) - (n : ℤ)) := by
              omega
            have hlt2 : (x.1 : ℤ) - (x.2 : ℤ) + 2 * ((p : ℤ) + (q : ℤ) - (n : ℤ)) < (m : ℤ) := by
              omega
            have ht0 : t = 0 := by nlinarith
            rw [ht, ht0, mul_zero]
          · intro h0; rw [h0]; exact dvd_zero _
        simp only [hiff]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      have hcnt := FerrNextFejerLeakageAux.count_pairs_diff h ((p : ℤ) + (q : ℤ) - (n : ℤ))
      have hcntC : (((Finset.range (2 * h) ×ˢ Finset.range (2 * h)).filter
          (fun x : ℕ × ℕ => (x.1 : ℤ) - (x.2 : ℤ) + 2 * ((p : ℤ) + (q : ℤ) - (n : ℤ)) = 0)).card : ℂ) =
          ((if ((p : ℤ) + (q : ℤ) - (n : ℤ)).natAbs < h then
            2 * ((h : ℝ) - (((p : ℤ) + (q : ℤ) - (n : ℤ)).natAbs : ℝ)) else 0 : ℝ) : ℂ) := by
        exact_mod_cast hcnt
      rw [hcntC]
      push_cast
      ring
    have hstep2 : (∑ p ∈ P, ∑ q ∈ P, ((w p * w q : ℝ) : ℂ) *
          ∑ x ∈ Finset.range (2 * h) ×ˢ Finset.range (2 * h),
            ∑ k ∈ J, e ((((x.1 : ℤ) - (x.2 : ℤ) + 2 * ((p : ℤ) + (q : ℤ) - (n : ℤ)) : ℤ) : ℝ) *
              (k : ℝ) / (m : ℝ))) =
        ((2 * (m : ℝ) * ∑ d ∈ Finset.range h, ((h : ℝ) - (d : ℝ)) * R d : ℝ) : ℂ) := by
      have hreal_eq : (∑ p ∈ P, ∑ q ∈ P, (w p * w q) *
            ((m : ℝ) * (if ((p : ℤ) + (q : ℤ) - (n : ℤ)).natAbs < h then
              2 * ((h : ℝ) - (((p : ℤ) + (q : ℤ) - (n : ℤ)).natAbs : ℝ)) else 0))) =
          2 * (m : ℝ) * ∑ d ∈ Finset.range h, ((h : ℝ) - (d : ℝ)) * R d := by
        have habs : ∀ p q : ℕ, (|(p : ℝ) + (q : ℝ) - (n : ℝ)| = (((p : ℤ) + (q : ℤ) - (n : ℤ)).natAbs : ℝ)) := by
          intro p q
          have h1 : (p : ℝ) + (q : ℝ) - (n : ℝ) = (((p : ℤ) + (q : ℤ) - (n : ℤ) : ℤ) : ℝ) := by push_cast; ring
          rw [h1, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        calc ∑ p ∈ P, ∑ q ∈ P, (w p * w q) *
              ((m : ℝ) * (if ((p : ℤ) + (q : ℤ) - (n : ℤ)).natAbs < h then
                2 * ((h : ℝ) - (((p : ℤ) + (q : ℤ) - (n : ℤ)).natAbs : ℝ)) else 0))
            = ∑ p ∈ P, ∑ q ∈ P, ∑ d ∈ Finset.range h,
                if |(p : ℝ) + (q : ℝ) - (n : ℝ)| = (d : ℝ) then
                  2 * (m : ℝ) * ((h : ℝ) - (d : ℝ)) * (w p * w q) else 0 := by
              refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
              let d₀ := ((p : ℤ) + (q : ℤ) - (n : ℤ)).natAbs
              have hiff : ∀ d : ℕ, (|(p : ℝ) + (q : ℝ) - (n : ℝ)| = (d : ℝ)) ↔ d₀ = d := by
                intro d
                rw [habs p q]
                exact Nat.cast_inj
              simp_rw [hiff]
              rw [Finset.sum_ite_eq (Finset.range h) d₀]
              by_cases hlt : d₀ < h
              · simp [d₀, hlt]; ring
              · simp [d₀, hlt]
          _ = ∑ d ∈ Finset.range h, ∑ p ∈ P, ∑ q ∈ P,
                if |(p : ℝ) + (q : ℝ) - (n : ℝ)| = (d : ℝ) then
                  2 * (m : ℝ) * ((h : ℝ) - (d : ℝ)) * (w p * w q) else 0 := by
              let F : ℕ → ℕ → ℕ → ℝ := fun p q d =>
                if |(p : ℝ) + (q : ℝ) - (n : ℝ)| = (d : ℝ) then
                  2 * (m : ℝ) * ((h : ℝ) - (d : ℝ)) * (w p * w q) else 0
              calc ∑ p ∈ P, ∑ q ∈ P, ∑ d ∈ Finset.range h, F p q d
                  = ∑ p ∈ P, ∑ d ∈ Finset.range h, ∑ q ∈ P, F p q d :=
                    Finset.sum_congr rfl fun p _ => Finset.sum_comm
                _ = ∑ d ∈ Finset.range h, ∑ p ∈ P, ∑ q ∈ P, F p q d := Finset.sum_comm
          _ = 2 * (m : ℝ) * ∑ d ∈ Finset.range h, ((h : ℝ) - (d : ℝ)) * R d := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun d _ => ?_
              dsimp only [R]
              rw [← mul_assoc, Finset.mul_sum]
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun q _ => by split_ifs <;> ring
      calc _ = ∑ p ∈ P, ∑ q ∈ P, ((w p * w q : ℝ) : ℂ) *
              ((m : ℝ) * (if ((p : ℤ) + (q : ℤ) - (n : ℤ)).natAbs < h then
                2 * ((h : ℝ) - (((p : ℤ) + (q : ℤ) - (n : ℤ)).natAbs : ℝ)) else 0) : ℂ) :=
            Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => by rw [hinner p hp q hq]
        _ = ((∑ p ∈ P, ∑ q ∈ P, (w p * w q) *
              ((m : ℝ) * (if ((p : ℤ) + (q : ℤ) - (n : ℤ)).natAbs < h then
                2 * ((h : ℝ) - (((p : ℤ) + (q : ℤ) - (n : ℤ)).natAbs : ℝ)) else 0)) : ℝ) : ℂ) := by
            push_cast; rfl
        _ = _ := by rw [hreal_eq]
    exact hstep2
  have hAh : A h = ∑ d ∈ Finset.range h, ((h : ℝ) - (d : ℝ)) * R d := by
    have hre : (∑ k ∈ J, K h k * D k) = 2 * (m : ℝ) * ∑ d ∈ Finset.range h, ((h : ℝ) - (d : ℝ)) * R d := by
      calc ∑ k ∈ J, K h k * D k
          = ∑ k ∈ J, (((K h k : ℝ) : ℂ) * (Z k) ^ 2).re := by
            refine Finset.sum_congr rfl fun k _ => ?_
            simp [D]
        _ = (∑ k ∈ J, ((K h k : ℝ) : ℂ) * (Z k) ^ 2).re := (Complex.re_sum _ _).symm
        _ = 2 * (m : ℝ) * ∑ d ∈ Finset.range h, ((h : ℝ) - (d : ℝ)) * R d := by
            rw [hsum_complex, Complex.ofReal_re]
    dsimp only [A]
    rw [hre]
    have h2m : 2 * (m : ℝ) ≠ 0 := by positivity
    field_simp [h2m]
  have hsub : A h - (h : ℝ) * R 0 = ∑ d ∈ Finset.Ico 1 h, ((h : ℝ) - (d : ℝ)) * R d := by
    rw [hAh]
    have hsplit : Finset.range h = insert 0 (Finset.Ico 1 h) := by
      ext d
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hsplit, Finset.sum_insert (by simp)]
    simp
  rw [hsub]
  have hcs : (∑ d ∈ Finset.Ico 1 h, ((h : ℝ) - (d : ℝ)) * R d) ^ 2 ≤
      (∑ d ∈ Finset.Ico 1 h, ((h : ℝ) - (d : ℝ)) ^ 2) * (∑ d ∈ Finset.Ico 1 h, (R d) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ico 1 h) (fun d => (h : ℝ) - (d : ℝ)) R
  have hmul := mul_le_mul_of_nonneg_left hcs (by norm_num : (0 : ℝ) ≤ 6)
  rw [← mul_assoc, FerrNextFejerLeakageAux.sum_sq_ico h hh] at hmul
  exact hmul
