import Mathlib

theorem Conjectures.TriangleLogSaving.Rsv1Cut4 : (open scoped Classical in
∀ (K : ℕ) (t L : ℝ), 1 ≤ K → 0 < t → 0 < L →
  let ell := 2 * Real.sqrt t
  let cut := fun y : ℝ => if |y| ≤ 1 then (1 : ℝ) else
    if |y| < 2 then Real.cos (Real.pi * (|y| - 1) / 2) ^ 2 else 0
  let w := fun (j : ℕ) (z : ℂ) =>
    let lam := ell / (K : ℝ)
    let s := (z.re - (t + ((j : ℝ) + 1 / 2) * lam)) / lam
    let b := if |s| < 1 then Real.cos (Real.pi * s / 2) ^ 2 else 0
    ((b * cut (L * z.im) : ℝ) : ℂ) * Complex.exp (Complex.I * L * z)
  (∀ z : ℂ, |L * z.im| ≤ 2 →
    (∀ j : ℕ, ‖w j z‖ ≤ Real.exp 2) ∧
    ((Finset.range K).filter (fun j => w j z ≠ 0)).card ≤ 2) ∧
  (∀ (R : Set ℂ) (m : ℂ → ℕ), R.Finite →
    (∀ z ∈ R, |L * z.im| ≤ 2) →
    let M : ℝ := ∑ᶠ z ∈ R, (m z : ℝ)
    let off : ℝ := ∑ j ∈ Finset.range K,
      (let W := ∑ᶠ z ∈ R, (m z : ℂ) * w j z
       let D := ∑ᶠ z ∈ R, (m z : ℝ) * ‖w j z‖ ^ 2
       ‖W‖ ^ 2 - D)
    (-(2 * Real.exp 4 * M)) ≤ off ∧ off ≤ 4 * Real.exp 4 * M ^ 2)) := by
  classical
  intro K t L hK ht hL ell cut w
  have main : (∀ z : ℂ, |L * z.im| ≤ 2 →
      (∀ j : ℕ, ‖w j z‖ ≤ Real.exp 2) ∧
      ((Finset.range K).filter (fun j => w j z ≠ 0)).card ≤ 2) := by
    intro z hz
    let lam : ℝ := ell / (K:ℝ)
    have hlam : 0 < lam := by unfold lam ell; positivity
    let s (j : ℕ) := (z.re - (t + ((j:ℝ) + 1/2) * lam)) / lam
    let B (j : ℕ) := if |s j| < 1 then Real.cos (Real.pi * s j / 2) ^ 2 else 0
    have hw (j : ℕ) : w j z = ((B j * cut (L*z.im) : ℝ) : ℂ) *
        Complex.exp (Complex.I * L * z) := rfl
    have hc (a : ℝ) : |Real.cos a ^ 2| ≤ 1 := by
      rw [abs_of_nonneg (sq_nonneg _)]
      nlinarith [Real.sin_sq_add_cos_sq a, sq_nonneg (Real.sin a)]
    constructor
    · intro j
      have hb : |B j| ≤ 1 := by
        unfold B
        split
        · exact hc _
        · simp
      have hcut : |cut (L*z.im)| ≤ 1 := by
        unfold cut
        split
        · simp
        · split
          · exact hc _
          · simp
      rw [hw, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, Complex.norm_exp]
      refine (mul_le_of_le_one_left (Real.exp_pos _).le (mul_le_one₀ hb (abs_nonneg _) hcut)).trans ?_
      apply Real.exp_le_exp.mpr
      simp [Complex.mul_re, Complex.mul_im]
      linarith [(abs_le.mp hz).1]
    · let S := (Finset.range K).filter (fun j => w j z ≠ 0)
      change S.card ≤ 2
      by_cases hs : S.Nonempty
      · let i := S.min' hs
        have hmem (j : ℕ) (hj : j ∈ S) : |s j| < 1 := by
          by_contra h
          apply (Finset.mem_filter.mp hj).2
          rw [hw]
          simp [B,h]
        have hi := hmem i (S.min'_mem hs)
        have hsub : S ⊆ ({i,i+1} : Finset ℕ) := by
          intro j hj
          have hle : i ≤ j := S.min'_le j hj
          have hlt : j < i+2 := by
            by_contra! h
            have h' : (i:ℝ)+2 ≤ j := by exact_mod_cast h
            have e : s j = s i - ((j:ℝ)-i) := by
              unfold s
              field_simp
              ring
            linarith [(abs_lt.mp hi).2, (abs_lt.mp (hmem j hj)).1]
          simp only [Finset.mem_insert,Finset.mem_singleton]
          omega
        exact (Finset.card_le_card hsub).trans (by simp)
      · simp [Finset.not_nonempty_iff_eq_empty.mp hs]
  refine ⟨main, ?_⟩
  intro R m hR hR' M off
  let S := Finset.range K
  let Z := hR.toFinset
  let V := fun j => ∑ z ∈ Z, (m z : ℂ) * w j z
  let D := fun j => ∑ z ∈ Z, (m z : ℝ) * ‖w j z‖ ^ 2
  have hM : M = ∑ z ∈ Z, (m z : ℝ) := finsum_mem_eq_finite_toFinset_sum _ hR
  have ho : off = (∑ j ∈ S, ‖V j‖ ^ 2) - ∑ j ∈ S, D j := by
    rw [← Finset.sum_sub_distrib]
    simp only [off,V,D,Z,S,finsum_mem_eq_finite_toFinset_sum _ hR]
  have hex : Real.exp 4 = Real.exp 2 ^ 2 := by
    rw [sq, ← Real.exp_add]; norm_num
  have sumw (z : ℂ) (hz : z ∈ Z) : ∑ j ∈ S, ‖w j z‖ ≤ 2 * Real.exp 2 := by
    obtain ⟨hb,hc⟩ := main z (hR' z (hR.mem_toFinset.mp hz))
    let T := S.filter (fun j => w j z ≠ 0)
    calc
      _ = ∑ j ∈ T, ‖w j z‖ := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) ?_
        intro i hi h
        have hh : w i z = 0 := by by_contra hn; exact h (Finset.mem_filter.mpr ⟨hi,hn⟩)
        simp [hh]
      _ ≤ ∑ _j ∈ T, Real.exp 2 := Finset.sum_le_sum fun j _ => hb j
      _ = (T.card : ℝ) * Real.exp 2 := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast (show T.card ≤ 2 from hc)) (Real.exp_pos _).le
  have hD : ∑ j ∈ S, D j ≤ 2 * Real.exp 4 * M := by
    unfold D
    rw [Finset.sum_comm,hM,Finset.mul_sum]
    refine Finset.sum_le_sum fun z hz => ?_
    rw [← Finset.mul_sum,mul_comm (2 * Real.exp 4)]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    calc
      _ ≤ ∑ j ∈ S, Real.exp 2 * ‖w j z‖ := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [sq]
        exact mul_le_mul_of_nonneg_right ((main z (hR' z (hR.mem_toFinset.mp hz))).1 j) (norm_nonneg _)
      _ ≤ Real.exp 2 * (2 * Real.exp 2) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (sumw z hz) (Real.exp_pos _).le
      _ = _ := by rw [hex]; ring
  have hV : ∑ j ∈ S, ‖V j‖ ≤ 2 * Real.exp 2 * M := by
    calc
      _ ≤ ∑ j ∈ S, ∑ z ∈ Z, ‖(m z : ℂ) * w j z‖ :=
        Finset.sum_le_sum fun j _ => norm_sum_le _ _
      _ = ∑ z ∈ Z, (m z : ℝ) * ∑ j ∈ S, ‖w j z‖ := by
        rw [Finset.sum_comm]
        simp only [norm_mul,Complex.norm_natCast,Finset.mul_sum]
      _ ≤ _ := by
        rw [hM,Finset.mul_sum]
        refine Finset.sum_le_sum fun z hz => ?_
        rw [mul_comm (2 * Real.exp 2)]
        exact mul_le_mul_of_nonneg_left (sumw z hz) (Nat.cast_nonneg _)
  rw [ho]
  constructor
  · have hp : 0 ≤ ∑ j ∈ S, ‖V j‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  · calc
      _ ≤ ∑ j ∈ S, ‖V j‖ ^ 2 := sub_le_self _ (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
      _ ≤ (∑ j ∈ S, ‖V j‖)^2 := Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => norm_nonneg _)
      _ ≤ (2 * Real.exp 2 * M)^2 := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) hV 2
      _ = _ := by rw [hex]; ring
