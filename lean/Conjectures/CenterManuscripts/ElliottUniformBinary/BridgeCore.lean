import Mathlib
import Conjectures.CenterManuscripts.ElliottUniformBinary.M_AllScalesEPSElliott__Stage2Elliott__MainTheorem
import Conjectures.CenterManuscripts.ElliottUniformBinary.M_AllScalesEPSElliott__Stage2Elliott__FixedRate

open Real Finset

noncomputable section

namespace ElliottFinalBridge

private lemma cpow_eq_archPhase (t : ℝ) (p : ℕ) (hp : p ≠ 0) :
    ((p : ℂ) ^ (Complex.I * (t : ℂ))) = Complex.exp ((t * Real.log (p : ℝ) : ℝ) * Complex.I) := by
  have hpos : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast Nat.cast_ne_zero.mpr hp
  rw [Complex.cpow_def_of_ne_zero hpC]
  have hlog : Complex.log (p : ℂ) = ((Real.log (p : ℝ) : ℝ) : ℂ) := (Complex.ofReal_log hpos).symm
  rw [hlog]
  congr 1
  push_cast
  ring

def goldM (f : ℕ → ℂ) (X : ℝ) : ℝ :=
  sInf {y : ℝ | ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ Real.log (2 * X ^ 2) ^ (1 / 125 : ℝ) ∧ ∃ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ X ^ 2 ∧ y = ∑ p ∈ (Finset.Icc 1 ⌊X / 2⌋₊).filter Nat.Prime, (1 - (f p * star (χ (p : ZMod q) * (p : ℂ) ^ (Complex.I * t))).re) / p}

def goldF (f g : ℕ → ℂ) (X : ℝ) (h l : ℕ) (b : ℤ) : ℝ :=
  ‖∑ n ∈ (Finset.Icc 1 ⌊X⌋₊).filter (fun n : ℕ => (l : ℤ) ∣ (n : ℤ) - b), f n * g (n + h)‖ / X

def goldOk (f : ℕ → ℂ) : Prop :=
  (∀ n, 0 < n → ‖f n‖ ≤ 1) ∧ ∀ m n : ℕ, 0 < m → 0 < n → m.Coprime n → f (m * n) = f m * f n

def goldE (A : ℝ) (f : ℕ → ℂ) (X y : ℝ) : ℝ :=
  Real.exp (-y * goldM f X / 40) + Real.log X ^ (-y / A)

lemma m_eq (f : ℕ → ℂ) (X : ℝ) : goldM f X = AllScalesEPSElliott.elliottMStar f X := by
  unfold goldM AllScalesEPSElliott.elliottMStar AllScalesEPSElliott.squaredDistance AllScalesEPSElliott.twistedChar AllScalesEPSElliott.archPhase
  apply congrArg (sInf : Set ℝ → ℝ)
  ext y
  constructor
  · rintro ⟨q, hq, hqle, χ, t, ht, rfl⟩
    refine ⟨q, by omega, hqle, χ, t, ht, ?_⟩
    rw [Nat.primesLE_eq_filter_Icc_one]
    apply Finset.sum_congr rfl
    intro p hp
    have hp0 : p ≠ 0 := by
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
      omega
    rw [cpow_eq_archPhase t p hp0]
  · rintro ⟨q, hq, hqle, χ, t, ht, rfl⟩
    refine ⟨q, by omega, hqle, χ, t, ht, ?_⟩
    rw [Nat.primesLE_eq_filter_Icc_one]
    apply Finset.sum_congr rfl
    intro p hp
    have hp0 : p ≠ 0 := by
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
      omega
    rw [cpow_eq_archPhase t p hp0]

lemma f_eq (f g : ℕ → ℂ) (X : ℝ) (h l : ℕ) (b : ℤ) :
    goldF f g X h l b = (1 / X) * ‖AllScalesEPSElliott.elliottProgressionSum f g X h l b‖ := by
  unfold goldF AllScalesEPSElliott.elliottProgressionSum
  rw [one_div, inv_mul_eq_div]
  congr 2
  rw [← Finset.sum_filter]
  congr 1
  ext n
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hn, hdvd⟩
    refine ⟨hn, ?_⟩
    rw [Int.modEq_iff_dvd]
    exact dvd_sub_comm.mp hdvd
  · rintro ⟨hn, hmod⟩
    refine ⟨hn, ?_⟩
    rw [Int.modEq_iff_dvd] at hmod
    exact dvd_sub_comm.mp hmod

lemma ok_split {f : ℕ → ℂ} (hf : goldOk f) :
    AllScalesEPSElliott.IsOneBoundedMultiplicative f ∨ (∀ n, 0 < n → f n = 0) := by
  by_cases h1 : f 1 = 1
  · left; exact ⟨h1, hf.1, hf.2⟩
  · right
    have h11 := hf.2 1 1 (by omega) (by omega) (by decide)
    simp only [one_mul] at h11
    have hf1 : f 1 = 0 := by
      have : f 1 * (f 1 - 1) = 0 := by linear_combination -h11
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · exact absurd (sub_eq_zero.mp h) h1
    intro n hn
    have hn' := hf.2 1 n (by omega) hn (Nat.coprime_one_left n)
    simpa [one_mul, hf1] using hn'

lemma sum_zero_f {f g : ℕ → ℂ} {X : ℝ} {h l : ℕ} {b : ℤ} (hf : ∀ n, 0 < n → f n = 0) :
    AllScalesEPSElliott.elliottProgressionSum f g X h l b = 0 := by
  unfold AllScalesEPSElliott.elliottProgressionSum
  apply Finset.sum_eq_zero
  intro n hn
  have hn0 : 0 < n := (Finset.mem_Icc.mp hn).1
  split
  · rw [hf n hn0, zero_mul]
  · rfl

lemma sum_zero_g {f g : ℕ → ℂ} {X : ℝ} {h l : ℕ} {b : ℤ} (hg : ∀ n, 0 < n → g n = 0) :
    AllScalesEPSElliott.elliottProgressionSum f g X h l b = 0 := by
  unfold AllScalesEPSElliott.elliottProgressionSum
  apply Finset.sum_eq_zero
  intro n hn
  have hnh : 0 < n + h := Nat.add_pos_left (Finset.mem_Icc.mp hn).1 h
  split
  · rw [hg (n + h) hnh, mul_zero]
  · rfl

lemma master_proof {A u C : ℝ} (hA : 1000 ≤ A) (hu : 0 < u) (hule : u ≤ 1/100) (hC : 0 < C)
    (rate : AllScalesEPSElliott.ElliottUnnormalizedRate A u C) :
    ∀ X : ℝ, 3 ≤ X → ∀ f g : ℕ → ℂ, goldOk f → goldOk g →
    ∀ (h l : ℕ) (b : ℤ), 1 ≤ h → 1 ≤ l →
    let L := min (Real.log X ^ (1/A)) (Real.exp (goldM f X/40))
    ((h:ℝ) ≤ L ^ (1/100:ℝ) → goldF f g X h l b ≤ C * goldE A f X u ∧ ∀ σ : ℝ, 0 ≤ σ → σ ≤ u → (l:ℝ) ≤ L^σ → (l:ℝ) * goldF f g X h l b ≤ C * goldE A f X (u-σ)) ∧
    (l:ℝ) * goldF f g X h l b ≤ l * (C + h) * goldE A f X (u/2) := by
  intro X hX f g hf hg h l b hh hl L
  have hA' : (1 : ℝ) ≤ A := by linarith
  have hXpos : (0 : ℝ) < X := by linarith
  have hX1 : (1 : ℝ) < X := by linarith
  have hlogX : (0 : ℝ) ≤ Real.log X := Real.log_nonneg (by linarith)
  have hC0 : (0 : ℝ) ≤ C := hC.le
  have hL_eq : L = AllScalesEPSElliott.elliottScaleL A (1 / 40) f X := by
    show min (Real.log X ^ (1/A)) (Real.exp (goldM f X/40)) = _
    rw [m_eq f X]
    unfold AllScalesEPSElliott.elliottScaleL
    congr 1
    congr 2
    ring
  have hL1 : (1 : ℝ) ≤ L := by
    rw [hL_eq]
    exact (AllScalesEPSElliott.elliott_scale_range hX hA' (by norm_num : (0:ℝ) ≤ 1/40) (fun p hp => hf.1 p hp.pos)).1
  have hLp : (0 : ℝ) < L := lt_of_lt_of_le zero_lt_one hL1
  have hLpow_le : ∀ γ : ℝ, 0 ≤ γ → L ^ (-γ) ≤ goldE A f X γ := by
    intro γ hγ
    have hs := AllScalesEPSElliott.elliott_scale_rhs (A := A) (κ := (1/40 : ℝ)) (γ := γ) (f := f) hX1 hγ
    rw [← hL_eq] at hs
    have heq : goldE A f X γ = Real.exp (-(1/40) * γ * AllScalesEPSElliott.elliottMStar f X) + Real.log X ^ (-γ / A) := by
      unfold goldE
      rw [m_eq f X]
      congr 1 <;> ring
    rw [heq]
    exact hs
  have hnonnegE : ∀ γ : ℝ, 0 ≤ goldE A f X γ := by
    intro γ
    unfold goldE
    exact add_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hlogX _)
  constructor
  · intro hcap
    constructor
    · rw [f_eq]
      have hstepE := mul_le_mul_of_nonneg_left (hLpow_le u hu.le) hC0
      rcases ok_split hf with hf' | hfz
      · rcases ok_split hg with hg' | hgz
        · have r1 := rate X hX f g hf' hg' h l b hh (by rw [← hL_eq]; exact hcap) hl
          rw [← hL_eq] at r1
          exact r1.trans hstepE
        · have hz := sum_zero_g (f := f) (g := g) (X := X) (h := h) (l := l) (b := b) hgz
          rw [hz, norm_zero, mul_zero]
          exact mul_nonneg hC0 (hnonnegE u)
      · have hz := sum_zero_f (g := g) (X := X) (h := h) (l := l) (b := b) hfz
        rw [hz, norm_zero, mul_zero]
        exact mul_nonneg hC0 (hnonnegE u)
    · intro σ hσ0 hσu hlL
      rw [f_eq]
      have hl0 : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
      rcases ok_split hf with hf' | hfz
      · rcases ok_split hg with hg' | hgz
        · have r1 := rate X hX f g hf' hg' h l b hh (by rw [← hL_eq]; exact hcap) hl
          rw [← hL_eq] at r1
          have hmul := mul_le_mul hlL r1 (by positivity : (0:ℝ) ≤ (1 / X) * ‖AllScalesEPSElliott.elliottProgressionSum f g X h l b‖) (Real.rpow_nonneg hLp.le σ)
          have hstep2 : L ^ σ * (C * L ^ (-u)) = C * L ^ (-(u - σ)) := by
            rw [← mul_assoc, mul_comm (L ^ σ) C, mul_assoc, ← Real.rpow_add hLp]
            congr 2; ring
          rw [hstep2] at hmul
          have hstep3 := mul_le_mul_of_nonneg_left (hLpow_le (u - σ) (by linarith)) hC0
          exact hmul.trans hstep3
        · have hz := sum_zero_g (f := f) (g := g) (X := X) (h := h) (l := l) (b := b) hgz
          rw [hz, norm_zero, mul_zero, mul_zero]
          exact mul_nonneg hC0 (hnonnegE (u - σ))
      · have hz := sum_zero_f (g := g) (X := X) (h := h) (l := l) (b := b) hfz
        rw [hz, norm_zero, mul_zero, mul_zero]
        exact mul_nonneg hC0 (hnonnegE (u - σ))
  · rw [f_eq]
    have hl0 : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
    have hCCh : (0 : ℝ) ≤ C + (h:ℝ) := by positivity
    rcases ok_split hf with hf' | hfz
    · rcases ok_split hg with hg' | hgz
      · have hbase : (1 / X) * ‖AllScalesEPSElliott.elliottProgressionSum f g X h l b‖ ≤ (C + (h:ℝ)) * (L ^ (-(u/2))) := by
          by_cases hok : (h:ℝ) ≤ L ^ (1 / 100 : ℝ)
          · have r1 := rate X hX f g hf' hg' h l b hh (by rw [← hL_eq]; exact hok) hl
            rw [← hL_eq] at r1
            have hpow : L ^ (-u) ≤ L ^ (-(u/2)) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
            calc
              (1 / X) * ‖AllScalesEPSElliott.elliottProgressionSum f g X h l b‖ ≤ C * L ^ (-u) := r1
              _ ≤ (C + (h:ℝ)) * L ^ (-(u/2)) := by
                  apply mul_le_mul (by have := Nat.cast_nonneg (α := ℝ) h; linarith) hpow (Real.rpow_nonneg hLp.le _) (by have := Nat.cast_nonneg (α := ℝ) h; linarith)
          · have hb := (AllScalesEPSElliott.elliottProgressionSum_norm_bounds hf' hg' X h l b).1
            have hsum : (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ‖f n‖) ≤ X := by
              refine (Finset.sum_le_sum (fun n hn => hf.1 n (Finset.mem_Icc.mp hn).1)).trans ?_
              simpa [Nat.card_Icc] using Nat.floor_le hXpos.le
            have hunit : (1 / X) * ‖AllScalesEPSElliott.elliottProgressionSum f g X h l b‖ ≤ 1 := by
              rw [one_div, inv_mul_eq_div, div_le_one hXpos]
              linarith
            have hpow : L ^ (u/2) ≤ L ^ (1 / 100 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
            have hpos : (0 : ℝ) < L ^ (u/2) := Real.rpow_pos_of_pos hLp _
            have hlt : L ^ (u/2) ≤ C + (h:ℝ) := by linarith
            calc
              (1 / X) * ‖AllScalesEPSElliott.elliottProgressionSum f g X h l b‖ ≤ 1 := hunit
              _ ≤ (L ^ (u/2))⁻¹ * (C + (h:ℝ)) := by
                  rw [inv_mul_eq_div, le_div_iff₀ hpos, one_mul]
                  exact hlt
              _ = (C + (h:ℝ)) * L ^ (-(u/2)) := by rw [Real.rpow_neg hLp.le]; ring
        calc
          (l : ℝ) * ((1 / X) * ‖AllScalesEPSElliott.elliottProgressionSum f g X h l b‖)
              ≤ (l : ℝ) * ((C + (h:ℝ)) * L ^ (-(u/2))) := mul_le_mul_of_nonneg_left hbase hl0
          _ ≤ (l : ℝ) * ((C + (h:ℝ)) * goldE A f X (u/2)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hLpow_le (u/2) (by linarith)) hCCh) hl0
          _ = (l : ℝ) * (C + (h:ℝ)) * goldE A f X (u/2) := by ring
      · have hz := sum_zero_g (f := f) (g := g) (X := X) (h := h) (l := l) (b := b) hgz
        rw [hz, norm_zero, mul_zero, mul_zero]
        exact mul_nonneg (mul_nonneg hl0 hCCh) (hnonnegE (u/2))
    · have hz := sum_zero_f (g := g) (X := X) (h := h) (l := l) (b := b) hfz
      rw [hz, norm_zero, mul_zero, mul_zero]
      exact mul_nonneg (mul_nonneg hl0 hCCh) (hnonnegE (u/2))

end ElliottFinalBridge

end
