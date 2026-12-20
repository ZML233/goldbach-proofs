import Mathlib

theorem Conjectures.Goldbach.Hpz45vMedian : (by
  classical
  exact
    ∀ (I : Finset ℕ) (p : ℕ → ℚ) (c : ℚ),
      2 * (I.filter (fun i => c < p i)).card ≤ I.card →
      2 * (I.filter (fun i => p i < c)).card ≤ I.card →
      let ok := fun b : ℕ → ℚ => (∑ i ∈ I, b i) = 0 ∧ (∀ i ∈ I, |b i| ≤ 1)
      let V := ∑ i ∈ I, |p i - c|
      (∃ b : ℕ → ℚ, ok b ∧ (∑ i ∈ I, b i * p i) = V) ∧
      ∀ b : ℕ → ℚ, ok b → |∑ i ∈ I, b i * p i| ≤ V) := by
  classical
  intro I p c hr hl ok V
  let r : ℚ := (I.filter (fun i => c < p i)).card
  let l : ℚ := (I.filter (fun i => p i < c)).card
  let e : ℚ := (I.filter (fun i => p i = c)).card
  have hcount (A : ℕ → Prop) [DecidablePred A] (v : ℚ) :
      (∑ i ∈ I, if A i then v else 0) = ((I.filter A).card : ℚ) * v := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hpart : r+l+e = (I.card : ℚ) := by
    calc
      _ = ∑ i ∈ I, (((if c < p i then 1 else 0) : ℚ) +
          (if p i < c then 1 else 0) + (if p i = c then 1 else 0)) := by
        simp only [Finset.sum_add_distrib, hcount, mul_one, r,l,e]
      _ = ∑ _i ∈ I, (1 : ℚ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rcases lt_trichotomy (p i) c with h | h | h
        · simp [h, not_lt_of_ge h.le, ne_of_lt h]
        · simp [h]
        · simp [h, not_lt_of_ge h.le, ne_of_gt h]
      _ = _ := by simp
  have hr' : 2*r ≤ (I.card : ℚ) := by
    dsimp [r]
    exact_mod_cast hr
  have hl' : 2*l ≤ (I.card : ℚ) := by
    dsimp [l]
    exact_mod_cast hl
  have he₀ : 0 ≤ e := by dsimp [e]; positivity
  have hrl : |l-r| ≤ e := abs_le.mpr ⟨by linarith, by linarith⟩
  let t := if e = 0 then 0 else (l-r)/e
  have hte : e*t = l-r := by
    by_cases h : e = 0
    · dsimp only [t]
      rw [if_pos h, mul_zero]
      obtain ⟨h1,h2⟩ := abs_le.mp hrl
      linarith
    · dsimp only [t]
      rw [if_neg h]
      field_simp
  have ht : |t| ≤ 1 := by
    by_cases h : e = 0
    · simp [t,h]
    · have he : 0 < e := lt_of_le_of_ne he₀ (Ne.symm h)
      dsimp only [t]
      rw [if_neg h, abs_div, abs_of_pos he]
      apply (div_le_iff₀ he).mpr
      simpa using hrl
  let b (i : ℕ) :=
    ((if c < p i then 1 else 0) : ℚ) - (if p i < c then 1 else 0) +
      (if p i = c then t else 0)
  have hb₀ : (∑ i ∈ I, b i) = 0 := by
    simp only [b, Finset.sum_add_distrib, Finset.sum_sub_distrib, hcount, mul_one]
    change r - l + e*t = 0
    rw [hte]
    ring
  have hb₁ (i : ℕ) : |b i| ≤ 1 := by
    rcases lt_trichotomy (p i) c with h | h | h
    · simp [b,h,not_lt_of_ge h.le,ne_of_lt h]
    · simpa [b,h] using ht
    · simp [b,h,not_lt_of_ge h.le,ne_of_gt h]
  have hterm (i : ℕ) : b i * (p i - c) = |p i - c| := by
    rcases lt_trichotomy (p i) c with h | h | h
    · simp [b,h,not_lt_of_ge h.le,ne_of_lt h,abs_of_neg (sub_neg.mpr h)]
    · simp [h]
    · simp [b,h,not_lt_of_ge h.le,ne_of_gt h,abs_of_pos (sub_pos.mpr h)]
  have hcenter (d : ℕ → ℚ) (hd : (∑ i ∈ I, d i) = 0) :
      (∑ i ∈ I, d i * p i) = ∑ i ∈ I, d i * (p i-c) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hd, zero_mul, sub_zero]
  constructor
  · refine ⟨b,⟨hb₀,fun i _ => hb₁ i⟩,?_⟩
    rw [hcenter b hb₀]
    exact Finset.sum_congr rfl fun i _ => hterm i
  · intro d hd
    rw [hcenter d hd.1]
    calc
      _ ≤ ∑ i ∈ I, |d i * (p i-c)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ V := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [abs_mul]
        simpa using mul_le_mul_of_nonneg_right (hd.2 i hi) (abs_nonneg (p i-c))

