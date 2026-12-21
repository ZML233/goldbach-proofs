import Conjectures.Cuts.Refuteeb242ecbb893237ea6fd066e.A17Base

noncomputable section
open Finset
open scoped ComplexConjugate
open V17 (grid e grid_sum_e grid_card)

namespace Am16.Bessel

private lemma e_mul (x y : ℝ) : e x * e y = e (x + y) := by
  simp only [e, Complex.ofReal_add, mul_add, Complex.exp_add]

private lemma e_unit (x : ℝ) : ‖e x‖ = 1 := Complex.norm_exp_I_mul_ofReal x

private lemma e_lip (x y : ℝ) : ‖e x - e y‖ ≤ |x - y| := by
  rw [show e x - e y = (e (x - y) - 1) * e y by
        rw [sub_mul, e_mul, sub_add_cancel, one_mul],
      norm_mul, e_unit, mul_one, ← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

private lemma orth {M : ℕ} {r s : ℤ} (hr : r ∈ grid M) (hs : s ∈ grid M) :
    (∑ l ∈ grid M, e (l * (2 * Real.pi * r / M)) *
        conj (e (l * (2 * Real.pi * s / M)))) =
      if r = s then (M : ℂ) else 0 := by
  have hk : |r - s| < (M : ℤ) := by
    rw [grid, mem_Ico] at hr hs
    rw [abs_lt]
    omega
  have he := grid_sum_e hk
  simp only [sub_eq_zero] at he
  rw [← he]
  refine sum_congr rfl ?_
  intro l _
  have hc (t : ℝ) : conj (e t) = e (-t) := by simp [e, ← Complex.exp_conj]
  rw [hc, e_mul, Int.cast_sub]
  congr 1
  ring

theorem grid_parseval (M : ℕ) (w : ℤ → ℂ) :
    ∑ l ∈ grid M, ‖∑ r ∈ grid M, e (l * (2 * Real.pi * r / M)) * w r‖^2 =
      (M : ℝ) * ∑ r ∈ grid M, ‖w r‖^2 := by
  have hsq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := by
    rw [Complex.mul_conj, Complex.sq_norm]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_sum, Complex.ofReal_natCast]
  simp_rw [hsq, map_sum, sum_mul]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl ?_
  intro r hr
  simp_rw [mul_sum]
  rw [sum_comm, sum_eq_single_of_mem r hr]
  · simp only [map_mul, show ∀ t : ℝ, e t * w r * (conj (e t) * conj (w r)) =
        e t * conj (e t) * (w r * conj (w r)) from fun _ => by ring]
    rw [← sum_mul, orth hr hr, ite_eq_left rfl]
  · intro s hs hne
    simp only [map_mul, show ∀ x y : ℝ, e x * w r * (conj (e y) * conj (w s)) =
        e x * conj (e y) * (w r * conj (w s)) from fun _ _ => by ring]
    rw [← sum_mul, orth hr hs, ite_eq_right (Ne.symm hne), zero_mul]

theorem grid_bessel {m M : ℕ} (_hm : m ≠ 0) (hM : 9 * m < M) (w : ℤ → ℂ) :
    ∑ l ∈ range m, ‖∑ r ∈ grid M, e (l * (2 * Real.pi * r / M)) * w r‖^2 ≤
      (M : ℝ) * ∑ r ∈ grid M, ‖w r‖^2 := by
  let S := (range m).image (fun n : ℕ => (n : ℤ))
  have hS : S ⊆ grid M := by
    intro l hl
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hl
    rw [mem_range] at hn
    rw [grid, mem_Ico]
    omega
  rw [← grid_parseval]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => sq_nonneg _))
  unfold S
  rw [sum_image]
  · simp only [Int.cast_natCast, le_refl]
  · intro a _ b _ hab
    exact Int.ofNat_injective hab

/-- Transfer a uniform error estimate to energy. The mass envelope can depend on
the sample, so its cellwise second moments suffice after integration. -/
theorem energy_of_approx {m M : ℕ} (hm : m ≠ 0) (hM : 9 * m < M)
    (hscale : m^3 ≤ M^2) (U : ℕ → ℂ) (w : ℤ → ℂ) (b : ℤ → ℝ)
    (hw : ∀ r ∈ grid M, ‖w r‖ ≤ b r)
    (hU : ∀ l ∈ range m,
      ‖U l - ∑ r ∈ grid M, e (l * (2 * Real.pi * r / M)) * w r‖ ≤
        (9 * (m : ℝ) / M) * ∑ r ∈ grid M, b r) :
    ∑ l ∈ range m, ‖U l‖^2 ≤ 164 * M * ∑ r ∈ grid M, (b r)^2 := by
  let V (l : ℕ) := ∑ r ∈ grid M, e (l * (2 * Real.pi * r / M)) * w r
  let D := 9 * (m : ℝ) / M
  let S := ∑ r ∈ grid M, b r
  let T := ∑ r ∈ grid M, (b r)^2
  have hT : 0 ≤ T := sum_nonneg fun _ _ => sq_nonneg _
  have hV : ∑ l ∈ range m, ‖V l‖^2 ≤ M * T := by
    refine (grid_bessel hm hM w).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    exact sum_le_sum fun r hr => pow_le_pow_left₀ (norm_nonneg _) (hw r hr) 2
  have hS : S^2 ≤ (M : ℝ) * T := by
    simpa [S, T, grid_card] using
      (sum_mul_sq_le_sq_mul_sq (grid M) (fun _ => (1 : ℝ)) b)
  have hMp : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hD : (m : ℝ) * D^2 ≤ 81 := by
    have hh : (m : ℝ)^3 ≤ M^2 := by exact_mod_cast hscale
    unfold D
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  have herr : (m : ℝ) * (D * S)^2 ≤ 81 * (M * T) := by
    rw [mul_pow, ← mul_assoc]
    exact mul_le_mul hD hS (sq_nonneg _) (by norm_num)
  calc
    _ ≤ ∑ l ∈ range m, (2 * ‖V l‖^2 + 2 * (D * S)^2) := by
      refine sum_le_sum fun l hl => ?_
      have hu : ‖U l‖ ≤ D * S + ‖V l‖ := by
        have aux : ‖U l - V l + V l‖ ≤ D * S + ‖V l‖ :=
          norm_add_le_of_le (hU l hl) le_rfl
        simpa only [sub_add_cancel] using aux
      nlinarith [sq_nonneg (D * S - ‖V l‖), pow_le_pow_left₀ (norm_nonneg _) hu 2]
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
      change _ ≤ 164 * M * T
      linarith

/-- A per-cell mass cap, in the same normalization as the local zero counts. -/
theorem mass_cap {M : ℕ} (hM : 0 < M) (b : ℤ → ℝ) (H : ℝ)
    (hb : ∀ r ∈ grid M, 0 ≤ b r ∧ b r ≤ H / M) :
    164 * (M : ℝ) * ∑ r ∈ grid M, b r ^ 2 ≤ 164 * H^2 := by
  have hMp : (0 : ℝ) < M := by positivity
  calc
    _ ≤ 164 * (M : ℝ) * ∑ _r ∈ grid M, (H / M)^2 := by
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun r hr =>
        pow_le_pow_left₀ (hb r hr).1 (hb r hr).2 2) (by positivity)
    _ = _ := by
      rw [sum_const, grid_card, nsmul_eq_mul]
      field_simp

/-- Cell r is the half-open interval starting at c + 20πr/M. -/
def cell (M : ℕ) (c x : ℝ) : ℤ := ⌊(x - c) * M / (20 * Real.pi)⌋

lemma cell_interval {M : ℕ} (hM : 0 < M) (c x : ℝ) (r : ℤ) :
    cell M c x = r ↔
      c + 20 * Real.pi * r / M ≤ x ∧ x < c + 20 * Real.pi * ((r : ℝ) + 1) / M := by
  have hp := Real.pi_pos
  have hm : 0 < (M : ℝ) := by positivity
  rw [cell, Int.floor_eq_iff, le_div_iff₀ (by positivity), div_lt_iff₀ (by positivity),
    ← le_sub_iff_add_le', div_le_iff₀ hm, ← sub_lt_iff_lt_add', lt_div_iff₀ hm]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

lemma cell_mem {M : ℕ} (hM : 3 ≤ M) {c x : ℝ} (hx : |x - c| ≤ 6) :
    cell M c x ∈ grid M := by
  have hMp : 0 < (M : ℝ) := by positivity
  have hp := Real.pi_gt_three
  have hlo := mul_le_mul_of_nonneg_right (abs_le.mp hx).1 hMp.le
  have hhi := mul_le_mul_of_nonneg_right (abs_le.mp hx).2 hMp.le
  have ⟨h₁, h₂⟩ := (cell_interval (by omega : 0 < M) c x (cell M c x)).mp rfl
  rw [← le_sub_iff_add_le', div_le_iff₀ hMp] at h₁
  rw [← sub_lt_iff_lt_add', lt_div_iff₀ hMp] at h₂
  have ha : 10 * (cell M c x : ℝ) ≤ (M : ℝ) := by
    by_contra! h
    nlinarith
  have hb : -(M : ℝ) < 10 * ((cell M c x : ℝ) + 1) := by
    by_contra! h
    nlinarith
  have ha' : 10 * cell M c x ≤ (M : ℤ) := by exact_mod_cast ha
  have hb' : -(M : ℤ) < 10 * (cell M c x + 1) := by exact_mod_cast hb
  rw [grid, mem_Ico]
  omega

lemma phase_freeze {M m l : ℕ} (hM : 0 < M) (hl : l ∈ range m) (c x : ℝ) :
    ‖e (l * ((x - c) / 10)) - e (l * (2 * Real.pi * cell M c x / M))‖ ≤
      8 * (m : ℝ) / M := by
  have hMp : 0 < (M : ℝ) := by positivity
  have ⟨h₁, h₂⟩ := (cell_interval hM c x (cell M c x)).mp rfl
  rw [← le_sub_iff_add_le', div_le_iff₀ hMp] at h₁
  rw [← sub_lt_iff_lt_add', lt_div_iff₀ hMp] at h₂
  have hd : |(x - c) / 10 - 2 * Real.pi * cell M c x / M| ≤ 8 / (M : ℝ) := by
    rw [abs_le]
    constructor <;> field_simp <;> linarith [Real.pi_lt_four]
  refine (e_lip _ _).trans ?_
  rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg l : (0:ℝ) ≤ l)]
  have hl' : (l : ℝ) ≤ m := by exact_mod_cast (mem_range.mp hl).le
  exact (mul_le_mul hl' hd (abs_nonneg _) (Nat.cast_nonneg _)).trans_eq (by ring)

variable {ι : Type*}

/-- Mass in cell r. Weights can include multiplicities and absolute constants. -/
def cellMass (M : ℕ) (c : ℝ) (s : Finset ι) (x b : ι → ℝ) (r : ℤ) : ℝ :=
  ∑ i ∈ s with cell M c (x i) = r, b i

private lemma item_error {m M l : ℕ} (hM : 0 < M) (hl : l ∈ range m) (c x b : ℝ)
    (A a : ℂ) (ha : ‖a‖ ≤ b) (hA : ‖A - a‖ ≤ m / (M : ℝ) * b) :
    ‖e (l * ((x - c) / 10)) * A - e (l * (2 * Real.pi * cell M c x / M)) * a‖ ≤
      (9 * (m : ℝ) / M) * b := by
  let t := e (l * ((x - c) / 10))
  let u := e (l * (2 * Real.pi * cell M c x / M))
  change ‖t * A - u * a‖ ≤ _
  rw [show t * A - u * a = t * (A - a) + (t - u) * a by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, show ‖t‖ = 1 from e_unit _, one_mul]
  have ht : ‖t - u‖ * ‖a‖ ≤ 8 * (m : ℝ) / M * b :=
    mul_le_mul (phase_freeze hM hl c x) ha (norm_nonneg _) (by positivity)
  exact (add_le_add hA ht).trans_eq (by ring)

/-- Energy on a window of radius 6. The slowly varying amplitude A can contain
a frequency-dependent vertical cutoff, with a fixed comparison amplitude a. -/
theorem window_energy {m M : ℕ} (hm : m ≠ 0) (hM : 9 * m < M)
    (hscale : m^3 ≤ M^2) (c : ℝ) (s : Finset ι) (x b : ι → ℝ)
    (A : ℕ → ι → ℂ) (a : ι → ℂ)
    (hx : ∀ i ∈ s, |x i - c| ≤ 6)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ b i)
    (hA : ∀ l ∈ range m, ∀ i ∈ s, ‖A l i - a i‖ ≤ (m : ℝ) / M * b i) :
    ∑ l ∈ range m, ‖∑ i ∈ s, e ((l : ℝ) / 10 * x i) * A l i‖^2 ≤
      164 * M * ∑ r ∈ grid M, (cellMass M c s x b r)^2 := by
  let f (i : ι) := cell M c (x i)
  have hf : ∀ i ∈ s, f i ∈ grid M := fun i hi => cell_mem (by omega) (hx i hi)
  let w (r : ℤ) := ∑ i ∈ s with f i = r, a i
  let U (l : ℕ) := ∑ i ∈ s, e (l * ((x i - c) / 10)) * A l i
  have hU (l : ℕ) : ‖∑ i ∈ s, e ((l : ℝ) / 10 * x i) * A l i‖ = ‖U l‖ := by
    have heq : (∑ i ∈ s, e ((l : ℝ) / 10 * x i) * A l i) = e (l * (c / 10)) * U l := by
      unfold U
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [← mul_assoc, e_mul]
      congr 2
      ring
    rw [heq, norm_mul, e_unit, one_mul]
  simp_rw [hU]
  apply energy_of_approx hm hM hscale U w
  · intro r _
    exact (norm_sum_le _ _).trans (sum_le_sum fun i hi => ha i (mem_filter.mp hi).1)
  intro l hl
  let E (r : ℤ) := e (l * (2 * Real.pi * r / M))
  have heq : (∑ r ∈ grid M, E r * w r) = ∑ i ∈ s, E (f i) * a i := by
    rw [← sum_fiberwise_of_maps_to hf (fun i => E (f i) * a i)]
    refine sum_congr rfl fun r _ => ?_
    unfold w
    rw [mul_sum]
    exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
  have hmass : ∑ r ∈ grid M, cellMass M c s x b r = ∑ i ∈ s, b i :=
    sum_fiberwise_of_maps_to hf b
  change ‖U l - ∑ r ∈ grid M, E r * w r‖ ≤ _
  unfold U
  rw [heq, hmass, ← sum_sub_distrib, mul_sum]
  exact (norm_sum_le _ _).trans (sum_le_sum fun i hi =>
    item_error (by omega : 0 < M) hl c (x i) (b i) (A l i) (a i) (ha i hi) (hA l hl i hi))

theorem window_energy_cap {m M : ℕ} (hm : m ≠ 0) (hM : 9 * m < M)
    (hscale : m^3 ≤ M^2) (c H : ℝ) (s : Finset ι) (x b : ι → ℝ)
    (A : ℕ → ι → ℂ) (a : ι → ℂ)
    (hx : ∀ i ∈ s, |x i - c| ≤ 6)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ b i)
    (hA : ∀ l ∈ range m, ∀ i ∈ s, ‖A l i - a i‖ ≤ (m : ℝ) / M * b i)
    (hb : ∀ r ∈ grid M, cellMass M c s x b r ≤ H / M) :
    ∑ l ∈ range m, ‖∑ i ∈ s, e ((l : ℝ) / 10 * x i) * A l i‖^2 ≤ 164 * H^2 := by
  refine (window_energy hm hM hscale c s x b A a hx ha hA).trans
    (mass_cap (by omega) _ H fun r hr => ⟨?_, hb r hr⟩)
  exact sum_nonneg fun i hi => (norm_nonneg _).trans (ha i (mem_filter.mp hi).1)

/-- Frequency range up through 2N² for the AM16 normalization h = N^10 log 2.
In particular one may choose the least M with N^20 ≤ M³. -/
theorem scales {N M : ℕ} (hN : 3 ≤ N) (hM : N^20 ≤ M^3) :
    2 * N^2 + 1 ≠ 0 ∧ 9 * (2 * N^2 + 1) < M ∧ (2 * N^2 + 1)^3 ≤ M^2 := by
  have hn : 0 < N := by omega
  have h : N^6 ≤ M := by
    apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right hn (by decide : 6 * 3 ≤ 20)).trans hM
  have h₂ := Nat.pow_le_pow_left hN 2
  have h₄ := Nat.pow_le_pow_left hN 4
  have h₆ := Nat.pow_le_pow_left hN 6
  have hm : 2 * N^2 + 1 ≤ 3 * N^2 := by omega
  refine ⟨by omega, ?_, ?_⟩
  · calc
      _ ≤ 9 * (3 * N^2) := Nat.mul_le_mul_left _ hm
      _ = 27 * N^2 := by ring
      _ < N^4 * N^2 := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      _ = N^6 := by ring
      _ ≤ M := h
  · calc
      _ ≤ (3 * N^2)^3 := Nat.pow_le_pow_left hm _
      _ = 27 * N^6 := by ring
      _ ≤ N^6 * N^6 := Nat.mul_le_mul_right _ (by omega)
      _ = (N^6)^2 := by ring
      _ ≤ M^2 := Nat.pow_le_pow_left h _

open MeasureTheory in
/-- The left side may already include subtraction of the nonnegative diagonal.
Only the cell masses require second-moment bounds. -/
theorem integral_energy {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {M : ℕ} (hM : 0 < M) (H : ℝ) (U : Ω → ℝ) (b : ℤ → Ω → ℝ)
    (hi : Integrable U μ) (hb : ∀ r ∈ grid M, Integrable (fun x => (b r x)^2) μ)
    (hp : ∀ᵐ x ∂μ, U x ≤ 164 * M * ∑ r ∈ grid M, (b r x)^2)
    (he : ∀ r ∈ grid M, (∫ x, (b r x)^2 ∂μ) ≤ (H / M)^2) :
    (∫ x, U x ∂μ) ≤ 164 * H^2 := by
  have hMp : 0 < (M : ℝ) := by positivity
  have hsum := integrable_finsetSum (grid M) (f := fun r x => (b r x)^2) hb
  refine (integral_mono_ae hi (hsum.const_mul (164 * (M : ℝ))) hp).trans ?_
  rw [integral_const_mul, integral_finsetSum (grid M) (f := fun r x => (b r x)^2) hb]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum he) (by positivity : 0 ≤ 164 * (M : ℝ))).trans ?_
  rw [sum_const, grid_card, nsmul_eq_mul]
  exact le_of_eq (by field_simp)

end Am16.Bessel
end
