import Conjectures.Erdos.P451.Defs

/- Erdős 451. Support of the fourth power kernel.
   The smoothing strategy follows Henriksson (2026), section 3,
   https://zenodo.org/records/25166155, as described in P451Defs.
   We use additive character orthogonality at each residue. -/

noncomputable section
namespace Erdos451
open Filter Finset Real

private lemma support_wave_int {p : ℕ} [NeZero p] (a : ℤ) :
    wave ((a : ℝ) / p) = ZMod.stdAddChar (a : ZMod p) := by
  rw [wave, ZMod.stdAddChar_coe]
  push_cast
  congr 1
  ring

private lemma support_wave_pos {p : ℕ} [NeZero p] (h : ZMod p) (t : ℕ) :
    wave ((h.valMinAbs : ℝ) * t / p) = ZMod.stdAddChar ((t : ZMod p) * h) := by
  simpa only [Int.cast_mul, Int.cast_natCast, ZMod.coe_valMinAbs, mul_comm (t : ℝ)]
    using support_wave_int (p := p) ((t : ℤ) * h.valMinAbs)

private lemma support_wave_neg {p : ℕ} [NeZero p] (h : ZMod p) (j : ℕ) :
    wave (-((h.valMinAbs : ℝ) * j / p)) = ZMod.stdAddChar (-((j : ZMod p) * h)) := by
  simpa only [Int.cast_neg, Int.cast_mul, Int.cast_natCast, ZMod.coe_valMinAbs,
    mul_comm (j : ℝ), neg_div] using support_wave_int (p := p) (-((j : ℤ) * h.valMinAbs))

private def supportMean {p : ℕ} [NeZero p] (b : ℕ) (h : ZMod p) : ℂ :=
  (∑ j ∈ range b, ZMod.stdAddChar (-((j : ZMod p) * h))) / (b : ℂ)

private lemma support_step {p : ℕ} [NeZero p] (b n : ℕ) (x : ZMod p) :
    (∑ h : ZMod p, supportMean b h ^ (n + 1) * ZMod.stdAddChar (x * h)) =
      (∑ j ∈ range b, ∑ h : ZMod p,
        supportMean b h ^ n * ZMod.stdAddChar ((x - (j : ZMod p)) * h)) / (b : ℂ) := by
  rw [Finset.sum_comm (s := range b), Finset.sum_div]
  refine Finset.sum_congr rfl fun h _ => ?_
  simp only [sub_mul]
  simp only [sub_eq_add_neg, AddChar.map_add_eq_mul, ← Finset.mul_sum]
  rw [pow_succ]
  unfold supportMean
  ring

/-- A nonzero Fourier sum gives a small natural representative. -/
private lemma support_representative {p : ℕ} [NeZero p] (b n : ℕ) (x : ZMod p)
    (hne : (∑ h : ZMod p, supportMean b h ^ n * ZMod.stdAddChar (x * h)) ≠ 0) :
    ∃ u : ℕ, u ≤ n * (b - 1) ∧ x = (u : ZMod p) := by
  induction n generalizing x with
  | zero =>
    refine ⟨0, Nat.zero_le _, ?_⟩
    rw [Nat.cast_zero]
    by_contra hx
    apply hne
    simp only [pow_zero, one_mul]
    exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p hx)
  | succ n ih =>
    rw [support_step] at hne
    have hs : (∑ j ∈ range b, ∑ h : ZMod p,
        supportMean b h ^ n * ZMod.stdAddChar ((x - (j : ZMod p)) * h)) ≠ 0 := by
      intro he
      exact hne (by rw [he, zero_div])
    obtain ⟨j, hj, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
    obtain ⟨u, hu, hxu⟩ := ih (x - (j : ZMod p)) hy
    refine ⟨u + j, ?_, ?_⟩
    · rw [Nat.succ_mul]
      have hjb := Finset.mem_range.mp hj
      exact Nat.add_le_add hu (by omega)
    · rw [Nat.cast_add]
      exact sub_eq_iff_eq_add.mp hxu

private lemma coeff_at_origin {p b : ℕ} (hb : 0 < b) :
    coeff b (0 : ZMod p) = 1 := by
  have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  simp only [coeff, ZMod.valMinAbs_zero, Int.cast_zero, zero_mul, zero_div, neg_zero,
    wave, Complex.ofReal_zero, mul_zero, Complex.exp_zero, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one, div_self hb', one_pow]

private lemma support_of_width {p b k : ℕ} [NeZero p] (hb : 0 < b) (hbk : 4 * b ≤ p - k)
    (t : ℕ) (hne : localSum (p := p) (coeff b) t ≠ 0) : t % p < p - k := by
  have hs : (∑ h : ZMod p,
      supportMean b h ^ 4 * ZMod.stdAddChar ((t : ZMod p) * h)) ≠ 0 := by
    simpa only [localSum, coeff, supportMean, support_wave_pos, support_wave_neg] using hne
  obtain ⟨u, hu, he⟩ := support_representative b 4 (t : ZMod p) hs
  have hu' : u < p - k := by omega
  have hval := congrArg ZMod.val he
  rw [ZMod.val_natCast, ZMod.val_natCast_of_lt (by omega : u < p)] at hval
  exact hval.trans_lt hu'

theorem local_support (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∀ᶠ k : ℕ in atTop, ∀ p ∈ largeBand k δ, ∀ [NeZero p],
      coeff (width δ p) (0 : ZMod p) = 1 ∧
      ∀ t : ℕ, localSum (p := p) (coeff (width δ p)) t ≠ 0 → t % p < p - k := by
  have hk : ∀ᶠ k : ℕ in atTop, 16 / δ ≤ (k : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [hk] with k hk
  intro p hp inst
  obtain ⟨hband, hlarge⟩ := Finset.mem_filter.mp hp
  have hkp := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hband).1).1
  have hkp' : (k : ℝ) < p := by exact_mod_cast hkp
  have hb : 0 < width δ p := by
    apply Nat.le_floor (n := 1)
    rw [Nat.cast_one]
    have h16 := (div_le_iff₀ hδ).mp (hk.trans hkp'.le)
    linarith only [h16]
  have hbk : 4 * width δ p ≤ p - k := by
    have hf : (width δ p : ℝ) ≤ δ * p / 16 := Nat.floor_le (by positivity)
    have hδp := mul_lt_mul_of_pos_right hδ1 (sub_pos.mpr hkp')
    have hbound : 4 * (width δ p : ℝ) + k ≤ p := by
      linarith only [hlarge, hδp, hf, hkp']
    have hnat : 4 * width δ p + k ≤ p := by exact_mod_cast hbound
    omega
  exact ⟨coeff_at_origin hb, support_of_width hb hbk⟩

end Erdos451
