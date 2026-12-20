import Conjectures.Erdos.P451.Defs

/-!
Erdős 451. Local Fourier bounds for four uniform summands.
Based on the smoothing in Adam Henriksson, Short intervals for the prime
avoidance problem of Erdős (2026), §4, https://zenodo.org/records/25166155.
The uniform gap here follows by pairing terms half a box apart.
-/

noncomputable section
namespace Erdos451
open Filter Finset Real

private theorem box_chord {x : ℝ} (hx : |x| ≤ 1 / 2) :
    4 * |x| ≤ ‖Complex.exp (Complex.I * ((2 * π * x : ℝ) : ℂ)) - 1‖ := by
  rw [Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_pos (show (0 : ℝ) < 2 by norm_num),
    show 2 * π * x / 2 = π * x by ring]
  have hπ := Real.pi_pos
  have ha : |π * x| ≤ π / 2 := by
    rw [abs_mul, abs_of_pos hπ]
    nlinarith
  calc
    4 * |x| = 2 * (2 / π * |π * x|) := by
      rw [abs_mul, abs_of_pos hπ]
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.mul_abs_le_abs_sin ha) (by norm_num)

private theorem box_chord_pow (x : ℝ) (m : ℕ) (hx : (m : ℝ) * |x| ≤ 1 / 2) :
    4 * ((m : ℝ) * |x|) ≤ ‖Complex.exp (Complex.I * ((2 * π * x : ℝ) : ℂ)) ^ m - 1‖ := by
  have he : Complex.exp (Complex.I * ((2 * π * x : ℝ) : ℂ)) ^ m =
      Complex.exp (Complex.I * ((2 * π * ((m : ℝ) * x) : ℝ) : ℂ)) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [he]
  have hmx : |(m : ℝ) * x| = m * |x| := by rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
  rw [← hmx]
  exact box_chord (hmx.trans_le hx)

private theorem box_geom_norm (z : ℂ) (hz : ‖z‖ = 1) (m : ℕ) :
    ‖∑ j ∈ range m, z ^ j‖ ≤ (m : ℝ) := by
  exact (norm_sum_le _ _).trans (by simp [norm_pow, hz])

private theorem box_pair_bound (z : ℂ) (hz : ‖z‖ = 1) (m : ℕ)
    {ε : ℝ} (hε : 0 ≤ ε) (hch : ε ≤ ‖z ^ m - 1‖) :
    ‖∑ j ∈ range (m + m), z ^ j‖ ≤ (m : ℝ) * (2 - ε ^ 2 / 4) := by
  have hp := parallelogram_law_with_norm ℝ (z ^ m) (1 : ℂ)
  rw [norm_pow, hz, one_pow, norm_one] at hp
  have h1 : ‖z ^ m + 1‖ ≤ 2 - ε ^ 2 / 4 := by
    nlinarith [sq_nonneg (‖z ^ m + 1‖ - 2), pow_le_pow_left₀ hε hch 2]
  have hsum : (∑ j ∈ range (m + m), z ^ j) = (∑ j ∈ range m, z ^ j) * (z ^ m + 1) := by
    rw [sum_range_add, mul_add, mul_one, sum_mul]
    simp only [pow_add, mul_comm (z ^ m)]
    rw [add_comm]
  rw [hsum, norm_mul]
  exact mul_le_mul (box_geom_norm z hz m) h1 (norm_nonneg _) (by positivity)

private theorem box_short_bound (z : ℂ) (hz : ‖z‖ = 1) {b : ℕ} (hb : 2 ≤ b)
    {ε : ℝ} (hε : 0 ≤ ε) (hch : ε ≤ ‖z ^ (b / 2) - 1‖) :
    ‖∑ j ∈ range b, z ^ j‖ ≤ (b : ℝ) * (1 - ε ^ 2 / 12) := by
  let m := b / 2
  let r := b - (m + m)
  have hbr : b = m + m + r := by dsimp [m, r]; omega
  have hbm : (b : ℝ) ≤ 3 * m := by exact_mod_cast (show b ≤ 3 * m by dsimp [m]; omega)
  have he : (b : ℝ) = (m : ℝ) + m + r := by exact_mod_cast hbr
  have hc : ‖∑ j ∈ range r, z ^ (m + m + j)‖ ≤ (r : ℝ) := by
    exact (norm_sum_le _ _).trans (by simp [norm_pow, hz])
  calc
    _ = ‖(∑ j ∈ range (m + m), z ^ j) + ∑ j ∈ range r, z ^ (m + m + j)‖ := by
      rw [← sum_range_add, ← hbr]
    _ ≤ _ := by
      refine (norm_add_le _ _).trans ((add_le_add (box_pair_bound z hz m hε hch) hc).trans ?_)
      nlinarith only [he, mul_le_mul_of_nonneg_right hbm (sq_nonneg ε)]

private theorem box_ratio {x : ℝ} (hx : |x| ≤ 1 / 2) {b : ℕ} (hb : 2 ≤ b)
    {η a : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hba : η * a ≤ (b : ℝ) * |x|) :
    let z := Complex.exp (Complex.I * ((2 * π * x : ℝ) : ℂ))
    let q := ‖∑ j ∈ range b, z ^ j‖ / b
    (1 ≤ a → q ≤ 1 - η ^ 2 / 12) ∧ q * (1 + a) ≤ 1 + 1 / η := by
  intro z q
  have hz : ‖z‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hq : 0 ≤ q := by unfold q; positivity
  have hq1 : q ≤ 1 := (div_le_one hb0).mpr (box_geom_norm z hz b)
  have hmul : q * (2 * ((b : ℝ) * |x|)) ≤ 1 := by
    have haux : ‖∑ j ∈ range b, z ^ j‖ * (4 * |x|) ≤ 2 := by
      calc
        _ ≤ ‖∑ j ∈ range b, z ^ j‖ * ‖z - 1‖ :=
          mul_le_mul_of_nonneg_left (box_chord hx) (norm_nonneg _)
        _ = ‖z ^ b - 1‖ := by rw [← norm_mul, geom_sum_mul]
        _ ≤ _ := (norm_sub_le _ _).trans (by rw [norm_pow, hz, norm_one, one_pow]; norm_num)
    calc
      _ = ‖∑ j ∈ range b, z ^ j‖ * (4 * |x|) / 2 := by
        unfold q
        rw [mul_left_comm (2 : ℝ), ← mul_assoc, div_mul_cancel₀ _ hb0.ne']
        ring
      _ ≤ 1 := by linarith
  constructor
  · intro ha1
    by_cases hlarge : 1 ≤ (b : ℝ) * |x|
    · nlinarith [mul_le_mul_of_nonneg_left hlarge hq, pow_le_pow_left₀ hη.le hη1 2]
    · let m := b / 2
      have hm : (2 : ℝ) * m ≤ b := by exact_mod_cast (show 2 * m ≤ b by dsimp [m]; omega)
      have hm' : (b : ℝ) ≤ 3 * m := by exact_mod_cast (show b ≤ 3 * m by dsimp [m]; omega)
      have hx' : (m : ℝ) * |x| ≤ 1 / 2 := by
        nlinarith [mul_le_mul_of_nonneg_right hm (abs_nonneg x)]
      have hch : η ≤ ‖z ^ m - 1‖ := by
        refine le_trans ?_ (box_chord_pow x m hx')
        nlinarith [mul_le_mul_of_nonneg_left ha1 hη.le,
          mul_le_mul_of_nonneg_right hm' (abs_nonneg x), mul_nonneg
          (Nat.cast_nonneg m) (abs_nonneg x)]
      exact (div_le_iff₀ hb0).mpr (by
        rw [mul_comm (1 - η ^ 2 / 12)]
        exact box_short_bound z hz hb hη.le hch)
  · have ht : q * a ≤ 1 / η := by
      apply (le_div_iff₀ hη).mpr
      nlinarith only [hmul, mul_le_mul_of_nonneg_left hba hq]
    linarith only [ht, hq1]

private theorem box_wave_pow {p : ℕ} (h : ZMod p) (j : ℕ) :
    wave (-((h.valMinAbs : ℝ) * j / p)) =
      Complex.exp (Complex.I * ((2 * π * (-((h.valMinAbs : ℝ) / p)) : ℝ) : ℂ)) ^ j := by
  unfold wave
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem box_coeff_bound {p b : ℕ} [NeZero p] {η : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1) (hb : 2 ≤ b) (hbp : η * p ≤ b) (h : ZMod p) :
    (h ≠ 0 → ‖coeff b h‖ ≤ (1 - η ^ 2 / 12) ^ 4) ∧
    weight h * ‖coeff b h‖ ≤ (1 + 1 / η) ^ 4 * (1 / (1 + ‖h.valMinAbs‖) ^ 3) := by
  let x := -((h.valMinAbs : ℝ) / p)
  let z := Complex.exp (Complex.I * ((2 * π * x : ℝ) : ℂ))
  let q := ‖∑ j ∈ range b, z ^ j‖ / (b : ℝ)
  have hp : (0 : ℝ) < p := by exact_mod_cast NeZero.pos p
  have hn : (h.valMinAbs.natAbs : ℝ) = ‖h.valMinAbs‖ := by
    rw [Int.norm_eq_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hx : |x| = ‖h.valMinAbs‖ / p := by
    unfold x
    rw [abs_neg, abs_div, abs_of_pos hp, Int.norm_eq_abs]
  have hhalf : |x| ≤ 1 / 2 := by
    rw [hx, ← hn, div_le_div_iff₀ hp (by norm_num : (0 : ℝ) < 2), one_mul]
    exact_mod_cast (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mp h.natAbs_valMinAbs_le
  have ha : η * ‖h.valMinAbs‖ ≤ (b : ℝ) * |x| := by
    rw [hx, ← mul_div_assoc, le_div_iff₀ hp]
    nlinarith only [mul_le_mul_of_nonneg_right hbp (norm_nonneg h.valMinAbs)]
  have hq : 0 ≤ q := by unfold q; positivity
  have he : ‖coeff b h‖ = q ^ 4 := by
    unfold coeff q z x
    simp only [box_wave_pow, norm_pow, norm_div, Complex.norm_natCast]
  obtain ⟨hsmall, hdecay⟩ := box_ratio hhalf hb hη hη1 ha
  constructor
  · intro hne
    have hpos := Int.natAbs_pos.mpr (mt (ZMod.valMinAbs_eq_zero h).mp hne)
    rw [he]
    refine pow_le_pow_left₀ hq (hsmall ?_) 4
    rw [← hn]
    exact_mod_cast (show 1 ≤ h.valMinAbs.natAbs from hpos)
  · rw [weight, he, mul_one_div, le_div_iff₀ (by positivity)]
    calc
      _ = (q * (1 + ‖h.valMinAbs‖)) ^ 4 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hdecay 4

private theorem box_kernel_summable :
    Summable (fun a : ℤ => 1 / (1 + ‖a‖) ^ 3) := by
  have hm := (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ 3) 1).mpr
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 3))
  apply Summable.of_nat_of_neg
  · simpa only [Nat.cast_add, Nat.cast_one, Int.norm_natCast, add_comm] using hm
  · simpa only [Nat.cast_add, Nat.cast_one, norm_neg, Int.norm_natCast, add_comm] using hm

private theorem box_sum_bound {p b : ℕ} [NeZero p] {η : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1) (hb : 2 ≤ b) (hbp : η * p ≤ b) :
    (∑ h : ZMod p, weight h * ‖coeff b h‖) ≤
      (1 + 1 / η) ^ 4 * ∑' a : ℤ, 1 / (1 + ‖a‖) ^ 3 := by
  calc
    _ ≤ ∑ h : ZMod p, (1 + 1 / η) ^ 4 * (1 / (1 + ‖h.valMinAbs‖) ^ 3) :=
      sum_le_sum fun h _ => (box_coeff_bound hη hη1 hb hbp h).2
    _ = (1 + 1 / η) ^ 4 *
          ∑ a ∈ (univ : Finset (ZMod p)).image ZMod.valMinAbs, 1 / (1 + ‖a‖) ^ 3 := by
      rw [sum_image (ZMod.injective_valMinAbs (n := p)).injOn, mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (box_kernel_summable.sum_le_tsum _ (by intros; positivity)) (by positivity)

theorem local_fourier (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ C ρ : ℝ, 1 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧
    ∀ᶠ p : ℕ in atTop, ∀ [NeZero p],
      (∀ h : ZMod p, h ≠ 0 → ‖coeff (width δ p) h‖ ≤ ρ) ∧
      (∑ h : ZMod p, weight h * ‖coeff (width δ p) h‖) ≤ C := by
  let η := δ / 32
  have hη : 0 < η := by unfold η; positivity
  have hη1 : η ≤ 1 := by unfold η; linarith
  have hpos : 0 < 1 - η ^ 2 / 12 := by nlinarith [pow_le_pow_left₀ hη.le hη1 2]
  have hlt : 1 - η ^ 2 / 12 < 1 := by nlinarith [sq_pos_of_pos hη]
  let K := (1 + 1 / η) ^ 4 * ∑' a : ℤ, 1 / (1 + ‖a‖) ^ 3
  refine ⟨max 1 K, (1 - η ^ 2 / 12) ^ 4, le_max_left _ _, pow_pos hpos _,
    pow_lt_one₀ hpos.le hlt (by decide), ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2 / η))]
    with p hp
  intro inst
  have hp' : 2 ≤ η * p := by
    rw [mul_comm]
    exact (div_le_iff₀ hη).mp hp
  have hfloor := Nat.lt_floor_add_one (δ * p / 16)
  have hbp : η * p ≤ width δ p := by
    unfold width
    unfold η at hp' ⊢
    linarith
  have hb : 2 ≤ width δ p := by exact_mod_cast hp'.trans hbp
  exact ⟨fun h => (box_coeff_bound hη hη1 hb hbp h).1,
    (box_sum_bound hη hη1 hb hbp).trans (le_max_right _ _)⟩

end Erdos451
