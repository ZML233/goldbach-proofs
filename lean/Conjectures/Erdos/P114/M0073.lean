import Conjectures.Erdos.P114.M0027
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
noncomputable section
namespace EHP
def mobius (β w : ℂ) : ℂ := w / (1 - β * w)
theorem mobius_denominator_ne_zero {β w : ℂ} (hβ : ‖β‖ < 1) (hw : ‖w‖ ≤ 1) :
    1 - β * w ≠ 0 := by
  intro h
  have hm : β * w = 1 := (sub_eq_zero.mp h).symm
  have hlt : ‖β * w‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg β) hw).trans_lt hβ
  simp [hm] at hlt
theorem mobius_inverse {β w : ℂ} (hw : 1 - β * w ≠ 0) :
    mobius (-β) (mobius β w) = w := by
  have hi : 1 - (-β) * mobius β w = (1 - β * w)⁻¹ := by
    dsimp [mobius]
    field_simp
    ring
  rw [mobius, hi, div_inv_eq_mul, mobius, div_mul_cancel₀ _ hw]
theorem mobius_injOn (β : ℂ) :
    Set.InjOn (mobius β) {w | 1 - β * w ≠ 0} := by
  intro w hw v hv h
  have := congrArg (mobius (-β)) h
  simpa [mobius_inverse hw, mobius_inverse hv] using this
theorem mobius_hasDerivAt {β w : ℂ} (hw : 1 - β * w ≠ 0) :
    HasDerivAt (mobius β) (1 / (1 - β * w) ^ 2) w := by
  have h := (hasDerivAt_id w).div
    ((hasDerivAt_const w (1 : ℂ)).sub ((hasDerivAt_id w).const_mul β)) hw
  convert h using 1
  · rfl
  · dsimp
    ring
theorem mobius_parameter_hasDerivAt {β w : ℂ} (hw : 1 - β * w ≠ 0) :
    HasDerivAt (fun t : ℂ => mobius t w) (mobius β w ^ 2) β := by
  have h := (hasDerivAt_const β w).div
    ((hasDerivAt_const β (1 : ℂ)).sub ((hasDerivAt_id β).mul_const w)) hw
  convert h using 1
  · rfl
  · dsimp [mobius]
    field_simp [hw]
    ring
theorem mem_mobius_unitCircle_iff {β w : ℂ} (hβ : ‖β‖ < 1)
    (hw : 1 - β * w ≠ 0) :
    mobius β w ∈ mobius β '' {v : ℂ | ‖v‖ = 1} ↔ ‖w‖ = 1 := by
  constructor
  · rintro ⟨v, hv, h⟩
    have he := mobius_injOn β (mobius_denominator_ne_zero hβ hv.le) hw h
    simpa [← he] using hv
  · intro h
    exact ⟨w, h, rfl⟩
theorem norm_sq_one_add (z : ℂ) :
    ‖1 + z‖ ^ 2 = 1 + 2 * z.re + ‖z‖ ^ 2 := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
  ring
theorem norm_eq_norm_one_add_iff (β u : ℂ) :
    ‖u‖ = ‖1 + β * u‖ ↔
      (1 - ‖β‖ ^ 2) * ‖u‖ ^ 2 - 2 * (β * u).re = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg u) (norm_nonneg (1 + β * u)),
    norm_sq_one_add, norm_mul, mul_pow]
  constructor <;> intro h <;> nlinarith
theorem moving_circle_eq (β : ℂ) (hβ : ‖β‖ < 1) :
    mobius β '' {w : ℂ | ‖w‖ = 1} =
      {u : ℂ | (1 - ‖β‖ ^ 2) * ‖u‖ ^ 2 - 2 * (β * u).re = 1} := by
  ext u
  constructor
  · rintro ⟨w, hw, rfl⟩
    apply (norm_eq_norm_one_add_iff β (mobius β w)).mp
    have hd := mobius_denominator_ne_zero hβ hw.le
    have he : mobius β w = w * (1 + β * mobius β w) := by
      have hcancel : mobius β w * (1 - β * w) = w := by
        exact div_mul_cancel₀ w hd
      linear_combination hcancel
    calc
      ‖mobius β w‖ = ‖w * (1 + β * mobius β w)‖ := congrArg norm he
      _ = ‖1 + β * mobius β w‖ := by rw [norm_mul, hw, one_mul]
  · intro h
    have he := (norm_eq_norm_one_add_iff β u).mpr h
    have hd : 1 + β * u ≠ 0 := by
      intro hz
      have hu : u = 0 := norm_eq_zero.mp (by simpa [hz] using he)
      simp [hu] at hz
    refine ⟨mobius (-β) u, ?_, ?_⟩
    · dsimp [mobius]
      rw [neg_mul, sub_neg_eq_add, norm_div, he, div_self (norm_ne_zero_iff.mpr hd)]
    · simpa using mobius_inverse (β := -β) (w := u) (by simpa using hd)
theorem limiting_circle_eq_line {β : ℂ} (hβ : ‖β‖ = 1) :
    {u : ℂ | (1 - ‖β‖ ^ 2) * ‖u‖ ^ 2 - 2 * (β * u).re = 1} =
      {u : ℂ | (β * u).re = -(1 / 2 : ℝ)} := by
  ext u
  simp only [Set.mem_ofPred_eq, hβ, one_pow, sub_self, zero_mul, zero_sub]
  constructor <;> intro h <;> linarith
end EHP
