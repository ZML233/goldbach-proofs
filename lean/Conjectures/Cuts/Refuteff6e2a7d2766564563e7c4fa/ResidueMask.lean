import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.EdgeFourier

/-! A restriction to one residue class is an average of additive
modulations. Hence it preserves any uniform Fourier error, even
when the observation window is much longer than the modulus. -/

namespace GN06.ResidueMask
open Finset GN06.EdgeFourier
open scoped Real
noncomputable section

variable {q : ℕ} {I : Finset ℤ} {f g : ℤ → ℝ} {δ : ℝ}

def keep (q : ℕ) (r : ℤ) (f : ℤ → ℝ) (t : ℤ) : ℝ :=
  if (q:ℤ) ∣ t-r then f t else 0

theorem keep_sub (q : ℕ) (r : ℤ) (f g : ℤ → ℝ) :
    keep q r (fun t => f t - g t) = fun t => keep q r f t - keep q r g t := by
  funext t
  unfold keep
  split <;> simp

theorem keep_bound {D : ℝ} (r : ℤ) (hf : ∀ x ∈ I, 0 ≤ f x ∧ f x ≤ D) :
    ∀ x ∈ I, 0 ≤ keep q r f x ∧ keep q r f x ≤ D := by
  intro x hx
  obtain ⟨hl,hu⟩ := hf x hx
  unfold keep
  split
  · exact ⟨hl,hu⟩
  · exact ⟨le_rfl,hl.trans hu⟩

variable [NeZero q]

theorem detect (x : ℤ) : ∑ k : ZMod q, wave x k =
    if (q:ℤ) ∣ x then (q:ℂ) else 0 := by
  unfold wave
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q), ZMod.card]
  simp only [ZMod.intCast_zmod_eq_zero_iff_dvd,apply_ite Nat.cast,Nat.cast_zero]

theorem modulation (I : Finset ℤ) (f : ℤ → ℝ) (ξ : ℝ) (k : ZMod q) :
    fourier I f (ξ + (k.val:ℝ)/q) =
      ∑ t ∈ I, (f t:ℂ) * Complex.exp (2 * (π : ℂ) * Complex.I * ξ * t) * wave t k := by
  unfold fourier
  refine sum_congr rfl fun t _ => ?_
  rw [wave_exp, mul_assoc (f t:ℂ), ← Complex.exp_add, Complex.ofReal_add]
  simp only [add_mul,mul_add]

theorem identity (I : Finset ℤ) (f : ℤ → ℝ) (ξ : ℝ) (r : ℤ) :
    (q:ℂ) * fourier I (keep q r f) ξ =
      ∑ k : ZMod q, fourier I f (ξ + (k.val:ℝ)/q) * wave (-r) k := by
  simp only [modulation, sum_mul, mul_assoc, wave_mul, ← sub_eq_add_neg]
  rw [sum_comm]
  unfold fourier
  rw [mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [← mul_sum,← mul_sum,detect]
  unfold keep
  split
  · ac_rfl
  · simp

theorem masked (q : ℕ) [NeZero q] (r : ℤ)
    (h : ∀ ξ : ℝ, ‖fourier I f ξ‖ ≤ δ) (ξ : ℝ) :
    ‖fourier I (keep q r f) ξ‖ ≤ δ := by
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (NeZero.pos q) : (0:ℝ) < q)
  calc
    _ = ‖(q:ℂ) * fourier I (keep q r f) ξ‖ := by rw [norm_mul, Complex.norm_natCast]
    _ ≤ ∑ _k : ZMod q, δ := by
      rw [identity]
      refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
      rw [norm_mul,wave_norm,mul_one]
      exact h _
    _ = _ := by rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul]

theorem comparison (q : ℕ) [NeZero q] (r : ℤ)
    (h : ∀ ξ : ℝ, ‖fourier I f ξ - fourier I g ξ‖ ≤ δ) (ξ : ℝ) :
    ‖fourier I (keep q r f) ξ - fourier I (keep q r g) ξ‖ ≤ δ := by
  rw [← fourier_sub,← keep_sub]
  exact masked q r (fun t => by rw [fourier_sub]; exact h t) ξ

end
end GN06.ResidueMask
