import Conjectures.Goldbach.FerrLagBalancedClass.ParityBound

/- Directed rounding, using the integer division inequalities in
   Goldbach Proofs ROrbitHead. -/
namespace LagBalanced.Cert
open Finset GoldbachLiLiuPackedHead GoldbachLiLiuCanonicalPrefix
open GoldbachLiLiuStationaryHeadArithmetic GoldbachLiLiuFourier GoldbachLiLiuResidueLimits
open GBLin.AliasPack LagBalanced.Quartic

private theorem round_up {x : ℝ} (a d : ℕ) (hd : 0 < d) (hx : x * d ≤ a) :
    x * LagBalanced.Cert.scale ≤ ((a * LagBalanced.Cert.scale / d + 1 : ℕ) : ℝ) := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  apply le_of_mul_le_mul_right _ hd'
  rw [mul_right_comm x]
  refine (mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg _)).trans ?_
  have h : a * LagBalanced.Cert.scale < (a * LagBalanced.Cert.scale / d + 1) * d :=
    (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
  exact_mod_cast h.le

private theorem round_down {x : ℝ} (a d : ℕ) (hd : 0 < d) (hx : (a : ℝ) ≤ x * d) :
    ((a * LagBalanced.Cert.scale / d : ℕ) : ℝ) ≤ x * LagBalanced.Cert.scale := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  apply le_of_mul_le_mul_right _ hd'
  rw [mul_right_comm x]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg _))
  exact_mod_cast Nat.div_mul_le_self (a * LagBalanced.Cert.scale) d

private theorem tot_positive {q : ℕ} (hg : good q = true) : 0 < tot q := by
  rw [← tot_eq hg, Nat.totient_pos]
  exact ((good_iff q).mp hg).2.1.pos


variable {q : ℕ}

theorem Row.lower (h : Row q) : (floorK q : ℝ) ≤ K q * LagBalanced.Cert.scale := by
  have hp := period_positive h.good
  have ht := tot_positive h.good
  have hd := ord_positive h.good
  rw [floorK, show 27 * LagBalanced.Cert.scale * (2 * binary q * period q + quartic q * ord q) =
    27 * (2 * binary q * period q + quartic q * ord q) * LagBalanced.Cert.scale by ring]
  apply round_down _ _ (by positivity)
  rw [K, tot_eq h.good]
  push_cast
  rw [← h.binary_eq, ← h.quartic_eq]
  apply le_of_eq
  field_simp

theorem Row.upper (h : Row q) : X q * LagBalanced.Cert.scale ≤ (ceilX q : ℝ) := by
  have hp := period_positive h.good
  have ht := tot_positive h.good
  unfold ceilX
  dsimp only
  split
  next he =>
    apply round_up _ _ (by positivity)
    rw [X, tot_eq h.good]
    push_cast
    rw [← h.mixed_eq he, ← h.six_eq he]
    apply le_of_eq
    field_simp
  next =>
    apply round_up _ _ (by positivity)
    rw [X, tot_eq h.good]
    push_cast
    have hw := long_bound h.odd
    rw [E_eq h.good] at hw
    field_simp at hw ⊢
    exact hw

theorem saving_row (h : Row q) (hne : q ≠ 1) (hK : X q ≤ K q) :
    (saving q : ℝ) ≤ (K q - X q) * LagBalanced.Cert.scale := by
  rw [saving, ite_eq_right hne]
  rcases le_total (ceilX q) (floorK q) with hd|hd
  · rw [Nat.cast_sub hd, sub_mul]
    exact sub_le_sub h.lower h.upper
  · rw [Nat.sub_eq_zero_of_le hd, Nat.cast_zero]
    exact mul_nonneg (sub_nonneg.mpr hK) (by positivity)

end LagBalanced.Cert
