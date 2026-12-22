import Conjectures.Goldbach.FerrLagBalancedClass.PivotReady

/- Periodicity at fixed parity. Adapted from LineSites in
   Goldbach Proofs, RedTeamBLinnikFiveShortFirstMoment. -/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace LagBalanced.Pivot
variable {Q d m : ℕ}

def slice (Q l : ℕ) (b : Bool) (x : ZMod Q) : Finset ℕ :=
  (range l).filter (fun i => i % 2 = b.toNat ∧ IsUnit (x - 2^i))

theorem slices (h : 2^d ≡ 1 [MOD Q]) (hd : 2 ∣ d) (b : Bool) (x : ZMod Q) (m : ℕ) :
    (slice Q (d*m) b x).card = m * (slice Q d b x).card := by
  have hp : (2 : ZMod Q)^d = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
  simp only [slice, card_filter]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, sum_range_add, Nat.succ_mul, ih]
    have add (i : ℕ) : (d*m+i) % 2 = i % 2 := by
      rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hd m),zero_add,Nat.mod_mod]
    simp only [add, pow_add, pow_mul, hp, one_pow, one_mul]

theorem active_count [NeZero d] (h : 2^d ≡ 1 [MOD Q]) (hd : 2 ∣ d) (b : Bool) (x : ZMod Q) (m : ℕ) :
    cut Q d b x * ((d*m:ℕ):ℝ) =
      ((Q:ℝ)/Q.totient) * (slice Q (d*m) b x).card := by
  unfold cut flag
  rw [slices h hd, Fintype.expect_eq_sum_div_card, Fintype.card_fin,
    Fin.sum_univ_eq_sum_range (fun i => if i % 2 = b.toNat ∧ IsUnit (x - 2^i) then (1:ℝ) else 0),
    sum_boole, ← slice, Nat.cast_mul, Nat.cast_mul, mul_assoc, ← mul_assoc (_ / (d:ℝ)),
    div_mul_cancel₀ _ (by exact_mod_cast NeZero.ne d), mul_comm _ (m:ℝ)]

theorem count_pos [NeZero d] (hp : 2^d ≡ 1 [MOD Q]) (hd : 2 ∣ d) (b : Bool) (x : ZMod Q)
    (h : 0 < cut Q d b x) : 0 < (slice Q d b x).card := by
  have he := active_count hp hd b x 1
  rw [mul_one] at he
  by_contra! hc
  rw [Nat.eq_zero_of_le_zero hc, Nat.cast_zero, mul_zero] at he
  exact (mul_pos h (Nat.cast_pos.mpr (NeZero.pos d) : 0 < (d:ℝ))).ne' he

theorem le_card [NeZero d] (hp : 2^d ≡ 1 [MOD Q]) (hd : 2 ∣ d) (b : Bool) (x : ZMod Q)
    (h : 0 < cut Q d b x) (m : ℕ) : m ≤ (slice Q (d*m) b x).card := by
  rw [slices hp hd]
  exact Nat.le_mul_of_pos_right m (count_pos hp hd b x h)


theorem slice_unit {l i : ℕ} {x : ZMod Q} {b : Bool} (hi : i ∈ slice Q l b x) :
    IsUnit (x - 2^i) := (mem_filter.mp hi).2.2

theorem site_project {p : ZMod 3} {l i : ℕ} {x : ZMod Q} {b : Bool}
    (h : 3 ∣ Q) (hx : project h x = p + 2^b.toNat) (hi : i ∈ slice Q l b x) :
    project h (x - 2^i) = p := by
  have e : i % 2 = b.toNat := (mem_filter.mp hi).2.1
  have he : (2:ZMod 3)^i = 2^b.toNat := by
    conv_lhs => rw [← Nat.mod_add_div i 2, pow_add, pow_mul]
    rw [show (2:ZMod 3)^2 = 1 by decide,one_pow,mul_one,e]
  rw [map_sub,hx,map_pow,map_ofNat,he,add_sub_cancel_right]

end LagBalanced.Pivot
