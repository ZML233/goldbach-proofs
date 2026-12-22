import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.ROrbitHead

/- Parseval and the primitive point bound for the orbit of four.
   Adapted from the binary-orbit proof in ROrbitHead (Goldbach Proofs,
   Apache 2.0). -/
namespace LagBalanced.Quartic
open Finset GoldbachLiLiuPackedHead GoldbachLiLiuCanonicalPrefix
open GoldbachLiLiuStationaryHeadArithmetic GoldbachLiLiuFourier GoldbachLiLiuResidueLimits
open scoped ComplexConjugate

noncomputable def E (q : ℕ) := orderOf (4 : ZMod q)

theorem period_pos {q : ℕ} (ho : Odd q) : 0 < E q := by
  let : NeZero q := ⟨ho.pos.ne'⟩
  have hc : Nat.Coprime 4 q := (Nat.coprime_two_left.mpr ho).pow_left 2
  have hp := orderOf_pos (ZMod.unitOfCoprime 4 hc)
  rwa [← orderOf_units, ZMod.coe_unitOfCoprime, Nat.cast_ofNat] at hp

theorem period_dvd {d q : ℕ} (hd : d ∣ q) : E d ∣ E q := by
  unfold E
  apply orderOf_dvd_of_pow_eq_one
  have he := congrArg (ZMod.castHom hd (ZMod d)) (pow_orderOf_eq_one (4 : ZMod q))
  simpa only [map_pow, map_ofNat, map_one] using he

noncomputable def avg (q a : ℕ) : ℂ :=
  (∑ k ∈ range (E q), crossPhase ((4:ℝ)^k * ((a:ℝ) / q))) / (E q : ℂ)

noncomputable def orbitSum {q : ℕ} [NeZero q] (h : ℕ) (a : ZMod q) : ℂ :=
  ∑ k ∈ range h, ZMod.stdAddChar (a * 4 ^ k)

theorem orbitSum_shift {q h : ℕ} [NeZero q] (hh : orderOf (4 : ZMod q) = h)
    (a : ZMod q) :
    (∑ k ∈ range h, ZMod.stdAddChar (a * 4 ^ (k+1))) = orbitSum h a := by
  let f (k : ℕ) := ZMod.stdAddChar (a * 4 ^ k)
  have he : f h = f 0 := by
    unfold f
    rw [← hh, pow_orderOf_eq_one, pow_zero]
  have hs := sum_range_succ' f h
  rw [sum_range_succ, he] at hs
  exact (add_right_cancel hs).symm

theorem avg_eq_sum {q h : ℕ} [NeZero q] (hh : orderOf (4 : ZMod q) = h) (a : ℕ) :
    avg q a = orbitSum h (a : ZMod q) / (h : ℂ) := by
  unfold avg E orbitSum
  rw [hh]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [show (a : ZMod q) * 4^j =
    (((a : ℤ) * ((4 : ℤ)^j) : ℤ) : ZMod q) by push_cast; rfl, ZMod.stdAddChar_coe]
  unfold crossPhase
  congr 1
  push_cast
  ring

theorem orbitSum_sq {q h : ℕ} [NeZero q] (hh : orderOf (4 : ZMod q) = h) :
    (∑ a : ZMod q, ‖orbitSum h a‖ ^ 2) = (h : ℝ) * q := by
  have he (i j : ℕ) (hi : i ∈ range h) (hj : j ∈ range h) :
      (∑ a : ZMod q, ZMod.stdAddChar (a * 4 ^ i) *
        conj (ZMod.stdAddChar (a * 4 ^ j))) = if j = i then (q : ℂ) else 0 := by
    have hij : ((4 : ZMod q) ^ i - 4 ^ j = 0) ↔ j = i := by
      rw [sub_eq_zero]
      refine ⟨fun hij => (pow_injOn_Iio_orderOf ?_ ?_ hij).symm, fun hji => by rw [hji]⟩
      · exact (mem_range.mp hi).trans_eq hh.symm
      · exact (mem_range.mp hj).trans_eq hh.symm
    simp_rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, ← sub_eq_add_neg,
      ← mul_sub]
    rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q), ZMod.card]
    simp only [hij]
    split <;> simp
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_natCast]
  simp_rw [Complex.sq_norm, ← Complex.mul_conj, orbitSum, map_sum, sum_mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ _i ∈ range h, (q : ℂ) := by
      refine sum_congr rfl fun i hi => ?_
      rw [sum_comm]
      calc
        _ = ∑ j ∈ range h, if j = i then (q : ℂ) else 0 :=
          sum_congr rfl fun j hj => he i j hi hj
        _ = (q : ℂ) := by rw [sum_ite_eq', ite_eq_left hi]
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

theorem on_zmod {q : ℕ} [NeZero q] (g : ZMod q → ℝ) :
    (∑ a ∈ range q, g a) = ∑ a : ZMod q, g a := by
  refine sum_bij (fun a _ => (a : ZMod q)) (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro a ha b hb h
    simpa only [ZMod.val_natCast_of_lt (mem_range.mp ha),
      ZMod.val_natCast_of_lt (mem_range.mp hb)] using congrArg ZMod.val h
  · intro a _
    exact ⟨a.val, mem_range.mpr (ZMod.val_lt a), ZMod.natCast_zmod_val a⟩

theorem raw_one {q h : ℕ} (ho : Odd q) (hh : orderOf (4 : ZMod q) = h) :
    (∑ a ∈ range q, ‖avg q a‖ ^ 2) = q / (h : ℝ) := by
  let : NeZero q := ⟨ho.pos.ne'⟩
  have hp : (h : ℝ) ≠ 0 := by exact_mod_cast (show 0 < h by rw [← hh]; exact period_pos ho).ne'
  simp_rw [avg_eq_sum hh, norm_div, Complex.norm_natCast, div_pow]
  rw [← sum_div, on_zmod (fun a : ZMod q => ‖orbitSum h a‖ ^ 2), orbitSum_sq hh]
  field_simp

theorem orbitSum_mul {q h : ℕ} [NeZero q] (hh : orderOf (4 : ZMod q) = h)
    (a : ZMod q) (i : ℕ) : orbitSum h (a * 4 ^ i) = orbitSum h a := by
  have hd (b : ZMod q) : orbitSum h (b * 4) = orbitSum h b := by
    rw [← orbitSum_shift hh b]
    unfold orbitSum
    simp_rw [mul_assoc, ← pow_succ']
  induction i with
  | zero => rw [pow_zero, mul_one]
  | succ i ih => rw [pow_succ, ← mul_assoc, hd, ih]

theorem point_bound {q h a : ℕ} (ho : Odd q) (hh : orderOf (4 : ZMod q) = h)
    (ha : a ∈ openNumerators q) :
    ‖avg q a‖^2 ≤ q / (h : ℝ)^2 := by
  let : NeZero q := ⟨ho.pos.ne'⟩
  have hp : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by rw [← hh]; exact period_pos ho)
  let g (i : ℕ) : ZMod q := a * 4 ^ i
  have hu := (ZMod.isUnit_iff_coprime a q).mpr (mem_filter.mp ha).2
  have hinj : Set.InjOn g (range h : Finset ℕ) := by
    intro i hi j hj heq
    exact pow_injOn_Iio_orderOf
      (show i < orderOf (4 : ZMod q) from (mem_range.mp hi).trans_eq hh.symm)
      (show j < orderOf (4 : ZMod q) from (mem_range.mp hj).trans_eq hh.symm)
      (hu.mul_left_cancel heq)
  have hs : (h : ℝ) * ‖orbitSum h (a : ZMod q)‖ ^ 2 ≤ (h : ℝ) * q := calc
    _ = ∑ _i ∈ range h, ‖orbitSum h (a : ZMod q)‖ ^ 2 := by
      rw [sum_const, card_range, nsmul_eq_mul]
    _ = ∑ b ∈ (range h).image g, ‖orbitSum h b‖ ^ 2 := by
      rw [sum_image hinj]
      exact sum_congr rfl fun i _ => by rw [show g i = (a : ZMod q) * 4 ^ i from rfl,
        orbitSum_mul hh]
    _ ≤ ∑ b : ZMod q, ‖orbitSum h b‖ ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
    _ = _ := orbitSum_sq hh
  rw [avg_eq_sum hh, norm_div, Complex.norm_natCast, div_pow]
  exact div_le_div_of_nonneg_right (le_of_mul_le_mul_left hs hp) (sq_nonneg _)


end LagBalanced.Quartic
