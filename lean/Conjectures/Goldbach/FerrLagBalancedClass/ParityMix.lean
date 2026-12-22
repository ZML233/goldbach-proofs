import Conjectures.Goldbach.FerrLagBalancedClass.ParityBound

/- The full orbit separates into its even and odd entries. The initial
   period-change argument follows Goldbach Proofs RAliasNodes. -/
namespace LagBalanced.Cert
open Finset GoldbachLiLiuPackedHead GoldbachLiLiuCanonicalPrefix
open GoldbachLiLiuStationaryHeadArithmetic GoldbachLiLiuFourier GoldbachLiLiuResidueLimits
open GBLin.AliasPack LagBalanced.Quartic

private theorem binary_period {q d : ℕ} [NeZero q] [NeZero d]
    (ho : Odd q) (h2 : (2 : ZMod q)^d = 1) (a : ℕ) :
    (∑ k ∈ range d, ZMod.stdAddChar ((a:ZMod q)*2^k)) / (d:ℂ) = oddOrbitLimit q a := by
  let h := orderOf (2:ZMod q)
  let F (k : ℕ) := ZMod.stdAddChar ((a : ZMod q)*2^k)
  have he : F h = F 0 := by
    unfold F h
    rw [pow_orderOf_eq_one, pow_zero]
  have hs := sum_range_succ' F h
  rw [sum_range_succ, he] at hs
  rw [GBLin.AliasPack.odd_eq_period ho (h := h) rfl, ← add_right_cancel hs]
  have hd : h ∣ d := orderOf_dvd_iff_pow_eq_one.mpr h2
  have rep (m : ℕ) : (∑ k ∈ range (h*m), F k) = (m:ℂ) * ∑ k ∈ range h, F k := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ,sum_range_add,ih,Nat.cast_succ,add_mul,one_mul]
      rw [add_right_inj]
      refine sum_congr rfl fun k _ => ?_
      unfold F h
      rw [pow_add,pow_mul,pow_orderOf_eq_one,one_pow,one_mul]
  obtain ⟨m,hm⟩ := hd
  have hm' : m ≠ 0 := by
    intro hz
    exact (NeZero.ne d) (by rw [hm,hz,mul_zero])
  change (∑ k ∈ range d, F k) / (d:ℂ) = _
  rw [hm,rep m,Nat.cast_mul,mul_comm (h:ℂ),
    mul_div_mul_left _ _ (show (m:ℂ) ≠ 0 by exact_mod_cast hm')]


open scoped BigOperators
variable {q : ℕ}

theorem avg_pair (ho : Odd q) (a : ℕ) :
    avg q a + avg q (2*a) = 2 * oddOrbitLimit q a := by
  let : NeZero q := ⟨ho.pos.ne'⟩
  have he := period_pos ho
  let : NeZero (2 * E q) := ⟨by positivity⟩
  have hp : (2 : ZMod q)^(2 * E q) = 1 := by
    rw [pow_mul, show (2:ZMod q)^2 = 4 by norm_num]
    exact pow_orderOf_eq_one _
  let F (k : ℕ) := ZMod.stdAddChar ((a:ZMod q)*2^k)
  have hsum (n : ℕ) :
      (∑ k ∈ range (2*n), F k) =
        orbitSum n (a : ZMod q) + orbitSum n ((2*a : ℕ) : ZMod q) := by
    induction n with
    | zero => simp [orbitSum]
    | succ n ih =>
      rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih]
      unfold orbitSum
      rw [sum_range_succ, sum_range_succ]
      have h0 : F (2*n) = ZMod.stdAddChar ((a:ZMod q)*4^n) := by
        unfold F; rw [pow_mul, show (2:ZMod q)^2 = 4 by norm_num]
      have h1 : F (2*n+1) = ZMod.stdAddChar (((2*a:ℕ):ZMod q)*4^n) := by
        unfold F
        rw [pow_succ, pow_mul, show (2:ZMod q)^2 = 4 by norm_num, Nat.cast_mul,
          Nat.cast_ofNat]
        congr 1
        ring
      rw [h0, h1]
      ring
  rw [← binary_period ho hp, avg_eq_sum (h := E q) rfl, avg_eq_sum (h := E q) rfl,
    hsum, Nat.cast_mul 2 (E q), Nat.cast_ofNat, ← add_div]
  field_simp

theorem one_frequency (ho : Odd q) (a : ℕ) :
    Fxy (avg q a) (avg q (2*a)) + (‖avg q a‖^6 + ‖avg q (2*a)‖^6)/2 ≤
      (18/5) * (3/16 * (‖avg q a‖^2+‖avg q (2*a)‖^2 + 4 * ‖oddOrbitLimit q a‖^2)) := by
  let : NeZero q := ⟨ho.pos.ne'⟩
  let : NeZero (E q) := ⟨(period_pos ho).ne'⟩
  let F (a : ℕ) (i : Fin (E q)) := ZMod.stdAddChar ((a:ZMod q) * 4 ^ i.val)
  have hmean (b : ℕ) : (𝔼 i, F b i) = avg q b := by
    rw [expect_eq_sum_div_card, card_univ, Fintype.card_fin, avg_eq_sum (h := E q) rfl]
    unfold F orbitSum
    rw [Fin.sum_univ_eq_sum_range (fun k => ZMod.stdAddChar ((b:ZMod q) * 4 ^ k))]
  have hnorm (i : Fin (E q)) : ‖F a i‖ = 1 := AddChar.norm_apply _ _
  have hg (i : Fin (E q)) : F (2*a) i = (F a i)^2 := by
    unfold F
    rw [pow_two, ← AddChar.map_add_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    congr 1
    ring
  have hrot : (𝔼 i, F (2*a) i ^ 2) = 𝔼 i, F a i := by
    have hsq (i : Fin (E q)) : F (2*a) i ^ 2 =
        ZMod.stdAddChar ((a:ZMod q) * 4 ^ (i.val + 1)) := by
      unfold F
      rw [pow_two, ← AddChar.map_add_eq_mul, Nat.cast_mul, Nat.cast_ofNat, pow_succ]
      congr 1
      ring
    rw [hmean, avg_eq_sum (h := E q) rfl, expect_eq_sum_div_card,
      card_univ, Fintype.card_fin]
    simp_rw [hsq]
    rw [Fin.sum_univ_eq_sum_range (fun k => ZMod.stdAddChar ((a:ZMod q) * 4 ^ (k+1))),
      orbitSum_shift (h := E q) rfl]
  have hx := LagBalanced.parityOrbit (F a) (F (2*a)) hnorm hg hrot
  dsimp only at hx
  rw [hmean, hmean, avg_pair ho, norm_mul, Complex.norm_ofNat, mul_pow,
    show (2:ℝ)^2 = 4 by norm_num] at hx
  exact hx

theorem global_bound (ho : Odd q) : X q ≤ K q := by
  unfold X K
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  have hs := sum_le_sum (s := openNumerators q) (fun a _ => one_frequency ho a)
  simp only [sum_add_distrib, ← sum_div, ← mul_sum, double_eq ho] at hs
  unfold prim4 Fsix Ftwo prim
  rw [mul_one]
  linarith only [hs]

end LagBalanced.Cert
