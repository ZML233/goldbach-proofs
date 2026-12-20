import Conjectures.Oeis.A232616Conjecture3.SquareLocal

-- SPDX-License-Identifier: Apache-2.0

-- Adapted from the companion A232616Conjecture2.SquareGlobal by Codex (acct2).
/-! Summing over a conjugate pair. We use the verified quartic rates
of Oai14Catalan.CtRates and the global inequality of Oai14Beal. -/

noncomputable section
namespace PowerPlus.Square
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Fiber

private lemma arch_real {u w a b : ℝ} (hw : 0 ≤ w) (hbig : 2^64 ≤ u)
    (hwu : w^2 ≤ u) (ha : a ≤ 2 * √w) (hb : b ≤ √u + 2 * √w) :
    √a + √b ≤ √(√u) * 1.02 := by
  have hu : 0 < u := by linarith
  have hlarge : 65536 ≤ √(√u) := by
    rw [le_sqrt (by norm_num) (by positivity), le_sqrt (by norm_num) hu.le]
    linarith only [hbig]
  have hthin : 256 * √(√w) ≤ √(√u) := by
    have hw' := (le_sqrt hw hu.le).mpr hwu
    have h1 : 65536 * √w ≤ √u := by
      have h2 := mul_le_mul_of_nonneg_left (sqrt_le_sqrt hw') (by norm_num : (0:ℝ) ≤ 65536)
      have h3 := mul_le_mul_of_nonneg_right hlarge (sqrt_nonneg (√u))
      rw [← sq, sq_sqrt (sqrt_nonneg u)] at h3
      exact h2.trans h3
    rw [le_sqrt (by positivity) (sqrt_nonneg _),mul_pow,sq_sqrt (sqrt_nonneg _)]
    linarith
  have ha' : √a ≤ 2 * √(√w) := by
    apply sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, sq_sqrt (sqrt_nonneg _)]
    linarith [sqrt_nonneg w]
  have hb' : √b ≤ √(√u) + 2 * √(√w) := by
    apply sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [add_sq, mul_pow, sq_sqrt (sqrt_nonneg _), sq_sqrt (sqrt_nonneg _)]
    exact hb.trans (by linarith [show 0 ≤ 2 * √(√u) * √(√w) by positivity, sqrt_nonneg w])
  linarith

variable {u w z : ℕ} {M j : ℝ}

private lemma arch_complex (hw : 0 < w) (hbig : 2^64 ≤ u) (hwu : w^2 ≤ u)
    (he : u + w = z^2) {s : ℂ} (hs : s^2 = (w : ℂ)) :
    let T := (s + z) / (scale u : ℂ)
    let Y := (s - z) / (scale u : ℂ)
    four.arch (T+Y) Y ≤ log u / 4 - log (scale u) / 2 + 0.02 := by
  intro T Y
  have hu : (0:ℝ) < u := Nat.cast_pos.mpr (by omega)
  have hw' : (0:ℝ) < w := Nat.cast_pos.mpr hw
  have hp : (0:ℝ) < scale u := Nat.cast_pos.mpr (scale_pos u)
  have hns : ‖s‖ = √(w:ℝ) := by
    rw [← Real.sqrt_sq (norm_nonneg s), ← norm_pow, hs, Complex.norm_natCast]
  have hn2 : ‖2*s‖ = 2 * √(w:ℝ) := by rw [norm_mul,Complex.norm_ofNat,hns]
  have hnz : ‖s-z‖ ≤ √(u:ℝ) + 2 * √(w:ℝ) := by
    apply (norm_sub_le _ _).trans
    rw [hns, Complex.norm_natCast, add_comm]
    have hz : (z:ℝ) ≤ √(u:ℝ) + √(w:ℝ) := by
      have h : (z:ℝ)^2 = (u:ℝ) + (w:ℝ) := by exact_mod_cast he.symm
      nlinarith only [h, sq_sqrt hu.le, sq_sqrt hw'.le, sqrt_nonneg (u:ℝ),
        sqrt_nonneg (w:ℝ), mul_nonneg (sqrt_nonneg (u:ℝ)) (sqrt_nonneg (w:ℝ))]
    linarith only [hz]
  have hle := arch_real hw'.le (by exact_mod_cast hbig : (2:ℝ)^64 ≤ u)
    (by exact_mod_cast hwu) hn2.le hnz
  have hpos : 0 < √‖2*s‖ + √‖s-z‖ := by rw [hn2]; positivity
  have hl := log_le_log hpos hle
  rw [log_mul (by positivity) (by norm_num), log_sqrt (sqrt_nonneg _), log_sqrt hu.le] at hl
  have hX : T+Y = 2*s / (scale u : ℂ) := by dsimp [T,Y]; ring
  rw [hX, Fiber.arch, d_four, show (2:ℝ)/4 = 1/2 by norm_num, ← sqrt_eq_rpow, ← sqrt_eq_rpow]
  unfold Y
  rw [norm_div, norm_div, Complex.norm_natCast, sqrt_div (by positivity), sqrt_div (by positivity),
      ← add_div, log_div hpos.ne' (by positivity), log_sqrt hp.le]
  linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 1.02 by norm_num)]

set_option maxHeartbeats 600000 in
theorem bound (hu : 0 < u) (hw : 0 < w) (ho : Odd w) (hz : 0 < z)
    (he : u + w = z^2) (cop : Nat.Coprime u w)
    (hbig : 2^64 ≤ u) (hwu : w^2 ≤ u)
    (hvalid : four.Valid M j)
    (ht : ∀ p : Nat.Primes, p.val ∣ u → M ≤ ord p u - 2 * v2 p) :
    j/2 * log u - (7/8 * log w + fee u j * log 2) ≤
      max 9 (log u / 4 - log (scale u) / 2 + 0.02) + (2.020 + log 2) := by
  have hg : Global Shape.Local := global_of_spectral Spectral.inequality localBridge
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (w:Qbar) (by decide : 0 < 2)
  let S (b : Bool) := bif b then s else -s
  have hS (b : Bool) : S b ^ 2 = (w : Qbar) := by cases b <;> simp [S,hs]
  let T (b : Bool) := (S b + z) / (scale u : Qbar)
  let Y (b : Bool) := (S b - z) / (scale u : Qbar)
  let X (b : Bool) := T b + Y b
  have hd : (scale u : Qbar) ≠ 0 := Nat.cast_ne_zero.mpr (scale_pos u).ne'
  have hprod (b : Bool) : (S b + z) * (S b - z) ≠ 0 := by
    have heq : (S b + z) * (S b - z) = -(u:Qbar) := by
      rw [← sq_sub_sq, hS b, ← Nat.cast_pow, ← he, Nat.cast_add]; ring
    rw [heq]
    exact neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hu.ne')
  have hf : four.Family X Y := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro b
      have hn : S b ≠ 0 := by
        intro h
        have h0 := hS b
        rw [h,zero_pow (by decide : (2:ℕ) ≠ 0)] at h0
        exact Nat.cast_ne_zero.mpr hw.ne' h0.symm
      rw [show X b = 2 * S b / (scale u : Qbar) by dsimp [X,T,Y]; ring]
      exact div_ne_zero (mul_ne_zero (by norm_num) hn) hd
    · intro b
      exact div_ne_zero (right_ne_zero_of_mul (hprod b)) hd
    · intro b h
      have hn : T b ≠ 0 := div_ne_zero (left_ne_zero_of_mul (hprod b)) hd
      exact hn (add_right_cancel (h.trans (zero_add (Y b)).symm))
    · intro h; cases h
    · intro σ b
      have hm : σ (S b) ^ 2 = s ^ 2 := by
        rw [← map_pow, hS, map_natCast, hs]
      obtain ⟨c,hc⟩ : ∃ c : Bool, σ (S b) = S c := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hm with h|h
        · exact ⟨true,h⟩
        · exact ⟨false,h⟩
      exact ⟨c,by simp only [X,T,Y,map_div₀,map_add,map_sub,map_natCast,hc]⟩
  let g (p : Nat.Primes) := j/2 * ord p u - (7/8 * ord p w + fee u j * v2 p)
  have hsum : HasPrimeSum g (j/2 * log u - (7/8 * log w + fee u j * log 2)) :=
    ((HasPrimeSum.factorization u).const_mul (j/2)).sub
      (((HasPrimeSum.factorization w).const_mul (7/8)).add (HasPrimeSum.two.const_mul (fee u j)))
  refine le_trans (Fiber.bound hg hvalid hf hsum (le_max_left 9
    (log u / 4 - log (scale u) / 2 + 0.02)) ?_ ?_) ?_
  · intro σ b
    apply le_trans _ (le_max_right _ _)
    simp only [X,T,Y,map_add,map_sub,map_div₀,map_natCast]
    exact arch_complex hw hbig hwu he (s := σ (S b)) (by rw [← map_pow,hS,map_natCast])
  · intro p σ
    have hM : 4 ≤ M := by simpa [minM] using hvalid.lower
    have hm (b : Bool) := local_pair (j := j) hu hw ho hz he cop hM (ht p)
      (s := σ (S b)) (by rw [← map_pow,hS,map_natCast])
    refine ⟨fun b => localGain p u w j (σ (T b)), ?_, ?_⟩
    · intro b
      simp only [X,T,Y,map_add,map_sub,map_div₀,map_natCast]
      exact (hm b).1
    · rw [Fintype.card_bool,Nat.cast_ofNat,Fintype.sum_bool]
      have htneg : σ (T false) = -σ (Y true) := by
        rw [← map_neg]
        congr 1
        simp only [T,Y,S,Bool.cond_true,Bool.cond_false]
        ring
      rw [htneg]
      simp only [T,Y,map_add,map_sub,map_div₀,map_natCast]
      exact (hm true).2
  · rw [Fintype.card_bool]
    exact add_le_add le_rfl CatalanFour.exp_two

end PowerPlus.Square
end
