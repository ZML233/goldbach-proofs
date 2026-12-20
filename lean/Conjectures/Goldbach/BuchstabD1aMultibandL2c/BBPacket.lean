import Conjectures.Goldbach.BuchstabD1aMultibandL2c.BBInterface
import Conjectures.Goldbach.BuchstabD1aMultibandL2c.HybridMark

/- Adapted from PortWangSieveSbbSameBandPairLowerPremise/PackExpansion.lean,
   Goldbach-Proofs contributors, Apache-2.0. A marked row may range over a
   whole narrow window. Its logarithmic error is charged once, independent
   of the degree of the Rosser term. -/
noncomputable section
namespace L2cCurve
open Finset Dyadic2k.RI Goldbach.Dyadic2k.HighModulus
open WangS1.Split (Bounded Length Rough mass Rows split_mul one_value support_iff)
open BB.Pack (Expansion Limits mask mask_identity)
open private BB.Pack.packet from Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.PackExpansion
open private BB.Pack.log_list from Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.PackExpansion

variable {k m : ℕ} {ι : Type} {v e : ι → ℝ} {g : ι → ArithmeticFunction ℂ}

theorem bb_lower_prod
    (h : ∀ i n, g i n ≠ 0 →
      (v i - e i) * Real.log (2^k:ℝ) ≤ Real.log (n:ℝ) + Real.log 2)
    (l : List ι) (hk : l.length*250000 ≤ k) (hc : mass e l ≤ 0.000006)
    {seed : ArithmeticFunction ℂ} {n : ℕ} (hn : (seed * (l.map g).prod) n ≠ 0) :
    (2^k:ℝ)^(mass v l - 1/100000) ≤ n := by
  obtain ⟨a,b,rfl,ha,hb⟩ := split_mul hn
  have ha' : 0 < a := Nat.pos_of_ne_zero fun he => ha (by simp [he])
  have hb' : 0 < b := Nat.pos_of_ne_zero fun he => hb (by simp [he])
  refine le_trans ?_ (Nat.cast_le.mpr (Nat.le_mul_of_pos_left b ha'))
  rw [Real.rpow_def_of_pos (by positivity),← Real.le_log_iff_exp_le (by positivity)]
  have hlen : (l.length:ℝ)*250000 ≤ k := by exact_mod_cast hk
  have hlog := mul_le_mul_of_nonneg_right hlen (Real.log_pos (by norm_num : (1:ℝ)<2)).le
  have ht := BB.Pack.log_list (v:=fun i => v i - e i) h l hb
  have hm : mass (fun i => v i - e i) l = mass v l - mass e l := by
    clear hn hk hc hb hlen hlog ht
    induction l with
    | nil => simp [mass]
    | cons i l ih =>
      simp only [WangS1.Split.mass_cons,ih]
      ring
  rw [hm] at ht
  have hδ := mul_le_mul_of_nonneg_right hc (Real.log_nonneg
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) : (1:ℝ) ≤ 2^k))
  rw [Real.log_pow] at ht hδ ⊢
  linarith only [hlog,ht,hδ]

theorem bb_submass {l b d : List (Fin m)} {err : Fin m → ℝ}
    (hp : (List.finRange m).Perm (l ++ b ++ d)) (he : ∀ i, 0 ≤ err i)
    (hc : mass err (List.finRange m) ≤ 0.000006) : mass err l ≤ 0.000006 := by
  have h (x : List (Fin m)) : 0 ≤ mass err x := by
    induction x with
    | nil => simp [mass]
    | cons i x ih =>
      rw [WangS1.Split.mass_cons]
      exact add_nonneg (he i) ih
  have hh : mass err (List.finRange m) = mass err (l ++ b ++ d) :=
    (hp.map err).sum_eq
  rw [hh,WangS1.Split.mass_append,WangS1.Split.mass_append] at hc
  linarith only [hc,h b,h d]

set_option maxHeartbeats 260000 in
theorem bb_box {r k J : ℕ} {ν : ℝ} {v err : Fin r → ℝ}
    {l b d : List (Fin r)} {S : Fin r → Finset ℕ} {seed : ArithmeticFunction ℂ}
    {ξ : Type} [Fintype ξ] (w : ξ → ℂ) (g : ξ → Fin r → ArithmeticFunction ℂ)
    {c : ℕ → ℂ} (hk : (r+2)*250000 ≤ k) (hJ : r+1 ≤ J)
    (he : (List.finRange r).Perm (l ++ b ++ d))
    (hz : Limits ν (mass v l) (mass v b) (mass v d))
    (hs : Bounded 0 seed) (hl : Length k (1/100000) seed)
    (he' : ∀ i, 0 ≤ err i)
    (hc' : mass err (List.finRange r) ≤ 0.000006)
    (hS : ∀ i p, p ∈ S i → Nat.Prime p ∧ p ∉ r3Primes (2^k) ∧
      (p:ℝ) ≤ (2^k:ℝ)^(v i) ∧ (v i - err i) * Real.log (2^k:ℝ) ≤ Real.log (p:ℝ) + Real.log 2)
    (hg : ∀ a i n, ‖g a i n‖ ≤ 1 ∧ (g a i n ≠ 0 → n ∈ S i))
    (hsq : ∀ x ∈ Fintype.piFinset S, (∑ a, w a * ∏ i, g a i (x i)) ≠ 0 → Function.Injective x)
    (hc : ∀ n, c n = ∑ x ∈ Fintype.piFinset S,
      (∑ a, w a * ∏ i, g a i (x i)) * (if n = ∏ i, x i then 1 else 0)) :
    Expansion k J ν (fun n => (∑ e ∈ n.divisors, seed e * c (n/e)).re) (8 * ∑ a, ‖w a‖) := by
  have hlen : l.length + b.length + d.length = r := by
    simpa only [List.length_append,List.length_finRange] using he.length_eq.symm
  let U (a : ξ) := (l.map (g a)).prod
  let B (a : ξ) := (b.map (g a)).prod
  let D (a : ξ) := mask (d.map (g a)).prod
  let component (a : ξ) (n : ℕ) := (w a * (seed * U a * (B a * D a)) n).re
  have hpiece (a : ξ) : Expansion k J ν (component a) (8 * ‖w a‖) := by
    have hrows : Rows k v (g a) := by
      refine ⟨fun i n => (hg a i n).1,fun i n hn => (hS i n ((hg a i n).2 hn)).2.2.1,?_⟩
      intro i n hn
      obtain ⟨hp,hs',_⟩ := hS i n ((hg a i n).2 hn)
      refine support_iff.mpr ⟨hp.pos,fun p hp' hd => ?_⟩
      rwa [(Nat.prime_dvd_prime_iff_eq hp' hp).mp hd]
    have hf : Bounded (0 + l.length + 1) (seed * U a) :=
      convolution_norm_le_divisors_pow hs (hrows.bound_list l)
    refine BB.Pack.packet (w a) hz (hf.mono (by omega))
      ((hrows.bound_list b).mono (by omega)) ((hrows.bound_list d).mono (by omega))
      ((hl.mul (hrows.length_list l)).mono (by linarith)) ?_
      (hrows.length_list b) (hrows.length_list d) (hrows.rough_list b) (hrows.rough_list d)
    exact fun _ hn => bb_lower_prod (e := err) (seed := seed) (k := k) (v := v) (g := g a)
      (fun i n h' => (hS i n ((hg a i n).2 h')).2.2.2) l ((Nat.mul_le_mul_right 250000 (show l.length ≤ r+2 by omega)).trans hk)
      (bb_submass he he' hc') hn
  have hsum (n : ℕ) : c n = ∑ a, w a * (U a * (B a * D a)) n :=
    (hc n).trans (mask_identity w g he (fun i p hp => (hS i p hp).1)
      (fun a i n => (hg a i n).2) hsq n).symm
  apply (Expansion.sum component (fun a => 8 * ‖w a‖) hpiece).transfer
  · rw [← mul_sum]
  intro n
  simp_rw [hsum,mul_sum]
  rw [sum_comm,Complex.re_sum]
  refine sum_congr rfl fun a _ => ?_
  unfold component
  rw [mul_assoc seed,convolution_apply,mul_sum]
  exact congrArg Complex.re (sum_congr rfl fun e _ => by ring)

end L2cCurve
end
