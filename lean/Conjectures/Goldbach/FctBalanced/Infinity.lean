import Conjectures.Goldbach.FctBalanced.Distance

/-
SPDX-License-Identifier: Apache-2.0
The archimedean part of the comparison, summed over the twelve branches.
-/
noncomputable section
namespace SquareProfile
open OAI.NumberTheory.Beal.Cyclic Real Finset
open OrderTriple

variable {Y a e i : ℂ}

lemma cost_bound (hi : i^2 = -1) (h : Point Y a e) (hy : far Y) :
    SquareProfile.cost (mark i a e) ≤ (log 2 + log ‖A a‖)/2 + 0.0075 := by
  have hx := disk h hy
  have hl : 1.65 ≤ ‖A a‖ := by
    have hu := norm_sub_norm_le (2:ℂ) (A a)
    rw [norm_sub_rev] at hu
    norm_num at hu
    linarith
  have hn : 0 < ‖A a‖ := by linarith
  have ht := norm_pos_iff.mpr (mark_ne hi h.aux)
  have he : (‖mark i a e‖ + ‖mark i a e‖⁻¹)^2 ≤
      (2*‖A a‖)^2 * 1.03 := by
    rw [norm_mark hi h.aux]
    nlinarith [error_bound hx]
  have hu := log_le_log (by positivity) he
  rw [log_pow,log_mul (by positivity) (by norm_num),log_pow,
    log_mul (by norm_num) hn.ne',Nat.cast_ofNat] at hu
  rw [cost,← log_div (by positivity) ht.ne',
    show (1+‖mark i a e‖^2)/‖mark i a e‖ = ‖mark i a e‖ + ‖mark i a e‖⁻¹ by field_simp; ring]
  linarith only [hu, log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1.03)]

lemma arch_bound {a e : Index → ℂ} (hi : i^2 = -1) (h : Family Y a e) (hy : far Y) :
    ∑ j, SquareProfile.cost (mark i (a j) (e j)) ≤ 8.408 := by
  have hn : Y ≠ 0 := by intro he; unfold far at hy; rw [he,norm_zero] at hy; norm_num at hy
  have hp : ∑ j, log ‖A (a j)‖ = 12*log 2 := by
    rw [← Real.log_prod (fun j _ => norm_ne_zero_iff.mpr ((h.pt j).ne hn).1),
      ← norm_prod,h.prodA,norm_pow,log_pow]
    norm_num
  refine (Finset.sum_le_sum fun j _ => cost_bound hi (h.pt j) hy).trans ?_
  rw [sum_add_distrib,← sum_div,sum_add_distrib,hp]
  norm_num [Index]
  linarith only [log_two_lt_d9]

lemma identifies {Y i a e : Qbar} (hi : i^2 = -1) (h : Point Y a e)
    (hy : ∀ σ : Qbar →+* ℂ, far (σ Y)) : Identifies i (mark i a e) := by
  intro σ τ ht
  rw [map_mark,map_mark] at ht
  exact separate (by rw [← map_pow,hi,map_neg,map_one])
    (by rw [← map_pow,hi,map_neg,map_one]) (h.map σ) (h.map τ) (hy σ) (hy τ) ht

lemma compare_family {Y i : Qbar} {a e : Index → Qbar} {g : Nat.Primes → ℝ}
    (hi : i^2 = -1) (h : Family Y a e)
    (hy : ∀ σ : Qbar →+* ℂ, far (σ Y)) (hg : g.HasFiniteSupport)
    (hl : ∀ (p : Nat.Primes) (σ : Qbar →+* PadicAlgCl p.val),
      Earnings p (fun j => mark (σ i) (σ (a j)) (σ (e j))) (g p)) :
    primeSum g ≤ 3.452 := by
  have h₁ := comparison (t:=fun j => mark i (a j) (e j)) (H:=8.408) hi
    (fun j => identifies hi (h.pt j) hy) hg
    (fun σ => by
      simp_rw [map_mark]
      exact arch_bound (by rw [← map_pow,hi,map_neg,map_one]) (h.map σ) (hy σ))
    (fun p σ => by simp_rw [map_mark]; exact hl p σ)
  norm_num [Index] at h₁ ⊢
  exact h₁

end SquareProfile
end
