import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A069MarkedArithmetic

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- Chowla.MarkedArithmetic.Uniform
noncomputable section
noncomputable section
open Finset
namespace ArrayChowla.MarkedArithmetic

open Real ArrayChowla.Levels

/-- The constant can be chosen before the bands, the number of marks,
the window lengths, or the integer shifts. -/
theorem uniform_direct (d : ℕ) (hd : 1 ≤ d) (c : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → Finset ℕ}
      {P U H N : ℝ}, Data A P U H N →
      ∀ {M n : ℕ} {p B L r : ℝ},
      Range (Fintype.card ι) n P U H N L r → Tests (2^(d+1)) C p B r →
      exp (exp r/r) ≤ P → P ≤ M → (M:ℝ) ≤ exp L →
      ∀ (a : ℤ) (f : ℕ → ℤ → ℂ), (∀ j ∈ range n, Allowed d c M p B (f j)) →
      (∑ j ∈ range n, corr M (v A (a+j)) (f j)) ≤ 5*n*exp (-p/16) := by
  obtain ⟨C,hC,hdet⟩ := detector d hd c
  refine ⟨C,hC,?_⟩
  intro ι _ _ A P U H N h M n p B L r w ht hP hpM hm a f hf
  have Hf := w.feasible ht hP hpM hm
  have hM : 0 < M := Nat.cast_pos.mp (zero_lt_one.trans_le (w.pmin.trans hpM))
  let _ : NeZero M := ⟨hM.ne'⟩
  let q := (p+C)^C+B
  have hp := Hf.sizes.p_pos
  have hA : 1 ≤ exp (p/2) := one_le_exp_iff.mpr (by positivity)
  have hc (j : ℕ) (hj : j ∈ range n) :=
    hdet p B hp.le (2*M) M Hf.length _ (exp (-q)) hA (exp_pos _).le
      (highOrder (2^(d+1)) C p B) (v A (a+j)) (f j) (hf j hj)
  apply (h.sliding Hf.dimension Hf.width Hf.span
    (by positivity) (by positivity) Hf.sizes.rpos (exp_pos (-p/8)) a f hc).trans
  exact Hf.sizes.recombine (Nat.cast_nonneg n) Hf.second Hf.high Hf.cube

theorem uniform_windows (d : ℕ) (hd : 1 ≤ d) (c : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → Finset ℕ}
      {P U H N : ℝ}, Data A P U H N →
      ∀ {M n : ℕ} {p B L r : ℝ},
      Range (Fintype.card ι) n P U H N L r → Tests (2^(d+1)) C p B r →
      exp (exp r/r) ≤ P → P ≤ M → (M:ℝ) ≤ exp L →
      ∀ (a : ℕ) (f : ℕ → ℕ → ℂ), (∀ x ∈ Ico a (a+n), AllowedOn d c M p B x (f x)) →
      (∑ x ∈ Ico a (a+n), ‖∑ i ∈ range M, ((ρ A (↑(x+i):ℤ)-1:ℝ):ℂ)*f x (x+i)‖)
        ≤ 5*n*M*exp (-p/16) := by
  obtain ⟨C,hC,hdet⟩ := uniform_direct d hd c
  refine ⟨C,hC,?_⟩
  intro ι _ _ A P U H N h M n p B L r w ht hP hpM hm a f hf
  have hs (j : ℕ) (hj : j ∈ range n) := hf (a+j)
    (mem_Ico.mpr ⟨by omega, Nat.add_lt_add_left (mem_range.mp hj) _⟩)
  unfold AllowedOn at hs
  choose! g hg he using hs
  have hsum := hdet h w ht hP hpM hm a g hg
  rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]
  calc
    _ = (M:ℝ) * ∑ j ∈ range n, corr M (v A (a+j)) (g j) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      rw [← Int.natCast_add]
      exact (corr_eq _ _ _ _ _ (he j hj)).symm
    _ ≤ M * (5*n*exp (-p/16)) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

theorem uniform_nu (d : ℕ) (hd : 1 ≤ d) (c : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {S : Finset ℕ} {P Y H : ℝ}, BandBounds S P Y H →
      ∀ (j : ℕ) {M n : ℕ} {p B L r : ℝ},
      Range j n P 2 H (2*Y) L r → Tests (2^(d+1)) C p B r →
      exp (exp r/r) ≤ P → P ≤ M → (M:ℝ) ≤ exp L →
      ∀ (a : ℕ) (f : ℕ → ℕ → ℂ), (∀ x ∈ Ico a (a+n), AllowedOn d c M p B x (f x)) →
      (∑ x ∈ Ico a (a+n), ‖∑ i ∈ range M, ((Band.ν S j (x+i)-1:ℝ):ℂ)*f x (x+i)‖)
        ≤ 5*n*M*exp (-p/16) := by
  obtain ⟨C,hC,hdet⟩ := uniform_windows d hd c
  refine ⟨C,hC,?_⟩
  intro S P Y H h j M n p B L r
  simpa only [Fintype.card_fin,ρ_repeat] using! hdet (h.repeat j) (M:=M) (n:=n) (p:=p) (B:=B) (L:=L) (r:=r)

theorem uniform_joint :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {S T : Finset ℕ} {P Y Z H : ℝ},
      BandBounds S P Y H → BandBounds T P Z H → Y ≤ Z → Disjoint S T →
      ∀ (j : ℕ) {M n : ℕ} {p L r : ℝ},
      Range (j+1) n P 2 H (2*Z) L r → Tests 4 C p 0 r →
      exp (exp r/r) ≤ P → P ≤ M → (M:ℝ) ≤ exp L →
      ∀ a : ℕ, (∑ x ∈ Ico a (a+n), |∑ i ∈ range M,
        (Band.ν S j (x+i)*Band.mark T (x+i)-1)|)
        ≤ 5*n*M*exp (-p/16) := by
  obtain ⟨C,hC,hdet⟩ := uniform_windows 1 le_rfl 1
  refine ⟨C,hC,?_⟩
  intro S T P Y Z H h hT hyz hd j M n p L r w ht hP hpM hm a
  have H' := hdet (h.pair hT hyz j 1) (M:=M) (n:=n) (p:=p) (B:=0) (L:=L) (r:=r)
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at H'
  have hh := H' w ht hP hpM hm a (fun _ _ => 1) (fun x _ => allowed_one M
    (by linarith only [ht.p_lower]) x)
  simpa only [ρ_joint h.prime hT.prime hd,mul_one,← Complex.ofReal_sum,
    Complex.norm_real,Real.norm_eq_abs] using! hh

end ArrayChowla.MarkedArithmetic
end
end

-- Chowla.PeriodicTwists.Moments
/-! # Positive initial segments of powers of the mark

The zero-shift system of congruences always contains zero. Including it
first, then subtracting it for each tuple, pays for the unit error in
the congruence count. No relation between the length of the interval
and the product of the prime band endpoints is needed.
-/

noncomputable section

noncomputable section
open Finset
open scoped BigOperators

namespace ArrayChowla.PeriodicTwists
open MarkedArithmetic

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {A : ι → Finset ℕ} {P U H N : ℝ}

omit [DecidableEq ι] [DecidableEq κ] in
private theorem event_positive (h : Data A P U H N)
    (w : Tuple (rows κ A)) (n : ℕ) :
    ∑ t ∈ range n, event (row ((flatten κ A).symm w)) (fun _ => 0) (1+t) ≤
      ((n:ℝ)+1)*cost ∅ (primes w) := by
  have hsol (x : ℤ) (_ : ∀ k, (row ((flatten κ A).symm w) k:ℤ) ∣ x+(0:ℤ)) :
      (rad (primes (flatten κ A ((flatten κ A).symm w))):ℝ)⁻¹ ≤ cost ∅ (primes w) := by
    rw [Equiv.apply_symm_apply]
    exact cost_bound _ _ fun p hp => ((h.matrix κ).mem _ hp).1
  have hu := h.event_upper ((flatten κ A).symm w) (fun _ => 0) 0 (n+1)
    (cost_nonneg ∅ (primes w)) hsol
  rw [sum_range_succ'] at hu
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,zero_add] at hu
  have h0 : event (row ((flatten κ A).symm w)) (fun _ => 0) 0 = 1 :=
    event_yes (fun _ => dvd_zero _)
  rw [h0,add_comm (1:ℝ)] at hu
  simpa only [add_comm (1:ℤ)] using (le_of_add_le_add_right hu)

theorem moment_positive (h : Data A P U H N) (n : ℕ) :
    moment A (fun _ : κ => 0) 1 n ≤
      ((n:ℝ)+1)*(H*(U+Fintype.card (κ × ι)))^Fintype.card (κ × ι) := by
  have hm := h.matrix κ
  have hh := zero_le_one.trans h.hpos
  have hu := h.upos
  have he : raw A (fun _ : κ => 0) 1 n ≤ ((n:ℝ)+1) *
      (U+Fintype.card (κ × ι))^Fintype.card (κ × ι) := by
    refine (sum_le_sum (s := univ) (fun w _ => event_positive (κ := κ) h w n)).trans ?_
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [card_empty,Nat.cast_zero,add_zero] using
      sum_cost ∅ (rows κ A) h.upos hm.massLe
  rw [moment_eq]
  apply (mul_le_mul_of_nonneg_left he (inv_nonneg.mpr hm.combined_pos.le)).trans
  refine (mul_le_mul_of_nonneg_right hm.combined_inv_le (by positivity :
    0 ≤ ((n:ℝ)+1)*(U+Fintype.card (κ × ι))^Fintype.card (κ × ι))).trans_eq ?_
  rw [mul_pow]
  ring

omit [Fintype κ] [DecidableEq κ] in
theorem second_segment (h : Data A P U H N) (n : ℕ) :
    ∑ m ∈ Icc 1 n, ρ A (m:ℤ)^2 ≤
      ((n:ℝ)+1)*((H*(U+2*Fintype.card ι))^Fintype.card ι)^2 := by
  have hu := moment_positive (κ := Fin 2) h n
  rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  simp only [moment,add_zero,prod_const,card_univ,Fintype.card_fin,
    Fintype.card_prod,Nat.cast_mul,Nat.cast_ofNat] at hu
  rw [← pow_mul, Nat.mul_comm _ 2]
  simpa only [Nat.cast_add,Nat.cast_one] using hu

end ArrayChowla.PeriodicTwists
end
end

-- Chowla.PeriodicTwists.Second
/-! # Second moments for the Mellin windows -/

noncomputable section

noncomputable section
open Finset

namespace ArrayChowla.PeriodicTwists
open MarkedArithmetic Levels

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {A : ι → Finset ℕ} {P H N c X U : ℝ}

theorem second_window (h : Data A P 2 H N) (hX : 1 ≤ X) (hc : 0 ≤ c) (hc8 : c ≤ 8)
    (hU : 3*(H*(2+2*Fintype.card ι))^Fintype.card ι ≤ U) :
    ∑ n ∈ Icc ⌈X / 4⌉₊ ⌊c*X⌋₊, ρ A (n:ℤ)^2 ≤ X*U^2 := by
  have hx := zero_lt_one.trans_le hX
  have hh := zero_lt_one.trans_le h.hpos
  have h1 : 1 ≤ ⌈X / 4⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have h2 : (⌊c*X⌋₊:ℝ)+1 ≤ 9*X := by
    linarith [Nat.floor_le (mul_nonneg hc hx.le), mul_le_mul_of_nonneg_right hc8 hx.le]
  have hs : Icc ⌈X / 4⌉₊ ⌊c*X⌋₊ ⊆ Icc 1 ⌊c*X⌋₊ :=
    fun _ h => mem_Icc.mpr ⟨h1.trans (mem_Icc.mp h).1, (mem_Icc.mp h).2⟩
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)).trans ?_
  refine (second_segment h _).trans ((mul_le_mul_of_nonneg_right h2 (sq_nonneg _)).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hU 2) hx.le)
  apply le_of_eq
  ring

variable {S T : Finset ℕ} {Y Z : ℝ} {j : ℕ}

theorem second_nu (hS : BandBounds S P Y H) (hX : 1 ≤ X)
    (hU : 3*(H*(2+2*(j:ℝ)))^j ≤ U) :
    ∑ n ∈ Icc ⌈X / 4⌉₊ ⌊4*X⌋₊, Band.ν S j n ^ 2 ≤ X*U^2 := by
  have hu := second_window (hS.repeat j) hX (c := 4) (by norm_num) (by norm_num)
    (U := U) (by simpa only [Fintype.card_fin] using hU)
  simpa only [ρ_repeat] using hu

theorem second_joint (hS : BandBounds S P Y H) (hT : BandBounds T P Z H)
    (hd : Disjoint S T) (hYZ : Y ≤ Z) (hX : 1 ≤ X)
    (hU : 3*(H*(2+2*((j:ℝ)+1)))^(j+1) ≤ U) :
    ∑ n ∈ Icc ⌈X / 4⌉₊ ⌊8*X⌋₊, (Band.ν S j n * Band.mark T n)^2 ≤ X*U^2 := by
  have hu := second_window (hS.pair hT hYZ j 1) hX (c := 8) (by norm_num) (by norm_num)
    (U := U) (by simpa only [Fintype.card_sum,Fintype.card_fin,Nat.cast_add,Nat.cast_one] using hU)
  simpa only [ρ_joint hS.prime hT.prime hd] using hu

end ArrayChowla.PeriodicTwists
end
end
