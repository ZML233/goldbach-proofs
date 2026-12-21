import Conjectures.Goldbach.BuchstabD1aMultibandL4.Edge.Bill

/- SPDX-License-Identifier: Apache-2.0
The upper sieve argument and the estimate for discarded logarithmic
inputs adapt PortWangSieveS1BaseCountLowerPremise/Sieve.lean and
BuchstabD1aMultibandL2c/{Compare,PrimeInput}.lean, Goldbach-Proofs contributors.
Here the comparison weight need only majorize the primes above N^(1-delta).
-/
noncomputable section
namespace L4Edge
open Finset Filter WangSieve Dyadic2k.RI L2cCurve
open L2c07.Ordered (factor T hit_rect T_sum)
open scoped Classical

variable {N k p x : ℕ} {a b g η m κ e : ℝ} {A B : Weight}

def smallCost (N : ℕ) := (N:ℝ)^(1-delta) * (Real.log N * 4)

theorem small_cost_le (he : 0 < e) :
    ∀ᶠ N : ℕ in atTop, smallCost N ≤ e * base N := by
  have ho := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num [delta] : 0 < delta)).bound
    (by positivity : 0 < e/8)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually ho,eventually_gt_atTop 1] with N hn hN
  simp only [Real.rpow_two,Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) delta)] at hn
  have hs : Real.log N ^ 2 ≤ e/8 * (N:ℝ)^delta := (le_abs_self _).trans hn
  have hl := Real.log_pos (by exact_mod_cast hN : (1:ℝ) < N)
  have hp : (0:ℝ) < N := by positivity
  rw [smallCost,base,← mul_div_assoc,le_div_iff₀ hl]
  calc
    _ = 4 * (N:ℝ)^(1-delta) * Real.log N ^ 2 := by ring
    _ ≤ 4 * (N:ℝ)^(1-delta) * (e/8 * (N:ℝ)^delta) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = e * (1/2 * ((N:ℝ)^(1-delta) * (N:ℝ)^delta)) := by ring
    _ = e * (1/2 * N) := by rw [← Real.rpow_add hp,sub_add_cancel,Real.rpow_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (sing_half N) (Nat.cast_nonneg _)) he.le

private theorem tiny_sum (hN : 1 < N) :
    (∑ p ∈ primeInputs N, if expo N p < 1-delta then Real.log N * 4 else 0) ≤
      smallCost N := by
  let U := (primeInputs N).filter fun p => expo N p < 1-delta
  have hl := Real.log_pos (by exact_mod_cast hN : (1:ℝ) < N)
  have hs : U ⊆ Icc 1 ⌊(N:ℝ)^(1-delta)⌋₊ := by
    intro p hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    have hpos := (mem_filter.mp hp).2.1.pos
    refine mem_Icc.mpr ⟨hpos,Nat.le_floor ?_⟩
    rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_rpow (by positivity)]
    exact ((div_lt_iff₀ hl).mp he).le
  have hc : U.card ≤ ⌊(N:ℝ)^(1-delta)⌋₊ := by
    simpa [Nat.card_Icc] using card_le_card hs
  rw [← sum_filter,sum_const,nsmul_eq_mul,smallCost]
  exact mul_le_mul_of_nonneg_right
    ((Nat.cast_le.mpr hc).trans (Nat.floor_le (by positivity))) (by positivity)

private theorem hit_le (hN : 1 < N) (ha : 0.3328 ≤ a) (hx : x ≠ 0) (hxN : x ≤ N) :
    (∑ q ∈ marked N a b, factor x q) ≤ 4 := by
  let S := (marked N a b).filter (fun q => q ∣ x)
  have hs : S ⊆ x.primeFactors := by
    intro q hq
    obtain ⟨hq,hd⟩ := mem_filter.mp hq
    exact Nat.mem_primeFactors.mpr ⟨(WangS4.mem_marks.mp hq).2.1,hd,hx⟩
  have hd : (∏ q ∈ S, q) ∣ x :=
    (prod_dvd_prod_of_subset _ _ id hs).trans (Nat.prod_primeFactors_dvd x)
  have hh : (N:ℝ)^(a * S.card) ≤ N := by
    rw [Real.rpow_mul_natCast (Nat.cast_nonneg N),← prod_const]
    calc
      _ ≤ ∏ q ∈ S, (q:ℝ) := Finset.prod_le_prod₀ (fun _ _ => by positivity)
        (fun q hq => (WangS4.mem_marks.mp (mem_filter.mp hq).1).2.2.2.2.1)
      _ ≤ _ := by
        rw [← Nat.cast_prod]
        exact Nat.cast_le.mpr ((Nat.le_of_dvd (Nat.pos_of_ne_zero hx) hd).trans hxN)
  simp only [factor,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  change (S.card:ℝ) ≤ 4
  by_contra! h
  have he : (1:ℝ) < a * S.card := by nlinarith
  have ht := Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast hN : (1:ℝ) < N) he
  rw [Real.rpow_one] at ht
  exact ht.not_ge hh

private theorem hit_eq (he : Even N) (hp : p ∈ primeInputs N) :
    T [(a,b)] N (N-p) = ∑ q ∈ marked N a b, factor (N-p) q := by
  rw [T_sum he hp,hit_rect (by simp [L2c07.Ordered.windows])]
  change (∑ q ∈ marked N a b, factor (N-p) q) * 1 = _
  rw [mul_one]

private theorem hit_nn (N x : ℕ) (a b : ℝ) :
    0 ≤ ∑ q ∈ marked N a b, factor x q := by
  refine sum_nonneg fun q _ => ?_
  unfold factor
  split <;> norm_num

def SieveUpper (N : ℕ) (η g : ℝ) : Prop :=
  ∀ x ≠ 0, sieveSetIndicator (WangSieve.band η (cutR g) N) x ≤
    divisorSum (tail N η (cutR g) (g+0.000002) true) x

theorem sieve_upper (hg : 0 < g) : ∀ᶠ N : ℕ in atTop, ∀ η, SieveUpper N η g := by
  have hz : 0 ≤ cutR g := le_min (by norm_num) (by positivity)
  have hb : cutR g < g+0.000002 :=
    lt_of_le_of_lt (min_le_right _ _) (by linarith)
  filter_upwards [cut_level hz zero_lt_one (by simpa using hb : cutR g*1 < g+0.000002),
    (floor_power_tendsto (hz.trans_lt hb)).eventually_ge_atTop 2] with N hcut h2 η x hx
  rw [div_one, Real.rpow_one] at hcut
  have hD (p) (hp : p ∈ WangSieve.band η (cutR g) N) : p < ⌊(N:ℝ)^(g+0.000002)⌋₊ :=
    (Nat.cast_lt (α := ℝ)).mp ((band_mem.mp hp).2.2.2.2.trans_lt hcut)
  exact (rosser_divisor_sum_sandwich _ _ hx (fun _ hp => (band_info hp).1) hD h2).2

theorem trim (hL : Level N m) (hev : Even N) (hNk : N ≤ 2^k)
    (ha : 0.3328 ≤ a) (hg : g = 0.5709-b) (hη : η ≤ cutR g)
    (hs : SeedPair η κ N A B) (ht : SieveUpper N η g) :
    sifted primeInputs (T [(a,b)]) N ≤ Real.log N *
      (∑ n ∈ oddRange N, W N m n * divisorSum (line N η g (marked N a b) B) (N-n))
      + smallCost N := by
  let w := line N η g (marked N a b) B
  have hN := hL.size
  have hl := Real.log_pos (by exact_mod_cast hN : (1:ℝ) < N)
  have hcmp (x : ℕ) (hx : x ≠ 0) :
      (∑ q ∈ marked N a b, factor x q) * sieveSetIndicator (primeSet (7/100) N) x ≤
      divisorSum w x := by
    rw [show divisorSum w x = _ from
      (line_values hN hNk ha hg Subset.rfl hs.upper hη).2 x hx]
    refine mul_le_mul_of_nonneg_left ?_ (hit_nn ..)
    refine le_trans (sieve_sub (primeSet_mono hN.le (show cutR g ≤ 7/100 from min_le_left _ _)) _) ?_
    rw [sieve_split hN.le hη]
    exact mul_le_mul (hs.pointwise _ hx).2 (ht _ hx) (sieve_nonneg _ _)
      ((sieve_nonneg _ _).trans (hs.pointwise _ hx).2)
  have hnn (n : ℕ) (hn : n < N) : 0 ≤ W N m n * divisorSum w (N-n) :=
    mul_nonneg (W_nn hL hn) ((mul_nonneg (hit_nn ..) (sieve_nonneg _ _)).trans
      (hcmp _ (Nat.sub_ne_zero_of_lt hn)))
  have hsub : primeInputs N ⊆ oddRange N := by
    intro p hp
    obtain ⟨hr,hp,hd⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨hp.pos,mem_range.mp hr⟩,hp.odd_iff.mpr ?_⟩
    exact lt_of_le_of_ne hp.two_le (by rintro rfl;exact hd (even_iff_two_dvd.mp hev))
  have hsum : (∑ p ∈ primeInputs N, W N m p * divisorSum w (N-p)) ≤
      ∑ n ∈ oddRange N, W N m n * divisorSum w (N-n) :=
    sum_le_sum_of_subset_of_nonneg hsub
      (fun n hn _ => hnn n (mem_Ico.mp (mem_filter.mp hn).1).2)
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left hsum hl.le) (tiny_sum hN))
  rw [mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro p hp
  obtain ⟨hr,hpr,_⟩ := mem_filter.mp hp
  have hlt := mem_range.mp hr
  have hx := Nat.sub_ne_zero_of_lt hlt
  have hlp := Real.log_le_log (by exact_mod_cast hpr.pos : (0:ℝ) < p)
    (Nat.cast_le.mpr hlt.le)
  rw [hit_eq hev hp,mul_assoc]
  by_cases hu : expo N p < 1-delta
  · rw [ite_eq_left hu]
    refine le_add_of_nonneg_of_le (mul_nonneg hl.le (hnn p hlt)) ?_
    apply mul_le_mul hlp _ (mul_nonneg (hit_nn ..) (sieve_nonneg _ _)) hl.le
    have h1 : sieveSetIndicator (primeSet (7/100) N) (N-p) ≤ 1 := by
      unfold sieveSetIndicator
      split <;> norm_num
    exact (mul_le_of_le_one_right (hit_nn ..) h1).trans (hit_le hN ha hx (Nat.sub_le ..))
  · rw [ite_eq_right hu,add_zero,W_prime hL hpr (le_of_not_gt hu),one_mul]
    exact mul_le_mul hlp (hcmp _ hx) (mul_nonneg (hit_nn ..) (sieve_nonneg _ _)) hl.le

end L4Edge
end
