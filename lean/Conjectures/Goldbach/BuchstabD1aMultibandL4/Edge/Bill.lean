import Conjectures.Goldbach.BuchstabD1aMultibandL4.Edge.Shape
import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Low.Products
import Conjectures.Goldbach.BuchstabD1aMultibandL2c.TagBounds
import Conjectures.Goldbach.BuchstabD1aMultibandL2c.WeightTransfer
import Conjectures.Goldbach.BuchstabD1aMultibandL2c.InputBridge
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.MainPrice

/- SPDX-License-Identifier: Apache-2.0
The divisor comparison is adapted from FIGold.upper_expansion in
PortWangSieveS1BaseCountLowerPremise. The support and product arguments
are adapted from BuchstabD1aMultibandL2c.TagBounds and Low.Unfold,
Goldbach-Proofs contributors. The modulus average here retains the
coprimality condition on the weighted integer in the progression.
-/
noncomputable section
namespace L4Edge
open Finset Filter WangSieve Dyadic2k.RI L2cCurve
open Goldbach.Dyadic2k.HighModulus
open L2c07.Ordered (phiW factor rectangular)
open scoped Classical

variable {N k n r : ℕ} {a b g η m : ℝ} {A : Weight} {S : Finset ℕ}

def oddRange (N : ℕ) := (Ico 1 N).filter Odd

def line (N : ℕ) (η g : ℝ) (S : Finset ℕ) (A : Weight) :=
  lineW N η g true [S] A

def marked (N : ℕ) (a b : ℝ) := WangS4.marks N a b

def subline (N : ℕ) (η g : ℝ) (S : Finset ℕ) (A : Weight) (n : ℕ) :=
  line N η g (S.filter n.Coprime) A

def marginal (a b : ℝ) (N : ℕ) := ∑ q ∈ marked N a b, phiW q

theorem marginal_limit (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1) :
    Tendsto (marginal a b) atTop (nhds (Real.log (b/a))) :=
  BB.Main.tendsto_marks ha hab hb

theorem phi_nn (h : S ⊆ marked N a b) (q : ℕ) (hq : q ∈ S) : 0 ≤ phiW q := by
  have h₁ : (1:ℝ) ≤ q := by exact_mod_cast (WangS4.mem_marks.mp (h hq)).2.1.pos
  exact one_div_nonneg.mpr (sub_nonneg.mpr h₁)

theorem marginal_nn (N : ℕ) (a b : ℝ) : 0 ≤ marginal a b N :=
  sum_nonneg (phi_nn (a:=a) (b:=b) (N:=N) Subset.rfl)

private theorem fit (h : S ⊆ marked N a b) : MarkFit N [S] [(a,b)] :=
  .cons h .nil

private theorem sep (hN : 1 < N) (ha : 0.3328 ≤ a) (h : S ⊆ marked N a b)
    {z : ℝ} (hz : z ≤ 7/100) : Disjoint S (primeSet z N) := by
  apply disjoint_left.mpr
  intro p hp hq
  have h₁ : (1:ℝ) < N := by exact_mod_cast hN
  have hl := (WangS4.mem_marks.mp (h hp)).2.2.2.2.1
  exact (Real.rpow_lt_rpow_of_exponent_lt h₁ (by linarith : z < a)).not_ge
    (hl.trans (primeSet_mem.mp hq).2.2.2)

private theorem small_primes (hN : 1 < N) (hs : Seed η N A) (hη : η ≤ cutR g) :
    HasPrimeSupport (primeSet (cutR g) N) (A * tail N η (cutR g) (g+0.000002) true) :=
  prime_support_mul (prime_support_le hs.prime (primeSet_mono hN.le hη))
    (prime_support_le tail_prime sdiff_subset)

private theorem line_eq :
    line N η g S A = BB.Mark.tags S * (A * tail N η (cutR g) (g+0.000002) true) := by
  simp only [line,lineW,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
  rw [mul_left_comm]

theorem line_bound (hN : 1 < N) (ha : 0.3328 ≤ a) (h : S ⊆ marked N a b)
    (hs : Seed η N A) (hη : η ≤ cutR g) (n : ℕ) : |line N η g S A n| ≤ 1 := by
  rw [line_eq]
  exact mul_bound (sep hN ha h (min_le_left _ _))
    (tags_prime (fun _ hp => (WangS4.mem_marks.mp (h hp)).2.1))
    (small_primes hN hs hη) (tag_bound S)
    (mul_bound (band_disjoint η (cutR g) N) hs.prime tail_prime hs.bounded
      (rosserArithmeticWeight_abs_le_one _ _ _)) n

theorem line_coprime (h : S ⊆ marked N a b) (hs : Seed η N A)
    (g : ℝ) (n : ℕ) (hn : line N η g S A n ≠ 0) : N.Coprime n :=
  whole_coprime (fit h) hs (cutR g) (g+0.000002) true n hn

private theorem scale_le (hN : 1 < N) (hNk : N ≤ 2^k) (hg : g = 0.5709-b) :
    (N:ℝ)^(b + 1/100000 + (g+0.000002)) ≤ ((2^k:ℕ):ℝ)^WangS7.limit := by
  have h₁ : (1:ℝ) ≤ N := by exact_mod_cast hN.le
  exact (Real.rpow_le_rpow_of_exponent_le h₁
    (by unfold WangS7.limit;linarith : b + 1/100000 + (g+0.000002) ≤ WangS7.limit)).trans
      (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr hNk) (by norm_num [WangS7.limit]))

theorem line_size (hN : 1 < N) (hNk : N ≤ 2^k) (hg : g = 0.5709-b)
    (h : S ⊆ marked N a b) (hs : Seed η N A) (n : ℕ)
    (hn : line N η g S A n ≠ 0) : Odd n ∧ n ≤ WangS7.hbMax k := by
  obtain ⟨ho,hu⟩ := whole_support hN (fit h) hs (cutR g) (g+0.000002) true n hn
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at hu
  exact ⟨ho,Nat.le_floor (hu.trans (scale_le hN hNk hg))⟩

theorem line_values (hN : 1 < N) (hNk : N ≤ 2^k) (ha : 0.3328 ≤ a)
    (hg : g = 0.5709-b) (h : S ⊆ marked N a b) (hs : Seed η N A) (hη : η ≤ cutR g) :
    let t := tail N η (cutR g) (g+0.000002) true
    oddTotientMass (WangS7.hbMax k) (line N η g S A) =
      (∑ p ∈ S, phiW p) * (oddTotientMass (smallLevel N) A *
        oddTotientMass ⌊(N:ℝ)^(g+0.000002)⌋₊ t) ∧
    ∀ x : ℕ, x ≠ 0 → divisorSum (line N η g S A) x =
      (∑ p ∈ S, factor x p) * (divisorSum A x * divisorSum t x) := by
  have ht : L2c07.Ordered.Cut ⌊(N:ℝ)^(g+0.000002)⌋₊ (tail N η (cutR g) (g+0.000002) true) := by
    intro p hp
    by_contra ht
    obtain ⟨_,ho,hlt,_⟩ := rosserArithmeticWeight_support (WangSieve.band η (cutR g) N)
      ⌊(N:ℝ)^(g+0.000002)⌋₊ true (fun _ hp => band_info hp) ht
    exact hp ⟨ho,hlt.le⟩
  have hD : L2c07.Ordered.limit N [(a,b)] * (smallLevel N * ⌊(N:ℝ)^(g+0.000002)⌋₊)
      ≤ WangS7.hbMax k := by
    have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    simp only [L2c07.Ordered.limit,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    apply Nat.le_floor
    refine le_trans ?_ (scale_le hN hNk hg)
    unfold smallLevel
    rw [Nat.cast_mul,Nat.cast_mul]
    conv_rhs => rw [Real.rpow_add hp,Real.rpow_add hp,mul_assoc]
    exact mul_le_mul (Nat.floor_le (by positivity))
      (mul_le_mul (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))
        (by positivity) (by positivity)) (by positivity) (by positivity)
  have hd : Disjoint (tagUnion [S]) (primeSet (cutR g) N) := by
    simpa [tagUnion,cutR] using sep hN ha h (min_le_left (7/100:ℝ) (g/2))
  have hprod := L2c07.Ordered.factor_laws (tag:=BB.Mark.tags) (U:=[S]) (l:=[(a,b)])
    hN (fun s _ hn => tag_apply s hn) (fit h) (by simp) hD hs.support ht
    (fun _ _ hi hj => coprime_of_disjoint_prime_support
      (band_disjoint η (cutR g) N) hs.prime tail_prime hi hj)
    (fun _ _ hi hj => coprime_of_disjoint_prime_support hd (tags_support (fit h))
      (small_primes hN hs hη) hi hj)
  simpa only [line,lineW,rectangular,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one] using hprod

theorem rough_weight (hn : W N m n ≠ 0) : Rough N m n := by
  by_contra h
  exact hn (by simp [W,major,core,h])

theorem subline_eq (hL : Level N m) (hs : Seed η N A) (hη : η ≤ cutR g)
    (hw : W N m n ≠ 0) (S : Finset ℕ) (r : ℕ) :
    subline N η g S A n r = if n.Coprime r then line N η g S A r else 0 := by
  have hfree : ∀ p ∈ primeSet (cutR g) N, ¬p ∣ n := by
    intro p hp hd
    have h₁ : (1:ℝ) < N := by exact_mod_cast hL.size
    have hp' := (primeSet_mem.mp hp).1
    have h₀ : n ≠ 0 := by
      rintro rfl
      exact hw (by norm_num [W,delta])
    have ht := rough_weight hw p (hp'.mem_primeFactors hd h₀)
    have hlow : (N:ℝ)^(floorExp m) ≤ p := by
      rw [← Real.log_le_log_iff (by positivity)
        (by exact_mod_cast hp'.pos : (0:ℝ) < p),Real.log_rpow (by positivity)]
      exact (le_div_iff₀ (Real.log_pos h₁)).mp ht
    have he : cutR g < floorExp m :=
      lt_of_le_of_lt (min_le_left _ _) (by linarith only [floor_gt hL])
    exact (Real.rpow_lt_rpow_of_exponent_lt h₁ he).not_ge
      (hlow.trans (primeSet_mem.mp hp).2.2.2)
  rw [subline,line_eq,line_eq,convolution_apply,convolution_apply,ite_sum_zero]
  refine sum_congr rfl fun d hd => ?_
  by_cases hu : (A * tail N η (cutR g) (g+0.000002) true) (r/d) = 0
  · simp [hu]
  have hc : n.Coprime (r/d) := prime_support_coprime hfree (small_primes hL.size hs hη) hu
  have he : n.Coprime r ↔ n.Coprime d := by
    conv_lhs => rw [← Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
    rw [Nat.coprime_mul_iff_right,and_iff_left hc]
  rw [tag_apply _ (Nat.pos_of_mem_divisors hd).ne', tag_apply _ (Nat.pos_of_mem_divisors hd).ne']
  by_cases h : n.Coprime d
  · rw [ite_eq_left (he.mpr h)]
    have ht : d ∈ S.filter n.Coprime ↔ d ∈ S := mem_filter.trans (and_iff_left h)
    rw [if_congr ht rfl rfl]
  · rw [ite_eq_right (mt he.mp h),
      ite_eq_right (show d ∉ S.filter n.Coprime from fun h' => h (mem_filter.mp h').2),zero_mul]

private theorem upper_divisorSum {H D : ℕ} (w : Weight)
    (hsupp : ∀ d, w d ≠ 0 → Odd d ∧ d ≤ D) {n : ℕ} (hn : n < H) :
    divisorSum w (H - n) = ∑ d ∈ oddModuli D with n % d = H % d, w d := by
  have hiff (d : ℕ) : d ∣ H - n ↔ n % d = H % d := (Nat.modEq_iff_dvd' hn.le).symm
  apply sum_congr_of_eq_on_inter
  · intro d hd hnot
    by_contra hne
    obtain ⟨ho, hl⟩ := hsupp d hne
    have hd0 := Nat.pos_of_mem_divisors hd
    exact hnot (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hd0, hl⟩, ho⟩,
      (hiff d).mp (Nat.dvd_of_mem_divisors hd)⟩)
  · intro d hd hnot
    exact False.elim (hnot (Nat.mem_divisors.mpr ⟨(hiff d).mpr (mem_filter.mp hd).2, by omega⟩))
  · exact fun _ _ _ => rfl

theorem expansion (D : ℕ) (w : Weight) (v : ℕ → Weight) (f : ℕ → ℝ)
    (hs : ∀ d, w d ≠ 0 → Odd d ∧ d ≤ D)
    (hu : ∀ d, w d ≠ 0 → N.Coprime d)
    (hc : ∀ n : ℕ, f n ≠ 0 → ∀ d, v n d = if n.Coprime d then w d else 0) :
    (∑ n ∈ oddRange N, f n * divisorSum w (N-n)) =
      (∑ n ∈ oddRange N, f n * oddTotientMass D (v n)) +
      weightedError (oddModuli D) w (FIGold.apSum N f) := by
  have hx : weightedError (oddModuli D) w (FIGold.apSum N f) =
      ∑ n ∈ oddRange N, ∑ d ∈ oddModuli D, w d * (f n * FIGold.apKernel N d n) := by
    unfold weightedError FIGold.apSum oddRange
    simp only [mul_sum]
    rw [sum_comm]
  rw [hx,← sum_add_distrib]
  refine sum_congr rfl fun n hn => ?_
  by_cases hf : f n = 0
  · simp [hf]
  rw [upper_divisorSum w hs (mem_Ico.mp (mem_filter.mp hn).1).2,sum_filter,oddTotientMass,
    mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun d _ => ?_
  rw [hc n hf d]
  by_cases hw : w d = 0
  · simp [hw]
  rw [FIGold.apKernel,ite_eq_left (hu d hw),hbKernel]
  split_ifs <;> ring

end L4Edge
end
