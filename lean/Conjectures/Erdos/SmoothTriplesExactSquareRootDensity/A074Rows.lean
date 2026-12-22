import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A047Swap
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A048Combine
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A063Rows

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- Chowla.Rows.Quotient
/-! # Comparison of a marked upper block with a divided lower block -/

noncomputable section
noncomputable section
open Finset Real ArrayChowla.Entropy ArrayChowla.Entropy.Haar ArrayChowla.Law
open scoped BigOperators
namespace ArrayChowla.Rows

variable {N H e k l : ℕ}

/-- The lower starting point of a row. -/
def origin (e n : ℕ) := (n+(e-1))/e

theorem dvd_at_remainder (e n v : ℕ) : e ∣ n + v ↔ e ∣ n + (v % e) := by
  have he : n + v = n + (v % e) + e*(v/e) := by rw [add_assoc, Nat.mod_add_div]
  rw [he]
  exact Nat.dvd_add_left (dvd_mul_right _ _)

theorem origin_eq {n r : ℕ} (hr : r < e) (hd : e ∣ n + r) :
    origin e n = (n+r)/e := by
  unfold origin
  apply Nat.div_eq_of_lt_le
  · rw [Nat.div_mul_cancel hd]
    omega
  rw [add_mul, Nat.div_mul_cancel hd, one_mul]
  omega

theorem hit_identity (he : 0 < e) {n v : ℕ} (hd : e ∣ n + v) :
    n + v = e * (origin e n + v/e) := by
  have h := (dvd_at_remainder _ _ _).mp hd
  rw [origin_eq (Nat.mod_lt _ he) h, mul_add, Nat.mul_div_cancel' h, add_assoc, Nat.mod_add_div]

theorem sum_quotient (he : 0 < e) (hn : N ≤ e*H) (F : Fin H → ℝ) (hF : ∀ i, 0 ≤ F i) :
    ∑ i : Fin N, F (index he hn i) ≤ (e:ℝ) * ∑ j : Fin H, F j := by
  let ι (i : Fin N) : Fin e × Fin H := (⟨i.val % e,Nat.mod_lt _ he⟩, index he hn i)
  have hi : Function.Injective ι := by
    intro i j hij
    have ha : i.val % e = j.val % e := congrArg (fun x => x.1.val) hij
    have hb : i.val/e = j.val/e := congrArg (fun x => x.2.val) hij
    exact Fin.ext ((Nat.mod_add_div i.val e).symm.trans (by rw [ha, hb, Nat.mod_add_div]))
  calc
    _ = ∑ t ∈ univ.image ι, F t.2 := (sum_image hi.injOn).symm
    _ ≤ ∑ t : Fin e × Fin H, F t.2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => hF _)
    _ = _ := by rw [Fintype.sum_prod_type]; simp [nsmul_eq_mul]

theorem expect_quotient (he : 0 < e) (hn : N ≤ e*H) (hN : 0 < N) (hH : 0 < H)
    (hl : e*H ≤ 3*N) (F : Fin H → ℝ) (hF : ∀ i, 0 ≤ F i) :
    (𝔼 i : Fin N, F (index he hn i)) ≤ 3 * 𝔼 j : Fin H, F j := by
  rw [expect_eq_sum_div_card, expect_eq_sum_div_card, card_univ, card_univ,
    Fintype.card_fin, Fintype.card_fin]
  refine (div_le_div_of_nonneg_right (sum_quotient he hn F hF) (Nat.cast_nonneg N : (0:ℝ) ≤ N)).trans ?_
  have he' : (e:ℝ) * H ≤ 3 * N := by exact_mod_cast hl
  have hs : 0 ≤ ∑ i, F i := sum_nonneg (fun _ _ => hF _)
  field_simp
  linarith only [mul_le_mul_of_nonneg_right he' hs]

theorem slice_bound (u : Cut) (he : 0 < e) (hkl : k ≤ e*l) (v : ℕ) {F : Obs}
    (hf : Bdd F) (hp : ∀ X n, 0 ≤ F X n) :
    I u k (fun X n => Erase.mark e (n+v) * F X (origin e n)) ≤ (e:ℝ) * I u l F := by
  let G : Obs := fun X n => if e ∣ n then F X (n/e) else 0
  have hg : Bdd G := Swap.bdd_guard_dvd e (hf.comp (· / e))
  have h0 (X n) : 0 ≤ G X n := by unfold G; split <;> simp [hp]
  have heq (X n) : Erase.mark e (n+v) * F X (origin e n) = (e:ℝ) * G X (n+v % e) := by
    by_cases h : e ∣ n+v
    · have hd := (dvd_at_remainder _ _ _).mp h
      simp only [Erase.mark, G, h, hd, ite_true, origin_eq (Nat.mod_lt _ he) hd]
    have hd := mt (dvd_at_remainder e n v).mpr h
    simp [Erase.mark, G, h, hd]
  simp_rw [heq]
  rw [I_const_mul u k _ (hg.comp (· + v % e)), I_shift u k hg]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact (I_prefix u hkl hg h0).trans_eq (I_slice u l F he)

def pull (he : 0 < e) (hn : N ≤ e*H) (a : Block H) : Block N :=
  fun X n v => L e * a X (origin e n) (index he hn v)

theorem one_pull (he : 0 < e) (hn : N ≤ e*H) {a : Block H} (ha : One a) :
    One (pull he hn a) := by
  intro X n i
  rw [pull, abs_mul, abs_L_eq he, one_mul]
  exact ha _ _ _

def divided (H e : ℕ) (Y : Obs) : Block H :=
  fun X n i => L e * Y X (e*(n+i.val))

theorem one_divided (H : ℕ) (he : 0 < e) {Y : Obs} (hy : UnitBound Y) :
    One (divided H e Y) := by
  intro X n i
  rw [divided, abs_mul, abs_L_eq he, one_mul]
  exact hy _ _

end ArrayChowla.Rows
end
end

-- Chowla.Rows.Pullback
/-! # Pullback of the true dictionary word and covariance loss -/

noncomputable section
noncomputable section
open Finset Real ArrayChowla.Entropy ArrayChowla.Entropy.Haar ArrayChowla.Law
open scoped BigOperators
namespace ArrayChowla.Rows

variable {N H e k l M m F : ℕ} {u : Cut} {B C τ : ℝ} {W Z : ℕ → ℝ}
variable {Y : Obs} {a : Block H}

theorem pull_coord (he : 0 < e) (hn : N ≤ e*H) (hi : ∀ n, Z (e*n) = Z n)
    (a : Block H) (Y : Obs) (X n : ℕ) (v : Fin N) :
    rowWeight e Z (n+v.val) * (pull he hn a X n v - view N Y X n v)^2 =
      Erase.mark e (n+v.val) *
        (Z (origin e n + (index he hn v).val) *
          (a X (origin e n) (index he hn v) -
            divided H e Y X (origin e n) (index he hn v))^2) := by
  by_cases hh : e ∣ n+v.val
  · unfold rowWeight pull view divided
    simp only [index]
    have hs (x y : ℝ) : (L e*x-y)^2 = (x-L e*y)^2 := by
      have h : x-L e*y = L e*(L e*x-y) := by
        rw [mul_sub, ← mul_assoc, ← sq, L_sq he, one_mul]
      rw [h, mul_pow, L_sq he, one_mul]
    rw [hit_identity he hh, hi, hs, mul_assoc]
  simp [rowWeight, Erase.mark, hh]

theorem pull_err (u : Cut) (he : 0 < e) (hn : N ≤ e*H)
    (hN : 0 < N) (hH : 0 < H) (hl : e*H ≤ 3*N)
    (hkl : k ≤ e*l) (hz : Bdd fun _ n => Z n)
    (hz0 : ∀ n, 0 ≤ Z n) (hi : ∀ n, Z (e*n) = Z n)
    (ha : One a) (hy : UnitBound Y) :
    err u k (rowWeight e Z) (pull he hn a) (view N Y) ≤
      (e:ℝ) * (3 * err u l Z a (divided H e Y)) := by
  have hd := one_divided H he hy
  have hm : Bdd fun _ n => Erase.mark e n := by simpa using bdd_mark e 0
  let D (i : Fin H) : Obs := fun X n => Z (n+i.val)*(a X n i - divided H e Y X n i)^2
  have hd' (i) : Bdd (D i) :=
    (hz.comp (· + i.val)).mul ((ha.bdd i).sub (hd.bdd i)).sq
  have hp (i X n) : 0 ≤ D i X n := mul_nonneg (hz0 _) (sq_nonneg _)
  rw [err_expect u k (show Bdd fun _ n => rowWeight e Z n from hm.mul hz)
      (one_pull he hn ha) (one_view hy N),
    err_expect u l hz ha hd]
  have hc := expect_quotient he hn hN hH hl (fun i => I u l (D i))
    (fun i => I_nonneg u l (hd' i) (hp i))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg e : (0:ℝ) ≤ e))
  rw [mul_expect]
  refine expect_le_expect fun v _ => ?_
  refine le_trans (le_of_eq ?_) (slice_bound u he hkl v.val
    (hd' (index he hn v)) (hp (index he hn v)))
  exact I_congr u k fun X n _ _ => pull_coord he hn hi a Y X n v

theorem divided_err (hy : Fit u F Y τ) (he : 0 < e) (hH : 0 < H) (hl : e*l ≤ F)
    (hz : Bdd fun _ n => Z n) (hc : 0 ≤ C) (hb : ∀ n, Z n ≤ C) :
    err u l Z (view H Y) (divided H e Y) ≤ C * (4*τ) := by
  have : Nonempty (Fin H) := ⟨⟨0,hH⟩⟩
  let G : Obs := fun X n => (Y X (e*n) - L e*Y X n)^2
  have hg : Bdd G := ((hy.bound.bdd.comp (e * ·)).sub
    ((bdd_const (L e)).mul hy.bound.bdd)).sq
  have hs (X n i) : (view H Y X n i - divided H e Y X n i)^2 = G X (n+i.val) := by
    have heq : view H Y X n i - divided H e Y X n i =
        -L e * (Y X (e*(n+i.val)) - L e*Y X (n+i.val)) := by
      rw [neg_mul, mul_sub, ← mul_assoc (L e) (L e), ← sq, L_sq he, one_mul, neg_sub]
      rfl
    rw [heq, mul_pow, neg_sq, L_sq he, one_mul]
  rw [err_expect u l hz (one_view hy.bound H) (one_divided H he hy.bound)]
  simp_rw [hs]
  refine le_trans (expect_le_expect (g := fun _ => C*(4*τ)) ?_) (Fintype.expect_const _).le
  intro i _
  have hi := hg.comp (· + i.val)
  refine le_trans (I_mono u l ((hz.comp (· + i.val)).mul hi) ((bdd_const C).mul hi)
    (fun _ _ => mul_le_mul_of_nonneg_right (hb _) (sq_nonneg _))) ?_
  rw [I_const_mul _ _ _ hi, I_shift u l hg]
  exact mul_le_mul_of_nonneg_left (hy.covariance he hl) hc

theorem true_err (hy : Fit u F Y τ) (he : 0 < e) (hn : N ≤ e*H)
    (hN : 0 < N) (hH : 0 < H) (hs : e*H ≤ 3*N)
    (hkl : k ≤ e*l) (hl : e*l ≤ F) (hz : Bdd fun _ n => Z n)
    (hz0 : ∀ n, 0 ≤ Z n) (hi : ∀ n, Z (e*n) = Z n)
    (hc : 0 ≤ C) (hb : ∀ n, Z n ≤ C) (ha : One a) :
    err u k (rowWeight e Z) (pull he hn a) (view N Y) ≤
      6*(e:ℝ) * (err u l Z a (view H Y) + C*(4*τ)) := by
  apply (pull_err u he hn hN hH hs hkl hz hz0 hi ha hy.bound).trans
  have htri := err_triangle u l hz hz0 ha (one_divided H he hy.bound) (one_view hy.bound H)
  have hdiv := divided_err hy he hH hl hz hc hb
  have hp : 0 ≤ (e:ℝ) := by positivity
  linarith only [mul_le_mul_of_nonneg_left htri hp, mul_le_mul_of_nonneg_left hdiv hp]

end ArrayChowla.Rows
end
end

-- Chowla.Rows.Transfer
/-! # Passing the fitted row from one auxiliary weight to another -/

noncomputable section
noncomputable section
open Finset Real ArrayChowla.Entropy ArrayChowla.Entropy.Haar ArrayChowla.Law
open scoped BigOperators
namespace ArrayChowla.Rows

variable {N M H e m : ℕ} [NeZero M] {W Z S : ℕ → ℝ} {B R δ D t : ℝ}
variable {ι : Type*} [Fintype ι] [Nonempty ι]

def full (W Z S : ℕ → ℝ) (n : ℕ) := W n * (1 + Z n + S n)

def out (e : ℕ) (W S : ℕ → ℝ) (n : ℕ) := rowWeight e W n * (1 + S n)

theorem Geometry.w_bdd (g : Geometry M N H e m W B) : Bdd fun _ n => W n :=
  (g.depends.of_dvd g.base).bdd

theorem Geometry.full_bdd (g : Geometry M N H e m W B) (hz : Auxiliary M H e m Z R δ)
    (hs : Auxiliary M H e m S R δ) : Bdd fun _ n => full W Z S n :=
  g.w_bdd.mul (((bdd_const 1).add hz.depends.bdd).add hs.depends.bdd)

theorem Geometry.full_nonneg (g : Geometry M N H e m W B) (hz : Auxiliary M H e m Z R δ)
    (hs : Auxiliary M H e m S R δ) (n) : 0 ≤ full W Z S n :=
  mul_nonneg (g.nonneg _) (add_nonneg (add_nonneg zero_le_one (hz.nonneg _)) (hs.nonneg _))

theorem Geometry.out_bdd (g : Geometry M N H e m W B) (hs : Auxiliary M H e m S R δ) :
    Bdd fun _ n => out e W S n := g.mark_bdd.mul ((bdd_const 1).add hs.depends.bdd)

theorem Geometry.out_nonneg (g : Geometry M N H e m W B) (hs : Auxiliary M H e m S R δ)
    (n) : 0 ≤ out e W S n :=
  mul_nonneg (g.mark_nonneg _) (add_nonneg zero_le_one (hs.nonneg _))

theorem Geometry.err_out (g : Geometry M N H e m W B) (hs : Auxiliary M H e m S R δ)
    (u : Cut) (k : ℕ) {a b : Block N} (ha : One a) (hb : One b) :
    err u k (out e W S) a b =
      err u k (rowWeight e W) a b + err u k (tilt e W S) a b := by
  rw [← err_add u k g.mark_bdd (g.tilt_bdd hs) ha hb]
  congr 1
  funext n
  simp [out, tilt, mul_add]

theorem Geometry.err_full (g : Geometry M N H e m W B) (hz : Auxiliary M H e m Z R δ)
    (hs : Auxiliary M H e m S R δ) (u : Cut) (k : ℕ) {a b : Block N} (ha : One a) (hb : One b) :
    err u k (rowWeight e (full W Z S)) a b =
      err u k (tilt e W Z) a b + err u k (out e W S) a b := by
  rw [← err_add u k (g.tilt_bdd hz) (g.out_bdd hs) ha hb]
  congr 1
  funext n
  unfold full out tilt rowWeight
  ring

/-- Both fitting operations use the same inequality. The first has a single
reference word. The second has a separate reference word at each composite
divisor. -/
theorem Geometry.transfer (u : Cut) (k : ℕ) (g : Geometry M N H e m W B)
    (hz : Auxiliary M H e m Z R δ) (hs : Auxiliary M H e m S R δ)
    (hr : Rate B R δ D t) (hc : log (Fintype.card (ι × ι)) + 18 ≤ t*H*δ)
    {A : ι → Fin N → ℝ} (h : ∀ a i, |A a i| ≤ 1)
    (a b : ℕ → ℕ → ι) {Y : Block N} (hy : One Y) {E : ℝ}
    (htrain : err u k (tilt e W Z) (select A a) (select A b) ≤
      8 * err u k (tilt e W Z) (select A b) Y + 8 * E) :
    err u k (out e W S) (select A a) Y ≤
      32 * (err u k (rowWeight e (full W Z S)) (select A b) Y + E) + 138 * k * δ := by
  have ha := one_select h a
  have hb := one_select h b
  have hz' := (abs_le.mp (g.change u k hz hr hc h a b)).1
  have hs' := (abs_le.mp (g.change u k hs hr hc h a b)).2
  have ht := err_triangle u k (g.out_bdd hs) (g.out_nonneg hs) ha hy hb
  have hp := err_nonneg u k (g.out_bdd hs) (g.out_nonneg hs) hb hy
  rw [g.err_out hs u k ha hb] at ht
  rw [g.err_full hz hs u k hb hy]
  linarith only [htrain, hz', hs', ht, hp]

/-- Lift all entries of the finite lower dictionary to the coordinates of
a divisibility row. Only the locations at hits matter. -/
def liftWords (he : 0 < e) (hn : N ≤ e*H) (A : ι → Fin H → ℝ) (a : ι) (v : Fin N) :=
  L e * A a (index he hn v)

omit [Fintype ι] [Nonempty ι] in
theorem lift_one {A : ι → Fin H → ℝ} (h : ∀ a i, |A a i| ≤ 1)
    (he : 0 < e) (hn : N ≤ e*H) (a : ι) (v : Fin N) :
    |liftWords he hn A a v| ≤ 1 := by
  rw [liftWords, abs_mul, abs_L_eq he, one_mul]
  exact h _ _

theorem Geometry.fit (g : Geometry M N H e m W B)
    (hz : Auxiliary M H e m Z R δ) (hs : Auxiliary M H e m S R δ)
    (hr : Rate B R δ D t) (hc : log (Fintype.card (ι × ι)) + 18 ≤ t*H*δ)
    {A : ι → Fin H → ℝ} (h : ∀ a i, |A a i| ≤ 1)
    (a b : ℕ → ℕ → ι) {u : Cut} {k l F : ℕ} {Y : Obs} {τ C : ℝ} (hy : Fit u F Y τ)
    (hkl : k ≤ e*l) (hl : e*l ≤ F)
    (hi : ∀ n, full W Z S (e*n) = full W Z S n)
    (hC : 0 ≤ C) (hbound : ∀ n, full W Z S n ≤ C)
    {E : ℝ} (htrain : err u k (tilt e W Z) (select (liftWords g.divisor g.short A) a)
      (pull g.divisor g.short (select A b)) ≤
        8 * err u k (tilt e W Z) (pull g.divisor g.short (select A b)) (view N Y) + 8 * E) :
    err u k (out e W S) (select (liftWords g.divisor g.short A) a) (view N Y) ≤
      32 * (6 * (e:ℝ) * (err u l (full W Z S) (select A b) (view H Y) + C*(4*τ)) + E) +
        138 * k * δ := by
  have h₁ := g.transfer u k hz hs hr hc (lift_one h g.divisor g.short)
    a (fun X n => b X (origin e n)) (one_view hy.bound N) htrain
  have h₂ := true_err hy g.divisor g.short g.positive g.length g.long hkl hl
    (g.full_bdd hz hs) (g.full_nonneg hz hs) hi hC hbound (one_select h b)
  exact h₁.trans (add_le_add (mul_le_mul_of_nonneg_left (add_le_add h₂ le_rfl)
    (by norm_num)) le_rfl)

end ArrayChowla.Rows
end
end

-- Chowla.Rows.Band
/-! # Estimates for the new prime band and for a prime omitted from it -/

noncomputable section
noncomputable section
open Finset Real ArrayChowla.Entropy ArrayChowla.Entropy.Haar ArrayChowla.Law
open scoped BigOperators
namespace ArrayChowla.Rows
open Combine (otherMark)

variable {M P p : ℕ} [NeZero M]

def top (P n : ℕ) := markMean P 0 n

theorem top_flags (P) : Flags (primes P) (top P) := by
  intro x y he
  exact expect_congr rfl fun p hp => by simp [Erase.mark, he _ hp]

theorem top_nonneg (P n) : 0 ≤ top P n := markMean_nonneg _ _ _

theorem top_le (P n) : top P n ≤ 2*(P:ℝ) := (le_abs_self _).trans (markMean_bound _ _ _)

theorem other_flags (P p) : Flags ((primes P).erase p) (otherMark P p) := by
  intro x y he
  refine expect_congr rfl fun q hq => ?_
  by_cases h : q = p
  · simp [h]
  simp [Erase.mark, h, he q (mem_erase.mpr ⟨h,hq⟩)]

theorem other_nonneg (P p n) : 0 ≤ otherMark P p n :=
  expect_nonneg fun _ _ => ite_nonneg le_rfl (Erase.mark_nonneg _ _)

theorem other_le (P p n) : otherMark P p n ≤ top P n := by
  refine expect_le_expect fun q _ => ?_
  split
  · exact Erase.mark_nonneg _ _
  exact le_rfl

theorem other_eq (hp : p ∈ primes P) (n) :
    otherMark P p n = top P n - Erase.mark p n / (primes P).card := by
  have he (q : ℕ) : (if q = p then 0 else Erase.mark q n) =
      Erase.mark q n - (if q = p then Erase.mark p n else 0) := by
    split
    · rename_i h
      simp [h]
    simp
  unfold otherMark top markMean
  simp only [he, expect_sub_distrib]
  congr 1
  rw [expect_eq_sum_div_card]
  simp [hp]

theorem top_density (hne : (primes P).Nonempty) (hd : ∀ q ∈ primes P, q ∣ M) :
    Density M M (top P) := by
  refine ⟨dvd_refl _, (top_flags P).depends hd, top_nonneg P, ?_⟩
  have he : Haar.mean M (top P) = 𝔼 p ∈ primes P, Haar.mean M (Erase.mark p) :=
    expect_comm univ (primes P) (fun z : ZMod M => fun q => Erase.mark q z.val)
  rw [he]
  exact (expect_congr rfl (fun q hq => mean_mark M (hd q hq))).trans (expect_const hne _)

theorem top_second (hne : (primes P).Nonempty) (hd : ∀ q ∈ primes P, q ∣ M) :
    second M (top P) ≤ 1 + (2*P:ℝ)/(primes P).card := by
  let w (_ : primes P) : ℝ := ((primes P).card : ℝ)⁻¹
  have hpos : (0:ℝ) < (primes P).card := by exact_mod_cast card_pos.mpr hne
  have hw : ∑ p, w p = 1 := by simp [w, nsmul_eq_mul, hpos.ne']
  have he (n) : top P n = ∑ p : primes P, w p * Erase.mark p.val n := by
    rw [sum_coe_sort (primes P) (fun p => ((primes P).card:ℝ)⁻¹ * Erase.mark p n),
      ← mul_sum, inv_mul_eq_div]
    exact expect_eq_sum_div_card _ _
  rw [add_comm, ← sub_le_iff_le_add, ← (top_density hne hd).variance]
  simp_rw [he]
  apply variance_primes M (fun _ h => (mem_primes.mp h).2) hd
    (fun _ => by unfold w; positivity) hw
  intro q
  unfold w
  rw [inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast (mem_primes.mp q.property).1.2.le) hpos.le

theorem other_mean (hp : p ∈ primes P) (hd : ∀ q ∈ primes P, q ∣ M) :
    Haar.mean M (otherMark P p) = 1 - 1 / ((primes P).card:ℝ) := by
  rw [funext (other_eq hp)]
  simp only [div_eq_mul_inv]
  rw [mean_sub, mean_mul_const, mean_mark M (hd p hp), (top_density ⟨p,hp⟩ hd).integral]

theorem other_second (hp : p ∈ primes P) (hd : ∀ q ∈ primes P, q ∣ M) :
    second M (otherMark P p) ≤ 1 + (2*P:ℝ)/(primes P).card :=
  le_trans (mean_mono M fun _ =>
    pow_le_pow_left₀ (other_nonneg _ _ _) (other_le _ _ _) 2)
    (top_second ⟨p,hp⟩ hd)

end ArrayChowla.Rows
end
end

-- Chowla.Rows.Setting
/-! # Arithmetic hypotheses for a fixed initial segment and suffix -/

noncomputable section
noncomputable section
open Finset Real ArrayChowla.Entropy ArrayChowla.Entropy.Haar ArrayChowla.Law
open scoped BigOperators
namespace ArrayChowla.Rows
open Combine (otherMark)

variable {J : Type*} [Fintype J]

/-- All quantities refer to a single fixed tuple of suffix bins.
The common period M is used only for integration. Only the old
modulus m and the suffix modulus enter the public record. -/
structure Setting (M P H m : ℕ) [NeZero M] (b : J → Bin) (W : ℕ → ℝ)
    (B R δ : ℝ) : Prop where
  length : 8 ≤ H
  large : H < P
  separate : Fixed.Separate b
  band : (primes P).Nonempty
  band_missing : 1 / ((primes P).card:ℝ) ≤ δ
  band_bound : 1 + (2*P:ℝ)/(primes P).card ≤ R
  cap : Fixed.cap b ≤ R
  lo : ∀ c, P ≤ Fixed.d b c
  hi : ∀ c, Fixed.d b c ≤ 3*P
  lower : ∀ p ∈ Fixed.S b, H < p
  upper : ∀ p ∈ Fixed.S b, p < P
  base_dvd : m ∣ M
  suffix_dvd : Fixed.q b ∣ M
  prime_dvd : ∀ p ∈ primes P, p ∣ M
  suffix_cop : ∀ p ∈ Fixed.S b, m.Coprime p
  prime_cop : ∀ p ∈ primes P, m.Coprime p
  depends : Depends m W
  nonneg : ∀ n, 0 ≤ W n
  bound : ∀ n, W n ≤ B
  average : Haar.mean M W ≤ 1
  Wd : ∀ c n, W (Fixed.d b c * n) = W n
  Wp : ∀ p ∈ primes P, ∀ n, W (p*n) = W n

namespace Setting

variable {M P H m p : ℕ} [NeZero M] {b : J → Bin} {W : ℕ → ℝ}
variable {B R δ : ℝ} (s : Setting M P H m b W B R δ)
include s

theorem H_pos : 0 < H := by have := s.length; omega
theorem P_pos : 0 < P := s.H_pos.trans s.large
theorem m_pos : 0 < m := Nat.pos_of_dvd_of_pos s.base_dvd (NeZero.pos _)
theorem B_nonneg : 0 ≤ B := (s.nonneg 0).trans (s.bound _)
theorem R_nonneg : 0 ≤ R := (Fixed.cap_pos b).le.trans s.cap
theorem δ_nonneg : 0 ≤ δ := le_trans (by positivity) s.band_missing

theorem suffix_div {r : ℕ} (hr : r ∈ Fixed.S b) : r ∣ M :=
  (Fixed.prime_dvd_q _ hr).trans s.suffix_dvd

omit s [NeZero M] in
theorem d_dvd (b : J → Bin) (c : Fixed.Choice b) : Fixed.d b c ∣ Fixed.q b :=
  Finset.prod_dvd_prod_of_dvd (fun i => (c i).val) (fun i => (b i).q) (fun i _ => Erase.dvd_modulus (c i).property)

theorem prime_suffix (hp : p ∈ primes P) {r : ℕ} (hr : r ∈ Fixed.S b) : p.Coprime r :=
  (Nat.coprime_primes (mem_primes.mp hp).2 (Fixed.prime b hr)).mpr
    ((s.upper r hr).trans_le (mem_primes.mp hp).1.1).ne'

theorem composite_prime (c : Fixed.Choice b) (hp : p ∈ primes P) :
    (Fixed.d b c).Coprime p :=
  Nat.Coprime.prod_left fun i _ =>
    (s.prime_suffix hp (mem_biUnion.mpr ⟨i, mem_univ i, (c i).property⟩)).symm

theorem old_composite (c : Fixed.Choice b) : m.Coprime (Fixed.d b c) :=
  Nat.Coprime.prod_right fun i _ =>
    s.suffix_cop _ (mem_biUnion.mpr ⟨i, mem_univ i, (c i).property⟩)

theorem composite (c : Fixed.Choice b) : Geometry M (P*H) H (Fixed.d b c) m W B := by
  refine ⟨Nat.mul_pos s.P_pos s.H_pos, Fixed.d_pos b c, s.H_pos,
    Nat.mul_le_mul_right _ (s.lo c), ?_, s.base_dvd, (d_dvd b c).trans s.suffix_dvd,
    (s.old_composite c).symm, s.depends, s.nonneg, s.bound, s.average⟩
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (s.hi c)

theorem prime (hp : p ∈ primes P) : Geometry M (P*H) H p m W B := by
  obtain ⟨⟨hp₁, hp₂⟩, hprime⟩ := mem_primes.mp hp
  refine ⟨Nat.mul_pos s.P_pos s.H_pos, hprime.pos, s.H_pos,
    Nat.mul_le_mul_right _ hp₁, ?_, s.base_dvd, s.prime_dvd p hp,
    (s.prime_cop p hp).symm, s.depends, s.nonneg, s.bound, s.average⟩
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

theorem U_aux (c : Fixed.Choice b) :
    Auxiliary M H (Fixed.d b c) m (Fixed.U b c) R δ := by
  have h := s.separate.U_density s.suffix_dvd c
  refine ⟨⟨h.nonneg, ?_, h.integral.le,
    (h.second_le (Fixed.U_le b c)).trans s.cap⟩, Fixed.off b c, Fixed.U_flags b c,
    fun _ hu => Fixed.prime _ (Fixed.off_subset b c hu),
    fun _ hu => s.lower _ (Fixed.off_subset b c hu),
    fun _ hu => s.length.trans (s.lower _ (Fixed.off_subset b c hu)).le,
    fun _ hu => (s.separate.off_coprime c hu).symm,
    fun _ hu => s.suffix_cop _ (Fixed.off_subset b c hu),
    fun _ hu => s.suffix_div (Fixed.off_subset b c hu)⟩
  rw [h.integral]
  exact sub_le_self _ s.δ_nonneg

theorem V_aux [DecidableEq J] (hp : p ∈ primes P) :
    Auxiliary M H p m (Fixed.V b) R δ := by
  have h := s.separate.V_density s.suffix_dvd
  refine ⟨⟨h.nonneg, ?_, h.integral.le,
    (s.separate.second_V s.suffix_dvd).trans s.cap⟩, Fixed.S b, s.separate.V_flags,
    fun _ hu => Fixed.prime _ hu, s.lower, fun _ hu => s.length.trans (s.lower _ hu).le,
    fun _ hu => s.prime_suffix hp hu, s.suffix_cop, fun _ hu => s.suffix_div hu⟩
  rw [h.integral]
  exact sub_le_self _ s.δ_nonneg

theorem top_aux (c : Fixed.Choice b) :
    Auxiliary M H (Fixed.d b c) m (top P) R δ := by
  have h := top_density s.band s.prime_dvd
  have hl (p) (hp : p ∈ primes P) := s.large.trans_le (mem_primes.mp hp).1.1
  refine ⟨⟨h.nonneg, ?_, h.integral.le,
    (top_second s.band s.prime_dvd).trans s.band_bound⟩, primes P, top_flags P,
    fun _ hu => (mem_primes.mp hu).2, hl, fun _ hu => s.length.trans (hl _ hu).le,
    fun _ hu => s.composite_prime c hu, s.prime_cop, s.prime_dvd⟩
  rw [h.integral]
  exact sub_le_self _ s.δ_nonneg

theorem other_aux (hp : p ∈ primes P) :
    Auxiliary M H p m (otherMark P p) R δ := by
  have h := other_mean hp s.prime_dvd
  have hl (r) (hr : r ∈ (primes P).erase p) :=
    s.large.trans_le (mem_primes.mp (mem_of_mem_erase hr)).1.1
  refine ⟨⟨other_nonneg _ _, ?_, ?_,
    (other_second hp s.prime_dvd).trans s.band_bound⟩, (primes P).erase p, other_flags P p,
    fun _ hu => (mem_primes.mp (mem_of_mem_erase hu)).2, hl,
    fun _ hu => s.length.trans (hl _ hu).le,
    fun _ hu => (Nat.coprime_primes (mem_primes.mp hp).2
      (mem_primes.mp (mem_of_mem_erase hu)).2).mpr (mem_erase.mp hu).1.symm,
    fun _ hu => s.prime_cop _ (mem_of_mem_erase hu),
    fun _ hu => s.prime_dvd _ (mem_of_mem_erase hu)⟩
  · rw [h]
    exact sub_le_sub le_rfl s.band_missing
  rw [h]
  exact sub_le_self _ (by positivity)

end Setting
end ArrayChowla.Rows
end
end

-- Chowla.Rows.Record
/-! # The common public record

For a prime query at a site v, the decoder reconstructs the row residue from
the hypothesis that the site is a hit. The record itself stores no such
prime or residue. All dictionary ties use one fixed rule.
-/

noncomputable section
noncomputable section
open Finset Real ArrayChowla.Entropy ArrayChowla.Entropy.Haar ArrayChowla.Law
open scoped BigOperators
namespace ArrayChowla.Rows

variable {J α β : Type*} [Fintype J] {M P H m p : ℕ} [NeZero M] {b : J → Bin}
variable {W : ℕ → ℝ} {B R δ : ℝ}

abbrev Alphabet (β : Type*) (m : ℕ) (b : J → Bin) := β × Fin (m * Fixed.q b)

def trainD (b : J → Bin) (W : ℕ → ℝ) (c : Fixed.Choice b) :=
  tilt (Fixed.d b c) W (Fixed.U b c)

def trainP (b : J → Bin) (W : ℕ → ℝ) (p : ℕ) (c : Fixed.Choice b) :=
  tilt p W (Erase.mark (Fixed.d b c))

namespace Setting

variable (s : Setting M P H m b W B R δ)

theorem public_pos (s : Setting M P H m b W B R δ) : 0 < m * Fixed.q b :=
  Nat.mul_pos s.m_pos (Fixed.q_pos _)

/-- The stored upper word and the public starting residue. -/
def record (s : Setting M P H m b W B R δ) (z : ℕ → ℕ → β) (X n : ℕ) :
    Alphabet β m b :=
  (z X n, ⟨n % (m * Fixed.q b), Nat.mod_lt _ s.public_pos⟩)

theorem record_mod (s : Setting M P H m b W B R δ) (z : ℕ → ℕ → β) (X n) :
    (s.record z X n).2.val ≡ n [MOD m * Fixed.q b] := by
  simp [record, Nat.ModEq]

theorem D_dep (s : Setting M P H m b W B R δ) (c : Fixed.Choice b) :
    Depends (m * Fixed.q b) (trainD b W c) :=
  (((Depends.mark _).of_dvd ((d_dvd b c).trans (dvd_mul_left _ m))).mul
    (s.depends.of_dvd (dvd_mul_right _ _))).mul
    ((Fixed.U_dep b c).of_dvd (dvd_mul_left _ m))

theorem P_dep (s : Setting M P H m b W B R δ) (c : Fixed.Choice b) (p : ℕ) :
    Depends (p * (m * Fixed.q b)) (trainP b W p c) :=
  (((Depends.mark _).of_dvd (dvd_mul_right _ _)).mul
    (s.depends.of_dvd ((dvd_mul_right _ (Fixed.q b)).trans (dvd_mul_left _ p)))).mul
    ((Depends.mark _).of_dvd (((d_dvd b c).trans (dvd_mul_left _ m)).trans
      (dvd_mul_left _ p)))

theorem prime_public (s : Setting M P H m b W B R δ) (hp : p ∈ primes P) :
    p.Coprime (m * Fixed.q b) := by
  refine (s.prime_cop p hp).symm.mul_right ?_
  refine Nat.Coprime.prod_right fun i _ => Nat.Coprime.prod_right fun q hq => ?_
  exact s.prime_suffix hp (mem_biUnion.mpr ⟨i, mem_univ _, hq⟩)

def query (s : Setting M P H m b W B R δ) (d : Alphabet β m b)
    (hp : p ∈ primes P) (v : ℕ) : ℕ :=
  (Nat.chineseRemainder (s.prime_public hp) (p - v % p) d.2.val).val

theorem query_mod (s : Setting M P H m b W B R δ) (z : ℕ → ℕ → β) (X n : ℕ)
    (hp : p ∈ primes P) (v : ℕ) (hv : p ∣ n+v) :
    s.query (s.record z X n) hp v ≡ n [MOD p * (m * Fixed.q b)] := by
  have he : p ∣ (p - v % p) + v := by
    rw [dvd_at_remainder, Nat.sub_add_cancel (Nat.mod_lt _ (mem_primes.mp hp).2.pos).le]
  have h : p - v % p ≡ n [MOD p] :=
    Nat.ModEq.add_right_cancel' v ((Nat.modEq_zero_iff_dvd.mpr he).trans
      (Nat.modEq_zero_iff_dvd.mpr hv).symm)
  have hs := (Nat.chineseRemainder (s.prime_public hp) (p - v % p)
    (s.record z X n).2.val).prop
  exact (Nat.modEq_and_modEq_iff_modEq_mul (s.prime_public hp)).mp
    ⟨hs.1.trans h, hs.2.trans (s.record_mod z X n)⟩

variable [Fintype α] [Nonempty α]

/-- The two lifted dictionaries. -/
def Dwords (s : Setting M P H m b W B R δ) (A : α → Fin H → ℝ) (c : Fixed.Choice b) :=
  liftWords (s.composite c).divisor (s.composite c).short A

def Pwords (s : Setting M P H m b W B R δ) (A : α → Fin H → ℝ) (hp : p ∈ primes P) :=
  liftWords (s.prime hp).divisor (s.prime hp).short A

/-- The fitted composite label and its block. -/
def Dletter (s : Setting M P H m b W B R δ) (A : α → Fin H → ℝ)
    (U : β → Fin (P*H) → ℝ) (d : Alphabet β m b) (c : Fixed.Choice b) : α :=
  best (fun a => distance (trainD b W c) d.2.val (s.Dwords A c a) (U d.1))

def Dword (s : Setting M P H m b W B R δ) (A : α → Fin H → ℝ)
    (U : β → Fin (P*H) → ℝ) (d : Alphabet β m b) (c : Fixed.Choice b) : Fin (P*H) → ℝ :=
  s.Dwords A c (s.Dletter A U d c)

def Dblock (s : Setting M P H m b W B R δ) (A : α → Fin H → ℝ)
    (U : β → Fin (P*H) → ℝ) (z : ℕ → ℕ → β) (c : Fixed.Choice b) : Block (P*H) :=
  fun X n => s.Dword A U (s.record z X n) c

variable [DecidableEq J]

def Pletter (s : Setting M P H m b W B R δ) (A : α → Fin H → ℝ)
    (U : β → Fin (P*H) → ℝ) (d : Alphabet β m b) (hp : p ∈ primes P) (n : ℕ) : α :=
  best (fun a => objective (trainP b W p) n (s.Dword A U d) (s.Pwords A hp a))

def Pword (s : Setting M P H m b W B R δ) (A : α → Fin H → ℝ)
    (U : β → Fin (P*H) → ℝ) (d : Alphabet β m b) (hp : p ∈ primes P) (n : ℕ) :
    Fin (P*H) → ℝ :=
  s.Pwords A hp (s.Pletter A U d hp n)

def Pblock (s : Setting M P H m b W B R δ) (A : α → Fin H → ℝ)
    (U : β → Fin (P*H) → ℝ) (z : ℕ → ℕ → β) (hp : p ∈ primes P) : Block (P*H) :=
  fun X n => s.Pword A U (s.record z X n) hp n

/-- This decoder uses only the record, the queried prime and the queried site. -/
def decode (s : Setting M P H m b W B R δ) (A : α → Fin H → ℝ)
    (U : β → Fin (P*H) → ℝ) (d : Alphabet β m b) (p : ℕ) (v : Fin (P*H)) : ℝ :=
  if hp : p ∈ primes P then s.Pword A U d hp (s.query d hp v.val) v else 0

include s
variable {A : α → Fin H → ℝ} (U : β → Fin (P*H) → ℝ) (z : ℕ → ℕ → β)

theorem decodes (h : ∀ a i, |A a i| ≤ 1) :
    Combine.Decodes P H B W (s.record z) (s.decode A U) := by
  constructor
  · intro d p hp v
    rw [decode, dite_eq_left hp]
    exact lift_one h (s.prime hp).divisor (s.prime hp).short _ _
  refine ⟨fun d v => W (d.2.val + v.val), fun d v => ⟨s.nonneg _,s.bound _⟩, ?_⟩
  intro X n v
  exact s.depends _ _ (((s.record_mod z X n).of_dvd (dvd_mul_right _ _)).add_right _)

theorem decode_hit (A : α → Fin H → ℝ) (X n : ℕ)
    (hp : p ∈ primes P) (v : Fin (P*H)) (hv : p ∣ n+v.val) :
    s.decode A U (s.record z X n) p v = s.Pblock A U z hp X n v := by
  have he := s.query_mod z X n hp v.val hv
  let d := s.record z X n
  have hh (a) :
      objective (trainP b W p) (s.query d hp v.val) (s.Dword A U d) (s.Pwords A hp a) =
      objective (trainP b W p) n (s.Dword A U d) (s.Pwords A hp a) := by
    refine expect_congr rfl fun c _ => expect_congr rfl fun i _ => ?_
    exact congrArg (· * _) (s.P_dep c p _ _ (he.add_right i.val))
  rw [decode, dite_eq_left hp]
  unfold Pblock Pword Pletter
  rw [funext hh]

omit [DecidableEq J] in
theorem Dbest (A : α → Fin H → ℝ) (X n : ℕ) (c : Fixed.Choice b) (a : α) :
    distance (trainD b W c) n (s.Dblock A U z c X n) (U (z X n)) ≤
      distance (trainD b W c) n (s.Dwords A c a) (U (z X n)) := by
  have he (w : Fin (P*H) → ℝ) : distance (trainD b W c) n w (U (z X n)) =
      distance (trainD b W c) (s.record z X n).2.val w (U (z X n)) := by
    refine expect_congr rfl fun i _ => ?_
    exact congrArg (· * _) (s.D_dep c _ _ ((s.record_mod z X n).symm.add_right i.val))
  rw [he, he (s.Dwords A c a)]
  exact best_le (fun a => distance (trainD b W c) (s.record z X n).2.val
    (s.Dwords A c a) (U (z X n))) a

end Setting
end ArrayChowla.Rows
end
end

-- Chowla.Rows.Weights
/-! # Bounds and identities for the reference weights -/

noncomputable section
noncomputable section
open Finset Real ArrayChowla.Entropy ArrayChowla.Entropy.Haar ArrayChowla.Law
open scoped BigOperators
namespace ArrayChowla.Rows
open Combine (otherMark)
variable {J : Type*} [Fintype J] {M P H m p : ℕ} [NeZero M] {b : J → Bin}
variable {W : ℕ → ℝ} {B R δ : ℝ}

def maxWeight (P : ℕ) (B R : ℝ) : ℝ := B*(1 + R + 5*P)

/-- Lower measure after the choices inside a fixed suffix have been averaged. -/
def lowerW [DecidableEq J] (b : J → Bin) (W : ℕ → ℝ) (P n : ℕ) : ℝ :=
  W n * (1 + Fixed.A b n + Fixed.V b n + top P n)

def upperW (b : J → Bin) (W : ℕ → ℝ) (n : ℕ) : ℝ :=
  W n * Fixed.L b n

namespace Setting
variable (s : Setting M P H m b W B R δ)
include s

theorem cap_nonneg : 0 ≤ maxWeight P B R := by
  have := s.B_nonneg
  have := s.R_nonneg
  unfold maxWeight
  positivity

theorem fullD_mul (c : Fixed.Choice b) (n) :
    full W (Fixed.U b c) (top P) (Fixed.d b c*n) = full W (Fixed.U b c) (top P) n := by
  rw [full, s.Wd, s.separate.U_mul, (top_flags P).mul (fun _ h => (s.composite_prime c h).symm)]
  rfl

theorem fullD_bound (c : Fixed.Choice b) (n) :
    full W (Fixed.U b c) (top P) n ≤ maxWeight P B R := by
  have ht := top_nonneg P n
  have hu := Fixed.U_nonneg b c n
  refine mul_le_mul (s.bound n) ?_ (by positivity) s.B_nonneg
  linarith [(Fixed.U_le b c n).trans s.cap, top_le P n, Nat.cast_nonneg (α := ℝ) P]

theorem trainD_bdd (c : Fixed.Choice b) : Bdd fun _ n => trainD b W c n :=
  (s.composite c).tilt_bdd (s.U_aux c)

theorem trainD_nonneg (c : Fixed.Choice b) (n) : 0 ≤ trainD b W c n :=
  (s.composite c).tilt_nonneg (s.U_aux c) n

theorem trainP_bdd (hp : p ∈ primes P) (c : Fixed.Choice b) :
    Bdd fun _ n => trainP b W p c n :=
  (s.prime hp).mark_bdd.mul
    <| ((Depends.mark _).of_dvd ((d_dvd b c).trans s.suffix_dvd)).bdd

theorem trainP_nonneg (hp : p ∈ primes P) (c : Fixed.Choice b) (n) :
    0 ≤ trainP b W p c n := mul_nonneg ((s.prime hp).mark_nonneg _) (Erase.mark_nonneg _ _)

theorem errD_nonneg (c : Fixed.Choice b) {N : ℕ} {Y a : Block N} (u : Cut) (k : ℕ)
    (ha : One a) (hy : One Y) : 0 ≤ err u k (trainD b W c) a Y :=
  err_nonneg u k (s.trainD_bdd c) (s.trainD_nonneg c) ha hy

omit [NeZero M] s in
theorem prime_swap (c : Fixed.Choice b) (n) :
    (𝔼 p ∈ primes P, trainP b W p c n) = tilt (Fixed.d b c) W (top P) n := by
  unfold trainP tilt rowWeight top markMean
  rw [← expect_mul, ← expect_mul]
  ring

theorem W_bdd : Bdd fun _ n => W n := (s.depends.of_dvd s.base_dvd).bdd

theorem upper_bdd : Bdd fun _ n => upperW b W n :=
  s.W_bdd.mul ((Fixed.L_dep b).of_dvd s.suffix_dvd).bdd

theorem upper_nonneg (n) : 0 ≤ upperW b W n :=
  mul_nonneg (s.nonneg _) (Fixed.L_nonneg _ _)

variable [DecidableEq J]

theorem fullP_mul (hp : p ∈ primes P) (n) :
    full W (Fixed.V b) (otherMark P p) (p*n) = full W (Fixed.V b) (otherMark P p) n := by
  have hc (r) (hr : r ∈ (primes P).erase p) : r.Coprime p :=
    (Nat.coprime_primes (mem_primes.mp (mem_of_mem_erase hr)).2 (mem_primes.mp hp).2).mpr
      (mem_erase.mp hr).1
  rw [full, s.Wp p hp, s.separate.V_flags.mul (fun _ h => (s.prime_suffix hp h).symm),
    (other_flags P p).mul hc]
  rfl

theorem V_le (n) : Fixed.V b n ≤ 3*(P:ℝ) := by
  unfold Fixed.V
  refine (expect_le_expect (g := fun _ => (3:ℝ)*P) ?_).trans_eq (Fintype.expect_const _)
  intro c _
  unfold Erase.mark
  split
  · exact_mod_cast s.hi c
  positivity

theorem fullP_bound (hp : p ∈ primes P) (n) :
    full W (Fixed.V b) (otherMark P p) n ≤ maxWeight P B R := by
  have ht := other_nonneg P p n
  have hv := (s.V_aux hp).nonneg n
  refine mul_le_mul (s.bound n) ?_ (by positivity) s.B_nonneg
  linarith only [s.V_le n, (other_le P p n).trans (top_le P n), s.R_nonneg]

omit [NeZero M] s in
theorem A_nonneg (n) : 0 ≤ Fixed.A b n :=
  expect_nonneg fun _ _ => Fixed.U_nonneg _ _ _

theorem V_nonneg (n) : 0 ≤ Fixed.V b n :=
  (s.separate.V_density s.suffix_dvd).nonneg n

theorem lower_bdd : Bdd fun _ n => lowerW b W P n := by
  have hA := bdd_expect univ (fun c _ n => Fixed.U b c n)
    (fun c _ => (s.U_aux c).depends.bdd)
  have hV := ((s.separate.V_density s.suffix_dvd).depends.of_dvd s.suffix_dvd).bdd
  have ht := (top_flags P).depends s.prime_dvd
  exact s.W_bdd.mul ((((bdd_const 1).add hA).add hV).add ht.bdd)

theorem lower_nonneg (n) : 0 ≤ lowerW b W P n :=
  mul_nonneg (s.nonneg _) (add_nonneg (add_nonneg
    (add_nonneg zero_le_one (A_nonneg (b := b) n)) (s.V_nonneg n)) (top_nonneg _ _))

theorem lowerD (n) :
    (𝔼 c, full W (Fixed.U b c) (top P) n) ≤ lowerW b W P n := by
  simp only [full, ← mul_expect, expect_add_distrib, Fintype.expect_const]
  unfold lowerW Fixed.A
  exact mul_le_mul_of_nonneg_left (add_le_add (le_add_of_nonneg_right (s.V_nonneg n)) le_rfl)
    (s.nonneg n)

theorem lowerP (p n) : full W (Fixed.V b) (otherMark P p) n ≤ lowerW b W P n := by
  refine mul_le_mul_of_nonneg_left ?_ (s.nonneg n)
  linarith only [A_nonneg (b := b) n, other_le P p n]

theorem upperD (n) :
    (𝔼 c, trainD b W c n) = upperW b W n := by
  rw [upperW, s.separate.L_eq, mul_expect]
  refine expect_congr rfl fun c _ => ?_
  unfold trainD tilt rowWeight
  ring

omit [NeZero M] s in
theorem trainP_avg (p n) : (𝔼 c, trainP b W p c n) = tilt p W (Fixed.V b) n := by
  unfold trainP tilt Fixed.V
  rw [mul_expect]

end Setting
end ArrayChowla.Rows
end
end

-- Chowla.Rows.Fits
/-! # The fitted composite and prime rows -/

noncomputable section
noncomputable section
open Finset Real ArrayChowla.Entropy ArrayChowla.Entropy.Haar ArrayChowla.Law
open scoped BigOperators
namespace ArrayChowla.Rows
open Combine (otherMark)

variable {J α β : Type*} [Fintype J] [Fintype α] [Nonempty α]
variable {M P H m p k l F : ℕ} [NeZero M] {b : J → Bin}
variable {W : ℕ → ℝ} {B R δ D t τ : ℝ} {u : Cut} {Y : Obs}

namespace Setting
variable (s : Setting M P H m b W B R δ)
variable {A : α → Fin H → ℝ} {U : β → Fin (P*H) → ℝ}
variable (ha : ∀ a i, |A a i| ≤ 1) (hu : ∀ a i, |U a i| ≤ 1)
variable (a : ℕ → ℕ → α) (z : ℕ → ℕ → β)
include s ha

theorem one_D (U : β → Fin (P*H) → ℝ) (z : ℕ → ℕ → β) (c : Fixed.Choice b) :
    One (s.Dblock A U z c) :=
  fun _ _ _ => lift_one ha (s.composite c).divisor (s.composite c).short _ _

include hu in
theorem train_composite (u : Cut) (k : ℕ) (hy : UnitBound Y) (c : Fixed.Choice b) :
    err u k (trainD b W c) (s.Dblock A U z c)
        (pull (s.composite c).divisor (s.composite c).short (select A a)) ≤
      8 * err u k (trainD b W c)
        (pull (s.composite c).divisor (s.composite c).short (select A a)) (view (P*H) Y) +
      8 * err u k (trainD b W c) (view (P*H) Y) (select U z) := by
  have h := train u k (β := Unit) (Ω := fun _ => trainD b W c)
    (W := trainD b W c) (Q := fun _ => select U z)
    (fun _ => s.trainD_bdd c) (fun _ => s.trainD_nonneg c)
    (fun _ => Fintype.expect_const _) (s.one_D ha U z c)
    (one_pull (s.composite c).divisor (s.composite c).short (one_select ha a))
    (fun _ => one_select hu z) (one_view hy (P*H))
  simp only [objective, Fintype.expect_const] at h
  exact h fun X n => s.Dbest U z A X n c (a X (origin (Fixed.d b c) n))

include hu in
theorem composite_fit (hy : Fit u F Y τ) (hr : Rate B R δ D t)
    (hc : log (Fintype.card (α × α)) + 18 ≤ t*H*δ) (c : Fixed.Choice b)
    (hkl : k ≤ Fixed.d b c*l) (hl : Fixed.d b c*l ≤ F) :
    err u k (out (Fixed.d b c) W (top P)) (s.Dblock A U z c) (view (P*H) Y) ≤
      32 * (6 * (Fixed.d b c:ℝ) * (err u l (full W (Fixed.U b c) (top P))
        (select A a) (view H Y) + maxWeight P B R * (4*τ)) +
        err u k (trainD b W c) (view (P*H) Y) (select U z)) + 138*k*δ :=
  (s.composite c).fit (s.U_aux c) (s.top_aux c) hr hc ha
    (fun X n => s.Dletter A U (s.record z X n) c) a hy hkl hl
    (s.fullD_mul c) s.cap_nonneg (s.fullD_bound c)
    (s.train_composite ha hu a z u k hy.bound c)

variable [DecidableEq J]

theorem one_P (U : β → Fin (P*H) → ℝ) (z : ℕ → ℕ → β) (hp : p ∈ primes P) :
    One (s.Pblock A U z hp) :=
  fun _ _ _ => lift_one ha (s.prime hp).divisor (s.prime hp).short _ _

theorem train_prime (U : β → Fin (P*H) → ℝ) (u : Cut) (k : ℕ) (hy : UnitBound Y)
    (hp : p ∈ primes P) :
    err u k (tilt p W (Fixed.V b)) (s.Pblock A U z hp)
        (pull (s.prime hp).divisor (s.prime hp).short (select A a)) ≤
      8 * err u k (tilt p W (Fixed.V b))
        (pull (s.prime hp).divisor (s.prime hp).short (select A a)) (view (P*H) Y) +
      8 * (𝔼 c, err u k (trainP b W p c) (view (P*H) Y) (s.Dblock A U z c)) := by
  refine train u k (s.trainP_bdd hp) (s.trainP_nonneg hp) (trainP_avg p)
    (s.one_P ha U z hp)
    (one_pull (s.prime hp).divisor (s.prime hp).short (one_select ha a))
    (s.one_D ha U z) (one_view hy (P*H)) ?_
  intro X n
  exact best_le (fun j => objective (trainP b W p) n (s.Dword A U (s.record z X n))
    (s.Pwords A hp j)) (a X (origin p n))

theorem prime_fit (U : β → Fin (P*H) → ℝ) (hy : Fit u F Y τ)
    (hr : Rate B R δ D t) (hc : log (Fintype.card (α × α)) + 18 ≤ t*H*δ)
    (hp : p ∈ primes P) (hkl : k ≤ p*l) (hl : p*l ≤ F) :
    err u k (out p W (otherMark P p)) (s.Pblock A U z hp) (view (P*H) Y) ≤
      32 * (6 * (p:ℝ) * (err u l (full W (Fixed.V b) (otherMark P p))
        (select A a) (view H Y) + maxWeight P B R * (4*τ)) +
        (𝔼 c, err u k (trainP b W p c) (view (P*H) Y) (s.Dblock A U z c))) + 138*k*δ :=
  (s.prime hp).fit (s.V_aux hp) (s.other_aux hp) hr hc ha
    (fun X n => s.Pletter A U (s.record z X n) hp n) a hy hkl hl
    (s.fullP_mul hp) s.cap_nonneg (s.fullP_bound hp)
    (s.train_prime ha a z U u k hy.bound hp)

end Setting
end ArrayChowla.Rows
end
end

-- Chowla.Rows.Insert
/-! # Inserting the top prime by averaging the composite rows -/

noncomputable section
noncomputable section
open Finset Real ArrayChowla.Entropy ArrayChowla.Entropy.Haar ArrayChowla.Law
open scoped BigOperators
namespace ArrayChowla.Rows

/-- The cost of one fitting operation, before time normalization. -/
def charge (P k : ℕ) (δ E₀ E₁ : ℝ) : ℝ :=
  32 * (18 * P * E₀ + E₁) + 138*k*δ

theorem charge_mono {P k : ℕ} {δ a b x y : ℝ} (ha : a ≤ b) (hx : x ≤ y) :
    charge P k δ a x ≤ charge P k δ b y :=
  (add_le_add) (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left ha (by positivity)) hx) (by norm_num)) le_rfl

theorem charge_avg {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (P k : ℕ) (δ : ℝ)
    (a b : ι → ℝ) :
    (𝔼 i ∈ s, charge P k δ (a i) (b i)) =
      charge P k δ (𝔼 i ∈ s, a i) (𝔼 i ∈ s, b i) := by
  simp only [charge, expect_add_distrib, ← mul_expect, expect_const hs]

theorem charge_limit {P e k : ℕ} {x : ℝ} (he : e ≤ 3*P) (hx : 0 ≤ x) (δ y : ℝ) :
    32 * (6 * (e:ℝ) * x + y) + 138*k*δ ≤ charge P k δ x y := by
  have hh : (e:ℝ) ≤ 3*P := by exact_mod_cast he
  unfold charge
  linarith only [mul_le_mul_of_nonneg_right hh hx]

variable {J α β : Type*} [Fintype J] [DecidableEq J] [Fintype α] [Nonempty α]
variable {M P H m p k l F : ℕ} [NeZero M] {b : J → Bin}
variable {W : ℕ → ℝ} {B R δ D t τ : ℝ} {u : Cut} {Y : Obs}

namespace Setting
variable (s : Setting M P H m b W B R δ)
variable {A : α → Fin H → ℝ} {U : β → Fin (P*H) → ℝ}
variable (ha : ∀ a i, |A a i| ≤ 1) (hu : ∀ a i, |U a i| ≤ 1)
variable (a : ℕ → ℕ → α) (z : ℕ → ℕ → β)
include s

theorem lowerD_err (u : Cut) (l : ℕ) {a Y : Block H} (ha : One a) (hy : One Y) :
    (𝔼 c, err u l (full W (Fixed.U b c) (top P)) a Y) ≤ err u l (lowerW b W P) a Y := by
  have hh (c : Fixed.Choice b) (_ : c ∈ univ) :=
    (s.composite c).full_bdd (s.U_aux c) (s.top_aux c)
  have hm := bdd_expect univ (fun c _ n => full W (Fixed.U b c) (top P) n) hh
  rw [← err_avg u l (Ω := fun c => full W (Fixed.U b c) (top P)) (fun c => hh c (mem_univ c))
    ha hy]
  exact err_mono u l hm s.lower_bdd ha hy s.lowerD

theorem upperD_err (u : Cut) (k : ℕ) {a Y : Block (P*H)} (ha : One a) (hy : One Y) :
    (𝔼 c, err u k (trainD b W c) Y a) = err u k (upperW b W) a Y := by
  rw [← err_avg u k s.trainD_bdd hy ha, funext s.upperD, err_comm]

omit [DecidableEq J] in
theorem swapped_err (u : Cut) (k : ℕ) (c : Fixed.Choice b)
    {a Y : Block (P*H)} (ha : One a) (hy : One Y) :
    (𝔼 p ∈ primes P, err u k (trainP b W p c) Y a) ≤
      err u k (out (Fixed.d b c) W (top P)) a Y := by
  rw [← err_average_over u k (primes P) (Ω := fun p => trainP b W p c)
    (fun _ h => s.trainP_bdd h c) hy ha, funext (prime_swap (W := W) (P := P) c),
    err_comm u k _ Y a, (s.composite c).err_out (s.top_aux c) u k ha hy]
  exact le_add_of_nonneg_left <| err_nonneg u k (s.composite c).mark_bdd
    (s.composite c).mark_nonneg ha hy

include ha hu in
theorem insert_prime (hy : Fit u F Y τ) (hr : Rate B R δ D t)
    (hc : log (Fintype.card (α × α)) + 18 ≤ t*H*δ)
    (hkl : k ≤ P*l) (hl : 3*P*l ≤ F) :
    (𝔼 p ∈ primes P, 𝔼 c, err u k (trainP b W p c) (view (P*H) Y) (s.Dblock A U z c)) ≤
      charge P k δ
        (err u l (lowerW b W P) (select A a) (view H Y) + maxWeight P B R * (4*τ))
        (err u k (upperW b W) (select U z) (view (P*H) Y)) := by
  let X (c : Fixed.Choice b) := err u l (full W (Fixed.U b c) (top P)) (select A a)
    (view H Y) + maxWeight P B R * (4*τ)
  let Z (c : Fixed.Choice b) := err u k (trainD b W c) (view (P*H) Y) (select U z)
  have hx (c) : 0 ≤ X c :=
    (add_nonneg) (err_nonneg u l ((s.composite c).full_bdd (s.U_aux c) (s.top_aux c))
      ((s.composite c).full_nonneg (s.U_aux c) (s.top_aux c))
      (one_select ha a) (one_view hy.bound H))
      (mul_nonneg s.cap_nonneg (mul_nonneg (by norm_num) hy.nonneg))
  rw [expect_comm]
  refine le_trans (b := 𝔼 c, charge P k δ (X c) (Z c)) ?_ ?_
  · refine expect_le_expect fun c _ => ?_
    refine (s.swapped_err u k c (s.one_D ha U z c) (one_view hy.bound _)).trans ?_
    refine (s.composite_fit ha hu a z hy hr hc c
      (hkl.trans (Nat.mul_le_mul_right _ (s.lo c)))
      ((Nat.mul_le_mul_right _ (s.hi c)).trans hl)).trans ?_
    exact charge_limit (s.hi c) (hx c) _ _
  rw [charge_avg univ univ_nonempty]
  unfold X Z
  rw [expect_add_distrib, Fintype.expect_const,
    s.upperD_err u k (one_select hu z) (one_view hy.bound _)]
  exact charge_mono (add_le_add (s.lowerD_err u l (one_select ha a)
    (one_view hy.bound _)) le_rfl) le_rfl

end Setting
end ArrayChowla.Rows
end
end

-- Chowla.Rows.Before
/-! # Fitting the prime rows on the common public record -/

noncomputable section
noncomputable section
open Finset Real ArrayChowla.Entropy ArrayChowla.Entropy.Haar ArrayChowla.Law
open scoped BigOperators
namespace ArrayChowla.Rows
open Combine (before otherMark)

variable {J α β : Type*} [Fintype J] [DecidableEq J] [Fintype α] [Nonempty α]
variable {M P H m p k l F : ℕ} [NeZero M] {b : J → Bin}
variable {W : ℕ → ℝ} {B R δ D t τ : ℝ} {u : Cut} {Y : Obs}

namespace Setting
variable (s : Setting M P H m b W B R δ)
variable {A : α → Fin H → ℝ} {U : β → Fin (P*H) → ℝ}
variable (ha : ∀ a i, |A a i| ≤ 1) (hu : ∀ a i, |U a i| ≤ 1)
variable (a : ℕ → ℕ → α) (z : ℕ → ℕ → β)
include s
theorem decode_err (U : β → Fin (P*H) → ℝ) (u : Cut) (k : ℕ)
    (hp : p ∈ primes P) (Y : Obs) :
    err u k (out p W (otherMark P p))
      (fun X n => s.decode A U (s.record z X n) p) (view (P*H) Y) =
      err u k (out p W (otherMark P p)) (s.Pblock A U z hp) (view (P*H) Y) := by
  refine I_congr u k fun X n _ _ => expect_congr rfl fun v _ => ?_
  by_cases h : p ∣ n + v.val
  · simp only [s.decode_hit U z A X n hp v h]
  simp [out, rowWeight, Erase.mark, h]

include ha

theorem before_eq (U : β → Fin (P*H) → ℝ) (u : Cut) (T : ℕ) (hy : UnitBound Y) :
    before u T P H W (s.record z) (s.decode A U) Y =
    1 / (T*P:ℝ) * (𝔼 p ∈ primes P, err u (T*P*32) (out p W (otherMark P p))
      (fun X n => s.decode A U (s.record z X n) p) (view (P*H) Y)) := by
  have hd := s.decodes U z ha
  unfold before
  congr 1
  refine I_expect u (T*P*32) (primes P)
    (fun p X n => distance (out p W (otherMark P p)) n
      (s.decode A U (s.record z X n) p) (view (P*H) Y X n)) ?_
  intro p hp
  exact bdd_distance ((s.prime hp).out_bdd (s.other_aux hp))
    (a := fun X n => s.decode A U (s.record z X n) p)
    (fun _ _ _ => hd.bound _ _ hp _) (one_view hy _)

theorem prime_one_err (U : β → Fin (P*H) → ℝ) (hy : Fit u F Y τ) (hr : Rate B R δ D t)
    (hc : log (Fintype.card (α × α)) + 18 ≤ t*H*δ)
    (hkl : k ≤ P*l) (hl : 3*P*l ≤ F) (hp : p ∈ primes P) :
    err u k (out p W (otherMark P p))
      (fun X n => s.decode A U (s.record z X n) p) (view (P*H) Y) ≤
    charge P k δ
      (err u l (lowerW b W P) (select A a) (view H Y) + maxWeight P B R * (4*τ))
      (𝔼 c, err u k (trainP b W p c) (view (P*H) Y) (s.Dblock A U z c)) := by
  rw [s.decode_err z U u k hp]
  have hp₁ := (mem_primes.mp hp).1.1
  have hp₂ : p ≤ 3*P := by have := (mem_primes.mp hp).1.2; omega
  have hW := (s.prime hp).full_bdd (s.V_aux hp) (s.other_aux hp)
  have hN := (s.prime hp).full_nonneg (s.V_aux hp) (s.other_aux hp)
  have hlo := one_select ha a
  have hv := one_view hy.bound H
  have h0 := add_nonneg (err_nonneg u l hW hN hlo hv)
    (mul_nonneg s.cap_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hy.nonneg))
  refine (s.prime_fit ha a z U hy hr hc hp
    (hkl.trans (Nat.mul_le_mul_right _ hp₁))
    ((Nat.mul_le_mul_right _ hp₂).trans hl)).trans ?_
  refine (charge_limit hp₂ h0 _ _).trans ?_
  exact charge_mono (add_le_add (err_mono u l hW s.lower_bdd hlo hv (s.lowerP p))
    le_rfl) le_rfl

include hu in
theorem before_raw {T : ℕ} (hy : Fit u F Y τ) (hr : Rate B R δ D t)
    (hc : log (Fintype.card (α × α)) + 18 ≤ t*H*δ) (hl : 3*P*(T*128) ≤ F) :
    before u T P H W (s.record z) (s.decode A U) Y ≤
      (1/(T*P:ℝ)) * charge P (T*P*32) δ
        (err u (T*128) (lowerW b W P) (select A a) (view H Y) + maxWeight P B R * (4*τ))
        (charge P (T*P*32) δ
          (err u (T*128) (lowerW b W P) (select A a) (view H Y) + maxWeight P B R * (4*τ))
          (err u (T*P*32) (upperW b W) (select U z) (view (P*H) Y))) := by
  have hkl : T*P*32 ≤ P*(T*128) := by
    rw [Nat.mul_comm T P, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  rw [s.before_eq ha z U u T hy.bound]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  let X := err u (T*128) (lowerW b W P) (select A a) (view H Y) + maxWeight P B R * (4*τ)
  let E (p) := 𝔼 c, err u (T*P*32) (trainP b W p c) (view (P*H) Y) (s.Dblock A U z c)
  refine le_trans (b := 𝔼 p ∈ primes P, charge P (T*P*32) δ X (E p)) ?_ ?_
  · exact expect_le_expect (fun _ hp => s.prime_one_err ha a z U hy hr hc hkl hl hp)
  rw [charge_avg _ s.band, expect_const s.band]
  exact charge_mono le_rfl (s.insert_prime ha hu a z hy hr hc hkl hl)

end Setting
end ArrayChowla.Rows
end
end
