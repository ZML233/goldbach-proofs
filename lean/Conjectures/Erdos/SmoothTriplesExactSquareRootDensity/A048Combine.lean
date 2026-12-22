import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A020Law
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A022LinearForms

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- Chowla.Combine.Moments
/-! # The cost of clipping the tests

At each position the scores use earlier prime marks. Their negative tails
are dominated by the square of one plus the full prime mark mean.
-/

noncomputable section
open Finset
open scoped BigOperators
noncomputable section
namespace ArrayChowla.Combine
open Law Erase

variable {P p q d : ℕ} {B K : ℝ}

theorem I_mark (u : Cut) (b : ℕ) (hd : 0 < d) :
    I u b (fun _ n => mark d n) = b := by
  have he (n : ℕ) : mark d n = (d : ℝ) * (if d ∣ n then 1 else 0) := by simp [mark]
  simp only [he]
  rw [I_const_mul u b _ (Swap.bdd_dvd d), Swap.I_dvd u b hd, mul_left_comm,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hd.ne'), mul_one]

private theorem I_mark_pair (u : Cut) (b : ℕ) (hp : p ∈ primes P) (hq : q ∈ primes P) :
    I u b (fun _ n => mark p n * mark q n) ≤
      b * (1 + if p = q then 2 * (P : ℝ) else 0) := by
  obtain ⟨⟨_,hmax⟩,hp'⟩ := mem_primes.mp hp
  have hq' := (mem_primes.mp hq).2
  by_cases h : p = q
  · subst q
    have he (n : ℕ) : mark p n * mark p n = (p : ℝ) * mark p n := by
      unfold mark
      split <;> simp
    have hb : Bdd (fun _ n => mark p n) := bdd_mark p 0
    simp only [he, ↓reduceIte]
    rw [I_const_mul u b _ hb, I_mark u b hp'.pos, mul_comm (p : ℝ)]
    exact mul_le_mul_of_nonneg_left
      ((show (p : ℝ) ≤ 2*P by exact_mod_cast hmax.le).trans
        (le_add_of_nonneg_left zero_le_one)) (Nat.cast_nonneg _)
  · have hc := (Nat.coprime_primes hp' hq').mpr h
    have he (n : ℕ) : mark p n * mark q n = mark (p*q) n := by
      have he' : p*q ∣ n ↔ p ∣ n ∧ q ∣ n :=
        ⟨fun h => ⟨dvd_of_mul_right_dvd h, dvd_of_mul_left_dvd h⟩,
          fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
      by_cases h₁ : p ∣ n <;> by_cases h₂ : q ∣ n <;> simp [mark, he', h₁, h₂]
    simp only [he, I_mark u b (Nat.mul_pos hp'.pos hq'.pos), ite_eq_right h, add_zero, mul_one]
    exact le_rfl

/-- The full mean has only the diagonal contribution beyond the square
of its mean. -/
theorem I_markMean_sq (u : Cut) (b : ℕ) (hs : (primes P).Nonempty) :
    I u b (fun X n => (markMean P X n)^2) ≤
      b * (1 + 2 * (P : ℝ) / (primes P).card) := by
  let F (p q : ℕ) : Obs := fun _ n => mark p n * mark q n
  have hF (p q : ℕ) : Bdd (F p q) := (bdd_mark p 0).mul (bdd_mark q 0)
  simp only [markMean, sq]
  simp only [expect_mul]
  simp only [mul_expect]
  rw [I_expect u b (primes P) (fun p X n => 𝔼 q ∈ primes P, F p q X n)
    (fun p _ => bdd_expect _ _ (fun q _ => hF p q))]
  apply expect_le hs
  intro p hp
  rw [I_expect u b (primes P) (F p) (fun q _ => hF p q)]
  calc
    _ ≤ 𝔼 q ∈ primes P, b * (1 + if p = q then 2 * (P : ℝ) else 0) :=
      expect_le_expect fun q hq => I_mark_pair u b hp hq
    _ = _ := by
      rw [← mul_expect, expect_add_distrib, expect_const hs, expect_eq_sum_div_card,
        sum_ite_eq, ite_eq_left hp]

def tail (P : ℕ) (B K : ℝ) (z : ℕ) : ℝ :=
  (64 * B^2 / K) * (1 + markMean P 0 z)^2

def tailCost (P : ℕ) (B K : ℝ) : ℝ :=
  (64 * B^2 / K) * (4 + 4 * P / (primes P).card)

theorem bdd_tail (P : ℕ) (B K : ℝ) : Bdd (fun _ n => tail P B K n) :=
  (bdd_const _).mul ((bdd_const 1).add (reads_markMean P).bdd).sq

theorem I_tail (u : Cut) (b : ℕ) (B : ℝ) (hK : 0 < K) (hs : (primes P).Nonempty) :
    I u b (fun _ n => tail P B K n) ≤ b * tailCost P B K := by
  have hM := (reads_markMean P).bdd
  have h := I_mono u b ((bdd_const 1).add hM).sq
    ((bdd_const 2).add ((bdd_const 2).mul hM.sq)) (fun X n => by
      linarith only [sq_nonneg (1 - markMean P X n)])
  rw [I_add _ _ (bdd_const 2) ((bdd_const 2).mul hM.sq), I_const, I_const_mul _ _ _ hM.sq] at h
  change I u b (fun X n => (64 * B^2 / K) * (1 + markMean P X n)^2) ≤ _
  unfold tailCost
  rw [I_const_mul u b _ ((bdd_const 1).add hM).sq, mul_left_comm (b : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h' := I_markMean_sq u b hs
  simp only [div_eq_mul_inv] at h' ⊢
  linarith only [h, h']

end ArrayChowla.Combine
end
end

-- Chowla.Combine.Clip
/-! # Clipping only the unfavorable side

An unexpectedly large negative coefficient is harmful only when its
prime is absent. Replacing it by the clipping threshold therefore costs
at most the lost coefficient, without an additional prime mark.
-/

noncomputable section
open Finset
open scoped BigOperators
noncomputable section
namespace ArrayChowla.Combine
open Law Erase

variable {P H p : ℕ} {w B K : ℝ} {a : ℕ → ℝ}

theorem coefficient_bound (hs : (primes P).Nonempty) (hw : 0 ≤ w) (hw' : w ≤ B)
    (ha : ∀ p ∈ primes P, |a p| ≤ 1) (hp : p ∈ primes P) (z : ℕ) :
    -(8 * B * (1 + markMean P 0 z)) ≤ coefficient P p z w a ∧
      coefficient P p z w a ≤ 4*B := by
  have hB := hw.trans hw'
  have h (q : ℕ) (hq : q ∈ primes P) :
      0 ≤ w * (a p - a q)^2 ∧ w * (a p - a q)^2 ≤ 4 * B := by
    have hb : |a p - a q| ≤ 2 :=
      (abs_sub _ _).trans (by linarith only [ha p hp, ha q hq])
    have hb' : (a p - a q)^2 ≤ 4 := by
      rw [← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) hb 2).trans (by norm_num)
    rw [mul_comm (4:ℝ)]
    exact ⟨mul_nonneg hw (sq_nonneg _), mul_le_mul hw' hb' (sq_nonneg _) hB⟩
  constructor
  · calc
      _ = 𝔼 q ∈ primes P, -(8*B*(1 + mark q z)) := by
        rw [expect_neg_distrib, ← mul_expect, expect_add_distrib, expect_const hs]
        rfl
      _ ≤ _ := by
        refine expect_le_expect fun q hq => ?_
        have hq' := mark_nonneg q z
        have hlo : -(1 + 2 * mark q z) ≤
            (if q < p then 1 - 2 * mark q z else -1) := by split <;> linarith
        obtain ⟨h₀,h₁⟩ := h q hq
        refine le_trans ?_ (mul_le_mul_of_nonneg_right hlo h₀)
        rw [neg_mul, neg_le_neg_iff]
        refine (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans ?_
        linarith only [hB]
  · refine expect_le hs fun q hq => ?_
    obtain ⟨h₀,h₁⟩ := h q hq
    refine (mul_le_of_le_one_left h₀ ?_).trans h₁
    have := mark_nonneg q z
    split <;> linarith

/-- If x is clipped upwards to −K, the one-sided loss after multiplying
by m−1 is at most A²/K whenever m is nonnegative and x is at least −A. -/
private theorem clip_cost {x A m : ℝ} (hx : -A ≤ x) (hm : 0 ≤ m) (hK : 0 < K) :
    (m-1) * x ≤ (m-1) * max (-K) x + A^2/K := by
  rcases le_total (-K) x with h|h
  · rw [max_eq_right h]
    exact le_add_of_nonneg_right (by positivity)
  rw [max_eq_left h]
  have ha : K ≤ A := by linarith
  have he : A ≤ A^2 / K := (le_div_iff₀ hK).mpr (by
    rw [sq]
    exact mul_le_mul_of_nonneg_left ha (hK.le.trans ha))
  linarith only [mul_le_mul_of_nonneg_left h hm, hx, he, hK]

/-- The bounded test used in the exposure estimate. -/
def clipped (P H : ℕ) (K : ℝ) (W : Fin (P*H) → ℝ) (A : ℕ → Fin (P*H) → ℝ) : Test P H :=
  fun p v z => max (-K) (coefficient P p z (W v) (fun q => A q v))

variable {W : Fin (P*H) → ℝ} {A : ℕ → Fin (P*H) → ℝ}

theorem clipped_earlier (hs : (primes P).Nonempty) (hW : ∀ v, 0 ≤ W v ∧ W v ≤ B)
    (hA : ∀ p ∈ primes P, ∀ v, |A p v| ≤ 1) (hK : 0 < K) (hBK : 4*B ≤ K) :
    Earlier P H K (clipped P H K W A) := by
  constructor
  · intro p hp v z
    have hh := coefficient_bound (a := fun q => A q v) hs (hW v).1 (hW v).2
      (fun q hq => hA q hq v) hp z
    exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (hh.2.trans hBK)⟩
  · intro p hp r hr v z
    unfold clipped coefficient
    congr 1
    refine expect_congr rfl fun q hq => ?_
    by_cases h : q < p
    · rw [mark_add_dvd (hr q hq h)]
    rw [ite_eq_right h, ite_eq_right h]

theorem point_clipped (hs : (primes P).Nonempty) (hW : ∀ v, 0 ≤ W v ∧ W v ≤ B)
    (hA : ∀ p ∈ primes P, ∀ v, |A p v| ≤ 1) (hK : 0 < K)
    (v : Fin (P*H)) (z : ℕ) (y : ℝ) :
    newError P z (W v) (fun p => A p v) y ≤
      8 * oldError P z (W v) (fun p => A p v) y +
      2 * ((𝔼 p ∈ primes P, (mark p z - 1) * clipped P H K W A p v z) + tail P B K z) := by
  refine (point_le hs z (hW v).1 _ _).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
  rw [← expect_const hs (tail P B K z), ← expect_add_distrib]
  refine expect_le_expect fun p hp => ?_
  have hh := coefficient_bound (a := fun q => A q v) hs (hW v).1 (hW v).2
    (fun q hq => hA q hq v) hp z
  refine (clip_cost hh.1 (mark_nonneg p z) hK).trans_eq ?_
  unfold clipped tail
  ring

end ArrayChowla.Combine
end
end

-- Chowla.Combine.Upper
/-! # Combining the fitted rows into one upper-scale word -/

noncomputable section
open Finset
open scoped BigOperators
noncomputable section
namespace ArrayChowla.Combine
open Law Erase

variable {σ : Type*} {P H : ℕ} {B K t : ℝ} {Y : Obs}
  {W : ℕ → ℝ} {Z : ℕ → ℕ → σ} {A : σ → ℕ → Fin (P*H) → ℝ}

/-- Contents available in a record. The decoder may prescribe arbitrary
bounded outputs on records which do not actually occur. -/
structure Decodes (P H : ℕ) (B : ℝ) (W : ℕ → ℝ) (Z : ℕ → ℕ → σ)
    (A : σ → ℕ → Fin (P*H) → ℝ) : Prop where
  bound : ∀ d, ∀ p ∈ primes P, ∀ v, |A d p v| ≤ 1
  weights : ∃ V : σ → Fin (P*H) → ℝ, (∀ d v, 0 ≤ V d v ∧ V d v ≤ B) ∧
    ∀ X n v, V (Z X n) v = W (n+v.val)

theorem Decodes.weight_le (h : Decodes P H B W Z A) (hP : 0 < P) (hH : 0 < H) (n : ℕ) :
    0 ≤ W n ∧ W n ≤ B := by
  obtain ⟨V,hV,he⟩ := h.weights
  simpa only [he, Nat.add_zero] using hV (Z 0 n) ⟨0, Nat.mul_pos hP hH⟩

theorem Decodes.weight_bdd (h : Decodes P H B W Z A) (hP : 0 < P) (hH : 0 < H) :
    Bdd (fun _ n => W n) :=
  ⟨B, fun _ n => (abs_of_nonneg (h.weight_le hP hH n).1).le.trans (h.weight_le hP hH n).2⟩

def rowLoss (P H : ℕ) (W : ℕ → ℝ) (Z : ℕ → ℕ → σ) (A : σ → ℕ → Fin (P*H) → ℝ)
    (Y : Obs) : Obs := fun X n =>
  𝔼 p ∈ primes P, 𝔼 v : Fin (P*H),
    mark p (n+v.val) * W (n+v.val) * (1 + otherMark P p (n+v.val)) *
      (A (Z X n) p v - Y X (n+v.val))^2

theorem bdd_otherMark (P p : ℕ) : Bdd (fun _ n => otherMark P p n) := by
  apply bdd_expect (primes P) (fun q _ n => if q = p then 0 else mark q n)
  intro q _
  by_cases h : q = p
  · simp only [ite_eq_left h]
    exact bdd_const _
  simp only [ite_eq_right h]
  exact bdd_mark q 0

theorem Decodes.bdd_rowLoss (h : Decodes P H B W Z A) (hP : 0 < P) (hH : 0 < H)
    (hY : Bdd Y) : Bdd (rowLoss P H W Z A Y) := by
  apply bdd_expect (primes P) (fun p X n => 𝔼 v : Fin (P*H),
    mark p (n+v.val) * W (n+v.val) * (1 + otherMark P p (n+v.val)) *
      (A (Z X n) p v - Y X (n+v.val))^2)
  intro p hp
  apply bdd_expect univ (fun (v : Fin (P*H)) X n =>
    mark p (n+v.val) * W (n+v.val) * (1 + otherMark P p (n+v.val)) *
      (A (Z X n) p v - Y X (n+v.val))^2)
  intro v _
  have ha : UnitBound (fun X n => A (Z X n) p v) := fun _ _ => h.bound _ p hp v
  exact (((bdd_mark p v.val).mul ((h.weight_bdd hP hH).comp (· + v.val))).mul
    ((bdd_const 1).add ((bdd_otherMark P p).comp (· + v.val)))).mul
      (ha.bdd.sub (hY.comp (· + v.val))).sq

def combined (P H : ℕ) (A : σ → ℕ → Fin (P*H) → ℝ) (d : σ) (v : Fin (P*H)) : ℝ :=
  -center P (fun p => A d p v)

theorem Decodes.combined_bound (h : Decodes P H B W Z A) (hs : (primes P).Nonempty)
    (d : σ) (v : Fin (P*H)) : |combined P H A d v| ≤ 1 :=
  (abs_neg _).le.trans (center_bound hs fun p hp => h.bound d p hp v)

def combinedLoss (P H : ℕ) (W : ℕ → ℝ) (Z : ℕ → ℕ → σ)
    (A : σ → ℕ → Fin (P*H) → ℝ) (Y : Obs) : Obs := fun X n =>
  𝔼 v : Fin (P*H), markMean P X (n+v.val) * W (n+v.val) *
    (combined P H A (Z X n) v - (-Y X (n+v.val)))^2

theorem Decodes.bdd_combinedLoss (h : Decodes P H B W Z A) (hP : 0 < P) (hH : 0 < H)
    (hs : (primes P).Nonempty) (hY : Bdd Y) : Bdd (combinedLoss P H W Z A Y) := by
  have hn : Bdd (fun X n => -Y X n) := by simpa using (bdd_const (-1)).mul hY
  apply bdd_expect univ (fun (v : Fin (P*H)) X n => markMean P X (n+v.val) * W (n+v.val) *
    (combined P H A (Z X n) v - (-Y X (n+v.val)))^2)
  intro v _
  have hc : UnitBound (fun X n => combined P H A (Z X n) v) :=
    fun _ _ => h.combined_bound hs _ v
  exact (((reads_markMean P).bdd.mul (h.weight_bdd hP hH)).comp (· + v.val)).mul
    (hc.bdd.sub (hn.comp (· + v.val))).sq

def penalty (P D : ℕ) (B K t : ℝ) : ℝ :=
  K * Combine.price (primes P).card D t + tailCost P B K

/-- The cutoff selector can be arbitrary, even a function of all prime residues. -/
theorem Decodes.combined_le [Fintype σ] (h : Decodes P H B W Z A)
    (hP : 0 < P) (hH : 0 < H) (hs : (primes P).Nonempty) (hY : Bdd Y)
    (hK : 0 < K) (hBK : 4*B ≤ K) (ht : 0 < t) (ht' : t ≤ 1/3) (u : Cut) (b : ℕ) :
    I u b (combinedLoss P H W Z A Y) ≤ 8 * I u b (rowLoss P H W Z A Y) +
      2 * b * penalty P (Fintype.card σ) B K t := by
  let : NeZero (P*H) := ⟨(Nat.mul_pos hP hH).ne'⟩
  obtain ⟨V,hV,hW⟩ := h.weights
  let F (d : σ) := clipped P H K (V d) (A d)
  have he (d : σ) : Earlier P H K (F d) := clipped_earlier hs (hV d) (h.bound d) hK hBK
  let S : Obs := fun X n => 𝔼 p ∈ primes P, score P H (F (Z X n)) p n
  let U : Obs := fun _ n => 𝔼 v : Fin (P*H), tail P B K (n+v.val)
  have hS : Bdd S := bdd_scores he hP hH hK Z
  have hU : Bdd U := bdd_expect univ (fun (v : Fin (P*H)) _ n => tail P B K (n+v.val))
    (fun v _ => (bdd_tail P B K).comp (· + v.val))
  have hR := h.bdd_rowLoss hP hH hY
  have hpt (X n : ℕ) : combinedLoss P H W Z A Y X n ≤
      8 * rowLoss P H W Z A Y X n + 2 * (S X n + U X n) := by
    have hav := expect_le_expect (s := univ) (fun (v : Fin (P*H)) _ =>
      point_clipped hs (hV (Z X n)) (h.bound (Z X n)) hK v (n+v.val) (Y X (n+v.val)))
    simp only [newError, oldError, hW, expect_add_distrib, ← mul_expect] at hav
    unfold combinedLoss combined rowLoss S U score F
    simp only [neg_sub_neg, sub_sq_comm (Y X _), markMean, expect_mul]
    rw [expect_comm (primes P) univ, expect_comm (primes P) univ]
    exact hav
  refine (I_mono u b (h.bdd_combinedLoss hP hH hs hY)
    (((bdd_const 8).mul hR).add ((bdd_const 2).mul (hS.add hU))) hpt).trans ?_
  rw [I_add _ _ ((bdd_const 8).mul hR) ((bdd_const 2).mul (hS.add hU)),
    I_const_mul _ _ _ hR, I_const_mul _ _ _ (hS.add hU), I_add _ _ hS hU]
  have h₁ : I u b S ≤ b * (K * Combine.price (primes P).card (Fintype.card σ) t) :=
    I_scores u b he hP hH hs hK Z ht ht'
  have h₂ : I u b U ≤ b * tailCost P B K := by
    unfold U
    rw [I_average_shift u b (bdd_tail P B K) univ univ_nonempty (fun i : Fin (P*H) => i.val)]
    exact I_tail u b B hK hs
  unfold penalty
  linarith only [h₁, h₂]

/-- A common upper prediction, with the sign already reversed for use
on the quotient grid. Its dictionary controls every sliding window. -/
theorem Decodes.upper [Fintype σ] (h : Decodes P H B W Z A)
    (hP : 0 < P) (hH : 0 < H) (hs : (primes P).Nonempty) (hY : Bdd Y)
    (hK : 0 < K) (hBK : 4*B ≤ K) (ht : 0 < t) (ht' : t ≤ 1/3) (u : Cut) (b : ℕ) :
    ∃ (C : Obs) (D : Finset (Fin (P*H) → ℝ)),
      UnitBound C ∧ Slides (P*H) C D ∧ D.card ≤ P*H * (Fintype.card σ)^2 ∧
      I u b (fun X n => markMean P X n * W n * (C X n + Y X n)^2) ≤
        8 * I u b (rowLoss P H W Z A Y) + 2 * b * penalty P (Fintype.card σ) B K t := by
  let : NeZero (P*H) := ⟨(Nat.mul_pos hP hH).ne'⟩
  have hn : Bdd (fun X n => -Y X n) := by simpa using (bdd_const (-1)).mul hY
  obtain ⟨C,D,hC,hD,hsize,herr⟩ := assemble u b
    ((reads_markMean P).bdd.mul (h.weight_bdd hP hH)) hn Z
    (combined P H A) (h.combined_bound hs)
  refine ⟨C,D,hC,hD,hsize,?_⟩
  have hu := h.combined_le hP hH hs hY hK hBK ht ht' u b
  exact (by simpa only [sub_neg_eq_add] using herr.trans hu)

end ArrayChowla.Combine
end
end
