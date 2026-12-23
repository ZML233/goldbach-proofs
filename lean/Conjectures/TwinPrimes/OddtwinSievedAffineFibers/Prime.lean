import Conjectures.TwinPrimes.OddtwinSievedAffineFibers.Marks
import Conjectures.TwinPrimes.OddtwinAffineCountCoordinates
import Conjectures.TwinPrimes.OddtwinHalfIntermediateSwap.Parts
import Conjectures.TwinPrimes.OddtwinHatSquareTransfer.Linear
import Conjectures.TwinPrimes.OddtwinHalfRemainderDiagonal
import Conjectures.TwinPrimes.OddtwinHalfComplementCross
import Conjectures.TwinPrimes.OddtwinHalfIntermediateSwap
import Conjectures.TwinPrimes.OddtwinSmallBandElimination.Closed
import Conjectures.TwinPrimes.OddtwinSmallBandElimination
import Conjectures.TwinPrimes.OddtwinUpperBandElimination
import Conjectures.TwinPrimes.OddtwinLowerBandCompression

section
/- Changlong Du, Zihao Shen and HY Wang, main.tex, lem:small-and-halfband
   and lem:compress-one-third.
   The count comparison uses the prime-pair bridge of OddTwin.Core.RoughDiscrepancy
   via DswCubicOT. The two square expansions follow the argument of
   OddtwinFlatKernelCancellation in goldbach-proofs, using the two elimination
   theorems directly. The Euler factor comparison follows OddtwinHalfComplementCross.Bridge. -/

namespace FruitG1Affine

open scoped Classical
open DswCubicOT.RoughDiscrepancy

noncomputable section

namespace PrimeBand

private def prime (m : Multiset ℕ) : ℝ := if m.card = 1 then 1 else 0

-- Every subset has nonnegative mass, including the empty subset of mass zero.
private lemma split_band (n : ℕ) (c a b : ℝ) (I : Set ℝ)
    (hab : a ≤ b) (hb : b ≤ 1/2)
    (hI : ∀ t : ℝ, 0 ≤ t → (t ∈ I ↔ a ≤ t ∧ t ≤ 1/2)) :
    Zc n c I = fun m => Zc n c (Set.Ico a b) m + Zc n c (Set.Icc b (1/2)) m := by
  funext m
  unfold Zc
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  have ht : 0 ≤ ∑ x ∈ S, partWeight n m x := Finset.sum_nonneg fun x _ => by
    unfold partWeight
    positivity
  dsimp only
  simp only [hI _ ht, Set.mem_Ico, Set.mem_Icc]
  by_cases h : (∑ x ∈ S, partWeight n m x) < b
  · simp only [h, h.le.trans hb, not_le.mpr h, and_true, ite_false, add_zero]
  · have hbt := le_of_not_gt h
    simp only [h, hbt, hab.trans hbt, true_and, and_false, ite_false, zero_add]

variable {F : Type} [Field F] [Fintype F]

def count (n : ℕ) (s : Fˣ) (h : Polynomial F) : ℕ :=
  ((Finset.univ : Finset (Fin n → F)).filter fun x =>
    Irreducible (Hat.enc n x) ∧ Irreducible (Polynomial.C (s:F) * Hat.enc n x + h)).card

private lemma count_eq (h2 : (2 : F) ≠ 0) (n : ℕ) (s : Fˣ) (h : Polynomial F)
    (hh : Hat.good n s h) : count n s h = DswCubicOT.pairCount F n s h := by
  let Q := fun X : Polynomial F => X.Monic ∧ X.natDegree = n ∧ Irreducible X
  have he : Q = fun X => X ∈ DswCubicOT.P F n := by
    funext X
    exact propext and_assoc.symm
  have hc : count n s h =
      Nat.card {X : Polynomial F // Q X ∧ Q (DswCubicOT.affine F s h X)} :=
    Conjectures.TwinPrimes.OddtwinAffineCountCoordinates F h2 n s h hh
  rw [he] at hc
  exact hc

private lemma sing_eq (h : Polynomial F) : Hat.sing h = DswCubicOT.singularSeries F h := by
  unfold Hat.sing DswCubicOT.singularSeries
  refine tprod_congr fun π => ?_
  dsimp only [DswCubicOT.singularLocalFactor, DswCubicOT.polyNorm]
  rw [ite_eq_right π.property.1.ne_zero, Nat.cast_pow]

private lemma square_add (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F)
    (x u v : Multiset ℕ → ℝ) (hx : x = fun m => u m + v m) :
    Hat.D κ n s h x x =
      Hat.D κ n s h u u + 2 * Hat.D κ n s h u v + Hat.D κ n s h v v := by
  have sym (f g : Multiset ℕ → ℝ) : Hat.D κ n s h f g = Hat.D κ n s h g f := by
    unfold Hat.D
    rw [add_comm]
  rw [hx, Compress.grid_add, sym _ u, sym _ v, Compress.grid_add, Compress.grid_add, sym v u]
  ring

/- SPDX-License-Identifier: Apache-2.0
   Adapted from OddtwinPrimeToHalfBand in CGandGameEngineLearner/goldbach-proofs.
   Use the closed swap in the same dependency tree as the small-band estimate. -/
set_option maxHeartbeats 1000000 in
private lemma prime_to_half (hF : (2 : F) ≠ 0) (c : ℝ) (hc : 0 < c) :
    Hat.Vanish (F := F) (fun κ n s h => Hat.D κ n s h prime prime -
      Hat.D κ n s h (Zc n c (Set.Iic (1/2))) (Zc n c (Set.Iic (1/2)))) := by
  have combine (a b z u v ε : ℝ)
      (r : |a - 2*b + z| ≤ ε/7) (s : |b - z - u| ≤ ε/7)
      (t : |u - v| ≤ ε/7) (w : |v| ≤ ε/7) : |a-z| ≤ ε := by
    rw [abs_le] at r s t w ⊢
    constructor <;> linarith only [r.1, r.2, s.1, s.2, t.1, t.2, w.1, w.2]
  intro ε hε
  have hδ : 0 < ε/7 := by positivity
  obtain ⟨kr, hkr, br⟩ := Conjectures.TwinPrimes.OddtwinHalfRemainderDiagonal F hF c hc (ε/7) hδ
  obtain ⟨ks, hks, bs⟩ := Conjectures.TwinPrimes.OddtwinHalfComplementCross F hF c hc (ε/7) hδ
  obtain ⟨kt, hkt, bt⟩ := Conjectures.TwinPrimes.OddtwinHalfIntermediateSwap F hF c hc (ε/7) hδ
  obtain ⟨kw, hkw, bw⟩ := SmallClosed.complete F hF c hc (ε/7) hδ
  refine ⟨min (min kr ks) (min kt kw), lt_min (lt_min hkr hks) (lt_min hkt hkw), ?_⟩
  intro κ hk h
  obtain ⟨hrs, htw⟩ := le_min_iff.mp h
  obtain ⟨hr, hs⟩ := le_min_iff.mp hrs
  obtain ⟨ht, hw⟩ := le_min_iff.mp htw
  filter_upwards [br κ hk hr, bs κ hk hs, bt κ hk ht, bw κ hk hw] with n r s t w
  intro slope shift hadm
  exact combine _ _ _ _ _ ε (r slope shift hadm) (s slope shift hadm)
    (t slope shift hadm) (w slope shift hadm)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private lemma prime_square_to_mid (h2 : (2 : F) ≠ 0) (c : ℝ) (hc : 0 < c) :
    Hat.Vanish (F := F) (fun κ n s h =>
      Hat.D κ n s h prime prime - Hat.D κ n s h (Zc n c mid) (Zc n c mid)) := by
  let A : Set ℝ := Set.Iic (1/2)
  let L : Set ℝ := Set.Ico 0 (6/25)
  let K : Set ℝ := Set.Icc (6/25) (1/2)
  let I : Set ℝ := Set.Ico (6/25) (19/40)
  let B : Set ℝ := Set.Icc (19/40) (1/2)
  let pair := fun (U V : Set ℝ) (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) =>
    Hat.D κ n s h (Zc n c U) (Zc n c V)
  have hp : Hat.Vanish (fun κ n s h => Hat.D κ n s h prime prime - pair A A κ n s h) :=
    prime_to_half h2 c hc
  have hl : Hat.Vanish (pair L L) ∧ Hat.Vanish (pair K L) :=
    Conjectures.TwinPrimes.OddtwinSmallBandElimination F h2 c hc
  have hu : Hat.Vanish (pair B B) ∧ Hat.Vanish (pair I B) :=
    Conjectures.TwinPrimes.OddtwinUpperBandElimination F h2 c hc
  have hm : Hat.Vanish (fun κ n s h => pair I I κ n s h - pair mid mid κ n s h) :=
    Conjectures.TwinPrimes.OddtwinLowerBandCompression F h2 c hc
  have hv := Hat.van_add hp (Hat.van_add
    (Hat.van_add hl.1 (Hat.van_mul 2 hl.2))
    (Hat.van_add (Hat.van_add hu.1 (Hat.van_mul 2 hu.2)) hm))
  intro ε hε
  obtain ⟨k, hk, H⟩ := hv ε hε
  refine ⟨k, hk, fun κ hκ hκk => ?_⟩
  filter_upwards [H κ hκ hκk] with n hn s h hh
  have hA : Zc n c A = fun m => Zc n c K m + Zc n c L m := by
    rw [split_band n c 0 (6/25) A (by norm_num) (by norm_num)
      (fun t ht => by simp only [A, Set.mem_Iic, ht, true_and])]
    funext m
    exact add_comm _ _
  have hK : Zc n c K = fun m => Zc n c I m + Zc n c B m :=
    split_band n c (6/25) (19/40) K (by norm_num) (by norm_num) (fun _ _ => Iff.rfl)
  have bound := hn s h hh
  dsimp only [pair] at bound
  rw [square_add κ n s h _ _ _ hA, square_add κ n s h _ _ _ hK] at bound
  convert bound using 2
  ring

private lemma combine {r x y ε : ℝ} (hr : r ≤ |x| + ε/2) (hxy : |x-y| ≤ ε/2) :
    r ≤ ε + |y| := by
  have htri := abs_add_le (x-y) y
  rw [sub_add_cancel] at htri
  linarith only [hr, hxy, htri]

end PrimeBand

open PrimeBand

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem prime_to_mid :
    ∀ (F : Type) [Field F] [Fintype F], Odd (Fintype.card F) →
    ∀ ε : ℝ, 0 < ε → ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
      ∀ᶠ n in Filter.atTop, ∀ (s : Fˣ) (h : Polynomial F), Hat.good n s h →
        |(n:ℝ)^2 * (count n s h : ℝ) / ((Fintype.card F : ℝ)^n * Hat.sing h) - 1| ≤
          ε + |Hat.D κ n s h (Zc n (1/3) mid) (Zc n (1/3) mid)| := by
  intro F _ _ hodd ε hε
  have h2 : (2 : F) ≠ 0 := by
    apply Ring.two_ne_zero
    intro he
    have hd := (FiniteField.even_card_iff_char_two (F := F)).mp he
    have ho := Nat.odd_iff.mp hodd
    omega
  have hq : 2 < Fintype.card F := by
    have hcard : 1 < Fintype.card F := Fintype.one_lt_card
    have ho := Nat.odd_iff.mp hodd
    omega
  obtain ⟨k, hk, H⟩ := prime_square_to_mid h2 (1/3) (by norm_num) (ε/2) (half_pos hε)
  refine ⟨k, hk, fun κ hκ hκk => ?_⟩
  filter_upwards [H κ hκ hκk, roughD_prime_pair_bridge F hq κ hκ (ε/2) (half_pos hε)]
    with n hn hbridge s h hh
  rw [count_eq h2 n s h hh, sing_eq]
  have hb := hbridge s h hh
  have hp : p1Type = prime := funext p1Type_eq_ite
  rw [← HalfIntermediate.hat_D, hp] at hb
  exact combine hb (hn s h hh)

end
end FruitG1Affine
end
