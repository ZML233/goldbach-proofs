import Conjectures.TwinPrimes.OddtwinSmallBandElimination.ClosedParts
import Conjectures.TwinPrimes.OddtwinSmallBandElimination.ClosedBind
import Conjectures.TwinPrimes.OddtwinHatSquareTransfer.Linear

open scoped Classical Polynomial
open DswCubicOT DswCubicOT.Mark DswCubicOT.RoughDiscrepancy DswCubicOT.Char3ClosureAssembly
open DswCubicOT.Char3ConcreteUnsigned DswCubicOT.Char3UnsignedClosure

namespace SmallBandClosed
open HalfCross SmallBandMid Finset
noncomputable section

private def low (c : ℝ) := SmallBandSelected.raw (Set.Ico 0 (6/25)) (test c)

private lemma low_bound {c : ℝ} (hc : 0 < c) (t : ℝ) (ht : t ∈ Set.Ico (0:ℝ) (6/25)) :
    |test c t| ≤ 1 := by
  unfold test
  rw [abs_div, abs_of_pos (show 0 < c+1 by linarith), div_le_iff₀ (by linarith), one_mul]
  unfold tieWeight
  split <;> rw [abs_le] <;> constructor <;> linarith [ht.1, ht.2]

private lemma low_eq {c : ℝ} (hc : 0 < c) (n : ℕ) (m : Multiset ℕ) :
    band c (Set.Ico 0 (6/25)) n m = (c+1) * low c n m := by
  change band c (Set.Ico 0 (6/25)) n m = (c+1) * ZRawType n (Set.Ico 0 (6/25)) (test c) m
  unfold band Z ZRawType ZRaw
  rw [mul_sum]
  refine sum_congr rfl fun s _ => ?_
  split
  · unfold test
    field_simp
  · rw [mul_zero]

variable {F : Type} [Field F] [Fintype F]

private lemma low_identity {c : ℝ} (hc : 0 < c) (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) :
    let D := roughDiscrepancy F κ n s h
    let L := band c (Set.Ico 0 (6/25)) n
    let H := band c (Set.Icc (6/25) (1/2)) n
    D p1Type L - D L L - D H L =
      (c+1)^2 * (D (initial c n) (low c n) + D (low c n) (finalPart c n)) := by
  intro D L H
  have hp : D p1Type L = D L L + D H L +
      (c+1) * (D (initial c n) L + D (finalPart c n) L) := by
    change roughDiscrepancy F κ n s h p1Type L = _
    rw [roughDiscrepancy_congr_left F (f₂ := fun m =>
        (L m + H m) + (c+1) * (initial c n m + finalPart c n m))
        (fun hn m hm _ => by rw [prime_eq hc hn m hm, split_full] <;> rfl),
      roughDiscrepancy_add_left, roughDiscrepancy_add_left,
      roughDiscrepancy_const_mul_left, roughDiscrepancy_add_left]
  have hL (f : Multiset ℕ → ℝ) : D f L = (c+1) * D f (low c n) := by
    change roughDiscrepancy F κ n s h f L = _
    rw [roughDiscrepancy_congr_right F (g₂ := fun m => (c+1)*low c n m)
      (fun _ m _ _ => low_eq hc n m), roughDiscrepancy_const_mul_right]
  have hs : D (finalPart c n) (low c n) = D (low c n) (finalPart c n) := by
    unfold D roughDiscrepancy
    rw [add_comm]
  rw [hp, hL (initial c n), hL (finalPart c n), hs]
  ring

private lemma low_vanish (hq : 3 ≤ Fintype.card F) {c : ℝ} (hc : 0 < c) :
    VanishesUniformly (F := F) (fun κ n s h =>
      roughDiscrepancy F κ n s h (initial c n) (low c n)) := by
  apply vanishesUniformly_roughDiscrepancy_of_directed F (initial c) (low c)
  refine vanishesUniformly_unsignedMark_of_bounded hq (c := 19/40) (M_φ := 1)
    (C₁ := 0) (C₂ := 1) (by norm_num) (by norm_num) zero_le_one le_rfl zero_le_one
    (SmallBandMid.first c) (first_bound hc) (low c) ?_
  intro n _ m _ _
  rw [zero_add, one_mul]
  exact SmallBandSelected.raw_bound _ (test c) (low_bound hc) n m

private lemma all_vanish (F : Type) [Field F] [Fintype F] (h2 : (2 : F) ≠ 0)
    (hq : 3 ≤ Fintype.card F) {c : ℝ} (hc : 0 < c) :
    Hat.Vanish (F := F) (fun κ n s h => (c+1)^2 * (
      roughDiscrepancy F κ n s h (initial c n) (low c n) +
      roughDiscrepancy F κ n s h (low c n) (finalPart c n))) := by
  have hlo : Hat.Vanish (F := F) (fun κ n s h =>
      roughDiscrepancy F κ n s h (initial c n) (low c n)) :=
    SmallBandClosed.low_vanish hq hc
  have hhi := SmallBandClosed.switch F h2 (Set.Ico 0 (6/25)) (test c) (last c)
    (fun _ ht => ⟨ht.1, by linarith [ht.2]⟩) (low_bound hc) (last_bound hc) (last_zero c)
  simp_rw [hat_D] at hhi
  exact Hat.van_mul ((c+1)^2) (Hat.van_add hlo hhi)

end
end SmallBandClosed

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 8192 in
theorem SmallClosed.complete : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F], (2 : F) ≠ 0 →
    ∀ c : ℝ, 0 < c →
    let q : ℝ := Fintype.card F
    let sing := fun h : Polynomial F => ∏' π : {P : Polynomial F // P.Monic ∧ Irreducible P},
      if π.val ∣ h then (1 - (q ^ π.val.natDegree)⁻¹)⁻¹
      else 1 - ((q ^ π.val.natDegree) - 1)⁻¹ ^ 2
    let enc := fun (n : ℕ) (x : Fin n → F) => Polynomial.X^n + ∑ i : Fin n, Polynomial.C (x i) * Polynomial.X^(i:ℕ)
    let good := fun (n : ℕ) (s : Fˣ) (h : Polynomial F) =>
      h ≠ 0 ∧ h - Polynomial.C (1-(s:F)) * Polynomial.X^n ∈ Polynomial.degreeLT F n
    let labels := fun m : Multiset ℕ => m.toFinset.biUnion fun d => (Finset.range (m.count d)).image fun i => (d,i)
    let wt := fun (n : ℕ) (m : Multiset ℕ) (x : ↥(labels m)) => (x.1.1:ℝ) / n
    let Z := fun (n : ℕ) (I : Set ℝ) (f : ℝ → ℝ) (m : Multiset ℕ) =>
      ∑ S : Finset ↥(labels m),
        let t := (∑ a ∈ S, wt n m a)
        if t ∈ I then (if t = 1/2 then (1:ℝ)/2 else 1) * f t * (-1:ℝ)^Sᶜ.card else 0
    let Zc := fun (n : ℕ) (c : ℝ) (I : Set ℝ) => Z n I (fun t => t-c)
    let y := fun (κ : ℝ) (n : ℕ) => min ⌊κ * n⌋₊ (n-1)
    let typ := fun X : Polynomial F => (UniqueFactorizationMonoid.normalizedFactors X).map Polynomial.natDegree
    let emp := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
      (n:ℝ)^2 / (q^n * sing h) * ∑ x : Fin n → F,
        let X := enc n x
        let Y := Polynomial.C (s:F)*X+h
        if Y.Monic ∧ Y.natDegree=n ∧ Squarefree (X*Y) ∧
            (∀ j ∈ typ X, y κ n < j) ∧ (∀ j ∈ typ Y, y κ n < j)
        then f (typ X) * g (typ Y) else 0
    let vanish := fun H : ℝ → ℕ → Fˣ → Polynomial F → ℝ =>
      ∀ ε : ℝ, 0 < ε → ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
        ∀ᶠ n in Filter.atTop, ∀ s h, good n s h → |H κ n s h| ≤ ε
    let model := fun (κ : ℝ) (n : ℕ) (f : Multiset ℕ → ℝ) =>
      ∑ a ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun a => ∀ j ∈ a.parts, y κ n < j),
        ((n:ℝ) * ∏ j ∈ a.parts.toFinset,
          ((j:ℝ)^(a.parts.count j) * ((a.parts.count j).factorial:ℝ))⁻¹) * f a.parts
    let dir := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
      emp κ n s h f g - model κ n f * model κ n g
    let D := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
      (dir κ n s h f g + dir κ n s h g f)/2
    let L := fun (n : ℕ) => Zc n c (Set.Ico 0 (6/25))
    let H := fun (n : ℕ) => Zc n c (Set.Icc (6/25) (1/2))
    let prime := fun (m : Multiset ℕ) => if m.card = 1 then (1:ℝ) else 0
    vanish (fun κ n s h => D κ n s h prime (L n) - D κ n s h (L n) (L n) - D κ n s h (H n) (L n))) := by
  classical
  intro F _ _ h2 c hc q sing enc good labels wt Z Zc y typ emp vanish model dir D L H prime
  have hq : 3 ≤ Fintype.card F := by
    have h21 : (2 : F) ≠ 1 := by
      intro he
      have h : (1 : F) + 1 = 1 + 0 := by rw [one_add_one_eq_two, add_zero, he]
      exact one_ne_zero (add_left_cancel h)
    have hs : ({(2 : F), 1, 0} : Finset F).card = 3 := by simp [h2, h21]
    rw [← hs]
    exact Finset.card_le_univ _
  have hp : prime = p1Type := funext fun m => (p1Type_eq_ite m).symm
  have hb (n : ℕ) (I : Set ℝ) : Zc n c I = HalfCross.band c I n := by
    funext m
    dsimp only [Zc, Z, HalfCross.band, DswCubicOT.Mark.Z]
    refine Finset.sum_congr rfl fun S _ => ?_
    exact if_congr Iff.rfl rfl rfl
  intro ε hε
  obtain ⟨k, hk, hv⟩ := SmallBandClosed.all_vanish F h2 hq hc ε hε
  refine ⟨k, hk, fun κ hκ hk' => ?_⟩
  filter_upwards [hv κ hκ hk'] with n hn s h hh
  have hd (f g : Multiset ℕ → ℝ) :
      D κ n s h f g = roughDiscrepancy F κ n s h f g := SmallBandMid.hat_D κ n s h f g
  dsimp only [L, H]
  simp only [hp, hb, hd]
  have he := SmallBandClosed.low_identity hc κ n s h
  dsimp only at he
  rw [he]
  exact hn s h hh
