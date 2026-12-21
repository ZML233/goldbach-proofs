import Conjectures.TwinPrimes.OddtwinHalfOddPeeling
import Conjectures.TwinPrimes.OddtwinHalfTerminalStrip
import Conjectures.TwinPrimes.OddtwinHalfTerminalDiagonal

import Conjectures.TwinPrimes.OddtwinUpperBandElimination.SwitchBind
import Conjectures.TwinPrimes.OddtwinHatSquareTransfer.Linear

namespace UpperSelected

open Hat EightSecondProof Finset
open scoped Classical

noncomputable section

private def weighted (c t : ℝ) : ℝ :=
  (if t = 1/2 then (1:ℝ)/2 else 1) * (t-c)

private def scaled (c t : ℝ) : ℝ := weighted c t / (1+c)

private def upper (c t : ℝ) : ℝ :=
  if 19/40 ≤ t ∧ t ≤ 1/2 then scaled c t else 0

private def leftSum (I : Set ℝ) (c : ℝ) (n : ℕ) (m : Multiset ℕ) : ℝ :=
  ∑ S : Finset ↥(mLabels m),
    if mass n m S ∈ I then weighted c (mass n m S) * (-1:ℝ)^Sᶜ.card else 0

private def rightSum (c : ℝ) (n : ℕ) (m : Multiset ℕ) : ℝ :=
  ∑ S : Finset ↥(mLabels m),
    if 19/40 ≤ mass n m S ∧ mass n m S ≤ 1/2 then
      weighted c (mass n m S) * (-1:ℝ)^S.card else 0

private lemma scaled_bound {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) (ht' : t ≤ 1/2) :
    |scaled c t| ≤ 1 := by
  have hp : 0 < 1 + c := by positivity
  rw [scaled, abs_div, abs_of_pos hp, div_le_iff₀ hp, one_mul, weighted]
  split <;> rw [abs_le] <;> constructor <;> linarith

private lemma restore {c : ℝ} (hc : 0 < c) (t : ℝ) :
    (1+c) * scaled c t = weighted c t := by
  have hp : 0 < 1 + c := by positivity
  unfold scaled
  field_simp

private lemma left_eq (I : Set ℝ) {c : ℝ} (hc : 0 < c) (n : ℕ) :
    leftSum I c n = fun m => (1+c) * raw I (scaled c) n m := by
  funext m
  unfold leftSum raw
  rw [mul_sum]
  refine sum_congr rfl fun S _ => ?_
  rw [mul_ite, mul_zero, ← mul_assoc, restore hc]

private lemma right_eq {c : ℝ} (hc : 0 < c) (n : ℕ) :
    rightSum c n = fun m => (1+c) * sel (upper c) (1/2) n m := by
  funext m
  unfold rightSum sel
  rw [mul_sum]
  refine sum_congr rfl fun S _ => ?_
  by_cases hi : 19/40 ≤ mass n m S ∧ mass n m S ≤ 1/2
  · rw [ite_eq_left hi, ite_eq_left hi.2, upper, ite_eq_left hi,
      mul_left_comm (1+c), restore hc, mul_comm]
  · simp only [upper, hi, ↓reduceIte, mul_zero, ite_self]

private lemma scale_model (a κ : ℝ) (n : ℕ) (f : Multiset ℕ → ℝ) :
    model κ n (fun m => a * f m) = a * model κ n f := by
  unfold model
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

private lemma scale_emp {F : Type} [Field F] [Fintype F] (a κ : ℝ) (n : ℕ)
    (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) :
    emp κ n s h (fun m => a * f m) (fun m => a * g m) = a^2 * emp κ n s h f g := by
  unfold emp
  rw [mul_left_comm (a^2)]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  dsimp only
  split <;> ring

private lemma scale_D {F : Type} [Field F] [Fintype F] (a κ : ℝ) (n : ℕ)
    (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) :
    D κ n s h (fun m => a * f m) (fun m => a * g m) = a^2 * D κ n s h f g := by
  unfold D dir
  rw [scale_emp, scale_emp, scale_model, scale_model]
  ring

private lemma conclusion (F : Type) [Field F] [Fintype F] (h2 : (2 : F) ≠ 0)
    (c : ℝ) (hc : 0 < c) :
    Vanish (F := F) (fun κ n s h =>
      D κ n s h (leftSum (Set.Ico (6/25) (46/125)) c n) (rightSum c n)) := by
  let I := Set.Ico (6/25 : ℝ) (46/125)
  have hI : ∀ t ∈ I, 6/25 ≤ t ∧ t ≤ 9/20 :=
    fun _ ht => ⟨ht.1, ht.2.le.trans (by norm_num)⟩
  have hg : ∀ t ∈ I, |scaled c t| ≤ 1 := by
    intro t ht
    exact scaled_bound hc (le_trans (by norm_num) ht.1) (ht.2.le.trans (by norm_num))
  have hp : ∀ t, |upper c t| ≤ 1 := by
    intro t
    unfold upper
    split
    next ht => exact scaled_bound hc (le_trans (by norm_num) ht.1) ht.2
    next => norm_num
  have hp0 : ∀ t, t < 19/40 → upper c t = 0 := by
    intro t ht
    unfold upper
    exact ite_eq_right fun h => (not_le.mpr ht) h.1
  have hv := UpperSelected.switch F h2 I (scaled c) (upper c) hI hg hp hp0
  simp_rw [left_eq (Set.Ico (6/25) (46/125)) hc, right_eq hc, scale_D]
  exact Hat.van_mul ((1+c)^2) hv

end
end UpperSelected

set_option maxHeartbeats 1000000 in
theorem Conjectures.TwinPrimes.OddtwinUpperBandElimination : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F], (2 : F) ≠ 0 →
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
    ∀ c : ℝ, 0 < c → vanish (fun κ n slope h => D κ n slope h (Zc n c (Set.Icc (19 / 40) (1 / 2))) (Zc n c (Set.Icc (19 / 40) (1 / 2)))) ∧ vanish (fun κ n slope h => D κ n slope h (Zc n c (Set.Ico (6 / 25) (19 / 40))) (Zc n c (Set.Icc (19 / 40) (1 / 2))))) := by
  classical
  intro F _ _ h2 q sing enc good labels wt Z Zc y typ emp vanish model dir D c hc
  refine ⟨Conjectures.TwinPrimes.OddtwinHalfTerminalDiagonal F h2 c hc, ?_⟩
  have step (f g : ℝ → ℕ → Fˣ → Polynomial F → ℝ)
      (hfg : vanish (fun κ n s h => f κ n s h - g κ n s h)) (hg : vanish g) :
      vanish f := by
    intro ε hε
    obtain ⟨u, hu, h₁⟩ := hfg (ε/2) (half_pos hε)
    obtain ⟨v, hv, h₂⟩ := hg (ε/2) (half_pos hε)
    refine ⟨min u v, lt_min hu hv, fun κ hκ hk => ?_⟩
    filter_upwards [h₁ κ hκ (le_min_iff.mp hk).1, h₂ κ hκ (le_min_iff.mp hk).2]
      with n hn hn' s h hh
    calc
      |f κ n s h| = |f κ n s h - g κ n s h + g κ n s h| := by rw [sub_add_cancel]
      _ ≤ |f κ n s h - g κ n s h| + |g κ n s h| := abs_add_le _ _
      _ ≤ ε/2 + ε/2 := add_le_add (hn s h hh) (hn' s h hh)
      _ = ε := add_halves ε
  let A := fun n => Zc n c (Set.Ico (6/25) (46/125))
  let B := fun n => Zc n c (Set.Ico (6/25) (19/40))
  let H := fun n => Zc n c (Set.Icc (19/40) (1/2))
  let V := fun (n : ℕ) (m : Multiset ℕ) =>
    ∑ S : Finset ↥(labels m),
      let t := ∑ x ∈ S, wt n m x
      if 19/40 ≤ t ∧ t ≤ 1/2 then
        (if t = 1/2 then (1:ℝ)/2 else 1) * (t-c) * (-1:ℝ)^S.card else 0
  refine step (fun κ n s h => D κ n s h (B n) (H n))
    (fun κ n s h => D κ n s h (A n) (H n))
    (Conjectures.TwinPrimes.OddtwinHalfTerminalStrip F h2 c hc) ?_
  exact step (fun κ n s h => D κ n s h (A n) (H n))
    (fun κ n s h => D κ n s h (A n) (V n))
    (Conjectures.TwinPrimes.OddtwinHalfOddPeeling F h2 c hc)
    (UpperSelected.conclusion F h2 c hc)
