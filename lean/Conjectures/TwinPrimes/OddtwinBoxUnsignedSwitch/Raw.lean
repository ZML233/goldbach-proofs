import Conjectures.Goldbach.DswCubic.Char3UnsignedClosure05
import Conjectures.TwinPrimes.OddtwinBoxUnsignedSwitch.Model

namespace BoxUnsigned

open scoped Classical
open Finset Filter
open DswCubicOT.RoughDiscrepancy DswCubicOT.Char3ConcreteUnsigned DswCubicOT.Mark

noncomputable section

def raw (a b : ℝ) (n : ℕ) (m : Multiset ℕ) : ℝ :=
  ∑ S : Finset ↥(mLabels m),
    let t := ∑ x ∈ S, (x.1.1 : ℝ) / n
    if t ∈ Set.Ico a b then (t - 425/1000) * (-1:ℝ)^S.card else 0

def phi (a b t : ℝ) : ℝ := if t ∈ Set.Ico a b then t - 425/1000 else 0

lemma phi_bound {a b : ℝ} (ha : 1/5 ≤ a) (hb : b < 1/2) (t : ℝ) :
    |phi a b t| ≤ 1 := by
  unfold phi
  split
  next ht =>
    rw [abs_le]
    constructor <;> linarith [ht.1, ht.2]
  next => norm_num

lemma raw_eq (a b : ℝ) (n : ℕ) :
    raw a b n = unsignedMarkType n b (phi a b) := by
  funext m
  unfold raw unsignedMarkType
  refine sum_congr rfl fun S _ => ?_
  let t := ∑ x ∈ S, (x.1.1 : ℝ) / n
  change (if t ∈ Set.Ico a b then (t - 425/1000) * (-1:ℝ)^S.card else 0) =
    if t ≤ b then (-1:ℝ)^S.card * phi a b t else 0
  by_cases ht : t ∈ Set.Ico a b
  · rw [ite_eq_left ht, ite_eq_left ht.2.le, phi, ite_eq_left ht, mul_comm]
  · rw [ite_eq_right ht, phi, ite_eq_right ht, mul_zero, ite_self]

private lemma raw_compl (a b : ℝ) {n : ℕ} (hn : 0 < n)
    {m : Multiset ℕ} (hm : m.sum = n) :
    raw a b n m = mark n (Set.Ioc (1-b) (1-a)) (fun t => 1-t-425/1000) m := by
  unfold raw mark
  refine Finset.sum_bij' (fun S _ => Sᶜ) (fun S _ => Sᶜ)
    (fun _ _ => mem_univ _) (fun _ _ => mem_univ _)
    (fun _ _ => compl_compl _) (fun _ _ => compl_compl _) ?_
  intro S _
  have htot : (∑ x ∈ S, (x.1.1 : ℝ) / n) + (∑ x ∈ Sᶜ, (x.1.1 : ℝ) / n) = 1 := by
    rw [sum_add_sum_compl, sum_mLabels_wt hn hm]
  have hmem : (∑ x ∈ S, (x.1.1 : ℝ) / n) ∈ Set.Ico a b ↔
      (∑ x ∈ Sᶜ, (x.1.1 : ℝ) / n) ∈ Set.Ioc (1-b) (1-a) := by
    constructor <;> intro ht <;> constructor <;> linarith [ht.1, ht.2]
  dsimp only
  have heq : 1 - (∑ x ∈ Sᶜ, (x.1.1 : ℝ) / n) = ∑ x ∈ S, (x.1.1 : ℝ) / n := by
    linarith
  by_cases ht : (∑ x ∈ S, (x.1.1 : ℝ) / n) ∈ Set.Ico a b
  · rw [ite_eq_left ht, ite_eq_left (hmem.mp ht), compl_compl, heq]
  · rw [ite_eq_right ht, ite_eq_right (mt hmem.mpr ht)]

lemma model_raw_bound (a b : ℝ) (ha : 1/5 ≤ a) (hb : b < 1/2)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k → ∀ᶠ n : ℕ in atTop,
      |modelMeasure κ n (raw a b n)| * (8 * (2 / κ)^8) ≤ ε := by
  let I := Set.Ioc (1-b) (1-a)
  let f := fun t : ℝ => 1-t-425/1000
  have hI : ∀ t ∈ I, 1/2 ≤ t ∧ t ≤ 4/5 := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  have hf : ∀ t ∈ I, |f t| ≤ 1 := by
    intro t ht
    dsimp only [f]
    rw [abs_le]
    constructor <;> linarith [(hI t ht).1, (hI t ht).2]
  obtain ⟨k, hk, h⟩ := model_bound_wide I f hI hf hε
  refine ⟨k, hk, fun κ hκ hκk => ?_⟩
  filter_upwards [h κ hκ hκk, eventually_ge_atTop 1] with n hmodel hn
  have heq : modelMeasure κ n (raw a b n) = modelMeasure κ n (mark n I f) := by
    unfold modelMeasure
    refine sum_congr rfl fun p _ => ?_
    rw [raw_compl a b hn p.parts_sum]
  rw [heq]
  exact hmodel

end
end BoxUnsigned
