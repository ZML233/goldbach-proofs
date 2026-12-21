import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
open Finset
namespace D83
variable {q : ℕ}
def f (u : ℕ) (j : Fin q) := u/q + if j.val < u % q then 1 else 0
theorem tot (hq : 0 < q) (u : ℕ) : ∑ j : Fin q, f u j = u := by
  have he : (univ.filter fun j : Fin q => j.val < u % q) = Iio (⟨u % q,Nat.mod_lt u hq⟩ : Fin q) := by
    ext j
    simp [Fin.lt_def]
  simp only [f,sum_add_distrib,← card_filter,he,Fin.card_Iio,sum_const,card_univ,
    Fintype.card_fin]
  exact Nat.div_add_mod u q
theorem diff (hq : 0 < q) (a b : ℕ) (h : a ≤ b) (hb : b ≤ a+q) (j : Fin q) :
    f a j ≤ f b j ∧ f b j ≤ f a j + 1 := by
  have h1 := Nat.div_le_div_right (c:=q) h
  have h2 := Nat.div_le_div_right (c:=q) hb
  rw [Nat.add_div_right _ hq] at h2
  have xa := Nat.div_add_mod a q
  have xb := Nat.div_add_mod b q
  unfold f
  rcases Nat.eq_or_lt_of_le h1 with e|e
  · rw [e] at xa
    split_ifs <;> omega
  · have eq : b/q = a/q+1 := by omega
    rw [eq, Nat.mul_add, Nat.mul_one] at xb
    split_ifs <;> omega
end D83
open D83

theorem Conjectures.Goldbach.Hpz83vSplit : (by
  classical
  exact
    ∀ (n q k : ℕ) (x : ℕ → ℕ), 0 < q →
    let U := Finset.range n
    let arc := fun S : Finset ℕ => ∃ a b : ℕ, a ≤ b ∧ b ≤ n ∧
      (S = Finset.Ico a b ∨ S = U \ Finset.Ico a b)
    (∀ i ∈ U, x i ≤ q) → (∑ i ∈ U, x i) = q*k →
    ∃ D : Fin q → Finset ℕ,
      (∀ j, D j ⊆ U ∧ (D j).card = k) ∧
      (∀ i ∈ U, (Finset.univ.filter fun j => i ∈ D j).card = x i) ∧
      ∀ S, arc S → ∀ j l : Fin q, (S ∩ D j).card ≤ (S ∩ D l).card + 1) := by
  classical
  intro n q k x hq U arc hx ht
  let P := fun a => ∑ i ∈ range a, x i
  let D := fun j : Fin q => U.filter fun i => f (P i) j < f (P (i+1)) j
  have step (i : ℕ) (hi : i < n) (j : Fin q) :
      f (P (i+1)) j = f (P i) j + if i ∈ D j then 1 else 0 := by
    have eq : P (i+1) = P i + x i := sum_range_succ _ _
    have b := hx i (mem_range.mpr hi)
    obtain ⟨l,r⟩ := diff hq (P i) (P (i+1)) (by omega) (by omega) j
    simp only [D,U,mem_filter,mem_range,hi,true_and]
    split <;> omega
  have pref (a : ℕ) (ha : a ≤ n) (j : Fin q) :
      ((range a) ∩ D j).card = f (P a) j := by
    induction a with
    | zero => simp [P,f]
    | succ i ih =>
      rw [step i ha j, ← ih (by omega)]
      rw [← filter_mem_eq_inter,← filter_mem_eq_inter,card_filter,card_filter,sum_range_succ]
  have len (j : Fin q) : (D j).card = k := by
    have z := pref n le_rfl j
    rw [inter_eq_right.mpr (filter_subset _ _ : D j ⊆ range n),show P n = q*k from ht] at z
    exact z.trans (by simp [f,Nat.mul_div_cancel_left _ hq])
  refine ⟨D,fun j => ⟨filter_subset _ _,len j⟩,?_,?_⟩
  · intro i hi
    have eq := sum_congr (s₁:=univ) rfl (fun j _ => step i (mem_range.mp hi) j)
    rw [sum_add_distrib,tot hq,tot hq,← card_filter,show P (i+1) = P i + x i from sum_range_succ _ _] at eq
    omega
  · rintro S ⟨a,b,ha,hb,hS⟩ j l
    have count (i : Fin q) : (Ico a b ∩ D i).card + f (P a) i = f (P b) i := by
      rw [← pref b hb i,← pref a (ha.trans hb) i]
      have ss : range a ∩ D i ⊆ range b ∩ D i := inter_subset_inter (range_mono ha) (Subset.refl _)
      have ee : Ico a b ∩ D i = (range b ∩ D i) \ (range a ∩ D i) := by
        ext t
        simp only [mem_inter,mem_sdiff,mem_range,mem_Ico]
        grind
      rw [ee,card_sdiff_add_card_eq_card ss]
    have comp (i : Fin q) : ((U \ Ico a b) ∩ D i).card + (Ico a b ∩ D i).card = k := by
      have sub : D i ⊆ U := filter_subset _ _
      have ee : (U \ Ico a b) ∩ D i = D i \ (Ico a b ∩ D i) := by
        ext t
        simp only [mem_inter,mem_sdiff]
        grind
      rw [ee,card_sdiff_add_card_eq_card inter_subset_right,len]
    have h := count j
    have g := count l
    have h' := comp j
    have g' := comp l
    unfold f at h g
    rcases hS with rfl|rfl <;> split_ifs at h g <;> omega
