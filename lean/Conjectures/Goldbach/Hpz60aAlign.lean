import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Int

open Finset
open scoped BigOperators

section
variable {α β : Type*} [Fintype α] [DecidableEq β]

private def fib (X : α → β) (s : β) : Finset α := univ.filter (fun i => X i = s)
private def agree (X Y : α → β) : Finset α := univ.filter (fun i => X i = Y i)
private def bad (X Y : α → β) : Finset α := univ.filter (fun i => X i ≠ Y i)
private def cap (K : Finset β) (X Y : α → β) : ℕ :=
  ∑ s ∈ K, min (fib X s).card (fib Y s).card
private def imbalance (K : Finset β) (X Y : α → β) : ℤ :=
  ∑ s ∈ K, |((fib X s).card:ℤ) - ((fib Y s).card:ℤ)|

private theorem fibPerm (p : Equiv.Perm α) (Y : α → β) (s : β) :
    (fib (Y ∘ p) s).card = (fib Y s).card := by
  exact card_equiv p (fun i => by simp [fib])

private theorem totalFib (K : Finset β) (X : α → β) (hX : ∀ i, X i ∈ K) :
    (∑ s ∈ K, (fib X s).card) = Fintype.card α := by
  have h := card_eq_sum_card_fiberwise (s := (univ : Finset α)) (t := K) (f := X)
    (fun i _ => hX i)
  simpa only [fib,card_univ] using h.symm

private theorem totalAgree (K : Finset β) (X Y : α → β) (hX : ∀ i, X i ∈ K) [DecidableEq α] :
    (agree X Y).card = ∑ s ∈ K, (fib X s ∩ fib Y s).card := by
  have h := card_eq_sum_card_fiberwise (s := agree X Y) (t := K) (f := X) (fun i _ => hX i)
  have he (s : β) : (agree X Y).filter (fun i => X i = s) = fib X s ∩ fib Y s := by
    ext i
    simp only [agree,fib,mem_filter,mem_univ,true_and,mem_inter]
    constructor
    · intro hi
      exact ⟨hi.2,hi.1.symm.trans hi.2⟩
    · intro hi
      exact ⟨hi.1.trans hi.2.symm,hi.1⟩
  simpa only [he] using h

private theorem matchAndBad (X Y : α → β) : (agree X Y).card + (bad X Y).card = Fintype.card α := by
  simpa only [agree,bad,card_univ] using
    (card_filter_add_card_filter_not (s := (univ : Finset α)) (fun i => X i = Y i))

private theorem balanceIdentity (K : Finset β) (X Y : α → β) (hX : ∀ i, X i ∈ K)
    (hY : ∀ i, Y i ∈ K) : imbalance K X Y + 2*(cap K X Y : ℤ) = 2*(Fintype.card α : ℤ) := by
  have hlocal (s : β) :
      |((fib X s).card:ℤ)-((fib Y s).card:ℤ)| +
        2*((min (fib X s).card (fib Y s).card : ℕ):ℤ) =
        ((fib X s).card:ℤ)+((fib Y s).card:ℤ) := by
    rcases le_total (fib X s).card (fib Y s).card with h | h
    · rw [min_eq_left h,abs_of_nonpos (by omega)]
      omega
    · rw [min_eq_right h,abs_of_nonneg (by omega)]
      omega
  have h := sum_congr (s₁ := K) rfl (fun s _ => hlocal s)
  simp only [sum_add_distrib, ← mul_sum, ← Nat.cast_sum] at h
  change imbalance K X Y + 2*(cap K X Y:ℤ) =
    ((∑ s ∈ K, (fib X s).card : ℕ):ℤ) + ((∑ s ∈ K, (fib Y s).card : ℕ):ℤ) at h
  rw [totalFib K X hX,totalFib K Y hY] at h
  omega

private theorem scoreBound (K : Finset β) (X Y : α → β) (hX : ∀ i, X i ∈ K) [DecidableEq α] :
    (agree X Y).card ≤ cap K X Y := by
  rw [totalAgree K X Y hX]
  exact sum_le_sum fun s _ => le_min (card_le_card inter_subset_left) (card_le_card inter_subset_right)

end

section
variable {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]

private theorem fiberSaturated (X Y : α → β) (p : Equiv.Perm α)
    (hm : ∀ q : Equiv.Perm α, (agree X (Y ∘ q)).card ≤ (agree X (Y ∘ p)).card)
    (s : β) :
    (fib X s ∩ fib (Y ∘ p) s).card = min (fib X s).card (fib (Y ∘ p) s).card := by
  let L := fib X s
  let R := fib (Y ∘ p) s
  let J := L ∩ R
  change J.card = min L.card R.card
  have hle : J.card ≤ min L.card R.card :=
    le_min (card_le_card inter_subset_left) (card_le_card inter_subset_right)
  by_contra hn
  have hlt := lt_of_le_of_ne hle hn
  obtain ⟨i,hi⟩ := sdiff_nonempty_of_card_lt_card (hlt.trans_le (min_le_left _ _))
  obtain ⟨j,hj⟩ := sdiff_nonempty_of_card_lt_card (hlt.trans_le (min_le_right _ _))
  have hix : X i = s := (mem_filter.mp (mem_sdiff.mp hi).1).2
  have hiy : Y (p i) ≠ s := by
    intro h
    exact (mem_sdiff.mp hi).2 (mem_inter.mpr ⟨(mem_sdiff.mp hi).1,mem_filter.mpr ⟨mem_univ _,h⟩⟩)
  have hjx : X j ≠ s := by
    intro h
    exact (mem_sdiff.mp hj).2 (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h⟩,(mem_sdiff.mp hj).1⟩)
  have hjy : Y (p j) = s := (mem_filter.mp (mem_sdiff.mp hj).1).2
  let q := (Equiv.swap i j).trans p
  have hiOld : i ∉ agree X (Y ∘ p) := by
    intro h
    exact hiy ((mem_filter.mp h).2.symm.trans hix)
  have hjOld : j ∉ agree X (Y ∘ p) := by
    intro h
    exact hjx ((mem_filter.mp h).2.trans hjy)
  have hsubset : agree X (Y ∘ p) ⊆ agree X (Y ∘ q) := by
    intro x hx
    have hxi : x ≠ i := fun h => hiOld (h ▸ hx)
    have hxj : x ≠ j := fun h => hjOld (h ▸ hx)
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    change X x = Y (p (Equiv.swap i j x))
    rw [Equiv.swap_apply_of_ne_of_ne hxi hxj]
    exact (mem_filter.mp hx).2
  have hiNew : i ∈ agree X (Y ∘ q) := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    change X i = Y (p (Equiv.swap i j i))
    rw [Equiv.swap_apply_left,hix,hjy]
  have hproper : agree X (Y ∘ p) ⊂ agree X (Y ∘ q) :=
    (ssubset_iff_of_subset hsubset).mpr ⟨i,hiNew,hiOld⟩
  exact (not_le_of_gt (card_lt_card hproper)) (hm q)

private theorem maxPermutation (X Y : α → β) :
    ∃ p : Equiv.Perm α, ∀ q : Equiv.Perm α,
      (agree X (Y ∘ q)).card ≤ (agree X (Y ∘ p)).card := by
  classical
  obtain ⟨p,_,h⟩ := exists_max_image (univ : Finset (Equiv.Perm α))
    (fun p => (agree X (Y ∘ p)).card) ⟨Equiv.refl α,mem_univ _⟩
  exact ⟨p,fun q => h q (mem_univ q)⟩

private theorem alignment (K : Finset β) (X Y : α → β) (hX : ∀ i, X i ∈ K) (hY : ∀ i, Y i ∈ K) :
    (∀ p : Equiv.Perm α, imbalance K X Y ≤ 2*((bad X (Y ∘ p)).card:ℤ)) ∧
      ∃ p : Equiv.Perm α, imbalance K X Y = 2*((bad X (Y ∘ p)).card:ℤ) := by
  have hperm (p : Equiv.Perm α) : imbalance K X (Y ∘ p) = imbalance K X Y := by
    unfold imbalance
    exact sum_congr rfl (fun _ _ => by rw [fibPerm])
  have hrel (p : Equiv.Perm α) :
      imbalance K X Y + 2*(cap K X (Y ∘ p):ℤ) = 2*(Fintype.card α:ℤ) := by
    rw [← hperm p]
    exact balanceIdentity K X (Y ∘ p) hX (fun i => hY (p i))
  constructor
  · intro p
    have ha := scoreBound K X (Y ∘ p) hX
    have hs := matchAndBad X (Y ∘ p)
    have hb := hrel p
    omega
  · obtain ⟨p,hp⟩ := maxPermutation X Y
    refine ⟨p,?_⟩
    have heq : (agree X (Y ∘ p)).card = cap K X (Y ∘ p) := by
      rw [totalAgree K X (Y ∘ p) hX]
      exact sum_congr rfl fun s _ => fiberSaturated X Y p hp s
    have hs := matchAndBad X (Y ∘ p)
    have hb := hrel p
    omega

end


theorem Conjectures.Goldbach.Hpz60aAlign : (by
  classical
  exact
    ∀ (n : ℕ) (D : Finset ℕ) (X Y : Fin n → Finset ℕ),
      (∀ i, X i ⊆ D ∧ Y i ⊆ D) →
      let H := fun (Z : Fin n → Finset ℕ) (S : Finset ℕ) =>
        ((Finset.univ.filter (fun i => Z i = S)).card : ℤ)
      let L := ∑ S ∈ D.powerset, |H X S - H Y S|
      let E := fun p : Equiv.Perm (Fin n) =>
        ((Finset.univ.filter (fun i => X i ≠ Y (p i))).card : ℤ)
      (∀ p, L ≤ 2 * E p) ∧ ∃ p, L = 2 * E p) := by
  intro n D X Y h
  exact alignment D.powerset X Y (fun i => mem_powerset.mpr (h i).1) (fun i => mem_powerset.mpr (h i).2)
