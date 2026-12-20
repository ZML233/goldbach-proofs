import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open Finset
open scoped BigOperators

private def alarmScore (D : ℕ → Finset ℕ → ℕ) (S : Finset ℕ) (f : ℕ → ℕ) :=
  ∑ i ∈ S, D i (S.filter (fun j => f j < f i))

private theorem alarmCongr (D : ℕ → Finset ℕ → ℕ) (S : Finset ℕ) (f g : ℕ → ℕ)
    (h : ∀ j ∈ S, f j = g j) : alarmScore D S f = alarmScore D S g := by
  unfold alarmScore
  apply sum_congr rfl
  intro i hi
  congr 1
  apply filter_congr
  intro j hj
  rw [h i hi, h j hj]

private theorem alarmLast (D : ℕ → Finset ℕ → ℕ) (S : Finset ℕ) (f : ℕ → ℕ)
    (a : ℕ) (ha : a ∈ S) (ht : ∀ i ∈ S.erase a, f i < f a) :
    alarmScore D S f = alarmScore D (S.erase a) f + D a (S.erase a) := by
  have hlast : S.filter (fun j => f j < f a) = S.erase a := by
    ext j
    simp only [mem_filter, mem_erase]
    constructor
    · rintro ⟨hj, hlt⟩
      exact ⟨fun e => by subst j; exact (lt_irrefl _ hlt), hj⟩
    · rintro ⟨hj, hmem⟩
      exact ⟨hmem, ht j (mem_erase.mpr ⟨hj,hmem⟩)⟩
  unfold alarmScore
  rw [← sum_erase_add _ _ ha, hlast]
  congr 1
  apply sum_congr rfl
  intro i hi
  congr 1
  ext j
  simp only [mem_filter, mem_erase]
  constructor
  · rintro ⟨hj, hlt⟩
    exact ⟨⟨fun e => by subst j; exact (not_lt_of_ge (ht i hi).le hlt), hj⟩, hlt⟩
  · exact fun h => ⟨h.1.2,h.2⟩

theorem Conjectures.Goldbach.Hpz30sAlarmOrder : (by
  classical
  exact
    ∀ (J : Finset ℕ) (D : ℕ → Finset ℕ → ℕ) (V : Finset ℕ → ℕ),
      V ∅ = 0 →
      (∀ S ⊆ J, S.Nonempty → V S = S.sup (fun i => V (S.erase i) + D i (S.erase i))) →
      let total := fun f : ℕ → ℕ => ∑ i ∈ J, D i (J.filter (fun j => f j < f i))
      (∃ f : ℕ → ℕ, Set.InjOn f (↑J : Set ℕ) ∧ total f = V J) ∧
        (∀ f : ℕ → ℕ, Set.InjOn f (↑J : Set ℕ) → total f ≤ V J)) := by
  classical
  intro J D V h0 hrec
  suffices main : ∀ S ⊆ J,
      (∃ f : ℕ → ℕ, Set.InjOn f (↑S : Set ℕ) ∧ alarmScore D S f = V S) ∧
      (∀ f : ℕ → ℕ, Set.InjOn f (↑S : Set ℕ) → alarmScore D S f ≤ V S) from main J Subset.rfl
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro hSJ
    rcases S.eq_empty_or_nonempty with rfl | hS
    · simp [alarmScore, h0]
    have hv := hrec S hSJ hS
    constructor
    · obtain ⟨a, ha, he⟩ := S.exists_mem_eq_sup hS (fun i => V (S.erase i) + D i (S.erase i))
      obtain ⟨g, hg, hv'⟩ := (ih (S.erase a) (erase_ssubset ha) ((erase_subset a S).trans hSJ)).1
      let top := (S.erase a).sup g + 1
      let f := fun i => if i = a then top else g i
      have heq (i) (hi : i ∈ S.erase a) : f i = g i := if_neg (mem_erase.mp hi).1
      have ht (i) (hi : i ∈ S.erase a) : f i < f a := by
        rw [heq i hi]; simp only [f, if_pos rfl, top]; exact Nat.lt_succ_of_le (le_sup hi)
      refine ⟨f, ?_, ?_⟩
      · intro i hi j hj eq
        by_cases ei : i = a <;> by_cases ej : j = a
        · exact ei.trans ej.symm
        · subst i; exact False.elim ((ht j (mem_erase.mpr ⟨ej,hj⟩)).ne eq.symm)
        · subst j; exact False.elim ((ht i (mem_erase.mpr ⟨ei,hi⟩)).ne eq)
        · have hi' := mem_erase.mpr ⟨ei,hi⟩; have hj' := mem_erase.mpr ⟨ej,hj⟩
          exact hg hi' hj' ((heq i hi').symm.trans (eq.trans (heq j hj')))
      · rw [alarmLast D S f a ha ht, alarmCongr D (S.erase a) f g heq, hv', hv, he]
    · intro f hf
      obtain ⟨a, ha, hmax⟩ := S.exists_max_image f hS
      have ht (i) (hi : i ∈ S.erase a) : f i < f a :=
        lt_of_le_of_ne (hmax i (mem_erase.mp hi).2)
          (fun eq => (mem_erase.mp hi).1 (hf (mem_erase.mp hi).2 ha eq))
      have sub := erase_subset a S
      have lo := (ih (S.erase a) (erase_ssubset ha) (sub.trans hSJ)).2 f
        (fun _ hx _ hy eq => hf (sub hx) (sub hy) eq)
      rw [alarmLast D S f a ha ht, hv]
      exact (Nat.add_le_add_right lo _).trans
        (le_sup (f := fun i => V (S.erase i) + D i (S.erase i)) ha)
