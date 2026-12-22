import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
open Finset
set_option maxHeartbeats 1200000 in

theorem Conjectures.Goldbach.TmUnorderedCompletionFamily : (by
  exact
    ∀ (k m : ℕ), 0 < k →
      let n := 2*k
      let fac := fun a : ℕ => ((List.range a).map Nat.succ).prod
      let fits := ∃ (X : Fin m → Fin n → Bool) (F : (Fin n → Bool) → Option (Fin m)),
        (∀ i, F (X i) = some i) ∧
        (∀ i (v : Fin n → Bool), (∀ j, v j = true → X i j = true) → v ≠ X i → F v = none)
      (fits ↔ m * fac k * fac k ≤ fac n)) := by
  classical
  intro k m hk n fac fits
  have facEq (a : ℕ) : fac a = a.factorial := by
    induction a with
    | zero => rfl
    | succ a ih =>
      unfold fac at *
      rw [List.range_succ,List.map_append,List.prod_append,ih,Nat.factorial_succ]
      simp [Nat.mul_comm]
  have eq := Nat.choose_mul_factorial_mul_factorial (show k ≤ n by omega)
  rw [show n-k=k by omega] at eq
  rw [facEq,facEq,← eq,mul_le_mul_iff_of_pos_right (Nat.factorial_pos k),
    mul_le_mul_iff_of_pos_right (Nat.factorial_pos k)]
  constructor
  · rintro ⟨X,F,h,g⟩
    let A (i : Fin m) := univ.filter (fun j => X i j = true)
    have uniq (i j : Fin m) (a : A i ⊆ A j) : i=j := by
      have e : X i=X j := by
        by_contra ne
        have r := g j (X i) (fun l hl => (mem_filter.mp (a (mem_filter.mpr ⟨mem_univ l,hl⟩))).2) ne
        rw [h] at r
        contradiction
      exact Option.some.inj ((h i).symm.trans ((congrArg F e).trans (h j)))
    have inj : Function.Injective A := fun i j he => uniq i j (by rw [he])
    have ant : IsAntichain (· ⊆ ·) (↑(univ.image A) : Set (Finset (Fin n))) := by
      intro a ha b hb ne hsub
      obtain ⟨i,_,rfl⟩ := mem_image.mp ha
      obtain ⟨j,_,rfl⟩ := mem_image.mp hb
      exact ne (congrArg A (uniq _ _ hsub))
    have hcard := ant.sperner
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin,Fintype.card_fin,
      show n/2=k by omega] at hcard
    exact hcard
  · intro h
    let U := (univ : Finset (Fin n)).powersetCard k
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin m) ≤ Fintype.card ↥U by
        rw [Fintype.card_fin,Fintype.card_coe,card_powersetCard,card_univ,Fintype.card_fin]
        exact h)
    let X (i : Fin m) (j : Fin n) := decide (j ∈ (e i).val)
    have same (i l : Fin m) (a : ∀ j, X i j=true → X l j=true) : i=l := by
      apply e.injective
      apply Subtype.ext
      apply eq_of_subset_of_card_le
      · intro j hj
        exact of_decide_eq_true (a j (decide_eq_true hj))
      · rw [(mem_powersetCard.mp (e l).property).2,(mem_powersetCard.mp (e i).property).2]
    let F (v : Fin n → Bool) := if q : ∃ i, X i=v then some q.choose else none
    refine ⟨X,F,?_,?_⟩
    · intro i
      have q : ∃ j, X j=X i := ⟨i,rfl⟩
      unfold F
      rw [dite_eq_left q,same q.choose i (by rw [q.choose_spec];simp)]
    · intro i v a ne
      unfold F
      apply dite_eq_right
      rintro ⟨j,rfl⟩
      exact ne (congrArg X (same _ _ a))
