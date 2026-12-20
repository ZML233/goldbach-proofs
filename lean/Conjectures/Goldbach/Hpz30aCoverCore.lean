import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Cast.Basic

open scoped BigOperators

theorem Conjectures.Goldbach.Hpz30aCoverCore : (by
  classical
  exact
    ∀ (X K Y : Finset ℕ) (E : Finset (ℕ × ℕ)), K ⊆ X →
      (∀ q ∈ X \ K, ∃ p ∈ K, ∀ y ∈ Y, (p,y) ∈ E → (q,y) ∈ E) →
      let C := fun A : Finset ℕ =>
        ∑ S ∈ A.powerset.filter (fun S => ∀ y ∈ Y, ∃ x ∈ S, (x,y) ∈ E),
          (-1 : ℤ)^S.card
      C X = C K) := by
  classical
  intro X K Y E hK hdom C
  let P := fun S : Finset ℕ => ∀ y ∈ Y, ∃ x ∈ S, (x,y) ∈ E
  let f := fun S : Finset ℕ => if P S then (-1 : ℤ)^S.card else 0
  let W := fun A : Finset ℕ => ∑ S ∈ A.powerset, f S
  have step (A : Finset ℕ) (q p : ℕ) (hq : q ∉ A) (hp : p ∈ A)
      (he : ∀ y ∈ Y, (p,y) ∈ E → (q,y) ∈ E) :
      W (insert q A) = W A := by
    have hqp : p ≠ q := fun h => hq (h ▸ hp)
    change (∑ S ∈ (insert q A).powerset, f S) = ∑ S ∈ A.powerset, f S
    rw [Finset.sum_powerset_insert hq]
    suffices hz : (∑ S ∈ A.powerset, f (insert q S)) = 0 by rw [hz, add_zero]
    let B := A.erase p
    have hpB : p ∉ B := Finset.notMem_erase _ _
    have hAB : insert p B = A := Finset.insert_erase hp
    rw [← hAB, Finset.sum_powerset_insert hpB, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro S hS
    have hps : p ∉ S := fun h => hpB (Finset.mem_powerset.mp hS h)
    have hpsq : p ∉ insert q S := by simp [hqp, hps]
    have hcov : P (insert p (insert q S)) ↔ P (insert q S) := by
      constructor
      · intro h y hy
        obtain ⟨x, hx, hxy⟩ := h y hy
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact ⟨q, Finset.mem_insert_self _ _, he y hy hxy⟩
        · exact ⟨x, hx, hxy⟩
      · intro h y hy
        obtain ⟨x, hx, hxy⟩ := h y hy
        exact ⟨x, Finset.mem_insert_of_mem hx, hxy⟩
    rw [Finset.insert_comm q p S]
    by_cases h : P (insert q S)
    · simp [f, h, hcov.mpr h, Finset.card_insert_of_notMem hpsq, pow_succ]
    · have hn : ¬ P (insert p (insert q S)) := fun h' => h (hcov.mp h')
      simp [f, h, hn]
  have induction_step (T : Finset ℕ) :
      Disjoint T K → (∀ q ∈ T, ∃ p ∈ K, ∀ y ∈ Y, (p,y) ∈ E → (q,y) ∈ E) →
      W (T ∪ K) = W K := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert q U hq ih =>
      intro hd hedge
      obtain ⟨p,hp,he⟩ := hedge q (Finset.mem_insert_self _ _)
      have hqK : q ∉ K := fun h => Finset.disjoint_left.mp hd (Finset.mem_insert_self _ _) h
      have huK : Disjoint U K := Finset.disjoint_left.mpr fun _ hU hK' =>
        Finset.disjoint_left.mp hd (Finset.mem_insert_of_mem hU) hK'
      have hn : q ∉ U ∪ K := by simp [hq, hqK]
      rw [Finset.insert_union, step (U ∪ K) q p hn (Finset.mem_union_right U hp) he]
      exact ih huK (fun z hz => hedge z (Finset.mem_insert_of_mem hz))
  have hd : Disjoint (X \ K) K := Finset.disjoint_left.mpr fun _ hx => (Finset.mem_sdiff.mp hx).2
  have hX := induction_step (X \ K) hd hdom
  rw [Finset.sdiff_union_of_subset hK] at hX
  have hCW (A : Finset ℕ) : C A = W A := by
    dsimp only [C, W]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro S _
    by_cases h : ∀ y ∈ Y, ∃ x ∈ S, (x,y) ∈ E <;> simp [f, P, h]
  exact (hCW X).trans (hX.trans (hCW K).symm)