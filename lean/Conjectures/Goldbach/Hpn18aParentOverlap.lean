import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

open scoped BigOperators

theorem Conjectures.Goldbach.Hpn18aParentOverlap : (by
  classical
  exact
    ∀ (A B X : Finset ℕ) (p h : ℕ → ℕ) (w : ℕ → ℤ),
    (∀ a ∈ A, p a = a ∨ (p a ∈ A ∧ h (p a) < h a)) →
    let E := fun a : ℕ => B.image (fun b => a+b)
    let F := fun a : ℕ => if p a = a then E a else E a \ E (p a)
    let I := fun a x : ℕ => if x ∈ E a then (1 : ℤ) else 0
    let J := fun a x : ℕ => if p a = a then (0 : ℤ) else I (p a) x
    (A.biUnion F = A.biUnion E) ∧
      ∀ a ∈ A, ∀ c ∈ A,
        (∑ x ∈ X ∩ (F a ∩ F c), w x) =
        ∑ b ∈ B.filter (fun b => a+b ∈ X),
          let x := a+b
          w x * (1 - J a x) * I c x * (1 - J c x)) := by
  classical
  intro A B X p h w hp
  dsimp only
  let E : ℕ → Finset ℕ := fun a => B.image (fun b => a + b)
  let F : ℕ → Finset ℕ := fun a => if p a = a then E a else E a \ E (p a)
  let I : ℕ → ℕ → ℤ := fun a x => if x ∈ E a then 1 else 0
  let J : ℕ → ℕ → ℤ := fun a x => if p a = a then 0 else I (p a) x
  change (A.biUnion F = A.biUnion E) ∧
    ∀ a ∈ A, ∀ c ∈ A,
      (∑ x ∈ X ∩ (F a ∩ F c), w x) =
      ∑ b ∈ B.filter (fun b => a + b ∈ X),
        w (a + b) * (1 - J a (a + b)) * I c (a + b) * (1 - J c (a + b))
  have hFsub : ∀ a, F a ⊆ E a := by
    intro a
    dsimp only [F]
    split_ifs
    · exact subset_rfl
    · exact Finset.sdiff_subset
  have hEsub : ∀ a ∈ A, E a ⊆ A.biUnion F := by
    intro a ha
    let P : ℕ → Prop := fun n => ∀ a ∈ A, h a = n → E a ⊆ A.biUnion F
    have hP : ∀ n, P n := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro a ha hha
        by_cases hfix : p a = a
        · intro x hx
          have hFa : x ∈ F a := by
            dsimp only [F]
            rw [if_pos hfix]
            exact hx
          exact Finset.mem_biUnion.2 ⟨a, ha, hFa⟩
        · have hpinfo := hp a ha
          have hpA : p a ∈ A := by
            rcases hpinfo with hpa | ⟨hpA, hlt⟩
            · exact absurd hpa hfix
            · exact hpA
          have hlt : h (p a) < h a := by
            rcases hpinfo with hpa | ⟨_, hlt⟩
            · exact absurd hpa hfix
            · exact hlt
          intro x hx
          by_cases hxpa : x ∈ E (p a)
          · exact ih (h (p a)) (by omega) (p a) hpA rfl hxpa
          · have hxFa : x ∈ F a := by
              dsimp only [F]
              rw [if_neg hfix]
              exact Finset.mem_sdiff.2 ⟨hx, hxpa⟩
            exact Finset.mem_biUnion.2 ⟨a, ha, hxFa⟩
    exact hP (h a) a ha rfl
  have hunion : A.biUnion F = A.biUnion E := by
    apply Finset.Subset.antisymm
    · intro x hx
      obtain ⟨a, ha, hxFa⟩ := Finset.mem_biUnion.1 hx
      exact Finset.mem_biUnion.2 ⟨a, ha, hFsub a hxFa⟩
    · intro x hx
      obtain ⟨a, ha, hxEa⟩ := Finset.mem_biUnion.1 hx
      exact hEsub a ha hxEa
  have hFI : ∀ a ∈ A, ∀ x : ℕ,
      (if x ∈ F a then (1 : ℤ) else 0) = I a x * (1 - J a x) := by
    intro a ha x
    by_cases hfix : p a = a
    · simp only [F, I, J, hfix, if_true]
      split_ifs <;> simp
    · simp only [F, I, J, hfix, if_false]
      by_cases hx : x ∈ E a <;> by_cases hxp : x ∈ E (p a) <;> simp [hx, hxp]
  refine ⟨hunion, ?_⟩
  intro a ha c hc
  have hXeq : X ∩ (F a ∩ F c) = X.filter (fun x => x ∈ F a ∧ x ∈ F c) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_filter]
  have hL : (∑ x ∈ X ∩ (F a ∩ F c), w x) =
      ∑ x ∈ X, w x * (I a x * (1 - J a x)) * (I c x * (1 - J c x)) := by
    rw [hXeq, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x hx
    rw [← hFI a ha x, ← hFI c hc x]
    by_cases hfa : x ∈ F a <;> by_cases hfc : x ∈ F c <;> simp [hfa, hfc]
  have hsum_b : ∀ (g : ℕ → ℤ),
      ∑ b ∈ B.filter (fun b => a + b ∈ X), g (a + b)
        = ∑ x ∈ X.filter (fun x => x ∈ E a), g x := by
    intro gfun
    refine Finset.sum_bij (fun b _ => a + b) ?_ ?_ ?_ ?_
    · intro b hb
      rw [Finset.mem_filter] at hb ⊢
      exact ⟨hb.2, Finset.mem_image.2 ⟨b, hb.1, rfl⟩⟩
    · intro b1 hb1 b2 hb2 heq
      omega
    · intro x hx
      rw [Finset.mem_filter] at hx
      obtain ⟨b, hb, hba⟩ := Finset.mem_image.1 hx.2
      refine ⟨b, ?_, hba⟩
      rw [Finset.mem_filter]
      exact ⟨hb, by rw [hba]; exact hx.1⟩
    · intro b hb
      rfl
  have hR : (∑ b ∈ B.filter (fun b => a + b ∈ X),
      w (a + b) * (1 - J a (a + b)) * I c (a + b) * (1 - J c (a + b)))
      = ∑ x ∈ X, w x * (I a x * (1 - J a x)) * (I c x * (1 - J c x)) := by
    have h := hsum_b (fun x => w x * (1 - J a x) * I c x * (1 - J c x))
    rw [h, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x hx
    by_cases hxE : x ∈ E a
    · simp only [hxE, if_true]
      simp only [I, hxE, if_true]
      ring
    · simp only [hxE, if_false]
      simp only [I, hxE, if_false]
      ring
  rw [hL, hR]
