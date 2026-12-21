import Conjectures.LogRank.DepthPeel
open Finset

theorem Conjectures.LogRank.FlowCut : (by
  classical
  exact
    ∀ (m n t e d : ℕ) (M : Matrix (Fin m) (Fin n) ℝ)
        (A : Fin t → Finset (Fin m)) (B : Fin t → Finset (Fin n))
        (neg : Fin t → Bool) (s r : Fin e → Fin t),
      let hit := fun (k : Fin t) i j => i ∈ A k ∧ j ∈ B k
      (∀ k : Fin t, ((Finset.univ.filter fun a => s a = k).card : ℤ) -
        ((Finset.univ.filter fun a => r a = k).card : ℤ) = (if neg k then -1 else 1)) →
      (∀ i j, M i j = 0 ∨ M i j = 1) →
      (∀ i j, M i j = ∑ k : Fin t, if hit k i j then (if neg k then (-1 : ℝ) else 1) else 0) →
      (∀ i j, (Finset.univ.filter fun a => ¬ hit (s a) i j ∧ hit (r a) i j).card ≤ d) →
      ∃ u : ℕ, u ≤ 2^(64*(d+1)^3*(1+Nat.log 2 (4*e))^2) ∧
        ∃ (X : Fin u → Finset (Fin m)) (Y : Fin u → Finset (Fin n)) (color : Fin u → ℝ),
          (∀ i j, ∃! k, i ∈ X k ∧ j ∈ Y k) ∧
          ∀ k, ∀ i ∈ X k, ∀ j ∈ Y k, M i j = color k) := by
  classical
  intro m n t e d M A B neg s r hit deg bin rep bound
  let w : Fin (4*e) ≃ (Fin e × Bool × Bool) :=
    Fintype.equivOfCardEq (by simp [Nat.mul_comm])
  let U := fun a b => if b = true then r a else s a
  let V := fun a b => if b = true then s a else r a
  let X := fun z : Fin e × Bool × Bool =>
    if z.2.2 then A (U z.1 z.2.1) \ A (V z.1 z.2.1)
    else A (U z.1 z.2.1) ∩ A (V z.1 z.2.1)
  let Y := fun z : Fin e × Bool × Bool =>
    if z.2.2 then B (U z.1 z.2.1)
    else B (U z.1 z.2.1) \ B (V z.1 z.2.1)
  have expand {R : Type} [AddCommMonoid R] (f : Fin e × Bool × Bool → R) :
      (∑ k, f (w k)) = ∑ a : Fin e, ((f (a,true,true) + f (a,true,false)) +
        (f (a,false,true) + f (a,false,false))) := by
    rw [Fintype.sum_equiv w _ f (fun _ => rfl),Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  apply Conjectures.LogRank.DepthPeel m n (4*e) d M (X ∘ w) (Y ∘ w)
    (fun k => (w k).2.1) bin
  · intro i j
    let val := fun k => if hit k i j then (1 : ℝ) else 0
    have fiber (g : Fin e → Fin t) :
        (∑ a, val (g a)) = ∑ k, ((univ.filter fun a => g a = k).card : ℝ) * val k := by
      rw [← sum_fiberwise univ g (fun a => val (g a))]
      apply sum_congr rfl
      intro k _
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun a ha => congrArg val (mem_filter.mp ha).2
    let f := fun z : Fin e × Bool × Bool =>
      if i ∈ X z ∧ j ∈ Y z then (if z.2.1 then (-1:ℝ) else 1) else 0
    change M i j = ∑ k, f (w k)
    rw [expand]
    trans ∑ a, (val (s a) - val (r a))
    · rw [rep, sum_sub_distrib, fiber, fiber, ← sum_sub_distrib]
      apply sum_congr rfl
      intro k _
      have h := congrArg (Int.cast : ℤ → ℝ) (deg k)
      simp only [Int.cast_sub,Int.cast_natCast,apply_ite Int.cast,Int.cast_neg,Int.cast_one] at h
      rw [← sub_mul,h]
      simp [val, mul_ite]
    · apply sum_congr rfl
      intro a _
      by_cases h1 : i ∈ A (s a) <;> by_cases h2 : j ∈ B (s a) <;>
        by_cases h3 : i ∈ A (r a) <;> by_cases h4 : j ∈ B (r a) <;>
        norm_num [val,hit,f,X,Y,U,V,h1,h2,h3,h4]
  · intro i j
    apply le_trans _ (bound i j)
    let f := fun z : Fin e × Bool × Bool =>
      if i ∈ X z ∧ j ∈ Y z ∧ z.2.1 = true then (1 : ℕ) else 0
    have eq : (∑ k, f (w k)) = (∑ a, if ¬ hit (s a) i j ∧ hit (r a) i j then (1:ℕ) else 0) := by
      rw [expand]
      apply sum_congr rfl
      intro a _
      by_cases h1 : i ∈ A (s a) <;> by_cases h2 : j ∈ B (s a) <;>
        by_cases h3 : i ∈ A (r a) <;> by_cases h4 : j ∈ B (r a) <;>
        simp [hit,f,X,Y,U,V,h1,h2,h3,h4]
    simp only [f,sum_boole,Nat.cast_id] at eq
    exact eq.le
