import Mathlib
open Finset


theorem Conjectures.Goldbach.Hpz70vHalf : (by
  classical
  exact
    ∀ (n m : ℕ) (A : Fin m → Finset (Fin n)) (s : Fin n → Fin m → ZMod 2)
        (w : Fin m → ℚ), (∀ j, 0 ≤ w j ∧ (A j).card ≤ 2) →
      let H := fun (x : Fin n → ZMod 2) => ∑ j, if ∃ i ∈ A j, x i + s i j = 1 then w j else 0
      let C := fun (x : Fin n → ZMod 2) => ∑ j,
        if ∃ i ∈ A j, ∃ k ∈ A j, x i + s i j ≠ x k + s k j then w j else 0
      let V := ∑ j, if (A j).Nonempty then w j else 0
      ∀ b : Fin n → ZMod 2, (∀ x, C b ≤ C x) →
        H b + H (fun i => b i + 1) = V + C b ∧
        ∀ μ : (Fin n → ZMod 2) → ℚ, (∀ x, 0 ≤ μ x) → (∑ x, μ x) = 1 →
          (∀ i : Fin n, (∑ x : Fin n → ZMod 2, if x i = 1 then μ x else 0) = 1/2) →
          V + C b ≤ 2 * ∑ x, μ x * H x) := by
  classical
  intro n m A s w hw H C V b hb
  let X := Fin n → ZMod 2
  let flip : X → X := fun x i => x i + 1
  let P := fun (j : Fin m) (x : X) => if ∃ i ∈ A j, x i + s i j = 1 then w j else 0
  let Q := fun (j : Fin m) (x : X) => if ∃ i ∈ A j, ∃ k ∈ A j, x i + s i j ≠ x k + s k j then w j else 0
  let W := fun j => if (A j).Nonempty then w j else 0
  let B := fun (j : Fin m) (i : Fin n) (x : X) => if x i + s i j = 1 then w j else 0
  have bit : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have toggle : ∀ a c : ZMod 2, a + 1 + c = 1 ↔ a + c ≠ 1 := by decide
  have data (j : Fin m) (hj : (A j).Nonempty) : ∃ i k, ∀ x,
      2 * P j x = Q j x + B j i x + B j k x := by
    have h1 := hj.card_pos
    have h2 := (hw j).2
    rcases show (A j).card = 1 ∨ (A j).card = 2 by omega with h|h
    · obtain ⟨i,hi⟩ := card_eq_one.mp h
      exact ⟨i,i,fun x => by simp [P,Q,B,hi]; split <;> ring⟩
    obtain ⟨i,k,_,hik⟩ := card_eq_two.mp h
    refine ⟨i,k,fun x => ?_⟩
    simp [P,Q,B,hik]
    rcases bit (x i + s i j) with e|e <;> rcases bit (x k + s k j) with d|d <;>
      simp [e,d] <;> ring
  have iden (x : X) : H x + H (flip x) = V + C x := by
    unfold H V C
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    change P j x + P j (flip x) = W j + Q j x
    by_cases hj : (A j).Nonempty
    · obtain ⟨i,k,d⟩ := data j hj
      have eq : Q j (flip x) = Q j x := by simp [Q,flip,add_right_comm _ (1 : ZMod 2)]
      have e (l) : B j l x + B j l (flip x) = w j := by
        simp only [B,flip,toggle]
        by_cases h : x l + s l j = 1 <;> simp [h]
      rw [show W j = w j by simp [W,hj]]
      linarith only [d x,d (flip x),eq,e i,e k]
    · simp [P,Q,W,not_nonempty_iff_eq_empty.mp hj]
  refine ⟨iden b, ?_⟩
  intro μ hm ht hmarg
  have av (j i) : (∑ x, μ x * B j i x) = w j / 2 := by
    have e : (∑ x, μ x * (if x i = 1 then w j else 0)) = w j / 2 := by
      have a := congrArg (fun t : ℚ => t * w j) (hmarg i)
      simp only [sum_mul,ite_mul,zero_mul,mul_ite,mul_zero] at a ⊢
      rw [a]; ring
    rcases bit (s i j) with h|h
    · simpa [B,h] using e
    have g : (∑ x, μ x * B j i x) + (∑ x, μ x * (if x i = 1 then w j else 0)) =
        ∑ x, μ x * w j := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro x _
      rcases bit (x i) with d|d <;> simp [B,h,d,show (1:ZMod 2)+1 = 0 by decide]
    rw [← sum_mul,ht] at g
    linarith
  have each (j) : (∑ x, μ x * (W j + Q j x)) = 2 * ∑ x, μ x * P j x := by
    by_cases hj : (A j).Nonempty
    · obtain ⟨i,k,d⟩ := data j hj
      have hh : (∑ x, μ x * W j) = w j := by rw [← sum_mul,ht]; simp [W,hj]
      conv_rhs =>
        rw [mul_sum]
        arg 2
        ext x
        rw [mul_left_comm,d]
      simp only [mul_add,sum_add_distrib,av,hh]
      ring
    · simp [P,Q,W,not_nonempty_iff_eq_empty.mp hj]
  calc
    V + C b = ∑ x, μ x * (V + C b) := by rw [← sum_mul,ht,one_mul]
    _ ≤ ∑ x, μ x * (V + C x) := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
      (add_le_add_right (hb x) _) (hm x)
    _ = _ := by
      change (∑ x, μ x * ((∑ j, W j) + ∑ j, Q j x)) = 2 * ∑ x, μ x * ∑ j, P j x
      simp only [← sum_add_distrib,mul_sum]
      rw [sum_comm, sum_comm (s := univ) (t := univ) (f := fun x j => 2 * (μ x * P j x))]
      simp only [each,mul_sum]


