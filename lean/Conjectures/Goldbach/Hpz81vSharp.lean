import Mathlib
open Finset


theorem Conjectures.Goldbach.Hpz81vSharp : (by
  classical
  exact
    ∀ (p q k : ℕ), 0 < k → p < 2*q → ∃ u : ℕ, 0 < u ∧
    let v := u
    let R := fun x : Fin u → Fin v → ℤ => fun i => ∑ j, x i j
    let C := fun x : Fin u → Fin v → ℤ => fun j => ∑ i, x i j
    let L := fun x : Fin u → Fin v → ℤ => ∑ i, |R x i|
    let D := fun x : Fin u → Fin v → ℤ => L x + ∑ j, |C x j|
    let M := fun x : Fin u → Fin v → ℤ => ∑ i, ∑ j, |x i j|
    let ok := fun x y : Fin u → Fin v → ℤ => R x = R y ∧ C x = C y ∧
      ∀ i j, min 0 (x i j) ≤ y i j ∧ y i j ≤ max 0 (x i j)
    ∃ x : Fin u → Fin v → ℤ, (∀ i j, |x i j| ≤ (k : ℤ)) ∧ D x = 2 * (k : ℤ) ∧
      ∀ y, ok x y → (q : ℤ) * (M y)^2 > (p : ℤ) * u * v * k * D x) := by
  classical
  intro p q k hk h
  let n := 2*q
  let u := n+1
  let a : Fin u := ⟨0,by unfold u; omega⟩
  let b : Fin u := ⟨n,by unfold u; omega⟩
  refine ⟨u,by unfold u; omega,?_⟩
  intro v R C L D M ok
  let x := fun i j : Fin u => (if i = j then (k:ℤ) else 0) -
    (if i.val = j.val+1 then (k:ℤ) else 0)
  have row (i : Fin u) : R x i = if i = a then (k:ℤ) else 0 := by
    change (∑ j : Fin u, x i j) = _
    unfold x
    rw [sum_sub_distrib]
    by_cases e : i = a
    · subst i
      have ne (j : Fin u) : a.val ≠ j.val+1 := by simp [a]
      simp [ne]
    have hi : 0 < i.val := Nat.pos_of_ne_zero fun he => e (Fin.ext he)
    let j : Fin u := ⟨i.val-1,by omega⟩
    have eq (t : Fin u) : i.val = t.val + 1 ↔ t = j := by rw [Fin.ext_iff]; change _ ↔ t.val = i.val-1; omega
    simp [eq,e]
  have col (j : Fin u) : C x j = if j = b then (k:ℤ) else 0 := by
    change (∑ i : Fin u, x i j) = _
    unfold x
    rw [sum_sub_distrib]
    by_cases e : j = b
    · subst j
      have ne (i : Fin u) : i.val ≠ b.val+1 := Nat.ne_of_lt i.isLt
      simp [ne]
    have hj : j.val < n := by simp [Fin.ext_iff,b] at e; unfold u at j; omega
    let i : Fin u := ⟨j.val+1,by unfold u; omega⟩
    have eq (t : Fin u) : t.val = j.val + 1 ↔ t = i := by simp [Fin.ext_iff,i]
    simp [eq,e]
  have dx : D x = 2*(k:ℤ) := by
    unfold D L
    change (∑ i : Fin u, |R x i|) + (∑ j : Fin u, |C x j|) = _
    simp [row,col,apply_ite abs,two_mul]
  refine ⟨x,?_,dx,?_⟩
  · intro i j
    unfold x
    split_ifs <;> simp
  intro y hy
  obtain ⟨hr,hc,bb⟩ := hy
  have unit (i j : Fin u) : |y i j| =
      (1-2*(i.val:ℤ))*y i j + 2*(j.val:ℤ)*y i j := by
    have hl := bb i j
    unfold x at hl
    by_cases h1 : i = j
    · subst i
      simp at hl
      rw [abs_of_nonneg (by omega)]
      ring
    by_cases h2 : i.val = j.val+1
    · simp [h1,h2] at hl
      rw [abs_of_nonpos (by omega),h2]
      push_cast
      ring
    simp [h1,h2] at hl
    rw [show y i j = 0 by omega]
    simp
  have my : M y = (1+2*(n:ℤ))*k := by
    change (∑ i : Fin u, ∑ j : Fin u, |y i j|) = _
    simp only [unit,sum_add_distrib]
    rw [sum_comm (f := fun i j : Fin u => 2*(j.val:ℤ)*y i j)]
    simp only [← mul_sum]
    change (∑ i : Fin u, (1-2*(i.val:ℤ))*R y i) + (∑ j : Fin u, 2*(j.val:ℤ)*C y j) = _
    rw [← hr,← hc]
    simp [row,col,mul_ite]
    simp [b]
    ring
  rw [dx,my]
  change (p:ℤ) * (u:ℤ) * (u:ℤ) * k * (2*k) < _
  unfold u
  push_cast
  have hp : (p:ℤ) ≤ 2*q-1 := by omega
  have hq : (0:ℤ) < q := by omega
  have un : (n:ℤ) = 2*q := by unfold n; push_cast; rfl
  rw [un]
  calc
    _ ≤ (2*(q:ℤ)-1)*(2*q+1)*(2*q+1)*k*(2*k) := by gcongr
    _ < _ := by
      have pos : (0:ℤ) < (5*(q:ℤ)+2)*k^2 := by positivity
      linarith only [pos]


