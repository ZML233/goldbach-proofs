import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Data.Fin.Basic

theorem Conjectures.Goldbach.Hpz77mReplay : (by
  classical
  exact
    ∀ (n t : ℕ) (b : Fin (n+1) → ℤ),
      (∀ i, 0 ≤ b i) → b 0 = 0 →
      let V := Fin (n+1)
      let ok := fun x : V → ℤ => ∀ i, 0 ≤ x i ∧ x i ≤ b i
      let D := fun (x : V → ℤ) (p : V × V) => x p.1 - x p.2
      ∀ q : (V → ℤ) → Fin t → V × V,
        (∀ x y, ok x → ok y → ∀ j, (∀ k < j, D x (q x k) = D y (q y k)) → q x j = q y j) →
        ∀ x y, ok x → ok y → (∀ j, D x (q 0 j) = D y (q 0 j)) →
        ∃ u v, ok u ∧ ok v ∧ (∀ i, u i-v i = x i-y i) ∧
          ∀ j, q u j = q 0 j ∧ q v j = q 0 j ∧ D u (q u j) = 0 ∧ D v (q v j) = 0) := by
  classical
  intro n t b hb hb0 V ok D q hq x y hx hy he
  let u : V → ℤ := fun i => max (x i-y i) 0
  let v : V → ℤ := fun i => max (y i-x i) 0
  have hu : ok u := by
    intro i
    have hh := hx i
    have hh' := hy i
    have hbi := hb i
    dsimp [u]
    omega
  have hv : ok v := by
    intro i
    have hh := hx i
    have hh' := hy i
    have hbi := hb i
    dsimp [v]
    omega
  have h0 : ok (0 : V → ℤ) := by intro i; change 0 ≤ (0 : ℤ) ∧ 0 ≤ b i; exact ⟨by omega,hb i⟩
  have dz (j : Fin t) : D u (q 0 j) = 0 ∧ D v (q 0 j) = 0 := by
    have h := he j
    dsimp [D] at h ⊢
    have h₁ : x (q 0 j).1 - y (q 0 j).1 = x (q 0 j).2 - y (q 0 j).2 := by omega
    have h₂ : y (q 0 j).1 - x (q 0 j).1 = y (q 0 j).2 - x (q 0 j).2 := by omega
    simp only [u,v,h₁,h₂,Int.sub_self,and_self]
  refine ⟨u,v,hu,hv,fun i => by dsimp [u,v]; omega,?_⟩
  have loop (j : Fin t) :
      q u j = q 0 j ∧ q v j = q 0 j ∧ D u (q u j) = 0 ∧ D v (q v j) = 0 := by
    induction j using Fin.strong_induction_on with
    | _ j ih =>
      have e₁ : q u j = q 0 j := hq u 0 hu h0 j (by
        intro k hk
        simpa only [D, Pi.zero_apply, Int.sub_self] using (ih k hk).2.2.1)
      have e₂ : q v j = q 0 j := hq v 0 hv h0 j (by
        intro k hk
        simpa only [D, Pi.zero_apply, Int.sub_self] using (ih k hk).2.2.2)
      exact ⟨e₁,e₂,by rw [e₁]; exact (dz j).1,by rw [e₂]; exact (dz j).2⟩
  exact loop
