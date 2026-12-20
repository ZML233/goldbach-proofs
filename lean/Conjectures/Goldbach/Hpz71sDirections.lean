import Mathlib
open Finset


private theorem hpz71DirectionBound (k j a b : ℤ) : (by
  let B := fun a b : ℤ => min 0 a ≤ b ∧ b ≤ max 0 a
  let R := fun k j a b : ℤ => B (-4*k) (-4*a) ∧ B (15*k-j) (15*a-b) ∧
    B (-5*k+2*j) (-5*a+2*b) ∧ B (-15*k) (-15*a) ∧ B (9*k-2*j) (9*a-2*b) ∧ B j b
  let good := fun k j : ℤ => (k = 0 ∧ |j| = 1) ∨
        (|k| = 1 ∧ 0 ≤ k*j ∧ k*j ≤ 15) ∨
        (|k| = 2 ∧ (2*j = 5*k ∨ 2*j = 9*k))
  exact good k j → R k j a b → (a = 0 ∧ b = 0) ∨ (a = k ∧ b = j)) := by
    intro B R good h hr
    unfold good at h
    unfold R B at hr

    simp only [abs_eq_max_neg] at h
    rcases h with ⟨rfl,h⟩|⟨h,u,w⟩|⟨h,d⟩
    · omega
    · rcases show k = 1 ∨ k = -1 by omega with rfl|rfl <;> simp only [neg_mul,one_mul] at u w <;> omega
    · rcases show a = -2 ∨ a = -1 ∨ a = 0 ∨ a = 1 ∨ a = 2 by omega with rfl|rfl|rfl|rfl|rfl <;> omega


theorem Conjectures.Goldbach.Hpz71sDirections : (by
  classical
  exact
    let K := fun x : Fin 6 → ℤ =>
      x 0 + x 1 + x 2 + x 3 + x 4 + x 5 = 0 ∧
      x 0 + x 2 + x 4 = 0 ∧
      2*x 1 + 3*x 2 + 4*x 3 + 5*x 4 + 6*x 5 = 0 ∧
      x 1 + 3*x 2 + 6*x 3 + 10*x 4 + 15*x 5 = 0
    ∀ x : Fin 6 → ℤ,
      ((K x ∧ x ≠ 0 ∧ ∀ y : Fin 6 → ℤ, K y →
        (∀ i, min 0 (x i) ≤ y i ∧ y i ≤ max 0 (x i)) → y = 0 ∨ y = x) ↔
      ∃ k j : ℤ, ((k = 0 ∧ |j| = 1) ∨
        (|k| = 1 ∧ 0 ≤ k*j ∧ k*j ≤ 15) ∨
        (|k| = 2 ∧ (2*j = 5*k ∨ 2*j = 9*k))) ∧
        x 0 = -4*k ∧ x 1 = 15*k-j ∧ x 2 = -5*k+2*j ∧
        x 3 = -15*k ∧ x 4 = 9*k-2*j ∧ x 5 = j)) := by
  classical
  intro K x
  let v := fun k j : ℤ => ![-4*k,15*k-j,-5*k+2*j,-15*k,9*k-2*j,j]
  have kv (k j) : K (v k j) := by simp [K,v]; grind
  have rep (y) (h : K y) : ∃ k j, y = v k j := by
    refine ⟨-4*y 0 + y 3,y 5,?_⟩
    unfold K at h
    funext i
    fin_cases i <;> simp [v] <;> omega
  have inj (a b c d) (h : v a b = v c d) : a = c ∧ b = d := by
    have h1 := congrFun h 0
    have h2 := congrFun h 5
    simp [v] at h1 h2
    omega
  have z : v 0 0 = 0 := by funext i; fin_cases i <;> simp [v]
  let B := fun a b : ℤ => min 0 a ≤ b ∧ b ≤ max 0 a
  let R := fun k j a b : ℤ => B (-4*k) (-4*a) ∧ B (15*k-j) (15*a-b) ∧
    B (-5*k+2*j) (-5*a+2*b) ∧ B (-15*k) (-15*a) ∧ B (9*k-2*j) (9*a-2*b) ∧ B j b
  have box (k j a b) : (∀ i, B (v k j i) (v a b i)) ↔ R k j a b := by
    constructor
    · intro h
      exact ⟨h 0,h 1,h 2,h 3,h 4,h 5⟩
    · rintro ⟨a1,a2,a3,a4,a5,a6⟩ i
      fin_cases i
      · exact a1
      · exact a2
      · exact a3
      · exact a4
      · exact a5
      · exact a6
  let good := fun k j : ℤ => (k = 0 ∧ |j| = 1) ∨
        (|k| = 1 ∧ 0 ≤ k*j ∧ k*j ≤ 15) ∨
        (|k| = 2 ∧ (2*j = 5*k ∨ 2*j = 9*k))
  have pos (k j : ℤ) (hk : 0 ≤ k) (nz : k ≠ 0 ∨ j ≠ 0)
      (m : ∀ a b, R k j a b → (a = 0 ∧ b = 0) ∨ (a = k ∧ b = j)) : good k j := by
    have pick (a b) (hg : good a b) (ne : a ≠ 0 ∨ b ≠ 0) (hr : R k j a b) : good k j := by
      rcases m a b hr with h|⟨rfl,rfl⟩
      · omega
      · exact hg
    by_cases h : j < 0
    · apply pick 0 (-1) (by norm_num [good]) (by decide); unfold R B; omega
    by_cases h' : 15*k < j
    · apply pick 0 1 (by norm_num [good]) (by decide); unfold R B; omega
    by_cases h1 : k = 1
    · subst k; simp [good]; omega
    have hk2 : k ≥ 2 := by omega
    by_cases c0 : 2*j ≤ 5*k-5
    · apply pick 1 0 (by norm_num [good]) (by decide); unfold R B; omega
    by_cases c1 : 2*j < 5*k
    · apply pick 1 2 (by norm_num [good]) (by decide); unfold R B; omega
    by_cases c2 : 2*j = 5*k
    · apply pick 2 5 (by norm_num [good]) (by decide); unfold R B; omega
    by_cases c3 : 2*j ≤ 9*k-3
    · apply pick 1 3 (by norm_num [good]) (by decide); unfold R B; omega
    by_cases c4 : 2*j < 9*k
    · apply pick 1 4 (by norm_num [good]) (by decide); unfold R B; omega
    by_cases c5 : 2*j = 9*k
    · apply pick 2 9 (by norm_num [good]) (by decide); unfold R B; omega
    by_cases c6 : j ≤ 15*k-10
    · apply pick 1 5 (by norm_num [good]) (by decide); unfold R B; omega
    apply pick 1 15 (by norm_num [good]) (by decide); unfold R B; omega
  constructor
  · rintro ⟨hx,hn,hm⟩
    obtain ⟨k,j,rfl⟩ := rep x hx
    have nz : k ≠ 0 ∨ j ≠ 0 := by by_contra! hh; rw [hh.1,hh.2,z] at hn; contradiction
    have m (a b) (hr : R k j a b) : (a = 0 ∧ b = 0) ∨ (a = k ∧ b = j) := by
      rcases hm _ (kv a b) ((box k j a b).mpr hr) with e|e
      · exact Or.inl (inj _ _ _ _ (e.trans z.symm))
      · exact Or.inr (inj _ _ _ _ e)
    refine ⟨k,j,?_,rfl,rfl,rfl,rfl,rfl,rfl⟩
    rcases le_total 0 k with h|h
    · exact pos k j h nz m
    have hh := pos (-k) (-j) (by omega) (by omega) (by
      intro a b hr
      have := m (-a) (-b) (by unfold R B at *; omega)
      omega)
    simpa [good] using hh
  · rintro ⟨k,j,h,h0,h1,h2,h3,h4,h5⟩
    have e : x = v k j := by
      funext i
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
      · exact h3
      · exact h4
      · exact h5
    subst x
    refine ⟨kv k j,fun eq => ?_,?_⟩
    · obtain ⟨rfl,rfl⟩ := inj _ _ _ _ (eq.trans z.symm)
      norm_num at h
    intro y hy hb
    obtain ⟨a,b,rfl⟩ := rep y hy
    have hr := (box k j a b).mp hb
    suffices (a = 0 ∧ b = 0) ∨ (a = k ∧ b = j) by
      rcases this with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact Or.inl z
      · exact Or.inr rfl
    exact hpz71DirectionBound k j a b h hr

