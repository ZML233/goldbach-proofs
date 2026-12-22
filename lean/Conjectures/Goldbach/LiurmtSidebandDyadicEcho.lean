import Mathlib

theorem Conjectures.Goldbach.LiurmtSidebandDyadicEcho : (by
  classical
  exact ∀ (N : ℕ), 4 ≤ N → Even N → ∀ (W : ℝ → ℝ), Continuous W →
    (∀ x : ℝ, x ≤ 1/3 ∨ 2/3 ≤ x → W x = 0) →
    ∀ (S : ℕ → ℝ),
    let J := fun y : ℝ => ∫ x : ℝ, W (x+y) * W x
    let D := fun y : ℝ => ∫ x : ℝ, W (y-x) * W x
    let H := fun t : ℝ => ∑' j : ℕ, S ((j+1)*N) * (2*J (((j:ℝ)+1)*t) - D (((j:ℝ)+1)*t))
    ∀ c : ℝ, (∀ m : ℕ, S m = c * ∏ p ∈ m.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)) →
    ∀ t : ℝ, 4/9 ≤ t → t ≤ 2/3 → H t = H (2*t)) := by
  classical
  intro N hN he W hw hz S J D H
  have j0 (y : ℝ) (h : 1/3 ≤ y) : J y = 0 := by
    have e : (fun x => W (x+y) * W x) = (fun _ => (0:ℝ)) := by
      funext x
      by_cases hx : x ≤ 1/3
      · rw [hz x (.inl hx),mul_zero]
      · rw [hz (x+y) (.inr (by linarith)),zero_mul]
    unfold J
    rw [e]
    simp
  have d0 (y : ℝ) (h : 4/3 ≤ y) : D y = 0 := by
    have e : (fun x => W (y-x) * W x) = (fun _ => (0:ℝ)) := by
      funext x
      by_cases hx : 2/3 ≤ x
      · rw [hz x (.inr hx),mul_zero]
      · rw [hz (y-x) (.inr (by linarith)),zero_mul]
    unfold D
    rw [e]
    simp
  have dlo (y : ℝ) (h : y ≤ 2/3) : D y = 0 := by
    have e : (fun x => W (y-x) * W x) = (fun _ => (0:ℝ)) := by
      funext x
      by_cases hx : x ≤ 1/3
      · rw [hz x (.inl hx),mul_zero]
      · rw [hz (y-x) (.inl (by linarith)),zero_mul]
    unfold D
    rw [e]
    simp
  have expand (u : ℝ) (hu : 1/3 ≤ u) : H u =
      - S N * D u - S (2*N) * D (2*u) - S (3*N) * D (3*u) := by
    unfold H
    rw [tsum_eq_sum (s := Finset.range 3)]
    · rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_one]
      norm_num
      rw [j0 u hu,j0 (2*u) (by linarith),j0 (3*u) (by linarith)]
      ring
    · intro n h
      have h' : (3:ℝ) ≤ n := by exact_mod_cast (not_lt.mp (mt Finset.mem_range.mpr h))
      have a : 4/3 ≤ ((n:ℝ)+1)*u := by nlinarith
      rw [j0 _ (by linarith),d0 _ a]
      ring
  intro c hc t ht ht'
  have heq : S (2*N) = S N := by
    rw [hc,hc]
    have e : (2*N).primeFactors.filter (fun p => 2 < p) = N.primeFactors.filter (fun p => 2 < p) := by
      ext p
      simp only [Finset.mem_filter,Nat.mem_primeFactors]
      constructor
      · rintro ⟨⟨pr,dv,_⟩,hp⟩
        exact ⟨⟨pr,(pr.dvd_mul.mp dv).resolve_left (fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h;omega),by omega⟩,hp⟩
      · rintro ⟨⟨pr,dv,_⟩,hp⟩
        exact ⟨⟨pr,dvd_mul_of_dvd_right dv _,by omega⟩,hp⟩
    rw [e]
  rw [expand t (by linarith),expand (2*t) (by linarith),dlo t ht',d0 (2*(2*t)) (by linarith),d0 (3*(2*t)) (by linarith),d0 (3*t) (by linarith),heq]
  ring
