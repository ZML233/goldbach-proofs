import Mathlib

theorem Conjectures.Collatz.CounterFirstHitSpec : (by
  exact let T := fun x : Nat => if x % 2 = 0 then x / 2 else (3*x+1)/2; let F := fun k x : Nat => Nat.rec x (fun _ y => T y) k; let U := fun k x : Nat => Nat.rec 0 (fun i a => a + F i x % 2) k; let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; ∀ f x e u : Nat, (run f x = (1,e,u)) ↔ (e ≤ f ∧ F e x = 1 ∧ (∀ i : Nat, i < e → F i x ≠ 1) ∧ U e x = u)) := by
  intro T F U step run f x e u
  have hdich : ∀ k, ((∀ i ≤ k, F i x ≠ 1) ∧ run k x = (F k x, k, U k x)) ∨
      (∃ e0 ≤ k, F e0 x = 1 ∧ (∀ i < e0, F i x ≠ 1) ∧ run k x = (1, e0, U e0 x)) := by
    intro k
    induction k with
    | zero =>
      by_cases hx : x = 1
      · right
        refine ⟨0, Nat.le_refl 0, hx, fun i hi => by omega, ?_⟩
        simp [run, U, hx]
      · left
        refine ⟨fun i hi => by
          have : i = 0 := by omega
          subst this; exact hx, rfl⟩
    | succ k ih =>
      rcases ih with ⟨hno, hrun⟩ | ⟨e0, he0, hhit, hmin, hrun⟩
      · have hfk : F k x ≠ 1 := hno k (Nat.le_refl k)
        have hstep : run (k + 1) x = (F (k + 1) x, k + 1, U (k + 1) x) := by
          change step (run k x) = (T (F k x), k + 1, U k x + F k x % 2)
          rw [hrun]
          dsimp only [step, T]
          rw [if_neg hfk]
          by_cases hev : F k x % 2 = 0
          · simp [hev]
          · have h1 : F k x % 2 = 1 := by omega
            simp [hev, h1]
        by_cases hfk1 : F (k + 1) x = 1
        · right
          refine ⟨k + 1, Nat.le_refl (k + 1), hfk1, fun i hi => hno i (by omega), ?_⟩
          rw [hstep, hfk1]
        · left
          refine ⟨fun i hi => ?_, hstep⟩
          by_cases hik : i ≤ k
          · exact hno i hik
          · have : i = k + 1 := by omega
            subst this; exact hfk1
      · right
        refine ⟨e0, by omega, hhit, hmin, ?_⟩
        change step (run k x) = (1, e0, U e0 x)
        rw [hrun]
        simp [step]
  constructor
  · intro hrun
    rcases hdich f with ⟨hno, hrun'⟩ | ⟨e0, he0, hhit, hmin, hrun'⟩
    · rw [hrun'] at hrun
      have h1 : F f x = 1 := congrArg Prod.fst hrun
      exact False.elim (hno f (Nat.le_refl f) h1)
    · rw [hrun'] at hrun
      have he : e0 = e := congrArg (fun p => p.2.1) hrun
      have hu : U e0 x = u := congrArg (fun p => p.2.2) hrun
      subst he
      exact ⟨he0, hhit, hmin, hu⟩
  · rintro ⟨hef, hhit, hmin, hu⟩
    rcases hdich f with ⟨hno, _⟩ | ⟨e0, he0, hhit0, hmin0, hrun'⟩
    · exact False.elim (hno e hef hhit)
    · have heq : e0 = e := by
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · exact hmin e0 hlt hhit0
        · exact hmin0 e hgt hhit
      subst heq
      rw [hrun', hu]
