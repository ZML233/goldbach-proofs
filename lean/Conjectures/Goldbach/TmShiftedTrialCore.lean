import Conjectures.Goldbach.TmShiftedTrialCore.Tape
open ShiftTrial

theorem Conjectures.Goldbach.TmShiftedTrialCore : (by
  classical
  exact
    ∀ (w : Bool) (T : Fin 18 → Bool → Option (Bool × Bool × Fin 18)),
    let a := fun (b r : Bool) (s : Fin 18) => some (b,r,s)
    T 0 false = a true true 0 → T 0 true = a true true 10 →
    T 1 false = a false false 12 → T 1 true = a false true 1 →
    T 2 false = a false true 13 →
    T 3 false = a w true 14 → T 3 true = a false true 1 →
    T 4 false = none → T 4 true = a true true 3 →
    T 5 false = a false true 5 → T 5 true = a true false 12 →
    T 6 false = a false false 6 → T 6 true = a true false 7 →
    T 7 false = a false false 7 → T 7 true = a false false 8 →
    T 8 false = a false true 0 → T 8 true = a true true 11 →
    T 9 true = a true true 4 →
    T 10 false = a true true 2 → T 10 true = a true true 3 →
    T 11 false = a false true 11 → T 11 true = a true true 5 →
    T 12 false = a true false 6 → T 12 true = a true true 1 →
    T 13 false = a false true 13 → T 13 true = a false true 1 →
    T 14 true = a false true 9 →
    let Z := Fin 18 × ℤ × (ℤ → Bool)
    let tick := fun z : Z =>
      (T z.1 (z.2.2 z.2.1)).map fun (b,r,s) =>
        (s, z.2.1 + (if r then 1 else -1 : ℤ),
          fun i => if i = z.2.1 then b else z.2.2 i)
    ∀ (n : ℕ) (f : ℤ → Bool), 1 ≤ n →
      (∀ i : ℤ, 0 ≤ i → i ≤ (n : ℤ) → f i = true) → f ((n : ℤ)+1) = false →
      let run := fun t : ℕ => Nat.rec (motive := fun _ => Option Z)
        (some (14,0,f)) (fun _ z => z.bind tick) t
      let s : Fin 18 := if n = 1 then 4 else if n.Prime then 14 else 2
      let h : ℕ := if n = 1 then 2 else if n.Prime then n+2 else n-n/n.minFac+2
      let g := fun i : ℤ => if i = 0 then false else
        if n.Prime ∧ i = (n : ℤ)+1 then w else f i
      ∃ t : ℕ, 0 < t ∧ t ≤ 16*(n+1)^3 ∧ run t = some (s,(h : ℤ),g) ∧
        ∀ j : ℕ, j < t → ∃ z : Z, run j = some z ∧
          0 ≤ z.2.1 ∧ z.2.1 ≤ (n : ℤ)+1 ∧
          (z.1 = 2 → z.2.2 z.2.1 = false) ∧
          (z.1 = 14 → j = 0)) := by
  classical
  intro w T a r0f r0t r1f r1t r2f r3f r3t _ r4t r5f r5t r6f r6t r7f r7t r8f r8t r9t r10f r10t r11f r11t r12f r12t r13f r13t r14t
  intro tapeState tick n f hn hf hz iter s h g
  have rules : Rules T w := ⟨r0f,r0t,r1f,r1t,r2f,r3f,r3t,r4t,r5f,r5t,r6f,r6t,r7f,r7t,r8f,r8t,r9t,r10f,r10t,r11f,r11t,r12f,r12t,r13f,r13t,r14t⟩
  have hu : size (first n) = n+2 := by
    simp only [size,first,lenO,List.length_cons,List.length_nil]
    omega
  have hstep : run T (14,0,f) 1 = some (embed f (first n)) := by
    have p := goR rules.r14t f [] (O n [false])
    rw [show true :: O n [false] = O (n+1) [false] by rfl,tapeStart f n hf hz] at p
    exact p
  obtain ⟨t,ht,he,hs⟩ := (rules.route n hn).realize f hu
  have bound : 1 ≤ 16*(n+1)^3 := by
    nlinarith [Nat.zero_le (n^3), Nat.zero_le (n^2)]
  refine ⟨1+t,by omega,by omega,?_,?_⟩
  · exact (addRun hstep t).trans (he.trans (congrArg some (tapeEnd w f n hf hz hn)))
  · intro j hj
    cases j with
    | zero =>
      exact ⟨(14,0,f),rfl,le_rfl,by change (0:ℤ) ≤ (n:ℤ)+1; omega,fun g => False.elim ((by decide : (14 : Q) ≠ 2) g),
        fun _ => rfl⟩
    | succ j =>
      obtain ⟨z,hz',hl,hr,h2,h14⟩ := hs j (by omega)
      refine ⟨z,?_,hl,hr,h2,fun heq => (h14 heq).elim⟩
      exact (show run T (14,0,f) (j+1) = some z by
        rw [Nat.add_comm j 1,addRun hstep]
        exact hz')
