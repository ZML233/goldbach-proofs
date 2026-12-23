-- Independently formalized kernel-checked sharp residue-block certificate
-- inspired by the finite surplus counter of SatoriYoukai (Apache 2.0).

namespace Conjectures.Collatz

private def cStep (s : Nat × Nat × Nat) : Nat × Nat × Nat :=
  if s.1 = 1 then s
  else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2)
  else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1)

private def cRec (f : Nat) (s : Nat × Nat × Nat) : Nat × Nat × Nat :=
  Nat.rec (motive := fun _ => Nat × Nat × Nat) s (fun _ y => cStep y) f

private theorem cRec_step (f : Nat) (s : Nat × Nat × Nat) :
    cRec f (cStep s) = cStep (cRec f s) := by
  induction f with
  | zero => rfl
  | succ k ih => exact congrArg cStep ih

private theorem cRec_succ (f : Nat) (s : Nat × Nat × Nat) :
    cRec (f + 1) s = cRec f (cStep s) :=
  (cRec_step f s).symm

private theorem cRec_one (f e u : Nat) : cRec f (1, e, u) = (1, e, u) := by
  induction f with
  | zero => rfl
  | succ k ih =>
    change cStep (cRec k (1, e, u)) = (1, e, u)
    rw [ih]
    rfl

private theorem cStep_even (n e u : Nat) (h1 : n ≠ 1) (h2 : n % 2 = 0) :
    cStep (n, e, u) = (n / 2, e + 1, u) := by
  simp [cStep, h1, h2]

private theorem cStep_odd (n e u : Nat) (h1 : n ≠ 1) (h2 : n % 2 ≠ 0) :
    cStep (n, e, u) = ((3 * n + 1) / 2, e + 1, u + 1) := by
  simp [cStep, h1, h2]

private theorem cStep_three (n e u : Nat) (hn : 8 ≤ n) :
    cStep (cStep (cStep (n, e, u))) =
      let q := n / 8
      match n % 8 with
      | 0 => (q, e + 3, u)
      | 1 => (9 * q + 2, e + 3, u + 2)
      | 2 => (3 * q + 1, e + 3, u + 1)
      | 3 => (9 * q + 4, e + 3, u + 2)
      | 4 => (3 * q + 2, e + 3, u + 1)
      | 5 => (3 * q + 2, e + 3, u + 1)
      | 6 => (9 * q + 8, e + 3, u + 2)
      | _ => (27 * q + 26, e + 3, u + 3) := by
  have hdiv : n = 8 * (n / 8) + n % 8 := (Nat.div_add_mod n 8).symm
  have hq : 1 ≤ n / 8 := by omega
  have hr : n % 8 < 8 := Nat.mod_lt n (by omega)
  dsimp only
  generalize n / 8 = q at hdiv hq ⊢
  generalize n % 8 = r at hdiv hr ⊢
  subst hdiv
  match r with
  | 0 =>
    rw [cStep_even (8 * q + 0) e u (by omega) (by omega), show (8 * q + 0) / 2 = 4 * q by omega]
    rw [cStep_even (4 * q) (e + 1) u (by omega) (by omega), show (4 * q) / 2 = 2 * q by omega]
    rw [cStep_even (2 * q) (e + 1 + 1) u (by omega) (by omega), show (2 * q) / 2 = q by omega]; rfl
  | 1 =>
    rw [cStep_odd (8 * q + 1) e u (by omega) (by omega), show (3 * (8 * q + 1) + 1) / 2 = 12 * q + 2 by omega]
    rw [cStep_even (12 * q + 2) (e + 1) (u + 1) (by omega) (by omega), show (12 * q + 2) / 2 = 6 * q + 1 by omega]
    rw [cStep_odd (6 * q + 1) (e + 1 + 1) (u + 1) (by omega) (by omega), show (3 * (6 * q + 1) + 1) / 2 = 9 * q + 2 by omega]; rfl
  | 2 =>
    rw [cStep_even (8 * q + 2) e u (by omega) (by omega), show (8 * q + 2) / 2 = 4 * q + 1 by omega]
    rw [cStep_odd (4 * q + 1) (e + 1) u (by omega) (by omega), show (3 * (4 * q + 1) + 1) / 2 = 6 * q + 2 by omega]
    rw [cStep_even (6 * q + 2) (e + 1 + 1) (u + 1) (by omega) (by omega), show (6 * q + 2) / 2 = 3 * q + 1 by omega]; rfl
  | 3 =>
    rw [cStep_odd (8 * q + 3) e u (by omega) (by omega), show (3 * (8 * q + 3) + 1) / 2 = 12 * q + 5 by omega]
    rw [cStep_odd (12 * q + 5) (e + 1) (u + 1) (by omega) (by omega), show (3 * (12 * q + 5) + 1) / 2 = 18 * q + 8 by omega]
    rw [cStep_even (18 * q + 8) (e + 1 + 1) (u + 1 + 1) (by omega) (by omega), show (18 * q + 8) / 2 = 9 * q + 4 by omega]; rfl
  | 4 =>
    rw [cStep_even (8 * q + 4) e u (by omega) (by omega), show (8 * q + 4) / 2 = 4 * q + 2 by omega]
    rw [cStep_even (4 * q + 2) (e + 1) u (by omega) (by omega), show (4 * q + 2) / 2 = 2 * q + 1 by omega]
    rw [cStep_odd (2 * q + 1) (e + 1 + 1) u (by omega) (by omega), show (3 * (2 * q + 1) + 1) / 2 = 3 * q + 2 by omega]; rfl
  | 5 =>
    rw [cStep_odd (8 * q + 5) e u (by omega) (by omega), show (3 * (8 * q + 5) + 1) / 2 = 12 * q + 8 by omega]
    rw [cStep_even (12 * q + 8) (e + 1) (u + 1) (by omega) (by omega), show (12 * q + 8) / 2 = 6 * q + 4 by omega]
    rw [cStep_even (6 * q + 4) (e + 1 + 1) (u + 1) (by omega) (by omega), show (6 * q + 4) / 2 = 3 * q + 2 by omega]; rfl
  | 6 =>
    rw [cStep_even (8 * q + 6) e u (by omega) (by omega), show (8 * q + 6) / 2 = 4 * q + 3 by omega]
    rw [cStep_odd (4 * q + 3) (e + 1) u (by omega) (by omega), show (3 * (4 * q + 3) + 1) / 2 = 6 * q + 5 by omega]
    rw [cStep_odd (6 * q + 5) (e + 1 + 1) (u + 1) (by omega) (by omega), show (3 * (6 * q + 5) + 1) / 2 = 9 * q + 8 by omega]; rfl
  | 7 =>
    rw [cStep_odd (8 * q + 7) e u (by omega) (by omega), show (3 * (8 * q + 7) + 1) / 2 = 12 * q + 11 by omega]
    rw [cStep_odd (12 * q + 11) (e + 1) (u + 1) (by omega) (by omega), show (3 * (12 * q + 11) + 1) / 2 = 18 * q + 17 by omega]
    rw [cStep_odd (18 * q + 17) (e + 1 + 1) (u + 1 + 1) (by omega) (by omega), show (3 * (18 * q + 17) + 1) / 2 = 27 * q + 26 by omega]; rfl
  | _ + 8 => omega

private def runFast (f n e u : Nat) : Nat × Nat × Nat :=
  match f with
  | 0 => (n, e, u)
  | f + 1 =>
    if n = 1 then (1, e, u)
    else if 8 ≤ n ∧ 2 ≤ f then
      let q := n / 8
      match n % 8 with
      | 0 => runFast (f - 2) q (e + 3) u
      | 1 => runFast (f - 2) (9 * q + 2) (e + 3) (u + 2)
      | 2 => runFast (f - 2) (3 * q + 1) (e + 3) (u + 1)
      | 3 => runFast (f - 2) (9 * q + 4) (e + 3) (u + 2)
      | 4 => runFast (f - 2) (3 * q + 2) (e + 3) (u + 1)
      | 5 => runFast (f - 2) (3 * q + 2) (e + 3) (u + 1)
      | 6 => runFast (f - 2) (9 * q + 8) (e + 3) (u + 2)
      | _ => runFast (f - 2) (27 * q + 26) (e + 3) (u + 3)
    else if n % 2 = 0 then runFast f (n / 2) (e + 1) u
    else runFast f ((3 * n + 1) / 2) (e + 1) (u + 1)
termination_by f

private theorem cRec_eq_runFast (f n e u : Nat) :
    cRec f (n, e, u) = runFast f n e u := by
  cases f with
  | zero =>
    unfold runFast
    rfl
  | succ f =>
    unfold runFast
    by_cases h1 : n = 1
    · subst h1
      simp [cRec_one]
    · simp only [h1, ↓reduceIte]
      by_cases h3 : 8 ≤ n ∧ 2 ≤ f
      · simp only [h3]
        have hf3 : f + 1 = (f - 2) + 3 := by omega
        rw [hf3, cRec_succ, cRec_succ, cRec_succ, cStep_three n e u h3.1]
        cases n % 8 with
        | zero => exact cRec_eq_runFast (f - 2) _ _ _
        | succ r =>
          match r with
          | 0 => exact cRec_eq_runFast (f - 2) _ _ _
          | 1 => exact cRec_eq_runFast (f - 2) _ _ _
          | 2 => exact cRec_eq_runFast (f - 2) _ _ _
          | 3 => exact cRec_eq_runFast (f - 2) _ _ _
          | 4 => exact cRec_eq_runFast (f - 2) _ _ _
          | 5 => exact cRec_eq_runFast (f - 2) _ _ _
          | _ + 6 => exact cRec_eq_runFast (f - 2) _ _ _
      · simp only [h3, ↓reduceIte]
        rw [cRec_succ]
        by_cases h2 : n % 2 = 0
        · simp only [cStep, h1, h2, ↓reduceIte]
          exact cRec_eq_runFast f _ _ _
        · simp only [cStep, h1, h2, ↓reduceIte]
          exact cRec_eq_runFast f _ _ _
termination_by f

private theorem rec_eq_runFast (f n : Nat) :
    Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0)
      (fun _ s => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1)) f =
    runFast f n 0 0 :=
  cRec_eq_runFast f n 0 0

private def fastPow (b n : Nat) : Nat :=
  match n with
  | 0 => 1
  | n + 1 =>
    let half := fastPow b ((n + 1) / 2)
    if (n + 1) % 2 = 0 then half * half else half * half * b
termination_by n

private theorem fastPow_eq (b n : Nat) : fastPow b n = b ^ n := by
  cases n with
  | zero =>
    unfold fastPow
    rfl
  | succ n =>
    unfold fastPow
    rw [fastPow_eq b ((n + 1) / 2)]
    by_cases hpar : (n + 1) % 2 = 0
    · simp only [hpar, ↓reduceIte]
      rw [← Nat.pow_add]
      have hsum : (n + 1) / 2 + (n + 1) / 2 = n + 1 := by omega
      rw [hsum]
    · simp only [hpar, ↓reduceIte]
      rw [← Nat.pow_add, ← Nat.pow_succ]
      exact congrArg (b ^ ·) (by omega)
termination_by n

private def rbCheckOne (emax cR cL n : Nat) : Bool :=
  let r := runFast 500 n 0 0
  decide (r.1 = 1) &&
  decide (r.2.1 ≤ emax) &&
  decide (fastPow 2 r.2.1 * cR ≤ cL * (fastPow 3 r.2.2 * n))

private def rbChunkGo (emax cR cL : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | k + 1, n => rbCheckOne emax cR cL n && rbChunkGo emax cR cL k (n + 1)

private def rbChunk (emax estar ustar nstar k start : Nat) : Bool :=
  rbChunkGo emax (fastPow 3 ustar * nstar) (fastPow 2 estar) k start

private theorem rbChunkGo_spec (emax cR cL : Nat) :
    ∀ k start : Nat, rbChunkGo emax cR cL k start = true →
      ∀ n : Nat, start ≤ n → n < start + k →
        let r := runFast 500 n 0 0
        r.1 = 1 ∧ r.2.1 ≤ emax ∧ 2 ^ r.2.1 * cR ≤ cL * (3 ^ r.2.2 * n) := by
  intro k
  induction k with
  | zero =>
    intro start _ n h1 h2
    omega
  | succ k ih =>
    intro start hgo n hlo hhi
    dsimp only [rbChunkGo] at hgo
    rw [Bool.and_eq_true] at hgo
    by_cases heq : n = start
    · subst heq
      have hchk := hgo.1
      dsimp only [rbCheckOne] at hchk
      rw [Bool.and_eq_true, Bool.and_eq_true] at hchk
      refine ⟨of_decide_eq_true hchk.1.1, of_decide_eq_true hchk.1.2, ?_⟩
      have hineq := of_decide_eq_true hchk.2
      rwa [fastPow_eq, fastPow_eq] at hineq
    · exact ih (start + 1) hgo.2 n (by omega) (by omega)

private theorem rbChunk_spec (emax estar ustar nstar k start : Nat)
    (h : rbChunk emax estar ustar nstar k start = true) :
    ∀ n : Nat, start ≤ n → n < start + k →
      let r := runFast 500 n 0 0
      r.1 = 1 ∧ r.2.1 ≤ emax ∧ 2 ^ r.2.1 * (3 ^ ustar * nstar) ≤ 2 ^ estar * (3 ^ r.2.2 * n) := by
  have h1 := rbChunkGo_spec emax (fastPow 3 ustar * nstar) (fastPow 2 estar) k start h
  intro n hlo hhi
  have h2 := h1 n hlo hhi
  rwa [fastPow_eq, fastPow_eq] at h2

set_option maxHeartbeats 4000000 in
theorem ResidueBlock0022Sharp :
by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1)
        let run := fun n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) 500
        run 94057 = (1, 85, 43) ∧ (run 91463).2.1 = 210 ∧
        (∀ n : Nat, 90113 ≤ n → n ≤ 94208 → (run n).1 = 1 ∧ (run n).2.1 ≤ 210 ∧ 2 ^ (run n).2.1 * (3 ^ 43 * 94057) ≤ 2 ^ 85 * (3 ^ (run n).2.2 * n)) := by
  dsimp only
  simp only [rec_eq_runFast]
  have hc0 : rbChunk 210 85 43 94057 128 90113 = true := by decide +kernel
  have hc1 : rbChunk 210 85 43 94057 128 90241 = true := by decide +kernel
  have hc2 : rbChunk 210 85 43 94057 128 90369 = true := by decide +kernel
  have hc3 : rbChunk 210 85 43 94057 128 90497 = true := by decide +kernel
  have hc4 : rbChunk 210 85 43 94057 128 90625 = true := by decide +kernel
  have hc5 : rbChunk 210 85 43 94057 128 90753 = true := by decide +kernel
  have hc6 : rbChunk 210 85 43 94057 128 90881 = true := by decide +kernel
  have hc7 : rbChunk 210 85 43 94057 128 91009 = true := by decide +kernel
  have hc8 : rbChunk 210 85 43 94057 128 91137 = true := by decide +kernel
  have hc9 : rbChunk 210 85 43 94057 128 91265 = true := by decide +kernel
  have hc10 : rbChunk 210 85 43 94057 128 91393 = true := by decide +kernel
  have hc11 : rbChunk 210 85 43 94057 128 91521 = true := by decide +kernel
  have hc12 : rbChunk 210 85 43 94057 128 91649 = true := by decide +kernel
  have hc13 : rbChunk 210 85 43 94057 128 91777 = true := by decide +kernel
  have hc14 : rbChunk 210 85 43 94057 128 91905 = true := by decide +kernel
  have hc15 : rbChunk 210 85 43 94057 128 92033 = true := by decide +kernel
  have hc16 : rbChunk 210 85 43 94057 128 92161 = true := by decide +kernel
  have hc17 : rbChunk 210 85 43 94057 128 92289 = true := by decide +kernel
  have hc18 : rbChunk 210 85 43 94057 128 92417 = true := by decide +kernel
  have hc19 : rbChunk 210 85 43 94057 128 92545 = true := by decide +kernel
  have hc20 : rbChunk 210 85 43 94057 128 92673 = true := by decide +kernel
  have hc21 : rbChunk 210 85 43 94057 128 92801 = true := by decide +kernel
  have hc22 : rbChunk 210 85 43 94057 128 92929 = true := by decide +kernel
  have hc23 : rbChunk 210 85 43 94057 128 93057 = true := by decide +kernel
  have hc24 : rbChunk 210 85 43 94057 128 93185 = true := by decide +kernel
  have hc25 : rbChunk 210 85 43 94057 128 93313 = true := by decide +kernel
  have hc26 : rbChunk 210 85 43 94057 128 93441 = true := by decide +kernel
  have hc27 : rbChunk 210 85 43 94057 128 93569 = true := by decide +kernel
  have hc28 : rbChunk 210 85 43 94057 128 93697 = true := by decide +kernel
  have hc29 : rbChunk 210 85 43 94057 128 93825 = true := by decide +kernel
  have hc30 : rbChunk 210 85 43 94057 128 93953 = true := by decide +kernel
  have hc31 : rbChunk 210 85 43 94057 128 94081 = true := by decide +kernel
  have hsp0 := rbChunk_spec 210 85 43 94057 128 90113 hc0
  have hsp1 := rbChunk_spec 210 85 43 94057 128 90241 hc1
  have hsp2 := rbChunk_spec 210 85 43 94057 128 90369 hc2
  have hsp3 := rbChunk_spec 210 85 43 94057 128 90497 hc3
  have hsp4 := rbChunk_spec 210 85 43 94057 128 90625 hc4
  have hsp5 := rbChunk_spec 210 85 43 94057 128 90753 hc5
  have hsp6 := rbChunk_spec 210 85 43 94057 128 90881 hc6
  have hsp7 := rbChunk_spec 210 85 43 94057 128 91009 hc7
  have hsp8 := rbChunk_spec 210 85 43 94057 128 91137 hc8
  have hsp9 := rbChunk_spec 210 85 43 94057 128 91265 hc9
  have hsp10 := rbChunk_spec 210 85 43 94057 128 91393 hc10
  have hsp11 := rbChunk_spec 210 85 43 94057 128 91521 hc11
  have hsp12 := rbChunk_spec 210 85 43 94057 128 91649 hc12
  have hsp13 := rbChunk_spec 210 85 43 94057 128 91777 hc13
  have hsp14 := rbChunk_spec 210 85 43 94057 128 91905 hc14
  have hsp15 := rbChunk_spec 210 85 43 94057 128 92033 hc15
  have hsp16 := rbChunk_spec 210 85 43 94057 128 92161 hc16
  have hsp17 := rbChunk_spec 210 85 43 94057 128 92289 hc17
  have hsp18 := rbChunk_spec 210 85 43 94057 128 92417 hc18
  have hsp19 := rbChunk_spec 210 85 43 94057 128 92545 hc19
  have hsp20 := rbChunk_spec 210 85 43 94057 128 92673 hc20
  have hsp21 := rbChunk_spec 210 85 43 94057 128 92801 hc21
  have hsp22 := rbChunk_spec 210 85 43 94057 128 92929 hc22
  have hsp23 := rbChunk_spec 210 85 43 94057 128 93057 hc23
  have hsp24 := rbChunk_spec 210 85 43 94057 128 93185 hc24
  have hsp25 := rbChunk_spec 210 85 43 94057 128 93313 hc25
  have hsp26 := rbChunk_spec 210 85 43 94057 128 93441 hc26
  have hsp27 := rbChunk_spec 210 85 43 94057 128 93569 hc27
  have hsp28 := rbChunk_spec 210 85 43 94057 128 93697 hc28
  have hsp29 := rbChunk_spec 210 85 43 94057 128 93825 hc29
  have hsp30 := rbChunk_spec 210 85 43 94057 128 93953 hc30
  have hsp31 := rbChunk_spec 210 85 43 94057 128 94081 hc31
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro n hlo hhi
    if h : n < 92161 then
      if h : n < 91137 then
        if h : n < 90625 then
          if h : n < 90369 then
            if h : n < 90241 then
              exact hsp0 n (by omega) (by omega)
            else
              exact hsp1 n (by omega) (by omega)
          else
            if h : n < 90497 then
              exact hsp2 n (by omega) (by omega)
            else
              exact hsp3 n (by omega) (by omega)
        else
          if h : n < 90881 then
            if h : n < 90753 then
              exact hsp4 n (by omega) (by omega)
            else
              exact hsp5 n (by omega) (by omega)
          else
            if h : n < 91009 then
              exact hsp6 n (by omega) (by omega)
            else
              exact hsp7 n (by omega) (by omega)
      else
        if h : n < 91649 then
          if h : n < 91393 then
            if h : n < 91265 then
              exact hsp8 n (by omega) (by omega)
            else
              exact hsp9 n (by omega) (by omega)
          else
            if h : n < 91521 then
              exact hsp10 n (by omega) (by omega)
            else
              exact hsp11 n (by omega) (by omega)
        else
          if h : n < 91905 then
            if h : n < 91777 then
              exact hsp12 n (by omega) (by omega)
            else
              exact hsp13 n (by omega) (by omega)
          else
            if h : n < 92033 then
              exact hsp14 n (by omega) (by omega)
            else
              exact hsp15 n (by omega) (by omega)
    else
      if h : n < 93185 then
        if h : n < 92673 then
          if h : n < 92417 then
            if h : n < 92289 then
              exact hsp16 n (by omega) (by omega)
            else
              exact hsp17 n (by omega) (by omega)
          else
            if h : n < 92545 then
              exact hsp18 n (by omega) (by omega)
            else
              exact hsp19 n (by omega) (by omega)
        else
          if h : n < 92929 then
            if h : n < 92801 then
              exact hsp20 n (by omega) (by omega)
            else
              exact hsp21 n (by omega) (by omega)
          else
            if h : n < 93057 then
              exact hsp22 n (by omega) (by omega)
            else
              exact hsp23 n (by omega) (by omega)
      else
        if h : n < 93697 then
          if h : n < 93441 then
            if h : n < 93313 then
              exact hsp24 n (by omega) (by omega)
            else
              exact hsp25 n (by omega) (by omega)
          else
            if h : n < 93569 then
              exact hsp26 n (by omega) (by omega)
            else
              exact hsp27 n (by omega) (by omega)
        else
          if h : n < 93953 then
            if h : n < 93825 then
              exact hsp28 n (by omega) (by omega)
            else
              exact hsp29 n (by omega) (by omega)
          else
            if h : n < 94081 then
              exact hsp30 n (by omega) (by omega)
            else
              exact hsp31 n (by omega) (by omega)

end Conjectures.Collatz
