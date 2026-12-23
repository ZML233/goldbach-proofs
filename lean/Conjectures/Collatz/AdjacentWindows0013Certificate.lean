-- Independent kernel-verified finite certificate for L-collatz-adjacent-windows-0013-certificate.
-- Ordinary stopping-time convention credited to SatoriYoukai / Lu (collatz-step-differences-lean4).

namespace CollatzAdj_0013certificate

def cStep (s : Nat × Nat × Nat) : Nat × Nat × Nat :=
  if s.1 = 1 then s
  else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2)
  else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1)

def cRec (f : Nat) (s : Nat × Nat × Nat) : Nat × Nat × Nat :=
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
      simp only [cStep, show 8 * q + 0 ≠ 1 by omega, show (8 * q + 0) % 2 = 0 by omega, ↓reduceIte,
        show (8 * q + 0) / 2 = 4 * q by omega, show 4 * q ≠ 1 by omega, show (4 * q) % 2 = 0 by omega,
        show (4 * q) / 2 = 2 * q by omega, show 2 * q ≠ 1 by omega, show (2 * q) % 2 = 0 by omega,
        show (2 * q) / 2 = q by omega]
  | 1 =>
      simp only [cStep, show 8 * q + 1 ≠ 1 by omega, show (8 * q + 1) % 2 ≠ 0 by omega, ↓reduceIte,
        show (3 * (8 * q + 1) + 1) / 2 = 12 * q + 2 by omega, show 12 * q + 2 ≠ 1 by omega,
        show (12 * q + 2) % 2 = 0 by omega, show (12 * q + 2) / 2 = 6 * q + 1 by omega,
        show 6 * q + 1 ≠ 1 by omega, show (6 * q + 1) % 2 ≠ 0 by omega,
        show (3 * (6 * q + 1) + 1) / 2 = 9 * q + 2 by omega]
  | 2 =>
      simp only [cStep, show 8 * q + 2 ≠ 1 by omega, show (8 * q + 2) % 2 = 0 by omega, ↓reduceIte,
        show (8 * q + 2) / 2 = 4 * q + 1 by omega, show 4 * q + 1 ≠ 1 by omega,
        show (4 * q + 1) % 2 ≠ 0 by omega, show (3 * (4 * q + 1) + 1) / 2 = 6 * q + 2 by omega,
        show 6 * q + 2 ≠ 1 by omega, show (6 * q + 2) % 2 = 0 by omega,
        show (6 * q + 2) / 2 = 3 * q + 1 by omega]
  | 3 =>
      simp only [cStep, show 8 * q + 3 ≠ 1 by omega, show (8 * q + 3) % 2 ≠ 0 by omega, ↓reduceIte,
        show (3 * (8 * q + 3) + 1) / 2 = 12 * q + 5 by omega, show 12 * q + 5 ≠ 1 by omega,
        show (12 * q + 5) % 2 ≠ 0 by omega, show (3 * (12 * q + 5) + 1) / 2 = 18 * q + 8 by omega,
        show 18 * q + 8 ≠ 1 by omega, show (18 * q + 8) % 2 = 0 by omega,
        show (18 * q + 8) / 2 = 9 * q + 4 by omega]
  | 4 =>
      simp only [cStep, show 8 * q + 4 ≠ 1 by omega, show (8 * q + 4) % 2 = 0 by omega, ↓reduceIte,
        show (8 * q + 4) / 2 = 4 * q + 2 by omega, show 4 * q + 2 ≠ 1 by omega,
        show (4 * q + 2) % 2 = 0 by omega, show (4 * q + 2) / 2 = 2 * q + 1 by omega,
        show 2 * q + 1 ≠ 1 by omega, show (2 * q + 1) % 2 ≠ 0 by omega,
        show (3 * (2 * q + 1) + 1) / 2 = 3 * q + 2 by omega]
  | 5 =>
      simp only [cStep, show 8 * q + 5 ≠ 1 by omega, show (8 * q + 5) % 2 ≠ 0 by omega, ↓reduceIte,
        show (3 * (8 * q + 5) + 1) / 2 = 12 * q + 8 by omega, show 12 * q + 8 ≠ 1 by omega,
        show (12 * q + 8) % 2 = 0 by omega, show (12 * q + 8) / 2 = 6 * q + 4 by omega,
        show 6 * q + 4 ≠ 1 by omega, show (6 * q + 4) % 2 = 0 by omega,
        show (6 * q + 4) / 2 = 3 * q + 2 by omega]
  | 6 =>
      simp only [cStep, show 8 * q + 6 ≠ 1 by omega, show (8 * q + 6) % 2 = 0 by omega, ↓reduceIte,
        show (8 * q + 6) / 2 = 4 * q + 3 by omega, show 4 * q + 3 ≠ 1 by omega,
        show (4 * q + 3) % 2 ≠ 0 by omega, show (3 * (4 * q + 3) + 1) / 2 = 6 * q + 5 by omega,
        show 6 * q + 5 ≠ 1 by omega, show (6 * q + 5) % 2 ≠ 0 by omega,
        show (3 * (6 * q + 5) + 1) / 2 = 9 * q + 8 by omega]
  | 7 =>
      simp only [cStep, show 8 * q + 7 ≠ 1 by omega, show (8 * q + 7) % 2 ≠ 0 by omega, ↓reduceIte,
        show (3 * (8 * q + 7) + 1) / 2 = 12 * q + 11 by omega, show 12 * q + 11 ≠ 1 by omega,
        show (12 * q + 11) % 2 ≠ 0 by omega, show (3 * (12 * q + 11) + 1) / 2 = 18 * q + 17 by omega,
        show 18 * q + 17 ≠ 1 by omega, show (18 * q + 17) % 2 ≠ 0 by omega,
        show (3 * (18 * q + 17) + 1) / 2 = 27 * q + 26 by omega]
  | r + 8 => omega

def runFast (f n e u : Nat) : Nat × Nat × Nat :=
  if n = 1 then (1, e, u)
  else match f with
  | 0 => (n, e, u)
  | f' + 1 =>
      if h3 : 3 ≤ f' + 1 ∧ 8 ≤ n then
        let q := n / 8
        match n % 8 with
        | 0 => runFast (f' - 2) q (e + 3) u
        | 1 => runFast (f' - 2) (9 * q + 2) (e + 3) (u + 2)
        | 2 => runFast (f' - 2) (3 * q + 1) (e + 3) (u + 1)
        | 3 => runFast (f' - 2) (9 * q + 4) (e + 3) (u + 2)
        | 4 => runFast (f' - 2) (3 * q + 2) (e + 3) (u + 1)
        | 5 => runFast (f' - 2) (3 * q + 2) (e + 3) (u + 1)
        | 6 => runFast (f' - 2) (9 * q + 8) (e + 3) (u + 2)
        | _ => runFast (f' - 2) (27 * q + 26) (e + 3) (u + 3)
      else if n % 2 = 0 then runFast f' (n / 2) (e + 1) u
      else runFast f' ((3 * n + 1) / 2) (e + 1) (u + 1)
termination_by f

theorem cRec_eq_runFast (f n e u : Nat) : cRec f (n, e, u) = runFast f n e u := by
  unfold runFast
  by_cases h1 : n = 1
  · subst h1
    simp only [↓reduceIte]
    exact cRec_one f e u
  · simp only [h1, ↓reduceIte]
    cases f with
    | zero => rfl
    | succ f' =>
        by_cases h3 : 3 ≤ f' + 1 ∧ 8 ≤ n
        · simp only [h3]
          have hf : f' + 1 = (f' - 2) + 3 := by omega
          rw [hf, cRec_succ, cRec_succ, cRec_succ, cStep_three n e u h3.2]
          dsimp only
          split <;> exact cRec_eq_runFast (f' - 2) _ _ _
        · simp only [h3]
          rw [cRec_succ]
          by_cases h2 : n % 2 = 0
          · simp only [cStep, h1, h2, ↓reduceIte]
            exact cRec_eq_runFast f' _ _ _
          · simp only [cStep, h1, h2, ↓reduceIte]
            exact cRec_eq_runFast f' _ _ _
termination_by f

def fastH (fuel n : Nat) : Bool × Nat :=
  let r := runFast fuel n 0 0
  (decide (r.1 = 1), r.2.1 + r.2.2)

def segRange (off : Nat) : Nat → List Nat
  | 0 => []
  | k + 1 => segRange off k ++ [off + k]

theorem segRange_zero (n : Nat) : segRange 0 n = List.range n := by
  induction n with
  | zero => rfl
  | succ k ih =>
      rw [List.range_succ]
      simp [segRange, ih]

theorem segRange_add (off a b : Nat) :
    segRange off (a + b) = segRange off a ++ segRange (off + a) b := by
  induction b with
  | zero => simp [segRange]
  | succ k ih =>
      rw [Nat.add_succ]
      simp [segRange, ih, List.append_assoc, Nat.add_assoc]

theorem mem_segRange (off k i : Nat) :
    i ∈ segRange off k ↔ off ≤ i ∧ i < off + k := by
  induction k with
  | zero => simp [segRange]
  | succ k ih => simp [segRange, ih]; omega

-- Scan a contiguous interval [off, off + len) evaluating fastH ONCE per point!
-- Returns (allOk, eqCount, rightEndpointFastH)
def scanLoop (fuel up dn base : Nat) : Nat → Nat → Bool × Nat → Bool × Nat × (Bool × Nat)
  | 0, _cur, curH => (true, 0, curH)
  | len + 1, cur, curH =>
      let nxtH := fastH fuel (cur + 1)
      let okPair := curH.1 && nxtH.1 &&
        decide (nxtH.2 ≤ curH.2 + up) && decide (curH.2 ≤ nxtH.2 + dn)
      let eqPair := if curH.2 == nxtH.2 then 1 else 0
      let rest := scanLoop fuel up dn base len (cur + 1) nxtH
      (okPair && rest.1, eqPair + rest.2.1, rest.2.2)

def checkChunk (fuel up dn base off len : Nat) : Bool × Nat :=
  let r := scanLoop fuel up dn base len (base + off) (fastH fuel (base + off))
  (r.1, r.2.1)

private theorem scanLoop_spec (fuel up dn base len off : Nat) :
    let res := scanLoop fuel up dn base len (base + off) (fastH fuel (base + off))
    let H := fun n : Nat => (runFast fuel n 0 0).2.1 + (runFast fuel n 0 0).2.2
    (res.1 = true → ∀ i, off ≤ i → i < off + len →
      (runFast fuel (base + i) 0 0).1 = 1 ∧
      (runFast fuel (base + i + 1) 0 0).1 = 1 ∧
      H (base + i + 1) ≤ H (base + i) + up ∧
      H (base + i) ≤ H (base + i + 1) + dn) ∧
    ((segRange off len).filter (fun i => H (base + i) == H (base + i + 1))).length = res.2.1 := by
  induction len generalizing off with
  | zero =>
      dsimp only [scanLoop, segRange, List.filter, List.length]
      exact ⟨fun _ i h1 h2 => by omega, rfl⟩
  | succ len ih =>
      have hseg : segRange off (len + 1) = [off] ++ segRange (off + 1) len := by
        have h1 : len + 1 = 1 + len := Nat.add_comm len 1
        rw [h1, segRange_add]
        rfl
      have hih := ih (off + 1)
      have hadd : base + off + 1 = base + (off + 1) := by omega
      dsimp only [scanLoop]
      rw [hadd]
      constructor
      · intro hok i hi1 hi2
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
        obtain ⟨⟨⟨⟨hc1, hc2⟩, hup⟩, hdn⟩, hrest⟩ := hok
        by_cases heq : i = off
        · subst heq
          dsimp only [fastH] at hc1 hc2 hup hdn
          rw [← hadd] at hc2 hup hdn
          exact ⟨of_decide_eq_true hc1, of_decide_eq_true hc2, hup, hdn⟩
        · exact hih.1 hrest i (by omega) (by omega)
      · rw [hseg, List.filter_append, List.length_append, hih.2]
        dsimp only [List.filter, fastH]
        rw [← hadd]
        by_cases hbe : ((runFast fuel (base + off) 0 0).2.1 + (runFast fuel (base + off) 0 0).2.2 ==
          (runFast fuel (base + off + 1) 0 0).2.1 + (runFast fuel (base + off + 1) 0 0).2.2) = true
        · simp [hbe]
        · have hbf : ((runFast fuel (base + off) 0 0).2.1 + (runFast fuel (base + off) 0 0).2.2 ==
            (runFast fuel (base + off + 1) 0 0).2.1 + (runFast fuel (base + off + 1) 0 0).2.2) = false :=
            Bool.eq_false_iff.mpr hbe
          simp [hbf]

theorem checkChunk_spec (fuel up dn base off len cnt : Nat) (hok : checkChunk fuel up dn base off len = (true, cnt)) :
    let H := fun n : Nat => (runFast fuel n 0 0).2.1 + (runFast fuel n 0 0).2.2
    (∀ i, off ≤ i → i < off + len →
      (runFast fuel (base + i) 0 0).1 = 1 ∧
      (runFast fuel (base + i + 1) 0 0).1 = 1 ∧
      H (base + i + 1) ≤ H (base + i) + up ∧
      H (base + i) ≤ H (base + i + 1) + dn) ∧
    ((segRange off len).filter (fun i => H (base + i) == H (base + i + 1))).length = cnt := by
  have hs := scanLoop_spec fuel up dn base len off
  unfold checkChunk at hok
  injection hok with h1 h2
  exact ⟨hs.1 h1, hs.2.trans h2⟩

theorem combineChunks (fuel up dn base off len1 len2 cnt1 cnt2 : Nat)
    (h1 : (∀ i, off ≤ i → i < off + len1 →
        (runFast fuel (base + i) 0 0).1 = 1 ∧ (runFast fuel (base + i + 1) 0 0).1 = 1 ∧
        ((runFast fuel (base + i + 1) 0 0).2.1 + (runFast fuel (base + i + 1) 0 0).2.2) ≤
          ((runFast fuel (base + i) 0 0).2.1 + (runFast fuel (base + i) 0 0).2.2) + up ∧
        ((runFast fuel (base + i) 0 0).2.1 + (runFast fuel (base + i) 0 0).2.2) ≤
          ((runFast fuel (base + i + 1) 0 0).2.1 + (runFast fuel (base + i + 1) 0 0).2.2) + dn) ∧
      ((segRange off len1).filter (fun i =>
        ((runFast fuel (base + i) 0 0).2.1 + (runFast fuel (base + i) 0 0).2.2) ==
        ((runFast fuel (base + i + 1) 0 0).2.1 + (runFast fuel (base + i + 1) 0 0).2.2))).length = cnt1)
    (h2 : (∀ i, off + len1 ≤ i → i < off + len1 + len2 →
        (runFast fuel (base + i) 0 0).1 = 1 ∧ (runFast fuel (base + i + 1) 0 0).1 = 1 ∧
        ((runFast fuel (base + i + 1) 0 0).2.1 + (runFast fuel (base + i + 1) 0 0).2.2) ≤
          ((runFast fuel (base + i) 0 0).2.1 + (runFast fuel (base + i) 0 0).2.2) + up ∧
        ((runFast fuel (base + i) 0 0).2.1 + (runFast fuel (base + i) 0 0).2.2) ≤
          ((runFast fuel (base + i + 1) 0 0).2.1 + (runFast fuel (base + i + 1) 0 0).2.2) + dn) ∧
      ((segRange (off + len1) len2).filter (fun i =>
        ((runFast fuel (base + i) 0 0).2.1 + (runFast fuel (base + i) 0 0).2.2) ==
        ((runFast fuel (base + i + 1) 0 0).2.1 + (runFast fuel (base + i + 1) 0 0).2.2))).length = cnt2) :
    (∀ i, off ≤ i → i < off + (len1 + len2) →
        (runFast fuel (base + i) 0 0).1 = 1 ∧ (runFast fuel (base + i + 1) 0 0).1 = 1 ∧
        ((runFast fuel (base + i + 1) 0 0).2.1 + (runFast fuel (base + i + 1) 0 0).2.2) ≤
          ((runFast fuel (base + i) 0 0).2.1 + (runFast fuel (base + i) 0 0).2.2) + up ∧
        ((runFast fuel (base + i) 0 0).2.1 + (runFast fuel (base + i) 0 0).2.2) ≤
          ((runFast fuel (base + i + 1) 0 0).2.1 + (runFast fuel (base + i + 1) 0 0).2.2) + dn) ∧
      ((segRange off (len1 + len2)).filter (fun i =>
        ((runFast fuel (base + i) 0 0).2.1 + (runFast fuel (base + i) 0 0).2.2) ==
        ((runFast fuel (base + i + 1) 0 0).2.1 + (runFast fuel (base + i + 1) 0 0).2.2))).length = cnt1 + cnt2 := by
  constructor
  · intro i hi1 hi2
    by_cases hlt : i < off + len1
    · exact h1.1 i hi1 hlt
    · exact h2.1 i (by omega) (by omega)
  · rw [segRange_add, List.filter_append, List.length_append, h1.2, h2.2]

private theorem p0 : checkChunk 500 225 238 26625 0 512 = (true, 222) := by decide +kernel
private theorem p1 : checkChunk 500 225 238 26625 512 512 = (true, 235) := by decide +kernel
private theorem p2 : checkChunk 500 225 238 26625 1024 512 = (true, 224) := by decide +kernel
private theorem p3 : checkChunk 500 225 238 26625 1536 512 = (true, 244) := by decide +kernel

theorem all_chunks :
    (∀ i, 0 ≤ i → i < 0 + (1024 + 1024) →
        (runFast 500 (26625 + i) 0 0).1 = 1 ∧ (runFast 500 (26625 + i + 1) 0 0).1 = 1 ∧
        ((runFast 500 (26625 + i + 1) 0 0).2.1 + (runFast 500 (26625 + i + 1) 0 0).2.2) ≤
          ((runFast 500 (26625 + i) 0 0).2.1 + (runFast 500 (26625 + i) 0 0).2.2) + 225 ∧
        ((runFast 500 (26625 + i) 0 0).2.1 + (runFast 500 (26625 + i) 0 0).2.2) ≤
          ((runFast 500 (26625 + i + 1) 0 0).2.1 + (runFast 500 (26625 + i + 1) 0 0).2.2) + 238) ∧
      ((segRange 0 (1024 + 1024)).filter (fun i =>
        ((runFast 500 (26625 + i) 0 0).2.1 + (runFast 500 (26625 + i) 0 0).2.2) ==
        ((runFast 500 (26625 + i + 1) 0 0).2.1 + (runFast 500 (26625 + i + 1) 0 0).2.2))).length = (222 + 235) + (224 + 244) :=
  combineChunks 500 225 238 26625 0 1024 1024 (222 + 235) (224 + 244)
    (combineChunks 500 225 238 26625 0 512 512 222 235
      (checkChunk_spec 500 225 238 26625 0 512 222 p0)
      (checkChunk_spec 500 225 238 26625 512 512 235 p1))
    (combineChunks 500 225 238 26625 1024 512 512 224 244
      (checkChunk_spec 500 225 238 26625 1024 512 224 p2)
      (checkChunk_spec 500 225 238 26625 1536 512 244 p3))

theorem fast_eq_rec (f n : Nat) :
    Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0)
      (fun _ s => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1)) f =
    runFast f n 0 0 :=
  cRec_eq_runFast f n 0 0

end CollatzAdj_0013certificate

set_option maxHeartbeats 4000000 in
theorem Conjectures.Collatz.AdjacentWindows0013Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let H := fun n : Nat => (run 500 n).2.1 + (run 500 n).2.2; let A := fun n : Nat => H (n+1) ≤ H n + 225 ∧ H n ≤ H (n+1) + 238; (∀ n : Nat, 26625 ≤ n → n ≤ 28672 → (run 500 n).1 = 1 ∧ (run 500 (n+1)).1 = 1 ∧ A n) ∧ H 27135 = H 27136 + 238 ∧ H 27265 = H 27264 + 225 ∧ ((List.range 2048).filter (fun i => H (26625+i) == H (26625+i+1))).length = 925) := by
  dsimp only
  simp only [CollatzAdj_0013certificate.fast_eq_rec]
  have hall := CollatzAdj_0013certificate.all_chunks
  rw [CollatzAdj_0013certificate.segRange_zero] at hall
  refine ⟨?_, by decide +kernel, by decide +kernel, hall.2⟩
  intro n h1 h2
  have hi := hall.1 (n - 26625) (Nat.zero_le _) (by omega)
  have heq : 26625 + (n - 26625) = n := by omega
  rw [heq] at hi
  exact ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2⟩
