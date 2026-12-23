private def cstep (s : Nat × Nat × Nat) : Nat × Nat × Nat :=
  if s.1 = 1 then s
  else if Nat.mod s.1 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2)
  else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1)

private def citer (k : Nat) (s : Nat × Nat × Nat) : Nat × Nat × Nat :=
  Nat.rec (motive := fun _ => Nat × Nat × Nat) s (fun _ t => cstep t) k

private def forceNat {α : Sort _} (n : Nat) (k : Nat → α) : α :=
  match n with
  | 0 => k 0
  | m + 1 => k (m + 1)

private theorem forceNat_eq {α : Sort _} (n : Nat) (k : Nat → α) : forceNat n k = k n := by
  cases n
  · rfl
  · rfl

private def fstep (s : Nat × Nat × Nat) : Nat × Nat × Nat :=
  match s with
  | (x, t, o) =>
    match Nat.beq x 1 with
    | true => (1, t, o)
    | false =>
      match Nat.beq (Nat.mod x 2) 0 with
      | true =>
        forceNat (x / 2) fun nx =>
        forceNat (t + 1) fun nt =>
        (nx, nt, o)
      | false =>
        forceNat ((3 * x + 1) / 2) fun nx =>
        forceNat (t + 1) fun nt =>
        forceNat (o + 1) fun no =>
        (nx, nt, no)

private def fpow : Nat → Nat × Nat × Nat → Nat × Nat × Nat
  | 0, s => fstep s
  | k + 1, s =>
    match fpow k s with
    | (x, t, o) =>
      match Nat.beq x 1 with
      | true => (1, t, o)
      | false => fpow k (x, t, o)

private def fseq (k : Nat) (s : Nat × Nat × Nat) : Nat × Nat × Nat :=
  match s with
  | (x, t, o) =>
    match Nat.beq x 1 with
    | true => (1, t, o)
    | false => fpow k (x, t, o)

private def runFuel (n : Nat) : Nat × Nat × Nat :=
  fseq 8 (fseq 7 (fseq 6 (fseq 5 (fseq 4 (fseq 2 (n, 0, 0))))))

private theorem citer_add (a : Nat) : ∀ (b : Nat) (s : Nat × Nat × Nat),
    citer (a + b) s = citer b (citer a s)
  | 0, _ => rfl
  | b + 1, s => congrArg cstep (citer_add a b s)

private theorem citer_one : ∀ k t o : Nat, citer k (1, t, o) = (1, t, o)
  | 0, _, _ => rfl
  | k + 1, t, o => by
    change cstep (citer k (1, t, o)) = (1, t, o)
    rw [citer_one k t o]
    rfl

private theorem fstep_eq : ∀ s : Nat × Nat × Nat, fstep s = cstep s
  | (x, t, o) => by
    unfold fstep cstep
    dsimp only
    by_cases h1 : x = 1
    · subst h1
      rfl
    · have hb1 : Nat.beq x 1 = false := beq_false_of_ne h1
      rw [hb1]
      by_cases h2 : Nat.mod x 2 = 0
      · have hb2 : Nat.beq (Nat.mod x 2) 0 = true := beq_iff_eq.mpr h2
        rw [hb2]
        dsimp only
        rw [forceNat_eq, forceNat_eq]
        rw [if_neg h1, if_pos h2]
      · have hb2 : Nat.beq (Nat.mod x 2) 0 = false := beq_false_of_ne h2
        rw [hb2]
        dsimp only
        rw [forceNat_eq, forceNat_eq, forceNat_eq]
        rw [if_neg h1, if_neg h2]

private theorem fpow_eq : ∀ (k : Nat) (s : Nat × Nat × Nat), fpow k s = citer (2 ^ k) s
  | 0, s => fstep_eq s
  | k + 1, s => by
    unfold fpow
    rw [fpow_eq k s]
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
      rw [Nat.pow_succ]
      omega
    rw [hpow, citer_add]
    generalize citer (2 ^ k) s = s'
    cases s' with
    | mk x p =>
      cases p with
      | mk t o =>
        by_cases hx : x = 1
        · subst hx
          dsimp only
          rw [citer_one]
        · have hb : Nat.beq x 1 = false := beq_false_of_ne hx
          dsimp only
          rw [hb]
          dsimp only
          exact fpow_eq k (x, t, o)

private theorem fseq_eq (k : Nat) (s : Nat × Nat × Nat) : fseq k s = citer (2 ^ k) s := by
  cases s with
  | mk x p =>
    cases p with
    | mk t o =>
      unfold fseq
      by_cases hx : x = 1
      · subst hx
        dsimp only
        rw [citer_one]
      · have hb : Nat.beq x 1 = false := beq_false_of_ne hx
        dsimp only
        rw [hb]
        dsimp only
        exact fpow_eq k (x, t, o)

private theorem runFuel_eq (n : Nat) : runFuel n = citer 500 (n, 0, 0) := by
  unfold runFuel
  rw [fseq_eq 2, fseq_eq 4, fseq_eq 5, fseq_eq 6, fseq_eq 7, fseq_eq 8]
  rw [← citer_add, ← citer_add, ← citer_add, ← citer_add, ← citer_add]
  try exact congrArg (fun k => citer k (n, 0, 0)) (by decide)

private def fH (n : Nat) : Nat :=
  let s := runFuel n
  s.2.1 + s.2.2

private def okOne (n : Nat) : Bool :=
  let s0 := runFuel n
  let s1 := runFuel (n + 1)
  let h0 := s0.2.1 + s0.2.2
  let h1 := s1.2.1 + s1.2.2
  Nat.beq s0.1 1 && Nat.beq s1.1 1 && Nat.ble h1 (h0 + 287) && Nat.ble h0 (h1 + 287)

private theorem okOne_sound (n : Nat) (h : okOne n = true) :
    (runFuel n).1 = 1 ∧ (runFuel (n + 1)).1 = 1 ∧
    (fH (n + 1) ≤ fH n + 287 ∧ fH n ≤ fH (n + 1) + 287) := by
  unfold okOne at h
  dsimp only at h
  simp only [Bool.and_eq_true] at h
  exact ⟨Nat.eq_of_beq_eq_true h.1.1.1,
         Nat.eq_of_beq_eq_true h.1.1.2,
         Nat.le_of_ble_eq_true h.1.2,
         Nat.le_of_ble_eq_true h.2⟩

private def checkPow2 (f : Nat → Bool) : Nat → Nat → Bool
  | 0, a => f a
  | k + 1, a =>
    match checkPow2 f k a with
    | false => false
    | true => checkPow2 f k (a + 2 ^ k)

private theorem checkPow2_true (f : Nat → Bool) :
    ∀ (k a : Nat), checkPow2 f k a = true → ∀ n : Nat, a ≤ n → n < a + 2 ^ k → f n = true
  | 0, a, h, n, ha, hb => by
    have hn : n = a := by omega
    subst hn
    exact h
  | k + 1, a, h, n, ha, hb => by
    unfold checkPow2 at h
    cases h1 : checkPow2 f k a with
    | false =>
      rw [h1] at h
      contradiction
    | true =>
      rw [h1] at h
      by_cases hmid : n < a + 2 ^ k
      · exact checkPow2_true f k a h1 n ha hmid
      · have h2 : a + 2 ^ k ≤ n := Nat.le_of_not_lt hmid
        have h3 : n < (a + 2 ^ k) + 2 ^ k := by
          have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
            rw [Nat.pow_succ]
            omega
          omega
        exact checkPow2_true f k (a + 2 ^ k) h n h2 h3

private theorem mergeRange (f : Nat → Bool) (a b c : Nat)
    (h1 : ∀ n : Nat, a ≤ n → n < b → f n = true)
    (h2 : ∀ n : Nat, b ≤ n → n < c → f n = true)
    (n : Nat) (ha : a ≤ n) (hc : n < c) : f n = true := by
  by_cases h : n < b
  · exact h1 n ha h
  · exact h2 n (Nat.le_of_not_lt h) hc

private def cntPow2 (g : Nat → Bool) : Nat → Nat → Nat
  | 0, i => if g i then 1 else 0
  | k + 1, i => cntPow2 g k i + cntPow2 g k (i + 2 ^ k)

private theorem range_add_filter_len (g : Nat → Bool) (a b : Nat) :
    ((List.range (a + b)).filter g).length =
    ((List.range a).filter g).length + ((List.range b).filter (fun j => g (a + j))).length := by
  rw [List.range_add, List.filter_append, List.length_append, List.filter_map, List.length_map]
  rfl

private theorem cntPow2_eq (g : Nat → Bool) :
    ∀ (k base : Nat),
      ((List.range (2 ^ k)).filter (fun j => g (base + j))).length = cntPow2 g k base
  | 0, base => by
    have h1 : 2 ^ 0 = 1 := rfl
    rw [h1]
    change (List.filter (fun j => g (base + j)) [0]).length = if g base then 1 else 0
    have h0 : base + 0 = base := Nat.add_zero base
    unfold List.filter
    rw [h0]
    cases g base <;> rfl
  | k + 1, base => by
    have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
      rw [Nat.pow_succ]
      omega
    rw [hp, range_add_filter_len]
    unfold cntPow2
    have hleft := cntPow2_eq g k base
    have hright : ((List.range (2 ^ k)).filter (fun j => g (base + (2 ^ k + j)))).length =
        ((List.range (2 ^ k)).filter (fun j => g ((base + 2 ^ k) + j))).length := by
      congr 1
      apply List.filter_congr
      intro j _
      rw [Nat.add_assoc]
    rw [hleft, hright, cntPow2_eq g k (base + 2 ^ k)]

private def eqNext (i : Nat) : Bool :=
  fH (188417 + i) == fH (188417 + i + 1)
private theorem okBlk00 : checkPow2 okOne 7 188417 = true := by decide +kernel
private theorem okBlk01 : checkPow2 okOne 7 188545 = true := by decide +kernel
private theorem okBlk02 : checkPow2 okOne 7 188673 = true := by decide +kernel
private theorem okBlk03 : checkPow2 okOne 7 188801 = true := by decide +kernel
private theorem okBlk04 : checkPow2 okOne 7 188929 = true := by decide +kernel
private theorem okBlk05 : checkPow2 okOne 7 189057 = true := by decide +kernel
private theorem okBlk06 : checkPow2 okOne 7 189185 = true := by decide +kernel
private theorem okBlk07 : checkPow2 okOne 7 189313 = true := by decide +kernel
private theorem okBlk08 : checkPow2 okOne 7 189441 = true := by decide +kernel
private theorem okBlk09 : checkPow2 okOne 7 189569 = true := by decide +kernel
private theorem okBlk10 : checkPow2 okOne 7 189697 = true := by decide +kernel
private theorem okBlk11 : checkPow2 okOne 7 189825 = true := by decide +kernel
private theorem okBlk12 : checkPow2 okOne 7 189953 = true := by decide +kernel
private theorem okBlk13 : checkPow2 okOne 7 190081 = true := by decide +kernel
private theorem okBlk14 : checkPow2 okOne 7 190209 = true := by decide +kernel
private theorem okBlk15 : checkPow2 okOne 7 190337 = true := by decide +kernel
private theorem cntBlk00 : cntPow2 eqNext 7 0 = 60 := by decide +kernel
private theorem cntBlk01 : cntPow2 eqNext 7 128 = 71 := by decide +kernel
private theorem cntBlk02 : cntPow2 eqNext 7 256 = 67 := by decide +kernel
private theorem cntBlk03 : cntPow2 eqNext 7 384 = 68 := by decide +kernel
private theorem cntBlk04 : cntPow2 eqNext 7 512 = 70 := by decide +kernel
private theorem cntBlk05 : cntPow2 eqNext 7 640 = 55 := by decide +kernel
private theorem cntBlk06 : cntPow2 eqNext 7 768 = 61 := by decide +kernel
private theorem cntBlk07 : cntPow2 eqNext 7 896 = 64 := by decide +kernel
private theorem cntBlk08 : cntPow2 eqNext 7 1024 = 52 := by decide +kernel
private theorem cntBlk09 : cntPow2 eqNext 7 1152 = 55 := by decide +kernel
private theorem cntBlk10 : cntPow2 eqNext 7 1280 = 53 := by decide +kernel
private theorem cntBlk11 : cntPow2 eqNext 7 1408 = 64 := by decide +kernel
private theorem cntBlk12 : cntPow2 eqNext 7 1536 = 64 := by decide +kernel
private theorem cntBlk13 : cntPow2 eqNext 7 1664 = 60 := by decide +kernel
private theorem cntBlk14 : cntPow2 eqNext 7 1792 = 56 := by decide +kernel
private theorem cntBlk15 : cntPow2 eqNext 7 1920 = 65 := by decide +kernel

private theorem all_ok : ∀ n : Nat, 188417 ≤ n → n < 190465 → okOne n = true :=
  (mergeRange okOne 188417 189441 190465 (mergeRange okOne 188417 188929 189441 (mergeRange okOne 188417 188673 188929 (mergeRange okOne 188417 188545 188673 (checkPow2_true okOne 7 188417 okBlk00) (checkPow2_true okOne 7 188545 okBlk01)) (mergeRange okOne 188673 188801 188929 (checkPow2_true okOne 7 188673 okBlk02) (checkPow2_true okOne 7 188801 okBlk03))) (mergeRange okOne 188929 189185 189441 (mergeRange okOne 188929 189057 189185 (checkPow2_true okOne 7 188929 okBlk04) (checkPow2_true okOne 7 189057 okBlk05)) (mergeRange okOne 189185 189313 189441 (checkPow2_true okOne 7 189185 okBlk06) (checkPow2_true okOne 7 189313 okBlk07)))) (mergeRange okOne 189441 189953 190465 (mergeRange okOne 189441 189697 189953 (mergeRange okOne 189441 189569 189697 (checkPow2_true okOne 7 189441 okBlk08) (checkPow2_true okOne 7 189569 okBlk09)) (mergeRange okOne 189697 189825 189953 (checkPow2_true okOne 7 189697 okBlk10) (checkPow2_true okOne 7 189825 okBlk11))) (mergeRange okOne 189953 190209 190465 (mergeRange okOne 189953 190081 190209 (checkPow2_true okOne 7 189953 okBlk12) (checkPow2_true okOne 7 190081 okBlk13)) (mergeRange okOne 190209 190337 190465 (checkPow2_true okOne 7 190209 okBlk14) (checkPow2_true okOne 7 190337 okBlk15)))))

private theorem cnt_all : cntPow2 eqNext 11 0 = 985 := by
  have hexp : cntPow2 eqNext 11 0 =
      (((cntPow2 eqNext 7 0 + cntPow2 eqNext 7 128) + (cntPow2 eqNext 7 256 + cntPow2 eqNext 7 384)) +
       ((cntPow2 eqNext 7 512 + cntPow2 eqNext 7 640) + (cntPow2 eqNext 7 768 + cntPow2 eqNext 7 896))) +
      (((cntPow2 eqNext 7 1024 + cntPow2 eqNext 7 1152) + (cntPow2 eqNext 7 1280 + cntPow2 eqNext 7 1408)) +
       ((cntPow2 eqNext 7 1536 + cntPow2 eqNext 7 1664) + (cntPow2 eqNext 7 1792 + cntPow2 eqNext 7 1920))) := rfl
  rw [hexp, cntBlk00, cntBlk01, cntBlk02, cntBlk03, cntBlk04, cntBlk05, cntBlk06, cntBlk07,
      cntBlk08, cntBlk09, cntBlk10, cntBlk11, cntBlk12, cntBlk13, cntBlk14, cntBlk15]

private theorem pt_hi1 : fH 189323 = fH 189324 + 287 := by decide +kernel
private theorem pt_hi2 : fH 189323 = fH 189322 + 287 := by decide +kernel

theorem Conjectures.Collatz.AdjacentWindows0092Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let H := fun n : Nat => (run 500 n).2.1 + (run 500 n).2.2; let A := fun n : Nat => H (n+1) ≤ H n + 287 ∧ H n ≤ H (n+1) + 287; (∀ n : Nat, 188417 ≤ n → n ≤ 190464 → (run 500 n).1 = 1 ∧ (run 500 (n+1)).1 = 1 ∧ A n) ∧ H 189323 = H 189324 + 287 ∧ H 189323 = H 189322 + 287 ∧ ((List.range 2048).filter (fun i => H (188417+i) == H (188417+i+1))).length = 985) := by
  intro step run H A
  have hiter : ∀ (k : Nat) (s : Nat × Nat × Nat),
      Nat.rec (motive := fun _ => Nat × Nat × Nat) s (fun _ t => step t) k = citer k s := by
    intro k s
    induction k with
    | zero => rfl
    | succ k ih =>
      change step (Nat.rec (motive := fun _ => Nat × Nat × Nat) s (fun _ t => step t) k) = cstep (citer k s)
      rw [ih]
      rfl
  have hrun : ∀ n : Nat, run 500 n = runFuel n := by
    intro n
    dsimp only [run]
    rw [hiter 500 (n, 0, 0)]
    exact (runFuel_eq n).symm
  have hH : ∀ n : Nat, H n = fH n := by
    intro n
    dsimp only [H, fH]
    rw [hrun n]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n hlo hhi
    have hlt : n < 190465 := Nat.lt_succ_of_le hhi
    have hok := okOne_sound n (all_ok n hlo hlt)
    dsimp only [A]
    rw [hrun n, hrun (n + 1), hH n, hH (n + 1)]
    exact hok
  · rw [hH 189323, hH 189324]
    exact pt_hi1
  · rw [hH 189323, hH 189322]
    exact pt_hi2
  · have hflt : (List.range 2048).filter (fun i => H (188417 + i) == H (188417 + i + 1)) =
        (List.range (2 ^ 11)).filter (fun j => eqNext (0 + j)) := by
      have hp : (2048 : Nat) = 2 ^ 11 := rfl
      rw [hp]
      apply List.filter_congr
      intro i _
      dsimp only [eqNext]
      rw [Nat.zero_add, hH (188417 + i), hH (188417 + i + 1)]
    rw [hflt, cntPow2_eq eqNext 11 0]
    exact cnt_all
