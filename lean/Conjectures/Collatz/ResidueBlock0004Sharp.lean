private def cstep (s : Nat × Nat × Nat) : Nat × Nat × Nat :=
  if s.1 = 1 then s
  else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2)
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
      match Nat.beq (x % 2) 0 with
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

private def run500 (n : Nat) : Nat × Nat × Nat :=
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
      by_cases h2 : x % 2 = 0
      · have hb2 : Nat.beq (x % 2) 0 = true := beq_iff_eq.mpr h2
        rw [hb2]
        dsimp only
        rw [forceNat_eq, forceNat_eq]
        simp only [h1, eq_true h2, ↓reduceIte]
      · have hb2 : Nat.beq (x % 2) 0 = false := beq_false_of_ne h2
        rw [hb2]
        dsimp only
        rw [forceNat_eq, forceNat_eq, forceNat_eq]
        simp only [h1, h2, ↓reduceIte]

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
    | mk x to =>
      cases to with
      | mk t o =>
        dsimp only
        by_cases h1 : x = 1
        · subst h1
          exact (citer_one (2 ^ k) t o).symm
        · have hb1 : Nat.beq x 1 = false := beq_false_of_ne h1
          rw [hb1]
          exact fpow_eq k (x, t, o)

private theorem fseq_eq (k : Nat) : ∀ s : Nat × Nat × Nat, fseq k s = citer (2 ^ k) s
  | (x, t, o) => by
    unfold fseq
    dsimp only
    by_cases h1 : x = 1
    · subst h1
      exact (citer_one (2 ^ k) t o).symm
    · have hb1 : Nat.beq x 1 = false := beq_false_of_ne h1
      rw [hb1]
      exact fpow_eq k (x, t, o)

private theorem run500_eq (n : Nat) : citer 500 (n, 0, 0) = run500 n := by
  unfold run500
  rw [fseq_eq 8, fseq_eq 7, fseq_eq 6, fseq_eq 5, fseq_eq 4, fseq_eq 2]
  rw [← citer_add, ← citer_add, ← citer_add, ← citer_add, ← citer_add]

private def cL : Nat := 942244088849461481931
private def cR : Nat := 1180591620717411303424

private theorem cL_eq : cL = 3 ^ 35 * 18833 := rfl
private theorem cR_eq : cR = 2 ^ 70 := rfl

private def checkOne (n : Nat) : Bool :=
  let r := run500 n
  Nat.beq r.1 1 && Nat.ble r.2.1 176 &&
    Nat.ble (2 ^ r.2.1 * cL) (cR * (3 ^ r.2.2 * n))

private theorem checkOne_sound (n : Nat) (h : checkOne n = true) :
    let r := run500 n
    r.1 = 1 ∧ r.2.1 ≤ 176 ∧ 2 ^ r.2.1 * (3 ^ 35 * 18833) ≤ 2 ^ 70 * (3 ^ r.2.2 * n) := by
  unfold checkOne at h
  dsimp only at h
  have h12 : (Nat.beq (run500 n).1 1 && Nat.ble (run500 n).2.1 176) = true :=
    ((Bool.and_eq_true _ _).mp h).1
  have h3 : Nat.ble (2 ^ (run500 n).2.1 * cL) (cR * (3 ^ (run500 n).2.2 * n)) = true :=
    ((Bool.and_eq_true _ _).mp h).2
  have h1 : Nat.beq (run500 n).1 1 = true :=
    ((Bool.and_eq_true _ _).mp h12).1
  have h2 : Nat.ble (run500 n).2.1 176 = true :=
    ((Bool.and_eq_true _ _).mp h12).2
  refine ⟨Nat.eq_of_beq_eq_true h1, Nat.le_of_ble_eq_true h2, ?_⟩
  rw [← cL_eq, ← cR_eq]
  exact Nat.le_of_ble_eq_true h3

private def checkPow2 (f : Nat → Bool) : Nat → Nat → Bool
  | 0, start => f start
  | k + 1, start => checkPow2 f k start && checkPow2 f k (start + 2 ^ k)

private theorem checkPow2_true (f : Nat → Bool) :
    ∀ k start : Nat, checkPow2 f k start = true →
      ∀ n : Nat, start ≤ n → n < start + 2 ^ k → f n = true
  | 0, start, h, n, hlo, hhi => by
    have heq : n = start := by omega
    subst heq
    exact h
  | k + 1, start, h, n, hlo, hhi => by
    have h1 : checkPow2 f k start = true := ((Bool.and_eq_true _ _).mp h).1
    have h2 : checkPow2 f k (start + 2 ^ k) = true := ((Bool.and_eq_true _ _).mp h).2
    by_cases hlt : n < start + 2 ^ k
    · exact checkPow2_true f k start h1 n hlo hlt
    · have hhi' : n < start + 2 ^ k + 2 ^ k := by
        rw [Nat.pow_succ] at hhi
        omega
      exact checkPow2_true f k (start + 2 ^ k) h2 n (Nat.le_of_not_lt hlt) hhi'

private theorem mergeRange (f : Nat → Bool) (a b c : Nat)
    (h1 : ∀ n : Nat, a ≤ n → n < b → f n = true)
    (h2 : ∀ n : Nat, b ≤ n → n < c → f n = true) :
    ∀ n : Nat, a ≤ n → n < c → f n = true := by
  intro n ha hc
  by_cases h : n < b
  · exact h1 n ha h
  · exact h2 n (Nat.le_of_not_lt h) hc

private theorem mergePow7 (f : Nat → Bool) (a : Nat)
    (h1 : checkPow2 f 7 a = true)
    (h2 : checkPow2 f 7 (a + 128) = true) :
    ∀ n : Nat, a ≤ n → n < a + 256 → f n = true :=
  mergeRange f a (a + 128) (a + 256)
    (checkPow2_true f 7 a h1)
    (checkPow2_true f 7 (a + 128) h2)

private theorem blk00 : checkPow2 checkOne 7 16385 = true := rfl
private theorem blk01 : checkPow2 checkOne 7 16513 = true := rfl
private theorem blk02 : checkPow2 checkOne 7 16641 = true := rfl
private theorem blk03 : checkPow2 checkOne 7 16769 = true := rfl
private theorem blk04 : checkPow2 checkOne 7 16897 = true := rfl
private theorem blk05 : checkPow2 checkOne 7 17025 = true := rfl
private theorem blk06 : checkPow2 checkOne 7 17153 = true := rfl
private theorem blk07 : checkPow2 checkOne 7 17281 = true := rfl
private theorem blk08 : checkPow2 checkOne 7 17409 = true := rfl
private theorem blk09 : checkPow2 checkOne 7 17537 = true := rfl
private theorem blk10 : checkPow2 checkOne 7 17665 = true := rfl
private theorem blk11 : checkPow2 checkOne 7 17793 = true := rfl
private theorem blk12 : checkPow2 checkOne 7 17921 = true := rfl
private theorem blk13 : checkPow2 checkOne 7 18049 = true := rfl
private theorem blk14 : checkPow2 checkOne 7 18177 = true := rfl
private theorem blk15 : checkPow2 checkOne 7 18305 = true := rfl
private theorem blk16 : checkPow2 checkOne 7 18433 = true := rfl
private theorem blk17 : checkPow2 checkOne 7 18561 = true := rfl
private theorem blk18 : checkPow2 checkOne 7 18689 = true := rfl
private theorem blk19 : checkPow2 checkOne 7 18817 = true := rfl
private theorem blk20 : checkPow2 checkOne 7 18945 = true := rfl
private theorem blk21 : checkPow2 checkOne 7 19073 = true := rfl
private theorem blk22 : checkPow2 checkOne 7 19201 = true := rfl
private theorem blk23 : checkPow2 checkOne 7 19329 = true := rfl
private theorem blk24 : checkPow2 checkOne 7 19457 = true := rfl
private theorem blk25 : checkPow2 checkOne 7 19585 = true := rfl
private theorem blk26 : checkPow2 checkOne 7 19713 = true := rfl
private theorem blk27 : checkPow2 checkOne 7 19841 = true := rfl
private theorem blk28 : checkPow2 checkOne 7 19969 = true := rfl
private theorem blk29 : checkPow2 checkOne 7 20097 = true := rfl
private theorem blk30 : checkPow2 checkOne 7 20225 = true := rfl
private theorem blk31 : checkPow2 checkOne 7 20353 = true := rfl

private theorem all_ok : ∀ n : Nat, 16385 ≤ n → n < 20481 → checkOne n = true :=
  mergeRange checkOne 16385 18433 20481
    (mergeRange checkOne 16385 17409 18433
      (mergeRange checkOne 16385 16897 17409
        (mergeRange checkOne 16385 16641 16897
          (mergePow7 checkOne 16385 blk00 blk01)
          (mergePow7 checkOne 16641 blk02 blk03))
        (mergeRange checkOne 16897 17153 17409
          (mergePow7 checkOne 16897 blk04 blk05)
          (mergePow7 checkOne 17153 blk06 blk07)))
      (mergeRange checkOne 17409 17921 18433
        (mergeRange checkOne 17409 17665 17921
          (mergePow7 checkOne 17409 blk08 blk09)
          (mergePow7 checkOne 17665 blk10 blk11))
        (mergeRange checkOne 17921 18177 18433
          (mergePow7 checkOne 17921 blk12 blk13)
          (mergePow7 checkOne 18177 blk14 blk15))))
    (mergeRange checkOne 18433 19457 20481
      (mergeRange checkOne 18433 18945 19457
        (mergeRange checkOne 18433 18689 18945
          (mergePow7 checkOne 18433 blk16 blk17)
          (mergePow7 checkOne 18689 blk18 blk19))
        (mergeRange checkOne 18945 19201 19457
          (mergePow7 checkOne 18945 blk20 blk21)
          (mergePow7 checkOne 19201 blk22 blk23)))
      (mergeRange checkOne 19457 19969 20481
        (mergeRange checkOne 19457 19713 19969
          (mergePow7 checkOne 19457 blk24 blk25)
          (mergePow7 checkOne 19713 blk26 blk27))
        (mergeRange checkOne 19969 20225 20481
          (mergePow7 checkOne 19969 blk28 blk29)
          (mergePow7 checkOne 20225 blk30 blk31))))

theorem Conjectures.Collatz.ResidueBlock0004Sharp : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1)
        let run := fun n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) 500
        run 18833 = (1, 70, 35) ∧ (run 17647).2.1 = 176 ∧
        (∀ n : Nat, 16385 ≤ n → n ≤ 20480 → (run n).1 = 1 ∧ (run n).2.1 ≤ 176 ∧ 2 ^ (run n).2.1 * (3 ^ 35 * 18833) ≤ 2 ^ 70 * (3 ^ (run n).2.2 * n))) := by
  intro step run
  have hgen : ∀ k n : Nat,
      Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) k = citer k (n, 0, 0) :=
    fun _ _ => rfl
  have hrun : ∀ n : Nat, run n = run500 n := by
    intro n
    dsimp only [run]
    rw [hgen 500 n]
    exact run500_eq n
  refine ⟨?_, ?_, ?_⟩
  · rw [hrun 18833]
    rfl
  · rw [hrun 17647]
    rfl
  · intro n hlo hhi
    rw [hrun n]
    exact checkOne_sound n (all_ok n hlo (Nat.lt_succ_of_le hhi))
