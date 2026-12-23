import Mathlib


namespace CertProof

abbrev State := Nat × Nat × Nat

def step (s : State) : State :=
  if s.1 = 1 then s
  else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2)
  else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1)

noncomputable def advance (k : Nat) (s : State) : State :=
  Nat.rec (motive := fun _ => State) s (fun _ t => step t) k

noncomputable def run (k n : Nat) : State :=
  advance k (n, 0, 0)

noncomputable def H (n : Nat) : Nat :=
  (run 500 n).2.1 + (run 500 n).2.2

def Good (n : Nat) : Prop :=
  (run 500 n).1 = 1 ∧ (run 500 (n + 1)).1 = 1 ∧
  (H (n + 1) ≤ H n + 287 ∧ H n ≤ H (n + 1) + 287)

theorem advance_succ (k : Nat) (s : State) :
    advance k.succ s = advance k (step s) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg step ih

theorem advance_one (k a b : Nat) :
    advance k (1, a, b) = (1, a, b) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg step ih

def score (s : State) : Nat :=
  if s.1 = 1 then s.2.1 + s.2.2 else 1024

def chooseNat (x y u v : Nat) : Nat :=
  bif x == y then u else v

theorem chooseNat_eq (x y u v : Nat) :
    chooseNat x y u v = (if x = y then u else v) := by
  unfold chooseNat
  cases h : (x == y) with
  | false =>
      have hn : x ≠ y := by
        intro e
        subst y
        simp at h
      rw [if_neg hn] <;> rfl
  | true =>
      have he : x = y := by simpa using h
      rw [if_pos he] <;> rfl

noncomputable def fast (k : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat)
    (fun n c => if n = 1 then c else 1024)
    (fun _ f n c =>
      chooseNat n 1 c
        (chooseNat (Nat.mod n 2) 0
          (f (Nat.div n 2) (Nat.add c 1))
          (f (Nat.div (Nat.add (Nat.mul 3 n) 1) 2) (Nat.add c 2))))
    k

theorem fast_succ (k n c : Nat) :
    fast k.succ n c =
      chooseNat n 1 c
        (chooseNat (n % 2) 0
          (fast k (n / 2) (c + 1))
          (fast k ((3 * n + 1) / 2) (c + 2))) := by
  rfl

theorem fast_correct (k n a b : Nat) :
    score (advance k (n, a, b)) = fast k n (a + b) := by
  induction k generalizing n a b with
  | zero => rfl
  | succ k ih =>
      rw [advance_succ, fast_succ, chooseNat_eq, chooseNat_eq]
      by_cases h : n = 1
      · subst n
        exact congrArg score (advance_one k a b)
      · by_cases e : n % 2 = 0
        · have hs : step (n, a, b) = (n / 2, a + 1, b) := by
            simp [step, h, e]
          rw [hs, if_neg h, if_pos e, ih,
            show a + 1 + b = a + b + 1 by omega]
        · have hs : step (n, a, b) =
              ((3 * n + 1) / 2, a + 1, b + 1) := by
            simp [step, h, e]
          rw [hs, if_neg h, if_neg e, ih,
            show a + 1 + (b + 1) = a + b + 2 by omega]

noncomputable def valueAt (n : Nat) : Nat :=
  fast 500 n 0

theorem score_ok (s : State) (h : score s < 1024) :
    s.1 = 1 ∧ s.2.1 + s.2.2 = score s := by
  unfold score at h ⊢
  by_cases e : s.1 = 1
  · rw [if_pos e]
    exact ⟨e, rfl⟩
  · rw [if_neg e] at h
    exact (Nat.lt_irrefl 1024 h).elim

theorem valueAt_ok (n : Nat) (h : valueAt n < 1024) :
    (run 500 n).1 = 1 ∧ H n = valueAt n := by
  have e : score (run 500 n) = valueAt n :=
    fast_correct 500 n 0 0
  rw [← e] at h ⊢
  exact score_ok (run 500 n) h

def pairCost (x y : Nat) : Nat :=
  if x < 1024 ∧ y < 1024 ∧ y ≤ x + 287 ∧ x ≤ y + 287 then
    (if x == y then 1 else 0)
  else 1024

noncomputable def pairAt (n : Nat) : Nat :=
  pairCost (valueAt n) (valueAt (n + 1))

theorem pairAt_ok (n : Nat) (h : pairAt n < 1024) :
    Good n ∧ pairAt n = (if H n == H (n + 1) then 1 else 0) := by
  unfold pairAt pairCost at h ⊢
  by_cases hc :
      valueAt n < 1024 ∧ valueAt (n + 1) < 1024 ∧
      valueAt (n + 1) ≤ valueAt n + 287 ∧
      valueAt n ≤ valueAt (n + 1) + 287
  · obtain ⟨e₀, f₀⟩ := valueAt_ok n hc.1
    obtain ⟨e₁, f₁⟩ := valueAt_ok (n + 1) hc.2.1
    rw [if_pos hc]
    unfold Good
    rw [f₀, f₁]
    exact ⟨⟨e₀, e₁, hc.2.2⟩, rfl⟩
  · rw [if_neg hc] at h
    exact (Nat.lt_irrefl 1024 h).elim

noncomputable def scan (k : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat)
    (fun _ _ => 0)
    (fun _ f a x =>
      let y := valueAt (a + 1)
      pairCost x y + f (a + 1) y)
    k

noncomputable def total (a k : Nat) : Nat :=
  scan k a (valueAt a)

theorem total_zero (a : Nat) : total a 0 = 0 := by
  rfl

theorem total_succ (a k : Nat) :
    total a k.succ = pairAt a + total (a + 1) k := by
  rfl

theorem total_add (a k l : Nat) :
    total a (k + l) = total a k + total (a + k) l := by
  induction k generalizing a with
  | zero =>
      simp only [Nat.zero_add, Nat.add_zero, total_zero]
  | succ k ih =>
      rw [Nat.succ_add, total_succ, ih, total_succ a k,
        Nat.add_assoc (pairAt a),
        show a + 1 + k = a + k.succ by omega]

theorem total_last (a k : Nat) :
    total a k.succ = total a k + pairAt (a + k) := by
  exact total_add a k 1

theorem singleton_count (p : Nat → Bool) (x : Nat) :
    ([x].filter p).length = (if p x then 1 else 0) := by
  cases h : p x <;> simp [h]

theorem sum_bounds {x y : Nat} (h : x + y < 1024) :
    x < 1024 ∧ y < 1024 := by
  omega

theorem total_sound (a k : Nat) (h : total a k < 1024) :
    (∀ n : Nat, a ≤ n → n < a + k → Good n) ∧
    ((List.range k).filter
      (fun i => H (a + i) == H (a + i + 1))).length = total a k := by
  induction k with
  | zero =>
      constructor
      · intro n hn hn'
        omega
      · rfl
  | succ k ih =>
      rw [total_last] at h ⊢
      obtain ⟨hl, hr⟩ := sum_bounds h
      obtain ⟨hg, hf⟩ := ih hl
      obtain ⟨hp, he⟩ := pairAt_ok (a + k) hr
      constructor
      · intro n hn hn'
        have hle : n ≤ a + k := Nat.le_of_lt_succ hn'
        rcases lt_or_eq_of_le hle with hlt | heq
        · exact hg n hn hlt
        · rw [heq]
          exact hp
      · rw [List.range_succ, List.filter_append, List.length_append,
          hf, singleton_count, he]

structure Checked (a k c : Nat) : Prop where
  value : total a k = c

theorem emptyCheck (a : Nat) : Checked a 0 0 :=
  ⟨rfl⟩

theorem appendCheck {a k c : Nat} (t : Checked a k c)
    (b v : Nat) (link : a + k = b) (hv : total b 32 = v) :
    Checked a (k + 32) (c + v) := by
  constructor
  rw [total_add, t.value, link, hv]

theorem checked_sound {a k c : Nat} (t : Checked a k c)
    (hc : c < 1024) :
    (∀ n : Nat, a ≤ n → n < a + k → Good n) ∧
    ((List.range k).filter
      (fun i => H (a + i) == H (a + i + 1))).length = c := by
  have ht : total a k < 1024 := by
    rw [t.value]
    exact hc
  obtain ⟨hg, hf⟩ := total_sound a k ht
  exact ⟨hg, hf.trans t.value⟩

def guessHeight : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n =>
      if n = 1 then 0
      else if n % 2 = 0 then guessHeight k (n / 2) + 1
      else guessHeight k ((3 * n + 1) / 2) + 2

def guessCount (a : Nat) : Nat :=
  ((List.range 32).filter
    (fun i => guessHeight 500 (a + i) ==
      guessHeight 500 (a + i + 1))).length

theorem allBlocks : Checked 251905 2048 961 := by
  have h0 : Checked 251905 0 0 := emptyCheck 251905
  have h1 : Checked 251905 32 16 := appendCheck h0 251905 16 rfl (by decide +kernel)
  have h2 : Checked 251905 64 31 := appendCheck h1 251937 15 rfl (by decide +kernel)
  have h3 : Checked 251905 96 44 := appendCheck h2 251969 13 rfl (by decide +kernel)
  have h4 : Checked 251905 128 59 := appendCheck h3 252001 15 rfl (by decide +kernel)
  have h5 : Checked 251905 160 73 := appendCheck h4 252033 14 rfl (by decide +kernel)
  have h6 : Checked 251905 192 85 := appendCheck h5 252065 12 rfl (by decide +kernel)
  have h7 : Checked 251905 224 103 := appendCheck h6 252097 18 rfl (by decide +kernel)
  have h8 : Checked 251905 256 117 := appendCheck h7 252129 14 rfl (by decide +kernel)
  have h9 : Checked 251905 288 127 := appendCheck h8 252161 10 rfl (by decide +kernel)
  have h10 : Checked 251905 320 141 := appendCheck h9 252193 14 rfl (by decide +kernel)
  have h11 : Checked 251905 352 156 := appendCheck h10 252225 15 rfl (by decide +kernel)
  have h12 : Checked 251905 384 173 := appendCheck h11 252257 17 rfl (by decide +kernel)
  have h13 : Checked 251905 416 195 := appendCheck h12 252289 22 rfl (by decide +kernel)
  have h14 : Checked 251905 448 213 := appendCheck h13 252321 18 rfl (by decide +kernel)
  have h15 : Checked 251905 480 231 := appendCheck h14 252353 18 rfl (by decide +kernel)
  have h16 : Checked 251905 512 246 := appendCheck h15 252385 15 rfl (by decide +kernel)
  have h17 : Checked 251905 544 257 := appendCheck h16 252417 11 rfl (by decide +kernel)
  have h18 : Checked 251905 576 271 := appendCheck h17 252449 14 rfl (by decide +kernel)
  have h19 : Checked 251905 608 290 := appendCheck h18 252481 19 rfl (by decide +kernel)
  have h20 : Checked 251905 640 304 := appendCheck h19 252513 14 rfl (by decide +kernel)
  have h21 : Checked 251905 672 331 := appendCheck h20 252545 27 rfl (by decide +kernel)
  have h22 : Checked 251905 704 344 := appendCheck h21 252577 13 rfl (by decide +kernel)
  have h23 : Checked 251905 736 355 := appendCheck h22 252609 11 rfl (by decide +kernel)
  have h24 : Checked 251905 768 366 := appendCheck h23 252641 11 rfl (by decide +kernel)
  have h25 : Checked 251905 800 380 := appendCheck h24 252673 14 rfl (by decide +kernel)
  have h26 : Checked 251905 832 397 := appendCheck h25 252705 17 rfl (by decide +kernel)
  have h27 : Checked 251905 864 415 := appendCheck h26 252737 18 rfl (by decide +kernel)
  have h28 : Checked 251905 896 434 := appendCheck h27 252769 19 rfl (by decide +kernel)
  have h29 : Checked 251905 928 447 := appendCheck h28 252801 13 rfl (by decide +kernel)
  have h30 : Checked 251905 960 463 := appendCheck h29 252833 16 rfl (by decide +kernel)
  have h31 : Checked 251905 992 475 := appendCheck h30 252865 12 rfl (by decide +kernel)
  have h32 : Checked 251905 1024 487 := appendCheck h31 252897 12 rfl (by decide +kernel)
  have h33 : Checked 251905 1056 498 := appendCheck h32 252929 11 rfl (by decide +kernel)
  have h34 : Checked 251905 1088 513 := appendCheck h33 252961 15 rfl (by decide +kernel)
  have h35 : Checked 251905 1120 524 := appendCheck h34 252993 11 rfl (by decide +kernel)
  have h36 : Checked 251905 1152 537 := appendCheck h35 253025 13 rfl (by decide +kernel)
  have h37 : Checked 251905 1184 552 := appendCheck h36 253057 15 rfl (by decide +kernel)
  have h38 : Checked 251905 1216 564 := appendCheck h37 253089 12 rfl (by decide +kernel)
  have h39 : Checked 251905 1248 579 := appendCheck h38 253121 15 rfl (by decide +kernel)
  have h40 : Checked 251905 1280 593 := appendCheck h39 253153 14 rfl (by decide +kernel)
  have h41 : Checked 251905 1312 608 := appendCheck h40 253185 15 rfl (by decide +kernel)
  have h42 : Checked 251905 1344 623 := appendCheck h41 253217 15 rfl (by decide +kernel)
  have h43 : Checked 251905 1376 637 := appendCheck h42 253249 14 rfl (by decide +kernel)
  have h44 : Checked 251905 1408 651 := appendCheck h43 253281 14 rfl (by decide +kernel)
  have h45 : Checked 251905 1440 664 := appendCheck h44 253313 13 rfl (by decide +kernel)
  have h46 : Checked 251905 1472 682 := appendCheck h45 253345 18 rfl (by decide +kernel)
  have h47 : Checked 251905 1504 703 := appendCheck h46 253377 21 rfl (by decide +kernel)
  have h48 : Checked 251905 1536 722 := appendCheck h47 253409 19 rfl (by decide +kernel)
  have h49 : Checked 251905 1568 740 := appendCheck h48 253441 18 rfl (by decide +kernel)
  have h50 : Checked 251905 1600 755 := appendCheck h49 253473 15 rfl (by decide +kernel)
  have h51 : Checked 251905 1632 770 := appendCheck h50 253505 15 rfl (by decide +kernel)
  have h52 : Checked 251905 1664 785 := appendCheck h51 253537 15 rfl (by decide +kernel)
  have h53 : Checked 251905 1696 799 := appendCheck h52 253569 14 rfl (by decide +kernel)
  have h54 : Checked 251905 1728 812 := appendCheck h53 253601 13 rfl (by decide +kernel)
  have h55 : Checked 251905 1760 827 := appendCheck h54 253633 15 rfl (by decide +kernel)
  have h56 : Checked 251905 1792 838 := appendCheck h55 253665 11 rfl (by decide +kernel)
  have h57 : Checked 251905 1824 853 := appendCheck h56 253697 15 rfl (by decide +kernel)
  have h58 : Checked 251905 1856 869 := appendCheck h57 253729 16 rfl (by decide +kernel)
  have h59 : Checked 251905 1888 883 := appendCheck h58 253761 14 rfl (by decide +kernel)
  have h60 : Checked 251905 1920 904 := appendCheck h59 253793 21 rfl (by decide +kernel)
  have h61 : Checked 251905 1952 917 := appendCheck h60 253825 13 rfl (by decide +kernel)
  have h62 : Checked 251905 1984 932 := appendCheck h61 253857 15 rfl (by decide +kernel)
  have h63 : Checked 251905 2016 942 := appendCheck h62 253889 10 rfl (by decide +kernel)
  have h64 : Checked 251905 2048 961 := appendCheck h63 253921 19 rfl (by decide +kernel)
  exact h64

theorem sharp (i j d : Nat)
    (h : valueAt i < 1024 ∧ valueAt j < 1024 ∧
      valueAt i = valueAt j + d) :
    H i = H j + d := by
  rw [(valueAt_ok i h.1).2, (valueAt_ok j h.2.1).2]
  exact h.2.2

theorem sharp_1 : H 252427 = H 252428 + 287 := by
  exact sharp 252427 252428 287 (by decide +kernel)

theorem sharp_2 : H 252427 = H 252426 + 287 := by
  exact sharp 252427 252426 287 (by decide +kernel)

theorem result (r : Nat → Nat → State) (e : r = run) :
    let f := fun n : Nat => (r 500 n).2.1 + (r 500 n).2.2
    let A := fun n : Nat =>
      f (n + 1) ≤ f n + 287 ∧ f n ≤ f (n + 1) + 287
    (∀ n : Nat, 251905 ≤ n → n ≤ 253952 →
      (r 500 n).1 = 1 ∧ (r 500 (n + 1)).1 = 1 ∧ A n) ∧
    f 252427 = f 252428 + 287 ∧
    f 252427 = f 252426 + 287 ∧
    ((List.range 2048).filter
      (fun i => f (251905 + i) == f (251905 + i + 1))).length = 961 := by
  subst r
  have hv := checked_sound allBlocks (by decide)
  refine ⟨?_, sharp_1, sharp_2, hv.2⟩
  intro n hn hn'
  have hu : n < 253953 := Nat.lt_succ_of_le hn'
  exact hv.1 n hn hu

end CertProof

theorem Conjectures.Collatz.AdjacentWindows0123Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let H := fun n : Nat => (run 500 n).2.1 + (run 500 n).2.2; let A := fun n : Nat => H (n+1) ≤ H n + 287 ∧ H n ≤ H (n+1) + 287; (∀ n : Nat, 251905 ≤ n → n ≤ 253952 → (run 500 n).1 = 1 ∧ (run 500 (n+1)).1 = 1 ∧ A n) ∧ H 252427 = H 252428 + 287 ∧ H 252427 = H 252426 + 287 ∧ ((List.range 2048).filter (fun i => H (251905+i) == H (251905+i+1))).length = 961) := by
  intro step run
  exact CertProof.result run rfl
