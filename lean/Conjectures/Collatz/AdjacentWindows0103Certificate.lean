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
  (H (n + 1) ≤ H n + 274 ∧ H n ≤ H (n + 1) + 287)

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
  if s.1 = 1 then s.2.1 + s.2.2 else 4096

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
    (fun n c => if n = 1 then c else 4096)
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

theorem score_ok (s : State) (h : score s < 4096) :
    s.1 = 1 ∧ s.2.1 + s.2.2 = score s := by
  unfold score at h ⊢
  by_cases e : s.1 = 1
  · rw [if_pos e]
    exact ⟨e, rfl⟩
  · rw [if_neg e] at h
    exact (Nat.lt_irrefl 4096 h).elim

theorem valueAt_ok (n : Nat) (h : valueAt n < 4096) :
    (run 500 n).1 = 1 ∧ H n = valueAt n := by
  have e : score (run 500 n) = valueAt n :=
    fast_correct 500 n 0 0
  rw [← e] at h ⊢
  exact score_ok (run 500 n) h

def pairCost (x y : Nat) : Nat :=
  if x < 4096 ∧ y < 4096 ∧ y ≤ x + 274 ∧ x ≤ y + 287 then
    (if x == y then 1 else 0)
  else 4096

noncomputable def pairAt (n : Nat) : Nat :=
  pairCost (valueAt n) (valueAt (n + 1))

theorem pairAt_ok (n : Nat) (h : pairAt n < 4096) :
    Good n ∧ pairAt n = (if H n == H (n + 1) then 1 else 0) := by
  unfold pairAt pairCost at h ⊢
  by_cases hc :
      valueAt n < 4096 ∧ valueAt (n + 1) < 4096 ∧
      valueAt (n + 1) ≤ valueAt n + 274 ∧
      valueAt n ≤ valueAt (n + 1) + 287
  · obtain ⟨e₀, f₀⟩ := valueAt_ok n hc.1
    obtain ⟨e₁, f₁⟩ := valueAt_ok (n + 1) hc.2.1
    rw [if_pos hc]
    unfold Good
    rw [f₀, f₁]
    exact ⟨⟨e₀, e₁, hc.2.2⟩, rfl⟩
  · rw [if_neg hc] at h
    exact (Nat.lt_irrefl 4096 h).elim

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

theorem sum_bounds {x y : Nat} (h : x + y < 4096) :
    x < 4096 ∧ y < 4096 := by
  omega

theorem total_sound (a k : Nat) (h : total a k < 4096) :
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
    (hc : c < 4096) :
    (∀ n : Nat, a ≤ n → n < a + k → Good n) ∧
    ((List.range k).filter
      (fun i => H (a + i) == H (a + i + 1))).length = c := by
  have ht : total a k < 4096 := by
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

theorem allBlocks : Checked 210945 2048 1008 := by
  have h0 : Checked 210945 0 0 := emptyCheck 210945
  have h1 : Checked 210945 32 17 := appendCheck h0 210945 17 rfl (by decide +kernel)
  have h2 : Checked 210945 64 38 := appendCheck h1 210977 21 rfl (by decide +kernel)
  have h3 : Checked 210945 96 54 := appendCheck h2 211009 16 rfl (by decide +kernel)
  have h4 : Checked 210945 128 71 := appendCheck h3 211041 17 rfl (by decide +kernel)
  have h5 : Checked 210945 160 89 := appendCheck h4 211073 18 rfl (by decide +kernel)
  have h6 : Checked 210945 192 103 := appendCheck h5 211105 14 rfl (by decide +kernel)
  have h7 : Checked 210945 224 120 := appendCheck h6 211137 17 rfl (by decide +kernel)
  have h8 : Checked 210945 256 132 := appendCheck h7 211169 12 rfl (by decide +kernel)
  have h9 : Checked 210945 288 142 := appendCheck h8 211201 10 rfl (by decide +kernel)
  have h10 : Checked 210945 320 157 := appendCheck h9 211233 15 rfl (by decide +kernel)
  have h11 : Checked 210945 352 173 := appendCheck h10 211265 16 rfl (by decide +kernel)
  have h12 : Checked 210945 384 186 := appendCheck h11 211297 13 rfl (by decide +kernel)
  have h13 : Checked 210945 416 200 := appendCheck h12 211329 14 rfl (by decide +kernel)
  have h14 : Checked 210945 448 218 := appendCheck h13 211361 18 rfl (by decide +kernel)
  have h15 : Checked 210945 480 238 := appendCheck h14 211393 20 rfl (by decide +kernel)
  have h16 : Checked 210945 512 251 := appendCheck h15 211425 13 rfl (by decide +kernel)
  have h17 : Checked 210945 544 263 := appendCheck h16 211457 12 rfl (by decide +kernel)
  have h18 : Checked 210945 576 281 := appendCheck h17 211489 18 rfl (by decide +kernel)
  have h19 : Checked 210945 608 302 := appendCheck h18 211521 21 rfl (by decide +kernel)
  have h20 : Checked 210945 640 314 := appendCheck h19 211553 12 rfl (by decide +kernel)
  have h21 : Checked 210945 672 328 := appendCheck h20 211585 14 rfl (by decide +kernel)
  have h22 : Checked 210945 704 344 := appendCheck h21 211617 16 rfl (by decide +kernel)
  have h23 : Checked 210945 736 360 := appendCheck h22 211649 16 rfl (by decide +kernel)
  have h24 : Checked 210945 768 376 := appendCheck h23 211681 16 rfl (by decide +kernel)
  have h25 : Checked 210945 800 390 := appendCheck h24 211713 14 rfl (by decide +kernel)
  have h26 : Checked 210945 832 403 := appendCheck h25 211745 13 rfl (by decide +kernel)
  have h27 : Checked 210945 864 418 := appendCheck h26 211777 15 rfl (by decide +kernel)
  have h28 : Checked 210945 896 432 := appendCheck h27 211809 14 rfl (by decide +kernel)
  have h29 : Checked 210945 928 446 := appendCheck h28 211841 14 rfl (by decide +kernel)
  have h30 : Checked 210945 960 462 := appendCheck h29 211873 16 rfl (by decide +kernel)
  have h31 : Checked 210945 992 477 := appendCheck h30 211905 15 rfl (by decide +kernel)
  have h32 : Checked 210945 1024 490 := appendCheck h31 211937 13 rfl (by decide +kernel)
  have h33 : Checked 210945 1056 502 := appendCheck h32 211969 12 rfl (by decide +kernel)
  have h34 : Checked 210945 1088 517 := appendCheck h33 212001 15 rfl (by decide +kernel)
  have h35 : Checked 210945 1120 533 := appendCheck h34 212033 16 rfl (by decide +kernel)
  have h36 : Checked 210945 1152 546 := appendCheck h35 212065 13 rfl (by decide +kernel)
  have h37 : Checked 210945 1184 563 := appendCheck h36 212097 17 rfl (by decide +kernel)
  have h38 : Checked 210945 1216 576 := appendCheck h37 212129 13 rfl (by decide +kernel)
  have h39 : Checked 210945 1248 605 := appendCheck h38 212161 29 rfl (by decide +kernel)
  have h40 : Checked 210945 1280 619 := appendCheck h39 212193 14 rfl (by decide +kernel)
  have h41 : Checked 210945 1312 638 := appendCheck h40 212225 19 rfl (by decide +kernel)
  have h42 : Checked 210945 1344 661 := appendCheck h41 212257 23 rfl (by decide +kernel)
  have h43 : Checked 210945 1376 676 := appendCheck h42 212289 15 rfl (by decide +kernel)
  have h44 : Checked 210945 1408 691 := appendCheck h43 212321 15 rfl (by decide +kernel)
  have h45 : Checked 210945 1440 703 := appendCheck h44 212353 12 rfl (by decide +kernel)
  have h46 : Checked 210945 1472 723 := appendCheck h45 212385 20 rfl (by decide +kernel)
  have h47 : Checked 210945 1504 743 := appendCheck h46 212417 20 rfl (by decide +kernel)
  have h48 : Checked 210945 1536 760 := appendCheck h47 212449 17 rfl (by decide +kernel)
  have h49 : Checked 210945 1568 770 := appendCheck h48 212481 10 rfl (by decide +kernel)
  have h50 : Checked 210945 1600 787 := appendCheck h49 212513 17 rfl (by decide +kernel)
  have h51 : Checked 210945 1632 802 := appendCheck h50 212545 15 rfl (by decide +kernel)
  have h52 : Checked 210945 1664 819 := appendCheck h51 212577 17 rfl (by decide +kernel)
  have h53 : Checked 210945 1696 834 := appendCheck h52 212609 15 rfl (by decide +kernel)
  have h54 : Checked 210945 1728 854 := appendCheck h53 212641 20 rfl (by decide +kernel)
  have h55 : Checked 210945 1760 872 := appendCheck h54 212673 18 rfl (by decide +kernel)
  have h56 : Checked 210945 1792 890 := appendCheck h55 212705 18 rfl (by decide +kernel)
  have h57 : Checked 210945 1824 902 := appendCheck h56 212737 12 rfl (by decide +kernel)
  have h58 : Checked 210945 1856 918 := appendCheck h57 212769 16 rfl (by decide +kernel)
  have h59 : Checked 210945 1888 930 := appendCheck h58 212801 12 rfl (by decide +kernel)
  have h60 : Checked 210945 1920 948 := appendCheck h59 212833 18 rfl (by decide +kernel)
  have h61 : Checked 210945 1952 963 := appendCheck h60 212865 15 rfl (by decide +kernel)
  have h62 : Checked 210945 1984 978 := appendCheck h61 212897 15 rfl (by decide +kernel)
  have h63 : Checked 210945 2016 994 := appendCheck h62 212929 16 rfl (by decide +kernel)
  have h64 : Checked 210945 2048 1008 := appendCheck h63 212961 14 rfl (by decide +kernel)
  exact h64

theorem sharp (i j d : Nat)
    (h : valueAt i < 4096 ∧ valueAt j < 4096 ∧
      valueAt i = valueAt j + d) :
    H i = H j + d := by
  rw [(valueAt_ok i h.1).2, (valueAt_ok j h.2.1).2]
  exact h.2.2

theorem sharp_1 : H 212991 = H 212992 + 287 := by
  exact sharp 212991 212992 287 (by decide +kernel)

theorem sharp_2 : H 212478 = H 212477 + 274 := by
  exact sharp 212478 212477 274 (by decide +kernel)

theorem result (r : Nat → Nat → State) (e : r = run) :
    let f := fun n : Nat => (r 500 n).2.1 + (r 500 n).2.2
    let A := fun n : Nat =>
      f (n + 1) ≤ f n + 274 ∧ f n ≤ f (n + 1) + 287
    (∀ n : Nat, 210945 ≤ n → n ≤ 212992 →
      (r 500 n).1 = 1 ∧ (r 500 (n + 1)).1 = 1 ∧ A n) ∧
    f 212991 = f 212992 + 287 ∧
    f 212478 = f 212477 + 274 ∧
    ((List.range 2048).filter
      (fun i => f (210945 + i) == f (210945 + i + 1))).length = 1008 := by
  subst r
  have hv := checked_sound allBlocks (by decide)
  refine ⟨?_, sharp_1, sharp_2, hv.2⟩
  intro n hn hn'
  have hu : n < 212993 := Nat.lt_succ_of_le hn'
  exact hv.1 n hn hu

end CertProof

theorem Conjectures.Collatz.AdjacentWindows0103Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let H := fun n : Nat => (run 500 n).2.1 + (run 500 n).2.2; let A := fun n : Nat => H (n+1) ≤ H n + 274 ∧ H n ≤ H (n+1) + 287; (∀ n : Nat, 210945 ≤ n → n ≤ 212992 → (run 500 n).1 = 1 ∧ (run 500 (n+1)).1 = 1 ∧ A n) ∧ H 212991 = H 212992 + 287 ∧ H 212478 = H 212477 + 274 ∧ ((List.range 2048).filter (fun i => H (210945+i) == H (210945+i+1))).length = 1008) := by
  intro step run
  exact CertProof.result run rfl
