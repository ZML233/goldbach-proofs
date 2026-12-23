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
  (H (n + 1) ≤ H n + 256 ∧ H n ≤ H (n + 1) + 261)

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
  if x < 4096 ∧ y < 4096 ∧ y ≤ x + 256 ∧ x ≤ y + 261 then
    (if x == y then 1 else 0)
  else 4096

noncomputable def pairAt (n : Nat) : Nat :=
  pairCost (valueAt n) (valueAt (n + 1))

theorem pairAt_ok (n : Nat) (h : pairAt n < 4096) :
    Good n ∧ pairAt n = (if H n == H (n + 1) then 1 else 0) := by
  unfold pairAt pairCost at h ⊢
  by_cases hc :
      valueAt n < 4096 ∧ valueAt (n + 1) < 4096 ∧
      valueAt (n + 1) ≤ valueAt n + 256 ∧
      valueAt n ≤ valueAt (n + 1) + 261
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

theorem allBlocks : Checked 174081 2048 945 := by
  have h0 : Checked 174081 0 0 := emptyCheck 174081
  have h1 : Checked 174081 32 19 := appendCheck h0 174081 19 rfl (by decide +kernel)
  have h2 : Checked 174081 64 32 := appendCheck h1 174113 13 rfl (by decide +kernel)
  have h3 : Checked 174081 96 47 := appendCheck h2 174145 15 rfl (by decide +kernel)
  have h4 : Checked 174081 128 58 := appendCheck h3 174177 11 rfl (by decide +kernel)
  have h5 : Checked 174081 160 72 := appendCheck h4 174209 14 rfl (by decide +kernel)
  have h6 : Checked 174081 192 88 := appendCheck h5 174241 16 rfl (by decide +kernel)
  have h7 : Checked 174081 224 106 := appendCheck h6 174273 18 rfl (by decide +kernel)
  have h8 : Checked 174081 256 117 := appendCheck h7 174305 11 rfl (by decide +kernel)
  have h9 : Checked 174081 288 130 := appendCheck h8 174337 13 rfl (by decide +kernel)
  have h10 : Checked 174081 320 154 := appendCheck h9 174369 24 rfl (by decide +kernel)
  have h11 : Checked 174081 352 171 := appendCheck h10 174401 17 rfl (by decide +kernel)
  have h12 : Checked 174081 384 183 := appendCheck h11 174433 12 rfl (by decide +kernel)
  have h13 : Checked 174081 416 197 := appendCheck h12 174465 14 rfl (by decide +kernel)
  have h14 : Checked 174081 448 213 := appendCheck h13 174497 16 rfl (by decide +kernel)
  have h15 : Checked 174081 480 226 := appendCheck h14 174529 13 rfl (by decide +kernel)
  have h16 : Checked 174081 512 240 := appendCheck h15 174561 14 rfl (by decide +kernel)
  have h17 : Checked 174081 544 252 := appendCheck h16 174593 12 rfl (by decide +kernel)
  have h18 : Checked 174081 576 266 := appendCheck h17 174625 14 rfl (by decide +kernel)
  have h19 : Checked 174081 608 284 := appendCheck h18 174657 18 rfl (by decide +kernel)
  have h20 : Checked 174081 640 297 := appendCheck h19 174689 13 rfl (by decide +kernel)
  have h21 : Checked 174081 672 318 := appendCheck h20 174721 21 rfl (by decide +kernel)
  have h22 : Checked 174081 704 334 := appendCheck h21 174753 16 rfl (by decide +kernel)
  have h23 : Checked 174081 736 349 := appendCheck h22 174785 15 rfl (by decide +kernel)
  have h24 : Checked 174081 768 359 := appendCheck h23 174817 10 rfl (by decide +kernel)
  have h25 : Checked 174081 800 370 := appendCheck h24 174849 11 rfl (by decide +kernel)
  have h26 : Checked 174081 832 383 := appendCheck h25 174881 13 rfl (by decide +kernel)
  have h27 : Checked 174081 864 398 := appendCheck h26 174913 15 rfl (by decide +kernel)
  have h28 : Checked 174081 896 411 := appendCheck h27 174945 13 rfl (by decide +kernel)
  have h29 : Checked 174081 928 422 := appendCheck h28 174977 11 rfl (by decide +kernel)
  have h30 : Checked 174081 960 442 := appendCheck h29 175009 20 rfl (by decide +kernel)
  have h31 : Checked 174081 992 454 := appendCheck h30 175041 12 rfl (by decide +kernel)
  have h32 : Checked 174081 1024 468 := appendCheck h31 175073 14 rfl (by decide +kernel)
  have h33 : Checked 174081 1056 481 := appendCheck h32 175105 13 rfl (by decide +kernel)
  have h34 : Checked 174081 1088 492 := appendCheck h33 175137 11 rfl (by decide +kernel)
  have h35 : Checked 174081 1120 508 := appendCheck h34 175169 16 rfl (by decide +kernel)
  have h36 : Checked 174081 1152 522 := appendCheck h35 175201 14 rfl (by decide +kernel)
  have h37 : Checked 174081 1184 537 := appendCheck h36 175233 15 rfl (by decide +kernel)
  have h38 : Checked 174081 1216 551 := appendCheck h37 175265 14 rfl (by decide +kernel)
  have h39 : Checked 174081 1248 575 := appendCheck h38 175297 24 rfl (by decide +kernel)
  have h40 : Checked 174081 1280 590 := appendCheck h39 175329 15 rfl (by decide +kernel)
  have h41 : Checked 174081 1312 602 := appendCheck h40 175361 12 rfl (by decide +kernel)
  have h42 : Checked 174081 1344 617 := appendCheck h41 175393 15 rfl (by decide +kernel)
  have h43 : Checked 174081 1376 635 := appendCheck h42 175425 18 rfl (by decide +kernel)
  have h44 : Checked 174081 1408 650 := appendCheck h43 175457 15 rfl (by decide +kernel)
  have h45 : Checked 174081 1440 661 := appendCheck h44 175489 11 rfl (by decide +kernel)
  have h46 : Checked 174081 1472 677 := appendCheck h45 175521 16 rfl (by decide +kernel)
  have h47 : Checked 174081 1504 691 := appendCheck h46 175553 14 rfl (by decide +kernel)
  have h48 : Checked 174081 1536 706 := appendCheck h47 175585 15 rfl (by decide +kernel)
  have h49 : Checked 174081 1568 723 := appendCheck h48 175617 17 rfl (by decide +kernel)
  have h50 : Checked 174081 1600 736 := appendCheck h49 175649 13 rfl (by decide +kernel)
  have h51 : Checked 174081 1632 751 := appendCheck h50 175681 15 rfl (by decide +kernel)
  have h52 : Checked 174081 1664 766 := appendCheck h51 175713 15 rfl (by decide +kernel)
  have h53 : Checked 174081 1696 777 := appendCheck h52 175745 11 rfl (by decide +kernel)
  have h54 : Checked 174081 1728 790 := appendCheck h53 175777 13 rfl (by decide +kernel)
  have h55 : Checked 174081 1760 804 := appendCheck h54 175809 14 rfl (by decide +kernel)
  have h56 : Checked 174081 1792 816 := appendCheck h55 175841 12 rfl (by decide +kernel)
  have h57 : Checked 174081 1824 836 := appendCheck h56 175873 20 rfl (by decide +kernel)
  have h58 : Checked 174081 1856 854 := appendCheck h57 175905 18 rfl (by decide +kernel)
  have h59 : Checked 174081 1888 867 := appendCheck h58 175937 13 rfl (by decide +kernel)
  have h60 : Checked 174081 1920 881 := appendCheck h59 175969 14 rfl (by decide +kernel)
  have h61 : Checked 174081 1952 898 := appendCheck h60 176001 17 rfl (by decide +kernel)
  have h62 : Checked 174081 1984 914 := appendCheck h61 176033 16 rfl (by decide +kernel)
  have h63 : Checked 174081 2016 933 := appendCheck h62 176065 19 rfl (by decide +kernel)
  have h64 : Checked 174081 2048 945 := appendCheck h63 176097 12 rfl (by decide +kernel)
  exact h64

theorem sharp (i j d : Nat)
    (h : valueAt i < 4096 ∧ valueAt j < 4096 ∧
      valueAt i = valueAt j + d) :
    H i = H j + d := by
  rw [(valueAt_ok i h.1).2, (valueAt_ok j h.2.1).2]
  exact h.2.2

theorem sharp_1 : H 174175 = H 174176 + 261 := by
  exact sharp 174175 174176 261 (by decide +kernel)

theorem sharp_2 : H 176118 = H 176117 + 256 := by
  exact sharp 176118 176117 256 (by decide +kernel)

theorem result (r : Nat → Nat → State) (e : r = run) :
    let f := fun n : Nat => (r 500 n).2.1 + (r 500 n).2.2
    let A := fun n : Nat =>
      f (n + 1) ≤ f n + 256 ∧ f n ≤ f (n + 1) + 261
    (∀ n : Nat, 174081 ≤ n → n ≤ 176128 →
      (r 500 n).1 = 1 ∧ (r 500 (n + 1)).1 = 1 ∧ A n) ∧
    f 174175 = f 174176 + 261 ∧
    f 176118 = f 176117 + 256 ∧
    ((List.range 2048).filter
      (fun i => f (174081 + i) == f (174081 + i + 1))).length = 945 := by
  subst r
  have hv := checked_sound allBlocks (by decide)
  refine ⟨?_, sharp_1, sharp_2, hv.2⟩
  intro n hn hn'
  have hu : n < 176129 := Nat.lt_succ_of_le hn'
  exact hv.1 n hn hu

end CertProof

theorem Conjectures.Collatz.AdjacentWindows0085Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let H := fun n : Nat => (run 500 n).2.1 + (run 500 n).2.2; let A := fun n : Nat => H (n+1) ≤ H n + 256 ∧ H n ≤ H (n+1) + 261; (∀ n : Nat, 174081 ≤ n → n ≤ 176128 → (run 500 n).1 = 1 ∧ (run 500 (n+1)).1 = 1 ∧ A n) ∧ H 174175 = H 174176 + 261 ∧ H 176118 = H 176117 + 256 ∧ ((List.range 2048).filter (fun i => H (174081+i) == H (174081+i+1))).length = 945) := by
  intro step run
  exact CertProof.result run rfl
