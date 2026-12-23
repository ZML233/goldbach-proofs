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
  (H (n + 1) ≤ H n + 292 ∧ H n ≤ H (n + 1) + 292)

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
  if x < 4096 ∧ y < 4096 ∧ y ≤ x + 292 ∧ x ≤ y + 292 then
    (if x == y then 1 else 0)
  else 4096

noncomputable def pairAt (n : Nat) : Nat :=
  pairCost (valueAt n) (valueAt (n + 1))

theorem pairAt_ok (n : Nat) (h : pairAt n < 4096) :
    Good n ∧ pairAt n = (if H n == H (n + 1) then 1 else 0) := by
  unfold pairAt pairCost at h ⊢
  by_cases hc :
      valueAt n < 4096 ∧ valueAt (n + 1) < 4096 ∧
      valueAt (n + 1) ≤ valueAt n + 292 ∧
      valueAt n ≤ valueAt (n + 1) + 292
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

theorem allBlocks : Checked 161793 2048 948 := by
  have h0 : Checked 161793 0 0 := emptyCheck 161793
  have h1 : Checked 161793 32 12 := appendCheck h0 161793 12 rfl (by decide +kernel)
  have h2 : Checked 161793 64 25 := appendCheck h1 161825 13 rfl (by decide +kernel)
  have h3 : Checked 161793 96 39 := appendCheck h2 161857 14 rfl (by decide +kernel)
  have h4 : Checked 161793 128 51 := appendCheck h3 161889 12 rfl (by decide +kernel)
  have h5 : Checked 161793 160 64 := appendCheck h4 161921 13 rfl (by decide +kernel)
  have h6 : Checked 161793 192 79 := appendCheck h5 161953 15 rfl (by decide +kernel)
  have h7 : Checked 161793 224 99 := appendCheck h6 161985 20 rfl (by decide +kernel)
  have h8 : Checked 161793 256 110 := appendCheck h7 162017 11 rfl (by decide +kernel)
  have h9 : Checked 161793 288 125 := appendCheck h8 162049 15 rfl (by decide +kernel)
  have h10 : Checked 161793 320 140 := appendCheck h9 162081 15 rfl (by decide +kernel)
  have h11 : Checked 161793 352 153 := appendCheck h10 162113 13 rfl (by decide +kernel)
  have h12 : Checked 161793 384 166 := appendCheck h11 162145 13 rfl (by decide +kernel)
  have h13 : Checked 161793 416 180 := appendCheck h12 162177 14 rfl (by decide +kernel)
  have h14 : Checked 161793 448 201 := appendCheck h13 162209 21 rfl (by decide +kernel)
  have h15 : Checked 161793 480 221 := appendCheck h14 162241 20 rfl (by decide +kernel)
  have h16 : Checked 161793 512 234 := appendCheck h15 162273 13 rfl (by decide +kernel)
  have h17 : Checked 161793 544 246 := appendCheck h16 162305 12 rfl (by decide +kernel)
  have h18 : Checked 161793 576 263 := appendCheck h17 162337 17 rfl (by decide +kernel)
  have h19 : Checked 161793 608 278 := appendCheck h18 162369 15 rfl (by decide +kernel)
  have h20 : Checked 161793 640 294 := appendCheck h19 162401 16 rfl (by decide +kernel)
  have h21 : Checked 161793 672 311 := appendCheck h20 162433 17 rfl (by decide +kernel)
  have h22 : Checked 161793 704 323 := appendCheck h21 162465 12 rfl (by decide +kernel)
  have h23 : Checked 161793 736 336 := appendCheck h22 162497 13 rfl (by decide +kernel)
  have h24 : Checked 161793 768 359 := appendCheck h23 162529 23 rfl (by decide +kernel)
  have h25 : Checked 161793 800 375 := appendCheck h24 162561 16 rfl (by decide +kernel)
  have h26 : Checked 161793 832 392 := appendCheck h25 162593 17 rfl (by decide +kernel)
  have h27 : Checked 161793 864 407 := appendCheck h26 162625 15 rfl (by decide +kernel)
  have h28 : Checked 161793 896 425 := appendCheck h27 162657 18 rfl (by decide +kernel)
  have h29 : Checked 161793 928 442 := appendCheck h28 162689 17 rfl (by decide +kernel)
  have h30 : Checked 161793 960 457 := appendCheck h29 162721 15 rfl (by decide +kernel)
  have h31 : Checked 161793 992 470 := appendCheck h30 162753 13 rfl (by decide +kernel)
  have h32 : Checked 161793 1024 481 := appendCheck h31 162785 11 rfl (by decide +kernel)
  have h33 : Checked 161793 1056 491 := appendCheck h32 162817 10 rfl (by decide +kernel)
  have h34 : Checked 161793 1088 504 := appendCheck h33 162849 13 rfl (by decide +kernel)
  have h35 : Checked 161793 1120 520 := appendCheck h34 162881 16 rfl (by decide +kernel)
  have h36 : Checked 161793 1152 535 := appendCheck h35 162913 15 rfl (by decide +kernel)
  have h37 : Checked 161793 1184 549 := appendCheck h36 162945 14 rfl (by decide +kernel)
  have h38 : Checked 161793 1216 561 := appendCheck h37 162977 12 rfl (by decide +kernel)
  have h39 : Checked 161793 1248 575 := appendCheck h38 163009 14 rfl (by decide +kernel)
  have h40 : Checked 161793 1280 589 := appendCheck h39 163041 14 rfl (by decide +kernel)
  have h41 : Checked 161793 1312 601 := appendCheck h40 163073 12 rfl (by decide +kernel)
  have h42 : Checked 161793 1344 615 := appendCheck h41 163105 14 rfl (by decide +kernel)
  have h43 : Checked 161793 1376 630 := appendCheck h42 163137 15 rfl (by decide +kernel)
  have h44 : Checked 161793 1408 643 := appendCheck h43 163169 13 rfl (by decide +kernel)
  have h45 : Checked 161793 1440 655 := appendCheck h44 163201 12 rfl (by decide +kernel)
  have h46 : Checked 161793 1472 676 := appendCheck h45 163233 21 rfl (by decide +kernel)
  have h47 : Checked 161793 1504 690 := appendCheck h46 163265 14 rfl (by decide +kernel)
  have h48 : Checked 161793 1536 706 := appendCheck h47 163297 16 rfl (by decide +kernel)
  have h49 : Checked 161793 1568 722 := appendCheck h48 163329 16 rfl (by decide +kernel)
  have h50 : Checked 161793 1600 737 := appendCheck h49 163361 15 rfl (by decide +kernel)
  have h51 : Checked 161793 1632 758 := appendCheck h50 163393 21 rfl (by decide +kernel)
  have h52 : Checked 161793 1664 776 := appendCheck h51 163425 18 rfl (by decide +kernel)
  have h53 : Checked 161793 1696 789 := appendCheck h52 163457 13 rfl (by decide +kernel)
  have h54 : Checked 161793 1728 803 := appendCheck h53 163489 14 rfl (by decide +kernel)
  have h55 : Checked 161793 1760 818 := appendCheck h54 163521 15 rfl (by decide +kernel)
  have h56 : Checked 161793 1792 832 := appendCheck h55 163553 14 rfl (by decide +kernel)
  have h57 : Checked 161793 1824 843 := appendCheck h56 163585 11 rfl (by decide +kernel)
  have h58 : Checked 161793 1856 862 := appendCheck h57 163617 19 rfl (by decide +kernel)
  have h59 : Checked 161793 1888 878 := appendCheck h58 163649 16 rfl (by decide +kernel)
  have h60 : Checked 161793 1920 896 := appendCheck h59 163681 18 rfl (by decide +kernel)
  have h61 : Checked 161793 1952 907 := appendCheck h60 163713 11 rfl (by decide +kernel)
  have h62 : Checked 161793 1984 922 := appendCheck h61 163745 15 rfl (by decide +kernel)
  have h63 : Checked 161793 2016 937 := appendCheck h62 163777 15 rfl (by decide +kernel)
  have h64 : Checked 161793 2048 948 := appendCheck h63 163809 11 rfl (by decide +kernel)
  exact h64

theorem sharp (i j d : Nat)
    (h : valueAt i < 4096 ∧ valueAt j < 4096 ∧
      valueAt i = valueAt j + d) :
    H i = H j + d := by
  rw [(valueAt_ok i h.1).2, (valueAt_ok j h.2.1).2]
  exact h.2.2

theorem sharp_1 : H 162601 = H 162602 + 292 := by
  exact sharp 162601 162602 292 (by decide +kernel)

theorem sharp_2 : H 162601 = H 162600 + 292 := by
  exact sharp 162601 162600 292 (by decide +kernel)

theorem result (r : Nat → Nat → State) (e : r = run) :
    let f := fun n : Nat => (r 500 n).2.1 + (r 500 n).2.2
    let A := fun n : Nat =>
      f (n + 1) ≤ f n + 292 ∧ f n ≤ f (n + 1) + 292
    (∀ n : Nat, 161793 ≤ n → n ≤ 163840 →
      (r 500 n).1 = 1 ∧ (r 500 (n + 1)).1 = 1 ∧ A n) ∧
    f 162601 = f 162602 + 292 ∧
    f 162601 = f 162600 + 292 ∧
    ((List.range 2048).filter
      (fun i => f (161793 + i) == f (161793 + i + 1))).length = 948 := by
  subst r
  have hv := checked_sound allBlocks (by decide)
  refine ⟨?_, sharp_1, sharp_2, hv.2⟩
  intro n hn hn'
  have hu : n < 163841 := Nat.lt_succ_of_le hn'
  exact hv.1 n hn hu

end CertProof

theorem Conjectures.Collatz.AdjacentWindows0079Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let H := fun n : Nat => (run 500 n).2.1 + (run 500 n).2.2; let A := fun n : Nat => H (n+1) ≤ H n + 292 ∧ H n ≤ H (n+1) + 292; (∀ n : Nat, 161793 ≤ n → n ≤ 163840 → (run 500 n).1 = 1 ∧ (run 500 (n+1)).1 = 1 ∧ A n) ∧ H 162601 = H 162602 + 292 ∧ H 162601 = H 162600 + 292 ∧ ((List.range 2048).filter (fun i => H (161793+i) == H (161793+i+1))).length = 948) := by
  intro step run
  exact CertProof.result run rfl
