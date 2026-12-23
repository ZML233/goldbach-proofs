import Mathlib


namespace Collatz0140Proof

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
  (H (n + 1) ≤ H n + 344 ∧ H n ≤ H (n + 1) + 344)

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
  if x < 1024 ∧ y < 1024 ∧ y ≤ x + 344 ∧ x ≤ y + 344 then
    (if x == y then 1 else 0)
  else 1024

noncomputable def pairAt (n : Nat) : Nat :=
  pairCost (valueAt n) (valueAt (n + 1))

theorem pairAt_ok (n : Nat) (h : pairAt n < 1024) :
    Good n ∧ pairAt n = (if H n == H (n + 1) then 1 else 0) := by
  unfold pairAt pairCost at h ⊢
  by_cases hc :
      valueAt n < 1024 ∧ valueAt (n + 1) < 1024 ∧
      valueAt (n + 1) ≤ valueAt n + 344 ∧
      valueAt n ≤ valueAt (n + 1) + 344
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

theorem allBlocks : Checked 286721 2048 958 := by
  have h0 : Checked 286721 0 0 := emptyCheck 286721
  have h1 : Checked 286721 32 15 := appendCheck h0 286721 15 rfl (by decide +kernel)
  have h2 : Checked 286721 64 26 := appendCheck h1 286753 11 rfl (by decide +kernel)
  have h3 : Checked 286721 96 37 := appendCheck h2 286785 11 rfl (by decide +kernel)
  have h4 : Checked 286721 128 49 := appendCheck h3 286817 12 rfl (by decide +kernel)
  have h5 : Checked 286721 160 64 := appendCheck h4 286849 15 rfl (by decide +kernel)
  have h6 : Checked 286721 192 76 := appendCheck h5 286881 12 rfl (by decide +kernel)
  have h7 : Checked 286721 224 89 := appendCheck h6 286913 13 rfl (by decide +kernel)
  have h8 : Checked 286721 256 105 := appendCheck h7 286945 16 rfl (by decide +kernel)
  have h9 : Checked 286721 288 119 := appendCheck h8 286977 14 rfl (by decide +kernel)
  have h10 : Checked 286721 320 134 := appendCheck h9 287009 15 rfl (by decide +kernel)
  have h11 : Checked 286721 352 147 := appendCheck h10 287041 13 rfl (by decide +kernel)
  have h12 : Checked 286721 384 160 := appendCheck h11 287073 13 rfl (by decide +kernel)
  have h13 : Checked 286721 416 180 := appendCheck h12 287105 20 rfl (by decide +kernel)
  have h14 : Checked 286721 448 198 := appendCheck h13 287137 18 rfl (by decide +kernel)
  have h15 : Checked 286721 480 213 := appendCheck h14 287169 15 rfl (by decide +kernel)
  have h16 : Checked 286721 512 226 := appendCheck h15 287201 13 rfl (by decide +kernel)
  have h17 : Checked 286721 544 248 := appendCheck h16 287233 22 rfl (by decide +kernel)
  have h18 : Checked 286721 576 264 := appendCheck h17 287265 16 rfl (by decide +kernel)
  have h19 : Checked 286721 608 282 := appendCheck h18 287297 18 rfl (by decide +kernel)
  have h20 : Checked 286721 640 298 := appendCheck h19 287329 16 rfl (by decide +kernel)
  have h21 : Checked 286721 672 313 := appendCheck h20 287361 15 rfl (by decide +kernel)
  have h22 : Checked 286721 704 326 := appendCheck h21 287393 13 rfl (by decide +kernel)
  have h23 : Checked 286721 736 342 := appendCheck h22 287425 16 rfl (by decide +kernel)
  have h24 : Checked 286721 768 360 := appendCheck h23 287457 18 rfl (by decide +kernel)
  have h25 : Checked 286721 800 373 := appendCheck h24 287489 13 rfl (by decide +kernel)
  have h26 : Checked 286721 832 385 := appendCheck h25 287521 12 rfl (by decide +kernel)
  have h27 : Checked 286721 864 401 := appendCheck h26 287553 16 rfl (by decide +kernel)
  have h28 : Checked 286721 896 419 := appendCheck h27 287585 18 rfl (by decide +kernel)
  have h29 : Checked 286721 928 433 := appendCheck h28 287617 14 rfl (by decide +kernel)
  have h30 : Checked 286721 960 448 := appendCheck h29 287649 15 rfl (by decide +kernel)
  have h31 : Checked 286721 992 461 := appendCheck h30 287681 13 rfl (by decide +kernel)
  have h32 : Checked 286721 1024 476 := appendCheck h31 287713 15 rfl (by decide +kernel)
  have h33 : Checked 286721 1056 489 := appendCheck h32 287745 13 rfl (by decide +kernel)
  have h34 : Checked 286721 1088 501 := appendCheck h33 287777 12 rfl (by decide +kernel)
  have h35 : Checked 286721 1120 516 := appendCheck h34 287809 15 rfl (by decide +kernel)
  have h36 : Checked 286721 1152 531 := appendCheck h35 287841 15 rfl (by decide +kernel)
  have h37 : Checked 286721 1184 551 := appendCheck h36 287873 20 rfl (by decide +kernel)
  have h38 : Checked 286721 1216 564 := appendCheck h37 287905 13 rfl (by decide +kernel)
  have h39 : Checked 286721 1248 579 := appendCheck h38 287937 15 rfl (by decide +kernel)
  have h40 : Checked 286721 1280 595 := appendCheck h39 287969 16 rfl (by decide +kernel)
  have h41 : Checked 286721 1312 610 := appendCheck h40 288001 15 rfl (by decide +kernel)
  have h42 : Checked 286721 1344 623 := appendCheck h41 288033 13 rfl (by decide +kernel)
  have h43 : Checked 286721 1376 641 := appendCheck h42 288065 18 rfl (by decide +kernel)
  have h44 : Checked 286721 1408 657 := appendCheck h43 288097 16 rfl (by decide +kernel)
  have h45 : Checked 286721 1440 671 := appendCheck h44 288129 14 rfl (by decide +kernel)
  have h46 : Checked 286721 1472 683 := appendCheck h45 288161 12 rfl (by decide +kernel)
  have h47 : Checked 286721 1504 697 := appendCheck h46 288193 14 rfl (by decide +kernel)
  have h48 : Checked 286721 1536 708 := appendCheck h47 288225 11 rfl (by decide +kernel)
  have h49 : Checked 286721 1568 720 := appendCheck h48 288257 12 rfl (by decide +kernel)
  have h50 : Checked 286721 1600 733 := appendCheck h49 288289 13 rfl (by decide +kernel)
  have h51 : Checked 286721 1632 747 := appendCheck h50 288321 14 rfl (by decide +kernel)
  have h52 : Checked 286721 1664 765 := appendCheck h51 288353 18 rfl (by decide +kernel)
  have h53 : Checked 286721 1696 784 := appendCheck h52 288385 19 rfl (by decide +kernel)
  have h54 : Checked 286721 1728 798 := appendCheck h53 288417 14 rfl (by decide +kernel)
  have h55 : Checked 286721 1760 820 := appendCheck h54 288449 22 rfl (by decide +kernel)
  have h56 : Checked 286721 1792 839 := appendCheck h55 288481 19 rfl (by decide +kernel)
  have h57 : Checked 286721 1824 851 := appendCheck h56 288513 12 rfl (by decide +kernel)
  have h58 : Checked 286721 1856 866 := appendCheck h57 288545 15 rfl (by decide +kernel)
  have h59 : Checked 286721 1888 877 := appendCheck h58 288577 11 rfl (by decide +kernel)
  have h60 : Checked 286721 1920 896 := appendCheck h59 288609 19 rfl (by decide +kernel)
  have h61 : Checked 286721 1952 916 := appendCheck h60 288641 20 rfl (by decide +kernel)
  have h62 : Checked 286721 1984 930 := appendCheck h61 288673 14 rfl (by decide +kernel)
  have h63 : Checked 286721 2016 944 := appendCheck h62 288705 14 rfl (by decide +kernel)
  have h64 : Checked 286721 2048 958 := appendCheck h63 288737 14 rfl (by decide +kernel)
  exact h64

theorem sharp (i j : Nat)
    (h : valueAt i < 1024 ∧ valueAt j < 1024 ∧
      valueAt i = valueAt j + 344) :
    H i = H j + 344 := by
  rw [(valueAt_ok i h.1).2, (valueAt_ok j h.2.1).2]
  exact h.2.2

theorem sharp_right : H 288615 = H 288616 + 344 := by
  exact sharp 288615 288616 (by decide +kernel)

theorem sharp_left : H 288615 = H 288614 + 344 := by
  exact sharp 288615 288614 (by decide +kernel)

theorem result (r : Nat → Nat → State) (e : r = run) :
    let f := fun n : Nat => (r 500 n).2.1 + (r 500 n).2.2
    let A := fun n : Nat =>
      f (n + 1) ≤ f n + 344 ∧ f n ≤ f (n + 1) + 344
    (∀ n : Nat, 286721 ≤ n → n ≤ 288768 →
      (r 500 n).1 = 1 ∧ (r 500 (n + 1)).1 = 1 ∧ A n) ∧
    f 288615 = f 288616 + 344 ∧
    f 288615 = f 288614 + 344 ∧
    ((List.range 2048).filter
      (fun i => f (286721 + i) == f (286721 + i + 1))).length = 958 := by
  subst r
  have hv := checked_sound allBlocks (by decide)
  refine ⟨?_, sharp_right, sharp_left, hv.2⟩
  intro n hn hn'
  have hu : n < 288769 := Nat.lt_succ_of_le hn'
  exact hv.1 n hn hu

end Collatz0140Proof

theorem Conjectures.Collatz.AdjacentWindows0140Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let H := fun n : Nat => (run 500 n).2.1 + (run 500 n).2.2; let A := fun n : Nat => H (n+1) ≤ H n + 344 ∧ H n ≤ H (n+1) + 344; (∀ n : Nat, 286721 ≤ n → n ≤ 288768 → (run 500 n).1 = 1 ∧ (run 500 (n+1)).1 = 1 ∧ A n) ∧ H 288615 = H 288616 + 344 ∧ H 288615 = H 288614 + 344 ∧ ((List.range 2048).filter (fun i => H (286721+i) == H (286721+i+1))).length = 958) := by
  intro step run
  exact Collatz0140Proof.result run rfl
