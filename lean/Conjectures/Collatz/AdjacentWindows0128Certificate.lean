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
  (H (n + 1) ≤ H n + 282 ∧ H n ≤ H (n + 1) + 362)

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
  if x < 1024 ∧ y < 1024 ∧ y ≤ x + 282 ∧ x ≤ y + 362 then
    (if x == y then 1 else 0)
  else 1024

noncomputable def pairAt (n : Nat) : Nat :=
  pairCost (valueAt n) (valueAt (n + 1))

theorem pairAt_ok (n : Nat) (h : pairAt n < 1024) :
    Good n ∧ pairAt n = (if H n == H (n + 1) then 1 else 0) := by
  unfold pairAt pairCost at h ⊢
  by_cases hc :
      valueAt n < 1024 ∧ valueAt (n + 1) < 1024 ∧
      valueAt (n + 1) ≤ valueAt n + 282 ∧
      valueAt n ≤ valueAt (n + 1) + 362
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

theorem allBlocks : Checked 262145 2048 967 := by
  have h0 : Checked 262145 0 0 := emptyCheck 262145
  have h1 : Checked 262145 32 21 := appendCheck h0 262145 21 rfl (by decide +kernel)
  have h2 : Checked 262145 64 32 := appendCheck h1 262177 11 rfl (by decide +kernel)
  have h3 : Checked 262145 96 45 := appendCheck h2 262209 13 rfl (by decide +kernel)
  have h4 : Checked 262145 128 56 := appendCheck h3 262241 11 rfl (by decide +kernel)
  have h5 : Checked 262145 160 71 := appendCheck h4 262273 15 rfl (by decide +kernel)
  have h6 : Checked 262145 192 85 := appendCheck h5 262305 14 rfl (by decide +kernel)
  have h7 : Checked 262145 224 97 := appendCheck h6 262337 12 rfl (by decide +kernel)
  have h8 : Checked 262145 256 112 := appendCheck h7 262369 15 rfl (by decide +kernel)
  have h9 : Checked 262145 288 124 := appendCheck h8 262401 12 rfl (by decide +kernel)
  have h10 : Checked 262145 320 138 := appendCheck h9 262433 14 rfl (by decide +kernel)
  have h11 : Checked 262145 352 149 := appendCheck h10 262465 11 rfl (by decide +kernel)
  have h12 : Checked 262145 384 163 := appendCheck h11 262497 14 rfl (by decide +kernel)
  have h13 : Checked 262145 416 184 := appendCheck h12 262529 21 rfl (by decide +kernel)
  have h14 : Checked 262145 448 197 := appendCheck h13 262561 13 rfl (by decide +kernel)
  have h15 : Checked 262145 480 211 := appendCheck h14 262593 14 rfl (by decide +kernel)
  have h16 : Checked 262145 512 223 := appendCheck h15 262625 12 rfl (by decide +kernel)
  have h17 : Checked 262145 544 238 := appendCheck h16 262657 15 rfl (by decide +kernel)
  have h18 : Checked 262145 576 249 := appendCheck h17 262689 11 rfl (by decide +kernel)
  have h19 : Checked 262145 608 263 := appendCheck h18 262721 14 rfl (by decide +kernel)
  have h20 : Checked 262145 640 280 := appendCheck h19 262753 17 rfl (by decide +kernel)
  have h21 : Checked 262145 672 297 := appendCheck h20 262785 17 rfl (by decide +kernel)
  have h22 : Checked 262145 704 311 := appendCheck h21 262817 14 rfl (by decide +kernel)
  have h23 : Checked 262145 736 328 := appendCheck h22 262849 17 rfl (by decide +kernel)
  have h24 : Checked 262145 768 340 := appendCheck h23 262881 12 rfl (by decide +kernel)
  have h25 : Checked 262145 800 352 := appendCheck h24 262913 12 rfl (by decide +kernel)
  have h26 : Checked 262145 832 373 := appendCheck h25 262945 21 rfl (by decide +kernel)
  have h27 : Checked 262145 864 392 := appendCheck h26 262977 19 rfl (by decide +kernel)
  have h28 : Checked 262145 896 413 := appendCheck h27 263009 21 rfl (by decide +kernel)
  have h29 : Checked 262145 928 426 := appendCheck h28 263041 13 rfl (by decide +kernel)
  have h30 : Checked 262145 960 440 := appendCheck h29 263073 14 rfl (by decide +kernel)
  have h31 : Checked 262145 992 454 := appendCheck h30 263105 14 rfl (by decide +kernel)
  have h32 : Checked 262145 1024 471 := appendCheck h31 263137 17 rfl (by decide +kernel)
  have h33 : Checked 262145 1056 485 := appendCheck h32 263169 14 rfl (by decide +kernel)
  have h34 : Checked 262145 1088 501 := appendCheck h33 263201 16 rfl (by decide +kernel)
  have h35 : Checked 262145 1120 515 := appendCheck h34 263233 14 rfl (by decide +kernel)
  have h36 : Checked 262145 1152 527 := appendCheck h35 263265 12 rfl (by decide +kernel)
  have h37 : Checked 262145 1184 543 := appendCheck h36 263297 16 rfl (by decide +kernel)
  have h38 : Checked 262145 1216 558 := appendCheck h37 263329 15 rfl (by decide +kernel)
  have h39 : Checked 262145 1248 574 := appendCheck h38 263361 16 rfl (by decide +kernel)
  have h40 : Checked 262145 1280 590 := appendCheck h39 263393 16 rfl (by decide +kernel)
  have h41 : Checked 262145 1312 608 := appendCheck h40 263425 18 rfl (by decide +kernel)
  have h42 : Checked 262145 1344 625 := appendCheck h41 263457 17 rfl (by decide +kernel)
  have h43 : Checked 262145 1376 637 := appendCheck h42 263489 12 rfl (by decide +kernel)
  have h44 : Checked 262145 1408 653 := appendCheck h43 263521 16 rfl (by decide +kernel)
  have h45 : Checked 262145 1440 671 := appendCheck h44 263553 18 rfl (by decide +kernel)
  have h46 : Checked 262145 1472 686 := appendCheck h45 263585 15 rfl (by decide +kernel)
  have h47 : Checked 262145 1504 701 := appendCheck h46 263617 15 rfl (by decide +kernel)
  have h48 : Checked 262145 1536 713 := appendCheck h47 263649 12 rfl (by decide +kernel)
  have h49 : Checked 262145 1568 727 := appendCheck h48 263681 14 rfl (by decide +kernel)
  have h50 : Checked 262145 1600 743 := appendCheck h49 263713 16 rfl (by decide +kernel)
  have h51 : Checked 262145 1632 761 := appendCheck h50 263745 18 rfl (by decide +kernel)
  have h52 : Checked 262145 1664 775 := appendCheck h51 263777 14 rfl (by decide +kernel)
  have h53 : Checked 262145 1696 796 := appendCheck h52 263809 21 rfl (by decide +kernel)
  have h54 : Checked 262145 1728 814 := appendCheck h53 263841 18 rfl (by decide +kernel)
  have h55 : Checked 262145 1760 833 := appendCheck h54 263873 19 rfl (by decide +kernel)
  have h56 : Checked 262145 1792 849 := appendCheck h55 263905 16 rfl (by decide +kernel)
  have h57 : Checked 262145 1824 862 := appendCheck h56 263937 13 rfl (by decide +kernel)
  have h58 : Checked 262145 1856 879 := appendCheck h57 263969 17 rfl (by decide +kernel)
  have h59 : Checked 262145 1888 892 := appendCheck h58 264001 13 rfl (by decide +kernel)
  have h60 : Checked 262145 1920 907 := appendCheck h59 264033 15 rfl (by decide +kernel)
  have h61 : Checked 262145 1952 924 := appendCheck h60 264065 17 rfl (by decide +kernel)
  have h62 : Checked 262145 1984 940 := appendCheck h61 264097 16 rfl (by decide +kernel)
  have h63 : Checked 262145 2016 956 := appendCheck h62 264129 16 rfl (by decide +kernel)
  have h64 : Checked 262145 2048 967 := appendCheck h63 264161 11 rfl (by decide +kernel)
  exact h64

theorem sharp (i j d : Nat)
    (h : valueAt i < 1024 ∧ valueAt j < 1024 ∧
      valueAt i = valueAt j + d) :
    H i = H j + d := by
  rw [(valueAt_ok i h.1).2, (valueAt_ok j h.2.1).2]
  exact h.2.2

theorem sharp_1 : H 263103 = H 263104 + 362 := by
  exact sharp 263103 263104 362 (by decide +kernel)

theorem sharp_2 : H 263103 = H 263102 + 282 := by
  exact sharp 263103 263102 282 (by decide +kernel)

theorem result (r : Nat → Nat → State) (e : r = run) :
    let f := fun n : Nat => (r 500 n).2.1 + (r 500 n).2.2
    let A := fun n : Nat =>
      f (n + 1) ≤ f n + 282 ∧ f n ≤ f (n + 1) + 362
    (∀ n : Nat, 262145 ≤ n → n ≤ 264192 →
      (r 500 n).1 = 1 ∧ (r 500 (n + 1)).1 = 1 ∧ A n) ∧
    f 263103 = f 263104 + 362 ∧
    f 263103 = f 263102 + 282 ∧
    ((List.range 2048).filter
      (fun i => f (262145 + i) == f (262145 + i + 1))).length = 967 := by
  subst r
  have hv := checked_sound allBlocks (by decide)
  refine ⟨?_, sharp_1, sharp_2, hv.2⟩
  intro n hn hn'
  have hu : n < 264193 := Nat.lt_succ_of_le hn'
  exact hv.1 n hn hu

end CertProof

theorem Conjectures.Collatz.AdjacentWindows0128Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let H := fun n : Nat => (run 500 n).2.1 + (run 500 n).2.2; let A := fun n : Nat => H (n+1) ≤ H n + 282 ∧ H n ≤ H (n+1) + 362; (∀ n : Nat, 262145 ≤ n → n ≤ 264192 → (run 500 n).1 = 1 ∧ (run 500 (n+1)).1 = 1 ∧ A n) ∧ H 263103 = H 263104 + 362 ∧ H 263103 = H 263102 + 282 ∧ ((List.range 2048).filter (fun i => H (262145+i) == H (262145+i+1))).length = 967) := by
  intro step run
  exact CertProof.result run rfl
