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
  (H (n + 1) ≤ H n + 292 ∧ H n ≤ H (n + 1) + 318)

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
  if x < 1024 ∧ y < 1024 ∧ y ≤ x + 292 ∧ x ≤ y + 318 then
    (if x == y then 1 else 0)
  else 1024

noncomputable def pairAt (n : Nat) : Nat :=
  pairCost (valueAt n) (valueAt (n + 1))

theorem pairAt_ok (n : Nat) (h : pairAt n < 1024) :
    Good n ∧ pairAt n = (if H n == H (n + 1) then 1 else 0) := by
  unfold pairAt pairCost at h ⊢
  by_cases hc :
      valueAt n < 1024 ∧ valueAt (n + 1) < 1024 ∧
      valueAt (n + 1) ≤ valueAt n + 292 ∧
      valueAt n ≤ valueAt (n + 1) + 318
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

theorem allBlocks : Checked 323585 2048 978 := by
  have h0 : Checked 323585 0 0 := emptyCheck 323585
  have h1 : Checked 323585 32 13 := appendCheck h0 323585 13 rfl (by decide +kernel)
  have h2 : Checked 323585 64 26 := appendCheck h1 323617 13 rfl (by decide +kernel)
  have h3 : Checked 323585 96 37 := appendCheck h2 323649 11 rfl (by decide +kernel)
  have h4 : Checked 323585 128 51 := appendCheck h3 323681 14 rfl (by decide +kernel)
  have h5 : Checked 323585 160 64 := appendCheck h4 323713 13 rfl (by decide +kernel)
  have h6 : Checked 323585 192 79 := appendCheck h5 323745 15 rfl (by decide +kernel)
  have h7 : Checked 323585 224 95 := appendCheck h6 323777 16 rfl (by decide +kernel)
  have h8 : Checked 323585 256 108 := appendCheck h7 323809 13 rfl (by decide +kernel)
  have h9 : Checked 323585 288 120 := appendCheck h8 323841 12 rfl (by decide +kernel)
  have h10 : Checked 323585 320 134 := appendCheck h9 323873 14 rfl (by decide +kernel)
  have h11 : Checked 323585 352 146 := appendCheck h10 323905 12 rfl (by decide +kernel)
  have h12 : Checked 323585 384 163 := appendCheck h11 323937 17 rfl (by decide +kernel)
  have h13 : Checked 323585 416 183 := appendCheck h12 323969 20 rfl (by decide +kernel)
  have h14 : Checked 323585 448 204 := appendCheck h13 324001 21 rfl (by decide +kernel)
  have h15 : Checked 323585 480 220 := appendCheck h14 324033 16 rfl (by decide +kernel)
  have h16 : Checked 323585 512 231 := appendCheck h15 324065 11 rfl (by decide +kernel)
  have h17 : Checked 323585 544 248 := appendCheck h16 324097 17 rfl (by decide +kernel)
  have h18 : Checked 323585 576 265 := appendCheck h17 324129 17 rfl (by decide +kernel)
  have h19 : Checked 323585 608 280 := appendCheck h18 324161 15 rfl (by decide +kernel)
  have h20 : Checked 323585 640 297 := appendCheck h19 324193 17 rfl (by decide +kernel)
  have h21 : Checked 323585 672 312 := appendCheck h20 324225 15 rfl (by decide +kernel)
  have h22 : Checked 323585 704 327 := appendCheck h21 324257 15 rfl (by decide +kernel)
  have h23 : Checked 323585 736 341 := appendCheck h22 324289 14 rfl (by decide +kernel)
  have h24 : Checked 323585 768 351 := appendCheck h23 324321 10 rfl (by decide +kernel)
  have h25 : Checked 323585 800 364 := appendCheck h24 324353 13 rfl (by decide +kernel)
  have h26 : Checked 323585 832 381 := appendCheck h25 324385 17 rfl (by decide +kernel)
  have h27 : Checked 323585 864 399 := appendCheck h26 324417 18 rfl (by decide +kernel)
  have h28 : Checked 323585 896 417 := appendCheck h27 324449 18 rfl (by decide +kernel)
  have h29 : Checked 323585 928 436 := appendCheck h28 324481 19 rfl (by decide +kernel)
  have h30 : Checked 323585 960 456 := appendCheck h29 324513 20 rfl (by decide +kernel)
  have h31 : Checked 323585 992 476 := appendCheck h30 324545 20 rfl (by decide +kernel)
  have h32 : Checked 323585 1024 488 := appendCheck h31 324577 12 rfl (by decide +kernel)
  have h33 : Checked 323585 1056 501 := appendCheck h32 324609 13 rfl (by decide +kernel)
  have h34 : Checked 323585 1088 512 := appendCheck h33 324641 11 rfl (by decide +kernel)
  have h35 : Checked 323585 1120 525 := appendCheck h34 324673 13 rfl (by decide +kernel)
  have h36 : Checked 323585 1152 540 := appendCheck h35 324705 15 rfl (by decide +kernel)
  have h37 : Checked 323585 1184 554 := appendCheck h36 324737 14 rfl (by decide +kernel)
  have h38 : Checked 323585 1216 567 := appendCheck h37 324769 13 rfl (by decide +kernel)
  have h39 : Checked 323585 1248 580 := appendCheck h38 324801 13 rfl (by decide +kernel)
  have h40 : Checked 323585 1280 597 := appendCheck h39 324833 17 rfl (by decide +kernel)
  have h41 : Checked 323585 1312 615 := appendCheck h40 324865 18 rfl (by decide +kernel)
  have h42 : Checked 323585 1344 630 := appendCheck h41 324897 15 rfl (by decide +kernel)
  have h43 : Checked 323585 1376 645 := appendCheck h42 324929 15 rfl (by decide +kernel)
  have h44 : Checked 323585 1408 657 := appendCheck h43 324961 12 rfl (by decide +kernel)
  have h45 : Checked 323585 1440 671 := appendCheck h44 324993 14 rfl (by decide +kernel)
  have h46 : Checked 323585 1472 687 := appendCheck h45 325025 16 rfl (by decide +kernel)
  have h47 : Checked 323585 1504 708 := appendCheck h46 325057 21 rfl (by decide +kernel)
  have h48 : Checked 323585 1536 727 := appendCheck h47 325089 19 rfl (by decide +kernel)
  have h49 : Checked 323585 1568 748 := appendCheck h48 325121 21 rfl (by decide +kernel)
  have h50 : Checked 323585 1600 765 := appendCheck h49 325153 17 rfl (by decide +kernel)
  have h51 : Checked 323585 1632 786 := appendCheck h50 325185 21 rfl (by decide +kernel)
  have h52 : Checked 323585 1664 802 := appendCheck h51 325217 16 rfl (by decide +kernel)
  have h53 : Checked 323585 1696 815 := appendCheck h52 325249 13 rfl (by decide +kernel)
  have h54 : Checked 323585 1728 833 := appendCheck h53 325281 18 rfl (by decide +kernel)
  have h55 : Checked 323585 1760 847 := appendCheck h54 325313 14 rfl (by decide +kernel)
  have h56 : Checked 323585 1792 862 := appendCheck h55 325345 15 rfl (by decide +kernel)
  have h57 : Checked 323585 1824 873 := appendCheck h56 325377 11 rfl (by decide +kernel)
  have h58 : Checked 323585 1856 892 := appendCheck h57 325409 19 rfl (by decide +kernel)
  have h59 : Checked 323585 1888 906 := appendCheck h58 325441 14 rfl (by decide +kernel)
  have h60 : Checked 323585 1920 918 := appendCheck h59 325473 12 rfl (by decide +kernel)
  have h61 : Checked 323585 1952 936 := appendCheck h60 325505 18 rfl (by decide +kernel)
  have h62 : Checked 323585 1984 954 := appendCheck h61 325537 18 rfl (by decide +kernel)
  have h63 : Checked 323585 2016 966 := appendCheck h62 325569 12 rfl (by decide +kernel)
  have h64 : Checked 323585 2048 978 := appendCheck h63 325601 12 rfl (by decide +kernel)
  exact h64

theorem sharp (i j d : Nat)
    (h : valueAt i < 1024 ∧ valueAt j < 1024 ∧
      valueAt i = valueAt j + d) :
    H i = H j + d := by
  rw [(valueAt_ok i h.1).2, (valueAt_ok j h.2.1).2]
  exact h.2.2

theorem sharp_1 : H 324551 = H 324552 + 318 := by
  exact sharp 324551 324552 318 (by decide +kernel)

theorem sharp_2 : H 324551 = H 324550 + 292 := by
  exact sharp 324551 324550 292 (by decide +kernel)

theorem result (r : Nat → Nat → State) (e : r = run) :
    let f := fun n : Nat => (r 500 n).2.1 + (r 500 n).2.2
    let A := fun n : Nat =>
      f (n + 1) ≤ f n + 292 ∧ f n ≤ f (n + 1) + 318
    (∀ n : Nat, 323585 ≤ n → n ≤ 325632 →
      (r 500 n).1 = 1 ∧ (r 500 (n + 1)).1 = 1 ∧ A n) ∧
    f 324551 = f 324552 + 318 ∧
    f 324551 = f 324550 + 292 ∧
    ((List.range 2048).filter
      (fun i => f (323585 + i) == f (323585 + i + 1))).length = 978 := by
  subst r
  have hv := checked_sound allBlocks (by decide)
  refine ⟨?_, sharp_1, sharp_2, hv.2⟩
  intro n hn hn'
  have hu : n < 325633 := Nat.lt_succ_of_le hn'
  exact hv.1 n hn hu

end CertProof

theorem Conjectures.Collatz.AdjacentWindows0158Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let H := fun n : Nat => (run 500 n).2.1 + (run 500 n).2.2; let A := fun n : Nat => H (n+1) ≤ H n + 292 ∧ H n ≤ H (n+1) + 318; (∀ n : Nat, 323585 ≤ n → n ≤ 325632 → (run 500 n).1 = 1 ∧ (run 500 (n+1)).1 = 1 ∧ A n) ∧ H 324551 = H 324552 + 318 ∧ H 324551 = H 324550 + 292 ∧ ((List.range 2048).filter (fun i => H (323585+i) == H (323585+i+1))).length = 978) := by
  intro step run
  exact CertProof.result run rfl
