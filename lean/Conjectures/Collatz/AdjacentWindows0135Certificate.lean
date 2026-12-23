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
  (H (n + 1) ≤ H n + 318 ∧ H n ≤ H (n + 1) + 256)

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
  if x < 1024 ∧ y < 1024 ∧ y ≤ x + 318 ∧ x ≤ y + 256 then
    (if x == y then 1 else 0)
  else 1024

noncomputable def pairAt (n : Nat) : Nat :=
  pairCost (valueAt n) (valueAt (n + 1))

theorem pairAt_ok (n : Nat) (h : pairAt n < 1024) :
    Good n ∧ pairAt n = (if H n == H (n + 1) then 1 else 0) := by
  unfold pairAt pairCost at h ⊢
  by_cases hc :
      valueAt n < 1024 ∧ valueAt (n + 1) < 1024 ∧
      valueAt (n + 1) ≤ valueAt n + 318 ∧
      valueAt n ≤ valueAt (n + 1) + 256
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

theorem allBlocks : Checked 276481 2048 937 := by
  have h0 : Checked 276481 0 0 := emptyCheck 276481
  have h1 : Checked 276481 32 12 := appendCheck h0 276481 12 rfl (by decide +kernel)
  have h2 : Checked 276481 64 25 := appendCheck h1 276513 13 rfl (by decide +kernel)
  have h3 : Checked 276481 96 38 := appendCheck h2 276545 13 rfl (by decide +kernel)
  have h4 : Checked 276481 128 50 := appendCheck h3 276577 12 rfl (by decide +kernel)
  have h5 : Checked 276481 160 63 := appendCheck h4 276609 13 rfl (by decide +kernel)
  have h6 : Checked 276481 192 75 := appendCheck h5 276641 12 rfl (by decide +kernel)
  have h7 : Checked 276481 224 93 := appendCheck h6 276673 18 rfl (by decide +kernel)
  have h8 : Checked 276481 256 105 := appendCheck h7 276705 12 rfl (by decide +kernel)
  have h9 : Checked 276481 288 119 := appendCheck h8 276737 14 rfl (by decide +kernel)
  have h10 : Checked 276481 320 133 := appendCheck h9 276769 14 rfl (by decide +kernel)
  have h11 : Checked 276481 352 148 := appendCheck h10 276801 15 rfl (by decide +kernel)
  have h12 : Checked 276481 384 167 := appendCheck h11 276833 19 rfl (by decide +kernel)
  have h13 : Checked 276481 416 182 := appendCheck h12 276865 15 rfl (by decide +kernel)
  have h14 : Checked 276481 448 199 := appendCheck h13 276897 17 rfl (by decide +kernel)
  have h15 : Checked 276481 480 216 := appendCheck h14 276929 17 rfl (by decide +kernel)
  have h16 : Checked 276481 512 234 := appendCheck h15 276961 18 rfl (by decide +kernel)
  have h17 : Checked 276481 544 248 := appendCheck h16 276993 14 rfl (by decide +kernel)
  have h18 : Checked 276481 576 267 := appendCheck h17 277025 19 rfl (by decide +kernel)
  have h19 : Checked 276481 608 283 := appendCheck h18 277057 16 rfl (by decide +kernel)
  have h20 : Checked 276481 640 296 := appendCheck h19 277089 13 rfl (by decide +kernel)
  have h21 : Checked 276481 672 311 := appendCheck h20 277121 15 rfl (by decide +kernel)
  have h22 : Checked 276481 704 328 := appendCheck h21 277153 17 rfl (by decide +kernel)
  have h23 : Checked 276481 736 340 := appendCheck h22 277185 12 rfl (by decide +kernel)
  have h24 : Checked 276481 768 353 := appendCheck h23 277217 13 rfl (by decide +kernel)
  have h25 : Checked 276481 800 366 := appendCheck h24 277249 13 rfl (by decide +kernel)
  have h26 : Checked 276481 832 383 := appendCheck h25 277281 17 rfl (by decide +kernel)
  have h27 : Checked 276481 864 398 := appendCheck h26 277313 15 rfl (by decide +kernel)
  have h28 : Checked 276481 896 413 := appendCheck h27 277345 15 rfl (by decide +kernel)
  have h29 : Checked 276481 928 427 := appendCheck h28 277377 14 rfl (by decide +kernel)
  have h30 : Checked 276481 960 442 := appendCheck h29 277409 15 rfl (by decide +kernel)
  have h31 : Checked 276481 992 459 := appendCheck h30 277441 17 rfl (by decide +kernel)
  have h32 : Checked 276481 1024 475 := appendCheck h31 277473 16 rfl (by decide +kernel)
  have h33 : Checked 276481 1056 487 := appendCheck h32 277505 12 rfl (by decide +kernel)
  have h34 : Checked 276481 1088 499 := appendCheck h33 277537 12 rfl (by decide +kernel)
  have h35 : Checked 276481 1120 513 := appendCheck h34 277569 14 rfl (by decide +kernel)
  have h36 : Checked 276481 1152 528 := appendCheck h35 277601 15 rfl (by decide +kernel)
  have h37 : Checked 276481 1184 542 := appendCheck h36 277633 14 rfl (by decide +kernel)
  have h38 : Checked 276481 1216 554 := appendCheck h37 277665 12 rfl (by decide +kernel)
  have h39 : Checked 276481 1248 568 := appendCheck h38 277697 14 rfl (by decide +kernel)
  have h40 : Checked 276481 1280 580 := appendCheck h39 277729 12 rfl (by decide +kernel)
  have h41 : Checked 276481 1312 592 := appendCheck h40 277761 12 rfl (by decide +kernel)
  have h42 : Checked 276481 1344 606 := appendCheck h41 277793 14 rfl (by decide +kernel)
  have h43 : Checked 276481 1376 620 := appendCheck h42 277825 14 rfl (by decide +kernel)
  have h44 : Checked 276481 1408 634 := appendCheck h43 277857 14 rfl (by decide +kernel)
  have h45 : Checked 276481 1440 647 := appendCheck h44 277889 13 rfl (by decide +kernel)
  have h46 : Checked 276481 1472 666 := appendCheck h45 277921 19 rfl (by decide +kernel)
  have h47 : Checked 276481 1504 679 := appendCheck h46 277953 13 rfl (by decide +kernel)
  have h48 : Checked 276481 1536 695 := appendCheck h47 277985 16 rfl (by decide +kernel)
  have h49 : Checked 276481 1568 710 := appendCheck h48 278017 15 rfl (by decide +kernel)
  have h50 : Checked 276481 1600 725 := appendCheck h49 278049 15 rfl (by decide +kernel)
  have h51 : Checked 276481 1632 740 := appendCheck h50 278081 15 rfl (by decide +kernel)
  have h52 : Checked 276481 1664 756 := appendCheck h51 278113 16 rfl (by decide +kernel)
  have h53 : Checked 276481 1696 772 := appendCheck h52 278145 16 rfl (by decide +kernel)
  have h54 : Checked 276481 1728 787 := appendCheck h53 278177 15 rfl (by decide +kernel)
  have h55 : Checked 276481 1760 803 := appendCheck h54 278209 16 rfl (by decide +kernel)
  have h56 : Checked 276481 1792 820 := appendCheck h55 278241 17 rfl (by decide +kernel)
  have h57 : Checked 276481 1824 836 := appendCheck h56 278273 16 rfl (by decide +kernel)
  have h58 : Checked 276481 1856 854 := appendCheck h57 278305 18 rfl (by decide +kernel)
  have h59 : Checked 276481 1888 868 := appendCheck h58 278337 14 rfl (by decide +kernel)
  have h60 : Checked 276481 1920 885 := appendCheck h59 278369 17 rfl (by decide +kernel)
  have h61 : Checked 276481 1952 897 := appendCheck h60 278401 12 rfl (by decide +kernel)
  have h62 : Checked 276481 1984 909 := appendCheck h61 278433 12 rfl (by decide +kernel)
  have h63 : Checked 276481 2016 921 := appendCheck h62 278465 12 rfl (by decide +kernel)
  have h64 : Checked 276481 2048 937 := appendCheck h63 278497 16 rfl (by decide +kernel)
  exact h64

theorem sharp (i j d : Nat)
    (h : valueAt i < 1024 ∧ valueAt j < 1024 ∧
      valueAt i = valueAt j + d) :
    H i = H j + d := by
  rw [(valueAt_ok i h.1).2, (valueAt_ok j h.2.1).2]
  exact h.2.2

theorem sharp_1 : H 276703 = H 276704 + 256 := by
  exact sharp 276703 276704 256 (by decide +kernel)

theorem sharp_2 : H 277615 = H 277614 + 318 := by
  exact sharp 277615 277614 318 (by decide +kernel)

theorem result (r : Nat → Nat → State) (e : r = run) :
    let f := fun n : Nat => (r 500 n).2.1 + (r 500 n).2.2
    let A := fun n : Nat =>
      f (n + 1) ≤ f n + 318 ∧ f n ≤ f (n + 1) + 256
    (∀ n : Nat, 276481 ≤ n → n ≤ 278528 →
      (r 500 n).1 = 1 ∧ (r 500 (n + 1)).1 = 1 ∧ A n) ∧
    f 276703 = f 276704 + 256 ∧
    f 277615 = f 277614 + 318 ∧
    ((List.range 2048).filter
      (fun i => f (276481 + i) == f (276481 + i + 1))).length = 937 := by
  subst r
  have hv := checked_sound allBlocks (by decide)
  refine ⟨?_, sharp_1, sharp_2, hv.2⟩
  intro n hn hn'
  have hu : n < 278529 := Nat.lt_succ_of_le hn'
  exact hv.1 n hn hu

end CertProof

theorem Conjectures.Collatz.AdjacentWindows0135Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let H := fun n : Nat => (run 500 n).2.1 + (run 500 n).2.2; let A := fun n : Nat => H (n+1) ≤ H n + 318 ∧ H n ≤ H (n+1) + 256; (∀ n : Nat, 276481 ≤ n → n ≤ 278528 → (run 500 n).1 = 1 ∧ (run 500 (n+1)).1 = 1 ∧ A n) ∧ H 276703 = H 276704 + 256 ∧ H 277615 = H 277614 + 318 ∧ ((List.range 2048).filter (fun i => H (276481+i) == H (276481+i+1))).length = 937) := by
  intro step run
  exact CertProof.result run rfl
