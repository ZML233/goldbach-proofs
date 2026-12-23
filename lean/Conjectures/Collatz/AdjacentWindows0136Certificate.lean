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
  (H (n + 1) ≤ H n + 274 ∧ H n ≤ H (n + 1) + 261)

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
  if x < 1024 ∧ y < 1024 ∧ y ≤ x + 274 ∧ x ≤ y + 261 then
    (if x == y then 1 else 0)
  else 1024

noncomputable def pairAt (n : Nat) : Nat :=
  pairCost (valueAt n) (valueAt (n + 1))

theorem pairAt_ok (n : Nat) (h : pairAt n < 1024) :
    Good n ∧ pairAt n = (if H n == H (n + 1) then 1 else 0) := by
  unfold pairAt pairCost at h ⊢
  by_cases hc :
      valueAt n < 1024 ∧ valueAt (n + 1) < 1024 ∧
      valueAt (n + 1) ≤ valueAt n + 274 ∧
      valueAt n ≤ valueAt (n + 1) + 261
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

theorem allBlocks : Checked 278529 2048 996 := by
  have h0 : Checked 278529 0 0 := emptyCheck 278529
  have h1 : Checked 278529 32 16 := appendCheck h0 278529 16 rfl (by decide +kernel)
  have h2 : Checked 278529 64 40 := appendCheck h1 278561 24 rfl (by decide +kernel)
  have h3 : Checked 278529 96 52 := appendCheck h2 278593 12 rfl (by decide +kernel)
  have h4 : Checked 278529 128 65 := appendCheck h3 278625 13 rfl (by decide +kernel)
  have h5 : Checked 278529 160 79 := appendCheck h4 278657 14 rfl (by decide +kernel)
  have h6 : Checked 278529 192 93 := appendCheck h5 278689 14 rfl (by decide +kernel)
  have h7 : Checked 278529 224 107 := appendCheck h6 278721 14 rfl (by decide +kernel)
  have h8 : Checked 278529 256 118 := appendCheck h7 278753 11 rfl (by decide +kernel)
  have h9 : Checked 278529 288 131 := appendCheck h8 278785 13 rfl (by decide +kernel)
  have h10 : Checked 278529 320 148 := appendCheck h9 278817 17 rfl (by decide +kernel)
  have h11 : Checked 278529 352 163 := appendCheck h10 278849 15 rfl (by decide +kernel)
  have h12 : Checked 278529 384 182 := appendCheck h11 278881 19 rfl (by decide +kernel)
  have h13 : Checked 278529 416 199 := appendCheck h12 278913 17 rfl (by decide +kernel)
  have h14 : Checked 278529 448 214 := appendCheck h13 278945 15 rfl (by decide +kernel)
  have h15 : Checked 278529 480 230 := appendCheck h14 278977 16 rfl (by decide +kernel)
  have h16 : Checked 278529 512 248 := appendCheck h15 279009 18 rfl (by decide +kernel)
  have h17 : Checked 278529 544 265 := appendCheck h16 279041 17 rfl (by decide +kernel)
  have h18 : Checked 278529 576 276 := appendCheck h17 279073 11 rfl (by decide +kernel)
  have h19 : Checked 278529 608 292 := appendCheck h18 279105 16 rfl (by decide +kernel)
  have h20 : Checked 278529 640 310 := appendCheck h19 279137 18 rfl (by decide +kernel)
  have h21 : Checked 278529 672 328 := appendCheck h20 279169 18 rfl (by decide +kernel)
  have h22 : Checked 278529 704 346 := appendCheck h21 279201 18 rfl (by decide +kernel)
  have h23 : Checked 278529 736 359 := appendCheck h22 279233 13 rfl (by decide +kernel)
  have h24 : Checked 278529 768 372 := appendCheck h23 279265 13 rfl (by decide +kernel)
  have h25 : Checked 278529 800 387 := appendCheck h24 279297 15 rfl (by decide +kernel)
  have h26 : Checked 278529 832 404 := appendCheck h25 279329 17 rfl (by decide +kernel)
  have h27 : Checked 278529 864 422 := appendCheck h26 279361 18 rfl (by decide +kernel)
  have h28 : Checked 278529 896 437 := appendCheck h27 279393 15 rfl (by decide +kernel)
  have h29 : Checked 278529 928 452 := appendCheck h28 279425 15 rfl (by decide +kernel)
  have h30 : Checked 278529 960 469 := appendCheck h29 279457 17 rfl (by decide +kernel)
  have h31 : Checked 278529 992 484 := appendCheck h30 279489 15 rfl (by decide +kernel)
  have h32 : Checked 278529 1024 501 := appendCheck h31 279521 17 rfl (by decide +kernel)
  have h33 : Checked 278529 1056 516 := appendCheck h32 279553 15 rfl (by decide +kernel)
  have h34 : Checked 278529 1088 532 := appendCheck h33 279585 16 rfl (by decide +kernel)
  have h35 : Checked 278529 1120 547 := appendCheck h34 279617 15 rfl (by decide +kernel)
  have h36 : Checked 278529 1152 560 := appendCheck h35 279649 13 rfl (by decide +kernel)
  have h37 : Checked 278529 1184 581 := appendCheck h36 279681 21 rfl (by decide +kernel)
  have h38 : Checked 278529 1216 596 := appendCheck h37 279713 15 rfl (by decide +kernel)
  have h39 : Checked 278529 1248 609 := appendCheck h38 279745 13 rfl (by decide +kernel)
  have h40 : Checked 278529 1280 623 := appendCheck h39 279777 14 rfl (by decide +kernel)
  have h41 : Checked 278529 1312 640 := appendCheck h40 279809 17 rfl (by decide +kernel)
  have h42 : Checked 278529 1344 658 := appendCheck h41 279841 18 rfl (by decide +kernel)
  have h43 : Checked 278529 1376 669 := appendCheck h42 279873 11 rfl (by decide +kernel)
  have h44 : Checked 278529 1408 685 := appendCheck h43 279905 16 rfl (by decide +kernel)
  have h45 : Checked 278529 1440 705 := appendCheck h44 279937 20 rfl (by decide +kernel)
  have h46 : Checked 278529 1472 720 := appendCheck h45 279969 15 rfl (by decide +kernel)
  have h47 : Checked 278529 1504 736 := appendCheck h46 280001 16 rfl (by decide +kernel)
  have h48 : Checked 278529 1536 747 := appendCheck h47 280033 11 rfl (by decide +kernel)
  have h49 : Checked 278529 1568 767 := appendCheck h48 280065 20 rfl (by decide +kernel)
  have h50 : Checked 278529 1600 780 := appendCheck h49 280097 13 rfl (by decide +kernel)
  have h51 : Checked 278529 1632 803 := appendCheck h50 280129 23 rfl (by decide +kernel)
  have h52 : Checked 278529 1664 821 := appendCheck h51 280161 18 rfl (by decide +kernel)
  have h53 : Checked 278529 1696 837 := appendCheck h52 280193 16 rfl (by decide +kernel)
  have h54 : Checked 278529 1728 851 := appendCheck h53 280225 14 rfl (by decide +kernel)
  have h55 : Checked 278529 1760 865 := appendCheck h54 280257 14 rfl (by decide +kernel)
  have h56 : Checked 278529 1792 878 := appendCheck h55 280289 13 rfl (by decide +kernel)
  have h57 : Checked 278529 1824 889 := appendCheck h56 280321 11 rfl (by decide +kernel)
  have h58 : Checked 278529 1856 906 := appendCheck h57 280353 17 rfl (by decide +kernel)
  have h59 : Checked 278529 1888 922 := appendCheck h58 280385 16 rfl (by decide +kernel)
  have h60 : Checked 278529 1920 934 := appendCheck h59 280417 12 rfl (by decide +kernel)
  have h61 : Checked 278529 1952 948 := appendCheck h60 280449 14 rfl (by decide +kernel)
  have h62 : Checked 278529 1984 968 := appendCheck h61 280481 20 rfl (by decide +kernel)
  have h63 : Checked 278529 2016 984 := appendCheck h62 280513 16 rfl (by decide +kernel)
  have h64 : Checked 278529 2048 996 := appendCheck h63 280545 12 rfl (by decide +kernel)
  exact h64

theorem sharp (i j d : Nat)
    (h : valueAt i < 1024 ∧ valueAt j < 1024 ∧
      valueAt i = valueAt j + d) :
    H i = H j + d := by
  rw [(valueAt_ok i h.1).2, (valueAt_ok j h.2.1).2]
  exact h.2.2

theorem sharp_1 : H 278979 = H 278980 + 261 := by
  exact sharp 278979 278980 261 (by decide +kernel)

theorem sharp_2 : H 280347 = H 280346 + 274 := by
  exact sharp 280347 280346 274 (by decide +kernel)

theorem result (r : Nat → Nat → State) (e : r = run) :
    let f := fun n : Nat => (r 500 n).2.1 + (r 500 n).2.2
    let A := fun n : Nat =>
      f (n + 1) ≤ f n + 274 ∧ f n ≤ f (n + 1) + 261
    (∀ n : Nat, 278529 ≤ n → n ≤ 280576 →
      (r 500 n).1 = 1 ∧ (r 500 (n + 1)).1 = 1 ∧ A n) ∧
    f 278979 = f 278980 + 261 ∧
    f 280347 = f 280346 + 274 ∧
    ((List.range 2048).filter
      (fun i => f (278529 + i) == f (278529 + i + 1))).length = 996 := by
  subst r
  have hv := checked_sound allBlocks (by decide)
  refine ⟨?_, sharp_1, sharp_2, hv.2⟩
  intro n hn hn'
  have hu : n < 280577 := Nat.lt_succ_of_le hn'
  exact hv.1 n hn hu

end CertProof

theorem Conjectures.Collatz.AdjacentWindows0136Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let H := fun n : Nat => (run 500 n).2.1 + (run 500 n).2.2; let A := fun n : Nat => H (n+1) ≤ H n + 274 ∧ H n ≤ H (n+1) + 261; (∀ n : Nat, 278529 ≤ n → n ≤ 280576 → (run 500 n).1 = 1 ∧ (run 500 (n+1)).1 = 1 ∧ A n) ∧ H 278979 = H 278980 + 261 ∧ H 280347 = H 280346 + 274 ∧ ((List.range 2048).filter (fun i => H (278529+i) == H (278529+i+1))).length = 996) := by
  intro step run
  exact CertProof.result run rfl
