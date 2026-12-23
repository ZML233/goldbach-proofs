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
  (H (n + 1) ≤ H n + 305 ∧ H n ≤ H (n + 1) + 261)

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
  if x < 1024 ∧ y < 1024 ∧ y ≤ x + 305 ∧ x ≤ y + 261 then
    (if x == y then 1 else 0)
  else 1024

noncomputable def pairAt (n : Nat) : Nat :=
  pairCost (valueAt n) (valueAt (n + 1))

theorem pairAt_ok (n : Nat) (h : pairAt n < 1024) :
    Good n ∧ pairAt n = (if H n == H (n + 1) then 1 else 0) := by
  unfold pairAt pairCost at h ⊢
  by_cases hc :
      valueAt n < 1024 ∧ valueAt (n + 1) < 1024 ∧
      valueAt (n + 1) ≤ valueAt n + 305 ∧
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

theorem allBlocks : Checked 294913 2048 1009 := by
  have h0 : Checked 294913 0 0 := emptyCheck 294913
  have h1 : Checked 294913 32 27 := appendCheck h0 294913 27 rfl (by decide +kernel)
  have h2 : Checked 294913 64 41 := appendCheck h1 294945 14 rfl (by decide +kernel)
  have h3 : Checked 294913 96 53 := appendCheck h2 294977 12 rfl (by decide +kernel)
  have h4 : Checked 294913 128 67 := appendCheck h3 295009 14 rfl (by decide +kernel)
  have h5 : Checked 294913 160 85 := appendCheck h4 295041 18 rfl (by decide +kernel)
  have h6 : Checked 294913 192 97 := appendCheck h5 295073 12 rfl (by decide +kernel)
  have h7 : Checked 294913 224 114 := appendCheck h6 295105 17 rfl (by decide +kernel)
  have h8 : Checked 294913 256 128 := appendCheck h7 295137 14 rfl (by decide +kernel)
  have h9 : Checked 294913 288 142 := appendCheck h8 295169 14 rfl (by decide +kernel)
  have h10 : Checked 294913 320 157 := appendCheck h9 295201 15 rfl (by decide +kernel)
  have h11 : Checked 294913 352 172 := appendCheck h10 295233 15 rfl (by decide +kernel)
  have h12 : Checked 294913 384 189 := appendCheck h11 295265 17 rfl (by decide +kernel)
  have h13 : Checked 294913 416 203 := appendCheck h12 295297 14 rfl (by decide +kernel)
  have h14 : Checked 294913 448 220 := appendCheck h13 295329 17 rfl (by decide +kernel)
  have h15 : Checked 294913 480 233 := appendCheck h14 295361 13 rfl (by decide +kernel)
  have h16 : Checked 294913 512 245 := appendCheck h15 295393 12 rfl (by decide +kernel)
  have h17 : Checked 294913 544 262 := appendCheck h16 295425 17 rfl (by decide +kernel)
  have h18 : Checked 294913 576 275 := appendCheck h17 295457 13 rfl (by decide +kernel)
  have h19 : Checked 294913 608 295 := appendCheck h18 295489 20 rfl (by decide +kernel)
  have h20 : Checked 294913 640 313 := appendCheck h19 295521 18 rfl (by decide +kernel)
  have h21 : Checked 294913 672 324 := appendCheck h20 295553 11 rfl (by decide +kernel)
  have h22 : Checked 294913 704 338 := appendCheck h21 295585 14 rfl (by decide +kernel)
  have h23 : Checked 294913 736 359 := appendCheck h22 295617 21 rfl (by decide +kernel)
  have h24 : Checked 294913 768 373 := appendCheck h23 295649 14 rfl (by decide +kernel)
  have h25 : Checked 294913 800 390 := appendCheck h24 295681 17 rfl (by decide +kernel)
  have h26 : Checked 294913 832 404 := appendCheck h25 295713 14 rfl (by decide +kernel)
  have h27 : Checked 294913 864 420 := appendCheck h26 295745 16 rfl (by decide +kernel)
  have h28 : Checked 294913 896 433 := appendCheck h27 295777 13 rfl (by decide +kernel)
  have h29 : Checked 294913 928 454 := appendCheck h28 295809 21 rfl (by decide +kernel)
  have h30 : Checked 294913 960 476 := appendCheck h29 295841 22 rfl (by decide +kernel)
  have h31 : Checked 294913 992 494 := appendCheck h30 295873 18 rfl (by decide +kernel)
  have h32 : Checked 294913 1024 513 := appendCheck h31 295905 19 rfl (by decide +kernel)
  have h33 : Checked 294913 1056 533 := appendCheck h32 295937 20 rfl (by decide +kernel)
  have h34 : Checked 294913 1088 545 := appendCheck h33 295969 12 rfl (by decide +kernel)
  have h35 : Checked 294913 1120 560 := appendCheck h34 296001 15 rfl (by decide +kernel)
  have h36 : Checked 294913 1152 576 := appendCheck h35 296033 16 rfl (by decide +kernel)
  have h37 : Checked 294913 1184 591 := appendCheck h36 296065 15 rfl (by decide +kernel)
  have h38 : Checked 294913 1216 606 := appendCheck h37 296097 15 rfl (by decide +kernel)
  have h39 : Checked 294913 1248 626 := appendCheck h38 296129 20 rfl (by decide +kernel)
  have h40 : Checked 294913 1280 643 := appendCheck h39 296161 17 rfl (by decide +kernel)
  have h41 : Checked 294913 1312 655 := appendCheck h40 296193 12 rfl (by decide +kernel)
  have h42 : Checked 294913 1344 669 := appendCheck h41 296225 14 rfl (by decide +kernel)
  have h43 : Checked 294913 1376 679 := appendCheck h42 296257 10 rfl (by decide +kernel)
  have h44 : Checked 294913 1408 693 := appendCheck h43 296289 14 rfl (by decide +kernel)
  have h45 : Checked 294913 1440 706 := appendCheck h44 296321 13 rfl (by decide +kernel)
  have h46 : Checked 294913 1472 723 := appendCheck h45 296353 17 rfl (by decide +kernel)
  have h47 : Checked 294913 1504 741 := appendCheck h46 296385 18 rfl (by decide +kernel)
  have h48 : Checked 294913 1536 761 := appendCheck h47 296417 20 rfl (by decide +kernel)
  have h49 : Checked 294913 1568 780 := appendCheck h48 296449 19 rfl (by decide +kernel)
  have h50 : Checked 294913 1600 795 := appendCheck h49 296481 15 rfl (by decide +kernel)
  have h51 : Checked 294913 1632 813 := appendCheck h50 296513 18 rfl (by decide +kernel)
  have h52 : Checked 294913 1664 825 := appendCheck h51 296545 12 rfl (by decide +kernel)
  have h53 : Checked 294913 1696 841 := appendCheck h52 296577 16 rfl (by decide +kernel)
  have h54 : Checked 294913 1728 856 := appendCheck h53 296609 15 rfl (by decide +kernel)
  have h55 : Checked 294913 1760 870 := appendCheck h54 296641 14 rfl (by decide +kernel)
  have h56 : Checked 294913 1792 881 := appendCheck h55 296673 11 rfl (by decide +kernel)
  have h57 : Checked 294913 1824 893 := appendCheck h56 296705 12 rfl (by decide +kernel)
  have h58 : Checked 294913 1856 912 := appendCheck h57 296737 19 rfl (by decide +kernel)
  have h59 : Checked 294913 1888 929 := appendCheck h58 296769 17 rfl (by decide +kernel)
  have h60 : Checked 294913 1920 943 := appendCheck h59 296801 14 rfl (by decide +kernel)
  have h61 : Checked 294913 1952 959 := appendCheck h60 296833 16 rfl (by decide +kernel)
  have h62 : Checked 294913 1984 974 := appendCheck h61 296865 15 rfl (by decide +kernel)
  have h63 : Checked 294913 2016 993 := appendCheck h62 296897 19 rfl (by decide +kernel)
  have h64 : Checked 294913 2048 1009 := appendCheck h63 296929 16 rfl (by decide +kernel)
  exact h64

theorem sharp (i j d : Nat)
    (h : valueAt i < 1024 ∧ valueAt j < 1024 ∧
      valueAt i = valueAt j + d) :
    H i = H j + d := by
  rw [(valueAt_ok i h.1).2, (valueAt_ok j h.2.1).2]
  exact h.2.2

theorem sharp_1 : H 295131 = H 295132 + 261 := by
  exact sharp 295131 295132 261 (by decide +kernel)

theorem sharp_2 : H 295137 = H 295136 + 305 := by
  exact sharp 295137 295136 305 (by decide +kernel)

theorem result (r : Nat → Nat → State) (e : r = run) :
    let f := fun n : Nat => (r 500 n).2.1 + (r 500 n).2.2
    let A := fun n : Nat =>
      f (n + 1) ≤ f n + 305 ∧ f n ≤ f (n + 1) + 261
    (∀ n : Nat, 294913 ≤ n → n ≤ 296960 →
      (r 500 n).1 = 1 ∧ (r 500 (n + 1)).1 = 1 ∧ A n) ∧
    f 295131 = f 295132 + 261 ∧
    f 295137 = f 295136 + 305 ∧
    ((List.range 2048).filter
      (fun i => f (294913 + i) == f (294913 + i + 1))).length = 1009 := by
  subst r
  have hv := checked_sound allBlocks (by decide)
  refine ⟨?_, sharp_1, sharp_2, hv.2⟩
  intro n hn hn'
  have hu : n < 296961 := Nat.lt_succ_of_le hn'
  exact hv.1 n hn hu

end CertProof

theorem Conjectures.Collatz.AdjacentWindows0144Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let H := fun n : Nat => (run 500 n).2.1 + (run 500 n).2.2; let A := fun n : Nat => H (n+1) ≤ H n + 305 ∧ H n ≤ H (n+1) + 261; (∀ n : Nat, 294913 ≤ n → n ≤ 296960 → (run 500 n).1 = 1 ∧ (run 500 (n+1)).1 = 1 ∧ A n) ∧ H 295131 = H 295132 + 261 ∧ H 295137 = H 295136 + 305 ∧ ((List.range 2048).filter (fun i => H (294913+i) == H (294913+i+1))).length = 1009) := by
  intro step run
  exact CertProof.result run rfl
