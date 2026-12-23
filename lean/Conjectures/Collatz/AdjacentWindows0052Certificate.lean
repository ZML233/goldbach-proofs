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
  (H (n + 1) ≤ H n + 274 ∧ H n ≤ H (n + 1) + 269)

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
  if x < 4096 ∧ y < 4096 ∧ y ≤ x + 274 ∧ x ≤ y + 269 then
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
      valueAt n ≤ valueAt (n + 1) + 269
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

theorem allBlocks : Checked 106497 2048 948 := by
  have h0 : Checked 106497 0 0 := emptyCheck 106497
  have h1 : Checked 106497 32 10 := appendCheck h0 106497 10 rfl (by decide +kernel)
  have h2 : Checked 106497 64 29 := appendCheck h1 106529 19 rfl (by decide +kernel)
  have h3 : Checked 106497 96 40 := appendCheck h2 106561 11 rfl (by decide +kernel)
  have h4 : Checked 106497 128 52 := appendCheck h3 106593 12 rfl (by decide +kernel)
  have h5 : Checked 106497 160 64 := appendCheck h4 106625 12 rfl (by decide +kernel)
  have h6 : Checked 106497 192 75 := appendCheck h5 106657 11 rfl (by decide +kernel)
  have h7 : Checked 106497 224 87 := appendCheck h6 106689 12 rfl (by decide +kernel)
  have h8 : Checked 106497 256 99 := appendCheck h7 106721 12 rfl (by decide +kernel)
  have h9 : Checked 106497 288 111 := appendCheck h8 106753 12 rfl (by decide +kernel)
  have h10 : Checked 106497 320 126 := appendCheck h9 106785 15 rfl (by decide +kernel)
  have h11 : Checked 106497 352 140 := appendCheck h10 106817 14 rfl (by decide +kernel)
  have h12 : Checked 106497 384 153 := appendCheck h11 106849 13 rfl (by decide +kernel)
  have h13 : Checked 106497 416 172 := appendCheck h12 106881 19 rfl (by decide +kernel)
  have h14 : Checked 106497 448 191 := appendCheck h13 106913 19 rfl (by decide +kernel)
  have h15 : Checked 106497 480 208 := appendCheck h14 106945 17 rfl (by decide +kernel)
  have h16 : Checked 106497 512 221 := appendCheck h15 106977 13 rfl (by decide +kernel)
  have h17 : Checked 106497 544 234 := appendCheck h16 107009 13 rfl (by decide +kernel)
  have h18 : Checked 106497 576 248 := appendCheck h17 107041 14 rfl (by decide +kernel)
  have h19 : Checked 106497 608 265 := appendCheck h18 107073 17 rfl (by decide +kernel)
  have h20 : Checked 106497 640 279 := appendCheck h19 107105 14 rfl (by decide +kernel)
  have h21 : Checked 106497 672 295 := appendCheck h20 107137 16 rfl (by decide +kernel)
  have h22 : Checked 106497 704 308 := appendCheck h21 107169 13 rfl (by decide +kernel)
  have h23 : Checked 106497 736 325 := appendCheck h22 107201 17 rfl (by decide +kernel)
  have h24 : Checked 106497 768 339 := appendCheck h23 107233 14 rfl (by decide +kernel)
  have h25 : Checked 106497 800 355 := appendCheck h24 107265 16 rfl (by decide +kernel)
  have h26 : Checked 106497 832 368 := appendCheck h25 107297 13 rfl (by decide +kernel)
  have h27 : Checked 106497 864 386 := appendCheck h26 107329 18 rfl (by decide +kernel)
  have h28 : Checked 106497 896 405 := appendCheck h27 107361 19 rfl (by decide +kernel)
  have h29 : Checked 106497 928 421 := appendCheck h28 107393 16 rfl (by decide +kernel)
  have h30 : Checked 106497 960 440 := appendCheck h29 107425 19 rfl (by decide +kernel)
  have h31 : Checked 106497 992 452 := appendCheck h30 107457 12 rfl (by decide +kernel)
  have h32 : Checked 106497 1024 465 := appendCheck h31 107489 13 rfl (by decide +kernel)
  have h33 : Checked 106497 1056 479 := appendCheck h32 107521 14 rfl (by decide +kernel)
  have h34 : Checked 106497 1088 491 := appendCheck h33 107553 12 rfl (by decide +kernel)
  have h35 : Checked 106497 1120 503 := appendCheck h34 107585 12 rfl (by decide +kernel)
  have h36 : Checked 106497 1152 517 := appendCheck h35 107617 14 rfl (by decide +kernel)
  have h37 : Checked 106497 1184 533 := appendCheck h36 107649 16 rfl (by decide +kernel)
  have h38 : Checked 106497 1216 545 := appendCheck h37 107681 12 rfl (by decide +kernel)
  have h39 : Checked 106497 1248 569 := appendCheck h38 107713 24 rfl (by decide +kernel)
  have h40 : Checked 106497 1280 581 := appendCheck h39 107745 12 rfl (by decide +kernel)
  have h41 : Checked 106497 1312 598 := appendCheck h40 107777 17 rfl (by decide +kernel)
  have h42 : Checked 106497 1344 611 := appendCheck h41 107809 13 rfl (by decide +kernel)
  have h43 : Checked 106497 1376 625 := appendCheck h42 107841 14 rfl (by decide +kernel)
  have h44 : Checked 106497 1408 640 := appendCheck h43 107873 15 rfl (by decide +kernel)
  have h45 : Checked 106497 1440 653 := appendCheck h44 107905 13 rfl (by decide +kernel)
  have h46 : Checked 106497 1472 666 := appendCheck h45 107937 13 rfl (by decide +kernel)
  have h47 : Checked 106497 1504 682 := appendCheck h46 107969 16 rfl (by decide +kernel)
  have h48 : Checked 106497 1536 694 := appendCheck h47 108001 12 rfl (by decide +kernel)
  have h49 : Checked 106497 1568 709 := appendCheck h48 108033 15 rfl (by decide +kernel)
  have h50 : Checked 106497 1600 721 := appendCheck h49 108065 12 rfl (by decide +kernel)
  have h51 : Checked 106497 1632 735 := appendCheck h50 108097 14 rfl (by decide +kernel)
  have h52 : Checked 106497 1664 754 := appendCheck h51 108129 19 rfl (by decide +kernel)
  have h53 : Checked 106497 1696 771 := appendCheck h52 108161 17 rfl (by decide +kernel)
  have h54 : Checked 106497 1728 786 := appendCheck h53 108193 15 rfl (by decide +kernel)
  have h55 : Checked 106497 1760 805 := appendCheck h54 108225 19 rfl (by decide +kernel)
  have h56 : Checked 106497 1792 818 := appendCheck h55 108257 13 rfl (by decide +kernel)
  have h57 : Checked 106497 1824 834 := appendCheck h56 108289 16 rfl (by decide +kernel)
  have h58 : Checked 106497 1856 849 := appendCheck h57 108321 15 rfl (by decide +kernel)
  have h59 : Checked 106497 1888 873 := appendCheck h58 108353 24 rfl (by decide +kernel)
  have h60 : Checked 106497 1920 886 := appendCheck h59 108385 13 rfl (by decide +kernel)
  have h61 : Checked 106497 1952 905 := appendCheck h60 108417 19 rfl (by decide +kernel)
  have h62 : Checked 106497 1984 924 := appendCheck h61 108449 19 rfl (by decide +kernel)
  have h63 : Checked 106497 2016 937 := appendCheck h62 108481 13 rfl (by decide +kernel)
  have h64 : Checked 106497 2048 948 := appendCheck h63 108513 11 rfl (by decide +kernel)
  exact h64

theorem sharp (i j d : Nat)
    (h : valueAt i < 4096 ∧ valueAt j < 4096 ∧
      valueAt i = valueAt j + d) :
    H i = H j + d := by
  rw [(valueAt_ok i h.1).2, (valueAt_ok j h.2.1).2]
  exact h.2.2

theorem sharp_1 : H 106967 = H 106968 + 269 := by
  exact sharp 106967 106968 269 (by decide +kernel)

theorem sharp_2 : H 106966 = H 106965 + 274 := by
  exact sharp 106966 106965 274 (by decide +kernel)

theorem result (r : Nat → Nat → State) (e : r = run) :
    let f := fun n : Nat => (r 500 n).2.1 + (r 500 n).2.2
    let A := fun n : Nat =>
      f (n + 1) ≤ f n + 274 ∧ f n ≤ f (n + 1) + 269
    (∀ n : Nat, 106497 ≤ n → n ≤ 108544 →
      (r 500 n).1 = 1 ∧ (r 500 (n + 1)).1 = 1 ∧ A n) ∧
    f 106967 = f 106968 + 269 ∧
    f 106966 = f 106965 + 274 ∧
    ((List.range 2048).filter
      (fun i => f (106497 + i) == f (106497 + i + 1))).length = 948 := by
  subst r
  have hv := checked_sound allBlocks (by decide)
  refine ⟨?_, sharp_1, sharp_2, hv.2⟩
  intro n hn hn'
  have hu : n < 108545 := Nat.lt_succ_of_le hn'
  exact hv.1 n hn hu

end CertProof

theorem Conjectures.Collatz.AdjacentWindows0052Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let H := fun n : Nat => (run 500 n).2.1 + (run 500 n).2.2; let A := fun n : Nat => H (n+1) ≤ H n + 274 ∧ H n ≤ H (n+1) + 269; (∀ n : Nat, 106497 ≤ n → n ≤ 108544 → (run 500 n).1 = 1 ∧ (run 500 (n+1)).1 = 1 ∧ A n) ∧ H 106967 = H 106968 + 269 ∧ H 106966 = H 106965 + 274 ∧ ((List.range 2048).filter (fun i => H (106497+i) == H (106497+i+1))).length = 948) := by
  intro step run
  exact CertProof.result run rfl
