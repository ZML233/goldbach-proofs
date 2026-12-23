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
  (H (n + 1) ≤ H n + 230 ∧ H n ≤ H (n + 1) + 305)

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
  if x < 1024 ∧ y < 1024 ∧ y ≤ x + 230 ∧ x ≤ y + 305 then
    (if x == y then 1 else 0)
  else 1024

noncomputable def pairAt (n : Nat) : Nat :=
  pairCost (valueAt n) (valueAt (n + 1))

theorem pairAt_ok (n : Nat) (h : pairAt n < 1024) :
    Good n ∧ pairAt n = (if H n == H (n + 1) then 1 else 0) := by
  unfold pairAt pairCost at h ⊢
  by_cases hc :
      valueAt n < 1024 ∧ valueAt (n + 1) < 1024 ∧
      valueAt (n + 1) ≤ valueAt n + 230 ∧
      valueAt n ≤ valueAt (n + 1) + 305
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

theorem allBlocks : Checked 253953 2048 953 := by
  have h0 : Checked 253953 0 0 := emptyCheck 253953
  have h1 : Checked 253953 32 16 := appendCheck h0 253953 16 rfl (by decide +kernel)
  have h2 : Checked 253953 64 28 := appendCheck h1 253985 12 rfl (by decide +kernel)
  have h3 : Checked 253953 96 39 := appendCheck h2 254017 11 rfl (by decide +kernel)
  have h4 : Checked 253953 128 53 := appendCheck h3 254049 14 rfl (by decide +kernel)
  have h5 : Checked 253953 160 65 := appendCheck h4 254081 12 rfl (by decide +kernel)
  have h6 : Checked 253953 192 78 := appendCheck h5 254113 13 rfl (by decide +kernel)
  have h7 : Checked 253953 224 94 := appendCheck h6 254145 16 rfl (by decide +kernel)
  have h8 : Checked 253953 256 106 := appendCheck h7 254177 12 rfl (by decide +kernel)
  have h9 : Checked 253953 288 119 := appendCheck h8 254209 13 rfl (by decide +kernel)
  have h10 : Checked 253953 320 136 := appendCheck h9 254241 17 rfl (by decide +kernel)
  have h11 : Checked 253953 352 150 := appendCheck h10 254273 14 rfl (by decide +kernel)
  have h12 : Checked 253953 384 165 := appendCheck h11 254305 15 rfl (by decide +kernel)
  have h13 : Checked 253953 416 183 := appendCheck h12 254337 18 rfl (by decide +kernel)
  have h14 : Checked 253953 448 203 := appendCheck h13 254369 20 rfl (by decide +kernel)
  have h15 : Checked 253953 480 216 := appendCheck h14 254401 13 rfl (by decide +kernel)
  have h16 : Checked 253953 512 231 := appendCheck h15 254433 15 rfl (by decide +kernel)
  have h17 : Checked 253953 544 244 := appendCheck h16 254465 13 rfl (by decide +kernel)
  have h18 : Checked 253953 576 256 := appendCheck h17 254497 12 rfl (by decide +kernel)
  have h19 : Checked 253953 608 275 := appendCheck h18 254529 19 rfl (by decide +kernel)
  have h20 : Checked 253953 640 289 := appendCheck h19 254561 14 rfl (by decide +kernel)
  have h21 : Checked 253953 672 303 := appendCheck h20 254593 14 rfl (by decide +kernel)
  have h22 : Checked 253953 704 318 := appendCheck h21 254625 15 rfl (by decide +kernel)
  have h23 : Checked 253953 736 336 := appendCheck h22 254657 18 rfl (by decide +kernel)
  have h24 : Checked 253953 768 348 := appendCheck h23 254689 12 rfl (by decide +kernel)
  have h25 : Checked 253953 800 365 := appendCheck h24 254721 17 rfl (by decide +kernel)
  have h26 : Checked 253953 832 379 := appendCheck h25 254753 14 rfl (by decide +kernel)
  have h27 : Checked 253953 864 394 := appendCheck h26 254785 15 rfl (by decide +kernel)
  have h28 : Checked 253953 896 407 := appendCheck h27 254817 13 rfl (by decide +kernel)
  have h29 : Checked 253953 928 425 := appendCheck h28 254849 18 rfl (by decide +kernel)
  have h30 : Checked 253953 960 440 := appendCheck h29 254881 15 rfl (by decide +kernel)
  have h31 : Checked 253953 992 455 := appendCheck h30 254913 15 rfl (by decide +kernel)
  have h32 : Checked 253953 1024 469 := appendCheck h31 254945 14 rfl (by decide +kernel)
  have h33 : Checked 253953 1056 482 := appendCheck h32 254977 13 rfl (by decide +kernel)
  have h34 : Checked 253953 1088 495 := appendCheck h33 255009 13 rfl (by decide +kernel)
  have h35 : Checked 253953 1120 507 := appendCheck h34 255041 12 rfl (by decide +kernel)
  have h36 : Checked 253953 1152 524 := appendCheck h35 255073 17 rfl (by decide +kernel)
  have h37 : Checked 253953 1184 539 := appendCheck h36 255105 15 rfl (by decide +kernel)
  have h38 : Checked 253953 1216 552 := appendCheck h37 255137 13 rfl (by decide +kernel)
  have h39 : Checked 253953 1248 571 := appendCheck h38 255169 19 rfl (by decide +kernel)
  have h40 : Checked 253953 1280 586 := appendCheck h39 255201 15 rfl (by decide +kernel)
  have h41 : Checked 253953 1312 603 := appendCheck h40 255233 17 rfl (by decide +kernel)
  have h42 : Checked 253953 1344 616 := appendCheck h41 255265 13 rfl (by decide +kernel)
  have h43 : Checked 253953 1376 633 := appendCheck h42 255297 17 rfl (by decide +kernel)
  have h44 : Checked 253953 1408 647 := appendCheck h43 255329 14 rfl (by decide +kernel)
  have h45 : Checked 253953 1440 668 := appendCheck h44 255361 21 rfl (by decide +kernel)
  have h46 : Checked 253953 1472 685 := appendCheck h45 255393 17 rfl (by decide +kernel)
  have h47 : Checked 253953 1504 701 := appendCheck h46 255425 16 rfl (by decide +kernel)
  have h48 : Checked 253953 1536 714 := appendCheck h47 255457 13 rfl (by decide +kernel)
  have h49 : Checked 253953 1568 729 := appendCheck h48 255489 15 rfl (by decide +kernel)
  have h50 : Checked 253953 1600 743 := appendCheck h49 255521 14 rfl (by decide +kernel)
  have h51 : Checked 253953 1632 760 := appendCheck h50 255553 17 rfl (by decide +kernel)
  have h52 : Checked 253953 1664 776 := appendCheck h51 255585 16 rfl (by decide +kernel)
  have h53 : Checked 253953 1696 795 := appendCheck h52 255617 19 rfl (by decide +kernel)
  have h54 : Checked 253953 1728 811 := appendCheck h53 255649 16 rfl (by decide +kernel)
  have h55 : Checked 253953 1760 825 := appendCheck h54 255681 14 rfl (by decide +kernel)
  have h56 : Checked 253953 1792 838 := appendCheck h55 255713 13 rfl (by decide +kernel)
  have h57 : Checked 253953 1824 851 := appendCheck h56 255745 13 rfl (by decide +kernel)
  have h58 : Checked 253953 1856 865 := appendCheck h57 255777 14 rfl (by decide +kernel)
  have h59 : Checked 253953 1888 877 := appendCheck h58 255809 12 rfl (by decide +kernel)
  have h60 : Checked 253953 1920 890 := appendCheck h59 255841 13 rfl (by decide +kernel)
  have h61 : Checked 253953 1952 907 := appendCheck h60 255873 17 rfl (by decide +kernel)
  have h62 : Checked 253953 1984 924 := appendCheck h61 255905 17 rfl (by decide +kernel)
  have h63 : Checked 253953 2016 941 := appendCheck h62 255937 17 rfl (by decide +kernel)
  have h64 : Checked 253953 2048 953 := appendCheck h63 255969 12 rfl (by decide +kernel)
  exact h64

theorem sharp (i j d : Nat)
    (h : valueAt i < 1024 ∧ valueAt j < 1024 ∧
      valueAt i = valueAt j + d) :
    H i = H j + d := by
  rw [(valueAt_ok i h.1).2, (valueAt_ok j h.2.1).2]
  exact h.2.2

theorem sharp_1 : H 254911 = H 254912 + 305 := by
  exact sharp 254911 254912 305 (by decide +kernel)

theorem sharp_2 : H 254235 = H 254234 + 230 := by
  exact sharp 254235 254234 230 (by decide +kernel)

theorem result (r : Nat → Nat → State) (e : r = run) :
    let f := fun n : Nat => (r 500 n).2.1 + (r 500 n).2.2
    let A := fun n : Nat =>
      f (n + 1) ≤ f n + 230 ∧ f n ≤ f (n + 1) + 305
    (∀ n : Nat, 253953 ≤ n → n ≤ 256000 →
      (r 500 n).1 = 1 ∧ (r 500 (n + 1)).1 = 1 ∧ A n) ∧
    f 254911 = f 254912 + 305 ∧
    f 254235 = f 254234 + 230 ∧
    ((List.range 2048).filter
      (fun i => f (253953 + i) == f (253953 + i + 1))).length = 953 := by
  subst r
  have hv := checked_sound allBlocks (by decide)
  refine ⟨?_, sharp_1, sharp_2, hv.2⟩
  intro n hn hn'
  have hu : n < 256001 := Nat.lt_succ_of_le hn'
  exact hv.1 n hn hu

end CertProof

theorem Conjectures.Collatz.AdjacentWindows0124Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let H := fun n : Nat => (run 500 n).2.1 + (run 500 n).2.2; let A := fun n : Nat => H (n+1) ≤ H n + 230 ∧ H n ≤ H (n+1) + 305; (∀ n : Nat, 253953 ≤ n → n ≤ 256000 → (run 500 n).1 = 1 ∧ (run 500 (n+1)).1 = 1 ∧ A n) ∧ H 254911 = H 254912 + 305 ∧ H 254235 = H 254234 + 230 ∧ ((List.range 2048).filter (fun i => H (253953+i) == H (253953+i+1))).length = 953) := by
  intro step run
  exact CertProof.result run rfl
