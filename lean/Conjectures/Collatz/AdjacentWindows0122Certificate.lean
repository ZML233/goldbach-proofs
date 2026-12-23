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
  (H (n + 1) ≤ H n + 261 ∧ H n ≤ H (n + 1) + 274)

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
  if x < 1024 ∧ y < 1024 ∧ y ≤ x + 261 ∧ x ≤ y + 274 then
    (if x == y then 1 else 0)
  else 1024

noncomputable def pairAt (n : Nat) : Nat :=
  pairCost (valueAt n) (valueAt (n + 1))

theorem pairAt_ok (n : Nat) (h : pairAt n < 1024) :
    Good n ∧ pairAt n = (if H n == H (n + 1) then 1 else 0) := by
  unfold pairAt pairCost at h ⊢
  by_cases hc :
      valueAt n < 1024 ∧ valueAt (n + 1) < 1024 ∧
      valueAt (n + 1) ≤ valueAt n + 261 ∧
      valueAt n ≤ valueAt (n + 1) + 274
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

theorem allBlocks : Checked 249857 2048 995 := by
  have h0 : Checked 249857 0 0 := emptyCheck 249857
  have h1 : Checked 249857 32 14 := appendCheck h0 249857 14 rfl (by decide +kernel)
  have h2 : Checked 249857 64 26 := appendCheck h1 249889 12 rfl (by decide +kernel)
  have h3 : Checked 249857 96 42 := appendCheck h2 249921 16 rfl (by decide +kernel)
  have h4 : Checked 249857 128 54 := appendCheck h3 249953 12 rfl (by decide +kernel)
  have h5 : Checked 249857 160 68 := appendCheck h4 249985 14 rfl (by decide +kernel)
  have h6 : Checked 249857 192 87 := appendCheck h5 250017 19 rfl (by decide +kernel)
  have h7 : Checked 249857 224 113 := appendCheck h6 250049 26 rfl (by decide +kernel)
  have h8 : Checked 249857 256 125 := appendCheck h7 250081 12 rfl (by decide +kernel)
  have h9 : Checked 249857 288 142 := appendCheck h8 250113 17 rfl (by decide +kernel)
  have h10 : Checked 249857 320 157 := appendCheck h9 250145 15 rfl (by decide +kernel)
  have h11 : Checked 249857 352 171 := appendCheck h10 250177 14 rfl (by decide +kernel)
  have h12 : Checked 249857 384 189 := appendCheck h11 250209 18 rfl (by decide +kernel)
  have h13 : Checked 249857 416 204 := appendCheck h12 250241 15 rfl (by decide +kernel)
  have h14 : Checked 249857 448 220 := appendCheck h13 250273 16 rfl (by decide +kernel)
  have h15 : Checked 249857 480 234 := appendCheck h14 250305 14 rfl (by decide +kernel)
  have h16 : Checked 249857 512 246 := appendCheck h15 250337 12 rfl (by decide +kernel)
  have h17 : Checked 249857 544 258 := appendCheck h16 250369 12 rfl (by decide +kernel)
  have h18 : Checked 249857 576 273 := appendCheck h17 250401 15 rfl (by decide +kernel)
  have h19 : Checked 249857 608 289 := appendCheck h18 250433 16 rfl (by decide +kernel)
  have h20 : Checked 249857 640 304 := appendCheck h19 250465 15 rfl (by decide +kernel)
  have h21 : Checked 249857 672 323 := appendCheck h20 250497 19 rfl (by decide +kernel)
  have h22 : Checked 249857 704 336 := appendCheck h21 250529 13 rfl (by decide +kernel)
  have h23 : Checked 249857 736 348 := appendCheck h22 250561 12 rfl (by decide +kernel)
  have h24 : Checked 249857 768 358 := appendCheck h23 250593 10 rfl (by decide +kernel)
  have h25 : Checked 249857 800 372 := appendCheck h24 250625 14 rfl (by decide +kernel)
  have h26 : Checked 249857 832 391 := appendCheck h25 250657 19 rfl (by decide +kernel)
  have h27 : Checked 249857 864 410 := appendCheck h26 250689 19 rfl (by decide +kernel)
  have h28 : Checked 249857 896 428 := appendCheck h27 250721 18 rfl (by decide +kernel)
  have h29 : Checked 249857 928 440 := appendCheck h28 250753 12 rfl (by decide +kernel)
  have h30 : Checked 249857 960 454 := appendCheck h29 250785 14 rfl (by decide +kernel)
  have h31 : Checked 249857 992 469 := appendCheck h30 250817 15 rfl (by decide +kernel)
  have h32 : Checked 249857 1024 482 := appendCheck h31 250849 13 rfl (by decide +kernel)
  have h33 : Checked 249857 1056 492 := appendCheck h32 250881 10 rfl (by decide +kernel)
  have h34 : Checked 249857 1088 505 := appendCheck h33 250913 13 rfl (by decide +kernel)
  have h35 : Checked 249857 1120 522 := appendCheck h34 250945 17 rfl (by decide +kernel)
  have h36 : Checked 249857 1152 535 := appendCheck h35 250977 13 rfl (by decide +kernel)
  have h37 : Checked 249857 1184 551 := appendCheck h36 251009 16 rfl (by decide +kernel)
  have h38 : Checked 249857 1216 566 := appendCheck h37 251041 15 rfl (by decide +kernel)
  have h39 : Checked 249857 1248 586 := appendCheck h38 251073 20 rfl (by decide +kernel)
  have h40 : Checked 249857 1280 600 := appendCheck h39 251105 14 rfl (by decide +kernel)
  have h41 : Checked 249857 1312 611 := appendCheck h40 251137 11 rfl (by decide +kernel)
  have h42 : Checked 249857 1344 628 := appendCheck h41 251169 17 rfl (by decide +kernel)
  have h43 : Checked 249857 1376 644 := appendCheck h42 251201 16 rfl (by decide +kernel)
  have h44 : Checked 249857 1408 660 := appendCheck h43 251233 16 rfl (by decide +kernel)
  have h45 : Checked 249857 1440 674 := appendCheck h44 251265 14 rfl (by decide +kernel)
  have h46 : Checked 249857 1472 691 := appendCheck h45 251297 17 rfl (by decide +kernel)
  have h47 : Checked 249857 1504 704 := appendCheck h46 251329 13 rfl (by decide +kernel)
  have h48 : Checked 249857 1536 719 := appendCheck h47 251361 15 rfl (by decide +kernel)
  have h49 : Checked 249857 1568 736 := appendCheck h48 251393 17 rfl (by decide +kernel)
  have h50 : Checked 249857 1600 754 := appendCheck h49 251425 18 rfl (by decide +kernel)
  have h51 : Checked 249857 1632 774 := appendCheck h50 251457 20 rfl (by decide +kernel)
  have h52 : Checked 249857 1664 787 := appendCheck h51 251489 13 rfl (by decide +kernel)
  have h53 : Checked 249857 1696 804 := appendCheck h52 251521 17 rfl (by decide +kernel)
  have h54 : Checked 249857 1728 830 := appendCheck h53 251553 26 rfl (by decide +kernel)
  have h55 : Checked 249857 1760 849 := appendCheck h54 251585 19 rfl (by decide +kernel)
  have h56 : Checked 249857 1792 868 := appendCheck h55 251617 19 rfl (by decide +kernel)
  have h57 : Checked 249857 1824 880 := appendCheck h56 251649 12 rfl (by decide +kernel)
  have h58 : Checked 249857 1856 897 := appendCheck h57 251681 17 rfl (by decide +kernel)
  have h59 : Checked 249857 1888 912 := appendCheck h58 251713 15 rfl (by decide +kernel)
  have h60 : Checked 249857 1920 925 := appendCheck h59 251745 13 rfl (by decide +kernel)
  have h61 : Checked 249857 1952 946 := appendCheck h60 251777 21 rfl (by decide +kernel)
  have h62 : Checked 249857 1984 962 := appendCheck h61 251809 16 rfl (by decide +kernel)
  have h63 : Checked 249857 2016 974 := appendCheck h62 251841 12 rfl (by decide +kernel)
  have h64 : Checked 249857 2048 995 := appendCheck h63 251873 21 rfl (by decide +kernel)
  exact h64

theorem sharp (i j d : Nat)
    (h : valueAt i < 1024 ∧ valueAt j < 1024 ∧
      valueAt i = valueAt j + d) :
    H i = H j + d := by
  rw [(valueAt_ok i h.1).2, (valueAt_ok j h.2.1).2]
  exact h.2.2

theorem sharp_1 : H 250081 = H 250082 + 274 := by
  exact sharp 250081 250082 274 (by decide +kernel)

theorem sharp_2 : H 250766 = H 250765 + 261 := by
  exact sharp 250766 250765 261 (by decide +kernel)

theorem result (r : Nat → Nat → State) (e : r = run) :
    let f := fun n : Nat => (r 500 n).2.1 + (r 500 n).2.2
    let A := fun n : Nat =>
      f (n + 1) ≤ f n + 261 ∧ f n ≤ f (n + 1) + 274
    (∀ n : Nat, 249857 ≤ n → n ≤ 251904 →
      (r 500 n).1 = 1 ∧ (r 500 (n + 1)).1 = 1 ∧ A n) ∧
    f 250081 = f 250082 + 274 ∧
    f 250766 = f 250765 + 261 ∧
    ((List.range 2048).filter
      (fun i => f (249857 + i) == f (249857 + i + 1))).length = 995 := by
  subst r
  have hv := checked_sound allBlocks (by decide)
  refine ⟨?_, sharp_1, sharp_2, hv.2⟩
  intro n hn hn'
  have hu : n < 251905 := Nat.lt_succ_of_le hn'
  exact hv.1 n hn hu

end CertProof

theorem Conjectures.Collatz.AdjacentWindows0122Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let H := fun n : Nat => (run 500 n).2.1 + (run 500 n).2.2; let A := fun n : Nat => H (n+1) ≤ H n + 261 ∧ H n ≤ H (n+1) + 274; (∀ n : Nat, 249857 ≤ n → n ≤ 251904 → (run 500 n).1 = 1 ∧ (run 500 (n+1)).1 = 1 ∧ A n) ∧ H 250081 = H 250082 + 274 ∧ H 250766 = H 250765 + 261 ∧ ((List.range 2048).filter (fun i => H (249857+i) == H (249857+i+1))).length = 995) := by
  intro step run
  exact CertProof.result run rfl
