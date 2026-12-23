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
  (H (n + 1) ≤ H n + 256 ∧ H n ≤ H (n + 1) + 243)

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
  if x < 4096 ∧ y < 4096 ∧ y ≤ x + 256 ∧ x ≤ y + 243 then
    (if x == y then 1 else 0)
  else 4096

noncomputable def pairAt (n : Nat) : Nat :=
  pairCost (valueAt n) (valueAt (n + 1))

theorem pairAt_ok (n : Nat) (h : pairAt n < 4096) :
    Good n ∧ pairAt n = (if H n == H (n + 1) then 1 else 0) := by
  unfold pairAt pairCost at h ⊢
  by_cases hc :
      valueAt n < 4096 ∧ valueAt (n + 1) < 4096 ∧
      valueAt (n + 1) ≤ valueAt n + 256 ∧
      valueAt n ≤ valueAt (n + 1) + 243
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

theorem allBlocks : Checked 172033 2048 936 := by
  have h0 : Checked 172033 0 0 := emptyCheck 172033
  have h1 : Checked 172033 32 15 := appendCheck h0 172033 15 rfl (by decide +kernel)
  have h2 : Checked 172033 64 27 := appendCheck h1 172065 12 rfl (by decide +kernel)
  have h3 : Checked 172033 96 41 := appendCheck h2 172097 14 rfl (by decide +kernel)
  have h4 : Checked 172033 128 56 := appendCheck h3 172129 15 rfl (by decide +kernel)
  have h5 : Checked 172033 160 71 := appendCheck h4 172161 15 rfl (by decide +kernel)
  have h6 : Checked 172033 192 82 := appendCheck h5 172193 11 rfl (by decide +kernel)
  have h7 : Checked 172033 224 94 := appendCheck h6 172225 12 rfl (by decide +kernel)
  have h8 : Checked 172033 256 109 := appendCheck h7 172257 15 rfl (by decide +kernel)
  have h9 : Checked 172033 288 120 := appendCheck h8 172289 11 rfl (by decide +kernel)
  have h10 : Checked 172033 320 135 := appendCheck h9 172321 15 rfl (by decide +kernel)
  have h11 : Checked 172033 352 148 := appendCheck h10 172353 13 rfl (by decide +kernel)
  have h12 : Checked 172033 384 163 := appendCheck h11 172385 15 rfl (by decide +kernel)
  have h13 : Checked 172033 416 183 := appendCheck h12 172417 20 rfl (by decide +kernel)
  have h14 : Checked 172033 448 202 := appendCheck h13 172449 19 rfl (by decide +kernel)
  have h15 : Checked 172033 480 216 := appendCheck h14 172481 14 rfl (by decide +kernel)
  have h16 : Checked 172033 512 228 := appendCheck h15 172513 12 rfl (by decide +kernel)
  have h17 : Checked 172033 544 241 := appendCheck h16 172545 13 rfl (by decide +kernel)
  have h18 : Checked 172033 576 253 := appendCheck h17 172577 12 rfl (by decide +kernel)
  have h19 : Checked 172033 608 273 := appendCheck h18 172609 20 rfl (by decide +kernel)
  have h20 : Checked 172033 640 287 := appendCheck h19 172641 14 rfl (by decide +kernel)
  have h21 : Checked 172033 672 301 := appendCheck h20 172673 14 rfl (by decide +kernel)
  have h22 : Checked 172033 704 313 := appendCheck h21 172705 12 rfl (by decide +kernel)
  have h23 : Checked 172033 736 324 := appendCheck h22 172737 11 rfl (by decide +kernel)
  have h24 : Checked 172033 768 339 := appendCheck h23 172769 15 rfl (by decide +kernel)
  have h25 : Checked 172033 800 352 := appendCheck h24 172801 13 rfl (by decide +kernel)
  have h26 : Checked 172033 832 367 := appendCheck h25 172833 15 rfl (by decide +kernel)
  have h27 : Checked 172033 864 384 := appendCheck h26 172865 17 rfl (by decide +kernel)
  have h28 : Checked 172033 896 397 := appendCheck h27 172897 13 rfl (by decide +kernel)
  have h29 : Checked 172033 928 414 := appendCheck h28 172929 17 rfl (by decide +kernel)
  have h30 : Checked 172033 960 432 := appendCheck h29 172961 18 rfl (by decide +kernel)
  have h31 : Checked 172033 992 446 := appendCheck h30 172993 14 rfl (by decide +kernel)
  have h32 : Checked 172033 1024 461 := appendCheck h31 173025 15 rfl (by decide +kernel)
  have h33 : Checked 172033 1056 478 := appendCheck h32 173057 17 rfl (by decide +kernel)
  have h34 : Checked 172033 1088 491 := appendCheck h33 173089 13 rfl (by decide +kernel)
  have h35 : Checked 172033 1120 503 := appendCheck h34 173121 12 rfl (by decide +kernel)
  have h36 : Checked 172033 1152 517 := appendCheck h35 173153 14 rfl (by decide +kernel)
  have h37 : Checked 172033 1184 536 := appendCheck h36 173185 19 rfl (by decide +kernel)
  have h38 : Checked 172033 1216 551 := appendCheck h37 173217 15 rfl (by decide +kernel)
  have h39 : Checked 172033 1248 563 := appendCheck h38 173249 12 rfl (by decide +kernel)
  have h40 : Checked 172033 1280 575 := appendCheck h39 173281 12 rfl (by decide +kernel)
  have h41 : Checked 172033 1312 588 := appendCheck h40 173313 13 rfl (by decide +kernel)
  have h42 : Checked 172033 1344 603 := appendCheck h41 173345 15 rfl (by decide +kernel)
  have h43 : Checked 172033 1376 620 := appendCheck h42 173377 17 rfl (by decide +kernel)
  have h44 : Checked 172033 1408 635 := appendCheck h43 173409 15 rfl (by decide +kernel)
  have h45 : Checked 172033 1440 648 := appendCheck h44 173441 13 rfl (by decide +kernel)
  have h46 : Checked 172033 1472 661 := appendCheck h45 173473 13 rfl (by decide +kernel)
  have h47 : Checked 172033 1504 675 := appendCheck h46 173505 14 rfl (by decide +kernel)
  have h48 : Checked 172033 1536 688 := appendCheck h47 173537 13 rfl (by decide +kernel)
  have h49 : Checked 172033 1568 708 := appendCheck h48 173569 20 rfl (by decide +kernel)
  have h50 : Checked 172033 1600 724 := appendCheck h49 173601 16 rfl (by decide +kernel)
  have h51 : Checked 172033 1632 740 := appendCheck h50 173633 16 rfl (by decide +kernel)
  have h52 : Checked 172033 1664 759 := appendCheck h51 173665 19 rfl (by decide +kernel)
  have h53 : Checked 172033 1696 779 := appendCheck h52 173697 20 rfl (by decide +kernel)
  have h54 : Checked 172033 1728 793 := appendCheck h53 173729 14 rfl (by decide +kernel)
  have h55 : Checked 172033 1760 809 := appendCheck h54 173761 16 rfl (by decide +kernel)
  have h56 : Checked 172033 1792 820 := appendCheck h55 173793 11 rfl (by decide +kernel)
  have h57 : Checked 172033 1824 838 := appendCheck h56 173825 18 rfl (by decide +kernel)
  have h58 : Checked 172033 1856 853 := appendCheck h57 173857 15 rfl (by decide +kernel)
  have h59 : Checked 172033 1888 865 := appendCheck h58 173889 12 rfl (by decide +kernel)
  have h60 : Checked 172033 1920 878 := appendCheck h59 173921 13 rfl (by decide +kernel)
  have h61 : Checked 172033 1952 896 := appendCheck h60 173953 18 rfl (by decide +kernel)
  have h62 : Checked 172033 1984 911 := appendCheck h61 173985 15 rfl (by decide +kernel)
  have h63 : Checked 172033 2016 923 := appendCheck h62 174017 12 rfl (by decide +kernel)
  have h64 : Checked 172033 2048 936 := appendCheck h63 174049 13 rfl (by decide +kernel)
  exact h64

theorem sharp (i j d : Nat)
    (h : valueAt i < 4096 ∧ valueAt j < 4096 ∧
      valueAt i = valueAt j + d) :
    H i = H j + d := by
  rw [(valueAt_ok i h.1).2, (valueAt_ok j h.2.1).2]
  exact h.2.2

theorem sharp_1 : H 173321 = H 173322 + 243 := by
  exact sharp 173321 173322 243 (by decide +kernel)

theorem sharp_2 : H 173185 = H 173184 + 256 := by
  exact sharp 173185 173184 256 (by decide +kernel)

theorem result (r : Nat → Nat → State) (e : r = run) :
    let f := fun n : Nat => (r 500 n).2.1 + (r 500 n).2.2
    let A := fun n : Nat =>
      f (n + 1) ≤ f n + 256 ∧ f n ≤ f (n + 1) + 243
    (∀ n : Nat, 172033 ≤ n → n ≤ 174080 →
      (r 500 n).1 = 1 ∧ (r 500 (n + 1)).1 = 1 ∧ A n) ∧
    f 173321 = f 173322 + 243 ∧
    f 173185 = f 173184 + 256 ∧
    ((List.range 2048).filter
      (fun i => f (172033 + i) == f (172033 + i + 1))).length = 936 := by
  subst r
  have hv := checked_sound allBlocks (by decide)
  refine ⟨?_, sharp_1, sharp_2, hv.2⟩
  intro n hn hn'
  have hu : n < 174081 := Nat.lt_succ_of_le hn'
  exact hv.1 n hn hu

end CertProof

theorem Conjectures.Collatz.AdjacentWindows0084Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let H := fun n : Nat => (run 500 n).2.1 + (run 500 n).2.2; let A := fun n : Nat => H (n+1) ≤ H n + 256 ∧ H n ≤ H (n+1) + 243; (∀ n : Nat, 172033 ≤ n → n ≤ 174080 → (run 500 n).1 = 1 ∧ (run 500 (n+1)).1 = 1 ∧ A n) ∧ H 173321 = H 173322 + 243 ∧ H 173185 = H 173184 + 256 ∧ ((List.range 2048).filter (fun i => H (172033+i) == H (172033+i+1))).length = 936) := by
  intro step run
  exact CertProof.result run rfl
