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
  (H (n + 1) ≤ H n + 243 ∧ H n ≤ H (n + 1) + 243)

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
  if x < 1024 ∧ y < 1024 ∧ y ≤ x + 243 ∧ x ≤ y + 243 then
    (if x == y then 1 else 0)
  else 1024

noncomputable def pairAt (n : Nat) : Nat :=
  pairCost (valueAt n) (valueAt (n + 1))

theorem pairAt_ok (n : Nat) (h : pairAt n < 1024) :
    Good n ∧ pairAt n = (if H n == H (n + 1) then 1 else 0) := by
  unfold pairAt pairCost at h ⊢
  by_cases hc :
      valueAt n < 1024 ∧ valueAt (n + 1) < 1024 ∧
      valueAt (n + 1) ≤ valueAt n + 243 ∧
      valueAt n ≤ valueAt (n + 1) + 243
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

theorem allBlocks : Checked 325633 2048 949 := by
  have h0 : Checked 325633 0 0 := emptyCheck 325633
  have h1 : Checked 325633 32 11 := appendCheck h0 325633 11 rfl (by decide +kernel)
  have h2 : Checked 325633 64 24 := appendCheck h1 325665 13 rfl (by decide +kernel)
  have h3 : Checked 325633 96 40 := appendCheck h2 325697 16 rfl (by decide +kernel)
  have h4 : Checked 325633 128 52 := appendCheck h3 325729 12 rfl (by decide +kernel)
  have h5 : Checked 325633 160 67 := appendCheck h4 325761 15 rfl (by decide +kernel)
  have h6 : Checked 325633 192 83 := appendCheck h5 325793 16 rfl (by decide +kernel)
  have h7 : Checked 325633 224 100 := appendCheck h6 325825 17 rfl (by decide +kernel)
  have h8 : Checked 325633 256 115 := appendCheck h7 325857 15 rfl (by decide +kernel)
  have h9 : Checked 325633 288 127 := appendCheck h8 325889 12 rfl (by decide +kernel)
  have h10 : Checked 325633 320 142 := appendCheck h9 325921 15 rfl (by decide +kernel)
  have h11 : Checked 325633 352 155 := appendCheck h10 325953 13 rfl (by decide +kernel)
  have h12 : Checked 325633 384 170 := appendCheck h11 325985 15 rfl (by decide +kernel)
  have h13 : Checked 325633 416 184 := appendCheck h12 326017 14 rfl (by decide +kernel)
  have h14 : Checked 325633 448 202 := appendCheck h13 326049 18 rfl (by decide +kernel)
  have h15 : Checked 325633 480 220 := appendCheck h14 326081 18 rfl (by decide +kernel)
  have h16 : Checked 325633 512 236 := appendCheck h15 326113 16 rfl (by decide +kernel)
  have h17 : Checked 325633 544 248 := appendCheck h16 326145 12 rfl (by decide +kernel)
  have h18 : Checked 325633 576 264 := appendCheck h17 326177 16 rfl (by decide +kernel)
  have h19 : Checked 325633 608 279 := appendCheck h18 326209 15 rfl (by decide +kernel)
  have h20 : Checked 325633 640 292 := appendCheck h19 326241 13 rfl (by decide +kernel)
  have h21 : Checked 325633 672 311 := appendCheck h20 326273 19 rfl (by decide +kernel)
  have h22 : Checked 325633 704 325 := appendCheck h21 326305 14 rfl (by decide +kernel)
  have h23 : Checked 325633 736 336 := appendCheck h22 326337 11 rfl (by decide +kernel)
  have h24 : Checked 325633 768 349 := appendCheck h23 326369 13 rfl (by decide +kernel)
  have h25 : Checked 325633 800 360 := appendCheck h24 326401 11 rfl (by decide +kernel)
  have h26 : Checked 325633 832 374 := appendCheck h25 326433 14 rfl (by decide +kernel)
  have h27 : Checked 325633 864 392 := appendCheck h26 326465 18 rfl (by decide +kernel)
  have h28 : Checked 325633 896 408 := appendCheck h27 326497 16 rfl (by decide +kernel)
  have h29 : Checked 325633 928 423 := appendCheck h28 326529 15 rfl (by decide +kernel)
  have h30 : Checked 325633 960 440 := appendCheck h29 326561 17 rfl (by decide +kernel)
  have h31 : Checked 325633 992 457 := appendCheck h30 326593 17 rfl (by decide +kernel)
  have h32 : Checked 325633 1024 473 := appendCheck h31 326625 16 rfl (by decide +kernel)
  have h33 : Checked 325633 1056 489 := appendCheck h32 326657 16 rfl (by decide +kernel)
  have h34 : Checked 325633 1088 506 := appendCheck h33 326689 17 rfl (by decide +kernel)
  have h35 : Checked 325633 1120 520 := appendCheck h34 326721 14 rfl (by decide +kernel)
  have h36 : Checked 325633 1152 534 := appendCheck h35 326753 14 rfl (by decide +kernel)
  have h37 : Checked 325633 1184 553 := appendCheck h36 326785 19 rfl (by decide +kernel)
  have h38 : Checked 325633 1216 567 := appendCheck h37 326817 14 rfl (by decide +kernel)
  have h39 : Checked 325633 1248 583 := appendCheck h38 326849 16 rfl (by decide +kernel)
  have h40 : Checked 325633 1280 596 := appendCheck h39 326881 13 rfl (by decide +kernel)
  have h41 : Checked 325633 1312 611 := appendCheck h40 326913 15 rfl (by decide +kernel)
  have h42 : Checked 325633 1344 626 := appendCheck h41 326945 15 rfl (by decide +kernel)
  have h43 : Checked 325633 1376 643 := appendCheck h42 326977 17 rfl (by decide +kernel)
  have h44 : Checked 325633 1408 656 := appendCheck h43 327009 13 rfl (by decide +kernel)
  have h45 : Checked 325633 1440 667 := appendCheck h44 327041 11 rfl (by decide +kernel)
  have h46 : Checked 325633 1472 687 := appendCheck h45 327073 20 rfl (by decide +kernel)
  have h47 : Checked 325633 1504 702 := appendCheck h46 327105 15 rfl (by decide +kernel)
  have h48 : Checked 325633 1536 715 := appendCheck h47 327137 13 rfl (by decide +kernel)
  have h49 : Checked 325633 1568 725 := appendCheck h48 327169 10 rfl (by decide +kernel)
  have h50 : Checked 325633 1600 738 := appendCheck h49 327201 13 rfl (by decide +kernel)
  have h51 : Checked 325633 1632 754 := appendCheck h50 327233 16 rfl (by decide +kernel)
  have h52 : Checked 325633 1664 771 := appendCheck h51 327265 17 rfl (by decide +kernel)
  have h53 : Checked 325633 1696 785 := appendCheck h52 327297 14 rfl (by decide +kernel)
  have h54 : Checked 325633 1728 802 := appendCheck h53 327329 17 rfl (by decide +kernel)
  have h55 : Checked 325633 1760 817 := appendCheck h54 327361 15 rfl (by decide +kernel)
  have h56 : Checked 325633 1792 831 := appendCheck h55 327393 14 rfl (by decide +kernel)
  have h57 : Checked 325633 1824 844 := appendCheck h56 327425 13 rfl (by decide +kernel)
  have h58 : Checked 325633 1856 860 := appendCheck h57 327457 16 rfl (by decide +kernel)
  have h59 : Checked 325633 1888 876 := appendCheck h58 327489 16 rfl (by decide +kernel)
  have h60 : Checked 325633 1920 894 := appendCheck h59 327521 18 rfl (by decide +kernel)
  have h61 : Checked 325633 1952 910 := appendCheck h60 327553 16 rfl (by decide +kernel)
  have h62 : Checked 325633 1984 921 := appendCheck h61 327585 11 rfl (by decide +kernel)
  have h63 : Checked 325633 2016 934 := appendCheck h62 327617 13 rfl (by decide +kernel)
  have h64 : Checked 325633 2048 949 := appendCheck h63 327649 15 rfl (by decide +kernel)
  exact h64

theorem sharp (i j d : Nat)
    (h : valueAt i < 1024 ∧ valueAt j < 1024 ∧
      valueAt i = valueAt j + d) :
    H i = H j + d := by
  rw [(valueAt_ok i h.1).2, (valueAt_ok j h.2.1).2]
  exact h.2.2

theorem sharp_1 : H 327387 = H 327388 + 243 := by
  exact sharp 327387 327388 243 (by decide +kernel)

theorem sharp_2 : H 327387 = H 327386 + 243 := by
  exact sharp 327387 327386 243 (by decide +kernel)

theorem result (r : Nat → Nat → State) (e : r = run) :
    let f := fun n : Nat => (r 500 n).2.1 + (r 500 n).2.2
    let A := fun n : Nat =>
      f (n + 1) ≤ f n + 243 ∧ f n ≤ f (n + 1) + 243
    (∀ n : Nat, 325633 ≤ n → n ≤ 327680 →
      (r 500 n).1 = 1 ∧ (r 500 (n + 1)).1 = 1 ∧ A n) ∧
    f 327387 = f 327388 + 243 ∧
    f 327387 = f 327386 + 243 ∧
    ((List.range 2048).filter
      (fun i => f (325633 + i) == f (325633 + i + 1))).length = 949 := by
  subst r
  have hv := checked_sound allBlocks (by decide)
  refine ⟨?_, sharp_1, sharp_2, hv.2⟩
  intro n hn hn'
  have hu : n < 327681 := Nat.lt_succ_of_le hn'
  exact hv.1 n hn hu

end CertProof

theorem Conjectures.Collatz.AdjacentWindows0159Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let H := fun n : Nat => (run 500 n).2.1 + (run 500 n).2.2; let A := fun n : Nat => H (n+1) ≤ H n + 243 ∧ H n ≤ H (n+1) + 243; (∀ n : Nat, 325633 ≤ n → n ≤ 327680 → (run 500 n).1 = 1 ∧ (run 500 (n+1)).1 = 1 ∧ A n) ∧ H 327387 = H 327388 + 243 ∧ H 327387 = H 327386 + 243 ∧ ((List.range 2048).filter (fun i => H (325633+i) == H (325633+i+1))).length = 949) := by
  intro step run
  exact CertProof.result run rfl
