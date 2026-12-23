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
  (H (n + 1) ≤ H n + 287 ∧ H n ≤ H (n + 1) + 269)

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
  if x < 4096 ∧ y < 4096 ∧ y ≤ x + 287 ∧ x ≤ y + 269 then
    (if x == y then 1 else 0)
  else 4096

noncomputable def pairAt (n : Nat) : Nat :=
  pairCost (valueAt n) (valueAt (n + 1))

theorem pairAt_ok (n : Nat) (h : pairAt n < 4096) :
    Good n ∧ pairAt n = (if H n == H (n + 1) then 1 else 0) := by
  unfold pairAt pairCost at h ⊢
  by_cases hc :
      valueAt n < 4096 ∧ valueAt (n + 1) < 4096 ∧
      valueAt (n + 1) ≤ valueAt n + 287 ∧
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

theorem allBlocks : Checked 149505 2048 970 := by
  have h0 : Checked 149505 0 0 := emptyCheck 149505
  have h1 : Checked 149505 32 13 := appendCheck h0 149505 13 rfl (by decide +kernel)
  have h2 : Checked 149505 64 26 := appendCheck h1 149537 13 rfl (by decide +kernel)
  have h3 : Checked 149505 96 40 := appendCheck h2 149569 14 rfl (by decide +kernel)
  have h4 : Checked 149505 128 51 := appendCheck h3 149601 11 rfl (by decide +kernel)
  have h5 : Checked 149505 160 70 := appendCheck h4 149633 19 rfl (by decide +kernel)
  have h6 : Checked 149505 192 84 := appendCheck h5 149665 14 rfl (by decide +kernel)
  have h7 : Checked 149505 224 101 := appendCheck h6 149697 17 rfl (by decide +kernel)
  have h8 : Checked 149505 256 116 := appendCheck h7 149729 15 rfl (by decide +kernel)
  have h9 : Checked 149505 288 129 := appendCheck h8 149761 13 rfl (by decide +kernel)
  have h10 : Checked 149505 320 147 := appendCheck h9 149793 18 rfl (by decide +kernel)
  have h11 : Checked 149505 352 160 := appendCheck h10 149825 13 rfl (by decide +kernel)
  have h12 : Checked 149505 384 173 := appendCheck h11 149857 13 rfl (by decide +kernel)
  have h13 : Checked 149505 416 186 := appendCheck h12 149889 13 rfl (by decide +kernel)
  have h14 : Checked 149505 448 198 := appendCheck h13 149921 12 rfl (by decide +kernel)
  have h15 : Checked 149505 480 213 := appendCheck h14 149953 15 rfl (by decide +kernel)
  have h16 : Checked 149505 512 224 := appendCheck h15 149985 11 rfl (by decide +kernel)
  have h17 : Checked 149505 544 238 := appendCheck h16 150017 14 rfl (by decide +kernel)
  have h18 : Checked 149505 576 254 := appendCheck h17 150049 16 rfl (by decide +kernel)
  have h19 : Checked 149505 608 273 := appendCheck h18 150081 19 rfl (by decide +kernel)
  have h20 : Checked 149505 640 285 := appendCheck h19 150113 12 rfl (by decide +kernel)
  have h21 : Checked 149505 672 301 := appendCheck h20 150145 16 rfl (by decide +kernel)
  have h22 : Checked 149505 704 315 := appendCheck h21 150177 14 rfl (by decide +kernel)
  have h23 : Checked 149505 736 334 := appendCheck h22 150209 19 rfl (by decide +kernel)
  have h24 : Checked 149505 768 351 := appendCheck h23 150241 17 rfl (by decide +kernel)
  have h25 : Checked 149505 800 364 := appendCheck h24 150273 13 rfl (by decide +kernel)
  have h26 : Checked 149505 832 382 := appendCheck h25 150305 18 rfl (by decide +kernel)
  have h27 : Checked 149505 864 398 := appendCheck h26 150337 16 rfl (by decide +kernel)
  have h28 : Checked 149505 896 413 := appendCheck h27 150369 15 rfl (by decide +kernel)
  have h29 : Checked 149505 928 426 := appendCheck h28 150401 13 rfl (by decide +kernel)
  have h30 : Checked 149505 960 443 := appendCheck h29 150433 17 rfl (by decide +kernel)
  have h31 : Checked 149505 992 459 := appendCheck h30 150465 16 rfl (by decide +kernel)
  have h32 : Checked 149505 1024 475 := appendCheck h31 150497 16 rfl (by decide +kernel)
  have h33 : Checked 149505 1056 488 := appendCheck h32 150529 13 rfl (by decide +kernel)
  have h34 : Checked 149505 1088 500 := appendCheck h33 150561 12 rfl (by decide +kernel)
  have h35 : Checked 149505 1120 512 := appendCheck h34 150593 12 rfl (by decide +kernel)
  have h36 : Checked 149505 1152 526 := appendCheck h35 150625 14 rfl (by decide +kernel)
  have h37 : Checked 149505 1184 541 := appendCheck h36 150657 15 rfl (by decide +kernel)
  have h38 : Checked 149505 1216 554 := appendCheck h37 150689 13 rfl (by decide +kernel)
  have h39 : Checked 149505 1248 571 := appendCheck h38 150721 17 rfl (by decide +kernel)
  have h40 : Checked 149505 1280 587 := appendCheck h39 150753 16 rfl (by decide +kernel)
  have h41 : Checked 149505 1312 599 := appendCheck h40 150785 12 rfl (by decide +kernel)
  have h42 : Checked 149505 1344 612 := appendCheck h41 150817 13 rfl (by decide +kernel)
  have h43 : Checked 149505 1376 629 := appendCheck h42 150849 17 rfl (by decide +kernel)
  have h44 : Checked 149505 1408 646 := appendCheck h43 150881 17 rfl (by decide +kernel)
  have h45 : Checked 149505 1440 658 := appendCheck h44 150913 12 rfl (by decide +kernel)
  have h46 : Checked 149505 1472 676 := appendCheck h45 150945 18 rfl (by decide +kernel)
  have h47 : Checked 149505 1504 689 := appendCheck h46 150977 13 rfl (by decide +kernel)
  have h48 : Checked 149505 1536 701 := appendCheck h47 151009 12 rfl (by decide +kernel)
  have h49 : Checked 149505 1568 722 := appendCheck h48 151041 21 rfl (by decide +kernel)
  have h50 : Checked 149505 1600 737 := appendCheck h49 151073 15 rfl (by decide +kernel)
  have h51 : Checked 149505 1632 757 := appendCheck h50 151105 20 rfl (by decide +kernel)
  have h52 : Checked 149505 1664 771 := appendCheck h51 151137 14 rfl (by decide +kernel)
  have h53 : Checked 149505 1696 786 := appendCheck h52 151169 15 rfl (by decide +kernel)
  have h54 : Checked 149505 1728 800 := appendCheck h53 151201 14 rfl (by decide +kernel)
  have h55 : Checked 149505 1760 816 := appendCheck h54 151233 16 rfl (by decide +kernel)
  have h56 : Checked 149505 1792 832 := appendCheck h55 151265 16 rfl (by decide +kernel)
  have h57 : Checked 149505 1824 845 := appendCheck h56 151297 13 rfl (by decide +kernel)
  have h58 : Checked 149505 1856 866 := appendCheck h57 151329 21 rfl (by decide +kernel)
  have h59 : Checked 149505 1888 885 := appendCheck h58 151361 19 rfl (by decide +kernel)
  have h60 : Checked 149505 1920 902 := appendCheck h59 151393 17 rfl (by decide +kernel)
  have h61 : Checked 149505 1952 921 := appendCheck h60 151425 19 rfl (by decide +kernel)
  have h62 : Checked 149505 1984 941 := appendCheck h61 151457 20 rfl (by decide +kernel)
  have h63 : Checked 149505 2016 956 := appendCheck h62 151489 15 rfl (by decide +kernel)
  have h64 : Checked 149505 2048 970 := appendCheck h63 151521 14 rfl (by decide +kernel)
  exact h64

theorem sharp (i j d : Nat)
    (h : valueAt i < 4096 ∧ valueAt j < 4096 ∧
      valueAt i = valueAt j + d) :
    H i = H j + d := by
  rw [(valueAt_ok i h.1).2, (valueAt_ok j h.2.1).2]
  exact h.2.2

theorem sharp_1 : H 150251 = H 150252 + 269 := by
  exact sharp 150251 150252 269 (by decide +kernel)

theorem sharp_2 : H 149582 = H 149581 + 287 := by
  exact sharp 149582 149581 287 (by decide +kernel)

theorem result (r : Nat → Nat → State) (e : r = run) :
    let f := fun n : Nat => (r 500 n).2.1 + (r 500 n).2.2
    let A := fun n : Nat =>
      f (n + 1) ≤ f n + 287 ∧ f n ≤ f (n + 1) + 269
    (∀ n : Nat, 149505 ≤ n → n ≤ 151552 →
      (r 500 n).1 = 1 ∧ (r 500 (n + 1)).1 = 1 ∧ A n) ∧
    f 150251 = f 150252 + 269 ∧
    f 149582 = f 149581 + 287 ∧
    ((List.range 2048).filter
      (fun i => f (149505 + i) == f (149505 + i + 1))).length = 970 := by
  subst r
  have hv := checked_sound allBlocks (by decide)
  refine ⟨?_, sharp_1, sharp_2, hv.2⟩
  intro n hn hn'
  have hu : n < 151553 := Nat.lt_succ_of_le hn'
  exact hv.1 n hn hu

end CertProof

theorem Conjectures.Collatz.AdjacentWindows0073Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let H := fun n : Nat => (run 500 n).2.1 + (run 500 n).2.2; let A := fun n : Nat => H (n+1) ≤ H n + 287 ∧ H n ≤ H (n+1) + 269; (∀ n : Nat, 149505 ≤ n → n ≤ 151552 → (run 500 n).1 = 1 ∧ (run 500 (n+1)).1 = 1 ∧ A n) ∧ H 150251 = H 150252 + 269 ∧ H 149582 = H 149581 + 287 ∧ ((List.range 2048).filter (fun i => H (149505+i) == H (149505+i+1))).length = 970) := by
  intro step run
  exact CertProof.result run rfl
