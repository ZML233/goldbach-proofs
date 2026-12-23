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

theorem allBlocks : Checked 313345 2048 979 := by
  have h0 : Checked 313345 0 0 := emptyCheck 313345
  have h1 : Checked 313345 32 14 := appendCheck h0 313345 14 rfl (by decide +kernel)
  have h2 : Checked 313345 64 33 := appendCheck h1 313377 19 rfl (by decide +kernel)
  have h3 : Checked 313345 96 48 := appendCheck h2 313409 15 rfl (by decide +kernel)
  have h4 : Checked 313345 128 59 := appendCheck h3 313441 11 rfl (by decide +kernel)
  have h5 : Checked 313345 160 72 := appendCheck h4 313473 13 rfl (by decide +kernel)
  have h6 : Checked 313345 192 85 := appendCheck h5 313505 13 rfl (by decide +kernel)
  have h7 : Checked 313345 224 101 := appendCheck h6 313537 16 rfl (by decide +kernel)
  have h8 : Checked 313345 256 116 := appendCheck h7 313569 15 rfl (by decide +kernel)
  have h9 : Checked 313345 288 126 := appendCheck h8 313601 10 rfl (by decide +kernel)
  have h10 : Checked 313345 320 141 := appendCheck h9 313633 15 rfl (by decide +kernel)
  have h11 : Checked 313345 352 160 := appendCheck h10 313665 19 rfl (by decide +kernel)
  have h12 : Checked 313345 384 172 := appendCheck h11 313697 12 rfl (by decide +kernel)
  have h13 : Checked 313345 416 189 := appendCheck h12 313729 17 rfl (by decide +kernel)
  have h14 : Checked 313345 448 205 := appendCheck h13 313761 16 rfl (by decide +kernel)
  have h15 : Checked 313345 480 225 := appendCheck h14 313793 20 rfl (by decide +kernel)
  have h16 : Checked 313345 512 237 := appendCheck h15 313825 12 rfl (by decide +kernel)
  have h17 : Checked 313345 544 253 := appendCheck h16 313857 16 rfl (by decide +kernel)
  have h18 : Checked 313345 576 271 := appendCheck h17 313889 18 rfl (by decide +kernel)
  have h19 : Checked 313345 608 288 := appendCheck h18 313921 17 rfl (by decide +kernel)
  have h20 : Checked 313345 640 303 := appendCheck h19 313953 15 rfl (by decide +kernel)
  have h21 : Checked 313345 672 320 := appendCheck h20 313985 17 rfl (by decide +kernel)
  have h22 : Checked 313345 704 335 := appendCheck h21 314017 15 rfl (by decide +kernel)
  have h23 : Checked 313345 736 352 := appendCheck h22 314049 17 rfl (by decide +kernel)
  have h24 : Checked 313345 768 371 := appendCheck h23 314081 19 rfl (by decide +kernel)
  have h25 : Checked 313345 800 389 := appendCheck h24 314113 18 rfl (by decide +kernel)
  have h26 : Checked 313345 832 405 := appendCheck h25 314145 16 rfl (by decide +kernel)
  have h27 : Checked 313345 864 420 := appendCheck h26 314177 15 rfl (by decide +kernel)
  have h28 : Checked 313345 896 433 := appendCheck h27 314209 13 rfl (by decide +kernel)
  have h29 : Checked 313345 928 447 := appendCheck h28 314241 14 rfl (by decide +kernel)
  have h30 : Checked 313345 960 464 := appendCheck h29 314273 17 rfl (by decide +kernel)
  have h31 : Checked 313345 992 477 := appendCheck h30 314305 13 rfl (by decide +kernel)
  have h32 : Checked 313345 1024 492 := appendCheck h31 314337 15 rfl (by decide +kernel)
  have h33 : Checked 313345 1056 504 := appendCheck h32 314369 12 rfl (by decide +kernel)
  have h34 : Checked 313345 1088 516 := appendCheck h33 314401 12 rfl (by decide +kernel)
  have h35 : Checked 313345 1120 531 := appendCheck h34 314433 15 rfl (by decide +kernel)
  have h36 : Checked 313345 1152 546 := appendCheck h35 314465 15 rfl (by decide +kernel)
  have h37 : Checked 313345 1184 560 := appendCheck h36 314497 14 rfl (by decide +kernel)
  have h38 : Checked 313345 1216 574 := appendCheck h37 314529 14 rfl (by decide +kernel)
  have h39 : Checked 313345 1248 595 := appendCheck h38 314561 21 rfl (by decide +kernel)
  have h40 : Checked 313345 1280 610 := appendCheck h39 314593 15 rfl (by decide +kernel)
  have h41 : Checked 313345 1312 624 := appendCheck h40 314625 14 rfl (by decide +kernel)
  have h42 : Checked 313345 1344 641 := appendCheck h41 314657 17 rfl (by decide +kernel)
  have h43 : Checked 313345 1376 656 := appendCheck h42 314689 15 rfl (by decide +kernel)
  have h44 : Checked 313345 1408 669 := appendCheck h43 314721 13 rfl (by decide +kernel)
  have h45 : Checked 313345 1440 682 := appendCheck h44 314753 13 rfl (by decide +kernel)
  have h46 : Checked 313345 1472 702 := appendCheck h45 314785 20 rfl (by decide +kernel)
  have h47 : Checked 313345 1504 718 := appendCheck h46 314817 16 rfl (by decide +kernel)
  have h48 : Checked 313345 1536 730 := appendCheck h47 314849 12 rfl (by decide +kernel)
  have h49 : Checked 313345 1568 741 := appendCheck h48 314881 11 rfl (by decide +kernel)
  have h50 : Checked 313345 1600 754 := appendCheck h49 314913 13 rfl (by decide +kernel)
  have h51 : Checked 313345 1632 775 := appendCheck h50 314945 21 rfl (by decide +kernel)
  have h52 : Checked 313345 1664 790 := appendCheck h51 314977 15 rfl (by decide +kernel)
  have h53 : Checked 313345 1696 801 := appendCheck h52 315009 11 rfl (by decide +kernel)
  have h54 : Checked 313345 1728 812 := appendCheck h53 315041 11 rfl (by decide +kernel)
  have h55 : Checked 313345 1760 827 := appendCheck h54 315073 15 rfl (by decide +kernel)
  have h56 : Checked 313345 1792 841 := appendCheck h55 315105 14 rfl (by decide +kernel)
  have h57 : Checked 313345 1824 857 := appendCheck h56 315137 16 rfl (by decide +kernel)
  have h58 : Checked 313345 1856 882 := appendCheck h57 315169 25 rfl (by decide +kernel)
  have h59 : Checked 313345 1888 901 := appendCheck h58 315201 19 rfl (by decide +kernel)
  have h60 : Checked 313345 1920 917 := appendCheck h59 315233 16 rfl (by decide +kernel)
  have h61 : Checked 313345 1952 933 := appendCheck h60 315265 16 rfl (by decide +kernel)
  have h62 : Checked 313345 1984 951 := appendCheck h61 315297 18 rfl (by decide +kernel)
  have h63 : Checked 313345 2016 965 := appendCheck h62 315329 14 rfl (by decide +kernel)
  have h64 : Checked 313345 2048 979 := appendCheck h63 315361 14 rfl (by decide +kernel)
  exact h64

theorem sharp (i j d : Nat)
    (h : valueAt i < 1024 ∧ valueAt j < 1024 ∧
      valueAt i = valueAt j + d) :
    H i = H j + d := by
  rw [(valueAt_ok i h.1).2, (valueAt_ok j h.2.1).2]
  exact h.2.2

theorem sharp_1 : H 315391 = H 315392 + 274 := by
  exact sharp 315391 315392 274 (by decide +kernel)

theorem sharp_2 : H 315177 = H 315176 + 261 := by
  exact sharp 315177 315176 261 (by decide +kernel)

theorem result (r : Nat → Nat → State) (e : r = run) :
    let f := fun n : Nat => (r 500 n).2.1 + (r 500 n).2.2
    let A := fun n : Nat =>
      f (n + 1) ≤ f n + 261 ∧ f n ≤ f (n + 1) + 274
    (∀ n : Nat, 313345 ≤ n → n ≤ 315392 →
      (r 500 n).1 = 1 ∧ (r 500 (n + 1)).1 = 1 ∧ A n) ∧
    f 315391 = f 315392 + 274 ∧
    f 315177 = f 315176 + 261 ∧
    ((List.range 2048).filter
      (fun i => f (313345 + i) == f (313345 + i + 1))).length = 979 := by
  subst r
  have hv := checked_sound allBlocks (by decide)
  refine ⟨?_, sharp_1, sharp_2, hv.2⟩
  intro n hn hn'
  have hu : n < 315393 := Nat.lt_succ_of_le hn'
  exact hv.1 n hn hu

end CertProof

theorem Conjectures.Collatz.AdjacentWindows0153Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let H := fun n : Nat => (run 500 n).2.1 + (run 500 n).2.2; let A := fun n : Nat => H (n+1) ≤ H n + 261 ∧ H n ≤ H (n+1) + 274; (∀ n : Nat, 313345 ≤ n → n ≤ 315392 → (run 500 n).1 = 1 ∧ (run 500 (n+1)).1 = 1 ∧ A n) ∧ H 315391 = H 315392 + 274 ∧ H 315177 = H 315176 + 261 ∧ ((List.range 2048).filter (fun i => H (313345+i) == H (313345+i+1))).length = 979) := by
  intro step run
  exact CertProof.result run rfl
