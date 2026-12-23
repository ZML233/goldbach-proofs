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
  (H (n + 1) ≤ H n + 274 ∧ H n ≤ H (n + 1) + 274)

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
  if x < 1024 ∧ y < 1024 ∧ y ≤ x + 274 ∧ x ≤ y + 274 then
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

theorem allBlocks : Checked 266241 2048 940 := by
  have h0 : Checked 266241 0 0 := emptyCheck 266241
  have h1 : Checked 266241 32 17 := appendCheck h0 266241 17 rfl (by decide +kernel)
  have h2 : Checked 266241 64 32 := appendCheck h1 266273 15 rfl (by decide +kernel)
  have h3 : Checked 266241 96 48 := appendCheck h2 266305 16 rfl (by decide +kernel)
  have h4 : Checked 266241 128 61 := appendCheck h3 266337 13 rfl (by decide +kernel)
  have h5 : Checked 266241 160 74 := appendCheck h4 266369 13 rfl (by decide +kernel)
  have h6 : Checked 266241 192 89 := appendCheck h5 266401 15 rfl (by decide +kernel)
  have h7 : Checked 266241 224 105 := appendCheck h6 266433 16 rfl (by decide +kernel)
  have h8 : Checked 266241 256 116 := appendCheck h7 266465 11 rfl (by decide +kernel)
  have h9 : Checked 266241 288 129 := appendCheck h8 266497 13 rfl (by decide +kernel)
  have h10 : Checked 266241 320 144 := appendCheck h9 266529 15 rfl (by decide +kernel)
  have h11 : Checked 266241 352 155 := appendCheck h10 266561 11 rfl (by decide +kernel)
  have h12 : Checked 266241 384 167 := appendCheck h11 266593 12 rfl (by decide +kernel)
  have h13 : Checked 266241 416 185 := appendCheck h12 266625 18 rfl (by decide +kernel)
  have h14 : Checked 266241 448 202 := appendCheck h13 266657 17 rfl (by decide +kernel)
  have h15 : Checked 266241 480 219 := appendCheck h14 266689 17 rfl (by decide +kernel)
  have h16 : Checked 266241 512 231 := appendCheck h15 266721 12 rfl (by decide +kernel)
  have h17 : Checked 266241 544 243 := appendCheck h16 266753 12 rfl (by decide +kernel)
  have h18 : Checked 266241 576 259 := appendCheck h17 266785 16 rfl (by decide +kernel)
  have h19 : Checked 266241 608 279 := appendCheck h18 266817 20 rfl (by decide +kernel)
  have h20 : Checked 266241 640 296 := appendCheck h19 266849 17 rfl (by decide +kernel)
  have h21 : Checked 266241 672 310 := appendCheck h20 266881 14 rfl (by decide +kernel)
  have h22 : Checked 266241 704 323 := appendCheck h21 266913 13 rfl (by decide +kernel)
  have h23 : Checked 266241 736 334 := appendCheck h22 266945 11 rfl (by decide +kernel)
  have h24 : Checked 266241 768 345 := appendCheck h23 266977 11 rfl (by decide +kernel)
  have h25 : Checked 266241 800 363 := appendCheck h24 267009 18 rfl (by decide +kernel)
  have h26 : Checked 266241 832 378 := appendCheck h25 267041 15 rfl (by decide +kernel)
  have h27 : Checked 266241 864 397 := appendCheck h26 267073 19 rfl (by decide +kernel)
  have h28 : Checked 266241 896 412 := appendCheck h27 267105 15 rfl (by decide +kernel)
  have h29 : Checked 266241 928 426 := appendCheck h28 267137 14 rfl (by decide +kernel)
  have h30 : Checked 266241 960 441 := appendCheck h29 267169 15 rfl (by decide +kernel)
  have h31 : Checked 266241 992 458 := appendCheck h30 267201 17 rfl (by decide +kernel)
  have h32 : Checked 266241 1024 476 := appendCheck h31 267233 18 rfl (by decide +kernel)
  have h33 : Checked 266241 1056 490 := appendCheck h32 267265 14 rfl (by decide +kernel)
  have h34 : Checked 266241 1088 503 := appendCheck h33 267297 13 rfl (by decide +kernel)
  have h35 : Checked 266241 1120 516 := appendCheck h34 267329 13 rfl (by decide +kernel)
  have h36 : Checked 266241 1152 529 := appendCheck h35 267361 13 rfl (by decide +kernel)
  have h37 : Checked 266241 1184 543 := appendCheck h36 267393 14 rfl (by decide +kernel)
  have h38 : Checked 266241 1216 559 := appendCheck h37 267425 16 rfl (by decide +kernel)
  have h39 : Checked 266241 1248 578 := appendCheck h38 267457 19 rfl (by decide +kernel)
  have h40 : Checked 266241 1280 592 := appendCheck h39 267489 14 rfl (by decide +kernel)
  have h41 : Checked 266241 1312 604 := appendCheck h40 267521 12 rfl (by decide +kernel)
  have h42 : Checked 266241 1344 623 := appendCheck h41 267553 19 rfl (by decide +kernel)
  have h43 : Checked 266241 1376 639 := appendCheck h42 267585 16 rfl (by decide +kernel)
  have h44 : Checked 266241 1408 651 := appendCheck h43 267617 12 rfl (by decide +kernel)
  have h45 : Checked 266241 1440 665 := appendCheck h44 267649 14 rfl (by decide +kernel)
  have h46 : Checked 266241 1472 681 := appendCheck h45 267681 16 rfl (by decide +kernel)
  have h47 : Checked 266241 1504 693 := appendCheck h46 267713 12 rfl (by decide +kernel)
  have h48 : Checked 266241 1536 704 := appendCheck h47 267745 11 rfl (by decide +kernel)
  have h49 : Checked 266241 1568 717 := appendCheck h48 267777 13 rfl (by decide +kernel)
  have h50 : Checked 266241 1600 730 := appendCheck h49 267809 13 rfl (by decide +kernel)
  have h51 : Checked 266241 1632 744 := appendCheck h50 267841 14 rfl (by decide +kernel)
  have h52 : Checked 266241 1664 761 := appendCheck h51 267873 17 rfl (by decide +kernel)
  have h53 : Checked 266241 1696 776 := appendCheck h52 267905 15 rfl (by decide +kernel)
  have h54 : Checked 266241 1728 792 := appendCheck h53 267937 16 rfl (by decide +kernel)
  have h55 : Checked 266241 1760 808 := appendCheck h54 267969 16 rfl (by decide +kernel)
  have h56 : Checked 266241 1792 823 := appendCheck h55 268001 15 rfl (by decide +kernel)
  have h57 : Checked 266241 1824 836 := appendCheck h56 268033 13 rfl (by decide +kernel)
  have h58 : Checked 266241 1856 848 := appendCheck h57 268065 12 rfl (by decide +kernel)
  have h59 : Checked 266241 1888 862 := appendCheck h58 268097 14 rfl (by decide +kernel)
  have h60 : Checked 266241 1920 880 := appendCheck h59 268129 18 rfl (by decide +kernel)
  have h61 : Checked 266241 1952 897 := appendCheck h60 268161 17 rfl (by decide +kernel)
  have h62 : Checked 266241 1984 914 := appendCheck h61 268193 17 rfl (by decide +kernel)
  have h63 : Checked 266241 2016 927 := appendCheck h62 268225 13 rfl (by decide +kernel)
  have h64 : Checked 266241 2048 940 := appendCheck h63 268257 13 rfl (by decide +kernel)
  exact h64

theorem sharp (i j d : Nat)
    (h : valueAt i < 1024 ∧ valueAt j < 1024 ∧
      valueAt i = valueAt j + d) :
    H i = H j + d := by
  rw [(valueAt_ok i h.1).2, (valueAt_ok j h.2.1).2]
  exact h.2.2

theorem sharp_1 : H 267113 = H 267114 + 274 := by
  exact sharp 267113 267114 274 (by decide +kernel)

theorem sharp_2 : H 267113 = H 267112 + 274 := by
  exact sharp 267113 267112 274 (by decide +kernel)

theorem result (r : Nat → Nat → State) (e : r = run) :
    let f := fun n : Nat => (r 500 n).2.1 + (r 500 n).2.2
    let A := fun n : Nat =>
      f (n + 1) ≤ f n + 274 ∧ f n ≤ f (n + 1) + 274
    (∀ n : Nat, 266241 ≤ n → n ≤ 268288 →
      (r 500 n).1 = 1 ∧ (r 500 (n + 1)).1 = 1 ∧ A n) ∧
    f 267113 = f 267114 + 274 ∧
    f 267113 = f 267112 + 274 ∧
    ((List.range 2048).filter
      (fun i => f (266241 + i) == f (266241 + i + 1))).length = 940 := by
  subst r
  have hv := checked_sound allBlocks (by decide)
  refine ⟨?_, sharp_1, sharp_2, hv.2⟩
  intro n hn hn'
  have hu : n < 268289 := Nat.lt_succ_of_le hn'
  exact hv.1 n hn hu

end CertProof

theorem Conjectures.Collatz.AdjacentWindows0130Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let H := fun n : Nat => (run 500 n).2.1 + (run 500 n).2.2; let A := fun n : Nat => H (n+1) ≤ H n + 274 ∧ H n ≤ H (n+1) + 274; (∀ n : Nat, 266241 ≤ n → n ≤ 268288 → (run 500 n).1 = 1 ∧ (run 500 (n+1)).1 = 1 ∧ A n) ∧ H 267113 = H 267114 + 274 ∧ H 267113 = H 267112 + 274 ∧ ((List.range 2048).filter (fun i => H (266241+i) == H (266241+i+1))).length = 940) := by
  intro step run
  exact CertProof.result run rfl
