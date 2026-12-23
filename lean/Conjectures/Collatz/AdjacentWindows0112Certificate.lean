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
  (H (n + 1) ≤ H n + 362 ∧ H n ≤ H (n + 1) + 367)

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
  if x < 4096 ∧ y < 4096 ∧ y ≤ x + 362 ∧ x ≤ y + 367 then
    (if x == y then 1 else 0)
  else 4096

noncomputable def pairAt (n : Nat) : Nat :=
  pairCost (valueAt n) (valueAt (n + 1))

theorem pairAt_ok (n : Nat) (h : pairAt n < 4096) :
    Good n ∧ pairAt n = (if H n == H (n + 1) then 1 else 0) := by
  unfold pairAt pairCost at h ⊢
  by_cases hc :
      valueAt n < 4096 ∧ valueAt (n + 1) < 4096 ∧
      valueAt (n + 1) ≤ valueAt n + 362 ∧
      valueAt n ≤ valueAt (n + 1) + 367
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

theorem allBlocks : Checked 229377 2048 906 := by
  have h0 : Checked 229377 0 0 := emptyCheck 229377
  have h1 : Checked 229377 32 15 := appendCheck h0 229377 15 rfl (by decide +kernel)
  have h2 : Checked 229377 64 27 := appendCheck h1 229409 12 rfl (by decide +kernel)
  have h3 : Checked 229377 96 41 := appendCheck h2 229441 14 rfl (by decide +kernel)
  have h4 : Checked 229377 128 54 := appendCheck h3 229473 13 rfl (by decide +kernel)
  have h5 : Checked 229377 160 73 := appendCheck h4 229505 19 rfl (by decide +kernel)
  have h6 : Checked 229377 192 85 := appendCheck h5 229537 12 rfl (by decide +kernel)
  have h7 : Checked 229377 224 99 := appendCheck h6 229569 14 rfl (by decide +kernel)
  have h8 : Checked 229377 256 110 := appendCheck h7 229601 11 rfl (by decide +kernel)
  have h9 : Checked 229377 288 122 := appendCheck h8 229633 12 rfl (by decide +kernel)
  have h10 : Checked 229377 320 138 := appendCheck h9 229665 16 rfl (by decide +kernel)
  have h11 : Checked 229377 352 150 := appendCheck h10 229697 12 rfl (by decide +kernel)
  have h12 : Checked 229377 384 162 := appendCheck h11 229729 12 rfl (by decide +kernel)
  have h13 : Checked 229377 416 175 := appendCheck h12 229761 13 rfl (by decide +kernel)
  have h14 : Checked 229377 448 190 := appendCheck h13 229793 15 rfl (by decide +kernel)
  have h15 : Checked 229377 480 209 := appendCheck h14 229825 19 rfl (by decide +kernel)
  have h16 : Checked 229377 512 222 := appendCheck h15 229857 13 rfl (by decide +kernel)
  have h17 : Checked 229377 544 241 := appendCheck h16 229889 19 rfl (by decide +kernel)
  have h18 : Checked 229377 576 255 := appendCheck h17 229921 14 rfl (by decide +kernel)
  have h19 : Checked 229377 608 272 := appendCheck h18 229953 17 rfl (by decide +kernel)
  have h20 : Checked 229377 640 285 := appendCheck h19 229985 13 rfl (by decide +kernel)
  have h21 : Checked 229377 672 297 := appendCheck h20 230017 12 rfl (by decide +kernel)
  have h22 : Checked 229377 704 309 := appendCheck h21 230049 12 rfl (by decide +kernel)
  have h23 : Checked 229377 736 321 := appendCheck h22 230081 12 rfl (by decide +kernel)
  have h24 : Checked 229377 768 333 := appendCheck h23 230113 12 rfl (by decide +kernel)
  have h25 : Checked 229377 800 352 := appendCheck h24 230145 19 rfl (by decide +kernel)
  have h26 : Checked 229377 832 364 := appendCheck h25 230177 12 rfl (by decide +kernel)
  have h27 : Checked 229377 864 384 := appendCheck h26 230209 20 rfl (by decide +kernel)
  have h28 : Checked 229377 896 398 := appendCheck h27 230241 14 rfl (by decide +kernel)
  have h29 : Checked 229377 928 410 := appendCheck h28 230273 12 rfl (by decide +kernel)
  have h30 : Checked 229377 960 424 := appendCheck h29 230305 14 rfl (by decide +kernel)
  have h31 : Checked 229377 992 439 := appendCheck h30 230337 15 rfl (by decide +kernel)
  have h32 : Checked 229377 1024 452 := appendCheck h31 230369 13 rfl (by decide +kernel)
  have h33 : Checked 229377 1056 471 := appendCheck h32 230401 19 rfl (by decide +kernel)
  have h34 : Checked 229377 1088 482 := appendCheck h33 230433 11 rfl (by decide +kernel)
  have h35 : Checked 229377 1120 499 := appendCheck h34 230465 17 rfl (by decide +kernel)
  have h36 : Checked 229377 1152 511 := appendCheck h35 230497 12 rfl (by decide +kernel)
  have h37 : Checked 229377 1184 525 := appendCheck h36 230529 14 rfl (by decide +kernel)
  have h38 : Checked 229377 1216 539 := appendCheck h37 230561 14 rfl (by decide +kernel)
  have h39 : Checked 229377 1248 555 := appendCheck h38 230593 16 rfl (by decide +kernel)
  have h40 : Checked 229377 1280 570 := appendCheck h39 230625 15 rfl (by decide +kernel)
  have h41 : Checked 229377 1312 583 := appendCheck h40 230657 13 rfl (by decide +kernel)
  have h42 : Checked 229377 1344 600 := appendCheck h41 230689 17 rfl (by decide +kernel)
  have h43 : Checked 229377 1376 615 := appendCheck h42 230721 15 rfl (by decide +kernel)
  have h44 : Checked 229377 1408 629 := appendCheck h43 230753 14 rfl (by decide +kernel)
  have h45 : Checked 229377 1440 641 := appendCheck h44 230785 12 rfl (by decide +kernel)
  have h46 : Checked 229377 1472 654 := appendCheck h45 230817 13 rfl (by decide +kernel)
  have h47 : Checked 229377 1504 669 := appendCheck h46 230849 15 rfl (by decide +kernel)
  have h48 : Checked 229377 1536 683 := appendCheck h47 230881 14 rfl (by decide +kernel)
  have h49 : Checked 229377 1568 699 := appendCheck h48 230913 16 rfl (by decide +kernel)
  have h50 : Checked 229377 1600 714 := appendCheck h49 230945 15 rfl (by decide +kernel)
  have h51 : Checked 229377 1632 728 := appendCheck h50 230977 14 rfl (by decide +kernel)
  have h52 : Checked 229377 1664 740 := appendCheck h51 231009 12 rfl (by decide +kernel)
  have h53 : Checked 229377 1696 756 := appendCheck h52 231041 16 rfl (by decide +kernel)
  have h54 : Checked 229377 1728 770 := appendCheck h53 231073 14 rfl (by decide +kernel)
  have h55 : Checked 229377 1760 784 := appendCheck h54 231105 14 rfl (by decide +kernel)
  have h56 : Checked 229377 1792 796 := appendCheck h55 231137 12 rfl (by decide +kernel)
  have h57 : Checked 229377 1824 811 := appendCheck h56 231169 15 rfl (by decide +kernel)
  have h58 : Checked 229377 1856 827 := appendCheck h57 231201 16 rfl (by decide +kernel)
  have h59 : Checked 229377 1888 838 := appendCheck h58 231233 11 rfl (by decide +kernel)
  have h60 : Checked 229377 1920 854 := appendCheck h59 231265 16 rfl (by decide +kernel)
  have h61 : Checked 229377 1952 867 := appendCheck h60 231297 13 rfl (by decide +kernel)
  have h62 : Checked 229377 1984 882 := appendCheck h61 231329 15 rfl (by decide +kernel)
  have h63 : Checked 229377 2016 894 := appendCheck h62 231361 12 rfl (by decide +kernel)
  have h64 : Checked 229377 2048 906 := appendCheck h63 231393 12 rfl (by decide +kernel)
  exact h64

theorem sharp (i j d : Nat)
    (h : valueAt i < 4096 ∧ valueAt j < 4096 ∧
      valueAt i = valueAt j + d) :
    H i = H j + d := by
  rw [(valueAt_ok i h.1).2, (valueAt_ok j h.2.1).2]
  exact h.2.2

theorem sharp_1 : H 230631 = H 230632 + 367 := by
  exact sharp 230631 230632 367 (by decide +kernel)

theorem sharp_2 : H 230631 = H 230630 + 362 := by
  exact sharp 230631 230630 362 (by decide +kernel)

theorem result (r : Nat → Nat → State) (e : r = run) :
    let f := fun n : Nat => (r 500 n).2.1 + (r 500 n).2.2
    let A := fun n : Nat =>
      f (n + 1) ≤ f n + 362 ∧ f n ≤ f (n + 1) + 367
    (∀ n : Nat, 229377 ≤ n → n ≤ 231424 →
      (r 500 n).1 = 1 ∧ (r 500 (n + 1)).1 = 1 ∧ A n) ∧
    f 230631 = f 230632 + 367 ∧
    f 230631 = f 230630 + 362 ∧
    ((List.range 2048).filter
      (fun i => f (229377 + i) == f (229377 + i + 1))).length = 906 := by
  subst r
  have hv := checked_sound allBlocks (by decide)
  refine ⟨?_, sharp_1, sharp_2, hv.2⟩
  intro n hn hn'
  have hu : n < 231425 := Nat.lt_succ_of_le hn'
  exact hv.1 n hn hu

end CertProof

theorem Conjectures.Collatz.AdjacentWindows0112Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let H := fun n : Nat => (run 500 n).2.1 + (run 500 n).2.2; let A := fun n : Nat => H (n+1) ≤ H n + 362 ∧ H n ≤ H (n+1) + 367; (∀ n : Nat, 229377 ≤ n → n ≤ 231424 → (run 500 n).1 = 1 ∧ (run 500 (n+1)).1 = 1 ∧ A n) ∧ H 230631 = H 230632 + 367 ∧ H 230631 = H 230630 + 362 ∧ ((List.range 2048).filter (fun i => H (229377+i) == H (229377+i+1))).length = 906) := by
  intro step run
  exact CertProof.result run rfl
