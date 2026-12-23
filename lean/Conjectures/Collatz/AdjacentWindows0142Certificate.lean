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
  (H (n + 1) ≤ H n + 300 ∧ H n ≤ H (n + 1) + 300)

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
  if x < 1024 ∧ y < 1024 ∧ y ≤ x + 300 ∧ x ≤ y + 300 then
    (if x == y then 1 else 0)
  else 1024

noncomputable def pairAt (n : Nat) : Nat :=
  pairCost (valueAt n) (valueAt (n + 1))

theorem pairAt_ok (n : Nat) (h : pairAt n < 1024) :
    Good n ∧ pairAt n = (if H n == H (n + 1) then 1 else 0) := by
  unfold pairAt pairCost at h ⊢
  by_cases hc :
      valueAt n < 1024 ∧ valueAt (n + 1) < 1024 ∧
      valueAt (n + 1) ≤ valueAt n + 300 ∧
      valueAt n ≤ valueAt (n + 1) + 300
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

theorem allBlocks : Checked 290817 2048 964 := by
  have h0 : Checked 290817 0 0 := emptyCheck 290817
  have h1 : Checked 290817 32 13 := appendCheck h0 290817 13 rfl (by decide +kernel)
  have h2 : Checked 290817 64 28 := appendCheck h1 290849 15 rfl (by decide +kernel)
  have h3 : Checked 290817 96 39 := appendCheck h2 290881 11 rfl (by decide +kernel)
  have h4 : Checked 290817 128 60 := appendCheck h3 290913 21 rfl (by decide +kernel)
  have h5 : Checked 290817 160 73 := appendCheck h4 290945 13 rfl (by decide +kernel)
  have h6 : Checked 290817 192 88 := appendCheck h5 290977 15 rfl (by decide +kernel)
  have h7 : Checked 290817 224 108 := appendCheck h6 291009 20 rfl (by decide +kernel)
  have h8 : Checked 290817 256 120 := appendCheck h7 291041 12 rfl (by decide +kernel)
  have h9 : Checked 290817 288 132 := appendCheck h8 291073 12 rfl (by decide +kernel)
  have h10 : Checked 290817 320 151 := appendCheck h9 291105 19 rfl (by decide +kernel)
  have h11 : Checked 290817 352 161 := appendCheck h10 291137 10 rfl (by decide +kernel)
  have h12 : Checked 290817 384 178 := appendCheck h11 291169 17 rfl (by decide +kernel)
  have h13 : Checked 290817 416 196 := appendCheck h12 291201 18 rfl (by decide +kernel)
  have h14 : Checked 290817 448 213 := appendCheck h13 291233 17 rfl (by decide +kernel)
  have h15 : Checked 290817 480 231 := appendCheck h14 291265 18 rfl (by decide +kernel)
  have h16 : Checked 290817 512 247 := appendCheck h15 291297 16 rfl (by decide +kernel)
  have h17 : Checked 290817 544 260 := appendCheck h16 291329 13 rfl (by decide +kernel)
  have h18 : Checked 290817 576 275 := appendCheck h17 291361 15 rfl (by decide +kernel)
  have h19 : Checked 290817 608 293 := appendCheck h18 291393 18 rfl (by decide +kernel)
  have h20 : Checked 290817 640 308 := appendCheck h19 291425 15 rfl (by decide +kernel)
  have h21 : Checked 290817 672 322 := appendCheck h20 291457 14 rfl (by decide +kernel)
  have h22 : Checked 290817 704 334 := appendCheck h21 291489 12 rfl (by decide +kernel)
  have h23 : Checked 290817 736 349 := appendCheck h22 291521 15 rfl (by decide +kernel)
  have h24 : Checked 290817 768 359 := appendCheck h23 291553 10 rfl (by decide +kernel)
  have h25 : Checked 290817 800 371 := appendCheck h24 291585 12 rfl (by decide +kernel)
  have h26 : Checked 290817 832 389 := appendCheck h25 291617 18 rfl (by decide +kernel)
  have h27 : Checked 290817 864 403 := appendCheck h26 291649 14 rfl (by decide +kernel)
  have h28 : Checked 290817 896 424 := appendCheck h27 291681 21 rfl (by decide +kernel)
  have h29 : Checked 290817 928 444 := appendCheck h28 291713 20 rfl (by decide +kernel)
  have h30 : Checked 290817 960 459 := appendCheck h29 291745 15 rfl (by decide +kernel)
  have h31 : Checked 290817 992 473 := appendCheck h30 291777 14 rfl (by decide +kernel)
  have h32 : Checked 290817 1024 492 := appendCheck h31 291809 19 rfl (by decide +kernel)
  have h33 : Checked 290817 1056 505 := appendCheck h32 291841 13 rfl (by decide +kernel)
  have h34 : Checked 290817 1088 520 := appendCheck h33 291873 15 rfl (by decide +kernel)
  have h35 : Checked 290817 1120 533 := appendCheck h34 291905 13 rfl (by decide +kernel)
  have h36 : Checked 290817 1152 551 := appendCheck h35 291937 18 rfl (by decide +kernel)
  have h37 : Checked 290817 1184 565 := appendCheck h36 291969 14 rfl (by decide +kernel)
  have h38 : Checked 290817 1216 578 := appendCheck h37 292001 13 rfl (by decide +kernel)
  have h39 : Checked 290817 1248 593 := appendCheck h38 292033 15 rfl (by decide +kernel)
  have h40 : Checked 290817 1280 609 := appendCheck h39 292065 16 rfl (by decide +kernel)
  have h41 : Checked 290817 1312 625 := appendCheck h40 292097 16 rfl (by decide +kernel)
  have h42 : Checked 290817 1344 640 := appendCheck h41 292129 15 rfl (by decide +kernel)
  have h43 : Checked 290817 1376 656 := appendCheck h42 292161 16 rfl (by decide +kernel)
  have h44 : Checked 290817 1408 671 := appendCheck h43 292193 15 rfl (by decide +kernel)
  have h45 : Checked 290817 1440 683 := appendCheck h44 292225 12 rfl (by decide +kernel)
  have h46 : Checked 290817 1472 697 := appendCheck h45 292257 14 rfl (by decide +kernel)
  have h47 : Checked 290817 1504 718 := appendCheck h46 292289 21 rfl (by decide +kernel)
  have h48 : Checked 290817 1536 730 := appendCheck h47 292321 12 rfl (by decide +kernel)
  have h49 : Checked 290817 1568 742 := appendCheck h48 292353 12 rfl (by decide +kernel)
  have h50 : Checked 290817 1600 756 := appendCheck h49 292385 14 rfl (by decide +kernel)
  have h51 : Checked 290817 1632 770 := appendCheck h50 292417 14 rfl (by decide +kernel)
  have h52 : Checked 290817 1664 785 := appendCheck h51 292449 15 rfl (by decide +kernel)
  have h53 : Checked 290817 1696 799 := appendCheck h52 292481 14 rfl (by decide +kernel)
  have h54 : Checked 290817 1728 815 := appendCheck h53 292513 16 rfl (by decide +kernel)
  have h55 : Checked 290817 1760 828 := appendCheck h54 292545 13 rfl (by decide +kernel)
  have h56 : Checked 290817 1792 844 := appendCheck h55 292577 16 rfl (by decide +kernel)
  have h57 : Checked 290817 1824 855 := appendCheck h56 292609 11 rfl (by decide +kernel)
  have h58 : Checked 290817 1856 870 := appendCheck h57 292641 15 rfl (by decide +kernel)
  have h59 : Checked 290817 1888 885 := appendCheck h58 292673 15 rfl (by decide +kernel)
  have h60 : Checked 290817 1920 902 := appendCheck h59 292705 17 rfl (by decide +kernel)
  have h61 : Checked 290817 1952 919 := appendCheck h60 292737 17 rfl (by decide +kernel)
  have h62 : Checked 290817 1984 934 := appendCheck h61 292769 15 rfl (by decide +kernel)
  have h63 : Checked 290817 2016 949 := appendCheck h62 292801 15 rfl (by decide +kernel)
  have h64 : Checked 290817 2048 964 := appendCheck h63 292833 15 rfl (by decide +kernel)
  exact h64

theorem sharp (i j d : Nat)
    (h : valueAt i < 1024 ∧ valueAt j < 1024 ∧
      valueAt i = valueAt j + d) :
    H i = H j + d := by
  rw [(valueAt_ok i h.1).2, (valueAt_ok j h.2.1).2]
  exact h.2.2

theorem sharp_1 : H 292481 = H 292482 + 300 := by
  exact sharp 292481 292482 300 (by decide +kernel)

theorem sharp_2 : H 292481 = H 292480 + 300 := by
  exact sharp 292481 292480 300 (by decide +kernel)

theorem result (r : Nat → Nat → State) (e : r = run) :
    let f := fun n : Nat => (r 500 n).2.1 + (r 500 n).2.2
    let A := fun n : Nat =>
      f (n + 1) ≤ f n + 300 ∧ f n ≤ f (n + 1) + 300
    (∀ n : Nat, 290817 ≤ n → n ≤ 292864 →
      (r 500 n).1 = 1 ∧ (r 500 (n + 1)).1 = 1 ∧ A n) ∧
    f 292481 = f 292482 + 300 ∧
    f 292481 = f 292480 + 300 ∧
    ((List.range 2048).filter
      (fun i => f (290817 + i) == f (290817 + i + 1))).length = 964 := by
  subst r
  have hv := checked_sound allBlocks (by decide)
  refine ⟨?_, sharp_1, sharp_2, hv.2⟩
  intro n hn hn'
  have hu : n < 292865 := Nat.lt_succ_of_le hn'
  exact hv.1 n hn hu

end CertProof

theorem Conjectures.Collatz.AdjacentWindows0142Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let H := fun n : Nat => (run 500 n).2.1 + (run 500 n).2.2; let A := fun n : Nat => H (n+1) ≤ H n + 300 ∧ H n ≤ H (n+1) + 300; (∀ n : Nat, 290817 ≤ n → n ≤ 292864 → (run 500 n).1 = 1 ∧ (run 500 (n+1)).1 = 1 ∧ A n) ∧ H 292481 = H 292482 + 300 ∧ H 292481 = H 292480 + 300 ∧ ((List.range 2048).filter (fun i => H (290817+i) == H (290817+i+1))).length = 964) := by
  intro step run
  exact CertProof.result run rfl
