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
  (H (n + 1) ≤ H n + 243 ∧ H n ≤ H (n + 1) + 282)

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
  if x < 4096 ∧ y < 4096 ∧ y ≤ x + 243 ∧ x ≤ y + 282 then
    (if x == y then 1 else 0)
  else 4096

noncomputable def pairAt (n : Nat) : Nat :=
  pairCost (valueAt n) (valueAt (n + 1))

theorem pairAt_ok (n : Nat) (h : pairAt n < 4096) :
    Good n ∧ pairAt n = (if H n == H (n + 1) then 1 else 0) := by
  unfold pairAt pairCost at h ⊢
  by_cases hc :
      valueAt n < 4096 ∧ valueAt (n + 1) < 4096 ∧
      valueAt (n + 1) ≤ valueAt n + 243 ∧
      valueAt n ≤ valueAt (n + 1) + 282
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

theorem allBlocks : Checked 102401 2048 933 := by
  have h0 : Checked 102401 0 0 := emptyCheck 102401
  have h1 : Checked 102401 32 14 := appendCheck h0 102401 14 rfl (by decide +kernel)
  have h2 : Checked 102401 64 26 := appendCheck h1 102433 12 rfl (by decide +kernel)
  have h3 : Checked 102401 96 37 := appendCheck h2 102465 11 rfl (by decide +kernel)
  have h4 : Checked 102401 128 52 := appendCheck h3 102497 15 rfl (by decide +kernel)
  have h5 : Checked 102401 160 65 := appendCheck h4 102529 13 rfl (by decide +kernel)
  have h6 : Checked 102401 192 79 := appendCheck h5 102561 14 rfl (by decide +kernel)
  have h7 : Checked 102401 224 95 := appendCheck h6 102593 16 rfl (by decide +kernel)
  have h8 : Checked 102401 256 107 := appendCheck h7 102625 12 rfl (by decide +kernel)
  have h9 : Checked 102401 288 124 := appendCheck h8 102657 17 rfl (by decide +kernel)
  have h10 : Checked 102401 320 139 := appendCheck h9 102689 15 rfl (by decide +kernel)
  have h11 : Checked 102401 352 149 := appendCheck h10 102721 10 rfl (by decide +kernel)
  have h12 : Checked 102401 384 161 := appendCheck h11 102753 12 rfl (by decide +kernel)
  have h13 : Checked 102401 416 177 := appendCheck h12 102785 16 rfl (by decide +kernel)
  have h14 : Checked 102401 448 194 := appendCheck h13 102817 17 rfl (by decide +kernel)
  have h15 : Checked 102401 480 219 := appendCheck h14 102849 25 rfl (by decide +kernel)
  have h16 : Checked 102401 512 232 := appendCheck h15 102881 13 rfl (by decide +kernel)
  have h17 : Checked 102401 544 243 := appendCheck h16 102913 11 rfl (by decide +kernel)
  have h18 : Checked 102401 576 258 := appendCheck h17 102945 15 rfl (by decide +kernel)
  have h19 : Checked 102401 608 273 := appendCheck h18 102977 15 rfl (by decide +kernel)
  have h20 : Checked 102401 640 289 := appendCheck h19 103009 16 rfl (by decide +kernel)
  have h21 : Checked 102401 672 305 := appendCheck h20 103041 16 rfl (by decide +kernel)
  have h22 : Checked 102401 704 317 := appendCheck h21 103073 12 rfl (by decide +kernel)
  have h23 : Checked 102401 736 330 := appendCheck h22 103105 13 rfl (by decide +kernel)
  have h24 : Checked 102401 768 346 := appendCheck h23 103137 16 rfl (by decide +kernel)
  have h25 : Checked 102401 800 360 := appendCheck h24 103169 14 rfl (by decide +kernel)
  have h26 : Checked 102401 832 375 := appendCheck h25 103201 15 rfl (by decide +kernel)
  have h27 : Checked 102401 864 389 := appendCheck h26 103233 14 rfl (by decide +kernel)
  have h28 : Checked 102401 896 403 := appendCheck h27 103265 14 rfl (by decide +kernel)
  have h29 : Checked 102401 928 420 := appendCheck h28 103297 17 rfl (by decide +kernel)
  have h30 : Checked 102401 960 437 := appendCheck h29 103329 17 rfl (by decide +kernel)
  have h31 : Checked 102401 992 453 := appendCheck h30 103361 16 rfl (by decide +kernel)
  have h32 : Checked 102401 1024 467 := appendCheck h31 103393 14 rfl (by decide +kernel)
  have h33 : Checked 102401 1056 481 := appendCheck h32 103425 14 rfl (by decide +kernel)
  have h34 : Checked 102401 1088 494 := appendCheck h33 103457 13 rfl (by decide +kernel)
  have h35 : Checked 102401 1120 508 := appendCheck h34 103489 14 rfl (by decide +kernel)
  have h36 : Checked 102401 1152 525 := appendCheck h35 103521 17 rfl (by decide +kernel)
  have h37 : Checked 102401 1184 539 := appendCheck h36 103553 14 rfl (by decide +kernel)
  have h38 : Checked 102401 1216 553 := appendCheck h37 103585 14 rfl (by decide +kernel)
  have h39 : Checked 102401 1248 569 := appendCheck h38 103617 16 rfl (by decide +kernel)
  have h40 : Checked 102401 1280 582 := appendCheck h39 103649 13 rfl (by decide +kernel)
  have h41 : Checked 102401 1312 596 := appendCheck h40 103681 14 rfl (by decide +kernel)
  have h42 : Checked 102401 1344 611 := appendCheck h41 103713 15 rfl (by decide +kernel)
  have h43 : Checked 102401 1376 625 := appendCheck h42 103745 14 rfl (by decide +kernel)
  have h44 : Checked 102401 1408 642 := appendCheck h43 103777 17 rfl (by decide +kernel)
  have h45 : Checked 102401 1440 657 := appendCheck h44 103809 15 rfl (by decide +kernel)
  have h46 : Checked 102401 1472 672 := appendCheck h45 103841 15 rfl (by decide +kernel)
  have h47 : Checked 102401 1504 685 := appendCheck h46 103873 13 rfl (by decide +kernel)
  have h48 : Checked 102401 1536 697 := appendCheck h47 103905 12 rfl (by decide +kernel)
  have h49 : Checked 102401 1568 709 := appendCheck h48 103937 12 rfl (by decide +kernel)
  have h50 : Checked 102401 1600 723 := appendCheck h49 103969 14 rfl (by decide +kernel)
  have h51 : Checked 102401 1632 739 := appendCheck h50 104001 16 rfl (by decide +kernel)
  have h52 : Checked 102401 1664 754 := appendCheck h51 104033 15 rfl (by decide +kernel)
  have h53 : Checked 102401 1696 767 := appendCheck h52 104065 13 rfl (by decide +kernel)
  have h54 : Checked 102401 1728 782 := appendCheck h53 104097 15 rfl (by decide +kernel)
  have h55 : Checked 102401 1760 795 := appendCheck h54 104129 13 rfl (by decide +kernel)
  have h56 : Checked 102401 1792 810 := appendCheck h55 104161 15 rfl (by decide +kernel)
  have h57 : Checked 102401 1824 824 := appendCheck h56 104193 14 rfl (by decide +kernel)
  have h58 : Checked 102401 1856 839 := appendCheck h57 104225 15 rfl (by decide +kernel)
  have h59 : Checked 102401 1888 854 := appendCheck h58 104257 15 rfl (by decide +kernel)
  have h60 : Checked 102401 1920 870 := appendCheck h59 104289 16 rfl (by decide +kernel)
  have h61 : Checked 102401 1952 890 := appendCheck h60 104321 20 rfl (by decide +kernel)
  have h62 : Checked 102401 1984 905 := appendCheck h61 104353 15 rfl (by decide +kernel)
  have h63 : Checked 102401 2016 918 := appendCheck h62 104385 13 rfl (by decide +kernel)
  have h64 : Checked 102401 2048 933 := appendCheck h63 104417 15 rfl (by decide +kernel)
  exact h64

theorem sharp (i j d : Nat)
    (h : valueAt i < 4096 ∧ valueAt j < 4096 ∧
      valueAt i = valueAt j + d) :
    H i = H j + d := by
  rw [(valueAt_ok i h.1).2, (valueAt_ok j h.2.1).2]
  exact h.2.2

theorem sharp_1 : H 102719 = H 102720 + 282 := by
  exact sharp 102719 102720 282 (by decide +kernel)

theorem sharp_2 : H 104303 = H 104302 + 243 := by
  exact sharp 104303 104302 243 (by decide +kernel)

theorem result (r : Nat → Nat → State) (e : r = run) :
    let f := fun n : Nat => (r 500 n).2.1 + (r 500 n).2.2
    let A := fun n : Nat =>
      f (n + 1) ≤ f n + 243 ∧ f n ≤ f (n + 1) + 282
    (∀ n : Nat, 102401 ≤ n → n ≤ 104448 →
      (r 500 n).1 = 1 ∧ (r 500 (n + 1)).1 = 1 ∧ A n) ∧
    f 102719 = f 102720 + 282 ∧
    f 104303 = f 104302 + 243 ∧
    ((List.range 2048).filter
      (fun i => f (102401 + i) == f (102401 + i + 1))).length = 933 := by
  subst r
  have hv := checked_sound allBlocks (by decide)
  refine ⟨?_, sharp_1, sharp_2, hv.2⟩
  intro n hn hn'
  have hu : n < 104449 := Nat.lt_succ_of_le hn'
  exact hv.1 n hn hu

end CertProof

theorem Conjectures.Collatz.AdjacentWindows0050Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let H := fun n : Nat => (run 500 n).2.1 + (run 500 n).2.2; let A := fun n : Nat => H (n+1) ≤ H n + 243 ∧ H n ≤ H (n+1) + 282; (∀ n : Nat, 102401 ≤ n → n ≤ 104448 → (run 500 n).1 = 1 ∧ (run 500 (n+1)).1 = 1 ∧ A n) ∧ H 102719 = H 102720 + 282 ∧ H 104303 = H 104302 + 243 ∧ ((List.range 2048).filter (fun i => H (102401+i) == H (102401+i+1))).length = 933) := by
  intro step run
  exact CertProof.result run rfl
