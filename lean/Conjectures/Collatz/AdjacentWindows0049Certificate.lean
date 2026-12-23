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
  (H (n + 1) ≤ H n + 225 ∧ H n ≤ H (n + 1) + 243)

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
  if x < 4096 ∧ y < 4096 ∧ y ≤ x + 225 ∧ x ≤ y + 243 then
    (if x == y then 1 else 0)
  else 4096

noncomputable def pairAt (n : Nat) : Nat :=
  pairCost (valueAt n) (valueAt (n + 1))

theorem pairAt_ok (n : Nat) (h : pairAt n < 4096) :
    Good n ∧ pairAt n = (if H n == H (n + 1) then 1 else 0) := by
  unfold pairAt pairCost at h ⊢
  by_cases hc :
      valueAt n < 4096 ∧ valueAt (n + 1) < 4096 ∧
      valueAt (n + 1) ≤ valueAt n + 225 ∧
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

theorem allBlocks : Checked 100353 2048 983 := by
  have h0 : Checked 100353 0 0 := emptyCheck 100353
  have h1 : Checked 100353 32 17 := appendCheck h0 100353 17 rfl (by decide +kernel)
  have h2 : Checked 100353 64 29 := appendCheck h1 100385 12 rfl (by decide +kernel)
  have h3 : Checked 100353 96 40 := appendCheck h2 100417 11 rfl (by decide +kernel)
  have h4 : Checked 100353 128 51 := appendCheck h3 100449 11 rfl (by decide +kernel)
  have h5 : Checked 100353 160 63 := appendCheck h4 100481 12 rfl (by decide +kernel)
  have h6 : Checked 100353 192 75 := appendCheck h5 100513 12 rfl (by decide +kernel)
  have h7 : Checked 100353 224 92 := appendCheck h6 100545 17 rfl (by decide +kernel)
  have h8 : Checked 100353 256 106 := appendCheck h7 100577 14 rfl (by decide +kernel)
  have h9 : Checked 100353 288 116 := appendCheck h8 100609 10 rfl (by decide +kernel)
  have h10 : Checked 100353 320 132 := appendCheck h9 100641 16 rfl (by decide +kernel)
  have h11 : Checked 100353 352 152 := appendCheck h10 100673 20 rfl (by decide +kernel)
  have h12 : Checked 100353 384 167 := appendCheck h11 100705 15 rfl (by decide +kernel)
  have h13 : Checked 100353 416 193 := appendCheck h12 100737 26 rfl (by decide +kernel)
  have h14 : Checked 100353 448 215 := appendCheck h13 100769 22 rfl (by decide +kernel)
  have h15 : Checked 100353 480 232 := appendCheck h14 100801 17 rfl (by decide +kernel)
  have h16 : Checked 100353 512 246 := appendCheck h15 100833 14 rfl (by decide +kernel)
  have h17 : Checked 100353 544 263 := appendCheck h16 100865 17 rfl (by decide +kernel)
  have h18 : Checked 100353 576 281 := appendCheck h17 100897 18 rfl (by decide +kernel)
  have h19 : Checked 100353 608 299 := appendCheck h18 100929 18 rfl (by decide +kernel)
  have h20 : Checked 100353 640 315 := appendCheck h19 100961 16 rfl (by decide +kernel)
  have h21 : Checked 100353 672 329 := appendCheck h20 100993 14 rfl (by decide +kernel)
  have h22 : Checked 100353 704 341 := appendCheck h21 101025 12 rfl (by decide +kernel)
  have h23 : Checked 100353 736 357 := appendCheck h22 101057 16 rfl (by decide +kernel)
  have h24 : Checked 100353 768 370 := appendCheck h23 101089 13 rfl (by decide +kernel)
  have h25 : Checked 100353 800 387 := appendCheck h24 101121 17 rfl (by decide +kernel)
  have h26 : Checked 100353 832 402 := appendCheck h25 101153 15 rfl (by decide +kernel)
  have h27 : Checked 100353 864 418 := appendCheck h26 101185 16 rfl (by decide +kernel)
  have h28 : Checked 100353 896 434 := appendCheck h27 101217 16 rfl (by decide +kernel)
  have h29 : Checked 100353 928 455 := appendCheck h28 101249 21 rfl (by decide +kernel)
  have h30 : Checked 100353 960 470 := appendCheck h29 101281 15 rfl (by decide +kernel)
  have h31 : Checked 100353 992 482 := appendCheck h30 101313 12 rfl (by decide +kernel)
  have h32 : Checked 100353 1024 496 := appendCheck h31 101345 14 rfl (by decide +kernel)
  have h33 : Checked 100353 1056 508 := appendCheck h32 101377 12 rfl (by decide +kernel)
  have h34 : Checked 100353 1088 521 := appendCheck h33 101409 13 rfl (by decide +kernel)
  have h35 : Checked 100353 1120 541 := appendCheck h34 101441 20 rfl (by decide +kernel)
  have h36 : Checked 100353 1152 556 := appendCheck h35 101473 15 rfl (by decide +kernel)
  have h37 : Checked 100353 1184 571 := appendCheck h36 101505 15 rfl (by decide +kernel)
  have h38 : Checked 100353 1216 583 := appendCheck h37 101537 12 rfl (by decide +kernel)
  have h39 : Checked 100353 1248 607 := appendCheck h38 101569 24 rfl (by decide +kernel)
  have h40 : Checked 100353 1280 620 := appendCheck h39 101601 13 rfl (by decide +kernel)
  have h41 : Checked 100353 1312 634 := appendCheck h40 101633 14 rfl (by decide +kernel)
  have h42 : Checked 100353 1344 651 := appendCheck h41 101665 17 rfl (by decide +kernel)
  have h43 : Checked 100353 1376 672 := appendCheck h42 101697 21 rfl (by decide +kernel)
  have h44 : Checked 100353 1408 685 := appendCheck h43 101729 13 rfl (by decide +kernel)
  have h45 : Checked 100353 1440 698 := appendCheck h44 101761 13 rfl (by decide +kernel)
  have h46 : Checked 100353 1472 716 := appendCheck h45 101793 18 rfl (by decide +kernel)
  have h47 : Checked 100353 1504 731 := appendCheck h46 101825 15 rfl (by decide +kernel)
  have h48 : Checked 100353 1536 744 := appendCheck h47 101857 13 rfl (by decide +kernel)
  have h49 : Checked 100353 1568 762 := appendCheck h48 101889 18 rfl (by decide +kernel)
  have h50 : Checked 100353 1600 777 := appendCheck h49 101921 15 rfl (by decide +kernel)
  have h51 : Checked 100353 1632 797 := appendCheck h50 101953 20 rfl (by decide +kernel)
  have h52 : Checked 100353 1664 812 := appendCheck h51 101985 15 rfl (by decide +kernel)
  have h53 : Checked 100353 1696 826 := appendCheck h52 102017 14 rfl (by decide +kernel)
  have h54 : Checked 100353 1728 838 := appendCheck h53 102049 12 rfl (by decide +kernel)
  have h55 : Checked 100353 1760 852 := appendCheck h54 102081 14 rfl (by decide +kernel)
  have h56 : Checked 100353 1792 862 := appendCheck h55 102113 10 rfl (by decide +kernel)
  have h57 : Checked 100353 1824 879 := appendCheck h56 102145 17 rfl (by decide +kernel)
  have h58 : Checked 100353 1856 898 := appendCheck h57 102177 19 rfl (by decide +kernel)
  have h59 : Checked 100353 1888 910 := appendCheck h58 102209 12 rfl (by decide +kernel)
  have h60 : Checked 100353 1920 923 := appendCheck h59 102241 13 rfl (by decide +kernel)
  have h61 : Checked 100353 1952 938 := appendCheck h60 102273 15 rfl (by decide +kernel)
  have h62 : Checked 100353 1984 953 := appendCheck h61 102305 15 rfl (by decide +kernel)
  have h63 : Checked 100353 2016 967 := appendCheck h62 102337 14 rfl (by decide +kernel)
  have h64 : Checked 100353 2048 983 := appendCheck h63 102369 16 rfl (by decide +kernel)
  exact h64

theorem sharp (i j d : Nat)
    (h : valueAt i < 4096 ∧ valueAt j < 4096 ∧
      valueAt i = valueAt j + d) :
    H i = H j + d := by
  rw [(valueAt_ok i h.1).2, (valueAt_ok j h.2.1).2]
  exact h.2.2

theorem sharp_1 : H 101375 = H 101376 + 243 := by
  exact sharp 101375 101376 243 (by decide +kernel)

theorem sharp_2 : H 101537 = H 101536 + 225 := by
  exact sharp 101537 101536 225 (by decide +kernel)

theorem result (r : Nat → Nat → State) (e : r = run) :
    let f := fun n : Nat => (r 500 n).2.1 + (r 500 n).2.2
    let A := fun n : Nat =>
      f (n + 1) ≤ f n + 225 ∧ f n ≤ f (n + 1) + 243
    (∀ n : Nat, 100353 ≤ n → n ≤ 102400 →
      (r 500 n).1 = 1 ∧ (r 500 (n + 1)).1 = 1 ∧ A n) ∧
    f 101375 = f 101376 + 243 ∧
    f 101537 = f 101536 + 225 ∧
    ((List.range 2048).filter
      (fun i => f (100353 + i) == f (100353 + i + 1))).length = 983 := by
  subst r
  have hv := checked_sound allBlocks (by decide)
  refine ⟨?_, sharp_1, sharp_2, hv.2⟩
  intro n hn hn'
  have hu : n < 102401 := Nat.lt_succ_of_le hn'
  exact hv.1 n hn hu

end CertProof

theorem Conjectures.Collatz.AdjacentWindows0049Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let H := fun n : Nat => (run 500 n).2.1 + (run 500 n).2.2; let A := fun n : Nat => H (n+1) ≤ H n + 225 ∧ H n ≤ H (n+1) + 243; (∀ n : Nat, 100353 ≤ n → n ≤ 102400 → (run 500 n).1 = 1 ∧ (run 500 (n+1)).1 = 1 ∧ A n) ∧ H 101375 = H 101376 + 243 ∧ H 101537 = H 101536 + 225 ∧ ((List.range 2048).filter (fun i => H (100353+i) == H (100353+i+1))).length = 983) := by
  intro step run
  exact CertProof.result run rfl
