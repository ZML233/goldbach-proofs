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
  (H (n + 1) ≤ H n + 282 ∧ H n ≤ H (n + 1) + 282)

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
  if x < 4096 ∧ y < 4096 ∧ y ≤ x + 282 ∧ x ≤ y + 282 then
    (if x == y then 1 else 0)
  else 4096

noncomputable def pairAt (n : Nat) : Nat :=
  pairCost (valueAt n) (valueAt (n + 1))

theorem pairAt_ok (n : Nat) (h : pairAt n < 4096) :
    Good n ∧ pairAt n = (if H n == H (n + 1) then 1 else 0) := by
  unfold pairAt pairCost at h ⊢
  by_cases hc :
      valueAt n < 4096 ∧ valueAt (n + 1) < 4096 ∧
      valueAt (n + 1) ≤ valueAt n + 282 ∧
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

theorem allBlocks : Checked 182273 2048 941 := by
  have h0 : Checked 182273 0 0 := emptyCheck 182273
  have h1 : Checked 182273 32 12 := appendCheck h0 182273 12 rfl (by decide +kernel)
  have h2 : Checked 182273 64 25 := appendCheck h1 182305 13 rfl (by decide +kernel)
  have h3 : Checked 182273 96 36 := appendCheck h2 182337 11 rfl (by decide +kernel)
  have h4 : Checked 182273 128 47 := appendCheck h3 182369 11 rfl (by decide +kernel)
  have h5 : Checked 182273 160 60 := appendCheck h4 182401 13 rfl (by decide +kernel)
  have h6 : Checked 182273 192 72 := appendCheck h5 182433 12 rfl (by decide +kernel)
  have h7 : Checked 182273 224 88 := appendCheck h6 182465 16 rfl (by decide +kernel)
  have h8 : Checked 182273 256 105 := appendCheck h7 182497 17 rfl (by decide +kernel)
  have h9 : Checked 182273 288 122 := appendCheck h8 182529 17 rfl (by decide +kernel)
  have h10 : Checked 182273 320 138 := appendCheck h9 182561 16 rfl (by decide +kernel)
  have h11 : Checked 182273 352 152 := appendCheck h10 182593 14 rfl (by decide +kernel)
  have h12 : Checked 182273 384 164 := appendCheck h11 182625 12 rfl (by decide +kernel)
  have h13 : Checked 182273 416 177 := appendCheck h12 182657 13 rfl (by decide +kernel)
  have h14 : Checked 182273 448 189 := appendCheck h13 182689 12 rfl (by decide +kernel)
  have h15 : Checked 182273 480 206 := appendCheck h14 182721 17 rfl (by decide +kernel)
  have h16 : Checked 182273 512 218 := appendCheck h15 182753 12 rfl (by decide +kernel)
  have h17 : Checked 182273 544 229 := appendCheck h16 182785 11 rfl (by decide +kernel)
  have h18 : Checked 182273 576 247 := appendCheck h17 182817 18 rfl (by decide +kernel)
  have h19 : Checked 182273 608 276 := appendCheck h18 182849 29 rfl (by decide +kernel)
  have h20 : Checked 182273 640 298 := appendCheck h19 182881 22 rfl (by decide +kernel)
  have h21 : Checked 182273 672 316 := appendCheck h20 182913 18 rfl (by decide +kernel)
  have h22 : Checked 182273 704 328 := appendCheck h21 182945 12 rfl (by decide +kernel)
  have h23 : Checked 182273 736 343 := appendCheck h22 182977 15 rfl (by decide +kernel)
  have h24 : Checked 182273 768 356 := appendCheck h23 183009 13 rfl (by decide +kernel)
  have h25 : Checked 182273 800 372 := appendCheck h24 183041 16 rfl (by decide +kernel)
  have h26 : Checked 182273 832 388 := appendCheck h25 183073 16 rfl (by decide +kernel)
  have h27 : Checked 182273 864 403 := appendCheck h26 183105 15 rfl (by decide +kernel)
  have h28 : Checked 182273 896 415 := appendCheck h27 183137 12 rfl (by decide +kernel)
  have h29 : Checked 182273 928 428 := appendCheck h28 183169 13 rfl (by decide +kernel)
  have h30 : Checked 182273 960 449 := appendCheck h29 183201 21 rfl (by decide +kernel)
  have h31 : Checked 182273 992 462 := appendCheck h30 183233 13 rfl (by decide +kernel)
  have h32 : Checked 182273 1024 476 := appendCheck h31 183265 14 rfl (by decide +kernel)
  have h33 : Checked 182273 1056 488 := appendCheck h32 183297 12 rfl (by decide +kernel)
  have h34 : Checked 182273 1088 500 := appendCheck h33 183329 12 rfl (by decide +kernel)
  have h35 : Checked 182273 1120 513 := appendCheck h34 183361 13 rfl (by decide +kernel)
  have h36 : Checked 182273 1152 526 := appendCheck h35 183393 13 rfl (by decide +kernel)
  have h37 : Checked 182273 1184 542 := appendCheck h36 183425 16 rfl (by decide +kernel)
  have h38 : Checked 182273 1216 555 := appendCheck h37 183457 13 rfl (by decide +kernel)
  have h39 : Checked 182273 1248 572 := appendCheck h38 183489 17 rfl (by decide +kernel)
  have h40 : Checked 182273 1280 586 := appendCheck h39 183521 14 rfl (by decide +kernel)
  have h41 : Checked 182273 1312 597 := appendCheck h40 183553 11 rfl (by decide +kernel)
  have h42 : Checked 182273 1344 610 := appendCheck h41 183585 13 rfl (by decide +kernel)
  have h43 : Checked 182273 1376 627 := appendCheck h42 183617 17 rfl (by decide +kernel)
  have h44 : Checked 182273 1408 640 := appendCheck h43 183649 13 rfl (by decide +kernel)
  have h45 : Checked 182273 1440 655 := appendCheck h44 183681 15 rfl (by decide +kernel)
  have h46 : Checked 182273 1472 673 := appendCheck h45 183713 18 rfl (by decide +kernel)
  have h47 : Checked 182273 1504 692 := appendCheck h46 183745 19 rfl (by decide +kernel)
  have h48 : Checked 182273 1536 707 := appendCheck h47 183777 15 rfl (by decide +kernel)
  have h49 : Checked 182273 1568 725 := appendCheck h48 183809 18 rfl (by decide +kernel)
  have h50 : Checked 182273 1600 738 := appendCheck h49 183841 13 rfl (by decide +kernel)
  have h51 : Checked 182273 1632 753 := appendCheck h50 183873 15 rfl (by decide +kernel)
  have h52 : Checked 182273 1664 764 := appendCheck h51 183905 11 rfl (by decide +kernel)
  have h53 : Checked 182273 1696 777 := appendCheck h52 183937 13 rfl (by decide +kernel)
  have h54 : Checked 182273 1728 791 := appendCheck h53 183969 14 rfl (by decide +kernel)
  have h55 : Checked 182273 1760 805 := appendCheck h54 184001 14 rfl (by decide +kernel)
  have h56 : Checked 182273 1792 816 := appendCheck h55 184033 11 rfl (by decide +kernel)
  have h57 : Checked 182273 1824 834 := appendCheck h56 184065 18 rfl (by decide +kernel)
  have h58 : Checked 182273 1856 853 := appendCheck h57 184097 19 rfl (by decide +kernel)
  have h59 : Checked 182273 1888 873 := appendCheck h58 184129 20 rfl (by decide +kernel)
  have h60 : Checked 182273 1920 886 := appendCheck h59 184161 13 rfl (by decide +kernel)
  have h61 : Checked 182273 1952 902 := appendCheck h60 184193 16 rfl (by decide +kernel)
  have h62 : Checked 182273 1984 915 := appendCheck h61 184225 13 rfl (by decide +kernel)
  have h63 : Checked 182273 2016 929 := appendCheck h62 184257 14 rfl (by decide +kernel)
  have h64 : Checked 182273 2048 941 := appendCheck h63 184289 12 rfl (by decide +kernel)
  exact h64

theorem sharp (i j d : Nat)
    (h : valueAt i < 4096 ∧ valueAt j < 4096 ∧
      valueAt i = valueAt j + d) :
    H i = H j + d := by
  rw [(valueAt_ok i h.1).2, (valueAt_ok j h.2.1).2]
  exact h.2.2

theorem sharp_1 : H 182431 = H 182432 + 282 := by
  exact sharp 182431 182432 282 (by decide +kernel)

theorem sharp_2 : H 182609 = H 182608 + 282 := by
  exact sharp 182609 182608 282 (by decide +kernel)

theorem result (r : Nat → Nat → State) (e : r = run) :
    let f := fun n : Nat => (r 500 n).2.1 + (r 500 n).2.2
    let A := fun n : Nat =>
      f (n + 1) ≤ f n + 282 ∧ f n ≤ f (n + 1) + 282
    (∀ n : Nat, 182273 ≤ n → n ≤ 184320 →
      (r 500 n).1 = 1 ∧ (r 500 (n + 1)).1 = 1 ∧ A n) ∧
    f 182431 = f 182432 + 282 ∧
    f 182609 = f 182608 + 282 ∧
    ((List.range 2048).filter
      (fun i => f (182273 + i) == f (182273 + i + 1))).length = 941 := by
  subst r
  have hv := checked_sound allBlocks (by decide)
  refine ⟨?_, sharp_1, sharp_2, hv.2⟩
  intro n hn hn'
  have hu : n < 184321 := Nat.lt_succ_of_le hn'
  exact hv.1 n hn hu

end CertProof

theorem Conjectures.Collatz.AdjacentWindows0089Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let H := fun n : Nat => (run 500 n).2.1 + (run 500 n).2.2; let A := fun n : Nat => H (n+1) ≤ H n + 282 ∧ H n ≤ H (n+1) + 282; (∀ n : Nat, 182273 ≤ n → n ≤ 184320 → (run 500 n).1 = 1 ∧ (run 500 (n+1)).1 = 1 ∧ A n) ∧ H 182431 = H 182432 + 282 ∧ H 182609 = H 182608 + 282 ∧ ((List.range 2048).filter (fun i => H (182273+i) == H (182273+i+1))).length = 941) := by
  intro step run
  exact CertProof.result run rfl
