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
  (H (n + 1) ≤ H n + 256 ∧ H n ≤ H (n + 1) + 256)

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
  if x < 4096 ∧ y < 4096 ∧ y ≤ x + 256 ∧ x ≤ y + 256 then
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
      valueAt n ≤ valueAt (n + 1) + 256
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

theorem allBlocks : Checked 178177 2048 1010 := by
  have h0 : Checked 178177 0 0 := emptyCheck 178177
  have h1 : Checked 178177 32 12 := appendCheck h0 178177 12 rfl (by decide +kernel)
  have h2 : Checked 178177 64 26 := appendCheck h1 178209 14 rfl (by decide +kernel)
  have h3 : Checked 178177 96 37 := appendCheck h2 178241 11 rfl (by decide +kernel)
  have h4 : Checked 178177 128 52 := appendCheck h3 178273 15 rfl (by decide +kernel)
  have h5 : Checked 178177 160 71 := appendCheck h4 178305 19 rfl (by decide +kernel)
  have h6 : Checked 178177 192 82 := appendCheck h5 178337 11 rfl (by decide +kernel)
  have h7 : Checked 178177 224 100 := appendCheck h6 178369 18 rfl (by decide +kernel)
  have h8 : Checked 178177 256 115 := appendCheck h7 178401 15 rfl (by decide +kernel)
  have h9 : Checked 178177 288 127 := appendCheck h8 178433 12 rfl (by decide +kernel)
  have h10 : Checked 178177 320 142 := appendCheck h9 178465 15 rfl (by decide +kernel)
  have h11 : Checked 178177 352 155 := appendCheck h10 178497 13 rfl (by decide +kernel)
  have h12 : Checked 178177 384 171 := appendCheck h11 178529 16 rfl (by decide +kernel)
  have h13 : Checked 178177 416 185 := appendCheck h12 178561 14 rfl (by decide +kernel)
  have h14 : Checked 178177 448 204 := appendCheck h13 178593 19 rfl (by decide +kernel)
  have h15 : Checked 178177 480 221 := appendCheck h14 178625 17 rfl (by decide +kernel)
  have h16 : Checked 178177 512 235 := appendCheck h15 178657 14 rfl (by decide +kernel)
  have h17 : Checked 178177 544 245 := appendCheck h16 178689 10 rfl (by decide +kernel)
  have h18 : Checked 178177 576 263 := appendCheck h17 178721 18 rfl (by decide +kernel)
  have h19 : Checked 178177 608 281 := appendCheck h18 178753 18 rfl (by decide +kernel)
  have h20 : Checked 178177 640 296 := appendCheck h19 178785 15 rfl (by decide +kernel)
  have h21 : Checked 178177 672 311 := appendCheck h20 178817 15 rfl (by decide +kernel)
  have h22 : Checked 178177 704 329 := appendCheck h21 178849 18 rfl (by decide +kernel)
  have h23 : Checked 178177 736 341 := appendCheck h22 178881 12 rfl (by decide +kernel)
  have h24 : Checked 178177 768 354 := appendCheck h23 178913 13 rfl (by decide +kernel)
  have h25 : Checked 178177 800 367 := appendCheck h24 178945 13 rfl (by decide +kernel)
  have h26 : Checked 178177 832 383 := appendCheck h25 178977 16 rfl (by decide +kernel)
  have h27 : Checked 178177 864 408 := appendCheck h26 179009 25 rfl (by decide +kernel)
  have h28 : Checked 178177 896 425 := appendCheck h27 179041 17 rfl (by decide +kernel)
  have h29 : Checked 178177 928 451 := appendCheck h28 179073 26 rfl (by decide +kernel)
  have h30 : Checked 178177 960 475 := appendCheck h29 179105 24 rfl (by decide +kernel)
  have h31 : Checked 178177 992 493 := appendCheck h30 179137 18 rfl (by decide +kernel)
  have h32 : Checked 178177 1024 510 := appendCheck h31 179169 17 rfl (by decide +kernel)
  have h33 : Checked 178177 1056 524 := appendCheck h32 179201 14 rfl (by decide +kernel)
  have h34 : Checked 178177 1088 545 := appendCheck h33 179233 21 rfl (by decide +kernel)
  have h35 : Checked 178177 1120 562 := appendCheck h34 179265 17 rfl (by decide +kernel)
  have h36 : Checked 178177 1152 576 := appendCheck h35 179297 14 rfl (by decide +kernel)
  have h37 : Checked 178177 1184 591 := appendCheck h36 179329 15 rfl (by decide +kernel)
  have h38 : Checked 178177 1216 604 := appendCheck h37 179361 13 rfl (by decide +kernel)
  have h39 : Checked 178177 1248 622 := appendCheck h38 179393 18 rfl (by decide +kernel)
  have h40 : Checked 178177 1280 638 := appendCheck h39 179425 16 rfl (by decide +kernel)
  have h41 : Checked 178177 1312 655 := appendCheck h40 179457 17 rfl (by decide +kernel)
  have h42 : Checked 178177 1344 672 := appendCheck h41 179489 17 rfl (by decide +kernel)
  have h43 : Checked 178177 1376 687 := appendCheck h42 179521 15 rfl (by decide +kernel)
  have h44 : Checked 178177 1408 704 := appendCheck h43 179553 17 rfl (by decide +kernel)
  have h45 : Checked 178177 1440 717 := appendCheck h44 179585 13 rfl (by decide +kernel)
  have h46 : Checked 178177 1472 734 := appendCheck h45 179617 17 rfl (by decide +kernel)
  have h47 : Checked 178177 1504 750 := appendCheck h46 179649 16 rfl (by decide +kernel)
  have h48 : Checked 178177 1536 767 := appendCheck h47 179681 17 rfl (by decide +kernel)
  have h49 : Checked 178177 1568 777 := appendCheck h48 179713 10 rfl (by decide +kernel)
  have h50 : Checked 178177 1600 794 := appendCheck h49 179745 17 rfl (by decide +kernel)
  have h51 : Checked 178177 1632 817 := appendCheck h50 179777 23 rfl (by decide +kernel)
  have h52 : Checked 178177 1664 833 := appendCheck h51 179809 16 rfl (by decide +kernel)
  have h53 : Checked 178177 1696 849 := appendCheck h52 179841 16 rfl (by decide +kernel)
  have h54 : Checked 178177 1728 864 := appendCheck h53 179873 15 rfl (by decide +kernel)
  have h55 : Checked 178177 1760 881 := appendCheck h54 179905 17 rfl (by decide +kernel)
  have h56 : Checked 178177 1792 897 := appendCheck h55 179937 16 rfl (by decide +kernel)
  have h57 : Checked 178177 1824 911 := appendCheck h56 179969 14 rfl (by decide +kernel)
  have h58 : Checked 178177 1856 927 := appendCheck h57 180001 16 rfl (by decide +kernel)
  have h59 : Checked 178177 1888 941 := appendCheck h58 180033 14 rfl (by decide +kernel)
  have h60 : Checked 178177 1920 959 := appendCheck h59 180065 18 rfl (by decide +kernel)
  have h61 : Checked 178177 1952 971 := appendCheck h60 180097 12 rfl (by decide +kernel)
  have h62 : Checked 178177 1984 984 := appendCheck h61 180129 13 rfl (by decide +kernel)
  have h63 : Checked 178177 2016 996 := appendCheck h62 180161 12 rfl (by decide +kernel)
  have h64 : Checked 178177 2048 1010 := appendCheck h63 180193 14 rfl (by decide +kernel)
  exact h64

theorem sharp (i j d : Nat)
    (h : valueAt i < 4096 ∧ valueAt j < 4096 ∧
      valueAt i = valueAt j + d) :
    H i = H j + d := by
  rw [(valueAt_ok i h.1).2, (valueAt_ok j h.2.1).2]
  exact h.2.2

theorem sharp_1 : H 178527 = H 178528 + 256 := by
  exact sharp 178527 178528 256 (by decide +kernel)

theorem sharp_2 : H 178526 = H 178525 + 256 := by
  exact sharp 178526 178525 256 (by decide +kernel)

theorem result (r : Nat → Nat → State) (e : r = run) :
    let f := fun n : Nat => (r 500 n).2.1 + (r 500 n).2.2
    let A := fun n : Nat =>
      f (n + 1) ≤ f n + 256 ∧ f n ≤ f (n + 1) + 256
    (∀ n : Nat, 178177 ≤ n → n ≤ 180224 →
      (r 500 n).1 = 1 ∧ (r 500 (n + 1)).1 = 1 ∧ A n) ∧
    f 178527 = f 178528 + 256 ∧
    f 178526 = f 178525 + 256 ∧
    ((List.range 2048).filter
      (fun i => f (178177 + i) == f (178177 + i + 1))).length = 1010 := by
  subst r
  have hv := checked_sound allBlocks (by decide)
  refine ⟨?_, sharp_1, sharp_2, hv.2⟩
  intro n hn hn'
  have hu : n < 180225 := Nat.lt_succ_of_le hn'
  exact hv.1 n hn hu

end CertProof

theorem Conjectures.Collatz.AdjacentWindows0087Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let H := fun n : Nat => (run 500 n).2.1 + (run 500 n).2.2; let A := fun n : Nat => H (n+1) ≤ H n + 256 ∧ H n ≤ H (n+1) + 256; (∀ n : Nat, 178177 ≤ n → n ≤ 180224 → (run 500 n).1 = 1 ∧ (run 500 (n+1)).1 = 1 ∧ A n) ∧ H 178527 = H 178528 + 256 ∧ H 178526 = H 178525 + 256 ∧ ((List.range 2048).filter (fun i => H (178177+i) == H (178177+i+1))).length = 1010) := by
  intro step run
  exact CertProof.result run rfl
