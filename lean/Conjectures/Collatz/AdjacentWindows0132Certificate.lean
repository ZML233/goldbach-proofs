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
  (H (n + 1) ≤ H n + 300 ∧ H n ≤ H (n + 1) + 305)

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
  if x < 1024 ∧ y < 1024 ∧ y ≤ x + 300 ∧ x ≤ y + 305 then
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
      valueAt n ≤ valueAt (n + 1) + 305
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

theorem allBlocks : Checked 270337 2048 1016 := by
  have h0 : Checked 270337 0 0 := emptyCheck 270337
  have h1 : Checked 270337 32 13 := appendCheck h0 270337 13 rfl (by decide +kernel)
  have h2 : Checked 270337 64 24 := appendCheck h1 270369 11 rfl (by decide +kernel)
  have h3 : Checked 270337 96 35 := appendCheck h2 270401 11 rfl (by decide +kernel)
  have h4 : Checked 270337 128 52 := appendCheck h3 270433 17 rfl (by decide +kernel)
  have h5 : Checked 270337 160 67 := appendCheck h4 270465 15 rfl (by decide +kernel)
  have h6 : Checked 270337 192 80 := appendCheck h5 270497 13 rfl (by decide +kernel)
  have h7 : Checked 270337 224 94 := appendCheck h6 270529 14 rfl (by decide +kernel)
  have h8 : Checked 270337 256 112 := appendCheck h7 270561 18 rfl (by decide +kernel)
  have h9 : Checked 270337 288 130 := appendCheck h8 270593 18 rfl (by decide +kernel)
  have h10 : Checked 270337 320 148 := appendCheck h9 270625 18 rfl (by decide +kernel)
  have h11 : Checked 270337 352 163 := appendCheck h10 270657 15 rfl (by decide +kernel)
  have h12 : Checked 270337 384 177 := appendCheck h11 270689 14 rfl (by decide +kernel)
  have h13 : Checked 270337 416 192 := appendCheck h12 270721 15 rfl (by decide +kernel)
  have h14 : Checked 270337 448 211 := appendCheck h13 270753 19 rfl (by decide +kernel)
  have h15 : Checked 270337 480 228 := appendCheck h14 270785 17 rfl (by decide +kernel)
  have h16 : Checked 270337 512 238 := appendCheck h15 270817 10 rfl (by decide +kernel)
  have h17 : Checked 270337 544 258 := appendCheck h16 270849 20 rfl (by decide +kernel)
  have h18 : Checked 270337 576 273 := appendCheck h17 270881 15 rfl (by decide +kernel)
  have h19 : Checked 270337 608 295 := appendCheck h18 270913 22 rfl (by decide +kernel)
  have h20 : Checked 270337 640 311 := appendCheck h19 270945 16 rfl (by decide +kernel)
  have h21 : Checked 270337 672 328 := appendCheck h20 270977 17 rfl (by decide +kernel)
  have h22 : Checked 270337 704 347 := appendCheck h21 271009 19 rfl (by decide +kernel)
  have h23 : Checked 270337 736 362 := appendCheck h22 271041 15 rfl (by decide +kernel)
  have h24 : Checked 270337 768 375 := appendCheck h23 271073 13 rfl (by decide +kernel)
  have h25 : Checked 270337 800 389 := appendCheck h24 271105 14 rfl (by decide +kernel)
  have h26 : Checked 270337 832 404 := appendCheck h25 271137 15 rfl (by decide +kernel)
  have h27 : Checked 270337 864 423 := appendCheck h26 271169 19 rfl (by decide +kernel)
  have h28 : Checked 270337 896 439 := appendCheck h27 271201 16 rfl (by decide +kernel)
  have h29 : Checked 270337 928 461 := appendCheck h28 271233 22 rfl (by decide +kernel)
  have h30 : Checked 270337 960 480 := appendCheck h29 271265 19 rfl (by decide +kernel)
  have h31 : Checked 270337 992 495 := appendCheck h30 271297 15 rfl (by decide +kernel)
  have h32 : Checked 270337 1024 511 := appendCheck h31 271329 16 rfl (by decide +kernel)
  have h33 : Checked 270337 1056 527 := appendCheck h32 271361 16 rfl (by decide +kernel)
  have h34 : Checked 270337 1088 547 := appendCheck h33 271393 20 rfl (by decide +kernel)
  have h35 : Checked 270337 1120 563 := appendCheck h34 271425 16 rfl (by decide +kernel)
  have h36 : Checked 270337 1152 576 := appendCheck h35 271457 13 rfl (by decide +kernel)
  have h37 : Checked 270337 1184 592 := appendCheck h36 271489 16 rfl (by decide +kernel)
  have h38 : Checked 270337 1216 608 := appendCheck h37 271521 16 rfl (by decide +kernel)
  have h39 : Checked 270337 1248 620 := appendCheck h38 271553 12 rfl (by decide +kernel)
  have h40 : Checked 270337 1280 632 := appendCheck h39 271585 12 rfl (by decide +kernel)
  have h41 : Checked 270337 1312 648 := appendCheck h40 271617 16 rfl (by decide +kernel)
  have h42 : Checked 270337 1344 660 := appendCheck h41 271649 12 rfl (by decide +kernel)
  have h43 : Checked 270337 1376 673 := appendCheck h42 271681 13 rfl (by decide +kernel)
  have h44 : Checked 270337 1408 689 := appendCheck h43 271713 16 rfl (by decide +kernel)
  have h45 : Checked 270337 1440 707 := appendCheck h44 271745 18 rfl (by decide +kernel)
  have h46 : Checked 270337 1472 725 := appendCheck h45 271777 18 rfl (by decide +kernel)
  have h47 : Checked 270337 1504 745 := appendCheck h46 271809 20 rfl (by decide +kernel)
  have h48 : Checked 270337 1536 762 := appendCheck h47 271841 17 rfl (by decide +kernel)
  have h49 : Checked 270337 1568 784 := appendCheck h48 271873 22 rfl (by decide +kernel)
  have h50 : Checked 270337 1600 798 := appendCheck h49 271905 14 rfl (by decide +kernel)
  have h51 : Checked 270337 1632 816 := appendCheck h50 271937 18 rfl (by decide +kernel)
  have h52 : Checked 270337 1664 833 := appendCheck h51 271969 17 rfl (by decide +kernel)
  have h53 : Checked 270337 1696 852 := appendCheck h52 272001 19 rfl (by decide +kernel)
  have h54 : Checked 270337 1728 869 := appendCheck h53 272033 17 rfl (by decide +kernel)
  have h55 : Checked 270337 1760 886 := appendCheck h54 272065 17 rfl (by decide +kernel)
  have h56 : Checked 270337 1792 898 := appendCheck h55 272097 12 rfl (by decide +kernel)
  have h57 : Checked 270337 1824 911 := appendCheck h56 272129 13 rfl (by decide +kernel)
  have h58 : Checked 270337 1856 927 := appendCheck h57 272161 16 rfl (by decide +kernel)
  have h59 : Checked 270337 1888 941 := appendCheck h58 272193 14 rfl (by decide +kernel)
  have h60 : Checked 270337 1920 957 := appendCheck h59 272225 16 rfl (by decide +kernel)
  have h61 : Checked 270337 1952 975 := appendCheck h60 272257 18 rfl (by decide +kernel)
  have h62 : Checked 270337 1984 991 := appendCheck h61 272289 16 rfl (by decide +kernel)
  have h63 : Checked 270337 2016 1005 := appendCheck h62 272321 14 rfl (by decide +kernel)
  have h64 : Checked 270337 2048 1016 := appendCheck h63 272353 11 rfl (by decide +kernel)
  exact h64

theorem sharp (i j d : Nat)
    (h : valueAt i < 1024 ∧ valueAt j < 1024 ∧
      valueAt i = valueAt j + d) :
    H i = H j + d := by
  rw [(valueAt_ok i h.1).2, (valueAt_ok j h.2.1).2]
  exact h.2.2

theorem sharp_1 : H 270847 = H 270848 + 305 := by
  exact sharp 270847 270848 305 (by decide +kernel)

theorem sharp_2 : H 270695 = H 270694 + 300 := by
  exact sharp 270695 270694 300 (by decide +kernel)

theorem result (r : Nat → Nat → State) (e : r = run) :
    let f := fun n : Nat => (r 500 n).2.1 + (r 500 n).2.2
    let A := fun n : Nat =>
      f (n + 1) ≤ f n + 300 ∧ f n ≤ f (n + 1) + 305
    (∀ n : Nat, 270337 ≤ n → n ≤ 272384 →
      (r 500 n).1 = 1 ∧ (r 500 (n + 1)).1 = 1 ∧ A n) ∧
    f 270847 = f 270848 + 305 ∧
    f 270695 = f 270694 + 300 ∧
    ((List.range 2048).filter
      (fun i => f (270337 + i) == f (270337 + i + 1))).length = 1016 := by
  subst r
  have hv := checked_sound allBlocks (by decide)
  refine ⟨?_, sharp_1, sharp_2, hv.2⟩
  intro n hn hn'
  have hu : n < 272385 := Nat.lt_succ_of_le hn'
  exact hv.1 n hn hu

end CertProof

theorem Conjectures.Collatz.AdjacentWindows0132Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let H := fun n : Nat => (run 500 n).2.1 + (run 500 n).2.2; let A := fun n : Nat => H (n+1) ≤ H n + 300 ∧ H n ≤ H (n+1) + 305; (∀ n : Nat, 270337 ≤ n → n ≤ 272384 → (run 500 n).1 = 1 ∧ (run 500 (n+1)).1 = 1 ∧ A n) ∧ H 270847 = H 270848 + 305 ∧ H 270695 = H 270694 + 300 ∧ ((List.range 2048).filter (fun i => H (270337+i) == H (270337+i+1))).length = 1016) := by
  intro step run
  exact CertProof.result run rfl
