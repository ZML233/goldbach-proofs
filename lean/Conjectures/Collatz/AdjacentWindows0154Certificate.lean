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
  (H (n + 1) ≤ H n + 256 ∧ H n ≤ H (n + 1) + 269)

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
  if x < 1024 ∧ y < 1024 ∧ y ≤ x + 256 ∧ x ≤ y + 269 then
    (if x == y then 1 else 0)
  else 1024

noncomputable def pairAt (n : Nat) : Nat :=
  pairCost (valueAt n) (valueAt (n + 1))

theorem pairAt_ok (n : Nat) (h : pairAt n < 1024) :
    Good n ∧ pairAt n = (if H n == H (n + 1) then 1 else 0) := by
  unfold pairAt pairCost at h ⊢
  by_cases hc :
      valueAt n < 1024 ∧ valueAt (n + 1) < 1024 ∧
      valueAt (n + 1) ≤ valueAt n + 256 ∧
      valueAt n ≤ valueAt (n + 1) + 269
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

theorem allBlocks : Checked 315393 2048 965 := by
  have h0 : Checked 315393 0 0 := emptyCheck 315393
  have h1 : Checked 315393 32 13 := appendCheck h0 315393 13 rfl (by decide +kernel)
  have h2 : Checked 315393 64 24 := appendCheck h1 315425 11 rfl (by decide +kernel)
  have h3 : Checked 315393 96 37 := appendCheck h2 315457 13 rfl (by decide +kernel)
  have h4 : Checked 315393 128 48 := appendCheck h3 315489 11 rfl (by decide +kernel)
  have h5 : Checked 315393 160 64 := appendCheck h4 315521 16 rfl (by decide +kernel)
  have h6 : Checked 315393 192 82 := appendCheck h5 315553 18 rfl (by decide +kernel)
  have h7 : Checked 315393 224 102 := appendCheck h6 315585 20 rfl (by decide +kernel)
  have h8 : Checked 315393 256 114 := appendCheck h7 315617 12 rfl (by decide +kernel)
  have h9 : Checked 315393 288 126 := appendCheck h8 315649 12 rfl (by decide +kernel)
  have h10 : Checked 315393 320 145 := appendCheck h9 315681 19 rfl (by decide +kernel)
  have h11 : Checked 315393 352 156 := appendCheck h10 315713 11 rfl (by decide +kernel)
  have h12 : Checked 315393 384 171 := appendCheck h11 315745 15 rfl (by decide +kernel)
  have h13 : Checked 315393 416 190 := appendCheck h12 315777 19 rfl (by decide +kernel)
  have h14 : Checked 315393 448 207 := appendCheck h13 315809 17 rfl (by decide +kernel)
  have h15 : Checked 315393 480 223 := appendCheck h14 315841 16 rfl (by decide +kernel)
  have h16 : Checked 315393 512 233 := appendCheck h15 315873 10 rfl (by decide +kernel)
  have h17 : Checked 315393 544 244 := appendCheck h16 315905 11 rfl (by decide +kernel)
  have h18 : Checked 315393 576 258 := appendCheck h17 315937 14 rfl (by decide +kernel)
  have h19 : Checked 315393 608 273 := appendCheck h18 315969 15 rfl (by decide +kernel)
  have h20 : Checked 315393 640 293 := appendCheck h19 316001 20 rfl (by decide +kernel)
  have h21 : Checked 315393 672 310 := appendCheck h20 316033 17 rfl (by decide +kernel)
  have h22 : Checked 315393 704 323 := appendCheck h21 316065 13 rfl (by decide +kernel)
  have h23 : Checked 315393 736 336 := appendCheck h22 316097 13 rfl (by decide +kernel)
  have h24 : Checked 315393 768 349 := appendCheck h23 316129 13 rfl (by decide +kernel)
  have h25 : Checked 315393 800 364 := appendCheck h24 316161 15 rfl (by decide +kernel)
  have h26 : Checked 315393 832 382 := appendCheck h25 316193 18 rfl (by decide +kernel)
  have h27 : Checked 315393 864 403 := appendCheck h26 316225 21 rfl (by decide +kernel)
  have h28 : Checked 315393 896 422 := appendCheck h27 316257 19 rfl (by decide +kernel)
  have h29 : Checked 315393 928 440 := appendCheck h28 316289 18 rfl (by decide +kernel)
  have h30 : Checked 315393 960 454 := appendCheck h29 316321 14 rfl (by decide +kernel)
  have h31 : Checked 315393 992 469 := appendCheck h30 316353 15 rfl (by decide +kernel)
  have h32 : Checked 315393 1024 484 := appendCheck h31 316385 15 rfl (by decide +kernel)
  have h33 : Checked 315393 1056 495 := appendCheck h32 316417 11 rfl (by decide +kernel)
  have h34 : Checked 315393 1088 515 := appendCheck h33 316449 20 rfl (by decide +kernel)
  have h35 : Checked 315393 1120 535 := appendCheck h34 316481 20 rfl (by decide +kernel)
  have h36 : Checked 315393 1152 552 := appendCheck h35 316513 17 rfl (by decide +kernel)
  have h37 : Checked 315393 1184 569 := appendCheck h36 316545 17 rfl (by decide +kernel)
  have h38 : Checked 315393 1216 583 := appendCheck h37 316577 14 rfl (by decide +kernel)
  have h39 : Checked 315393 1248 596 := appendCheck h38 316609 13 rfl (by decide +kernel)
  have h40 : Checked 315393 1280 611 := appendCheck h39 316641 15 rfl (by decide +kernel)
  have h41 : Checked 315393 1312 625 := appendCheck h40 316673 14 rfl (by decide +kernel)
  have h42 : Checked 315393 1344 638 := appendCheck h41 316705 13 rfl (by decide +kernel)
  have h43 : Checked 315393 1376 657 := appendCheck h42 316737 19 rfl (by decide +kernel)
  have h44 : Checked 315393 1408 671 := appendCheck h43 316769 14 rfl (by decide +kernel)
  have h45 : Checked 315393 1440 682 := appendCheck h44 316801 11 rfl (by decide +kernel)
  have h46 : Checked 315393 1472 695 := appendCheck h45 316833 13 rfl (by decide +kernel)
  have h47 : Checked 315393 1504 707 := appendCheck h46 316865 12 rfl (by decide +kernel)
  have h48 : Checked 315393 1536 720 := appendCheck h47 316897 13 rfl (by decide +kernel)
  have h49 : Checked 315393 1568 735 := appendCheck h48 316929 15 rfl (by decide +kernel)
  have h50 : Checked 315393 1600 748 := appendCheck h49 316961 13 rfl (by decide +kernel)
  have h51 : Checked 315393 1632 766 := appendCheck h50 316993 18 rfl (by decide +kernel)
  have h52 : Checked 315393 1664 777 := appendCheck h51 317025 11 rfl (by decide +kernel)
  have h53 : Checked 315393 1696 793 := appendCheck h52 317057 16 rfl (by decide +kernel)
  have h54 : Checked 315393 1728 810 := appendCheck h53 317089 17 rfl (by decide +kernel)
  have h55 : Checked 315393 1760 827 := appendCheck h54 317121 17 rfl (by decide +kernel)
  have h56 : Checked 315393 1792 841 := appendCheck h55 317153 14 rfl (by decide +kernel)
  have h57 : Checked 315393 1824 856 := appendCheck h56 317185 15 rfl (by decide +kernel)
  have h58 : Checked 315393 1856 869 := appendCheck h57 317217 13 rfl (by decide +kernel)
  have h59 : Checked 315393 1888 885 := appendCheck h58 317249 16 rfl (by decide +kernel)
  have h60 : Checked 315393 1920 899 := appendCheck h59 317281 14 rfl (by decide +kernel)
  have h61 : Checked 315393 1952 918 := appendCheck h60 317313 19 rfl (by decide +kernel)
  have h62 : Checked 315393 1984 932 := appendCheck h61 317345 14 rfl (by decide +kernel)
  have h63 : Checked 315393 2016 948 := appendCheck h62 317377 16 rfl (by decide +kernel)
  have h64 : Checked 315393 2048 965 := appendCheck h63 317409 17 rfl (by decide +kernel)
  exact h64

theorem sharp (i j d : Nat)
    (h : valueAt i < 1024 ∧ valueAt j < 1024 ∧
      valueAt i = valueAt j + d) :
    H i = H j + d := by
  rw [(valueAt_ok i h.1).2, (valueAt_ok j h.2.1).2]
  exact h.2.2

theorem sharp_1 : H 316577 = H 316578 + 269 := by
  exact sharp 316577 316578 269 (by decide +kernel)

theorem sharp_2 : H 317378 = H 317377 + 256 := by
  exact sharp 317378 317377 256 (by decide +kernel)

theorem result (r : Nat → Nat → State) (e : r = run) :
    let f := fun n : Nat => (r 500 n).2.1 + (r 500 n).2.2
    let A := fun n : Nat =>
      f (n + 1) ≤ f n + 256 ∧ f n ≤ f (n + 1) + 269
    (∀ n : Nat, 315393 ≤ n → n ≤ 317440 →
      (r 500 n).1 = 1 ∧ (r 500 (n + 1)).1 = 1 ∧ A n) ∧
    f 316577 = f 316578 + 269 ∧
    f 317378 = f 317377 + 256 ∧
    ((List.range 2048).filter
      (fun i => f (315393 + i) == f (315393 + i + 1))).length = 965 := by
  subst r
  have hv := checked_sound allBlocks (by decide)
  refine ⟨?_, sharp_1, sharp_2, hv.2⟩
  intro n hn hn'
  have hu : n < 317441 := Nat.lt_succ_of_le hn'
  exact hv.1 n hn hu

end CertProof

theorem Conjectures.Collatz.AdjacentWindows0154Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let H := fun n : Nat => (run 500 n).2.1 + (run 500 n).2.2; let A := fun n : Nat => H (n+1) ≤ H n + 256 ∧ H n ≤ H (n+1) + 269; (∀ n : Nat, 315393 ≤ n → n ≤ 317440 → (run 500 n).1 = 1 ∧ (run 500 (n+1)).1 = 1 ∧ A n) ∧ H 316577 = H 316578 + 269 ∧ H 317378 = H 317377 + 256 ∧ ((List.range 2048).filter (fun i => H (315393+i) == H (315393+i+1))).length = 965) := by
  intro step run
  exact CertProof.result run rfl
