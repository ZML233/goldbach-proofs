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
  (H (n + 1) ≤ H n + 287 ∧ H n ≤ H (n + 1) + 287)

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
  if x < 4096 ∧ y < 4096 ∧ y ≤ x + 287 ∧ x ≤ y + 287 then
    (if x == y then 1 else 0)
  else 4096

noncomputable def pairAt (n : Nat) : Nat :=
  pairCost (valueAt n) (valueAt (n + 1))

theorem pairAt_ok (n : Nat) (h : pairAt n < 4096) :
    Good n ∧ pairAt n = (if H n == H (n + 1) then 1 else 0) := by
  unfold pairAt pairCost at h ⊢
  by_cases hc :
      valueAt n < 4096 ∧ valueAt (n + 1) < 4096 ∧
      valueAt (n + 1) ≤ valueAt n + 287 ∧
      valueAt n ≤ valueAt (n + 1) + 287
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

theorem allBlocks : Checked 141313 2048 961 := by
  have h0 : Checked 141313 0 0 := emptyCheck 141313
  have h1 : Checked 141313 32 13 := appendCheck h0 141313 13 rfl (by decide +kernel)
  have h2 : Checked 141313 64 30 := appendCheck h1 141345 17 rfl (by decide +kernel)
  have h3 : Checked 141313 96 47 := appendCheck h2 141377 17 rfl (by decide +kernel)
  have h4 : Checked 141313 128 62 := appendCheck h3 141409 15 rfl (by decide +kernel)
  have h5 : Checked 141313 160 83 := appendCheck h4 141441 21 rfl (by decide +kernel)
  have h6 : Checked 141313 192 102 := appendCheck h5 141473 19 rfl (by decide +kernel)
  have h7 : Checked 141313 224 121 := appendCheck h6 141505 19 rfl (by decide +kernel)
  have h8 : Checked 141313 256 134 := appendCheck h7 141537 13 rfl (by decide +kernel)
  have h9 : Checked 141313 288 145 := appendCheck h8 141569 11 rfl (by decide +kernel)
  have h10 : Checked 141313 320 163 := appendCheck h9 141601 18 rfl (by decide +kernel)
  have h11 : Checked 141313 352 180 := appendCheck h10 141633 17 rfl (by decide +kernel)
  have h12 : Checked 141313 384 195 := appendCheck h11 141665 15 rfl (by decide +kernel)
  have h13 : Checked 141313 416 216 := appendCheck h12 141697 21 rfl (by decide +kernel)
  have h14 : Checked 141313 448 234 := appendCheck h13 141729 18 rfl (by decide +kernel)
  have h15 : Checked 141313 480 252 := appendCheck h14 141761 18 rfl (by decide +kernel)
  have h16 : Checked 141313 512 268 := appendCheck h15 141793 16 rfl (by decide +kernel)
  have h17 : Checked 141313 544 279 := appendCheck h16 141825 11 rfl (by decide +kernel)
  have h18 : Checked 141313 576 294 := appendCheck h17 141857 15 rfl (by decide +kernel)
  have h19 : Checked 141313 608 310 := appendCheck h18 141889 16 rfl (by decide +kernel)
  have h20 : Checked 141313 640 324 := appendCheck h19 141921 14 rfl (by decide +kernel)
  have h21 : Checked 141313 672 340 := appendCheck h20 141953 16 rfl (by decide +kernel)
  have h22 : Checked 141313 704 353 := appendCheck h21 141985 13 rfl (by decide +kernel)
  have h23 : Checked 141313 736 368 := appendCheck h22 142017 15 rfl (by decide +kernel)
  have h24 : Checked 141313 768 383 := appendCheck h23 142049 15 rfl (by decide +kernel)
  have h25 : Checked 141313 800 394 := appendCheck h24 142081 11 rfl (by decide +kernel)
  have h26 : Checked 141313 832 409 := appendCheck h25 142113 15 rfl (by decide +kernel)
  have h27 : Checked 141313 864 425 := appendCheck h26 142145 16 rfl (by decide +kernel)
  have h28 : Checked 141313 896 440 := appendCheck h27 142177 15 rfl (by decide +kernel)
  have h29 : Checked 141313 928 452 := appendCheck h28 142209 12 rfl (by decide +kernel)
  have h30 : Checked 141313 960 466 := appendCheck h29 142241 14 rfl (by decide +kernel)
  have h31 : Checked 141313 992 477 := appendCheck h30 142273 11 rfl (by decide +kernel)
  have h32 : Checked 141313 1024 488 := appendCheck h31 142305 11 rfl (by decide +kernel)
  have h33 : Checked 141313 1056 502 := appendCheck h32 142337 14 rfl (by decide +kernel)
  have h34 : Checked 141313 1088 515 := appendCheck h33 142369 13 rfl (by decide +kernel)
  have h35 : Checked 141313 1120 530 := appendCheck h34 142401 15 rfl (by decide +kernel)
  have h36 : Checked 141313 1152 545 := appendCheck h35 142433 15 rfl (by decide +kernel)
  have h37 : Checked 141313 1184 559 := appendCheck h36 142465 14 rfl (by decide +kernel)
  have h38 : Checked 141313 1216 573 := appendCheck h37 142497 14 rfl (by decide +kernel)
  have h39 : Checked 141313 1248 595 := appendCheck h38 142529 22 rfl (by decide +kernel)
  have h40 : Checked 141313 1280 609 := appendCheck h39 142561 14 rfl (by decide +kernel)
  have h41 : Checked 141313 1312 623 := appendCheck h40 142593 14 rfl (by decide +kernel)
  have h42 : Checked 141313 1344 637 := appendCheck h41 142625 14 rfl (by decide +kernel)
  have h43 : Checked 141313 1376 653 := appendCheck h42 142657 16 rfl (by decide +kernel)
  have h44 : Checked 141313 1408 669 := appendCheck h43 142689 16 rfl (by decide +kernel)
  have h45 : Checked 141313 1440 680 := appendCheck h44 142721 11 rfl (by decide +kernel)
  have h46 : Checked 141313 1472 699 := appendCheck h45 142753 19 rfl (by decide +kernel)
  have h47 : Checked 141313 1504 716 := appendCheck h46 142785 17 rfl (by decide +kernel)
  have h48 : Checked 141313 1536 729 := appendCheck h47 142817 13 rfl (by decide +kernel)
  have h49 : Checked 141313 1568 741 := appendCheck h48 142849 12 rfl (by decide +kernel)
  have h50 : Checked 141313 1600 755 := appendCheck h49 142881 14 rfl (by decide +kernel)
  have h51 : Checked 141313 1632 770 := appendCheck h50 142913 15 rfl (by decide +kernel)
  have h52 : Checked 141313 1664 786 := appendCheck h51 142945 16 rfl (by decide +kernel)
  have h53 : Checked 141313 1696 799 := appendCheck h52 142977 13 rfl (by decide +kernel)
  have h54 : Checked 141313 1728 818 := appendCheck h53 143009 19 rfl (by decide +kernel)
  have h55 : Checked 141313 1760 832 := appendCheck h54 143041 14 rfl (by decide +kernel)
  have h56 : Checked 141313 1792 843 := appendCheck h55 143073 11 rfl (by decide +kernel)
  have h57 : Checked 141313 1824 855 := appendCheck h56 143105 12 rfl (by decide +kernel)
  have h58 : Checked 141313 1856 871 := appendCheck h57 143137 16 rfl (by decide +kernel)
  have h59 : Checked 141313 1888 886 := appendCheck h58 143169 15 rfl (by decide +kernel)
  have h60 : Checked 141313 1920 905 := appendCheck h59 143201 19 rfl (by decide +kernel)
  have h61 : Checked 141313 1952 921 := appendCheck h60 143233 16 rfl (by decide +kernel)
  have h62 : Checked 141313 1984 934 := appendCheck h61 143265 13 rfl (by decide +kernel)
  have h63 : Checked 141313 2016 949 := appendCheck h62 143297 15 rfl (by decide +kernel)
  have h64 : Checked 141313 2048 961 := appendCheck h63 143329 12 rfl (by decide +kernel)
  exact h64

theorem sharp (i j d : Nat)
    (h : valueAt i < 4096 ∧ valueAt j < 4096 ∧
      valueAt i = valueAt j + d) :
    H i = H j + d := by
  rw [(valueAt_ok i h.1).2, (valueAt_ok j h.2.1).2]
  exact h.2.2

theorem sharp_1 : H 141993 = H 141994 + 287 := by
  exact sharp 141993 141994 287 (by decide +kernel)

theorem sharp_2 : H 141993 = H 141992 + 287 := by
  exact sharp 141993 141992 287 (by decide +kernel)

theorem result (r : Nat → Nat → State) (e : r = run) :
    let f := fun n : Nat => (r 500 n).2.1 + (r 500 n).2.2
    let A := fun n : Nat =>
      f (n + 1) ≤ f n + 287 ∧ f n ≤ f (n + 1) + 287
    (∀ n : Nat, 141313 ≤ n → n ≤ 143360 →
      (r 500 n).1 = 1 ∧ (r 500 (n + 1)).1 = 1 ∧ A n) ∧
    f 141993 = f 141994 + 287 ∧
    f 141993 = f 141992 + 287 ∧
    ((List.range 2048).filter
      (fun i => f (141313 + i) == f (141313 + i + 1))).length = 961 := by
  subst r
  have hv := checked_sound allBlocks (by decide)
  refine ⟨?_, sharp_1, sharp_2, hv.2⟩
  intro n hn hn'
  have hu : n < 143361 := Nat.lt_succ_of_le hn'
  exact hv.1 n hn hu

end CertProof

theorem Conjectures.Collatz.AdjacentWindows0069Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let H := fun n : Nat => (run 500 n).2.1 + (run 500 n).2.2; let A := fun n : Nat => H (n+1) ≤ H n + 287 ∧ H n ≤ H (n+1) + 287; (∀ n : Nat, 141313 ≤ n → n ≤ 143360 → (run 500 n).1 = 1 ∧ (run 500 (n+1)).1 = 1 ∧ A n) ∧ H 141993 = H 141994 + 287 ∧ H 141993 = H 141992 + 287 ∧ ((List.range 2048).filter (fun i => H (141313+i) == H (141313+i+1))).length = 961) := by
  intro step run
  exact CertProof.result run rfl
