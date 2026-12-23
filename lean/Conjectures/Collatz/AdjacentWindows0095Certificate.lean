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
  (H (n + 1) ≤ H n + 300 ∧ H n ≤ H (n + 1) + 269)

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
  if x < 4096 ∧ y < 4096 ∧ y ≤ x + 300 ∧ x ≤ y + 269 then
    (if x == y then 1 else 0)
  else 4096

noncomputable def pairAt (n : Nat) : Nat :=
  pairCost (valueAt n) (valueAt (n + 1))

theorem pairAt_ok (n : Nat) (h : pairAt n < 4096) :
    Good n ∧ pairAt n = (if H n == H (n + 1) then 1 else 0) := by
  unfold pairAt pairCost at h ⊢
  by_cases hc :
      valueAt n < 4096 ∧ valueAt (n + 1) < 4096 ∧
      valueAt (n + 1) ≤ valueAt n + 300 ∧
      valueAt n ≤ valueAt (n + 1) + 269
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

theorem allBlocks : Checked 194561 2048 944 := by
  have h0 : Checked 194561 0 0 := emptyCheck 194561
  have h1 : Checked 194561 32 14 := appendCheck h0 194561 14 rfl (by decide +kernel)
  have h2 : Checked 194561 64 28 := appendCheck h1 194593 14 rfl (by decide +kernel)
  have h3 : Checked 194561 96 44 := appendCheck h2 194625 16 rfl (by decide +kernel)
  have h4 : Checked 194561 128 57 := appendCheck h3 194657 13 rfl (by decide +kernel)
  have h5 : Checked 194561 160 72 := appendCheck h4 194689 15 rfl (by decide +kernel)
  have h6 : Checked 194561 192 89 := appendCheck h5 194721 17 rfl (by decide +kernel)
  have h7 : Checked 194561 224 103 := appendCheck h6 194753 14 rfl (by decide +kernel)
  have h8 : Checked 194561 256 117 := appendCheck h7 194785 14 rfl (by decide +kernel)
  have h9 : Checked 194561 288 129 := appendCheck h8 194817 12 rfl (by decide +kernel)
  have h10 : Checked 194561 320 144 := appendCheck h9 194849 15 rfl (by decide +kernel)
  have h11 : Checked 194561 352 157 := appendCheck h10 194881 13 rfl (by decide +kernel)
  have h12 : Checked 194561 384 170 := appendCheck h11 194913 13 rfl (by decide +kernel)
  have h13 : Checked 194561 416 184 := appendCheck h12 194945 14 rfl (by decide +kernel)
  have h14 : Checked 194561 448 203 := appendCheck h13 194977 19 rfl (by decide +kernel)
  have h15 : Checked 194561 480 218 := appendCheck h14 195009 15 rfl (by decide +kernel)
  have h16 : Checked 194561 512 232 := appendCheck h15 195041 14 rfl (by decide +kernel)
  have h17 : Checked 194561 544 243 := appendCheck h16 195073 11 rfl (by decide +kernel)
  have h18 : Checked 194561 576 258 := appendCheck h17 195105 15 rfl (by decide +kernel)
  have h19 : Checked 194561 608 279 := appendCheck h18 195137 21 rfl (by decide +kernel)
  have h20 : Checked 194561 640 291 := appendCheck h19 195169 12 rfl (by decide +kernel)
  have h21 : Checked 194561 672 304 := appendCheck h20 195201 13 rfl (by decide +kernel)
  have h22 : Checked 194561 704 318 := appendCheck h21 195233 14 rfl (by decide +kernel)
  have h23 : Checked 194561 736 331 := appendCheck h22 195265 13 rfl (by decide +kernel)
  have h24 : Checked 194561 768 343 := appendCheck h23 195297 12 rfl (by decide +kernel)
  have h25 : Checked 194561 800 358 := appendCheck h24 195329 15 rfl (by decide +kernel)
  have h26 : Checked 194561 832 377 := appendCheck h25 195361 19 rfl (by decide +kernel)
  have h27 : Checked 194561 864 395 := appendCheck h26 195393 18 rfl (by decide +kernel)
  have h28 : Checked 194561 896 413 := appendCheck h27 195425 18 rfl (by decide +kernel)
  have h29 : Checked 194561 928 427 := appendCheck h28 195457 14 rfl (by decide +kernel)
  have h30 : Checked 194561 960 442 := appendCheck h29 195489 15 rfl (by decide +kernel)
  have h31 : Checked 194561 992 458 := appendCheck h30 195521 16 rfl (by decide +kernel)
  have h32 : Checked 194561 1024 477 := appendCheck h31 195553 19 rfl (by decide +kernel)
  have h33 : Checked 194561 1056 488 := appendCheck h32 195585 11 rfl (by decide +kernel)
  have h34 : Checked 194561 1088 502 := appendCheck h33 195617 14 rfl (by decide +kernel)
  have h35 : Checked 194561 1120 516 := appendCheck h34 195649 14 rfl (by decide +kernel)
  have h36 : Checked 194561 1152 530 := appendCheck h35 195681 14 rfl (by decide +kernel)
  have h37 : Checked 194561 1184 546 := appendCheck h36 195713 16 rfl (by decide +kernel)
  have h38 : Checked 194561 1216 558 := appendCheck h37 195745 12 rfl (by decide +kernel)
  have h39 : Checked 194561 1248 572 := appendCheck h38 195777 14 rfl (by decide +kernel)
  have h40 : Checked 194561 1280 587 := appendCheck h39 195809 15 rfl (by decide +kernel)
  have h41 : Checked 194561 1312 604 := appendCheck h40 195841 17 rfl (by decide +kernel)
  have h42 : Checked 194561 1344 617 := appendCheck h41 195873 13 rfl (by decide +kernel)
  have h43 : Checked 194561 1376 629 := appendCheck h42 195905 12 rfl (by decide +kernel)
  have h44 : Checked 194561 1408 647 := appendCheck h43 195937 18 rfl (by decide +kernel)
  have h45 : Checked 194561 1440 658 := appendCheck h44 195969 11 rfl (by decide +kernel)
  have h46 : Checked 194561 1472 677 := appendCheck h45 196001 19 rfl (by decide +kernel)
  have h47 : Checked 194561 1504 693 := appendCheck h46 196033 16 rfl (by decide +kernel)
  have h48 : Checked 194561 1536 710 := appendCheck h47 196065 17 rfl (by decide +kernel)
  have h49 : Checked 194561 1568 721 := appendCheck h48 196097 11 rfl (by decide +kernel)
  have h50 : Checked 194561 1600 735 := appendCheck h49 196129 14 rfl (by decide +kernel)
  have h51 : Checked 194561 1632 756 := appendCheck h50 196161 21 rfl (by decide +kernel)
  have h52 : Checked 194561 1664 771 := appendCheck h51 196193 15 rfl (by decide +kernel)
  have h53 : Checked 194561 1696 785 := appendCheck h52 196225 14 rfl (by decide +kernel)
  have h54 : Checked 194561 1728 798 := appendCheck h53 196257 13 rfl (by decide +kernel)
  have h55 : Checked 194561 1760 812 := appendCheck h54 196289 14 rfl (by decide +kernel)
  have h56 : Checked 194561 1792 825 := appendCheck h55 196321 13 rfl (by decide +kernel)
  have h57 : Checked 194561 1824 836 := appendCheck h56 196353 11 rfl (by decide +kernel)
  have h58 : Checked 194561 1856 855 := appendCheck h57 196385 19 rfl (by decide +kernel)
  have h59 : Checked 194561 1888 873 := appendCheck h58 196417 18 rfl (by decide +kernel)
  have h60 : Checked 194561 1920 888 := appendCheck h59 196449 15 rfl (by decide +kernel)
  have h61 : Checked 194561 1952 903 := appendCheck h60 196481 15 rfl (by decide +kernel)
  have h62 : Checked 194561 1984 916 := appendCheck h61 196513 13 rfl (by decide +kernel)
  have h63 : Checked 194561 2016 927 := appendCheck h62 196545 11 rfl (by decide +kernel)
  have h64 : Checked 194561 2048 944 := appendCheck h63 196577 17 rfl (by decide +kernel)
  exact h64

theorem sharp (i j d : Nat)
    (h : valueAt i < 4096 ∧ valueAt j < 4096 ∧
      valueAt i = valueAt j + d) :
    H i = H j + d := by
  rw [(valueAt_ok i h.1).2, (valueAt_ok j h.2.1).2]
  exact h.2.2

theorem sharp_1 : H 194987 = H 194988 + 269 := by
  exact sharp 194987 194988 269 (by decide +kernel)

theorem sharp_2 : H 194987 = H 194986 + 300 := by
  exact sharp 194987 194986 300 (by decide +kernel)

theorem result (r : Nat → Nat → State) (e : r = run) :
    let f := fun n : Nat => (r 500 n).2.1 + (r 500 n).2.2
    let A := fun n : Nat =>
      f (n + 1) ≤ f n + 300 ∧ f n ≤ f (n + 1) + 269
    (∀ n : Nat, 194561 ≤ n → n ≤ 196608 →
      (r 500 n).1 = 1 ∧ (r 500 (n + 1)).1 = 1 ∧ A n) ∧
    f 194987 = f 194988 + 269 ∧
    f 194987 = f 194986 + 300 ∧
    ((List.range 2048).filter
      (fun i => f (194561 + i) == f (194561 + i + 1))).length = 944 := by
  subst r
  have hv := checked_sound allBlocks (by decide)
  refine ⟨?_, sharp_1, sharp_2, hv.2⟩
  intro n hn hn'
  have hu : n < 196609 := Nat.lt_succ_of_le hn'
  exact hv.1 n hn hu

end CertProof

theorem Conjectures.Collatz.AdjacentWindows0095Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let H := fun n : Nat => (run 500 n).2.1 + (run 500 n).2.2; let A := fun n : Nat => H (n+1) ≤ H n + 300 ∧ H n ≤ H (n+1) + 269; (∀ n : Nat, 194561 ≤ n → n ≤ 196608 → (run 500 n).1 = 1 ∧ (run 500 (n+1)).1 = 1 ∧ A n) ∧ H 194987 = H 194988 + 269 ∧ H 194987 = H 194986 + 300 ∧ ((List.range 2048).filter (fun i => H (194561+i) == H (194561+i+1))).length = 944) := by
  intro step run
  exact CertProof.result run rfl
