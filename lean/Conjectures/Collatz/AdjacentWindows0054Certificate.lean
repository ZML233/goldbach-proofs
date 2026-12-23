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

theorem allBlocks : Checked 110593 2048 979 := by
  have h0 : Checked 110593 0 0 := emptyCheck 110593
  have h1 : Checked 110593 32 19 := appendCheck h0 110593 19 rfl (by decide +kernel)
  have h2 : Checked 110593 64 35 := appendCheck h1 110625 16 rfl (by decide +kernel)
  have h3 : Checked 110593 96 48 := appendCheck h2 110657 13 rfl (by decide +kernel)
  have h4 : Checked 110593 128 59 := appendCheck h3 110689 11 rfl (by decide +kernel)
  have h5 : Checked 110593 160 72 := appendCheck h4 110721 13 rfl (by decide +kernel)
  have h6 : Checked 110593 192 87 := appendCheck h5 110753 15 rfl (by decide +kernel)
  have h7 : Checked 110593 224 109 := appendCheck h6 110785 22 rfl (by decide +kernel)
  have h8 : Checked 110593 256 122 := appendCheck h7 110817 13 rfl (by decide +kernel)
  have h9 : Checked 110593 288 140 := appendCheck h8 110849 18 rfl (by decide +kernel)
  have h10 : Checked 110593 320 156 := appendCheck h9 110881 16 rfl (by decide +kernel)
  have h11 : Checked 110593 352 171 := appendCheck h10 110913 15 rfl (by decide +kernel)
  have h12 : Checked 110593 384 193 := appendCheck h11 110945 22 rfl (by decide +kernel)
  have h13 : Checked 110593 416 208 := appendCheck h12 110977 15 rfl (by decide +kernel)
  have h14 : Checked 110593 448 223 := appendCheck h13 111009 15 rfl (by decide +kernel)
  have h15 : Checked 110593 480 239 := appendCheck h14 111041 16 rfl (by decide +kernel)
  have h16 : Checked 110593 512 249 := appendCheck h15 111073 10 rfl (by decide +kernel)
  have h17 : Checked 110593 544 261 := appendCheck h16 111105 12 rfl (by decide +kernel)
  have h18 : Checked 110593 576 276 := appendCheck h17 111137 15 rfl (by decide +kernel)
  have h19 : Checked 110593 608 294 := appendCheck h18 111169 18 rfl (by decide +kernel)
  have h20 : Checked 110593 640 308 := appendCheck h19 111201 14 rfl (by decide +kernel)
  have h21 : Checked 110593 672 323 := appendCheck h20 111233 15 rfl (by decide +kernel)
  have h22 : Checked 110593 704 339 := appendCheck h21 111265 16 rfl (by decide +kernel)
  have h23 : Checked 110593 736 356 := appendCheck h22 111297 17 rfl (by decide +kernel)
  have h24 : Checked 110593 768 368 := appendCheck h23 111329 12 rfl (by decide +kernel)
  have h25 : Checked 110593 800 380 := appendCheck h24 111361 12 rfl (by decide +kernel)
  have h26 : Checked 110593 832 399 := appendCheck h25 111393 19 rfl (by decide +kernel)
  have h27 : Checked 110593 864 416 := appendCheck h26 111425 17 rfl (by decide +kernel)
  have h28 : Checked 110593 896 431 := appendCheck h27 111457 15 rfl (by decide +kernel)
  have h29 : Checked 110593 928 449 := appendCheck h28 111489 18 rfl (by decide +kernel)
  have h30 : Checked 110593 960 466 := appendCheck h29 111521 17 rfl (by decide +kernel)
  have h31 : Checked 110593 992 481 := appendCheck h30 111553 15 rfl (by decide +kernel)
  have h32 : Checked 110593 1024 494 := appendCheck h31 111585 13 rfl (by decide +kernel)
  have h33 : Checked 110593 1056 505 := appendCheck h32 111617 11 rfl (by decide +kernel)
  have h34 : Checked 110593 1088 521 := appendCheck h33 111649 16 rfl (by decide +kernel)
  have h35 : Checked 110593 1120 537 := appendCheck h34 111681 16 rfl (by decide +kernel)
  have h36 : Checked 110593 1152 551 := appendCheck h35 111713 14 rfl (by decide +kernel)
  have h37 : Checked 110593 1184 566 := appendCheck h36 111745 15 rfl (by decide +kernel)
  have h38 : Checked 110593 1216 582 := appendCheck h37 111777 16 rfl (by decide +kernel)
  have h39 : Checked 110593 1248 600 := appendCheck h38 111809 18 rfl (by decide +kernel)
  have h40 : Checked 110593 1280 614 := appendCheck h39 111841 14 rfl (by decide +kernel)
  have h41 : Checked 110593 1312 627 := appendCheck h40 111873 13 rfl (by decide +kernel)
  have h42 : Checked 110593 1344 641 := appendCheck h41 111905 14 rfl (by decide +kernel)
  have h43 : Checked 110593 1376 659 := appendCheck h42 111937 18 rfl (by decide +kernel)
  have h44 : Checked 110593 1408 678 := appendCheck h43 111969 19 rfl (by decide +kernel)
  have h45 : Checked 110593 1440 689 := appendCheck h44 112001 11 rfl (by decide +kernel)
  have h46 : Checked 110593 1472 703 := appendCheck h45 112033 14 rfl (by decide +kernel)
  have h47 : Checked 110593 1504 719 := appendCheck h46 112065 16 rfl (by decide +kernel)
  have h48 : Checked 110593 1536 732 := appendCheck h47 112097 13 rfl (by decide +kernel)
  have h49 : Checked 110593 1568 744 := appendCheck h48 112129 12 rfl (by decide +kernel)
  have h50 : Checked 110593 1600 757 := appendCheck h49 112161 13 rfl (by decide +kernel)
  have h51 : Checked 110593 1632 773 := appendCheck h50 112193 16 rfl (by decide +kernel)
  have h52 : Checked 110593 1664 794 := appendCheck h51 112225 21 rfl (by decide +kernel)
  have h53 : Checked 110593 1696 809 := appendCheck h52 112257 15 rfl (by decide +kernel)
  have h54 : Checked 110593 1728 828 := appendCheck h53 112289 19 rfl (by decide +kernel)
  have h55 : Checked 110593 1760 844 := appendCheck h54 112321 16 rfl (by decide +kernel)
  have h56 : Checked 110593 1792 858 := appendCheck h55 112353 14 rfl (by decide +kernel)
  have h57 : Checked 110593 1824 871 := appendCheck h56 112385 13 rfl (by decide +kernel)
  have h58 : Checked 110593 1856 885 := appendCheck h57 112417 14 rfl (by decide +kernel)
  have h59 : Checked 110593 1888 898 := appendCheck h58 112449 13 rfl (by decide +kernel)
  have h60 : Checked 110593 1920 911 := appendCheck h59 112481 13 rfl (by decide +kernel)
  have h61 : Checked 110593 1952 926 := appendCheck h60 112513 15 rfl (by decide +kernel)
  have h62 : Checked 110593 1984 945 := appendCheck h61 112545 19 rfl (by decide +kernel)
  have h63 : Checked 110593 2016 960 := appendCheck h62 112577 15 rfl (by decide +kernel)
  have h64 : Checked 110593 2048 979 := appendCheck h63 112609 19 rfl (by decide +kernel)
  exact h64

theorem sharp (i j d : Nat)
    (h : valueAt i < 4096 ∧ valueAt j < 4096 ∧
      valueAt i = valueAt j + d) :
    H i = H j + d := by
  rw [(valueAt_ok i h.1).2, (valueAt_ok j h.2.1).2]
  exact h.2.2

theorem sharp_1 : H 112187 = H 112188 + 287 := by
  exact sharp 112187 112188 287 (by decide +kernel)

theorem sharp_2 : H 112187 = H 112186 + 287 := by
  exact sharp 112187 112186 287 (by decide +kernel)

theorem result (r : Nat → Nat → State) (e : r = run) :
    let f := fun n : Nat => (r 500 n).2.1 + (r 500 n).2.2
    let A := fun n : Nat =>
      f (n + 1) ≤ f n + 287 ∧ f n ≤ f (n + 1) + 287
    (∀ n : Nat, 110593 ≤ n → n ≤ 112640 →
      (r 500 n).1 = 1 ∧ (r 500 (n + 1)).1 = 1 ∧ A n) ∧
    f 112187 = f 112188 + 287 ∧
    f 112187 = f 112186 + 287 ∧
    ((List.range 2048).filter
      (fun i => f (110593 + i) == f (110593 + i + 1))).length = 979 := by
  subst r
  have hv := checked_sound allBlocks (by decide)
  refine ⟨?_, sharp_1, sharp_2, hv.2⟩
  intro n hn hn'
  have hu : n < 112641 := Nat.lt_succ_of_le hn'
  exact hv.1 n hn hu

end CertProof

theorem Conjectures.Collatz.AdjacentWindows0054Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let H := fun n : Nat => (run 500 n).2.1 + (run 500 n).2.2; let A := fun n : Nat => H (n+1) ≤ H n + 287 ∧ H n ≤ H (n+1) + 287; (∀ n : Nat, 110593 ≤ n → n ≤ 112640 → (run 500 n).1 = 1 ∧ (run 500 (n+1)).1 = 1 ∧ A n) ∧ H 112187 = H 112188 + 287 ∧ H 112187 = H 112186 + 287 ∧ ((List.range 2048).filter (fun i => H (110593+i) == H (110593+i+1))).length = 979) := by
  intro step run
  exact CertProof.result run rfl
