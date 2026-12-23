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
  (H (n + 1) ≤ H n + 243 ∧ H n ≤ H (n + 1) + 243)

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
  if x < 4096 ∧ y < 4096 ∧ y ≤ x + 243 ∧ x ≤ y + 243 then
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

theorem allBlocks : Checked 221185 2048 983 := by
  have h0 : Checked 221185 0 0 := emptyCheck 221185
  have h1 : Checked 221185 32 25 := appendCheck h0 221185 25 rfl (by decide +kernel)
  have h2 : Checked 221185 64 41 := appendCheck h1 221217 16 rfl (by decide +kernel)
  have h3 : Checked 221185 96 52 := appendCheck h2 221249 11 rfl (by decide +kernel)
  have h4 : Checked 221185 128 68 := appendCheck h3 221281 16 rfl (by decide +kernel)
  have h5 : Checked 221185 160 82 := appendCheck h4 221313 14 rfl (by decide +kernel)
  have h6 : Checked 221185 192 98 := appendCheck h5 221345 16 rfl (by decide +kernel)
  have h7 : Checked 221185 224 110 := appendCheck h6 221377 12 rfl (by decide +kernel)
  have h8 : Checked 221185 256 121 := appendCheck h7 221409 11 rfl (by decide +kernel)
  have h9 : Checked 221185 288 136 := appendCheck h8 221441 15 rfl (by decide +kernel)
  have h10 : Checked 221185 320 151 := appendCheck h9 221473 15 rfl (by decide +kernel)
  have h11 : Checked 221185 352 163 := appendCheck h10 221505 12 rfl (by decide +kernel)
  have h12 : Checked 221185 384 176 := appendCheck h11 221537 13 rfl (by decide +kernel)
  have h13 : Checked 221185 416 196 := appendCheck h12 221569 20 rfl (by decide +kernel)
  have h14 : Checked 221185 448 217 := appendCheck h13 221601 21 rfl (by decide +kernel)
  have h15 : Checked 221185 480 233 := appendCheck h14 221633 16 rfl (by decide +kernel)
  have h16 : Checked 221185 512 245 := appendCheck h15 221665 12 rfl (by decide +kernel)
  have h17 : Checked 221185 544 262 := appendCheck h16 221697 17 rfl (by decide +kernel)
  have h18 : Checked 221185 576 278 := appendCheck h17 221729 16 rfl (by decide +kernel)
  have h19 : Checked 221185 608 296 := appendCheck h18 221761 18 rfl (by decide +kernel)
  have h20 : Checked 221185 640 312 := appendCheck h19 221793 16 rfl (by decide +kernel)
  have h21 : Checked 221185 672 325 := appendCheck h20 221825 13 rfl (by decide +kernel)
  have h22 : Checked 221185 704 344 := appendCheck h21 221857 19 rfl (by decide +kernel)
  have h23 : Checked 221185 736 367 := appendCheck h22 221889 23 rfl (by decide +kernel)
  have h24 : Checked 221185 768 382 := appendCheck h23 221921 15 rfl (by decide +kernel)
  have h25 : Checked 221185 800 397 := appendCheck h24 221953 15 rfl (by decide +kernel)
  have h26 : Checked 221185 832 413 := appendCheck h25 221985 16 rfl (by decide +kernel)
  have h27 : Checked 221185 864 430 := appendCheck h26 222017 17 rfl (by decide +kernel)
  have h28 : Checked 221185 896 446 := appendCheck h27 222049 16 rfl (by decide +kernel)
  have h29 : Checked 221185 928 461 := appendCheck h28 222081 15 rfl (by decide +kernel)
  have h30 : Checked 221185 960 479 := appendCheck h29 222113 18 rfl (by decide +kernel)
  have h31 : Checked 221185 992 494 := appendCheck h30 222145 15 rfl (by decide +kernel)
  have h32 : Checked 221185 1024 505 := appendCheck h31 222177 11 rfl (by decide +kernel)
  have h33 : Checked 221185 1056 516 := appendCheck h32 222209 11 rfl (by decide +kernel)
  have h34 : Checked 221185 1088 535 := appendCheck h33 222241 19 rfl (by decide +kernel)
  have h35 : Checked 221185 1120 551 := appendCheck h34 222273 16 rfl (by decide +kernel)
  have h36 : Checked 221185 1152 566 := appendCheck h35 222305 15 rfl (by decide +kernel)
  have h37 : Checked 221185 1184 584 := appendCheck h36 222337 18 rfl (by decide +kernel)
  have h38 : Checked 221185 1216 597 := appendCheck h37 222369 13 rfl (by decide +kernel)
  have h39 : Checked 221185 1248 612 := appendCheck h38 222401 15 rfl (by decide +kernel)
  have h40 : Checked 221185 1280 625 := appendCheck h39 222433 13 rfl (by decide +kernel)
  have h41 : Checked 221185 1312 638 := appendCheck h40 222465 13 rfl (by decide +kernel)
  have h42 : Checked 221185 1344 653 := appendCheck h41 222497 15 rfl (by decide +kernel)
  have h43 : Checked 221185 1376 666 := appendCheck h42 222529 13 rfl (by decide +kernel)
  have h44 : Checked 221185 1408 682 := appendCheck h43 222561 16 rfl (by decide +kernel)
  have h45 : Checked 221185 1440 701 := appendCheck h44 222593 19 rfl (by decide +kernel)
  have h46 : Checked 221185 1472 714 := appendCheck h45 222625 13 rfl (by decide +kernel)
  have h47 : Checked 221185 1504 729 := appendCheck h46 222657 15 rfl (by decide +kernel)
  have h48 : Checked 221185 1536 746 := appendCheck h47 222689 17 rfl (by decide +kernel)
  have h49 : Checked 221185 1568 759 := appendCheck h48 222721 13 rfl (by decide +kernel)
  have h50 : Checked 221185 1600 771 := appendCheck h49 222753 12 rfl (by decide +kernel)
  have h51 : Checked 221185 1632 787 := appendCheck h50 222785 16 rfl (by decide +kernel)
  have h52 : Checked 221185 1664 807 := appendCheck h51 222817 20 rfl (by decide +kernel)
  have h53 : Checked 221185 1696 825 := appendCheck h52 222849 18 rfl (by decide +kernel)
  have h54 : Checked 221185 1728 838 := appendCheck h53 222881 13 rfl (by decide +kernel)
  have h55 : Checked 221185 1760 852 := appendCheck h54 222913 14 rfl (by decide +kernel)
  have h56 : Checked 221185 1792 865 := appendCheck h55 222945 13 rfl (by decide +kernel)
  have h57 : Checked 221185 1824 878 := appendCheck h56 222977 13 rfl (by decide +kernel)
  have h58 : Checked 221185 1856 893 := appendCheck h57 223009 15 rfl (by decide +kernel)
  have h59 : Checked 221185 1888 906 := appendCheck h58 223041 13 rfl (by decide +kernel)
  have h60 : Checked 221185 1920 922 := appendCheck h59 223073 16 rfl (by decide +kernel)
  have h61 : Checked 221185 1952 940 := appendCheck h60 223105 18 rfl (by decide +kernel)
  have h62 : Checked 221185 1984 954 := appendCheck h61 223137 14 rfl (by decide +kernel)
  have h63 : Checked 221185 2016 970 := appendCheck h62 223169 16 rfl (by decide +kernel)
  have h64 : Checked 221185 2048 983 := appendCheck h63 223201 13 rfl (by decide +kernel)
  exact h64

theorem sharp (i j d : Nat)
    (h : valueAt i < 4096 ∧ valueAt j < 4096 ∧
      valueAt i = valueAt j + d) :
    H i = H j + d := by
  rw [(valueAt_ok i h.1).2, (valueAt_ok j h.2.1).2]
  exact h.2.2

theorem sharp_1 : H 221263 = H 221264 + 243 := by
  exact sharp 221263 221264 243 (by decide +kernel)

theorem sharp_2 : H 221353 = H 221352 + 243 := by
  exact sharp 221353 221352 243 (by decide +kernel)

theorem result (r : Nat → Nat → State) (e : r = run) :
    let f := fun n : Nat => (r 500 n).2.1 + (r 500 n).2.2
    let A := fun n : Nat =>
      f (n + 1) ≤ f n + 243 ∧ f n ≤ f (n + 1) + 243
    (∀ n : Nat, 221185 ≤ n → n ≤ 223232 →
      (r 500 n).1 = 1 ∧ (r 500 (n + 1)).1 = 1 ∧ A n) ∧
    f 221263 = f 221264 + 243 ∧
    f 221353 = f 221352 + 243 ∧
    ((List.range 2048).filter
      (fun i => f (221185 + i) == f (221185 + i + 1))).length = 983 := by
  subst r
  have hv := checked_sound allBlocks (by decide)
  refine ⟨?_, sharp_1, sharp_2, hv.2⟩
  intro n hn hn'
  have hu : n < 223233 := Nat.lt_succ_of_le hn'
  exact hv.1 n hn hu

end CertProof

theorem Conjectures.Collatz.AdjacentWindows0108Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let H := fun n : Nat => (run 500 n).2.1 + (run 500 n).2.2; let A := fun n : Nat => H (n+1) ≤ H n + 243 ∧ H n ≤ H (n+1) + 243; (∀ n : Nat, 221185 ≤ n → n ≤ 223232 → (run 500 n).1 = 1 ∧ (run 500 (n+1)).1 = 1 ∧ A n) ∧ H 221263 = H 221264 + 243 ∧ H 221353 = H 221352 + 243 ∧ ((List.range 2048).filter (fun i => H (221185+i) == H (221185+i+1))).length = 983) := by
  intro step run
  exact CertProof.result run rfl
