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

theorem allBlocks : Checked 241665 2048 945 := by
  have h0 : Checked 241665 0 0 := emptyCheck 241665
  have h1 : Checked 241665 32 20 := appendCheck h0 241665 20 rfl (by decide +kernel)
  have h2 : Checked 241665 64 35 := appendCheck h1 241697 15 rfl (by decide +kernel)
  have h3 : Checked 241665 96 47 := appendCheck h2 241729 12 rfl (by decide +kernel)
  have h4 : Checked 241665 128 62 := appendCheck h3 241761 15 rfl (by decide +kernel)
  have h5 : Checked 241665 160 75 := appendCheck h4 241793 13 rfl (by decide +kernel)
  have h6 : Checked 241665 192 86 := appendCheck h5 241825 11 rfl (by decide +kernel)
  have h7 : Checked 241665 224 104 := appendCheck h6 241857 18 rfl (by decide +kernel)
  have h8 : Checked 241665 256 117 := appendCheck h7 241889 13 rfl (by decide +kernel)
  have h9 : Checked 241665 288 131 := appendCheck h8 241921 14 rfl (by decide +kernel)
  have h10 : Checked 241665 320 145 := appendCheck h9 241953 14 rfl (by decide +kernel)
  have h11 : Checked 241665 352 159 := appendCheck h10 241985 14 rfl (by decide +kernel)
  have h12 : Checked 241665 384 173 := appendCheck h11 242017 14 rfl (by decide +kernel)
  have h13 : Checked 241665 416 188 := appendCheck h12 242049 15 rfl (by decide +kernel)
  have h14 : Checked 241665 448 202 := appendCheck h13 242081 14 rfl (by decide +kernel)
  have h15 : Checked 241665 480 222 := appendCheck h14 242113 20 rfl (by decide +kernel)
  have h16 : Checked 241665 512 235 := appendCheck h15 242145 13 rfl (by decide +kernel)
  have h17 : Checked 241665 544 247 := appendCheck h16 242177 12 rfl (by decide +kernel)
  have h18 : Checked 241665 576 261 := appendCheck h17 242209 14 rfl (by decide +kernel)
  have h19 : Checked 241665 608 280 := appendCheck h18 242241 19 rfl (by decide +kernel)
  have h20 : Checked 241665 640 295 := appendCheck h19 242273 15 rfl (by decide +kernel)
  have h21 : Checked 241665 672 311 := appendCheck h20 242305 16 rfl (by decide +kernel)
  have h22 : Checked 241665 704 325 := appendCheck h21 242337 14 rfl (by decide +kernel)
  have h23 : Checked 241665 736 340 := appendCheck h22 242369 15 rfl (by decide +kernel)
  have h24 : Checked 241665 768 353 := appendCheck h23 242401 13 rfl (by decide +kernel)
  have h25 : Checked 241665 800 366 := appendCheck h24 242433 13 rfl (by decide +kernel)
  have h26 : Checked 241665 832 382 := appendCheck h25 242465 16 rfl (by decide +kernel)
  have h27 : Checked 241665 864 396 := appendCheck h26 242497 14 rfl (by decide +kernel)
  have h28 : Checked 241665 896 417 := appendCheck h27 242529 21 rfl (by decide +kernel)
  have h29 : Checked 241665 928 435 := appendCheck h28 242561 18 rfl (by decide +kernel)
  have h30 : Checked 241665 960 451 := appendCheck h29 242593 16 rfl (by decide +kernel)
  have h31 : Checked 241665 992 470 := appendCheck h30 242625 19 rfl (by decide +kernel)
  have h32 : Checked 241665 1024 488 := appendCheck h31 242657 18 rfl (by decide +kernel)
  have h33 : Checked 241665 1056 502 := appendCheck h32 242689 14 rfl (by decide +kernel)
  have h34 : Checked 241665 1088 516 := appendCheck h33 242721 14 rfl (by decide +kernel)
  have h35 : Checked 241665 1120 528 := appendCheck h34 242753 12 rfl (by decide +kernel)
  have h36 : Checked 241665 1152 540 := appendCheck h35 242785 12 rfl (by decide +kernel)
  have h37 : Checked 241665 1184 554 := appendCheck h36 242817 14 rfl (by decide +kernel)
  have h38 : Checked 241665 1216 566 := appendCheck h37 242849 12 rfl (by decide +kernel)
  have h39 : Checked 241665 1248 579 := appendCheck h38 242881 13 rfl (by decide +kernel)
  have h40 : Checked 241665 1280 591 := appendCheck h39 242913 12 rfl (by decide +kernel)
  have h41 : Checked 241665 1312 607 := appendCheck h40 242945 16 rfl (by decide +kernel)
  have h42 : Checked 241665 1344 621 := appendCheck h41 242977 14 rfl (by decide +kernel)
  have h43 : Checked 241665 1376 639 := appendCheck h42 243009 18 rfl (by decide +kernel)
  have h44 : Checked 241665 1408 652 := appendCheck h43 243041 13 rfl (by decide +kernel)
  have h45 : Checked 241665 1440 665 := appendCheck h44 243073 13 rfl (by decide +kernel)
  have h46 : Checked 241665 1472 681 := appendCheck h45 243105 16 rfl (by decide +kernel)
  have h47 : Checked 241665 1504 695 := appendCheck h46 243137 14 rfl (by decide +kernel)
  have h48 : Checked 241665 1536 706 := appendCheck h47 243169 11 rfl (by decide +kernel)
  have h49 : Checked 241665 1568 718 := appendCheck h48 243201 12 rfl (by decide +kernel)
  have h50 : Checked 241665 1600 732 := appendCheck h49 243233 14 rfl (by decide +kernel)
  have h51 : Checked 241665 1632 746 := appendCheck h50 243265 14 rfl (by decide +kernel)
  have h52 : Checked 241665 1664 761 := appendCheck h51 243297 15 rfl (by decide +kernel)
  have h53 : Checked 241665 1696 782 := appendCheck h52 243329 21 rfl (by decide +kernel)
  have h54 : Checked 241665 1728 798 := appendCheck h53 243361 16 rfl (by decide +kernel)
  have h55 : Checked 241665 1760 821 := appendCheck h54 243393 23 rfl (by decide +kernel)
  have h56 : Checked 241665 1792 836 := appendCheck h55 243425 15 rfl (by decide +kernel)
  have h57 : Checked 241665 1824 847 := appendCheck h56 243457 11 rfl (by decide +kernel)
  have h58 : Checked 241665 1856 860 := appendCheck h57 243489 13 rfl (by decide +kernel)
  have h59 : Checked 241665 1888 873 := appendCheck h58 243521 13 rfl (by decide +kernel)
  have h60 : Checked 241665 1920 885 := appendCheck h59 243553 12 rfl (by decide +kernel)
  have h61 : Checked 241665 1952 899 := appendCheck h60 243585 14 rfl (by decide +kernel)
  have h62 : Checked 241665 1984 917 := appendCheck h61 243617 18 rfl (by decide +kernel)
  have h63 : Checked 241665 2016 933 := appendCheck h62 243649 16 rfl (by decide +kernel)
  have h64 : Checked 241665 2048 945 := appendCheck h63 243681 12 rfl (by decide +kernel)
  exact h64

theorem sharp (i j d : Nat)
    (h : valueAt i < 4096 ∧ valueAt j < 4096 ∧
      valueAt i = valueAt j + d) :
    H i = H j + d := by
  rw [(valueAt_ok i h.1).2, (valueAt_ok j h.2.1).2]
  exact h.2.2

theorem sharp_1 : H 243241 = H 243242 + 282 := by
  exact sharp 243241 243242 282 (by decide +kernel)

theorem sharp_2 : H 243241 = H 243240 + 282 := by
  exact sharp 243241 243240 282 (by decide +kernel)

theorem result (r : Nat → Nat → State) (e : r = run) :
    let f := fun n : Nat => (r 500 n).2.1 + (r 500 n).2.2
    let A := fun n : Nat =>
      f (n + 1) ≤ f n + 282 ∧ f n ≤ f (n + 1) + 282
    (∀ n : Nat, 241665 ≤ n → n ≤ 243712 →
      (r 500 n).1 = 1 ∧ (r 500 (n + 1)).1 = 1 ∧ A n) ∧
    f 243241 = f 243242 + 282 ∧
    f 243241 = f 243240 + 282 ∧
    ((List.range 2048).filter
      (fun i => f (241665 + i) == f (241665 + i + 1))).length = 945 := by
  subst r
  have hv := checked_sound allBlocks (by decide)
  refine ⟨?_, sharp_1, sharp_2, hv.2⟩
  intro n hn hn'
  have hu : n < 243713 := Nat.lt_succ_of_le hn'
  exact hv.1 n hn hu

end CertProof

theorem Conjectures.Collatz.AdjacentWindows0118Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let H := fun n : Nat => (run 500 n).2.1 + (run 500 n).2.2; let A := fun n : Nat => H (n+1) ≤ H n + 282 ∧ H n ≤ H (n+1) + 282; (∀ n : Nat, 241665 ≤ n → n ≤ 243712 → (run 500 n).1 = 1 ∧ (run 500 (n+1)).1 = 1 ∧ A n) ∧ H 243241 = H 243242 + 282 ∧ H 243241 = H 243240 + 282 ∧ ((List.range 2048).filter (fun i => H (241665+i) == H (241665+i+1))).length = 945) := by
  intro step run
  exact CertProof.result run rfl
