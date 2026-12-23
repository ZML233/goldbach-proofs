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
  (H (n + 1) ≤ H n + 243 ∧ H n ≤ H (n + 1) + 274)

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
  if x < 4096 ∧ y < 4096 ∧ y ≤ x + 243 ∧ x ≤ y + 274 then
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
      valueAt n ≤ valueAt (n + 1) + 274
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

theorem allBlocks : Checked 153601 2048 949 := by
  have h0 : Checked 153601 0 0 := emptyCheck 153601
  have h1 : Checked 153601 32 16 := appendCheck h0 153601 16 rfl (by decide +kernel)
  have h2 : Checked 153601 64 31 := appendCheck h1 153633 15 rfl (by decide +kernel)
  have h3 : Checked 153601 96 46 := appendCheck h2 153665 15 rfl (by decide +kernel)
  have h4 : Checked 153601 128 58 := appendCheck h3 153697 12 rfl (by decide +kernel)
  have h5 : Checked 153601 160 74 := appendCheck h4 153729 16 rfl (by decide +kernel)
  have h6 : Checked 153601 192 90 := appendCheck h5 153761 16 rfl (by decide +kernel)
  have h7 : Checked 153601 224 102 := appendCheck h6 153793 12 rfl (by decide +kernel)
  have h8 : Checked 153601 256 114 := appendCheck h7 153825 12 rfl (by decide +kernel)
  have h9 : Checked 153601 288 125 := appendCheck h8 153857 11 rfl (by decide +kernel)
  have h10 : Checked 153601 320 141 := appendCheck h9 153889 16 rfl (by decide +kernel)
  have h11 : Checked 153601 352 157 := appendCheck h10 153921 16 rfl (by decide +kernel)
  have h12 : Checked 153601 384 173 := appendCheck h11 153953 16 rfl (by decide +kernel)
  have h13 : Checked 153601 416 194 := appendCheck h12 153985 21 rfl (by decide +kernel)
  have h14 : Checked 153601 448 214 := appendCheck h13 154017 20 rfl (by decide +kernel)
  have h15 : Checked 153601 480 228 := appendCheck h14 154049 14 rfl (by decide +kernel)
  have h16 : Checked 153601 512 240 := appendCheck h15 154081 12 rfl (by decide +kernel)
  have h17 : Checked 153601 544 256 := appendCheck h16 154113 16 rfl (by decide +kernel)
  have h18 : Checked 153601 576 268 := appendCheck h17 154145 12 rfl (by decide +kernel)
  have h19 : Checked 153601 608 283 := appendCheck h18 154177 15 rfl (by decide +kernel)
  have h20 : Checked 153601 640 297 := appendCheck h19 154209 14 rfl (by decide +kernel)
  have h21 : Checked 153601 672 311 := appendCheck h20 154241 14 rfl (by decide +kernel)
  have h22 : Checked 153601 704 330 := appendCheck h21 154273 19 rfl (by decide +kernel)
  have h23 : Checked 153601 736 351 := appendCheck h22 154305 21 rfl (by decide +kernel)
  have h24 : Checked 153601 768 363 := appendCheck h23 154337 12 rfl (by decide +kernel)
  have h25 : Checked 153601 800 375 := appendCheck h24 154369 12 rfl (by decide +kernel)
  have h26 : Checked 153601 832 395 := appendCheck h25 154401 20 rfl (by decide +kernel)
  have h27 : Checked 153601 864 411 := appendCheck h26 154433 16 rfl (by decide +kernel)
  have h28 : Checked 153601 896 426 := appendCheck h27 154465 15 rfl (by decide +kernel)
  have h29 : Checked 153601 928 441 := appendCheck h28 154497 15 rfl (by decide +kernel)
  have h30 : Checked 153601 960 460 := appendCheck h29 154529 19 rfl (by decide +kernel)
  have h31 : Checked 153601 992 473 := appendCheck h30 154561 13 rfl (by decide +kernel)
  have h32 : Checked 153601 1024 485 := appendCheck h31 154593 12 rfl (by decide +kernel)
  have h33 : Checked 153601 1056 497 := appendCheck h32 154625 12 rfl (by decide +kernel)
  have h34 : Checked 153601 1088 510 := appendCheck h33 154657 13 rfl (by decide +kernel)
  have h35 : Checked 153601 1120 522 := appendCheck h34 154689 12 rfl (by decide +kernel)
  have h36 : Checked 153601 1152 541 := appendCheck h35 154721 19 rfl (by decide +kernel)
  have h37 : Checked 153601 1184 556 := appendCheck h36 154753 15 rfl (by decide +kernel)
  have h38 : Checked 153601 1216 572 := appendCheck h37 154785 16 rfl (by decide +kernel)
  have h39 : Checked 153601 1248 586 := appendCheck h38 154817 14 rfl (by decide +kernel)
  have h40 : Checked 153601 1280 599 := appendCheck h39 154849 13 rfl (by decide +kernel)
  have h41 : Checked 153601 1312 613 := appendCheck h40 154881 14 rfl (by decide +kernel)
  have h42 : Checked 153601 1344 626 := appendCheck h41 154913 13 rfl (by decide +kernel)
  have h43 : Checked 153601 1376 638 := appendCheck h42 154945 12 rfl (by decide +kernel)
  have h44 : Checked 153601 1408 661 := appendCheck h43 154977 23 rfl (by decide +kernel)
  have h45 : Checked 153601 1440 672 := appendCheck h44 155009 11 rfl (by decide +kernel)
  have h46 : Checked 153601 1472 690 := appendCheck h45 155041 18 rfl (by decide +kernel)
  have h47 : Checked 153601 1504 704 := appendCheck h46 155073 14 rfl (by decide +kernel)
  have h48 : Checked 153601 1536 721 := appendCheck h47 155105 17 rfl (by decide +kernel)
  have h49 : Checked 153601 1568 732 := appendCheck h48 155137 11 rfl (by decide +kernel)
  have h50 : Checked 153601 1600 745 := appendCheck h49 155169 13 rfl (by decide +kernel)
  have h51 : Checked 153601 1632 763 := appendCheck h50 155201 18 rfl (by decide +kernel)
  have h52 : Checked 153601 1664 782 := appendCheck h51 155233 19 rfl (by decide +kernel)
  have h53 : Checked 153601 1696 794 := appendCheck h52 155265 12 rfl (by decide +kernel)
  have h54 : Checked 153601 1728 812 := appendCheck h53 155297 18 rfl (by decide +kernel)
  have h55 : Checked 153601 1760 826 := appendCheck h54 155329 14 rfl (by decide +kernel)
  have h56 : Checked 153601 1792 840 := appendCheck h55 155361 14 rfl (by decide +kernel)
  have h57 : Checked 153601 1824 854 := appendCheck h56 155393 14 rfl (by decide +kernel)
  have h58 : Checked 153601 1856 870 := appendCheck h57 155425 16 rfl (by decide +kernel)
  have h59 : Checked 153601 1888 884 := appendCheck h58 155457 14 rfl (by decide +kernel)
  have h60 : Checked 153601 1920 899 := appendCheck h59 155489 15 rfl (by decide +kernel)
  have h61 : Checked 153601 1952 910 := appendCheck h60 155521 11 rfl (by decide +kernel)
  have h62 : Checked 153601 1984 924 := appendCheck h61 155553 14 rfl (by decide +kernel)
  have h63 : Checked 153601 2016 934 := appendCheck h62 155585 10 rfl (by decide +kernel)
  have h64 : Checked 153601 2048 949 := appendCheck h63 155617 15 rfl (by decide +kernel)
  exact h64

theorem sharp (i j d : Nat)
    (h : valueAt i < 4096 ∧ valueAt j < 4096 ∧
      valueAt i = valueAt j + d) :
    H i = H j + d := by
  rw [(valueAt_ok i h.1).2, (valueAt_ok j h.2.1).2]
  exact h.2.2

theorem sharp_1 : H 154063 = H 154064 + 274 := by
  exact sharp 154063 154064 274 (by decide +kernel)

theorem sharp_2 : H 154062 = H 154061 + 243 := by
  exact sharp 154062 154061 243 (by decide +kernel)

theorem result (r : Nat → Nat → State) (e : r = run) :
    let f := fun n : Nat => (r 500 n).2.1 + (r 500 n).2.2
    let A := fun n : Nat =>
      f (n + 1) ≤ f n + 243 ∧ f n ≤ f (n + 1) + 274
    (∀ n : Nat, 153601 ≤ n → n ≤ 155648 →
      (r 500 n).1 = 1 ∧ (r 500 (n + 1)).1 = 1 ∧ A n) ∧
    f 154063 = f 154064 + 274 ∧
    f 154062 = f 154061 + 243 ∧
    ((List.range 2048).filter
      (fun i => f (153601 + i) == f (153601 + i + 1))).length = 949 := by
  subst r
  have hv := checked_sound allBlocks (by decide)
  refine ⟨?_, sharp_1, sharp_2, hv.2⟩
  intro n hn hn'
  have hu : n < 155649 := Nat.lt_succ_of_le hn'
  exact hv.1 n hn hu

end CertProof

theorem Conjectures.Collatz.AdjacentWindows0075Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let H := fun n : Nat => (run 500 n).2.1 + (run 500 n).2.2; let A := fun n : Nat => H (n+1) ≤ H n + 243 ∧ H n ≤ H (n+1) + 274; (∀ n : Nat, 153601 ≤ n → n ≤ 155648 → (run 500 n).1 = 1 ∧ (run 500 (n+1)).1 = 1 ∧ A n) ∧ H 154063 = H 154064 + 274 ∧ H 154062 = H 154061 + 243 ∧ ((List.range 2048).filter (fun i => H (153601+i) == H (153601+i+1))).length = 949) := by
  intro step run
  exact CertProof.result run rfl
