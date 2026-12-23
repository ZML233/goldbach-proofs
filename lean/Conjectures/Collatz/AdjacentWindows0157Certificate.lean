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
  (H (n + 1) ≤ H n + 269 ∧ H n ≤ H (n + 1) + 274)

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
  if x < 1024 ∧ y < 1024 ∧ y ≤ x + 269 ∧ x ≤ y + 274 then
    (if x == y then 1 else 0)
  else 1024

noncomputable def pairAt (n : Nat) : Nat :=
  pairCost (valueAt n) (valueAt (n + 1))

theorem pairAt_ok (n : Nat) (h : pairAt n < 1024) :
    Good n ∧ pairAt n = (if H n == H (n + 1) then 1 else 0) := by
  unfold pairAt pairCost at h ⊢
  by_cases hc :
      valueAt n < 1024 ∧ valueAt (n + 1) < 1024 ∧
      valueAt (n + 1) ≤ valueAt n + 269 ∧
      valueAt n ≤ valueAt (n + 1) + 274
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

theorem allBlocks : Checked 321537 2048 976 := by
  have h0 : Checked 321537 0 0 := emptyCheck 321537
  have h1 : Checked 321537 32 16 := appendCheck h0 321537 16 rfl (by decide +kernel)
  have h2 : Checked 321537 64 30 := appendCheck h1 321569 14 rfl (by decide +kernel)
  have h3 : Checked 321537 96 43 := appendCheck h2 321601 13 rfl (by decide +kernel)
  have h4 : Checked 321537 128 60 := appendCheck h3 321633 17 rfl (by decide +kernel)
  have h5 : Checked 321537 160 77 := appendCheck h4 321665 17 rfl (by decide +kernel)
  have h6 : Checked 321537 192 92 := appendCheck h5 321697 15 rfl (by decide +kernel)
  have h7 : Checked 321537 224 106 := appendCheck h6 321729 14 rfl (by decide +kernel)
  have h8 : Checked 321537 256 117 := appendCheck h7 321761 11 rfl (by decide +kernel)
  have h9 : Checked 321537 288 130 := appendCheck h8 321793 13 rfl (by decide +kernel)
  have h10 : Checked 321537 320 147 := appendCheck h9 321825 17 rfl (by decide +kernel)
  have h11 : Checked 321537 352 160 := appendCheck h10 321857 13 rfl (by decide +kernel)
  have h12 : Checked 321537 384 176 := appendCheck h11 321889 16 rfl (by decide +kernel)
  have h13 : Checked 321537 416 195 := appendCheck h12 321921 19 rfl (by decide +kernel)
  have h14 : Checked 321537 448 210 := appendCheck h13 321953 15 rfl (by decide +kernel)
  have h15 : Checked 321537 480 225 := appendCheck h14 321985 15 rfl (by decide +kernel)
  have h16 : Checked 321537 512 240 := appendCheck h15 322017 15 rfl (by decide +kernel)
  have h17 : Checked 321537 544 256 := appendCheck h16 322049 16 rfl (by decide +kernel)
  have h18 : Checked 321537 576 273 := appendCheck h17 322081 17 rfl (by decide +kernel)
  have h19 : Checked 321537 608 292 := appendCheck h18 322113 19 rfl (by decide +kernel)
  have h20 : Checked 321537 640 310 := appendCheck h19 322145 18 rfl (by decide +kernel)
  have h21 : Checked 321537 672 327 := appendCheck h20 322177 17 rfl (by decide +kernel)
  have h22 : Checked 321537 704 349 := appendCheck h21 322209 22 rfl (by decide +kernel)
  have h23 : Checked 321537 736 361 := appendCheck h22 322241 12 rfl (by decide +kernel)
  have h24 : Checked 321537 768 376 := appendCheck h23 322273 15 rfl (by decide +kernel)
  have h25 : Checked 321537 800 389 := appendCheck h24 322305 13 rfl (by decide +kernel)
  have h26 : Checked 321537 832 401 := appendCheck h25 322337 12 rfl (by decide +kernel)
  have h27 : Checked 321537 864 421 := appendCheck h26 322369 20 rfl (by decide +kernel)
  have h28 : Checked 321537 896 435 := appendCheck h27 322401 14 rfl (by decide +kernel)
  have h29 : Checked 321537 928 449 := appendCheck h28 322433 14 rfl (by decide +kernel)
  have h30 : Checked 321537 960 468 := appendCheck h29 322465 19 rfl (by decide +kernel)
  have h31 : Checked 321537 992 486 := appendCheck h30 322497 18 rfl (by decide +kernel)
  have h32 : Checked 321537 1024 496 := appendCheck h31 322529 10 rfl (by decide +kernel)
  have h33 : Checked 321537 1056 512 := appendCheck h32 322561 16 rfl (by decide +kernel)
  have h34 : Checked 321537 1088 523 := appendCheck h33 322593 11 rfl (by decide +kernel)
  have h35 : Checked 321537 1120 538 := appendCheck h34 322625 15 rfl (by decide +kernel)
  have h36 : Checked 321537 1152 552 := appendCheck h35 322657 14 rfl (by decide +kernel)
  have h37 : Checked 321537 1184 566 := appendCheck h36 322689 14 rfl (by decide +kernel)
  have h38 : Checked 321537 1216 582 := appendCheck h37 322721 16 rfl (by decide +kernel)
  have h39 : Checked 321537 1248 598 := appendCheck h38 322753 16 rfl (by decide +kernel)
  have h40 : Checked 321537 1280 609 := appendCheck h39 322785 11 rfl (by decide +kernel)
  have h41 : Checked 321537 1312 622 := appendCheck h40 322817 13 rfl (by decide +kernel)
  have h42 : Checked 321537 1344 637 := appendCheck h41 322849 15 rfl (by decide +kernel)
  have h43 : Checked 321537 1376 653 := appendCheck h42 322881 16 rfl (by decide +kernel)
  have h44 : Checked 321537 1408 668 := appendCheck h43 322913 15 rfl (by decide +kernel)
  have h45 : Checked 321537 1440 679 := appendCheck h44 322945 11 rfl (by decide +kernel)
  have h46 : Checked 321537 1472 697 := appendCheck h45 322977 18 rfl (by decide +kernel)
  have h47 : Checked 321537 1504 713 := appendCheck h46 323009 16 rfl (by decide +kernel)
  have h48 : Checked 321537 1536 729 := appendCheck h47 323041 16 rfl (by decide +kernel)
  have h49 : Checked 321537 1568 745 := appendCheck h48 323073 16 rfl (by decide +kernel)
  have h50 : Checked 321537 1600 756 := appendCheck h49 323105 11 rfl (by decide +kernel)
  have h51 : Checked 321537 1632 772 := appendCheck h50 323137 16 rfl (by decide +kernel)
  have h52 : Checked 321537 1664 784 := appendCheck h51 323169 12 rfl (by decide +kernel)
  have h53 : Checked 321537 1696 797 := appendCheck h52 323201 13 rfl (by decide +kernel)
  have h54 : Checked 321537 1728 810 := appendCheck h53 323233 13 rfl (by decide +kernel)
  have h55 : Checked 321537 1760 823 := appendCheck h54 323265 13 rfl (by decide +kernel)
  have h56 : Checked 321537 1792 839 := appendCheck h55 323297 16 rfl (by decide +kernel)
  have h57 : Checked 321537 1824 851 := appendCheck h56 323329 12 rfl (by decide +kernel)
  have h58 : Checked 321537 1856 871 := appendCheck h57 323361 20 rfl (by decide +kernel)
  have h59 : Checked 321537 1888 890 := appendCheck h58 323393 19 rfl (by decide +kernel)
  have h60 : Checked 321537 1920 905 := appendCheck h59 323425 15 rfl (by decide +kernel)
  have h61 : Checked 321537 1952 923 := appendCheck h60 323457 18 rfl (by decide +kernel)
  have h62 : Checked 321537 1984 941 := appendCheck h61 323489 18 rfl (by decide +kernel)
  have h63 : Checked 321537 2016 956 := appendCheck h62 323521 15 rfl (by decide +kernel)
  have h64 : Checked 321537 2048 976 := appendCheck h63 323553 20 rfl (by decide +kernel)
  exact h64

theorem sharp (i j d : Nat)
    (h : valueAt i < 1024 ∧ valueAt j < 1024 ∧
      valueAt i = valueAt j + d) :
    H i = H j + d := by
  rw [(valueAt_ok i h.1).2, (valueAt_ok j h.2.1).2]
  exact h.2.2

theorem sharp_1 : H 323199 = H 323200 + 274 := by
  exact sharp 323199 323200 274 (by decide +kernel)

theorem sharp_2 : H 323199 = H 323198 + 269 := by
  exact sharp 323199 323198 269 (by decide +kernel)

theorem result (r : Nat → Nat → State) (e : r = run) :
    let f := fun n : Nat => (r 500 n).2.1 + (r 500 n).2.2
    let A := fun n : Nat =>
      f (n + 1) ≤ f n + 269 ∧ f n ≤ f (n + 1) + 274
    (∀ n : Nat, 321537 ≤ n → n ≤ 323584 →
      (r 500 n).1 = 1 ∧ (r 500 (n + 1)).1 = 1 ∧ A n) ∧
    f 323199 = f 323200 + 274 ∧
    f 323199 = f 323198 + 269 ∧
    ((List.range 2048).filter
      (fun i => f (321537 + i) == f (321537 + i + 1))).length = 976 := by
  subst r
  have hv := checked_sound allBlocks (by decide)
  refine ⟨?_, sharp_1, sharp_2, hv.2⟩
  intro n hn hn'
  have hu : n < 323585 := Nat.lt_succ_of_le hn'
  exact hv.1 n hn hu

end CertProof

theorem Conjectures.Collatz.AdjacentWindows0157Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let H := fun n : Nat => (run 500 n).2.1 + (run 500 n).2.2; let A := fun n : Nat => H (n+1) ≤ H n + 269 ∧ H n ≤ H (n+1) + 274; (∀ n : Nat, 321537 ≤ n → n ≤ 323584 → (run 500 n).1 = 1 ∧ (run 500 (n+1)).1 = 1 ∧ A n) ∧ H 323199 = H 323200 + 274 ∧ H 323199 = H 323198 + 269 ∧ ((List.range 2048).filter (fun i => H (321537+i) == H (321537+i+1))).length = 976) := by
  intro step run
  exact CertProof.result run rfl
