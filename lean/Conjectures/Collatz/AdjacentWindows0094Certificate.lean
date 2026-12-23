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
  (H (n + 1) ≤ H n + 292 ∧ H n ≤ H (n + 1) + 295)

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
  if x < 4096 ∧ y < 4096 ∧ y ≤ x + 292 ∧ x ≤ y + 295 then
    (if x == y then 1 else 0)
  else 4096

noncomputable def pairAt (n : Nat) : Nat :=
  pairCost (valueAt n) (valueAt (n + 1))

theorem pairAt_ok (n : Nat) (h : pairAt n < 4096) :
    Good n ∧ pairAt n = (if H n == H (n + 1) then 1 else 0) := by
  unfold pairAt pairCost at h ⊢
  by_cases hc :
      valueAt n < 4096 ∧ valueAt (n + 1) < 4096 ∧
      valueAt (n + 1) ≤ valueAt n + 292 ∧
      valueAt n ≤ valueAt (n + 1) + 295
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

theorem allBlocks : Checked 192513 2048 990 := by
  have h0 : Checked 192513 0 0 := emptyCheck 192513
  have h1 : Checked 192513 32 14 := appendCheck h0 192513 14 rfl (by decide +kernel)
  have h2 : Checked 192513 64 26 := appendCheck h1 192545 12 rfl (by decide +kernel)
  have h3 : Checked 192513 96 42 := appendCheck h2 192577 16 rfl (by decide +kernel)
  have h4 : Checked 192513 128 59 := appendCheck h3 192609 17 rfl (by decide +kernel)
  have h5 : Checked 192513 160 79 := appendCheck h4 192641 20 rfl (by decide +kernel)
  have h6 : Checked 192513 192 93 := appendCheck h5 192673 14 rfl (by decide +kernel)
  have h7 : Checked 192513 224 109 := appendCheck h6 192705 16 rfl (by decide +kernel)
  have h8 : Checked 192513 256 123 := appendCheck h7 192737 14 rfl (by decide +kernel)
  have h9 : Checked 192513 288 138 := appendCheck h8 192769 15 rfl (by decide +kernel)
  have h10 : Checked 192513 320 152 := appendCheck h9 192801 14 rfl (by decide +kernel)
  have h11 : Checked 192513 352 168 := appendCheck h10 192833 16 rfl (by decide +kernel)
  have h12 : Checked 192513 384 183 := appendCheck h11 192865 15 rfl (by decide +kernel)
  have h13 : Checked 192513 416 200 := appendCheck h12 192897 17 rfl (by decide +kernel)
  have h14 : Checked 192513 448 219 := appendCheck h13 192929 19 rfl (by decide +kernel)
  have h15 : Checked 192513 480 233 := appendCheck h14 192961 14 rfl (by decide +kernel)
  have h16 : Checked 192513 512 246 := appendCheck h15 192993 13 rfl (by decide +kernel)
  have h17 : Checked 192513 544 257 := appendCheck h16 193025 11 rfl (by decide +kernel)
  have h18 : Checked 192513 576 273 := appendCheck h17 193057 16 rfl (by decide +kernel)
  have h19 : Checked 192513 608 288 := appendCheck h18 193089 15 rfl (by decide +kernel)
  have h20 : Checked 192513 640 306 := appendCheck h19 193121 18 rfl (by decide +kernel)
  have h21 : Checked 192513 672 326 := appendCheck h20 193153 20 rfl (by decide +kernel)
  have h22 : Checked 192513 704 344 := appendCheck h21 193185 18 rfl (by decide +kernel)
  have h23 : Checked 192513 736 365 := appendCheck h22 193217 21 rfl (by decide +kernel)
  have h24 : Checked 192513 768 375 := appendCheck h23 193249 10 rfl (by decide +kernel)
  have h25 : Checked 192513 800 387 := appendCheck h24 193281 12 rfl (by decide +kernel)
  have h26 : Checked 192513 832 403 := appendCheck h25 193313 16 rfl (by decide +kernel)
  have h27 : Checked 192513 864 416 := appendCheck h26 193345 13 rfl (by decide +kernel)
  have h28 : Checked 192513 896 432 := appendCheck h27 193377 16 rfl (by decide +kernel)
  have h29 : Checked 192513 928 449 := appendCheck h28 193409 17 rfl (by decide +kernel)
  have h30 : Checked 192513 960 467 := appendCheck h29 193441 18 rfl (by decide +kernel)
  have h31 : Checked 192513 992 486 := appendCheck h30 193473 19 rfl (by decide +kernel)
  have h32 : Checked 192513 1024 505 := appendCheck h31 193505 19 rfl (by decide +kernel)
  have h33 : Checked 192513 1056 519 := appendCheck h32 193537 14 rfl (by decide +kernel)
  have h34 : Checked 192513 1088 534 := appendCheck h33 193569 15 rfl (by decide +kernel)
  have h35 : Checked 192513 1120 547 := appendCheck h34 193601 13 rfl (by decide +kernel)
  have h36 : Checked 192513 1152 561 := appendCheck h35 193633 14 rfl (by decide +kernel)
  have h37 : Checked 192513 1184 580 := appendCheck h36 193665 19 rfl (by decide +kernel)
  have h38 : Checked 192513 1216 594 := appendCheck h37 193697 14 rfl (by decide +kernel)
  have h39 : Checked 192513 1248 609 := appendCheck h38 193729 15 rfl (by decide +kernel)
  have h40 : Checked 192513 1280 622 := appendCheck h39 193761 13 rfl (by decide +kernel)
  have h41 : Checked 192513 1312 639 := appendCheck h40 193793 17 rfl (by decide +kernel)
  have h42 : Checked 192513 1344 654 := appendCheck h41 193825 15 rfl (by decide +kernel)
  have h43 : Checked 192513 1376 666 := appendCheck h42 193857 12 rfl (by decide +kernel)
  have h44 : Checked 192513 1408 681 := appendCheck h43 193889 15 rfl (by decide +kernel)
  have h45 : Checked 192513 1440 697 := appendCheck h44 193921 16 rfl (by decide +kernel)
  have h46 : Checked 192513 1472 714 := appendCheck h45 193953 17 rfl (by decide +kernel)
  have h47 : Checked 192513 1504 733 := appendCheck h46 193985 19 rfl (by decide +kernel)
  have h48 : Checked 192513 1536 746 := appendCheck h47 194017 13 rfl (by decide +kernel)
  have h49 : Checked 192513 1568 758 := appendCheck h48 194049 12 rfl (by decide +kernel)
  have h50 : Checked 192513 1600 772 := appendCheck h49 194081 14 rfl (by decide +kernel)
  have h51 : Checked 192513 1632 787 := appendCheck h50 194113 15 rfl (by decide +kernel)
  have h52 : Checked 192513 1664 803 := appendCheck h51 194145 16 rfl (by decide +kernel)
  have h53 : Checked 192513 1696 822 := appendCheck h52 194177 19 rfl (by decide +kernel)
  have h54 : Checked 192513 1728 838 := appendCheck h53 194209 16 rfl (by decide +kernel)
  have h55 : Checked 192513 1760 851 := appendCheck h54 194241 13 rfl (by decide +kernel)
  have h56 : Checked 192513 1792 868 := appendCheck h55 194273 17 rfl (by decide +kernel)
  have h57 : Checked 192513 1824 879 := appendCheck h56 194305 11 rfl (by decide +kernel)
  have h58 : Checked 192513 1856 896 := appendCheck h57 194337 17 rfl (by decide +kernel)
  have h59 : Checked 192513 1888 910 := appendCheck h58 194369 14 rfl (by decide +kernel)
  have h60 : Checked 192513 1920 926 := appendCheck h59 194401 16 rfl (by decide +kernel)
  have h61 : Checked 192513 1952 944 := appendCheck h60 194433 18 rfl (by decide +kernel)
  have h62 : Checked 192513 1984 963 := appendCheck h61 194465 19 rfl (by decide +kernel)
  have h63 : Checked 192513 2016 976 := appendCheck h62 194497 13 rfl (by decide +kernel)
  have h64 : Checked 192513 2048 990 := appendCheck h63 194529 14 rfl (by decide +kernel)
  exact h64

theorem sharp (i j d : Nat)
    (h : valueAt i < 4096 ∧ valueAt j < 4096 ∧
      valueAt i = valueAt j + d) :
    H i = H j + d := by
  rw [(valueAt_ok i h.1).2, (valueAt_ok j h.2.1).2]
  exact h.2.2

theorem sharp_1 : H 192751 = H 192752 + 295 := by
  exact sharp 192751 192752 295 (by decide +kernel)

theorem sharp_2 : H 192711 = H 192710 + 292 := by
  exact sharp 192711 192710 292 (by decide +kernel)

theorem result (r : Nat → Nat → State) (e : r = run) :
    let f := fun n : Nat => (r 500 n).2.1 + (r 500 n).2.2
    let A := fun n : Nat =>
      f (n + 1) ≤ f n + 292 ∧ f n ≤ f (n + 1) + 295
    (∀ n : Nat, 192513 ≤ n → n ≤ 194560 →
      (r 500 n).1 = 1 ∧ (r 500 (n + 1)).1 = 1 ∧ A n) ∧
    f 192751 = f 192752 + 295 ∧
    f 192711 = f 192710 + 292 ∧
    ((List.range 2048).filter
      (fun i => f (192513 + i) == f (192513 + i + 1))).length = 990 := by
  subst r
  have hv := checked_sound allBlocks (by decide)
  refine ⟨?_, sharp_1, sharp_2, hv.2⟩
  intro n hn hn'
  have hu : n < 194561 := Nat.lt_succ_of_le hn'
  exact hv.1 n hn hu

end CertProof

theorem Conjectures.Collatz.AdjacentWindows0094Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let H := fun n : Nat => (run 500 n).2.1 + (run 500 n).2.2; let A := fun n : Nat => H (n+1) ≤ H n + 292 ∧ H n ≤ H (n+1) + 295; (∀ n : Nat, 192513 ≤ n → n ≤ 194560 → (run 500 n).1 = 1 ∧ (run 500 (n+1)).1 = 1 ∧ A n) ∧ H 192751 = H 192752 + 295 ∧ H 192711 = H 192710 + 292 ∧ ((List.range 2048).filter (fun i => H (192513+i) == H (192513+i+1))).length = 990) := by
  intro step run
  exact CertProof.result run rfl
