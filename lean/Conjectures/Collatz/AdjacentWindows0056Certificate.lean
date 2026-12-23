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

theorem allBlocks : Checked 114689 2048 929 := by
  have h0 : Checked 114689 0 0 := emptyCheck 114689
  have h1 : Checked 114689 32 20 := appendCheck h0 114689 20 rfl (by decide +kernel)
  have h2 : Checked 114689 64 34 := appendCheck h1 114721 14 rfl (by decide +kernel)
  have h3 : Checked 114689 96 48 := appendCheck h2 114753 14 rfl (by decide +kernel)
  have h4 : Checked 114689 128 59 := appendCheck h3 114785 11 rfl (by decide +kernel)
  have h5 : Checked 114689 160 73 := appendCheck h4 114817 14 rfl (by decide +kernel)
  have h6 : Checked 114689 192 85 := appendCheck h5 114849 12 rfl (by decide +kernel)
  have h7 : Checked 114689 224 97 := appendCheck h6 114881 12 rfl (by decide +kernel)
  have h8 : Checked 114689 256 111 := appendCheck h7 114913 14 rfl (by decide +kernel)
  have h9 : Checked 114689 288 127 := appendCheck h8 114945 16 rfl (by decide +kernel)
  have h10 : Checked 114689 320 143 := appendCheck h9 114977 16 rfl (by decide +kernel)
  have h11 : Checked 114689 352 153 := appendCheck h10 115009 10 rfl (by decide +kernel)
  have h12 : Checked 114689 384 166 := appendCheck h11 115041 13 rfl (by decide +kernel)
  have h13 : Checked 114689 416 181 := appendCheck h12 115073 15 rfl (by decide +kernel)
  have h14 : Checked 114689 448 198 := appendCheck h13 115105 17 rfl (by decide +kernel)
  have h15 : Checked 114689 480 211 := appendCheck h14 115137 13 rfl (by decide +kernel)
  have h16 : Checked 114689 512 223 := appendCheck h15 115169 12 rfl (by decide +kernel)
  have h17 : Checked 114689 544 236 := appendCheck h16 115201 13 rfl (by decide +kernel)
  have h18 : Checked 114689 576 250 := appendCheck h17 115233 14 rfl (by decide +kernel)
  have h19 : Checked 114689 608 266 := appendCheck h18 115265 16 rfl (by decide +kernel)
  have h20 : Checked 114689 640 281 := appendCheck h19 115297 15 rfl (by decide +kernel)
  have h21 : Checked 114689 672 293 := appendCheck h20 115329 12 rfl (by decide +kernel)
  have h22 : Checked 114689 704 306 := appendCheck h21 115361 13 rfl (by decide +kernel)
  have h23 : Checked 114689 736 317 := appendCheck h22 115393 11 rfl (by decide +kernel)
  have h24 : Checked 114689 768 330 := appendCheck h23 115425 13 rfl (by decide +kernel)
  have h25 : Checked 114689 800 345 := appendCheck h24 115457 15 rfl (by decide +kernel)
  have h26 : Checked 114689 832 359 := appendCheck h25 115489 14 rfl (by decide +kernel)
  have h27 : Checked 114689 864 375 := appendCheck h26 115521 16 rfl (by decide +kernel)
  have h28 : Checked 114689 896 391 := appendCheck h27 115553 16 rfl (by decide +kernel)
  have h29 : Checked 114689 928 407 := appendCheck h28 115585 16 rfl (by decide +kernel)
  have h30 : Checked 114689 960 421 := appendCheck h29 115617 14 rfl (by decide +kernel)
  have h31 : Checked 114689 992 434 := appendCheck h30 115649 13 rfl (by decide +kernel)
  have h32 : Checked 114689 1024 445 := appendCheck h31 115681 11 rfl (by decide +kernel)
  have h33 : Checked 114689 1056 469 := appendCheck h32 115713 24 rfl (by decide +kernel)
  have h34 : Checked 114689 1088 483 := appendCheck h33 115745 14 rfl (by decide +kernel)
  have h35 : Checked 114689 1120 499 := appendCheck h34 115777 16 rfl (by decide +kernel)
  have h36 : Checked 114689 1152 513 := appendCheck h35 115809 14 rfl (by decide +kernel)
  have h37 : Checked 114689 1184 528 := appendCheck h36 115841 15 rfl (by decide +kernel)
  have h38 : Checked 114689 1216 543 := appendCheck h37 115873 15 rfl (by decide +kernel)
  have h39 : Checked 114689 1248 561 := appendCheck h38 115905 18 rfl (by decide +kernel)
  have h40 : Checked 114689 1280 572 := appendCheck h39 115937 11 rfl (by decide +kernel)
  have h41 : Checked 114689 1312 586 := appendCheck h40 115969 14 rfl (by decide +kernel)
  have h42 : Checked 114689 1344 598 := appendCheck h41 116001 12 rfl (by decide +kernel)
  have h43 : Checked 114689 1376 615 := appendCheck h42 116033 17 rfl (by decide +kernel)
  have h44 : Checked 114689 1408 630 := appendCheck h43 116065 15 rfl (by decide +kernel)
  have h45 : Checked 114689 1440 645 := appendCheck h44 116097 15 rfl (by decide +kernel)
  have h46 : Checked 114689 1472 659 := appendCheck h45 116129 14 rfl (by decide +kernel)
  have h47 : Checked 114689 1504 678 := appendCheck h46 116161 19 rfl (by decide +kernel)
  have h48 : Checked 114689 1536 690 := appendCheck h47 116193 12 rfl (by decide +kernel)
  have h49 : Checked 114689 1568 711 := appendCheck h48 116225 21 rfl (by decide +kernel)
  have h50 : Checked 114689 1600 728 := appendCheck h49 116257 17 rfl (by decide +kernel)
  have h51 : Checked 114689 1632 742 := appendCheck h50 116289 14 rfl (by decide +kernel)
  have h52 : Checked 114689 1664 756 := appendCheck h51 116321 14 rfl (by decide +kernel)
  have h53 : Checked 114689 1696 772 := appendCheck h52 116353 16 rfl (by decide +kernel)
  have h54 : Checked 114689 1728 786 := appendCheck h53 116385 14 rfl (by decide +kernel)
  have h55 : Checked 114689 1760 803 := appendCheck h54 116417 17 rfl (by decide +kernel)
  have h56 : Checked 114689 1792 814 := appendCheck h55 116449 11 rfl (by decide +kernel)
  have h57 : Checked 114689 1824 833 := appendCheck h56 116481 19 rfl (by decide +kernel)
  have h58 : Checked 114689 1856 849 := appendCheck h57 116513 16 rfl (by decide +kernel)
  have h59 : Checked 114689 1888 861 := appendCheck h58 116545 12 rfl (by decide +kernel)
  have h60 : Checked 114689 1920 875 := appendCheck h59 116577 14 rfl (by decide +kernel)
  have h61 : Checked 114689 1952 888 := appendCheck h60 116609 13 rfl (by decide +kernel)
  have h62 : Checked 114689 1984 901 := appendCheck h61 116641 13 rfl (by decide +kernel)
  have h63 : Checked 114689 2016 914 := appendCheck h62 116673 13 rfl (by decide +kernel)
  have h64 : Checked 114689 2048 929 := appendCheck h63 116705 15 rfl (by decide +kernel)
  exact h64

theorem sharp (i j d : Nat)
    (h : valueAt i < 4096 ∧ valueAt j < 4096 ∧
      valueAt i = valueAt j + d) :
    H i = H j + d := by
  rw [(valueAt_ok i h.1).2, (valueAt_ok j h.2.1).2]
  exact h.2.2

theorem sharp_1 : H 115547 = H 115548 + 243 := by
  exact sharp 115547 115548 243 (by decide +kernel)

theorem sharp_2 : H 115547 = H 115546 + 243 := by
  exact sharp 115547 115546 243 (by decide +kernel)

theorem result (r : Nat → Nat → State) (e : r = run) :
    let f := fun n : Nat => (r 500 n).2.1 + (r 500 n).2.2
    let A := fun n : Nat =>
      f (n + 1) ≤ f n + 243 ∧ f n ≤ f (n + 1) + 243
    (∀ n : Nat, 114689 ≤ n → n ≤ 116736 →
      (r 500 n).1 = 1 ∧ (r 500 (n + 1)).1 = 1 ∧ A n) ∧
    f 115547 = f 115548 + 243 ∧
    f 115547 = f 115546 + 243 ∧
    ((List.range 2048).filter
      (fun i => f (114689 + i) == f (114689 + i + 1))).length = 929 := by
  subst r
  have hv := checked_sound allBlocks (by decide)
  refine ⟨?_, sharp_1, sharp_2, hv.2⟩
  intro n hn hn'
  have hu : n < 116737 := Nat.lt_succ_of_le hn'
  exact hv.1 n hn hu

end CertProof

theorem Conjectures.Collatz.AdjacentWindows0056Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let H := fun n : Nat => (run 500 n).2.1 + (run 500 n).2.2; let A := fun n : Nat => H (n+1) ≤ H n + 243 ∧ H n ≤ H (n+1) + 243; (∀ n : Nat, 114689 ≤ n → n ≤ 116736 → (run 500 n).1 = 1 ∧ (run 500 (n+1)).1 = 1 ∧ A n) ∧ H 115547 = H 115548 + 243 ∧ H 115547 = H 115546 + 243 ∧ ((List.range 2048).filter (fun i => H (114689+i) == H (114689+i+1))).length = 929) := by
  intro step run
  exact CertProof.result run rfl
