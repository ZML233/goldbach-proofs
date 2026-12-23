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
  (H (n + 1) ≤ H n + 230 ∧ H n ≤ H (n + 1) + 225)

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
  if x < 4096 ∧ y < 4096 ∧ y ≤ x + 230 ∧ x ≤ y + 225 then
    (if x == y then 1 else 0)
  else 4096

noncomputable def pairAt (n : Nat) : Nat :=
  pairCost (valueAt n) (valueAt (n + 1))

theorem pairAt_ok (n : Nat) (h : pairAt n < 4096) :
    Good n ∧ pairAt n = (if H n == H (n + 1) then 1 else 0) := by
  unfold pairAt pairCost at h ⊢
  by_cases hc :
      valueAt n < 4096 ∧ valueAt (n + 1) < 4096 ∧
      valueAt (n + 1) ≤ valueAt n + 230 ∧
      valueAt n ≤ valueAt (n + 1) + 225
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

theorem allBlocks : Checked 151553 2048 977 := by
  have h0 : Checked 151553 0 0 := emptyCheck 151553
  have h1 : Checked 151553 32 12 := appendCheck h0 151553 12 rfl (by decide +kernel)
  have h2 : Checked 151553 64 27 := appendCheck h1 151585 15 rfl (by decide +kernel)
  have h3 : Checked 151553 96 41 := appendCheck h2 151617 14 rfl (by decide +kernel)
  have h4 : Checked 151553 128 58 := appendCheck h3 151649 17 rfl (by decide +kernel)
  have h5 : Checked 151553 160 70 := appendCheck h4 151681 12 rfl (by decide +kernel)
  have h6 : Checked 151553 192 83 := appendCheck h5 151713 13 rfl (by decide +kernel)
  have h7 : Checked 151553 224 103 := appendCheck h6 151745 20 rfl (by decide +kernel)
  have h8 : Checked 151553 256 114 := appendCheck h7 151777 11 rfl (by decide +kernel)
  have h9 : Checked 151553 288 127 := appendCheck h8 151809 13 rfl (by decide +kernel)
  have h10 : Checked 151553 320 145 := appendCheck h9 151841 18 rfl (by decide +kernel)
  have h11 : Checked 151553 352 162 := appendCheck h10 151873 17 rfl (by decide +kernel)
  have h12 : Checked 151553 384 177 := appendCheck h11 151905 15 rfl (by decide +kernel)
  have h13 : Checked 151553 416 191 := appendCheck h12 151937 14 rfl (by decide +kernel)
  have h14 : Checked 151553 448 208 := appendCheck h13 151969 17 rfl (by decide +kernel)
  have h15 : Checked 151553 480 220 := appendCheck h14 152001 12 rfl (by decide +kernel)
  have h16 : Checked 151553 512 233 := appendCheck h15 152033 13 rfl (by decide +kernel)
  have h17 : Checked 151553 544 244 := appendCheck h16 152065 11 rfl (by decide +kernel)
  have h18 : Checked 151553 576 258 := appendCheck h17 152097 14 rfl (by decide +kernel)
  have h19 : Checked 151553 608 273 := appendCheck h18 152129 15 rfl (by decide +kernel)
  have h20 : Checked 151553 640 288 := appendCheck h19 152161 15 rfl (by decide +kernel)
  have h21 : Checked 151553 672 312 := appendCheck h20 152193 24 rfl (by decide +kernel)
  have h22 : Checked 151553 704 325 := appendCheck h21 152225 13 rfl (by decide +kernel)
  have h23 : Checked 151553 736 336 := appendCheck h22 152257 11 rfl (by decide +kernel)
  have h24 : Checked 151553 768 350 := appendCheck h23 152289 14 rfl (by decide +kernel)
  have h25 : Checked 151553 800 364 := appendCheck h24 152321 14 rfl (by decide +kernel)
  have h26 : Checked 151553 832 380 := appendCheck h25 152353 16 rfl (by decide +kernel)
  have h27 : Checked 151553 864 396 := appendCheck h26 152385 16 rfl (by decide +kernel)
  have h28 : Checked 151553 896 412 := appendCheck h27 152417 16 rfl (by decide +kernel)
  have h29 : Checked 151553 928 433 := appendCheck h28 152449 21 rfl (by decide +kernel)
  have h30 : Checked 151553 960 448 := appendCheck h29 152481 15 rfl (by decide +kernel)
  have h31 : Checked 151553 992 467 := appendCheck h30 152513 19 rfl (by decide +kernel)
  have h32 : Checked 151553 1024 485 := appendCheck h31 152545 18 rfl (by decide +kernel)
  have h33 : Checked 151553 1056 505 := appendCheck h32 152577 20 rfl (by decide +kernel)
  have h34 : Checked 151553 1088 518 := appendCheck h33 152609 13 rfl (by decide +kernel)
  have h35 : Checked 151553 1120 535 := appendCheck h34 152641 17 rfl (by decide +kernel)
  have h36 : Checked 151553 1152 548 := appendCheck h35 152673 13 rfl (by decide +kernel)
  have h37 : Checked 151553 1184 564 := appendCheck h36 152705 16 rfl (by decide +kernel)
  have h38 : Checked 151553 1216 579 := appendCheck h37 152737 15 rfl (by decide +kernel)
  have h39 : Checked 151553 1248 599 := appendCheck h38 152769 20 rfl (by decide +kernel)
  have h40 : Checked 151553 1280 611 := appendCheck h39 152801 12 rfl (by decide +kernel)
  have h41 : Checked 151553 1312 630 := appendCheck h40 152833 19 rfl (by decide +kernel)
  have h42 : Checked 151553 1344 647 := appendCheck h41 152865 17 rfl (by decide +kernel)
  have h43 : Checked 151553 1376 666 := appendCheck h42 152897 19 rfl (by decide +kernel)
  have h44 : Checked 151553 1408 682 := appendCheck h43 152929 16 rfl (by decide +kernel)
  have h45 : Checked 151553 1440 704 := appendCheck h44 152961 22 rfl (by decide +kernel)
  have h46 : Checked 151553 1472 722 := appendCheck h45 152993 18 rfl (by decide +kernel)
  have h47 : Checked 151553 1504 736 := appendCheck h46 153025 14 rfl (by decide +kernel)
  have h48 : Checked 151553 1536 747 := appendCheck h47 153057 11 rfl (by decide +kernel)
  have h49 : Checked 151553 1568 759 := appendCheck h48 153089 12 rfl (by decide +kernel)
  have h50 : Checked 151553 1600 774 := appendCheck h49 153121 15 rfl (by decide +kernel)
  have h51 : Checked 151553 1632 788 := appendCheck h50 153153 14 rfl (by decide +kernel)
  have h52 : Checked 151553 1664 800 := appendCheck h51 153185 12 rfl (by decide +kernel)
  have h53 : Checked 151553 1696 819 := appendCheck h52 153217 19 rfl (by decide +kernel)
  have h54 : Checked 151553 1728 838 := appendCheck h53 153249 19 rfl (by decide +kernel)
  have h55 : Checked 151553 1760 852 := appendCheck h54 153281 14 rfl (by decide +kernel)
  have h56 : Checked 151553 1792 864 := appendCheck h55 153313 12 rfl (by decide +kernel)
  have h57 : Checked 151553 1824 876 := appendCheck h56 153345 12 rfl (by decide +kernel)
  have h58 : Checked 151553 1856 890 := appendCheck h57 153377 14 rfl (by decide +kernel)
  have h59 : Checked 151553 1888 906 := appendCheck h58 153409 16 rfl (by decide +kernel)
  have h60 : Checked 151553 1920 918 := appendCheck h59 153441 12 rfl (by decide +kernel)
  have h61 : Checked 151553 1952 933 := appendCheck h60 153473 15 rfl (by decide +kernel)
  have h62 : Checked 151553 1984 947 := appendCheck h61 153505 14 rfl (by decide +kernel)
  have h63 : Checked 151553 2016 961 := appendCheck h62 153537 14 rfl (by decide +kernel)
  have h64 : Checked 151553 2048 977 := appendCheck h63 153569 16 rfl (by decide +kernel)
  exact h64

theorem sharp (i j d : Nat)
    (h : valueAt i < 4096 ∧ valueAt j < 4096 ∧
      valueAt i = valueAt j + d) :
    H i = H j + d := by
  rw [(valueAt_ok i h.1).2, (valueAt_ok j h.2.1).2]
  exact h.2.2

theorem sharp_1 : H 152359 = H 152360 + 225 := by
  exact sharp 152359 152360 225 (by decide +kernel)

theorem sharp_2 : H 151634 = H 151633 + 230 := by
  exact sharp 151634 151633 230 (by decide +kernel)

theorem result (r : Nat → Nat → State) (e : r = run) :
    let f := fun n : Nat => (r 500 n).2.1 + (r 500 n).2.2
    let A := fun n : Nat =>
      f (n + 1) ≤ f n + 230 ∧ f n ≤ f (n + 1) + 225
    (∀ n : Nat, 151553 ≤ n → n ≤ 153600 →
      (r 500 n).1 = 1 ∧ (r 500 (n + 1)).1 = 1 ∧ A n) ∧
    f 152359 = f 152360 + 225 ∧
    f 151634 = f 151633 + 230 ∧
    ((List.range 2048).filter
      (fun i => f (151553 + i) == f (151553 + i + 1))).length = 977 := by
  subst r
  have hv := checked_sound allBlocks (by decide)
  refine ⟨?_, sharp_1, sharp_2, hv.2⟩
  intro n hn hn'
  have hu : n < 153601 := Nat.lt_succ_of_le hn'
  exact hv.1 n hn hu

end CertProof

theorem Conjectures.Collatz.AdjacentWindows0074Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let H := fun n : Nat => (run 500 n).2.1 + (run 500 n).2.2; let A := fun n : Nat => H (n+1) ≤ H n + 230 ∧ H n ≤ H (n+1) + 225; (∀ n : Nat, 151553 ≤ n → n ≤ 153600 → (run 500 n).1 = 1 ∧ (run 500 (n+1)).1 = 1 ∧ A n) ∧ H 152359 = H 152360 + 225 ∧ H 151634 = H 151633 + 230 ∧ ((List.range 2048).filter (fun i => H (151553+i) == H (151553+i+1))).length = 977) := by
  intro step run
  exact CertProof.result run rfl
