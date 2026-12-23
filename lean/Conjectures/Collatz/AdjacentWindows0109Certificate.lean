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

theorem allBlocks : Checked 223233 2048 978 := by
  have h0 : Checked 223233 0 0 := emptyCheck 223233
  have h1 : Checked 223233 32 11 := appendCheck h0 223233 11 rfl (by decide +kernel)
  have h2 : Checked 223233 64 30 := appendCheck h1 223265 19 rfl (by decide +kernel)
  have h3 : Checked 223233 96 45 := appendCheck h2 223297 15 rfl (by decide +kernel)
  have h4 : Checked 223233 128 58 := appendCheck h3 223329 13 rfl (by decide +kernel)
  have h5 : Checked 223233 160 75 := appendCheck h4 223361 17 rfl (by decide +kernel)
  have h6 : Checked 223233 192 89 := appendCheck h5 223393 14 rfl (by decide +kernel)
  have h7 : Checked 223233 224 105 := appendCheck h6 223425 16 rfl (by decide +kernel)
  have h8 : Checked 223233 256 118 := appendCheck h7 223457 13 rfl (by decide +kernel)
  have h9 : Checked 223233 288 130 := appendCheck h8 223489 12 rfl (by decide +kernel)
  have h10 : Checked 223233 320 146 := appendCheck h9 223521 16 rfl (by decide +kernel)
  have h11 : Checked 223233 352 166 := appendCheck h10 223553 20 rfl (by decide +kernel)
  have h12 : Checked 223233 384 185 := appendCheck h11 223585 19 rfl (by decide +kernel)
  have h13 : Checked 223233 416 206 := appendCheck h12 223617 21 rfl (by decide +kernel)
  have h14 : Checked 223233 448 224 := appendCheck h13 223649 18 rfl (by decide +kernel)
  have h15 : Checked 223233 480 239 := appendCheck h14 223681 15 rfl (by decide +kernel)
  have h16 : Checked 223233 512 253 := appendCheck h15 223713 14 rfl (by decide +kernel)
  have h17 : Checked 223233 544 263 := appendCheck h16 223745 10 rfl (by decide +kernel)
  have h18 : Checked 223233 576 283 := appendCheck h17 223777 20 rfl (by decide +kernel)
  have h19 : Checked 223233 608 300 := appendCheck h18 223809 17 rfl (by decide +kernel)
  have h20 : Checked 223233 640 314 := appendCheck h19 223841 14 rfl (by decide +kernel)
  have h21 : Checked 223233 672 330 := appendCheck h20 223873 16 rfl (by decide +kernel)
  have h22 : Checked 223233 704 350 := appendCheck h21 223905 20 rfl (by decide +kernel)
  have h23 : Checked 223233 736 367 := appendCheck h22 223937 17 rfl (by decide +kernel)
  have h24 : Checked 223233 768 380 := appendCheck h23 223969 13 rfl (by decide +kernel)
  have h25 : Checked 223233 800 392 := appendCheck h24 224001 12 rfl (by decide +kernel)
  have h26 : Checked 223233 832 405 := appendCheck h25 224033 13 rfl (by decide +kernel)
  have h27 : Checked 223233 864 421 := appendCheck h26 224065 16 rfl (by decide +kernel)
  have h28 : Checked 223233 896 436 := appendCheck h27 224097 15 rfl (by decide +kernel)
  have h29 : Checked 223233 928 450 := appendCheck h28 224129 14 rfl (by decide +kernel)
  have h30 : Checked 223233 960 468 := appendCheck h29 224161 18 rfl (by decide +kernel)
  have h31 : Checked 223233 992 482 := appendCheck h30 224193 14 rfl (by decide +kernel)
  have h32 : Checked 223233 1024 496 := appendCheck h31 224225 14 rfl (by decide +kernel)
  have h33 : Checked 223233 1056 511 := appendCheck h32 224257 15 rfl (by decide +kernel)
  have h34 : Checked 223233 1088 523 := appendCheck h33 224289 12 rfl (by decide +kernel)
  have h35 : Checked 223233 1120 536 := appendCheck h34 224321 13 rfl (by decide +kernel)
  have h36 : Checked 223233 1152 549 := appendCheck h35 224353 13 rfl (by decide +kernel)
  have h37 : Checked 223233 1184 565 := appendCheck h36 224385 16 rfl (by decide +kernel)
  have h38 : Checked 223233 1216 578 := appendCheck h37 224417 13 rfl (by decide +kernel)
  have h39 : Checked 223233 1248 595 := appendCheck h38 224449 17 rfl (by decide +kernel)
  have h40 : Checked 223233 1280 618 := appendCheck h39 224481 23 rfl (by decide +kernel)
  have h41 : Checked 223233 1312 630 := appendCheck h40 224513 12 rfl (by decide +kernel)
  have h42 : Checked 223233 1344 643 := appendCheck h41 224545 13 rfl (by decide +kernel)
  have h43 : Checked 223233 1376 658 := appendCheck h42 224577 15 rfl (by decide +kernel)
  have h44 : Checked 223233 1408 672 := appendCheck h43 224609 14 rfl (by decide +kernel)
  have h45 : Checked 223233 1440 686 := appendCheck h44 224641 14 rfl (by decide +kernel)
  have h46 : Checked 223233 1472 703 := appendCheck h45 224673 17 rfl (by decide +kernel)
  have h47 : Checked 223233 1504 717 := appendCheck h46 224705 14 rfl (by decide +kernel)
  have h48 : Checked 223233 1536 732 := appendCheck h47 224737 15 rfl (by decide +kernel)
  have h49 : Checked 223233 1568 745 := appendCheck h48 224769 13 rfl (by decide +kernel)
  have h50 : Checked 223233 1600 757 := appendCheck h49 224801 12 rfl (by decide +kernel)
  have h51 : Checked 223233 1632 772 := appendCheck h50 224833 15 rfl (by decide +kernel)
  have h52 : Checked 223233 1664 786 := appendCheck h51 224865 14 rfl (by decide +kernel)
  have h53 : Checked 223233 1696 798 := appendCheck h52 224897 12 rfl (by decide +kernel)
  have h54 : Checked 223233 1728 813 := appendCheck h53 224929 15 rfl (by decide +kernel)
  have h55 : Checked 223233 1760 826 := appendCheck h54 224961 13 rfl (by decide +kernel)
  have h56 : Checked 223233 1792 840 := appendCheck h55 224993 14 rfl (by decide +kernel)
  have h57 : Checked 223233 1824 855 := appendCheck h56 225025 15 rfl (by decide +kernel)
  have h58 : Checked 223233 1856 873 := appendCheck h57 225057 18 rfl (by decide +kernel)
  have h59 : Checked 223233 1888 887 := appendCheck h58 225089 14 rfl (by decide +kernel)
  have h60 : Checked 223233 1920 909 := appendCheck h59 225121 22 rfl (by decide +kernel)
  have h61 : Checked 223233 1952 927 := appendCheck h60 225153 18 rfl (by decide +kernel)
  have h62 : Checked 223233 1984 942 := appendCheck h61 225185 15 rfl (by decide +kernel)
  have h63 : Checked 223233 2016 957 := appendCheck h62 225217 15 rfl (by decide +kernel)
  have h64 : Checked 223233 2048 978 := appendCheck h63 225249 21 rfl (by decide +kernel)
  exact h64

theorem sharp (i j d : Nat)
    (h : valueAt i < 4096 ∧ valueAt j < 4096 ∧
      valueAt i = valueAt j + d) :
    H i = H j + d := by
  rw [(valueAt_ok i h.1).2, (valueAt_ok j h.2.1).2]
  exact h.2.2

theorem sharp_1 : H 224375 = H 224376 + 287 := by
  exact sharp 224375 224376 287 (by decide +kernel)

theorem sharp_2 : H 224374 = H 224373 + 287 := by
  exact sharp 224374 224373 287 (by decide +kernel)

theorem result (r : Nat → Nat → State) (e : r = run) :
    let f := fun n : Nat => (r 500 n).2.1 + (r 500 n).2.2
    let A := fun n : Nat =>
      f (n + 1) ≤ f n + 287 ∧ f n ≤ f (n + 1) + 287
    (∀ n : Nat, 223233 ≤ n → n ≤ 225280 →
      (r 500 n).1 = 1 ∧ (r 500 (n + 1)).1 = 1 ∧ A n) ∧
    f 224375 = f 224376 + 287 ∧
    f 224374 = f 224373 + 287 ∧
    ((List.range 2048).filter
      (fun i => f (223233 + i) == f (223233 + i + 1))).length = 978 := by
  subst r
  have hv := checked_sound allBlocks (by decide)
  refine ⟨?_, sharp_1, sharp_2, hv.2⟩
  intro n hn hn'
  have hu : n < 225281 := Nat.lt_succ_of_le hn'
  exact hv.1 n hn hu

end CertProof

theorem Conjectures.Collatz.AdjacentWindows0109Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let H := fun n : Nat => (run 500 n).2.1 + (run 500 n).2.2; let A := fun n : Nat => H (n+1) ≤ H n + 287 ∧ H n ≤ H (n+1) + 287; (∀ n : Nat, 223233 ≤ n → n ≤ 225280 → (run 500 n).1 = 1 ∧ (run 500 (n+1)).1 = 1 ∧ A n) ∧ H 224375 = H 224376 + 287 ∧ H 224374 = H 224373 + 287 ∧ ((List.range 2048).filter (fun i => H (223233+i) == H (223233+i+1))).length = 978) := by
  intro step run
  exact CertProof.result run rfl
