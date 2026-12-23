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
  (H (n + 1) ≤ H n + 292 ∧ H n ≤ H (n + 1) + 300)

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
  if x < 4096 ∧ y < 4096 ∧ y ≤ x + 292 ∧ x ≤ y + 300 then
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
      valueAt n ≤ valueAt (n + 1) + 300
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

theorem allBlocks : Checked 227329 2048 972 := by
  have h0 : Checked 227329 0 0 := emptyCheck 227329
  have h1 : Checked 227329 32 12 := appendCheck h0 227329 12 rfl (by decide +kernel)
  have h2 : Checked 227329 64 28 := appendCheck h1 227361 16 rfl (by decide +kernel)
  have h3 : Checked 227329 96 43 := appendCheck h2 227393 15 rfl (by decide +kernel)
  have h4 : Checked 227329 128 55 := appendCheck h3 227425 12 rfl (by decide +kernel)
  have h5 : Checked 227329 160 70 := appendCheck h4 227457 15 rfl (by decide +kernel)
  have h6 : Checked 227329 192 88 := appendCheck h5 227489 18 rfl (by decide +kernel)
  have h7 : Checked 227329 224 105 := appendCheck h6 227521 17 rfl (by decide +kernel)
  have h8 : Checked 227329 256 119 := appendCheck h7 227553 14 rfl (by decide +kernel)
  have h9 : Checked 227329 288 130 := appendCheck h8 227585 11 rfl (by decide +kernel)
  have h10 : Checked 227329 320 144 := appendCheck h9 227617 14 rfl (by decide +kernel)
  have h11 : Checked 227329 352 159 := appendCheck h10 227649 15 rfl (by decide +kernel)
  have h12 : Checked 227329 384 172 := appendCheck h11 227681 13 rfl (by decide +kernel)
  have h13 : Checked 227329 416 186 := appendCheck h12 227713 14 rfl (by decide +kernel)
  have h14 : Checked 227329 448 206 := appendCheck h13 227745 20 rfl (by decide +kernel)
  have h15 : Checked 227329 480 224 := appendCheck h14 227777 18 rfl (by decide +kernel)
  have h16 : Checked 227329 512 240 := appendCheck h15 227809 16 rfl (by decide +kernel)
  have h17 : Checked 227329 544 253 := appendCheck h16 227841 13 rfl (by decide +kernel)
  have h18 : Checked 227329 576 269 := appendCheck h17 227873 16 rfl (by decide +kernel)
  have h19 : Checked 227329 608 287 := appendCheck h18 227905 18 rfl (by decide +kernel)
  have h20 : Checked 227329 640 301 := appendCheck h19 227937 14 rfl (by decide +kernel)
  have h21 : Checked 227329 672 315 := appendCheck h20 227969 14 rfl (by decide +kernel)
  have h22 : Checked 227329 704 328 := appendCheck h21 228001 13 rfl (by decide +kernel)
  have h23 : Checked 227329 736 341 := appendCheck h22 228033 13 rfl (by decide +kernel)
  have h24 : Checked 227329 768 357 := appendCheck h23 228065 16 rfl (by decide +kernel)
  have h25 : Checked 227329 800 369 := appendCheck h24 228097 12 rfl (by decide +kernel)
  have h26 : Checked 227329 832 384 := appendCheck h25 228129 15 rfl (by decide +kernel)
  have h27 : Checked 227329 864 399 := appendCheck h26 228161 15 rfl (by decide +kernel)
  have h28 : Checked 227329 896 416 := appendCheck h27 228193 17 rfl (by decide +kernel)
  have h29 : Checked 227329 928 430 := appendCheck h28 228225 14 rfl (by decide +kernel)
  have h30 : Checked 227329 960 445 := appendCheck h29 228257 15 rfl (by decide +kernel)
  have h31 : Checked 227329 992 471 := appendCheck h30 228289 26 rfl (by decide +kernel)
  have h32 : Checked 227329 1024 492 := appendCheck h31 228321 21 rfl (by decide +kernel)
  have h33 : Checked 227329 1056 505 := appendCheck h32 228353 13 rfl (by decide +kernel)
  have h34 : Checked 227329 1088 518 := appendCheck h33 228385 13 rfl (by decide +kernel)
  have h35 : Checked 227329 1120 530 := appendCheck h34 228417 12 rfl (by decide +kernel)
  have h36 : Checked 227329 1152 547 := appendCheck h35 228449 17 rfl (by decide +kernel)
  have h37 : Checked 227329 1184 563 := appendCheck h36 228481 16 rfl (by decide +kernel)
  have h38 : Checked 227329 1216 575 := appendCheck h37 228513 12 rfl (by decide +kernel)
  have h39 : Checked 227329 1248 589 := appendCheck h38 228545 14 rfl (by decide +kernel)
  have h40 : Checked 227329 1280 602 := appendCheck h39 228577 13 rfl (by decide +kernel)
  have h41 : Checked 227329 1312 616 := appendCheck h40 228609 14 rfl (by decide +kernel)
  have h42 : Checked 227329 1344 629 := appendCheck h41 228641 13 rfl (by decide +kernel)
  have h43 : Checked 227329 1376 644 := appendCheck h42 228673 15 rfl (by decide +kernel)
  have h44 : Checked 227329 1408 656 := appendCheck h43 228705 12 rfl (by decide +kernel)
  have h45 : Checked 227329 1440 667 := appendCheck h44 228737 11 rfl (by decide +kernel)
  have h46 : Checked 227329 1472 684 := appendCheck h45 228769 17 rfl (by decide +kernel)
  have h47 : Checked 227329 1504 698 := appendCheck h46 228801 14 rfl (by decide +kernel)
  have h48 : Checked 227329 1536 717 := appendCheck h47 228833 19 rfl (by decide +kernel)
  have h49 : Checked 227329 1568 739 := appendCheck h48 228865 22 rfl (by decide +kernel)
  have h50 : Checked 227329 1600 753 := appendCheck h49 228897 14 rfl (by decide +kernel)
  have h51 : Checked 227329 1632 769 := appendCheck h50 228929 16 rfl (by decide +kernel)
  have h52 : Checked 227329 1664 787 := appendCheck h51 228961 18 rfl (by decide +kernel)
  have h53 : Checked 227329 1696 802 := appendCheck h52 228993 15 rfl (by decide +kernel)
  have h54 : Checked 227329 1728 816 := appendCheck h53 229025 14 rfl (by decide +kernel)
  have h55 : Checked 227329 1760 830 := appendCheck h54 229057 14 rfl (by decide +kernel)
  have h56 : Checked 227329 1792 843 := appendCheck h55 229089 13 rfl (by decide +kernel)
  have h57 : Checked 227329 1824 855 := appendCheck h56 229121 12 rfl (by decide +kernel)
  have h58 : Checked 227329 1856 870 := appendCheck h57 229153 15 rfl (by decide +kernel)
  have h59 : Checked 227329 1888 887 := appendCheck h58 229185 17 rfl (by decide +kernel)
  have h60 : Checked 227329 1920 902 := appendCheck h59 229217 15 rfl (by decide +kernel)
  have h61 : Checked 227329 1952 919 := appendCheck h60 229249 17 rfl (by decide +kernel)
  have h62 : Checked 227329 1984 936 := appendCheck h61 229281 17 rfl (by decide +kernel)
  have h63 : Checked 227329 2016 954 := appendCheck h62 229313 18 rfl (by decide +kernel)
  have h64 : Checked 227329 2048 972 := appendCheck h63 229345 18 rfl (by decide +kernel)
  exact h64

theorem sharp (i j d : Nat)
    (h : valueAt i < 4096 ∧ valueAt j < 4096 ∧
      valueAt i = valueAt j + d) :
    H i = H j + d := by
  rw [(valueAt_ok i h.1).2, (valueAt_ok j h.2.1).2]
  exact h.2.2

theorem sharp_1 : H 228399 = H 228400 + 300 := by
  exact sharp 228399 228400 300 (by decide +kernel)

theorem sharp_2 : H 228399 = H 228398 + 292 := by
  exact sharp 228399 228398 292 (by decide +kernel)

theorem result (r : Nat → Nat → State) (e : r = run) :
    let f := fun n : Nat => (r 500 n).2.1 + (r 500 n).2.2
    let A := fun n : Nat =>
      f (n + 1) ≤ f n + 292 ∧ f n ≤ f (n + 1) + 300
    (∀ n : Nat, 227329 ≤ n → n ≤ 229376 →
      (r 500 n).1 = 1 ∧ (r 500 (n + 1)).1 = 1 ∧ A n) ∧
    f 228399 = f 228400 + 300 ∧
    f 228399 = f 228398 + 292 ∧
    ((List.range 2048).filter
      (fun i => f (227329 + i) == f (227329 + i + 1))).length = 972 := by
  subst r
  have hv := checked_sound allBlocks (by decide)
  refine ⟨?_, sharp_1, sharp_2, hv.2⟩
  intro n hn hn'
  have hu : n < 229377 := Nat.lt_succ_of_le hn'
  exact hv.1 n hn hu

end CertProof

theorem Conjectures.Collatz.AdjacentWindows0111Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let H := fun n : Nat => (run 500 n).2.1 + (run 500 n).2.2; let A := fun n : Nat => H (n+1) ≤ H n + 292 ∧ H n ≤ H (n+1) + 300; (∀ n : Nat, 227329 ≤ n → n ≤ 229376 → (run 500 n).1 = 1 ∧ (run 500 (n+1)).1 = 1 ∧ A n) ∧ H 228399 = H 228400 + 300 ∧ H 228399 = H 228398 + 292 ∧ ((List.range 2048).filter (fun i => H (227329+i) == H (227329+i+1))).length = 972) := by
  intro step run
  exact CertProof.result run rfl
