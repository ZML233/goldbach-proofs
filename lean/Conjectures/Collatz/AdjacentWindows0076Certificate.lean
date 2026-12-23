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
  (H (n + 1) ≤ H n + 318 ∧ H n ≤ H (n + 1) + 336)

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
  if x < 4096 ∧ y < 4096 ∧ y ≤ x + 318 ∧ x ≤ y + 336 then
    (if x == y then 1 else 0)
  else 4096

noncomputable def pairAt (n : Nat) : Nat :=
  pairCost (valueAt n) (valueAt (n + 1))

theorem pairAt_ok (n : Nat) (h : pairAt n < 4096) :
    Good n ∧ pairAt n = (if H n == H (n + 1) then 1 else 0) := by
  unfold pairAt pairCost at h ⊢
  by_cases hc :
      valueAt n < 4096 ∧ valueAt (n + 1) < 4096 ∧
      valueAt (n + 1) ≤ valueAt n + 318 ∧
      valueAt n ≤ valueAt (n + 1) + 336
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

theorem allBlocks : Checked 155649 2048 935 := by
  have h0 : Checked 155649 0 0 := emptyCheck 155649
  have h1 : Checked 155649 32 12 := appendCheck h0 155649 12 rfl (by decide +kernel)
  have h2 : Checked 155649 64 29 := appendCheck h1 155681 17 rfl (by decide +kernel)
  have h3 : Checked 155649 96 41 := appendCheck h2 155713 12 rfl (by decide +kernel)
  have h4 : Checked 155649 128 56 := appendCheck h3 155745 15 rfl (by decide +kernel)
  have h5 : Checked 155649 160 69 := appendCheck h4 155777 13 rfl (by decide +kernel)
  have h6 : Checked 155649 192 83 := appendCheck h5 155809 14 rfl (by decide +kernel)
  have h7 : Checked 155649 224 99 := appendCheck h6 155841 16 rfl (by decide +kernel)
  have h8 : Checked 155649 256 110 := appendCheck h7 155873 11 rfl (by decide +kernel)
  have h9 : Checked 155649 288 124 := appendCheck h8 155905 14 rfl (by decide +kernel)
  have h10 : Checked 155649 320 140 := appendCheck h9 155937 16 rfl (by decide +kernel)
  have h11 : Checked 155649 352 152 := appendCheck h10 155969 12 rfl (by decide +kernel)
  have h12 : Checked 155649 384 165 := appendCheck h11 156001 13 rfl (by decide +kernel)
  have h13 : Checked 155649 416 183 := appendCheck h12 156033 18 rfl (by decide +kernel)
  have h14 : Checked 155649 448 201 := appendCheck h13 156065 18 rfl (by decide +kernel)
  have h15 : Checked 155649 480 219 := appendCheck h14 156097 18 rfl (by decide +kernel)
  have h16 : Checked 155649 512 230 := appendCheck h15 156129 11 rfl (by decide +kernel)
  have h17 : Checked 155649 544 242 := appendCheck h16 156161 12 rfl (by decide +kernel)
  have h18 : Checked 155649 576 254 := appendCheck h17 156193 12 rfl (by decide +kernel)
  have h19 : Checked 155649 608 268 := appendCheck h18 156225 14 rfl (by decide +kernel)
  have h20 : Checked 155649 640 284 := appendCheck h19 156257 16 rfl (by decide +kernel)
  have h21 : Checked 155649 672 297 := appendCheck h20 156289 13 rfl (by decide +kernel)
  have h22 : Checked 155649 704 310 := appendCheck h21 156321 13 rfl (by decide +kernel)
  have h23 : Checked 155649 736 324 := appendCheck h22 156353 14 rfl (by decide +kernel)
  have h24 : Checked 155649 768 335 := appendCheck h23 156385 11 rfl (by decide +kernel)
  have h25 : Checked 155649 800 347 := appendCheck h24 156417 12 rfl (by decide +kernel)
  have h26 : Checked 155649 832 362 := appendCheck h25 156449 15 rfl (by decide +kernel)
  have h27 : Checked 155649 864 381 := appendCheck h26 156481 19 rfl (by decide +kernel)
  have h28 : Checked 155649 896 398 := appendCheck h27 156513 17 rfl (by decide +kernel)
  have h29 : Checked 155649 928 412 := appendCheck h28 156545 14 rfl (by decide +kernel)
  have h30 : Checked 155649 960 429 := appendCheck h29 156577 17 rfl (by decide +kernel)
  have h31 : Checked 155649 992 440 := appendCheck h30 156609 11 rfl (by decide +kernel)
  have h32 : Checked 155649 1024 457 := appendCheck h31 156641 17 rfl (by decide +kernel)
  have h33 : Checked 155649 1056 474 := appendCheck h32 156673 17 rfl (by decide +kernel)
  have h34 : Checked 155649 1088 488 := appendCheck h33 156705 14 rfl (by decide +kernel)
  have h35 : Checked 155649 1120 500 := appendCheck h34 156737 12 rfl (by decide +kernel)
  have h36 : Checked 155649 1152 514 := appendCheck h35 156769 14 rfl (by decide +kernel)
  have h37 : Checked 155649 1184 528 := appendCheck h36 156801 14 rfl (by decide +kernel)
  have h38 : Checked 155649 1216 542 := appendCheck h37 156833 14 rfl (by decide +kernel)
  have h39 : Checked 155649 1248 559 := appendCheck h38 156865 17 rfl (by decide +kernel)
  have h40 : Checked 155649 1280 575 := appendCheck h39 156897 16 rfl (by decide +kernel)
  have h41 : Checked 155649 1312 591 := appendCheck h40 156929 16 rfl (by decide +kernel)
  have h42 : Checked 155649 1344 604 := appendCheck h41 156961 13 rfl (by decide +kernel)
  have h43 : Checked 155649 1376 620 := appendCheck h42 156993 16 rfl (by decide +kernel)
  have h44 : Checked 155649 1408 638 := appendCheck h43 157025 18 rfl (by decide +kernel)
  have h45 : Checked 155649 1440 650 := appendCheck h44 157057 12 rfl (by decide +kernel)
  have h46 : Checked 155649 1472 662 := appendCheck h45 157089 12 rfl (by decide +kernel)
  have h47 : Checked 155649 1504 676 := appendCheck h46 157121 14 rfl (by decide +kernel)
  have h48 : Checked 155649 1536 691 := appendCheck h47 157153 15 rfl (by decide +kernel)
  have h49 : Checked 155649 1568 703 := appendCheck h48 157185 12 rfl (by decide +kernel)
  have h50 : Checked 155649 1600 716 := appendCheck h49 157217 13 rfl (by decide +kernel)
  have h51 : Checked 155649 1632 732 := appendCheck h50 157249 16 rfl (by decide +kernel)
  have h52 : Checked 155649 1664 752 := appendCheck h51 157281 20 rfl (by decide +kernel)
  have h53 : Checked 155649 1696 771 := appendCheck h52 157313 19 rfl (by decide +kernel)
  have h54 : Checked 155649 1728 784 := appendCheck h53 157345 13 rfl (by decide +kernel)
  have h55 : Checked 155649 1760 802 := appendCheck h54 157377 18 rfl (by decide +kernel)
  have h56 : Checked 155649 1792 813 := appendCheck h55 157409 11 rfl (by decide +kernel)
  have h57 : Checked 155649 1824 824 := appendCheck h56 157441 11 rfl (by decide +kernel)
  have h58 : Checked 155649 1856 842 := appendCheck h57 157473 18 rfl (by decide +kernel)
  have h59 : Checked 155649 1888 853 := appendCheck h58 157505 11 rfl (by decide +kernel)
  have h60 : Checked 155649 1920 869 := appendCheck h59 157537 16 rfl (by decide +kernel)
  have h61 : Checked 155649 1952 892 := appendCheck h60 157569 23 rfl (by decide +kernel)
  have h62 : Checked 155649 1984 909 := appendCheck h61 157601 17 rfl (by decide +kernel)
  have h63 : Checked 155649 2016 923 := appendCheck h62 157633 14 rfl (by decide +kernel)
  have h64 : Checked 155649 2048 935 := appendCheck h63 157665 12 rfl (by decide +kernel)
  exact h64

theorem sharp (i j d : Nat)
    (h : valueAt i < 4096 ∧ valueAt j < 4096 ∧
      valueAt i = valueAt j + d) :
    H i = H j + d := by
  rw [(valueAt_ok i h.1).2, (valueAt_ok j h.2.1).2]
  exact h.2.2

theorem sharp_1 : H 156159 = H 156160 + 336 := by
  exact sharp 156159 156160 336 (by decide +kernel)

theorem sharp_2 : H 156159 = H 156158 + 318 := by
  exact sharp 156159 156158 318 (by decide +kernel)

theorem result (r : Nat → Nat → State) (e : r = run) :
    let f := fun n : Nat => (r 500 n).2.1 + (r 500 n).2.2
    let A := fun n : Nat =>
      f (n + 1) ≤ f n + 318 ∧ f n ≤ f (n + 1) + 336
    (∀ n : Nat, 155649 ≤ n → n ≤ 157696 →
      (r 500 n).1 = 1 ∧ (r 500 (n + 1)).1 = 1 ∧ A n) ∧
    f 156159 = f 156160 + 336 ∧
    f 156159 = f 156158 + 318 ∧
    ((List.range 2048).filter
      (fun i => f (155649 + i) == f (155649 + i + 1))).length = 935 := by
  subst r
  have hv := checked_sound allBlocks (by decide)
  refine ⟨?_, sharp_1, sharp_2, hv.2⟩
  intro n hn hn'
  have hu : n < 157697 := Nat.lt_succ_of_le hn'
  exact hv.1 n hn hu

end CertProof

theorem Conjectures.Collatz.AdjacentWindows0076Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let H := fun n : Nat => (run 500 n).2.1 + (run 500 n).2.2; let A := fun n : Nat => H (n+1) ≤ H n + 318 ∧ H n ≤ H (n+1) + 336; (∀ n : Nat, 155649 ≤ n → n ≤ 157696 → (run 500 n).1 = 1 ∧ (run 500 (n+1)).1 = 1 ∧ A n) ∧ H 156159 = H 156160 + 336 ∧ H 156159 = H 156158 + 318 ∧ ((List.range 2048).filter (fun i => H (155649+i) == H (155649+i+1))).length = 935) := by
  intro step run
  exact CertProof.result run rfl
