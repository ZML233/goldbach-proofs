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
  (H (n + 1) ≤ H n + 300 ∧ H n ≤ H (n + 1) + 300)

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
  if x < 4096 ∧ y < 4096 ∧ y ≤ x + 300 ∧ x ≤ y + 300 then
    (if x == y then 1 else 0)
  else 4096

noncomputable def pairAt (n : Nat) : Nat :=
  pairCost (valueAt n) (valueAt (n + 1))

theorem pairAt_ok (n : Nat) (h : pairAt n < 4096) :
    Good n ∧ pairAt n = (if H n == H (n + 1) then 1 else 0) := by
  unfold pairAt pairCost at h ⊢
  by_cases hc :
      valueAt n < 4096 ∧ valueAt (n + 1) < 4096 ∧
      valueAt (n + 1) ≤ valueAt n + 300 ∧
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

theorem allBlocks : Checked 163841 2048 929 := by
  have h0 : Checked 163841 0 0 := emptyCheck 163841
  have h1 : Checked 163841 32 21 := appendCheck h0 163841 21 rfl (by decide +kernel)
  have h2 : Checked 163841 64 34 := appendCheck h1 163873 13 rfl (by decide +kernel)
  have h3 : Checked 163841 96 45 := appendCheck h2 163905 11 rfl (by decide +kernel)
  have h4 : Checked 163841 128 57 := appendCheck h3 163937 12 rfl (by decide +kernel)
  have h5 : Checked 163841 160 69 := appendCheck h4 163969 12 rfl (by decide +kernel)
  have h6 : Checked 163841 192 80 := appendCheck h5 164001 11 rfl (by decide +kernel)
  have h7 : Checked 163841 224 94 := appendCheck h6 164033 14 rfl (by decide +kernel)
  have h8 : Checked 163841 256 108 := appendCheck h7 164065 14 rfl (by decide +kernel)
  have h9 : Checked 163841 288 121 := appendCheck h8 164097 13 rfl (by decide +kernel)
  have h10 : Checked 163841 320 140 := appendCheck h9 164129 19 rfl (by decide +kernel)
  have h11 : Checked 163841 352 153 := appendCheck h10 164161 13 rfl (by decide +kernel)
  have h12 : Checked 163841 384 170 := appendCheck h11 164193 17 rfl (by decide +kernel)
  have h13 : Checked 163841 416 183 := appendCheck h12 164225 13 rfl (by decide +kernel)
  have h14 : Checked 163841 448 199 := appendCheck h13 164257 16 rfl (by decide +kernel)
  have h15 : Checked 163841 480 212 := appendCheck h14 164289 13 rfl (by decide +kernel)
  have h16 : Checked 163841 512 224 := appendCheck h15 164321 12 rfl (by decide +kernel)
  have h17 : Checked 163841 544 241 := appendCheck h16 164353 17 rfl (by decide +kernel)
  have h18 : Checked 163841 576 253 := appendCheck h17 164385 12 rfl (by decide +kernel)
  have h19 : Checked 163841 608 269 := appendCheck h18 164417 16 rfl (by decide +kernel)
  have h20 : Checked 163841 640 285 := appendCheck h19 164449 16 rfl (by decide +kernel)
  have h21 : Checked 163841 672 297 := appendCheck h20 164481 12 rfl (by decide +kernel)
  have h22 : Checked 163841 704 311 := appendCheck h21 164513 14 rfl (by decide +kernel)
  have h23 : Checked 163841 736 323 := appendCheck h22 164545 12 rfl (by decide +kernel)
  have h24 : Checked 163841 768 334 := appendCheck h23 164577 11 rfl (by decide +kernel)
  have h25 : Checked 163841 800 348 := appendCheck h24 164609 14 rfl (by decide +kernel)
  have h26 : Checked 163841 832 362 := appendCheck h25 164641 14 rfl (by decide +kernel)
  have h27 : Checked 163841 864 378 := appendCheck h26 164673 16 rfl (by decide +kernel)
  have h28 : Checked 163841 896 393 := appendCheck h27 164705 15 rfl (by decide +kernel)
  have h29 : Checked 163841 928 406 := appendCheck h28 164737 13 rfl (by decide +kernel)
  have h30 : Checked 163841 960 421 := appendCheck h29 164769 15 rfl (by decide +kernel)
  have h31 : Checked 163841 992 439 := appendCheck h30 164801 18 rfl (by decide +kernel)
  have h32 : Checked 163841 1024 460 := appendCheck h31 164833 21 rfl (by decide +kernel)
  have h33 : Checked 163841 1056 476 := appendCheck h32 164865 16 rfl (by decide +kernel)
  have h34 : Checked 163841 1088 490 := appendCheck h33 164897 14 rfl (by decide +kernel)
  have h35 : Checked 163841 1120 502 := appendCheck h34 164929 12 rfl (by decide +kernel)
  have h36 : Checked 163841 1152 515 := appendCheck h35 164961 13 rfl (by decide +kernel)
  have h37 : Checked 163841 1184 531 := appendCheck h36 164993 16 rfl (by decide +kernel)
  have h38 : Checked 163841 1216 544 := appendCheck h37 165025 13 rfl (by decide +kernel)
  have h39 : Checked 163841 1248 570 := appendCheck h38 165057 26 rfl (by decide +kernel)
  have h40 : Checked 163841 1280 581 := appendCheck h39 165089 11 rfl (by decide +kernel)
  have h41 : Checked 163841 1312 597 := appendCheck h40 165121 16 rfl (by decide +kernel)
  have h42 : Checked 163841 1344 614 := appendCheck h41 165153 17 rfl (by decide +kernel)
  have h43 : Checked 163841 1376 624 := appendCheck h42 165185 10 rfl (by decide +kernel)
  have h44 : Checked 163841 1408 638 := appendCheck h43 165217 14 rfl (by decide +kernel)
  have h45 : Checked 163841 1440 651 := appendCheck h44 165249 13 rfl (by decide +kernel)
  have h46 : Checked 163841 1472 664 := appendCheck h45 165281 13 rfl (by decide +kernel)
  have h47 : Checked 163841 1504 678 := appendCheck h46 165313 14 rfl (by decide +kernel)
  have h48 : Checked 163841 1536 693 := appendCheck h47 165345 15 rfl (by decide +kernel)
  have h49 : Checked 163841 1568 706 := appendCheck h48 165377 13 rfl (by decide +kernel)
  have h50 : Checked 163841 1600 720 := appendCheck h49 165409 14 rfl (by decide +kernel)
  have h51 : Checked 163841 1632 738 := appendCheck h50 165441 18 rfl (by decide +kernel)
  have h52 : Checked 163841 1664 751 := appendCheck h51 165473 13 rfl (by decide +kernel)
  have h53 : Checked 163841 1696 769 := appendCheck h52 165505 18 rfl (by decide +kernel)
  have h54 : Checked 163841 1728 782 := appendCheck h53 165537 13 rfl (by decide +kernel)
  have h55 : Checked 163841 1760 796 := appendCheck h54 165569 14 rfl (by decide +kernel)
  have h56 : Checked 163841 1792 808 := appendCheck h55 165601 12 rfl (by decide +kernel)
  have h57 : Checked 163841 1824 819 := appendCheck h56 165633 11 rfl (by decide +kernel)
  have h58 : Checked 163841 1856 836 := appendCheck h57 165665 17 rfl (by decide +kernel)
  have h59 : Checked 163841 1888 849 := appendCheck h58 165697 13 rfl (by decide +kernel)
  have h60 : Checked 163841 1920 865 := appendCheck h59 165729 16 rfl (by decide +kernel)
  have h61 : Checked 163841 1952 882 := appendCheck h60 165761 17 rfl (by decide +kernel)
  have h62 : Checked 163841 1984 900 := appendCheck h61 165793 18 rfl (by decide +kernel)
  have h63 : Checked 163841 2016 914 := appendCheck h62 165825 14 rfl (by decide +kernel)
  have h64 : Checked 163841 2048 929 := appendCheck h63 165857 15 rfl (by decide +kernel)
  exact h64

theorem sharp (i j d : Nat)
    (h : valueAt i < 4096 ∧ valueAt j < 4096 ∧
      valueAt i = valueAt j + d) :
    H i = H j + d := by
  rw [(valueAt_ok i h.1).2, (valueAt_ok j h.2.1).2]
  exact h.2.2

theorem sharp_1 : H 164521 = H 164522 + 300 := by
  exact sharp 164521 164522 300 (by decide +kernel)

theorem sharp_2 : H 164521 = H 164520 + 300 := by
  exact sharp 164521 164520 300 (by decide +kernel)

theorem result (r : Nat → Nat → State) (e : r = run) :
    let f := fun n : Nat => (r 500 n).2.1 + (r 500 n).2.2
    let A := fun n : Nat =>
      f (n + 1) ≤ f n + 300 ∧ f n ≤ f (n + 1) + 300
    (∀ n : Nat, 163841 ≤ n → n ≤ 165888 →
      (r 500 n).1 = 1 ∧ (r 500 (n + 1)).1 = 1 ∧ A n) ∧
    f 164521 = f 164522 + 300 ∧
    f 164521 = f 164520 + 300 ∧
    ((List.range 2048).filter
      (fun i => f (163841 + i) == f (163841 + i + 1))).length = 929 := by
  subst r
  have hv := checked_sound allBlocks (by decide)
  refine ⟨?_, sharp_1, sharp_2, hv.2⟩
  intro n hn hn'
  have hu : n < 165889 := Nat.lt_succ_of_le hn'
  exact hv.1 n hn hu

end CertProof

theorem Conjectures.Collatz.AdjacentWindows0080Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let H := fun n : Nat => (run 500 n).2.1 + (run 500 n).2.2; let A := fun n : Nat => H (n+1) ≤ H n + 300 ∧ H n ≤ H (n+1) + 300; (∀ n : Nat, 163841 ≤ n → n ≤ 165888 → (run 500 n).1 = 1 ∧ (run 500 (n+1)).1 = 1 ∧ A n) ∧ H 164521 = H 164522 + 300 ∧ H 164521 = H 164520 + 300 ∧ ((List.range 2048).filter (fun i => H (163841+i) == H (163841+i+1))).length = 929) := by
  intro step run
  exact CertProof.result run rfl
