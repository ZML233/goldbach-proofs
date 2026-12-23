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
  (H (n + 1) ≤ H n + 261 ∧ H n ≤ H (n + 1) + 261)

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
  if x < 4096 ∧ y < 4096 ∧ y ≤ x + 261 ∧ x ≤ y + 261 then
    (if x == y then 1 else 0)
  else 4096

noncomputable def pairAt (n : Nat) : Nat :=
  pairCost (valueAt n) (valueAt (n + 1))

theorem pairAt_ok (n : Nat) (h : pairAt n < 4096) :
    Good n ∧ pairAt n = (if H n == H (n + 1) then 1 else 0) := by
  unfold pairAt pairCost at h ⊢
  by_cases hc :
      valueAt n < 4096 ∧ valueAt (n + 1) < 4096 ∧
      valueAt (n + 1) ≤ valueAt n + 261 ∧
      valueAt n ≤ valueAt (n + 1) + 261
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

theorem allBlocks : Checked 131073 2048 934 := by
  have h0 : Checked 131073 0 0 := emptyCheck 131073
  have h1 : Checked 131073 32 16 := appendCheck h0 131073 16 rfl (by decide +kernel)
  have h2 : Checked 131073 64 28 := appendCheck h1 131105 12 rfl (by decide +kernel)
  have h3 : Checked 131073 96 39 := appendCheck h2 131137 11 rfl (by decide +kernel)
  have h4 : Checked 131073 128 52 := appendCheck h3 131169 13 rfl (by decide +kernel)
  have h5 : Checked 131073 160 64 := appendCheck h4 131201 12 rfl (by decide +kernel)
  have h6 : Checked 131073 192 75 := appendCheck h5 131233 11 rfl (by decide +kernel)
  have h7 : Checked 131073 224 90 := appendCheck h6 131265 15 rfl (by decide +kernel)
  have h8 : Checked 131073 256 105 := appendCheck h7 131297 15 rfl (by decide +kernel)
  have h9 : Checked 131073 288 116 := appendCheck h8 131329 11 rfl (by decide +kernel)
  have h10 : Checked 131073 320 132 := appendCheck h9 131361 16 rfl (by decide +kernel)
  have h11 : Checked 131073 352 145 := appendCheck h10 131393 13 rfl (by decide +kernel)
  have h12 : Checked 131073 384 160 := appendCheck h11 131425 15 rfl (by decide +kernel)
  have h13 : Checked 131073 416 178 := appendCheck h12 131457 18 rfl (by decide +kernel)
  have h14 : Checked 131073 448 194 := appendCheck h13 131489 16 rfl (by decide +kernel)
  have h15 : Checked 131073 480 207 := appendCheck h14 131521 13 rfl (by decide +kernel)
  have h16 : Checked 131073 512 225 := appendCheck h15 131553 18 rfl (by decide +kernel)
  have h17 : Checked 131073 544 238 := appendCheck h16 131585 13 rfl (by decide +kernel)
  have h18 : Checked 131073 576 251 := appendCheck h17 131617 13 rfl (by decide +kernel)
  have h19 : Checked 131073 608 266 := appendCheck h18 131649 15 rfl (by decide +kernel)
  have h20 : Checked 131073 640 284 := appendCheck h19 131681 18 rfl (by decide +kernel)
  have h21 : Checked 131073 672 300 := appendCheck h20 131713 16 rfl (by decide +kernel)
  have h22 : Checked 131073 704 312 := appendCheck h21 131745 12 rfl (by decide +kernel)
  have h23 : Checked 131073 736 329 := appendCheck h22 131777 17 rfl (by decide +kernel)
  have h24 : Checked 131073 768 340 := appendCheck h23 131809 11 rfl (by decide +kernel)
  have h25 : Checked 131073 800 354 := appendCheck h24 131841 14 rfl (by decide +kernel)
  have h26 : Checked 131073 832 369 := appendCheck h25 131873 15 rfl (by decide +kernel)
  have h27 : Checked 131073 864 389 := appendCheck h26 131905 20 rfl (by decide +kernel)
  have h28 : Checked 131073 896 405 := appendCheck h27 131937 16 rfl (by decide +kernel)
  have h29 : Checked 131073 928 417 := appendCheck h28 131969 12 rfl (by decide +kernel)
  have h30 : Checked 131073 960 432 := appendCheck h29 132001 15 rfl (by decide +kernel)
  have h31 : Checked 131073 992 449 := appendCheck h30 132033 17 rfl (by decide +kernel)
  have h32 : Checked 131073 1024 463 := appendCheck h31 132065 14 rfl (by decide +kernel)
  have h33 : Checked 131073 1056 480 := appendCheck h32 132097 17 rfl (by decide +kernel)
  have h34 : Checked 131073 1088 491 := appendCheck h33 132129 11 rfl (by decide +kernel)
  have h35 : Checked 131073 1120 504 := appendCheck h34 132161 13 rfl (by decide +kernel)
  have h36 : Checked 131073 1152 517 := appendCheck h35 132193 13 rfl (by decide +kernel)
  have h37 : Checked 131073 1184 535 := appendCheck h36 132225 18 rfl (by decide +kernel)
  have h38 : Checked 131073 1216 549 := appendCheck h37 132257 14 rfl (by decide +kernel)
  have h39 : Checked 131073 1248 563 := appendCheck h38 132289 14 rfl (by decide +kernel)
  have h40 : Checked 131073 1280 580 := appendCheck h39 132321 17 rfl (by decide +kernel)
  have h41 : Checked 131073 1312 597 := appendCheck h40 132353 17 rfl (by decide +kernel)
  have h42 : Checked 131073 1344 612 := appendCheck h41 132385 15 rfl (by decide +kernel)
  have h43 : Checked 131073 1376 634 := appendCheck h42 132417 22 rfl (by decide +kernel)
  have h44 : Checked 131073 1408 649 := appendCheck h43 132449 15 rfl (by decide +kernel)
  have h45 : Checked 131073 1440 669 := appendCheck h44 132481 20 rfl (by decide +kernel)
  have h46 : Checked 131073 1472 684 := appendCheck h45 132513 15 rfl (by decide +kernel)
  have h47 : Checked 131073 1504 698 := appendCheck h46 132545 14 rfl (by decide +kernel)
  have h48 : Checked 131073 1536 710 := appendCheck h47 132577 12 rfl (by decide +kernel)
  have h49 : Checked 131073 1568 724 := appendCheck h48 132609 14 rfl (by decide +kernel)
  have h50 : Checked 131073 1600 737 := appendCheck h49 132641 13 rfl (by decide +kernel)
  have h51 : Checked 131073 1632 751 := appendCheck h50 132673 14 rfl (by decide +kernel)
  have h52 : Checked 131073 1664 766 := appendCheck h51 132705 15 rfl (by decide +kernel)
  have h53 : Checked 131073 1696 781 := appendCheck h52 132737 15 rfl (by decide +kernel)
  have h54 : Checked 131073 1728 795 := appendCheck h53 132769 14 rfl (by decide +kernel)
  have h55 : Checked 131073 1760 808 := appendCheck h54 132801 13 rfl (by decide +kernel)
  have h56 : Checked 131073 1792 820 := appendCheck h55 132833 12 rfl (by decide +kernel)
  have h57 : Checked 131073 1824 833 := appendCheck h56 132865 13 rfl (by decide +kernel)
  have h58 : Checked 131073 1856 846 := appendCheck h57 132897 13 rfl (by decide +kernel)
  have h59 : Checked 131073 1888 858 := appendCheck h58 132929 12 rfl (by decide +kernel)
  have h60 : Checked 131073 1920 873 := appendCheck h59 132961 15 rfl (by decide +kernel)
  have h61 : Checked 131073 1952 888 := appendCheck h60 132993 15 rfl (by decide +kernel)
  have h62 : Checked 131073 1984 903 := appendCheck h61 133025 15 rfl (by decide +kernel)
  have h63 : Checked 131073 2016 919 := appendCheck h62 133057 16 rfl (by decide +kernel)
  have h64 : Checked 131073 2048 934 := appendCheck h63 133089 15 rfl (by decide +kernel)
  exact h64

theorem sharp (i j d : Nat)
    (h : valueAt i < 4096 ∧ valueAt j < 4096 ∧
      valueAt i = valueAt j + d) :
    H i = H j + d := by
  rw [(valueAt_ok i h.1).2, (valueAt_ok j h.2.1).2]
  exact h.2.2

theorem sharp_1 : H 132961 = H 132962 + 261 := by
  exact sharp 132961 132962 261 (by decide +kernel)

theorem sharp_2 : H 132961 = H 132960 + 261 := by
  exact sharp 132961 132960 261 (by decide +kernel)

theorem result (r : Nat → Nat → State) (e : r = run) :
    let f := fun n : Nat => (r 500 n).2.1 + (r 500 n).2.2
    let A := fun n : Nat =>
      f (n + 1) ≤ f n + 261 ∧ f n ≤ f (n + 1) + 261
    (∀ n : Nat, 131073 ≤ n → n ≤ 133120 →
      (r 500 n).1 = 1 ∧ (r 500 (n + 1)).1 = 1 ∧ A n) ∧
    f 132961 = f 132962 + 261 ∧
    f 132961 = f 132960 + 261 ∧
    ((List.range 2048).filter
      (fun i => f (131073 + i) == f (131073 + i + 1))).length = 934 := by
  subst r
  have hv := checked_sound allBlocks (by decide)
  refine ⟨?_, sharp_1, sharp_2, hv.2⟩
  intro n hn hn'
  have hu : n < 133121 := Nat.lt_succ_of_le hn'
  exact hv.1 n hn hu

end CertProof

theorem Conjectures.Collatz.AdjacentWindows0064Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let H := fun n : Nat => (run 500 n).2.1 + (run 500 n).2.2; let A := fun n : Nat => H (n+1) ≤ H n + 261 ∧ H n ≤ H (n+1) + 261; (∀ n : Nat, 131073 ≤ n → n ≤ 133120 → (run 500 n).1 = 1 ∧ (run 500 (n+1)).1 = 1 ∧ A n) ∧ H 132961 = H 132962 + 261 ∧ H 132961 = H 132960 + 261 ∧ ((List.range 2048).filter (fun i => H (131073+i) == H (131073+i+1))).length = 934) := by
  intro step run
  exact CertProof.result run rfl
