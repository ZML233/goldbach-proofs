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

theorem allBlocks : Checked 165889 2048 1000 := by
  have h0 : Checked 165889 0 0 := emptyCheck 165889
  have h1 : Checked 165889 32 23 := appendCheck h0 165889 23 rfl (by decide +kernel)
  have h2 : Checked 165889 64 36 := appendCheck h1 165921 13 rfl (by decide +kernel)
  have h3 : Checked 165889 96 54 := appendCheck h2 165953 18 rfl (by decide +kernel)
  have h4 : Checked 165889 128 70 := appendCheck h3 165985 16 rfl (by decide +kernel)
  have h5 : Checked 165889 160 85 := appendCheck h4 166017 15 rfl (by decide +kernel)
  have h6 : Checked 165889 192 97 := appendCheck h5 166049 12 rfl (by decide +kernel)
  have h7 : Checked 165889 224 114 := appendCheck h6 166081 17 rfl (by decide +kernel)
  have h8 : Checked 165889 256 125 := appendCheck h7 166113 11 rfl (by decide +kernel)
  have h9 : Checked 165889 288 136 := appendCheck h8 166145 11 rfl (by decide +kernel)
  have h10 : Checked 165889 320 153 := appendCheck h9 166177 17 rfl (by decide +kernel)
  have h11 : Checked 165889 352 173 := appendCheck h10 166209 20 rfl (by decide +kernel)
  have h12 : Checked 165889 384 187 := appendCheck h11 166241 14 rfl (by decide +kernel)
  have h13 : Checked 165889 416 207 := appendCheck h12 166273 20 rfl (by decide +kernel)
  have h14 : Checked 165889 448 224 := appendCheck h13 166305 17 rfl (by decide +kernel)
  have h15 : Checked 165889 480 238 := appendCheck h14 166337 14 rfl (by decide +kernel)
  have h16 : Checked 165889 512 250 := appendCheck h15 166369 12 rfl (by decide +kernel)
  have h17 : Checked 165889 544 275 := appendCheck h16 166401 25 rfl (by decide +kernel)
  have h18 : Checked 165889 576 295 := appendCheck h17 166433 20 rfl (by decide +kernel)
  have h19 : Checked 165889 608 313 := appendCheck h18 166465 18 rfl (by decide +kernel)
  have h20 : Checked 165889 640 327 := appendCheck h19 166497 14 rfl (by decide +kernel)
  have h21 : Checked 165889 672 345 := appendCheck h20 166529 18 rfl (by decide +kernel)
  have h22 : Checked 165889 704 357 := appendCheck h21 166561 12 rfl (by decide +kernel)
  have h23 : Checked 165889 736 372 := appendCheck h22 166593 15 rfl (by decide +kernel)
  have h24 : Checked 165889 768 382 := appendCheck h23 166625 10 rfl (by decide +kernel)
  have h25 : Checked 165889 800 394 := appendCheck h24 166657 12 rfl (by decide +kernel)
  have h26 : Checked 165889 832 412 := appendCheck h25 166689 18 rfl (by decide +kernel)
  have h27 : Checked 165889 864 431 := appendCheck h26 166721 19 rfl (by decide +kernel)
  have h28 : Checked 165889 896 445 := appendCheck h27 166753 14 rfl (by decide +kernel)
  have h29 : Checked 165889 928 462 := appendCheck h28 166785 17 rfl (by decide +kernel)
  have h30 : Checked 165889 960 477 := appendCheck h29 166817 15 rfl (by decide +kernel)
  have h31 : Checked 165889 992 490 := appendCheck h30 166849 13 rfl (by decide +kernel)
  have h32 : Checked 165889 1024 503 := appendCheck h31 166881 13 rfl (by decide +kernel)
  have h33 : Checked 165889 1056 518 := appendCheck h32 166913 15 rfl (by decide +kernel)
  have h34 : Checked 165889 1088 535 := appendCheck h33 166945 17 rfl (by decide +kernel)
  have h35 : Checked 165889 1120 549 := appendCheck h34 166977 14 rfl (by decide +kernel)
  have h36 : Checked 165889 1152 562 := appendCheck h35 167009 13 rfl (by decide +kernel)
  have h37 : Checked 165889 1184 576 := appendCheck h36 167041 14 rfl (by decide +kernel)
  have h38 : Checked 165889 1216 590 := appendCheck h37 167073 14 rfl (by decide +kernel)
  have h39 : Checked 165889 1248 611 := appendCheck h38 167105 21 rfl (by decide +kernel)
  have h40 : Checked 165889 1280 624 := appendCheck h39 167137 13 rfl (by decide +kernel)
  have h41 : Checked 165889 1312 636 := appendCheck h40 167169 12 rfl (by decide +kernel)
  have h42 : Checked 165889 1344 649 := appendCheck h41 167201 13 rfl (by decide +kernel)
  have h43 : Checked 165889 1376 664 := appendCheck h42 167233 15 rfl (by decide +kernel)
  have h44 : Checked 165889 1408 677 := appendCheck h43 167265 13 rfl (by decide +kernel)
  have h45 : Checked 165889 1440 695 := appendCheck h44 167297 18 rfl (by decide +kernel)
  have h46 : Checked 165889 1472 713 := appendCheck h45 167329 18 rfl (by decide +kernel)
  have h47 : Checked 165889 1504 727 := appendCheck h46 167361 14 rfl (by decide +kernel)
  have h48 : Checked 165889 1536 739 := appendCheck h47 167393 12 rfl (by decide +kernel)
  have h49 : Checked 165889 1568 752 := appendCheck h48 167425 13 rfl (by decide +kernel)
  have h50 : Checked 165889 1600 767 := appendCheck h49 167457 15 rfl (by decide +kernel)
  have h51 : Checked 165889 1632 787 := appendCheck h50 167489 20 rfl (by decide +kernel)
  have h52 : Checked 165889 1664 799 := appendCheck h51 167521 12 rfl (by decide +kernel)
  have h53 : Checked 165889 1696 813 := appendCheck h52 167553 14 rfl (by decide +kernel)
  have h54 : Checked 165889 1728 830 := appendCheck h53 167585 17 rfl (by decide +kernel)
  have h55 : Checked 165889 1760 847 := appendCheck h54 167617 17 rfl (by decide +kernel)
  have h56 : Checked 165889 1792 861 := appendCheck h55 167649 14 rfl (by decide +kernel)
  have h57 : Checked 165889 1824 882 := appendCheck h56 167681 21 rfl (by decide +kernel)
  have h58 : Checked 165889 1856 904 := appendCheck h57 167713 22 rfl (by decide +kernel)
  have h59 : Checked 165889 1888 919 := appendCheck h58 167745 15 rfl (by decide +kernel)
  have h60 : Checked 165889 1920 936 := appendCheck h59 167777 17 rfl (by decide +kernel)
  have h61 : Checked 165889 1952 951 := appendCheck h60 167809 15 rfl (by decide +kernel)
  have h62 : Checked 165889 1984 972 := appendCheck h61 167841 21 rfl (by decide +kernel)
  have h63 : Checked 165889 2016 983 := appendCheck h62 167873 11 rfl (by decide +kernel)
  have h64 : Checked 165889 2048 1000 := appendCheck h63 167905 17 rfl (by decide +kernel)
  exact h64

theorem sharp (i j d : Nat)
    (h : valueAt i < 4096 ∧ valueAt j < 4096 ∧
      valueAt i = valueAt j + d) :
    H i = H j + d := by
  rw [(valueAt_ok i h.1).2, (valueAt_ok j h.2.1).2]
  exact h.2.2

theorem sharp_1 : H 166011 = H 166012 + 261 := by
  exact sharp 166011 166012 261 (by decide +kernel)

theorem sharp_2 : H 166011 = H 166010 + 261 := by
  exact sharp 166011 166010 261 (by decide +kernel)

theorem result (r : Nat → Nat → State) (e : r = run) :
    let f := fun n : Nat => (r 500 n).2.1 + (r 500 n).2.2
    let A := fun n : Nat =>
      f (n + 1) ≤ f n + 261 ∧ f n ≤ f (n + 1) + 261
    (∀ n : Nat, 165889 ≤ n → n ≤ 167936 →
      (r 500 n).1 = 1 ∧ (r 500 (n + 1)).1 = 1 ∧ A n) ∧
    f 166011 = f 166012 + 261 ∧
    f 166011 = f 166010 + 261 ∧
    ((List.range 2048).filter
      (fun i => f (165889 + i) == f (165889 + i + 1))).length = 1000 := by
  subst r
  have hv := checked_sound allBlocks (by decide)
  refine ⟨?_, sharp_1, sharp_2, hv.2⟩
  intro n hn hn'
  have hu : n < 167937 := Nat.lt_succ_of_le hn'
  exact hv.1 n hn hu

end CertProof

theorem Conjectures.Collatz.AdjacentWindows0081Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let H := fun n : Nat => (run 500 n).2.1 + (run 500 n).2.2; let A := fun n : Nat => H (n+1) ≤ H n + 261 ∧ H n ≤ H (n+1) + 261; (∀ n : Nat, 165889 ≤ n → n ≤ 167936 → (run 500 n).1 = 1 ∧ (run 500 (n+1)).1 = 1 ∧ A n) ∧ H 166011 = H 166012 + 261 ∧ H 166011 = H 166010 + 261 ∧ ((List.range 2048).filter (fun i => H (165889+i) == H (165889+i+1))).length = 1000) := by
  intro step run
  exact CertProof.result run rfl
