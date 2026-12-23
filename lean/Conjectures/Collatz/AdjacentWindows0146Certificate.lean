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
  (H (n + 1) ≤ H n + 287 ∧ H n ≤ H (n + 1) + 269)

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
  if x < 1024 ∧ y < 1024 ∧ y ≤ x + 287 ∧ x ≤ y + 269 then
    (if x == y then 1 else 0)
  else 1024

noncomputable def pairAt (n : Nat) : Nat :=
  pairCost (valueAt n) (valueAt (n + 1))

theorem pairAt_ok (n : Nat) (h : pairAt n < 1024) :
    Good n ∧ pairAt n = (if H n == H (n + 1) then 1 else 0) := by
  unfold pairAt pairCost at h ⊢
  by_cases hc :
      valueAt n < 1024 ∧ valueAt (n + 1) < 1024 ∧
      valueAt (n + 1) ≤ valueAt n + 287 ∧
      valueAt n ≤ valueAt (n + 1) + 269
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

theorem allBlocks : Checked 299009 2048 979 := by
  have h0 : Checked 299009 0 0 := emptyCheck 299009
  have h1 : Checked 299009 32 16 := appendCheck h0 299009 16 rfl (by decide +kernel)
  have h2 : Checked 299009 64 32 := appendCheck h1 299041 16 rfl (by decide +kernel)
  have h3 : Checked 299009 96 43 := appendCheck h2 299073 11 rfl (by decide +kernel)
  have h4 : Checked 299009 128 59 := appendCheck h3 299105 16 rfl (by decide +kernel)
  have h5 : Checked 299009 160 73 := appendCheck h4 299137 14 rfl (by decide +kernel)
  have h6 : Checked 299009 192 87 := appendCheck h5 299169 14 rfl (by decide +kernel)
  have h7 : Checked 299009 224 106 := appendCheck h6 299201 19 rfl (by decide +kernel)
  have h8 : Checked 299009 256 117 := appendCheck h7 299233 11 rfl (by decide +kernel)
  have h9 : Checked 299009 288 131 := appendCheck h8 299265 14 rfl (by decide +kernel)
  have h10 : Checked 299009 320 156 := appendCheck h9 299297 25 rfl (by decide +kernel)
  have h11 : Checked 299009 352 175 := appendCheck h10 299329 19 rfl (by decide +kernel)
  have h12 : Checked 299009 384 187 := appendCheck h11 299361 12 rfl (by decide +kernel)
  have h13 : Checked 299009 416 205 := appendCheck h12 299393 18 rfl (by decide +kernel)
  have h14 : Checked 299009 448 223 := appendCheck h13 299425 18 rfl (by decide +kernel)
  have h15 : Checked 299009 480 239 := appendCheck h14 299457 16 rfl (by decide +kernel)
  have h16 : Checked 299009 512 250 := appendCheck h15 299489 11 rfl (by decide +kernel)
  have h17 : Checked 299009 544 265 := appendCheck h16 299521 15 rfl (by decide +kernel)
  have h18 : Checked 299009 576 280 := appendCheck h17 299553 15 rfl (by decide +kernel)
  have h19 : Checked 299009 608 296 := appendCheck h18 299585 16 rfl (by decide +kernel)
  have h20 : Checked 299009 640 310 := appendCheck h19 299617 14 rfl (by decide +kernel)
  have h21 : Checked 299009 672 325 := appendCheck h20 299649 15 rfl (by decide +kernel)
  have h22 : Checked 299009 704 337 := appendCheck h21 299681 12 rfl (by decide +kernel)
  have h23 : Checked 299009 736 350 := appendCheck h22 299713 13 rfl (by decide +kernel)
  have h24 : Checked 299009 768 362 := appendCheck h23 299745 12 rfl (by decide +kernel)
  have h25 : Checked 299009 800 374 := appendCheck h24 299777 12 rfl (by decide +kernel)
  have h26 : Checked 299009 832 392 := appendCheck h25 299809 18 rfl (by decide +kernel)
  have h27 : Checked 299009 864 405 := appendCheck h26 299841 13 rfl (by decide +kernel)
  have h28 : Checked 299009 896 420 := appendCheck h27 299873 15 rfl (by decide +kernel)
  have h29 : Checked 299009 928 437 := appendCheck h28 299905 17 rfl (by decide +kernel)
  have h30 : Checked 299009 960 451 := appendCheck h29 299937 14 rfl (by decide +kernel)
  have h31 : Checked 299009 992 464 := appendCheck h30 299969 13 rfl (by decide +kernel)
  have h32 : Checked 299009 1024 479 := appendCheck h31 300001 15 rfl (by decide +kernel)
  have h33 : Checked 299009 1056 494 := appendCheck h32 300033 15 rfl (by decide +kernel)
  have h34 : Checked 299009 1088 507 := appendCheck h33 300065 13 rfl (by decide +kernel)
  have h35 : Checked 299009 1120 526 := appendCheck h34 300097 19 rfl (by decide +kernel)
  have h36 : Checked 299009 1152 539 := appendCheck h35 300129 13 rfl (by decide +kernel)
  have h37 : Checked 299009 1184 559 := appendCheck h36 300161 20 rfl (by decide +kernel)
  have h38 : Checked 299009 1216 574 := appendCheck h37 300193 15 rfl (by decide +kernel)
  have h39 : Checked 299009 1248 590 := appendCheck h38 300225 16 rfl (by decide +kernel)
  have h40 : Checked 299009 1280 604 := appendCheck h39 300257 14 rfl (by decide +kernel)
  have h41 : Checked 299009 1312 616 := appendCheck h40 300289 12 rfl (by decide +kernel)
  have h42 : Checked 299009 1344 634 := appendCheck h41 300321 18 rfl (by decide +kernel)
  have h43 : Checked 299009 1376 651 := appendCheck h42 300353 17 rfl (by decide +kernel)
  have h44 : Checked 299009 1408 666 := appendCheck h43 300385 15 rfl (by decide +kernel)
  have h45 : Checked 299009 1440 681 := appendCheck h44 300417 15 rfl (by decide +kernel)
  have h46 : Checked 299009 1472 698 := appendCheck h45 300449 17 rfl (by decide +kernel)
  have h47 : Checked 299009 1504 717 := appendCheck h46 300481 19 rfl (by decide +kernel)
  have h48 : Checked 299009 1536 731 := appendCheck h47 300513 14 rfl (by decide +kernel)
  have h49 : Checked 299009 1568 742 := appendCheck h48 300545 11 rfl (by decide +kernel)
  have h50 : Checked 299009 1600 756 := appendCheck h49 300577 14 rfl (by decide +kernel)
  have h51 : Checked 299009 1632 774 := appendCheck h50 300609 18 rfl (by decide +kernel)
  have h52 : Checked 299009 1664 790 := appendCheck h51 300641 16 rfl (by decide +kernel)
  have h53 : Checked 299009 1696 806 := appendCheck h52 300673 16 rfl (by decide +kernel)
  have h54 : Checked 299009 1728 825 := appendCheck h53 300705 19 rfl (by decide +kernel)
  have h55 : Checked 299009 1760 838 := appendCheck h54 300737 13 rfl (by decide +kernel)
  have h56 : Checked 299009 1792 852 := appendCheck h55 300769 14 rfl (by decide +kernel)
  have h57 : Checked 299009 1824 867 := appendCheck h56 300801 15 rfl (by decide +kernel)
  have h58 : Checked 299009 1856 880 := appendCheck h57 300833 13 rfl (by decide +kernel)
  have h59 : Checked 299009 1888 893 := appendCheck h58 300865 13 rfl (by decide +kernel)
  have h60 : Checked 299009 1920 910 := appendCheck h59 300897 17 rfl (by decide +kernel)
  have h61 : Checked 299009 1952 928 := appendCheck h60 300929 18 rfl (by decide +kernel)
  have h62 : Checked 299009 1984 944 := appendCheck h61 300961 16 rfl (by decide +kernel)
  have h63 : Checked 299009 2016 960 := appendCheck h62 300993 16 rfl (by decide +kernel)
  have h64 : Checked 299009 2048 979 := appendCheck h63 301025 19 rfl (by decide +kernel)
  exact h64

theorem sharp (i j d : Nat)
    (h : valueAt i < 1024 ∧ valueAt j < 1024 ∧
      valueAt i = valueAt j + d) :
    H i = H j + d := by
  rw [(valueAt_ok i h.1).2, (valueAt_ok j h.2.1).2]
  exact h.2.2

theorem sharp_1 : H 300503 = H 300504 + 269 := by
  exact sharp 300503 300504 269 (by decide +kernel)

theorem sharp_2 : H 299172 = H 299171 + 287 := by
  exact sharp 299172 299171 287 (by decide +kernel)

theorem result (r : Nat → Nat → State) (e : r = run) :
    let f := fun n : Nat => (r 500 n).2.1 + (r 500 n).2.2
    let A := fun n : Nat =>
      f (n + 1) ≤ f n + 287 ∧ f n ≤ f (n + 1) + 269
    (∀ n : Nat, 299009 ≤ n → n ≤ 301056 →
      (r 500 n).1 = 1 ∧ (r 500 (n + 1)).1 = 1 ∧ A n) ∧
    f 300503 = f 300504 + 269 ∧
    f 299172 = f 299171 + 287 ∧
    ((List.range 2048).filter
      (fun i => f (299009 + i) == f (299009 + i + 1))).length = 979 := by
  subst r
  have hv := checked_sound allBlocks (by decide)
  refine ⟨?_, sharp_1, sharp_2, hv.2⟩
  intro n hn hn'
  have hu : n < 301057 := Nat.lt_succ_of_le hn'
  exact hv.1 n hn hu

end CertProof

theorem Conjectures.Collatz.AdjacentWindows0146Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let H := fun n : Nat => (run 500 n).2.1 + (run 500 n).2.2; let A := fun n : Nat => H (n+1) ≤ H n + 287 ∧ H n ≤ H (n+1) + 269; (∀ n : Nat, 299009 ≤ n → n ≤ 301056 → (run 500 n).1 = 1 ∧ (run 500 (n+1)).1 = 1 ∧ A n) ∧ H 300503 = H 300504 + 269 ∧ H 299172 = H 299171 + 287 ∧ ((List.range 2048).filter (fun i => H (299009+i) == H (299009+i+1))).length = 979) := by
  intro step run
  exact CertProof.result run rfl
