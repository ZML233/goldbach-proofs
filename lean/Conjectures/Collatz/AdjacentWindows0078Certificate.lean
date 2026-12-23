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
  (H (n + 1) ≤ H n + 274 ∧ H n ≤ H (n + 1) + 269)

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
  if x < 4096 ∧ y < 4096 ∧ y ≤ x + 274 ∧ x ≤ y + 269 then
    (if x == y then 1 else 0)
  else 4096

noncomputable def pairAt (n : Nat) : Nat :=
  pairCost (valueAt n) (valueAt (n + 1))

theorem pairAt_ok (n : Nat) (h : pairAt n < 4096) :
    Good n ∧ pairAt n = (if H n == H (n + 1) then 1 else 0) := by
  unfold pairAt pairCost at h ⊢
  by_cases hc :
      valueAt n < 4096 ∧ valueAt (n + 1) < 4096 ∧
      valueAt (n + 1) ≤ valueAt n + 274 ∧
      valueAt n ≤ valueAt (n + 1) + 269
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

theorem allBlocks : Checked 159745 2048 964 := by
  have h0 : Checked 159745 0 0 := emptyCheck 159745
  have h1 : Checked 159745 32 11 := appendCheck h0 159745 11 rfl (by decide +kernel)
  have h2 : Checked 159745 64 23 := appendCheck h1 159777 12 rfl (by decide +kernel)
  have h3 : Checked 159745 96 43 := appendCheck h2 159809 20 rfl (by decide +kernel)
  have h4 : Checked 159745 128 59 := appendCheck h3 159841 16 rfl (by decide +kernel)
  have h5 : Checked 159745 160 72 := appendCheck h4 159873 13 rfl (by decide +kernel)
  have h6 : Checked 159745 192 88 := appendCheck h5 159905 16 rfl (by decide +kernel)
  have h7 : Checked 159745 224 107 := appendCheck h6 159937 19 rfl (by decide +kernel)
  have h8 : Checked 159745 256 121 := appendCheck h7 159969 14 rfl (by decide +kernel)
  have h9 : Checked 159745 288 133 := appendCheck h8 160001 12 rfl (by decide +kernel)
  have h10 : Checked 159745 320 149 := appendCheck h9 160033 16 rfl (by decide +kernel)
  have h11 : Checked 159745 352 159 := appendCheck h10 160065 10 rfl (by decide +kernel)
  have h12 : Checked 159745 384 175 := appendCheck h11 160097 16 rfl (by decide +kernel)
  have h13 : Checked 159745 416 194 := appendCheck h12 160129 19 rfl (by decide +kernel)
  have h14 : Checked 159745 448 206 := appendCheck h13 160161 12 rfl (by decide +kernel)
  have h15 : Checked 159745 480 221 := appendCheck h14 160193 15 rfl (by decide +kernel)
  have h16 : Checked 159745 512 233 := appendCheck h15 160225 12 rfl (by decide +kernel)
  have h17 : Checked 159745 544 244 := appendCheck h16 160257 11 rfl (by decide +kernel)
  have h18 : Checked 159745 576 259 := appendCheck h17 160289 15 rfl (by decide +kernel)
  have h19 : Checked 159745 608 275 := appendCheck h18 160321 16 rfl (by decide +kernel)
  have h20 : Checked 159745 640 289 := appendCheck h19 160353 14 rfl (by decide +kernel)
  have h21 : Checked 159745 672 303 := appendCheck h20 160385 14 rfl (by decide +kernel)
  have h22 : Checked 159745 704 319 := appendCheck h21 160417 16 rfl (by decide +kernel)
  have h23 : Checked 159745 736 332 := appendCheck h22 160449 13 rfl (by decide +kernel)
  have h24 : Checked 159745 768 347 := appendCheck h23 160481 15 rfl (by decide +kernel)
  have h25 : Checked 159745 800 359 := appendCheck h24 160513 12 rfl (by decide +kernel)
  have h26 : Checked 159745 832 375 := appendCheck h25 160545 16 rfl (by decide +kernel)
  have h27 : Checked 159745 864 389 := appendCheck h26 160577 14 rfl (by decide +kernel)
  have h28 : Checked 159745 896 407 := appendCheck h27 160609 18 rfl (by decide +kernel)
  have h29 : Checked 159745 928 424 := appendCheck h28 160641 17 rfl (by decide +kernel)
  have h30 : Checked 159745 960 439 := appendCheck h29 160673 15 rfl (by decide +kernel)
  have h31 : Checked 159745 992 455 := appendCheck h30 160705 16 rfl (by decide +kernel)
  have h32 : Checked 159745 1024 471 := appendCheck h31 160737 16 rfl (by decide +kernel)
  have h33 : Checked 159745 1056 484 := appendCheck h32 160769 13 rfl (by decide +kernel)
  have h34 : Checked 159745 1088 500 := appendCheck h33 160801 16 rfl (by decide +kernel)
  have h35 : Checked 159745 1120 517 := appendCheck h34 160833 17 rfl (by decide +kernel)
  have h36 : Checked 159745 1152 531 := appendCheck h35 160865 14 rfl (by decide +kernel)
  have h37 : Checked 159745 1184 549 := appendCheck h36 160897 18 rfl (by decide +kernel)
  have h38 : Checked 159745 1216 562 := appendCheck h37 160929 13 rfl (by decide +kernel)
  have h39 : Checked 159745 1248 578 := appendCheck h38 160961 16 rfl (by decide +kernel)
  have h40 : Checked 159745 1280 595 := appendCheck h39 160993 17 rfl (by decide +kernel)
  have h41 : Checked 159745 1312 611 := appendCheck h40 161025 16 rfl (by decide +kernel)
  have h42 : Checked 159745 1344 628 := appendCheck h41 161057 17 rfl (by decide +kernel)
  have h43 : Checked 159745 1376 647 := appendCheck h42 161089 19 rfl (by decide +kernel)
  have h44 : Checked 159745 1408 664 := appendCheck h43 161121 17 rfl (by decide +kernel)
  have h45 : Checked 159745 1440 678 := appendCheck h44 161153 14 rfl (by decide +kernel)
  have h46 : Checked 159745 1472 692 := appendCheck h45 161185 14 rfl (by decide +kernel)
  have h47 : Checked 159745 1504 709 := appendCheck h46 161217 17 rfl (by decide +kernel)
  have h48 : Checked 159745 1536 721 := appendCheck h47 161249 12 rfl (by decide +kernel)
  have h49 : Checked 159745 1568 733 := appendCheck h48 161281 12 rfl (by decide +kernel)
  have h50 : Checked 159745 1600 747 := appendCheck h49 161313 14 rfl (by decide +kernel)
  have h51 : Checked 159745 1632 761 := appendCheck h50 161345 14 rfl (by decide +kernel)
  have h52 : Checked 159745 1664 774 := appendCheck h51 161377 13 rfl (by decide +kernel)
  have h53 : Checked 159745 1696 788 := appendCheck h52 161409 14 rfl (by decide +kernel)
  have h54 : Checked 159745 1728 804 := appendCheck h53 161441 16 rfl (by decide +kernel)
  have h55 : Checked 159745 1760 820 := appendCheck h54 161473 16 rfl (by decide +kernel)
  have h56 : Checked 159745 1792 834 := appendCheck h55 161505 14 rfl (by decide +kernel)
  have h57 : Checked 159745 1824 847 := appendCheck h56 161537 13 rfl (by decide +kernel)
  have h58 : Checked 159745 1856 867 := appendCheck h57 161569 20 rfl (by decide +kernel)
  have h59 : Checked 159745 1888 883 := appendCheck h58 161601 16 rfl (by decide +kernel)
  have h60 : Checked 159745 1920 896 := appendCheck h59 161633 13 rfl (by decide +kernel)
  have h61 : Checked 159745 1952 914 := appendCheck h60 161665 18 rfl (by decide +kernel)
  have h62 : Checked 159745 1984 932 := appendCheck h61 161697 18 rfl (by decide +kernel)
  have h63 : Checked 159745 2016 948 := appendCheck h62 161729 16 rfl (by decide +kernel)
  have h64 : Checked 159745 2048 964 := appendCheck h63 161761 16 rfl (by decide +kernel)
  exact h64

theorem sharp (i j d : Nat)
    (h : valueAt i < 4096 ∧ valueAt j < 4096 ∧
      valueAt i = valueAt j + d) :
    H i = H j + d := by
  rw [(valueAt_ok i h.1).2, (valueAt_ok j h.2.1).2]
  exact h.2.2

theorem sharp_1 : H 160451 = H 160452 + 269 := by
  exact sharp 160451 160452 269 (by decide +kernel)

theorem sharp_2 : H 160411 = H 160410 + 274 := by
  exact sharp 160411 160410 274 (by decide +kernel)

theorem result (r : Nat → Nat → State) (e : r = run) :
    let f := fun n : Nat => (r 500 n).2.1 + (r 500 n).2.2
    let A := fun n : Nat =>
      f (n + 1) ≤ f n + 274 ∧ f n ≤ f (n + 1) + 269
    (∀ n : Nat, 159745 ≤ n → n ≤ 161792 →
      (r 500 n).1 = 1 ∧ (r 500 (n + 1)).1 = 1 ∧ A n) ∧
    f 160451 = f 160452 + 269 ∧
    f 160411 = f 160410 + 274 ∧
    ((List.range 2048).filter
      (fun i => f (159745 + i) == f (159745 + i + 1))).length = 964 := by
  subst r
  have hv := checked_sound allBlocks (by decide)
  refine ⟨?_, sharp_1, sharp_2, hv.2⟩
  intro n hn hn'
  have hu : n < 161793 := Nat.lt_succ_of_le hn'
  exact hv.1 n hn hu

end CertProof

theorem Conjectures.Collatz.AdjacentWindows0078Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let H := fun n : Nat => (run 500 n).2.1 + (run 500 n).2.2; let A := fun n : Nat => H (n+1) ≤ H n + 274 ∧ H n ≤ H (n+1) + 269; (∀ n : Nat, 159745 ≤ n → n ≤ 161792 → (run 500 n).1 = 1 ∧ (run 500 (n+1)).1 = 1 ∧ A n) ∧ H 160451 = H 160452 + 269 ∧ H 160411 = H 160410 + 274 ∧ ((List.range 2048).filter (fun i => H (159745+i) == H (159745+i+1))).length = 964) := by
  intro step run
  exact CertProof.result run rfl
