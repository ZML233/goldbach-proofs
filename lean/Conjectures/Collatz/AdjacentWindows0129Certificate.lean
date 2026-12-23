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
  (H (n + 1) ≤ H n + 287 ∧ H n ≤ H (n + 1) + 261)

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
  if x < 1024 ∧ y < 1024 ∧ y ≤ x + 287 ∧ x ≤ y + 261 then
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
      valueAt n ≤ valueAt (n + 1) + 261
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

theorem allBlocks : Checked 264193 2048 980 := by
  have h0 : Checked 264193 0 0 := emptyCheck 264193
  have h1 : Checked 264193 32 21 := appendCheck h0 264193 21 rfl (by decide +kernel)
  have h2 : Checked 264193 64 34 := appendCheck h1 264225 13 rfl (by decide +kernel)
  have h3 : Checked 264193 96 45 := appendCheck h2 264257 11 rfl (by decide +kernel)
  have h4 : Checked 264193 128 56 := appendCheck h3 264289 11 rfl (by decide +kernel)
  have h5 : Checked 264193 160 71 := appendCheck h4 264321 15 rfl (by decide +kernel)
  have h6 : Checked 264193 192 84 := appendCheck h5 264353 13 rfl (by decide +kernel)
  have h7 : Checked 264193 224 107 := appendCheck h6 264385 23 rfl (by decide +kernel)
  have h8 : Checked 264193 256 122 := appendCheck h7 264417 15 rfl (by decide +kernel)
  have h9 : Checked 264193 288 135 := appendCheck h8 264449 13 rfl (by decide +kernel)
  have h10 : Checked 264193 320 155 := appendCheck h9 264481 20 rfl (by decide +kernel)
  have h11 : Checked 264193 352 172 := appendCheck h10 264513 17 rfl (by decide +kernel)
  have h12 : Checked 264193 384 185 := appendCheck h11 264545 13 rfl (by decide +kernel)
  have h13 : Checked 264193 416 198 := appendCheck h12 264577 13 rfl (by decide +kernel)
  have h14 : Checked 264193 448 214 := appendCheck h13 264609 16 rfl (by decide +kernel)
  have h15 : Checked 264193 480 227 := appendCheck h14 264641 13 rfl (by decide +kernel)
  have h16 : Checked 264193 512 243 := appendCheck h15 264673 16 rfl (by decide +kernel)
  have h17 : Checked 264193 544 258 := appendCheck h16 264705 15 rfl (by decide +kernel)
  have h18 : Checked 264193 576 276 := appendCheck h17 264737 18 rfl (by decide +kernel)
  have h19 : Checked 264193 608 293 := appendCheck h18 264769 17 rfl (by decide +kernel)
  have h20 : Checked 264193 640 309 := appendCheck h19 264801 16 rfl (by decide +kernel)
  have h21 : Checked 264193 672 332 := appendCheck h20 264833 23 rfl (by decide +kernel)
  have h22 : Checked 264193 704 347 := appendCheck h21 264865 15 rfl (by decide +kernel)
  have h23 : Checked 264193 736 362 := appendCheck h22 264897 15 rfl (by decide +kernel)
  have h24 : Checked 264193 768 374 := appendCheck h23 264929 12 rfl (by decide +kernel)
  have h25 : Checked 264193 800 389 := appendCheck h24 264961 15 rfl (by decide +kernel)
  have h26 : Checked 264193 832 409 := appendCheck h25 264993 20 rfl (by decide +kernel)
  have h27 : Checked 264193 864 432 := appendCheck h26 265025 23 rfl (by decide +kernel)
  have h28 : Checked 264193 896 449 := appendCheck h27 265057 17 rfl (by decide +kernel)
  have h29 : Checked 264193 928 460 := appendCheck h28 265089 11 rfl (by decide +kernel)
  have h30 : Checked 264193 960 477 := appendCheck h29 265121 17 rfl (by decide +kernel)
  have h31 : Checked 264193 992 491 := appendCheck h30 265153 14 rfl (by decide +kernel)
  have h32 : Checked 264193 1024 503 := appendCheck h31 265185 12 rfl (by decide +kernel)
  have h33 : Checked 264193 1056 520 := appendCheck h32 265217 17 rfl (by decide +kernel)
  have h34 : Checked 264193 1088 534 := appendCheck h33 265249 14 rfl (by decide +kernel)
  have h35 : Checked 264193 1120 549 := appendCheck h34 265281 15 rfl (by decide +kernel)
  have h36 : Checked 264193 1152 562 := appendCheck h35 265313 13 rfl (by decide +kernel)
  have h37 : Checked 264193 1184 577 := appendCheck h36 265345 15 rfl (by decide +kernel)
  have h38 : Checked 264193 1216 592 := appendCheck h37 265377 15 rfl (by decide +kernel)
  have h39 : Checked 264193 1248 608 := appendCheck h38 265409 16 rfl (by decide +kernel)
  have h40 : Checked 264193 1280 625 := appendCheck h39 265441 17 rfl (by decide +kernel)
  have h41 : Checked 264193 1312 637 := appendCheck h40 265473 12 rfl (by decide +kernel)
  have h42 : Checked 264193 1344 650 := appendCheck h41 265505 13 rfl (by decide +kernel)
  have h43 : Checked 264193 1376 668 := appendCheck h42 265537 18 rfl (by decide +kernel)
  have h44 : Checked 264193 1408 682 := appendCheck h43 265569 14 rfl (by decide +kernel)
  have h45 : Checked 264193 1440 694 := appendCheck h44 265601 12 rfl (by decide +kernel)
  have h46 : Checked 264193 1472 714 := appendCheck h45 265633 20 rfl (by decide +kernel)
  have h47 : Checked 264193 1504 730 := appendCheck h46 265665 16 rfl (by decide +kernel)
  have h48 : Checked 264193 1536 748 := appendCheck h47 265697 18 rfl (by decide +kernel)
  have h49 : Checked 264193 1568 763 := appendCheck h48 265729 15 rfl (by decide +kernel)
  have h50 : Checked 264193 1600 776 := appendCheck h49 265761 13 rfl (by decide +kernel)
  have h51 : Checked 264193 1632 790 := appendCheck h50 265793 14 rfl (by decide +kernel)
  have h52 : Checked 264193 1664 802 := appendCheck h51 265825 12 rfl (by decide +kernel)
  have h53 : Checked 264193 1696 813 := appendCheck h52 265857 11 rfl (by decide +kernel)
  have h54 : Checked 264193 1728 825 := appendCheck h53 265889 12 rfl (by decide +kernel)
  have h55 : Checked 264193 1760 839 := appendCheck h54 265921 14 rfl (by decide +kernel)
  have h56 : Checked 264193 1792 855 := appendCheck h55 265953 16 rfl (by decide +kernel)
  have h57 : Checked 264193 1824 866 := appendCheck h56 265985 11 rfl (by decide +kernel)
  have h58 : Checked 264193 1856 887 := appendCheck h57 266017 21 rfl (by decide +kernel)
  have h59 : Checked 264193 1888 908 := appendCheck h58 266049 21 rfl (by decide +kernel)
  have h60 : Checked 264193 1920 920 := appendCheck h59 266081 12 rfl (by decide +kernel)
  have h61 : Checked 264193 1952 938 := appendCheck h60 266113 18 rfl (by decide +kernel)
  have h62 : Checked 264193 1984 954 := appendCheck h61 266145 16 rfl (by decide +kernel)
  have h63 : Checked 264193 2016 967 := appendCheck h62 266177 13 rfl (by decide +kernel)
  have h64 : Checked 264193 2048 980 := appendCheck h63 266209 13 rfl (by decide +kernel)
  exact h64

theorem sharp (i j d : Nat)
    (h : valueAt i < 1024 ∧ valueAt j < 1024 ∧
      valueAt i = valueAt j + d) :
    H i = H j + d := by
  rw [(valueAt_ok i h.1).2, (valueAt_ok j h.2.1).2]
  exact h.2.2

theorem sharp_1 : H 265923 = H 265924 + 261 := by
  exact sharp 265923 265924 261 (by decide +kernel)

theorem sharp_2 : H 265922 = H 265921 + 287 := by
  exact sharp 265922 265921 287 (by decide +kernel)

theorem result (r : Nat → Nat → State) (e : r = run) :
    let f := fun n : Nat => (r 500 n).2.1 + (r 500 n).2.2
    let A := fun n : Nat =>
      f (n + 1) ≤ f n + 287 ∧ f n ≤ f (n + 1) + 261
    (∀ n : Nat, 264193 ≤ n → n ≤ 266240 →
      (r 500 n).1 = 1 ∧ (r 500 (n + 1)).1 = 1 ∧ A n) ∧
    f 265923 = f 265924 + 261 ∧
    f 265922 = f 265921 + 287 ∧
    ((List.range 2048).filter
      (fun i => f (264193 + i) == f (264193 + i + 1))).length = 980 := by
  subst r
  have hv := checked_sound allBlocks (by decide)
  refine ⟨?_, sharp_1, sharp_2, hv.2⟩
  intro n hn hn'
  have hu : n < 266241 := Nat.lt_succ_of_le hn'
  exact hv.1 n hn hu

end CertProof

theorem Conjectures.Collatz.AdjacentWindows0129Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let H := fun n : Nat => (run 500 n).2.1 + (run 500 n).2.2; let A := fun n : Nat => H (n+1) ≤ H n + 287 ∧ H n ≤ H (n+1) + 261; (∀ n : Nat, 264193 ≤ n → n ≤ 266240 → (run 500 n).1 = 1 ∧ (run 500 (n+1)).1 = 1 ∧ A n) ∧ H 265923 = H 265924 + 261 ∧ H 265922 = H 265921 + 287 ∧ ((List.range 2048).filter (fun i => H (264193+i) == H (264193+i+1))).length = 980) := by
  intro step run
  exact CertProof.result run rfl
