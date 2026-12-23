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
  (H (n + 1) ≤ H n + 295 ∧ H n ≤ H (n + 1) + 295)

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
  if x < 1024 ∧ y < 1024 ∧ y ≤ x + 295 ∧ x ≤ y + 295 then
    (if x == y then 1 else 0)
  else 1024

noncomputable def pairAt (n : Nat) : Nat :=
  pairCost (valueAt n) (valueAt (n + 1))

theorem pairAt_ok (n : Nat) (h : pairAt n < 1024) :
    Good n ∧ pairAt n = (if H n == H (n + 1) then 1 else 0) := by
  unfold pairAt pairCost at h ⊢
  by_cases hc :
      valueAt n < 1024 ∧ valueAt (n + 1) < 1024 ∧
      valueAt (n + 1) ≤ valueAt n + 295 ∧
      valueAt n ≤ valueAt (n + 1) + 295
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

theorem allBlocks : Checked 256001 2048 974 := by
  have h0 : Checked 256001 0 0 := emptyCheck 256001
  have h1 : Checked 256001 32 13 := appendCheck h0 256001 13 rfl (by decide +kernel)
  have h2 : Checked 256001 64 25 := appendCheck h1 256033 12 rfl (by decide +kernel)
  have h3 : Checked 256001 96 41 := appendCheck h2 256065 16 rfl (by decide +kernel)
  have h4 : Checked 256001 128 53 := appendCheck h3 256097 12 rfl (by decide +kernel)
  have h5 : Checked 256001 160 67 := appendCheck h4 256129 14 rfl (by decide +kernel)
  have h6 : Checked 256001 192 80 := appendCheck h5 256161 13 rfl (by decide +kernel)
  have h7 : Checked 256001 224 92 := appendCheck h6 256193 12 rfl (by decide +kernel)
  have h8 : Checked 256001 256 103 := appendCheck h7 256225 11 rfl (by decide +kernel)
  have h9 : Checked 256001 288 117 := appendCheck h8 256257 14 rfl (by decide +kernel)
  have h10 : Checked 256001 320 134 := appendCheck h9 256289 17 rfl (by decide +kernel)
  have h11 : Checked 256001 352 151 := appendCheck h10 256321 17 rfl (by decide +kernel)
  have h12 : Checked 256001 384 168 := appendCheck h11 256353 17 rfl (by decide +kernel)
  have h13 : Checked 256001 416 187 := appendCheck h12 256385 19 rfl (by decide +kernel)
  have h14 : Checked 256001 448 206 := appendCheck h13 256417 19 rfl (by decide +kernel)
  have h15 : Checked 256001 480 222 := appendCheck h14 256449 16 rfl (by decide +kernel)
  have h16 : Checked 256001 512 233 := appendCheck h15 256481 11 rfl (by decide +kernel)
  have h17 : Checked 256001 544 245 := appendCheck h16 256513 12 rfl (by decide +kernel)
  have h18 : Checked 256001 576 264 := appendCheck h17 256545 19 rfl (by decide +kernel)
  have h19 : Checked 256001 608 285 := appendCheck h18 256577 21 rfl (by decide +kernel)
  have h20 : Checked 256001 640 298 := appendCheck h19 256609 13 rfl (by decide +kernel)
  have h21 : Checked 256001 672 311 := appendCheck h20 256641 13 rfl (by decide +kernel)
  have h22 : Checked 256001 704 326 := appendCheck h21 256673 15 rfl (by decide +kernel)
  have h23 : Checked 256001 736 338 := appendCheck h22 256705 12 rfl (by decide +kernel)
  have h24 : Checked 256001 768 350 := appendCheck h23 256737 12 rfl (by decide +kernel)
  have h25 : Checked 256001 800 362 := appendCheck h24 256769 12 rfl (by decide +kernel)
  have h26 : Checked 256001 832 378 := appendCheck h25 256801 16 rfl (by decide +kernel)
  have h27 : Checked 256001 864 400 := appendCheck h26 256833 22 rfl (by decide +kernel)
  have h28 : Checked 256001 896 424 := appendCheck h27 256865 24 rfl (by decide +kernel)
  have h29 : Checked 256001 928 443 := appendCheck h28 256897 19 rfl (by decide +kernel)
  have h30 : Checked 256001 960 462 := appendCheck h29 256929 19 rfl (by decide +kernel)
  have h31 : Checked 256001 992 475 := appendCheck h30 256961 13 rfl (by decide +kernel)
  have h32 : Checked 256001 1024 489 := appendCheck h31 256993 14 rfl (by decide +kernel)
  have h33 : Checked 256001 1056 505 := appendCheck h32 257025 16 rfl (by decide +kernel)
  have h34 : Checked 256001 1088 519 := appendCheck h33 257057 14 rfl (by decide +kernel)
  have h35 : Checked 256001 1120 534 := appendCheck h34 257089 15 rfl (by decide +kernel)
  have h36 : Checked 256001 1152 549 := appendCheck h35 257121 15 rfl (by decide +kernel)
  have h37 : Checked 256001 1184 563 := appendCheck h36 257153 14 rfl (by decide +kernel)
  have h38 : Checked 256001 1216 576 := appendCheck h37 257185 13 rfl (by decide +kernel)
  have h39 : Checked 256001 1248 592 := appendCheck h38 257217 16 rfl (by decide +kernel)
  have h40 : Checked 256001 1280 610 := appendCheck h39 257249 18 rfl (by decide +kernel)
  have h41 : Checked 256001 1312 621 := appendCheck h40 257281 11 rfl (by decide +kernel)
  have h42 : Checked 256001 1344 634 := appendCheck h41 257313 13 rfl (by decide +kernel)
  have h43 : Checked 256001 1376 648 := appendCheck h42 257345 14 rfl (by decide +kernel)
  have h44 : Checked 256001 1408 661 := appendCheck h43 257377 13 rfl (by decide +kernel)
  have h45 : Checked 256001 1440 673 := appendCheck h44 257409 12 rfl (by decide +kernel)
  have h46 : Checked 256001 1472 691 := appendCheck h45 257441 18 rfl (by decide +kernel)
  have h47 : Checked 256001 1504 709 := appendCheck h46 257473 18 rfl (by decide +kernel)
  have h48 : Checked 256001 1536 724 := appendCheck h47 257505 15 rfl (by decide +kernel)
  have h49 : Checked 256001 1568 746 := appendCheck h48 257537 22 rfl (by decide +kernel)
  have h50 : Checked 256001 1600 758 := appendCheck h49 257569 12 rfl (by decide +kernel)
  have h51 : Checked 256001 1632 774 := appendCheck h50 257601 16 rfl (by decide +kernel)
  have h52 : Checked 256001 1664 791 := appendCheck h51 257633 17 rfl (by decide +kernel)
  have h53 : Checked 256001 1696 802 := appendCheck h52 257665 11 rfl (by decide +kernel)
  have h54 : Checked 256001 1728 815 := appendCheck h53 257697 13 rfl (by decide +kernel)
  have h55 : Checked 256001 1760 828 := appendCheck h54 257729 13 rfl (by decide +kernel)
  have h56 : Checked 256001 1792 841 := appendCheck h55 257761 13 rfl (by decide +kernel)
  have h57 : Checked 256001 1824 852 := appendCheck h56 257793 11 rfl (by decide +kernel)
  have h58 : Checked 256001 1856 870 := appendCheck h57 257825 18 rfl (by decide +kernel)
  have h59 : Checked 256001 1888 886 := appendCheck h58 257857 16 rfl (by decide +kernel)
  have h60 : Checked 256001 1920 901 := appendCheck h59 257889 15 rfl (by decide +kernel)
  have h61 : Checked 256001 1952 917 := appendCheck h60 257921 16 rfl (by decide +kernel)
  have h62 : Checked 256001 1984 937 := appendCheck h61 257953 20 rfl (by decide +kernel)
  have h63 : Checked 256001 2016 954 := appendCheck h62 257985 17 rfl (by decide +kernel)
  have h64 : Checked 256001 2048 974 := appendCheck h63 258017 20 rfl (by decide +kernel)
  exact h64

theorem sharp (i j d : Nat)
    (h : valueAt i < 1024 ∧ valueAt j < 1024 ∧
      valueAt i = valueAt j + d) :
    H i = H j + d := by
  rw [(valueAt_ok i h.1).2, (valueAt_ok j h.2.1).2]
  exact h.2.2

theorem sharp_1 : H 257001 = H 257002 + 295 := by
  exact sharp 257001 257002 295 (by decide +kernel)

theorem sharp_2 : H 257001 = H 257000 + 295 := by
  exact sharp 257001 257000 295 (by decide +kernel)

theorem result (r : Nat → Nat → State) (e : r = run) :
    let f := fun n : Nat => (r 500 n).2.1 + (r 500 n).2.2
    let A := fun n : Nat =>
      f (n + 1) ≤ f n + 295 ∧ f n ≤ f (n + 1) + 295
    (∀ n : Nat, 256001 ≤ n → n ≤ 258048 →
      (r 500 n).1 = 1 ∧ (r 500 (n + 1)).1 = 1 ∧ A n) ∧
    f 257001 = f 257002 + 295 ∧
    f 257001 = f 257000 + 295 ∧
    ((List.range 2048).filter
      (fun i => f (256001 + i) == f (256001 + i + 1))).length = 974 := by
  subst r
  have hv := checked_sound allBlocks (by decide)
  refine ⟨?_, sharp_1, sharp_2, hv.2⟩
  intro n hn hn'
  have hu : n < 258049 := Nat.lt_succ_of_le hn'
  exact hv.1 n hn hu

end CertProof

theorem Conjectures.Collatz.AdjacentWindows0125Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let H := fun n : Nat => (run 500 n).2.1 + (run 500 n).2.2; let A := fun n : Nat => H (n+1) ≤ H n + 295 ∧ H n ≤ H (n+1) + 295; (∀ n : Nat, 256001 ≤ n → n ≤ 258048 → (run 500 n).1 = 1 ∧ (run 500 (n+1)).1 = 1 ∧ A n) ∧ H 257001 = H 257002 + 295 ∧ H 257001 = H 257000 + 295 ∧ ((List.range 2048).filter (fun i => H (256001+i) == H (256001+i+1))).length = 974) := by
  intro step run
  exact CertProof.result run rfl
