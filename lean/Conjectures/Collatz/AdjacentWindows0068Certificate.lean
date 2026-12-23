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
  (H (n + 1) ≤ H n + 261 ∧ H n ≤ H (n + 1) + 274)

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
  if x < 4096 ∧ y < 4096 ∧ y ≤ x + 261 ∧ x ≤ y + 274 then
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
      valueAt n ≤ valueAt (n + 1) + 274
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

theorem allBlocks : Checked 139265 2048 987 := by
  have h0 : Checked 139265 0 0 := emptyCheck 139265
  have h1 : Checked 139265 32 21 := appendCheck h0 139265 21 rfl (by decide +kernel)
  have h2 : Checked 139265 64 32 := appendCheck h1 139297 11 rfl (by decide +kernel)
  have h3 : Checked 139265 96 50 := appendCheck h2 139329 18 rfl (by decide +kernel)
  have h4 : Checked 139265 128 61 := appendCheck h3 139361 11 rfl (by decide +kernel)
  have h5 : Checked 139265 160 76 := appendCheck h4 139393 15 rfl (by decide +kernel)
  have h6 : Checked 139265 192 90 := appendCheck h5 139425 14 rfl (by decide +kernel)
  have h7 : Checked 139265 224 105 := appendCheck h6 139457 15 rfl (by decide +kernel)
  have h8 : Checked 139265 256 123 := appendCheck h7 139489 18 rfl (by decide +kernel)
  have h9 : Checked 139265 288 136 := appendCheck h8 139521 13 rfl (by decide +kernel)
  have h10 : Checked 139265 320 153 := appendCheck h9 139553 17 rfl (by decide +kernel)
  have h11 : Checked 139265 352 169 := appendCheck h10 139585 16 rfl (by decide +kernel)
  have h12 : Checked 139265 384 186 := appendCheck h11 139617 17 rfl (by decide +kernel)
  have h13 : Checked 139265 416 202 := appendCheck h12 139649 16 rfl (by decide +kernel)
  have h14 : Checked 139265 448 222 := appendCheck h13 139681 20 rfl (by decide +kernel)
  have h15 : Checked 139265 480 235 := appendCheck h14 139713 13 rfl (by decide +kernel)
  have h16 : Checked 139265 512 248 := appendCheck h15 139745 13 rfl (by decide +kernel)
  have h17 : Checked 139265 544 262 := appendCheck h16 139777 14 rfl (by decide +kernel)
  have h18 : Checked 139265 576 275 := appendCheck h17 139809 13 rfl (by decide +kernel)
  have h19 : Checked 139265 608 295 := appendCheck h18 139841 20 rfl (by decide +kernel)
  have h20 : Checked 139265 640 309 := appendCheck h19 139873 14 rfl (by decide +kernel)
  have h21 : Checked 139265 672 323 := appendCheck h20 139905 14 rfl (by decide +kernel)
  have h22 : Checked 139265 704 335 := appendCheck h21 139937 12 rfl (by decide +kernel)
  have h23 : Checked 139265 736 353 := appendCheck h22 139969 18 rfl (by decide +kernel)
  have h24 : Checked 139265 768 364 := appendCheck h23 140001 11 rfl (by decide +kernel)
  have h25 : Checked 139265 800 383 := appendCheck h24 140033 19 rfl (by decide +kernel)
  have h26 : Checked 139265 832 405 := appendCheck h25 140065 22 rfl (by decide +kernel)
  have h27 : Checked 139265 864 421 := appendCheck h26 140097 16 rfl (by decide +kernel)
  have h28 : Checked 139265 896 437 := appendCheck h27 140129 16 rfl (by decide +kernel)
  have h29 : Checked 139265 928 455 := appendCheck h28 140161 18 rfl (by decide +kernel)
  have h30 : Checked 139265 960 471 := appendCheck h29 140193 16 rfl (by decide +kernel)
  have h31 : Checked 139265 992 486 := appendCheck h30 140225 15 rfl (by decide +kernel)
  have h32 : Checked 139265 1024 503 := appendCheck h31 140257 17 rfl (by decide +kernel)
  have h33 : Checked 139265 1056 518 := appendCheck h32 140289 15 rfl (by decide +kernel)
  have h34 : Checked 139265 1088 534 := appendCheck h33 140321 16 rfl (by decide +kernel)
  have h35 : Checked 139265 1120 548 := appendCheck h34 140353 14 rfl (by decide +kernel)
  have h36 : Checked 139265 1152 562 := appendCheck h35 140385 14 rfl (by decide +kernel)
  have h37 : Checked 139265 1184 580 := appendCheck h36 140417 18 rfl (by decide +kernel)
  have h38 : Checked 139265 1216 593 := appendCheck h37 140449 13 rfl (by decide +kernel)
  have h39 : Checked 139265 1248 606 := appendCheck h38 140481 13 rfl (by decide +kernel)
  have h40 : Checked 139265 1280 622 := appendCheck h39 140513 16 rfl (by decide +kernel)
  have h41 : Checked 139265 1312 638 := appendCheck h40 140545 16 rfl (by decide +kernel)
  have h42 : Checked 139265 1344 653 := appendCheck h41 140577 15 rfl (by decide +kernel)
  have h43 : Checked 139265 1376 669 := appendCheck h42 140609 16 rfl (by decide +kernel)
  have h44 : Checked 139265 1408 690 := appendCheck h43 140641 21 rfl (by decide +kernel)
  have h45 : Checked 139265 1440 704 := appendCheck h44 140673 14 rfl (by decide +kernel)
  have h46 : Checked 139265 1472 722 := appendCheck h45 140705 18 rfl (by decide +kernel)
  have h47 : Checked 139265 1504 736 := appendCheck h46 140737 14 rfl (by decide +kernel)
  have h48 : Checked 139265 1536 749 := appendCheck h47 140769 13 rfl (by decide +kernel)
  have h49 : Checked 139265 1568 762 := appendCheck h48 140801 13 rfl (by decide +kernel)
  have h50 : Checked 139265 1600 780 := appendCheck h49 140833 18 rfl (by decide +kernel)
  have h51 : Checked 139265 1632 794 := appendCheck h50 140865 14 rfl (by decide +kernel)
  have h52 : Checked 139265 1664 811 := appendCheck h51 140897 17 rfl (by decide +kernel)
  have h53 : Checked 139265 1696 825 := appendCheck h52 140929 14 rfl (by decide +kernel)
  have h54 : Checked 139265 1728 842 := appendCheck h53 140961 17 rfl (by decide +kernel)
  have h55 : Checked 139265 1760 859 := appendCheck h54 140993 17 rfl (by decide +kernel)
  have h56 : Checked 139265 1792 870 := appendCheck h55 141025 11 rfl (by decide +kernel)
  have h57 : Checked 139265 1824 881 := appendCheck h56 141057 11 rfl (by decide +kernel)
  have h58 : Checked 139265 1856 898 := appendCheck h57 141089 17 rfl (by decide +kernel)
  have h59 : Checked 139265 1888 909 := appendCheck h58 141121 11 rfl (by decide +kernel)
  have h60 : Checked 139265 1920 921 := appendCheck h59 141153 12 rfl (by decide +kernel)
  have h61 : Checked 139265 1952 938 := appendCheck h60 141185 17 rfl (by decide +kernel)
  have h62 : Checked 139265 1984 953 := appendCheck h61 141217 15 rfl (by decide +kernel)
  have h63 : Checked 139265 2016 968 := appendCheck h62 141249 15 rfl (by decide +kernel)
  have h64 : Checked 139265 2048 987 := appendCheck h63 141281 19 rfl (by decide +kernel)
  exact h64

theorem sharp (i j d : Nat)
    (h : valueAt i < 4096 ∧ valueAt j < 4096 ∧
      valueAt i = valueAt j + d) :
    H i = H j + d := by
  rw [(valueAt_ok i h.1).2, (valueAt_ok j h.2.1).2]
  exact h.2.2

theorem sharp_1 : H 140671 = H 140672 + 274 := by
  exact sharp 140671 140672 274 (by decide +kernel)

theorem sharp_2 : H 140073 = H 140072 + 261 := by
  exact sharp 140073 140072 261 (by decide +kernel)

theorem result (r : Nat → Nat → State) (e : r = run) :
    let f := fun n : Nat => (r 500 n).2.1 + (r 500 n).2.2
    let A := fun n : Nat =>
      f (n + 1) ≤ f n + 261 ∧ f n ≤ f (n + 1) + 274
    (∀ n : Nat, 139265 ≤ n → n ≤ 141312 →
      (r 500 n).1 = 1 ∧ (r 500 (n + 1)).1 = 1 ∧ A n) ∧
    f 140671 = f 140672 + 274 ∧
    f 140073 = f 140072 + 261 ∧
    ((List.range 2048).filter
      (fun i => f (139265 + i) == f (139265 + i + 1))).length = 987 := by
  subst r
  have hv := checked_sound allBlocks (by decide)
  refine ⟨?_, sharp_1, sharp_2, hv.2⟩
  intro n hn hn'
  have hu : n < 141313 := Nat.lt_succ_of_le hn'
  exact hv.1 n hn hu

end CertProof

theorem Conjectures.Collatz.AdjacentWindows0068Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let H := fun n : Nat => (run 500 n).2.1 + (run 500 n).2.2; let A := fun n : Nat => H (n+1) ≤ H n + 261 ∧ H n ≤ H (n+1) + 274; (∀ n : Nat, 139265 ≤ n → n ≤ 141312 → (run 500 n).1 = 1 ∧ (run 500 (n+1)).1 = 1 ∧ A n) ∧ H 140671 = H 140672 + 274 ∧ H 140073 = H 140072 + 261 ∧ ((List.range 2048).filter (fun i => H (139265+i) == H (139265+i+1))).length = 987) := by
  intro step run
  exact CertProof.result run rfl
