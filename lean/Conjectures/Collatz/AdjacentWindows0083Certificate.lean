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
  (H (n + 1) ≤ H n + 282 ∧ H n ≤ H (n + 1) + 282)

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
  if x < 4096 ∧ y < 4096 ∧ y ≤ x + 282 ∧ x ≤ y + 282 then
    (if x == y then 1 else 0)
  else 4096

noncomputable def pairAt (n : Nat) : Nat :=
  pairCost (valueAt n) (valueAt (n + 1))

theorem pairAt_ok (n : Nat) (h : pairAt n < 4096) :
    Good n ∧ pairAt n = (if H n == H (n + 1) then 1 else 0) := by
  unfold pairAt pairCost at h ⊢
  by_cases hc :
      valueAt n < 4096 ∧ valueAt (n + 1) < 4096 ∧
      valueAt (n + 1) ≤ valueAt n + 282 ∧
      valueAt n ≤ valueAt (n + 1) + 282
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

theorem allBlocks : Checked 169985 2048 959 := by
  have h0 : Checked 169985 0 0 := emptyCheck 169985
  have h1 : Checked 169985 32 15 := appendCheck h0 169985 15 rfl (by decide +kernel)
  have h2 : Checked 169985 64 27 := appendCheck h1 170017 12 rfl (by decide +kernel)
  have h3 : Checked 169985 96 40 := appendCheck h2 170049 13 rfl (by decide +kernel)
  have h4 : Checked 169985 128 52 := appendCheck h3 170081 12 rfl (by decide +kernel)
  have h5 : Checked 169985 160 66 := appendCheck h4 170113 14 rfl (by decide +kernel)
  have h6 : Checked 169985 192 79 := appendCheck h5 170145 13 rfl (by decide +kernel)
  have h7 : Checked 169985 224 95 := appendCheck h6 170177 16 rfl (by decide +kernel)
  have h8 : Checked 169985 256 108 := appendCheck h7 170209 13 rfl (by decide +kernel)
  have h9 : Checked 169985 288 129 := appendCheck h8 170241 21 rfl (by decide +kernel)
  have h10 : Checked 169985 320 145 := appendCheck h9 170273 16 rfl (by decide +kernel)
  have h11 : Checked 169985 352 160 := appendCheck h10 170305 15 rfl (by decide +kernel)
  have h12 : Checked 169985 384 173 := appendCheck h11 170337 13 rfl (by decide +kernel)
  have h13 : Checked 169985 416 186 := appendCheck h12 170369 13 rfl (by decide +kernel)
  have h14 : Checked 169985 448 205 := appendCheck h13 170401 19 rfl (by decide +kernel)
  have h15 : Checked 169985 480 220 := appendCheck h14 170433 15 rfl (by decide +kernel)
  have h16 : Checked 169985 512 231 := appendCheck h15 170465 11 rfl (by decide +kernel)
  have h17 : Checked 169985 544 242 := appendCheck h16 170497 11 rfl (by decide +kernel)
  have h18 : Checked 169985 576 256 := appendCheck h17 170529 14 rfl (by decide +kernel)
  have h19 : Checked 169985 608 271 := appendCheck h18 170561 15 rfl (by decide +kernel)
  have h20 : Checked 169985 640 286 := appendCheck h19 170593 15 rfl (by decide +kernel)
  have h21 : Checked 169985 672 305 := appendCheck h20 170625 19 rfl (by decide +kernel)
  have h22 : Checked 169985 704 323 := appendCheck h21 170657 18 rfl (by decide +kernel)
  have h23 : Checked 169985 736 336 := appendCheck h22 170689 13 rfl (by decide +kernel)
  have h24 : Checked 169985 768 348 := appendCheck h23 170721 12 rfl (by decide +kernel)
  have h25 : Checked 169985 800 359 := appendCheck h24 170753 11 rfl (by decide +kernel)
  have h26 : Checked 169985 832 371 := appendCheck h25 170785 12 rfl (by decide +kernel)
  have h27 : Checked 169985 864 390 := appendCheck h26 170817 19 rfl (by decide +kernel)
  have h28 : Checked 169985 896 408 := appendCheck h27 170849 18 rfl (by decide +kernel)
  have h29 : Checked 169985 928 423 := appendCheck h28 170881 15 rfl (by decide +kernel)
  have h30 : Checked 169985 960 443 := appendCheck h29 170913 20 rfl (by decide +kernel)
  have h31 : Checked 169985 992 459 := appendCheck h30 170945 16 rfl (by decide +kernel)
  have h32 : Checked 169985 1024 470 := appendCheck h31 170977 11 rfl (by decide +kernel)
  have h33 : Checked 169985 1056 482 := appendCheck h32 171009 12 rfl (by decide +kernel)
  have h34 : Checked 169985 1088 498 := appendCheck h33 171041 16 rfl (by decide +kernel)
  have h35 : Checked 169985 1120 510 := appendCheck h34 171073 12 rfl (by decide +kernel)
  have h36 : Checked 169985 1152 523 := appendCheck h35 171105 13 rfl (by decide +kernel)
  have h37 : Checked 169985 1184 540 := appendCheck h36 171137 17 rfl (by decide +kernel)
  have h38 : Checked 169985 1216 552 := appendCheck h37 171169 12 rfl (by decide +kernel)
  have h39 : Checked 169985 1248 572 := appendCheck h38 171201 20 rfl (by decide +kernel)
  have h40 : Checked 169985 1280 591 := appendCheck h39 171233 19 rfl (by decide +kernel)
  have h41 : Checked 169985 1312 606 := appendCheck h40 171265 15 rfl (by decide +kernel)
  have h42 : Checked 169985 1344 619 := appendCheck h41 171297 13 rfl (by decide +kernel)
  have h43 : Checked 169985 1376 637 := appendCheck h42 171329 18 rfl (by decide +kernel)
  have h44 : Checked 169985 1408 651 := appendCheck h43 171361 14 rfl (by decide +kernel)
  have h45 : Checked 169985 1440 663 := appendCheck h44 171393 12 rfl (by decide +kernel)
  have h46 : Checked 169985 1472 679 := appendCheck h45 171425 16 rfl (by decide +kernel)
  have h47 : Checked 169985 1504 693 := appendCheck h46 171457 14 rfl (by decide +kernel)
  have h48 : Checked 169985 1536 709 := appendCheck h47 171489 16 rfl (by decide +kernel)
  have h49 : Checked 169985 1568 722 := appendCheck h48 171521 13 rfl (by decide +kernel)
  have h50 : Checked 169985 1600 733 := appendCheck h49 171553 11 rfl (by decide +kernel)
  have h51 : Checked 169985 1632 748 := appendCheck h50 171585 15 rfl (by decide +kernel)
  have h52 : Checked 169985 1664 765 := appendCheck h51 171617 17 rfl (by decide +kernel)
  have h53 : Checked 169985 1696 785 := appendCheck h52 171649 20 rfl (by decide +kernel)
  have h54 : Checked 169985 1728 803 := appendCheck h53 171681 18 rfl (by decide +kernel)
  have h55 : Checked 169985 1760 817 := appendCheck h54 171713 14 rfl (by decide +kernel)
  have h56 : Checked 169985 1792 832 := appendCheck h55 171745 15 rfl (by decide +kernel)
  have h57 : Checked 169985 1824 843 := appendCheck h56 171777 11 rfl (by decide +kernel)
  have h58 : Checked 169985 1856 860 := appendCheck h57 171809 17 rfl (by decide +kernel)
  have h59 : Checked 169985 1888 874 := appendCheck h58 171841 14 rfl (by decide +kernel)
  have h60 : Checked 169985 1920 892 := appendCheck h59 171873 18 rfl (by decide +kernel)
  have h61 : Checked 169985 1952 907 := appendCheck h60 171905 15 rfl (by decide +kernel)
  have h62 : Checked 169985 1984 927 := appendCheck h61 171937 20 rfl (by decide +kernel)
  have h63 : Checked 169985 2016 941 := appendCheck h62 171969 14 rfl (by decide +kernel)
  have h64 : Checked 169985 2048 959 := appendCheck h63 172001 18 rfl (by decide +kernel)
  exact h64

theorem sharp (i j d : Nat)
    (h : valueAt i < 4096 ∧ valueAt j < 4096 ∧
      valueAt i = valueAt j + d) :
    H i = H j + d := by
  rw [(valueAt_ok i h.1).2, (valueAt_ok j h.2.1).2]
  exact h.2.2

theorem sharp_1 : H 171657 = H 171658 + 282 := by
  exact sharp 171657 171658 282 (by decide +kernel)

theorem sharp_2 : H 171657 = H 171656 + 282 := by
  exact sharp 171657 171656 282 (by decide +kernel)

theorem result (r : Nat → Nat → State) (e : r = run) :
    let f := fun n : Nat => (r 500 n).2.1 + (r 500 n).2.2
    let A := fun n : Nat =>
      f (n + 1) ≤ f n + 282 ∧ f n ≤ f (n + 1) + 282
    (∀ n : Nat, 169985 ≤ n → n ≤ 172032 →
      (r 500 n).1 = 1 ∧ (r 500 (n + 1)).1 = 1 ∧ A n) ∧
    f 171657 = f 171658 + 282 ∧
    f 171657 = f 171656 + 282 ∧
    ((List.range 2048).filter
      (fun i => f (169985 + i) == f (169985 + i + 1))).length = 959 := by
  subst r
  have hv := checked_sound allBlocks (by decide)
  refine ⟨?_, sharp_1, sharp_2, hv.2⟩
  intro n hn hn'
  have hu : n < 172033 := Nat.lt_succ_of_le hn'
  exact hv.1 n hn hu

end CertProof

theorem Conjectures.Collatz.AdjacentWindows0083Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let H := fun n : Nat => (run 500 n).2.1 + (run 500 n).2.2; let A := fun n : Nat => H (n+1) ≤ H n + 282 ∧ H n ≤ H (n+1) + 282; (∀ n : Nat, 169985 ≤ n → n ≤ 172032 → (run 500 n).1 = 1 ∧ (run 500 (n+1)).1 = 1 ∧ A n) ∧ H 171657 = H 171658 + 282 ∧ H 171657 = H 171656 + 282 ∧ ((List.range 2048).filter (fun i => H (169985+i) == H (169985+i+1))).length = 959) := by
  intro step run
  exact CertProof.result run rfl
