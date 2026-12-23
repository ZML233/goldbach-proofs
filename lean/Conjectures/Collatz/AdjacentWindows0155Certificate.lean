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
  (H (n + 1) ≤ H n + 274 ∧ H n ≤ H (n + 1) + 261)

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
  if x < 4096 ∧ y < 4096 ∧ y ≤ x + 274 ∧ x ≤ y + 261 then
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

theorem allBlocks : Checked 317441 2048 1031 := by
  have h0 : Checked 317441 0 0 := emptyCheck 317441
  have h1 : Checked 317441 32 15 := appendCheck h0 317441 15 rfl (by decide +kernel)
  have h2 : Checked 317441 64 28 := appendCheck h1 317473 13 rfl (by decide +kernel)
  have h3 : Checked 317441 96 47 := appendCheck h2 317505 19 rfl (by decide +kernel)
  have h4 : Checked 317441 128 61 := appendCheck h3 317537 14 rfl (by decide +kernel)
  have h5 : Checked 317441 160 77 := appendCheck h4 317569 16 rfl (by decide +kernel)
  have h6 : Checked 317441 192 92 := appendCheck h5 317601 15 rfl (by decide +kernel)
  have h7 : Checked 317441 224 107 := appendCheck h6 317633 15 rfl (by decide +kernel)
  have h8 : Checked 317441 256 123 := appendCheck h7 317665 16 rfl (by decide +kernel)
  have h9 : Checked 317441 288 133 := appendCheck h8 317697 10 rfl (by decide +kernel)
  have h10 : Checked 317441 320 147 := appendCheck h9 317729 14 rfl (by decide +kernel)
  have h11 : Checked 317441 352 165 := appendCheck h10 317761 18 rfl (by decide +kernel)
  have h12 : Checked 317441 384 179 := appendCheck h11 317793 14 rfl (by decide +kernel)
  have h13 : Checked 317441 416 193 := appendCheck h12 317825 14 rfl (by decide +kernel)
  have h14 : Checked 317441 448 213 := appendCheck h13 317857 20 rfl (by decide +kernel)
  have h15 : Checked 317441 480 228 := appendCheck h14 317889 15 rfl (by decide +kernel)
  have h16 : Checked 317441 512 242 := appendCheck h15 317921 14 rfl (by decide +kernel)
  have h17 : Checked 317441 544 253 := appendCheck h16 317953 11 rfl (by decide +kernel)
  have h18 : Checked 317441 576 267 := appendCheck h17 317985 14 rfl (by decide +kernel)
  have h19 : Checked 317441 608 282 := appendCheck h18 318017 15 rfl (by decide +kernel)
  have h20 : Checked 317441 640 299 := appendCheck h19 318049 17 rfl (by decide +kernel)
  have h21 : Checked 317441 672 313 := appendCheck h20 318081 14 rfl (by decide +kernel)
  have h22 : Checked 317441 704 327 := appendCheck h21 318113 14 rfl (by decide +kernel)
  have h23 : Checked 317441 736 341 := appendCheck h22 318145 14 rfl (by decide +kernel)
  have h24 : Checked 317441 768 352 := appendCheck h23 318177 11 rfl (by decide +kernel)
  have h25 : Checked 317441 800 368 := appendCheck h24 318209 16 rfl (by decide +kernel)
  have h26 : Checked 317441 832 390 := appendCheck h25 318241 22 rfl (by decide +kernel)
  have h27 : Checked 317441 864 409 := appendCheck h26 318273 19 rfl (by decide +kernel)
  have h28 : Checked 317441 896 431 := appendCheck h27 318305 22 rfl (by decide +kernel)
  have h29 : Checked 317441 928 445 := appendCheck h28 318337 14 rfl (by decide +kernel)
  have h30 : Checked 317441 960 470 := appendCheck h29 318369 25 rfl (by decide +kernel)
  have h31 : Checked 317441 992 493 := appendCheck h30 318401 23 rfl (by decide +kernel)
  have h32 : Checked 317441 1024 508 := appendCheck h31 318433 15 rfl (by decide +kernel)
  have h33 : Checked 317441 1056 525 := appendCheck h32 318465 17 rfl (by decide +kernel)
  have h34 : Checked 317441 1088 542 := appendCheck h33 318497 17 rfl (by decide +kernel)
  have h35 : Checked 317441 1120 555 := appendCheck h34 318529 13 rfl (by decide +kernel)
  have h36 : Checked 317441 1152 570 := appendCheck h35 318561 15 rfl (by decide +kernel)
  have h37 : Checked 317441 1184 587 := appendCheck h36 318593 17 rfl (by decide +kernel)
  have h38 : Checked 317441 1216 601 := appendCheck h37 318625 14 rfl (by decide +kernel)
  have h39 : Checked 317441 1248 623 := appendCheck h38 318657 22 rfl (by decide +kernel)
  have h40 : Checked 317441 1280 638 := appendCheck h39 318689 15 rfl (by decide +kernel)
  have h41 : Checked 317441 1312 649 := appendCheck h40 318721 11 rfl (by decide +kernel)
  have h42 : Checked 317441 1344 662 := appendCheck h41 318753 13 rfl (by decide +kernel)
  have h43 : Checked 317441 1376 684 := appendCheck h42 318785 22 rfl (by decide +kernel)
  have h44 : Checked 317441 1408 700 := appendCheck h43 318817 16 rfl (by decide +kernel)
  have h45 : Checked 317441 1440 712 := appendCheck h44 318849 12 rfl (by decide +kernel)
  have h46 : Checked 317441 1472 730 := appendCheck h45 318881 18 rfl (by decide +kernel)
  have h47 : Checked 317441 1504 748 := appendCheck h46 318913 18 rfl (by decide +kernel)
  have h48 : Checked 317441 1536 765 := appendCheck h47 318945 17 rfl (by decide +kernel)
  have h49 : Checked 317441 1568 786 := appendCheck h48 318977 21 rfl (by decide +kernel)
  have h50 : Checked 317441 1600 803 := appendCheck h49 319009 17 rfl (by decide +kernel)
  have h51 : Checked 317441 1632 822 := appendCheck h50 319041 19 rfl (by decide +kernel)
  have h52 : Checked 317441 1664 841 := appendCheck h51 319073 19 rfl (by decide +kernel)
  have h53 : Checked 317441 1696 856 := appendCheck h52 319105 15 rfl (by decide +kernel)
  have h54 : Checked 317441 1728 875 := appendCheck h53 319137 19 rfl (by decide +kernel)
  have h55 : Checked 317441 1760 890 := appendCheck h54 319169 15 rfl (by decide +kernel)
  have h56 : Checked 317441 1792 902 := appendCheck h55 319201 12 rfl (by decide +kernel)
  have h57 : Checked 317441 1824 916 := appendCheck h56 319233 14 rfl (by decide +kernel)
  have h58 : Checked 317441 1856 934 := appendCheck h57 319265 18 rfl (by decide +kernel)
  have h59 : Checked 317441 1888 951 := appendCheck h58 319297 17 rfl (by decide +kernel)
  have h60 : Checked 317441 1920 969 := appendCheck h59 319329 18 rfl (by decide +kernel)
  have h61 : Checked 317441 1952 981 := appendCheck h60 319361 12 rfl (by decide +kernel)
  have h62 : Checked 317441 1984 999 := appendCheck h61 319393 18 rfl (by decide +kernel)
  have h63 : Checked 317441 2016 1016 := appendCheck h62 319425 17 rfl (by decide +kernel)
  have h64 : Checked 317441 2048 1031 := appendCheck h63 319457 15 rfl (by decide +kernel)
  exact h64

theorem sharp (i j d : Nat)
    (h : valueAt i < 4096 ∧ valueAt j < 4096 ∧
      valueAt i = valueAt j + d) :
    H i = H j + d := by
  rw [(valueAt_ok i h.1).2, (valueAt_ok j h.2.1).2]
  exact h.2.2

theorem sharp_1 : H 319487 = H 319488 + 261 := by
  exact sharp 319487 319488 261 (by decide +kernel)

theorem sharp_2 : H 318718 = H 318717 + 274 := by
  exact sharp 318718 318717 274 (by decide +kernel)

theorem result (r : Nat → Nat → State) (e : r = run) :
    let f := fun n : Nat => (r 500 n).2.1 + (r 500 n).2.2
    let A := fun n : Nat =>
      f (n + 1) ≤ f n + 274 ∧ f n ≤ f (n + 1) + 261
    (∀ n : Nat, 317441 ≤ n → n ≤ 319488 →
      (r 500 n).1 = 1 ∧ (r 500 (n + 1)).1 = 1 ∧ A n) ∧
    f 319487 = f 319488 + 261 ∧
    f 318718 = f 318717 + 274 ∧
    ((List.range 2048).filter
      (fun i => f (317441 + i) == f (317441 + i + 1))).length = 1031 := by
  subst r
  have hv := checked_sound allBlocks (by decide)
  refine ⟨?_, sharp_1, sharp_2, hv.2⟩
  intro n hn hn'
  have hu : n < 319489 := Nat.lt_succ_of_le hn'
  exact hv.1 n hn hu

end CertProof

theorem Conjectures.Collatz.AdjacentWindows0155Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let H := fun n : Nat => (run 500 n).2.1 + (run 500 n).2.2; let A := fun n : Nat => H (n+1) ≤ H n + 274 ∧ H n ≤ H (n+1) + 261; (∀ n : Nat, 317441 ≤ n → n ≤ 319488 → (run 500 n).1 = 1 ∧ (run 500 (n+1)).1 = 1 ∧ A n) ∧ H 319487 = H 319488 + 261 ∧ H 318718 = H 318717 + 274 ∧ ((List.range 2048).filter (fun i => H (317441+i) == H (317441+i+1))).length = 1031) := by
  intro step run
  exact CertProof.result run rfl
