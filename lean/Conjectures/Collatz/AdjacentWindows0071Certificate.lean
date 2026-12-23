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
  (H (n + 1) ≤ H n + 256 ∧ H n ≤ H (n + 1) + 269)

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
  if x < 4096 ∧ y < 4096 ∧ y ≤ x + 256 ∧ x ≤ y + 269 then
    (if x == y then 1 else 0)
  else 4096

noncomputable def pairAt (n : Nat) : Nat :=
  pairCost (valueAt n) (valueAt (n + 1))

theorem pairAt_ok (n : Nat) (h : pairAt n < 4096) :
    Good n ∧ pairAt n = (if H n == H (n + 1) then 1 else 0) := by
  unfold pairAt pairCost at h ⊢
  by_cases hc :
      valueAt n < 4096 ∧ valueAt (n + 1) < 4096 ∧
      valueAt (n + 1) ≤ valueAt n + 256 ∧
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

theorem allBlocks : Checked 145409 2048 934 := by
  have h0 : Checked 145409 0 0 := emptyCheck 145409
  have h1 : Checked 145409 32 11 := appendCheck h0 145409 11 rfl (by decide +kernel)
  have h2 : Checked 145409 64 26 := appendCheck h1 145441 15 rfl (by decide +kernel)
  have h3 : Checked 145409 96 43 := appendCheck h2 145473 17 rfl (by decide +kernel)
  have h4 : Checked 145409 128 58 := appendCheck h3 145505 15 rfl (by decide +kernel)
  have h5 : Checked 145409 160 74 := appendCheck h4 145537 16 rfl (by decide +kernel)
  have h6 : Checked 145409 192 86 := appendCheck h5 145569 12 rfl (by decide +kernel)
  have h7 : Checked 145409 224 102 := appendCheck h6 145601 16 rfl (by decide +kernel)
  have h8 : Checked 145409 256 119 := appendCheck h7 145633 17 rfl (by decide +kernel)
  have h9 : Checked 145409 288 130 := appendCheck h8 145665 11 rfl (by decide +kernel)
  have h10 : Checked 145409 320 144 := appendCheck h9 145697 14 rfl (by decide +kernel)
  have h11 : Checked 145409 352 157 := appendCheck h10 145729 13 rfl (by decide +kernel)
  have h12 : Checked 145409 384 171 := appendCheck h11 145761 14 rfl (by decide +kernel)
  have h13 : Checked 145409 416 185 := appendCheck h12 145793 14 rfl (by decide +kernel)
  have h14 : Checked 145409 448 204 := appendCheck h13 145825 19 rfl (by decide +kernel)
  have h15 : Checked 145409 480 219 := appendCheck h14 145857 15 rfl (by decide +kernel)
  have h16 : Checked 145409 512 233 := appendCheck h15 145889 14 rfl (by decide +kernel)
  have h17 : Checked 145409 544 244 := appendCheck h16 145921 11 rfl (by decide +kernel)
  have h18 : Checked 145409 576 260 := appendCheck h17 145953 16 rfl (by decide +kernel)
  have h19 : Checked 145409 608 276 := appendCheck h18 145985 16 rfl (by decide +kernel)
  have h20 : Checked 145409 640 290 := appendCheck h19 146017 14 rfl (by decide +kernel)
  have h21 : Checked 145409 672 309 := appendCheck h20 146049 19 rfl (by decide +kernel)
  have h22 : Checked 145409 704 326 := appendCheck h21 146081 17 rfl (by decide +kernel)
  have h23 : Checked 145409 736 337 := appendCheck h22 146113 11 rfl (by decide +kernel)
  have h24 : Checked 145409 768 349 := appendCheck h23 146145 12 rfl (by decide +kernel)
  have h25 : Checked 145409 800 361 := appendCheck h24 146177 12 rfl (by decide +kernel)
  have h26 : Checked 145409 832 376 := appendCheck h25 146209 15 rfl (by decide +kernel)
  have h27 : Checked 145409 864 391 := appendCheck h26 146241 15 rfl (by decide +kernel)
  have h28 : Checked 145409 896 408 := appendCheck h27 146273 17 rfl (by decide +kernel)
  have h29 : Checked 145409 928 422 := appendCheck h28 146305 14 rfl (by decide +kernel)
  have h30 : Checked 145409 960 438 := appendCheck h29 146337 16 rfl (by decide +kernel)
  have h31 : Checked 145409 992 452 := appendCheck h30 146369 14 rfl (by decide +kernel)
  have h32 : Checked 145409 1024 464 := appendCheck h31 146401 12 rfl (by decide +kernel)
  have h33 : Checked 145409 1056 475 := appendCheck h32 146433 11 rfl (by decide +kernel)
  have h34 : Checked 145409 1088 488 := appendCheck h33 146465 13 rfl (by decide +kernel)
  have h35 : Checked 145409 1120 505 := appendCheck h34 146497 17 rfl (by decide +kernel)
  have h36 : Checked 145409 1152 520 := appendCheck h35 146529 15 rfl (by decide +kernel)
  have h37 : Checked 145409 1184 536 := appendCheck h36 146561 16 rfl (by decide +kernel)
  have h38 : Checked 145409 1216 548 := appendCheck h37 146593 12 rfl (by decide +kernel)
  have h39 : Checked 145409 1248 562 := appendCheck h38 146625 14 rfl (by decide +kernel)
  have h40 : Checked 145409 1280 582 := appendCheck h39 146657 20 rfl (by decide +kernel)
  have h41 : Checked 145409 1312 594 := appendCheck h40 146689 12 rfl (by decide +kernel)
  have h42 : Checked 145409 1344 608 := appendCheck h41 146721 14 rfl (by decide +kernel)
  have h43 : Checked 145409 1376 622 := appendCheck h42 146753 14 rfl (by decide +kernel)
  have h44 : Checked 145409 1408 639 := appendCheck h43 146785 17 rfl (by decide +kernel)
  have h45 : Checked 145409 1440 651 := appendCheck h44 146817 12 rfl (by decide +kernel)
  have h46 : Checked 145409 1472 668 := appendCheck h45 146849 17 rfl (by decide +kernel)
  have h47 : Checked 145409 1504 684 := appendCheck h46 146881 16 rfl (by decide +kernel)
  have h48 : Checked 145409 1536 696 := appendCheck h47 146913 12 rfl (by decide +kernel)
  have h49 : Checked 145409 1568 712 := appendCheck h48 146945 16 rfl (by decide +kernel)
  have h50 : Checked 145409 1600 726 := appendCheck h49 146977 14 rfl (by decide +kernel)
  have h51 : Checked 145409 1632 741 := appendCheck h50 147009 15 rfl (by decide +kernel)
  have h52 : Checked 145409 1664 758 := appendCheck h51 147041 17 rfl (by decide +kernel)
  have h53 : Checked 145409 1696 771 := appendCheck h52 147073 13 rfl (by decide +kernel)
  have h54 : Checked 145409 1728 790 := appendCheck h53 147105 19 rfl (by decide +kernel)
  have h55 : Checked 145409 1760 803 := appendCheck h54 147137 13 rfl (by decide +kernel)
  have h56 : Checked 145409 1792 817 := appendCheck h55 147169 14 rfl (by decide +kernel)
  have h57 : Checked 145409 1824 831 := appendCheck h56 147201 14 rfl (by decide +kernel)
  have h58 : Checked 145409 1856 846 := appendCheck h57 147233 15 rfl (by decide +kernel)
  have h59 : Checked 145409 1888 857 := appendCheck h58 147265 11 rfl (by decide +kernel)
  have h60 : Checked 145409 1920 878 := appendCheck h59 147297 21 rfl (by decide +kernel)
  have h61 : Checked 145409 1952 889 := appendCheck h60 147329 11 rfl (by decide +kernel)
  have h62 : Checked 145409 1984 907 := appendCheck h61 147361 18 rfl (by decide +kernel)
  have h63 : Checked 145409 2016 919 := appendCheck h62 147393 12 rfl (by decide +kernel)
  have h64 : Checked 145409 2048 934 := appendCheck h63 147425 15 rfl (by decide +kernel)
  exact h64

theorem sharp (i j d : Nat)
    (h : valueAt i < 4096 ∧ valueAt j < 4096 ∧
      valueAt i = valueAt j + d) :
    H i = H j + d := by
  rw [(valueAt_ok i h.1).2, (valueAt_ok j h.2.1).2]
  exact h.2.2

theorem sharp_1 : H 145633 = H 145634 + 269 := by
  exact sharp 145633 145634 269 (by decide +kernel)

theorem sharp_2 : H 146305 = H 146304 + 256 := by
  exact sharp 146305 146304 256 (by decide +kernel)

theorem result (r : Nat → Nat → State) (e : r = run) :
    let f := fun n : Nat => (r 500 n).2.1 + (r 500 n).2.2
    let A := fun n : Nat =>
      f (n + 1) ≤ f n + 256 ∧ f n ≤ f (n + 1) + 269
    (∀ n : Nat, 145409 ≤ n → n ≤ 147456 →
      (r 500 n).1 = 1 ∧ (r 500 (n + 1)).1 = 1 ∧ A n) ∧
    f 145633 = f 145634 + 269 ∧
    f 146305 = f 146304 + 256 ∧
    ((List.range 2048).filter
      (fun i => f (145409 + i) == f (145409 + i + 1))).length = 934 := by
  subst r
  have hv := checked_sound allBlocks (by decide)
  refine ⟨?_, sharp_1, sharp_2, hv.2⟩
  intro n hn hn'
  have hu : n < 147457 := Nat.lt_succ_of_le hn'
  exact hv.1 n hn hu

end CertProof

theorem Conjectures.Collatz.AdjacentWindows0071Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let H := fun n : Nat => (run 500 n).2.1 + (run 500 n).2.2; let A := fun n : Nat => H (n+1) ≤ H n + 256 ∧ H n ≤ H (n+1) + 269; (∀ n : Nat, 145409 ≤ n → n ≤ 147456 → (run 500 n).1 = 1 ∧ (run 500 (n+1)).1 = 1 ∧ A n) ∧ H 145633 = H 145634 + 269 ∧ H 146305 = H 146304 + 256 ∧ ((List.range 2048).filter (fun i => H (145409+i) == H (145409+i+1))).length = 934) := by
  intro step run
  exact CertProof.result run rfl
