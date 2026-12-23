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
  (H (n + 1) ≤ H n + 243 ∧ H n ≤ H (n + 1) + 261)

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
  if x < 1024 ∧ y < 1024 ∧ y ≤ x + 243 ∧ x ≤ y + 261 then
    (if x == y then 1 else 0)
  else 1024

noncomputable def pairAt (n : Nat) : Nat :=
  pairCost (valueAt n) (valueAt (n + 1))

theorem pairAt_ok (n : Nat) (h : pairAt n < 1024) :
    Good n ∧ pairAt n = (if H n == H (n + 1) then 1 else 0) := by
  unfold pairAt pairCost at h ⊢
  by_cases hc :
      valueAt n < 1024 ∧ valueAt (n + 1) < 1024 ∧
      valueAt (n + 1) ≤ valueAt n + 243 ∧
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

theorem allBlocks : Checked 292865 2048 974 := by
  have h0 : Checked 292865 0 0 := emptyCheck 292865
  have h1 : Checked 292865 32 12 := appendCheck h0 292865 12 rfl (by decide +kernel)
  have h2 : Checked 292865 64 25 := appendCheck h1 292897 13 rfl (by decide +kernel)
  have h3 : Checked 292865 96 42 := appendCheck h2 292929 17 rfl (by decide +kernel)
  have h4 : Checked 292865 128 54 := appendCheck h3 292961 12 rfl (by decide +kernel)
  have h5 : Checked 292865 160 72 := appendCheck h4 292993 18 rfl (by decide +kernel)
  have h6 : Checked 292865 192 91 := appendCheck h5 293025 19 rfl (by decide +kernel)
  have h7 : Checked 292865 224 110 := appendCheck h6 293057 19 rfl (by decide +kernel)
  have h8 : Checked 292865 256 122 := appendCheck h7 293089 12 rfl (by decide +kernel)
  have h9 : Checked 292865 288 137 := appendCheck h8 293121 15 rfl (by decide +kernel)
  have h10 : Checked 292865 320 155 := appendCheck h9 293153 18 rfl (by decide +kernel)
  have h11 : Checked 292865 352 170 := appendCheck h10 293185 15 rfl (by decide +kernel)
  have h12 : Checked 292865 384 183 := appendCheck h11 293217 13 rfl (by decide +kernel)
  have h13 : Checked 292865 416 196 := appendCheck h12 293249 13 rfl (by decide +kernel)
  have h14 : Checked 292865 448 214 := appendCheck h13 293281 18 rfl (by decide +kernel)
  have h15 : Checked 292865 480 236 := appendCheck h14 293313 22 rfl (by decide +kernel)
  have h16 : Checked 292865 512 253 := appendCheck h15 293345 17 rfl (by decide +kernel)
  have h17 : Checked 292865 544 264 := appendCheck h16 293377 11 rfl (by decide +kernel)
  have h18 : Checked 292865 576 280 := appendCheck h17 293409 16 rfl (by decide +kernel)
  have h19 : Checked 292865 608 298 := appendCheck h18 293441 18 rfl (by decide +kernel)
  have h20 : Checked 292865 640 312 := appendCheck h19 293473 14 rfl (by decide +kernel)
  have h21 : Checked 292865 672 328 := appendCheck h20 293505 16 rfl (by decide +kernel)
  have h22 : Checked 292865 704 344 := appendCheck h21 293537 16 rfl (by decide +kernel)
  have h23 : Checked 292865 736 362 := appendCheck h22 293569 18 rfl (by decide +kernel)
  have h24 : Checked 292865 768 378 := appendCheck h23 293601 16 rfl (by decide +kernel)
  have h25 : Checked 292865 800 389 := appendCheck h24 293633 11 rfl (by decide +kernel)
  have h26 : Checked 292865 832 404 := appendCheck h25 293665 15 rfl (by decide +kernel)
  have h27 : Checked 292865 864 419 := appendCheck h26 293697 15 rfl (by decide +kernel)
  have h28 : Checked 292865 896 439 := appendCheck h27 293729 20 rfl (by decide +kernel)
  have h29 : Checked 292865 928 456 := appendCheck h28 293761 17 rfl (by decide +kernel)
  have h30 : Checked 292865 960 471 := appendCheck h29 293793 15 rfl (by decide +kernel)
  have h31 : Checked 292865 992 485 := appendCheck h30 293825 14 rfl (by decide +kernel)
  have h32 : Checked 292865 1024 500 := appendCheck h31 293857 15 rfl (by decide +kernel)
  have h33 : Checked 292865 1056 511 := appendCheck h32 293889 11 rfl (by decide +kernel)
  have h34 : Checked 292865 1088 527 := appendCheck h33 293921 16 rfl (by decide +kernel)
  have h35 : Checked 292865 1120 541 := appendCheck h34 293953 14 rfl (by decide +kernel)
  have h36 : Checked 292865 1152 556 := appendCheck h35 293985 15 rfl (by decide +kernel)
  have h37 : Checked 292865 1184 570 := appendCheck h36 294017 14 rfl (by decide +kernel)
  have h38 : Checked 292865 1216 583 := appendCheck h37 294049 13 rfl (by decide +kernel)
  have h39 : Checked 292865 1248 598 := appendCheck h38 294081 15 rfl (by decide +kernel)
  have h40 : Checked 292865 1280 613 := appendCheck h39 294113 15 rfl (by decide +kernel)
  have h41 : Checked 292865 1312 628 := appendCheck h40 294145 15 rfl (by decide +kernel)
  have h42 : Checked 292865 1344 643 := appendCheck h41 294177 15 rfl (by decide +kernel)
  have h43 : Checked 292865 1376 654 := appendCheck h42 294209 11 rfl (by decide +kernel)
  have h44 : Checked 292865 1408 671 := appendCheck h43 294241 17 rfl (by decide +kernel)
  have h45 : Checked 292865 1440 683 := appendCheck h44 294273 12 rfl (by decide +kernel)
  have h46 : Checked 292865 1472 701 := appendCheck h45 294305 18 rfl (by decide +kernel)
  have h47 : Checked 292865 1504 715 := appendCheck h46 294337 14 rfl (by decide +kernel)
  have h48 : Checked 292865 1536 732 := appendCheck h47 294369 17 rfl (by decide +kernel)
  have h49 : Checked 292865 1568 746 := appendCheck h48 294401 14 rfl (by decide +kernel)
  have h50 : Checked 292865 1600 761 := appendCheck h49 294433 15 rfl (by decide +kernel)
  have h51 : Checked 292865 1632 776 := appendCheck h50 294465 15 rfl (by decide +kernel)
  have h52 : Checked 292865 1664 791 := appendCheck h51 294497 15 rfl (by decide +kernel)
  have h53 : Checked 292865 1696 805 := appendCheck h52 294529 14 rfl (by decide +kernel)
  have h54 : Checked 292865 1728 821 := appendCheck h53 294561 16 rfl (by decide +kernel)
  have h55 : Checked 292865 1760 836 := appendCheck h54 294593 15 rfl (by decide +kernel)
  have h56 : Checked 292865 1792 853 := appendCheck h55 294625 17 rfl (by decide +kernel)
  have h57 : Checked 292865 1824 868 := appendCheck h56 294657 15 rfl (by decide +kernel)
  have h58 : Checked 292865 1856 885 := appendCheck h57 294689 17 rfl (by decide +kernel)
  have h59 : Checked 292865 1888 902 := appendCheck h58 294721 17 rfl (by decide +kernel)
  have h60 : Checked 292865 1920 921 := appendCheck h59 294753 19 rfl (by decide +kernel)
  have h61 : Checked 292865 1952 934 := appendCheck h60 294785 13 rfl (by decide +kernel)
  have h62 : Checked 292865 1984 946 := appendCheck h61 294817 12 rfl (by decide +kernel)
  have h63 : Checked 292865 2016 958 := appendCheck h62 294849 12 rfl (by decide +kernel)
  have h64 : Checked 292865 2048 974 := appendCheck h63 294881 16 rfl (by decide +kernel)
  exact h64

theorem sharp (i j d : Nat)
    (h : valueAt i < 1024 ∧ valueAt j < 1024 ∧
      valueAt i = valueAt j + d) :
    H i = H j + d := by
  rw [(valueAt_ok i h.1).2, (valueAt_ok j h.2.1).2]
  exact h.2.2

theorem sharp_1 : H 293921 = H 293922 + 261 := by
  exact sharp 293921 293922 261 (by decide +kernel)

theorem sharp_2 : H 293017 = H 293016 + 243 := by
  exact sharp 293017 293016 243 (by decide +kernel)

theorem result (r : Nat → Nat → State) (e : r = run) :
    let f := fun n : Nat => (r 500 n).2.1 + (r 500 n).2.2
    let A := fun n : Nat =>
      f (n + 1) ≤ f n + 243 ∧ f n ≤ f (n + 1) + 261
    (∀ n : Nat, 292865 ≤ n → n ≤ 294912 →
      (r 500 n).1 = 1 ∧ (r 500 (n + 1)).1 = 1 ∧ A n) ∧
    f 293921 = f 293922 + 261 ∧
    f 293017 = f 293016 + 243 ∧
    ((List.range 2048).filter
      (fun i => f (292865 + i) == f (292865 + i + 1))).length = 974 := by
  subst r
  have hv := checked_sound allBlocks (by decide)
  refine ⟨?_, sharp_1, sharp_2, hv.2⟩
  intro n hn hn'
  have hu : n < 294913 := Nat.lt_succ_of_le hn'
  exact hv.1 n hn hu

end CertProof

theorem Conjectures.Collatz.AdjacentWindows0143Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let H := fun n : Nat => (run 500 n).2.1 + (run 500 n).2.2; let A := fun n : Nat => H (n+1) ≤ H n + 243 ∧ H n ≤ H (n+1) + 261; (∀ n : Nat, 292865 ≤ n → n ≤ 294912 → (run 500 n).1 = 1 ∧ (run 500 (n+1)).1 = 1 ∧ A n) ∧ H 293921 = H 293922 + 261 ∧ H 293017 = H 293016 + 243 ∧ ((List.range 2048).filter (fun i => H (292865+i) == H (292865+i+1))).length = 974) := by
  intro step run
  exact CertProof.result run rfl
