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
  (H (n + 1) ≤ H n + 261 ∧ H n ≤ H (n + 1) + 282)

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
  if x < 1024 ∧ y < 1024 ∧ y ≤ x + 261 ∧ x ≤ y + 282 then
    (if x == y then 1 else 0)
  else 1024

noncomputable def pairAt (n : Nat) : Nat :=
  pairCost (valueAt n) (valueAt (n + 1))

theorem pairAt_ok (n : Nat) (h : pairAt n < 1024) :
    Good n ∧ pairAt n = (if H n == H (n + 1) then 1 else 0) := by
  unfold pairAt pairCost at h ⊢
  by_cases hc :
      valueAt n < 1024 ∧ valueAt (n + 1) < 1024 ∧
      valueAt (n + 1) ≤ valueAt n + 261 ∧
      valueAt n ≤ valueAt (n + 1) + 282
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

theorem allBlocks : Checked 274433 2048 971 := by
  have h0 : Checked 274433 0 0 := emptyCheck 274433
  have h1 : Checked 274433 32 11 := appendCheck h0 274433 11 rfl (by decide +kernel)
  have h2 : Checked 274433 64 28 := appendCheck h1 274465 17 rfl (by decide +kernel)
  have h3 : Checked 274433 96 40 := appendCheck h2 274497 12 rfl (by decide +kernel)
  have h4 : Checked 274433 128 55 := appendCheck h3 274529 15 rfl (by decide +kernel)
  have h5 : Checked 274433 160 72 := appendCheck h4 274561 17 rfl (by decide +kernel)
  have h6 : Checked 274433 192 87 := appendCheck h5 274593 15 rfl (by decide +kernel)
  have h7 : Checked 274433 224 106 := appendCheck h6 274625 19 rfl (by decide +kernel)
  have h8 : Checked 274433 256 121 := appendCheck h7 274657 15 rfl (by decide +kernel)
  have h9 : Checked 274433 288 133 := appendCheck h8 274689 12 rfl (by decide +kernel)
  have h10 : Checked 274433 320 147 := appendCheck h9 274721 14 rfl (by decide +kernel)
  have h11 : Checked 274433 352 159 := appendCheck h10 274753 12 rfl (by decide +kernel)
  have h12 : Checked 274433 384 175 := appendCheck h11 274785 16 rfl (by decide +kernel)
  have h13 : Checked 274433 416 195 := appendCheck h12 274817 20 rfl (by decide +kernel)
  have h14 : Checked 274433 448 213 := appendCheck h13 274849 18 rfl (by decide +kernel)
  have h15 : Checked 274433 480 227 := appendCheck h14 274881 14 rfl (by decide +kernel)
  have h16 : Checked 274433 512 241 := appendCheck h15 274913 14 rfl (by decide +kernel)
  have h17 : Checked 274433 544 256 := appendCheck h16 274945 15 rfl (by decide +kernel)
  have h18 : Checked 274433 576 272 := appendCheck h17 274977 16 rfl (by decide +kernel)
  have h19 : Checked 274433 608 286 := appendCheck h18 275009 14 rfl (by decide +kernel)
  have h20 : Checked 274433 640 302 := appendCheck h19 275041 16 rfl (by decide +kernel)
  have h21 : Checked 274433 672 320 := appendCheck h20 275073 18 rfl (by decide +kernel)
  have h22 : Checked 274433 704 334 := appendCheck h21 275105 14 rfl (by decide +kernel)
  have h23 : Checked 274433 736 350 := appendCheck h22 275137 16 rfl (by decide +kernel)
  have h24 : Checked 274433 768 362 := appendCheck h23 275169 12 rfl (by decide +kernel)
  have h25 : Checked 274433 800 377 := appendCheck h24 275201 15 rfl (by decide +kernel)
  have h26 : Checked 274433 832 392 := appendCheck h25 275233 15 rfl (by decide +kernel)
  have h27 : Checked 274433 864 409 := appendCheck h26 275265 17 rfl (by decide +kernel)
  have h28 : Checked 274433 896 427 := appendCheck h27 275297 18 rfl (by decide +kernel)
  have h29 : Checked 274433 928 441 := appendCheck h28 275329 14 rfl (by decide +kernel)
  have h30 : Checked 274433 960 459 := appendCheck h29 275361 18 rfl (by decide +kernel)
  have h31 : Checked 274433 992 475 := appendCheck h30 275393 16 rfl (by decide +kernel)
  have h32 : Checked 274433 1024 488 := appendCheck h31 275425 13 rfl (by decide +kernel)
  have h33 : Checked 274433 1056 501 := appendCheck h32 275457 13 rfl (by decide +kernel)
  have h34 : Checked 274433 1088 513 := appendCheck h33 275489 12 rfl (by decide +kernel)
  have h35 : Checked 274433 1120 532 := appendCheck h34 275521 19 rfl (by decide +kernel)
  have h36 : Checked 274433 1152 548 := appendCheck h35 275553 16 rfl (by decide +kernel)
  have h37 : Checked 274433 1184 563 := appendCheck h36 275585 15 rfl (by decide +kernel)
  have h38 : Checked 274433 1216 578 := appendCheck h37 275617 15 rfl (by decide +kernel)
  have h39 : Checked 274433 1248 597 := appendCheck h38 275649 19 rfl (by decide +kernel)
  have h40 : Checked 274433 1280 609 := appendCheck h39 275681 12 rfl (by decide +kernel)
  have h41 : Checked 274433 1312 621 := appendCheck h40 275713 12 rfl (by decide +kernel)
  have h42 : Checked 274433 1344 639 := appendCheck h41 275745 18 rfl (by decide +kernel)
  have h43 : Checked 274433 1376 655 := appendCheck h42 275777 16 rfl (by decide +kernel)
  have h44 : Checked 274433 1408 672 := appendCheck h43 275809 17 rfl (by decide +kernel)
  have h45 : Checked 274433 1440 685 := appendCheck h44 275841 13 rfl (by decide +kernel)
  have h46 : Checked 274433 1472 699 := appendCheck h45 275873 14 rfl (by decide +kernel)
  have h47 : Checked 274433 1504 714 := appendCheck h46 275905 15 rfl (by decide +kernel)
  have h48 : Checked 274433 1536 729 := appendCheck h47 275937 15 rfl (by decide +kernel)
  have h49 : Checked 274433 1568 743 := appendCheck h48 275969 14 rfl (by decide +kernel)
  have h50 : Checked 274433 1600 758 := appendCheck h49 276001 15 rfl (by decide +kernel)
  have h51 : Checked 274433 1632 772 := appendCheck h50 276033 14 rfl (by decide +kernel)
  have h52 : Checked 274433 1664 783 := appendCheck h51 276065 11 rfl (by decide +kernel)
  have h53 : Checked 274433 1696 804 := appendCheck h52 276097 21 rfl (by decide +kernel)
  have h54 : Checked 274433 1728 821 := appendCheck h53 276129 17 rfl (by decide +kernel)
  have h55 : Checked 274433 1760 835 := appendCheck h54 276161 14 rfl (by decide +kernel)
  have h56 : Checked 274433 1792 854 := appendCheck h55 276193 19 rfl (by decide +kernel)
  have h57 : Checked 274433 1824 868 := appendCheck h56 276225 14 rfl (by decide +kernel)
  have h58 : Checked 274433 1856 882 := appendCheck h57 276257 14 rfl (by decide +kernel)
  have h59 : Checked 274433 1888 896 := appendCheck h58 276289 14 rfl (by decide +kernel)
  have h60 : Checked 274433 1920 911 := appendCheck h59 276321 15 rfl (by decide +kernel)
  have h61 : Checked 274433 1952 925 := appendCheck h60 276353 14 rfl (by decide +kernel)
  have h62 : Checked 274433 1984 941 := appendCheck h61 276385 16 rfl (by decide +kernel)
  have h63 : Checked 274433 2016 957 := appendCheck h62 276417 16 rfl (by decide +kernel)
  have h64 : Checked 274433 2048 971 := appendCheck h63 276449 14 rfl (by decide +kernel)
  exact h64

theorem sharp (i j d : Nat)
    (h : valueAt i < 1024 ∧ valueAt j < 1024 ∧
      valueAt i = valueAt j + d) :
    H i = H j + d := by
  rw [(valueAt_ok i h.1).2, (valueAt_ok j h.2.1).2]
  exact h.2.2

theorem sharp_1 : H 275199 = H 275200 + 282 := by
  exact sharp 275199 275200 282 (by decide +kernel)

theorem sharp_2 : H 275239 = H 275238 + 261 := by
  exact sharp 275239 275238 261 (by decide +kernel)

theorem result (r : Nat → Nat → State) (e : r = run) :
    let f := fun n : Nat => (r 500 n).2.1 + (r 500 n).2.2
    let A := fun n : Nat =>
      f (n + 1) ≤ f n + 261 ∧ f n ≤ f (n + 1) + 282
    (∀ n : Nat, 274433 ≤ n → n ≤ 276480 →
      (r 500 n).1 = 1 ∧ (r 500 (n + 1)).1 = 1 ∧ A n) ∧
    f 275199 = f 275200 + 282 ∧
    f 275239 = f 275238 + 261 ∧
    ((List.range 2048).filter
      (fun i => f (274433 + i) == f (274433 + i + 1))).length = 971 := by
  subst r
  have hv := checked_sound allBlocks (by decide)
  refine ⟨?_, sharp_1, sharp_2, hv.2⟩
  intro n hn hn'
  have hu : n < 276481 := Nat.lt_succ_of_le hn'
  exact hv.1 n hn hu

end CertProof

theorem Conjectures.Collatz.AdjacentWindows0134Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let H := fun n : Nat => (run 500 n).2.1 + (run 500 n).2.2; let A := fun n : Nat => H (n+1) ≤ H n + 261 ∧ H n ≤ H (n+1) + 282; (∀ n : Nat, 274433 ≤ n → n ≤ 276480 → (run 500 n).1 = 1 ∧ (run 500 (n+1)).1 = 1 ∧ A n) ∧ H 275199 = H 275200 + 282 ∧ H 275239 = H 275238 + 261 ∧ ((List.range 2048).filter (fun i => H (274433+i) == H (274433+i+1))).length = 971) := by
  intro step run
  exact CertProof.result run rfl
