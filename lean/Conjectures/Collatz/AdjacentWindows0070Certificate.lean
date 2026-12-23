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
  (H (n + 1) ≤ H n + 282 ∧ H n ≤ H (n + 1) + 251)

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
  if x < 4096 ∧ y < 4096 ∧ y ≤ x + 282 ∧ x ≤ y + 251 then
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
      valueAt n ≤ valueAt (n + 1) + 251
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

theorem allBlocks : Checked 143361 2048 961 := by
  have h0 : Checked 143361 0 0 := emptyCheck 143361
  have h1 : Checked 143361 32 14 := appendCheck h0 143361 14 rfl (by decide +kernel)
  have h2 : Checked 143361 64 25 := appendCheck h1 143393 11 rfl (by decide +kernel)
  have h3 : Checked 143361 96 38 := appendCheck h2 143425 13 rfl (by decide +kernel)
  have h4 : Checked 143361 128 53 := appendCheck h3 143457 15 rfl (by decide +kernel)
  have h5 : Checked 143361 160 65 := appendCheck h4 143489 12 rfl (by decide +kernel)
  have h6 : Checked 143361 192 79 := appendCheck h5 143521 14 rfl (by decide +kernel)
  have h7 : Checked 143361 224 97 := appendCheck h6 143553 18 rfl (by decide +kernel)
  have h8 : Checked 143361 256 108 := appendCheck h7 143585 11 rfl (by decide +kernel)
  have h9 : Checked 143361 288 127 := appendCheck h8 143617 19 rfl (by decide +kernel)
  have h10 : Checked 143361 320 145 := appendCheck h9 143649 18 rfl (by decide +kernel)
  have h11 : Checked 143361 352 158 := appendCheck h10 143681 13 rfl (by decide +kernel)
  have h12 : Checked 143361 384 179 := appendCheck h11 143713 21 rfl (by decide +kernel)
  have h13 : Checked 143361 416 194 := appendCheck h12 143745 15 rfl (by decide +kernel)
  have h14 : Checked 143361 448 212 := appendCheck h13 143777 18 rfl (by decide +kernel)
  have h15 : Checked 143361 480 225 := appendCheck h14 143809 13 rfl (by decide +kernel)
  have h16 : Checked 143361 512 238 := appendCheck h15 143841 13 rfl (by decide +kernel)
  have h17 : Checked 143361 544 251 := appendCheck h16 143873 13 rfl (by decide +kernel)
  have h18 : Checked 143361 576 266 := appendCheck h17 143905 15 rfl (by decide +kernel)
  have h19 : Checked 143361 608 280 := appendCheck h18 143937 14 rfl (by decide +kernel)
  have h20 : Checked 143361 640 297 := appendCheck h19 143969 17 rfl (by decide +kernel)
  have h21 : Checked 143361 672 311 := appendCheck h20 144001 14 rfl (by decide +kernel)
  have h22 : Checked 143361 704 329 := appendCheck h21 144033 18 rfl (by decide +kernel)
  have h23 : Checked 143361 736 344 := appendCheck h22 144065 15 rfl (by decide +kernel)
  have h24 : Checked 143361 768 354 := appendCheck h23 144097 10 rfl (by decide +kernel)
  have h25 : Checked 143361 800 368 := appendCheck h24 144129 14 rfl (by decide +kernel)
  have h26 : Checked 143361 832 385 := appendCheck h25 144161 17 rfl (by decide +kernel)
  have h27 : Checked 143361 864 403 := appendCheck h26 144193 18 rfl (by decide +kernel)
  have h28 : Checked 143361 896 422 := appendCheck h27 144225 19 rfl (by decide +kernel)
  have h29 : Checked 143361 928 439 := appendCheck h28 144257 17 rfl (by decide +kernel)
  have h30 : Checked 143361 960 456 := appendCheck h29 144289 17 rfl (by decide +kernel)
  have h31 : Checked 143361 992 473 := appendCheck h30 144321 17 rfl (by decide +kernel)
  have h32 : Checked 143361 1024 487 := appendCheck h31 144353 14 rfl (by decide +kernel)
  have h33 : Checked 143361 1056 500 := appendCheck h32 144385 13 rfl (by decide +kernel)
  have h34 : Checked 143361 1088 512 := appendCheck h33 144417 12 rfl (by decide +kernel)
  have h35 : Checked 143361 1120 529 := appendCheck h34 144449 17 rfl (by decide +kernel)
  have h36 : Checked 143361 1152 545 := appendCheck h35 144481 16 rfl (by decide +kernel)
  have h37 : Checked 143361 1184 560 := appendCheck h36 144513 15 rfl (by decide +kernel)
  have h38 : Checked 143361 1216 573 := appendCheck h37 144545 13 rfl (by decide +kernel)
  have h39 : Checked 143361 1248 590 := appendCheck h38 144577 17 rfl (by decide +kernel)
  have h40 : Checked 143361 1280 607 := appendCheck h39 144609 17 rfl (by decide +kernel)
  have h41 : Checked 143361 1312 621 := appendCheck h40 144641 14 rfl (by decide +kernel)
  have h42 : Checked 143361 1344 634 := appendCheck h41 144673 13 rfl (by decide +kernel)
  have h43 : Checked 143361 1376 648 := appendCheck h42 144705 14 rfl (by decide +kernel)
  have h44 : Checked 143361 1408 662 := appendCheck h43 144737 14 rfl (by decide +kernel)
  have h45 : Checked 143361 1440 674 := appendCheck h44 144769 12 rfl (by decide +kernel)
  have h46 : Checked 143361 1472 689 := appendCheck h45 144801 15 rfl (by decide +kernel)
  have h47 : Checked 143361 1504 708 := appendCheck h46 144833 19 rfl (by decide +kernel)
  have h48 : Checked 143361 1536 720 := appendCheck h47 144865 12 rfl (by decide +kernel)
  have h49 : Checked 143361 1568 737 := appendCheck h48 144897 17 rfl (by decide +kernel)
  have h50 : Checked 143361 1600 752 := appendCheck h49 144929 15 rfl (by decide +kernel)
  have h51 : Checked 143361 1632 766 := appendCheck h50 144961 14 rfl (by decide +kernel)
  have h52 : Checked 143361 1664 780 := appendCheck h51 144993 14 rfl (by decide +kernel)
  have h53 : Checked 143361 1696 795 := appendCheck h52 145025 15 rfl (by decide +kernel)
  have h54 : Checked 143361 1728 810 := appendCheck h53 145057 15 rfl (by decide +kernel)
  have h55 : Checked 143361 1760 830 := appendCheck h54 145089 20 rfl (by decide +kernel)
  have h56 : Checked 143361 1792 845 := appendCheck h55 145121 15 rfl (by decide +kernel)
  have h57 : Checked 143361 1824 858 := appendCheck h56 145153 13 rfl (by decide +kernel)
  have h58 : Checked 143361 1856 873 := appendCheck h57 145185 15 rfl (by decide +kernel)
  have h59 : Checked 143361 1888 889 := appendCheck h58 145217 16 rfl (by decide +kernel)
  have h60 : Checked 143361 1920 906 := appendCheck h59 145249 17 rfl (by decide +kernel)
  have h61 : Checked 143361 1952 920 := appendCheck h60 145281 14 rfl (by decide +kernel)
  have h62 : Checked 143361 1984 933 := appendCheck h61 145313 13 rfl (by decide +kernel)
  have h63 : Checked 143361 2016 947 := appendCheck h62 145345 14 rfl (by decide +kernel)
  have h64 : Checked 143361 2048 961 := appendCheck h63 145377 14 rfl (by decide +kernel)
  exact h64

theorem sharp (i j d : Nat)
    (h : valueAt i < 4096 ∧ valueAt j < 4096 ∧
      valueAt i = valueAt j + d) :
    H i = H j + d := by
  rw [(valueAt_ok i h.1).2, (valueAt_ok j h.2.1).2]
  exact h.2.2

theorem sharp_1 : H 144575 = H 144576 + 251 := by
  exact sharp 144575 144576 251 (by decide +kernel)

theorem sharp_2 : H 144283 = H 144282 + 282 := by
  exact sharp 144283 144282 282 (by decide +kernel)

theorem result (r : Nat → Nat → State) (e : r = run) :
    let f := fun n : Nat => (r 500 n).2.1 + (r 500 n).2.2
    let A := fun n : Nat =>
      f (n + 1) ≤ f n + 282 ∧ f n ≤ f (n + 1) + 251
    (∀ n : Nat, 143361 ≤ n → n ≤ 145408 →
      (r 500 n).1 = 1 ∧ (r 500 (n + 1)).1 = 1 ∧ A n) ∧
    f 144575 = f 144576 + 251 ∧
    f 144283 = f 144282 + 282 ∧
    ((List.range 2048).filter
      (fun i => f (143361 + i) == f (143361 + i + 1))).length = 961 := by
  subst r
  have hv := checked_sound allBlocks (by decide)
  refine ⟨?_, sharp_1, sharp_2, hv.2⟩
  intro n hn hn'
  have hu : n < 145409 := Nat.lt_succ_of_le hn'
  exact hv.1 n hn hu

end CertProof

theorem Conjectures.Collatz.AdjacentWindows0070Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let H := fun n : Nat => (run 500 n).2.1 + (run 500 n).2.2; let A := fun n : Nat => H (n+1) ≤ H n + 282 ∧ H n ≤ H (n+1) + 251; (∀ n : Nat, 143361 ≤ n → n ≤ 145408 → (run 500 n).1 = 1 ∧ (run 500 (n+1)).1 = 1 ∧ A n) ∧ H 144575 = H 144576 + 251 ∧ H 144283 = H 144282 + 282 ∧ ((List.range 2048).filter (fun i => H (143361+i) == H (143361+i+1))).length = 961) := by
  intro step run
  exact CertProof.result run rfl
