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
  (H (n + 1) ≤ H n + 243 ∧ H n ≤ H (n + 1) + 300)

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
  if x < 1024 ∧ y < 1024 ∧ y ≤ x + 243 ∧ x ≤ y + 300 then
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
      valueAt n ≤ valueAt (n + 1) + 300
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

theorem allBlocks : Checked 245761 2048 951 := by
  have h0 : Checked 245761 0 0 := emptyCheck 245761
  have h1 : Checked 245761 32 13 := appendCheck h0 245761 13 rfl (by decide +kernel)
  have h2 : Checked 245761 64 27 := appendCheck h1 245793 14 rfl (by decide +kernel)
  have h3 : Checked 245761 96 38 := appendCheck h2 245825 11 rfl (by decide +kernel)
  have h4 : Checked 245761 128 51 := appendCheck h3 245857 13 rfl (by decide +kernel)
  have h5 : Checked 245761 160 65 := appendCheck h4 245889 14 rfl (by decide +kernel)
  have h6 : Checked 245761 192 77 := appendCheck h5 245921 12 rfl (by decide +kernel)
  have h7 : Checked 245761 224 92 := appendCheck h6 245953 15 rfl (by decide +kernel)
  have h8 : Checked 245761 256 105 := appendCheck h7 245985 13 rfl (by decide +kernel)
  have h9 : Checked 245761 288 119 := appendCheck h8 246017 14 rfl (by decide +kernel)
  have h10 : Checked 245761 320 140 := appendCheck h9 246049 21 rfl (by decide +kernel)
  have h11 : Checked 245761 352 158 := appendCheck h10 246081 18 rfl (by decide +kernel)
  have h12 : Checked 245761 384 171 := appendCheck h11 246113 13 rfl (by decide +kernel)
  have h13 : Checked 245761 416 188 := appendCheck h12 246145 17 rfl (by decide +kernel)
  have h14 : Checked 245761 448 203 := appendCheck h13 246177 15 rfl (by decide +kernel)
  have h15 : Checked 245761 480 218 := appendCheck h14 246209 15 rfl (by decide +kernel)
  have h16 : Checked 245761 512 236 := appendCheck h15 246241 18 rfl (by decide +kernel)
  have h17 : Checked 245761 544 251 := appendCheck h16 246273 15 rfl (by decide +kernel)
  have h18 : Checked 245761 576 267 := appendCheck h17 246305 16 rfl (by decide +kernel)
  have h19 : Checked 245761 608 283 := appendCheck h18 246337 16 rfl (by decide +kernel)
  have h20 : Checked 245761 640 297 := appendCheck h19 246369 14 rfl (by decide +kernel)
  have h21 : Checked 245761 672 309 := appendCheck h20 246401 12 rfl (by decide +kernel)
  have h22 : Checked 245761 704 322 := appendCheck h21 246433 13 rfl (by decide +kernel)
  have h23 : Checked 245761 736 335 := appendCheck h22 246465 13 rfl (by decide +kernel)
  have h24 : Checked 245761 768 347 := appendCheck h23 246497 12 rfl (by decide +kernel)
  have h25 : Checked 245761 800 360 := appendCheck h24 246529 13 rfl (by decide +kernel)
  have h26 : Checked 245761 832 372 := appendCheck h25 246561 12 rfl (by decide +kernel)
  have h27 : Checked 245761 864 391 := appendCheck h26 246593 19 rfl (by decide +kernel)
  have h28 : Checked 245761 896 408 := appendCheck h27 246625 17 rfl (by decide +kernel)
  have h29 : Checked 245761 928 424 := appendCheck h28 246657 16 rfl (by decide +kernel)
  have h30 : Checked 245761 960 440 := appendCheck h29 246689 16 rfl (by decide +kernel)
  have h31 : Checked 245761 992 453 := appendCheck h30 246721 13 rfl (by decide +kernel)
  have h32 : Checked 245761 1024 470 := appendCheck h31 246753 17 rfl (by decide +kernel)
  have h33 : Checked 245761 1056 487 := appendCheck h32 246785 17 rfl (by decide +kernel)
  have h34 : Checked 245761 1088 498 := appendCheck h33 246817 11 rfl (by decide +kernel)
  have h35 : Checked 245761 1120 510 := appendCheck h34 246849 12 rfl (by decide +kernel)
  have h36 : Checked 245761 1152 523 := appendCheck h35 246881 13 rfl (by decide +kernel)
  have h37 : Checked 245761 1184 539 := appendCheck h36 246913 16 rfl (by decide +kernel)
  have h38 : Checked 245761 1216 556 := appendCheck h37 246945 17 rfl (by decide +kernel)
  have h39 : Checked 245761 1248 569 := appendCheck h38 246977 13 rfl (by decide +kernel)
  have h40 : Checked 245761 1280 580 := appendCheck h39 247009 11 rfl (by decide +kernel)
  have h41 : Checked 245761 1312 593 := appendCheck h40 247041 13 rfl (by decide +kernel)
  have h42 : Checked 245761 1344 609 := appendCheck h41 247073 16 rfl (by decide +kernel)
  have h43 : Checked 245761 1376 625 := appendCheck h42 247105 16 rfl (by decide +kernel)
  have h44 : Checked 245761 1408 639 := appendCheck h43 247137 14 rfl (by decide +kernel)
  have h45 : Checked 245761 1440 650 := appendCheck h44 247169 11 rfl (by decide +kernel)
  have h46 : Checked 245761 1472 666 := appendCheck h45 247201 16 rfl (by decide +kernel)
  have h47 : Checked 245761 1504 683 := appendCheck h46 247233 17 rfl (by decide +kernel)
  have h48 : Checked 245761 1536 699 := appendCheck h47 247265 16 rfl (by decide +kernel)
  have h49 : Checked 245761 1568 711 := appendCheck h48 247297 12 rfl (by decide +kernel)
  have h50 : Checked 245761 1600 731 := appendCheck h49 247329 20 rfl (by decide +kernel)
  have h51 : Checked 245761 1632 745 := appendCheck h50 247361 14 rfl (by decide +kernel)
  have h52 : Checked 245761 1664 758 := appendCheck h51 247393 13 rfl (by decide +kernel)
  have h53 : Checked 245761 1696 772 := appendCheck h52 247425 14 rfl (by decide +kernel)
  have h54 : Checked 245761 1728 787 := appendCheck h53 247457 15 rfl (by decide +kernel)
  have h55 : Checked 245761 1760 805 := appendCheck h54 247489 18 rfl (by decide +kernel)
  have h56 : Checked 245761 1792 820 := appendCheck h55 247521 15 rfl (by decide +kernel)
  have h57 : Checked 245761 1824 835 := appendCheck h56 247553 15 rfl (by decide +kernel)
  have h58 : Checked 245761 1856 856 := appendCheck h57 247585 21 rfl (by decide +kernel)
  have h59 : Checked 245761 1888 873 := appendCheck h58 247617 17 rfl (by decide +kernel)
  have h60 : Checked 245761 1920 885 := appendCheck h59 247649 12 rfl (by decide +kernel)
  have h61 : Checked 245761 1952 905 := appendCheck h60 247681 20 rfl (by decide +kernel)
  have h62 : Checked 245761 1984 926 := appendCheck h61 247713 21 rfl (by decide +kernel)
  have h63 : Checked 245761 2016 940 := appendCheck h62 247745 14 rfl (by decide +kernel)
  have h64 : Checked 245761 2048 951 := appendCheck h63 247777 11 rfl (by decide +kernel)
  exact h64

theorem sharp (i j d : Nat)
    (h : valueAt i < 1024 ∧ valueAt j < 1024 ∧
      valueAt i = valueAt j + d) :
    H i = H j + d := by
  rw [(valueAt_ok i h.1).2, (valueAt_ok j h.2.1).2]
  exact h.2.2

theorem sharp_1 : H 246783 = H 246784 + 300 := by
  exact sharp 246783 246784 300 (by decide +kernel)

theorem sharp_2 : H 247234 = H 247233 + 243 := by
  exact sharp 247234 247233 243 (by decide +kernel)

theorem result (r : Nat → Nat → State) (e : r = run) :
    let f := fun n : Nat => (r 500 n).2.1 + (r 500 n).2.2
    let A := fun n : Nat =>
      f (n + 1) ≤ f n + 243 ∧ f n ≤ f (n + 1) + 300
    (∀ n : Nat, 245761 ≤ n → n ≤ 247808 →
      (r 500 n).1 = 1 ∧ (r 500 (n + 1)).1 = 1 ∧ A n) ∧
    f 246783 = f 246784 + 300 ∧
    f 247234 = f 247233 + 243 ∧
    ((List.range 2048).filter
      (fun i => f (245761 + i) == f (245761 + i + 1))).length = 951 := by
  subst r
  have hv := checked_sound allBlocks (by decide)
  refine ⟨?_, sharp_1, sharp_2, hv.2⟩
  intro n hn hn'
  have hu : n < 247809 := Nat.lt_succ_of_le hn'
  exact hv.1 n hn hu

end CertProof

theorem Conjectures.Collatz.AdjacentWindows0120Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let H := fun n : Nat => (run 500 n).2.1 + (run 500 n).2.2; let A := fun n : Nat => H (n+1) ≤ H n + 243 ∧ H n ≤ H (n+1) + 300; (∀ n : Nat, 245761 ≤ n → n ≤ 247808 → (run 500 n).1 = 1 ∧ (run 500 (n+1)).1 = 1 ∧ A n) ∧ H 246783 = H 246784 + 300 ∧ H 247234 = H 247233 + 243 ∧ ((List.range 2048).filter (fun i => H (245761+i) == H (245761+i+1))).length = 951) := by
  intro step run
  exact CertProof.result run rfl
