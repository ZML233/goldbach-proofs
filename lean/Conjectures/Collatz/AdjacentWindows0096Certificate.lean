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
  (H (n + 1) ≤ H n + 243 ∧ H n ≤ H (n + 1) + 256)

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
  if x < 4096 ∧ y < 4096 ∧ y ≤ x + 243 ∧ x ≤ y + 256 then
    (if x == y then 1 else 0)
  else 4096

noncomputable def pairAt (n : Nat) : Nat :=
  pairCost (valueAt n) (valueAt (n + 1))

theorem pairAt_ok (n : Nat) (h : pairAt n < 4096) :
    Good n ∧ pairAt n = (if H n == H (n + 1) then 1 else 0) := by
  unfold pairAt pairCost at h ⊢
  by_cases hc :
      valueAt n < 4096 ∧ valueAt (n + 1) < 4096 ∧
      valueAt (n + 1) ≤ valueAt n + 243 ∧
      valueAt n ≤ valueAt (n + 1) + 256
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

theorem allBlocks : Checked 196609 2048 978 := by
  have h0 : Checked 196609 0 0 := emptyCheck 196609
  have h1 : Checked 196609 32 20 := appendCheck h0 196609 20 rfl (by decide +kernel)
  have h2 : Checked 196609 64 31 := appendCheck h1 196641 11 rfl (by decide +kernel)
  have h3 : Checked 196609 96 44 := appendCheck h2 196673 13 rfl (by decide +kernel)
  have h4 : Checked 196609 128 57 := appendCheck h3 196705 13 rfl (by decide +kernel)
  have h5 : Checked 196609 160 71 := appendCheck h4 196737 14 rfl (by decide +kernel)
  have h6 : Checked 196609 192 85 := appendCheck h5 196769 14 rfl (by decide +kernel)
  have h7 : Checked 196609 224 97 := appendCheck h6 196801 12 rfl (by decide +kernel)
  have h8 : Checked 196609 256 110 := appendCheck h7 196833 13 rfl (by decide +kernel)
  have h9 : Checked 196609 288 121 := appendCheck h8 196865 11 rfl (by decide +kernel)
  have h10 : Checked 196609 320 140 := appendCheck h9 196897 19 rfl (by decide +kernel)
  have h11 : Checked 196609 352 150 := appendCheck h10 196929 10 rfl (by decide +kernel)
  have h12 : Checked 196609 384 164 := appendCheck h11 196961 14 rfl (by decide +kernel)
  have h13 : Checked 196609 416 180 := appendCheck h12 196993 16 rfl (by decide +kernel)
  have h14 : Checked 196609 448 193 := appendCheck h13 197025 13 rfl (by decide +kernel)
  have h15 : Checked 196609 480 210 := appendCheck h14 197057 17 rfl (by decide +kernel)
  have h16 : Checked 196609 512 225 := appendCheck h15 197089 15 rfl (by decide +kernel)
  have h17 : Checked 196609 544 242 := appendCheck h16 197121 17 rfl (by decide +kernel)
  have h18 : Checked 196609 576 258 := appendCheck h17 197153 16 rfl (by decide +kernel)
  have h19 : Checked 196609 608 274 := appendCheck h18 197185 16 rfl (by decide +kernel)
  have h20 : Checked 196609 640 298 := appendCheck h19 197217 24 rfl (by decide +kernel)
  have h21 : Checked 196609 672 315 := appendCheck h20 197249 17 rfl (by decide +kernel)
  have h22 : Checked 196609 704 330 := appendCheck h21 197281 15 rfl (by decide +kernel)
  have h23 : Checked 196609 736 343 := appendCheck h22 197313 13 rfl (by decide +kernel)
  have h24 : Checked 196609 768 358 := appendCheck h23 197345 15 rfl (by decide +kernel)
  have h25 : Checked 196609 800 370 := appendCheck h24 197377 12 rfl (by decide +kernel)
  have h26 : Checked 196609 832 388 := appendCheck h25 197409 18 rfl (by decide +kernel)
  have h27 : Checked 196609 864 405 := appendCheck h26 197441 17 rfl (by decide +kernel)
  have h28 : Checked 196609 896 421 := appendCheck h27 197473 16 rfl (by decide +kernel)
  have h29 : Checked 196609 928 432 := appendCheck h28 197505 11 rfl (by decide +kernel)
  have h30 : Checked 196609 960 448 := appendCheck h29 197537 16 rfl (by decide +kernel)
  have h31 : Checked 196609 992 465 := appendCheck h30 197569 17 rfl (by decide +kernel)
  have h32 : Checked 196609 1024 484 := appendCheck h31 197601 19 rfl (by decide +kernel)
  have h33 : Checked 196609 1056 499 := appendCheck h32 197633 15 rfl (by decide +kernel)
  have h34 : Checked 196609 1088 517 := appendCheck h33 197665 18 rfl (by decide +kernel)
  have h35 : Checked 196609 1120 531 := appendCheck h34 197697 14 rfl (by decide +kernel)
  have h36 : Checked 196609 1152 544 := appendCheck h35 197729 13 rfl (by decide +kernel)
  have h37 : Checked 196609 1184 560 := appendCheck h36 197761 16 rfl (by decide +kernel)
  have h38 : Checked 196609 1216 573 := appendCheck h37 197793 13 rfl (by decide +kernel)
  have h39 : Checked 196609 1248 593 := appendCheck h38 197825 20 rfl (by decide +kernel)
  have h40 : Checked 196609 1280 608 := appendCheck h39 197857 15 rfl (by decide +kernel)
  have h41 : Checked 196609 1312 626 := appendCheck h40 197889 18 rfl (by decide +kernel)
  have h42 : Checked 196609 1344 644 := appendCheck h41 197921 18 rfl (by decide +kernel)
  have h43 : Checked 196609 1376 657 := appendCheck h42 197953 13 rfl (by decide +kernel)
  have h44 : Checked 196609 1408 673 := appendCheck h43 197985 16 rfl (by decide +kernel)
  have h45 : Checked 196609 1440 685 := appendCheck h44 198017 12 rfl (by decide +kernel)
  have h46 : Checked 196609 1472 700 := appendCheck h45 198049 15 rfl (by decide +kernel)
  have h47 : Checked 196609 1504 717 := appendCheck h46 198081 17 rfl (by decide +kernel)
  have h48 : Checked 196609 1536 728 := appendCheck h47 198113 11 rfl (by decide +kernel)
  have h49 : Checked 196609 1568 742 := appendCheck h48 198145 14 rfl (by decide +kernel)
  have h50 : Checked 196609 1600 757 := appendCheck h49 198177 15 rfl (by decide +kernel)
  have h51 : Checked 196609 1632 771 := appendCheck h50 198209 14 rfl (by decide +kernel)
  have h52 : Checked 196609 1664 788 := appendCheck h51 198241 17 rfl (by decide +kernel)
  have h53 : Checked 196609 1696 806 := appendCheck h52 198273 18 rfl (by decide +kernel)
  have h54 : Checked 196609 1728 820 := appendCheck h53 198305 14 rfl (by decide +kernel)
  have h55 : Checked 196609 1760 834 := appendCheck h54 198337 14 rfl (by decide +kernel)
  have h56 : Checked 196609 1792 851 := appendCheck h55 198369 17 rfl (by decide +kernel)
  have h57 : Checked 196609 1824 864 := appendCheck h56 198401 13 rfl (by decide +kernel)
  have h58 : Checked 196609 1856 877 := appendCheck h57 198433 13 rfl (by decide +kernel)
  have h59 : Checked 196609 1888 888 := appendCheck h58 198465 11 rfl (by decide +kernel)
  have h60 : Checked 196609 1920 908 := appendCheck h59 198497 20 rfl (by decide +kernel)
  have h61 : Checked 196609 1952 926 := appendCheck h60 198529 18 rfl (by decide +kernel)
  have h62 : Checked 196609 1984 944 := appendCheck h61 198561 18 rfl (by decide +kernel)
  have h63 : Checked 196609 2016 960 := appendCheck h62 198593 16 rfl (by decide +kernel)
  have h64 : Checked 196609 2048 978 := appendCheck h63 198625 18 rfl (by decide +kernel)
  exact h64

theorem sharp (i j d : Nat)
    (h : valueAt i < 4096 ∧ valueAt j < 4096 ∧
      valueAt i = valueAt j + d) :
    H i = H j + d := by
  rw [(valueAt_ok i h.1).2, (valueAt_ok j h.2.1).2]
  exact h.2.2

theorem sharp_1 : H 198135 = H 198136 + 256 := by
  exact sharp 198135 198136 256 (by decide +kernel)

theorem sharp_2 : H 196655 = H 196654 + 243 := by
  exact sharp 196655 196654 243 (by decide +kernel)

theorem result (r : Nat → Nat → State) (e : r = run) :
    let f := fun n : Nat => (r 500 n).2.1 + (r 500 n).2.2
    let A := fun n : Nat =>
      f (n + 1) ≤ f n + 243 ∧ f n ≤ f (n + 1) + 256
    (∀ n : Nat, 196609 ≤ n → n ≤ 198656 →
      (r 500 n).1 = 1 ∧ (r 500 (n + 1)).1 = 1 ∧ A n) ∧
    f 198135 = f 198136 + 256 ∧
    f 196655 = f 196654 + 243 ∧
    ((List.range 2048).filter
      (fun i => f (196609 + i) == f (196609 + i + 1))).length = 978 := by
  subst r
  have hv := checked_sound allBlocks (by decide)
  refine ⟨?_, sharp_1, sharp_2, hv.2⟩
  intro n hn hn'
  have hu : n < 198657 := Nat.lt_succ_of_le hn'
  exact hv.1 n hn hu

end CertProof

theorem Conjectures.Collatz.AdjacentWindows0096Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let H := fun n : Nat => (run 500 n).2.1 + (run 500 n).2.2; let A := fun n : Nat => H (n+1) ≤ H n + 243 ∧ H n ≤ H (n+1) + 256; (∀ n : Nat, 196609 ≤ n → n ≤ 198656 → (run 500 n).1 = 1 ∧ (run 500 (n+1)).1 = 1 ∧ A n) ∧ H 198135 = H 198136 + 256 ∧ H 196655 = H 196654 + 243 ∧ ((List.range 2048).filter (fun i => H (196609+i) == H (196609+i+1))).length = 978) := by
  intro step run
  exact CertProof.result run rfl
