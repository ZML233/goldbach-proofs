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
  (H (n + 1) ≤ H n + 305 ∧ H n ≤ H (n + 1) + 261)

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
  if x < 4096 ∧ y < 4096 ∧ y ≤ x + 305 ∧ x ≤ y + 261 then
    (if x == y then 1 else 0)
  else 4096

noncomputable def pairAt (n : Nat) : Nat :=
  pairCost (valueAt n) (valueAt (n + 1))

theorem pairAt_ok (n : Nat) (h : pairAt n < 4096) :
    Good n ∧ pairAt n = (if H n == H (n + 1) then 1 else 0) := by
  unfold pairAt pairCost at h ⊢
  by_cases hc :
      valueAt n < 4096 ∧ valueAt (n + 1) < 4096 ∧
      valueAt (n + 1) ≤ valueAt n + 305 ∧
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

theorem allBlocks : Checked 231425 2048 971 := by
  have h0 : Checked 231425 0 0 := emptyCheck 231425
  have h1 : Checked 231425 32 21 := appendCheck h0 231425 21 rfl (by decide +kernel)
  have h2 : Checked 231425 64 39 := appendCheck h1 231457 18 rfl (by decide +kernel)
  have h3 : Checked 231425 96 55 := appendCheck h2 231489 16 rfl (by decide +kernel)
  have h4 : Checked 231425 128 66 := appendCheck h3 231521 11 rfl (by decide +kernel)
  have h5 : Checked 231425 160 78 := appendCheck h4 231553 12 rfl (by decide +kernel)
  have h6 : Checked 231425 192 95 := appendCheck h5 231585 17 rfl (by decide +kernel)
  have h7 : Checked 231425 224 114 := appendCheck h6 231617 19 rfl (by decide +kernel)
  have h8 : Checked 231425 256 125 := appendCheck h7 231649 11 rfl (by decide +kernel)
  have h9 : Checked 231425 288 136 := appendCheck h8 231681 11 rfl (by decide +kernel)
  have h10 : Checked 231425 320 151 := appendCheck h9 231713 15 rfl (by decide +kernel)
  have h11 : Checked 231425 352 170 := appendCheck h10 231745 19 rfl (by decide +kernel)
  have h12 : Checked 231425 384 185 := appendCheck h11 231777 15 rfl (by decide +kernel)
  have h13 : Checked 231425 416 204 := appendCheck h12 231809 19 rfl (by decide +kernel)
  have h14 : Checked 231425 448 223 := appendCheck h13 231841 19 rfl (by decide +kernel)
  have h15 : Checked 231425 480 235 := appendCheck h14 231873 12 rfl (by decide +kernel)
  have h16 : Checked 231425 512 245 := appendCheck h15 231905 10 rfl (by decide +kernel)
  have h17 : Checked 231425 544 257 := appendCheck h16 231937 12 rfl (by decide +kernel)
  have h18 : Checked 231425 576 275 := appendCheck h17 231969 18 rfl (by decide +kernel)
  have h19 : Checked 231425 608 289 := appendCheck h18 232001 14 rfl (by decide +kernel)
  have h20 : Checked 231425 640 301 := appendCheck h19 232033 12 rfl (by decide +kernel)
  have h21 : Checked 231425 672 313 := appendCheck h20 232065 12 rfl (by decide +kernel)
  have h22 : Checked 231425 704 332 := appendCheck h21 232097 19 rfl (by decide +kernel)
  have h23 : Checked 231425 736 345 := appendCheck h22 232129 13 rfl (by decide +kernel)
  have h24 : Checked 231425 768 358 := appendCheck h23 232161 13 rfl (by decide +kernel)
  have h25 : Checked 231425 800 376 := appendCheck h24 232193 18 rfl (by decide +kernel)
  have h26 : Checked 231425 832 391 := appendCheck h25 232225 15 rfl (by decide +kernel)
  have h27 : Checked 231425 864 406 := appendCheck h26 232257 15 rfl (by decide +kernel)
  have h28 : Checked 231425 896 421 := appendCheck h27 232289 15 rfl (by decide +kernel)
  have h29 : Checked 231425 928 440 := appendCheck h28 232321 19 rfl (by decide +kernel)
  have h30 : Checked 231425 960 460 := appendCheck h29 232353 20 rfl (by decide +kernel)
  have h31 : Checked 231425 992 475 := appendCheck h30 232385 15 rfl (by decide +kernel)
  have h32 : Checked 231425 1024 486 := appendCheck h31 232417 11 rfl (by decide +kernel)
  have h33 : Checked 231425 1056 498 := appendCheck h32 232449 12 rfl (by decide +kernel)
  have h34 : Checked 231425 1088 525 := appendCheck h33 232481 27 rfl (by decide +kernel)
  have h35 : Checked 231425 1120 538 := appendCheck h34 232513 13 rfl (by decide +kernel)
  have h36 : Checked 231425 1152 554 := appendCheck h35 232545 16 rfl (by decide +kernel)
  have h37 : Checked 231425 1184 568 := appendCheck h36 232577 14 rfl (by decide +kernel)
  have h38 : Checked 231425 1216 580 := appendCheck h37 232609 12 rfl (by decide +kernel)
  have h39 : Checked 231425 1248 599 := appendCheck h38 232641 19 rfl (by decide +kernel)
  have h40 : Checked 231425 1280 613 := appendCheck h39 232673 14 rfl (by decide +kernel)
  have h41 : Checked 231425 1312 627 := appendCheck h40 232705 14 rfl (by decide +kernel)
  have h42 : Checked 231425 1344 643 := appendCheck h41 232737 16 rfl (by decide +kernel)
  have h43 : Checked 231425 1376 661 := appendCheck h42 232769 18 rfl (by decide +kernel)
  have h44 : Checked 231425 1408 675 := appendCheck h43 232801 14 rfl (by decide +kernel)
  have h45 : Checked 231425 1440 692 := appendCheck h44 232833 17 rfl (by decide +kernel)
  have h46 : Checked 231425 1472 713 := appendCheck h45 232865 21 rfl (by decide +kernel)
  have h47 : Checked 231425 1504 727 := appendCheck h46 232897 14 rfl (by decide +kernel)
  have h48 : Checked 231425 1536 740 := appendCheck h47 232929 13 rfl (by decide +kernel)
  have h49 : Checked 231425 1568 761 := appendCheck h48 232961 21 rfl (by decide +kernel)
  have h50 : Checked 231425 1600 781 := appendCheck h49 232993 20 rfl (by decide +kernel)
  have h51 : Checked 231425 1632 796 := appendCheck h50 233025 15 rfl (by decide +kernel)
  have h52 : Checked 231425 1664 811 := appendCheck h51 233057 15 rfl (by decide +kernel)
  have h53 : Checked 231425 1696 825 := appendCheck h52 233089 14 rfl (by decide +kernel)
  have h54 : Checked 231425 1728 838 := appendCheck h53 233121 13 rfl (by decide +kernel)
  have h55 : Checked 231425 1760 851 := appendCheck h54 233153 13 rfl (by decide +kernel)
  have h56 : Checked 231425 1792 865 := appendCheck h55 233185 14 rfl (by decide +kernel)
  have h57 : Checked 231425 1824 876 := appendCheck h56 233217 11 rfl (by decide +kernel)
  have h58 : Checked 231425 1856 892 := appendCheck h57 233249 16 rfl (by decide +kernel)
  have h59 : Checked 231425 1888 906 := appendCheck h58 233281 14 rfl (by decide +kernel)
  have h60 : Checked 231425 1920 918 := appendCheck h59 233313 12 rfl (by decide +kernel)
  have h61 : Checked 231425 1952 933 := appendCheck h60 233345 15 rfl (by decide +kernel)
  have h62 : Checked 231425 1984 947 := appendCheck h61 233377 14 rfl (by decide +kernel)
  have h63 : Checked 231425 2016 958 := appendCheck h62 233409 11 rfl (by decide +kernel)
  have h64 : Checked 231425 2048 971 := appendCheck h63 233441 13 rfl (by decide +kernel)
  exact h64

theorem sharp (i j d : Nat)
    (h : valueAt i < 4096 ∧ valueAt j < 4096 ∧
      valueAt i = valueAt j + d) :
    H i = H j + d := by
  rw [(valueAt_ok i h.1).2, (valueAt_ok j h.2.1).2]
  exact h.2.2

theorem sharp_1 : H 232233 = H 232234 + 261 := by
  exact sharp 232233 232234 261 (by decide +kernel)

theorem sharp_2 : H 233191 = H 233190 + 305 := by
  exact sharp 233191 233190 305 (by decide +kernel)

theorem result (r : Nat → Nat → State) (e : r = run) :
    let f := fun n : Nat => (r 500 n).2.1 + (r 500 n).2.2
    let A := fun n : Nat =>
      f (n + 1) ≤ f n + 305 ∧ f n ≤ f (n + 1) + 261
    (∀ n : Nat, 231425 ≤ n → n ≤ 233472 →
      (r 500 n).1 = 1 ∧ (r 500 (n + 1)).1 = 1 ∧ A n) ∧
    f 232233 = f 232234 + 261 ∧
    f 233191 = f 233190 + 305 ∧
    ((List.range 2048).filter
      (fun i => f (231425 + i) == f (231425 + i + 1))).length = 971 := by
  subst r
  have hv := checked_sound allBlocks (by decide)
  refine ⟨?_, sharp_1, sharp_2, hv.2⟩
  intro n hn hn'
  have hu : n < 233473 := Nat.lt_succ_of_le hn'
  exact hv.1 n hn hu

end CertProof

theorem Conjectures.Collatz.AdjacentWindows0113Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let H := fun n : Nat => (run 500 n).2.1 + (run 500 n).2.2; let A := fun n : Nat => H (n+1) ≤ H n + 305 ∧ H n ≤ H (n+1) + 261; (∀ n : Nat, 231425 ≤ n → n ≤ 233472 → (run 500 n).1 = 1 ∧ (run 500 (n+1)).1 = 1 ∧ A n) ∧ H 232233 = H 232234 + 261 ∧ H 233191 = H 233190 + 305 ∧ ((List.range 2048).filter (fun i => H (231425+i) == H (231425+i+1))).length = 971) := by
  intro step run
  exact CertProof.result run rfl
