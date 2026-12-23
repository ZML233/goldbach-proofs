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
  (H (n + 1) ≤ H n + 274 ∧ H n ≤ H (n + 1) + 336)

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
  if x < 4096 ∧ y < 4096 ∧ y ≤ x + 274 ∧ x ≤ y + 336 then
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
      valueAt n ≤ valueAt (n + 1) + 336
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

theorem allBlocks : Checked 204801 2048 960 := by
  have h0 : Checked 204801 0 0 := emptyCheck 204801
  have h1 : Checked 204801 32 16 := appendCheck h0 204801 16 rfl (by decide +kernel)
  have h2 : Checked 204801 64 31 := appendCheck h1 204833 15 rfl (by decide +kernel)
  have h3 : Checked 204801 96 43 := appendCheck h2 204865 12 rfl (by decide +kernel)
  have h4 : Checked 204801 128 58 := appendCheck h3 204897 15 rfl (by decide +kernel)
  have h5 : Checked 204801 160 71 := appendCheck h4 204929 13 rfl (by decide +kernel)
  have h6 : Checked 204801 192 83 := appendCheck h5 204961 12 rfl (by decide +kernel)
  have h7 : Checked 204801 224 96 := appendCheck h6 204993 13 rfl (by decide +kernel)
  have h8 : Checked 204801 256 113 := appendCheck h7 205025 17 rfl (by decide +kernel)
  have h9 : Checked 204801 288 125 := appendCheck h8 205057 12 rfl (by decide +kernel)
  have h10 : Checked 204801 320 140 := appendCheck h9 205089 15 rfl (by decide +kernel)
  have h11 : Checked 204801 352 155 := appendCheck h10 205121 15 rfl (by decide +kernel)
  have h12 : Checked 204801 384 170 := appendCheck h11 205153 15 rfl (by decide +kernel)
  have h13 : Checked 204801 416 185 := appendCheck h12 205185 15 rfl (by decide +kernel)
  have h14 : Checked 204801 448 205 := appendCheck h13 205217 20 rfl (by decide +kernel)
  have h15 : Checked 204801 480 224 := appendCheck h14 205249 19 rfl (by decide +kernel)
  have h16 : Checked 204801 512 238 := appendCheck h15 205281 14 rfl (by decide +kernel)
  have h17 : Checked 204801 544 258 := appendCheck h16 205313 20 rfl (by decide +kernel)
  have h18 : Checked 204801 576 273 := appendCheck h17 205345 15 rfl (by decide +kernel)
  have h19 : Checked 204801 608 292 := appendCheck h18 205377 19 rfl (by decide +kernel)
  have h20 : Checked 204801 640 306 := appendCheck h19 205409 14 rfl (by decide +kernel)
  have h21 : Checked 204801 672 318 := appendCheck h20 205441 12 rfl (by decide +kernel)
  have h22 : Checked 204801 704 329 := appendCheck h21 205473 11 rfl (by decide +kernel)
  have h23 : Checked 204801 736 346 := appendCheck h22 205505 17 rfl (by decide +kernel)
  have h24 : Checked 204801 768 356 := appendCheck h23 205537 10 rfl (by decide +kernel)
  have h25 : Checked 204801 800 369 := appendCheck h24 205569 13 rfl (by decide +kernel)
  have h26 : Checked 204801 832 381 := appendCheck h25 205601 12 rfl (by decide +kernel)
  have h27 : Checked 204801 864 395 := appendCheck h26 205633 14 rfl (by decide +kernel)
  have h28 : Checked 204801 896 409 := appendCheck h27 205665 14 rfl (by decide +kernel)
  have h29 : Checked 204801 928 431 := appendCheck h28 205697 22 rfl (by decide +kernel)
  have h30 : Checked 204801 960 455 := appendCheck h29 205729 24 rfl (by decide +kernel)
  have h31 : Checked 204801 992 472 := appendCheck h30 205761 17 rfl (by decide +kernel)
  have h32 : Checked 204801 1024 485 := appendCheck h31 205793 13 rfl (by decide +kernel)
  have h33 : Checked 204801 1056 496 := appendCheck h32 205825 11 rfl (by decide +kernel)
  have h34 : Checked 204801 1088 513 := appendCheck h33 205857 17 rfl (by decide +kernel)
  have h35 : Checked 204801 1120 528 := appendCheck h34 205889 15 rfl (by decide +kernel)
  have h36 : Checked 204801 1152 542 := appendCheck h35 205921 14 rfl (by decide +kernel)
  have h37 : Checked 204801 1184 558 := appendCheck h36 205953 16 rfl (by decide +kernel)
  have h38 : Checked 204801 1216 573 := appendCheck h37 205985 15 rfl (by decide +kernel)
  have h39 : Checked 204801 1248 585 := appendCheck h38 206017 12 rfl (by decide +kernel)
  have h40 : Checked 204801 1280 599 := appendCheck h39 206049 14 rfl (by decide +kernel)
  have h41 : Checked 204801 1312 611 := appendCheck h40 206081 12 rfl (by decide +kernel)
  have h42 : Checked 204801 1344 627 := appendCheck h41 206113 16 rfl (by decide +kernel)
  have h43 : Checked 204801 1376 640 := appendCheck h42 206145 13 rfl (by decide +kernel)
  have h44 : Checked 204801 1408 654 := appendCheck h43 206177 14 rfl (by decide +kernel)
  have h45 : Checked 204801 1440 668 := appendCheck h44 206209 14 rfl (by decide +kernel)
  have h46 : Checked 204801 1472 681 := appendCheck h45 206241 13 rfl (by decide +kernel)
  have h47 : Checked 204801 1504 696 := appendCheck h46 206273 15 rfl (by decide +kernel)
  have h48 : Checked 204801 1536 714 := appendCheck h47 206305 18 rfl (by decide +kernel)
  have h49 : Checked 204801 1568 726 := appendCheck h48 206337 12 rfl (by decide +kernel)
  have h50 : Checked 204801 1600 739 := appendCheck h49 206369 13 rfl (by decide +kernel)
  have h51 : Checked 204801 1632 756 := appendCheck h50 206401 17 rfl (by decide +kernel)
  have h52 : Checked 204801 1664 771 := appendCheck h51 206433 15 rfl (by decide +kernel)
  have h53 : Checked 204801 1696 785 := appendCheck h52 206465 14 rfl (by decide +kernel)
  have h54 : Checked 204801 1728 805 := appendCheck h53 206497 20 rfl (by decide +kernel)
  have h55 : Checked 204801 1760 821 := appendCheck h54 206529 16 rfl (by decide +kernel)
  have h56 : Checked 204801 1792 834 := appendCheck h55 206561 13 rfl (by decide +kernel)
  have h57 : Checked 204801 1824 845 := appendCheck h56 206593 11 rfl (by decide +kernel)
  have h58 : Checked 204801 1856 863 := appendCheck h57 206625 18 rfl (by decide +kernel)
  have h59 : Checked 204801 1888 882 := appendCheck h58 206657 19 rfl (by decide +kernel)
  have h60 : Checked 204801 1920 894 := appendCheck h59 206689 12 rfl (by decide +kernel)
  have h61 : Checked 204801 1952 912 := appendCheck h60 206721 18 rfl (by decide +kernel)
  have h62 : Checked 204801 1984 929 := appendCheck h61 206753 17 rfl (by decide +kernel)
  have h63 : Checked 204801 2016 946 := appendCheck h62 206785 17 rfl (by decide +kernel)
  have h64 : Checked 204801 2048 960 := appendCheck h63 206817 14 rfl (by decide +kernel)
  exact h64

theorem sharp (i j d : Nat)
    (h : valueAt i < 4096 ∧ valueAt j < 4096 ∧
      valueAt i = valueAt j + d) :
    H i = H j + d := by
  rw [(valueAt_ok i h.1).2, (valueAt_ok j h.2.1).2]
  exact h.2.2

theorem sharp_1 : H 206847 = H 206848 + 336 := by
  exact sharp 206847 206848 336 (by decide +kernel)

theorem sharp_2 : H 205417 = H 205416 + 274 := by
  exact sharp 205417 205416 274 (by decide +kernel)

theorem result (r : Nat → Nat → State) (e : r = run) :
    let f := fun n : Nat => (r 500 n).2.1 + (r 500 n).2.2
    let A := fun n : Nat =>
      f (n + 1) ≤ f n + 274 ∧ f n ≤ f (n + 1) + 336
    (∀ n : Nat, 204801 ≤ n → n ≤ 206848 →
      (r 500 n).1 = 1 ∧ (r 500 (n + 1)).1 = 1 ∧ A n) ∧
    f 206847 = f 206848 + 336 ∧
    f 205417 = f 205416 + 274 ∧
    ((List.range 2048).filter
      (fun i => f (204801 + i) == f (204801 + i + 1))).length = 960 := by
  subst r
  have hv := checked_sound allBlocks (by decide)
  refine ⟨?_, sharp_1, sharp_2, hv.2⟩
  intro n hn hn'
  have hu : n < 206849 := Nat.lt_succ_of_le hn'
  exact hv.1 n hn hu

end CertProof

theorem Conjectures.Collatz.AdjacentWindows0100Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let H := fun n : Nat => (run 500 n).2.1 + (run 500 n).2.2; let A := fun n : Nat => H (n+1) ≤ H n + 274 ∧ H n ≤ H (n+1) + 336; (∀ n : Nat, 204801 ≤ n → n ≤ 206848 → (run 500 n).1 = 1 ∧ (run 500 (n+1)).1 = 1 ∧ A n) ∧ H 206847 = H 206848 + 336 ∧ H 205417 = H 205416 + 274 ∧ ((List.range 2048).filter (fun i => H (204801+i) == H (204801+i+1))).length = 960) := by
  intro step run
  exact CertProof.result run rfl
