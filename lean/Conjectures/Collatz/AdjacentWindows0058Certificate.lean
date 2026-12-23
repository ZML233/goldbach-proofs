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
  (H (n + 1) ≤ H n + 256 ∧ H n ≤ H (n + 1) + 274)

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
  if x < 4096 ∧ y < 4096 ∧ y ≤ x + 256 ∧ x ≤ y + 274 then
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
      valueAt n ≤ valueAt (n + 1) + 274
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

theorem allBlocks : Checked 118785 2048 990 := by
  have h0 : Checked 118785 0 0 := emptyCheck 118785
  have h1 : Checked 118785 32 12 := appendCheck h0 118785 12 rfl (by decide +kernel)
  have h2 : Checked 118785 64 23 := appendCheck h1 118817 11 rfl (by decide +kernel)
  have h3 : Checked 118785 96 38 := appendCheck h2 118849 15 rfl (by decide +kernel)
  have h4 : Checked 118785 128 51 := appendCheck h3 118881 13 rfl (by decide +kernel)
  have h5 : Checked 118785 160 64 := appendCheck h4 118913 13 rfl (by decide +kernel)
  have h6 : Checked 118785 192 78 := appendCheck h5 118945 14 rfl (by decide +kernel)
  have h7 : Checked 118785 224 96 := appendCheck h6 118977 18 rfl (by decide +kernel)
  have h8 : Checked 118785 256 107 := appendCheck h7 119009 11 rfl (by decide +kernel)
  have h9 : Checked 118785 288 120 := appendCheck h8 119041 13 rfl (by decide +kernel)
  have h10 : Checked 118785 320 136 := appendCheck h9 119073 16 rfl (by decide +kernel)
  have h11 : Checked 118785 352 148 := appendCheck h10 119105 12 rfl (by decide +kernel)
  have h12 : Checked 118785 384 163 := appendCheck h11 119137 15 rfl (by decide +kernel)
  have h13 : Checked 118785 416 179 := appendCheck h12 119169 16 rfl (by decide +kernel)
  have h14 : Checked 118785 448 196 := appendCheck h13 119201 17 rfl (by decide +kernel)
  have h15 : Checked 118785 480 211 := appendCheck h14 119233 15 rfl (by decide +kernel)
  have h16 : Checked 118785 512 223 := appendCheck h15 119265 12 rfl (by decide +kernel)
  have h17 : Checked 118785 544 238 := appendCheck h16 119297 15 rfl (by decide +kernel)
  have h18 : Checked 118785 576 260 := appendCheck h17 119329 22 rfl (by decide +kernel)
  have h19 : Checked 118785 608 278 := appendCheck h18 119361 18 rfl (by decide +kernel)
  have h20 : Checked 118785 640 304 := appendCheck h19 119393 26 rfl (by decide +kernel)
  have h21 : Checked 118785 672 323 := appendCheck h20 119425 19 rfl (by decide +kernel)
  have h22 : Checked 118785 704 338 := appendCheck h21 119457 15 rfl (by decide +kernel)
  have h23 : Checked 118785 736 359 := appendCheck h22 119489 21 rfl (by decide +kernel)
  have h24 : Checked 118785 768 372 := appendCheck h23 119521 13 rfl (by decide +kernel)
  have h25 : Checked 118785 800 385 := appendCheck h24 119553 13 rfl (by decide +kernel)
  have h26 : Checked 118785 832 400 := appendCheck h25 119585 15 rfl (by decide +kernel)
  have h27 : Checked 118785 864 420 := appendCheck h26 119617 20 rfl (by decide +kernel)
  have h28 : Checked 118785 896 436 := appendCheck h27 119649 16 rfl (by decide +kernel)
  have h29 : Checked 118785 928 449 := appendCheck h28 119681 13 rfl (by decide +kernel)
  have h30 : Checked 118785 960 465 := appendCheck h29 119713 16 rfl (by decide +kernel)
  have h31 : Checked 118785 992 480 := appendCheck h30 119745 15 rfl (by decide +kernel)
  have h32 : Checked 118785 1024 496 := appendCheck h31 119777 16 rfl (by decide +kernel)
  have h33 : Checked 118785 1056 507 := appendCheck h32 119809 11 rfl (by decide +kernel)
  have h34 : Checked 118785 1088 526 := appendCheck h33 119841 19 rfl (by decide +kernel)
  have h35 : Checked 118785 1120 543 := appendCheck h34 119873 17 rfl (by decide +kernel)
  have h36 : Checked 118785 1152 558 := appendCheck h35 119905 15 rfl (by decide +kernel)
  have h37 : Checked 118785 1184 576 := appendCheck h36 119937 18 rfl (by decide +kernel)
  have h38 : Checked 118785 1216 591 := appendCheck h37 119969 15 rfl (by decide +kernel)
  have h39 : Checked 118785 1248 604 := appendCheck h38 120001 13 rfl (by decide +kernel)
  have h40 : Checked 118785 1280 618 := appendCheck h39 120033 14 rfl (by decide +kernel)
  have h41 : Checked 118785 1312 630 := appendCheck h40 120065 12 rfl (by decide +kernel)
  have h42 : Checked 118785 1344 645 := appendCheck h41 120097 15 rfl (by decide +kernel)
  have h43 : Checked 118785 1376 660 := appendCheck h42 120129 15 rfl (by decide +kernel)
  have h44 : Checked 118785 1408 674 := appendCheck h43 120161 14 rfl (by decide +kernel)
  have h45 : Checked 118785 1440 686 := appendCheck h44 120193 12 rfl (by decide +kernel)
  have h46 : Checked 118785 1472 702 := appendCheck h45 120225 16 rfl (by decide +kernel)
  have h47 : Checked 118785 1504 716 := appendCheck h46 120257 14 rfl (by decide +kernel)
  have h48 : Checked 118785 1536 730 := appendCheck h47 120289 14 rfl (by decide +kernel)
  have h49 : Checked 118785 1568 745 := appendCheck h48 120321 15 rfl (by decide +kernel)
  have h50 : Checked 118785 1600 762 := appendCheck h49 120353 17 rfl (by decide +kernel)
  have h51 : Checked 118785 1632 780 := appendCheck h50 120385 18 rfl (by decide +kernel)
  have h52 : Checked 118785 1664 791 := appendCheck h51 120417 11 rfl (by decide +kernel)
  have h53 : Checked 118785 1696 806 := appendCheck h52 120449 15 rfl (by decide +kernel)
  have h54 : Checked 118785 1728 827 := appendCheck h53 120481 21 rfl (by decide +kernel)
  have h55 : Checked 118785 1760 841 := appendCheck h54 120513 14 rfl (by decide +kernel)
  have h56 : Checked 118785 1792 857 := appendCheck h55 120545 16 rfl (by decide +kernel)
  have h57 : Checked 118785 1824 869 := appendCheck h56 120577 12 rfl (by decide +kernel)
  have h58 : Checked 118785 1856 889 := appendCheck h57 120609 20 rfl (by decide +kernel)
  have h59 : Checked 118785 1888 904 := appendCheck h58 120641 15 rfl (by decide +kernel)
  have h60 : Checked 118785 1920 919 := appendCheck h59 120673 15 rfl (by decide +kernel)
  have h61 : Checked 118785 1952 936 := appendCheck h60 120705 17 rfl (by decide +kernel)
  have h62 : Checked 118785 1984 955 := appendCheck h61 120737 19 rfl (by decide +kernel)
  have h63 : Checked 118785 2016 972 := appendCheck h62 120769 17 rfl (by decide +kernel)
  have h64 : Checked 118785 2048 990 := appendCheck h63 120801 18 rfl (by decide +kernel)
  exact h64

theorem sharp (i j d : Nat)
    (h : valueAt i < 4096 ∧ valueAt j < 4096 ∧
      valueAt i = valueAt j + d) :
    H i = H j + d := by
  rw [(valueAt_ok i h.1).2, (valueAt_ok j h.2.1).2]
  exact h.2.2

theorem sharp_1 : H 119807 = H 119808 + 274 := by
  exact sharp 119807 119808 274 (by decide +kernel)

theorem sharp_2 : H 119017 = H 119016 + 256 := by
  exact sharp 119017 119016 256 (by decide +kernel)

theorem result (r : Nat → Nat → State) (e : r = run) :
    let f := fun n : Nat => (r 500 n).2.1 + (r 500 n).2.2
    let A := fun n : Nat =>
      f (n + 1) ≤ f n + 256 ∧ f n ≤ f (n + 1) + 274
    (∀ n : Nat, 118785 ≤ n → n ≤ 120832 →
      (r 500 n).1 = 1 ∧ (r 500 (n + 1)).1 = 1 ∧ A n) ∧
    f 119807 = f 119808 + 274 ∧
    f 119017 = f 119016 + 256 ∧
    ((List.range 2048).filter
      (fun i => f (118785 + i) == f (118785 + i + 1))).length = 990 := by
  subst r
  have hv := checked_sound allBlocks (by decide)
  refine ⟨?_, sharp_1, sharp_2, hv.2⟩
  intro n hn hn'
  have hu : n < 120833 := Nat.lt_succ_of_le hn'
  exact hv.1 n hn hu

end CertProof

theorem Conjectures.Collatz.AdjacentWindows0058Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let H := fun n : Nat => (run 500 n).2.1 + (run 500 n).2.2; let A := fun n : Nat => H (n+1) ≤ H n + 256 ∧ H n ≤ H (n+1) + 274; (∀ n : Nat, 118785 ≤ n → n ≤ 120832 → (run 500 n).1 = 1 ∧ (run 500 (n+1)).1 = 1 ∧ A n) ∧ H 119807 = H 119808 + 274 ∧ H 119017 = H 119016 + 256 ∧ ((List.range 2048).filter (fun i => H (118785+i) == H (118785+i+1))).length = 990) := by
  intro step run
  exact CertProof.result run rfl
