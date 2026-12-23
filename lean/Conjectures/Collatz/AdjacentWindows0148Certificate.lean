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
  (H (n + 1) ≤ H n + 251 ∧ H n ≤ H (n + 1) + 230)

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
  if x < 1024 ∧ y < 1024 ∧ y ≤ x + 251 ∧ x ≤ y + 230 then
    (if x == y then 1 else 0)
  else 1024

noncomputable def pairAt (n : Nat) : Nat :=
  pairCost (valueAt n) (valueAt (n + 1))

theorem pairAt_ok (n : Nat) (h : pairAt n < 1024) :
    Good n ∧ pairAt n = (if H n == H (n + 1) then 1 else 0) := by
  unfold pairAt pairCost at h ⊢
  by_cases hc :
      valueAt n < 1024 ∧ valueAt (n + 1) < 1024 ∧
      valueAt (n + 1) ≤ valueAt n + 251 ∧
      valueAt n ≤ valueAt (n + 1) + 230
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

theorem allBlocks : Checked 303105 2048 975 := by
  have h0 : Checked 303105 0 0 := emptyCheck 303105
  have h1 : Checked 303105 32 12 := appendCheck h0 303105 12 rfl (by decide +kernel)
  have h2 : Checked 303105 64 27 := appendCheck h1 303137 15 rfl (by decide +kernel)
  have h3 : Checked 303105 96 38 := appendCheck h2 303169 11 rfl (by decide +kernel)
  have h4 : Checked 303105 128 55 := appendCheck h3 303201 17 rfl (by decide +kernel)
  have h5 : Checked 303105 160 69 := appendCheck h4 303233 14 rfl (by decide +kernel)
  have h6 : Checked 303105 192 81 := appendCheck h5 303265 12 rfl (by decide +kernel)
  have h7 : Checked 303105 224 97 := appendCheck h6 303297 16 rfl (by decide +kernel)
  have h8 : Checked 303105 256 114 := appendCheck h7 303329 17 rfl (by decide +kernel)
  have h9 : Checked 303105 288 128 := appendCheck h8 303361 14 rfl (by decide +kernel)
  have h10 : Checked 303105 320 144 := appendCheck h9 303393 16 rfl (by decide +kernel)
  have h11 : Checked 303105 352 155 := appendCheck h10 303425 11 rfl (by decide +kernel)
  have h12 : Checked 303105 384 168 := appendCheck h11 303457 13 rfl (by decide +kernel)
  have h13 : Checked 303105 416 183 := appendCheck h12 303489 15 rfl (by decide +kernel)
  have h14 : Checked 303105 448 204 := appendCheck h13 303521 21 rfl (by decide +kernel)
  have h15 : Checked 303105 480 218 := appendCheck h14 303553 14 rfl (by decide +kernel)
  have h16 : Checked 303105 512 230 := appendCheck h15 303585 12 rfl (by decide +kernel)
  have h17 : Checked 303105 544 242 := appendCheck h16 303617 12 rfl (by decide +kernel)
  have h18 : Checked 303105 576 256 := appendCheck h17 303649 14 rfl (by decide +kernel)
  have h19 : Checked 303105 608 276 := appendCheck h18 303681 20 rfl (by decide +kernel)
  have h20 : Checked 303105 640 295 := appendCheck h19 303713 19 rfl (by decide +kernel)
  have h21 : Checked 303105 672 319 := appendCheck h20 303745 24 rfl (by decide +kernel)
  have h22 : Checked 303105 704 333 := appendCheck h21 303777 14 rfl (by decide +kernel)
  have h23 : Checked 303105 736 348 := appendCheck h22 303809 15 rfl (by decide +kernel)
  have h24 : Checked 303105 768 362 := appendCheck h23 303841 14 rfl (by decide +kernel)
  have h25 : Checked 303105 800 379 := appendCheck h24 303873 17 rfl (by decide +kernel)
  have h26 : Checked 303105 832 393 := appendCheck h25 303905 14 rfl (by decide +kernel)
  have h27 : Checked 303105 864 408 := appendCheck h26 303937 15 rfl (by decide +kernel)
  have h28 : Checked 303105 896 423 := appendCheck h27 303969 15 rfl (by decide +kernel)
  have h29 : Checked 303105 928 435 := appendCheck h28 304001 12 rfl (by decide +kernel)
  have h30 : Checked 303105 960 450 := appendCheck h29 304033 15 rfl (by decide +kernel)
  have h31 : Checked 303105 992 465 := appendCheck h30 304065 15 rfl (by decide +kernel)
  have h32 : Checked 303105 1024 484 := appendCheck h31 304097 19 rfl (by decide +kernel)
  have h33 : Checked 303105 1056 495 := appendCheck h32 304129 11 rfl (by decide +kernel)
  have h34 : Checked 303105 1088 507 := appendCheck h33 304161 12 rfl (by decide +kernel)
  have h35 : Checked 303105 1120 520 := appendCheck h34 304193 13 rfl (by decide +kernel)
  have h36 : Checked 303105 1152 534 := appendCheck h35 304225 14 rfl (by decide +kernel)
  have h37 : Checked 303105 1184 552 := appendCheck h36 304257 18 rfl (by decide +kernel)
  have h38 : Checked 303105 1216 564 := appendCheck h37 304289 12 rfl (by decide +kernel)
  have h39 : Checked 303105 1248 577 := appendCheck h38 304321 13 rfl (by decide +kernel)
  have h40 : Checked 303105 1280 588 := appendCheck h39 304353 11 rfl (by decide +kernel)
  have h41 : Checked 303105 1312 612 := appendCheck h40 304385 24 rfl (by decide +kernel)
  have h42 : Checked 303105 1344 635 := appendCheck h41 304417 23 rfl (by decide +kernel)
  have h43 : Checked 303105 1376 653 := appendCheck h42 304449 18 rfl (by decide +kernel)
  have h44 : Checked 303105 1408 668 := appendCheck h43 304481 15 rfl (by decide +kernel)
  have h45 : Checked 303105 1440 682 := appendCheck h44 304513 14 rfl (by decide +kernel)
  have h46 : Checked 303105 1472 695 := appendCheck h45 304545 13 rfl (by decide +kernel)
  have h47 : Checked 303105 1504 711 := appendCheck h46 304577 16 rfl (by decide +kernel)
  have h48 : Checked 303105 1536 727 := appendCheck h47 304609 16 rfl (by decide +kernel)
  have h49 : Checked 303105 1568 747 := appendCheck h48 304641 20 rfl (by decide +kernel)
  have h50 : Checked 303105 1600 759 := appendCheck h49 304673 12 rfl (by decide +kernel)
  have h51 : Checked 303105 1632 773 := appendCheck h50 304705 14 rfl (by decide +kernel)
  have h52 : Checked 303105 1664 788 := appendCheck h51 304737 15 rfl (by decide +kernel)
  have h53 : Checked 303105 1696 804 := appendCheck h52 304769 16 rfl (by decide +kernel)
  have h54 : Checked 303105 1728 819 := appendCheck h53 304801 15 rfl (by decide +kernel)
  have h55 : Checked 303105 1760 836 := appendCheck h54 304833 17 rfl (by decide +kernel)
  have h56 : Checked 303105 1792 846 := appendCheck h55 304865 10 rfl (by decide +kernel)
  have h57 : Checked 303105 1824 865 := appendCheck h56 304897 19 rfl (by decide +kernel)
  have h58 : Checked 303105 1856 881 := appendCheck h57 304929 16 rfl (by decide +kernel)
  have h59 : Checked 303105 1888 895 := appendCheck h58 304961 14 rfl (by decide +kernel)
  have h60 : Checked 303105 1920 907 := appendCheck h59 304993 12 rfl (by decide +kernel)
  have h61 : Checked 303105 1952 927 := appendCheck h60 305025 20 rfl (by decide +kernel)
  have h62 : Checked 303105 1984 944 := appendCheck h61 305057 17 rfl (by decide +kernel)
  have h63 : Checked 303105 2016 961 := appendCheck h62 305089 17 rfl (by decide +kernel)
  have h64 : Checked 303105 2048 975 := appendCheck h63 305121 14 rfl (by decide +kernel)
  exact h64

theorem sharp (i j d : Nat)
    (h : valueAt i < 1024 ∧ valueAt j < 1024 ∧
      valueAt i = valueAt j + d) :
    H i = H j + d := by
  rw [(valueAt_ok i h.1).2, (valueAt_ok j h.2.1).2]
  exact h.2.2

theorem sharp_1 : H 304001 = H 304002 + 230 := by
  exact sharp 304001 304002 230 (by decide +kernel)

theorem sharp_2 : H 304575 = H 304574 + 251 := by
  exact sharp 304575 304574 251 (by decide +kernel)

theorem result (r : Nat → Nat → State) (e : r = run) :
    let f := fun n : Nat => (r 500 n).2.1 + (r 500 n).2.2
    let A := fun n : Nat =>
      f (n + 1) ≤ f n + 251 ∧ f n ≤ f (n + 1) + 230
    (∀ n : Nat, 303105 ≤ n → n ≤ 305152 →
      (r 500 n).1 = 1 ∧ (r 500 (n + 1)).1 = 1 ∧ A n) ∧
    f 304001 = f 304002 + 230 ∧
    f 304575 = f 304574 + 251 ∧
    ((List.range 2048).filter
      (fun i => f (303105 + i) == f (303105 + i + 1))).length = 975 := by
  subst r
  have hv := checked_sound allBlocks (by decide)
  refine ⟨?_, sharp_1, sharp_2, hv.2⟩
  intro n hn hn'
  have hu : n < 305153 := Nat.lt_succ_of_le hn'
  exact hv.1 n hn hu

end CertProof

theorem Conjectures.Collatz.AdjacentWindows0148Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let H := fun n : Nat => (run 500 n).2.1 + (run 500 n).2.2; let A := fun n : Nat => H (n+1) ≤ H n + 251 ∧ H n ≤ H (n+1) + 230; (∀ n : Nat, 303105 ≤ n → n ≤ 305152 → (run 500 n).1 = 1 ∧ (run 500 (n+1)).1 = 1 ∧ A n) ∧ H 304001 = H 304002 + 230 ∧ H 304575 = H 304574 + 251 ∧ ((List.range 2048).filter (fun i => H (303105+i) == H (303105+i+1))).length = 975) := by
  intro step run
  exact CertProof.result run rfl
