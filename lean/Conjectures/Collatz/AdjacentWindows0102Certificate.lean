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
  (H (n + 1) ≤ H n + 261 ∧ H n ≤ H (n + 1) + 261)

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
  if x < 4096 ∧ y < 4096 ∧ y ≤ x + 261 ∧ x ≤ y + 261 then
    (if x == y then 1 else 0)
  else 4096

noncomputable def pairAt (n : Nat) : Nat :=
  pairCost (valueAt n) (valueAt (n + 1))

theorem pairAt_ok (n : Nat) (h : pairAt n < 4096) :
    Good n ∧ pairAt n = (if H n == H (n + 1) then 1 else 0) := by
  unfold pairAt pairCost at h ⊢
  by_cases hc :
      valueAt n < 4096 ∧ valueAt (n + 1) < 4096 ∧
      valueAt (n + 1) ≤ valueAt n + 261 ∧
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

theorem allBlocks : Checked 208897 2048 991 := by
  have h0 : Checked 208897 0 0 := emptyCheck 208897
  have h1 : Checked 208897 32 18 := appendCheck h0 208897 18 rfl (by decide +kernel)
  have h2 : Checked 208897 64 32 := appendCheck h1 208929 14 rfl (by decide +kernel)
  have h3 : Checked 208897 96 43 := appendCheck h2 208961 11 rfl (by decide +kernel)
  have h4 : Checked 208897 128 58 := appendCheck h3 208993 15 rfl (by decide +kernel)
  have h5 : Checked 208897 160 70 := appendCheck h4 209025 12 rfl (by decide +kernel)
  have h6 : Checked 208897 192 81 := appendCheck h5 209057 11 rfl (by decide +kernel)
  have h7 : Checked 208897 224 97 := appendCheck h6 209089 16 rfl (by decide +kernel)
  have h8 : Checked 208897 256 109 := appendCheck h7 209121 12 rfl (by decide +kernel)
  have h9 : Checked 208897 288 126 := appendCheck h8 209153 17 rfl (by decide +kernel)
  have h10 : Checked 208897 320 145 := appendCheck h9 209185 19 rfl (by decide +kernel)
  have h11 : Checked 208897 352 156 := appendCheck h10 209217 11 rfl (by decide +kernel)
  have h12 : Checked 208897 384 176 := appendCheck h11 209249 20 rfl (by decide +kernel)
  have h13 : Checked 208897 416 192 := appendCheck h12 209281 16 rfl (by decide +kernel)
  have h14 : Checked 208897 448 210 := appendCheck h13 209313 18 rfl (by decide +kernel)
  have h15 : Checked 208897 480 228 := appendCheck h14 209345 18 rfl (by decide +kernel)
  have h16 : Checked 208897 512 245 := appendCheck h15 209377 17 rfl (by decide +kernel)
  have h17 : Checked 208897 544 259 := appendCheck h16 209409 14 rfl (by decide +kernel)
  have h18 : Checked 208897 576 278 := appendCheck h17 209441 19 rfl (by decide +kernel)
  have h19 : Checked 208897 608 295 := appendCheck h18 209473 17 rfl (by decide +kernel)
  have h20 : Checked 208897 640 311 := appendCheck h19 209505 16 rfl (by decide +kernel)
  have h21 : Checked 208897 672 329 := appendCheck h20 209537 18 rfl (by decide +kernel)
  have h22 : Checked 208897 704 342 := appendCheck h21 209569 13 rfl (by decide +kernel)
  have h23 : Checked 208897 736 355 := appendCheck h22 209601 13 rfl (by decide +kernel)
  have h24 : Checked 208897 768 368 := appendCheck h23 209633 13 rfl (by decide +kernel)
  have h25 : Checked 208897 800 385 := appendCheck h24 209665 17 rfl (by decide +kernel)
  have h26 : Checked 208897 832 404 := appendCheck h25 209697 19 rfl (by decide +kernel)
  have h27 : Checked 208897 864 423 := appendCheck h26 209729 19 rfl (by decide +kernel)
  have h28 : Checked 208897 896 442 := appendCheck h27 209761 19 rfl (by decide +kernel)
  have h29 : Checked 208897 928 455 := appendCheck h28 209793 13 rfl (by decide +kernel)
  have h30 : Checked 208897 960 471 := appendCheck h29 209825 16 rfl (by decide +kernel)
  have h31 : Checked 208897 992 490 := appendCheck h30 209857 19 rfl (by decide +kernel)
  have h32 : Checked 208897 1024 504 := appendCheck h31 209889 14 rfl (by decide +kernel)
  have h33 : Checked 208897 1056 518 := appendCheck h32 209921 14 rfl (by decide +kernel)
  have h34 : Checked 208897 1088 533 := appendCheck h33 209953 15 rfl (by decide +kernel)
  have h35 : Checked 208897 1120 547 := appendCheck h34 209985 14 rfl (by decide +kernel)
  have h36 : Checked 208897 1152 559 := appendCheck h35 210017 12 rfl (by decide +kernel)
  have h37 : Checked 208897 1184 577 := appendCheck h36 210049 18 rfl (by decide +kernel)
  have h38 : Checked 208897 1216 594 := appendCheck h37 210081 17 rfl (by decide +kernel)
  have h39 : Checked 208897 1248 617 := appendCheck h38 210113 23 rfl (by decide +kernel)
  have h40 : Checked 208897 1280 628 := appendCheck h39 210145 11 rfl (by decide +kernel)
  have h41 : Checked 208897 1312 640 := appendCheck h40 210177 12 rfl (by decide +kernel)
  have h42 : Checked 208897 1344 653 := appendCheck h41 210209 13 rfl (by decide +kernel)
  have h43 : Checked 208897 1376 666 := appendCheck h42 210241 13 rfl (by decide +kernel)
  have h44 : Checked 208897 1408 681 := appendCheck h43 210273 15 rfl (by decide +kernel)
  have h45 : Checked 208897 1440 694 := appendCheck h44 210305 13 rfl (by decide +kernel)
  have h46 : Checked 208897 1472 708 := appendCheck h45 210337 14 rfl (by decide +kernel)
  have h47 : Checked 208897 1504 728 := appendCheck h46 210369 20 rfl (by decide +kernel)
  have h48 : Checked 208897 1536 742 := appendCheck h47 210401 14 rfl (by decide +kernel)
  have h49 : Checked 208897 1568 756 := appendCheck h48 210433 14 rfl (by decide +kernel)
  have h50 : Checked 208897 1600 770 := appendCheck h49 210465 14 rfl (by decide +kernel)
  have h51 : Checked 208897 1632 788 := appendCheck h50 210497 18 rfl (by decide +kernel)
  have h52 : Checked 208897 1664 802 := appendCheck h51 210529 14 rfl (by decide +kernel)
  have h53 : Checked 208897 1696 816 := appendCheck h52 210561 14 rfl (by decide +kernel)
  have h54 : Checked 208897 1728 831 := appendCheck h53 210593 15 rfl (by decide +kernel)
  have h55 : Checked 208897 1760 847 := appendCheck h54 210625 16 rfl (by decide +kernel)
  have h56 : Checked 208897 1792 867 := appendCheck h55 210657 20 rfl (by decide +kernel)
  have h57 : Checked 208897 1824 878 := appendCheck h56 210689 11 rfl (by decide +kernel)
  have h58 : Checked 208897 1856 892 := appendCheck h57 210721 14 rfl (by decide +kernel)
  have h59 : Checked 208897 1888 908 := appendCheck h58 210753 16 rfl (by decide +kernel)
  have h60 : Checked 208897 1920 925 := appendCheck h59 210785 17 rfl (by decide +kernel)
  have h61 : Checked 208897 1952 945 := appendCheck h60 210817 20 rfl (by decide +kernel)
  have h62 : Checked 208897 1984 962 := appendCheck h61 210849 17 rfl (by decide +kernel)
  have h63 : Checked 208897 2016 976 := appendCheck h62 210881 14 rfl (by decide +kernel)
  have h64 : Checked 208897 2048 991 := appendCheck h63 210913 15 rfl (by decide +kernel)
  exact h64

theorem sharp (i j d : Nat)
    (h : valueAt i < 4096 ∧ valueAt j < 4096 ∧
      valueAt i = valueAt j + d) :
    H i = H j + d := by
  rw [(valueAt_ok i h.1).2, (valueAt_ok j h.2.1).2]
  exact h.2.2

theorem sharp_1 : H 209235 = H 209236 + 261 := by
  exact sharp 209235 209236 261 (by decide +kernel)

theorem sharp_2 : H 210108 = H 210107 + 261 := by
  exact sharp 210108 210107 261 (by decide +kernel)

theorem result (r : Nat → Nat → State) (e : r = run) :
    let f := fun n : Nat => (r 500 n).2.1 + (r 500 n).2.2
    let A := fun n : Nat =>
      f (n + 1) ≤ f n + 261 ∧ f n ≤ f (n + 1) + 261
    (∀ n : Nat, 208897 ≤ n → n ≤ 210944 →
      (r 500 n).1 = 1 ∧ (r 500 (n + 1)).1 = 1 ∧ A n) ∧
    f 209235 = f 209236 + 261 ∧
    f 210108 = f 210107 + 261 ∧
    ((List.range 2048).filter
      (fun i => f (208897 + i) == f (208897 + i + 1))).length = 991 := by
  subst r
  have hv := checked_sound allBlocks (by decide)
  refine ⟨?_, sharp_1, sharp_2, hv.2⟩
  intro n hn hn'
  have hu : n < 210945 := Nat.lt_succ_of_le hn'
  exact hv.1 n hn hu

end CertProof

theorem Conjectures.Collatz.AdjacentWindows0102Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let H := fun n : Nat => (run 500 n).2.1 + (run 500 n).2.2; let A := fun n : Nat => H (n+1) ≤ H n + 261 ∧ H n ≤ H (n+1) + 261; (∀ n : Nat, 208897 ≤ n → n ≤ 210944 → (run 500 n).1 = 1 ∧ (run 500 (n+1)).1 = 1 ∧ A n) ∧ H 209235 = H 209236 + 261 ∧ H 210108 = H 210107 + 261 ∧ ((List.range 2048).filter (fun i => H (208897+i) == H (208897+i+1))).length = 991) := by
  intro step run
  exact CertProof.result run rfl
