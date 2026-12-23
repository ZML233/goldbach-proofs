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
  (H (n + 1) ≤ H n + 256 ∧ H n ≤ H (n + 1) + 282)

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
  if x < 4096 ∧ y < 4096 ∧ y ≤ x + 256 ∧ x ≤ y + 282 then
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
      valueAt n ≤ valueAt (n + 1) + 282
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

theorem allBlocks : Checked 200705 2048 970 := by
  have h0 : Checked 200705 0 0 := emptyCheck 200705
  have h1 : Checked 200705 32 14 := appendCheck h0 200705 14 rfl (by decide +kernel)
  have h2 : Checked 200705 64 25 := appendCheck h1 200737 11 rfl (by decide +kernel)
  have h3 : Checked 200705 96 38 := appendCheck h2 200769 13 rfl (by decide +kernel)
  have h4 : Checked 200705 128 49 := appendCheck h3 200801 11 rfl (by decide +kernel)
  have h5 : Checked 200705 160 63 := appendCheck h4 200833 14 rfl (by decide +kernel)
  have h6 : Checked 200705 192 75 := appendCheck h5 200865 12 rfl (by decide +kernel)
  have h7 : Checked 200705 224 91 := appendCheck h6 200897 16 rfl (by decide +kernel)
  have h8 : Checked 200705 256 102 := appendCheck h7 200929 11 rfl (by decide +kernel)
  have h9 : Checked 200705 288 114 := appendCheck h8 200961 12 rfl (by decide +kernel)
  have h10 : Checked 200705 320 129 := appendCheck h9 200993 15 rfl (by decide +kernel)
  have h11 : Checked 200705 352 140 := appendCheck h10 201025 11 rfl (by decide +kernel)
  have h12 : Checked 200705 384 152 := appendCheck h11 201057 12 rfl (by decide +kernel)
  have h13 : Checked 200705 416 170 := appendCheck h12 201089 18 rfl (by decide +kernel)
  have h14 : Checked 200705 448 187 := appendCheck h13 201121 17 rfl (by decide +kernel)
  have h15 : Checked 200705 480 204 := appendCheck h14 201153 17 rfl (by decide +kernel)
  have h16 : Checked 200705 512 215 := appendCheck h15 201185 11 rfl (by decide +kernel)
  have h17 : Checked 200705 544 227 := appendCheck h16 201217 12 rfl (by decide +kernel)
  have h18 : Checked 200705 576 243 := appendCheck h17 201249 16 rfl (by decide +kernel)
  have h19 : Checked 200705 608 258 := appendCheck h18 201281 15 rfl (by decide +kernel)
  have h20 : Checked 200705 640 271 := appendCheck h19 201313 13 rfl (by decide +kernel)
  have h21 : Checked 200705 672 284 := appendCheck h20 201345 13 rfl (by decide +kernel)
  have h22 : Checked 200705 704 302 := appendCheck h21 201377 18 rfl (by decide +kernel)
  have h23 : Checked 200705 736 320 := appendCheck h22 201409 18 rfl (by decide +kernel)
  have h24 : Checked 200705 768 333 := appendCheck h23 201441 13 rfl (by decide +kernel)
  have h25 : Checked 200705 800 352 := appendCheck h24 201473 19 rfl (by decide +kernel)
  have h26 : Checked 200705 832 372 := appendCheck h25 201505 20 rfl (by decide +kernel)
  have h27 : Checked 200705 864 388 := appendCheck h26 201537 16 rfl (by decide +kernel)
  have h28 : Checked 200705 896 406 := appendCheck h27 201569 18 rfl (by decide +kernel)
  have h29 : Checked 200705 928 421 := appendCheck h28 201601 15 rfl (by decide +kernel)
  have h30 : Checked 200705 960 436 := appendCheck h29 201633 15 rfl (by decide +kernel)
  have h31 : Checked 200705 992 453 := appendCheck h30 201665 17 rfl (by decide +kernel)
  have h32 : Checked 200705 1024 466 := appendCheck h31 201697 13 rfl (by decide +kernel)
  have h33 : Checked 200705 1056 483 := appendCheck h32 201729 17 rfl (by decide +kernel)
  have h34 : Checked 200705 1088 497 := appendCheck h33 201761 14 rfl (by decide +kernel)
  have h35 : Checked 200705 1120 514 := appendCheck h34 201793 17 rfl (by decide +kernel)
  have h36 : Checked 200705 1152 529 := appendCheck h35 201825 15 rfl (by decide +kernel)
  have h37 : Checked 200705 1184 543 := appendCheck h36 201857 14 rfl (by decide +kernel)
  have h38 : Checked 200705 1216 560 := appendCheck h37 201889 17 rfl (by decide +kernel)
  have h39 : Checked 200705 1248 577 := appendCheck h38 201921 17 rfl (by decide +kernel)
  have h40 : Checked 200705 1280 599 := appendCheck h39 201953 22 rfl (by decide +kernel)
  have h41 : Checked 200705 1312 611 := appendCheck h40 201985 12 rfl (by decide +kernel)
  have h42 : Checked 200705 1344 630 := appendCheck h41 202017 19 rfl (by decide +kernel)
  have h43 : Checked 200705 1376 642 := appendCheck h42 202049 12 rfl (by decide +kernel)
  have h44 : Checked 200705 1408 659 := appendCheck h43 202081 17 rfl (by decide +kernel)
  have h45 : Checked 200705 1440 674 := appendCheck h44 202113 15 rfl (by decide +kernel)
  have h46 : Checked 200705 1472 692 := appendCheck h45 202145 18 rfl (by decide +kernel)
  have h47 : Checked 200705 1504 706 := appendCheck h46 202177 14 rfl (by decide +kernel)
  have h48 : Checked 200705 1536 726 := appendCheck h47 202209 20 rfl (by decide +kernel)
  have h49 : Checked 200705 1568 738 := appendCheck h48 202241 12 rfl (by decide +kernel)
  have h50 : Checked 200705 1600 755 := appendCheck h49 202273 17 rfl (by decide +kernel)
  have h51 : Checked 200705 1632 769 := appendCheck h50 202305 14 rfl (by decide +kernel)
  have h52 : Checked 200705 1664 791 := appendCheck h51 202337 22 rfl (by decide +kernel)
  have h53 : Checked 200705 1696 805 := appendCheck h52 202369 14 rfl (by decide +kernel)
  have h54 : Checked 200705 1728 821 := appendCheck h53 202401 16 rfl (by decide +kernel)
  have h55 : Checked 200705 1760 838 := appendCheck h54 202433 17 rfl (by decide +kernel)
  have h56 : Checked 200705 1792 852 := appendCheck h55 202465 14 rfl (by decide +kernel)
  have h57 : Checked 200705 1824 870 := appendCheck h56 202497 18 rfl (by decide +kernel)
  have h58 : Checked 200705 1856 888 := appendCheck h57 202529 18 rfl (by decide +kernel)
  have h59 : Checked 200705 1888 903 := appendCheck h58 202561 15 rfl (by decide +kernel)
  have h60 : Checked 200705 1920 915 := appendCheck h59 202593 12 rfl (by decide +kernel)
  have h61 : Checked 200705 1952 929 := appendCheck h60 202625 14 rfl (by decide +kernel)
  have h62 : Checked 200705 1984 940 := appendCheck h61 202657 11 rfl (by decide +kernel)
  have h63 : Checked 200705 2016 952 := appendCheck h62 202689 12 rfl (by decide +kernel)
  have h64 : Checked 200705 2048 970 := appendCheck h63 202721 18 rfl (by decide +kernel)
  exact h64

theorem sharp (i j d : Nat)
    (h : valueAt i < 4096 ∧ valueAt j < 4096 ∧
      valueAt i = valueAt j + d) :
    H i = H j + d := by
  rw [(valueAt_ok i h.1).2, (valueAt_ok j h.2.1).2]
  exact h.2.2

theorem sharp_1 : H 202471 = H 202472 + 282 := by
  exact sharp 202471 202472 282 (by decide +kernel)

theorem sharp_2 : H 200843 = H 200842 + 256 := by
  exact sharp 200843 200842 256 (by decide +kernel)

theorem result (r : Nat → Nat → State) (e : r = run) :
    let f := fun n : Nat => (r 500 n).2.1 + (r 500 n).2.2
    let A := fun n : Nat =>
      f (n + 1) ≤ f n + 256 ∧ f n ≤ f (n + 1) + 282
    (∀ n : Nat, 200705 ≤ n → n ≤ 202752 →
      (r 500 n).1 = 1 ∧ (r 500 (n + 1)).1 = 1 ∧ A n) ∧
    f 202471 = f 202472 + 282 ∧
    f 200843 = f 200842 + 256 ∧
    ((List.range 2048).filter
      (fun i => f (200705 + i) == f (200705 + i + 1))).length = 970 := by
  subst r
  have hv := checked_sound allBlocks (by decide)
  refine ⟨?_, sharp_1, sharp_2, hv.2⟩
  intro n hn hn'
  have hu : n < 202753 := Nat.lt_succ_of_le hn'
  exact hv.1 n hn hu

end CertProof

theorem Conjectures.Collatz.AdjacentWindows0098Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let H := fun n : Nat => (run 500 n).2.1 + (run 500 n).2.2; let A := fun n : Nat => H (n+1) ≤ H n + 256 ∧ H n ≤ H (n+1) + 282; (∀ n : Nat, 200705 ≤ n → n ≤ 202752 → (run 500 n).1 = 1 ∧ (run 500 (n+1)).1 = 1 ∧ A n) ∧ H 202471 = H 202472 + 282 ∧ H 200843 = H 200842 + 256 ∧ ((List.range 2048).filter (fun i => H (200705+i) == H (200705+i+1))).length = 970) := by
  intro step run
  exact CertProof.result run rfl
