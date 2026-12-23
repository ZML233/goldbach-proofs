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
  (H (n + 1) ≤ H n + 287 ∧ H n ≤ H (n + 1) + 287)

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
  if x < 4096 ∧ y < 4096 ∧ y ≤ x + 287 ∧ x ≤ y + 287 then
    (if x == y then 1 else 0)
  else 4096

noncomputable def pairAt (n : Nat) : Nat :=
  pairCost (valueAt n) (valueAt (n + 1))

theorem pairAt_ok (n : Nat) (h : pairAt n < 4096) :
    Good n ∧ pairAt n = (if H n == H (n + 1) then 1 else 0) := by
  unfold pairAt pairCost at h ⊢
  by_cases hc :
      valueAt n < 4096 ∧ valueAt (n + 1) < 4096 ∧
      valueAt (n + 1) ≤ valueAt n + 287 ∧
      valueAt n ≤ valueAt (n + 1) + 287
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

theorem allBlocks : Checked 167937 2048 953 := by
  have h0 : Checked 167937 0 0 := emptyCheck 167937
  have h1 : Checked 167937 32 16 := appendCheck h0 167937 16 rfl (by decide +kernel)
  have h2 : Checked 167937 64 31 := appendCheck h1 167969 15 rfl (by decide +kernel)
  have h3 : Checked 167937 96 43 := appendCheck h2 168001 12 rfl (by decide +kernel)
  have h4 : Checked 167937 128 56 := appendCheck h3 168033 13 rfl (by decide +kernel)
  have h5 : Checked 167937 160 68 := appendCheck h4 168065 12 rfl (by decide +kernel)
  have h6 : Checked 167937 192 80 := appendCheck h5 168097 12 rfl (by decide +kernel)
  have h7 : Checked 167937 224 98 := appendCheck h6 168129 18 rfl (by decide +kernel)
  have h8 : Checked 167937 256 110 := appendCheck h7 168161 12 rfl (by decide +kernel)
  have h9 : Checked 167937 288 127 := appendCheck h8 168193 17 rfl (by decide +kernel)
  have h10 : Checked 167937 320 144 := appendCheck h9 168225 17 rfl (by decide +kernel)
  have h11 : Checked 167937 352 157 := appendCheck h10 168257 13 rfl (by decide +kernel)
  have h12 : Checked 167937 384 172 := appendCheck h11 168289 15 rfl (by decide +kernel)
  have h13 : Checked 167937 416 190 := appendCheck h12 168321 18 rfl (by decide +kernel)
  have h14 : Checked 167937 448 213 := appendCheck h13 168353 23 rfl (by decide +kernel)
  have h15 : Checked 167937 480 226 := appendCheck h14 168385 13 rfl (by decide +kernel)
  have h16 : Checked 167937 512 238 := appendCheck h15 168417 12 rfl (by decide +kernel)
  have h17 : Checked 167937 544 251 := appendCheck h16 168449 13 rfl (by decide +kernel)
  have h18 : Checked 167937 576 266 := appendCheck h17 168481 15 rfl (by decide +kernel)
  have h19 : Checked 167937 608 281 := appendCheck h18 168513 15 rfl (by decide +kernel)
  have h20 : Checked 167937 640 297 := appendCheck h19 168545 16 rfl (by decide +kernel)
  have h21 : Checked 167937 672 314 := appendCheck h20 168577 17 rfl (by decide +kernel)
  have h22 : Checked 167937 704 326 := appendCheck h21 168609 12 rfl (by decide +kernel)
  have h23 : Checked 167937 736 341 := appendCheck h22 168641 15 rfl (by decide +kernel)
  have h24 : Checked 167937 768 351 := appendCheck h23 168673 10 rfl (by decide +kernel)
  have h25 : Checked 167937 800 363 := appendCheck h24 168705 12 rfl (by decide +kernel)
  have h26 : Checked 167937 832 377 := appendCheck h25 168737 14 rfl (by decide +kernel)
  have h27 : Checked 167937 864 395 := appendCheck h26 168769 18 rfl (by decide +kernel)
  have h28 : Checked 167937 896 411 := appendCheck h27 168801 16 rfl (by decide +kernel)
  have h29 : Checked 167937 928 430 := appendCheck h28 168833 19 rfl (by decide +kernel)
  have h30 : Checked 167937 960 446 := appendCheck h29 168865 16 rfl (by decide +kernel)
  have h31 : Checked 167937 992 461 := appendCheck h30 168897 15 rfl (by decide +kernel)
  have h32 : Checked 167937 1024 481 := appendCheck h31 168929 20 rfl (by decide +kernel)
  have h33 : Checked 167937 1056 496 := appendCheck h32 168961 15 rfl (by decide +kernel)
  have h34 : Checked 167937 1088 509 := appendCheck h33 168993 13 rfl (by decide +kernel)
  have h35 : Checked 167937 1120 525 := appendCheck h34 169025 16 rfl (by decide +kernel)
  have h36 : Checked 167937 1152 538 := appendCheck h35 169057 13 rfl (by decide +kernel)
  have h37 : Checked 167937 1184 554 := appendCheck h36 169089 16 rfl (by decide +kernel)
  have h38 : Checked 167937 1216 570 := appendCheck h37 169121 16 rfl (by decide +kernel)
  have h39 : Checked 167937 1248 587 := appendCheck h38 169153 17 rfl (by decide +kernel)
  have h40 : Checked 167937 1280 604 := appendCheck h39 169185 17 rfl (by decide +kernel)
  have h41 : Checked 167937 1312 614 := appendCheck h40 169217 10 rfl (by decide +kernel)
  have h42 : Checked 167937 1344 627 := appendCheck h41 169249 13 rfl (by decide +kernel)
  have h43 : Checked 167937 1376 644 := appendCheck h42 169281 17 rfl (by decide +kernel)
  have h44 : Checked 167937 1408 657 := appendCheck h43 169313 13 rfl (by decide +kernel)
  have h45 : Checked 167937 1440 669 := appendCheck h44 169345 12 rfl (by decide +kernel)
  have h46 : Checked 167937 1472 681 := appendCheck h45 169377 12 rfl (by decide +kernel)
  have h47 : Checked 167937 1504 693 := appendCheck h46 169409 12 rfl (by decide +kernel)
  have h48 : Checked 167937 1536 706 := appendCheck h47 169441 13 rfl (by decide +kernel)
  have h49 : Checked 167937 1568 718 := appendCheck h48 169473 12 rfl (by decide +kernel)
  have h50 : Checked 167937 1600 733 := appendCheck h49 169505 15 rfl (by decide +kernel)
  have h51 : Checked 167937 1632 748 := appendCheck h50 169537 15 rfl (by decide +kernel)
  have h52 : Checked 167937 1664 766 := appendCheck h51 169569 18 rfl (by decide +kernel)
  have h53 : Checked 167937 1696 780 := appendCheck h52 169601 14 rfl (by decide +kernel)
  have h54 : Checked 167937 1728 798 := appendCheck h53 169633 18 rfl (by decide +kernel)
  have h55 : Checked 167937 1760 814 := appendCheck h54 169665 16 rfl (by decide +kernel)
  have h56 : Checked 167937 1792 827 := appendCheck h55 169697 13 rfl (by decide +kernel)
  have h57 : Checked 167937 1824 842 := appendCheck h56 169729 15 rfl (by decide +kernel)
  have h58 : Checked 167937 1856 862 := appendCheck h57 169761 20 rfl (by decide +kernel)
  have h59 : Checked 167937 1888 877 := appendCheck h58 169793 15 rfl (by decide +kernel)
  have h60 : Checked 167937 1920 892 := appendCheck h59 169825 15 rfl (by decide +kernel)
  have h61 : Checked 167937 1952 906 := appendCheck h60 169857 14 rfl (by decide +kernel)
  have h62 : Checked 167937 1984 921 := appendCheck h61 169889 15 rfl (by decide +kernel)
  have h63 : Checked 167937 2016 938 := appendCheck h62 169921 17 rfl (by decide +kernel)
  have h64 : Checked 167937 2048 953 := appendCheck h63 169953 15 rfl (by decide +kernel)
  exact h64

theorem sharp (i j d : Nat)
    (h : valueAt i < 4096 ∧ valueAt j < 4096 ∧
      valueAt i = valueAt j + d) :
    H i = H j + d := by
  rw [(valueAt_ok i h.1).2, (valueAt_ok j h.2.1).2]
  exact h.2.2

theorem sharp_1 : H 168281 = H 168282 + 287 := by
  exact sharp 168281 168282 287 (by decide +kernel)

theorem sharp_2 : H 168281 = H 168280 + 287 := by
  exact sharp 168281 168280 287 (by decide +kernel)

theorem result (r : Nat → Nat → State) (e : r = run) :
    let f := fun n : Nat => (r 500 n).2.1 + (r 500 n).2.2
    let A := fun n : Nat =>
      f (n + 1) ≤ f n + 287 ∧ f n ≤ f (n + 1) + 287
    (∀ n : Nat, 167937 ≤ n → n ≤ 169984 →
      (r 500 n).1 = 1 ∧ (r 500 (n + 1)).1 = 1 ∧ A n) ∧
    f 168281 = f 168282 + 287 ∧
    f 168281 = f 168280 + 287 ∧
    ((List.range 2048).filter
      (fun i => f (167937 + i) == f (167937 + i + 1))).length = 953 := by
  subst r
  have hv := checked_sound allBlocks (by decide)
  refine ⟨?_, sharp_1, sharp_2, hv.2⟩
  intro n hn hn'
  have hu : n < 169985 := Nat.lt_succ_of_le hn'
  exact hv.1 n hn hu

end CertProof

theorem Conjectures.Collatz.AdjacentWindows0082Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let H := fun n : Nat => (run 500 n).2.1 + (run 500 n).2.2; let A := fun n : Nat => H (n+1) ≤ H n + 287 ∧ H n ≤ H (n+1) + 287; (∀ n : Nat, 167937 ≤ n → n ≤ 169984 → (run 500 n).1 = 1 ∧ (run 500 (n+1)).1 = 1 ∧ A n) ∧ H 168281 = H 168282 + 287 ∧ H 168281 = H 168280 + 287 ∧ ((List.range 2048).filter (fun i => H (167937+i) == H (167937+i+1))).length = 953) := by
  intro step run
  exact CertProof.result run rfl
