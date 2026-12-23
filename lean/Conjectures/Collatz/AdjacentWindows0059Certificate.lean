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
  (H (n + 1) ≤ H n + 282 ∧ H n ≤ H (n + 1) + 292)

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
  if x < 4096 ∧ y < 4096 ∧ y ≤ x + 282 ∧ x ≤ y + 292 then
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
      valueAt n ≤ valueAt (n + 1) + 292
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

theorem allBlocks : Checked 120833 2048 926 := by
  have h0 : Checked 120833 0 0 := emptyCheck 120833
  have h1 : Checked 120833 32 16 := appendCheck h0 120833 16 rfl (by decide +kernel)
  have h2 : Checked 120833 64 30 := appendCheck h1 120865 14 rfl (by decide +kernel)
  have h3 : Checked 120833 96 42 := appendCheck h2 120897 12 rfl (by decide +kernel)
  have h4 : Checked 120833 128 56 := appendCheck h3 120929 14 rfl (by decide +kernel)
  have h5 : Checked 120833 160 70 := appendCheck h4 120961 14 rfl (by decide +kernel)
  have h6 : Checked 120833 192 83 := appendCheck h5 120993 13 rfl (by decide +kernel)
  have h7 : Checked 120833 224 95 := appendCheck h6 121025 12 rfl (by decide +kernel)
  have h8 : Checked 120833 256 109 := appendCheck h7 121057 14 rfl (by decide +kernel)
  have h9 : Checked 120833 288 119 := appendCheck h8 121089 10 rfl (by decide +kernel)
  have h10 : Checked 120833 320 134 := appendCheck h9 121121 15 rfl (by decide +kernel)
  have h11 : Checked 120833 352 149 := appendCheck h10 121153 15 rfl (by decide +kernel)
  have h12 : Checked 120833 384 167 := appendCheck h11 121185 18 rfl (by decide +kernel)
  have h13 : Checked 120833 416 181 := appendCheck h12 121217 14 rfl (by decide +kernel)
  have h14 : Checked 120833 448 201 := appendCheck h13 121249 20 rfl (by decide +kernel)
  have h15 : Checked 120833 480 218 := appendCheck h14 121281 17 rfl (by decide +kernel)
  have h16 : Checked 120833 512 231 := appendCheck h15 121313 13 rfl (by decide +kernel)
  have h17 : Checked 120833 544 242 := appendCheck h16 121345 11 rfl (by decide +kernel)
  have h18 : Checked 120833 576 254 := appendCheck h17 121377 12 rfl (by decide +kernel)
  have h19 : Checked 120833 608 269 := appendCheck h18 121409 15 rfl (by decide +kernel)
  have h20 : Checked 120833 640 281 := appendCheck h19 121441 12 rfl (by decide +kernel)
  have h21 : Checked 120833 672 299 := appendCheck h20 121473 18 rfl (by decide +kernel)
  have h22 : Checked 120833 704 312 := appendCheck h21 121505 13 rfl (by decide +kernel)
  have h23 : Checked 120833 736 324 := appendCheck h22 121537 12 rfl (by decide +kernel)
  have h24 : Checked 120833 768 334 := appendCheck h23 121569 10 rfl (by decide +kernel)
  have h25 : Checked 120833 800 346 := appendCheck h24 121601 12 rfl (by decide +kernel)
  have h26 : Checked 120833 832 361 := appendCheck h25 121633 15 rfl (by decide +kernel)
  have h27 : Checked 120833 864 383 := appendCheck h26 121665 22 rfl (by decide +kernel)
  have h28 : Checked 120833 896 401 := appendCheck h27 121697 18 rfl (by decide +kernel)
  have h29 : Checked 120833 928 414 := appendCheck h28 121729 13 rfl (by decide +kernel)
  have h30 : Checked 120833 960 428 := appendCheck h29 121761 14 rfl (by decide +kernel)
  have h31 : Checked 120833 992 441 := appendCheck h30 121793 13 rfl (by decide +kernel)
  have h32 : Checked 120833 1024 453 := appendCheck h31 121825 12 rfl (by decide +kernel)
  have h33 : Checked 120833 1056 466 := appendCheck h32 121857 13 rfl (by decide +kernel)
  have h34 : Checked 120833 1088 487 := appendCheck h33 121889 21 rfl (by decide +kernel)
  have h35 : Checked 120833 1120 504 := appendCheck h34 121921 17 rfl (by decide +kernel)
  have h36 : Checked 120833 1152 517 := appendCheck h35 121953 13 rfl (by decide +kernel)
  have h37 : Checked 120833 1184 532 := appendCheck h36 121985 15 rfl (by decide +kernel)
  have h38 : Checked 120833 1216 544 := appendCheck h37 122017 12 rfl (by decide +kernel)
  have h39 : Checked 120833 1248 558 := appendCheck h38 122049 14 rfl (by decide +kernel)
  have h40 : Checked 120833 1280 569 := appendCheck h39 122081 11 rfl (by decide +kernel)
  have h41 : Checked 120833 1312 580 := appendCheck h40 122113 11 rfl (by decide +kernel)
  have h42 : Checked 120833 1344 594 := appendCheck h41 122145 14 rfl (by decide +kernel)
  have h43 : Checked 120833 1376 608 := appendCheck h42 122177 14 rfl (by decide +kernel)
  have h44 : Checked 120833 1408 621 := appendCheck h43 122209 13 rfl (by decide +kernel)
  have h45 : Checked 120833 1440 636 := appendCheck h44 122241 15 rfl (by decide +kernel)
  have h46 : Checked 120833 1472 653 := appendCheck h45 122273 17 rfl (by decide +kernel)
  have h47 : Checked 120833 1504 666 := appendCheck h46 122305 13 rfl (by decide +kernel)
  have h48 : Checked 120833 1536 683 := appendCheck h47 122337 17 rfl (by decide +kernel)
  have h49 : Checked 120833 1568 694 := appendCheck h48 122369 11 rfl (by decide +kernel)
  have h50 : Checked 120833 1600 707 := appendCheck h49 122401 13 rfl (by decide +kernel)
  have h51 : Checked 120833 1632 723 := appendCheck h50 122433 16 rfl (by decide +kernel)
  have h52 : Checked 120833 1664 741 := appendCheck h51 122465 18 rfl (by decide +kernel)
  have h53 : Checked 120833 1696 757 := appendCheck h52 122497 16 rfl (by decide +kernel)
  have h54 : Checked 120833 1728 776 := appendCheck h53 122529 19 rfl (by decide +kernel)
  have h55 : Checked 120833 1760 790 := appendCheck h54 122561 14 rfl (by decide +kernel)
  have h56 : Checked 120833 1792 801 := appendCheck h55 122593 11 rfl (by decide +kernel)
  have h57 : Checked 120833 1824 811 := appendCheck h56 122625 10 rfl (by decide +kernel)
  have h58 : Checked 120833 1856 829 := appendCheck h57 122657 18 rfl (by decide +kernel)
  have h59 : Checked 120833 1888 843 := appendCheck h58 122689 14 rfl (by decide +kernel)
  have h60 : Checked 120833 1920 862 := appendCheck h59 122721 19 rfl (by decide +kernel)
  have h61 : Checked 120833 1952 879 := appendCheck h60 122753 17 rfl (by decide +kernel)
  have h62 : Checked 120833 1984 896 := appendCheck h61 122785 17 rfl (by decide +kernel)
  have h63 : Checked 120833 2016 910 := appendCheck h62 122817 14 rfl (by decide +kernel)
  have h64 : Checked 120833 2048 926 := appendCheck h63 122849 16 rfl (by decide +kernel)
  exact h64

theorem sharp (i j d : Nat)
    (h : valueAt i < 4096 ∧ valueAt j < 4096 ∧
      valueAt i = valueAt j + d) :
    H i = H j + d := by
  rw [(valueAt_ok i h.1).2, (valueAt_ok j h.2.1).2]
  exact h.2.2

theorem sharp_1 : H 121951 = H 121952 + 292 := by
  exact sharp 121951 121952 292 (by decide +kernel)

theorem sharp_2 : H 121739 = H 121738 + 282 := by
  exact sharp 121739 121738 282 (by decide +kernel)

theorem result (r : Nat → Nat → State) (e : r = run) :
    let f := fun n : Nat => (r 500 n).2.1 + (r 500 n).2.2
    let A := fun n : Nat =>
      f (n + 1) ≤ f n + 282 ∧ f n ≤ f (n + 1) + 292
    (∀ n : Nat, 120833 ≤ n → n ≤ 122880 →
      (r 500 n).1 = 1 ∧ (r 500 (n + 1)).1 = 1 ∧ A n) ∧
    f 121951 = f 121952 + 292 ∧
    f 121739 = f 121738 + 282 ∧
    ((List.range 2048).filter
      (fun i => f (120833 + i) == f (120833 + i + 1))).length = 926 := by
  subst r
  have hv := checked_sound allBlocks (by decide)
  refine ⟨?_, sharp_1, sharp_2, hv.2⟩
  intro n hn hn'
  have hu : n < 122881 := Nat.lt_succ_of_le hn'
  exact hv.1 n hn hu

end CertProof

theorem Conjectures.Collatz.AdjacentWindows0059Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let H := fun n : Nat => (run 500 n).2.1 + (run 500 n).2.2; let A := fun n : Nat => H (n+1) ≤ H n + 282 ∧ H n ≤ H (n+1) + 292; (∀ n : Nat, 120833 ≤ n → n ≤ 122880 → (run 500 n).1 = 1 ∧ (run 500 (n+1)).1 = 1 ∧ A n) ∧ H 121951 = H 121952 + 292 ∧ H 121739 = H 121738 + 282 ∧ ((List.range 2048).filter (fun i => H (120833+i) == H (120833+i+1))).length = 926) := by
  intro step run
  exact CertProof.result run rfl
