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
  (H (n + 1) ≤ H n + 269 ∧ H n ≤ H (n + 1) + 282)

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
  if x < 4096 ∧ y < 4096 ∧ y ≤ x + 269 ∧ x ≤ y + 282 then
    (if x == y then 1 else 0)
  else 4096

noncomputable def pairAt (n : Nat) : Nat :=
  pairCost (valueAt n) (valueAt (n + 1))

theorem pairAt_ok (n : Nat) (h : pairAt n < 4096) :
    Good n ∧ pairAt n = (if H n == H (n + 1) then 1 else 0) := by
  unfold pairAt pairCost at h ⊢
  by_cases hc :
      valueAt n < 4096 ∧ valueAt (n + 1) < 4096 ∧
      valueAt (n + 1) ≤ valueAt n + 269 ∧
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

theorem allBlocks : Checked 217089 2048 938 := by
  have h0 : Checked 217089 0 0 := emptyCheck 217089
  have h1 : Checked 217089 32 11 := appendCheck h0 217089 11 rfl (by decide +kernel)
  have h2 : Checked 217089 64 26 := appendCheck h1 217121 15 rfl (by decide +kernel)
  have h3 : Checked 217089 96 37 := appendCheck h2 217153 11 rfl (by decide +kernel)
  have h4 : Checked 217089 128 54 := appendCheck h3 217185 17 rfl (by decide +kernel)
  have h5 : Checked 217089 160 70 := appendCheck h4 217217 16 rfl (by decide +kernel)
  have h6 : Checked 217089 192 84 := appendCheck h5 217249 14 rfl (by decide +kernel)
  have h7 : Checked 217089 224 100 := appendCheck h6 217281 16 rfl (by decide +kernel)
  have h8 : Checked 217089 256 112 := appendCheck h7 217313 12 rfl (by decide +kernel)
  have h9 : Checked 217089 288 125 := appendCheck h8 217345 13 rfl (by decide +kernel)
  have h10 : Checked 217089 320 142 := appendCheck h9 217377 17 rfl (by decide +kernel)
  have h11 : Checked 217089 352 152 := appendCheck h10 217409 10 rfl (by decide +kernel)
  have h12 : Checked 217089 384 168 := appendCheck h11 217441 16 rfl (by decide +kernel)
  have h13 : Checked 217089 416 183 := appendCheck h12 217473 15 rfl (by decide +kernel)
  have h14 : Checked 217089 448 199 := appendCheck h13 217505 16 rfl (by decide +kernel)
  have h15 : Checked 217089 480 211 := appendCheck h14 217537 12 rfl (by decide +kernel)
  have h16 : Checked 217089 512 222 := appendCheck h15 217569 11 rfl (by decide +kernel)
  have h17 : Checked 217089 544 233 := appendCheck h16 217601 11 rfl (by decide +kernel)
  have h18 : Checked 217089 576 249 := appendCheck h17 217633 16 rfl (by decide +kernel)
  have h19 : Checked 217089 608 266 := appendCheck h18 217665 17 rfl (by decide +kernel)
  have h20 : Checked 217089 640 283 := appendCheck h19 217697 17 rfl (by decide +kernel)
  have h21 : Checked 217089 672 302 := appendCheck h20 217729 19 rfl (by decide +kernel)
  have h22 : Checked 217089 704 319 := appendCheck h21 217761 17 rfl (by decide +kernel)
  have h23 : Checked 217089 736 330 := appendCheck h22 217793 11 rfl (by decide +kernel)
  have h24 : Checked 217089 768 342 := appendCheck h23 217825 12 rfl (by decide +kernel)
  have h25 : Checked 217089 800 365 := appendCheck h24 217857 23 rfl (by decide +kernel)
  have h26 : Checked 217089 832 383 := appendCheck h25 217889 18 rfl (by decide +kernel)
  have h27 : Checked 217089 864 400 := appendCheck h26 217921 17 rfl (by decide +kernel)
  have h28 : Checked 217089 896 417 := appendCheck h27 217953 17 rfl (by decide +kernel)
  have h29 : Checked 217089 928 429 := appendCheck h28 217985 12 rfl (by decide +kernel)
  have h30 : Checked 217089 960 442 := appendCheck h29 218017 13 rfl (by decide +kernel)
  have h31 : Checked 217089 992 458 := appendCheck h30 218049 16 rfl (by decide +kernel)
  have h32 : Checked 217089 1024 473 := appendCheck h31 218081 15 rfl (by decide +kernel)
  have h33 : Checked 217089 1056 484 := appendCheck h32 218113 11 rfl (by decide +kernel)
  have h34 : Checked 217089 1088 496 := appendCheck h33 218145 12 rfl (by decide +kernel)
  have h35 : Checked 217089 1120 513 := appendCheck h34 218177 17 rfl (by decide +kernel)
  have h36 : Checked 217089 1152 529 := appendCheck h35 218209 16 rfl (by decide +kernel)
  have h37 : Checked 217089 1184 546 := appendCheck h36 218241 17 rfl (by decide +kernel)
  have h38 : Checked 217089 1216 562 := appendCheck h37 218273 16 rfl (by decide +kernel)
  have h39 : Checked 217089 1248 581 := appendCheck h38 218305 19 rfl (by decide +kernel)
  have h40 : Checked 217089 1280 593 := appendCheck h39 218337 12 rfl (by decide +kernel)
  have h41 : Checked 217089 1312 607 := appendCheck h40 218369 14 rfl (by decide +kernel)
  have h42 : Checked 217089 1344 623 := appendCheck h41 218401 16 rfl (by decide +kernel)
  have h43 : Checked 217089 1376 638 := appendCheck h42 218433 15 rfl (by decide +kernel)
  have h44 : Checked 217089 1408 656 := appendCheck h43 218465 18 rfl (by decide +kernel)
  have h45 : Checked 217089 1440 670 := appendCheck h44 218497 14 rfl (by decide +kernel)
  have h46 : Checked 217089 1472 684 := appendCheck h45 218529 14 rfl (by decide +kernel)
  have h47 : Checked 217089 1504 696 := appendCheck h46 218561 12 rfl (by decide +kernel)
  have h48 : Checked 217089 1536 707 := appendCheck h47 218593 11 rfl (by decide +kernel)
  have h49 : Checked 217089 1568 718 := appendCheck h48 218625 11 rfl (by decide +kernel)
  have h50 : Checked 217089 1600 731 := appendCheck h49 218657 13 rfl (by decide +kernel)
  have h51 : Checked 217089 1632 745 := appendCheck h50 218689 14 rfl (by decide +kernel)
  have h52 : Checked 217089 1664 758 := appendCheck h51 218721 13 rfl (by decide +kernel)
  have h53 : Checked 217089 1696 774 := appendCheck h52 218753 16 rfl (by decide +kernel)
  have h54 : Checked 217089 1728 790 := appendCheck h53 218785 16 rfl (by decide +kernel)
  have h55 : Checked 217089 1760 805 := appendCheck h54 218817 15 rfl (by decide +kernel)
  have h56 : Checked 217089 1792 821 := appendCheck h55 218849 16 rfl (by decide +kernel)
  have h57 : Checked 217089 1824 836 := appendCheck h56 218881 15 rfl (by decide +kernel)
  have h58 : Checked 217089 1856 850 := appendCheck h57 218913 14 rfl (by decide +kernel)
  have h59 : Checked 217089 1888 865 := appendCheck h58 218945 15 rfl (by decide +kernel)
  have h60 : Checked 217089 1920 880 := appendCheck h59 218977 15 rfl (by decide +kernel)
  have h61 : Checked 217089 1952 894 := appendCheck h60 219009 14 rfl (by decide +kernel)
  have h62 : Checked 217089 1984 909 := appendCheck h61 219041 15 rfl (by decide +kernel)
  have h63 : Checked 217089 2016 925 := appendCheck h62 219073 16 rfl (by decide +kernel)
  have h64 : Checked 217089 2048 938 := appendCheck h63 219105 13 rfl (by decide +kernel)
  exact h64

theorem sharp (i j d : Nat)
    (h : valueAt i < 4096 ∧ valueAt j < 4096 ∧
      valueAt i = valueAt j + d) :
    H i = H j + d := by
  rw [(valueAt_ok i h.1).2, (valueAt_ok j h.2.1).2]
  exact h.2.2

theorem sharp_1 : H 217255 = H 217256 + 282 := by
  exact sharp 217255 217256 282 (by decide +kernel)

theorem sharp_2 : H 218449 = H 218448 + 269 := by
  exact sharp 218449 218448 269 (by decide +kernel)

theorem result (r : Nat → Nat → State) (e : r = run) :
    let f := fun n : Nat => (r 500 n).2.1 + (r 500 n).2.2
    let A := fun n : Nat =>
      f (n + 1) ≤ f n + 269 ∧ f n ≤ f (n + 1) + 282
    (∀ n : Nat, 217089 ≤ n → n ≤ 219136 →
      (r 500 n).1 = 1 ∧ (r 500 (n + 1)).1 = 1 ∧ A n) ∧
    f 217255 = f 217256 + 282 ∧
    f 218449 = f 218448 + 269 ∧
    ((List.range 2048).filter
      (fun i => f (217089 + i) == f (217089 + i + 1))).length = 938 := by
  subst r
  have hv := checked_sound allBlocks (by decide)
  refine ⟨?_, sharp_1, sharp_2, hv.2⟩
  intro n hn hn'
  have hu : n < 219137 := Nat.lt_succ_of_le hn'
  exact hv.1 n hn hu

end CertProof

theorem Conjectures.Collatz.AdjacentWindows0106Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let H := fun n : Nat => (run 500 n).2.1 + (run 500 n).2.2; let A := fun n : Nat => H (n+1) ≤ H n + 269 ∧ H n ≤ H (n+1) + 282; (∀ n : Nat, 217089 ≤ n → n ≤ 219136 → (run 500 n).1 = 1 ∧ (run 500 (n+1)).1 = 1 ∧ A n) ∧ H 217255 = H 217256 + 282 ∧ H 218449 = H 218448 + 269 ∧ ((List.range 2048).filter (fun i => H (217089+i) == H (217089+i+1))).length = 938) := by
  intro step run
  exact CertProof.result run rfl
