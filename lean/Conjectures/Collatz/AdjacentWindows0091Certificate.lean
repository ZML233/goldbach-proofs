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
  (H (n + 1) ≤ H n + 274 ∧ H n ≤ H (n + 1) + 274)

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
  if x < 4096 ∧ y < 4096 ∧ y ≤ x + 274 ∧ x ≤ y + 274 then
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

theorem allBlocks : Checked 186369 2048 975 := by
  have h0 : Checked 186369 0 0 := emptyCheck 186369
  have h1 : Checked 186369 32 18 := appendCheck h0 186369 18 rfl (by decide +kernel)
  have h2 : Checked 186369 64 34 := appendCheck h1 186401 16 rfl (by decide +kernel)
  have h3 : Checked 186369 96 49 := appendCheck h2 186433 15 rfl (by decide +kernel)
  have h4 : Checked 186369 128 62 := appendCheck h3 186465 13 rfl (by decide +kernel)
  have h5 : Checked 186369 160 76 := appendCheck h4 186497 14 rfl (by decide +kernel)
  have h6 : Checked 186369 192 91 := appendCheck h5 186529 15 rfl (by decide +kernel)
  have h7 : Checked 186369 224 104 := appendCheck h6 186561 13 rfl (by decide +kernel)
  have h8 : Checked 186369 256 117 := appendCheck h7 186593 13 rfl (by decide +kernel)
  have h9 : Checked 186369 288 139 := appendCheck h8 186625 22 rfl (by decide +kernel)
  have h10 : Checked 186369 320 155 := appendCheck h9 186657 16 rfl (by decide +kernel)
  have h11 : Checked 186369 352 173 := appendCheck h10 186689 18 rfl (by decide +kernel)
  have h12 : Checked 186369 384 189 := appendCheck h11 186721 16 rfl (by decide +kernel)
  have h13 : Checked 186369 416 215 := appendCheck h12 186753 26 rfl (by decide +kernel)
  have h14 : Checked 186369 448 236 := appendCheck h13 186785 21 rfl (by decide +kernel)
  have h15 : Checked 186369 480 250 := appendCheck h14 186817 14 rfl (by decide +kernel)
  have h16 : Checked 186369 512 260 := appendCheck h15 186849 10 rfl (by decide +kernel)
  have h17 : Checked 186369 544 271 := appendCheck h16 186881 11 rfl (by decide +kernel)
  have h18 : Checked 186369 576 287 := appendCheck h17 186913 16 rfl (by decide +kernel)
  have h19 : Checked 186369 608 302 := appendCheck h18 186945 15 rfl (by decide +kernel)
  have h20 : Checked 186369 640 319 := appendCheck h19 186977 17 rfl (by decide +kernel)
  have h21 : Checked 186369 672 333 := appendCheck h20 187009 14 rfl (by decide +kernel)
  have h22 : Checked 186369 704 346 := appendCheck h21 187041 13 rfl (by decide +kernel)
  have h23 : Checked 186369 736 357 := appendCheck h22 187073 11 rfl (by decide +kernel)
  have h24 : Checked 186369 768 373 := appendCheck h23 187105 16 rfl (by decide +kernel)
  have h25 : Checked 186369 800 387 := appendCheck h24 187137 14 rfl (by decide +kernel)
  have h26 : Checked 186369 832 402 := appendCheck h25 187169 15 rfl (by decide +kernel)
  have h27 : Checked 186369 864 421 := appendCheck h26 187201 19 rfl (by decide +kernel)
  have h28 : Checked 186369 896 443 := appendCheck h27 187233 22 rfl (by decide +kernel)
  have h29 : Checked 186369 928 458 := appendCheck h28 187265 15 rfl (by decide +kernel)
  have h30 : Checked 186369 960 474 := appendCheck h29 187297 16 rfl (by decide +kernel)
  have h31 : Checked 186369 992 490 := appendCheck h30 187329 16 rfl (by decide +kernel)
  have h32 : Checked 186369 1024 507 := appendCheck h31 187361 17 rfl (by decide +kernel)
  have h33 : Checked 186369 1056 520 := appendCheck h32 187393 13 rfl (by decide +kernel)
  have h34 : Checked 186369 1088 532 := appendCheck h33 187425 12 rfl (by decide +kernel)
  have h35 : Checked 186369 1120 545 := appendCheck h34 187457 13 rfl (by decide +kernel)
  have h36 : Checked 186369 1152 559 := appendCheck h35 187489 14 rfl (by decide +kernel)
  have h37 : Checked 186369 1184 583 := appendCheck h36 187521 24 rfl (by decide +kernel)
  have h38 : Checked 186369 1216 597 := appendCheck h37 187553 14 rfl (by decide +kernel)
  have h39 : Checked 186369 1248 612 := appendCheck h38 187585 15 rfl (by decide +kernel)
  have h40 : Checked 186369 1280 627 := appendCheck h39 187617 15 rfl (by decide +kernel)
  have h41 : Checked 186369 1312 639 := appendCheck h40 187649 12 rfl (by decide +kernel)
  have h42 : Checked 186369 1344 652 := appendCheck h41 187681 13 rfl (by decide +kernel)
  have h43 : Checked 186369 1376 664 := appendCheck h42 187713 12 rfl (by decide +kernel)
  have h44 : Checked 186369 1408 678 := appendCheck h43 187745 14 rfl (by decide +kernel)
  have h45 : Checked 186369 1440 689 := appendCheck h44 187777 11 rfl (by decide +kernel)
  have h46 : Checked 186369 1472 707 := appendCheck h45 187809 18 rfl (by decide +kernel)
  have h47 : Checked 186369 1504 720 := appendCheck h46 187841 13 rfl (by decide +kernel)
  have h48 : Checked 186369 1536 737 := appendCheck h47 187873 17 rfl (by decide +kernel)
  have h49 : Checked 186369 1568 751 := appendCheck h48 187905 14 rfl (by decide +kernel)
  have h50 : Checked 186369 1600 763 := appendCheck h49 187937 12 rfl (by decide +kernel)
  have h51 : Checked 186369 1632 780 := appendCheck h50 187969 17 rfl (by decide +kernel)
  have h52 : Checked 186369 1664 800 := appendCheck h51 188001 20 rfl (by decide +kernel)
  have h53 : Checked 186369 1696 814 := appendCheck h52 188033 14 rfl (by decide +kernel)
  have h54 : Checked 186369 1728 826 := appendCheck h53 188065 12 rfl (by decide +kernel)
  have h55 : Checked 186369 1760 840 := appendCheck h54 188097 14 rfl (by decide +kernel)
  have h56 : Checked 186369 1792 855 := appendCheck h55 188129 15 rfl (by decide +kernel)
  have h57 : Checked 186369 1824 866 := appendCheck h56 188161 11 rfl (by decide +kernel)
  have h58 : Checked 186369 1856 884 := appendCheck h57 188193 18 rfl (by decide +kernel)
  have h59 : Checked 186369 1888 898 := appendCheck h58 188225 14 rfl (by decide +kernel)
  have h60 : Checked 186369 1920 914 := appendCheck h59 188257 16 rfl (by decide +kernel)
  have h61 : Checked 186369 1952 930 := appendCheck h60 188289 16 rfl (by decide +kernel)
  have h62 : Checked 186369 1984 947 := appendCheck h61 188321 17 rfl (by decide +kernel)
  have h63 : Checked 186369 2016 958 := appendCheck h62 188353 11 rfl (by decide +kernel)
  have h64 : Checked 186369 2048 975 := appendCheck h63 188385 17 rfl (by decide +kernel)
  exact h64

theorem sharp (i j d : Nat)
    (h : valueAt i < 4096 ∧ valueAt j < 4096 ∧
      valueAt i = valueAt j + d) :
    H i = H j + d := by
  rw [(valueAt_ok i h.1).2, (valueAt_ok j h.2.1).2]
  exact h.2.2

theorem sharp_1 : H 187561 = H 187562 + 274 := by
  exact sharp 187561 187562 274 (by decide +kernel)

theorem sharp_2 : H 187561 = H 187560 + 274 := by
  exact sharp 187561 187560 274 (by decide +kernel)

theorem result (r : Nat → Nat → State) (e : r = run) :
    let f := fun n : Nat => (r 500 n).2.1 + (r 500 n).2.2
    let A := fun n : Nat =>
      f (n + 1) ≤ f n + 274 ∧ f n ≤ f (n + 1) + 274
    (∀ n : Nat, 186369 ≤ n → n ≤ 188416 →
      (r 500 n).1 = 1 ∧ (r 500 (n + 1)).1 = 1 ∧ A n) ∧
    f 187561 = f 187562 + 274 ∧
    f 187561 = f 187560 + 274 ∧
    ((List.range 2048).filter
      (fun i => f (186369 + i) == f (186369 + i + 1))).length = 975 := by
  subst r
  have hv := checked_sound allBlocks (by decide)
  refine ⟨?_, sharp_1, sharp_2, hv.2⟩
  intro n hn hn'
  have hu : n < 188417 := Nat.lt_succ_of_le hn'
  exact hv.1 n hn hu

end CertProof

theorem Conjectures.Collatz.AdjacentWindows0091Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let H := fun n : Nat => (run 500 n).2.1 + (run 500 n).2.2; let A := fun n : Nat => H (n+1) ≤ H n + 274 ∧ H n ≤ H (n+1) + 274; (∀ n : Nat, 186369 ≤ n → n ≤ 188416 → (run 500 n).1 = 1 ∧ (run 500 (n+1)).1 = 1 ∧ A n) ∧ H 187561 = H 187562 + 274 ∧ H 187561 = H 187560 + 274 ∧ ((List.range 2048).filter (fun i => H (186369+i) == H (186369+i+1))).length = 975) := by
  intro step run
  exact CertProof.result run rfl
