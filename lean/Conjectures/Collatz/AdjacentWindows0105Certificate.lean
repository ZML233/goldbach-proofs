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
  (H (n + 1) ≤ H n + 292 ∧ H n ≤ H (n + 1) + 292)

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
  if x < 4096 ∧ y < 4096 ∧ y ≤ x + 292 ∧ x ≤ y + 292 then
    (if x == y then 1 else 0)
  else 4096

noncomputable def pairAt (n : Nat) : Nat :=
  pairCost (valueAt n) (valueAt (n + 1))

theorem pairAt_ok (n : Nat) (h : pairAt n < 4096) :
    Good n ∧ pairAt n = (if H n == H (n + 1) then 1 else 0) := by
  unfold pairAt pairCost at h ⊢
  by_cases hc :
      valueAt n < 4096 ∧ valueAt (n + 1) < 4096 ∧
      valueAt (n + 1) ≤ valueAt n + 292 ∧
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

theorem allBlocks : Checked 215041 2048 968 := by
  have h0 : Checked 215041 0 0 := emptyCheck 215041
  have h1 : Checked 215041 32 15 := appendCheck h0 215041 15 rfl (by decide +kernel)
  have h2 : Checked 215041 64 29 := appendCheck h1 215073 14 rfl (by decide +kernel)
  have h3 : Checked 215041 96 40 := appendCheck h2 215105 11 rfl (by decide +kernel)
  have h4 : Checked 215041 128 52 := appendCheck h3 215137 12 rfl (by decide +kernel)
  have h5 : Checked 215041 160 64 := appendCheck h4 215169 12 rfl (by decide +kernel)
  have h6 : Checked 215041 192 77 := appendCheck h5 215201 13 rfl (by decide +kernel)
  have h7 : Checked 215041 224 93 := appendCheck h6 215233 16 rfl (by decide +kernel)
  have h8 : Checked 215041 256 110 := appendCheck h7 215265 17 rfl (by decide +kernel)
  have h9 : Checked 215041 288 121 := appendCheck h8 215297 11 rfl (by decide +kernel)
  have h10 : Checked 215041 320 140 := appendCheck h9 215329 19 rfl (by decide +kernel)
  have h11 : Checked 215041 352 153 := appendCheck h10 215361 13 rfl (by decide +kernel)
  have h12 : Checked 215041 384 165 := appendCheck h11 215393 12 rfl (by decide +kernel)
  have h13 : Checked 215041 416 187 := appendCheck h12 215425 22 rfl (by decide +kernel)
  have h14 : Checked 215041 448 205 := appendCheck h13 215457 18 rfl (by decide +kernel)
  have h15 : Checked 215041 480 220 := appendCheck h14 215489 15 rfl (by decide +kernel)
  have h16 : Checked 215041 512 233 := appendCheck h15 215521 13 rfl (by decide +kernel)
  have h17 : Checked 215041 544 245 := appendCheck h16 215553 12 rfl (by decide +kernel)
  have h18 : Checked 215041 576 269 := appendCheck h17 215585 24 rfl (by decide +kernel)
  have h19 : Checked 215041 608 284 := appendCheck h18 215617 15 rfl (by decide +kernel)
  have h20 : Checked 215041 640 299 := appendCheck h19 215649 15 rfl (by decide +kernel)
  have h21 : Checked 215041 672 317 := appendCheck h20 215681 18 rfl (by decide +kernel)
  have h22 : Checked 215041 704 333 := appendCheck h21 215713 16 rfl (by decide +kernel)
  have h23 : Checked 215041 736 347 := appendCheck h22 215745 14 rfl (by decide +kernel)
  have h24 : Checked 215041 768 361 := appendCheck h23 215777 14 rfl (by decide +kernel)
  have h25 : Checked 215041 800 373 := appendCheck h24 215809 12 rfl (by decide +kernel)
  have h26 : Checked 215041 832 389 := appendCheck h25 215841 16 rfl (by decide +kernel)
  have h27 : Checked 215041 864 405 := appendCheck h26 215873 16 rfl (by decide +kernel)
  have h28 : Checked 215041 896 420 := appendCheck h27 215905 15 rfl (by decide +kernel)
  have h29 : Checked 215041 928 433 := appendCheck h28 215937 13 rfl (by decide +kernel)
  have h30 : Checked 215041 960 452 := appendCheck h29 215969 19 rfl (by decide +kernel)
  have h31 : Checked 215041 992 466 := appendCheck h30 216001 14 rfl (by decide +kernel)
  have h32 : Checked 215041 1024 477 := appendCheck h31 216033 11 rfl (by decide +kernel)
  have h33 : Checked 215041 1056 497 := appendCheck h32 216065 20 rfl (by decide +kernel)
  have h34 : Checked 215041 1088 510 := appendCheck h33 216097 13 rfl (by decide +kernel)
  have h35 : Checked 215041 1120 522 := appendCheck h34 216129 12 rfl (by decide +kernel)
  have h36 : Checked 215041 1152 534 := appendCheck h35 216161 12 rfl (by decide +kernel)
  have h37 : Checked 215041 1184 548 := appendCheck h36 216193 14 rfl (by decide +kernel)
  have h38 : Checked 215041 1216 561 := appendCheck h37 216225 13 rfl (by decide +kernel)
  have h39 : Checked 215041 1248 578 := appendCheck h38 216257 17 rfl (by decide +kernel)
  have h40 : Checked 215041 1280 595 := appendCheck h39 216289 17 rfl (by decide +kernel)
  have h41 : Checked 215041 1312 610 := appendCheck h40 216321 15 rfl (by decide +kernel)
  have h42 : Checked 215041 1344 630 := appendCheck h41 216353 20 rfl (by decide +kernel)
  have h43 : Checked 215041 1376 646 := appendCheck h42 216385 16 rfl (by decide +kernel)
  have h44 : Checked 215041 1408 658 := appendCheck h43 216417 12 rfl (by decide +kernel)
  have h45 : Checked 215041 1440 676 := appendCheck h44 216449 18 rfl (by decide +kernel)
  have h46 : Checked 215041 1472 693 := appendCheck h45 216481 17 rfl (by decide +kernel)
  have h47 : Checked 215041 1504 708 := appendCheck h46 216513 15 rfl (by decide +kernel)
  have h48 : Checked 215041 1536 721 := appendCheck h47 216545 13 rfl (by decide +kernel)
  have h49 : Checked 215041 1568 738 := appendCheck h48 216577 17 rfl (by decide +kernel)
  have h50 : Checked 215041 1600 753 := appendCheck h49 216609 15 rfl (by decide +kernel)
  have h51 : Checked 215041 1632 767 := appendCheck h50 216641 14 rfl (by decide +kernel)
  have h52 : Checked 215041 1664 780 := appendCheck h51 216673 13 rfl (by decide +kernel)
  have h53 : Checked 215041 1696 800 := appendCheck h52 216705 20 rfl (by decide +kernel)
  have h54 : Checked 215041 1728 818 := appendCheck h53 216737 18 rfl (by decide +kernel)
  have h55 : Checked 215041 1760 833 := appendCheck h54 216769 15 rfl (by decide +kernel)
  have h56 : Checked 215041 1792 849 := appendCheck h55 216801 16 rfl (by decide +kernel)
  have h57 : Checked 215041 1824 860 := appendCheck h56 216833 11 rfl (by decide +kernel)
  have h58 : Checked 215041 1856 880 := appendCheck h57 216865 20 rfl (by decide +kernel)
  have h59 : Checked 215041 1888 898 := appendCheck h58 216897 18 rfl (by decide +kernel)
  have h60 : Checked 215041 1920 916 := appendCheck h59 216929 18 rfl (by decide +kernel)
  have h61 : Checked 215041 1952 931 := appendCheck h60 216961 15 rfl (by decide +kernel)
  have h62 : Checked 215041 1984 947 := appendCheck h61 216993 16 rfl (by decide +kernel)
  have h63 : Checked 215041 2016 957 := appendCheck h62 217025 10 rfl (by decide +kernel)
  have h64 : Checked 215041 2048 968 := appendCheck h63 217057 11 rfl (by decide +kernel)
  exact h64

theorem sharp (i j d : Nat)
    (h : valueAt i < 4096 ∧ valueAt j < 4096 ∧
      valueAt i = valueAt j + d) :
    H i = H j + d := by
  rw [(valueAt_ok i h.1).2, (valueAt_ok j h.2.1).2]
  exact h.2.2

theorem sharp_1 : H 216367 = H 216368 + 292 := by
  exact sharp 216367 216368 292 (by decide +kernel)

theorem sharp_2 : H 216367 = H 216366 + 292 := by
  exact sharp 216367 216366 292 (by decide +kernel)

theorem result (r : Nat → Nat → State) (e : r = run) :
    let f := fun n : Nat => (r 500 n).2.1 + (r 500 n).2.2
    let A := fun n : Nat =>
      f (n + 1) ≤ f n + 292 ∧ f n ≤ f (n + 1) + 292
    (∀ n : Nat, 215041 ≤ n → n ≤ 217088 →
      (r 500 n).1 = 1 ∧ (r 500 (n + 1)).1 = 1 ∧ A n) ∧
    f 216367 = f 216368 + 292 ∧
    f 216367 = f 216366 + 292 ∧
    ((List.range 2048).filter
      (fun i => f (215041 + i) == f (215041 + i + 1))).length = 968 := by
  subst r
  have hv := checked_sound allBlocks (by decide)
  refine ⟨?_, sharp_1, sharp_2, hv.2⟩
  intro n hn hn'
  have hu : n < 217089 := Nat.lt_succ_of_le hn'
  exact hv.1 n hn hu

end CertProof

theorem Conjectures.Collatz.AdjacentWindows0105Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let H := fun n : Nat => (run 500 n).2.1 + (run 500 n).2.2; let A := fun n : Nat => H (n+1) ≤ H n + 292 ∧ H n ≤ H (n+1) + 292; (∀ n : Nat, 215041 ≤ n → n ≤ 217088 → (run 500 n).1 = 1 ∧ (run 500 (n+1)).1 = 1 ∧ A n) ∧ H 216367 = H 216368 + 292 ∧ H 216367 = H 216366 + 292 ∧ ((List.range 2048).filter (fun i => H (215041+i) == H (215041+i+1))).length = 968) := by
  intro step run
  exact CertProof.result run rfl
