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
  (H (n + 1) ≤ H n + 300 ∧ H n ≤ H (n + 1) + 274)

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
  if x < 4096 ∧ y < 4096 ∧ y ≤ x + 300 ∧ x ≤ y + 274 then
    (if x == y then 1 else 0)
  else 4096

noncomputable def pairAt (n : Nat) : Nat :=
  pairCost (valueAt n) (valueAt (n + 1))

theorem pairAt_ok (n : Nat) (h : pairAt n < 4096) :
    Good n ∧ pairAt n = (if H n == H (n + 1) then 1 else 0) := by
  unfold pairAt pairCost at h ⊢
  by_cases hc :
      valueAt n < 4096 ∧ valueAt (n + 1) < 4096 ∧
      valueAt (n + 1) ≤ valueAt n + 300 ∧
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

theorem allBlocks : Checked 180225 2048 971 := by
  have h0 : Checked 180225 0 0 := emptyCheck 180225
  have h1 : Checked 180225 32 14 := appendCheck h0 180225 14 rfl (by decide +kernel)
  have h2 : Checked 180225 64 25 := appendCheck h1 180257 11 rfl (by decide +kernel)
  have h3 : Checked 180225 96 37 := appendCheck h2 180289 12 rfl (by decide +kernel)
  have h4 : Checked 180225 128 51 := appendCheck h3 180321 14 rfl (by decide +kernel)
  have h5 : Checked 180225 160 65 := appendCheck h4 180353 14 rfl (by decide +kernel)
  have h6 : Checked 180225 192 80 := appendCheck h5 180385 15 rfl (by decide +kernel)
  have h7 : Checked 180225 224 97 := appendCheck h6 180417 17 rfl (by decide +kernel)
  have h8 : Checked 180225 256 110 := appendCheck h7 180449 13 rfl (by decide +kernel)
  have h9 : Checked 180225 288 124 := appendCheck h8 180481 14 rfl (by decide +kernel)
  have h10 : Checked 180225 320 141 := appendCheck h9 180513 17 rfl (by decide +kernel)
  have h11 : Checked 180225 352 156 := appendCheck h10 180545 15 rfl (by decide +kernel)
  have h12 : Checked 180225 384 170 := appendCheck h11 180577 14 rfl (by decide +kernel)
  have h13 : Checked 180225 416 194 := appendCheck h12 180609 24 rfl (by decide +kernel)
  have h14 : Checked 180225 448 209 := appendCheck h13 180641 15 rfl (by decide +kernel)
  have h15 : Checked 180225 480 224 := appendCheck h14 180673 15 rfl (by decide +kernel)
  have h16 : Checked 180225 512 236 := appendCheck h15 180705 12 rfl (by decide +kernel)
  have h17 : Checked 180225 544 256 := appendCheck h16 180737 20 rfl (by decide +kernel)
  have h18 : Checked 180225 576 271 := appendCheck h17 180769 15 rfl (by decide +kernel)
  have h19 : Checked 180225 608 286 := appendCheck h18 180801 15 rfl (by decide +kernel)
  have h20 : Checked 180225 640 305 := appendCheck h19 180833 19 rfl (by decide +kernel)
  have h21 : Checked 180225 672 320 := appendCheck h20 180865 15 rfl (by decide +kernel)
  have h22 : Checked 180225 704 336 := appendCheck h21 180897 16 rfl (by decide +kernel)
  have h23 : Checked 180225 736 351 := appendCheck h22 180929 15 rfl (by decide +kernel)
  have h24 : Checked 180225 768 364 := appendCheck h23 180961 13 rfl (by decide +kernel)
  have h25 : Checked 180225 800 378 := appendCheck h24 180993 14 rfl (by decide +kernel)
  have h26 : Checked 180225 832 392 := appendCheck h25 181025 14 rfl (by decide +kernel)
  have h27 : Checked 180225 864 409 := appendCheck h26 181057 17 rfl (by decide +kernel)
  have h28 : Checked 180225 896 423 := appendCheck h27 181089 14 rfl (by decide +kernel)
  have h29 : Checked 180225 928 442 := appendCheck h28 181121 19 rfl (by decide +kernel)
  have h30 : Checked 180225 960 460 := appendCheck h29 181153 18 rfl (by decide +kernel)
  have h31 : Checked 180225 992 478 := appendCheck h30 181185 18 rfl (by decide +kernel)
  have h32 : Checked 180225 1024 495 := appendCheck h31 181217 17 rfl (by decide +kernel)
  have h33 : Checked 180225 1056 515 := appendCheck h32 181249 20 rfl (by decide +kernel)
  have h34 : Checked 180225 1088 531 := appendCheck h33 181281 16 rfl (by decide +kernel)
  have h35 : Checked 180225 1120 546 := appendCheck h34 181313 15 rfl (by decide +kernel)
  have h36 : Checked 180225 1152 561 := appendCheck h35 181345 15 rfl (by decide +kernel)
  have h37 : Checked 180225 1184 579 := appendCheck h36 181377 18 rfl (by decide +kernel)
  have h38 : Checked 180225 1216 594 := appendCheck h37 181409 15 rfl (by decide +kernel)
  have h39 : Checked 180225 1248 607 := appendCheck h38 181441 13 rfl (by decide +kernel)
  have h40 : Checked 180225 1280 624 := appendCheck h39 181473 17 rfl (by decide +kernel)
  have h41 : Checked 180225 1312 638 := appendCheck h40 181505 14 rfl (by decide +kernel)
  have h42 : Checked 180225 1344 655 := appendCheck h41 181537 17 rfl (by decide +kernel)
  have h43 : Checked 180225 1376 670 := appendCheck h42 181569 15 rfl (by decide +kernel)
  have h44 : Checked 180225 1408 685 := appendCheck h43 181601 15 rfl (by decide +kernel)
  have h45 : Checked 180225 1440 696 := appendCheck h44 181633 11 rfl (by decide +kernel)
  have h46 : Checked 180225 1472 712 := appendCheck h45 181665 16 rfl (by decide +kernel)
  have h47 : Checked 180225 1504 726 := appendCheck h46 181697 14 rfl (by decide +kernel)
  have h48 : Checked 180225 1536 737 := appendCheck h47 181729 11 rfl (by decide +kernel)
  have h49 : Checked 180225 1568 749 := appendCheck h48 181761 12 rfl (by decide +kernel)
  have h50 : Checked 180225 1600 764 := appendCheck h49 181793 15 rfl (by decide +kernel)
  have h51 : Checked 180225 1632 778 := appendCheck h50 181825 14 rfl (by decide +kernel)
  have h52 : Checked 180225 1664 791 := appendCheck h51 181857 13 rfl (by decide +kernel)
  have h53 : Checked 180225 1696 807 := appendCheck h52 181889 16 rfl (by decide +kernel)
  have h54 : Checked 180225 1728 823 := appendCheck h53 181921 16 rfl (by decide +kernel)
  have h55 : Checked 180225 1760 843 := appendCheck h54 181953 20 rfl (by decide +kernel)
  have h56 : Checked 180225 1792 859 := appendCheck h55 181985 16 rfl (by decide +kernel)
  have h57 : Checked 180225 1824 872 := appendCheck h56 182017 13 rfl (by decide +kernel)
  have h58 : Checked 180225 1856 885 := appendCheck h57 182049 13 rfl (by decide +kernel)
  have h59 : Checked 180225 1888 898 := appendCheck h58 182081 13 rfl (by decide +kernel)
  have h60 : Checked 180225 1920 911 := appendCheck h59 182113 13 rfl (by decide +kernel)
  have h61 : Checked 180225 1952 925 := appendCheck h60 182145 14 rfl (by decide +kernel)
  have h62 : Checked 180225 1984 939 := appendCheck h61 182177 14 rfl (by decide +kernel)
  have h63 : Checked 180225 2016 954 := appendCheck h62 182209 15 rfl (by decide +kernel)
  have h64 : Checked 180225 2048 971 := appendCheck h63 182241 17 rfl (by decide +kernel)
  exact h64

theorem sharp (i j d : Nat)
    (h : valueAt i < 4096 ∧ valueAt j < 4096 ∧
      valueAt i = valueAt j + d) :
    H i = H j + d := by
  rw [(valueAt_ok i h.1).2, (valueAt_ok j h.2.1).2]
  exact h.2.2

theorem sharp_1 : H 180463 = H 180464 + 274 := by
  exact sharp 180463 180464 274 (by decide +kernel)

theorem sharp_2 : H 180463 = H 180462 + 300 := by
  exact sharp 180463 180462 300 (by decide +kernel)

theorem result (r : Nat → Nat → State) (e : r = run) :
    let f := fun n : Nat => (r 500 n).2.1 + (r 500 n).2.2
    let A := fun n : Nat =>
      f (n + 1) ≤ f n + 300 ∧ f n ≤ f (n + 1) + 274
    (∀ n : Nat, 180225 ≤ n → n ≤ 182272 →
      (r 500 n).1 = 1 ∧ (r 500 (n + 1)).1 = 1 ∧ A n) ∧
    f 180463 = f 180464 + 274 ∧
    f 180463 = f 180462 + 300 ∧
    ((List.range 2048).filter
      (fun i => f (180225 + i) == f (180225 + i + 1))).length = 971 := by
  subst r
  have hv := checked_sound allBlocks (by decide)
  refine ⟨?_, sharp_1, sharp_2, hv.2⟩
  intro n hn hn'
  have hu : n < 182273 := Nat.lt_succ_of_le hn'
  exact hv.1 n hn hu

end CertProof

theorem Conjectures.Collatz.AdjacentWindows0088Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let H := fun n : Nat => (run 500 n).2.1 + (run 500 n).2.2; let A := fun n : Nat => H (n+1) ≤ H n + 300 ∧ H n ≤ H (n+1) + 274; (∀ n : Nat, 180225 ≤ n → n ≤ 182272 → (run 500 n).1 = 1 ∧ (run 500 (n+1)).1 = 1 ∧ A n) ∧ H 180463 = H 180464 + 274 ∧ H 180463 = H 180462 + 300 ∧ ((List.range 2048).filter (fun i => H (180225+i) == H (180225+i+1))).length = 971) := by
  intro step run
  exact CertProof.result run rfl
