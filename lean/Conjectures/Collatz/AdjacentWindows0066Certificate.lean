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
  (H (n + 1) ≤ H n + 225 ∧ H n ≤ H (n + 1) + 243)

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
  if x < 4096 ∧ y < 4096 ∧ y ≤ x + 225 ∧ x ≤ y + 243 then
    (if x == y then 1 else 0)
  else 4096

noncomputable def pairAt (n : Nat) : Nat :=
  pairCost (valueAt n) (valueAt (n + 1))

theorem pairAt_ok (n : Nat) (h : pairAt n < 4096) :
    Good n ∧ pairAt n = (if H n == H (n + 1) then 1 else 0) := by
  unfold pairAt pairCost at h ⊢
  by_cases hc :
      valueAt n < 4096 ∧ valueAt (n + 1) < 4096 ∧
      valueAt (n + 1) ≤ valueAt n + 225 ∧
      valueAt n ≤ valueAt (n + 1) + 243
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

theorem allBlocks : Checked 135169 2048 979 := by
  have h0 : Checked 135169 0 0 := emptyCheck 135169
  have h1 : Checked 135169 32 13 := appendCheck h0 135169 13 rfl (by decide +kernel)
  have h2 : Checked 135169 64 28 := appendCheck h1 135201 15 rfl (by decide +kernel)
  have h3 : Checked 135169 96 44 := appendCheck h2 135233 16 rfl (by decide +kernel)
  have h4 : Checked 135169 128 62 := appendCheck h3 135265 18 rfl (by decide +kernel)
  have h5 : Checked 135169 160 78 := appendCheck h4 135297 16 rfl (by decide +kernel)
  have h6 : Checked 135169 192 91 := appendCheck h5 135329 13 rfl (by decide +kernel)
  have h7 : Checked 135169 224 107 := appendCheck h6 135361 16 rfl (by decide +kernel)
  have h8 : Checked 135169 256 119 := appendCheck h7 135393 12 rfl (by decide +kernel)
  have h9 : Checked 135169 288 136 := appendCheck h8 135425 17 rfl (by decide +kernel)
  have h10 : Checked 135169 320 156 := appendCheck h9 135457 20 rfl (by decide +kernel)
  have h11 : Checked 135169 352 171 := appendCheck h10 135489 15 rfl (by decide +kernel)
  have h12 : Checked 135169 384 185 := appendCheck h11 135521 14 rfl (by decide +kernel)
  have h13 : Checked 135169 416 203 := appendCheck h12 135553 18 rfl (by decide +kernel)
  have h14 : Checked 135169 448 220 := appendCheck h13 135585 17 rfl (by decide +kernel)
  have h15 : Checked 135169 480 239 := appendCheck h14 135617 19 rfl (by decide +kernel)
  have h16 : Checked 135169 512 250 := appendCheck h15 135649 11 rfl (by decide +kernel)
  have h17 : Checked 135169 544 264 := appendCheck h16 135681 14 rfl (by decide +kernel)
  have h18 : Checked 135169 576 280 := appendCheck h17 135713 16 rfl (by decide +kernel)
  have h19 : Checked 135169 608 298 := appendCheck h18 135745 18 rfl (by decide +kernel)
  have h20 : Checked 135169 640 312 := appendCheck h19 135777 14 rfl (by decide +kernel)
  have h21 : Checked 135169 672 327 := appendCheck h20 135809 15 rfl (by decide +kernel)
  have h22 : Checked 135169 704 345 := appendCheck h21 135841 18 rfl (by decide +kernel)
  have h23 : Checked 135169 736 362 := appendCheck h22 135873 17 rfl (by decide +kernel)
  have h24 : Checked 135169 768 376 := appendCheck h23 135905 14 rfl (by decide +kernel)
  have h25 : Checked 135169 800 393 := appendCheck h24 135937 17 rfl (by decide +kernel)
  have h26 : Checked 135169 832 410 := appendCheck h25 135969 17 rfl (by decide +kernel)
  have h27 : Checked 135169 864 424 := appendCheck h26 136001 14 rfl (by decide +kernel)
  have h28 : Checked 135169 896 440 := appendCheck h27 136033 16 rfl (by decide +kernel)
  have h29 : Checked 135169 928 452 := appendCheck h28 136065 12 rfl (by decide +kernel)
  have h30 : Checked 135169 960 469 := appendCheck h29 136097 17 rfl (by decide +kernel)
  have h31 : Checked 135169 992 483 := appendCheck h30 136129 14 rfl (by decide +kernel)
  have h32 : Checked 135169 1024 496 := appendCheck h31 136161 13 rfl (by decide +kernel)
  have h33 : Checked 135169 1056 515 := appendCheck h32 136193 19 rfl (by decide +kernel)
  have h34 : Checked 135169 1088 529 := appendCheck h33 136225 14 rfl (by decide +kernel)
  have h35 : Checked 135169 1120 544 := appendCheck h34 136257 15 rfl (by decide +kernel)
  have h36 : Checked 135169 1152 557 := appendCheck h35 136289 13 rfl (by decide +kernel)
  have h37 : Checked 135169 1184 571 := appendCheck h36 136321 14 rfl (by decide +kernel)
  have h38 : Checked 135169 1216 586 := appendCheck h37 136353 15 rfl (by decide +kernel)
  have h39 : Checked 135169 1248 604 := appendCheck h38 136385 18 rfl (by decide +kernel)
  have h40 : Checked 135169 1280 618 := appendCheck h39 136417 14 rfl (by decide +kernel)
  have h41 : Checked 135169 1312 631 := appendCheck h40 136449 13 rfl (by decide +kernel)
  have h42 : Checked 135169 1344 653 := appendCheck h41 136481 22 rfl (by decide +kernel)
  have h43 : Checked 135169 1376 666 := appendCheck h42 136513 13 rfl (by decide +kernel)
  have h44 : Checked 135169 1408 681 := appendCheck h43 136545 15 rfl (by decide +kernel)
  have h45 : Checked 135169 1440 693 := appendCheck h44 136577 12 rfl (by decide +kernel)
  have h46 : Checked 135169 1472 705 := appendCheck h45 136609 12 rfl (by decide +kernel)
  have h47 : Checked 135169 1504 718 := appendCheck h46 136641 13 rfl (by decide +kernel)
  have h48 : Checked 135169 1536 734 := appendCheck h47 136673 16 rfl (by decide +kernel)
  have h49 : Checked 135169 1568 745 := appendCheck h48 136705 11 rfl (by decide +kernel)
  have h50 : Checked 135169 1600 760 := appendCheck h49 136737 15 rfl (by decide +kernel)
  have h51 : Checked 135169 1632 774 := appendCheck h50 136769 14 rfl (by decide +kernel)
  have h52 : Checked 135169 1664 790 := appendCheck h51 136801 16 rfl (by decide +kernel)
  have h53 : Checked 135169 1696 805 := appendCheck h52 136833 15 rfl (by decide +kernel)
  have h54 : Checked 135169 1728 823 := appendCheck h53 136865 18 rfl (by decide +kernel)
  have h55 : Checked 135169 1760 841 := appendCheck h54 136897 18 rfl (by decide +kernel)
  have h56 : Checked 135169 1792 854 := appendCheck h55 136929 13 rfl (by decide +kernel)
  have h57 : Checked 135169 1824 864 := appendCheck h56 136961 10 rfl (by decide +kernel)
  have h58 : Checked 135169 1856 876 := appendCheck h57 136993 12 rfl (by decide +kernel)
  have h59 : Checked 135169 1888 890 := appendCheck h58 137025 14 rfl (by decide +kernel)
  have h60 : Checked 135169 1920 902 := appendCheck h59 137057 12 rfl (by decide +kernel)
  have h61 : Checked 135169 1952 919 := appendCheck h60 137089 17 rfl (by decide +kernel)
  have h62 : Checked 135169 1984 939 := appendCheck h61 137121 20 rfl (by decide +kernel)
  have h63 : Checked 135169 2016 966 := appendCheck h62 137153 27 rfl (by decide +kernel)
  have h64 : Checked 135169 2048 979 := appendCheck h63 137185 13 rfl (by decide +kernel)
  exact h64

theorem sharp (i j d : Nat)
    (h : valueAt i < 4096 ∧ valueAt j < 4096 ∧
      valueAt i = valueAt j + d) :
    H i = H j + d := by
  rw [(valueAt_ok i h.1).2, (valueAt_ok j h.2.1).2]
  exact h.2.2

theorem sharp_1 : H 135507 = H 135508 + 243 := by
  exact sharp 135507 135508 243 (by decide +kernel)

theorem sharp_2 : H 135382 = H 135381 + 225 := by
  exact sharp 135382 135381 225 (by decide +kernel)

theorem result (r : Nat → Nat → State) (e : r = run) :
    let f := fun n : Nat => (r 500 n).2.1 + (r 500 n).2.2
    let A := fun n : Nat =>
      f (n + 1) ≤ f n + 225 ∧ f n ≤ f (n + 1) + 243
    (∀ n : Nat, 135169 ≤ n → n ≤ 137216 →
      (r 500 n).1 = 1 ∧ (r 500 (n + 1)).1 = 1 ∧ A n) ∧
    f 135507 = f 135508 + 243 ∧
    f 135382 = f 135381 + 225 ∧
    ((List.range 2048).filter
      (fun i => f (135169 + i) == f (135169 + i + 1))).length = 979 := by
  subst r
  have hv := checked_sound allBlocks (by decide)
  refine ⟨?_, sharp_1, sharp_2, hv.2⟩
  intro n hn hn'
  have hu : n < 137217 := Nat.lt_succ_of_le hn'
  exact hv.1 n hn hu

end CertProof

theorem Conjectures.Collatz.AdjacentWindows0066Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let H := fun n : Nat => (run 500 n).2.1 + (run 500 n).2.2; let A := fun n : Nat => H (n+1) ≤ H n + 225 ∧ H n ≤ H (n+1) + 243; (∀ n : Nat, 135169 ≤ n → n ≤ 137216 → (run 500 n).1 = 1 ∧ (run 500 (n+1)).1 = 1 ∧ A n) ∧ H 135507 = H 135508 + 243 ∧ H 135382 = H 135381 + 225 ∧ ((List.range 2048).filter (fun i => H (135169+i) == H (135169+i+1))).length = 979) := by
  intro step run
  exact CertProof.result run rfl
