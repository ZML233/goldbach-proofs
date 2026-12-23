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
  (H (n + 1) ≤ H n + 230 ∧ H n ≤ H (n + 1) + 300)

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
  if x < 4096 ∧ y < 4096 ∧ y ≤ x + 230 ∧ x ≤ y + 300 then
    (if x == y then 1 else 0)
  else 4096

noncomputable def pairAt (n : Nat) : Nat :=
  pairCost (valueAt n) (valueAt (n + 1))

theorem pairAt_ok (n : Nat) (h : pairAt n < 4096) :
    Good n ∧ pairAt n = (if H n == H (n + 1) then 1 else 0) := by
  unfold pairAt pairCost at h ⊢
  by_cases hc :
      valueAt n < 4096 ∧ valueAt (n + 1) < 4096 ∧
      valueAt (n + 1) ≤ valueAt n + 230 ∧
      valueAt n ≤ valueAt (n + 1) + 300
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

theorem allBlocks : Checked 122881 2048 971 := by
  have h0 : Checked 122881 0 0 := emptyCheck 122881
  have h1 : Checked 122881 32 21 := appendCheck h0 122881 21 rfl (by decide +kernel)
  have h2 : Checked 122881 64 32 := appendCheck h1 122913 11 rfl (by decide +kernel)
  have h3 : Checked 122881 96 43 := appendCheck h2 122945 11 rfl (by decide +kernel)
  have h4 : Checked 122881 128 56 := appendCheck h3 122977 13 rfl (by decide +kernel)
  have h5 : Checked 122881 160 71 := appendCheck h4 123009 15 rfl (by decide +kernel)
  have h6 : Checked 122881 192 84 := appendCheck h5 123041 13 rfl (by decide +kernel)
  have h7 : Checked 122881 224 97 := appendCheck h6 123073 13 rfl (by decide +kernel)
  have h8 : Checked 122881 256 112 := appendCheck h7 123105 15 rfl (by decide +kernel)
  have h9 : Checked 122881 288 125 := appendCheck h8 123137 13 rfl (by decide +kernel)
  have h10 : Checked 122881 320 139 := appendCheck h9 123169 14 rfl (by decide +kernel)
  have h11 : Checked 122881 352 149 := appendCheck h10 123201 10 rfl (by decide +kernel)
  have h12 : Checked 122881 384 164 := appendCheck h11 123233 15 rfl (by decide +kernel)
  have h13 : Checked 122881 416 180 := appendCheck h12 123265 16 rfl (by decide +kernel)
  have h14 : Checked 122881 448 201 := appendCheck h13 123297 21 rfl (by decide +kernel)
  have h15 : Checked 122881 480 216 := appendCheck h14 123329 15 rfl (by decide +kernel)
  have h16 : Checked 122881 512 228 := appendCheck h15 123361 12 rfl (by decide +kernel)
  have h17 : Checked 122881 544 241 := appendCheck h16 123393 13 rfl (by decide +kernel)
  have h18 : Checked 122881 576 253 := appendCheck h17 123425 12 rfl (by decide +kernel)
  have h19 : Checked 122881 608 269 := appendCheck h18 123457 16 rfl (by decide +kernel)
  have h20 : Checked 122881 640 283 := appendCheck h19 123489 14 rfl (by decide +kernel)
  have h21 : Checked 122881 672 300 := appendCheck h20 123521 17 rfl (by decide +kernel)
  have h22 : Checked 122881 704 314 := appendCheck h21 123553 14 rfl (by decide +kernel)
  have h23 : Checked 122881 736 329 := appendCheck h22 123585 15 rfl (by decide +kernel)
  have h24 : Checked 122881 768 347 := appendCheck h23 123617 18 rfl (by decide +kernel)
  have h25 : Checked 122881 800 361 := appendCheck h24 123649 14 rfl (by decide +kernel)
  have h26 : Checked 122881 832 374 := appendCheck h25 123681 13 rfl (by decide +kernel)
  have h27 : Checked 122881 864 388 := appendCheck h26 123713 14 rfl (by decide +kernel)
  have h28 : Checked 122881 896 404 := appendCheck h27 123745 16 rfl (by decide +kernel)
  have h29 : Checked 122881 928 426 := appendCheck h28 123777 22 rfl (by decide +kernel)
  have h30 : Checked 122881 960 442 := appendCheck h29 123809 16 rfl (by decide +kernel)
  have h31 : Checked 122881 992 460 := appendCheck h30 123841 18 rfl (by decide +kernel)
  have h32 : Checked 122881 1024 474 := appendCheck h31 123873 14 rfl (by decide +kernel)
  have h33 : Checked 122881 1056 488 := appendCheck h32 123905 14 rfl (by decide +kernel)
  have h34 : Checked 122881 1088 501 := appendCheck h33 123937 13 rfl (by decide +kernel)
  have h35 : Checked 122881 1120 513 := appendCheck h34 123969 12 rfl (by decide +kernel)
  have h36 : Checked 122881 1152 528 := appendCheck h35 124001 15 rfl (by decide +kernel)
  have h37 : Checked 122881 1184 543 := appendCheck h36 124033 15 rfl (by decide +kernel)
  have h38 : Checked 122881 1216 557 := appendCheck h37 124065 14 rfl (by decide +kernel)
  have h39 : Checked 122881 1248 576 := appendCheck h38 124097 19 rfl (by decide +kernel)
  have h40 : Checked 122881 1280 592 := appendCheck h39 124129 16 rfl (by decide +kernel)
  have h41 : Checked 122881 1312 606 := appendCheck h40 124161 14 rfl (by decide +kernel)
  have h42 : Checked 122881 1344 618 := appendCheck h41 124193 12 rfl (by decide +kernel)
  have h43 : Checked 122881 1376 631 := appendCheck h42 124225 13 rfl (by decide +kernel)
  have h44 : Checked 122881 1408 650 := appendCheck h43 124257 19 rfl (by decide +kernel)
  have h45 : Checked 122881 1440 662 := appendCheck h44 124289 12 rfl (by decide +kernel)
  have h46 : Checked 122881 1472 678 := appendCheck h45 124321 16 rfl (by decide +kernel)
  have h47 : Checked 122881 1504 694 := appendCheck h46 124353 16 rfl (by decide +kernel)
  have h48 : Checked 122881 1536 709 := appendCheck h47 124385 15 rfl (by decide +kernel)
  have h49 : Checked 122881 1568 728 := appendCheck h48 124417 19 rfl (by decide +kernel)
  have h50 : Checked 122881 1600 747 := appendCheck h49 124449 19 rfl (by decide +kernel)
  have h51 : Checked 122881 1632 768 := appendCheck h50 124481 21 rfl (by decide +kernel)
  have h52 : Checked 122881 1664 786 := appendCheck h51 124513 18 rfl (by decide +kernel)
  have h53 : Checked 122881 1696 801 := appendCheck h52 124545 15 rfl (by decide +kernel)
  have h54 : Checked 122881 1728 813 := appendCheck h53 124577 12 rfl (by decide +kernel)
  have h55 : Checked 122881 1760 827 := appendCheck h54 124609 14 rfl (by decide +kernel)
  have h56 : Checked 122881 1792 842 := appendCheck h55 124641 15 rfl (by decide +kernel)
  have h57 : Checked 122881 1824 854 := appendCheck h56 124673 12 rfl (by decide +kernel)
  have h58 : Checked 122881 1856 869 := appendCheck h57 124705 15 rfl (by decide +kernel)
  have h59 : Checked 122881 1888 883 := appendCheck h58 124737 14 rfl (by decide +kernel)
  have h60 : Checked 122881 1920 897 := appendCheck h59 124769 14 rfl (by decide +kernel)
  have h61 : Checked 122881 1952 920 := appendCheck h60 124801 23 rfl (by decide +kernel)
  have h62 : Checked 122881 1984 936 := appendCheck h61 124833 16 rfl (by decide +kernel)
  have h63 : Checked 122881 2016 953 := appendCheck h62 124865 17 rfl (by decide +kernel)
  have h64 : Checked 122881 2048 971 := appendCheck h63 124897 18 rfl (by decide +kernel)
  exact h64

theorem sharp (i j d : Nat)
    (h : valueAt i < 4096 ∧ valueAt j < 4096 ∧
      valueAt i = valueAt j + d) :
    H i = H j + d := by
  rw [(valueAt_ok i h.1).2, (valueAt_ok j h.2.1).2]
  exact h.2.2

theorem sharp_1 : H 123391 = H 123392 + 300 := by
  exact sharp 123391 123392 300 (by decide +kernel)

theorem sharp_2 : H 123307 = H 123306 + 230 := by
  exact sharp 123307 123306 230 (by decide +kernel)

theorem result (r : Nat → Nat → State) (e : r = run) :
    let f := fun n : Nat => (r 500 n).2.1 + (r 500 n).2.2
    let A := fun n : Nat =>
      f (n + 1) ≤ f n + 230 ∧ f n ≤ f (n + 1) + 300
    (∀ n : Nat, 122881 ≤ n → n ≤ 124928 →
      (r 500 n).1 = 1 ∧ (r 500 (n + 1)).1 = 1 ∧ A n) ∧
    f 123391 = f 123392 + 300 ∧
    f 123307 = f 123306 + 230 ∧
    ((List.range 2048).filter
      (fun i => f (122881 + i) == f (122881 + i + 1))).length = 971 := by
  subst r
  have hv := checked_sound allBlocks (by decide)
  refine ⟨?_, sharp_1, sharp_2, hv.2⟩
  intro n hn hn'
  have hu : n < 124929 := Nat.lt_succ_of_le hn'
  exact hv.1 n hn hu

end CertProof

theorem Conjectures.Collatz.AdjacentWindows0060Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let H := fun n : Nat => (run 500 n).2.1 + (run 500 n).2.2; let A := fun n : Nat => H (n+1) ≤ H n + 230 ∧ H n ≤ H (n+1) + 300; (∀ n : Nat, 122881 ≤ n → n ≤ 124928 → (run 500 n).1 = 1 ∧ (run 500 (n+1)).1 = 1 ∧ A n) ∧ H 123391 = H 123392 + 300 ∧ H 123307 = H 123306 + 230 ∧ ((List.range 2048).filter (fun i => H (122881+i) == H (122881+i+1))).length = 971) := by
  intro step run
  exact CertProof.result run rfl
