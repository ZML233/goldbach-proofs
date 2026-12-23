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
  (H (n + 1) ≤ H n + 238 ∧ H n ≤ H (n + 1) + 230)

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
  if x < 4096 ∧ y < 4096 ∧ y ≤ x + 238 ∧ x ≤ y + 230 then
    (if x == y then 1 else 0)
  else 4096

noncomputable def pairAt (n : Nat) : Nat :=
  pairCost (valueAt n) (valueAt (n + 1))

theorem pairAt_ok (n : Nat) (h : pairAt n < 4096) :
    Good n ∧ pairAt n = (if H n == H (n + 1) then 1 else 0) := by
  unfold pairAt pairCost at h ⊢
  by_cases hc :
      valueAt n < 4096 ∧ valueAt (n + 1) < 4096 ∧
      valueAt (n + 1) ≤ valueAt n + 238 ∧
      valueAt n ≤ valueAt (n + 1) + 230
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

theorem allBlocks : Checked 202753 2048 1000 := by
  have h0 : Checked 202753 0 0 := emptyCheck 202753
  have h1 : Checked 202753 32 14 := appendCheck h0 202753 14 rfl (by decide +kernel)
  have h2 : Checked 202753 64 25 := appendCheck h1 202785 11 rfl (by decide +kernel)
  have h3 : Checked 202753 96 40 := appendCheck h2 202817 15 rfl (by decide +kernel)
  have h4 : Checked 202753 128 52 := appendCheck h3 202849 12 rfl (by decide +kernel)
  have h5 : Checked 202753 160 66 := appendCheck h4 202881 14 rfl (by decide +kernel)
  have h6 : Checked 202753 192 86 := appendCheck h5 202913 20 rfl (by decide +kernel)
  have h7 : Checked 202753 224 108 := appendCheck h6 202945 22 rfl (by decide +kernel)
  have h8 : Checked 202753 256 120 := appendCheck h7 202977 12 rfl (by decide +kernel)
  have h9 : Checked 202753 288 131 := appendCheck h8 203009 11 rfl (by decide +kernel)
  have h10 : Checked 202753 320 149 := appendCheck h9 203041 18 rfl (by decide +kernel)
  have h11 : Checked 202753 352 162 := appendCheck h10 203073 13 rfl (by decide +kernel)
  have h12 : Checked 202753 384 177 := appendCheck h11 203105 15 rfl (by decide +kernel)
  have h13 : Checked 202753 416 198 := appendCheck h12 203137 21 rfl (by decide +kernel)
  have h14 : Checked 202753 448 219 := appendCheck h13 203169 21 rfl (by decide +kernel)
  have h15 : Checked 202753 480 234 := appendCheck h14 203201 15 rfl (by decide +kernel)
  have h16 : Checked 202753 512 246 := appendCheck h15 203233 12 rfl (by decide +kernel)
  have h17 : Checked 202753 544 261 := appendCheck h16 203265 15 rfl (by decide +kernel)
  have h18 : Checked 202753 576 276 := appendCheck h17 203297 15 rfl (by decide +kernel)
  have h19 : Checked 202753 608 295 := appendCheck h18 203329 19 rfl (by decide +kernel)
  have h20 : Checked 202753 640 311 := appendCheck h19 203361 16 rfl (by decide +kernel)
  have h21 : Checked 202753 672 328 := appendCheck h20 203393 17 rfl (by decide +kernel)
  have h22 : Checked 202753 704 352 := appendCheck h21 203425 24 rfl (by decide +kernel)
  have h23 : Checked 202753 736 365 := appendCheck h22 203457 13 rfl (by decide +kernel)
  have h24 : Checked 202753 768 377 := appendCheck h23 203489 12 rfl (by decide +kernel)
  have h25 : Checked 202753 800 396 := appendCheck h24 203521 19 rfl (by decide +kernel)
  have h26 : Checked 202753 832 415 := appendCheck h25 203553 19 rfl (by decide +kernel)
  have h27 : Checked 202753 864 430 := appendCheck h26 203585 15 rfl (by decide +kernel)
  have h28 : Checked 202753 896 447 := appendCheck h27 203617 17 rfl (by decide +kernel)
  have h29 : Checked 202753 928 462 := appendCheck h28 203649 15 rfl (by decide +kernel)
  have h30 : Checked 202753 960 478 := appendCheck h29 203681 16 rfl (by decide +kernel)
  have h31 : Checked 202753 992 496 := appendCheck h30 203713 18 rfl (by decide +kernel)
  have h32 : Checked 202753 1024 506 := appendCheck h31 203745 10 rfl (by decide +kernel)
  have h33 : Checked 202753 1056 524 := appendCheck h32 203777 18 rfl (by decide +kernel)
  have h34 : Checked 202753 1088 540 := appendCheck h33 203809 16 rfl (by decide +kernel)
  have h35 : Checked 202753 1120 562 := appendCheck h34 203841 22 rfl (by decide +kernel)
  have h36 : Checked 202753 1152 577 := appendCheck h35 203873 15 rfl (by decide +kernel)
  have h37 : Checked 202753 1184 597 := appendCheck h36 203905 20 rfl (by decide +kernel)
  have h38 : Checked 202753 1216 613 := appendCheck h37 203937 16 rfl (by decide +kernel)
  have h39 : Checked 202753 1248 632 := appendCheck h38 203969 19 rfl (by decide +kernel)
  have h40 : Checked 202753 1280 651 := appendCheck h39 204001 19 rfl (by decide +kernel)
  have h41 : Checked 202753 1312 663 := appendCheck h40 204033 12 rfl (by decide +kernel)
  have h42 : Checked 202753 1344 677 := appendCheck h41 204065 14 rfl (by decide +kernel)
  have h43 : Checked 202753 1376 691 := appendCheck h42 204097 14 rfl (by decide +kernel)
  have h44 : Checked 202753 1408 706 := appendCheck h43 204129 15 rfl (by decide +kernel)
  have h45 : Checked 202753 1440 722 := appendCheck h44 204161 16 rfl (by decide +kernel)
  have h46 : Checked 202753 1472 739 := appendCheck h45 204193 17 rfl (by decide +kernel)
  have h47 : Checked 202753 1504 752 := appendCheck h46 204225 13 rfl (by decide +kernel)
  have h48 : Checked 202753 1536 764 := appendCheck h47 204257 12 rfl (by decide +kernel)
  have h49 : Checked 202753 1568 786 := appendCheck h48 204289 22 rfl (by decide +kernel)
  have h50 : Checked 202753 1600 801 := appendCheck h49 204321 15 rfl (by decide +kernel)
  have h51 : Checked 202753 1632 819 := appendCheck h50 204353 18 rfl (by decide +kernel)
  have h52 : Checked 202753 1664 836 := appendCheck h51 204385 17 rfl (by decide +kernel)
  have h53 : Checked 202753 1696 848 := appendCheck h52 204417 12 rfl (by decide +kernel)
  have h54 : Checked 202753 1728 862 := appendCheck h53 204449 14 rfl (by decide +kernel)
  have h55 : Checked 202753 1760 875 := appendCheck h54 204481 13 rfl (by decide +kernel)
  have h56 : Checked 202753 1792 886 := appendCheck h55 204513 11 rfl (by decide +kernel)
  have h57 : Checked 202753 1824 898 := appendCheck h56 204545 12 rfl (by decide +kernel)
  have h58 : Checked 202753 1856 916 := appendCheck h57 204577 18 rfl (by decide +kernel)
  have h59 : Checked 202753 1888 929 := appendCheck h58 204609 13 rfl (by decide +kernel)
  have h60 : Checked 202753 1920 944 := appendCheck h59 204641 15 rfl (by decide +kernel)
  have h61 : Checked 202753 1952 955 := appendCheck h60 204673 11 rfl (by decide +kernel)
  have h62 : Checked 202753 1984 972 := appendCheck h61 204705 17 rfl (by decide +kernel)
  have h63 : Checked 202753 2016 986 := appendCheck h62 204737 14 rfl (by decide +kernel)
  have h64 : Checked 202753 2048 1000 := appendCheck h63 204769 14 rfl (by decide +kernel)
  exact h64

theorem sharp (i j d : Nat)
    (h : valueAt i < 4096 ∧ valueAt j < 4096 ∧
      valueAt i = valueAt j + d) :
    H i = H j + d := by
  rw [(valueAt_ok i h.1).2, (valueAt_ok j h.2.1).2]
  exact h.2.2

theorem sharp_1 : H 203423 = H 203424 + 230 := by
  exact sharp 203423 203424 230 (by decide +kernel)

theorem sharp_2 : H 203260 = H 203259 + 238 := by
  exact sharp 203260 203259 238 (by decide +kernel)

theorem result (r : Nat → Nat → State) (e : r = run) :
    let f := fun n : Nat => (r 500 n).2.1 + (r 500 n).2.2
    let A := fun n : Nat =>
      f (n + 1) ≤ f n + 238 ∧ f n ≤ f (n + 1) + 230
    (∀ n : Nat, 202753 ≤ n → n ≤ 204800 →
      (r 500 n).1 = 1 ∧ (r 500 (n + 1)).1 = 1 ∧ A n) ∧
    f 203423 = f 203424 + 230 ∧
    f 203260 = f 203259 + 238 ∧
    ((List.range 2048).filter
      (fun i => f (202753 + i) == f (202753 + i + 1))).length = 1000 := by
  subst r
  have hv := checked_sound allBlocks (by decide)
  refine ⟨?_, sharp_1, sharp_2, hv.2⟩
  intro n hn hn'
  have hu : n < 204801 := Nat.lt_succ_of_le hn'
  exact hv.1 n hn hu

end CertProof

theorem Conjectures.Collatz.AdjacentWindows0099Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let H := fun n : Nat => (run 500 n).2.1 + (run 500 n).2.2; let A := fun n : Nat => H (n+1) ≤ H n + 238 ∧ H n ≤ H (n+1) + 230; (∀ n : Nat, 202753 ≤ n → n ≤ 204800 → (run 500 n).1 = 1 ∧ (run 500 (n+1)).1 = 1 ∧ A n) ∧ H 203423 = H 203424 + 230 ∧ H 203260 = H 203259 + 238 ∧ ((List.range 2048).filter (fun i => H (202753+i) == H (202753+i+1))).length = 1000) := by
  intro step run
  exact CertProof.result run rfl
