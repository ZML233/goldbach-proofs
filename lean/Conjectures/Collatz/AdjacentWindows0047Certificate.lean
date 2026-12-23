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
  (H (n + 1) ≤ H n + 230 ∧ H n ≤ H (n + 1) + 269)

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
  if x < 4096 ∧ y < 4096 ∧ y ≤ x + 230 ∧ x ≤ y + 269 then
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
      valueAt n ≤ valueAt (n + 1) + 269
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

theorem allBlocks : Checked 96257 2048 943 := by
  have h0 : Checked 96257 0 0 := emptyCheck 96257
  have h1 : Checked 96257 32 11 := appendCheck h0 96257 11 rfl (by decide +kernel)
  have h2 : Checked 96257 64 29 := appendCheck h1 96289 18 rfl (by decide +kernel)
  have h3 : Checked 96257 96 48 := appendCheck h2 96321 19 rfl (by decide +kernel)
  have h4 : Checked 96257 128 61 := appendCheck h3 96353 13 rfl (by decide +kernel)
  have h5 : Checked 96257 160 75 := appendCheck h4 96385 14 rfl (by decide +kernel)
  have h6 : Checked 96257 192 89 := appendCheck h5 96417 14 rfl (by decide +kernel)
  have h7 : Checked 96257 224 105 := appendCheck h6 96449 16 rfl (by decide +kernel)
  have h8 : Checked 96257 256 117 := appendCheck h7 96481 12 rfl (by decide +kernel)
  have h9 : Checked 96257 288 128 := appendCheck h8 96513 11 rfl (by decide +kernel)
  have h10 : Checked 96257 320 144 := appendCheck h9 96545 16 rfl (by decide +kernel)
  have h11 : Checked 96257 352 164 := appendCheck h10 96577 20 rfl (by decide +kernel)
  have h12 : Checked 96257 384 178 := appendCheck h11 96609 14 rfl (by decide +kernel)
  have h13 : Checked 96257 416 192 := appendCheck h12 96641 14 rfl (by decide +kernel)
  have h14 : Checked 96257 448 210 := appendCheck h13 96673 18 rfl (by decide +kernel)
  have h15 : Checked 96257 480 227 := appendCheck h14 96705 17 rfl (by decide +kernel)
  have h16 : Checked 96257 512 242 := appendCheck h15 96737 15 rfl (by decide +kernel)
  have h17 : Checked 96257 544 256 := appendCheck h16 96769 14 rfl (by decide +kernel)
  have h18 : Checked 96257 576 274 := appendCheck h17 96801 18 rfl (by decide +kernel)
  have h19 : Checked 96257 608 289 := appendCheck h18 96833 15 rfl (by decide +kernel)
  have h20 : Checked 96257 640 302 := appendCheck h19 96865 13 rfl (by decide +kernel)
  have h21 : Checked 96257 672 318 := appendCheck h20 96897 16 rfl (by decide +kernel)
  have h22 : Checked 96257 704 332 := appendCheck h21 96929 14 rfl (by decide +kernel)
  have h23 : Checked 96257 736 350 := appendCheck h22 96961 18 rfl (by decide +kernel)
  have h24 : Checked 96257 768 365 := appendCheck h23 96993 15 rfl (by decide +kernel)
  have h25 : Checked 96257 800 376 := appendCheck h24 97025 11 rfl (by decide +kernel)
  have h26 : Checked 96257 832 391 := appendCheck h25 97057 15 rfl (by decide +kernel)
  have h27 : Checked 96257 864 410 := appendCheck h26 97089 19 rfl (by decide +kernel)
  have h28 : Checked 96257 896 424 := appendCheck h27 97121 14 rfl (by decide +kernel)
  have h29 : Checked 96257 928 438 := appendCheck h28 97153 14 rfl (by decide +kernel)
  have h30 : Checked 96257 960 452 := appendCheck h29 97185 14 rfl (by decide +kernel)
  have h31 : Checked 96257 992 467 := appendCheck h30 97217 15 rfl (by decide +kernel)
  have h32 : Checked 96257 1024 479 := appendCheck h31 97249 12 rfl (by decide +kernel)
  have h33 : Checked 96257 1056 495 := appendCheck h32 97281 16 rfl (by decide +kernel)
  have h34 : Checked 96257 1088 508 := appendCheck h33 97313 13 rfl (by decide +kernel)
  have h35 : Checked 96257 1120 525 := appendCheck h34 97345 17 rfl (by decide +kernel)
  have h36 : Checked 96257 1152 540 := appendCheck h35 97377 15 rfl (by decide +kernel)
  have h37 : Checked 96257 1184 555 := appendCheck h36 97409 15 rfl (by decide +kernel)
  have h38 : Checked 96257 1216 567 := appendCheck h37 97441 12 rfl (by decide +kernel)
  have h39 : Checked 96257 1248 581 := appendCheck h38 97473 14 rfl (by decide +kernel)
  have h40 : Checked 96257 1280 595 := appendCheck h39 97505 14 rfl (by decide +kernel)
  have h41 : Checked 96257 1312 607 := appendCheck h40 97537 12 rfl (by decide +kernel)
  have h42 : Checked 96257 1344 623 := appendCheck h41 97569 16 rfl (by decide +kernel)
  have h43 : Checked 96257 1376 633 := appendCheck h42 97601 10 rfl (by decide +kernel)
  have h44 : Checked 96257 1408 645 := appendCheck h43 97633 12 rfl (by decide +kernel)
  have h45 : Checked 96257 1440 657 := appendCheck h44 97665 12 rfl (by decide +kernel)
  have h46 : Checked 96257 1472 676 := appendCheck h45 97697 19 rfl (by decide +kernel)
  have h47 : Checked 96257 1504 690 := appendCheck h46 97729 14 rfl (by decide +kernel)
  have h48 : Checked 96257 1536 709 := appendCheck h47 97761 19 rfl (by decide +kernel)
  have h49 : Checked 96257 1568 720 := appendCheck h48 97793 11 rfl (by decide +kernel)
  have h50 : Checked 96257 1600 734 := appendCheck h49 97825 14 rfl (by decide +kernel)
  have h51 : Checked 96257 1632 748 := appendCheck h50 97857 14 rfl (by decide +kernel)
  have h52 : Checked 96257 1664 764 := appendCheck h51 97889 16 rfl (by decide +kernel)
  have h53 : Checked 96257 1696 778 := appendCheck h52 97921 14 rfl (by decide +kernel)
  have h54 : Checked 96257 1728 792 := appendCheck h53 97953 14 rfl (by decide +kernel)
  have h55 : Checked 96257 1760 808 := appendCheck h54 97985 16 rfl (by decide +kernel)
  have h56 : Checked 96257 1792 824 := appendCheck h55 98017 16 rfl (by decide +kernel)
  have h57 : Checked 96257 1824 836 := appendCheck h56 98049 12 rfl (by decide +kernel)
  have h58 : Checked 96257 1856 857 := appendCheck h57 98081 21 rfl (by decide +kernel)
  have h59 : Checked 96257 1888 869 := appendCheck h58 98113 12 rfl (by decide +kernel)
  have h60 : Checked 96257 1920 882 := appendCheck h59 98145 13 rfl (by decide +kernel)
  have h61 : Checked 96257 1952 896 := appendCheck h60 98177 14 rfl (by decide +kernel)
  have h62 : Checked 96257 1984 911 := appendCheck h61 98209 15 rfl (by decide +kernel)
  have h63 : Checked 96257 2016 926 := appendCheck h62 98241 15 rfl (by decide +kernel)
  have h64 : Checked 96257 2048 943 := appendCheck h63 98273 17 rfl (by decide +kernel)
  exact h64

theorem sharp (i j d : Nat)
    (h : valueAt i < 4096 ∧ valueAt j < 4096 ∧
      valueAt i = valueAt j + d) :
    H i = H j + d := by
  rw [(valueAt_ok i h.1).2, (valueAt_ok j h.2.1).2]
  exact h.2.2

theorem sharp_1 : H 96383 = H 96384 + 269 := by
  exact sharp 96383 96384 269 (by decide +kernel)

theorem sharp_2 : H 97417 = H 97416 + 230 := by
  exact sharp 97417 97416 230 (by decide +kernel)

theorem result (r : Nat → Nat → State) (e : r = run) :
    let f := fun n : Nat => (r 500 n).2.1 + (r 500 n).2.2
    let A := fun n : Nat =>
      f (n + 1) ≤ f n + 230 ∧ f n ≤ f (n + 1) + 269
    (∀ n : Nat, 96257 ≤ n → n ≤ 98304 →
      (r 500 n).1 = 1 ∧ (r 500 (n + 1)).1 = 1 ∧ A n) ∧
    f 96383 = f 96384 + 269 ∧
    f 97417 = f 97416 + 230 ∧
    ((List.range 2048).filter
      (fun i => f (96257 + i) == f (96257 + i + 1))).length = 943 := by
  subst r
  have hv := checked_sound allBlocks (by decide)
  refine ⟨?_, sharp_1, sharp_2, hv.2⟩
  intro n hn hn'
  have hu : n < 98305 := Nat.lt_succ_of_le hn'
  exact hv.1 n hn hu

end CertProof

theorem Conjectures.Collatz.AdjacentWindows0047Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let H := fun n : Nat => (run 500 n).2.1 + (run 500 n).2.2; let A := fun n : Nat => H (n+1) ≤ H n + 230 ∧ H n ≤ H (n+1) + 269; (∀ n : Nat, 96257 ≤ n → n ≤ 98304 → (run 500 n).1 = 1 ∧ (run 500 (n+1)).1 = 1 ∧ A n) ∧ H 96383 = H 96384 + 269 ∧ H 97417 = H 97416 + 230 ∧ ((List.range 2048).filter (fun i => H (96257+i) == H (96257+i+1))).length = 943) := by
  intro step run
  exact CertProof.result run rfl
