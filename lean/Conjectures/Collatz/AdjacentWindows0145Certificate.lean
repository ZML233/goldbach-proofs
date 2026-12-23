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
  (H (n + 1) ≤ H n + 230 ∧ H n ≤ H (n + 1) + 238)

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
  if s.1 = 1 then s.2.1 + s.2.2 else 1024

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
    (fun n c => if n = 1 then c else 1024)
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

theorem score_ok (s : State) (h : score s < 1024) :
    s.1 = 1 ∧ s.2.1 + s.2.2 = score s := by
  unfold score at h ⊢
  by_cases e : s.1 = 1
  · rw [if_pos e]
    exact ⟨e, rfl⟩
  · rw [if_neg e] at h
    exact (Nat.lt_irrefl 1024 h).elim

theorem valueAt_ok (n : Nat) (h : valueAt n < 1024) :
    (run 500 n).1 = 1 ∧ H n = valueAt n := by
  have e : score (run 500 n) = valueAt n :=
    fast_correct 500 n 0 0
  rw [← e] at h ⊢
  exact score_ok (run 500 n) h

def pairCost (x y : Nat) : Nat :=
  if x < 1024 ∧ y < 1024 ∧ y ≤ x + 230 ∧ x ≤ y + 238 then
    (if x == y then 1 else 0)
  else 1024

noncomputable def pairAt (n : Nat) : Nat :=
  pairCost (valueAt n) (valueAt (n + 1))

theorem pairAt_ok (n : Nat) (h : pairAt n < 1024) :
    Good n ∧ pairAt n = (if H n == H (n + 1) then 1 else 0) := by
  unfold pairAt pairCost at h ⊢
  by_cases hc :
      valueAt n < 1024 ∧ valueAt (n + 1) < 1024 ∧
      valueAt (n + 1) ≤ valueAt n + 230 ∧
      valueAt n ≤ valueAt (n + 1) + 238
  · obtain ⟨e₀, f₀⟩ := valueAt_ok n hc.1
    obtain ⟨e₁, f₁⟩ := valueAt_ok (n + 1) hc.2.1
    rw [if_pos hc]
    unfold Good
    rw [f₀, f₁]
    exact ⟨⟨e₀, e₁, hc.2.2⟩, rfl⟩
  · rw [if_neg hc] at h
    exact (Nat.lt_irrefl 1024 h).elim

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

theorem sum_bounds {x y : Nat} (h : x + y < 1024) :
    x < 1024 ∧ y < 1024 := by
  omega

theorem total_sound (a k : Nat) (h : total a k < 1024) :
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
    (hc : c < 1024) :
    (∀ n : Nat, a ≤ n → n < a + k → Good n) ∧
    ((List.range k).filter
      (fun i => H (a + i) == H (a + i + 1))).length = c := by
  have ht : total a k < 1024 := by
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

theorem allBlocks : Checked 296961 2048 995 := by
  have h0 : Checked 296961 0 0 := emptyCheck 296961
  have h1 : Checked 296961 32 16 := appendCheck h0 296961 16 rfl (by decide +kernel)
  have h2 : Checked 296961 64 30 := appendCheck h1 296993 14 rfl (by decide +kernel)
  have h3 : Checked 296961 96 44 := appendCheck h2 297025 14 rfl (by decide +kernel)
  have h4 : Checked 296961 128 57 := appendCheck h3 297057 13 rfl (by decide +kernel)
  have h5 : Checked 296961 160 73 := appendCheck h4 297089 16 rfl (by decide +kernel)
  have h6 : Checked 296961 192 88 := appendCheck h5 297121 15 rfl (by decide +kernel)
  have h7 : Checked 296961 224 105 := appendCheck h6 297153 17 rfl (by decide +kernel)
  have h8 : Checked 296961 256 116 := appendCheck h7 297185 11 rfl (by decide +kernel)
  have h9 : Checked 296961 288 128 := appendCheck h8 297217 12 rfl (by decide +kernel)
  have h10 : Checked 296961 320 147 := appendCheck h9 297249 19 rfl (by decide +kernel)
  have h11 : Checked 296961 352 161 := appendCheck h10 297281 14 rfl (by decide +kernel)
  have h12 : Checked 296961 384 173 := appendCheck h11 297313 12 rfl (by decide +kernel)
  have h13 : Checked 296961 416 194 := appendCheck h12 297345 21 rfl (by decide +kernel)
  have h14 : Checked 296961 448 211 := appendCheck h13 297377 17 rfl (by decide +kernel)
  have h15 : Checked 296961 480 225 := appendCheck h14 297409 14 rfl (by decide +kernel)
  have h16 : Checked 296961 512 239 := appendCheck h15 297441 14 rfl (by decide +kernel)
  have h17 : Checked 296961 544 252 := appendCheck h16 297473 13 rfl (by decide +kernel)
  have h18 : Checked 296961 576 271 := appendCheck h17 297505 19 rfl (by decide +kernel)
  have h19 : Checked 296961 608 287 := appendCheck h18 297537 16 rfl (by decide +kernel)
  have h20 : Checked 296961 640 302 := appendCheck h19 297569 15 rfl (by decide +kernel)
  have h21 : Checked 296961 672 317 := appendCheck h20 297601 15 rfl (by decide +kernel)
  have h22 : Checked 296961 704 328 := appendCheck h21 297633 11 rfl (by decide +kernel)
  have h23 : Checked 296961 736 342 := appendCheck h22 297665 14 rfl (by decide +kernel)
  have h24 : Checked 296961 768 358 := appendCheck h23 297697 16 rfl (by decide +kernel)
  have h25 : Checked 296961 800 370 := appendCheck h24 297729 12 rfl (by decide +kernel)
  have h26 : Checked 296961 832 387 := appendCheck h25 297761 17 rfl (by decide +kernel)
  have h27 : Checked 296961 864 404 := appendCheck h26 297793 17 rfl (by decide +kernel)
  have h28 : Checked 296961 896 420 := appendCheck h27 297825 16 rfl (by decide +kernel)
  have h29 : Checked 296961 928 435 := appendCheck h28 297857 15 rfl (by decide +kernel)
  have h30 : Checked 296961 960 454 := appendCheck h29 297889 19 rfl (by decide +kernel)
  have h31 : Checked 296961 992 468 := appendCheck h30 297921 14 rfl (by decide +kernel)
  have h32 : Checked 296961 1024 483 := appendCheck h31 297953 15 rfl (by decide +kernel)
  have h33 : Checked 296961 1056 498 := appendCheck h32 297985 15 rfl (by decide +kernel)
  have h34 : Checked 296961 1088 513 := appendCheck h33 298017 15 rfl (by decide +kernel)
  have h35 : Checked 296961 1120 527 := appendCheck h34 298049 14 rfl (by decide +kernel)
  have h36 : Checked 296961 1152 547 := appendCheck h35 298081 20 rfl (by decide +kernel)
  have h37 : Checked 296961 1184 562 := appendCheck h36 298113 15 rfl (by decide +kernel)
  have h38 : Checked 296961 1216 587 := appendCheck h37 298145 25 rfl (by decide +kernel)
  have h39 : Checked 296961 1248 607 := appendCheck h38 298177 20 rfl (by decide +kernel)
  have h40 : Checked 296961 1280 623 := appendCheck h39 298209 16 rfl (by decide +kernel)
  have h41 : Checked 296961 1312 634 := appendCheck h40 298241 11 rfl (by decide +kernel)
  have h42 : Checked 296961 1344 647 := appendCheck h41 298273 13 rfl (by decide +kernel)
  have h43 : Checked 296961 1376 663 := appendCheck h42 298305 16 rfl (by decide +kernel)
  have h44 : Checked 296961 1408 676 := appendCheck h43 298337 13 rfl (by decide +kernel)
  have h45 : Checked 296961 1440 691 := appendCheck h44 298369 15 rfl (by decide +kernel)
  have h46 : Checked 296961 1472 713 := appendCheck h45 298401 22 rfl (by decide +kernel)
  have h47 : Checked 296961 1504 728 := appendCheck h46 298433 15 rfl (by decide +kernel)
  have h48 : Checked 296961 1536 742 := appendCheck h47 298465 14 rfl (by decide +kernel)
  have h49 : Checked 296961 1568 760 := appendCheck h48 298497 18 rfl (by decide +kernel)
  have h50 : Checked 296961 1600 777 := appendCheck h49 298529 17 rfl (by decide +kernel)
  have h51 : Checked 296961 1632 792 := appendCheck h50 298561 15 rfl (by decide +kernel)
  have h52 : Checked 296961 1664 810 := appendCheck h51 298593 18 rfl (by decide +kernel)
  have h53 : Checked 296961 1696 825 := appendCheck h52 298625 15 rfl (by decide +kernel)
  have h54 : Checked 296961 1728 841 := appendCheck h53 298657 16 rfl (by decide +kernel)
  have h55 : Checked 296961 1760 854 := appendCheck h54 298689 13 rfl (by decide +kernel)
  have h56 : Checked 296961 1792 867 := appendCheck h55 298721 13 rfl (by decide +kernel)
  have h57 : Checked 296961 1824 881 := appendCheck h56 298753 14 rfl (by decide +kernel)
  have h58 : Checked 296961 1856 900 := appendCheck h57 298785 19 rfl (by decide +kernel)
  have h59 : Checked 296961 1888 915 := appendCheck h58 298817 15 rfl (by decide +kernel)
  have h60 : Checked 296961 1920 934 := appendCheck h59 298849 19 rfl (by decide +kernel)
  have h61 : Checked 296961 1952 949 := appendCheck h60 298881 15 rfl (by decide +kernel)
  have h62 : Checked 296961 1984 967 := appendCheck h61 298913 18 rfl (by decide +kernel)
  have h63 : Checked 296961 2016 977 := appendCheck h62 298945 10 rfl (by decide +kernel)
  have h64 : Checked 296961 2048 995 := appendCheck h63 298977 18 rfl (by decide +kernel)
  exact h64

theorem sharp (i j d : Nat)
    (h : valueAt i < 1024 ∧ valueAt j < 1024 ∧
      valueAt i = valueAt j + d) :
    H i = H j + d := by
  rw [(valueAt_ok i h.1).2, (valueAt_ok j h.2.1).2]
  exact h.2.2

theorem sharp_1 : H 297119 = H 297120 + 238 := by
  exact sharp 297119 297120 238 (by decide +kernel)

theorem sharp_2 : H 297458 = H 297457 + 230 := by
  exact sharp 297458 297457 230 (by decide +kernel)

theorem result (r : Nat → Nat → State) (e : r = run) :
    let f := fun n : Nat => (r 500 n).2.1 + (r 500 n).2.2
    let A := fun n : Nat =>
      f (n + 1) ≤ f n + 230 ∧ f n ≤ f (n + 1) + 238
    (∀ n : Nat, 296961 ≤ n → n ≤ 299008 →
      (r 500 n).1 = 1 ∧ (r 500 (n + 1)).1 = 1 ∧ A n) ∧
    f 297119 = f 297120 + 238 ∧
    f 297458 = f 297457 + 230 ∧
    ((List.range 2048).filter
      (fun i => f (296961 + i) == f (296961 + i + 1))).length = 995 := by
  subst r
  have hv := checked_sound allBlocks (by decide)
  refine ⟨?_, sharp_1, sharp_2, hv.2⟩
  intro n hn hn'
  have hu : n < 299009 := Nat.lt_succ_of_le hn'
  exact hv.1 n hn hu

end CertProof

theorem Conjectures.Collatz.AdjacentWindows0145Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let H := fun n : Nat => (run 500 n).2.1 + (run 500 n).2.2; let A := fun n : Nat => H (n+1) ≤ H n + 230 ∧ H n ≤ H (n+1) + 238; (∀ n : Nat, 296961 ≤ n → n ≤ 299008 → (run 500 n).1 = 1 ∧ (run 500 (n+1)).1 = 1 ∧ A n) ∧ H 297119 = H 297120 + 238 ∧ H 297458 = H 297457 + 230 ∧ ((List.range 2048).filter (fun i => H (296961+i) == H (296961+i+1))).length = 995) := by
  intro step run
  exact CertProof.result run rfl
