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
  (H (n + 1) ≤ H n + 287 ∧ H n ≤ H (n + 1) + 287)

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
  if x < 4096 ∧ y < 4096 ∧ y ≤ x + 287 ∧ x ≤ y + 287 then
    (if x == y then 1 else 0)
  else 4096

noncomputable def pairAt (n : Nat) : Nat :=
  pairCost (valueAt n) (valueAt (n + 1))

theorem pairAt_ok (n : Nat) (h : pairAt n < 4096) :
    Good n ∧ pairAt n = (if H n == H (n + 1) then 1 else 0) := by
  unfold pairAt pairCost at h ⊢
  by_cases hc :
      valueAt n < 4096 ∧ valueAt (n + 1) < 4096 ∧
      valueAt (n + 1) ≤ valueAt n + 287 ∧
      valueAt n ≤ valueAt (n + 1) + 287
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

theorem allBlocks : Checked 124929 2048 959 := by
  have h0 : Checked 124929 0 0 := emptyCheck 124929
  have h1 : Checked 124929 32 14 := appendCheck h0 124929 14 rfl (by decide +kernel)
  have h2 : Checked 124929 64 27 := appendCheck h1 124961 13 rfl (by decide +kernel)
  have h3 : Checked 124929 96 43 := appendCheck h2 124993 16 rfl (by decide +kernel)
  have h4 : Checked 124929 128 59 := appendCheck h3 125025 16 rfl (by decide +kernel)
  have h5 : Checked 124929 160 73 := appendCheck h4 125057 14 rfl (by decide +kernel)
  have h6 : Checked 124929 192 86 := appendCheck h5 125089 13 rfl (by decide +kernel)
  have h7 : Checked 124929 224 99 := appendCheck h6 125121 13 rfl (by decide +kernel)
  have h8 : Checked 124929 256 110 := appendCheck h7 125153 11 rfl (by decide +kernel)
  have h9 : Checked 124929 288 121 := appendCheck h8 125185 11 rfl (by decide +kernel)
  have h10 : Checked 124929 320 137 := appendCheck h9 125217 16 rfl (by decide +kernel)
  have h11 : Checked 124929 352 152 := appendCheck h10 125249 15 rfl (by decide +kernel)
  have h12 : Checked 124929 384 167 := appendCheck h11 125281 15 rfl (by decide +kernel)
  have h13 : Checked 124929 416 183 := appendCheck h12 125313 16 rfl (by decide +kernel)
  have h14 : Checked 124929 448 202 := appendCheck h13 125345 19 rfl (by decide +kernel)
  have h15 : Checked 124929 480 214 := appendCheck h14 125377 12 rfl (by decide +kernel)
  have h16 : Checked 124929 512 229 := appendCheck h15 125409 15 rfl (by decide +kernel)
  have h17 : Checked 124929 544 241 := appendCheck h16 125441 12 rfl (by decide +kernel)
  have h18 : Checked 124929 576 260 := appendCheck h17 125473 19 rfl (by decide +kernel)
  have h19 : Checked 124929 608 275 := appendCheck h18 125505 15 rfl (by decide +kernel)
  have h20 : Checked 124929 640 294 := appendCheck h19 125537 19 rfl (by decide +kernel)
  have h21 : Checked 124929 672 308 := appendCheck h20 125569 14 rfl (by decide +kernel)
  have h22 : Checked 124929 704 326 := appendCheck h21 125601 18 rfl (by decide +kernel)
  have h23 : Checked 124929 736 340 := appendCheck h22 125633 14 rfl (by decide +kernel)
  have h24 : Checked 124929 768 355 := appendCheck h23 125665 15 rfl (by decide +kernel)
  have h25 : Checked 124929 800 368 := appendCheck h24 125697 13 rfl (by decide +kernel)
  have h26 : Checked 124929 832 385 := appendCheck h25 125729 17 rfl (by decide +kernel)
  have h27 : Checked 124929 864 408 := appendCheck h26 125761 23 rfl (by decide +kernel)
  have h28 : Checked 124929 896 424 := appendCheck h27 125793 16 rfl (by decide +kernel)
  have h29 : Checked 124929 928 439 := appendCheck h28 125825 15 rfl (by decide +kernel)
  have h30 : Checked 124929 960 457 := appendCheck h29 125857 18 rfl (by decide +kernel)
  have h31 : Checked 124929 992 475 := appendCheck h30 125889 18 rfl (by decide +kernel)
  have h32 : Checked 124929 1024 488 := appendCheck h31 125921 13 rfl (by decide +kernel)
  have h33 : Checked 124929 1056 504 := appendCheck h32 125953 16 rfl (by decide +kernel)
  have h34 : Checked 124929 1088 517 := appendCheck h33 125985 13 rfl (by decide +kernel)
  have h35 : Checked 124929 1120 531 := appendCheck h34 126017 14 rfl (by decide +kernel)
  have h36 : Checked 124929 1152 545 := appendCheck h35 126049 14 rfl (by decide +kernel)
  have h37 : Checked 124929 1184 559 := appendCheck h36 126081 14 rfl (by decide +kernel)
  have h38 : Checked 124929 1216 571 := appendCheck h37 126113 12 rfl (by decide +kernel)
  have h39 : Checked 124929 1248 591 := appendCheck h38 126145 20 rfl (by decide +kernel)
  have h40 : Checked 124929 1280 606 := appendCheck h39 126177 15 rfl (by decide +kernel)
  have h41 : Checked 124929 1312 620 := appendCheck h40 126209 14 rfl (by decide +kernel)
  have h42 : Checked 124929 1344 635 := appendCheck h41 126241 15 rfl (by decide +kernel)
  have h43 : Checked 124929 1376 654 := appendCheck h42 126273 19 rfl (by decide +kernel)
  have h44 : Checked 124929 1408 666 := appendCheck h43 126305 12 rfl (by decide +kernel)
  have h45 : Checked 124929 1440 678 := appendCheck h44 126337 12 rfl (by decide +kernel)
  have h46 : Checked 124929 1472 696 := appendCheck h45 126369 18 rfl (by decide +kernel)
  have h47 : Checked 124929 1504 710 := appendCheck h46 126401 14 rfl (by decide +kernel)
  have h48 : Checked 124929 1536 724 := appendCheck h47 126433 14 rfl (by decide +kernel)
  have h49 : Checked 124929 1568 739 := appendCheck h48 126465 15 rfl (by decide +kernel)
  have h50 : Checked 124929 1600 750 := appendCheck h49 126497 11 rfl (by decide +kernel)
  have h51 : Checked 124929 1632 764 := appendCheck h50 126529 14 rfl (by decide +kernel)
  have h52 : Checked 124929 1664 780 := appendCheck h51 126561 16 rfl (by decide +kernel)
  have h53 : Checked 124929 1696 793 := appendCheck h52 126593 13 rfl (by decide +kernel)
  have h54 : Checked 124929 1728 807 := appendCheck h53 126625 14 rfl (by decide +kernel)
  have h55 : Checked 124929 1760 820 := appendCheck h54 126657 13 rfl (by decide +kernel)
  have h56 : Checked 124929 1792 837 := appendCheck h55 126689 17 rfl (by decide +kernel)
  have h57 : Checked 124929 1824 851 := appendCheck h56 126721 14 rfl (by decide +kernel)
  have h58 : Checked 124929 1856 870 := appendCheck h57 126753 19 rfl (by decide +kernel)
  have h59 : Checked 124929 1888 885 := appendCheck h58 126785 15 rfl (by decide +kernel)
  have h60 : Checked 124929 1920 902 := appendCheck h59 126817 17 rfl (by decide +kernel)
  have h61 : Checked 124929 1952 919 := appendCheck h60 126849 17 rfl (by decide +kernel)
  have h62 : Checked 124929 1984 937 := appendCheck h61 126881 18 rfl (by decide +kernel)
  have h63 : Checked 124929 2016 948 := appendCheck h62 126913 11 rfl (by decide +kernel)
  have h64 : Checked 124929 2048 959 := appendCheck h63 126945 11 rfl (by decide +kernel)
  exact h64

theorem sharp (i j d : Nat)
    (h : valueAt i < 4096 ∧ valueAt j < 4096 ∧
      valueAt i = valueAt j + d) :
    H i = H j + d := by
  rw [(valueAt_ok i h.1).2, (valueAt_ok j h.2.1).2]
  exact h.2.2

theorem sharp_1 : H 126211 = H 126212 + 287 := by
  exact sharp 126211 126212 287 (by decide +kernel)

theorem sharp_2 : H 126215 = H 126214 + 287 := by
  exact sharp 126215 126214 287 (by decide +kernel)

theorem result (r : Nat → Nat → State) (e : r = run) :
    let f := fun n : Nat => (r 500 n).2.1 + (r 500 n).2.2
    let A := fun n : Nat =>
      f (n + 1) ≤ f n + 287 ∧ f n ≤ f (n + 1) + 287
    (∀ n : Nat, 124929 ≤ n → n ≤ 126976 →
      (r 500 n).1 = 1 ∧ (r 500 (n + 1)).1 = 1 ∧ A n) ∧
    f 126211 = f 126212 + 287 ∧
    f 126215 = f 126214 + 287 ∧
    ((List.range 2048).filter
      (fun i => f (124929 + i) == f (124929 + i + 1))).length = 959 := by
  subst r
  have hv := checked_sound allBlocks (by decide)
  refine ⟨?_, sharp_1, sharp_2, hv.2⟩
  intro n hn hn'
  have hu : n < 126977 := Nat.lt_succ_of_le hn'
  exact hv.1 n hn hu

end CertProof

theorem Conjectures.Collatz.AdjacentWindows0061Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let H := fun n : Nat => (run 500 n).2.1 + (run 500 n).2.2; let A := fun n : Nat => H (n+1) ≤ H n + 287 ∧ H n ≤ H (n+1) + 287; (∀ n : Nat, 124929 ≤ n → n ≤ 126976 → (run 500 n).1 = 1 ∧ (run 500 (n+1)).1 = 1 ∧ A n) ∧ H 126211 = H 126212 + 287 ∧ H 126215 = H 126214 + 287 ∧ ((List.range 2048).filter (fun i => H (124929+i) == H (124929+i+1))).length = 959) := by
  intro step run
  exact CertProof.result run rfl
