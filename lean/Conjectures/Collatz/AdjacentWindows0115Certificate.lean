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
  (H (n + 1) ≤ H n + 269 ∧ H n ≤ H (n + 1) + 269)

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
  if x < 4096 ∧ y < 4096 ∧ y ≤ x + 269 ∧ x ≤ y + 269 then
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

theorem allBlocks : Checked 235521 2048 948 := by
  have h0 : Checked 235521 0 0 := emptyCheck 235521
  have h1 : Checked 235521 32 16 := appendCheck h0 235521 16 rfl (by decide +kernel)
  have h2 : Checked 235521 64 34 := appendCheck h1 235553 18 rfl (by decide +kernel)
  have h3 : Checked 235521 96 49 := appendCheck h2 235585 15 rfl (by decide +kernel)
  have h4 : Checked 235521 128 62 := appendCheck h3 235617 13 rfl (by decide +kernel)
  have h5 : Checked 235521 160 74 := appendCheck h4 235649 12 rfl (by decide +kernel)
  have h6 : Checked 235521 192 88 := appendCheck h5 235681 14 rfl (by decide +kernel)
  have h7 : Checked 235521 224 104 := appendCheck h6 235713 16 rfl (by decide +kernel)
  have h8 : Checked 235521 256 117 := appendCheck h7 235745 13 rfl (by decide +kernel)
  have h9 : Checked 235521 288 127 := appendCheck h8 235777 10 rfl (by decide +kernel)
  have h10 : Checked 235521 320 141 := appendCheck h9 235809 14 rfl (by decide +kernel)
  have h11 : Checked 235521 352 154 := appendCheck h10 235841 13 rfl (by decide +kernel)
  have h12 : Checked 235521 384 171 := appendCheck h11 235873 17 rfl (by decide +kernel)
  have h13 : Checked 235521 416 186 := appendCheck h12 235905 15 rfl (by decide +kernel)
  have h14 : Checked 235521 448 206 := appendCheck h13 235937 20 rfl (by decide +kernel)
  have h15 : Checked 235521 480 221 := appendCheck h14 235969 15 rfl (by decide +kernel)
  have h16 : Checked 235521 512 233 := appendCheck h15 236001 12 rfl (by decide +kernel)
  have h17 : Checked 235521 544 245 := appendCheck h16 236033 12 rfl (by decide +kernel)
  have h18 : Checked 235521 576 259 := appendCheck h17 236065 14 rfl (by decide +kernel)
  have h19 : Checked 235521 608 276 := appendCheck h18 236097 17 rfl (by decide +kernel)
  have h20 : Checked 235521 640 288 := appendCheck h19 236129 12 rfl (by decide +kernel)
  have h21 : Checked 235521 672 302 := appendCheck h20 236161 14 rfl (by decide +kernel)
  have h22 : Checked 235521 704 319 := appendCheck h21 236193 17 rfl (by decide +kernel)
  have h23 : Checked 235521 736 333 := appendCheck h22 236225 14 rfl (by decide +kernel)
  have h24 : Checked 235521 768 344 := appendCheck h23 236257 11 rfl (by decide +kernel)
  have h25 : Checked 235521 800 356 := appendCheck h24 236289 12 rfl (by decide +kernel)
  have h26 : Checked 235521 832 371 := appendCheck h25 236321 15 rfl (by decide +kernel)
  have h27 : Checked 235521 864 388 := appendCheck h26 236353 17 rfl (by decide +kernel)
  have h28 : Checked 235521 896 406 := appendCheck h27 236385 18 rfl (by decide +kernel)
  have h29 : Checked 235521 928 422 := appendCheck h28 236417 16 rfl (by decide +kernel)
  have h30 : Checked 235521 960 438 := appendCheck h29 236449 16 rfl (by decide +kernel)
  have h31 : Checked 235521 992 457 := appendCheck h30 236481 19 rfl (by decide +kernel)
  have h32 : Checked 235521 1024 468 := appendCheck h31 236513 11 rfl (by decide +kernel)
  have h33 : Checked 235521 1056 481 := appendCheck h32 236545 13 rfl (by decide +kernel)
  have h34 : Checked 235521 1088 493 := appendCheck h33 236577 12 rfl (by decide +kernel)
  have h35 : Checked 235521 1120 507 := appendCheck h34 236609 14 rfl (by decide +kernel)
  have h36 : Checked 235521 1152 524 := appendCheck h35 236641 17 rfl (by decide +kernel)
  have h37 : Checked 235521 1184 542 := appendCheck h36 236673 18 rfl (by decide +kernel)
  have h38 : Checked 235521 1216 554 := appendCheck h37 236705 12 rfl (by decide +kernel)
  have h39 : Checked 235521 1248 570 := appendCheck h38 236737 16 rfl (by decide +kernel)
  have h40 : Checked 235521 1280 582 := appendCheck h39 236769 12 rfl (by decide +kernel)
  have h41 : Checked 235521 1312 597 := appendCheck h40 236801 15 rfl (by decide +kernel)
  have h42 : Checked 235521 1344 610 := appendCheck h41 236833 13 rfl (by decide +kernel)
  have h43 : Checked 235521 1376 623 := appendCheck h42 236865 13 rfl (by decide +kernel)
  have h44 : Checked 235521 1408 635 := appendCheck h43 236897 12 rfl (by decide +kernel)
  have h45 : Checked 235521 1440 647 := appendCheck h44 236929 12 rfl (by decide +kernel)
  have h46 : Checked 235521 1472 664 := appendCheck h45 236961 17 rfl (by decide +kernel)
  have h47 : Checked 235521 1504 684 := appendCheck h46 236993 20 rfl (by decide +kernel)
  have h48 : Checked 235521 1536 699 := appendCheck h47 237025 15 rfl (by decide +kernel)
  have h49 : Checked 235521 1568 710 := appendCheck h48 237057 11 rfl (by decide +kernel)
  have h50 : Checked 235521 1600 724 := appendCheck h49 237089 14 rfl (by decide +kernel)
  have h51 : Checked 235521 1632 743 := appendCheck h50 237121 19 rfl (by decide +kernel)
  have h52 : Checked 235521 1664 762 := appendCheck h51 237153 19 rfl (by decide +kernel)
  have h53 : Checked 235521 1696 780 := appendCheck h52 237185 18 rfl (by decide +kernel)
  have h54 : Checked 235521 1728 794 := appendCheck h53 237217 14 rfl (by decide +kernel)
  have h55 : Checked 235521 1760 807 := appendCheck h54 237249 13 rfl (by decide +kernel)
  have h56 : Checked 235521 1792 817 := appendCheck h55 237281 10 rfl (by decide +kernel)
  have h57 : Checked 235521 1824 830 := appendCheck h56 237313 13 rfl (by decide +kernel)
  have h58 : Checked 235521 1856 850 := appendCheck h57 237345 20 rfl (by decide +kernel)
  have h59 : Checked 235521 1888 869 := appendCheck h58 237377 19 rfl (by decide +kernel)
  have h60 : Checked 235521 1920 888 := appendCheck h59 237409 19 rfl (by decide +kernel)
  have h61 : Checked 235521 1952 902 := appendCheck h60 237441 14 rfl (by decide +kernel)
  have h62 : Checked 235521 1984 919 := appendCheck h61 237473 17 rfl (by decide +kernel)
  have h63 : Checked 235521 2016 932 := appendCheck h62 237505 13 rfl (by decide +kernel)
  have h64 : Checked 235521 2048 948 := appendCheck h63 237537 16 rfl (by decide +kernel)
  exact h64

theorem sharp (i j d : Nat)
    (h : valueAt i < 4096 ∧ valueAt j < 4096 ∧
      valueAt i = valueAt j + d) :
    H i = H j + d := by
  rw [(valueAt_ok i h.1).2, (valueAt_ok j h.2.1).2]
  exact h.2.2

theorem sharp_1 : H 237433 = H 237434 + 269 := by
  exact sharp 237433 237434 269 (by decide +kernel)

theorem sharp_2 : H 237433 = H 237432 + 269 := by
  exact sharp 237433 237432 269 (by decide +kernel)

theorem result (r : Nat → Nat → State) (e : r = run) :
    let f := fun n : Nat => (r 500 n).2.1 + (r 500 n).2.2
    let A := fun n : Nat =>
      f (n + 1) ≤ f n + 269 ∧ f n ≤ f (n + 1) + 269
    (∀ n : Nat, 235521 ≤ n → n ≤ 237568 →
      (r 500 n).1 = 1 ∧ (r 500 (n + 1)).1 = 1 ∧ A n) ∧
    f 237433 = f 237434 + 269 ∧
    f 237433 = f 237432 + 269 ∧
    ((List.range 2048).filter
      (fun i => f (235521 + i) == f (235521 + i + 1))).length = 948 := by
  subst r
  have hv := checked_sound allBlocks (by decide)
  refine ⟨?_, sharp_1, sharp_2, hv.2⟩
  intro n hn hn'
  have hu : n < 237569 := Nat.lt_succ_of_le hn'
  exact hv.1 n hn hu

end CertProof

theorem Conjectures.Collatz.AdjacentWindows0115Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let H := fun n : Nat => (run 500 n).2.1 + (run 500 n).2.2; let A := fun n : Nat => H (n+1) ≤ H n + 269 ∧ H n ≤ H (n+1) + 269; (∀ n : Nat, 235521 ≤ n → n ≤ 237568 → (run 500 n).1 = 1 ∧ (run 500 (n+1)).1 = 1 ∧ A n) ∧ H 237433 = H 237434 + 269 ∧ H 237433 = H 237432 + 269 ∧ ((List.range 2048).filter (fun i => H (235521+i) == H (235521+i+1))).length = 948) := by
  intro step run
  exact CertProof.result run rfl
