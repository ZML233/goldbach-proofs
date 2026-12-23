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
  (H (n + 1) ≤ H n + 344 ∧ H n ≤ H (n + 1) + 282)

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
  if x < 4096 ∧ y < 4096 ∧ y ≤ x + 344 ∧ x ≤ y + 282 then
    (if x == y then 1 else 0)
  else 4096

noncomputable def pairAt (n : Nat) : Nat :=
  pairCost (valueAt n) (valueAt (n + 1))

theorem pairAt_ok (n : Nat) (h : pairAt n < 4096) :
    Good n ∧ pairAt n = (if H n == H (n + 1) then 1 else 0) := by
  unfold pairAt pairCost at h ⊢
  by_cases hc :
      valueAt n < 4096 ∧ valueAt (n + 1) < 4096 ∧
      valueAt (n + 1) ≤ valueAt n + 344 ∧
      valueAt n ≤ valueAt (n + 1) + 282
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

theorem allBlocks : Checked 268289 2048 1026 := by
  have h0 : Checked 268289 0 0 := emptyCheck 268289
  have h1 : Checked 268289 32 13 := appendCheck h0 268289 13 rfl (by decide +kernel)
  have h2 : Checked 268289 64 24 := appendCheck h1 268321 11 rfl (by decide +kernel)
  have h3 : Checked 268289 96 41 := appendCheck h2 268353 17 rfl (by decide +kernel)
  have h4 : Checked 268289 128 53 := appendCheck h3 268385 12 rfl (by decide +kernel)
  have h5 : Checked 268289 160 65 := appendCheck h4 268417 12 rfl (by decide +kernel)
  have h6 : Checked 268289 192 78 := appendCheck h5 268449 13 rfl (by decide +kernel)
  have h7 : Checked 268289 224 94 := appendCheck h6 268481 16 rfl (by decide +kernel)
  have h8 : Checked 268289 256 111 := appendCheck h7 268513 17 rfl (by decide +kernel)
  have h9 : Checked 268289 288 128 := appendCheck h8 268545 17 rfl (by decide +kernel)
  have h10 : Checked 268289 320 145 := appendCheck h9 268577 17 rfl (by decide +kernel)
  have h11 : Checked 268289 352 166 := appendCheck h10 268609 21 rfl (by decide +kernel)
  have h12 : Checked 268289 384 188 := appendCheck h11 268641 22 rfl (by decide +kernel)
  have h13 : Checked 268289 416 211 := appendCheck h12 268673 23 rfl (by decide +kernel)
  have h14 : Checked 268289 448 232 := appendCheck h13 268705 21 rfl (by decide +kernel)
  have h15 : Checked 268289 480 246 := appendCheck h14 268737 14 rfl (by decide +kernel)
  have h16 : Checked 268289 512 260 := appendCheck h15 268769 14 rfl (by decide +kernel)
  have h17 : Checked 268289 544 279 := appendCheck h16 268801 19 rfl (by decide +kernel)
  have h18 : Checked 268289 576 298 := appendCheck h17 268833 19 rfl (by decide +kernel)
  have h19 : Checked 268289 608 317 := appendCheck h18 268865 19 rfl (by decide +kernel)
  have h20 : Checked 268289 640 333 := appendCheck h19 268897 16 rfl (by decide +kernel)
  have h21 : Checked 268289 672 348 := appendCheck h20 268929 15 rfl (by decide +kernel)
  have h22 : Checked 268289 704 366 := appendCheck h21 268961 18 rfl (by decide +kernel)
  have h23 : Checked 268289 736 382 := appendCheck h22 268993 16 rfl (by decide +kernel)
  have h24 : Checked 268289 768 395 := appendCheck h23 269025 13 rfl (by decide +kernel)
  have h25 : Checked 268289 800 410 := appendCheck h24 269057 15 rfl (by decide +kernel)
  have h26 : Checked 268289 832 424 := appendCheck h25 269089 14 rfl (by decide +kernel)
  have h27 : Checked 268289 864 443 := appendCheck h26 269121 19 rfl (by decide +kernel)
  have h28 : Checked 268289 896 459 := appendCheck h27 269153 16 rfl (by decide +kernel)
  have h29 : Checked 268289 928 479 := appendCheck h28 269185 20 rfl (by decide +kernel)
  have h30 : Checked 268289 960 499 := appendCheck h29 269217 20 rfl (by decide +kernel)
  have h31 : Checked 268289 992 514 := appendCheck h30 269249 15 rfl (by decide +kernel)
  have h32 : Checked 268289 1024 536 := appendCheck h31 269281 22 rfl (by decide +kernel)
  have h33 : Checked 268289 1056 548 := appendCheck h32 269313 12 rfl (by decide +kernel)
  have h34 : Checked 268289 1088 562 := appendCheck h33 269345 14 rfl (by decide +kernel)
  have h35 : Checked 268289 1120 577 := appendCheck h34 269377 15 rfl (by decide +kernel)
  have h36 : Checked 268289 1152 590 := appendCheck h35 269409 13 rfl (by decide +kernel)
  have h37 : Checked 268289 1184 606 := appendCheck h36 269441 16 rfl (by decide +kernel)
  have h38 : Checked 268289 1216 618 := appendCheck h37 269473 12 rfl (by decide +kernel)
  have h39 : Checked 268289 1248 636 := appendCheck h38 269505 18 rfl (by decide +kernel)
  have h40 : Checked 268289 1280 650 := appendCheck h39 269537 14 rfl (by decide +kernel)
  have h41 : Checked 268289 1312 661 := appendCheck h40 269569 11 rfl (by decide +kernel)
  have h42 : Checked 268289 1344 677 := appendCheck h41 269601 16 rfl (by decide +kernel)
  have h43 : Checked 268289 1376 697 := appendCheck h42 269633 20 rfl (by decide +kernel)
  have h44 : Checked 268289 1408 711 := appendCheck h43 269665 14 rfl (by decide +kernel)
  have h45 : Checked 268289 1440 734 := appendCheck h44 269697 23 rfl (by decide +kernel)
  have h46 : Checked 268289 1472 754 := appendCheck h45 269729 20 rfl (by decide +kernel)
  have h47 : Checked 268289 1504 769 := appendCheck h46 269761 15 rfl (by decide +kernel)
  have h48 : Checked 268289 1536 790 := appendCheck h47 269793 21 rfl (by decide +kernel)
  have h49 : Checked 268289 1568 801 := appendCheck h48 269825 11 rfl (by decide +kernel)
  have h50 : Checked 268289 1600 814 := appendCheck h49 269857 13 rfl (by decide +kernel)
  have h51 : Checked 268289 1632 829 := appendCheck h50 269889 15 rfl (by decide +kernel)
  have h52 : Checked 268289 1664 848 := appendCheck h51 269921 19 rfl (by decide +kernel)
  have h53 : Checked 268289 1696 864 := appendCheck h52 269953 16 rfl (by decide +kernel)
  have h54 : Checked 268289 1728 886 := appendCheck h53 269985 22 rfl (by decide +kernel)
  have h55 : Checked 268289 1760 900 := appendCheck h54 270017 14 rfl (by decide +kernel)
  have h56 : Checked 268289 1792 915 := appendCheck h55 270049 15 rfl (by decide +kernel)
  have h57 : Checked 268289 1824 926 := appendCheck h56 270081 11 rfl (by decide +kernel)
  have h58 : Checked 268289 1856 944 := appendCheck h57 270113 18 rfl (by decide +kernel)
  have h59 : Checked 268289 1888 957 := appendCheck h58 270145 13 rfl (by decide +kernel)
  have h60 : Checked 268289 1920 970 := appendCheck h59 270177 13 rfl (by decide +kernel)
  have h61 : Checked 268289 1952 981 := appendCheck h60 270209 11 rfl (by decide +kernel)
  have h62 : Checked 268289 1984 996 := appendCheck h61 270241 15 rfl (by decide +kernel)
  have h63 : Checked 268289 2016 1008 := appendCheck h62 270273 12 rfl (by decide +kernel)
  have h64 : Checked 268289 2048 1026 := appendCheck h63 270305 18 rfl (by decide +kernel)
  exact h64

theorem sharp (i j d : Nat)
    (h : valueAt i < 4096 ∧ valueAt j < 4096 ∧
      valueAt i = valueAt j + d) :
    H i = H j + d := by
  rw [(valueAt_ok i h.1).2, (valueAt_ok j h.2.1).2]
  exact h.2.2

theorem sharp_1 : H 269961 = H 269962 + 282 := by
  exact sharp 269961 269962 282 (by decide +kernel)

theorem sharp_2 : H 270271 = H 270270 + 344 := by
  exact sharp 270271 270270 344 (by decide +kernel)

theorem result (r : Nat → Nat → State) (e : r = run) :
    let f := fun n : Nat => (r 500 n).2.1 + (r 500 n).2.2
    let A := fun n : Nat =>
      f (n + 1) ≤ f n + 344 ∧ f n ≤ f (n + 1) + 282
    (∀ n : Nat, 268289 ≤ n → n ≤ 270336 →
      (r 500 n).1 = 1 ∧ (r 500 (n + 1)).1 = 1 ∧ A n) ∧
    f 269961 = f 269962 + 282 ∧
    f 270271 = f 270270 + 344 ∧
    ((List.range 2048).filter
      (fun i => f (268289 + i) == f (268289 + i + 1))).length = 1026 := by
  subst r
  have hv := checked_sound allBlocks (by decide)
  refine ⟨?_, sharp_1, sharp_2, hv.2⟩
  intro n hn hn'
  have hu : n < 270337 := Nat.lt_succ_of_le hn'
  exact hv.1 n hn hu

end CertProof

theorem Conjectures.Collatz.AdjacentWindows0131Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let H := fun n : Nat => (run 500 n).2.1 + (run 500 n).2.2; let A := fun n : Nat => H (n+1) ≤ H n + 344 ∧ H n ≤ H (n+1) + 282; (∀ n : Nat, 268289 ≤ n → n ≤ 270336 → (run 500 n).1 = 1 ∧ (run 500 (n+1)).1 = 1 ∧ A n) ∧ H 269961 = H 269962 + 282 ∧ H 270271 = H 270270 + 344 ∧ ((List.range 2048).filter (fun i => H (268289+i) == H (268289+i+1))).length = 1026) := by
  intro step run
  exact CertProof.result run rfl
