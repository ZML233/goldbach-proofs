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
  (H (n + 1) ≤ H n + 225 ∧ H n ≤ H (n + 1) + 256)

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
  if x < 4096 ∧ y < 4096 ∧ y ≤ x + 225 ∧ x ≤ y + 256 then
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
      valueAt n ≤ valueAt (n + 1) + 256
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

theorem allBlocks : Checked 243713 2048 982 := by
  have h0 : Checked 243713 0 0 := emptyCheck 243713
  have h1 : Checked 243713 32 12 := appendCheck h0 243713 12 rfl (by decide +kernel)
  have h2 : Checked 243713 64 30 := appendCheck h1 243745 18 rfl (by decide +kernel)
  have h3 : Checked 243713 96 46 := appendCheck h2 243777 16 rfl (by decide +kernel)
  have h4 : Checked 243713 128 71 := appendCheck h3 243809 25 rfl (by decide +kernel)
  have h5 : Checked 243713 160 94 := appendCheck h4 243841 23 rfl (by decide +kernel)
  have h6 : Checked 243713 192 111 := appendCheck h5 243873 17 rfl (by decide +kernel)
  have h7 : Checked 243713 224 130 := appendCheck h6 243905 19 rfl (by decide +kernel)
  have h8 : Checked 243713 256 142 := appendCheck h7 243937 12 rfl (by decide +kernel)
  have h9 : Checked 243713 288 156 := appendCheck h8 243969 14 rfl (by decide +kernel)
  have h10 : Checked 243713 320 174 := appendCheck h9 244001 18 rfl (by decide +kernel)
  have h11 : Checked 243713 352 187 := appendCheck h10 244033 13 rfl (by decide +kernel)
  have h12 : Checked 243713 384 203 := appendCheck h11 244065 16 rfl (by decide +kernel)
  have h13 : Checked 243713 416 217 := appendCheck h12 244097 14 rfl (by decide +kernel)
  have h14 : Checked 243713 448 234 := appendCheck h13 244129 17 rfl (by decide +kernel)
  have h15 : Checked 243713 480 249 := appendCheck h14 244161 15 rfl (by decide +kernel)
  have h16 : Checked 243713 512 261 := appendCheck h15 244193 12 rfl (by decide +kernel)
  have h17 : Checked 243713 544 273 := appendCheck h16 244225 12 rfl (by decide +kernel)
  have h18 : Checked 243713 576 288 := appendCheck h17 244257 15 rfl (by decide +kernel)
  have h19 : Checked 243713 608 306 := appendCheck h18 244289 18 rfl (by decide +kernel)
  have h20 : Checked 243713 640 320 := appendCheck h19 244321 14 rfl (by decide +kernel)
  have h21 : Checked 243713 672 338 := appendCheck h20 244353 18 rfl (by decide +kernel)
  have h22 : Checked 243713 704 356 := appendCheck h21 244385 18 rfl (by decide +kernel)
  have h23 : Checked 243713 736 368 := appendCheck h22 244417 12 rfl (by decide +kernel)
  have h24 : Checked 243713 768 380 := appendCheck h23 244449 12 rfl (by decide +kernel)
  have h25 : Checked 243713 800 393 := appendCheck h24 244481 13 rfl (by decide +kernel)
  have h26 : Checked 243713 832 413 := appendCheck h25 244513 20 rfl (by decide +kernel)
  have h27 : Checked 243713 864 428 := appendCheck h26 244545 15 rfl (by decide +kernel)
  have h28 : Checked 243713 896 446 := appendCheck h27 244577 18 rfl (by decide +kernel)
  have h29 : Checked 243713 928 461 := appendCheck h28 244609 15 rfl (by decide +kernel)
  have h30 : Checked 243713 960 476 := appendCheck h29 244641 15 rfl (by decide +kernel)
  have h31 : Checked 243713 992 491 := appendCheck h30 244673 15 rfl (by decide +kernel)
  have h32 : Checked 243713 1024 506 := appendCheck h31 244705 15 rfl (by decide +kernel)
  have h33 : Checked 243713 1056 517 := appendCheck h32 244737 11 rfl (by decide +kernel)
  have h34 : Checked 243713 1088 529 := appendCheck h33 244769 12 rfl (by decide +kernel)
  have h35 : Checked 243713 1120 540 := appendCheck h34 244801 11 rfl (by decide +kernel)
  have h36 : Checked 243713 1152 555 := appendCheck h35 244833 15 rfl (by decide +kernel)
  have h37 : Checked 243713 1184 574 := appendCheck h36 244865 19 rfl (by decide +kernel)
  have h38 : Checked 243713 1216 589 := appendCheck h37 244897 15 rfl (by decide +kernel)
  have h39 : Checked 243713 1248 604 := appendCheck h38 244929 15 rfl (by decide +kernel)
  have h40 : Checked 243713 1280 619 := appendCheck h39 244961 15 rfl (by decide +kernel)
  have h41 : Checked 243713 1312 636 := appendCheck h40 244993 17 rfl (by decide +kernel)
  have h42 : Checked 243713 1344 652 := appendCheck h41 245025 16 rfl (by decide +kernel)
  have h43 : Checked 243713 1376 667 := appendCheck h42 245057 15 rfl (by decide +kernel)
  have h44 : Checked 243713 1408 689 := appendCheck h43 245089 22 rfl (by decide +kernel)
  have h45 : Checked 243713 1440 700 := appendCheck h44 245121 11 rfl (by decide +kernel)
  have h46 : Checked 243713 1472 720 := appendCheck h45 245153 20 rfl (by decide +kernel)
  have h47 : Checked 243713 1504 734 := appendCheck h46 245185 14 rfl (by decide +kernel)
  have h48 : Checked 243713 1536 748 := appendCheck h47 245217 14 rfl (by decide +kernel)
  have h49 : Checked 243713 1568 758 := appendCheck h48 245249 10 rfl (by decide +kernel)
  have h50 : Checked 243713 1600 772 := appendCheck h49 245281 14 rfl (by decide +kernel)
  have h51 : Checked 243713 1632 788 := appendCheck h50 245313 16 rfl (by decide +kernel)
  have h52 : Checked 243713 1664 802 := appendCheck h51 245345 14 rfl (by decide +kernel)
  have h53 : Checked 243713 1696 813 := appendCheck h52 245377 11 rfl (by decide +kernel)
  have h54 : Checked 243713 1728 831 := appendCheck h53 245409 18 rfl (by decide +kernel)
  have h55 : Checked 243713 1760 846 := appendCheck h54 245441 15 rfl (by decide +kernel)
  have h56 : Checked 243713 1792 864 := appendCheck h55 245473 18 rfl (by decide +kernel)
  have h57 : Checked 243713 1824 882 := appendCheck h56 245505 18 rfl (by decide +kernel)
  have h58 : Checked 243713 1856 900 := appendCheck h57 245537 18 rfl (by decide +kernel)
  have h59 : Checked 243713 1888 911 := appendCheck h58 245569 11 rfl (by decide +kernel)
  have h60 : Checked 243713 1920 928 := appendCheck h59 245601 17 rfl (by decide +kernel)
  have h61 : Checked 243713 1952 942 := appendCheck h60 245633 14 rfl (by decide +kernel)
  have h62 : Checked 243713 1984 956 := appendCheck h61 245665 14 rfl (by decide +kernel)
  have h63 : Checked 243713 2016 970 := appendCheck h62 245697 14 rfl (by decide +kernel)
  have h64 : Checked 243713 2048 982 := appendCheck h63 245729 12 rfl (by decide +kernel)
  exact h64

theorem sharp (i j d : Nat)
    (h : valueAt i < 4096 ∧ valueAt j < 4096 ∧
      valueAt i = valueAt j + d) :
    H i = H j + d := by
  rw [(valueAt_ok i h.1).2, (valueAt_ok j h.2.1).2]
  exact h.2.2

theorem sharp_1 : H 243951 = H 243952 + 256 := by
  exact sharp 243951 243952 256 (by decide +kernel)

theorem sharp_2 : H 245607 = H 245606 + 225 := by
  exact sharp 245607 245606 225 (by decide +kernel)

theorem result (r : Nat → Nat → State) (e : r = run) :
    let f := fun n : Nat => (r 500 n).2.1 + (r 500 n).2.2
    let A := fun n : Nat =>
      f (n + 1) ≤ f n + 225 ∧ f n ≤ f (n + 1) + 256
    (∀ n : Nat, 243713 ≤ n → n ≤ 245760 →
      (r 500 n).1 = 1 ∧ (r 500 (n + 1)).1 = 1 ∧ A n) ∧
    f 243951 = f 243952 + 256 ∧
    f 245607 = f 245606 + 225 ∧
    ((List.range 2048).filter
      (fun i => f (243713 + i) == f (243713 + i + 1))).length = 982 := by
  subst r
  have hv := checked_sound allBlocks (by decide)
  refine ⟨?_, sharp_1, sharp_2, hv.2⟩
  intro n hn hn'
  have hu : n < 245761 := Nat.lt_succ_of_le hn'
  exact hv.1 n hn hu

end CertProof

theorem Conjectures.Collatz.AdjacentWindows0119Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let H := fun n : Nat => (run 500 n).2.1 + (run 500 n).2.2; let A := fun n : Nat => H (n+1) ≤ H n + 225 ∧ H n ≤ H (n+1) + 256; (∀ n : Nat, 243713 ≤ n → n ≤ 245760 → (run 500 n).1 = 1 ∧ (run 500 (n+1)).1 = 1 ∧ A n) ∧ H 243951 = H 243952 + 256 ∧ H 245607 = H 245606 + 225 ∧ ((List.range 2048).filter (fun i => H (243713+i) == H (243713+i+1))).length = 982) := by
  intro step run
  exact CertProof.result run rfl
