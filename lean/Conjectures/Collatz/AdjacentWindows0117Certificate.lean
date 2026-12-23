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
  (H (n + 1) ≤ H n + 274 ∧ H n ≤ H (n + 1) + 274)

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
  if x < 4096 ∧ y < 4096 ∧ y ≤ x + 274 ∧ x ≤ y + 274 then
    (if x == y then 1 else 0)
  else 4096

noncomputable def pairAt (n : Nat) : Nat :=
  pairCost (valueAt n) (valueAt (n + 1))

theorem pairAt_ok (n : Nat) (h : pairAt n < 4096) :
    Good n ∧ pairAt n = (if H n == H (n + 1) then 1 else 0) := by
  unfold pairAt pairCost at h ⊢
  by_cases hc :
      valueAt n < 4096 ∧ valueAt (n + 1) < 4096 ∧
      valueAt (n + 1) ≤ valueAt n + 274 ∧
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

theorem allBlocks : Checked 239617 2048 978 := by
  have h0 : Checked 239617 0 0 := emptyCheck 239617
  have h1 : Checked 239617 32 11 := appendCheck h0 239617 11 rfl (by decide +kernel)
  have h2 : Checked 239617 64 27 := appendCheck h1 239649 16 rfl (by decide +kernel)
  have h3 : Checked 239617 96 42 := appendCheck h2 239681 15 rfl (by decide +kernel)
  have h4 : Checked 239617 128 62 := appendCheck h3 239713 20 rfl (by decide +kernel)
  have h5 : Checked 239617 160 76 := appendCheck h4 239745 14 rfl (by decide +kernel)
  have h6 : Checked 239617 192 90 := appendCheck h5 239777 14 rfl (by decide +kernel)
  have h7 : Checked 239617 224 106 := appendCheck h6 239809 16 rfl (by decide +kernel)
  have h8 : Checked 239617 256 117 := appendCheck h7 239841 11 rfl (by decide +kernel)
  have h9 : Checked 239617 288 135 := appendCheck h8 239873 18 rfl (by decide +kernel)
  have h10 : Checked 239617 320 150 := appendCheck h9 239905 15 rfl (by decide +kernel)
  have h11 : Checked 239617 352 169 := appendCheck h10 239937 19 rfl (by decide +kernel)
  have h12 : Checked 239617 384 182 := appendCheck h11 239969 13 rfl (by decide +kernel)
  have h13 : Checked 239617 416 196 := appendCheck h12 240001 14 rfl (by decide +kernel)
  have h14 : Checked 239617 448 212 := appendCheck h13 240033 16 rfl (by decide +kernel)
  have h15 : Checked 239617 480 227 := appendCheck h14 240065 15 rfl (by decide +kernel)
  have h16 : Checked 239617 512 239 := appendCheck h15 240097 12 rfl (by decide +kernel)
  have h17 : Checked 239617 544 250 := appendCheck h16 240129 11 rfl (by decide +kernel)
  have h18 : Checked 239617 576 265 := appendCheck h17 240161 15 rfl (by decide +kernel)
  have h19 : Checked 239617 608 280 := appendCheck h18 240193 15 rfl (by decide +kernel)
  have h20 : Checked 239617 640 293 := appendCheck h19 240225 13 rfl (by decide +kernel)
  have h21 : Checked 239617 672 308 := appendCheck h20 240257 15 rfl (by decide +kernel)
  have h22 : Checked 239617 704 323 := appendCheck h21 240289 15 rfl (by decide +kernel)
  have h23 : Checked 239617 736 335 := appendCheck h22 240321 12 rfl (by decide +kernel)
  have h24 : Checked 239617 768 349 := appendCheck h23 240353 14 rfl (by decide +kernel)
  have h25 : Checked 239617 800 362 := appendCheck h24 240385 13 rfl (by decide +kernel)
  have h26 : Checked 239617 832 376 := appendCheck h25 240417 14 rfl (by decide +kernel)
  have h27 : Checked 239617 864 396 := appendCheck h26 240449 20 rfl (by decide +kernel)
  have h28 : Checked 239617 896 408 := appendCheck h27 240481 12 rfl (by decide +kernel)
  have h29 : Checked 239617 928 422 := appendCheck h28 240513 14 rfl (by decide +kernel)
  have h30 : Checked 239617 960 440 := appendCheck h29 240545 18 rfl (by decide +kernel)
  have h31 : Checked 239617 992 458 := appendCheck h30 240577 18 rfl (by decide +kernel)
  have h32 : Checked 239617 1024 469 := appendCheck h31 240609 11 rfl (by decide +kernel)
  have h33 : Checked 239617 1056 487 := appendCheck h32 240641 18 rfl (by decide +kernel)
  have h34 : Checked 239617 1088 499 := appendCheck h33 240673 12 rfl (by decide +kernel)
  have h35 : Checked 239617 1120 513 := appendCheck h34 240705 14 rfl (by decide +kernel)
  have h36 : Checked 239617 1152 530 := appendCheck h35 240737 17 rfl (by decide +kernel)
  have h37 : Checked 239617 1184 545 := appendCheck h36 240769 15 rfl (by decide +kernel)
  have h38 : Checked 239617 1216 564 := appendCheck h37 240801 19 rfl (by decide +kernel)
  have h39 : Checked 239617 1248 584 := appendCheck h38 240833 20 rfl (by decide +kernel)
  have h40 : Checked 239617 1280 597 := appendCheck h39 240865 13 rfl (by decide +kernel)
  have h41 : Checked 239617 1312 608 := appendCheck h40 240897 11 rfl (by decide +kernel)
  have h42 : Checked 239617 1344 622 := appendCheck h41 240929 14 rfl (by decide +kernel)
  have h43 : Checked 239617 1376 638 := appendCheck h42 240961 16 rfl (by decide +kernel)
  have h44 : Checked 239617 1408 656 := appendCheck h43 240993 18 rfl (by decide +kernel)
  have h45 : Checked 239617 1440 667 := appendCheck h44 241025 11 rfl (by decide +kernel)
  have h46 : Checked 239617 1472 685 := appendCheck h45 241057 18 rfl (by decide +kernel)
  have h47 : Checked 239617 1504 702 := appendCheck h46 241089 17 rfl (by decide +kernel)
  have h48 : Checked 239617 1536 717 := appendCheck h47 241121 15 rfl (by decide +kernel)
  have h49 : Checked 239617 1568 730 := appendCheck h48 241153 13 rfl (by decide +kernel)
  have h50 : Checked 239617 1600 747 := appendCheck h49 241185 17 rfl (by decide +kernel)
  have h51 : Checked 239617 1632 765 := appendCheck h50 241217 18 rfl (by decide +kernel)
  have h52 : Checked 239617 1664 780 := appendCheck h51 241249 15 rfl (by decide +kernel)
  have h53 : Checked 239617 1696 794 := appendCheck h52 241281 14 rfl (by decide +kernel)
  have h54 : Checked 239617 1728 808 := appendCheck h53 241313 14 rfl (by decide +kernel)
  have h55 : Checked 239617 1760 824 := appendCheck h54 241345 16 rfl (by decide +kernel)
  have h56 : Checked 239617 1792 837 := appendCheck h55 241377 13 rfl (by decide +kernel)
  have h57 : Checked 239617 1824 853 := appendCheck h56 241409 16 rfl (by decide +kernel)
  have h58 : Checked 239617 1856 870 := appendCheck h57 241441 17 rfl (by decide +kernel)
  have h59 : Checked 239617 1888 885 := appendCheck h58 241473 15 rfl (by decide +kernel)
  have h60 : Checked 239617 1920 901 := appendCheck h59 241505 16 rfl (by decide +kernel)
  have h61 : Checked 239617 1952 921 := appendCheck h60 241537 20 rfl (by decide +kernel)
  have h62 : Checked 239617 1984 941 := appendCheck h61 241569 20 rfl (by decide +kernel)
  have h63 : Checked 239617 2016 960 := appendCheck h62 241601 19 rfl (by decide +kernel)
  have h64 : Checked 239617 2048 978 := appendCheck h63 241633 18 rfl (by decide +kernel)
  exact h64

theorem sharp (i j d : Nat)
    (h : valueAt i < 4096 ∧ valueAt j < 4096 ∧
      valueAt i = valueAt j + d) :
    H i = H j + d := by
  rw [(valueAt_ok i h.1).2, (valueAt_ok j h.2.1).2]
  exact h.2.2

theorem sharp_1 : H 240617 = H 240618 + 274 := by
  exact sharp 240617 240618 274 (by decide +kernel)

theorem sharp_2 : H 240617 = H 240616 + 274 := by
  exact sharp 240617 240616 274 (by decide +kernel)

theorem result (r : Nat → Nat → State) (e : r = run) :
    let f := fun n : Nat => (r 500 n).2.1 + (r 500 n).2.2
    let A := fun n : Nat =>
      f (n + 1) ≤ f n + 274 ∧ f n ≤ f (n + 1) + 274
    (∀ n : Nat, 239617 ≤ n → n ≤ 241664 →
      (r 500 n).1 = 1 ∧ (r 500 (n + 1)).1 = 1 ∧ A n) ∧
    f 240617 = f 240618 + 274 ∧
    f 240617 = f 240616 + 274 ∧
    ((List.range 2048).filter
      (fun i => f (239617 + i) == f (239617 + i + 1))).length = 978 := by
  subst r
  have hv := checked_sound allBlocks (by decide)
  refine ⟨?_, sharp_1, sharp_2, hv.2⟩
  intro n hn hn'
  have hu : n < 241665 := Nat.lt_succ_of_le hn'
  exact hv.1 n hn hu

end CertProof

theorem Conjectures.Collatz.AdjacentWindows0117Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let H := fun n : Nat => (run 500 n).2.1 + (run 500 n).2.2; let A := fun n : Nat => H (n+1) ≤ H n + 274 ∧ H n ≤ H (n+1) + 274; (∀ n : Nat, 239617 ≤ n → n ≤ 241664 → (run 500 n).1 = 1 ∧ (run 500 (n+1)).1 = 1 ∧ A n) ∧ H 240617 = H 240618 + 274 ∧ H 240617 = H 240616 + 274 ∧ ((List.range 2048).filter (fun i => H (239617+i) == H (239617+i+1))).length = 978) := by
  intro step run
  exact CertProof.result run rfl
