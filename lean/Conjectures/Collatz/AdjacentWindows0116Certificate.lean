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
  (H (n + 1) ≤ H n + 274 ∧ H n ≤ H (n + 1) + 305)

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
  if x < 4096 ∧ y < 4096 ∧ y ≤ x + 274 ∧ x ≤ y + 305 then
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
      valueAt n ≤ valueAt (n + 1) + 305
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

theorem allBlocks : Checked 237569 2048 1017 := by
  have h0 : Checked 237569 0 0 := emptyCheck 237569
  have h1 : Checked 237569 32 12 := appendCheck h0 237569 12 rfl (by decide +kernel)
  have h2 : Checked 237569 64 24 := appendCheck h1 237601 12 rfl (by decide +kernel)
  have h3 : Checked 237569 96 35 := appendCheck h2 237633 11 rfl (by decide +kernel)
  have h4 : Checked 237569 128 48 := appendCheck h3 237665 13 rfl (by decide +kernel)
  have h5 : Checked 237569 160 60 := appendCheck h4 237697 12 rfl (by decide +kernel)
  have h6 : Checked 237569 192 76 := appendCheck h5 237729 16 rfl (by decide +kernel)
  have h7 : Checked 237569 224 92 := appendCheck h6 237761 16 rfl (by decide +kernel)
  have h8 : Checked 237569 256 103 := appendCheck h7 237793 11 rfl (by decide +kernel)
  have h9 : Checked 237569 288 120 := appendCheck h8 237825 17 rfl (by decide +kernel)
  have h10 : Checked 237569 320 135 := appendCheck h9 237857 15 rfl (by decide +kernel)
  have h11 : Checked 237569 352 152 := appendCheck h10 237889 17 rfl (by decide +kernel)
  have h12 : Checked 237569 384 165 := appendCheck h11 237921 13 rfl (by decide +kernel)
  have h13 : Checked 237569 416 181 := appendCheck h12 237953 16 rfl (by decide +kernel)
  have h14 : Checked 237569 448 199 := appendCheck h13 237985 18 rfl (by decide +kernel)
  have h15 : Checked 237569 480 214 := appendCheck h14 238017 15 rfl (by decide +kernel)
  have h16 : Checked 237569 512 228 := appendCheck h15 238049 14 rfl (by decide +kernel)
  have h17 : Checked 237569 544 240 := appendCheck h16 238081 12 rfl (by decide +kernel)
  have h18 : Checked 237569 576 254 := appendCheck h17 238113 14 rfl (by decide +kernel)
  have h19 : Checked 237569 608 270 := appendCheck h18 238145 16 rfl (by decide +kernel)
  have h20 : Checked 237569 640 289 := appendCheck h19 238177 19 rfl (by decide +kernel)
  have h21 : Checked 237569 672 303 := appendCheck h20 238209 14 rfl (by decide +kernel)
  have h22 : Checked 237569 704 318 := appendCheck h21 238241 15 rfl (by decide +kernel)
  have h23 : Checked 237569 736 329 := appendCheck h22 238273 11 rfl (by decide +kernel)
  have h24 : Checked 237569 768 343 := appendCheck h23 238305 14 rfl (by decide +kernel)
  have h25 : Checked 237569 800 359 := appendCheck h24 238337 16 rfl (by decide +kernel)
  have h26 : Checked 237569 832 375 := appendCheck h25 238369 16 rfl (by decide +kernel)
  have h27 : Checked 237569 864 389 := appendCheck h26 238401 14 rfl (by decide +kernel)
  have h28 : Checked 237569 896 403 := appendCheck h27 238433 14 rfl (by decide +kernel)
  have h29 : Checked 237569 928 421 := appendCheck h28 238465 18 rfl (by decide +kernel)
  have h30 : Checked 237569 960 436 := appendCheck h29 238497 15 rfl (by decide +kernel)
  have h31 : Checked 237569 992 451 := appendCheck h30 238529 15 rfl (by decide +kernel)
  have h32 : Checked 237569 1024 466 := appendCheck h31 238561 15 rfl (by decide +kernel)
  have h33 : Checked 237569 1056 478 := appendCheck h32 238593 12 rfl (by decide +kernel)
  have h34 : Checked 237569 1088 490 := appendCheck h33 238625 12 rfl (by decide +kernel)
  have h35 : Checked 237569 1120 509 := appendCheck h34 238657 19 rfl (by decide +kernel)
  have h36 : Checked 237569 1152 529 := appendCheck h35 238689 20 rfl (by decide +kernel)
  have h37 : Checked 237569 1184 547 := appendCheck h36 238721 18 rfl (by decide +kernel)
  have h38 : Checked 237569 1216 564 := appendCheck h37 238753 17 rfl (by decide +kernel)
  have h39 : Checked 237569 1248 593 := appendCheck h38 238785 29 rfl (by decide +kernel)
  have h40 : Checked 237569 1280 610 := appendCheck h39 238817 17 rfl (by decide +kernel)
  have h41 : Checked 237569 1312 630 := appendCheck h40 238849 20 rfl (by decide +kernel)
  have h42 : Checked 237569 1344 648 := appendCheck h41 238881 18 rfl (by decide +kernel)
  have h43 : Checked 237569 1376 665 := appendCheck h42 238913 17 rfl (by decide +kernel)
  have h44 : Checked 237569 1408 682 := appendCheck h43 238945 17 rfl (by decide +kernel)
  have h45 : Checked 237569 1440 703 := appendCheck h44 238977 21 rfl (by decide +kernel)
  have h46 : Checked 237569 1472 722 := appendCheck h45 239009 19 rfl (by decide +kernel)
  have h47 : Checked 237569 1504 736 := appendCheck h46 239041 14 rfl (by decide +kernel)
  have h48 : Checked 237569 1536 750 := appendCheck h47 239073 14 rfl (by decide +kernel)
  have h49 : Checked 237569 1568 769 := appendCheck h48 239105 19 rfl (by decide +kernel)
  have h50 : Checked 237569 1600 786 := appendCheck h49 239137 17 rfl (by decide +kernel)
  have h51 : Checked 237569 1632 803 := appendCheck h50 239169 17 rfl (by decide +kernel)
  have h52 : Checked 237569 1664 820 := appendCheck h51 239201 17 rfl (by decide +kernel)
  have h53 : Checked 237569 1696 841 := appendCheck h52 239233 21 rfl (by decide +kernel)
  have h54 : Checked 237569 1728 861 := appendCheck h53 239265 20 rfl (by decide +kernel)
  have h55 : Checked 237569 1760 879 := appendCheck h54 239297 18 rfl (by decide +kernel)
  have h56 : Checked 237569 1792 893 := appendCheck h55 239329 14 rfl (by decide +kernel)
  have h57 : Checked 237569 1824 908 := appendCheck h56 239361 15 rfl (by decide +kernel)
  have h58 : Checked 237569 1856 922 := appendCheck h57 239393 14 rfl (by decide +kernel)
  have h59 : Checked 237569 1888 935 := appendCheck h58 239425 13 rfl (by decide +kernel)
  have h60 : Checked 237569 1920 950 := appendCheck h59 239457 15 rfl (by decide +kernel)
  have h61 : Checked 237569 1952 967 := appendCheck h60 239489 17 rfl (by decide +kernel)
  have h62 : Checked 237569 1984 984 := appendCheck h61 239521 17 rfl (by decide +kernel)
  have h63 : Checked 237569 2016 1003 := appendCheck h62 239553 19 rfl (by decide +kernel)
  have h64 : Checked 237569 2048 1017 := appendCheck h63 239585 14 rfl (by decide +kernel)
  exact h64

theorem sharp (i j d : Nat)
    (h : valueAt i < 4096 ∧ valueAt j < 4096 ∧
      valueAt i = valueAt j + d) :
    H i = H j + d := by
  rw [(valueAt_ok i h.1).2, (valueAt_ok j h.2.1).2]
  exact h.2.2

theorem sharp_1 : H 239039 = H 239040 + 305 := by
  exact sharp 239039 239040 305 (by decide +kernel)

theorem sharp_2 : H 239039 = H 239038 + 274 := by
  exact sharp 239039 239038 274 (by decide +kernel)

theorem result (r : Nat → Nat → State) (e : r = run) :
    let f := fun n : Nat => (r 500 n).2.1 + (r 500 n).2.2
    let A := fun n : Nat =>
      f (n + 1) ≤ f n + 274 ∧ f n ≤ f (n + 1) + 305
    (∀ n : Nat, 237569 ≤ n → n ≤ 239616 →
      (r 500 n).1 = 1 ∧ (r 500 (n + 1)).1 = 1 ∧ A n) ∧
    f 239039 = f 239040 + 305 ∧
    f 239039 = f 239038 + 274 ∧
    ((List.range 2048).filter
      (fun i => f (237569 + i) == f (237569 + i + 1))).length = 1017 := by
  subst r
  have hv := checked_sound allBlocks (by decide)
  refine ⟨?_, sharp_1, sharp_2, hv.2⟩
  intro n hn hn'
  have hu : n < 239617 := Nat.lt_succ_of_le hn'
  exact hv.1 n hn hu

end CertProof

theorem Conjectures.Collatz.AdjacentWindows0116Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let H := fun n : Nat => (run 500 n).2.1 + (run 500 n).2.2; let A := fun n : Nat => H (n+1) ≤ H n + 274 ∧ H n ≤ H (n+1) + 305; (∀ n : Nat, 237569 ≤ n → n ≤ 239616 → (run 500 n).1 = 1 ∧ (run 500 (n+1)).1 = 1 ∧ A n) ∧ H 239039 = H 239040 + 305 ∧ H 239039 = H 239038 + 274 ∧ ((List.range 2048).filter (fun i => H (237569+i) == H (237569+i+1))).length = 1017) := by
  intro step run
  exact CertProof.result run rfl
