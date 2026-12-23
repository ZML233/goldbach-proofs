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
  (H (n + 1) ≤ H n + 261 ∧ H n ≤ H (n + 1) + 274)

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
  if x < 4096 ∧ y < 4096 ∧ y ≤ x + 261 ∧ x ≤ y + 274 then
    (if x == y then 1 else 0)
  else 4096

noncomputable def pairAt (n : Nat) : Nat :=
  pairCost (valueAt n) (valueAt (n + 1))

theorem pairAt_ok (n : Nat) (h : pairAt n < 4096) :
    Good n ∧ pairAt n = (if H n == H (n + 1) then 1 else 0) := by
  unfold pairAt pairCost at h ⊢
  by_cases hc :
      valueAt n < 4096 ∧ valueAt (n + 1) < 4096 ∧
      valueAt (n + 1) ≤ valueAt n + 261 ∧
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

theorem allBlocks : Checked 184321 2048 955 := by
  have h0 : Checked 184321 0 0 := emptyCheck 184321
  have h1 : Checked 184321 32 13 := appendCheck h0 184321 13 rfl (by decide +kernel)
  have h2 : Checked 184321 64 26 := appendCheck h1 184353 13 rfl (by decide +kernel)
  have h3 : Checked 184321 96 41 := appendCheck h2 184385 15 rfl (by decide +kernel)
  have h4 : Checked 184321 128 53 := appendCheck h3 184417 12 rfl (by decide +kernel)
  have h5 : Checked 184321 160 66 := appendCheck h4 184449 13 rfl (by decide +kernel)
  have h6 : Checked 184321 192 80 := appendCheck h5 184481 14 rfl (by decide +kernel)
  have h7 : Checked 184321 224 98 := appendCheck h6 184513 18 rfl (by decide +kernel)
  have h8 : Checked 184321 256 111 := appendCheck h7 184545 13 rfl (by decide +kernel)
  have h9 : Checked 184321 288 123 := appendCheck h8 184577 12 rfl (by decide +kernel)
  have h10 : Checked 184321 320 140 := appendCheck h9 184609 17 rfl (by decide +kernel)
  have h11 : Checked 184321 352 151 := appendCheck h10 184641 11 rfl (by decide +kernel)
  have h12 : Checked 184321 384 171 := appendCheck h11 184673 20 rfl (by decide +kernel)
  have h13 : Checked 184321 416 185 := appendCheck h12 184705 14 rfl (by decide +kernel)
  have h14 : Checked 184321 448 201 := appendCheck h13 184737 16 rfl (by decide +kernel)
  have h15 : Checked 184321 480 216 := appendCheck h14 184769 15 rfl (by decide +kernel)
  have h16 : Checked 184321 512 227 := appendCheck h15 184801 11 rfl (by decide +kernel)
  have h17 : Checked 184321 544 239 := appendCheck h16 184833 12 rfl (by decide +kernel)
  have h18 : Checked 184321 576 254 := appendCheck h17 184865 15 rfl (by decide +kernel)
  have h19 : Checked 184321 608 269 := appendCheck h18 184897 15 rfl (by decide +kernel)
  have h20 : Checked 184321 640 283 := appendCheck h19 184929 14 rfl (by decide +kernel)
  have h21 : Checked 184321 672 305 := appendCheck h20 184961 22 rfl (by decide +kernel)
  have h22 : Checked 184321 704 318 := appendCheck h21 184993 13 rfl (by decide +kernel)
  have h23 : Checked 184321 736 329 := appendCheck h22 185025 11 rfl (by decide +kernel)
  have h24 : Checked 184321 768 344 := appendCheck h23 185057 15 rfl (by decide +kernel)
  have h25 : Checked 184321 800 357 := appendCheck h24 185089 13 rfl (by decide +kernel)
  have h26 : Checked 184321 832 371 := appendCheck h25 185121 14 rfl (by decide +kernel)
  have h27 : Checked 184321 864 387 := appendCheck h26 185153 16 rfl (by decide +kernel)
  have h28 : Checked 184321 896 404 := appendCheck h27 185185 17 rfl (by decide +kernel)
  have h29 : Checked 184321 928 418 := appendCheck h28 185217 14 rfl (by decide +kernel)
  have h30 : Checked 184321 960 432 := appendCheck h29 185249 14 rfl (by decide +kernel)
  have h31 : Checked 184321 992 445 := appendCheck h30 185281 13 rfl (by decide +kernel)
  have h32 : Checked 184321 1024 460 := appendCheck h31 185313 15 rfl (by decide +kernel)
  have h33 : Checked 184321 1056 471 := appendCheck h32 185345 11 rfl (by decide +kernel)
  have h34 : Checked 184321 1088 484 := appendCheck h33 185377 13 rfl (by decide +kernel)
  have h35 : Checked 184321 1120 500 := appendCheck h34 185409 16 rfl (by decide +kernel)
  have h36 : Checked 184321 1152 517 := appendCheck h35 185441 17 rfl (by decide +kernel)
  have h37 : Checked 184321 1184 533 := appendCheck h36 185473 16 rfl (by decide +kernel)
  have h38 : Checked 184321 1216 548 := appendCheck h37 185505 15 rfl (by decide +kernel)
  have h39 : Checked 184321 1248 561 := appendCheck h38 185537 13 rfl (by decide +kernel)
  have h40 : Checked 184321 1280 578 := appendCheck h39 185569 17 rfl (by decide +kernel)
  have h41 : Checked 184321 1312 592 := appendCheck h40 185601 14 rfl (by decide +kernel)
  have h42 : Checked 184321 1344 609 := appendCheck h41 185633 17 rfl (by decide +kernel)
  have h43 : Checked 184321 1376 625 := appendCheck h42 185665 16 rfl (by decide +kernel)
  have h44 : Checked 184321 1408 647 := appendCheck h43 185697 22 rfl (by decide +kernel)
  have h45 : Checked 184321 1440 658 := appendCheck h44 185729 11 rfl (by decide +kernel)
  have h46 : Checked 184321 1472 675 := appendCheck h45 185761 17 rfl (by decide +kernel)
  have h47 : Checked 184321 1504 693 := appendCheck h46 185793 18 rfl (by decide +kernel)
  have h48 : Checked 184321 1536 705 := appendCheck h47 185825 12 rfl (by decide +kernel)
  have h49 : Checked 184321 1568 718 := appendCheck h48 185857 13 rfl (by decide +kernel)
  have h50 : Checked 184321 1600 735 := appendCheck h49 185889 17 rfl (by decide +kernel)
  have h51 : Checked 184321 1632 749 := appendCheck h50 185921 14 rfl (by decide +kernel)
  have h52 : Checked 184321 1664 762 := appendCheck h51 185953 13 rfl (by decide +kernel)
  have h53 : Checked 184321 1696 776 := appendCheck h52 185985 14 rfl (by decide +kernel)
  have h54 : Checked 184321 1728 795 := appendCheck h53 186017 19 rfl (by decide +kernel)
  have h55 : Checked 184321 1760 810 := appendCheck h54 186049 15 rfl (by decide +kernel)
  have h56 : Checked 184321 1792 827 := appendCheck h55 186081 17 rfl (by decide +kernel)
  have h57 : Checked 184321 1824 840 := appendCheck h56 186113 13 rfl (by decide +kernel)
  have h58 : Checked 184321 1856 860 := appendCheck h57 186145 20 rfl (by decide +kernel)
  have h59 : Checked 184321 1888 877 := appendCheck h58 186177 17 rfl (by decide +kernel)
  have h60 : Checked 184321 1920 893 := appendCheck h59 186209 16 rfl (by decide +kernel)
  have h61 : Checked 184321 1952 910 := appendCheck h60 186241 17 rfl (by decide +kernel)
  have h62 : Checked 184321 1984 924 := appendCheck h61 186273 14 rfl (by decide +kernel)
  have h63 : Checked 184321 2016 938 := appendCheck h62 186305 14 rfl (by decide +kernel)
  have h64 : Checked 184321 2048 955 := appendCheck h63 186337 17 rfl (by decide +kernel)
  exact h64

theorem sharp (i j d : Nat)
    (h : valueAt i < 4096 ∧ valueAt j < 4096 ∧
      valueAt i = valueAt j + d) :
    H i = H j + d := by
  rw [(valueAt_ok i h.1).2, (valueAt_ok j h.2.1).2]
  exact h.2.2

theorem sharp_1 : H 185087 = H 185088 + 274 := by
  exact sharp 185087 185088 274 (by decide +kernel)

theorem sharp_2 : H 185985 = H 185984 + 261 := by
  exact sharp 185985 185984 261 (by decide +kernel)

theorem result (r : Nat → Nat → State) (e : r = run) :
    let f := fun n : Nat => (r 500 n).2.1 + (r 500 n).2.2
    let A := fun n : Nat =>
      f (n + 1) ≤ f n + 261 ∧ f n ≤ f (n + 1) + 274
    (∀ n : Nat, 184321 ≤ n → n ≤ 186368 →
      (r 500 n).1 = 1 ∧ (r 500 (n + 1)).1 = 1 ∧ A n) ∧
    f 185087 = f 185088 + 274 ∧
    f 185985 = f 185984 + 261 ∧
    ((List.range 2048).filter
      (fun i => f (184321 + i) == f (184321 + i + 1))).length = 955 := by
  subst r
  have hv := checked_sound allBlocks (by decide)
  refine ⟨?_, sharp_1, sharp_2, hv.2⟩
  intro n hn hn'
  have hu : n < 186369 := Nat.lt_succ_of_le hn'
  exact hv.1 n hn hu

end CertProof

theorem Conjectures.Collatz.AdjacentWindows0090Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let H := fun n : Nat => (run 500 n).2.1 + (run 500 n).2.2; let A := fun n : Nat => H (n+1) ≤ H n + 261 ∧ H n ≤ H (n+1) + 274; (∀ n : Nat, 184321 ≤ n → n ≤ 186368 → (run 500 n).1 = 1 ∧ (run 500 (n+1)).1 = 1 ∧ A n) ∧ H 185087 = H 185088 + 274 ∧ H 185985 = H 185984 + 261 ∧ ((List.range 2048).filter (fun i => H (184321+i) == H (184321+i+1))).length = 955) := by
  intro step run
  exact CertProof.result run rfl
