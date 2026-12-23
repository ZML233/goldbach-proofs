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
  (H (n + 1) ≤ H n + 274 ∧ H n ≤ H (n + 1) + 287)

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
  if x < 4096 ∧ y < 4096 ∧ y ≤ x + 274 ∧ x ≤ y + 287 then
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

theorem allBlocks : Checked 94209 2048 960 := by
  have h0 : Checked 94209 0 0 := emptyCheck 94209
  have h1 : Checked 94209 32 16 := appendCheck h0 94209 16 rfl (by decide +kernel)
  have h2 : Checked 94209 64 32 := appendCheck h1 94241 16 rfl (by decide +kernel)
  have h3 : Checked 94209 96 52 := appendCheck h2 94273 20 rfl (by decide +kernel)
  have h4 : Checked 94209 128 71 := appendCheck h3 94305 19 rfl (by decide +kernel)
  have h5 : Checked 94209 160 86 := appendCheck h4 94337 15 rfl (by decide +kernel)
  have h6 : Checked 94209 192 99 := appendCheck h5 94369 13 rfl (by decide +kernel)
  have h7 : Checked 94209 224 118 := appendCheck h6 94401 19 rfl (by decide +kernel)
  have h8 : Checked 94209 256 131 := appendCheck h7 94433 13 rfl (by decide +kernel)
  have h9 : Checked 94209 288 146 := appendCheck h8 94465 15 rfl (by decide +kernel)
  have h10 : Checked 94209 320 162 := appendCheck h9 94497 16 rfl (by decide +kernel)
  have h11 : Checked 94209 352 174 := appendCheck h10 94529 12 rfl (by decide +kernel)
  have h12 : Checked 94209 384 189 := appendCheck h11 94561 15 rfl (by decide +kernel)
  have h13 : Checked 94209 416 206 := appendCheck h12 94593 17 rfl (by decide +kernel)
  have h14 : Checked 94209 448 219 := appendCheck h13 94625 13 rfl (by decide +kernel)
  have h15 : Checked 94209 480 233 := appendCheck h14 94657 14 rfl (by decide +kernel)
  have h16 : Checked 94209 512 251 := appendCheck h15 94689 18 rfl (by decide +kernel)
  have h17 : Checked 94209 544 262 := appendCheck h16 94721 11 rfl (by decide +kernel)
  have h18 : Checked 94209 576 276 := appendCheck h17 94753 14 rfl (by decide +kernel)
  have h19 : Checked 94209 608 290 := appendCheck h18 94785 14 rfl (by decide +kernel)
  have h20 : Checked 94209 640 303 := appendCheck h19 94817 13 rfl (by decide +kernel)
  have h21 : Checked 94209 672 318 := appendCheck h20 94849 15 rfl (by decide +kernel)
  have h22 : Checked 94209 704 331 := appendCheck h21 94881 13 rfl (by decide +kernel)
  have h23 : Checked 94209 736 346 := appendCheck h22 94913 15 rfl (by decide +kernel)
  have h24 : Checked 94209 768 358 := appendCheck h23 94945 12 rfl (by decide +kernel)
  have h25 : Checked 94209 800 372 := appendCheck h24 94977 14 rfl (by decide +kernel)
  have h26 : Checked 94209 832 389 := appendCheck h25 95009 17 rfl (by decide +kernel)
  have h27 : Checked 94209 864 406 := appendCheck h26 95041 17 rfl (by decide +kernel)
  have h28 : Checked 94209 896 421 := appendCheck h27 95073 15 rfl (by decide +kernel)
  have h29 : Checked 94209 928 439 := appendCheck h28 95105 18 rfl (by decide +kernel)
  have h30 : Checked 94209 960 454 := appendCheck h29 95137 15 rfl (by decide +kernel)
  have h31 : Checked 94209 992 470 := appendCheck h30 95169 16 rfl (by decide +kernel)
  have h32 : Checked 94209 1024 484 := appendCheck h31 95201 14 rfl (by decide +kernel)
  have h33 : Checked 94209 1056 498 := appendCheck h32 95233 14 rfl (by decide +kernel)
  have h34 : Checked 94209 1088 511 := appendCheck h33 95265 13 rfl (by decide +kernel)
  have h35 : Checked 94209 1120 523 := appendCheck h34 95297 12 rfl (by decide +kernel)
  have h36 : Checked 94209 1152 541 := appendCheck h35 95329 18 rfl (by decide +kernel)
  have h37 : Checked 94209 1184 555 := appendCheck h36 95361 14 rfl (by decide +kernel)
  have h38 : Checked 94209 1216 568 := appendCheck h37 95393 13 rfl (by decide +kernel)
  have h39 : Checked 94209 1248 583 := appendCheck h38 95425 15 rfl (by decide +kernel)
  have h40 : Checked 94209 1280 597 := appendCheck h39 95457 14 rfl (by decide +kernel)
  have h41 : Checked 94209 1312 610 := appendCheck h40 95489 13 rfl (by decide +kernel)
  have h42 : Checked 94209 1344 626 := appendCheck h41 95521 16 rfl (by decide +kernel)
  have h43 : Checked 94209 1376 640 := appendCheck h42 95553 14 rfl (by decide +kernel)
  have h44 : Checked 94209 1408 656 := appendCheck h43 95585 16 rfl (by decide +kernel)
  have h45 : Checked 94209 1440 671 := appendCheck h44 95617 15 rfl (by decide +kernel)
  have h46 : Checked 94209 1472 683 := appendCheck h45 95649 12 rfl (by decide +kernel)
  have h47 : Checked 94209 1504 701 := appendCheck h46 95681 18 rfl (by decide +kernel)
  have h48 : Checked 94209 1536 712 := appendCheck h47 95713 11 rfl (by decide +kernel)
  have h49 : Checked 94209 1568 730 := appendCheck h48 95745 18 rfl (by decide +kernel)
  have h50 : Checked 94209 1600 744 := appendCheck h49 95777 14 rfl (by decide +kernel)
  have h51 : Checked 94209 1632 759 := appendCheck h50 95809 15 rfl (by decide +kernel)
  have h52 : Checked 94209 1664 777 := appendCheck h51 95841 18 rfl (by decide +kernel)
  have h53 : Checked 94209 1696 791 := appendCheck h52 95873 14 rfl (by decide +kernel)
  have h54 : Checked 94209 1728 806 := appendCheck h53 95905 15 rfl (by decide +kernel)
  have h55 : Checked 94209 1760 819 := appendCheck h54 95937 13 rfl (by decide +kernel)
  have h56 : Checked 94209 1792 834 := appendCheck h55 95969 15 rfl (by decide +kernel)
  have h57 : Checked 94209 1824 846 := appendCheck h56 96001 12 rfl (by decide +kernel)
  have h58 : Checked 94209 1856 864 := appendCheck h57 96033 18 rfl (by decide +kernel)
  have h59 : Checked 94209 1888 878 := appendCheck h58 96065 14 rfl (by decide +kernel)
  have h60 : Checked 94209 1920 894 := appendCheck h59 96097 16 rfl (by decide +kernel)
  have h61 : Checked 94209 1952 913 := appendCheck h60 96129 19 rfl (by decide +kernel)
  have h62 : Checked 94209 1984 930 := appendCheck h61 96161 17 rfl (by decide +kernel)
  have h63 : Checked 94209 2016 947 := appendCheck h62 96193 17 rfl (by decide +kernel)
  have h64 : Checked 94209 2048 960 := appendCheck h63 96225 13 rfl (by decide +kernel)
  exact h64

theorem sharp (i j d : Nat)
    (h : valueAt i < 4096 ∧ valueAt j < 4096 ∧
      valueAt i = valueAt j + d) :
    H i = H j + d := by
  rw [(valueAt_ok i h.1).2, (valueAt_ok j h.2.1).2]
  exact h.2.2

theorem sharp_1 : H 94659 = H 94660 + 287 := by
  exact sharp 94659 94660 287 (by decide +kernel)

theorem sharp_2 : H 95081 = H 95080 + 274 := by
  exact sharp 95081 95080 274 (by decide +kernel)

theorem result (r : Nat → Nat → State) (e : r = run) :
    let f := fun n : Nat => (r 500 n).2.1 + (r 500 n).2.2
    let A := fun n : Nat =>
      f (n + 1) ≤ f n + 274 ∧ f n ≤ f (n + 1) + 287
    (∀ n : Nat, 94209 ≤ n → n ≤ 96256 →
      (r 500 n).1 = 1 ∧ (r 500 (n + 1)).1 = 1 ∧ A n) ∧
    f 94659 = f 94660 + 287 ∧
    f 95081 = f 95080 + 274 ∧
    ((List.range 2048).filter
      (fun i => f (94209 + i) == f (94209 + i + 1))).length = 960 := by
  subst r
  have hv := checked_sound allBlocks (by decide)
  refine ⟨?_, sharp_1, sharp_2, hv.2⟩
  intro n hn hn'
  have hu : n < 96257 := Nat.lt_succ_of_le hn'
  exact hv.1 n hn hu

end CertProof

theorem Conjectures.Collatz.AdjacentWindows0046Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let H := fun n : Nat => (run 500 n).2.1 + (run 500 n).2.2; let A := fun n : Nat => H (n+1) ≤ H n + 274 ∧ H n ≤ H (n+1) + 287; (∀ n : Nat, 94209 ≤ n → n ≤ 96256 → (run 500 n).1 = 1 ∧ (run 500 (n+1)).1 = 1 ∧ A n) ∧ H 94659 = H 94660 + 287 ∧ H 95081 = H 95080 + 274 ∧ ((List.range 2048).filter (fun i => H (94209+i) == H (94209+i+1))).length = 960) := by
  intro step run
  exact CertProof.result run rfl
