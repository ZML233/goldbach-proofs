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
  (H (n + 1) ≤ H n + 230 ∧ H n ≤ H (n + 1) + 256)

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
  if x < 4096 ∧ y < 4096 ∧ y ≤ x + 230 ∧ x ≤ y + 256 then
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

theorem allBlocks : Checked 112641 2048 989 := by
  have h0 : Checked 112641 0 0 := emptyCheck 112641
  have h1 : Checked 112641 32 16 := appendCheck h0 112641 16 rfl (by decide +kernel)
  have h2 : Checked 112641 64 35 := appendCheck h1 112673 19 rfl (by decide +kernel)
  have h3 : Checked 112641 96 53 := appendCheck h2 112705 18 rfl (by decide +kernel)
  have h4 : Checked 112641 128 69 := appendCheck h3 112737 16 rfl (by decide +kernel)
  have h5 : Checked 112641 160 83 := appendCheck h4 112769 14 rfl (by decide +kernel)
  have h6 : Checked 112641 192 96 := appendCheck h5 112801 13 rfl (by decide +kernel)
  have h7 : Checked 112641 224 112 := appendCheck h6 112833 16 rfl (by decide +kernel)
  have h8 : Checked 112641 256 129 := appendCheck h7 112865 17 rfl (by decide +kernel)
  have h9 : Checked 112641 288 139 := appendCheck h8 112897 10 rfl (by decide +kernel)
  have h10 : Checked 112641 320 153 := appendCheck h9 112929 14 rfl (by decide +kernel)
  have h11 : Checked 112641 352 168 := appendCheck h10 112961 15 rfl (by decide +kernel)
  have h12 : Checked 112641 384 182 := appendCheck h11 112993 14 rfl (by decide +kernel)
  have h13 : Checked 112641 416 197 := appendCheck h12 113025 15 rfl (by decide +kernel)
  have h14 : Checked 112641 448 215 := appendCheck h13 113057 18 rfl (by decide +kernel)
  have h15 : Checked 112641 480 230 := appendCheck h14 113089 15 rfl (by decide +kernel)
  have h16 : Checked 112641 512 243 := appendCheck h15 113121 13 rfl (by decide +kernel)
  have h17 : Checked 112641 544 258 := appendCheck h16 113153 15 rfl (by decide +kernel)
  have h18 : Checked 112641 576 274 := appendCheck h17 113185 16 rfl (by decide +kernel)
  have h19 : Checked 112641 608 291 := appendCheck h18 113217 17 rfl (by decide +kernel)
  have h20 : Checked 112641 640 303 := appendCheck h19 113249 12 rfl (by decide +kernel)
  have h21 : Checked 112641 672 322 := appendCheck h20 113281 19 rfl (by decide +kernel)
  have h22 : Checked 112641 704 339 := appendCheck h21 113313 17 rfl (by decide +kernel)
  have h23 : Checked 112641 736 354 := appendCheck h22 113345 15 rfl (by decide +kernel)
  have h24 : Checked 112641 768 365 := appendCheck h23 113377 11 rfl (by decide +kernel)
  have h25 : Checked 112641 800 378 := appendCheck h24 113409 13 rfl (by decide +kernel)
  have h26 : Checked 112641 832 395 := appendCheck h25 113441 17 rfl (by decide +kernel)
  have h27 : Checked 112641 864 413 := appendCheck h26 113473 18 rfl (by decide +kernel)
  have h28 : Checked 112641 896 429 := appendCheck h27 113505 16 rfl (by decide +kernel)
  have h29 : Checked 112641 928 445 := appendCheck h28 113537 16 rfl (by decide +kernel)
  have h30 : Checked 112641 960 460 := appendCheck h29 113569 15 rfl (by decide +kernel)
  have h31 : Checked 112641 992 479 := appendCheck h30 113601 19 rfl (by decide +kernel)
  have h32 : Checked 112641 1024 492 := appendCheck h31 113633 13 rfl (by decide +kernel)
  have h33 : Checked 112641 1056 504 := appendCheck h32 113665 12 rfl (by decide +kernel)
  have h34 : Checked 112641 1088 519 := appendCheck h33 113697 15 rfl (by decide +kernel)
  have h35 : Checked 112641 1120 536 := appendCheck h34 113729 17 rfl (by decide +kernel)
  have h36 : Checked 112641 1152 552 := appendCheck h35 113761 16 rfl (by decide +kernel)
  have h37 : Checked 112641 1184 567 := appendCheck h36 113793 15 rfl (by decide +kernel)
  have h38 : Checked 112641 1216 579 := appendCheck h37 113825 12 rfl (by decide +kernel)
  have h39 : Checked 112641 1248 596 := appendCheck h38 113857 17 rfl (by decide +kernel)
  have h40 : Checked 112641 1280 615 := appendCheck h39 113889 19 rfl (by decide +kernel)
  have h41 : Checked 112641 1312 627 := appendCheck h40 113921 12 rfl (by decide +kernel)
  have h42 : Checked 112641 1344 641 := appendCheck h41 113953 14 rfl (by decide +kernel)
  have h43 : Checked 112641 1376 653 := appendCheck h42 113985 12 rfl (by decide +kernel)
  have h44 : Checked 112641 1408 670 := appendCheck h43 114017 17 rfl (by decide +kernel)
  have h45 : Checked 112641 1440 682 := appendCheck h44 114049 12 rfl (by decide +kernel)
  have h46 : Checked 112641 1472 698 := appendCheck h45 114081 16 rfl (by decide +kernel)
  have h47 : Checked 112641 1504 713 := appendCheck h46 114113 15 rfl (by decide +kernel)
  have h48 : Checked 112641 1536 736 := appendCheck h47 114145 23 rfl (by decide +kernel)
  have h49 : Checked 112641 1568 748 := appendCheck h48 114177 12 rfl (by decide +kernel)
  have h50 : Checked 112641 1600 763 := appendCheck h49 114209 15 rfl (by decide +kernel)
  have h51 : Checked 112641 1632 779 := appendCheck h50 114241 16 rfl (by decide +kernel)
  have h52 : Checked 112641 1664 794 := appendCheck h51 114273 15 rfl (by decide +kernel)
  have h53 : Checked 112641 1696 808 := appendCheck h52 114305 14 rfl (by decide +kernel)
  have h54 : Checked 112641 1728 826 := appendCheck h53 114337 18 rfl (by decide +kernel)
  have h55 : Checked 112641 1760 842 := appendCheck h54 114369 16 rfl (by decide +kernel)
  have h56 : Checked 112641 1792 857 := appendCheck h55 114401 15 rfl (by decide +kernel)
  have h57 : Checked 112641 1824 876 := appendCheck h56 114433 19 rfl (by decide +kernel)
  have h58 : Checked 112641 1856 898 := appendCheck h57 114465 22 rfl (by decide +kernel)
  have h59 : Checked 112641 1888 914 := appendCheck h58 114497 16 rfl (by decide +kernel)
  have h60 : Checked 112641 1920 930 := appendCheck h59 114529 16 rfl (by decide +kernel)
  have h61 : Checked 112641 1952 941 := appendCheck h60 114561 11 rfl (by decide +kernel)
  have h62 : Checked 112641 1984 956 := appendCheck h61 114593 15 rfl (by decide +kernel)
  have h63 : Checked 112641 2016 973 := appendCheck h62 114625 17 rfl (by decide +kernel)
  have h64 : Checked 112641 2048 989 := appendCheck h63 114657 16 rfl (by decide +kernel)
  exact h64

theorem sharp (i j d : Nat)
    (h : valueAt i < 4096 ∧ valueAt j < 4096 ∧
      valueAt i = valueAt j + d) :
    H i = H j + d := by
  rw [(valueAt_ok i h.1).2, (valueAt_ok j h.2.1).2]
  exact h.2.2

theorem sharp_1 : H 112975 = H 112976 + 256 := by
  exact sharp 112975 112976 256 (by decide +kernel)

theorem sharp_2 : H 112665 = H 112664 + 230 := by
  exact sharp 112665 112664 230 (by decide +kernel)

theorem result (r : Nat → Nat → State) (e : r = run) :
    let f := fun n : Nat => (r 500 n).2.1 + (r 500 n).2.2
    let A := fun n : Nat =>
      f (n + 1) ≤ f n + 230 ∧ f n ≤ f (n + 1) + 256
    (∀ n : Nat, 112641 ≤ n → n ≤ 114688 →
      (r 500 n).1 = 1 ∧ (r 500 (n + 1)).1 = 1 ∧ A n) ∧
    f 112975 = f 112976 + 256 ∧
    f 112665 = f 112664 + 230 ∧
    ((List.range 2048).filter
      (fun i => f (112641 + i) == f (112641 + i + 1))).length = 989 := by
  subst r
  have hv := checked_sound allBlocks (by decide)
  refine ⟨?_, sharp_1, sharp_2, hv.2⟩
  intro n hn hn'
  have hu : n < 114689 := Nat.lt_succ_of_le hn'
  exact hv.1 n hn hu

end CertProof

theorem Conjectures.Collatz.AdjacentWindows0055Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let H := fun n : Nat => (run 500 n).2.1 + (run 500 n).2.2; let A := fun n : Nat => H (n+1) ≤ H n + 230 ∧ H n ≤ H (n+1) + 256; (∀ n : Nat, 112641 ≤ n → n ≤ 114688 → (run 500 n).1 = 1 ∧ (run 500 (n+1)).1 = 1 ∧ A n) ∧ H 112975 = H 112976 + 256 ∧ H 112665 = H 112664 + 230 ∧ ((List.range 2048).filter (fun i => H (112641+i) == H (112641+i+1))).length = 989) := by
  intro step run
  exact CertProof.result run rfl
