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
  (H (n + 1) ≤ H n + 256 ∧ H n ≤ H (n + 1) + 318)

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
  if x < 1024 ∧ y < 1024 ∧ y ≤ x + 256 ∧ x ≤ y + 318 then
    (if x == y then 1 else 0)
  else 1024

noncomputable def pairAt (n : Nat) : Nat :=
  pairCost (valueAt n) (valueAt (n + 1))

theorem pairAt_ok (n : Nat) (h : pairAt n < 1024) :
    Good n ∧ pairAt n = (if H n == H (n + 1) then 1 else 0) := by
  unfold pairAt pairCost at h ⊢
  by_cases hc :
      valueAt n < 1024 ∧ valueAt (n + 1) < 1024 ∧
      valueAt (n + 1) ≤ valueAt n + 256 ∧
      valueAt n ≤ valueAt (n + 1) + 318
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

theorem allBlocks : Checked 284673 2048 988 := by
  have h0 : Checked 284673 0 0 := emptyCheck 284673
  have h1 : Checked 284673 32 16 := appendCheck h0 284673 16 rfl (by decide +kernel)
  have h2 : Checked 284673 64 29 := appendCheck h1 284705 13 rfl (by decide +kernel)
  have h3 : Checked 284673 96 41 := appendCheck h2 284737 12 rfl (by decide +kernel)
  have h4 : Checked 284673 128 53 := appendCheck h3 284769 12 rfl (by decide +kernel)
  have h5 : Checked 284673 160 69 := appendCheck h4 284801 16 rfl (by decide +kernel)
  have h6 : Checked 284673 192 82 := appendCheck h5 284833 13 rfl (by decide +kernel)
  have h7 : Checked 284673 224 100 := appendCheck h6 284865 18 rfl (by decide +kernel)
  have h8 : Checked 284673 256 116 := appendCheck h7 284897 16 rfl (by decide +kernel)
  have h9 : Checked 284673 288 128 := appendCheck h8 284929 12 rfl (by decide +kernel)
  have h10 : Checked 284673 320 144 := appendCheck h9 284961 16 rfl (by decide +kernel)
  have h11 : Checked 284673 352 157 := appendCheck h10 284993 13 rfl (by decide +kernel)
  have h12 : Checked 284673 384 175 := appendCheck h11 285025 18 rfl (by decide +kernel)
  have h13 : Checked 284673 416 195 := appendCheck h12 285057 20 rfl (by decide +kernel)
  have h14 : Checked 284673 448 215 := appendCheck h13 285089 20 rfl (by decide +kernel)
  have h15 : Checked 284673 480 231 := appendCheck h14 285121 16 rfl (by decide +kernel)
  have h16 : Checked 284673 512 244 := appendCheck h15 285153 13 rfl (by decide +kernel)
  have h17 : Checked 284673 544 259 := appendCheck h16 285185 15 rfl (by decide +kernel)
  have h18 : Checked 284673 576 272 := appendCheck h17 285217 13 rfl (by decide +kernel)
  have h19 : Checked 284673 608 287 := appendCheck h18 285249 15 rfl (by decide +kernel)
  have h20 : Checked 284673 640 302 := appendCheck h19 285281 15 rfl (by decide +kernel)
  have h21 : Checked 284673 672 321 := appendCheck h20 285313 19 rfl (by decide +kernel)
  have h22 : Checked 284673 704 338 := appendCheck h21 285345 17 rfl (by decide +kernel)
  have h23 : Checked 284673 736 351 := appendCheck h22 285377 13 rfl (by decide +kernel)
  have h24 : Checked 284673 768 363 := appendCheck h23 285409 12 rfl (by decide +kernel)
  have h25 : Checked 284673 800 375 := appendCheck h24 285441 12 rfl (by decide +kernel)
  have h26 : Checked 284673 832 391 := appendCheck h25 285473 16 rfl (by decide +kernel)
  have h27 : Checked 284673 864 408 := appendCheck h26 285505 17 rfl (by decide +kernel)
  have h28 : Checked 284673 896 426 := appendCheck h27 285537 18 rfl (by decide +kernel)
  have h29 : Checked 284673 928 440 := appendCheck h28 285569 14 rfl (by decide +kernel)
  have h30 : Checked 284673 960 463 := appendCheck h29 285601 23 rfl (by decide +kernel)
  have h31 : Checked 284673 992 475 := appendCheck h30 285633 12 rfl (by decide +kernel)
  have h32 : Checked 284673 1024 488 := appendCheck h31 285665 13 rfl (by decide +kernel)
  have h33 : Checked 284673 1056 501 := appendCheck h32 285697 13 rfl (by decide +kernel)
  have h34 : Checked 284673 1088 514 := appendCheck h33 285729 13 rfl (by decide +kernel)
  have h35 : Checked 284673 1120 530 := appendCheck h34 285761 16 rfl (by decide +kernel)
  have h36 : Checked 284673 1152 543 := appendCheck h35 285793 13 rfl (by decide +kernel)
  have h37 : Checked 284673 1184 559 := appendCheck h36 285825 16 rfl (by decide +kernel)
  have h38 : Checked 284673 1216 571 := appendCheck h37 285857 12 rfl (by decide +kernel)
  have h39 : Checked 284673 1248 592 := appendCheck h38 285889 21 rfl (by decide +kernel)
  have h40 : Checked 284673 1280 608 := appendCheck h39 285921 16 rfl (by decide +kernel)
  have h41 : Checked 284673 1312 623 := appendCheck h40 285953 15 rfl (by decide +kernel)
  have h42 : Checked 284673 1344 638 := appendCheck h41 285985 15 rfl (by decide +kernel)
  have h43 : Checked 284673 1376 654 := appendCheck h42 286017 16 rfl (by decide +kernel)
  have h44 : Checked 284673 1408 672 := appendCheck h43 286049 18 rfl (by decide +kernel)
  have h45 : Checked 284673 1440 686 := appendCheck h44 286081 14 rfl (by decide +kernel)
  have h46 : Checked 284673 1472 704 := appendCheck h45 286113 18 rfl (by decide +kernel)
  have h47 : Checked 284673 1504 720 := appendCheck h46 286145 16 rfl (by decide +kernel)
  have h48 : Checked 284673 1536 733 := appendCheck h47 286177 13 rfl (by decide +kernel)
  have h49 : Checked 284673 1568 744 := appendCheck h48 286209 11 rfl (by decide +kernel)
  have h50 : Checked 284673 1600 763 := appendCheck h49 286241 19 rfl (by decide +kernel)
  have h51 : Checked 284673 1632 779 := appendCheck h50 286273 16 rfl (by decide +kernel)
  have h52 : Checked 284673 1664 796 := appendCheck h51 286305 17 rfl (by decide +kernel)
  have h53 : Checked 284673 1696 812 := appendCheck h52 286337 16 rfl (by decide +kernel)
  have h54 : Checked 284673 1728 828 := appendCheck h53 286369 16 rfl (by decide +kernel)
  have h55 : Checked 284673 1760 846 := appendCheck h54 286401 18 rfl (by decide +kernel)
  have h56 : Checked 284673 1792 858 := appendCheck h55 286433 12 rfl (by decide +kernel)
  have h57 : Checked 284673 1824 876 := appendCheck h56 286465 18 rfl (by decide +kernel)
  have h58 : Checked 284673 1856 894 := appendCheck h57 286497 18 rfl (by decide +kernel)
  have h59 : Checked 284673 1888 908 := appendCheck h58 286529 14 rfl (by decide +kernel)
  have h60 : Checked 284673 1920 930 := appendCheck h59 286561 22 rfl (by decide +kernel)
  have h61 : Checked 284673 1952 943 := appendCheck h60 286593 13 rfl (by decide +kernel)
  have h62 : Checked 284673 1984 963 := appendCheck h61 286625 20 rfl (by decide +kernel)
  have h63 : Checked 284673 2016 975 := appendCheck h62 286657 12 rfl (by decide +kernel)
  have h64 : Checked 284673 2048 988 := appendCheck h63 286689 13 rfl (by decide +kernel)
  exact h64

theorem sharp (i j d : Nat)
    (h : valueAt i < 1024 ∧ valueAt j < 1024 ∧
      valueAt i = valueAt j + d) :
    H i = H j + d := by
  rw [(valueAt_ok i h.1).2, (valueAt_ok j h.2.1).2]
  exact h.2.2

theorem sharp_1 : H 284783 = H 284784 + 318 := by
  exact sharp 284783 284784 318 (by decide +kernel)

theorem sharp_2 : H 284790 = H 284789 + 256 := by
  exact sharp 284790 284789 256 (by decide +kernel)

theorem result (r : Nat → Nat → State) (e : r = run) :
    let f := fun n : Nat => (r 500 n).2.1 + (r 500 n).2.2
    let A := fun n : Nat =>
      f (n + 1) ≤ f n + 256 ∧ f n ≤ f (n + 1) + 318
    (∀ n : Nat, 284673 ≤ n → n ≤ 286720 →
      (r 500 n).1 = 1 ∧ (r 500 (n + 1)).1 = 1 ∧ A n) ∧
    f 284783 = f 284784 + 318 ∧
    f 284790 = f 284789 + 256 ∧
    ((List.range 2048).filter
      (fun i => f (284673 + i) == f (284673 + i + 1))).length = 988 := by
  subst r
  have hv := checked_sound allBlocks (by decide)
  refine ⟨?_, sharp_1, sharp_2, hv.2⟩
  intro n hn hn'
  have hu : n < 286721 := Nat.lt_succ_of_le hn'
  exact hv.1 n hn hu

end CertProof

theorem Conjectures.Collatz.AdjacentWindows0139Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let H := fun n : Nat => (run 500 n).2.1 + (run 500 n).2.2; let A := fun n : Nat => H (n+1) ≤ H n + 256 ∧ H n ≤ H (n+1) + 318; (∀ n : Nat, 284673 ≤ n → n ≤ 286720 → (run 500 n).1 = 1 ∧ (run 500 (n+1)).1 = 1 ∧ A n) ∧ H 284783 = H 284784 + 318 ∧ H 284790 = H 284789 + 256 ∧ ((List.range 2048).filter (fun i => H (284673+i) == H (284673+i+1))).length = 988) := by
  intro step run
  exact CertProof.result run rfl
