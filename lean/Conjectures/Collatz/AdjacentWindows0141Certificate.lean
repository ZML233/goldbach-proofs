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
  (H (n + 1) ≤ H n + 292 ∧ H n ≤ H (n + 1) + 295)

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
  if x < 1024 ∧ y < 1024 ∧ y ≤ x + 292 ∧ x ≤ y + 295 then
    (if x == y then 1 else 0)
  else 1024

noncomputable def pairAt (n : Nat) : Nat :=
  pairCost (valueAt n) (valueAt (n + 1))

theorem pairAt_ok (n : Nat) (h : pairAt n < 1024) :
    Good n ∧ pairAt n = (if H n == H (n + 1) then 1 else 0) := by
  unfold pairAt pairCost at h ⊢
  by_cases hc :
      valueAt n < 1024 ∧ valueAt (n + 1) < 1024 ∧
      valueAt (n + 1) ≤ valueAt n + 292 ∧
      valueAt n ≤ valueAt (n + 1) + 295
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

theorem allBlocks : Checked 288769 2048 977 := by
  have h0 : Checked 288769 0 0 := emptyCheck 288769
  have h1 : Checked 288769 32 20 := appendCheck h0 288769 20 rfl (by decide +kernel)
  have h2 : Checked 288769 64 33 := appendCheck h1 288801 13 rfl (by decide +kernel)
  have h3 : Checked 288769 96 47 := appendCheck h2 288833 14 rfl (by decide +kernel)
  have h4 : Checked 288769 128 61 := appendCheck h3 288865 14 rfl (by decide +kernel)
  have h5 : Checked 288769 160 73 := appendCheck h4 288897 12 rfl (by decide +kernel)
  have h6 : Checked 288769 192 92 := appendCheck h5 288929 19 rfl (by decide +kernel)
  have h7 : Checked 288769 224 115 := appendCheck h6 288961 23 rfl (by decide +kernel)
  have h8 : Checked 288769 256 132 := appendCheck h7 288993 17 rfl (by decide +kernel)
  have h9 : Checked 288769 288 144 := appendCheck h8 289025 12 rfl (by decide +kernel)
  have h10 : Checked 288769 320 163 := appendCheck h9 289057 19 rfl (by decide +kernel)
  have h11 : Checked 288769 352 176 := appendCheck h10 289089 13 rfl (by decide +kernel)
  have h12 : Checked 288769 384 191 := appendCheck h11 289121 15 rfl (by decide +kernel)
  have h13 : Checked 288769 416 213 := appendCheck h12 289153 22 rfl (by decide +kernel)
  have h14 : Checked 288769 448 227 := appendCheck h13 289185 14 rfl (by decide +kernel)
  have h15 : Checked 288769 480 243 := appendCheck h14 289217 16 rfl (by decide +kernel)
  have h16 : Checked 288769 512 260 := appendCheck h15 289249 17 rfl (by decide +kernel)
  have h17 : Checked 288769 544 270 := appendCheck h16 289281 10 rfl (by decide +kernel)
  have h18 : Checked 288769 576 289 := appendCheck h17 289313 19 rfl (by decide +kernel)
  have h19 : Checked 288769 608 306 := appendCheck h18 289345 17 rfl (by decide +kernel)
  have h20 : Checked 288769 640 320 := appendCheck h19 289377 14 rfl (by decide +kernel)
  have h21 : Checked 288769 672 335 := appendCheck h20 289409 15 rfl (by decide +kernel)
  have h22 : Checked 288769 704 347 := appendCheck h21 289441 12 rfl (by decide +kernel)
  have h23 : Checked 288769 736 358 := appendCheck h22 289473 11 rfl (by decide +kernel)
  have h24 : Checked 288769 768 372 := appendCheck h23 289505 14 rfl (by decide +kernel)
  have h25 : Checked 288769 800 383 := appendCheck h24 289537 11 rfl (by decide +kernel)
  have h26 : Checked 288769 832 398 := appendCheck h25 289569 15 rfl (by decide +kernel)
  have h27 : Checked 288769 864 418 := appendCheck h26 289601 20 rfl (by decide +kernel)
  have h28 : Checked 288769 896 432 := appendCheck h27 289633 14 rfl (by decide +kernel)
  have h29 : Checked 288769 928 449 := appendCheck h28 289665 17 rfl (by decide +kernel)
  have h30 : Checked 288769 960 466 := appendCheck h29 289697 17 rfl (by decide +kernel)
  have h31 : Checked 288769 992 482 := appendCheck h30 289729 16 rfl (by decide +kernel)
  have h32 : Checked 288769 1024 494 := appendCheck h31 289761 12 rfl (by decide +kernel)
  have h33 : Checked 288769 1056 512 := appendCheck h32 289793 18 rfl (by decide +kernel)
  have h34 : Checked 288769 1088 527 := appendCheck h33 289825 15 rfl (by decide +kernel)
  have h35 : Checked 288769 1120 543 := appendCheck h34 289857 16 rfl (by decide +kernel)
  have h36 : Checked 288769 1152 554 := appendCheck h35 289889 11 rfl (by decide +kernel)
  have h37 : Checked 288769 1184 569 := appendCheck h36 289921 15 rfl (by decide +kernel)
  have h38 : Checked 288769 1216 582 := appendCheck h37 289953 13 rfl (by decide +kernel)
  have h39 : Checked 288769 1248 596 := appendCheck h38 289985 14 rfl (by decide +kernel)
  have h40 : Checked 288769 1280 610 := appendCheck h39 290017 14 rfl (by decide +kernel)
  have h41 : Checked 288769 1312 621 := appendCheck h40 290049 11 rfl (by decide +kernel)
  have h42 : Checked 288769 1344 634 := appendCheck h41 290081 13 rfl (by decide +kernel)
  have h43 : Checked 288769 1376 647 := appendCheck h42 290113 13 rfl (by decide +kernel)
  have h44 : Checked 288769 1408 660 := appendCheck h43 290145 13 rfl (by decide +kernel)
  have h45 : Checked 288769 1440 677 := appendCheck h44 290177 17 rfl (by decide +kernel)
  have h46 : Checked 288769 1472 698 := appendCheck h45 290209 21 rfl (by decide +kernel)
  have h47 : Checked 288769 1504 712 := appendCheck h46 290241 14 rfl (by decide +kernel)
  have h48 : Checked 288769 1536 732 := appendCheck h47 290273 20 rfl (by decide +kernel)
  have h49 : Checked 288769 1568 748 := appendCheck h48 290305 16 rfl (by decide +kernel)
  have h50 : Checked 288769 1600 760 := appendCheck h49 290337 12 rfl (by decide +kernel)
  have h51 : Checked 288769 1632 776 := appendCheck h50 290369 16 rfl (by decide +kernel)
  have h52 : Checked 288769 1664 789 := appendCheck h51 290401 13 rfl (by decide +kernel)
  have h53 : Checked 288769 1696 801 := appendCheck h52 290433 12 rfl (by decide +kernel)
  have h54 : Checked 288769 1728 816 := appendCheck h53 290465 15 rfl (by decide +kernel)
  have h55 : Checked 288769 1760 840 := appendCheck h54 290497 24 rfl (by decide +kernel)
  have h56 : Checked 288769 1792 857 := appendCheck h55 290529 17 rfl (by decide +kernel)
  have h57 : Checked 288769 1824 875 := appendCheck h56 290561 18 rfl (by decide +kernel)
  have h58 : Checked 288769 1856 891 := appendCheck h57 290593 16 rfl (by decide +kernel)
  have h59 : Checked 288769 1888 906 := appendCheck h58 290625 15 rfl (by decide +kernel)
  have h60 : Checked 288769 1920 919 := appendCheck h59 290657 13 rfl (by decide +kernel)
  have h61 : Checked 288769 1952 935 := appendCheck h60 290689 16 rfl (by decide +kernel)
  have h62 : Checked 288769 1984 951 := appendCheck h61 290721 16 rfl (by decide +kernel)
  have h63 : Checked 288769 2016 965 := appendCheck h62 290753 14 rfl (by decide +kernel)
  have h64 : Checked 288769 2048 977 := appendCheck h63 290785 12 rfl (by decide +kernel)
  exact h64

theorem sharp (i j d : Nat)
    (h : valueAt i < 1024 ∧ valueAt j < 1024 ∧
      valueAt i = valueAt j + d) :
    H i = H j + d := by
  rw [(valueAt_ok i h.1).2, (valueAt_ok j h.2.1).2]
  exact h.2.2

theorem sharp_1 : H 289127 = H 289128 + 295 := by
  exact sharp 289127 289128 295 (by decide +kernel)

theorem sharp_2 : H 289067 = H 289066 + 292 := by
  exact sharp 289067 289066 292 (by decide +kernel)

theorem result (r : Nat → Nat → State) (e : r = run) :
    let f := fun n : Nat => (r 500 n).2.1 + (r 500 n).2.2
    let A := fun n : Nat =>
      f (n + 1) ≤ f n + 292 ∧ f n ≤ f (n + 1) + 295
    (∀ n : Nat, 288769 ≤ n → n ≤ 290816 →
      (r 500 n).1 = 1 ∧ (r 500 (n + 1)).1 = 1 ∧ A n) ∧
    f 289127 = f 289128 + 295 ∧
    f 289067 = f 289066 + 292 ∧
    ((List.range 2048).filter
      (fun i => f (288769 + i) == f (288769 + i + 1))).length = 977 := by
  subst r
  have hv := checked_sound allBlocks (by decide)
  refine ⟨?_, sharp_1, sharp_2, hv.2⟩
  intro n hn hn'
  have hu : n < 290817 := Nat.lt_succ_of_le hn'
  exact hv.1 n hn hu

end CertProof

theorem Conjectures.Collatz.AdjacentWindows0141Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let H := fun n : Nat => (run 500 n).2.1 + (run 500 n).2.2; let A := fun n : Nat => H (n+1) ≤ H n + 292 ∧ H n ≤ H (n+1) + 295; (∀ n : Nat, 288769 ≤ n → n ≤ 290816 → (run 500 n).1 = 1 ∧ (run 500 (n+1)).1 = 1 ∧ A n) ∧ H 289127 = H 289128 + 295 ∧ H 289067 = H 289066 + 292 ∧ ((List.range 2048).filter (fun i => H (288769+i) == H (288769+i+1))).length = 977) := by
  intro step run
  exact CertProof.result run rfl
