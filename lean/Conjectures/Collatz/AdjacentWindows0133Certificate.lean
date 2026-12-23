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
  if x < 1024 ∧ y < 1024 ∧ y ≤ x + 274 ∧ x ≤ y + 274 then
    (if x == y then 1 else 0)
  else 1024

noncomputable def pairAt (n : Nat) : Nat :=
  pairCost (valueAt n) (valueAt (n + 1))

theorem pairAt_ok (n : Nat) (h : pairAt n < 1024) :
    Good n ∧ pairAt n = (if H n == H (n + 1) then 1 else 0) := by
  unfold pairAt pairCost at h ⊢
  by_cases hc :
      valueAt n < 1024 ∧ valueAt (n + 1) < 1024 ∧
      valueAt (n + 1) ≤ valueAt n + 274 ∧
      valueAt n ≤ valueAt (n + 1) + 274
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

theorem allBlocks : Checked 272385 2048 944 := by
  have h0 : Checked 272385 0 0 := emptyCheck 272385
  have h1 : Checked 272385 32 23 := appendCheck h0 272385 23 rfl (by decide +kernel)
  have h2 : Checked 272385 64 37 := appendCheck h1 272417 14 rfl (by decide +kernel)
  have h3 : Checked 272385 96 53 := appendCheck h2 272449 16 rfl (by decide +kernel)
  have h4 : Checked 272385 128 64 := appendCheck h3 272481 11 rfl (by decide +kernel)
  have h5 : Checked 272385 160 80 := appendCheck h4 272513 16 rfl (by decide +kernel)
  have h6 : Checked 272385 192 92 := appendCheck h5 272545 12 rfl (by decide +kernel)
  have h7 : Checked 272385 224 107 := appendCheck h6 272577 15 rfl (by decide +kernel)
  have h8 : Checked 272385 256 118 := appendCheck h7 272609 11 rfl (by decide +kernel)
  have h9 : Checked 272385 288 128 := appendCheck h8 272641 10 rfl (by decide +kernel)
  have h10 : Checked 272385 320 144 := appendCheck h9 272673 16 rfl (by decide +kernel)
  have h11 : Checked 272385 352 159 := appendCheck h10 272705 15 rfl (by decide +kernel)
  have h12 : Checked 272385 384 174 := appendCheck h11 272737 15 rfl (by decide +kernel)
  have h13 : Checked 272385 416 195 := appendCheck h12 272769 21 rfl (by decide +kernel)
  have h14 : Checked 272385 448 209 := appendCheck h13 272801 14 rfl (by decide +kernel)
  have h15 : Checked 272385 480 226 := appendCheck h14 272833 17 rfl (by decide +kernel)
  have h16 : Checked 272385 512 241 := appendCheck h15 272865 15 rfl (by decide +kernel)
  have h17 : Checked 272385 544 253 := appendCheck h16 272897 12 rfl (by decide +kernel)
  have h18 : Checked 272385 576 267 := appendCheck h17 272929 14 rfl (by decide +kernel)
  have h19 : Checked 272385 608 289 := appendCheck h18 272961 22 rfl (by decide +kernel)
  have h20 : Checked 272385 640 305 := appendCheck h19 272993 16 rfl (by decide +kernel)
  have h21 : Checked 272385 672 318 := appendCheck h20 273025 13 rfl (by decide +kernel)
  have h22 : Checked 272385 704 332 := appendCheck h21 273057 14 rfl (by decide +kernel)
  have h23 : Checked 272385 736 345 := appendCheck h22 273089 13 rfl (by decide +kernel)
  have h24 : Checked 272385 768 360 := appendCheck h23 273121 15 rfl (by decide +kernel)
  have h25 : Checked 272385 800 373 := appendCheck h24 273153 13 rfl (by decide +kernel)
  have h26 : Checked 272385 832 388 := appendCheck h25 273185 15 rfl (by decide +kernel)
  have h27 : Checked 272385 864 406 := appendCheck h26 273217 18 rfl (by decide +kernel)
  have h28 : Checked 272385 896 420 := appendCheck h27 273249 14 rfl (by decide +kernel)
  have h29 : Checked 272385 928 432 := appendCheck h28 273281 12 rfl (by decide +kernel)
  have h30 : Checked 272385 960 446 := appendCheck h29 273313 14 rfl (by decide +kernel)
  have h31 : Checked 272385 992 458 := appendCheck h30 273345 12 rfl (by decide +kernel)
  have h32 : Checked 272385 1024 473 := appendCheck h31 273377 15 rfl (by decide +kernel)
  have h33 : Checked 272385 1056 487 := appendCheck h32 273409 14 rfl (by decide +kernel)
  have h34 : Checked 272385 1088 498 := appendCheck h33 273441 11 rfl (by decide +kernel)
  have h35 : Checked 272385 1120 514 := appendCheck h34 273473 16 rfl (by decide +kernel)
  have h36 : Checked 272385 1152 530 := appendCheck h35 273505 16 rfl (by decide +kernel)
  have h37 : Checked 272385 1184 544 := appendCheck h36 273537 14 rfl (by decide +kernel)
  have h38 : Checked 272385 1216 557 := appendCheck h37 273569 13 rfl (by decide +kernel)
  have h39 : Checked 272385 1248 575 := appendCheck h38 273601 18 rfl (by decide +kernel)
  have h40 : Checked 272385 1280 587 := appendCheck h39 273633 12 rfl (by decide +kernel)
  have h41 : Checked 272385 1312 604 := appendCheck h40 273665 17 rfl (by decide +kernel)
  have h42 : Checked 272385 1344 618 := appendCheck h41 273697 14 rfl (by decide +kernel)
  have h43 : Checked 272385 1376 634 := appendCheck h42 273729 16 rfl (by decide +kernel)
  have h44 : Checked 272385 1408 651 := appendCheck h43 273761 17 rfl (by decide +kernel)
  have h45 : Checked 272385 1440 663 := appendCheck h44 273793 12 rfl (by decide +kernel)
  have h46 : Checked 272385 1472 684 := appendCheck h45 273825 21 rfl (by decide +kernel)
  have h47 : Checked 272385 1504 697 := appendCheck h46 273857 13 rfl (by decide +kernel)
  have h48 : Checked 272385 1536 711 := appendCheck h47 273889 14 rfl (by decide +kernel)
  have h49 : Checked 272385 1568 721 := appendCheck h48 273921 10 rfl (by decide +kernel)
  have h50 : Checked 272385 1600 733 := appendCheck h49 273953 12 rfl (by decide +kernel)
  have h51 : Checked 272385 1632 747 := appendCheck h50 273985 14 rfl (by decide +kernel)
  have h52 : Checked 272385 1664 761 := appendCheck h51 274017 14 rfl (by decide +kernel)
  have h53 : Checked 272385 1696 772 := appendCheck h52 274049 11 rfl (by decide +kernel)
  have h54 : Checked 272385 1728 786 := appendCheck h53 274081 14 rfl (by decide +kernel)
  have h55 : Checked 272385 1760 799 := appendCheck h54 274113 13 rfl (by decide +kernel)
  have h56 : Checked 272385 1792 810 := appendCheck h55 274145 11 rfl (by decide +kernel)
  have h57 : Checked 272385 1824 821 := appendCheck h56 274177 11 rfl (by decide +kernel)
  have h58 : Checked 272385 1856 837 := appendCheck h57 274209 16 rfl (by decide +kernel)
  have h59 : Checked 272385 1888 852 := appendCheck h58 274241 15 rfl (by decide +kernel)
  have h60 : Checked 272385 1920 871 := appendCheck h59 274273 19 rfl (by decide +kernel)
  have h61 : Checked 272385 1952 898 := appendCheck h60 274305 27 rfl (by decide +kernel)
  have h62 : Checked 272385 1984 920 := appendCheck h61 274337 22 rfl (by decide +kernel)
  have h63 : Checked 272385 2016 933 := appendCheck h62 274369 13 rfl (by decide +kernel)
  have h64 : Checked 272385 2048 944 := appendCheck h63 274401 11 rfl (by decide +kernel)
  exact h64

theorem sharp (i j d : Nat)
    (h : valueAt i < 1024 ∧ valueAt j < 1024 ∧
      valueAt i = valueAt j + d) :
    H i = H j + d := by
  rw [(valueAt_ok i h.1).2, (valueAt_ok j h.2.1).2]
  exact h.2.2

theorem sharp_1 : H 273889 = H 273890 + 274 := by
  exact sharp 273889 273890 274 (by decide +kernel)

theorem sharp_2 : H 273889 = H 273888 + 274 := by
  exact sharp 273889 273888 274 (by decide +kernel)

theorem result (r : Nat → Nat → State) (e : r = run) :
    let f := fun n : Nat => (r 500 n).2.1 + (r 500 n).2.2
    let A := fun n : Nat =>
      f (n + 1) ≤ f n + 274 ∧ f n ≤ f (n + 1) + 274
    (∀ n : Nat, 272385 ≤ n → n ≤ 274432 →
      (r 500 n).1 = 1 ∧ (r 500 (n + 1)).1 = 1 ∧ A n) ∧
    f 273889 = f 273890 + 274 ∧
    f 273889 = f 273888 + 274 ∧
    ((List.range 2048).filter
      (fun i => f (272385 + i) == f (272385 + i + 1))).length = 944 := by
  subst r
  have hv := checked_sound allBlocks (by decide)
  refine ⟨?_, sharp_1, sharp_2, hv.2⟩
  intro n hn hn'
  have hu : n < 274433 := Nat.lt_succ_of_le hn'
  exact hv.1 n hn hu

end CertProof

theorem Conjectures.Collatz.AdjacentWindows0133Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let H := fun n : Nat => (run 500 n).2.1 + (run 500 n).2.2; let A := fun n : Nat => H (n+1) ≤ H n + 274 ∧ H n ≤ H (n+1) + 274; (∀ n : Nat, 272385 ≤ n → n ≤ 274432 → (run 500 n).1 = 1 ∧ (run 500 (n+1)).1 = 1 ∧ A n) ∧ H 273889 = H 273890 + 274 ∧ H 273889 = H 273888 + 274 ∧ ((List.range 2048).filter (fun i => H (272385+i) == H (272385+i+1))).length = 944) := by
  intro step run
  exact CertProof.result run rfl
