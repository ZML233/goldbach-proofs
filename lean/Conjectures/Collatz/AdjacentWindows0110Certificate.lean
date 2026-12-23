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
  (H (n + 1) ≤ H n + 305 ∧ H n ≤ H (n + 1) + 269)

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
  if x < 4096 ∧ y < 4096 ∧ y ≤ x + 305 ∧ x ≤ y + 269 then
    (if x == y then 1 else 0)
  else 4096

noncomputable def pairAt (n : Nat) : Nat :=
  pairCost (valueAt n) (valueAt (n + 1))

theorem pairAt_ok (n : Nat) (h : pairAt n < 4096) :
    Good n ∧ pairAt n = (if H n == H (n + 1) then 1 else 0) := by
  unfold pairAt pairCost at h ⊢
  by_cases hc :
      valueAt n < 4096 ∧ valueAt (n + 1) < 4096 ∧
      valueAt (n + 1) ≤ valueAt n + 305 ∧
      valueAt n ≤ valueAt (n + 1) + 269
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

theorem allBlocks : Checked 225281 2048 970 := by
  have h0 : Checked 225281 0 0 := emptyCheck 225281
  have h1 : Checked 225281 32 14 := appendCheck h0 225281 14 rfl (by decide +kernel)
  have h2 : Checked 225281 64 26 := appendCheck h1 225313 12 rfl (by decide +kernel)
  have h3 : Checked 225281 96 43 := appendCheck h2 225345 17 rfl (by decide +kernel)
  have h4 : Checked 225281 128 60 := appendCheck h3 225377 17 rfl (by decide +kernel)
  have h5 : Checked 225281 160 72 := appendCheck h4 225409 12 rfl (by decide +kernel)
  have h6 : Checked 225281 192 88 := appendCheck h5 225441 16 rfl (by decide +kernel)
  have h7 : Checked 225281 224 106 := appendCheck h6 225473 18 rfl (by decide +kernel)
  have h8 : Checked 225281 256 121 := appendCheck h7 225505 15 rfl (by decide +kernel)
  have h9 : Checked 225281 288 135 := appendCheck h8 225537 14 rfl (by decide +kernel)
  have h10 : Checked 225281 320 150 := appendCheck h9 225569 15 rfl (by decide +kernel)
  have h11 : Checked 225281 352 163 := appendCheck h10 225601 13 rfl (by decide +kernel)
  have h12 : Checked 225281 384 176 := appendCheck h11 225633 13 rfl (by decide +kernel)
  have h13 : Checked 225281 416 193 := appendCheck h12 225665 17 rfl (by decide +kernel)
  have h14 : Checked 225281 448 212 := appendCheck h13 225697 19 rfl (by decide +kernel)
  have h15 : Checked 225281 480 230 := appendCheck h14 225729 18 rfl (by decide +kernel)
  have h16 : Checked 225281 512 244 := appendCheck h15 225761 14 rfl (by decide +kernel)
  have h17 : Checked 225281 544 255 := appendCheck h16 225793 11 rfl (by decide +kernel)
  have h18 : Checked 225281 576 269 := appendCheck h17 225825 14 rfl (by decide +kernel)
  have h19 : Checked 225281 608 283 := appendCheck h18 225857 14 rfl (by decide +kernel)
  have h20 : Checked 225281 640 298 := appendCheck h19 225889 15 rfl (by decide +kernel)
  have h21 : Checked 225281 672 313 := appendCheck h20 225921 15 rfl (by decide +kernel)
  have h22 : Checked 225281 704 328 := appendCheck h21 225953 15 rfl (by decide +kernel)
  have h23 : Checked 225281 736 343 := appendCheck h22 225985 15 rfl (by decide +kernel)
  have h24 : Checked 225281 768 356 := appendCheck h23 226017 13 rfl (by decide +kernel)
  have h25 : Checked 225281 800 369 := appendCheck h24 226049 13 rfl (by decide +kernel)
  have h26 : Checked 225281 832 387 := appendCheck h25 226081 18 rfl (by decide +kernel)
  have h27 : Checked 225281 864 403 := appendCheck h26 226113 16 rfl (by decide +kernel)
  have h28 : Checked 225281 896 421 := appendCheck h27 226145 18 rfl (by decide +kernel)
  have h29 : Checked 225281 928 441 := appendCheck h28 226177 20 rfl (by decide +kernel)
  have h30 : Checked 225281 960 456 := appendCheck h29 226209 15 rfl (by decide +kernel)
  have h31 : Checked 225281 992 471 := appendCheck h30 226241 15 rfl (by decide +kernel)
  have h32 : Checked 225281 1024 484 := appendCheck h31 226273 13 rfl (by decide +kernel)
  have h33 : Checked 225281 1056 498 := appendCheck h32 226305 14 rfl (by decide +kernel)
  have h34 : Checked 225281 1088 513 := appendCheck h33 226337 15 rfl (by decide +kernel)
  have h35 : Checked 225281 1120 529 := appendCheck h34 226369 16 rfl (by decide +kernel)
  have h36 : Checked 225281 1152 544 := appendCheck h35 226401 15 rfl (by decide +kernel)
  have h37 : Checked 225281 1184 561 := appendCheck h36 226433 17 rfl (by decide +kernel)
  have h38 : Checked 225281 1216 574 := appendCheck h37 226465 13 rfl (by decide +kernel)
  have h39 : Checked 225281 1248 586 := appendCheck h38 226497 12 rfl (by decide +kernel)
  have h40 : Checked 225281 1280 600 := appendCheck h39 226529 14 rfl (by decide +kernel)
  have h41 : Checked 225281 1312 618 := appendCheck h40 226561 18 rfl (by decide +kernel)
  have h42 : Checked 225281 1344 631 := appendCheck h41 226593 13 rfl (by decide +kernel)
  have h43 : Checked 225281 1376 644 := appendCheck h42 226625 13 rfl (by decide +kernel)
  have h44 : Checked 225281 1408 659 := appendCheck h43 226657 15 rfl (by decide +kernel)
  have h45 : Checked 225281 1440 675 := appendCheck h44 226689 16 rfl (by decide +kernel)
  have h46 : Checked 225281 1472 688 := appendCheck h45 226721 13 rfl (by decide +kernel)
  have h47 : Checked 225281 1504 702 := appendCheck h46 226753 14 rfl (by decide +kernel)
  have h48 : Checked 225281 1536 714 := appendCheck h47 226785 12 rfl (by decide +kernel)
  have h49 : Checked 225281 1568 727 := appendCheck h48 226817 13 rfl (by decide +kernel)
  have h50 : Checked 225281 1600 741 := appendCheck h49 226849 14 rfl (by decide +kernel)
  have h51 : Checked 225281 1632 756 := appendCheck h50 226881 15 rfl (by decide +kernel)
  have h52 : Checked 225281 1664 771 := appendCheck h51 226913 15 rfl (by decide +kernel)
  have h53 : Checked 225281 1696 785 := appendCheck h52 226945 14 rfl (by decide +kernel)
  have h54 : Checked 225281 1728 806 := appendCheck h53 226977 21 rfl (by decide +kernel)
  have h55 : Checked 225281 1760 825 := appendCheck h54 227009 19 rfl (by decide +kernel)
  have h56 : Checked 225281 1792 841 := appendCheck h55 227041 16 rfl (by decide +kernel)
  have h57 : Checked 225281 1824 854 := appendCheck h56 227073 13 rfl (by decide +kernel)
  have h58 : Checked 225281 1856 873 := appendCheck h57 227105 19 rfl (by decide +kernel)
  have h59 : Checked 225281 1888 887 := appendCheck h58 227137 14 rfl (by decide +kernel)
  have h60 : Checked 225281 1920 900 := appendCheck h59 227169 13 rfl (by decide +kernel)
  have h61 : Checked 225281 1952 921 := appendCheck h60 227201 21 rfl (by decide +kernel)
  have h62 : Checked 225281 1984 941 := appendCheck h61 227233 20 rfl (by decide +kernel)
  have h63 : Checked 225281 2016 956 := appendCheck h62 227265 15 rfl (by decide +kernel)
  have h64 : Checked 225281 2048 970 := appendCheck h63 227297 14 rfl (by decide +kernel)
  exact h64

theorem sharp (i j d : Nat)
    (h : valueAt i < 4096 ∧ valueAt j < 4096 ∧
      valueAt i = valueAt j + d) :
    H i = H j + d := by
  rw [(valueAt_ok i h.1).2, (valueAt_ok j h.2.1).2]
  exact h.2.2

theorem sharp_1 : H 225377 = H 225378 + 269 := by
  exact sharp 225377 225378 269 (by decide +kernel)

theorem sharp_2 : H 226587 = H 226586 + 305 := by
  exact sharp 226587 226586 305 (by decide +kernel)

theorem result (r : Nat → Nat → State) (e : r = run) :
    let f := fun n : Nat => (r 500 n).2.1 + (r 500 n).2.2
    let A := fun n : Nat =>
      f (n + 1) ≤ f n + 305 ∧ f n ≤ f (n + 1) + 269
    (∀ n : Nat, 225281 ≤ n → n ≤ 227328 →
      (r 500 n).1 = 1 ∧ (r 500 (n + 1)).1 = 1 ∧ A n) ∧
    f 225377 = f 225378 + 269 ∧
    f 226587 = f 226586 + 305 ∧
    ((List.range 2048).filter
      (fun i => f (225281 + i) == f (225281 + i + 1))).length = 970 := by
  subst r
  have hv := checked_sound allBlocks (by decide)
  refine ⟨?_, sharp_1, sharp_2, hv.2⟩
  intro n hn hn'
  have hu : n < 227329 := Nat.lt_succ_of_le hn'
  exact hv.1 n hn hu

end CertProof

theorem Conjectures.Collatz.AdjacentWindows0110Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let H := fun n : Nat => (run 500 n).2.1 + (run 500 n).2.2; let A := fun n : Nat => H (n+1) ≤ H n + 305 ∧ H n ≤ H (n+1) + 269; (∀ n : Nat, 225281 ≤ n → n ≤ 227328 → (run 500 n).1 = 1 ∧ (run 500 (n+1)).1 = 1 ∧ A n) ∧ H 225377 = H 225378 + 269 ∧ H 226587 = H 226586 + 305 ∧ ((List.range 2048).filter (fun i => H (225281+i) == H (225281+i+1))).length = 970) := by
  intro step run
  exact CertProof.result run rfl
