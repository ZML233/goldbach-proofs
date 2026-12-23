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
  (H (n + 1) ≤ H n + 318 ∧ H n ≤ H (n + 1) + 256)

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
  if x < 4096 ∧ y < 4096 ∧ y ≤ x + 318 ∧ x ≤ y + 256 then
    (if x == y then 1 else 0)
  else 4096

noncomputable def pairAt (n : Nat) : Nat :=
  pairCost (valueAt n) (valueAt (n + 1))

theorem pairAt_ok (n : Nat) (h : pairAt n < 4096) :
    Good n ∧ pairAt n = (if H n == H (n + 1) then 1 else 0) := by
  unfold pairAt pairCost at h ⊢
  by_cases hc :
      valueAt n < 4096 ∧ valueAt (n + 1) < 4096 ∧
      valueAt (n + 1) ≤ valueAt n + 318 ∧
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

theorem allBlocks : Checked 233473 2048 1012 := by
  have h0 : Checked 233473 0 0 := emptyCheck 233473
  have h1 : Checked 233473 32 14 := appendCheck h0 233473 14 rfl (by decide +kernel)
  have h2 : Checked 233473 64 26 := appendCheck h1 233505 12 rfl (by decide +kernel)
  have h3 : Checked 233473 96 41 := appendCheck h2 233537 15 rfl (by decide +kernel)
  have h4 : Checked 233473 128 54 := appendCheck h3 233569 13 rfl (by decide +kernel)
  have h5 : Checked 233473 160 69 := appendCheck h4 233601 15 rfl (by decide +kernel)
  have h6 : Checked 233473 192 82 := appendCheck h5 233633 13 rfl (by decide +kernel)
  have h7 : Checked 233473 224 99 := appendCheck h6 233665 17 rfl (by decide +kernel)
  have h8 : Checked 233473 256 113 := appendCheck h7 233697 14 rfl (by decide +kernel)
  have h9 : Checked 233473 288 132 := appendCheck h8 233729 19 rfl (by decide +kernel)
  have h10 : Checked 233473 320 151 := appendCheck h9 233761 19 rfl (by decide +kernel)
  have h11 : Checked 233473 352 164 := appendCheck h10 233793 13 rfl (by decide +kernel)
  have h12 : Checked 233473 384 178 := appendCheck h11 233825 14 rfl (by decide +kernel)
  have h13 : Checked 233473 416 194 := appendCheck h12 233857 16 rfl (by decide +kernel)
  have h14 : Checked 233473 448 218 := appendCheck h13 233889 24 rfl (by decide +kernel)
  have h15 : Checked 233473 480 233 := appendCheck h14 233921 15 rfl (by decide +kernel)
  have h16 : Checked 233473 512 247 := appendCheck h15 233953 14 rfl (by decide +kernel)
  have h17 : Checked 233473 544 259 := appendCheck h16 233985 12 rfl (by decide +kernel)
  have h18 : Checked 233473 576 273 := appendCheck h17 234017 14 rfl (by decide +kernel)
  have h19 : Checked 233473 608 289 := appendCheck h18 234049 16 rfl (by decide +kernel)
  have h20 : Checked 233473 640 303 := appendCheck h19 234081 14 rfl (by decide +kernel)
  have h21 : Checked 233473 672 320 := appendCheck h20 234113 17 rfl (by decide +kernel)
  have h22 : Checked 233473 704 334 := appendCheck h21 234145 14 rfl (by decide +kernel)
  have h23 : Checked 233473 736 350 := appendCheck h22 234177 16 rfl (by decide +kernel)
  have h24 : Checked 233473 768 360 := appendCheck h23 234209 10 rfl (by decide +kernel)
  have h25 : Checked 233473 800 372 := appendCheck h24 234241 12 rfl (by decide +kernel)
  have h26 : Checked 233473 832 389 := appendCheck h25 234273 17 rfl (by decide +kernel)
  have h27 : Checked 233473 864 402 := appendCheck h26 234305 13 rfl (by decide +kernel)
  have h28 : Checked 233473 896 415 := appendCheck h27 234337 13 rfl (by decide +kernel)
  have h29 : Checked 233473 928 433 := appendCheck h28 234369 18 rfl (by decide +kernel)
  have h30 : Checked 233473 960 450 := appendCheck h29 234401 17 rfl (by decide +kernel)
  have h31 : Checked 233473 992 466 := appendCheck h30 234433 16 rfl (by decide +kernel)
  have h32 : Checked 233473 1024 483 := appendCheck h31 234465 17 rfl (by decide +kernel)
  have h33 : Checked 233473 1056 503 := appendCheck h32 234497 20 rfl (by decide +kernel)
  have h34 : Checked 233473 1088 522 := appendCheck h33 234529 19 rfl (by decide +kernel)
  have h35 : Checked 233473 1120 538 := appendCheck h34 234561 16 rfl (by decide +kernel)
  have h36 : Checked 233473 1152 552 := appendCheck h35 234593 14 rfl (by decide +kernel)
  have h37 : Checked 233473 1184 566 := appendCheck h36 234625 14 rfl (by decide +kernel)
  have h38 : Checked 233473 1216 580 := appendCheck h37 234657 14 rfl (by decide +kernel)
  have h39 : Checked 233473 1248 599 := appendCheck h38 234689 19 rfl (by decide +kernel)
  have h40 : Checked 233473 1280 618 := appendCheck h39 234721 19 rfl (by decide +kernel)
  have h41 : Checked 233473 1312 634 := appendCheck h40 234753 16 rfl (by decide +kernel)
  have h42 : Checked 233473 1344 649 := appendCheck h41 234785 15 rfl (by decide +kernel)
  have h43 : Checked 233473 1376 668 := appendCheck h42 234817 19 rfl (by decide +kernel)
  have h44 : Checked 233473 1408 686 := appendCheck h43 234849 18 rfl (by decide +kernel)
  have h45 : Checked 233473 1440 701 := appendCheck h44 234881 15 rfl (by decide +kernel)
  have h46 : Checked 233473 1472 714 := appendCheck h45 234913 13 rfl (by decide +kernel)
  have h47 : Checked 233473 1504 728 := appendCheck h46 234945 14 rfl (by decide +kernel)
  have h48 : Checked 233473 1536 744 := appendCheck h47 234977 16 rfl (by decide +kernel)
  have h49 : Checked 233473 1568 762 := appendCheck h48 235009 18 rfl (by decide +kernel)
  have h50 : Checked 233473 1600 782 := appendCheck h49 235041 20 rfl (by decide +kernel)
  have h51 : Checked 233473 1632 796 := appendCheck h50 235073 14 rfl (by decide +kernel)
  have h52 : Checked 233473 1664 813 := appendCheck h51 235105 17 rfl (by decide +kernel)
  have h53 : Checked 233473 1696 827 := appendCheck h52 235137 14 rfl (by decide +kernel)
  have h54 : Checked 233473 1728 842 := appendCheck h53 235169 15 rfl (by decide +kernel)
  have h55 : Checked 233473 1760 856 := appendCheck h54 235201 14 rfl (by decide +kernel)
  have h56 : Checked 233473 1792 869 := appendCheck h55 235233 13 rfl (by decide +kernel)
  have h57 : Checked 233473 1824 886 := appendCheck h56 235265 17 rfl (by decide +kernel)
  have h58 : Checked 233473 1856 905 := appendCheck h57 235297 19 rfl (by decide +kernel)
  have h59 : Checked 233473 1888 921 := appendCheck h58 235329 16 rfl (by decide +kernel)
  have h60 : Checked 233473 1920 940 := appendCheck h59 235361 19 rfl (by decide +kernel)
  have h61 : Checked 233473 1952 962 := appendCheck h60 235393 22 rfl (by decide +kernel)
  have h62 : Checked 233473 1984 980 := appendCheck h61 235425 18 rfl (by decide +kernel)
  have h63 : Checked 233473 2016 995 := appendCheck h62 235457 15 rfl (by decide +kernel)
  have h64 : Checked 233473 2048 1012 := appendCheck h63 235489 17 rfl (by decide +kernel)
  exact h64

theorem sharp (i j d : Nat)
    (h : valueAt i < 4096 ∧ valueAt j < 4096 ∧
      valueAt i = valueAt j + d) :
    H i = H j + d := by
  rw [(valueAt_ok i h.1).2, (valueAt_ok j h.2.1).2]
  exact h.2.2

theorem sharp_1 : H 234825 = H 234826 + 256 := by
  exact sharp 234825 234826 256 (by decide +kernel)

theorem sharp_2 : H 234239 = H 234238 + 318 := by
  exact sharp 234239 234238 318 (by decide +kernel)

theorem result (r : Nat → Nat → State) (e : r = run) :
    let f := fun n : Nat => (r 500 n).2.1 + (r 500 n).2.2
    let A := fun n : Nat =>
      f (n + 1) ≤ f n + 318 ∧ f n ≤ f (n + 1) + 256
    (∀ n : Nat, 233473 ≤ n → n ≤ 235520 →
      (r 500 n).1 = 1 ∧ (r 500 (n + 1)).1 = 1 ∧ A n) ∧
    f 234825 = f 234826 + 256 ∧
    f 234239 = f 234238 + 318 ∧
    ((List.range 2048).filter
      (fun i => f (233473 + i) == f (233473 + i + 1))).length = 1012 := by
  subst r
  have hv := checked_sound allBlocks (by decide)
  refine ⟨?_, sharp_1, sharp_2, hv.2⟩
  intro n hn hn'
  have hu : n < 235521 := Nat.lt_succ_of_le hn'
  exact hv.1 n hn hu

end CertProof

theorem Conjectures.Collatz.AdjacentWindows0114Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let H := fun n : Nat => (run 500 n).2.1 + (run 500 n).2.2; let A := fun n : Nat => H (n+1) ≤ H n + 318 ∧ H n ≤ H (n+1) + 256; (∀ n : Nat, 233473 ≤ n → n ≤ 235520 → (run 500 n).1 = 1 ∧ (run 500 (n+1)).1 = 1 ∧ A n) ∧ H 234825 = H 234826 + 256 ∧ H 234239 = H 234238 + 318 ∧ ((List.range 2048).filter (fun i => H (233473+i) == H (233473+i+1))).length = 1012) := by
  intro step run
  exact CertProof.result run rfl
