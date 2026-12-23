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
  (H (n + 1) ≤ H n + 269 ∧ H n ≤ H (n + 1) + 269)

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
  if x < 4096 ∧ y < 4096 ∧ y ≤ x + 269 ∧ x ≤ y + 269 then
    (if x == y then 1 else 0)
  else 4096

noncomputable def pairAt (n : Nat) : Nat :=
  pairCost (valueAt n) (valueAt (n + 1))

theorem pairAt_ok (n : Nat) (h : pairAt n < 4096) :
    Good n ∧ pairAt n = (if H n == H (n + 1) then 1 else 0) := by
  unfold pairAt pairCost at h ⊢
  by_cases hc :
      valueAt n < 4096 ∧ valueAt (n + 1) < 4096 ∧
      valueAt (n + 1) ≤ valueAt n + 269 ∧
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

theorem allBlocks : Checked 108545 2048 927 := by
  have h0 : Checked 108545 0 0 := emptyCheck 108545
  have h1 : Checked 108545 32 11 := appendCheck h0 108545 11 rfl (by decide +kernel)
  have h2 : Checked 108545 64 24 := appendCheck h1 108577 13 rfl (by decide +kernel)
  have h3 : Checked 108545 96 40 := appendCheck h2 108609 16 rfl (by decide +kernel)
  have h4 : Checked 108545 128 54 := appendCheck h3 108641 14 rfl (by decide +kernel)
  have h5 : Checked 108545 160 70 := appendCheck h4 108673 16 rfl (by decide +kernel)
  have h6 : Checked 108545 192 82 := appendCheck h5 108705 12 rfl (by decide +kernel)
  have h7 : Checked 108545 224 97 := appendCheck h6 108737 15 rfl (by decide +kernel)
  have h8 : Checked 108545 256 108 := appendCheck h7 108769 11 rfl (by decide +kernel)
  have h9 : Checked 108545 288 122 := appendCheck h8 108801 14 rfl (by decide +kernel)
  have h10 : Checked 108545 320 139 := appendCheck h9 108833 17 rfl (by decide +kernel)
  have h11 : Checked 108545 352 158 := appendCheck h10 108865 19 rfl (by decide +kernel)
  have h12 : Checked 108545 384 170 := appendCheck h11 108897 12 rfl (by decide +kernel)
  have h13 : Checked 108545 416 191 := appendCheck h12 108929 21 rfl (by decide +kernel)
  have h14 : Checked 108545 448 206 := appendCheck h13 108961 15 rfl (by decide +kernel)
  have h15 : Checked 108545 480 218 := appendCheck h14 108993 12 rfl (by decide +kernel)
  have h16 : Checked 108545 512 233 := appendCheck h15 109025 15 rfl (by decide +kernel)
  have h17 : Checked 108545 544 245 := appendCheck h16 109057 12 rfl (by decide +kernel)
  have h18 : Checked 108545 576 260 := appendCheck h17 109089 15 rfl (by decide +kernel)
  have h19 : Checked 108545 608 278 := appendCheck h18 109121 18 rfl (by decide +kernel)
  have h20 : Checked 108545 640 293 := appendCheck h19 109153 15 rfl (by decide +kernel)
  have h21 : Checked 108545 672 308 := appendCheck h20 109185 15 rfl (by decide +kernel)
  have h22 : Checked 108545 704 328 := appendCheck h21 109217 20 rfl (by decide +kernel)
  have h23 : Checked 108545 736 341 := appendCheck h22 109249 13 rfl (by decide +kernel)
  have h24 : Checked 108545 768 351 := appendCheck h23 109281 10 rfl (by decide +kernel)
  have h25 : Checked 108545 800 362 := appendCheck h24 109313 11 rfl (by decide +kernel)
  have h26 : Checked 108545 832 375 := appendCheck h25 109345 13 rfl (by decide +kernel)
  have h27 : Checked 108545 864 390 := appendCheck h26 109377 15 rfl (by decide +kernel)
  have h28 : Checked 108545 896 406 := appendCheck h27 109409 16 rfl (by decide +kernel)
  have h29 : Checked 108545 928 417 := appendCheck h28 109441 11 rfl (by decide +kernel)
  have h30 : Checked 108545 960 434 := appendCheck h29 109473 17 rfl (by decide +kernel)
  have h31 : Checked 108545 992 446 := appendCheck h30 109505 12 rfl (by decide +kernel)
  have h32 : Checked 108545 1024 461 := appendCheck h31 109537 15 rfl (by decide +kernel)
  have h33 : Checked 108545 1056 475 := appendCheck h32 109569 14 rfl (by decide +kernel)
  have h34 : Checked 108545 1088 487 := appendCheck h33 109601 12 rfl (by decide +kernel)
  have h35 : Checked 108545 1120 500 := appendCheck h34 109633 13 rfl (by decide +kernel)
  have h36 : Checked 108545 1152 512 := appendCheck h35 109665 12 rfl (by decide +kernel)
  have h37 : Checked 108545 1184 526 := appendCheck h36 109697 14 rfl (by decide +kernel)
  have h38 : Checked 108545 1216 540 := appendCheck h37 109729 14 rfl (by decide +kernel)
  have h39 : Checked 108545 1248 558 := appendCheck h38 109761 18 rfl (by decide +kernel)
  have h40 : Checked 108545 1280 573 := appendCheck h39 109793 15 rfl (by decide +kernel)
  have h41 : Checked 108545 1312 584 := appendCheck h40 109825 11 rfl (by decide +kernel)
  have h42 : Checked 108545 1344 598 := appendCheck h41 109857 14 rfl (by decide +kernel)
  have h43 : Checked 108545 1376 617 := appendCheck h42 109889 19 rfl (by decide +kernel)
  have h44 : Checked 108545 1408 633 := appendCheck h43 109921 16 rfl (by decide +kernel)
  have h45 : Checked 108545 1440 646 := appendCheck h44 109953 13 rfl (by decide +kernel)
  have h46 : Checked 108545 1472 666 := appendCheck h45 109985 20 rfl (by decide +kernel)
  have h47 : Checked 108545 1504 683 := appendCheck h46 110017 17 rfl (by decide +kernel)
  have h48 : Checked 108545 1536 697 := appendCheck h47 110049 14 rfl (by decide +kernel)
  have h49 : Checked 108545 1568 713 := appendCheck h48 110081 16 rfl (by decide +kernel)
  have h50 : Checked 108545 1600 725 := appendCheck h49 110113 12 rfl (by decide +kernel)
  have h51 : Checked 108545 1632 741 := appendCheck h50 110145 16 rfl (by decide +kernel)
  have h52 : Checked 108545 1664 752 := appendCheck h51 110177 11 rfl (by decide +kernel)
  have h53 : Checked 108545 1696 765 := appendCheck h52 110209 13 rfl (by decide +kernel)
  have h54 : Checked 108545 1728 779 := appendCheck h53 110241 14 rfl (by decide +kernel)
  have h55 : Checked 108545 1760 792 := appendCheck h54 110273 13 rfl (by decide +kernel)
  have h56 : Checked 108545 1792 803 := appendCheck h55 110305 11 rfl (by decide +kernel)
  have h57 : Checked 108545 1824 817 := appendCheck h56 110337 14 rfl (by decide +kernel)
  have h58 : Checked 108545 1856 833 := appendCheck h57 110369 16 rfl (by decide +kernel)
  have h59 : Checked 108545 1888 848 := appendCheck h58 110401 15 rfl (by decide +kernel)
  have h60 : Checked 108545 1920 864 := appendCheck h59 110433 16 rfl (by decide +kernel)
  have h61 : Checked 108545 1952 881 := appendCheck h60 110465 17 rfl (by decide +kernel)
  have h62 : Checked 108545 1984 896 := appendCheck h61 110497 15 rfl (by decide +kernel)
  have h63 : Checked 108545 2016 910 := appendCheck h62 110529 14 rfl (by decide +kernel)
  have h64 : Checked 108545 2048 927 := appendCheck h63 110561 17 rfl (by decide +kernel)
  exact h64

theorem sharp (i j d : Nat)
    (h : valueAt i < 4096 ∧ valueAt j < 4096 ∧
      valueAt i = valueAt j + d) :
    H i = H j + d := by
  rw [(valueAt_ok i h.1).2, (valueAt_ok j h.2.1).2]
  exact h.2.2

theorem sharp_1 : H 109225 = H 109226 + 269 := by
  exact sharp 109225 109226 269 (by decide +kernel)

theorem sharp_2 : H 109225 = H 109224 + 269 := by
  exact sharp 109225 109224 269 (by decide +kernel)

theorem result (r : Nat → Nat → State) (e : r = run) :
    let f := fun n : Nat => (r 500 n).2.1 + (r 500 n).2.2
    let A := fun n : Nat =>
      f (n + 1) ≤ f n + 269 ∧ f n ≤ f (n + 1) + 269
    (∀ n : Nat, 108545 ≤ n → n ≤ 110592 →
      (r 500 n).1 = 1 ∧ (r 500 (n + 1)).1 = 1 ∧ A n) ∧
    f 109225 = f 109226 + 269 ∧
    f 109225 = f 109224 + 269 ∧
    ((List.range 2048).filter
      (fun i => f (108545 + i) == f (108545 + i + 1))).length = 927 := by
  subst r
  have hv := checked_sound allBlocks (by decide)
  refine ⟨?_, sharp_1, sharp_2, hv.2⟩
  intro n hn hn'
  have hu : n < 110593 := Nat.lt_succ_of_le hn'
  exact hv.1 n hn hu

end CertProof

theorem Conjectures.Collatz.AdjacentWindows0053Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let H := fun n : Nat => (run 500 n).2.1 + (run 500 n).2.2; let A := fun n : Nat => H (n+1) ≤ H n + 269 ∧ H n ≤ H (n+1) + 269; (∀ n : Nat, 108545 ≤ n → n ≤ 110592 → (run 500 n).1 = 1 ∧ (run 500 (n+1)).1 = 1 ∧ A n) ∧ H 109225 = H 109226 + 269 ∧ H 109225 = H 109224 + 269 ∧ ((List.range 2048).filter (fun i => H (108545+i) == H (108545+i+1))).length = 927) := by
  intro step run
  exact CertProof.result run rfl
