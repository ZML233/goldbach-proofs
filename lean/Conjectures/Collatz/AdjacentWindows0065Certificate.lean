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
  (H (n + 1) ≤ H n + 256 ∧ H n ≤ H (n + 1) + 282)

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
  if x < 4096 ∧ y < 4096 ∧ y ≤ x + 256 ∧ x ≤ y + 282 then
    (if x == y then 1 else 0)
  else 4096

noncomputable def pairAt (n : Nat) : Nat :=
  pairCost (valueAt n) (valueAt (n + 1))

theorem pairAt_ok (n : Nat) (h : pairAt n < 4096) :
    Good n ∧ pairAt n = (if H n == H (n + 1) then 1 else 0) := by
  unfold pairAt pairCost at h ⊢
  by_cases hc :
      valueAt n < 4096 ∧ valueAt (n + 1) < 4096 ∧
      valueAt (n + 1) ≤ valueAt n + 256 ∧
      valueAt n ≤ valueAt (n + 1) + 282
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

theorem allBlocks : Checked 133121 2048 962 := by
  have h0 : Checked 133121 0 0 := emptyCheck 133121
  have h1 : Checked 133121 32 20 := appendCheck h0 133121 20 rfl (by decide +kernel)
  have h2 : Checked 133121 64 33 := appendCheck h1 133153 13 rfl (by decide +kernel)
  have h3 : Checked 133121 96 44 := appendCheck h2 133185 11 rfl (by decide +kernel)
  have h4 : Checked 133121 128 56 := appendCheck h3 133217 12 rfl (by decide +kernel)
  have h5 : Checked 133121 160 68 := appendCheck h4 133249 12 rfl (by decide +kernel)
  have h6 : Checked 133121 192 80 := appendCheck h5 133281 12 rfl (by decide +kernel)
  have h7 : Checked 133121 224 98 := appendCheck h6 133313 18 rfl (by decide +kernel)
  have h8 : Checked 133121 256 111 := appendCheck h7 133345 13 rfl (by decide +kernel)
  have h9 : Checked 133121 288 122 := appendCheck h8 133377 11 rfl (by decide +kernel)
  have h10 : Checked 133121 320 140 := appendCheck h9 133409 18 rfl (by decide +kernel)
  have h11 : Checked 133121 352 153 := appendCheck h10 133441 13 rfl (by decide +kernel)
  have h12 : Checked 133121 384 165 := appendCheck h11 133473 12 rfl (by decide +kernel)
  have h13 : Checked 133121 416 182 := appendCheck h12 133505 17 rfl (by decide +kernel)
  have h14 : Checked 133121 448 197 := appendCheck h13 133537 15 rfl (by decide +kernel)
  have h15 : Checked 133121 480 212 := appendCheck h14 133569 15 rfl (by decide +kernel)
  have h16 : Checked 133121 512 224 := appendCheck h15 133601 12 rfl (by decide +kernel)
  have h17 : Checked 133121 544 235 := appendCheck h16 133633 11 rfl (by decide +kernel)
  have h18 : Checked 133121 576 248 := appendCheck h17 133665 13 rfl (by decide +kernel)
  have h19 : Checked 133121 608 263 := appendCheck h18 133697 15 rfl (by decide +kernel)
  have h20 : Checked 133121 640 279 := appendCheck h19 133729 16 rfl (by decide +kernel)
  have h21 : Checked 133121 672 292 := appendCheck h20 133761 13 rfl (by decide +kernel)
  have h22 : Checked 133121 704 307 := appendCheck h21 133793 15 rfl (by decide +kernel)
  have h23 : Checked 133121 736 322 := appendCheck h22 133825 15 rfl (by decide +kernel)
  have h24 : Checked 133121 768 332 := appendCheck h23 133857 10 rfl (by decide +kernel)
  have h25 : Checked 133121 800 344 := appendCheck h24 133889 12 rfl (by decide +kernel)
  have h26 : Checked 133121 832 358 := appendCheck h25 133921 14 rfl (by decide +kernel)
  have h27 : Checked 133121 864 374 := appendCheck h26 133953 16 rfl (by decide +kernel)
  have h28 : Checked 133121 896 387 := appendCheck h27 133985 13 rfl (by decide +kernel)
  have h29 : Checked 133121 928 398 := appendCheck h28 134017 11 rfl (by decide +kernel)
  have h30 : Checked 133121 960 418 := appendCheck h29 134049 20 rfl (by decide +kernel)
  have h31 : Checked 133121 992 435 := appendCheck h30 134081 17 rfl (by decide +kernel)
  have h32 : Checked 133121 1024 446 := appendCheck h31 134113 11 rfl (by decide +kernel)
  have h33 : Checked 133121 1056 458 := appendCheck h32 134145 12 rfl (by decide +kernel)
  have h34 : Checked 133121 1088 471 := appendCheck h33 134177 13 rfl (by decide +kernel)
  have h35 : Checked 133121 1120 484 := appendCheck h34 134209 13 rfl (by decide +kernel)
  have h36 : Checked 133121 1152 504 := appendCheck h35 134241 20 rfl (by decide +kernel)
  have h37 : Checked 133121 1184 520 := appendCheck h36 134273 16 rfl (by decide +kernel)
  have h38 : Checked 133121 1216 543 := appendCheck h37 134305 23 rfl (by decide +kernel)
  have h39 : Checked 133121 1248 566 := appendCheck h38 134337 23 rfl (by decide +kernel)
  have h40 : Checked 133121 1280 583 := appendCheck h39 134369 17 rfl (by decide +kernel)
  have h41 : Checked 133121 1312 602 := appendCheck h40 134401 19 rfl (by decide +kernel)
  have h42 : Checked 133121 1344 621 := appendCheck h41 134433 19 rfl (by decide +kernel)
  have h43 : Checked 133121 1376 639 := appendCheck h42 134465 18 rfl (by decide +kernel)
  have h44 : Checked 133121 1408 653 := appendCheck h43 134497 14 rfl (by decide +kernel)
  have h45 : Checked 133121 1440 670 := appendCheck h44 134529 17 rfl (by decide +kernel)
  have h46 : Checked 133121 1472 687 := appendCheck h45 134561 17 rfl (by decide +kernel)
  have h47 : Checked 133121 1504 706 := appendCheck h46 134593 19 rfl (by decide +kernel)
  have h48 : Checked 133121 1536 725 := appendCheck h47 134625 19 rfl (by decide +kernel)
  have h49 : Checked 133121 1568 735 := appendCheck h48 134657 10 rfl (by decide +kernel)
  have h50 : Checked 133121 1600 749 := appendCheck h49 134689 14 rfl (by decide +kernel)
  have h51 : Checked 133121 1632 764 := appendCheck h50 134721 15 rfl (by decide +kernel)
  have h52 : Checked 133121 1664 781 := appendCheck h51 134753 17 rfl (by decide +kernel)
  have h53 : Checked 133121 1696 794 := appendCheck h52 134785 13 rfl (by decide +kernel)
  have h54 : Checked 133121 1728 809 := appendCheck h53 134817 15 rfl (by decide +kernel)
  have h55 : Checked 133121 1760 828 := appendCheck h54 134849 19 rfl (by decide +kernel)
  have h56 : Checked 133121 1792 844 := appendCheck h55 134881 16 rfl (by decide +kernel)
  have h57 : Checked 133121 1824 856 := appendCheck h56 134913 12 rfl (by decide +kernel)
  have h58 : Checked 133121 1856 873 := appendCheck h57 134945 17 rfl (by decide +kernel)
  have h59 : Checked 133121 1888 891 := appendCheck h58 134977 18 rfl (by decide +kernel)
  have h60 : Checked 133121 1920 909 := appendCheck h59 135009 18 rfl (by decide +kernel)
  have h61 : Checked 133121 1952 924 := appendCheck h60 135041 15 rfl (by decide +kernel)
  have h62 : Checked 133121 1984 937 := appendCheck h61 135073 13 rfl (by decide +kernel)
  have h63 : Checked 133121 2016 947 := appendCheck h62 135105 10 rfl (by decide +kernel)
  have h64 : Checked 133121 2048 962 := appendCheck h63 135137 15 rfl (by decide +kernel)
  exact h64

theorem sharp (i j d : Nat)
    (h : valueAt i < 4096 ∧ valueAt j < 4096 ∧
      valueAt i = valueAt j + d) :
    H i = H j + d := by
  rw [(valueAt_ok i h.1).2, (valueAt_ok j h.2.1).2]
  exact h.2.2

theorem sharp_1 : H 135111 = H 135112 + 282 := by
  exact sharp 135111 135112 282 (by decide +kernel)

theorem sharp_2 : H 133895 = H 133894 + 256 := by
  exact sharp 133895 133894 256 (by decide +kernel)

theorem result (r : Nat → Nat → State) (e : r = run) :
    let f := fun n : Nat => (r 500 n).2.1 + (r 500 n).2.2
    let A := fun n : Nat =>
      f (n + 1) ≤ f n + 256 ∧ f n ≤ f (n + 1) + 282
    (∀ n : Nat, 133121 ≤ n → n ≤ 135168 →
      (r 500 n).1 = 1 ∧ (r 500 (n + 1)).1 = 1 ∧ A n) ∧
    f 135111 = f 135112 + 282 ∧
    f 133895 = f 133894 + 256 ∧
    ((List.range 2048).filter
      (fun i => f (133121 + i) == f (133121 + i + 1))).length = 962 := by
  subst r
  have hv := checked_sound allBlocks (by decide)
  refine ⟨?_, sharp_1, sharp_2, hv.2⟩
  intro n hn hn'
  have hu : n < 135169 := Nat.lt_succ_of_le hn'
  exact hv.1 n hn hu

end CertProof

theorem Conjectures.Collatz.AdjacentWindows0065Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let H := fun n : Nat => (run 500 n).2.1 + (run 500 n).2.2; let A := fun n : Nat => H (n+1) ≤ H n + 256 ∧ H n ≤ H (n+1) + 282; (∀ n : Nat, 133121 ≤ n → n ≤ 135168 → (run 500 n).1 = 1 ∧ (run 500 (n+1)).1 = 1 ∧ A n) ∧ H 135111 = H 135112 + 282 ∧ H 133895 = H 133894 + 256 ∧ ((List.range 2048).filter (fun i => H (133121+i) == H (133121+i+1))).length = 962) := by
  intro step run
  exact CertProof.result run rfl
