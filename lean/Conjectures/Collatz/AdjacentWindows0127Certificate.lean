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
  (H (n + 1) ≤ H n + 230 ∧ H n ≤ H (n + 1) + 230)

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
  if x < 1024 ∧ y < 1024 ∧ y ≤ x + 230 ∧ x ≤ y + 230 then
    (if x == y then 1 else 0)
  else 1024

noncomputable def pairAt (n : Nat) : Nat :=
  pairCost (valueAt n) (valueAt (n + 1))

theorem pairAt_ok (n : Nat) (h : pairAt n < 1024) :
    Good n ∧ pairAt n = (if H n == H (n + 1) then 1 else 0) := by
  unfold pairAt pairCost at h ⊢
  by_cases hc :
      valueAt n < 1024 ∧ valueAt (n + 1) < 1024 ∧
      valueAt (n + 1) ≤ valueAt n + 230 ∧
      valueAt n ≤ valueAt (n + 1) + 230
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

theorem allBlocks : Checked 260097 2048 962 := by
  have h0 : Checked 260097 0 0 := emptyCheck 260097
  have h1 : Checked 260097 32 12 := appendCheck h0 260097 12 rfl (by decide +kernel)
  have h2 : Checked 260097 64 25 := appendCheck h1 260129 13 rfl (by decide +kernel)
  have h3 : Checked 260097 96 43 := appendCheck h2 260161 18 rfl (by decide +kernel)
  have h4 : Checked 260097 128 58 := appendCheck h3 260193 15 rfl (by decide +kernel)
  have h5 : Checked 260097 160 71 := appendCheck h4 260225 13 rfl (by decide +kernel)
  have h6 : Checked 260097 192 84 := appendCheck h5 260257 13 rfl (by decide +kernel)
  have h7 : Checked 260097 224 96 := appendCheck h6 260289 12 rfl (by decide +kernel)
  have h8 : Checked 260097 256 109 := appendCheck h7 260321 13 rfl (by decide +kernel)
  have h9 : Checked 260097 288 122 := appendCheck h8 260353 13 rfl (by decide +kernel)
  have h10 : Checked 260097 320 142 := appendCheck h9 260385 20 rfl (by decide +kernel)
  have h11 : Checked 260097 352 155 := appendCheck h10 260417 13 rfl (by decide +kernel)
  have h12 : Checked 260097 384 169 := appendCheck h11 260449 14 rfl (by decide +kernel)
  have h13 : Checked 260097 416 184 := appendCheck h12 260481 15 rfl (by decide +kernel)
  have h14 : Checked 260097 448 205 := appendCheck h13 260513 21 rfl (by decide +kernel)
  have h15 : Checked 260097 480 221 := appendCheck h14 260545 16 rfl (by decide +kernel)
  have h16 : Checked 260097 512 235 := appendCheck h15 260577 14 rfl (by decide +kernel)
  have h17 : Checked 260097 544 246 := appendCheck h16 260609 11 rfl (by decide +kernel)
  have h18 : Checked 260097 576 263 := appendCheck h17 260641 17 rfl (by decide +kernel)
  have h19 : Checked 260097 608 278 := appendCheck h18 260673 15 rfl (by decide +kernel)
  have h20 : Checked 260097 640 293 := appendCheck h19 260705 15 rfl (by decide +kernel)
  have h21 : Checked 260097 672 315 := appendCheck h20 260737 22 rfl (by decide +kernel)
  have h22 : Checked 260097 704 327 := appendCheck h21 260769 12 rfl (by decide +kernel)
  have h23 : Checked 260097 736 339 := appendCheck h22 260801 12 rfl (by decide +kernel)
  have h24 : Checked 260097 768 354 := appendCheck h23 260833 15 rfl (by decide +kernel)
  have h25 : Checked 260097 800 365 := appendCheck h24 260865 11 rfl (by decide +kernel)
  have h26 : Checked 260097 832 378 := appendCheck h25 260897 13 rfl (by decide +kernel)
  have h27 : Checked 260097 864 399 := appendCheck h26 260929 21 rfl (by decide +kernel)
  have h28 : Checked 260097 896 416 := appendCheck h27 260961 17 rfl (by decide +kernel)
  have h29 : Checked 260097 928 430 := appendCheck h28 260993 14 rfl (by decide +kernel)
  have h30 : Checked 260097 960 444 := appendCheck h29 261025 14 rfl (by decide +kernel)
  have h31 : Checked 260097 992 457 := appendCheck h30 261057 13 rfl (by decide +kernel)
  have h32 : Checked 260097 1024 473 := appendCheck h31 261089 16 rfl (by decide +kernel)
  have h33 : Checked 260097 1056 491 := appendCheck h32 261121 18 rfl (by decide +kernel)
  have h34 : Checked 260097 1088 504 := appendCheck h33 261153 13 rfl (by decide +kernel)
  have h35 : Checked 260097 1120 517 := appendCheck h34 261185 13 rfl (by decide +kernel)
  have h36 : Checked 260097 1152 532 := appendCheck h35 261217 15 rfl (by decide +kernel)
  have h37 : Checked 260097 1184 550 := appendCheck h36 261249 18 rfl (by decide +kernel)
  have h38 : Checked 260097 1216 562 := appendCheck h37 261281 12 rfl (by decide +kernel)
  have h39 : Checked 260097 1248 579 := appendCheck h38 261313 17 rfl (by decide +kernel)
  have h40 : Checked 260097 1280 593 := appendCheck h39 261345 14 rfl (by decide +kernel)
  have h41 : Checked 260097 1312 611 := appendCheck h40 261377 18 rfl (by decide +kernel)
  have h42 : Checked 260097 1344 624 := appendCheck h41 261409 13 rfl (by decide +kernel)
  have h43 : Checked 260097 1376 643 := appendCheck h42 261441 19 rfl (by decide +kernel)
  have h44 : Checked 260097 1408 657 := appendCheck h43 261473 14 rfl (by decide +kernel)
  have h45 : Checked 260097 1440 668 := appendCheck h44 261505 11 rfl (by decide +kernel)
  have h46 : Checked 260097 1472 689 := appendCheck h45 261537 21 rfl (by decide +kernel)
  have h47 : Checked 260097 1504 706 := appendCheck h46 261569 17 rfl (by decide +kernel)
  have h48 : Checked 260097 1536 722 := appendCheck h47 261601 16 rfl (by decide +kernel)
  have h49 : Checked 260097 1568 736 := appendCheck h48 261633 14 rfl (by decide +kernel)
  have h50 : Checked 260097 1600 750 := appendCheck h49 261665 14 rfl (by decide +kernel)
  have h51 : Checked 260097 1632 764 := appendCheck h50 261697 14 rfl (by decide +kernel)
  have h52 : Checked 260097 1664 781 := appendCheck h51 261729 17 rfl (by decide +kernel)
  have h53 : Checked 260097 1696 793 := appendCheck h52 261761 12 rfl (by decide +kernel)
  have h54 : Checked 260097 1728 807 := appendCheck h53 261793 14 rfl (by decide +kernel)
  have h55 : Checked 260097 1760 823 := appendCheck h54 261825 16 rfl (by decide +kernel)
  have h56 : Checked 260097 1792 839 := appendCheck h55 261857 16 rfl (by decide +kernel)
  have h57 : Checked 260097 1824 855 := appendCheck h56 261889 16 rfl (by decide +kernel)
  have h58 : Checked 260097 1856 874 := appendCheck h57 261921 19 rfl (by decide +kernel)
  have h59 : Checked 260097 1888 886 := appendCheck h58 261953 12 rfl (by decide +kernel)
  have h60 : Checked 260097 1920 904 := appendCheck h59 261985 18 rfl (by decide +kernel)
  have h61 : Checked 260097 1952 919 := appendCheck h60 262017 15 rfl (by decide +kernel)
  have h62 : Checked 260097 1984 931 := appendCheck h61 262049 12 rfl (by decide +kernel)
  have h63 : Checked 260097 2016 945 := appendCheck h62 262081 14 rfl (by decide +kernel)
  have h64 : Checked 260097 2048 962 := appendCheck h63 262113 17 rfl (by decide +kernel)
  exact h64

theorem sharp (i j d : Nat)
    (h : valueAt i < 1024 ∧ valueAt j < 1024 ∧
      valueAt i = valueAt j + d) :
    H i = H j + d := by
  rw [(valueAt_ok i h.1).2, (valueAt_ok j h.2.1).2]
  exact h.2.2

theorem sharp_1 : H 260947 = H 260948 + 230 := by
  exact sharp 260947 260948 230 (by decide +kernel)

theorem sharp_2 : H 260945 = H 260944 + 230 := by
  exact sharp 260945 260944 230 (by decide +kernel)

theorem result (r : Nat → Nat → State) (e : r = run) :
    let f := fun n : Nat => (r 500 n).2.1 + (r 500 n).2.2
    let A := fun n : Nat =>
      f (n + 1) ≤ f n + 230 ∧ f n ≤ f (n + 1) + 230
    (∀ n : Nat, 260097 ≤ n → n ≤ 262144 →
      (r 500 n).1 = 1 ∧ (r 500 (n + 1)).1 = 1 ∧ A n) ∧
    f 260947 = f 260948 + 230 ∧
    f 260945 = f 260944 + 230 ∧
    ((List.range 2048).filter
      (fun i => f (260097 + i) == f (260097 + i + 1))).length = 962 := by
  subst r
  have hv := checked_sound allBlocks (by decide)
  refine ⟨?_, sharp_1, sharp_2, hv.2⟩
  intro n hn hn'
  have hu : n < 262145 := Nat.lt_succ_of_le hn'
  exact hv.1 n hn hu

end CertProof

theorem Conjectures.Collatz.AdjacentWindows0127Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let H := fun n : Nat => (run 500 n).2.1 + (run 500 n).2.2; let A := fun n : Nat => H (n+1) ≤ H n + 230 ∧ H n ≤ H (n+1) + 230; (∀ n : Nat, 260097 ≤ n → n ≤ 262144 → (run 500 n).1 = 1 ∧ (run 500 (n+1)).1 = 1 ∧ A n) ∧ H 260947 = H 260948 + 230 ∧ H 260945 = H 260944 + 230 ∧ ((List.range 2048).filter (fun i => H (260097+i) == H (260097+i+1))).length = 962) := by
  intro step run
  exact CertProof.result run rfl
