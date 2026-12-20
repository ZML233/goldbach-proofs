import Conjectures.Oeis.A240088.Matrices

-- SPDX-License-Identifier: Apache-2.0

namespace Polygonal345.Plane

inductive Move where
  | back3 | back2 | back1 | start | u1 | u2 | next3 | next4 | next5

def Move.den : Move → ℤ
  | .back3 => 27
  | .back2 => 9
  | .back1 => 3
  | .start => 1
  | .u1 => 3
  | .u2 => 9
  | .next3 => 27
  | .next4 => 81
  | .next5 => 243

def Move.mat (s : Sector) : Move → M
  | .back3 => match s with
    | .up => ⟨⟨9,12,60⟩,⟨-12,17,4⟩,⟨6,14,-11⟩⟩
    | _ => ⟨⟨27,0,0⟩,⟨0,-23,20⟩,⟨0,10,23⟩⟩
  | .back2 => match s with
    | .up => ⟨⟨0,15,-6⟩,⟨3,-2,-10⟩,⟨3,1,5⟩⟩
    | _ => ⟨⟨9,0,0⟩,⟨0,-7,-8⟩,⟨0,-4,7⟩⟩
  | .back1 => ⟨⟨3,0,0⟩,⟨0,-1,4⟩,⟨0,2,1⟩⟩
  | .start => ⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩
  | .u1 => ⟨⟨0,-3,6⟩,⟨1,-2,-2⟩,⟨1,1,1⟩⟩
  | .u2 => ⟨⟨3,12,12⟩,⟨-4,-1,8⟩,⟨2,-4,5⟩⟩
  | .next3 => match s with
    | .back => ⟨⟨9,36,36⟩,⟨4,-17,28⟩,⟨10,-2,-11⟩⟩
    | _ => ⟨⟨24,-21,6⟩,⟨7,22,-14⟩,⟨1,7,25⟩⟩
  | .next4 => match s with
    | .back => ⟨⟨48,39,-150⟩,⟨-19,74,2⟩,⟨23,17,53⟩⟩
    | _ => ⟨⟨-15,-24,192⟩,⟨8,-79,-16⟩,⟨32,8,17⟩⟩
  | .next5 => match s with
    | .back => ⟨⟨195,-120,312⟩,⟨40,-143,-260⟩,⟨52,130,-95⟩⟩
    | _ => ⟨⟨168,285,150⟩,⟨-95,118,190⟩,⟨25,-95,193⟩⟩

variable {n : ℕ} {u : Sector} {z w r : V} {m : M} {p d : ℤ}

set_option maxHeartbeats 1200000 in
theorem Domain.lift (h : Domain n u z) (hn : ¬ Rep n) (k : Move) :
    Lift n z k.den (k.mat u) := by
  have h₀ : Lift n z 1 (Move.start.mat u) := by
    refine ⟨z, h.pt, ?_⟩
    simp [Move.mat, M.act, V.scale, V.dot]
  have hr : Lift n z 1 ⟨⟨1,0,0⟩,⟨0,-1,0⟩,⟨0,0,1⟩⟩ := by
    refine ⟨⟨z.x,-z.b,z.y⟩, Sol.negB h.pt, ?_⟩
    simp [M.act, V.scale, V.dot]
  have h₁ : Lift n z 3 (Move.back1.mat u) := Lift.turn .Z hn h (by decide) hr
    (by cases u <;> decide) (by cases u <;> decide)
  have h₂ : Lift n z 3 (Move.u1.mat u) := Lift.turn .U hn h (by decide) h₀
    (by cases u <;> decide) (by cases u <;> decide)
  have h₃ : Lift n z 9 (Move.u2.mat u) := Lift.turn .U hn h (by decide) h₂
    (by cases u <;> decide) (by cases u <;> decide)
  cases u with
  | up =>
    have h₄ : Lift n z 9 (Move.back2.mat .up) :=
      Lift.turn .U hn h (by decide) h₁ (by decide) (by decide)
    have h₅ : Lift n z 27 (Move.back3.mat .up) :=
      Lift.turn .U hn h (by decide) h₄ (by decide) (by decide)
    have h₆ : Lift n z 27 (Move.next3.mat .up) :=
      Lift.turn .U hn h (by decide) h₃ (by decide) (by decide)
    have h₇ : Lift n z 81 (Move.next4.mat .up) :=
      Lift.turn .U hn h (by decide) h₆ (by decide) (by decide)
    have h₈ : Lift n z 243 (Move.next5.mat .up) :=
      Lift.turn .U hn h (by decide) h₇ (by decide) (by decide)
    cases k
    · exact h₅
    · exact h₄
    · exact h₁
    · exact h₀
    · exact h₂
    · exact h₃
    · exact h₆
    · exact h₇
    · exact h₈
  | both =>
    have h₄ : Lift n z 9 (Move.back2.mat .both) :=
      Lift.turn .F hn h (by decide) h₁ (by decide) (by decide)
    have h₅ : Lift n z 27 (Move.back3.mat .both) :=
      Lift.turn .Z hn h (by decide) h₄ (by decide) (by decide)
    have h₆ : Lift n z 27 (Move.next3.mat .both) :=
      Lift.turn .U hn h (by decide) h₃ (by decide) (by decide)
    have h₇ : Lift n z 81 (Move.next4.mat .both) :=
      Lift.turn .U hn h (by decide) h₆ (by decide) (by decide)
    have h₈ : Lift n z 243 (Move.next5.mat .both) :=
      Lift.turn .U hn h (by decide) h₇ (by decide) (by decide)
    cases k
    · exact h₅
    · exact h₄
    · exact h₁
    · exact h₀
    · exact h₂
    · exact h₃
    · exact h₆
    · exact h₇
    · exact h₈
  | back =>
    have h₄ : Lift n z 9 (Move.back2.mat .back) :=
      Lift.turn .F hn h (by decide) h₁ (by decide) (by decide)
    have h₅ : Lift n z 27 (Move.back3.mat .back) :=
      Lift.turn .Z hn h (by decide) h₄ (by decide) (by decide)
    have h₆ : Lift n z 27 (Move.next3.mat .back) :=
      Lift.turn .Z hn h (by decide) h₃ (by decide) (by decide)
    have h₇ : Lift n z 81 (Move.next4.mat .back) :=
      Lift.turn .U hn h (by decide) h₆ (by decide) (by decide)
    have h₈ : Lift n z 243 (Move.next5.mat .back) :=
      Lift.turn .U hn h (by decide) h₇ (by decide) (by decide)
    cases k
    · exact h₅
    · exact h₄
    · exact h₁
    · exact h₀
    · exact h₂
    · exact h₃
    · exact h₆
    · exact h₇
    · exact h₈

structure Witness where
  s : Move
  m : M
  k : V

def Valid (p : ℤ) (u : Sector) (r : V) (a : Witness) : Prop :=
  Gram p a.m ∧ cuts u (a.m.bound.row (a.s.mat u)) = true ∧
  Multiple p (a.m.a.row (a.s.mat u)) r a.k.x ∧
  Multiple p (a.m.b.row (a.s.mat u)) r a.k.b ∧
  Multiple p (a.m.c.row (a.s.mat u)) r a.k.y

instance (p : ℤ) (u : Sector) (r : V) (a : Witness) : Decidable (Valid p u r a) :=
  by unfold Valid; infer_instance

lemma Move.coprime (s : Move) (hp : p % 3 ≠ 0) : IsCoprime p s.den := by
  have h := (primeToThree hp).symm
  cases s
  · exact h.pow_right (n := 3)
  · exact h.pow_right (n := 2)
  · exact h.pow_right (n := 1)
  · exact h.pow_right (n := 0)
  · exact h.pow_right (n := 1)
  · exact h.pow_right (n := 2)
  · exact h.pow_right (n := 3)
  · exact h.pow_right (n := 4)
  · exact h.pow_right (n := 5)

theorem Valid.forbid {a : Witness} (ha : Valid p u r a) (hp : 0 < p) (hc : p % 3 ≠ 0)
    (h : Domain n u z) (hn : ¬ Rep n) : ¬ p ∣ r.dot z := by
  intro hr
  obtain ⟨w, hw, he⟩ := h.lift hn a.s
  rcases ha with ⟨hg, hb, h₁, h₂, h₃⟩
  have aux (t : V) (k : ℤ) (hh : Multiple p (t.row (a.s.mat u)) r k) : p ∣ t.dot w := by
    have hd := hh.div hr
    rw [V.dot_row, he, V.dot_scale] at hd
    exact (a.s.coprime hc).dvd_of_dvd_mul_left hd
  have h₄ := hg.pos hp hc hw hn (aux _ _ h₁) (aux _ _ h₂) (aux _ _ h₃)
  have h₅ := h.nonpos hb
  rw [V.dot_row, he, V.dot_scale] at h₅
  have hd : 0 < a.s.den := by cases a.s <;> decide
  have h₆ : 0 < a.m.bound.dot w := by
    rw [show a.m.bound.dot w = a.m.a.dot w + 3 * a.m.b.dot w by
      unfold M.bound V.dot; ring]
    exact h₄
  exact (mul_pos hd h₆).not_ge h₅

end Polygonal345.Plane

namespace Polygonal345.Plane

variable {c : Chart} {p n : ℕ} {z : V} {u : Sector} {full : Bool}

def rowsOK (p : ℕ) (u : Sector) (c : Chart) : ℕ → List Witness → Bool
  | i, [] => i == p
  | i, a :: l => decide (Valid p u (c.row i) a) && rowsOK p u c (i + 1) l

theorem rowsOK.some {i j : ℕ} {l : List Witness}
    (h : rowsOK p u c i l = true) (hi : i ≤ j) (hj : j < p) :
    ∃ a, Valid p u (c.row j) a := by
  induction l generalizing i with
  | nil => simp only [rowsOK, beq_iff_eq] at h; omega
  | cons a l ih =>
    simp only [rowsOK, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases he : i = j
    · subst i
      exact ⟨a,h.1⟩
    exact ih h.2 (by omega)

structure Table where
  chart : Chart
  infinity : Witness
  data : List Witness

def Table.check (p : ℕ) (full : Bool) (u : Sector) (w : Table) : Bool :=
  decide (Shape p w.chart) && (!full || decide (Valid p u w.chart.A w.infinity)) &&
    rowsOK p u w.chart 0 w.data

theorem Table.exclude [Fact p.Prime] (hp : 3 < p) (hc : (p : ℤ) % 3 ≠ 0)
    {w : Table} (h : Table.check p full u w = true)
    (hd : Domain n u z) (hn : ¬ Rep n) : Excluded p full n := by
  simp only [Table.check, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  obtain ⟨⟨hs, ha⟩, ht⟩ := h
  have h₀ {r : V} {a : Witness} (hv : Valid p u r a) : (r.dot z : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hv.forbid (by omega) hc hd hn
  have h₁ : (w.chart.d : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.dvd_iff_emod_eq_zero]
    exact hs.1
  apply discrim hp (w.chart.A.dot z) (w.chart.B.dot z) (w.chart.C.dot z) w.chart.d _ h₁
  · have he := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (hs.vanish z)
    unfold Chart.disc at he
    rw [hd.pt.1] at he
    push_cast at he
    linear_combination he
  · intro t
    obtain ⟨a,hv⟩ := rowsOK.some ht (Nat.zero_le _) t.val_lt
    have hv' := h₀ hv
    rw [show (w.chart.row t.val).dot z = w.chart.A.dot z * (t.val : ℤ) ^ 2 +
      w.chart.B.dot z * t.val + w.chart.C.dot z by simp only [Chart.row, V.dot]; ring] at hv'
    push_cast at hv'
    simpa only [ZMod.natCast_zmod_val] using hv'
  · intro hf
    rcases ha with hf' | hv
    · simp [hf] at hf'
    exact h₀ hv

theorem byTables (hp : p.Prime) (hl : 3 < p) (hc : (p : ℤ) % 3 ≠ 0)
    (t : Sector → Table) (ha : Table.check p full .up (t .up) = true)
    (hb : Table.check p full .both (t .both) = true)
    (he : Table.check p full .back (t .back) = true)
    (n : ℕ) (hn : ¬ Rep n) : Excluded p full n := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨z,s,h⟩ := domain_exists n hn
  cases s
  · exact Table.exclude hl hc ha h hn
  · exact Table.exclude hl hc hb h hn
  · exact Table.exclude hl hc he h hn

end Polygonal345.Plane

namespace Polygonal345.Plane

/- The bits of one period, copied 2^k times. -/
def tiles (p m : ℕ) : ℕ → ℕ
  | 0 => m
  | k + 1 => let b := tiles p m k; b ||| (b <<< (p * 2 ^ k))

theorem tiles_bit {p m n k : ℕ} (hs : m.testBit (n % p) = true)
    (hl : n < p * 2 ^ k) : (tiles p m k).testBit n = true := by
  induction k generalizing n with
  | zero =>
    simp only [pow_zero, mul_one] at hl
    rwa [tiles, ← Nat.mod_eq_of_lt hl]
  | succ k ih =>
    rw [pow_succ, ← mul_assoc] at hl
    rw [tiles, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true]
    by_cases h : n < p * 2 ^ k
    · exact Or.inl (ih hs h)
    right
    have h₁ : n - p * 2 ^ k + p * 2 ^ k = n := by omega
    have h₂ : (n - p * 2 ^ k) % p = n % p := by
      have hm := congrArg (fun i => i % p) h₁
      simpa only [Nat.add_mul_mod_self_left] using hm
    rw [Bool.and_eq_true]
    exact ⟨decide_eq_true (by omega), ih (by rwa [h₂]) (by omega)⟩

def test (p : ℕ) (f : Bool) (m e : ℕ) (a : ZMod p) : Bool :=
  let s := -2 * (6 * a + 1)
  m.testBit (a.val * e % p) || (f && (s == 0)) || (s ^ (p / 2) == 1)

theorem test_bit {p m n e : ℕ} {f : Bool} (hp : Nat.Prime p) (hp' : 3 < p)
    (h : Excluded p f n) (hc : ∀ a : ZMod p, test p f m e a = true) :
    m.testBit (n * e % p) = true := by
  have : Fact p.Prime := ⟨hp⟩
  have ht := hc n
  simp only [test, ZMod.val_natCast, Nat.mod_mul_mod,
    Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at ht
  rcases ht with ((ht | ⟨hf, he⟩) | ht)
  · exact ht
  · have hs : IsSquare (-2 * (6 * (n : ZMod p) + 1)) := by rw [he]; exact IsSquare.zero
    have hf' := (h hs).1
    simp [hf] at hf'
  · have h₀ : -2 * (6 * (n : ZMod p) + 1) ≠ 0 := by
      intro he
      rw [he, zero_pow (by omega : p / 2 ≠ 0)] at ht
      exact zero_ne_one ht
    exact (h₀ (h ((ZMod.euler_criterion p h₀).mpr ht)).2).elim

theorem coarse {p m n r d q : ℕ} (h : m.testBit (n * 1 % p) = true)
    (he : n = r + d * q) (hd : p ∣ d) : m.testBit (r % p) = true := by
  obtain ⟨c,ec⟩ := hd
  rwa [he, mul_one, ec, mul_assoc, Nat.add_mul_mod_self_left] at h

def offset (p m e k r : ℕ) : ℕ := tiles p m k >>> (r * e % p)

theorem fine {p m e n r q d k t : ℕ} (hp : 0 < p)
    (h : m.testBit (n * e % p) = true) (he : n = r + d * q)
    (hd : d * e % p = 1) (ht : q < t) (hk : p + t ≤ p * 2 ^ k) :
    (offset p m e k r).testBit q = true := by
  have h₁ : n * e % p = (r * e % p + q) % p := by
    rw [he, add_mul, show d * q * e = q * (d * e) by ring, Nat.add_mod, Nat.mul_mod q,
      hd, mul_one, Nat.mod_mod, Nat.add_mod_mod]
  rw [offset, Nat.testBit_shiftRight]
  exact tiles_bit (by rwa [← h₁]) (by have := Nat.mod_lt (r * e) hp; omega)

def checkSlab (low : ℕ → Bool) (high : ℕ → ℕ) (t lo : ℕ) (j : ℕ) : Bool :=
  !low (j + lo) || ((high (j + lo) &&& ((1 <<< t : ℕ) - 1)) == 0)

theorem slab {low : ℕ → Bool} {high : ℕ → ℕ} {t lo len r q : ℕ}
    (h : ∀ j : Fin len, checkSlab low high t lo j.val = true)
    (hr : lo ≤ r) (hl : r < lo + len) (hq : q < t)
    (h₀ : low r = true) (h₁ : (high r).testBit q = true) : False := by
  have he := h ⟨r - lo,by omega⟩
  simp only [checkSlab, Nat.sub_add_cancel hr, h₀, Bool.not_true,
    Bool.false_or, beq_iff_eq] at he
  have hb := congrArg (fun v : ℕ => v.testBit q) he
  have h₂ : (0 : ℕ).testBit q = false := Nat.testBit_eq_false_of_lt (Nat.two_pow_pos _)
  simp only [Nat.testBit_and, h₁, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one,
    decide_eq_true hq, Bool.and_self, h₂] at hb
  contradiction

end Polygonal345.Plane

namespace Polygonal345.Plane

def low (r : ℕ) : Bool :=
  (9 : ℕ).testBit (r % 5) &&
  (81 : ℕ).testBit (r % 7) &&
  (1166 : ℕ).testBit (r % 11) &&
  (1937 : ℕ).testBit (r % 13)

def high (r : ℕ) : ℕ :=
  (offset 17 95136 5 21 r) &&&
  (offset 19 311996 12 21 r) &&&
  (offset 23 5661959 5 20 r) &&&
  (offset 29 51099459 12 20 r) &&&
  (offset 31 1901864045 20 20 r) &&&
  (offset 37 8034280525 26 20 r) &&&
  (offset 41 2137019678026 14 19 r) &&&
  (offset 43 8230702001300 38 19 r) &&&
  (offset 47 110881763555221 45 19 r) &&&
  (offset 53 3493236461527689 30 19 r) &&&
  (offset 59 312652936682874228 53 19 r) &&&
  (offset 61 61999768686426835 41 19 r) &&&
  (offset 67 11659094471584138712 10 19 r) &&&
  (offset 71 1596694075927428977521 69 19 r) &&&
  (offset 73 9079807298818576446690 57 19 r) &&&
  (offset 79 127855193997040545103151 48 18 r) &&&
  (offset 83 209219222754731280841172 10 18 r) &&&
  (offset 89 72007426629349411334090142 17 18 r) &&&
  (offset 97 86209410713034211098474965858 92 18 r) &&&
  (offset 101 832877655034520473313475134121 92 18 r) &&&
  (offset 103 4885077547286506223617587840211 76 18 r) &&&
  (offset 107 102916208776372296574742944935834 49 18 r) &&&
  (offset 109 44003536375176760130913320541009 12 18 r) &&&
  (offset 113 5304649633378124835956860219269446 24 18 r) &&&
  (offset 191 1830546415072243119969041697996807753297586118831512248169 49 17 r) &&&
  (offset 157 113082718449501257739471718727422493464909872539 33 17 r) &&&
  (offset 131 857076885764836421935192443003814400962 34 18 r) &&&
  (offset 163 2827675928265393407245331504408561625776883090288 146 17 r) &&&
  (offset 127 110349027902546598534113852293817974693 22 18 r)


end Polygonal345.Plane
