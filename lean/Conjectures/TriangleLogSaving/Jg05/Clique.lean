import Conjectures.TriangleLogSaving.Jg05.Base
import Conjectures.TriangleLogSaving.Jg05.C0
import Conjectures.TriangleLogSaving.Jg05.C1
import Conjectures.TriangleLogSaving.Jg05.C2
import Conjectures.TriangleLogSaving.Jg05.C3
import Conjectures.TriangleLogSaving.Jg05.C4

namespace Conjectures.TriangleLogSaving.Jg05Proof
open Finset Matrix
open scoped BigOperators

/-! ## Pure Algebra + Packed-Lane Soundness + Clique Recovery (ZERO heavy decide) -/

private abbrev V5 := Fin 5 → ℤ
private def ofV5 (a : V5) : T5 := (a 0, a 1, a 2, a 3, a 4)

private theorem int_natAbs_cast (z : ℤ) : (z.natAbs : ℤ) = |z| := by
  cases z with
  | ofNat n => simp
  | negSucc n => rw [Int.natAbs_negSucc, abs_of_neg (Int.negSucc_lt_zero n)]; simp [Int.negSucc_eq]

private theorem foldl_mask_vec (L : List ℕ) (x : ℕ) (l : Fin 5) (a : ℤ) :
    (L.map fun r => (kMask r, vec r l)).foldl (fun acc p => if p.1.testBit x then acc + p.2 else acc) a =
      a + (L.map fun r => if (kMask r).testBit x then vec r l else 0).sum := by
  induction L generalizing a with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons, List.foldl_cons, List.sum_cons, ih]
    split_ifs <;> ring

private theorem v5_orth_sum (l : Fin 5) {x : ℕ} (hx : x ∈ D) :
    (∑ r ∈ Finset.range 177, if x ∈ kRow r then vec r l else 0) = c5Val l := by
  rw [← dPt_image] at hx
  obtain ⟨j, _, rfl⟩ := mem_image.mp hx
  have h0 := List.all_eq_true.mp v5_orth_all l (List.mem_finRange l)
  unfold v5OrthCheckFast at h0
  have hc := beq_iff_eq.mp (List.all_eq_true.mp h0 (dPt j) (dPt_mem_dPtsList j))
  rw [foldl_mask_vec, zero_add] at hc
  rw [← hc, show Finset.range 177 = (List.range 177).toFinset from (List.toFinset_range 177).symm,
    List.sum_toFinset _ List.nodup_range]
  exact congrArg List.sum (List.map_congr_left fun r _ => by simp [kRow, decode, dPt_mem j])

set_option maxRecDepth 2048 in
private theorem v5_linear_rel (d : ℕ → ℝ) (hz : ∑ x ∈ D, d x = 0) (l : Fin 5) :
    (∑ r ∈ Finset.range 177, (vec r l : ℝ) * (∑ x ∈ kRow r, d x)) = 0 := by
  calc ∑ r ∈ Finset.range 177, (vec r l : ℝ) * (∑ x ∈ kRow r, d x)
      = ∑ r ∈ Finset.range 177, ∑ x ∈ D, (if x ∈ kRow r then (vec r l : ℝ) else 0) * d x := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [kRow, decode, Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x hx => ?_
        simp only [mem_filter]
        cases (kMask r).testBit x <;> simp [hx]
    _ = ∑ x ∈ D, (∑ r ∈ Finset.range 177, if x ∈ kRow r then (vec r l : ℝ) else 0) * d x := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => by rw [Finset.sum_mul]
    _ = ∑ x ∈ D, (c5Val l : ℝ) * d x := by
        refine Finset.sum_congr rfl fun x hx => ?_
        have h := congrArg (Int.cast : ℤ → ℝ) (v5_orth_sum l hx)
        push_cast at h
        rw [show (∑ r ∈ Finset.range 177, if x ∈ kRow r then (vec r l : ℝ) else 0) = (c5Val l : ℝ) by
          simpa only [apply_ite (Int.cast : ℤ → ℝ), Int.cast_zero] using h]
    _ = (c5Val l : ℝ) * (∑ x ∈ D, d x) := by rw [← Finset.mul_sum]
    _ = 0 := by rw [hz, mul_zero]

private theorem lanes_bound (l : Fin 5) : |lanes l| * (10 * 2 ^ 96) ≤ bias := by
  have h : (((lanes l).natAbs * (10 * 2 ^ 96) : ℕ) : ℤ) ≤ ((heads + steps : ℕ) : ℤ) :=
    Int.ofNat_le.mpr (lanes_bound_nat l)
  push_cast at h
  have hnum : (10 * 2 ^ 96 : ℤ) = 792281625142643375935439503360 := by norm_num
  unfold bias
  push_cast
  linarith

private def bil (a b : V5) : ℤ :=
  a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3 + a 4 * b 4

private def small (a : V5) : Bool :=
  decide ((a 0).natAbs ≤ bound96Nat) && decide ((a 1).natAbs ≤ bound96Nat) &&
  decide ((a 2).natAbs ≤ bound96Nat) && decide ((a 3).natAbs ≤ bound96Nat) &&
  decide ((a 4).natAbs ≤ bound96Nat)

private theorem small_abs {a : V5} (h : small a = true) (l : Fin 5) : |a l| ≤ 2 ^ 96 := by
  simp only [small, Bool.and_eq_true, decide_eq_true_eq] at h
  have hle : (a l).natAbs ≤ bound96Nat := by fin_cases l <;> simp_all
  have hZ : (((a l).natAbs : ℕ) : ℤ) ≤ ((bound96Nat : ℕ) : ℤ) := Int.ofNat_le.mpr hle
  rw [int_natAbs_cast] at hZ
  simpa [bound96Nat] using hZ

private theorem signed_of_small {a : V5} (ha : small a = true) :
    0 ≤ bias + 2 * bil a lanes ∧ 0 ≤ bias - 2 * bil a lanes := by
  have hb (l : Fin 5) : |2 * (a l * lanes l)| ≤ bias / 5 := by
    have h1 := mul_le_mul_of_nonneg_right (small_abs ha l) (abs_nonneg (lanes l))
    have h2 := lanes_bound l
    have h3 : |2 * (a l * lanes l)| * 5 ≤ bias := by
      rw [abs_mul, abs_mul, show |(2 : ℤ)| = 2 by decide]
      linarith
    exact (Int.le_ediv_iff_mul_le (by decide : (0 : ℤ) < 5)).mpr h3
  have h5 := Int.emod_add_mul_ediv bias 5
  have h5n := Int.emod_nonneg bias (by decide : (5 : ℤ) ≠ 0)
  have hsum : |2 * bil a lanes| ≤ bias := by
    have hle : |2 * bil a lanes| ≤
        |2 * (a 0 * lanes 0)| + |2 * (a 1 * lanes 1)| + |2 * (a 2 * lanes 2)| +
        |2 * (a 3 * lanes 3)| + |2 * (a 4 * lanes 4)| := by
      have eq : 2 * bil a lanes =
          2 * (a 0 * lanes 0) + 2 * (a 1 * lanes 1) + 2 * (a 2 * lanes 2) +
          2 * (a 3 * lanes 3) + 2 * (a 4 * lanes 4) := by unfold bil; ring
      rw [eq]
      linarith [abs_add_le (2 * (a 0 * lanes 0) + 2 * (a 1 * lanes 1) + 2 * (a 2 * lanes 2) + 2 * (a 3 * lanes 3)) (2 * (a 4 * lanes 4)),
        abs_add_le (2 * (a 0 * lanes 0) + 2 * (a 1 * lanes 1) + 2 * (a 2 * lanes 2)) (2 * (a 3 * lanes 3)),
        abs_add_le (2 * (a 0 * lanes 0) + 2 * (a 1 * lanes 1)) (2 * (a 2 * lanes 2)),
        abs_add_le (2 * (a 0 * lanes 0)) (2 * (a 1 * lanes 1))]
    linarith [hb 0, hb 1, hb 2, hb 3, hb 4]
  have hab := abs_le.mp hsum
  exact ⟨by linarith, by linarith⟩

private theorem upper_bit {p : ℕ} {t h y : ℤ} (ht : 0 ≤ t)
    (he : t = y + 2 * (2 : ℤ) ^ p * h) (hl : 2 ^ p ≤ y) (hu : y < 2 * 2 ^ p) :
    t.toNat.testBit p = true := by
  have hmod : ((t.toNat % 2 ^ (p + 1) : ℕ) : ℤ) = y := by
    rw [Int.natCast_emod, Int.toNat_of_nonneg ht, Int.natCast_pow, show ((2 : ℕ) : ℤ) = 2 by rfl, pow_succ',
      he, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (le_trans (by positivity) hl) hu]
  have lo : 1 * 2 ^ p ≤ t.toNat % 2 ^ (p + 1) := by
    rw [one_mul]; exact_mod_cast hl.trans_eq hmod.symm
  have hi : t.toNat % 2 ^ (p + 1) < (1 + 1) * 2 ^ p := by
    rw [show 1 + 1 = 2 by rfl, ← pow_succ']; exact Nat.mod_lt _ (by positivity)
  have hb := Nat.testBit_mod_two_pow t.toNat (p + 1) p
  simpa [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt_le lo hi] using hb.symm

private theorem high_eq (r : ℕ) : high r = 2 ^ 127 * width r := by
  unfold high width pos
  rw [Nat.pow_add, Nat.mul_comm]
  push_cast
  rfl

private theorem no_carry {r : ℕ} (h : digitOK r) {a : V5} (ha : small a = true) :
    |2 * bil a (tailD r)| ≤ width r := by
  have he (i : Fin 5) : |2 * (a i * tailD r i)| * 5 ≤ width r := by
    rw [abs_mul, abs_mul, show |(2 : ℤ)| = 2 by decide]
    have hh := mul_le_mul_of_nonneg_right (small_abs ha i) (abs_nonneg (tailD r i))
    have ht : |tailD r i| * 2 ^ 100 ≤ width r := by
      have h0 : (((tailD r i).natAbs * 2 ^ 100 : ℕ) : ℤ) ≤ ((2 ^ (128 * r) : ℕ) : ℤ) :=
        Int.ofNat_le.mpr (h.2.2.2 i)
      push_cast at h0
      have hnum : (2 ^ 100 : ℤ) = 1267650600228229401496703205376 := by norm_num
      unfold width
      push_cast
      linarith
    linarith [ht, abs_nonneg (tailD r i)]
  have hb (i : Fin 5) := abs_le.mp (show |2 * (a i * tailD r i)| ≤ width r / 5 from
    (Int.le_ediv_iff_mul_le (by decide : (0 : ℤ) < 5)).mpr (he i))
  have eq : 2 * bil a (tailD r) =
      2 * (a 0 * tailD r 0) + 2 * (a 1 * tailD r 1) + 2 * (a 2 * tailD r 2) +
      2 * (a 3 * tailD r 3) + 2 * (a 4 * tailD r 4) := by unfold bil; ring
  rw [eq, abs_le]
  constructor <;> linarith [hb 0, hb 1, hb 2, hb 3, hb 4,
    Int.emod_nonneg (width r) (by decide : (5 : ℤ) ≠ 0), Int.emod_add_mul_ediv (width r) 5]

private def both (a : V5) : ℕ :=
  let s := bil a lanes
  (bias + 2 * s).toNat &&& (bias - 2 * s).toNat &&& heads

private theorem zero_bit {r : ℕ} (hr : r < 177) {a : V5} (ha : small a = true)
    (hz : bil a (vec r) = 0) : (both a).testBit (pos r) = true := by
  have h : digitOK r := digit_valid ⟨r, hr⟩
  have hs := signed_of_small ha
  have eq : bil a lanes = bil a (tailD r) + 2 * high r * bil a (upper r) := by
    calc
      _ = bil a (tailD r) + 2 * high r * bil a (upper r) + width r * bil a (vec r) := by
        unfold bil tailD; ring
      _ = _ := by rw [hz, mul_zero, add_zero]
  have hq := Int.emod_add_mul_ediv bias (2 * high r)
  have hd := abs_le.mp (no_carry h ha)
  have hh : 3 * width r < high r := by
    rw [high_eq]; exact mul_lt_mul_of_pos_right (by decide) (by unfold width; positivity)
  have hp : high r = 2 ^ (pos r) := by unfold high; push_cast; rfl
  have L : (bias + 2 * bil a lanes).toNat.testBit (pos r) = true := by
    apply upper_bit (y := bias % (2 * high r) + 2 * bil a (tailD r))
      (h := bias / (2 * high r) + 2 * bil a (upper r)) hs.1
    · rw [← hp, eq]; linarith [hq]
    · rw [← hp]; linarith [h.2.1]
    · rw [← hp]; linarith [h.2.2.1]
  have M : (bias - 2 * bil a lanes).toNat.testBit (pos r) = true := by
    apply upper_bit (y := bias % (2 * high r) - 2 * bil a (tailD r))
      (h := bias / (2 * high r) - 2 * bil a (upper r)) hs.2
    · rw [← hp, eq]; linarith [hq]
    · rw [← hp]; linarith [h.2.1]
    · rw [← hp]; linarith [h.2.2.1]
  rw [both, Nat.testBit_and, Nat.testBit_and, L, M, h.1]
  rfl

-- 5-dimensional exterior product via factored 2x2 Laplace expansion
private def wedge2 (a b : V5) : Fin 10 → ℤ :=
  ![a 0 * b 1 - a 1 * b 0, a 0 * b 2 - a 2 * b 0, a 0 * b 3 - a 3 * b 0, a 0 * b 4 - a 4 * b 0,
    a 1 * b 2 - a 2 * b 1, a 1 * b 3 - a 3 * b 1, a 1 * b 4 - a 4 * b 1,
    a 2 * b 3 - a 3 * b 2, a 2 * b 4 - a 4 * b 2, a 3 * b 4 - a 4 * b 3]

private def combine4 (p q : Fin 10 → ℤ) : V5 :=
  ![  p 4 * q 9 - p 5 * q 8 + p 6 * q 7 + p 7 * q 6 - p 8 * q 5 + p 9 * q 4,
    -(p 1 * q 9 - p 2 * q 8 + p 3 * q 7 + p 7 * q 3 - p 8 * q 2 + p 9 * q 1),
      p 0 * q 9 - p 2 * q 6 + p 3 * q 5 + p 5 * q 3 - p 6 * q 2 + p 9 * q 0,
    -(p 0 * q 8 - p 1 * q 6 + p 3 * q 4 + p 4 * q 3 - p 6 * q 1 + p 8 * q 0),
      p 0 * q 7 - p 1 * q 5 + p 2 * q 4 + p 4 * q 2 - p 5 * q 1 + p 7 * q 0 ]

private def normal5 (a b c d : V5) : V5 := combine4 (wedge2 a b) (wedge2 c d)
private def vol5 (a b c d e : V5) : ℤ := bil (normal5 a b c d) e

private theorem combine4_symm (p q : Fin 10 → ℤ) : combine4 q p = combine4 p q := by
  funext l; fin_cases l <;> simp [combine4] <;> ring

private theorem wedge2_swap (a b : V5) : wedge2 b a = fun i => -wedge2 a b i := by
  funext i; fin_cases i <;> simp [wedge2] <;> ring

private theorem combine4_neg_right (p q : Fin 10 → ℤ) :
    combine4 p (fun i => -q i) = fun l => -combine4 p q l := by
  funext l; fin_cases l <;> simp [combine4] <;> ring

private theorem bil_combine4_left_zero (a b : V5) (q : Fin 10 → ℤ) :
    bil (combine4 (wedge2 a b) q) a = 0 ∧ bil (combine4 (wedge2 a b) q) b = 0 := by
  constructor <;> (simp [bil, combine4, wedge2]; ring)

private theorem bil_combine4_swap45 (p : Fin 10 → ℤ) (c d e : V5) :
    bil (combine4 p (wedge2 c e)) d = -bil (combine4 p (wedge2 c d)) e := by
  simp [bil, combine4, wedge2]; ring

private theorem nulls5 (a b c d : V5) :
    vol5 a b c d a = 0 ∧ vol5 a b c d b = 0 ∧ vol5 a b c d c = 0 ∧ vol5 a b c d d = 0 := by
  have h1 := bil_combine4_left_zero a b (wedge2 c d)
  have h2 := bil_combine4_left_zero c d (wedge2 a b)
  rw [combine4_symm] at h2
  exact ⟨h1.1, h1.2, h2.1, h2.2⟩

private theorem swap34 (a b c d e : V5) : vol5 a b d c e = -vol5 a b c d e := by
  unfold vol5 normal5
  rw [wedge2_swap c d, combine4_neg_right]
  unfold bil; ring

private theorem swap12_34 (a b c d e : V5) : vol5 c d a b e = vol5 a b c d e := by
  simp only [vol5, normal5, combine4_symm]

private theorem swap45 (a b c d e : V5) : vol5 a b c e d = -vol5 a b c d e :=
  bil_combine4_swap45 (wedge2 a b) c d e

private def equation5 (a b c d e : V5) (x y z u t : ℝ) : Prop :=
  ∀ l : Fin 5, (a l : ℝ) * x + b l * y + c l * z + d l * u + e l * t = 0

private theorem last_zero5 {a b c d e : V5} {x y z u t : ℝ} (h : vol5 a b c d e ≠ 0)
    (he : equation5 a b c d e x y z u t) : t = 0 := by
  have hlin : ((normal5 a b c d 0 : ℤ) : ℝ) * ((a 0 : ℝ) * x + b 0 * y + c 0 * z + d 0 * u + e 0 * t) +
      ((normal5 a b c d 1 : ℤ) : ℝ) * ((a 1 : ℝ) * x + b 1 * y + c 1 * z + d 1 * u + e 1 * t) +
      ((normal5 a b c d 2 : ℤ) : ℝ) * ((a 2 : ℝ) * x + b 2 * y + c 2 * z + d 2 * u + e 2 * t) +
      ((normal5 a b c d 3 : ℤ) : ℝ) * ((a 3 : ℝ) * x + b 3 * y + c 3 * z + d 3 * u + e 3 * t) +
      ((normal5 a b c d 4 : ℤ) : ℝ) * ((a 4 : ℝ) * x + b 4 * y + c 4 * z + d 4 * u + e 4 * t) = 0 := by
    rw [he 0, he 1, he 2, he 3, he 4]; ring
  have ht : (vol5 a b c d a : ℝ) * x + vol5 a b c d b * y + vol5 a b c d c * z +
      vol5 a b c d d * u + vol5 a b c d e * t = 0 := by
    rw [← hlin]; unfold vol5 bil; push_cast; ring
  obtain ⟨p, q, r, s⟩ := nulls5 a b c d
  rw [p, q, r, s] at ht
  simp only [Int.cast_zero, zero_mul, zero_add] at ht
  exact (mul_eq_zero.mp ht).resolve_left (by exact_mod_cast h)

private theorem independent5 {a b c d e : V5} {x y z u t : ℝ} (h : vol5 a b c d e ≠ 0)
    (he : equation5 a b c d e x y z u t) : x = 0 ∧ y = 0 ∧ z = 0 ∧ u = 0 ∧ t = 0 := by
  have ht : t = 0 := last_zero5 h he
  have hu : u = 0 := last_zero5 (x := x) (y := y) (z := z) (u := t) (t := u)
    (by rwa [swap45, neg_ne_zero]) (fun l => by linarith only [he l])
  have hz : z = 0 := last_zero5 (x := x) (y := y) (z := u) (u := t) (t := z)
    (by rw [swap45, swap34]; simpa using h) (fun l => by linarith only [he l])
  have hy : y = 0 := last_zero5 (x := z) (y := u) (z := x) (u := t) (t := y)
    (by rw [swap45, swap12_34]; simpa using h) (fun l => by linarith only [he l])
  have hx : x = 0 := last_zero5 (x := z) (y := u) (z := y) (u := t) (t := x)
    (by rw [swap45, swap34, swap12_34]; simpa using h) (fun l => by linarith only [he l])
  exact ⟨hx, hy, hz, hu, ht⟩

/-! ## Bridging Fast Tuple Checkers (C1..C4) to `lineOK` -/

private def bundle (i : ℕ) (u : Bool) : Finset ℕ := if u then {i, label i} else {i}
private def bv (i : ℕ) (u : Bool) : V5 := if u then fun l => vec i l + vec (label i) l else vec i
private def lineOK (a : V5) (z : ℕ) : Bool := small a && ((both a ||| z) == z)

private theorem bvT_eq (i : ℕ) (u : Bool) : bvT i u = ofV5 (bv i u) := by
  cases u <;> rfl

private theorem lineOKT_eq (a b c d : V5) (z : ℕ) :
    lineOKT (normal5T (ofV5 a) (ofV5 b) (ofV5 c) (ofV5 d)) z = lineOK (normal5 a b c d) z := by
  dsimp only [lineOKT, lineOK, small, both, bil, normal5T, normal5, combine4, wedge2, ofV5, lanes]
  rfl

private theorem rootTestFast_all {i : ℕ} (hi : i < 168) : rootTestFast i = true := by
  have h : ∀ s n, rootRangeFast s n = true → ∀ x, s ≤ x → x < s + n → rootTestFast x = true := by
    intro s n hr x hs hx
    have := List.all_eq_true.mp hr (x - s) (List.mem_range.mpr (by omega))
    rwa [Nat.add_sub_cancel' hs] at this
  by_cases h0 : i < 1
  · exact h 0 1 blk_0_1 i (by omega) h0
  by_cases h1 : i < 2
  · exact h 1 1 blk_1_1 i (by omega) h1
  by_cases h2 : i < 4
  · exact h 2 2 blk_2_2 i (by omega) h2
  by_cases h3 : i < 6
  · exact h 4 2 blk_4_2 i (by omega) h3
  by_cases h4 : i < 8
  · exact h 6 2 blk_6_2 i (by omega) h4
  by_cases h5 : i < 11
  · exact h 8 3 blk_8_3 i (by omega) h5
  by_cases h6 : i < 17
  · exact h 11 6 blk_11_6 i (by omega) h6
  by_cases h7 : i < 67
  · exact h 17 50 blk_17_50 i (by omega) h7
  by_cases h8 : i < 102
  · exact h 67 35 blk_67_35 i (by omega) h8
  by_cases h9 : i < 111
  · exact h 102 9 blk_102_9 i (by omega) h9
  by_cases h10 : i < 135
  · exact h 111 24 blk_111_24 i (by omega) h10
  by_cases h11 : i < 141
  · exact h 135 6 blk_135_6 i (by omega) h11
  · exact h 141 27 blk_141_27 i (by omega) hi

private theorem smallCheckAFast_all {a : ℕ} (ha1 : 1 ≤ a) (ha9 : a < 9) : smallCheckAFast a = true := by
  have : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact smA1
  · exact smA2
  · exact smA3
  · exact smA4
  · exact smA5
  · exact smA6
  · exact smA7
  · exact smA8

private theorem token_ok {i r : ℕ} {u : Bool} :
    (token i u).testBit (pos r) = true ↔ r ∈ bundle i u := by
  have inj : Function.Injective pos := by intro x y h; unfold pos at h; omega
  cases u <;> simp only [token, bundle, Nat.testBit_two_pow, Nat.testBit_or, inj.eq_iff,
    Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq, Bool.or_eq_true, mem_insert, mem_singleton] <;> omega

private theorem lineOK_nonsing {a b c d : V5} {z : ℕ} {U : Finset ℕ}
    (hl : lineOK (normal5 a b c d) z = true)
    (htok : ∀ r, z.testBit (pos r) = true ↔ r ∈ U)
    {r : ℕ} (hr : r < 177) (hout : r ∉ U) :
    vol5 a b c d (vec r) ≠ 0 := by
  simp only [lineOK, Bool.and_eq_true, beq_iff_eq] at hl
  intro hz
  have h0 := zero_bit hr hl.1 hz
  have t := congrArg (fun n : ℕ => n.testBit (pos r) = true) hl.2
  simp only [Nat.testBit_or, Bool.or_eq_true, h0, true_or] at t
  exact hout ((htok r).mp ((Iff.of_eq t).mp trivial))

private theorem choice_mem {i : ℕ} {u : Bool} (hu : u = true → 35 ≤ i) : u ∈ choices i := by
  unfold choices; split <;> cases u <;> simp_all; omega

-- Family / reps / bundle / fill on range 168
private structure Family (A : Finset ℕ) : Prop where
  rows : A ⊆ Finset.range 168
  hits : ∀ i ∈ A, ∀ j ∈ A, touch i j
  sep : Set.InjOn label (A : Set ℕ)

private theorem Family.bound {A : Finset ℕ} (h : Family A) : A.card ≤ 3 := by
  let f := fun i => label i % 7
  let g := fun i => (label i + 3) % 7
  have hf : Set.InjOn f (A : Set ℕ) := by
    intro i hi j hj e
    exact h.sep hi hj ((meeting (mem_range.mp (h.rows hi)) (mem_range.mp (h.rows hj)) (h.hits i hi j hj)).1 e)
  have hg : Set.InjOn g (A : Set ℕ) := by
    intro i hi j hj e; apply hf hi hj; unfold f; unfold g at e; omega
  have hd : Disjoint (A.image f) (A.image g) := by
    apply disjoint_left.mpr; intro z hz hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
    obtain ⟨j, hj, he⟩ := mem_image.mp hx
    exact (meeting (mem_range.mp (h.rows hj)) (mem_range.mp (h.rows hi)) (h.hits j hj i hi)).2 he
  have sub : A.image f ∪ A.image g ⊆ Finset.range 7 :=
    union_subset
      (image_subset_iff.mpr fun _ _ => mem_range.mpr (Nat.mod_lt _ (by decide)))
      (image_subset_iff.mpr fun _ _ => mem_range.mpr (Nat.mod_lt _ (by decide)))
  have hh := card_le_card sub
  rw [card_union_of_disjoint hd, card_image_of_injOn hf, card_image_of_injOn hg, card_range] at hh
  omega

private theorem Family.point {A : Finset ℕ} (h : Family A) (hc : A.card < 3) :
    ∃ x ∈ D, ∀ i ∈ A, x ∈ kRow i := by
  have : A.card = 0 ∨ A.card = 1 ∨ A.card = 2 := by omega
  rcases this with z | o | t
  · rw [card_eq_zero.mp z]; exact ⟨0, by decide, by simp⟩
  · obtain ⟨i, hi⟩ := card_eq_one.mp o
    obtain ⟨x, hx, _⟩ := not_disjoint_iff.mp (h.hits i (by simp [hi]) i (by simp [hi]))
    exact ⟨x, (mem_filter.mp hx).1, by simpa [hi]⟩
  · obtain ⟨i, j, _, he⟩ := card_eq_two.mp t
    obtain ⟨x, hi, hj⟩ := not_disjoint_iff.mp (h.hits i (by simp [he]) j (by simp [he]))
    exact ⟨x, (mem_filter.mp hi).1, by simp [he, hi, hj]⟩

private theorem Family.extend {A : Finset ℕ} (h : Family A) (hc : A.card < 3) :
    ∃ j ∉ A, Family (insert j A) := by
  obtain ⟨x, hx, ha⟩ := h.point hc
  let P := (Finset.range 35).filter fun p => x ∈ kRow p
  have bad : ¬ P ⊆ A.image label := by
    intro hs
    have e : P.card = 3 := three_parents hx
    exact (not_le.mpr hc) (e ▸ (card_le_card hs).trans card_image_le)
  obtain ⟨p, hp, hout⟩ := not_subset.mp bad
  obtain ⟨hp35, hxp⟩ := mem_filter.mp hp
  have hp35' := mem_range.mp hp35
  have hlp : label p = p := label_of_lt35 hp35'
  have hn (i) (hi : i ∈ A) (eq : label i = p) : False := hout (mem_image.mpr ⟨i, hi, eq⟩)
  have hh (i : ℕ) (hi : i ∈ insert p A) : x ∈ kRow i := by
    rcases mem_insert.mp hi with rfl | hi'
    · exact hxp
    · exact ha i hi'
  refine ⟨p, fun hpA => hn p hpA hlp, insert_subset (mem_range.mpr (by omega)) h.rows,
    fun i hi j hj => not_disjoint_iff.mpr ⟨x, hh i hi, hh j hj⟩, ?_⟩
  intro i hi j hj heq
  rcases mem_insert.mp hi with rfl | ha' <;> rcases mem_insert.mp hj with rfl | hb'
  · rfl
  · exact (hn _ hb' (heq.symm.trans hlp)).elim
  · exact (hn _ ha' (heq.trans hlp)).elim
  · exact h.sep ha' hb' heq

private theorem Family.fill {A : Finset ℕ} (h : Family A) :
    ∃ W, A ⊆ W ∧ Family W ∧ W.card = 3 := by
  generalize he : 3 - A.card = n
  induction n using Nat.strong_induction_on generalizing A with
  | ind n ih =>
    rcases h.bound.eq_or_lt with hh | hh
    · exact ⟨A, Subset.rfl, h, hh⟩
    obtain ⟨j, hj, hf⟩ := h.extend hh
    obtain ⟨W, ha, hw, h3⟩ := ih (3 - (insert j A).card)
      (by rw [card_insert_of_notMem hj]; omega) hf rfl
    exact ⟨W, (subset_insert ..).trans ha, hw, h3⟩

private theorem Family.order3 {W : Finset ℕ} (h : Family W) (hc : W.card = 3) :
    ∃ i ∈ W, ∃ j ∈ W, ∃ k ∈ W, label i < label j ∧ label j < label k ∧ W = {i, j, k} := by
  let B := W.image label
  have hb : B.card = 3 := (card_image_of_injOn h.sep).trans hc
  let f := B.orderEmbOfFin hb
  obtain ⟨i, hi, ei⟩ := mem_image.mp (B.orderEmbOfFin_mem hb 0)
  obtain ⟨j, hj, ej⟩ := mem_image.mp (B.orderEmbOfFin_mem hb 1)
  obtain ⟨k, hk, ek⟩ := mem_image.mp (B.orderEmbOfFin_mem hb 2)
  have ij : label i < label j := by rw [ei, ej]; exact f.strictMono (by decide)
  have jk : label j < label k := by rw [ej, ek]; exact f.strictMono (by decide)
  refine ⟨i, hi, j, hj, k, hk, ij, jk, Eq.symm (eq_of_subset_of_card_le ?_ ?_)⟩
  · simp [insert_subset_iff, hi, hj, hk]
  · have h1 : i ≠ j := fun e => ij.ne (congrArg _ e)
    have h2 : i ≠ k := fun e => (ij.trans jk).ne (congrArg _ e)
    have h3 : j ≠ k := fun e => jk.ne (congrArg _ e)
    rw [hc, card_eq_three.mpr ⟨i, j, k, h1, h2, h3, rfl⟩]

private theorem Family.order2 {W : Finset ℕ} (h : Family W) (hc : W.card = 2) :
    ∃ i ∈ W, ∃ j ∈ W, label i < label j ∧ W = {i, j} := by
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hc
  have hne : label a ≠ label b := fun e => hab (h.sep (by simp) (by simp) e)
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact ⟨a, by simp, b, by simp, hlt, rfl⟩
  · exact ⟨b, by simp, a, by simp, hlt, pair_comm a b⟩

private def reps (A : Finset ℕ) : Finset ℕ :=
  A.filter fun i => 35 ≤ i ∨ ¬ ∃ j ∈ A, 35 ≤ j ∧ label j = label i

private theorem rep_fam {A : Finset ℕ} (sub : A ⊆ Finset.range 168)
    (pairs : ∀ i ∈ A, ∀ j ∈ A, touch i j) : Family (reps A) := by
  have h : reps A ⊆ A := filter_subset _ _
  refine ⟨h.trans sub, fun i hi j hj => pairs i (h hi) j (h hj), ?_⟩
  intro i hi j hj eq
  obtain ⟨ai, bi⟩ := mem_filter.mp hi
  obtain ⟨aj, bj⟩ := mem_filter.mp hj
  by_cases li : 35 ≤ i
  · exact sibling (mem_range.mp (sub ai)) (mem_range.mp (sub aj)) (pairs i ai j aj) eq li
      (bj.resolve_right fun hn => hn ⟨i, ai, li, eq⟩)
  by_cases lj : 35 ≤ j
  · exact (bi.resolve_left li ⟨j, aj, lj, eq.symm⟩).elim
  rw [label_of_lt35 (by omega), label_of_lt35 (by omega)] at eq; exact eq

private def paired (A : Finset ℕ) (i : ℕ) : Bool :=
  decide (i ∈ A ∧ 35 ≤ i ∧ label i ∈ A)

private theorem cover {A : Finset ℕ} (_sub : A ⊆ Finset.range 168) {r : ℕ} (hr : r ∈ A) :
    ∃ i ∈ reps A, r ∈ bundle i (paired A i) := by
  by_cases h : r ∈ reps A
  · exact ⟨r, h, by unfold bundle; split <;> simp⟩
  have bad : ¬ (35 ≤ r ∨ ¬ ∃ j ∈ A, 35 ≤ j ∧ label j = label r) := fun e => h (mem_filter.mpr ⟨hr, e⟩)
  push Not at bad
  obtain ⟨lt, j, hj, lj, eq⟩ := bad
  rw [label_of_lt35 lt] at eq
  have hp : paired A j = true := decide_eq_true ⟨hj, lj, eq.symm ▸ hr⟩
  exact ⟨j, mem_filter.mpr ⟨hj, .inl lj⟩, by simp [bundle, hp, ← eq]⟩

noncomputable section
open scoped Classical

private theorem bsub {i : ℕ} (hi : i < 168) (u : Bool) : bundle i u ⊆ Finset.range 177 := by
  cases u <;> simp [bundle, insert_subset_iff, mem_range]
  · omega
  · have := label_lt hi; omega

private theorem bsize (i : ℕ) (u : Bool) : (bundle i u).card ≤ 2 := by
  cases u
  · simp [bundle]
  · exact (card_insert_le ..).trans (by simp)

private theorem bgroup {i : ℕ} (hi : i < 168) {u : Bool} {r : ℕ} (hr : r ∈ bundle i u) :
    label r = label i := by
  unfold bundle at hr
  split at hr
  · rcases mem_insert.mp hr with rfl | h
    · rfl
    · rw [mem_singleton.mp h]; exact label_idem hi
  · rw [mem_singleton.mp hr]

private theorem bdisj {i j : ℕ} (hi : i < 168) (hj : j < 168) (h : label i ≠ label j) (u v : Bool) :
    Disjoint (bundle i u) (bundle j v) :=
  disjoint_left.mpr fun _ ha hb => h ((bgroup hi ha).symm.trans (bgroup hj hb))

private theorem bdisj_u {i : ℕ} (hi : i < 168) (u : Bool) {a : ℕ} :
    Disjoint (bundle i u) {168 + a} := by
  apply disjoint_left.mpr; intro x hx hy
  rw [mem_singleton.mp hy] at hx
  have hl := label_lt hi
  cases u <;> simp [bundle] at hx <;> omega

private theorem bweight {i : ℕ} (hi : i < 168) {u : Bool} (hu : u = true → 35 ≤ i) (l : Fin 5) :
    ∑ r ∈ bundle i u, (vec r l : ℝ) = (bv i u l : ℝ) := by
  cases u
  · simp [bundle, bv]
  · have h35 := hu rfl
    have hlt := label_lt hi
    have ne : i ≠ label i := by omega
    simp [bundle, bv, ne]

private theorem bconst {e : ℕ} {m d : ℕ → ℝ} (h : Scene e m d) {A : Finset ℕ}
    (hA : A ⊆ active e d) {i : ℕ} (hi : i < 168) {u : Bool} (hu : u = true → i ∈ A ∧ 35 ≤ i ∧ label i ∈ A)
    {r : ℕ} (hr : r ∈ bundle i u) : score d r = score d i := by
  cases u
  · simp [bundle] at hr; rw [hr]
  · simp only [bundle, ite_true, mem_insert, mem_singleton] at hr
    rcases hr with hrEq | hrEq
    · rw [hrEq]
    · rw [hrEq]
      obtain ⟨hiA, _, hlA⟩ := hu rfl
      exact tied_half h hi (h.bal i (hA hiA)) (h.bal _ (hA hlA))

private theorem bsum {e : ℕ} {m d : ℕ → ℝ} (h : Scene e m d) {A : Finset ℕ}
    (hA : A ⊆ active e d) {i : ℕ} (hi : i < 168) {u : Bool} (hu : u = true → i ∈ A ∧ 35 ≤ i ∧ label i ∈ A) (l : Fin 5) :
    ∑ r ∈ bundle i u, (vec r l : ℝ) * score d r = (bv i u l : ℝ) * score d i := by
  rw [← bweight hi (fun ht => (hu ht).2.1) l, sum_mul]
  exact sum_congr rfl fun r hr => by rw [bconst h hA hi hu hr]

private theorem outside_177 {U : Finset ℕ} (hU : U.card ≤ 7) (e : ℕ) :
    ∃ r < 177, r ∉ U ∧ ∀ j < 177, j ∉ U → j ≠ r → j ≠ e := by
  by_cases h : e < 177 ∧ e ∉ U
  · exact ⟨e, h.1, h.2, fun _ _ _ hn => hn⟩
  · have hs : ¬ Finset.range 177 ⊆ U := by
      intro he; have := card_le_card he; rw [card_range] at this; omega
    obtain ⟨r, hr, hn⟩ := not_subset.mp hs
    refine ⟨r, mem_range.mp hr, hn, fun j hj hjU _ hje => ?_⟩
    subst hje; exact h ⟨hj, hjU⟩

private theorem finish_clique {e : ℕ} {m d : ℕ → ℝ} (h : Scene e m d)
    {A : Finset ℕ} (hA : A ⊆ active e d)
    {i j k a : ℕ} {u v w : Bool}
    (hi : i < 168) (hj : j < 168) (hk : k < 168) (ha : a < 9)
    (hij : label i ≠ label j) (hik : label i ≠ label k) (hjk : label j ≠ label k)
    (hu : u = true → i ∈ A ∧ 35 ≤ i ∧ label i ∈ A)
    (hv : v = true → j ∈ A ∧ 35 ≤ j ∧ label j ∈ A)
    (hw : w = true → k ∈ A ∧ 35 ≤ k ∧ label k ∈ A)
    (hcov : active e d ⊆ bundle i u ∪ bundle j v ∪ bundle k w ∪ {168 + a})
    (hl : lineOK (normal5 (bv i u) (bv j v) (bv k w) (vec (168 + a)))
      (token i u ||| token j v ||| token k w ||| token (168 + a) false) = true) :
    ∀ x ∈ D, d x = 0 := by
  let X := bundle i u; let Y := bundle j v; let Z := bundle k w; let Q : Finset ℕ := {168 + a}
  let U := X ∪ Y ∪ Z ∪ Q
  have hUsub : U ⊆ Finset.range 177 :=
    union_subset (union_subset (union_subset (bsub hi u) (bsub hj v)) (bsub hk w))
      (singleton_subset_iff.mpr (mem_range.mpr (by omega)))
  have hUcard : U.card ≤ 7 := by
    have h1 := card_union_le (X ∪ Y ∪ Z) Q
    have h2 := card_union_le (X ∪ Y) Z
    have h3 := card_union_le X Y
    have hX : X.card ≤ 2 := bsize i u
    have hY : Y.card ≤ 2 := bsize j v
    have hZ : Z.card ≤ 2 := bsize k w
    simp only [U, Q, card_singleton] at h1 ⊢; omega
  obtain ⟨r, hr, hout, honly⟩ := outside_177 hUcard e
  have hoff (t : ℕ) (ht : t < 177) (htU : t ∉ U) (htr : t ≠ r) : score d t = 0 :=
    by_contra fun hz => htU (hcov (mem_filter.mpr ⟨mem_erase.mpr ⟨honly t ht htU htr, mem_range.mpr ht⟩, hz⟩))
  have htok (t : ℕ) :
      (token i u ||| token j v ||| token k w ||| token (168 + a) false).testBit (pos t) = true ↔ t ∈ U := by
    simp only [Nat.testBit_or, Bool.or_eq_true, token_ok, U, X, Y, Z, Q, mem_union, bundle,
      Bool.false_eq_true, ↓reduceIte]
  have hrk := lineOK_nonsing hl htok hr hout
  have heq5 : equation5 (bv i u) (bv j v) (bv k w) (vec (168 + a)) (vec r)
      (score d i) (score d j) (score d k) (score d (168 + a)) (score d r) := by
    intro l
    have hrel := v5_linear_rel d h.zeroSum l
    have ht : ∑ t ∈ insert r U, (vec t l : ℝ) * score d t = 0 := by
      rw [sum_subset (insert_subset (mem_range.mpr hr) hUsub)]
      · exact hrel
      · intro t ht hn
        rw [hoff t (mem_range.mp ht) (fun h1 => hn (mem_insert_of_mem h1))
          (fun h1 => hn (mem_insert.mpr (.inl h1))), mul_zero]
    have dXY : Disjoint X Y := bdisj hi hj hij u v
    have dXYZ : Disjoint (X ∪ Y) Z := disjoint_union_left.mpr ⟨bdisj hi hk hik u w, bdisj hj hk hjk v w⟩
    have dXYZQ : Disjoint (X ∪ Y ∪ Z) Q := disjoint_union_left.mpr
      ⟨disjoint_union_left.mpr ⟨bdisj_u hi u, bdisj_u hj v⟩, bdisj_u hk w⟩
    rw [sum_insert hout, sum_union dXYZQ, sum_union dXYZ, sum_union dXY] at ht
    simp only [X, Y, Z, Q, sum_singleton] at ht
    rw [bsum h hA hi hu l, bsum h hA hj hv l, bsum h hA hk hw l] at ht
    linarith only [ht]
  obtain ⟨s1, s2, s3, s4, s5⟩ := independent5 hrk heq5
  apply from_zero_rows d
  intro t ht
  change score d t = 0
  by_cases htU : t ∈ U
  · simp only [U, X, Y, Z, Q, mem_union, mem_singleton] at htU
    rcases htU with ((htX | htY) | htZ) | rfl
    · exact (bconst h hA hi hu htX).trans s1
    · exact (bconst h hA hj hv htY).trans s2
    · exact (bconst h hA hk hw htZ).trans s3
    · exact s4
  · rcases eq_or_ne t r with rfl | hne
    · exact s5
    · exact hoff t ht htU hne

-- Extract lineOK from rootTestFast
private theorem rootTestFast_spec {i j k a : ℕ} {u v w : Bool}
    (hi : i < 168) (hj : j < 168) (hk : k < 168) (ha : a < 9)
    (hij : label i < label j) (hjk : label j < label k)
    (tij : touch i j) (tik : touch i k) (tjk : touch j k)
    (ha_ok : a = 0 ∨ (touch (168 + a) i ∧ touch (168 + a) j ∧ touch (168 + a) k))
    (hu : u ∈ choices i) (hv : v ∈ choices j) (hw : w ∈ choices k) :
    lineOK (normal5 (bv i u) (bv j v) (bv k w) (vec (168 + a)))
      (token i u ||| token j v ||| token k w ||| token (168 + a) false) = true := by
  have hrt := rootTestFast_all hi
  unfold rootTestFast at hrt
  dsimp only [rowEntry] at hrt
  have htij : (kMask i &&& kMask j != 0) = true := (touch_iff (by omega) (by omega)).mpr tij
  have htik : (kMask i &&& kMask k != 0) = true := (touch_iff (by omega) (by omega)).mpr tik
  have htjk : (kMask j &&& kMask k != 0) = true := (touch_iff (by omega) (by omega)).mpr tjk
  have hj_mem : rowEntry j ∈ ((List.range 168).filter fun j' => decide (label i < label j') && ((kMask i &&& kMask j') != 0)).map rowEntry :=
    List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨List.mem_range.mpr hj, by simp [hij, htij]⟩, rfl⟩
  have hk_mem : rowEntry k ∈ ((List.range 168).filter fun j' => decide (label i < label j') && ((kMask i &&& kMask j') != 0)).map rowEntry :=
    List.mem_map.mpr ⟨k, List.mem_filter.mpr ⟨List.mem_range.mpr hk, by simp [hij.trans hjk, htik]⟩, rfl⟩
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp hrt (rowEntry j) hj_mem) (rowEntry k) hk_mem
  dsimp only [rowEntry] at h1
  simp only [hjk, decide_true, htjk, Bool.and_self, Bool.not_true, Bool.false_or] at h1
  have hu_mem : (bvT i u, token i u) ∈ (choices i).map fun u' => (bvT i u', token i u') :=
    List.mem_map.mpr ⟨u, hu, rfl⟩
  have hv_mem : (bvT j v, token j v) ∈ (choices j).map fun v' => (bvT j v', token j v') :=
    List.mem_map.mpr ⟨v, hv, rfl⟩
  have hw_mem : (bvT k w, token k w) ∈ (choices k).map fun w' => (bvT k w', token k w') :=
    List.mem_map.mpr ⟨w, hw, rfl⟩
  have ha_mem : uEntry a ∈ uAll.filter fun p =>
      p.1 == 0 || (((p.2.1 &&& kMask i) != 0) && ((p.2.1 &&& kMask j) != 0) && ((p.2.1 &&& kMask k) != 0)) := by
    refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨a, List.mem_range.mpr ha, rfl⟩, ?_⟩
    dsimp only [uEntry]
    rcases ha_ok with rfl | ⟨hai, haj, hak⟩
    · simp
    · have h1' : (kMask (168 + a) &&& kMask i != 0) = true := (touch_iff (by omega) (by omega)).mpr hai
      have h2' : (kMask (168 + a) &&& kMask j != 0) = true := (touch_iff (by omega) (by omega)).mpr haj
      have h3' : (kMask (168 + a) &&& kMask k != 0) = true := (touch_iff (by omega) (by omega)).mpr hak
      simp [h1', h2', h3']
  have h2 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h1
    (bvT i u, token i u) hu_mem) (bvT j v, token j v) hv_mem) (bvT k w, token k w) hw_mem) (uEntry a) ha_mem
  dsimp only [uEntry] at h2
  rw [bvT_eq, bvT_eq, bvT_eq, show vecT (168 + a) = ofV5 (vec (168 + a)) from rfl, lineOKT_eq] at h2
  exact h2

theorem recover_clique {e : ℕ} {m d : ℕ → ℝ} (h : Scene e m d)
    (pairs : ∀ i ∈ active e d, ∀ j ∈ active e d, touch i j) :
    ∀ x ∈ D, d x = 0 := by
  let actF := (active e d).filter (· < 168)
  let actU := (active e d).filter (168 ≤ ·)
  have hFsub : actF ⊆ active e d := filter_subset _ _
  have hFrange : actF ⊆ Finset.range 168 := fun x hx => mem_range.mpr (mem_filter.mp hx).2
  have hrf := rep_fam hFrange (fun i hi j hj => pairs i (hFsub hi) j (hFsub hj))
  have hactU_card : actU.card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hxA, hx168⟩ := mem_filter.mp hx
    obtain ⟨hyA, hy168⟩ := mem_filter.mp hy
    have hxlt := mem_range.mp (act_in e d hxA)
    have hylt := mem_range.mp (act_in e d hyA)
    have eq := u_touch_eq (a := x - 168) (b := y - 168) (by omega) (by omega) (by
      rw [show 168 + (x - 168) = x by omega, show 168 + (y - 168) = y by omega]
      exact pairs x hxA y hyA)
    omega
  have hUchoice : (actU ⊆ {168}) ∨ ∃ a, 1 ≤ a ∧ a < 9 ∧ actU = {168 + a} := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hactU_card with h0 | h1
    · left; rw [card_eq_zero.mp h0]; exact empty_subset _
    · obtain ⟨u, hu⟩ := card_eq_one.mp h1
      have huM : u ∈ actU := by rw [hu]; simp
      obtain ⟨huA, hu168⟩ := mem_filter.mp huM
      have hult := mem_range.mp (act_in e d huA)
      by_cases h168 : u = 168
      · left; rw [hu, h168]
      · right; exact ⟨u - 168, by omega, by omega, by rw [hu, show 168 + (u - 168) = u by omega]⟩
  have hActSplit (t : ℕ) (ht : t ∈ active e d) : t ∈ actF ∨ t ∈ actU := by
    by_cases hlt : t < 168
    · exact .inl (mem_filter.mpr ⟨ht, hlt⟩)
    · exact .inr (mem_filter.mpr ⟨ht, by omega⟩)
  have hPaired (i : ℕ) (hp : paired actF i = true) : i ∈ actF ∧ 35 ≤ i ∧ label i ∈ actF :=
    of_decide_eq_true hp
  rcases hUchoice with hU0 | ⟨a, ha1, ha9, hUa⟩
  · -- Case C1: actU ⊆ {168}
    obtain ⟨W, hW, fam, h3⟩ := hrf.fill
    obtain ⟨i, hiW, j, hjW, k, hkW, ij, jk, eqW⟩ := fam.order3 h3
    have hi := mem_range.mp (fam.rows hiW)
    have hj := mem_range.mp (fam.rows hjW)
    have hk := mem_range.mp (fam.rows hkW)
    have hline := rootTestFast_spec hi hj hk (by decide) ij jk
      (fam.hits _ hiW _ hjW) (fam.hits _ hiW _ hkW) (fam.hits _ hjW _ hkW) (.inl rfl)
      (choice_mem fun ht => (hPaired i ht).2.1)
      (choice_mem fun ht => (hPaired j ht).2.1)
      (choice_mem fun ht => (hPaired k ht).2.1)
    refine finish_clique h hFsub hi hj hk (by decide) ij.ne (ij.trans jk).ne jk.ne
      (hPaired i) (hPaired j) (hPaired k) ?_ hline
    intro t ht
    rcases hActSplit t ht with htF | htU
    · obtain ⟨v, hv, htv⟩ := cover hFrange htF
      have hvW := hW hv; rw [eqW] at hvW
      simp only [mem_insert, mem_singleton] at hvW
      rcases hvW with rfl | rfl | rfl
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ htv))
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _ htv))
      · exact mem_union_left _ (mem_union_right _ htv)
    · exact mem_union_right _ (hU0 htU)
  · -- Case C2: actU = {168 + a} with 1 ≤ a < 9
    have hua_act : 168 + a ∈ active e d := (mem_filter.mp (by rw [hUa]; simp : 168 + a ∈ actU)).1
    have hTouchA (x : ℕ) (hx : x ∈ reps actF) : touch (168 + a) x :=
      pairs _ hua_act _ (hFsub (filter_subset _ _ hx))
    have hcard : (reps actF).card = 0 ∨ (reps actF).card = 1 ∨ (reps actF).card = 2 ∨ (reps actF).card = 3 := by
      have := hrf.bound; omega
    rcases hcard with hc0 | hc1 | hc2 | hc3
    · -- |reps| = 0
      have hsm := smallCheckAFast_all ha1 ha9
      unfold smallCheckAFast at hsm
      simp only [Bool.and_eq_true] at hsm
      have hline : lineOK (normal5 (bv 0 false) (bv 1 false) (bv 2 false) (vec (168 + a)))
          (token 0 false ||| token 1 false ||| token 2 false ||| token (168 + a) false) = true := by
        have h0 := hsm.1.1
        rw [show vecT 0 = ofV5 (bv 0 false) from rfl, show vecT 1 = ofV5 (bv 1 false) from rfl,
          show vecT 2 = ofV5 (bv 2 false) from rfl, show vecT (168 + a) = ofV5 (vec (168 + a)) from rfl,
          lineOKT_eq] at h0
        exact h0
      refine finish_clique h hFsub (by decide) (by decide) (by decide) ha9
        (by rw [label_of_lt35 (by omega), label_of_lt35 (by omega)]; omega)
        (by rw [label_of_lt35 (by omega), label_of_lt35 (by omega)]; omega)
        (by rw [label_of_lt35 (by omega), label_of_lt35 (by omega)]; omega)
        (by simp) (by simp) (by simp) ?_ hline
      intro t ht
      rcases hActSplit t ht with htF | htU
      · obtain ⟨v, hv, _⟩ := cover hFrange htF
        rw [card_eq_zero.mp hc0] at hv; simp at hv
      · rw [hUa] at htU; exact mem_union_right _ htU
    · -- |reps| = 1
      obtain ⟨i, hiEq⟩ := card_eq_one.mp hc1
      have hiR : i ∈ reps actF := by rw [hiEq]; simp
      have hi := mem_range.mp (hrf.rows hiR)
      have hti : (kMask (168 + a) &&& kMask i != 0) = true := (touch_iff (by omega) (by omega)).mpr (hTouchA i hiR)
      have hsm := smallCheckAFast_all ha1 ha9
      unfold smallCheckAFast at hsm
      simp only [Bool.and_eq_true] at hsm
      have hi_mem : rowEntry i ∈ ((List.range 168).filter fun i' => (kMask (168 + a) &&& kMask i') != 0).map rowEntry :=
        List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_range.mpr hi, hti⟩, rfl⟩
      have hu_mem : (bvT i (paired actF i), token i (paired actF i)) ∈ (choices i).map fun u => (bvT i u, token i u) :=
        List.mem_map.mpr ⟨paired actF i, choice_mem fun ht => (hPaired i ht).2.1, rfl⟩
      have hline1 := List.all_eq_true.mp (List.all_eq_true.mp hsm.1.2 (rowEntry i) hi_mem) _ hu_mem
      dsimp only [rowEntry] at hline1
      let p1 := (pad2 (label i)).1
      let p2 := (pad2 (label i)).2
      have hline1' : lineOK (normal5 (bv i (paired actF i)) (bv p1 false) (bv p2 false) (vec (168 + a)))
          (token i (paired actF i) ||| token p1 false ||| token p2 false ||| token (168 + a) false) = true := by
        rw [bvT_eq, show vecT p1 = ofV5 (bv p1 false) from rfl,
          show vecT p2 = ofV5 (bv p2 false) from rfl, show vecT (168 + a) = ofV5 (vec (168 + a)) from rfl,
          lineOKT_eq, ← Nat.or_assoc, ← Nat.or_assoc] at hline1
        exact hline1
      have hp : p1 < 3 ∧ p2 < 3 ∧ p1 ≠ p2 ∧ label i ≠ p1 ∧ label i ≠ p2 := by
        unfold p1 p2 pad2; split_ifs <;> omega
      have hlp1 : label p1 = p1 := label_of_lt35 (by omega)
      have hlp2 : label p2 = p2 := label_of_lt35 (by omega)
      refine finish_clique h hFsub hi (by omega) (by omega) ha9
        (by omega) (by omega) (by omega) (hPaired i) (by simp) (by simp) ?_ hline1'
      intro t ht
      rcases hActSplit t ht with htF | htU
      · obtain ⟨v, hv, htv⟩ := cover hFrange htF
        rw [hiEq, mem_singleton] at hv; subst hv
        exact mem_union_left _ (mem_union_left _ (mem_union_left _ htv))
      · rw [hUa] at htU; exact mem_union_right _ htU
    · -- |reps| = 2
      obtain ⟨i, hiR, j, hjR, hij, eq2⟩ := hrf.order2 hc2
      have hi := mem_range.mp (hrf.rows hiR)
      have hj := mem_range.mp (hrf.rows hjR)
      have hti : (kMask (168 + a) &&& kMask i != 0) = true := (touch_iff (by omega) (by omega)).mpr (hTouchA i hiR)
      have htj : (kMask (168 + a) &&& kMask j != 0) = true := (touch_iff (by omega) (by omega)).mpr (hTouchA j hjR)
      have htij : (kMask i &&& kMask j != 0) = true := (touch_iff (by omega) (by omega)).mpr (hrf.hits _ hiR _ hjR)
      have hsm := smallCheckAFast_all ha1 ha9
      unfold smallCheckAFast at hsm
      simp only [Bool.and_eq_true] at hsm
      have hi_mem : rowEntry i ∈ ((List.range 168).filter fun i' => (kMask (168 + a) &&& kMask i') != 0).map rowEntry :=
        List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_range.mpr hi, hti⟩, rfl⟩
      have hj_mem : rowEntry j ∈ ((List.range 168).filter fun i' => (kMask (168 + a) &&& kMask i') != 0).map rowEntry :=
        List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨List.mem_range.mpr hj, htj⟩, rfl⟩
      have h2 := List.all_eq_true.mp (List.all_eq_true.mp hsm.2 (rowEntry i) hi_mem) (rowEntry j) hj_mem
      dsimp only [rowEntry] at h2
      simp only [hij, decide_true, htij, Bool.and_self, Bool.not_true, Bool.false_or] at h2
      have hu_mem : (bvT i (paired actF i), token i (paired actF i)) ∈ (choices i).map fun u => (bvT i u, token i u) :=
        List.mem_map.mpr ⟨paired actF i, choice_mem fun ht => (hPaired i ht).2.1, rfl⟩
      have hv_mem : (bvT j (paired actF j), token j (paired actF j)) ∈ (choices j).map fun v => (bvT j v, token j v) :=
        List.mem_map.mpr ⟨paired actF j, choice_mem fun ht => (hPaired j ht).2.1, rfl⟩
      have hline2 := List.all_eq_true.mp (List.all_eq_true.mp h2 _ hu_mem) _ hv_mem
      let p1 := pad1 (label i) (label j)
      have hline2' : lineOK (normal5 (bv i (paired actF i)) (bv j (paired actF j)) (bv p1 false) (vec (168 + a)))
          (token i (paired actF i) ||| token j (paired actF j) ||| token p1 false ||| token (168 + a) false) = true := by
        dsimp only at hline2
        rw [bvT_eq, bvT_eq, show vecT p1 = ofV5 (bv p1 false) from rfl,
          show vecT (168 + a) = ofV5 (vec (168 + a)) from rfl,
          lineOKT_eq, ← Nat.or_assoc] at hline2
        exact hline2
      have hp : p1 < 3 ∧ label i ≠ p1 ∧ label j ≠ p1 := by
        unfold p1 pad1; split_ifs <;> (simp_all; try omega)
      have hlp1 : label p1 = p1 := label_of_lt35 (by omega)
      refine finish_clique h hFsub hi hj (by omega) ha9
        hij.ne (by omega) (by omega) (hPaired i) (hPaired j) (by simp) ?_ hline2'
      intro t ht
      rcases hActSplit t ht with htF | htU
      · obtain ⟨v, hv, htv⟩ := cover hFrange htF
        rw [eq2, mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact mem_union_left _ (mem_union_left _ (mem_union_left _ htv))
        · exact mem_union_left _ (mem_union_left _ (mem_union_right _ htv))
      · rw [hUa] at htU; exact mem_union_right _ htU
    · -- |reps| = 3
      obtain ⟨i, hiR, j, hjR, k, hkR, ij, jk, eq3⟩ := hrf.order3 hc3
      have hi := mem_range.mp (hrf.rows hiR)
      have hj := mem_range.mp (hrf.rows hjR)
      have hk := mem_range.mp (hrf.rows hkR)
      have hline := rootTestFast_spec hi hj hk ha9 ij jk
        (hrf.hits _ hiR _ hjR) (hrf.hits _ hiR _ hkR) (hrf.hits _ hjR _ hkR)
        (.inr ⟨hTouchA i hiR, hTouchA j hjR, hTouchA k hkR⟩)
        (choice_mem fun ht => (hPaired i ht).2.1)
        (choice_mem fun ht => (hPaired j ht).2.1)
        (choice_mem fun ht => (hPaired k ht).2.1)
      refine finish_clique h hFsub hi hj hk ha9 ij.ne (ij.trans jk).ne jk.ne
        (hPaired i) (hPaired j) (hPaired k) ?_ hline
      intro t ht
      rcases hActSplit t ht with htF | htU
      · obtain ⟨v, hv, htv⟩ := cover hFrange htF
        rw [eq3] at hv; simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · exact mem_union_left _ (mem_union_left _ (mem_union_left _ htv))
        · exact mem_union_left _ (mem_union_left _ (mem_union_right _ htv))
        · exact mem_union_left _ (mem_union_right _ htv)
      · rw [hUa] at htU; exact mem_union_right _ htU

end
end Conjectures.TriangleLogSaving.Jg05Proof
