import Conjectures.TriangleLogSaving.Jr15.Packed

/- SPDX-License-Identifier: Apache-2.0
Adapted from the community proof Conjectures.TriangleLogSaving.Je09, goldbach-proofs,
SHA256 34becae28773c1b0b0fdf89158b5645f33cf6fc5d4dad968b1e0e9ce79360a78,
whose recovery strategy and some finite set lemmas are in turn adapted from
Conjectures.TriangleLogSaving.Je01, goldbach-proofs,
SHA256 2572c2421487f64d658886a28be5d04f07f2ce00f18a5e292233d166cda5b365.
The block even tile, its certificates and the chain are new. -/

namespace TLS09.J15
open Finset
open Puncture (V)

/- Column sums of the potential, its values on the ports and its sum over a tile. -/
def increase : V := ![13525413829,-34381539904,-252886842241,0]
def level : ℤ := 36292809626043469603445563801259

def incP (j : ℕ) : ℕ := match j with
  | 0 => 13525413829
  | 1 => 0
  | 2 => 0
  | _ => 0
def incM (j : ℕ) : ℕ := match j with
  | 0 => 0
  | 1 => 34381539904
  | 2 => 252886842241
  | _ => 0

def colSum (j : ℕ) : List ℕ → ℕ
  | [] => 0
  | r :: l => Nat.add (co r j) (colSum j l)

def colRule (x : ℕ) : Bool :=
  decide (cols x).Nodup && (List.range 4).all fun j =>
    Nat.beq (Nat.add (colSum j (cols x)) (incM j)) (Nat.add (Nat.mul (cols x).length (potOff j)) (incP j))

def tsum (j : ℕ) : ℕ → ℕ → ℕ
  | 0, lo => co lo j
  | k+1, lo => Nat.add (tsum j k lo) (tsum j k (Nat.add lo (Nat.pow 2 k)))

def tileSum (j : ℕ) : ℕ :=
  tsum j 11 4 + tsum j 9 2052 + tsum j 8 2564 + tsum j 7 2820 + tsum j 3 2948

lemma tsum_eq (j k lo : ℕ) : tsum j k lo = ∑ r ∈ Ico lo (lo + 2^k), co r j := by
  induction k generalizing lo with
  | zero => simp [tsum]
  | succ k ih =>
    change tsum j k lo + tsum j k (lo + 2^k) = _
    rw [ih,ih,sum_Ico_consecutive _ (Nat.le_add_right ..) (Nat.le_add_right ..)]
    congr 2
    rw [pow_succ]
    omega

lemma tileSum_eq (j : ℕ) : tileSum j = ∑ r ∈ Ico 4 2956, co r j := by
  unfold tileSum
  simp only [tsum_eq]
  change (∑ r ∈ Ico 4 2052, co r j) + (∑ r ∈ Ico 2052 2564, co r j) +
    (∑ r ∈ Ico 2564 2820, co r j) + (∑ r ∈ Ico 2820 2948, co r j) +
    (∑ r ∈ Ico 2948 2956, co r j) = _
  rw [sum_Ico_consecutive _ (by omega) (by omega),sum_Ico_consecutive _ (by omega) (by omega),
    sum_Ico_consecutive _ (by omega) (by omega),sum_Ico_consecutive _ (by omega) (by omega)]

lemma colSum_eq (j : Fin 4) {l : List ℕ} (h : l.Nodup) :
    (∑ r ∈ l.toFinset, vec r j) = (colSum j.val l : ℤ) - (l.length : ℤ) * potOff j.val := by
  induction l with
  | nil => simp [colSum]
  | cons r l ih =>
    obtain ⟨h1,h2⟩ := List.nodup_cons.mp h
    rw [List.toFinset_cons,sum_insert (by simpa using h1),ih h2]
    change (co r j.val : ℤ) - potOff j.val + _ = ((co r j.val + colSum j.val l : ℕ) : ℤ) - _
    rw [List.length_cons]
    push_cast
    ring

set_option maxRecDepth 16384 in
lemma col_ok0 : upto colRule 500 0 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma col_ok1 : upto colRule 500 500 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma col_ok2 : upto colRule 500 1000 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma col_ok3 : upto colRule 500 1500 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma col_ok4 : upto colRule 500 2000 = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma col_ok5 : upto colRule 458 2500 = true := by decide +kernel

lemma col_ok {x : ℕ} (hr : x < 2958) : colRule x = true := by
  by_cases h0 : x < 500
  · exact upto_spec col_ok0 x (by omega) (by omega)
  by_cases h1 : x < 1000
  · exact upto_spec col_ok1 x (by omega) (by omega)
  by_cases h2 : x < 1500
  · exact upto_spec col_ok2 x (by omega) (by omega)
  by_cases h3 : x < 2000
  · exact upto_spec col_ok3 x (by omega) (by omega)
  by_cases h4 : x < 2500
  · exact upto_spec col_ok4 x (by omega) (by omega)
  exact upto_spec col_ok5 x (by omega) (by omega)

lemma increase_eq (j : Fin 4) : increase j = (incP j.val : ℤ) - incM j.val := by
  fin_cases j <;> decide +kernel

lemma bump {x : ℕ} (hx : x ∈ D) (j : Fin 4) : (∑ r ∈ C x, vec r j) = increase j := by
  have h := col_ok (mem_range.mp hx)
  rw [colRule,Bool.and_eq_true] at h
  have h' : colSum j.val (cols x) + incM j.val = (cols x).length * potOff j.val + incP j.val :=
    Nat.eq_of_beq_eq_true (List.all_eq_true.mp h.2 j.val (List.mem_range.mpr j.isLt))
  rw [C,colSum_eq j (of_decide_eq_true h.1),increase_eq]
  have h2 : (colSum j.val (cols x) : ℤ) + incM j.val = (cols x).length * potOff j.val + incP j.val := by
    exact_mod_cast h'
  linear_combination h2

set_option maxRecDepth 16384 in
lemma tile_ok : ∀ j : Fin 4, (tileSum j.val : ℤ) - 2952 * potOff j.val = if j = 3 then level else 0 := by
  decide +kernel

lemma level_eq (j : Fin 4) : (∑ r ∈ Ico 4 2956, vec r j) = if j = 3 then level else 0 := by
  rw [← tile_ok j,tileSum_eq]
  simp only [vec,sum_sub_distrib,sum_const,Nat.card_Ico,nsmul_eq_mul]
  push_cast
  ring

lemma starts : ∀ i : Fin 3, vec i 3 = 0 := by decide +kernel

lemma ends : (∀ j : Fin 4, j ≠ 3 → vec 4 j = vec 3 j) ∧ vec 4 3 * den = vec 3 3 * num := by
  decide +kernel

lemma last_bump : increase 3 = 0 := by decide +kernel

lemma join_value : (vec 4 3 : ℝ) = vec 3 3 * rate := by
  rw [rate,← mul_div_assoc,eq_div_iff den_ne]
  exact_mod_cast ends.2

end TLS09.J15
