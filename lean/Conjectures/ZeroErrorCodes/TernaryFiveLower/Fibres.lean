import Conjectures.ZeroErrorCodes.TernaryFiveLower.Core
import Mathlib.InformationTheory.Hamming
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic

/-
移植自 Ada Folio (Pan Arabica Systems) 在 leaps-in-bounds 的数学证书。
原始来源：https://github.com/daniel-munro/leaps-in-bounds/pull/342
上游提交：2e82f63600246a2774522801c9978c3aa06b6fe6
数理依据：Kamps 与 van Lint (1967)；Östergård 与 Weakley (2002) 第 2 节。
保留原证书的归属；此版本适配冻结命题和平台的核验规则。

MIT License

Copyright (c) 2025 Daniel Munro

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

/-!
# From covering codes to four-coordinate occupancy counts

Split a ticket into one free prediction and four fixed predictions. A ticket
with the same four predictions covers three possible outcomes in the fibre.
A ticket in a neighbouring fibre covers at most one. We express the resulting
inequalities using base-three indices for the finite initial segment search.
-/


namespace TernaryFiveCertificate.Fibres

open Finset

def IsCovering {n : ℕ} (R : ℕ) (C : Finset (Fin n → Fin 3)) : Prop :=
  ∀ x : Fin n → Fin 3, ∃ c ∈ C, hammingDist x c ≤ R

private theorem hammingDist_eq_tail {n : ℕ} (x c : Fin (n + 1) → Fin 3) :
    hammingDist x c = (if x 0 = c 0 then 0 else 1) + hammingDist (Fin.tail x) (Fin.tail c) := by
  conv_lhs => rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail c]
  unfold hammingDist
  rw [Fin.card_filter_univ_succ']
  simp only [Fin.cons_zero, Fin.cons_succ, ne_eq]
  split_ifs <;> simp

abbrev Word (n : Nat) := Fin n → Fin 3

/-- Number of tickets with the specified four-symbol projection. -/
def count (C : Finset (Word 5)) (v : Word 4) : Nat :=
  ∑ c ∈ C, if Fin.tail c = v then 1 else 0

theorem total (C : Finset (Word 5)) : ∑ v, count C v = C.card := by
  unfold count
  rw [sum_comm]
  simp

theorem capacity (C : Finset (Word 5)) (v : Word 4) : count C v ≤ 3 := by
  have h : (C.filter fun c => Fin.tail c = v) ⊆
      (univ : Finset (Fin 3)).image (fun a => Fin.cons a v) := by
    intro c hc
    exact mem_image.mpr ⟨c 0, mem_univ _, (mem_filter.mp hc).2 ▸ Fin.cons_self_tail c⟩
  calc count C v = (C.filter fun c => Fin.tail c = v).card := by simp [count]
       _ ≤ _ := card_le_card h
       _ ≤ (univ : Finset (Fin 3)).card := card_image_le
       _ = 3 := by simp

private def heads (u : Word 4) (c : Word 5) : Finset (Fin 3) :=
  if Fin.tail c = u then univ else if hammingDist u (Fin.tail c) ≤ 1 then {c 0} else ∅

private theorem mem_heads {a : Fin 3} {u : Word 4} {c : Word 5}
    (h : hammingDist (Fin.cons a u) c ≤ 1) : a ∈ heads u c := by
  rw [hammingDist_eq_tail, Fin.cons_zero, Fin.tail_cons] at h
  by_cases he : Fin.tail c = u
  · simp [heads, he]
  have hpos : hammingDist u (Fin.tail c) ≠ 0 := fun hz => he (eq_of_hammingDist_eq_zero hz).symm
  by_cases ha : a = c 0
  · simp [ha] at h
    simp [heads, he, h, ha]
  · simp only [ite_eq_right ha] at h
    omega

/-- Any smaller covering extends to exactly 26 distinct tickets. -/
theorem pad (C : Finset (Word 5)) (hc : IsCovering 1 C) (h : C.card ≤ 26) :
    ∃ D : Finset (Word 5), C ⊆ D ∧ IsCovering 1 D ∧ D.card = 26 := by
  have ht : 26 ≤ (univ : Finset (Word 5)).card := by simp [Word]
  obtain ⟨D, hCD, _, hsize⟩ := exists_subsuperset_card_eq (subset_univ C) h ht
  refine ⟨D, hCD, ?_, hsize⟩
  intro x
  obtain ⟨c, hmem, hd⟩ := hc x
  exact ⟨c, hCD hmem, hd⟩


abbrev encoding : Word 4 ≃ Fin 81 := finFunctionFinEquiv

def numeric (C : Finset (Word 5)) (i : Fin 81) : Nat := count C (encoding.symm i)

theorem numTotal (C : Finset (Word 5)) : ∑ i, numeric C i = C.card :=
  (Equiv.sum_comp encoding.symm (count C)).trans (total C)

theorem numCap (C : Finset (Word 5)) (i : Fin 81) : numeric C i ≤ 3 :=
  capacity C _

private def digits (x y : Nat) := ((List.range 4).filter fun k => x / 3^k % 3 != y / 3^k % 3).length
private theorem hamDigit (x y : Fin 81) : hammingDist (encoding.symm x) (encoding.symm y) = digits x y := by
  unfold hammingDist
  simp only [ne_eq, Fin.ext_iff]
  change (univ.filter (fun k : Fin 4 => (x.val / 3^k.val % 3 : Nat) ≠ y.val / 3^k.val % 3)).card = _
  have r4 : List.range 4 = [0, 1, 2, 3] := rfl
  simp [digits, r4, Fin.card_filter_univ_succ', List.filter_cons, Fin.val_succ]
  split_ifs <;> simp_all

private theorem numericAdj (i j : Fin 81) (hne : i ≠ j)
    (hd : hammingDist (encoding.symm i) (encoding.symm j) ≤ 1) :
    j.val ∈ adj 4 i.val := by
  have hz : hammingDist (encoding.symm i) (encoding.symm j) ≠ 0 :=
    fun h => hne (encoding.symm.injective (eq_of_hammingDist_eq_zero h))
  have hone : hammingDist (encoding.symm i) (encoding.symm j) = 1 := by omega
  simp only [adj, List.mem_filter, List.mem_range, beq_iff_eq]
  refine ⟨j.isLt, ?_⟩
  exact (hamDigit i j).symm.trans hone

private lemma list_sum_comm {α : Type} (s : Finset α) (l : List Nat) (g : α → Nat → Nat) :
    (l.map fun i => ∑ t ∈ s, g t i).sum = ∑ t ∈ s, (l.map (g t)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, sum_add_distrib]

private lemma hit_le {α : Type} (l : List α) (i : α) (h : i ∈ l) (f : α → Nat) :
    f i ≤ (l.map f).sum := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rcases List.mem_cons.mp h with rfl | h'
    · simp
    · simpa using (ih h').trans (Nat.le_add_left _ (f a))

theorem numCover (C : Finset (Word 5)) (hc : IsCovering 1 C) (i : Fin 81) :
    3 ≤ 3 * numeric C i + ((adj 4 i.val).map fun y =>
      numeric C ⟨y % 81, Nat.mod_lt _ (by decide)⟩).sum := by
  let u := encoding.symm i
  have hsub : (univ : Finset (Fin 3)) ⊆ C.biUnion (heads u) := by
    intro a _
    obtain ⟨c, hc', hd⟩ := hc (Fin.cons a u)
    exact mem_biUnion.mpr ⟨c, hc', mem_heads hd⟩
  calc 3 = (univ : Finset (Fin 3)).card := by simp
       _ ≤ _ := card_le_card hsub
       _ ≤ ∑ c ∈ C, (heads u c).card := card_biUnion_le
       _ ≤ _ := by
         unfold numeric count
         rw [mul_sum, list_sum_comm, ← sum_add_distrib]
         apply sum_le_sum
         intro c _
         by_cases he : Fin.tail c = u
         · simp [heads, he, u]
         by_cases hd : hammingDist u (Fin.tail c) ≤ 1
         · let j := encoding (Fin.tail c)
           have hj : encoding.symm j = Fin.tail c := encoding.symm_apply_apply _
           have hij : i ≠ j := by
             intro h
             exact he (by simpa [u, h] using hj.symm)
           have hm := numericAdj i j hij (by simpa [hj, u] using hd)
           let g := fun y : Nat =>
             if Fin.tail c = encoding.symm ⟨y % 81, Nat.mod_lt _ (by decide)⟩ then 1 else 0
           have hg : g j.val = 1 := by
             have hj' : (⟨j.val % 81, Nat.mod_lt _ (by decide)⟩ : Fin 81) = j :=
               Fin.ext (Nat.mod_eq_of_lt j.isLt)
             simp [g, hj', hj]
           have hle := hit_le (adj 4 i.val) j.val hm g
           rw [hg] at hle
           simpa [heads, he, hd, g, u] using (show 1 ≤
             3 * (if Fin.tail c = u then 1 else 0) + ((adj 4 i.val).map g).sum by
               simpa [he] using hle)
         · simp [heads, he, hd]

end TernaryFiveCertificate.Fibres

namespace TernaryFiveCertificate

private def kids (x : ℕ) : List ℕ := [3*x, 3*x+1, 3*x+2]
private def down (g : ℕ → ℕ) (x : ℕ) : ℕ := g (3*x) + g (3*x+1) + g (3*x+2)

-- Count all horizontal neighbors and both copies of the sibling edges.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem adj_children_table : ∀ m : Fin 4, ∀ x : Fin (3^m.val),
    ((adj (m.val+1) (3*x.val)) ++ (adj (m.val+1) (3*x.val+1)) ++
      (adj (m.val+1) (3*x.val+2))).Perm
    (kids x.val ++ kids x.val ++ (adj m.val x.val).flatMap kids) := by decide +kernel

private theorem sum_kids (g : ℕ → ℕ) (l : List ℕ) :
    ((l.flatMap kids).map g).sum = (l.map (down g)).sum := by
  induction l with
  | nil => rfl
  | cons h t ih =>
    simp [List.flatMap_cons, ih, kids, down, Nat.add_assoc]

private theorem sum_neighbors (g : ℕ → ℕ) (m x : ℕ) (hm : m<4) (hx : x<3^m) :
    ((adj (m+1) (3*x)).map g).sum + ((adj (m+1) (3*x+1)).map g).sum +
      ((adj (m+1) (3*x+2)).map g).sum =
    2 * down g x + ((adj m x).map (down g)).sum := by
  have eq := ((adj_children_table ⟨m,hm⟩ ⟨x,hx⟩).map g).sum_eq
  simp only [List.map_append, List.sum_append, sum_kids] at eq
  simpa [kids, down, two_mul, Nat.add_assoc] using eq

private theorem covers_down (g : ℕ → ℕ) (m : ℕ) (hm : m < 4)
    (hc : ∀ y<3^(m+1), 3^(5-(m+1)) ≤ (11-2*(m+1))*g y +
      ((adj (m+1) y).map g).sum) (x : ℕ) (hx : x<3^m) :
    3^(5-m) ≤ (11-2*m)*down g x + ((adj m x).map (down g)).sum := by
  have p : 3^(m+1) = 3^m*3 := pow_succ _ _
  have h₀ := hc (3*x) (by omega)
  have h₁ := hc (3*x+1) (by omega)
  have h₂ := hc (3*x+2) (by omega)
  have h := sum_neighbors g m x hm hx
  have pow : 3^(5-m) = 3^(5-(m+1)) * 3 := by
    rw [← Nat.pow_succ]
    congr 1
    omega
  have coef : 11-2*m=(11-2*(m+1))+2 := by omega
  rw [pow, coef, Nat.add_mul, Nat.add_assoc, ← h]
  unfold down
  simp only [Nat.mul_add] at h₀ h₁ h₂ ⊢
  omega

private def levels (g : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => g
  | n+1 => down (levels g n)

private def descendants : ℕ → ℕ → List ℕ
  | 0, x => [x]
  | n+1, x => descendants n (3*x) ++ descendants n (3*x+1) ++ descendants n (3*x+2)

private theorem sum_levels (g : ℕ → ℕ) (n x : ℕ) :
    levels g n x = ((descendants n x).map g).sum := by
  induction n generalizing x with
  | zero => simp [levels, descendants]
  | succ n ih =>
    simp only [levels, down, ih, descendants, List.map_append, List.sum_append]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Projecting the four-letter fiber counts recovers every initial segment constraint. -/
theorem hierarchy (f : Fin 81 → ℕ) (hsize : ∑ i, f i = 26)
    (hcap : ∀ i, f i ≤ 3)
    (hcov : ∀ x : Fin 81, 3 ≤ 3*f x +
      ((adj 4 x.val).map (fun y => f ⟨y % 81, Nat.mod_lt _ (by decide)⟩)).sum) :
    ∃ q : ℕ → ℕ → ℕ, q 0 0 = 26 ∧
      (∀ m < 4, ∀ x < 3^m, q m x = q (m+1) (3*x) + q (m+1) (3*x+1) + q (m+1) (3*x+2)) ∧
      (∀ m ≤ 4, ∀ x < 3^m, q m x ≤ 3^(5-m)) ∧
      (∀ m ≤ 4, ∀ x < 3^m, 3^(5-m) ≤ (11-2*m)*q m x+((adj m x).map (q m)).sum) := by
  let g : ℕ → ℕ := fun y => f ⟨y % 81, Nat.mod_lt _ (by decide)⟩
  let q : ℕ → ℕ → ℕ := fun m => levels g (4-m)
  have hs (m : ℕ) (hm : m<4) : q m = down (q (m+1)) := by
    dsimp only [q]
    rw [show 4-m = (4-(m+1))+1 by omega]
    rfl
  refine ⟨q, ?_, fun m hm x _ => congrFun (hs m hm) x, ?_, ?_⟩
  · change levels g 4 0 = 26
    rw [sum_levels, show descendants 4 0 = List.ofFn (fun i : Fin 81 => i.val) by decide +kernel,
      List.map_ofFn, List.sum_ofFn]
    simpa [Function.comp_def, g, Nat.mod_eq_of_lt] using hsize
  · intro m hm
    induction hm using Nat.decreasingInduction with
    | self => intro x _; exact hcap _
    | of_succ m h ih =>
      intro x hx
      rw [hs m h]
      unfold down
      have p : 3^(m+1) = 3^m*3 := pow_succ _ _
      have h₀ := ih (3*x) (by omega)
      have h₁ := ih (3*x+1) (by omega)
      have h₂ := ih (3*x+2) (by omega)
      rw [show 5-m = (5-(m+1))+1 by omega, pow_succ]
      omega
  · intro m hm
    induction hm using Nat.decreasingInduction with
    | self =>
      intro x hx
      have h := hcov ⟨x,hx⟩
      have hx' : x < 81 := hx
      simpa [q, levels, g, Nat.mod_eq_of_lt hx'] using h
    | of_succ m h ih => simpa only [hs m h] using covers_down (q (m+1)) m h ih

end TernaryFiveCertificate
