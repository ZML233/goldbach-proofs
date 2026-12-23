import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.EquivFin

/-
A direct signed formula for two hidden layers, inspired by the simplex
subdivision in Brunck et al., arXiv:2610.28587, and the width question
of Zimmermann, arXiv:2610.26795. No polytope or derivative theory is needed.
The finite primitive below tracks the antiderivative of a product formally.
-/

open Finset
noncomputable section
namespace PairSpline
variable {α : Type} [DecidableEq α]


def grade (S U : Finset α) (d : ℕ) : ℝ :=
  (d : ℝ) + (S.card : ℝ) - (U.card : ℝ)

def val (x : α → ℝ) (U : Finset α) (z t k : ℝ) : ℝ :=
  (-1 : ℝ)^U.card * max 0 (t + (∑ i ∈ U, x i) + k * z)

def prim (x : α → ℝ) (S : Finset α) (d : ℕ) (z t : ℝ) : ℝ :=
  ∑ U ∈ S.powerset, val x U z t (grade S U d) / grade S U d

def raw (x : α → ℝ) (S : Finset α) (d : ℕ) (z t : ℝ) : ℝ :=
  ∑ U ∈ S.powerset, val x U z t (grade S U d)

omit [DecidableEq α] in
lemma positive_grade {S U : Finset α} {d : ℕ} (hd : 0 < d) (hU : U ∈ S.powerset) :
    0 < grade S U d := by
  have hle : (U.card : ℝ) ≤ S.card := by exact_mod_cast card_le_card (mem_powerset.mp hU)
  have h : 0 < (d : ℝ) := by exact_mod_cast hd
  unfold grade
  linarith

lemma outside {S : Finset α} {i : α} (hi : i ∈ S) (f : Finset α → ℝ) :
    (∑ U ∈ (S.erase i).powerset, f U) =
    ∑ U ∈ S.powerset, if i ∈ U then 0 else f U := by
  rw [← insert_erase hi, erase_insert (notMem_erase i S),
    sum_powerset_insert (notMem_erase i S)]
  have hg : ∀ U ∈ (S.erase i).powerset, i ∉ U :=
    fun _ h hu => notMem_erase i S (mem_powerset.mp h hu)
  simp
  exact sum_congr rfl fun U hu => (ite_eq_right (hg U hu)).symm

lemma inside {S : Finset α} {i : α} (hi : i ∈ S) (f : Finset α → ℝ) :
    (∑ U ∈ (S.erase i).powerset, f (insert i U)) =
    ∑ U ∈ S.powerset, if i ∈ U then f U else 0 := by
  rw [← insert_erase hi, erase_insert (notMem_erase i S),
    sum_powerset_insert (notMem_erase i S)]
  have hg : ∀ U ∈ (S.erase i).powerset, i ∉ U :=
    fun _ h hu => notMem_erase i S (mem_powerset.mp h hu)
  have hzero : (∑ U ∈ (S.erase i).powerset, if i ∈ U then f U else 0) = 0 :=
    sum_eq_zero fun U hu => ite_eq_right (hg U hu)
  simp [hzero]

lemma count_in (S : Finset α) (f : Finset α → ℝ) :
    (∑ i ∈ S, ∑ U ∈ (S.erase i).powerset, f (insert i U)) =
    ∑ U ∈ S.powerset, (U.card : ℝ) * f U := by
  rw [sum_congr rfl (fun i hi => inside hi f), sum_comm]
  refine sum_congr rfl fun U hu => ?_
  rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (mem_powerset.mp hu)]
  simp

lemma count_out (S : Finset α) (f : Finset α → ℝ) :
    (∑ i ∈ S, ∑ U ∈ (S.erase i).powerset, f U) =
    ∑ U ∈ S.powerset, ((S.card : ℝ) - U.card) * f U := by
  rw [sum_congr rfl (fun i hi => outside hi f), sum_comm]
  refine sum_congr rfl fun U hu => ?_
  have hf (i : α) : (if i ∈ U then (0 : ℝ) else f U) =
      (if i ∉ U then f U else 0) := by by_cases h : i ∈ U <;> simp [h]
  rw [sum_congr rfl (fun i _ => hf i), ← sum_filter]
  have hset : S.filter (fun i => i ∉ U) = S \ U := by ext; simp
  rw [hset, sum_const, nsmul_eq_mul, card_sdiff_of_subset (mem_powerset.mp hu),
    Nat.cast_sub (card_le_card (mem_powerset.mp hu))]

lemma grade_erase {S U : Finset α} {i : α} (hi : i ∈ S) (d : ℕ) :
    grade (S.erase i) U d = grade S U d - 1 := by
  unfold grade
  rw [card_erase_of_mem hi, Nat.cast_sub (card_pos.mpr ⟨i,hi⟩), Nat.cast_one]
  ring

lemma val_insert (x : α → ℝ) {i : α} {U : Finset α} (hu : i ∉ U) (z t k : ℝ) :
    val x (insert i U) z t k = -val x U z (t + x i) k := by
  unfold val
  rw [card_insert_of_notMem hu, sum_insert hu, pow_succ, ← add_assoc t]
  ring

lemma raw_root (x : α → ℝ) {S : Finset α} {i : α} (hi : i ∈ S) (d : ℕ) (t : ℝ) :
    raw x S d (x i) t = 0 := by
  unfold raw
  conv_lhs => arg 1; rw [← insert_erase hi]
  rw [sum_powerset_insert (notMem_erase i S), ← sum_add_distrib]
  refine sum_eq_zero fun U hu => ?_
  have h : i ∉ U := fun h => notMem_erase i S (mem_powerset.mp hu h)
  rw [val_insert x h, add_neg_eq_zero]
  unfold val grade
  rw [card_insert_of_notMem h, Nat.cast_add, Nat.cast_one]
  congr 2
  ring


lemma balance (x : α → ℝ) (S : Finset α) {d : ℕ} (hd : 0 < d) (z t : ℝ) :
    ((d : ℝ) + S.card) * prim x S d z t +
      (∑ i ∈ S, prim x (S.erase i) d z (t + x i)) = raw x S d z t := by
  let f := fun U : Finset α => val x U z t (grade S U d) / grade S U d
  have eq : (∑ i ∈ S, prim x (S.erase i) d z (t + x i)) =
      -(∑ U ∈ S.powerset, (U.card : ℝ) * f U) := by
    rw [← count_in, ← sum_neg_distrib]
    refine sum_congr rfl fun i hi => ?_
    unfold prim
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun U hu => ?_
    have h : i ∉ U := fun h => notMem_erase i S (mem_powerset.mp hu h)
    have hg : grade S (insert i U) d = grade (S.erase i) U d := by
      rw [grade_erase hi]; unfold grade
      rw [card_insert_of_notMem h, Nat.cast_add, Nat.cast_one]; ring
    dsimp [f]
    rw [hg, val_insert x h, neg_div, neg_neg]
  rw [eq]
  unfold prim raw
  rw [mul_sum, ← sum_neg_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun U hu => ?_
  have hk := (positive_grade hd hu).ne'
  dsimp [f]
  rw [← sub_eq_add_neg, ← sub_mul]
  exact mul_div_cancel₀ _ hk

lemma derivative (x : α → ℝ) (S : Finset α) {d : ℕ} (hd : 0 < d)
    {i : α} (hi : i ∈ S) (a t : ℝ) :
    raw x S d a t =
    (∑ j ∈ S, (prim x (S.erase j) d a (t + a) -
      prim x (S.erase j) d (x i) (t + a))) +
    ((d : ℝ) - 1) * (prim x S (d-1) a (t+a) - prim x S (d-1) (x i) (t+a)) := by
  let f := fun U : Finset α =>
    val x U a (t+a) (grade S U (d-1)) / grade S U (d-1) -
    val x U (x i) (t+a) (grade S U (d-1)) / grade S U (d-1)
  have gr (U : Finset α) : grade S U (d-1) = grade S U d - 1 := by
    unfold grade
    rw [Nat.cast_sub hd, Nat.cast_one]
    ring
  have eq (j : α) (hj : j ∈ S) :
      prim x (S.erase j) d a (t+a) - prim x (S.erase j) d (x i) (t+a) =
      ∑ U ∈ (S.erase j).powerset, f U := by
    unfold prim
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun U _ => ?_
    dsimp [f]
    rw [gr, grade_erase hj]
  rw [sum_congr rfl eq, count_out, ← sub_zero (raw x S d a t),
    ← raw_root x hi d (t+a-x i)]
  unfold raw prim
  rw [← sum_sub_distrib, ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun U _ => ?_
  change _ = _ * f U + _ * f U
  rw [← add_mul, show (S.card : ℝ) - U.card + ((d : ℝ) - 1) = grade S U (d-1)
      by rw [gr]; unfold grade; ring]
  have shift (z : ℝ) : val x U z (t+a-z) (grade S U d) =
      val x U z (t+a) (grade S U (d-1)) := by
    unfold val
    rw [gr]
    congr 2
    ring
  have h1 := shift a
  rw [add_sub_cancel_right] at h1
  rw [h1,shift]
  dsimp [f]
  by_cases h : grade S U (d-1) = 0
  · simp [h,val]
  rw [mul_sub, mul_div_cancel₀ _ h, mul_div_cancel₀ _ h]

end PairSpline
end

open Finset
noncomputable section
namespace PairSpline
variable {α : Type} [DecidableEq α]


def topWith (x : α → ℝ) (S : Finset α) (a : ℝ) :=
  if h : S.Nonempty then max a (S.sup' h x) else a

omit [DecidableEq α] in
lemma topWith_eq (x : α → ℝ) (S : Finset α) (a : ℝ) (ha : ∀ i ∈ S, x i ≤ a) :
    topWith x S a = a := by
  by_cases h : S.Nonempty
  · exact (dite_eq_left h).trans (max_eq_left (sup'_le h x ha))
  · exact dite_eq_right h

omit [DecidableEq α] in
lemma topWith_eq_of_mem (x : α → ℝ) (S : Finset α) (a : ℝ) {i : α}
    (hi : i ∈ S) (hle : a ≤ x i) (hmax : ∀ j ∈ S, x j ≤ x i) :
    topWith x S a = x i := by
  have h : S.Nonempty := ⟨i,hi⟩
  have e : S.sup' h x = x i := le_antisymm (sup'_le h x hmax) (le_sup' x hi)
  simp [topWith,h,e,max_eq_right hle]

lemma erase_top (x : α → ℝ) {S : Finset α} {i j : α} (hi : i ∈ S)
    (hm : ∀ l ∈ S, x l ≤ x i) (hj : j ∈ S) :
    topWith x (S.erase j) (x j) = x i := by
  by_cases h : i = j
  · subst j
    exact topWith_eq x _ _ (fun l hl => hm l (mem_of_mem_erase hl))
  exact topWith_eq_of_mem x _ _ (mem_erase.mpr ⟨h,hi⟩) (hm j hj)
    (fun l hl => hm l (mem_of_mem_erase hl))

def branch (x : α → ℝ) (S : Finset α) (d : ℕ) (a t : ℝ) :=
  prim x S d (topWith x S a) t

def edge (x : α → ℝ) (S : Finset α) (d : ℕ) (t : ℝ) :=
  if h : S.Nonempty then prim x S d (S.sup' h x) t else 0

omit [DecidableEq α] in
lemma edge_top (x : α → ℝ) {S : Finset α} {i : α} (hi : i ∈ S)
    (hm : ∀ l ∈ S, x l ≤ x i) (d : ℕ) (t : ℝ) :
    edge x S d t = prim x S d (x i) t := by
  have h : S.Nonempty := ⟨i,hi⟩
  have e : S.sup' h x = x i := le_antisymm (sup'_le h x hm) (le_sup' x hi)
  simp [edge,h,e]

lemma edge_formula (x : α → ℝ) (S : Finset α) {d : ℕ} (hd : 0 < d) (t : ℝ) :
    ((d : ℝ) + S.card) * edge x S d t =
      -(∑ j ∈ S, branch x (S.erase j) d (x j) (t + x j)) := by
  by_cases h : S.Nonempty
  · obtain ⟨i,hi,hm⟩ := exists_max_image S x h
    rw [edge_top x hi hm, ← add_eq_zero_iff_eq_neg]
    have hb (j : α) (hj : j ∈ S) :
        branch x (S.erase j) d (x j) (t + x j) =
        prim x (S.erase j) d (x i) (t + x j) := by
      rw [branch, erase_top x hi hm hj]
    rw [sum_congr rfl hb, balance x S hd, raw_root x hi]
  · simp [edge,not_nonempty_iff_eq_empty.mp h]

def twig (x : α → ℝ) (S : Finset α) (d : ℕ) (a t : ℝ) (j : α) :=
  branch x (S.erase j) d a (t + max a (x j)) -
  branch x (S.erase j) d a (t + x j) -
  branch x (S.erase j) d (x j) (t + max a (x j))


lemma branch_formula (x : α → ℝ) {S : Finset α} (h : S.Nonempty)
    {d : ℕ} (hd : 0 < d) (a t : ℝ) :
    ((d : ℝ) + S.card) * branch x S d a t =
    (∑ j ∈ S, twig x S d a t j) +
      ((d : ℝ) - 1) * (branch x S (d-1) a (t+a) - edge x S (d-1) (t+a)) := by
  obtain ⟨i,hi,hm⟩ := exists_max_image S x h
  rcases le_total (x i) a with ha|ha
  · have hall : ∀ j ∈ S, x j ≤ a := fun j hj => (hm j hj).trans ha
    have step (j : α) (hj : j ∈ S) :
        twig x S d a t j =
        prim x (S.erase j) d a (t+a) - prim x (S.erase j) d (x i) (t+a)
        - prim x (S.erase j) d a (t+x j) := by
      unfold twig branch
      rw [erase_top x hi hm hj, topWith_eq x _ _ (fun l hl => hall l (mem_of_mem_erase hl)),
        max_eq_left (hall j hj)]
      ring
    rw [sum_congr rfl step, sum_sub_distrib, edge_top x hi hm]
    unfold branch
    rw [topWith_eq x S a hall]
    have hbal := balance x S hd a t
    rw [derivative x S hd hi] at hbal
    linarith
  · have step (j : α) (hj : j ∈ S) :
        twig x S d a t j = -branch x (S.erase j) d (x j) (t+x j) := by
      unfold twig
      rcases le_or_gt a (x j) with hle|hlt
      · rw [max_eq_right hle]
        ring
      have hne : i ≠ j := fun he => (not_lt.mpr ha) (he.symm ▸ hlt)
      unfold branch
      rw [erase_top x hi hm hj, topWith_eq_of_mem x _ _ (mem_erase.mpr ⟨hne,hi⟩) ha
        (fun l hl => hm l (mem_of_mem_erase hl))]
      ring
    rw [sum_congr rfl step, sum_neg_distrib, ← edge_formula x S hd,
      edge_top x hi hm, edge_top x hi hm]
    unfold branch
    rw [topWith_eq_of_mem x S a hi ha hm]
    ring

omit [DecidableEq α] in
lemma branch_empty (x : α → ℝ) (a t : ℝ) (d : ℕ) :
    branch x ∅ d a t = max 0 (t + (d : ℝ)*a) / (d : ℝ) := by
  simp [branch,topWith,prim,val,grade]

end PairSpline
end

open Finset
noncomputable section
namespace PairSpline
variable {α : Type} [DecidableEq α]


def part (x : α → ℝ) (A U S : Finset α) : ℝ :=
  if U ⊆ S then
    if h : S.Nonempty then
      val x U (S.sup' h x) (-(∑ i ∈ A, x i)) ((A.card : ℝ) - U.card) /
        ((A.card : ℝ) - U.card)
    else 0
  else 0

lemma part_sum (x : α → ℝ) {S A : Finset α} (hS : S ⊆ A) :
    (∑ U ∈ A.powerset, part x A U S) =
      edge x S (A.card - S.card) (-(∑ i ∈ A, x i)) := by
  unfold part edge
  rw [← sum_filter]
  have he : A.powerset.filter (fun U => U ⊆ S) = S.powerset := by
    ext U
    simp only [mem_filter,mem_powerset]
    exact ⟨fun h => h.2,fun h => ⟨h.trans hS,h⟩⟩
  rw [he]
  by_cases hs : S.Nonempty
  · simp only [hs,dite_true,prim,grade,Nat.cast_sub (card_le_card hS),sub_add_cancel]
  · simp [hs]

lemma cancel (A : Finset α) {i : α} (hi : i ∈ A) (f : Finset α → ℝ)
    (hf : ∀ S : Finset α, f (insert i S) = f S) :
    ∑ S ∈ A.powerset, (-1 : ℝ)^S.card * f S = 0 := by
  rw [← insert_erase hi, sum_powerset_insert (notMem_erase i A), ← sum_add_distrib]
  refine sum_eq_zero fun S hS => ?_
  have h : i ∉ S := fun h => notMem_erase i A (mem_powerset.mp hS h)
  rw [hf, card_insert_of_notMem h, pow_succ]
  ring

lemma part_unchanged (x : α → ℝ) {A U : Finset α} {i : α} (hi : i ∉ U)
    (hval : ((A.card : ℝ) - U.card) * x i ≤ (∑ j ∈ A, x j) - ∑ j ∈ U, x j)
    (hk : 0 < (A.card : ℝ) - U.card) (S : Finset α) :
    part x A U (insert i S) = part x A U S := by
  have hiff : U ⊆ insert i S ↔ U ⊆ S := by
    refine ⟨fun h j hj => (mem_insert.mp (h hj)).resolve_left ?_,fun h => h.trans (subset_insert i S)⟩
    rintro rfl; contradiction
  unfold part
  by_cases h : U ⊆ S
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h,
      dite_eq_left (insert_nonempty i S)]
    by_cases hS : S.Nonempty
    · rw [dite_eq_left hS, sup'_insert hS,
        show x i ⊔ S.sup' hS x = max (x i) (S.sup' hS x) from rfl]
      rcases le_total (x i) (S.sup' hS x) with hle|hle
      · rw [max_eq_right hle]
      rw [max_eq_left hle]
      unfold val
      have hlow := mul_le_mul_of_nonneg_left hle hk.le
      rw [max_eq_left (by linarith : -(∑ j ∈ A, x j) + (∑ j ∈ U,x j) +
        ((A.card : ℝ) - U.card) * x i ≤ 0),
        max_eq_left (by linarith : -(∑ j ∈ A, x j) + (∑ j ∈ U,x j) +
        ((A.card : ℝ) - U.card) * S.sup' hS x ≤ 0)]
    · rw [dite_eq_right hS, not_nonempty_iff_eq_empty.mp hS]
      simp only [insert_empty_eq, sup'_singleton,val]
      rw [max_eq_left (by linarith),mul_zero,zero_div]
  · rw [ite_eq_right (mt hiff.mp h),ite_eq_right h]

lemma cancel_part (x : α → ℝ) {A U : Finset α} (hu : U ∈ A.powerset) :
    ∑ S ∈ A.powerset, (-1 : ℝ)^S.card * part x A U S = 0 := by
  have hs := mem_powerset.mp hu
  by_cases he : U = A
  · subst U
    simp [part]
  have hne : (A \ U).Nonempty := sdiff_nonempty.mpr (fun h => he (Subset.antisymm hs h))
  obtain ⟨i,hi,hmin⟩ := exists_min_image (A \ U) x hne
  obtain ⟨hia,hiu⟩ := mem_sdiff.mp hi
  have hcard : (((A \ U).card : ℕ) : ℝ) = (A.card : ℝ) - U.card := by
    rw [card_sdiff_of_subset hs,Nat.cast_sub (card_le_card hs)]
  have hk : 0 < (A.card : ℝ) - U.card := by
    rw [← hcard]
    exact_mod_cast card_pos.mpr hne
  have hval := sum_le_sum hmin
  rw [sum_const,nsmul_eq_mul,hcard,sum_sdiff_eq_sub hs] at hval
  exact cancel A hia _ (part_unchanged x hiu hval hk)

lemma all_edges_cancel (x : α → ℝ) (A : Finset α) :
    (∑ S ∈ A.powerset,
      (-1 : ℝ)^S.card * edge x S (A.card-S.card) (-(∑ i ∈ A, x i))) = 0 := by
  have eq (S : Finset α) (hS : S ∈ A.powerset) :
      (-1 : ℝ)^S.card * edge x S (A.card-S.card) (-(∑ i ∈ A, x i)) =
      ∑ U ∈ A.powerset, (-1 : ℝ)^S.card * part x A U S := by
    rw [← part_sum x (mem_powerset.mp hS),mul_sum]
  rw [sum_congr rfl eq,sum_comm]
  exact sum_eq_zero fun U hu => cancel_part x hu


def proper (A : Finset α) := A.powerset.erase A

lemma mem_proper {A U : Finset α} (hu : U ∈ proper A) :
    U ⊆ A ∧ U.card < A.card := by
  obtain ⟨hne,h⟩ := mem_erase.mp hu
  have hs := mem_powerset.mp h
  exact ⟨hs,card_lt_card ⟨hs,fun e => hne (Subset.antisymm hs e)⟩⟩

def corr (A : Finset α) (x : α → ℝ) : ℝ :=
  (-1 : ℝ)^A.card * ∑ U ∈ proper A, (-1 : ℝ)^U.card *
    ((∑ j ∈ U, x j) - ∑ j ∈ A, x j) / ((A.card : ℝ) - U.card)

lemma part_full (x : α → ℝ) {A U : Finset α} {i : α} (hi : i ∈ A)
    (hm : ∀ l ∈ A, x l ≤ x i) (hu : U ∈ proper A) :
    part x A U A = (-1 : ℝ)^U.card * x i +
      (-1 : ℝ)^U.card * ((∑ j ∈ U, x j) - ∑ j ∈ A,x j) / ((A.card : ℝ) - U.card) := by
  obtain ⟨hs,hlt⟩ := mem_proper hu
  have hk : 0 < (A.card : ℝ) - U.card := sub_pos.mpr (by exact_mod_cast hlt)
  have h : A.Nonempty := ⟨i,hi⟩
  have e : A.sup' h x = x i := le_antisymm (sup'_le h x hm) (le_sup' x hi)
  have hsum : (∑ l ∈ A \ U, x l) ≤ ∑ _l ∈ A \ U, x i :=
    sum_le_sum fun l hl => hm l (mem_sdiff.mp hl).1
  rw [sum_sdiff_eq_sub hs,sum_const,nsmul_eq_mul,card_sdiff_of_subset hs,
    Nat.cast_sub (card_le_card hs)] at hsum
  unfold part val
  rw [ite_eq_left hs,dite_eq_left h,e,max_eq_right (by linarith)]
  field_simp
  ring

lemma full_edge (x : α → ℝ) {A : Finset α} {i : α} (hi : i ∈ A)
    (hm : ∀ l ∈ A, x l ≤ x i) :
    (-1 : ℝ)^A.card * edge x A 0 (-(∑ j ∈ A,x j)) = corr A x - x i := by
  have hparts := part_sum x (Subset.refl A)
  rw [Nat.sub_self,← sum_erase_add _ _ (mem_powerset.mpr (Subset.refl A))] at hparts
  have hz : part x A A A = 0 := by simp [part]
  rw [hz,add_zero] at hparts
  have hsign := cancel A hi (fun _ => 1) (fun _ => rfl)
  simp only [mul_one] at hsign
  rw [← sum_erase_add _ _ (mem_powerset.mpr (Subset.refl A))] at hsign
  have hs : (∑ U ∈ proper A, (-1 : ℝ)^U.card) = -(-1 : ℝ)^A.card :=
    eq_neg_of_add_eq_zero_left hsign
  rw [← hparts]
  change (-1 : ℝ)^A.card * (∑ U ∈ proper A, part x A U A) = _
  rw [sum_congr rfl (fun U hu => part_full x hi hm hu),sum_add_distrib,← sum_mul,hs]
  have hsq : ((-1 : ℝ)^A.card)^2 = 1 := by rw [← pow_mul,mul_comm,pow_mul]; norm_num
  unfold corr
  linear_combination -(x i) * hsq

def netSum (A : Finset α) (x : α → ℝ) : ℝ :=
  ∑ S ∈ proper A, (-1 : ℝ)^S.card * edge x S (A.card-S.card) (-(∑ j ∈ A, x j))

theorem assemble (x : α → ℝ) {A : Finset α} {i : α} (hi : i ∈ A)
    (hm : ∀ l ∈ A, x l ≤ x i) : netSum A x + corr A x = x i := by
  have h := all_edges_cancel x A
  rw [← sum_erase_add _ _ (mem_powerset.mpr (Subset.refl A)), Nat.sub_self,
    full_edge x hi hm] at h
  change netSum A x + (corr A x - x i) = 0 at h
  linarith

end PairSpline
end

open Finset Nat
namespace PairSpline

/-- Number of second-layer terms for a branch with m indices and parameter r+1. -/
def bill : ℕ → ℕ → ℕ
  | 0, _ => 1
  | m+1, r => Nat.rec (3*(m+1)*bill m 0)
      (fun k prev => 3*(m+1)*bill m (k+1) + (prev + (m+1)*bill m k)) r

lemma bill_zero (m : ℕ) : bill (m+1) 0 = 3*(m+1)*bill m 0 := by
  rw [bill]
  rfl

lemma bill_step (m r : ℕ) :
    bill (m+1) (r+1) = 3*(m+1)*bill m (r+1) + (bill (m+1) r + (m+1)*bill m r) := by
  rfl

def charge (m d : ℕ) := m * bill (m-1) (d-1)

def total (n : ℕ) := ∑ k ∈ range n, n.choose k * charge k (n-k)

lemma bill_bound (m r : ℕ) : bill m r ≤ m.factorial * 4^m * 5^r := by
  induction m generalizing r with
  | zero =>
    simp only [bill, factorial_zero,pow_zero,one_mul]
    exact Nat.succ_le_of_lt (by positivity)
  | succ m ih =>
    induction r with
    | zero =>
      rw [bill_zero, factorial_succ,pow_succ]
      calc
        _ ≤ 3*(m+1)*(m.factorial * 4^m * 5^0) := Nat.mul_le_mul_left _ (ih 0)
        _ ≤ _ := by
          rw [show (m+1) * m.factorial * (4^m * 4) * 5^0 =
            4*(m+1)*(m.factorial * 4^m * 5^0) by ring]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
    | succ r hr =>
      rw [bill_step]
      calc
        _ ≤ 3*(m+1)*(m.factorial*4^m*5^(r+1)) +
              ((m+1).factorial * 4^(m+1) * 5^r + (m+1)*(m.factorial * 4^m * 5^r)) :=
           Nat.add_le_add (Nat.mul_le_mul_left _ (ih _))
             (Nat.add_le_add hr (Nat.mul_le_mul_left _ (ih _)))
        _ = _ := by rw [factorial_succ,pow_succ,pow_succ]; ring

def term (n k : ℕ) := n.choose k * k.factorial * 4^(k-1) * 5^(n-k-1)

lemma charge_le (n k : ℕ) : n.choose k * charge k (n-k) ≤ term n k := by
  cases k with
  | zero => simp [charge]
  | succ k =>
    unfold charge term
    rw [factorial_succ, Nat.add_one_sub_one]
    calc
      _ ≤ n.choose (k+1) * ((k+1) * (k.factorial * 4^k * 5^(n-(k+1)-1))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (bill_bound k _))
      _ = _ := by ring

lemma term_step (n k : ℕ) (hk : 1 ≤ k) (h : k+2 ≤ n) : 3*term n k ≤ 2*term n (k+1) := by
  have eq : 5 * term n (k+1) = 4 * (n-k) * term n k := by
    unfold term
    rw [factorial_succ, ← mul_assoc (n.choose _) (k+1), Nat.choose_succ_right_eq,
      show n-k-1 = n-(k+1)-1+1 by omega,
      show k+1-1 = k-1+1 by omega,pow_succ 4,pow_succ 5]
    ring
  have ht := Nat.mul_le_mul_right (term n k) (show 8 ≤ 4 * (n-k) by omega)
  omega

lemma sum_term (n m : ℕ) (hm : 1 ≤ m) (hn : m < n) :
    (∑ k ∈ range (m+1), n.choose k * charge k (n-k)) ≤ 3 * term n m := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [sum_range_succ]
    have h := charge_le n (m+1)
    rcases Nat.eq_zero_or_pos m with hz|hp
    · subst m
      simp only [zero_add,range_one,sum_singleton,charge,zero_mul,mul_zero] at *
      omega
    have t := term_step n m hp hn
    have b := ih hp (by omega)
    omega

lemma total_bound {n : ℕ} (hn : 2 ≤ n) : total n ≤ 3 * n.factorial * 4^(n-2) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h := sum_term (m+2) (m+1) (by omega) (by omega)
  unfold total
  refine h.trans_eq ?_
  unfold term
  rw [Nat.choose_succ_self_right,← factorial_succ,show m+2-(m+1)-1 = 0 by omega,
    pow_zero,mul_one,show m+1-1 = m+2-2 by omega]
  ring

end PairSpline

open Finset Nat
namespace PairSpline

def mult (n k : ℕ) := n.choose k * (k.factorial / 2) * (n-k)
def chunk (n k : ℕ) := mult n k * k^(n-k-1)
def cat (n : ℕ) := ∑ k ∈ Icc 2 (n-1), chunk n k
def allowed (n : ℕ) := 3^(n-2) * cat n

lemma mult_up {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    mult (n+1) (k+1) = (n+1)*mult n k := by
  have he : 2 * (k.factorial / 2) = k.factorial :=
    Nat.mul_div_cancel' (Nat.dvd_factorial (by decide) hk)
  have hf : (k+1).factorial / 2 = (k+1) * (k.factorial / 2) := by
    rw [factorial_succ]
    conv_lhs => rw [← he, mul_left_comm, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  unfold mult
  rw [hf, Nat.succ_sub_succ, ← mul_assoc, ← Nat.add_one_mul_choose_eq]
  ring

lemma mult_next (n k : ℕ) :
    mult (n+1) k * (n-k) = (n+1)*mult n k := by
  unfold mult
  rw [show (n+1).choose k * (k.factorial/2) * (n+1-k) =
      ((n+1).choose k * (n+1-k)) * (k.factorial/2) by ring,
    ← Nat.choose_mul_succ_eq]
  ring

lemma binomial_lower (k r : ℕ) :
    k^r + r * k^(r-1) ≤ (k+1)^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ (k+1), Nat.add_one_sub_one]
    cases r with
    | zero => simp
    | succ r =>
      apply le_trans _ (Nat.mul_le_mul_right _ ih)
      rw [Nat.add_one_sub_one,pow_succ k (r+1),pow_succ k r]
      calc
        _ ≤ _ + (r+1)*k^r := Nat.le_add_right _ _
        _ = _ := by ring

lemma chunk_bound {k n : ℕ} (hk : 2 ≤ k) (hn : k ≤ n) :
    (n+2) * (chunk (n+1) k + (n+1)*chunk n k) ≤ chunk (n+2) (k+1) := by
  unfold chunk
  rw [mult_up hk,show n+2-(k+1)-1 = n-k by omega,show n+1-k-1 = n-k by omega]
  calc
    _ = (n+2) * mult (n+1) k * (k^(n-k) + (n-k)*k^(n-k-1)) := by
      rw [show (n+1)*(mult n k*k^(n-k-1)) = mult (n+1) k*(n-k)*k^(n-k-1)
        by rw [mult_next]; ring]
      ring
    _ ≤ _ := Nat.mul_le_mul_left _ (binomial_lower k (n-k))

lemma cat_inclusive (n : ℕ) :
    cat n = ∑ k ∈ Icc 2 n, chunk n k := by
  refine sum_subset (fun k hk => mem_Icc.mpr ⟨(mem_Icc.mp hk).1,
    le_trans (mem_Icc.mp hk).2 (Nat.sub_le _ _)⟩) ?_
  intro k hk hn
  rw [mem_Icc] at hk hn
  have h : k = n := by omega
  simp [chunk, mult, h]

lemma cat_step (n : ℕ) : (n+2)*(cat (n+1) + (n+1)*cat n) ≤ cat (n+2) := by
  rw [cat_inclusive n,show cat (n+1) = ∑ k ∈ Icc 2 n, chunk (n+1) k by
    simp [cat],mul_sum (Icc 2 n) _ (n+1), ← sum_add_distrib,mul_sum]
  calc
    _ ≤ ∑ k ∈ Icc 2 n, chunk (n+2) (k+1) := by
      apply sum_le_sum
      intro k hk
      exact chunk_bound (mem_Icc.mp hk).1 (mem_Icc.mp hk).2
    _ = ∑ j ∈ (Icc 2 n).image (fun k => k+1), chunk (n+2) j := by
      rw [sum_image]; intro i _ j _ h; exact Nat.succ.inj h
    _ ≤ cat (n+2) := by
      unfold cat
      apply sum_le_sum_of_subset
      intro j hj
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
      rw [mem_Icc] at hk ⊢
      omega


def standard (n : ℕ) := 3 * n.factorial * 4^(n-2) + n*(n-1)

lemma more_allowed {n : ℕ} (h : 2 ≤ n) :
    3*(n+2)*(allowed (n+1)+3*(n+1)*allowed n) ≤ allowed (n+2) := by
  unfold allowed
  rw [show n+2-2 = n+1-2+1 by omega, pow_succ 3 (n+1-2)]
  calc
    _ = 3^(n+1-2) * 3 * ((n+2)*(cat (n+1)+(n+1)*cat n)) := by
      rw [show n+1-2 = n-2+1 by omega,pow_succ 3]
      ring
    _ ≤ _ := Nat.mul_le_mul_left _ (cat_step n)

lemma standard_step {n : ℕ} (h : 2 ≤ n) :
    standard (n+2) ≤ 3*(n+2)*(standard (n+1)+3*(n+1)*standard n) := by
  unfold standard
  rw [factorial_succ, factorial_succ,show n+2-2 = n-2+2 by omega,
    show n+1-2 = n-2+1 by omega,show n+1-1 = n by omega,show n+2-1 = n+1 by omega,
    pow_add,pow_succ 4 (n-2)]
  have top : (n+2)*(n+1) ≤ 3*(n+2)*((n+1)*n+3*(n+1)*(n*(n-1))) := by
    calc
      _ ≤ (n+2)*(n+1)*(3*n) := Nat.le_mul_of_pos_right _ (by omega)
      _ = 3*(n+2)*((n+1)*n) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  calc
    _ ≤ 3*((n+2)*((n+1)*n.factorial))*(4^(n-2)*4^2) +
         3*(n+2)*((n+1)*n+3*(n+1)*(n*(n-1))) := Nat.add_le_add_left top _
    _ ≤ _ := by
      calc
        _ ≤ _ + 15*(n+2)*(n+1)*n.factorial*4^(n-2) := Nat.le_add_right _ _
        _ = _ := by ring

lemma standard_bound (n : ℕ) (h : 8 ≤ n) : standard n ≤ allowed n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < 10
    · interval_cases n <;> decide
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n by omega)
    have a := ih m (by omega) (by omega)
    have b := ih (m+1) (by omega) (by omega)
    exact (standard_step (n := m) (by omega)).trans
      ((Nat.mul_le_mul_left _ (Nat.add_le_add b (Nat.mul_le_mul_left _ a))).trans
       (more_allowed (by omega)))

theorem fits {n : ℕ} (hn : 4 ≤ n) :
    total n + 2 ≤ allowed n - n*(n-1) + 2 := by
  by_cases hb : n < 8
  · interval_cases n <;> decide
  have ht := total_bound (n := n) (by omega)
  have hs := standard_bound n (by omega)
  unfold standard at hs
  omega

end PairSpline

open Finset
noncomputable section
namespace PairSpline

variable {n p q r : ℕ}

abbrev Inc (n : ℕ) := Fin n → ℝ
abbrev Layer (n p : ℕ) := Fin p → Inc n

def dot (w x : Inc n) := ∑ i, w i * x i

def resp (W : Layer n p) (u : Inc p) (x : Inc n) :=
  ∑ k, u k * max 0 (dot (W k) x)

def Has (W : Layer n p) (f : Inc n → ℝ) : Prop :=
  ∃ u, ∀ x, resp W u x = f x

def Does (W : Layer n p) (q : ℕ) (f : Inc n → ℝ) : Prop :=
  ∃ (U : Layer p q) (v : Inc q), ∀ x, (∑ j, v j * max 0 (resp W (U j) x)) = f x

variable {W : Layer n p} {f g : Inc n → ℝ}

lemma Has.congr (h : Has W f) (e : ∀ x, f x = g x) : Has W g := (funext e) ▸ h
lemma Does.congr (h : Does W q f) (e : ∀ x, f x = g x) : Does W q g := (funext e) ▸ h

lemma Has.plus (h : Has W f) (l : Has W g) : Has W (fun x => f x + g x) := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,hv⟩ := l
  refine ⟨fun i => u i + v i, fun x => ?_⟩
  simp only [← hu,← hv,resp,add_mul,sum_add_distrib]

lemma Has.times (h : Has W f) (c : ℝ) : Has W (fun x => c * f x) := by
  obtain ⟨u,hu⟩ := h
  refine ⟨fun i => c * u i, fun x => ?_⟩
  simp only [← hu,resp,mul_assoc,mul_sum]

lemma Has.minus (h : Has W f) (l : Has W g) : Has W (fun x => f x - g x) :=
  (h.plus (l.times (-1))).congr fun x => by ring

lemma Has.sum {ι : Type} (s : Finset ι) {F : ι → Inc n → ℝ}
    (h : ∀ i ∈ s, Has W (F i)) : Has W (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,fun _ => by simp [resp]⟩
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).plus (ih fun j hj => h j (mem_insert_of_mem hj))

lemma Does.plus (h : Does W q f) (l : Does W r g) :
    Does W (q+r) (fun x => f x + g x) := by
  obtain ⟨U,v,hu⟩ := h
  obtain ⟨T,w,ht⟩ := l
  refine ⟨Fin.append U T,Fin.append v w, fun x => ?_⟩
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right,hu,ht]

lemma Does.times (h : Does W q f) (c : ℝ) : Does W q (fun x => c * f x) := by
  obtain ⟨U,v,hu⟩ := h
  refine ⟨U,fun j => c * v j,fun x => ?_⟩
  simp only [← hu,mul_assoc,mul_sum]

lemma Does.minus (h : Does W q f) (l : Does W r g) :
    Does W (q+r) (fun x => f x - g x) :=
  (h.plus (l.times (-1))).congr fun x => by ring

lemma Does.blank (W : Layer n p) (q : ℕ) : Does W q (fun _ => 0) :=
  ⟨fun _ _ => 0,fun _ => 0, fun _ => by simp⟩

lemma Does.pad (h : Does W q f) (hqr : q ≤ r) : Does W r f := by
  rw [← Nat.add_sub_of_le hqr]
  exact (h.plus (Does.blank W (r-q))).congr fun _ => add_zero _

lemma Does.sum {ι : Type} (s : Finset ι) (b : ι → ℕ) {F : ι → Inc n → ℝ}
    (h : ∀ i ∈ s, Does W (b i) (F i)) :
    Does W (∑ i ∈ s, b i) (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using Does.blank W 0
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).plus (ih fun j hj => h j (mem_insert_of_mem hj))

lemma Does.uniform {ι : Type} (s : Finset ι) (q : ℕ) {F : ι → Inc n → ℝ}
    (h : ∀ i ∈ s, Does W q (F i)) :
    Does W (s.card * q) (fun x => ∑ i ∈ s, F i x) := by
  simpa using Does.sum s (fun _ => q) h

lemma Does.unscale {c : ℝ} (h : Does W q (fun x => c * f x)) (hc : c ≠ 0) :
    Does W q f := (h.times c⁻¹).congr fun _ => inv_mul_cancel_left₀ hc _

lemma Has.relu (h : Has W f) : Does W 1 (fun x => max 0 (f x)) := by
  obtain ⟨u,hu⟩ := h
  exact ⟨fun _ => u,fun _ => 1,fun x => by simp [hu]⟩

lemma Has.pass (h : Has W f) : Does W 2 f := by
  apply (h.relu.minus (h.times (-1)).relu).congr
  intro x
  simp only [neg_one_mul]
  rcases le_total 0 (f x) with h|h
  · rw [max_eq_right h,max_eq_left (by linarith : -f x ≤ 0),sub_zero]
  rw [max_eq_left h,max_eq_right (by linarith : 0 ≤ -f x)]
  ring

end PairSpline
end

open Finset
noncomputable section
namespace PairSpline

variable {n p q r : ℕ}
variable {W : Layer n p}

def Rich (W : Layer n p) : Prop :=
  (∀ i : Fin n, Has W (fun x => x i)) ∧
  (∀ i j : Fin n, Has W (fun x => max (x i) (x j)))

def unitRow (i : Fin n) : Inc n := fun j => if i = j then 1 else 0
def diffRow (i j : Fin n) : Inc n := fun l => unitRow i l - unitRow j l

lemma dot_unit (i : Fin n) (x : Inc n) : dot (unitRow i) x = x i := by
  simp [dot,unitRow]

lemma dot_diff (i j : Fin n) (x : Inc n) : dot (diffRow i j) x = x i - x j := by
  simp only [diffRow,dot,sub_mul,sum_sub_distrib]
  exact congrArg₂ (· - ·) (dot_unit i x) (dot_unit j x)

lemma row (W : Layer n p) (k : Fin p) : Has W (fun x => max 0 (dot (W k) x)) := by
  refine ⟨unitRow k,fun x => ?_⟩
  simp [resp,unitRow]

lemma diff_eq (a b : ℝ) : max 0 (a-b) - max 0 (b-a) = a-b := by
  rcases le_total a b with h|h
  · rw [max_eq_left (by linarith : a-b ≤ 0),max_eq_right (by linarith : 0 ≤ b-a)]
    ring
  rw [max_eq_right (by linarith : 0 ≤ a-b),max_eq_left (by linarith : b-a ≤ 0)]
  ring

lemma first_pairs (n : ℕ) :
    ∃ L : Layer n (n.choose 2), ∀ i j : Fin n, i < j → ∃ k, L k = diffRow i j := by
  let P := powersetCard 2 (univ : Finset (Fin n))
  have hp (s : ↥P) : s.val.Nonempty := by
    have h := (mem_powersetCard.mp s.property).2
    exact card_pos.mp (by rw [h]; decide)
  have hc : P.card = n.choose 2 := by simp [P]
  let e := Finset.equivFinOfCardEq hc
  let F := fun s : ↥P => diffRow (s.val.min' (hp s)) (s.val.max' (hp s))
  refine ⟨fun k => F (e.symm k),fun i j hij => ?_⟩
  have hm : ({i,j} : Finset (Fin n)) ∈ P :=
    mem_powersetCard.mpr ⟨subset_univ _,card_pair hij.ne⟩
  refine ⟨e ⟨{i,j},hm⟩, ?_⟩
  simp only [Equiv.symm_apply_apply]
  simp [F,min_eq_left hij.le,max_eq_right hij.le]

theorem rich (n : ℕ) (hn : 0 < n) :
    ∃ W : Layer n (n.choose 2 + n + 1), Rich W := by
  obtain ⟨L,hL⟩ := first_pairs n
  let o : Fin n := ⟨0,hn⟩
  let B : Layer n n := fun i => if i = o then unitRow o else diffRow i o
  let D : Layer n 1 := fun _ l => -unitRow o l
  let W := Fin.append (Fin.append L B) D
  have forward (i j : Fin n) (h : i < j) : Has W (fun x => max 0 (x i - x j)) := by
    obtain ⟨k,hk⟩ := hL i j h
    apply (row W (Fin.castAdd 1 (Fin.castAdd n k))).congr
    intro x
    simp only [W,Fin.append_left,hk,dot_diff]
  have extra (i : Fin n) : Has W (fun x => max 0 (dot (B i) x)) := by
    apply (row W (Fin.castAdd 1 (Fin.natAdd (n.choose 2) i))).congr
    intro x
    simp only [W,Fin.append_left,Fin.append_right]
  have start : Has W (fun x => x o) := by
    apply ((extra o).minus (row W (Fin.natAdd (n.choose 2+n) (0 : Fin 1)))).congr
    intro x
    have hd : dot (D 0) x = -x o := by
      simp only [dot,D,neg_mul,sum_neg_distrib]
      exact congrArg Neg.neg (dot_unit o x)
    simp only [B,ite_true,W,Fin.append_right,dot_unit,hd]
    simpa using diff_eq (x o) 0
  have coords (i : Fin n) : Has W (fun x => x i) := by
    by_cases h : i = o
    · exact h.symm ▸ start
    have hoi : o < i := lt_of_le_of_ne (Nat.zero_le i.val) (Ne.symm h)
    apply (((extra i).minus (forward o i hoi)).plus start).congr
    intro x
    simp only [B,ite_eq_right h,dot_diff,diff_eq,sub_add_cancel]
  have pair (i j : Fin n) (h : i < j) : Has W (fun x => max (x i) (x j)) := by
    apply ((forward i j h).plus (coords j)).congr
    intro x
    rcases le_total (x i) (x j) with he|he
    · rw [max_eq_left (by linarith : x i - x j ≤ 0),max_eq_right he,zero_add]
    rw [max_eq_right (by linarith : 0 ≤ x i - x j),max_eq_left he,sub_add_cancel]
  refine ⟨W,coords,fun i j => ?_⟩
  rcases lt_trichotomy i j with h|h|h
  · exact pair i j h
  · subst j; simpa using coords i
  · exact (pair j i h).congr fun _ => max_comm _ _

end PairSpline
end

open Finset
noncomputable section
namespace PairSpline

variable {n p q r : ℕ}
variable {W : Layer n p}

def Builds (W : Layer n p) (S : Finset (Fin n)) (r : ℕ) : Prop :=
  ∀ (i : Fin n) (t : Inc n → ℝ), Has W t →
    Does W (bill S.card r) (fun x => branch x S (r+1) (x i) (t x))

lemma build_edge (hW : Rich W) {S : Finset (Fin n)} (r : ℕ)
    (b : ∀ j ∈ S, Builds W (S.erase j) r)
    {t : Inc n → ℝ} (ht : Has W t) :
    Does W (S.card * bill (S.card-1) r) (fun x => edge x S (r+1) (t x)) := by
  have h (j : Fin n) (hj : j ∈ S) : Does W (bill (S.card-1) r)
      (fun x => branch x (S.erase j) (r+1) (x j) (t x + x j)) := by
    rw [← card_erase_of_mem hj]
    exact b j hj j _ (ht.plus (hW.1 j))
  have l := (Does.uniform S (bill (S.card-1) r)
    (F := fun j x => branch x (S.erase j) (r+1) (x j) (t x+x j)) h).times (-1)
  apply Does.unscale (c := ((r+1 : ℕ) : ℝ) + S.card) _ (by positivity)
  exact l.congr fun x => by rw [neg_one_mul,edge_formula x S (Nat.succ_pos r)]

lemma build_twigs (hW : Rich W) {S : Finset (Fin n)} (r : ℕ)
    (b : ∀ j ∈ S, Builds W (S.erase j) r) (i : Fin n)
    {t : Inc n → ℝ} (ht : Has W t) :
    Does W (3*S.card * bill (S.card-1) r)
      (fun x => ∑ j ∈ S, twig x S (r+1) (x i) (t x) j) := by
  rw [show 3*S.card * bill (S.card-1) r = S.card *
    (bill (S.card-1) r + bill (S.card-1) r + bill (S.card-1) r) by ring]
  apply Does.uniform (F := fun j x => twig x S (r+1) (x i) (t x) j)
  intro j hj
  rw [← card_erase_of_mem hj]
  have l := ht.plus (hW.2 i j)
  exact ((b j hj i _ l).minus (b j hj i _ (ht.plus (hW.1 j)))).minus (b j hj j _ l)

theorem build (hW : Rich W) (S : Finset (Fin n)) (r : ℕ) : Builds W S r := by
  induction S using Finset.strongInductionOn generalizing r with
  | _ S ih =>
    by_cases hs : S.Nonempty
    · have small (k : ℕ) (j : Fin n) (hj : j ∈ S) : Builds W (S.erase j) k :=
        ih (S.erase j) (erase_ssubset hj) k
      have pos := card_pos.mpr hs
      induction r with
      | zero =>
        intro i t ht
        have hsize : bill S.card 0 = 3*S.card * bill (S.card-1) 0 := by
          simpa only [Nat.sub_add_cancel pos] using bill_zero (S.card-1)
        rw [hsize]
        apply Does.unscale (c := ((0+1 : ℕ) : ℝ) + S.card) _ (by positivity)
        apply (build_twigs hW 0 (small 0) i ht).congr
        intro x
        rw [branch_formula x hs (Nat.succ_pos _)]
        norm_num
      | succ k prev =>
        intro i t ht
        have hsize : bill S.card (k+1) = 3*S.card * bill (S.card-1) (k+1) +
            (bill S.card k + S.card * bill (S.card-1) k) := by
          simpa only [Nat.sub_add_cancel pos] using bill_step (S.card-1) k
        rw [hsize]
        apply Does.unscale (c := ((k+1+1 : ℕ) : ℝ) + S.card) _ (by positivity)
        have ht' := ht.plus (hW.1 i)
        have hb := (prev i _ ht').minus (build_edge hW k (small k) ht')
        have hc := (build_twigs hW (k+1) (small _) i ht).plus
          (hb.times (((k+1+1 : ℕ) : ℝ)-1))
        exact hc.congr fun x => (branch_formula x hs (Nat.succ_pos (k+1)) (x i) (t x)).symm
    · rw [not_nonempty_iff_eq_empty.mp hs]
      intro i t ht
      rw [card_empty,bill]
      have hb := (ht.plus ((hW.1 i).times ((r+1 : ℕ) : ℝ))).relu
      apply (hb.times (((r+1 : ℕ) : ℝ)⁻¹)).congr
      intro x
      rw [branch_empty,div_eq_mul_inv,mul_comm]

lemma output_cost (A : Finset (Fin n)) :
    (∑ S ∈ proper A, charge S.card (A.card-S.card)) = total A.card := by
  let c : ℕ → ℕ := fun j => charge j (A.card-j)
  have hq : ∑ S ∈ A.powerset, c S.card = ∑ k ∈ range (A.card+1), A.card.choose k * c k := by
    rw [sum_powerset]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_powersetCard k A c,smul_eq_mul]
  rw [← sum_erase_add _ _ (mem_powerset.mpr (Subset.refl A)), sum_range_succ,
    Nat.choose_self,one_mul] at hq
  exact Nat.add_right_cancel hq

lemma input_sum (hW : Rich W) (A : Finset (Fin n)) :
    Has W (fun x => ∑ i ∈ A, x i) :=
  Has.sum A (F := fun i x => x i) fun i _ => hW.1 i

lemma realize (hW : Rich W) (A : Finset (Fin n)) :
    Does W (total A.card+2) (fun x => netSum A x + corr A x) := by
  have ht : Has W (fun x => -(∑ j ∈ A, x j)) :=
    ((input_sum hW A).times (-1)).congr fun _ => neg_one_mul _
  have he (S : Finset (Fin n)) (hs : S ∈ proper A) :
      Does W (charge S.card (A.card-S.card)) (fun x =>
        (-1 : ℝ)^S.card * edge x S (A.card-S.card) (-(∑ j ∈ A, x j))) := by
    obtain ⟨_,hlt⟩ := mem_proper hs
    have h := build_edge hW (S := S) (A.card-S.card-1)
      (fun _ _ => build hW _ _) ht
    rw [Nat.sub_add_cancel (by omega : 1 ≤ A.card-S.card)] at h
    exact h.times _
  have e := Does.sum (proper A) (fun S => charge S.card (A.card-S.card))
    (F := fun S x => (-1 : ℝ)^S.card * edge x S (A.card-S.card) (-(∑ j ∈ A, x j))) he
  rw [output_cost] at e
  have hc : Has W (corr A) := by
    unfold corr
    apply Has.times
    apply Has.sum (F := fun U x => (-1 : ℝ)^U.card *
      ((∑ j ∈ U,x j) - ∑ j ∈ A,x j) / ((A.card : ℝ) - U.card))
    intro U _
    have hu := ((input_sum hW U).minus (input_sum hW A)).times ((-1 : ℝ)^U.card)
    apply (hu.times ((A.card : ℝ) - U.card)⁻¹).congr
    intro x
    rw [div_eq_mul_inv,mul_comm]
  exact e.plus hc.pass

end PairSpline
end

open Finset
noncomputable section
namespace PairSpline

variable {n p q r : ℕ}

def triple (x : Inc 3) := max (max (x 0) (x 1)) (x 2)

lemma three {W : Layer 3 p} (hW : Rich W) : Does W 3 triple := by
  apply ((((hW.2 0 1).minus (hW.1 2)).relu).plus (hW.1 2).pass).congr
  intro x
  unfold triple
  rcases le_total (max (x 0) (x 1)) (x 2) with h|h
  · rw [max_eq_left (sub_nonpos.mpr h), max_eq_right h,zero_add]
  rw [max_eq_right (sub_nonneg.mpr h), max_eq_left h,sub_add_cancel]

lemma triple_max (x : Inc 3) {i : Fin 3} (hm : ∀ j, x j ≤ x i) :
    triple x = x i := by
  unfold triple
  refine le_antisymm (max_le (max_le (hm 0) (hm 1)) (hm 2)) ?_
  match i with
  | 0 => exact le_trans (le_max_left _ _) (le_max_left _ _)
  | 1 => exact le_trans (le_max_right _ _) (le_max_left _ _)
  | 2 => exact le_max_right _ _

def peak (x : Inc n) := if h : (univ : Finset (Fin n)).Nonempty then univ.sup' h x else 0

lemma peak_eq (x : Inc n) (i : Fin n) (hm : ∀ j, x j ≤ x i) : peak x = x i := by
  have h : (univ : Finset (Fin n)).Nonempty := ⟨i,mem_univ _⟩
  rw [peak,dite_eq_left h]
  exact le_antisymm (sup'_le h x fun j _ => hm j) (le_sup' x (mem_univ i))

lemma get_max {n : ℕ} (hn : 0 < n) (x : Inc n) : ∃ i, ∀ j, x j ≤ x i := by
  obtain ⟨i,_,hm⟩ := exists_max_image univ x ⟨⟨0,hn⟩,mem_univ _⟩
  exact ⟨i,fun j => hm j (mem_univ j)⟩

theorem network (n : ℕ) (hn : 3 ≤ n) :
    ∃ W : Layer n (n.choose 2+n+1), Does W (allowed n - n*(n-1)+2) peak := by
  obtain ⟨W,hW⟩ := rich n (by omega)
  refine ⟨W,?_⟩
  by_cases he : n = 3
  · subst n
    apply ((three hW).pad (by decide : 3 ≤ allowed 3 - 3*(3-1)+2)).congr
    intro x
    obtain ⟨i,hm⟩ := get_max (n := 3) (by decide) x
    rw [peak_eq x i hm,triple_max x hm]
  have h := realize hW univ
  rw [card_univ, Fintype.card_fin] at h
  apply (h.pad (fits (by omega))).congr
  intro x
  obtain ⟨i,hm⟩ := get_max (by omega) x
  rw [peak_eq x i hm]
  exact assemble x (mem_univ i) (fun j _ => hm j)

end PairSpline
end

open PairSpline

theorem Conjectures.ReluMaxWidth.Caterpillar : (by
  classical
  exact
    let F : (N p q : ℕ) → (Fin p → Fin N → ℝ) → (Fin p → ℝ) → (Fin q → Fin p → ℝ) → (Fin q → ℝ) → (Fin q → ℝ) → ℝ → (Fin N → ℝ) → ℝ :=
      fun N p q W a U b v c x => (∑ j : Fin q, v j * max 0 ((∑ k : Fin p, U j k * max 0 ((∑ l : Fin N, W k l * x l) + a k)) + b j)) + c
    let IsMax : (N : ℕ) → ((Fin N → ℝ) → ℝ) → Prop :=
      fun N f => ∀ x : Fin N → ℝ, ∃ i : Fin N, (∀ j, x j ≤ x i) ∧ f x = x i
    let Rep : (N p q : ℕ) → Prop :=
      fun N p q => ∃ W a U b v c, IsMax N (F N p q W a U b v c)
    let C : ℕ → ℕ := fun N => ∑ m ∈ Finset.Icc 2 (N - 1), N.choose m * (m.factorial / 2) * (N - m) * m ^ (N - m - 1)
    ∀ N : ℕ, 3 ≤ N → Rep N (N.choose 2 + N + 1) (3 ^ (N - 2) * C N - N * (N - 1) + 2)) := by
  dsimp only
  intro N hn
  obtain ⟨W,U,v,h⟩ := network N hn
  refine ⟨W,fun _ => 0,U,fun _ => 0,v,0,?_⟩
  intro x
  obtain ⟨i,hm⟩ := get_max (by omega) x
  refine ⟨i,hm,?_⟩
  simp only [add_zero]
  exact (h x).trans (peak_eq x i hm)
