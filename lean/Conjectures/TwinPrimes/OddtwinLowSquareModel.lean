import Mathlib

namespace TPLowSq
open Finset
noncomputable section
def weight (m : Multiset ℕ) : ℝ :=
  ∏ j ∈ m.toFinset, ((j:ℝ)^(m.count j) * ((m.count j).factorial:ℝ))⁻¹

lemma weight_nonneg (m : Multiset ℕ) : 0 ≤ weight m := by
  unfold weight
  positivity

lemma weight_cons (m : Multiset ℕ) (j : ℕ) (hj : 0 < j) :
    weight (j ::ₘ m) * j * ((j ::ₘ m).count j:ℝ) = weight m := by
  let w (a : Multiset ℕ) (i : ℕ) := ((i:ℝ)^(a.count i) * ((a.count i).factorial:ℝ))⁻¹
  let S := insert j m.toFinset
  have he : weight m = ∏ i ∈ S, w m i := by
    apply prod_subset (subset_insert _ _)
    intro i _ hi
    have hn : i ∉ m := fun h => hi (Multiset.mem_toFinset.mpr h)
    simp [w,Multiset.count_eq_zero.mpr hn]
  have h : j ∈ S := mem_insert_self _ _
  rw [he]
  change (∏ i ∈ (j ::ₘ m).toFinset, w (j ::ₘ m) i) * _ * _ = _
  rw [Multiset.toFinset_cons, prod_eq_prod_diff_singleton_mul h, prod_eq_prod_diff_singleton_mul h]
  have hh : (∏ i ∈ S \ {j}, w (j ::ₘ m) i) = ∏ i ∈ S \ {j}, w m i := by
    refine prod_congr rfl fun i hi => ?_
    have hij : i ≠ j := by simpa using (mem_sdiff.mp hi).2
    simp [w, Multiset.count_cons, hij, hij.symm]
  rw [hh]
  simp only [w, Multiset.count_cons_self, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add,Nat.cast_one,pow_succ]
  field_simp

lemma remove_one (n : ℕ) (F : ℕ → Multiset ℕ → ℝ) :
    (∑ p : Nat.Partition n, weight p.parts *
      ∑ j ∈ p.parts.toFinset, (p.parts.count j : ℝ) * (j:ℝ) * F j (p.parts.erase j)) =
    ∑ j ∈ Icc 1 n, ∑ q : Nat.Partition (n-j), weight q.parts * F j q.parts := by
  classical
  have incl (p : Nat.Partition n) : p.parts.toFinset ⊆ Icc 1 n := by
    intro j hj
    have h := Multiset.mem_toFinset.mp hj
    exact mem_Icc.mpr ⟨p.parts_pos h, p.parts_sum ▸ Multiset.le_sum_of_mem h⟩
  simp_rw [mul_sum]
  have hswap (p : Nat.Partition n) (f : ℕ → ℝ) :
      ∑ j ∈ p.parts.toFinset, f j = ∑ j ∈ Icc 1 n, if j ∈ p.parts then f j else 0 := by
    rw [← sum_filter]
    have he : (Icc 1 n).filter (fun j => j ∈ p.parts) = p.parts.toFinset := by
      ext j
      simp only [mem_filter, Multiset.mem_toFinset]
      exact ⟨And.right, fun h => ⟨incl p (Multiset.mem_toFinset.mpr h),h⟩⟩
    rw [he]
  simp_rw [hswap]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  obtain ⟨hj',hjn⟩ := mem_Icc.mp hj
  rw [← sum_filter]
  let add (q : Nat.Partition (n-j)) : Nat.Partition n :=
    ⟨j ::ₘ q.parts, by
        intro i hi
        rcases Multiset.mem_cons.mp hi with rfl|h
        · exact hj'
        · exact q.parts_pos h,
      by rw [Multiset.sum_cons, q.parts_sum]; omega⟩
  symm
  apply sum_bij (fun q _ => add q)
  · intro q _; exact mem_filter.mpr ⟨mem_univ _, Multiset.mem_cons_self _ _⟩
  · intro p _ q _ h
    apply Nat.Partition.ext
    have he := congrArg (fun x : Nat.Partition n => x.parts.erase j) h
    simpa [add] using he
  · intro p hp
    have hm := (mem_filter.mp hp).2
    have hs : (p.parts.erase j).sum = n-j := by
      have hh := congrArg Multiset.sum (Multiset.cons_erase hm)
      rw [Multiset.sum_cons, p.parts_sum] at hh
      omega
    let q : Nat.Partition (n-j) :=
      ⟨p.parts.erase j,fun h => p.parts_pos (Multiset.mem_of_mem_erase h),hs⟩
    exact ⟨q,mem_univ _,Nat.Partition.ext (Multiset.cons_erase hm)⟩
  · intro q _
    dsimp [add]
    rw [Multiset.erase_cons_head]
    linear_combination -F j q.parts * weight_cons q.parts j hj'

def A (m : Multiset ℕ) (f : ℕ → ℝ) : ℝ :=
  (m.powerset.map (fun S => (-1:ℝ)^S.card * f S.sum)).sum

lemma A_cons (m : Multiset ℕ) (j : ℕ) (f : ℕ → ℝ) :
    A (j ::ₘ m) f = A m (fun i => f i - f (i+j)) := by
  unfold A
  rw [Multiset.powerset_cons, Multiset.map_add, Multiset.sum_add, Multiset.map_map]
  simp only [Function.comp_apply, Multiset.card_cons, Multiset.sum_cons, pow_succ,
    mul_neg_one, neg_mul, Multiset.sum_map_neg, mul_sub, Multiset.sum_map_sub, add_comm j]
  rw [sub_eq_add_neg]

lemma as_labels {α : Type} [DecidableEq α] (d : α → ℕ) (V : Finset α) (f : ℕ → ℝ) :
    (∑ S ∈ V.powerset, (-1:ℝ)^S.card * f (∑ x ∈ S, d x)) = A (V.val.map d) f := by
  induction V using Finset.induction_on generalizing f with
  | empty => simp [A]
  | @insert x V hx ih =>
    rw [sum_powerset_insert hx, show (insert x V).val = x ::ₘ V.val from Multiset.ndinsert_of_notMem (show x ∉ V.val from hx), Multiset.map_cons, A_cons, ← ih]
    simp only [mul_sub, sum_sub_distrib]
    rw [sub_eq_add_neg]
    congr 1
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro S hs
    have h : x ∉ S := fun he => hx (mem_powerset.mp hs he)
    rw [card_insert_of_notMem h, sum_insert h, pow_succ, add_comm (d x)]
    ring

def E (n : ℕ) (f : ℕ → ℝ) : ℝ := ∑ p : Nat.Partition n, weight p.parts * (A p.parts f)^2

lemma E_rec (n : ℕ) (f : ℕ → ℝ) :
    (n:ℝ) * E n f = ∑ j ∈ Icc 1 n, E (n-j) (fun i => f i - f (i+j)) := by
  unfold E
  rw [← remove_one n (fun j m => (A m (fun i => f i - f (i+j)))^2), mul_sum]
  apply sum_congr rfl
  intro p _
  have hw : ∑ j ∈ p.parts.toFinset, (p.parts.count j:ℝ) * j = n := by
    have he := sum_multiset_map_count p.parts id
    simp only [Multiset.map_id',id_eq,p.parts_sum,smul_eq_mul] at he
    exact_mod_cast he.symm
  conv => lhs; rw [← hw, sum_mul]
  rw [mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [← A_cons, Multiset.cons_erase (Multiset.mem_toFinset.mp hj)]
  ring

lemma variance (d : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Icc 1 n, ∑ i ∈ range (n-j), (d i - d (i+j))^2 =
      n * (∑ i ∈ range n, (d i)^2) - (∑ i ∈ range n, d i)^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have extra : ∑ j ∈ Icc 1 n, (d (n-j) - d n)^2 =
        (∑ i ∈ range n, (d i)^2) - (∑ i ∈ range n, d i) * (2*d n) + n*(d n)^2 := by
      calc
        _ = ∑ i ∈ range n, ((d i)^2 - d i * (2*d n) + (d n)^2) := by
          apply sum_bij (fun j _ => n-j)
          · intro j hj; simp at hj; simp; omega
          · intro j hj l hl h; simp at hj hl; omega
          · intro i hi; simp at hi; exact ⟨n-i, mem_Icc.mpr (by omega), by omega⟩
          · intro j _; ring
        _ = _ := by rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, sum_const, card_range, nsmul_eq_mul]
    rw [sum_Icc_succ_top (show 1 ≤ n+1 by omega)]
    have eq : ∀ j ∈ Icc 1 n, ∑ i ∈ range (n+1-j), (d i - d (i+j))^2 =
        (∑ i ∈ range (n-j), (d i - d (i+j))^2) + (d (n-j) - d n)^2 := by
      intro j hj
      have h := (mem_Icc.mp hj).2
      rw [show n+1-j=n-j+1 by omega, sum_range_succ,Nat.sub_add_cancel h]
    rw [sum_congr rfl eq, sum_add_distrib, ih, extra, Nat.sub_self, range_zero, sum_empty,
      sum_range_succ (fun i => d i ^ 2),sum_range_succ d,Nat.cast_succ]
    ring

lemma E_zero (f : ℕ → ℝ) : E 0 f = (f 0)^2 := by
  let q : Nat.Partition 0 := ⟨0, by simp, by simp⟩
  have hu : (univ : Finset (Nat.Partition 0)) = {q} := by
    ext p
    simp only [mem_univ, mem_singleton, true_iff]
    apply Nat.Partition.ext
    change p.parts = 0
    by_contra hn
    obtain ⟨i,hi,_⟩ := p.parts.exists_min_image id hn
    exact (p.parts_pos hi).ne (Multiset.sum_eq_zero_iff.mp p.parts_sum i hi).symm
  unfold E
  rw [hu,sum_singleton]
  simp [q,weight,A]

lemma exact_E (n : ℕ) (hn : n ≠ 0) (f : ℕ → ℝ) :
    E n f = ∑ i ∈ range n, (f i - f (i+1))^2 := by
  induction n using Nat.strong_induction_on generalizing f with
  | ind n ih =>
    let d := fun i => f i - f (i+1)
    apply mul_left_cancel₀ (show (n:ℝ) ≠ 0 by exact_mod_cast hn)
    rw [E_rec]
    calc
      _ = ∑ j ∈ Icc 1 n, ((∑ i ∈ range (n-j), (d i - d (i+j))^2) +
          if j = n then (f 0 - f n)^2 else 0) := by
        refine sum_congr rfl ?_
        intro j hj
        obtain ⟨hj',hj''⟩ := mem_Icc.mp hj
        by_cases hh : j = n
        · subst j
          simp [E_zero]
        rw [ite_eq_right hh,add_zero,ih (n-j) (by omega) (by omega)]
        apply sum_congr rfl
        intro i hi
        dsimp [d]
        rw [show i+1+j=i+j+1 by omega]
        ring
      _ = _ := by
        rw [sum_add_distrib, variance, sum_ite_eq', ite_eq_left (mem_Icc.mpr (by omega))]
        unfold d
        rw [sum_range_sub', sub_add_cancel]

def marks (m : Multiset ℕ) :=
  m.toFinset.biUnion fun d => (range (m.count d)).image fun i => (d,i)

def len (m : Multiset ℕ) (x : ↥(marks m)) := x.val.1

lemma stored (m : Multiset ℕ) :
    (univ : Finset ↥(marks m)).val.map (len m) = m := by
  apply Multiset.ext.mpr
  intro j
  rw [Multiset.count_map, ← Finset.filter_val]
  change ((univ : Finset ↥(marks m)).filter (fun x => j = len m x)).card = m.count j
  have hm (x : ℕ × ℕ) : x ∈ marks m ↔ x.2 < m.count x.1 := by
    rcases x with ⟨d,i⟩
    simp [marks, Multiset.count_pos, and_iff_right_iff_imp]
    intro h
    exact Multiset.count_pos.mp (by omega)
  conv => rhs; rw [← card_range (m.count j)]
  refine card_bij (fun x _ => x.val.2) ?_ ?_ ?_
  · intro x hx
    rw [mem_range, (mem_filter.mp hx).2]
    exact (hm x.val).mp x.property
  · intro x hx y hy e
    exact Subtype.ext (Prod.ext ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2) e)
  · intro i hi
    exact ⟨⟨(j,i),(hm (j,i)).mpr (mem_range.mp hi)⟩,mem_filter.mpr ⟨mem_univ _, rfl⟩,rfl⟩

lemma by_len (m : Multiset ℕ) (F : ℕ → ℝ) :
    (∑ x : ↥(marks m), F (len m x)) =
    ∑ j ∈ m.toFinset, (m.count j:ℝ) * F j := by
  have h := congrArg (fun t : Multiset ℕ => (t.map F).sum) (stored m)
  rw [Multiset.map_map, sum_multiset_map_count m F] at h
  simp only [nsmul_eq_mul] at h
  exact h

lemma marked_sum (n : ℕ) (f : ℕ → ℝ) :
    (∑ p : Nat.Partition n, weight p.parts *
      ∑ x : ↥(marks p.parts), (len p.parts x : ℝ) *
        (A (p.parts.erase (len p.parts x)) f)^2) = ∑ j ∈ Icc 1 n, E (n-j) f := by
  unfold E
  rw [← remove_one n (fun _ m => (A m f)^2)]
  apply sum_congr rfl
  intro p _
  rw [by_len p.parts (fun i => (i:ℝ) * (A (p.parts.erase i) f)^2)]
  simp only [mul_assoc]

def bump (t : ℝ) := min 1 (max (8/100-t) 0 / (56/1000))

def probe (n i : ℕ) := bump ((i:ℝ)/n)

set_option maxHeartbeats 1000000 in
lemma diff (n i : ℕ) (hn : 0 < (n:ℝ)) :
    (probe n i - probe n (i+1))^2 ≤ (20/(n:ℝ))^2 := by
  have step : ((i+1 : ℕ) : ℝ) / n = (i:ℝ) / n + 1/(n:ℝ) := by
    rw [Nat.cast_succ, add_div]
  have h : 0 ≤ 1/(n:ℝ) := by positivity
  have hh : (20:ℝ)/n = 20*(1/n) := by ring
  have hw (x y : ℝ) (hy : 0 ≤ y) : 0 ≤ bump x - bump (x+y) ∧
      bump x - bump (x+y) ≤ 20*y := by
    unfold bump
    simp only [min_def, max_def]
    split_ifs <;> constructor <;> linarith
  unfold probe
  rw [step,hh]
  exact pow_le_pow_left₀ (hw _ _ h).1 (hw _ _ h).2 _

lemma E_bound (n m : ℕ) (hn : 0 < (n:ℝ)) (hm : 0 < m) (hle : m ≤ n) :
    E m (probe n) ≤ 400/(n:ℝ) := by
  rw [exact_E m hm.ne']
  calc
    _ ≤ ∑ i ∈ range m, (20/(n:ℝ))^2 := sum_le_sum (fun i _ => diff n i hn)
    _ = (m:ℝ) * (20/(n:ℝ))^2 := by rw [sum_const,card_range,nsmul_eq_mul]
    _ ≤ (n:ℝ) * (20/(n:ℝ))^2 := mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (sq_nonneg _)
    _ = _ := by field_simp; ring

lemma marked_bound (n : ℕ) (hn : 0 < n) :
    (∑ j ∈ Icc 1 n, E (n-j) (probe n)) ≤ 401 := by
  have hp : (0:ℝ) < n := by positivity
  calc
    _ ≤ ∑ j ∈ Icc 1 n, (400/(n:ℝ) + if j = n then 1 else 0) := by
      apply sum_le_sum
      intro j hj
      have h := (mem_Icc.mp hj).2
      by_cases he : j = n
      · subst j
        rw [Nat.sub_self, E_zero]
        have h1 : probe n 0 = 1 := by norm_num [probe, bump]
        rw [h1,one_pow,ite_eq_left rfl]
        exact le_add_of_nonneg_left (by positivity)
      · rw [ite_eq_right he, add_zero]
        exact E_bound _ _ hp (by omega) (by omega)
    _ = _ := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_ite_eq',ite_eq_left (mem_Icc.mpr ⟨hn,le_rfl⟩)]
      rw [Nat.card_Icc, Nat.add_sub_cancel]
      field_simp
      <;> ring
end
end TPLowSq

open TPLowSq Finset in
set_option maxHeartbeats 600000 in
theorem Conjectures.TwinPrimes.OddtwinLowSquareModel : (by
  classical
  exact
    ∀ c : ℝ, 0 < c →
    let labels := fun m : Multiset ℕ => m.toFinset.biUnion fun d => (Finset.range (m.count d)).image fun i => (d,i)
    let wt := fun (n : ℕ) (m : Multiset ℕ) (x : ↥(labels m)) => (x.1.1:ℝ) / n
    let y := fun (κ : ℝ) (n : ℕ) => min ⌊κ * n⌋₊ (n-1)
    let model := fun (κ : ℝ) (n : ℕ) (f : Multiset ℕ → ℝ) =>
      ∑ a ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun a => ∀ j ∈ a.parts, y κ n < j),
        ((n:ℝ) * ∏ j ∈ a.parts.toFinset,
          ((j:ℝ)^(a.parts.count j) * ((a.parts.count j).factorial:ℝ))⁻¹) * f a.parts
    let g := fun t : ℝ => min 1 (max (8/100-t) 0 / (56/1000))
    let alt := fun (n : ℕ) (m : Multiset ℕ) (V : Finset ↥(labels m)) =>
      ∑ S ∈ V.powerset, (-1:ℝ)^S.card * g (∑ x ∈ S, wt n m x)
    let W := fun (n : ℕ) (m : Multiset ℕ) (V : Finset ↥(labels m)) =>
      c * (alt n m V)^2 + ∑ x ∈ V, if wt n m x ≤ 24/1000
        then wt n m x * (alt n m (V.erase x))^2 else 0
    let pos := fun (n : ℕ) (m : Multiset ℕ) => W n m Finset.univ
    ∃ K : ℝ, 0 < K ∧ ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
      ∀ᶠ n in Filter.atTop, model κ n (pos n) ≤ K) := by
  classical
  intro c hc labels wt y model g alt W pos
  refine ⟨400*c+401, by positivity, 1, one_pos, ?_⟩
  intro κ _ _
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have ha (m : Multiset ℕ) (V : Finset ↥(marks m)) :
      alt n m V = A (V.val.map (len m)) (probe n) := by
    rw [← as_labels]
    apply sum_congr rfl
    intro S _
    simp only [wt, ← sum_div, ← Nat.cast_sum, probe]
    rfl
  let H (m : Multiset ℕ) := (n*c) * (weight m * (A m (probe n))^2) +
    weight m * ∑ x : ↥(marks m), (len m x:ℝ) * (A (m.erase (len m x)) (probe n))^2
  have nn (m : Multiset ℕ) : 0 ≤ H m := by
    have h := weight_nonneg m
    unfold H
    exact add_nonneg (by positivity) (mul_nonneg h (sum_nonneg (fun x _ => by positivity)))
  have hw (m : Multiset ℕ) :
      (n:ℝ) * weight m * pos n m ≤ H m := by
    change (n:ℝ) * weight m * (c * (alt n m (univ : Finset ↥(marks m)))^2 +
      ∑ x : ↥(marks m), if wt n m x ≤ 24/1000 then
      wt n m x * (alt n m (univ.erase x))^2 else 0) ≤ _
    rw [mul_add, ha, stored]
    unfold H
    refine add_le_add (le_of_eq (by ring)) ?_
    rw [mul_sum,mul_sum]
    apply sum_le_sum
    intro x _
    have hh := weight_nonneg m
    split
    · have hx := ha m (Finset.univ.erase x)
      rw [show (Finset.univ.erase x).val = (Finset.univ.val.erase x) from rfl, Multiset.map_erase_of_mem (len m) _ (mem_univ x),stored] at hx
      apply le_of_eq
      calc
        _ = (n:ℝ) * weight m * (wt n m x * (A (m.erase (len m x)) (probe n))^2) :=
          congrArg (fun z : ℝ => (n:ℝ) * weight m * (wt n m x * z^2)) hx
        _ = _ := by
          change (n:ℝ) * weight m * ((↑(len m x) / (n:ℝ)) * _) = _
          field_simp
    · rw [mul_zero]
      positivity
  calc
    _ ≤ ∑ p ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun p =>
        ∀ j ∈ p.parts, y κ n < j), H p.parts :=
          sum_le_sum (fun p _ => hw p.parts)
    _ ≤ ∑ p : Nat.Partition n, H p.parts := sum_le_sum_of_subset_of_nonneg
          (filter_subset _ _) (fun p _ _ => nn p.parts)
    _ = n*c * E n (probe n) + ∑ j ∈ Icc 1 n, E (n-j) (probe n) := by
      unfold H
      rw [sum_add_distrib, ← mul_sum, marked_sum]
      rfl
    _ ≤ (n:ℝ) * c * (400/(n:ℝ)) + 401 := by
      have ht := mul_le_mul_of_nonneg_left (E_bound n n hp hn le_rfl) (show 0 ≤ (n:ℝ)*c by positivity)
      linarith only [ht, marked_bound n hn]
    _ = _ := by field_simp <;> ring
