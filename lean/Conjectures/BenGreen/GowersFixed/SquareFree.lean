import Conjectures.BenGreen.GowersFixed.Jet

-- SPDX-License-Identifier: Apache-2.0

/-! A directional derivative on separately affine polynomials, written using evaluations. -/
noncomputable section
namespace BGFixed.Chart
open Finset Function Module
open scoped BigOperators Classical

variable {ι K V W : Type} [DecidableEq ι] [Fintype ι] [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {s t J I : Finset ι} {f : (ι → V) → W} {g : (ι → V) → K}

def Supported (s : Finset ι) (f : (ι → V) → W) : Prop :=
  ∀ x y : ι → V, (∀ i ∈ s, x i = y i) → f x = f y

omit [Fintype ι] [AddCommGroup V] [AddCommGroup W] in
lemma Supported.off (h : Supported s f) (x : ι → V) {i : ι} (hi : i ∉ s) (v : V) :
    f (update x i v) = f x :=
  h _ _ fun j hj => update_of_ne (show j ≠ i from fun e => hi (e ▸ hj)) _ _

def diff (v : ι → V) (f : (ι → V) → W) (x : ι → V) :=
  ∑ i, (f (update x i (v i)) - f (update x i 0))

lemma diff_zero (f : (ι → V) → W) : diff 0 f = 0 := by
  funext x
  simp [diff]

lemma diff_add (v : ι → V) (f h : (ι → V) → W) :
    diff v (f+h) = diff v f + diff v h := by
  funext x
  simp only [diff, Pi.add_apply, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by abel

omit [Module K V] in
lemma diff_smul (v : ι → V) (c : K) (f : (ι → V) → W) :
    diff v (c • f) = c • diff v f := by
  funext x
  simp only [diff, Pi.smul_apply, smul_sum, smul_sub]

lemma Supported.diff (h : Supported s f) (v : ι → V) :
    Supported s (diff v f) := by
  intro x y he
  have H (i : ι) (a : V) : f (update x i a) = f (update y i a) := by
    apply h
    intro j hj
    by_cases hh : j = i
    · simp [hh]
    simp [update_of_ne hh, he j hj]
  exact sum_congr rfl fun i _ => congrArg₂ (· - ·) (H _ _) (H _ _)

omit [Module K V] in
lemma diff_times (hg : Supported s g) (hf : Supported t f) (h : Disjoint s t)
    (v : ι → V) :
    diff v (fun x => g x • f x) =
      (fun x => diff v g x • f x) + (fun x => g x • diff v f x) := by
  funext x
  simp only [diff,Pi.add_apply,sum_smul,smul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ s
  · simp [hf.off x (disjoint_left.mp h hi),sub_smul]
  simp [hg.off x hi,smul_sub]

lemma diff_single (hf : Slots K s f) {i : ι} (hi : i ∈ s) (x : ι → V) :
    diff (Pi.single i (x i)) f = (fun a => f (update a i (x i))) := by
  funext a
  rw [diff,sum_eq_single i]
  · simp [hf.zero_at hi]
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

lemma diff_lin (hf : Slots K s f) (x : ι → V) :
    ∃ L : (ι → V) →ₗ[K] W, ∀ v, L v = diff v f x := by
  let L (i : ι) : (ι → V) →ₗ[K] W :=
    if hi : i ∈ s then (hf.lin hi x).comp (LinearMap.proj i) else 0
  refine ⟨∑ i, L i,fun v => ?_⟩
  rw [LinearMap.sum_apply]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ s
  · simp only [L,dite_eq_left hi,hf.zero_at hi,sub_zero]
    rfl
  simp [L,hi,hf.off hi]

end BGFixed.Chart

end

/-! Coefficient extraction in square-free variables by insertion of blocks. -/
noncomputable section
namespace BGFixed.Chart
open Finset Function Module
open scoped BigOperators Classical

variable {ι K V W : Type} [DecidableEq ι] [Fintype ι] [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {s t J I : Finset ι} {f : (ι → V) → W} {g : (ι → V) → K}

abbrev Data (ι V : Type) := Finset ι → (ι → V)

def read (v : Data ι V) (a : ι → V) :
    List (Finset ι) → Finset ι → ((ι → V) → W) → W
  | [], J, F => if J = ∅ then F a else 0
  | I :: l, J, F => read v a l J F +
      if I.Nonempty ∧ I ⊆ J then read v a l (J \ I) (diff (v I) F) else 0

variable (v : Data ι V) (a : ι → V) (l : List (Finset ι))

@[simp] lemma read_zero (J : Finset ι) : read v a l J (0 : (ι → V) → W) = 0 := by
  induction l generalizing J with
  | nil => simp [read]
  | cons I l ih => simp [read,show diff (v I) (0 : (ι → V) → W) = 0 by funext; simp [diff],ih]

@[simp] lemma read_empty (f : (ι → V) → W) : read v a l ∅ f = f a := by
  induction l with
  | nil => simp [read]
  | cons I l ih => simp [read,ih,Finset.subset_empty,nonempty_iff_ne_empty]

lemma read_add (J : Finset ι) (f g : (ι → V) → W) :
    read v a l J (f+g) = read v a l J f + read v a l J g := by
  induction l generalizing J f g with
  | nil => by_cases h : J = ∅ <;> simp [read,h]
  | cons I l ih =>
    by_cases h : I.Nonempty ∧ I ⊆ J <;> simp [read,h,ih,diff_add]
    abel

omit [Module K V] in
lemma read_smul (J : Finset ι) (c : K) (f : (ι → V) → W) :
    read v a l J (c • f) = c • read v a l J f := by
  induction l generalizing J f with
  | nil => by_cases h : J = ∅ <;> simp [read,h]
  | cons I l ih =>
    by_cases h : I.Nonempty ∧ I ⊆ J <;> simp [read,h,ih,diff_smul,smul_add]

def coeff (K : Type) [Field K] [Module K W] (J : Finset ι) : ((ι → V) → W) →ₗ[K] W where
  toFun := read v a l J
  map_add' := read_add v a l J
  map_smul' := read_smul v a l J

lemma read_congr {w : Data ι V} (h : ∀ I ∈ l, I.Nonempty → I ⊆ J → v I = w I)
    (f : (ι → V) → W) : read v a l J f = read w a l J f := by
  induction l generalizing J f with
  | nil => rfl
  | cons I l ih =>
    have hh := ih (J := J) (fun A hA => h A (List.mem_cons_of_mem _ hA)) f
    rw [read,read,hh]
    by_cases hi : I.Nonempty ∧ I ⊆ J
    · rw [ite_eq_left hi,ite_eq_left hi,h I List.mem_cons_self hi.1 hi.2,
        ih (J := J \ I) (fun A hA hne hs => h A (List.mem_cons_of_mem _ hA) hne
          (hs.trans sdiff_subset))]
    rw [ite_eq_right hi,ite_eq_right hi]

lemma read_const (h : J.Nonempty) (c : W) :
    read v a l J (fun _ => c) = 0 := by
  induction l with
  | nil => simp [read,h.ne_empty]
  | cons I l ih =>
    have he : diff (v I) (fun _ => c) = 0 := by funext; simp [diff]
    simp [read,ih,he]

end BGFixed.Chart

end

/-! The Leibniz rule in square-free degrees. -/
noncomputable section
namespace BGFixed.Chart
open Finset Function Module
open scoped BigOperators Classical

variable {ι K V W : Type} [DecidableEq ι] [Fintype ι] [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {s t J I : Finset ι} {f : (ι → V) → W} {g : (ι → V) → K}

def starProd (A : Finset ι → K) (B : Finset ι → W) (J : Finset ι) :=
  ∑ U ∈ J.powerset, A U • B (J \ U)

def push {U : Type} [Zero U] (I : Finset ι) (A : Finset ι → U) (J : Finset ι) :=
  if I.Nonempty ∧ I ⊆ J then A (J \ I) else 0

omit [Fintype ι] in
lemma push_right (A : Finset ι → K) (B : Finset ι → W) (I J : Finset ι) :
    starProd A (push I B) J = push I (starProd A B) J := by
  rw [starProd,push]
  split
  next hi =>
    rw [starProd,← sum_subset (powerset_mono.mpr (sdiff_subset : J \ I ⊆ J))]
    · refine sum_congr rfl fun U hU => ?_
      have hu := mem_powerset.mp hU
      have h : I ⊆ J \ U := by
        intro i hi'
        exact mem_sdiff.mpr ⟨hi.2 hi',fun h => (mem_sdiff.mp (hu h)).2 hi'⟩
      rw [push,ite_eq_left ⟨hi.1,h⟩,sdiff_sdiff_comm]
    · intro U hU hu
      have hn : ¬I ⊆ J \ U := fun h => hu (mem_powerset.mpr fun i hi' =>
        mem_sdiff.mpr ⟨mem_powerset.mp hU hi',fun he => (mem_sdiff.mp (h he)).2 hi'⟩)
      simp [push,hn]
  next hi =>
    exact sum_eq_zero fun U _ => by
      rw [push,ite_eq_right (fun h => hi ⟨h.1,h.2.trans sdiff_subset⟩),smul_zero]

omit [Fintype ι] in
lemma push_left (A : Finset ι → K) (B : Finset ι → W) (I J : Finset ι) :
    starProd (push I A) B J = push I (starProd A B) J := by
  rw [starProd,push]
  split
  next hi =>
    simp only [push,hi.1,true_and,ite_smul,zero_smul,← sum_filter,starProd]
    symm
    refine sum_bij' (fun U _ => U ∪ I) (fun U _ => U \ I) ?_ ?_ ?_ ?_ ?_
    · intro U hU
      exact mem_filter.mpr ⟨mem_powerset.mpr (union_subset
        ((mem_powerset.mp hU).trans sdiff_subset) hi.2),subset_union_right⟩
    · intro U hU
      exact mem_powerset.mpr (sdiff_subset_sdiff (mem_powerset.mp (mem_filter.mp hU).1) le_rfl)
    · intro U hU
      have h := mem_powerset.mp hU
      ext x
      simp only [mem_sdiff,mem_union]
      exact ⟨fun h' => h'.1.resolve_right h'.2,fun h' => ⟨Or.inl h',(mem_sdiff.mp (h h')).2⟩⟩
    · intro U hU
      exact sdiff_union_of_subset (mem_filter.mp hU).2
    · intro U hU
      have h := mem_powerset.mp hU
      have he : (U ∪ I) \ I = U := by
        ext x
        simp only [mem_sdiff,mem_union]
        exact ⟨fun h' => h'.1.resolve_right h'.2,fun h' => ⟨Or.inl h',(mem_sdiff.mp (h h')).2⟩⟩
      rw [he,union_comm,← sdiff_sdiff_left]
  next hi =>
    exact sum_eq_zero fun U hU => by
      rw [push,ite_eq_right (fun h => hi ⟨h.1,h.2.trans (mem_powerset.mp hU)⟩),zero_smul]

end BGFixed.Chart

end

/-! Multiplying the two extracted series on disjoint sets of coordinates. -/
noncomputable section
namespace BGFixed.Chart
open Finset Function Module
open scoped BigOperators Classical

variable {ι K V W : Type} [DecidableEq ι] [Fintype ι] [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {s t J I : Finset ι} {f : (ι → V) → W} {g : (ι → V) → K}

omit [Fintype ι] in
lemma join_prod (A A' : Finset ι → K) (B B' : Finset ι → W) (I J : Finset ι) :
    starProd (A + push I A') (B + push I B') J =
    starProd A B J + push I (starProd A' B + starProd A B') J := by
  have addL (X Y : Finset ι → K) (Z : Finset ι → W) :
      starProd (X+Y) Z J = starProd X Z J + starProd Y Z J := by
    simp [starProd,add_smul,sum_add_distrib]
  have addR (X : Finset ι → K) (Y Z : Finset ι → W) :
      starProd X (Y+Z) J = starProd X Y J + starProd X Z J := by
    simp [starProd,smul_add,sum_add_distrib]
  rw [addL,addR,addR,push_left,push_right,push_left]
  by_cases hi : I.Nonempty ∧ I ⊆ J
  · have hh : ¬ I ⊆ J \ I := by
      obtain ⟨i,h⟩ := hi.1
      exact fun he => (mem_sdiff.mp (he h)).2 h
    simp only [push,ite_eq_left hi,Pi.add_apply,push_right]
    simp [hh]
    abel
  simp [push,hi]

omit [Module K V] in
lemma read_times (hg : Supported s g) (hf : Supported t f) (h : Disjoint s t)
    (v : Data ι V) (a : ι → V) (l : List (Finset ι)) (J : Finset ι) :
    read v a l J (fun x => g x • f x) =
      starProd (fun I => read v a l I g) (fun I => read v a l I f) J := by
  induction l generalizing J f g with
  | nil =>
    by_cases hJ : J = ∅
    · simp [hJ,starProd]
    rw [read,ite_eq_right hJ,starProd,sum_eq_single ∅]
    · simp [read,hJ]
    · intro I _ hi
      simp [read,hi]
    simp
  | cons I l ih =>
    rw [read, diff_times hg hf h,read_add,ih hg hf,ih (hg.diff _) hf,ih hg (hf.diff _)]
    exact (join_prod (fun J => read v a l J g) (fun J => read v a l J (diff (v I) g))
      (fun J => read v a l J f) (fun J => read v a l J (diff (v I) f)) I J).symm

omit [Module K V] in
lemma read_kill (hg : Supported s g) (hf : Supported t f) (h : Disjoint s t)
    {v : Data ι V} {a : ι → V} {l : List (Finset ι)}
    (hk : ∀ I ⊆ J, read v a l I g = 0) :
    read v a l J (fun x => g x • f x) = 0 := by
  rw [read_times hg hf h]
  exact sum_eq_zero fun I hi => by simp only [hk _ (mem_powerset.mp hi),zero_smul]

end BGFixed.Chart

end

/-! Dependence of a coefficient on the block of that order. -/
noncomputable section
namespace BGFixed.Chart
open Finset Function Module
open scoped BigOperators Classical

variable {ι K V W : Type} [DecidableEq ι] [Fintype ι] [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {s t J I : Finset ι} {f : (ι → V) → W} {g : (ι → V) → K}

variable {v w : Data ι V} {a : ι → V} {l : List (Finset ι)}

lemma change_top (hl : l.Nodup) (hm : J ∈ l) (hne : J.Nonempty)
    (hw : ∀ I ⊂ J, v I = w I) (a : ι → V) (f : (ι → V) → W) :
    read w a l J f - read v a l J f = diff (w J) f a - diff (v J) f a := by
  induction l with
  | nil => simp at hm
  | cons I l ih =>
    rw [read,read]
    obtain ⟨hI,hL⟩ := List.nodup_cons.mp hl
    by_cases hi : I = J
    · subst I
      have eq := read_congr (W := W) v a l (J := J) (w := w)
        (fun I hi _ hij => hw I (Finset.ssubset_iff_subset_ne.mpr ⟨hij,fun e => hI (e ▸ hi)⟩)) f
      rw [eq]
      simp [hne]
    have hJ := (List.mem_cons.mp hm).resolve_left (Ne.symm hi)
    have hh := ih hL hJ
    by_cases hp : I.Nonempty ∧ I ⊆ J
    · have hn : J \ I ⊂ J := by
        obtain ⟨i,h⟩ := hp.1
        exact ⟨sdiff_subset, fun h' => (mem_sdiff.mp (h' (hp.2 h))).2 h⟩
      have eq := read_congr (W := W) v a l (J := J \ I) (w := w)
        (fun A _ _ ha => hw A (Finset.ssubset_of_subset_of_ssubset ha hn))
      rw [ite_eq_left hp,ite_eq_left hp,hw I (Finset.ssubset_iff_subset_ne.mpr ⟨hp.2,hi⟩),
        eq,add_sub_add_right_eq_sub]
      exact hh
    simpa only [ite_eq_right hp,add_zero] using hh

lemma read_sparse (v : Data ι V) (l : List (Finset ι)) (a : ι → V) (f : (ι → V) → W)
    {i : ι} (hi : i ∈ J) (h : ∀ I ∈ l, i ∈ I → v I = 0) :
    read v a l J f = 0 := by
  induction l generalizing J f with
  | nil => simp [read, (show J.Nonempty from ⟨i,hi⟩).ne_empty]
  | cons I l ih =>
    have hh := fun A (hA : A ∈ l) => h A (List.mem_cons_of_mem _ hA)
    rw [read,ih f hi hh,zero_add]
    by_cases hI : i ∈ I
    · simp [h I List.mem_cons_self hI,diff_zero]
    simp [ih _ (mem_sdiff.mpr ⟨hi,hI⟩) hh]

end BGFixed.Chart

end

/-! Without corrections, singleton directions reproduce the original tensor. -/
noncomputable section
namespace BGFixed.Chart
open Finset Function Module
open scoped BigOperators Classical

variable {ι K V W : Type} [DecidableEq ι] [Fintype ι] [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {s t J I : Finset ι} {f : (ι → V) → W} {g : (ι → V) → K}

def bare (x : ι → V) (I : Finset ι) : ι → V :=
  if I.card = 1 then fun i => if i ∈ I then x i else 0 else 0

omit [Fintype ι] in
lemma bare_single (x : ι → V) (i : ι) : bare x {i} = Pi.single i (x i) := by
  funext j
  by_cases hj : j = i
  · simp [bare,hj]
  simp [bare,hj]

omit [Fintype ι] in
lemma bare_slots (K : Type) [Field K] [Module K V] (I : Finset ι) :
    Slots K I (fun x : ι → V => bare x I) := by
  by_cases h : I.card = 1
  · obtain ⟨i,rfl⟩ := card_eq_one.mp h
    simp only [bare_single]
    exact (Slots.index (V := V) K i).post (LinearMap.single K (fun _ => V) i)
  simp only [bare,ite_eq_right h]
  exact Slots.const_zero _

lemma read_bare (x a : ι → V) (hf : Slots K J f)
    {l : List (Finset ι)} (hl : l.Nodup) (hm : ∀ i ∈ J, {i} ∈ l) :
    read (bare x) a l J f = f x := by
  induction l generalizing J f with
  | nil =>
    have h : J = ∅ := eq_empty_of_forall_notMem fun i hi => by simpa using hm i hi
    rw [read,ite_eq_left h]
    exact hf.same a x fun i hi => (notMem_empty i (h ▸ hi)).elim
  | cons I l ih =>
    obtain ⟨hi,htail⟩ := List.nodup_cons.mp hl
    by_cases h : I.card = 1 ∧ I ⊆ J
    · obtain ⟨⟨i,rfl⟩,hs⟩ := And.intro (card_eq_one.mp h.1) h.2
      have him := singleton_subset_iff.mp hs
      have h0 : read (bare x) a l J f = 0 := by
        apply read_sparse _ _ _ _ him
        intro A hA ha
        by_cases h1 : A.card = 1
        · obtain ⟨j,rfl⟩ := card_eq_one.mp h1
          exact (hi ((mem_singleton.mp ha).symm ▸ hA)).elim
        simp [bare,h1]
      rw [read,h0,zero_add,ite_eq_left ⟨singleton_nonempty _,hs⟩,bare_single,
        diff_single hf him,sdiff_singleton_eq_erase]
      have he := ih (hf.cut i (x i)) htail (fun j hj => by
        obtain ⟨hj,hm'⟩ := mem_erase.mp hj
        exact (List.mem_cons.mp (hm _ hm')).resolve_left
          (fun h => hj (singleton_injective h)))
      simpa using he
    have hv : ∀ i ∈ J, {i} ∈ l := fun i hi =>
      (List.mem_cons.mp (hm _ hi)).resolve_left (fun e => h (by
        rw [← e]; exact ⟨card_singleton _,singleton_subset_iff.mpr hi⟩))
    rw [read,ih hf htail hv]
    by_cases hs : I ⊆ J
    · have hn : I.card ≠ 1 := fun hc => h ⟨hc,hs⟩
      simp [show bare x I = 0 by simp [bare,hn],diff_zero]
    simp [hs]

def blocks (ι : Type) [Fintype ι] [DecidableEq ι] : List (Finset ι) :=
  (univ : Finset (Finset ι)).toList

lemma blocks_nodup (ι : Type) [Fintype ι] [DecidableEq ι] :
    (blocks ι).Nodup := nodup_toList _

@[simp] lemma in_blocks (I : Finset ι) : I ∈ blocks ι := by simp [blocks]

end BGFixed.Chart

end

/-! Separately affine functions of bounded total degree. -/
noncomputable section
namespace BGFixed.Chart
open Finset Function Module
open scoped BigOperators Classical

variable {ι K V W : Type} [DecidableEq ι] [Fintype ι] [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {s t J I : Finset ι} {f : (ι → V) → W} {g : (ι → V) → K}

inductive Graded (K : Type) [Field K] [Module K V] [Module K W] (k : ℕ) :
    ((ι → V) → W) → Prop
  | pure {s : Finset ι} {f : (ι → V) → W} : s.card ≤ k → Slots K s f → Graded K k f
  | add {f g : (ι → V) → W} : Graded K k f → Graded K k g → Graded K k (f+g)

variable {k : ℕ}

omit [Fintype ι] in
lemma Graded.zero : Graded K k (0 : (ι → V) → W) :=
  .pure (show (∅ : Finset ι).card ≤ k by simp) (Slots.const_zero _)

omit [Fintype ι] in
lemma Graded.const (c : W) : Graded K k (fun _ : ι → V => c) :=
  .pure (show (∅ : Finset ι).card ≤ k by simp) (by constructor <;> simp)

omit [Fintype ι] in
lemma Graded.scale (h : Graded K k f) (c : K) : Graded K k (c • f) := by
  induction h with
  | pure hc hf => exact .pure hc (hf.post (c • LinearMap.id))
  | add _ _ h h' => rw [smul_add]; exact h.add h'

omit [Fintype ι] in
lemma Graded.sum {α : Type} {a : Finset α} {F : α → (ι → V) → W}
    (h : ∀ i ∈ a, Graded K k (F i)) : Graded K k (∑ i ∈ a, F i) := by
  induction a using Finset.induction_on with
  | empty => rw [sum_empty]; exact .zero
  | @insert i a hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

omit [Fintype ι] in
lemma Graded.mono {m : ℕ} (h : Graded K k f) (hle : k ≤ m) : Graded K m f := by
  induction h with
  | pure hs hf => exact .pure (hs.trans hle) hf
  | add _ _ h h' => exact h.add h'

lemma Graded.dif (h : Graded K k f) (v : ι → V) : Graded K k (diff v f) := by
  induction h with
  | @pure s f hc hf =>
    have he : diff v f = ∑ i ∈ s, (fun x => f (update x i (v i))) := by
      funext x
      rw [diff,Finset.sum_apply x s (fun i x => f (update x i (v i))),← sum_subset (subset_univ s)]
      · exact sum_congr rfl fun i hi => sub_eq_self.mpr (hf.zero_at hi _)
      · intro i _ hi
        rw [hf.off hi,hf.off hi,sub_self]
    rw [he]
    exact .sum fun i _ => .pure ((card_le_card (erase_subset _ _)).trans hc) (hf.cut _ _)
  | add _ _ h h' => rw [diff_add]; exact h.add h'

lemma Graded.linear (h : Graded K k f) (a : ι → V) :
    ∃ L : (ι → V) →ₗ[K] W, ∀ v, L v = diff v f a := by
  induction h with
  | pure _ hf => exact diff_lin hf a
  | add _ _ h h' =>
    obtain ⟨L,hL⟩ := h
    obtain ⟨P,hP⟩ := h'
    exact ⟨L+P,fun v => by rw [LinearMap.add_apply,hL,hP,diff_add,Pi.add_apply]⟩

def Graded.lin (h : Graded K k f) (a : ι → V) : (ι → V) →ₗ[K] W := (h.linear a).choose

@[simp] lemma Graded.lin_apply (h : Graded K k f) (a v : ι → V) :
    h.lin a v = diff v f a := (h.linear a).choose_spec v

lemma Graded.plus (h : Graded K k f) (v w : ι → V) :
    diff (v+w) f = diff v f + diff w f := by
  funext a
  simp only [← h.lin_apply, map_add, Pi.add_apply]

end BGFixed.Chart

end

/-! Each coefficient is multilinear in exactly its specified raw positions. -/
noncomputable section
namespace BGFixed.Chart
open Finset Function Module
open scoped BigOperators Classical

variable {ι K V W : Type} [DecidableEq ι] [Fintype ι] [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {s t J I : Finset ι} {f : (ι → V) → W} {g : (ι → V) → K}

def Motion (K : Type) [Field K] [Module K V] (v : (ι → V) → Data ι V) : Prop :=
  ∀ I, Slots K I (fun x => v x I)

variable {k : ℕ} {v : (ι → V) → Data ι V}

lemma read_slots (hf : Graded K k f) (hv : Motion K v) (a : ι → V)
    (l : List (Finset ι)) (J : Finset ι) :
    Slots K J (fun x => read (v x) a l J f) := by
  induction l generalizing J f with
  | nil =>
    by_cases h : J = ∅
    · subst J
      constructor <;> simp [read]
    simp only [read,ite_eq_right h]
    exact Slots.const_zero _
  | cons I l ih =>
    simp only [read]
    refine (ih hf J).plus ?_
    by_cases hi : I.Nonempty ∧ I ⊆ J
    · simp only [ite_eq_left hi]
      let F (x y : ι → V) := read (v y) a l (J \ I) (diff (v x I) f)
      have hF : Slots K I F := by
        refine Slots.pi fun y => ?_
        have hh : Slots K I (fun x => diff (v x I) f) := by
          refine Slots.pi fun z => ?_
          simp only [← hf.lin_apply]
          exact (hv I).post (hf.lin z)
        exact hh.post (coeff (v y) a l K (J \ I))
      have h := hF.diagonal (fun x => ih (hf.dif (v x I)) (J \ I)) sdiff_disjoint.symm
      rw [union_sdiff_of_subset hi.2] at h
      exact h
    simp only [ite_eq_right hi]
    exact Slots.const_zero _

lemma top_slots (hf : Slots K univ f) (hv : Motion K v) (a : ι → V) :
    Slots K univ (fun x => read (v x) a (blocks ι) univ f) :=
  read_slots (.pure le_rfl hf) hv _ _ _

end BGFixed.Chart

end

/-! Coefficient extraction commutes with evaluation and subtraction. -/
noncomputable section
namespace BGFixed.Chart
open Finset Function Module
open scoped BigOperators Classical

variable {ι K V W : Type} [DecidableEq ι] [Fintype ι] [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {s t J I : Finset ι} {f : (ι → V) → W} {g : (ι → V) → K}

lemma read_apply {α : Type} (v : Data ι V) (a : ι → V) (l : List (Finset ι))
    (J : Finset ι) (F : (ι → V) → α → W) (x : α) :
    read v a l J F x = read v a l J (fun u => F u x) := by
  induction l generalizing F J with
  | nil => by_cases hj : J = ∅ <;> simp [read,hj]
  | cons I l ih =>
    by_cases h : I.Nonempty ∧ I ⊆ J
    · have he : (fun u => diff (v I) F u x) = diff (v I) (fun u => F u x) := by
        funext u
        simp only [diff,Finset.sum_apply,Pi.sub_apply]
      simp only [read,ite_eq_left h,Pi.add_apply,ih,he]
    simp [read,h,ih]

lemma read_sub (v : Data ι V) (a : ι → V) (l : List (Finset ι))
    (J : Finset ι) (f h : (ι → V) → W) :
    read v a l J (f-h) = read v a l J f - read v a l J h := by
  rw [eq_sub_iff_add_eq,← read_add,sub_add_cancel]

end BGFixed.Chart

end
