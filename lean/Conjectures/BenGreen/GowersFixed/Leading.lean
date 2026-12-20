import Conjectures.BenGreen.GowersFixed.ChenYe
import Conjectures.BenGreen.GowersFixed.Sampling
import Conjectures.BenGreen.GowersFixed.SquareFree

-- SPDX-License-Identifier: Apache-2.0

/-! Selecting one top multidegree by setting individual coordinates to zero. -/
noncomputable section
namespace BGFixed.Chart
open Finset Function Module
open scoped BigOperators Classical

variable {ι K V W : Type} [DecidableEq ι] [Fintype ι] [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {s t J I : Finset ι} {f : (ι → V) → W} {g : (ι → V) → K}

variable {k : ℕ}

def pick (i : ι) (f : (ι → V) → W) (x : ι → V) := f x - f (update x i 0)

def parts : List ι → ((ι → V) → W) → ((ι → V) → W)
  | [] => id
  | i :: l => fun f => pick i (parts l f)

def top (I : Finset ι) := parts (V := V) (W := W) I.toList

omit [Fintype ι] in
lemma pick_add (i : ι) (f g : (ι → V) → W) : pick i (f+g) = pick i f + pick i g := by
  funext
  simp only [pick,Pi.add_apply]
  abel

omit [Fintype ι] in
lemma pick_slot (hf : Slots K s f) (i : ι) :
    pick i f = if i ∈ s then f else 0 := by
  funext x
  by_cases hi : i ∈ s
  · simp [pick,hf.zero_at hi,hi]
  simp [pick,hf.off hi,hi]

omit [Fintype ι] in
lemma pick_graded (hf : Graded K k f) (i : ι) : Graded K k (pick i f) := by
  induction hf with
  | pure hc hf =>
    rw [pick_slot hf]
    split
    · exact .pure hc hf
    exact .zero
  | add _ _ ih ih' => rw [pick_add]; exact ih.add ih'

omit [Fintype ι] in
lemma parts_slot (hf : Slots K s f) (l : List ι) :
    parts l f = if l.toFinset ⊆ s then f else 0 := by
  induction l with
  | nil => simp [parts]
  | cons i l ih =>
    simp only [parts,ih]
    by_cases h : l.toFinset ⊆ s
    · simp [insert_subset_iff,h,pick_slot hf]
    simp [insert_subset_iff,h,show pick i (0 : (ι → V) → W) = 0 by funext; simp [pick]]

omit [Fintype ι] in
lemma top_slot (hf : Slots K s f) (I : Finset ι) :
    top I f = if I ⊆ s then f else 0 := by
  simp [top,parts_slot hf]

omit [Fintype ι] in
lemma top_add (I : Finset ι) (f g : (ι → V) → W) : top I (f+g) = top I f + top I g := by
  unfold top
  induction I.toList with
  | nil => rfl
  | cons i l ih => simp only [parts,ih,pick_add]

omit [Fintype ι] [Module K V] in
lemma top_smul (I : Finset ι) (c : K) (f : (ι → V) → W) : top I (c • f) = c • top I f := by
  unfold top
  induction I.toList with
  | nil => rfl
  | cons i l ih =>
    simp only [parts,ih]
    funext
    simp [pick,smul_sub]

omit [Fintype ι] in
lemma Graded.top_slot (hf : Graded K k f) (hI : I.card = k) :
    Slots K I (top I f) := by
  induction hf with
  | @pure s f hc hf =>
    rw [Chart.top_slot hf]
    split
    next hi =>
      rw [eq_of_subset_of_card_le hi (hI.symm ▸ hc)]
      exact hf
    exact Slots.const_zero _
  | add _ _ h h' => rw [top_add]; exact h.plus h'

end BGFixed.Chart

end

/-! The remainder after removing the highest-degree components. -/
noncomputable section
namespace BGFixed.Chart
open Finset Function Module
open scoped BigOperators Classical

variable {ι K V W : Type} [DecidableEq ι] [Fintype ι] [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {s t J I : Finset ι} {f : (ι → V) → W} {g : (ι → V) → K}

variable {k : ℕ}

def layer (ι : Type) [Fintype ι] (k : ℕ) := (univ : Finset ι).powersetCard k

omit [DecidableEq ι] in
@[simp] lemma mem_layer : I ∈ layer ι k ↔ I.card = k := by
  simp [layer]

lemma Graded.lower (h : Graded K (k+1) f) :
    Graded K k (f - ∑ I ∈ layer ι (k+1), top I f) := by
  induction h with
  | @pure s f hc hf =>
    rcases Nat.eq_or_lt_of_le hc with he|he
    · rw [sum_eq_single s,Chart.top_slot hf,ite_eq_left (Subset.refl _),sub_self]
      · exact .zero
      · intro I hI hi
        rw [Chart.top_slot hf,ite_eq_right]
        exact fun h => hi (eq_of_subset_of_card_le h ((mem_layer.mp hI).symm ▸ hc))
      exact fun h => (h (mem_layer.mpr he)).elim
    rw [sum_eq_zero,sub_zero]
    · exact .pure (Nat.le_of_lt_succ he) hf
    intro I hI
    rw [Chart.top_slot hf,ite_eq_right]
    exact fun h => he.not_ge ((mem_layer.mp hI).symm ▸ card_le_card h)
  | @add f g _ _ h h' =>
    simp only [top_add,sum_add_distrib,add_sub_add_comm]
    exact h.add h'

omit [Fintype ι] in
lemma Graded.constant (hf : Graded K 0 f) (x y : ι → V) : f x = f y := by
  induction hf with
  | @pure s f hc hf =>
    have he : s = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hc)
    exact hf.same _ _ fun i hi => (notMem_empty i (he ▸ hi)).elim
  | add _ _ h h' => simp [h,h']

lemma Graded.one (hf : Graded K 1 f) (a x : ι → V) :
    f x = f 0 + diff x f a := by
  induction hf with
  | @pure s f hc hf =>
    rcases Nat.eq_or_lt_of_le hc with he|he
    · obtain ⟨i,rfl⟩ := card_eq_one.mp he
      have hi := mem_singleton_self i
      have h0 : f 0 = 0 := by simpa using hf.zero_at hi 0
      rw [diff,h0,zero_add,sum_eq_single i]
      · rw [hf.zero_at hi,sub_zero]
        exact hf.same _ _ fun j hj => by simp [mem_singleton.mp hj]
      · intro j _ hj
        have hj' := mt mem_singleton.mp hj
        rw [hf.off hj',hf.off hj',sub_self]
      simp
    have h := (Graded.pure (Nat.le_of_lt_succ he) hf).constant
    have hh : diff x f a = 0 :=
      sum_eq_zero fun i _ => sub_eq_zero.mpr (h _ _)
    rw [hh,add_zero,h x 0]
  | add _ _ h h' =>
    simp only [diff_add,Pi.add_apply,h,h']
    abel

end BGFixed.Chart

end

/-! Losing a square of density when differencing once in a slot. -/
noncomputable section
namespace BGFixed.Chart
open Finset Function Module
open scoped BigOperators Classical

variable {ι K V W : Type} [DecidableEq ι] [Fintype ι] [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {s t J I : Finset ι} {f : (ι → V) → W} {g : (ι → V) → K}

variable {k : ℕ} {i : ι}

omit [Fintype ι] in
lemma Graded.shift (hf : Graded K k f) (x : ι → V) (i : ι) (a b : V) :
    pick i f (update x i (b-a)) = f (update x i b) - f (update x i a) := by
  induction hf with
  | @pure s f hc hf =>
    by_cases hi : i ∈ s
    · rw [pick_slot hf,ite_eq_left hi]
      exact map_sub (hf.lin hi x) b a
    rw [pick_slot hf,ite_eq_right hi,hf.off hi,hf.off hi,sub_self,Pi.zero_apply]
  | add _ _ h h' =>
    simp only [pick_add,Pi.add_apply,h,h']
    abel

variable [Fintype V]

lemma pick_bias (hf : Graded K k f) (i : ι) :
    prob (fun x => f x = 0)^2 ≤ prob (fun x => pick i f x = 0) := by
  have he (g : (ι → V) → W) : prob (fun x => g x = 0) =
      𝔼 x, prob (fun b => g (update x i b) = 0) :=
    (avg_update (fun x => bit (g x = 0)) i).symm
  rw [he,he]
  refine (avg_sq_le _).trans (avg_le fun x => ?_)
  rw [sq,prob,expect_mul]
  refine (avg_le (g := fun _ => prob (fun b => pick i f (update x i b) = 0))
    (fun a => ?_)).trans_eq (Fintype.expect_const _)
  by_cases ha : f (update x i a) = 0
  · rw [bit_true ha,one_mul,← prob_equiv (Equiv.subRight a)]
    exact prob_mono fun b hb => by
      rw [Equiv.subRight_apply,hf.shift,hb,ha,sub_zero]
  rw [bit_false ha,zero_mul]
  exact prob_nn _

lemma parts_bias (hf : Graded K k f) (l : List ι) :
    Graded K k (parts l f) ∧
    prob (fun x => f x = 0)^(2^l.length) ≤ prob (fun x => parts l f x = 0) := by
  induction l with
  | nil => simp [parts,hf]
  | cons i l ih =>
    refine ⟨pick_graded ih.1 _,?_⟩
    rw [List.length_cons,pow_succ,pow_mul]
    exact (pow_le_pow_left₀ (pow_nonneg (prob_nn _) _) ih.2 2).trans (pick_bias ih.1 _)

lemma top_bias (hf : Graded K k f) (I : Finset ι) :
    prob (fun x => f x = 0)^(2^I.card) ≤ prob (fun x => top I f x = 0) := by
  simpa [top] using (parts_bias hf I.toList).2

end BGFixed.Chart

end

/-! Bias bounds on a component of a critical test polynomial. -/
noncomputable section
namespace BGFixed.Chart
open Finset Function Module
open scoped BigOperators Classical

variable {ι K V W : Type} [DecidableEq ι] [Fintype ι] [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {s t J I : Finset ι} {f : (ι → V) → W} {g : (ι → V) → K}

variable {k r : ℕ} {i : ι}

def row (i : ι) (g : (ι → V) → K) (x : ι → V) (v : V) :=
  g (update x i v) - g (update x i 0)

omit [Fintype ι] [Module K V] in
lemma row_add (i : ι) (g h : (ι → V) → K) : row i (g+h) = row i g + row i h := by
  funext x v
  simp only [row,Pi.add_apply]
  abel

omit [Fintype ι] in
lemma row_slots (hg : Slots K s g) (hi : i ∈ s) : Slots K (s.erase i) (row i g) := by
  apply Slots.pi
  intro a
  simp only [row,hg.zero_at hi,sub_zero]
  exact hg.cut _ _

omit [Fintype ι] in
lemma row_off (hg : Slots K s g) (hi : i ∉ s) : row i g = 0 := by
  funext
  simp [row,hg.off hi]

omit [Fintype ι] in
lemma row_graded (hg : Graded K k g) (i : ι) : Graded K k (row i g) := by
  induction hg with
  | @pure s g hc hg =>
    by_cases hi : i ∈ s
    · exact .pure ((card_le_card (erase_subset _ _)).trans hc) (row_slots hg hi)
    rw [row_off hg hi]
    exact .zero
  | add _ _ h h' => rw [row_add]; exact h.add h'

omit [Fintype ι] in
lemma row_top (hg : Graded K k g) (hi : i ∈ I) :
    row i (top I g) = top (I.erase i) (row i g) := by
  induction hg with
  | @pure s g hc hg =>
    rw [top_slot hg]
    by_cases h : i ∈ s
    · rw [top_slot (row_slots hg h)]
      have hh : I.erase i ⊆ s.erase i ↔ I ⊆ s := by
        refine ⟨fun he j hj => ?_,fun hs => erase_subset_erase _ hs⟩
        by_cases heq : j = i
        · rwa [heq]
        exact (mem_erase.mp (he (mem_erase.mpr ⟨heq,hj⟩))).2
      by_cases ht : I ⊆ s
      · rw [ite_eq_left ht,ite_eq_left (hh.mpr ht)]
      rw [ite_eq_right ht,ite_eq_right (mt hh.mp ht)]
      funext
      simp [row]
    rw [ite_eq_right (show ¬ I ⊆ s from fun hs => h (hs hi)),row_off hg h,
      top_slot (show Slots K (s.erase i) (0 : (ι → V) → V → K) from Slots.const_zero _)]
    simp [show row i (0 : (ι → V) → K) = 0 by funext; simp [row]]
  | add _ _ h h' => rw [top_add,row_add,row_add,top_add,h,h']

omit [Module K V] in
lemma row_zero {a : ι → V} (hg : Critical a g) (i : ι) : row i g a = 0 := by
  funext v
  have h := hg (Pi.single i v)
  rw [diff,sum_eq_single i] at h
  · simpa [row] using h
  · intro j _ hj
    simp [hj]
  simp

variable [Fintype V] [Fintype K]

lemma crit_bias (hg : Graded K k g) (hi : i ∈ I)
    (hp : scaleF K r ≤ prob (fun a => Critical a g)) :
    scaleF K (r*2^(I.erase i).card) ≤ prob (fun x => row i (top I g) x = 0) := by
  rw [scale_mul,row_top hg hi]
  exact (pow_le_pow_left₀ (scale_pos _ _).le
    (hp.trans (prob_mono fun _ h => row_zero h i)) _).trans (top_bias (row_graded hg i) _)

end BGFixed.Chart

end

/-! The square-free part of an ideal, and the common physical factors condition. -/
noncomputable section
namespace BGFixed.Chart
open Finset Function Module
open scoped BigOperators Classical

variable {ι K V W : Type} [DecidableEq ι] [Fintype ι] [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {s t J I : Finset ι} {f : (ι → V) → W} {g : (ι → V) → K}

variable {E F : SystemEq ι K V} {k : ℕ}

def Proper (s : Finset ι) (E : SystemEq ι K V) :=
  Valid s E ∧ ∀ e ∈ E, e.1 ≠ s

inductive Belongs (E : SystemEq ι K V) (s : Finset ι) : ((ι → V) → K) → Prop
  | zero : Belongs E s 0
  | prod {I : Finset ι} {f u : (ι → V) → K} :
      (I,f) ∈ E → I ⊆ s → Slots K (s \ I) u → Belongs E s (f*u)
  | add {g h : (ι → V) → K} : Belongs E s g → Belongs E s h → Belongs E s (g+h)

omit [Fintype ι] in
lemma Belongs.extend (h : Belongs E s g) (he : E ⊆ F) : Belongs F s g := by
  induction h with
  | zero => exact .zero
  | prod hx hi hu => exact .prod (he hx) hi hu
  | add _ _ h h' => exact h.add h'

omit [Fintype ι] in
lemma Belongs.scale (h : Belongs E s g) (c : K) : Belongs E s (c • g) := by
  induction h with
  | zero => rw [smul_zero]; exact .zero
  | @prod I f u hx hi hu =>
    rw [← mul_smul_comm]
    exact .prod hx hi (hu.post (c • LinearMap.id))
  | add _ _ h h' => rw [smul_add]; exact h.add h'

omit [Fintype ι] in
lemma Belongs.slots (h : Belongs E s g) (he : Valid t E) : Slots K s g := by
  induction h with
  | zero => exact Slots.const_zero _
  | prod hx hi hu =>
    have h := Slots.times (he _ hx).2.2 hu sdiff_disjoint.symm
    rw [union_sdiff_of_subset hi] at h
    exact h
  | add _ _ h h' => exact h.plus h'

def ideal (E : SystemEq ι K V) (s : Finset ι) : Tests ι K V :=
  { carrier := {g | Belongs E s g},
    zero_mem' := .zero, add_mem' := fun h h' => Belongs.add h h',
    smul_mem' := fun c _ h => Belongs.scale h c }

omit [Fintype ι] in
lemma Belongs.sum {α : Type} {F : α → ((ι → V) → K)} {L : Finset α} (h : ∀ i ∈ L, Belongs E s (F i)) :
    Belongs E s (∑ i ∈ L, F i) :=
  (ideal E s).sum_mem (fun i hi => h i hi)

def Capture (s : Finset ι) (K V : Type) [Field K] [Fintype K] [AddCommGroup V]
    [Module K V] [Fintype V] (C : ℕ) : Prop :=
  ∀ (i : ι), i ∈ s → ∀ (B : Tests ι K V), (∀ g ∈ B, Slots K s g) →
  ∀ {α : Type} [Fintype α] (P : α → Prop) (H : α → Tests ι K V) (r : ℕ), 0 < r →
  (∀ x, P x → H x ≤ B) →
  (∀ x, P x → ∀ g ∈ H x, scaleF K r ≤ prob (fun y => row i g y = 0)) →
  ∃ E : SystemEq ι K V, Proper s E ∧ E.card ≤ C*(r+finrank K B+1) ∧
    prob P * scaleF K (C*(r+finrank K B+1)) ≤ prob (fun x => P x ∧ H x ≤ ideal E s)

def Captures (ι K V : Type) [DecidableEq ι] [Fintype ι] [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [Fintype V] (d C : ℕ) : Prop :=
  ∀ s : Finset ι, 2 ≤ s.card → s.card ≤ d → Capture s K V C

end BGFixed.Chart

end

/-! Excluding the rare critical combinations of a test space. -/
noncomputable section
namespace BGFixed.Chart
open Finset Function Module
open scoped BigOperators Classical

variable {ι K V W : Type} [DecidableEq ι] [Fintype ι] [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {s t J I : Finset ι} {f : (ι → V) → W} {g : (ι → V) → K}

variable {A B D : Tests ι K V} {m n k : ℕ} {a : ι → V} {U : Submodule K (ι → V)}
  {v : (ι → V) → Data ι V}
  {b C r : ℕ} {P : (ι → V) → Prop} {E : SystemEq ι K V}

def kernel (A : Tests ι K V) (a : ι → V) : Tests ι K V :=
  { carrier := {g | g ∈ A ∧ Critical a g},
    zero_mem' := ⟨A.zero_mem,fun _ => by simp [diff]⟩, add_mem' := fun h h' => ⟨A.add_mem h.1 h'.1,
      fun w => by rw [diff_add,Pi.add_apply,h.2 w,h'.2 w,add_zero]⟩,
    smul_mem' := fun c _ h => ⟨A.smul_mem c h.1,fun w => by
      rw [diff_smul,Pi.smul_apply,h.2 w,smul_zero]⟩ }

def leadingMap (I : Finset ι) : ((ι → V) → K) →ₗ[K] ((ι → V) → K) where
  toFun := top I
  map_add' := top_add I
  map_smul' := top_smul I

variable [Fintype K] [Fintype V]

def Typical (A : Tests ι K V) (r : ℕ) (a : ι → V) :=
  ∀ g ∈ kernel A a, scaleF K r ≤ prob (fun x => Critical x g)

omit [Module K V] in
lemma typical_prob (hd : finrank K A ≤ b) (hp : scaleF K b ≤ prob P) :
    scaleF K (b+1) ≤ prob (fun a => P a ∧ Typical A (b+b+1) a) := by
  let Q (g : A) (a : ι → V) := Critical a g.val ∧
    prob (fun x => Critical x g.val) < scaleF K (b+b+1)
  have h (g : A) : prob (Q g) ≤ scaleF K (b+b+1) := by
    by_cases hg : prob (fun x => Critical x g.val) < scaleF K (b+b+1)
    · exact (prob_mono (fun _ h => h.1)).trans hg.le
    simp only [Q,hg,and_false]
    simpa [prob] using (scale_pos K (b+b+1)).le
  have h' : prob (fun a => ¬Typical A (b+b+1) a) ≤ scaleF K (b+1) := by
    refine (prob_sum_bound univ Q (fun a ha => ?_)).trans
      ((sum_le_sum fun g _ => h g).trans ?_)
    · unfold Typical at ha
      push Not at ha
      obtain ⟨g,hg,hg'⟩ := ha
      exact ⟨⟨g,hg.1⟩,mem_univ _,hg.2,hg'⟩
    rw [sum_const,nsmul_eq_mul,card_univ,Module.card_eq_pow_finrank (K := K),
      Nat.cast_pow,add_assoc,scale_add K b (b+1),← mul_assoc]
    refine mul_le_of_le_one_left (scale_pos _ _).le ?_
    have he : sizeF K ^ finrank K A ≤ sizeF K ^ b := pow_le_pow_right₀ (sizeF_gt_one K).le hd
    rw [scaleF,← div_eq_mul_inv]
    exact (div_le_one (pow_pos (zero_lt_one.trans (sizeF_gt_one K)) b)).mpr he
  rw [prob_not] at h'
  have hh : scaleF K (b+1) ≤ scaleF K b*(1/2) := by
    rw [scale_add]
    exact mul_le_mul_of_nonneg_left (scale_le_half (by decide)) (scale_pos _ _).le
  exact le_trans (by linarith only [hh,hp,h']) (prob_inter _ _)

end BGFixed.Chart

end

/-! Common factors for all the top components in a fixed critical kernel. -/
noncomputable section
namespace BGFixed.Chart
open Finset Function Module
open scoped BigOperators Classical

variable {ι K V W : Type} [DecidableEq ι] [Fintype ι] [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {s t J I : Finset ι} {f : (ι → V) → W} {g : (ι → V) → K}

variable {A B D : Tests ι K V} {m n k : ℕ} {a : ι → V} {U : Submodule K (ι → V)}
  {v : (ι → V) → Data ι V}
  {b C r : ℕ} {P : (ι → V) → Prop} {E : SystemEq ι K V}

variable [Fintype K] [Fintype V] {d : ℕ}

def stepPrice (C d : ℕ) := C*(3*2^d+2)

def Tagged (A : Tests ι K V) (E : SystemEq ι K V) (s : Finset ι) (a : ι → V) :=
  ∀ g ∈ kernel A a, Belongs E s (top s g)

lemma capture_one (hC : Captures ι K V d C) (hA : Degree A k) (hb : 0 < b)
    (hd : finrank K A ≤ b) (hk : 2 ≤ k) (hk' : k ≤ d)
    (hI : I.card = k) (P : (ι → V) → Prop) (hp : ∀ a, P a → Typical A (b+b+1) a) :
    ∃ E : SystemEq ι K V, Proper I E ∧ E.card ≤ stepPrice C d * b ∧
      prob P * scaleF K (stepPrice C d * b) ≤ prob (fun a => P a ∧ Tagged A E I a) := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < I.card by omega)
  let L := leadingMap (V := V) (K := K) I
  let B := A.map L
  let H (a : ι → V) := (kernel A a).map L
  have hB : ∀ g ∈ B, Slots K I g := by
    rintro _ ⟨g,hg,rfl⟩
    exact (hA _ hg).top_slot hI
  have hm (a : ι → V) (_ : P a) : H a ≤ B :=
    Submodule.map_mono (show kernel A a ≤ A from fun _ h => h.1)
  let r := (b+b+1)*2^d
  have hr (a : ι → V) (ha : P a) : ∀ g ∈ H a,
      scaleF K r ≤ prob (fun y => row i g y = 0) := by
    rintro _ ⟨g,hg,rfl⟩
    have hc : (I.erase i).card ≤ d := (card_le_card (erase_subset _ _)).trans (by omega)
    exact (scale_le.mpr (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hc))).trans
      (crit_bias (hA _ hg.1) hi (hp _ ha _ hg))
  obtain ⟨E,he,hsize,hgood⟩ :=
    hC I (by omega) (by omega) i hi B hB P H r (by unfold r; positivity) hm hr
  have hdim : finrank K B ≤ b := (Submodule.finrank_map_le _ _).trans hd
  have hbnd : C*(r+finrank K B+1) ≤ stepPrice C d*b := by
    unfold stepPrice r
    rw [mul_assoc C,add_mul (3*2^d)]
    refine Nat.mul_le_mul_left _ ?_
    have h := Nat.mul_le_mul_right (2^d) (show b+b+1 ≤ 3*b by omega)
    rw [mul_right_comm 3 b] at h
    omega
  refine ⟨E,he,hsize.trans hbnd,?_⟩
  exact (mul_le_mul_of_nonneg_left (scale_le.mpr hbnd) (prob_nn _)).trans
    (hgood.trans (prob_mono fun a ha => ⟨ha.1,fun g hg => ha.2 ⟨g,hg,rfl⟩⟩))

end BGFixed.Chart

end

/-! Combining the factor lists over all supports of one size. -/
noncomputable section
namespace BGFixed.Chart
open Finset Function Module
open scoped BigOperators Classical

variable {ι K V W : Type} [DecidableEq ι] [Fintype ι] [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {s t J I : Finset ι} {f : (ι → V) → W} {g : (ι → V) → K}

variable {A B D : Tests ι K V} {m n k : ℕ} {a : ι → V} {U : Submodule K (ι → V)}
  {v : (ι → V) → Data ι V}
  {b C r : ℕ} {P : (ι → V) → Prop} {E : SystemEq ι K V}

def Lower (E : SystemEq ι K V) (k : ℕ) :=
  Valid univ E ∧ ∀ e ∈ E, e.1.card < k

lemma Tagged.extend {F : SystemEq ι K V} (h : Tagged A E s a) (he : E ⊆ F) :
    Tagged A F s a := fun g hg => (h g hg).extend he

variable [Fintype K] [Fintype V] {d : ℕ}

lemma capture_list (hC : Captures ι K V d C) (hA : Degree A k)
    (hb : 0 < b) (hd : finrank K A ≤ b) (hk : 2 ≤ k) (hk' : k ≤ d)
    (P : (ι → V) → Prop) (hp : ∀ a, P a → Typical A (b+b+1) a)
    (L : Finset (Finset ι)) (hl : ∀ I ∈ L, I.card = k) :
    ∃ E : SystemEq ι K V, Lower E k ∧ E.card ≤ L.card*(stepPrice C d*b) ∧
      prob P * scaleF K (L.card*(stepPrice C d*b)) ≤
        prob (fun a => P a ∧ ∀ I ∈ L, Tagged A E I a) := by
  induction L using Finset.induction_on with
  | empty =>
    refine ⟨∅,⟨fun _ h => by simp at h,fun _ h => by simp at h⟩,by simp,?_⟩
    simp [scaleF]
  | @insert I L hi ih =>
    obtain ⟨E,hE,he,hpE⟩ := ih (fun J hJ => hl J (mem_insert_of_mem hJ))
    have hs := hl I (mem_insert_self _ _)
    obtain ⟨F,hF,hf,hpF⟩ := capture_one hC hA hb hd hk hk' hs _
      (fun a (ha : P a ∧ ∀ J ∈ L, Tagged A E J a) => hp a ha.1)
    have hf' : Valid univ F := hF.1.mono (subset_univ _) (Subset.refl _)
    rw [card_insert_of_notMem hi,add_mul,one_mul,scale_add,← mul_assoc (prob P)]
    refine ⟨E ∪ F,⟨fun e h => (mem_union.mp h).elim (hE.1 e) (hf' e),fun e he' => ?_⟩,(card_union_le E F).trans
      (Nat.add_le_add he hf),?_⟩
    · rcases mem_union.mp he' with h|h
      · exact hE.2 _ h
      rw [← hs]
      exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨(hF.1 e h).2.1,hF.2 e h⟩)
    refine (mul_le_mul_of_nonneg_right hpE (scale_pos _ _).le).trans
      (hpF.trans (prob_mono fun a ha => ⟨ha.1.1,fun J hJ => ?_⟩))
    rcases mem_insert.mp hJ with rfl|h
    · exact ha.2.extend subset_union_right
    exact (ha.1.2 _ h).extend subset_union_left

def layerPrice (C d n : ℕ) := 2^n * stepPrice C d

lemma capture_all (hC : Captures ι K V d C) (hA : Degree A k)
    (hb : 0 < b) (hd : finrank K A ≤ b) (hk : 2 ≤ k) (hk' : k ≤ d)
    (hp : scaleF K b ≤ prob P) :
    ∃ E : SystemEq ι K V, Lower E k ∧ E.card ≤ layerPrice C d (Fintype.card ι)*b ∧
      scaleF K ((2+layerPrice C d (Fintype.card ι))*b) ≤
        prob (fun a => P a ∧ ∀ I ∈ layer ι k, Tagged A E I a) := by
  obtain ⟨E,hE,he,hpE⟩ := capture_list hC hA hb hd hk hk'
    (fun a => P a ∧ Typical A (b+b+1) a) (fun _ h => h.2) (layer ι k)
    (fun _ h => mem_layer.mp h)
  have h : (layer ι k).card*(stepPrice C d*b) ≤ layerPrice C d (Fintype.card ι)*b := by
    unfold layerPrice
    rw [mul_assoc]
    exact Nat.mul_le_mul_right _ ((card_le_univ _).trans_eq (Fintype.card_finset))
  refine ⟨E,hE,he.trans h,?_⟩
  rw [add_mul,scale_add]
  exact (mul_le_mul ((scale_le.mpr (by omega)).trans (typical_prob hd hp))
    (scale_le.mpr h) (scale_pos _ _).le (prob_nn _)).trans
      (hpE.trans (prob_mono fun _ h => ⟨h.1.1,h.2⟩))

end BGFixed.Chart

end
