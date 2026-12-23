import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC06Ext13

/-!
BSD desk CatStackA: Cat.Wt cut lemmas, Cat.Stack.Canon stack_part, Cat.Stack.Sum
finite-sum laws, plus Cat.Stack.Basic/Box/Plus/Wt remainder over C06Ext13.
-/

noncomputable section

open scoped Quaternion
open scoped Classical
open scoped Topology

namespace Conjectures.Bsd

/-- Carrier: the quaternionic identity i * (-k) = j. -/
theorem ClosureExportRadcomCatStackA :
    (⟨0, 1, 0, 0⟩ : Quaternion ℝ) * ⟨0, 0, 0, -1⟩ = ⟨0, 0, 1, 0⟩ := by
  ext <;> simp

end Conjectures.Bsd

namespace Conjectures.Bsd.SeedC03.Sheet


namespace Cut

theorem wt_bot_le {C : Sheet} (U : C.Cut) : (⊥ : C.Cut) ≤ U := bot_le

theorem wt_mem {C : Sheet} {U V : C.Cut} {x : C.El} (hx : x ∈ U) (h : U ≤ V) : x ∈ V := h hx

end Cut

@[simp] lemma stack_part {C : Sheet} {ι : Type*} [Finite ι] (X : ι → C.Ob) :
    (stack X).part = X := rfl

section
variable {C : Sheet} {ι κ : Type*}



open Ob Arr Cut

variable {X Y Z : C.Ob} {f g : ι → C.Arr} {s : Finset ι}
  {U V : C.Cut}

namespace Ob

@[simp] theorem src_sum (X Y : C.Ob) (s : Finset ι) (f : ι → C.Arr) :
    (X.sum Y s f).src = X := rfl
@[simp] theorem tgt_sum (X Y : C.Ob) (s : Finset ι) (f : ι → C.Arr) :
    (X.sum Y s f).tgt = Y := rfl

@[simp] theorem src_sumAll [Finite ι] (X Y : C.Ob) (f : ι → C.Arr) :
    (X.sumAll Y f).src = X := rfl
@[simp] theorem tgt_sumAll [Finite ι] (X Y : C.Ob) (f : ι → C.Arr) :
    (X.sumAll Y f).tgt = Y := rfl

theorem sum_apply' (X Y : C.Ob) (s : Finset ι) (f : ι → C.Arr) (x : C.El) :
    X.sum Y s f x = ∑ i ∈ s, Y.id (f i (X.id x)) := by
  change (∑ i ∈ s, ((Y.id).comp ((f i).comp (X.id))).run) x = _
  rw [AddMonoidHom.finsetSum_apply]; rfl

theorem sumAll_apply' [Fintype ι] (X Y : C.Ob) (f : ι → C.Arr) (x : C.El) :
    X.sumAll Y f x = ∑ i, Y.id (f i (X.id x)) := by rw [sumAll_eq, sum_apply']

@[simp] theorem sum_empty (X Y : C.Ob) (f : ι → C.Arr) :
    X.sum Y ∅ f = X.zero Y :=
  Arr.ext rfl rfl fun x => by simp [sum_apply', Ob.zero_apply]


theorem sum_insert' [DecidableEq ι] (X Y : C.Ob) {i : ι} (hi : i ∉ s) (f : ι → C.Arr) :
    X.sum Y (insert i s) f = (Y.id).comp ((f i).comp (X.id)) + X.sum Y s f :=
  Arr.ext rfl rfl fun x => by
    rw [sum_apply', Finset.sum_insert hi,
      Arr.add_apply (show ((Y.id).comp ((f i).comp (X.id))).Par (X.sum Y s f) from ⟨rfl, rfl⟩),
      sum_apply']
    rfl

theorem sum_insert [DecidableEq ι] {i : ι} (hi : i ∉ s) (hf : (f i).On (X) (Y)) :
    X.sum Y (insert i s) f = f i + X.sum Y s f := by
  rw [sum_insert' _ _ hi, Arr.comp_id hf.src, Arr.id_comp hf.tgt]

theorem sum_congr (X Y : C.Ob) (h : ∀ i ∈ s, f i = g i) :
    X.sum Y s f = X.sum Y s g :=
  Arr.ext rfl rfl fun x => by
    rw [sum_apply', sum_apply']
    exact Finset.sum_congr rfl fun i hi => by rw [h i hi]

theorem sum_zero (h : ∀ i ∈ s, f i = X.zero Y) :
    X.sum Y s f = X.zero Y :=
  Arr.ext rfl rfl fun x => by
    rw [sum_apply', zero_apply]
    exact Finset.sum_eq_zero fun i hi => by rw [h i hi, zero_apply, map_zero]

theorem sum_eq_single {i : ι} (hi : i ∈ s) (hf : (f i).On (X) (Y))
    (hz : ∀ j ∈ s, j ≠ i → f j = X.zero Y) :
    X.sum Y s f = f i :=
  Arr.ext hf.src.symm hf.tgt.symm fun x => by
    rw [sum_apply', Finset.sum_eq_single_of_mem i hi, apply_id hf.src, id_apply_apply hf.tgt]
    intro j hj h
    rw [hz j hj h, zero_apply, map_zero]


theorem sum_neg (X Y : C.Ob) (s : Finset ι) (f : ι → C.Arr) :
    X.sum Y s (fun i => -f i) = -X.sum Y s f :=
  Arr.ext rfl rfl fun x => by simp [sum_apply', Arr.neg_apply]

theorem sum_add (X Y : C.Ob) (hp : ∀ i ∈ s, (f i).Par (g i)) :
    X.sum Y s (fun i => f i + g i) = X.sum Y s f + X.sum Y s g :=
  Arr.ext rfl rfl fun x => by
    rw [Arr.add_apply (show (X.sum Y s f).Par (X.sum Y s g) from ⟨rfl, rfl⟩),
      sum_apply', sum_apply', sum_apply', ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi => by rw [Arr.add_apply (hp i hi), map_add]

theorem sum_sub (X Y : C.Ob) (hp : ∀ i ∈ s, (f i).Par (g i)) :
    X.sum Y s (fun i => f i - g i) = X.sum Y s f - X.sum Y s g := by
  change X.sum Y s (fun i => f i + -g i) = _
  rw [sum_add (g := fun i => -g i) X Y hp, sum_neg]; rfl

theorem comp_sum (X : C.Ob) {a : C.Arr} (ha : (a).On (Y) (Z))
    (s : Finset ι) (f : ι → C.Arr) :
    (a).comp (X.sum Y s f) = X.sum Z s fun i => (a).comp (f i) :=
  Arr.ext rfl ha.tgt fun x => by
    change a.run ((X.sum Y s f).run x) = (X.sum Z s fun i => (a.comp (f i))).run x
    rw [sum_apply', sum_apply']
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Arr.apply_id ha.src]
      change a.run ((f i).run (X.id.run x)) = Z.id.run (a.run ((f i).run (X.id.run x)))
      rw [Arr.id_apply_apply ha.tgt]

theorem sum_comp (Z : C.Ob) {a : C.Arr} (ha : (a).On (X) (Y))
    (s : Finset ι) (f : ι → C.Arr) :
    (Y.sum Z s f).comp (a) = X.sum Z s fun i => (f i).comp (a) :=
  Arr.ext ha.src rfl fun x => by
    change (Y.sum Z s f).run (a.run x) = (X.sum Z s fun i => (f i).comp a).run x
    rw [sum_apply', sum_apply']
    exact Finset.sum_congr rfl fun i _ => by
      rw [Arr.id_apply_apply ha.tgt]
      change Z.id.run ((f i).run (a.run x)) = Z.id.run ((f i).run (a.run (X.id.run x)))
      rw [Arr.apply_id ha.src]


theorem sum_map_le (X Y : C.Ob) (h : ∀ i ∈ s, (f i).map U ≤ V) :
    (X.sum Y s f).map U ≤ V := by
  refine map_le_iff.mpr fun x hx => ?_
  rw [sum_apply']
  exact V.sum_mem fun i hi =>
    Y.id_mem_of_mem (h i hi ((f i).mem_map_of_mem (X.id_mem_of_mem hx)))

theorem sum_map_le_sup (X Y : C.Ob) (s : Finset ι) (f : ι → C.Arr) (U : C.Cut) :
    (X.sum Y s f).map U ≤ s.sup fun i => (f i).map U :=
  sum_map_le X Y fun _ hi => Finset.le_sup (f := fun i => (f i).map U) hi

theorem sum_comm (X Y : C.Ob) (s : Finset ι) (t : Finset κ) (a : ι → κ → C.Arr) :
    X.sum Y s (fun i => X.sum Y t fun j => a i j) =
      X.sum Y t (fun j => X.sum Y s fun i => a i j) :=
  Arr.ext rfl rfl fun x => by
    rw [sum_apply (s := s), sum_apply (s := t) (f := fun j => X.sum Y s fun i => a i j)]
      <;> try exact fun _ _ => ⟨rfl,rfl⟩
    simp only [sum_apply']
    exact Finset.sum_comm

variable [Finite ι]

theorem sumAll_congr (X Y : C.Ob) (h : ∀ i, f i = g i) :
    X.sumAll Y f = X.sumAll Y g := by rw [funext h]

theorem sumAll_zero (h : ∀ i, f i = X.zero Y) :
    X.sumAll Y f = X.zero Y := sum_zero fun i _ => h i


theorem sumAll_eq_single (i : ι) (hf : (f i).On (X) (Y))
    (hz : ∀ j, j ≠ i → f j = X.zero Y) :
    X.sumAll Y f = f i := by
  let := Fintype.ofFinite ι
  exact sum_eq_single (Finset.mem_univ i) hf fun j _ => hz j

theorem sumAll_neg (X Y : C.Ob) (f : ι → C.Arr) :
    X.sumAll Y (fun i => -f i) = -X.sumAll Y f := sum_neg ..

theorem sumAll_add (X Y : C.Ob) (hp : ∀ i, (f i).Par (g i)) :
    X.sumAll Y (fun i => f i + g i) = X.sumAll Y f + X.sumAll Y g :=
  sum_add X Y fun i _ => hp i

theorem sumAll_sub (X Y : C.Ob) (hp : ∀ i, (f i).Par (g i)) :
    X.sumAll Y (fun i => f i - g i) = X.sumAll Y f - X.sumAll Y g :=
  sum_sub X Y fun i _ => hp i

theorem comp_sumAll (X : C.Ob) {a : C.Arr} (ha : (a).On (Y) (Z))
    (f : ι → C.Arr) :
    (a).comp (X.sumAll Y f) = X.sumAll Z fun i => (a).comp (f i) :=
  comp_sum X ha _ f

theorem sumAll_comp (Z : C.Ob) {a : C.Arr} (ha : (a).On (X) (Y))
    (f : ι → C.Arr) :
    (Y.sumAll Z f).comp (a) = X.sumAll Z fun i => (f i).comp (a) :=
  sum_comp Z ha _ f

theorem sumAll_map_le (X Y : C.Ob) (h : ∀ i, (f i).map U ≤ V) :
    (X.sumAll Y f).map U ≤ V :=
  sum_map_le X Y fun i _ => h i


variable [Finite κ]

theorem sumAll_comm (X Y : C.Ob) (a : ι → κ → C.Arr) :
    X.sumAll Y (fun i => X.sumAll Y fun j => a i j) =
      X.sumAll Y (fun j => X.sumAll Y fun i => a i j) :=
  sum_comm X Y _ _ a

theorem sumAll_reindex (X Y : C.Ob) (e : κ ≃ ι) (f : ι → C.Arr) :
    X.sumAll Y (fun i => f (e i)) = X.sumAll Y f :=
  Arr.ext rfl rfl fun x => by
    let := Fintype.ofFinite ι
    let := Fintype.ofFinite κ
    rw [sumAll_apply', sumAll_apply']
    exact e.sum_comp (fun i => Y.id (f i (X.id x)))

end Ob


end

section
variable {C : Sheet} {ι κ : Type*}


open Ob Arr Cut
namespace Stack

/-- Pack a tuple into the total object. -/
def pack [Finite ι] (s : C.Stack ι) (x : ι → C.El) : C.El :=
  let := Fintype.ofFinite ι
  ∑ i, s.inc i (x i)

theorem pack_eq [Fintype ι] (s : C.Stack ι) (x : ι → C.El) :
    s.pack x = ∑ i, s.inc i (x i) := by
  unfold pack
  rw [Subsingleton.elim (Fintype.ofFinite ι) (inferInstance : Fintype ι)]

section
variable [Finite ι] [Finite κ]
variable (s t u : C.Stack ι)
variable {X Y : C.Ob} {f g : ι → C.Arr} {x y : C.El} {a b : C.Arr}
@[simp] theorem src_inc (i : ι) :
    (s.inc i).src = s.part i := (s.inc_on i).src
@[simp] theorem tgt_inc (i : ι) :
    (s.inc i).tgt = s.total := (s.inc_on i).tgt
@[simp] theorem src_pr (i : ι) :
    (s.pr i).src = s.total := (s.pr_on i).src
@[simp] theorem tgt_pr (i : ι) :
    (s.pr i).tgt = s.part i := (s.pr_on i).tgt
@[simp] theorem src_lift (X : C.Ob) (f : ι → C.Arr) :
    (s.lift X f).src = X := rfl
@[simp] theorem tgt_lift (X : C.Ob) (f : ι → C.Arr) :
    (s.lift X f).tgt = s.total := rfl
theorem lift_on (X : C.Ob) (f : ι → C.Arr) :
    (s.lift X f).On (X) (s.total) := ⟨rfl,rfl⟩

@[simp] theorem src_desc (X : C.Ob) (f : ι → C.Arr) :
    (s.desc X f).src = s.total := rfl
@[simp] theorem tgt_desc (X : C.Ob) (f : ι → C.Arr) :
    (s.desc X f).tgt = X := rfl
theorem desc_on (X : C.Ob) (f : ι → C.Arr) :
    (s.desc X f).On (s.total) (X) := ⟨rfl,rfl⟩

@[simp] theorem src_diag (f : ι → C.Arr) :
    (s.diag t f).src = s.total := rfl
@[simp] theorem tgt_diag (f : ι → C.Arr) :
    (s.diag t f).tgt = t.total := rfl
theorem diag_on (f : ι → C.Arr) :
    (s.diag t f).On (s.total) (t.total) := ⟨rfl,rfl⟩

@[simp] theorem src_mat (v : C.Stack κ) (M : κ → ι → C.Arr) :
    (s.mat v M).src = s.total := rfl
@[simp] theorem tgt_mat (v : C.Stack κ) (M : κ → ι → C.Arr) :
    (s.mat v M).tgt = v.total := rfl
theorem mat_on (v : C.Stack κ) (M : κ → ι → C.Arr) :
    (s.mat v M).On (s.total) (v.total) := ⟨rfl,rfl⟩

theorem inc_mem (i : ι) (x : C.El) : s.inc i x ∈ s.total.full :=
  (s.inc_on i).apply_mem x

theorem pr_mem (i : ι) (x : C.El) : s.pr i x ∈ (s.part i).full :=
  (s.pr_on i).apply_mem x

theorem pack_mem (x : ι → C.El) : s.pack x ∈ s.total.full := by
  let := Fintype.ofFinite ι
  rw [pack_eq]
  exact s.total.full.sum_mem fun i _ => s.inc_mem i _

@[simp] theorem pr_inc_same (i : ι) (x : C.El) :
    s.pr i (s.inc i x) = (s.part i).id x :=
  congr_apply (s.pr_inc i) x

theorem pr_inc_apply_ne {i j : ι} (h : i ≠ j) (x : C.El) :
    s.pr i (s.inc j x) = 0 := by rw [pr_inc_apply, ite_eq_right h]

@[simp] theorem pr_pack (i : ι) (x : ι → C.El) :
    s.pr i (s.pack x) = (s.part i).id (x i) := by
  let := Fintype.ofFinite ι
  rw [pack_eq, map_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ i), pr_inc_same]
  intro j _ h
  rw [pr_inc_apply_ne _ h.symm]

theorem pr_pack_of_mem {x : ι → C.El} (hx : ∀ i, x i ∈ (s.part i).full) (i : ι) :
    s.pr i (s.pack x) = x i := by rw [pr_pack, id_apply (hx i)]

@[simp] theorem pack_pr (x : C.El) :
    s.pack (fun i => s.pr i x) = s.total.id x := by
  let := Fintype.ofFinite ι
  rw [pack_eq, sum_inc_pr_apply]

theorem pack_pr_of_mem (hx : x ∈ s.total.full) :
    s.pack (fun i => s.pr i x) = x := by rw [pack_pr, id_apply hx]

theorem el_ext (hx : x ∈ s.total.full) (hy : y ∈ s.total.full)
    (eq : ∀ i, s.pr i x = s.pr i y) : x = y := by
  rw [← s.pack_pr_of_mem hx, ← s.pack_pr_of_mem hy, funext eq]

@[simp] theorem pack_zero : s.pack (fun _ => 0) = 0 :=
  s.el_ext (s.pack_mem _) (Cut.zero_mem _) fun i => by simp

theorem pack_add (x y : ι → C.El) :
    s.pack (fun i => x i + y i) = s.pack x + s.pack y := by
  let := Fintype.ofFinite ι
  simp only [pack_eq, map_add, Finset.sum_add_distrib]

theorem pack_neg (x : ι → C.El) :
    s.pack (fun i => -x i) = -s.pack x := by
  let := Fintype.ofFinite ι
  simp only [pack_eq, map_neg, Finset.sum_neg_distrib]

theorem pack_sub (x y : ι → C.El) :
    s.pack (fun i => x i - y i) = s.pack x - s.pack y := by
  simp only [sub_eq_add_neg, pack_add, pack_neg]

theorem pr_ext (ha : (a).On (X) (s.total)) (hb : (b).On (X) (s.total))
    (eq : ∀ i, (s.pr i).comp (a) = (s.pr i).comp (b)) : a = b :=
  ha.ext hb fun x _ => s.el_ext (ha.apply_mem x) (hb.apply_mem x)
    fun i => congr_apply (eq i) x

theorem inc_ext (ha : (a).On (s.total) (X)) (hb : (b).On (s.total) (X))
    (eq : ∀ i, (a).comp (s.inc i) = (b).comp (s.inc i)) : a = b := by
  let := Fintype.ofFinite ι
  refine ha.ext hb fun x hx => ?_
  rw [← s.pack_pr_of_mem hx, pack_eq, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => congr_apply (eq i) _

theorem block_ext (v : C.Stack κ) (ha : (a).On (s.total) (v.total))
    (hb : (b).On (s.total) (v.total))
    (eq : ∀ i j, (v.pr i).comp ((a).comp (s.inc j)) = (v.pr i).comp ((b).comp (s.inc j))) : a = b :=
  s.inc_ext ha hb fun j =>
    v.pr_ext (ha.comp (s.inc_on j)) (hb.comp (s.inc_on j)) fun i => eq i j


theorem lift_apply' (X : C.Ob) (f : ι → C.Arr) (x : C.El) :
    s.lift X f x = s.pack fun i => f i (X.id x) := by
  let := Fintype.ofFinite ι
  simp only [pack_eq, lift, sumAll_apply']
  exact Finset.sum_congr rfl fun i _ => by
    change s.total.id.run ((s.inc i).run ((f i).run (X.id.run x))) = (s.inc i).run ((f i).run (X.id.run x))
    rw [Arr.id_apply_apply (s.tgt_inc i)]

theorem lift_apply (hf : ∀ i, (f i).On (X) (s.part i)) (x : C.El) :
    s.lift X f x = s.pack fun i => f i x := by
  rw [lift_apply']
  exact congrArg s.pack (funext fun i => apply_id (hf i).src x)

theorem pr_lift' (X : C.Ob) (f : ι → C.Arr) (i : ι) :
    (s.pr i).comp (s.lift X f) = ((s.part i).id).comp ((f i).comp (X.id)) :=
  Arr.ext rfl (s.tgt_pr i) fun x => by
    change s.pr i (s.lift X f x) = (s.part i).id ((f i) (X.id x))
    rw [lift_apply', pr_pack]

theorem pr_lift (hf : ∀ i, (f i).On (X) (s.part i)) (i : ι) :
    (s.pr i).comp (s.lift X f) = f i := by
  rw [pr_lift', comp_id (hf i).src, id_comp (hf i).tgt]

theorem pr_lift_apply (hf : ∀ i, (f i).On (X) (s.part i)) (i : ι) (x : C.El) :
    s.pr i (s.lift X f x) = f i x :=
  congr_apply (s.pr_lift hf i) x

end

variable {X Y : C.Ob} {f g : ι → C.Arr} {a : C.Arr}

theorem desc_apply' [Fintype ι] (s : C.Stack ι) (Y : C.Ob) (f : ι → C.Arr) (x : C.El) :
    s.desc Y f x = ∑ i, Y.id (f i (s.pr i x)) := by
  simp only [desc, sumAll_apply']
  exact Finset.sum_congr rfl fun i _ => by
    change Y.id.run ((f i).run ((s.pr i).run (s.total.id.run x))) = Y.id.run ((f i).run ((s.pr i).run x))
    rw [Arr.apply_id (s.src_pr i)]

theorem desc_apply [Fintype ι] (s : C.Stack ι) (hf : ∀ i, (f i).On (s.part i) (Y)) (x : C.El) :
    s.desc Y f x = ∑ i, f i (s.pr i x) := by
  rw [desc_apply']
  exact Finset.sum_congr rfl fun i _ => id_apply_apply (hf i).tgt _

theorem desc_pack [Fintype ι] (s : C.Stack ι) (hf : ∀ i, (f i).On (s.part i) (Y)) (x : ι → C.El) :
    s.desc Y f (s.pack x) = ∑ i, f i (x i) := by
  rw [desc_apply s hf]
  exact Finset.sum_congr rfl fun i _ => by rw [pr_pack, apply_id (hf i).src]

variable [Finite ι] (s t u : C.Stack ι)

theorem desc_inc' (Y : C.Ob) (f : ι → C.Arr) (i : ι) :
    (s.desc Y f).comp (s.inc i) = (Y.id).comp ((f i).comp ((s.part i).id)) :=
  Arr.ext (s.src_inc i) rfl fun x => by
    let := Fintype.ofFinite ι
    rw [comp_apply, desc_apply', Finset.sum_eq_single_of_mem i (Finset.mem_univ i),
      pr_inc_same]
    · rfl
    intro j _ h
    rw [pr_inc_apply_ne _ h, map_zero, map_zero]

theorem desc_inc (hf : ∀ i, (f i).On (s.part i) (Y)) (i : ι) :
    (s.desc Y f).comp (s.inc i) = f i := by
  rw [desc_inc', comp_id (hf i).src, id_comp (hf i).tgt]

theorem desc_inc_apply (hf : ∀ i, (f i).On (s.part i) (Y)) (i : ι) (x : C.El) :
    s.desc Y f (s.inc i x) = f i x :=
  congr_apply (s.desc_inc hf i) x

theorem lift_comp (ha : (a).On (Y) (X)) (f : ι → C.Arr) :
    (s.lift X f).comp (a) = s.lift Y fun i => (f i).comp (a) := by
  rw [lift, sumAll_comp _ ha]
  rfl

theorem comp_desc (ha : (a).On (X) (Y)) (f : ι → C.Arr) :
    (a).comp (s.desc X f) = s.desc Y fun i => (a).comp (f i) := by
  rw [desc, comp_sumAll _ ha]
  rfl

@[simp] theorem lift_pr : s.lift s.total s.pr = s.total.id := s.sum_inc_pr

@[simp] theorem desc_inc_id : s.desc s.total s.inc = s.total.id := s.sum_inc_pr

theorem lift_pr_comp (ha : (a).On (X) (s.total)) :
    s.lift X (fun i => (s.pr i).comp (a)) = a := by
  rw [← lift_comp s ha, lift_pr, id_comp ha.tgt]

theorem desc_comp_inc (ha : (a).On (s.total) (Y)) :
    s.desc Y (fun i => (a).comp (s.inc i)) = a := by
  rw [← comp_desc s ha, desc_inc_id, comp_id ha.src]

theorem desc_lift (Y : C.Ob) (g : ι → C.Arr) (hf : ∀ i, (f i).On (X) (s.part i)) :
    (s.desc Y g).comp (s.lift X f) = X.sumAll Y fun i => (g i).comp (f i) := by
  rw [desc, sumAll_comp _ (s.lift_on X f)]
  exact sumAll_congr _ _ fun i => by rw [comp_assoc, pr_lift s hf]


theorem diag_eq_lift (f : ι → C.Arr) :
    s.diag t f = t.lift s.total fun i => (f i).comp (s.pr i) := rfl

theorem diag_eq_desc (f : ι → C.Arr) :
    s.diag t f = s.desc t.total fun i => (t.inc i).comp (f i) := rfl

theorem diag_apply (f : ι → C.Arr) (x : C.El) :
    s.diag t f x = t.pack fun i => f i (s.pr i x) := by
  rw [diag_eq_lift, lift_apply']
  apply congrArg t.pack
  funext i
  change (f i).run ((s.pr i).run (s.total.id.run x)) = (f i).run ((s.pr i).run x)
  rw [Arr.apply_id (s.src_pr i)]

theorem pr_diag (hf : ∀ i, (f i).On (s.part i) (t.part i)) (i : ι) :
    (t.pr i).comp (s.diag t f) = (f i).comp (s.pr i) := by
  rw [diag_eq_lift, pr_lift]
  exact fun i => (hf i).comp (s.pr_on i)

theorem diag_inc (hf : ∀ i, (f i).On (s.part i) (t.part i)) (i : ι) :
    (s.diag t f).comp (s.inc i) = (t.inc i).comp (f i) := by
  rw [diag_eq_desc, desc_inc]
  exact fun i => (t.inc_on i).comp (hf i)

theorem pr_diag_apply (hf : ∀ i, (f i).On (s.part i) (t.part i)) (i : ι) (x : C.El) :
    t.pr i (s.diag t f x) = f i (s.pr i x) :=
  congr_apply (s.pr_diag t hf i) x

theorem diag_inc_apply (hf : ∀ i, (f i).On (s.part i) (t.part i)) (i : ι) (x : C.El) :
    s.diag t f (s.inc i x) = t.inc i (f i x) :=
  congr_apply (s.diag_inc t hf i) x

theorem diag_pack (hf : ∀ i, (f i).On (s.part i) (t.part i)) (x : ι → C.El) :
    s.diag t f (s.pack x) = t.pack fun i => f i (x i) := by
  rw [diag_apply]
  exact congrArg t.pack (funext fun i => by rw [pr_pack, apply_id (hf i).src])

theorem desc_diag (X : C.Ob) (g : ι → C.Arr)
    (hf : ∀ i, (f i).On (s.part i) (t.part i)) :
    (t.desc X g).comp (s.diag t f) = s.desc X fun i => (g i).comp (f i) := by
  rw [desc, sumAll_comp _ (s.diag_on t f), desc]
  exact sumAll_congr _ _ fun i => by rw [comp_assoc, pr_diag s t hf]; rfl

theorem diag_lift (hf : ∀ i, (f i).On (s.part i) (t.part i))
    (X : C.Ob) (g : ι → C.Arr) :
    (s.diag t f).comp (s.lift X g) = t.lift X fun i => (f i).comp (g i) := by
  rw [lift, comp_sumAll _ (s.diag_on t f), lift]
  exact sumAll_congr _ _ fun i => by rw [← comp_assoc, diag_inc s t hf]; rfl

theorem diag_comp_diag (hf : ∀ i, (f i).On (s.part i) (t.part i))
    (g : ι → C.Arr) :
    (t.diag u g).comp (s.diag t f) = s.diag u fun i => (g i).comp (f i) := by
  rw [diag_eq_desc, desc_diag s t _ _ hf]
  rfl

@[simp] theorem diag_id : (s.diag s fun i => (s.part i).id) = s.total.id :=
  Arr.ext rfl rfl fun x => by
    rw [diag_apply]
    have h : (fun i => (s.part i).id ((s.pr i) x)) = fun i => (s.pr i) x :=
      funext fun i => Ob.id_apply (s.pr_mem i x)
    rw [h, pack_pr]

def compare : C.Arr := s.diag t fun i => (s.part i).id

theorem compare_eq_desc : s.compare t = s.desc t.total t.inc :=
  Arr.ext rfl rfl fun x => by
    let := Fintype.ofFinite ι
    simp only [compare, diag_apply, pack_eq, desc_apply']
    exact Finset.sum_congr rfl fun i _ => by
      rw [Ob.id_apply (s.pr_mem i x), Arr.id_apply_apply (t.tgt_inc i)]

theorem compare_eq_lift : s.compare t = t.lift s.total s.pr :=
  Arr.ext rfl rfl fun x => by
    rw [compare, diag_apply, lift_apply']
    apply congrArg t.pack
    funext i
    have h1 : (s.part i).id ((s.pr i) x) = (s.pr i) x := Ob.id_apply (s.pr_mem i x)
    have h2 : s.pr i (s.total.id x) = (s.pr i) x := Arr.apply_id (s.src_pr i) x
    rw [h1, h2]

@[simp] theorem src_compare : (s.compare t).src = s.total := rfl
@[simp] theorem tgt_compare : (s.compare t).tgt = t.total := rfl
@[simp] theorem compare_self : s.compare s = s.total.id := s.diag_id

theorem compare_on : (s.compare t).On (s.total) (t.total) := ⟨rfl,rfl⟩

theorem compare_inc (h : s.part = t.part) (i : ι) :
    (s.compare t).comp (s.inc i) = t.inc i := by
  rw [compare_eq_desc, desc_inc]
  simpa only [h] using t.inc_on

theorem pr_compare (h : s.part = t.part) (i : ι) :
    (t.pr i).comp (s.compare t) = s.pr i := by
  rw [compare_eq_lift, pr_lift]
  simpa only [h] using s.pr_on

theorem compare_apply (x : C.El) :
    s.compare t x = t.pack fun i => s.pr i x := by
    rw [compare, diag_apply]
    apply congrArg t.pack
    funext i
    exact Ob.id_apply (s.pr_mem i x)

theorem compare_pack (h : s.part = t.part) (x : ι → C.El) :
    s.compare t (s.pack x) = t.pack x := by
  let := Fintype.ofFinite ι
  rw [compare_apply, pack_eq (s := t), pack_eq (s := t)]
  apply Finset.sum_congr rfl
  intro i _
  rw [pr_pack, h, Arr.apply_id (t.src_inc i)]

theorem diag_comp_compare (h : s.part = t.part) (f : ι → C.Arr) :
    (t.diag u f).comp (s.compare t) = s.diag u f :=
  Arr.ext rfl rfl fun x => by
    rw [comp_apply, diag_apply, diag_apply]
    apply congrArg u.pack
    exact funext fun i => congrArg (f i).run (congr_apply (s.pr_compare t h i) x)

theorem compare_comp_diag (h : t.part = u.part) (f : ι → C.Arr) :
    (t.compare u).comp (s.diag t f) = s.diag u f :=
  Arr.ext rfl rfl fun x => by rw [comp_apply, diag_apply, compare_pack t u h, diag_apply]

theorem compare_comp_compare (h : s.part = t.part) :
    (t.compare u).comp (s.compare t) = s.compare u := by
  unfold compare
  rw [← h]
  exact s.diag_comp_compare t u h _

theorem ext {s t : C.Stack ι} (hp : s.part = t.part) (ht : s.total = t.total)
    (hi : s.inc = t.inc) (hpr : s.pr = t.pr) : s = t := by
  cases s
  cases t
  cases hp
  cases ht
  cases hi
  cases hpr
  rfl

theorem ext_inc (hp : s.part = t.part) (ht : s.total = t.total)
    (hi : s.inc = t.inc) : s = t := by
  refine Stack.ext hp ht hi (funext fun i => ?_)
  have e : s.compare t = t.total.id := by
    rw [compare_eq_desc, ← ht, ← hi, desc_inc_id]
  rw [← s.pr_compare t hp i, e, comp_id (t.src_pr i)]

theorem ext_pr (hp : s.part = t.part) (ht : s.total = t.total)
    (hp' : s.pr = t.pr) : s = t := by
  refine s.ext_inc t hp ht (funext fun i => ?_)
  have e : s.compare t = s.total.id := by
    rw [compare_eq_lift, ht, hp', lift_pr]
  rw [← s.compare_inc t hp i, e, id_comp (s.tgt_inc i)]


variable [Finite κ] (e : κ ≃ ι)

@[simp] theorem reindex_total : (s.reindex e).total = s.total := rfl
@[simp] theorem reindex_part : (s.reindex e).part = fun i => s.part (e i) := rfl
@[simp] theorem reindex_inc : (s.reindex e).inc = fun i => s.inc (e i) := rfl
@[simp] theorem reindex_pr : (s.reindex e).pr = fun i => s.pr (e i) := rfl

@[simp] theorem reindex_refl : s.reindex (Equiv.refl ι) = s := rfl

theorem reindex_reindex {α : Type*} [Finite α] (d : α ≃ κ) :
    (s.reindex e).reindex d = s.reindex (d.trans e) := rfl

theorem reindex_pack (x : ι → C.El) :
    (s.reindex e).pack (fun i => x (e i)) = s.pack x := by
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  rw [pack_eq, pack_eq]
  exact e.sum_comp (fun i => s.inc i (x i))

theorem reindex_lift (X : C.Ob) (f : ι → C.Arr) :
    (s.reindex e).lift X (fun i => f (e i)) = s.lift X f :=
  sumAll_reindex _ _ e fun i => (s.inc i).comp (f i)

theorem reindex_desc (Y : C.Ob) (f : ι → C.Arr) :
    (s.reindex e).desc Y (fun i => f (e i)) = s.desc Y f :=
  sumAll_reindex _ _ e fun i => (f i).comp (s.pr i)

theorem reindex_diag (f : ι → C.Arr) :
    (s.reindex e).diag (t.reindex e) (fun i => f (e i)) = s.diag t f :=
  sumAll_reindex _ _ e fun i => (t.inc i).comp ((f i).comp (s.pr i))

@[simp] theorem reindex_compare :
    (s.reindex e).compare (t.reindex e) = s.compare t :=
  s.reindex_diag t e (fun i => (s.part i).id)

end Stack

end

section
variable {C : Sheet} {ι κ : Type*}


open Ob Arr Cut
namespace Stack

theorem box_eq [Fintype ι] (s : C.Stack ι) (U : ι → C.Cut) :
    s.box U = Finset.univ.sup fun i => (s.inc i).map (U i) := by
  unfold box
  rw [Subsingleton.elim (Fintype.ofFinite ι) (inferInstance : Fintype ι)]

section

variable [Finite ι] (s t u : C.Stack ι)
  {U V : ι → C.Cut} {W : C.Cut} {x : C.El} {f g : ι → C.Arr} {a : C.Arr}
  {X : C.Ob}

@[simp] theorem mono_inc (i : ι) : (s.inc i).Mono :=
  mono_of_left_inv (g := s.pr i) (by rw [s.pr_inc, s.src_inc])

@[simp] theorem epi_pr (i : ι) : (s.pr i).Epi :=
  epi_of_right_inv (g := s.inc i) (by rw [s.pr_inc, s.tgt_pr])

theorem box_le_iff :
    s.box U ≤ W ↔ ∀ i, (s.inc i).map (U i) ≤ W := by
  let := Fintype.ofFinite ι
  simp only [box_eq, Finset.sup_le_iff, Finset.mem_univ, forall_true_left]

theorem map_inc_le_box (U : ι → C.Cut) (i : ι) :
    (s.inc i).map (U i) ≤ s.box U :=
  s.box_le_iff.mp le_rfl i

theorem box_le_full (U : ι → C.Cut) : s.box U ≤ s.total.full :=
  s.box_le_iff.mpr fun i => (s.tgt_inc i) ▸ map_le_full (s.inc i) (U i)

theorem box_mono (h : ∀ i, U i ≤ V i) : s.box U ≤ s.box V := by
  exact s.box_le_iff.mpr fun i => ((s.inc i).map_mono (h i)).trans (s.map_inc_le_box V i)

theorem map_box_le_iff (a : C.Arr) :
    a.map (s.box U) ≤ W ↔ ∀ i, ((a).comp (s.inc i)).map (U i) ≤ W := by
  let := Fintype.ofFinite ι
  simp only [box_eq, map_finset_sup, Finset.sup_le_iff,
    Finset.mem_univ, forall_true_left, map_comp]

theorem map_pr_box' (U : ι → C.Cut) (i : ι) :
    (s.pr i).map (s.box U) = U i ⊓ (s.part i).full := by
  apply le_antisymm
  · refine (s.map_box_le_iff _).mpr fun j => ?_
    by_cases h : i = j
    · subst j; rw [pr_inc, map_id]
    · rw [pr_inc_ne _ h, map_zero_arr]; exact bot_le
  · rw [← map_id, ← s.pr_inc, map_comp]
    exact (s.pr i).map_mono (s.map_inc_le_box U i)

theorem map_pr_box (h : ∀ i, U i ≤ (s.part i).full) (i : ι) :
    (s.pr i).map (s.box U) = U i := by
  rw [map_pr_box', inf_eq_left.mpr (h i)]

theorem pr_mem_of_mem_box (hx : x ∈ s.box U) (i : ι) : s.pr i x ∈ U i := by
  have h := (s.pr i).mem_map_of_mem hx
  rw [map_pr_box'] at h
  exact h.1

theorem inc_mem_box {i : ι} (hx : x ∈ U i) : s.inc i x ∈ s.box U :=
  s.map_inc_le_box U i ((s.inc i).mem_map_of_mem hx)

theorem pack_mem_box {x : ι → C.El} (hx : ∀ i, x i ∈ U i) : s.pack x ∈ s.box U := by
  let := Fintype.ofFinite ι
  rw [pack_eq]
  exact (s.box U).sum_mem fun i _ => s.inc_mem_box (hx i)

theorem mem_box : x ∈ s.box U ↔ x ∈ s.total.full ∧ ∀ i, s.pr i x ∈ U i := by
  constructor
  · exact fun hx => ⟨s.box_le_full U hx, s.pr_mem_of_mem_box hx⟩
  · rintro ⟨hx,h⟩
    rw [← s.pack_pr_of_mem hx]
    exact s.pack_mem_box h

theorem mem_box' : x ∈ s.box U ↔ ∃ y, (∀ i, y i ∈ U i) ∧ s.pack y = x := by
  constructor
  · exact fun hx => ⟨_,s.pr_mem_of_mem_box hx,s.pack_pr_of_mem (s.box_le_full U hx)⟩
  · rintro ⟨y,h,rfl⟩
    exact s.pack_mem_box h

theorem pack_mem_box_iff {x : ι → C.El} (hx : ∀ i, x i ∈ (s.part i).full) :
    s.pack x ∈ s.box U ↔ ∀ i, x i ∈ U i := by
  rw [mem_box, and_iff_right (s.pack_mem x)]
  simp only [pr_pack_of_mem s hx]

theorem inc_mem_box_iff {i : ι} (hx : x ∈ (s.part i).full) :
    s.inc i x ∈ s.box U ↔ x ∈ U i := by
  refine ⟨fun h => ?_,s.inc_mem_box⟩
  rw [← id_apply hx, ← s.pr_inc_same]
  exact s.pr_mem_of_mem_box h i

theorem comap_inc_box' (U : ι → C.Cut) (i : ι) :
    (s.inc i).comap (s.box U) = U i ⊓ (s.part i).full :=
  Cut.ext fun x => by
    rw [mem_comap, src_inc, mem_inf, and_comm (a := x ∈ U i)]
    exact and_congr_right (fun hx => s.inc_mem_box_iff hx)

theorem comap_inc_box (h : ∀ i, U i ≤ (s.part i).full) (i : ι) :
    (s.inc i).comap (s.box U) = U i := by rw [comap_inc_box', inf_eq_left.mpr (h i)]

theorem box_le_iff_comap (h : ∀ i, U i ≤ (s.part i).full) :
    s.box U ≤ W ↔ ∀ i, U i ≤ (s.inc i).comap W := by
  rw [box_le_iff]
  exact forall_congr' fun i => map_le_iff_le_comap (by rw [src_inc]; exact h i)

theorem le_box_iff (h : W ≤ s.total.full) :
    W ≤ s.box U ↔ ∀ i, (s.pr i).map W ≤ U i := by
  simp only [map_le_iff]
  exact ⟨fun le i _ hx => s.pr_mem_of_mem_box (le hx) i,
    fun k x hx => s.mem_box.mpr ⟨h hx,fun i => k i x hx⟩⟩

theorem box_le_box_iff' : s.box U ≤ s.box V ↔ ∀ i, U i ⊓ (s.part i).full ≤ V i := by
  rw [le_box_iff s (s.box_le_full U)]
  simp only [map_pr_box']

theorem box_le_box_iff (h : ∀ i, U i ≤ (s.part i).full) :
    s.box U ≤ s.box V ↔ ∀ i, U i ≤ V i := by
  rw [le_box_iff s (s.box_le_full U)]
  simp only [map_pr_box s h]

theorem box_inj (hU : ∀ i, U i ≤ (s.part i).full) (hV : ∀ i, V i ≤ (s.part i).full) :
    s.box U = s.box V ↔ ∀ i, U i = V i := by
  rw [le_antisymm_iff, box_le_box_iff s hU, box_le_box_iff s hV, ← forall_and]
  exact forall_congr' fun _ => le_antisymm_iff.symm

@[simp] theorem box_bot : s.box (fun _ => ⊥) = ⊥ :=
  bot_unique (s.box_le_iff.mpr fun _ => (map_bot _).le)

@[simp] theorem box_full : s.box (fun i => (s.part i).full) = s.total.full :=
  le_antisymm (s.box_le_full _) fun x hx =>
    s.mem_box.mpr ⟨hx,fun i => s.pr_mem i x⟩

theorem box_inf (U V : ι → C.Cut) : s.box (fun i => U i ⊓ V i) = s.box U ⊓ s.box V :=
  Cut.ext fun x => by
    simp only [mem_box, mem_inf, forall_and]
    exact ⟨fun h => ⟨⟨h.1,h.2.1⟩,h.1,h.2.2⟩,fun h => ⟨h.1.1,h.1.2,h.2.2⟩⟩

theorem box_sup (U V : ι → C.Cut) : s.box (fun i => U i ⊔ V i) = s.box U ⊔ s.box V :=
  eq_of_forall_ge_iff fun W => by simp only [box_le_iff, map_sup, sup_le_iff, forall_and]

theorem box_finset_sup (d : Finset κ) (U : κ → ι → C.Cut) :
    s.box (fun i => d.sup fun k => U k i) = d.sup fun k => s.box (U k) := by
  induction d using Finset.induction_on with
  | empty => simp
  | insert _ _ _ ih => rw [Finset.sup_insert, ← ih, ← box_sup]; simp only [Finset.sup_insert]

theorem box_inf_full (U : ι → C.Cut) : s.box (fun i => U i ⊓ (s.part i).full) = s.box U := by
  rw [box_inf, box_full, inf_eq_left.mpr (s.box_le_full U)]

theorem box_single [DecidableEq ι] (i : ι) (W : C.Cut) :
    s.box (fun j => if j = i then W else ⊥) = (s.inc i).map W := by
  apply le_antisymm
  · refine s.box_le_iff.mpr fun j => ?_
    split
    · subst j; exact le_rfl
    · rw [map_bot]; exact bot_le
  · simpa only [ite_true] using s.map_inc_le_box (fun j => if j = i then W else ⊥) i

theorem reindex_box [Finite κ] (e : κ ≃ ι) (U : ι → C.Cut) :
    (s.reindex e).box (fun i => U (e i)) = s.box U :=
  eq_of_forall_ge_iff fun W => by
    simp only [box_le_iff, reindex_inc]
    symm; exact e.surjective.forall


theorem map_diag_box (hf : ∀ i, (f i).On (s.part i) (t.part i)) (U : ι → C.Cut) :
    (s.diag t f).map (s.box U) = t.box fun i => (f i).map (U i) :=
  eq_of_forall_ge_iff fun W => by
    simp only [map_box_le_iff, diag_inc s t hf, map_comp, box_le_iff]

theorem comap_diag_box (hf : ∀ i, (f i).On (s.part i) (t.part i)) (V : ι → C.Cut) :
    (s.diag t f).comap (t.box V) = s.box fun i => (f i).comap (V i) :=
  Cut.ext fun x => by
    simp only [mem_comap, mem_box, src_diag, pr_diag_apply s t hf]
    apply and_congr_right
    intro _
    rw [and_iff_right ((s.diag_on t f).apply_mem x)]
    exact forall_congr' fun i =>
      (and_iff_right (show s.pr i x ∈ (f i).src.full from (hf i).src ▸ s.pr_mem i x)).symm

theorem im_diag (hf : ∀ i, (f i).On (s.part i) (t.part i)) :
    (s.diag t f).im = t.box fun i => (f i).im := by
  rw [im, src_diag, ← s.box_full, map_diag_box s t hf]
  exact congrArg t.box (funext fun i => map_full (hf i).src)

theorem ker_diag (hf : ∀ i, (f i).On (s.part i) (t.part i)) :
    (s.diag t f).ker = s.box fun i => (f i).ker := by
  rw [ker, ← t.box_bot, comap_diag_box s t hf]; rfl

theorem mono_diag_iff (hf : ∀ i, (f i).On (s.part i) (t.part i)) :
    (s.diag t f).Mono ↔ ∀ i, (f i).Mono := by
  rw [Mono, ker_diag s t hf, ← s.box_bot]
  exact s.box_inj (fun i => (hf i).src ▸ (f i).ker_le_full) (fun _ => bot_le)

theorem epi_diag_iff (hf : ∀ i, (f i).On (s.part i) (t.part i)) :
    (s.diag t f).Epi ↔ ∀ i, (f i).Epi := by
  rw [Epi, im_diag s t hf, tgt_diag, ← t.box_full]
  refine (t.box_inj (fun i => (hf i).tgt ▸ (f i).im_le_full) (fun _ => le_rfl)).trans ?_
  exact forall_congr' fun i => by rw [Epi, (hf i).tgt]

theorem iso_diag_iff (hf : ∀ i, (f i).On (s.part i) (t.part i)) :
    (s.diag t f).Iso ↔ ∀ i, (f i).Iso := by
  rw [Iso, mono_diag_iff s t hf, epi_diag_iff s t hf, ← forall_and]; rfl

theorem exact_diag_iff (hf : ∀ i, (f i).On (s.part i) (t.part i))
    (hg : ∀ i, (g i).On (t.part i) (u.part i)) :
    Exact (s.diag t f) (t.diag u g) ↔ ∀ i, Exact (f i) (g i) := by
  have aux {a b : C.Arr} (h : a.tgt = b.src) : Exact a b ↔ a.im = b.ker :=
    ⟨Exact.eq,fun e => ⟨h,e⟩⟩
  rw [aux (by rfl), im_diag s t hf, ker_diag t u hg]
  refine (t.box_inj (fun i => (hf i).tgt ▸ (f i).im_le_full)
    (fun i => (hg i).src ▸ (g i).ker_le_full)).trans ?_
  exact forall_congr' fun i => (aux ((hf i).tgt.trans (hg i).src.symm)).symm

theorem shortExact_diag_iff (hf : ∀ i, (f i).On (s.part i) (t.part i))
    (hg : ∀ i, (g i).On (t.part i) (u.part i)) :
    ShortExact (s.diag t f) (t.diag u g) ↔ ∀ i, ShortExact (f i) (g i) := by
  have aux {a b : C.Arr} : ShortExact a b ↔ Exact a b ∧ a.Mono ∧ b.Epi :=
    ⟨fun h => ⟨h.toExact,h.mono,h.epi⟩,fun h => ⟨h.1,h.2.1,h.2.2⟩⟩
  simp only [aux, forall_and, mono_diag_iff s t hf, epi_diag_iff t u hg,
    exact_diag_iff s t u hf hg]

theorem iso_compare (h : s.part = t.part) : (s.compare t).Iso := by
  rw [compare, iso_diag_iff]
  · exact fun _ => iso_id _
  · intro i
    rw [h]
    exact ⟨rfl, rfl⟩

theorem map_compare_box (h : s.part = t.part) (U : ι → C.Cut) :
    (s.compare t).map (s.box U) = t.box U :=
  eq_of_forall_ge_iff fun W => by simp only [map_box_le_iff, compare_inc s t h, box_le_iff]

theorem comap_compare_box (h : s.part = t.part) (U : ι → C.Cut) :
    (s.compare t).comap (t.box U) = s.box U := by
  rw [← map_compare_box s t h]
  exact (s.iso_compare t h).mono.comap_map (s.box_le_full U)


theorem map_desc_box_le_iff (hf : ∀ i, (f i).On (s.part i) (X)) :
    (s.desc X f).map (s.box U) ≤ W ↔ ∀ i, (f i).map (U i) ≤ W := by
  simp only [map_box_le_iff, desc_inc s hf]

theorem map_lift_le_box_iff (hf : ∀ i, (f i).On (X) (s.part i)) :
    (s.lift X f).map W ≤ s.box U ↔ ∀ i, (f i).map W ≤ U i := by
  rw [le_box_iff s (map_le_full _ _)]
  simp only [← map_comp, pr_lift s hf]

theorem map_box_le_box_iff [Finite κ] (v : C.Stack κ) {V : κ → C.Cut} (ha : a.tgt = v.total) :
    a.map (s.box U) ≤ v.box V ↔ ∀ j i, ((v.pr j).comp ((a).comp (s.inc i))).map (U i) ≤ V j := by
  rw [le_box_iff v (ha ▸ map_le_full _ _)]
  simp only [← map_comp, map_box_le_iff, comp_assoc]

end

theorem map_box [Fintype ι] (s : C.Stack ι) (a : C.Arr) (U : ι → C.Cut) :
    a.map (s.box U) = Finset.univ.sup fun i => ((a).comp (s.inc i)).map (U i) := by
  simp only [box_eq, map_finset_sup, map_comp]

theorem map_desc_box [Fintype ι] (s : C.Stack ι) {X : C.Ob} {f : ι → C.Arr}
    (hf : ∀ i, (f i).On (s.part i) (X)) (U : ι → C.Cut) :
    (s.desc X f).map (s.box U) = Finset.univ.sup fun i => (f i).map (U i) := by
  simp only [map_box, desc_inc s hf]

theorem im_desc [Fintype ι] (s : C.Stack ι) {X : C.Ob} {f : ι → C.Arr}
    (hf : ∀ i, (f i).On (s.part i) (X)) :
    (s.desc X f).im = Finset.univ.sup fun i => (f i).im := by
  rw [im, src_desc, ← s.box_full, map_desc_box s hf]
  exact congrArg (Finset.sup Finset.univ) (funext fun i => map_full (hf i).src)

end Stack

end

section
variable {C : Sheet} {ι κ : Type*}

namespace Arr

/-- Elementwise formula for the copair (for arrows with arbitrary target). -/
theorem copair_apply' (f g : C.Arr) (z : C.El) :
    (f.copair g).run z =
      f.run ((f.src.fst g.src).run z) + f.tgt.id.run (g.run ((f.src.snd g.src).run z)) :=
  congrArg (fun t => f.run ((f.src.fst g.src).run z) + f.tgt.id.run (g.run t))
    (Arr.apply_id (f := f.src.snd g.src) rfl z)

theorem copair_apply {f g : C.Arr} (h : f.tgt = g.tgt) (z : C.El) :
    (f.copair g).run z = f.run ((f.src.fst g.src).run z) + g.run ((f.src.snd g.src).run z) := by
  rw [copair_apply']
  rw [h, Arr.id_apply_apply (f := g) (X := g.tgt) rfl]

theorem plus_eq_pair (f g : C.Arr) :
    f.plus g = (f.comp (f.src.fst g.src)).pair (g.comp (f.src.snd g.src)) := rfl

theorem On.pair {f g : C.Arr} {X Y Z : C.Ob} (hf : f.On X Y) (hg : g.On X Z) :
    (f.pair g).On X (Y.plus Z) := by
  refine ⟨hf.src, ?_⟩
  show f.tgt.plus g.tgt = Y.plus Z
  rw [hf.tgt, hg.tgt]

theorem On.copair {f g : C.Arr} {X Y Z : C.Ob} (hf : f.On X Z) (hg : g.On Y Z) :
    (f.copair g).On (X.plus Y) Z := by
  refine ⟨?_, hf.tgt⟩
  show f.src.plus g.src = X.plus Y
  rw [hf.src, hg.src]

theorem On.pair_apply {f g : C.Arr} {X Y Z : C.Ob}
    (hf : f.On X Y) (hg : g.On X Z) (x : C.El) :
    (f.pair g).run x = Y.zip Z (f.run x) (g.run x) := by
  rw [Arr.pair_apply (hf.src.trans hg.src.symm)]
  rw [hf.tgt, hg.tgt]

end Arr


open Ob Arr Cut
namespace Stack


def zero (C : Sheet) : C.Stack Empty :=
  (nil C).reindex (Equiv.equivOfIsEmpty _ _)

@[simp] theorem zero_total : (zero C).total = 0 := rfl

def unique (ι : Type*) [Unique ι] (X : C.Ob) : C.Stack ι :=
  let := Fintype.ofFinite ι
  ofElem (fun _ => X) X (fun _ => X.id) (fun _ => X.id)
    (fun _ => ⟨rfl,rfl⟩) (fun _ => ⟨rfl,rfl⟩)
    (fun i j x => by rw [Subsingleton.elim i j, ite_eq_left rfl]; exact Ob.id_apply (X.id_mem x))
    (fun x => by rw [Finset.univ_unique, Finset.sum_singleton]; exact Ob.id_apply (X.id_mem x))

def single (X : C.Ob) : C.Stack Unit := unique Unit X

section

variable [Unique ι] (X : C.Ob)

@[simp] theorem unique_total : (unique ι X).total = X := rfl
@[simp] theorem unique_part : (unique ι X).part = fun _ => X := rfl
@[simp] theorem unique_inc : (unique ι X).inc = fun _ => X.id := rfl
@[simp] theorem unique_pr : (unique ι X).pr = fun _ => X.id := rfl

theorem unique_box (U : ι → C.Cut) : (unique ι X).box U = U default ⊓ X.full := by
  let := Fintype.ofFinite ι
  simp [box_eq, Finset.univ_unique, map_id]

@[simp] theorem single_total : (single X).total = X := rfl
@[simp] theorem single_part : (single X).part = fun _ => X := rfl
@[simp] theorem single_inc : (single X).inc = fun _ => X.id := rfl
@[simp] theorem single_pr : (single X).pr = fun _ => X.id := rfl

theorem single_box (U : Unit → C.Cut) : (single X).box U = U () ⊓ X.full :=
  unique_box ..

end


section
variable (X Y : C.Ob)

def pair (X Y : C.Ob) : C.Stack Bool :=
  ofElem (fun b => cond b Y X) ((X).plus (Y))
    (fun b => cond b (X.inr Y) (X.inl Y)) (fun b => cond b (X.snd Y) (X.fst Y))
    (fun b => by cases b <;> exact ⟨rfl,rfl⟩)
    (fun b => by cases b <;> exact ⟨rfl,rfl⟩)
    (fun b c x => by cases b <;> cases c <;> simp)
    (fun x => by
      rw [Fintype.sum_bool, add_comm]
      exact C.pair_fst_snd X Y x)

@[simp] theorem pair_total : (pair X Y).total = (X).plus (Y) := rfl
@[simp] theorem pair_part : (pair X Y).part = fun b => cond b Y X := rfl
@[simp] theorem pair_inc : (pair X Y).inc = fun b => cond b (X.inr Y) (X.inl Y) := rfl
@[simp] theorem pair_pr : (pair X Y).pr = fun b => cond b (X.snd Y) (X.fst Y) := rfl

theorem pair_pack (x : Bool → C.El) :
    (pair X Y).pack x = X.zip Y (x false) (x true) := by
  rw [pack_eq, Fintype.sum_bool, add_comm]; rfl

theorem pair_box (U : Bool → C.Cut) :
    (pair X Y).box U = X.box Y (U false) (U true) :=
  eq_of_forall_ge_iff fun W => by
    rw [box_le_iff, Ob.box, sup_le_iff, Bool.forall_bool]; rfl

theorem pair_lift {Z : C.Ob} {f : Bool → C.Arr}
    (hf : ∀ i, (f i).On (Z) ((pair X Y).part i)) :
    (pair X Y).lift Z f = (f false).pair (f true) := by
  refine (lift_on ..).ext ((hf false).pair (hf true)) fun x _ => ?_
  rw [lift_apply _ hf, pair_pack]
  exact (Arr.On.pair_apply (hf false) (hf true) x).symm

theorem pair_desc {Z : C.Ob} {f : Bool → C.Arr}
    (hf : ∀ i, (f i).On ((pair X Y).part i) (Z)) :
    (pair X Y).desc Z f = (f false).copair (f true) := by
  refine (desc_on ..).ext ((hf false).copair (hf true)) fun x _ => ?_
  rw [desc_apply _ hf, Fintype.sum_bool, add_comm,
    copair_apply ((hf false).tgt.trans (hf true).tgt.symm), (hf false).src, (hf true).src]
  rfl

theorem pair_diag (X' Y' : C.Ob) {f : Bool → C.Arr}
    (hf : ∀ i, (f i).On ((pair X Y).part i) ((pair X' Y').part i)) :
    (pair X Y).diag (pair X' Y') f = (f false).plus (f true) := by
  rw [diag_eq_lift, pair_lift, plus_eq_pair, (hf false).src, (hf true).src]
  · rfl
  exact fun i => (hf i).comp ((pair X Y).pr_on i)

end


variable [Finite ι] [Finite κ] (s : C.Stack ι) (t : C.Stack κ)

def plus : C.Stack (ι ⊕ κ) :=
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  ofElem (Sum.elim s.part t.part) ((s.total).plus (t.total))
    (Sum.elim (fun i => (s.total.inl t.total).comp (s.inc i))
      (fun j => (s.total.inr t.total).comp (t.inc j)))
    (Sum.elim (fun i => (s.pr i).comp (s.total.fst t.total))
      (fun j => (t.pr j).comp (s.total.snd t.total)))
    (fun i => by
      cases i with
      | inl i => exact ⟨s.src_inc i, rfl⟩
      | inr j => exact ⟨t.src_inc j, rfl⟩)
    (fun i => by
      cases i with
      | inl i => exact ⟨rfl, s.tgt_pr i⟩
      | inr j => exact ⟨rfl, t.tgt_pr j⟩)
    (fun i j x => by
      cases i with
      | inl i =>
        cases j with
        | inl j =>
          simp only [Sum.elim_inl, Sum.inl.injEq]
          change s.pr i (s.total.fst t.total (s.total.inl t.total (s.inc j x))) =
            if i = j then (s.part i).id x else 0
          rw [Ob.fst_inl_apply, Ob.id_apply (s.inc_mem j x), s.pr_inc_apply]
        | inr j =>
          simp only [Sum.elim_inl, Sum.elim_inr, Sum.inl_ne_inr]
          change s.pr i (s.total.fst t.total (s.total.inr t.total (t.inc j x))) = 0
          rw [Ob.fst_inr_apply]
          exact map_zero (s.pr i).run
      | inr i =>
        cases j with
        | inl j =>
          simp only [Sum.elim_inr, Sum.elim_inl, Sum.inr_ne_inl]
          change t.pr i (s.total.snd t.total (s.total.inl t.total (s.inc j x))) = 0
          rw [Ob.snd_inl_apply]
          exact map_zero (t.pr i).run
        | inr j =>
          simp only [Sum.elim_inr, Sum.inr.injEq]
          change t.pr i (s.total.snd t.total (s.total.inr t.total (t.inc j x))) =
            if i = j then (t.part i).id x else 0
          rw [Ob.snd_inr_apply, Ob.id_apply (t.inc_mem j x), t.pr_inc_apply])
    (fun x => by
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
      change (∑ i, (s.total.inl t.total).run ((s.inc i).run ((s.pr i).run ((s.total.fst t.total).run x)))) +
          (∑ i, (s.total.inr t.total).run ((t.inc i).run ((t.pr i).run ((s.total.snd t.total).run x)))) = _
      rw [← map_sum, sum_inc_pr_apply, ← map_sum, sum_inc_pr_apply]
      change (s.total.inl t.total).run (s.total.id.run ((s.total.fst t.total).run x)) +
          (s.total.inr t.total).run (t.total.id.run ((s.total.snd t.total).run x)) = _
      rw [Ob.id_apply (Ob.fst_mem x), Ob.id_apply (Ob.snd_mem x)]
      exact C.pair_fst_snd s.total t.total x)

@[simp] theorem plus_total : (s.plus t).total = (s.total).plus (t.total) := rfl
@[simp] theorem plus_part : (s.plus t).part = Sum.elim s.part t.part := rfl
@[simp] theorem plus_inc :
    (s.plus t).inc = Sum.elim (fun i => (s.total.inl t.total).comp (s.inc i))
      (fun j => (s.total.inr t.total).comp (t.inc j)) := rfl

@[simp] theorem plus_pr :
    (s.plus t).pr = Sum.elim (fun i => (s.pr i).comp (s.total.fst t.total))
      (fun j => (t.pr j).comp (s.total.snd t.total)) := rfl

theorem plus_pack (x : ι ⊕ κ → C.El) :
    (s.plus t).pack x =
      s.total.zip t.total (s.pack fun i => x (.inl i)) (t.pack fun j => x (.inr j)) := by
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  rw [pack_eq, Fintype.sum_sum_type, zip, pack_eq, pack_eq, map_sum, map_sum]
  rfl

theorem plus_box (U : ι ⊕ κ → C.Cut) :
    (s.plus t).box U =
      s.total.box t.total (s.box fun i => U (.inl i)) (t.box fun j => U (.inr j)) :=
  eq_of_forall_ge_iff fun W => by
    rw [box_le_iff, Ob.box, sup_le_iff, map_box_le_iff, map_box_le_iff, Sum.forall]; rfl

theorem plus_lift (X : C.Ob) (f : ι ⊕ κ → C.Arr) :
    (s.plus t).lift X f =
      (s.lift X fun i => f (.inl i)).pair (t.lift X fun j => f (.inr j)) :=
  Arr.ext rfl rfl fun x => by
    rw [pair_apply (by rfl), lift_apply', plus_pack, lift_apply', lift_apply']
    rfl

theorem plus_desc (Y : C.Ob) (f : ι ⊕ κ → C.Arr) :
    (s.plus t).desc Y f =
      (s.desc Y fun i => f (.inl i)).copair (t.desc Y fun j => f (.inr j)) :=
  Arr.ext rfl rfl fun x => by
    let := Fintype.ofFinite ι
    let := Fintype.ofFinite κ
    rw [copair_apply (by rfl), desc_apply', Fintype.sum_sum_type, desc_apply', desc_apply']
    rfl

theorem plus_diag (s' : C.Stack ι) (t' : C.Stack κ) (f : ι ⊕ κ → C.Arr) :
    (s.plus t).diag (s'.plus t') f =
      ((s.diag s' fun i => f (.inl i))).plus ((t.diag t' fun j => f (.inr j))) :=
  Arr.ext rfl rfl fun x => by
    rw [plus_apply, diag_apply, plus_pack, diag_apply, diag_apply]
    rfl

end Stack

end

section
variable {C : Sheet} {ι κ : Type*}

namespace Stack

variable [Finite ι] [Finite κ] (s t : C.Stack ι) {f : ι → C.Arr}

theorem mono_diag (hf : ∀ i, (f i).On (s.part i) (t.part i))
    (hm : ∀ i, (f i).Mono) : (s.diag t f).Mono :=
  (s.mono_diag_iff t hf).mpr hm
theorem epi_diag (hf : ∀ i, (f i).On (s.part i) (t.part i))
    (hm : ∀ i, (f i).Epi) : (s.diag t f).Epi :=
  (s.epi_diag_iff t hf).mpr hm
theorem iso_diag (hf : ∀ i, (f i).On (s.part i) (t.part i))
    (hm : ∀ i, (f i).Iso) : (s.diag t f).Iso :=
  (s.iso_diag_iff t hf).mpr hm
theorem stack_part_apply (X : ι → C.Ob) (i : ι) : (stack X).part i = X i := rfl
theorem reindex_part_apply (e : κ ≃ ι) (i : κ) :
    (s.reindex e).part i = s.part (e i) := rfl
theorem single_part_apply (X : C.Ob) (i : Unit) : (single X).part i = X := rfl
theorem pair_part_left (X Y : C.Ob) : (pair X Y).part false = X := rfl
theorem pair_part_right (X Y : C.Ob) : (pair X Y).part true = Y := rfl
theorem plus_part_left (v : C.Stack κ) (i : ι) :
    (s.plus v).part (.inl i) = s.part i := rfl
theorem plus_part_right (v : C.Stack κ) (j : κ) :
    (s.plus v).part (.inr j) = v.part j := rfl

end Stack

end

end Conjectures.Bsd.SeedC03.Sheet
