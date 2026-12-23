import Mathlib
import Conjectures.Bsd.ClosureExportRadcomCatStackA

/-!
BSD desk CatStackB: Cat.Direct.Basic / Cat.Direct.Stack / Cat.Direct.Length,
Cat.Stack.Mat and Cat.Stack.Length, on top of the C06Ext13 chain and
CatStackA (Cat.Wt + Cat.Stack Sum/Canon/Basic/Box/Plus/Wt).

This file starts with Cat.Direct.Basic (direct decompositions of cuts).
-/

noncomputable section

namespace Conjectures.Bsd

/-- Carrier: j * (-1) = -j in the quaternions. -/
theorem ClosureExportRadcomCatStackB :
    (⟨0, 0, 1, 0⟩ : Quaternion ℝ) * (-1) = -⟨0, 0, 1, 0⟩ := by
  ext <;> simp

end Conjectures.Bsd

/-! ## Root-namespace direct-sum lemmas (from Cat/Direct/Basic.lean) -/

lemma Disjoint.sup_inf_sup {L : Type*} [Lattice L] [OrderBot L] [IsModularLattice L]
    {x y a b c d : L} (h : Disjoint x y)
    (ha : a ≤ x) (hb : b ≤ y) (hc : c ≤ x) (hd : d ≤ y) :
    (a ⊔ b) ⊓ (c ⊔ d) = a ⊓ c ⊔ b ⊓ d := by
  have cyl {a b : L} (ha : a ≤ x) (hb : b ≤ y) :
      (a ⊔ y) ⊓ (b ⊔ x) = a ⊔ b := by
    rw [sup_inf_assoc_of_le y (ha.trans le_sup_right), inf_comm y,
      sup_inf_assoc_of_le x hb, h.eq_bot, sup_bot_eq]
  have meet {x y a c : L} (h : Disjoint x y) (ha : a ≤ x) (hc : c ≤ x) :
      (a ⊔ y) ⊓ (c ⊔ y) = a ⊓ c ⊔ y := by
    have hit : (a ⊔ y) ⊓ x = a := by
      rw [sup_inf_assoc_of_le _ ha, h.symm.eq_bot, sup_bot_eq]
    rw [← inf_sup_assoc_of_le c le_sup_right]
    congr 1
    rw [← inf_eq_right.mpr hc, ← inf_assoc, hit, inf_eq_right.mpr hc]
  rw [← cyl ha hb, ← cyl hc hd, inf_inf_inf_comm,
    meet h ha hc, meet h.symm hb hd, cyl (inf_le_left.trans ha) (inf_le_left.trans hb)]

lemma Finset.SupIndep.sup_inf_sup {ι L : Type*} [Lattice L] [OrderBot L] [IsModularLattice L]
    {s : Finset ι} {U A B : ι → L} (h : s.SupIndep U)
    (ha : ∀ i ∈ s, A i ≤ U i) (hb : ∀ i ∈ s, B i ≤ U i) :
    s.sup A ⊓ s.sup B = s.sup (fun i => A i ⊓ B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have ha' i hi := ha i (Finset.mem_insert_of_mem hi)
    have hb' i hi := hb i (Finset.mem_insert_of_mem hi)
    have hd := h (Finset.subset_insert ..) (Finset.mem_insert_self ..) hi
    rw [Finset.sup_insert, Finset.sup_insert, Finset.sup_insert,
      ← ih (h.subset (Finset.subset_insert ..)) ha' hb']
    exact hd.sup_inf_sup (ha i (Finset.mem_insert_self ..)) (Finset.sup_mono_fun ha')
      (hb i (Finset.mem_insert_self ..)) (Finset.sup_mono_fun hb')

lemma Finset.SupIndep.sup_inf_component {ι L : Type*} [Lattice L] [OrderBot L] [IsModularLattice L]
    {s : Finset ι} {U A : ι → L} (h : s.SupIndep U)
    (ha : ∀ i ∈ s, A i ≤ U i) {i : ι} (hi : i ∈ s) :
    s.sup A ⊓ U i = A i := by
  classical
  rw [← Finset.insert_erase hi, Finset.sup_insert, sup_inf_assoc_of_le _ (ha i hi)]
  have hd := (h (Finset.erase_subset i s) hi (Finset.notMem_erase _ _)).symm.mono_left
    (Finset.sup_mono_fun (fun j hj => ha j (Finset.mem_of_mem_erase hj)))
  rw [hd.eq_bot, sup_bot_eq]

lemma Finset.SupIndep.sup_inf_sub_sum {ι L : Type*} [Lattice L] [OrderBot L] [IsModularLattice L]
    {s : Finset ι} {U A : ι → L} (h : s.SupIndep U)
    (ha : ∀ i ∈ s, A i ≤ U i) {t : Finset ι} (ht : t ⊆ s) :
    s.sup A ⊓ t.sup U = t.sup A := by
  classical
  have ha' i hi := ha i (ht hi)
  have hd := (h.disjoint_sup_sup Finset.sdiff_subset ht Finset.sdiff_disjoint).mono_left
    (Finset.sup_mono_fun (fun j hj => ha j (Finset.sdiff_subset hj)))
  rw [← Finset.union_sdiff_of_subset ht, Finset.sup_union,
    sup_inf_assoc_of_le _ (Finset.sup_mono_fun ha'), hd.eq_bot, sup_bot_eq]

lemma Finset.SupIndep.sup_le_sup_iff {ι L : Type*} [Lattice L] [OrderBot L] [IsModularLattice L]
    {s : Finset ι} {U A B : ι → L} (h : s.SupIndep U)
    (ha : ∀ i ∈ s, A i ≤ U i) (hb : ∀ i ∈ s, B i ≤ U i) :
    s.sup A ≤ s.sup B ↔ ∀ i ∈ s, A i ≤ B i := by
  refine ⟨fun hh i hi => ?_, fun hh => Finset.sup_mono_fun hh⟩
  rw [← h.sup_inf_component ha hi, ← h.sup_inf_component hb hi]
  exact inf_le_inf_right _ hh

lemma Finset.SupIndep.sup_eq_sup_iff {ι L : Type*} [Lattice L] [OrderBot L] [IsModularLattice L]
    {s : Finset ι} {U A B : ι → L} (h : s.SupIndep U)
    (ha : ∀ i ∈ s, A i ≤ U i) (hb : ∀ i ∈ s, B i ≤ U i) :
    s.sup A = s.sup B ↔ ∀ i ∈ s, A i = B i := by
  refine ⟨fun hh i hi => ?_, fun hh => Finset.sup_congr rfl hh⟩
  rw [← h.sup_inf_component ha hi, ← h.sup_inf_component hb hi, hh]

lemma Finset.map_sup_below {ι L M : Type*} [Lattice L] [OrderBot L] [Lattice M] [OrderBot M]
    {s : Finset ι} (U : ι → L) {x : L} (f : L → M)
    (hf0 : f ⊥ = ⊥)
    (hf : ∀ a b, a ≤ x → b ≤ x → f (a ⊔ b) = f a ⊔ f b)
    (hx : s.sup U ≤ x) :
    f (s.sup U) = s.sup (fun i => f (U i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hf0
  | @insert i s _ ih =>
    rw [Finset.sup_insert] at hx
    obtain ⟨hi, hs⟩ := sup_le_iff.mp hx
    rw [Finset.sup_insert, hf _ _ hi hs, ih hs, Finset.sup_insert]

lemma Finset.SupIndep.map_below {ι L M : Type*} [Lattice L] [OrderBot L] [Lattice M] [OrderBot M]
    {s : Finset ι} {U : ι → L} (h : s.SupIndep U)
    {x : L} (f : L → M) (hx : s.sup U ≤ x)
    (hf0 : f ⊥ = ⊥)
    (hsup : ∀ a b, a ≤ x → b ≤ x → f (a ⊔ b) = f a ⊔ f b)
    (hinf : ∀ a b, a ≤ x → b ≤ x → f (a ⊓ b) = f a ⊓ f b) :
    s.SupIndep (fun i => f (U i)) := by
  intro t ht i hi hn
  have ht' := (Finset.sup_mono ht).trans hx
  rw [← Finset.map_sup_below U f hf0 hsup ht', disjoint_iff,
    ← hinf _ _ ((Finset.le_sup hi).trans hx) ht', (h ht hi hn).eq_bot, hf0]

/-! ## Direct decompositions of cuts -/

namespace Conjectures.Bsd.SeedC03.Sheet

open Finset (univ)

variable {C : Sheet} {ι : Type*} [Fintype ι]

/-- U decomposes X: a direct sum of cuts. -/
structure Direct (X : C.Ob) (U : ι → C.Cut) : Prop where
  indep : Finset.univ.SupIndep U
  sup_eq : Finset.univ.sup U = X.full

namespace Direct

variable {X : C.Ob} {U : ι → C.Cut}

lemma le (h : Direct X U) (i : ι) : U i ≤ X.full :=
  (Finset.le_sup (Finset.mem_univ i)).trans_eq h.sup_eq

lemma reindex {κ : Type*} [Fintype κ] (h : Direct X U) (e : κ ≃ ι) :
    Direct X (fun i => U (e i)) := by
  constructor
  · apply (Finset.supIndep_map (f := U) (g := e.toEmbedding)).mp
    rw [Finset.map_univ_equiv]
    exact h.indep
  · change Finset.univ.sup (U ∘ ⇑e.toEmbedding) = _
    rw [← Finset.sup_map, Finset.map_univ_equiv, h.sup_eq]

lemma transport {D : Sheet} (h : Direct X U) {Y : D.Ob} (f : C.Cut → D.Cut)
    (hf0 : f ⊥ = ⊥) (hf : f X.full = Y.full)
    (hsup : ∀ a b, a ≤ X.full → b ≤ X.full → f (a ⊔ b) = f a ⊔ f b)
    (hinf : ∀ a b, a ≤ X.full → b ≤ X.full → f (a ⊓ b) = f a ⊓ f b) :
    Direct Y (fun i => f (U i)) :=
  ⟨h.indep.map_below f h.sup_eq.le hf0 hsup hinf, by
    rw [← Finset.map_sup_below U f hf0 hsup h.sup_eq.le, h.sup_eq, hf]⟩

variable {A B : ι → C.Cut}

theorem indep_sub (h : Direct X U) (ha : ∀ i, A i ≤ U i) :
    Finset.univ.SupIndep A :=
  h.indep.mono fun i _ => ha i

theorem sup_inf_sup (h : Direct X U) (ha : ∀ i, A i ≤ U i) (hb : ∀ i, B i ≤ U i) :
    Finset.univ.sup A ⊓ Finset.univ.sup B = Finset.univ.sup (fun i => A i ⊓ B i) :=
  h.indep.sup_inf_sup (fun i _ => ha i) (fun i _ => hb i)

theorem sup_inf (h : Direct X U) (ha : ∀ i, A i ≤ U i) (i : ι) :
    Finset.univ.sup A ⊓ U i = A i :=
  h.indep.sup_inf_component (fun j _ => ha j) (Finset.mem_univ i)

theorem sup_le_iff (h : Direct X U) (ha : ∀ i, A i ≤ U i) (hb : ∀ i, B i ≤ U i) :
    Finset.univ.sup A ≤ Finset.univ.sup B ↔ ∀ i, A i ≤ B i := by
  simp only [h.indep.sup_le_sup_iff (fun i _ => ha i) (fun i _ => hb i),
    Finset.mem_univ, forall_const]

end Direct

end Conjectures.Bsd.SeedC03.Sheet

/-! ## Length characterizations of direct sums (from Cat/Direct/Length.lean) -/

section RootLength

open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Finset (univ)

variable {ι L : Type*} [Lattice L] [OrderBot L]
variable {s : Finset ι} {U : ι → L}

lemma Finset.SupIndep.val_below (h : s.SupIndep U) {x : L}
    (v : L → ℝ) (hx : s.sup U ≤ x) (h0 : v ⊥ = 0)
    (hval : ∀ a b, a ≤ x → b ≤ x → v (a ⊓ b) + v (a ⊔ b) = v a + v b) :
    v (s.sup U) = ∑ i ∈ s, v (U i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h0]
  | @insert i s hi ih =>
    rw [Finset.sup_insert, sup_le_iff] at hx
    rw [Finset.sup_insert, Finset.sum_insert hi, ← ih (h.subset (Finset.subset_insert ..)) hx.2,
      ← hval _ _ hx.1 hx.2, (h (Finset.subset_insert ..) (Finset.mem_insert_self ..) hi).eq_bot,
      h0, zero_add]

lemma Finset.val_sup_le_below {x : L}
    (v : L → ℝ) (hx : s.sup U ≤ x) (h0 : v ⊥ = 0)
    (hval : ∀ a b, a ≤ x → b ≤ x → v (a ⊓ b) + v (a ⊔ b) = v a + v b)
    (hnn : ∀ a, a ≤ x → 0 ≤ v a) :
    v (s.sup U) ≤ ∑ i ∈ s, v (U i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h0]
  | @insert i s hi ih =>
    rw [Finset.sup_insert, sup_le_iff] at hx
    rw [Finset.sup_insert, Finset.sum_insert hi]
    refine (le_add_of_nonneg_left (hnn (_ ⊓ s.sup U) (inf_le_left.trans hx.1))).trans ?_
    rw [hval _ _ hx.1 hx.2]
    gcongr
    exact ih hx.2

lemma Finset.supIndep_of_val_le_below {x : L}
    (v : L → ℝ) (hx : s.sup U ≤ x) (h0 : v ⊥ = 0)
    (hval : ∀ a b, a ≤ x → b ≤ x → v (a ⊓ b) + v (a ⊔ b) = v a + v b)
    (hpos : ∀ a, a ≤ x → a ≠ ⊥ → 0 < v a)
    (h : ∑ i ∈ s, v (U i) ≤ v (s.sup U)) :
    s.SupIndep U := by
  classical
  apply Finset.supIndep_iff_disjoint_erase.mpr
  intro i hi
  rw [← Finset.insert_erase hi, Finset.sup_insert, sup_le_iff] at hx
  rw [← Finset.insert_erase hi, Finset.sum_insert (Finset.notMem_erase _ _), Finset.sup_insert] at h
  rw [disjoint_iff]
  by_contra hn
  have hnn a (ha : a ≤ x) : 0 ≤ v a := by
    by_cases ha0 : a = ⊥
    · rw [ha0, h0]
    · exact (hpos _ ha ha0).le
  have k := hpos _ (inf_le_left.trans hx.1) hn
  have z := Finset.val_sup_le_below v hx.2 h0 hval hnn
  have bad := add_lt_add_left k (v (U i ⊔ (s.erase i).sup U))
  rw [zero_add, hval _ _ hx.1 hx.2] at bad
  exact (h.trans_lt bad).not_ge (add_le_add_right z _)

end RootLength

section RootLength2

open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Finset (univ)

variable {ι L : Type*} [ValLat L] [OrderBot L] {s : Finset ι} {U : ι → L}

lemma Finset.SupIndep.len_sup_of_bot (h : s.SupIndep U) (h0 : len (⊥ : L) = 0) :
    len (s.sup U) = ∑ i ∈ s, len (U i) :=
  h.val_below len le_rfl h0 (fun _ _ _ _ => len_val ..)

lemma Finset.len_sup_le_of_bot (h0 : len (⊥ : L) = 0) (s : Finset ι) (U : ι → L) :
    len (s.sup U) ≤ ∑ i ∈ s, len (U i) :=
  val_sup_le_below len le_rfl h0 (fun _ _ _ _ => len_val ..)
    (fun _ _ => h0.ge.trans (len_mono bot_le))

lemma Finset.supIndep_of_len_le_of_bot [Strict L] (h0 : len (⊥ : L) = 0)
    (h : ∑ i ∈ s, len (U i) ≤ len (s.sup U)) : s.SupIndep U :=
  supIndep_of_val_le_below len le_rfl h0 (fun _ _ _ _ => len_val ..)
    (fun _ _ ha => h0.ge.trans_lt (strictMono_len (bot_lt_iff_ne_bot.mpr ha))) h

end RootLength2

section RootLength3

open Conjectures.Bsd.SeedC03 (Sheet)
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Finset (univ)

variable {C : Sheet} {ι : Type*} {s : Finset ι} {U A B : ι → C.Cut}

lemma Finset.SupIndep.charge_sup (h : s.SupIndep U) (q : C.Charge) :
    q (s.sup U) = ∑ i ∈ s, q (U i) :=
  h.val_below q le_rfl q.zero (fun _ _ _ _ => q.val ..)

variable [C.Length]

lemma Finset.SupIndep.len_sup (h : s.SupIndep U) :
    len (s.sup U) = ∑ i ∈ s, len (U i) :=
  h.charge_sup (Length.charge C)

lemma Finset.SupIndep.gap_sup (h : s.SupIndep U)
    (ha : ∀ i ∈ s, A i ≤ U i) (hb : ∀ i ∈ s, B i ≤ U i) :
    gap (s.sup A) (s.sup B) = ∑ i ∈ s, gap (A i) (B i) := by
  have hab : s.SupIndep (fun i => A i ⊓ B i) :=
    h.mono (fun i hi => inf_le_left.trans (ha i hi))
  unfold gap
  rw [h.sup_inf_sup ha hb, (h.mono ha).len_sup, hab.len_sup, Finset.sum_sub_distrib]

lemma Finset.SupIndep.d1_sup (h : s.SupIndep U)
    (ha : ∀ i ∈ s, A i ≤ U i) (hb : ∀ i ∈ s, B i ≤ U i) :
    d1 (s.sup A) (s.sup B) = ∑ i ∈ s, d1 (A i) (B i) := by
  unfold d1
  rw [h.gap_sup ha hb, h.gap_sup hb ha, Finset.sum_add_distrib]

lemma Finset.len_sup_le (s : Finset ι) (U : ι → C.Cut) :
    len (s.sup U) ≤ ∑ i ∈ s, len (U i) :=
  Finset.len_sup_le_of_bot (Length.charge C).zero s U

lemma Finset.supIndep_of_len_le [C.Ranked]
    (h : ∑ i ∈ s, len (U i) ≤ len (s.sup U)) : s.SupIndep U :=
  Finset.supIndep_of_len_le_of_bot (Length.charge C).zero h

lemma Finset.supIndep_iff_len_sup [C.Ranked] :
    s.SupIndep U ↔ len (s.sup U) = ∑ i ∈ s, len (U i) :=
  ⟨fun h => h.len_sup, fun h => Finset.supIndep_of_len_le h.ge⟩

end RootLength3

namespace Conjectures.Bsd.SeedC03.Sheet

open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Finset (univ)

namespace Direct

variable {C : Sheet} {ι : Type*} [Fintype ι] {X : C.Ob} {U A B : ι → C.Cut}

lemma rk_eq [C.Length] (h : Direct X U) : X.rk = ∑ i, len (U i) := by
  rw [← h.indep.len_sup, h.sup_eq]
  rfl

lemma len_sup [C.Length] (h : Direct X U) (ha : ∀ i, A i ≤ U i) :
    len (univ.sup A) = ∑ i, len (A i) :=
  (h.indep_sub ha).len_sup

lemma gap_sup [C.Length] (h : Direct X U)
    (ha : ∀ i, A i ≤ U i) (hb : ∀ i, B i ≤ U i) :
    gap (univ.sup A) (univ.sup B) = ∑ i, gap (A i) (B i) :=
  h.indep.gap_sup (fun i _ => ha i) (fun i _ => hb i)

lemma d1_sup [C.Length] (h : Direct X U)
    (ha : ∀ i, A i ≤ U i) (hb : ∀ i, B i ≤ U i) :
    d1 (univ.sup A) (univ.sup B) = ∑ i, d1 (A i) (B i) :=
  h.indep.d1_sup (fun i _ => ha i) (fun i _ => hb i)

variable [C.Length] [C.Ranked]

/-- If spanning and sum-rank at most ambient rank, the sum is direct. -/
lemma of_sup (hs : univ.sup U = X.full) (hl : ∑ i, len (U i) ≤ X.rk) :
    Direct X U :=
  ⟨Finset.supIndep_of_len_le (by rw [hs]; exact hl), hs⟩

/-- If independent and sum-rank at least ambient rank, spanning. -/
lemma of_indep (hi : univ.SupIndep U) (ht : ∀ i, U i ≤ X.full)
    (hl : X.rk ≤ ∑ i, len (U i)) : Direct X U := by
  refine ⟨hi, ?_⟩
  rw [← hi.len_sup] at hl
  by_contra ne
  exact (strictMono_len ((Finset.sup_le (fun i _ => ht i)).lt_of_ne ne)).not_ge hl

end Direct

end Conjectures.Bsd.SeedC03.Sheet

/-! ## Recognizing stacks by direct decompositions (from Cat/Direct/Stack.lean) -/

section RootDirectStack

open Conjectures.Bsd.SeedC03 (Sheet)
open Conjectures.Bsd.SeedC03.Sheet
open Ob Arr Cut

lemma Finset.SupIndep.map_mono {C : Sheet} {ι : Type*} {f : C.Arr}
    {s : Finset ι} {U : ι → C.Cut}
    (h : s.SupIndep U) (hf : f.Mono) :
    s.SupIndep (fun i => f.map (U i)) :=
  h.map_below f.map le_rfl f.map_bot
    (fun _ _ _ _ => f.map_sup ..) (fun _ _ _ _ => hf.map_inf ..)

lemma Finset.SupIndep.zero_of_sum {C : Sheet} {ι : Type*}
    {s : Finset ι} {U : ι → C.Cut} (h : s.SupIndep U)
    {x : ι → C.El} (hx : ∀ i ∈ s, x i ∈ U i)
    (hz : ∑ i ∈ s, x i = 0) (i : ι) (hi : i ∈ s) : x i = 0 := by
  classical
  have e : -(∑ j ∈ s.erase i, x j) = x i := by
    apply neg_eq_of_add_eq_zero_left
    rwa [← Finset.sum_insert (Finset.notMem_erase _ _), Finset.insert_erase hi]
  apply Cut.mem_bot.mp
  rw [← (h (Finset.erase_subset i s) hi (Finset.notMem_erase _ _)).eq_bot, Cut.mem_inf]
  refine ⟨hx i hi, ?_⟩
  rw [← e]
  exact Cut.neg_mem _ (Cut.sum_mem _ fun j hj =>
    (Finset.le_sup (f := U) hj) (hx j (Finset.mem_of_mem_erase hj)))

end RootDirectStack

namespace Conjectures.Bsd.SeedC03.Sheet

open Finset (univ)
open Ob Arr Cut

variable {C : Sheet} {X Y : C.Ob} {f : C.Arr} {ι : Type*}

lemma Direct.map [Fintype ι] {U : ι → C.Cut} (h : Direct X U)
    (hf : (f).On X Y) (hi : f.Iso) :
    Direct Y (fun i => f.map (U i)) :=
  h.transport f.map f.map_bot
    ((map_full hf.src).trans (hi.epi.trans (congrArg Ob.full hf.tgt)))
    (fun _ _ _ _ => f.map_sup ..) (fun _ _ _ _ => hi.mono.map_inf ..)

namespace Stack
variable [Fintype ι] (s : C.Stack ι)

/-- A stack is a direct decomposition into cuts. -/
lemma direct : Direct s.total (fun i => (s.inc i).im) where
  indep := by
    intro t _ i _ hi
    rw [disjoint_iff]
    apply bot_unique
    intro x hx
    obtain ⟨hx, hx'⟩ := Cut.mem_inf.mp hx
    have hk : (t.sup fun j => (s.inc j).im) ≤ (s.pr i).ker := by
      apply Finset.sup_le
      intro j hj y hy
      obtain ⟨z, _, rfl⟩ := mem_im.mp hy
      rw [mem_ker, s.src_pr]
      exact ⟨s.inc_mem j _, s.pr_inc_apply_ne (fun h : i = j => hi (h ▸ hj)) _⟩
    have hx0 := (mem_ker.mp (hk hx')).2
    obtain ⟨y, hy, rfl⟩ := mem_im.mp hx
    rw [s.src_inc] at hy
    rw [s.pr_inc_same, Ob.id_apply hy] at hx0
    rw [Cut.mem_bot, hx0, map_zero]
  sup_eq := by
    simpa only [desc_inc_id, im_id] using (s.im_desc s.inc_on).symm

lemma mono_desc_iff {g : ι → C.Arr} (hg : ∀ i, (g i).On (s.part i) X) :
    (s.desc X g).Mono ↔
      (∀ i, (g i).Mono) ∧ univ.SupIndep (fun i => (g i).im) := by
  constructor
  · intro hm
    constructor
    · intro i
      rw [← s.desc_inc hg]
      exact hm.comp (s.mono_inc i) (by simp)
    · have e := s.direct.indep.map_mono hm
      simp_rw [← im_comp, s.desc_inc hg] at e
      exact e
  · rintro ⟨hm, h⟩
    apply mono_iff.mpr
    intro x hx he
    rw [s.desc_apply hg] at he
    have hz := h.zero_of_sum (hz := he) (fun i _ => apply_mem_im ..)
    apply s.el_ext hx (Cut.zero_mem _)
    intro i
    rw [map_zero]
    refine mono_iff.mp (hm i) ?_ (hz i (Finset.mem_univ _))
    rw [(hg i).src]
    exact s.pr_mem i x

lemma epi_desc_iff {g : ι → C.Arr} (hg : ∀ i, (g i).On (s.part i) X) :
    (s.desc X g).Epi ↔ (univ.sup fun i => (g i).im) = X.full := by
  rw [Epi, s.im_desc hg]
  rfl

lemma iso_desc_iff {g : ι → C.Arr} (hg : ∀ i, (g i).On (s.part i) X) :
    (s.desc X g).Iso ↔ (∀ i, (g i).Mono) ∧ Direct X (fun i => (g i).im) := by
  rw [Iso, s.mono_desc_iff hg, s.epi_desc_iff hg]
  constructor
  · rintro ⟨⟨hm, hi⟩, hs⟩
    exact ⟨hm, hi, hs⟩
  · rintro ⟨hm, hi, hs⟩
    exact ⟨⟨hm, hi⟩, hs⟩

end Stack

/-! ## Lengths in a direct sum decomposition (from Cat/Stack/Length.lean) -/

open Conjectures.Bsd.SeedC03.HeckeWeil.AR

namespace Stack
variable [Fintype ι] (s t : C.Stack ι) (q : C.Charge) {U V : ι → C.Cut}

theorem charge_box (h : ∀ i, U i ≤ (s.part i).full) : q (s.box U) = ∑ i, q (U i) := by
  have ind := s.direct.indep_sub (fun i => (s.inc i).map_le_im (U i))
  rw [box_eq, ind.charge_sup q]
  exact Finset.sum_congr rfl fun i _ => q.map_mono_arr (s.mono_inc i) (by simpa using h i)

theorem charge_gap_box (h : ∀ i, U i ≤ (s.part i).full) (V : ι → C.Cut) :
    q.gap (s.box U) (s.box V) = ∑ i, q.gap (U i) (V i) := by
  unfold Charge.gap
  rw [s.charge_box q h, ← box_inf,
    s.charge_box q (U := fun i => U i ⊓ V i) (fun i => inf_le_left.trans (h i)),
    Finset.sum_sub_distrib]

theorem charge_total : q.obj s.total = ∑ i, q.obj (s.part i) := by
  unfold Charge.obj
  rw [← box_full, s.charge_box q (fun _ => le_rfl)]

theorem charge_diag {f : ι → C.Arr} (hf : ∀ i, (f i).On (s.part i) (t.part i)) :
    q.arr (s.diag t f) = ∑ i, q.arr (f i) := by
  unfold Charge.arr
  rw [s.im_diag t hf, t.charge_box q]
  exact fun i => (hf i).tgt ▸ (f i).im_le_full

variable [C.Length]

theorem len_box (h : ∀ i, U i ≤ (s.part i).full) :
    len (s.box U) = ∑ i, len (U i) :=
  s.charge_box (Length.charge C) h

theorem gap_box (h : ∀ i, U i ≤ (s.part i).full) (V : ι → C.Cut) :
    gap (s.box U) (s.box V) = ∑ i, gap (U i) (V i) :=
  s.charge_gap_box (Length.charge C) h V

theorem rk_total : s.total.rk = ∑ i, (s.part i).rk :=
  s.charge_total (Length.charge C)

theorem len_diag {f : ι → C.Arr} (hf : ∀ i, (f i).On (s.part i) (t.part i)) :
    len (s.diag t f) = ∑ i, len (f i) :=
  s.charge_diag t (Length.charge C) hf

theorem d1_box (hu : ∀ i, U i ≤ (s.part i).full) (hv : ∀ i, V i ≤ (s.part i).full) :
    d1 (s.box U) (s.box V) = ∑ i, d1 (U i) (V i) := by
  unfold d1
  rw [s.gap_box hu, s.gap_box hv, Finset.sum_add_distrib]

theorem dist_box (hu : ∀ i, U i ≤ (s.part i).full) (hv : ∀ i, V i ≤ (s.part i).full) :
    dist (s.box U) (s.box V) = ∑ i, dist (U i) (V i) :=
  s.d1_box hu hv

theorem len_box_le (U : ι → C.Cut) : len (s.box U) ≤ ∑ i, len (U i) := by
  rw [← box_inf_full, len_box]
  · exact Finset.sum_le_sum fun i _ => len_mono inf_le_left
  · exact fun _ => inf_le_right

theorem gap_box_le (U V : ι → C.Cut) :
    gap (s.box U) (s.box V) ≤ ∑ i, gap (U i) (V i) := by
  rw [← box_inf_full, gap_box]
  · exact Finset.sum_le_sum fun i _ => gap_mono_left inf_le_left _
  · exact fun _ => inf_le_right

theorem dist_box_le (U V : ι → C.Cut) :
    dist (s.box U) (s.box V) ≤ ∑ i, dist (U i) (V i) := by
  simp only [Cut.dist_eq, d1, Finset.sum_add_distrib]
  exact add_le_add (s.gap_box_le U V) (s.gap_box_le V U)

theorem len_le_sum_len_pr {W : C.Cut} (h : W ≤ s.total.full) :
    len W ≤ ∑ i, len ((s.pr i).map W) :=
  (len_mono ((s.le_box_iff (U := fun i => (s.pr i).map W) h).mpr
    (fun _ => le_rfl))).trans (s.len_box_le _)

theorem gap_box_right_le {W : C.Cut} (h : W ≤ s.total.full) (U : ι → C.Cut) :
    gap W (s.box U) ≤ ∑ i, gap ((s.pr i).map W) (U i) :=
  (gap_mono_left ((s.le_box_iff (U := fun i => (s.pr i).map W) h).mpr
    (fun _ => le_rfl)) _).trans (s.gap_box_le _ _)

theorem gap_box_left_le (U : ι → C.Cut) (W : C.Cut) :
    gap (s.box U) W ≤ ∑ i, gap (U i) ((s.inc i).comap W) := by
  have h : s.box (fun i => (s.inc i).comap W) ≤ W := by
    rw [box_le_iff_comap]
    · exact fun _ => le_rfl
    · exact fun i => (s.src_inc i) ▸ (s.inc i).comap_le_full W
  exact (gap_anti_right _ h).trans (s.gap_box_le _ _)

end Stack

theorem Stack.rk_part_le [Finite ι] [C.Length] (s : C.Stack ι) (i : ι) :
    (s.part i).rk ≤ s.total.rk := by
  simpa only [s.src_inc, s.tgt_inc] using (s.mono_inc i).rk_le

end Conjectures.Bsd.SeedC03.Sheet

/-! ## Block matrices (from Cat/Stack/Mat.lean) -/

namespace Conjectures.Bsd.SeedC03.Sheet

open scoped Classical
open Ob Arr Cut

variable {C : Sheet} {ι κ : Type*}

namespace Stack

variable {ρ : Type*}
  {M : κ → ι → C.Arr} {a : C.Arr}

section
variable [Finite ι] [Finite κ] [Finite ρ]
  (s : C.Stack ι) (t : C.Stack κ) (u : C.Stack ρ)
  {X : C.Ob}

theorem mat_eq_lift (M : κ → ι → C.Arr) :
    s.mat t M = t.lift s.total fun i => s.desc (t.part i) (M i) := rfl

theorem pr_mat (M : κ → ι → C.Arr) (i : κ) :
    (t.pr i).comp (s.mat t M) = s.desc (t.part i) (M i) := by
  rw [mat_eq_lift, pr_lift]
  exact fun _ => ⟨rfl, rfl⟩

theorem mat_inc (M : κ → ι → C.Arr) (j : ι) :
    (s.mat t M).comp (s.inc j) = t.lift (s.part j) fun i => M i j := by
  refine t.pr_ext (X := s.part j) ?_ ?_ fun i => ?_
  · refine ⟨?_, ?_⟩
    · rw [Arr.src_comp, s.src_inc]
    · rw [Arr.tgt_comp]; rfl
  · exact ⟨rfl, rfl⟩
  · rw [← Arr.comp_assoc, pr_mat, desc_inc', pr_lift']

theorem mat_eq_desc (M : κ → ι → C.Arr) :
    s.mat t M = s.desc t.total fun j => t.lift (s.part j) fun i => M i j := by
  refine s.inc_ext (X := t.total) ?_ ?_ fun j => ?_
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · rw [mat_inc, desc_inc]
    exact fun _ => ⟨rfl, rfl⟩

theorem pr_mat_inc (hM : ∀ i j, (M i j).On (s.part j) (t.part i)) (i : κ) (j : ι) :
    (t.pr i).comp ((s.mat t M).comp (s.inc j)) = M i j := by
  rw [← Arr.comp_assoc, pr_mat, desc_inc s (hM i)]

theorem eq_mat_iff (hM : ∀ i j, (M i j).On (s.part j) (t.part i))
    (ha : (a).On s.total t.total) :
    a = s.mat t M ↔ ∀ i j, (t.pr i).comp ((a).comp (s.inc j)) = M i j := by
  constructor
  · rintro rfl
    exact s.pr_mat_inc t hM
  intro h
  exact s.block_ext t ha ⟨rfl, rfl⟩ fun i j => by
    rw [pr_mat_inc s t hM]
    exact h i j

theorem mat_entries (ha : (a).On s.total t.total) :
    (s.mat t fun i j => (t.pr i).comp ((a).comp (s.inc j))) = a := by
  symm
  rw [eq_mat_iff]
  · intro i j
    rfl
  · intro i j
    refine ⟨?_, ?_⟩
    · rw [Arr.src_comp, Arr.src_comp, s.src_inc]
    · rw [Arr.tgt_comp]
      exact t.tgt_pr i
  · exact ha

theorem mat_lift {f : ι → C.Arr}
    (M : κ → ι → C.Arr) (hf : ∀ j, (f j).On X (s.part j)) :
    (s.mat t M).comp (s.lift X f) =
      t.lift X fun i => X.sumAll (t.part i) fun j => (M i j).comp (f j) := by
  rw [mat_eq_lift, lift_comp _ (lift_on ..)]
  simp only [desc_lift s _ _ hf]

theorem desc_mat (X : C.Ob) (g : κ → C.Arr)
    (hM : ∀ i j, (M i j).On (s.part j) (t.part i)) :
    (t.desc X g).comp (s.mat t M) =
      s.desc X fun j => (s.part j).sumAll X fun i => (g i).comp (M i j) := by
  rw [mat_eq_desc, comp_desc _ (desc_on ..)]
  apply congrArg (s.desc X)
  funext j
  rw [desc_lift]
  exact fun i => hM i j

theorem mat_comp_mat (N : ρ → κ → C.Arr)
    (hM : ∀ i j, (M i j).On (s.part j) (t.part i)) :
    (t.mat u N).comp (s.mat t M) =
      s.mat u fun i j => (s.part j).sumAll (u.part i) fun k => (N i k).comp (M k j) := by
  rw [mat_eq_lift, lift_comp _ (mat_on ..)]
  simp only [desc_mat s t _ _ hM]
  rfl

theorem diag_mat (t' : C.Stack κ) {g : κ → C.Arr}
    (hg : ∀ i, (g i).On (t.part i) (t'.part i)) (M : κ → ι → C.Arr) :
    (t.diag t' g).comp (s.mat t M) = s.mat t' fun i j => (g i).comp (M i j) := by
  rw [mat_eq_desc, comp_desc _ (diag_on ..), mat_eq_desc]
  simp only [diag_lift t t' hg]

theorem mat_diag (s' : C.Stack ι) (M : κ → ι → C.Arr)
    {f : ι → C.Arr} (hf : ∀ j, (f j).On (s.part j) (s'.part j)) :
    (s'.mat t M).comp (s.diag s' f) = s.mat t fun i j => (M i j).comp (f j) := by
  rw [mat_eq_lift, lift_comp _ (diag_on ..), mat_eq_lift]
  simp only [desc_diag s s' _ _ hf]

theorem lift_desc {g : κ → C.Arr}
    (hg : ∀ i, (g i).On X (t.part i)) (f : ι → C.Arr) :
    (t.lift X g).comp (s.desc X f) = s.mat t fun i j => (g i).comp (f j) := by
  rw [mat_eq_lift, lift_comp _ (desc_on ..)]
  apply congrArg (t.lift _)
  funext i
  rw [comp_desc _ (hg i)]

theorem diag_eq_mat [DecidableEq ι] (s' : C.Stack ι) {f : ι → C.Arr}
    (hf : ∀ i, (f i).On (s.part i) (s'.part i)) :
    s.diag s' f =
      s.mat s' fun i j => if i = j then f i else (s.part j).zero (s'.part i) := by
  rw [eq_mat_iff]
  · intro i j
    rw [← Arr.comp_assoc, pr_diag s s' hf, Arr.comp_assoc]
    split
    · subst j
      rw [s.pr_inc, Arr.comp_id (hf i).src]
    · rename_i h
      rw [s.pr_inc_ne h, Arr.comp_zero, (hf i).tgt]
  · intro i j
    split
    · subst j; exact hf i
    · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

theorem id_eq_mat [DecidableEq ι] :
    s.total.id =
      s.mat s fun i j => if i = j then (s.part i).id else (s.part j).zero (s.part i) := by
  rw [← s.diag_id, diag_eq_mat]
  exact fun _ => ⟨rfl, rfl⟩

theorem reindex_mat {α : Type*} [Finite α] (d : ρ ≃ ι) (e : α ≃ κ) (M : κ → ι → C.Arr) :
    (s.reindex d).mat (t.reindex e) (fun i j => M (e i) (d j)) = s.mat t M := by
  rw [mat_eq_lift, mat_eq_lift]
  simp only [reindex_part, reindex_total, reindex_desc]
  exact t.reindex_lift e _ (fun i => s.desc (t.part i) (M i))

theorem map_mat_box_le_iff (hM : ∀ i j, (M i j).On (s.part j) (t.part i))
    (U : ι → C.Cut) (V : κ → C.Cut) :
    (s.mat t M).map (s.box U) ≤ t.box V ↔ ∀ i j, (M i j).map (U j) ≤ V i := by
  rw [map_box_le_box_iff _ _ rfl]
  constructor
  · intro h i j
    simpa only [pr_mat_inc s t hM] using h i j
  · intro h j i
    simpa only [pr_mat_inc s t hM] using h j i

end

section
variable [Fintype ι] [Finite κ] (s : C.Stack ι) (t : C.Stack κ)

theorem pr_mat_apply (hM : ∀ i j, (M i j).On (s.part j) (t.part i)) (i : κ) (x : C.El) :
    t.pr i (s.mat t M x) = ∑ j, M i j (s.pr j x) := by
  rw [← Arr.comp_apply, pr_mat, desc_apply s (hM i)]

theorem pr_mat_pack (hM : ∀ i j, (M i j).On (s.part j) (t.part i)) (i : κ) (x : ι → C.El) :
    t.pr i (s.mat t M (s.pack x)) = ∑ j, M i j (x j) := by
  rw [← Arr.comp_apply, pr_mat, desc_pack s (hM i)]

end

/-! Additivity -/

variable [Finite ι] (s : C.Stack ι) {f g : ι → C.Arr}

section
variable (X : C.Ob)

theorem lift_add (hp : ∀ i, (f i).Par (g i)) :
    s.lift X (fun i => f i + g i) = s.lift X f + s.lift X g := by
  unfold lift
  rw [← sumAll_add]
  · exact sumAll_congr _ _ fun i => by rw [comp_add _ (hp i)]
  · exact fun i => ⟨by rw [Arr.src_comp, Arr.src_comp]; exact (hp i).src,
      by rw [Arr.tgt_comp, Arr.tgt_comp]⟩

theorem lift_neg (f : ι → C.Arr) :
    s.lift X (fun i => -f i) = -s.lift X f := by
  unfold lift
  simp only [comp_neg]
  exact sumAll_neg X s.total _

theorem lift_sub (hp : ∀ i, (f i).Par (g i)) :
    s.lift X (fun i => f i - g i) = s.lift X f - s.lift X g := by
  change s.lift X (fun i => f i + -g i) = _
  rw [lift_add, lift_neg]
  · rfl
  · exact hp

theorem lift_zero :
    s.lift X (fun i => (X).zero (s.part i)) =
      X.zero s.total := by
  unfold lift
  exact sumAll_zero (fun i => by rw [comp_zero, s.tgt_inc])

end

section
variable (X : C.Ob)

theorem desc_add (hp : ∀ i, (f i).Par (g i)) :
    s.desc X (fun i => f i + g i) = s.desc X f + s.desc X g := by
  unfold desc
  rw [← sumAll_add]
  · exact sumAll_congr _ _ fun i => by rw [add_comp (hp i) _]
  · exact fun i => ⟨by rw [Arr.src_comp, Arr.src_comp],
      by rw [Arr.tgt_comp, Arr.tgt_comp]; exact (hp i).tgt⟩

theorem desc_neg (f : ι → C.Arr) :
    s.desc X (fun i => -f i) = -s.desc X f := by
  unfold desc
  simp only [neg_comp]
  exact sumAll_neg s.total X _

theorem desc_sub (hp : ∀ i, (f i).Par (g i)) :
    s.desc X (fun i => f i - g i) = s.desc X f - s.desc X g := by
  change s.desc X (fun i => f i + -g i) = _
  rw [desc_add, desc_neg]
  · rfl
  · exact hp

theorem desc_zero :
    s.desc X (fun i => (s.part i).zero (X)) =
      s.total.zero X := by
  unfold desc
  exact sumAll_zero (fun i => by rw [zero_comp, s.src_pr])

end

section
variable (t : C.Stack ι)

theorem diag_add (hp : ∀ i, (f i).Par (g i)) :
    s.diag t (fun i => f i + g i) = s.diag t f + s.diag t g := by
  unfold diag
  rw [← sumAll_add]
  · exact sumAll_congr _ _ fun i => by
      dsimp only
      have hpar : ((t.inc i).comp (f i)).Par ((t.inc i).comp (g i)) :=
        ⟨by rw [Arr.src_comp, Arr.src_comp]; exact (hp i).src,
          by rw [Arr.tgt_comp, Arr.tgt_comp]⟩
      rw [comp_add _ (hp i), add_comp hpar (s.pr i)]
  · exact fun i => ⟨rfl, rfl⟩

theorem diag_neg (f : ι → C.Arr) :
    s.diag t (fun i => -f i) = -s.diag t f := by
  unfold diag
  simp only [comp_neg, neg_comp]
  exact sumAll_neg s.total t.total _

theorem diag_sub (hp : ∀ i, (f i).Par (g i)) :
    s.diag t (fun i => f i - g i) = s.diag t f - s.diag t g := by
  change s.diag t (fun i => f i + -g i) = _
  rw [diag_add, diag_neg]
  · rfl
  · exact hp

theorem diag_zero :
    s.diag t (fun i => (s.part i).zero (t.part i)) =
      s.total.zero t.total := by
  unfold diag
  exact sumAll_zero (fun i => by dsimp only; rw [comp_zero, t.tgt_inc, zero_comp, s.src_pr])

end

variable [Finite κ] (t : C.Stack κ) {N : κ → ι → C.Arr}

theorem mat_add (hp : ∀ i j, (M i j).Par (N i j)) :
    s.mat t (fun i j => M i j + N i j) = s.mat t M + s.mat t N := by
  simp only [mat_eq_lift, desc_add s _ (hp _)]
  rw [lift_add]
  exact fun _ => ⟨rfl, rfl⟩

theorem mat_neg (M : κ → ι → C.Arr) :
    s.mat t (fun i j => -M i j) = -s.mat t M := by
  simp only [mat_eq_lift, desc_neg, lift_neg]

theorem mat_sub (hp : ∀ i j, (M i j).Par (N i j)) :
    s.mat t (fun i j => M i j - N i j) = s.mat t M - s.mat t N := by
  simp only [mat_eq_lift, desc_sub s _ (hp _)]
  rw [lift_sub]
  exact fun _ => ⟨rfl, rfl⟩

theorem mat_zero :
    s.mat t (fun i j => (s.part j).zero (t.part i)) = s.total.zero t.total := by
  simp only [mat_eq_lift, desc_zero, lift_zero]

end Stack

end Conjectures.Bsd.SeedC03.Sheet
