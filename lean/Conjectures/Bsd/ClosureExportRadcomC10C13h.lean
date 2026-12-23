import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC10C13g
import Conjectures.Bsd.ClosureExportRadcomC10C13f
import Conjectures.Bsd.ClosureExportRadcomC10C13e
import Conjectures.Bsd.ClosureExportRadcomC10C13d
import Conjectures.Bsd.ClosureExportRadcomC10C13c
import Conjectures.Bsd.ClosureExportRadcomC06Ext13
import Conjectures.Bsd.ClosureExportRadcomC06Ext12
import Conjectures.Bsd.ClosureExportRadcomC06Ext11

/-!
BSD desk C10C13h: Route layer (permutation routes and their inverses) after
C10C13g.

Carrier: down (source C04/Wall/Cocone.lean:24), inlined Mathlib-only: a
Nat.le induction transport principle.

Exported pieces:
* tensor unit/swap calculus (source Cat/Tensor/Basic.lean:21-106):
  Arr.src_one / Arr.tgt_one, Arr.comp_one / Arr.one_comp,
  Ob.src_swap / Ob.tgt_swap, Ob.swap_swap, Ob.swap_nat,
  Ob.swap_nat_on;
* Route layer (source Cat/Tensor/Route.lean:25-294):
  Route.on (typing), Route.iso (isomorphism), Route.perm (underlying list
  permutation), Route.cons, Route.exists_of_perm (existence of a route for
  every permutation), Route.congr (change of object family), Route.inv
  (inverse of a route is a route, using the C10C13g inverse laws).

Blocked and disclosed in REPORT_c10c13h.md: Route.unique / route_weave /
Route.weave_eq / iso_weave / weave_comp / inv_weave / weave_swap /
weave_append / weave_nat_on (need unzipWord, interchange identities,
Apart and the wt normalization layer, none of which are in the base);
Good.mul_unit / Good.hom_id / Hom.comp / Hom.inv / Hom.empty (need the
swap_one_left / swap_one_right / swap_swap unit laws of Cat/Tensor/Basic
and wt-style rewriting); reTen_iso / wordRename_iso / wordSplit_iso /
wordGroup_iso; Reindex/Group/Transport/UnivLaws and WordGrid.Valid
constructors; Chart repart/Columns and GridRich.
-/

noncomputable section

open scoped Classical BigOperators
open Set Topology

namespace Conjectures.Bsd

/-- Nat.le transport for a downward-closed predicate (source
C04/Wall/Cocone.lean:24, down, inlined Mathlib-only). -/
theorem ClosureExportRadcomC10C13h :
    ∀ {P : ℕ → Prop}, (∀ n : ℕ, P (n + 1) → P n) →
      ∀ (n m : ℕ), n ≤ m → P m → P n := by
  intro P h n m le
  induction le with
  | refl => exact id
  | step le ih => exact fun hm => ih (h _ hm)

end Conjectures.Bsd

namespace Conjectures.Bsd.SeedC03.Sheet

open Conjectures.Bsd.SeedC03
open Ob Arr

variable {C : Sheet} [C.Tensor]
variable {X X' Y Y' : C.Ob} {f g : C.Arr}

/-! ### Tensor unit and swap calculus (source Cat/Tensor/Basic.lean) -/

namespace Arr

theorem src_one : (1 : C.Arr).src = 1 := by
  rw [← (inferInstance : C.Tensor).id_one]
  exact Ob.src_id (1 : C.Ob)

theorem tgt_one : (1 : C.Arr).tgt = 1 := by
  rw [← (inferInstance : C.Tensor).id_one]
  exact Ob.tgt_id (1 : C.Ob)

theorem comp_one (e : f.src = 1) : Arr.comp f 1 = f := by
  rw [← (inferInstance : C.Tensor).id_one]
  exact Arr.comp_id (f := f) (X := (1 : C.Ob)) e

theorem one_comp (e : f.tgt = 1) : Arr.comp 1 f = f := by
  rw [← (inferInstance : C.Tensor).id_one]
  exact Arr.id_comp (f := f) (X := (1 : C.Ob)) e

end Arr

namespace Ob

theorem src_swap (X Y : C.Ob) : (X.swap Y).src = X * Y :=
  ((inferInstance : C.Tensor).braid_on X Y).src

theorem tgt_swap (X Y : C.Ob) : (X.swap Y).tgt = Y * X :=
  ((inferInstance : C.Tensor).braid_on X Y).tgt

theorem swap_swap (X Y : C.Ob) : Arr.comp (X.swap Y) (Y.swap X) = (Y * X).id :=
  (inferInstance : C.Tensor).braid_braid X Y

theorem swap_nat (f g : C.Arr) :
    Arr.comp (f.tgt.swap g.tgt) (f * g) = Arr.comp (g * f) (f.src.swap g.src) :=
  (inferInstance : C.Tensor).braid_nat f g

theorem swap_nat_on {X X' Y Y' : C.Ob} {f g : C.Arr}
    (hf : f.On X X') (hg : g.On Y Y') :
    Arr.comp (X'.swap Y') (f * g) = Arr.comp (g * f) (X.swap Y) := by
  rw [← hf.tgt, ← hg.tgt, ← hf.src, ← hg.src]
  unfold Ob.swap
  rw [(inferInstance : C.Tensor).braid_nat f g]

end Ob

/-! ### Route layer (source Cat/Tensor/Route.lean) -/

namespace Route

variable {ι : Type*} {X : ι → C.Ob} {l k m : List ι}

theorem on (h : Route X l k f) : f.On (l.ten X) (k.ten X) := by
  induction h with
  | id l => exact ⟨rfl, rfl⟩
  | swap l k =>
    refine ⟨?_, ?_⟩
    · rw [show ((l.ten X).swap (k.ten X)).src = l.ten X * k.ten X from
        ((inferInstance : C.Tensor).braid_on (l.ten X) (k.ten X)).src, List.ten_append]
    · rw [show ((l.ten X).swap (k.ten X)).tgt = k.ten X * l.ten X from
        ((inferInstance : C.Tensor).braid_on (l.ten X) (k.ten X)).tgt, List.ten_append]
  | @mul la ka lb kb a b r t ih_r ih_t =>
    refine ⟨?_, ?_⟩
    · rw [show (a * b).src = a.src * b.src from (inferInstance : C.Tensor).src_mul a b,
        ih_r.src, ih_t.src, List.ten_append]
    · rw [show (a * b).tgt = a.tgt * b.tgt from (inferInstance : C.Tensor).tgt_mul a b,
        ih_r.tgt, ih_t.tgt, List.ten_append]
  | @comp lc kc mc a b r t ih_r ih_t =>
    refine ⟨?_, ?_⟩
    · rw [show (b.comp a).src = a.src from Arr.src_comp b a, ih_t.src]
    · rw [show (b.comp a).tgt = b.tgt from Arr.tgt_comp b a, ih_r.tgt]

theorem iso (h : Route X l k f) : f.Iso := by
  induction h with
  | id l => exact Arr.iso_one (l.ten X)
  | swap l k => exact Ob.iso_swap (l.ten X) (k.ten X)
  | mul r t ih_r ih_t => exact ih_r.mul ih_t
  | comp r t ih_r ih_t => exact ih_r.comp ih_t (t.on.tgt.trans r.on.src.symm)

theorem perm (h : Route X l k f) : l.Perm k := by
  induction h with
  | id l => exact List.Perm.refl _
  | swap l k => exact List.perm_append_comm
  | mul r t ih_r ih_t => exact ih_r.append ih_t
  | comp r t ih_r ih_t => exact ih_t.trans ih_r

theorem cons (h : Route X l k f) (i : ι) :
    Route X (i :: l) (i :: k) ((X i).id * f) := by
  have h' := (Route.id [i]).mul h
  simpa only [List.singleton_append, List.ten_cons, List.ten_nil, mul_one] using h'

theorem exists_of_perm (X : ι → C.Ob) {l k : List ι} (h : l.Perm k) :
    ∃ f, Route X l k f := by
  induction h with
  | nil => exact ⟨_, Route.id []⟩
  | cons i _ ih =>
    obtain ⟨_, r⟩ := ih
    exact ⟨_, r.cons i⟩
  | swap i j l => exact ⟨_, Route.mul (Route.swap [j] [i]) (Route.id l)⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨_, r⟩ := ih₁
    obtain ⟨_, s⟩ := ih₂
    exact ⟨_, Route.comp s r⟩

theorem congr (h : Route X l k f) {Y : ι → C.Ob} (e : ∀ i ∈ l, X i = Y i) :
    Route Y l k f := by
  revert e
  induction h with
  | id l =>
    intro e
    rw [List.ten_congr e]
    exact Route.id l
  | swap l k =>
    intro e
    rw [List.forall_mem_append] at e
    rw [List.ten_congr e.1, List.ten_congr e.2]
    exact Route.swap l k
  | mul r t ih_r ih_t =>
    intro e
    rw [List.forall_mem_append] at e
    exact Route.mul (ih_r e.1) (ih_t e.2)
  | comp r t ih_r ih_t =>
    intro e
    exact Route.comp (ih_r fun i hi => e i (t.perm.mem_iff.mpr hi)) (ih_t e)

theorem inv (r : Route X l k f) : Route X k l f.inv := by
  induction r with
  | id l =>
    have h : (l.ten X).id.inv = (l.ten X).id := by
      refine (Arr.iso_one (l.ten X)).inv_eq_of_right ?_ ?_
      · rw [Ob.tgt_id, Ob.src_id]
      · rw [Arr.comp_id (f := (l.ten X).id) (X := l.ten X) rfl, Ob.tgt_id]
    rw [h]
    exact Route.id l
  | swap l k =>
    rw [Ob.inv_swap]
    exact Route.swap k l
  | mul r t ih_r ih_t =>
    rw [r.iso.inv_mul t.iso]
    exact Route.mul ih_r ih_t
  | comp r t ih_r ih_t =>
    rw [Arr.inv_comp_eq r.iso t.iso (t.on.tgt.trans r.on.src.symm)]
    exact Route.comp ih_t ih_r

end Route


/-! ### Tensor unit and swap laws (source Cat/Tensor/Basic.lean:73-133) -/

namespace Ob

theorem epi_swap (X Y : C.Ob) : (X.swap Y).Epi :=
  Arr.epi_of_right_inv (f := X.swap Y) (g := Y.swap X)
    (by rw [swap_swap, tgt_swap])

theorem swap_mul_left (X Y Z : C.Ob) :
    (X * Y).swap Z = Arr.comp (X.swap Z * Y.id) (X.id * Y.swap Z) := by
  unfold Ob.swap
  exact (inferInstance : C.Tensor).braid_mul X Y Z

theorem swap_one_left (X : C.Ob) : (1 : C.Ob).swap X = X.id := by
  apply (epi_swap 1 X).cancel
  · rw [tgt_swap, src_swap, mul_one, one_mul]
  · rw [tgt_swap, mul_one, Ob.src_id]
  · rw [Arr.id_comp (f := (1 : C.Ob).swap X) (X := X) (by rw [tgt_swap, mul_one])]
    have h := swap_mul_left (1 : C.Ob) 1 X
    rw [show (1 : C.Ob) * 1 = 1 from one_mul 1, (inferInstance : C.Tensor).id_one,
      mul_one, one_mul] at h
    exact h.symm

theorem swap_one_right (X : C.Ob) : X.swap 1 = X.id := by
  have h := swap_swap X 1
  rw [swap_one_left X, Arr.comp_id (f := X.swap 1) (X := X) (by rw [src_swap, mul_one]),
    show (1 : C.Ob) * X = X from one_mul X] at h
  exact h

end Ob

/-! ### Weave laws (source Cat/Weave/Group.lean:22-106) -/

namespace Weave

variable {ι : Type*}

namespace Good

variable {S : C.Weave ι}

theorem mul_unit (h : S.Good) (s : Finset ι) :
    Arr.comp (S.mul s ∅) ((S.obj s).id * S.unit) = (S.obj s).id := by
  have hi : ((S.obj s).id).On (S.obj s) (S.obj s) := ⟨rfl, rfl⟩
  rw [← h.comm (s := s) (t := ∅) (Finset.disjoint_empty_right s), Arr.comp_assoc,
    Ob.swap_nat_on hi h.unit_on, Ob.swap_one_right,
    Arr.comp_id (f := S.unit * (S.obj s).id) (X := S.obj s)]
  · exact h.unit_mul s
  · rw [(inferInstance : C.Tensor).src_mul, h.src_unit, Ob.src_id, one_mul]

theorem hom_id (h : S.Good) : S.Hom S (fun s => (S.obj s).id) := by
  refine ⟨fun s => ⟨rfl, rfl⟩, ?_, ?_⟩
  · exact Arr.id_comp (f := S.unit) (X := S.obj ∅) h.tgt_unit
  · intro _inst s t d
    rw [← (inferInstance : C.Tensor).id_mul (S.obj s) (S.obj t),
      Arr.comp_id (f := S.mul s t) (X := S.obj s * S.obj t) (h.src_mul s t)]
    exact Arr.id_comp (f := S.mul s t) (X := S.obj (s ∪ t)) (h.tgt_mul s t)

end Good

namespace Hom

variable {S T U : C.Weave ι} {F G : Finset ι → C.Arr}

theorem comp (g : T.Hom U G) (f : S.Hom T F) :
    S.Hom U (fun s => Arr.comp (G s) (F s)) := by
  refine ⟨fun s => ⟨?_, ?_⟩, ?_, ?_⟩
  · exact (f.typed s).src
  · exact (g.typed s).tgt
  · rw [Arr.comp_assoc, f.unit, g.unit]
  · intro _inst s t d
    rw [Arr.comp_assoc, f.mul d, ← Arr.comp_assoc, g.mul d, Arr.comp_assoc,
      ← (inferInstance : C.Tensor).comp_mul_comp (f := G s) (g := F s) (h := G t) (k := F t)
        ((f.typed s).tgt.trans (g.typed s).src.symm)
        ((f.typed t).tgt.trans (g.typed t).src.symm)]

theorem empty (f : S.Hom T F) (hs : S.Good) :
    F ∅ = Arr.comp T.unit S.unit.inv := by
  have hu : Arr.comp (Arr.comp (F ∅) S.unit) S.unit.inv =
      Arr.comp T.unit S.unit.inv := by rw [f.unit]
  rw [Arr.comp_assoc, (hs.unit_iso).comp_inv, hs.tgt_unit] at hu
  rwa [Arr.comp_id (f := F ∅) (X := S.obj ∅) (f.typed ∅).src] at hu

theorem union (f : S.Hom T F) (hs : S.Good) [DecidableEq ι] {s t : Finset ι}
    (d : Disjoint s t) :
    F (s ∪ t) = Arr.comp (T.mul s t) (Arr.comp (F s * F t) (S.mul s t).inv) := by
  have hu : Arr.comp (Arr.comp (F (s ∪ t)) (S.mul s t)) (S.mul s t).inv =
      Arr.comp (Arr.comp (T.mul s t) (F s * F t)) (S.mul s t).inv := by rw [f.mul d]
  rw [Arr.comp_assoc, (hs.mul_iso d).comp_inv, hs.tgt_mul] at hu
  rw [Arr.comp_id (f := F (s ∪ t)) (X := S.obj (s ∪ t)) (f.typed (s ∪ t)).src] at hu
  rw [Arr.comp_assoc (T.mul s t) (F s * F t) (S.mul s t).inv] at hu
  exact hu

theorem inv (f : S.Hom T F) (hs : S.Good) (ht : T.Good) (h : ∀ s, (F s).Iso) :
    T.Hom S (fun s => (F s).inv) := by
  refine ⟨fun s => ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [Arr.src_inv, (f.typed s).tgt]
  · rw [Arr.tgt_inv, (f.typed s).src]
  · rw [← f.unit, ← Arr.comp_assoc (F ∅).inv (F ∅) S.unit, (h ∅).inv_comp,
      (f.typed ∅).src, Arr.id_comp (f := S.unit) (X := S.obj ∅) hs.tgt_unit]
  · intro _inst s t d
    have hcomp : (F s * F t).Iso := (h s).mul (h t)
    refine (h (s ∪ t)).mono.cancel ?_ ?_ ?_
    · rw [Arr.tgt_comp, Arr.tgt_inv]
    · rw [Arr.tgt_comp, hs.tgt_mul, (f.typed (s ∪ t)).src]
    · rw [← Arr.comp_assoc (F (s ∪ t)) (F (s ∪ t)).inv (T.mul s t),
        (h (s ∪ t)).comp_inv, (f.typed (s ∪ t)).tgt,
        Arr.id_comp (f := T.mul s t) (X := T.obj (s ∪ t)) (ht.tgt_mul s t),
        ← Arr.comp_assoc (F (s ∪ t)) (S.mul s t) ((F s).inv * (F t).inv),
        f.mul d,
        Arr.comp_assoc (T.mul s t) (F s * F t) ((F s).inv * (F t).inv),
        ← (h s).inv_mul (h t), hcomp.comp_inv,
        (inferInstance : C.Tensor).tgt_mul (F s) (F t), (f.typed s).tgt,
        (f.typed t).tgt,
        Arr.comp_id (f := T.mul s t) (X := T.obj s * T.obj t) (ht.src_mul s t)]

theorem induct (f : S.Hom T F) (hs : S.Good) [DecidableEq ι] {s : Finset ι}
    (P : Finset ι → C.Arr → Prop)
    (single : ∀ i ∈ s, P {i} (F {i}))
    (empty : P ∅ (Arr.comp T.unit S.unit.inv))
    (union : ∀ a b, Disjoint a b → a ⊆ s → b ⊆ s → P a (F a) → P b (F b) →
      P (a ∪ b) (Arr.comp (T.mul a b) (Arr.comp (F a * F b) (S.mul a b).inv))) :
    P s (F s) := by
  suffices ∀ t ⊆ s, P t (F t) from this s Subset.rfl
  intro t h
  induction t using Finset.induction_on with
  | empty =>
    rw [f.empty hs]
    exact empty
  | @insert i t hi ih =>
    rw [← Finset.singleton_union, f.union hs (Finset.disjoint_singleton_left.mpr hi)]
    obtain ⟨hsingle, hsub⟩ := Finset.insert_subset_iff.mp h
    exact union _ _ (Finset.disjoint_singleton_left.mpr hi)
      (Finset.singleton_subset_iff.mpr hsingle) hsub (single i hsingle) (ih hsub)

theorem eq (f : S.Hom T F) (g : S.Hom T G) (hs : S.Good) [DecidableEq ι]
    {s : Finset ι} (h : ∀ i ∈ s, F {i} = G {i}) : F s = G s :=
  f.induct hs (fun t x => x = G t) h (g.empty hs).symm
    fun a b d _ _ ha hb => by rw [ha, hb, ← g.union hs d]

end Hom

end Weave

end Conjectures.Bsd.SeedC03.Sheet
