import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC10C13h
import Conjectures.Bsd.ClosureExportRadcomC10C13g
import Conjectures.Bsd.ClosureExportRadcomC10C13f
import Conjectures.Bsd.ClosureExportRadcomC10C13e
import Conjectures.Bsd.ClosureExportRadcomC10C13d
import Conjectures.Bsd.ClosureExportRadcomC10C13c
import Conjectures.Bsd.ClosureExportRadcomC06Ext13
import Conjectures.Bsd.ClosureExportRadcomC06Ext12
import Conjectures.Bsd.ClosureExportRadcomC06Ext11

/-!
BSD desk C10C13i: interchange and unzip infrastructure after C10C13h.

Carrier: bootstrap (source C05/Swing/Control.lean:133), inlined Mathlib-only:
a bounded-step inequality for real numbers.

Exported pieces:
* tensor bookkeeping: Arr.src_mul / Arr.tgt_mul, Arr.comp_mul_id /
  Arr.id_mul_comp, Ob.swap_mul_right (source Cat/Tensor/Basic.lean);
* apartness: Ob.Apart, Apart.swap / Apart.eq / Apart.symm,
  one_apart / apart_one, Apart.mul_left / Apart.mul_right;
* middle-four interchange: interchange_on, src/tgt_interchange,
  iso_interchange, interchange_interchange, inv_interchange,
  interchange_one_left / interchange_one_right;
* unzipWord: unzipWord_nil / unzipWord_cons / unzipWord_singleton,
  unzipWord_on, src/tgt_unzipWord, unzipWord_iso,
  unzipWord_one_right / unzipWord_one_left.

Disclosed in REPORT_c10c13i.md as remaining: interchange_swap_rows /
three_rows, unzipWord_append, Route.unzip / unique / route_weave and the
weave iso family, Reindex/Group/Transport/UnivLaws and Valid constructors.
-/

noncomputable section

open scoped Classical BigOperators
open Set Topology

namespace Conjectures.Bsd

/-- Bounded-step real inequality (source C05/Swing/Control.lean:133,
bootstrap, inlined Mathlib-only). -/
theorem ClosureExportRadcomC10C13i {a z s c b K : ℝ} (nk : 0 ≤ K)
    (small : s * b ≤ 1 / 2) (small' : s * c ≤ 1) (au : a ≤ K) (zl : -K ≤ z)
    (raw : z - a ≤ s * (c + b * |a|)) : |a| ≤ 2 * (K + 1) := by
  have hmul := mul_le_mul_of_nonneg_right small (abs_nonneg a)
  by_cases h : 0 ≤ a
  · rw [abs_of_nonneg h] at hmul raw ⊢
    linarith only [au, nk]
  · rw [abs_of_neg (lt_of_not_ge h)] at hmul raw ⊢
    have h1 : s * (c + b * -a) = s * c + s * b * -a := by ring
    have h2 : s * c + s * b * -a ≤ 1 + 1 / 2 * -a := add_le_add small' hmul
    linarith only [raw, h1, h2, au, zl, nk]

end Conjectures.Bsd

namespace Conjectures.Bsd.SeedC03.Sheet

open Conjectures.Bsd.SeedC03
open Ob Arr

variable {C : Sheet} [C.Tensor]
variable {ι κ ν : Type*} {X Y Z : C.Ob} {f g h k : C.Arr}

/-! ### Tensor bookkeeping (source Cat/Tensor/Basic.lean:35-70) -/

namespace Arr

theorem src_mul (f g : C.Arr) : (f * g).src = f.src * g.src :=
  (inferInstance : C.Tensor).src_mul f g

theorem tgt_mul (f g : C.Arr) : (f * g).tgt = f.tgt * g.tgt :=
  (inferInstance : C.Tensor).tgt_mul f g

theorem comp_mul_id (e : g.tgt = f.src) (X : C.Ob) :
    Arr.comp f g * X.id = Arr.comp (f * X.id) (g * X.id) := by
  rw [← (inferInstance : C.Tensor).comp_mul_comp (f := f) (g := g) (h := X.id) (k := X.id) e rfl,
    Arr.comp_id (f := X.id) (X := X) (Ob.src_id X)]

theorem id_mul_comp (X : C.Ob) (e : g.tgt = f.src) :
    X.id * Arr.comp f g = Arr.comp (X.id * f) (X.id * g) := by
  rw [← (inferInstance : C.Tensor).comp_mul_comp (f := X.id) (g := X.id) (h := f) (k := g) rfl e,
    Arr.comp_id (f := X.id) (X := X) (Ob.src_id X)]

end Arr

/-! ### Apartness (source Cat/Tensor/Basic.lean:141-163) -/

namespace Ob

theorem Apart.swap {X Y : C.Ob} (p : X.Apart Y) : X.swap Y = (X * Y).id := p

theorem Apart.eq {X Y : C.Ob} (p : X.Apart Y) : X * Y = Y * X := by
  simpa only [Ob.tgt_id, Ob.tgt_swap] using congrArg Arr.tgt p.swap.symm

theorem Apart.symm {X Y : C.Ob} (p : X.Apart Y) : Y.Apart X := by
  have h := Ob.swap_swap X Y
  rw [p.swap, Arr.id_comp (f := Y.swap X) (X := X * Y) (Ob.tgt_swap Y X)] at h
  exact h

theorem one_apart (X : C.Ob) : (1 : C.Ob).Apart X := by
  unfold Apart
  rw [Ob.swap_one_left, one_mul X]

theorem apart_one (X : C.Ob) : X.Apart 1 := by
  unfold Apart
  rw [Ob.swap_one_right, mul_one X]

theorem Apart.mul_left {X Y Z : C.Ob} (p : X.Apart Z) (q : Y.Apart Z) :
    (X * Y).Apart Z := by
  unfold Apart
  rw [Ob.swap_mul_left, p.swap, q.swap,
    ← (inferInstance : C.Tensor).id_mul (X * Z) Y,
    ← (inferInstance : C.Tensor).id_mul X (Y * Z)]
  simp only [mul_assoc]
  rw [← q.eq]
  exact Arr.comp_id (f := (X * (Y * Z)).id) (X := X * (Y * Z)) (Ob.src_id (X * (Y * Z)))

theorem Apart.mul_right {X Y Z : C.Ob} (p : X.Apart Y) (q : X.Apart Z) :
    X.Apart (Y * Z) :=
  (p.symm.mul_left q.symm).symm

/-! ### Swap laws (source Cat/Tensor/Basic.lean:116-122) -/

theorem swap_mul_right (X Y Z : C.Ob) :
    X.swap (Y * Z) = Arr.comp (Y.id * X.swap Z) (X.swap Y * Z.id) := by
  apply (epi_swap (Y * Z) X).cancel
  · rw [tgt_swap, src_swap]
  · rw [tgt_swap, Arr.src_comp, Arr.src_mul, src_swap, Ob.src_id, mul_assoc]
  · rw [swap_swap, swap_mul_left, Arr.comp_assoc,
      ← Arr.comp_assoc (X.swap Y * Z.id),
      ← Arr.comp_mul_id (f := X.swap Y) (g := Y.swap X) (X := Z) (by rw [tgt_swap, src_swap]),
      swap_swap,
      ← (inferInstance : C.Tensor).id_mul (Y * X) Z,
      Arr.id_comp (f := Y.id * Z.swap X) (X := (Y * X) * Z)
        (by rw [Arr.tgt_mul, Ob.tgt_id, tgt_swap, mul_assoc]),
      ← Arr.id_mul_comp (X := Y) (f := X.swap Z) (g := Z.swap X) (by rw [tgt_swap, src_swap]),
      swap_swap,
      ← (inferInstance : C.Tensor).id_mul Y (Z * X), mul_assoc]

/-! ### Middle-four interchange (source Cat/Weave/Interchange.lean:19-121) -/

theorem interchange_on (a b c d : C.Ob) :
    Arr.On (interchange a b c d) ((a * b) * (c * d)) ((a * c) * (b * d)) := by
  refine ⟨?_, ?_⟩
  · unfold interchange
    simp only [Arr.src_mul, Ob.src_id, Ob.src_swap, mul_assoc]
  · unfold interchange
    simp only [Arr.tgt_mul, Ob.tgt_id, Ob.tgt_swap, mul_assoc]

theorem src_interchange (a b c d : C.Ob) :
    (interchange a b c d).src = (a * b) * (c * d) :=
  (interchange_on a b c d).src

theorem tgt_interchange (a b c d : C.Ob) :
    (interchange a b c d).tgt = (a * c) * (b * d) :=
  (interchange_on a b c d).tgt

theorem iso_interchange (a b c d : C.Ob) : (interchange a b c d).Iso := by
  unfold interchange
  exact ((Arr.iso_one a).mul (Ob.iso_swap b c)).mul (Arr.iso_one d)

theorem interchange_interchange (a b c d : C.Ob) :
    Arr.comp (interchange a b c d) (interchange a c b d) = ((a * c) * (b * d)).id := by
  unfold interchange
  rw [← (inferInstance : C.Tensor).comp_mul_comp (f := a.id * b.swap c) (g := a.id * c.swap b) (h := d.id) (k := d.id)
        (by rw [Arr.tgt_mul, Arr.src_mul, Ob.tgt_id, Ob.tgt_swap, Ob.src_id, Ob.src_swap]) rfl,
    Arr.id_comp (f := d.id) (X := d) (Ob.tgt_id d),
    ← (inferInstance : C.Tensor).comp_mul_comp (f := a.id) (g := a.id) (h := b.swap c) (k := c.swap b)
        (by rw [Ob.tgt_id, Ob.src_id]) (by rw [Ob.tgt_swap, Ob.src_swap]),
    Arr.id_comp (f := a.id) (X := a) (Ob.tgt_id a),
    Ob.swap_swap b c,
    ← (inferInstance : C.Tensor).id_mul a (c * b),
    ← (inferInstance : C.Tensor).id_mul (a * (c * b)) d]
  simp only [mul_assoc]

theorem inv_interchange (a b c d : C.Ob) :
    (interchange a b c d).inv = interchange a c b d :=
  (iso_interchange a b c d).inv_eq_of_right
    (by rw [tgt_interchange, src_interchange])
    (by rw [interchange_interchange a b c d, tgt_interchange])

theorem interchange_one_left (a c d : C.Ob) :
    interchange a 1 c d = (a * (c * d)).id := by
  unfold interchange
  rw [Ob.swap_one_left, ← (inferInstance : C.Tensor).id_mul a c,
    ← (inferInstance : C.Tensor).id_mul (a * c) d, mul_assoc]

theorem interchange_one_right (a b d : C.Ob) :
    interchange a b 1 d = ((a * b) * d).id := by
  unfold interchange
  rw [Ob.swap_one_right, ← (inferInstance : C.Tensor).id_mul a b,
    ← (inferInstance : C.Tensor).id_mul (a * b) d]

end Ob


/-! ### Unzip words (source Cat/Tensor/Unzip.lean:22-118) -/

namespace Ob

open List

/-- Tensor of the row-wise products, assembled in the given label order. -/
def unzipWord : List ι → (ι → C.Ob) → (ι → C.Ob) → C.Arr
  | [], _, _ => 1
  | i :: l, X, Y =>
    Arr.comp (interchange (X i) (Y i) (l.ten X) (l.ten Y))
      ((X i * Y i).id * unzipWord l X Y)

theorem unzipWord_nil (X Y : ι → C.Ob) : unzipWord [] X Y = 1 := rfl

theorem unzipWord_cons (i : ι) (l : List ι) (X Y : ι → C.Ob) :
    unzipWord (i :: l) X Y =
      Arr.comp (interchange (X i) (Y i) (l.ten X) (l.ten Y))
        ((X i * Y i).id * unzipWord l X Y) := rfl

theorem unzipWord_singleton (i : ι) (X Y : ι → C.Ob) :
    unzipWord [i] X Y = (X i * Y i).id := by
  rw [unzipWord_cons, unzipWord_nil, List.ten_nil, List.ten_nil]
  unfold interchange
  rw [swap_one_right, (inferInstance : C.Tensor).id_one, mul_one, mul_one,
    ← (inferInstance : C.Tensor).id_mul (X i) (Y i)]
  exact Arr.comp_id (f := (X i * Y i).id) (X := X i * Y i) (Ob.src_id (X i * Y i))

theorem unzipWord_on (l : List ι) (X Y : ι → C.Ob) :
    Arr.On (unzipWord l X Y) (l.ten (fun i => X i * Y i)) (l.ten X * l.ten Y) := by
  induction l with
  | nil =>
    refine ⟨?_, ?_⟩
    · rw [unzipWord_nil, Arr.src_one, List.ten_nil]
    · rw [unzipWord_nil, Arr.tgt_one, List.ten_nil, List.ten_nil, one_mul]
  | cons i l ih =>
    refine ⟨?_, ?_⟩
    · rw [unzipWord_cons, Arr.src_comp, Arr.src_mul, Ob.src_id, ih.src, List.ten_cons]
    · rw [unzipWord_cons, Arr.tgt_comp, tgt_interchange, List.ten_cons, List.ten_cons]

theorem src_unzipWord (l : List ι) (X Y : ι → C.Ob) :
    (unzipWord l X Y).src = l.ten (fun i => X i * Y i) :=
  (unzipWord_on l X Y).src

theorem tgt_unzipWord (l : List ι) (X Y : ι → C.Ob) :
    (unzipWord l X Y).tgt = l.ten X * l.ten Y :=
  (unzipWord_on l X Y).tgt

theorem unzipWord_iso (l : List ι) (X Y : ι → C.Ob) : (unzipWord l X Y).Iso := by
  induction l with
  | nil =>
    rw [unzipWord_nil, ← (inferInstance : C.Tensor).id_one]
    exact Arr.iso_one (1 : C.Ob)
  | cons i l ih =>
    rw [unzipWord_cons]
    refine (iso_interchange (X i) (Y i) (l.ten X) (l.ten Y)).comp
      ((Arr.iso_one (X i * Y i)).mul ih) ?_
    rw [Arr.tgt_mul, Ob.tgt_id, (unzipWord_on l X Y).tgt, src_interchange]

theorem unzipWord_one_right (l : List ι) (X : ι → C.Ob) :
    unzipWord l X (fun _ => 1) = (l.ten X).id := by
  induction l with
  | nil =>
    rw [unzipWord_nil, List.ten_nil]
    exact ((inferInstance : C.Tensor).id_one).symm
  | cons i l ih =>
    rw [unzipWord_cons, ih, List.ten_one,
      interchange_one_left (X i) (l.ten X) 1,
      show X i * (l.ten X * 1) = X i * l.ten X from by rw [mul_one],
      show X i * 1 = X i from mul_one (X i),
      ← (inferInstance : C.Tensor).id_mul (X i) (l.ten X), List.ten_cons]
    exact Arr.comp_id (f := (X i * l.ten X).id) (X := X i * l.ten X)
      (Ob.src_id (X i * l.ten X))

theorem unzipWord_one_left (l : List ι) (X : ι → C.Ob) :
    unzipWord l (fun _ => 1) X = (l.ten X).id := by
  induction l with
  | nil =>
    rw [unzipWord_nil, List.ten_nil]
    exact ((inferInstance : C.Tensor).id_one).symm
  | cons i l ih =>
    rw [unzipWord_cons, ih, List.ten_one,
      interchange_one_right (1 : C.Ob) (X i) (l.ten X),
      show (1 : C.Ob) * X i = X i from one_mul (X i),
      List.ten_cons,
      ← (inferInstance : C.Tensor).id_mul (X i) (l.ten X)]
    exact Arr.comp_id (f := (X i * l.ten X).id) (X := X i * l.ten X)
      (Ob.src_id (X i * l.ten X))

end Ob

end Conjectures.Bsd.SeedC03.Sheet
