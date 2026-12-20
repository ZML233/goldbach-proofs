import Mathlib
import Conjectures.MolsTen.S3FullParatopyInvariance

/-! Explicit data: the twelve coset representatives of the anchor stabiliser acting on the six
off-diagonal cells `(1,4),(1,5),(4,1),(4,5),(5,1),(5,4)` (found by exhaustive search over row/column
permutations of the seven active lines, axis permutations and small-symbol relabellings). -/

private def tBf : Fin 12 → Fin 10 → Fin 10 :=
  ![![0, 1, 2, 3, 4, 5, 6, 7, 8, 9],
    ![0, 1, 2, 6, 5, 4, 3, 7, 8, 9],
    ![0, 4, 2, 3, 5, 1, 6, 7, 8, 9],
    ![0, 4, 2, 6, 1, 5, 3, 7, 8, 9],
    ![0, 5, 2, 3, 1, 4, 6, 7, 8, 9],
    ![0, 5, 2, 6, 4, 1, 3, 7, 8, 9],
    ![2, 1, 0, 3, 4, 5, 6, 7, 8, 9],
    ![2, 1, 0, 6, 5, 4, 3, 7, 8, 9],
    ![2, 4, 0, 3, 5, 1, 6, 7, 8, 9],
    ![2, 4, 0, 6, 1, 5, 3, 7, 8, 9],
    ![2, 5, 0, 3, 1, 4, 6, 7, 8, 9],
    ![2, 5, 0, 6, 4, 1, 3, 7, 8, 9]]

private def tBi : Fin 12 → Fin 10 → Fin 10 :=
  ![![0, 1, 2, 3, 4, 5, 6, 7, 8, 9],
    ![0, 1, 2, 6, 5, 4, 3, 7, 8, 9],
    ![0, 5, 2, 3, 1, 4, 6, 7, 8, 9],
    ![0, 4, 2, 6, 1, 5, 3, 7, 8, 9],
    ![0, 4, 2, 3, 5, 1, 6, 7, 8, 9],
    ![0, 5, 2, 6, 4, 1, 3, 7, 8, 9],
    ![2, 1, 0, 3, 4, 5, 6, 7, 8, 9],
    ![2, 1, 0, 6, 5, 4, 3, 7, 8, 9],
    ![2, 5, 0, 3, 1, 4, 6, 7, 8, 9],
    ![2, 4, 0, 6, 1, 5, 3, 7, 8, 9],
    ![2, 4, 0, 3, 5, 1, 6, 7, 8, 9],
    ![2, 5, 0, 6, 4, 1, 3, 7, 8, 9]]

private def tCf : Fin 12 → Fin 10 → Fin 10 :=
  ![![0, 1, 2, 3, 4, 5, 6, 7, 8, 9],
    ![0, 1, 2, 6, 5, 4, 3, 7, 8, 9],
    ![0, 4, 6, 2, 5, 1, 3, 7, 8, 9],
    ![0, 4, 6, 3, 1, 5, 2, 7, 8, 9],
    ![0, 5, 3, 6, 1, 4, 2, 7, 8, 9],
    ![0, 5, 3, 2, 4, 1, 6, 7, 8, 9],
    ![2, 1, 0, 3, 4, 5, 6, 7, 8, 9],
    ![2, 1, 0, 6, 5, 4, 3, 7, 8, 9],
    ![6, 4, 0, 2, 5, 1, 3, 7, 8, 9],
    ![6, 4, 0, 3, 1, 5, 2, 7, 8, 9],
    ![3, 5, 0, 6, 1, 4, 2, 7, 8, 9],
    ![3, 5, 0, 2, 4, 1, 6, 7, 8, 9]]

private def tCi : Fin 12 → Fin 10 → Fin 10 :=
  ![![0, 1, 2, 3, 4, 5, 6, 7, 8, 9],
    ![0, 1, 2, 6, 5, 4, 3, 7, 8, 9],
    ![0, 5, 3, 6, 1, 4, 2, 7, 8, 9],
    ![0, 4, 6, 3, 1, 5, 2, 7, 8, 9],
    ![0, 4, 6, 2, 5, 1, 3, 7, 8, 9],
    ![0, 5, 3, 2, 4, 1, 6, 7, 8, 9],
    ![2, 1, 0, 3, 4, 5, 6, 7, 8, 9],
    ![2, 1, 0, 6, 5, 4, 3, 7, 8, 9],
    ![2, 5, 3, 6, 1, 4, 0, 7, 8, 9],
    ![2, 4, 6, 3, 1, 5, 0, 7, 8, 9],
    ![2, 4, 6, 0, 5, 1, 3, 7, 8, 9],
    ![2, 5, 3, 0, 4, 1, 6, 7, 8, 9]]

private def sgf : Fin 12 → Fin 3 → Fin 3 :=
  ![![0, 1, 2],
    ![0, 2, 1],
    ![2, 0, 1],
    ![2, 1, 0],
    ![1, 2, 0],
    ![1, 0, 2],
    ![0, 2, 1],
    ![0, 1, 2],
    ![2, 1, 0],
    ![2, 0, 1],
    ![1, 0, 2],
    ![1, 2, 0]]

private def sgi : Fin 12 → Fin 3 → Fin 3 :=
  ![![0, 1, 2],
    ![0, 2, 1],
    ![1, 2, 0],
    ![2, 1, 0],
    ![2, 0, 1],
    ![1, 0, 2],
    ![0, 2, 1],
    ![0, 1, 2],
    ![2, 1, 0],
    ![1, 2, 0],
    ![1, 0, 2],
    ![2, 0, 1]]

private def pif : Fin 12 → Fin 3 → Fin 10 → Fin 10 :=
  ![
    ![![0, 1, 2, 3, 4, 5, 6, 7, 8, 9],
    ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9],
    ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9]],
    ![![0, 2, 1, 3, 4, 5, 6, 7, 8, 9],
    ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9],
    ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9]],
    ![![0, 2, 1, 3, 4, 5, 6, 7, 8, 9],
    ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9],
    ![0, 2, 1, 3, 4, 5, 6, 7, 8, 9]],
    ![![0, 1, 2, 3, 4, 5, 6, 7, 8, 9],
    ![0, 2, 1, 3, 4, 5, 6, 7, 8, 9],
    ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9]],
    ![![0, 1, 2, 3, 4, 5, 6, 7, 8, 9],
    ![0, 2, 1, 3, 4, 5, 6, 7, 8, 9],
    ![0, 2, 1, 3, 4, 5, 6, 7, 8, 9]],
    ![![0, 2, 1, 3, 4, 5, 6, 7, 8, 9],
    ![0, 2, 1, 3, 4, 5, 6, 7, 8, 9],
    ![0, 2, 1, 3, 4, 5, 6, 7, 8, 9]],
    ![![0, 1, 2, 3, 4, 5, 6, 7, 8, 9],
    ![2, 1, 0, 3, 4, 5, 6, 7, 8, 9],
    ![2, 1, 0, 3, 4, 5, 6, 7, 8, 9]],
    ![![0, 2, 1, 3, 4, 5, 6, 7, 8, 9],
    ![2, 1, 0, 3, 4, 5, 6, 7, 8, 9],
    ![2, 1, 0, 3, 4, 5, 6, 7, 8, 9]],
    ![![0, 2, 1, 3, 4, 5, 6, 7, 8, 9],
    ![2, 0, 1, 3, 4, 5, 6, 7, 8, 9],
    ![2, 1, 0, 3, 4, 5, 6, 7, 8, 9]],
    ![![0, 1, 2, 3, 4, 5, 6, 7, 8, 9],
    ![2, 1, 0, 3, 4, 5, 6, 7, 8, 9],
    ![2, 0, 1, 3, 4, 5, 6, 7, 8, 9]],
    ![![0, 1, 2, 3, 4, 5, 6, 7, 8, 9],
    ![2, 0, 1, 3, 4, 5, 6, 7, 8, 9],
    ![2, 0, 1, 3, 4, 5, 6, 7, 8, 9]],
    ![![0, 2, 1, 3, 4, 5, 6, 7, 8, 9],
    ![2, 0, 1, 3, 4, 5, 6, 7, 8, 9],
    ![2, 0, 1, 3, 4, 5, 6, 7, 8, 9]]]

private def pii : Fin 12 → Fin 3 → Fin 10 → Fin 10 :=
  ![
    ![![0, 1, 2, 3, 4, 5, 6, 7, 8, 9],
    ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9],
    ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9]],
    ![![0, 2, 1, 3, 4, 5, 6, 7, 8, 9],
    ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9],
    ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9]],
    ![![0, 2, 1, 3, 4, 5, 6, 7, 8, 9],
    ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9],
    ![0, 2, 1, 3, 4, 5, 6, 7, 8, 9]],
    ![![0, 1, 2, 3, 4, 5, 6, 7, 8, 9],
    ![0, 2, 1, 3, 4, 5, 6, 7, 8, 9],
    ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9]],
    ![![0, 1, 2, 3, 4, 5, 6, 7, 8, 9],
    ![0, 2, 1, 3, 4, 5, 6, 7, 8, 9],
    ![0, 2, 1, 3, 4, 5, 6, 7, 8, 9]],
    ![![0, 2, 1, 3, 4, 5, 6, 7, 8, 9],
    ![0, 2, 1, 3, 4, 5, 6, 7, 8, 9],
    ![0, 2, 1, 3, 4, 5, 6, 7, 8, 9]],
    ![![0, 1, 2, 3, 4, 5, 6, 7, 8, 9],
    ![2, 1, 0, 3, 4, 5, 6, 7, 8, 9],
    ![2, 1, 0, 3, 4, 5, 6, 7, 8, 9]],
    ![![0, 2, 1, 3, 4, 5, 6, 7, 8, 9],
    ![2, 1, 0, 3, 4, 5, 6, 7, 8, 9],
    ![2, 1, 0, 3, 4, 5, 6, 7, 8, 9]],
    ![![0, 2, 1, 3, 4, 5, 6, 7, 8, 9],
    ![1, 2, 0, 3, 4, 5, 6, 7, 8, 9],
    ![2, 1, 0, 3, 4, 5, 6, 7, 8, 9]],
    ![![0, 1, 2, 3, 4, 5, 6, 7, 8, 9],
    ![2, 1, 0, 3, 4, 5, 6, 7, 8, 9],
    ![1, 2, 0, 3, 4, 5, 6, 7, 8, 9]],
    ![![0, 1, 2, 3, 4, 5, 6, 7, 8, 9],
    ![1, 2, 0, 3, 4, 5, 6, 7, 8, 9],
    ![1, 2, 0, 3, 4, 5, 6, 7, 8, 9]],
    ![![0, 2, 1, 3, 4, 5, 6, 7, 8, 9],
    ![1, 2, 0, 3, 4, 5, 6, 7, 8, 9],
    ![1, 2, 0, 3, 4, 5, 6, 7, 8, 9]]]

private def swv : Fin 12 → Bool :=
  ![false, false, false, false, false, false, true, true, true, true, true, true]

private def permK : Fin 12 → Fin 6 → Fin 6 :=
  ![![0, 1, 2, 3, 4, 5],
    ![1, 0, 4, 5, 2, 3],
    ![3, 2, 5, 4, 0, 1],
    ![2, 3, 0, 1, 5, 4],
    ![4, 5, 1, 0, 3, 2],
    ![5, 4, 3, 2, 1, 0],
    ![2, 4, 0, 5, 1, 3],
    ![4, 2, 1, 3, 0, 5],
    ![5, 0, 3, 1, 2, 4],
    ![0, 5, 2, 4, 3, 1],
    ![1, 3, 4, 2, 5, 0],
    ![3, 1, 5, 0, 4, 2]]

private def imgK : Fin 12 → Fin 9 → Fin 9 :=
  ![![0, 1, 2, 3, 4, 5, 6, 7, 8],
    ![0, 1, 2, 7, 8, 6, 5, 3, 4],
    ![0, 5, 7, 2, 4, 6, 1, 3, 8],
    ![0, 5, 7, 3, 8, 1, 6, 2, 4],
    ![0, 6, 3, 7, 4, 1, 5, 2, 8],
    ![0, 6, 3, 2, 8, 5, 1, 7, 4],
    ![2, 1, 0, 4, 3, 5, 6, 8, 7],
    ![2, 1, 0, 8, 7, 6, 5, 4, 3],
    ![7, 5, 0, 4, 2, 6, 1, 8, 3],
    ![7, 5, 0, 8, 3, 1, 6, 4, 2],
    ![3, 6, 0, 4, 7, 1, 5, 8, 2],
    ![3, 6, 0, 8, 2, 5, 1, 4, 7]]

private def s3Anc : Fin 9 → Fin 10 × Fin 10 :=
  ![(0,0),(1,1),(2,2),(2,3),(3,0),(4,4),(5,5),(2,6),(6,0)]

private def s3Tab (x : Fin 9) : Fin 3 → Fin 10 :=
  ![⟨x.val / 3, by omega⟩, ⟨x.val % 3, by omega⟩,
    ⟨((x.val / 3) + (x.val % 3)) % 3, Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)⟩]

private def dCell : Fin 6 → Fin 10 × Fin 10 :=
  ![(1,4),(1,5),(4,1),(4,5),(5,1),(5,4)]

private def coordK (k : Fin 12) (p : Fin 10 × Fin 10) : Fin 10 × Fin 10 :=
  if swv k then (tBf k p.2, tCf k p.1) else (tBf k p.1, tCf k p.2)

private def canonList : List (Bool × Bool × Bool × Bool × Bool × Bool) :=
  [(false, false, false, false, false, false),
    (true, false, false, false, false, false),
    (true, true, false, false, false, false),
    (true, false, true, false, false, false),
    (true, false, false, true, false, false),
    (true, true, true, false, false, false),
    (true, true, false, true, false, false),
    (true, false, false, true, true, false),
    (true, true, true, true, false, false),
    (true, true, true, false, true, false),
    (true, true, true, false, false, true),
    (true, true, true, true, true, false),
    (true, true, true, true, true, true)]

private theorem tB_l : ∀ k x, tBi k (tBf k x) = x := by decide
private theorem tB_r : ∀ k x, tBf k (tBi k x) = x := by decide
private theorem tC_l : ∀ k x, tCi k (tCf k x) = x := by decide
private theorem tC_r : ∀ k x, tCf k (tCi k x) = x := by decide
private theorem sg_l : ∀ k x, sgi k (sgf k x) = x := by decide
private theorem sg_r : ∀ k x, sgf k (sgi k x) = x := by decide
private theorem pi_l : ∀ k a x, pii k a (pif k a x) = x := by decide
private theorem pi_r : ∀ k a x, pif k a (pii k a x) = x := by decide

private def tB (k : Fin 12) : Equiv.Perm (Fin 10) := ⟨tBf k, tBi k, tB_l k, tB_r k⟩
private def tC (k : Fin 12) : Equiv.Perm (Fin 10) := ⟨tCf k, tCi k, tC_l k, tC_r k⟩
private def sg (k : Fin 12) : Equiv.Perm (Fin 3) := ⟨sgf k, sgi k, sg_l k, sg_r k⟩
private def pi (k : Fin 12) (a : Fin 3) : Equiv.Perm (Fin 10) :=
  ⟨pif k a, pii k a, pi_l k a, pi_r k a⟩

private theorem anchor_img : ∀ k x, coordK k (s3Anc x) = s3Anc (imgK k x) := by decide

private theorem table_img : ∀ k x a, pif k a (s3Tab (imgK k x) (sgf k a)) = s3Tab x a := by
  decide

private theorem cell_img : ∀ k i, coordK k (dCell i) = dCell (permK k i) := by decide

private theorem pi_small : ∀ k a v, ((pif k a v).val < 3 ↔ v.val < 3) := by decide

private theorem canon_cover : ∀ b0 b1 b2 b3 b4 b5 : Bool, ∃ k : Fin 12,
    (![b0,b1,b2,b3,b4,b5] (permK k 0), ![b0,b1,b2,b3,b4,b5] (permK k 1),
      ![b0,b1,b2,b3,b4,b5] (permK k 2), ![b0,b1,b2,b3,b4,b5] (permK k 3),
      ![b0,b1,b2,b3,b4,b5] (permK k 4), ![b0,b1,b2,b3,b4,b5] (permK k 5)) ∈ canonList := by
  decide

private theorem canon_of (D : Bool → Bool → Bool → Bool → Bool → Bool → Prop)
    (c0 c1 c2 c3 c4 c5 : Bool) (hD : D c0 c1 c2 c3 c4 c5)
    (hc : (c0, c1, c2, c3, c4, c5) ∈ canonList) :
    D false false false false false false ∨
    D true false false false false false ∨
    D true true false false false false ∨
    D true false true false false false ∨
    D true false false true false false ∨
    D true true true false false false ∨
    D true true false true false false ∨
    D true false false true true false ∨
    D true true true true false false ∨
    D true true true false true false ∨
    D true true true false false true ∨
    D true true true true true false ∨
    D true true true true true true := by
  revert hD hc
  cases c0 <;> cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;> cases c5 <;>
    simp [canonList] <;> intro h <;> simp [h]


theorem Conjectures.MolsTen.S3TripleTripleDDigraphReduction : (by
  classical
  let Label : Type := Fin 10
  let Axis : Type := Fin 3
  let Point : Type := Label × Label
  let Levels : Type := Axis → Point → Label
  let IsArray : Levels → Prop := fun L =>
    (∀ a : Axis, Function.Bijective (fun p : Point => (p.1, L a p))) ∧
    (∀ a : Axis, Function.Bijective (fun p : Point => (p.2, L a p))) ∧
    (∀ a e : Axis, a ≠ e → Function.Bijective (fun p : Point => (L a p, L e p)))
  let z3Val : Fin 9 → Axis → Label := fun x =>
    ![⟨x.val / 3, by omega⟩, ⟨x.val % 3, by omega⟩,
      ⟨((x.val / 3) + (x.val % 3)) % 3, Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)⟩]
  let s3Block66 : Fin 9 → Point := ![(0,0),(1,1),(2,2),(2,3),(3,0),(4,4),(5,5),(2,6),(6,0)]
  let IsFar : Levels → Point → Prop := fun L p =>
    3 ≤ (L 0 p).val ∧ 3 ≤ (L 1 p).val ∧ 3 ≤ (L 2 p).val
  let IsArm : Levels → Point → Prop := fun L p =>
    (L 0 p).val < 3 ∨ (L 1 p).val < 3 ∨ (L 2 p).val < 3
  let DState : Levels → Bool → Bool → Bool → Bool → Bool → Bool → Prop :=
    fun L b14 b15 b41 b45 b51 b54 =>
      (if b14 then IsFar L (1, 4) else IsArm L (1, 4)) ∧
      (if b15 then IsFar L (1, 5) else IsArm L (1, 5)) ∧
      (if b41 then IsFar L (4, 1) else IsArm L (4, 1)) ∧
      (if b45 then IsFar L (4, 5) else IsArm L (4, 5)) ∧
      (if b51 then IsFar L (5, 1) else IsArm L (5, 1)) ∧
      (if b54 then IsFar L (5, 4) else IsArm L (5, 4))
  let CanonD13 : Levels → Prop := fun L =>
    DState L false false false false false false ∨
    DState L true false false false false false ∨
    DState L true true false false false false ∨
    DState L true false true false false false ∨
    DState L true false false true false false ∨
    DState L true true true false false false ∨
    DState L true true false true false false ∨
    DState L true false false true true false ∨
    DState L true true true true false false ∨
    DState L true true true false true false ∨
    DState L true true true false false true ∨
    DState L true true true true true false ∨
    DState L true true true true true true
  exact (∀ L : Levels, IsArray L →
    (∀ x : Fin 9, ∀ a : Axis, L a (s3Block66 x) = z3Val x a) →
    ∃ L' : Levels, IsArray L' ∧
      (∀ x : Fin 9, ∀ a : Axis, L' a (s3Block66 x) = z3Val x a) ∧
      CanonD13 L')) := by
  dsimp only
  intro L hArr hAnc
  let far : (Fin 3 → Fin 10 × Fin 10 → Fin 10) → Fin 10 × Fin 10 → Prop := fun M p =>
    3 ≤ (M 0 p).val ∧ 3 ≤ (M 1 p).val ∧ 3 ≤ (M 2 p).val
  let bv : Fin 6 → Bool := fun j => decide (far L (dCell j))
  obtain ⟨k, hk⟩ := canon_cover (bv 0) (bv 1) (bv 2) (bv 3) (bv 4) (bv 5)
  have hv : ![bv 0, bv 1, bv 2, bv 3, bv 4, bv 5] = bv := by
    funext j
    fin_cases j <;> rfl
  rw [hv] at hk
  let L' : Fin 3 → Fin 10 × Fin 10 → Fin 10 := fun a p => pif k a (L (sgf k a) (coordK k p))
  have hPar := Conjectures.MolsTen.S3FullParatopyInvariance L (sg k) (pi k) (tB k) (tC k) (swv k)
  have hArr' := hPar.1 hArr
  have farIff (p : Fin 10 × Fin 10) : far L' p ↔ far L (coordK k p) := by
    have h0 := pi_small k 0 (L (sgf k 0) (coordK k p))
    have h1 := pi_small k 1 (L (sgf k 1) (coordK k p))
    have h2 := pi_small k 2 (L (sgf k 2) (coordK k p))
    have perm3 (P : Fin 3 → Prop) :
        (P (sgf k 0) ∧ P (sgf k 1) ∧ P (sgf k 2)) ↔ (P 0 ∧ P 1 ∧ P 2) := by
      have three (Q : Fin 3 → Prop) : (∀ i, Q i) ↔ (Q 0 ∧ Q 1 ∧ Q 2) := by
        refine ⟨fun h => ⟨h 0, h 1, h 2⟩, fun h i => ?_⟩
        fin_cases i
        · exact h.1
        · exact h.2.1
        · exact h.2.2
      exact (three (fun i => P (sgf k i))).symm.trans
        ((sg k).surjective.forall.symm.trans (three P))
    have key := perm3 (fun a => 3 ≤ (L a (coordK k p)).val)
    simp only [far, L']
    rw [← key]
    constructor
    · rintro ⟨a0, a1, a2⟩
      exact ⟨by omega, by omega, by omega⟩
    · rintro ⟨a0, a1, a2⟩
      exact ⟨by omega, by omega, by omega⟩
  have cell (i : Fin 6) :
      if bv (permK k i) then far L' (dCell i)
      else ((L' 0 (dCell i)).val < 3 ∨ (L' 1 (dCell i)).val < 3 ∨ (L' 2 (dCell i)).val < 3) := by
    have h := farIff (dCell i)
    rw [cell_img] at h
    by_cases hf : far L (dCell (permK k i))
    · have hb : bv (permK k i) = true := decide_eq_true hf
      rw [if_pos hb]
      exact h.mpr hf
    · have hb : bv (permK k i) = false := decide_eq_false hf
      rw [if_neg (by simp [hb])]
      have hn : ¬ far L' (dCell i) := fun h' => hf (h.mp h')
      simp only [far] at hn
      omega
  refine ⟨L', hArr', ?_, ?_⟩
  · intro x a
    have e1 : coordK k (s3Anc x) = s3Anc (imgK k x) := anchor_img k x
    have e2 : L (sgf k a) (s3Anc (imgK k x)) = s3Tab (imgK k x) (sgf k a) := hAnc _ _
    show pif k a (L (sgf k a) (coordK k (s3Anc x))) = s3Tab x a
    rw [e1, e2]
    exact table_img k x a
  · let arm : Fin 10 × Fin 10 → Prop := fun p =>
      (L' 0 p).val < 3 ∨ (L' 1 p).val < 3 ∨ (L' 2 p).val < 3
    exact canon_of (fun b14 b15 b41 b45 b51 b54 =>
        (if b14 then far L' (1,4) else arm (1,4)) ∧
        (if b15 then far L' (1,5) else arm (1,5)) ∧
        (if b41 then far L' (4,1) else arm (4,1)) ∧
        (if b45 then far L' (4,5) else arm (4,5)) ∧
        (if b51 then far L' (5,1) else arm (5,1)) ∧
        (if b54 then far L' (5,4) else arm (5,4)))
      _ _ _ _ _ _ ⟨cell 0, cell 1, cell 2, cell 3, cell 4, cell 5⟩ hk
