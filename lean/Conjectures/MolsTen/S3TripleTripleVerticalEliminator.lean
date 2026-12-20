import Mathlib
import Conjectures.MolsTen.S3TripleTripleSixOrbitReduction

theorem Conjectures.MolsTen.S3TripleTripleVerticalEliminator : (by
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
  let armCode : Levels → Point → ℕ := fun L p =>
    if (L 0 p).val < 3 then (L 0 p).val
    else if (L 1 p).val < 3 then 3 + (L 1 p).val
    else 6 + (L 2 p).val
  let Row2Diag66 : Levels → Prop := fun L =>
    ∀ a : Axis,
      L a (2, 0) = 3 ∧ L a (2, 1) = 4 ∧ L a (2, 4) = 5 ∧ L a (2, 5) = 6 ∧
      L a (2, 7) = 7 ∧ L a (2, 8) = 8 ∧ L a (2, 9) = 9
  let Norm66Base : Levels → Prop := fun L =>
    IsArray L ∧
    (∀ x : Fin 9, ∀ a : Axis, L a (s3Block66 x) = z3Val x a) ∧
    Row2Diag66 L ∧
    armCode L (0, 7) < armCode L (0, 8) ∧
    armCode L (0, 8) < armCode L (0, 9) ∧
    (L 0 (7, 0)).val < (L 0 (8, 0)).val ∧
    (L 0 (8, 0)).val < (L 0 (9, 0)).val ∧
    (∀ p : Point, p.1 ≠ 2 → (∀ x : Fin 9, p ≠ s3Block66 x) →
      L 0 p ≠ L 1 p ∧ L 0 p ≠ L 2 p ∧ L 1 p ≠ L 2 p)
  let Orb1 : Levels → Prop := fun L =>
    IsArm L (1, 4) ∧ IsArm L (1, 5) ∧ IsArm L (4, 1) ∧ IsArm L (4, 5) ∧ IsArm L (5, 1) ∧ IsArm L (5, 4) ∧
    IsArm L (1, 2) ∧
    ((IsArm L (4, 2) ∧ IsFar L (5, 6)) ∨ (IsArm L (4, 3) ∧ IsArm L (5, 6)) ∨ (IsArm L (4, 6) ∧ IsArm L (5, 3)))
  let Orb2 : Levels → Prop := fun L =>
    IsFar L (1, 4) ∧ IsArm L (1, 5) ∧ IsArm L (4, 1) ∧ IsArm L (4, 5) ∧ IsArm L (5, 1) ∧ IsArm L (5, 4) ∧
    IsArm L (5, 2)
  let Orb3 : Levels → Prop := fun L =>
    IsFar L (1, 4) ∧ IsFar L (1, 5) ∧ IsArm L (4, 1) ∧ IsArm L (4, 5) ∧ IsArm L (5, 1) ∧ IsArm L (5, 4) ∧
    IsArm L (4, 2)
  let Orb4 : Levels → Prop := fun L =>
    (IsFar L (1, 4) ∧ IsArm L (1, 5) ∧ IsFar L (4, 1) ∧ IsArm L (4, 5) ∧ IsArm L (5, 1) ∧ IsArm L (5, 4) ∧
      IsArm L (5, 2) ∧ (IsFar L (1, 2) ∨ (IsArm L (4, 2) ∧ (IsFar L (1, 3) ∨ IsArm L (4, 6))))) ∨
    (IsFar L (1, 4) ∧ IsArm L (1, 5) ∧ IsArm L (4, 1) ∧ IsFar L (4, 5) ∧ IsArm L (5, 1) ∧ IsArm L (5, 4) ∧
      IsArm L (5, 2))
  let Orb5 : Levels → Prop := fun L =>
    (IsFar L (1, 4) ∧ IsFar L (1, 5) ∧ IsFar L (4, 1) ∧ IsArm L (4, 5) ∧ IsArm L (5, 1) ∧ IsArm L (5, 4) ∧
      IsArm L (5, 2)) ∨
    (IsFar L (1, 4) ∧ IsFar L (1, 5) ∧ IsArm L (4, 1) ∧ IsFar L (4, 5) ∧ IsArm L (5, 1) ∧ IsArm L (5, 4) ∧
      IsArm L (5, 2)) ∨
    (IsFar L (1, 4) ∧ IsArm L (1, 5) ∧ IsArm L (4, 1) ∧ IsFar L (4, 5) ∧ IsFar L (5, 1) ∧ IsArm L (5, 4) ∧
      IsFar L (1, 2) ∧ (IsFar L (4, 2) ∨ (IsFar L (4, 3) ∧ IsFar L (5, 6)) ∨ (IsFar L (4, 6) ∧ IsFar L (5, 3))))
  let Orb6 : Levels → Prop := fun L =>
    (IsFar L (1, 4) ∧ IsFar L (1, 5) ∧ IsFar L (4, 1) ∧ IsFar L (4, 5) ∧ IsArm L (5, 1) ∧ IsArm L (5, 4) ∧
      IsArm L (5, 2) ∧ (IsFar L (3, 1) ∨ (IsArm L (3, 4) ∧ (IsFar L (0, 1) ∨ IsArm L (6, 4))))) ∨
    (IsFar L (1, 4) ∧ IsFar L (1, 5) ∧ IsFar L (4, 1) ∧ IsArm L (4, 5) ∧ IsFar L (5, 1) ∧ IsArm L (5, 4) ∧
      IsFar L (4, 2)) ∨
    (IsFar L (1, 4) ∧ IsFar L (1, 5) ∧ IsFar L (4, 1) ∧ IsArm L (4, 5) ∧ IsArm L (5, 1) ∧ IsFar L (5, 4) ∧
      IsFar L (4, 2)) ∨
    (IsFar L (1, 4) ∧ IsFar L (1, 5) ∧ IsFar L (4, 1) ∧ IsFar L (4, 5) ∧ IsFar L (5, 1) ∧ IsArm L (5, 4) ∧
      IsFar L (5, 2) ∧ (IsFar L (0, 4) ∨ IsFar L (3, 4))) ∨
    (IsFar L (1, 4) ∧ IsFar L (1, 5) ∧ IsFar L (4, 1) ∧ IsFar L (4, 5) ∧ IsFar L (5, 1) ∧ IsFar L (5, 4))
  exact ((¬ ∃ L : Levels, Norm66Base L ∧ Orb1 L) →
    (¬ ∃ L : Levels, Norm66Base L ∧ Orb2 L) →
    (¬ ∃ L : Levels, Norm66Base L ∧ Orb3 L) →
    (¬ ∃ L : Levels, Norm66Base L ∧ Orb4 L) →
    (¬ ∃ L : Levels, Norm66Base L ∧ Orb5 L) →
    (¬ ∃ L : Levels, Norm66Base L ∧ Orb6 L) →
    (¬ ∃ L : Levels, IsArray L ∧ ∀ x : Fin 9, ∀ a : Axis, L a (s3Block66 x) = z3Val x a))) := by
  classical
  dsimp only
  intro h1 h2 h3 h4 h5 h6
  rintro ⟨L, hArr, hAnc⟩
  have horb := Conjectures.MolsTen.S3TripleTripleSixOrbitReduction
  dsimp only at horb
  rcases horb L hArr hAnc with ⟨L', hNorm, ho⟩
  rcases ho with o1 | o2 | o3 | o4 | o5 | o6
  · exact h1 ⟨L', hNorm, o1⟩
  · exact h2 ⟨L', hNorm, o2⟩
  · exact h3 ⟨L', hNorm, o3⟩
  · exact h4 ⟨L', hNorm, o4⟩
  · exact h5 ⟨L', hNorm, o5⟩
  · exact h6 ⟨L', hNorm, o6⟩

