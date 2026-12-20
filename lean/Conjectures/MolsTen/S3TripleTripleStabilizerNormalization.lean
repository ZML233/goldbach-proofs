import Mathlib
import Conjectures.MolsTen.S3ArmCodeInjectivity
import Conjectures.MolsTen.S3TripleTripleForcedFarAndArms

namespace MolsTT66Stab

private abbrev Label := Fin 10
private abbrev Axis := Fin 3
private abbrev Point := Label × Label
private abbrev Levels := Axis → Point → Label

private abbrev IsArray (L : Levels) : Prop :=
  (∀ a : Axis, Function.Bijective (fun p : Point => (p.1, L a p))) ∧
  (∀ a : Axis, Function.Bijective (fun p : Point => (p.2, L a p))) ∧
  (∀ a e : Axis, a ≠ e → Function.Bijective (fun p : Point => (L a p, L e p)))

private theorem transformedArray (L : Levels) (hL : IsArray L)
    (r c : Equiv.Perm Label) (s : Axis → Equiv.Perm Label) :
    IsArray (fun a p => s a (L a (r p.1, c p.2))) := by
  let e := r.prodCongr c
  refine ⟨?_, ?_, ?_⟩
  · intro a
    have h := (r.symm.prodCongr (s a)).bijective.comp ((hL.1 a).comp e.bijective)
    change Function.Bijective (fun p : Point =>
      (r.symm (r p.1), s a (L a (r p.1, c p.2)))) at h
    simpa only [Equiv.symm_apply_apply] using h
  · intro a
    have h := (c.symm.prodCongr (s a)).bijective.comp ((hL.2.1 a).comp e.bijective)
    change Function.Bijective (fun p : Point =>
      (c.symm (c p.2), s a (L a (r p.1, c p.2)))) at h
    simpa only [Equiv.symm_apply_apply] using h
  · intro a b hab
    exact ((s a).prodCongr (s b)).bijective.comp ((hL.2.2 a b hab).comp e.bijective)

private theorem tailBijective (k : Nat) (f : Label → Label)
    (hfix : ∀ i, i.val < k → f i = i)
    (hlarge : ∀ i, k ≤ i.val → k ≤ (f i).val)
    (hinj : ∀ i j, k ≤ i.val → k ≤ j.val → f i = f j → i = j) :
    Function.Bijective f := by
  apply Finite.injective_iff_bijective.mp
  intro i j h
  by_cases hi : i.val < k <;> by_cases hj : j.val < k
  · rwa [hfix i hi, hfix j hj] at h
  · have ht := hlarge j (by omega)
    rw [← h, hfix i hi] at ht
    omega
  · have ht := hlarge i (by omega)
    rw [h, hfix j hj] at ht
    omega
  · exact hinj i j (by omega) (by omega) h

private theorem columnPerm (x y z : Label)
    (hx : 7 ≤ x.val) (hy : 7 ≤ y.val) (hz : 7 ≤ z.val)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∃ c : Equiv.Perm Label, (∀ i, i.val ≤ 6 → c i = i) ∧
      c 7 = x ∧ c 8 = y ∧ c 9 = z := by
  let f (i : Label) := if i = 7 then x else if i = 8 then y else if i = 9 then z else i
  have htail : ∀ i : Label, 7 ≤ i.val → i = 7 ∨ i = 8 ∨ i = 9 := by decide
  have hbelow : ∀ i : Label, i.val < 7 → i ≠ 7 ∧ i ≠ 8 ∧ i ≠ 9 := by decide
  have hfix (i : Label) (hi : i.val < 7) : f i = i := by
    obtain ⟨h7, h8, h9⟩ := hbelow i hi
    simp only [f, ite_eq_right h7, ite_eq_right h8, ite_eq_right h9]
  have f7 : f 7 = x := by simp [f]
  have f8 : f 8 = y := by simp [f]
  have f9 : f 9 = z := by simp [f]
  have hlarge (i : Label) (hi : 7 ≤ i.val) : 7 ≤ (f i).val := by
    rcases htail i hi with rfl | rfl | rfl
    · exact f7.symm ▸ hx
    · exact f8.symm ▸ hy
    · exact f9.symm ▸ hz
  have hinj (i j : Label) (hi : 7 ≤ i.val) (hj : 7 ≤ j.val)
      (h : f i = f j) : i = j := by
    rcases htail i hi with rfl | rfl | rfl <;>
      rcases htail j hj with rfl | rfl | rfl <;> first
      | rfl
      | rw [f7, f8] at h
        exact False.elim (hxy h)
      | rw [f7, f9] at h
        exact False.elim (hxz h)
      | rw [f8, f7] at h
        exact False.elim (hxy h.symm)
      | rw [f8, f9] at h
        exact False.elim (hyz h)
      | rw [f9, f7] at h
        exact False.elim (hxz h.symm)
      | rw [f9, f8] at h
        exact False.elim (hyz h.symm)
  exact ⟨Equiv.ofBijective f (tailBijective 7 f hfix hlarge hinj),
    fun i hi => hfix i (by omega), f7, f8, f9⟩

private def diagonalColumn : Label → Label := ![2,3,6,0,1,4,5,7,8,9]

private theorem diagonalColumnInjective : Function.Injective diagonalColumn := by decide

private theorem diagonalColumnFar :
    ∀ i : Label, 3 ≤ i.val →
      diagonalColumn i ≠ 2 ∧ diagonalColumn i ≠ 3 ∧ diagonalColumn i ≠ 6 := by decide

private theorem symbolPerm (L : Levels) (hL : IsArray L)
    (hFar : ∀ (c : Label), c ≠ 2 → c ≠ 3 → c ≠ 6 → ∀ a : Axis, 3 ≤ (L a (2,c)).val)
    (a : Axis) :
    ∃ s : Equiv.Perm Label,
      (∀ i, i.val < 3 → s i = i) ∧
      (∀ i, 3 ≤ (s i).val ↔ 3 ≤ i.val) ∧
      ∀ i, 3 ≤ i.val → s (L a (2,diagonalColumn i)) = i := by
  classical
  let f (i : Label) := if i.val < 3 then i else L a (2,diagonalColumn i)
  have hfix (i : Label) (hi : i.val < 3) : f i = i := ite_eq_left hi
  have htail (i : Label) (hi : 3 ≤ i.val) : f i = L a (2,diagonalColumn i) :=
    ite_eq_right (by omega)
  have hlarge (i : Label) (hi : 3 ≤ i.val) : 3 ≤ (f i).val := by
    rw [htail i hi]
    obtain ⟨h2, h3, h6⟩ := diagonalColumnFar i hi
    exact hFar _ h2 h3 h6 a
  have hinj (i j : Label) (hi : 3 ≤ i.val) (hj : 3 ≤ j.val)
      (h : f i = f j) : i = j := by
    rw [htail i hi, htail j hj] at h
    apply diagonalColumnInjective
    have he : ((2 : Label), diagonalColumn i) = (2, diagonalColumn j) := by
      apply (hL.1 a).injective
      exact Prod.ext rfl h
    exact congrArg Prod.snd he
  let e := Equiv.ofBijective f (tailBijective 3 f hfix hlarge hinj)
  have hs (i : Label) (hi : i.val < 3) : e.symm i = i := by
    apply e.injective
    rw [Equiv.apply_symm_apply]
    exact (hfix i hi).symm
  refine ⟨e.symm, hs, ?_, ?_⟩
  · intro i
    constructor
    · intro h
      by_contra! hi
      rw [hs i hi] at h
      omega
    · intro h
      by_contra! hi
      have he : i = e.symm i := e.symm.injective (hs (e.symm i) hi).symm
      rw [← he] at hi
      omega
  · intro i hi
    rw [← htail i hi]
    exact e.symm_apply_apply i

/-- Sort the three tail lines `7,8,9` by an arbitrary injective-on-tail key. -/
private theorem sortTail (f : Label → ℕ) (h78 : f 7 ≠ f 8) (h79 : f 7 ≠ f 9) (h89 : f 8 ≠ f 9) :
    ∃ c : Equiv.Perm Label, (∀ i, i.val ≤ 6 → c i = i) ∧
      f (c 7) < f (c 8) ∧ f (c 8) < f (c 9) := by
  have go (x y z : Label) (hx : 7 ≤ x.val) (hy : 7 ≤ y.val) (hz : 7 ≤ z.val)
      (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (h1 : f x < f y) (h2 : f y < f z) :
      ∃ c : Equiv.Perm Label, (∀ i, i.val ≤ 6 → c i = i) ∧
        f (c 7) < f (c 8) ∧ f (c 8) < f (c 9) := by
    obtain ⟨c, hc, h7, h8, h9⟩ := columnPerm x y z hx hy hz hxy hxz hyz
    exact ⟨c, hc, by rw [h7, h8]; exact h1, by rw [h8, h9]; exact h2⟩
  rcases Nat.lt_or_gt_of_ne h78 with a | a <;> rcases Nat.lt_or_gt_of_ne h79 with b | b <;>
    rcases Nat.lt_or_gt_of_ne h89 with c | c
  · exact go 7 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) a c
  · exact go 7 9 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) b c
  · omega
  · exact go 9 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) b a
  · exact go 8 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) a b
  · omega
  · exact go 8 9 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) c b
  · exact go 9 8 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) c a

end MolsTT66Stab

namespace MolsTT66Distinct

private abbrev Label := Fin 10
private abbrev Axis := Fin 3
private abbrev Point := Label × Label
private abbrev Levels := Axis → Point → Label

private abbrev IsArray (L : Levels) : Prop :=
  (∀ a : Axis, Function.Bijective (fun p : Point => (p.1, L a p))) ∧
  (∀ a : Axis, Function.Bijective (fun p : Point => (p.2, L a p))) ∧
  (∀ a e : Axis, a ≠ e → Function.Bijective (fun p : Point => (L a p, L e p)))

private def z3Val (x : Fin 9) : Axis → Label :=
  ![⟨x.val / 3, by omega⟩, ⟨x.val % 3, by omega⟩,
    ⟨((x.val / 3) + (x.val % 3)) % 3, Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)⟩]

private def s3Block66 : Fin 9 → Point :=
  ![(0,0),(1,1),(2,2),(2,3),(3,0),(4,4),(5,5),(2,6),(6,0)]

private abbrev Row2Diag (L : Levels) : Prop :=
  ∀ a : Axis,
    L a (2, 0) = 3 ∧ L a (2, 1) = 4 ∧ L a (2, 4) = 5 ∧ L a (2, 5) = 6 ∧
    L a (2, 7) = 7 ∧ L a (2, 8) = 8 ∧ L a (2, 9) = 9

private theorem rowTwoAnchor :
    ∀ (a : Axis) (v : Label), v.val < 3 →
      ∃ x : Fin 9, (s3Block66 x).1 = 2 ∧ z3Val x a = v := by
  decide

private theorem rowTwoAnchorColumns :
    ∀ x : Fin 9, (s3Block66 x).1 = 2 →
      (s3Block66 x).2 = 2 ∨ (s3Block66 x).2 = 3 ∨ (s3Block66 x).2 = 6 := by
  decide

theorem rowTwoFar (L : Levels) (hArray : IsArray L)
    (hAnchors : ∀ x : Fin 9, ∀ a : Axis, L a (s3Block66 x) = z3Val x a)
    (c : Label) (h2 : c ≠ 2) (h3 : c ≠ 3) (h6 : c ≠ 6) (a : Axis) :
    3 ≤ (L a (2, c)).val := by
  apply Nat.le_of_not_gt
  intro hv
  obtain ⟨x, hx, hval⟩ := rowTwoAnchor a (L a (2, c)) hv
  have he : (2, c) = s3Block66 x :=
    (hArray.1 a).1 (Prod.ext hx.symm ((hAnchors x a).trans hval).symm)
  have hc : c = (s3Block66 x).2 := congrArg Prod.snd he
  rcases rowTwoAnchorColumns x hx with h | h | h
  · exact h2 (hc.trans h)
  · exact h3 (hc.trans h)
  · exact h6 (hc.trans h)

private theorem smallAxisPair :
    ∀ (a e : Axis) (v : Label), a ≠ e → v.val < 3 →
      ∃ x : Fin 9, z3Val x a = v ∧ z3Val x e = v := by
  decide

private theorem largeRowTwoValue (L : Levels) (hDiag : Row2Diag L)
    (a e : Axis) (v : Label) (hv : 3 ≤ v.val) :
    ∃ c : Label, L a (2, c) = v ∧ L e (2, c) = v := by
  have cases : ∀ v : Label, 3 ≤ v.val →
      v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 8 ∨ v = 9 := by decide
  obtain ⟨ha3, ha4, ha5, ha6, ha7, ha8, ha9⟩ := hDiag a
  obtain ⟨he3, he4, he5, he6, he7, he8, he9⟩ := hDiag e
  rcases cases v hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, ha3, he3⟩
  · exact ⟨1, ha4, he4⟩
  · exact ⟨4, ha5, he5⟩
  · exact ⟨5, ha6, he6⟩
  · exact ⟨7, ha7, he7⟩
  · exact ⟨8, ha8, he8⟩
  · exact ⟨9, ha9, he9⟩

theorem axesDistinct (L : Levels) (hArray : IsArray L)
    (hAnchors : ∀ x : Fin 9, ∀ a : Axis, L a (s3Block66 x) = z3Val x a)
    (hDiag : Row2Diag L) (p : Point) (hRow : p.1 ≠ 2)
    (hBlock : ∀ x : Fin 9, p ≠ s3Block66 x) :
    L 0 p ≠ L 1 p ∧ L 0 p ≠ L 2 p ∧ L 1 p ≠ L 2 p := by
  have pair (a e : Axis) (hae : a ≠ e) (heq : L a p = L e p) : False := by
    by_cases hSmall : (L a p).val < 3
    · obtain ⟨x, ha, he⟩ := smallAxisPair a e (L a p) hae hSmall
      have hax := (hAnchors x a).trans ha
      have hex := ((hAnchors x e).trans he).trans heq
      exact hBlock x ((hArray.2.2 a e hae).1 (Prod.ext hax.symm hex.symm))
    · have hLarge := Nat.le_of_not_gt hSmall
      obtain ⟨c, ha, he⟩ := largeRowTwoValue L hDiag a e (L a p) hLarge
      have hp : p = (2, c) :=
        (hArray.2.2 a e hae).1 (Prod.ext ha.symm (he.trans heq).symm)
      exact hRow (congrArg Prod.fst hp)
  exact ⟨pair 0 1 (by decide), pair 0 2 (by decide), pair 1 2 (by decide)⟩

end MolsTT66Distinct

theorem Conjectures.MolsTen.S3TripleTripleStabilizerNormalization : (by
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
  exact (∀ L : Levels, IsArray L →
    (∀ x : Fin 9, ∀ a : Axis, L a (s3Block66 x) = z3Val x a) →
    ∃ L' : Levels, Norm66Base L' ∧
      (∀ b c : Label, b.val ≤ 6 → c.val ≤ 6 → ((IsFar L' (b, c)) ↔ (IsFar L (b, c)))))) := by
  classical
  intro Label Axis Point Levels IsArray z3Val s3Block66 IsFar armCode Row2Diag66 Norm66Base
    L hArray hAnchors
  have anchorRow (i : Fin 9) : (s3Block66 i).1.val ≤ 6 := by
    fin_cases i <;> decide
  have anchorColumn (i : Fin 9) : (s3Block66 i).2.val ≤ 6 := by
    fin_cases i <;> decide
  have anchorSymbol (i : Fin 9) (a : Axis) : (z3Val i a).val < 3 := by
    fin_cases a <;> fin_cases i <;> decide
  -- arms in row zero, columns seven to nine (from the forced-far lemma)
  have FF := Conjectures.MolsTen.S3TripleTripleForcedFarAndArms L hArray hAnchors
  have armL (c : Label) (hc : 7 ≤ c.val) :
      (L 0 (0, c)).val < 3 ∨ (L 1 (0, c)).val < 3 ∨ (L 2 (0, c)).val < 3 :=
    (FF.2.2.2.2.1 (0, c) (Or.inr ⟨hc, show (0 : Label) ≠ 2 by decide⟩)).1
  have AC := Conjectures.MolsTen.S3ArmCodeInjectivity
  have codeNe (c d : Label) (hc : 7 ≤ c.val) (hd : 7 ≤ d.val) (hcd : c ≠ d) :
      armCode L (0, c) ≠ armCode L (0, d) :=
    ((AC L hArray).1 0 c d (armL c hc) (armL d hd)).2 hcd
  -- step 1: sort the tail columns by row-zero arm code
  obtain ⟨C, hC, hC78, hC89⟩ := MolsTT66Stab.sortTail (fun c => armCode L (0, c))
    (codeNe 7 8 (by decide) (by decide) (by decide))
    (codeNe 7 9 (by decide) (by decide) (by decide))
    (codeNe 8 9 (by decide) (by decide) (by decide))
  have hCtail (c : Label) (hc : 7 ≤ c.val) : 7 ≤ (C c).val := by
    by_contra h
    have h' : (C c).val ≤ 6 := by omega
    have hfix := hC (C c) h'
    have h2 : (C c).val = c.val := congrArg Fin.val (C.injective hfix)
    omega
  let M : Levels := fun a p => L a (p.1, C p.2)
  have hArrayM : IsArray M :=
    MolsTT66Stab.transformedArray L hArray (Equiv.refl Label) C (fun _ => Equiv.refl Label)
  have hAnchorsM (i : Fin 9) (a : Axis) : M a (s3Block66 i) = z3Val i a := by
    change L a ((s3Block66 i).1, C (s3Block66 i).2) = z3Val i a
    rw [hC _ (anchorColumn i)]
    exact hAnchors i a
  -- step 2: relabel large symbols along row two
  choose S hSmall hThreshold hDiagonal using
    MolsTT66Stab.symbolPerm M hArrayM (MolsTT66Distinct.rowTwoFar M hArrayM hAnchorsM)
  let N : Levels := fun a p => S a (M a p)
  have hArrayN : IsArray N :=
    MolsTT66Stab.transformedArray M hArrayM (Equiv.refl Label) (Equiv.refl Label) S
  have hAnchorsN (i : Fin 9) (a : Axis) : N a (s3Block66 i) = z3Val i a := by
    change S a (M a (s3Block66 i)) = z3Val i a
    rw [hAnchorsM, hSmall a _ (anchorSymbol i a)]
  have hRowN : Row2Diag66 N := by
    intro a
    exact ⟨hDiagonal a 3 (by decide), hDiagonal a 4 (by decide), hDiagonal a 5 (by decide),
      hDiagonal a 6 (by decide), hDiagonal a 7 (by decide), hDiagonal a 8 (by decide),
      hDiagonal a 9 (by decide)⟩
  have codeN (c : Label) (hc : 7 ≤ c.val) : armCode N (0, c) = armCode L (0, C c) :=
    (AC M hArrayM).2 S (fun a v hv => hSmall a v hv) (0, c) (armL (C c) (hCtail c hc))
  -- step 3: sort the tail rows by the axis-zero symbol in column zero
  have hColumn : Function.Injective (fun b : Label => N 0 (b, 0)) := by
    intro i j h
    have he : (i, (0 : Label)) = (j, 0) := by
      apply (hArrayN.2.1 0).injective
      exact Prod.ext rfl h
    exact congrArg Prod.fst he
  have rowNe (i j : Label) (hij : i ≠ j) : (N 0 (i, 0)).val ≠ (N 0 (j, 0)).val :=
    fun h => hij (hColumn (Fin.ext h))
  obtain ⟨R, hR, hR78, hR89⟩ := MolsTT66Stab.sortTail (fun b => (N 0 (b, 0)).val)
    (rowNe 7 8 (by decide)) (rowNe 7 9 (by decide)) (rowNe 8 9 (by decide))
  let F : Levels := fun a p => N a (R p.1, p.2)
  have hArrayF : IsArray F :=
    MolsTT66Stab.transformedArray N hArrayN R (Equiv.refl Label) (fun _ => Equiv.refl Label)
  have hAnchorsF (i : Fin 9) (a : Axis) : F a (s3Block66 i) = z3Val i a := by
    change N a (R (s3Block66 i).1, (s3Block66 i).2) = z3Val i a
    rw [hR _ (anchorRow i)]
    exact hAnchorsN i a
  have hOnRow (a : Axis) (b c : Label) (hb : b.val ≤ 6) : F a (b, c) = N a (b, c) := by
    change N a (R b, c) = N a (b, c)
    rw [hR b hb]
  have hRowF : Row2Diag66 F := by
    intro a
    simpa only [hOnRow a 2 _ (by decide)] using hRowN a
  have codeF (c : Label) (hc : 7 ≤ c.val) : armCode F (0, c) = armCode L (0, C c) := by
    rw [← codeN c hc]
    simp only [armCode, hOnRow _ 0 c (by decide)]
  refine ⟨F, ⟨hArrayF, hAnchorsF, hRowF, ?_, ?_, hR78, hR89,
    MolsTT66Distinct.axesDistinct F hArrayF hAnchorsF hRowF⟩, ?_⟩
  · rw [codeF 7 (by decide), codeF 8 (by decide)]
    exact hC78
  · rw [codeF 8 (by decide), codeF 9 (by decide)]
    exact hC89
  · intro b c hb hc
    simp only [IsFar, F, N, M, hR b hb, hC c hc, hThreshold]
