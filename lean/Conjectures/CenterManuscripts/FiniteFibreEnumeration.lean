import Mathlib
import Conjectures.CenterManuscripts.SparseSingularEnumeration
import Conjectures.CenterManuscripts.PlaneAbsoluteDecision.PolyCodecs
import Conjectures.CenterManuscripts.SystemAlgebraicDecision

/-!
For finite fibres, one integral polynomial can annihilate every coordinate.
For each coordinate a unit-ideal certificate verifies that the system cannot
have a solution where this polynomial is nonzero. The rational root bound
then makes a finite exhaustive search possible.
-/
namespace FiniteFibres
open MvPolynomial Primrec SystemOps HilbertRationalCodec HilbertExactEvaluation
open Conjectures.CenterManuscripts Conjectures.CenterManuscripts.PlaneAbsoluteAux

abbrev K := AlgebraicClosure ℚ
abbrev Terms := List (ℚ × List ℕ)
abbrev Input := ℕ × List Terms
abbrev Raw := List (ℕ × List ℕ)
abbrev Box := List ℕ
abbrev Proof := List (L × L)
abbrev Cert := List Raw × UPolyZ × List Proof

noncomputable def poly (l : Terms) : A :=
  (l.map (fun t => monomial (t.2 : Multiset ℕ).toFinsupp t.1 : ℚ × List ℕ → A)).sum

def roots (E : Type) [Field E] [Algebra ℚ E] (s : Input) : Set (ℕ → E) :=
  {x | (∀ i, s.1 ≤ i → x i = 0) ∧ ∀ l ∈ s.2, aeval x (poly l) = 0}

def rat (k : ℕ) : ℚ :=
  if valid k then Denumerable.ofNat ℚ (denseIndex k) else 0
lemma ratP : Primrec rat :=
  Primrec.ite valid_computable ((Primrec.ofNat ℚ).comp denseIndex_computable) (const 0)
lemma rat_raw (q : ℚ) : rat (rawCode q) = q := by
  unfold rat
  rw [ite_eq_left (rawCode_valid q), ← denseIndex_encode, Denumerable.ofNat_encode]

def frac (k : ℕ) : Q :=
  if valid k then (((splitInt k.unpair.1).1 : ℤ) - (splitInt k.unpair.1).2, k.unpair.2-1)
  else (0,0)
lemma fracP : Primrec frac :=
  Primrec.ite valid_computable
    ((SparseArithmetic.diffP.comp (fst.comp (prim_splitInt.comp (fst.comp Primrec.unpair)))
      (snd.comp (prim_splitInt.comp (fst.comp Primrec.unpair)))).pair
        (nat_sub.comp (snd.comp Primrec.unpair) (const 1))) (const (0,0))

lemma frac_eq (k : ℕ) : val (frac k) = rat k := by
  by_cases h : valid k
  · obtain ⟨q,rfl⟩ := (valid_range k).mp h
    rw [rat_raw,frac,ite_eq_left h]
    simp only [val,rawCode,Nat.unpair_pair,Int.cast_sub,Int.cast_natCast]
    rw [← Nat.cast_add_one, Nat.sub_add_cancel q.den_pos]
    change signedValue (splitInt (Equiv.intEquivNat q.num)) / q.den = _
    rw [signedValue_encode,Rat.num_div_den]
  · simp [rat,frac,h,val]

def decodeRow (l : Raw) : Terms := l.map fun t => (rat t.1,t.2)
def row (l : Raw) : L := l.map fun t => (frac t.1,t.2)
lemma decodeP : Primrec decodeRow :=
  list_map Primrec.id ((ratP.comp (fst.comp snd)).pair (snd.comp snd)).to₂
lemma rowP : Primrec row :=
  list_map Primrec.id ((fracP.comp (fst.comp snd)).pair (snd.comp snd)).to₂

lemma row_eq (l : Raw) : P (row l) = poly (decodeRow l) := by
  simp [P,row,poly,decodeRow,List.map_map,Function.comp_def,frac_eq,key]

lemma allRows (s : Input) : ∃ z : List Raw, z.map decodeRow = s.2 := by
  let enc := fun l : Terms => l.map fun t => (rawCode t.1,t.2)
  refine ⟨s.2.map enc, ?_⟩
  have h : decodeRow ∘ enc = id := by
    funext l
    simp [decodeRow,enc,List.map_map,Function.comp_def,rat_raw]
  rw [List.map_map,h,List.map_id]

def clipVar (i : ℕ) : L := [((1,0),[i])]
lemma clipVarP : Primrec clipVar :=
  list_cons.comp ((const (1,0)).pair (list_cons.comp Primrec.id (const []))) (const [])

def clip (n : ℕ) := (List.range n).map clipVar
lemma clipP : Primrec clip := list_map list_range (clipVarP.comp snd).to₂

lemma clipEq (n i : ℕ) : P ((clip n).getD i []) = if i < n then X i else 0 := by
  by_cases h : i < n
  · have e : (clip n).getD i [] = clipVar i := by
      simp [clip,List.getD,h]
    rw [e,ite_eq_left h]
    unfold clipVar
    rw [SystemOps.split,SystemOps.constP]
    simp [val]
  · have e : (clip n).getD i [] = [] := by
      simp [clip,List.getD,not_lt.mp h]
    rw [e,ite_eq_right h, SystemOps.nil]

noncomputable def cut (n : ℕ) (x : ℕ → K) (i : ℕ) := if i < n then x i else 0
lemma clip_eval (l : Raw) (n : ℕ) (x : ℕ → K) :
    aeval x (P (subAll (clip n) (row l))) = aeval (cut n x) (poly (decodeRow l)) := by
  rw [substEq,row_eq,← AlgHom.comp_apply,comp_aeval]
  congr 2
  funext i
  rw [clipEq,cut]
  split <;> simp

def repeatIndex (i : ℕ) : ℕ → List ℕ := Nat.rec [] (fun _ l => i :: l)
lemma repP : Primrec₂ repeatIndex :=
  nat_rec (const []) (list_cons.comp fst (snd.comp snd)).to₂

def insertU (i : ℕ) (w : UPolyZ) : L :=
  w.map fun t => ((t.1,0),repeatIndex i t.2)
lemma insertP : Primrec₂ insertU :=
  (list_map snd (((fst.comp snd).pair (const 0)).pair
    (repP.comp (fst.comp fst) (snd.comp snd))).to₂).to₂

lemma evalTerm (a : ℤ) (i m : ℕ) (x : ℕ → K) :
    aeval x (P [((a,0),repeatIndex i m)]) = (a : K) * x i ^ m := by
  induction m with
  | zero =>
    change aeval x (P [((a,0),[])]) = _
    rw [constP]
    simp [val]
  | succ m ih =>
    change aeval x (P [((a,0),i :: repeatIndex i m)]) = _
    rw [SystemOps.split,map_mul,aeval_X,ih,pow_succ]
    ring

lemma insertEval (w : UPolyZ) (i : ℕ) (x : ℕ → K) :
    aeval x (P (insertU i w)) = Polynomial.aeval (x i) (evalUZ w) := by
  induction w with
  | nil => simp [P,insertU,evalUZ]
  | cons t w ih =>
    change aeval x (P (((t.1,0),repeatIndex i t.2) :: insertU i w)) =
      Polynomial.aeval (x i) (Polynomial.C t.1 * Polynomial.X ^ t.2 + evalUZ w)
    rw [SystemOps.cons,map_add,evalTerm,ih]
    simp

def excludeRoot (n i : ℕ) (w : UPolyZ) : L :=
  ((-1,0),[]) :: SystemOps.mul (clipVar n) (insertU i w)

lemma excludeEval (n i : ℕ) (w : UPolyZ) (x : ℕ → K) :
    aeval x (P (excludeRoot n i w)) = 0 ↔
      x n * Polynomial.aeval (x i) (evalUZ w) = 1 := by
  unfold excludeRoot clipVar
  rw [SystemOps.cons,constP,valmul,SystemOps.split,constP,map_add,map_mul,insertEval]
  simp [val,neg_add_eq_zero]
  exact eq_comm

def system (n : ℕ) (c : Cert) (i : ℕ) : List L :=
  excludeRoot n i c.2.1 :: c.1.map (fun u => subAll (clip n) (row u))

lemma emptiness (l : List L) : (∃ p, checkUnit l p) ↔
    ¬ ∃ x : ℕ → K, ∀ t ∈ l, aeval x (P t) = 0 := by
  have h : Ideal.span (gens l : Set A) ≠ ⊤ ↔
      ∃ x : ℕ → K, ∀ t ∈ l, aeval x (P t) = 0 := by
    rw [GeometricFiniteSystem]
    simp [gens]
  rw [unitOk,← h,not_ne_iff]

lemma certified (s : Input) (c : Cert) (hc : c.1.map decodeRow = s.2)
    (i : ℕ) (hi : i < s.1) :
    (∃ p, checkUnit (system s.1 c i) p) ↔
      ∀ x ∈ roots K s, Polynomial.aeval (x i) (evalUZ c.2.1) = 0 := by
  rw [emptiness]
  constructor
  · intro none x hx
    by_contra h
    let y := Function.update x s.1 (Polynomial.aeval (x i) (evalUZ c.2.1))⁻¹
    have ey : cut s.1 y = x := by
      funext j
      unfold cut
      split
      · rename_i hj
        exact Function.update_of_ne hj.ne _ _
      · rename_i hj
        exact (hx.1 j (le_of_not_gt hj)).symm
    apply none
    refine ⟨y,?_⟩
    rw [system,List.forall_mem_cons,excludeEval]
    refine ⟨?_,?_⟩
    · simp only [y,Function.update_self,Function.update_of_ne hi.ne,inv_mul_cancel₀ h]
    · intro l hl
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hl
      rw [clip_eval,ey]
      exact hx.2 _ (hc ▸ List.mem_map.mpr ⟨r,hr,rfl⟩)
  · rintro h ⟨x,hx⟩
    rw [system,List.forall_mem_cons,excludeEval] at hx
    have root : cut s.1 x ∈ roots K s := by
      refine ⟨fun j hj => ite_eq_right (not_lt.mpr hj),?_⟩
      intro l hl
      rw [← hc] at hl
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hl
      rw [← clip_eval]
      exact hx.2 _ (List.mem_map.mpr ⟨r,hr,rfl⟩)
    have z := h _ root
    rw [cut,ite_eq_left hi] at z
    exact zero_ne_one (α := K) (by simpa [z] using hx.1)

def validCert (s : Input) (c : Cert) : Prop :=
  c.1.map decodeRow = s.2 ∧ eqUZB c.2.1 [] = false ∧
    ∀ i ∈ List.range s.1, ∃ p ∈ c.2.2, checkUnit (system s.1 c i) p

lemma certP : PrimrecRel validCert := by
  have build : Primrec₂ (fun i : ℕ => fun z : Input × Cert => system z.1.1 z.2 i) := by
    have a : Primrec (fun u : ℕ × Input × Cert =>
        excludeRoot u.2.1.1 u.1 u.2.2.2.1) :=
      list_cons.comp (const ((-1,0),[]))
        (mulP.comp (clipVarP.comp (fst.comp (fst.comp snd)))
          (insertP.comp fst (fst.comp (snd.comp (snd.comp snd)))))
    exact (list_cons.comp a
      (list_map (fst.comp (snd.comp snd))
        (subAllP.comp (clipP.comp (fst.comp (fst.comp (snd.comp fst)))) (rowP.comp snd)).to₂)).to₂
  have u : PrimrecRel (fun p : Proof => fun z : ℕ × Input × Cert =>
      checkUnit (system z.2.1.1 z.2.2 z.1) p) :=
    unitP.comp₂ (build.comp₂ (fst.comp₂ .right) (snd.comp₂ .right)) .left
  have v : PrimrecRel (fun i : ℕ => fun z : Input × Cert =>
      ∃ p ∈ z.2.2.2, checkUnit (system z.1.1 z.2 i) p) :=
    u.exists_mem_list.comp₂ (snd.comp₂ (snd.comp₂ (snd.comp₂ .right))) Primrec₂.pair
  exact (Primrec.eq.comp (list_map (fst.comp snd) (decodeP.comp snd).to₂) (snd.comp fst)).and
    ((Primrec.eq.comp (prim_eqUZB.comp (fst.comp (snd.comp snd)) (const [])) (const false)).and
      (v.forall_mem_list.comp (list_range.comp (fst.comp fst)) Primrec.id))

lemma nonzero (w : UPolyZ) : eqUZB w [] = false ↔ evalUZ w ≠ 0 := by
  rw [← Bool.not_eq_true, eqUZB_iff]
  simp [evalUZ]

lemma annihilate (s : Input) (h : (roots K s).Finite) :
    ∃ w : UPolyZ, evalUZ w ≠ 0 ∧ ∀ x ∈ roots K s, ∀ i < s.1,
      Polynomial.aeval (x i) (evalUZ w) = 0 := by
  classical
  have alg (u : K) : IsAlgebraic ℤ u := by
    rw [IsFractionRing.isAlgebraic_iff ℤ ℚ K]
    exact Algebra.IsAlgebraic.isAlgebraic u
  choose f hn hr using alg
  let S := h.toFinset ×ˢ Finset.range s.1
  let g := fun t : (ℕ → K) × ℕ => f (t.1 t.2)
  obtain ⟨w,hw⟩ := exists_UPolyZ_of_poly (∏ t ∈ S, g t)
  refine ⟨w, ?_, ?_⟩
  · rw [hw]
    exact Finset.prod_ne_zero_iff.mpr fun t _ => hn _
  · intro x hx i hi
    rw [hw,map_prod]
    exact Finset.prod_eq_zero (i := (x,i)) (by simp [S,hx,hi]) (hr _)

lemma existsCert (s : Input) (h : (roots K s).Finite) : ∃ c, validCert s c := by
  classical
  obtain ⟨z,hz⟩ := allRows s
  obtain ⟨w,nw,hw⟩ := annihilate s h
  have goal (i : Fin s.1) : ∃ p, checkUnit (system s.1 (z,w,[]) i) p :=
    (certified s (z,w,[]) hz i i.isLt).mpr (fun x hx => hw x hx i i.isLt)
  choose f hf using goal
  refine ⟨(z,w,List.ofFn f),hz,(nonzero w).mpr nw,?_⟩
  intro i hi
  let j : Fin s.1 := ⟨i,List.mem_range.mp hi⟩
  exact ⟨f j,List.mem_ofFn.mpr ⟨j,rfl⟩,hf j⟩

def coords (r : Box) : List ℚ := r.map rat
def point (w : List ℚ) (i : ℕ) := w.getD i 0
def specialize (r : Box) : List L := r.map fun k => [(frac k,[])]
lemma specP : Primrec specialize :=
  list_map Primrec.id (list_cons.comp ((fracP.comp snd).pair (const [])) (const [])).to₂
lemma coordP : Primrec coords := list_map Primrec.id (ratP.comp snd).to₂

lemma constSpec (r : Box) (i : ℕ) :
    P ((specialize r).getD i []) = C (point (coords r) i) := by
  unfold specialize point coords
  by_cases h : i < r.length
  · simp [List.getD,h,constP,frac_eq]
  · simp [List.getD,not_lt.mp h,SystemOps.nil]

lemma evalAtPoint (l : Raw) (r : Box) :
    P (subAll (specialize r) (row l)) = P [] ↔
      aeval (point (coords r)) (poly (decodeRow l)) = 0 := by
  rw [substEq,row_eq,SystemOps.nil]
  simp_rw [constSpec]
  let f := Algebra.ofId ℚ A
  have e : (fun i => (C (point (coords r) i) : A)) =
      fun i => f (point (coords r) i) := rfl
  rw [e,← comp_aeval, AlgHom.comp_apply]
  exact MvPolynomial.C_eq_zero

def passes (r : Box) (z : List Raw) : Prop :=
  ∀ l ∈ z, P (subAll (specialize r) (row l)) = P []
lemma passesP : PrimrecRel passes := by
  have t : PrimrecRel (fun l : Raw => fun r : Box =>
      P (subAll (specialize r) (row l)) = P []) :=
    sameP.comp₂ (subAllP.comp₂ (specP.comp₂ .right) (rowP.comp₂ .left)) (const []).to₂
  exact t.forall_mem_list.comp₂ .right .left

lemma passesIff (r : Box) (s : Input) (c : Cert) (hc : validCert s c)
    (hr : r.length = s.1) :
    passes r c.1 ↔ point (coords r) ∈ roots ℚ s := by
  have vanish (i) (hi : s.1 ≤ i) : point (coords r) i = 0 := by
    simp [point,coords,List.getD,hr,hi]
  change _ ↔ _ ∧ ∀ l ∈ s.2, aeval (point (coords r)) (poly l) = 0
  rw [and_iff_right vanish,← hc.1]
  simp only [passes,List.forall_mem_map,evalAtPoint]

def grid (b : ℕ) : ℕ → List Box :=
  Nat.rec [[]] (fun _ old => (List.range b).flatMap fun j => old.map (j :: ·))

lemma gridP : Primrec₂ grid := by
  exact nat_rec (const [[]]) (list_flatMap (list_range.comp fst)
    (list_map (snd.comp (snd.comp fst)) (list_cons.comp (snd.comp fst) snd).to₂).to₂).to₂

lemma grid_iff (r : Box) (n b : ℕ) :
    r ∈ grid b n ↔ r.length = n ∧ ∀ k ∈ r, k < b := by
  induction n generalizing r with
  | zero => cases r <;> simp [grid]
  | succ n ih =>
    change r ∈ (List.range b).flatMap (fun j => (grid b n).map (j :: ·)) ↔ _
    cases r <;> simp [List.mem_flatMap,ih]
    tauto

def uniqueRows (a : List (List ℚ)) :=
  a.foldr (fun w t => if w ∈ t then t else w :: t) []

lemma uniqueP : Primrec uniqueRows := by
  have memP : PrimrecRel (fun x : List ℚ => fun l : List (List ℚ) => x ∈ l) := by
    refine (Primrec.eq.exists_mem_list.comp₂ .right .left).of_eq ?_
    intro x l
    simp
  exact list_foldr Primrec.id (const [])
    (Primrec.ite (memP.comp (fst.comp snd) (snd.comp snd)) (snd.comp snd)
      (list_cons.comp (fst.comp snd) (snd.comp snd))).to₂

lemma unique_ok (a : List (List ℚ)) :
    (uniqueRows a).Nodup ∧ ∀ w, w ∈ uniqueRows a ↔ w ∈ a := by
  induction a with
  | nil => simp [uniqueRows]
  | cons x a ih =>
    change (if x ∈ uniqueRows a then uniqueRows a else x :: uniqueRows a).Nodup ∧
      ∀ w, w ∈ (if x ∈ uniqueRows a then uniqueRows a else x :: uniqueRows a) ↔ _
    split
    · rename_i hx
      refine ⟨ih.1, fun w => ?_⟩
      rw [ih.2,List.mem_cons]
      exact ⟨Or.inr, fun h => h.elim (fun e => e.symm ▸ (ih.2 x).mp hx) (fun h => h)⟩
    · rename_i hx
      exact ⟨List.nodup_cons.mpr ⟨hx,ih.1⟩,fun w => by simp only [List.mem_cons,ih.2]⟩

def limit (w : UPolyZ) :=
  Nat.pair (2 * SingularPoints.weight w + 1) (SingularPoints.weight w) + 1
lemma limitP : Primrec limit :=
  succ.comp (Primrec₂.natPair.comp
    (succ.comp (nat_mul.comp (const 2) SingularPoints.weightP)) SingularPoints.weightP)

lemma codeBound (w : UPolyZ) (q : ℚ)
    (hne : evalUZ w ≠ 0) (he : Polynomial.aeval q (evalUZ w) = 0) :
    rawCode q < limit w := by
  obtain ⟨hn,hd⟩ := SingularPoints.rootBound w q hne he
  let b := SingularPoints.weight w
  have hs : Equiv.intEquivNat q.num ≤ 2*b+1 := by
    change q.num.natAbs ≤ b at hn
    generalize q.num = z at hn ⊢
    cases z with
    | ofNat t =>
      change t ≤ b at hn
      change 2*t ≤ 2*b+1
      omega
    | negSucc t =>
      change t+1 ≤ b at hn
      change 2*t+1 ≤ 2*b+1
      omega
  have l : StrictMono (fun i => Nat.pair i q.den) := fun _ _ h => Nat.pair_lt_pair_left _ h
  have r : StrictMono (Nat.pair (2*b+1)) := fun _ _ h => Nat.pair_lt_pair_right _ h
  exact Nat.lt_succ_of_le ((l.monotone hs).trans (r.monotone hd))

lemma height (s : Input) (c : Cert) (hc : validCert s c)
    (x : ℕ → ℚ) (hx : x ∈ roots ℚ s) (i : ℕ) (hi : i < s.1) :
    rawCode (x i) < limit c.2.1 := by
  let f := Algebra.ofId ℚ K
  have hy : (fun j => f (x j)) ∈ roots K s := by
    refine ⟨fun j hj => (congrArg f (hx.1 j hj)).trans (map_zero f),?_⟩
    intro l hl
    rw [← comp_aeval,AlgHom.comp_apply,hx.2 l hl,map_zero]
  obtain ⟨p,_,hp⟩ := hc.2.2 i (List.mem_range.mpr hi)
  have h := (certified s c hc.1 i hi).mp ⟨p,hp⟩ _ hy
  let g := (algebraMap ℚ K).toIntAlgHom
  change Polynomial.aeval (g (x i)) (evalUZ c.2.1) = 0 at h
  rw [Polynomial.aeval_algHom_apply] at h
  exact codeBound _ _ ((nonzero _).mp hc.2.1) (g.injective (h.trans (map_zero g).symm))

open scoped Classical in
noncomputable def output (s : Input) (c : Cert) :=
  uniqueRows (((grid (limit c.2.1) s.1).filter (fun r => decide (passes r c.1))).map coords)

lemma outputP : Primrec₂ output := by
  classical
  exact (uniqueP.comp (list_map
    (passesP.listFilter.comp
      (gridP.comp (limitP.comp (fst.comp (snd.comp snd))) (fst.comp fst)) (fst.comp snd))
    (coordP.comp snd).to₂)).to₂

lemma output_ok (s : Input) (c : Cert) (hc : validCert s c) :
    (output s c).Nodup ∧ (∀ w ∈ output s c, w.length = s.1) ∧
    ∀ w : List ℚ, w ∈ output s c ↔ w.length = s.1 ∧ point w ∈ roots ℚ s := by
  classical
  have good (w : List ℚ) : w ∈ output s c ↔ w.length = s.1 ∧ point w ∈ roots ℚ s := by
    rw [output,(unique_ok _).2,List.mem_map]
    constructor
    · rintro ⟨r,hr,rfl⟩
      obtain ⟨hg,hp⟩ := List.mem_filter.mp hr
      have len := ((grid_iff ..).mp hg).1
      exact ⟨by simpa [coords] using len, (passesIff r s c hc len).mp (of_decide_eq_true hp)⟩
    · rintro ⟨len,hroot⟩
      let r := w.map rawCode
      have er : coords r = w := by simp [coords,r,List.map_map,Function.comp_def,rat_raw]
      have hl : r.length = s.1 := by simp [r,len]
      refine ⟨r,List.mem_filter.mpr ⟨(grid_iff ..).mpr ⟨hl,?_⟩,
        decide_eq_true ((passesIff r s c hc hl).mpr (by rwa [er]))⟩,er⟩
      intro k hk
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hk
      obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hq
      have hh := height s c hc (point w) hroot i (hi.trans_eq len)
      rwa [point,List.getD_eq_getElem w 0 hi] at hh
  exact ⟨(unique_ok _).1,fun w hw => ((good w).mp hw).1,good⟩

noncomputable def readCert (k : ℕ) : Cert :=
  (Encodable.decode (α := Cert) k).getD default
lemma readP : Primrec readCert := Primrec.option_getD_default.comp Primrec.decode

open scoped Classical in
noncomputable def tryCert (s : Input) (k : ℕ) : Option (List (List ℚ)) :=
  if validCert s (readCert k) then some (output s (readCert k)) else none
lemma tryP : Primrec₂ tryCert := by
  classical
  exact (Primrec.ite (certP.comp fst (readP.comp snd))
    (option_some.comp (outputP.comp fst (readP.comp snd))) (const none)).to₂

lemma found (s : Input) (hs : (roots K s).Finite) :
    ∃ w ∈ Nat.rfindOpt (tryCert s), w.Nodup ∧ (∀ t ∈ w, t.length = s.1) ∧
      ∀ t : List ℚ, t ∈ w ↔ t.length = s.1 ∧ point t ∈ roots ℚ s := by
  classical
  obtain ⟨c,hc⟩ := existsCert s hs
  have dom : (Nat.rfindOpt (tryCert s)).Dom := by
    refine Nat.rfindOpt_dom.mpr ⟨Encodable.encode c, output s c, ?_⟩
    have eq : readCert (Encodable.encode c) = c := by
      unfold readCert
      rw [Encodable.encodek]
      rfl
    rw [tryCert,eq,ite_eq_left hc]
    exact Option.mem_some.mpr rfl
  obtain ⟨v,mem⟩ := Part.dom_iff_mem.mp dom
  refine ⟨_, mem, ?_⟩
  obtain ⟨k,hk⟩ := Nat.rfindOpt_spec mem
  unfold tryCert at hk
  split at hk
  · rename_i good
    rw [← Option.mem_some_iff.mp hk]
    exact output_ok s (readCert k) good
  · simp at hk

end FiniteFibres

open FiniteFibres in
theorem Conjectures.CenterManuscripts.FiniteFibreEnumeration : (by
  classical
  exact let T := List (ℚ × List ℕ); let S := ℕ × List T; let P := fun l : T => (l.map (fun t => MvPolynomial.monomial (t.2 : Multiset ℕ).toFinsupp t.1 : ℚ × List ℕ → MvPolynomial ℕ ℚ)).sum; let A := (fun s : S => {x : ℕ → AlgebraicClosure ℚ | (∀ i, s.1 ≤ i → x i = 0) ∧ (∀ l ∈ s.2, MvPolynomial.aeval x (P l) = 0)}); let B := (fun s : S => {x : ℕ → ℚ | (∀ i, s.1 ≤ i → x i = 0) ∧ (∀ l ∈ s.2, MvPolynomial.aeval x (P l) = 0)}); ∃ f : S →. List (List ℚ), Partrec f ∧ ∀ s, (A s).Finite → ∃ v ∈ f s, v.Nodup ∧ (∀ w ∈ v, w.length = s.1) ∧ ∀ w : List ℚ, (w ∈ v ↔ w.length = s.1 ∧ (fun i => w.getD i 0) ∈ B s)) := by
  classical
  exact ⟨fun s => Nat.rfindOpt (tryCert s), Partrec.rfindOpt tryP.to_comp, found⟩
