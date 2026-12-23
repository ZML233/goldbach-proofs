import Mathlib
import Conjectures.CenterManuscripts.SparseSingularEnumeration
import Conjectures.CenterManuscripts.PlaneAbsoluteDecision
import Conjectures.CenterManuscripts.SystemAlgebraicDecision

namespace NodalPlane
open MvPolynomial Primrec SystemOps Conjectures.CenterManuscripts
abbrev K := AlgebraicClosure ℚ
abbrev Input := List (ℤ × ℕ × ℕ)
noncomputable def pol (l : Input) :=
  (l.map (fun t => C t.1 * X 0 ^ t.2.1 * X 1 ^ t.2.2 :
    ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum

def reps (i : ℕ) : ℕ → List ℕ := Nat.rec [] (fun _ l => i :: l)
lemma repsP (i : ℕ) : Primrec (reps i) :=
  nat_rec₁ [] (list_cons.comp (const i) snd).to₂

def code (l : Input) : L :=
  l.map fun t => ((t.1,0), reps 0 t.2.1 ++ reps 1 t.2.2)

lemma codeP : Primrec code :=
  list_map Primrec.id (((fst.comp snd).pair (const 0)).pair
    (list_append.comp ((repsP 0).comp (fst.comp (snd.comp snd)))
      ((repsP 1).comp (snd.comp (snd.comp snd))))).to₂

lemma eval_reps (i n : ℕ) (a : Q) (u : List ℕ) (v : ℕ → K) :
    aeval v (P [(a,reps i n ++ u)]) = v i ^ n * aeval v (P [(a,u)]) := by
  induction n with
  | zero => simp [reps]
  | succ n ih =>
    change aeval v (P [(a,i :: (reps i n ++ u))]) = _
    rw [SystemOps.split, map_mul, aeval_X, ih, pow_succ']
    ring

lemma translate (l : Input) (v : ℕ → K) :
    aeval v (P (code l)) = aeval ![v 0, v 1] (pol l) := by
  induction l with
  | nil => simp [code,pol,P]
  | cons t l ih =>
    change aeval v (P (((t.1,0),reps 0 t.2.1 ++ reps 1 t.2.2) :: code l)) = _
    rw [SystemOps.cons,map_add,ih,eval_reps]
    have one := eval_reps 1 t.2.2 (t.1,0) [] v
    rw [List.append_nil] at one
    rw [one,SystemOps.constP]
    simp [pol,SystemOps.val]
    ring

lemma descend (l : Input)
    (h : Irreducible (MvPolynomial.map (Int.castRingHom K) (pol l))) :
    Irreducible (MvPolynomial.map (Int.castRingHom ℚ) (pol l)) := by
  let f := algebraMap ℚ K
  have e : MvPolynomial.map f (MvPolynomial.map (Int.castRingHom ℚ) (pol l)) =
      MvPolynomial.map (Int.castRingHom K) (pol l) := by
    rw [MvPolynomial.map_map]
    congr 1
  rw [← e] at h
  have localMap : IsLocalHom (MvPolynomial.map (σ := Fin 2) f) := by
    constructor
    intro x hx
    rw [MvPolynomial.isUnit_iff_totalDegree_of_isReduced] at hx ⊢
    obtain ⟨hu,hd⟩ := hx
    rw [MvPolynomial.coeff_map] at hu
    refine ⟨(isUnit_iff_ne_zero.mpr fun he => hu.ne_zero (by rw [he,map_zero])),?_⟩
    rw [totalDegree_eq_zero_iff_eq_C] at hd ⊢
    apply MvPolynomial.map_injective f f.injective
    rw [map_C, ← MvPolynomial.coeff_map]
    exact hd
  exact Irreducible.of_map (f := MvPolynomial.map f) h

open Conjectures.CenterManuscripts.PlaneAbsoluteAux

def ordinary (l : Input) : Prop :=
  ∀ x y : K, let e := aeval ![x,y] (R := ℤ)
             let f := pol l
             e f = 0 → e (pderiv 0 f) = 0 → e (pderiv 1 f) = 0 →
               e (pderiv 0 (pderiv 0 f)) * e (pderiv 1 (pderiv 1 f)) ≠
                 e (pderiv 0 (pderiv 1 f)) ^ 2

lemma ordinaryTest : ∃ b : Input → Bool, Computable b ∧ ∀ l, b l = true ↔ ordinary l := by
  obtain ⟨d,hd,ed⟩ := SparsePlaneDerivatives 0
  obtain ⟨e,he,ee⟩ := SparsePlaneDerivatives 1
  obtain ⟨m,hm,em⟩ := SparsePlaneProduct
  obtain ⟨a,ha,ea⟩ := SystemAlgebraicDecision
  let H := fun l => m (d (d l)) (e (e l)) ++ m [(-1,0,0)] (m (d (e l)) (d (e l)))
  have hp : Primrec H :=
    list_append.comp (hm.comp (hd.comp hd) (he.comp he))
      (hm.comp (const [(-1,0,0)]) (hm.comp (hd.comp he) (hd.comp he)))
  let S := fun l => [code l,code (d l),code (e l),code (H l)]
  have hs : Primrec S := list_cons.comp codeP (list_cons.comp (codeP.comp hd)
    (list_cons.comp (codeP.comp he) (list_cons.comp (codeP.comp hp) (const []))))
  refine ⟨fun l => !(a (S l)),notBoolP.to_comp.comp (ha.comp hs.to_comp),?_⟩
  intro l
  have evalH (x y : K) :
      aeval ![x,y] (pol (H l)) =
        aeval ![x,y] (pderiv 0 (pderiv 0 (pol l))) *
          aeval ![x,y] (pderiv 1 (pderiv 1 (pol l))) -
          aeval ![x,y] (pderiv 0 (pderiv 1 (pol l))) ^ 2 := by
    have add (u v : Input) : pol (u ++ v) = pol u + pol v := by simp [pol]
    have minus : pol [(-1,0,0)] = -1 := by simp [pol]
    change ∀ t, pol (d t) = pderiv 0 (pol t) at ed
    change ∀ t, pol (e t) = pderiv 1 (pol t) at ee
    change ∀ u v, pol (m u v) = pol u * pol v at em
    simp only [H,add,em,ed,ee,minus,map_mul,map_add,map_neg,map_one]
    ring
  change ∀ t, pol (d t) = pderiv 0 (pol t) at ed
  change ∀ t, pol (e t) = pderiv 1 (pol t) at ee
  change ∀ s, a s = true ↔ ∃ x : ℕ → K, ∀ t ∈ s, aeval x (P t) = 0 at ea
  rw [show (!(a (S l))) = true ↔ ¬ a (S l) = true by cases a (S l) <;> decide, ea]
  simp only [S,List.forall_mem_cons,List.not_mem_nil,
    false_implies,forall_const,and_true,translate,ed,ee,evalH,sub_eq_zero]
  constructor
  · intro h x y
    dsimp only
    intro h0 hx hy heq
    exact h ⟨fun i => if i = 0 then x else y, by simp [h0,hx,hy,heq]⟩
  · rintro h ⟨v,h0,hx,hy,heq⟩
    exact h (v 0) (v 1) h0 hx hy heq

def singular (l : Input) (u : ℚ × ℚ) : Prop :=
  aeval ![u.1,u.2] (pol l) = 0 ∧ ∀ i : Fin 2, aeval ![u.1,u.2] (pderiv i (pol l)) = 0

def absolute (l : Input) : Prop :=
  Irreducible (MvPolynomial.map (Int.castRingHom K) (pol l))

lemma rationalTest : ∃ b : Input → Bool, Computable b ∧ ∀ l,
    b l = true ↔ absolute l ∧ ¬ ∃ u, singular l u := by
  obtain ⟨a,ha,ea⟩ := PlaneAbsoluteDecision
  obtain ⟨s,hs,es⟩ := SparseSingularEnumeration
  change ∀ l, a l = true ↔ absolute l at ea
  let g := fun l => cond (a l) ((s l).map fun w => decide (w.length = 0)) (Part.some false)
  have gp : Partrec g := by
    have emptyP : Primrec₂ (fun (_ : Input) (w : List (ℚ × ℚ)) => decide (w.length = 0)) :=
      (eqBoolP.comp (Primrec.list_length.comp snd) (const 0)).to₂
    exact Partrec.cond ha (hs.map emptyP.to_comp) (Computable.const false)
  have spec (l : Input) :
      ∃ b ∈ g l, b = true ↔ absolute l ∧ ¬ ∃ u, singular l u := by
    unfold g
    cases h : a l with
    | false =>
      have ne : ¬ absolute l := fun t => Bool.false_ne_true (h.symm.trans ((ea l).mpr t))
      exact ⟨false, Part.mem_some _, by simp [ne]⟩
    | true =>
      have irr := (ea l).mp h
      obtain ⟨w,hw,_,equiv⟩ := es l (descend l irr)
      change ∀ u, u ∈ w ↔ singular l u at equiv
      refine ⟨_, Part.mem_map (fun w => decide (w.length = 0)) hw, ?_⟩
      rw [decide_eq_true_eq,List.length_eq_zero_iff, and_iff_right irr]
      simp only [← equiv]
      cases w <;> simp
  choose b mem correct using spec
  exact ⟨b,gp.of_eq (fun l => Part.eq_some_iff.mpr (mem l)),correct⟩

end NodalPlane

open NodalPlane Conjectures.CenterManuscripts.PlaneAbsoluteAux

theorem Conjectures.CenterManuscripts.PlaneNodalTest : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let absq := fun l => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)); let bad := fun l (u : ℚ × ℚ) => u ∈ Z l ∧ ∀ i : Fin 2, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.pderiv i (poly l)) = 0; let K := AlgebraicClosure ℚ; let D := fun (i : Fin 2) (f : MvPolynomial (Fin 2) ℤ) => MvPolynomial.pderiv i f; let nodes := fun l => ∀ x y : K, let e := MvPolynomial.aeval ![x,y] (R := ℤ); let f := poly l; e f = 0 → e (D 0 f) = 0 → e (D 1 f) = 0 → e (D 0 (D 0 f)) * e (D 1 (D 1 f)) ≠ (e (D 0 (D 1 f)))^2; ∃ F : List (ℤ × ℕ × ℕ) → Bool, Computable F ∧ ∀ l, (F l = true ↔ absq l ∧ nodes l ∧ ¬ ∃ u, bad l u)) := by
  classical
  obtain ⟨f,hf,sf⟩ := ordinaryTest
  obtain ⟨g,hg,sg⟩ := rationalTest
  refine ⟨fun l => f l && g l, andBoolP.to_comp.comp hf hg, ?_⟩
  intro l
  change (f l && g l) = true ↔ absolute l ∧ ordinary l ∧ ¬ ∃ u, singular l u
  rw [Bool.and_eq_true,sf,sg,and_left_comm]
