import Mathlib

import Conjectures.CenterManuscripts.SparseEliminantSearch
import Conjectures.CenterManuscripts.HilbertHeightEnumeration
import Conjectures.CenterManuscripts.EliminationRationalBox
import Conjectures.CenterManuscripts.SparsePlaneDerivatives
import Conjectures.CenterManuscripts.SparsePlaneProduct

open MvPolynomial Primrec HilbertEnumeration
namespace SingularPoints

abbrev T := List (ℤ × ℕ × ℕ)
abbrev Cert := List (ℤ × ℕ) × T × T × T
noncomputable def U (w : List (ℤ × ℕ)) :=
  (w.map (fun t => Polynomial.C t.1 * Polynomial.X ^ t.2 : ℤ × ℕ → Polynomial ℤ)).sum

def weight (w : List (ℤ × ℕ)) := (w.map (fun t => t.1.natAbs)).sum
theorem weightP : Primrec weight := by
  have hi : Primrec (fun z : ℤ => z.natAbs) :=
    (HilbertRationalCodec.prim_unsigned.comp Primrec.encode).of_eq (by
      intro z
      exact HilbertRationalCodec.unsigned_int z)
  exact list_sum (list_map Primrec.id ((hi.comp fst).comp snd).to₂)

lemma bound (w : List (ℤ × ℕ)) (n : ℕ) : ((U w).coeff n).natAbs ≤ weight w := by
  induction w with
  | nil => simp [U,weight]
  | cons t w ih =>
    change ((Polynomial.C t.1 * Polynomial.X ^ t.2 + U w).coeff n).natAbs ≤
      t.1.natAbs + weight w
    rw [Polynomial.coeff_add,Polynomial.coeff_C_mul_X_pow]
    apply (Int.natAbs_add_le _ _).trans
    exact Nat.add_le_add (by split <;> simp) ih

lemma rootBound (w : List (ℤ × ℕ)) (x : ℚ) (ne : U w ≠ 0)
    (h : Polynomial.aeval x (U w) = 0) :
    x.num.natAbs ≤ weight w ∧ x.den ≤ weight w := by
  obtain ⟨a,b⟩ := Conjectures.CenterManuscripts.EliminationRationalBox (U w) x ne h
  exact ⟨a.trans (bound w (U w).natTrailingDegree),b.trans (bound w (U w).natDegree)⟩

def both (f g : T →. Cert) (F : T → T) (l : T) :=
  (f l).bind (fun a => (g l).map (fun b => enumerate (weight a.1 + weight b.1) (F l)))

lemma bothP (f g : T →. Cert) (F : T → T) (hf : Partrec f) (hg : Partrec g)
    (hF : Primrec F) : Partrec (both f g F) := by
  have H : Primrec₂ (fun z : T × Cert => fun b : Cert =>
      enumerate (weight z.2.1 + weight b.1) (F z.1)) :=
    (prim_enumerate.comp (nat_add.comp
      (weightP.comp (fst.comp (snd.comp fst))) (weightP.comp (fst.comp snd)))
      (hF.comp (fst.comp fst))).to₂
  exact hf.bind ((hg.comp Computable.fst).map H.to_comp)

end SingularPoints

open SingularPoints
theorem Conjectures.CenterManuscripts.SparseSingularEnumeration : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let p := fun l => MvPolynomial.map (Int.castRingHom ℚ) (poly l); ∃ s : List (ℤ × ℕ × ℕ) →. List (ℚ × ℚ), Partrec s ∧ ∀ l, Irreducible (p l) → ∃ w ∈ s l, w.Nodup ∧ ∀ u, (u ∈ w ↔ MvPolynomial.aeval ![u.1,u.2] (poly l) = 0 ∧ ∀ i : Fin 2, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.pderiv i (poly l)) = 0)) := by
  classical
  intro poly p
  obtain ⟨d,hd,ed⟩ := Conjectures.CenterManuscripts.SparsePlaneDerivatives 0
  obtain ⟨e,he,ee⟩ := Conjectures.CenterManuscripts.SparsePlaneDerivatives 1
  obtain ⟨m,hm,em⟩ := Conjectures.CenterManuscripts.SparsePlaneProduct
  change ∀ x y, poly (m x y) = poly x * poly y at em
  change ∀ x, poly (d x) = pderiv 0 (poly x) at ed
  change ∀ x, poly (e x) = pderiv 1 (poly x) at ee
  let F : T → T := fun l => (m l l ++ m (d l) (d l)) ++ m (e l) (e l)
  have hF : Primrec F := list_append.comp
    (list_append.comp (hm.comp Primrec.id Primrec.id) (hm.comp hd hd)) (hm.comp he he)
  obtain ⟨f,hf,sf⟩ := Conjectures.CenterManuscripts.SparseEliminantSearch 0
  obtain ⟨g,hg,sg⟩ := Conjectures.CenterManuscripts.SparseEliminantSearch 1
  refine ⟨both f g F, bothP f g F hf hg hF, ?_⟩
  intro l hl
  obtain ⟨a,ha,na,ea⟩ := sf l hl
  obtain ⟨b,hb,nb,eb⟩ := sg l hl
  let B := weight a.1 + weight b.1
  refine ⟨enumerate B (F l), Part.mem_bind_iff.mpr ⟨a,ha,Part.mem_map _ hb⟩,
    enumerate_nodup _ _, ?_⟩
  intro u
  let v : Fin 2 → ℚ := ![u.1,u.2]
  let φ : MvPolynomial (Fin 2) ℤ →ₐ[ℤ] ℚ := aeval v
  have evalF : evaluateRational (F l) u = 0 ↔
      φ (poly l) = 0 ∧ ∀ i : Fin 2, φ (pderiv i (poly l)) = 0 := by
    rw [← HilbertHeightAssembly.eval_agree]
    change φ (poly (F l)) = 0 ↔ _
    have add (x y) : poly (x ++ y) = poly x + poly y := by simp [poly]
    simp only [F,add,em,ed,ee,map_add,map_mul]
    constructor
    · intro h
      have t := mul_self_nonneg (φ (poly l))
      have t0 := mul_self_nonneg (φ (pderiv 0 (poly l)))
      have t1 := mul_self_nonneg (φ (pderiv 1 (poly l)))
      constructor
      · nlinarith
      intro i
      fin_cases i <;> norm_num <;> nlinarith
    · rintro ⟨h,k⟩
      simp [h,k]
  constructor
  · exact fun hu => evalF.mp (root_of_mem hu)
  rintro ⟨z,dz⟩
  change φ (poly l) = 0 at z
  change ∀ i : Fin 2, φ (pderiv i (poly l)) = 0 at dz
  let ψ : MvPolynomial (Fin 2) ℚ →ₐ[ℤ] ℚ := (MvPolynomial.eval v).toIntAlgHom
  have diag (q : MvPolynomial (Fin 2) ℤ) :
      ψ (MvPolynomial.map (Int.castRingHom ℚ) q) = φ q :=
    MvPolynomial.eval_map (Int.castRingHom ℚ) v q
  have zz : ψ (p l) = 0 := (diag (poly l)).trans z
  have dd (i) : ψ (pderiv i (p l)) = 0 := by
    unfold p
    rw [pderiv_map,diag,dz]
  have aux (c : Cert) (i : Fin 2) (n : U c.1 ≠ 0)
      (h : Polynomial.aeval (X i : MvPolynomial (Fin 2) ℚ) (U c.1) =
        p c.2.1 * p l + p c.2.2.1 * pderiv 0 (p l) + p c.2.2.2 * pderiv 1 (p l)) :
      (v i).num.natAbs ≤ weight c.1 ∧ (v i).den ≤ weight c.1 := by
    apply rootBound _ _ n
    have t := congrArg ψ h
    rw [← Polynomial.aeval_algHom_apply, show ψ (X i) = v i from MvPolynomial.eval_X i] at t
    simpa only [map_add,map_mul,zz,dd,mul_zero,add_zero] using t
  have x := aux a 0 na ea
  have y := aux b 1 nb eb
  exact mem_of_root_in_box (evalF.mpr ⟨z,dz⟩)
    (x.1.trans (Nat.le_add_right _ _)) (x.2.trans (Nat.le_add_right _ _))
    (y.1.trans (Nat.le_add_left _ _)) (y.2.trans (Nat.le_add_left _ _))
