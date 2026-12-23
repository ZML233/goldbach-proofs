import Mathlib

import Conjectures.CenterManuscripts.FieldPowerInverse
import Conjectures.CenterManuscripts.PlaneRationalFactors

namespace IntegralTest
open Polynomial Primrec
noncomputable section
abbrev V := List ℤ

def zp : V → Polynomial ℤ
  | [] => 0
  | z::v => C z + zp v * X
def qp (v : V) := (zp v).map (algebraMap ℤ ℚ)
lemma q0 : qp [] = 0 := by simp [qp,zp]
lemma qcons (z : ℤ) (v : V) : qp (z::v) = C (z:ℚ) + qp v * X := by
  simp [qp,zp]

lemma coeffZ (v : V) (i : ℕ) : (zp v).coeff i = v.getD i 0 := by
  induction v generalizing i with
  | nil => simp [zp]
  | cons z v ih =>
    cases i with
    | zero => simp [zp]
    | succ i =>
      simp only [zp,coeff_add,coeff_mul_X,coeff_C,ih,List.getD_cons_succ]
      simp

lemma ontoZ (p : Polynomial ℤ) : ∃ v, zp v = p := by
  refine ⟨(List.range (p.natDegree+1)).map p.coeff,?_⟩
  ext i
  rw [coeffZ,List.getD_eq_getElem?_getD]
  by_cases hi : i < p.natDegree+1
  · simp [hi]
  · simp [hi,coeff_eq_zero_of_natDegree_lt (show p.natDegree < i by omega)]

def lc (v : V) := v.foldr (fun z t => if t = 0 then z else t) 0
lemma lcP : Primrec lc := by
  exact list_foldr (h := fun _ t => if t.2 = 0 then t.1 else t.2)
    Primrec.id (const 0) (Primrec.ite (Primrec.eq.comp (snd.comp snd) (const 0))
      (fst.comp snd) (snd.comp snd)).to₂

lemma lc_z (v : V) : (zp v).leadingCoeff = lc v := by
  induction v with
  | nil => simp [zp,lc]
  | cons z v ih =>
    change (C z + zp v * X).leadingCoeff = if lc v = 0 then z else lc v
    rw [← ih]
    by_cases h : zp v = 0
    · simp only [h,zero_mul,add_zero,leadingCoeff_C,leadingCoeff_zero,ite_true]
    · have lt : (C z).degree < (zp v * X).degree := by
        apply lt_of_le_of_lt degree_C_le
        rw [← natDegree_pos_iff_degree_pos, natDegree_mul_X h]
        exact Nat.succ_pos _
      rw [leadingCoeff_add_of_degree_lt lt,leadingCoeff_mul,leadingCoeff_X,mul_one,
        ite_eq_right (leadingCoeff_ne_zero.mpr h)]
lemma lc_q (v : V) : (qp v).leadingCoeff = (lc v : ℚ) := by
  unfold qp
  rw [leadingCoeff_map_of_injective (show Function.Injective (algebraMap ℤ ℚ) from Int.cast_injective), lc_z]
  rfl

def test (v : V) := ∀ z ∈ v, lc v ∣ z
lemma testP : PrimrecPred test := by
  have n : Primrec Int.natAbs :=
    (HilbertRationalCodec.prim_unsigned.comp Primrec.encode).of_eq
      HilbertRationalCodec.unsigned_int
  have d : PrimrecRel (fun z t : ℤ => t ∣ z) := by
    apply (Primrec.eq.comp (nat_mod.comp (n.comp fst) (n.comp snd)) (const 0)).of_eq
    intro x
    rw [← Nat.dvd_iff_mod_eq_zero,Int.natAbs_dvd_natAbs]
  exact d.forall_mem_list.comp Primrec.id lcP

lemma test_iff (v : V) : test v ↔ ∀ i, lc v ∣ (zp v).coeff i := by
  simp only [coeffZ]
  constructor
  · intro h i
    by_cases hi : i < v.length
    · simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some]
      exact h _ (List.getElem_mem hi)
    · simp [List.getD_eq_getElem?_getD,hi]
  · intro h z hz
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hz
    simpa [List.getD_eq_getElem?_getD,hi] using h i

end
end IntegralTest


namespace IntegralTest
open Polynomial Primrec
noncomputable section

lemma criterion {K : Type} [Field K] [NumberField K] (x : K) (v : V)
    (hi : Irreducible (qp v)) (he : aeval x (qp v) = 0) :
    test v ↔ IsIntegral ℤ x := by
  have hn := leadingCoeff_ne_zero.mpr hi.ne_zero
  rw [lc_q] at hn
  have hz : lc v ≠ 0 := by exact_mod_cast hn
  rw [test_iff, ← C_dvd_iff_dvd_coeff]
  constructor
  · rintro ⟨b,hb⟩
    have hc := lc_z v
    rw [hb,leadingCoeff_mul,leadingCoeff_C] at hc
    refine ⟨b, mul_left_cancel₀ hz (hc.trans (mul_one _).symm),?_⟩
    change aeval x ((zp v).map (algebraMap ℤ ℚ)) = 0 at he
    rw [aeval_map_algebraMap, hb, map_mul, aeval_C] at he
    exact (mul_eq_zero.mp he).resolve_left (by
      change (lc v : K) ≠ 0
      exact_mod_cast hz)
  · intro hx
    refine ⟨minpoly ℤ x, ?_⟩
    apply Polynomial.map_injective (algebraMap ℤ ℚ) (Int.cast_injective (α := ℚ))
    rw [Polynomial.map_mul,map_C,← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hx,
      ← minpoly.eq_of_irreducible hi he,lc_q]
    change qp v = C (lc v : ℚ) * (qp v * C (lc v : ℚ)⁻¹)
    rw [mul_left_comm,← C_mul, mul_inv_cancel₀ hn,map_one,mul_one]

open PlaneFactorSearch

def plane (v : V) : PlaneFactorSearch.L :=
  v.foldr (fun z l => scalar z ++ times l [(1,1,0)]) []
lemma planeP : Primrec plane :=
  list_foldr (h := fun _ t => scalar t.1 ++ times t.2 [(1,1,0)])
    Primrec.id (const []) (list_append.comp (scalarP.comp (fst.comp snd))
      (timesP.comp (snd.comp snd) (const [(1,1,0)]))).to₂

lemma plane_eq (v : V) :
    rat (P (plane v)) = aeval (MvPolynomial.X (0 : Fin 2) : QP) (qp v) := by
  induction v with
  | nil => simp [plane,P,q0]
  | cons z v ih =>
    have hs : P (scalar z) = MvPolynomial.C z := by simp [P,scalar]
    have hx : P [(1,1,0)] = MvPolynomial.X 0 := by simp [P]
    have hap (a b : PlaneFactorSearch.L) : P (a ++ b) = P a + P b := by simp [P]
    change rat (P (scalar z ++ times (plane v) [(1,1,0)])) = _
    rw [hap,ptimes,hs,hx,map_add,map_mul,ih,qcons,map_add,map_mul,aeval_X,aeval_C]
    simp [rat,MvPolynomial.algebraMap_eq]

lemma irr_X (p : Polynomial ℚ) :
    Irreducible (aeval (MvPolynomial.X (0 : Fin 2) : QP) p) ↔ Irreducible p := by
  classical
  let S : Set (Fin 2) := {0}
  let _ : Unique S := ⟨⟨⟨0,rfl⟩⟩, fun x => Subtype.ext x.2⟩
  let e := MvPolynomial.uniqueAlgEquiv ℚ S
  have eq : MvPolynomial.rename ((↑) : S → Fin 2) (e.symm p) =
      aeval (MvPolynomial.X (0 : Fin 2) : QP) p := by
    unfold e
    rw [MvPolynomial.rename_eq_aeval,MvPolynomial.aeval_def,MvPolynomial.eval₂_uniqueAlgEquiv_symm]
    rfl
  rw [← eq,irreducible_iff_prime, MvPolynomial.prime_rename_iff, MulEquiv.prime_iff,
    irreducible_iff_prime]

lemma irr_rat (p : ZP) : Irreducible (rat p) ↔ simple p := by
  refine ⟨fun h => ⟨?_,?_⟩,simple_rat p⟩
  · apply Nat.pos_of_ne_zero
    intro hz
    exact h.not_isUnit (const_unit (mt rn.mpr h.ne_zero) hz)
  · intro a b hab
    have e : rat p = rat a * rat b := by rw [hab,map_mul]
    exact (h.isUnit_or_isUnit e).imp (fun ha => by simpa using deg_unit ha)
      (fun hb => by simpa using deg_unit hb)

lemma irrP : PrimrecPred (fun v => Irreducible (qp v)) := by
  apply (noSplitP.comp planeP).of_eq
  intro v
  rw [split_correct,← irr_rat,plane_eq,irr_X]

end
end IntegralTest


namespace IntegralTest
open Polynomial Primrec SystemOps DensePower
open scoped nonZeroDivisors
noncomputable section

lemma integer_form (p : Polynomial ℚ) (hi : Irreducible p) :
    ∃ v, Irreducible (qp v) ∧ p ∣ qp v := by
  obtain ⟨z,hz,h⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) p
  obtain ⟨v,hv⟩ := ontoZ (IsLocalization.integerNormalization (nonZeroDivisors ℤ) p)
  have hn : z ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hz
  have eq : qp v = p * C (z : ℚ) := by
    rw [qp,hv,h,mul_comm,← Polynomial.smul_eq_C_mul]
    exact (Int.cast_smul_eq_zsmul ℚ z p).symm
  refine ⟨v, ?_⟩
  rw [eq]
  exact ⟨(associated_mul_unit_right _ _ ((isUnit_iff_ne_zero.mpr
    (by exact_mod_cast hn : (z:ℚ) ≠ 0)).map C)).irreducible hi, dvd_mul_right _ _⟩

lemma finds (p q : Polynomial ℚ) (h : p.natDegree ≠ 0) :
    ∃ v, ∃ d : Polynomial ℚ, Irreducible (qp v) ∧ 0 < d.natDegree ∧ d ∣ p ∧ d ∣ (qp v).comp q := by
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure ℚ) p
    (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero h)).ne'
  let b := aeval a q
  have ih : IsIntegral ℚ b := Algebra.IsIntegral.isIntegral b
  obtain ⟨v,hv,u,hu⟩ := integer_form _ (minpoly.irreducible ih)
  refine ⟨v,minpoly ℚ a,hv,minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral a),
    minpoly.dvd _ _ ha,minpoly.dvd _ _ ?_⟩
  rw [aeval_comp,hu,map_mul]
  change aeval b (minpoly ℚ b) * aeval b u = 0
  rw [minpoly.aeval,zero_mul]

def sub (t : L) (v : V) := v.foldr
  (fun z s => [((z,0),[])] ++ SystemOps.mul s t) []
lemma subP : Primrec₂ sub := by
  exact (list_foldr (h := fun p r => [((r.1,0),[])] ++ SystemOps.mul r.2 p.1)
    snd (const []) (list_append.comp (list_cons.comp
      (((fst.comp snd).pair (const 0)).pair (const [])) (const []))
      (mulP.comp (snd.comp snd) (fst.comp fst))).to₂).to₂

lemma sub_ok (t : L) (v : V) : U (sub t v) = (qp v).comp (U t) := by
  induction v with
  | nil => rw [q0,zero_comp]; exact unil
  | cons z v ih =>
    change U ([((z,0),[])] ++ SystemOps.mul (sub t v) t) = _
    have eq : U [((z,0),[])] = C (z:ℚ) := by
      rw [U,constP,φ,MvPolynomial.aeval_C]
      simp [val,Polynomial.algebraMap_eq]
    rw [uapp,eq,umul,ih,qcons,add_comp,C_comp,mul_comp,X_comp]

abbrev Cert := V × L × L × L
def ok (x : Input) (w : Cert) :=
  let p := (pack x.1).1
  let q := (pack x.2).1
  (pack x.1).2 = 0 ∨ (Irreducible (qp w.1) ∧ 0 < (U w.2.1).natDegree ∧
   U (SystemOps.mul w.2.1 w.2.2.1) = U p ∧
   U (SystemOps.mul w.2.1 w.2.2.2) = U (sub q w.1))

lemma spec (l x : Raw) (w : Cert) :
    ok (l,x) w ↔
      let p := pol (decodeVec l)
      let q := pol (decodeVec x)
      p.natDegree = 0 ∨ (Irreducible (qp w.1) ∧ 0 < (U w.2.1).natDegree ∧
        U w.2.1 * U w.2.2.1 = p ∧ U w.2.1 * U w.2.2.2 = (qp w.1).comp q) := by
  simp only [ok,umul,sub_ok,(pack_ok l).1,(pack_ok x).1,(pack_ok l).2]

lemma total (x : Input) : ∃ w, ok x w := by
  obtain ⟨l,x⟩ := x
  by_cases hz : (pol (decodeVec l)).natDegree = 0
  · exact ⟨default,(spec l x _).mpr (.inl hz)⟩
  obtain ⟨v,d,hv,hd,⟨a,ha⟩,⟨b,hb⟩⟩ := finds _ (pol (decodeVec x)) hz
  obtain ⟨s,hs⟩ := ontoU d
  obtain ⟨t,ht⟩ := ontoU a
  obtain ⟨u,hu⟩ := ontoU b
  refine ⟨(v,s,t,u),(spec l x _).mpr (.inr ?_)⟩
  simp only [hs,ht,hu]
  exact ⟨hv,hd,ha.symm,hb.symm⟩

end
end IntegralTest


namespace IntegralTest
open Polynomial Primrec SystemOps DensePower
noncomputable section

lemma okP : PrimrecRel ok := by
  have pl : Primrec fun z : Input × Cert => (pack z.1.1).1 :=
    fst.comp (packP.comp (fst.comp fst))
  have ql : Primrec fun z : Input × Cert => (pack z.1.2).1 :=
    fst.comp (packP.comp (snd.comp fst))
  have dg : Primrec fun z : Input × Cert => (pack z.1.1).2 :=
    snd.comp (packP.comp (fst.comp fst))
  have a : Primrec fun z : Input × Cert => z.2.1 := fst.comp snd
  have b : Primrec fun z : Input × Cert => z.2.2.1 := fst.comp (snd.comp snd)
  have c : Primrec fun z : Input × Cert => z.2.2.2.1 := fst.comp (snd.comp (snd.comp snd))
  have d : Primrec fun z : Input × Cert => z.2.2.2.2 := snd.comp (snd.comp (snd.comp snd))
  exact (Primrec.eq.comp dg (const 0)).or ((irrP.comp a).and ((positiveP.comp b).and
    ((sameU.comp (mulP.comp b c) pl).and (sameU.comp (mulP.comp b d) (subP.comp ql a)))))

lemma sound {K : Type} [Field K] [NumberField K] (a : K) (l x : Raw) (w : Cert)
    (hl : minpoly ℚ a = pol (decodeVec l)) (hw : ok (l,x) w) :
    test w.1 ↔ IsIntegral ℤ (aeval a (pol (decodeVec x))) := by
  have ir : Irreducible (pol (decodeVec l)) := by
    rw [← hl]
    exact minpoly.irreducible (Algebra.IsIntegral.isIntegral a)
  obtain ⟨hv,hd,hp,hq⟩ := ((spec l x w).mp hw).resolve_left ir.natDegree_pos.ne'
  have div : pol (decodeVec l) ∣ (qp w.1).comp (pol (decodeVec x)) := by
    apply ir.dvd_iff_not_isCoprime.mpr
    intro hc
    have u := hc.isUnit_of_dvd' ⟨_,hp.symm⟩ ⟨_,hq.symm⟩
    exact hd.ne' (natDegree_eq_zero_of_isUnit u)
  obtain ⟨b,hb⟩ := div
  apply criterion _ _ hv
  rw [← aeval_comp,hb,← hl,map_mul,minpoly.aeval,zero_mul]

end
end IntegralTest

open IntegralTest


theorem Conjectures.CenterManuscripts.FieldIntegralDecision : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; ∃ f : A × A → Bool, Computable f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ x : A, (f (l,x) = true ↔ IsIntegral ℤ (val a x))) := by
  classical
  intro A P pol valid val Z
  obtain ⟨f,cf,hf⟩ := DensePower.encodeVec
  obtain ⟨g,cg,hg⟩ := DensePower.search ok okP total
  let h : DensePower.Vec × DensePower.Vec → DensePower.Input := fun t => (f t.1,f t.2)
  refine ⟨fun t => decide (test (g (h t)).1),?_,?_⟩
  · exact testP.decide.to_comp.comp (Computable.fst.comp (cg.comp
      ((cf.comp Computable.fst).pair (cf.comp Computable.snd))))
  intro K _ _ a l hl x
  have hp : minpoly ℚ a = DensePower.pol (DensePower.decodeVec (f l)) := by
    rw [hf]
    exact hl.1
  have res := sound a (f l) (f x) (g (h (l,x))) hp (hg (h (l,x)))
  rw [hf] at res
  exact decide_eq_true_iff.trans res
