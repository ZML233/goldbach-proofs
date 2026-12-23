import Mathlib

import Conjectures.CenterManuscripts.EliminationSingularCertificate

namespace CertificateOps
namespace SparseArithmetic
open Primrec
lemma toNatP : Primrec Int.toNat := by
  refine (Primrec.ite (Primrec.eq.comp (nat_mod.comp (Primrec.encode (α := ℤ)) (const 2)) (const 0))
    (nat_div.comp Primrec.encode (const 2)) (const 0)).of_eq ?_
  rintro (n | n)
  · change (if 2 * n % 2 = 0 then 2 * n / 2 else 0) = n
    split <;> omega
  · change (if (2 * n + 1) % 2 = 0 then (2 * n + 1) / 2 else 0) = 0
    split <;> omega

lemma negP : Primrec (fun z : ℤ => (-z).toNat) := by
  refine (Primrec.ite (Primrec.eq.comp (nat_mod.comp (Primrec.encode (α := ℤ)) (const 2)) (const 0))
    (const 0) (succ.comp (nat_div.comp Primrec.encode (const 2)))).of_eq ?_
  rintro (n | n)
  · change (if 2 * n % 2 = 0 then 0 else (2 * n / 2) + 1) = (-(n : ℤ)).toNat
    split <;> omega
  · change (if (2 * n + 1) % 2 = 0 then 0 else (2 * n + 1) / 2 + 1) = n + 1
    split <;> omega

lemma diffP : Primrec₂ (fun a b : ℕ => (a : ℤ) - b) := by
  apply Primrec₂.encode_iff.mp
  refine (nat_add.comp (nat_mul.comp (const 2) (nat_sub.comp fst snd))
    (nat_sub.comp (nat_mul.comp (const 2) (nat_sub.comp snd fst)) (const 1))).to₂.of_eq ?_
  intro a b
  cases he : (a : ℤ) - b with
  | ofNat n =>
    change (a : ℤ) - b = n at he
    change 2 * (a-b) + (2 * (b-a) - 1) = 2 * n
    omega
  | negSucc n =>
    change 2 * (a-b) + (2 * (b-a) - 1) = 2 * n + 1
    omega

lemma timesNat : Primrec₂ (fun z : ℤ => fun n : ℕ => z * n) := by
  refine (diffP.comp (nat_mul.comp (toNatP.comp fst) snd)
    (nat_mul.comp (negP.comp fst) snd)).to₂.of_eq ?_
  intro z n
  simp only [Nat.cast_mul, ← sub_mul]
  congr 1
  omega

lemma sumP : Primrec₂ (fun x y : ℤ => x+y) := by
  refine (diffP.comp
    (nat_add.comp (toNatP.comp fst) (toNatP.comp snd))
    (nat_add.comp (negP.comp fst) (negP.comp snd))).to₂.of_eq ?_
  intro x y
  omega

abbrev Term := ℤ × ℕ × ℕ

def getC (l : List Term) (k : ℕ × ℕ) : ℤ :=
  l.foldr (fun t a => if t.2 = k then t.1 + a else a) 0

lemma getP : Primrec₂ getC := by
  exact (list_foldr fst (const 0)
    (Primrec.ite (Primrec.eq.comp (snd.comp (fst.comp snd)) (snd.comp fst))
      (sumP.comp (fst.comp (fst.comp snd)) (snd.comp snd)) (snd.comp snd)).to₂).to₂

noncomputable def key (k : ℕ × ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 k.1 + Finsupp.single 1 k.2

lemma keyval (k) : (key k 0, key k 1) = k := by
  simp [key]

lemma missing (l : List Term) (k : ℕ × ℕ) (h : ∀ t ∈ l, t.2 ≠ k) : getC l k = 0 := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    have hh : getC l k = 0 := ih (fun x hx => h x (List.mem_cons_of_mem t hx))
    simp [getC,h t (by simp)] at hh ⊢
    exact hh
end SparseArithmetic
open Primrec MvPolynomial SparseArithmetic
private theorem same : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; PrimrecRel (fun l r : List (ℤ × ℕ × ℕ) => poly l = poly r)) := by
  classical
  intro poly
  have get (l : List Term) (k) : (poly l).coeff (key k) = getC l k := by
    induction l with
    | nil => simp [poly,getC]
    | cons t l ih =>
      have e : key t.2 = key k ↔ t.2 = k := by
        constructor
        · intro h
          exact (keyval _).symm.trans ((congrArg (fun d : Fin 2 →₀ ℕ => (d 0,d 1)) h).trans (keyval _))
        · exact congrArg key
      change (C t.1 * X 0 ^ t.2.1 * X 1 ^ t.2.2 + poly l).coeff (key k) = _
      have ha (p q : MvPolynomial (Fin 2) ℤ) : (p+q).coeff (key k) = p.coeff (key k) + q.coeff (key k) := rfl
      rw [ha,ih,C_mul_X_pow_eq_monomial,X_pow_eq_monomial,monomial_mul_monomial,
        coeff_monomial,mul_one]
      unfold key at e
      simp only [key,e,getC,List.foldr_cons]
      split <;> simp_all only [zero_add]
  have pp : Primrec (fun z : List Term × List Term =>
      (z.1 ++ z.2).all (fun t => decide (getC z.1 t.2 = getC z.2 t.2))) :=
    list_all (list_append.comp fst snd) ((Primrec.eq.comp
      (getP.comp (fst.comp fst) (snd.comp snd))
      (getP.comp (snd.comp fst) (snd.comp snd))).decide.to₂)
  apply (Primrec.eq.comp pp (const true)).of_eq
  rintro ⟨l,r⟩
  change ((l ++ r).all (fun t => decide (getC l t.2 = getC r t.2)) = true) ↔ poly l = poly r
  rw [List.all_eq_true]
  simp only [decide_eq_true_eq]
  constructor
  · intro h
    ext m
    let k := (m 0,m 1)
    have e : key k = m := by
      ext i
      fin_cases i <;> simp [key,k]
    rw [← e,get,get]
    by_cases ex : ∃ t ∈ l ++ r, t.2 = k
    · obtain ⟨t,ht,he⟩ := ex
      rw [← he]
      exact h t ht
    push Not at ex
    rw [missing l k (fun t ht => ex t (List.mem_append_left _ ht)),
      missing r k (fun t ht => ex t (List.mem_append_right _ ht))]
  · intro e t _
    rw [← get,← get,e]

open Primrec MvPolynomial SparseArithmetic
private theorem deriv : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; ∀ i : Fin 2, ∃ d : List (ℤ × ℕ × ℕ) → List (ℤ × ℕ × ℕ), Primrec d ∧ ∀ l, poly (d l) = MvPolynomial.pderiv i (poly l)) := by
  classical
  intro poly i
  fin_cases i
  · let g : ℤ × ℕ × ℕ → ℤ × ℕ × ℕ := fun t => (t.1 * t.2.1,t.2.1-1,t.2.2)
    have pg : Primrec g := (timesNat.comp fst (fst.comp snd)).pair
      ((nat_sub.comp (fst.comp snd) (const 1)).pair (snd.comp snd))
    refine ⟨List.map g, list_map Primrec.id (pg.comp snd).to₂, ?_⟩
    intro l
    induction l with
    | nil => simp [poly]
    | cons t l ih =>
      simp only [poly,List.map_cons,List.sum_cons,map_add] at ih ⊢
      rw [ih]
      simp [g,pderiv_X]
      ring
  · let g : ℤ × ℕ × ℕ → ℤ × ℕ × ℕ := fun t => (t.1 * t.2.2,t.2.1,t.2.2-1)
    have pg : Primrec g := (timesNat.comp fst (snd.comp snd)).pair
      ((fst.comp snd).pair (nat_sub.comp (snd.comp snd) (const 1)))
    refine ⟨List.map g, list_map Primrec.id (pg.comp snd).to₂, ?_⟩
    intro l
    induction l with
    | nil => simp [poly]
    | cons t l ih =>
      simp only [poly,List.map_cons,List.sum_cons,map_add] at ih ⊢
      rw [ih]
      simp [g,pderiv_X]
      ring

namespace SparseArithmetic
open Primrec
lemma intProd : Primrec₂ (fun x y : ℤ => x * y) := by
  let pos := toNatP
  let neg := negP
  refine (diffP.comp
    (nat_add.comp (nat_mul.comp (pos.comp fst) (pos.comp snd))
      (nat_mul.comp (neg.comp fst) (neg.comp snd)))
    (nat_add.comp (nat_mul.comp (pos.comp fst) (neg.comp snd))
      (nat_mul.comp (neg.comp fst) (pos.comp snd)))).to₂.of_eq ?_
  intro x y
  push_cast
  have hx : (x.toNat : ℤ) - (-x).toNat = x := by omega
  have hy : (y.toNat : ℤ) - (-y).toNat = y := by omega
  linear_combination y * hx + ((x.toNat : ℤ) - (-x).toNat) * hy

end SparseArithmetic
open Primrec MvPolynomial SparseArithmetic
private theorem prod : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; ∃ mul : List (ℤ × ℕ × ℕ) → List (ℤ × ℕ × ℕ) → List (ℤ × ℕ × ℕ), Primrec₂ mul ∧ ∀ l r, poly (mul l r) = poly l * poly r) := by
  classical
  intro poly
  let g := fun (x y : ℤ × ℕ × ℕ) => (x.1*y.1, x.2.1+y.2.1, x.2.2+y.2.2)
  have pg : Primrec₂ g := (Primrec.pair
    (intProd.comp (fst.comp fst) (fst.comp snd)) (Primrec.pair
      (nat_add.comp (fst.comp (snd.comp fst)) (fst.comp (snd.comp snd)))
      (nat_add.comp (snd.comp (snd.comp fst)) (snd.comp (snd.comp snd))))).to₂
  refine ⟨fun l r => l.flatMap (fun x => r.map (g x)),?_,?_⟩
  · exact (list_flatMap fst (list_map (snd.comp fst)
      (pg.comp₂ (snd.comp₂ .left) .right)).to₂).to₂
  intro l r
  have add (a b) : poly (a ++ b) = poly a + poly b := by simp [poly]
  have single (x) : poly (r.map (g x)) = poly [x] * poly r := by
    induction r with
    | nil => simp [poly]
    | cons y r ih =>
      rw [List.map_cons,show poly (g x y :: r.map (g x)) = _ from add [g x y] (r.map (g x)),
        show poly (y::r) = _ from add [y] r,ih,mul_add]
      congr 1
      simp [poly,g,pow_add]
      ring
  induction l with
  | nil => simp [poly]
  | cons x l ih =>
    change poly ((x::l).flatMap (fun t => r.map (g t))) = _
    change poly (l.flatMap (fun t => r.map (g t))) = _ at ih
    rw [List.flatMap_cons,add,single,ih,show poly (x::l) = poly [x]+poly l from add [x] l,add_mul]

end CertificateOps
open Primrec MvPolynomial CertificateOps
private theorem certificateTest : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let p := fun l => MvPolynomial.map (Int.castRingHom ℚ) (poly l); let U := fun w : List (ℤ × ℕ) => (w.map (fun t => Polynomial.C t.1 * Polynomial.X ^ t.2 : ℤ × ℕ → Polynomial ℤ)).sum; let ok := fun (j : Fin 2) (l : List (ℤ × ℕ × ℕ)) (c : List (ℤ × ℕ) × List (ℤ × ℕ × ℕ) × List (ℤ × ℕ × ℕ) × List (ℤ × ℕ × ℕ)) => U c.1 ≠ 0 ∧ Polynomial.aeval (MvPolynomial.X j : MvPolynomial (Fin 2) ℚ) (U c.1) = p c.2.1 * p l + p c.2.2.1 * MvPolynomial.pderiv 0 (p l) + p c.2.2.2 * MvPolynomial.pderiv 1 (p l); ∀ j : Fin 2, PrimrecRel (ok j)) := by
  classical
  intro poly p U ok j
  obtain ⟨d,hd,ed⟩ := deriv 0
  obtain ⟨e,he,ee⟩ := deriv 1
  obtain ⟨m,hm,em⟩ := prod
  change ∀ x y, poly (m x y) = poly x * poly y at em
  change ∀ x, poly (d x) = pderiv 0 (poly x) at ed
  change ∀ x, poly (e x) = pderiv 1 (poly x) at ee
  let T := List (ℤ × ℕ × ℕ)
  let Z := List (ℤ × ℕ) × T × T × T
  let lift : ℤ × ℕ → ℤ × ℕ × ℕ := fun t =>
    if j = 0 then (t.1,t.2,0) else (t.1,0,t.2)
  have hp : Primrec lift := by
    unfold lift
    by_cases h : j = 0
    · simp only [h,ite_true]
      exact fst.pair (snd.pair (const 0))
    · simp only [h,ite_false]
      exact fst.pair ((const 0).pair snd)
  let emb := List.map lift
  have hb : Primrec emb := list_map Primrec.id (hp.comp snd).to₂
  have eval (w) : poly (emb w) = Polynomial.aeval (X j : MvPolynomial (Fin 2) ℤ) (U w) := by
    induction w with
    | nil => simp [emb,poly,U]
    | cons t w ih =>
      simp only [poly,emb,U,List.map_cons,List.sum_cons,map_add] at ih ⊢
      rw [ih]
      fin_cases j <;> simp [lift,Polynomial.aeval_X]
  have nz (w) : poly (emb w) ≠ poly [] ↔ U w ≠ 0 := by
    rw [eval,show poly [] = 0 by simp [poly]]
    apply not_congr
    constructor
    · intro h
      let a := MvPolynomial.aeval (fun _ : Fin 2 => (Polynomial.X : Polynomial ℤ))
        (R := ℤ)
      have eq := congrArg a h
      rw [← Polynomial.aeval_algHom_apply,show a (X j) = Polynomial.X from aeval_X _ _,
        Polynomial.aeval_X_left_apply,map_zero] at eq
      exact eq
    · intro h
      rw [h,map_zero]
  let rhs : T → Z → T := fun l c =>
    (m c.2.1 l ++ m c.2.2.1 (d l)) ++ m c.2.2.2 (e l)
  have hr : Primrec₂ rhs := (list_append.comp
    (list_append.comp (hm.comp (fst.comp (snd.comp snd)) fst)
      (hm.comp (fst.comp (snd.comp (snd.comp snd))) (hd.comp fst)))
    (hm.comp (snd.comp (snd.comp (snd.comp snd))) (he.comp fst))).to₂
  have eq : PrimrecRel (fun l r : T => poly l = poly r) := same
  have hs : PrimrecPred (fun x : T × Z => poly (emb x.2.1) ≠ poly [] ∧
      poly (emb x.2.1) = poly (rhs x.1 x.2)) :=
    (eq.comp (hb.comp (fst.comp snd)) (const [])).not.and
      (eq.comp (hb.comp (fst.comp snd)) hr)
  apply hs.of_eq
  rintro ⟨l,c⟩
  change (_ ∧ _) ↔ ok j l c
  rw [nz]
  apply and_congr_right
  intro _
  let M := MvPolynomial.map (σ := Fin 2) (Int.castRingHom ℚ)
  have inj : Function.Injective M := MvPolynomial.map_injective _ (by
    intro x y h
    exact_mod_cast (show (x : ℚ) = y from h))
  have add (a b) : poly (a ++ b) = poly a + poly b := by simp [poly]
  have ev (w) : M (poly (emb w)) = Polynomial.aeval (X j : MvPolynomial (Fin 2) ℚ) (U w) := by
    rw [eval]
    let f : MvPolynomial (Fin 2) ℤ →ₐ[ℤ] MvPolynomial (Fin 2) ℚ := M.toIntAlgHom
    change f _ = _
    rw [← Polynomial.aeval_algHom_apply,show f (X j) = X j from map_X _ _]
  rw [← inj.eq_iff,ev]
  simp only [rhs,add,em,ed,ee,p,M,map_add,map_mul,pderiv_map]

private theorem pickCertificate {A B : Type} [Primcodable A] [Primcodable B] [Inhabited B]
    (ok : A → B → Prop) (h : PrimrecRel ok) :
    ∃ s : A →. B, Partrec s ∧ ∀ a, (∃ b, ok a b) → ∃ b ∈ s a, ok a b := by
  classical
  let get := fun n => (Encodable.decode (α := B) n).getD default
  have getp : Primrec get := Primrec.option_getD_default.comp Primrec.decode
  let test := fun a n => decide (ok a (get n))
  have ht : Primrec₂ test := (h.comp₂ .left (getp.comp₂ .right)).decide
  refine ⟨fun a => (Nat.rfind (test a)).map get,
    (Partrec.rfind ht.to_comp.partrec₂).map (getp.comp₂ .right).to_comp,?_⟩
  rintro a ⟨b,hb⟩
  have hs : test a (Encodable.encode b) = true := by simp [test,get,hb]
  obtain ⟨n,hn,_⟩ := Nat.rfind_min' hs
  exact ⟨_,Part.mem_map get hn,of_decide_eq_true (Part.mem_some_iff.mp (Nat.rfind_spec hn)).symm⟩

theorem Conjectures.CenterManuscripts.SparseEliminantSearch : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let p := fun l => MvPolynomial.map (Int.castRingHom ℚ) (poly l); let U := fun w : List (ℤ × ℕ) => (w.map (fun t => Polynomial.C t.1 * Polynomial.X ^ t.2 : ℤ × ℕ → Polynomial ℤ)).sum; let ok := fun (j : Fin 2) (l : List (ℤ × ℕ × ℕ)) (c : List (ℤ × ℕ) × List (ℤ × ℕ × ℕ) × List (ℤ × ℕ × ℕ) × List (ℤ × ℕ × ℕ)) => U c.1 ≠ 0 ∧ Polynomial.aeval (MvPolynomial.X j : MvPolynomial (Fin 2) ℚ) (U c.1) = p c.2.1 * p l + p c.2.2.1 * MvPolynomial.pderiv 0 (p l) + p c.2.2.2 * MvPolynomial.pderiv 1 (p l); ∀ j : Fin 2, ∃ s : List (ℤ × ℕ × ℕ) →. (List (ℤ × ℕ) × List (ℤ × ℕ × ℕ) × List (ℤ × ℕ × ℕ) × List (ℤ × ℕ × ℕ)), Partrec s ∧ ∀ l, Irreducible (p l) → ∃ c ∈ s l, ok j l c) := by
  classical
  intro poly p U ok j
  obtain ⟨s,hs,h⟩ := pickCertificate (ok j) (certificateTest j)
  refine ⟨s,hs,?_⟩
  intro l hl
  apply h
  obtain ⟨i,H⟩ := Conjectures.CenterManuscripts.EliminationSingularCertificate (p l) hl
  obtain ⟨f,a,b,hf,hf',_⟩ := H j
  let A := MvPolynomial (Fin 2) ℚ
  let T := List (ℤ × ℕ × ℕ)
  obtain ⟨m,_,hm⟩ := CertificateOps.prod
  change ∀ x y, poly (m x y) = poly x * poly y at hm
  have times (x y) : p (m x y) = p x * p y := by simp [p,hm]
  have constant (z : ℤ) : p [(z,0,0)] = (z : A) := by simp [p,poly,A]
  have clearD (q : A) : ∃ z : ℤ, z ≠ 0 ∧ ∃ w : T, p w = (z : A) * q := by
    induction q using MvPolynomial.induction_on with
    | C r =>
      refine ⟨r.den,by exact_mod_cast r.den_ne_zero,[(r.num,0,0)],?_⟩
      rw [constant]
      change (r.num : MvPolynomial (Fin 2) ℚ) = _ * _
      rw [← map_intCast (C : ℚ →+* MvPolynomial (Fin 2) ℚ),
        ← map_intCast (C : ℚ →+* MvPolynomial (Fin 2) ℚ),← map_mul]
      congr 1
      push_cast
      rw [mul_comm,Rat.mul_den_eq_num]
    | add x y hx hy =>
      obtain ⟨u,hu,v,hv⟩ := hx
      obtain ⟨w,hw,t,ht⟩ := hy
      refine ⟨u*w,mul_ne_zero hu hw,m [(w,0,0)] v ++ m [(u,0,0)] t,?_⟩
      have app (r s) : p (r ++ s) = p r + p s := by simp [p,poly]
      rw [app,times,times,constant,constant,hv,ht,Int.cast_mul]
      ring
    | mul_X q k ih =>
      obtain ⟨u,hu,v,hv⟩ := ih
      obtain ⟨w,hw⟩ : ∃ w, p w = X k := by
        fin_cases k
        · exact ⟨[(1,1,0)],by simp [p,poly]⟩
        · exact ⟨[(1,0,1)],by simp [p,poly]⟩
      exact ⟨u,hu,m v w,by rw [times,hv,hw,mul_assoc]⟩
  have repr (q : Polynomial ℤ) : ∃ w, U w = q := by
    induction q using Polynomial.induction_on' with
    | add f g hf hg =>
      obtain ⟨u,hu⟩ := hf
      obtain ⟨v,hv⟩ := hg
      exact ⟨u ++ v,by simp [U] at hu hv ⊢; rw [hu,hv]⟩
    | monomial n z => exact ⟨[(z,n)],by simp only [U,List.map_singleton,List.sum_singleton,Polynomial.C_mul_X_pow_eq_monomial]⟩
  obtain ⟨u,hu,v,hv⟩ := clearD a
  obtain ⟨w,hw,t,ht⟩ := clearD b
  obtain ⟨r,hr⟩ := repr (Polynomial.C (u*w) * f)
  let a' := m [(w,0,0)] v
  let b' := m [(u,0,0)] t
  have nz : U r ≠ 0 := by
    rw [hr]
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr (mul_ne_zero hu hw)) hf
  have he : Polynomial.aeval (X j : A) (U r) =
      p a' * p l + p b' * pderiv i (p l) := by
    unfold a' b'
    rw [hr,map_mul,Polynomial.aeval_C,hf',times,times,constant,constant,hv,ht]
    rw [map_mul,show algebraMap ℤ A u = (u : A) by simp,show algebraMap ℤ A w = (w : A) by simp]
    ring
  have zero : p [] = 0 := by simp [p,poly]
  fin_cases i
  · exact ⟨(r,a',b',[]),nz,by simpa [zero] using he⟩
  · exact ⟨(r,a',[],b'),nz,by simpa [zero] using he⟩
