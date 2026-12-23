import Mathlib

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
theorem Conjectures.CenterManuscripts.SparsePlaneEquality : (by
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
      split <;> simp_all only [ite_true,ite_false,zero_add, not_false_eq_true, if_pos, if_neg]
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
