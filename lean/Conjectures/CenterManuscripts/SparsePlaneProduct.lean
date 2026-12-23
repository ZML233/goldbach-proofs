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
theorem Conjectures.CenterManuscripts.SparsePlaneProduct : (by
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
