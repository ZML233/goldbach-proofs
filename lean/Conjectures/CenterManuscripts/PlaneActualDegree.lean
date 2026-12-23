import Mathlib.Computability.Primrec.List
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/- Mathematical context: Taoyu Zhu, Hilbert Tenth Problem in Two Variables
   over the Rationals, Lemma 2.1 (revision 6a1c1f1dbf).
   Integer arithmetic and coefficient lookup adapted from @himdesb,
   SparsePlaneEquality.lean, goldbach-proofs c65391fc99cec20a8fa74b4d2b6a44399617b3de.
   We maximize only over keys with nonzero accumulated coefficient. -/

namespace PlaneActualDegreeProof
open Primrec
private theorem toNatP : Primrec Int.toNat := by
  refine (Primrec.ite (Primrec.eq.comp (nat_mod.comp (Primrec.encode (α := ℤ)) (const 2)) (const 0))
    (nat_div.comp Primrec.encode (const 2)) (const 0)).of_eq ?_
  rintro (n | n)
  · change (if 2 * n % 2 = 0 then 2 * n / 2 else 0) = n
    split <;> omega
  · change (if (2 * n + 1) % 2 = 0 then (2 * n + 1) / 2 else 0) = 0
    split <;> omega

private theorem negP : Primrec (fun z : ℤ => (-z).toNat) := by
  refine (Primrec.ite (Primrec.eq.comp (nat_mod.comp (Primrec.encode (α := ℤ)) (const 2)) (const 0))
    (const 0) (succ.comp (nat_div.comp Primrec.encode (const 2)))).of_eq ?_
  rintro (n | n)
  · change (if 2 * n % 2 = 0 then 0 else (2 * n / 2) + 1) = (-(n : ℤ)).toNat
    split <;> omega
  · change (if (2 * n + 1) % 2 = 0 then 0 else (2 * n + 1) / 2 + 1) = n + 1
    split <;> omega

private theorem diffP : Primrec₂ (fun a b : ℕ => (a : ℤ) - b) := by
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

private theorem sumP : Primrec₂ (fun x y : ℤ => x+y) := by
  refine (diffP.comp
    (nat_add.comp (toNatP.comp fst) (toNatP.comp snd))
    (nat_add.comp (negP.comp fst) (negP.comp snd))).to₂.of_eq ?_
  intro x y
  omega

private abbrev Term := ℤ × ℕ × ℕ

private def getC (l : List Term) (k : ℕ × ℕ) : ℤ :=
  l.foldr (fun t a => if t.2 = k then t.1 + a else a) 0

private theorem getP : Primrec₂ getC := by
  exact (list_foldr fst (const 0)
    (Primrec.ite (Primrec.eq.comp (snd.comp (fst.comp snd)) (snd.comp fst))
      (sumP.comp (fst.comp (fst.comp snd)) (snd.comp snd)) (snd.comp snd)).to₂).to₂

private noncomputable def key (k : ℕ × ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 k.1 + Finsupp.single 1 k.2

private theorem keyval (k) : (key k 0, key k 1) = k := by
  simp [key]

private theorem missing (l : List Term) (k : ℕ × ℕ) (h : ∀ t ∈ l, t.2 ≠ k) : getC l k = 0 := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    have hh : getC l k = 0 := ih (fun x hx => h x (List.mem_cons_of_mem t hx))
    simp [getC,h t (by simp)] at hh ⊢
    exact hh

private def weight (l : List Term) (t : Term) : ℕ :=
  if getC l t.2 = 0 then 0 else t.2.1 + t.2.2

private theorem weightP : Primrec₂ weight := by
  apply Primrec₂.mk
  exact Primrec.ite (Primrec.eq.comp (getP.comp fst (snd.comp snd)) (const 0))
    (const 0) (nat_add.comp (fst.comp (snd.comp snd)) (snd.comp (snd.comp snd)))

private def bound (l r : List Term) :=
  r.foldr (fun t n => max (weight l t) n) 0

private theorem boundP : Primrec (fun l => bound l l) := by
  exact list_foldr Primrec.id (const 0)
    (nat_max.comp (weightP.comp fst (fst.comp snd)) (snd.comp snd)).to₂

private theorem bound_le (l r : List Term) (n : ℕ) :
    bound l r ≤ n ↔ ∀ t ∈ r, weight l t ≤ n := by
  induction r with
  | nil => simp [bound]
  | cons t r ih =>
    change max (weight l t) (bound l r) ≤ n ↔ _
    rw [max_le_iff, ih, List.forall_mem_cons]

private theorem key_sum (k : ℕ × ℕ) : ((key k).sum fun _ n => n) = k.1 + k.2 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
  simp [key]

end PlaneActualDegreeProof
open MvPolynomial PlaneActualDegreeProof

theorem Conjectures.CenterManuscripts.PlaneActualDegree : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; Primrec (fun l => (poly l).totalDegree)) := by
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
  refine boundP.of_eq fun l => le_antisymm ?_ ?_
  · apply (bound_le l l _).mpr
    intro t _
    unfold weight
    split
    · exact Nat.zero_le _
    · rename_i h
      rw [← key_sum]
      exact le_totalDegree (mem_support_iff.mpr (by rwa [get]))
  · unfold totalDegree
    refine Finset.sup_le fun m hm => ?_
    let k := (m 0, m 1)
    have e : key k = m := by
      ext i
      fin_cases i <;> simp [key, k]
    have h : getC l k ≠ 0 := by
      rw [← get, e]
      exact mem_support_iff.mp hm
    have he : ∃ t ∈ l, t.2 = k := by
      by_contra hh
      exact h (missing l k (fun t ht et => hh ⟨t, ht, et⟩))
    obtain ⟨t, ht, he⟩ := he
    have hb := (bound_le l l _).mp le_rfl t ht
    rw [← e, key_sum]
    simpa only [weight, he, if_neg h] using hb
