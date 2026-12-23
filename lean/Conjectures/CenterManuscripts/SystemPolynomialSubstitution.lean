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
namespace SystemOps
open Primrec SparseArithmetic MvPolynomial
abbrev Q := ℤ × ℕ
abbrev T := Q × List ℕ
abbrev L := List T
abbrev A := MvPolynomial ℕ ℚ

def val (x : Q) : ℚ := x.1 / ((x.2 : ℚ) + 1)
noncomputable def key (l : List ℕ) := (l : Multiset ℕ).toFinsupp
noncomputable def P (l : L) : A := (l.map (fun t => monomial (key t.2) (val t.1))).sum
lemma app (a b : L) : P (a ++ b) = P a + P b := by simp [P]
lemma cons (t : T) (l : L) : P (t :: l) = P [t] + P l := app [t] l
lemma singleton (t : T) : P [t] = monomial (key t.2) (val t.1) := by simp [P]
lemma nil : P [] = 0 := rfl
lemma constP (x : Q) : P [(x,[])] = C (val x) := by
  rw [singleton, C_apply]
  simp [key]

def den (x y : Q) := (x.2+1)*(y.2+1)-1
lemma denP : Primrec₂ den := (nat_sub.comp
  (nat_mul.comp (succ.comp (snd.comp fst)) (succ.comp (snd.comp snd))) (const 1)).to₂
lemma denval (x y : Q) : (den x y : ℚ) + 1 = (x.2 + 1 : ℚ)*(y.2+1) := by
  unfold den
  rw [← Nat.cast_add_one, Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))]
  push_cast
  rfl

def times (x y : Q) : Q := (x.1*y.1,den x y)
lemma timesP : Primrec₂ times :=
  ((intProd.comp (fst.comp fst) (fst.comp snd)).pair denP).to₂
lemma valtimes (x y : Q) : val (times x y) = val x * val y := by
  simp only [val,times,denval,Int.cast_mul,div_mul_div_comm]

def mulT (x y : T) : T := (times x.1 y.1,x.2 ++ y.2)
def mul (l r : L) := l.flatMap (fun x => r.map (mulT x))
lemma mulP : Primrec₂ mul := by
  have pg : Primrec₂ mulT := ((timesP.comp (fst.comp fst) (fst.comp snd)).pair
    (list_append.comp (snd.comp fst) (snd.comp snd))).to₂
  exact (list_flatMap fst (list_map (snd.comp fst)
      (pg.comp₂ (snd.comp₂ .left) .right)).to₂).to₂
lemma valmul (l r : L) : P (mul l r) = P l * P r := by
  have single (x) : P (r.map (mulT x)) = P [x] * P r := by
    induction r with
    | nil => simp [nil]
    | cons y r ih =>
      rw [List.map_cons,cons,cons y,ih,mul_add]
      simp only [singleton,mulT,key,valtimes,← Multiset.coe_add,Multiset.toFinsupp_add,
        monomial_mul_monomial]
  unfold mul
  induction l with
  | nil => simp [nil]
  | cons x l ih =>
    rw [List.flatMap_cons,app,single,ih,cons x l,add_mul]

def subT (w : List L) (t : T) : L :=
  t.2.foldr (fun i r => mul (w.getD i []) r) [(t.1,[])]
def subAll (w : List L) (l : L) := l.flatMap (subT w)
lemma subAllP : Primrec₂ subAll := by
  have hg : Primrec₂ subT := (list_foldr (snd.comp snd)
    (list_cons.comp ((fst.comp snd).pair (const [])) (const []))
    (mulP.comp ((list_getD []).comp (fst.comp fst) (fst.comp snd)) (snd.comp snd)).to₂).to₂
  exact (list_flatMap snd (hg.comp₂ (fst.comp₂ .left) .right)).to₂
lemma key_cons (i : ℕ) (l : List ℕ) : key (i::l) = Finsupp.single i 1 + key l := by
  change Multiset.toFinsupp (({i} : Multiset ℕ) + (l : Multiset ℕ)) = _
  rw [Multiset.toFinsupp_add,Multiset.toFinsupp_singleton]
  rfl
lemma split (i : ℕ) (x : Q) (l : List ℕ) : P [(x,i::l)] = X i * P [(x,l)] := by
  rw [singleton,singleton]
  change monomial (key (i :: l)) (val x) =
    monomial (Finsupp.single i 1) (1 : ℚ) * monomial (key l) (val x)
  rw [monomial_mul_monomial,one_mul,key_cons]
lemma substEq (w : List L) (l : L) :
    P (subAll w l) = aeval (fun i => P (w.getD i [])) (P l) := by
  have term (x : Q) (u : List ℕ) :
      P (subT w (x,u)) = aeval (fun i => P (w.getD i [])) (P [(x,u)]) := by
    induction u with
    | nil =>
      change P [(x,[])] = _
      rw [constP,aeval_C]
      rfl
    | cons i u ih =>
      change P (mul (w.getD i []) (subT w (x,u))) = _
      rw [valmul,ih,split,map_mul,aeval_X]
  unfold subAll
  induction l with
  | nil => simp [nil]
  | cons t l ih => rw [List.flatMap_cons,app,ih,cons t l,map_add,term t.1 t.2]
end SystemOps
theorem Conjectures.CenterManuscripts.SystemPolynomialSubstitution : (by
  classical
  exact let L := List ((ℤ × ℕ) × List ℕ); let P := fun l : L => (l.map (fun t => (MvPolynomial.monomial (t.2 : Multiset ℕ).toFinsupp ((t.1.1 : ℚ) / ((t.1.2 : ℚ) + 1)) : MvPolynomial ℕ ℚ))).sum; ∃ sub : List L → L → L, Primrec₂ sub ∧ ∀ w l, P (sub w l) = MvPolynomial.aeval (fun i => P (w.getD i [])) (P l)) := by
  classical
  intro L P
  exact ⟨SystemOps.subAll,SystemOps.subAllP,SystemOps.substEq⟩
