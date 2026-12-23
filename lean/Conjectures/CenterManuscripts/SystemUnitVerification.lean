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

namespace SystemOps
open Primrec SparseArithmetic MvPolynomial

lemma sumP : Primrec₂ (fun x y : ℤ => x+y) := by
  refine (diffP.comp
    (nat_add.comp (toNatP.comp fst) (toNatP.comp snd))
    (nat_add.comp (negP.comp fst) (negP.comp snd))).to₂.of_eq ?_
  intro x y
  omega


def plus (x y : Q) : Q := (x.1 * (y.2+1 : ℕ) + y.1 * (x.2+1 : ℕ),den x y)
lemma plusP : Primrec₂ plus :=
  ((sumP.comp
    (timesNat.comp (fst.comp fst) (succ.comp (snd.comp snd)))
    (timesNat.comp (fst.comp snd) (succ.comp (snd.comp fst)))).pair denP).to₂

lemma valplus (x y : Q) : val (plus x y) = val x + val y := by
  simp only [val,plus,denval]
  push_cast
  field_simp

lemma sameVal : PrimrecRel (fun x y : Q => val x = val y) := by
  have hp : PrimrecRel (fun x y : Q => x.1 * (y.2+1 : ℕ) = y.1 * (x.2+1 : ℕ)) :=
    Primrec.eq.comp₂ (timesNat.comp₂ (fst.comp₂ .left) (succ.comp₂ (snd.comp₂ .right)))
      (timesNat.comp₂ (fst.comp₂ .right) (succ.comp₂ (snd.comp₂ .left)))
  apply hp.of_eq
  intro x y
  unfold val
  rw [div_eq_div_iff (by positivity) (by positivity)]
  norm_cast

lemma countP : Primrec₂ (fun l i => key l i) := by
  let c := fun (l : List ℕ) (i : ℕ) => l.foldr (fun j k => if j = i then k+1 else k) 0
  have cp : Primrec₂ c := (list_foldr fst (const 0)
    (Primrec.ite (Primrec.eq.comp (fst.comp snd) (snd.comp fst))
      (succ.comp (snd.comp snd)) (snd.comp snd)).to₂).to₂
  apply cp.of_eq
  intro l i
  induction l with
  | nil => simp [c,key]
  | cons j l ih =>
    rw [key_cons,Finsupp.add_apply,Finsupp.single_apply,← ih]
    by_cases h : j = i <;> simp [c,h,add_comm]

lemma sameKey : PrimrecRel (fun l r => key l = key r) := by
  have hp : PrimrecRel (fun i (z : List ℕ × List ℕ) => key z.1 i = key z.2 i) :=
    Primrec.eq.comp₂ (countP.comp₂ (fst.comp₂ .right) .left)
      (countP.comp₂ (snd.comp₂ .right) .left)
  have check : PrimrecRel (fun l r : List ℕ => ∀ i ∈ l ++ r, key l i = key r i) :=
    hp.forall_mem_list.comp₂ list_append Primrec₂.pair
  apply check.of_eq
  intro l r
  constructor
  · intro h
    ext i
    by_cases hi : i ∈ l ++ r
    · exact h i hi
    simp only [List.mem_append,not_or] at hi
    simp [key,Multiset.toFinsupp_apply,Multiset.coe_count, List.count_eq_zero_of_not_mem hi.1,
      List.count_eq_zero_of_not_mem hi.2]
  · exact fun h i _ => congrArg (fun d : ℕ →₀ ℕ => d i) h

noncomputable def readC (l : L) (k : List ℕ) : Q :=
  l.foldr (fun t x => if key t.2 = key k then plus t.1 x else x) (0,0)

lemma readP : Primrec₂ readC :=
  (list_foldr fst (const (0,0))
    (Primrec.ite (sameKey.comp (snd.comp (fst.comp snd)) (snd.comp fst))
      (plusP.comp (fst.comp (fst.comp snd)) (snd.comp snd)) (snd.comp snd)).to₂).to₂

lemma coeff (l : L) (k : List ℕ) : (P l).coeff (key k) = val (readC l k) := by
  induction l with
  | nil => simp [nil,readC,val]
  | cons t l ih =>
    rw [cons t l,singleton]
    change (monomial (key t.2) (val t.1)).coeff (key k) + (P l).coeff (key k) =
      val (if key t.2 = key k then plus t.1 (readC l k) else readC l k)
    rw [coeff_monomial,ih]
    split <;> simp [valplus]

lemma absent (l : L) (m : ℕ →₀ ℕ) (h : ∀ t ∈ l, key t.2 ≠ m) : (P l).coeff m = 0 := by
  induction l with
  | nil => simp [nil]
  | cons t l ih =>
    rw [cons t l,singleton]
    change (monomial (key t.2) (val t.1)).coeff m + (P l).coeff m = 0
    rw [coeff_monomial,ite_eq_right (h _ (by simp)),ih (fun x hx => h _ (by simp [hx])),zero_add]

lemma sameP : PrimrecRel (fun l r => P l = P r) := by
  have hp : PrimrecRel (fun t : T => fun z : L × L =>
      val (readC z.1 t.2) = val (readC z.2 t.2)) :=
    sameVal.comp₂ (readP.comp₂ (fst.comp₂ .right) (snd.comp₂ .left))
      (readP.comp₂ (snd.comp₂ .right) (snd.comp₂ .left))
  apply (hp.forall_mem_list.comp₂ list_append Primrec₂.pair).of_eq
  intro l r
  change (∀ t ∈ l ++ r, val (readC l t.2) = val (readC r t.2)) ↔ _
  simp only [← coeff]
  constructor
  · intro h
    ext m
    by_cases he : ∃ t ∈ l ++ r, key t.2 = m
    · obtain ⟨t,ht,rfl⟩ := he
      exact h t ht
    push Not at he
    rw [absent l m (fun t ht => he _ (List.mem_append_left _ ht)),
        absent r m (fun t ht => he _ (List.mem_append_right _ ht))]
  · intro e t _
    rw [e]
end SystemOps

namespace SystemOps
open Primrec SparseArithmetic MvPolynomial
lemma rational (q : ℚ) : ∃ x, val x = q := by
  refine ⟨(q.num,q.den-1),?_⟩
  change (q.num : ℚ) / (↑(q.den - 1) + 1) = q
  rw [← Nat.cast_add_one,Nat.sub_add_cancel q.den_pos,Rat.num_div_den]

lemma surj (q : A) : ∃ l, P l = q := by
  induction q using MvPolynomial.induction_on with
  | C x =>
    obtain ⟨a,ha⟩ := rational x
    exact ⟨[(a,[])],by rw [constP,ha]⟩
  | add x y hx hy =>
    obtain ⟨l,rfl⟩ := hx
    obtain ⟨r,rfl⟩ := hy
    exact ⟨l++r,app ..⟩
  | mul_X x i hx =>
    obtain ⟨l,rfl⟩ := hx
    have eq : P [((1,0),[i])] = X i := by
      rw [split,constP]
      simp [val]
    exact ⟨mul l [((1,0),[i])],by rw [valmul,eq]⟩

def one : L := [((1,0),[])]
lemma oneP : P one = 1 := by
  rw [one,constP]
  simp [val]
def expand (w : List (L × L)) := w.flatMap (fun t => mul t.1 t.2)
lemma expandP : Primrec expand := list_flatMap Primrec.id
  (mulP.comp (fst.comp snd) (snd.comp snd)).to₂
lemma expandEq (w : List (L × L)) :
    P (expand w) = (w.map (fun t => P t.1 * P t.2)).sum := by
  unfold expand
  induction w with
  | nil => simp [nil]
  | cons t w ih => rw [List.flatMap_cons,app,valmul,ih,List.map_cons,List.sum_cons]

def checkUnit (s : List L) (w : List (L × L)) :=
  (w.map (fun t => P t.1 * P t.2)).sum = 1 ∧ ∀ t ∈ w, ∃ l ∈ s, P t.2 = P l

lemma unitP : PrimrecRel checkUnit := by
  have h : PrimrecRel (fun l : L => fun t : L × L => P t.2 = P l) :=
    sameP.comp₂ (snd.comp₂ .right) .left
  have hh : PrimrecRel (fun t : L × L => fun s : List L => ∃ l ∈ s, P t.2 = P l) :=
    h.exists_mem_list.comp₂ .right .left
  have z : PrimrecRel (fun _s : List L => fun w => P (expand w) = P one) :=
    sameP.comp₂ (expandP.comp₂ .right) (Primrec.const one).to₂
  exact (z.and (hh.forall_mem_list.comp₂ .right .left)).of_eq
    (fun z => by simp only [expandEq,oneP,checkUnit])

noncomputable def gens (s : List L) := (s.map P).toFinset
lemma unitOk (s : List L) :
    (∃ w, checkUnit s w) ↔ Ideal.span (gens s : Set A) = ⊤ := by
  classical
  rw [Ideal.eq_top_iff_one]
  constructor
  · rintro ⟨w,hw,h⟩
    rw [← hw]
    apply list_sum_mem
    intro y hy
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hy
    obtain ⟨l,hl,he⟩ := h t ht
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (List.mem_toFinset.mpr
      (List.mem_map.mpr ⟨l,hl,he.symm⟩)))
  · intro h
    obtain ⟨c,_,hc⟩ := (Submodule.mem_span_finset (R := A) (s := gens s) (x := 1)).mp h
    have aux (B : Finset A) (hs : B ⊆ gens s) :
        ∃ w : List (L × L), (w.map (fun t => P t.1 * P t.2)).sum = ∑ x ∈ B, c x • x ∧
          ∀ t ∈ w, ∃ l ∈ s, P t.2 = P l := by
      induction B using Finset.induction_on with
      | empty => exact ⟨[],by simp⟩
      | @insert x B hx ih =>
        obtain ⟨w,hw,hh⟩ := ih (Finset.Subset.trans (Finset.subset_insert _ _) hs)
        obtain ⟨l,hl,e⟩ := List.mem_map.mp (List.mem_toFinset.mp
          (show x ∈ (s.map P).toFinset from hs (Finset.mem_insert_self _ _)))
        obtain ⟨a,ha⟩ := surj (c x)
        refine ⟨(a,l)::w,?_,?_⟩
        · rw [List.map_cons,List.sum_cons,hw,Finset.sum_insert hx]
          simp only [ha,e,smul_eq_mul]
        · intro t ht
          rcases List.mem_cons.mp ht with rfl|ht
          · exact ⟨l,hl,rfl⟩
          exact hh t ht
    obtain ⟨w,hw,hh⟩ := aux _ (Finset.Subset.refl _)
    exact ⟨w,hw.trans hc,hh⟩
end SystemOps
theorem Conjectures.CenterManuscripts.SystemUnitVerification : (by
  classical
  exact let L := List ((ℤ × ℕ) × List ℕ); let P := fun l : L => (l.map (fun t => (MvPolynomial.monomial (t.2 : Multiset ℕ).toFinsupp ((t.1.1 : ℚ) / ((t.1.2 : ℚ) + 1)) : MvPolynomial ℕ ℚ))).sum; let I := fun s : List L => Ideal.span ((s.map P).toFinset : Set (MvPolynomial ℕ ℚ)); let test := fun (s : List L) (w : List (L × L)) => (w.map (fun t => P t.1 * P t.2)).sum = 1 ∧ ∀ t ∈ w, ∃ l ∈ s, P t.2 = P l; PrimrecRel test ∧ ∀ s, ((∃ w, test s w) ↔ I s = ⊤)) := by
  classical
  intro L P I test
  exact ⟨SystemOps.unitP,SystemOps.unitOk⟩
