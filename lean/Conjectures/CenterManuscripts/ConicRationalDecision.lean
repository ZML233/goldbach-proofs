import Mathlib.Computability.Primrec.List
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Ring.Abs
import Conjectures.CenterManuscripts.HilbertHeightEnumeration
import Conjectures.CenterManuscripts.ConicSmallZero

namespace ConicRationalDecision

open Primrec Denumerable
open HilbertExactEvaluation

abbrev V := ℤ × ℤ × ℤ
abbrev W := ℚ × ℚ × ℚ
abbrev Code := ℕ × ℕ × ℕ

def sol (a : V) : Prop :=
  ∃ x : W, x≠0 ∧ a.1*x.1^2+a.2.1*x.2.1^2+a.2.2*x.2.2^2=0

def QZ (a x : V) : ℤ := a.1*x.1*x.1+a.2.1*x.2.1*x.2.1+a.2.2*x.2.2*x.2.2
def H (x : V) : ℤ := max |x.1| (max |x.2.1| |x.2.2|)
def S (a : V) : ℤ := |a.1|+|a.2.1|+|a.2.2|

theorem clear_denominators (a : V) (h : sol a) : ∃ u : V, u≠0 ∧ QZ a u=0 := by
  obtain ⟨⟨x,y,z⟩, hn,hq⟩ := h
  change (a.1:ℚ)*x^2+(a.2.1:ℚ)*y^2+(a.2.2:ℚ)*z^2=0 at hq
  let d : ℚ := (x.den:ℚ)*(y.den:ℚ)*(z.den:ℚ)
  have hz (t : ℚ) : (t.den:ℚ)≠0 := by exact_mod_cast t.den_nz
  have hd : d≠0 := mul_ne_zero (mul_ne_zero (hz x) (hz y)) (hz z)
  let u : ℤ := x.num*(y.den:ℤ)*z.den
  let v : ℤ := y.num*(x.den:ℤ)*z.den
  let w : ℤ := z.num*(x.den:ℤ)*y.den
  have hu : (u:ℚ)=d*x := by
    dsimp [u,d]
    push_cast
    calc _ = (x.den:ℚ)*(y.den:ℚ)*(z.den:ℚ)*((x.num:ℚ)/x.den) := by
           field_simp [hz] <;> ring
      _ = _ := by rw [Rat.num_div_den]
  have hv : (v:ℚ)=d*y := by
    dsimp [v,d]
    push_cast
    calc _ = (x.den:ℚ)*(y.den:ℚ)*(z.den:ℚ)*((y.num:ℚ)/y.den) := by
           field_simp [hz] <;> ring
      _ = _ := by rw [Rat.num_div_den]
  have hw : (w:ℚ)=d*z := by
    dsimp [w,d]
    push_cast
    calc _ = (x.den:ℚ)*(y.den:ℚ)*(z.den:ℚ)*((z.num:ℚ)/z.den) := by
           field_simp [hz] <;> ring
      _ = _ := by rw [Rat.num_div_den]
  refine ⟨(u,v,w),?_,?_⟩
  · intro he
    apply hn
    have eu : u=0 := congrArg Prod.fst he
    have ev : v=0 := congrArg (fun t : V => t.2.1) he
    have ew : w=0 := congrArg (fun t : V => t.2.2) he
    exact Prod.ext ((mul_eq_zero.mp (by simpa [eu] using hu.symm)).resolve_left hd)
      (Prod.ext ((mul_eq_zero.mp (by simpa [ev] using hv.symm)).resolve_left hd)
        ((mul_eq_zero.mp (by simpa [ew] using hw.symm)).resolve_left hd))
  · have he : (a.1:ℚ)*(u:ℚ)*(u:ℚ)+(a.2.1:ℚ)*(v:ℚ)*(v:ℚ)+(a.2.2:ℚ)*(w:ℚ)*(w:ℚ)=0 := by
      rw [hu,hv,hw]
      linear_combination d^2*hq
    unfold QZ
    exact_mod_cast he

theorem integral_sol (a u : V) (hn : u≠0) (hq : QZ a u=0) : sol a := by
  refine ⟨((u.1:ℚ),(u.2.1:ℚ),(u.2.2:ℚ)),?_,?_⟩
  · intro h
    apply hn
    have hu : (u.1:ℚ)=0 := congrArg (fun y : W => y.1) h
    have hv : (u.2.1:ℚ)=0 := congrArg (fun y : W => y.2.1) h
    have hw : (u.2.2:ℚ)=0 := congrArg (fun y : W => y.2.2) h
    exact Prod.ext (Int.cast_eq_zero.mp hu)
      (Prod.ext (Int.cast_eq_zero.mp hv) (Int.cast_eq_zero.mp hw))
  · have h : a.1*u.1^2+a.2.1*u.2.1^2+a.2.2*u.2.2^2=0 := by simpa only [QZ,pow_two,mul_assoc] using hq
    change (a.1:ℚ)*(u.1:ℚ)^2+(a.2.1:ℚ)*(u.2.1:ℚ)^2+(a.2.2:ℚ)*(u.2.2:ℚ)^2=0
    exact_mod_cast h

def magnitude (z : ℤ) : ℕ := HilbertRationalCodec.unsigned (Equiv.intEquivNat z)

private theorem magnitude_prim : Primrec magnitude := by
  have h : Primrec (Equiv.intEquivNat : ℤ→ℕ) :=
    (Primrec.encode : Primrec (@Encodable.encode ℤ Denumerable.int.toEncodable)).of_eq
      (fun z => by cases z <;> rfl)
  exact HilbertRationalCodec.prim_unsigned.comp h

def bound (a : V) : ℕ := (3*(magnitude a.1+magnitude a.2.1+magnitude a.2.2)+2)^3

theorem bound_spec (a : V) : (bound a : ℤ)=(3*S a+2)^3 := by
  simp only [bound,magnitude,HilbertRationalCodec.unsigned_int,Nat.cast_pow,Nat.cast_add,
    Nat.cast_mul,Nat.cast_ofNat,Int.natCast_natAbs,S]

private theorem bound_prim : Primrec bound := by
  have h : Primrec (fun a : V => 3*(magnitude a.1+magnitude a.2.1+magnitude a.2.2)+2) :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 3)
      (Primrec.nat_add.comp (Primrec.nat_add.comp (magnitude_prim.comp Primrec.fst)
        (magnitude_prim.comp (Primrec.fst.comp Primrec.snd)))
        (magnitude_prim.comp (Primrec.snd.comp Primrec.snd)))) (Primrec.const 2)
  exact (Primrec.nat_mul.comp (Primrec.nat_mul.comp h h) h).of_eq (by intro a; simp [bound,pow_succ,mul_assoc])

def codeBox (n : ℕ) : List Code :=
  (List.range n).product ((List.range n).product (List.range n))

private theorem prim_product {α β : Type*} [Primcodable α] [Primcodable β] :
    Primrec₂ (List.product : List α → List β → List (α×β)) := by
  have h : Primrec (fun p : (List α × List β) × α =>
    p.1.2.map (fun b => (p.2,b))) :=
    Primrec.list_map (Primrec.snd.comp Primrec.fst) ((Primrec.snd.comp Primrec.fst).pair Primrec.snd).to₂
  have hh : Primrec (fun p : List α × List β => p.1.product p.2) :=
    Primrec.list_flatMap Primrec.fst h.to₂
  exact hh.to₂

private theorem prim_codeBox : Primrec codeBox :=
  prim_product.comp Primrec.list_range (prim_product.comp Primrec.list_range Primrec.list_range)

def decodeTriple (c : Code) : V := (ofNat ℤ c.1,ofNat ℤ c.2.1,ofNat ℤ c.2.2)

private theorem prim_decodeTriple : Primrec decodeTriple :=
  ((Primrec.ofNat ℤ).comp Primrec.fst).pair
    (((Primrec.ofNat ℤ).comp (Primrec.fst.comp Primrec.snd)).pair
      ((Primrec.ofNat ℤ).comp (Primrec.snd.comp Primrec.snd)))

def term (a b : ℤ) : Fraction :=
  mul (fromInt a) (mul (fromInt b) (fromInt b))

private theorem prim_term : Primrec₂ term :=
  prim_mul.comp (prim_fromInt.comp Primrec.fst)
    (prim_mul.comp (prim_fromInt.comp Primrec.snd) (prim_fromInt.comp Primrec.snd))

private theorem term_den (a b : ℤ) : (term a b).2≠0 := by simp [term,mul,fromInt]

private theorem term_value (a b : ℤ) : value (term a b)=(a:ℚ)*b*b := by
  unfold term
  rw [value_mul _ _ (by simp [fromInt]) (by simp [mul,fromInt]),
    value_mul _ _ (by simp [fromInt]) (by simp [fromInt])]
  simp [value_fromInt,mul_assoc]

def eval (a x : V) : Fraction :=
  add (add (term a.1 x.1) (term a.2.1 x.2.1)) (term a.2.2 x.2.2)

private theorem prim_eval : Primrec₂ eval :=
  prim_add.comp
    (prim_add.comp (prim_term.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
      (prim_term.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))
    (prim_term.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))

private theorem eval_den (a x : V) : (eval a x).2≠0 := by simp [eval,term,add,mul,fromInt]

private theorem eval_value (a x : V) : value (eval a x)=(QZ a x:ℚ) := by
  simp only [eval]
  rw [value_add,value_add]
  · simp only [term_value,QZ,Int.cast_add,Int.cast_mul]
  all_goals simp [term,add,mul,fromInt]

def checker (c : Code) (a : V) : Prop :=
  decodeTriple c≠0 ∧ (eval a (decodeTriple c)).1.1=(eval a (decodeTriple c)).1.2
instance (c : Code) (a : V) : Decidable (checker c a) := by unfold checker; infer_instance

private theorem prim_checker : PrimrecRel checker := by
  have h : Primrec (fun p : Code × V => eval p.2 (decodeTriple p.1)) :=
    prim_eval.comp Primrec.snd (prim_decodeTriple.comp Primrec.fst)
  exact PrimrecPred.and (PrimrecPred.not (Primrec.eq.comp (prim_decodeTriple.comp Primrec.fst) (Primrec.const 0)))
    (Primrec.eq.comp (Primrec.fst.comp (Primrec.fst.comp h)) (Primrec.snd.comp (Primrec.fst.comp h)))

theorem checker_spec (c : Code) (a : V) : checker c a ↔ decodeTriple c≠0 ∧ QZ a (decodeTriple c)=0 := by
  unfold checker
  have hd : ((eval a (decodeTriple c)).2:ℚ)≠0 := by exact_mod_cast eval_den a (decodeTriple c)
  have he := eval_value a (decodeTriple c)
  unfold value signedValue at he
  refine and_congr_right (fun _ => ?_)
  have hcast : QZ a (decodeTriple c)=0 ↔ (QZ a (decodeTriple c):ℚ)=0 := by
    exact Int.cast_eq_zero.symm
  rw [hcast,← he,div_eq_zero_iff,or_iff_left hd,sub_eq_zero,Nat.cast_inj]

def test (a : V) : Prop := ∃ c ∈ codeBox (2*bound a+1), checker c a

theorem prim_test : PrimrecPred test := by
  have h : Primrec (fun a : V => codeBox (2*bound a+1)) :=
    prim_codeBox.comp (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) bound_prim))
  exact (PrimrecRel.exists_mem_list prim_checker).comp h Primrec.id

private theorem encode_le (x : ℤ) : Encodable.encode x≤2*x.natAbs := by
  cases x with
  | ofNat n => change 2*n≤2*n; exact le_rfl
  | negSucc n => change 2*n+1≤2*(n+1); omega

theorem test_spec (a : V) : test a ↔ sol a := by
  constructor
  · rintro ⟨c,_,hc⟩
    exact integral_sol a (decodeTriple c) ((checker_spec c a).mp hc).1 ((checker_spec c a).mp hc).2
  · intro h
    obtain ⟨x,hx,hz,hH⟩ := Conjectures.CenterManuscripts.ConicSmallZero a (clear_denominators a h)
    change QZ a x=0 at hz
    change H x≤(3*S a+2)^3 at hH
    rw [← bound_spec a] at hH
    have hlim (i : ℤ) (hi : |i|≤H x) : Encodable.encode i<2*bound a+1 := by
      have hn : i.natAbs≤bound a := by
        have hh : (i.natAbs:ℤ)≤(bound a:ℤ) := by rw [Int.natCast_natAbs]; exact hi.trans hH
        exact_mod_cast hh
      have := encode_le i
      omega
    let c : Code := (Encodable.encode x.1,Encodable.encode x.2.1,Encodable.encode x.2.2)
    have hc : decodeTriple c=x :=
      Prod.ext (ofNat_encode x.1) (Prod.ext (ofNat_encode x.2.1) (ofNat_encode x.2.2))
    refine ⟨c,?_,(checker_spec c a).mpr (by simpa only [hc] using And.intro hx hz)⟩
    refine List.mem_product.mpr ⟨?_,List.mem_product.mpr ⟨?_,?_⟩⟩
    · exact List.mem_range.mpr (hlim _ (le_max_left _ _))
    · exact List.mem_range.mpr (hlim _ ((le_max_left _ _).trans (le_max_right _ _)))
    · exact List.mem_range.mpr (hlim _ ((le_max_right _ _).trans (le_max_right _ _)))

end ConicRationalDecision

theorem Conjectures.CenterManuscripts.ConicRationalDecision : (by
  classical
  exact let V := ℤ × ℤ × ℤ; let sol := fun a : V => ∃ x : ℚ × ℚ × ℚ, x ≠ 0 ∧ a.1*x.1^2+a.2.1*x.2.1^2+a.2.2*x.2.2^2 = (0:ℚ); PrimrecPred sol) := by
  exact ConicRationalDecision.prim_test.of_eq ConicRationalDecision.test_spec
