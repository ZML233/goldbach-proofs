import Mathlib.Computability.Primrec.List
import Mathlib.Data.Rat.Denumerable
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Computability.Partrec
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

namespace HilbertRationalCodec

open Encodable Primrec

def unsigned (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else n / 2 + 1

theorem prim_unsigned : Primrec unsigned :=
  Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp .id (Primrec.const 2)) (Primrec.const 0))
    (Primrec.nat_div.comp .id (Primrec.const 2))
    (Primrec.nat_add.comp (Primrec.nat_div.comp .id (Primrec.const 2)) (Primrec.const 1))

theorem unsigned_int (i : ℤ) : unsigned (Equiv.intEquivNat i) = i.natAbs := by
  cases i with
  | ofNat j =>
    change unsigned (2*j) = j
    simp [unsigned]
  | negSucc j =>
    change unsigned (2*j+1) = j+1
    simp [unsigned, Nat.add_mod]; omega

def canonical (a b : ℕ) : Prop := 0 < b ∧ Nat.Coprime a b

instance (a b : ℕ) : Decidable (canonical a b) := inferInstanceAs (Decidable (0 < b ∧ a.Coprime b))

private def notCommon (d : ℕ) (ab : ℕ × ℕ) : Prop :=
  1 < d → ab.1 % d ≠ 0 ∨ ab.2 % d ≠ 0

private instance (d : ℕ) (ab : ℕ × ℕ) : Decidable (notCommon d ab) := by
  unfold notCommon
  infer_instance

private theorem notCommon_computable : PrimrecRel notCommon := by
  classical
  refine PrimrecPred.of_eq (p := fun p : ℕ × (ℕ × ℕ) =>
    ¬ 1 < p.1 ∨ (p.2.1 % p.1 ≠ 0 ∨ p.2.2 % p.1 ≠ 0)) ?_ (fun p => by unfold notCommon; tauto)
  apply PrimrecPred.or
  · exact PrimrecPred.not (Primrec.nat_lt.comp (Primrec.const 1) Primrec.fst)
  · apply PrimrecPred.or
    · exact PrimrecPred.not (Primrec.eq.comp
        (Primrec.nat_mod.comp (Primrec.fst.comp Primrec.snd) Primrec.fst) (Primrec.const 0))
    · exact PrimrecPred.not (Primrec.eq.comp
        (Primrec.nat_mod.comp (Primrec.snd.comp Primrec.snd) Primrec.fst) (Primrec.const 0))

private theorem canonical_iff (ab : ℕ × ℕ) :
    (0 < ab.2 ∧ ∀ d < ab.2+1, notCommon d ab) ↔ canonical ab.1 ab.2 := by
  constructor
  · rintro ⟨hb, h⟩
    refine ⟨hb, ?_⟩
    change Nat.gcd ab.1 ab.2 = 1
    have hg := Nat.gcd_pos_of_pos_right ab.1 hb
    have hle := Nat.gcd_le_right ab.1 hb
    by_contra! hh
    specialize h (Nat.gcd ab.1 ab.2) (by omega) (by omega)
    exact h.elim (fun hn => hn (Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left ..)))
      (fun hn => hn (Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right ..)))
  · rintro ⟨hb, h⟩
    refine ⟨hb, ?_⟩
    intro d _ hd
    by_contra! hh
    have hdiv : d ∣ Nat.gcd ab.1 ab.2 := Nat.dvd_gcd
      (Nat.dvd_of_mod_eq_zero hh.1) (Nat.dvd_of_mod_eq_zero hh.2)
    have : d ≤ 1 := Nat.le_of_dvd (by decide) (show d ∣ 1 by simpa [h.gcd_eq_one] using hdiv)
    omega

theorem canonical_computable : PrimrecRel canonical := by
  apply PrimrecPred.of_eq _ canonical_iff
  apply PrimrecPred.and
  · exact Primrec.nat_lt.comp (Primrec.const 0) Primrec.snd
  · exact ((PrimrecRel.forall_mem_list notCommon_computable).comp
      (Primrec.list_range.comp (Primrec.succ.comp Primrec.snd)) Primrec.id).of_eq (by simp)

def valid (k : ℕ) : Prop := canonical (unsigned k.unpair.1) k.unpair.2

instance (k : ℕ) : Decidable (valid k) := inferInstanceAs
  (Decidable (canonical (unsigned k.unpair.1) k.unpair.2))

theorem valid_computable : PrimrecPred valid :=
  canonical_computable.comp (prim_unsigned.comp (Primrec.fst.comp Primrec.unpair))
    (Primrec.snd.comp Primrec.unpair)

def rawCode (x : ℚ) : ℕ := Nat.pair (Equiv.intEquivNat x.num) x.den

theorem rawCode_valid (x : ℚ) : valid (rawCode x) := by
  simp only [rawCode, valid, Nat.unpair_pair, unsigned_int]
  exact ⟨x.pos,x.reduced⟩

theorem valid_range (k : ℕ) : valid k ↔ k ∈ Set.range rawCode := by
  constructor
  · intro hk
    let z := Equiv.intEquivNat.symm k.unpair.1
    have hi : Equiv.intEquivNat z = k.unpair.1 := Equiv.apply_symm_apply _ _
    have hu : unsigned k.unpair.1 = z.natAbs := hi ▸ unsigned_int z
    have hcanon := (show canonical (unsigned k.unpair.1) k.unpair.2 from hk)
    rw [hu] at hcanon
    let q : ℚ := ⟨z,k.unpair.2,hcanon.1.ne',hcanon.2⟩
    exact ⟨q, by simp [rawCode,q,hi]⟩
  · rintro ⟨q,rfl⟩
    exact rawCode_valid q

def denseIndex (k : ℕ) : ℕ := ((List.range k).filter valid).length

theorem denseIndex_computable : Primrec denseIndex :=
  Primrec.list_length.comp ((Primrec.listFilter valid_computable).comp Primrec.list_range)

theorem rawCode_enc (q : ℚ) : @Encodable.encode ℚ Rat.instEncodable q = rawCode q := by
  cases q
  rfl

theorem denseIndex_encode (q : ℚ) :
    @Encodable.encode ℚ Rat.instDenumerable.toEncodable q = denseIndex (rawCode q) := by
  change (List.range (@Encodable.encode ℚ Rat.instEncodable q)).countP _ = _
  rw [List.countP_eq_length_filter, rawCode_enc]
  congr 2
  funext k
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  rw [show @Encodable.encode ℚ Rat.instEncodable = rawCode from funext rawCode_enc]
  exact (valid_range k).symm

end HilbertRationalCodec

namespace HilbertExactEvaluation

open Primrec

abbrev Signed := ℕ × ℕ
abbrev Fraction := Signed × ℕ

def splitInt (n : ℕ) : Signed :=
  if n % 2 = 0 then (n / 2, 0) else (0, n / 2 + 1)

def signedValue (x : Signed) : ℚ := (x.1 : ℚ) - x.2
def value (x : Fraction) : ℚ := signedValue x.1 / x.2

theorem signedValue_encode (z : ℤ) :
    signedValue (splitInt (Equiv.intEquivNat z)) = (z : ℚ) := by
  cases z with
  | ofNat n =>
    change signedValue (splitInt (2*n)) = ((n : ℤ) : ℚ)
    simp [signedValue, splitInt]
  | negSucc n =>
    change signedValue (splitInt (2*n+1)) = (Int.negSucc n : ℚ)
    have h : (2*n+1)/2 = n := by omega
    simp [signedValue, splitInt, Nat.add_mod, h, Int.cast_negSucc, Nat.cast_add]

theorem prim_splitInt : Primrec splitInt := by
  have hh : Primrec ((· / 2) : ℕ → ℕ) := Primrec.nat_div.comp .id (Primrec.const 2)
  exact Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp .id (Primrec.const 2)) (Primrec.const 0))
    (hh.pair (Primrec.const 0)) ((Primrec.const 0).pair (Primrec.succ.comp hh))

def fromInt (z : ℤ) : Fraction := (splitInt (Equiv.intEquivNat z), 1)
def fromCode (p : ℕ) : Fraction := (splitInt p.unpair.1, p.unpair.2)

def addS (x y : Signed) : Signed := (x.1+y.1, x.2+y.2)
def mulS (x y : Signed) : Signed := (x.1*y.1+x.2*y.2, x.1*y.2+x.2*y.1)
def scaleS (n : ℕ) (x : Signed) : Signed := (n*x.1,n*x.2)

def add (x y : Fraction) : Fraction :=
  (addS (scaleS y.2 x.1) (scaleS x.2 y.1), x.2*y.2)
def mul (x y : Fraction) : Fraction := (mulS x.1 y.1, x.2*y.2)
def one : Fraction := ((1,0),1)
def zero : Fraction := ((0,0),1)

def pow (x : Fraction) (n : ℕ) : Fraction := (mul x)^[n] one

theorem prim_fromCode : Primrec fromCode :=
  (prim_splitInt.comp (Primrec.fst.comp Primrec.unpair)).pair
    (Primrec.snd.comp Primrec.unpair)

theorem prim_fromInt : Primrec fromInt := by
  have hcode : Primrec (Equiv.intEquivNat : ℤ → ℕ) := by
    exact (Primrec.encode : Primrec (@Encodable.encode ℤ (Denumerable.int.toEncodable))).of_eq (fun z => by cases z <;> rfl)
  exact (prim_splitInt.comp hcode).pair (Primrec.const 1)

private theorem prim_addS : Primrec₂ addS :=
  (Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)).pair
    (Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))

private theorem prim_mulS : Primrec₂ mulS :=
  (Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))).pair
  (Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)))

private theorem prim_scaleS : Primrec₂ scaleS :=
  (Primrec.nat_mul.comp Primrec.fst (Primrec.fst.comp Primrec.snd)).pair
    (Primrec.nat_mul.comp Primrec.fst (Primrec.snd.comp Primrec.snd))

theorem prim_add : Primrec₂ add := by
  have hA := prim_scaleS.comp (Primrec.snd.comp (Primrec.snd : Primrec (Prod.snd : Fraction × Fraction → Fraction)))
    (Primrec.fst.comp (Primrec.fst : Primrec (Prod.fst : Fraction × Fraction → Fraction)))
  have hB := prim_scaleS.comp (Primrec.snd.comp (Primrec.fst : Primrec (Prod.fst : Fraction × Fraction → Fraction)))
    (Primrec.fst.comp (Primrec.snd : Primrec (Prod.snd : Fraction × Fraction → Fraction)))
  exact (prim_addS.comp hA hB).pair
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))

theorem prim_mul : Primrec₂ mul :=
  (prim_mulS.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)).pair
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))

theorem prim_pow : Primrec₂ pow :=
  Primrec.nat_iterate Primrec.snd (Primrec.const one)
    (prim_mul.comp₂ (Primrec.fst.comp₂ Primrec₂.left) Primrec₂.right)

@[simp] theorem value_one : value one = 1 := by norm_num [value, signedValue, one]
@[simp] theorem value_zero : value zero = 0 := by norm_num [value, signedValue, zero]

theorem value_fromInt (z : ℤ) : value (fromInt z) = z := by
  simp [value,fromInt,signedValue_encode]

theorem value_add (x y : Fraction) (hx : x.2 ≠ 0) (hy : y.2 ≠ 0) :
    value (add x y) = value x + value y := by
  have hx' : (x.2 : ℚ) ≠ 0 := by exact_mod_cast hx
  have hy' : (y.2 : ℚ) ≠ 0 := by exact_mod_cast hy
  simp only [value, signedValue, add, addS, scaleS, Nat.cast_add, Nat.cast_mul]
  field_simp
  ring

theorem value_mul (x y : Fraction) (hx : x.2 ≠ 0) (hy : y.2 ≠ 0) :
    value (mul x y) = value x * value y := by
  have hx' : (x.2 : ℚ) ≠ 0 := by exact_mod_cast hx
  have hy' : (y.2 : ℚ) ≠ 0 := by exact_mod_cast hy
  simp only [value, signedValue, mul, mulS, Nat.cast_add, Nat.cast_mul]
  field_simp
  ring

theorem pow_spec (x : Fraction) (hx : x.2 ≠ 0) (n : ℕ) :
    (pow x n).2 ≠ 0 ∧ value (pow x n) = value x ^ n := by
  induction n with
  | zero => simp [pow,one,value,signedValue]
  | succ n ih =>
    rw [show pow x (n+1) = mul x (pow x n) from Function.iterate_succ_apply' ..]
    exact ⟨Nat.mul_ne_zero hx ih.1, by rw [value_mul x _ hx ih.1, ih.2, pow_succ']⟩

abbrev Mono := ℤ × ℕ × ℕ

def evaluateTerm (xy : Fraction × Fraction) (t : Mono) : Fraction :=
  mul (mul (fromInt t.1) (pow xy.1 t.2.1)) (pow xy.2 t.2.2)

def evaluate (xy : Fraction × Fraction) (l : List Mono) : Fraction :=
  l.foldr (fun t z => add (evaluateTerm xy t) z) zero

theorem prim_evaluateTerm : Primrec₂ evaluateTerm := by
  have hc : Primrec (fun p : (Fraction × Fraction) × Mono => fromInt p.2.1) :=
    prim_fromInt.comp (Primrec.fst.comp Primrec.snd)
  have hx : Primrec (fun p : (Fraction × Fraction) × Mono => pow p.1.1 p.2.2.1) :=
    prim_pow.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
  have hy : Primrec (fun p : (Fraction × Fraction) × Mono => pow p.1.2 p.2.2.2) :=
    prim_pow.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  exact (prim_mul.comp (prim_mul.comp hc hx) hy).to₂

theorem prim_evaluate : Primrec₂ evaluate := by
  change Primrec (fun p : (Fraction × Fraction) × List Mono => evaluate p.1 p.2)
  unfold evaluate
  have hs : Primrec₂ (fun (a : (Fraction × Fraction) × List Mono) (p : Mono × Fraction) =>
      add (evaluateTerm a.1 p.1) p.2) :=
    prim_add.comp₂
      (prim_evaluateTerm.comp₂ (Primrec.fst.comp₂ Primrec₂.left)
        (Primrec.fst.comp₂ Primrec₂.right))
      (Primrec.snd.comp₂ Primrec₂.right)
  exact Primrec.list_foldr (show Primrec (fun p : (Fraction × Fraction) × List Mono => p.2)
    from Primrec.snd) (Primrec.const zero) hs

theorem eval_spec (xy : Fraction × Fraction) (l : List Mono)
    (hx : xy.1.2 ≠ 0) (hy : xy.2.2 ≠ 0) :
    (evaluate xy l).2 ≠ 0 ∧ value (evaluate xy l) =
      (l.map (fun t => (t.1 : ℚ)*value xy.1 ^ t.2.1*value xy.2 ^ t.2.2)).sum := by
  induction l with
  | nil => simp [evaluate,zero,value,signedValue]
  | cons t l ih =>
    have hpx := pow_spec xy.1 hx t.2.1
    have hpy := pow_spec xy.2 hy t.2.2
    have hci : (fromInt t.1).2 ≠ 0 := by simp [fromInt]
    have hmid : (mul (fromInt t.1) (pow xy.1 t.2.1)).2 ≠ 0 :=
      Nat.mul_ne_zero hci hpx.1
    have hterm : (evaluateTerm xy t).2 ≠ 0 := Nat.mul_ne_zero hmid hpy.1
    have hval : value (evaluateTerm xy t) = (t.1 : ℚ)*value xy.1 ^ t.2.1*value xy.2 ^ t.2.2 := by
      unfold evaluateTerm
      rw [value_mul _ _ hmid hpy.1, value_mul _ _ hci hpx.1, value_fromInt, hpx.2, hpy.2]
    change (add (evaluateTerm xy t) (evaluate xy l)).2 ≠ 0 ∧
      value (add (evaluateTerm xy t) (evaluate xy l)) = _
    exact ⟨Nat.mul_ne_zero hterm ih.1, by rw [value_add _ _ hterm ih.1, hval, ih.2]; rfl⟩

end HilbertExactEvaluation

namespace HilbertEnumeration

open HilbertExactEvaluation HilbertRationalCodec

private def outcome (k : ℕ) : ℚ :=
  Denumerable.ofNat ℚ (denseIndex k)

private theorem outcome_raw (q : ℚ) : outcome (rawCode q) = q := by
  unfold outcome
  rw [← denseIndex_encode, Denumerable.ofNat_encode]

private theorem value_raw (q : ℚ) : value (fromCode (rawCode q)) = q := by
  simp only [value, fromCode, rawCode, Nat.unpair_pair, signedValue_encode, Rat.num_div_den]

private def test (k : ℕ) (l : List Mono) : Prop :=
  valid k.unpair.1 ∧ valid k.unpair.2 ∧
  let o := evaluate (fromCode k.unpair.1, fromCode k.unpair.2) l
  o.1.1 = o.1.2

private instance (k : ℕ) (l : List Mono) : Decidable (test k l) := by unfold test; infer_instance

private theorem prim_test : PrimrecRel test := by
  have hl : Primrec (fun p : ℕ × List Mono => p.1.unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)
  have hr : Primrec (fun p : ℕ × List Mono => p.1.unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)
  have hE : Primrec (fun p : ℕ × List Mono =>
      evaluate (fromCode p.1.unpair.1,fromCode p.1.unpair.2) p.2) :=
    prim_evaluate.comp ((prim_fromCode.comp hl).pair (prim_fromCode.comp hr)) Primrec.snd
  exact (valid_computable.comp hl).and ((valid_computable.comp hr).and
    (Primrec.eq.comp (Primrec.fst.comp (Primrec.fst.comp hE)) (Primrec.snd.comp (Primrec.fst.comp hE))))

private def limit (b : ℕ) : ℕ :=
  let m := Nat.pair (2*b+1) b
  Nat.pair m m + 1

private theorem prim_limit : Primrec limit := by
  let m (b : ℕ) := Nat.pair (2*b+1) b
  have hm : Primrec m := Primrec₂.natPair.comp
    (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)) Primrec.id
  exact Primrec.succ.comp (Primrec₂.natPair.comp hm hm)

private def point (k : ℕ) : ℚ × ℚ :=
  (outcome k.unpair.1, outcome k.unpair.2)

def enumerate (b : ℕ) (l : List Mono) : List (ℚ × ℚ) :=
  ((List.range (limit b)).filter (fun k => test k l)).map point

theorem prim_enumerate : Primrec₂ enumerate := by
  have hp : Primrec point :=
    ((Primrec.ofNat ℚ).comp (denseIndex_computable.comp (Primrec.fst.comp Primrec.unpair))).pair
      ((Primrec.ofNat ℚ).comp (denseIndex_computable.comp (Primrec.snd.comp Primrec.unpair)))
  change Primrec (fun p : ℕ × List Mono => enumerate p.1 p.2)
  unfold enumerate
  exact Primrec.list_map
    ((PrimrecRel.listFilter prim_test).comp
      (Primrec.list_range.comp (prim_limit.comp Primrec.fst)) Primrec.snd)
    (hp.comp Primrec.snd).to₂

private theorem key_injective {k j : ℕ} {l : List Mono} (hk : test k l) (hj : test j l)
    (he : point k = point j) : k = j := by
  obtain ⟨q,hq⟩ := (valid_range k.unpair.1).mp hk.1
  obtain ⟨r,hr⟩ := (valid_range k.unpair.2).mp hk.2.1
  obtain ⟨u,hu⟩ := (valid_range j.unpair.1).mp hj.1
  obtain ⟨v,hv⟩ := (valid_range j.unpair.2).mp hj.2.1
  have heq : (q,r) = (u,v) := by
    simpa [point,← hq,← hr,← hu,← hv,outcome_raw] using he
  have hqu : q = u := congrArg Prod.fst heq
  have hrv : r = v := congrArg Prod.snd heq
  have hpr : k.unpair = j.unpair := Prod.ext
    (by rw [← hq,← hu,hqu])
    (by rw [← hr,← hv,hrv])
  simpa using congrArg (fun t : ℕ × ℕ => Nat.pair t.1 t.2) hpr

theorem enumerate_nodup (b : ℕ) (l : List Mono) : (enumerate b l).Nodup := by
  unfold enumerate
  refine List.Nodup.map_on ?_ (List.nodup_range.filter _)
  intro i hi j hj he
  exact key_injective (of_decide_eq_true (List.mem_filter.mp hi).2) (of_decide_eq_true (List.mem_filter.mp hj).2) he

def evaluateRational (l : List Mono) (u : ℚ × ℚ) : ℚ :=
  (l.map (fun t => (t.1 : ℚ) * u.1^t.2.1 * u.2^t.2.2)).sum

private theorem test_iff {k : ℕ} (hk₁ : valid k.unpair.1) (hk₂ : valid k.unpair.2) (l : List Mono) :
    test k l ↔ evaluateRational l (point k) = 0 := by
  obtain ⟨q,hq⟩ := (valid_range k.unpair.1).mp hk₁
  obtain ⟨r,hr⟩ := (valid_range k.unpair.2).mp hk₂
  unfold test point evaluateRational
  simp only [hk₁,hk₂,true_and]
  rw [← hq,← hr,outcome_raw,outcome_raw]
  have hd (s : ℚ) : (fromCode (rawCode s)).2 ≠ 0 := by
    simpa [fromCode,rawCode] using s.den_nz
  obtain ⟨hden,he⟩ := eval_spec (fromCode (rawCode q),fromCode (rawCode r)) l (hd q) (hd r)
  simp only [value_raw] at he
  rw [← he]
  unfold value signedValue
  rw [div_eq_zero_iff]
  simp only [show ((evaluate (fromCode (rawCode q), fromCode (rawCode r)) l).2 : ℚ) ≠ 0
    by exact_mod_cast hden, or_false, sub_eq_zero]
  norm_cast

private theorem code_le (q : ℚ) (b : ℕ) (ha : q.num.natAbs ≤ b) (hd : q.den ≤ b) :
    rawCode q ≤ Nat.pair (2*b+1) b := by
  have h1 : Equiv.intEquivNat q.num ≤ 2*b+1 := by
    generalize h : q.num = z at ha ⊢
    cases z with
    | ofNat t => change 2*t ≤ 2*b+1; change t ≤ b at ha; omega
    | negSucc t => change 2*t+1 ≤ 2*b+1; change t+1 ≤ b at ha; omega
  exact ((show StrictMono (fun i => Nat.pair i q.den) from fun _ _ h =>
      Nat.pair_lt_pair_left _ h).monotone h1).trans
    ((show StrictMono (Nat.pair (2*b+1)) from fun _ _ h =>
      Nat.pair_lt_pair_right _ h).monotone hd)

theorem mem_of_root_in_box {b : ℕ} {l : List Mono} {u : ℚ × ℚ}
    (h : evaluateRational l u = 0) (hx₁ : u.1.num.natAbs ≤ b) (hx₂ : u.1.den ≤ b)
    (hy₁ : u.2.num.natAbs ≤ b) (hy₂ : u.2.den ≤ b) : u ∈ enumerate b l := by
  let k := Nat.pair (rawCode u.1) (rawCode u.2)
  have hk : k.unpair = (rawCode u.1,rawCode u.2) := Nat.unpair_pair ..
  have hp : point k = u := by simp [point,hk,outcome_raw]
  have hv (i : Fin 2) : valid (if i = 0 then k.unpair.1 else k.unpair.2) := by
    split <;> simp only [hk, rawCode_valid]
  have htest := (test_iff (by simpa using hv 0) (by simpa using hv 1) l).mpr (hp ▸ h)
  apply List.mem_map.mpr
  refine ⟨k,List.mem_filter.mpr ⟨List.mem_range.mpr ?_, decide_eq_true htest⟩,hp⟩
  have hx := code_le u.1 b hx₁ hx₂
  have hy := code_le u.2 b hy₁ hy₂
  have hm : k ≤ limit b - 1 := by
    simp only [limit, Nat.add_sub_cancel]
    exact ((show StrictMono (fun i => Nat.pair i (rawCode u.2)) from fun _ _ h =>
        Nat.pair_lt_pair_left _ h).monotone hx).trans
      ((show StrictMono (Nat.pair (Nat.pair (2*b+1) b)) from fun _ _ h =>
        Nat.pair_lt_pair_right _ h).monotone hy)
  have hlo : 0 < limit b := by simp [limit]
  omega

theorem root_of_mem {b : ℕ} {l : List Mono} {u : ℚ × ℚ} (h : u ∈ enumerate b l) :
    evaluateRational l u = 0 := by
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
  have ht : test k l := of_decide_eq_true (List.mem_filter.mp hk).2
  exact (test_iff ht.1 ht.2.1 l).mp ht

end HilbertEnumeration

namespace HilbertHeightBound

abbrev Term := ℤ × ℕ × ℕ
abbrev Input := List Term

open MvPolynomial

noncomputable def toPolynomial (l : Input) : MvPolynomial (Fin 2) ℤ :=
  (l.map fun t => C t.1 * X 0 ^ t.2.1 * X 1 ^ t.2.2).sum

def degrees (l : Input) : ℕ := (l.map fun t => t.2.1+t.2.2).sum
def coeffs (l : Input) : ℕ := (l.map fun t => t.1.natAbs).sum

def budget (l : Input) : ℕ :=
  (15*degrees l)^(2*10^9 : ℕ)*(1+(1+coeffs l)) + (15*degrees l)^(4*10^16 : ℕ)

def searchBound (l : Input) : ℕ := 2 ^ (2*budget l)

theorem degree_bound (l : Input) : (toPolynomial l).totalDegree ≤ degrees l := by
  induction l with
  | nil => simp [toPolynomial,degrees]
  | cons t l ih =>
    have ht : (C t.1 * X (0 : Fin 2)^t.2.1 * X 1^t.2.2).totalDegree ≤ t.2.1+t.2.2 :=
      (totalDegree_mul _ _).trans (Nat.add_le_add
        ((totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X_pow, zero_add]))
        (by simp [totalDegree_X_pow]))
    simp only [toPolynomial, degrees, List.map_cons, List.sum_cons] at *
    exact (totalDegree_add _ _).trans (max_le
      (ht.trans (Nat.le_add_right _ _)) (ih.trans (Nat.le_add_left _ _)))

theorem coefficient_bound (l : Input) (i : Fin 2 →₀ ℕ) :
    ((toPolynomial l).coeff i).natAbs ≤ coeffs l := by
  classical
  induction l with
  | nil => simp [toPolynomial,coeffs]
  | cons t l ih =>
    have ht : ((C t.1 * X (0 : Fin 2)^t.2.1 * X 1^t.2.2).coeff i).natAbs ≤ t.1.natAbs := by
      rw [C_mul_X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, mul_one, coeff_monomial]
      split <;> simp
    simp only [toPolynomial, coeffs, List.map_cons, List.sum_cons, AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at *
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add ht ih)

noncomputable def height (x : ℚ) : ℝ :=
  Real.log (max (x.num.natAbs : ℝ) (x.den : ℝ))

theorem bounds_of_height (l : Input) (x : ℚ) (hx : height x ≤ (budget l : ℝ)) :
    x.num.natAbs ≤ searchBound l ∧ x.den ≤ searchBound l := by
  let A := max (x.num.natAbs : ℝ) (x.den : ℝ)
  have hpos : 0 < A := lt_of_lt_of_le (by exact_mod_cast x.pos) (le_max_right _ _)
  have hlog2 : (1:ℝ)/2 ≤ Real.log 2 := by
    have he := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹)
    rw [Real.log_inv] at he
    linarith
  have hpow : (0:ℝ) < (2:ℝ)^(2*budget l) := by positivity
  have hA : A ≤ (2 : ℝ)^(2*budget l) := (Real.log_le_log_iff hpos hpow).mp <| calc
    Real.log A ≤ (budget l : ℝ) := hx
    _ = ((2*budget l : ℕ) : ℝ) * (1/2) := by push_cast; ring
    _ ≤ ((2*budget l : ℕ) : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left hlog2 (by positivity)
    _ = Real.log ((2:ℝ)^(2*budget l)) := (Real.log_pow ..).symm
  constructor
  · exact_mod_cast (le_max_left (x.num.natAbs : ℝ) (x.den : ℝ)).trans hA
  · exact_mod_cast (le_max_right (x.num.natAbs : ℝ) (x.den : ℝ)).trans hA

theorem budget_of_input (l : Input) :
    let D : ℝ := (toPolynomial l).totalDegree
    let C : ℝ := ↑(max 1 ((toPolynomial l).support.sup fun i => ((toPolynomial l).coeff i).natAbs))
    (15*D)^(2*10^9 : ℕ)*(1+Real.log C)+(15*D)^(4*10^16 : ℕ) ≤ (budget l : ℝ) := by
  dsimp only
  let C := max 1 ((toPolynomial l).support.sup fun i => ((toPolynomial l).coeff i).natAbs)
  have hC : C ≤ 1+coeffs l := max_le (by omega)
    ((Finset.sup_le fun i _ => coefficient_bound l i).trans (by omega))
  have hC0 : 0 < C := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hlog : Real.log (C : ℝ) ≤ ((1+coeffs l : ℕ) : ℝ) :=
    (Real.log_le_sub_one_of_pos (by exact_mod_cast hC0)).trans
      (sub_le_self _ (by norm_num) |>.trans (by exact_mod_cast hC))
  have hdeg : ((toPolynomial l).totalDegree : ℝ) ≤ (degrees l : ℝ) := by
    exact_mod_cast degree_bound l
  change (15 * ((toPolynomial l).totalDegree : ℝ))^(2*10^9 : ℕ) * (1+Real.log (C : ℝ)) +
    (15 * ((toPolynomial l).totalDegree : ℝ))^(4*10^16 : ℕ) ≤ (budget l : ℝ)
  unfold budget
  push_cast only [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hlog0 : 0 ≤ Real.log (C : ℝ) := Real.log_nonneg (by exact_mod_cast le_max_left 1 _)
  have hlog1 : 0 ≤ 1 + Real.log (C : ℝ) := by linarith
  gcongr
  simpa only [Nat.cast_add, Nat.cast_one] using hlog

end HilbertHeightBound

namespace HilbertHeightAssembly

open HilbertHeightBound

theorem prim_degrees : Primrec degrees := by
  unfold degrees
  have ht : Primrec (fun t : Term => t.2.1+t.2.2) :=
    Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  have hmap := Primrec.list_map (Primrec.id : Primrec (id : Input → Input))
    (ht.comp (Primrec.snd : Primrec (Prod.snd : Input × Term → Term))).to₂
  have hsum : Primrec (List.sum : List ℕ → ℕ) := by
    exact Primrec.list_foldr Primrec.id (Primrec.const 0)
      (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  exact hsum.comp hmap

theorem prim_coeffs : Primrec coeffs := by
  unfold coeffs
  have hi : Primrec (fun z : ℤ => z.natAbs) :=
    (HilbertRationalCodec.prim_unsigned.comp Primrec.encode).of_eq (by
      intro z
      exact HilbertRationalCodec.unsigned_int z)
  have hmap := Primrec.list_map (Primrec.id : Primrec (id : Input → Input))
    ((hi.comp (Primrec.fst.comp (Primrec.snd : Primrec (Prod.snd : Input × Term → Term)))).to₂)
  have hsum : Primrec (List.sum : List ℕ → ℕ) :=
    Primrec.list_foldr Primrec.id (Primrec.const 0) (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  exact hsum.comp hmap

theorem prim_searchBound : Primrec searchBound := by
  have hpow : Primrec₂ (fun a b : ℕ => a^b) := Primrec₂.unpaired'.mp Nat.Primrec.pow
  have hm := Primrec.nat_mul.comp (Primrec.const 15) prim_degrees
  have hK : Primrec budget :=
    Primrec.nat_add.comp
      (Primrec.nat_mul.comp (hpow.comp hm (Primrec.const (2*10^9)))
        (Primrec.nat_add.comp (Primrec.const 1)
          (Primrec.nat_add.comp (Primrec.const 1) prim_coeffs)))
      (hpow.comp hm (Primrec.const (4*10^16)))
  exact hpow.comp (Primrec.const 2) (Primrec.nat_mul.comp (Primrec.const 2) hK)

theorem eval_agree (l : Input) (u : ℚ × ℚ) :
    MvPolynomial.aeval ![u.1,u.2] (toPolynomial l) = HilbertEnumeration.evaluateRational l u := by
  induction l with
  | nil => simp [toPolynomial, HilbertEnumeration.evaluateRational]
  | cons t l ih =>
    simp only [toPolynomial, HilbertEnumeration.evaluateRational, List.map_cons,
      List.sum_cons, map_add, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one] at *
    exact congrArg (_ + ·) ih

theorem partrec_enumerator :
    Partrec (fun l : Input => Part.some (HilbertEnumeration.enumerate (searchBound l) l)) :=
  (HilbertEnumeration.prim_enumerate.comp prim_searchBound Primrec.id).to_comp.partrec

end HilbertHeightAssembly

namespace HilbertHeightAssembly

theorem bridge (P : HilbertHeightBound.Input → Prop)
    (h : ∀ l, P l → ∀ u : ℚ × ℚ,
      MvPolynomial.aeval ![u.1,u.2] (HilbertHeightBound.toPolynomial l) = 0 →
      max (HilbertHeightBound.height u.1) (HilbertHeightBound.height u.2) ≤
        (let p := HilbertHeightBound.toPolynomial l
         let D : ℝ := p.totalDegree
         let C : ℝ := ↑(max 1 (p.support.sup fun i => (p.coeff i).natAbs))
         (15*D)^(2*10^9 : ℕ)*(1+Real.log C)+(15*D)^(4*10^16 : ℕ))) :
    ∃ f : HilbertHeightBound.Input →. List (ℚ × ℚ), Partrec f ∧
      ∀ l, P l → ∃ v ∈ f l, v.Nodup ∧ ∀ u : ℚ × ℚ,
        u ∈ v ↔ MvPolynomial.aeval ![u.1,u.2] (HilbertHeightBound.toPolynomial l) = 0 := by
  refine ⟨fun l => Part.some (HilbertEnumeration.enumerate (HilbertHeightBound.searchBound l) l),
    partrec_enumerator, ?_⟩
  intro l hl
  refine ⟨HilbertEnumeration.enumerate (HilbertHeightBound.searchBound l) l, by simp, HilbertEnumeration.enumerate_nodup _ _, ?_⟩
  intro u
  rw [eval_agree]
  refine ⟨HilbertEnumeration.root_of_mem, ?_⟩
  intro hz
  have hm := h l hl u ((eval_agree l u).trans hz)
  have hb := hm.trans (HilbertHeightBound.budget_of_input l)
  have hx := HilbertHeightBound.bounds_of_height l u.1 ((le_max_left _ _).trans hb)
  have hy := HilbertHeightBound.bounds_of_height l u.2 ((le_max_right _ _).trans hb)
  exact HilbertEnumeration.mem_of_root_in_box hz hx.1 hx.2 hy.1 hy.2

end HilbertHeightAssembly

theorem Conjectures.CenterManuscripts.HilbertHeightEnumeration : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let high := fun l : List (ℤ × ℕ × ℕ) => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)) ∧ ∀ E : WeierstrassCurve (AlgebraicClosure ℚ), ∀ [h : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] (poly l) = 0 → IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y; let M := ∃ b : List (ℤ × ℕ × ℕ) →. List (ℚ × ℚ), Partrec b ∧ ∀ l, high l → ∃ v ∈ b l, v.Nodup ∧ (∀ u, u ∈ v ↔ u ∈ Z l); let ht := fun x : ℚ => Real.log (max (x.num.natAbs : ℝ) (x.den : ℝ)); let H := ∀ l, high l → ∀ u ∈ Z l, (let D : ℝ := (poly l).totalDegree; let C : ℝ := ↑(max 1 ((poly l).support.sup fun i => ((poly l).coeff i).natAbs)); max (ht u.1) (ht u.2) ≤ (15 * D)^(2 * 10^9 : ℕ) * (1 + Real.log C) + (15 * D)^(4 * 10^16 : ℕ)); H → M) := by
  dsimp only
  intro h
  exact HilbertHeightAssembly.bridge _ h
