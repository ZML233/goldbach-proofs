import Mathlib

import Conjectures.CenterManuscripts.HilbertSingularDecision.Part1

/- The search below certifies a rectangular cover of the finite zero set.
   Each missing-coordinate test is a single plane equation, so it can be
   passed directly to the given decision procedure. -/
namespace FieldRect
open Computable HilbertSingularDecisionAux
noncomputable section

variable {U V R : Type} [Primcodable U] [Primcodable V] [Primcodable R]

lemma search [Inhabited V] {test : U → V → Bool} (ht : Computable₂ test) :
    ∃ s : U →. V, Partrec s ∧ ∀ u, (∃ v, test u v) → ∃ v ∈ s u, test u v := by
  let d := fun n => (Encodable.decode (α := V) n).getD default
  have cd : Computable d := (Primrec.option_getD_default.comp Primrec.decode).to_comp
  have ct : Computable₂ (fun u n => test u (d n)) := (ht.comp fst (cd.comp snd)).to₂
  refine ⟨fun u => (Nat.rfind (fun n => test u (d n))).map d,
    (Partrec.rfind ct.partrec₂).map (cd.comp snd).to₂, ?_⟩
  rintro u ⟨v,hv⟩
  have h : test u (d (Encodable.encode v)) = true := by simp [d, hv]
  obtain ⟨n,hn,_⟩ := Nat.rfind_min' (p := fun n => test u (d n)) (m := Encodable.encode v) h
  exact ⟨d n, Part.mem_map d hn, (Part.mem_some_iff.mp (Nat.rfind_spec hn)).symm⟩

lemma foldC [Inhabited V] {l : U → List V} {z : U → R} {b : U → V × R → R}
    (cl : Computable l) (cz : Computable z) (cb : Computable₂ b) :
    Computable (fun u => (l u).foldr (fun v r => b u (v,r)) (z u)) := by
  let a := fun u => (l u).reverse
  have ca : Computable a := list_reverse.comp cl
  let step := fun u (t : ℕ × R) => b u ((a u).getD t.1 default,t.2)
  have cs : Computable₂ step := (cb.comp fst
    (((Primrec.list_getD default).to_comp.comp (ca.comp fst) (fst.comp snd)).pair
      (snd.comp snd))).to₂
  apply (Computable.nat_rec (list_length.comp ca) cz cs).of_eq
  intro u
  have aux (i : ℕ) (hi : i ≤ (a u).length) :
      Nat.rec (motive := fun _ => R) (z u) (fun n w => step u (n,w)) i =
      ((a u).take i).foldl (fun r v => b u (v,r)) (z u) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have lt : i < (a u).length := hi
      have hd : (a u).getD i default = (a u)[i] := by
        simp [List.getD_eq_getElem?_getD, lt]
      rw [List.take_succ_eq_append_getElem lt, List.foldl_append]
      simp only [List.foldl_cons,List.foldl_nil,ih (le_of_lt lt),step,hd]
  rw [aux _ le_rfl, List.take_length, List.foldr_eq_foldl_reverse]

lemma mapC [Inhabited V] {l : U → List V} {g : U → V → R}
    (cl : Computable l) (cg : Computable₂ g) : Computable (fun u => (l u).map (g u)) := by
  have c : Computable₂ (fun u (p : V × List R) => g u p.1 :: p.2) :=
    (list_cons.comp (cg.comp fst (fst.comp snd)) (snd.comp snd)).to₂
  apply (foldC cl (const []) c).of_eq
  intro u
  induction l u <;> simp [*]

lemma anyC [Inhabited V] {l : U → List V} {g : U → V → Bool}
    (cl : Computable l) (cg : Computable₂ g) : Computable (fun u => (l u).any (g u)) := by
  have c : Primrec (fun a : List Bool => a.any id) :=
    Primrec.list_any Primrec.id Primrec.snd.to₂
  apply (c.to_comp.comp (mapC cl cg)).of_eq
  intro u
  simp

abbrev Raw := ℤ × ℕ
def good (v : Raw) := 0 < v.2 ∧ v.1.natAbs.Coprime v.2
def mulOK (a b c : Raw) :=
  good a ∧ good b ∧ good c ∧
  a.1 * b.1 * (c.2 : ℤ) = c.1 * (a.2 : ℤ) * (b.2 : ℤ)

lemma mulOK_iff (a b c : Raw) (ha : good a) (hb : good b) (hc : good c) :
    mulOK a b c ↔ mkRatSafe a * mkRatSafe b = mkRatSafe c := by
  simp only [mulOK, ha, hb, hc, true_and, mkRatSafe_eq_div ha, mkRatSafe_eq_div hb,
    mkRatSafe_eq_div hc]
  have aa : (a.2 : ℚ) ≠ 0 := by exact_mod_cast ha.1.ne'
  have bb : (b.2 : ℚ) ≠ 0 := by exact_mod_cast hb.1.ne'
  have cc : (c.2 : ℚ) ≠ 0 := by exact_mod_cast hc.1.ne'
  rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero aa bb) cc, ← mul_assoc (c.1:ℚ)]
  norm_cast

abbrev Triple := Raw × Raw × Raw
def prodTest (x : ℚ × ℚ) (p : Triple) :=
  mkRatSafe p.1 = x.1 ∧ mkRatSafe p.2.1 = x.2 ∧ mulOK p.1 p.2.1 p.2.2
lemma prodP : PrimrecRel prodTest := by
  have cg : PrimrecPred good :=
    primrec_pos_coprime.comp (primrec_int_natAbs.comp .fst) .snd
  have fstP : Primrec (fun p : (ℚ × ℚ) × Triple => p.2.1) := Primrec.fst.comp .snd
  have midP : Primrec (fun p : (ℚ × ℚ) × Triple => p.2.2.1) := Primrec.fst.comp (Primrec.snd.comp .snd)
  have lstP : Primrec (fun p : (ℚ × ℚ) × Triple => p.2.2.2) := Primrec.snd.comp (Primrec.snd.comp .snd)
  have num : Primrec (fun p : Raw => p.1) := .fst
  have den : Primrec (fun p : Raw => (p.2 : ℤ)) := primrec_int_ofNat.comp .snd
  exact (Primrec.eq.comp (primrec_mkRatSafe.comp fstP) (Primrec.fst.comp .fst)).and
    ((Primrec.eq.comp (primrec_mkRatSafe.comp midP) (Primrec.snd.comp .fst)).and
    ((cg.comp fstP).and ((cg.comp midP).and ((cg.comp lstP).and
    (Primrec.eq.comp
      (primrec_int_mul.comp (primrec_int_mul.comp (num.comp fstP) (num.comp midP)) (den.comp lstP))
      (primrec_int_mul.comp (primrec_int_mul.comp (num.comp lstP) (den.comp fstP)) (den.comp midP)))))))

lemma qmul : Computable₂ ((· * ·) : ℚ → ℚ → ℚ) := by
  classical
  obtain ⟨s,cs,hs⟩ := search prodP.decide.to_comp
  have c : Computable (fun p : Triple => mkRatSafe p.2.2) :=
    (primrec_mkRatSafe.comp (Primrec.snd.comp Primrec.snd)).to_comp
  refine (cs.map (c.comp snd).to₂).of_eq_tot ?_
  rintro ⟨x,y⟩
  let r := fun q : ℚ => (q.num,q.den)
  have gr (q : ℚ) : good (r q) := ⟨q.pos,q.reduced⟩
  have h : prodTest (x,y) (r x,r y,r (x*y)) :=
    ⟨mkRatSafe_rat x,mkRatSafe_rat y,
      (mulOK_iff _ _ _ (gr x) (gr y) (gr (x*y))).mpr (by simp [r,mkRatSafe_rat])⟩
  obtain ⟨⟨a,b,d⟩,hm,hp⟩ := hs (x,y) ⟨_, decide_eq_true h⟩
  obtain ⟨e,f,hg⟩ := of_decide_eq_true hp
  have he := (mulOK_iff a b d hg.1 hg.2.1 hg.2.2.1).mp hg
  rw [e, f] at he
  change x*y ∈ (s (x,y)).map (fun t => mkRatSafe t.2.2)
  rw [he]
  exact Part.mem_map _ hm

end
end FieldRect
namespace FieldRect
open Computable Polynomial
noncomputable section
abbrev A := List ℚ
abbrev T := A × ℕ × ℕ
abbrev P := List T

def pol (v : A) : Polynomial ℚ :=
  (v.zipIdx.map (fun t => C t.1 * X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum

lemma pol_cons (q : ℚ) (v : A) : pol (q :: v) = C q + pol v * X := by
  unfold pol
  rw [List.zipIdx_cons', List.map_cons, List.sum_cons, List.map_map, ← List.sum_map_mul_right]
  simp [Function.comp_def, pow_succ, mul_assoc]

lemma pol_onto (p : Polynomial ℚ) : ∃ v, pol v = p := by
  by_cases h : p = 0
  · exact ⟨[], by simp [pol,h]⟩
  obtain ⟨v,hv⟩ := pol_onto p.divX
  exact ⟨p.coeff 0 :: v, by rw [pol_cons, hv, add_comm, divX_mul_X_add]⟩
termination_by p.degree
decreasing_by exact degree_divX_lt h

variable {K : Type} [Field K] [NumberField K] (a : K)

def val (v : A) : K := aeval a (pol v)
def evalP (p : P) (x y : K) : K :=
  (p.map (fun t => val a t.1 * x^t.2.1 * y^t.2.2)).sum

lemma val_onto (ha : Algebra.adjoin ℚ ({a} : Set K) = ⊤) : Function.Surjective (val a) := by
  rw [Algebra.adjoin_singleton_eq_range_aeval, AlgHom.range_eq_top] at ha
  intro x
  obtain ⟨p,rfl⟩ := ha x
  obtain ⟨v,rfl⟩ := pol_onto p
  exact ⟨v,rfl⟩

@[simp] lemma val_nil : val a [] = 0 := by simp [val, pol]
lemma val_cons (q : ℚ) (v : A) :
    val a (q :: v) = algebraMap ℚ K q + val a v * a := by
  simp [val, pol_cons]
lemma val_scale (q : ℚ) (v : A) :
    val a (v.map (q * ·)) = algebraMap ℚ K q * val a v := by
  induction v with
  | nil => simp
  | cons t v ih =>
    rw [List.map_cons,val_cons,val_cons,ih,map_mul]; ring
@[simp] lemma eval_nil (x y : K) : evalP a [] x y = 0 := by simp [evalP]
@[simp] lemma eval_cons (t : T) (p : P) (x y : K) :
    evalP a (t :: p) x y =
    val a t.1 * x^t.2.1 * y^t.2.2 + evalP a p x y := by simp [evalP]
@[simp] lemma eval_add (p q : P) (x y : K) :
    evalP a (p ++ q) x y = evalP a p x y + evalP a q x y := by simp [evalP]

def atom (v : A) : P := [(v,0,0)]
def oneP := atom [1]
def xp : P := [([1],1,0)]
def yp : P := [([1],0,1)]
def shift (p : P) : P := p.map (fun t => (0 :: t.1,t.2))
def scale (c : ℚ) (p : P) : P := p.map (fun t => (t.1.map (c * ·), t.2))
def scaleA (v : A) (p : P) : P := v.foldr (fun c r => scale c p ++ shift r) []
def bump (i : ℕ × ℕ) (p : P) : P :=
  p.map (fun t => (t.1, i.1+t.2.1, i.2+t.2.2))
def times (p q : P) : P :=
  p.foldr (fun t r => bump t.2 (scaleA t.1 q) ++ r) []
def power (p : P) (n : ℕ) : P :=
  Nat.rec (motive := fun _ => P) oneP (fun _ r => times r p) n

@[simp] lemma eval_atom (v : A) (x y : K) : evalP a (atom v) x y = val a v := by
  simp [atom]
@[simp] lemma eval_one (x y : K) : evalP a oneP x y = 1 := by
  simp [oneP, val_cons]
@[simp] lemma eval_x (x y : K) : evalP a xp x y = x := by simp [xp,val_cons]
@[simp] lemma eval_y (x y : K) : evalP a yp x y = y := by simp [yp,val_cons]

lemma eval_shift (p : P) (x y : K) : evalP a (shift p) x y = evalP a p x y * a := by
  unfold shift
  induction p with
  | nil => simp
  | cons t p ih => simp [val_cons,ih]; ring

lemma eval_scale (c : ℚ) (p : P) (x y : K) :
    evalP a (scale c p) x y = algebraMap ℚ K c * evalP a p x y := by
  unfold scale
  induction p with
  | nil => simp
  | cons t p ih => simp only [List.map_cons,eval_cons,val_scale,ih]; ring

lemma eval_scaleA (v : A) (p : P) (x y : K) :
    evalP a (scaleA v p) x y = val a v * evalP a p x y := by
  unfold scaleA
  induction v with
  | nil => simp
  | cons c v ih => rw [List.foldr_cons,eval_add,eval_scale,eval_shift,ih,val_cons]; ring

lemma eval_bump (i : ℕ × ℕ) (p : P) (x y : K) :
    evalP a (bump i p) x y = x^i.1 * y^i.2 * evalP a p x y := by
  unfold bump
  induction p with
  | nil => simp
  | cons t p ih => simp only [List.map_cons, eval_cons, ih, pow_add]; ring

@[simp] lemma eval_times (p q : P) (x y : K) :
    evalP a (times p q) x y = evalP a p x y * evalP a q x y := by
  unfold times
  induction p with
  | nil => simp
  | cons t p ih =>
    rw [List.foldr_cons,eval_add,eval_bump,eval_scaleA,ih,eval_cons]; ring

@[simp] lemma eval_power (p : P) (n : ℕ) (x y : K) :
    evalP a (power p n) x y = (evalP a p x y)^n := by
  induction n with
  | zero => exact (eval_one a x y).trans (pow_zero _).symm
  | succ n ih =>
    change evalP a (times (power p n) p) x y = _
    rw [eval_times,ih,pow_succ]

def mon (f g : P) (t : T) :=
  times (times (atom t.1) (power f t.2.1)) (power g t.2.2)
def substP (p : P) (fg : P × P) : P :=
  p.foldr (fun t r => mon fg.1 fg.2 t ++ r) []

@[simp] lemma eval_subst (p : P) (fg : P × P) (x y : K) :
    evalP a (substP p fg) x y = evalP a p (evalP a fg.1 x y) (evalP a fg.2 x y) := by
  unfold substP
  induction p with
  | nil => simp
  | cons t p ih => rw [List.foldr_cons,eval_add,ih,eval_cons]; simp [mon]

end
end FieldRect
namespace FieldRect
open Computable
noncomputable section
lemma atomC : Computable atom :=
  list_cons.comp (Computable.id.pair (const (0,0))) (const [])
lemma shiftC : Computable shift :=
  mapC .id (((list_cons.comp (const 0) (fst.comp snd)).pair (snd.comp snd))).to₂
lemma scaleC : Computable₂ scale := by
  have q : Computable₂ (fun c (v : A) => v.map (c * ·)) :=
    (mapC snd (qmul.comp (fst.comp fst) snd).to₂).to₂
  exact (mapC snd ((q.comp (fst.comp fst) (fst.comp snd)).pair (snd.comp snd)).to₂).to₂
lemma scaleAC : Computable₂ scaleA := by
  have ch : Computable₂ (fun x : A × P => fun y : ℚ × P => scale y.1 x.2 ++ shift y.2) :=
    (list_append.comp (scaleC.comp (fst.comp snd) (snd.comp fst)) (shiftC.comp (snd.comp snd))).to₂
  exact (foldC fst (const []) ch).to₂
lemma bumpC : Computable₂ bump := by
  have add := Primrec.nat_add.to_comp
  exact (mapC snd ((fst.comp snd).pair
    ((add.comp (fst.comp (fst.comp fst)) (fst.comp (snd.comp snd))).pair
     (add.comp (snd.comp (fst.comp fst)) (snd.comp (snd.comp snd))))).to₂).to₂
lemma timesC : Computable₂ times := by
  have ch : Computable₂ (fun x : P × P => fun y : T × P =>
      bump y.1.2 (scaleA y.1.1 x.2) ++ y.2) :=
    (list_append.comp (bumpC.comp (snd.comp (fst.comp snd))
      (scaleAC.comp (fst.comp (fst.comp snd)) (snd.comp fst))) (snd.comp snd)).to₂
  exact (foldC fst (const []) ch).to₂
lemma powerC : Computable₂ power := by
  have ch : Computable₂ (fun x : P × ℕ => fun y : ℕ × P => times y.2 x.1) :=
    (timesC.comp (snd.comp snd) (fst.comp fst)).to₂
  exact (Computable.nat_rec snd (const oneP) ch).to₂
lemma monC : Computable₂ (fun fg : P × P => mon fg.1 fg.2) :=
  (timesC.comp (timesC.comp (atomC.comp (fst.comp snd))
    (powerC.comp (fst.comp fst) (fst.comp (snd.comp snd))))
    (powerC.comp (snd.comp fst) (snd.comp (snd.comp snd)))).to₂
lemma substC : Computable₂ substP := by
  have ch : Computable₂ (fun x : P × P × P => fun y : T × P =>
      mon x.2.1 x.2.2 y.1 ++ y.2) :=
    (list_append.comp (monC.comp (snd.comp fst) (fst.comp snd)) (snd.comp snd)).to₂
  exact (foldC fst (const []) ch).to₂

def linear (f : P) (v : A) : P := f ++ scale (-1) (atom v)
def vanish (f : P) (vs : List A) : P := vs.foldr (fun v r => times (linear f v) r) oneP
def avoid (f g : P) (vs : List A) (d : A) : P := atom d ++ times (vanish f vs) g

lemma linearC : Computable₂ linear :=
  (list_append.comp fst (scaleC.comp (const (-1)) (atomC.comp snd))).to₂
lemma vanishC : Computable₂ vanish := by
  have ch : Computable₂ (fun x : P × List A => fun y : A × P => times (linear x.1 y.1) y.2) :=
    (timesC.comp (linearC.comp (fst.comp fst) (fst.comp snd)) (snd.comp snd)).to₂
  exact (foldC snd (const oneP) ch).to₂
lemma avoidC (f g : P) : Computable₂ (avoid f g) :=
  (list_append.comp (atomC.comp snd)
    (timesC.comp (vanishC.comp (const f) fst) (const g))).to₂

variable {K : Type} [Field K] [NumberField K] (a : K)
@[simp] lemma eval_linear (f : P) (v : A) (x y : K) :
    evalP a (linear f v) x y = evalP a f x y - val a v := by
  simp [linear,eval_scale,sub_eq_add_neg]

lemma eval_vanish (f : P) (vs : List A) (x y : K) :
    evalP a (vanish f vs) x y =
    (vs.map (fun v => evalP a f x y - val a v)).prod := by
  unfold vanish
  induction vs <;> simp [*]

def factor (vs : List A) (x : K) := (vs.map (fun v => x - val a v)).prod

lemma factor_zero (vs : List A) (x : K) :
    factor a vs x = 0 ↔ x ∈ vs.map (val a) := by
  unfold factor
  induction vs with
  | nil => simp
  | cons v vs ih => simp only [List.map_cons, List.prod_cons, mul_eq_zero, sub_eq_zero,
      List.mem_cons, ih]

@[simp] lemma eval_avoid (f g : P) (vs : List A) (d : A) (x y : K) :
    evalP a (avoid f g vs d) x y =
      val a d + factor a vs (evalP a f x y) * evalP a g x y := by
  simp [avoid, eval_vanish, factor]
end
end FieldRect
namespace FieldRect
open Computable
noncomputable section
abbrev Input := A × P
abbrev Cert := List A × A
abbrev Point := A × A
variable (g : A × P → Bool)

def test (i : Input) (w : Cert) : Bool :=
  !(g (i.1, substP i.2 (xp, avoid xp yp w.1 w.2))) &&
  !(g (i.1, substP i.2 (avoid yp xp w.1 w.2, yp)))

def grid (vs : List A) : List Point := vs.flatMap (fun u => vs.map (fun v => (u,v)))
def eqA (l : A) (v : Point) : Bool := g (l, linear (atom v.1) v.2)
def same (l : A) (u v : Point) : Bool := eqA g l (u.1,v.1) && eqA g l (u.2,v.2)
def isRoot (i : Input) (v : Point) : Bool := g (i.1, substP i.2 (atom v.1, atom v.2))
def insertIf (i : Input) (v : Point) (r : List Point) : List Point :=
  cond (isRoot g i v && !(r.any (same g i.1 v))) (v :: r) r
def clean (i : Input) (s : List Point) := s.foldr (insertIf g i) []

variable {g} (cg : Computable g)
include cg

lemma testC : Computable₂ (test g) := by
  have t (f h : P) : Computable (fun x : Input × Cert => avoid f h x.2.1 x.2.2) :=
    (avoidC f h).comp (fst.comp snd) (snd.comp snd)
  have u : Computable (fun x : Input × Cert =>
      g (x.1.1,substP x.1.2 (xp,avoid xp yp x.2.1 x.2.2))) :=
    cg.comp ((fst.comp fst).pair (substC.comp (snd.comp fst) ((const xp).pair (t xp yp))))
  have v : Computable (fun x : Input × Cert =>
      g (x.1.1,substP x.1.2 (avoid yp xp x.2.1 x.2.2, yp))) :=
    cg.comp ((fst.comp fst).pair (substC.comp (snd.comp fst) ((t yp xp).pair (const yp))))
  exact (Primrec.and.to_comp.comp (Primrec.not.to_comp.comp u) (Primrec.not.to_comp.comp v)).to₂

lemma eqC : Computable₂ (eqA g) :=
  (cg.comp (fst.pair (linearC.comp (atomC.comp (fst.comp snd)) (snd.comp snd)))).to₂

lemma sameC : Computable₂ (fun t : A × Point => same g t.1 t.2) := by
  have c := eqC cg
  exact (Primrec.and.to_comp.comp
    (c.comp (fst.comp fst) ((fst.comp (snd.comp fst)).pair (fst.comp snd)))
    (c.comp (fst.comp fst) ((snd.comp (snd.comp fst)).pair (snd.comp snd)))).to₂

lemma rootC : Computable₂ (isRoot g) :=
  (cg.comp ((fst.comp fst).pair (substC.comp (snd.comp fst)
    ((atomC.comp (fst.comp snd)).pair (atomC.comp (snd.comp snd)))))).to₂

lemma cleanC : Computable₂ (clean g) := by
  let S := (Input × List Point) × Point × List Point
  have seen : Computable (fun z : S => z.2.2.any (same g z.1.1.1 z.2.1)) :=
    anyC (snd.comp snd) ((sameC cg).comp
      ((fst.comp (fst.comp (fst.comp fst))).pair (fst.comp (snd.comp fst))) snd).to₂
  have h : Computable₂ (fun z : Input × List Point => fun t : Point × List Point =>
      insertIf g z.1 t.1 t.2) :=
    (Computable.cond
      (Primrec.and.to_comp.comp ((rootC cg).comp (fst.comp fst) (fst.comp snd))
        (Primrec.not.to_comp.comp seen))
      (list_cons.comp (fst.comp snd) (snd.comp snd)) (snd.comp snd)).to₂
  exact (foldC snd (const []) h).to₂

omit cg in
lemma gridC : Computable grid :=
  (Primrec.list_flatMap Primrec.id (Primrec.list_map Primrec.fst
    ((Primrec.snd.comp Primrec.fst).pair Primrec.snd).to₂).to₂).to_comp

omit cg
variable {K : Type} [Field K] [NumberField K] (a : K)
def pt (v : Point) : K × K := (val a v.1, val a v.2)
def roots (p : P) : Set (K × K) := {u | evalP a p u.1 u.2 = 0}
def correct (g : Input → Bool) (l : A) := ∀ p, g (l,p) = true ↔ (roots a p).Nonempty
variable {a} {l : A} (hg : correct a g l)
include hg

lemma eq_spec (v : Point) : eqA g l v = true ↔ val a v.1 = val a v.2 := by
  rw [eqA, hg]
  constructor
  · rintro ⟨⟨x,y⟩,h⟩
    simpa [roots, sub_eq_zero] using h
  · intro e
    exact ⟨(0,0), by simp [roots,e]⟩

lemma same_spec (u v : Point) : same g l u v = true ↔ pt a u = pt a v := by
  simp only [same,Bool.and_eq_true,eq_spec hg,pt,Prod.mk.injEq]

lemma root_spec (p : P) (v : Point) : isRoot g (l,p) v = true ↔ pt a v ∈ roots a p := by
  rw [isRoot, hg]
  constructor
  · rintro ⟨⟨x,y⟩,h⟩
    simpa [roots,pt] using h
  · intro h
    exact ⟨(0,0), by simpa [roots,pt] using h⟩

lemma clean_spec (p : P) (s : List Point) :
    let r := (clean g (l,p) s).map (pt a)
    r.Nodup ∧ ∀ t, t ∈ r ↔ t ∈ s.map (pt a) ∧ t ∈ roots a p := by
  induction s with
  | nil => simp [clean]
  | cons v s ih =>
    let r := clean g (l,p) s
    have guard : (isRoot g (l,p) v && !(r.any (same g l v))) = true ↔
        pt a v ∈ roots a p ∧ pt a v ∉ r.map (pt a) := by
      have seen : r.any (same g l v) = true ↔ pt a v ∈ r.map (pt a) := by
        simp only [List.any_eq_true, same_spec hg, List.mem_map]
        exact exists_congr fun u => and_congr_right fun _ => eq_comm
      rw [Bool.and_eq_true,root_spec hg,Bool.not_eq_true', ← Bool.not_eq_true, seen]
    change (r.map (pt a)).Nodup ∧ ∀ t,
      t ∈ r.map (pt a) ↔ t ∈ s.map (pt a) ∧ t ∈ roots a p at ih
    have ce : clean g (l,p) (v::s) = insertIf g (l,p) v r := rfl
    rw [ce,insertIf]
    by_cases h : pt a v ∈ roots a p ∧ pt a v ∉ r.map (pt a)
    · rw [guard.mpr h]
      refine ⟨List.nodup_cons.mpr ⟨h.2,ih.1⟩, ?_⟩
      intro t
      change t ∈ (v::r).map (pt a) ↔ _
      rw [List.map_cons,List.map_cons,List.mem_cons,List.mem_cons,ih.2]
      have := h.1
      grind
    · have hf := Bool.eq_false_iff.mpr (mt guard.mp h)
      rw [hf]
      refine ⟨ih.1, ?_⟩
      intro t
      change t ∈ r.map (pt a) ↔ _
      rw [List.map_cons,List.mem_cons]
      have ht := ih.2 t
      grind
end
end FieldRect
namespace FieldRect
open Computable
noncomputable section

variable {K : Type} [Field K] [NumberField K] {a : K} {l : A} {g : Input → Bool}
  (hg : correct a g l)
include hg

lemma test_spec (p : P) (vs : List A) (d : A) :
    test g (l,p) (vs,d) = true ↔
    (∀ x y, (x, val a d + factor a vs x * y) ∉ roots a p) ∧
    (∀ x y, (val a d + factor a vs y * x, y) ∉ roots a p) := by
  unfold correct at hg
  simp only [test,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true, hg]
  unfold Set.Nonempty
  simp only [not_exists, Prod.forall,roots,Set.mem_ofPred_eq,eval_subst,
    eval_x,eval_y,eval_avoid]

lemma find_cover (ha : Algebra.adjoin ℚ ({a} : Set K) = ⊤)
    (p : P) (hp : (roots a p).Finite) : ∃ w, test g (l,p) w = true := by
  classical
  let S := (Prod.fst '' roots a p) ∪ (Prod.snd '' roots a p)
  have hf : S.Finite := (hp.image _).union (hp.image _)
  obtain ⟨c,hc⟩ := hf.exists_notMem
  obtain ⟨d,hd⟩ := val_onto a ha c
  choose code hcde using val_onto a ha
  let vs := hf.toFinset.toList.map code
  have hz {x} (h : x ∈ S) : factor a vs x = 0 := by
    rw [factor_zero]
    exact List.mem_map.mpr ⟨code x, List.mem_map.mpr ⟨x,by simpa using h,rfl⟩,hcde x⟩
  refine ⟨(vs,d),(test_spec hg p vs d).mpr ⟨?_,?_⟩⟩
  · intro x y h
    have e := hz (x := x) (Or.inl ⟨_,h,rfl⟩)
    rw [e,zero_mul,add_zero,hd] at h
    exact hc (Or.inr ⟨_,h,rfl⟩)
  · intro x y h
    have e := hz (x := y) (Or.inr ⟨_,h,rfl⟩)
    rw [e,zero_mul,add_zero,hd] at h
    exact hc (Or.inl ⟨_,h,rfl⟩)

lemma covers (p : P) (vs : List A) (d : A) (h : test g (l,p) (vs,d) = true) :
    ∀ t ∈ roots a p, t ∈ (grid vs).map (pt a) := by
  obtain ⟨hx,hy⟩ := (test_spec hg p vs d).mp h
  rintro ⟨x,y⟩ hu
  have mx : x ∈ vs.map (val a) := by
    by_contra hnx
    have hn := mt (factor_zero a vs x).mp hnx
    have hn' := hx x ((y-val a d)/factor a vs x)
    rw [mul_div_cancel₀ _ hn, add_sub_cancel] at hn'
    exact hn' hu
  have my : y ∈ vs.map (val a) := by
    by_contra hny
    have hn := mt (factor_zero a vs y).mp hny
    have hn' := hy ((x-val a d)/factor a vs y) y
    rw [mul_div_cancel₀ _ hn, add_sub_cancel] at hn'
    exact hn' hu
  obtain ⟨u,hu,eu⟩ := List.mem_map.mp mx
  obtain ⟨v,hv,ev⟩ := List.mem_map.mp my
  exact List.mem_map.mpr ⟨(u,v),List.mem_flatMap.mpr ⟨u,hu,List.mem_map.mpr ⟨v,hv,rfl⟩⟩,
    Prod.ext eu ev⟩

omit hg

set_option maxHeartbeats 1500000 in
lemma algorithm (cg : Computable g) :
    ∃ f : Input →. List Point, Partrec f ∧ ∀ i, (∃ w, test g i w) →
      ∃ w, clean g i (grid w.1) ∈ f i ∧ test g i w := by
  obtain ⟨s,cs,hs⟩ := search (testC cg)
  have c : Computable₂ (fun i (w : Cert) => clean g i (grid w.1)) :=
    ((cleanC cg).comp fst (gridC.comp (fst.comp snd))).to₂
  refine ⟨fun i => (s i).map (fun w => clean g i (grid w.1)), cs.map c, ?_⟩
  intro i hi
  obtain ⟨w,hw,hw'⟩ := hs i hi
  exact ⟨w,Part.mem_map (fun w : Cert => clean g i (grid w.1)) hw, hw'⟩

set_option maxHeartbeats 1500000 in
lemma enumerate (cg : Computable g) :
    ∃ f : Input →. List Point, Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K]
      (a : K) (l : A), Algebra.adjoin ℚ ({a} : Set K) = ⊤ → correct a g l →
      ∀ p : P, (roots a p).Finite → ∃ v ∈ f (l,p),
        (v.map (pt a)).Nodup ∧ ∀ u, u ∈ v.map (pt a) ↔ u ∈ roots a p := by
  obtain ⟨f,cf,hf⟩ := algorithm cg
  refine ⟨f,cf,?_⟩
  intro K _ _ a l ha hg p hp
  obtain ⟨⟨vs,d⟩,hw,ht⟩ := hf (l,p) (find_cover hg ha p hp)
  obtain ⟨nd,h⟩ := clean_spec hg p (grid vs)
  refine ⟨clean g (l,p) (grid vs), hw,nd,?_⟩
  intro t
  exact (h t).trans ⟨And.right, fun hr => ⟨covers hg p vs d ht t hr,hr⟩⟩

end
end FieldRect

theorem Conjectures.CenterManuscripts.FieldFiniteEnumeration : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let D := ∃ g : A × P → Bool, Computable g ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ p : P, (g (l,p) = true ↔ (Z a p).Nonempty); D → ∃ f : A × P →. List (A × A), Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ p : P, (Z a p).Finite → ∃ v ∈ f (l,p), let w := v.map (fun u => (val a u.1,val a u.2)); w.Nodup ∧ ∀ u, (u ∈ w ↔ u ∈ Z a p)) := by
  intro A P pol valid val Z D h
  obtain ⟨g,cg,hg⟩ := h
  obtain ⟨f,cf,hf⟩ := FieldRect.enumerate cg
  refine ⟨f,cf,?_⟩
  intro K _ _ a l hvalid p hp
  exact hf K a l hvalid.2 (hg K a l hvalid) p hp
