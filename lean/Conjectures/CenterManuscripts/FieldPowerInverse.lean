import Mathlib

import Conjectures.CenterManuscripts.FiniteFibreEnumeration

namespace DensePower
open Primrec Polynomial SystemOps
noncomputable section

abbrev Raw := List ℕ
abbrev Vec := List ℚ
def decodeVec (r : Raw) : Vec := r.map FiniteFibres.rat
lemma decP : Primrec decodeVec := list_map Primrec.id (FiniteFibres.ratP.comp snd).to₂
lemma onto (v : Vec) : ∃ r, decodeVec r = v := by
  refine ⟨v.map HilbertRationalCodec.rawCode, ?_⟩
  simp [decodeVec,List.map_map,Function.comp_def,FiniteFibres.rat_raw]

def pol (v : Vec) := (v.zipIdx.map (fun t => C t.1 * X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum

lemma pol_cons (q : ℚ) (v : Vec) : pol (q :: v) = C q + pol v * X := by
  unfold pol
  rw [List.zipIdx_cons',List.map_cons,List.sum_cons,List.map_map]
  simp only [pow_zero,mul_one]
  congr 1
  induction v.zipIdx with
  | nil => simp
  | cons t l ih =>
    simp only [List.map_cons,List.sum_cons,Function.comp_apply,Prod.map,id_eq,
      pow_succ, add_mul, mul_assoc] at ih ⊢
    rw [ih]

lemma pol_range (p : Polynomial ℚ) (n : ℕ) :
    pol ((List.range n).map p.coeff) = ∑ i ∈ Finset.range n, C (p.coeff i) * X ^ i := by
  induction n with
  | zero => simp [pol]
  | succ n ih =>
    rw [List.range_succ,List.map_append,Finset.sum_range_succ,← ih]
    simp [pol,List.zipIdx_append]

lemma represent (p : Polynomial ℚ) (n : ℕ) (h : p.natDegree < n) :
    ∃ r, pol (decodeVec r) = p ∧ r.length = n := by
  obtain ⟨r,hr⟩ := onto ((List.range n).map p.coeff)
  refine ⟨r,by rw [hr,pol_range,← p.as_sum_range_C_mul_X_pow' h],?_⟩
  simpa [decodeVec] using congrArg List.length hr

def xx : L := [((1,0),[0])]
lemma ux : U xx = X := by
  rw [U,xx,SystemOps.split,show P [((1,0),[])] = 1 from oneP,map_mul,map_one,mul_one]
  exact MvPolynomial.aeval_X _ _

def push (k : ℕ) (r : L × ℕ) : L × ℕ := by
  classical
  exact ([(FiniteFibres.frac k, [])] ++ SystemOps.mul r.1 xx, if U r.1 = 0 then 0 else r.2+1)
lemma unil : U [] = 0 := by simp [U,SystemOps.nil]
lemma uapp (s t : L) : U (s ++ t) = U s + U t := by simp [U,app]
lemma uconst (k : ℕ) : U [(FiniteFibres.frac k, [])] = C (FiniteFibres.rat k) := by
  rw [U,constP,FiniteFibres.frac_eq,φ,MvPolynomial.aeval_C]
  rfl

lemma pushP : Primrec₂ push := by
  classical
  have h : PrimrecPred (fun t : ℕ × L × ℕ => U t.2.1 = 0) := by
    apply (sameU.comp (fst.comp snd) (const [])).of_eq
    intro t
    rw [unil]
  exact ((list_append.comp (list_cons.comp
    ((FiniteFibres.fracP.comp fst).pair (const [])) (const []))
    (mulP.comp (fst.comp snd) (const xx))).pair
      (Primrec.ite h (const 0) (succ.comp (snd.comp snd)))).to₂

def pack (r : Raw) := r.foldr push ([],0)
lemma packP : Primrec pack :=
  list_foldr (h := fun _ t => push t.1 t.2) Primrec.id (const ([],0))
    (pushP.comp (fst.comp snd) (snd.comp snd)).to₂
lemma pack_ok (r : Raw) : U (pack r).1 = pol (decodeVec r) ∧
    (pack r).2 = (pol (decodeVec r)).natDegree := by
  induction r with
  | nil => exact ⟨unil, (natDegree_zero (R := ℚ)).symm⟩
  | cons k r ih =>
    change U (push k (pack r)).1 = pol (FiniteFibres.rat k :: decodeVec r) ∧
      (push k (pack r)).2 = (pol (FiniteFibres.rat k :: decodeVec r)).natDegree
    simp only [pol_cons,push,uapp,umul,ux,uconst,ih.1,ih.2,natDegree_C_add]
    split
    · simp_all
    · exact ⟨trivial,(natDegree_mul_X (by assumption)).symm⟩

end
end DensePower


namespace DensePower
open Primrec Polynomial SystemOps
noncomputable section

lemma search {A B : Type} [Primcodable A] [Primcodable B] [Inhabited B]
    (R : A → B → Prop) (p : PrimrecRel R) (e : ∀ a, ∃ b, R a b) :
    ∃ f, Computable f ∧ ∀ a, R a (f a) := by
  classical
  let get := fun n => (Encodable.decode (α := B) n).getD default
  have cp : Primrec get := option_getD_default.comp Primrec.decode
  let test := fun l n => decide (R l (get n))
  have c : Primrec₂ test := (p.comp₂ .left (cp.comp₂ .right)).decide
  let s := fun l => (Nat.rfind (test l)).map get
  have cs : Partrec s := (Partrec.rfind c.to_comp.partrec₂).map (cp.comp₂ .right).to_comp
  have h (l : A) : ∃ r ∈ s l, R l r := by
    obtain ⟨v,hv⟩ := e l
    have ht : test l (Encodable.encode v) = true := by
      apply decide_eq_true
      unfold get
      rw [Encodable.encodek]
      exact hv
    obtain ⟨n,hn,_⟩ := Nat.rfind_min' ht
    exact ⟨_,Part.mem_map get hn,of_decide_eq_true (Part.mem_some_iff.mp (Nat.rfind_spec hn)).symm⟩
  choose f hf hgood using h
  exact ⟨f,cs.of_eq_tot hf,hgood⟩

lemma encodeVec : ∃ f : Vec → Raw, Computable f ∧ ∀ v, decodeVec (f v) = v := by
  apply search (fun v r => decodeVec r = v) _ onto
  exact (Primrec.eq.comp (decP.comp snd) fst)

abbrev Input := Raw × Raw
abbrev W := Raw × L × L × L

def check (x : Input) (w : W) :=
  let p := (pack x.1).1
  let q := (pack x.2).1
  let d := (pack x.1).2
  d = 0 ∨
  (0 < (U w.2.2.1).natDegree ∧ U (SystemOps.mul w.2.2.1 w.2.1) = U p ∧
    U (SystemOps.mul w.2.2.1 w.2.2.2) = U q) ∨
  (w.1.length ≤ d ∧ U (SystemOps.mul q (pack w.1).1 ++ SystemOps.mul p w.2.1) = U one)

lemma checkP : PrimrecRel check := by
  have pl : Primrec fun z : Input × W => (pack z.1.1).1 :=
    fst.comp (packP.comp (fst.comp fst))
  have ql : Primrec fun z : Input × W => (pack z.1.2).1 :=
    fst.comp (packP.comp (snd.comp fst))
  have dg : Primrec fun z : Input × W => (pack z.1.1).2 :=
    snd.comp (packP.comp (fst.comp fst))
  have a : Primrec fun z : Input × W => z.2.1 := fst.comp snd
  have b : Primrec fun z : Input × W => z.2.2.1 := fst.comp (snd.comp snd)
  have c : Primrec fun z : Input × W => z.2.2.2.1 := fst.comp (snd.comp (snd.comp snd))
  have d : Primrec fun z : Input × W => z.2.2.2.2 := snd.comp (snd.comp (snd.comp snd))
  exact ((Primrec.eq.comp dg (const 0)).or (((positiveP.comp c).and
    ((sameU.comp (mulP.comp c b) pl).and (sameU.comp (mulP.comp c d) ql))).or
      ((nat_le.comp (list_length.comp a) dg).and (sameU.comp
        (list_append.comp (mulP.comp ql (fst.comp (packP.comp a))) (mulP.comp pl b)) (const one)))))

end
end DensePower


namespace DensePower
open Polynomial SystemOps
noncomputable section

lemma uone : U one = 1 := by rw [U, oneP, map_one]

lemma specify (l x : Raw) (w : W) :
    check (l,x) w ↔
      let p := pol (decodeVec l)
      let q := pol (decodeVec x)
      p.natDegree = 0 ∨
      (0 < (U w.2.2.1).natDegree ∧ U w.2.2.1 * U w.2.1 = p ∧ U w.2.2.1 * U w.2.2.2 = q) ∨
      (w.1.length ≤ p.natDegree ∧ q * pol (decodeVec w.1) + p * U w.2.1 = 1) := by
  simp only [check, uapp, umul, uone, (pack_ok l).1, (pack_ok l).2, (pack_ok x).1, (pack_ok w.1).1]

lemma complete (t : Input) : ∃ w, check t w := by
  classical
  obtain ⟨l,x⟩ := t
  let p := pol (decodeVec l)
  let q := pol (decodeVec x)
  by_cases hd : p.natDegree = 0
  · exact ⟨default, (specify l x _).mpr (Or.inl hd)⟩
  by_cases cop : IsCoprime p q
  · obtain ⟨b,a,hab⟩ := cop
    obtain ⟨r,hr,len⟩ := represent (a % p) p.natDegree (natDegree_mod_lt a hd)
    obtain ⟨s,hs⟩ := ontoU (b + (a / p) * q)
    refine ⟨(r,s,[],[]), (specify l x _).mpr (.inr (.inr ⟨len.le,?_⟩))⟩
    change q * pol (decodeVec r) + p * U s = 1
    rw [hr,hs]
    calc
      _ = b * p + (a % p + p * (a / p)) * q := by ring
      _ = 1 := by rw [EuclideanDomain.mod_add_div]; exact hab
  · have bad : ¬ IsRelPrime p q := mt isRelPrime_iff_isCoprime.mp cop
    unfold IsRelPrime at bad
    push Not at bad
    obtain ⟨d,hp,hq,nu⟩ := bad
    have dn : d ≠ 0 := by
      rintro rfl
      exact hd (by rw [zero_dvd_iff.mp hp, natDegree_zero])
    have dp : 0 < d.natDegree := by
      apply Nat.pos_of_ne_zero
      intro h0
      have e := eq_C_of_natDegree_eq_zero h0
      have hn : d.coeff 0 ≠ 0 := by
        intro h
        exact dn (by rw [e,h,map_zero])
      exact nu (e.symm ▸ (isUnit_iff_ne_zero.mpr hn).map C)
    obtain ⟨a,ha⟩ := hp
    obtain ⟨b,hb⟩ := hq
    obtain ⟨m,hm⟩ := ontoU d
    obtain ⟨s,hs⟩ := ontoU a
    obtain ⟨t,ht⟩ := ontoU b
    refine ⟨([],s,m,t), (specify l x _).mpr (.inr (.inl ?_))⟩
    change 0 < (U m).natDegree ∧ U m * U s = p ∧ U m * U t = q
    rw [hm,hs,ht]
    exact ⟨dp,ha.symm,hb.symm⟩

lemma inverse {K : Type} [Field K] [NumberField K] (a : K) (l x : Raw) (w : W)
    (hl : minpoly ℚ a = pol (decodeVec l)) (hx : aeval a (pol (decodeVec x)) ≠ 0)
    (hw : check (l,x) w) :
    aeval a (pol (decodeVec x)) * aeval a (pol (decodeVec w.1)) = 1 ∧
    (decodeVec w.1).length ≤ (pol (decodeVec l)).natDegree := by
  have ir : Irreducible (pol (decodeVec l)) := by
    rw [← hl]
    exact minpoly.irreducible (Algebra.IsIntegral.isIntegral a)
  have ev : aeval a (pol (decodeVec l)) = 0 := by rw [← hl,minpoly.aeval]
  have cp : IsCoprime (pol (decodeVec l)) (pol (decodeVec x)) := by
    apply ir.coprime_iff_not_dvd.mpr
    rintro ⟨z,hz⟩
    exact hx (by rw [hz,map_mul,ev,zero_mul])
  rcases (specify l x w).mp hw with hz | ⟨hd,hp,hq⟩ | ⟨hlen,he⟩
  · exact (ir.natDegree_pos.ne' hz).elim
  · have hu := cp.isUnit_of_dvd' ⟨_,hp.symm⟩ ⟨_,hq.symm⟩
    exact (hd.ne' (natDegree_eq_zero_of_isUnit hu)).elim
  · refine ⟨?_, by simpa only [decodeVec,List.length_map] using hlen⟩
    have eq := congrArg (aeval a) he
    simpa only [map_add,map_mul,ev,zero_mul,add_zero,map_one] using eq

end
end DensePower


theorem Conjectures.CenterManuscripts.FieldPowerInverse : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; ∃ f : A × A → A, Computable f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ x : A, val a x ≠ 0 → val a x * val a (f (l,x)) = 1 ∧ (f (l,x)).length ≤ (pol l).natDegree) := by
  intro A P pol valid val Z
  obtain ⟨f,cf,hf⟩ := DensePower.encodeVec
  obtain ⟨g,cg,hg⟩ := DensePower.search DensePower.check DensePower.checkP DensePower.complete
  let h : DensePower.Vec × DensePower.Vec → DensePower.Input := fun t => (f t.1,f t.2)
  refine ⟨fun t => DensePower.decodeVec (g (h t)).1,?_,?_⟩
  · exact DensePower.decP.to_comp.comp (Computable.fst.comp (cg.comp
      ((cf.comp Computable.fst).pair (cf.comp Computable.snd))))
  intro K _ _ a l hl x hx
  have hp : minpoly ℚ a = DensePower.pol (DensePower.decodeVec (f l)) := by
    rw [hf]
    exact hl.1
  have hq : Polynomial.aeval a (DensePower.pol (DensePower.decodeVec (f x))) ≠ 0 := by
    rw [hf]
    exact hx
  have res := DensePower.inverse a (f l) (f x) (g (h (l,x))) hp hq (hg (h (l,x)))
  rw [hf,hf] at res
  exact res
