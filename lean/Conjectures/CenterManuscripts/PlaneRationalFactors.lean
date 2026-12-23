import Mathlib

import Conjectures.CenterManuscripts.PlaneMonomialEnumeration
import Conjectures.CenterManuscripts.PlaneActualDegree
import Conjectures.CenterManuscripts.SparsePlaneEquality
import Conjectures.CenterManuscripts.SparsePlaneProduct
import Conjectures.CenterManuscripts.HilbertSingularDecision.Part1

/- For the two-variable rational factorization problem.  We test for
   positive-degree splittings over the integers.  A Kronecker substitution
   followed by Mignotte's inequality makes this a bounded test. -/
namespace PlaneFactorSearch
open MvPolynomial
open scoped nonZeroDivisors
noncomputable section

abbrev ZP := MvPolynomial (Fin 2) ℤ
abbrev QP := MvPolynomial (Fin 2) ℚ
abbrev E := Fin 2 →₀ ℕ
abbrev T := ℤ × ℕ × ℕ
abbrev L := List T

def P (l : L) : ZP := (l.map (fun t => C t.1 * X 0 ^ t.2.1 * X 1 ^ t.2.2 : T → ZP)).sum
def rat : ZP →+* QP := MvPolynomial.map (Int.castRingHom ℚ)
lemma rinj : Function.Injective rat :=
  MvPolynomial.map_injective _ (Int.cast_injective (α := ℚ))
@[simp] lemma rn {p : ZP} : rat p = 0 ↔ p = 0 := map_eq_zero_iff rat rinj
@[simp] lemma rC (z : ℤ) : rat (C z) = C (z:ℚ) := by simp [rat]
@[simp] lemma rd (p : ZP) : (rat p).totalDegree = p.totalDegree := by
  have hi : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  simp only [rat, totalDegree, support_map_of_injective p hi]

lemma deg_unit {R : Type} [CommRing R] [IsDomain R]
    {p : MvPolynomial (Fin 2) R} (hp : IsUnit p) : p.totalDegree = 0 := by
  obtain ⟨u,rfl⟩ := hp
  have h := totalDegree_mul_of_isDomain u.ne_zero u⁻¹.ne_zero
  rw [Units.mul_inv,totalDegree_one] at h
  omega

lemma const_unit {p : ZP} (hn : p ≠ 0) (hd : p.totalDegree = 0) : IsUnit (rat p) := by
  have e := totalDegree_eq_zero_iff_eq_C.mp hd
  have h : p.coeff 0 ≠ 0 := by
    intro h
    exact hn (by rw [e,h,map_zero])
  rw [e,rC]
  exact (isUnit_iff_ne_zero.mpr (by exact_mod_cast h : (p.coeff 0 : ℚ) ≠ 0)).map C

lemma clear (u : QP) : ∃ (b : ZP) (c : ℤ), c ≠ 0 ∧ u * rat (C c) = rat b := by
  let : Algebra ZP QP := MvPolynomial.algebraMvPolynomial
  obtain ⟨⟨b,d⟩,h⟩ := IsLocalization.surj (Submonoid.map (C (σ := Fin 2)) ℤ⁰) u
  obtain ⟨c,hc,he⟩ := Submonoid.mem_map.mp d.property
  refine ⟨b,c,mem_nonZeroDivisors_iff_ne_zero.mp hc,?_⟩
  rw [he]
  exact h

lemma prime_rat {p : ZP} (hp : Prime p) (hd : 0 < p.totalDegree) : Irreducible (rat p) := by
  have hn : rat p ≠ 0 := mt rn.mp hp.ne_zero
  refine irreducible_iff.mpr ⟨fun h => ?_, ?_⟩
  · have := deg_unit h
    rw [rd] at this
    omega
  intro u v huv
  obtain ⟨a,c,hc,hu⟩ := clear u
  obtain ⟨b,d,hd',hv⟩ := clear v
  have h : a * b = p * (C c * C d) := by
    apply rinj
    rw [map_mul,map_mul rat p, map_mul,← hu,← hv,huv]
    ring
  have lift (x y : QP) (s : ZP) (k : ℤ) (hk : k ≠ 0) (he : x * rat (C k) = rat s)
      (hxy : rat p = x * y) (hs : p ∣ s) : IsUnit y := by
    obtain ⟨r,hr⟩ := hs
    have hx : x ≠ 0 := left_ne_zero_of_mul (hxy ▸ hn)
    rw [hr,map_mul,hxy,mul_assoc] at he
    have e := mul_left_cancel₀ hx he
    have hu : IsUnit (rat (C k)) := const_unit (by simpa) (totalDegree_C _)
    rw [e] at hu
    exact (IsUnit.mul_iff.mp hu).1
  rcases hp.dvd_or_dvd (show p ∣ a * b from ⟨_,h⟩) with ha|hb
  · exact Or.inr (lift u v a c hc hu huv ha)
  · exact Or.inl (lift v u b d hd' hv (huv.trans (mul_comm _ _)) hb)

def simple (p : ZP) : Prop :=
  0 < p.totalDegree ∧ ∀ a b : ZP, p = a*b → a.totalDegree = 0 ∨ b.totalDegree = 0

lemma simple_prime {p : ZP} (hp : Prime p) (hd : 0 < p.totalDegree) : simple p := by
  refine ⟨hd,?_⟩
  intro a b h
  exact (hp.irreducible.isUnit_or_isUnit h).imp deg_unit deg_unit

lemma simple_rat (p : ZP) : simple p → Irreducible (rat p) := by
  induction p using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact fun h => (by simpa using h.1 : False).elim
  | h₂ x hx => exact fun h => (h.1.ne' (deg_unit hx)).elim
  | h₃ a p ha hp ih =>
    intro hs
    have e := totalDegree_mul_of_isDomain hp.ne_zero ha
    have hd := hs.1
    rcases hs.2 p a rfl with h|h
    · have s : simple a := by
        refine ⟨by omega,?_⟩
        intro u v eu
        have := hs.2 (p*u) v (by rw [eu,mul_assoc])
        rcases this with t|t
        · have hu : u ≠ 0 := left_ne_zero_of_mul (eu ▸ ha)
          rw [totalDegree_mul_of_isDomain hp.ne_zero hu] at t
          exact Or.inl (by omega)
        exact Or.inr t
      rw [map_mul,mul_comm]
      exact (associated_mul_unit_right _ _ (const_unit hp.ne_zero h)).irreducible (ih s)
    · rw [map_mul]
      exact (associated_mul_unit_right _ _ (const_unit ha h)).irreducible (prime_rat hp (by omega))

lemma decomposition (p : ZP) :
    p ≠ 0 → ∃ (z : ℤ) (l : List ZP), z ≠ 0 ∧ p = C z * l.prod ∧ ∀ r ∈ l, simple r := by
  induction p using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => simp
  | h₂ x hx =>
    intro hn
    have h := totalDegree_eq_zero_iff_eq_C.mp (deg_unit hx)
    exact ⟨x.coeff 0,[],fun he => hn (by rw [h,he,map_zero]),by simpa using h,by simp⟩
  | h₃ a p ha hp ih =>
    intro _
    obtain ⟨z,l,hz,e,h⟩ := ih ha
    by_cases hd : p.totalDegree = 0
    · have ep := totalDegree_eq_zero_iff_eq_C.mp hd
      have hn : p.coeff 0 ≠ 0 := fun he => hp.ne_zero (by rw [ep,he,map_zero])
      exact ⟨p.coeff 0*z,l,mul_ne_zero hn hz,by rw [map_mul,mul_assoc,← e,← ep],h⟩
    · refine ⟨z,p::l,hz,by rw [e,List.prod_cons]; ring,?_⟩
      simpa only [List.forall_mem_cons] using And.intro (simple_prime hp (Nat.pos_of_ne_zero hd)) h
end
end PlaneFactorSearch
namespace PlaneFactorSearch
open MvPolynomial
noncomputable section

def place (d : ℕ) (m : E) := m 0 + (d+1) * m 1
def limit (d : ℕ) := d + (d+1)*d
def kr (d : ℕ) : ZP →+* Polynomial ℤ :=
  eval₂Hom Polynomial.C ![Polynomial.X, Polynomial.X ^ (d+1)]

lemma kr_term (d : ℕ) (z : ℤ) (i j : ℕ) :
    kr d (C z * X 0 ^ i * X 1 ^ j) =
    Polynomial.C z * Polynomial.X ^ (i + (d+1)*j) := by
  rw [kr, map_mul, map_mul, eval₂Hom_C, map_pow, map_pow, eval₂Hom_X', eval₂Hom_X']
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, pow_add, pow_mul, mul_assoc]
lemma term_eq (m : E) (z : ℤ) :
    monomial m z = C z * X 0 ^ m 0 * X 1 ^ m 1 := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (by intro i; simp), Fin.prod_univ_two,mul_assoc]

lemma kr_expansion (p : ZP) (d n : ℕ) :
    (kr d p).coeff n = ∑ m ∈ p.support, if n = place d m then p.coeff m else 0 := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum, Polynomial.finsetSum_coeff]
  exact Finset.sum_congr rfl fun m _ => by rw [term_eq,kr_term,Polynomial.coeff_C_mul_X_pow]; rfl

lemma in_box {p : ZP} {m : E} (h : m ∈ p.support) : m 0 + m 1 ≤ p.totalDegree := by
  have := le_totalDegree h
  rw [Finsupp.sum_fintype _ _ (by intros; rfl), Fin.sum_univ_two] at this
  exact this
lemma place_inj {d : ℕ} {m k : E} (hm : m 0 ≤ d) (hk : k 0 ≤ d)
    (e : place d m = place d k) : m = k := by
  unfold place at e
  have he : m 1 = k 1 := by
    rcases lt_trichotomy (m 1) (k 1) with h|h|h
    · have := Nat.mul_le_mul_left (d+1) (show m 1 + 1 ≤ k 1 from h)
      rw [mul_add,mul_one] at this
      omega
    · exact h
    · have := Nat.mul_le_mul_left (d+1) (show k 1 + 1 ≤ m 1 from h)
      rw [mul_add,mul_one] at this
      omega
  rw [he] at e
  ext i
  fin_cases i
  · exact Nat.add_right_cancel e
  · exact he

lemma recover {p : ZP} {m : E} {d : ℕ} (hd : p.totalDegree ≤ d) (hm : m ∈ p.support) :
    (kr d p).coeff (place d m) = p.coeff m := by
  rw [kr_expansion, Finset.sum_eq_single_of_mem m hm]
  · simp
  intro k hk hne
  refine ite_eq_right fun e => hne (place_inj ?_ ?_ e).symm
  · have := in_box hm
    omega
  · have := in_box hk
    omega

lemma kr_ne {p : ZP} {d : ℕ} (hd : p.totalDegree ≤ d) (hp : p ≠ 0) : kr d p ≠ 0 := by
  obtain ⟨m,hm⟩ := support_nonempty.mpr hp
  intro he
  have hr := recover hd hm
  exact (mem_support_iff.mp hm) (by rw [← hr,he]; simp)

lemma kr_deg {p : ZP} {d : ℕ} (hd : p.totalDegree ≤ d) :
    (kr d p).natDegree ≤ limit d := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro n hn
  rw [kr_expansion]
  apply Finset.sum_eq_zero
  intro m hm
  have h := (in_box hm).trans hd
  have hs : place d m ≤ limit d :=
    Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ (by omega))
  exact ite_eq_right (ne_of_gt (lt_of_le_of_lt hs hn))

def mass (l : L) := (l.map fun x => x.1.natAbs).sum

lemma coeff_mass (l : L) (d n : ℕ) :
    ((kr d (P l)).coeff n).natAbs ≤ mass l := by
  induction l with
  | nil => simp [P,mass]
  | cons t l ih =>
    have hp : P (t::l) = C t.1 * X 0 ^ t.2.1 * X 1 ^ t.2.2 + P l := by simp [P]
    have hm : mass (t::l) = t.1.natAbs + mass l := by simp [mass]
    rw [hp,map_add,kr_term,Polynomial.coeff_add,hm,Polynomial.coeff_C_mul_X_pow]
    apply le_trans (Int.natAbs_add_le _ _)
    exact Nat.add_le_add (by split <;> simp) ih

lemma icnorm (z : ℤ) : ‖(z : ℂ)‖ = (z.natAbs : ℝ) := by
  rw [Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

def cm (f : Polynomial ℤ) : Polynomial ℂ := f.map (Int.castRingHom ℂ)

lemma inorm (f : Polynomial ℤ) (n : ℕ) :
    ‖(cm f).coeff n‖ = ((f.coeff n).natAbs : ℝ) := by
  rw [cm,Polynomial.coeff_map,Int.coe_castRingHom,icnorm]
lemma measure_bound (l : L) (d : ℕ) (h : (P l).totalDegree ≤ d) :
    (cm (kr d (P l))).mahlerMeasure ≤ (((limit d + 1) * mass l : ℕ) : ℝ) := by
  let f := cm (kr d (P l))
  have hd : f.natDegree ≤ limit d := Polynomial.natDegree_map_le.trans (kr_deg h)
  have hs : f.support ⊆ Finset.range (limit d + 1) := by
    intro n hn
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le ((Polynomial.le_natDegree_of_mem_supp _ hn).trans hd)
  have hc : f.support.card ≤ limit d + 1 := by simpa using Finset.card_le_card hs
  refine f.mahlerMeasure_le_sum_norm_coeff.trans ?_
  rw [Polynomial.sum_def]
  calc
    _ ≤ ∑ _i ∈ f.support, (mass l : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      rw [inorm]
      exact_mod_cast coeff_mass l d i
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact_mod_cast Nat.mul_le_mul_right _ hc

def bound (l : L) : ℕ :=
  let n := limit (P l).totalDegree
  2 ^ n * ((n + 1) * mass l)

lemma bound_factor (l : L) (p q : ZP) (hl : P l ≠ 0) (he : P l = p*q)
    (m : E) : (p.coeff m).natAbs ≤ bound l := by
  by_cases hm : m ∈ p.support
  · let d := (P l).totalDegree
    have hp := left_ne_zero_of_mul (show p*q ≠ 0 by rwa [← he])
    have hq := right_ne_zero_of_mul (show p*q ≠ 0 by rwa [← he])
    have hd : d = p.totalDegree + q.totalDegree := by
      unfold d
      rw [he,totalDegree_mul_of_isDomain hp hq]
    have hp' : p.totalDegree ≤ d := by omega
    have hq' : q.totalDegree ≤ d := by omega
    have h := Polynomial.norm_coeff_le_choose_mul_mahlerMeasure_of_one_le_mahlerMeasure
      (place d m) (cm (kr d p)) (cm (kr d q))
      (Polynomial.one_le_mahlerMeasure_of_ne_zero (kr_ne hq' hq))
    have eq : cm (kr d p) * cm (kr d q) = cm (kr d (P l)) := by
      rw [he,map_mul,cm,cm,cm,Polynomial.map_mul]
    rw [inorm, recover hp' hm,eq] at h
    have hn : (cm (kr d p)).natDegree ≤ limit d := Polynomial.natDegree_map_le.trans (kr_deg hp')
    have hc : (cm (kr d p)).natDegree.choose (place d m) ≤ 2 ^ limit d :=
      (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) hn)
    have hb := mul_le_mul (show (((cm (kr d p)).natDegree.choose (place d m)) : ℝ) ≤
        (↑(2 ^ limit d : ℕ) : ℝ) by exact_mod_cast hc)
      (measure_bound l d le_rfl) (Polynomial.mahlerMeasure_nonneg _) (Nat.cast_nonneg _)
    exact_mod_cast h.trans hb
  · rw [notMem_support_iff.mp hm]
    simp
end
end PlaneFactorSearch
namespace PlaneFactorSearch
open MvPolynomial Primrec Conjectures.CenterManuscripts HilbertSingularDecisionAux
noncomputable section
abbrev K2 := ℕ × ℕ
def key (k : K2) : E := Finsupp.single 0 k.1 + Finsupp.single 1 k.2
lemma key_inv (k : K2) : (key k 0,key k 1) = k := by simp [key]
lemma inv_key (m : E) : key (m 0,m 1) = m := by
  ext i
  fin_cases i <;> simp [key]

def row (p : ZP) (k : K2) : T := (p.coeff (key k),k)
def tab (p : ZP) (ks : List K2) := ks.map (row p)
lemma tab_correct (p : ZP) (ks : List K2) (hn : ks.Nodup)
    (hc : ∀ m ∈ p.support, (m 0,m 1) ∈ ks) : P (tab p ks) = p := by
  have hp : P (tab p ks) =
      ∑ k ∈ ks.toFinset, monomial (key k) (p.coeff (key k)) := by
    rw [List.sum_toFinset _ hn, P,tab,List.map_map]
    apply congrArg List.sum
    refine List.map_congr_left fun k _ => ?_
    simp only [Function.comp_apply,row,term_eq,key,Finsupp.add_apply]
    simp
  rw [hp]
  ext m
  rw [coeff_sum, Finset.sum_eq_single (m 0,m 1)]
  · rw [inv_key,coeff_monomial]
    simp
  · intro k hk hne
    rw [coeff_monomial]
    exact ite_eq_right fun e => hne (by rw [← e,key_inv])
  · intro h
    have hz : p.coeff m = 0 := notMem_support_iff.mp
      (fun hm => h (List.mem_toFinset.mpr (hc _ hm)))
    rw [inv_key,hz,map_zero];simp

def layout := PlaneMonomialEnumeration.choose
lemma layoutP : Primrec layout := PlaneMonomialEnumeration.choose_spec.1
lemma layout_ok (d : ℕ) :
    (layout d).Nodup ∧ ∀ k, k ∈ layout d ↔ k.1 + k.2 ≤ d :=
  PlaneMonomialEnumeration.choose_spec.2 d

lemma tb (p : ZP) (d : ℕ) (hd : p.totalDegree ≤ d) : P (tab p (layout d)) = p :=
  tab_correct p _ (layout_ok d).1 fun _ hm =>
    ((layout_ok d).2 _).mpr ((in_box hm).trans hd)

def spanZ (n : ℕ) := (List.range (2*n+1)).map (Denumerable.ofNat ℤ)
lemma spanP : Primrec spanZ :=
  list_map (list_range.comp (succ.comp (nat_mul.comp (const 2) Primrec.id)))
    (primrec_int_ofNat_denumerable.comp snd).to₂
lemma in_span (n : ℕ) (z : ℤ) (h : z.natAbs ≤ n) : z ∈ spanZ n :=
  List.mem_map.mpr ⟨Encodable.encode z,
    List.mem_range.mpr ((int_natAbs_le_iff_encode_lt z n).mp h),Denumerable.ofNat_encode z⟩

def prepend (c : List ℤ) (k : K2) (r : List L) :=
  c.flatMap (fun z => r.map (fun l => (z,k)::l))
def tables (c : List ℤ) (ks : List K2) := ks.foldr (prepend c) [[]]

lemma tablesP : Primrec₂ tables := by
  have h : Primrec₂ (fun u : List ℤ × List K2 => fun v : K2 × List L =>
      prepend u.1 v.1 v.2) :=
    (list_flatMap (fst.comp fst) (list_map (snd.comp (snd.comp fst))
      (list_cons.comp ((snd.comp fst).pair (fst.comp (snd.comp (fst.comp fst)))) snd).to₂).to₂).to₂
  exact (list_foldr snd (const [[]]) h).to₂
lemma in_tables (c : List ℤ) (p : ZP) (hs : ∀ m, p.coeff m ∈ c) (ks : List K2) :
    tab p ks ∈ tables c ks := by
  induction ks with
  | nil => simp [tab,tables]
  | cons k ks ih =>
    change row p k :: tab p ks ∈ prepend c k (tables c ks)
    exact List.mem_flatMap.mpr ⟨_,hs (key k),List.mem_map.mpr ⟨_,ih,rfl⟩⟩

lemma degreeP : Primrec (fun l => (P l).totalDegree) := PlaneActualDegree
lemma massP : Primrec mass := by
  have h : Primrec (fun l : L => l.foldr (fun t n => t.1.natAbs+n) 0) :=
    list_foldr (h := fun _ (y : T × ℕ) => y.1.1.natAbs + y.2) Primrec.id (const 0)
      (nat_add.comp (primrec_int_natAbs.comp (fst.comp (fst.comp snd))) (snd.comp snd)).to₂
  apply h.of_eq
  intro l
  unfold mass
  induction l <;> simp [*]

lemma twoPow : Primrec (fun n : ℕ => (2:ℕ)^n) := by
  have h : Primrec₂ (fun _ : ℕ => fun n : ℕ => n * 2) := (nat_mul.comp snd (const 2)).to₂
  apply (Primrec.nat_rec₁ 1 h).of_eq
  intro n
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,← ih]

lemma boundP : Primrec bound := by
  have h : Primrec (fun l => limit (P l).totalDegree) :=
    nat_add.comp degreeP (nat_mul.comp (succ.comp degreeP) degreeP)
  exact nat_mul.comp (twoPow.comp h) (nat_mul.comp (succ.comp h) massP)

def candidates (l : L) := tables (spanZ (bound l)) (layout (P l).totalDegree)
lemma candP : Primrec candidates := tablesP.comp (spanP.comp boundP) (layoutP.comp degreeP)
lemma factor_candidate (l : L) (a b : ZP) (hl : P l ≠ 0) (he : P l = a*b) :
    ∃ r ∈ candidates l, P r = a := by
  have ha : a ≠ 0 := left_ne_zero_of_mul (he ▸ hl)
  have hb : b ≠ 0 := right_ne_zero_of_mul (he ▸ hl)
  have hd : a.totalDegree ≤ (P l).totalDegree := by
    rw [he,totalDegree_mul_of_isDomain ha hb]; omega
  exact ⟨_,in_tables _ a (fun m => in_span _ _ (bound_factor l a b hl he m)) _,tb _ _ hd⟩
end
end PlaneFactorSearch
namespace PlaneFactorSearch
open MvPolynomial Primrec Conjectures.CenterManuscripts
noncomputable section

def times : L → L → L := SparsePlaneProduct.choose
lemma timesP : Primrec₂ times := SparsePlaneProduct.choose_spec.1
lemma ptimes (l r : L) : P (times l r) = P l * P r := SparsePlaneProduct.choose_spec.2 l r
lemma equalP : PrimrecRel (fun l r => P l = P r) := SparsePlaneEquality
lemma zeroP : PrimrecPred (fun l => P l = 0) := equalP.comp Primrec.id (const [])

def noSplit (l : L) : Prop :=
  0 < (P l).totalDegree ∧ ∀ a ∈ candidates l, ∀ b ∈ candidates l,
    P l ≠ P (times a b) ∨ (P a).totalDegree = 0 ∨ (P b).totalDegree = 0

lemma noSplitP : PrimrecPred noSplit := by
  have z : PrimrecPred (fun a => (P a).totalDegree = 0) := Primrec.eq.comp degreeP (const 0)
  have r : PrimrecRel (fun b : L => fun v : L × L =>
      P v.2 ≠ P (times v.1 b) ∨ (P v.1).totalDegree = 0 ∨ (P b).totalDegree = 0) :=
    (equalP.comp (snd.comp snd) (timesP.comp (fst.comp snd) fst)).not.or
      ((z.comp (fst.comp snd)).or (z.comp fst))
  have s : PrimrecRel (fun a l => ∀ b ∈ candidates l,
      P l ≠ P (times a b) ∨ (P a).totalDegree = 0 ∨ (P b).totalDegree = 0) :=
    r.forall_mem_list.comp (candP.comp snd) Primrec.id
  exact (nat_lt.comp (const 0) degreeP).and (s.forall_mem_list.comp candP Primrec.id)

lemma split_correct (l : L) : noSplit l ↔ simple (P l) := by
  constructor
  · rintro ⟨hd,h⟩
    refine ⟨hd,?_⟩
    intro a b he
    have hn : P l ≠ 0 := by intro e; simp [e] at hd
    obtain ⟨r,hr,er⟩ := factor_candidate l a b hn he
    obtain ⟨s,hs,es⟩ := factor_candidate l b a hn (he.trans (mul_comm _ _))
    simpa only [ptimes,er,es,he,ne_eq,not_true_eq_false,false_or] using h r hr s hs
  · rintro ⟨hd,h⟩
    refine ⟨hd,?_⟩
    intro a _ b _
    by_cases e : P l = P (times a b)
    · exact Or.inr (h _ _ (e.trans (ptimes a b)))
    exact Or.inl e

abbrev Ans := ℤ × List L
def scalar (z : ℤ) : L := [(z,0,0)]
def reconstruct (a : Ans) := a.2.foldr times (scalar a.1)
lemma scalarP : Primrec scalar := list_cons.comp (Primrec.id.pair (const (0,0))) (const [])
lemma reconstructP : Primrec reconstruct :=
  list_foldr (h := fun _ v => times v.1 v.2) snd (scalarP.comp fst)
    (timesP.comp (fst.comp snd) (snd.comp snd)).to₂
lemma scalar_prod (z : ℤ) (l : List L) :
    P (reconstruct (z,l)) = C z * (l.map P).prod := by
  induction l with
  | nil => simp [reconstruct,scalar,P]
  | cons x l ih =>
    change P (times x (reconstruct (z,l))) = _
    rw [ptimes,ih,List.map_cons,List.prod_cons]
    ring

def valid (l : L) (a : Ans) : Prop :=
  P l = 0 ∨ (a.1 ≠ 0 ∧ P l = P (reconstruct a) ∧ ∀ r ∈ a.2, noSplit r)

lemma validP : PrimrecRel valid :=
  (zeroP.comp fst).or (((Primrec.eq.comp (fst.comp snd) (const 0)).not).and
    ((equalP.comp fst (reconstructP.comp snd)).and
      (noSplitP.forall_mem_list.comp (snd.comp snd))))

lemma encode_list (l : List ZP) (h : ∀ p ∈ l, simple p) :
    ∃ w : List L, w.map P = l ∧ ∀ r ∈ w, noSplit r := by
  induction l with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons p l ih =>
    obtain ⟨w,hw,hv⟩ := ih (fun q hq => h q (by simp [hq]))
    have he := tb p p.totalDegree le_rfl
    refine ⟨_::w,by rw [List.map_cons,hw,he],?_⟩
    rw [List.forall_mem_cons]
    exact ⟨(split_correct _).mpr (by rw [he]; exact h _ (by simp)),hv⟩

lemma valid_exists (l : L) : ∃ a, valid l a := by
  by_cases h : P l = 0
  · exact ⟨(0,[]),Or.inl h⟩
  obtain ⟨z,r,hz,e,hs⟩ := decomposition (P l) h
  obtain ⟨w,hw,hv⟩ := encode_list r hs
  exact ⟨(z,w),Or.inr ⟨hz,by rw [scalar_prod,hw,e],hv⟩⟩

lemma degree_sum (w : List L) (h : (w.map P).prod ≠ 0) :
    (w.map (fun t => (P t).totalDegree)).sum = (w.map P).prod.totalDegree := by
  induction w with
  | nil => simp
  | cons v w ih =>
    rw [List.map_cons,List.prod_cons] at h
    rw [List.map_cons,List.sum_cons,List.map_cons,List.prod_cons,
      totalDegree_mul_of_isDomain (left_ne_zero_of_mul h) (right_ne_zero_of_mul h),
      ih (right_ne_zero_of_mul h)]

lemma cert_sound (l : L) (a : Ans) (h : valid l a) (hn : rat (P l) ≠ 0) :
    (a.1 : ℚ) ≠ 0 ∧ rat (P l) = C (a.1 : ℚ) * (a.2.map (fun b => rat (P b))).prod ∧
    (∀ b ∈ a.2, Irreducible (rat (P b))) ∧
    (a.2.map (fun b => (P b).totalDegree)).sum = (P l).totalDegree := by
  have hp := mt rn.mpr hn
  obtain ⟨hz,he,hs⟩ := h.resolve_left hp
  rw [show P (reconstruct a) = C a.1 * (a.2.map P).prod from scalar_prod _ _] at he
  refine ⟨by exact_mod_cast hz, ?_, fun b hb => simple_rat _ ((split_correct _).mp (hs b hb)),?_⟩
  · rw [he,map_mul,rC,map_list_prod,List.map_map]
    rfl
  · have h0 : C a.1 * (a.2.map P).prod ≠ 0 := he ▸ hp
    rw [degree_sum _ (right_ne_zero_of_mul h0),he,
      totalDegree_mul_of_isDomain (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0),
      totalDegree_C,zero_add]
end
end PlaneFactorSearch
namespace PlaneFactorSearch
open Primrec HilbertSingularDecisionAux
noncomputable section
lemma find_cert : ∃ f : L → Ans, Computable f ∧ ∀ l, valid l (f l) := by
  classical
  let get := fun n => (Encodable.decode (α := Ans) n).getD default
  have cp : Primrec get := option_getD_default.comp Primrec.decode
  let test := fun l n => decide (valid l (get n))
  have c : Primrec₂ test := (validP.comp₂ .left (cp.comp₂ .right)).decide
  let s := fun l => (Nat.rfind (test l)).map get
  have cs : Partrec s := (Partrec.rfind c.to_comp.partrec₂).map (cp.comp₂ .right).to_comp
  have h (l : L) : ∃ r ∈ s l, valid l r := by
    obtain ⟨v,hv⟩ := valid_exists l
    have e : test l (Encodable.encode v) = true := by
      apply decide_eq_true
      unfold get
      rw [Encodable.encodek]
      exact hv
    obtain ⟨n,hn,_⟩ := Nat.rfind_min' e
    exact ⟨_,Part.mem_map get hn,of_decide_eq_true (Part.mem_some_iff.mp (Nat.rfind_spec hn)).symm⟩
  choose f hf hgood using h
  exact ⟨f,cs.of_eq_tot hf,hgood⟩

lemma intQ : Primrec (fun z : ℤ => (z : ℚ)) := by
  apply (primrec_mkRatSafe.comp (Primrec.id.pair (const 1))).of_eq
  intro z
  have h : 0 < (1:ℕ) ∧ z.natAbs.Coprime 1 := by simp
  simpa using mkRatSafe_eq_div (p := (z,1)) h
end
end PlaneFactorSearch

open PlaneFactorSearch

theorem Conjectures.CenterManuscripts.PlaneRationalFactors : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let q := fun l => MvPolynomial.map (Int.castRingHom ℚ) (poly l); ∃ f : List (ℤ × ℕ × ℕ) → ℚ × List (List (ℤ × ℕ × ℕ)), Computable f ∧ ∀ l, q l ≠ 0 → (f l).1 ≠ 0 ∧ q l = MvPolynomial.C (f l).1 * (((f l).2.map q).prod) ∧ (∀ b ∈ (f l).2, Irreducible (q b)) ∧ (((f l).2.map (fun b => (poly b).totalDegree)).sum = (poly l).totalDegree)) := by
  intro poly _Z q
  obtain ⟨f,cf,hf⟩ := find_cert
  refine ⟨fun l => (((f l).1 : ℚ),(f l).2),?_,?_⟩
  · exact (intQ.to_comp.comp (Computable.fst.comp cf)).pair (Computable.snd.comp cf)
  intro l hn
  exact cert_sound l _ (hf l) hn
