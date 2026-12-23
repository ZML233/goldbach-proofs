import Mathlib
import Conjectures.CenterManuscripts.PlaneMonomialEnumeration
import Conjectures.CenterManuscripts.PlaneCoefficientCollection

/- Coefficient equations for Taoyu Zhu, Hilbert Tenth Problem in Two Variables
   over the Rationals, Lemma 2.1. The two coefficient blocks use distinct tags. -/
namespace PlaneSystem
open MvPolynomial Primrec
abbrev K := AlgebraicClosure ℚ
abbrev B := MvPolynomial (Fin 2) K
abbrev Pair := ℕ × ℕ
abbrev L := List ((ℤ × ℕ) × List ℕ)
abbrev Row := Pair × L
abbrev Input := List (ℤ × Pair)
abbrev Exp := Fin 2 →₀ ℕ
noncomputable def key (p : Pair) : Exp := Finsupp.single 0 p.1 + Finsupp.single 1 p.2
def idx (b : ℕ) (p : Pair) := Nat.pair b (Nat.pair p.1 p.2)
def cross (p q : Pair) : Row :=
  ((p.1+q.1,p.2+q.2), [((-1,0),[idx 0 p,idx 1 q])])
def rows (l : Input) (u v : List Pair) : List Row :=
  l.map (fun t => (t.2, [((t.1,0),[])])) ++ u.flatMap (fun p => v.map (cross p))

lemma idxP (b : ℕ) : Primrec (idx b) :=
  Primrec₂.natPair.comp (const b) (Primrec₂.natPair.comp fst snd)

lemma crossP : Primrec₂ cross :=
  (Primrec.pair (Primrec.pair (nat_add.comp (fst.comp fst) (fst.comp snd))
      (nat_add.comp (snd.comp fst) (snd.comp snd)))
    (list_cons.comp (Primrec.pair (const ((-1:ℤ),(0:ℕ)))
      (list_cons.comp ((idxP 0).comp fst) (list_cons.comp ((idxP 1).comp snd) (const []))))
      (const []))).to₂

lemma rowsP (grid : ℕ → List Pair) (hg : Primrec grid) :
    Primrec₂ fun l (d : Pair) => rows l (grid d.1) (grid d.2) := by
  have base : Primrec (fun l : Input => l.map (fun t => ((t.2, [((t.1,0),[])]) : Row))) :=
    list_map Primrec.id (Primrec.pair (snd.comp snd)
      (list_cons.comp (Primrec.pair (Primrec.pair (fst.comp snd) (const 0)) (const []))
        (const []))).to₂
  exact (list_append.comp (base.comp fst)
    (list_flatMap (hg.comp (fst.comp snd))
      (list_map (hg.comp (snd.comp (snd.comp fst)))
        (crossP.comp₂ (snd.comp₂ .left) .right)).to₂)).to₂

noncomputable def P (l : L) : MvPolynomial ℕ ℚ :=
  (l.map fun t => monomial (t.2 : Multiset ℕ).toFinsupp ((t.1.1 : ℚ) / (t.1.2 + 1 : ℚ))).sum
noncomputable def readRow (x : ℕ → K) (t : Row) : B :=
  monomial (key t.1) (aeval x (P t.2))
noncomputable def term (x : ℕ → K) (b : ℕ) (p : Pair) : B := monomial (key p) (x (idx b p))
noncomputable def form (x : ℕ → K) (b : ℕ) (u : List Pair) := (u.map (term x b)).sum
noncomputable def poly (l : Input) : MvPolynomial (Fin 2) ℤ :=
  (l.map fun t => C t.1 * X 0 ^ t.2.1 * X 1 ^ t.2.2).sum

lemma cross_read (x : ℕ → K) (p q : Pair) :
    readRow x (cross p q) = -(term x 0 p * term x 1 q) := by
  have h (i j : ℕ) : (([i,j] : List ℕ) : Multiset ℕ).toFinsupp =
      Finsupp.single i 1 + Finsupp.single j 1 := by
    rw [show ([i,j] : List ℕ) = [i] ++ [j] by rfl, ← Multiset.coe_add,
      Multiset.toFinsupp_add]
    simp
  have k : key (p.1+q.1,p.2+q.2) = key p + key q := by
    simp only [key, Finsupp.single_add]
    ac_rfl
  simp only [readRow,cross,P,List.map_singleton,List.sum_singleton,h,k,term,
    monomial_mul_monomial]
  have m (i j : ℕ) : (monomial (Finsupp.single i 1 + Finsupp.single j 1) (-1) :
      MvPolynomial ℕ ℚ) = -(X i * X j) := by
    rw [map_neg, X, X, monomial_mul_monomial, one_mul]
  simp [m, aeval_X]

lemma rows_read (x : ℕ → K) (l : Input) (u v : List Pair) :
    ((rows l u v).map (readRow x)).sum =
      MvPolynomial.map (Int.castRingHom K) (poly l) - form x 0 u * form x 1 v := by
  have orig (t : ℤ × Pair) :
      readRow x (t.2, [((t.1,0),[])]) =
      MvPolynomial.map (Int.castRingHom K)
        (C t.1 * X 0 ^ t.2.1 * X 1 ^ t.2.2 : MvPolynomial (Fin 2) ℤ) := by
    simp [readRow,P,key,monomial_zero',monomial_add_single]
    rw [← C_mul_X_pow_eq_monomial, map_intCast]
  have right (p : Pair) :
      ((v.map (cross p)).map (readRow x)).sum = -(term x 0 p * form x 1 v) := by
    induction v with
    | nil => simp [form]
    | cons q v ih =>
      simp only [form,List.map_cons,List.sum_cons,cross_read,mul_add,neg_add] at *
      rw [ih]
  have both :
      ((u.flatMap fun p => v.map (cross p)).map (readRow x)).sum =
        -(form x 0 u * form x 1 v) := by
    induction u with
    | nil => simp [form]
    | cons p u ih =>
      rw [List.flatMap_cons,List.map_append,List.sum_append,right,ih]
      simp [form,add_mul,add_comm]
  rw [rows,List.map_append,List.sum_append,both,sub_eq_add_neg]
  congr 1
  simp only [poly,List.map_map,Function.comp_def,orig,map_list_sum]

lemma key_back (m : Exp) : key (m 0,m 1) = m := by
  ext i
  fin_cases i <;> simp [key]

lemma key_deg (p : Pair) : (key p).degree = p.1+p.2 := by
  simp [key,map_add,Finsupp.degree_single]

lemma form_coeff (x : ℕ → K) (b d : ℕ) (u : List Pair) (hu : u.Nodup)
    (hm : ∀ p, p ∈ u ↔ p.1+p.2 ≤ d) (p : Pair) :
    (form x b u).coeff (key p) = if p.1+p.2 ≤ d then x (idx b p) else 0 := by
  have inj : Function.Injective key := by
    have hi : Function.LeftInverse (fun m : Exp => (m 0,m 1)) key := by
      intro t
      simp [key]
    exact hi.injective
  rw [form, ← List.sum_toFinset _ hu, coeff_sum]
  simp [term,coeff_monomial,inj.eq_iff,hm]

theorem construct :
    ∃ g : Input → Pair → List L, Primrec₂ g ∧ ∀ l d,
      ((∃ x : ℕ → K, ∀ h ∈ g l d, aeval x (P h) = 0) ↔
        ∃ a b : B, a.totalDegree ≤ d.1 ∧ b.totalDegree ≤ d.2 ∧
          a * b = MvPolynomial.map (Int.castRingHom K) (poly l)) := by
  classical
  obtain ⟨grid,hg,hs⟩ := Conjectures.CenterManuscripts.PlaneMonomialEnumeration
  obtain ⟨collect,hc,he⟩ := Conjectures.CenterManuscripts.PlaneCoefficientCollection
  have eq (x : ℕ → K) (b d : ℕ) (m : Exp) :
      (form x b (grid d)).coeff m =
        if m.degree ≤ d then x (idx b (m 0,m 1)) else 0 := by
    have h := form_coeff x b d (grid d) (hs d).1 (hs d).2 (m 0,m 1)
    rw [← key_deg (m 0,m 1), key_back] at h
    exact h
  have bound (x : ℕ → K) (b d : ℕ) : (form x b (grid d)).totalDegree ≤ d := by
    apply Finset.sup_le
    intro m hm
    change m.degree ≤ d
    by_contra hn
    exact mem_support_iff.mp hm (by rw [eq, ite_eq_right hn])
  have spec (x : ℕ → K) (b d : ℕ) (q : B) (hq : q.totalDegree ≤ d)
      (hx : ∀ p, x (idx b p) = q.coeff (key p)) : form x b (grid d) = q := by
    ext m
    rw [eq,hx,key_back]
    split
    · rfl
    · rename_i hn
      exact Eq.symm (not_ne_iff.mp fun h => hn ((le_totalDegree (mem_support_iff.mpr h)).trans hq))
  refine ⟨fun l d => collect (rows l (grid d.1) (grid d.2)),
    hc.comp₂ (rowsP grid hg), ?_⟩
  intro l d
  have corr (x : ℕ → K) :
      (∀ h ∈ collect (rows l (grid d.1) (grid d.2)), aeval x (P h) = 0) ↔
      form x 0 (grid d.1) * form x 1 (grid d.2) =
        MvPolynomial.map (Int.castRingHom K) (poly l) := by
    refine (he x _).trans ?_
    change ((rows l (grid d.1) (grid d.2)).map (readRow x)).sum = 0 ↔ _
    rw [rows_read,sub_eq_zero,eq_comm]
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨_,_,bound x 0 d.1,bound x 1 d.2,(corr x).mp hx⟩
  · rintro ⟨a,b,ha,hb,hab⟩
    let x := fun i : ℕ => (if i.unpair.1 = 0 then a else b).coeff (key i.unpair.2.unpair)
    refine ⟨x,(corr x).mpr ?_⟩
    rw [spec x 0 d.1 a ha (by intro p; simp [x,idx]),
        spec x 1 d.2 b hb (by intro p; simp [x,idx]),hab]

end PlaneSystem

theorem Conjectures.CenterManuscripts.PlaneFactorSystem : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let L := List ((ℤ × ℕ) × List ℕ); let P := fun l : L => (l.map (fun t => (MvPolynomial.monomial (t.2 : Multiset ℕ).toFinsupp ((t.1.1 : ℚ) / ((t.1.2 : ℚ) + 1)) : MvPolynomial ℕ ℚ))).sum; let K := AlgebraicClosure ℚ; ∃ g : List (ℤ × ℕ × ℕ) → (ℕ × ℕ) → List L, Primrec₂ g ∧ ∀ l d, ((∃ x : ℕ → K, ∀ h ∈ g l d, MvPolynomial.aeval x (P h) = 0) ↔ ∃ a b : MvPolynomial (Fin 2) K, a.totalDegree ≤ d.1 ∧ b.totalDegree ≤ d.2 ∧ a * b = MvPolynomial.map (Int.castRingHom K) (poly l))) := by
  exact PlaneSystem.construct
