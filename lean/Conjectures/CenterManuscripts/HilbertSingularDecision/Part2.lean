import Mathlib
import Conjectures.CenterManuscripts.HilbertSingularDecision.Part1

namespace HilbertSingularDecisionAux

local instance : Primcodable RawPoly := inferInstance

/-! ### Section 5: Geometric reducibility witness (`RedWitness`) -/

abbrev RedWitness :=
  ((((RawPoly × RawPoly) × (RawPoly × RawPoly)) × ℤ) ×
    ((((ℕ × ℕ) × (RawPoly × RawPoly)) × ℤ) ×
     (((ℕ × ℕ) × (RawPoly × RawPoly)) × ℤ)))

def embedT (f : RawPoly) : RawPoly :=
  f.map fun t => (t.1, [t.2.getD 0 0, 0, 0])

def embedXY (l : List (ℤ × ℕ × ℕ)) : RawPoly :=
  l.map fun t => (t.1, [0, t.2.1, t.2.2])

def coeffXY (G : RawPoly) (a b : ℕ) : RawPoly :=
  (G.filter fun t => decide (t.2.getD 1 0 = a ∧ t.2.getD 2 0 = b)).map fun t => (t.1, [t.2.getD 0 0])

def checkRed (l : List (ℤ × ℕ × ℕ)) (w : RedWitness) : Prop :=
  let f := w.1.1.1.1
  let G := w.1.1.1.2
  let H := w.1.1.2.1
  let Q := w.1.1.2.2
  let N := w.1.2
  let a₁ := w.2.1.1.1.1
  let b₁ := w.2.1.1.1.2
  let u₁ := w.2.1.1.2.1
  let v₁ := w.2.1.1.2.2
  let N₁ := w.2.1.2
  let a₂ := w.2.2.1.1.1
  let b₂ := w.2.2.1.1.2
  let u₂ := w.2.2.1.2.1
  let v₂ := w.2.2.1.2.2
  let N₂ := w.2.2.2
  N ≠ 0 ∧ N₁ ≠ 0 ∧ N₂ ≠ 0 ∧ 1 ≤ a₁ + b₁ ∧ 1 ≤ a₂ + b₂ ∧
  (∃ t ∈ f, 1 ≤ t.2.getD 0 0 ∧ mvCoeffAt 1 f t.2 ≠ 0) ∧
  (let D := mvMul 3 G H ++ scalePoly (-N) (embedXY l) ++ scalePoly (-1) (mvMul 3 (embedT f) Q)
   ∀ t ∈ D, mvCoeffAt 3 D t.2 = 0) ∧
  (let D₁ := (-N₁, []) :: (mvMul 1 u₁ (coeffXY G a₁ b₁) ++ mvMul 1 v₁ f)
   ∀ t ∈ D₁, mvCoeffAt 1 D₁ t.2 = 0) ∧
  (let D₂ := (-N₂, []) :: (mvMul 1 u₂ (coeffXY H a₂ b₂) ++ mvMul 1 v₂ f)
   ∀ t ∈ D₂, mvCoeffAt 1 D₂ t.2 = 0)

lemma primrec_embedT : Primrec embedT :=
  Primrec.list_map Primrec.id
    (Primrec.pair (Primrec.fst.comp Primrec.snd)
      (Primrec.list_cons.comp
        ((Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.snd) (Primrec.const 0))
        (Primrec.const [0, 0])))

lemma primrec_embedXY : Primrec embedXY :=
  Primrec.list_map Primrec.id
    (Primrec.pair (Primrec.fst.comp Primrec.snd)
      (Primrec.list_cons.comp (Primrec.const 0)
        (Primrec.list_cons.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
          (Primrec.list_cons.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
            (Primrec.const [])))))

lemma primrec_coeffXY : Primrec (fun x : RawPoly × (ℕ × ℕ) => coeffXY x.1 x.2.1 x.2.2) := by
  have hrel : PrimrecRel (fun (t : ℤ × List ℕ) (ab : ℕ × ℕ) =>
      t.2.getD 1 0 = ab.1 ∧ t.2.getD 2 0 = ab.2) :=
    PrimrecPred.and
      (Primrec.eq.comp
        ((Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.fst) (Primrec.const 1))
        (Primrec.fst.comp Primrec.snd))
      (Primrec.eq.comp
        ((Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.fst) (Primrec.const 2))
        (Primrec.snd.comp Primrec.snd))
  have hfilt : Primrec (fun x : RawPoly × (ℕ × ℕ) =>
      x.1.filter fun t => decide (t.2.getD 1 0 = x.2.1 ∧ t.2.getD 2 0 = x.2.2)) :=
    (PrimrecRel.listFilter hrel).comp Primrec.fst Primrec.snd
  exact Primrec.list_map hfilt
    (Primrec.pair (Primrec.fst.comp Primrec.snd)
      (Primrec.list_cons.comp
        ((Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.snd) (Primrec.const 0))
        (Primrec.const [])))

lemma primrec_checkRed : PrimrecRel checkRed := by
  let hf : Primrec (fun x : List (ℤ × ℕ × ℕ) × RedWitness => x.2.1.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))
  let hG : Primrec (fun x : List (ℤ × ℕ × ℕ) × RedWitness => x.2.1.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))
  let hH : Primrec (fun x : List (ℤ × ℕ × ℕ) × RedWitness => x.2.1.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))
  let hQ : Primrec (fun x : List (ℤ × ℕ × ℕ) × RedWitness => x.2.1.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))
  let hN : Primrec (fun x : List (ℤ × ℕ × ℕ) × RedWitness => x.2.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  let ha1b1 : Primrec (fun x : List (ℤ × ℕ × ℕ) × RedWitness => x.2.2.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
  let hu1 : Primrec (fun x : List (ℤ × ℕ × ℕ) × RedWitness => x.2.2.1.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))
  let hv1 : Primrec (fun x : List (ℤ × ℕ × ℕ) × RedWitness => x.2.2.1.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))
  let hN1 : Primrec (fun x : List (ℤ × ℕ × ℕ) × RedWitness => x.2.2.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
  let ha2b2 : Primrec (fun x : List (ℤ × ℕ × ℕ) × RedWitness => x.2.2.2.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  let hu2 : Primrec (fun x : List (ℤ × ℕ × ℕ) × RedWitness => x.2.2.2.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
  let hv2 : Primrec (fun x : List (ℤ × ℕ × ℕ) × RedWitness => x.2.2.2.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
  let hN2 : Primrec (fun x : List (ℤ × ℕ × ℕ) × RedWitness => x.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hdeg_f_rel : PrimrecRel (fun (t : ℤ × List ℕ) (f : RawPoly) =>
      1 ≤ t.2.getD 0 0 ∧ mvCoeffAt 1 f t.2 ≠ 0) :=
    PrimrecPred.and
      (Primrec.nat_le.comp (Primrec.const 1)
        ((Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.fst) (Primrec.const 0)))
      (PrimrecPred.not
        (Primrec.eq.comp
          (primrec_mvCoeffAt.comp
            (Primrec.pair (Primrec.const 1)
              (Primrec.pair Primrec.snd (Primrec.snd.comp Primrec.fst))))
          (Primrec.const (0 : ℤ))))
  have hD : Primrec (fun x : List (ℤ × ℕ × ℕ) × RedWitness =>
      mvMul 3 x.2.1.1.1.2 x.2.1.1.2.1 ++ scalePoly (-x.2.1.2) (embedXY x.1) ++
        scalePoly (-1) (mvMul 3 (embedT x.2.1.1.1.1) x.2.1.1.2.2)) :=
    Primrec.list_append.comp
      (Primrec.list_append.comp
        (primrec_mvMul.comp (Primrec.pair (Primrec.const 3) (Primrec.pair hG hH)))
        (primrec_scalePoly.comp (primrec_int_neg.comp hN) (primrec_embedXY.comp Primrec.fst)))
      (primrec_scalePoly.comp (Primrec.const (-1 : ℤ))
        (primrec_mvMul.comp (Primrec.pair (Primrec.const 3)
          (Primrec.pair (primrec_embedT.comp hf) hQ))))
  have hD1 : Primrec (fun x : List (ℤ × ℕ × ℕ) × RedWitness =>
      (-x.2.2.1.2, []) ::
        (mvMul 1 x.2.2.1.1.2.1 (coeffXY x.2.1.1.1.2 x.2.2.1.1.1.1 x.2.2.1.1.1.2) ++
          mvMul 1 x.2.2.1.1.2.2 x.2.1.1.1.1)) :=
    Primrec.list_cons.comp
      (Primrec.pair (primrec_int_neg.comp hN1) (Primrec.const []))
      (Primrec.list_append.comp
        (primrec_mvMul.comp (Primrec.pair (Primrec.const 1)
          (Primrec.pair hu1 (primrec_coeffXY.comp (Primrec.pair hG ha1b1)))))
        (primrec_mvMul.comp (Primrec.pair (Primrec.const 1) (Primrec.pair hv1 hf))))
  have hD2 : Primrec (fun x : List (ℤ × ℕ × ℕ) × RedWitness =>
      (-x.2.2.2.2, []) ::
        (mvMul 1 x.2.2.2.1.2.1 (coeffXY x.2.1.1.2.1 x.2.2.2.1.1.1 x.2.2.2.1.1.2) ++
          mvMul 1 x.2.2.2.1.2.2 x.2.1.1.1.1)) :=
    Primrec.list_cons.comp
      (Primrec.pair (primrec_int_neg.comp hN2) (Primrec.const []))
      (Primrec.list_append.comp
        (primrec_mvMul.comp (Primrec.pair (Primrec.const 1)
          (Primrec.pair hu2 (primrec_coeffXY.comp (Primrec.pair hH ha2b2)))))
        (primrec_mvMul.comp (Primrec.pair (Primrec.const 1) (Primrec.pair hv2 hf))))
  refine PrimrecPred.and (PrimrecPred.not (Primrec.eq.comp hN (Primrec.const (0 : ℤ)))) ?_
  refine PrimrecPred.and (PrimrecPred.not (Primrec.eq.comp hN1 (Primrec.const (0 : ℤ)))) ?_
  refine PrimrecPred.and (PrimrecPred.not (Primrec.eq.comp hN2 (Primrec.const (0 : ℤ)))) ?_
  refine PrimrecPred.and
    (Primrec.nat_le.comp (Primrec.const 1)
      (Primrec.nat_add.comp (Primrec.fst.comp ha1b1) (Primrec.snd.comp ha1b1))) ?_
  refine PrimrecPred.and
    (Primrec.nat_le.comp (Primrec.const 1)
      (Primrec.nat_add.comp (Primrec.fst.comp ha2b2) (Primrec.snd.comp ha2b2))) ?_
  refine PrimrecPred.and ((PrimrecRel.exists_mem_list hdeg_f_rel).comp hf hf) ?_
  refine PrimrecPred.and (primrec_mvIsZero.comp (Primrec.const 3) hD) ?_
  refine PrimrecPred.and (primrec_mvIsZero.comp (Primrec.const 1) hD1) ?_
  exact primrec_mvIsZero.comp (Primrec.const 1) hD2

noncomputable def eval1 (α : AlgebraicClosure ℚ) :
    MvPolynomial (Fin 1) ℤ →+* AlgebraicClosure ℚ :=
  MvPolynomial.eval₂Hom (Int.castRingHom (AlgebraicClosure ℚ)) ![α]

noncomputable def evalT (α : AlgebraicClosure ℚ) :
    MvPolynomial (Fin 3) ℤ →+* MvPolynomial (Fin 2) (AlgebraicClosure ℚ) :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp (Int.castRingHom (AlgebraicClosure ℚ)))
    ![MvPolynomial.C α, MvPolynomial.X 0, MvPolynomial.X 1]

noncomputable def mv1ToPoly : MvPolynomial (Fin 1) ℤ →+* Polynomial ℤ :=
  MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X]

lemma mv1ToPoly_monomial (c : ℤ) (k : ℕ) :
    mv1ToPoly (MvPolynomial.monomial (Finsupp.single 0 k) c) = Polynomial.monomial k c := by
  simp only [mv1ToPoly, MvPolynomial.eval₂Hom_monomial, Finsupp.prod_single_index, pow_zero,
    Matrix.cons_val_zero, Polynomial.C_mul_X_pow_eq_monomial]

lemma mv1ToPoly_coeff (p : MvPolynomial (Fin 1) ℤ) (k : ℕ) :
    (mv1ToPoly p).coeff k = p.coeff (Finsupp.single 0 k) := by
  conv_lhs => rw [p.as_sum]
  simp only [map_sum, poly_finset_sum_coeff]
  have h1 : ∀ m : Fin 1 →₀ ℕ, m = Finsupp.single 0 (m 0) := fun m =>
    Finsupp.ext fun i => by fin_cases i; simp
  have hterm : ∀ m ∈ p.support,
      (mv1ToPoly (MvPolynomial.monomial m (p.coeff m))).coeff k =
        if m 0 = k then p.coeff m else 0 := fun m _ => by
    rw [show MvPolynomial.monomial m (p.coeff m) =
        MvPolynomial.monomial (Finsupp.single 0 (m 0)) (p.coeff m) by rw [← h1 m],
      mv1ToPoly_monomial, Polynomial.coeff_monomial, Finsupp.single_apply]
  rw [Finset.sum_congr rfl hterm]
  by_cases hk : Finsupp.single (0 : Fin 1) k ∈ p.support
  · rw [Finset.sum_eq_single (Finsupp.single 0 k)]
    · simp
    · intro m _ hne
      rw [ite_eq_right]
      intro h0
      exact absurd (by rw [h1 m, h0]) hne
    · intro h; exact absurd hk h
  · rw [Finset.sum_eq_zero]
    · exact (MvPolynomial.notMem_support_iff.mp hk).symm
    · intro m hm
      rw [ite_eq_right]
      intro h0
      exact absurd (by rw [← h0, ← h1 m]; exact hm) hk

lemma eval1_eq_aeval_mv1ToPoly (α : AlgebraicClosure ℚ) (p : MvPolynomial (Fin 1) ℤ) :
    eval1 α p = Polynomial.aeval α (mv1ToPoly p) := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    simp [eval1, mv1ToPoly]
  | add a b ha hb =>
    simp [map_add, ha, hb]
  | mul_X a i ha =>
    fin_cases i
    rw [map_mul, map_mul, map_mul, ha]
    simp [eval1, mv1ToPoly]

lemma evalT_embedT (α : AlgebraicClosure ℚ) (f : RawPoly) :
    evalT α (mvPoly 3 (embedT f)) = MvPolynomial.C (eval1 α (mvPoly 1 f)) := by
  induction f with
  | nil => simp [embedT, mvPoly]
  | cons t f ih =>
    simp only [embedT, List.map_cons, mvPoly_cons, map_add, ih]
    congr 1
    simp only [evalT, eval1, MvPolynomial.eval₂Hom_monomial]
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_one]
    simp [monomToFinsupp_apply]

lemma evalT_embedXY (α : AlgebraicClosure ℚ) (l : List (ℤ × ℕ × ℕ)) :
    evalT α (mvPoly 3 (embedXY l)) = MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l) := by
  induction l with
  | nil => simp [embedXY, mvPoly, poly]
  | cons t l ih =>
    simp only [embedXY, List.map_cons, mvPoly_cons, poly, List.sum_cons, map_add] at ih ⊢
    rw [ih]
    congr 1
    simp only [evalT, MvPolynomial.eval₂Hom_monomial, map_mul, map_pow, MvPolynomial.map_C,
      MvPolynomial.map_X]
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
    simp [monomToFinsupp_apply, mul_assoc]

lemma coeff_evalT_eq_eval1_coeffXY (α : AlgebraicClosure ℚ) (G : RawPoly) (a b : ℕ) :
    (evalT α (mvPoly 3 G)).coeff (Finsupp.single 0 a + Finsupp.single 1 b) =
      eval1 α (mvPoly 1 (coeffXY G a b)) := by
  induction G with
  | nil => simp [coeffXY, mvPoly]
  | cons t G ih =>
    have hmon : evalT α (MvPolynomial.monomial (monomToFinsupp 3 t.2) t.1) =
        MvPolynomial.monomial (Finsupp.single 0 (t.2.getD 1 0) + Finsupp.single 1 (t.2.getD 2 0))
          ((t.1 : AlgebraicClosure ℚ) * α ^ (t.2.getD 0 0)) := by
      simp only [evalT, MvPolynomial.eval₂Hom_monomial]
      rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, monomToFinsupp_apply, Fin.val_zero, Fin.val_one,
        Fin.val_two, RingHom.comp_apply, Int.coe_castRingHom]
      rw [← map_pow, ← mul_assoc, ← mul_assoc, ← map_mul, MvPolynomial.C_apply,
        MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial,
        zero_add, mul_one, mul_one]
    rw [mvPoly_cons, (evalT α).map_add]
    have hadd : (evalT α (MvPolynomial.monomial (monomToFinsupp 3 t.2) t.1) +
        evalT α (mvPoly 3 G)).coeff (Finsupp.single 0 a + Finsupp.single 1 b) =
        (evalT α (MvPolynomial.monomial (monomToFinsupp 3 t.2) t.1)).coeff
          (Finsupp.single 0 a + Finsupp.single 1 b) +
        (evalT α (mvPoly 3 G)).coeff (Finsupp.single 0 a + Finsupp.single 1 b) := by
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    rw [hadd, hmon, MvPolynomial.coeff_monomial, ih]
    unfold coeffXY
    rw [List.filter_cons]
    by_cases hcond : t.2.getD 1 0 = a ∧ t.2.getD 2 0 = b
    · have hmeq : Finsupp.single (0 : Fin 2) (t.2.getD 1 0) +
          Finsupp.single (1 : Fin 2) (t.2.getD 2 0) =
          Finsupp.single 0 a + Finsupp.single 1 b :=
        (single0_add_single1_eq_iff _ _ _ _).mpr hcond
      simp only [hcond, and_self, decide_true, ↓reduceIte, List.map_cons, mvPoly_cons, map_add, hmeq]
      congr 1
      simp only [eval1, MvPolynomial.eval₂Hom_monomial,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_one,
        monomToFinsupp_apply, List.getD_cons_zero, Matrix.cons_val_zero, Int.coe_castRingHom]
      simp
    · have hmne : Finsupp.single (0 : Fin 2) (t.2.getD 1 0) +
          Finsupp.single (1 : Fin 2) (t.2.getD 2 0) ≠
          Finsupp.single 0 a + Finsupp.single 1 b := fun h =>
        hcond ((single0_add_single1_eq_iff _ _ _ _).mp h)
      simp only [hcond, hmne, decide_false, ↓reduceIte, zero_add]
      rfl

lemma isUnit_iff_deg_zero_field {F : Type} [Field F] {f : MvPolynomial (Fin 2) F}
    (hf : f ≠ 0) : IsUnit f ↔ f.totalDegree = 0 := by
  rw [MvPolynomial.isUnit_iff_totalDegree_of_isReduced]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  have hC : f = MvPolynomial.C (f.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h
  refine isUnit_iff_ne_zero.mpr fun h0 => hf ?_
  rw [hC, h0, map_zero]

lemma checkRed_sound {l : List (ℤ × ℕ × ℕ)} {w : RedWitness} (hw : checkRed l w) :
    ¬ Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)) := by
  obtain ⟨hN, hN₁, hN₂, hab₁, hab₂, ⟨tf, htf, htf_deg, htf_ne⟩, hD0, hD10, hD20⟩ := hw
  set f := w.1.1.1.1
  set G := w.1.1.1.2
  set H := w.1.1.2.1
  set Q := w.1.1.2.2
  set N := w.1.2
  set a₁ := w.2.1.1.1.1
  set b₁ := w.2.1.1.1.2
  set u₁ := w.2.1.1.2.1
  set v₁ := w.2.1.1.2.2
  set N₁ := w.2.1.2
  set a₂ := w.2.2.1.1.1
  set b₂ := w.2.2.1.1.2
  set u₂ := w.2.2.1.2.1
  set v₂ := w.2.2.1.2.2
  set N₂ := w.2.2.2
  let K := AlgebraicClosure ℚ
  let fK : Polynomial K := Polynomial.map (Int.castRingHom K) (mv1ToPoly (mvPoly 1 f))
  have hfK_deg : fK.degree ≠ 0 := by
    have hcoeff_ne : fK.coeff (tf.2.getD 0 0) ≠ 0 := by
      rw [Polynomial.coeff_map, mv1ToPoly_coeff]
      have hm_eq : Finsupp.single (0 : Fin 1) (tf.2.getD 0 0) = monomToFinsupp 1 tf.2 :=
        Finsupp.ext fun i => by fin_cases i; simp [monomToFinsupp_apply]
      rw [hm_eq, ← mvCoeffAt_eq]
      exact Int.cast_ne_zero.mpr htf_ne
    have hle : (tf.2.getD 0 0 : WithBot ℕ) ≤ fK.degree := Polynomial.le_degree_of_ne_zero hcoeff_ne
    intro h0
    rw [h0] at hle
    have : tf.2.getD 0 0 ≤ 0 := WithBot.coe_le_coe.mp hle
    omega
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root fK hfK_deg
  have hf_zero : eval1 α (mvPoly 1 f) = 0 := by
    rw [eval1_eq_aeval_mv1ToPoly, Polynomial.aeval_def]
    have hring : algebraMap ℤ K = Int.castRingHom K := RingHom.ext_int _ _
    rw [hring]
    simpa [fK, Polynomial.IsRoot, Polynomial.eval_map] using hα
  have hD_eq : mvPoly 3 (mvMul 3 G H ++ scalePoly (-N) (embedXY l) ++
      scalePoly (-1) (mvMul 3 (embedT f) Q)) = 0 :=
    (mvPoly_eq_zero_iff 3 _).mpr hD0
  have hGH : evalT α (mvPoly 3 G) * evalT α (mvPoly 3 H) =
      MvPolynomial.C (N : K) * MvPolynomial.map (Int.castRingHom K) (poly l) := by
    have h1 := congrArg (evalT α) hD_eq
    simp only [mvPoly_append, mvPoly_mvMul, mvPoly_scalePoly, map_add, map_mul, map_zero,
      evalT_embedXY, evalT_embedT, hf_zero, zero_mul, add_zero] at h1
    have hC : ∀ c : ℤ, evalT α (MvPolynomial.C c) = MvPolynomial.C (c : K) := fun c => by
      simp [evalT]
    rw [hC (-N), hC (-1), Int.cast_neg, map_neg] at h1
    have h2 : evalT α (mvPoly 3 G) * evalT α (mvPoly 3 H) +
        -(MvPolynomial.C (N : K) * MvPolynomial.map (Int.castRingHom K) (poly l)) = 0 := by
      simpa using h1
    exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using h2)
  have hG_coeff_ne : (evalT α (mvPoly 3 G)).coeff (Finsupp.single 0 a₁ + Finsupp.single 1 b₁) ≠ 0 := by
    have hD1_eq : mvPoly 1 ((-N₁, []) :: (mvMul 1 u₁ (coeffXY G a₁ b₁) ++ mvMul 1 v₁ f)) = 0 :=
      (mvPoly_eq_zero_iff 1 _).mpr hD10
    have h1 := congrArg (eval1 α) hD1_eq
    rw [mvPoly_cons, mvPoly_append, mvPoly_mvMul, mvPoly_mvMul, monomToFinsupp_nil,
      ← MvPolynomial.C_apply] at h1
    simp only [map_add, map_mul, map_zero, hf_zero, mul_zero, add_zero] at h1
    have hC1 : eval1 α (MvPolynomial.C (-N₁)) = -(N₁ : K) := by
      rw [eval1, MvPolynomial.eval₂Hom_C]; simp
    rw [hC1, ← coeff_evalT_eq_eval1_coeffXY] at h1
    intro h0
    rw [h0, mul_zero, add_zero] at h1
    exact Int.cast_ne_zero.mpr hN₁ (neg_eq_zero.mp h1)
  have hH_coeff_ne : (evalT α (mvPoly 3 H)).coeff (Finsupp.single 0 a₂ + Finsupp.single 1 b₂) ≠ 0 := by
    have hD2_eq : mvPoly 1 ((-N₂, []) :: (mvMul 1 u₂ (coeffXY H a₂ b₂) ++ mvMul 1 v₂ f)) = 0 :=
      (mvPoly_eq_zero_iff 1 _).mpr hD20
    have h1 := congrArg (eval1 α) hD2_eq
    rw [mvPoly_cons, mvPoly_append, mvPoly_mvMul, mvPoly_mvMul, monomToFinsupp_nil,
      ← MvPolynomial.C_apply] at h1
    simp only [map_add, map_mul, map_zero, hf_zero, mul_zero, add_zero] at h1
    have hC2 : eval1 α (MvPolynomial.C (-N₂)) = -(N₂ : K) := by
      rw [eval1, MvPolynomial.eval₂Hom_C]; simp
    rw [hC2, ← coeff_evalT_eq_eval1_coeffXY] at h1
    intro h0
    rw [h0, mul_zero, add_zero] at h1
    exact Int.cast_ne_zero.mpr hN₂ (neg_eq_zero.mp h1)
  have hN_ne_K : (N : K) ≠ 0 := Int.cast_ne_zero.mpr hN
  let gK : MvPolynomial (Fin 2) K := MvPolynomial.C (N : K)⁻¹ * evalT α (mvPoly 3 G)
  let hK : MvPolynomial (Fin 2) K := evalT α (mvPoly 3 H)
  have hP_eq : MvPolynomial.map (Int.castRingHom K) (poly l) = gK * hK := by
    dsimp only [gK, hK]
    rw [mul_assoc, hGH, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hN_ne_K, map_one, one_mul]
  have hgK_nu : ¬ IsUnit gK := by
    have hg0 : gK ≠ 0 := fun h0 => by
      have hc := congrArg (fun p : MvPolynomial (Fin 2) K =>
        p.coeff (Finsupp.single 0 a₁ + Finsupp.single 1 b₁)) h0
      simp only [gK, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_zero] at hc
      exact mul_ne_zero (inv_ne_zero hN_ne_K) hG_coeff_ne hc
    rw [isUnit_iff_deg_zero_field hg0]
    have hmem : Finsupp.single (0 : Fin 2) a₁ + Finsupp.single (1 : Fin 2) b₁ ∈ gK.support := by
      rw [MvPolynomial.mem_support_iff]
      simp only [gK, MvPolynomial.coeff_C_mul]
      exact mul_ne_zero (inv_ne_zero hN_ne_K) hG_coeff_ne
    have hle := MvPolynomial.le_totalDegree hmem
    simp only [fin2_finsupp_sum, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add] at hle
    omega
  have hhK_nu : ¬ IsUnit hK := by
    have hh0 : hK ≠ 0 := fun h0 => by
      have hc := congrArg (fun p : MvPolynomial (Fin 2) K =>
        p.coeff (Finsupp.single 0 a₂ + Finsupp.single 1 b₂)) h0
      simp only [hK, MvPolynomial.coeff_zero] at hc
      exact hH_coeff_ne hc
    rw [isUnit_iff_deg_zero_field hh0]
    have hmem : Finsupp.single (0 : Fin 2) a₂ + Finsupp.single (1 : Fin 2) b₂ ∈ hK.support :=
      MvPolynomial.mem_support_iff.mpr hH_coeff_ne
    have hle := MvPolynomial.le_totalDegree hmem
    simp only [fin2_finsupp_sum, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add] at hle
    omega
  intro hirr
  rcases hirr.isUnit_or_isUnit hP_eq with h | h
  · exact hgK_nu h
  · exact hhK_nu h

noncomputable def polyToMv1 (p : Polynomial ℤ) : MvPolynomial (Fin 1) ℤ :=
  ∑ k ∈ p.support, MvPolynomial.monomial (Finsupp.single 0 k) (p.coeff k)

lemma mv1ToPoly_polyToMv1 (p : Polynomial ℤ) : mv1ToPoly (polyToMv1 p) = p := by
  simp only [polyToMv1, map_sum, mv1ToPoly_monomial]
  exact (Polynomial.as_sum_support p).symm

lemma eval1_polyToMv1 (α : AlgebraicClosure ℚ) (p : Polynomial ℤ) :
    eval1 α (polyToMv1 p) = Polynomial.aeval α p := by
  rw [eval1_eq_aeval_mv1ToPoly, mv1ToPoly_polyToMv1]

noncomputable def liftPoly3 (a b : ℕ) (p : Polynomial ℤ) : MvPolynomial (Fin 3) ℤ :=
  ∑ k ∈ p.support,
    MvPolynomial.monomial
      (Finsupp.single 0 k + Finsupp.single 1 a + Finsupp.single 2 b) (p.coeff k)

lemma evalT_liftPoly3 (α : AlgebraicClosure ℚ) (a b : ℕ) (p : Polynomial ℤ) :
    evalT α (liftPoly3 a b p) =
      MvPolynomial.monomial (Finsupp.single 0 a + Finsupp.single 1 b) (Polynomial.aeval α p) := by
  simp only [liftPoly3, map_sum]
  conv_rhs => rw [Polynomial.as_sum_support p, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [evalT, MvPolynomial.eval₂Hom_monomial, Polynomial.aeval_monomial,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
  simp only [Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2),
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2),
    Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0),
    Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1), add_zero,
    zero_add, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, RingHom.comp_apply, Int.coe_castRingHom,
    Algebra.smul_def, eq_intCast]
  change MvPolynomial.C (p.coeff k : AlgebraicClosure ℚ) *
      (MvPolynomial.C α ^ k * MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b) = _
  rw [← map_pow, ← mul_assoc, ← mul_assoc, ← map_mul, MvPolynomial.C_apply,
    MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial,
    zero_add, mul_one, mul_one]

lemma checkRed_complete {l : List (ℤ × ℕ × ℕ)}
    (hpQ : Irreducible (MvPolynomial.map (Int.castRingHom ℚ) (poly l)))
    (hP_not_irred : ¬ Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l))) :
    ∃ w : RedWitness, checkRed l w := by
  classical
  let K := AlgebraicClosure ℚ
  let P : MvPolynomial (Fin 2) K := MvPolynomial.map (Int.castRingHom K) (poly l)
  have hι : Function.Injective (algebraMap ℚ K) := RingHom.injective _
  have hP_eq_map : P = MvPolynomial.map (algebraMap ℚ K) (MvPolynomial.map (Int.castRingHom ℚ) (poly l)) := by
    rw [MvPolynomial.map_map]
    rfl
  have hP0 : P ≠ 0 := by
    rw [hP_eq_map]
    intro h0
    apply hpQ.ne_zero
    ext m
    apply hι
    have := congrArg (fun f : MvPolynomial (Fin 2) K => f.coeff m) h0
    simpa [MvPolynomial.coeff_map] using this
  have hP_nu : ¬ IsUnit P := by
    rw [isUnit_iff_deg_zero_field hP0]
    intro h0
    apply hpQ.not_isUnit
    rw [isUnit_iff_deg_zero_field hpQ.ne_zero]
    rw [hP_eq_map] at h0
    have hdeg : (MvPolynomial.map (algebraMap ℚ K) (MvPolynomial.map (Int.castRingHom ℚ) (poly l))).totalDegree =
        (MvPolynomial.map (Int.castRingHom ℚ) (poly l)).totalDegree := by
      unfold MvPolynomial.totalDegree
      congr 1; ext m
      simp [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]
    omega
  have hfactor : ∃ g₀ h₀ : MvPolynomial (Fin 2) K, P = g₀ * h₀ ∧ ¬ IsUnit g₀ ∧ ¬ IsUnit h₀ := by
    by_contra h
    push Not at h
    apply hP_not_irred
    refine ⟨hP_nu, fun a b hab => ?_⟩
    by_contra h'
    push Not at h'
    exact h'.2 (h a b hab h'.1)
  obtain ⟨g₀, h₀, hP_gh, hg₀_nu, hh₀_nu⟩ := hfactor
  have hg₀0 : g₀ ≠ 0 := fun h0 => hP0 (by rw [hP_gh, h0, zero_mul])
  have hh₀0 : h₀ ≠ 0 := fun h0 => hP0 (by rw [hP_gh, h0, mul_zero])
  have hg₀_deg : 0 < g₀.totalDegree :=
    Nat.pos_of_ne_zero fun h0 => hg₀_nu ((isUnit_iff_deg_zero_field hg₀0).mpr h0)
  have hh₀_deg : 0 < h₀.totalDegree :=
    Nat.pos_of_ne_zero fun h0 => hh₀_nu ((isUnit_iff_deg_zero_field hh₀0).mpr h0)
  have hex_m1 : ∃ m₁ ∈ g₀.support, 1 ≤ m₁ 0 + m₁ 1 := by
    by_contra h
    push Not at h
    have h0 : g₀.totalDegree = 0 := by
      refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm => ?_)
      rw [fin2_finsupp_sum]
      have := h m hm
      omega
    omega
  have hex_m2 : ∃ m₂ ∈ h₀.support, 1 ≤ m₂ 0 + m₂ 1 := by
    by_contra h
    push Not at h
    have h0 : h₀.totalDegree = 0 := by
      refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm => ?_)
      rw [fin2_finsupp_sum]
      have := h m hm
      omega
    omega
  obtain ⟨m₁, hm₁_supp, hm₁_deg⟩ := hex_m1
  obtain ⟨m₂, hm₂_supp, hm₂_deg⟩ := hex_m2
  let S : Finset K := g₀.support.image g₀.coeff ∪ h₀.support.image h₀.coeff
  let E : IntermediateField ℚ K := IntermediateField.adjoin ℚ (S : Set K)
  have hE_fin : FiniteDimensional ℚ E :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  obtain ⟨αE, hαE⟩ := Field.exists_primitive_element ℚ E
  let α : K := αE.1
  have hα_int : IsIntegral ℚ α := (Algebra.IsAlgebraic.isAlgebraic α).isIntegral
  have hmem_range : ∀ c ∈ S, ∃ r : Polynomial ℚ, Polynomial.aeval α r = c := by
    intro c hc
    have hcE : c ∈ E := IntermediateField.subset_adjoin ℚ (S : Set K) (Finset.mem_coe.mpr hc)
    have hc_adjoin : (⟨c, hcE⟩ : E) ∈ IntermediateField.adjoin ℚ ({αE} : Set E) := by
      change (⟨c, hcE⟩ : E) ∈ IntermediateField.adjoin ℚ ({αE} : Set E)
      rw [hαE]; trivial
    have hc_alg : (⟨c, hcE⟩ : E) ∈ Algebra.adjoin ℚ ({αE} : Set E) := by
      have heq := IntermediateField.adjoin_toSubalgebra_of_isAlgebraic (F := ℚ) (E := E)
        (S := {αE}) (fun x _ => Algebra.IsAlgebraic.isAlgebraic x)
      change (⟨c, hcE⟩ : E) ∈ (IntermediateField.adjoin ℚ ({αE} : Set E)).toSubalgebra at hc_adjoin
      rwa [heq] at hc_adjoin
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hc_alg
    obtain ⟨r, hr⟩ := hc_alg
    refine ⟨r, ?_⟩
    have hval := congrArg Subtype.val hr
    have haeval : (Polynomial.aeval αE r : E).1 = Polynomial.aeval α r := by
      simp [α]
    exact haeval.symm.trans hval
  have haeval_mapZ : ∀ r : Polynomial ℤ,
      Polynomial.aeval α (Polynomial.map (Int.castRingHom ℚ) r) = Polynomial.aeval α r := fun r => by
    have hring : Int.castRingHom ℚ = algebraMap ℤ ℚ := RingHom.ext_int _ _
    rw [hring, Polynomial.aeval_map_algebraMap]
  let fQ : Polynomial ℚ := minpoly ℚ α
  have hfQ_irr : Irreducible fQ := minpoly.irreducible hα_int
  have hfQ_deg : 1 ≤ fQ.natDegree := minpoly.natDegree_pos hα_int
  have hfQ_aeval : Polynomial.aeval α fQ = 0 := minpoly.aeval ℚ α
  obtain ⟨Df, fZ, hDf_pos, hfZ_map⟩ := clear_denom_poly fQ
  have hfZ_aeval : Polynomial.aeval α fZ = 0 := by
    rw [← haeval_mapZ fZ, hfZ_map, map_mul, hfQ_aeval, mul_zero]
  have hfZ_deg : 1 ≤ fZ.natDegree := by
    have hdeg_eq : (Polynomial.map (Int.castRingHom ℚ) fZ).natDegree = fQ.natDegree := by
      rw [hfZ_map, Polynomial.natDegree_C_mul (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hDf_pos))]
    have hdeg_le : (Polynomial.map (Int.castRingHom ℚ) fZ).natDegree ≤ fZ.natDegree :=
      Polynomial.natDegree_map_le
    omega
  have hg_poly : ∀ m : Fin 2 →₀ ℕ, ∃ (D : ℕ) (rZ : Polynomial ℤ),
      0 < D ∧ Polynomial.aeval α rZ = (D : K) * g₀.coeff m := by
    intro m
    by_cases hm : m ∈ g₀.support
    · obtain ⟨rQ, hrQ⟩ := hmem_range (g₀.coeff m)
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hm))
      obtain ⟨D, rZ, hD, hrZ⟩ := clear_denom_poly rQ
      refine ⟨D, rZ, hD, ?_⟩
      rw [← haeval_mapZ rZ, hrZ, map_mul, Polynomial.aeval_C, hrQ]
      simp
    · refine ⟨1, 0, Nat.one_pos, ?_⟩
      rw [MvPolynomial.notMem_support_iff.mp hm, mul_zero, map_zero]
  have hh_poly : ∀ m : Fin 2 →₀ ℕ, ∃ (D : ℕ) (rZ : Polynomial ℤ),
      0 < D ∧ Polynomial.aeval α rZ = (D : K) * h₀.coeff m := by
    intro m
    by_cases hm : m ∈ h₀.support
    · obtain ⟨rQ, hrQ⟩ := hmem_range (h₀.coeff m)
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hm))
      obtain ⟨D, rZ, hD, hrZ⟩ := clear_denom_poly rQ
      refine ⟨D, rZ, hD, ?_⟩
      rw [← haeval_mapZ rZ, hrZ, map_mul, Polynomial.aeval_C, hrQ]
      simp
    · refine ⟨1, 0, Nat.one_pos, ?_⟩
      rw [MvPolynomial.notMem_support_iff.mp hm, mul_zero, map_zero]
  let Dg : ℕ := (∏ m ∈ g₀.support, (hg_poly m).choose) * (∏ m ∈ h₀.support, (hh_poly m).choose)
  have hDg_pos : 0 < Dg :=
    Nat.mul_pos (Finset.prod_pos fun m _ => (hg_poly m).choose_spec.choose_spec.1)
      (Finset.prod_pos fun m _ => (hh_poly m).choose_spec.choose_spec.1)
  let G_mv : MvPolynomial (Fin 3) ℤ :=
    ∑ m ∈ g₀.support,
      liftPoly3 (m 0) (m 1)
        (Polynomial.C (Int.ofNat (Dg / (hg_poly m).choose)) * (hg_poly m).choose_spec.choose)
  let H_mv : MvPolynomial (Fin 3) ℤ :=
    ∑ m ∈ h₀.support,
      liftPoly3 (m 0) (m 1)
        (Polynomial.C (Int.ofNat (Dg / (hh_poly m).choose)) * (hh_poly m).choose_spec.choose)
  have hG_eval : evalT α G_mv = MvPolynomial.C (Dg : K) * g₀ := by
    simp only [G_mv, map_sum, evalT_liftPoly3]
    conv_rhs => rw [g₀.as_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [map_mul, Polynomial.aeval_C, (hg_poly m).choose_spec.choose_spec.2,
      ← fin2_finsupp_eq, MvPolynomial.C_apply, MvPolynomial.monomial_mul_monomial, zero_add]
    congr 1
    have hdvd : (hg_poly m).choose ∣ Dg :=
      dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ hm) _
    have hD_eq : (Dg : K) = ((Dg / (hg_poly m).choose : ℕ) : K) * ((hg_poly m).choose : K) := by
      exact_mod_cast (Nat.div_mul_cancel hdvd).symm
    rw [Int.ofNat_eq_natCast, eq_intCast, Int.cast_natCast, hD_eq, mul_assoc]
  have hH_eval : evalT α H_mv = MvPolynomial.C (Dg : K) * h₀ := by
    simp only [H_mv, map_sum, evalT_liftPoly3]
    conv_rhs => rw [h₀.as_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [map_mul, Polynomial.aeval_C, (hh_poly m).choose_spec.choose_spec.2,
      ← fin2_finsupp_eq, MvPolynomial.C_apply, MvPolynomial.monomial_mul_monomial, zero_add]
    congr 1
    have hdvd : (hh_poly m).choose ∣ Dg :=
      dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hm) _
    have hD_eq : (Dg : K) = ((Dg / (hh_poly m).choose : ℕ) : K) * ((hh_poly m).choose : K) := by
      exact_mod_cast (Nat.div_mul_cancel hdvd).symm
    rw [Int.ofNat_eq_natCast, eq_intCast, Int.cast_natCast, hD_eq, mul_assoc]
  let G_raw : RawPoly := toRawPoly 3 G_mv
  let H_raw : RawPoly := toRawPoly 3 H_mv
  let f_raw : RawPoly := toRawPoly 1 (polyToMv1 fZ)
  have hG_raw : mvPoly 3 G_raw = G_mv := mvPoly_toRawPoly 3 G_mv
  have hH_raw : mvPoly 3 H_raw = H_mv := mvPoly_toRawPoly 3 H_mv
  have hf_raw : mvPoly 1 f_raw = polyToMv1 fZ := mvPoly_toRawPoly 1 (polyToMv1 fZ)
  -- Helper: any Z[T] polynomial vanishing at α is divisible by fZ up to a positive integer multiple
  have hdiv_fZ : ∀ r : Polynomial ℤ, Polynomial.aeval α r = 0 →
      ∃ (M : ℕ) (qZ : Polynomial ℤ), 0 < M ∧ Polynomial.C (M : ℤ) * r = fZ * qZ := by
    intro r hr
    have hrQ : Polynomial.aeval α (Polynomial.map (Int.castRingHom ℚ) r) = 0 := by
      rw [haeval_mapZ]
      exact hr
    have hdvdQ : fQ ∣ Polynomial.map (Int.castRingHom ℚ) r := minpoly.dvd ℚ α hrQ
    obtain ⟨qQ, hqQ⟩ := hdvdQ
    obtain ⟨Dq, qZ, hDq_pos, hqZ⟩ := clear_denom_poly qQ
    refine ⟨Df * Dq, qZ, Nat.mul_pos hDf_pos hDq_pos, ?_⟩
    apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, hfZ_map, hqZ]
    simp only [Int.coe_castRingHom, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
    calc Polynomial.C ((Df : ℚ) * (Dq : ℚ)) * Polynomial.map (Int.castRingHom ℚ) r
        = Polynomial.C (Df : ℚ) * Polynomial.C (Dq : ℚ) * (fQ * qQ) := by
          rw [Polynomial.C_mul, hqQ]
      _ = Polynomial.C (Df : ℚ) * fQ * (Polynomial.C (Dq : ℚ) * qQ) := by ring
  -- Helper: any Z[T] polynomial NOT vanishing at α has Bezout relation with fZ
  have hcop_fZ : ∀ r : Polynomial ℤ, Polynomial.aeval α r ≠ 0 →
      ∃ (N₀ : ℤ) (uZ vZ : Polynomial ℤ), N₀ ≠ 0 ∧ uZ * r + vZ * fZ = Polynomial.C N₀ := by
    intro r hr
    have hrQ : ¬ fQ ∣ Polynomial.map (Int.castRingHom ℚ) r := by
      intro hdvd
      obtain ⟨qQ, hqQ⟩ := hdvd
      apply hr
      rw [← haeval_mapZ r, hqQ, map_mul, hfQ_aeval, zero_mul]
    have hcopQ : IsCoprime (Polynomial.map (Int.castRingHom ℚ) r) fQ :=
      (hfQ_irr.coprime_iff_not_dvd.mpr hrQ).symm
    obtain ⟨uQ, vQ, huvQ⟩ := hcopQ
    obtain ⟨Du, uZ, hDu, huZ⟩ := clear_denom_poly uQ
    obtain ⟨Dv, vZ, hDv, hvZ⟩ := clear_denom_poly vQ
    refine ⟨((Df * Du * Dv : ℕ) : ℤ),
      Polynomial.C ((Df * Dv : ℕ) : ℤ) * uZ,
      Polynomial.C ((Du : ℕ) : ℤ) * vZ,
      by positivity, ?_⟩
    apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C, Polynomial.map_C, huZ, hvZ, hfZ_map]
    simp only [Int.coe_castRingHom, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
    calc Polynomial.C ((Df : ℚ) * (Dv : ℚ)) * (Polynomial.C (Du : ℚ) * uQ) *
            Polynomial.map (Int.castRingHom ℚ) r +
          Polynomial.C (Du : ℚ) * (Polynomial.C (Dv : ℚ) * vQ) * (Polynomial.C (Df : ℚ) * fQ)
        = Polynomial.C ((Df : ℚ) * (Du : ℚ) * (Dv : ℚ)) *
            (uQ * Polynomial.map (Int.castRingHom ℚ) r + vQ * fQ) := by
          simp only [Polynomial.C_mul]; ring
      _ = Polynomial.C ((Df : ℚ) * (Du : ℚ) * (Dv : ℚ)) := by rw [huvQ, mul_one]
  -- Bezout relations for coeffXY G_raw m₁ and coeffXY H_raw m₂
  let c₁Z : Polynomial ℤ := mv1ToPoly (mvPoly 1 (coeffXY G_raw (m₁ 0) (m₁ 1)))
  have hc₁_ne : Polynomial.aeval α c₁Z ≠ 0 := by
    rw [← eval1_eq_aeval_mv1ToPoly, ← coeff_evalT_eq_eval1_coeffXY, hG_raw, hG_eval,
      ← fin2_finsupp_eq, MvPolynomial.coeff_C_mul]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hDg_pos))
      (MvPolynomial.mem_support_iff.mp hm₁_supp)
  obtain ⟨N₁, u₁Z, v₁Z, hN₁, huv₁⟩ := hcop_fZ c₁Z hc₁_ne
  let c₂Z : Polynomial ℤ := mv1ToPoly (mvPoly 1 (coeffXY H_raw (m₂ 0) (m₂ 1)))
  have hc₂_ne : Polynomial.aeval α c₂Z ≠ 0 := by
    rw [← eval1_eq_aeval_mv1ToPoly, ← coeff_evalT_eq_eval1_coeffXY, hH_raw, hH_eval,
      ← fin2_finsupp_eq, MvPolynomial.coeff_C_mul]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hDg_pos))
      (MvPolynomial.mem_support_iff.mp hm₂_supp)
  obtain ⟨N₂, u₂Z, v₂Z, hN₂, huv₂⟩ := hcop_fZ c₂Z hc₂_ne
  -- Quotient of Δ = G_mv * H_mv - Dg^2 * embedXY(poly l) by fZ
  let Δ_raw : RawPoly :=
    mvMul 3 G_raw H_raw ++ scalePoly (-((Dg * Dg : ℕ) : ℤ)) (embedXY l)
  let Δ_mv : MvPolynomial (Fin 3) ℤ := mvPoly 3 Δ_raw
  have hΔ_eval : evalT α Δ_mv = 0 := by
    simp only [Δ_mv, Δ_raw, mvPoly_append, mvPoly_mvMul, mvPoly_scalePoly, map_add, map_mul,
      hG_raw, hH_raw, hG_eval, hH_eval, evalT_embedXY]
    have hC : evalT α (MvPolynomial.C (-((Dg * Dg : ℕ) : ℤ))) =
        -MvPolynomial.C ((Dg : K) * (Dg : K)) := by
      simp [evalT, Nat.cast_mul, map_mul]
    rw [hC]
    change MvPolynomial.C (Dg : K) * g₀ * (MvPolynomial.C (Dg : K) * h₀) +
      -MvPolynomial.C ((Dg : K) * (Dg : K)) * P = 0
    rw [hP_gh]
    have h1 : MvPolynomial.C (Dg : K) * g₀ * (MvPolynomial.C (Dg : K) * h₀) =
        MvPolynomial.C ((Dg : K) * (Dg : K)) * (g₀ * h₀) := by
      rw [map_mul]; ring
    rw [h1]
    ring
  let XY_supp : Finset (ℕ × ℕ) := Δ_mv.support.image fun m => (m 1, m 2)
  have hΔ_decomp : Δ_mv = ∑ ab ∈ XY_supp,
      liftPoly3 ab.1 ab.2 (mv1ToPoly (mvPoly 1 (coeffXY Δ_raw ab.1 ab.2))) := by
    -- Verify via coeff at every m : Fin 3 →₀ ℕ
    ext m
    have hcoeff_lift : ∀ (a b : ℕ) (r : Polynomial ℤ),
        (liftPoly3 a b r).coeff m = if m 1 = a ∧ m 2 = b then r.coeff (m 0) else 0 := by
      intro a b r
      simp only [liftPoly3, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      have hiff : ∀ k, (Finsupp.single (0 : Fin 3) k + Finsupp.single 1 a + Finsupp.single 2 b = m) ↔
          k = m 0 ∧ m 1 = a ∧ m 2 = b := fun k => by
        constructor
        · intro heq
          have h0 := congrFun (congrArg DFunLike.coe heq) 0
          have h1 := congrFun (congrArg DFunLike.coe heq) 1
          have h2 := congrFun (congrArg DFunLike.coe heq) 2
          simp at h0 h1 h2
          exact ⟨h0, h1.symm, h2.symm⟩
        · rintro ⟨rfl, rfl, rfl⟩
          ext i; fin_cases i <;> simp
      simp only [hiff]
      by_cases hab : m 1 = a ∧ m 2 = b
      · rw [if_pos hab]
        simp only [hab, and_true]
        by_cases hk : m 0 ∈ r.support
        · rw [Finset.sum_eq_single (m 0)]
          · simp
          · intro k _ hne; exact if_neg hne
          · intro h; exact absurd hk h
        · rw [Finset.sum_eq_zero]
          · exact (Polynomial.notMem_support_iff.mp hk).symm
          · intro k hk'
            rw [if_neg]
            intro heq; exact hk (heq ▸ hk')
      · rw [if_neg hab]
        refine Finset.sum_eq_zero fun k _ => if_neg fun h => hab h.2
    have hcoeff_raw : ∀ (a b : ℕ) (k : ℕ),
        (mv1ToPoly (mvPoly 1 (coeffXY Δ_raw a b))).coeff k =
          Δ_mv.coeff (Finsupp.single 0 k + Finsupp.single 1 a + Finsupp.single 2 b) := by
      intro a b k
      rw [mv1ToPoly_coeff]
      have hsingle : Finsupp.single (0 : Fin 1) k = monomToFinsupp 1 [k] :=
        Finsupp.ext fun i => by fin_cases i; simp [monomToFinsupp_apply]
      rw [hsingle, ← mvCoeffAt_eq]
      have hm_eq : Finsupp.single (0 : Fin 3) k + Finsupp.single 1 a + Finsupp.single 2 b =
          monomToFinsupp 3 [k, a, b] := by
        ext i; fin_cases i <;> simp [monomToFinsupp_apply]
      rw [hm_eq, ← mvCoeffAt_eq]
      -- Prove mvCoeffAt 1 (coeffXY P a b) [k] = mvCoeffAt 3 P [k, a, b] by induction on Δ_raw
      clear hΔ_eval XY_supp hcoeff_lift m
      induction Δ_raw with
      | nil => simp [coeffXY, mvCoeffAt]
      | cons t R ih =>
        rw [mvCoeffAt_eq, mvCoeffAt_eq, mvPoly_cons]
        have hadd3 : (MvPolynomial.monomial (monomToFinsupp 3 t.2) t.1 + mvPoly 3 R).coeff
            (monomToFinsupp 3 [k, a, b]) =
            (MvPolynomial.monomial (monomToFinsupp 3 t.2) t.1).coeff (monomToFinsupp 3 [k, a, b]) +
            (mvPoly 3 R).coeff (monomToFinsupp 3 [k, a, b]) := by simp
        rw [hadd3, MvPolynomial.coeff_monomial]
        have hiff3 : monomToFinsupp 3 t.2 = monomToFinsupp 3 [k, a, b] ↔
            t.2.getD 0 0 = k ∧ t.2.getD 1 0 = a ∧ t.2.getD 2 0 = b := by
          constructor
          · intro h
            exact ⟨congrFun (congrArg DFunLike.coe h) 0,
              congrFun (congrArg DFunLike.coe h) 1,
              congrFun (congrArg DFunLike.coe h) 2⟩
          · rintro ⟨h0, h1, h2⟩
            refine Finsupp.ext fun i => ?_
            fin_cases i
            · simpa [monomToFinsupp_apply, List.getD_eq_getElem?_getD] using h0
            · simpa [monomToFinsupp_apply, List.getD_eq_getElem?_getD] using h1
            · simpa [monomToFinsupp_apply, List.getD_eq_getElem?_getD] using h2
        simp only [hiff3]
        rw [← mvCoeffAt_eq]
        unfold coeffXY
        rw [List.filter_cons]
        by_cases hcond : t.2.getD 1 0 = a ∧ t.2.getD 2 0 = b
        · simp only [hcond, decide_true, ↓reduceIte, List.map_cons, and_true]
          rw [mvCoeffAt_eq, mvPoly_cons]
          have hadd1 : (MvPolynomial.monomial (monomToFinsupp 1 [t.2.getD 0 0]) t.1 +
              mvPoly 1 (coeffXY R a b)).coeff (monomToFinsupp 1 [k]) =
              (MvPolynomial.monomial (monomToFinsupp 1 [t.2.getD 0 0]) t.1).coeff
                (monomToFinsupp 1 [k]) +
              (mvPoly 1 (coeffXY R a b)).coeff (monomToFinsupp 1 [k]) := by simp
          change (MvPolynomial.monomial (monomToFinsupp 1 [t.2.getD 0 0]) t.1 +
              mvPoly 1 (coeffXY R a b)).coeff (monomToFinsupp 1 [k]) = _
          rw [hadd1, MvPolynomial.coeff_monomial, ← mvCoeffAt_eq, ih]
          have hiff1 : monomToFinsupp 1 [t.2.getD 0 0] = monomToFinsupp 1 [k] ↔
              t.2.getD 0 0 = k := by
            constructor
            · intro h; exact congrFun (congrArg DFunLike.coe h) 0
            · intro h; exact Finsupp.ext fun i => by fin_cases i; simpa [monomToFinsupp_apply, List.getD_eq_getElem?_getD] using h
          simp only [hiff1, mvCoeffAt_eq]
        · simp only [hcond, decide_false, ↓reduceIte, and_false, zero_add]
          rw [← mvCoeffAt_eq]
          exact ih
    rw [MvPolynomial.coeff_sum]
    simp only [hcoeff_lift]
    by_cases hm : m ∈ Δ_mv.support
    · have hmem_ab : (m 1, m 2) ∈ XY_supp := Finset.mem_image_of_mem _ hm
      rw [Finset.sum_eq_single (m 1, m 2)]
      · rw [if_pos ⟨rfl, rfl⟩, hcoeff_raw]
        congr 1
        ext i; fin_cases i <;> simp
      · intro ab _ hne
        rw [if_neg]
        rintro ⟨h1, h2⟩
        exact hne (Prod.ext h1.symm h2.symm)
      · intro h; exact absurd hmem_ab h
    · rw [Finset.sum_eq_zero]
      · exact MvPolynomial.notMem_support_iff.mp hm
      · intro ab _
        split_ifs with hab
        · rw [hcoeff_raw]
          have hm_eq : Finsupp.single (0 : Fin 3) (m 0) + Finsupp.single 1 ab.1 +
              Finsupp.single 2 ab.2 = m := by
            ext i; fin_cases i <;> simp [hab.1, hab.2]
          rw [hm_eq]
          exact MvPolynomial.notMem_support_iff.mp hm
        · rfl
  have hΔ_ab_div : ∀ ab : ℕ × ℕ, ∃ (M : ℕ) (qZ : Polynomial ℤ),
      0 < M ∧ Polynomial.C (M : ℤ) * mv1ToPoly (mvPoly 1 (coeffXY Δ_raw ab.1 ab.2)) = fZ * qZ := by
    intro ab
    apply hdiv_fZ
    rw [← eval1_eq_aeval_mv1ToPoly, ← coeff_evalT_eq_eval1_coeffXY]
    change (evalT α Δ_mv).coeff _ = 0
    rw [hΔ_eval]
    simp
  let M_all : ℕ := ∏ ab ∈ XY_supp, (hΔ_ab_div ab).choose
  have hM_all_pos : 0 < M_all :=
    Finset.prod_pos fun ab _ => (hΔ_ab_div ab).choose_spec.choose_spec.1
  let Q_mv : MvPolynomial (Fin 3) ℤ :=
    ∑ ab ∈ XY_supp,
      liftPoly3 ab.1 ab.2
        (Polynomial.C (Int.ofNat (M_all / (hΔ_ab_div ab).choose)) *
          (hΔ_ab_div ab).choose_spec.choose)
  have hΔ_div_mv : MvPolynomial.C (M_all : ℤ) * Δ_mv = mvPoly 3 (embedT f_raw) * Q_mv := by
    have hlift_mul : ∀ (a b : ℕ) (r s : Polynomial ℤ),
        liftPoly3 a b (r * s) = liftPoly3 0 0 r * liftPoly3 a b s := by
      intro a b r s
      conv_lhs => rw [Polynomial.as_sum_support r, Polynomial.as_sum_support s, Finset.sum_mul]
      simp only [Finset.mul_sum, Polynomial.monomial_mul_monomial]
      have hlift_add : ∀ x y : Polynomial ℤ, liftPoly3 a b (x + y) = liftPoly3 a b x + liftPoly3 a b y := by
        intro x y
        ext m
        have hcl : ∀ (p : Polynomial ℤ),
            (liftPoly3 a b p).coeff m = if m 1 = a ∧ m 2 = b then p.coeff (m 0) else 0 := by
          intro p
          simp only [liftPoly3, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
          have hiff : ∀ k, (Finsupp.single (0 : Fin 3) k + Finsupp.single 1 a + Finsupp.single 2 b = m) ↔
              k = m 0 ∧ m 1 = a ∧ m 2 = b := fun k => by
            constructor
            · intro heq
              have h0 := congrFun (congrArg DFunLike.coe heq) 0
              have h1 := congrFun (congrArg DFunLike.coe heq) 1
              have h2 := congrFun (congrArg DFunLike.coe heq) 2
              simp at h0 h1 h2
              exact ⟨h0, h1.symm, h2.symm⟩
            · rintro ⟨rfl, rfl, rfl⟩
              ext i; fin_cases i <;> simp
          simp only [hiff]
          by_cases hab : m 1 = a ∧ m 2 = b
          · rw [if_pos hab]
            simp only [hab, and_true]
            by_cases hk : m 0 ∈ p.support
            · rw [Finset.sum_eq_single (m 0)]
              · simp
              · intro k _ hne; exact if_neg hne
              · intro h; exact absurd hk h
            · rw [Finset.sum_eq_zero]
              · exact (Polynomial.notMem_support_iff.mp hk).symm
              · intro k hk'
                rw [if_neg]; intro heq; exact hk (heq ▸ hk')
          · rw [if_neg hab]
            refine Finset.sum_eq_zero fun k _ => if_neg fun h => hab h.2
        rw [hcl, MvPolynomial.coeff_add, hcl, hcl, Polynomial.coeff_add]
        split_ifs <;> simp
      have hlift_sum : ∀ (S : Finset ℕ) (g : ℕ → Polynomial ℤ),
          liftPoly3 a b (∑ i ∈ S, g i) = ∑ i ∈ S, liftPoly3 a b (g i) := by
        intro S g
        induction S using Finset.induction with
        | empty => simp [liftPoly3]
        | insert x S hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, hlift_add, ih]
      have hlift_mon : ∀ (k : ℕ) (c : ℤ),
          liftPoly3 a b (Polynomial.monomial k c) =
            MvPolynomial.monomial (Finsupp.single 0 k + Finsupp.single 1 a + Finsupp.single 2 b) c := by
        intro k c
        by_cases hc : c = 0
        · simp [hc, liftPoly3]
        · simp [liftPoly3, Polynomial.support_monomial, hc]
      rw [hlift_sum]
      conv_rhs => rw [liftPoly3, liftPoly3, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k₁ _ => ?_
      rw [hlift_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k₂ _ => ?_
      rw [hlift_mon, MvPolynomial.monomial_mul_monomial]
      exact congrArg (fun e => MvPolynomial.monomial e _) (by ext j; fin_cases j <;> simp)
    have hlift_C : ∀ (a b : ℕ) (c : ℤ) (r : Polynomial ℤ),
        liftPoly3 a b (Polynomial.C c * r) = MvPolynomial.C c * liftPoly3 a b r := by
      intro a b c r
      rw [hlift_mul]
      congr 1
      by_cases hc : c = 0
      · simp [hc, liftPoly3]
      · rw [liftPoly3, Polynomial.support_C hc, Finset.sum_singleton, Polynomial.coeff_C_zero,
          Finsupp.single_zero, Finsupp.single_zero, Finsupp.single_zero, add_zero, add_zero,
          MvPolynomial.C_apply]
    have hembedT_eq : mvPoly 3 (embedT f_raw) = liftPoly3 0 0 fZ := by
      have h1 : ∀ P : RawPoly, mvPoly 3 (embedT P) = liftPoly3 0 0 (mv1ToPoly (mvPoly 1 P)) := by
        intro P
        induction P with
        | nil => simp [embedT, mvPoly, liftPoly3]
        | cons t P ih =>
          change mvPoly 3 ((t.1, [t.2.getD 0 0, 0, 0]) :: embedT P) =
            liftPoly3 0 0 (mv1ToPoly (mvPoly 1 (t :: P)))
          rw [mvPoly_cons, mvPoly_cons, map_add]
          have hlift_add : ∀ x y : Polynomial ℤ,
              liftPoly3 0 0 (x + y) = liftPoly3 0 0 x + liftPoly3 0 0 y := by
            intro x y
            ext m
            have hcl : ∀ (p : Polynomial ℤ),
                (liftPoly3 0 0 p).coeff m = if m 1 = 0 ∧ m 2 = 0 then p.coeff (m 0) else 0 := by
              intro p
              simp only [liftPoly3, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
              have hiff : ∀ k, (Finsupp.single (0 : Fin 3) k + Finsupp.single 1 0 + Finsupp.single 2 0 = m) ↔
                  k = m 0 ∧ m 1 = 0 ∧ m 2 = 0 := fun k => by
                constructor
                · intro heq
                  have h0 := congrFun (congrArg DFunLike.coe heq) 0
                  have h1 := congrFun (congrArg DFunLike.coe heq) 1
                  have h2 := congrFun (congrArg DFunLike.coe heq) 2
                  simp at h0 h1 h2
                  exact ⟨h0, h1.symm, h2.symm⟩
                · rintro ⟨rfl, h1, h2⟩
                  ext i; fin_cases i <;> simp [h1, h2]
              simp only [hiff]
              by_cases hab : m 1 = 0 ∧ m 2 = 0
              · rw [if_pos hab]
                simp only [hab, and_true]
                by_cases hk : m 0 ∈ p.support
                · rw [Finset.sum_eq_single (m 0)]
                  · simp
                  · intro k _ hne; exact if_neg hne
                  · intro h; exact absurd hk h
                · rw [Finset.sum_eq_zero]
                  · exact (Polynomial.notMem_support_iff.mp hk).symm
                  · intro k hk'
                    rw [if_neg]; intro heq; exact hk (heq ▸ hk')
              · rw [if_neg hab]
                refine Finset.sum_eq_zero fun k _ => if_neg fun h => hab h.2
            rw [hcl, MvPolynomial.coeff_add, hcl, hcl, Polynomial.coeff_add]
            split_ifs <;> simp
          rw [hlift_add, ih]
          congr 1
          have hm1 : monomToFinsupp 1 t.2 = Finsupp.single 0 (t.2.getD 0 0) :=
            Finsupp.ext fun i => by fin_cases i; simp [monomToFinsupp_apply]
          have hm3 : monomToFinsupp 3 [t.2.getD 0 0, 0, 0] = Finsupp.single 0 (t.2.getD 0 0) := by
            ext i; fin_cases i <;> simp [monomToFinsupp_apply]
          rw [hm1, hm3, mv1ToPoly_monomial]
          by_cases hc : t.1 = 0
          · simp [hc, liftPoly3]
          · simp [liftPoly3, Polynomial.support_monomial, hc]
      rw [h1 f_raw, hf_raw, mv1ToPoly_polyToMv1]
    rw [hembedT_eq]
    conv_lhs => rw [hΔ_decomp]
    rw [Finset.mul_sum]
    dsimp only [Q_mv]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ab hab => ?_
    rw [← hlift_C, ← hlift_mul]
    congr 1
    set d_ab := (hΔ_ab_div ab).choose
    set q_ab := (hΔ_ab_div ab).choose_spec.choose
    have hq_ab : Polynomial.C (d_ab : ℤ) * mv1ToPoly (mvPoly 1 (coeffXY Δ_raw ab.1 ab.2)) = fZ * q_ab :=
      (hΔ_ab_div ab).choose_spec.choose_spec.2
    have hdvd : d_ab ∣ M_all := Finset.dvd_prod_of_mem _ hab
    have hM_eq : (M_all : ℤ) = Int.ofNat (M_all / d_ab) * (d_ab : ℤ) := by
      rw [Int.ofNat_eq_natCast]
      exact_mod_cast (Nat.div_mul_cancel hdvd).symm
    rw [hM_eq, map_mul, mul_assoc, hq_ab]
    ring
  -- Assemble the RedWitness with G' = scalePoly M_all G_raw, N = M_all * Dg^2, etc.
  let G'_raw : RawPoly := scalePoly (M_all : ℤ) G_raw
  let Q_raw : RawPoly := toRawPoly 3 Q_mv
  let u₁_raw : RawPoly := toRawPoly 1 (polyToMv1 u₁Z)
  let v₁_raw : RawPoly := toRawPoly 1 (polyToMv1 (Polynomial.C (M_all : ℤ) * v₁Z))
  let u₂_raw : RawPoly := toRawPoly 1 (polyToMv1 u₂Z)
  let v₂_raw : RawPoly := toRawPoly 1 (polyToMv1 v₂Z)
  let N_val : ℤ := (M_all : ℤ) * ((Dg * Dg : ℕ) : ℤ)
  let N₁_val : ℤ := (M_all : ℤ) * N₁
  let w : RedWitness :=
    ((((f_raw, G'_raw), (H_raw, Q_raw)), N_val),
      ((((m₁ 0, m₁ 1), (u₁_raw, v₁_raw)), N₁_val),
       (((m₂ 0, m₂ 1), (u₂_raw, v₂_raw)), N₂)))
  refine ⟨w, ?_, ?_, hN₂, hm₁_deg, hm₂_deg, ?_, ?_, ?_, ?_⟩
  · dsimp only [w, N_val]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hM_all_pos))
      (Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (Nat.pos_iff_ne_zero.mp hDg_pos)
        (Nat.pos_iff_ne_zero.mp hDg_pos)))
  · dsimp only [w, N₁_val]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hM_all_pos)) hN₁
  · -- f_raw has a term of degree ≥ 1 with nonzero coeff
    have hfZ_lead_ne : fZ.coeff fZ.natDegree ≠ 0 := by
      have hfZ_ne : fZ ≠ 0 := by
        intro h0; rw [h0, Polynomial.natDegree_zero] at hfZ_deg; omega
      exact Polynomial.leadingCoeff_ne_zero.mpr hfZ_ne
    have hmem_supp : Finsupp.single (0 : Fin 1) fZ.natDegree ∈ (polyToMv1 fZ).support := by
      rw [MvPolynomial.mem_support_iff, ← mv1ToPoly_coeff, mv1ToPoly_polyToMv1]
      exact hfZ_lead_ne
    refine ⟨((polyToMv1 fZ).coeff (Finsupp.single 0 fZ.natDegree),
      finsuppToList 1 (Finsupp.single 0 fZ.natDegree)), ?_, ?_, ?_⟩
    · exact List.mem_map.mpr ⟨Finsupp.single 0 fZ.natDegree,
        Finset.mem_toList.mpr hmem_supp, rfl⟩
    · simp [finsuppToList, hfZ_deg]
    · rw [mvCoeffAt_eq, hf_raw, monomToFinsupp_finsuppToList, ← mv1ToPoly_coeff, mv1ToPoly_polyToMv1]
      exact hfZ_lead_ne
  · -- G' * H - N * embedXY l - embedT f * Q = 0
    rw [← mvPoly_eq_zero_iff]
    dsimp only [w, G'_raw, Q_raw, N_val]
    simp only [mvPoly_append, mvPoly_mvMul, mvPoly_scalePoly, mvPoly_toRawPoly]
    have hΔ_eq' : Δ_mv = mvPoly 3 G_raw * mvPoly 3 H_raw +
        MvPolynomial.C (-((Dg * Dg : ℕ) : ℤ)) * mvPoly 3 (embedXY l) := by
      simp [Δ_mv, Δ_raw, mvPoly_append, mvPoly_mvMul, mvPoly_scalePoly]
    have hcomb : MvPolynomial.C (M_all : ℤ) * mvPoly 3 G_raw * mvPoly 3 H_raw +
        MvPolynomial.C (-((M_all : ℤ) * ((Dg * Dg : ℕ) : ℤ))) * mvPoly 3 (embedXY l) =
        MvPolynomial.C (M_all : ℤ) * Δ_mv := by
      rw [hΔ_eq']
      simp only [map_neg, map_mul]
      ring
    rw [hcomb, hΔ_div_mv]
    simp only [map_neg, map_one]
    ring
  · -- u₁ * coeffXY G' m₁ + v₁ * f = N₁_val
    rw [← mvPoly_eq_zero_iff]
    dsimp only [w, G'_raw, u₁_raw, v₁_raw, N₁_val]
    have hcoeff_scale : ∀ (c : ℤ) (P : RawPoly),
        coeffXY (scalePoly c P) (m₁ 0) (m₁ 1) = scalePoly c (coeffXY P (m₁ 0) (m₁ 1)) := by
      intro c P
      induction P with
      | nil => rfl
      | cons t P ih =>
        unfold coeffXY scalePoly at ih ⊢
        rw [List.map_cons, List.filter_cons, List.filter_cons]
        by_cases hcond : t.2.getD 1 0 = m₁ 0 ∧ t.2.getD 2 0 = m₁ 1
        · simp only [hcond, decide_true, ↓reduceIte, List.map_cons]
          exact congrArg ((c * t.1, [t.2.getD 0 0]) :: ·) ih
        · simp only [hcond, decide_false, ↓reduceIte]
          exact ih
    rw [hcoeff_scale, mvPoly_cons, mvPoly_append, mvPoly_mvMul, mvPoly_mvMul, mvPoly_scalePoly,
      mvPoly_toRawPoly, mvPoly_toRawPoly, hf_raw, monomToFinsupp_nil, ← MvPolynomial.C_apply]
    have hc1_eq : mvPoly 1 (coeffXY G_raw (m₁ 0) (m₁ 1)) = polyToMv1 c₁Z := by
      ext m
      have hm1 : m = Finsupp.single 0 (m 0) := Finsupp.ext fun i => by fin_cases i; simp
      rw [hm1, ← mv1ToPoly_coeff, ← mv1ToPoly_coeff, mv1ToPoly_polyToMv1]
    rw [hc1_eq]
    have hpolyToMv1_hom : ∀ x y : Polynomial ℤ,
        polyToMv1 (x + y) = polyToMv1 x + polyToMv1 y ∧
        polyToMv1 (x * y) = polyToMv1 x * polyToMv1 y := by
      intro x y
      constructor
      · ext m
        have hm1 : m = Finsupp.single 0 (m 0) := Finsupp.ext fun i => by fin_cases i; simp
        rw [hm1, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ← mv1ToPoly_coeff,
          ← mv1ToPoly_coeff, ← mv1ToPoly_coeff, mv1ToPoly_polyToMv1, mv1ToPoly_polyToMv1,
          mv1ToPoly_polyToMv1, Polynomial.coeff_add]
      · ext m
        have hm1 : m = Finsupp.single 0 (m 0) := Finsupp.ext fun i => by fin_cases i; simp
        rw [hm1, ← mv1ToPoly_coeff, ← mv1ToPoly_coeff, map_mul, mv1ToPoly_polyToMv1,
          mv1ToPoly_polyToMv1, mv1ToPoly_polyToMv1]
    have hpolyToMv1_C : ∀ c : ℤ, polyToMv1 (Polynomial.C c) = MvPolynomial.C c := fun c => by
      by_cases hc : c = 0
      · simp [hc, polyToMv1]
      · rw [polyToMv1, Polynomial.support_C hc, Finset.sum_singleton, Polynomial.coeff_C_zero,
          Finsupp.single_zero, MvPolynomial.C_apply]
    have hmul : polyToMv1 u₁Z * (MvPolynomial.C (M_all : ℤ) * polyToMv1 c₁Z) +
        polyToMv1 (Polynomial.C (M_all : ℤ) * v₁Z) * polyToMv1 fZ =
        MvPolynomial.C ((M_all : ℤ) * N₁) := by
      have h1 := congrArg (fun p => Polynomial.C (M_all : ℤ) * p) huv₁
      rw [mul_add, ← mul_assoc, ← mul_assoc, ← Polynomial.C_mul] at h1
      have h2 := congrArg polyToMv1 h1
      rw [(hpolyToMv1_hom _ _).1, (hpolyToMv1_hom _ _).2, (hpolyToMv1_hom _ _).2,
        (hpolyToMv1_hom _ _).2, hpolyToMv1_C, hpolyToMv1_C] at h2
      calc polyToMv1 u₁Z * (MvPolynomial.C (M_all : ℤ) * polyToMv1 c₁Z) +
            polyToMv1 (Polynomial.C (M_all : ℤ) * v₁Z) * polyToMv1 fZ
          = MvPolynomial.C (M_all : ℤ) * polyToMv1 u₁Z * polyToMv1 c₁Z +
            polyToMv1 (Polynomial.C (M_all : ℤ) * v₁Z) * polyToMv1 fZ := by ring
        _ = MvPolynomial.C ((M_all : ℤ) * N₁) := h2
    rw [hmul, map_neg]
    ring
  · -- u₂ * coeffXY H m₂ + v₂ * f = N₂
    rw [← mvPoly_eq_zero_iff]
    dsimp only [w, u₂_raw, v₂_raw]
    rw [mvPoly_cons, mvPoly_append, mvPoly_mvMul, mvPoly_mvMul, mvPoly_toRawPoly, mvPoly_toRawPoly,
      hf_raw, monomToFinsupp_nil, ← MvPolynomial.C_apply]
    have hc2_eq : mvPoly 1 (coeffXY H_raw (m₂ 0) (m₂ 1)) = polyToMv1 c₂Z := by
      ext m
      have hm1 : m = Finsupp.single 0 (m 0) := Finsupp.ext fun i => by fin_cases i; simp
      rw [hm1, ← mv1ToPoly_coeff, ← mv1ToPoly_coeff, mv1ToPoly_polyToMv1]
    rw [hc2_eq]
    have hpolyToMv1_hom : ∀ x y : Polynomial ℤ,
        polyToMv1 (x + y) = polyToMv1 x + polyToMv1 y ∧
        polyToMv1 (x * y) = polyToMv1 x * polyToMv1 y := by
      intro x y
      constructor
      · ext m
        have hm1 : m = Finsupp.single 0 (m 0) := Finsupp.ext fun i => by fin_cases i; simp
        rw [hm1, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ← mv1ToPoly_coeff,
          ← mv1ToPoly_coeff, ← mv1ToPoly_coeff, mv1ToPoly_polyToMv1, mv1ToPoly_polyToMv1,
          mv1ToPoly_polyToMv1, Polynomial.coeff_add]
      · ext m
        have hm1 : m = Finsupp.single 0 (m 0) := Finsupp.ext fun i => by fin_cases i; simp
        rw [hm1, ← mv1ToPoly_coeff, ← mv1ToPoly_coeff, map_mul, mv1ToPoly_polyToMv1,
          mv1ToPoly_polyToMv1, mv1ToPoly_polyToMv1]
    have hpolyToMv1_C : ∀ c : ℤ, polyToMv1 (Polynomial.C c) = MvPolynomial.C c := fun c => by
      by_cases hc : c = 0
      · simp [hc, polyToMv1]
      · rw [polyToMv1, Polynomial.support_C hc, Finset.sum_singleton, Polynomial.coeff_C_zero,
          Finsupp.single_zero, MvPolynomial.C_apply]
    have hmul : polyToMv1 u₂Z * polyToMv1 c₂Z + polyToMv1 v₂Z * polyToMv1 fZ =
        MvPolynomial.C N₂ := by
      have h2 := congrArg polyToMv1 huv₂
      rw [(hpolyToMv1_hom _ _).1, (hpolyToMv1_hom _ _).2, (hpolyToMv1_hom _ _).2,
        hpolyToMv1_C] at h2
      exact h2
    rw [hmul, map_neg]
    ring

/-! ### Section 6: Geometric irreducibility witness (`IrredWitness`, Weak Nullstellensatz) -/

abbrev IrredWitness := List (ℕ × List RawPoly)

local instance : Primcodable IrredWitness := inferInstance

def monoms (D : ℕ) : List (ℕ × ℕ) :=
  (List.range (D + 1)).flatMap fun a => (List.range (D + 1 - a)).map fun b => (a, b)

def nonConstIdx (d : ℕ) : List ℕ :=
  let ms := monoms (d - 1)
  (List.range ms.length).filter fun idx =>
    decide (1 ≤ (ms.getD idx (0, 0)).1 + (ms.getD idx (0, 0)).2)

def nonConstIdxPairs (d : ℕ) : List (ℕ × ℕ) :=
  let idxs := nonConstIdx d
  idxs.flatMap fun i₁ => idxs.map fun i₂ => (i₁, i₂)

def singleVar (V idx : ℕ) : List ℕ :=
  (List.range V).map fun k => if k = idx then 1 else 0

def twoVar (V idx₁ idx₂ : ℕ) : List ℕ :=
  mulMonom V (singleVar V idx₁) (singleVar V idx₂)

def systemTerm (ms : List (ℕ × ℕ)) (ab : ℕ × ℕ) (j k : ℕ) : RawPoly :=
  let n := ms.length
  let V := 2 * n + 1
  if (ms.getD j (0, 0)).1 + (ms.getD k (0, 0)).1 = ab.1 ∧
     (ms.getD j (0, 0)).2 + (ms.getD k (0, 0)).2 = ab.2 then
    [(1, twoVar V j (n + k))]
  else []

def systemEqAb (l : List (ℤ × ℕ × ℕ)) (ms : List (ℕ × ℕ)) (ab : ℕ × ℕ) : RawPoly :=
  (-coeffAt l ab.1 ab.2, []) ::
    ((List.range ms.length).flatMap fun j =>
      (List.range ms.length).flatMap fun k => systemTerm ms ab j k)

def systemPolys (l : List (ℤ × ℕ × ℕ)) (d i₁ i₂ : ℕ) : List RawPoly :=
  let ms := monoms (d - 1)
  let n := ms.length
  let V := 2 * n + 1
  let eq1 : RawPoly := [(1, singleVar V i₁), (-1, [])]
  let eq2 : RawPoly := [(1, twoVar V (n + i₂) (2 * n)), (-1, [])]
  let eqs : List RawPoly := (monoms (2 * (d - 1))).map fun ab => systemEqAb l ms ab
  eq1 :: eq2 :: eqs

def checkIrredCert (l : List (ℤ × ℕ × ℕ)) (certs : IrredWitness) : Prop :=
  let d := exactDeg l
  let ms := monoms (d - 1)
  let V := 2 * ms.length + 1
  let pairs := nonConstIdxPairs d
  1 ≤ d ∧ certs.length = pairs.length ∧
  ∀ idx ∈ List.range pairs.length,
    let pair := pairs.getD idx (0, 0)
    let cert := certs.getD idx (0, [])
    let Fs := systemPolys l d pair.1 pair.2
    0 < cert.1 ∧ cert.2.length = Fs.length ∧
    (let S := (-Int.ofNat cert.1, []) :: mvSum V cert.2 Fs
     ∀ t ∈ S, mvCoeffAt V S t.2 = 0)

lemma primrec_monoms : Primrec monoms :=
  Primrec.list_flatMap
    (Primrec.list_range.comp (Primrec.nat_add.comp Primrec.id (Primrec.const 1)))
    (Primrec.list_map
      (Primrec.list_range.comp
        (Primrec.nat_sub.comp (Primrec.nat_add.comp Primrec.fst (Primrec.const 1)) Primrec.snd))
      (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd))

lemma primrec_nonConstIdx : Primrec nonConstIdx := by
  have hms : Primrec (fun d : ℕ => monoms (d - 1)) :=
    primrec_monoms.comp (Primrec.nat_sub.comp Primrec.id (Primrec.const 1))
  have hrel : PrimrecRel (fun (idx : ℕ) (ms : List (ℕ × ℕ)) =>
      1 ≤ (ms.getD idx (0, 0)).1 + (ms.getD idx (0, 0)).2) :=
    Primrec.nat_le.comp (Primrec.const 1)
      (Primrec.nat_add.comp
        (Primrec.fst.comp ((Primrec.list_getD (0, 0)).comp Primrec.snd Primrec.fst))
        (Primrec.snd.comp ((Primrec.list_getD (0, 0)).comp Primrec.snd Primrec.fst)))
  exact (PrimrecRel.listFilter hrel).comp (Primrec.list_range.comp (Primrec.list_length.comp hms)) hms

lemma primrec_nonConstIdxPairs : Primrec nonConstIdxPairs :=
  Primrec.list_flatMap primrec_nonConstIdx
    (Primrec.list_map (primrec_nonConstIdx.comp Primrec.fst)
      (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd))

lemma primrec_singleVar : Primrec₂ singleVar :=
  Primrec.list_map (Primrec.list_range.comp Primrec.fst)
    (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.snd.comp Primrec.fst))
      (Primrec.const 1) (Primrec.const 0))

lemma primrec_twoVar : Primrec (fun x : ℕ × (ℕ × ℕ) => twoVar x.1 x.2.1 x.2.2) :=
  primrec_mulMonom.comp
    (Primrec.pair Primrec.fst
      (Primrec.pair
        (primrec_singleVar.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
        (primrec_singleVar.comp Primrec.fst (Primrec.snd.comp Primrec.snd))))

lemma primrec_systemTerm :
    Primrec (fun z : (List (ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) =>
      systemTerm z.1.1 z.1.2 z.2.1 z.2.2) := by
  have hms : Primrec (fun z : (List (ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => z.1.1) :=
    Primrec.fst.comp Primrec.fst
  have hab : Primrec (fun z : (List (ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => z.1.2) :=
    Primrec.snd.comp Primrec.fst
  have hj : Primrec (fun z : (List (ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => z.2.1) :=
    Primrec.fst.comp Primrec.snd
  have hk : Primrec (fun z : (List (ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => z.2.2) :=
    Primrec.snd.comp Primrec.snd
  have hn : Primrec (fun z : (List (ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => z.1.1.length) :=
    Primrec.list_length.comp hms
  have hV : Primrec (fun z : (List (ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => 2 * z.1.1.length + 1) :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hn) (Primrec.const 1)
  have hmj := (Primrec.list_getD (0, 0)).comp hms hj
  have hmk := (Primrec.list_getD (0, 0)).comp hms hk
  have hcond : PrimrecPred (fun z : (List (ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) =>
      (z.1.1.getD z.2.1 (0, 0)).1 + (z.1.1.getD z.2.2 (0, 0)).1 = z.1.2.1 ∧
      (z.1.1.getD z.2.1 (0, 0)).2 + (z.1.1.getD z.2.2 (0, 0)).2 = z.1.2.2) :=
    PrimrecPred.and
      (Primrec.eq.comp (Primrec.nat_add.comp (Primrec.fst.comp hmj) (Primrec.fst.comp hmk))
        (Primrec.fst.comp hab))
      (Primrec.eq.comp (Primrec.nat_add.comp (Primrec.snd.comp hmj) (Primrec.snd.comp hmk))
        (Primrec.snd.comp hab))
  have hthen : Primrec (fun z : (List (ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) =>
      ([(1, twoVar (2 * z.1.1.length + 1) z.2.1 (z.1.1.length + z.2.2))] : RawPoly)) :=
    Primrec.list_cons.comp
      (Primrec.pair (Primrec.const (1 : ℤ))
        (primrec_twoVar.comp (Primrec.pair hV (Primrec.pair hj (Primrec.nat_add.comp hn hk)))))
      (Primrec.const ([] : RawPoly))
  exact (Primrec.ite hcond hthen (Primrec.const ([] : RawPoly))).of_eq fun z => by
    unfold systemTerm
    split_ifs <;> rfl

lemma primrec_systemEqAb :
    Primrec (fun x : (List (ℤ × ℕ × ℕ) × List (ℕ × ℕ)) × (ℕ × ℕ) =>
      systemEqAb x.1.1 x.1.2 x.2) := by
  have hinner_j : Primrec₂ (fun (x : (List (ℤ × ℕ × ℕ) × List (ℕ × ℕ)) × (ℕ × ℕ)) (j : ℕ) =>
      (List.range x.1.2.length).flatMap fun k => systemTerm x.1.2 x.2 j k) :=
    Primrec.list_flatMap
      (Primrec.list_range.comp (Primrec.list_length.comp
        (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))
      (primrec_systemTerm.comp
        (Primrec.pair
          (Primrec.pair
            (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
            (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
          (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd)))
  have htail : Primrec (fun x : (List (ℤ × ℕ × ℕ) × List (ℕ × ℕ)) × (ℕ × ℕ) =>
      (List.range x.1.2.length).flatMap fun j =>
        (List.range x.1.2.length).flatMap fun k => systemTerm x.1.2 x.2 j k) :=
    Primrec.list_flatMap
      (Primrec.list_range.comp (Primrec.list_length.comp (Primrec.snd.comp Primrec.fst)))
      hinner_j
  have hhead : Primrec (fun x : (List (ℤ × ℕ × ℕ) × List (ℕ × ℕ)) × (ℕ × ℕ) =>
      (-coeffAt x.1.1 x.2.1 x.2.2, ([] : List ℕ))) :=
    Primrec.pair
      (primrec_int_neg.comp (primrec_coeffAt.comp
        (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd)))
      (Primrec.const ([] : List ℕ))
  exact (Primrec.list_cons.comp hhead htail).of_eq fun _ => rfl

lemma primrec_systemPolys_eqs :
    Primrec (fun p : (List (ℤ × ℕ × ℕ) × List (ℕ × ℕ)) × ℕ =>
      (monoms (2 * p.2)).map fun ab => systemEqAb p.1.1 p.1.2 ab) :=
  Primrec.list_map
    (primrec_monoms.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd))
    (primrec_systemEqAb.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd))

lemma primrec_systemPolys_core :
    Primrec (fun p : ((List (ℤ × ℕ × ℕ) × List (ℕ × ℕ)) × ℕ) × (ℕ × ℕ) =>
      let n := p.1.1.2.length
      let V := 2 * n + 1
      ([(1, singleVar V p.2.1), (-1, [])] : RawPoly) ::
      ([(1, twoVar V (n + p.2.2) (2 * n)), (-1, [])] : RawPoly) ::
      (monoms (2 * p.1.2)).map fun ab => systemEqAb p.1.1.1 p.1.1.2 ab) := by
  have hn : Primrec (fun p : ((List (ℤ × ℕ × ℕ) × List (ℕ × ℕ)) × ℕ) × (ℕ × ℕ) => p.1.1.2.length) :=
    Primrec.list_length.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have hV : Primrec (fun p : ((List (ℤ × ℕ × ℕ) × List (ℕ × ℕ)) × ℕ) × (ℕ × ℕ) => 2 * p.1.1.2.length + 1) :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hn) (Primrec.const 1)
  have heq1 : Primrec (fun p : ((List (ℤ × ℕ × ℕ) × List (ℕ × ℕ)) × ℕ) × (ℕ × ℕ) =>
      ([(1, singleVar (2 * p.1.1.2.length + 1) p.2.1), (-1, [])] : RawPoly)) :=
    Primrec.list_cons.comp
      (Primrec.pair (Primrec.const (1 : ℤ)) (primrec_singleVar.comp hV (Primrec.fst.comp Primrec.snd)))
      (Primrec.const ([(-1, [])] : RawPoly))
  have heq2 : Primrec (fun p : ((List (ℤ × ℕ × ℕ) × List (ℕ × ℕ)) × ℕ) × (ℕ × ℕ) =>
      ([(1, twoVar (2 * p.1.1.2.length + 1) (p.1.1.2.length + p.2.2) (2 * p.1.1.2.length)),
        (-1, [])] : RawPoly)) :=
    Primrec.list_cons.comp
      (Primrec.pair (Primrec.const (1 : ℤ))
        (primrec_twoVar.comp (Primrec.pair hV
          (Primrec.pair (Primrec.nat_add.comp hn (Primrec.snd.comp Primrec.snd))
            (Primrec.nat_mul.comp (Primrec.const 2) hn)))))
      (Primrec.const ([(-1, [])] : RawPoly))
  have heqs : Primrec (fun p : ((List (ℤ × ℕ × ℕ) × List (ℕ × ℕ)) × ℕ) × (ℕ × ℕ) =>
      (monoms (2 * p.1.2)).map fun ab => systemEqAb p.1.1.1 p.1.1.2 ab) :=
    primrec_systemPolys_eqs.comp Primrec.fst
  exact Primrec.list_cons.comp heq1 (Primrec.list_cons.comp heq2 heqs)

lemma primrec_systemPolys :
    Primrec (fun x : (List (ℤ × ℕ × ℕ) × ℕ) × (ℕ × ℕ) => systemPolys x.1.1 x.1.2 x.2.1 x.2.2) := by
  have hd1 : Primrec (fun x : (List (ℤ × ℕ × ℕ) × ℕ) × (ℕ × ℕ) => x.1.2 - 1) :=
    Primrec.nat_sub.comp (Primrec.snd.comp Primrec.fst) (Primrec.const 1)
  have hf : Primrec (fun x : (List (ℤ × ℕ × ℕ) × ℕ) × (ℕ × ℕ) =>
      (((x.1.1, monoms (x.1.2 - 1)), x.1.2 - 1), x.2)) :=
    Primrec.pair (Primrec.pair (Primrec.pair (Primrec.fst.comp Primrec.fst) (primrec_monoms.comp hd1)) hd1)
      Primrec.snd
  exact (primrec_systemPolys_core.comp hf).of_eq fun _ => rfl

lemma primrec_irredCertBody :
    PrimrecPred (fun p : ((List (ℤ × ℕ × ℕ) × ℕ) × (ℕ × ℕ)) × (ℕ × List RawPoly) =>
      let V := 2 * (monoms (p.1.1.2 - 1)).length + 1
      let Fs := systemPolys p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2
      0 < p.2.1 ∧ p.2.2.length = Fs.length ∧
      (let S := (-Int.ofNat p.2.1, []) :: mvSum V p.2.2 Fs
       ∀ t ∈ S, mvCoeffAt V S t.2 = 0)) := by
  have hV : Primrec (fun p : ((List (ℤ × ℕ × ℕ) × ℕ) × (ℕ × ℕ)) × (ℕ × List RawPoly) =>
      2 * (monoms (p.1.1.2 - 1)).length + 1) :=
    Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 2)
        (Primrec.list_length.comp
          (primrec_monoms.comp (Primrec.nat_sub.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) (Primrec.const 1)))))
      (Primrec.const 1)
  have hFs : Primrec (fun p : ((List (ℤ × ℕ × ℕ) × ℕ) × (ℕ × ℕ)) × (ℕ × List RawPoly) =>
      systemPolys p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2) :=
    primrec_systemPolys.comp Primrec.fst
  have hS : Primrec (fun p : ((List (ℤ × ℕ × ℕ) × ℕ) × (ℕ × ℕ)) × (ℕ × List RawPoly) =>
      (-Int.ofNat p.2.1, []) ::
        mvSum (2 * (monoms (p.1.1.2 - 1)).length + 1) p.2.2
          (systemPolys p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2)) :=
    Primrec.list_cons.comp
      (Primrec.pair (primrec_int_neg.comp (primrec_int_ofNat.comp (Primrec.fst.comp Primrec.snd)))
        (Primrec.const []))
      (primrec_mvSum.comp (Primrec.pair hV (Primrec.pair (Primrec.snd.comp Primrec.snd) hFs)))
  have h0 : PrimrecPred (fun p : ((List (ℤ × ℕ × ℕ) × ℕ) × (ℕ × ℕ)) × (ℕ × List RawPoly) =>
      0 < p.2.1) :=
    Primrec.nat_lt.comp (Primrec.const 0) (Primrec.fst.comp Primrec.snd)
  have h1 : PrimrecPred (fun p : ((List (ℤ × ℕ × ℕ) × ℕ) × (ℕ × ℕ)) × (ℕ × List RawPoly) =>
      p.2.2.length = (systemPolys p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2).length) :=
    Primrec.eq.comp (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.list_length.comp hFs)
  have h2 := primrec_mvIsZero.comp hV hS
  exact (PrimrecPred.and h0 (PrimrecPred.and h1 h2)).of_eq fun _ => Iff.rfl

lemma primrec_checkIrredCert : PrimrecRel checkIrredCert := by
  have hd : Primrec (fun x : List (ℤ × ℕ × ℕ) × IrredWitness => exactDeg x.1) :=
    primrec_exactDeg.comp Primrec.fst
  have hpairs : Primrec (fun x : List (ℤ × ℕ × ℕ) × IrredWitness => nonConstIdxPairs (exactDeg x.1)) :=
    primrec_nonConstIdxPairs.comp hd
  have hpack : Primrec (fun z : ℕ × (List (ℤ × ℕ × ℕ) × IrredWitness) =>
      (((z.2.1, exactDeg z.2.1), (nonConstIdxPairs (exactDeg z.2.1)).getD z.1 (0, 0)),
        z.2.2.getD z.1 (0, []))) :=
    Primrec.pair
      (Primrec.pair (Primrec.pair (Primrec.fst.comp Primrec.snd) (hd.comp Primrec.snd))
        ((Primrec.list_getD (0, 0)).comp (hpairs.comp Primrec.snd) Primrec.fst))
      ((Primrec.list_getD (0, [])).comp (Primrec.snd.comp Primrec.snd) Primrec.fst)
  have hsingle : PrimrecRel (fun (idx : ℕ) (x : List (ℤ × ℕ × ℕ) × IrredWitness) =>
      let d := exactDeg x.1
      let ms := monoms (d - 1)
      let V := 2 * ms.length + 1
      let pair := (nonConstIdxPairs d).getD idx (0, 0)
      let cert := x.2.getD idx (0, [])
      let Fs := systemPolys x.1 d pair.1 pair.2
      0 < cert.1 ∧ cert.2.length = Fs.length ∧
      (let S := (-Int.ofNat cert.1, []) :: mvSum V cert.2 Fs
       ∀ t ∈ S, mvCoeffAt V S t.2 = 0)) :=
    (primrec_irredCertBody.comp hpack).of_eq fun _ => Iff.rfl
  refine (PrimrecPred.and (Primrec.nat_le.comp (Primrec.const 1) hd)
    (PrimrecPred.and
      (Primrec.eq.comp (Primrec.list_length.comp Primrec.snd)
        (Primrec.list_length.comp hpairs))
      ((PrimrecRel.forall_mem_list hsingle).comp
        (Primrec.list_range.comp (Primrec.list_length.comp hpairs)) Primrec.id))).of_eq fun _ =>
    Iff.rfl

lemma mem_monoms (D : ℕ) (ab : ℕ × ℕ) : ab ∈ monoms D ↔ ab.1 + ab.2 ≤ D := by
  simp only [monoms, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨a, ha, ⟨b, hb, rfl⟩⟩; omega
  · intro h
    exact ⟨ab.1, by omega, ⟨ab.2, by omega, rfl⟩⟩

lemma nodup_monoms (D : ℕ) : (monoms D).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun a _ => List.nodup_range.map fun b₁ b₂ h => (Prod.mk.inj h).2, ?_⟩
  refine List.nodup_range.pairwise_of_forall_ne fun a₁ _ a₂ _ hne => ?_
  dsimp only [Function.onFun]
  rw [List.disjoint_left]
  intro x hx1 hx2
  simp only [List.mem_map] at hx1 hx2
  obtain ⟨b₁, _, rfl⟩ := hx1
  obtain ⟨b₂, _, heq⟩ := hx2
  exact hne (Prod.mk.inj heq).1.symm

lemma monomToFinsupp_singleVar {V idx : ℕ} (hidx : idx < V) :
    monomToFinsupp V (singleVar V idx) = Finsupp.single ⟨idx, hidx⟩ 1 := by
  ext i
  simp only [monomToFinsupp_apply, singleVar, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range i.2, Option.map_some, Option.getD_some, Finsupp.single_apply]
  by_cases h : i.1 = idx
  · have hi : (⟨idx, hidx⟩ : Fin V) = i := Fin.ext h.symm
    simp [h, hi]
  · have hi : (⟨idx, hidx⟩ : Fin V) ≠ i := fun heq => h (congrArg Fin.val heq).symm
    simp [h, hi]

lemma aeval_monomial_singleVar {V idx : ℕ} (hidx : idx < V)
    (v : Fin V → AlgebraicClosure ℚ) :
    MvPolynomial.aeval v (MvPolynomial.monomial (monomToFinsupp V (singleVar V idx)) (1 : ℤ)) =
      v ⟨idx, hidx⟩ := by
  rw [monomToFinsupp_singleVar hidx, MvPolynomial.aeval_monomial]
  simp

lemma list_sum_map_range {α : Type*} [AddCommMonoid α] (n : ℕ) (f : ℕ → α) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i.1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      ih, Fin.sum_univ_castSucc]
    rfl

lemma aeval_monomial_twoVar {V idx₁ idx₂ : ℕ} (h₁ : idx₁ < V) (h₂ : idx₂ < V)
    (v : Fin V → AlgebraicClosure ℚ) :
    MvPolynomial.aeval v (MvPolynomial.monomial (monomToFinsupp V (twoVar V idx₁ idx₂)) (1 : ℤ)) =
      v ⟨idx₁, h₁⟩ * v ⟨idx₂, h₂⟩ := by
  rw [twoVar, monomToFinsupp_mulMonom, monomToFinsupp_singleVar h₁, monomToFinsupp_singleVar h₂,
    MvPolynomial.aeval_monomial, Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  simp

lemma systemPolys_zero_iff (l : List (ℤ × ℕ × ℕ)) {d i₁ i₂ : ℕ}
    (hd : d = (poly l).totalDegree) (hd2 : 2 ≤ d)
    (hi₁ : i₁ < (monoms (d - 1)).length) (hi₂ : i₂ < (monoms (d - 1)).length)
    (v : Fin (2 * (monoms (d - 1)).length + 1) → AlgebraicClosure ℚ) :
    (∀ F ∈ systemPolys l d i₁ i₂, MvPolynomial.aeval v (mvPoly (2 * (monoms (d - 1)).length + 1) F) = 0) ↔
    let K := AlgebraicClosure ℚ
    let ms := monoms (d - 1)
    let n := ms.length
    let g : MvPolynomial (Fin 2) K :=
      ∑ j : Fin n,
        MvPolynomial.monomial (Finsupp.single 0 (ms.getD j.1 (0, 0)).1 +
          Finsupp.single 1 (ms.getD j.1 (0, 0)).2) (v ⟨j.1, by dsimp only [n, ms]; omega⟩)
    let h : MvPolynomial (Fin 2) K :=
      ∑ k : Fin n,
        MvPolynomial.monomial (Finsupp.single 0 (ms.getD k.1 (0, 0)).1 +
          Finsupp.single 1 (ms.getD k.1 (0, 0)).2) (v ⟨n + k.1, by dsimp only [n, ms]; omega⟩)
    v ⟨i₁, by omega⟩ = 1 ∧
    v ⟨n + i₂, by dsimp only [n, ms]; omega⟩ * v ⟨2 * n, by dsimp only [n, ms]; omega⟩ = 1 ∧
    g * h = MvPolynomial.map (Int.castRingHom K) (poly l) := by
  let K := AlgebraicClosure ℚ
  let ms := monoms (d - 1)
  let n := ms.length
  let V := 2 * n + 1
  let g : MvPolynomial (Fin 2) K :=
    ∑ j : Fin n,
      MvPolynomial.monomial (Finsupp.single 0 (ms.getD j.1 (0, 0)).1 +
        Finsupp.single 1 (ms.getD j.1 (0, 0)).2) (v ⟨j.1, by dsimp only [n, ms]; omega⟩)
  let h : MvPolynomial (Fin 2) K :=
    ∑ k : Fin n,
      MvPolynomial.monomial (Finsupp.single 0 (ms.getD k.1 (0, 0)).1 +
        Finsupp.single 1 (ms.getD k.1 (0, 0)).2) (v ⟨n + k.1, by dsimp only [n, ms]; omega⟩)
  have hgh_coeff : ∀ a b : ℕ,
      (g * h).coeff (Finsupp.single 0 a + Finsupp.single 1 b) =
        ∑ j : Fin n, ∑ k : Fin n,
          if (ms.getD j.1 (0, 0)).1 + (ms.getD k.1 (0, 0)).1 = a ∧
             (ms.getD j.1 (0, 0)).2 + (ms.getD k.1 (0, 0)).2 = b then
            v ⟨j.1, by dsimp only [n, ms]; omega⟩ * v ⟨n + k.1, by dsimp only [n, ms]; omega⟩
          else 0 := by
    intro a b
    dsimp only [g, h]
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum, MvPolynomial.coeff_sum, MvPolynomial.monomial_mul_monomial,
      MvPolynomial.coeff_monomial]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    have hadd : (Finsupp.single (0 : Fin 2) (ms.getD j.1 (0, 0)).1 +
          Finsupp.single 1 (ms.getD j.1 (0, 0)).2) +
        (Finsupp.single (0 : Fin 2) (ms.getD k.1 (0, 0)).1 +
          Finsupp.single 1 (ms.getD k.1 (0, 0)).2) =
        Finsupp.single 0 ((ms.getD j.1 (0, 0)).1 + (ms.getD k.1 (0, 0)).1) +
          Finsupp.single 1 ((ms.getD j.1 (0, 0)).2 + (ms.getD k.1 (0, 0)).2) := by
      ext i; fin_cases i <;> simp
    rw [hadd]
    simp only [single0_add_single1_eq_iff]
  have haeval_eq1 : MvPolynomial.aeval v (mvPoly V [(1, singleVar V i₁), (-1, [])]) =
      v ⟨i₁, by omega⟩ - 1 := by
    rw [mvPoly_cons, mvPoly_cons, mvPoly_nil, add_zero, map_add,
      aeval_monomial_singleVar (by dsimp only [V, n, ms]; omega : i₁ < V), monomToFinsupp_nil,
      ← MvPolynomial.C_apply, MvPolynomial.aeval_C]
    simp [sub_eq_add_neg]
  have haeval_eq2 : MvPolynomial.aeval v (mvPoly V [(1, twoVar V (n + i₂) (2 * n)), (-1, [])]) =
      v ⟨n + i₂, by dsimp only [n, ms]; omega⟩ * v ⟨2 * n, by dsimp only [n, ms]; omega⟩ - 1 := by
    rw [mvPoly_cons, mvPoly_cons, mvPoly_nil, add_zero, map_add,
      aeval_monomial_twoVar (by dsimp only [V, n, ms]; omega : n + i₂ < V)
        (by dsimp only [V, n, ms]; omega : 2 * n < V),
      monomToFinsupp_nil, ← MvPolynomial.C_apply, MvPolynomial.aeval_C]
    simp [sub_eq_add_neg]
  have haeval_ab : ∀ ab : ℕ × ℕ,
      MvPolynomial.aeval v (mvPoly V (systemEqAb l ms ab)) =
      -((MvPolynomial.map (Int.castRingHom K) (poly l)).coeff
          (Finsupp.single 0 ab.1 + Finsupp.single 1 ab.2)) +
        (g * h).coeff (Finsupp.single 0 ab.1 + Finsupp.single 1 ab.2) := by
    intro ab
    unfold systemEqAb
    rw [mvPoly_cons, map_add, monomToFinsupp_nil, ← MvPolynomial.C_apply, MvPolynomial.aeval_C]
    have hcoeff_l : (MvPolynomial.map (Int.castRingHom K) (poly l)).coeff
        (Finsupp.single 0 ab.1 + Finsupp.single 1 ab.2) = (coeffAt l ab.1 ab.2 : K) := by
      rw [MvPolynomial.coeff_map, coeffAt_eq]; rfl
    rw [hcoeff_l]
    have hneg : (algebraMap ℤ K) (-coeffAt l ab.1 ab.2) = -(coeffAt l ab.1 ab.2 : K) := by simp
    rw [hneg, hgh_coeff]
    apply congrArg (-(coeffAt l ab.1 ab.2 : K) + ·)
    -- Show aeval of flatMap over List.range n equals Finset sum over Fin n
    have hflat : ∀ (L : List ℕ) (f : ℕ → RawPoly),
        MvPolynomial.aeval v (mvPoly V (L.flatMap f)) =
          (L.map fun x => MvPolynomial.aeval v (mvPoly V (f x))).sum := by
      intro L f
      induction L with
      | nil => simp [mvPoly]
      | cons x L ih => simp [List.flatMap_cons, mvPoly_append, ih]
    rw [hflat, list_sum_map_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hflat, list_sum_map_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold systemTerm
    split_ifs
    · rw [mvPoly_cons, mvPoly_nil, add_zero,
        aeval_monomial_twoVar (by omega : j.1 < V) (by omega : n + k.1 < V)]
    · simp [mvPoly]
  have hgh_deg : ∀ m : Fin 2 →₀ ℕ, m 0 + m 1 > 2 * (d - 1) →
      (g * h).coeff m = 0 ∧ (MvPolynomial.map (Int.castRingHom K) (poly l)).coeff m = 0 := by
    intro m hm
    constructor
    · rw [fin2_finsupp_eq m, hgh_coeff]
      refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_
      rw [ite_eq_right]
      rintro ⟨h0, h1⟩
      have hj_mem : ms.getD j.1 (0, 0) ∈ ms := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j.2, Option.getD_some]
        exact List.getElem_mem j.2
      have hk_mem : ms.getD k.1 (0, 0) ∈ ms := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem k.2, Option.getD_some]
        exact List.getElem_mem k.2
      have hj_le := (mem_monoms (d - 1) _).mp hj_mem
      have hk_le := (mem_monoms (d - 1) _).mp hk_mem
      omega
    · rw [MvPolynomial.coeff_map]
      have hdeg_lt : (poly l).totalDegree < ∑ i ∈ m.support, m i := by
        rw [fin2_finsupp_sum_finset]
        omega
      rw [MvPolynomial.coeff_eq_zero_of_totalDegree_lt hdeg_lt, map_zero]
  simp only [systemPolys, List.mem_cons, List.mem_map, forall_eq_or_imp, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂]
  rw [haeval_eq1, haeval_eq2]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨sub_eq_zero.mp h1, sub_eq_zero.mp h2, ?_⟩
    ext m
    by_cases hm : m 0 + m 1 ≤ 2 * (d - 1)
    · have hmem : (m 0, m 1) ∈ monoms (2 * (d - 1)) := (mem_monoms _ _).mpr hm
      have h0 := h3 (m 0, m 1) hmem
      rw [haeval_ab (m 0, m 1), ← fin2_finsupp_eq] at h0
      exact eq_of_sub_eq_zero (by linear_combination h0)
    · obtain ⟨hgh0, hP0⟩ := hgh_deg m (by omega)
      rw [hgh0, hP0]
  · rintro ⟨h1, h2, hgh⟩
    refine ⟨sub_eq_zero.mpr h1, sub_eq_zero.mpr h2, fun ab _ => ?_⟩
    rw [haeval_ab ab, hgh]
    ring

lemma checkIrredCert_sound {l : List (ℤ × ℕ × ℕ)} {certs : IrredWitness}
    (hw : checkIrredCert l certs) :
    Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)) := by
  obtain ⟨hd1, hlen, hall⟩ := hw
  set d := exactDeg l
  have hd_eq : d = (poly l).totalDegree := exactDeg_eq_totalDegree l
  let K := AlgebraicClosure ℚ
  let P : MvPolynomial (Fin 2) K := MvPolynomial.map (Int.castRingHom K) (poly l)
  have hP_deg : P.totalDegree = d := by
    rw [hd_eq]
    unfold MvPolynomial.totalDegree
    congr 1; ext m
    simp [P, MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]
  have hP0 : P ≠ 0 := by
    intro h0
    rw [h0, MvPolynomial.totalDegree_zero] at hP_deg
    omega
  have hP_nu : ¬ IsUnit P := by
    rw [isUnit_iff_deg_zero_field hP0, hP_deg]
    omega
  refine ⟨hP_nu, fun g h hP_gh => ?_⟩
  have hP_gh_eq : P = g * h := hP_gh
  by_contra hboth
  push Not at hboth
  obtain ⟨hg_nu, hh_nu⟩ := hboth
  have hg0 : g ≠ 0 := fun h0 => hP0 (by rw [hP_gh_eq, h0, zero_mul])
  have hh0 : h ≠ 0 := fun h0 => hP0 (by rw [hP_gh_eq, h0, mul_zero])
  have hg_pos : 0 < g.totalDegree :=
    Nat.pos_of_ne_zero fun h0 => hg_nu ((isUnit_iff_deg_zero_field hg0).mpr h0)
  have hh_pos : 0 < h.totalDegree :=
    Nat.pos_of_ne_zero fun h0 => hh_nu ((isUnit_iff_deg_zero_field hh0).mpr h0)
  have hdeg_add : g.totalDegree + h.totalDegree = d := by
    rw [← MvPolynomial.totalDegree_mul_of_isDomain hg0 hh0, ← hP_gh_eq, hP_deg]
  have hd2 : 2 ≤ d := by omega
  have hg_le : g.totalDegree ≤ d - 1 := by omega
  have hh_le : h.totalDegree ≤ d - 1 := by omega
  have hex_m1 : ∃ m₁ ∈ g.support, 1 ≤ m₁ 0 + m₁ 1 := by
    by_contra hx
    push Not at hx
    have h0 : g.totalDegree = 0 := by
      refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm => ?_)
      rw [fin2_finsupp_sum]; have := hx m hm; omega
    omega
  have hex_m2 : ∃ m₂ ∈ h.support, 1 ≤ m₂ 0 + m₂ 1 := by
    by_contra hx
    push Not at hx
    have h0 : h.totalDegree = 0 := by
      refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm => ?_)
      rw [fin2_finsupp_sum]; have := hx m hm; omega
    omega
  obtain ⟨m₁, hm₁_supp, hm₁_pos⟩ := hex_m1
  obtain ⟨m₂, hm₂_supp, hm₂_pos⟩ := hex_m2
  have hm₁_le : m₁ 0 + m₁ 1 ≤ d - 1 := by
    have := MvPolynomial.le_totalDegree hm₁_supp
    rw [fin2_finsupp_sum] at this
    omega
  have hm₂_le : m₂ 0 + m₂ 1 ≤ d - 1 := by
    have := MvPolynomial.le_totalDegree hm₂_supp
    rw [fin2_finsupp_sum] at this
    omega
  set ms := monoms (d - 1)
  set n := ms.length
  set V := 2 * n + 1
  have hm₁_mem : (m₁ 0, m₁ 1) ∈ ms := (mem_monoms (d - 1) _).mpr hm₁_le
  have hm₂_mem : (m₂ 0, m₂ 1) ∈ ms := (mem_monoms (d - 1) _).mpr hm₂_le
  obtain ⟨i₁, hi₁, hms_i₁⟩ := List.getElem_of_mem hm₁_mem
  obtain ⟨i₂, hi₂, hms_i₂⟩ := List.getElem_of_mem hm₂_mem
  have hgetD_i₁ : ms.getD i₁ (0, 0) = (m₁ 0, m₁ 1) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₁, Option.getD_some, hms_i₁]
  have hgetD_i₂ : ms.getD i₂ (0, 0) = (m₂ 0, m₂ 1) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₂, Option.getD_some, hms_i₂]
  have hi₁_mem : i₁ ∈ nonConstIdx d := by
    simp only [nonConstIdx, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨hi₁, by rw [hgetD_i₁]; exact hm₁_pos⟩
  have hi₂_mem : i₂ ∈ nonConstIdx d := by
    simp only [nonConstIdx, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨hi₂, by rw [hgetD_i₂]; exact hm₂_pos⟩
  have hpair_mem : (i₁, i₂) ∈ nonConstIdxPairs d := by
    simp only [nonConstIdxPairs, List.mem_flatMap, List.mem_map]
    exact ⟨i₁, hi₁_mem, i₂, hi₂_mem, rfl⟩
  obtain ⟨idx, hidx, hpair_get⟩ := List.getElem_of_mem hpair_mem
  have hpair_getD : (nonConstIdxPairs d).getD idx (0, 0) = (i₁, i₂) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some, hpair_get]
  obtain ⟨hcert_pos, hcert_len, hcert_zero⟩ := hall idx (List.mem_range.mpr hidx)
  rw [hpair_getD] at hcert_len hcert_zero
  -- Scale g and h so coeff m₁ g' = 1
  let c₁ : K := g.coeff m₁
  have hc₁ : c₁ ≠ 0 := MvPolynomial.mem_support_iff.mp hm₁_supp
  let g' : MvPolynomial (Fin 2) K := MvPolynomial.C c₁⁻¹ * g
  let h' : MvPolynomial (Fin 2) K := MvPolynomial.C c₁ * h
  have hP_gh' : g' * h' = P := by
    dsimp only [g', h']
    calc MvPolynomial.C c₁⁻¹ * g * (MvPolynomial.C c₁ * h)
        = (MvPolynomial.C c₁⁻¹ * MvPolynomial.C c₁) * (g * h) := by ring
      _ = P := by rw [← map_mul, inv_mul_cancel₀ hc₁, map_one, one_mul, ← hP_gh]
  have hg'_m₁ : g'.coeff m₁ = 1 := by
    simp [g', c₁, MvPolynomial.coeff_C_mul, inv_mul_cancel₀ hc₁]
  have hh'_m₂ : h'.coeff m₂ ≠ 0 := by
    simp only [h', MvPolynomial.coeff_C_mul]
    exact mul_ne_zero hc₁ (MvPolynomial.mem_support_iff.mp hm₂_supp)
  -- Build evaluation vector v : Fin V → K
  let v : Fin V → K := fun j =>
    if h1 : j.1 < n then
      g'.coeff (Finsupp.single 0 (ms.getD j.1 (0, 0)).1 + Finsupp.single 1 (ms.getD j.1 (0, 0)).2)
    else if h2 : j.1 < 2 * n then
      h'.coeff (Finsupp.single 0 (ms.getD (j.1 - n) (0, 0)).1 +
        Finsupp.single 1 (ms.getD (j.1 - n) (0, 0)).2)
    else
      (h'.coeff m₂)⁻¹
  have hg'_sum : (∑ j : Fin n,
      MvPolynomial.monomial (Finsupp.single 0 (ms.getD j.1 (0, 0)).1 +
        Finsupp.single 1 (ms.getD j.1 (0, 0)).2) (v ⟨j.1, by omega⟩)) = g' := by
    ext m
    rw [MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    by_cases hm : m 0 + m 1 ≤ d - 1
    · have hmem : (m 0, m 1) ∈ ms := (mem_monoms (d - 1) _).mpr hm
      obtain ⟨j₀, hj₀, hms_j₀⟩ := List.getElem_of_mem hmem
      have hgetD_j₀ : ms.getD j₀ (0, 0) = (m 0, m 1) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj₀, Option.getD_some, hms_j₀]
      rw [Finset.sum_eq_single (⟨j₀, hj₀⟩ : Fin n)]
      · have heq : Finsupp.single (0 : Fin 2) (ms.getD j₀ (0, 0)).1 +
            Finsupp.single 1 (ms.getD j₀ (0, 0)).2 = m := by
          rw [hgetD_j₀, ← fin2_finsupp_eq]
        simp only [heq, ↓reduceIte]
        have hj₀' : j₀ < n := hj₀
        simp only [v, hj₀', ↓reduceDIte, heq]
      · intro j _ hne
        rw [ite_eq_right]
        intro heq
        exfalso
        apply hne
        have hpair_eq : ms.getD j.1 (0, 0) = ms.getD j₀ (0, 0) := by
          rw [hgetD_j₀]
          have h0 := congrFun (congrArg DFunLike.coe heq) 0
          have h1 := congrFun (congrArg DFunLike.coe heq) 1
          simp only [Finsupp.add_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
            Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add] at h0 h1
          exact Prod.ext h0 h1
        have hget_eq : ms[j.1]'j.2 = ms[j₀]'hj₀ := by
          simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j.2,
            List.getElem?_eq_getElem hj₀] using hpair_eq
        exact Fin.ext ((List.Nodup.getElem_inj_iff (nodup_monoms (d - 1))).mp hget_eq)
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero]
      · symm
        have hdeg_g' : g'.totalDegree ≤ d - 1 := by
          have hC0 : (MvPolynomial.C c₁⁻¹ : MvPolynomial (Fin 2) K) ≠ 0 := by
            simp [inv_ne_zero hc₁]
          rw [MvPolynomial.totalDegree_mul_of_isDomain hC0 hg0, MvPolynomial.totalDegree_C, zero_add]
          exact hg_le
        refine MvPolynomial.coeff_eq_zero_of_totalDegree_lt ?_
        rw [fin2_finsupp_sum_finset]
        omega
      · intro j _
        rw [ite_eq_right]
        intro heq
        exfalso
        have hj_mem : ms.getD j.1 (0, 0) ∈ ms := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j.2, Option.getD_some]
          exact List.getElem_mem j.2
        have hj_le := (mem_monoms (d - 1) _).mp hj_mem
        have h0 := congrFun (congrArg DFunLike.coe heq) 0
        have h1 := congrFun (congrArg DFunLike.coe heq) 1
        simp only [Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
          Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add] at h0 h1
        omega
  have hh'_sum : (∑ k : Fin n,
      MvPolynomial.monomial (Finsupp.single 0 (ms.getD k.1 (0, 0)).1 +
        Finsupp.single 1 (ms.getD k.1 (0, 0)).2) (v ⟨n + k.1, by omega⟩)) = h' := by
    ext m
    rw [MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    by_cases hm : m 0 + m 1 ≤ d - 1
    · have hmem : (m 0, m 1) ∈ ms := (mem_monoms (d - 1) _).mpr hm
      obtain ⟨k₀, hk₀, hms_k₀⟩ := List.getElem_of_mem hmem
      have hgetD_k₀ : ms.getD k₀ (0, 0) = (m 0, m 1) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk₀, Option.getD_some, hms_k₀]
      rw [Finset.sum_eq_single (⟨k₀, hk₀⟩ : Fin n)]
      · have heq : Finsupp.single (0 : Fin 2) (ms.getD k₀ (0, 0)).1 +
            Finsupp.single 1 (ms.getD k₀ (0, 0)).2 = m := by
          rw [hgetD_k₀, ← fin2_finsupp_eq]
        simp only [heq, ↓reduceIte]
        have hnot1 : ¬ (n + k₀ < n) := by omega
        have hlt2 : n + k₀ < 2 * n := by omega
        simp only [v, hnot1, hlt2, ↓reduceDIte, Nat.add_sub_cancel_left, heq]
      · intro k _ hne
        rw [ite_eq_right]
        intro heq
        exfalso
        apply hne
        have hpair_eq : ms.getD k.1 (0, 0) = ms.getD k₀ (0, 0) := by
          rw [hgetD_k₀]
          have h0 := congrFun (congrArg DFunLike.coe heq) 0
          have h1 := congrFun (congrArg DFunLike.coe heq) 1
          simp only [Finsupp.add_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
            Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add] at h0 h1
          exact Prod.ext h0 h1
        have hget_eq : ms[k.1]'k.2 = ms[k₀]'hk₀ := by
          simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem k.2,
            List.getElem?_eq_getElem hk₀] using hpair_eq
        exact Fin.ext ((List.Nodup.getElem_inj_iff (nodup_monoms (d - 1))).mp hget_eq)
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero]
      · symm
        have hdeg_h' : h'.totalDegree ≤ d - 1 := by
          have hC0 : (MvPolynomial.C c₁ : MvPolynomial (Fin 2) K) ≠ 0 := by simp [hc₁]
          rw [MvPolynomial.totalDegree_mul_of_isDomain hC0 hh0, MvPolynomial.totalDegree_C, zero_add]
          exact hh_le
        refine MvPolynomial.coeff_eq_zero_of_totalDegree_lt ?_
        rw [fin2_finsupp_sum_finset]
        omega
      · intro k _
        rw [ite_eq_right]
        intro heq
        exfalso
        have hk_mem : ms.getD k.1 (0, 0) ∈ ms := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem k.2, Option.getD_some]
          exact List.getElem_mem k.2
        have hk_le := (mem_monoms (d - 1) _).mp hk_mem
        have h0 := congrFun (congrArg DFunLike.coe heq) 0
        have h1 := congrFun (congrArg DFunLike.coe heq) 1
        simp only [Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
          Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add] at h0 h1
        omega
  have hv_sol : ∀ F ∈ systemPolys l d i₁ i₂, MvPolynomial.aeval v (mvPoly V F) = 0 := by
    rw [systemPolys_zero_iff l hd_eq hd2 hi₁ hi₂ v]
    refine ⟨?_, ?_, ?_⟩
    · change v ⟨i₁, by omega⟩ = 1
      have hi₁' : i₁ < n := hi₁
      simp only [v, hi₁', ↓reduceDIte, hgetD_i₁, ← fin2_finsupp_eq, hg'_m₁]
    · change v ⟨n + i₂, by omega⟩ * v ⟨2 * n, by omega⟩ = 1
      have hnot1 : ¬ (n + i₂ < n) := by omega
      have hlt2 : n + i₂ < 2 * n := by omega
      have hnot3 : ¬ (2 * n < n) := by omega
      have hnot4 : ¬ (2 * n < 2 * n) := by omega
      simp only [v, hnot1, hlt2, hnot3, hnot4, ↓reduceDIte, Nat.add_sub_cancel_left, hgetD_i₂,
        ← fin2_finsupp_eq, mul_inv_cancel₀ hh'_m₂]
    · rw [hg'_sum, hh'_sum, hP_gh']
  -- Evaluate the Nullstellensatz certificate at v to get -(cert.1 : K) = 0
  set cert := certs.getD idx (0, [])
  set Fs := systemPolys l d i₁ i₂
  have hcert_mv : mvPoly V ((-Int.ofNat cert.1, []) :: mvSum V cert.2 Fs) = 0 :=
    (mvPoly_eq_zero_iff V _).mpr hcert_zero
  have hev := congrArg (MvPolynomial.aeval v) hcert_mv
  rw [mvPoly_cons, monomToFinsupp_nil, ← MvPolynomial.C_apply, map_add, MvPolynomial.aeval_C,
    mvPoly_mvSum, map_list_sum, map_zero] at hev
  have hsum_zero : ((List.range cert.2.length).map fun j =>
      MvPolynomial.aeval v (mvPoly V (cert.2.getD j []) * mvPoly V (Fs.getD j []))).sum = 0 := by
    refine List.sum_eq_zero fun x hx => ?_
    simp only [List.mem_map, List.mem_range] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    rw [map_mul]
    have hj_Fs : j < Fs.length := hcert_len ▸ hj
    have hF_mem : Fs.getD j [] ∈ Fs := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_Fs, Option.getD_some]
      exact List.getElem_mem hj_Fs
    rw [hv_sol _ hF_mem, mul_zero]
  simp only [List.map_map] at hev
  change (algebraMap ℤ K) (-Int.ofNat cert.1) +
      ((List.range cert.2.length).map fun j =>
        MvPolynomial.aeval v (mvPoly V (cert.2.getD j []) * mvPoly V (Fs.getD j []))).sum = 0 at hev
  rw [hsum_zero, add_zero] at hev
  have hpos_K : ((cert.1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hcert_pos)
  apply hpos_K
  simpa using hev

lemma checkIrredCert_complete {l : List (ℤ × ℕ × ℕ)}
    (hpQ : Irreducible (MvPolynomial.map (Int.castRingHom ℚ) (poly l)))
    (hP_irred : Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l))) :
    ∃ certs : IrredWitness, checkIrredCert l certs := by
  classical
  set d := exactDeg l
  have hd_eq : d = (poly l).totalDegree := exactDeg_eq_totalDegree l
  let K := AlgebraicClosure ℚ
  let P : MvPolynomial (Fin 2) K := MvPolynomial.map (Int.castRingHom K) (poly l)
  have hP_deg : P.totalDegree = d := by
    rw [hd_eq]
    unfold MvPolynomial.totalDegree
    congr 1; ext m
    simp [P, MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]
  have hd1 : 1 ≤ d := by
    have hP0 : P ≠ 0 := hP_irred.ne_zero
    exact Nat.pos_of_ne_zero fun h0 => hP_irred.not_isUnit
      ((isUnit_iff_deg_zero_field hP0).mpr (by omega))
  set ms := monoms (d - 1)
  set n := ms.length
  set V := 2 * n + 1
  set pairs := nonConstIdxPairs d
  have hsingle_cert : ∀ pair ∈ pairs,
      ∃ cert : ℕ × List RawPoly,
        let Fs := systemPolys l d pair.1 pair.2
        0 < cert.1 ∧ cert.2.length = Fs.length ∧
        ∀ t ∈ (-Int.ofNat cert.1, []) :: mvSum V cert.2 Fs,
          mvCoeffAt V ((-Int.ofNat cert.1, []) :: mvSum V cert.2 Fs) t.2 = 0 := by
    intro pair hpair
    simp only [pairs, nonConstIdxPairs, nonConstIdx, List.mem_flatMap, List.mem_map,
      List.mem_filter, List.mem_range, decide_eq_true_eq] at hpair
    obtain ⟨i₁, ⟨hi₁, hdeg₁⟩, ⟨i₂, ⟨hi₂, hdeg₂⟩, rfl⟩⟩ := hpair
    change i₁ < ms.length at hi₁
    change i₂ < ms.length at hi₂
    change 1 ≤ (ms.getD i₁ (0, 0)).1 + (ms.getD i₁ (0, 0)).2 at hdeg₁
    change 1 ≤ (ms.getD i₂ (0, 0)).1 + (ms.getD i₂ (0, 0)).2 at hdeg₂
    have hd2 : 2 ≤ d := by
      have hm₁_mem : ms.getD i₁ (0, 0) ∈ ms := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₁, Option.getD_some]
        exact List.getElem_mem hi₁
      have hm₁_le := (mem_monoms (d - 1) _).mp hm₁_mem
      omega
    set Fs := systemPolys l d i₁ i₂
    let fQ : Fin Fs.length → MvPolynomial (Fin V) ℚ := fun j =>
      MvPolynomial.map (Int.castRingHom ℚ) (mvPoly V (Fs[j.1]'j.2))
    let I : Ideal (MvPolynomial (Fin V) ℚ) := Ideal.span (Set.range fQ)
    have hzeroLocus : MvPolynomial.zeroLocus K I = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro v hv
      have hsol : ∀ F ∈ Fs, MvPolynomial.aeval v (mvPoly V F) = 0 := by
        intro F hF
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hF
        have hmemI : fQ ⟨j, hj⟩ ∈ I := Ideal.subset_span ⟨⟨j, hj⟩, rfl⟩
        have hv0 := hv (fQ ⟨j, hj⟩) hmemI
        have hcomp : MvPolynomial.aeval v (fQ ⟨j, hj⟩) =
            MvPolynomial.aeval v (mvPoly V (Fs[j]'hj)) := by
          dsimp only [fQ]
          rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
          rfl
        rwa [← hcomp]
      rw [systemPolys_zero_iff l hd_eq hd2 hi₁ hi₂ v] at hsol
      obtain ⟨hv1, hv2, hgh⟩ := hsol
      set g : MvPolynomial (Fin 2) K :=
        ∑ j : Fin n,
          MvPolynomial.monomial (Finsupp.single 0 (ms.getD j.1 (0, 0)).1 +
            Finsupp.single 1 (ms.getD j.1 (0, 0)).2) (v ⟨j.1, by omega⟩)
      set h : MvPolynomial (Fin 2) K :=
        ∑ k : Fin n,
          MvPolynomial.monomial (Finsupp.single 0 (ms.getD k.1 (0, 0)).1 +
            Finsupp.single 1 (ms.getD k.1 (0, 0)).2) (v ⟨n + k.1, by omega⟩)
      have hg_coeff : g.coeff (Finsupp.single 0 (ms.getD i₁ (0, 0)).1 +
          Finsupp.single 1 (ms.getD i₁ (0, 0)).2) = 1 := by
        dsimp only [g]
        rw [MvPolynomial.coeff_sum]
        simp only [MvPolynomial.coeff_monomial, single0_add_single1_eq_iff]
        rw [Finset.sum_eq_single (⟨i₁, hi₁⟩ : Fin n)]
        · simp [hv1]
        · intro j _ hne
          rw [if_neg]
          rintro ⟨h0, h1⟩
          apply hne
          have hget : ms[j.1]'j.2 = ms[i₁]'hi₁ := by
            have hp : ms.getD j.1 (0, 0) = ms.getD i₁ (0, 0) := Prod.ext h0 h1
            simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j.2,
              List.getElem?_eq_getElem hi₁] using hp
          exact Fin.ext ((List.Nodup.getElem_inj_iff (nodup_monoms (d - 1))).mp hget)
        · intro h; exact absurd (Finset.mem_univ _) h
      have hh_coeff : h.coeff (Finsupp.single 0 (ms.getD i₂ (0, 0)).1 +
          Finsupp.single 1 (ms.getD i₂ (0, 0)).2) ≠ 0 := by
        dsimp only [h]
        rw [MvPolynomial.coeff_sum]
        simp only [MvPolynomial.coeff_monomial, single0_add_single1_eq_iff]
        rw [Finset.sum_eq_single (⟨i₂, hi₂⟩ : Fin n)]
        · simp only [and_self, ↓reduceIte]
          intro h0
          rw [h0, zero_mul] at hv2
          exact zero_ne_one hv2
        · intro k _ hne
          rw [if_neg]
          rintro ⟨h0, h1⟩
          apply hne
          have hget : ms[k.1]'k.2 = ms[i₂]'hi₂ := by
            have hp : ms.getD k.1 (0, 0) = ms.getD i₂ (0, 0) := Prod.ext h0 h1
            simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem k.2,
              List.getElem?_eq_getElem hi₂] using hp
          exact Fin.ext ((List.Nodup.getElem_inj_iff (nodup_monoms (d - 1))).mp hget)
        · intro h; exact absurd (Finset.mem_univ _) h
      have hg_nu : ¬ IsUnit g := by
        have hg0 : g ≠ 0 := fun h0 => by rw [h0] at hg_coeff; simp at hg_coeff
        rw [isUnit_iff_deg_zero_field hg0]
        have hmem : Finsupp.single (0 : Fin 2) (ms.getD i₁ (0, 0)).1 +
            Finsupp.single 1 (ms.getD i₁ (0, 0)).2 ∈ g.support := by
          rw [MvPolynomial.mem_support_iff, hg_coeff]; exact one_ne_zero
        have hle := MvPolynomial.le_totalDegree hmem
        simp only [fin2_finsupp_sum, Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
          Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add] at hle
        omega
      have hh_nu : ¬ IsUnit h := by
        have hh0 : h ≠ 0 := fun h0 => hh_coeff (by rw [h0]; simp)
        rw [isUnit_iff_deg_zero_field hh0]
        have hmem : Finsupp.single (0 : Fin 2) (ms.getD i₂ (0, 0)).1 +
            Finsupp.single 1 (ms.getD i₂ (0, 0)).2 ∈ h.support :=
          MvPolynomial.mem_support_iff.mpr hh_coeff
        have hle := MvPolynomial.le_totalDegree hmem
        simp only [fin2_finsupp_sum, Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
          Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add] at hle
        omega
      rcases hP_irred.isUnit_or_isUnit hgh.symm with h1 | h2
      · exact hg_nu h1
      · exact hh_nu h2
    have hone_mem : (1 : MvPolynomial (Fin V) ℚ) ∈ I := by
      have hrad : I.radical = ⊤ := by
        rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := K), hzeroLocus,
          MvPolynomial.vanishingIdeal_empty]
      have h1rad : (1 : MvPolynomial (Fin V) ℚ) ∈ I.radical := by rw [hrad]; trivial
      obtain ⟨k, hk⟩ := h1rad
      simpa using hk
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hone_mem
    have hsum_Q : ∑ j : Fin Fs.length, c j * fQ j = 1 := by
      rw [← hc, Finsupp.sum_fintype _ _ (fun _ => by simp)]
      rfl
    have hclear : ∀ j : Fin Fs.length, ∃ (D : ℕ) (qZ : MvPolynomial (Fin V) ℤ),
        0 < D ∧ MvPolynomial.map (Int.castRingHom ℚ) qZ = MvPolynomial.C (D : ℚ) * c j :=
      fun j => clear_denom_mv (c j)
    let N_val : ℕ := ∏ j : Fin Fs.length, (hclear j).choose
    have hN_pos : 0 < N_val :=
      Finset.prod_pos fun j _ => (hclear j).choose_spec.choose_spec.1
    let QZ : Fin Fs.length → MvPolynomial (Fin V) ℤ := fun j =>
      MvPolynomial.C (Int.ofNat (N_val / (hclear j).choose)) * (hclear j).choose_spec.choose
    have hsum_Z : ∑ j : Fin Fs.length, QZ j * mvPoly V (Fs[j.1]'j.2) = MvPolynomial.C (N_val : ℤ) := by
      apply MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
      rw [map_sum, MvPolynomial.map_C]
      simp only [map_mul, Int.coe_castRingHom, Int.cast_natCast]
      have hterm : ∀ j : Fin Fs.length,
          MvPolynomial.map (Int.castRingHom ℚ) (QZ j) * fQ j =
            MvPolynomial.C (N_val : ℚ) * (c j * fQ j) := fun j => by
        dsimp only [QZ]
        rw [map_mul, MvPolynomial.map_C, (hclear j).choose_spec.choose_spec.2]
        have hdvd : (hclear j).choose ∣ N_val := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
        have hN_eq : (N_val : ℚ) = ((N_val / (hclear j).choose : ℕ) : ℚ) * ((hclear j).choose : ℚ) := by
          exact_mod_cast (Nat.div_mul_cancel hdvd).symm
        simp only [Int.coe_castRingHom, Int.ofNat_eq_natCast, Int.cast_natCast]
        rw [hN_eq, map_mul]
        ring
      change ∑ j : Fin Fs.length, MvPolynomial.map (Int.castRingHom ℚ) (QZ j) * fQ j = _
      rw [Finset.sum_congr rfl (fun j _ => hterm j), ← Finset.mul_sum, hsum_Q, mul_one]
    let Qs : List RawPoly := (List.finRange Fs.length).map fun j => toRawPoly V (QZ j)
    refine ⟨(N_val, Qs), hN_pos, by simp [Qs], ?_⟩
    rw [← mvPoly_eq_zero_iff]
    rw [mvPoly_cons, monomToFinsupp_nil, ← MvPolynomial.C_apply, mvPoly_mvSum]
    have hlen_Qs : Qs.length = Fs.length := by simp [Qs]
    dsimp only
    rw [hlen_Qs, list_sum_map_range]
    have hterm_eq : ∀ j : Fin Fs.length,
        mvPoly V (Qs.getD j.1 []) * mvPoly V (Fs.getD j.1 []) =
          QZ j * mvPoly V (Fs[j.1]'j.2) := fun j => by
      have hQ : Qs.getD j.1 [] = toRawPoly V (QZ j) := by
        have hjQ : j.1 < Qs.length := by simpa [hlen_Qs] using j.2
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjQ, Option.getD_some]
        simp [Qs]
      have hF : Fs.getD j.1 [] = Fs[j.1]'j.2 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j.2, Option.getD_some]
      rw [hQ, hF, mvPoly_toRawPoly]
    simp only [hterm_eq, hsum_Z, Int.ofNat_eq_natCast, map_neg]
    ring
  let certs : IrredWitness :=
    pairs.map fun pair =>
      if h : pair ∈ pairs then (hsingle_cert pair h).choose else (0, [])
  refine ⟨certs, ?_⟩
  change 1 ≤ d ∧ certs.length = pairs.length ∧
    ∀ idx ∈ List.range pairs.length,
      let pair := pairs.getD idx (0, 0)
      let cert := certs.getD idx (0, [])
      let Fs := systemPolys l d pair.1 pair.2
      0 < cert.1 ∧ cert.2.length = Fs.length ∧
      (let S := (-Int.ofNat cert.1, []) :: mvSum V cert.2 Fs
       ∀ t ∈ S, mvCoeffAt V S t.2 = 0)
  refine ⟨hd1, by simp [certs], ?_⟩
  intro idx hidx
  have hidx_lt : idx < pairs.length := List.mem_range.mp hidx
  have hpair_mem : pairs.getD idx (0, 0) ∈ pairs := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt, Option.getD_some]
    exact List.getElem_mem hidx_lt
  have hcert_eq : certs.getD idx (0, []) =
      (hsingle_cert (pairs.getD idx (0, 0)) hpair_mem).choose := by
    have hjc : idx < certs.length := by simpa [certs] using hidx_lt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjc, Option.getD_some]
    simp only [certs, List.getElem_map]
    have hpair_eq : pairs[idx]'hidx_lt = pairs.getD idx (0, 0) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt, Option.getD_some]
    simp only [hpair_eq, hpair_mem, ↓reduceDIte]
  have hspec := (hsingle_cert (pairs.getD idx (0, 0)) hpair_mem).choose_spec
  dsimp only
  rw [hcert_eq]
  exact hspec


end HilbertSingularDecisionAux
