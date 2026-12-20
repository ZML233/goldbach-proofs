import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleRelDDefs
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleTopDDefs

/- FreeADual -/
section
/-!
# Dual rows for an integral interpolation chart

Evaluation rows replace the first coordinates. The remaining coordinates
record the high coefficients of a polynomial. A column of the inverse
comes from adding a low-degree interpolant to a monomial.
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD.Coordinates

open TgfqtLongProof.Polar Dwork Finset Polynomial
open scoped Classical

variable {n : ℕ} {E : Finset (Fin n)} {v : Fin n → ℂ_[2]}

def bounded (f : ℂ_[2][X]) : Prop := ∀ i, ‖f.coeff i‖ ≤ 1

theorem sub_bound {a b : ℂ_[2]} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a - b‖ ≤ 1 :=
  by
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha (by simpa using hb))

theorem bounded.mul {f g : ℂ_[2][X]} (hf : bounded f) (hg : bounded g) :
    bounded (f*g) := by
  intro i
  rw [coeff_mul]
  apply norm_sum_le_of_forall_le _ _ zero_le_one
  intro x _
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hf _)).trans (hg _)

theorem bound_const {c : ℂ_[2]} (hc : ‖c‖ ≤ 1) : bounded (C c) := by
  intro i
  rw [coeff_C]
  split <;> simp [hc]

theorem bound_X (j : ℕ) : bounded ((X : ℂ_[2][X]) ^ j) := by
  intro i
  rw [coeff_X_pow]
  split <;> simp

theorem bound_basis (hv : ∀ i, ‖v i‖ ≤ 1)
    (hs : ∀ i ∈ E, ∀ j ∈ E, i ≠ j → ‖v i - v j‖ = 1)
    (i : Fin n) (hi : i ∈ E) : bounded (Lagrange.basis E v i) := by
  have h (T : Finset (Fin n)) (hT : T ⊆ E.erase i) :
      bounded (∏ j ∈ T, Lagrange.basisDivisor (v i) (v j)) := by
    induction T using Finset.induction_on with
    | empty => simpa using bound_X 0
    | @insert j T hj ih =>
      rw [prod_insert hj]
      obtain ⟨hne,hj'⟩ := mem_erase.mp (hT (mem_insert_self ..))
      refine bounded.mul ?_ (ih fun _ h => hT (mem_insert_of_mem h))
      rw [Lagrange.basisDivisor]
      apply bounded.mul (bound_const (by rw [norm_inv,hs i hi j hj' hne.symm,inv_one]))
      intro k
      rw [coeff_sub]
      exact sub_bound (by simpa using bound_X 1 k) (bound_const (hv j) k)
  exact h _ (Subset.refl _)

def adjustAt (v : Fin n → ℂ_[2]) (j i : Fin n) : ℂ_[2] :=
  (if i = j then 1 else 0) - v i ^ j.val

def column (E : Finset (Fin n)) (v : Fin n → ℂ_[2]) (j : Fin n) : ℂ_[2][X] :=
  X ^ j.val + Lagrange.interpolate E v (adjustAt v j)

theorem bound_column (hv : ∀ i, ‖v i‖ ≤ 1)
    (hs : ∀ i ∈ E, ∀ j ∈ E, i ≠ j → ‖v i - v j‖ = 1)
    (j : Fin n) : bounded (column E v j) := by
  intro k
  rw [column,coeff_add]
  apply (IsUltrametricDist.norm_add_le_max ..).trans
  refine max_le (bound_X _ _) ?_
  rw [Lagrange.interpolate_apply,finsetSum_coeff]
  apply norm_sum_le_of_forall_le _ _ zero_le_one
  intro i hi
  refine (bounded.mul (bound_const ?_) (bound_basis hv hs i hi)) k
  exact sub_bound (by split <;> simp) (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hv i))

theorem degree_column (hv : Set.InjOn v ↑E) (j : Fin n) : (column E v j).degree < n := by
  rw [column]
  apply (degree_add_le ..).trans_lt
  refine max_lt ?_ ((Lagrange.degree_interpolate_lt _ hv).trans_le ?_)
  · rw [degree_X_pow];exact Nat.cast_lt.mpr j.isLt
  exact Nat.cast_le.mpr ((card_le_univ _).trans (Fintype.card_fin n).le)

def rows (E : Finset (Fin n)) (v : Fin n → ℂ_[2]) (i : Fin n) : Row 2 (Fin n) :=
  fun k => if i ∈ E then v i ^ k.val else if k = i then 1 else 0

def dualRows (E : Finset (Fin n)) (v : Fin n → ℂ_[2]) (j : Fin n) : Row 2 (Fin n) :=
  fun k => (column E v j).coeff k.val

theorem norm_rows (E : Finset (Fin n)) (hv : ∀ i, ‖v i‖ ≤ 1) (i : Fin n) :
    ‖rows E v i‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro k
  unfold rows
  split
  · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hv i)
  split <;> simp

theorem norm_dual (hv : ∀ i, ‖v i‖ ≤ 1)
    (hs : ∀ i ∈ E, ∀ j ∈ E, i ≠ j → ‖v i - v j‖ = 1) (j : Fin n) :
    ‖dualRows E v j‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k => bound_column hv hs j k.val

theorem eval_degree {m : ℕ} {f : ℂ_[2][X]} (hf : f.degree < m) (x : ℂ_[2]) :
    f.eval x = ∑ i : Fin m, f.coeff i.val * x ^ i.val := by
  by_cases h : f = 0
  · simp [h]
  rw [degree_eq_natDegree h] at hf
  rw [eval_eq_sum_range' (Nat.cast_lt.mp hf)]
  exact (Fin.sum_univ_eq_sum_range (fun i => f.coeff i * x ^ i) m).symm

theorem paired_dual (hE : ∀ i : Fin n, i ∈ E ↔ i.val < E.card) (hv : Set.InjOn v ↑E) :
    paired (rows E v) (dualRows E v) univ univ := by
  intro i _ j _
  rw [dotProduct]
  by_cases hi : i ∈ E
  · simp only [rows,hi,ite_true,dualRows]
    simp_rw [mul_comm (v i ^ _)]
    rw [← eval_degree (degree_column hv j),column,eval_add,eval_pow,eval_X,
      Lagrange.eval_interpolate_at_node _ hv hi,adjustAt]
    ring
  have hk : E.card ≤ i.val := not_lt.mp (mt (hE i).mpr hi)
  have hh := (degree_lt_iff_coeff_zero _ _).mp
    (Lagrange.degree_interpolate_lt (adjustAt v j) hv) i.val hk
  simp [rows,hi,ite_mul,dualRows]
  rw [column,coeff_add,hh,add_zero,coeff_X_pow]
  simp [Fin.val_inj]

end ChowlaAndTwinPrimeOverFqT.Pole.RelD.Coordinates
end
end

/- FreeASub -/
section
/-!
# Integral changes of the relative coordinates

The distinguished coordinate is fixed. The translations may be arbitrary
integral affine polynomials in that coordinate.
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD.Coordinates

open TgfqtLongProof.Polar TgfqtLongProof.Polar.Forms Finset MvPolynomial
open scoped Classical

variable {n : ℕ}

abbrev Rows (n : ℕ) := Fin n → Row 2 (Fin n)

def transpose (a : Rows n) : Rows n := fun i j => a j i

theorem reverse_paired {a b : Rows n} (h : paired a b univ univ) :
    paired (transpose b) (transpose a) univ univ := by
  let A : Matrix (Fin n) (Fin n) ℂ_[2] := Matrix.of a
  let B : Matrix (Fin n) (Fin n) ℂ_[2] := Matrix.of (transpose b)
  have hab : A * B = 1 := by
    ext i j
    rw [Matrix.mul_apply,Matrix.one_apply]
    exact h i (mem_univ _) j (mem_univ _)
  have hba := mul_eq_one_comm.mp hab
  intro i _ j _
  have he := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ_[2] => M i j) hba
  rw [Matrix.mul_apply,Matrix.one_apply] at he
  exact he

theorem norm_transpose {a : Rows n} (ha : ∀ i, ‖a i‖ ≤ 1) (i : Fin n) :
    ‖transpose a i‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j =>
    (pi_norm_le_iff_of_nonneg zero_le_one).mp (ha j) i

def linear (a : Rows n) (f : Fin n → RingPoly n) (i : Fin n) : RingPoly n :=
  ∑ j, C (a i j) * f j

theorem linear_comp {a b : Rows n} (h : paired a b univ univ)
    (f : Fin n → RingPoly n) (i : Fin n) :
    linear a (linear (transpose b) f) i = f i := by
  unfold linear
  simp_rw [mul_sum,← mul_assoc]
  rw [sum_comm]
  calc
    _ = ∑ j, C (if i = j then 1 else (0 : ℂ_[2])) * f j := by
      apply sum_congr rfl
      intro j _
      rw [← sum_mul,← h i (mem_univ _) j (mem_univ _),dotProduct,map_sum]
      simp only [map_mul,transpose]
    _ = _ := by simp [apply_ite C,ite_mul]

theorem tame_linear {a : Rows n} {f : Fin n → RingPoly n} (ha : ∀ i, ‖a i‖ ≤ 1)
    (hf : ∀ i, Tame (f i) 1 1) (i : Fin n) : Tame (linear a f i) 1 1 := by
  refine Tame.tsum _ _ zero_le_one (fun j _ => ?_)
  have h := (pi_norm_le_iff_of_nonneg zero_le_one).mp (ha i) j
  simpa only [one_mul,zero_add] using (Tame.const (n:=0) h).mul (hf j)

theorem tame_sub {f g : RingPoly n} (hf : Tame f 1 1) (hg : Tame g 1 1) :
    Tame (f-g) 1 1 := by
  rw [sub_eq_add_neg]
  apply hf.add
  simpa using hg.smul (-1)

variable (a b : Rows n) (d : Fin n → RingPoly n)

def chartL : Var n → RingPoly n
  | none => X none
  | some i => d i + linear a (fun k => X (some k)) i

def chartBack : Var n → RingPoly n
  | none => X none
  | some k => linear (transpose b) (fun i => X (some i) - d i) k

theorem tame_L (ha : ∀ i, ‖a i‖ ≤ 1) (hd : ∀ i, Tame (d i) 1 1) :
    ∀ i, Tame (chartL a d i) 1 1 := by
  rintro (_|i)
  · exact Tame.variable' _
  exact (hd i).add (tame_linear ha (fun _ => Tame.variable' _) i)

theorem tame_back (hb : ∀ i, ‖b i‖ ≤ 1) (hd : ∀ i, Tame (d i) 1 1) :
    ∀ i, Tame (chartBack b d i) 1 1 := by
  rintro (_|k)
  · exact Tame.variable' _
  exact tame_linear (norm_transpose hb) (fun i => tame_sub (Tame.variable' _) (hd i)) k

theorem bind_linear (f : Fin n → RingPoly n) (g : Var n → RingPoly n) (i : Fin n) :
    bind₁ g (linear a f i) = linear a (fun k => bind₁ g (f k)) i := by
  simp [linear]

theorem left (h : paired a b univ univ) (hd : ∀ i, bind₁ (chartL a d) (d i) = d i) :
    ∀ i, bind₁ (chartL a d) (chartBack b d i) = X i := by
  rintro (_|k)
  · rw [chartBack,bind₁_X_right,chartL]
  rw [chartBack,bind_linear]
  simp only [map_sub,bind₁_X_right,hd,chartL,add_sub_cancel_left]
  exact linear_comp (reverse_paired h) (fun i => X (some i)) k

theorem right (h : paired a b univ univ) (hd : ∀ i, bind₁ (chartBack b d) (d i) = d i) :
    ∀ i, bind₁ (chartBack b d) (chartL a d i) = X i := by
  rintro (_|k)
  · rw [chartL,bind₁_X_right,chartBack]
  rw [chartL,map_add,hd,bind_linear]
  simp only [bind₁_X_right,chartBack,linear_comp h,add_sub_cancel]

theorem derivative (hd : ∀ i j, pderiv (some j) (d i) = 0) (i j : Fin n) :
    pderiv (some j) (chartL a d (some i)) = C (a i j) := by
  simp [chartL,linear,hd,map_sum,pderiv_X,Pi.single_apply,mul_ite]

end ChowlaAndTwinPrimeOverFqT.Pole.RelD.Coordinates
end
end

/- FreeAWitness -/
section
/-!
# Interpolation away from any omitted equation

A point of the intersection on a face can be chosen off any one further
hyperplane. This includes full faces since the parameter gives one more
coefficient for interpolation.
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD.Coordinates

open TgfqtLongProof.Polar.Forms Finset MvPolynomial
open scoped Classical

variable {n K : ℕ} {S : Finset (Fin K)} {β u : Fin K → ℂ_[2]}

theorem witness_poly (hd : Function.Injective (fun j => (β j,u j))) (hs : admissible n β S)
    {j : Fin K} (hj : j ∉ S) :
    ∃ f : Polynomial ℂ_[2], f.degree < ((n+1 : ℕ) : WithBot ℕ) ∧
      (∀ i ∈ S, f.eval (β i) = -u i) ∧ f.eval (β j) ≠ -u j := by
  by_cases hm : β j ∈ β '' (↑S : Set (Fin K))
  · obtain ⟨i,hi,hij⟩ := hm
    let v := fun i => -u i
    refine ⟨Lagrange.interpolate S β v,
      (Lagrange.degree_interpolate_lt v hs.2).trans_le
        (Nat.cast_le.mpr (hs.1.trans (Nat.le_succ _))),
      fun k hk => Lagrange.eval_interpolate_at_node v hs.2 hk,?_⟩
    rw [← hij,Lagrange.eval_interpolate_at_node v hs.2 hi]
    intro he
    exact hj (hd (Prod.ext hij (neg_inj.mp he)) ▸ hi)
  have hb : Set.InjOn β ↑(insert j S) := by
    rw [coe_insert, Set.injOn_insert (show j ∉ (↑S : Set _) from hj)]
    exact ⟨hs.2,hm⟩
  let v := fun i => if i = j then 1 - u i else -u i
  refine ⟨Lagrange.interpolate (insert j S) β v,
    (Lagrange.degree_interpolate_lt v hb).trans_le (Nat.cast_le.mpr ?_),?_,?_⟩
  · rw [card_insert_of_notMem hj]
    exact Nat.succ_le_succ hs.1
  · intro i hi
    rw [Lagrange.eval_interpolate_at_node v hb (mem_insert_of_mem hi)]
    exact ite_eq_right (ne_of_mem_of_not_mem hi hj)
  rw [Lagrange.eval_interpolate_at_node v hb (mem_insert_self ..)]
  simp [v,sub_eq_add_neg]

def point (n : ℕ) (f : Polynomial ℂ_[2]) : Var n → ℂ_[2]
  | none => f.coeff n
  | some i => f.coeff i.val

theorem at_point {f : Polynomial ℂ_[2]} (hf : f.degree < ((n+1 : ℕ) : WithBot ℕ))
    (j : Fin K) :
    aeval (point n f) (eqn n β u j) = u j + f.eval (β j) := by
  rw [eval_degree hf,Fin.sum_univ_castSucc]
  simp only [eqn,map_add,map_mul,map_sum,aeval_C,aeval_X,point,Algebra.algebraMap_self,
    RingHom.id_apply,Fin.val_castSucc,Fin.val_last]
  simp_rw [mul_comm (β j ^ _)]
  ring

theorem outer {L back : Var n → RingPoly n} {place : Fin K → Var n}
    (hleft : ∀ i, bind₁ L (back i) = X i) (hc : ∀ i ∈ S, L (place i) = eqn n β u i)
    (hd : Function.Injective (fun j => (β j,u j))) (hs : admissible n β S)
    (j : Fin K) (hj : j ∉ S) : remove (S.image place) (bind₁ back (eqn n β u j)) ≠ 0 := by
  obtain ⟨f,hf,he,hne⟩ := witness_poly hd hs hj
  let x := point n f
  let y := fun i => aeval x (L i)
  have hy (k : Var n) (hk : k ∈ S.image place) : y k = 0 := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
    dsimp only [y,x]
    rw [hc i hi,at_point hf,he i hi,add_neg_cancel]
  have hback : (fun i => aeval y (back i)) = x := by
    funext i
    change aeval (fun k => aeval x (L k)) (back i) = _
    rw [← aeval_bind₁,hleft,aeval_X]
  have hh (p : RingPoly n) : aeval y (remove (S.image place) p) = aeval y p := by
    rw [remove,aeval_bind₁]
    apply congrArg (fun z => aeval z p)
    funext i
    split
    · next hi => rw [map_zero,hy i hi]
    rw [aeval_X]
  intro h
  have h' := congrArg (aeval y) h
  rw [hh,aeval_bind₁,hback,map_zero] at h'
  unfold x at h'
  rw [at_point hf] at h'
  exact hne (eq_neg_of_add_eq_zero_right h')

end ChowlaAndTwinPrimeOverFqT.Pole.RelD.Coordinates
end
end

/- FreeAChart -/
section
/-!
# A coordinate chart for every admissible face

The equations are placed on the first axes in increasing order of
their indices. All substitutions and their inverses have integral
coefficients, including when there are parallel hyperplanes.
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD

open TgfqtLongProof.Polar TgfqtLongProof.Polar.Forms Finset MvPolynomial
open scoped Classical

namespace Coordinates

variable {n K : ℕ} {S : Finset (Fin K)}

theorem positions (hn : 0 < n) (hk : n ≤ K) (hs : S.card ≤ n) :
    ∃ (pl : Fin K → Fin n) (src : Fin n → Fin K),
      StrictMonoOn pl ↑S ∧ (∀ j ∈ S, src (pl j) = j) ∧
      ∀ i, i ∈ S.image pl ↔ i.val < S.card := by
  let e := S.orderIsoOfFin rfl
  let pl (j : Fin K) := if h : j ∈ S then (e.symm ⟨j,h⟩).castLE hs else ⟨0,hn⟩
  let src (i : Fin n) := if h : i.val < S.card then (e ⟨i.val,h⟩).val else ⟨0,hn.trans_le hk⟩
  have hpl (j : Fin K) (hj : j ∈ S) : pl j = (e.symm ⟨j,hj⟩).castLE hs := dite_eq_left hj
  refine ⟨pl,src,?_,?_,?_⟩
  · intro j hj k hk hjk
    rw [hpl j hj,hpl k hk]
    exact (show e.symm ⟨j,hj⟩ < e.symm ⟨k,hk⟩ from e.symm.strictMono hjk)
  · intro j hj
    rw [hpl j hj]
    have h := (e.symm ⟨j,hj⟩).isLt
    unfold src
    rw [Fin.val_castLE,dite_eq_left h]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨j,hj⟩)
  intro i
  constructor
  · intro hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    rw [hpl j hj]
    exact (e.symm ⟨j,hj⟩).isLt
  intro hi
  let j := e ⟨i.val,hi⟩
  refine mem_image.mpr ⟨j.val,j.property,?_⟩
  rw [hpl j.val j.property]
  exact congrArg (Fin.castLE hs) (e.symm_apply_apply ⟨i.val,hi⟩)

variable (E : Finset (Fin n)) (v w : Fin n → ℂ_[2])

def translate (i : Fin n) : RingPoly n :=
  if i ∈ E then C (w i) + C (v i ^ n) * X none else 0

theorem tame_translate (hv : ∀ i, ‖v i‖ ≤ 1) (hw : ∀ i, ‖w i‖ ≤ 1) (i : Fin n) :
    Tame (translate E v w i) 1 1 := by
  unfold translate
  split
  · apply (Tame.const (hw i)).add
    have h : ‖v i ^ n‖ ≤ 1 := by rw [norm_pow];exact pow_le_one₀ (norm_nonneg _) (hv i)
    simpa only [one_mul,zero_add] using
      (Tame.const (n:=0) h).mul (Tame.variable' (none : Var n))
  exact Tame.zero zero_le_one

theorem fixed_translate {g : Var n → RingPoly n} (h : g none = X none) (i : Fin n) :
    bind₁ g (translate E v w i) = translate E v w i := by
  unfold translate
  split <;> simp [h]

theorem deriv_translate (i j : Fin n) : pderiv (some j) (translate E v w i) = 0 := by
  unfold translate
  split <;> simp [pderiv_X]

theorem tail (i : Fin n) (hi : i ∉ E) :
    chartL (rows E v) (translate E v w) (some i) = X (some i) := by
  simp [chartL,translate,rows,linear,hi,apply_ite C,ite_mul]

end Coordinates

open Coordinates in
theorem chart_exists {n K : ℕ} {β u : Fin K → ℂ_[2]} {S : Finset (Fin K)}
    (hn : 0 < n) (hk : n ≤ K) (hb : ∀ j, ‖β j‖ ≤ 1) (hu : ∀ j, ‖u j‖ ≤ 1)
    (hsep : ∀ i j, β i ≠ β j → ‖β i - β j‖ = 1)
    (hd : Function.Injective (fun j => (β j,u j))) (hs : admissible n β S) :
    Nonempty (Chart (eqn n β u) S) := by
  obtain ⟨pl,src,hpl,hsrc,front⟩ := positions hn hk hs.1
  let place := fun j => some (pl j)
  let E := S.image pl
  let v := fun i => β (src i)
  let w := fun i => u (src i)
  let a := rows E v
  let b := dualRows E v
  let d := translate E v w
  have hev : Set.InjOn v ↑E := by
    intro i hi k hk
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hk
    simp only [v,hsrc j hj,hsrc m hm]
    exact fun h => congrArg pl (hs.2 hj hm h)
  have hE : ∀ i : Fin n, i ∈ E ↔ i.val < E.card := by
    have hcard : E.card = S.card := card_image_of_injOn hpl.injOn
    rw [hcard]
    exact front
  have hv (i) : ‖v i‖ ≤ 1 := hb _
  have hdual : paired a b univ univ := paired_dual hE hev
  have ha : ∀ i, ‖a i‖ ≤ 1 := norm_rows E hv
  have hb' : ∀ j, ‖b j‖ ≤ 1 :=
    norm_dual hv (fun i hi j hj hij => hsep _ _ fun h => hij (hev hi hj h))
  have hdt : ∀ i, Tame (d i) 1 1 := tame_translate E v w hv (fun _ => hu _)
  have hleft := left a b d hdual (fixed_translate E v w (g:=chartL a d) rfl)
  have hright := right a b d hdual (fixed_translate E v w (g:=chartBack b d) rfl)
  have hc (j) (hj : j ∈ S) : chartL a d (place j) = eqn n β u j := by
    have hp : pl j ∈ E := mem_image_of_mem _ hj
    simp only [place,chartL,d,Coordinates.translate,hp,ite_true,linear,a,rows,v,w,hsrc j hj,eqn]
  refine ⟨{
    L := chartL a d
    back := chartBack b d
    good := tame_L a d ha hdt
    rev := tame_back b d hb' hdt
    left := hleft
    right := hright
    place := place
    orig := fun m => m.elim ⟨0,hn.trans_le hk⟩ src
    mono := ?_
    valid := hsrc
    corr := hc
    outer := Coordinates.outer hleft hc hd hs
    t := rfl
    tb := rfl
    pl := pl
    place_eq := fun _ _ => rfl
    front := front
    tail := tail E v w
    a := a
    b := b
    norm_a := ha
    norm_b := hb'
    dL := derivative a d (deriv_translate E v w)
    dual := hdual }⟩
  intro j hj k hk hjk
  exact WithBot.coe_lt_coe.mpr (hpl hj hk hjk)

end ChowlaAndTwinPrimeOverFqT.Pole.RelD
end
end

/- FreeAProjDefs -/
section
/-!
# Terms undetected by a principal coefficient

The first alternative misses a prescribed normal pole order. The second
is proper along the first free coordinate of the face.
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD.Family

open TgfqtLongProof.Polar.Forms TgfqtLongProof.EvalSum Finset MvPolynomial
open scoped Classical

variable {n K N : ℕ} (A : Family n K N)

def invisible (s : A.FaceT) (e : Index (Var n)) : Submodule ℂ_[2] (Rat n) :=
  Submodule.span ℂ_[2] {w | ∃ (g : RingPoly n) (k : ℕ) (d : Fin K → ℕ),
    w = put g / put (A.base.atVar (none : Var n))^k / put (multi A.L d) ∧
    ((∃ i ∈ s.val, d i ≤ e (some ((A.chart s).pl i))) ∨
     (∃ r : Fin n, r.val = s.val.card ∧ ∃ j, d j ≠ 0 ∧ A.β j ∉ s.val.image A.β ∧
       (bind₁ (A.chart s).back g).degreeOf (some r) = 0))}

end ChowlaAndTwinPrimeOverFqT.Pole.RelD.Family
end
end

/- FreeABounds -/
section
/-!
# Vertical estimates used in the horizontal reduction

At rank r the first r directions are vertical. The vertical relations
allow an error supported in strictly larger rank.
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD.Family

open TgfqtLongProof.Polar.Forms TgfqtLongProof.EvalSum Finset MvPolynomial
open scoped Classical

variable {n K N : ℕ} (A : Family n K N)

def rankGe (r : ℕ) (f : A.ScalarP) : Prop :=
  ∀ s a, s.val.card < r → f (s,a) = 0

def scalarMeek (s : A.FaceT) (e : Index (Var n)) : Prop :=
  ∀ j ∈ s.val, e (some ((A.chart s).pl j)) ≤ A.limit j

def scalarLayer (r : ℕ) (f : A.ScalarP) : Prop :=
  ∀ s a (e : Index (Var n)), (f (s,a)).coeff (expn e) ≠ 0 →
    s.val.card = r ∧ A.scalarMeek s e

def onRanks (r : ℕ) (x : Rat n) : Prop :=
  ∃ f : A.ScalarP, A.rankGe r f ∧ A.unpackScalar f = x

def vertical (r : ℕ) (x : Rat n) : Prop :=
  ∃ h : Fin n → Rat n, (∀ i, A.onRanks r (h i)) ∧
    ∃ u : Rat n, A.onRanks (r+1) u ∧ x = (∑ i : Fin n with i.val < r, A.conn i (h i)) + u

def WideBound (f : A.ScalarP) (c : ℝ) (m : ℕ) : Prop := ∀ tag, Tame (f tag) c m

def VerticalBound : Prop :=
  ∀ r : ℕ, r ≤ n → ∃ b d : ℕ, ∀ f g : A.ScalarP,
    A.scalarLayer r f → A.rankGe r g → A.vertical r (A.unpackScalar f - A.unpackScalar g) →
    ∀ (m : ℕ) (c : ℝ), 0 ≤ c → A.WideBound g c m →
      A.WideBound f ((b:ℝ) * ((m:ℝ)+1)^d * c) (b*m+b)

def DividedBound : Prop :=
  ∃ b d : ℕ, ∀ (r : ℕ) (i : Fin n) (k : ℕ) (f : A.ScalarP), A.rankGe r f →
    ∃ g : A.ScalarP, A.rankGe r g ∧ A.unpackScalar g =
      (k.factorial : ℂ_[2])⁻¹ • ((A.conn i)^k) (A.unpackScalar f) ∧
      ∀ (m : ℕ) (c : ℝ), 0 ≤ c → A.WideBound f c m →
        A.WideBound g ((b:ℝ) * ((m:ℝ)+k+1)^d * c) (b*(m+k)+b)

def Detect : Prop :=
  ∀ (s : A.FaceT) (e : Index (Var n)) (f : A.ScalarP),
    A.unpackScalar f ∈ A.invisible s e → ∀ a, (f (s,a)).coeff (expn e) = 0

theorem back_tail (s : A.FaceT) (i : Fin n) (hi : s.val.card ≤ i.val) :
    (A.chart s).back (some i) = X (some i) := by
  have he := (A.chart s).right (some i)
  rw [(A.chart s).tail i (mt ((A.chart s).front i).mp (not_lt_of_ge hi)),bind₁_X_right] at he
  exact he

theorem unchanged (s : A.FaceT) (g : RingPoly n)
    (hg : ∀ i : Fin n, i.val < s.val.card → g.degreeOf (some i) = 0) :
    bind₁ (A.chart s).back g = g := by
  have he (v : Var n) (hv : v ∈ g.vars) : (A.chart s).back v = X v := by
    cases v with
    | none => exact (A.chart s).tb
    | some i =>
      exact A.back_tail s i (le_of_not_gt fun hi =>
        mem_vars_iff_degreeOf_ne_zero.mp hv (hg i hi))
  have eh : aeval (A.chart s).back g = aeval X g :=
    eval₂Hom_congr' rfl (fun v hv _ => he v hv) rfl
  simpa only [aeval_eq_bind₁,bind₁_X_left,AlgHom.id_apply] using eh

theorem degree_back_zero (s : A.FaceT) (r : ℕ) (g : RingPoly n)
    (hg : ∀ i : Fin n, i.val < r → g.degreeOf (some i) = 0)
    (i : Fin n) (hi : i.val = s.val.card) (hs : s.val.card < r) :
    (bind₁ (A.chart s).back g).degreeOf (some i) = 0 := by
  rw [A.unchanged s g (fun j hj => hg j (hj.trans hs)),hg i (hi.trans_lt hs)]

theorem rankGe_of_fraction (h : A.Detect) (r : ℕ) (hr : r ≤ n)
    (d : Fin K → ℕ) (g : RingPoly n) (k : ℕ)
    (hg : ∀ i : Fin n, i.val < r → g.degreeOf (some i) = 0)
    (hd : r ≤ ((univ.filter fun j => d j ≠ 0).image A.β).card) (f : A.ScalarP)
    (hf : A.unpackScalar f = put g / put (A.base.atVar (none : Var n))^k / put (multi A.L d)) :
    A.rankGe r f := by
  intro s a hs
  have hl : (s.val.image A.β).card < ((univ.filter fun j => d j ≠ 0).image A.β).card :=
    card_image_le.trans_lt (hs.trans_le hd)
  obtain ⟨x,hx,hx'⟩ := exists_mem_notMem_of_card_lt_card hl
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  let i : Fin n := ⟨s.val.card,hs.trans_le hr⟩
  apply MvPolynomial.ext
  intro m
  have hm : expn (m : Var n → ℕ) = m := by ext i; rfl
  have he := h s m f
  rw [hm] at he
  refine he ?_ a
  apply Submodule.subset_span
  exact ⟨g,k,d,hf,Or.inr ⟨i,rfl,j,(mem_filter.mp hj).2,hx',A.degree_back_zero s r g hg i rfl hs⟩⟩

end ChowlaAndTwinPrimeOverFqT.Pole.RelD.Family
end
end

/- FreeAFresh -/
section
/-!
# A transverse coordinate at infinity

Moving the coefficient vector by the monic nodal polynomial of a face
fixes the face coordinates and all but its first free coordinate. Every
equation of a new slope varies on this line.
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD.Family

open TgfqtLongProof.Polar.Forms Finset MvPolynomial Coordinates
open scoped Classical

variable {n K N : ℕ} (A : Family n K N)

theorem linear_tame (j : Fin K) : Tame (A.L j) 1 1 := by
  have hm (m : ℕ) (i : Var n) : Tame (C (A.β j ^ m) * X i) 1 1 := by
    have hb : ‖A.β j ^ m‖ ≤ 1 := by rw [norm_pow];exact pow_le_one₀ (norm_nonneg _) (A.normβ j)
    simpa only [zero_add,one_mul] using (Tame.const (n:=0) hb).mul (Tame.variable' i)
  unfold L eqn
  exact ((Tame.const (A.normu j)).add (hm _ _)).add
    (Tame.tsum _ _ zero_le_one (fun _ _ => hm _ _))

theorem degree_fresh (s : A.FaceT) (r : Fin n) (hr : r.val = s.val.card)
    (j : Fin K) (hj : A.β j ∉ s.val.image A.β) :
    (bind₁ (A.chart s).back (A.L j)).degreeOf (some r) = 1 := by
  let f := Lagrange.nodal s.val A.β
  have hd : f.natDegree = r.val := (Lagrange.natDegree_nodal ..).trans hr.symm
  have hf : f.degree < ((n+1:ℕ) : WithBot ℕ) := by
    rw [show f = _ from rfl,Lagrange.degree_nodal]
    exact Nat.cast_lt.mpr (by rw [← hr];omega)
  have h0 : (0 : Polynomial ℂ_[2]).degree < ((n+1:ℕ) : WithBot ℕ) := by simp
  let P := bind₁ (A.chart s).back (A.L j)
  have hp : P.degreeOf (some r) ≤ 1 :=
    (degreeOf_le_totalDegree ..).trans (Tame.subst (A.chart s).rev (A.linear_tame j)).deg
  apply le_antisymm hp
  change 1 ≤ P.degreeOf (some r)
  by_contra! h
  have hn : some r ∉ P.vars :=
    mt mem_vars_iff_degreeOf_ne_zero.mp (not_not.mpr (Nat.eq_zero_of_le_zero (by omega)))
  let y (g : Polynomial ℂ_[2]) (i : Var n) := aeval (point n g) ((A.chart s).L i)
  have he (g : Polynomial ℂ_[2]) : aeval (y g) P = aeval (point n g) (A.L j) := by
    have hz : (fun i => aeval (y g) ((A.chart s).back i)) = point n g := by
      funext i
      dsimp only [y]
      rw [← aeval_bind₁,(A.chart s).left,aeval_X]
    rw [show P = _ from rfl,aeval_bind₁,hz]
  have hy (i : Var n) (hi : i ∈ P.vars) : y f i = y 0 i := by
    dsimp only [y]
    cases i with
    | none =>
      rw [(A.chart s).t,aeval_X,aeval_X,point,point,Polynomial.coeff_zero]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (hd.trans_lt r.isLt)
    | some i =>
      by_cases hm : i ∈ A.axes s
      · obtain ⟨k,hk,rfl⟩ := mem_image.mp hm
        rw [← (A.chart s).place_eq k hk,(A.chart s).corr k hk,at_point hf,at_point h0,
          Polynomial.eval_zero,show f.eval (A.β k) = 0 from Lagrange.eval_nodal_at_node hk]
      rw [(A.chart s).tail i hm,aeval_X,aeval_X,point,point,Polynomial.coeff_zero]
      have hl : s.val.card ≤ i.val := not_lt.mp (mt ((A.chart s).front i).mpr hm)
      have hne : i.val ≠ r.val := fun h => hn (Fin.ext h ▸ hi)
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hh : aeval (y f) P = aeval (y 0) P :=
    eval₂Hom_congr' rfl (fun i hi _ => hy i hi) rfl
  rw [he,he,L,at_point hf,at_point h0,add_right_inj,Polynomial.eval_zero] at hh
  exact Lagrange.eval_nodal_not_at_node
    (s:=s.val) (v:=A.β) (fun k hk heq => hj (mem_image.mpr ⟨k,hk,heq.symm⟩)) hh

end ChowlaAndTwinPrimeOverFqT.Pole.RelD.Family
end
end

/- RelDMulT -/
section
/-!
Multiplication by the distinguished coordinate acts independently on
each relative face.
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD

open TgfqtLongProof.Polar TgfqtLongProof.Polar.Forms
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine
open Dwork Finset MvPolynomial
open scoped Classical

variable {n K N : ℕ}

open Gysin

section
variable {X A B I J : Type} [Fintype I] [Fintype J]

def blocks (X : Type) (F : Poly A I →ₗ[ℂ_[2]] Poly B J) :
    Poly (X × A) I →ₗ[ℂ_[2]] Poly (X × B) J where
  toFun x i := F (fun a => x (i.1,a)) i.2
  map_add' x y := by
    funext i
    exact congrFun (map_add F (fun a => x (i.1,a)) (fun a => y (i.1,a))) i.2
  map_smul' c x := by
    funext i
    exact congrFun (map_smul F c (fun a => x (i.1,a))) i.2

omit [Fintype I] [Fintype J] in
theorem tame_blocks (X : Type) {F : Poly A I →ₗ[ℂ_[2]] Poly B J} (h : TameMap F) :
    TameMap (blocks X F) := by
  obtain ⟨r,s,d,hh⟩ := h
  exact ⟨r,s,d,fun f n c hc hf t =>
    hh (fun a => f (t.1,a)) n c hc (fun a => hf (t.1,a)) t.2⟩

omit [Fintype J] in
theorem blocks_atom (F : Poly A I →ₗ[ℂ_[2]] Poly B J) (x : X) (a : A) (u : Index I) :
    blocks X F (atom (x,a) u) = fun p => if p.1 = x then F (atom a u) p.2 else 0 := by
  funext p
  change F (fun a' => atom (x,a) u (p.1,a')) p.2 = _
  by_cases hp : p.1 = x
  · have he : (fun a' => atom (x,a) u (p.1,a')) = atom a u := by
      funext b
      simp only [atom,Pi.single_apply,Prod.mk.injEq,hp,true_and]
    rw [he,ite_eq_left hp]
  have he : (fun a' => atom (x,a) u (p.1,a')) = 0 := by
    funext b
    simp only [atom,Pi.single_apply,Prod.mk.injEq,hp,false_and,ite_false,Pi.zero_apply]
  rw [he,map_zero,Pi.zero_apply,ite_eq_right hp]

end

namespace Family

variable (A : Family n K N)

def mulTP : Module.End ℂ_[2] A.ScalarP :=
  blocks A.FaceT (A.base.mul (none : Var n) (X none))

theorem mulTP_tame : TameMap A.mulTP := tame_blocks _ (A.base.mul_tame _ _)

def mulT : Module.End ℂ_[2] A.ScalarD := A.mulTP_tame.extend

theorem mulT_regular : Regular A.mulT := A.mulTP_tame.regular

theorem mulT_atom (s : A.FaceT) (a : MonicBase.Tag N) (u : Index (Var n)) :
    A.mulT (embed _ _ (atom (s,a) u)) = embed _ _ (fun p =>
      if p.1 = s then A.base.mul (none : Var n) (X none) (atom a u) p.2 else 0) := by
  rw [mulT,TameMap.extend_embed,mulTP,blocks_atom]
  apply congrArg (embed A.Label (Var n))
  funext p
  split <;> simp_all

end Family

end ChowlaAndTwinPrimeOverFqT.Pole.RelD
end
end

/- RelDComparison -/
section
/-!
The relative complex in the principal-pole coordinates and in the original
coordinate basis, together with the comparison statements used for descent.
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD

open TgfqtLongProof.Polar TgfqtLongProof.Polar.Forms
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine
open Dwork Finset MvPolynomial
open scoped Classical

variable {n K N : ℕ}

open Gysin

namespace Family
variable (A : Family n K N)

structure Comparison where
  coeffP : Fin n → Module.End ℂ_[2] A.ScalarP
  coeff_tame : ∀ i, TameMap (coeffP i)
  D : Module.End ℂ_[2] A.FormsP
  tame : TameMap D
  unpack_D : ∀ f, A.unpack (D f) = A.delta (A.unpack f)
  unpack_coeff : ∀ i f, A.unpackScalar (coeffP i f) = A.conn i (A.unpackScalar f)
  inj : Function.Injective A.unpack
  inj_scalar : Function.Injective A.unpackScalar
  form : A.FormsD ≃ₗ[ℂ_[2]] Form (Fin n) A.ScalarD
  chain : ∀ f, form (tame.extend f) = exterior (fun i => (coeff_tame i).extend) (form f)
  top : ∀ f, form f univ = 0 ↔ ∀ s a, f (s,a,univ) = 0
  form_atom : ∀ s a T u, form (embed _ _ (atom (s,a,T) u)) =
    simple (word (A.chart s).a T) (embed _ _ (atom (s,a) u))
  form_regular : ∀ T : Finset (Fin n), Regular ((LinearMap.proj T).comp form.toLinearMap)
  meek : ∀ f, A.low (embed _ _ f) → A.low (embed _ _ (D f))
  sq : ∀ f, D (D f) = 0
  high_reduce : ∀ x, tame.extend x = 0 → ∃ y, A.low (x - tame.extend y)
  detect : A.Detect
  vertical : A.VerticalBound
  divided : A.DividedBound
end Family

end ChowlaAndTwinPrimeOverFqT.Pole.RelD
end
end

/- FreeALayer -/
section
/-!
# The scalar part of one rank

The layer retains the permitted normal orders at faces of cardinality r.
Multiplication by a free coordinate leaves the layer invariant.
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD.Family

open TgfqtLongProof.Polar.Forms TgfqtLongProof.EvalSum Gysin Finset MvPolynomial
open scoped Classical

variable {n K N : ℕ} {A : Family n K N} {r : ℕ}

theorem coeff_ext {p q : RingPoly n}
    (h : ∀ e : Index (Var n), p.coeff (expn e) = q.coeff (expn e)) : p = q := by
  apply MvPolynomial.ext
  intro m
  have he : expn (m : Var n → ℕ) = m := by ext; rfl
  simpa only [he] using h m

theorem coeff_ext_zero {p : RingPoly n} (h : ∀ e : Index (Var n), p.coeff (expn e) = 0) :
    p = 0 := coeff_ext h

theorem atom_coefficient {B : Type} (a b : B) (u v : Index (Var n)) :
    (atom a u b).coeff (expn v) = if b = a ∧ u = v then 1 else 0 := by
  by_cases hab : b = a
  · subst b
    simp [atom,multi_X,coeff_monomial,expn_inj.eq_iff]
  rw [atom,Pi.single_eq_of_ne hab,ite_eq_right (fun he => hab he.1)]
  rfl

theorem poly_induction {B M : Type} [Fintype B] [AddCommGroup M] [Module ℂ_[2] M]
    (L : Poly B (Var n) →ₗ[ℂ_[2]] M) (f : Poly B (Var n)) (V : Submodule ℂ_[2] M)
    (h : ∀ a u, (f a).coeff (expn u) ≠ 0 → L (atom a u) ∈ V) : L f ∈ V := by
  rw [on_columns L]
  apply V.sum_mem
  intro a _
  apply V.sum_mem
  intro m hm
  apply V.smul_mem
  apply h
  have he : expn (m : Var n → ℕ) = m := by ext; rfl
  rw [he]
  exact mem_support_iff.mp hm

theorem poly_eq {B M : Type} [Fintype B] [AddCommGroup M] [Module ℂ_[2] M]
    (L H : Poly B (Var n) →ₗ[ℂ_[2]] M) (f : Poly B (Var n))
    (h : ∀ a u, (f a).coeff (expn u) ≠ 0 → L (atom a u) = H (atom a u)) :
    L f = H f := by
  rw [on_columns L,on_columns H]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro m hm
  have he : expn (m : Var n → ℕ) = m := by ext; rfl
  rw [h a m (by rw [he];exact mem_support_iff.mp hm)]

theorem scalar_inj (h : A.Detect) : Function.Injective A.unpackScalar := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  funext ⟨s,a⟩
  exact coeff_ext_zero fun e => h s e f (by rw [hf];exact Submodule.zero_mem _) a

theorem axes_iff (A : Family n K N) (s : A.FaceT) (i : Fin n) :
    i ∈ A.axes s ↔ i.val < s.val.card := (A.chart s).front i

theorem pl_lt (A : Family n K N) (s : A.FaceT) {j : Fin K} (hj : j ∈ s.val) :
    ((A.chart s).pl j).val < s.val.card :=
  (A.axes_iff _ _).mp (mem_image_of_mem _ hj)

theorem layer_atom {s : A.FaceT} {a : MonicBase.Tag N} {u : Index (Var n)}
    (hs : s.val.card = r) (hu : A.scalarMeek s u) :
    A.scalarLayer r (atom (s,a) u) := by
  intro t b e he
  rw [atom_coefficient] at he
  obtain ⟨h₁,h₂⟩ := of_not_not fun h => he (ite_eq_right h)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj h₁
  subst e
  exact ⟨hs,hu⟩

theorem scalarLayer.rank {f : A.ScalarP} (hf : A.scalarLayer r f)
    (s : A.FaceT) (a : MonicBase.Tag N) (hs : s.val.card ≠ r) : f (s,a) = 0 := by
  apply coeff_ext_zero
  intro e
  by_contra he
  exact hs (hf s a e he).1

theorem scalarLayer.ge {f : A.ScalarP} (hf : A.scalarLayer r f) : A.rankGe r f :=
  fun s a hs => hf.rank s a hs.ne

def Layer (A : Family n K N) (r : ℕ) : Submodule ℂ_[2] A.ScalarP := {
  carrier := { f | A.scalarLayer r f },
  zero_mem' := fun _ _ _ h => (h rfl).elim, add_mem' := by
    intro f g hf hg s a e he
    by_cases h : (f (s,a)).coeff (expn e) = 0
    · apply hg s a e
      intro e'
      apply he
      change (f (s,a)).coeff (expn e) + (g (s,a)).coeff (expn e) = 0
      rw [h,e',add_zero]
    exact hf s a e h
  smul_mem' := by
    intro c f hf s a e he
    exact hf s a e fun h => he (by rw [Pi.smul_apply,coeff_smul,h,smul_zero]) }

def atRank (A : Family n K N) (r : ℕ) : Module.End ℂ_[2] A.ScalarP where
  toFun f t := if t.1.val.card = r then f t else 0
  map_add' f g := by funext t;split <;> simp_all
  map_smul' c f := by funext t;split <;> simp_all

theorem atRank_apply (f : A.ScalarP) (s : A.FaceT) (a : MonicBase.Tag N) :
    A.atRank r f (s,a) = if s.val.card = r then f (s,a) else 0 := rfl

theorem scalarLayer.at_rank {f : A.ScalarP} (hf : A.scalarLayer r f) : A.atRank r f = f := by
  funext ⟨s,a⟩
  rw [atRank_apply]
  split
  · rfl
  · next h => exact (hf.rank s a h).symm

theorem rankGe.rest {f : A.ScalarP} (hf : A.rankGe r f) : A.rankGe (r+1) (f - A.atRank r f) := by
  intro s a hs
  rw [Pi.sub_apply,atRank_apply]
  split
  · exact sub_self _
  · rw [hf s a (by omega),sub_zero]

theorem rankGe.add {f g : A.ScalarP} (hf : A.rankGe r f) (hg : A.rankGe r g) :
    A.rankGe r (f+g) := by
  intro s a hs
  rw [Pi.add_apply,hf s a hs,hg s a hs,add_zero]

theorem rankGe.smul {f : A.ScalarP} (hf : A.rankGe r f) (c : ℂ_[2]) :
    A.rankGe r (c • f) := by
  intro s a hs
  rw [Pi.smul_apply,hf s a hs,smul_zero]

theorem rankGe.zero (A : Family n K N) (r : ℕ) : A.rankGe r 0 := fun _ _ _ => rfl

def rankSpace (A : Family n K N) (r : ℕ) : Submodule ℂ_[2] A.ScalarP := {
  carrier := {f | A.rankGe r f},
  zero_mem' := rankGe.zero A r, add_mem' hf hg := rankGe.add hf hg
  smul_mem' c _ hf := rankGe.smul hf c }

theorem onRanks.sub {f g : Rat n} (hf : A.onRanks r f) (hg : A.onRanks r g) :
    A.onRanks r (f-g) := by
  obtain ⟨x,hx,rfl⟩ := hf
  obtain ⟨y,hy,rfl⟩ := hg
  exact ⟨x-y,(A.rankSpace r).sub_mem hx hy,map_sub _ _ _⟩

theorem onRanks.add {f g : Rat n} (hf : A.onRanks r f) (hg : A.onRanks r g) :
    A.onRanks r (f+g) := by
  obtain ⟨x,hx,rfl⟩ := hf
  obtain ⟨y,hy,rfl⟩ := hg
  exact ⟨x+y,hx.add hy,map_add _ _ _⟩

theorem onRanks.smul {f : Rat n} (hf : A.onRanks r f) (c : ℂ_[2]) :
    A.onRanks r (c • f) := by
  obtain ⟨x,hx,rfl⟩ := hf
  exact ⟨c • x,hx.smul c,map_smul _ _ _⟩

theorem onRanks.zero (A : Family n K N) (r : ℕ) : A.onRanks r 0 :=
  ⟨0,rankGe.zero A r,map_zero _⟩

def low_poly (A : Family n K N) (f : A.FormsP) : Prop :=
  A.low (embed _ _ f)

end ChowlaAndTwinPrimeOverFqT.Pole.RelD.Family
end
end

/- FreeAInvDefs -/
section
/-!
# The first free direction

Y denotes multiplication by the first free coordinate of the layer.
The commutator error is confined to its constant terms.
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD.Family

open TgfqtLongProof.Polar.Forms TgfqtLongProof.EvalSum Gysin Finset MvPolynomial
open scoped Classical

variable {n K N : ℕ} (A : Family n K N)

def Y (i : Fin n) : Module.End ℂ_[2] A.ScalarP where
  toFun f tag := X (some i) * f tag
  map_add' f g := by funext t; rw [Pi.add_apply,mul_add];rfl
  map_smul' c f := by funext t; rw [Pi.smul_apply,mul_smul_comm];rfl

theorem Y_apply (i : Fin n) (f : A.ScalarP) (tag : A.Label) :
    A.Y i f tag = X (some i) * f tag := rfl

theorem mono_at {T : Type} (a t : T) (e : Index (Var n)) :
    atom a e t = if t = a then multi X e else 0 := by
  simp [atom,Pi.single_apply]

theorem Y_atom (i : Fin n) (a : A.Label) (e : Index (Var n)) :
    A.Y i (atom a e) = atom a (Pi.single (some i) 1 + e) := by
  funext t
  by_cases h : t = a
  · subst t
    rw [Y_apply,mono_at,mono_at,ite_eq_left rfl,ite_eq_left rfl,multi_add]
    have he : multi (X (R:=ℂ_[2])) (Pi.single (some i) 1) = X (some i) := by
      simp [multi,Pi.single_apply]
    rw [he]
  rw [Y_apply,mono_at,mono_at,ite_eq_right h,ite_eq_right h,mul_zero]

theorem Y_layer (i : Fin n) (f : A.ScalarP) (hf : A.scalarLayer i.val f) :
    A.scalarLayer i.val (A.Y i f) := by
  apply poly_induction (A.Y i) f (A.Layer i.val)
  rintro ⟨s,a⟩ u hu
  obtain ⟨hs,hm⟩ := hf s a u hu
  rw [Y_atom]
  apply layer_atom hs
  intro j hj
  have hji : (A.chart s).pl j ≠ i := fun he =>
    (A.pl_lt s hj).ne (congrArg Fin.val he |>.trans hs.symm)
  rw [Pi.add_apply,Pi.single_eq_of_ne (mt Option.some.inj hji),zero_add]
  exact hm j hj

def LayerY (i : Fin n) : Module.End ℂ_[2] (A.Layer i.val) :=
  (A.Y i).restrict (fun f h => A.Y_layer i f h)

def flat (i : Fin n) (f : A.ScalarP) : Prop :=
  ∀ t, (f t).degreeOf (some i) = 0

def Error (i : Fin n) (B : Module.End ℂ_[2] (A.Layer i.val)) :=
  B * A.LayerY i - A.LayerY i * B - 1

structure Bounds (i : Fin n) (B : Module.End ℂ_[2] (A.Layer i.val)) : Prop where
  zero : ∀ f, A.flat i f.val → B f = 0
  const : ∀ f, A.flat i ((A.Error i B) f).val
  nil : ∀ f, A.flat i f.val → ((A.Error i B) ^ (i.val+1)) f = 0
  divided : ∃ b d : ℕ, ∀ k : ℕ, ∀ f : A.Layer i.val, ∀ m : ℕ, ∀ c : ℝ, 0 ≤ c →
    A.WideBound f.val c m →
    A.WideBound ((k.factorial : ℂ_[2])⁻¹ • ((B ^ k) f).val)
      ((b:ℝ) * ((m:ℝ)+k+1)^d * c) (b*(m+k)+b)

structure Primitive (i : Fin n) (B : Module.End ℂ_[2] (A.Layer i.val)) where
  R : Module.End ℂ_[2] A.ScalarP
  tame : TameMap R
  mem : ∀ f, A.scalarLayer i.val (R f)
  right : ∀ f : A.Layer i.val, B ⟨R f.val,mem f.val⟩ = f
  left : ∀ f : A.Layer i.val, A.flat i (f.val - R (B f).val)

end ChowlaAndTwinPrimeOverFqT.Pole.RelD.Family
end
end

/- FreeAWords -/
section
/-!
# The vertical coefficient of a local exterior word

The coordinates following the normal block have the identity matrix.
All diagonal entries on words containing that block are therefore the
same unit. Reading these coefficients identifies horizontal forms with
ordinary arrays of scalars on the faces.
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD.Family

open TgfqtLongProof.Polar TgfqtLongProof.Polar.Forms Finset MvPolynomial
open scoped Classical

variable {n K N : ℕ} (A : Family n K N) (s : A.FaceT) {i : Fin n}

def diagonal : ℂ_[2] := word (A.chart s).a univ univ

theorem word_bound (T U : Finset (Fin n)) : ‖word (A.chart s).a T U‖ ≤ 1 :=
  (norm_le_pi_norm _ _).trans (norm_word _ (A.chart s).norm_a _)

theorem norm_diagonal : ‖A.diagonal s‖ = 1 := by
  have he : extract (A.chart s).b univ (word (A.chart s).a univ) = 1 :=
    (extract_word _ _ (A.chart s).dual).trans (ite_eq_left rfl)
  apply le_antisymm (A.word_bound s univ univ)
  have ht : ‖extract (A.chart s).b univ (word (A.chart s).a univ)‖ ≤
      ‖word (A.chart s).a univ‖ :=
    (norm_le_pi_norm (dualBlade (A.chart s).b univ (word (A.chart s).a univ)) ∅).trans
      (dual_short _ (S:=univ) (fun j _ => (A.chart s).norm_b j) _)
  rw [he,norm_one] at ht
  refine ht.trans ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr ?_)
  intro T
  by_cases h : T = univ
  · subst T; exact le_rfl
  rw [word_level _ univ T (fun h' => h (eq_of_subset_of_card_le (subset_univ _) h'.ge)),
    norm_zero]
  exact norm_nonneg _

theorem diagonal_ne : A.diagonal s ≠ 0 := norm_pos_iff.mp (by rw [A.norm_diagonal];exact zero_lt_one)

theorem tail_row (hi : i ∉ A.axes s) (k : Fin n) :
    (A.chart s).a i k = if k = i then 1 else 0 := by
  have he := (A.chart s).dL i k
  rw [(A.chart s).tail i hi,pderiv_X,Pi.single_apply] at he
  apply C_injective (σ:=Var n)
  rw [← he]
  simp [apply_ite C,eq_comm]

theorem tail_dual (hi : i ∉ A.axes s) (j : Fin n) :
    (A.chart s).b j i = if i = j then 1 else 0 := by
  have hd := (A.chart s).dual i (mem_univ _) j (mem_univ _)
  simpa [dotProduct,A.tail_row s hi,ite_mul] using hd

theorem tail_up (hi : i ∉ A.axes s) :
    up ((A.chart s).a i) = wedge 2 i := by
  simp [up,A.tail_row s hi,ite_smul]

theorem grow_diag {T : Finset (Fin n)} (ht : A.axes s ⊆ T) (hi : i ∉ T) :
    word (A.chart s).a (insert i T) (insert i T) = word (A.chart s).a T T := by
  have he := congrFun (up_word (A.chart s).a hi) (insert i T)
  rw [A.tail_up s (fun h => hi (ht h)),wedge_def,ite_eq_left (mem_insert_self ..),
    erase_insert hi,Pi.smul_apply,smul_eq_mul,sgn_insert] at he
  exact (mul_left_cancel₀ (show sgn 2 T i ≠ 0 by simp [sgn]) he).symm

theorem word_diag {T : Finset (Fin n)} (ht : A.axes s ⊆ T) :
    word (A.chart s).a T T = A.diagonal s := by
  have h (U : Finset (Fin n)) :
      word (A.chart s).a (U ∪ T) (U ∪ T) = word (A.chart s).a T T := by
    induction U using Finset.induction_on with
    | empty => simp
    | @insert j U _ ih =>
      rw [insert_union]
      by_cases hj : j ∈ U ∪ T
      · rw [insert_eq_of_mem hj,ih]
      rw [A.grow_diag s (ht.trans subset_union_right) hj,ih]
  simpa [diagonal] using (h univ).symm

theorem word_out {T U : Finset (Fin n)} (hu : A.axes s ⊆ U) (hne : T ≠ U) :
    word (A.chart s).a T U = 0 := by
  by_cases h : T ⊆ U
  · exact word_level _ _ _ fun he => hne (eq_of_subset_of_card_le h he.le)
  obtain ⟨j,hj,hn⟩ := not_subset.mp h
  have he := congrFun (up_kill (A.chart s).a hj) (insert j U)
  rw [A.tail_up s (fun h => hn (hu h)),wedge_def,ite_eq_left (mem_insert_self ..),
    erase_insert hn,Pi.zero_apply] at he
  exact (mul_eq_zero.mp he).resolve_left (by simp [sgn])

theorem word_read {U : Finset (Fin n)} (hu : A.axes s ⊆ U) (T : Finset (Fin n)) :
    word (A.chart s).a T U = if T = U then A.diagonal s else 0 := by
  split
  · next he => rw [he,A.word_diag s hu]
  · next he => exact A.word_out s hu he

end ChowlaAndTwinPrimeOverFqT.Pole.RelD.Family
end
end
