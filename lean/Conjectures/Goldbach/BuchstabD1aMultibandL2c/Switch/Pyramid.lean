import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Switch.Volume

/- SPDX-License-Identifier: Apache-2.0
Projective bounds for stopped ordered tuples. Each tuple is represented by
a pyramid with a freely chosen positive radial scale. This preserves the
volume up to a dimension factor while replacing arithmetic averaging of
reciprocals by a geometric-mean estimate on every simplex.

The slot and rank calculations adapt the companion Switch.Volume proofs.
-/
section
/- SPDX-License-Identifier: Apache-2.0
The geometric mean of positive affine functions is concave. We need the
homogeneous form, so the weights need only be nonnegative.  Using the
logarithmic tangent avoids introducing fractional powers into certificates.
-/
open Finset
noncomputable section
namespace EXBrick.SW613.Pyramid

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem root_exists {a : ℝ} (ha : 0 < a) {m : ℕ} (hm : 0 < m) :
    ∃ r : ℝ, 0 < r ∧ r^m = a := by
  refine ⟨Real.exp (Real.log a / m),Real.exp_pos _,?_⟩
  rw [← Real.exp_nat_mul,mul_div_cancel₀ _ (by exact_mod_cast hm.ne'),Real.exp_log ha]

private theorem product_one {u : κ → ℝ} (hu : ∀ i, 0 < u i) (hp : 1 ≤ ∏ i, u i) :
    (Fintype.card κ : ℝ) ≤ ∑ i, u i := by
  have hl := Real.log_nonneg hp
  rw [Real.log_prod (fun j _ => (hu j).ne')] at hl
  have h := hl.trans (sum_le_sum (fun j _ => Real.log_le_sub_one_of_pos (hu j)))
  rwa [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,sub_nonneg] at h

private theorem at_vertex {d y : κ → ℝ} {a b : ℝ}
    (hd : ∀ j, 0 < d j) (hy : ∀ j, 0 < y j)
    (ha : 0 < a) (hb : 0 < b)
    (h : a^(Fintype.card κ) * ∏ j, y j ≤ b^(Fintype.card κ) * ∏ j, d j) :
    (Fintype.card κ : ℝ) * a ≤ ∑ j, d j * (b / y j) := by
  let u j := (b*d j)/(a*y j)
  have hu (j : κ) : 0 < u j := div_pos (mul_pos hb (hd j)) (mul_pos ha (hy j))
  have hp : 1 ≤ ∏ j, u j := by
    unfold u
    rw [prod_div_distrib,prod_mul_distrib,prod_mul_distrib,prod_const,prod_const,card_univ,
      one_le_div (mul_pos (pow_pos ha _) (prod_pos (fun j _ => hy j)))]
    exact h
  refine (mul_le_mul_of_nonneg_right (product_one hu hp) ha.le).trans_eq ?_
  rw [sum_mul]
  refine sum_congr rfl fun j _ => ?_
  unfold u
  field_simp

theorem weighted_geometric {d : ι → κ → ℝ} {a w : ι → ℝ} {y : κ → ℝ} {b : ℝ}
    (hn : 0 < Fintype.card κ)
    (hw : ∀ i, 0 ≤ w i) (hd : ∀ i j, 0 < d i j) (hy : ∀ j, 0 < y j)
    (ha : ∀ i, 0 < a i) (hb : 0 < b)
    (hp : ∀ i, a i ^ (Fintype.card κ) ≤ ∏ j, d i j)
    (hq : ∏ j, y j ≤ b ^ (Fintype.card κ))
    (hx : ∀ j, (∑ i, w i * d i j) ≤ y j) :
    ∑ i, w i * a i ≤ b := by
  have h (i : ι) := at_vertex (hd i) hy (ha i) hb (by
    rw [mul_comm (b^_)]
    exact mul_le_mul (hp i) hq (prod_nonneg fun j _ => (hy j).le)
      (prod_nonneg fun j _ => (hd i j).le))
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hn : (0:ℝ) < _)
  calc
    _ = ∑ i, w i * ((Fintype.card κ : ℝ) * a i) := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => mul_left_comm _ _ _
    _ ≤ ∑ i, w i * ∑ j, d i j * (b / y j) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i)
    _ = ∑ j, (∑ i, w i * d i j) * (b / y j) := by
      simp only [mul_sum,← mul_assoc,sum_mul]
      rw [sum_comm]
    _ ≤ ∑ _j : κ, b := by
      refine sum_le_sum fun j _ => ?_
      exact (mul_le_mul_of_nonneg_right (hx j) (div_pos hb (hy j)).le).trans_eq
        (mul_div_cancel₀ _ (hy j).ne')
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]

end EXBrick.SW613.Pyramid
end
end

section
/- SPDX-License-Identifier: Apache-2.0
The projected point (1,X) has its own positive denominator g.
The vertices (1,v i)/g i enclose its projection whenever the interpolated
denominator is bounded above by g. The additional vertex is the origin.
-/
open Finset
noncomputable section
namespace EXBrick.SW613.Pyramid
open EXBrick.SW613.Volume

variable {n : ℕ}

def vertices (v : Fin (n+1) → Fin n → ℝ) (g : Fin (n+1) → ℝ) :
    Fin (n+2) → Fin (n+1) → ℝ :=
  Fin.cons (fun _ => 0) fun i =>
    Fin.cons (1 / g i) (fun j => v i j / 1000000 / g i)

def lift (p g : Fin (n+1) → ℝ) : Fin (n+2) → ℝ :=
  Fin.cons 0 (fun i => p i / g i)

def plot (v : Fin (n+1) → Fin n → ℝ) (p g : Fin (n+1) → ℝ) :
    Set (Fin (n+2) → ℝ) :=
  graph (vertices v g) (lift p g)

def point (h r : ℝ) (X : Fin n → ℝ) : Fin (n+2) → ℝ :=
  Fin.cons h (Fin.cons r (fun i => r * (X i / 1000000)))

theorem mem_plot {v : Fin (n+1) → Fin n → ℝ} {w p g : Fin (n+1) → ℝ}
    {h r : ℝ} {X : Fin n → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hg : ∀ i, 0 < g i)
    (hh : 0 ≤ h) (hr : 0 < r)
    (hx : ∀ j, X j = ∑ i, w i * v i j)
    (hb : r * (∑ i, w i * g i) ≤ 1) (hp : h ≤ r * (∑ i, w i * p i)) :
    point h r X ∈ plot v p g := by
  let a i := r * (w i * g i)
  let u : Fin (n+2) → ℝ := Fin.cons (1 - ∑ i, a i) a
  refine ⟨u,?_,?_,hh,?_,?_⟩
  · intro j
    cases j using Fin.cases with
    | zero =>
      simp only [u,Fin.cons_zero,sub_nonneg,a,← mul_sum]
      exact hb
    | succ i =>
      simp only [u,Fin.cons_succ,a]
      exact mul_nonneg hr.le (mul_nonneg (hw i) (hg i).le)
  · rw [Fin.sum_univ_succ]
    simp only [u,Fin.cons_zero,Fin.cons_succ,sub_add_cancel]
  · refine hp.trans_eq ?_
    rw [Fin.sum_univ_succ (n := n+1)]
    simp only [u,lift,Fin.cons_zero,Fin.cons_succ,mul_zero,zero_add]
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    unfold a
    have := hg i
    field_simp
  intro j
  cases j using Fin.cases with
  | zero =>
    rw [Fin.sum_univ_succ]
    simp only [u,vertices,point,Fin.cons_zero,Fin.cons_succ,mul_zero,
      zero_add]
    calc
      r = ∑ i, r * w i := by rw [← mul_sum,hs,mul_one]
      _ = _ := by
        refine sum_congr rfl fun i _ => ?_
        unfold a
        have := hg i
        field_simp
  | succ j =>
    rw [Fin.sum_univ_succ]
    simp only [u,vertices,point,Fin.cons_zero,Fin.cons_succ,mul_zero,
      zero_add,hx j]
    rw [div_eq_mul_inv,sum_mul,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    unfold a
    have := hg i
    field_simp

end EXBrick.SW613.Pyramid
end
end

section
/- SPDX-License-Identifier: Apache-2.0
The new determinant has one scale factor per column and one per original
coordinate. All certificates may therefore work in integer units.
-/
open Finset Matrix
noncomputable section
namespace EXBrick.SW613.Pyramid
open EXBrick.SW613.Volume

variable {n : ℕ}

theorem det_vertices (v : Fin (n+1) → Fin n → ℝ) (g : Fin (n+1) → ℝ) :
    (affine (vertices v g)).det = (affine v).det / (∏ i, g i) / (1000000:ℝ)^n := by
  let M := affine (vertices v g)
  let s : Fin (n+1) → ℝ := Fin.cons 1 (fun _ => (1000000:ℝ)⁻¹)
  let A := Matrix.of fun i j => s i * affine v i j
  have he : M.submatrix (0 : Fin (n+2)).succAbove Fin.succ =
      Matrix.of fun i j => (g j)⁻¹ * A i j := by
    ext i j
    cases i using Fin.cases <;>
      simp [M,affine,A,s,vertices,div_eq_mul_inv] <;> ring
  have h₀ (i : Fin (n+2)) (hi : i ≠ 0) : M i 0 = 0 := by
    cases i using Fin.cases
    · exact (hi rfl).elim
    simp [M,affine,vertices]
  change M.det = _
  rw [Matrix.det_succ_column_zero,Finset.sum_eq_single 0]
  · rw [he,Matrix.det_mul_row]
    change (-1:ℝ)^0 * 1 * _ = _
    unfold A
    rw [Matrix.det_mul_column,Fin.prod_univ_succ (f := s)]
    simp only [s,Fin.cons_zero,Fin.cons_succ,prod_const,card_univ,Fintype.card_fin,
      prod_inv_distrib,inv_pow,div_eq_mul_inv]
    ring
  · intro i _ hi
    rw [h₀ i hi,mul_zero,zero_mul]
  simp

end EXBrick.SW613.Pyramid
end
end

section
/- SPDX-License-Identifier: Apache-2.0
The pyramid over the positive unit cube is the portion of a larger unit
cube whose second coordinate is largest. Its volume is bounded below
using coordinate permutations. Ties cause no problem for this direction.
-/
open Finset MeasureTheory
open scoped ENNReal Classical
noncomputable section
namespace EXBrick.SW613.Pyramid
open EXBrick.SW613.Volume

def pole (n : ℕ) : Fin (n+2) := (0 : Fin (n+1)).succ

def pyramid (n : ℕ) : Set (Fin (n+2) → ℝ) :=
  {u | (∀ i, u i ∈ Set.Ioc 0 1) ∧ ∀ i, u i ≤ u (pole n)}

variable {n : ℕ}

theorem pyramid_measurable (n : ℕ) : MeasurableSet (pyramid n) := by
  have h : MeasurableSet {u : Fin (n+2) → ℝ | ∀ i, u i ∈ Set.Ioc 0 1} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_Ioc.preimage (measurable_pi_apply i)
  have g : MeasurableSet {u : Fin (n+2) → ℝ | ∀ i, u i ≤ u (pole n)} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le
      (measurable_pi_apply i) (measurable_pi_apply (pole n))
  exact h.inter g

theorem pyramid_volume (μ : Measure ℝ) [SigmaFinite μ] (hμ : μ (Set.Ioc 0 1) = 1) (n : ℕ) :
    1 ≤ ((n+2 : ℕ):ℝ≥0∞) * product μ (n+2) (pyramid n) := by
  let σ i := Equiv.swap (pole n) i
  let T i := MeasurableEquiv.piCongrLeft (fun _ => ℝ) (σ i)
  let B i := T i ⁻¹' pyramid n
  have hB (i : Fin (n+2)) : product μ (n+2) (B i) = product μ (n+2) (pyramid n) :=
    (measurePreserving_piCongrLeft (fun _ : Fin (n+2) => μ) (σ i)).measure_preimage
      (pyramid_measurable n).nullMeasurableSet
  let C := (Set.univ : Set (Fin (n+2))).pi (fun _ => Set.Ioc (0:ℝ) 1)
  have hC : product μ (n+2) C = 1 := by
    simp only [C,product,Measure.pi_pi,hμ,prod_const_one]
  have hs : C ⊆ ⋃ i, B i := by
    intro u hu
    obtain ⟨i,_,hi⟩ := exists_max_image univ u univ_nonempty
    have ht (j : Fin (n+2)) : T i u (σ i j) = u j := by
      unfold T
      rw [MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply_apply]
    have hi' : T i u (pole n) = u i := by
      simpa only [σ,Equiv.swap_apply_right] using ht i
    refine Set.mem_iUnion.mpr ⟨i,?_,?_⟩
    · intro k
      obtain ⟨j,rfl⟩ := (σ i).surjective k
      rw [ht]
      exact hu j (Set.mem_univ _)
    intro k
    obtain ⟨j,rfl⟩ := (σ i).surjective k
    rw [ht,hi']
    exact hi j (mem_univ _)
  have h := (measure_mono (μ := product μ (n+2)) hs).trans (measure_iUnion_fintype_le _ _)
  simpa only [hC,hB,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using h

end EXBrick.SW613.Pyramid
end
end

section
/- SPDX-License-Identifier: Apache-2.0
The image of a pyramid under a triangular matrix has a prescribed base,
independently of the denominators used for the projection.
-/
noncomputable section
namespace EXBrick.SW613.Pyramid

variable {n : ℕ}

def fan (a b : Fin (n+2) → ℝ) (g : ℝ) : Set (Fin (n+2) → ℝ) :=
  {z | 0 < z (pole n) ∧ z (pole n) * g ≤ 1 ∧
    ∀ i, z (pole n) * a i < z i ∧ z i ≤ z (pole n) * (a i + b i)}

theorem fan_measurable (a b : Fin (n+2) → ℝ) (g : ℝ) : MeasurableSet (fan a b g) := by
  have hm (j : Fin (n+2)) : Measurable (fun z : Fin (n+2) → ℝ => z j) :=
    measurable_pi_apply j
  have h : MeasurableSet {z : Fin (n+2) → ℝ | ∀ i,
      z (pole n) * a i < z i ∧ z i ≤ z (pole n) * (a i + b i)} := by
    simp only [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    have h₁ : MeasurableSet {z : Fin (n+2) → ℝ | z (pole n) * a i < z i} :=
      measurableSet_lt ((hm (pole n)).mul_const (a i)) (hm i)
    have h₂ : MeasurableSet {z : Fin (n+2) → ℝ | z i ≤ z (pole n) * (a i + b i)} :=
      measurableSet_le (hm i) ((hm (pole n)).mul_const (a i+b i))
    exact h₁.inter h₂
  have h₀ : MeasurableSet {z : Fin (n+2) → ℝ | 0 < z (pole n)} :=
    measurableSet_lt measurable_const (hm (pole n))
  have h₁ : MeasurableSet {z : Fin (n+2) → ℝ | z (pole n) * g ≤ 1} :=
    measurableSet_le ((hm (pole n)).mul_const g) measurable_const
  exact h₀.inter (h₁.inter h)

end EXBrick.SW613.Pyramid
end
end

section
open Finset Matrix
noncomputable section
namespace EXBrick.SW613.Pyramid

variable {n : ℕ}

def stretch (a b : Fin (n+2) → ℝ) (g : ℝ) : Matrix (Fin (n+2)) (Fin (n+2)) ℝ :=
  Matrix.of fun i j => (if i = j then b i / g else 0) +
    if pole n = j then a i / g else 0

theorem det_stretch (a b : Fin (n+2) → ℝ) (g : ℝ) (ha : a (pole n) = 0)
    (ha₀ : a 0 = 0) :
    (stretch a b g).det = (∏ i, b i) / g^(n+2) := by
  have h : (stretch a b g).IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    simp only [stretch,Matrix.of_apply,ite_eq_right hij.ne,zero_add]
    split
    · next he =>
      have hi : i = 0 := by
        rw [← he] at hij
        change i.val < 1 at hij
        apply Fin.ext
        change i.val = 0
        omega
      rw [hi,ha₀,zero_div]
    rfl
  rw [Matrix.det_of_isLowerTriangular _ h]
  have hdiag (i : Fin (n+2)) : stretch a b g i i = b i / g := by
    simp only [stretch,Matrix.of_apply,ite_true]
    split
    · next he => rw [← he,ha,zero_div,add_zero]
    rw [add_zero]
  simp only [hdiag,prod_div_distrib,prod_const,card_univ,Fintype.card_fin]

theorem stretch_apply (a b u : Fin (n+2) → ℝ) (g : ℝ) (i : Fin (n+2)) :
    ((stretch a b g).mulVec u) i = b i / g * u i + a i / g * u (pole n) := by
  simp only [stretch,Matrix.mulVec,dotProduct,Matrix.of_apply,add_mul,ite_mul,zero_mul,
    sum_add_distrib,sum_ite_eq,mem_univ,ite_true]

theorem stretch_fan (a b : Fin (n+2) → ℝ) (g : ℝ) (ha : a (pole n) = 0)
    (hb : b (pole n) = 1) (hg : 0 < g) (hpos : ∀ i, 0 < b i) :
    (stretch a b g).mulVec '' pyramid n ⊆ fan a b g := by
  rintro _ ⟨u,hu,rfl⟩
  have hc : ((stretch a b g).mulVec u) (pole n) = u (pole n) / g := by
    rw [stretch_apply,ha,hb,zero_div,zero_mul,add_zero]
    ring
  refine ⟨hc.symm ▸ div_pos (hu.1 _).1 hg,?_,?_⟩
  · rw [hc,div_mul_cancel₀ _ hg.ne']
    exact (hu.1 _).2
  intro i
  rw [hc,stretch_apply]
  constructor
  · have h := mul_pos (div_pos (hpos i) hg) (hu.1 i).1
    exact lt_of_eq_of_lt (by ring) (lt_add_of_pos_left _ h)
  have h := mul_le_mul_of_nonneg_left (hu.2 i) (div_pos (hpos i) hg).le
  exact (add_le_add_left h _).trans_eq (by ring)

end EXBrick.SW613.Pyramid
end
end

section
/- SPDX-License-Identifier: Apache-2.0
The lower bound uses the volume of a linearly stretched pyramid. The
upper bound uses the linear graph over the projected simplex.
-/
open Finset MeasureTheory
open scoped ENNReal Classical
noncomputable section
namespace EXBrick.SW613.Pyramid
open EXBrick.SW613.Volume

variable {n : ℕ}

theorem fan_volume (μ : Measure ℝ) [SigmaFinite μ] (hμ : μ (Set.Ioc 0 1) = 1)
    (hj : Jacobian μ (n+2)) (a b : Fin (n+2) → ℝ) (g : ℝ)
    (ha : a (pole n) = 0) (ha₀ : a 0 = 0) (hb : b (pole n) = 1)
    (hg : 0 < g) (hpos : ∀ i, 0 ≤ b i) :
    ENNReal.ofReal ((∏ i, b i) / g^(n+2)) ≤
      ((n+2 : ℕ):ℝ≥0∞) * product μ (n+2) (fan a b g) := by
  by_cases hu : ∀ i, 0 < b i
  · have h := measure_mono (μ := product μ (n+2)) (stretch_fan a b g ha hb hg hu)
    rw [hj,det_stretch a b g ha ha₀,abs_of_nonneg
      (div_nonneg (prod_nonneg fun i _ => hpos i) (pow_pos hg _).le)] at h
    refine le_trans ?_ (mul_le_mul_right h ((n+2 : ℕ):ℝ≥0∞))
    rw [mul_left_comm]
    exact le_mul_of_one_le_right' (pyramid_volume μ hμ n)
  push Not at hu
  obtain ⟨i,hi⟩ := hu
  rw [prod_eq_zero (mem_univ i) (le_antisymm hi (hpos i)),zero_div,ENNReal.ofReal_zero]
  exact bot_le

theorem plot_volume (v : Fin (n+1) → Fin n → ℝ) (p g : Fin (n+1) → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hg : ∀ i, 0 < g i) :
    ((n+2).factorial : ℝ≥0∞) * volume (plot v p g) ≤
      ENNReal.ofReal ((∑ i, p i / g i) * |(affine v).det| /
        (∏ i, g i) / (1000000:ℝ)^n) := by
  have hl (j : Fin (n+2)) : 0 ≤ lift p g j := by
    cases j using Fin.cases with
    | zero => exact le_rfl
    | succ i => exact div_nonneg (hp i) (hg i).le
  refine (graph_le (vertices v g) (lift p g) hl).trans_eq ?_
  congr 1
  rw [det_vertices,abs_div,abs_div,abs_of_pos (prod_pos fun i _ => hg i),
    abs_of_pos (pow_pos (by norm_num : (0:ℝ) < 1000000) n),Fin.sum_univ_succ]
  simp only [lift,Fin.cons_zero,Fin.cons_succ,zero_add,mul_div_assoc]

end EXBrick.SW613.Pyramid
end
end

section
/- SPDX-License-Identifier: Apache-2.0
Allocate each tuple a disjoint pyramid. The rank estimates allocate slots
with a small positive shift. Remove that shift before scaling so that the
projected coordinates give one-sided lower bounds for the original labels.
-/
open Finset MeasureTheory
open scoped ENNReal Classical
noncomputable section
namespace EXBrick.SW613.Pyramid
open EXBrick.SW613.Slots EXBrick.SW613.Volume

variable {n : ℕ} {P s : Finset ℕ} {x m l : ℕ → ℝ}

def lower (l : ℕ → ℝ) (s : Finset ℕ) (hc : s.card = n) : Fin (n+2) → ℝ :=
  Fin.cons 0 (Fin.cons 0 fun i => l (s.orderEmbOfFin hc i) - 1/10^10)

def widths (m : ℕ → ℝ) (s : Finset ℕ) (hc : s.card = n) (H g : ℝ) :
    Fin (n+2) → ℝ :=
  Fin.cons (H*g^(n+2)) (Fin.cons 1 fun i => m (s.orderEmbOfFin hc i))

def atom (l m : ℕ → ℝ) (s : Finset ℕ) (hc : s.card = n) (H g : ℝ) :=
  fan (lower l s hc) (widths m s hc H g) g

def project (z : Fin (n+2) → ℝ) : Fin (n+1) → ℝ :=
  Fin.cons (z 0 / z (pole n)) (fun i => z i.succ.succ / z (pole n) + 1/10^10)

theorem atom_project {hc : s.card = n} {H g : ℝ} {z : Fin (n+2) → ℝ}
    (hz : z ∈ atom l m s hc H g) :
    project z ∈ prism l m s hc (H*g^(n+2)) := by
  intro i _
  cases i using Fin.cases with
  | zero =>
    have h := hz.2.2 0
    simp only [lower,widths,Fin.cons_zero,mul_zero,zero_add] at h
    simp only [project,Fin.cons_zero,Set.mem_Ioc]
    exact ⟨div_pos h.1 hz.1,(div_le_iff₀ hz.1).mpr (h.2.trans_eq (mul_comm _ _))⟩
  | succ i =>
    have h := hz.2.2 i.succ.succ
    simp only [lower,widths,Fin.cons_succ] at h
    simp only [project,Fin.cons_succ,Set.mem_Ioc]
    constructor
    · rw [← sub_lt_iff_lt_add,lt_div_iff₀ hz.1,mul_comm]
      exact h.1
    rw [← le_sub_iff_add_le,div_le_iff₀ hz.1,mul_comm,add_sub_right_comm]
    exact h.2

theorem atom_volume (μ : Measure ℝ) [SigmaFinite μ] (hμ : μ (Set.Ioc 0 1) = 1)
    (hj : Jacobian μ (n+2)) (hc : s.card = n) (l : ℕ → ℝ) (H g : ℝ)
    (hH : 0 ≤ H) (hg : 0 < g) (hm : ∀ i ∈ s, 0 ≤ m i) :
    ENNReal.ofReal (H * ∏ i ∈ s, m i) ≤
      ((n+2:ℕ):ℝ≥0∞) * product μ (n+2) (atom l m s hc H g) := by
  have hw (i : Fin (n+2)) : 0 ≤ widths m s hc H g i := by
    cases i using Fin.cases with
    | zero => exact mul_nonneg hH (pow_pos hg _).le
    | succ i =>
      cases i using Fin.cases with
      | zero => exact zero_le_one
      | succ i => exact hm _ (s.orderEmbOfFin_mem hc i)
  refine le_trans (le_of_eq ?_) (fan_volume μ hμ hj (lower l s hc) _ g rfl rfl rfl hg hw)
  congr 1
  rw [Fin.prod_univ_succ,Fin.prod_univ_succ]
  simp only [widths,Fin.cons_zero,Fin.cons_succ,one_mul]
  rw [mul_right_comm,mul_div_cancel_right₀ _ (pow_pos hg _).ne']
  congr 1
  conv_lhs => rw [← s.map_orderEmbOfFin_univ hc,prod_map]
  rfl

theorem sum_atom (μ : Measure ℝ) [SigmaFinite μ] (hμ : μ (Set.Ioc 0 1) = 1)
    (hj : Jacobian μ (n+2)) (Fs : Finset (Finset ℕ)) (H g : Finset ℕ → ℝ)
    (hm : ∀ i ∈ P, 0 ≤ m i) (hl : Slots P x m l (1/10^10))
    (hc : ∀ s ∈ Fs, s.card = n) (hs : ∀ s ∈ Fs, s ⊆ P)
    (hH : ∀ s ∈ Fs, 0 ≤ H s) (hg : ∀ s ∈ Fs, 0 < g s)
    (R : Set (Fin (n+2) → ℝ))
    (hR : ∀ s, ∀ h : s ∈ Fs, atom l m s (hc s h) (H s) (g s) ⊆ R) :
    ENNReal.ofReal (∑ s ∈ Fs, H s * ∏ i ∈ s, m i) ≤
      ((n+2:ℕ):ℝ≥0∞) * product μ (n+2) R := by
  let box (s : ↥Fs) := atom l m s.val (hc _ s.property) (H s.val) (g s.val)
  have hd : (↑Fs.attach : Set ↥Fs).PairwiseDisjoint box := by
    intro s _ t _ hne
    exact Set.disjoint_left.mpr fun _ hz hz' => hne (Subtype.ext
      (prism_unique (hs _ s.property) (hs _ t.property) hl (atom_project hz) (atom_project hz')))
  have hsub : (⋃ s ∈ Fs.attach, box s) ⊆ R := by
    intro z hz
    obtain ⟨s,_,h⟩ := Set.mem_iUnion₂.mp hz
    exact hR _ s.property h
  refine le_trans ?_ (mul_le_mul_right (measure_mono hsub) _)
  rw [measure_biUnion_finset hd (fun s _ => fan_measurable _ _ _),mul_sum,
    ENNReal.ofReal_sum_of_nonneg (fun s h => mul_nonneg (hH s h)
      (prod_nonneg fun i hi => hm i (hs s h hi))),← Finset.sum_attach]
  exact sum_le_sum fun s _ => atom_volume μ hμ hj _ _ _ _ (hH _ s.property)
    (hg _ s.property) (fun i hi => hm i (hs _ s.property hi))

end EXBrick.SW613.Pyramid
end
end

section
/- SPDX-License-Identifier: Apache-2.0
Lift the rank argument from Switch.Volume to one further coordinate.
The same prime slots are used, with the one-sided displacement removed
before the linear projection.  In each tuple the scale can be chosen
independently, as distinct tuples have disjoint projected bases.
-/
open Finset MeasureTheory
open scoped ENNReal Classical
noncomputable section
namespace EXBrick.SW613.Pyramid
open EXBrick.SW613.Star EXBrick.SW613.Slots EXBrick.SW613.Volume High

def area (ν : ℝ) (n : ℕ) : Set (Fin (n+2) → ℝ) :=
  {z | ∃ (u X : Fin n → ℝ) (t h r : ℝ),
    let Δ := 0.613 - (∑ i, u i) - 2*t
    (∀ i, 0.01 ≤ u i ∧ u i ≤ 0.204318) ∧ Monotone u ∧
    (∀ (i : Fin n), i.val = 0 → u i = t) ∧
    (∀ i : Fin n, Odd (Ici i).card → (∑ j ∈ Ici i, u j) + 2*u i ≤ 0.613) ∧
    0 ≤ Δ ∧ Δ < 1.5*t - 0.02356 ∧
    (n = 1 → min 0.200997 (firstCap ν) ≤ t) ∧
    (1 < n → ∀ i, u i ≤ min 0.201 (firstCap ν)) ∧
    (1 < n → ¬ Fits ν (univ.val.map u) t) ∧
    StrictMono X ∧ (∀ i, X i ≤ 1000000*u i ∧ 1000000*u i ≤ X i+0.0001) ∧
    0 < r ∧ 0 < h ∧ h ≤ r * (fee t Δ * t^2) ∧
    r^(n+2) * (t^2 * ∏ i, u i) ≤ 1 ∧ z = point h r X}

variable {ν : ℝ} {n : ℕ} {P s : Finset ℕ} {x w : ℕ → ℝ} {f : Finset ℕ → ℝ}

def scale (x : ℕ → ℝ) (s : Finset ℕ) :=
  if h : s.Nonempty then x (s.min' h)^2 * ∏ i ∈ s, x i else 1

theorem scale_pos (hs : Bad ν P x w f s) : 0 < scale x s := by
  have hx (i : ℕ) (hi : i ∈ s) : 0 < x i :=
    lt_of_lt_of_le (by norm_num) (hs.low i hi)
  rw [scale,dite_eq_left hs.ne]
  exact mul_pos (pow_pos (hx _ (min'_mem _ _)) _) (prod_pos hx)

theorem atom_area {l : ℕ → ℝ} {g : ℝ} (hs : Bad ν P x w f s)
    (hc : s.card = n) (hu : ∀ i ∈ P, x i ≤ 0.204318)
    (hl : Slots (P.filter (fun i => 0.01 ≤ x i)) x (fun i => w i * x i) l (1/10^10))
    (hgp : 0 < g) (he : g^(n+2) = scale x s) :
    atom l (fun i => w i * x i) s hc (height x s) g ⊆ area ν n := by
  intro z hz
  let e := s.orderEmbOfFin hc
  let u := fun i => x (e i)
  let t := x (s.min' hs.ne)
  have hm (i : Fin n) : e i ∈ s := s.orderEmbOfFin_mem hc i
  have hmap : univ.map e.toEmbedding = s := s.map_orderEmbOfFin_univ hc
  have hsum : ∑ i ∈ s, x i = ∑ i, u i := by
    conv_lhs => rw [← hmap,sum_map]
    rfl
  have hp : ∏ i ∈ s, x i = ∏ i, u i := by
    conv_lhs => rw [← hmap,prod_map]
    rfl
  have hg : gap x s (s.min' hs.ne) = 0.613 - (∑ i, u i) - 2*t := by
    rw [gap,hsum]
  have hsub : s ⊆ P.filter (fun i => 0.01 ≤ x i) :=
    fun i hi => mem_filter.mpr ⟨hs.sub hi,hs.low i hi⟩
  have hz' := atom_project hz
  obtain ⟨h₁,h₂⟩ := prism_bounds hsub hs.ordered hl hz'
  let r := z (pole n)
  let X := fun i : Fin n => 1000000 * (z i.succ.succ / r)
  have hr : 0 < r := hz.1
  have hX (i : Fin n) : X i ≤ 1000000*u i ∧ 1000000*u i ≤ X i+0.0001 := by
    have hv : z i.succ.succ / r + 1/10^10 ∈ Set.Ioc (u i) (u i+1/10^10) := h₂ i
    unfold X
    constructor <;> linarith only [hv.1,hv.2]
  have hX' : StrictMono X := by
    intro i j hij
    have hv : z i.succ.succ / r + 1/10^10 < z j.succ.succ / r + 1/10^10 := h₁ hij
    unfold X
    linarith only [hv]
  have he' : g^(n+2) = t^2 * ∏ i, u i := by
    rw [he,scale,dite_eq_left hs.ne,hp]
  have hh := prism_height hz'
  change z 0 / r ∈ Set.Ioc 0 (height x s * g^(n+2)) at hh
  have hz₀ : 0 < z 0 := (div_pos_iff_of_pos_right hr).mp hh.1
  have hz₁ : z 0 ≤ r * (fee t (0.613 - (∑ i, u i) - 2*t) * t^2) := by
    have hx : 0 < ∏ i, u i := prod_pos fun i _ =>
      lt_of_lt_of_le (by norm_num) (hs.low _ (hm i))
    have h := (div_le_iff₀ hr).mp hh.2
    rw [height,dite_eq_left hs.ne,hg,hp,he'] at h
    refine h.trans_eq ?_
    change fee t _ / _ * _ * r = _
    field_simp
  have hb : r^(n+2) * (t^2 * ∏ i, u i) ≤ 1 := by
    rw [← he',← mul_pow]
    exact pow_le_one₀ (mul_pos hr hgp).le hz.2.1
  refine ⟨u,X,t,z 0,r,fun i => ⟨hs.low _ (hm i),hu _ (hs.sub (hm i))⟩,
    fun i j h => hs.ordered _ (hm i) _ (hm j) (e.monotone h),?_,?_,
    hg ▸ hs.gap_nonneg,hg ▸ hs.narrow,fun h => hs.single (hc.trans h),
    fun h i => hs.cap (by omega) _ (hm i),?_,hX',hX,hr,hz₀,hz₁,hb,?_⟩
  · intro i hi
    obtain ⟨i,h⟩ := i
    change i = 0 at hi
    subst i
    exact congrArg x (orderEmbOfFin_zero hc h)
  · intro i hi
    have he : s.filter (e i ≤ ·) = (Ici i).map e.toEmbedding := by
      conv_lhs => rw [← hmap,filter_map]
      congr 1
      ext j
      simp only [mem_filter,mem_univ,true_and,mem_Ici]
      exact e.le_iff_le
    have ho : Odd (s.filter (e i ≤ ·)).card := by rwa [he,card_map]
    have hh := hs.cubes _ (hm i) ho
    rw [gap,he,sum_map] at hh
    change 0 ≤ 0.613 - (∑ j ∈ Ici i, u j) - 2*u i at hh
    linarith only [hh]
  · intro h
    have he : s.val.map x = univ.val.map u := by
      conv_lhs => rw [← hmap,Finset.map_val,Multiset.map_map]
      rfl
    rw [← he]
    exact hs.blocked (by omega)
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      simp only [point,X,Fin.cons_succ]
      field_simp

theorem rank_bound_general (μ : Measure ℝ) [SigmaFinite μ]
    (hμ : ∀ a b : ℝ, μ (Set.Ioc a b) = ENNReal.ofReal (b-a))
    (hj : Jacobian μ (n+2)) (Fs : Finset (Finset ℕ)) (hw : ∀ i ∈ P, 0 ≤ w i)
    (hu : ∀ i ∈ P, x i ≤ 0.204318)
    (hm : ∀ a b : ℝ, 0.01 ≤ a → a ≤ b → b ≤ 1 →
      (∑ i ∈ P with a ≤ x i ∧ x i ≤ b, w i * x i) ≤ b-a+1/10^10)
    (hs : ∀ s ∈ Fs, Bad ν P x w f s) (hc : ∀ s ∈ Fs, s.card = n) :
    ENNReal.ofReal (∑ s ∈ Fs, f s) ≤ ((n+2:ℕ):ℝ≥0∞) * product μ (n+2) (area ν n) := by
  let Q := P.filter (fun i => 0.01 ≤ x i)
  let m := fun i => w i * x i
  have hn (i : ℕ) (hi : i ∈ Q) : 0 ≤ m i := mul_nonneg (hw i (mem_filter.mp hi).1)
    ((show (0:ℝ) ≤ 0.01 by norm_num).trans (mem_filter.mp hi).2)
  have hmass (p : ℕ) (hp : p ∈ Q) (q : ℕ) (hq : q ∈ Q) (hpq : x p ≤ x q) :
      (∑ i ∈ Q with x p ≤ x i ∧ x i ≤ x q, m i) ≤ x q-x p+1/10^10 := by
    have h₀ := (mem_filter.mp hp).2
    have h₁ := hu q (mem_filter.mp hq).1
    have he : Q.filter (fun i => x p ≤ x i ∧ x i ≤ x q) =
        P.filter (fun i => x p ≤ x i ∧ x i ≤ x q) := by
      ext i
      simp only [Q,mem_filter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h₀.trans h.2.1⟩,h.2⟩⟩
    rw [he]
    exact hm _ _ h₀ hpq (by linarith only [h₁])
  obtain ⟨l,hl⟩ := EXBrick.SW613.Slots.assign hn hmass
  have hsub (s : Finset ℕ) (h : s ∈ Fs) : s ⊆ Q := fun i hi =>
    mem_filter.mpr ⟨(hs s h).sub hi,(hs s h).low i hi⟩
  have hH (s : Finset ℕ) (h : s ∈ Fs) := (hs s h).height_nonnegative
  have hroot (s : Finset ℕ) : ∃ g : ℝ, 0 < g ∧ (s ∈ Fs → g^(n+2) = scale x s) := by
    by_cases h : s ∈ Fs
    · obtain ⟨g,hg,he⟩ := root_exists (scale_pos (hs s h)) (show 0 < n+2 by omega)
      exact ⟨g,hg,fun _ => he⟩
    exact ⟨1,zero_lt_one,fun hs => (h hs).elim⟩
  choose g hg he using hroot
  have hμ' : μ (Set.Ioc 0 1) = 1 := by rw [hμ,sub_zero,ENNReal.ofReal_one]
  exact (ENNReal.ofReal_le_ofReal (sum_le_sum (fun s h => (hs s h).cost_height))).trans
    (sum_atom μ hμ' hj Fs (height x) g hn hl hc hsub hH (fun s _ => hg s)
      _ (fun s h => atom_area (hs s h) (hc s h) hu hl (hg s) (he s h)))

theorem rank_bound (Fs : Finset (Finset ℕ))
    (hm : Wang2.Tail.Measure P x w 0.204318)
    (hs : ∀ s ∈ Fs, Bad ν P x w f s) (hc : ∀ s ∈ Fs, s.card = n) :
    ENNReal.ofReal (∑ s ∈ Fs, f s) ≤ ((n+2:ℕ):ℝ≥0∞) * volume (area ν n) :=
  rank_bound_general volume (fun _ _ => Real.volume_Ioc) (jacobian_volume _) Fs
    hm.nn hm.cap hm.moment hs hc

end EXBrick.SW613.Pyramid
end
end

section
open Finset
noncomputable section
namespace EXBrick.SW613.Pyramid

variable {n : ℕ}

def D (U : Fin n → ℝ) (i : Fin n) : ℝ :=
  0.613 - (∑ j, U j) / 1000000 - 2*U i / 1000000

def T (U : Fin n → ℝ) (i : Fin n) : ℝ :=
  U i / 1000000 + 1/10^10

def Locus (hn : 0 < n) (v : Fin (n+1) → Fin n → ℝ)
    (g : Fin (n+1) → ℝ) (A B : ℝ) : Prop :=
  let j₀ : Fin n := ⟨0,hn⟩
  (∀ i, 0 < g i) → (∀ i j, 0 ≤ v i j) → (∀ i, 0 ≤ D (v i) j₀) →
  (∀ i, g i ^ (n+2) ≤ (v i j₀ / 1000000)^2 * ∏ j, (v i j / 1000000)) →
  0 ≤ A → 0 ≤ B →
  ((A = 2.005 ∧ B = 0.0045) ∨
    ((∀ i, D (v i) j₀ ≤ 0.99 * (v i j₀ / 1000000)) ∧
      ∃ q : ℝ, 0 ≤ q ∧ A = 2.005 / (1+q)^2 ∧ B = 2.005*q^2 / (1+q)^2 + 0.0045)) →
  ∀ (u X : Fin n → ℝ) (t h r : ℝ),
    let Δ := 0.613 - (∑ i, u i) - 2*t
    (∀ i, 0.01 ≤ u i ∧ u i ≤ 0.204318) →
    (∀ i : Fin n, i.val = 0 → u i = t) → 0 ≤ Δ →
    (∀ i, X i ≤ 1000000*u i ∧ 1000000*u i ≤ X i+0.0001) →
    0 < r → 0 < h → h ≤ r * (High.fee t Δ * t^2) →
    r^(n+2) * (t^2 * ∏ i, u i) ≤ 1 →
    (∃ w : Fin (n+1) → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
      ∀ j, X j = ∑ i, w i * v i j) →
    point h r X ∈ plot v (fun i => A*D (v i) j₀ + B*T (v i) j₀) g

def LocusCoarse (hn : 0 < n) (v : Fin (n+1) → Fin n → ℝ)
    (g : Fin (n+1) → ℝ) : Prop :=
  let j₀ : Fin n := ⟨0,hn⟩
  (∀ i, 0 < g i) → (∀ i j, 0 ≤ v i j) → (∀ i, 0 ≤ D (v i) j₀) →
  (∀ i, g i ^ (n+2) ≤ (v i j₀ / 1000000)^2 * ∏ j, (v i j / 1000000)) →
  ∀ (u X : Fin n → ℝ) (t h r : ℝ),
    let Δ := 0.613 - (∑ i, u i) - 2*t
    (∀ i, 0.01 ≤ u i ∧ u i ≤ 0.204318) →
    (∀ i : Fin n, i.val = 0 → u i = t) → 0 ≤ Δ →
    (∀ i, X i ≤ 1000000*u i ∧ 1000000*u i ≤ X i+0.0001) →
    0 < r → 0 < h → h ≤ r * (High.fee t Δ * t^2) →
    r^(n+2) * (t^2 * ∏ i, u i) ≤ 1 →
    (∃ w : Fin (n+1) → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
      ∀ j, X j = ∑ i, w i * v i j) →
    point h r X ∈ plot v (fun i => 1.126*T (v i) j₀) g

end EXBrick.SW613.Pyramid
end
end

section
/- SPDX-License-Identifier: Apache-2.0
The projected lower coordinates supply all denominator bounds. For the
numerator the gap is bounded from above at the lower coordinates, while
the smallest label is increased by one slot width.
-/
open Finset
noncomputable section
namespace EXBrick.SW613.Pyramid

variable {n : ℕ} {u X : Fin n → ℝ} {w g : Fin (n+1) → ℝ}
  {v : Fin (n+1) → Fin n → ℝ} {r : ℝ} {j₀ : Fin n}

private def duplicate (x : Fin n → ℝ) (j : Fin n) : Fin (n+2) → ℝ :=
  Fin.cons (x j) (Fin.cons (x j) x)

private theorem product_duplicate (x : Fin n → ℝ) (j : Fin n) :
    (∏ k, duplicate x j k) = (x j)^2 * ∏ k, x k := by
  rw [Fin.prod_univ_succ,Fin.prod_univ_succ]
  simp only [duplicate,Fin.cons_zero,Fin.cons_succ,sq,mul_assoc]

private theorem radial (hg : ∀ i, 0 < g i) (hv : ∀ i j, 0 ≤ v i j)
    (hp : ∀ i, g i ^ (n+2) ≤ (v i j₀ / 1000000)^2 * ∏ j, (v i j / 1000000))
    (hu : ∀ i, 0 < u i) (hX : ∀ i, X i ≤ 1000000*u i) (hr : 0 < r)
    (hb : r^(n+2) * ((u j₀)^2 * ∏ i, u i) ≤ 1) (hw : ∀ i, 0 ≤ w i)
    (hx : ∀ j, X j = ∑ i, w i * v i j) :
    r * (∑ i, w i * g i) ≤ 1 := by
  let d (i : Fin (n+1)) := duplicate (fun j => v i j / 1000000) j₀
  have hp' (i : Fin (n+1)) : g i ^ Fintype.card (Fin (n+2)) ≤ ∏ j, d i j := by
    rw [Fintype.card_fin]
    unfold d
    rw [product_duplicate]
    exact hp i
  have hd (i : Fin (n+1)) (j : Fin (n+2)) : 0 < d i j := by
    have h₀ (k : Fin n) : 0 ≤ v i k / 1000000 := div_nonneg (hv i k) (by norm_num)
    have h : 0 ≤ d i j := by
      cases j using Fin.cases with
      | zero => exact h₀ j₀
      | succ j =>
        cases j using Fin.cases with
        | zero => exact h₀ j₀
        | succ k => exact h₀ k
    refine h.lt_of_ne fun he => ?_
    have hz := (pow_pos (hg i) _).trans_le (hp' i)
    rw [prod_eq_zero (mem_univ j) he.symm] at hz
    exact hz.false
  have hu' (j : Fin (n+2)) : 0 < duplicate u j₀ j := by
    cases j using Fin.cases with
    | zero => exact hu j₀
    | succ j =>
      cases j using Fin.cases with
      | zero => exact hu j₀
      | succ k => exact hu k
  have hq : (∏ j, duplicate u j₀ j) ≤ r⁻¹ ^ Fintype.card (Fin (n+2)) := by
    rw [product_duplicate,Fintype.card_fin,inv_pow,← one_div,le_div_iff₀ (pow_pos hr _),
      mul_comm]
    exact hb
  have h₀ (k : Fin n) : (∑ i, w i * (v i k / 1000000)) ≤ u k := by
    simp only [div_eq_mul_inv,← mul_assoc,← sum_mul,← hx k]
    rw [← div_eq_mul_inv,div_le_iff₀ (by norm_num),mul_comm]
    exact hX k
  have he (j : Fin (n+2)) : (∑ i, w i * d i j) ≤ duplicate u j₀ j := by
    cases j using Fin.cases with
    | zero => exact h₀ j₀
    | succ j =>
      cases j using Fin.cases with
      | zero => exact h₀ j₀
      | succ k => exact h₀ k
  have h := weighted_geometric (by rw [Fintype.card_fin]; omega) hw hd hu'
    hg (inv_pos.mpr hr) hp' hq he
  exact (mul_le_mul_of_nonneg_left h hr.le).trans_eq (mul_inv_cancel₀ hr.ne')

private theorem D_mean (hs : ∑ i, w i = 1) (hx : ∀ j, X j = ∑ i, w i * v i j)
    (j : Fin n) : D X j = ∑ i, w i * D (v i) j := by
  have hsum : (∑ j, X j) = ∑ i, w i * ∑ j, v i j := by
    simp only [hx,mul_sum]
    rw [sum_comm]
  have he (i : Fin (n+1)) : w i * D (v i) j =
      w i * 0.613 - (w i * ∑ k, v i k) * (1000000:ℝ)⁻¹ - w i * v i j * (2/1000000) := by
    unfold D
    ring
  simp only [he,sum_sub_distrib,← sum_mul,hs,← hsum,← hx j]
  unfold D
  ring

private theorem T_mean (hs : ∑ i, w i = 1) (hx : ∀ j, X j = ∑ i, w i * v i j)
    (j : Fin n) : T X j = ∑ i, w i * T (v i) j := by
  simp only [T,mul_add,sum_add_distrib,div_eq_mul_inv,← mul_assoc,← sum_mul,hs,← hx j]
  ring

private theorem mean_small (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hx : ∀ j, X j = ∑ i, w i * v i j)
    (hd : ∀ i, D (v i) j₀ ≤ 0.99 * (v i j₀ / 1000000)) :
    D X j₀ ≤ 0.99 * (X j₀ / 1000000) := by
  rw [D_mean hs hx]
  refine (sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hd i) (hw i))).trans_eq ?_
  have he (i : Fin (n+1)) : w i * (0.99 * (v i j₀ / 1000000)) =
      w i * v i j₀ * (0.99 / 1000000) := by ring
  simp only [he,← sum_mul,← hx j₀]
  ring

private theorem cost_majorant {t δ A B : ℝ} (ht : 0 < t) (hd : 0 ≤ δ)
    (ht' : t ≤ T X j₀) (hd' : δ ≤ D X j₀) (hm : X j₀ ≤ 1000000 * t)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hmode : (A = 2.005 ∧ B = 0.0045) ∨
      ((∀ i, D (v i) j₀ ≤ 0.99 * (v i j₀ / 1000000)) ∧
        ∃ q : ℝ, 0 ≤ q ∧ A = 2.005 / (1+q)^2 ∧ B = 2.005*q^2 / (1+q)^2 + 0.0045))
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hx : ∀ j, X j = ∑ i, w i * v i j) :
    High.fee t δ * t^2 ≤ ∑ i, w i * (A * D (v i) j₀ + B * T (v i) j₀) := by
  have hfee : High.fee t δ * t^2 ≤ A * δ + B * t := by
    rcases hmode with ⟨rfl,rfl⟩|⟨hc,q,hq,rfl,rfl⟩
    · exact High.fee_linear ht hd
    have hδ : δ ≤ 0.99 * t := by linarith only [hd',mean_small hw hs hx hc,hm]
    rw [add_comm]
    exact High.fee_tangent ht hd hδ hq
  refine (hfee.trans (add_le_add (mul_le_mul_of_nonneg_left hd' hA)
    (mul_le_mul_of_nonneg_left ht' hB))).trans_eq ?_
  rw [D_mean hs hx,T_mean hs hx,mul_sum,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem locus_plot (hn : 0 < n) (v : Fin (n+1) → Fin n → ℝ)
    (g : Fin (n+1) → ℝ) (A B : ℝ) : Locus hn v g A B := by
  let j : Fin n := ⟨0,hn⟩
  intro hg hv _ hp hA hB hmode u X t h r δ hu ht hd hX hr hh hfee hb hhull
  obtain ⟨w,hw,hs,hx⟩ := hhull
  have h₀ : u j = t := ht j rfl
  have hu' (i : Fin n) : 0 < u i := lt_of_lt_of_le (by norm_num) (hu i).1
  have ht' : 0 < t := h₀ ▸ hu' j
  have htT : t ≤ T X j := by unfold T; linarith only [h₀,(hX j).2]
  have hm : X j ≤ 1000000*t := h₀ ▸ (hX j).1
  have hD : 0.613 - (∑ i, u i) - 2*t ≤ D X j := by
    have hh := sum_le_sum (s := univ) (fun i _ => (hX i).1)
    rw [← mul_sum] at hh
    unfold D
    linarith only [hh,hm]
  refine mem_plot hw hs hg hh.le hr hx
    (radial hg hv hp hu' (fun i => (hX i).1) hr (by rw [h₀]; exact hb) hw hx) ?_
  exact hfee.trans (mul_le_mul_of_nonneg_left
    (cost_majorant ht' hd htT hD hm hA hB hmode hw hs hx) hr.le)

theorem locus_coarse (hn : 0 < n) (v : Fin (n+1) → Fin n → ℝ)
    (g : Fin (n+1) → ℝ) : LocusCoarse hn v g := by
  let j : Fin n := ⟨0,hn⟩
  intro hg hv _ hp u X t h r δ hu ht _ hX hr hh hfee hb hhull
  obtain ⟨w,hw,hs,hx⟩ := hhull
  have h₀ : u j = t := ht j rfl
  have hu' (i : Fin n) : 0 < u i := lt_of_lt_of_le (by norm_num) (hu i).1
  have ht' : 0 < t := h₀ ▸ hu' j
  have htT : t ≤ T X j := by unfold T; linarith only [h₀,(hX j).2]
  refine mem_plot hw hs hg hh.le hr hx
    (radial hg hv hp hu' (fun i => (hX i).1) hr (by rw [h₀]; exact hb) hw hx) ?_
  refine hfee.trans (mul_le_mul_of_nonneg_left ?_ hr.le)
  refine ((High.fee_coarse ht').trans
    (mul_le_mul_of_nonneg_left htT (by norm_num))).trans_eq ?_
  rw [T_mean hs hx,mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

end EXBrick.SW613.Pyramid
end
end
