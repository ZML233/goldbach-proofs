import Conjectures.Erdos.Oai14OrderTriple.Lot
import Conjectures.Erdos.Oai14OrderTriple.Scales2

/-
SPDX-License-Identifier: Apache-2.0
Weakly separated signed intervals and a metric with strictly separated endpoints.
-/
noncomputable section
namespace OrderTriple
open Pivots Finset Real Filter Topology
open scoped Classical BigOperators ComplexConjugate Matrix
variable {D : Type} {i j : D} {s ε : ℝ}
structure Edges (D : Type) where
  a : D → ℝ
  b : D → ℝ
  pos : ∀ i, a i < b i
  same : D → D → Prop
  eqv : Equivalence same
  sep : ∀ {i j}, same i j → i ≠ j → b i ≤ a j ∨ b j ≤ a i

namespace Edges
variable (M : Edges D)

def w (i : D) := M.b i - M.a i
lemma width_pos (i : D) : 0 < M.w i := sub_pos.mpr (M.pos i)

def slide (s : ℝ) (x : D → ℝ) (i : D) := x i + s * M.b i

lemma above (hs : 0 < s) (h : M.b i ≤ M.a j) :
    M.slide s M.b i < M.slide s M.a j := by
  exact add_lt_add_of_le_of_lt h (mul_lt_mul_of_pos_left (h.trans_lt (M.pos j)) hs)

def line (hs : 0 < s) : Line D where
  a := M.slide s M.a
  b := M.slide s M.b
  pos i := add_lt_add_left (M.pos i) _
  same := M.same
  eqv := M.eqv
  sep h e := (M.sep h e).imp (M.above hs) (M.above hs)

lemma before (hs : 0 < s) :
    (M.line hs).lt i j ↔ M.same i j ∧ M.b i ≤ M.a j := by
  constructor
  · intro h
    exact ⟨h.1,(M.sep h.1 ((M.line hs).lt_ne h)).resolve_right fun u =>
      not_lt_of_ge h.2.le ((M.above hs u).trans ((M.line hs).pos i))⟩
  · exact fun h => ⟨h.1,(M.above hs h.2).trans ((M.line hs).pos j)⟩

lemma width (hs : 0 < s) (i : D) : (M.line hs).w i = M.w i := by
  simp [Line.w,line,slide,w]

def hinge (s : ℝ) (x y : D → ℝ) (i j : D) :=
  |y j - x i| * log (M.slide s y j - M.slide s x i)

def face (s : ℝ) (i j : D) :=
  M.hinge s M.a M.b i j - M.hinge s M.b M.b i j -
    M.hinge s M.a M.a i j + M.hinge s M.b M.a i j

lemma hinge_swap (s : ℝ) (x y : D → ℝ) (i j : D) :
    M.hinge s x y i j = M.hinge s y x j i := by
  rw [hinge,hinge,abs_sub_comm,← neg_sub (M.slide s x i),log_neg_eq_log]

lemma face_swap (s : ℝ) (i j : D) : M.face s i j = M.face s j i := by
  unfold face
  simp only [hinge_swap M s _ _ i j]
  ring

lemma face_self (s : ℝ) (i : D) : M.face s i i = 2 * (M.w i * log (M.w i)) := by
  rw [face,hinge_swap M s M.b M.a]
  simp [hinge,slide,w,abs_of_pos (sub_pos.mpr (M.pos i))]
  ring

end Edges
end OrderTriple
end

/-
SPDX-License-Identifier: Apache-2.0
Expanding the two logarithmic pivots with independent nominal endpoints.
-/
noncomputable section
namespace OrderTriple.Edges
open Pivots Finset Real Filter Topology
open scoped Classical BigOperators ComplexConjugate Matrix
variable {D : Type} {i j : D} {s ε : ℝ}
variable (A : Line D) (b : D → ℝ)
def rise (i j : D) := b j * log (A.ratio j i) - b i * log (A.ratio i j)

variable [Fintype D]
lemma rises : (∑ i, b i * log (A.F i)) =
    (∑ i, b i * log (A.w i)) + ∑ i, ∑ j with A.lt i j, rise A b i j := by
  simp only [Line.log_F,mul_sub,mul_add,mul_sum,sum_sub_distrib,sum_add_distrib]
  have he : ∑ i, ∑ j with A.lt j i, b i * log (A.ratio i j) =
      ∑ i, ∑ j with A.lt i j, b j * log (A.ratio j i) := by
    simp only [sum_filter]
    rw [sum_comm]
  rw [he,add_sub_assoc,← sum_sub_distrib]
  simp only [rise,sum_sub_distrib]

lemma paired (a : D → ℝ) :
    (∑ i, (b i * log (A.F i) - a i * log (A.rev.F i))) =
    (∑ i, (b i - a i) * log (A.w i)) +
      ∑ i, ∑ j with A.lt i j, (rise A b i j - rise A.rev a j i) := by
  have he : ∑ i, ∑ j with A.rev.lt i j, rise A.rev a i j =
      ∑ i, ∑ j with A.lt i j, rise A.rev a j i := by
    simp only [sum_filter,Line.rev_lt]
    rw [sum_comm]
  rw [sum_sub_distrib,rises,rises,he]
  simp only [Line.rev_w,sub_mul,sum_sub_distrib]
  ring

end OrderTriple.Edges
end

/-
SPDX-License-Identifier: Apache-2.0
The coefficient of a closing logarithmic gap is its original gap, including zero.
-/
noncomputable section
namespace OrderTriple.Edges
open Pivots Finset Real Filter Topology
open scoped Classical BigOperators ComplexConjugate Matrix
variable {D : Type} {i j : D} {s ε : ℝ}
variable (M : Edges D)
lemma gain (hs : 0 < s) (h : (M.line hs).lt i j) :
    rise (M.line hs) M.b i j - rise (M.line hs).rev M.a j i = M.face s i j := by
  let A := M.line hs
  have h₁ : A.a i < A.b i := A.pos i
  have h₂ : A.b i < A.a j := A.gap h
  have h₃ : A.a j < A.b j := A.pos j
  have ha : A.ratio i j = (A.a j - A.b i) / (A.b j - A.b i) := by
    rw [Line.ratio,← neg_sub (A.a j),← neg_sub (A.b j),neg_div_neg_eq]
  have hb : A.rev.ratio i j = (A.b j - A.a i) / (A.a j - A.a i) := by
    simp only [Line.ratio,Line.rev,neg_sub_neg]
  have hc : A.rev.ratio j i = (A.a j - A.b i) / (A.a j - A.a i) := by
    simp only [Line.ratio,Line.rev,neg_sub_neg]
    rw [← neg_sub (A.a j),← neg_sub (A.a j),neg_div_neg_eq]
  change rise A M.b i j - rise A.rev M.a j i = _
  rw [rise,rise,ha,hb,hc,Line.ratio]
  have hu := ((M.before hs).mp h).2
  have hv := M.pos i
  have hw := M.pos j
  simp (disch := linarith) only [log_div,face,hinge]
  rw [abs_of_nonneg (sub_nonneg.mpr ((hv.le.trans hu).trans hw.le)),
    abs_of_nonneg (sub_nonneg.mpr (hu.trans hw.le)),
    abs_of_nonneg (sub_nonneg.mpr (hv.le.trans hu)),abs_of_nonneg (sub_nonneg.mpr hu)]
  simp only [A,line]
  ring

lemma hinge_limit (x y : D → ℝ) (i j : D) :
    ContinuousAt (fun t => M.hinge t x y i j) 0 := by
  by_cases h : y j = x i
  · simp [hinge,h,continuousAt_const]
  unfold hinge
  apply ContinuousAt.const_mul
  apply ContinuousAt.log
  · unfold slide
    fun_prop
  · simpa [slide] using sub_ne_zero.mpr h

lemma face_limit (i j : D) :
    ContinuousAt (fun t => M.face t i j) 0 :=
  (((M.hinge_limit _ _ _ _).sub (M.hinge_limit _ _ _ _)).sub (M.hinge_limit _ _ _ _)).add
    (M.hinge_limit _ _ _ _)

end OrderTriple.Edges
end

/-
SPDX-License-Identifier: Apache-2.0
Summing the symmetric interaction kernel including its diagonal.
-/
noncomputable section
namespace OrderTriple.Edges
open Pivots Finset Real Filter Topology
open scoped Classical BigOperators ComplexConjugate Matrix
variable {D : Type} {i j : D} {s ε : ℝ}
variable (M : Edges D)
variable [Fintype D]

def interaction (s : ℝ) := ∑ i, ∑ j, if M.same i j then M.face s i j else 0

lemma both (hs : 0 < s) : M.interaction s =
    2 * ((∑ i, M.w i * log (M.w i)) +
      ∑ i, ∑ j with (M.line hs).lt i j, M.face s i j) := by
  let A := M.line hs
  have ht (i j : D) :
      (if M.same i j then M.face s i j else 0) =
        (if i = j then M.face s i i else 0) + (if A.lt i j then M.face s i j else 0) +
          (if A.lt j i then M.face s j i else 0) := by
    by_cases he : i = j
    · subst j
      simp [M.eqv.refl i]
    rw [ite_eq_right_iff.mpr (fun e => (he e).elim),zero_add]
    by_cases h : M.same i j
    · rw [ite_eq_left_iff.mpr (fun nh => (nh h).elim)]
      rcases A.trich h he with t|t
      · have u : ¬ A.lt j i := fun d => (A.lt_self i) (A.lt_trans t d)
        simp [t,u]
      · have u : ¬ A.lt i j := fun d => (A.lt_self i) (A.lt_trans d t)
        simp [t,u,M.face_swap s i j]
    have hi : ¬ A.lt i j := fun d => h d.1
    have hj : ¬ A.lt j i := fun d => h (M.eqv.symm d.1)
    simp [h,hi,hj]
  simp only [interaction,ht,sum_add_distrib,sum_ite_eq,mem_univ,ite_true,M.face_self,
    ← mul_sum]
  rw [sum_comm (f:=fun i j => if A.lt j i then M.face s j i else 0)]
  simp only [sum_filter,A]
  ring

end OrderTriple.Edges
end

/-
SPDX-License-Identifier: Apache-2.0
Orienting reciprocal intervals by conjugation at a complex embedding.
-/
noncomputable section
namespace OrderTriple.Edges
open Pivots Finset Real Filter Topology
open scoped Classical BigOperators ComplexConjugate Matrix
variable {D : Type} {i j : D} {s ε : ℝ}
variable (M : Edges D)
structure Sign (M : Edges D) where
  neg : D → Bool
  left : ∀ i, neg i = true → M.b i < 0
  right : ∀ i, neg i = false → 0 < M.a i

namespace Sign
variable {M} (o : Sign M)
def hi (i : D) := if o.neg i then - M.a i else M.b i
def lo (i : D) := if o.neg i then - M.b i else M.a i
lemma span (i : D) : o.hi i - o.lo i = M.w i := by
  unfold hi lo w
  split <;> ring
lemma low (i : D) : 0 < o.lo i := by
  unfold lo
  cases h : o.neg i
  · exact o.right i h
  · exact neg_pos.mpr (o.left i h)
lemma high (i : D) : 0 < o.hi i := (o.low i).trans
  (sub_pos.mp ((o.span i).symm ▸ M.width_pos i))

def side (hs : 0 < s) : Side (M.line hs) where
  neg := o.neg
  ord {i j} h hi hj := by
    have := ((M.before hs).mp h).2
    linarith [o.right i hi,o.left j hj,M.pos i,M.pos j]

def start (p q : ℝ) :=
  (Energy.F p - Energy.F q + (-eulerMascheroniConstant) * (p-q))/2

variable [Fintype D]
def outlay (hs : 0 < s) (p q : ℝ) (i : D) := start p q -
  (p * log ((o.side hs).tildeL i) - q * log ((o.side hs).tildeR i))

lemma initial (hs : 0 < s) (i : D) :
    o.outlay hs (o.hi i) (o.lo i) i = start (o.hi i) (o.lo i) -
      (M.b i * log ((M.line hs).F i) - M.a i * log ((M.line hs).rev.F i))/2 := by
  cases e : o.neg i <;> simp only [outlay,Side.tildeL,Side.tildeR,side,e,hi,lo,ite_true,
    Bool.false_eq_true,ite_false,Side.log_d] <;> ring
end Sign

end OrderTriple.Edges
end

/-
SPDX-License-Identifier: Apache-2.0
Removing the artificial endpoint separation in the complete logarithmic sum.
-/
noncomputable section
namespace OrderTriple.Edges
open Pivots Finset Real Filter Topology
open scoped Classical BigOperators ComplexConjugate Matrix
variable {D : Type} {i j : D} {s ε : ℝ}
variable (M : Edges D)
variable [Fintype D]
lemma face_sum (hs : 0 < s) :
    (∑ i, (M.b i * log ((M.line hs).F i) - M.a i * log ((M.line hs).rev.F i))) =
      M.interaction s / 2 := by
  rw [paired,M.both hs,mul_div_cancel_left₀ _ (by norm_num)]
  simp only [M.width hs]
  congr 1
  refine sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_
  exact M.gain hs (mem_filter.mp hj).2

lemma interaction_limit : ContinuousAt M.interaction 0 := by
  unfold ContinuousAt interaction
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
  by_cases h : M.same i j
  · simp only [h,ite_true]
    exact M.face_limit i j
  · simp only [h,ite_false]; exact tendsto_const_nhds

end OrderTriple.Edges
end

/-
SPDX-License-Identifier: Apache-2.0
The finite limiting archimedean energy and its two independent perturbation parameters.
-/
noncomputable section
namespace OrderTriple.Edges
open Pivots Finset Real Filter Topology
open scoped Classical BigOperators ComplexConjugate Matrix
variable {D : Type} {i j : D} {s ε : ℝ}
namespace Sign
variable {M : Edges D} (o : Sign M) [Fintype D]
def cost (s : ℝ) := (∑ i, start (o.hi i) (o.lo i)) - M.interaction s / 4

def p (t : ℝ) (i : D) := exp t * o.hi i
def q (t : ℝ) (i : D) := exp (-t) * o.lo i
def paid (hs : 0 < s) (t : ℝ) := ∑ i, o.outlay hs (o.p t i) (o.q t i) i
def mass (t : ℝ) := ∑ i, (o.p t i - o.q t i)

lemma at_zero (hs : 0 < s) : o.paid hs 0 = o.cost s := by
  simp only [paid,p,q,neg_zero,exp_zero,one_mul,initial,cost]
  rw [sum_sub_distrib,← sum_div,face_sum]
  ring

lemma cost_cont : ContinuousAt o.cost 0 :=
  continuousAt_const.sub (M.interaction_limit.div_const _)

lemma paid_cont (hs : 0 < s) : ContinuousAt (o.paid hs) 0 := by
  unfold paid ContinuousAt
  apply tendsto_finsetSum
  intro i _
  change ContinuousAt (fun t => o.outlay hs (o.p t i) (o.q t i) i) 0
  have hp : o.p 0 i ≠ 0 := by simpa [p] using (o.high i).ne'
  have hq : o.q 0 i ≠ 0 := by simpa [q] using (o.low i).ne'
  have cp : ContinuousAt (fun t => o.p t i) 0 := by unfold p; fun_prop
  have cq : ContinuousAt (fun t => o.q t i) 0 := by unfold q; fun_prop
  unfold outlay start Energy.F
  exact ((((cp.mul (cp.log hp)).sub (cq.mul (cq.log hq))).add
    ((cp.sub cq).const_mul _)).div_const _).sub ((cp.mul_const _).sub (cq.mul_const _))

lemma mass_eq (t : ℝ) : o.mass t = exp t * (∑ i, o.hi i) - exp (-t) * ∑ i, o.lo i := by
  simp only [mass,p,q,sum_sub_distrib,← mul_sum]

end OrderTriple.Edges.Sign
end

/-
SPDX-License-Identifier: Apache-2.0
The physical windows and the chosen triangular metric may have different endpoints.
-/
noncomputable section
namespace OrderTriple.Edges
open Pivots Finset Real Filter Topology
open scoped Classical BigOperators ComplexConjugate Matrix
variable {D : Type} {i j : D} {s ε : ℝ}
namespace Sign
variable {M : Edges D} (o : Sign M) [Fintype D]

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith Cascade Pivots.Side Newton
variable {K X : Type} [Field K] {A : Env X} {c t Z : ℝ} (P : Mux K A Unit D 1)
    (τ : PlaceC K) (r : Factor) (hs : 0 < s)
def factors (hc : 0 < c) (hz : 0 < Z) :=
  (o.side hs).pair (fun _ => √c/Z) (fun _ => 0)
    (fun _ => div_pos (sqrt_pos.mpr hc) hz)

lemma charge_step (hc : 0 < c) (hz : 0 < Z) (i : D)
    (hw : P.weight i = c * o.p t i)
    (hr : o.q t i = r.val * o.p t i) (hd : (P.win i).d = 1) :
    (o.factors hs hc hz).stepFee P (fun _ => false) r (fun _ => 0) τ i =
    c * (o.outlay hs (o.p t i) (o.q t i) i + (o.p t i - o.q t i) * log Z) := by
  have hp : 0 < o.p t i := mul_pos (exp_pos _) (o.high i)
  rw [BasisPair.stepFee,BasisPair.firstFee,BasisPair.first,BasisPair.step,hw,outlay,hr,hd]
  simp only [factors,pair,start,Energy.F,Bool.false_eq_true,ite_false,
    show ((1 : 𝓞 K) : K) = 1 from rfl,map_one,norm_one,Real.log_one]
  convert logarithms (d:=0) hp ((o.side hs).tildeL_pos i) ((o.side hs).tildeR_pos i)
    hc hz r.property using 1 <;> ring

omit [Fintype D] in
lemma coherent (c Z : ℝ)
    (h : ∀ i j, M.same i j → ∀ x, τ ((P.win j).x x) =
      if o.neg i = o.neg j then τ ((P.win i).x x) else star (τ ((P.win i).x x))) (x : X) :
    (o.side hs).Coherent (Side.signal P τ (fun _ => √c/Z) (fun _ => 0) x) := by
  intro i j he
  simp only [Side.signal,side,sub_zero,h i j he x]
  split
  · rfl
  rw [star_mul,Complex.star_def,Complex.conj_ofReal,mul_comm]

end OrderTriple.Edges.Sign
end

/-
SPDX-License-Identifier: Apache-2.0
Exact charge of a padded coherent packet with a fixed separated comparison metric.
-/
noncomputable section
namespace OrderTriple.Edges
open Pivots Finset Real Filter Topology
open scoped Classical BigOperators ComplexConjugate Matrix
variable {D : Type} {i j : D} {s ε : ℝ}
namespace Sign
variable {M : Edges D} (o : Sign M) [Fintype D]

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith Cascade Pivots.Side Newton
variable {K X : Type} [Field K] {A : Env X} {c t Z : ℝ} (P : Mux K A Unit D 1)
    (τ : PlaceC K) (r : Factor) (hs : 0 < s)
def trace (M : Edges D) (hs : 0 < s) := ∑ i, (M.line hs).form i i
variable [Fintype X]
def power (M : Edges D) :=
  ∑ i, M.w i * (𝔼 x, ‖τ ((P.win i).x x)‖^2)

variable [Nonempty X]
lemma signal_energy (hc : 0 < c) (hz : 0 < Z)
    (hd : ∀ i, (P.win i).d = 1) (hw : ∀ i, (P.win i).cut.J = (P.win i).cut.I)
    (h : ∀ i j, M.same i j → ∀ x, τ ((P.win j).x x) =
      if o.neg i = o.neg j then τ ((P.win i).x x) else star (τ ((P.win i).x x))) :
    (o.factors hs hc hz).price P (fun _ => false) (fun _ => 0) τ =
      c * ((power P τ M + trace M hs)/(2*Z^2)) := by
  rw [factors,Side.price_eq _ _ _ _ _ _ _ _ (o.coherent P τ hs c Z h)]
  rw [power,trace,← sum_add_distrib,sum_div,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have hn : Fintype.card (P.Piece i) = 1 := by
    unfold Mux.Piece
    rw [Fintype.card_coe,Cut.parts,hw]
    simp [Cut.cell]
  rw [Side.charge,hn,M.width hs]
  simp only [rms2,sub_zero,div_pow,sq_sqrt hc.le,amplitude,size,Bool.false_eq_true,ite_false,hd,
    show ((1 : 𝓞 K) : K) = 1 from rfl,Complex.ofReal_one,map_one,one_mul,norm_one,Nat.cast_one]
  ring

lemma charge (hc : 0 < c) (hz : 0 < Z)
    (hd : ∀ i, (P.win i).d = 1) (hw : ∀ i, (P.win i).cut.J = (P.win i).cut.I)
    (h : ∀ i j, M.same i j → ∀ x, τ ((P.win j).x x) =
      if o.neg i = o.neg j then τ ((P.win i).x x) else star (τ ((P.win i).x x)))
    (hw' : ∀ i, P.weight i = c * o.p t i)
    (hr : ∀ i, o.q t i = r.val * o.p t i) :
    (o.factors hs hc hz).charge P (fun _ => false) r (fun _ => 0) τ =
      c * (o.paid hs t + o.mass t * log Z + (power P τ M + trace M hs)/(2*Z^2)) := by
  have he := fun i => o.charge_step P τ r hs hc hz i (hw' i) (hr i) (hd i)
  rw [BasisPair.charge,o.signal_energy P τ hs hc hz hd hw h]
  simp only [he,← mul_sum,sum_add_distrib,← sum_mul,paid,mass]
  ring

end OrderTriple.Edges.Sign
end

/-
SPDX-License-Identifier: Apache-2.0
At each embedding, orient the two members of each conjugate pair oppositely.
-/
noncomputable section
namespace OrderTriple.Edges
open Pivots Finset Real Filter Topology
open scoped Classical BigOperators ComplexConjugate Matrix
variable {D : Type} {i j : D} {s ε : ℝ}
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith Cascade Newton NumberField ComplexEmbedding
variable {K X : Type} [Field K] [NumberField K] {A : Env X} {c t Z : ℝ}
def mark (τ : PlaceC K) (σ : Gal(K/ℚ)) : PlaceC K := τ.comp (σ⁻¹).toRingHom

def dark (τ : PlaceC K) : Bool :=
  let e := Fintype.equivFin (PlaceC K)
  decide (e τ < e (conjugate τ))

lemma mark_inj (τ : PlaceC K) : Function.Injective (mark τ) := by
  intro σ ρ e
  apply inv_injective
  ext x
  exact τ.injective (DFunLike.congr_fun e x)

lemma dark_swap [IsTotallyComplex K] (τ : PlaceC K) : dark (conjugate τ) = !dark τ := by
  let e := Fintype.equivFin (PlaceC K)
  have hn : e (conjugate τ) ≠ e τ := fun h =>
    IsTotallyComplex.complexEmbedding_not_isReal τ (isReal_iff.mpr (e.injective h))
  unfold dark
  rw [involutive_conjugate K τ]
  change decide (e (conjugate τ) < e τ) = !decide (e τ < e (conjugate τ))
  rcases hn.lt_or_gt with h|h <;> simp [h,h.asymm]

def related (τ υ : PlaceC K) := τ = υ ∨ conjugate τ = υ

omit [NumberField K] in
lemma equivalence : Equivalence (related (K:=K)) := by
  refine ⟨fun _ => Or.inl rfl,?_,?_⟩
  · rintro x _ (rfl|rfl)
    · exact Or.inl rfl
    exact Or.inr (involutive_conjugate K x)
  · rintro x _ _ (rfl|rfl) (rfl|rfl)
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    exact Or.inl (involutive_conjugate K x).symm

end OrderTriple.Edges
end

/-
SPDX-License-Identifier: Apache-2.0
Place each reciprocal interval on its conjugation side of the signed real line.
-/
noncomputable section
namespace OrderTriple.Edges
open Pivots Finset Real Filter Topology
open scoped Classical BigOperators ComplexConjugate Matrix
variable {D : Type} {i j : D} {s ε : ℝ}
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith Cascade Newton NumberField ComplexEmbedding
variable {K X : Type} [Field K] [NumberField K] {A : Env X} {c t Z : ℝ}
structure Patch (K D : Type) [Field K] [NumberField K] where
  label : D → Gal(K/ℚ)
  p : D → ℝ
  q : D → ℝ
  pos (i : D) : 0 < q i
  lt (i : D) : q i < p i
  sep : ∀ {i j}, label i = label j → i ≠ j → p i ≤ q j ∨ p j ≤ q i

namespace Patch
variable (G : Patch K D) (τ : PlaceC K)

def atLabel (i : D) := mark τ (G.label i)
def neg (i : D) := dark (G.atLabel τ i)
def a (i : D) := if G.neg τ i then -G.p i else G.q i
def b (i : D) := if G.neg τ i then -G.q i else G.p i
def w (i : D) := G.p i - G.q i

lemma high (i : D) : 0 < G.p i := (G.pos i).trans (G.lt i)

variable [IsTotallyComplex K]
lemma same {i j : D} (h : related (G.atLabel τ i) (G.atLabel τ j))
    (e : G.neg τ i = G.neg τ j) : G.label i = G.label j := by
  rcases h with h|h
  · exact mark_inj τ h
  unfold neg at e
  rw [← h,dark_swap] at e
  simp at e

def edges : Edges D where
  a := G.a τ
  b := G.b τ
  pos i := by unfold a b; split; exact neg_lt_neg (G.lt i); exact G.lt i
  same i j := related (G.atLabel τ i) (G.atLabel τ j)
  eqv := ⟨fun _ => Or.inl rfl,fun h => equivalence.symm h,fun h k => equivalence.trans h k⟩
  sep {i j} h hn := by
    by_cases he : G.neg τ i = G.neg τ j
    · have hp := G.sep (G.same τ h he) hn
      unfold a b
      rw [he]
      split
      · exact hp.symm.imp neg_le_neg neg_le_neg
      exact hp
    cases hi : G.neg τ i <;> cases hj : G.neg τ j <;> simp [a,b,hi,hj] at he ⊢ <;>
      first | left; linarith [G.pos i,G.pos j] | right; linarith [G.pos i,G.pos j]

def sign : Sign (G.edges τ) where
  neg := G.neg τ
  left i h := by change G.b τ i < 0; simpa [b,h] using G.pos i
  right i h := by change 0 < G.a τ i; simpa [a,h] using G.pos i

@[simp] lemma hi (i : D) : (G.sign τ).hi i = G.p i := by
  cases h : G.neg τ i <;> simp [Sign.hi,sign,edges,a,b,h]
@[simp] lemma lo (i : D) : (G.sign τ).lo i = G.q i := by
  cases h : G.neg τ i <;> simp [Sign.lo,sign,edges,a,b,h]
@[simp] lemma width (i : D) : (G.edges τ).w i = G.w i := by
  rw [← (G.sign τ).span,hi,lo,w]
end Patch

end OrderTriple.Edges
end

/-
SPDX-License-Identifier: Apache-2.0
Matching a physical set of bands and signals to its oriented interval geometry.
-/
noncomputable section
namespace OrderTriple.Edges
open Pivots Finset Real Filter Topology
open scoped Classical BigOperators ComplexConjugate Matrix
variable {D : Type} {i j : D} {s ε : ℝ}
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith Cascade Newton NumberField ComplexEmbedding
variable {K X : Type} [Field K] [NumberField K] {A : Env X} {c t Z : ℝ}
namespace Patch
open Broad
variable (G : Patch K D) (τ : PlaceC K) {κ : ℝ} {hs : 0 < s} {I : Sector}
    {B : D → Band} {r : Factor} {h : ℝ} {w : D → Win K A} {x : X → 𝓞 K}
structure Fits (B : D → Band) (r : Factor) (κ t : ℝ) : Prop where
  lower : ∀ i, κ / (B i).lo = exp t * G.p i
  upper : ∀ i, κ / (B i).hi = exp (-t) * G.q i
  grid : ∀ i, ratio (B i) = r.val
  lt : r.val < 1
  pos : 0 < κ

structure Echo (I : Sector) (x : X → 𝓞 K) (w : D → Win K A) : Prop where
  field : ∀ i, (w i).cut.I = I
  full : ∀ i, (w i).cut.J = (w i).cut.I
  den : ∀ i, (w i).d = 1
  val : ∀ i a, (w i).x a = (G.label i)⁻¹ • x a

variable {G} (f : G.Fits B r κ t) (e : G.Echo I x w)
include f in
lemma Fits.order {i j : D} (h : G.p j < G.p i) : (B i).lo < (B j).lo := by
  have hh := mul_lt_mul_of_pos_left h (exp_pos t)
  rw [← f.lower,← f.lower] at hh
  by_contra! hn
  exact hh.not_ge (div_le_div_of_nonneg_left f.pos.le (B j).pos hn)

variable [IsTotallyComplex K]
include f e
lemma fits_compatible (hs : 0 < s) :
    ((G.sign τ).side hs).Compatible (Mux.solo 0 w B (fun _ => h)) (fun _ => false) := by
  refine ⟨fun i j _ => Or.inr ⟨rfl,rfl,(e.field i).trans (e.field j).symm,rfl⟩,?_,?_⟩
  · intro i j hij hi hj
    change G.neg τ i = true at hi
    change G.neg τ j = true at hj
    have hn : G.b τ i ≤ G.a τ j := (((G.edges τ).before hs).mp hij).2
    simp only [b,a,hi,hj,ite_true,neg_le_neg_iff] at hn
    exact f.order (hn.trans_lt (G.lt i))
  · intro i j hij hi hj
    change G.neg τ i = false at hi
    change G.neg τ j = false at hj
    have hn : G.b τ i ≤ G.a τ j := (((G.edges τ).before hs).mp hij).2
    simp only [b,a,hi,hj,Bool.false_eq_true,ite_false] at hn
    exact f.order (hn.trans_lt (G.lt j))

omit f in
lemma Echo.agree (i j : D) (h : (G.edges τ).same i j) (u : X) :
    τ ((w j).x u) =
      if (G.sign τ).neg i = (G.sign τ).neg j then τ ((w i).x u) else star (τ ((w i).x u)) := by
  rw [e.val,e.val]
  change G.atLabel τ j (x u) =
    if G.neg τ i = G.neg τ j then G.atLabel τ i (x u) else star (G.atLabel τ i (x u))
  split
  next a => rw [atLabel,atLabel,G.same τ h a]
  next a =>
    rcases h with h|h
    · exact (a (congrArg dark h)).elim
    rw [← h]
    rfl

end OrderTriple.Edges.Patch
end

/-
SPDX-License-Identifier: Apache-2.0
Averaged quantities in normalized units, separating diagonal noise and signal energy.
-/
noncomputable section
namespace OrderTriple.Edges
open Pivots Finset Real Filter Topology
open scoped Classical BigOperators ComplexConjugate Matrix
variable {D : Type} {i j : D} {s ε : ℝ}
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith Cascade Newton NumberField ComplexEmbedding
variable {K X : Type} [Field K] [NumberField K] {A : Env X} {c t Z : ℝ}
namespace Patch
open Broad
variable (G : Patch K D) (τ : PlaceC K) {κ : ℝ} {hs : 0 < s} {I : Sector}
    {B : D → Band} {r : Factor} {h : ℝ} {w : D → Win K A} {x : X → 𝓞 K}
variable [Fintype D] [IsTotallyComplex K]
def R := ∑ i, G.w i
def size (t : ℝ) := ∑ i, (exp t*G.p i - exp (-t)*G.q i)
def paid (hs : 0 < s) (t : ℝ) := 𝔼 τ, (G.sign τ).paid hs t
def rate (s : ℝ) := 𝔼 τ, (G.sign τ).cost s
def noise (hs : 0 < s) := 𝔼 τ, Sign.trace (G.edges τ) hs

lemma mass_eq : (G.sign τ).mass t = G.size t := by simp [Sign.mass,Sign.p,Sign.q,size]
lemma paid_eq (hs : 0 < s) : G.paid hs 0 = G.rate s := by simp [paid,Sign.at_zero,rate]

variable [Fintype X]

def amp (x : X → 𝓞 K) := 𝔼 τ : PlaceC K, 𝔼 u, ‖τ (x u)‖^2

lemma strength (e : G.Echo I x w) (h : ℝ) :
    (𝔼 τ, Sign.power (Mux.solo 0 w B (fun _ => h)) τ (G.edges τ)) = G.R * amp x := by
  simp only [Sign.power,width,expect_sum_comm,← mul_expect,R,sum_mul]
  refine sum_congr rfl fun i _ => congrArg (G.w i * ·) ?_
  simp only [Mux.solo,e.val,amp]
  exact Emb.expect_comp ((G.label i)⁻¹).toRingHom (fun τ => 𝔼 u, ‖τ (x u)‖^2)

variable {G} (f : G.Fits B r κ t) (e : G.Echo I x w)
include f
omit [Fintype X] [Fintype D] in
lemma Fits.proportional (i : D) :
    (G.sign τ).q t i = r.val * (G.sign τ).p t i := by
  rw [Sign.q,Sign.p,G.hi,G.lo,← f.lower,← f.upper,← f.grid i,ratio]
  have := (B i).pos
  have := (B i).hi_pos
  field_simp

include e in
omit [Fintype X] [Fintype D] in
lemma Fits.weight (i : D) (h : ℝ) :
    (Mux.solo 0 w B (fun _ => h)).weight i = (I.mass/κ) * (G.sign τ).p t i := by
  rw [Sign.p,G.hi,← f.lower]
  simp only [Mux.weight,Mux.solo,e.field]
  have := f.pos
  have := (B i).pos
  field_simp

end OrderTriple.Edges.Patch
end

/-
SPDX-License-Identifier: Apache-2.0
Summing over complex embeddings removes the automorphism dependence in the signal term.
-/
noncomputable section
namespace OrderTriple.Edges
open Pivots Finset Real Filter Topology
open scoped Classical BigOperators ComplexConjugate Matrix
variable {D : Type} {i j : D} {s ε : ℝ}
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith Cascade Newton NumberField ComplexEmbedding
variable {K X : Type} [Field K] [NumberField K] {A : Env X} {c t Z : ℝ}
namespace Patch
open Broad
variable (G : Patch K D) (τ : PlaceC K) {κ : ℝ} {hs : 0 < s} {I : Sector}
    {B : D → Band} {r : Factor} {h : ℝ} {w : D → Win K A} {x : X → 𝓞 K}
variable [Fintype D] [IsTotallyComplex K]
def quoteAt (hs : 0 < s) (t U a : ℝ) :=
  G.paid hs t + G.size t * U + (G.R * a + G.noise hs)/(2*exp U^2)

variable {G} (f : G.Fits B r κ t) (e : G.Echo I x w)
    (U : ℝ) (hs : 0 < s)

def basis (G : Patch K D) (τ : PlaceC K) (hc : 0 < c) :=
  (G.sign τ).factors hs hc (exp_pos U)

include f e
lemma bill [Fintype X] [Nonempty X] (h : ℝ) :
    κ * (𝔼 τ, (basis U hs G τ (div_pos I.mass_pos f.pos)).charge (Mux.solo 0 w B (fun _ => h))
      (fun _ => false) r (fun _ => 0) τ) = I.mass * G.quoteAt hs t U (amp x) := by
  let P := Mux.solo 0 w B (fun _ => h)
  have he (τ : PlaceC K) :=
    (G.sign τ).charge P τ r hs (div_pos I.mass_pos f.pos) (exp_pos U)
      e.den e.full (e.agree τ) (fun i => f.weight τ e i h) (f.proportional τ)
  simp only [basis,show Mux.solo 0 w B (fun _ => h) = P from rfl,he,G.mass_eq,← mul_expect,
    expect_add_distrib,Fintype.expect_const,← expect_div]
  have ht : (𝔼 τ, Sign.power P τ (G.edges τ)) = G.R * amp x := G.strength e h
  rw [ht,log_exp,← mul_assoc,mul_div_cancel₀ _ f.pos.ne']
  rfl

end OrderTriple.Edges.Patch
end

/-
SPDX-License-Identifier: Apache-2.0
Price bound for one coordinate of the joint marker group.
-/
noncomputable section
namespace OrderTriple.Edges
open Pivots Finset Real Filter Topology
open scoped Classical BigOperators ComplexConjugate Matrix
variable {D : Type} {i j : D} {s ε : ℝ}
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith Cascade Newton NumberField ComplexEmbedding
variable {K X : Type} [Field K] [NumberField K] {A : Env X} {c t Z : ℝ}
namespace Patch
open Broad
variable (G : Patch K D) (τ : PlaceC K) {κ : ℝ} {hs : 0 < s} {I : Sector}
    {B : D → Band} {r : Factor} {h : ℝ} {w : D → Win K A} {x : X → 𝓞 K}
variable [Fintype D] [IsTotallyComplex K]
def series (w : D → Win K A) (B : D → Band) (r : Factor) (h : ℝ) : Lot K A where
  I := D
  w := w
  B := B
  h _ := h
  d _ := 0
  m _ := false
  η _ := 0
  r := r

variable {G} (f : G.Fits B r κ t) (e : G.Echo I x w)
    (U : ℝ) (hs : 0 < s)
include f e
lemma one_price [Nonempty X] [fx : Fintype X] (h : ℝ) :
    Budget κ (lights w B (fun _ => h)) (lights w B (fun _ => h))
      (I.mass * G.quoteAt hs t U (amp x)) := by
  suffices hh : (series w B r h).Priced κ (I.mass * G.quoteAt hs t U (amp x)) by
    have hc : (series w B r h).stop = (series w B r h).start := by
      change lights w B ((fun _ : D => h) - (0 : D → ℝ)) = lights w B (fun _ : D => h)
      rw [sub_zero]
    have hd := hh.budget
    rw [hc] at hd
    exact hd
  refine ⟨fun _ => le_rfl,fun i => ?_,fun i _ => e.full i,f.grid,f.lt,?_⟩
  · change (0:ℝ) = -(B i).hi * 0
    rw [mul_zero]
  intro ft
  have he : ft = fx := Subsingleton.elim _ _
  subst ft
  refine ⟨fun τ => basis U hs G τ (div_pos I.mass_pos f.pos),fun τ => ?_,(bill f e U hs h).le⟩
  exact ((G.sign τ).side hs).aligned (Mux.solo 0 w B (fun _ => h)) (fun _ => false)
    (fun _ => √(I.mass/κ)/exp U) (fun _ => 0)
    (fun _ => div_pos (sqrt_pos.mpr (div_pos I.mass_pos f.pos)) (exp_pos U)) (fits_compatible τ f e hs)

end OrderTriple.Edges.Patch
end

/-
SPDX-License-Identifier: Apache-2.0
One price for every coordinate, with the quadratic allowance shared by the whole signal.
-/
noncomputable section
namespace OrderTriple.Edges
open Pivots Finset Real Filter Topology
open scoped Classical BigOperators ComplexConjugate Matrix
variable {D : Type} {i j : D} {s ε : ℝ}
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith Cascade Newton NumberField ComplexEmbedding
variable {K X : Type} [Field K] [NumberField K] {A : Env X} {c t Z : ℝ}
namespace Patch
open Broad
variable (G : Patch K D) (τ : PlaceC K) {κ : ℝ} {hs : 0 < s} {I : Sector}
    {B : D → Band} {r : Factor} {h : ℝ} {w : D → Win K A} {x : X → 𝓞 K}
variable [Fintype D] [IsTotallyComplex K]
variable {n : ℕ} [NeZero n] [Fintype X] [Nonempty X]

def ampVec (x : X → Fin n → 𝓞 K) := 𝔼 a, 𝔼 j, 𝔼 τ : PlaceC K, ‖τ (x a j)‖^2

omit [IsTotallyComplex K] [NeZero n] [Nonempty X] in
lemma avg_amp (x : X → Fin n → 𝓞 K) :
    (𝔼 j, amp (fun a => x a j)) = ampVec x := by
  rw [ampVec,expect_comm]
  exact expect_congr rfl fun j _ => expect_comm ..

variable {G} (f : G.Fits B r κ t) {x : X → Fin n → 𝓞 K} {W : D → Fin n → Win K A}
    (e : ∀ j, G.Echo I (fun a => x a j) (fun i => W i j)) (U : ℝ) (hs : 0 < s)
include f e
lemma vector_price (h : ℝ) :
    let a := ∑ i, ∑ j, Test.win (W i j) (B i) h
    Budget κ a a (n * I.mass * G.quoteAt hs t U (ampVec x)) := by
  dsimp only
  rw [sum_comm]
  have hl := Budget.sum _ _ _ fun j => one_price f (e j) U hs h
  rw [← Fintype.card_mul_expect,Fintype.card_fin,← mul_expect,← mul_assoc] at hl
  simp only [quoteAt,expect_add_distrib,← expect_div,← mul_expect,Fintype.expect_const,
    avg_amp] at hl
  exact hl

end OrderTriple.Edges.Patch
end

/-
SPDX-License-Identifier: Apache-2.0
A power bound on the difference between padded and nominal reciprocal masses.
-/
noncomputable section
namespace OrderTriple.Edges
open Pivots Finset Real Filter Topology
open scoped Classical BigOperators ComplexConjugate Matrix
variable {D : Type} {i j : D} {s ε : ℝ}
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith Cascade Newton NumberField ComplexEmbedding
variable {K X : Type} [Field K] [NumberField K] {A : Env X} {c t Z : ℝ}
namespace Patch
open Broad
variable (G : Patch K D) (τ : PlaceC K) {κ : ℝ} {hs : 0 < s} {I : Sector}
    {B : D → Band} {r : Factor} {h : ℝ} {w : D → Win K A} {x : X → 𝓞 K}
variable [Fintype D] [IsTotallyComplex K]
open Scale
variable {g : Rate} {U a : ℝ}
omit [IsTotallyComplex K] [Fintype D] [NumberField K] in
lemma exp_loss {k : ℤ} {u : ℝ} (hk : k ≤ 0) (h : Limit g k u) :
    Limit g (k+1) (exp u - 1) := by
  have hp : |u| ≤ 1 := h.abs.to (one_hi g) hk
  have hb : Limit g k (exp u - 1 - u) := by
    refine (abs_exp_sub_one_sub_id_le hp).trans ?_
    rw [sq]
    exact ((h.mul h).widen (j:=k) (by omega)).le
  simpa [sub_add_cancel] using hb.add h

omit [IsTotallyComplex K] in
lemma size_limit :
    ∀ᶠ g : Rate in atTop, Limit g (-4000000) (G.size (2*padding g) - G.R) := by
  filter_upwards [eventual (∑ i, G.p i),eventual (∑ i, G.q i)] with g hp hq
  have h : Limit g (-4999999) (2*padding g) := (large g).mul (power _ _)
  have he : G.size (2*padding g) - G.R = (exp (2*padding g)-1)*(∑ i, G.p i) -
      (exp (-(2*padding g))-1)*(∑ i, G.q i) := by
    simp only [size,R,w,sum_sub_distrib,← mul_sum]
    ring
  rw [he]
  exact (((exp_loss (by decide) h).mul hp).sub ((exp_loss (by decide) h.neg).mul hq)).widen

omit [IsTotallyComplex K] in
lemma R_pos : 0 ≤ G.R := sum_nonneg fun i _ => sub_nonneg.mpr (G.lt i).le

end OrderTriple.Edges.Patch
end

/-
SPDX-License-Identifier: Apache-2.0
Choosing the comparison metric before the amplification parameter.
-/
noncomputable section
namespace OrderTriple.Edges
open Pivots Finset Real Filter Topology
open scoped Classical BigOperators ComplexConjugate Matrix
variable {D : Type} {i j : D} {s ε : ℝ}
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith Cascade Newton NumberField ComplexEmbedding
variable {K X : Type} [Field K] [NumberField K] {A : Env X} {c t Z : ℝ}
namespace Patch
open Broad
variable (G : Patch K D) (τ : PlaceC K) {κ : ℝ} {hs : 0 < s} {I : Sector}
    {B : D → Band} {r : Factor} {h : ℝ} {w : D → Win K A} {x : X → 𝓞 K}
variable [Fintype D] [IsTotallyComplex K]
open Scale
variable {g : Rate} {U a : ℝ}
omit [Fintype D] [IsTotallyComplex K] in
lemma avg_close (f : ℝ → PlaceC K → ℝ) (h : ∀ τ, ContinuousAt (fun u => f u τ) 0) :
    ContinuousAt (fun u => 𝔼 τ, f u τ) 0 := by
  simp only [Fintype.expect_eq_sum_div_card]
  exact (tendsto_finsetSum _ (fun τ _ => h τ)).div_const _

lemma small_gap (hε : 0 < ε) : ∃ s : ℝ, ∃ hs : 0 < s,
    ∀ᶠ g : Rate in atTop, G.paid hs (2*padding g) ≤ G.rate 0 + ε := by
  have hr : ContinuousAt G.rate 0 := avg_close _ fun τ => (G.sign τ).cost_cont
  obtain ⟨s,hs,hu⟩ := ((eventually_mem_nhdsWithin :
    ∀ᶠ s in 𝓝[>] (0:ℝ), s ∈ Set.Ioi (0:ℝ)).and
      ((hr.tendsto.mono_left nhdsWithin_le_nhds).eventually
        (gt_mem_nhds (show G.rate 0 < G.rate 0 + ε from lt_add_of_pos_right _ hε)))).exists
  refine ⟨s,hs,?_⟩
  have ht : ContinuousAt (G.paid hs) 0 := avg_close _ fun τ => (G.sign τ).paid_cont hs
  have hn : Tendsto (fun g => 2*padding g) atTop (𝓝 (0:ℝ)) := by
    simpa [padding] using (Rate.tendsto_zero (k:=-5000000) (by decide)).const_mul (2:ℝ)
  have hg := ht.tendsto.comp hn
  rw [paid_eq] at hg
  exact hg.eventually (ge_mem_nhds hu)

end OrderTriple.Edges.Patch
end

/-
SPDX-License-Identifier: Apache-2.0
Uniform cost on the whole range of amplified square means.
-/
noncomputable section
namespace OrderTriple.Edges
open Pivots Finset Real Filter Topology
open scoped Classical BigOperators ComplexConjugate Matrix
variable {D : Type} {i j : D} {s ε : ℝ}
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith Cascade Newton NumberField ComplexEmbedding
variable {K X : Type} [Field K] [NumberField K] {A : Env X} {c t Z : ℝ}
namespace Patch
open Broad
variable (G : Patch K D) (τ : PlaceC K) {κ : ℝ} {hs : 0 < s} {I : Sector}
    {B : D → Band} {r : Factor} {h : ℝ} {w : D → Win K A} {x : X → 𝓞 K}
variable [Fintype D] [IsTotallyComplex K]
open Scale
variable {g : Rate} {U a : ℝ}
lemma estimate (hε : 0 < ε) :
    ∀ᶠ g : Rate in atTop, ∃ s : ℝ, ∃ hs : 0 < s,
      ∀ U a : ℝ, MinPow g 1 U → Limit g 2000000 U → a ≤ exp U^2 →
      G.quoteAt hs (2*padding g) U a ≤ G.rate 0 + G.R*(U+1/2) + ε := by
  have he : 0 < ε/3 := by positivity
  obtain ⟨s,hs,hp⟩ := G.small_gap he
  filter_upwards [hp,G.size_limit,eventual (G.noise hs),eventual_low he,
    exp_min 3] with g hg hm hn hl ha
  refine ⟨s,hs,?_⟩
  intro U a hU hU' hb
  have h₁ := (hm.mul hU').to hl
  have hh := ha.up (exp_le_exp.mpr hU)
  have h₂ : G.noise hs / (2*exp U^2) ≤ ε/3 := by
    have h₂ : MinPow g 0 2 := (one_hi g).up one_le_two
    rw [sq]
    exact (hn.div (h₂.mul (hh.mul hh))).to hl
  have hh' : G.R * a / (2*exp U^2) ≤ G.R/2 := by
    rw [div_le_iff₀ (by positivity : 0 < 2*exp U^2)]
    exact (mul_le_mul_of_nonneg_left hb G.R_pos).trans_eq (by ring)
  rw [quoteAt,add_div]
  linarith only [hg,h₁,h₂,hh']

lemma fixed_price (hε : 0 < ε) :
    ∀ᶠ g : Rate in atTop, ∀ {X : Type} [Fintype X] [Nonempty X] {A : Env X} {n : ℕ} [NeZero n] {B : D → Band} {I : Sector} {κ U : ℝ} {r : Factor}
      {x : X → Fin n → 𝓞 K} {W : D → Fin n → Win K A},
      G.Fits B r κ (2*padding g) → (∀ j, G.Echo I (fun a => x a j) (fun i => W i j)) →
      MinPow g 1 U → Limit g 2000000 U → ampVec x ≤ exp U^2 → ∀ h : ℝ,
      let a := ∑ i, ∑ j, Test.win (W i j) (B i) h
      Budget κ a a (n * I.mass * (G.rate 0 + G.R*(U+1/2) + ε)) := by
  filter_upwards [G.estimate hε] with g hg X _ _ A n _ B I κ U r x W f e hu hv hx h
  obtain ⟨s,hs,he⟩ := hg
  exact (vector_price f e U hs h).mono
    (mul_le_mul_of_nonneg_left (he U _ hu hv hx) (mul_nonneg (Nat.cast_nonneg _) I.mass_pos.le))

end OrderTriple.Edges.Patch
end

/-
SPDX-License-Identifier: Apache-2.0
A single continuous function of the endpoint difference or sum encodes each interaction.
-/
noncomputable section
namespace OrderTriple.Edges
open Pivots Finset Real Filter Topology
open scoped Classical BigOperators ComplexConjugate Matrix
variable {D : Type} {i j : D} {s ε : ℝ}
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith Cascade Newton NumberField ComplexEmbedding
variable {K X : Type} [Field K] [NumberField K] {A : Env X} {c t Z : ℝ}
namespace Patch
open Broad
variable (G : Patch K D) (τ : PlaceC K) {κ : ℝ} {I : Sector}
    {B : D → Band} {h : ℝ} {w : D → Win K A} {x : X → 𝓞 K}
def hook (x : ℝ) := |x| * log x

lemma hook_neg (x : ℝ) : hook (-x) = hook x := by simp [hook]

lemma hook_cont : Continuous hook := by
  convert continuous_mul_log.comp continuous_abs using 1
  ext x
  simp [hook]

def kernel (τ : PlaceC K) (σ ρ : Gal(K/ℚ)) (x y : ℝ) :=
  if related (mark τ σ) (mark τ ρ) then
    if σ = ρ then hook (y-x) else -hook (y+x)
  else 0

lemma kernel_cont (σ ρ : Gal(K/ℚ)) :
    Continuous (fun p : ℝ × ℝ => kernel τ σ ρ p.1 p.2) := by
  unfold kernel
  split
  · split
    · exact hook_cont.comp (by fun_prop : Continuous (fun p : ℝ × ℝ => p.2-p.1))
    exact (hook_cont.comp (by fun_prop : Continuous (fun p : ℝ × ℝ => p.2+p.1))).neg
  exact continuous_const

def curl (f : ℝ → ℝ → ℝ) (p q r s : ℝ) := f q r - f p r - f q s + f p s

def hook2 (x y : ℝ) := hook (y-x)

variable [IsTotallyComplex K]

lemma face_kernel (i j : D) :
    (if (G.edges τ).same i j then (G.edges τ).face 0 i j else 0) =
      curl (kernel τ (G.label i) (G.label j)) (G.p i) (G.q i) (G.p j) (G.q j) := by
  change (if related (G.atLabel τ i) (G.atLabel τ j) then _ else _) = _
  by_cases h : related (G.atLabel τ i) (G.atLabel τ j)
  · have he : G.label i = G.label j ↔ G.neg τ i = G.neg τ j :=
      ⟨fun e => by simp only [neg,atLabel,e],G.same τ h⟩
    rw [ite_eq_left h]
    unfold atLabel at h
    simp only [face,hinge,slide,zero_mul,add_zero,curl,kernel,h,ite_true,he]
    change curl hook2 (G.b τ i) (G.a τ i) (G.b τ j) (G.a τ j) = _
    cases hi : G.neg τ i <;> cases hj : G.neg τ j <;>
      simp only [hook2,curl,a,b,hi,hj,Bool.false_eq_true,Bool.true_eq_false,ite_true,ite_false,
        neg_sub_neg] <;>
      simp only [sub_neg_eq_add,neg_sub_left,hook_neg,show ∀ x y, hook (x-y) = hook (y-x) from fun x y => by rw [← neg_sub,hook_neg]] <;> ring
  · rw [ite_eq_right h]
    unfold atLabel at h
    simp [curl,kernel,h]

end OrderTriple.Edges.Patch
end

/-
SPDX-License-Identifier: Apache-2.0
The zero padding rate is a linear and a quadratic evaluation on signed endpoints.
-/
noncomputable section
namespace OrderTriple.Edges
open Pivots Finset Real Filter Topology
open scoped Classical BigOperators ComplexConjugate Matrix
variable {D : Type} {i j : D} {s ε : ℝ}
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith Cascade Newton NumberField ComplexEmbedding
variable {K X : Type} [Field K] [NumberField K] {A : Env X} {c t Z : ℝ}
namespace Patch
open Broad
variable (G : Patch K D) (τ : PlaceC K) {κ : ℝ} {I : Sector}
    {B : D → Band} {h : ℝ} {w : D → Win K A} {x : X → 𝓞 K}
abbrev Ledger (K : Type) [Field K] [NumberField K] :=
  (Gal(K/ℚ) → ℝ → ℝ) → ℝ

def opening (x : ℝ) := (x*log x+(-eulerMascheroniConstant)*x)/2

def value (L : Ledger K) := 𝔼 τ : PlaceC K,
  (L (fun _ => opening) + L (fun σ x => L (fun ρ y => kernel τ σ ρ x y))/4)

variable [Fintype D]

def endings (r : D → Gal(K/ℚ)) (p q : D → ℝ) : Ledger K :=
  fun f => ∑ i, (f (r i) (p i)-f (r i) (q i))

lemma spread (r : D → Gal(K/ℚ)) (p q : D → ℝ) :
    value (endings r p q) = 𝔼 τ : PlaceC K, ((∑ i, Sign.start (p i) (q i)) -
      (∑ i, ∑ j, curl (kernel τ (r i) (r j)) (p i) (q i) (p j) (q j))/4) := by
  have ha : (endings r p q) (fun _ => opening) = ∑ i, Sign.start (p i) (q i) := by
    exact sum_congr rfl fun i _ => by unfold opening Sign.start Energy.F; ring
  unfold value
  rw [ha]
  congr 1
  funext τ
  rw [sub_eq_add_neg,← neg_div,← sum_neg_distrib]
  simp only [endings,← sum_sub_distrib,← sum_neg_distrib]
  congr 2
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [curl]; ring

lemma rate_eq [IsTotallyComplex K] : G.rate 0 = value (endings G.label G.p G.q) := by
  rw [spread]
  simp only [rate,Sign.cost,hi,lo,interaction,face_kernel]

end OrderTriple.Edges.Patch
end

/-
SPDX-License-Identifier: Apache-2.0
Continuity of the total rate when the bins short of a grid point are priced separately.
-/
noncomputable section
namespace OrderTriple.Edges
open Pivots Finset Real Filter Topology
open scoped Classical BigOperators ComplexConjugate Matrix
variable {D : Type} {i j : D} {s ε : ℝ}
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith Cascade Newton NumberField ComplexEmbedding
variable {K X : Type} [Field K] [NumberField K] {A : Env X} {c t Z : ℝ}
namespace Patch
open Broad
variable (G : Patch K D) (τ : PlaceC K) {κ : ℝ} {I : Sector}
    {B : D → Band} {h : ℝ} {w : D → Win K A} {x : X → 𝓞 K}
lemma value_cont [Fintype D] {ι : Type} [TopologicalSpace ι] (r : D → Gal(K/ℚ))
    {p q : ι → D → ℝ} (hp : ∀ i, Continuous (fun x => p x i))
    (hq : ∀ i, Continuous (fun x => q x i)) :
    Continuous (fun x => value (endings r (p x) (q x))) := by
  simp only [value,endings,Fintype.expect_eq_sum_div_card]
  have ho : Continuous opening :=
    (continuous_mul_log.add (continuous_const.mul continuous_id)).div_const _
  have hk (τ : PlaceC K) (i j : D) {f g : ι → ℝ} (hf : Continuous f) (hg : Continuous g) :
      Continuous (fun x => kernel τ (r i) (r j) (f x) (g x)) :=
    (kernel_cont τ _ _).comp (hf.prodMk hg)
  apply Continuous.div_const
  refine continuous_finsetSum _ fun τ _ => Continuous.add
    (continuous_finsetSum _ fun i _ => (ho.comp (hp i)).sub (ho.comp (hq i))) ?_
  refine Continuous.div_const (continuous_finsetSum _ fun i _ => Continuous.sub
    (continuous_finsetSum _ fun j _ => ?_) (continuous_finsetSum _ fun j _ => ?_)) _
  · exact (hk τ i j (hp i) (hp j)).sub (hk τ i j (hp i) (hq j))
  · exact (hk τ i j (hq i) (hp j)).sub (hk τ i j (hq i) (hq j))

variable [Fintype D]
def partialRate (b : D → ℝ) :=
  value (endings G.label G.p b) + ∑ i, value (endings
    (fun _ : Unit => G.label i) (fun _ => b i) (fun _ => G.q i))

lemma partial_cont : Continuous G.partialRate := by
  unfold partialRate
  refine Continuous.add ?_ (continuous_finsetSum _ fun i _ => ?_)
  · exact value_cont (ι:=D → ℝ) (p:=fun _ => G.p) (q:=id) G.label
      (fun _ => continuous_const) (fun i => continuous_apply i)
  · exact value_cont (ι:=D → ℝ) (p:=fun b _ => b i) (q:=fun _ _ => G.q i)
      (fun _ : Unit => G.label i) (fun _ => continuous_apply i) (fun _ => continuous_const)

lemma partial_eq [IsTotallyComplex K] : G.partialRate G.q = G.rate 0 := by
  rw [rate_eq]
  simp [partialRate,value,endings]

end OrderTriple.Edges.Patch
end

/-
SPDX-License-Identifier: Apache-2.0
Exponential grid points run downwards, stopping strictly before the last endpoint.
-/
noncomputable section
namespace OrderTriple.Edges
open Pivots Finset Real Filter Topology
open scoped Classical BigOperators ComplexConjugate Matrix
variable {D : Type} {i j : D} {s ε : ℝ}
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith Cascade Newton NumberField ComplexEmbedding
variable {K X : Type} [Field K] [NumberField K] {A : Env X} {c t Z : ℝ}
namespace Patch
open Broad
variable (G : Patch K D) (τ : PlaceC K) {κ : ℝ} {I : Sector}
    {B : D → Band} {h : ℝ} {w : D → Win K A} {x : X → 𝓞 K}
variable {d : ℝ} {n m : ℕ}
def tick (d : ℝ) (i : D) (n : ℕ) := G.p i * exp (-(n:ℝ)*d)
def runs (d : ℝ) (i : D) := ⌈(log (G.p i)-log (G.q i))/d⌉₊ - 1
def stop (d : ℝ) (i : D) := G.tick d i (G.runs d i)

@[simp] lemma tick_zero (d : ℝ) (i : D) : G.tick d i 0 = G.p i := by simp [tick]
lemma tick_pos (d : ℝ) (i : D) (n) : 0 < G.tick d i n := mul_pos (G.high i) (exp_pos _)
lemma tick_down (hd : 0 < d) (i : D) : StrictAnti (G.tick d i) := by
  intro n m h
  exact mul_lt_mul_of_pos_left
    (exp_lt_exp.mpr (mul_lt_mul_of_pos_right (neg_lt_neg (by exact_mod_cast h)) hd)) (G.high i)

lemma ends (hd : 0 < d) (i : D) :
    G.q i < G.stop d i ∧ G.stop d i ≤ G.q i * exp d := by
  let r := (log (G.p i)-log (G.q i))/d
  have hr : 0 < r := div_pos (sub_pos.mpr (log_lt_log (G.pos i) (G.lt i))) hd
  have he : ((G.runs d i : ℕ) : ℝ) = (⌈r⌉₊:ℝ)-1 := by
    rw [runs,Nat.cast_sub (Nat.ceil_pos.mpr hr),Nat.cast_one]
  have ha : (G.runs d i : ℝ) < r := by rw [he]; linarith [Nat.ceil_lt_add_one hr.le]
  have hb : r ≤ (G.runs d i : ℝ)+1 := by rw [he,sub_add_cancel]; exact Nat.le_ceil _
  have h₁ := (lt_div_iff₀ hd).mp ha
  have h₂ := (div_le_iff₀ hd).mp hb
  rw [stop,← log_lt_log_iff (G.pos i) (G.tick_pos d i _),
    ← log_le_log_iff (G.tick_pos d i _) (mul_pos (G.pos i) (exp_pos _)),tick,
    log_mul (G.high i).ne' (exp_pos _).ne',log_mul (G.pos i).ne' (exp_pos _).ne',
    log_exp,log_exp]
  constructor <;> linarith

lemma stop_limit : Tendsto G.stop (𝓝[>] 0) (𝓝 G.q) := by
  refine tendsto_pi_nhds.mpr fun i => tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds ?_ (eventually_mem_nhdsWithin.mono fun _ hd => (G.ends hd i).1.le)
      (eventually_mem_nhdsWithin.mono fun _ hd => (G.ends hd i).2)
  simpa [ContinuousWithinAt] using (continuous_exp.continuousWithinAt (x:=0) (s:=Set.Ioi 0)).const_mul (G.q i)

end OrderTriple.Edges.Patch
end

/-
SPDX-License-Identifier: Apache-2.0
The main grid and one last short window per original interval.
-/
noncomputable section
namespace OrderTriple.Edges
open Pivots Finset Real Filter Topology
open scoped Classical BigOperators ComplexConjugate Matrix
variable {D : Type} {i j : D} {s ε : ℝ}
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith Cascade Newton NumberField ComplexEmbedding
variable {K X : Type} [Field K] [NumberField K] {A : Env X} {c t Z : ℝ}
namespace Patch
open Broad
variable (G : Patch K D) (τ : PlaceC K) {κ : ℝ} {I : Sector}
    {B : D → Band} {h : ℝ} {w : D → Win K A} {x : X → 𝓞 K}
variable {d : ℝ} (hd : 0 < d)
abbrev Nodes (d : ℝ) := Σ i, Fin (G.runs d i)

include hd
lemma grid_deep (i : D) {n : ℕ} (h : n ≤ G.runs d i) :
    G.q i < G.tick d i n :=
  (G.ends hd i).1.trans_le ((G.tick_down hd i).antitone h)

lemma grid_top (i : D) (n : ℕ) : G.tick d i n ≤ G.p i :=
  ((G.tick_down hd i).antitone (Nat.zero_le n)).trans_eq (G.tick_zero d i)

def grid (hd : 0 < d) : Patch K (G.Nodes d) where
  label x := G.label x.1
  p x := G.tick d x.1 x.2
  q x := G.tick d x.1 (x.2.val+1)
  pos _ := G.tick_pos .. 
  lt x := G.tick_down hd x.1 (Nat.lt_succ_self _)
  sep := by
    rintro ⟨i,a⟩ ⟨j,b⟩ (e : G.label i = G.label j) hn
    by_cases h : i = j
    · subst j
      have he : a.val ≠ b.val := fun h => hn (congrArg (Sigma.mk i) (Fin.ext h))
      rcases he.lt_or_gt with h|h
      · exact Or.inr ((G.tick_down hd i).antitone h)
      exact Or.inl ((G.tick_down hd i).antitone h)
    exact (G.sep e h).imp
      (fun h => (G.grid_top hd i a).trans (h.trans (G.grid_deep hd j b.isLt).le))
      (fun h => (G.grid_top hd j b).trans (h.trans (G.grid_deep hd i a.isLt).le))

def foot (hd : 0 < d) (i : D) : Patch K Unit where
  label _ := G.label i
  p _ := G.stop d i
  q _ := G.q i
  pos _ := G.pos i
  lt _ := (G.ends hd i).1
  sep := fun _ hn => False.elim (hn (Subsingleton.elim ..))

variable [Fintype D]

lemma grid_sum (f : Gal(K/ℚ) → ℝ → ℝ) :
    endings (G.grid hd).label (G.grid hd).p (G.grid hd).q f =
      endings G.label G.p (G.stop d) f := by
  simp only [endings,grid,Fintype.sum_sigma]
  refine sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_range (fun n => f (G.label i) (G.tick d i n) - f (G.label i) (G.tick d i (n+1)))]
  rw [sum_range_sub' (fun n => f (G.label i) (G.tick d i n)),tick_zero]
  rfl

end OrderTriple.Edges.Patch
end

/-
SPDX-License-Identifier: Apache-2.0
The exact full mass and the limiting rate of the charges on the refined grid.
-/
noncomputable section
namespace OrderTriple.Edges
open Pivots Finset Real Filter Topology
open scoped Classical BigOperators ComplexConjugate Matrix
variable {D : Type} {i j : D} {s ε : ℝ}
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith Cascade Newton NumberField ComplexEmbedding
variable {K X : Type} [Field K] [NumberField K] {A : Env X} {c t Z : ℝ}
namespace Patch
open Broad
variable (G : Patch K D) (τ : PlaceC K) {κ : ℝ} {I : Sector}
    {B : D → Band} {h : ℝ} {w : D → Win K A} {x : X → 𝓞 K}
variable {d : ℝ} (hd : 0 < d) (hk : 0 < κ) (ht : 0 ≤ t)
variable [Fintype D] [IsTotallyComplex K]
include hd in
omit [IsTotallyComplex K] in
lemma total_grid :
    (G.grid hd).R + ∑ i, (G.foot hd i).R = G.R := by
  have he := G.grid_sum hd (fun _ x => x)
  change (G.grid hd).R = ∑ i, (G.p i - G.stop d i) at he
  rw [he]
  simp only [R,w,foot,Fintype.sum_unique,← sum_add_distrib,sub_add_sub_cancel]

include hd in
lemma partial_rate :
    (G.grid hd).rate 0 + ∑ i, (G.foot hd i).rate 0 = G.partialRate (G.stop d) := by
  simp only [rate_eq,funext (G.grid_sum hd)]
  rfl

lemma choose_grid (he : 0 < ε) :
    ∃ d : ℝ, ∃ hd : 0 < d,
      (G.grid hd).rate 0 + ∑ i, (G.foot hd i).rate 0 < G.rate 0 + ε := by
  have h := (G.partial_cont.tendsto _).comp G.stop_limit
  rw [G.partial_eq] at h
  obtain ⟨d,hd,hp⟩ := (eventually_mem_nhdsWithin.and
    (h.eventually (gt_mem_nhds (lt_add_of_pos_right _ he)))).exists
  exact ⟨d,hd,(G.partial_rate hd).trans_lt hp⟩

end OrderTriple.Edges.Patch
end

/-
SPDX-License-Identifier: Apache-2.0
Padded subdivisions may overlap at their boundaries. The joined observation is exact.
-/
noncomputable section
namespace OrderTriple.Edges
open Pivots Finset Real Filter Topology
open scoped Classical BigOperators ComplexConjugate Matrix
variable {D : Type} {i j : D} {s ε : ℝ}
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith Cascade Newton NumberField ComplexEmbedding
variable {K X : Type} [Field K] [NumberField K] {A : Env X} {c t Z : ℝ}
namespace Patch
open Broad
variable (G : Patch K D) (τ : PlaceC K) {κ : ℝ} {I : Sector}
    {B : D → Band} {h : ℝ} {w : D → Win K A} {x : X → 𝓞 K}
variable {d : ℝ}
variable {p q r : ℝ}
def padBand (hk : 0 < κ) (ht : 0 ≤ t) (hq : 0 < q) (h : q < p) : Band where
  lo := κ/(exp t*p)
  hi := κ/(exp (-t)*q)
  pos := div_pos hk (mul_pos (exp_pos _) (hq.trans h))
  lt := div_lt_div_of_pos_left hk (mul_pos (exp_pos _) hq)
    ((mul_lt_mul_of_pos_left h (exp_pos _)).trans_le (mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (by linarith only [ht])) (hq.trans h).le))

variable (hk : 0 < κ) (ht : 0 ≤ t)
include hk ht in
omit [NumberField K] in
lemma pad_split (w : Win K A) (h : ℝ) (hq : 0 < q) (h₁ : q < r) (h₂ : r < p) :
    Refines (Test.win w (padBand hk ht hq (h₁.trans h₂)) h)
      (Test.win w (padBand hk ht (hq.trans h₁) h₂) h +
        Test.win w (padBand hk ht hq h₁) h) := by
  refine .cut w h rfl ?_ ?_ ?_ rfl
  · exact div_le_div_of_nonneg_left hk.le (mul_pos (exp_pos _) (hq.trans h₁))
      (mul_le_mul_of_nonneg_left h₂.le (exp_pos _).le)
  · exact div_le_div_of_nonneg_left hk.le (mul_pos (exp_pos _) (hq.trans h₁))
      (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith only [ht])) (hq.trans h₁).le)
  · exact div_le_div_of_nonneg_left hk.le (mul_pos (exp_pos _) hq)
      (mul_le_mul_of_nonneg_left h₁.le (exp_pos _).le)

def padded (hk : 0 < κ) (ht : 0 ≤ t) (i : D) := padBand hk ht (G.pos i) (G.lt i)

include hk ht in
lemma padded_fit {f : Factor} (he : ∀ i, exp (-t)*G.q i = f.val*(exp t*G.p i))
    (hf : f.val < 1) : G.Fits (G.padded hk ht) f κ t := by
  refine ⟨fun i => ?_,fun i => ?_,fun i => ?_,hf,hk⟩
  · exact div_div_cancel₀ hk.ne'
  · exact div_div_cancel₀ hk.ne'
  · simp only [ratio,padded,padBand,he]
    have := G.high i
    have := f.property
    field_simp

end OrderTriple.Edges.Patch
end

/-
SPDX-License-Identifier: Apache-2.0
Successive overlapping slices give the very same window throughout the grid.
-/
noncomputable section
namespace OrderTriple.Edges
open Pivots Finset Real Filter Topology
open scoped Classical BigOperators ComplexConjugate Matrix
variable {D : Type} {i j : D} {s ε : ℝ}
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith Cascade Newton NumberField ComplexEmbedding
variable {K X : Type} [Field K] [NumberField K] {A : Env X} {c t Z : ℝ}
namespace Patch
open Broad
variable (G : Patch K D) (τ : PlaceC K) {κ : ℝ} {I : Sector}
    {B : D → Band} {h : ℝ} {w : D → Win K A} {x : X → 𝓞 K}
variable {d : ℝ} (hd : 0 < d) (hk : 0 < κ) (ht : 0 ≤ t)
include hd hk ht
lemma pieces (i : D) (w : Win K A) (h : ℝ) (n : ℕ) (hn : n ≤ G.runs d i) :
    Refines (Test.win w (G.padded hk ht i) h)
      ((∑ j ∈ range n, Test.win w (padBand hk ht (G.tick_pos d i (j+1))
        (G.tick_down hd i (Nat.lt_succ_self j))) h) +
        Test.win w (padBand hk ht (G.pos i) (G.grid_deep hd i hn)) h) := by
  induction n with
  | zero =>
    simp only [sum_range_zero,zero_add,padded,padBand,tick_zero]
    exact .idem _
  | succ n ih =>
    rw [sum_range_succ,add_assoc]
    exact (ih (Nat.le_of_succ_le hn)).seq ((Refines.idem _).plus
      (pad_split hk ht w h (G.pos i) (G.grid_deep hd i hn) (G.tick_down hd i (Nat.lt_succ_self _))))

lemma split_grid [Fintype D] {n : ℕ} (W : D → Fin n → Win K A) (h : ℝ) :
    Refines (∑ i, ∑ j, Test.win (W i j) (G.padded hk ht i) h)
      ((∑ i : G.Nodes d, ∑ j, Test.win (W i.1 j) ((G.grid hd).padded hk ht i) h) +
        ∑ i, ∑ _ : Unit, ∑ j, Test.win (W i j) ((G.foot hd i).padded hk ht ()) h) := by
  rw [Fintype.sum_sigma,← sum_add_distrib]
  refine Refines.total _ fun i _ => ?_
  rw [Fintype.sum_unique (ι:=Unit),sum_comm,← sum_add_distrib]
  refine Refines.total _ fun j _ => ?_
  have hp := G.pieces hd hk ht i (W i j) h (G.runs d i) le_rfl
  rw [sum_range] at hp
  exact hp

end OrderTriple.Edges.Patch
end

/-
SPDX-License-Identifier: Apache-2.0
Common ratio for the interior and independent ratios for the last pieces.
-/
noncomputable section
namespace OrderTriple.Edges
open Pivots Finset Real Filter Topology
open scoped Classical BigOperators ComplexConjugate Matrix
variable {D : Type} {i j : D} {s ε : ℝ}
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith Cascade Newton NumberField ComplexEmbedding
variable {K X : Type} [Field K] [NumberField K] {A : Env X} {c t Z : ℝ}
namespace Patch
open Broad
variable (G : Patch K D) (τ : PlaceC K) {κ : ℝ} {I : Sector}
    {B : D → Band} {h : ℝ} {w : D → Win K A} {x : X → 𝓞 K}
variable {d : ℝ} (hd : 0 < d) (hk : 0 < κ) (ht : 0 ≤ t)
include hd hk ht
lemma grid_fits :
    ∃ f, (G.grid hd).Fits ((G.grid hd).padded hk ht) f κ t := by
  refine ⟨⟨exp (-d-2*t),exp_pos _⟩,(G.grid hd).padded_fit hk ht ?_
    (exp_lt_one_iff.mpr (by linarith))⟩
  intro i
  simp only [grid,tick,Nat.cast_add,Nat.cast_one]
  rw [mul_left_comm (exp (-t)),mul_left_comm (exp t),mul_left_comm (exp (-d-2*t)),
    ← exp_add,← exp_add,← exp_add]
  congr 2
  ring

lemma foot_fits (i : D) :
    ∃ f, (G.foot hd i).Fits ((G.foot hd i).padded hk ht) f κ t := by
  let A := G.foot hd i
  let r := exp (-t)*A.q () / (exp t * A.p ())
  have he := mul_pos (exp_pos t) (A.high ())
  refine ⟨⟨r,div_pos (mul_pos (exp_pos _) (A.pos ())) he⟩,
    A.padded_fit hk ht (fun _ => (div_mul_cancel₀ _ he.ne').symm) ?_⟩
  apply (div_lt_one he).mpr
  exact (mul_lt_mul_of_pos_left (A.lt ()) (exp_pos _)).trans_le
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith)) (A.high ()).le)

end OrderTriple.Edges.Patch
end

/-
SPDX-License-Identifier: Apache-2.0
Assembling the exact volumes and allocating a common tolerance to the residual lots.
-/
noncomputable section
namespace OrderTriple.Edges
open Pivots Finset Real Filter Topology
open scoped Classical BigOperators ComplexConjugate Matrix
variable {D : Type} {i j : D} {s ε : ℝ}
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith Cascade Newton NumberField ComplexEmbedding
variable {K X : Type} [Field K] [NumberField K] {A : Env X} {c t Z : ℝ}
namespace Patch
open Broad
variable (G : Patch K D) (τ : PlaceC K) {κ : ℝ} {I : Sector}
    {B : D → Band} {h : ℝ} {w : D → Win K A} {x : X → 𝓞 K}
variable {d : ℝ} (hd : 0 < d) (hk : 0 < κ) (ht : 0 ≤ t)
variable [IsTotallyComplex K] [Fintype D] {n : ℕ} {U η : ℝ}
include hd in
lemma assembled (I : Sector)
    (hη : η = ε / (Fintype.card D + 1) / 2)
    (h : (G.grid hd).rate 0 + ∑ i, (G.foot hd i).rate 0 < G.rate 0 + ε/2) :
    n * I.mass * ((G.grid hd).rate 0 + (G.grid hd).R * (U+1/2) + η) +
    ∑ i, n * I.mass * ((G.foot hd i).rate 0 + (G.foot hd i).R * (U+1/2) + η) ≤
    n * I.mass * (G.rate 0 + G.R * (U+1/2) + ε) := by
  rw [← mul_sum,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Nat.cast_nonneg _) I.mass_pos.le)
  have he : (Fintype.card D:ℝ)*η + η = ε/2 := by rw [hη]; field_simp
  rw [sum_add_distrib,sum_add_distrib,← sum_mul,sum_const,card_univ,nsmul_eq_mul,← G.total_grid hd, add_mul]
  linarith only [h,he]

end OrderTriple.Edges.Patch
end

/-
SPDX-License-Identifier: Apache-2.0
Arbitrary finite positive widths use the same signed rate as synchronized windows.
-/
noncomputable section
namespace OrderTriple.Edges
open Pivots Finset Real Filter Topology
open scoped Classical BigOperators ComplexConjugate Matrix
variable {D : Type} {i j : D} {s ε : ℝ}
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith Cascade Newton NumberField ComplexEmbedding
variable {K X : Type} [Field K] [NumberField K] {A : Env X} {c t Z : ℝ}
namespace Patch
open Broad
variable (G : Patch K D) (τ : PlaceC K) {κ : ℝ} {I : Sector}
    {B : D → Band} {h : ℝ} {w : D → Win K A} {x : X → 𝓞 K}
open Scale
variable [Fintype D] [IsTotallyComplex K]

omit [IsTotallyComplex K] [Fintype D] in
lemma echo_map {D' : Type} {F : Patch K D'} (p : D' → D) (hp : ∀ i, F.label i = G.label (p i))
    (e : G.Echo I x w) : F.Echo I x (fun i => w (p i)) :=
  ⟨fun _ => e.field _,fun _ => e.full _,fun _ => e.den _,fun i j => by rw [e.val,hp]⟩

lemma general_price (hε : 0 < ε) :
    ∀ᶠ g : Rate in atTop, ∀ {X : Type} [Fintype X] [Nonempty X] {A : Env X}
      {n : ℕ} [NeZero n] {I : Sector} {κ U : ℝ}
      {x : X → Fin n → 𝓞 K} {W : D → Fin n → Win K A} (hk : 0 < κ) (ht : 0 ≤ 2*padding g),
      (∀ j, G.Echo I (fun a => x a j) (fun i => W i j)) →
      MinPow g 1 U → Limit g 2000000 U → ampVec x ≤ exp U^2 → ∀ h : ℝ,
      Parcel κ (∑ i, ∑ j, Test.win (W i j) (G.padded hk ht i) h)
        (n * I.mass * (G.rate 0 + G.R*(U+1/2) + ε)) := by
  obtain ⟨d,hd,hr⟩ := G.choose_grid (half_pos hε)
  let η := ε / (Fintype.card D + 1) / 2
  have hη : 0 < η := by unfold η; positivity
  filter_upwards [(G.grid hd).fixed_price hη,
    eventually_all.mpr (fun i => (G.foot hd i).fixed_price hη)] with g h₁ h₂ X _ _ A n _ I κ U x W hk ht e hu hv hx h
  obtain ⟨f,hf⟩ := G.grid_fits hd hk ht
  have ha := h₁ (x:=x) (W:=fun i => W i.1) hf
    (fun j => G.echo_map Sigma.fst (fun _ => rfl) (e j)) hu hv hx h
  let b (i : D) := ∑ j : Unit, ∑ l, Test.win (W i l) ((G.foot hd i).padded hk ht j) h
  let c (i : D) := n * I.mass * ((G.foot hd i).rate 0 + (G.foot hd i).R*(U+1/2) + η)
  have hb (i : D) : Budget κ (b i) (b i) (c i) := by
    obtain ⟨f',hf'⟩ := G.foot_fits hd hk ht i
    exact h₂ i (x:=x) (W:=fun _ => W i) hf'
      (fun j => G.echo_map (fun _ => i) (fun _ => rfl) (e j)) hu hv hx h
  exact ⟨_,G.split_grid hd hk ht W h,(ha.add (Budget.sum b b c hb)).mono
    (G.assembled hd I rfl hr)⟩

end OrderTriple.Edges.Patch
end
