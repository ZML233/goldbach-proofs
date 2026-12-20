import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleGysinTameDefs
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleGrDDefs
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleGysinExp
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleGysinDiv
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleGrDExact
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleGrDBridgeDefs
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundlePoleIntegral
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleTopDDaggerOps
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleUnitDDefs

/- GysinOrderDefs -/
section
namespace ChowlaAndTwinPrimeOverFqT.Pole.Gysin

noncomputable section
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine TgfqtLongProof.Polar.Forms
open Dwork Finset MvPolynomial Filter
open scoped Classical Topology

variable {A B C I J K : Type}

/-! The two estimates on low-degree cohomology used in the slicing argument. -/
variable {M : Type} [AddCommGroup M] [Module ℂ_[2] M] [Fintype I] [LinearOrder I]

def Bound (D : I → Module.End ℂ_[2] M) (B : ℕ) : Prop :=
  ∃ a : Fin B → Form I M, ∀ x, x univ = 0 → exterior D x = 0 →
    ∃ y, x - exterior D y ∈ Submodule.span ℂ_[2] (Set.range a)

def Lower (D : I → Module.End ℂ_[2] M) : Prop :=
  ∀ x : Form I M, (∀ S, Fintype.card I ≤ S.card+1 → x S = 0) →
    exterior D x = 0 → ∃ y, exterior D y = x


end
end ChowlaAndTwinPrimeOverFqT.Pole.Gysin
end

/- GysinReindex -/
section
/-! Reindexing exterior forms with the orientation signs on all subsets. -/
noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.Gysin
open TgfqtLongProof.Polar TgfqtLongProof.Polar.Forms
open Finset
open scoped Classical

variable {I J : Type} [LinearOrder I] [LinearOrder J]
variable (e : I ≃ J)

private def edgeSign (S : Finset I) (i : I) : ℂ_[2] :=
  sgn 2 S i * sgn 2 (S.map e.toEmbedding) (e i)

private theorem edgeSign_sq (S : Finset I) (i : I) :
    edgeSign e S i * edgeSign e S i = 1 := by
  rw [edgeSign,mul_mul_mul_comm,sgn_self,sgn_self,one_mul]

private theorem edgeSign_comm {S : Finset I} {i j : I}
    (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j) :
    edgeSign e S i * edgeSign e (S.erase i) j =
      edgeSign e S j * edgeSign e (S.erase j) i := by
  have hi' : e i ∈ S.map e.toEmbedding := (mem_map' e.toEmbedding).mpr hi
  have hj' : e j ∈ S.map e.toEmbedding := (mem_map' e.toEmbedding).mpr hj
  simp only [edgeSign,map_erase,Equiv.toEmbedding_apply]
  rw [mul_mul_mul_comm,exchange 2 hi hj hne,exchange 2 hi' hj' (e.injective.ne hne),
    neg_mul_neg,mul_mul_mul_comm]

/-- The two exterior signs change together under any interchange. This gives
a consistent orientation on all faces of a finite set. -/
private theorem orientations (U : Finset I) :
    ∃ z : Finset I → ℂ_[2], (∀ S, z S * z S = 1) ∧
      ∀ S ⊆ U, ∀ i ∈ S, z S = edgeSign e S i * z (S.erase i) := by
  induction U using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => 1,fun _ => one_mul _,fun _ hS i hi => False.elim (notMem_empty i (hS hi))⟩
  | @insert j U _ ih =>
    obtain ⟨z,hz,h⟩ := ih
    refine ⟨fun S => if j ∈ S then edgeSign e S j * z (S.erase j) else z S,?_,?_⟩
    · intro S
      dsimp only
      split
      · rw [mul_mul_mul_comm,edgeSign_sq,hz,one_mul]
      exact hz _
    intro S hS i hi
    dsimp only
    by_cases hj : j ∈ S
    · by_cases he : j = i
      · subst i
        simp [hj]
      have hji := mem_erase.mpr ⟨he,hj⟩
      rw [ite_eq_left hj,ite_eq_left hji,h _ (subset_insert_iff.mp hS) i
        (mem_erase.mpr ⟨Ne.symm he,hi⟩),← mul_assoc,edgeSign_comm e hj hi he,
        mul_assoc,erase_right_comm]
    have hn : j ∉ S.erase i := fun h => hj (mem_erase.mp h).2
    rw [ite_eq_right hj,ite_eq_right hn]
    exact h _ ((subset_insert_iff_of_notMem hj).mp hS) i hi

variable {M N : Type} [AddCommGroup M] [Module ℂ_[2] M] [AddCommGroup N] [Module ℂ_[2] N]
variable [Fintype I] [Fintype J] (L : M ≃ₗ[ℂ_[2]] N)
    {D : I → Module.End ℂ_[2] M} {d : J → Module.End ℂ_[2] N}

theorem reindex_forms (h : ∀ i x, L (D i x) = d (e i) (L x)) :
    ∃ W : Form I M ≃ₗ[ℂ_[2]] Form J N,
      (∀ S x, W x (S.map e.toEmbedding) = 0 ↔ x S = 0) ∧
        ∀ x, W (exterior D x) = exterior d (W x) := by
  obtain ⟨z,hz,hz'⟩ := orientations e univ
  let W : Form I M ≃ₗ[ℂ_[2]] Form J N :=
    { toFun := fun x T => z (e.finsetCongr.symm T) • L (x (e.finsetCongr.symm T))
      invFun := fun y S => z S • L.symm (y (e.finsetCongr S))
      left_inv := fun x => by
        funext S
        dsimp only
        rw [Equiv.symm_apply_apply,map_smul,LinearEquiv.symm_apply_apply,smul_smul,hz,one_smul]
      right_inv := fun y => by
        funext T
        dsimp only
        rw [Equiv.apply_symm_apply,map_smul,LinearEquiv.apply_symm_apply,smul_smul,hz,one_smul]
      map_add' := fun x y => by funext T; simp [smul_add]
      map_smul' := fun a x => by funext T; simp [smul_comm a] }
  have hw (x : Form I M) (S : Finset I) : W x (S.map e.toEmbedding) = z S • L (x S) := by
    change z (e.finsetCongr.symm (e.finsetCongr S)) • L (x (e.finsetCongr.symm (e.finsetCongr S))) = _
    rw [Equiv.symm_apply_apply]
  refine ⟨W,?_,?_⟩
  · intro S x
    rw [hw,smul_eq_zero]
    have hn : z S ≠ 0 := left_ne_zero_of_mul_eq_one (hz S)
    simp [hn]
  intro x
  funext T
  obtain ⟨S,rfl⟩ := e.finsetCongr.surjective T
  rw [Equiv.finsetCongr_apply,hw]
  simp only [exterior,LinearMap.sum_apply,Finset.sum_apply,map_sum,Finset.smul_sum]
  refine Finset.sum_equiv e (by simp) ?_
  intro i _
  have hm : e i ∈ S.map e.toEmbedding ↔ i ∈ S := mem_map' e.toEmbedding
  change z S • L (if i ∈ S then sgn 2 S i • D i (x (S.erase i)) else 0) =
    if e i ∈ S.map e.toEmbedding then
      sgn 2 (S.map e.toEmbedding) (e i) • d (e i) (W x ((S.map e.toEmbedding).erase (e i))) else 0
  by_cases hi : i ∈ S
  · have he : (S.map e.toEmbedding).erase (e i) = (S.erase i).map e.toEmbedding :=
      (map_erase _ _ _).symm
    rw [ite_eq_left hi,ite_eq_left (hm.mpr hi),he,hw,map_smul,h,map_smul,
      smul_smul,smul_smul,hz' S (subset_univ _) i hi,edgeSign]
    congr 1
    calc
      _ = (sgn 2 S i * sgn 2 S i) * (sgn 2 (S.map e.toEmbedding) (e i) * z (S.erase i)) := by ring
      _ = _ := by rw [sgn_self,one_mul]
  rw [ite_eq_right hi,ite_eq_right (mt hm.mp hi),map_zero,smul_zero]

theorem bound_reindex (h : ∀ i x, L (D i x) = d (e i) (L x))
    {B : ℕ} (hb : Bound D B) : Bound d B := by
  obtain ⟨W,hw,he⟩ := reindex_forms e L h
  obtain ⟨a,ha⟩ := hb
  refine ⟨W.toLinearMap ∘ a,fun x hx hcl => ?_⟩
  obtain ⟨x,rfl⟩ := W.surjective x
  have hxu := (hw univ x).mp (by rw [map_univ_equiv]; exact hx)
  have hxc : exterior D x = 0 := W.injective (by rw [he,hcl,map_zero])
  obtain ⟨y,hy⟩ := ha x hxu hxc
  refine ⟨W y,?_⟩
  have hz := Submodule.mem_map_of_mem (f:=W.toLinearMap) hy
  rw [Submodule.map_span,← Set.range_comp,map_sub] at hz
  rw [← he]
  exact hz

theorem lower_reindex (h : ∀ i x, L (D i x) = d (e i) (L x))
    (hb : Lower D) : Lower d := by
  obtain ⟨W,hw,he⟩ := reindex_forms e L h
  intro x hx hcl
  obtain ⟨x,rfl⟩ := W.surjective x
  have hxc : exterior D x = 0 := W.injective (by rw [he,hcl,map_zero])
  have hxu (S : Finset I) (hS : Fintype.card I ≤ S.card+1) : x S = 0 := by
    refine (hw S x).mp (hx _ ?_)
    rw [card_map,← Fintype.card_congr e]
    exact hS
  obtain ⟨y,hy⟩ := hb x hxu hxc
  exact ⟨W y,by rw [← he,hy]⟩

end ChowlaAndTwinPrimeOverFqT.Pole.Gysin
end
end

/- GysinSimple -/
section
namespace ChowlaAndTwinPrimeOverFqT.Pole.Gysin

noncomputable section
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine TgfqtLongProof.Polar.Forms
open Dwork Finset MvPolynomial Filter
open scoped Classical Topology

variable {A B C I J K : Type}

/-! A unit test and a differential independence criterion. -/

namespace Poles

variable [Fintype A] (p : Poles A)

theorem near_inv {b : Coeff A} {r : Radius} {c : ℝ} (hc : r.r^2*c < 1)
    (h : Holds r (b - unitVec A) c) :
    ∃ u, p.scalar () u b = unitVec A := by
  have hc' : 0 ≤ c := by obtain ⟨_,_,h⟩ := h; exact (norm_nonneg _).trans h
  let M := p.scalar () (b - unitVec A)
  have hM (y : Stage (Option A) Unit r) : Holds r (M (insert r y)) (r.r^2*c*‖y‖) := by
    rw [mul_right_comm]
    exact p.scalar_bound () ⟨y,rfl,le_rfl⟩ h
  unfold Holds at hM
  choose U hU hb using hM
  let L : Module.End ℂ_[2] (Stage (Option A) Unit r) :=
    { toFun := U
      map_add' := fun x y => insert_injective r (by rw [hU,map_add,map_add,map_add,hU,hU])
      map_smul' := fun a x => insert_injective r (by
        rw [hU,map_smul,map_smul,RingHom.id_apply,map_smul,hU]) }
  let V := L.mkContinuous (r.r^2*c) hb
  have hn : ‖-V‖ < 1 := by
    rw [norm_neg]
    exact (LinearMap.mkContinuous_norm_le _ (mul_nonneg (sq_nonneg _) hc') hb).trans_lt hc
  obtain ⟨w,hw⟩ := IsUnit.one_sub_of_norm_lt_one hn
  let y := enter r (BaseD.embed0 A (1 : Pol 2 Unit))
  let x := (↑w⁻¹ : Stage (Option A) Unit r →L[ℂ_[2]] Stage (Option A) Unit r) y
  have he : x + V x = y := by
    change ((1 : Stage (Option A) Unit r →L[ℂ_[2]] Stage (Option A) Unit r) + V) x = y
    rw [← sub_neg_eq_add,← hw]
    exact DFunLike.congr_fun w.val_inv y
  have ha : insert r x + M (insert r x) = unitVec A := by
    rw [← hU]
    exact (map_add (insert r) x (V x)).symm.trans ((congrArg (insert r) he).trans unitVec_eq.symm)
  refine ⟨insert r x,?_⟩
  rw [p.scalar_comm]
  unfold M at ha
  rw [map_sub,LinearMap.sub_apply,p.scalar_unit,add_sub_cancel] at ha
  exact ha

def Simple : Prop :=
  ∀ x : Coeff A, x ≠ 0 → ∃ (P : Pol 2 Unit) (k : ℕ) (c : ℂ_[2]) (u : Coeff A),
    p.scalar () u (c • (p.diff ^ k) ((R () p).mul P x)) = unitVec A

def Const : Prop :=
  ∀ x : Coeff A, p.diff x = 0 → ∃ z : ℂ_[2], x = z • unitVec A

variable {V : Type} [AddCommGroup V] [Module ℂ_[2] V]

theorem dep_constants (simple : p.Simple) (const : p.Const)
    (U : Coeff A →ₗ[ℂ_[2]] Module.End ℂ_[2] V)
    (hu : ∀ x, U (unitVec A) x = x)
    (hm : ∀ b c x, U (p.scalar () b c) x = U b (U c x))
    (T : Module.End ℂ_[2] V)
    (hT : ∀ b x, T (U b x) = U (p.diff b) x + U b (T x))
    [Fintype J] {g : J → V} (hg : LinearIndependent ℂ_[2] g)
    (hz : ∀ i, T (g i) = 0)
    {c : J → Coeff A} (hc : ∑ i, U (c i) (g i) = 0) : ∀ i, c i = 0 := by
  let Rel (c : J → Coeff A) := ∑ i, U (c i) (g i) = 0
  have scale (c : J → Coeff A) (h : Rel c) (b : Coeff A) : Rel (fun i => p.scalar () b (c i)) := by
    unfold Rel at *
    simp only [hm,← map_sum,h,map_zero]
  have drel (c : J → Coeff A) (h : Rel c) : Rel (fun i => p.diff (c i)) := by
    have hd := congrArg T h
    simpa only [Rel,map_sum,hT,hz,map_zero,add_zero] using hd
  have dpow (c : J → Coeff A) (h : Rel c) (k : ℕ) : Rel (fun i => (p.diff^k) (c i)) := by
    induction k with
    | zero => simpa using h
    | succ k ih =>
      simp only [pow_succ',mul_apply_eq_comp]
      exact drel _ ih
  have main (s : Finset J) : ∀ c, Rel c → (∀ i ∉ s, c i = 0) → ∀ i, c i = 0 := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      intro c h hs i
      by_contra hne
      have hi : i ∈ s := Classical.byContradiction fun hn => hne (hs i hn)
      obtain ⟨P,k,z,u,he⟩ := simple _ hne
      let b : J → Coeff A := fun j => p.scalar () u (z • (p.diff^k) ((R () p).mul P (c j)))
      have hb : Rel b := by
        apply scale
        have hp : Rel (fun j => (R () p).mul P (c j)) := by
          have ht := scale c h ((R () p).mul P (unitVec A))
          simpa only [← p.poly_as_scalar] using ht
        have hr := congrArg (z • ·) (dpow _ hp k)
        simpa only [Rel,map_smul,LinearMap.smul_apply,smul_sum,smul_zero] using hr
      have hb0 (j : J) : p.diff (b j) = 0 := by
        refine ih (s.erase i) (erase_ssubset hi) _ (drel b hb) ?_ j
        intro l hl
        by_cases heq : l = i
        · subst l
          exact (congrArg p.diff he).trans p.diff_unit
        · have hn : l ∉ s := fun hls => hl (mem_erase.mpr ⟨heq,hls⟩)
          simp only [b,hs l hn,map_zero,smul_zero]
      choose a ha using fun j => const _ (hb0 j)
      have hzero : ∑ j, a j • g j = 0 := by
        simpa only [Rel,ha,map_smul,LinearMap.smul_apply,hu] using hb
      have hz' := Fintype.linearIndependent_iff.mp hg a hzero i
      have hbi : b i = 0 := by rw [ha,hz',zero_smul]
      exact unit_ne_zero (he.symm.trans hbi)
  exact main univ c hc (by simp)

end Poles


end
end ChowlaAndTwinPrimeOverFqT.Pole.Gysin
end

/- GysinRank -/
section
namespace ChowlaAndTwinPrimeOverFqT.Pole.Gysin

noncomputable section
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine TgfqtLongProof.Polar.Forms
open Dwork Finset MvPolynomial Filter
open scoped Classical Topology

variable {A B C I J K : Type}

/-! Finite generation bounds the number of independent horizontal sections. -/

variable {V W : Type} [AddCommGroup V] [Module ℂ_[2] V] [AddCommGroup W] [Module ℂ_[2] W]

theorem greedy_span {N : ℕ} (P : V → Prop) (q : V →ₗ[ℂ_[2]] W)
    (h : ∀ g : Fin (N+1) → V, (∀ i, P (g i)) → ¬ LinearIndependent ℂ_[2] (q ∘ g)) :
    ∃ g : Fin N → V, ∀ x, P x → q x ∈ Submodule.span ℂ_[2] (Set.range (q ∘ g)) := by
  by_contra hno
  push Not at hno
  have grow : ∀ n ≤ N+1, ∃ g : Fin n → V, (∀ i, P (g i)) ∧ LinearIndependent ℂ_[2] (q ∘ g) := by
    intro n hn
    induction n with
    | zero => exact ⟨0,fun i => Fin.elim0 i,linearIndependent_empty_type⟩
    | succ n ih =>
      obtain ⟨g,hg,hi⟩ := ih (by omega)
      have hle : n ≤ N := by omega
      let f (i : Fin N) := if h : i.val < n then g ⟨i.val,h⟩ else 0
      obtain ⟨x,hx,hq⟩ := hno f
      have hnq : q x ∉ Submodule.span ℂ_[2] (Set.range (q ∘ g)) := by
        apply mt _ hq
        apply Submodule.span_mono
        rintro _ ⟨i,rfl⟩
        exact ⟨Fin.castLE hle i,by simp [f,i.isLt]⟩
      refine ⟨Fin.cons x g,?_,?_⟩
      · intro j
        cases j using Fin.cases with
        | zero => simpa
        | succ i => simpa using hg i
      · have he : q ∘ (Fin.cons x g : Fin (n+1) → V) =
            (Fin.cons (q x) (q ∘ g) : Fin (n+1) → W) := by
          funext i; cases i using Fin.cases <;> simp
        rw [he]
        exact hi.finCons hnq
  obtain ⟨g,hg,hi⟩ := grow _ le_rfl
  exact h g hg hi

namespace Poles

variable [Fintype A] (p : Poles A)

theorem dependent_cols {N : ℕ} (c : Fin (N+1) → Fin N → Coeff A) :
    ∃ d : Fin (N+1) → Coeff A, (∀ j, ∑ i, p.scalar () (d i) (c i j) = 0) ∧ ¬∀ i, d i = 0 := by
  let : CommRing (Coeff A) := p.ring
  let : Nontrivial (Coeff A) := ⟨unitVec A,0,unit_ne_zero⟩
  have h : ¬LinearIndependent (Coeff A) c := by
    intro hc
    have hn := (Pi.basisFun (Coeff A) (Fin N)).card_le_card_of_linearIndependent hc
    simp at hn
  rw [Fintype.linearIndependent_iff] at h
  push Not at h
  obtain ⟨d,hd,i,hi⟩ := h
  refine ⟨d,fun j => ?_,fun h0 => hi (h0 i)⟩
  have he := congrFun hd j
  rw [Finset.sum_apply] at he
  exact he

theorem horiz_span (simple : p.Simple) (const : p.Const)
    (U : Coeff A →ₗ[ℂ_[2]] Module.End ℂ_[2] V)
    (hu : ∀ x, U (unitVec A) x = x)
    (hm : ∀ b c x, U (p.scalar () b c) x = U b (U c x))
    (T : Module.End ℂ_[2] V)
    (hT : ∀ b x, T (U b x) = U (p.diff b) x + U b (T x))
    {N : ℕ} (g : Fin N → V) (hg : ∀ x : V, ∃ c : Fin N → Coeff A, x = ∑ j, U (c j) (g j)) :
    ∃ a : Fin N → V, ∀ x, T x = 0 → x ∈ Submodule.span ℂ_[2] (Set.range a) := by
  refine greedy_span (fun x => T x = 0) (LinearMap.id (M:=V) (R:=ℂ_[2])) ?_
  intro f hf hfi
  choose c hc using fun i => hg (f i)
  obtain ⟨d,hd,hd0⟩ := p.dependent_cols c
  apply hd0
  refine p.dep_constants simple const U hu hm T hT (g:=f) hfi hf ?_
  simp only [hc,map_sum,← hm]
  rw [sum_comm]
  refine sum_eq_zero fun j _ => ?_
  rw [← LinearMap.sum_apply,← map_sum,hd,map_zero,LinearMap.zero_apply]

end Poles


end
end ChowlaAndTwinPrimeOverFqT.Pole.Gysin
end

/- GysinTop -/
section
namespace ChowlaAndTwinPrimeOverFqT.Pole.Gysin

noncomputable section
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine TgfqtLongProof.Polar.Forms
open Dwork Finset MvPolynomial Filter
open scoped Classical Topology

variable {A B C I J K : Type}

/-! Passage to relative top cohomology. -/
open scoped GD

variable {V W : Type} [AddCommGroup V] [Module ℂ_[2] V] [AddCommGroup W] [Module ℂ_[2] W]

def descend (S : Submodule ℂ_[2] V) (L : W →ₗ[ℂ_[2]] Module.End ℂ_[2] V)
    (h : ∀ b x, x ∈ S → L b x ∈ S) : W →ₗ[ℂ_[2]] Module.End ℂ_[2] (V ⧸ S) where
  toFun b := S.mapQ S (L b) (fun x hx => h b x hx)
  map_add' b c := by
    apply LinearMap.ext
    intro x
    obtain ⟨x,rfl⟩ := S.mkQ_surjective x
    change S.mkQ (L (b+c) x) = S.mkQ (L b x) + S.mkQ (L c x)
    rw [map_add,LinearMap.add_apply,map_add]
  map_smul' z b := by
    apply LinearMap.ext
    intro x
    obtain ⟨x,rfl⟩ := S.mkQ_surjective x
    change S.mkQ (L (z • b) x) = z • S.mkQ (L b x)
    rw [map_smul,LinearMap.smul_apply,map_smul]

theorem descend_apply (S : Submodule ℂ_[2] V) (L : W →ₗ[ℂ_[2]] Module.End ℂ_[2] V)
    (h : ∀ b x, x ∈ S → L b x ∈ S) (b : W) (x : V) :
    descend S L h b (S.mkQ x) = S.mkQ (L b x) := rfl

def topImage [LinearOrder I] [Fintype I] (D : I → Module.End ℂ_[2] V) : Submodule ℂ_[2] V :=
  LinearMap.range ((LinearMap.proj univ).comp (exterior D))

theorem mem_topImage [LinearOrder I] [Fintype I] (D : I → Module.End ℂ_[2] V) (x : V) :
    x ∈ topImage D ↔ ∃ f, exterior D f univ = x := Iff.rfl

theorem topImage_stable [LinearOrder I] [Fintype I]
    (D : I → Module.End ℂ_[2] V) (T : Module.End ℂ_[2] V)
    (h : ∀ i x, T (D i x) = D i (T x)) (x : V) (hx : x ∈ topImage D) :
    T x ∈ topImage D := by
  obtain ⟨f,rfl⟩ := (mem_topImage D x).mp hx
  exact (mem_topImage D _).mpr ⟨T ∘ f,(GD.exterior_map D D T h f univ).symm⟩

theorem quotient_span (S : Submodule ℂ_[2] V) {g : J → V} {x : V}
    (hx : S.mkQ x ∈ Submodule.span ℂ_[2] (Set.range (S.mkQ ∘ g))) :
    ∃ y ∈ S, x - y ∈ Submodule.span ℂ_[2] (Set.range g) := by
  have hs : (Submodule.span ℂ_[2] (Set.range g)).map S.mkQ =
      Submodule.span ℂ_[2] (Set.range (S.mkQ ∘ g)) := by
    rw [Submodule.map_span,← Set.range_comp]
  rw [← hs] at hx
  obtain ⟨y,hy,he⟩ := hx
  refine ⟨x-y,?_,by rwa [sub_sub_cancel]⟩
  rw [← S.ker_mkQ,LinearMap.mem_ker,map_sub,he,sub_self]

namespace Poles
variable [Fintype A] [LinearOrder I] [Fintype I] (p : Poles A)

theorem horizontal (simple : p.Simple) (const : p.Const)
    (U : Coeff A →ₗ[ℂ_[2]] Module.End ℂ_[2] V)
    (hu : ∀ x, U (unitVec A) x = x)
    (hm : ∀ b c x, U (p.scalar () b c) x = U b (U c x))
    (D : I → Module.End ℂ_[2] V) (T : Module.End ℂ_[2] V)
    (hT : ∀ b x, T (U b x) = U (p.diff b) x + U b (T x))
    (hD : ∀ b i x, U b (D i x) = D i (U b x))
    (ht : ∀ i x, T (D i x) = D i (T x))
    {N : ℕ} (g : Fin N → V)
    (hg : ∀ x, ∃ (c : Fin N → Coeff A) (y : Form I V), x = (∑ j, U (c j) (g j)) + exterior D y univ) :
    GD.Horizontal D T N := by
  let S := topImage D
  let L := descend S U (fun b => topImage_stable D _ (hD b))
  let d := S.mapQ S T (fun x => topImage_stable D T ht x)
  have hl (b : Coeff A) (x : V) : L b (S.mkQ x) = S.mkQ (U b x) := rfl
  have hd (x : V) : d (S.mkQ x) = S.mkQ (T x) := rfl
  have hu' (x : V ⧸ S) : L (unitVec A) x = x := by
    obtain ⟨y,rfl⟩ := S.mkQ_surjective x
    rw [hl,hu]
  have hm' (b c : Coeff A) (x : V ⧸ S) : L (p.scalar () b c) x = L b (L c x) := by
    obtain ⟨y,rfl⟩ := S.mkQ_surjective x
    rw [hl,hl,hl,hm]
  have ht' (b : Coeff A) (x : V ⧸ S) : d (L b x) = L (p.diff b) x + L b (d x) := by
    obtain ⟨y,rfl⟩ := S.mkQ_surjective x
    rw [hl,hd,hT,map_add,hl,hd,hl]
  have hgen (x : V ⧸ S) :
      ∃ c : Fin N → Coeff A, x = ∑ j, L (c j) (S.mkQ (g j)) := by
    obtain ⟨y,rfl⟩ := S.mkQ_surjective x
    obtain ⟨c,f,hf⟩ := hg y
    have hz : S.mkQ (exterior D f univ) = 0 :=
      (Submodule.Quotient.mk_eq_zero S).mpr ⟨f,rfl⟩
    refine ⟨c,?_⟩
    rw [hf,map_add,hz,add_zero,map_sum]
    rfl
  obtain ⟨a,ha⟩ := p.horiz_span simple const L hu' hm' d ht' (S.mkQ ∘ g) hgen
  choose a' ha' using fun i => S.mkQ_surjective (a i)
  refine ⟨a',?_⟩
  rintro x ⟨y,hy⟩
  have hx : d (S.mkQ x) = 0 := (Submodule.Quotient.mk_eq_zero S).mpr ⟨y,hy.symm⟩
  have hh := ha _ hx
  rw [← show S.mkQ ∘ a' = a from funext ha'] at hh
  obtain ⟨z,hz,h⟩ := quotient_span S hh
  obtain ⟨f,rfl⟩ := (mem_topImage D z).mp hz
  exact ⟨f,h⟩

end Poles


end
end ChowlaAndTwinPrimeOverFqT.Pole.Gysin
end

/- GysinLoc -/
section
namespace ChowlaAndTwinPrimeOverFqT.Pole.Gysin

noncomputable section
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine TgfqtLongProof.Polar.Forms
open Dwork Finset MvPolynomial Filter
open scoped Classical Topology

variable {A B C I J K : Type}

/-! The relative rational quotient inherits scalar action and the connection. -/
open scoped GD
namespace Poles

variable [Fintype A] [Fintype I] (p : Poles A) (a : ℂ_[2]) (P Q : Pol 2 (Option I))

abbrev base (p : Poles A) (I : Type) [Fintype I] :=
  R (some (none : Option I)) p

abbrev Loc := GD.Loc (p.base I) Q
abbrev proj := GD.locMk (p.base I) Q
abbrev rep := GD.rationalRep (p.base I) a P Q
abbrev rat := GD.rational (p.base I) a P Q

theorem scalar_rel (b : Coeff A) (x : Space (Option A) (Option (Option I)))
    (hx : x ∈ GD.locRel (p.base I) Q) :
    p.scalar (some none) b x ∈ GD.locRel (p.base I) Q := by
  obtain ⟨y,rfl⟩ := hx
  exact ⟨p.scalar (some none) b y,
    p.natural _ _ ((p.base I).mul (GD.rel Q)) (pp_mul_regular _ _ _ _)
      (fun x => GD.Base.mul_comm _ _ _ _) b y⟩

def locScalar : Coeff A →ₗ[ℂ_[2]] Module.End ℂ_[2] (p.Loc Q) :=
  descend _ (p.scalar (some none)) (p.scalar_rel Q)

theorem locScalar_mk (b : Coeff A) (x : Space (Option A) (Option (Option I))) :
    p.locScalar Q b (p.proj Q x) = p.proj Q (p.scalar (some none) b x) := rfl

theorem rat_mk (i : Option I) (x : Space (Option A) (Option (Option I))) :
    p.rat a P Q i (p.proj Q x) = p.proj Q (p.rep a P Q i x) := rfl

theorem rep_reg (i : Option I) : Regular (p.rep a P Q i) := by
  unfold rep GD.rationalRep
  exact ((pp_der_regular _ _ _ _).sub
    ((pp_mul_regular _ _ _ _).comp (pp_der_regular _ _ _ _))).add
    ((pp_mul_regular _ _ _ _).smul _)

theorem rep_coord (i : I) (x : Space (Option A) (Option (Option I))) :
    p.rep a P Q (some i) (p.coord (some none) x) = p.coord (some none) (p.rep a P Q (some i) x) := by
  change GD.rationalRep _ _ _ _ _ ((p.base I).mul (X (some none)) x) = _
  rw [GD.rationalRep_mul,GD.pd,pderiv_X_of_ne (by simp),pderiv_X_of_ne (by simp),
    mul_zero,sub_self,map_zero,LinearMap.zero_apply,zero_add]

theorem rep_parameter (x : Space (Option A) (Option (Option I))) :
    p.rep a P Q none (p.coord (some none) x) = x + p.coord (some none) (p.rep a P Q none x) := by
  change GD.rationalRep _ _ _ _ _ ((p.base I).mul (X (some none)) x) = _
  rw [GD.rationalRep_mul,GD.pd,pderiv_X_self,pderiv_X_of_ne (by simp),mul_zero,
    sub_zero,GD.Base.mul_one]

theorem rat_comm {n : ℕ} (ha : ‖a‖ = (2:ℝ)⁻¹) (hP : Tame P 1 n)
    (i j : Option I) (x : p.Loc Q) :
    p.rat a P Q i (p.rat a P Q j x) = p.rat a P Q j (p.rat a P Q i x) := by
  obtain ⟨L,hL⟩ := GD.graph_vertical none p.val p.unit P Q ha hP
  obtain ⟨y,rfl⟩ := hL.surj x
  unfold rat base R
  rw [← hL.horiz,← hL.horiz,← hL.horiz,← hL.horiz,GD.Base.twist_comm]

theorem locScalar_comm (b : Coeff A) (i : I) (x : p.Loc Q) :
    p.locScalar Q b (p.rat a P Q (some i) x) = p.rat a P Q (some i) (p.locScalar Q b x) := by
  obtain ⟨y,hy⟩ := GD.locMk_surj _ _ x
  change p.proj Q y = x at hy
  rw [← hy,p.rat_mk,p.locScalar_mk,p.locScalar_mk,p.rat_mk]
  exact congrArg (p.proj Q)
    (p.natural _ _ (p.rep a P Q (some i)) (p.rep_reg a P Q _) (p.rep_coord a P Q i) b y).symm

theorem locScalar_leibniz (b : Coeff A) (x : p.Loc Q) :
    p.rat a P Q none (p.locScalar Q b x) =
      p.locScalar Q (p.diff b) x + p.locScalar Q b (p.rat a P Q none x) := by
  obtain ⟨y,hy⟩ := GD.locMk_surj _ _ x
  change p.proj Q y = x at hy
  rw [← hy,p.locScalar_mk,p.rat_mk,p.rat_mk,p.locScalar_mk,p.locScalar_mk,← map_add]
  exact congrArg (p.proj Q) (p.scalar_leibniz _ (p.rep a P Q none)
    (p.rep_reg a P Q _) (p.rep_parameter a P Q) b y)

variable [LinearOrder I]

theorem loc_horizontal (simple : p.Simple) (const : p.Const)
    {n : ℕ} (ha : ‖a‖ = (2:ℝ)⁻¹) (hP : Tame P 1 n)
    {N : ℕ} (hg : Generated p.val p.unit a P Q N) :
    GD.Horizontal (p.rat a P Q ∘ some) (p.rat a P Q none) N := by
  obtain ⟨L,hL,hX,hg⟩ := hg
  refine p.horizontal simple const (p.locScalar Q) ?_ ?_ _ _ (p.locScalar_leibniz a P Q)
    (p.locScalar_comm a P Q) (fun i => p.rat_comm a P Q ha hP none (some i))
    (fun i => p.proj Q (L i (unitVec A))) ?_
  · intro x
    obtain ⟨y,hy⟩ := GD.locMk_surj _ _ x
    change p.proj Q y = x at hy
    rw [← hy,p.locScalar_mk,p.scalar_unit]
  · intro b c x
    obtain ⟨y,hy⟩ := GD.locMk_surj _ _ x
    change p.proj Q y = x at hy
    rw [← hy,p.locScalar_mk,p.locScalar_mk,p.locScalar_mk,p.scalar_mul]
  · intro x
    obtain ⟨c,y,he⟩ := hg x
    refine ⟨c,y,he.trans ?_⟩
    congr 1
    refine sum_congr rfl fun i _ => ?_
    have hh := p.natural () (some none) (L i) (hL i) (hX i) (c i) (unitVec A)
    rw [p.coeff_unit] at hh
    exact congrArg (p.proj Q) hh

end Poles


end
end ChowlaAndTwinPrimeOverFqT.Pole.Gysin
end

/- GysinApplies -/
section
namespace ChowlaAndTwinPrimeOverFqT.Pole.Gysin

noncomputable section
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine TgfqtLongProof.Polar.Forms
open Dwork Finset MvPolynomial Filter
open scoped Classical Topology

variable {A B C I J K : Type}

/-! Relative family input used in the last coordinate of each induction step. -/

def Applies : Prop :=
  ∀ (n K : ℕ), 1 ≤ n → ∀ β u γ : Fin K → ℂ_[2],
    (∀ j, ‖β j‖ ≤ 1) → (∀ j, ‖u j‖ ≤ 1) → (∀ j, γ j ≠ 0 → ‖γ j‖ = 1) →
    (∀ i j, β i ≠ β j → ‖β i - β j‖ = 1) →
    (∀ i j, i ≠ j → β i = β j → ‖u i - u j‖ = 1) →
    n ≤ ((univ.filter (fun j => γ j ≠ 0)).image β).card →
    ∃ (N : ℕ) (A : RelD.Family n K N), A.β = β ∧ A.u = u ∧ A.γ = γ ∧
      ∃ (C : Type) (hC : Fintype C) (α : C → ℂ_[2]) (hα : ∀ j, ‖α j‖ ≤ 1),
        (∀ i j, i ≠ j → ‖α i - α j‖ = 1) ∧ A.Assembled α hα (lowerCount (n+1) K)


end
end ChowlaAndTwinPrimeOverFqT.Pole.Gysin
end

/- GysinNormal -/
section
namespace ChowlaAndTwinPrimeOverFqT.Pole.Gysin

noncomputable section
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine TgfqtLongProof.Polar.Forms
open Dwork Finset MvPolynomial Filter
open scoped Classical Topology

variable {A B C I J K : Type}

/-! The polar differential is injective with simple-pole cokernel. -/
open scoped GD
namespace Principal

variable [Fintype A] (α : A → ℂ_[2]) (a : ℂ_[2]) (F : Pol 2 (Option I))

def primitiveGauge : Module.End ℂ_[2] (Poly A (Option I)) :=
  ((drop α F).exp (-a)).comp (primitive.comp ((drop α F).exp a))

def residueGauge : Poly A (Option I) →ₗ[ℂ_[2]] Poly A I :=
  (GD.slice 0).comp ((drop α F).exp a)

theorem primitiveGauge_der (x : Poly A (Option I)) :
    primitiveGauge α a F (polyD α a F none x) = x := by
  change (drop α F).exp (-a) (primitive
    ((drop α F).exp a (der none x + a • poleC α F x))) = x
  rw [← gauge_der,primitive_der]
  simpa only [neg_neg] using gauge_cancel α F (-a) x

theorem primitiveGauge_simple (x : Poly A I) :
    primitiveGauge α a F (GD.mono 0 x) = 0 := by
  rw [primitiveGauge,LinearMap.comp_apply,LinearMap.comp_apply,
    (drop α F).exp_zero a (drop_section α F x),primitive_zero,map_zero]

theorem der_primitiveGauge (x : Poly A (Option I)) :
    polyD α a F none (primitiveGauge α a F x) + GD.mono 0 (residueGauge α a F x) = x := by
  have inject : Function.Injective ((drop α F).exp a) := by
    intro y z h
    have hy := gauge_cancel α F (-a) y
    have hz := gauge_cancel α F (-a) z
    rw [neg_neg] at hy hz
    exact hy.symm.trans ((congrArg ((drop α F).exp (-a)) h).trans hz)
  apply inject
  rw [map_add,(drop α F).exp_zero a (drop_section _ _ _)]
  change (drop α F).exp a (der none (primitiveGauge α a F x) +
      a • poleC α F (primitiveGauge α a F x)) +
      GD.mono 0 (GD.slice 0 ((drop α F).exp a x)) = _
  rw [← gauge_der,primitiveGauge,LinearMap.comp_apply,LinearMap.comp_apply,
    gauge_cancel,der_primitive]

variable [Fintype I] (hα : ∀ j, ‖α j‖ ≤ 1)
  {d : ℕ} (hF : Tame F 1 d) (ha : ‖a‖ = (2:ℝ)⁻¹)

def primitiveD (hα : ∀ j, ‖α j‖ ≤ 1) (hF : Tame F 1 d) (ha : ‖a‖ = (2:ℝ)⁻¹) :
    Module.End ℂ_[2] (Space A (Option I)) :=
  (gauge_tame α F hα hF ((norm_neg _).trans ha)).extend.comp
    ((primitive_tame ha).extend.comp (gauge_tame α F hα hF ha).extend)

def residueD (hα : ∀ j, ‖α j‖ ≤ 1) (hF : Tame F 1 d) (ha : ‖a‖ = (2:ℝ)⁻¹) :
    Space A (Option I) →ₗ[ℂ_[2]] Space A I :=
  slice_tame.extend.comp (gauge_tame α F hα hF ha).extend

theorem primitiveD_regular : Regular (primitiveD α a F hα hF ha) :=
  (gauge_tame α F hα hF ((norm_neg _).trans ha)).regular.comp
    ((primitive_tame ha).regular.comp (gauge_tame α F hα hF ha).regular)

theorem residueD_regular : Regular (residueD α a F hα hF ha) :=
  slice_tame.regular.comp (gauge_tame α F hα hF ha).regular

theorem primitiveD_embed (f : Poly A (Option I)) :
    primitiveD α a F hα hF ha (embed _ _ f) = embed _ _ (primitiveGauge α a F f) := by
  simp only [primitiveD,LinearMap.comp_apply,TameMap.extend_embed,primitiveGauge]

theorem residueD_embed (f : Poly A (Option I)) :
    residueD α a F hα hF ha (embed _ _ f) = embed _ _ (residueGauge α a F f) := by
  simp only [residueD,LinearMap.comp_apply,TameMap.extend_embed,residueGauge]

theorem normal_split (x : Space A (Option I)) :
    conn α hα a F none (primitiveD α a F hα hF ha x) + simple (residueD α a F hα hF ha x) = x := by
  refine GD.regular_eq (((conn_reg α hα a F none).comp (primitiveD_regular α a F hα hF ha)).add
    (simple_reg.comp (residueD_regular α a F hα hF ha))) Regular.id ?_ x
  intro f
  rw [LinearMap.add_apply,LinearMap.comp_apply,LinearMap.comp_apply,primitiveD_embed,
    residueD_embed,conn_embed,simple,TameMap.extend_embed,← map_add,der_primitiveGauge]
  rfl

theorem normal_inv (x : Space A (Option I)) :
    primitiveD α a F hα hF ha (conn α hα a F none x) = x := by
  refine GD.regular_eq ((primitiveD_regular α a F hα hF ha).comp (conn_reg _ _ _ _ _)) Regular.id ?_ x
  intro f
  rw [LinearMap.comp_apply,conn_embed,primitiveD_embed,primitiveGauge_der]
  rfl

theorem normal_zero (x : Space A I) :
    primitiveD α a F hα hF ha (simple x) = 0 := by
  refine GD.regular_eq ((primitiveD_regular α a F hα hF ha).comp simple_reg) Regular.zero ?_ x
  intro f
  rw [LinearMap.comp_apply,simple,TameMap.extend_embed,primitiveD_embed,
    primitiveGauge_simple,map_zero,LinearMap.zero_apply]

theorem simple_inj : Function.Injective (simple (A:=A) (I:=I)) := by
  have hid (x : Space A I) : slice_tame.extend (simple x) = x := by
    refine GD.regular_eq (slice_tame.regular.comp simple_reg) Regular.id ?_ x
    intro f
    rw [LinearMap.comp_apply,simple,TameMap.extend_embed,TameMap.extend_embed,
      GD.slice_mono,ite_eq_left rfl,LinearMap.id_apply]
  exact Function.LeftInverse.injective (f:=simple) (g:=slice_tame.extend) hid

include hF ha in
theorem removal :
    GD.Removal ((GD.regularBase (Option I)).twist a F) ((pp none α hα).twist a F)
      (conn α hα a F) (fibres α a F) includeD forget simple where
  einj := includeD_inj
  psurj := forget_surj
  kernel := forget_kernel
  emap := include_twist none α hα a F
  pmap := conn_proj α hα a F
  rmap := simple_conn α hα a F
  decomp x := ⟨_,_,(normal_split α a F hα hF ha x).symm⟩
  unique y z h := by
    have hy : y = 0 := by
      rw [← normal_inv α a F hα hF ha y,h,normal_zero]
    refine ⟨hy,simple_inj ?_⟩
    rw [← h,hy,map_zero,map_zero]

end Principal


end
end ChowlaAndTwinPrimeOverFqT.Pole.Gysin
end

/- GysinRemove -/
section
namespace ChowlaAndTwinPrimeOverFqT.Pole.Gysin

noncomputable section
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine TgfqtLongProof.Polar.Forms
open Dwork Finset MvPolynomial Filter
open scoped Classical Topology

variable {A B C I J K : Type}

/-! Low cohomology injects after deleting fibres with vanishing lower classes. -/

open scoped GD

variable {M N U V : Type} [AddCommGroup M] [Module ℂ_[2] M]
  [AddCommGroup N] [Module ℂ_[2] N] [AddCommGroup U] [Module ℂ_[2] U]
  [AddCommGroup V] [Module ℂ_[2] V] [LinearOrder I] [Fintype I]

theorem transport_bound {D : Option I → Module.End ℂ_[2] M}
    {d : Option I → Module.End ℂ_[2] N} (e : M →ₗ[ℂ_[2]] N)
    (he : ∀ i x, e (D i x) = d i (e x))
    (hk : ∀ x : Form (Option I) M, x univ = 0 → (∃ y, exterior d y = e ∘ x) →
      ∃ y, exterior D y = x) {B : ℕ} (hb : Bound d B) : Bound D B := by
  obtain ⟨a,ha⟩ := hb
  let C := GD.Cone.cycles D
  let Z := LinearMap.range (exterior d)
  let L : C →ₗ[ℂ_[2]] (Form (Option I) N ⧸ Z) :=
    Z.mkQ.comp ((LinearMap.pi fun i => e.comp (LinearMap.proj i)).comp C.subtype)
  obtain ⟨s,hs⟩ := GD.Cone.section_of_range L
  let R := C.subtype.comp (s.comp Z.mkQ)
  refine ⟨R ∘ a,?_⟩
  intro x hx h
  let u : C := ⟨x,hx,h⟩
  have hem : exterior d (e ∘ x) = 0 := by
    funext S
    rw [← GD.exterior_map D d e he,h,Pi.zero_apply,map_zero,Pi.zero_apply]
  obtain ⟨y,hy⟩ := ha (e ∘ x) (by rw [Function.comp_apply,hx,map_zero]) hem
  let v := s (L u)
  have hv : L v = L u := hs u
  have hz : e ∘ (x - v.val) ∈ Z := by
    have hzero : L (u-v) = 0 := by rw [map_sub,hv,sub_self]
    exact (Submodule.Quotient.mk_eq_zero Z).mp hzero
  obtain ⟨z,hz⟩ := hk (x - v.val) (by rw [Pi.sub_apply,hx,show v.val univ = 0 from v.property.1,sub_zero]) hz
  refine ⟨z,?_⟩
  rw [hz,sub_sub_cancel]
  have ht : R (e ∘ x - exterior d y) = v.val := by
    have hzero : Z.mkQ (exterior d y) = 0 := (Submodule.Quotient.mk_eq_zero Z).mpr ⟨y,rfl⟩
    simp only [R,LinearMap.comp_apply,map_sub,hzero,map_zero,sub_zero]
    rfl
  have hs : R (e ∘ x - exterior d y) ∈
      (Submodule.span ℂ_[2] (Set.range a)).map R := ⟨_,hy,rfl⟩
  rwa [Submodule.map_span,← Set.range_comp,ht] at hs

theorem transport_lower {D : Option I → Module.End ℂ_[2] M}
    {d : Option I → Module.End ℂ_[2] N} (e : M →ₗ[ℂ_[2]] N)
    (he : ∀ i x, e (D i x) = d i (e x))
    (hk : ∀ x : Form (Option I) M, x univ = 0 → (∃ y, exterior d y = e ∘ x) →
      ∃ y, exterior D y = x) (hl : Lower d) : Lower D := by
  intro x hx h
  refine hk x (hx _ (by simp)) (hl _ ?_ ?_)
  · intro S hS
    rw [Function.comp_apply,hx _ hS,map_zero]
  · funext S
    rw [← GD.exterior_map D d e he,h,Pi.zero_apply,map_zero,Pi.zero_apply]

namespace Principal

variable [Fintype A] (α : A → ℂ_[2]) (a : ℂ_[2]) (F : Pol 2 (Option I))

omit [Fintype A] in
theorem fibres_lower
    (h : ∀ b : A, Lower ((GD.regularBase I).twist a (fibre (α b) F))) :
    Lower (fibres α a F) := by
  intro x hx he
  have hb (b : A) : ∃ y, exterior ((GD.regularBase I).twist a (fibre (α b) F)) y =
      (LinearMap.proj b : Space A I →ₗ[ℂ_[2]] Dagger I) ∘ x := by
    refine h b _ ?_ ?_
    · intro S hS; rw [Function.comp_apply,hx _ hS,map_zero]
    · funext S
      rw [← GD.exterior_map (fibres α a F) _ (LinearMap.proj b) (fun i y => rfl),
        he,Pi.zero_apply,map_zero,Pi.zero_apply]
  choose y hy using hb
  refine ⟨fun S b => y b S,?_⟩
  funext S b
  change (LinearMap.proj b : Space A I →ₗ[ℂ_[2]] Dagger I) (exterior _ _ S) = x S b
  rw [GD.exterior_map _ ((GD.regularBase I).twist a (fibre (α b) F)) _ (fun i y => rfl)]
  exact congrFun (hy b) S

theorem remove {n B : ℕ} (hα : ∀ j, ‖α j‖ ≤ 1)
    (hF : Tame F 1 n) (ha : ‖a‖ = (2:ℝ)⁻¹)
    (h : ∀ b : A, Lower ((GD.regularBase I).twist a (fibre (α b) F)))
    (hl : Bound ((pp none α hα).twist a F) B ∧ Lower ((pp none α hα).twist a F)) :
    Bound ((GD.regularBase (Option I)).twist a F) B ∧
      Lower ((GD.regularBase (Option I)).twist a F) := by
  have hr := removal α a F hα hF ha
  have hk := hr.exact_of ((pp _ _ _).twist_comm _ _) (fibres_lower _ _ _ h)
  exact ⟨transport_bound _ hr.emap hk hl.1,transport_lower _ hr.emap hk hl.2⟩

end Principal


end
end ChowlaAndTwinPrimeOverFqT.Pole.Gysin
end

/- GysinRenameBase -/
section
noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.Gysin
open TgfqtLongProof.Polar.Forms TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine
open Finset MvPolynomial
open scoped Classical

variable {I J A : Type}

/-!
Renaming every component at the polynomial level has degree growth one
and preserves the coefficient bound. Extend this map and its inverse
to all overconvergent series before adjoining the differential.
-/

def renamePoly (A : Type) (e : I ≃ J) : Poly A I →ₗ[ℂ_[2]] Poly A J where
  toFun f a := rename e (f a)
  map_add' f g := funext fun a => map_add (rename e) (f a) (g a)
  map_smul' c f := funext fun a => map_smul (rename e) c (f a)

theorem renamePoly_apply (e : I ≃ J) (f : Poly A I) (a : A) :
    renamePoly A e f a = rename e (f a) := rfl

variable [Fintype I] [Fintype J] [Fintype A]

omit [Fintype J] [Fintype A] in
theorem renamePoly_tame (A : Type) (e : I ≃ J) : TameMap (renamePoly A e) := by
  refine ⟨1,1,0,fun f n c _ hf a => ?_⟩
  rw [renamePoly_apply,rename_eq_aeval,Nat.cast_one,pow_zero,one_mul,one_mul,one_mul]
  exact (Tame.subst (L:=X ∘ e) (fun i => Tame.variable' (e i)) (hf a)).mono le_rfl (by omega)

private theorem undo_rename (A : Type) [Fintype A] (e : I ≃ J) (x : Space A I) :
    (renamePoly_tame A e.symm).extend ((renamePoly_tame A e).extend x) = x := by
  have he := ((renamePoly_tame A e.symm).regular.comp (renamePoly_tame A e).regular).ext
    Regular.id (by
      intro a u
      rw [LinearMap.comp_apply,TameMap.extend_embed,TameMap.extend_embed,LinearMap.id_apply]
      congr 1
      funext b
      rw [renamePoly_apply,renamePoly_apply,rename_rename,e.symm_comp_self,rename_id]
      rfl)
  exact DFunLike.congr_fun he x

def renameSpace (A : Type) [Fintype A] (e : I ≃ J) : Space A I ≃ₗ[ℂ_[2]] Space A J :=
  { (renamePoly_tame A e).extend with
    invFun := (renamePoly_tame A e.symm).extend
    left_inv := undo_rename A e
    right_inv := undo_rename A e.symm }

theorem renameSpace_embed (e : I ≃ J) (f : Poly A I) :
    renameSpace A e (embed _ _ f) = embed _ _ (renamePoly A e f) :=
  (renamePoly_tame A e).extend_embed f

theorem renameSpace_comm (e : I ≃ J)
    {U : Module.End ℂ_[2] (Space A I)} {V : Module.End ℂ_[2] (Space A J)}
    (hu : Regular U) (hv : Regular V)
    (h : ∀ f, renameSpace A e (U (embed _ _ f)) = V (embed _ _ (renamePoly A e f)))
    (x : Space A I) : renameSpace A e (U x) = V (renameSpace A e x) := by
  have hr : Regular (renameSpace A e).toLinearMap := (renamePoly_tame A e).regular
  have he := (hr.comp hu).ext (hv.comp hr) (by
    intro a u
    rw [LinearMap.comp_apply,LinearMap.comp_apply,LinearEquiv.coe_coe,renameSpace_embed,h])
  exact DFunLike.congr_fun he x

def renameReg (e : I ≃ J) : Dagger I ≃ₗ[ℂ_[2]] Dagger J :=
  (LinearEquiv.funUnique Unit ℂ_[2] (Dagger I)).symm.trans
    ((renameSpace Unit e).trans (LinearEquiv.funUnique Unit ℂ_[2] (Dagger J)))

def renamePP (A : Type) [Fintype A] (e : I ≃ J) :
    Space (Option A) I ≃ₗ[ℂ_[2]] Space (Option A) J := renameSpace (Option A) e

end ChowlaAndTwinPrimeOverFqT.Pole.Gysin
end
end

/- GysinRename -/
section
noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.Gysin
open TgfqtLongProof.Polar.Forms TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine
open Finset MvPolynomial
open scoped Classical

variable {I J A : Type}

/-! Coordinate renaming respects both the regular and the localized twisted differential. -/

private theorem strip_rename (e : I ≃ J) (t : I) (f : Pol 2 I) :
    strip (e t) (rename e f) = rename e (strip t f) := by
  have h : strip (e t) (rename e (cut t f)) = 0 := by
    rw [strip_eq_zero,pderiv_rename e.injective,pderiv_cut,map_zero]
  conv => lhs; rw [← cut_add t f,map_add,map_mul]
  rw [map_add,h,zero_add,rename_X,strip_X_mul]

private theorem cut_rename (e : I ≃ J) (t : I) (f : Pol 2 I) :
    cut (e t) (rename e f) = rename e (cut t f) := by
  rw [cut_apply,strip_rename,cut_apply,map_sub,map_mul,rename_X]

variable [Fintype A]

private theorem renamePoly_ppX (e : I ≃ J) (α : A → ℂ_[2]) (t i : I)
    (f : Poly (Option A) I) :
    renamePoly _ e (ppX t α i f) = ppX (e t) α (e i) (renamePoly _ e f) := by
  funext a
  rw [renamePoly_apply]
  by_cases he : i = t
  · subst i
    cases a <;> simp only [ppX_none,ppX_some,renamePoly_apply,map_add,map_mul,map_sum,
      map_smul,rename_X,cut_rename,strip_rename]
  rw [ppX_ne α he,ppX_ne α (e.injective.ne he),map_mul,rename_X,renamePoly_apply]

private theorem renamePoly_ppMul (e : I ≃ J) (α : A → ℂ_[2]) (t : I) (P : Pol 2 I)
    (f : Poly (Option A) I) :
    renamePoly _ e ((ppPoly t α).mul P f) =
      (ppPoly (e t) α).mul (rename e P) (renamePoly _ e f) := by
  induction P using MvPolynomial.induction_on generalizing f with
  | C c => rw [GD.Base.mul_C,map_smul,rename_C,GD.Base.mul_C]
  | add P Q hp hq =>
    rw [map_add,LinearMap.add_apply,map_add,hp,hq,map_add,map_add,LinearMap.add_apply]
  | mul_X P i hp =>
    rw [← GD.Base.mul_mul,ppPoly_X,hp,map_mul,rename_X,← GD.Base.mul_mul,ppPoly_X,
      renamePoly_ppX]

private theorem renamePoly_ppDer (e : I ≃ J) (α : A → ℂ_[2]) (t i : I)
    (f : Poly (Option A) I) :
    renamePoly _ e ((ppPoly t α).der i f) =
      (ppPoly (e t) α).der (e i) (renamePoly _ e f) := by
  change renamePoly _ e (ppD t A i f) = ppD (e t) A (e i) (renamePoly _ e f)
  funext a
  rw [renamePoly_apply]
  by_cases he : i = t
  · subst i
    cases a <;> simp only [ppD_none,ppD_some,renamePoly_apply,← pderiv_rename e.injective,
      map_neg,map_mul,rename_X]
  rw [ppD_ne he,ppD_ne (e.injective.ne he),renamePoly_apply,pderiv_rename e.injective]

variable [Fintype I] [Fintype J]

theorem renamePP_twist (e : I ≃ J) (α : A → ℂ_[2]) (hα : ∀ a, ‖α a‖ ≤ 1) (t : I)
    (a : ℂ_[2]) (P : Pol 2 I) (i : I) (x : Space (Option A) I) :
    renamePP A e ((pp t α hα).twist a P i x) =
      (pp (e t) α hα).twist a (rename e P) (e i) (renamePP A e x) := by
  refine renameSpace_comm e ((pp_der_regular _ _ _ _).add ((pp_mul_regular _ _ _ _).smul a))
    ((pp_der_regular _ _ _ _).add ((pp_mul_regular _ _ _ _).smul a)) ?_ x
  intro f
  simp only [LinearMap.add_apply,LinearMap.smul_apply,pp_der_embed,pp_mul_embed,
    map_add,map_smul,renameSpace_embed,renamePoly_ppDer,renamePoly_ppMul,pderiv_rename e.injective]

open GD (unary regularBase polyInput)

private theorem unary_embed (a : ℂ_[2]) (P : Pol 2 I) (i : I) (f : Poly Unit I) :
    unary ((regularBase I).twist a P i) (embed _ _ f) =
      embed _ _ (fun _ => pderiv i (f ()) + a • (pderiv i P * f ())) := by
  funext j
  change (regularBase I).twist a P i (polyInput I (f ())) = polyInput I _
  rw [GD.Base.twist_apply,GD.regular_der,GD.regular_mul,map_add,map_smul]

theorem renameReg_twist (e : I ≃ J) (a : ℂ_[2]) (P : Pol 2 I) (i : I) (x : Dagger I) :
    renameReg e ((regularBase I).twist a P i x) =
      (regularBase J).twist a (rename e P) (e i) (renameReg e x) := by
  have hu : GD.AtRadius ((regularBase I).twist a P i) :=
    (GD.regularBase_der_radius i).add ((GD.regularBase_mul_radius _).smul a)
  have hv : GD.AtRadius ((regularBase J).twist a (rename e P) (e i)) :=
    (GD.regularBase_der_radius _).add ((GD.regularBase_mul_radius _).smul a)
  refine congrFun (renameSpace_comm e hu.regular hv.regular ?_ (fun _ => x)) ()
  intro f
  rw [unary_embed,renameSpace_embed,unary_embed]
  congr 1
  funext j
  simp only [renamePoly_apply,map_add,map_smul,map_mul,pderiv_rename e.injective]

end ChowlaAndTwinPrimeOverFqT.Pole.Gysin
end
end

/- GysinLocalized -/
section
namespace ChowlaAndTwinPrimeOverFqT.Pole.Gysin

noncomputable section
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine TgfqtLongProof.Polar.Forms
open Dwork Finset MvPolynomial Filter
open scoped Classical Topology

variable {A B C I J K : Type}

/-! The localized estimate before a change of order of the variables. -/
open scoped GD

namespace Poles

variable [Fintype A] (p : Poles A)

theorem isSimple : p.Simple := by
  intro x hx
  obtain ⟨P,k,z,r,c,hc,h⟩ := p.normalize x hx
  rw [← unitVec_eq] at h
  obtain ⟨u,hu⟩ := p.near_inv hc h
  exact ⟨P,k,z,u,hu⟩

theorem isConst : p.Const := by
  intro x hx
  rw [unitVec_eq]
  exact p.constants x hx

end Poles

variable [Fintype A] [Fintype I] [LinearOrder I]

def pivot {I : Type} : Option (Option (Option I)) ≃ Option (Option (Option I)) where
  toFun
    | none => some (some none)
    | some none => none
    | some (some none) => some none
    | some (some (some i)) => some (some (some i))
  invFun
    | none => some none
    | some none => some (some none)
    | some (some none) => none
    | some (some (some i)) => some (some (some i))
  left_inv x := by rcases x with (_|_|_|i) <;> rfl
  right_inv x := by rcases x with (_|_|_|i) <;> rfl

omit [Fintype I] [LinearOrder I] in
theorem pivot_some (j : GD.V I) :
    pivot (some j) = Option.map (Option.map some) j := by
  rcases j with (_|_|i) <;> rfl

set_option maxHeartbeats 1500000 in
theorem localized (α : A → ℂ_[2]) (hα : ∀ a, ‖α a‖ ≤ 1)
    (hsep : ∀ a b, a ≠ b → ‖α a - α b‖ = 1)
    {a : ℂ_[2]} (P Q : Pol 2 (Option I)) {n N : ℕ} (ha : ‖a‖ = (2:ℝ)⁻¹) (hP : Tame P 1 n)
    (hl : GD.Low (GD.rational (pp (some none) α hα) a P Q ∘ some))
    (hg : Generated α hα a P Q N) :
    let d := ((pp (some (some none)) α hα).twist a (GD.graph P Q)) ∘ pivot
    Bound d N ∧ Lower d := by
  intro d
  let p : Poles A := ⟨α,hα,hsep⟩
  have h1 : GD.Low (d ∘ some) := by
    have he : d ∘ some = (pp (some (some none)) α hα).twist a (GD.graph P Q) ∘
        Option.map (Option.map some) := by
      funext j
      simp only [d,Function.comp_apply,pivot_some]
    rw [he]
    exact GD.graph_low_rel α hα P Q ha hP hl
  have h2 : GD.Horizontal (d ∘ some) (d none) N := by
    have he : d ∘ some = (pp (some (some none)) α hα).twist a (GD.graph P Q) ∘
        Option.map (Option.map some) := by
      funext j
      simp only [d,Function.comp_apply,pivot_some]
    rw [he]
    exact GD.graph_horizontal α hα P Q ha hP
      (p.loc_horizontal a P Q p.isSimple p.isConst ha hP hg)
  have hc : ∀ i j x, d i (d j x) = d j (d i x) :=
    fun i j => (pp _ _ _).twist_comm _ _ (pivot i) (pivot j)
  exact ⟨GD.Cone.bound hc h1 h2,GD.Cone.lower hc h1⟩


end
end ChowlaAndTwinPrimeOverFqT.Pole.Gysin
end

/- GysinPhase -/
section
namespace ChowlaAndTwinPrimeOverFqT.Pole.Gysin

noncomputable section
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine TgfqtLongProof.Polar.Forms
open Dwork Finset MvPolynomial Filter
open scoped Classical Topology

variable {A B C I J K : Type}

/-! Putting the last coordinate of the affine arrangement first. -/
open scoped GD
open Principal

variable {n k N : ℕ}

theorem gamma_norm : ‖dworkGamma 2‖ = (2:ℝ)⁻¹ := by
  simpa using (norm_dworkGamma_pow (p:=2))

theorem tame_P (β u γ : Fin k → ℂ_[2]) (n : ℕ)
    (hβ : ∀ j, ‖β j‖ ≤ 1) (hu : ∀ j, ‖u j‖ ≤ 1) (hγ : ∀ j, γ j ≠ 0 → ‖γ j‖ = 1) :
    Tame (Top.P n β u γ) 1 k := by
  have hf (j : Fin k) : Tame (Top.form n β u j) 1 1 := by
    refine (Tame.const (hu j)).add (Tame.tsum _ _ zero_le_one ?_)
    intro i _
    have hb : ‖β j ^ i.val‖ ≤ 1 := by rw [norm_pow];exact pow_le_one₀ (norm_nonneg _) (hβ j)
    simpa only [zero_add,one_mul] using (Tame.const (n:=0) hb).mul (Tame.variable' i)
  refine Tame.tsum _ _ zero_le_one ?_
  intro j _
  have ht := Tame.prod (univ.erase j) (Top.form n β u) (fun _ => 1) (fun i _ => hf i)
  refine (ht.smul _).mono ?_ ?_
  · by_cases h : γ j = 0
    · simp [h]
    · rw [hγ _ h,mul_one]
  · simp

theorem graph_as_GD (n : ℕ) (β u γ : Fin k → ℂ_[2]) :
    Top.graph n β u γ = GD.graph (Top.P n β u γ) (Top.Q n β u) := by
  simp only [Top.graph,GD.graph,GD.ins,GD.Y,GD.rel,Top.lift,map_mul,map_sub,map_one,
    rename_X,rename_rename]
  rw [mul_comm (X (some none)) (rename _ (Top.Q n β u))]
  rfl

theorem first_lower (β u γ : Fin k → ℂ_[2])
    (hβ : ∀ j, ‖β j‖ ≤ 1) (hu : ∀ j, ‖u j‖ ≤ 1) (hγ : ∀ j, γ j ≠ 0 → ‖γ j‖ = 1) :
    Lower ((GD.regularBase (Top.V 1)).twist (dworkGamma 2) (Top.graph 1 β u γ)) := by
  rw [graph_as_GD]
  intro x hx h
  refine GD.graph_one _ _ gamma_norm (tame_P _ _ _ _ hβ hu hγ) x ?_ h
  intro S hS
  exact hx S (by simp [Top.V]; omega)

def shiftU (n : ℕ) (β u : Fin k → ℂ_[2]) (z : ℂ_[2]) (j : Fin k) :=
  u j + β j ^ n * z

def lastVar : GD.V (Option (Fin n)) ≃ Top.V (n+1) :=
  (finSuccEquivLast.symm.optionCongr).optionCongr

def lastEquiv : Option (Top.V n) ≃ Top.V (n+1) := pivot.trans lastVar

variable (A : RelD.Family n k N)

def phase : Pol 2 (Option (Top.V n)) := rename pivot.symm (GD.graph A.p A.q)

theorem rel_p_tame : Tame A.p 1 k := by
  refine Tame.tsum _ _ zero_le_one ?_
  intro j _
  have ht := Tame.prod (univ.erase j) A.L (fun _ => 1) (fun i _ => A.linear_tame i)
  refine (ht.smul _).mono ?_ ?_
  · by_cases h : A.γ j = 0
    · simp [h]
    · rw [A.normγ _ h,mul_one]
  · simp

theorem phase_tame : Tame (phase A) 1 (1+(1+k)) := by
  have hx {I : Type} {n : ℕ} {F : Pol 2 (Option I)} (hF : Tame F 1 n) :
      Tame (GD.Y * F) 1 (1+n) := by
    simpa only [one_mul,GD.Y] using (Tame.variable' none).mul hF
  have hr : Tame (GD.rel A.q) 1 (1+k) :=
    Tame.one.sub (hx (GD.tame_ins A.tame_q))
  have hg : Tame (GD.graph A.p A.q) 1 (1+(1+k)) :=
    ((GD.tame_ins (hx (GD.tame_ins (rel_p_tame A)))).mono le_rfl (by omega)).add
      (hx (GD.tame_ins hr))
  rw [phase,rename_eq_aeval]
  exact Tame.subst (L:=X ∘ pivot.symm) (fun i => Tame.variable' _) hg

theorem graph_image {m : ℕ} (v : Fin k → ℂ_[2])
    (Φ : Pol 2 (GD.V (Option (Fin n))) →ₐ[ℂ_[2]] Pol 2 (Top.V m))
    (hz : Φ (X none) = X none) (hy : Φ (X (some none)) = X (some none))
    (hL : ∀ j, Φ (GD.ins (GD.ins (A.L j))) = Top.lift (Top.form m A.β v j)) :
    Φ (GD.graph A.p A.q) = Top.graph m A.β v A.γ := by
  have hP : Φ (GD.ins (GD.ins A.p)) = Top.lift (Top.P m A.β v A.γ) := by
    simp only [RelD.Family.p,Top.P,map_sum,map_smul,map_prod,hL]
  have hQ : Φ (GD.ins (GD.ins A.q)) = Top.lift (Top.Q m A.β v) := by
    simp only [RelD.Family.q,Top.Q,map_prod,hL]
  rw [GD.graph,GD.rel,map_mul GD.ins,map_sub GD.ins,map_mul GD.ins,map_one,
    show GD.ins (GD.Y (I:=Option (Fin n))) = X (some none) from rename_X ..,
    GD.Y,map_add,map_mul,map_mul,hy,hP,hz,map_sub,map_one,map_mul,hQ,hy]
  rw [mul_comm (X (some none)) (Top.lift (Top.Q m A.β v))]
  rfl

theorem phase_last :
    rename lastEquiv (phase A) = Top.graph (n+1) A.β A.u A.γ := by
  rw [phase,rename_rename]
  have he : lastEquiv ∘ (pivot (I:=Fin n)).symm = (lastVar (n:=n)) := by
    funext i
    simp [lastEquiv]
  rw [he]
  refine graph_image A _ _ (by rw [rename_X]; rfl) (by rw [rename_X]; rfl) ?_
  intro j
  simp only [RelD.Family.L,RelD.eqn,Top.lift,Top.form,GD.ins,map_add,map_mul,map_sum,
    rename_C,rename_X,lastVar,Equiv.optionCongr_apply,Option.map_some,
    finSuccEquivLast_symm_some,finSuccEquivLast_symm_none]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_last,Fin.val_castSucc]
  ac_rfl

theorem phase_fibre (z : ℂ_[2]) :
    fibre z (phase A) = Top.graph n A.β (shiftU n A.β A.u z) A.γ := by
  change ((fibre z).comp (rename pivot.symm)) (GD.graph A.p A.q) = _
  refine graph_image A _ _ ?_ ?_ ?_
  · rw [AlgHom.comp_apply,rename_X,fibre_X]; rfl
  · rw [AlgHom.comp_apply,rename_X,fibre_X]; rfl
  · intro j
    simp only [AlgHom.comp_apply,RelD.Family.L,RelD.eqn,Top.lift,Top.form,GD.ins,
      map_add,map_mul,map_sum,rename_C,rename_X,fibre_C,fibre_X,shiftU]
    simp only [pivot,Equiv.coe_fn_symm_mk,subVar]


end
end ChowlaAndTwinPrimeOverFqT.Pole.Gysin
end

/- Gysin -/
section
namespace ChowlaAndTwinPrimeOverFqT.Pole.Gysin

noncomputable section
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine TgfqtLongProof.Polar.Forms
open Dwork Finset MvPolynomial Filter
open scoped Classical Topology

variable {A B C I J K : Type}

/-! Induction in the number of affine coordinates. -/
open scoped GD
open Principal

variable {n k N : ℕ} (A : RelD.Family n k N)

abbrev reg (n : ℕ) (β u γ : Fin k → ℂ_[2]) :=
  (GD.regularBase (Top.V n)).twist (dworkGamma 2) (Top.graph n β u γ)

theorem shift_bound (β u : Fin k → ℂ_[2]) (n : ℕ) {z : ℂ_[2]} (hz : ‖z‖ ≤ 1)
    (hβ : ∀ j, ‖β j‖ ≤ 1) (hu : ∀ j, ‖u j‖ ≤ 1) (j : Fin k) :
    ‖shiftU n β u z j‖ ≤ 1 := by
  refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le (hu j) ?_)
  rw [norm_mul,norm_pow]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (hβ j))).trans hz

theorem shift_sep (β u : Fin k → ℂ_[2]) (n : ℕ) (z : ℂ_[2])
    (hu : ∀ i j, i ≠ j → β i = β j → ‖u i - u j‖ = 1)
    (i j : Fin k) (hij : i ≠ j) (he : β i = β j) :
    ‖shiftU n β u z i - shiftU n β u z j‖ = 1 := by
  rw [shiftU,shiftU,he,add_sub_add_right_eq_sub,hu _ _ hij he]

variable {C : Type} [Fintype C] (α : C → ℂ_[2]) (hα : ∀ j, ‖α j‖ ≤ 1)

set_option maxHeartbeats 1000000 in
theorem localized_first (hsep : ∀ i j, i ≠ j → ‖α i - α j‖ = 1)
    {B : ℕ} (hg : A.Assembled α hα B) :
    let d := (pp none α hα).twist (dworkGamma 2) (phase A)
    Bound d B ∧ Lower d := by
  intro d
  obtain ⟨hb,hl⟩ := localized α hα hsep A.p A.q gamma_norm (rel_p_tame A) hg.1 hg.2
  let e := renamePP C (pivot (I:=Fin n)).symm
  let D := (pp (some (some none)) α hα).twist (dworkGamma 2) (GD.graph A.p A.q) ∘ pivot
  have he (i : Option (Top.V n)) (x : Space (Option C) (Option (Top.V n))) :
      e (D i x) = d i (e x) := by
    unfold D e
    rw [Function.comp_apply,renamePP_twist,Equiv.symm_apply_apply]
    rfl
  exact ⟨bound_reindex (Equiv.refl _) e (d:=d) he hb,lower_reindex (Equiv.refl _) e (d:=d) he hl⟩

set_option maxHeartbeats 1500000 in
theorem one_step (hsep : ∀ i j, i ≠ j → ‖α i - α j‖ = 1)
    {B : ℕ} (hg : A.Assembled α hα B)
    (hi : ∀ z : ℂ_[2], ‖z‖ ≤ 1 → Lower (reg n A.β (shiftU n A.β A.u z) A.γ)) :
    Bound (reg (n+1) A.β A.u A.γ) B ∧ Lower (reg (n+1) A.β A.u A.γ) := by
  have hf (b : C) : Lower ((GD.regularBase _).twist (dworkGamma 2) (fibre (α b) (phase A))) := by
    rw [phase_fibre]
    exact hi _ (hα b)
  obtain ⟨hb,hl⟩ := remove α (dworkGamma 2) (phase A) hα (phase_tame A) gamma_norm hf
    (localized_first A α hα hsep hg)
  have he (i : Option (Top.V n)) (x : Dagger (Option (Top.V n))) :
      renameReg lastEquiv (((GD.regularBase _).twist (dworkGamma 2) (phase A)) i x) =
      (reg (n+1) A.β A.u A.γ) (lastEquiv i) (renameReg lastEquiv x) := by
    rw [renameReg_twist,phase_last]
  exact ⟨bound_reindex lastEquiv (renameReg lastEquiv) he hb,
    lower_reindex lastEquiv (renameReg lastEquiv) he hl⟩

theorem induct (h : Applies) (D : ℕ) (hD : 2 ≤ D) (β u γ : Fin k → ℂ_[2])
    (hβ : ∀ j, ‖β j‖ ≤ 1) (hu : ∀ j, ‖u j‖ ≤ 1) (hγ : ∀ j, γ j ≠ 0 → ‖γ j‖ = 1)
    (hs : ∀ i j, β i ≠ β j → ‖β i - β j‖ = 1)
    (ht : ∀ i j, i ≠ j → β i = β j → ‖u i - u j‖ = 1)
    (hcount : D-1 ≤ ((univ.filter (fun j => γ j ≠ 0)).image β).card) :
    Bound (reg D β u γ) (lowerCount D k) ∧ Lower (reg D β u γ) := by
  induction D using Nat.strong_induction_on generalizing u with
  | ind D ih =>
    cases D with
    | zero => omega
    | succ n =>
      have hn : 1 ≤ n := by omega
      have hc : n ≤ ((univ.filter (fun j => γ j ≠ 0)).image β).card := hcount
      obtain ⟨N,A,hb,hu',hg,C,hC,α,hα,hsep,hg'⟩ := h n k hn β u γ hβ hu hγ hs ht hc
      have hr : ∀ z : ℂ_[2], ‖z‖ ≤ 1 → Lower (reg n β (shiftU n β u z) γ) := by
        intro z hz
        have hv := shift_bound β u n hz hβ hu
        by_cases hl : n = 1
        · subst n
          exact first_lower _ _ _ hβ hv hγ
        exact (ih n (by omega) (by omega) _ hv (shift_sep β u n z ht) (by omega)).2
      rw [← hb,← hu',← hg] at hr ⊢
      exact one_step A α hα hsep hg' hr

theorem low_estimate (h : Applies) : LowEstimate := by
  intro D k hD β u γ hβ hu hγ hs ht hc
  exact (induct h D hD β u γ hβ hu hγ hs ht hc).1


end
end ChowlaAndTwinPrimeOverFqT.Pole.Gysin
end
