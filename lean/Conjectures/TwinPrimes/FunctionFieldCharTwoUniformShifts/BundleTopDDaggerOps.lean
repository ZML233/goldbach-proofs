import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleGrDDefs
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleGysinTameDefs

/- TopDDaggerOps -/
section
/-! Coordinate operators on overconvergent series, and their polynomials. -/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.GD

open TgfqtLongProof EvalSum EvalSum.Affine EvalSum.Action EvalSum.Narrow
open Dwork Finset MvPolynomial
open scoped Classical

variable {I : Type} [Fintype I]

def polyInput (I : Type) [Fintype I] : Pol I →ₗ[K] Dagger I where
  toFun f := Gysin.embed Unit I (fun _ => f) ()
  map_add' _ _ := rfl
  map_smul' c f := by
    apply Subtype.ext
    funext u
    exact coeff_smul _ _ _

lemma polyInput_at (f : Pol I) (u : Index I) :
    (polyInput I f).val u = f.coeff (Polar.Forms.expn u) := rfl

lemma polyInput_mono (r : Radius) (u : Index I) (c : K) :
    polyInput I (monomial (Polar.Forms.expn u) c) = c • toDag (basic 2 r u) := by
  apply Subtype.ext
  funext v
  change (polyInput I _).val v = c * basic 2 r u v
  rw [polyInput_at,coeff_monomial]
  by_cases h : u=v
  · simp [h,basic]
  simp [basic,Polar.Forms.expn_inj.eq_iff,h,Ne.symm h]

lemma polyInput_multi (r : Radius) (u : Index I) :
    polyInput I (Polar.Forms.multi X u) = toDag (basic 2 r u) := by
  rw [Polar.Forms.multi_X,polyInput_mono r,one_smul]

def unary (D : Module.End K (Dagger I)) : Module.End K (Gysin.Space Unit I) :=
  LinearMap.pi (fun _ => D.comp (LinearMap.proj ()))

/-- A coordinate operator preserving each individual radius. -/
def AtRadius (D : Module.End K (Dagger I)) : Prop :=
  ∀ r : Radius, ∃ M : Op 2 I r, ∀ x, toDag (M x) = D (toDag x)

namespace AtRadius

variable {F G : Module.End K (Dagger I)}

lemma regular (h : AtRadius F) : Gysin.Regular (unary F) := by
  intro r
  obtain ⟨M,hM⟩ := h r
  exact ⟨r,ContinuousLinearMap.pi (fun _ => M.comp (ContinuousLinearMap.proj ())),
    fun x => funext fun _ => hM (x ())⟩

lemma ext (hF : AtRadius F) (hG : AtRadius G)
    (h : ∀ P : Pol I, F (polyInput I P) = G (polyInput I P)) : F = G := by
  apply LinearMap.ext
  intro x
  obtain ⟨r,x,rfl⟩ := toDag_exists x
  obtain ⟨A,hA⟩ := hF r
  obtain ⟨B,hB⟩ := hG r
  have hab : A=B := by
    apply on_basis
    intro u
    change A (basic 2 r u) = B (basic 2 r u)
    apply toDag_injective
    rw [hA,hB,← polyInput_multi,h]
  rw [← hA,← hB,hab]

lemma zero : AtRadius (0 : Module.End K (Dagger I)) :=
  fun _ => ⟨0,fun x => by simp⟩

lemma one : AtRadius (1 : Module.End K (Dagger I)) :=
  fun _ => ⟨1,fun _ => rfl⟩

lemma add (hF : AtRadius F) (hG : AtRadius G) : AtRadius (F+G) := by
  intro r
  obtain ⟨A,hA⟩ := hF r
  obtain ⟨B,hB⟩ := hG r
  exact ⟨A+B,fun x => by simp only [add_apply,map_add,hA,hB,LinearMap.add_apply]⟩

lemma smul (c : K) (hF : AtRadius F) : AtRadius (c • F) := by
  intro r
  obtain ⟨A,hA⟩ := hF r
  exact ⟨c • A,fun x => by simp only [smul_apply,map_smul,hA,LinearMap.smul_apply]⟩

lemma mul (hF : AtRadius F) (hG : AtRadius G) : AtRadius (F*G) := by
  intro r
  obtain ⟨A,hA⟩ := hF r
  obtain ⟨B,hB⟩ := hG r
  exact ⟨A*B,fun x => by rw [mul_apply_eq_comp,hA,hB,mul_apply_eq_comp]⟩

lemma sum {J : Type} (s : Finset J) (D : J → Module.End K (Dagger I))
    (h : ∀ j, AtRadius (D j)) : AtRadius (∑ j ∈ s, D j) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact zero
  | insert j s hj ih => rw [sum_insert hj]; exact (h j).add ih

lemma of_nat (D : ∀ r : Radius, Op 2 I r) (hD : naturalOp D) : AtRadius (dagOp D hD) :=
  fun r => ⟨D r, fun x => (dagOp_toDag D hD x).symm⟩

end AtRadius

lemma shift_natural (u : Index I) : naturalOp (fun r => mov 2 r u) :=
  fun _ _ h => move_nat h u

def shiftOp (u : Index I) : Module.End K (Dagger I) :=
  dagOp (fun r => mov 2 r u) (shift_natural u)

lemma der_natural (i : I) : naturalOp (fun r => down 2 r i * E 2 r i) := by
  intro l r h
  apply on_basis
  intro u
  change down 2 l i (E 2 l i (includeMap 2 I h (basic 2 r u))) =
    includeMap 2 I h (down 2 r i (E 2 r i (basic 2 r u)))
  rw [inc_basic,E_basic,E_basic,map_smul,map_smul,map_smul,down_basis,down_basis,inc_basic]

def derOp (i : I) : Module.End K (Dagger I) :=
  dagOp (fun r => down 2 r i * E 2 r i) (der_natural i)

lemma shiftOp_radius (u : Index I) : AtRadius (shiftOp u) := AtRadius.of_nat _ _
lemma derOp_radius (i : I) : AtRadius (derOp i) := AtRadius.of_nat _ _

lemma expn_sub_coord (u : Index I) (i : I) :
    Polar.Forms.expn u - Finsupp.single i 1 = Polar.Forms.expn (u - coord i) := by
  ext j
  simp only [Finsupp.tsub_apply,Polar.Forms.expn_at,Finsupp.single_apply,Pi.sub_apply,coord]
  rw [show (i=j) ↔ j=i from eq_comm]

lemma expn_fn (u : I →₀ ℕ) : Polar.Forms.expn (⇑u) = u :=
  Finsupp.equivFunOnFinite.symm_apply_apply u

lemma polyInput_finsupp (r : Radius) (u : I →₀ ℕ) (c : K) :
    polyInput I (monomial u c) = c • toDag (basic 2 r u) := by
  simpa only [expn_fn] using polyInput_mono r (⇑u) c

lemma shiftOp_input (u : Index I) (f : Pol I) :
    shiftOp u (polyInput I f) = polyInput I (Polar.Forms.multi X u * f) := by
  induction f using MvPolynomial.induction_on' with
  | add f g hf hg => rw [map_add,map_add,hf,hg,mul_add,map_add]
  | monomial m c =>
    let r : Radius := ⟨2, by norm_num⟩
    rw [Polar.Forms.multi_X,monomial_mul_monomial,one_mul,polyInput_finsupp r,
      polyInput_finsupp r,map_smul,shiftOp,dagOp_toDag,mov_basic]
    have he : ⇑m + u = (⇑(Polar.Forms.expn u + m) : Index I) := add_comm (⇑m) u
    rw [he]

lemma derOp_input (i : I) (f : Pol I) :
    derOp i (polyInput I f) = polyInput I (pderiv i f) := by
  induction f using MvPolynomial.induction_on' with
  | add f g hf hg => rw [map_add,map_add,hf,hg,map_add,map_add]
  | monomial m c =>
    let r : Radius := ⟨2, by norm_num⟩
    rw [pderiv_monomial,polyInput_finsupp r,map_smul,derOp,dagOp_toDag,
      mul_apply_eq_comp,E_basic,map_smul,down_basis,map_smul,smul_smul]
    have h : m - Finsupp.single i 1 = Polar.Forms.expn (⇑m - coord i) := by
      rw [← expn_sub_coord,expn_fn]
    rw [h,polyInput_mono r]

end ChowlaAndTwinPrimeOverFqT.Pole.GD
end
end

/- TopDDaggerBase -/
section
/-! The polynomial action and flat connection on overconvergent coefficients. -/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.GD

open TgfqtLongProof EvalSum EvalSum.Affine EvalSum.Action EvalSum.Narrow
open Dwork Finset MvPolynomial
open scoped Classical

variable {I : Type} [Fintype I]

def mulOp (P : Pol I) : Module.End K (Dagger I) :=
  ∑ m ∈ P.support, P.coeff m • shiftOp (⇑m)

lemma mulOp_radius (P : Pol I) : AtRadius (mulOp P) :=
  AtRadius.sum _ _ (fun m => (shiftOp_radius (⇑m)).smul _)

lemma mulOp_input (P f : Pol I) :
    mulOp P (polyInput I f) = polyInput I (P*f) := by
  have h : P = ∑ m ∈ P.support, P.coeff m • Polar.Forms.multi X (⇑m) := by
    simpa using (Polar.Forms.sub_as_sum X P)
  conv_rhs => rw [h,sum_mul,map_sum]
  simp only [mulOp,LinearMap.sum_apply,LinearMap.smul_apply,shiftOp_input,
    smul_mul_assoc,map_smul]

def mulAlg (I : Type) [Fintype I] : Pol I →ₐ[K] Module.End K (Dagger I) where
  toFun := mulOp
  map_zero' := by
    apply AtRadius.ext (mulOp_radius _) AtRadius.zero
    intro f
    rw [mulOp_input,zero_mul,map_zero,LinearMap.zero_apply]
  map_one' := by
    apply AtRadius.ext (mulOp_radius _) AtRadius.one
    intro f
    rw [mulOp_input,one_mul]
    rfl
  map_add' P Q := by
    apply AtRadius.ext (mulOp_radius _) ((mulOp_radius P).add (mulOp_radius Q))
    intro f
    rw [LinearMap.add_apply,mulOp_input,mulOp_input,mulOp_input,add_mul,map_add]
  map_mul' P Q := by
    apply AtRadius.ext (mulOp_radius _) ((mulOp_radius P).mul (mulOp_radius Q))
    intro f
    rw [mul_apply_eq_comp,mulOp_input,mulOp_input,mulOp_input,mul_assoc]
  commutes' c := by
    change mulOp (C c : Pol I) = c • (1 : Module.End K (Dagger I))
    apply AtRadius.ext (mulOp_radius _) (AtRadius.one.smul c)
    intro f
    rw [mulOp_input,C_mul',map_smul,LinearMap.smul_apply]
    rfl

def regularBase (I : Type) [Fintype I] : Base I (Dagger I) where
  mul := mulAlg I
  der := derOp
  leibniz i P x := by
    have h : derOp i * mulOp P = mulOp (pderiv i P) + mulOp P * derOp i := by
      apply AtRadius.ext ((derOp_radius i).mul (mulOp_radius P))
        ((mulOp_radius _).add ((mulOp_radius P).mul (derOp_radius i)))
      intro f
      rw [mul_apply_eq_comp,LinearMap.add_apply,mul_apply_eq_comp,mulOp_input,
        derOp_input,derOp_input,mulOp_input,mulOp_input,pderiv_mul,map_add]
    exact DFunLike.congr_fun h x
  comm i j x := by
    have h : derOp i * derOp j = derOp j * derOp i := by
      apply AtRadius.ext ((derOp_radius i).mul (derOp_radius j))
        ((derOp_radius j).mul (derOp_radius i))
      intro f
      rw [mul_apply_eq_comp,mul_apply_eq_comp,derOp_input,derOp_input,
        derOp_input,derOp_input,pderiv_comm]
    exact DFunLike.congr_fun h x

@[simp] theorem regular_mul (f g : Pol I) :
    (regularBase I).mul f (polyInput I g) = polyInput I (f*g) := mulOp_input f g

@[simp] theorem regular_der (i : I) (f : Pol I) :
    (regularBase I).der i (polyInput I f) = polyInput I (pderiv i f) := derOp_input i f

theorem regularBase_mul_radius (P : Pol I) : AtRadius ((regularBase I).mul P) :=
  mulOp_radius P

theorem regularBase_der_radius (i : I) : AtRadius ((regularBase I).der i) :=
  derOp_radius i

theorem regularBase_mul_regular (P : Pol I) :
    Gysin.Regular (unary ((regularBase I).mul P)) :=
  (regularBase_mul_radius P).regular

theorem regularBase_der_regular (i : I) :
    Gysin.Regular (unary ((regularBase I).der i)) :=
  (regularBase_der_radius i).regular

theorem regular_mono (u : Index I) (a : K) :
    (regularBase I).mul (monomial (Polar.Forms.expn u) a) = a • shiftOp u := by
  apply AtRadius.ext (regularBase_mul_radius _) ((shiftOp_radius u).smul a)
  intro f
  rw [regular_mul,LinearMap.smul_apply,shiftOp_input,← map_smul,← smul_mul_assoc,
    Polar.Forms.multi_X,smul_monomial,smul_eq_mul,mul_one]

end ChowlaAndTwinPrimeOverFqT.Pole.GD
end
end

/- TopDDaggerDiff -/
section
/-! The differential used for the Frobenius trace is the exterior
differential twisted by the chosen polynomial lift. -/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.GD

open TgfqtLongProof EvalSum EvalSum.Affine EvalSum.Action EvalSum.Narrow
open Dwork Finset MvPolynomial
open scoped Classical

variable {I : Type} [Fintype I]

variable {J : Type} [Fintype J] (b : J → K) (W : J → Index I)

def tagged : Pol I := ∑ j, monomial (Finsupp.equivFunOnFinite.symm (W j)) (b j)

lemma move_down (r : Radius) (u : Index I) (i : I) (h : u i ≠ 0) :
    down 2 r i * mov 2 r u = mov 2 r (u-coord i) := by
  have hu : mov 2 r u = mov 2 r (coord i) * mov 2 r (u-coord i) := by
    rw [← mov_add,add_tsub_cancel_of_le (coord_le i h)]
  rw [hu,← mul_assoc,down_mov,one_mul]

lemma regular_point {r : Radius} (x : TSeries 2 I r) (a : K) (u : Index I) (i : I) :
    toDag ((down 2 r i * ((u i : K) • point r a u)) x) =
    dworkGamma 2 • (regularBase I).mul
      (pderiv i (monomial (Polar.Forms.expn u) a)) (toDag x) := by
  rw [pderiv_monomial,expn_sub_coord,Polar.Forms.expn_at,regular_mono,
    LinearMap.smul_apply,shiftOp,dagOp_toDag]
  by_cases h : u i = 0
  · simp [h]
  rw [point,mul_smul_comm,mul_smul_comm,move_down r u i h,smul_apply,smul_apply,
    map_smul,map_smul,smul_smul,smul_smul]
  congr 1
  ring

lemma regular_simple {r : Radius} (x : TSeries 2 I r) (i : I) :
    toDag (Action.simple r ∅ b W i x) =
      (regularBase I).twist (dworkGamma 2) (tagged b W) i (toDag x) := by
  have hd : (regularBase I).der i (toDag x) = toDag ((down 2 r i * E 2 r i) x) :=
    dagOp_toDag _ (der_natural i) _
  have hs : shiftE 2 r (∅ : Finset I) i = E 2 r i := by simp [shiftE,half]
  rw [Action.simple,ite_eq_right (notMem_empty _),plain,hs,mul_add,mul_sum,add_apply,
    map_add,Base.twist_apply,hd,tagged,map_sum,map_sum,LinearMap.sum_apply,Finset.smul_sum]
  congr 1
  rw [sum_apply,map_sum]
  exact sum_congr rfl fun j _ => regular_point x (b j) (W j) i

lemma regular_chain [dec : DecidableEq I] (c : Finset I → I → K) (U S : Finset I) (x : Dagger I) :
    dagChain b W c U S x = ∑ i, if i ∉ S ∧ U = insert i S then
      c S i • (regularBase I).twist (dworkGamma 2) (tagged b W) i x else 0 := by
  rw [Subsingleton.elim dec (fun i j => Classical.propDecidable (i = j) : DecidableEq I)]
  obtain ⟨r,x,rfl⟩ := toDag_exists x
  rw [dagChain_toDag,chainMap,sum_apply,map_sum]
  refine sum_congr rfl fun i _ => ?_
  split
  · rw [smul_apply,map_smul,regular_simple]
  · simp

omit [Fintype I] in
lemma insert_cond [DecidableEq I] (S U : Finset I) (i : I) :
    (i ∉ S ∧ U = insert i S) ↔ (S = U.erase i ∧ i ∈ U) := by
  constructor
  · rintro ⟨hi,rfl⟩
    simp [hi]
  · rintro ⟨rfl,hi⟩
    simp [insert_erase hi]

variable [LinearOrder I]

theorem dagDiff_eq :
    dagDiff b W (Polar.sgn 2) =
      Polar.Forms.exterior ((regularBase I).twist (dworkGamma 2) (tagged b W)) := by
  apply LinearMap.ext
  intro x
  funext U
  rw [dagDiff_apply,Polar.Forms.exterior,LinearMap.sum_apply,Finset.sum_apply]
  simp only [regular_chain]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single (U.erase i)]
  · rw [Polar.sgn_erase]
    change _ = if i ∈ U then _ else 0
    split
    next h => rw [ite_eq_left ((insert_cond _ U i).mp h).2]
    next h => rw [ite_eq_right (fun hi => h ((insert_cond _ U i).mpr ⟨rfl,hi⟩))]
  · intro S _ hn
    exact ite_eq_right (fun h => hn ((insert_cond S U i).mp h).1)
  · simp

theorem dagDiff_square (x : DaggerForm I) :
    dagDiff b W (Polar.sgn 2) (dagDiff b W (Polar.sgn 2) x) = 0 := by
  rw [dagDiff_eq,Polar.Forms.expand_simple (p:=2) x,map_sum,map_sum]
  exact sum_eq_zero fun S _ => Polar.Forms.exterior_twice _
    ((regularBase I).twist_comm (dworkGamma 2) (tagged b W)) _ _

end ChowlaAndTwinPrimeOverFqT.Pole.GD
end
end

/- TopDDagger -/
section
/-! Transfer of the finite polynomial spanning bound to the high summand
of the affine dagger complex. -/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.GD

open TgfqtLongProof EvalSum EvalSum.Affine EvalSum.Action EvalSum.Narrow
open Dwork Finset MvPolynomial
open scoped Classical

variable {I : Type} [Fintype I]

lemma polyInput_of_finite (x : Dagger I) (hx : (Function.support x.val).Finite) :
    ∃ f : Pol I, polyInput I f = x := by
  refine ⟨∑ u ∈ hx.toFinset, monomial (Polar.Forms.expn u) (x.val u), ?_⟩
  apply Subtype.ext
  funext v
  rw [polyInput_at,coeff_sum,sum_eq_single v]
  · rw [coeff_monomial,ite_eq_left rfl]
  · intro u _ h
    rw [coeff_monomial,ite_eq_right (fun he => h (Polar.Forms.expn_inj he))]
  · intro h
    have hz : x.val v = 0 := by
      by_contra hn
      exact h (hx.mem_toFinset.mpr hn)
    rw [hz,map_zero]
    rfl

variable [LinearOrder I]

def capInput (I : Type) [Fintype I] [LinearOrder I] : Pol I →ₗ[K] DaggerForm I :=
  (Polar.Forms.simple (p:=2) (Pi.single univ 1)).comp (polyInput I)

lemma high_cap (x : DaggerForm I) (hx : x ∈ high I) :
    ∃ f : Pol I, capInput I f = x := by
  obtain ⟨f,hf⟩ := polyInput_of_finite (x univ) hx.2
  refine ⟨f,?_⟩
  funext S
  rw [capInput,LinearMap.comp_apply,Polar.Forms.simple_single,hf]
  by_cases h : S=univ
  · simp [h]
  rw [ite_eq_right h,hx.1 S h]

def belowCap (i : I) (f : Pol I) : DaggerForm I :=
  Polar.Forms.simple (Pi.single (univ.erase i) (1 : K))
    (Polar.sgn 2 (univ.erase i) i • polyInput I f)

lemma belowCap_diff (a : K) (F : Pol I) (i : I) (f : Pol I) :
    Polar.Forms.exterior ((regularBase I).twist a F) (belowCap i f) =
      capInput I (pderiv i f + C a * pderiv i F * f) := by
  rw [belowCap,Polar.Forms.exterior_simple,sum_eq_single i]
  · rw [Polar.wedge_single,ite_eq_right (notMem_erase _ _),insert_erase (mem_univ _),
      Polar.Forms.simple_smul,map_smul,map_smul,smul_smul,Polar.sgn_self,one_smul,
      Base.twist_apply,regular_der,regular_mul,capInput,LinearMap.comp_apply,
      C_mul',smul_mul_assoc]
    simp only [map_add,map_smul]
  · intro j _ h
    rw [Polar.wedge_single,ite_eq_left (mem_erase.mpr ⟨h,mem_univ _⟩),
      Polar.Forms.simple_zero]
  · simp

variable {D N : ℕ} [LinearOrder (Top.V D)]

lemma high_bound {a : K} {F : Top.W D} (h : Top.Spans a F N) :
    CohBound (Polar.Forms.exterior ((regularBase (Top.V D)).twist a F))
      (high (Top.V D)) N := by
  obtain ⟨s,hs,hsp⟩ := h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥s ≤ Fintype.card (Fin N) by simpa using hs)
  let A : Fin N → DaggerForm (Top.V D) :=
    Function.extend e (fun f => capInput (Top.V D) f.val) 0
  refine ⟨A,?_⟩
  intro x hx _
  obtain ⟨f,rfl⟩ := high_cap x hx
  obtain ⟨c,g,hg⟩ := hsp f
  refine ⟨∑ i, belowCap i (g i),?_⟩
  rw [hg,map_add,map_sum,map_sum,map_sum]
  simp only [belowCap_diff,Top.twist,add_sub_cancel_right]
  apply Submodule.sum_mem
  intro p hp
  rw [map_smul]
  apply Submodule.smul_mem
  apply Submodule.subset_span
  exact ⟨e ⟨p,hp⟩,e.injective.extend_apply (fun f => capInput (Top.V D) f.val) 0 ⟨p,hp⟩⟩

theorem top_bound {J : Type} [Fintype J] (b : J → K) (W : J → Index (Top.V D))
    {k : ℕ} {β u γ : Fin k → K} (he : tagged b W = Top.graph D β u γ)
    (h : Top.Spans (dworkGamma 2) (Top.graph D β u γ) N) :
    CohBound (dagDiff b W (Polar.sgn 2)) (high (Top.V D)) N := by
  rw [dagDiff_eq,he]
  exact high_bound h

end ChowlaAndTwinPrimeOverFqT.Pole.GD
end
end
