import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundlePassMaskBase
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundlePassCap
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleTopDDiv
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleFreeADual
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleTopDWeyl
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleFamilyDCubeOps
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleTopDMeek
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleFreeAReduce
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleGrDBridgeDefs
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleGysinOrderDefs

/- PassAssemble -/
section
noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD
open Finset Dwork TgfqtLongProof.Polar
open scoped Classical

variable {n K : ℕ}
open TgfqtLongProof.Polar.Forms TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine
open Gysin MvPolynomial

variable {N : ℕ}

namespace Family

variable (A : Family n K N)

theorem comparison_of_high
    (hd : ∀ j, ∀ x ∈ A.meekSpace j, A.differential x ∈ A.meekSpace j)
    (hp : ∃ H : A.FormEnd, TameMap H ∧
      (∀ x, A.low_poly (x - A.differential (H x) - H (A.differential x))) ∧
      (∀ x, A.low_poly x → H x = 0) ∧ ∀ d, ∀ x ∈ A.filtration d, H x ∈ A.filtration d) :
    Nonempty A.Comparison := by
  obtain ⟨H,hh,hl,hfix,hf⟩ := hp
  exact ⟨{
    coeffP := A.coeffP
    coeff_tame := A.coeffP_tame
    D := A.differential
    tame := A.differential_tame
    unpack_D := A.unpack_differential
    unpack_coeff := A.unpack_coeffP
    inj := A.unpack_inj
    inj_scalar := A.unpackScalar_inj
    form := A.change (Dagger (Var n))
    chain := A.chain A.differential A.differential_tame A.coeffP A.coeffP_tame
      A.unpack_differential A.unpack_coeffP
    top := A.change_top
    form_atom := A.toss_embed
    form_regular := A.component_regular
    meek := fun f hf => (A.meek_all _).mpr fun j => hd j f ((A.meek_all _).mp hf j)
    sq := A.differential_sq
    high_reduce := A.high_reduce A.differential A.differential_tame H hh hl
    detect := A.detect
    vertical := A.vertical_of_H A.differential A.differential_tame A.unpack_differential
      H hh hl hfix A.differential_filtration hf
    divided := A.divided }⟩

end Family

end ChowlaAndTwinPrimeOverFqT.Pole.RelD

end
end

/- RelDHom -/
section
/-!
A contraction on the principal parts. Split the residual form by normal
wedge and transverse contraction. The normal part has bounded poles by
right inversion. The complementary part is controlled by left inversion.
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

namespace Inverse

variable {A} {j : Fin K} {w : Fin n → ℂ_[2]} (h : A.Inverse j w)

def primitive : A.FormEnd := A.sweep h.operator * A.rotate (dn w)

theorem primitive_apply (x : A.FormsP) :
    h.primitive x = A.sweep h.operator (A.rotate (dn w) x) := rfl

theorem primitive_tame : TameMap h.primitive :=
  (A.sweep_tame h.operator_tame).mul (A.rotate_tame _)

theorem primitive_zero (x : A.FormsP) (hx : x ∈ A.meekSpace j) : h.primitive x = 0 := by
  have hc := A.formBound_rotate (dn w) ((A.meek_iff j x).mp hx).1
  rw [A.formBound_iff] at hc
  apply A.view_ext
  intro U
  rw [h.primitive_apply,A.component_sweep,map_zero,h.operator_zero _ (hc U)]

theorem cut_square (w : Fin n → ℂ_[2]) (x : A.FormsP) :
    A.rotate (dn w) (A.rotate (dn w) x) = 0 := by
  rw [← A.rotate_mul,dn_sq,A.rotate_zero]

theorem primitive_cut (x : A.FormsP) : A.rotate (dn w) (h.primitive x) = 0 := by
  rw [h.primitive_apply,A.rotate_sweep,cut_square,map_zero]

variable (hw : ∀ i, ‖w i‖ ≤ 1) (hj : A.slope j ⬝ᵥ w = 1)

include hw in
theorem primitive_tangent (i : Fin K) (hi : i ≠ j) (hwi : A.slope i ⬝ᵥ w = 0)
    (x : A.FormsP) (hx : x ∈ A.meekSpace i) : h.primitive x ∈ A.meekSpace i :=
  A.sweep_meek i (h.operator_control hw i hi hwi) _ (A.contract_meek i hwi x hx)

include hw in
theorem primitive_filtration (d : ℕ) (x : A.FormsP) (hx : x ∈ A.filtration d)
    (hv : (∀ i : Fin n, d / 2 ≤ i.val → w i = 0) ∨ x ∈ A.rankForms (d / 2 + 1)) :
    h.primitive x ∈ A.filtration d :=
  A.sweep_filtration _ (h.operator_rank hw) d _ (A.cut_filtration w d x hx hv)

include hw in
theorem cut_closed_diff (x : A.FormsP) (hx : A.rotate (dn w) x = 0) :
    A.rotate (dn w) (A.differential x) = A.sweep (A.derive w A.γ) x := by
  have hh := A.contract_diff w hw x
  rwa [hx,map_zero,zero_add] at hh

include hw hj in
theorem primitive_right (x : A.FormsP) :
    A.rotate (dn w) (x - A.differential (h.primitive x)) ∈ A.formBound j (A.limit j+1) := by
  rw [map_sub,cut_closed_diff hw _ (h.primitive_cut x),h.primitive_apply,A.formBound_iff]
  intro U
  rw [map_sub,A.component_sweep,A.component_sweep,← neg_sub]
  apply Submodule.neg_mem
  exact (A.control_iff j (A.limit j+1) _).mpr (h.operator_right hw hj _)

include hw in
theorem primitive_left (x : A.FormsP) (hx : A.rotate (dn w) x = 0) :
    x - h.primitive (A.differential x) ∈ A.formReg j := by
  rw [h.primitive_apply,cut_closed_diff hw x hx,formReg,A.formBound_iff]
  intro U
  rw [map_sub,A.component_sweep,A.component_sweep,← neg_sub]
  exact Submodule.neg_mem _ (h.operator_left _)

include hw hj in
theorem primitive_carry (hd : ∀ x ∈ A.meekSpace j, A.differential x ∈ A.meekSpace j)
    (x : A.FormsP) :
    x - A.differential (h.primitive x) - h.primitive (A.differential x) ∈ A.meekSpace j := by
  let r := x - A.differential (h.primitive x)
  let y := A.rotate (up (A.slope j)) (A.rotate (dn w) r)
  let z := A.rotate (dn w) (A.rotate (up (A.slope j)) r)
  have hr : y+z = r := (A.rotate_swap (A.slope j) w r).trans (by rw [hj,one_smul])
  have hy : y ∈ A.meekSpace j := A.raise_meek j (h.primitive_right hw hj x)
  have hz : A.rotate (dn w) z = 0 := cut_square w _
  have hD : A.differential r = A.differential x := by
    dsimp only [r]
    rw [map_sub,A.differential_sq,sub_zero]
  have he : h.primitive (A.differential x) = h.primitive (A.differential z) := by
    rw [← hD,← hr,map_add,map_add,h.primitive_zero _ (hd _ hy),zero_add]
  change r - h.primitive (A.differential x) ∈ _
  rw [he,← hr,add_sub_assoc]
  exact Submodule.add_mem _ hy (A.reg_meek j (h.primitive_left hw z hz))

end Inverse

end Family

end ChowlaAndTwinPrimeOverFqT.Pole.RelD
end
end

/- RelDHigh -/
section
/-!
Simultaneous normal-pole reduction. On every nonempty collection of
divisors the transverse primitive gives a contraction modulo the sum of
the permitted-order spaces. The input projection ensures the primitive
vanishes on that sum and respects every horizontal cut. Passing through
the finite cube gives a single tame homotopy into the intersection.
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

theorem exclude_invalid (S : Finset (Fin K)) (h : ¬admissible n A.β S)
    (x : A.FormsP) : A.exclude S x = 0 := by
  funext ⟨s,a,T⟩
  apply coeff_ext_zero
  intro u
  by_contra hu
  have hs := A.exclude_support S x s a T u hu
  exact h ⟨(card_le_card hs).trans s.property.1,s.property.2.mono hs⟩

theorem exclude_rank (S : Finset (Fin K)) (x : A.FormsP) (r : ℕ) (hr : r ≤ S.card) :
    A.exclude S x ∈ A.rankForms r :=
  (A.rankForms_iff r _).mpr fun s a T u hu =>
    hr.trans (card_le_card (A.exclude_support S x s a T u hu))

theorem block_primitive
    (hd : ∀ j, ∀ x ∈ A.meekSpace j, A.differential x ∈ A.meekSpace j)
    (S : Finset (Fin K)) (hS : S.Nonempty) :
    ∃ H : A.FormEnd, TameMap H ∧
      (∀ x, x - A.differential (H x) - H (A.differential x) ∈ ⨆ j ∈ S, A.meekSpace j) ∧
      (∀ j ∈ S, ∀ x ∈ A.meekSpace j, H x = 0) ∧
      (∀ r, ∀ x ∈ A.filtration r, H x ∈ A.filtration r) := by
  by_cases hs : admissible n A.β S
  swap
  · refine ⟨0,TameMap.zero,?_,fun _ _ _ _ => rfl,fun _ _ _ => Submodule.zero_mem _⟩
    intro x
    have h := A.exclude_difference S x
    rw [A.exclude_invalid S hs,sub_zero] at h
    simpa using h
  obtain ⟨j,hj⟩ := hS
  let s : A.FaceT := ⟨S,hs⟩
  obtain ⟨w,hw,ht,h1,h0⟩ := A.transverse_direction s j hj
  obtain ⟨h⟩ := A.inverse j w hw h1
  let H := h.primitive * A.exclude S
  refine ⟨H,h.primitive_tame.mul (A.exclude_tame S),?_,?_,?_⟩
  · let V := Cube.block A.meekSpace S
    have hD : ∀ y ∈ V, A.differential y ∈ V := Cube.on_block
      (fun i hi x hx => Cube.into_block hi (hd i x hx))
    have hP : ∀ y ∈ V, h.primitive y ∈ V := by
      refine Cube.on_block ?_
      intro i hi y hy
      by_cases hij : i = j
      · subst i
        rw [h.primitive_zero y hy]
        exact Submodule.zero_mem _
      exact Cube.into_block hi (h.primitive_tangent hw i hij (h0 i hi hij) y hy)
    have he (x : A.FormsP) : h.primitive x - H x ∈ V := by
      change h.primitive x - h.primitive (A.exclude S x) ∈ _
      rw [← map_sub]
      exact hP _ (A.exclude_difference S x)
    intro x
    have hy : x - A.differential (h.primitive x) - h.primitive (A.differential x) ∈ V :=
      Cube.into_block hj (h.primitive_carry hw h1 (hd j) x)
    have hz := V.add_mem (V.add_mem hy (hD _ (he x))) (he (A.differential x))
    rw [map_sub] at hz
    change _ ∈ V
    convert hz using 1
    abel
  · intro i hi x hx
    rw [show H x = h.primitive (A.exclude S x) by rfl,A.exclude_zero S i hi x hx,map_zero]
  intro d x hx
  refine h.primitive_filtration hw d _ (A.exclude_filtration S d x hx) ?_
  by_cases he : S.card ≤ d / 2
  · exact Or.inl fun i hi => ht i (he.trans hi)
  exact Or.inr (A.exclude_rank S x _ (Nat.lt_of_not_ge he))

theorem high (hd : ∀ j, ∀ x ∈ A.meekSpace j, A.differential x ∈ A.meekSpace j) :
    ∃ H : A.FormEnd, TameMap H ∧
      (∀ x, A.low_poly (x - A.differential (H x) - H (A.differential x))) ∧
      (∀ x, A.low_poly x → H x = 0) ∧ ∀ d, ∀ x ∈ A.filtration d, H x ∈ A.filtration d := by
  obtain ⟨H,hH,he,h0,hf⟩ := cube A.differential A.meekSpace A.filtration
    A.differential_tame A.differential_sq hd A.differential_filtration A.meek_projector
    (A.block_primitive hd)
  exact ⟨H,hH,fun x => (A.meek_all _).mpr (he x),fun x hx => h0 x ((A.meek_all x).mp hx),hf⟩

end Family

end ChowlaAndTwinPrimeOverFqT.Pole.RelD
end
end

/- PassComparison -/
section
noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD
open Finset Dwork TgfqtLongProof.Polar
open scoped Classical

variable {n K : ℕ}
open TgfqtLongProof.Polar.Forms TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine
open Gysin MvPolynomial

variable {N : ℕ}

namespace Family

variable (A : Family n K N)

/-- The p-adic comparison for an arbitrary dimension and finite pole family. -/
theorem comparison : Nonempty A.Comparison :=
  A.comparison_of_high A.differential_meek (A.high A.differential_meek)

end Family

end ChowlaAndTwinPrimeOverFqT.Pole.RelD

end
end

/- PassEstimate -/
section
noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole
open Finset Dwork MvPolynomial Gysin
open TgfqtLongProof.Polar.Forms TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine
open scoped Classical

variable {N : ℕ} {A I : Type} [Fintype I]

/-- Uniform lower-degree estimate, allowing the positions of both terms to vary. -/
theorem uniform_low : LowEstimate :=
  Gysin.low_estimate (Gysin.applies_of_comparison
    (@RelD.Family.comparison) (@RelD.Family.free_reduce) (@RelD.Family.assemble))

end ChowlaAndTwinPrimeOverFqT.Pole

end
end
