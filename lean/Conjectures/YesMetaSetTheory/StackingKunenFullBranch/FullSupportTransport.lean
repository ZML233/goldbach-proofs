import Conjectures.YesMetaSetTheory.StackingKunenFullBranch.CriticalTrace
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ExtenderBase

/-! # Stacking Lemma 5.1 全长分支的内部限制图

原栈的载体也可以用作有界量词的参数。将同一张 π 的该行和
Claim 2 的内部限制图合用，在 N 中搬运以栈和栈像为界的公式。
-/

namespace YesMetaZFC.SetTheory.InnerModel.Stacking
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

structure Stacking_stack_map_d (K : M.Models KP) (κ lam A B j : M.Domain) : Prop where
  inject : M.IsSetInjectionFromTo (kp_pair_l K) j A B
  move : Rd_entry_d κ lam j
  delta : ∀ {n : Nat} {φ : Formula 1 n}, φ.IsDelta0 → φ.FreeClosed → ∀ ρ σ : Env M n,
    (∀ i, Rd_entry_d (ρ.bound i) (σ.bound i) j ∨ (ρ.bound i = A ∧ σ.bound i = B)) →
    (Formula.satisfies ρ φ ↔ Formula.satisfies σ φ)

theoremₛ stacking_kunen_stack_map_l (Z : M.Models ZF)
    {ω X Y c d R S π : M.Domain} (nx : Nonempty {x // M.mem x X})
    (ny : Nonempty {x // M.mem x Y}) (KX : (rt_model_l X nx).Models KP)
    (KN : (rt_model_l Y ny).Models KP) (sep : Sep_schema_d (rt_model_l Y ny)) (hw : M.IsOmega ω)
    (trX : M.TransitiveSet X) (trY : M.TransitiveSet Y)
    (src : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (dst : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y π)
    {κ lam A B : (rt_model_l Y ny).Domain}
    (κA : M.mem κ.val A.val) (shift : Rd_entry_d κ.val lam.val π) (above : M.mem κ.val lam.val)
    (image : Rd_entry_d A.val B.val π) (trA : M.TransitiveSet A.val)
    (fixed : ∀ i, M.mem i κ.val → Rd_entry_d i i π)
    (small : ∃ f : (rt_model_l X nx).Domain,
      (rt_model_l X nx).IsSetInjectionFromTo (kp_pair_l KX) f
        ⟨A.val, map.1.1.input_mem_of_pairMember image⟩ ⟨κ.val, map.1.1.input_mem_of_pairMember shift⟩) :
    ∃ j : (rt_model_l Y ny).Domain, Stacking_stack_map_d KN κ lam A B j ∧
      ∀ x y : (rt_model_l Y ny).Domain, Rd_entry_d x y j ↔ M.mem x.val A.val ∧ Rd_entry_d x.val y.val π := by
  let N := rt_model_l Y ny
  let I := kp_pair_l (ZF.modelsKP Z)
  obtain_dep ⟨_,j₀,jY,fn,rows⟩ := stacking_kunen_restriction_l Z hw trX trY src dst map ny nx KX KN sep
    (map.1.1.input_mem_of_pairMember shift) (map.1.1.input_mem_of_pairMember image)
    shift above image fixed trA small
  let j : N.Domain := ⟨j₀,jY⟩
  have read (x y : N.Domain) : Rd_entry_d x y j ↔ M.mem x.val A.val ∧ Rd_entry_d x.val y.val π :=
    (rt_entry_l trY ny Z.1 x y j).trans (rows x.val y.val)
  have native := (rt_fn_l trY ny Z.1 A B j).mpr fn
  refine ⟨j,⟨⟨fn0_function_l KN native, ?_⟩, (read κ lam).mpr ⟨κA, shift⟩, ?_⟩,read⟩
  · intro x y z xz yz
    exact Subtype.ext (map.1.2 x.val y.val z.val ((read x z).mp xz).2 ((read y z).mp yz).2)
  · intro n φ hd hc ρ σ par
    let α : Env M n := ⟨fun i => (ρ.bound i).val, fun i => (ρ.free i).val⟩
    let β : Env M n := ⟨fun i => (σ.bound i).val, fun i => (σ.free i).val⟩
    have edges i : Rd_entry_d (α.bound i) (β.bound i) π := by
      rcases par i with h | ⟨h, k⟩
      · exact ((read _ _).mp h).2
      · change Rd_entry_d (ρ.bound i).val (σ.bound i).val π
        rw [h, k]
        exact image
    exact (rt_model_delta_l trY ny hd ρ).trans
      ((smap_delta_l I Z hw trX trY src dst map φ hc hd α β edges).trans
        (rt_model_delta_l trY ny hd σ).symm)

variable (Z : M.Models ZF)

theoremₛ Stacking_stack_map_d.function_image_l {κ lam A B j f g : M.Domain}
    (map : Stacking_stack_map_d (ZF.modelsKP Z) κ lam A B j)
    (fg : Rd_entry_d f g j) (ff : Fn0_d κ A f) : Fn0_d lam B g := by
  let φ := fn0_m (.bound 0 : Term 3) (.bound 1) (.bound 2)
  let ρ (a b c : M.Domain) : Env M 3 := ⟨Fin.cases a (Fin.cases b (fun _ => c)), fun _ => a⟩
  have read a b c : Formula.satisfies (ρ a b c) φ ↔ Fn0_d a b c := fn0_sat_l Z.1 ..
  have transfer := map.delta (φ := φ) (fn0_delta_l ..) (fn0_m_freeClosed _ _ _ rfl rfl rfl)
    (ρ κ A f) (ρ lam B g)
    (Fin.cases (.inl map.move) (Fin.cases (.inr ⟨rfl, rfl⟩) (fun _ => .inl fg)))
  exact (read lam B g).mp (transfer.mp ((read κ A f).mpr ff))

/-- 在实际相对 Jensen 层上取得全长扩张所需的源有界分离与统一化。 -/
theoremₛ Stacking_stack_map_d.frame_l {κ lam A B j a E : M.Domain}
    (map : Stacking_stack_map_d (ZF.modelsKP Z) κ lam A B j)
    (oa : M.IsOrdinal a) (lev : Ja_value_d E a A) : Dj_frame_d (ZF.modelsKP Z) κ A lam B j := by
  have κA := map.inject.1.input_mem_of_pairMember map.move
  exact ⟨map.move, map.inject, (ja_value_closed_l (ZF.models_kpi_l Z) oa lev).1,
    fun hd hc ρ σ par => map.delta hd hc ρ σ (fun i => .inl (par i)),
    fun _ h => ja_separation_l Z oa lev h, fun φ ρ => ja_uniform_l Z oa lev κA κA φ ρ⟩

end YesMetaZFC.SetTheory.InnerModel.Stacking
