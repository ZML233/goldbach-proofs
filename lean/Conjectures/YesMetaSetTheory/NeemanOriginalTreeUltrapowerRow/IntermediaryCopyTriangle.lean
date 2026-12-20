import Conjectures.YesMetaSetTheory.NeemanOriginalTreeUltrapowerRow.IntermediaryCopyValues

/-! # Neeman §4.2 中后继复制图的复合

原商的代表覆盖和中间两次代表搬运给出三条实际后继箭头的逐点关系。
复合图与给定直达箭头相同，即使两次坍塌使用不同常值支撑。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 指定两次支撑和代表的复合，在传递超幂上给出同一个直达复制图。 -/
theoremₛ ep_intermediary_copy_triangle_l
    {ω κ L X R F J O T₀ A p T V q C W P Q N g q₁ g₁ q₂ g₂
      c d e π₀ π₁ π₂ σ₀ σ₁ σ₂ k₀ k₁ k₂}
    (family : Em_source_d ω κ L X F)
    (system : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X R F J O T₀ A p T V)
    (limit : Di_limit_d A p T V q C W) (collapse : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) g C P)
    (left : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d P Q k₀) (right : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω d e Q N k₁)
    (direct : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c e P N k₂)
    (composeReps : It_comp_d π₀ π₁ π₂) (composeSupports : It_comp_d σ₀ σ₁ σ₂)
    (liftLeft : ∀ a f x, Ep_value_d q g a f x →
      ∃ b h y, Rd_entry_d a b σ₀ ∧ Rd_entry_d f h π₀ ∧ Ep_value_d q₁ g₁ b h y)
    (liftRight : ∀ b h y, Ep_value_d q₁ g₁ b h y →
      ∃ c j z, Rd_entry_d b c σ₁ ∧ Rd_entry_d h j π₁ ∧ Ep_value_d q₂ g₂ c j z)
    (leftValue : ∀ a b f h x y, Rd_entry_d a b σ₀ → Rd_entry_d f h π₀ →
      Ep_value_d q g a f x → Ep_value_d q₁ g₁ b h y → Rd_entry_d x y k₀)
    (rightValue : ∀ b c h j y z, Rd_entry_d b c σ₁ → Rd_entry_d h j π₁ →
      Ep_value_d q₁ g₁ b h y → Ep_value_d q₂ g₂ c j z → Rd_entry_d y z k₁)
    (directValue : ∀ a c f j x z, Rd_entry_d a c σ₂ → Rd_entry_d f j π₂ →
      Ep_value_d q g a f x → Ep_value_d q₂ g₂ c j z → Rd_entry_d x z k₂) :
    It_comp_d k₀ k₁ k₂ := by
  have routes x (hx : M.mem x P) : ∃ y z, Rd_entry_d x y k₀ ∧ Rd_entry_d y z k₁ ∧ Rd_entry_d x z k₂ := by
    obtain ⟨E, hE, Ex⟩ := collapse.2 x hx
    obtain ⟨_, a, _, f, _, _, _, _, _, _, rep⟩ := ep_repr_surjective_l Z family system limit hE
    have value : Ep_value_d q g a f x := ⟨E, rep, Ex⟩
    obtain ⟨b, h, y, ab, fh, mid⟩ := liftLeft a f x value
    obtain ⟨c, j, z, bc, hj, last⟩ := liftRight b h y mid
    exact ⟨y, z, leftValue a b f h x y ab fh value mid, rightValue b c h j y z bc hj mid last,
      directValue a c f j x z ((composeSupports.2 a c).mpr ⟨b, ab, bc⟩)
        ((composeReps.2 f j).mpr ⟨h, fh, hj⟩) value last⟩
  refine ⟨direct.1.1.1.1, fun x z => ⟨?_, ?_⟩⟩
  · intro xz
    obtain ⟨y, z', xy, yz', xz'⟩ := routes x (direct.1.1.input_mem_of_pairMember xz)
    have ez := direct.1.1.1.2 x z' z xz' xz
    exact ⟨y, xy, ez ▸ yz'⟩
  · rintro ⟨y, xy, yz⟩
    obtain ⟨y', z', xy', y'z', xz'⟩ := routes x (left.1.1.input_mem_of_pairMember xy)
    have ey := left.1.1.1.2 x y' y xy' xy
    have ez := right.1.1.1.2 y z' z (ey ▸ y'z') yz
    exact ez ▸ xz'

end YesMetaZFC.SetTheory.LargeCardinal
