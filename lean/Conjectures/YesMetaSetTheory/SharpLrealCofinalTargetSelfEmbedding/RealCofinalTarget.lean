import Conjectures.YesMetaSetTheory.SharpLrealCofinalTargetSelfEmbedding.CofinalTarget

/-! # 整个 L(ℝ) 的条件化初等自嵌入 -/
namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}

/-- 在共尾回嵌的条件下，把原实数种子上的相对自嵌入识别为
    真正的 L(ℝ) 自嵌入。原实数逐点固定，给定的序数移动仍在同一张图上。 -/
theoremₛ sharp_lr_background_self_l (Z : M.Models ZF) (W : N.Models ZF)
    (f : M.Domain → N.Domain) (elem : Pe_d f)
    (b : N.Domain → M.Domain) (inj : Function.Injective b)
    (full : ∀ a y, M.mem y (b a) ↔ ∃ t, N.mem t a ∧ b t = y)
    (cofinal : ∀ a, M.IsOrdinal a → ∃ t, M.mem a (b t))
    {ω B S : M.Domain} (seed : Lr_seed_d Z ω B S)
    (backSeed : b (f S) = S)
    (fixed : ∀ x, M.mem x S → b (f x) = x)
    (moved : ∃ a, M.IsOrdinal a ∧ b (f a) ≠ a) :
    ∃ j : (lr_model_l Z).Domain → (lr_model_l Z).Domain,
      Pe_d j ∧ (∀ x, (j x).val = b (f x.val)) ∧
        (∀ x, M.mem x.val B → j x = x) ∧ ∃ a, M.IsOrdinal a.val ∧ j a ≠ a := by
  let L := la_model_l S (ZF.models_kpi_l Z)
  let R := lr_model_l Z
  let l (x : R.Domain) : L.Domain := ⟨x.val, (lr_iff_l Z seed x.val).mp x.property⟩
  let r (x : L.Domain) : R.Domain := ⟨x.val, (lr_iff_l Z seed x.val).mpr x.property⟩
  have el : Pe_d l := by
    have onto : Function.Surjective l := fun x => ⟨r x, Subtype.ext rfl⟩
    intro n p _ ρ
    exact formula_image_l l onto (fun _ _ => Iff.rfl) p ρ
  have er : Pe_d r := by
    have onto : Function.Surjective r := fun x => ⟨l x, Subtype.ext rfl⟩
    intro n p _ ρ
    exact formula_image_l r onto (fun _ _ => Iff.rfl) p ρ
  obtain ⟨j, ej, graph, a, oa, ha⟩ := sharp_lx_background_self_l Z W f elem b inj full cofinal
    seed.2.1 backSeed moved
  let k (x : R.Domain) : R.Domain := r (j (l x))
  have e (x : R.Domain) : (k x).val = b (f x.val) := graph (l x)
  refine ⟨k, ?_, e, ?_, r a, oa, ?_⟩
  · intro n p hp ρ
    exact (el p hp ρ).trans ((ej p hp (image_env_l l ρ)).trans
      (er p hp (image_env_l j (image_env_l l ρ))))
  · intro x hx
    exact Subtype.ext ((e x).trans (fixed x.val (seed.2.1 B seed.2.2.1 x.val hx)))
  · intro eq
    apply ha
    have same : l (r a) = a := Subtype.ext rfl
    have val := congrArg (fun x : R.Domain => x.val) eq
    change (j (l (r a))).val = a.val at val
    exact Subtype.ext (same ▸ val)

end YesMetaZFC.SetTheory.InnerModel.Relative
