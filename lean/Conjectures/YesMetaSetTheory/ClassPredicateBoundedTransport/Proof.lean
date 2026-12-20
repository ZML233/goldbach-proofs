import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateClass
import YesMetaZFC.Model.SetTheory.TransitiveImage

/-! # 类谓词 Jensen 层沿满成员嵌入的绝对性 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}
variable {n m : Nat} {φ : UnarySchema n} {ψ : UnarySchema m}
variable {ρ : Env M n} {σ : Env N m}

/-- 类谓词在嵌入的像上相符时，实际集合迹的像见证目标 Jensen 层。 -/
theoremₛ jp_value_full_image_l (e : M.Domain → N.Domain) (injective : Function.Injective e)
    (full : ∀ a y, N.mem y (e a) ↔ ∃ b, M.mem b a ∧ e b = y)
    (pred : ∀ x, φ.denote ρ x ↔ ψ.denote σ (e x)) {a X : M.Domain}
    (level : Jp_value_d φ ρ a X) : Jp_value_d ψ σ (e a) (e X) := by
  obtain_dep ⟨A, value, trace⟩ := level
  refine ⟨e A, Ja_value_d.image_l e injective full value, ?_⟩
  intro y hy
  obtain ⟨x, hx, rfl⟩ := (full X y).mp hy
  exact (KP.kp_mem_image_l e injective full).trans ((trace x hx).trans (pred x))

/-- 像序数处的目标层是源层的像，对目标见证使用类层唯一性。 -/
theoremₛ jp_value_full_pull_l (Z : M.Models ZF) (K : N.Models KPi)
    (e : M.Domain → N.Domain) (injective : Function.Injective e)
    (full : ∀ a y, N.mem y (e a) ↔ ∃ b, M.mem b a ∧ e b = y)
    (pred : ∀ x, φ.denote ρ x ↔ ψ.denote σ (e x)) {a : M.Domain} {Y : N.Domain}
    (oa : M.IsOrdinal a) (level : Jp_value_d ψ σ (e a) Y) :
    ∃ X, Jp_value_d φ ρ a X ∧ e X = Y := by
  obtain ⟨X, hx⟩ := jp_value_exists_l Z φ ρ oa
  have ordinal : M.IsOrdinal a ↔ N.IsOrdinal (e a) :=
    KP.kp_ord_image_l (ZF.modelsKP Z) (KPi.models_iff_l.mp K).1 e injective full
  exact ⟨X, hx, jp_value_unique_l K (ordinal.mp oa)
    (jp_value_full_image_l e injective full pred hx) level⟩

/-- 序数共尾性和成员满性把目标并类中见证成员关系的层号拉回源模型。 -/
theoremₛ lp_full_image_iff_l (Z : M.Models ZF) (K : N.Models KPi)
    (e : M.Domain → N.Domain) (injective : Function.Injective e)
    (full : ∀ a y, N.mem y (e a) ↔ ∃ b, M.mem b a ∧ e b = y)
    (pred : ∀ x, φ.denote ρ x ↔ ψ.denote σ (e x))
    (cofinal : ∀ a, N.IsOrdinal a → ∃ b, N.mem a (e b)) (x : M.Domain) :
    Lp_d ψ σ (e x) ↔ Lp_d φ ρ x := by
  have ordinal {b : M.Domain} : M.IsOrdinal b ↔ N.IsOrdinal (e b) :=
    KP.kp_ord_image_l (ZF.modelsKP Z) (KPi.models_iff_l.mp K).1 e injective full
  constructor
  · rintro ⟨a, Y, oa, hY, ht⟩
    obtain ⟨top, bound⟩ := cofinal a oa
    obtain ⟨b, _, eb⟩ := (full top a).mp bound
    subst a
    have ob := ordinal.mpr oa
    obtain ⟨X, hX, eX⟩ := jp_value_full_pull_l Z K e injective full pred ob hY
    subst Y
    exact ⟨b, X, ob, hX, (KP.kp_mem_image_l e injective full).mp ht⟩
  · rintro ⟨a, X, oa, hX, ht⟩
    exact ⟨e a, e X, ordinal.mp oa, jp_value_full_image_l e injective full pred hX,
      (KP.kp_mem_image_l e injective full).mpr ht⟩

/-- 对有界公式，参数经同一嵌入搬运即满足并类绝对性所需的谓词相符。 -/
theoremₛ lp_delta0_image_iff_l (Z : M.Models ZF) (K : N.Models KPi)
    (e : M.Domain → N.Domain) (injective : Function.Injective e)
    (full : ∀ a y, N.mem y (e a) ↔ ∃ b, M.mem b a ∧ e b = y)
    (cofinal : ∀ a, N.IsOrdinal a → ∃ b, N.mem a (e b))
    (f : Delta0UnarySchema n) (p : Env M n) (x : M.Domain) :
    Lp_d f.toUnarySchema (image_env_l e p) (e x) ↔ Lp_d f.toUnarySchema p x := by
  refine lp_full_image_iff_l Z K e injective full ?_ cofinal x
  intro t
  rw [UnarySchema.denote_iff, UnarySchema.denote_iff]
  simpa only [image_env_push_l] using delta0_image_l e injective full f.delta0 (p.push t)

end YesMetaZFC.SetTheory.InnerModel
