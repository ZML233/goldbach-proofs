import Conjectures.YesMetaSetTheory.SharpHodNormalMeasureOrbitSatisfaction.OrdinalCodeRelation
import YesMetaZFC.Model.SetTheory.Images.OrdinalSequenceImage
import YesMetaZFC.Model.SetTheory.TransitiveImage

/-! # 成员满嵌入下的序数关系编码

规范配对通过实际序数方块保持。对共同 OD 位集分别解码时，成员满性与配对唯一性
把两个关系逐个配对对象识别为同一张图的像。
-/
namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}
variable (Z : M.Models ZF) (W : N.Models ZF)
variable (e : M.Domain → N.Domain) (inj : Function.Injective e)
  (full : ∀ a y, N.mem y (e a) ↔ ∃ b, M.mem b a ∧ e b = y)

include inj full in
/-- 两侧在同一规范位集上读出的关系，恰是成员满嵌入之前和之后的同一集合。 -/
theorem hod_ordinal_relation_image_eq_l {C B R : M.Domain} {S : N.Domain}
    (ordinals : ∀ a, M.mem a C → M.IsOrdinal a)
    (relR : M.IsSetRelationOn (kp_pair_l (ZF.modelsKP Z)) R C) (relS : N.IsSetRelationOn (kp_pair_l (ZF.modelsKP W)) S (e C))
    (readR : ∀ a b, M.mem a C → M.mem b C →
      (Rd_entry_d a b R ↔ ∃ c, M.mem c B ∧ Oc_pair_d (kp_pair_l (ZF.modelsKP Z)) a b c))
    (readS : ∀ a b, N.mem a (e C) → N.mem b (e C) →
      (Rd_entry_d a b S ↔ ∃ c, N.mem c (e B) ∧ Oc_pair_d (kp_pair_l (ZF.modelsKP W)) a b c)) :
    e R = S := by
  have mem {a b : M.Domain} : N.mem (e a) (e b) ↔ M.mem a b := KP.kp_mem_image_l e inj full
  have rows (a b : M.Domain) (ha : M.mem a C) (hb : M.mem b C) :
      Rd_entry_d a b R ↔ Rd_entry_d (e a) (e b) S := by
    rw [readR a b ha hb, readS (e a) (e b) (mem.mpr ha) (mem.mpr hb)]
    constructor
    · rintro ⟨c, hc, code⟩
      exact ⟨e c, mem.mpr hc, oc_pair_image_l Z W e inj full code⟩
    · rintro ⟨c, hc, code⟩
      obtain_dep ⟨d, pair⟩ := oc_pair_exists_l (kp_pair_l (ZF.modelsKP Z)) Z (ordinals a ha) (ordinals b hb)
      have same := oc_pair_unique_l (kp_pair_l (ZF.modelsKP W)) W (oc_pair_image_l Z W e inj full pair) code
      rw [← same] at hc
      exact ⟨d, mem.mp hc, pair⟩
  apply W.1.eq_of_same_members
  intro p
  constructor
  · intro hp
    obtain ⟨q, hq, rfl⟩ := (full R p).mp hp
    obtain_dep ⟨a, b, pair⟩ := relR.1 q hq
    have row : Rd_entry_d a b R := ⟨q, pair, hq⟩
    obtain ⟨ha, hb⟩ := relR.2 a b row
    obtain_dep ⟨r, pair', hr⟩ := (rows a b ha hb).mp row
    exact ((kp_pair_l (ZF.modelsKP W))).unique pair' ((KP.kp_code_image_l (ZF.modelsKP Z) (ZF.modelsKP W) e inj full).mpr pair) ▸ hr
  · intro hp
    obtain_dep ⟨a, b, pair⟩ := relS.1 p hp
    have row : Rd_entry_d a b S := ⟨p, pair, hp⟩
    obtain ⟨ha, hb⟩ := relS.2 a b row
    obtain ⟨a₀, ha₀, rfl⟩ := (full C a).mp ha
    obtain ⟨b₀, hb₀, rfl⟩ := (full C b).mp hb
    obtain_dep ⟨q, pair', hq⟩ := (rows a₀ b₀ ha₀ hb₀).mpr row
    exact (full R p).mpr ⟨q, hq, ((kp_pair_l (ZF.modelsKP W))).unique ((KP.kp_code_image_l (ZF.modelsKP Z) (ZF.modelsKP W) e inj full).mpr pair') pair⟩

end YesMetaZFC.SetTheory.InnerModel
