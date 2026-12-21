import YesMetaZFC.Model.SetTheory.Internal.Quotient

/-! # 代表元关系在实际等价类商上的像 -/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

/-- 商关系的每条边有一对实际代表元。集合的每个成员都是有序对。 -/
structure Qt_relation_d (R q S : M.Domain) : Prop where
  pairs : ∀ p, M.mem p S → ∃ c d, KPair_d M p c d
  entries : ∀ c d, Rd_entry_d c d S ↔
    ∃ a b, Rd_entry_d a c q ∧ Rd_entry_d b d q ∧ Rd_entry_d a b R

theoremₛ qt_relation_exists_l (Z : M.Models ZF) {A C R q : M.Domain}
    (hq : Fn0_d A C q) : ∃ S, Qt_relation_d R q S := by
  let I := kp_pair_l (ZF.modelsKP Z)
  obtainₛ S, relation, read := ⟪c, d ∈ C | ∃ a b, Rd_entry_d(a, c, q) ∧
    Rd_entry_d(b, d, q) ∧ Rd_entry_d(a, b, R)⟫ using I
  refine ⟨S, relation.1, fun c d => (read c d).trans ⟨fun h => h.2.2, ?_⟩⟩
  rintro ⟨a, b, ac, bd, ab⟩
  exact ⟨(hq.bound_l ac).2, (hq.bound_l bd).2, a, b, ac, bd, ab⟩

/-- 所有代表元取到逐成员相同的类，故图和值域都是唯一的实际集合。 -/
theoremₛ Qt_map_d.unique_l (hE : Extensional M) {A E q C r D : M.Domain}
    (h : Qt_map_d A E q C) (k : Qt_map_d A E r D) : q = r ∧ C = D := by
  have same : q = r := h.function.ext_l hE k.function (fun a ha => by
    obtain_dep ⟨c, _, ac⟩ := h.function.2.1 a ha
    exact ⟨c, ac, (k.classes a c).mpr ((h.classes a c).mp ac)⟩)
  subst r
  exact ⟨rfl, hE.eq_of_same_members C D (fun c => (h.range c).trans (k.range c).symm)⟩

theoremₛ Qt_relation_d.unique_l (K : M.Models KP) {R q S T : M.Domain}
    (h : Qt_relation_d R q S) (k : Qt_relation_d R q T) : S = T :=
  Structure.IsSetRelation.eq_of_pairMember_iff (𝕀 := kp_pair_l K) K.1 h.pairs k.pairs
    (fun c d => (h.entries c d).trans (k.entries c d).symm)

end YesMetaZFC.SetTheory.Internal
