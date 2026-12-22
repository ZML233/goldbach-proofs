import Conjectures.YesMetaSetTheory.StackingConstructedCoveringTowerCollapseCertification.RegularHullTower
import YesMetaZFC.SetTheory.Ideal.ClubIntersection
import YesMetaZFC.SetTheory.Ord.Code.Parity

/-! # Stacking 3.4 的原壳截迹固定点

把连续壳链每行的实际 γ 截迹收成同一张内部函数图。后继增长给出严格
递增性，原壳链的连续性给出极限等式。函数的闭点于是也是其固定点。
-/

namespace YesMetaZFC.SetTheory.InnerModel.Stacking
open Definitional.Project Internal Ideal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 定理 3.4 的原连续壳链中存在实际闭无界集，在其上壳的 γ 截迹等于
    原阶段。保留截迹函数图及其严格增长和极限读回，供选择比较阶段使用。 -/
theoremₛ stacking_regular_hull_trace_club_l {ω γ c T R seed B Q towerGraph : M.Domain}
    (hw : M.IsOmega ω) (wγ : M.mem ω γ) (reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP Z)) γ)
    (tower : Stacking_regular_covering_tower_d (kp_pair_l (ZF.modelsKP Z)) ω γ c T R seed B Q towerGraph) :
    ∃ S C, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) S γ γ ∧
      (∀ i a X, Rd_entry_d i a S → Rd_entry_d i X towerGraph →
        ∀ x, M.mem x a ↔ M.mem x γ ∧ M.mem x X) ∧
      (∀ i j a b, M.mem i j → Rd_entry_d i a S → Rd_entry_d j b S → M.mem a b) ∧
      (∀ i a, Rd_entry_d i a S → M.IsLimitOrdinal i → ∀ x,
        M.mem x a ↔ ∃ j b, M.mem j i ∧ Rd_entry_d j b S ∧ M.mem x b) ∧
      Oc_club_d γ C ∧
      ∀ i X, M.mem i C → Rd_entry_d i X towerGraph → ∀ x,
        M.mem x i ↔ M.mem x γ ∧ M.mem x X := by
  let oγ := reg.isCardinal.1
  obtainₛ S, fn, read := ⟪i ∈ γ ↦ a ∈ γ | ∃ X, Rd_entry_d(i, X, towerGraph) ∧
    ∀ x, x ∈ a ↔ x ∈ γ ∧ x ∈ X⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro i iγ
    obtain ⟨X, _, iX⟩ := tower.function.2.2 i iγ
    obtain_dep ⟨_, _, _, a, _, _, _, _, _, _, cap⟩ := tower.stages i X iX
    exact ⟨a, X, iX, cap⟩
  case unique =>
    intro i _ a b ha hb
    obtain ⟨X, iX, capA⟩ := ha
    obtain ⟨Y, iY, capB⟩ := hb
    have same := tower.function.1.2 i X Y iX iY
    subst Y
    exact Z.1.eq_of_same_members a b (fun x => (capA x).trans (capB x).symm)
  case bound =>
    intro i a _ ha
    obtain ⟨X, iX, cap⟩ := ha
    obtain_dep ⟨_, _, _, b, _, _, _, _, _, bγ, capB⟩ := tower.stages i X iX
    exact Z.1.eq_of_same_members b a (fun x => (capB x).trans (cap x).symm) ▸ bγ
  have view {i a X : M.Domain} (ia : Rd_entry_d i a S) (iX : Rd_entry_d i X towerGraph) (x : M.Domain) :
      M.mem x a ↔ M.mem x γ ∧ M.mem x X := by
    obtain ⟨_, Y, iY, cap⟩ := (read i a).mp ia
    exact tower.function.1.2 i Y X iY iX ▸ cap x
  have strict i j a b (ij : M.mem i j) (ia : Rd_entry_d i a S) (jb : Rd_entry_d j b S) :
      M.mem a b := by
    have iγ := fn.input_mem_of_pairMember ia
    have jγ := fn.input_mem_of_pairMember jb
    obtain ⟨X, _, iX⟩ := tower.function.2.2 i iγ
    obtain ⟨W, _, jW⟩ := tower.function.2.2 j jγ
    obtainₛ s, succ := ⟪succₛ(i)⟫
    have sγ := oc_succ_in_lim_l (ZF.modelsKP Z) reg.isLimitOrdinal iγ succ
    obtain ⟨Y, _, sY⟩ := tower.function.2.2 s sγ
    have YW : M.MemberSubset Y W := by
      rcases oγ.compare_eq_l Z.1 sγ jγ with same | sj | js
      · subst s
        have eq := tower.function.1.2 j Y W sY jW
        exact fun x hx => eq ▸ hx
      · exact tower.increasing s j Y W sj sY jW
      · rcases (succ j).mp js with ji | eq
        · exact (KP.mem_irrefl_d (ZF.modelsKP Z) i ((oγ.mem iγ).transitive j ji i ij)).elim
        · exact (KP.mem_irrefl_d (ZF.modelsKP Z) i (Z.1.eq_of_same_members j i eq ▸ ij)).elim
    obtain ⟨_, d, dγ, dY, above⟩ := tower.nextGrowth i s X Y succ iX sY
    have db := (view jb jW d).mpr ⟨dγ, YW d dY⟩
    exact ordinal_down_l (ZF.modelsKP Z) (oγ.mem (fn.output_mem_of_pairMember ia)) (oγ.mem (fn.output_mem_of_pairMember jb))
      (fun x xa => let h := (view ia iX x).mp xa; above x h.2 h.1) db
  have continuous i a (ia : Rd_entry_d i a S) (lim : M.IsLimitOrdinal i) x :
      M.mem x a ↔ ∃ j b, M.mem j i ∧ Rd_entry_d j b S ∧ M.mem x b := by
    have iγ := fn.input_mem_of_pairMember ia
    obtain ⟨X, _, iX⟩ := tower.function.2.2 i iγ
    constructor
    · intro xa
      obtain ⟨xγ, xX⟩ := (view ia iX x).mp xa
      obtain ⟨j, Y, ji, jY, xY⟩ := (tower.continuous i X iX lim x).mp xX
      obtain ⟨b, _, jb⟩ := fn.2.2 j (oγ.transitive i iγ j ji)
      exact ⟨j, b, ji, jb, (view jb jY x).mpr ⟨xγ, xY⟩⟩
    · rintro ⟨j, b, ji, jb, xb⟩
      exact (oγ.mem (fn.output_mem_of_pairMember ia)).transitive b (strict j i b a ji jb ia) x xb
  obtainₛ bad, badRead := ⟪i ∈ γ | ∃ a ∈ i, Rd_entry_d(i, a, S)⟫
  have notBad : ∀ i, ¬ M.mem i bad := by
    intro i ibad
    obtain ⟨j, jbad, least⟩ := oγ.least_eq_l Z.1 (fun x hx => ((badRead x).mp hx).1) ⟨i, ibad⟩
    obtain ⟨_, a, aj, ja⟩ := (badRead j).mp jbad
    obtain ⟨b, _, ab⟩ := fn.2.2 a (fn.output_mem_of_pairMember ja)
    have ba := strict a j b a aj ab ja
    have abad := (badRead a).mpr ⟨fn.input_mem_of_pairMember ab, b, ba, ab⟩
    rcases least a abad with same | ja'
    · cases same
      exact KP.mem_irrefl_d (ZF.modelsKP Z) _ aj
    · exact KP.mem_irrefl_d (ZF.modelsKP Z) a ((oγ.mem (fn.output_mem_of_pairMember ja)).transitive j ja' a aj)
  obtain_dep ⟨C, club, closed⟩ := oc_fn_club_l (kp_pair_l (ZF.modelsKP Z)) Z hw wγ reg (fn0_of_function_l (ZF.modelsKP Z) fn)
  refine ⟨S, C, fn, fun i a X ia iX => view ia iX, strict, continuous, club, ?_⟩
  intro i X iC iX x
  obtain ⟨iγ, lim, closedAt⟩ := (closed i).mp iC
  obtain ⟨a, aγ, ia⟩ := fn.2.2 i iγ
  have subAI : M.MemberSubset a i := by
    intro y ya
    obtain ⟨j, b, ji, jb, yb⟩ := (continuous i a ia lim y).mp ya
    exact lim.1.transitive b (closedAt j b ji jb) y yb
  have subIA : M.MemberSubset i a := by
    rcases oγ.compare_eq_l Z.1 iγ aγ with same | ia' | ai
    · exact fun y hy => same ▸ hy
    · exact (oγ.mem aγ).transitive i ia'
    · exact (notBad i ((badRead i).mpr ⟨iγ, a, ai, ia⟩)).elim
  exact (show M.mem x i ↔ M.mem x a from ⟨subIA x, subAI x⟩).trans (view ia iX x)

end YesMetaZFC.SetTheory.InnerModel.Stacking
