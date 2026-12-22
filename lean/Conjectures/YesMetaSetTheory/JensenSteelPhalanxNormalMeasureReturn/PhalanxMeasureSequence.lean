import YesMetaZFC.SetTheory.LargeCardinal.Extender.TreeBranch
import YesMetaZFC.Model.SetTheory.Source.Relation

/-! # 稳定 phalanx 中短交测试的原函数图

把函数的逐行隶属关系放入定义域和值的公共底集的乘积。由有限幂一致性将实际
关系搬入另一载体，在那里取每条纤维。外延性与函数图唯一性认回原函数。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 值为 κ 的子集的原函数属于两个源，只要其逐行隶属关系可沿公共字母表搬运。 -/
theoremₛ js_phalanx_subset_sequence_mem_l
    {ω Λ K X R K' Y S μ κ A f : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω Λ K X R) (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω Λ K' Y S)
    (subsets : Ea_subset_d ω Λ X Y) (hi : M.MemberSubset μ Λ) (hx : M.MemberSubset κ Λ)
    (hμX : M.mem μ X) (hμY : M.mem μ Y) (hκX : M.mem κ X)
    (hA : M.mem A X) (hf : M.mem f X) (fn : Fn0_d μ A f)
    (bound : ∀ i a, Rd_entry_d i a f → M.MemberSubset a κ) : M.mem f Y := by
  obtain_dep ⟨c, sourceCode⟩ := source.code
  obtain_dep ⟨d, targetCode⟩ := target.code
  let ρ : Env M 2 := ⟨Fin.cases A (fun _ => f), fun _ => A⟩
  let φ : BinarySchema 2 := {
    code := closedₛ Formula.existsMem (.bound 2)
      (.conj (rd_entry0_m (.bound 1) .newest (.bound 4)) (.mem (.bound 2) .newest)) }
  have read x i : φ.denote ρ x i ↔ ∃ a, M.mem a A ∧ Rd_entry_d i a f ∧ M.mem x a := by
    simp only [φ, schema_eval, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff,
      rd_entry0_sat_l Z.1, Formula.satisfies_mem_iff]; rfl
  obtain_dep ⟨Q, hQ, relation, entries⟩ := sc_relation_source_l Z source.omega source.transitive
    sourceCode source.theory φ (by
      simp only [schema_read, φ]
      exact .existsMem _ (.conj (rd_entry0_delta_l ..) (.mem ..))) ρ
    (Fin.cases hA (fun _ => hf)) hκX hμX
  have hQY := subsets.relation_l Z source target hQ (fun p hp => by
    obtain_dep ⟨x, i, pair⟩ := relation p hp
    obtain ⟨hκ, hμ, _⟩ := (entries x i).mp ⟨p, pair, hp⟩
    exact ⟨x, hx x hκ, i, hi i hμ, pair⟩)
  obtain_dep ⟨g, C, hg, _, gn, fibers⟩ := sc_fiber_function_l Z target.omega target.transitive
    targetCode target.theory hμY hQY
  have value {i a : M.Domain} (ia : Rd_entry_d i a f) (x : M.Domain) :
      Rd_entry_d x i Q ↔ M.mem x a := by
    constructor
    · intro entry
      obtain_dep ⟨b, _, ib, xb⟩ := (read x i).mp ((entries x i).mp entry).2.2
      exact (fn0_function_l (ZF.modelsKP Z) fn).1.2 i b a ib ia ▸ xb
    · intro xa
      exact (entries x i).mpr ⟨bound i a ia x xa, (fn.bound_l ia).1,
        (read x i).mpr ⟨a, (fn.bound_l ia).2, ia, xa⟩⟩
  have same : g = f := Fn0_d.ext_l Z.1 gn fn (fun i hμ => by
    obtain_dep ⟨a, _, ia⟩ := fn.2.1 i hμ
    obtain_dep ⟨b, _, ib⟩ := gn.2.1 i hμ
    have equal := Z.1.eq_of_same_members b a (fun x =>
      (((fibers i b).mp ib).2 x).trans (value ia x))
    exact ⟨a, equal ▸ ib, ia⟩)
  exact same ▸ hg

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
