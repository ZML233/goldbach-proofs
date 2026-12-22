import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateLiminf

/-! # Stacking 引理 2.12 的认证构造极限

由原构造的档案读出每个核阶段的宏索引、载体和谓词。短目标的每个真初段
最终留在这些阶段中。若任意阶段之后都还有核遗漏短目标中的新集合，
稳定极限的载体就等于短目标。极限谓词是原序列在此载体上的迹。
-/

namespace YesMetaZFC.SetTheory.InnerModel.Stacking
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 短目标的真初段在同一个阶段档案中保留。共尾地还有阶段遗漏其集合。 -/
structure Stacking_limit_archive_d (ξ F θ N E : M.Domain) : Prop where
  retained : ∀ β, M.mem β θ → ∀ X, Ja_value_d E β X →
    ∃ i, M.mem i ξ ∧ ∀ j, M.mem j ξ → (i = j ∨ M.mem i j) →
      ∃ p v, Rd_entry_d j p F ∧ Rt_tuple_d (n := 2) v p ∧
        M.IsOrdinal (v 0) ∧ M.mem β (v 0) ∧ Ja_value_d (v 2) (v 0) (v 1) ∧
        ∀ x, M.mem x X → (M.mem x E ↔ M.mem x (v 2))
  escape : ∀ i, M.mem i ξ → ∃ j p v x,
    M.mem j ξ ∧ (i = j ∨ M.mem i j) ∧ Rd_entry_d j p F ∧ Rt_tuple_d (n := 2) v p ∧
    M.mem x N ∧ ¬ M.mem x (v 1)

/-- 以定义 2.1(d) 的原 liminf 确定引理 2.12 的被动极限阶段。
    `retained` 给出每个短目标真初段持续出现的原档案行。
    `escape` 由论文选出的新子集和相应阶段给出。
    当极限严格延伸短目标时，同一档案行既包含整个短目标又遗漏该子集。
-/
theoremₛ stacking_certified_limit_absorption_l {ξ F θ N E : M.Domain}
    (limξ : M.IsLimitOrdinal ξ) (funF : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) F)
    (limθ : M.IsLimitOrdinal θ) (target : Ja_value_d E θ N)
    (archive : Stacking_limit_archive_d ξ F θ N E) :
    ∃ P, Ra_cut_d E N P ∧ Ra_liminf_d ξ F θ N P := by
  let L := ZF.models_kpi_l Z
  obtain_dep ⟨δ, W, P, limit⟩ := ra_liminf_exists_l Z limξ.1 funF
  have retainedPrefix {β X A} (βθ : M.mem β θ) (hX : Ja_value_d E β X)
      (cut : Ra_cut_d E X A) : Ra_stable_d ξ F β X A := by
    obtain_dep ⟨i, iξ, tail⟩ := archive.retained β βθ X hX
    refine ⟨i, iξ, ?_⟩
    intro j jξ ij
    obtain_dep ⟨p, v, jp, record, oa, lt, stage, same⟩ := tail j jξ ij
    exact ⟨p, v, jp, record, oa, lt, stage, ja_value_congr_l L (limθ.1.mem βθ) hX same,
      ra_cut_iff_l.mpr fun x => ((ra_cut_iff_l.mp cut) x).trans (and_congr_right (same x))⟩
  have lower {β X A} (βθ : M.mem β θ) (hX : Ja_value_d E β X) (cut : Ra_cut_d E X A) :
      M.mem β δ ∧ Ja_value_d P β X ∧ Ra_cut_d P X A :=
    (limit.2.2.1 β X A).mp (retainedPrefix βθ hX cut)
  have agree x (xN : M.mem x N) : M.mem x E ↔ M.mem x P := by
    obtain_dep ⟨β, βθ, X, hX, xX⟩ := (ja_limit_l L limθ target x).mp xN
    obtain_dep ⟨A, cut⟩ := ra_cut_exists_l (ZF.modelsKP Z) E X
    have left := ((ra_cut_iff_l.mp cut) x).trans (and_iff_right xX)
    have right := ((ra_cut_iff_l.mp (lower βθ hX cut).2.2) x).trans (and_iff_right xX)
    exact left.symm.trans right
  have targetP := ja_value_congr_l L limθ.1 target agree
  have indexEq : δ = θ := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) limit.1 limθ.1 with eq | smaller | larger
    · exact eq
    · obtain_dep ⟨X, hX⟩ := ja_value_exists_l L E δ
      obtain_dep ⟨A, cut⟩ := ra_cut_exists_l (ZF.modelsKP Z) E X
      exact (KP.mem_irrefl_d (ZF.modelsKP Z) δ (lower smaller hX cut).1).elim
    · obtain_dep ⟨A, cut⟩ := ra_cut_exists_l (ZF.modelsKP Z) P N
      obtain_dep ⟨i, iξ, tail⟩ := (limit.2.2.1 θ N A).mpr ⟨larger, targetP, cut⟩
      obtain_dep ⟨j, p, v, x, jξ, ij, jp, record, xN, outside⟩ := archive.escape i iξ
      obtain_dep ⟨q, w, jq, record', oa, θa, stage, prefixStage, _⟩ := tail j jξ ij
      have pq := funF.2 j p q jp jq
      subst q
      have eq : v = w := rt_tuple_inj_l record record'
      subst w
      exact (outside (ja_value_mono_l L (oa.transitive θ θa) prefixStage stage x xN)).elim
  subst δ
  have same := ja_value_unique_l L limit.2.1 targetP
  subst W
  have subset : M.MemberSubset P N := by
    intro x xP
    obtain_dep ⟨β, X, A, stay, xA⟩ := (limit.2.2.2 x).mp xP
    obtain_dep ⟨βθ, hX, cut⟩ := (limit.2.2.1 β X A).mp stay
    exact ja_value_mono_l L (limθ.1.transitive β βθ) hX targetP x (cut.1 x xA).1
  exact ⟨P, ra_cut_iff_l.mpr fun x => ⟨fun h => ⟨subset x h, (agree x (subset x h)).mpr h⟩,
    fun ⟨xN, xE⟩ => (agree x xN).mp xE⟩, limit⟩

end YesMetaZFC.SetTheory.InnerModel.Stacking
