import Conjectures.YesMetaSetTheory.FirstReductFixedInitialLayer
import Conjectures.YesMetaSetTheory.PredicateCoreOrdinalHeight
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCoreTruth

/-! # 第一核与共同的第一约化

第一核的逆坍塌逐点固定第一约化载体。宏索引等于第一投影时，载体中的每个集合
都已出现于某个更低的正宏层。用标准参数的坍塌原像回读原主码，使第一核在原投影
截口上取得同一带主码的结构。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

private theoremₛ Ra_c1_d.fixes_reduct_members_l (Z : M.Models ZF)
    {ω A α c U S ρ p H C D j b β V Q e R : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hU : Ja_value_d A α U)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c U A S)
    (hp : Ra_p1_d (ZF.modelsKP Z) ω c U ρ p)
    (core : Ra_c1_d (ZF.modelsKP Z) ω A α U ρ p H C D j b)
    (reduct : Ra_r1_d (ZF.modelsKP Z) ω A α c U ρ p β V Q e R) :
    ∀ x, M.mem x V → Rd_entry_d x x j := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  let ob := reduct.index.1
  have sub : M.MemberSubset ρ U := fun x xr => reduct.initial x ((reduct.height x).mp xr).1
  have indexSub : M.MemberSubset β ρ := fun x xb =>
    (reduct.height x).mpr ⟨ja_value_ordinals_l K ob reduct.level x xb, ob.mem xb⟩
  rcases KP.ordinal_trichotomy_l k ob hp.1.1 with eq | lt | gt
  · have lim : M.IsLimitOrdinal β := eq.symm ▸ ja_pr1_limit_l Z hw oa hU sub hp.1
    obtain_dep ⟨_, _, _, _, src, dst, f⟩ := core.embedding
    intro x xv
    obtain_dep ⟨i, iβ, Y, hY, xy⟩ := (ja_limit_l K lim reduct.level x).mp xv
    obtain_dep ⟨γ, γβ, iγ⟩ := lim.2.2 i iβ
    let og := ob.mem γβ
    obtain ⟨W, hW⟩ := ja_value_exists_l K A γ
    have xw := ja_value_mono_l K (og.transitive i iγ) hY hW x xy
    have wv := ja_value_mono_l K (ob.transitive γ γβ) hW reduct.level
    obtain_dep ⟨_, _, fix, _⟩ := f.fixed_initial_layer_l Z hw core.level.1 oa core.level.2.1 hU
      src dst (reduct.index.2.1 γ γβ) ⟨i, iγ⟩ hW (by
        intro t ot ht
        have tr : M.mem t ρ := ht.elim (fun tw => (reduct.height t).mpr ⟨wv t tw, ot⟩)
          (fun et => et.symm ▸ indexSub γ γβ)
        exact ⟨t, core.fixed t tr⟩)
    exact fix x xw
  · by_cases inside : M.mem ρ U
    · have βα : M.mem β α := by
        rcases KP.ordinal_trichotomy_l k ob oa with eq | lt | gt
        · have same := ja_value_unique_l K (eq ▸ reduct.level) hU
          exact (KP.mem_irrefl_d k ρ ((reduct.height ρ).mpr ⟨same.symm ▸ inside, hp.1.1⟩)).elim
        · exact lt
        · exact (KP.mem_irrefl_d k α (reduct.index.2.1 α gt)).elim
      obtain_dep ⟨z, _, zw⟩ := hw.1.1
      have zv := ((reduct.height z).mp (ja_pr1_omega_l Z hw oa hU hp.1 z zw)).1
      obtain_dep ⟨i, iβ, _, _, _, _, _⟩ := (ja_value_equation_l K reduct.level z).mp zv
      exact (core.fixed_reduct_carrier_l Z hw oa hU reduct βα lt ⟨i, iβ⟩).2.2.1
    · obtain ⟨_, _, _, _, fix⟩ := core.sound_at_ordinal_height_l Z hw oa hU hs hp inside
      exact fun x xv => fix x (reduct.initial x xv)
  · exact (KP.mem_irrefl_d k ρ (indexSub ρ gt)).elim

/-- 第一核在原投影截口上使用相同的约化载体、主码及其对角谓词结构。
    核的逆坍塌固定载体中的全部集合，两侧原谓词在载体上的截口一致。 -/
theoremₛ Ra_c1_d.shared_first_reduct_l (Z : M.Models ZF)
    {ω A α c U S ρ p H C D j b β V Q e R : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hU : Ja_value_d A α U)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c U A S)
    (hp : Ra_p1_d (ZF.modelsKP Z) ω c U ρ p)
    (core : Ra_c1_d (ZF.modelsKP Z) ω A α U ρ p H C D j b)
    (reduct : Ra_r1_d (ZF.modelsKP Z) ω A α c U ρ p β V Q e R) :
    ∃ u d T, Spred_d (kp_pair_l (ZF.modelsKP Z)) d C D T ∧ Rd_entry_d u p j ∧
      Ra_r1_d (ZF.modelsKP Z) ω D b d C ρ u β V Q e R ∧
      (∀ x, M.mem x V → Rd_entry_d x x j) ∧ ∃ P, Ra_cut_d A V P ∧ Ra_cut_d D V P := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let K := ZF.models_kpi_l Z
  have fix := core.fixes_reduct_members_l Z hw oa hU hs hp reduct
  have vc : M.MemberSubset V C := fun x xv => core.range.1.1.input_mem_of_pairMember (fix x xv)
  obtain_dep ⟨_, _, _, _, src, dst, f⟩ := core.embedding
  have same x (xv : M.mem x V) : M.mem x A ↔ M.mem x D :=
    ((f.s0_l I).pred_l k src dst (fix x xv)).symm
  have hV := ja_value_congr_l K reduct.index.1 reduct.level same
  have βb := ja_index_le_of_ordinals_l Z hw reduct.index.1 core.level.1 hV core.level.2.1
    (fun x xv _ => vc x xv)
  obtain_dep ⟨u, d, T, hT, up, code⟩ := core.master_l Z hw oa hU hs hp.1 reduct.code
  obtain_dep ⟨P, cutA⟩ := ra_cut_exists_l k A V
  have cutD : Ra_cut_d D V P := ra_cut_iff_l.mpr fun x =>
    ((ra_cut_iff_l.mp cutA) x).trans (and_congr_right (same x))
  exact ⟨u, d, T, hT, up, ⟨⟨reduct.index.1, βb, reduct.index.2.2⟩, vc, hV, reduct.height,
    code, reduct.model⟩, fix, P, cutA, cutD⟩

end YesMetaZFC.SetTheory.InnerModel
