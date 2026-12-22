import Conjectures.YesMetaSetTheory.JensenSteelPhalanxSuccessorOverflow.PhalanxSuccessorHeight
import YesMetaZFC.SetTheory.InnerModel.Separation.Enclosure

/-! # 无最大基数一支的实际后继高度界

Jensen–Steel 引理 4.8。取目标序数的实际有限幂代表及其源内值域。该值域
的序数由原 Jensen 层中的一个序数严格约束。常值代表及有界公式保持把约束
送到目标。因此只需为源内每个序数提供一个小 Jensen 基数截点。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 原源中所有序数的常值像在实际目标的序数中共尾。 -/
theoremₛ js_jensen_ultrapower_ordinal_image_cofinal_l
    {ω κ K X R c L F Y S d j A a : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (family : Em_source_d ω κ L X F) (actual : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω κ L F c d j)
    (oa : M.IsOrdinal a) (level : Ja_value_d A a X) :
    ∀ v, M.mem v Y → M.IsOrdinal v → ∃ b w, M.mem b X ∧ M.IsOrdinal b ∧
      Rd_entry_d b w j ∧ M.mem v w := by
  have map := actual.elementary_l Z mx.1 my.1
  have ty := actual.transitive_l Z my.1
  obtain_dep ⟨X₀, R₀, Y₀, S₀, J, O, B, D₀, p, maps, rel, q, m, C, W, i, e,
    sourceCode, targetCode, system, limit, _, collapse, bij, _, _, constants, _, comp⟩ := actual
  obtain ⟨rfl, rfl⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) sourceCode.1 mx.1
  obtain ⟨rfl, rfl⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) targetCode.1 my.1
  intro v vY ov
  obtain_dep ⟨E, EC, Ev⟩ := bij.2 v vY
  obtain_dep ⟨n, s, D, f, hn, sJ, hs, space, fX, fn, rep⟩ := ep_repr_surjective_l Z family system limit EC
  obtain_dep ⟨H, HX, range⟩ := sc_range_source_l Z source.omega source.transitive mx source.theory fX
  obtain_dep ⟨H', _, HH'⟩ := map.1.1.2.2 H HX
  obtain_dep ⟨_, _, _, constant, B', constRep, B'H'⟩ :=
    ep_value_constant_l Z source family system limit constants comp hn sJ hs space HX HH'
  obtain_dep ⟨U, sU⟩ := family.total n s hn hs
  have filter := family.at_l Z.1 sU hs space
  have edge : Rd_entry_d E B' W := (ep_repr_atoms_l Z family system limit sU rep constRep).2.mpr
    ⟨D, filter.base.top, fun t tD => by
      obtain_dep ⟨u, uX, tu⟩ := fn.2.1 t tD
      exact ⟨u, uX, H, HX, tu, constant t tD, (mx.2 u H).mpr ⟨uX, HX, (range u).mpr ⟨t, tu⟩⟩⟩⟩
  have vH' := (collapse.member_l (fn0_of_function_l (ZF.modelsKP Z) bij.1.1) bij.1.2 Ev B'H').mp edge
  obtain_dep ⟨Q, QX, readQ⟩ := ja_ordinal_part_l Z oa level HX
  obtain_dep ⟨σ, σX, union⟩ := (source.algebra_l (ZF.modelsKP Z)).union Q QX
  have oσ := Structure.IsOrdinal.of_union (ZF.modelsKP Z) union (fun x hx => ((readQ x).mp hx).2)
  obtain_dep ⟨b, ob, succ⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) oσ
  have bX := rd_succ_closed_l (ZF.modelsKP Z) (ja_value_closed_l (ZF.models_kpi_l Z) oa level).1 σX succ
  obtain_dep ⟨w, _, bw⟩ := map.1.1.2.2 b bX
  have upper : ∀ x, M.mem x H → M.IsOrdinal x → M.mem x b := by
    intro x xH ox
    have xQ := (readQ x).mpr ⟨xH, ox⟩
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) ox oσ with eq | xs | sx
    · exact eq.symm ▸ succ.predecessor_mem
    · exact (succ x).mpr (Or.inl xs)
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) σ ((union σ).mpr ⟨x, xQ, sx⟩)).elim
  let φ : Formula 1 2 := .forallMem (.bound 1) (.imp (KP.ord0_m .newest) (.mem .newest (.bound 1)))
  let env (p q : M.Domain) : Env M 2 := ⟨Fin.cases q (fun _ => p), fun _ => p⟩
  have read p q : Formula.satisfies (env p q) φ ↔
      ∀ x, M.mem x p → M.IsOrdinal x → M.mem x q := by
    simp only [φ, Formula.satisfies_forallMem_iff, Formula.satisfies_imp_iff,
      KP.ord0_sat_l (ZF.modelsKP Z), Formula.satisfies_mem_iff]
    rfl
  have closed : φ.FreeClosed :=
    ⟨⟨rfl, rfl⟩, ⟨KP.ord0_m_freeClosed _ rfl, ⟨rfl, rfl⟩⟩⟩
  have transfer := smap_delta_l (kp_pair_l (ZF.modelsKP Z)) Z source.omega source.transitive ty mx my map φ
    closed (.forallMem _ (.imp (KP.ord0_delta_l _) (.mem ..)))
    (env H b) (env H' w) (Fin.cases bw (fun _ => HH'))
  exact ⟨b, w, bX, ob, bw, (read H' w).mp (transfer.mp ((read H b).mpr upper)) v vH' ov⟩

/-- 若源内每个序数都能进入小 Jensen 基数截点，原后继在背景高度以内。 -/
theoremₛ js_phalanx_mini_successor_height_le_l
    {ω κ K X R c L F Y S d j Ω A a : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (family : Em_source_d ω κ L X F) (actual : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω κ L F c d j)
    (background : M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP Z)) ω Ω) (LΩ : M.mem L Ω)
    (oa : M.IsOrdinal a) (level : Ja_value_d A a X) (acceptable : Ra_acceptable_d (ZF.modelsKP Z) A a)
    (cuts : ∀ b, M.mem b X → M.IsOrdinal b → ∃ β C θ μ, M.IsLimitOrdinal β ∧ M.mem β a ∧
      Ja_value_d A β C ∧ Ra_height_d μ C ∧ Ra_cardinal_cut_d (ZF.modelsKP Z) X θ μ ∧
      M.mem μ Ω ∧ M.mem K C ∧ M.mem b C) :
    ¬ M.mem Ω Y := by
  intro ΩY
  obtain_dep ⟨b, w, bX, ob, bw, Ωw⟩ :=
    js_jensen_ultrapower_ordinal_image_cofinal_l Z source mx my family actual oa level Ω ΩY background.1.1
  obtain_dep ⟨β, C, θ, μ, lim, βa, cutLevel, height, cut, μΩ, KC, bC⟩ := cuts b bX ob
  have wΩ := js_jensen_ultrapower_image_lt_l Z source mx my family actual background LΩ
    oa level acceptable lim βa cutLevel height cut μΩ KC bC ob bw
  exact KP.mem_irrefl_d (ZF.modelsKP Z) Ω (background.1.1.transitive w wΩ Ω Ωw)

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
