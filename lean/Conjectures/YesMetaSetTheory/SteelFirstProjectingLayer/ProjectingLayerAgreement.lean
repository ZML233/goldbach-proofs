import Conjectures.YesMetaSetTheory.SteelFirstProjectingLayer.FirstProjectingLayer
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateInitialAgreement

/-! # 最早投影层在相同谓词初段之间搬运

比较图在左初段的序数上相同后，初段一致性把谓词迹搬到右侧。
选择所用的标准参数、第一投影以及由它们读出的省略子集保持原值。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

private theoremₛ Steel_projecting_layer_d.with_predicate_l (K : M.Models KPi) (k : M.Models KP)
    {ω A B δ a U P c R ρ p : M.Domain} (oa : M.IsOrdinal a)
    (h : Steel_projecting_layer_d k ω A δ a U P c R ρ p)
    (same : ∀ x, M.mem x U → (M.mem x A ↔ M.mem x B)) :
    Steel_projecting_layer_d k ω B δ a U P c R ρ p := by
  obtain ⟨old, sub, trace, s, hp, low, sound⟩ := h
  have newTrace : Ra_cut_d B U P := ra_cut_iff_l.mpr fun x =>
    ((ra_cut_iff_l.mp trace) x).trans (and_congr_right (same x))
  exact ⟨ja_value_congr_l K oa old same, sub, newTrace, s, hp, low, sound⟩

/-- 如果另一条序列在选中层上有相同的迹，同一实际层在另一侧仍为最早。
    假设有更早的候选时，其整个载体属于已核对的初段，故证书可逆向搬运。 -/
theoremₛ Steel_first_projecting_layer_d.with_predicate_l (Z : M.Models ZF)
    {ω A B δ a U P c R ρ p : M.Domain}
    (h : Steel_first_projecting_layer_d (ZF.modelsKP Z) ω A δ a U P c R ρ p)
    (same : ∀ x, M.mem x U → (M.mem x A ↔ M.mem x B)) :
    Steel_first_projecting_layer_d (ZF.modelsKP Z) ω B δ a U P c R ρ p := by
  let K := ZF.models_kpi_l Z
  let k := ZF.modelsKP Z
  have onRight := Steel_projecting_layer_d.with_predicate_l K k h.ordinal h.layer same
  refine ⟨h.ordinal, onRight, ?_⟩
  intro b hb V Q d S σ q bad
  have vU := ja_value_mem_l K hb bad.1 onRight.1
  have flip x (hx : M.mem x V) : M.mem x B ↔ M.mem x A :=
    (same x (ja_value_trans_l K onRight.1 V vU x hx)).symm
  exact h.earlier b hb V Q d S σ q
    (Steel_projecting_layer_d.with_predicate_l K k (h.ordinal.mem hb) bad flip)

/-- 两个最早证书确定同一个层号、迹结构和标准参数。
    实际省略子集随后可在共同的结构码中读取。 -/
theoremₛ Steel_first_projecting_layer_d.unique_l (Z : M.Models ZF)
    {ω A δ a U P c R ρ p b V Q d S σ q : M.Domain}
    (h : Steel_first_projecting_layer_d (ZF.modelsKP Z) ω A δ a U P c R ρ p)
    (g : Steel_first_projecting_layer_d (ZF.modelsKP Z) ω A δ b V Q d S σ q) :
    a = b ∧ U = V ∧ P = Q ∧ c = d ∧ R = S ∧ ρ = σ ∧ p = q := by
  let K := ZF.models_kpi_l Z
  let k := ZF.modelsKP Z
  have eq : a = b := by
    rcases KP.ordinal_trichotomy_l k h.ordinal g.ordinal with eq | lt | gt
    · exact eq
    · exact (g.earlier a lt U P c R ρ p h.layer).elim
    · exact (h.earlier b gt V Q d S σ q g.layer).elim
  subst b
  obtain ⟨hU, _, cut, src, hp, _, _⟩ := h.layer
  obtain ⟨hV, _, cut', dst, hq, _, _⟩ := g.layer
  have eU := ja_value_unique_l K hU hV
  subst V
  have eP := ra_cut_unique_l Z.1 cut cut'
  subst Q
  obtain ⟨rfl, rfl⟩ := spred_unique_l (kp_pair_l k) Z.1 src dst
  obtain ⟨rfl, rfl⟩ := Ra_p1_d.unique_l Z (ja_value_trans_l K hU) hp hq
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- 两条到共同传递目标的实际比较图在左层的序数上一致时，
    右侧序列得到同一个最早投影层以及可由两侧共同读取的省略子集。 -/
theoremₛ Steel_first_projecting_layer_d.matches_of_initial_agreement_l (Z : M.Models ZF)
    {ω A B δ a U P c R ρ p b V d S C Q e T f g : M.Domain}
    (hw : M.IsOmega ω) (ob : M.IsOrdinal b)
    (h : Steel_first_projecting_layer_d (ZF.modelsKP Z) ω A δ a U P c R ρ p)
    (right : Ja_value_d B b V)
    (sx : Spred_d (kp_pair_l (ZF.modelsKP Z)) c U P R)
    (sy : Spred_d (kp_pair_l (ZF.modelsKP Z)) d V B S)
    (st : Spred_d (kp_pair_l (ZF.modelsKP Z)) e C Q T)
    (hf : Spred_s0map_d (kp_pair_l (ZF.modelsKP Z)) c R e T f sx.1 st.1)
    (hg : Spred_s0map_d (kp_pair_l (ZF.modelsKP Z)) d S e T g sy.1 st.1)
    (target : M.TransitiveSet C)
    (ord : ∀ x y, M.IsOrdinal x → Rd_entry_d x y f → Rd_entry_d x y g) :
    Steel_first_projecting_layer_d (ZF.modelsKP Z) ω B δ a U P c R ρ p ∧
      (∀ x y, Rd_entry_d x y f → Rd_entry_d x y g) ∧
      ∃ W, ¬ M.mem W U ∧ Ra_s1_p_subset_d (ZF.modelsKP Z) ω c U ρ p W := by
  let K := ZF.models_kpi_l Z
  let k := ZF.modelsKP Z
  have cut : Ra_cut_d A U P := h.layer.2.2.1
  have left := ja_value_trace_l K h.ordinal h.layer.1 cut
  obtain ⟨_, arrows, marks⟩ := hf.agrees_on_initial_l Z hw h.ordinal ob left right sx sy st hg target ord
  have same x (hx : M.mem x U) : M.mem x A ↔ M.mem x B :=
    (show M.mem x A ↔ M.mem x P from ⟨fun hA => cut.2 x hx hA, fun hP => (cut.1 x hP).2⟩).trans
      (marks x hx)
  exact ⟨h.with_predicate_l Z same, arrows, h.omitted_l k⟩

end YesMetaZFC.SetTheory.InnerModel
