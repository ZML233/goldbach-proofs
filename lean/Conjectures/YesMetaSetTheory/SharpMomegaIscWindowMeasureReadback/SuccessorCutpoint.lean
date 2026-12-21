import Conjectures.YesMetaSetTheory.SharpMomegaJensenIscLimitCutpoints.ExtenderCutpointClosure
import Conjectures.YesMetaSetTheory.SharpMomegaJensenIscLimitCutpoints.ExtenderFactorOrdinals
import Conjectures.YesMetaSetTheory.SharpMomegaIscWindowMeasureReadback.TopExtenderCutpoint

/-! # 原移位切点的后继封闭性

原层的 κ 到 κ 后继函数由已有的有界统一化得到。其像逐点计算普通序数
后继，因此非空序数切点为极限序数。所有陈述均针对原移位的实际函数图。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u v
variable {M : Structure.{u}}

/-- 极限序数包含每个成员的普通序数后继。 -/
theoremₛ je_successor_in_limit_l (K : M.Models KP) {κ i : M.Domain}
    (lim : M.IsLimitOrdinal κ) (ik : M.mem i κ) :
    ∃ s, M.mem s κ ∧ M.SuccessorOf s i := by
  obtain ⟨s, os, next⟩ := KP.ordinal_successor_l K (lim.1.mem ik)
  obtain ⟨b, bk, ib⟩ := lim.2.2 i ik
  have ob := lim.1.mem bk
  have sub : M.MemberSubset s b := fun x hx => ((next x).mp hx).elim
    (fun xi => ob.transitive i ib x xi)
    (fun eq => (K.1.eq_of_same_members x i eq).symm ▸ ib)
  rcases KP.ordinal_trichotomy_l K os ob with eq | sb | bs
  · exact ⟨s, eq.symm ▸ bk, next⟩
  · exact ⟨s, lim.1.transitive b bk s sb, next⟩
  · exact (KP.mem_irrefl_d K b (sub b bs)).elim

/-- frame 的选择字段产生原层内的实际后继函数图。 -/
theoremₛ Dj_frame_d.successor_graph_l (Z : M.Models ZF)
    {κ X lam Y j : M.Domain} (s : Dj_frame_d (ZF.modelsKP Z) κ X lam Y j)
    (lim : M.IsLimitOrdinal κ) :
    ∃ f, M.mem f X ∧ Fn0_d κ κ f ∧
      ∀ i v, Rd_entry_d i v f → M.SuccessorOf v i := by
  let φ : Delta0BinarySchema 0 := {
    code := closedₛ KP.succ0_m (.bound 1) .newest
    delta0 := deltaₛ KP.succ0_delta_l .. }
  let ρ : Env M 0 := ⟨Fin.elim0, fun _ => κ⟩
  have read v i : φ.denote ρ v i ↔ M.SuccessorOf v i := by
    simp only [schema_read, φ, KP.succ0_sat_l Z.1]
    rfl
  obtain ⟨f, fx, fn, choose⟩ := s.select φ ρ (fun i => Fin.elim0 i) (by
    intro i ik
    obtain ⟨v, vk, next⟩ := je_successor_in_limit_l (ZF.modelsKP Z) lim ik
    exact ⟨v, vk, (read v i).mpr next⟩)
  exact ⟨f, fx, fn, fun i v iv => (read v i).mp (choose i v iv)⟩

/-- 原层后继函数的像在目标序数上仍逐点取普通后继。 -/
theoremₛ Dj_frame_d.successor_image_l (Z : M.Models ZF)
    {κ X lam Y j f g : M.Domain} (s : Dj_frame_d (ZF.modelsKP Z) κ X lam Y j)
    (fg : Rd_entry_d f g j) (fn : Fn0_d κ κ f)
    (next : ∀ i v, Rd_entry_d i v f → M.SuccessorOf v i) :
    ∀ i, M.mem i lam → ∀ v, Rd_entry_d i v g → M.SuccessorOf v i := by
  let φ : Formula 1 2 := Formula.forallMem (.bound 0) (Formula.forallMem (.bound 1)
    (.imp (rd_entry0_m (.bound 1) .newest (.bound 3)) (KP.succ0_m .newest (.bound 1))))
  let ρ (a b : M.Domain) : Env M 2 := ⟨Fin.cases a (fun _ => b), fun _ => a⟩
  have read a b : Formula.satisfies (ρ a b) φ ↔
      ∀ i, M.mem i a → ∀ v, M.mem v a → Rd_entry_d i v b → M.SuccessorOf v i := by
    simp only [φ, Formula.satisfies_forallMem_iff, Formula.satisfies_imp_iff,
      rd_entry0_sat_l Z.1, KP.succ0_sat_l Z.1]
    rfl
  have transfer := s.delta (p := φ)
    (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (KP.succ0_delta_l ..))))
    (by simp -implicitDefEqProofs [φ, Definitional.Formula.FreeClosed])
    (ρ κ f) (ρ lam g) (Fin.cases s.move (fun _ => fg))
  have target := (read lam g).mp (transfer.mp ((read κ f).mpr (fun i _ v _ iv => next i v iv)))
  exact fun i ilam v iv => target i ilam v ((s.function_l Z fg fn).bound_l iv).2 iv

/-- 原移位切点包含其每个成员的后继。 -/
theoremₛ je_cutpoint_successor_closed_l (Z : M.Models ZF)
    {κ X lam Y j ξ : M.Domain} (s : Dj_frame_d (ZF.modelsKP Z) κ X lam Y j)
    (lim : M.IsLimitOrdinal κ) (olam : M.IsOrdinal lam)
    (cut : Je_cutpoint_d X κ lam j ξ) :
    ∀ i, M.mem i ξ → ∃ v, M.mem v ξ ∧ M.SuccessorOf v i := by
  obtain ⟨f, fx, fn, next⟩ := s.successor_graph_l Z lim
  obtain ⟨g, _, fg⟩ := s.inject.1.2.2 f fx
  intro i iξ
  have ilam := olam.transitive ξ cut.1 i iξ
  obtain ⟨v, _, iv⟩ := (s.function_l Z fg fn).2.1 i ilam
  exact ⟨v, cut.2 f fx fn g fg i iξ v iv, s.successor_image_l Z fg fn next i ilam v iv⟩

/-- 非空原移位序数切点为极限序数。 -/
theoremₛ je_cutpoint_limit_l (Z : M.Models ZF)
    {κ X lam Y j ξ : M.Domain} (s : Dj_frame_d (ZF.modelsKP Z) κ X lam Y j)
    (lim : M.IsLimitOrdinal κ) (olam : M.IsOrdinal lam)
    (cut : Je_cutpoint_d X κ lam j ξ) (ne : ∃ i, M.mem i ξ) : M.IsLimitOrdinal ξ := by
  refine ⟨olam.mem cut.1, ne, fun i iξ => ?_⟩
  obtain ⟨v, vξ, next⟩ := je_cutpoint_successor_closed_l Z s lim olam cut i iξ
  exact ⟨v, vξ, next.predecessor_mem⟩

/-- 后继序数不能成为原移位切点。 -/
theoremₛ je_cutpoint_not_successor_l (Z : M.Models ZF)
    {κ X lam Y j ξ η : M.Domain} (s : Dj_frame_d (ZF.modelsKP Z) κ X lam Y j)
    (lim : M.IsLimitOrdinal κ) (olam : M.IsOrdinal lam)
    (cut : Je_cutpoint_d X κ lam j ξ) : ¬ M.SuccessorOf ξ η := by
  intro successor
  obtain ⟨v, vξ, next⟩ := je_cutpoint_successor_closed_l Z s lim olam cut η successor.predecessor_mem
  have eq := Structure.SuccessorOf.eq Z.1 next successor
  exact KP.mem_irrefl_d (ZF.modelsKP Z) ξ (eq ▸ vξ)

/-- 有临界点的原移位，其临界点是极限序数。 -/
theoremₛ je_critical_limit_l (Z : M.Models ZF) {ω X P Y Q j κ k : M.Domain}
    (hw : M.IsOmega ω) (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω X P Y Q j)
    (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X j κ k) : M.IsLimitOrdinal κ := by
  let I := kp_pair_l (ZF.modelsKP Z)
  have notSuccessor (i : M.Domain) (next : M.SuccessorOf κ i) : False := by
    have transfer := spred_delta_l I Z hw emb tx ty (n := 2)
      (KP.succ0_m (.bound 1) (.bound 0)) (KP.succ0_m_freeClosed _ _ rfl rfl)
      (KP.succ0_delta_l ..)
      ⟨Fin.cases i (fun _ => κ), fun _ => i⟩ ⟨Fin.cases i (fun _ => k), fun _ => i⟩
      (Fin.cases (crit.fixed i next.predecessor_mem) (fun _ => crit.image))
    simp only [KP.succ0_sat_l Z.1] at transfer
    exact crit.moved (Structure.SuccessorOf.eq Z.1 next (transfer.mp next))
  refine ⟨crit.ordinal, ⟨ω, ed_critical_omega_l I Z hw emb tx ty crit⟩, fun i ik => ?_⟩
  obtain ⟨s, os, next⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) (crit.ordinal.mem ik)
  have sub : M.MemberSubset s κ := fun x hx => ((next x).mp hx).elim
    (fun xi => crit.ordinal.transitive i ik x xi)
    (fun eq => (Z.1.eq_of_same_members x i eq).symm ▸ ik)
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) os crit.ordinal with eq | sk | ks
  · exact (notSuccessor i (eq ▸ next)).elim
  · exact ⟨s, sk, next.predecessor_mem⟩
  · exact (KP.mem_irrefl_d (ZF.modelsKP Z) κ (sub κ ks)).elim

/-- 相对 Jensen 原层提供 frame 的全部选择和分离字段。 -/
theoremₛ je_jensen_shift_frame_l (Z : M.Models ZF)
    {ω A a X P Y Q j κ k : M.Domain} (hw : M.IsOmega ω) (oa : M.IsOrdinal a)
    (source : Ja_value_d A a X) (ty : M.TransitiveSet Y)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω X P Y Q j)
    (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X j κ k) :
    Dj_frame_d (ZF.modelsKP Z) κ X k Y j := by
  have tx := ja_value_trans_l (ZF.models_kpi_l Z) source
  have inject : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) j X Y := by
    obtain_dep ⟨_, _, _, _, _, _, e⟩ := emb
    exact e.1
  exact ⟨crit.image, inject, (ja_value_closed_l (ZF.models_kpi_l Z) oa source).1,
    fun dp cp ρ η par => spred_delta_l _ Z hw emb tx ty _ cp dp ρ η par,
    fun _ h => ja_separation_l Z oa source h,
    fun φ ρ => ja_uniform_l Z oa source crit.source crit.source φ ρ⟩

/-- Mω 原移位的非空切点为极限序数，无额外后继图假设。 -/
theoremₛ sharp4MOmega_original_cutpoint_limit_l (Z : M.Models ZF)
    {ω A a X P Y Q j κ k ξ : M.Domain} (hw : M.IsOmega ω) (oa : M.IsOrdinal a)
    (source : Ja_value_d A a X) (ty : M.TransitiveSet Y)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω X P Y Q j)
    (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X j κ k)
    (cut : Je_cutpoint_d X κ k j ξ) (ne : ∃ i, M.mem i ξ) : M.IsLimitOrdinal ξ := by
  have tx := ja_value_trans_l (ZF.models_kpi_l Z) source
  exact je_cutpoint_limit_l Z (je_jensen_shift_frame_l Z hw oa source ty emb crit)
    (je_critical_limit_l Z hw tx ty emb crit) crit.ordinal_image cut ne

/-- 普通后继闭性直接排除 Mω 原移位的后继序数切点。 -/
theoremₛ sharp4MOmega_original_cutpoint_not_successor_l (Z : M.Models ZF)
    {ω A a X P Y Q j κ k ξ η : M.Domain} (hw : M.IsOmega ω) (oa : M.IsOrdinal a)
    (source : Ja_value_d A a X) (ty : M.TransitiveSet Y)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω X P Y Q j)
    (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X j κ k)
    (cut : Je_cutpoint_d X κ k j ξ) : ¬ M.SuccessorOf ξ η := by
  have tx := ja_value_trans_l (ZF.models_kpi_l Z) source
  exact je_cutpoint_not_successor_l Z (je_jensen_shift_frame_l Z hw oa source ty emb crit)
    (je_critical_limit_l Z hw tx ty emb crit) crit.ordinal_image cut

/-- 原移位切点的极限性与同一顶超幂中的切点读回同时成立。 -/
theoremₛ sharp4MOmega_top_limit_cutpoint_l (Z : M.Models ZF)
    {ω A a X P R Y Q j κ k L q c C W ξ : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal a) (source : Ja_value_d A a X)
    (ty : M.TransitiveSet Y)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω X P Y Q j)
    (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X j κ k)
    (length : Ep_length_d Z ω κ L X R j Y q c C W) (oL : M.IsOrdinal L)
    (ξL : M.mem ξ L) (cut : Je_cutpoint_d X κ k j ξ) (ne : ∃ i, M.mem i ξ) :
    M.IsLimitOrdinal ξ ∧
      ∃ b d N i e κ', Ep_realizer_d Z ω X q b c C W d N i ∧
        Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X i κ κ' ∧
        (∀ η, M.mem η ξ → Rd_entry_d η η e) ∧ Je_cutpoint_d X κ κ' i ξ := by
  exact ⟨sharp4MOmega_original_cutpoint_limit_l Z hw oa source ty emb crit cut ne,
    sharp4MOmega_top_cutpoint_l Z hw (ja_value_trans_l (ZF.models_kpi_l Z) source)
      ty emb crit length oL ξL cut⟩

/-- 在已有源模型基数与 stock 条件下，非空原切点给出极限支撑的实际短因子。
因子图逐点固定支撑以下的序数，并把支撑界送到原扩张长度。 -/
theoremₛ je_jensen_limit_short_factor_l {N : Structure.{v}} (Z : M.Models ZF) (W : N.Models ZF)
    (e : N.Domain → M.Domain) (inj : Function.Injective e)
    (image : ∀ a y, M.mem y (e a) ↔ ∃ x, N.mem x a ∧ e x = y)
    {ν κ : N.Domain} {ω U a X lam Y j A G T H α : M.Domain}
    {P : M.Domain → Prop} {Q B : M.Domain}
    (wn : N.IsOmega ν) (card : N.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP W)) ν κ)
    (keep : ∀ g, M.mem g X → ∃ f, e f = g)
    (hw : M.IsOmega ω) (oa : M.IsOrdinal a) (lev : Ja_value_d U a X)
    (long : Dj_real_d (ZF.modelsKP Z) (e κ) X lam lam Y j A G T H)
    (olam : M.IsOrdinal lam) (cut : Je_cutpoint_d X (e κ) lam j α) (ne : ∃ ξ, M.mem ξ α)
    (pool : Dj_stock_d (e κ) A G P)
    (sq : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) Q (e κ) (e κ))
    (cq : P Q) (full : ∀ R, M.MemberSubset R Q → P R → M.mem R X)
    (cover : P B) (atB : M.MemberSubset A B) (κA : M.mem (e κ) A)
    (inside : M.MemberSubset (e κ) A) :
    M.IsLimitOrdinal α ∧
      ∃ V F k, Dj_real_d (ZF.modelsKP Z) (e κ) X lam α Y j A G V F ∧
        M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) k V T ∧
        (∀ x y, Rd_entry_d x y k ↔ Je_common_value_d α G F H x y) ∧
        (∀ x x' y y', Rd_entry_d x y k → Rd_entry_d x' y' k → (M.mem x x' ↔ M.mem y y')) ∧
        (∀ ξ, M.mem ξ α → Rd_entry_d ξ ξ k) ∧ Rd_entry_d α lam k := by
  have limN := ZF.infiniteCardinal_isLimitOrdinal W (kp_pair_l (ZF.modelsKP W)) wn
    (ZF.omega_cardinal_l (kp_pair_l (ZF.modelsKP W)) W wn) card
  have lim := (KP.kp_limit_image_l (ZF.modelsKP W) (ZF.modelsKP Z) e inj image).mp limN
  have limit := je_cutpoint_limit_l Z long.toDj_ext_d.toDj_frame_d lim olam cut ne
  exact ⟨limit, je_jensen_short_factor_l Z W e inj image wn card keep hw oa lev long olam cut ne
    pool sq cq full cover atB κA inside⟩

end YesMetaZFC.SetTheory.InnerModel

