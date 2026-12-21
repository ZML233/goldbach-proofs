import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ExtenderClosure
import YesMetaZFC.SetTheory.InnerModel.Recursion.Injection
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Length
import Conjectures.YesMetaSetTheory.SharpMomegaJensenIscLimitCutpoints.SuccessorCutpoint

theorem Conjectures.YesMetaSetTheory.SharpMomegaJensenIscLimitCutpoints :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let K := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l K
  let isCut := fun (X κ k j ξ : M.Domain) =>
    M.mem ξ k ∧
      ∀ f, M.mem f X → YesMetaZFC.SetTheory.InnerModel.Fn0_d κ κ f →
        ∀ g, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d f g j →
          ∀ i, M.mem i ξ →
            ∀ v, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i v g → M.mem v ξ
  (∀ {ω A a X P R Y Q j κ k L q c C W ξ : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal a)
    (source : YesMetaZFC.SetTheory.InnerModel.Ja_value_d A a X)
    (ty : M.TransitiveSet Y)
    (emb : YesMetaZFC.SetTheory.Internal.Spred_emb_d I ω X P Y Q j)
    (crit : YesMetaZFC.SetTheory.LargeCardinal.Wd_crit_d I X j κ k)
    (length : YesMetaZFC.SetTheory.LargeCardinal.Ep_length_d Z ω κ L X R j Y q c C W)
    (oL : M.IsOrdinal L) (ξL : M.mem ξ L)
    (cut : isCut X κ k j ξ) (ne : ∃ i, M.mem i ξ),
      M.IsLimitOrdinal ξ ∧
        ∃ b d N i e κ',
          YesMetaZFC.SetTheory.LargeCardinal.Ep_realizer_d Z ω X q b c C W d N i ∧
          YesMetaZFC.SetTheory.LargeCardinal.Wd_crit_d I X i κ κ' ∧
          (∀ η, M.mem η ξ → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d η η e) ∧
          isCut X κ κ' i ξ) ∧
  (∀ {N : YesMetaZFC.SetTheory.Structure} (W : N.Models YesMetaZFC.SetTheory.ZF)
    (e : N.Domain → M.Domain) (inj : Function.Injective e)
    (image : ∀ a y, M.mem y (e a) ↔ ∃ x, N.mem x a ∧ e x = y)
    {ν κ : N.Domain} {ω U a X lam Y j A G T H α : M.Domain}
    {P : M.Domain → Prop} {Q B : M.Domain}
    (wn : N.IsOmega ν)
    (card : N.IsInfiniteCardinal
      (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP W)) ν κ)
    (keep : ∀ g, M.mem g X → ∃ f, e f = g)
    (hw : M.IsOmega ω) (oa : M.IsOrdinal a)
    (lev : YesMetaZFC.SetTheory.InnerModel.Ja_value_d U a X)
    (long : YesMetaZFC.SetTheory.InnerModel.Dj_real_d K (e κ) X lam lam Y j A G T H)
    (olam : M.IsOrdinal lam) (cut : isCut X (e κ) lam j α) (ne : ∃ ξ, M.mem ξ α)
    (pool : YesMetaZFC.SetTheory.InnerModel.Dj_stock_d (e κ) A G P)
    (sq : M.IsCartesianProduct I Q (e κ) (e κ))
    (cq : P Q) (full : ∀ R, M.MemberSubset R Q → P R → M.mem R X)
    (cover : P B) (atB : M.MemberSubset A B) (κA : M.mem (e κ) A)
    (inside : M.MemberSubset (e κ) A),
      M.IsLimitOrdinal α ∧
        ∃ V F k, YesMetaZFC.SetTheory.InnerModel.Dj_real_d K (e κ) X lam α Y j A G V F ∧
          M.IsSetInjectionFromTo I k V T ∧
          (∀ x y, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y k ↔
            ∃ f, M.mem f G ∧ ∃ ξ, M.mem ξ α ∧
              YesMetaZFC.SetTheory.InnerModel.Dj_realize_d F f ξ x ∧
              YesMetaZFC.SetTheory.InnerModel.Dj_realize_d H f ξ y) ∧
          (∀ x x' y y', YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y k →
            YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x' y' k →
              (M.mem x x' ↔ M.mem y y')) ∧
          (∀ ξ, M.mem ξ α → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d ξ ξ k) ∧
          YesMetaZFC.SetTheory.InnerModel.Rd_entry_d α lam k) := by
  intro M Z
  dsimp only
  constructor
  · simpa only [YesMetaZFC.SetTheory.InnerModel.Je_cutpoint_d] using
      (@YesMetaZFC.SetTheory.InnerModel.sharp4MOmega_top_limit_cutpoint_l M Z)
  · intro N
    simpa only [YesMetaZFC.SetTheory.InnerModel.Je_cutpoint_d,
      YesMetaZFC.SetTheory.InnerModel.Je_common_value_d] using
      (@YesMetaZFC.SetTheory.InnerModel.je_jensen_limit_short_factor_l M N Z)
