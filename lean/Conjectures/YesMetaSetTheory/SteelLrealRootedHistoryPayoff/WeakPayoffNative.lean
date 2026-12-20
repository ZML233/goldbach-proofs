import Conjectures.YesMetaSetTheory.WeakBranchCoanalyticPayoff.WeakPayoffInnerModel
import Conjectures.YesMetaSetTheory.WeakBranchCoanalyticPayoff.WeakPayoffCoanalytic
import YesMetaZFC.SetTheory.Pmax.Parameter.HCLR
import YesMetaZFC.SetTheory.Card.FiniteSequenceCountable

/-! # 实际 L(ℝ) 中的直极限良基性收益 -/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal Relative Descriptive Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 直极限良基性收益的余解析证书在实际 (InnerModel.Relative.lr_model_l Z)(ℝ) 内产生。
    同一套实数和自然数配对在背景中逐项判断同一收益。 -/
theorem lr_wlp_native_coanalytic_l {ω B S : M.Domain} (seed : Lr_seed_d Z ω B S) :
    ∃ w b A J z o U : ((InnerModel.Relative.lr_model_l Z)).Domain,
      w.val = ω ∧ b.val = B ∧ Baire_d (kp_pair_l (ZF.modelsKP (InnerModel.Relative.lr_model_zf_l Z))) w b ∧ Fseq_space_d (kp_pair_l (ZF.modelsKP (InnerModel.Relative.lr_model_zf_l Z))) w w A ∧
      Npair_d (kp_pair_l (ZF.modelsKP (InnerModel.Relative.lr_model_zf_l Z))) w J ∧ Coan_d (kp_pair_l (ZF.modelsKP (InnerModel.Relative.lr_model_zf_l Z))) w A b J U ∧ Npair_d (kp_pair_l (ZF.modelsKP Z)) ω J.val ∧
      M.mem z.val ω ∧ M.mem o.val ω ∧ o.val ≠ z.val ∧
      ∀ p, M.mem p U.val ↔ M.mem p B ∧ Wlp_wins_d (kp_pair_l (ZF.modelsKP Z)) ω B J.val z.val o.val p := by
  let k := ZF.modelsKP Z
  let k₀ := ZF.modelsKP (InnerModel.Relative.lr_model_zf_l Z)
  let e : ((InnerModel.Relative.lr_model_l Z)).Domain → M.Domain := Subtype.val
  have inj : Function.Injective e := fun _ _ h => Subtype.ext h
  have full : ∀ a y, M.mem y (e a) ↔ ∃ b, ((InnerModel.Relative.lr_model_l Z)).mem b a ∧ e b = y :=
    Pmax.lr_inclusion_full_l Z
  obtainₛ w, hw := ⟪ωₛ[(InnerModel.Relative.lr_model_l Z)]⟫ via (InnerModel.Relative.lr_model_zf_l Z)
  have ew : e w = ω := KP.kp_omega_image_eq_l k₀ k e inj full hw seed.1.1
  let b : ((InnerModel.Relative.lr_model_l Z)).Domain := ⟨B, (lr_iff_l Z seed B).mpr (lr_reals_in_seed_l Z seed)⟩
  have space : Baire_d (kp_pair_l (ZF.modelsKP (InnerModel.Relative.lr_model_zf_l Z))) w b := by
    refine ⟨hw, fun r => ?_⟩
    change M.mem (e r) B ↔ ((InnerModel.Relative.lr_model_l Z)).IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (InnerModel.Relative.lr_model_zf_l Z))) r w w
    rw [seed.1.2 (e r), ← ew]
    let ρ : Env ((InnerModel.Relative.lr_model_l Z)) 3 := ⟨fun i => [w, w, r].get i, fun _ => w⟩
    have fn : Fn0_d w w r ↔ Fn0_d (e w) (e w) (e r) :=
      (fn0_sat_l ((InnerModel.Relative.lr_model_zf_l Z)).1 ρ (.bound 0) (.bound 1) (.bound 2)).symm.trans
        ((delta0_image_l e inj full (fn0_delta_l ..) ρ).trans
          (fn0_sat_l Z.1 (image_env_l e ρ) (.bound 0) (.bound 1) (.bound 2)))
    exact ⟨fun hr => fn0_function_l k₀ (fn.mpr (fn0_of_function_l k hr)),
      KP.kp_function_from_to_image_l k₀ k e inj full⟩
  obtain ⟨f, ident⟩ := ZF.exists_identityBijection (InnerModel.Relative.lr_model_zf_l Z) (kp_pair_l (ZF.modelsKP (InnerModel.Relative.lr_model_zf_l Z))) w
  obtain ⟨A, finite, count⟩ := ZF.fseq_countable_space_l (kp_pair_l (ZF.modelsKP (InnerModel.Relative.lr_model_zf_l Z))) (InnerModel.Relative.lr_model_zf_l Z) hw ⟨f, ident.1⟩
  obtain ⟨J, pairing⟩ := npair_exists_l (kp_pair_l (ZF.modelsKP (InnerModel.Relative.lr_model_zf_l Z))) (InnerModel.Relative.lr_model_zf_l Z) hw
  obtain ⟨z, empty, zw⟩ := hw.1.1
  obtain ⟨o, next, ow⟩ := hw.1.2 z zw
  obtain ⟨U, payoff⟩ := wlp_payoff_exists_l (InnerModel.Relative.lr_model_zf_l Z) w b J z o
  have inner : Coan_d (kp_pair_l (ZF.modelsKP (InnerModel.Relative.lr_model_zf_l Z))) w A b J U := wlp_payoff_coanalytic_l (InnerModel.Relative.lr_model_zf_l Z) space finite count pairing zw ow payoff
  have pairImage : Npair_d (kp_pair_l (ZF.modelsKP Z)) (e w) (e J) := by
    obtain ⟨P, product, bij⟩ := pairing
    exact ⟨e P, image_product_l (hEM := k₀.1) (hPM := KP.exists_pair k₀)
      (hEN := k.1) (hPN := KP.exists_pair k) e inj full product,
      KP.kp_bijection_image_l k₀ k e inj full bij⟩
  have haz : M.mem z.val ω := ew ▸ (show M.mem (e z) (e w) from zw)
  have hao : M.mem o.val ω := ew ▸ (show M.mem (e o) (e w) from ow)
  have different : o.val ≠ z.val := by
    intro eq
    have same : o = z := Subtype.ext eq
    exact empty z (same ▸ next.predecessor_mem)
  have win (r : ((InnerModel.Relative.lr_model_l Z)).Domain) :
      Wlp_wins_d (kp_pair_l (ZF.modelsKP (InnerModel.Relative.lr_model_zf_l Z))) w b J z o r ↔ Wlp_wins_d (kp_pair_l (ZF.modelsKP Z)) ω B J.val z.val o.val r.val := by
    have read := wlp_wins_image_l k₀ k e inj full (ω := w) (B := b) (J := J) (z := z) (o := o) (p := r)
    rw [ew] at read
    exact read
  refine ⟨w, b, A, J, z, o, U, ew, rfl, space, finite, pairing, inner,
    ew ▸ pairImage, haz, hao, different, fun p => ⟨?_, ?_⟩⟩
  · intro pU
    obtain ⟨r, hr, rfl⟩ := (full U p).mp pU
    obtain ⟨rb, winning⟩ := (payoff r).mp hr
    exact ⟨rb, (win r).mp winning⟩
  · rintro ⟨pB, pw⟩
    obtain ⟨r, rb, rfl⟩ := (full b p).mp pB
    exact (full U (e r)).mpr ⟨r, (payoff r).mpr ⟨rb, (win r).mpr pw⟩, rfl⟩

end YesMetaZFC.SetTheory.LargeCardinal
