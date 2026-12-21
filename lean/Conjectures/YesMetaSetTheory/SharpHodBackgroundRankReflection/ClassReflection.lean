import YesMetaZFC.Model.SetTheory.LevyReflection
import YesMetaZFC.Model.SetTheory.Source.ClosureSyntax
import YesMetaZFC.SetTheory.InnerModel.HOD.Choice
import YesMetaZFC.SetTheory.InnerModel.HOD.Models

/-! # 全 HOD 的有限公式反射

在 HOD 的 ZF 结构中选取反射层，再识别其累积层与背景秩层的交。
-/
namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 内部累积层逐层保留背景秩界，子集量词由遗传闭性在两侧搬运。 -/
private theorem hb_rank_compare_l {z : M.Domain} (wf : WellFounded M.mem)
    {α X : (hb_model_l Z z).Domain}
    (rank : V_d (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z z))) α X) :
    ∃ V, V_d (kp_pair_l (ZF.modelsKP Z)) α.val V ∧
      ∀ x : (hb_model_l Z z).Domain, M.mem x.val X.val ↔ M.mem x.val V := by
  let N := hb_model_l Z z
  let ZN := hb_model_zf_l Z z
  let J := kp_pair_l (ZF.modelsKP ZN)
  have ordinal (a : N.Domain) : N.IsOrdinal a ↔ M.IsOrdinal a.val := by
    let ρ : Env N 1 := ⟨fun _ => a, fun _ => a⟩
    exact (KP.ord0_sat_l (ZF.modelsKP ZN) ρ .newest).symm.trans
      ((ha_model_delta_l Z false z (KP.ord0_delta_l .newest) ρ).trans
        (KP.ord0_sat_l (ZF.modelsKP Z) (image_env_l Subtype.val ρ) .newest))
  have wfN : WellFounded N.mem := InvImage.wf (fun x : N.Domain => x.val) wf
  have compare (a : N.Domain) : ∀ X : N.Domain, V_d J a X →
      ∃ V, V_d (kp_pair_l (ZF.modelsKP Z)) a.val V ∧ ∀ x : N.Domain, M.mem x.val X.val ↔ M.mem x.val V := by
    induction a using wfN.induction with
    | h a ih =>
      intro X hX
      have oa := v_ordinal_l J hX
      obtain ⟨V, hV⟩ := ZF.v_exists_l (kp_pair_l (ZF.modelsKP Z)) Z ((ordinal a).mp oa)
      refine ⟨V, hV, fun x => ⟨?_, ?_⟩⟩
      · intro xX
        obtain ⟨b, Y, ba, hY, sub⟩ := (ZF.v_unfold_l J ZN hX x).mp xX
        obtain ⟨W, hW, agree⟩ := ih b ba Y hY
        refine (ZF.v_unfold_l (kp_pair_l (ZF.modelsKP Z)) Z hV x.val).mpr ⟨b.val, W, ba, hW, ?_⟩
        intro y hy
        let t : N.Domain := ⟨y, ha_trans_l x.property hy⟩
        exact (agree t).mp (sub t hy)
      · intro xV
        obtain ⟨b, W, ba, hW, sub⟩ := (ZF.v_unfold_l (kp_pair_l (ZF.modelsKP Z)) Z hV x.val).mp xV
        let c : N.Domain := ⟨b, ha_trans_l a.property ba⟩
        have ca : N.mem c a := ba
        obtain ⟨Y, hY⟩ := ZF.v_exists_l J ZN (oa.mem ca)
        obtain ⟨U, hU, agree⟩ := ih c ca Y hY
        have eq : W = U := ZF.v_unique_l (kp_pair_l (ZF.modelsKP Z)) Z hW hU
        refine (ZF.v_unfold_l J ZN hX x).mpr ⟨c, Y, ca, hY, ?_⟩
        intro y hy
        exact (agree y).mpr (eq ▸ sub y.val hy)
  exact compare α X rank

/-- 在任意给定序数以上，存在一个 HOD 秩截段，对给定有限公式族及其全部截段内参数反射真值。 -/
theorem hod_finite_rank_reflection_l (wf : WellFounded M.mem)
    {β : M.Domain} (oβ : M.IsOrdinal β) (Φ : List Lr_formula) :
    ∃ δ V X, V_d (kp_pair_l (ZF.modelsKP Z)) δ V ∧ M.IsLimitOrdinal δ ∧ M.mem β δ ∧ Hod_d X ∧
      ∃ cut : ∀ x, M.mem x X ↔ M.mem x V ∧ Hod_d x,
        ∀ (ne : Nonempty {x : M.Domain // M.mem x X}) (q : Lr_formula), q ∈ Φ →
          ∀ ρ : Env (rt_model_l X ne) q.1,
            Formula.satisfies ρ q.2.val ↔
              Formula.satisfies (image_env_l (N := (hod_model_l Z)) (fun x : (rt_model_l X ne).Domain =>
                (⟨x.val, ((cut x.val).mp x.property).2⟩ : ((hod_model_l Z)).Domain)) ρ) q.2.val := by
  obtain ⟨z, empty⟩ := KP.exists_empty (ZF.modelsKP Z)
  have oz : M.IsOrdinal z := Structure.IsOrdinal.of_no_members empty
  let N := hb_model_l Z z
  let ZN := hb_model_zf_l Z z
  let J := kp_pair_l (ZF.modelsKP ZN)
  have same (x : M.Domain) : Hb_d z x ↔ Hod_d x := hb_ordinal_parameter_l Z oz
  let e (x : ((hod_model_l Z)).Domain) : N.Domain := ⟨x.val, (same x.val).mpr x.property⟩
  have onto : Function.Surjective e := by
    intro y
    exact ⟨⟨y.val, (same y.val).mp y.property⟩, Subtype.ext rfl⟩
  let B : N.Domain := e ⟨β, hod_ordinal_l Z oβ⟩
  obtain ⟨a, Y, hY, limit, BY, reflect⟩ := ZF.lr_finite_l J ZN Φ B
  obtain ⟨V, hV, compare⟩ := hb_rank_compare_l Z wf hY
  have cut (x : M.Domain) : M.mem x Y.val ↔ M.mem x V ∧ Hod_d x := by
    constructor
    · intro hx
      have h := ha_trans_l Y.property hx
      exact ⟨(compare ⟨x, h⟩).mp hx, (same x).mp h⟩
    · rintro ⟨hx, hH⟩
      exact (compare (e ⟨x, hH⟩)).mpr hx
  have lim : M.IsLimitOrdinal a.val := by
    refine ⟨v_ordinal_l (kp_pair_l (ZF.modelsKP Z)) hV, ?_, ?_⟩
    · obtain ⟨b, ba⟩ := limit.2.1
      exact ⟨b.val, ba⟩
    · intro b ba
      obtain ⟨c, ca, bc⟩ := limit.2.2 ⟨b, ha_trans_l a.property ba⟩ ba
      exact ⟨c.val, ca, bc⟩
  have above : M.mem β a.val := ZF.v_ordinal_height_l Z hV oβ ((compare B).mp BY)
  refine ⟨a.val, V, Y.val, hV, lim, above, (same Y.val).mp Y.property, cut, ?_⟩
  intro ne q hq ρ
  let L := rt_model_l Y.val ne
  let nn : Nonempty {x : N.Domain // N.mem x Y} := ⟨⟨B, BY⟩⟩
  let S := rt_model_l Y nn
  let i (x : L.Domain) : ((hod_model_l Z)).Domain := ⟨x.val, ((cut x.val).mp x.property).2⟩
  let k (x : L.Domain) : S.Domain := ⟨e (i x), x.property⟩
  have ontoK : Function.Surjective k := by
    intro y
    exact ⟨⟨y.val.val, y.property⟩, Subtype.ext (Subtype.ext rfl)⟩
  let θ : Env S q.1 := image_env_l k ρ
  let η : Env N q.1 := image_env_l e (image_env_l i ρ)
  have hi : ∀ j, N.mem (η.bound j) Y := fun j => (ρ.bound j).property
  have read := sc_relative_sat_l (v_transitive_l J hY) nn q.2.val q.2.property
    θ (η.push Y) .newest (fun j => .bound j.succ) rfl (fun _ => rfl)
  exact (formula_image_l k ontoK (fun _ _ => Iff.rfl) q.2.val ρ).trans
    (read.symm.trans ((reflect q hq η hi).symm.trans
      (formula_image_l e onto (fun _ _ => Iff.rfl) q.2.val (image_env_l i ρ)).symm))

end YesMetaZFC.SetTheory.InnerModel
