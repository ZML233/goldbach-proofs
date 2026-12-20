import Conjectures.YesMetaSetTheory.DistributiveLrAdAbsoluteness.DistributiveRealPayoff
import Conjectures.YesMetaSetTheory.DistributiveLrAdAbsoluteness.SeedDefTransport
import YesMetaZFC.SetTheory.InnerModel.Relative.PayoffQuerySound

/-! # 可数分配扩张前后整个 L(ℝ) 的真值一致 -/

namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project Model.Forcing.Internal

universe u

variable {M : Structure.{u}} {P R z : M.Domain} {G : M.Domain → Prop}
variable (O : Cond_order_d M P R z) (Z : M.Models ZF) (generic : Generic_d M P R z G)

/-- 规范检查嵌入在两个 (lr_model_l Z)(ℝ) 间给出满的隶属同构，并保持所有公式。 -/
theorem distributive_lr_model_image_l {ω B S p : M.Domain}
    (seed : Lr_seed_d Z ω B S) (dist : Distributive_d (M := M) P R z ω) (hp : G p) :
    ∃ e : M.Domain → ((extension_l M Z P R z G)).Domain,
      (∀ x t, Check_d M p x t → Qval_d M P R z G t (e x)) ∧
      Lr_seed_d (preserves_zf_l O Z generic) (e ω) (e B) (e S) ∧
      (∀ b, ((extension_l M Z P R z G)).IsOrdinal b ↔ ∃ a, M.IsOrdinal a ∧ e a = b) ∧
      (∀ a U, M.IsOrdinal a →
        (Jrdef_value_d (kp_pair_l (ZF.modelsKP Z)) ω S a U ↔
          Jrdef_value_d (kp_pair_l (ZF.modelsKP (preserves_zf_l O Z generic))) (e ω) (e S) (e a) (e U))) ∧
      ∃ j : ((lr_model_l Z)).Domain → ((lr_model_l (preserves_zf_l O Z generic))).Domain,
        (∀ x, (j x).val = e x.val) ∧ Function.Injective j ∧ Function.Surjective j ∧
        (∀ x y, ((lr_model_l Z)).mem x y ↔ ((lr_model_l (preserves_zf_l O Z generic))).mem (j x) (j y)) ∧
        ∀ {n} (φ : Formula 1 n) (ρ : Env ((lr_model_l Z)) n),
          Formula.satisfies ρ φ ↔ Formula.satisfies (image_env_l j ρ) φ := by
  obtain ⟨e, checks, full, inj, ordinals⟩ := check_map_ordinals_l O Z generic hp
  have seedE := distributive_lr_seed_image_l O Z generic seed dist hp e inj full checks
  have source (x : M.Domain) :
      Lr_d Z x ↔ Jrdef_member_d (kp_pair_l (ZF.modelsKP Z)) ω S x :=
    (lr_iff_l Z seed x).trans (jrdef_member_iff_la_l Z seed.1.1 seed.2.1 x).symm
  have target (y : ((extension_l M Z P R z G)).Domain) :
      Lr_d (preserves_zf_l O Z generic) y ↔
        Jrdef_member_d (kp_pair_l (ZF.modelsKP (preserves_zf_l O Z generic))) (e ω) (e S) y :=
    (lr_iff_l (preserves_zf_l O Z generic) seedE y).trans (jrdef_member_iff_la_l (preserves_zf_l O Z generic) seedE.1.1 seedE.2.1 y).symm
  have members (y : ((extension_l M Z P R z G)).Domain) : Lr_d (preserves_zf_l O Z generic) y ↔ ∃ x, Lr_d Z x ∧ e x = y := by
    have transport := jrdef_member_image_l Z (preserves_zf_l O Z generic) e inj full (S := S) seed.1.1
      (fun b => (ordinals b).mp) y
    refine (target y).trans (transport.trans ?_)
    constructor
    · rintro ⟨x, hx, eq⟩
      exact ⟨x, (source x).mpr hx, eq⟩
    · rintro ⟨x, hx, eq⟩
      exact ⟨x, (source x).mp hx, eq⟩
  let j : ((lr_model_l Z)).Domain → ((lr_model_l (preserves_zf_l O Z generic))).Domain :=
    fun x => ⟨e x.val, (members (e x.val)).mpr ⟨x.val, x.property, rfl⟩⟩
  have ji : Function.Injective j := fun x y h =>
    Subtype.ext (inj (congrArg (fun b : ((lr_model_l (preserves_zf_l O Z generic))).Domain => b.val) h))
  have onto : Function.Surjective j := by
    intro y
    obtain ⟨x, hx, eq⟩ := (members y.val).mp y.property
    exact ⟨⟨x, hx⟩, Subtype.ext eq⟩
  have mem (x y : ((lr_model_l Z)).Domain) : ((lr_model_l Z)).mem x y ↔ ((lr_model_l (preserves_zf_l O Z generic))).mem (j x) (j y) :=
    (image_member_l e inj full (a := x.val) (b := y.val)).symm
  exact ⟨e, checks, seedE, ordinals, fun a U oa =>
      jrdef_value_image_iff_l Z (preserves_zf_l O Z generic) e inj full (S := S) (a := a) (U := U) seed.1.1 oa,
    j, fun _ => rfl, ji, onto, mem, fun φ ρ => formula_image_l j onto mem φ ρ⟩

private theorem lr_sentence_image_l {N : Structure.{u}} {N' : Structure.{u}}
    (j : N.Domain → N'.Domain)
    (truth : ∀ {n} (φ : Formula 1 n) (ρ : Env N n),
      Formula.satisfies ρ φ ↔ Formula.satisfies (image_env_l j ρ) φ)
    (sentence : Sentence) : N.SatisfiesSentence sentence ↔ N'.SatisfiesSentence sentence := by
  rw [Structure.satisfiesSentence_iff, Structure.satisfiesSentence_iff]
  constructor
  · intro h free
    obtain ⟨x⟩ := N.nonempty
    let ρ : Env N 0 := ⟨Fin.elim0, fun _ => x⟩
    let σ : Env N' 0 := ⟨Fin.elim0, free⟩
    have hp := (truth sentence.formula ρ).mp (h ρ.free)
    have agreement : (image_env_l j ρ).bound = σ.bound := funext fun i => Fin.elim0 i
    exact (Formula.closed_env_l _ sentence.freeClosed agreement).mp hp
  · intro h free
    let ρ : Env N 0 := ⟨Fin.elim0, free⟩
    let σ : Env N' 0 := ⟨Fin.elim0, (image_env_l j ρ).free⟩
    have agreement : (image_env_l j ρ).bound = σ.bound := funext fun i => Fin.elim0 i
    exact (truth sentence.formula ρ).mpr
      ((Formula.closed_env_l _ sentence.freeClosed agreement).mpr (h σ.free))

include O generic in
/-- 取 AD 为公式消费者，比较地模型和扩张中各自的实际 (lr_model_l Z)(ℝ)。 -/
theorem distributive_lr_ad_absolute_l {ω B S p : M.Domain}
    (seed : Lr_seed_d Z ω B S) (dist : Distributive_d (M := M) P R z ω) (hp : G p) :
    M.SatisfiesSentence Axioms.lr_ad ↔ ((extension_l M Z P R z G)).SatisfiesSentence Axioms.lr_ad := by
  obtain ⟨_, _, _, _, _, j, _, _, _, _, truth⟩ :=
    distributive_lr_model_image_l O Z generic seed dist hp
  exact (lr_ad_axiom_sat_l Z).trans
    ((lr_sentence_image_l j truth Axioms.ad_axiom).trans (lr_ad_axiom_sat_l (preserves_zf_l O Z generic)).symm)

end YesMetaZFC.SetTheory.InnerModel.Relative
