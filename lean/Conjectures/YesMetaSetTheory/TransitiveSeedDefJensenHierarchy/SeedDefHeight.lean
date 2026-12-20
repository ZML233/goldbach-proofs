import Conjectures.YesMetaSetTheory.TransitiveSeedDefJensenHierarchy.SeedDefOrdinals
import YesMetaZFC.SetTheory.CumulativeFunction
import YesMetaZFC.SetTheory.Ord.Arithmetic.Comparison

/-! # 传递种子 Def 层的精确序数高度 -/

namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

include Z in
/-- 传递载体中的全部序数构成背景模型内的实际序数。 -/
theoremₛ jrdef_seed_height_l {S : M.Domain} (tr : M.TransitiveSet S) :
    ∃ θ, M.IsOrdinal θ ∧ ∀ x, M.mem x θ ↔ M.mem x S ∧ M.IsOrdinal x := by
  let f : Formula 1 1 := KP.ord0_m .newest
  let cf : f.FreeClosed := KP.ord0_m_freeClosed _ rfl
  let φ : UnarySchema 0 := ⟨closedₛ[cf] f⟩
  let ρ : Env M 0 := ⟨Fin.elim0, fun _ => S⟩
  obtain ⟨θ, hθ⟩ := ZF.separation_exists_d Z φ ρ S
  have cut (x : M.Domain) : M.mem x θ ↔ M.mem x S ∧ M.IsOrdinal x :=
    (hθ x).trans (and_congr_right fun _ =>
      (UnarySchema.read_open f cf ρ x).trans (KP.ord0_sat_l (ZF.modelsKP Z) _ .newest))
  obtain ⟨r, V, rank, sv⟩ := ZF.v_cover_l ((kp_pair_l (ZF.modelsKP Z))) Z S
  have sub : M.MemberSubset θ r := fun x hx =>
    ZF.v_ordinal_height_l Z rank ((cut x).mp hx).2
      (v_transitive_l ((kp_pair_l (ZF.modelsKP Z))) rank S sv x ((cut x).mp hx).1)
  have tθ : M.TransitiveSet θ := by
    intro x hx y hy
    obtain ⟨xs, ox⟩ := (cut x).mp hx
    exact (cut y).mpr ⟨tr x xs y hy, ox.mem hy⟩
  exact ⟨θ, (v_ordinal_l ((kp_pair_l (ZF.modelsKP Z))) rank).of_transitive_subset sub tθ, cut⟩

private theoremₛ jdef_height_in_successor_l {ω U D θ : M.Domain} (hw : M.IsOmega ω)
    (tr : M.TransitiveSet U) (step : Jdef_step_d ((kp_pair_l (ZF.modelsKP Z))) ω U D)
    (cut : ∀ x, M.mem x θ ↔ M.mem x U ∧ M.IsOrdinal x) :
    M.mem θ D := by
  by_cases ne : Nonempty {x : M.Domain // M.mem x U}
  · have witness := ne
    obtain ⟨u⟩ := witness
    let ρ : Env (rt_model_l U ne) 0 := ⟨Fin.elim0, fun _ => u⟩
    refine jdef_delta_mem_l Z hw tr step ne (KP.ord0_m .newest)
      (KP.ord0_m_freeClosed _ rfl) (KP.ord0_delta_l _) ρ (fun x => ?_)
    have read : Formula.satisfies ((image_env_l (N := M) Subtype.val ρ).push x)
        (KP.ord0_m .newest) ↔ M.IsOrdinal x :=
      KP.ord0_sat_l (ZF.modelsKP Z) _ .newest
    exact (cut x).trans ⟨fun ⟨xu, ox⟩ => ⟨xu, read.mpr ox⟩,
      fun ⟨xu, hx⟩ => ⟨xu, read.mp hx⟩⟩
  · have sub : M.MemberSubset θ U := fun x hx => ((cut x).mp hx).1
    exact (step θ).mpr ⟨sub, Or.inl fun x hx => ne ⟨⟨x, sub x hx⟩⟩⟩

private theorem jdef_successor_ordinals_l {ω U D θ x : M.Domain} (hw : M.IsOmega ω)
    (tr : M.TransitiveSet U) (step : Jdef_step_d ((kp_pair_l (ZF.modelsKP Z))) ω U D)
    (oθ : M.IsOrdinal θ) (ox : M.IsOrdinal x)
    (cut : ∀ y, M.mem y θ ↔ M.mem y U ∧ M.IsOrdinal y) :
    M.mem x D ↔ M.mem x θ ∨ x = θ := by
  constructor
  · intro hx
    have sub : M.MemberSubset x θ := fun y hy =>
      (cut y).mpr ⟨((step x).mp hx).1 y hy, ox.mem hy⟩
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) ox oθ with eq | lt | gt
    · exact Or.inr eq
    · exact Or.inl lt
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) θ (sub θ gt)).elim
  · rintro (h | rfl)
    · exact (jdef_transitive_l Z hw tr step).1 x ((cut x).mp h).1
    · exact jdef_height_in_successor_l Z hw tr step cut

/-- 若传递种子的序数高度为 θ，则第 a 个 Def 层的序数高度恰为 θ＋a。
    在背景模型内部用层值与序数加法的对象语言公式进行归纳。 -/
theoremₛ jrdef_value_height_l {ω S θ a U δ : M.Domain}
    (hw : M.IsOmega ω) (tr : M.TransitiveSet S) (oθ : M.IsOrdinal θ)
    (seed : ∀ x, M.mem x θ ↔ M.mem x S ∧ M.IsOrdinal x) (oa : M.IsOrdinal a)
    (hU : Jrdef_value_d ((kp_pair_l (ZF.modelsKP Z))) ω S a U) (sum : M.IsOrdinalAddition ((kp_pair_l (ZF.modelsKP Z))) δ θ a) :
    ∀ x, M.mem x δ ↔ M.mem x U ∧ M.IsOrdinal x := by
  let value : Formula 1 6 :=
    jrdef_value_m (C := kpair_convention_l) (.bound 4) (.bound 5) (.bound 2) .newest
  let add : Formula 1 6 := Formula.isOrdinalAddition kpair_convention_l (.bound 1) (.bound 3) (.bound 2)
  let height : Formula 1 6 := .forallE (.iff (.mem .newest (.bound 2))
    (.conj (.mem .newest (.bound 1)) (KP.ord0_m .newest)))
  have cv : value.FreeClosed := jrdef_value_m_freeClosed _ _ _ _ rfl rfl rfl rfl
  have ca : add.FreeClosed := Formula.isOrdinalAddition_freeClosed _ _ _ _ rfl rfl rfl
  have ch : height.FreeClosed := ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, KP.ord0_m_freeClosed _ rfl⟩
  let body : Formula 1 4 := .imp (KP.ord0_m .newest)
    (.forallE (.forallE (.imp value (.imp add height))))
  have closed : body.FreeClosed := ⟨KP.ord0_m_freeClosed _ rfl, cv, ca, ch⟩
  let φ : UnarySchema 3 := ⟨closedₛ[closed] body⟩
  let ρ : Env M 3 := ⟨Fin.cases θ (Fin.cases ω (fun _ => S)), fun _ => S⟩
  have read (b : M.Domain) : φ.denote ρ b ↔
      (M.IsOrdinal b → ∀ ξ V, Jrdef_value_d ((kp_pair_l (ZF.modelsKP Z))) ω S b V → M.IsOrdinalAddition ((kp_pair_l (ZF.modelsKP Z))) ξ θ b →
        ∀ x, M.mem x ξ ↔ M.mem x V ∧ M.IsOrdinal x) := by
    refine (UnarySchema.read_open body closed ρ b).trans ?_
    simp only [body, value, add, height, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
      Formula.satisfies_iff_iff, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff,
      KP.ord0_sat_l (ZF.modelsKP Z), jrdef_value_sat_l ((kp_pair_l (ZF.modelsKP Z))) Z.1,
      Formula.satisfies_isOrdinalAddition_iff ((kp_pair_l (ZF.modelsKP Z))) Z.1] <;> rfl
  have step (b : M.Domain) (ih : ∀ c, M.mem c b → φ.denote ρ c) : φ.denote ρ b := by
    apply (read b).mpr
    intro ob ξ V hV addξ x
    have oξ := ZF.ordinalAddition_isOrdinal Z ((kp_pair_l (ZF.modelsKP Z))) oθ ob addξ
    have unpack := ZF.ordinalAddition_mem_iff Z ((kp_pair_l (ZF.modelsKP Z))) (value := x) ob addξ
    have equation := jrdef_value_equation_l Z hV x
    constructor
    · intro hx
      have ox := oξ.mem hx
      refine ⟨equation.mpr ?_, ox⟩
      rcases unpack.mp hx with low | ⟨c, cb, addx⟩
      · exact .inl ((seed x).mp low).1
      · have oc := ob.mem cb
        obtain ⟨W, hW⟩ := jrdef_value_exists_l Z ω S oc
        obtain ⟨E, hE⟩ := jdef_exists_l Z ω W
        have cut := (read c).mp (ih c cb) oc x W hW addx
        exact .inr ⟨c, W, E, cb, hW, hE,
          jdef_height_in_successor_l Z hw (jrdef_value_trans_l Z hw tr hW) hE cut⟩
    · rintro ⟨hx, ox⟩
      rcases equation.mp hx with xs | ⟨c, W, E, cb, hW, hE, xe⟩
      · exact unpack.mpr (.inl ((seed x).mpr ⟨xs, ox⟩))
      · have oc := ob.mem cb
        obtain ⟨η, addη, _⟩ := ZF.ordinalAddition_existsUnique Z ((kp_pair_l (ZF.modelsKP Z))) θ oc
        have oη := ZF.ordinalAddition_isOrdinal Z ((kp_pair_l (ZF.modelsKP Z))) oθ oc addη
        have cut := (read c).mp (ih c cb) oc η W hW addη
        have ηξ : M.mem η ξ :=
          (ZF.ordinalAddition_mem_iff Z ((kp_pair_l (ZF.modelsKP Z))) ob addξ).mpr (.inr ⟨c, cb, addη⟩)
        rcases (jdef_successor_ordinals_l Z hw (jrdef_value_trans_l Z hw tr hW) hE oη ox cut).mp xe with lt | eq
        · exact oξ.transitive η ηξ x lt
        · exact eq.symm ▸ ηξ
  exact (read a).mp ((KPi.models_iff_l.mp (ZF.models_kpi_l Z)).2 φ ρ step a) oa δ U hU sum

end YesMetaZFC.SetTheory.InnerModel.Relative
