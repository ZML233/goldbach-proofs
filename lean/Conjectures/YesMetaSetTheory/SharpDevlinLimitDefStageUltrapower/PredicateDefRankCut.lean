import Conjectures.YesMetaSetTheory.SharpDevlinLimitDefStageUltrapower.PredicateDefValueSyntax
import Conjectures.YesMetaSetTheory.SharpDevlinLimitDefStageUltrapower.PredicateDefRankBound
import YesMetaZFC.Model.SetTheory.LevyReflection.Closure

/-! # 同时满足有限见证查询的带谓词 Def 秩切片 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
variable {n : Nat} (P : UnarySchema n) (ρ : Env M n)

/-- 属于某个实际带谓词 Def 层的对象。 -/
def Jpdef_member_d {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    (P : UnarySchema n) (ρ : Env M n) (ω x : M.Domain) : Prop :=
  ∃ a U, M.IsOrdinal a ∧ Jpdef_value_d I P ρ ω a U ∧ M.mem x U

private noncomputable def jpdef_occurrence_m (P : UnarySchema n) : Formula 1 (n + 3) :=
  .conj (KP.ord0_m .newest) (.existsE (.conj
    (jpdef_value_m (𝒞 := kpair_convention_l) P (fun i => .bound i.succ.succ.succ.succ)
      (.bound 3) (.bound 1) .newest) (.mem (.bound 2) .newest)))

private theoremₛ jpdef_occurrence_closed_l :
    (jpdef_occurrence_m P).FreeClosed :=
  ⟨KP.ord0_m_freeClosed _ rfl,
    jpdef_value_m_freeClosed P _ _ _ _ (fun _ => rfl) rfl rfl rfl, ⟨rfl, rfl⟩⟩

private noncomputable def jpdef_occurrence_s : UnarySchema (n + 2) :=
  ⟨closedₛ[jpdef_occurrence_closed_l P] jpdef_occurrence_m P⟩

private theoremₛ jpdef_occurrence_sat_l (ω x a : M.Domain) :
    (jpdef_occurrence_s P).denote ((ρ.push ω).push x) a ↔
      M.IsOrdinal a ∧ ∃ U, Jpdef_value_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω a U ∧ M.mem x U := by
  simp only [jpdef_occurrence_s, schema_read, jpdef_occurrence_m, Formula.satisfies_conj_iff,
    Formula.satisfies_exists_iff, Formula.satisfies_mem_iff, KP.ord0_sat_l (ZF.modelsKP Z),
    jpdef_value_sat_l ((kp_pair_l (ZF.modelsKP Z))) Z.1]
  rfl

/-- 存在任意高的背景极限秩层，其在 Def 并类中的部分正是同序数的 Def 层。
    在该背景秩层上同时实现给定的全部有限见证查询。 -/
theoremₛ jpdef_rank_cut_zf_l {ω : M.Domain}
    (hw : M.IsOmega ω) (Φ : Lr_family) (A : M.Domain) {m}
    (parameters : Fin m → M.Domain) :
    ∃ r V D, V_d ((kp_pair_l (ZF.modelsKP Z))) r V ∧ M.IsLimitOrdinal r ∧ M.mem A V ∧
      (∀ i, M.mem (parameters i) V) ∧ Jpdef_value_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω r D ∧
      (∀ x, M.mem x D ↔ M.mem x V ∧ Jpdef_member_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω x) ∧ Lr_step_d Φ V V := by
  let items := A :: ω :: (List.ofFn ρ.bound ++ List.ofFn parameters)
  obtain_dep ⟨C, all⟩ := kp_finite_cover_l (ZF.modelsKP Z) items
  let q : Σ j, UnarySchema j := ⟨n + 2, jpdef_occurrence_s P⟩
  obtain_dep ⟨r, V, rank, lim, cv, close⟩ :=
    ZF.lr_closed_layer_l ((kp_pair_l (ZF.modelsKP Z))) Z hw (q :: Φ) C
  have inside (x : M.Domain) (hx : x ∈ items) : M.mem x V :=
    v_transitive_l ((kp_pair_l (ZF.modelsKP Z))) rank C cv x (all x hx).2
  have av := inside A (List.mem_cons_self ..)
  have wv := inside ω (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have pv (i : Fin n) : M.mem (ρ.bound i) V :=
    inside _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i, rfl⟩))))
  have mv (i : Fin m) : M.mem (parameters i) V :=
    inside _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_append_right _ (List.mem_ofFn.mpr ⟨i, rfl⟩))))
  obtain ⟨D, hd⟩ := jpdef_value_exists_l Z P ρ ω lim.1
  refine ⟨r, V, D, rank, lim, av, mv, hd, fun x => ?_,
    fun f hf => close f (List.mem_cons_of_mem _ hf)⟩
  constructor
  · intro xd
    exact ⟨jpdef_value_rank_subset_zf_l Z P ρ hd rank x xd, r, D, lim.1, hd, xd⟩
  · rintro ⟨xv, a, U, oa, hu, xu⟩
    let η := (ρ.push ω).push x
    have params : ∀ i, M.mem (η.bound i) V := Fin.cases xv (Fin.cases wv pv)
    have target : q.2.denote η a := (jpdef_occurrence_sat_l Z P ρ ω x a).mpr ⟨oa, U, hu, xu⟩
    obtain ⟨b, bv, hit⟩ := close q (List.mem_cons_self ..) η params ⟨a, target⟩
    obtain ⟨ob, S, hs, xs⟩ := (jpdef_occurrence_sat_l Z P ρ ω x b).mp hit
    have br := ZF.v_ordinal_height_l Z rank ob bv
    exact jpdef_value_mono_l Z P ρ (lim.1.transitive b br) hs hd x xs

theoremₛ jpdef_rank_cut_l (_wf : WellFounded M.mem) {ω : M.Domain}
    (hw : M.IsOmega ω) (Φ : Lr_family) (A : M.Domain) {m}
    (parameters : Fin m → M.Domain) :
    ∃ r V D, V_d ((kp_pair_l (ZF.modelsKP Z))) r V ∧ M.IsLimitOrdinal r ∧ M.mem A V ∧
      (∀ i, M.mem (parameters i) V) ∧ Jpdef_value_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω r D ∧
      (∀ x, M.mem x D ↔ M.mem x V ∧ Jpdef_member_d ((kp_pair_l (ZF.modelsKP Z))) P ρ ω x) ∧ Lr_step_d Φ V V :=
  jpdef_rank_cut_zf_l Z P ρ hw Φ A parameters

end YesMetaZFC.SetTheory.InnerModel
