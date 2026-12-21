import Conjectures.YesMetaSetTheory.SharpDevlinInternalMinimalCofinalCollapse.InternalTransitiveRestriction
import Conjectures.YesMetaSetTheory.SharpDevlinStageCofinalEnumeration.DevlinTailSuccessorStage

/-! # Devlin V.2.16 的内部候选与原尾移动图 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

variable (I : kpair_convention_l.Interpretation M) (ext : Extensional M) in
/-- 每个坐标对的原图固定首坐标下方的全部元素，以及目标坐标后面的尾坐标。 -/
set_predicate Devlin_tail_maps_d / devlin_tail_maps_m (ω c X H) in M using I, ext :=
  ⟪∀ a ∈ H, ∀ b ∈ H, a ∈ b → ∃ j, smap_sat_l(ω,c,c,X,X,j) ∧
    Formula.satisfies_orderedPairMem_iff(a,b,j) ∧
    (∀ x ∈ a, Formula.satisfies_orderedPairMem_iff(x,x,j)) ∧
    ∀ y ∈ H, b ∈ y → Formula.satisfies_orderedPairMem_iff(y,y,j)⟫

variable (I : kpair_convention_l.Interpretation M) (ext : Extensional M) in
/-- 候选层、坐标枚举与所有移位见证均可由模型内一阶量词表达。 -/
set_predicate Devlin_tail_candidate_d / devlin_tail_candidate_m (ω θ α) in M using I, ext :=
  ⟪Formula.satisfies_isOrdinal_iff(α) ∧ ∃ A H E c R,
    Jh_value_d(α,A) ∧ Smem_d(c,A,R) ∧ H ⊆ A ∧
    Formula.satisfies_isBijectionFromTo_iff(E,θ,H) ∧
    Formula.satisfies_isIncreasingOrdinalSequence_iff(E,θ) ∧
    devlin_tail_maps_sat_l(ω,c,A,H)⟫

variable (Z : M.Models ZF)

/-- 从原实际图读取传递子类型上的初等映射及其全部原边。 -/
theoremₛ sharp_devlin_graph_native_l {ω c X R j : M.Domain}
    (hw : M.IsOmega ω) (src : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (hn : Nonempty {x // M.mem x X})
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c c X X j) :
    ∃ e : (rt_model_l X hn).Domain → (rt_model_l X hn).Domain,
      Pe_d e ∧ ∀ x y, Rd_entry_d x.val y.val j ↔ e x = y := by
  obtain_dep ⟨f, elem, graph⟩ := map.project_l (kp_pair_l (ZF.modelsKP Z)) Z hw src.1 src.1
  let N := rt_model_l X hn
  let e (x : N.Domain) : N.Domain := f x
  have native : Pe_d e := by
    intro n φ closed ρ
    let η := (⟨ρ.bound, ρ.free⟩ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.1.2.1) n)
    exact (smem_formula_l (kp_pair_l (ZF.modelsKP Z)) src hn φ ρ).trans
      ((elem φ closed η).trans (smem_formula_l (kp_pair_l (ZF.modelsKP Z)) src hn φ (image_env_l e ρ)).symm)
  refine ⟨e, native, fun x y => ⟨?_, ?_⟩⟩
  · intro edge
    exact Subtype.ext (map.1.1.1.2 x.val (e x).val y.val (graph x) edge)
  · rintro rfl
    exact graph x

theoremₛ Devlin_tail_maps_d.native_l {ω c X R H : M.Domain}
    (hw : M.IsOmega ω) (src : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (hn : Nonempty {x // M.mem x X})
    (moves : Devlin_tail_maps_d (kp_pair_l (ZF.modelsKP Z)) ω c X H) :
    SharpTailMoves_d (fun x : (rt_model_l X hn).Domain => M.mem x.val H) := by
  intro a b ha hb ab
  obtain_dep ⟨j, map, moved, low, late⟩ := moves a.val ha b.val hb ab
  obtain_dep ⟨e, native, graph⟩ := sharp_devlin_graph_native_l Z hw src hn map
  exact ⟨e, native, (graph a b).mp moved, fun x hx => (graph x x).mp (low x.val hx),
    fun y hy by' => (graph y y).mp (late y.val hy by')⟩

/-- 保留同一原图相对于固定子层的边，得到原坐标子集上的全部内部尾移动。 -/
theoremₛ Devlin_tail_maps_d.restrict_l {ω c X R H d D S V : M.Domain}
    (hw : M.IsOmega ω) (src : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (dst : Smem_d (kp_pair_l (ZF.modelsKP Z)) d D S)
    (trX : M.TransitiveSet X) (trD : M.TransitiveSet D)
    (subH : M.MemberSubset V H) (subD : M.MemberSubset V D)
    (moves : Devlin_tail_maps_d (kp_pair_l (ZF.modelsKP Z)) ω c X H)
    (fixed : ∀ a b j, M.mem a V → M.mem b V → M.mem a b →
      Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c c X X j → Rd_entry_d a b j →
      (∀ x, M.mem x a → Rd_entry_d x x j) → Rd_entry_d D D j) :
    Devlin_tail_maps_d (kp_pair_l (ZF.modelsKP Z)) ω d D V := by
  intro a ha b hb ab
  obtain_dep ⟨j, map, moved, low, late⟩ := moves a (subH a ha) b (subH b hb) ab
  obtain_dep ⟨e, restricted, read⟩ := map.transitive_restrict_internal_l Z hw trX trX
    src src (fixed a b j ha hb ab map moved low) trD trD dst dst
  exact ⟨e, restricted, (read a b).mpr ⟨subD a ha, moved⟩,
    fun x hx => (read x x).mpr ⟨trD a (subD a ha) x hx, low x hx⟩,
    fun y hy by' => (read y y).mpr ⟨subD y hy, late y (subH y hy) by'⟩⟩

/-- 从初始序数的后继分离全部候选，用模型内 Foundation 取最小元。 -/
theoremₛ sharp_devlin_internal_minimum_l {ω θ α : M.Domain} (oα : M.IsOrdinal α)
    (initial : Devlin_tail_candidate_d (kp_pair_l (ZF.modelsKP Z)) ω θ α) :
    ∃ a, Devlin_tail_candidate_d (kp_pair_l (ZF.modelsKP Z)) ω θ a ∧
      ∀ β, M.mem β a → ¬ Devlin_tail_candidate_d (kp_pair_l (ZF.modelsKP Z)) ω θ β := by
  obtainₛ σ, step := ⟪succₛ(α)⟫ via (ZF.modelsKP Z)
  let ψ : UnarySchema 2 := {
    code := closedₛ devlin_tail_candidate_m (.bound 2) (.bound 1) .newest }
  let ρ : Env M 2 := ⟨Fin.cases θ (fun _ => ω), fun _ => α⟩
  have sat x : ψ.denote ρ x ↔ Devlin_tail_candidate_d (kp_pair_l (ZF.modelsKP Z)) ω θ x :=
    readₛ devlin_tail_candidate_sat_l (kp_pair_l (ZF.modelsKP Z)) Z.1 ..
  obtain_dep ⟨T, spec⟩ := ZF.separation_exists_d Z ψ ρ σ
  have inhabited : ∃ x, M.mem x T := ⟨α, (spec α).mpr ⟨step.predecessor_mem, (sat α).mpr initial⟩⟩
  obtain_dep ⟨a, aT, least⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) inhabited
  obtain ⟨aσ, hit⟩ := (spec a).mp aT
  have oσ := KP.successor_isOrdinal (ZF.modelsKP Z) oα step
  exact ⟨a, (sat a).mp hit, fun β ba valid =>
    least β ((spec β).mpr ⟨oσ.transitive a aσ β ba, (sat β).mpr valid⟩) ba⟩

end YesMetaZFC.SetTheory.InnerModel
