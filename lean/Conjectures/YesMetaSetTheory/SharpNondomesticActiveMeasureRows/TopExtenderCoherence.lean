import YesMetaZFC.SetTheory.LargeCardinal.Extender.CriticalPoint
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateRudimentary

/-! # 顶扩张子谓词决定临界点

Stacking mice §0 沿实际顶扩张子及其像迭代。给定顶谓词的有限支撑
测度行呈示，临界点中的元素恰好是它接受的测试序列中的坐标值。
同一迭代箭头对扩张语言的初等性把这一完整刻画搬到目标阶段。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 载体中顶谓词的成员正是原测度图接受的支撑与测试集合的有序对。 -/
def Nd_top_predicate_d (X F A : M.Domain) : Prop :=
  ∀ p, M.mem p A ↔ M.mem p X ∧
    ∃ a B U, KPair_d M p a B ∧ Rd_entry_d a U F ∧ M.mem B U

private def Nd_top_coordinate_d (X A x : M.Domain) : Prop :=
  ∃ (a B s i p : {v : M.Domain // M.mem v X}),
    M.mem p.val A ∧ KPair_d M p.val a.val B.val ∧
    M.mem s.val B.val ∧ Rd_entry_d i.val x s.val

private noncomputable def nd_top_coordinate_m {n} (x : Term n) : Formula 1 n :=
  .existsE <| .existsE <| .existsE <| .existsE <| .existsE <|
    .conj (.mem .newest .newest)
      (.conj (pr_base_m (kpair0_m .newest (.bound 4) (.bound 3)))
        (.conj (pr_mem_m (.bound 2) (.bound 3))
          (pr_base_m (rd_entry0_m (.bound 1) x.weaken.weaken.weaken.weaken.weaken (.bound 2)))))

private noncomputable def nd_top_critical_m : Formula 1 1 :=
  .forallE (.iff (pr_mem_m .newest (.bound 1)) (nd_top_coordinate_m .newest))

private theorem nd_top_critical_closed_l : nd_top_critical_m.FreeClosed := by
  unfold nd_top_critical_m nd_top_coordinate_m
  exact ⟨pr_mem_closed_l _ _ rfl rfl, ⟨⟨rfl, rfl⟩,
    (pr_base_closed_l _ (kpair0_m_freeClosed _ _ _ rfl rfl rfl)),
    (pr_mem_closed_l _ _ rfl rfl),
    (pr_base_closed_l _ (rd_entry0_m_freeClosed _ _ _ rfl rfl rfl))⟩⟩

private theoremₛ nd_top_coordinate_sat_l {c X A R}
    (sx : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X A R) (tx : M.TransitiveSet X) {n}
    (ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) sx.1.2.1) n) (x : Term n) :
    Formula.satisfies ρ (nd_top_coordinate_m x) ↔ Nd_top_coordinate_d X A (x.eval ρ).val := by
  let U := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) sx.1.2.1
  have mark {n} (η : Env U n) (p : Term n) :
      Formula.satisfies η (.mem p p) ↔ M.mem (p.eval η).val A := by
    rw [Formula.satisfies_mem_iff]
    exact (spred_read_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) sx (p.eval η).val (p.eval η).val).1
  have pair {n} (η : Env U n) (p a B : Term n) :
      Formula.satisfies η (pr_base_m (kpair0_m p a B)) ↔
        KPair_d M (p.eval η).val (a.eval η).val (B.eval η).val := by
    simpa only [pr_eval_l] using
      (pr_base_sat_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) sx tx η (kpair0_m p a B) (kpair0_delta_l ..)).trans
        (kpair0_sat_l Z.1 (pr_env_l (kp_pair_l (ZF.modelsKP Z)) (hs := sx) η) p a B)
  have entry {n} (η : Env U n) (i x s : Term n) :
      Formula.satisfies η (pr_base_m (rd_entry0_m i x s)) ↔
        Rd_entry_d (i.eval η).val (x.eval η).val (s.eval η).val := by
    simpa only [pr_eval_l] using
      (pr_base_sat_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) sx tx η (rd_entry0_m i x s) (rd_entry0_delta_l ..)).trans
        (rd_entry0_sat_l Z.1 (pr_env_l (kp_pair_l (ZF.modelsKP Z)) (hs := sx) η) i x s)
  simp only [nd_top_coordinate_m, Nd_top_coordinate_d, Formula.satisfies_exists_iff,
    Formula.satisfies_conj_iff, mark, pair, pr_mem_sat_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) sx, entry,
    Definitional.Term.eval_weaken, Definitional.Term.eval_newest] <;> rfl

private theoremₛ nd_top_critical_sat_l {c X A R κ}
    (sx : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X A R) (tx : M.TransitiveSet X) (hκ : M.mem κ X) :
    Formula.satisfies (⟨fun _ => ⟨κ, hκ⟩, fun _ => ⟨κ, hκ⟩⟩ :
      Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) sx.1.2.1) 1) nd_top_critical_m ↔
    ∀ x, M.mem x X → (M.mem x κ ↔ Nd_top_coordinate_d X A x) := by
  simp only [nd_top_critical_m, Formula.satisfies_forall_iff, Formula.satisfies_iff_iff,
    pr_mem_sat_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) sx, nd_top_coordinate_sat_l Z sx tx]
  change (∀ x : {v : M.Domain // M.mem v X},
    M.mem x.val κ ↔ Nd_top_coordinate_d X A x.val) ↔ _
  exact ⟨fun h x hx => h ⟨x, hx⟩, fun h x => h x.val x.property⟩

private theoremₛ nd_top_coordinates_l {ω κ K L X R F A x}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (family : Em_source_d ω κ L X F)
    (oL : M.IsOrdinal L) (κL : M.mem κ L) (trace : Nd_top_predicate_d X F A) :
    M.mem x κ ↔ Nd_top_coordinate_d X A x := by
  constructor
  · intro xκ
    obtain_dep ⟨n, ⟨o, _, succ⟩, hn⟩ := source.omega.exists_ordinalOne_mem
    obtainₛ a, fn, graph := ⟪n ↦ x⟫ using (kp_pair_l (ZF.modelsKP Z)) via xκ
    have small := fn0_of_function_l (ZF.modelsKP Z) fn
    let alg := source.algebra_l (ZF.modelsKP Z)
    have aX := sc_finite_function_l (ZF.modelsKP Z) source.omega source.transitive
      alg.pair alg.union source.omega_mem (source.transitive κ source.cardinal_mem) hn small
    obtain_dep ⟨D, DX, space⟩ := source.space_l Z hn
    have aL := small.mono_target_l (oL.transitive κ κL)
    obtain_dep ⟨U, aU⟩ := family.total n a hn aL
    have ultra := family.at_l Z.1 aU aL space
    obtain_dep ⟨p, pX, tag⟩ := alg.kpair_l aX DX
    have accepted := (trace p).mpr ⟨pX, a, D, U, tag, aU, ultra.base.top⟩
    have oX := source.transitive ω source.omega_mem o
      ((source.omega.transitive (ZF.modelsKP Z)) n hn o succ.predecessor_mem)
    exact ⟨⟨a, aX⟩, ⟨D, DX⟩, ⟨a, aX⟩, ⟨o, oX⟩, ⟨p, pX⟩, accepted, tag,
      (space a).mpr small, (graph o x).mpr ⟨succ.predecessor_mem, rfl⟩⟩
  · rintro ⟨a, B, s, i, p, accepted, tag, hs, value⟩
    obtain_dep ⟨_, a', B', U, tag', row, measure⟩ := (trace p.val).mp accepted
    obtain_dep ⟨ea, eB⟩ := kpair_injective_l M tag' tag
    have row₀ : Rd_entry_d a.val U F := ea ▸ row
    have measure₀ : M.mem B.val U := eB ▸ measure
    obtain_dep ⟨_, _, _, _, space, ultra⟩ := family.measure a.val U row₀
    exact (((space s.val).mp (ultra.base.bounds B.val measure₀ s.val hs)).bound_l value).2

/-- 对角线中的顶谓词保留全部真实测试。沿同一扩张语言初等图，
临界点下的全部序数刻画识别目标标记，包含目标中不在像里的量词取值。 -/
theoremₛ nd_top_critical_image_l {ω κ K L X R F A κ' K' L' Y S F' B j}
    (src : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (dst : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ' K' Y S)
    (mf : Em_source_d ω κ L X F) (mg : Em_source_d ω κ' L' Y F')
    (oL : M.IsOrdinal L) (oL' : M.IsOrdinal L') (κL : M.mem κ L) (κ'L' : M.mem κ' L')
    (rows : Nd_top_predicate_d X F A) (rows' : Nd_top_predicate_d Y F' B)
    (map : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω X A Y B j) : Rd_entry_d κ κ' j := by
  obtain_dep ⟨c, R₀, d, S₀, mx, my, elem⟩ := map
  obtain_dep ⟨ν, νY, image⟩ := elem.1.1.2.2 κ src.cardinal_mem
  let ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R₀) mx.1.2.1) 1 :=
    ⟨fun _ => ⟨κ, src.cardinal_mem⟩, fun _ => ⟨κ, src.cardinal_mem⟩⟩
  let η : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := S₀) my.1.2.1) 1 :=
    ⟨fun _ => ⟨ν, νY⟩, fun _ => ⟨ν, νY⟩⟩
  have preserves := smap_source_l (kp_pair_l (ZF.modelsKP Z)) Z src.omega mx.1 my.1 elem nd_top_critical_m
    nd_top_critical_closed_l ρ η (fun _ => image)
  have reads := (nd_top_critical_sat_l Z my dst.transitive νY).mp
    (preserves.mp ((nd_top_critical_sat_l Z mx src.transitive src.cardinal_mem).mpr
      (fun _ _ => nd_top_coordinates_l Z src mf oL κL rows)))
  have eq := Z.1.eq_of_same_members ν κ' (fun x =>
    ⟨fun hx => (nd_top_coordinates_l Z dst mg oL' κ'L' rows').mpr
      ((reads x (dst.transitive ν νY x hx)).mp hx),
    fun hx => (reads x (dst.transitive κ' dst.cardinal_mem x hx)).mpr
      ((nd_top_coordinates_l Z dst mg oL' κ'L' rows').mp hx)⟩)
  exact eq ▸ image

end YesMetaZFC.SetTheory.LargeCardinal
