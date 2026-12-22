import Conjectures.YesMetaSetTheory.JensenSteelPhalanxNormalMeasureReturn.PhalanxMeasureSequence
import YesMetaZFC.SetTheory.LargeCardinal.Extender.LevelTransfer
import YesMetaZFC.SetTheory.LargeCardinal.Extender.StrengthAgreement
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalMeasure
import YesMetaZFC.Model.SetTheory.Reflection.TransitiveSequence
import YesMetaZFC.Model.SetTheory.Source.RankSizeInitial

/-! # 稳定 phalanx 中的原正规测度回返

Jensen–Steel 引理 4.8 条款 (2) 使用的局部回返论证。共同的幂集编号
恢复原测度集合。回归函数和短交测试从目标送回源，由同一批纤维与交集
见证目标中的正规性与完备性。源内的超滤二择从实际单元素扩张读出。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 已回收到目标的原 U 保持正规测度性质。有限幂包含提供目标内回归函数与
    短交序列在源内的原函数图。 -/
theoremₛ js_phalanx_measure_test_transfer_l
    {ω Λ K X R K' Y S κ D U : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω Λ K X R) (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω Λ K' Y S)
    (back : Ea_subset_d ω Λ Y X) (ord : M.IsOrdinal κ) (small : M.MemberSubset κ Λ)
    (hκX : M.mem κ X) (hκY : M.mem κ Y) (hDX : M.mem D X) (power : Source_d X κ D)
    (hU : M.mem U X) (hu : M.mem U Y)
    (measure : Nm_measure_d (M := rt_model_l X ⟨⟨κ, hκX⟩⟩) ⟨κ, hκX⟩ ⟨U, hU⟩) :
    Nm_measure_d (M := rt_model_l Y ⟨⟨κ, hκY⟩⟩) ⟨κ, hκY⟩ ⟨U, hu⟩ := by
  let nx : Nonempty {x // M.mem x X} := ⟨⟨κ, hκX⟩⟩
  let ny : Nonempty {x // M.mem x Y} := ⟨⟨κ, hκY⟩⟩
  let N := rt_model_l X nx
  let L := rt_model_l Y ny
  let k : N.Domain := ⟨κ, hκX⟩
  let l : L.Domain := ⟨κ, hκY⟩
  let u : N.Domain := ⟨U, hU⟩
  obtain_dep ⟨c, mx⟩ := source.code
  obtain_dep ⟨d, my⟩ := target.code
  have ultra := sf_maximal_relative_l Z source.omega source.transitive mx source.theory
    nx k u ⟨D, hDX⟩ power measure.ultra
  let v : L.Domain := ⟨U, hu⟩
  have subsetY (a b : L.Domain) : L.MemberSubset a b ↔ M.MemberSubset a.val b.val :=
    ⟨fun h x hx => h ⟨x, target.transitive a.val a.property x hx⟩ hx, fun h x hx => h x.val hx⟩
  have low {A : M.Domain} (hA : M.mem A Y) (sub : M.MemberSubset A κ) : M.mem A X :=
    back.set_l Z target source hA (fun x hx => small x (sub x hx))
  have filter : IsFilter_d (ℳ := L) l v := by
    refine ⟨fun A hA => (subsetY A l).mpr (ultra.base.bounds A.val hA), ultra.base.top, ?_, ?_⟩
    · intro A B hA AB Bκ
      have sub := (subsetY B l).mp Bκ
      exact ultra.upward A.val B.val hA (low B.property sub) sub ((subsetY A B).mp AB)
    · intro A B hA hB
      obtain_dep ⟨r, hr, rA, rB⟩ := ultra.base.meet A.val B.val hA hB
      let r' : L.Domain := ⟨r, target.transitive U hu r hr⟩
      exact ⟨r', hr, (subsetY r' A).mpr rA, (subsetY r' B).mpr rB⟩
  have proper : Proper_d (ℳ := L) v := by
    intro A hA
    obtain_dep ⟨x, hx⟩ := ultra.proper A.val hA
    exact ⟨⟨x, target.transitive A.val A.property x hx⟩, hx⟩
  refine ⟨⟨filter, proper, ?_⟩, ?_, ?_, ?_⟩
  · intro G gfilter gproper incl A aG
    have aκ := (subsetY A l).mp (gfilter.1 A aG)
    let φ : Delta0UnarySchema 1 := {
      code := closedₛ .neg (.mem .newest (.bound 1)), delta0 := deltaₛ .neg (.mem _ _) }
    let ρ : Env M 1 := ⟨fun _ => A.val, fun _ => κ⟩
    have read x : φ.toUnarySchema.denote ρ x ↔ ¬ M.mem x A.val := by
      simp only [φ, schema_eval, Formula.satisfies_neg_iff, Formula.satisfies_mem_iff]; rfl
    obtain_dep ⟨B, hBY, spec⟩ := sc_separate_source_l (kp_pair_l (ZF.modelsKP Z)) Z target.omega target.transitive my
      target.theory φ.toUnarySchema φ.delta0 ρ (fun _ => A.property) hκY
    have comp x : M.mem x B ↔ M.mem x κ ∧ ¬ M.mem x A.val :=
      (spec x).trans (and_congr_right fun _ => read x)
    rcases ultra.decides A.val B (low A.property aκ) aκ
        (low hBY (fun x hx => ((comp x).mp hx).1)) comp with hA | hB
    · exact hA
    · let b : L.Domain := ⟨B, hBY⟩
      obtain_dep ⟨r, hr, rA, rB⟩ := gfilter.2.2.2 A b aG (incl b hB)
      obtain_dep ⟨x, hx⟩ := gproper r hr
      exact (((comp x.val).mp (rB x hx)).2 (rA x hx)).elim
  · intro a A single hA
    have ha : M.mem a.val A.val := (single a).mpr rfl
    let a' : N.Domain := ⟨a.val, source.transitive A.val (source.transitive U hU A.val hA) a.val ha⟩
    let A' : N.Domain := ⟨A.val, source.transitive U hU A.val hA⟩
    refine measure.nonprincipal a' A' ?_ hA
    intro x
    constructor
    · intro hx
      let x' : L.Domain := ⟨x.val, target.transitive A.val A.property x.val hx⟩
      have same : x.val = a.val := congrArg (fun t : L.Domain => t.val) ((single x').mp hx)
      exact Subtype.ext same
    · intro eq
      have same : x.val = a.val := congrArg (fun t : N.Domain => t.val) eq
      change M.mem x.val A.val
      rw [same]
      exact ha
  · intro μ hμ f hf
    let μ' : N.Domain := ⟨μ.val, source.transitive κ hκX μ.val hμ⟩
    have ff := (rt_fn_l target.transitive ny Z.1 μ v f).mp hf
    have μΛ : M.MemberSubset μ.val Λ := fun i hi => small i (ord.transitive μ.val hμ i hi)
    have fX := js_phalanx_subset_sequence_mem_l Z target source back μΛ small μ.property μ'.property
      hκY hu f.property ff (fun _ A ia => ultra.base.bounds A (ff.bound_l ia).2)
    let f' : N.Domain := ⟨f.val, fX⟩
    obtain_dep ⟨r, hr, spec⟩ := measure.complete μ' hμ f' ((rt_fn_l source.transitive nx Z.1 μ' u f').mpr ff)
    refine ⟨⟨r.val, target.transitive U hu r.val hr⟩, hr, fun x => ⟨?_, ?_⟩⟩
    · intro xr
      let x' : N.Domain := ⟨x.val, source.transitive r.val r.property x.val xr⟩
      obtain ⟨xκ, all⟩ := (spec x').mp xr
      refine ⟨xκ, fun i hi A hA ia => ?_⟩
      let i' : N.Domain := ⟨i.val, source.transitive μ.val μ'.property i.val hi⟩
      let A' : N.Domain := ⟨A.val, source.transitive U hU A.val hA⟩
      exact all i' hi A' hA ((rt_entry_l source.transitive nx Z.1 i' A' f').mpr
        ((rt_entry_l target.transitive ny Z.1 i A f).mp ia))
    · rintro ⟨xκ, all⟩
      let x' : N.Domain := ⟨x.val, source.transitive κ hκX x.val xκ⟩
      refine (spec x').mpr ⟨xκ, fun i hi A hA ia => ?_⟩
      let i' : L.Domain := ⟨i.val, target.transitive μ.val μ.property i.val hi⟩
      let A' : L.Domain := ⟨A.val, target.transitive U hu A.val hA⟩
      exact all i' hi A' hA ((rt_entry_l target.transitive ny Z.1 i' A' f).mpr
        ((rt_entry_l source.transitive nx Z.1 i A f').mp ia))
  · intro A f hA hf regressive
    let a : N.Domain := ⟨A.val, source.transitive U hU A.val hA⟩
    have ff := (rt_fn_l target.transitive ny Z.1 l l f).mp hf
    have fX := back.relation_l Z target source f.property (fun p hp => by
      obtain_dep ⟨x, hx, y, hy, pair⟩ := ff.1 p hp
      exact ⟨x, small x hx, y, small y hy, pair⟩)
    let f' : N.Domain := ⟨f.val, fX⟩
    obtain_dep ⟨b, B, hb, hB, fiber⟩ := measure.normal a f' hA
      ((rt_fn_l source.transitive nx Z.1 k k f').mpr ff) (fun x y hx xy => by
        have edge := (rt_entry_l source.transitive nx Z.1 x y f').mp xy
        let x' : L.Domain := ⟨x.val, target.transitive A.val A.property x.val hx⟩
        let y' : L.Domain := ⟨y.val, target.transitive κ hκY y.val (ff.bound_l edge).2⟩
        exact regressive x' y' hx ((rt_entry_l target.transitive ny Z.1 x' y' f).mpr edge))
    let b' : L.Domain := ⟨b.val, target.transitive κ hκY b.val hb⟩
    refine ⟨b', ⟨B.val, target.transitive U hu B.val hB⟩, hb, hB, fun x => ⟨?_, ?_⟩⟩
    · intro hx
      let x' : N.Domain := ⟨x.val, source.transitive B.val B.property x.val hx⟩
      obtain ⟨xa, edge⟩ := (fiber x').mp hx
      exact ⟨xa, (rt_entry_l target.transitive ny Z.1 x b' f).mpr
        ((rt_entry_l source.transitive nx Z.1 x' b f').mp edge)⟩
    · rintro ⟨xa, edge⟩
      let x' : N.Domain := ⟨x.val, source.transitive a.val a.property x.val xa⟩
      exact (fiber x').mpr ⟨xa, (rt_entry_l source.transitive nx Z.1 x' b f').mpr
        ((rt_entry_l target.transitive ny Z.1 x b' f).mp edge)⟩

/-- 共同的实际幂集编号恢复原测度集合，由比较中的反向包含保存正规测度性质。 -/
theoremₛ js_phalanx_same_measure_return_l
    {ω Λ K X R K' Y S κ D e U : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω Λ K X R) (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω Λ K' Y S)
    (agree : Ea_agree_d ω Λ X Y) (ord : M.IsOrdinal κ) (small : M.MemberSubset κ Λ)
    (hκX : M.mem κ X) (hκY : M.mem κ Y) (power : Source_d X κ D)
    (eX : M.mem e X) (eY : M.mem e Y) (index : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) e D Λ)
    (hU : M.mem U X) (measure : Nm_measure_d (M := rt_model_l X ⟨⟨κ, hκX⟩⟩) ⟨κ, hκX⟩ ⟨U, hU⟩) :
    ∃ hu : M.mem U Y, Nm_measure_d (M := rt_model_l Y ⟨⟨κ, hκY⟩⟩) ⟨κ, hκY⟩ ⟨U, hu⟩ := by
  obtain_dep ⟨c, mx⟩ := source.code
  obtain_dep ⟨d, my⟩ := target.code
  have fn := fn0_of_function_l (ZF.modelsKP Z) index.1
  have hDX := sc_function_domain_mem_l Z source.omega source.transitive mx source.theory eX fn
  have hDY := sc_function_domain_mem_l Z target.omega target.transitive my target.theory eY fn
  have sub : M.MemberSubset U D := by
    intro A hA
    have aX := source.transitive U hU A hA
    have bound : M.MemberSubset A κ := fun x hx =>
      measure.ultra.1.1 ⟨A, aX⟩ hA ⟨x, source.transitive A aX x hx⟩ hx
    exact (power A).mpr ⟨aX, bound⟩
  have hu := agree.subset_l.indexed_subset_l Z source target hDY eX eY index hU sub
  have back : Ea_subset_d ω Λ Y X := fun n E A hn space small => (agree n E A hn space small).mpr
  exact ⟨hu, js_phalanx_measure_test_transfer_l Z source target back ord small hκX hκY hDX power hU hu measure⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
