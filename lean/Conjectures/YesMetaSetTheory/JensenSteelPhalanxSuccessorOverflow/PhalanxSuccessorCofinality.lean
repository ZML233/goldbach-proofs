import YesMetaZFC.SetTheory.LargeCardinal.Extender.CriticalPoint
import YesMetaZFC.Model.SetTheory.Embedding.RankFixed
import YesMetaZFC.Model.SetTheory.Internal.UniformizationSource

/-! # 后继扩张子超幂的内部共尾点

Jensen–Steel 引理 4.8 的后继步。保留施加前驱中的共尾函式和最短定义域。
共尾数低于临界点时运输原共尾图，共尾数高于临界点时编号原有限幂代表。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 共尾函式的有界刻画，不要求源中另存值域。 -/
set_predicate Js_cofinal_map_d / js_cofinal_map_m (s d g) in M :=
  ⟪Fn0_d(d, g, s) ∧ ∀ b ∈ g, ∃ i ∈ d, ∃ y ∈ g,
    rd_entry0_sat_l(i, y, s) ∧ b ∈ y⟫

/-- η 是实际源内共尾函式的最短序数定义域。 -/
structure Js_internal_cofinality_d (X η γ : M.Domain) : Prop where
  ordinal : M.IsOrdinal η
  member : M.mem η X
  limit : M.IsLimitOrdinal γ
  cofinal : ∃ s, M.mem s X ∧ Js_cofinal_map_d s η γ
  least : ∀ d s, M.mem d η → M.mem s X → ¬ Js_cofinal_map_d s d γ

private theoremₛ js_cofinal_graph_image_l
    {ω c d X R Y S j s t η η' γ Γ : M.Domain}
    (hw : M.IsOmega ω) (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y j)
    (st : Rd_entry_d s t j) (ηη' : Rd_entry_d η η' j) (γΓ : Rd_entry_d γ Γ j) :
    Js_cofinal_map_d s η γ ↔ Js_cofinal_map_d t η' Γ := by
  let φ : Formula 1 3 := js_cofinal_map_m (.bound 2) (.bound 1) .newest
  let env (f a b : M.Domain) : Env M 3 :=
    ⟨Fin.cases b (Fin.cases a (fun _ => f)), fun _ => f⟩
  have read f a b : Formula.satisfies (env f a b) φ ↔ Js_cofinal_map_d f a b :=
    readₛ js_cofinal_map_sat_l Z.1 ..
  have move := smap_delta_l (kp_pair_l (ZF.modelsKP Z)) Z hw tx ty mx my map φ (by simp -implicitDefEqProofs [φ])
    (by
      change Formula.IsDelta0 (js_cofinal_map_m (.bound 2) (.bound 1) (.newest : Term 3))
      exact .conj (fn0_delta_l ..) (.forallMem _ (.existsMem _ (.existsMem _
        (.conj (rd_entry0_delta_l ..) (.mem ..))))) )
    (env s η γ) (env t η' Γ) (Fin.cases γΓ (Fin.cases ηη' (fun _ => st)))
  exact (read s η γ).symm.trans (move.trans (read t η' Γ))

private set_predicate Js_reindex_value_d / js_reindex_value_m (D e f z i y) in M :=
  ⟪(∃ a ∈ D, rd_entry0_sat_l(a, i, e) ∧ rd_entry0_sat_l(a, y, f)) ∨
    (¬ (∃ a ∈ D, rd_entry0_sat_l(a, i, e))) ∧ esp_eq(y, z)⟫

/-- 当源内共尾数大于临界点时，原有限幂上的每个源内代表一致有界。 -/
theoremₛ js_finite_power_bounded_by_internal_cf_l
    {ω κ K X R c η γ n D f : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (code : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (cf : Js_internal_cofinality_d X η γ) (κlt : M.mem κ η) (γX : M.mem γ X)
    (hn : M.mem n ω) (space : Ep_space_d κ n D) (fX : M.mem f X) (fn : Fn0_d D γ f) :
    ∃ b, M.mem b γ ∧ ∀ s y, M.mem s D → Rd_entry_d s y f → M.mem y b := by
  have κord := cf.ordinal.mem κlt
  obtain_dep ⟨e, eX, index⟩ := source.finite_index_l Z κord
  have sub : M.MemberSubset D K := fun a ha => (source.finite_l (ZF.modelsKP Z) a).mpr
    ⟨n, hn, fn0_function_l (ZF.modelsKP Z) ((space a).mp ha)⟩
  have DX := source.space_mem_l Z hn space
  obtain_dep ⟨z, zγ⟩ := cf.limit.2.1
  have zX := source.transitive γ γX z zγ
  let φ : BinarySchema 4 := {
    code := closedₛ js_reindex_value_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  let ρ : Env M 4 := ⟨Fin.cases z (Fin.cases f (Fin.cases e (fun _ => D))), fun _ => D⟩
  have read i y : φ.denote ρ i y ↔ Js_reindex_value_d D e f z i y :=
    readₛ js_reindex_value_sat_l Z.1 ..
  obtain_dep ⟨h, hX, hf, hs⟩ := sc_uniform_source_l Z source.omega source.transitive code source.theory φ
    (by
      simp only [schema_read, φ, js_reindex_value_m]
      exact .disj (.existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))
        (.conj (.neg (.existsMem _ (rd_entry0_delta_l ..))) (.atom ..)))
    ρ (Fin.cases zX (Fin.cases fX (Fin.cases eX (fun _ => DX)))) source.cardinal_mem γX (by
      intro i _
      by_cases found : ∃ a, M.mem a D ∧ Rd_entry_d a i e
      · obtain_dep ⟨a, aD, ai⟩ := found
        obtain_dep ⟨y, yγ, ay⟩ := fn.2.1 a aD
        exact ⟨y, yγ, (read i y).mpr (Or.inl ⟨a, aD, ai, ay⟩)⟩
      · exact ⟨z, zγ, (read i z).mpr (Or.inr ⟨found, rfl⟩)⟩)
  have agrees a y (aD : M.mem a D) (ay : Rd_entry_d a y f) :
      ∃ i, M.mem i κ ∧ Rd_entry_d i y h := by
    obtain_dep ⟨i, iκ, ai⟩ := index.1.2.2 a (sub a aD)
    obtain_dep ⟨w, _, iw⟩ := hf.2.1 i iκ
    rcases (read i w).mp (hs i w iw) with ⟨b, bD, bi, bw⟩ | ⟨none, _⟩
    · have eq := index.2 b a i bi ai
      have same := (fn0_function_l (ZF.modelsKP Z) fn).1.2 a w y (eq ▸ bw) ay
      exact ⟨i, iκ, same ▸ iw⟩
    · exact (none ⟨a, aD, ai⟩).elim
  obtain ⟨b, bγ, stop⟩ : ∃ b, M.mem b γ ∧ ¬ (∃ i, M.mem i κ ∧
      ∃ y, M.mem y γ ∧ Rd_entry_d i y h ∧ M.mem b y) := by
    apply Classical.byContradiction
    intro none
    apply cf.least κ h κlt hX
    exact ⟨hf, fun b bγ => Classical.byContradiction (fun stop => none ⟨b, bγ, stop⟩)⟩
  obtain_dep ⟨b', b'γ, bb'⟩ := cf.limit.2.2 b bγ
  refine ⟨b', b'γ, fun a y aD ay => ?_⟩
  have yγ := (fn.bound_l ay).2
  rcases cf.limit.1.compare_eq_l Z.1 yγ bγ with eq | yb | by'
  · exact eq.symm ▸ bb'
  · exact (cf.limit.1.mem b'γ).transitive b bb' y yb
  · obtain_dep ⟨i, iκ, iy⟩ := agrees a y aD ay
    exact (stop ⟨i, iκ, y, yγ, iy, by'⟩).elim

/-- 若 γ 的内部共尾数不是原扩张子的临界点，原超幂的常值像在 j(γ) 中共尾。 -/
theoremₛ js_ultrapower_continuous_internal_cf_ne_l
    {ω κ K L X R F c d Y S j κ' η γ Γ : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (family : Em_source_d ω κ L X F) (actual : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω κ L F c d j)
    (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X j κ κ') (cf : Js_internal_cofinality_d X η γ)
    (image : Rd_entry_d γ Γ j) (different : η ≠ κ) :
    ∀ x, M.mem x Γ → ∃ b y, M.mem b γ ∧ Rd_entry_d b y j ∧ M.mem x y := by
  have ty := actual.transitive_l Z my.1
  have map := actual.elementary_l Z mx.1 my.1
  have γX := map.1.1.input_mem_of_pairMember image
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) cf.ordinal crit.ordinal with eq | ηκ | κη
  · exact (different eq).elim
  · obtain_dep ⟨s, sX, cs⟩ := cf.cofinal
    obtain_dep ⟨t, _, st⟩ := map.1.1.2.2 s sX
    have ηη := crit.fixed η ηκ
    have ct := (js_cofinal_graph_image_l Z source.omega source.transitive ty mx my map st ηη image).mp cs
    intro x xΓ
    obtain_dep ⟨i, iη, y, yΓ, iy, xy⟩ := ct.2 x xΓ
    obtain_dep ⟨b, bγ, ib⟩ := cs.1.2.1 i iη
    obtain_dep ⟨v, _, bv⟩ := map.1.1.2.2 b (source.transitive γ γX b bγ)
    have iv := (map.entry_l Z source.omega source.transitive ty mx my (crit.fixed i (crit.ordinal.transitive η ηκ i iη)) bv st).mp ib
    have same := (fn0_function_l (ZF.modelsKP Z) ct.1).1.2 i v y iv iy
    exact ⟨b, y, bγ, same ▸ bv, xy⟩
  · obtain_dep ⟨X₀, R₀, Y₀, S₀, J, O, B, A, p, maps, rel, q, b, C, W, i, e,
      sourceCode, targetCode, system, limit, _, collapse, bij, _, _, constants, _, comp⟩ := actual
    obtain ⟨rfl, rfl⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) sourceCode.1 mx.1
    obtain ⟨rfl, rfl⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) targetCode.1 my.1
    have ΓY := map.1.1.output_mem_of_pairMember image
    obtain_dep ⟨H, γH, HΓ⟩ := (comp.2 γ Γ).mp image
    obtain_dep ⟨u, a, G, f, D, _, fn, constant, fG, tag, uH⟩ := constants γ H γH
    have original : Ep_repr_d q a f H := ⟨u, G, tag, fG, uH⟩
    obtain_dep ⟨_, n, hn, ha, D₀, space₀, fn₀⟩ := original.source_l Z family system limit
    have sameDomain := (fn.function_l source.transitive).domain_eq_l Z.1 fn₀
    subst D₀
    have collapseFn := fn0_of_function_l (ZF.modelsKP Z) bij.1.1
    intro x xΓ
    obtain_dep ⟨E, _, Ex⟩ := bij.2 x (ty Γ ΓY x xΓ)
    have edge := (collapse.member_l collapseFn bij.1.2 Ex HΓ).mpr xΓ
    obtain_dep ⟨m, a', D', g, hm, aJ, ha', space, gX, gg, value⟩ :=
      ep_repr_bounded_l Z source family system limit hn ha space₀ fn₀ constant original γX edge
    obtain_dep ⟨β, βγ, bound⟩ := js_finite_power_bounded_by_internal_cf_l Z source mx cf κη γX hm space gX gg
    have βX := source.transitive γ γX β βγ
    obtain_dep ⟨y, _, βy⟩ := map.1.1.2.2 β βX
    obtain_dep ⟨_, _, _, fixed, V, rep, Vy⟩ :=
      ep_value_constant_l Z source family system limit constants comp hm aJ ha' space βX βy
    obtain_dep ⟨U, aU⟩ := family.total m a' hm ha'
    have filter := family.at_l Z.1 aU ha' space
    have below : Rd_entry_d E V W := (ep_repr_atoms_l Z family system limit aU value rep).2.mpr
      ⟨D', filter.base.top, fun s sD => by
        obtain_dep ⟨v, vγ, sv⟩ := gg.2.1 s sD
        have vX := source.transitive γ γX v vγ
        exact ⟨v, vX, β, βX, sv, fixed s sD, (mx.2 v β).mpr ⟨vX, βX, bound s v sD sv⟩⟩⟩
    exact ⟨β, y, βγ, βy, (collapse.member_l collapseFn bij.1.2 Ex Vy).mp below⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
